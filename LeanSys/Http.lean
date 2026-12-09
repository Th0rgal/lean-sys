/-
  LeanSys.Http: Zero-Copy Bounded HTTP/1.1 Parser, Smuggling-Safe Framing, Server Loop, and Client
  (`0 import Lean`, `0 sorryAx`)
  - Zero-copy header & body parser over `ByteSlice` (`maxHeaders ≤ 32`, `maxHeaderBytes ≤ 32 KiB`, `maxBody ≤ 4 MiB`)
  - Gated by `LeanSys.Spec.checkHttpBounds` (`leansys_check_http_bounds`) and constant-time bearer auth (`LeanSys.Auth.ctEqString`)
  - Rejects HTTP request smuggling vectors: any `Transfer-Encoding` header, negative/non-digit `Content-Length`,
    any repeated `Content-Length` or `Authorization` header, non-`token` field names, and control bytes
    in field lines (`400 Bad Request`)
  - Looped `pollReadable` + `readStreamChunk` framing (`readHttpRequestStream`) handles arbitrarily fragmented
    byte-by-byte / slow-loris headers and bodies under wall-clock timeout and returns pipelined trailing bytes
    for keep-alive sessions without silent message drops
-/
import LeanSys.Spec
import LeanSys.Posix
import LeanSys.Auth
import LeanSys.WebSocket

namespace LeanSys.Http

open LeanSys.Spec
open LeanSys.Posix
open LeanSys.Auth

/-- Maximum HTTP/1.1 header section size in bytes (32 KiB). -/
@[inline] def maxHttpHeaderBytes : Nat := 32768

/-- Maximum HTTP/1.1 request body size in bytes (4 MiB). -/
@[inline] def maxHttpBodyBytes : Nat := 4194304

/-- Parsed zero-copy HTTP/1.1 (or HTTP/1.0) request over a backing `ByteArray`. -/
structure HttpRequest where
  method        : String
  path          : String
  version       : String := "HTTP/1.1"
  headers       : Array (String × String)
  contentLength : Nat
  authBearer    : Option String
  bodySlice     : ByteSlice

/-- Outgoing HTTP/1.1 response. -/
structure HttpResponse where
  status      : Nat := 200
  contentType : String := "application/json"
  body        : ByteArray

namespace HttpResponse

/-- Construct a JSON `HttpResponse`. -/
@[inline]
def json (status : Nat) (jsonBody : String) : HttpResponse :=
  { status := status, contentType := "application/json", body := jsonBody.toUTF8 }

/-- Canonical HTTP/1.1 reason phrase for status code. -/
def reasonPhrase (status : Nat) : String :=
  match status with
  | 101 => "Switching Protocols"
  | 200 => "OK"
  | 201 => "Created"
  | 204 => "No Content"
  | 400 => "Bad Request"
  | 401 => "Unauthorized"
  | 403 => "Forbidden"
  | 404 => "Not Found"
  | 405 => "Method Not Allowed"
  | 408 => "Request Timeout"
  | 413 => "Payload Too Large"
  | 426 => "Upgrade Required"
  | 431 => "Request Header Fields Too Large"
  | 500 => "Internal Server Error"
  | _   => "OK"

/-- Serialize an `HttpResponse` into an HTTP/1.1 wire `ByteArray`. -/
def toWireBytes (r : HttpResponse) : ByteArray :=
  let statusText := reasonPhrase r.status
  let head :=
    s!"HTTP/1.1 {r.status} {statusText}\r\n" ++
    s!"Content-Type: {r.contentType}\r\n" ++
    s!"Content-Length: {r.body.size}\r\n" ++
    "Connection: close\r\n\r\n"
  head.toUTF8 ++ r.body

end HttpResponse

/-- Declarative bounded HTTP/1.1 route table entry (`method`, `path`, `handler`). -/
structure RouteEntry where
  method  : String
  path    : String
  handler : HttpRequest → IO HttpResponse

instance : Inhabited RouteEntry :=
  ⟨{ method := "", path := "", handler := fun _ => pure (HttpResponse.json 404 "") }⟩

/--
  Dispatch an `HttpRequest` against a bounded static route table (`routes.size ≤ 64`),
  gated by `leansys_verify_http_route_match`:
  - Invokes the first matching `(method, path)` handler.
  - Returns `500 Internal Server Error` if `routes.size > 64`.
  - Returns `405 Method Not Allowed` if `req.path` matches a route in `routes` but `req.method` does not.
  - Returns `404 Not Found` if no route matches `req.path`.
-/
def dispatchRoutes (routes : Array RouteEntry) (req : HttpRequest) : IO HttpResponse := do
  let n := routes.size
  if n > 64 then
    return HttpResponse.json 500 "{\"ok\":false,\"error\":\"route_table_overflow\"}"
  let mut pathMatched := false
  for i in [0:n] do
    let rt := routes[i]!
    let mMatch : UInt8 := if rt.method == req.method then 1 else 0
    let pMatch : UInt8 := if rt.path == req.path then 1 else 0
    if pMatch == 1 then
      pathMatched := true
    if verifyHttpRouteMatch mMatch pMatch i.toUInt32 n.toUInt32 == 1 then
      return (← rt.handler req)
  if pathMatched then
    return HttpResponse.json 405 "{\"ok\":false,\"error\":\"method_not_allowed\"}"
  else
    return HttpResponse.json 404 "{\"ok\":false,\"error\":\"not_found\"}"

/-- Find the index of `\r\n\r\n` (`13, 10, 13, 10`) in `ba`, returning the byte offset of the body start. -/
def findHeaderEnd? (ba : ByteArray) : Option Nat := Id.run do
  if ba.size < 4 then return none
  let limit := ba.size - 3
  for i in [0:limit] do
    if ba.get! i == 13 && ba.get! (i + 1) == 10 &&
       ba.get! (i + 2) == 13 && ba.get! (i + 3) == 10 then
      return some (i + 4)
  return none

/-- Strict ASCII unsigned decimal parser for `Content-Length`:
    rejects empty strings, negative signs, spaces inside digits, or any non-digit character (`none`). -/
def parseStrictContentLength? (s : String) : Option Nat := Id.run do
  let bytes := s.trimAscii.toString.toUTF8
  if bytes.isEmpty || bytes.size > 16 then return none
  let mut acc : Nat := 0
  for i in [0:bytes.size] do
    let b := bytes.get! i
    if 48 ≤ b && b ≤ 57 then
      acc := acc * 10 + (b - 48).toNat
    else
      return none
  return some acc

/-- Parse a decimal `Nat` from an ASCII string (returns `0` if empty or non-numeric). -/
def parseNatAscii (s : String) : Nat :=
  (parseStrictContentLength? s).getD 0

/-- Case-insensitive ASCII equality for short HTTP header names. -/
def asciiEqIgnoreCase (a b : String) : Bool := Id.run do
  let ba := a.trimAscii.toString.toUTF8
  let bb := b.trimAscii.toString.toUTF8
  if ba.size != bb.size then return false
  for i in [0:ba.size] do
    let ca := ba.get! i
    let cb := bb.get! i
    let la := if 65 ≤ ca && ca ≤ 90 then ca + 32 else ca
    let lb := if 65 ≤ cb && cb ≤ 90 then cb + 32 else cb
    if la != lb then return false
  return true

/-- RFC 9110 §5.6.2 `tchar`: `!#$%&'*+-.^_`|~`, `DIGIT`, `ALPHA`. -/
@[inline]
def isHttpTokenByte (b : UInt8) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) ||
  b == 33 || b == 35 || b == 36 || b == 37 || b == 38 || b == 39 || b == 42 || b == 43 ||
  b == 45 || b == 46 || b == 94 || b == 95 || b == 96 || b == 124 || b == 126

/-- `true` iff `s` is a non-empty RFC 9110 `token` (valid HTTP field name). -/
def isHttpToken (s : String) : Bool := Id.run do
  let b := s.toUTF8
  if b.isEmpty then return false
  for i in [0:b.size] do
    if !isHttpTokenByte (b.get! i) then return false
  return true

/-- `true` iff `s` contains a control byte forbidden in an HTTP field line (`0x00..0x1F` except `HTAB`, or `0x7F`),
    including bare `CR`/`LF` that downstream parsers may treat as line terminators. -/
def hasHttpFieldControlByte (s : String) : Bool := Id.run do
  let b := s.toUTF8
  for i in [0:b.size] do
    let c := b.get! i
    if (c < 32 && c != 9) || c == 127 then return true
  return false

/-- Inspect raw header lines for framing validity before/during body reads:
    - Rejects `Transfer-Encoding` (`unsupported_transfer_encoding`)
    - Rejects non-digit/negative `Content-Length` (`invalid_content_length`)
    - Rejects any repeated `Content-Length` header, identical or not (`conflicting_content_length`)
    - Rejects repeated `Authorization` headers (`duplicate_authorization`)
    - Rejects non-`token` field names (`invalid_header_name`) and control bytes in field lines (`invalid_header_value`)
    - Enforces `headers.size ≤ 32` (`too_many_headers`) and `contentLen ≤ 4194304` (`payload_too_large`). -/
private def parseValidatedHeaders (hdrLines : List String) :
    Except String (Array (String × String) × Option Nat × Option String) := Id.run do
  let mut headers : Array (String × String) := #[]
  let mut seenContentLen : Option Nat := none
  let mut seenAuthorization := false
  let mut authBearer : Option String := none
  for ln in hdrLines do
    if !ln.isEmpty then
      let lnBytes := ln.toUTF8
      let b0 := if lnBytes.size > 0 then lnBytes.get! 0 else 0
      if b0 == 32 || b0 == 9 then
        return .error "obs_fold_header_rejected"
      if hasHttpFieldControlByte ln then
        return .error "invalid_header_value"
      match ln.splitOn ":" with
      | [] | [_] =>
        return .error "malformed_header_line"
      | k :: rest =>
        if !isHttpToken k then
          return .error "invalid_header_name"
        let kTrim := k.trimAscii.toString
        let vTrim := (String.intercalate ":" rest).trimAscii.toString
        headers := headers.push (kTrim, vTrim)
        if headers.size > 32 then
          return .error "too_many_headers"
        if asciiEqIgnoreCase kTrim "transfer-encoding" then
          return .error "unsupported_transfer_encoding"
        else if asciiEqIgnoreCase kTrim "content-length" then
          match parseStrictContentLength? vTrim with
          | none =>
            return .error "invalid_content_length"
          | some parsedLen =>
            if parsedLen > maxHttpBodyBytes then
              return .error "payload_too_large"
            if seenContentLen.isSome then
              return .error "conflicting_content_length"
            seenContentLen := some parsedLen
        else if asciiEqIgnoreCase kTrim "authorization" then
          if seenAuthorization then
            return .error "duplicate_authorization"
          seenAuthorization := true
          if vTrim.startsWith "Bearer " then
            authBearer := some (vTrim.drop 7).trimAscii.toString
  return .ok (headers, seenContentLen, authBearer)

/--
  Zero-copy bounded HTTP/1.1 request parser over `raw : ByteArray`, returning `(HttpRequest, consumedBytes)`
  so pipelined / keep-alive connections can slice off `raw.extract consumedBytes raw.size` without losing
  subsequent requests. Gated by `leansys_check_http_bounds` and constant-time `ctEqString` bearer verification.
-/
def parseRequestPrefix (raw : ByteArray) (expectedBearer? : Option String := none)
    (allowTrailingBytes : Bool := false) : Except String (HttpRequest × Nat) := do
  let some bodyStart := findHeaderEnd? raw
    | .error "missing_header_terminator"
  if bodyStart - 4 > maxHttpHeaderBytes then
    .error "headers_too_large"
  let rootSlice := ByteSlice.ofByteArray raw
  let some headSlice := ByteSlice.subSlice? rootSlice 0 (bodyStart - 4)
    | .error "invalid_header_slice"
  let some headStr := String.fromUTF8? headSlice.toByteArray
    | .error "invalid_utf8_headers"
  let lines := headStr.splitOn "\r\n"
  match lines with
  | [] => .error "empty_request_line"
  | reqLine :: hdrLines =>
    let parts := reqLine.trimAscii.toString.splitOn " "
    let (method, path, proto) ← match parts with
      | [m, p, v] => .ok (m.trimAscii.toString, p.trimAscii.toString, v.trimAscii.toString)
      | _ => .error "malformed_request_line"
    if proto != "HTTP/1.1" && proto != "HTTP/1.0" then
      .error "unsupported_http_version"
    if path.isEmpty || !path.startsWith "/" then
      .error "malformed_request_target"
    if method != "GET" && method != "POST" && method != "HEAD" && method != "PUT" &&
       method != "DELETE" && method != "PATCH" && method != "OPTIONS" then
      .error s!"unsupported_method:{method}"
    let (headers, contentLen?, authBearer) ← parseValidatedHeaders hdrLines
    let declContentLen := contentLen?.getD 0
    let availTotalBody := raw.size - bodyStart
    if availTotalBody < declContentLen then
      .error "content_length_mismatch"
    else if !allowTrailingBytes && availTotalBody != declContentLen then
      .error "content_length_mismatch"
    else
      let framedBodyLen := if allowTrailingBytes then declContentLen else availTotalBody
      let authOk : UInt8 := match expectedBearer? with
        | none => 1
        | some reqTok =>
          match authBearer with
          | some presented => if ctEqString presented reqTok then 1 else 0
          | none => 0
      if checkHttpBounds headers.size.toUInt32 declContentLen.toUInt64 framedBodyLen.toUInt64 authOk != 1 then
        if authOk == 0 then .error "unauthorized_bearer_token"
        else if headers.size > 32 then .error "too_many_headers"
        else if declContentLen > maxHttpBodyBytes then .error "payload_too_large"
        else .error "content_length_mismatch"
      else
        let some bodySlice := ByteSlice.subSlice? rootSlice bodyStart declContentLen
          | .error "invalid_body_slice"
        let req : HttpRequest := {
          method := method
          path := path
          version := proto
          headers := headers
          contentLength := declContentLen
          authBearer := authBearer
          bodySlice := bodySlice
        }
        .ok (req, bodyStart + declContentLen)

/--
  Zero-copy bounded HTTP/1.1 request parser over an exact single-request `raw : ByteArray`,
  gated by `leansys_check_http_bounds`.
-/
def parseRequest (raw : ByteArray) (expectedBearer? : Option String := none) : Except String HttpRequest := do
  let (req, _) ← parseRequestPrefix raw expectedBearer? false
  return req

/-- Map a framing/validation error code to its canonical HTTP status code. -/
def statusForParseError (errMsg : String) : Nat :=
  if errMsg == "unauthorized_bearer_token" then 401
  else if errMsg == "payload_too_large" then 413
  else if errMsg == "headers_too_large" || errMsg == "too_many_headers" then 431
  else if errMsg == "request_timeout" then 408
  else 400

/-- Read one complete bounded HTTP/1.1 request from socket `fd` starting from `initialCarry`
    (leftover bytes from a previous pipelined keep-alive request), looping `pollReadable` + `readStreamChunk`
    until `\r\n\r\n` and all `Content-Length` body bytes arrive or `timeoutMs` expires.
    Returns `.ok (req, remainingCarry)` on success. -/
def readHttpRequestStream (fd : Fd) (initialCarry : ByteArray := ByteArray.empty)
    (expectedBearer? : Option String := none) (timeoutMs : UInt32 := 2000) :
    IO (Except String (HttpRequest × ByteArray)) := do
  let tStart ← IO.monoNanosNow
  let budgetMs : Nat := Nat.max 50 timeoutMs.toNat
  let mut buf := initialCarry

  -- Phase 1: Accumulate until `\r\n\r\n` (enforcing `maxHttpHeaderBytes = 32 KiB`)
  while (findHeaderEnd? buf).isNone do
    if buf.size > maxHttpHeaderBytes + 4 then
      return .error "headers_too_large"
    let now ← IO.monoNanosNow
    let elapsedMs := (now - tStart) / 1000000
    if elapsedMs >= budgetMs then
      return .error (if buf.isEmpty then "empty_socket_read" else "request_timeout")
    let remMs : UInt32 := (budgetMs - elapsedMs).toUInt32
    match ← pollReadable fd remMs with
    | .error .eagain =>
      return .error (if buf.isEmpty then "empty_socket_read" else "request_timeout")
    | .error _ =>
      return .error "socket_poll_error"
    | .ok () =>
      let chunk ← readStreamChunk fd 16384
      if chunk.isEmpty then
        return .error (if buf.isEmpty then "empty_socket_read" else "missing_header_terminator")
      buf := if buf.isEmpty then chunk else buf ++ chunk

  let some bodyStart := findHeaderEnd? buf
    | return .error "missing_header_terminator"
  if bodyStart - 4 > maxHttpHeaderBytes then
    return .error "headers_too_large"

  -- Validate headers early before allocating/reading body bytes
  let some headStr := String.fromUTF8? (buf.extract 0 (bodyStart - 4))
    | return .error "invalid_utf8_headers"
  let hdrLines := (headStr.splitOn "\r\n").drop 1
  let expectedBody ← match parseValidatedHeaders hdrLines with
    | .error e => return .error e
    | .ok (_, cl?, _) => pure (cl?.getD 0)

  -- Phase 2: Loop `pollReadable` + `readStreamChunk` until `expectedBody` bytes are buffered
  while buf.size - bodyStart < expectedBody do
    let now ← IO.monoNanosNow
    let elapsedMs := (now - tStart) / 1000000
    if elapsedMs >= budgetMs then
      return .error "request_timeout"
    let remMs : UInt32 := (budgetMs - elapsedMs).toUInt32
    match ← pollReadable fd remMs with
    | .error .eagain =>
      return .error "request_timeout"
    | .error _ =>
      return .error "socket_poll_error"
    | .ok () =>
      let missing := expectedBody - (buf.size - bodyStart)
      let chunk ← readStreamChunk fd (Nat.min missing 65536)
      if chunk.isEmpty then
        return .error "content_length_mismatch"
      buf := buf ++ chunk

  match parseRequestPrefix buf expectedBearer? true with
  | .error e => return .error e
  | .ok (req, consumed) =>
    let carry := if consumed < buf.size then buf.extract consumed buf.size else ByteArray.empty
    return .ok (req, carry)

/-- Read an entire bounded HTTP/1.1 request from a connected socket `fd` (single-request wrapper). -/
def readHttpRequestFromFd (fd : Fd) (expectedBearer? : Option String := none)
    (timeoutMs : UInt32 := 2000) : IO (Except String HttpRequest) := do
  match ← readHttpRequestStream fd ByteArray.empty expectedBearer? timeoutMs with
  | .error e => return .error e
  | .ok (req, _) => return .ok req

/-- Handle a single accepted client socket connection and close `clientFd` deterministically. -/
def serveSingleConnection (clientFd : Fd) (expectedBearer? : Option String)
    (handler : HttpRequest → IO HttpResponse) (timeoutMs : UInt32 := 2000) : IO Unit := do
  try
    let resp ← match ← readHttpRequestFromFd clientFd expectedBearer? timeoutMs with
      | .ok req => handler req
      | .error errMsg =>
        let code := statusForParseError errMsg
        pure (HttpResponse.json code s!"\{\"ok\":false,\"error\":\"{errMsg}\"}")
    discard <| writeAll clientFd resp.toWireBytes false
  finally
    discard <| closeFd clientFd

/-- Accept and serve up to `maxRequests` on an already-bound `listenFd` (`maxRequests = 0` runs indefinitely). -/
def serveLoop (listenFd : Fd) (maxRequests : Nat := 0) (timeoutMs : UInt32 := 2000)
    (expectedBearer? : Option String := none)
    (handler : HttpRequest → IO HttpResponse) : IO Unit := do
  let mut served := 0
  while maxRequests == 0 || served < maxRequests do
    match ← tcpAcceptPoll listenFd timeoutMs with
    | .ok clientFd =>
      serveSingleConnection clientFd expectedBearer? handler timeoutMs
      served := served + 1
    | .error .eagain =>
      if maxRequests > 0 then break
    | .error _ =>
      if maxRequests > 0 then break

/-- Strict HTTP/1.x status line check: `HTTP/1.1 ` or `HTTP/1.0 `, a 3-digit status code, then end or `SP`. -/
def isValidStatusLine (line : String) : Bool :=
  let b := line.toUTF8
  let isDigit (i : Nat) : Bool := let c := b.get! i; 48 ≤ c && c ≤ 57
  (line.startsWith "HTTP/1.1 " || line.startsWith "HTTP/1.0 ") && b.size ≥ 12 &&
    isDigit 9 && isDigit 10 && isDigit 11 && (b.size == 12 || b.get! 12 == 32)

/-- Panic-free UTF-8 decoding of a framed response body (`.error .einval` on invalid UTF-8). -/
def decodeResponseBody (bodyBytes : ByteArray) : SysResult String :=
  match String.fromUTF8? bodyBytes with
  | some s => .ok s
  | none => .error .einval

/-- Perform an HTTP/1.1 client request to `host:port`, looping `pollReadable` + `readStreamChunk`
    until `\r\n\r\n` and all declared `Content-Length` response body bytes arrive (or clean EOF when
    no `Content-Length` is declared). Fails closed on deadline expiry (`.error .eagain`), socket poll
    errors, malformed status line/response framing/headers or non-UTF-8 body (`.error .einval`), an
    undeclared-length body exceeding `maxHttpBodyBytes` (`.error .einval`), or premature EOF before headers
    or declared `Content-Length` (`.error .eio`). Never panics on untrusted response bytes. -/
def httpClientRequest (host : String) (port : UInt16) (method : String) (path : String)
    (body : ByteSlice) (bearerToken? : Option String := none) (timeoutMs : UInt32 := 3000) :
    IO (SysResult String) := do
  match ← tcpConnect host port with
  | .error e => pure (.error e)
  | .ok fd =>
    try
      let authHdr := match bearerToken? with
        | some tok => s!"Authorization: Bearer {tok}\r\n"
        | none => ""
      let reqHead :=
        s!"{method} {path} HTTP/1.1\r\n" ++
        s!"Host: {host}:{port}\r\n" ++
        "Content-Type: application/json\r\n" ++
        authHdr ++
        s!"Content-Length: {body.len}\r\n" ++
        "Connection: close\r\n\r\n"
      let wire := reqHead.toUTF8 ++ body.toByteArray
      match ← writeAll fd wire false with
      | .error e => pure (.error e)
      | .ok _ =>
        let t0 ← IO.monoNanosNow
        let budgetMs := Nat.max 50 timeoutMs.toNat
        let mut respBuf := ByteArray.empty
        let mut hdrEnd? : Option Nat := none
        let mut targetTotal : Option Nat := none
        let mut eof := false
        let mut ioErr? : Option Errno := none
        while !eof && ioErr?.isNone do
          match targetTotal with
          | some tot =>
            if respBuf.size >= tot then break
          | none => pure ()
          if hdrEnd?.isNone && respBuf.size > maxHttpHeaderBytes + 4 then
            ioErr? := some .einval
            break
          if let some bStart := hdrEnd? then
            if targetTotal.isNone && respBuf.size - bStart > maxHttpBodyBytes then
              ioErr? := some .einval
              break
          let now ← IO.monoNanosNow
          let elapsedMs := (now - t0) / 1000000
          if elapsedMs >= budgetMs then
            ioErr? := some .eagain
            break
          match ← pollReadable fd (budgetMs - elapsedMs).toUInt32 with
          | .error e =>
            ioErr? := some e
            break
          | .ok () =>
            let chunk ← readStreamChunk fd 65536
            if chunk.isEmpty then
              eof := true
            else
              respBuf := if respBuf.isEmpty then chunk else respBuf ++ chunk
              if hdrEnd?.isNone then
                if let some bStart := findHeaderEnd? respBuf then
                  if bStart - 4 > maxHttpHeaderBytes then
                    ioErr? := some .einval
                  else
                    match String.fromUTF8? (respBuf.extract 0 (bStart - 4)) with
                    | none => ioErr? := some .einval
                    | some headStr =>
                      match headStr.splitOn "\r\n" with
                      | [] => ioErr? := some .einval
                      | statusLine :: hdrLines =>
                        if !isValidStatusLine statusLine then
                          ioErr? := some .einval
                        else
                          match parseValidatedHeaders hdrLines with
                          | .error _ => ioErr? := some .einval
                          | .ok (_, cl?, _) =>
                            hdrEnd? := some bStart
                            if let some cl := cl? then
                              targetTotal := some (bStart + cl)
        match ioErr? with
        | some e => pure (.error e)
        | none =>
          match hdrEnd? with
          | none => pure (.error .eio)
          | some bStart =>
            match targetTotal with
            | some tot =>
              if respBuf.size < tot then
                pure (.error .eio)
              else
                pure (decodeResponseBody (respBuf.extract bStart tot))
            | none =>
              if respBuf.size - bStart > maxHttpBodyBytes then
                pure (.error .einval)
              else
                pure (decodeResponseBody (respBuf.extract bStart respBuf.size))
    finally
      discard <| closeFd fd


/-! ## `AF_UNIX` HTTP/1.1 Client (`requestUnix`) & Zero-Copy `BorrowedSlice` / `ByteSource` Request Parser -/

/-- Execute an HTTP/1.1 request over an already-connected socket descriptor `fd` (closing `fd` on exit). -/
def httpClientRequestOnFd (fd : Fd) (hostHeader : String) (method : String) (path : String)
    (body : ByteSource) (bearerToken? : Option String := none) (timeoutMs : UInt32 := 3000) :
    IO (SysResult String) := do
  try
    let authHdr := match bearerToken? with
      | some tok => s!"Authorization: Bearer {tok}\r\n"
      | none => ""
    let bodyBytes := body.toByteArray
    let reqHead :=
      s!"{method} {path} HTTP/1.1\r\n" ++
      s!"Host: {hostHeader}\r\n" ++
      "Content-Type: application/json\r\n" ++
      authHdr ++
      s!"Content-Length: {bodyBytes.size}\r\n" ++
      "Connection: close\r\n\r\n"
    let wire := reqHead.toUTF8 ++ bodyBytes
    match ← writeAll fd wire false with
    | .error e => pure (.error e)
    | .ok _ =>
      let t0 ← IO.monoNanosNow
      let budgetMs := Nat.max 50 timeoutMs.toNat
      let mut respBuf := ByteArray.empty
      let mut hdrEnd? : Option Nat := none
      let mut targetTotal : Option Nat := none
      let mut eof := false
      let mut ioErr? : Option Errno := none
      while !eof && ioErr?.isNone do
        match targetTotal with
        | some tot => if respBuf.size >= tot then break
        | none => pure ()
        if hdrEnd?.isNone && respBuf.size > maxHttpHeaderBytes + 4 then
          ioErr? := some .einval; break
        if let some bStart := hdrEnd? then
          if targetTotal.isNone && respBuf.size - bStart > maxHttpBodyBytes then
            ioErr? := some .einval; break
        let now ← IO.monoNanosNow
        let elapsedMs := (now - t0) / 1000000
        if elapsedMs >= budgetMs then
          ioErr? := some .eagain; break
        match ← pollReadable fd (budgetMs - elapsedMs).toUInt32 with
        | .error e => ioErr? := some e; break
        | .ok () =>
          let chunk ← readStreamChunk fd 65536
          if chunk.isEmpty then
            eof := true
          else
            respBuf := if respBuf.isEmpty then chunk else respBuf ++ chunk
            if hdrEnd?.isNone then
              if let some bStart := findHeaderEnd? respBuf then
                if bStart - 4 > maxHttpHeaderBytes then
                  ioErr? := some .einval
                else
                  match String.fromUTF8? (respBuf.extract 0 (bStart - 4)) with
                  | none => ioErr? := some .einval
                  | some headStr =>
                    match headStr.splitOn "\r\n" with
                    | [] => ioErr? := some .einval
                    | statusLine :: hdrLines =>
                      if !isValidStatusLine statusLine then
                        ioErr? := some .einval
                      else
                        match parseValidatedHeaders hdrLines with
                        | .error _ => ioErr? := some .einval
                        | .ok (_, cl?, _) =>
                          hdrEnd? := some bStart
                          if let some cl := cl? then
                            targetTotal := some (bStart + cl)
      match ioErr? with
      | some e => pure (.error e)
      | none =>
        match hdrEnd? with
        | none => pure (.error .eio)
        | some bStart =>
          match targetTotal with
          | some tot =>
            if respBuf.size < tot then pure (.error .eio)
            else pure (decodeResponseBody (respBuf.extract bStart tot))
          | none =>
            if respBuf.size - bStart > maxHttpBodyBytes then pure (.error .einval)
            else pure (decodeResponseBody (respBuf.extract bStart respBuf.size))
  finally
    discard <| closeFd fd

/-- Execute a bounded HTTP/1.1 client request over an `AF_UNIX` domain socket (`socketPath`)
    gated by `leansys_verify_unix_path_bounds` (e.g. Docker / Podman / Firecracker / local sidecar IPC). -/
def requestUnix (socketPath : String) (method : String) (path : String)
    (body : ByteSlice := ByteSlice.ofByteArray ByteArray.empty)
    (bearerToken? : Option String := none) (timeoutMs : UInt32 := 3000) :
    IO (SysResult String) := do
  match ← unixConnect socketPath with
  | .error e => pure (.error e)
  | .ok fd => httpClientRequestOnFd fd "localhost" method path (ByteSource.ofByteSlice body) bearerToken? timeoutMs

/-- Zero-copy HTTP/1.1 request envelope whose `bodySource` remains a `ByteSource` (`BorrowedSlice` or `ByteSlice`). -/
structure BorrowedHttpRequest where
  method        : String
  path          : String
  headers       : Array (String × String)
  contentLength : Nat
  authBearer    : Option String
  bodySource    : ByteSource

private def findHeaderEndSource? (src : ByteSource) : Option Nat := Id.run do
  let n := src.size
  if n < 4 then return none
  for i in [0 : n - 3] do
    if src.getByteD i == 13 && src.getByteD (i + 1) == 10 &&
       src.getByteD (i + 2) == 13 && src.getByteD (i + 3) == 10 then
      return some (i + 4)
  return none

/-- Parse a bounded HTTP/1.1 request directly from a `ByteSource` (`BorrowedSlice` or `ByteSlice`)
    without copying the body payload into a `ByteArray`, gated by `leansys_check_http_bounds`. -/
def parseRequestSourcePrefix (src : ByteSource) (expectedBearer? : Option String := none)
    (allowTrailingBytes : Bool := false) : Except String (BorrowedHttpRequest × Nat) := do
  let some bodyStart := findHeaderEndSource? src
    | .error "missing_header_terminator"
  if bodyStart - 4 > maxHttpHeaderBytes then
    .error "headers_too_large"
  let some headSrc := src.subSource? 0 (bodyStart - 4)
    | .error "invalid_header_slice"
  let some headStr := String.fromUTF8? headSrc.toByteArray
    | .error "invalid_utf8_headers"
  match headStr.splitOn "\r\n" with
  | [] => .error "empty_request_line"
  | reqLine :: hdrLines =>
    let parts := reqLine.trimAscii.toString.splitOn " "
    let (method, path, proto) ← match parts with
      | [m, p, v] => .ok (m.trimAscii.toString, p.trimAscii.toString, v.trimAscii.toString)
      | _ => .error "malformed_request_line"
    if proto != "HTTP/1.1" && proto != "HTTP/1.0" then
      .error "unsupported_http_version"
    if path.isEmpty || !path.startsWith "/" then
      .error "malformed_request_target"
    if method != "GET" && method != "POST" && method != "HEAD" && method != "PUT" &&
       method != "DELETE" && method != "PATCH" && method != "OPTIONS" then
      .error s!"unsupported_method:{method}"
    let (headers, contentLen?, authBearer) ← parseValidatedHeaders hdrLines
    let declContentLen := contentLen?.getD 0
    let availTotalBody := src.size - bodyStart
    if availTotalBody < declContentLen then
      .error "content_length_mismatch"
    else if !allowTrailingBytes && availTotalBody != declContentLen then
      .error "content_length_mismatch"
    else
      let framedBodyLen := if allowTrailingBytes then declContentLen else availTotalBody
      let authOk : UInt8 := match expectedBearer? with
        | none => 1
        | some reqTok =>
          match authBearer with
          | some presented => if ctEqString presented reqTok then 1 else 0
          | none => 0
      if checkHttpBounds headers.size.toUInt32 declContentLen.toUInt64 framedBodyLen.toUInt64 authOk != 1 then
        if authOk == 0 then .error "unauthorized_bearer_token"
        else if headers.size > 32 then .error "too_many_headers"
        else if declContentLen > maxHttpBodyBytes then .error "payload_too_large"
        else .error "content_length_mismatch"
      else
        let some bodySrc := src.subSource? bodyStart declContentLen
          | .error "invalid_body_slice"
        .ok ({
          method := method
          path := path
          headers := headers
          contentLength := declContentLen
          authBearer := authBearer
          bodySource := bodySrc
        }, bodyStart + declContentLen)

/--Incremental non-blocking framing inspection: returns `.ok (some (req, remCarry))` when a full frame has
   arrived in `buf`, `.ok none` when more bytes are still needed without violating header/body caps,
   or `.error reason` when framing/caps/auth fail immediately. -/
def tryParseIncremental (buf : ByteArray) (expectedBearer? : Option String := none) :
    Except String (Option (HttpRequest × ByteArray)) := do
  match findHeaderEnd? buf with
  | none =>
    if buf.size > maxHttpHeaderBytes + 4 then
      .error "headers_too_large"
    else
      .ok none
  | some bStart =>
    if bStart - 4 > maxHttpHeaderBytes then
      .error "headers_too_large"
    else
      let some headStr := String.fromUTF8? (buf.extract 0 (bStart - 4))
        | .error "invalid_utf8_headers"
      match headStr.splitOn "\r\n" with
      | [] => .error "empty_request_line"
      | _ :: hdrLines =>
        let (_, cl?, _) ← parseValidatedHeaders hdrLines
        let declCl := cl?.getD 0
        if declCl > maxHttpBodyBytes then
          .error "payload_too_large"
        else if buf.size < bStart + declCl then
          .ok none
        else
          let (req, consumed) ← parseRequestPrefix buf expectedBearer? true
          let rem := if consumed < buf.size then buf.extract consumed buf.size else ByteArray.empty
          .ok (some (req, rem))

/-! ## Parameterized Route Matching, Query-String Parsing, Chunked Responses & RFC 6455 Upgrade -/

/-- Strip any `?query` suffix from `rawTarget`, returning `(cleanPath, queryString)`. -/
def splitPathAndQuery (rawTarget : String) : String × String :=
  match rawTarget.splitOn "?" with
  | [] => ("", "")
  | [onlyPath] => (onlyPath, "")
  | p :: rest => (p, String.intercalate "?" rest)

@[inline]
private def pctNib? (b : UInt8) : Option UInt8 :=
  if 48 ≤ b && b ≤ 57 then some (b - 48)
  else if 65 ≤ b && b ≤ 70 then some (b - 55)
  else if 97 ≤ b && b ≤ 102 then some (b - 87)
  else none

/-- Percent-decode a URL query or path component (`%XX` and `+` → `' '` when `plusAsSpace := true`). -/
def percentDecode (s : String) (plusAsSpace : Bool := false) : String := Id.run do
  let b := s.toUTF8
  let cap := b.size.toUInt64
  let mut out := ByteArray.emptyWithCapacity b.size
  let mut i : Nat := 0
  while verifySliceBounds i.toUInt64 1 cap == 1 do
    let c := b.get! i
    if c == 37 && verifySliceBounds i.toUInt64 3 cap == 1 then -- '%'
      match pctNib? (b.get! (i + 1)), pctNib? (b.get! (i + 2)) with
      | some hi, some lo =>
        out := out.push ((hi <<< 4) ||| lo)
        i := i + 3
      | _, _ =>
        out := out.push c
        i := i + 1
    else if plusAsSpace && c == 43 then -- '+'
      out := out.push 32
      i := i + 1
    else
      out := out.push c
      i := i + 1
  return String.fromUTF8? out |>.getD s

/-- Parse a URL query string (`a=1&b=hello%20world`, leading `?a=1`, or `/path?a=1`) into `(key, value)` pairs (bounded `≤ 64` params),
    preserving literal `?` characters inside raw query values (`q=what?ever&limit=2`). -/
def parseQueryParams (rawQueryOrTarget : String) : Array (String × String) := Id.run do
  let q :=
    if rawQueryOrTarget.startsWith "/" then
      (splitPathAndQuery rawQueryOrTarget).2
    else if rawQueryOrTarget.startsWith "?" then
      (rawQueryOrTarget.drop 1).toString
    else
      rawQueryOrTarget
  if q.isEmpty then return #[]
  let parts := q.splitOn "&"
  let mut out : Array (String × String) := #[]
  for part in parts do
    if verifySliceBounds out.size.toUInt64 1 64 != 1 then break
    if !part.isEmpty then
      match part.splitOn "=" with
      | [] => pure ()
      | [kOnly] => out := out.push (percentDecode kOnly true, "")
      | k :: rest => out := out.push (percentDecode k true, percentDecode (String.intercalate "=" rest) true)
  return out

/-- Match a request path against a parameterized route pattern (e.g. `"/api/missions/:id/events"`),
    ignoring any `?query` suffix and rejecting empty or `..` traversal parameter segments.
    Returns `some #[("id", "m-123")]` on match, or `none` on mismatch. -/
def matchRoutePattern? (pattern : String) (reqTarget : String) : Option (Array (String × String)) := Id.run do
  let (cleanPath, _) := splitPathAndQuery reqTarget
  let patSegs := (pattern.splitOn "/").filter (!·.isEmpty)
  let reqSegs := (cleanPath.splitOn "/").filter (!·.isEmpty)
  if patSegs.length != reqSegs.length then
    return none
  let mut params : Array (String × String) := #[]
  let mut pairs := patSegs.zip reqSegs
  while !pairs.isEmpty do
    match pairs with
    | [] => break
    | (pSeg, rSeg) :: rest =>
      pairs := rest
      if pSeg.startsWith ":" then
        let pName := (pSeg.drop 1).toString
        let decoded := percentDecode rSeg false
        if pName.isEmpty || decoded.isEmpty || decoded == "." || decoded == ".." ||
           (decoded.splitOn "/").length > 1 then
          return none
        params := params.push (pName, decoded)
      else if pSeg != rSeg then
        return none
  return some params

/-- Case-insensitive lookup of a single header value on `HttpRequest`. -/
def HttpRequest.findHeader? (req : HttpRequest) (name : String) : Option String := Id.run do
  for (k, v) in req.headers do
    if asciiEqIgnoreCase k name then
      return some v
  return none

/-- Encode a single HTTP/1.1 `Transfer-Encoding: chunked` body chunk (`<hexLen>\r\n<bytes>\r\n`),
    or the terminal `0\r\n\r\n` chunk when `chunk.isEmpty`. -/
def encodeHttpChunk (chunk : ByteSlice) : ByteArray :=
  if chunk.len == 0 then
    "0\r\n\r\n".toUTF8
  else
    let hexChars := "0123456789abcdef".toUTF8
    let hexStr : String := Id.run do
      let mut n := chunk.len
      let mut rev : List UInt8 := []
      while n > 0 do
        rev := hexChars.get! (n &&& 0xF) :: rev
        n := n >>> 4
      String.fromUTF8! (ByteArray.mk rev.toArray)
    (hexStr ++ "\r\n").toUTF8 ++ chunk.toByteArray ++ "\r\n".toUTF8

/-- One step of a chunked-body walk: payload window, bytes consumed so far, cursor after the chunk. -/
private structure ChunkStep where
  off : Nat
  len : Nat
  total : Nat
  next : Nat

/-- Shared chunked-body walker. Both the owning decoder and the borrowed decoder call this,
    so they accept and reject the same bytes. Payload bytes are not copied here. -/
private def walkChunks (raw : ByteArray) (maxBytes : Nat) : Option (Array ChunkStep) := Id.run do
  let cap := raw.size.toUInt64
  let mut p : Nat := 0
  let mut total : Nat := 0
  let mut steps : Array ChunkStep := #[]
  while verifySliceBounds p.toUInt64 2 cap == 1 do
    let mut crlf : Option Nat := none
    let mut scan := p
    while verifySliceBounds scan.toUInt64 2 cap == 1 do
      if raw.get! scan == 13 && raw.get! (scan + 1) == 10 then
        crlf := some scan
        break
      scan := scan + 1
    let some lineEnd := crlf | return none
    if lineEnd == p || verifySliceBounds p.toUInt64 (lineEnd - p).toUInt64 cap != 1 ||
       verifySliceBounds 0 (lineEnd - p).toUInt64 64 != 1 then return none
    let mut chunkLen : Nat := 0
    let mut digitsSeen := false
    let mut idx := p
    while verifySliceBounds idx.toUInt64 1 lineEnd.toUInt64 == 1 do
      let b := raw.get! idx
      if b == 59 then break
      match pctNib? b with
      | some nib =>
        digitsSeen := true
        chunkLen := (chunkLen <<< 4) + nib.toNat
        if verifySliceBounds 0 chunkLen.toUInt64 maxBytes.toUInt64 != 1 then return none
      | none => return none
      idx := idx + 1
    if !digitsSeen then return none
    p := lineEnd + 2
    if chunkLen == 0 then
      let mut tp := p
      let mut trailerLines : Nat := 0
      while verifySliceBounds tp.toUInt64 2 cap == 1 do
        if raw.get! tp == 13 && raw.get! (tp + 1) == 10 then
          return some steps
        if verifySliceBounds trailerLines.toUInt64 1 64 != 1 then
          return none
        let mut tEnd : Option Nat := none
        let mut j := tp
        while verifySliceBounds j.toUInt64 2 cap == 1 do
          if raw.get! j == 13 && raw.get! (j + 1) == 10 then
            tEnd := some j
            break
          j := j + 1
        let some te := tEnd | return none
        if verifySliceBounds tp.toUInt64 (te - tp).toUInt64 cap != 1 ||
           verifySliceBounds 0 (te - tp).toUInt64 8192 != 1 then return none
        let mut colonAt : Option Nat := none
        let mut k := tp
        while verifySliceBounds k.toUInt64 1 te.toUInt64 == 1 do
          let b := raw.get! k
          if b == 58 && colonAt.isNone then colonAt := some k
          if b < 0x20 && b != 9 then return none
          k := k + 1
        let some cIdx := colonAt | return none
        if cIdx == tp then return none
        trailerLines := trailerLines + 1
        tp := te + 2
      return none
    if verifySliceBounds total.toUInt64 chunkLen.toUInt64 maxBytes.toUInt64 != 1 ||
       verifySliceBounds p.toUInt64 (chunkLen + 2).toUInt64 cap != 1 then
      return none
    if raw.get! (p + chunkLen) != 13 || raw.get! (p + chunkLen + 1) != 10 then
      return none
    steps := steps.push { off := p, len := chunkLen, total := total, next := p + chunkLen + 2 }
    total := total + chunkLen
    p := p + chunkLen + 2
  return none

private def chunkSpan (raw : ByteArray) (st : ChunkStep) : LeanSys.Posix.ByteSlice :=
  { ba := raw, off := st.off, len := st.len }

private def catSpans (spans : List LeanSys.Posix.ByteSlice) : ByteArray :=
  spans.foldl (fun acc s => acc ++ s.toByteArray) ByteArray.empty

/-- Decode a complete HTTP/1.1 `Transfer-Encoding: chunked` response body (rejecting chunks exceeding `maxBytes`). -/
def decodeChunkedBody? (raw : ByteArray) (maxBytes : Nat := maxHttpBodyBytes) : Option ByteArray :=
  (walkChunks raw maxBytes).map fun steps => catSpans ((steps.toList.map (chunkSpan raw)))

/-- Check whether a comma-separated HTTP header value contains case-insensitive token `needle`. -/
private def headerContainsTokenCI (hdrVal : String) (needle : String) : Bool := Id.run do
  for part in hdrVal.splitOn "," do
    if asciiEqIgnoreCase part.trimAscii.toString needle then
      return true
  return false

/-- Validate an incoming RFC 6455 §4.2.1 `Sec-WebSocket-Key` (24-char Base64 encoding of a 16-byte nonce ending in `==`). -/
private def isValidSecWebSocketKey (k : String) : Bool := Id.run do
  let b := k.toUTF8
  if verifySliceBounds 0 24 b.size.toUInt64 != 1 || verifySliceBounds 0 b.size.toUInt64 24 != 1 then
    return false
  if b.get! 22 != 61 || b.get! 23 != 61 then return false
  let isB64 (c : UInt8) : Bool :=
    (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || (48 ≤ c && c ≤ 57) || c == 43 || c == 47
  for i in [0:22] do
    if !isB64 (b.get! i) then return false
  -- 22nd Base64 char encodes 2 payload bits + 4 zero padding bits (`A`, `Q`, `g`, `w`)
  let c21 := b.get! 21
  return c21 == 65 || c21 == 81 || c21 == 103 || c21 == 119

/-- Validate an incoming HTTP/1.1 RFC 6455 WebSocket upgrade request (`GET`, `Connection: Upgrade`,
    `Upgrade: websocket`, `Sec-WebSocket-Version: 13`, valid 16-byte Base64 `Sec-WebSocket-Key`,
    no duplicate singleton handshake headers, and offered `Sec-WebSocket-Protocol` match)
    and build the `101 Switching Protocols` wire response. -/
def buildWebSocketUpgradeResponse? (req : HttpRequest) (protocol? : Option String := none) : Option ByteArray := do
  if req.method != "GET" || req.version != "HTTP/1.1" then none
  -- Reject duplicate singleton WebSocket handshake headers
  let mut keyCount : Nat := 0
  let mut verCount : Nat := 0
  let mut connUpgrade := false
  let mut upgWebsocket := false
  let mut offeredProtos : Array String := #[]
  for (hk, hv) in req.headers do
    if asciiEqIgnoreCase hk "sec-websocket-key" then keyCount := keyCount + 1
    else if asciiEqIgnoreCase hk "sec-websocket-version" then verCount := verCount + 1
    else if asciiEqIgnoreCase hk "connection" then
      if headerContainsTokenCI hv "upgrade" then connUpgrade := true
    else if asciiEqIgnoreCase hk "upgrade" then
      if headerContainsTokenCI hv "websocket" then upgWebsocket := true
    else if asciiEqIgnoreCase hk "sec-websocket-protocol" then
      for pTok in hv.splitOn "," do
        let t := pTok.trimAscii.toString
        if !t.isEmpty then offeredProtos := offeredProtos.push t
  if !connUpgrade || !upgWebsocket || keyCount != 1 || verCount != 1 then none
  let ver ← req.findHeader? "sec-websocket-version"
  if ver.trimAscii.toString != "13" then none
  let wsKey ← req.findHeader? "sec-websocket-key"
  let keyTrim := wsKey.trimAscii.toString
  if !isValidSecWebSocketKey keyTrim || hasHttpFieldControlByte keyTrim then none
  let acceptVal := LeanSys.WebSocket.computeAcceptKey keyTrim
  let protoHdr ← match protocol? with
    | none => some ""
    | some pr =>
      if pr.isEmpty || !isHttpToken pr || !offeredProtos.contains pr then none
      else some s!"Sec-WebSocket-Protocol: {pr}\r\n"
  some (
    "HTTP/1.1 101 Switching Protocols\r\n" ++
    "Upgrade: websocket\r\n" ++
    "Connection: Upgrade\r\n" ++
    s!"Sec-WebSocket-Accept: {acceptVal}\r\n" ++
    protoHdr ++
    "\r\n"
  ).toUTF8

/-! ## Wave 2c — exact `Transfer-Encoding: chunked` decoder (R1 / R2 / R3) -/

/-- The terminal chunk of a chunked body (`0\r\n\r\n`) as a byte list. -/
private def chunkTerminator : List UInt8 := [48, 13, 10, 13, 10]

/-- Split a byte list at the first CRLF, yielding the line before it and the remainder. -/
private def splitCRLF : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | c :: rest =>
    if c = 13 then
      match rest with
      | 10 :: rest' => some ([], rest')
      | _ => (splitCRLF rest).map fun p => (c :: p.1, p.2)
    else
      (splitCRLF rest).map fun p => (c :: p.1, p.2)

/-- Left-to-right hexadecimal scan of a chunk-size line, stopping at a `;` chunk extension. -/
private def parseHex (line : List UInt8) (acc : Nat) : Option Nat :=
  match line with
  | [] => some acc
  | c :: cs =>
    if c = 59 then some acc
    else
      match pctNib? c with
      | some nib => parseHex cs (acc * 16 + nib.toNat)
      | none => none

/-- Strict chunked loop: consumes chunks until the terminal zero-size chunk, then requires the
    remaining input to be exhausted exactly (no truncation, no trailing bytes). -/
private def decodeChunks : Nat → List UInt8 → List UInt8 → Option (List UInt8)
  | 0, _, _ => none
  | fuel + 1, rest, acc =>
    match splitCRLF rest with
    | none => none
    | some (line, rest') =>
      if line.isEmpty then none
      else
        match parseHex line 0 with
        | none => none
        | some k =>
          if k = 0 then
            match rest' with
            | 13 :: 10 :: [] => some acc
            | _ => none
          else
            match rest'.drop k with
            | 13 :: 10 :: rest'' => decodeChunks fuel rest'' (acc ++ rest'.take k)
            | _ => none

/-- Exact chunked-body decoder (zero-copy target). Unlike shipped `decodeChunkedBody?`
    (`LeanSys/Http.lean:852-894`), which returns at the terminator, this returns `none` on
    truncation and on any trailing byte after the final empty line. -/
def decodeChunkedExact? (raw : LeanSys.Posix.ByteSlice) : Option ByteArray :=
  let ba := raw.toByteArray
  (decodeChunks (ba.data.toList.length + 1) ba.data.toList []).map List.toByteArray

/-! ### Model of the encoder's hexadecimal size line -/

/-- The byte `encodeHttpChunk` emits for the low nibble of `n`. -/
private def hexByte (n : Nat) : UInt8 := "0123456789abcdef".toUTF8.get! (n &&& 15)

/-- Exact model of the encoder's hex-loop state `(n, rev)`. -/
private def hexLoopState (n : Nat) (rev : List UInt8) : Nat × List UInt8 :=
  match n with
  | 0 => (0, rev)
  | n + 1 => hexLoopState ((n + 1) >>> 4) (hexByte (n + 1) :: rev)
  termination_by n
  decreasing_by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_self (by omega) (by decide)

/-- The loop body elaborated inside `encodeHttpChunk`. -/
private def hexLoopBody (u : Unit) (s : Nat × List UInt8) : Id (ForInStep (Nat × List UInt8)) :=
  let _ := u
  if s.1 > 0 then ForInStep.yield (s.1 >>> 4, hexByte s.1 :: s.2) else ForInStep.done s

/-- One-step unfolding of a `while` loop over `Lean.Loop` in the `Id` monad. -/
private theorem forIn_loop_step {β : Type} (b : β) (f : Unit → β → Id (ForInStep β)) :
    ForIn.forIn (m := Id) (ρ := Lean.Loop) (α := Unit) Lean.Loop.mk b f =
      match f () b with
      | ForInStep.done v => v
      | ForInStep.yield v => ForIn.forIn (m := Id) Lean.Loop.mk v f := by
  exact Lean.Loop.forIn_eq_of_monadTail

private theorem forIn_hexLoop (n : Nat) (rev : List UInt8) :
    ForIn.forIn (m := Id) (ρ := Lean.Loop) (α := Unit) Lean.Loop.mk (n, rev) hexLoopBody
      = hexLoopState n rev := by
  induction n using Nat.strongRecOn generalizing rev with
  | ind n ih =>
    rw [forIn_loop_step]
    cases n with
    | zero => simp [hexLoopBody, hexLoopState]
    | succ k =>
      have hk : (k + 1) >>> 4 < k + 1 := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_self (by omega) (by decide)
      simp only [hexLoopBody, show k + 1 > 0 from by omega, ite_true]
      rw [ih ((k + 1) >>> 4) hk (hexByte (k + 1) :: rev)]
      rw [hexLoopState]

/-- Bytes `encodeHttpChunk` can emit on a size line: `'0'..'9'` and `'a'..'f'`. -/
private abbrev isEncoderHexByte (c : UInt8) : Prop :=
  c = 48 ∨ c = 49 ∨ c = 50 ∨ c = 51 ∨ c = 52 ∨ c = 53 ∨ c = 54 ∨ c = 55 ∨ c = 56 ∨ c = 57 ∨
  c = 97 ∨ c = 98 ∨ c = 99 ∨ c = 100 ∨ c = 101 ∨ c = 102

private theorem hexByte_isEncoderHexByte (n : Nat) : isEncoderHexByte (hexByte n) := by
  unfold hexByte
  have hk : n &&& 15 < 16 := by
    have hand : n &&& 15 = n % 16 := Nat.and_two_pow_sub_one_eq_mod n 4
    rw [hand]
    exact Nat.mod_lt n (by decide)
  generalize n &&& 15 = k at hk ⊢
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | 10 => decide
  | 11 => decide
  | 12 => decide
  | 13 => decide
  | 14 => decide
  | 15 => decide
  | k + 16 => omega

/-- Total nibble value of a byte, matching `pctNib?`. -/
private def nibVal (c : UInt8) : Nat :=
  match pctNib? c with
  | some v => v.toNat
  | none => 0

private theorem nibVal_hexByte (n : Nat) : nibVal (hexByte n) = n &&& 15 := by
  unfold hexByte nibVal
  have hk : n &&& 15 < 16 := by
    have hand : n &&& 15 = n % 16 := Nat.and_two_pow_sub_one_eq_mod n 4
    rw [hand]
    exact Nat.mod_lt n (by decide)
  generalize n &&& 15 = k at hk ⊢
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | 10 => decide
  | 11 => decide
  | 12 => decide
  | 13 => decide
  | 14 => decide
  | 15 => decide
  | k + 16 => omega

private theorem parseHex_cons_hex (c : UInt8) (cs : List UInt8) (acc : Nat)
    (h : isEncoderHexByte c) :
    parseHex (c :: cs) acc = parseHex cs (acc * 16 + nibVal c) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [parseHex, nibVal, pctNib?]

/-- Accumulator form of a hex-digit list's value (mirrors `parseHex`'s left-to-right scan). -/
private def hexValAux (acc : Nat) : List UInt8 → Nat
  | [] => acc
  | c :: cs => hexValAux (acc * 16 + nibVal c) cs

private theorem hexValAux_eq (acc : Nat) (l : List UInt8) :
    hexValAux acc l = acc * 16 ^ l.length + hexValAux 0 l := by
  induction l generalizing acc with
  | nil => simp [hexValAux]
  | cons c cs ih =>
    simp only [hexValAux, List.length_cons, Nat.pow_succ, Nat.zero_mul, Nat.zero_add]
    rw [ih (acc * 16 + nibVal c), ih (nibVal c)]
    simp only [Nat.add_mul, Nat.mul_assoc]
    rw [Nat.mul_comm 16 (16 ^ cs.length)]
    omega

private theorem parseHex_eq_some (l : List UInt8) (acc : Nat)
    (h : ∀ c ∈ l, isEncoderHexByte c) :
    parseHex l acc = some (hexValAux acc l) := by
  induction l generalizing acc with
  | nil => simp [parseHex, hexValAux]
  | cons c cs ih =>
    rw [parseHex_cons_hex c cs acc (h c (List.mem_cons_self ..))]
    exact ih (acc * 16 + nibVal c) (fun x hx => h x (List.mem_cons_of_mem c hx))

private theorem mod_div_mul16 (m X : Nat) : m % 16 * X + (m / 16) * (X * 16) = m * X := by
  have h : m % 16 + 16 * (m / 16) = m := by
    have := Nat.mod_add_div m 16
    omega
  calc m % 16 * X + (m / 16) * (X * 16)
      = m % 16 * X + (m / 16) * X * 16 := by rw [Nat.mul_assoc]
    _ = m % 16 * X + ((m / 16) * 16) * X := by rw [Nat.mul_right_comm (m / 16) X 16]
    _ = (m % 16 + (m / 16) * 16) * X := by rw [← Nat.add_mul]
    _ = (m % 16 + 16 * (m / 16)) * X := by rw [Nat.mul_comm (m / 16) 16]
    _ = m * X := by rw [h]

private theorem hexLoopState_val (n : Nat) (rev : List UInt8) :
    hexValAux 0 (hexLoopState n rev).2 = hexValAux 0 rev + n * 16 ^ rev.length := by
  induction n using Nat.strongRecOn generalizing rev with
  | ind n ih =>
    cases n with
    | zero => simp [hexLoopState]
    | succ k =>
      have hk : (k + 1) >>> 4 < k + 1 := by
        rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_self (by omega) (by decide)
      rw [hexLoopState]
      rw [ih ((k + 1) >>> 4) hk (hexByte (k + 1) :: rev)]
      simp only [hexValAux, List.length_cons, Nat.pow_succ, Nat.zero_mul, Nat.zero_add]
      rw [hexValAux_eq (nibVal (hexByte (k + 1))) rev, nibVal_hexByte]
      have hand : (k + 1) &&& 15 = (k + 1) % 16 := Nat.and_two_pow_sub_one_eq_mod (k + 1) 4
      have hsr : (k + 1) >>> 4 = (k + 1) / 16 := by rw [Nat.shiftRight_eq_div_pow]
      rw [hand, hsr]
      have harith := mod_div_mul16 (k + 1) (16 ^ rev.length)
      omega

private theorem hexLoopState_range (n : Nat) (rev : List UInt8)
    (h : ∀ c ∈ rev, isEncoderHexByte c) :
    ∀ c ∈ (hexLoopState n rev).2, isEncoderHexByte c := by
  induction n using Nat.strongRecOn generalizing rev with
  | ind n ih =>
    cases n with
    | zero => simpa [hexLoopState] using h
    | succ k =>
      have hk : (k + 1) >>> 4 < k + 1 := by
        rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_self (by omega) (by decide)
      rw [hexLoopState]
      exact ih ((k + 1) >>> 4) hk (hexByte (k + 1) :: rev)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hexByte_isEncoderHexByte (k + 1)
          · exact h x hx')

/-- The encoder's size line parses back to the chunk length. -/
private theorem parseHex_hexLoopState (n : Nat) (rev : List UInt8)
    (h : ∀ c ∈ rev, isEncoderHexByte c) :
    parseHex (hexLoopState n rev).2 0 = some (hexValAux 0 rev + n * 16 ^ rev.length) := by
  rw [parseHex_eq_some _ 0 (hexLoopState_range n rev h), hexLoopState_val]

private theorem hexLoopState_nil_ne_nil (n : Nat) (hn : n ≠ 0) : (hexLoopState n []).2 ≠ [] := by
  intro heq
  have hv := hexLoopState_val n []
  rw [heq] at hv
  simp [hexValAux] at hv
  omega

/-- Shape of `encodeHttpChunk` on a non-empty slice: the hex size line, the payload, and CRLF. -/
private theorem encodeHttpChunk_eq (chunk : ByteSlice) (h : chunk.len ≠ 0) :
    encodeHttpChunk chunk =
      (String.fromUTF8! (ByteArray.mk ((hexLoopState chunk.len []).2.toArray)) ++ "\r\n").toUTF8
        ++ chunk.toByteArray ++ "\r\n".toUTF8 := by
  unfold encodeHttpChunk
  split
  · rename_i h0
    simp at h0
    exact absurd h0 h
  · dsimp only []
    change (String.fromUTF8! (ByteArray.mk
              ((ForIn.forIn (m := Id) (ρ := Lean.Loop) (α := Unit) Lean.Loop.mk
                (chunk.len, ([] : List UInt8)) hexLoopBody).2.toArray)) ++ "\r\n").toUTF8
            ++ chunk.toByteArray ++ "\r\n".toUTF8 = _
    rw [forIn_hexLoop]

/-- `ByteArray.mk l.toArray` and `List.toByteArray l` are the same array. -/
private theorem byteArray_mk_toArray (l : List UInt8) :
    ByteArray.mk l.toArray = l.toByteArray :=
  ByteArray.ext (List.data_toByteArray (l := l)).symm

/-- Every single encoder hex byte is a valid one-byte UTF-8 sequence. -/
private theorem isValidUTF8_singleton_hex (c : UInt8) (h : isEncoderHexByte c) :
    ([c] : List UInt8).toByteArray.IsValidUTF8 := by
  unfold isEncoderHexByte at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

/-- A list of encoder hex bytes is valid UTF-8. -/
private theorem isValidUTF8_toByteArray_hex (l : List UInt8)
    (h : ∀ c ∈ l, isEncoderHexByte c) : l.toByteArray.IsValidUTF8 := by
  induction l with
  | nil => simp [List.toByteArray_nil, ByteArray.isValidUTF8_empty]
  | cons c cs ih =>
    rw [← List.singleton_append, List.toByteArray_append]
    exact ByteArray.IsValidUTF8.append
      (isValidUTF8_singleton_hex c (h c List.mem_cons_self))
      (ih (fun x hx => h x (List.mem_cons_of_mem c hx)))

/-- `String.fromUTF8!` on a valid byte array round-trips. -/
private theorem toUTF8_fromUTF8_bang (a : ByteArray) (hv : a.IsValidUTF8) :
    (String.fromUTF8! a).toUTF8 = a := by
  simp [String.fromUTF8!, hv]

/-- The encoder's hex string, decoded back, is exactly the reversed byte list. -/
private theorem hexStr_toUTF8 (_n : Nat) (rev : List UInt8)
    (h : ∀ c ∈ rev, isEncoderHexByte c) :
    (String.fromUTF8! (ByteArray.mk rev.toArray)).toByteArray = rev.toByteArray := by
  rw [byteArray_mk_toArray]
  exact toUTF8_fromUTF8_bang _ (isValidUTF8_toByteArray_hex rev h)

/-- `ByteSlice.ofByteArray` is the identity on `toByteArray`. -/
private theorem toByteArray_ofByteArray (ba : ByteArray) :
    (LeanSys.Posix.ByteSlice.ofByteArray ba).toByteArray = ba := by
  simp [LeanSys.Posix.ByteSlice.ofByteArray, LeanSys.Posix.ByteSlice.toByteArray]

/-- Encode a complete chunked body. `encodeHttpChunk` of an empty slice already emits the
    terminal `0\r\n\r\n`, so an empty body is that terminator once — never doubled. -/
def encodeChunked (body : ByteArray) : ByteArray :=
  if body.isEmpty then encodeHttpChunk (LeanSys.Posix.ByteSlice.ofByteArray ByteArray.empty)
  else encodeHttpChunk (LeanSys.Posix.ByteSlice.ofByteArray body) ++ encodeHttpChunk (LeanSys.Posix.ByteSlice.ofByteArray ByteArray.empty)

#eval encodeChunked ByteArray.empty == "0\r\n\r\n".toUTF8

/-! ### List-level characterization of `encodeChunked` -/

private theorem toList_data_toByteArray (l : List UInt8) : l.toByteArray.data.toList = l := by
  rw [List.data_toByteArray]

private theorem crlf_data_toList : ("\r\n".toByteArray).data.toList = [13, 10] := by decide

private theorem terminator_data_toList : ("0\r\n\r\n".toByteArray).data.toList = chunkTerminator := by
  decide

private theorem emptyChunk_eq :
    encodeHttpChunk (LeanSys.Posix.ByteSlice.ofByteArray ByteArray.empty) = "0\r\n\r\n".toUTF8 := by
  decide

/-- List-level model of `encodeChunked`. -/
private def encList (b : List UInt8) : List UInt8 :=
  if b = [] then chunkTerminator
  else (hexLoopState b.length []).2 ++ 13 :: 10 :: (b ++ 13 :: 10 :: chunkTerminator)

private theorem size_eq_zero_of_data_toList_nil (body : ByteArray)
    (hb : body.data.toList = []) : body.size = 0 := by
  have h1 : body.size = body.data.toList.length := by simp
  rw [hb] at h1
  exact h1.trans (by simp)

private theorem size_ne_zero_of_data_toList_ne_nil (body : ByteArray)
    (hb : body.data.toList ≠ []) : body.size ≠ 0 := by
  intro h0
  have h1 : body.size = body.data.toList.length := by simp
  rw [h0] at h1
  exact hb (List.eq_nil_of_length_eq_zero h1.symm)

private theorem encodeChunked_data_toList_empty (body : ByteArray)
    (hb : body.data.toList = []) : (encodeChunked body).data.toList = chunkTerminator := by
  have hbe : body = ByteArray.empty :=
    ByteArray.size_eq_zero_iff.mp (size_eq_zero_of_data_toList_nil body hb)
  subst hbe
  unfold encodeChunked
  have hie : (ByteArray.empty : ByteArray).isEmpty = true := by decide
  rw [hie]
  simp only [↓reduceIte]
  rw [emptyChunk_eq]
  simp only [String.toUTF8_eq_toByteArray, terminator_data_toList]

private theorem encodeChunked_data_toList_nonempty (body : ByteArray)
    (hb : body.data.toList ≠ []) :
    (encodeChunked body).data.toList =
      (hexLoopState body.data.toList.length []).2 ++
        13 :: 10 :: (body.data.toList ++ 13 :: 10 :: chunkTerminator) := by
  have hsz : body.size ≠ 0 := size_ne_zero_of_data_toList_ne_nil body hb
  unfold encodeChunked
  have hie : body.isEmpty = false := by simp [ByteArray.isEmpty, hsz]
  simp only [hie, Bool.false_eq_true, ↓reduceIte]
  rw [encodeHttpChunk_eq (LeanSys.Posix.ByteSlice.ofByteArray body) hsz]
  rw [toByteArray_ofByteArray, emptyChunk_eq]
  have hlen : (LeanSys.Posix.ByteSlice.ofByteArray body).len = body.size := rfl
  rw [hlen]
  simp only [ByteArray.toList_data_append, String.toUTF8_eq_toByteArray, String.toByteArray_append]
  rw [hexStr_toUTF8 body.size (hexLoopState body.size []).2
        (hexLoopState_range body.size [] (by simp))]
  rw [toList_data_toByteArray, crlf_data_toList, terminator_data_toList]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rfl

private theorem encodeChunked_data_toList (body : ByteArray) :
    (encodeChunked body).data.toList = encList body.data.toList := by
  unfold encList
  by_cases hb : body.data.toList = []
  · simp only [hb, ↓reduceIte]; exact encodeChunked_data_toList_empty body hb
  · simp only [hb, ↓reduceIte]; exact encodeChunked_data_toList_nonempty body hb

/-! ### `splitCRLF` reasoning -/

private theorem splitCRLF_cons_ne13 (c : UInt8) (rest : List UInt8) (h : c ≠ 13) :
    splitCRLF (c :: rest) = (splitCRLF rest).map (fun p => (c :: p.1, p.2)) := by
  simp [splitCRLF, h]

private theorem splitCRLF_eq_none_of_no13 (l : List UInt8) (h : ∀ c ∈ l, c ≠ 13) :
    splitCRLF l = none := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    rw [splitCRLF_cons_ne13 c cs (h c List.mem_cons_self),
        ih (fun x hx => h x (List.mem_cons_of_mem c hx))]
    rfl

private theorem splitCRLF_append_13_none (l : List UInt8) (h : ∀ c ∈ l, c ≠ 13) :
    splitCRLF (l ++ [13]) = none := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    rw [List.cons_append, splitCRLF_cons_ne13 c (cs ++ [13]) (h c List.mem_cons_self),
        ih (fun x hx => h x (List.mem_cons_of_mem c hx))]
    rfl

private theorem splitCRLF_append_crlf (l rest : List UInt8) (h : ∀ c ∈ l, c ≠ 13) :
    splitCRLF (l ++ 13 :: 10 :: rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    rw [List.cons_append, splitCRLF_cons_ne13 c (cs ++ 13 :: 10 :: rest) (h c List.mem_cons_self),
        ih (fun x hx => h x (List.mem_cons_of_mem c hx))]
    rfl


/-! ### `decodeChunks` reasoning -/

/-- The list shape of `encodeChunked` for a non-empty body. -/
private def encShape (b : List UInt8) : List UInt8 :=
  (hexLoopState b.length []).2 ++ 13 :: 10 :: (b ++ 13 :: 10 :: chunkTerminator)

private theorem decodeChunks_step (fuel : Nat) (rest acc : List UInt8) :
    decodeChunks (fuel + 1) rest acc =
      match splitCRLF rest with
      | none => none
      | some (line, rest') =>
        if line.isEmpty then none
        else
          match parseHex line 0 with
          | none => none
          | some k =>
            if k = 0 then
              match rest' with
              | 13 :: 10 :: [] => some acc
              | _ => none
            else
              match rest'.drop k with
              | 13 :: 10 :: rest'' => decodeChunks fuel rest'' (acc ++ rest'.take k)
              | _ => none := by
  cases fuel <;> rfl

private theorem decodeChunks_terminator_take (fuel : Nat) (acc : List UInt8) :
    ∀ j, j < 5 → decodeChunks fuel (chunkTerminator.take j) acc = none := by
  intro j hj
  by_cases h0 : j = 0
  · subst h0; cases fuel <;> rfl
  by_cases h1 : j = 1
  · subst h1; cases fuel <;> rfl
  by_cases h2 : j = 2
  · subst h2; cases fuel <;> rfl
  by_cases h3 : j = 3
  · subst h3; cases fuel <;> rfl
  by_cases h4 : j = 4
  · subst h4; cases fuel <;> rfl
  omega

private theorem decodeChunks_terminator (fuel : Nat) (acc : List UInt8) (hf : fuel ≥ 1) :
    decodeChunks fuel chunkTerminator acc = some acc := by
  cases fuel with
  | zero => omega
  | succ f => rfl

private theorem decodeChunks_terminator_append (fuel : Nat) (acc : List UInt8)
    (t : List UInt8) (ht : t ≠ []) :
    decodeChunks fuel (chunkTerminator ++ t) acc = none := by
  cases fuel with
  | zero => rfl
  | succ f =>
    cases t with
    | nil => exact absurd rfl ht
    | cons a as => rfl

/-- Shared facts about the encoder's hex size line. -/
private theorem hexLine_no13 (b : List UInt8) :
    ∀ c ∈ (hexLoopState b.length []).2, c ≠ 13 := by
  intro c hc
  have hh := hexLoopState_range b.length [] (by simp) c hc
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem hexLine_parse (b : List UInt8) :
    parseHex (hexLoopState b.length []).2 0 = some b.length := by
  have h := parseHex_hexLoopState b.length [] (by simp)
  simpa [hexValAux] using h

private theorem hexLine_ne_nil (b : List UInt8) (hb : b ≠ []) :
    (hexLoopState b.length []).2 ≠ [] :=
  hexLoopState_nil_ne_nil b.length (by simp [hb])

private theorem body_len_ne_zero (b : List UInt8) (hb : b ≠ []) : b.length ≠ 0 := by
  simp [hb]

private theorem splitCRLF_encShape (b : List UInt8) :
    splitCRLF (encShape b) = some ((hexLoopState b.length []).2, b ++ 13 :: 10 :: chunkTerminator) :=
  splitCRLF_append_crlf (hexLoopState b.length []).2 (b ++ 13 :: 10 :: chunkTerminator)
    (hexLine_no13 b)

private theorem splitCRLF_encShape_append (b t : List UInt8) :
    splitCRLF (encShape b ++ t)
      = some ((hexLoopState b.length []).2, (b ++ 13 :: 10 :: chunkTerminator) ++ t) := by
  unfold encShape
  rw [List.append_assoc]
  simp only [List.cons_append]
  exact splitCRLF_append_crlf (hexLoopState b.length []).2
    ((b ++ 13 :: 10 :: chunkTerminator) ++ t) (hexLine_no13 b)

private theorem encList_length (b : List UInt8) (hb : b ≠ []) :
    (encList b).length = (hexLoopState b.length []).2.length + b.length + 9 := by
  have h : encList b = encShape b := by simp only [encList, hb, ↓reduceIte, encShape]
  rw [h]
  simp only [encShape, List.length_append, List.length_cons, List.length_nil, chunkTerminator]
  omega

/-- **R1 core.** A non-empty encoding decodes back to the body. -/
private theorem decodeChunks_enc_nonempty (b : List UInt8) (hb : b ≠ [])
    (fuel : Nat) (acc : List UInt8) (hf : fuel ≥ 2) :
    decodeChunks fuel (encShape b) acc = some (acc ++ b) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 + 1 := ⟨fuel - 2, by omega⟩
  rw [decodeChunks_step (f + 1)]
  rw [splitCRLF_encShape b]
  simp only [List.isEmpty_eq_false_iff.mpr (hexLine_ne_nil b hb), Bool.false_eq_true, ↓reduceIte]
  rw [hexLine_parse b]
  simp only [body_len_ne_zero b hb, ↓reduceIte]
  have hd : (b ++ 13 :: 10 :: chunkTerminator).drop b.length = 13 :: 10 :: chunkTerminator :=
    List.drop_left (l₁ := b) (l₂ := 13 :: 10 :: chunkTerminator)
  have htk : (b ++ 13 :: 10 :: chunkTerminator).take b.length = b :=
    List.take_left (l₁ := b) (l₂ := 13 :: 10 :: chunkTerminator)
  rw [hd, htk]
  exact decodeChunks_terminator (f + 1) (acc ++ b) (by omega)

private theorem decodeChunks_enc (b : List UInt8)
    (fuel : Nat) (acc : List UInt8) (hf : fuel ≥ 2) :
    decodeChunks fuel (encList b) acc = some (acc ++ b) := by
  by_cases hb : b = []
  · subst hb
    simp only [encList, ↓reduceIte, List.append_nil]
    exact decodeChunks_terminator fuel acc (by omega)
  · have h : encList b = encShape b := by simp only [encList, hb, ↓reduceIte, encShape]
    rw [h]
    exact decodeChunks_enc_nonempty b hb fuel acc hf

/-- **R3 core.** Any non-empty suffix after a valid encoding yields `none`. -/
private theorem decodeChunks_enc_append_none_nonempty (b : List UInt8) (hb : b ≠ [])
    (t : List UInt8) (ht : t ≠ []) (fuel : Nat) (acc : List UInt8) (hf : fuel ≥ 2) :
    decodeChunks fuel (encShape b ++ t) acc = none := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 + 1 := ⟨fuel - 2, by omega⟩
  rw [decodeChunks_step (f + 1)]
  rw [splitCRLF_encShape_append b t]
  simp only [List.isEmpty_eq_false_iff.mpr (hexLine_ne_nil b hb), Bool.false_eq_true, ↓reduceIte]
  rw [hexLine_parse b]
  simp only [body_len_ne_zero b hb, ↓reduceIte]
  have hd : ((b ++ 13 :: 10 :: chunkTerminator) ++ t).drop b.length
      = (13 :: 10 :: chunkTerminator) ++ t := by
    rw [List.append_assoc]
    exact List.drop_left (l₁ := b) (l₂ := (13 :: 10 :: chunkTerminator) ++ t)
  have htk : ((b ++ 13 :: 10 :: chunkTerminator) ++ t).take b.length = b := by
    rw [List.append_assoc]
    exact List.take_left (l₁ := b) (l₂ := (13 :: 10 :: chunkTerminator) ++ t)
  rw [hd, htk]
  exact decodeChunks_terminator_append (f + 1) (acc ++ b) t ht

private theorem decodeChunks_enc_append_none (b t : List UInt8) (ht : t ≠ [])
    (fuel : Nat) (acc : List UInt8) (hf : fuel ≥ 2) :
    decodeChunks fuel (encList b ++ t) acc = none := by
  by_cases hb : b = []
  · subst hb
    simp only [encList, ↓reduceIte]
    exact decodeChunks_terminator_append fuel acc t ht
  · have h : encList b = encShape b := by simp only [encList, hb, ↓reduceIte, encShape]
    rw [h]
    exact decodeChunks_enc_append_none_nonempty b hb t ht fuel acc hf

/-- **R2 core.** Every proper prefix of a non-empty encoding yields `none`. -/
private theorem decodeChunks_enc_prefix_none_nonempty (b : List UInt8) (hb : b ≠ [])
    (fuel : Nat) (acc : List UInt8) (hf : fuel ≥ 1)
    (n : Nat) (hn : n < (encList b).length) :
    decodeChunks fuel ((encList b).take n) acc = none := by
  have henc : encList b = encShape b := by simp only [encList, hb, ↓reduceIte, encShape]
  rw [henc] at hn ⊢
  have hlen : (encShape b).length = (hexLoopState b.length []).2.length + b.length + 9 := by
    simp only [encShape, List.length_append, List.length_cons, List.length_nil, chunkTerminator]
    omega
  have hn' : n < (hexLoopState b.length []).2.length + b.length + 9 := by omega
  by_cases hn1 : n ≤ (hexLoopState b.length []).2.length
  · have htake : (encShape b).take n = (hexLoopState b.length []).2.take n := by
      simp only [encShape]
      exact List.take_append_of_le_length
        (l₁ := (hexLoopState b.length []).2)
        (l₂ := 13 :: 10 :: (b ++ 13 :: 10 :: chunkTerminator)) hn1
    rw [htake]
    cases fuel with
    | zero => omega
    | succ f =>
      rw [decodeChunks_step f]
      rw [splitCRLF_eq_none_of_no13 _ (fun c hc => hexLine_no13 b c (List.mem_of_mem_take hc))]
  · have htake : (encShape b).take n =
        (hexLoopState b.length []).2 ++
          (13 :: 10 :: (b ++ 13 :: 10 :: chunkTerminator)).take
            (n - (hexLoopState b.length []).2.length) := by
      simp only [encShape]
      rw [List.take_append (l₁ := (hexLoopState b.length []).2)
            (l₂ := 13 :: 10 :: (b ++ 13 :: 10 :: chunkTerminator))]
      rw [List.take_of_length_le (by omega)]
    rw [htake]
    by_cases hk : n - (hexLoopState b.length []).2.length = 1
    · have h1 : (13 :: 10 :: (b ++ 13 :: 10 :: chunkTerminator)).take
          (n - (hexLoopState b.length []).2.length) = [13] := by rw [hk]; rfl
      rw [h1]
      cases fuel with
      | zero => omega
      | succ f =>
        rw [decodeChunks_step f]
        rw [splitCRLF_append_13_none _ (hexLine_no13 b)]
    · obtain ⟨k', hk'⟩ : ∃ k', n - (hexLoopState b.length []).2.length = k' + 2 :=
        ⟨n - (hexLoopState b.length []).2.length - 2, by omega⟩
      have hk2 : k' < b.length + 7 := by omega
      have h2 : (13 :: 10 :: (b ++ 13 :: 10 :: chunkTerminator)).take
          (n - (hexLoopState b.length []).2.length) =
          13 :: 10 :: (b ++ 13 :: 10 :: chunkTerminator).take k' := by
        rw [hk']; simp only [List.take_succ_cons]
      rw [h2]
      cases fuel with
      | zero => omega
      | succ f =>
        rw [decodeChunks_step f]
        have hs : splitCRLF ((hexLoopState b.length []).2 ++
            13 :: 10 :: (b ++ 13 :: 10 :: chunkTerminator).take k')
            = some ((hexLoopState b.length []).2, (b ++ 13 :: 10 :: chunkTerminator).take k') :=
          splitCRLF_append_crlf (hexLoopState b.length []).2
            ((b ++ 13 :: 10 :: chunkTerminator).take k') (hexLine_no13 b)
        rw [hs]
        simp only [List.isEmpty_eq_false_iff.mpr (hexLine_ne_nil b hb), Bool.false_eq_true,
          ↓reduceIte]
        rw [hexLine_parse b]
        simp only [body_len_ne_zero b hb, ↓reduceIte]
        by_cases h3 : k' ≤ b.length
        · have hd : ((b ++ 13 :: 10 :: chunkTerminator).take k').drop b.length = [] := by
            rw [List.take_append_of_le_length (l₁ := b)
                  (l₂ := 13 :: 10 :: chunkTerminator) h3]
            exact List.drop_of_length_le
              (by rw [List.length_take]; exact Nat.min_le_right _ _)
          rw [hd]
        · have hd : ((b ++ 13 :: 10 :: chunkTerminator).take k').drop b.length
              = (13 :: 10 :: chunkTerminator).take (k' - b.length) := by
            rw [List.take_append (l₁ := b) (l₂ := 13 :: 10 :: chunkTerminator)]
            rw [List.take_of_length_le (by omega)]
            exact List.drop_left (l₁ := b)
              (l₂ := (13 :: 10 :: chunkTerminator).take (k' - b.length))
          rw [hd]
          by_cases hj : k' - b.length = 1
          · rw [hj]; rfl
          · obtain ⟨j', hj'⟩ : ∃ j', k' - b.length = j' + 2 := ⟨k' - b.length - 2, by omega⟩
            rw [hj']
            simp only [List.take_succ_cons]
            exact decodeChunks_terminator_take f _ j' (by omega)

private theorem decodeChunks_enc_prefix_none (b : List UInt8)
    (fuel : Nat) (acc : List UInt8) (hf : fuel ≥ 1)
    (n : Nat) (hn : n < (encList b).length) :
    decodeChunks fuel ((encList b).take n) acc = none := by
  by_cases hb : b = []
  · subst hb
    have hlen : (encList []).length = 5 := by decide
    simp only [encList, ↓reduceIte]
    exact decodeChunks_terminator_take fuel acc n (by omega)
  · exact decodeChunks_enc_prefix_none_nonempty b hb fuel acc hf n hn


/-! ### Public Wave 2c theorems -/

private theorem toList_data_extract_zero (ba : ByteArray) (n : Nat) :
    (ba.extract 0 n).data.toList = ba.data.toList.take n := by
  rw [ByteArray.data_extract, Array.toList_extract]
  simp [List.extract_eq_take_drop]

private theorem encList_length_five : (encList []).length = 5 := by decide

/-- **R1 — valid roundtrip.** A well-formed encoding decodes back to the body. -/
theorem decodeChunkedExact?_roundtrip (body : ByteArray) :
    decodeChunkedExact? (LeanSys.Posix.ByteSlice.ofByteArray (encodeChunked body)) = some body := by
  unfold decodeChunkedExact?
  dsimp only []
  rw [toByteArray_ofByteArray, encodeChunked_data_toList]
  have hfuel : (encList body.data.toList).length + 1 ≥ 2 := by
    by_cases hb : body.data.toList = []
    · rw [hb]; have := encList_length_five; omega
    · have := encList_length body.data.toList hb; omega
  rw [decodeChunks_enc body.data.toList ((encList body.data.toList).length + 1) [] hfuel]
  simp only [List.nil_append, Option.map_some]
  exact congrArg some (byteArray_mk_toArray body.data.toList).symm

/-- **R2 — truncation.** Dropping any positive suffix yields `none`. -/
theorem decodeChunkedExact?_truncation (body : ByteArray) (n : Nat)
    (h : n < (encodeChunked body).size) :
    decodeChunkedExact? (LeanSys.Posix.ByteSlice.ofByteArray ((encodeChunked body).extract 0 n)) = none := by
  unfold decodeChunkedExact?
  dsimp only []
  rw [toByteArray_ofByteArray, toList_data_extract_zero, encodeChunked_data_toList]
  have hsz : (encodeChunked body).size = (encList body.data.toList).length := by
    have h1 : (encodeChunked body).size = (encodeChunked body).data.toList.length := by simp
    rw [h1, encodeChunked_data_toList]
  have hn : n < (encList body.data.toList).length := by omega
  have hfuel : ((encList body.data.toList).take n).length + 1 ≥ 1 := by omega
  rw [decodeChunks_enc_prefix_none body.data.toList
        (((encList body.data.toList).take n).length + 1) [] hfuel n hn]
  rfl

/-- **R3 — no trailing-byte smuggling.** Any non-empty suffix after a valid encoding yields `none`. -/
theorem decodeChunkedExact?_no_trailing (body trailing : ByteArray) (h : trailing.size > 0) :
    decodeChunkedExact?
        (LeanSys.Posix.ByteSlice.ofByteArray (encodeChunked body ++ trailing)) = none := by
  unfold decodeChunkedExact?
  dsimp only []
  rw [toByteArray_ofByteArray, ByteArray.toList_data_append, encodeChunked_data_toList]
  have ht : trailing.data.toList ≠ [] := by
    intro h0
    have h1 : trailing.size = 0 := by
      have h2 : trailing.size = trailing.data.toList.length := by simp
      rw [h0] at h2
      exact h2.trans (by simp)
    omega
  have hfuel : (encList body.data.toList ++ trailing.data.toList).length + 1 ≥ 2 := by
    by_cases hb : body.data.toList = []
    · rw [hb]
      simp only [List.length_append]
      have := encList_length_five
      omega
    · have := encList_length body.data.toList hb
      simp only [List.length_append]
      omega
  rw [decodeChunks_enc_append_none body.data.toList trailing.data.toList ht
        ((encList body.data.toList ++ trailing.data.toList).length + 1) [] hfuel]
  rfl

/-- Explicit Wave 2c chunked-exact specification (R1 ∧ R2 ∧ R3). -/
def ChunkedExactSpec (dec : LeanSys.Posix.ByteSlice → Option ByteArray) : Prop :=
  (∀ body, dec (LeanSys.Posix.ByteSlice.ofByteArray (encodeChunked body)) = some body) ∧
  (∀ body n, n < (encodeChunked body).size →
    dec (LeanSys.Posix.ByteSlice.ofByteArray ((encodeChunked body).extract 0 n)) = none) ∧
  (∀ body trailing, trailing.size > 0 →
    dec (LeanSys.Posix.ByteSlice.ofByteArray (encodeChunked body ++ trailing)) = none)

/-- Concrete mutant: ignores the input and always returns the empty body, so a trailing
    suffix is accepted. This is the smuggling failure mode shipped `decodeChunkedBody?`
    (`LeanSys/Http.lean:883-889`) exhibits by returning at the terminator. -/
def trailingBytesSmugglingMutant (_raw : LeanSys.Posix.ByteSlice) : Option ByteArray :=
  let _ := _raw
  some ByteArray.empty

theorem trailingBytesSmugglingMutant_refuted : ¬ ChunkedExactSpec trailingBytesSmugglingMutant := by
  intro hspec
  have hR3 := hspec.2.2 ByteArray.empty (ByteArray.empty.push 88) (by decide)
  simp [trailingBytesSmugglingMutant] at hR3

private def chunkHex (n0 : Nat) : ByteArray :=
  let hexChars := "0123456789abcdef".toUTF8
  let hexStr : String := Id.run do
    let mut n := n0
    let mut rev : List UInt8 := []
    while n > 0 do
      rev := hexChars.get! (n &&& 0xF) :: rev
      n := n >>> 4
    String.fromUTF8! (ByteArray.mk rev.toArray)
  (hexStr ++ "\r\n").toUTF8

/-- Encode one chunk as `#[header, borrowed payload, CRLF]`. The payload span is not copied. -/
def encodeHttpChunkSource (payload : LeanSys.Posix.ByteSlice) : Array LeanSys.Posix.WireSpan :=
  if payload.len == 0 then
    #[.bytes "0\r\n\r\n".toUTF8]
  else
    #[.bytes (chunkHex payload.len), .slice payload, .bytes "\r\n".toUTF8]

/-- Walk chunk headers in `raw` and return each payload as `⟨raw, off, len⟩`. No payload copy. -/
def decodeChunkedBodySources? (raw : ByteArray)
    (maxBytes : Nat := maxHttpBodyBytes) : Option (Array LeanSys.Posix.ByteSlice) :=
  (walkChunks raw maxBytes).map fun steps => (steps.toList.map (chunkSpan raw)).toArray

/-- Header bytes plus one borrowed body span. The body is not copied, and the `Content-Length`
    is read off the borrowed window (`body.len`) rather than off a materialized copy. -/
def toWireBytesSource (r : HttpResponse) (body : LeanSys.Posix.ByteSlice) : Array LeanSys.Posix.WireSpan :=
  let head :=
    s!"HTTP/1.1 {r.status} {HttpResponse.reasonPhrase r.status}\r\n" ++
    s!"Content-Type: {r.contentType}\r\n" ++
    s!"Content-Length: {body.len}\r\n" ++
    "Connection: close\r\n\r\n"
  #[.bytes head.toUTF8, .slice body]

/-- A well-formed borrowed window materializes to exactly `len` bytes. -/
theorem byteSlice_size_toByteArray (body : LeanSys.Posix.ByteSlice)
    (hfit : body.off + body.len ≤ body.ba.size) : body.toByteArray.size = body.len := by
  unfold LeanSys.Posix.ByteSlice.toByteArray
  split
  · next h0 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    omega
  · simp only [ByteArray.size_extract]
    omega

theorem encodeHttpChunkSource_observable (payload : LeanSys.Posix.ByteSlice) :
    LeanSys.Posix.flattenSpans (encodeHttpChunkSource payload) = encodeHttpChunk payload := by
  unfold encodeHttpChunkSource LeanSys.Posix.flattenSpans encodeHttpChunk chunkHex
  by_cases h0 : payload.len = 0
  · simp [h0, LeanSys.Posix.WireSpan.toByteArray]
  · simp [h0, LeanSys.Posix.WireSpan.toByteArray]

/-- **Wave 1 observable obligation.** The borrowed serialiser is byte-identical to shipped
    `HttpResponse.toWireBytes` on any in-bounds body window. The `hfit` hypothesis is what makes
    `body.len` (the borrowed length, no copy) agree with `body.toByteArray.size` (what the
    shipped owning encoder prints); see the Spec Brief `spec:relax-constraint` entry. -/
theorem toWireBytesSource_observable (r : HttpResponse) (body : LeanSys.Posix.ByteSlice)
    (hfit : body.off + body.len ≤ body.ba.size) :
    LeanSys.Posix.flattenSpans (toWireBytesSource r body) =
      HttpResponse.toWireBytes { r with body := body.toByteArray } := by
  unfold toWireBytesSource LeanSys.Posix.flattenSpans HttpResponse.toWireBytes
  simp [LeanSys.Posix.WireSpan.toByteArray, HttpResponse.reasonPhrase,
    byteSlice_size_toByteArray body hfit]

def HttpChunkSourceSpec (enc : LeanSys.Posix.ByteSlice → Array LeanSys.Posix.WireSpan) : Prop :=
  ∀ chunk, LeanSys.Posix.flattenSpans (enc chunk) = encodeHttpChunk chunk

def httpChunkSourceMutant (chunk : LeanSys.Posix.ByteSlice) : Array LeanSys.Posix.WireSpan :=
  #[.bytes (ByteArray.empty.push 0 ++ encodeHttpChunk chunk)]

theorem httpChunkSource_holds : HttpChunkSourceSpec encodeHttpChunkSource :=
  fun _ => encodeHttpChunkSource_observable _

theorem httpChunkSourceMutant_refuted : ¬ HttpChunkSourceSpec httpChunkSourceMutant := by
  intro h
  have hbad := h default
  simp [HttpChunkSourceSpec, httpChunkSourceMutant, LeanSys.Posix.flattenSpans,
    LeanSys.Posix.WireSpan.toByteArray, encodeHttpChunk] at hbad
  have hne : ByteArray.empty.push 0 ++ "0\r\n\r\n".toUTF8 ≠ "0\r\n\r\n".toUTF8 := by
    intro heq
    have hsz := congrArg ByteArray.size heq
    simp [ByteArray.size_append, ByteArray.size_push] at hsz
  exact hne hbad

theorem decodeChunkedBodySources?_observable (raw : ByteArray) (maxBytes : Nat) :
    (decodeChunkedBodySources? raw maxBytes).map (fun spans => catSpans spans.toList) =
      decodeChunkedBody? raw maxBytes := by
  unfold decodeChunkedBodySources? decodeChunkedBody?
  cases walkChunks raw maxBytes with
  | none => rfl
  | some steps => simp

end LeanSys.Http

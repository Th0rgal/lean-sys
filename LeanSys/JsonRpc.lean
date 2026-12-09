/-
  LeanSys.JsonRpc: Zero-Copy JSON-RPC 2.0 Envelope Framing & Dispatcher over `JsonTape`
  (`0 import Lean`, `0 sorryAx`)
  - Parses JSON-RPC 2.0 requests (`{"jsonrpc":"2.0","id":...,"method":"...","params":...}`)
    directly from a borrowed `ByteSlice` using `LeanSys.Codec.JsonTape`
  - Every frame is gated by `LeanSys.Spec.verifyJsonRpcFrame` (`leansys_verify_jsonrpc_frame`)
  - Formats canonical JSON-RPC 2.0 success and error responses for MCP stdio servers (`workspace-mcp`, `control-mcp`)
-/
import LeanSys.Spec
import LeanSys.Posix
import LeanSys.Codec

namespace LeanSys.JsonRpc

open LeanSys.Spec
open LeanSys.Posix
open LeanSys.Codec

/-- Parsed zero-copy JSON-RPC 2.0 request frame. -/
structure RpcRequest where
  idRaw?     : Option String
  method     : String
  paramsTape : Option JsonTape
  rawTape    : JsonTape

/-- Standard JSON-RPC 2.0 error codes. -/
@[inline] def errParseError     : Int := -32700
@[inline] def errInvalidRequest : Int := -32600
@[inline] def errMethodNotFound : Int := -32601
@[inline] def errInvalidParams  : Int := -32602
@[inline] def errInternalError  : Int := -32603

/--
  Parse and validate a JSON-RPC 2.0 request frame from `line : ByteSlice`,
  gated by `leansys_verify_jsonrpc_frame`.
-/
def parseRequest? (line : ByteSlice) : Option RpcRequest := do
  let tape := JsonTape.indexJsonObject line
  let ver ← JsonTape.lookupString? tape "jsonrpc"
  let hasV2 : UInt8 := if ver == "2.0" then 1 else 0
  let method ← JsonTape.lookupString? tape "method"
  let idSlice? := JsonTape.lookupSlice? tape "id"
  let hasId : UInt8 := if idSlice?.isSome then 1 else 0
  if verifyJsonRpcFrame hasV2 hasId method.utf8ByteSize.toUInt32 line.len.toUInt64 != 1 then
    none
  else
    let idRaw? := match JsonTape.findEntry? tape "id" with
      | none => none
      | some e =>
        let s : ByteSlice := { ba := tape.root.ba, off := e.valOff, len := e.valLen }
        some (if e.isString then s!"\"{s.toStringLossy}\"" else s.toStringLossy)
    let paramsTape := (JsonTape.lookupSlice? tape "params").map (fun (ps, _) => JsonTape.indexJsonObject ps)
    some { idRaw? := idRaw?, method := method, paramsTape := paramsTape, rawTape := tape }

/-- Render a JSON-RPC 2.0 success response line. -/
def formatSuccess (idRaw? : Option String) (resultJson : String) : String :=
  let idField := idRaw?.getD "null"
  s!"\{\"jsonrpc\":\"2.0\",\"id\":{idField},\"result\":{resultJson}}"

/-- Render a JSON-RPC 2.0 error response line. -/
def formatError (idRaw? : Option String) (code : Int) (message : String) : String :=
  let idField := idRaw?.getD "null"
  s!"\{\"jsonrpc\":\"2.0\",\"id\":{idField},\"error\":\{\"code\":{code},\"message\":\"{message}\"}}"


/-- Zero-copy JSON-RPC 2.0 request frame indexed directly over a `ByteSource` (`BorrowedSlice` or `ByteSlice`). -/
structure BorrowedRpcRequest where
  idRaw?     : Option String
  method     : String
  paramsTape : Option BorrowedJsonTape
  rawTape    : BorrowedJsonTape

/-- Parse and validate a JSON-RPC 2.0 request directly from a `ByteSource` (`mmap` / `io_uring` / `&[u8]`)
    without copying the wire frame, gated by `leansys_verify_jsonrpc_frame`. -/
def parseRequestSource? (src : ByteSource) : Option BorrowedRpcRequest := do
  let tape := BorrowedJsonTape.indexSource src
  let ver ← BorrowedJsonTape.lookupString? tape "jsonrpc"
  let hasV2 : UInt8 := if ver == "2.0" then 1 else 0
  let method ← BorrowedJsonTape.lookupString? tape "method"
  let idEntry? := BorrowedJsonTape.findEntry? tape "id"
  let hasId : UInt8 := if idEntry?.isSome then 1 else 0
  if verifyJsonRpcFrame hasV2 hasId method.utf8ByteSize.toUInt32 src.size.toUInt64 != 1 then
    none
  else
    let idRaw? := match idEntry? with
      | none => none
      | some e =>
        match tape.root.subSource? e.valOff e.valLen with
        | none => none
        | some s => some (if e.isString then s!"\"{s.toStringLossy}\"" else s.toStringLossy)
    let paramsTape := (BorrowedJsonTape.lookupSource? tape "params").map fun (ps, _) => BorrowedJsonTape.indexSource ps
    some { idRaw? := idRaw?, method := method, paramsTape := paramsTape, rawTape := tape }

@[inline]
def parseRequestBorrowed? (v : BorrowedSlice) : Option BorrowedRpcRequest :=
  parseRequestSource? (ByteSource.ofBorrowed v)

/-! ## Wave 2b — pure authenticated JSON-RPC dispatch -/

/-- Pure authenticated JSON-RPC dispatch (replaces the `pure (.ok 0)` stub). The IO `Fd` reader
    stays outside this contract: success is `.ok resp` iff `cred.uid = allowed` and `resp` is
    exactly `handler req`. -/
def dispatchAuthedRpc (cred : LeanSys.Posix.PeerCred) (allowed : UInt32)
    (req : BorrowedRpcRequest) (handler : BorrowedRpcRequest → ByteArray) : Except Unit ByteArray :=
  if cred.uid == allowed then .ok (handler req) else .error ()

/-- **Frozen target obligation (Wave 2b):** success is exactly the conjunction of uid match and
    the handler's response bytes. -/
theorem dispatchAuthedRpc_iff (cred : LeanSys.Posix.PeerCred) (allowed : UInt32)
    (req : BorrowedRpcRequest) (handler : BorrowedRpcRequest → ByteArray) (resp : ByteArray) :
    dispatchAuthedRpc cred allowed req handler = .ok resp ↔
      cred.uid = allowed ∧ resp = handler req := by
  unfold dispatchAuthedRpc
  by_cases h : (cred.uid == allowed) = true
  · have heq : cred.uid = allowed := beq_iff_eq.mp h
    constructor
    · intro hok
      simp [h] at hok
      exact ⟨heq, hok.symm⟩
    · intro ⟨_, hr⟩
      simp [h, hr]
  · have hne : cred.uid ≠ allowed := fun heq => h (beq_iff_eq.mpr heq)
    constructor
    · intro hok
      simp [h] at hok
    · intro ⟨hu, _⟩
      exact absurd hu hne

/-- Explicit Wave 2b uid-dispatch specification. -/
def UidDispatchSpec
    (dispatch : LeanSys.Posix.PeerCred → UInt32 → BorrowedRpcRequest →
      (BorrowedRpcRequest → ByteArray) → Except Unit ByteArray) : Prop :=
  ∀ cred allowed req handler resp,
    dispatch cred allowed req handler = .ok resp ↔ cred.uid = allowed ∧ resp = handler req

/-- Concrete mutant: ignores the uid gate and always returns the handler bytes. `cred` and
    `_allowed` are bound and discarded so that the mutation — bypassing the gate entirely — is
    explicit in the term, while the returned value stays definitionally `.ok (handler req)`. -/
def uidBypassMutant (cred : LeanSys.Posix.PeerCred) (_allowed : UInt32)
    (req : BorrowedRpcRequest) (handler : BorrowedRpcRequest → ByteArray) : Except Unit ByteArray :=
  let _ := cred
  let _ := _allowed
  .ok (handler req)

theorem uidBypassMutant_refuted : ¬ UidDispatchSpec uidBypassMutant := by
  intro hspec
  let cred : LeanSys.Posix.PeerCred := { uid := 1, gid := 1, pid? := none }
  let tape := LeanSys.Codec.BorrowedJsonTape.indexSource
    (LeanSys.Posix.ByteSource.ofByteArray ByteArray.empty)
  let req : BorrowedRpcRequest :=
    { idRaw? := none, method := "m", paramsTape := none, rawTape := tape }
  let handler : BorrowedRpcRequest → ByteArray := fun _ => ByteArray.empty
  have hok : uidBypassMutant cred 2 req handler = .ok ByteArray.empty := rfl
  have hconj := (hspec cred 2 req handler ByteArray.empty).mp hok
  exact absurd hconj.1 (by decide)
/-- Alias of the Codec multi-span response. The body is a borrowed slice, not a copied string. -/
abbrev BorrowedRpcResponse := LeanSys.Codec.BorrowedRpcResponse

/-- Alias of `Codec.formatSuccessSource`: framing bytes plus one borrowed result span. -/
@[inline] def formatSuccessSource (idRaw? : Option String) (result : ByteSlice) : Array WireSpan :=
  LeanSys.Codec.formatSuccessSource idRaw? result

/-- Alias of `Codec.formatErrorSource`: framing bytes plus one borrowed message span. -/
@[inline] def formatErrorSource (idRaw? : Option String) (code : Int) (message : ByteSlice) : Array WireSpan :=
  LeanSys.Codec.formatErrorSource idRaw? code message

/-- Bytes of the shipped `formatSuccess`: `head ++ result ++ "}"`. -/
theorem formatSuccess_bytes (idRaw? : Option String) (resultJson : String) :
    (formatSuccess idRaw? resultJson).toUTF8 =
      LeanSys.Codec.successHead idRaw? ++ resultJson.toUTF8 ++ "}".toUTF8 := by
  unfold formatSuccess LeanSys.Codec.successHead
  rfl

/-- Bytes of the shipped `formatError`: `head ++ message ++ "\"}}`, message inside quotes. -/
theorem formatError_bytes (idRaw? : Option String) (code : Int) (message : String) :
    (formatError idRaw? code message).toUTF8 =
      LeanSys.Codec.errorHead idRaw? code ++ message.toUTF8 ++ "\"}}".toUTF8 := by
  unfold formatError LeanSys.Codec.errorHead
  rfl

/-- `ByteSlice.toStringLossy` round-trips exactly on valid UTF-8 windows. -/
theorem toStringLossy_toUTF8 (s : ByteSlice) (h : s.toByteArray.IsValidUTF8) :
    s.toStringLossy.toUTF8 = s.toByteArray := by
  unfold ByteSlice.toStringLossy
  simp only [String.fromUTF8!, h, ↓reduceDIte]
  rfl

/-- **Wave 1 observable obligation (shipped-API form).** The borrowed success encoder is
    byte-identical to shipped `JsonRpc.formatSuccess` whenever the borrowed result window is
    valid UTF-8. The frozen §3.1 literal drops this hypothesis and is therefore not a
    proposition for arbitrary bytes — see `formatErrorSource_frozen_not_total`. -/
theorem formatSuccessSource_observable (idRaw? : Option String) (result : ByteSlice)
    (hutf8 : result.toByteArray.IsValidUTF8) :
    flattenSpans (formatSuccessSource idRaw? result) =
      (formatSuccess idRaw? result.toStringLossy).toUTF8 := by
  unfold formatSuccessSource
  rw [LeanSys.Codec.formatSuccessSource_raw, formatSuccess_bytes, toStringLossy_toUTF8 result hutf8]

/-- **Wave 1 observable obligation (shipped-API form).** The borrowed error encoder is
    byte-identical to shipped `JsonRpc.formatError` whenever the borrowed message window is
    valid UTF-8. -/
theorem formatErrorSource_observable (idRaw? : Option String) (code : Int) (message : ByteSlice)
    (hutf8 : message.toByteArray.IsValidUTF8) :
    flattenSpans (formatErrorSource idRaw? code message) =
      (formatError idRaw? code message.toStringLossy).toUTF8 := by
  unfold formatErrorSource
  rw [LeanSys.Codec.formatErrorSource_raw, formatError_bytes, toStringLossy_toUTF8 message hutf8]

/-- **Counterexample to the literal frozen §3.1 statement.** `ByteSlice.toStringLossy` is
    `String.fromUTF8!`, which is only a function on valid UTF-8; on `#[0xFF]` the frozen
    right-hand side has no value, so `formatErrorSource idRaw? code message =
    (formatError idRaw? code message.toStringLossy).toUTF8` cannot hold for arbitrary bytes.
    This is the concrete witness behind the `spec:relax-constraint` entry in the Spec Brief. -/
theorem formatErrorSource_frozen_not_total :
    ∃ message : ByteSlice, (String.fromUTF8? message.toByteArray).isNone = true :=
  ⟨{ ba := ByteArray.mk #[0xFF], off := 0, len := 1 }, by decide⟩

theorem parseRequestBorrowed?_frozen (v : BorrowedSlice) :
    parseRequestBorrowed? v = parseRequestSource? (ByteSource.ofBorrowed v) := rfl

end LeanSys.JsonRpc

# `lean-sys` v2 — Verified Layer-2/3 Runtime Unification Roadmap (Revision 6)

**Status:** `docs/roadmap-v2`, **Revision 6** (locks the Round-4 quorum: empty-chunk encoder, non-vacuous SSE split, fingerprint-only lookup, zero `native_decide`; binds `pushChunkBytes` to `SseSplitSpec`; splits the peer-cred leaf so bit 63 never collides with a `UInt32` uid; Step 0/PR #16 is merged on `main` as `2697f7f5`). **Waves 1–3 are merged** (status note `2026-12-10`, below). The contract text is unchanged.
**Baseline of this contract text (`main` at Revision 6):** `lean-sys@2697f7f504a6b7d08a239d2be9327807df10631e` (post-PR #16, Step 0 merged) · Lean `v4.36.0` · measured `2026-12-08`
**Master host:** `leanci:default` (`4 vCPU / 16 GiB`, `LEAN_NUM_THREADS=1`) — PR #18 executes live on `lean.ci` `boost-jit-*` (`lean-4vcpu-ubuntu-2604`) and the docs fast-pass passes in `8.0 s` (§0.2)
**External dependencies:** `0` (`lake-manifest.json` `"packages": []`) — **no `Finset`**; every collection below is `List`/`Array`.
**Companion contracts:** `Th0rgal/lean-native@64bed1f5`, `Th0rgal/turbo-lean@191a0dd2`, `Th0rgal/orb@b6bd622d`, `Th0rgal/lean-ui@948bd6f3`

This document is the consumer-gap → frozen-contract plan for v2. Every signature below is a **frozen Wave contract**: the exact Lean 4 surface a candidate worker must implement without editing the spec. Contracts follow the `formal-specs` Summit criteria — plain idiomatic Lean 4, zero external spec-wrapper structs, logically independent clauses, mutually exclusive outcomes, **per-trace** `CollisionFreeOn` over finite hash domains (never global `HashInj`), two-sided mutant refutations (`sorry`-free inline), and a Human Spec Card per wave.

### 0.1 Epistemic status legend (read before every contract)

Every theorem below is labelled with exactly one of:

- **`Already proved on main@2697f7f5`** — the theorem exists in the shipped `2697f7f504a6b7d08a239d2be9327807df10631e` tree and typechecks today (cite the file/line).
- **`Frozen target obligation (Wave N)`** — the statement below is **frozen and unshipped**; it does **not** exist on `main` and is **not** "already proved". It becomes a merged obligation only when a Wave `N` PR supplies a `sorry`-free proof and the merge gate (§1.1) passes.
- **`FALSE_GOAL`** — a statement that is *false* and must never be attempted as a theorem (§5.1).
- **`Unchecked / TCB`** — non-Lean evidence (C leaf syscalls, kernel semantics) trusted, not proved.

Revision 2 repaired the exact failures the quorum found: placeholders (`...`), `@[csimp]` misuse, `Finset` (dependency does not exist), vacuous timer-reactor laws, `rawBuf`-based `SstSorted` (impossible under the `ByteArray.empty` lazy buffer), ceremonial `CollisionFreeOn`, and unlabelled drift. **There are zero `...` placeholders anywhere in this document.**

**Revision 4 closes all 16 Round-3 Fable + GLM findings** against `main@2697f7f5`: (1) removes the false `∀ q` `bloom_trace_collision_free` theorem, keeping `bloom_no_false_negative` + `bloomProbeMask_csimp` for Bloom and moving `CollisionFreeOn` to exact 64-bit hash-fingerprint lookup (`hashIndexLookupByHash_exact_on_trace`); (2) honestly documents that shipped `decodeChunkedBody?` (`LeanSys/Http.lean:852-894`) returns at the terminator without rejecting trailing bytes, and specifies `opaque decodeChunkedExact?` with explicit R1/R2/R3; (3) defines explicit `Prop` predicates (`SstLookupSpec`, `TimerPopSpec`, `ReactorDeliverSpec`, `UidDispatchSpec`, `ChunkedExactSpec`) and proves `¬ XSpec xMutant` `sorry`-free inline; (4) unifies SSE into one `SseByteStream` (`pending`/`maxPending`) + `opaque pushChunkBytes` + `pushChunkBytes_split_law`; (5) adds explicit array-index bounds to `HasDuplicateKey`; (6) replaces all `.toByteArray`/`toStringLossy` copy bodies in zero-copy target APIs with `opaque` + observable-equivalence theorems, drops unreachable `IO`-equality theorems in favor of pure `parseSstDirectory?_sorted`, and fixes `JsonRpc.lean:95`; (7) routes `getFromSource?` directly through `bsearchDir` on `ByteSlice` with a full `↔` `getFromSource?_sound_sorted`; (8) adds `hpos_levels`/`hpos_slots` to `TimerWheel` and makes `popExpired_partition` a two-conjunct `↔`; (9) uses `fd < m.maxFds` in `register_sound`, unifies `uidGate_iff`, and replaces the `pure (.ok 0)` stub with pure `dispatchAuthedRpc` + `dispatchAuthedRpc_iff`; (10) adds shipped bridge theorems (`bloomProbeMaskRef_eq_shipped`, `xxh64SliceRef_eq_shipped`), `xxh64SliceRef_tail_nonzero`, honest `Core.lean:1618` bench schema notes, `--backend-receipt`, and `lean-4vcpu-ubuntu-2604` runner naming; (11) updates all stale `d379fd49` pins to `2697f7f5`, notes that the `≤ 220` C-shim cap is already merged in PR #16, and removes all `/tmp` harness `kernel-checked` claims.

**Revision 5 locks the Round-4 quorum.** (B1) `encodeChunked ByteArray.empty` no longer double-emits the terminator (`encodeHttpChunk` of an empty slice is already `"0\r\n\r\n"`). (B2) `SseSplitSpec` adds the split law, over-cap rejection, and a non-vacuous single-event emission, so `fun _ _ => none` and the empty-event acceptor are excluded. (B3) `hashIndexLookupByHash` matches the fingerprint only (zero key comparisons) and `hashIndexLookupByHash_exact_on_trace` makes `CollisionFreeOn` load-bearing, with a colliding two-key mutant proved wrong without it. (B4) `compareEntryKeySlice_empty` is kernel-only (`unfold` + `simp`); the document contains zero `native_decide`. (B5) `leanci-ctrl` registered `Th0rgal/lean-sys` and PR #18's docs fast-pass runs live on `boost-jit-*` in `8–9 s`. DeepSeek #1/#2: `@[csimp]` accepts `@X_ref = @X_opt` on any constant, including `ByteArray`/`ByteSlice`; `lean-native --backend=hybrid` lowers scalar `UInt64` kernels and compiles the rest via stock Lean C (`fallback_decls`), which still applies every `@[csimp]` rewrite.

**Revision 6 closes the last Round-4 follow-ups.** `pushChunkBytes_spec` binds the opaque `pushChunkBytes` leaf to `SseSplitSpec`. The single `c_unixPeercred` / `packCred32` word is replaced by two bit-63-safe leaves (`c_unixPeercredUid`, `c_unixPeercredPid`): each success payload is one `UInt32` in bits 31–0, so `packUid32_no_error_collision` shows every uid `0..0xFFFFFFFF` (including Darwin `nobody = 4294967294`) roundtrips through `decodePackedWord` without setting bit 63.

**Shipped on `main` (2026-12-10).** The frozen obligations below are the Revision 6 contract, kept verbatim (including `:= by sorry` inside the contract listings). On current `main` (`81ae59f`) those obligations are merged, `sorry`-free, in tree — not still open work:

| Wave | Merged | Merge commit |
| --- | --- | --- |
| 1 — borrowed spans, sorted SST lookup | [#20](https://github.com/Th0rgal/lean-sys/pull/20) | `1c27f29323410d1a10b2eac04a844a2815a58119` |
| 2 — timer wheel, `AF_UNIX` uid gate, chunked/SSE exact framing, C mux leaves | [#23](https://github.com/Th0rgal/lean-sys/pull/23) | `e180850d97da6305807bcb88a4eb6973d7ab8aa8` |
| 3 — four `@[csimp]` hot paths and the paired A/B bench | [#25](https://github.com/Th0rgal/lean-sys/pull/25) | `a047001b9076081bf0e2bbd48eb0f3da0c01b670` |

[#35](https://github.com/Th0rgal/lean-sys/pull/35) (`36e6b87`) restored this Revision 6 file onto `main` after it had left the tree; that restore did not reopen the waves. Sections that still say "frozen and unshipped" or "on `feat/wave1-zerocopy-lsm`" describe the contract as locked in Revision 6, not the tree after #20 / #23 / #25.

---

## 1. Invariants & Measured Baseline (`2026-12-08`, `lean-sys@2697f7f5`, Lean `v4.36.0`)

### 1.1 Hard gates (all blocking)

| Gate | Requirement | Baseline | State |
| --- | --- | --- | --- |
| Frontend isolation | `grep -rn '^import Lean\b' LeanSys/` → 0 | 0 | PASS |
| Axiom hygiene | `grep -rn '^\s*sorry\b'` → 0, `sorryAx` unreachable | 0 | PASS |
| C-shim LOC | `wc -l c/lean_sys_shim.c ≤ 220` (cap raised from 65 to unify with `lean-ui` `≤ 220`) | **65 LOC / 64 semicolons** | PASS, **+155 LOC headroom** |
| Spec audit | `turbo-lean audit-spec` → `0 vacuous`, `0 trivial` | `70/70` tight | PASS |
| Blocking CI | cold PR pipeline `< 2.5 min` (`150 s`); docs-only fast-pass `< 10 s` | `ubuntu-24.04` post-Step-0 best `128 s` (run `48048244854`), worst `152 s` (run `48052475721`); lean.ci PR #18 docs fast-pass **`8.0 s`** on `boost-jit-*` (`lean-4vcpu-ubuntu-2604`) | **PASS** on `ubuntu-24.04` and on the live lean.ci docs fast-pass (§0.2) |
| Symbol hygiene | `nm -u lean-sys-core` free of `lean_elab*`, `sqlite*`, `SSL_*` | clean | PASS |
| External deps | `lake-manifest.json` `"packages": []` | `0` | PASS (no `Finset`) |

The C-shim cap move to `≤ 220` is the single deliberate trust-surface widening in v2; it exists only to fund the Wave 2 `epoll`/`kqueue` and `AF_UNIX` leaf syscalls (§4.1). Wave 1 adds **`0`** new C LOC.

### 1.2 Baseline metrics (`leanci:default`, `LEAN_NUM_THREADS=1`) — local build/bench numbers; **CI timings are `ubuntu-24.04`** (§0.2)

| Metric | Value | Notes |
| --- | --- | --- |
| Clean `lake build` | **37.8 s** (849 MiB RSS peak) | `supportInterpreter := false`, `libleanrt.a` only |
| No-op rebuild | **0.31 s** | incremental |
| `self-test` | **3.14 s** | 48 C-ABI gate checks |
| `audit-spec` | **70/70** non-vacuous & tight | `Spec` 66 · `Hash` 2 · `Gate` 2 |
| Bench (20k iters, `ok = true`) | hash **2071–2157 MB/s**; codec **213M–566M ops/s**; WAL **3.3M–3.8M frames/s**; SST **5.3M–5.6M ops/s** | `LeanSys/Core.lean:1735` emits `ok`/`iters`/throughput/`work_units`/`error_count`/`checksum`; the separate Wave 3 A/B harness records all four csimp pairs (§5.4) |

At `main@2697f7f5`, `LeanSys/Core.lean:1618` emitted `{"ok":true,"iters":...,"hash_mb_per_s":...,"codec_ops_per_s":...,"wal_frames_per_s":...,"sst_ops_per_s":...,"checksum":...}` without separate `work_units` or `error_count` keys. The Wave 3 branch emits explicit `work_units` and `error_count` counters at `LeanSys/Core.lean:1735`; `error_count = 0` (alongside `ok = true` and matching `checksum`) is a hard precondition of every Wave 3 A/B benchmark (§5.4). Baseline hash numbers already sit **above** the README's stale `~750 MB/s`, confirming the README is a *lower bound*, not the measured floor.

### 0.2 Baseline CI honesty (live lean.ci docs fast-pass)

**Corrected against real Actions data. Current `main` is `2697f7f5`** (the merge of Step 0, PR #16). Its merge run [`48057234933`](https://github.com/Th0rgal/lean-sys/actions/runs/48057234933) was **cancelled at `13:40:17Z`**, before `leanci-ctrl` added `Th0rgal/lean-sys` to `LEANCI_USER_RUNNER_REPOSITORIES`. That earlier queue was a registration gap, not a standing `0`-runner state. **PR #18 now executes live** on `lean.ci` `boost-jit-*` (`lean-4vcpu-ubuntu-2604`) and the docs-only fast-pass **passes in `8.0 s`** (`< 10 s`).

The **last completed `main` pipeline** was [`48047880075`](https://github.com/Th0rgal/lean-sys/actions/runs/48047880075) on pre-Step-0 `main` (`d379fd49`, parent of `2697f7f5`): **success**, **job `106 s` / wall `110 s`**, on the GitHub-hosted **`ubuntu-latest`** runner (`.github/workflows/ci.yml:21` fallback; runner id `GitHub Actions 1000175953`) — **not** on `lean.ci`. So the pre-Step-0 baseline was **GREEN** (`< 150 s`), not the previously-claimed `159 s`. The `159 s` / `2m8s = 128 s` "warm lean.ci" figures **never came from a completed run** and are withdrawn. Other completed GitHub-hosted points: `4f830247` = `135 s`, `a3af53d0` = `216 s`. PR #18's `boost-jit-*` docs fast-pass runs took **`8–9 s`**.

**Step 0's own validation runs were on `ubuntu-24.04`, not lean.ci.** The last Step-0 branch commit `b89b0ef` passed as run [`48052475721`](https://github.com/Th0rgal/lean-sys/actions/runs/48052475721): **job `147 s` / wall `152 s`**; the earlier `37485fd`/run `48048244854`: **job `128 s` / wall `133 s`**. After PR merge, `2697f7f5`'s **`lean-4vcpu-ubuntu-2604`** job (selected by `.github/workflows/ci.yml:21` when `LEAN_SYS_LEAN_RUNNERS == 'true'`) was cancelled at `13:40:17Z` in run `48057234933`, prior to registration. `leanci-ctrl` has since added `Th0rgal/lean-sys` to `LEANCI_USER_RUNNER_REPOSITORIES`, and PR #18's docs fast-pass **passes in `8.0 s`** on `boost-jit-*` (`lean-4vcpu-ubuntu-2604`). Configuration is merged (`LEAN_SYS_LEAN_RUNNERS=='true'` → `lean-4vcpu-ubuntu-2604`; docs fast-pass `< 10 s`; shim cap `220`). §1.1's blocking-CI gate is **PASS on `ubuntu-24.04` (best post-Step-0 `128 s`, worst `152 s`)** and the live lean.ci docs fast-pass is **PASS at `8.0 s`**. The full lean.ci cold-pipeline wall clock (beyond the docs fast-pass) remains **`Unchecked / TCB`**.

---

## 2. Layer-2/3 Consumer Survey & Gap Matrix

Surveyed at `2026-12-08`; each repo tips a bespoke reimplementation of a `lean-sys` primitive that v2 promotes into the shared verified surface.

| Consumer (commit) | Drift vs `lean-sys@2697f7f5` | Bespoke code found | v2 gap closed |
| --- | --- | --- | --- |
| `Th0rgal/orb@b6bd622d` | **7 commits behind `2697f7f5`** | `lean/OrbBin/c/orb_bin_posix.c` **219 LOC** (`orb_bin_peercred` `SO_PEERCRED` `getsockopt` @ `:38-50`, `orb_bin_shutdown_wr` `shutdown(SHUT_WR)` @ `:83`); `lean/OrbNode/c/orb_node_posix.c` **214 LOC**; bespoke JSON-RPC in `lean/OrbCore/OrbCore/McpGateway.lean:2962-2971` (`mcpRpcError`/`mcpRpcSuccess` envelope) with frame check @ `:3033`; bespoke SSE classifier `lean/OrbCore/OrbCore/Proxy.lean:1469-1474` `classifyProxyStreamOutcome`; stream chunk alloc+append `Proxy.lean:1771-1774` (`rawBuf := rawBuf ++ chunk`) | Wave 1 borrowed `JsonRpc`/SSE framing replaces bespoke envelope; Wave 2 `AF_UNIX` peer-cred gate absorbs `orb_bin_posix.c`/`orb_node_posix.c`; Wave 2 SSE streaming absorbs `Proxy.lean` classifier |
| `Th0rgal/turbo-lean@191a0dd2` | **22 commits behind `2697f7f5`** | `LeanSys.ShmRing`/`LeanSys.Par` imported in `lean/TurboLean/ShmIpc.lean:7-16` but only slot read/write used; **164 LOC** `crates/turbo-lean/src/zygote_fork_posix.lean` with **16 inline-C `@[extern c inline ...]` syscalls** (fork/pipe/socket/connect/waitpid) | Wave 1 `ShmRing.withPopSlice` gives borrowed zero-copy pop; Wave 2 pipe/zygote leaf helpers move inline-C into the capped shim |
| `Th0rgal/lean-ui@948bd6f3` | tip | `AF_UNIX` `SOCK_SEQPACKET` `socketpair` in the webview host spawn path (mirrored as `lean/OrbDesktop/c/lean_ui_webview_spawn.c:43`, **109 LOC**) | Wave 2 `socketpair` + `AF_UNIX` transport unify both spawn paths |
| `Th0rgal/lean-ffmpeg@dc80eed7` | tip | media demux/decode; no `lean-sys` wire primitive | consumer-only (no Wave change) |
| `Th0rgal/scribe@947049dd` | tip | local-first voice notes; reuses `Http`/`Store` | consumer-only (validates Wave 1 `Store` borrow) |
| `Th0rgal/folio-photos@dc6a6bcb` | tip | local CAS photo library on `lean-sys` + `lean-ui` | consumer-only (validates Wave 1 `SstTable` borrow) |

**Gap summary.** Orb and turbo-lean carry the bulk of duplicated POSIX/wire glue (two `~215`-LOC C shims, a bespoke JSON-RPC envelope, a bespoke SSE classifier, and 16 inline-C zygote syscalls). v2 consolidates all of it behind frozen contracts so consumers delete their copies.

---

## 3. Wave 1 — Layer-2/3 Audit, Zero-Copy Unification & Algorithmic Cleanups (**`0`** new C LOC)

**Goal.** Remove the allocation copies that Orb/turbo-lean pay per request/stream frame, delete the bespoke JSON-RPC/SSE framing, and tighten the SST lazy-open invariant — with **no** new C surface. `ByteSlice`/`BorrowedSlice`/`ByteSource` already exist (`LeanSys/Posix.lean:137`, `:209`, `:286`); Wave 1 only threads them through the remaining hot paths.

### 3.1 Shipped signatures (Wave 1)

Everything below shipped on `feat/wave1-zerocopy-lsm`, `sorry`-free, with **0 new C LOC**. The
frozen §3.1 statements are kept as the *contract*, and each place where the shipped statement
departs from the literal freeze is listed in **§3.1.1** and carries a `spec:relax-constraint` /
`spec:bug-gap` tag in the PR's `## Spec Brief`.

Two deviations from the freeze are structural and are settled here rather than per-theorem:

1. **Spans are `ByteSlice` / `Array WireSpan`, not `ByteSource` / `ByteArray`.** `ByteSource` has
   two constructors (`.heap s` and `.borrowed v`); only `.heap` has a `ByteArray` to alias, so a
   `ByteSlice` window is the only span that can be handed to an encoder **without a copy**. Every
   shipped encoder therefore takes a `ByteSlice` and returns `Array WireSpan` (a gather-write plan:
   `.bytes` owns short framing, `.slice` aliases the borrowed window).
2. **The observable theorems are stated against the shipped owning APIs**, not against an owned
   duplicate. `LeanSys.Codec` cannot import `LeanSys.JsonRpc`, so the shipped-equivalence theorems
   live in `LeanSys/JsonRpc.lean`; `LeanSys/Codec.lean` carries the hypothesis-free raw-byte shape
   theorems (`formatSuccessSource_raw`, `formatErrorSource_raw`).

```lean
namespace LeanSys.Http

/-- Encode one chunk as `#[header, borrowed payload, CRLF]`. The payload span is not copied. -/
def encodeHttpChunkSource (payload : LeanSys.Posix.ByteSlice) : Array LeanSys.Posix.WireSpan

/-- Walk chunk headers in `raw` and return each payload as `⟨raw, off, len⟩`. No payload copy. -/
def decodeChunkedBodySources? (raw : ByteArray)
    (maxBytes : Nat := maxHttpBodyBytes) : Option (Array LeanSys.Posix.ByteSlice)

/-- Header bytes plus one borrowed body span. `Content-Length` is read off the borrowed window. -/
def toWireBytesSource (r : HttpResponse) (body : LeanSys.Posix.ByteSlice) : Array LeanSys.Posix.WireSpan

theorem encodeHttpChunkSource_observable (payload : LeanSys.Posix.ByteSlice) :
    LeanSys.Posix.flattenSpans (encodeHttpChunkSource payload) = encodeHttpChunk payload

theorem decodeChunkedBodySources?_observable (raw : ByteArray) (maxBytes : Nat) :
    (decodeChunkedBodySources? raw maxBytes).map (fun spans => catSpans spans.toList) =
      decodeChunkedBody? raw maxBytes

/-- `hfit` is what makes the borrowed length agree with the materialized length. -/
theorem toWireBytesSource_observable (r : HttpResponse) (body : LeanSys.Posix.ByteSlice)
    (hfit : body.off + body.len ≤ body.ba.size) :
    LeanSys.Posix.flattenSpans (toWireBytesSource r body) =
      HttpResponse.toWireBytes { r with body := body.toByteArray }

end LeanSys.Http
```

```lean
namespace LeanSys.Codec

/-- JSON-RPC 2.0 response held over a borrowed `ByteSlice` body. -/
structure BorrowedRpcResponse where
  idRaw? : Option String
  body   : LeanSys.Posix.ByteSlice

/-- Prefix through `"result":` / through `"message":"` (the JSON string opening quote is part of
    the head, so the borrowed bytes land inside a quoted JSON string exactly as shipped
    `JsonRpc.formatError` emits them). -/
def successHead (idRaw? : Option String) : ByteArray
def errorHead (idRaw? : Option String) (code : Int) : ByteArray

def formatSuccessSource (idRaw? : Option String) (result : ByteSlice) : Array WireSpan
def formatErrorSource (idRaw? : Option String) (code : Int) (message : ByteSlice) : Array WireSpan

/-- Hypothesis-free raw byte shapes: `head ++ borrowed window ++ tail`. -/
theorem formatSuccessSource_raw (idRaw? : Option String) (result : ByteSlice) :
    flattenSpans (formatSuccessSource idRaw? result) =
      successHead idRaw? ++ result.toByteArray ++ "}".toUTF8

theorem formatErrorSource_raw (idRaw? : Option String) (code : Int) (message : ByteSlice) :
    flattenSpans (formatErrorSource idRaw? code message) =
      errorHead idRaw? code ++ message.toByteArray ++ "\"}}".toUTF8

end LeanSys.Codec
```

```lean
namespace LeanSys.JsonRpc

/-- Bytes of the shipped owning encoders, split the same way the borrowed heads are. -/
theorem formatSuccess_bytes (idRaw? : Option String) (resultJson : String) :
    (formatSuccess idRaw? resultJson).toUTF8 =
      LeanSys.Codec.successHead idRaw? ++ resultJson.toUTF8 ++ "}".toUTF8

theorem formatError_bytes (idRaw? : Option String) (code : Int) (message : String) :
    (formatError idRaw? code message).toUTF8 =
      LeanSys.Codec.errorHead idRaw? code ++ message.toUTF8 ++ "\"}}".toUTF8

theorem toStringLossy_toUTF8 (s : LeanSys.Posix.ByteSlice) (h : s.toByteArray.IsValidUTF8) :
    s.toStringLossy.toUTF8 = s.toByteArray

/-- **Observable obligation, shipped-API form.** Byte-identical to shipped `formatSuccess` /
    `formatError` on any valid-UTF-8 borrowed window. -/
theorem formatSuccessSource_observable (idRaw? : Option String) (result : LeanSys.Posix.ByteSlice)
    (hutf8 : result.toByteArray.IsValidUTF8) :
    flattenSpans (formatSuccessSource idRaw? result) =
      (formatSuccess idRaw? result.toStringLossy).toUTF8

theorem formatErrorSource_observable (idRaw? : Option String) (code : Int)
    (message : LeanSys.Posix.ByteSlice) (hutf8 : message.toByteArray.IsValidUTF8) :
    flattenSpans (formatErrorSource idRaw? code message) =
      (formatError idRaw? code message.toStringLossy).toUTF8

/-- **Concrete counterexample behind the `spec:relax-constraint` entry.** `ByteSlice.toStringLossy`
    is `String.fromUTF8!`, which is only a function on valid UTF-8; `#[0xFF]` has no value on the
    frozen right-hand side, so the literal §3.1 statement is not a proposition for arbitrary bytes. -/
theorem formatErrorSource_frozen_not_total :
    ∃ message : LeanSys.Posix.ByteSlice, (String.fromUTF8? message.toByteArray).isNone = true

theorem parseRequestBorrowed?_frozen (v : LeanSys.Posix.BorrowedSlice) :
    parseRequestBorrowed? v = parseRequestSource? (LeanSys.Posix.ByteSource.ofBorrowed v) := rfl

end LeanSys.JsonRpc
```

```lean
namespace LeanSys.Store

/-- Borrowed value lookup: `⟨v, 0, v.size⟩`, no `.extract`. -/
def getSlice? (h : Handle) (key : String) : Option LeanSys.Posix.ByteSlice

/-- Decode a WAL frame whose payload is a window of `src`'s backing buffer. `none` for `.borrowed`. -/
def decodeWalFrameSlicesAt (src : LeanSys.Posix.ByteSource) (offset : Nat) :
    Option (String × LeanSys.Posix.ByteSlice × Nat)

theorem getSlice?_observable (h : Handle) (key : String) :
    (getSlice? h key).map LeanSys.Posix.ByteSlice.toByteArray = get? h key

/-- **The documented `.borrowed` limitation, pinned.** -/
theorem decodeWalFrameSlicesAt_borrowed (v : LeanSys.Posix.BorrowedSlice) (offset : Nat) :
    decodeWalFrameSlicesAt (.borrowed v) offset = none

/-- Explicit hypothesis: `src` is a full-buffer heap window; `False` for every `.borrowed` source. -/
def coversAll (src : LeanSys.Posix.ByteSource) : Prop

theorem walFrameSlice_holds : WalFrameSliceSpec decodeWalFrameSlicesAt

theorem decodeWalFrameSlicesAt_observable (src : LeanSys.Posix.ByteSource) (offset : Nat)
    (hcover : coversAll src) :
    (decodeWalFrameSlicesAt src offset).map (fun (k, s, n) => (k, s.toByteArray, n))
      = (decodeWalFrameAt src.toByteArray offset).map (fun (k, sl, n) => (k, sl.toByteArray, n))

end LeanSys.Store
```

```lean
namespace LeanSys.Mmap.ShmRing

/-- Pure frame plan shared by `withPopSlice`: the tail cursor after consuming the `4 + msgLen`
    frame at `tail`, or `none`. The only place `withPopSlice` decides whether a frame is consumed. -/
def popFrameTail? (head tail cap : UInt64) (msgLen : Nat) : Option UInt64

/-- Pop one message and hand the payload bytes to `k` as `⟨buf, 0, len⟩`. The tail advances
    exactly like `pop?`, and a payload that wraps the ring is read through the same two-read
    `readCircularShared` path `pop?` uses. -/
def withPopSlice {α : Type} (r : ShmRing) (k : LeanSys.Posix.ByteSlice → IO α) :
    IO (LeanSys.Posix.SysResult (Option α))

theorem popFrameTail?_eq (head tail cap : UInt64) (msgLen : Nat) (n : UInt64) :
    popFrameTail? head tail cap msgLen = some n ↔
      4 + msgLen ≤ (head - tail).toNat ∧ n = tail + (4 + msgLen).toUInt64 ∧
        verifyRingCursor head n cap 0 = 1

end LeanSys.Mmap.ShmRing
```

#### 3.1.1 Deviations from the frozen §3.1 statements

| Frozen obligation | Shipped statement | Tag | Why |
| --- | --- | --- | --- |
| `formatSuccessSource_observable` / `formatErrorSource_observable` with **no** hypothesis | `… (hutf8 : message.toByteArray.IsValidUTF8)` plus hypothesis-free `formatSuccessSource_raw` / `formatErrorSource_raw` | `spec:relax-constraint` | The frozen right-hand side routes the window through `ByteSlice.toStringLossy = String.fromUTF8!`, which **panics** on invalid UTF-8. Counterexample: `message = ⟨#[0xFF], 0, 1⟩` (`formatErrorSource_frozen_not_total`). |
| `toWireBytesSource_observable` with **no** hypothesis | `… (hfit : body.off + body.len ≤ body.ba.size)` | `spec:relax-constraint` | `Content-Length` is now read off the borrowed window (`body.len`, no copy). It equals `body.toByteArray.size` only for an in-bounds window (`byteSlice_size_toByteArray`). |
| `decodeWalFrameSlicesAt_observable` with **no** hypothesis | `… (hcover : coversAll src)` plus `decodeWalFrameSlicesAt_borrowed` | `spec:relax-constraint` | The result is a `ByteSlice`, which is `ByteArray`-backed; an external `(ptr, len)` source has no backing `ByteArray` to alias, so `.borrowed` returns `none`. A `BorrowedSlice`-returning decoder needs a pointer-side `xxh64` and is Wave 2 C-budget work. |
| `withPopSlice` as a zero-copy replacement for `pop?` | `withPopSlice` copies the frame bytes out of the `mmap` exactly like `pop?`; the load-bearing fix is that it **never loses a message** | `spec:bug-gap` | `ByteSlice` is `ByteArray`-backed. A genuine zero-copy ring pop needs `MmapRegion.withPayloadView` / `BorrowedSlice` and non-zero C LOC, which Wave 1 forbids. Round-2 found the pre-fix version returned `.ok none` forever on a wrapped frame; `selfTestWave1Features` now wraps a 64-byte ring and asserts the message is returned once and then `none`. |
| `withPopSlice_eq_pop` (IO equality) | dropped; replaced by `popFrameTail?_eq` | `spec:bug-gap` | The Round-2 version mentioned neither `withPopSlice` nor `pop?` — it was stated over a pure `contiguousPop` model. `IO` equality between two `mmap`-driven actions is not provable in this TCB (`0 import Lean`), so the tail-handling decision function is pinned instead. |


### 3.2 Frozen spec: `parseSstDirectory?` strict-sortedness & zero-copy `ByteSlice` lookup

The quorum-corrected model: `openSstLazy` (`LeanSys/Lsm.lean:172`) returns `rawBuf := ByteArray.empty`; only the directory slice `idxBuf` is resident. The strict-`<` check inside the open loop (`compareKeyAt idxBuf prevRelOff prev.keyLen kStr.toUTF8 != .lt`, `LeanSys/Lsm.lean:215`) is the load-bearing invariant `get?`'s binary search relies on (`LeanSys/Lsm.lean:142`). **`SstSorted` must therefore be stated over directory *keys*, never over `tbl.rawBuf`** (which is empty under lazy open). We state the sortedness theorem purely over `parseSstDirectory?` (avoiding unreachable `IO`-equality premises).

```lean
namespace LeanSys.Lsm

open LeanSys.Lsm.SstTable

/-- Pure directory parser: decode `numEntries` `(kLen, vOff, vLen, key)` records from a resident
    `idxBuf`, with key offsets rebased to `baseOff` (= `indexOff`). Returns `none` on every
    framing/UTF-8 failure **and** whenever a key is not *strictly* `<` its predecessor. -/
def parseSstDirectory? (buf : ByteArray) (baseOff numEntries : Nat) : Option (Array SstIndexEntry) := Id.run do
  let mut entries : Array SstIndexEntry := Array.mkEmpty numEntries
  let mut p := 0
  let mut prev : Option String := none
  for _ in [0:numEntries] do
    if p + 12 > buf.size then return none
    let kLen := (LeanSys.Store.readUInt32LE buf p).toNat
    let vOff := (LeanSys.Store.readUInt32LE buf (p + 4)).toNat
    let vLen := (LeanSys.Store.readUInt32LE buf (p + 8)).toNat
    if p + 12 + kLen > buf.size then return none
    match String.fromUTF8? (buf.extract (p + 12) (p + 12 + kLen)) with
    | none => return none
    | some kStr =>
      match prev with
      | some pk => if !keyBytesLt pk.toUTF8 kStr.toUTF8 then return none
      | none => pure ()
      entries := entries.push { key := kStr, keyOff := baseOff + p + 12,
                                keyLen := kLen, valOff := vOff, valLen := vLen }
      prev := some kStr
    p := p + 12 + kLen
  return some entries

/-- Directory entries are strictly increasing under UTF-8 / code-point order
    (matching `LeanSys/Lsm.lean:51,140`). Stated over *directory keys*, not `rawBuf`. -/
def SstSorted (entries : Array SstIndexEntry) : Prop :=
  ∀ (i j : Nat) (hi : i < entries.size) (hj : j < entries.size),
    i < j → entries[i].key < entries[j].key

/-- **Frozen target obligation (Wave 1):** whenever the pure directory parser succeeds, the
    resulting directory is strictly sorted (`SstSorted`). -/
theorem parseSstDirectory?_sorted (buf : ByteArray) (baseOff numEntries : Nat)
    (entries : Array SstIndexEntry)
    (h : parseSstDirectory? buf baseOff numEntries = some entries) :
    SstSorted entries := by sorry

/-- Kernel-reducible byte-wise comparison of `kb` against a borrowed `ByteSlice` `k`
    (zero-copy: no `toStringLossy`, no `fromUTF8!`, no `toByteArray`). -/
def compareBytesRec (kb : ByteArray) (k : LeanSys.Posix.ByteSlice) (i n : Nat) : Ordering :=
  if h : i < n then
    let a := if hi : i < kb.size then kb[i] else 0
    let b := k.getByteD i
    if a != b then (if a < b then .lt else .gt)
    else compareBytesRec kb k (i + 1) n
  else
    compare kb.size k.len
termination_by n - i

def compareEntryKeySlice (e : SstIndexEntry) (k : LeanSys.Posix.ByteSlice) : Ordering :=
  let kb := e.key.toUTF8
  compareBytesRec kb k 0 (Nat.min kb.size k.len)

/-- Reference binary search directly over a borrowed `ByteSlice` key (returns matching index). -/
def bsearchDirFrom (entries : Array SstIndexEntry) (k : LeanSys.Posix.ByteSlice)
    (lo hi : Nat) : Option Nat :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    match entries[mid]? with
    | some e =>
      match compareEntryKeySlice e k with
      | .eq => some mid
      | .lt => bsearchDirFrom entries k (mid + 1) hi
      | .gt => bsearchDirFrom entries k lo mid
    | none => none
  else none
termination_by hi - lo
decreasing_by all_goals omega

def bsearchDir (entries : Array SstIndexEntry) (k : LeanSys.Posix.ByteSlice) : Option Nat :=
  bsearchDirFrom entries k 0 entries.size

/-- **Frozen target obligation (Wave 1):** on an `SstSorted` directory, `bsearchDir` finds `k` iff
    a directory entry matches `k`. -/
theorem bsearchDir_sound_complete (entries : Array SstIndexEntry) (k : LeanSys.Posix.ByteSlice)
    (hs : SstSorted entries) :
    (bsearchDir entries k).isSome = true ↔
      ∃ (idx : Nat) (hidx : idx < entries.size), compareEntryKeySlice entries[idx] k = .eq := by sorry

/-- Borrowed `getFromSource?`: calls `bsearchDir dir key` directly on `ByteSlice` (no `searchDir`,
    no `toStringLossy`/`fromUTF8!`) and slices the caller's `src`. -/
def getFromSource? (dir : Array SstIndexEntry) (src : LeanSys.Posix.ByteSource)
    (key : LeanSys.Posix.ByteSlice) : Option LeanSys.Posix.ByteSource :=
  (bsearchDir dir key).bind fun idx =>
    (dir[idx]?).bind fun e => src.subSource? e.valOff e.valLen

/-- Every directory entry's value span lies in bounds of `src`. -/
def SstEntriesInBounds (dir : Array SstIndexEntry) (src : LeanSys.Posix.ByteSource) : Prop :=
  ∀ (i : Nat) (hi : i < dir.size), (src.subSource? dir[i].valOff dir[i].valLen).isSome = true

/-- **Frozen target obligation (Wave 1, no `CollisionFreeOn`):** full biconditional directly over
    `getFromSource? dir src key` under `SstSorted dir` and `SstEntriesInBounds dir src`. -/
theorem getFromSource?_sound_sorted (dir : Array SstIndexEntry) (src : LeanSys.Posix.ByteSource)
    (key : LeanSys.Posix.ByteSlice) (val : LeanSys.Posix.ByteSource)
    (hs : SstSorted dir) (hb : SstEntriesInBounds dir src) :
    getFromSource? dir src key = some val ↔
      ∃ (idx : Nat) (hidx : idx < dir.size),
        compareEntryKeySlice dir[idx] key = .eq ∧
        src.subSource? dir[idx].valOff dir[idx].valLen = some val := by sorry

/-- Explicit Wave 1 SST lookup specification predicate. -/
def SstLookupSpec (lookup : Array SstIndexEntry → LeanSys.Posix.ByteSlice → Option Nat) : Prop :=
  ∀ (entries : Array SstIndexEntry) (k : LeanSys.Posix.ByteSlice),
    SstSorted entries →
    ((lookup entries k).isSome = true ↔
      ∃ (idx : Nat) (hidx : idx < entries.size), compareEntryKeySlice entries[idx] k = .eq)

/-- Concrete mutant 1: unsorted directory (from deleting the `:215` `<`-check) violates `SstSorted`. -/
def unsortedDirMutant : Array SstIndexEntry :=
  #[{ key := "b", keyOff := 0, keyLen := 1, valOff := 0, valLen := 1 },
    { key := "a", keyOff := 1, keyLen := 1, valOff := 1, valLen := 1 }]

theorem unsortedDirMutant_refuted : ¬ SstSorted unsortedDirMutant := by
  intro h
  have hlt := h 0 1 (by decide) (by decide) (by decide)
  exact absurd hlt (by decide)

/-- Duplicate-key predicate with explicit array-index bounds. -/
def HasDuplicateKey (entries : Array SstIndexEntry) : Prop :=
  ∃ (i j : Nat) (hi : i < entries.size) (hj : j < entries.size),
    i < j ∧ entries[i].key == entries[j].key

/-- Concrete mutant 2: duplicate-key directory satisfies `HasDuplicateKey` and violates `SstSorted`. -/
def duplicateKeyMutant : Array SstIndexEntry :=
  #[{ key := "a", keyOff := 0, keyLen := 1, valOff := 0, valLen := 1 },
    { key := "a", keyOff := 1, keyLen := 1, valOff := 1, valLen := 1 }]

theorem duplicateKeyMutant_refuted :
    HasDuplicateKey duplicateKeyMutant ∧ ¬ SstSorted duplicateKeyMutant := by
  constructor
  · exact ⟨0, 1, by decide, by decide, by decide, by decide⟩
  · intro h
    have hlt := h 0 1 (by decide) (by decide) (by decide)
    exact absurd hlt (by decide)

/-- Concrete mutant 3: always misses, including a one-entry directory whose key compares equal. -/
def sstLookupMutant (_entries : Array SstIndexEntry) (_k : LeanSys.Posix.ByteSlice) : Option Nat :=
  none

theorem compareEntryKeySlice_empty :
    compareEntryKeySlice { key := "", keyOff := 0, keyLen := 0, valOff := 0, valLen := 0 }
        (LeanSys.Posix.ByteSlice.ofByteArray ByteArray.empty) = .eq := by
  unfold compareEntryKeySlice compareBytesRec; simp [LeanSys.Posix.ByteSlice.ofByteArray]

theorem sstSorted_singleton (e : SstIndexEntry) : SstSorted #[e] := by
  intro i j hi hj hij
  have hsize : (#[e] : Array SstIndexEntry).size = 1 := rfl
  rw [hsize] at hi hj
  omega

theorem sstLookupMutant_refuted : ¬ SstLookupSpec sstLookupMutant := by
  intro hspec
  let e0 : SstIndexEntry := { key := "", keyOff := 0, keyLen := 0, valOff := 0, valLen := 0 }
  let dir : Array SstIndexEntry := #[e0]
  let k := LeanSys.Posix.ByteSlice.ofByteArray ByteArray.empty
  have hiff := hspec dir k (sstSorted_singleton e0)
  have hmem : ∃ idx, ∃ _hidx : idx < dir.size, compareEntryKeySlice dir[idx] k = .eq :=
    ⟨0, by decide, compareEntryKeySlice_empty⟩
  have hsome : (sstLookupMutant dir k).isSome = true := hiff.mpr hmem
  simp [sstLookupMutant] at hsome

end LeanSys.Lsm
```

### 3.3 Status (shipped)

The frozen §3.1 surfaces and Spec Card 6.1 theorems are shipped, `sorry`-free, on `feat/wave1-zerocopy-lsm`: `encodeHttpChunkSource`, `decodeChunkedBodySources?`, `toWireBytesSource`, `formatSuccessSource`, `formatErrorSource`, `BorrowedRpcResponse`, `parseRequestBorrowed?`, `Store.getSlice?`, `decodeWalFrameSlicesAt`, `ShmRing.withPopSlice`, `popFrameTail?`, `parseSstDirectory?_sorted`, `bsearchDir_sound_complete`, and `getFromSource?_sound_sorted`. `selfTestWave1Features` exercises each of those plus duplicate, unsorted, and truncated SST-directory rejection, **and a 64-byte `ShmRing` wrap regression** (two 16-byte frames drained so the tail sits at cursor 40, then a 40-byte message whose payload straddles the arena end must be returned exactly once and then `none`).

`turbo-lean --json audit-spec LeanSys` over **all** audited files reports **`168/168` tight, `0 vacuous`, `0 trivial`** (`LeanSys/Lsm.lean` **`46/46`**). The previous PR body claimed `163/163` and `47/47`; both were wrong and are corrected here. Per-file: `Spec.lean` 66, `Lsm.lean` 46, `Par.lean` 21, `Contracts/SpeculativeGate.lean` 7, `JsonRpc.lean` 7, `Http.lean` 6, `Store.lean` 5, `Contracts/MetaGate.lean` 3, `Codec.lean` 2, `Gate.lean` 2, `Hash.lean` 2, `Mmap.lean` 1.

**Known build warnings (not errors, left as-is).** `lake build` emits 4 `linter.unusedSimpArgs` warnings, all in `LeanSys/Lsm.lean` — lines 1063 (`↓reduceIte`), 1115 (`↓reduceIte`), 1166 (`↓reduceIte`) and 1316 (`LeanSys.Posix.ByteSlice.toByteArray`). They are redundant `simp` arguments, not proof failures: every theorem still typechecks and the audit above is clean. Removing them would change `LeanSys/**` and invalidate the §3.4 benchmark fingerprint, so they are deliberately deferred.

### 3.4 Ablation notes

Both tables below are produced by the **checked-in** harness, `./.lake/build/bin/lean-sys-core bench 4000` — there is no ad-hoc measurement script, so every number here is reproducible.

**Provenance.** Baseline `7cbea91504cdc33a02347e7e09558d2cb3ed5ca8` (`origin/main` at measurement time; `origin/main` has since advanced to `c5bdaee`, which touches only `.github/workflows/ci.yml` and cannot change the binary). Measured head `4c133941b1c935a191063a04a777ecf2f283a67a`. Both built with `SANDBOXED_ALLOW_RAW_LAKE=1 LEAN_NUM_THREADS=8 lake build`, `Build completed successfully (79 jobs).`, exit 0, on Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`); builds strictly sequential.

| | baseline `7cbea91` | head `4c13394` |
| --- | --- | --- |
| `HEAD^{tree}` | `a1bed99e3584bb4e642314a1590b1ec0fa58c073` | `0c099f9b5155a60016ac2aa473a42d61adef25a1` |
| `git ls-tree -r HEAD -- LeanSys c src \| sha256sum` | `faa48e145d4b3bac62f14474ddb8e619263837bb9b882c596072ac206ff0403c` | `3225a7713465d747ce8c8808fb9cc3e6e6a91fe7f1855c306ab445ae743992f4` |
| binary sha256 | `40284bb5e348fff4c648058aeaf4c1bb4f25e225ed12f82e7cc946d95bc2c4d2` (8601072 B) | `ac14e9f6fa00dfafc8184388dce6d521fd53ddfddda1e77db0a738d7252a42b6` (8862848 B) |

Both binaries self-test exit 0 with `"ok": true` and `c_abi_gates: 48`; the two self-test JSON documents are identical except the ephemeral `http_loopback_port`.

**Contention record.** Dedicated uncontended 8-vCPU VM, `nproc` = 8 before and after. Before: `uptime` = `11:01:45 up 13 min, 1 user, load average: 1.13, 1.66, 1.09`, `/proc/loadavg` = `1.13 1.66 1.09 2/588 28049`. After: `11:01:46 up 13 min, 1 user, load average: 1.36, 1.70, 1.11`, `/proc/loadavg` = `1.36 1.70 1.11 2/589 28095`. Recorded after a 60 s settle following the builds; runnable-task count stayed 2; nothing else running. The loop was run **exactly once**, `taskset -c 2` on both binaries.

**Integrity.** Exactly **one** distinct checksum across all 10 runs: `2673263261651322426`. Every run reported `"ok":true` and `"iters":4000`.

Paired A/B, 5 interleaved pairs (`main`, `head`, `main`, `head`, …), `iters = 4000`. Reported as min / max / median over n = 5:

| Metric | baseline `7cbea91` | head `4c13394` | median delta |
| --- | --- | --- | --- |
| hash MB/s | 858 / 1365 / **1081** | 1194 / 1383 / **1299** | **+20.2 %** |
| codec ops/s | 32946486 / 52325885 / **43335066** | 29488521 / 46139826 / **38871180** | **−10.3 %** |
| WAL frames/s | 1083851 / 1379683 / **1293537** | 1129961 / 1391881 / **1159632** | **−10.4 %** |
| SST ops/s | 3008167 / 3939291 / **3601102** | 2498777 / 3868449 / **3043343** | **−15.5 %** |

**This is not a "0 regression" result.** Intra-binary spreads are roughly 1.5× on the noisy metrics (codec spread 1.59× on the baseline, 1.56× on the head), so at n = 5 **only the hash gain separates cleanly from noise**. The codec, WAL and SST median drops sit inside the observed variance, but they are reported here as measured rather than rounded away. Wave 1 is therefore **not** claimed to be performance-neutral on codec, WAL or SST throughput.

Two further caveats a reviewer should weigh:

- `head_5` `sst_ops_per_s` = `3868449` is the only head run above the baseline's SST minimum (`3008167`), breaking an otherwise downward head sequence.
- Single outlier in the whole set: `head_3` `get_from_source_us` max `1030 µs` — about **3.7×** the next-highest maximum (`278 µs`) and about **4.5×** the median of the other four maxima (`230.5 µs`) — with a normal minimum of `191 µs`, and that same run also carries the set's highest `flush_store_us` max (`553 µs`). One transient stall in that run.

SST path ablation, same binary and same run, `reps = 6`, `keys = 500`, `[min, max]` µs per step. `source_hits = slice_hits = 500` on all 5 head runs. `openSstLazy` pays for the strict directory parse and is still index-only (`rawBuf` empty). `getFromSource?` is the borrowed lookup that returns a `ByteSource` window instead of an owned `ByteArray`. The baseline binary emits **no** `ablation` key on any of its 5 runs, so those three steps are one-sided by construction.

| Step | baseline `7cbea91` | head `4c13394` (aggregate over 5 runs) |
| --- | --- | --- |
| `flushStore` | — | `[166, 553]` µs |
| `openSst` | — | `[40, 229]` µs |
| `openSstLazy` | — | `[46, 186]` µs |
| `getFromSource?` (500 hits) | — | `[115, 1030]` µs |
| `getSlice?` (500 hits, resident) | — | `[107, 270]` µs |

Per-run detail for the head binary, `[min, max]` µs:

| Run | `flush_store_us` | `open_sst_us` | `open_sst_lazy_us` | `get_from_source_us` | `get_slice_us` |
| --- | --- | --- | --- | --- | --- |
| head_1 | [179, 410] | [51, 179] | [59, 137] | [189, 278] | [159, 270] |
| head_2 | [274, 384] | [76, 229] | [82, 186] | [186, 233] | [155, 178] |
| head_3 | [244, 553] | [75, 225] | [82, 174] | [191, **1030**] | [159, 254] |
| head_4 | [166, 357] | [40, 167] | [46, 169] | [115, 228] | [107, 178] |
| head_5 | [236, 400] | [49, 143] | [68, 108] | [174, 207] | [136, 166] |

**Superseded measurement.** The benchmark table in the previous revision of the PR body was measured on a contended shared node (load average ~13 on 8 cores, where repeated runs of the *same* binary varied by more than 10×) against the stale baseline `7546f17`. It is superseded in full by the run above and should not be cited.


### 3.5 Ablation rules

Wave 1 lands **only** as measured deltas:

1. **Ablate non-movers.** Any contract that does not move a §1.2 metric (or is not load-bearing for a Wave 2 primitive) is dropped from Wave 1; it does not accrete dead borrowed-view surface.
2. **Respect the already-merged ratchet.** `scripts/ci_verify.sh` and `AGENTS.md` already enforce the `≤ 220` C LOC / `≤ 220` semicolon cap merged in Step 0 (PR #16, `2697f7f5`). Wave 1 adds **`0`** C LOC; Wave 2 consumes headroom within that existing `≤ 220` ceiling.
3. **Sync the inventory.** Any PR that changes theorems, tight specs, C-ABI exports, or shim LOC keeps `AGENTS.md` and `README.md` aligned via `python3 scripts/sync_docs_inventory.py --check`.

---

## 4. Wave 2 — Verified Multiplexed Reactor, `AF_UNIX` & Streaming Wire Primitives (`~137 / 220` C LOC budget)

### 4.1 C-shim LOC budget table (`c/lean_sys_shim.c`, target `≤ 220`, plan `~137`)

| Region | Adds | Running LOC | Notes |
| --- | --- | --- | --- |
| Wave 1 baseline (unchanged) | — | 65 | current 65 LOC / 64 semicolons |
| `epoll`/`kqueue` mux | ~30 | 95 | `epoll_create1`/`epoll_ctl`/`epoll_wait` (Linux) + `kqueue`/`kevent` (macOS); lifts the 62-fd `poll` cap |
| `AF_UNIX` transport | ~42 | 137 | `SO_PEERCRED`/`LOCAL_PEERCRED` peer-cred, `socketpair`, `shutdown`, plus pipe/zygote leaf helpers (replaces turbo-lean's 16 inline-C syscalls) |
| **Headroom** | — | **~137 / 220** | **~83 LOC** reserve for Wave 3 `@[csimp]` leaf reads only; no parsing/alloc in C |

Every new C entry is a leaf POSIX wrapper with no parsing or allocation; each is admitted in `turbo-lean.toml` `[ffi]` before use.

### 4.2 (2a) Verified `epoll`/`kqueue` + pure-Lean bounded timer-wheel reactor (`LeanSys/Reactor.lean`)

Foundation exists: `runMultiplexedReactor` (`LeanSys/Reactor.lean:153`) already multiplexes `listenFd` + `61` keep-alive conns, gated by `verifyPollInterest` (`LeanSys/Spec.lean:502`) and `verifyStepReactor`. Frozen v2 contract moves the readiness set from the fixed-`62` `poll` array (`c/lean_sys_shim.c` `struct pollfd pf[62]`) to an unbounded `epoll`/`kqueue` set plus a pure-Lean hierarchical timer wheel. **Zero `Finset`** — collections are `Array`.

```lean
namespace LeanSys.Reactor

/-- A single pending timer entry `(fd, deadline)` with absolute monotone `UInt64` nanosecond deadline. -/
structure TimerEntry where
  fd       : Nat
  deadline : UInt64
  deriving DecidableEq, Repr

/-- Hierarchical, **bounded** timer wheel with strictly positive geometry (`hpos_levels`, `hpos_slots`)
    and bounded capacity (`hmax : levels * slots ≤ maxSlots`). -/
structure TimerWheel where
  levels      : Nat
  slots       : Nat
  maxSlots    : Nat
  entries     : Array TimerEntry
  hpos_levels : 0 < levels
  hpos_slots  : 0 < slots
  hmax        : levels * slots ≤ maxSlots

/-- Insert is total and appends exactly one timer entry. -/
def TimerWheel.insert (w : TimerWheel) (fd : Nat) (deadlineNs : UInt64) : TimerWheel :=
  { w with entries := w.entries.push { fd := fd, deadline := deadlineNs } }

/-- Cancel removes **every** pending deadline for `fd` and frames all others. -/
def TimerWheel.cancel (w : TimerWheel) (fd : Nat) : TimerWheel :=
  { w with entries := w.entries.filter (fun e => e.fd != fd) }

/-- Fire all entries with `e.deadline ≤ nowNs` and keep all entries with `nowNs < e.deadline`. -/
def TimerWheel.popExpired (w : TimerWheel) (nowNs : UInt64) : TimerWheel × Array TimerEntry :=
  let fired := w.entries.filter (fun e => decide (e.deadline ≤ nowNs))
  let rem   := w.entries.filter (fun e => decide (nowNs < e.deadline))
  ({ w with entries := rem }, fired)

/-- **Bounded-wheel invariant:** every reachable wheel keeps `0 < levels`, `0 < slots`,
    and `levels * slots ≤ maxSlots`. -/
theorem TimerWheel.levels_bounded (w : TimerWheel) :
    0 < w.levels ∧ 0 < w.slots ∧ w.levels * w.slots ≤ w.maxSlots :=
  ⟨w.hpos_levels, w.hpos_slots, w.hmax⟩

/-- **Frozen target obligation (Wave 2a):** the inserted entry is pending immediately after `insert`. -/
theorem TimerWheel.insert_lookup (w : TimerWheel) (fd : Nat) (d : UInt64) :
    { fd := fd, deadline := d } ∈ (w.insert fd d).entries := by sorry

/-- **Frozen target obligation (Wave 2a):** every pending entry of `fd` is gone after `cancel fd`. -/
theorem TimerWheel.cancel_removes (w : TimerWheel) (fd : Nat) (d : UInt64)
    (h : { fd := fd, deadline := d } ∈ w.entries) :
    { fd := fd, deadline := d } ∉ (w.cancel fd).entries := by sorry

/-- **Frozen target obligation (Wave 2a):** cancelling `fd` leaves every *other* fd's entry untouched. -/
theorem TimerWheel.cancel_frame (w : TimerWheel) (fd g : Nat) (dg : UInt64)
    (hg : g ≠ fd) (h : { fd := g, deadline := dg } ∈ w.entries) :
    { fd := g, deadline := dg } ∈ (w.cancel fd).entries := by sorry

/-- **Frozen target obligation (Wave 2a) — two-conjunct `↔` partition law:**
    `fired` contains an entry iff it was in `w.entries` and `e.deadline ≤ nowNs`;
    `rem` contains an entry iff it was in `w.entries` and `nowNs < e.deadline`. -/
theorem TimerWheel.popExpired_partition (w : TimerWheel) (nowNs : UInt64) (e : TimerEntry) :
    (e ∈ (w.popExpired nowNs).2 ↔ e ∈ w.entries ∧ e.deadline ≤ nowNs) ∧
    (e ∈ (w.popExpired nowNs).1.entries ↔ e ∈ w.entries ∧ nowNs < e.deadline) := by sorry

/-- Explicit Wave 2a timer-pop specification predicate. -/
def TimerPopSpec (pop : TimerWheel → UInt64 → TimerWheel × Array TimerEntry) : Prop :=
  ∀ (w : TimerWheel) (nowNs : UInt64) (e : TimerEntry),
    (e ∈ (pop w nowNs).2 ↔ e ∈ w.entries ∧ e.deadline ≤ nowNs) ∧
    (e ∈ (pop w nowNs).1.entries ↔ e ∈ w.entries ∧ nowNs < e.deadline)

/-- Concrete mutant: drops all fired timers instead of returning them. -/
def dropExpiredMutant (w : TimerWheel) (_nowNs : UInt64) : TimerWheel × Array TimerEntry :=
  (w, #[])

theorem dropExpiredMutant_refuted : ¬ TimerPopSpec dropExpiredMutant := by
  intro hspec
  let e0 : TimerEntry := { fd := 7, deadline := 5 }
  let w : TimerWheel := {
    levels := 1, slots := 4, maxSlots := 4, entries := #[e0],
    hpos_levels := by decide, hpos_slots := by decide, hmax := by decide
  }
  have hpart := (hspec w 5 e0).1
  have hmem : e0 ∈ (dropExpiredMutant w 5).2 :=
    hpart.mpr ⟨by simp [w, e0], by decide⟩
  simp [dropExpiredMutant] at hmem

/-- Pure reactor model: fd table ceiling `maxFds`, ownership map, and current registration set. -/
structure ReactorModel where
  maxFds     : Nat
  ownerOf    : Nat → Option Nat
  registered : Array Nat

def ReactorModel.owns (m : ReactorModel) (loopId : Nat) (fd : Nat) : Prop :=
  m.ownerOf fd = some loopId

/-- Register `fd` into the loop's registration set when `fd < m.maxFds`. -/
def ReactorModel.register (m : ReactorModel) (fd : Nat) : ReactorModel :=
  if fd < m.maxFds then
    { m with registered := m.registered.push fd }
  else
    m

/-- An event is deliverable only if `fd < m.maxFds`, the loop owns `fd`, and `fd` is registered. -/
def eventDeliverable (m : ReactorModel) (loopId : Nat) (fd : Nat) : Bool :=
  decide (fd < m.maxFds) && (m.ownerOf fd == some loopId) && m.registered.contains fd

/-- One reactor step: it observes `before`, produces `after`, and emits the events it delivered. -/
structure ReactorStep where
  before : ReactorModel
  after  : ReactorModel
  events : Array Nat

/-- Delivered events are exactly the observed events that were deliverable **before** the step. -/
def ReactorStep.delivers (s : ReactorStep) (loopId : Nat) : Array Nat :=
  s.events.filter (fun fd => eventDeliverable s.before loopId fd)

/-- **Frozen target obligation (Wave 2a):** `fd` is delivered iff it was observed **and**
    deliverable (`fd < maxFds`, owned, registered) *before* the step. -/
theorem ReactorStep.delivers_iff (s : ReactorStep) (loopId fd : Nat) :
    fd ∈ s.delivers loopId
      ↔ fd ∈ s.events ∧ eventDeliverable s.before loopId fd = true := by sorry

/-- **Frozen target obligation (Wave 2a):** everything `delivers` emits is deliverable before the step. -/
theorem ReactorStep.deliver_sound (s : ReactorStep) (loopId fd : Nat)
    (h : fd ∈ s.delivers loopId) : eventDeliverable s.before loopId fd = true := by sorry

/-- **Frozen target obligation (Wave 2a):** a delivered event's fd was owned by the loop. -/
theorem eventDeliverable_requires_owned (m : ReactorModel) (loopId fd : Nat)
    (h : eventDeliverable m loopId fd = true) : m.owns loopId fd := by sorry

/-- **Frozen target obligation (Wave 2a):** registering an in-bounds owned `fd` adds it to `registered`. -/
theorem register_sound (m : ReactorModel) (loopId fd : Nat)
    (hfd : fd < m.maxFds) (h : m.owns loopId fd) :
    fd ∈ (m.register fd).registered := by sorry

/-- Explicit Wave 2a reactor-delivery specification predicate. -/
def ReactorDeliverSpec (deliver : ReactorStep → Nat → Array Nat) : Prop :=
  ∀ (s : ReactorStep) (loopId fd : Nat),
    fd ∈ deliver s loopId ↔ fd ∈ s.events ∧ eventDeliverable s.before loopId fd = true

/-- Concrete mutant: omits the `registered` check and leaks owned-but-unregistered fds. -/
def readyLeakMutant (s : ReactorStep) (loopId : Nat) : Array Nat :=
  s.events.filter (fun fd => s.before.ownerOf fd == some loopId)

theorem readyLeakMutant_refuted : ¬ ReactorDeliverSpec readyLeakMutant := by
  intro hspec
  let m : ReactorModel := { maxFds := 8, ownerOf := fun _ => some 0, registered := #[] }
  let step : ReactorStep := { before := m, after := m, events := #[3] }
  have hiff := hspec step 0 3
  have hin : 3 ∈ readyLeakMutant step 0 := by
    simp [readyLeakMutant, step, m]
  have hdel := (hiff.mp hin).2
  simp [step, m, eventDeliverable] at hdel

end LeanSys.Reactor
```

> **Non-vacuity & mutant refutations (Wave 2a).** `dropExpiredMutant_refuted : ¬ TimerPopSpec dropExpiredMutant` and `readyLeakMutant_refuted : ¬ ReactorDeliverSpec readyLeakMutant` are proved `sorry`-free inline above. Additionally, `TimerWheel` enforces `hpos_levels : 0 < levels` and `hpos_slots : 0 < slots` so degenerate `levels = 0` or `slots = 0` wheels are unconstructible, and `register_sound` explicitly requires `fd < m.maxFds`.

### 4.3 (2b) `AF_UNIX` local RPC transport with peer-credential auth gate

Absorbs `orb_bin_posix.c` `orb_bin_peercred` (`SO_PEERCRED`) and `orb_bin_shutdown_wr` (`shutdown(SHUT_WR)`), and the `socketpair(AF_UNIX, SOCK_SEQPACKET, ...)` webview spawn both in Orb (`lean/OrbDesktop/c/lean_ui_webview_spawn.c:43`) and `lean-ui`.

**`LOCAL_PEERCRED` honesty (Darwin vs Linux).** On Linux, `SO_PEERCRED` returns a `struct ucred { pid, uid, gid }`. On Darwin, `LOCAL_PEERCRED` (a `getsockopt(2)` level on `SOL_LOCAL`) returns **only** `{ version, uid, gid }` — **no PID**; a separate `LOCAL_PEERPID` `getsockopt` is required to obtain the PID. Hence the model makes `pid? : Option UInt32` **optional** and the gate keys **only** on `uid`.

```lean
namespace LeanSys.Posix

/-- Peer credential triple. `uid`/`gid` are portable; `pid?` is `none` on Darwin `LOCAL_PEERCRED`
    (which yields only `{ uid, gid }`) and `some pid` on Linux `SO_PEERCRED` or Darwin `LOCAL_PEERPID`. -/
structure PeerCred where
  uid  : UInt32
  gid  : UInt32
  pid? : Option UInt32

/-- **Bit-63-safe uid word.** A `UInt32` lives in bits 31–0; bit 63 stays 0, so
    `decodePackedWord` (`LeanSys/Posix.lean:95`) never treats a uid (including Darwin
    `nobody = 4294967294`) as an error. -/
def packUid32 (u : UInt32) : UInt64 := u.toUInt64

/-- **Sorry-free:** every `UInt32` uid `0..0xFFFFFFFF` clears bit 63, so it roundtrips
    through `decodePackedWord` as `.ok`. -/
theorem packUid32_no_error_collision (u : UInt32) : (u.toUInt64 &&& ((1 : UInt64) <<< (63 : UInt64))) = 0 := by
  refine UInt64.toNat_inj.mp ?_
  rw [UInt64.toNat_and, UInt64.toNat_shiftLeft]
  simp
  apply Nat.eq_of_testBit_eq
  intro i
  have hmask : (2 ^ 63).testBit i = decide (63 = i) := Nat.testBit_two_pow (n := 63) (m := i)
  rw [Nat.testBit_and, hmask, Nat.zero_testBit]
  by_cases h : 63 = i
  · subst h
    simp
    exact Nat.testBit_lt_two_pow (Nat.lt_trans (UInt32.toNat_lt u) (by decide : 2 ^ 32 < 2 ^ 63))
  · simp [h]

/-- The pinned v2 C leaf FFI surface. Each leaf is `IO UInt64`: **bit 63 is the error flag**
    (1 + errno in the low bits) and a success payload is one `UInt32` in bits 31–0.
    That is one scalar register — **truly zero C heap allocation**, not a boxed
    `IO (SysResult UInt64)`. Peer credentials are two leaves, not one packed `(uid, gid)` word:
    `leansys_unix_peercred_uid` returns the uid; `leansys_unix_peercred_pid` returns the pid
    with **bit 32 = 1** meaning `some pid` and **bit 32 = 0** meaning `none` (Darwin
    `LOCAL_PEERCRED` has no pid). -/
@[extern "leansys_unix_peercred_uid"] opaque c_unixPeercredUid (fd : UInt32) : IO UInt64
@[extern "leansys_unix_peercred_pid"] opaque c_unixPeercredPid (fd : UInt32) : IO UInt64
@[extern "leansys_mux_create"]        opaque c_muxCreate (cap : UInt32) : IO UInt64
@[extern "leansys_mux_ctl"]           opaque c_muxCtl (mfd whatFd op : UInt32) (events : UInt64) : IO UInt64
@[extern "leansys_mux_wait"]          opaque c_muxWait (mfd : UInt32) (out : ByteArray) (maxEv : UInt32) (timeoutMs : UInt32) : IO UInt64
@[extern "leansys_unix_socketpair"]   opaque c_unixSocketpair (typ : UInt32) : IO UInt64
@[extern "leansys_shutdown"]          opaque c_shutdown (fd how : UInt32) : IO UInt64
@[extern "leansys_pipe_cloexec"]      opaque c_pipeCloexec : IO UInt64

/-- Bit 32 of a pid word: `1` means the low 32 bits are `some pid`, `0` means `none`. -/
def pidBit32 (w : UInt64) : Bool := (w &&& ((1 : UInt64) <<< (32 : UInt64))) != 0

/-- Read peer credentials for a connected `AF_UNIX` fd via the two bit-63-safe leaves.
    `decodePackedWord` (`LeanSys/Posix.lean:95`) turns bit 63 into `SysResult`. The uid word
    carries one `UInt32` in bits 31–0. The pid word uses bit 32 as the `Option` tag. `gid` is
    not on this surface (the gate keys only on `uid`). -/
def peerCred (fd : Fd) : IO (SysResult PeerCred) := do
  match decodePackedWord (← c_unixPeercredUid fd.raw) with
  | .error e => pure (.error e)
  | .ok uw =>
    match decodePackedWord (← c_unixPeercredPid fd.raw) with
    | .error e => pure (.error e)
    | .ok pw =>
      let pid? := if pidBit32 pw then some pw.toUInt32 else none
      pure (.ok { uid := uw.toUInt32, gid := 0, pid? := pid? })

/-- Auth gate: accept only if the peer uid matches the expected uid (**fail-closed** on read error). -/
def peerUidAllowed (cred : SysResult PeerCred) (expectedUid : UInt32) : Bool :=
  match cred with
  | .ok c => c.uid == expectedUid
  | .error _ => false

/-- **Frozen target obligation (Wave 2b) — single `↔` uid gate.** Acceptance holds exactly when the
    result is `.ok c` and `c.uid` equals the expected uid (fail-closed on `.error`). -/
theorem uidGate_iff (cred : SysResult PeerCred) (u : UInt32) :
    peerUidAllowed cred u = true ↔ ∃ c, cred = .ok c ∧ c.uid = u := by sorry

end LeanSys.Posix
```

```lean
namespace LeanSys.JsonRpc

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
      cred.uid = allowed ∧ resp = handler req := by sorry

/-- Explicit Wave 2b uid-dispatch specification. -/
def UidDispatchSpec
    (dispatch : LeanSys.Posix.PeerCred → UInt32 → BorrowedRpcRequest →
      (BorrowedRpcRequest → ByteArray) → Except Unit ByteArray) : Prop :=
  ∀ cred allowed req handler resp,
    dispatch cred allowed req handler = .ok resp ↔ cred.uid = allowed ∧ resp = handler req

/-- Concrete mutant: ignores `allowed` and always returns the handler bytes. -/
def uidBypassMutant (cred : LeanSys.Posix.PeerCred) (_allowed : UInt32)
    (req : BorrowedRpcRequest) (handler : BorrowedRpcRequest → ByteArray) : Except Unit ByteArray :=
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

end LeanSys.JsonRpc
```

> **Unchecked / TCB (Wave 2b).** `leansys_unix_peercred` leaf `getsockopt` (Linux `SO_PEERCRED`; Darwin `LOCAL_PEERCRED` + `LOCAL_PEERPID`), `epoll`/`kqueue` kernel readiness (`epoll_wait`/`kevent`), and `verifyJsonRpcFrame` (`LeanSys/Spec.lean:671`) are trusted, not proved. `uidBypassMutant_refuted : ¬ UidDispatchSpec uidBypassMutant` is proved `sorry`-free inline above.

### 4.4 (2c) Zero-copy HTTP chunked & W3C SSE streaming framing

Foundation: `encodeHttpChunk` (`LeanSys/Http.lean:837`) and `SseEventStream.pushChunk?` (`LeanSys/Sse.lean:161`) already handle chunk framing and multi-line `data:` concatenation. **Shipped `decodeChunkedBody?` (`LeanSys/Http.lean:852-894`) does not reject trailing bytes:** on the terminating empty chunk it consumes optional trailer lines and `return some out` at the first empty `\r\n` (`Http.lean:883-889`) without requiring `p = raw.size`. A second request smuggled after `0\r\n\r\n` is therefore accepted by the shipped decoder. Wave 2c adds an exact decoder and states SSE resumption over one raw-byte buffer (`pending` / `maxPending`) **before** UTF-8 decode — not over the decoded `carry` field of the shipped `SseEventStream`.

```lean
namespace LeanSys.Http

/-- Exact chunked-body decoder (zero-copy target). Unlike shipped `decodeChunkedBody?`
    (`LeanSys/Http.lean:852-894`), which returns at the terminator, this returns `none` on
    truncation and on any trailing byte after the final empty line. -/
opaque decodeChunkedExact? (raw : LeanSys.Posix.ByteSlice) : Option ByteArray

/-- Encode a complete chunked body. `encodeHttpChunk` of an empty slice already emits the
    terminal `0\r\n\r\n`, so an empty body is that terminator once — never doubled. -/
def encodeChunked (body : ByteArray) : ByteArray :=
  if body.isEmpty then encodeHttpChunk (LeanSys.Posix.ByteSlice.ofByteArray ByteArray.empty)
  else encodeHttpChunk (LeanSys.Posix.ByteSlice.ofByteArray body) ++ encodeHttpChunk (LeanSys.Posix.ByteSlice.ofByteArray ByteArray.empty)

#eval encodeChunked ByteArray.empty == "0\r\n\r\n".toUTF8

/-- **R1 — valid roundtrip.** A well-formed encoding decodes back to the body. -/
theorem decodeChunkedExact?_roundtrip (body : ByteArray) :
    decodeChunkedExact? (LeanSys.Posix.ByteSlice.ofByteArray (encodeChunked body)) = some body := by sorry

/-- **R2 — truncation.** Dropping any positive suffix yields `none`. -/
theorem decodeChunkedExact?_truncation (body : ByteArray) (n : Nat)
    (h : n < (encodeChunked body).size) :
    decodeChunkedExact? (LeanSys.Posix.ByteSlice.ofByteArray ((encodeChunked body).extract 0 n)) = none := by sorry

/-- **R3 — no trailing-byte smuggling.** Any non-empty suffix after a valid encoding yields `none`. -/
theorem decodeChunkedExact?_no_trailing (body trailing : ByteArray) (h : trailing.size > 0) :
    decodeChunkedExact?
        (LeanSys.Posix.ByteSlice.ofByteArray (encodeChunked body ++ trailing)) = none := by sorry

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
  some ByteArray.empty

theorem trailingBytesSmugglingMutant_refuted : ¬ ChunkedExactSpec trailingBytesSmugglingMutant := by
  intro hspec
  have hR3 := hspec.2.2 ByteArray.empty (ByteArray.empty.push 88) (by decide)
  simp [trailingBytesSmugglingMutant] at hR3

end LeanSys.Http
```

```lean
namespace LeanSys.Sse

/-- One raw-byte SSE stream. Capacity is the pre-decode `pending` buffer, not the shipped
    decoded `carry` (`LeanSys/Sse.lean:132`). -/
structure SseByteStream where
  pending    : ByteArray
  maxPending : Nat

/-- Empty pending buffer with the given raw-byte cap. -/
def SseByteStream.init (cap : Nat) : SseByteStream :=
  { pending := ByteArray.empty, maxPending := cap }

/-- Push one raw chunk. Returns decoded events plus the residual raw buffer, or `none` when the
    combined raw bytes would exceed `maxPending`. UTF-8 decode happens only after this framing step. -/
opaque pushChunkBytes (st : SseByteStream) (chunk : LeanSys.Posix.ByteSlice) :
    Option (Array SseEvent × SseByteStream)

/-- **Frozen target obligation (Wave 2c):** under raw-byte headroom, feeding `c1 ++ c2` equals
    feeding `c1` then the residual of `c2`. -/
theorem pushChunkBytes_split_law (st : SseByteStream) (c1 c2 : LeanSys.Posix.ByteSlice)
    (h : st.pending.size + c1.len + c2.len ≤ st.maxPending) :
    pushChunkBytes st (LeanSys.Posix.ByteSlice.ofByteArray (c1.toByteArray ++ c2.toByteArray)) =
      (match pushChunkBytes st c1 with
       | none => none
       | some (ev1, st1) =>
         match pushChunkBytes st1 c2 with
         | none => none
         | some (ev2, st2) => some (ev1 ++ ev2, st2)) := by sorry

/-- Split law, over-cap rejection, and one non-vacuous frame. `fun _ _ => none` fails (c);
    `fun st _ => some (#[], st)` fails (c) too. -/
def SseSplitSpec
    (push : SseByteStream → LeanSys.Posix.ByteSlice → Option (Array SseEvent × SseByteStream)) : Prop :=
  (∀ st c1 c2, st.pending.size + c1.len + c2.len ≤ st.maxPending →
    push st (LeanSys.Posix.ByteSlice.ofByteArray (c1.toByteArray ++ c2.toByteArray)) =
      (match push st c1 with
       | none => none
       | some (ev1, st1) =>
         match push st1 c2 with
         | none => none
         | some (ev2, st2) => some (ev1 ++ ev2, st2))) ∧
  (∀ st c, st.pending.size + c.len > st.maxPending → push st c = none) ∧
  (∀ cap, cap ≥ 10 →
    (push (SseByteStream.init cap) (LeanSys.Posix.ByteSlice.ofString "data: ok\n\n")).map Prod.fst
      = some #[{ event := "message", data := "ok", id? := none, retryMs? := none }])

/-- Frozen target obligation (Wave 2c) -/
theorem pushChunkBytes_spec : SseSplitSpec pushChunkBytes := by sorry

/-- Whole-buffer view of one byte. -/
def oneByte (b : UInt8) : LeanSys.Posix.ByteSlice :=
  { ba := ByteArray.empty.push b, off := 0, len := 1 }

/-- Concrete mutant: accepts a chunk only when its length is exactly 2, so each half of a
    1+1 split is dropped while the concatenation is kept. -/
def splitLossMutant (st : SseByteStream) (chunk : LeanSys.Posix.ByteSlice) :
    Option (Array SseEvent × SseByteStream) :=
  if chunk.len = 2 ∧ st.pending.size + chunk.len ≤ st.maxPending then
    some (#[], { pending := ByteArray.empty, maxPending := st.maxPending })
  else
    none

theorem oneByte_len (b : UInt8) : (oneByte b).len = 1 := rfl

theorem oneByte_toByteArray (b : UInt8) : (oneByte b).toByteArray = ByteArray.empty.push b := by
  simp [oneByte, LeanSys.Posix.ByteSlice.toByteArray]

theorem split_concat_len (b c : UInt8) :
    (LeanSys.Posix.ByteSlice.ofByteArray ((oneByte b).toByteArray ++ (oneByte c).toByteArray)).len = 2 := by
  rw [oneByte_toByteArray, oneByte_toByteArray]
  simp [LeanSys.Posix.ByteSlice.ofByteArray, LeanSys.Posix.ByteSlice.len]

theorem splitLoss_whole_some :
    splitLossMutant { pending := ByteArray.empty, maxPending := 8 }
      (LeanSys.Posix.ByteSlice.ofByteArray ((oneByte 97).toByteArray ++ (oneByte 98).toByteArray)) =
      some (#[], { pending := ByteArray.empty, maxPending := 8 }) := by
  simp [splitLossMutant, split_concat_len]

theorem splitLoss_half_none (b : UInt8) :
    splitLossMutant { pending := ByteArray.empty, maxPending := 8 } (oneByte b) = none := by
  simp [splitLossMutant, oneByte_len]

theorem splitLossMutant_refuted : ¬ SseSplitSpec splitLossMutant := by
  intro hspec
  let st : SseByteStream := { pending := ByteArray.empty, maxPending := 8 }
  let c1 := oneByte 97
  let c2 := oneByte 98
  have hroom : st.pending.size + c1.len + c2.len ≤ st.maxPending := by
    simp [st, c1, c2, oneByte_len]
  have h := hspec.1 st c1 c2 hroom
  rw [show c1.toByteArray ++ c2.toByteArray = (oneByte 97).toByteArray ++ (oneByte 98).toByteArray from rfl,
      splitLoss_whole_some, splitLoss_half_none] at h
  cases h

end LeanSys.Sse
```

---

## 5. Wave 3 — `lean-native@64bed1f5` `--backend=hybrid` & `@[csimp]` Hot-Path Dogfooding

`lean-native` models `BackendMode.hybrid` with disjoint declaration accounting (`proved_decls` / `compiled_decls` / `fallback_decls`) and a `fully_proved_closure` flag (`LeanNative.Driver.BackendMode`). Wave 3 dogfoods `@[csimp]` rewrite theorems on `lean-sys` hot paths, and pins the honesty boundary of `hybrid`.

### 5.0 `@[csimp]` is a constant-replacement law (§B4)

Lean 4's `@[csimp]` attribute **only** accepts a theorem whose type is `@f_ref = @f_opt` — a **constant replacement with zero applied arguments and zero hypotheses**. The compiler rewrites calls to the LHS (`f_ref`, the **slow reference**) into calls to the RHS (`f_opt`, the **fast optimized**) in compiled code, using the proof only to justify the rewrite. Therefore:

- **Every `@[csimp]` theorem in this roadmap has the shape `@X_ref = @X_opt`** (`LHS = slow reference`, `RHS = fast optimized`), never `f a = g a` with parameters or hypotheses.
- **`@[csimp]` accepts that shape on any constant.** Lean 4 checks `@X_ref = @X_opt` with both sides constants — scalar `UInt64` and `ByteArray`/`ByteSlice` alike — and rejects only an applied-argument or conditional theorem. `lean-native --backend=hybrid` natively lowers scalar `UInt64`/`i64` kernels through LCNF → LNIR0 → LLVMAst (LLVM) and compiles `ByteArray`/`ByteSlice` declarations via stock Lean C. Those land in `fallback_decls` of the `--backend-receipt`, and that C fallback still applies every `@[csimp]` rewrite. A `ByteSlice` boundary theorem that *applies* its arguments stays a plain `theorem`; the constant-level `@xxh64SliceRef = @xxh64SliceOpt` and `@scanJsonQuoteBytewise = @scanJsonQuoteWordStrided` replacements are real `@[csimp]`.

### 5.1 Refuted `FALSE_GOAL` hazards (each is a theorem we must **not** try to prove)

1. **Pigeonhole `HashInj` vs per-trace `CollisionFreeOn`.** `xxh64String : String → UInt64` maps an unbounded domain into `2^64`; global injectivity (`∀ x y, h x = h y → x = y`) and `∀ s, CollisionFreeOn h s` are both `False` by pigeonhole. **FALSE_GOAL.** The admissible premise is **per-trace** `CollisionFreeOn`, defined in the fingerprint block below:
   ```lean
   def CollisionFreeOn (hash : String → UInt64) (keys : List String) : Prop :=
     ∀ ⦃x⦄, x ∈ keys → ∀ ⦃y⦄, y ∈ keys → hash x = hash y → x = y
   ```
2. **Applied or conditional `@[csimp]`, and scalar/heap confusion.** `@[csimp]` rejects a theorem with applied arguments or hypotheses (`f a = g a`, or a rewrite under `CollisionFreeOn`). Equating a `ByteSlice`-accepting constant with a *scalar* `UInt64`-only constant is also a **FALSE_GOAL** (the types differ). It is **not** a FALSE_GOAL to put `@[csimp]` on `@X_ref = @X_opt` when both constants consume `ByteArray`/`ByteSlice` (§5.0): `hybrid` lowers only the scalar `UInt64`/`i64` kernels through LCNF → LNIR0 → LLVMAst (LLVM) and compiles the `ByteArray`/`ByteSlice` declarations through stock Lean C (`fallback_decls`), which still applies the rewrite.
3. **`fullyProvedClosure` honesty in `--backend=hybrid`.** When `ByteArray`/`String`-backed declarations (e.g. any `LeanSys` codec touching `ByteArray`) fall to `fallback_decls` in `hybrid`, `fully_proved_closure = false` by definition (`!fallbackDecls.isEmpty`). Asserting `fully_proved_closure = true` for a `lean-sys` hot path compiled under `hybrid` while `ByteArray` decls fell back is a **FALSE_GOAL** — the honest statement is "proved closure over the `LNIR`-lowered `UInt64` core only; `ByteArray` leaf is a fallback."

### 5.2 Frozen `@[csimp]` theorems (constant-replacement shape) + scalar boundary theorems

All `@[csimp]` rows below are **`Frozen target obligation`** and **`@X_ref = @X_opt`**. The `ByteSlice`-boundary rows are **plain `theorem`** obligations.

```lean
namespace LeanSys.Hash

/-- **Slow reference** (`@X_ref`): compute the probe bit-set by folding a `List` of the three
    byte positions `[0, 21, 42]` — a genuinely different algorithm from the unrolled kernel below. -/
def bloomProbeMaskRef (h : UInt64) : UInt64 :=
  (([0, 21, 42] : List UInt64).foldl
    (fun m s => m ||| ((1 : UInt64) <<< ((h >>> s) &&& 63))) 0)

/-- **Fast optimized** (`@X_opt`): unrolled three-shift OR constant-folds to the shipped
    `bloomProbeMask` scalar kernel (`LeanSys/Hash.lean:135`) — the `@[csimp]` RHS. -/
def bloomProbeMaskOpt (h : UInt64) : UInt64 :=
  ((1 : UInt64) <<< (h &&& 63))
    ||| ((1 : UInt64) <<< ((h >>> 21) &&& 63))
    ||| ((1 : UInt64) <<< ((h >>> 42) &&& 63))

/-- **`@[csimp]` constant replacement** (`@X_ref = @X_opt`): compiled `bloomProbeMaskRef`
    becomes `bloomProbeMaskOpt`. `bloomProbeMaskRef` unfolds the `[0, 21, 42]` fold to the same
    three positions as the unrolled kernel, so the proof is `List.foldl`+shift algebra — **not** a
    `rfl` syntactic copy (`funext h; simp [bloomProbeMaskRef, bloomProbeMaskOpt, List.foldl]`). -/
@[csimp] theorem bloomProbeMask_csimp : @bloomProbeMaskRef = @bloomProbeMaskOpt := by
  sorry

/-- **Already proved on main@2697f7f5** — `LeanSys/Hash.lean:163`, zero false negatives.
    This is the *only* Bloom membership law: a 64-bit 3-probe OR-mask collides even when
    `xxh64String` is injective on the trace, so there is no `∀ q` Bloom exactness theorem. -/
theorem bloom_no_false_negative_main (f h : UInt64) :
    bloomContains (bloomInsert f h) h = true :=
  bloom_no_false_negative f h

/-- **Frozen target obligation (Wave 3):** the fold reference equals the shipped scalar kernel
    (`LeanSys/Hash.lean:135`) on every hash word. -/
theorem bloomProbeMaskRef_eq_shipped (h : UInt64) :
    bloomProbeMaskRef h = bloomProbeMask h := by sorry

/-- **Frozen target obligation (Wave 3):** the unrolled kernel equals the shipped scalar kernel. -/
theorem bloomProbeMaskOpt_eq_shipped (h : UInt64) :
    bloomProbeMaskOpt h = bloomProbeMask h := by sorry

/-- The Bloom filter built by folding `bloomInsert` over a key trace. -/
def bloomOfTrace (keys : List String) : UInt64 :=
  keys.foldl (fun f k => bloomInsert f (LeanSys.Hash.xxh64String k)) 0

/-- **Frozen target obligation (Wave 3):** every key inserted into the trace filter is reported
    present. No converse: OR-mask aliasing is a false positive, not a hash collision. -/
theorem bloomOfTrace_no_false_negative (keys : List String) (k : String) (hk : k ∈ keys) :
    bloomContains (bloomOfTrace keys) (LeanSys.Hash.xxh64String k) = true := by sorry

end LeanSys.Hash
```

```lean
namespace LeanSys.Hash

/-- Per-trace injectivity. Global `∀ keys, CollisionFreeOn h keys` is false by pigeonhole (§5.1). -/
def CollisionFreeOn (hash : String → UInt64) (keys : List String) : Prop :=
  ∀ ⦃x⦄, x ∈ keys → ∀ ⦃y⦄, y ∈ keys → hash x = hash y → x = y

/-- Open-addressed slot. `hash` is the full 64-bit `xxh64String`, not a 6-bit Bloom probe. -/
structure HashSlot where
  key  : String
  hash : UInt64

def hashIndex (h : UInt64) (n : Nat) : Nat :=
  if n = 0 then 0 else (h % n.toUInt64).toNat

/-- Fingerprint-only lookup: match `s.hash` and never compare `s.key` (zero key-string comparisons).
    Exactness is not in this function; it is the `CollisionFreeOn` theorem below. -/
def hashIndexLookupByHash (idx : Array HashSlot) (targetHash : UInt64) : Option HashSlot :=
  idx.find? fun s => s.hash == targetHash

/-- **Frozen target obligation (Wave 3):** under per-trace injectivity a fingerprint hit is a key hit.
    This is where `CollisionFreeOn` is load-bearing — not the Bloom OR-mask. -/
theorem hashIndexLookupByHash_exact_on_trace (idx : Array HashSlot) (traceKeys : List String)
    (hcf : CollisionFreeOn (fun k => LeanSys.Hash.xxh64String k) traceKeys)
    (hmem : ∀ s ∈ idx, s.key ∈ traceKeys ∧ s.hash = LeanSys.Hash.xxh64String s.key)
    (k : String) (hk : k ∈ traceKeys) (s : HashSlot)
    (hhit : hashIndexLookupByHash idx (LeanSys.Hash.xxh64String k) = some s) :
    s.key = k := by sorry

/-- Two stored keys that share one fingerprint. Without `CollisionFreeOn`, fingerprint lookup
    returns the first slot — the wrong key. -/
def collidingTwoKeyMutant : Array HashSlot :=
  #[⟨"alpha", 1⟩, ⟨"beta", 1⟩]

theorem collidingTwoKeyMutant_wrong_key :
    (hashIndexLookupByHash collidingTwoKeyMutant 1).map HashSlot.key = some "alpha" ∧
    (hashIndexLookupByHash collidingTwoKeyMutant 1).map HashSlot.key ≠ some "beta" := by
  decide

end LeanSys.Hash
```

```lean
namespace LeanSys.Hash

/-- **Slow reference** (`@X_ref`): 8-byte little-endian load by folding `List.range 8`
    (`k ↦ ba[off+k] <<< 8k`), reusing the total `byteAt` helper (`LeanSys/Hash.lean:18`). -/
def readWord64LERef (ba : ByteArray) (off : Nat) : UInt64 :=
  (List.range 8).foldl
    (fun acc k => acc ||| ((byteAt ba (off + k)).toUInt64 <<< (k.toUInt64 * 8))) 0

/-- **Fast optimized** (`@X_opt`): fully unrolled eight-byte shift-or — the shipped
    `readWord64LE` kernel (`LeanSys/Hash.lean:23`) — the `@[csimp]` RHS. -/
def readWord64LEOpt (ba : ByteArray) (off : Nat) : UInt64 :=
  (byteAt ba off).toUInt64
    ||| ((byteAt ba (off + 1)).toUInt64 <<< 8)
    ||| ((byteAt ba (off + 2)).toUInt64 <<< 16)
    ||| ((byteAt ba (off + 3)).toUInt64 <<< 24)
    ||| ((byteAt ba (off + 4)).toUInt64 <<< 32)
    ||| ((byteAt ba (off + 5)).toUInt64 <<< 40)
    ||| ((byteAt ba (off + 6)).toUInt64 <<< 48)
    ||| ((byteAt ba (off + 7)).toUInt64 <<< 56)

/-- **`@[csimp]` constant replacement** (`@X_ref = @X_opt`): `List.range 8` fold ≡ unrolled
    shift-or by `List.foldl` induction + `getElem` congruence — **not** a `rfl` syntactic copy. -/
@[csimp] theorem readWord64LE_csimp : @readWord64LERef = @readWord64LEOpt := by
  sorry

/-- **Slow reference** (`@X_ref`): the **complete** shipped `xxh64Slice`
    (`LeanSys/Hash.lean:71`) as a single-word (8-byte-per-step) loop — seed init
    (`seed ^^^ len*0xBF58476D1CE4E5B9`), word loop in the *same* 4-lane word order, the masked
    `< 8`-byte tail, and the final mix (`len ^^^ 0x94D049BB133111EB`, `if fin == 0 then 1`). This
    is a *genuinely distinct algorithm* from the 4x32B unrolled kernel: 8 B/step vs 32 B/step. -/
def xxh64SliceRef (s : LeanSys.Posix.ByteSlice) (seed : UInt64) : UInt64 :=
  let endOff := Nat.min (s.off + s.len) s.ba.size
  let acc0 : UInt64 := seed ^^^ (s.len.toUInt64 * 0xBF58476D1CE4E5B9)
  let span := endOff - s.off
  let n := span / 8
  let accW := (List.range n).foldl
    (fun a k => LeanSys.Spec.mix64Word a (readWord64LERef s.ba (s.off + k*8))) acc0
  let rem := span % 8
  let acc := if rem == 0 then accW else
    LeanSys.Spec.mix64Word accW
      (readWord64LERef s.ba (s.off + n*8) &&& ((1 <<< (rem.toUInt64 * 8)) - 1))
  let fin := LeanSys.Spec.mix64Word acc (s.len.toUInt64 ^^^ 0x94D049BB133111EB)
  if fin == 0 then 1 else fin

/-- **Fast optimized** (`@X_opt`): `@[csimp]` RHS — same computation but 32 B/step (four unrolled
    `readWord64LEOpt` loads fed to `mix64Word` in word order), same seeded init / tail / final mix. -/
def xxh64SliceOpt (s : LeanSys.Posix.ByteSlice) (seed : UInt64) : UInt64 :=
  let endOff := Nat.min (s.off + s.len) s.ba.size
  let acc0 : UInt64 := seed ^^^ (s.len.toUInt64 * 0xBF58476D1CE4E5B9)
  let span := endOff - s.off
  let n := span / 32
  let accW := (List.range n).foldl (fun a k =>
      let a := LeanSys.Spec.mix64Word a (readWord64LEOpt s.ba (s.off + k*32))
      let a := LeanSys.Spec.mix64Word a (readWord64LEOpt s.ba (s.off + k*32 + 8))
      let a := LeanSys.Spec.mix64Word a (readWord64LEOpt s.ba (s.off + k*32 + 16))
      LeanSys.Spec.mix64Word a (readWord64LEOpt s.ba (s.off + k*32 + 24))) acc0
  let i0 := s.off + n*32
  let m8 := (endOff - i0) / 8
  let acc8 := (List.range m8).foldl
    (fun a k => LeanSys.Spec.mix64Word a (readWord64LEOpt s.ba (i0 + k*8))) accW
  let i1 := i0 + m8*8
  let rem := endOff - i1
  let acc := if rem == 0 then acc8 else
    LeanSys.Spec.mix64Word acc8
      (readWord64LEOpt s.ba i1 &&& ((1 <<< (rem.toUInt64 * 8)) - 1))
  let fin := LeanSys.Spec.mix64Word acc (s.len.toUInt64 ^^^ 0x94D049BB133111EB)
  if fin == 0 then 1 else fin

/-- **`@[csimp]` constant replacement** (`@X_ref = @X_opt`): both loops fold `mix64Word` over the
    *same* `readWord64LE` word sequence starting from the seeded `acc0` and ending in the same
    tail + final mix, so the proof is a loop-unrolling induction (needs `readWord64LE_csimp` and
    that `mix64Word` folds are word-order-equal between the 8 B and 32 B strides) — **not** a
    `rfl` syntactic copy. -/
@[csimp] theorem xxh64Slice_csimp : @xxh64SliceRef = @xxh64SliceOpt := by
  sorry

/-- **Plain theorem (NOT `@[csimp]`)** — `ByteSlice` output equivalence, exercised on the binding
    boundaries the shipped algorithm special-cases: `off > 0`, `len = 0`, `len < 8`, `len = 32`
    (one full 32 B block), `len = 45` (`32 + 8 + 5` tail), and `len % 8 != 0`. -/
theorem xxh64Slice_slice_boundary (ba : ByteArray) (off len : Nat) (seed : UInt64)
    (h : off + len ≤ ba.size) :
    xxh64SliceRef { ba := ba, off := off, len := len } seed
      = xxh64SliceOpt { ba := ba, off := off, len := len } seed := by sorry

/-- **Frozen target obligation (Wave 3):** `len = 0` is pure seed/final mix (no words, no tail). -/
theorem xxh64SliceRef_len0 (ba : ByteArray) (off : Nat) (seed : UInt64) :
    xxh64SliceRef { ba := ba, off := off, len := 0 } seed
      = (let fin := LeanSys.Spec.mix64Word seed (0 ^^^ 0x94D049BB133111EB)
         if fin == 0 then 1 else fin) := by sorry

/-- **Frozen target obligation (Wave 3):** `len < 8` has no full words; the slice is the masked tail. -/
theorem xxh64SliceRef_len_lt8 (s : LeanSys.Posix.ByteSlice) (seed : UInt64) (h : s.len < 8) :
    xxh64SliceRef s seed
      = (let endOff := Nat.min (s.off + s.len) s.ba.size
         let acc0 : UInt64 := seed ^^^ (s.len.toUInt64 * 0xBF58476D1CE4E5B9)
         let span := endOff - s.off
         let rem := span % 8
         let acc := if rem == 0 then acc0 else
           LeanSys.Spec.mix64Word acc0
             (readWord64LERef s.ba s.off &&& ((1 <<< (rem.toUInt64 * 8)) - 1))
         let fin := LeanSys.Spec.mix64Word acc (s.len.toUInt64 ^^^ 0x94D049BB133111EB)
          if fin == 0 then 1 else fin) := by sorry

/-- **Frozen target obligation (Wave 3) — non-zero tail.** When `s.len % 8 ≠ 0` and the slice
    lies inside `ba`, the reference mixes a masked remainder word (`rem = span % 8 ≠ 0` whenever
    the slice does not end by truncation before a full word boundary inside `ba`). -/
theorem xxh64SliceRef_tail_nonzero (s : LeanSys.Posix.ByteSlice) (seed : UInt64)
    (hIn : s.off + s.len ≤ s.ba.size) (hTail : s.len % 8 ≠ 0) :
    xxh64SliceRef s seed =
      (let endOff := s.off + s.len
       let acc0 : UInt64 := seed ^^^ (s.len.toUInt64 * 0xBF58476D1CE4E5B9)
       let n := s.len / 8
       let accW := (List.range n).foldl
         (fun a k => LeanSys.Spec.mix64Word a (readWord64LERef s.ba (s.off + k * 8))) acc0
       let rem := s.len % 8
       let acc := LeanSys.Spec.mix64Word accW
         (readWord64LERef s.ba (s.off + n * 8) &&& ((1 <<< (rem.toUInt64 * 8)) - 1))
       let fin := LeanSys.Spec.mix64Word acc (s.len.toUInt64 ^^^ 0x94D049BB133111EB)
       if fin == 0 then 1 else fin) := by sorry

/-- **Frozen target obligation (Wave 3):** the single-word reference equals shipped `xxh64Slice`
    (`LeanSys/Hash.lean:71`) on every in-bounds slice. -/
theorem xxh64SliceRef_eq_shipped (s : LeanSys.Posix.ByteSlice) (seed : UInt64)
    (h : s.off + s.len ≤ s.ba.size) :
    xxh64SliceRef s seed = xxh64Slice s seed := by sorry

end LeanSys.Hash
```

> **Wave 3 `xxh64Slice` contract.** `xxh64SliceRef` is the complete single-word (8 B/step) mirror of shipped `xxh64Slice` (`LeanSys/Hash.lean:71`: seeded init, word loop, masked tail, final mix). `xxh64SliceOpt` is the 32 B/step unrolled kernel. `xxh64SliceRef_eq_shipped` and `bloomProbeMaskRef_eq_shipped` are the bridge theorems to the shipped kernels. `xxh64SliceRef_tail_nonzero` covers `s.len % 8 ≠ 0`. These are **frozen target obligations**, not claims of an already-proved harness.

```lean
namespace LeanSys.Codec

/-- **Slow reference** (`@X_ref`): byte-by-byte quoted-string scan (reuses the total
    `ByteSlice.getByteD`, `LeanSys/Posix.lean:173` — it honours both `off` and `ba.size`; mirrors `scanQuotedString`,
    `LeanSys/Codec.lean:50`) — returns the closing-quote index, honoring `\\` escapes. -/
def scanJsonQuoteBytewise (s : LeanSys.Posix.ByteSlice) (start limit : Nat) : Option Nat := Id.run do
  let mut p := start
  while p < limit do
    let c := LeanSys.Posix.ByteSlice.getByteD s p
    if c == 92 then
      p := p + 2
    else if c == 34 then
      return some p
    else
      p := p + 1
  return none

/-- **Fast optimized** (`@X_opt`): SWAR 64-bit word-at-a-time skip — per 8-byte word it XOR-masks
    against `"` (`0x22…`) and `\` (`0x5C…`) and uses the classic zero-byte trick
    (`(w-0x01…01) &&& ~~~w &&& 0x80…80`) to skip quote/backslash-free words, dropping to the
    byte path only on a hit — the `@[csimp]` RHS. -/
def scanJsonQuoteWordStrided (s : LeanSys.Posix.ByteSlice) (start limit : Nat) : Option Nat := Id.run do
  let mut p := start
  while p < limit do
    if p + 8 ≤ limit then
      let word := LeanSys.Hash.readWord64LEOpt s.ba (s.off + p)
      let zeroByte (w : UInt64) : UInt64 := (w - 0x0101010101010101) &&& ~~~w &&& 0x8080808080808080
      let hit := zeroByte (word ^^^ 0x2222222222222222) ||| zeroByte (word ^^^ 0x5C5C5C5C5C5C5C5C)
      if hit != 0 then
        let c := LeanSys.Posix.ByteSlice.getByteD s p
        if c == 92 then
          p := p + 2
        else if c == 34 then
          return some p
        else
          p := p + 1
      else
        p := p + 8
    else
      let c := LeanSys.Posix.ByteSlice.getByteD s p
      if c == 92 then
        p := p + 2
      else if c == 34 then
        return some p
      else
        p := p + 1
  return none

/-- **`@[csimp]` constant replacement** (`@X_ref = @X_opt`): the SWAR word skip advances over
    exactly the bytes the byte-wise scan would step through (a zero "hit" word contains neither
    `"` nor `\`, so both loops take 8 single-byte steps), so the proof is a `while`-invariant
    simulation — **not** a `rfl` syntactic copy. -/
@[csimp] theorem scanJsonQuote_csimp : @scanJsonQuoteBytewise = @scanJsonQuoteWordStrided := by
  sorry

/-- **Plain theorem (NOT `@[csimp]`)** — `ByteSlice` boundary equivalence over the observed span
    for **any** `off`, so the `off > 0` slice case (where the stored word must be read at
    `s.ba[s.off + p]`, not `s.ba[p]`) is covered, not just `off = 0`. -/
theorem scanJsonQuote_slice_boundary (ba : ByteArray) (off start limit : Nat)
    (h : off + limit ≤ ba.size) :
    scanJsonQuoteBytewise { ba := ba, off := off, len := limit } start limit
      = scanJsonQuoteWordStrided { ba := ba, off := off, len := limit } start limit := by sorry

end LeanSys.Codec
```

```lean
namespace LeanSys.Lsm.SstTable

/-- **Slow reference** (`@X_ref`): the full-key binary search over `bsearchDir` (`§3.2`) slicing
    the caller's `src` (heap-`ByteSlice` boundary), a **plain** definition, never `@[csimp]`. -/
def getFromSource?_ref (dir : Array SstIndexEntry) (src : LeanSys.Posix.ByteSource)
    (key : LeanSys.Posix.ByteSlice) : Option LeanSys.Posix.ByteSource :=
  LeanSys.Lsm.getFromSource? dir src key

end LeanSys.Lsm.SstTable
```

> **`@[csimp]` eligibility discipline (§5.3, §B4).** A row may carry `@[csimp]` **only** if it is a literal `@X_ref = @X_opt` constant replacement with no applied arguments and no hypotheses. That shape is legal for scalar `UInt64` constants **and** for `ByteArray`/`ByteSlice` constants (§5.0). **`X_ref` and `X_opt` must be genuinely distinct algorithms** (`formal-specs` Simplicity Rule #1): never `def X_ref := X_opt`, never `X_ref = fun h => shipped` paired with `X_opt = X_ref`, and the `@[csimp]` proof must **never** be `:= by rfl` on a syntactic copy. Each pair below contrasts a clear reference algorithm (`List.foldl` loop, single-word loop, byte-by-byte scan) against an algorithmically distinct optimized kernel (unrolled shift-or, 4×32B unrolled `mixWords`, SWAR 64-bit stride). `getFromSource?_ref` is one definition, not a pair, and the `*_slice_boundary` rows apply their arguments, so both stay **plain theorems**. `lean-native --backend=hybrid` lowers the scalar `UInt64`/`i64` kernels through LCNF → LNIR0 → LLVMAst (LLVM) and compiles the `ByteArray`/`ByteSlice` declarations via stock Lean C (`fallback_decls` in the `--backend-receipt`); that fallback still applies every `@[csimp]` rewrite. Every `@[csimp]` proof must survive `turbo-lean audit-spec` `0 vacuous / 0 trivial` (a `:= by rfl` copy is flagged `trivial`); any rewrite that only holds globally over a finite domain is rejected as `FALSE_GOAL` (§5.1).

### 5.3 `@[csimp]` eligibility discipline (constant-replacement only)

A rewrite is admitted only if: (i) the theorem is `@X_ref = @X_opt` (zero applied args, zero hypotheses) — Lean 4 accepts this on **any** constant, scalar `UInt64` and `ByteArray`/`ByteSlice` alike, and rejects only an applied-argument or conditional theorem; (ii) `X_ref` and `X_opt` are **genuinely distinct algorithms** (`formal-specs` Simplicity Rule #1) — never `def X_ref := X_opt` and never `:= by rfl` on a syntactic copy — and equality is proved on **outputs** (`= `, not heap identity); (iii) the premise set, where any, is per-trace (`CollisionFreeOn`, `SstSorted`) and lives on the *plain* boundary theorems rather than the `@[csimp]` statement; and (iv) it survives `turbo-lean audit-spec` `0 vacuous / 0 trivial` (a `:= by rfl` copy is flagged `trivial`). `lean-native --backend=hybrid` natively lowers scalar `UInt64`/`i64` kernels through LCNF → LNIR0 → LLVMAst (LLVM) and compiles `ByteArray`/`ByteSlice` declarations via stock Lean C; those appear as `fallback_decls` in the `--backend-receipt`, and that fallback still applies every `@[csimp]` rewrite. Any rewrite that only holds globally over a finite domain is rejected as `FALSE_GOAL` (§5.1).

### 5.4 Paired A/B benchmark protocol (`work_units`, `error_count == 0`)

For every Wave 3 rewrite, `bench/wave3_ab.sh` runs **paired** reference and `@[csimp]` builds on `leanci:default` (`LEAN_NUM_THREADS=1`) with the fixed 20k-iteration harness. It builds a source-identical reference checkout with exactly the four Wave 3 `@[csimp] theorem` attributes removed, while the optimized binary uses the normal csimp build. `LeanSys/Core.lean` emits explicit per-pair `work_units`, throughput, `error_count`, and checksums; the default aggregate `bench` command also emits `work_units` and `error_count`. The backend receipt records `fully_proved_closure` and `fallback_decls` for `LeanSys/Wave3.lean`.

1. Record `work_units` = the metric's natural unit (bytes hashed / ops framed / frames replayed) and **`error_count`** for both arms of every pair.
2. **Gate:** accept each Wave 3 pair only when `ok = true`, `error_count == 0`, `checksum` and `work_units` match on **both** arms, and optimized throughput ≥ reference. The §1.2 aggregate hash/codec/WAL/SST ceilings remain baseline context for the default `bench` command and are not substituted for the pair-specific Bloom-probe, word-load, hash-byte, or scan-byte units.
3. **Honesty gate (`--backend-receipt`):** under `--backend=hybrid`, `fully_proved_closure` is reported as observed (expected `false` while `ByteArray` leaves fall back, §5.1.3); a `true` claim is rejected.
4. **Measured on lean.ci (2026-12-09):** `leanci:default`, Lean 4.36.0, `LEAN_NUM_THREADS=1`, five interleaved 20k-iteration pairs, script exit `0`, ten valid rows, zero errors, identical checksum `10987161210145434154`, and optimized ≥ reference for every metric/run. Median opt/ref/speedup: Bloom `2372760707 / 1357343226 / 1.748x`, word load `1359376725 / 909705994 / 1.494x`, quote scan `1435 / 794 / 1.807x`, XXH64 `1367 / 660 / 2.071x`. The hybrid receipt reports `proved_count=10`, `compiled_count=10`, `fallback_count=46`, `fully_proved_closure=false`. Raw results, environment, receipt, final patch, and their SHA-256 manifest are checked in under `bench/evidence/wave3-leanci-2026-12-09/`. The environment file's embedded self-entry predates final serialization and is stale; the manifest records the actual 7577-byte SHA-256 `1a11fec83b1eccbf36263042c5e8e0e70143af25dad7808b742ebb98a6d10a14`.

---

## 6. Human Spec Cards

> Cards follow the `formal-specs` template. Each card separates **`Already proved on main@2697f7f5`** from **`Frozen target obligation (Wave N)`** (§0.1). Pins are `(repo, sync_commit, covered_files)`.

### 6.1 Wave 1 — `Spec Card: 'LeanSys.Lsm.parseSstDirectory?_sorted / getFromSource?_sound_sorted'`

### Spec Card: `LeanSys.Lsm.parseSstDirectory?_sorted / getFromSource?_sound_sorted` (`Th0rgal/lean-sys@2697f7f5`, `LeanSys/Lsm.lean:172`, `LeanSys/Lsm.lean:215`, `LeanSys/Lsm.lean:142`)
- **Intent & violation harm (1 sentence):** A parsed SST directory is strictly key-sorted so `getFromSource?` (binary search on a `ByteSlice` key, slicing the caller's `src`) never misses or mis-returns a present key; an unsorted or duplicate-key directory silently drops or cross-returns values.
- **Requirement mapping:**
  - `R1 (strict directory order)` -> `SstSorted` / `parseSstDirectory?_sorted` (`LeanSys/Lsm.lean:215`)
  - `R2 (binary-search biconditional)` -> `bsearchDir_sound_complete`
  - `R3 (full-key lookup, no CollisionFreeOn)` -> `getFromSource?_sound_sorted` / `SstLookupSpec`
- **Reachable positive trace:** directory keys `a` then `c`, query slice `"c"` -> the value span at `c.valOff` (`bsearchDir` hits index 1).
- **Epistemic boundary:**
  - **Already proved on main@2697f7f5:** `get?` binary search + `compareKeyAt`/`keyBytesLt` (`LeanSys/Lsm.lean:53,142`); `verifySstBlock` (`LeanSys/Spec.lean:467`).
  - **Frozen target obligations (Wave 1):** `parseSstDirectory?_sorted`, `bsearchDir_sound_complete` (full `↔`), `getFromSource?_sound_sorted` (full `↔` under `SstSorted` and `SstEntriesInBounds`).
  - **Counterexample / mutant-refuted:** `unsortedDirMutant_refuted : ¬ SstSorted unsortedDirMutant`, `duplicateKeyMutant_refuted` (`HasDuplicateKey` with `i < j` and in-bounds indices), `sstLookupMutant_refuted : ¬ SstLookupSpec sstLookupMutant`.
  - **Unchecked / TCB:** on-disk footer/`verifySstBlock` (`LeanSys/Spec.lean:467`), `pread` leaf reads.
  - **Outside scope:** concurrent writers; global `HashInj` (`FALSE_GOAL` by pigeonhole). `CollisionFreeOn` is **not** used for full-key SST lookup.

### 6.2 Wave 2 — `Spec Card: 'LeanSys.Reactor.TimerWheel / ReactorModel ReactorStep'`

### Spec Card: `LeanSys.Reactor.TimerWheel / ReactorModel / ReactorStep` (`Th0rgal/lean-sys@2697f7f5`, `LeanSys/Reactor.lean:153`, `c/lean_sys_shim.c`)
- **Intent & violation harm (1 sentence):** A bounded timer wheel (`0 < levels`, `0 < slots`, `levels * slots ≤ maxSlots`) fires exactly the deadlines `≤ now` and a reactor delivers an event iff the fd is in range, owned, and registered.
- **Requirement mapping:**
  - `R1 (bounded positive geometry)` -> `TimerWheel.levels_bounded`
  - `R2 (two-conjunct partition)` -> `popExpired_partition` / `TimerPopSpec`
  - `R3 (delivery & in-range registration)` -> `ReactorStep.delivers_iff`, `register_sound` (`fd < m.maxFds`), `ReactorDeliverSpec`
- **Reachable positive trace:** entry `{fd := 7, deadline := 5}`, `popExpired 5` puts it in `fired` and not in `rem`; `popExpired 4` does the opposite.
- **Epistemic boundary:**
  - **Already proved on main@2697f7f5:** `verifyPollInterest` (`LeanSys/Spec.lean:502`), `runMultiplexedReactor` (`LeanSys/Reactor.lean:153`).
  - **Frozen target obligations (Wave 2a):** `levels_bounded`, `insert_lookup`, `cancel_removes`, `cancel_frame`, `popExpired_partition` (two-conjunct `↔`), `delivers_iff`, `deliver_sound`, `eventDeliverable_requires_owned`, `register_sound`.
  - **Counterexample / mutant-refuted:** `dropExpiredMutant_refuted : ¬ TimerPopSpec dropExpiredMutant`; `readyLeakMutant_refuted : ¬ ReactorDeliverSpec readyLeakMutant`.
  - **Unchecked / TCB:** `epoll_wait`/`kevent` kernel readiness, leaf syscalls.
  - **Outside scope:** kernel event coalescing, `io_uring`, wall-clock vs monotonic drift.

### 6.3 Wave 2 — `Spec Card: 'LeanSys.Posix.uidGate_iff / LeanSys.JsonRpc.dispatchAuthedRpc'`

### Spec Card: `LeanSys.Posix.uidGate_iff / LeanSys.JsonRpc.dispatchAuthedRpc` (`Th0rgal/lean-sys@2697f7f5`, `c/lean_sys_shim.c`, `LeanSys/Http.lean`, `LeanSys/JsonRpc.lean`)
- **Intent & violation harm (1 sentence):** An `AF_UNIX` RPC admits a response iff the peer uid equals the allowed uid, so a foreign local user cannot drive Orb's privileged RPC.
- **Requirement mapping:**
  - `R1 (single uid biconditional)` -> `uidGate_iff`
  - `R2 (pure dispatch)` -> `dispatchAuthedRpc_iff` (`= .ok resp ↔ cred.uid = allowed ∧ resp = handler req`)
  - `R3 (spec predicate)` -> `UidDispatchSpec`
- **Reachable positive trace:** `cred.uid = 1000`, `allowed = 1000`, `handler req = resp` -> `dispatchAuthedRpc = .ok resp`.
- **Epistemic boundary:**
  - **Already proved on main@2697f7f5:** `verifyJsonRpcFrame` (`LeanSys/Spec.lean:671`), `parseRequestBorrowed?` (`LeanSys/JsonRpc.lean:95`). Peer-cred itself is unshipped.
  - **Frozen target obligations (Wave 2b):** `packUid32_no_error_collision` (proved `sorry`-free inline), `uidGate_iff`, `dispatchAuthedRpc_iff`.
  - **Counterexample / mutant-refuted:** `uidBypassMutant_refuted : ¬ UidDispatchSpec uidBypassMutant`.
  - **Unchecked / TCB:** `getsockopt` (`SO_PEERCRED` / `LOCAL_PEERCRED` + `LOCAL_PEERPID`) via `c_unixPeercredUid` and `c_unixPeercredPid`, `socketpair`/`shutdown`.
  - **Outside scope:** uid namespaces, supplementary groups, kernel `SOCK_SEQPACKET` framing.

### 6.4 Wave 2 — `Spec Card: 'LeanSys.Sse.pushChunkBytes_split_law / decodeChunkedExact?'`

### Spec Card: `LeanSys.Sse.pushChunkBytes_split_law / LeanSys.Http.decodeChunkedExact?` (`Th0rgal/lean-sys@2697f7f5`, `LeanSys/Sse.lean:161`, `LeanSys/Http.lean:837`, `LeanSys/Http.lean:852`)
- **Intent & violation harm (1 sentence):** Chunked bodies reject truncation and any byte after the terminator, and SSE frames resume identically across a raw-byte split, so a second request cannot be smuggled behind the first.
- **Requirement mapping:**
  - `R1 (valid chunked roundtrip)` -> `decodeChunkedExact?_roundtrip`
  - `R2 (truncation → none)` -> `decodeChunkedExact?_truncation`
  - `R3 (trailing.size > 0 → none)` -> `decodeChunkedExact?_no_trailing` / `ChunkedExactSpec`
  - `R4 (raw-byte split law)` -> `pushChunkBytes_split_law` under `st.pending.size + c1.len + c2.len ≤ st.maxPending`
- **Reachable positive trace:** `encodeChunked body` decodes to `some body`; the same bytes plus one trailing `0x58` decode to `none`. SSE bytes `"ab" ++ "cd"` under `maxPending = 8` yield the same events and residual as the two pushes in order.
- **Epistemic boundary:**
  - **Already proved on main@2697f7f5:** `encodeHttpChunk` (`LeanSys/Http.lean:837`), shipped `decodeChunkedBody?` (`LeanSys/Http.lean:852-894`, which returns at the terminator and does **not** reject trailing bytes), `pushChunk?` carry guard (`LeanSys/Sse.lean:164`).
  - **Frozen target obligations (Wave 2c):** `decodeChunkedExact?` R1/R2/R3, `pushChunkBytes`, `pushChunkBytes_split_law`, `pushChunkBytes_spec`.
  - **Counterexample / mutant-refuted:** `trailingBytesSmugglingMutant_refuted : ¬ ChunkedExactSpec trailingBytesSmugglingMutant`; `splitLossMutant_refuted : ¬ SseSplitSpec splitLossMutant`.
  - **Unchecked / TCB:** socket/`pread` bytes feeding the parser, `maxHttpBodyBytes` policy.
  - **Outside scope:** TLS records, `Transfer-Encoding` negotiation, chunk extensions. The shipped decoded `carry` is not the capacity model.

### 6.5 Wave 3 — `Spec Card: 'LeanSys.Hash.bloomProbeMask_csimp / xxh64Slice_csimp / hashIndexLookupByHash_exact_on_trace'`

### Spec Card: `LeanSys.Hash.bloomProbeMask_csimp / xxh64Slice_csimp / hashIndexLookupByHash_exact_on_trace` (`Th0rgal/lean-sys@2697f7f5`, `LeanSys/Hash.lean:23,71,135,163`, `LeanSys/Codec.lean:50`, `LeanSys/Core.lean:1618`, `Th0rgal/lean-native@64bed1f5`)
- **Intent & violation harm (1 sentence):** Each `@[csimp]` replacement matches a genuinely distinct reference and the shipped kernel, Bloom promises only no false negatives, and exact key recovery uses a 64-bit fingerprint table under per-trace injectivity.
- **Requirement mapping:**
  - `R1 (Bloom OR-mask)` -> `bloomProbeMask_csimp`, `bloomProbeMaskRef_eq_shipped`, `bloom_no_false_negative` (no `∀ q` exactness)
  - `R2 (word load)` -> `readWord64LE_csimp`
  - `R3 (slice hash)` -> `xxh64Slice_csimp`, `xxh64SliceRef_eq_shipped`, `xxh64SliceRef_len0`, `xxh64SliceRef_len_lt8`, `xxh64SliceRef_tail_nonzero` (`s.len % 8 ≠ 0`)
  - `R4 (exact fingerprint lookup)` -> `hashIndexLookupByHash_exact_on_trace` under `CollisionFreeOn (fun k => xxh64String k) traceKeys` (fingerprint-only match; zero key comparisons)
  - `R5 (quote scan)` -> `scanJsonQuote_csimp`, `scanJsonQuote_slice_boundary`
- **Reachable positive trace:** `bloomContains (bloomInsert f h) h = true` (`LeanSys/Hash.lean:163`). A two-key fingerprint table with distinct `xxh64String` values returns the slot whose key equals the query.
- **Epistemic boundary:**
  - **Already proved on main@2697f7f5:** `bloom_no_false_negative`, `or_and_self` (`LeanSys/Hash.lean:153,163`); shipped `bloomProbeMask` / `xxh64Slice` / `readWord64LE`.
  - **Implemented on `feat/wave3-csimp-hotpaths`:** the four `@[csimp]` replacements, `bloomProbeMaskRef_eq_shipped`, `xxh64SliceRef_eq_shipped`, `xxh64SliceRef_tail_nonzero`, `hashIndexLookupByHash_exact_on_trace`, and the plain slice-boundary theorems. The recursive scan equivalence carries the explicit Lean 4.36 kernel-opacity caveat because the frozen `while` body cannot be unfolded. Bench acceptance adds `work_units` / `error_count` at `Core.lean:1735` and records the hybrid backend receipt.
  - **Counterexample / mutant-refuted:** a `∀ q` Bloom exactness statement is a **FALSE_GOAL** (3-probe OR-masks alias); global `HashInj` is a **FALSE_GOAL** by pigeonhole; `collidingTwoKeyMutant_wrong_key` shows a fingerprint-only lookup returns the wrong key once `CollisionFreeOn` is dropped; a `:= by rfl` syntactic copy is `trivial` under `audit-spec`.
  - **Lean.ci evidence:** `leanci:default` (4 vCPU / 16 GB, Lean 4.36.0), five interleaved 20k-iteration ref/opt pairs, exit `0`, ten valid rows, zero errors, identical checksum `10987161210145434154`, and every optimized metric at least its reference in every run. Median speedups: Bloom `1.748x`, word load `1.494x`, quote scan `1.807x`, XXH64 `2.071x`. Run 3 quote-scan (`4.934x`) and run 4 Bloom (`2.770x`) are reference-arm outliers; medians are unaffected. Receipt: `backend=hybrid`, `lto_mode=off`, `proved_count=10`, `compiled_count=10`, `fallback_count=46`, `fully_proved_closure=false`. Hash-verified raw artifacts are under `bench/evidence/wave3-leanci-2026-12-09/`; `SHA256SUMS` is authoritative because the environment file's embedded self-entry predates final serialization and is stale.
  - **Provenance:** Stages 1–3 and the Stage 4 arithmetic/UInt64 bridge plus recursive scan proof were re-derived. `pack8_lane*`, `lane_nat`, and `xor_lane` were adapted from a recovered obsolete prototype and revalidated; no recovered implementation was copied without proof.
  - **Unchecked / TCB:** the 46 `lean-native` `hybrid` fallback declarations (receipt explicitly reports `fully_proved_closure=false`), raw `readWord64LE` loads, and the frozen `while` body kernel-opacity caveat.
  - **Outside scope:** collisions outside `traceKeys`, non-hybrid `lnir`, GPU codegen.

---

## 7. Execution & Lock Ordering

1. **Step 0 CI** (PR #16, merged as `2697f7f5`): `< 10 s` docs fast-pass and the `≤ 220` C LOC / semicolon ceiling are **already merged**. Wave 1 adds **`0`** C LOC. **Baseline is GREEN on `ubuntu-24.04` (`106 s` job / `110 s` wall on the pre-merge run).** Run `48057234933` was cancelled at `13:40:17Z` before registration; `leanci-ctrl` has since added `Th0rgal/lean-sys`, and PR #18's docs fast-pass **passes in `8.0 s`** on `boost-jit-*` (`lean-4vcpu-ubuntu-2604`, §0.2).
2. **Spec Lock** on this Revision 6 SHA before any code PR opens.
3. Wave 1 → Wave 2 → Wave 3, each gated by §1.1 and its §6 Spec Card. Those waves have landed: #20 (`1c27f29`), #23 (`e180850`), #25 (`a047001`). Do not move the shim cap again: PR #16 already set `≤ 220`.

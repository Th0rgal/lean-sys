# `lean-sys` — Verified Systems, Storage & Wire Runtime for Lean 4

`Th0rgal/lean-sys` is a standalone, `libleanrt.a`-only systems runtime for **Lean 4** (`leanprover/lean4:v4.36.0`) with **zero `import Lean`**, **zero `sorryAx`**, **<!-- inventory:leansys_total_tight -->70<!-- /inventory:leansys_total_tight --> audited non-vacuous formal specifications** (`LeanSys/Spec.lean` + `LeanSys/Hash.lean` + `LeanSys/Gate.lean` + `LeanSys/Contracts/MetaGate.lean` + `LeanSys/Contracts/SpeculativeGate.lean`), **<!-- inventory:leansys_cabi -->48<!-- /inventory:leansys_cabi --> unboxed C-ABI safety gates**, and a **<!-- inventory:leansys_shim_loc -->65<!-- /inventory:leansys_shim_loc -->-line leaf POSIX C shim** (`c/lean_sys_shim.c`).

It provides crash-atomic storage (`LeanSys.Store`, `LeanSys.Lsm`, `LeanSys.Table`), shared-memory IPC (`LeanSys.Mmap`), zero-copy JSON/JSONL & JSON-RPC 2.0 wire codecs (`LeanSys.Codec`, `LeanSys.JsonRpc`), 64-bit word-strided hashing (`LeanSys.Hash`), token authentication & sliding-window process logs (`LeanSys.Auth`, `LeanSys.ProcLog`), process-group quota sandboxing (`LeanSys.Sandbox`), and bounded HTTP/1.1 Keep-Alive transport (`LeanSys.Http`, `LeanSys.Reactor`) for native Lean 4 applications and [`Th0rgal/turbo-lean`](https://github.com/Th0rgal/turbo-lean) (including its `LeanNative` compiler) without linking `libsqlite3`, `libcurl`, or `libssl`.

## Architecture

1. **`LeanSys/Spec.lean` + `LeanSys/Gate.lean` + `LeanSys/Contracts/{MetaGate,SpeculativeGate}.lean` (Layer I Meta-Specs, Layer II Corollaries & <!-- inventory:leansys_cabi -->48<!-- /inventory:leansys_cabi --> Direct C-ABI Gates)**:
   - Exports <!-- inventory:leansys_cabi -->48<!-- /inventory:leansys_cabi --> unboxed C-ABI gates: `leansys_verify_slice_bounds`, `leansys_verify_wal_frame`, `leansys_verify_cas_digest`, `leansys_check_http_bounds`, `leansys_verify_jsonl_tape`, `leansys_verify_ring_cursor`, `leansys_verify_sst_block`, `leansys_verify_poll_interest`, `leansys_verify_rlimit_budget`, `leansys_verify_composite_key_order`, `leansys_verify_token_auth`, `leansys_verify_log_window`, `leansys_verify_jsonrpc_frame`, `leansys_gate_admit`, `leansys_verify_mmap_seqlock`, `leansys_verify_proc_stat_fields`, `leansys_verify_par_chunk`, `leansys_verify_arena_disjoint`, `leansys_verify_snapshot_visibility`, `leansys_verify_http_route_match`, `leansys_verify_counterexample_triage`, and `leansys_mix64_word`.
   - Audited in `< 2 ms` by `turbo-lean --json audit-spec LeanSys/Spec.lean` (`<!-- inventory:leansys_total_tight -->70<!-- /inventory:leansys_total_tight -->/<!-- inventory:leansys_total_tight -->70<!-- /inventory:leansys_total_tight --> non_vacuous_and_tight`, `0 sorryAx`).
2. **`LeanSys/Hash.lean` & `LeanSys/Codec.lean` (Word-Strided Hashing, 64-Bit Bloom Filter & Zero-Copy `JsonTape`)**:
   - Unrolled 32-byte/8-byte word-strided `xxh64Slice` (`~750 MB/s`), machine-checked zero-false-negative 3-probe Bloom filter (`bloom_no_false_negative`), and zero-copy `JsonTape` field indexer (`>110M lookup ops/s`).
3. **`LeanSys/Posix.lean` + `c/lean_sys_shim.c` (`<!-- inventory:leansys_shim_loc -->65<!-- /inventory:leansys_shim_loc --> LOC` Leaf C Shim & Bracketed Lifecycle)**:
   - Borrowed `@& ByteArray` / `@& String` views (`ByteSlice`), packed 64-bit `(rc, errno)` return words decoded into `SysResult α := Except Errno α`, advisory `flock` (`withDirLock`), atomic `rename`/`link`, and process-group supervision (`withChildGroup` `-pgid` reaper).
4. **`LeanSys/Store.lean`, `LeanSys/Table.lean`, `LeanSys/Lsm.lean` & `LeanSys/Mmap.lean` (Streaming Crash-Atomic WAL, Immutable `0444` CAS, Composite-Key Table, SST & `MAP_SHARED` `ShmRing`)**:
   - Single-buffer WAL frame encoding and `putBatch` group-commit (`~1.25M frames/s`), streaming chunked `pread` WAL replay (`> 64 MiB` logs, automatic EOF torn-tail truncation, fail-closed mid-log corruption detection), `0444` sealed CAS with copy-on-materialize (`casPut`/`casGet`/`casMaterialize`), composite-key range & secondary-index tables (`IndexedTable`), sorted-string tables (`SstTable`, `~2.2M lookups/s`), and circular `MAP_SHARED` `mmap(2)` SPSC ring buffers (`ShmRing.init` / `ShmRing.open`).
5. **`LeanSys/Auth.lean`, `LeanSys/Http.lean`, `LeanSys/JsonRpc.lean`, `LeanSys/Reactor.lean` & `LeanSys/Sandbox.lean` (HMAC-SHA256 Auth, Smuggling-Safe HTTP/1.1 Keep-Alive, JSON-RPC 2.0 & Landlock Quota Enforcer)**:
   - Pure-Lean FIPS 180-4 SHA-256 & RFC 2104 / RFC 4231 HMAC-SHA256 lease/token authentication, streaming/pipelined HTTP/1.1 parser & route matcher, JSON-RPC 2.0 frame validator, multi-request Keep-Alive connection loop gated by `leansys_verify_poll_interest`, and subprocess quota + Linux Landlock (`landlock_create_ruleset` / `landlock_restrict_self`) sandbox gated by `leansys_verify_rlimit_budget`.

## Quick Start

```bash
./scripts/ci_verify.sh
./.lake/build/bin/lean-sys-core self-test
./.lake/build/bin/lean-sys-core bench
```

## Ecosystem & Verified Lean 4 Stack

`lean-sys` is part of the maintained 3-layer Verified Lean 4 Stack:

### Layer 1 — Core Toolchain, Compiler, Systems & UI Pillars

| Repository | Role |
| --- | --- |
| [`Th0rgal/turbo-lean`](https://github.com/Th0rgal/turbo-lean) | Incremental Lean 4 build DAG engine, shared-RAM CoW multi-agent Zygote verification workers over MCP, 2-level CAS + diff-scoped `.tlpack` bundles, `audit-spec` / `spec-card` / `pr-verify`, and the `Matryoshka` CPU micro-router |
| [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native) | Standalone formally verified optimizing compiler (`Lean.Compiler.LCNF` → `LNIR` → Target-IR across LLVM/Arm64/RV64/Wasm/GPU, plus kernel-checked `CodeRewriteCert` optimization plugins) |
| [`Th0rgal/lean-sys`](https://github.com/Th0rgal/lean-sys) *(this repo)* | Standalone `0 import Lean`, `libleanrt.a`-only verified systems & network runtime (WAL/CAS/LSM storage, shared-memory IPC, bounded HTTP/1.1 & JSON-RPC 2.0, Landlock sandboxing, and unboxed C-ABI gates) |
| [`Th0rgal/lean-ui`](https://github.com/Th0rgal/lean-ui) | Pure Lean 4 GPU-accelerated native UI engine (Wayland, Vulkan 1.3 SDF pipeline, HarfBuzz/FreeType) with kernel-checked layout, damage tracking, focus, and glyph-atlas specifications |

### Layer 2 — Orchestration, CI & Mesh Infrastructure

| Repository | Role |
| --- | --- |
| [`Th0rgal/orb`](https://github.com/Th0rgal/orb) | 100% Lean 4 multi-agent orchestration server & node runtime (`OrbCore`, `OrbNode`, `OrbLocald`), shared formal decision kernel (`Orb/Kernel.lean`), native `LeanUI`/WebKit desktop client, and Jetpack Compose Android client |
| `lfglabs-dev/lean.ci` *(private)* | Zero-Trust Cloud-Hypervisor micro-VM CI, prebuild CAS, and JIT runner infrastructure gated by the formally proved `Boost/Kernel.lean` C-ABI policy kernel |
| `Th0rgal/lean-mesh` *(private)* | Formally verified WireGuard overlay network control plane (`LeanMesh.Kernel`, `0 import Lean`, `0 sorryAx`) |
| `Th0rgal/orb-library` & `Th0rgal/telemetry-hub` *(private)* | Versioned operational skill library verified in Lean (`OrbLib/Spec.lean`) and campaign telemetry calibration hub |

### Layer 3 — Maintained Verified Applications, Hardware & Systems Showcases

| Repository | Role |
| --- | --- |
| [`lfglabs-dev/verity`](https://github.com/lfglabs-dev/verity) | Formally verified EVM smart-contract compiler/EDSL and Lean 4 proof infrastructure (Ethereum Verification Benchmark, `lean.ci` + `turbo-lean` `pr-verify`) |
| [`Th0rgal/lean-ffmpeg`](https://github.com/Th0rgal/lean-ffmpeg) | Formally verified FFmpeg demuxing, decoding, and multimedia pipeline components in Lean 4 |
| [`Th0rgal/folio-photos`](https://github.com/Th0rgal/folio-photos) + [`Th0rgal/fuji-bridge`](https://github.com/Th0rgal/fuji-bridge) | Sovereign local-first photo library and Fujifilm X100VI bridge built on `lean-sys`, `lean-ui` (120 Hz desktop), and Android Compose |
| [`Th0rgal/scribe`](https://github.com/Th0rgal/scribe) | Local-first multi-speaker voice notes, Markdown + LaTeX & live bidirectional interpreter with hybrid Lean 4 / `lean-ui` desktop chrome (`ScribeDesktop`), `scribe-locald` Hindsight CAS sync, and Jetpack Compose Android client |
| [`lfglabs-dev/lean-silicon`](https://github.com/lfglabs-dev/lean-silicon) | Lean 4 hardware coprocessor / chip prototype for Ethereum proof acceleration |

<!-- thin-repo-kit:contributing -->
## Contributing

Pull requests are mechanically triaged into `tier:docs-only`, `tier:mechanical-only` (fast-tracked), and `tier:spec-or-tcb-delta` (30-second Spec Brief + `CODEOWNERS` review):

```bash
turbo-lean cache pull && turbo-lean pr-verify
```

See [**`CONTRIBUTING.md`**](CONTRIBUTING.md) for the PR lanes & rules, and [**`ROADMAP.md`**](ROADMAP.md) for active tracks to avoid overlapping and self-contained targets ready to grab.

# `lean-sys` — Verified Systems, Storage & Wire Runtime for Lean 4

<p align="center">
  <a href="https://veritylabs.dev/tools"><b>The Verity Lean Stack</b></a><br/>
  <a href="https://github.com/Th0rgal/turbo-lean">turbo-lean</a> ·
  <a href="https://github.com/Th0rgal/lean-native">lean-native</a> ·
  <b>lean-sys</b> ·
  <a href="https://github.com/Th0rgal/lean-ui">lean-ui</a>
</p>

`Th0rgal/lean-sys` is a standalone, `libleanrt.a`-only systems runtime for **Lean 4** (`leanprover/lean4:v4.36.0`) with **zero `import Lean`**, **zero `sorryAx`**, **<!-- inventory:leansys_total_tight -->70<!-- /inventory:leansys_total_tight --> audited non-vacuous formal specifications** (`LeanSys/Spec.lean` + `LeanSys/Hash.lean` + `LeanSys/Gate.lean` + `LeanSys/Contracts/MetaGate.lean` + `LeanSys/Contracts/SpeculativeGate.lean`), **<!-- inventory:leansys_cabi -->48<!-- /inventory:leansys_cabi --> unboxed C-ABI safety gates**, and a **<!-- inventory:leansys_shim_loc -->103<!-- /inventory:leansys_shim_loc -->-line leaf POSIX C shim** (`c/lean_sys_shim.c`).

It provides crash-atomic storage (`LeanSys.Store`, `LeanSys.Lsm`, `LeanSys.Table`), shared-memory IPC (`LeanSys.Mmap`), zero-copy JSON/JSONL & JSON-RPC 2.0 wire codecs (`LeanSys.Codec`, `LeanSys.JsonRpc`), 64-bit word-strided hashing (`LeanSys.Hash`), token authentication & sliding-window process logs (`LeanSys.Auth`, `LeanSys.ProcLog`), process-group quota sandboxing (`LeanSys.Sandbox`), and bounded HTTP/1.1 Keep-Alive transport (`LeanSys.Http`, `LeanSys.Reactor`) for native Lean 4 applications, [`Th0rgal/turbo-lean`](https://github.com/Th0rgal/turbo-lean), and [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native) without linking `libsqlite3`, `libcurl`, or `libssl`.

## Architecture

1. **`LeanSys/Spec.lean` + `LeanSys/Gate.lean` + `LeanSys/Contracts/{MetaGate,SpeculativeGate}.lean` (Meta-Specs, Corollaries & <!-- inventory:leansys_cabi -->48<!-- /inventory:leansys_cabi --> Direct C-ABI Gates)**:
   - Exports <!-- inventory:leansys_cabi -->48<!-- /inventory:leansys_cabi --> unboxed C-ABI gates: `leansys_verify_slice_bounds`, `leansys_verify_wal_frame`, `leansys_verify_cas_digest`, `leansys_check_http_bounds`, `leansys_verify_jsonl_tape`, `leansys_verify_ring_cursor`, `leansys_verify_sst_block`, `leansys_verify_poll_interest`, `leansys_verify_rlimit_budget`, `leansys_verify_composite_key_order`, `leansys_verify_token_auth`, `leansys_verify_log_window`, `leansys_verify_jsonrpc_frame`, `leansys_gate_admit`, `leansys_verify_mmap_seqlock`, `leansys_verify_proc_stat_fields`, `leansys_verify_par_chunk`, `leansys_verify_arena_disjoint`, `leansys_verify_snapshot_visibility`, `leansys_verify_http_route_match`, `leansys_verify_counterexample_triage`, and `leansys_mix64_word`.
   - Audited in `< 2 ms` by `turbo-lean --json audit-spec LeanSys/Spec.lean` (`<!-- inventory:leansys_total_tight -->70<!-- /inventory:leansys_total_tight -->/<!-- inventory:leansys_total_tight -->70<!-- /inventory:leansys_total_tight --> non_vacuous_and_tight`, `0 sorryAx`).
2. **`LeanSys/Hash.lean` & `LeanSys/Codec.lean` (Word-Strided Hashing, 64-Bit Bloom Filter & Zero-Copy `JsonTape`)**:
   - Unrolled 32-byte/8-byte word-strided `xxh64Slice` (`~750 MB/s`), machine-checked zero-false-negative 3-probe Bloom filter (`bloom_no_false_negative`), and zero-copy `JsonTape` field indexer (`>110M lookup ops/s`).
3. **`LeanSys/Posix.lean` + `c/lean_sys_shim.c` (`<!-- inventory:leansys_shim_loc -->103<!-- /inventory:leansys_shim_loc --> LOC` Leaf C Shim & Bracketed Lifecycle)**:
   - Borrowed `@& ByteArray` / `@& String` views (`ByteSlice`), packed 64-bit `(rc, errno)` return words decoded into `SysResult α := Except Errno α`, advisory `flock` (`withDirLock`), atomic `rename`/`link`, and process-group supervision (`withChildGroup` `-pgid` reaper).
4. **`LeanSys/Store.lean`, `LeanSys/Table.lean`, `LeanSys/Lsm.lean` & `LeanSys/Mmap.lean` (Streaming Crash-Atomic WAL, Immutable `0444` CAS, Composite-Key Table, SST & `MAP_SHARED` `ShmRing`)**:
   - Single-buffer WAL frame encoding and `putBatch` group-commit (`~1.25M frames/s`), streaming chunked `pread` WAL replay (`> 64 MiB` logs, automatic EOF torn-tail truncation, fail-closed mid-log corruption detection), `0444` sealed CAS with copy-on-materialize (`casPut`/`casGet`/`casMaterialize`), composite-key range & secondary-index tables (`IndexedTable`), sorted-string tables (`SstTable`, `~2.2M lookups/s`), and circular `MAP_SHARED` `mmap(2)` SPSC ring buffers (`ShmRing.init` / `ShmRing.open`).
5. **`LeanSys/Auth.lean`, `LeanSys/Http.lean`, `LeanSys/JsonRpc.lean`, `LeanSys/Reactor.lean` & `LeanSys/Sandbox.lean` (HMAC-SHA256 Auth, Smuggling-Safe HTTP/1.1 Keep-Alive, JSON-RPC 2.0 & Landlock Quota Enforcer)**:
   - Pure-Lean FIPS 180-4 SHA-256 & RFC 2104 / RFC 4231 HMAC-SHA256 lease/token authentication, streaming/pipelined HTTP/1.1 parser & route matcher, JSON-RPC 2.0 frame validator, multi-request Keep-Alive connection loop gated by `leansys_verify_poll_interest`, and subprocess quota + Linux Landlock (`landlock_create_ruleset` / `landlock_restrict_self`) sandbox gated by `leansys_verify_rlimit_budget`.

## Quick Start

```bash
# 1. Hydrate prebuilt .olean + Lake traces from the rolling `turbo-lean-cache` Pre-Release
turbo-lean cache pull

# 2. Build, verify specs, and run self-tests (stock fallback without turbo-lean: `lake build`)
./scripts/ci_verify.sh
./.lake/build/bin/lean-sys-core self-test
./.lake/build/bin/lean-sys-core bench

# 3. Run five paired Wave 3 reference/optimized benchmarks (20k iterations each)
./bench/wave3_ab.sh
```

`bench/wave3_ab.sh` builds the normal `@[csimp]` binary and a source-identical reference binary with the four Wave 3 attributes removed. It runs five interleaved pairs with `LEAN_NUM_THREADS=1`, verifies matching work units and checksums with zero errors, and writes `bench/wave3-results.jsonl` plus `bench/wave3-results.summary.json`. The reference arm is guarded against accidental use from a csimp build.

The checked-in final-source lean.ci evidence from 2026-12-09 is under `bench/evidence/wave3-leanci-2026-12-09/`; verify it with `(cd bench/evidence/wave3-leanci-2026-12-09 && sha256sum -c SHA256SUMS)`. The environment file's embedded self-entry was recorded before final serialization and is stale; the manifest entry for its actual 7577-byte content (`1a11fec83b1eccbf36263042c5e8e0e70143af25dad7808b742ebb98a6d10a14`) is authoritative.

## The Verity Lean Stack

`lean-sys` is part of **[The Verity Lean Stack](https://veritylabs.dev/tools)** — an open-source Lean 4 toolchain, runtime, compiler, and verified application ecosystem:

### Core Toolchain & Runtimes

| Repository | Role |
| --- | --- |
| [`Th0rgal/turbo-lean`](https://github.com/Th0rgal/turbo-lean) | Content-addressed incremental Lean 4 build DAG engine, rolling GitHub Release CAS sync (`turbo-lean cache pull` / `push`), shared-RAM CoW Zygote MCP workers, sandboxed `pr-verify` / `ci-verify` with `[verify] protected_paths`, and `audit-spec --proved-runs` / `spec-card` / CPU `fast-check` |
| [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native) | Standalone formally verified optimizing compiler backend (`Lean.Compiler.LCNF` → `LNIR0` → `LLVMAst`, `--backend=lnir\|lake-llvm\|hybrid`, offline `lean-native optimize` with `@[csimp]` certs, plus opt-in Metal/CUDA/TPU/MCU targets) |
| [`Th0rgal/lean-sys`](https://github.com/Th0rgal/lean-sys) *(this repo)* | Standalone `0 import Lean`, `libleanrt.a`-only verified systems & wire runtime (crash-atomic WAL/CAS/LSM storage, `ShmRing` IPC, zero-copy JSON/JSON-RPC 2.0, HTTP/1.1 Keep-Alive, Landlock sandboxing, and unboxed C-ABI safety gates) |
| [`Th0rgal/lean-ui`](https://github.com/Th0rgal/lean-ui) | Pure Lean 4 GPU-accelerated native UI engine (Wayland, Vulkan 1.3 SDF pipeline, HarfBuzz/FreeType) with `233/233` kernel-checked layout, damage, focus, glyph-atlas, and Shared Verified Widget Kit specifications |

### Verified Compilers, Platforms & Applications

| Repository | Role |
| --- | --- |
| [`Th0rgal/orb`](https://github.com/Th0rgal/orb) | Multi-agent orchestration platform (`OrbCore`, `OrbNode`, `OrbLocald`) backed by a formal Lean 4 decision kernel (`Orb/Kernel.lean`), native desktop shell, and Jetpack Compose Android client |
| [`lfglabs-dev/verity`](https://github.com/lfglabs-dev/verity) | Formally verified EVM smart-contract compiler and embedded DSL in Lean 4 with Solidity import and differential validation |
| [`Th0rgal/lean-ffmpeg`](https://github.com/Th0rgal/lean-ffmpeg) | Standalone in-process Lean 4 multimedia engine (`lffmpeg` / `LeanAV`) with formally verified demuxing, decoding, filters, and muxing |
| [`Th0rgal/folio-photos`](https://github.com/Th0rgal/folio-photos) + [`Th0rgal/fuji-bridge`](https://github.com/Th0rgal/fuji-bridge) | Sovereign local-first photo library and Fujifilm X-series camera bridge built on `lean-sys`, `lean-ui` desktop shells, and Jetpack Compose Android clients |
| [`Th0rgal/scribe`](https://github.com/Th0rgal/scribe) | Local-first Markdown, LaTeX, and multi-speaker voice notes app with hybrid Lean 4 / `lean-ui` desktop chrome (`ScribeDesktop`), `scribe-locald`, and Android client |
| [`lfglabs-dev/lean-silicon`](https://github.com/lfglabs-dev/lean-silicon) | Traceable Lean 4-to-RTL hardware assurance chain for a physical scalar coprocessor for `leanVM-b` (`LSC-1` and Tiny Tapeout SKY130 `LSC-1µ`) |

<!-- thin-repo-kit:contributing -->
## Contributing

Pull requests are mechanically triaged into `tier:docs-only`, `tier:mechanical-only` (fast-tracked), and `tier:spec-or-tcb-delta` (30-second Spec Brief + `CODEOWNERS` review):

```bash
turbo-lean cache pull && turbo-lean pr-verify
```

See [**`CONTRIBUTING.md`**](CONTRIBUTING.md) for the PR lanes & rules, and [**`ROADMAP.md`**](ROADMAP.md) for active tracks to avoid overlapping and self-contained targets ready to grab.

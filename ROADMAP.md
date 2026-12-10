<!-- active-globs: -->
# `lean-sys` Roadmap & Non-Overlapping Contribution Targets

_Layer 1 — Verified Systems, Storage & Wire Runtime (`0 import Lean`)_

> Architectural & milestone specifications: [`docs/ROADMAP_V2.md`](docs/ROADMAP_V2.md).

Waves 1–3 from that spec are merged on `main`. This file maps **self-contained targets that are safe to grab right now** via the fast-tracked `tier:mechanical-only` PR lane (see [`CONTRIBUTING.md`](CONTRIBUTING.md)).

---

## 1. Completed tracks (merged — not in flight)

| Track | Merged | What landed |
| :--- | :--- | :--- |
| Spec lock (Revision 6) | [#18](https://github.com/Th0rgal/lean-sys/pull/18) `f5052c4` | Frozen Wave 1–3 contracts and Human Spec Cards |
| Wave 1 zero-copy / sorted SST lookup | [#20](https://github.com/Th0rgal/lean-sys/pull/20) `1c27f29` | Borrowed spans, `parseSstDirectory?_sorted`, `getFromSource?_sound_sorted` |
| Wave 2 reactor, `AF_UNIX` uid gate, C mux | [#23](https://github.com/Th0rgal/lean-sys/pull/23) `e180850` | Timer wheel, peer-cred gate, chunked/SSE exact framing |
| Wave 3 `@[csimp]` hot paths | [#25](https://github.com/Th0rgal/lean-sys/pull/25) `a047001` | Four csimp replacements plus the lean.ci A/B bench |

No path globs are active, so triage does not apply `warn:active-overlap`.

---

## 2. Open & Safe-to-Grab Contribution Targets (`tier:mechanical-only`)

These targets sit outside `[verify] protected_paths` in [`turbo-lean.toml`](turbo-lean.toml), so clean PRs get instant mechanical verification and fast-track review/merge:

| Target | Scope (Outside Protected Paths) | Local Verification | Win Metric |
| :--- | :--- | :--- | :--- |
| **Wire codec & JSON-RPC proof simplification** | `LeanSys/Codec.lean`, `LeanSys/JsonRpc.lean` | `turbo-lean pr-verify` | Reduced check heartbeats / net LOC (`0 import Lean`, `0 sorryAx`) |
| **LSM / Table / WAL crash-recovery lemmas & edge vectors** | `LeanSys/Lsm.lean`, `LeanSys/Table.lean`, `tests/**` | `turbo-lean pr-verify` | Stronger non-FFI storage invariants without touching `c/lean_sys_shim.c` |
| **Pure Lean word-strided slice & scan micro-optimizations** | `LeanSys/**` *(outside `Spec.lean`, `Gate.lean`, `Hash.lean`, `Contracts/**`)* | `turbo-lean pr-verify` | Throughput win on zero-copy byte scans |

### Claim Hygiene (No Permanent Locks)

- Comment on an existing issue (or open a short issue) linking your branch when starting a target.
- **Claims expire automatically after 7 days** without an open draft or ready PR so tasks never stay permanently locked.

<!-- active-globs: LeanSys/Reactor/**, LeanSys/Net/**, docs/ROADMAP_V2.md -->
# `lean-sys` Roadmap & Non-Overlapping Contribution Targets

_Layer 1 — Verified Systems, Storage & Wire Runtime (`0 import Lean`)_

> Architectural & milestone specifications: [`docs/ROADMAP_V2.md`](docs/ROADMAP_V2.md).

This file maps **what is actively in flight** (so contributors do not collide with ongoing waves) and **self-contained targets that are safe to grab right now** via the fast-tracked `tier:mechanical-only` PR lane (see [`CONTRIBUTING.md`](CONTRIBUTING.md)).

---

## 1. Active Tracks (In-Flight — Avoid Overlapping Here)

PRs touching the active path globs below are automatically tagged `warn:active-overlap` by `.github/workflows/triage.yml`.

| Active Track | Active Path Globs | Current Scope |
| :--- | :--- | :--- |
| `lean-sys` v2 Event Reactor & Streaming Wire (`#18`) | `LeanSys/Reactor/**`, `LeanSys/Net/**`, `docs/ROADMAP_V2.md` | Verified `epoll`/`kqueue` timer-wheel reactor, `AF_UNIX` IPC, and streaming HTTP/SSE |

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

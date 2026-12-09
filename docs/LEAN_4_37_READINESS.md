# Lean 4.37 readiness (lean-sys)

Branch `chore/lean-4.37-rc2` pins `lean-toolchain` to `leanprover/lean4:v4.37.0-rc2`; no source
change was needed. Stack-wide notes: `Th0rgal/turbo-lean` `docs/LEAN_4_37_READINESS.md`.

Already on `main` (works on 4.36.0 and 4.37): #22 makes `scripts/ci_verify.sh` derive the
toolchain `PATH` from `lean-toolchain` instead of hardcoding `v4.36.0`.

Canary (2026-12-08, `LEAN_NUM_THREADS=2`): `lake build` 81 jobs, 0 warnings; `lean-sys-core
self-test` ok (`c_abi_gates: 48`); 0 `import Lean`; TCB `nm` check clean; `scripts/ci_verify.sh`
passes all 5 gates (66/66 + 2/2 + 2/2 tight specs) with turbo-lean `40ed668` (#696), and fails at
gate 1 with older turbo-lean (`Missing module 'Init'`: no `.olean` v4 support).

GA day:
1. Set `TURBO_LEAN_COMMIT` in `.github/workflows/ci.yml` to a turbo-lean commit that includes
   turbo-lean#696 (`40ed668` or later).
2. Replace `v4.37.0-rc2` with `v4.37.0` in `lean-toolchain`, run CI, merge first: turbo-lean and
   lean-native pin `lean-sys` by commit.

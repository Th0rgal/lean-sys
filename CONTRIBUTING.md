# Contributing to `lean-sys`

_Layer 1 — Verified Systems, Storage & Wire Runtime (`0 import Lean`)_

## Start here

| What you need | Where to go |
| --- | --- |
| Available work | Check [contribution targets](ROADMAP.md) and [unassigned help-wanted issues](https://github.com/Th0rgal/lean-sys/issues?q=is%3Aissue+is%3Aopen+no%3Aassignee+label%3A%22help+wanted%22). Each issue should name the problem, a contact and one way to verify the result. |
| Claimed work | Check [open PRs, including drafts](https://github.com/Th0rgal/lean-sys/pulls) and the owner or claim comment on the issue. Claim a target by commenting on its issue with a branch or draft PR; a maintainer can assign the issue. |
| Needs a maintainer decision | Use the existing [question queue](https://github.com/Th0rgal/lean-sys/issues?q=is%3Aissue+is%3Aopen+label%3Aquestion). Link the PR, state the decision needed and identify who can make it. |

GitHub applies PR triage labels automatically. For a fixture or measurement, give the reviewer the input, command and observed result. Changes to proof assumptions, acceptance criteria or trusted code follow the protected review lane below. Cite the commit reviewed; identify agent-assisted reviews when posting with a maintainer account.

The PR owner follows the change through its consumer check. When a job or reviewer is pending, link it on the PR with one owner and the next action. Reuse that handoff if an agent stops or a provider cools down.

For a new shared primitive, name a consumer and link its adoption PR. For streaming, replay identical bytes with different chunk boundaries in the consumer, remove the duplicate framing code, and report allocations or throughput against the previous path. Track library verification and consumer adoption separately.

## PR Lanes, Warm Cache & Controlled Spec Evolution

### Local verification with a warm cache

Restore available build artifacts before running the verifier:

```bash
turbo-lean cache pull
turbo-lean pr-verify
```

### Three Automatic PR Lanes

`.github/workflows/triage.yml` and `turbo-lean pr-verify` classify every pull request deterministically against base-pinned `[verify] protected_paths` in [`turbo-lean.toml`](turbo-lean.toml):

| PR Lane | What It Touches | Verification & Merge Path |
| :--- | :--- | :--- |
| **`tier:docs-only`** | Markdown & prose (`*.md`, `docs/**`, `ROADMAP.md`) outside `TRUSTED.md` / `AXIOMS.md` | `<10s` docs fast-pass → fast-track squash merge |
| **`tier:mechanical-only`** | Proofs, optimizations, tests, or non-TCB code (`0` protected paths, `0` spec statement edits, within anti-slop bounds) | Full mechanical verification (`0 sorryAx`, standard axioms only, no `maxHeartbeats` bumps) → **auto-merge** (trusted) or **`ready:fast-track`** 1-click merge (forks) |
| **`tier:spec-or-tcb-delta`** | Any path in `protected_paths` (`Spec*`, `Kernel.lean`, `TRUSTED.md`, C shims, build/CI config) or any edited theorem statement | Full audit + **30-Second Human Spec Brief** + `@Th0rgal` / `CODEOWNERS` review (never auto-merged) |

### Contribution Rules

1. **One idea per PR**: Keep diffs small, focused, and easy to verify (prefer net line deletions and reuse existing lemmas). Check [`ROADMAP.md`](ROADMAP.md) first to avoid overlapping active tracks.
2. **Sanctuary of specifications**: Do **not** modify executable specifications, theorem statements, or `protected_paths` inside a proof-golf, bugfix-test, or performance PR.
3. **Strict axiom & anti-slop hygiene**: Only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) unless explicitly documented in the repository TCB. No `sorry`, `admit`, unapproved `native_decide`, linter suppressions, or `set_option maxHeartbeats` / `maxRecDepth` escalations. PRs exceeding `+400` net LOC or `12` non-doc files are flagged `warn:anti-slop` for manual review.
4. **AI-assisted & autonomous PRs**: Welcome on the exact same mechanical bar — run `turbo-lean cache pull && turbo-lean pr-verify` locally, keep diffs tight, and never submit unverified proof dumps.

### Controlled Specification & TCB Changes (`tier:spec-or-tcb-delta`)

When a PR legitimately needs to edit a specification or protected TCB file, state one of three reasons in the PR body and include a **30-Second Spec Brief**:

- `spec:bug-gap` — closes a real bug or missing invariant gap in prior specifications.
- `spec:simplify` — simplifies or clarifies specifications without weakening guarantees.
- `spec:relax-constraint` — relaxes an overly rigid constraint that blocked proof while preserving all bug-catching properties (existing mutant/negative tests stay green).

```markdown
### Spec Brief
- **Reason**: `spec:bug-gap` | `spec:simplify` | `spec:relax-constraint`
- **Property & concrete harm prevented**: <1 plain-English sentence>
- **Assumptions & out-of-scope**: <plain-English boundary>
- **Positive witness**: <reachable domain trace or test>
```

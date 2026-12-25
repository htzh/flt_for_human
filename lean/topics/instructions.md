# Instructions on Running Porting Waves

** AGENTS: do NOT edit without permission! **

## Target Scoping

Use `frontier --ds` to see outstanding nodes for D-S. Use targets to fine tune. Use `rg` for fast grepping.

## Porting Structure

There has been significant refactoring going.
Research what is in the port but keep in mind that some signatures may have changed.
Going forward new proofs and porting are often need to be combined.

Math and clarity are top priority. Home subjects naturally. Refactor existing modules if necessary. Dedup real math content. `port_advise` and `port_plan` before porting; `dedup` and `move_dead` afterwards. No random tokens in names. Write a topic file math is substantial or multiple waves are anticipated. Manager must do `Def_*` nodes and refactor. Write a workorder whe using a subagent to port proof bodies: clearly scope the work with instructions on build discipline and early feedback for blockers. Don't poll the subagent.

Mathlib like modules are exempt froms strict `move_dead` and can host theorems without consumers for completeness.

Do NOT cross ref docs or ported modules in headers or comments. Updating stale links can cause gratuitous rebuilds.

## Build Discipline

No tree build. Bound build time. Log output in `lean/tmp`.
Address build time promptly: Do NOT measure build time blow-up! Use low cap and quick iteration to fix.
Fix warnings.


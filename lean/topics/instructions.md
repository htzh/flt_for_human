# Instructions on Running Porting Waves

** AGENTS: do NOT edit without permission! **

## Target Scoping

Use `frontier --ds` to see outstanding nodes for D-S. Use targets to fine tune. Use `rg` for fast grepping.

## Porting Structure

There has been significant refactoring going on.
Research what is in the port but keep in mind that some signatures may have changed.
Going forward new proofs and porting are often need to be combined.

Home subjects naturally. Refactor existing modules if necessary. Dedup real math content. `port_advise` and `port_plan` before porting; `dedup` and `move_dead` afterwards. No random tokens in names.
Write a topic file math is substantial or multiple waves are anticipated.
Clearly state the goal with instructions on build discipline and early feedback for blockers. Trust the agent to scope the details of the work. Do not scaffold for the agent. Don't poll the agent. Wait for agent output.

Mathlib like modules are exempt froms strict `move_dead` and can host theorems without consumers for completeness.

Do NOT cross ref docs or ported modules in headers or comments. Updating stale links can cause gratuitous rebuilds.

## Build Discipline

No tree build. Bound build time. Log output in `lean/tmp`.
Address build time promptly: Do NOT measure build time blow-up! Use low cap and quick iteration to fix.
Fix warnings with no linter suppression.


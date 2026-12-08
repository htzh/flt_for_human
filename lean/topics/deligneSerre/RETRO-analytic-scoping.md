# Retrospective: how the D–S prune hid 30,000 lines it then had to port

**Status: retrospective, 2026-12-08.** Companion to
[PLAN-consumers-clearance](PLAN-consumers-clearance.md) §5a–§5e; that note is the record of the
analysis, this one is the record of the mistake, because the analysis was available at prune time and
was not done. It is written for the next subject that is declared prunable — the
[RR phase 3](../riemannRoch/) is the same subject at the other end.

## 1. What was claimed, and what was true

`tools/deps/ds_prunable.py` (2026-10-14) declares the complex-analytic Jacobian / path-integral /
CellDissection subject prunable, on this argument: it "lies in the D-S target's *closure* but is a
**second, redundant supply** to a step the D-S route already reaches by the differentials ↔ cusp-forms
transport". Size: 205 nodes / 107,257 lines, "**44 nodes / 30,570 lines inside the D-S cone**, and 205
nodes / 107,257 lines reachable only through the subject".

**The architectural half was right.** The pin's modular mouth really does reach its step without the
subject: `(C₀)`/`(C₁)` at `X_H` are stated against `periodLatticeOf`, and no lattice comparison is
needed *at the mouth*. The 161 nodes / 76,687 lines reachable only through the subject really are out
of D–S scope — they are the RR column's phase 3. Nothing below disputes that.

**The scope half was wrong.** "Redundant for one step" was spent as "excludable for the consumer set".
Measured now, with the same tools:

| | nodes | lines |
|---|---:|---:|
| R ∩ (six consumers' **union** closure) | 44 | **30,570** |
| R as a share of each B-side consumer's closure | — | **10–17 %** each (322 15 %, 126 17 %, 95 17 %, 327/283 15 %) |
| R as a share of `817`'s closure | — | 2 % |
| R ported today, by name | 33 | 26,514 (**86.7 %**) |
| R ported today, by content (`677` as `Normalization`, `159` as `PeriodCard`) | 35 | ≈28,170 (**≈92 %**) |
| R still owed | 9 | ≈2,400 (`242`, `281`, `548`, `495`, `117`, `133`, `267`, `106`, `1031`) |

So the prune saved nothing **inside** the cone. Those 30,570 lines are now ~92 % in the tree, because
the consumers' own premises are that engine: `322`, `126`, `95`, `327` and `283` all sit on the cell
dissection (3,374), the reciprocity (2,388), the ball rows (1,340), the exponentiation chain (1,129)
and the fibre rows (1,115) — nineteen of R's twenty largest nodes are ported. The pruning was a
deferral, and the deferral was paid.

## 2. The four mechanical causes

1. **Scope was tested against a step, not against a set.** The check is `R ∩ ⋃_consumers closure` — one
   query over the same data, seconds of runtime. It was never run, at prune time or in the four plans
   written afterwards. Every later figure was arithmetic over R correct and globally wrong.
2. **The plan corpus is per consumer and per row, so a family is nobody's line item.** The
   multiplier/Petersson family — `242`, `281`, `548`, `495`, `391`/`124`, `256`, `606`, `814`, `874`,
   `841`, `693` — is 43 nodes / 20,400 lines, and it appears in no plan as a number. Each of its rows
   was priced at 100–1,000 lines, in a different note, and each pricing was defensible on its own.
3. **The pruning device and the measuring device were the same file.** `frontier.py --ds` avoids R by
   construction, so after the prune every read showed the R rows as absent; the wrong premise presented
   itself as a current instrument reading, wave after wave. A device that hides work must be separate
   from the device that reports what is left to do.
4. **The mirror error at the end of the chain.** "No bridge is needed" — true, about the *statement* —
   was used to conclude "no analytic input is owed" — false, about the *proof*. §5d and §5e are the
   two worked cases.

## 3. Rules that would have caught it

1. **A prune is justified by a measured fact about the consumer set**: "no consumer's cone needs it",
   with the union read printed. It is never justified by "one step has another supply".
2. **Price the family over the union closure once, before its first row is scheduled.** Per-row pricing
   is valid only after the family has a figure; a row's own `S_` file is not a cost.
3. **An "already provided" claim attaches to the proof, not the statement.** The question is not "is
   this statement in the tree" but "does the proof of the row I intend to cite avoid the pruned
   subject". `Pic0/PeriodCard`'s count instantiates at `X_H` for free and its proof contains an Abel
   converse: statement-level reading called it free, and that reading cost a scout.
4. **A deferral is a cost, not a saving**, and belongs in [CARRY-FORWARD](../../CARRY-FORWARD.md) with a
   number at the moment it is taken.

## 4. What it would have bought

Not the whole of the last months: the pin's own route to `817` is genuinely long, and the analytic
content is genuinely one theorem (a fact this retrospective's companion had to establish by reading
the pin, §5d). What would have changed is the *shape* of the work: one decision, taken once — "the
D–S consumers sit on the analytic subject, so its 30,570 in-cone lines are D–S work, and the modular
criterion costs one analytic development" — instead of three rounds that each discovered an "unexpected"
analytic input (the `ℍ` engine, the tiling block, the torsion dual) and repriced the same object.

The re-derivations are the recoverable loss: the tiling repricing (§5b), the torsion scout (§5e), and
the repeated "new analytic input" findings are all consequences of having no single figure for the family.

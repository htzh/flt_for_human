# The narrow ray class L-function — the consumer statements, port record

**Status: landed 2026-11-28.** Four modules, **80 statement-checked declarations** (63 + 10 + 4 + 3)
and 2 `own:` rows, pinned `aa2d8b3`, port at mathlib `v4.34.0`. The delivery is *statement-level*: the
two consumer statements are in the tree and wired, and the one statement whose proof is still open is
carried as a named `Prop` (`NumberField.HasCommonPole`) with its reduction to the consumer **proved**.
The record below says what that means for the frontier figure.

Pricing and the route: [../topics/deligneSerre/TOPIC-grh-lean-overlap.md](../topics/deligneSerre/TOPIC-grh-lean-overlap.md)
§4.1–§4.2. The mathematical obligation that remains is in
[../CARRY-FORWARD.md](../CARRY-FORWARD.md).

## 1. Measured table

| module | pin source | pin lines | port lines | decls | wired | `lake build` | checker |
|---|---|---:|---:|---:|---:|---|---|
| `NumberField/RayClass/NarrowRayClassGroup.lean` | `Definitions/Def_NarrowRayClassGroup` | 986 | 1,024 | 63 | 63 | silent | **63 ok**, 0 / 0 / 0 |
| `NumberField/RayClass/CharacterData.lean` | `Definitions/Def_NumberField_RayCharacterData` | 85 | 114 | 10 | 10 | silent | **10 ok**, 0 / 0 / 0 |
| `NumberField/CompletedRayL/Defs.lean` | `Definitions/Def_NumberField_CompletedRayL` | 34 | 52 | 4 | 4 | silent | **4 ok**, 0 / 0 / 0 |
| `NumberField/CompletedRayL/FunctionalEquation.lean` | three `Theorems/` + their `S_` copies | — | 159 | 5 | 3 | 3 `sorry` | **3 ok, 0 mismatch, 0 missing, 2 own** |
| **total** | | **1,105** | **1,349** | **82** | **80** | | **80 ok, 0 mismatch, 0 missing, 2 own, 0 kw** |

`lake build` on the last module: 2.4 s replayed / 3,525 jobs; no warnings but the three `sorry`s.

## 2. What was delivered

The definition layer (1,105 pin lines) is transcribed whole and renamed out of the pin's block tokens:
`Deep.NTSupply` → `NumberField.RayClass`, `M4aP2` → `NumberField.RayClassCharacter`, `M4aTorus` →
`NumberField.RayClassLSeries`. The four consumer/satellite statements are verbatim:

| statement | role |
|---|---|
| `NumberField.exists_differentiable_eq_rayClassLSeries_of_ne_one` | the D–S cone's row (102 silo) |
| `NumberField.exists_completedRayL_functionalEquation_of_primitive` | the Artin-L column's row (283 silo) |
| `NumberField.exists_isGaussDatum` | a premise of the second |
| `NumberField.exists_completedRayL_functionalEquation_of_modulus_top` | **not** delivered (see §5) |

Plus two declarations of the port's own (both `own:` rows in `spec/decl_markers.tsv`):

* `NumberField.HasCommonPole` — the obligation, as a `Prop`. Every per-class Dirichlet series
  `rayZeta 𝔣 C` is an entire function plus **one and the same** pole function, off `s = 0, 1`.
* `NumberField.exists_differentiable_of_commonPole` — the reduction, **proved, no `sorry`**, axioms
  `[propext, Classical.choice, Quot.sound]`: given the decomposition and `χ ≠ 1`, the class sum is
  entire, because the pole term factors out and the character sums to zero over the ray class group.

So the first consumer's proof is `obtain ⟨g, pole, hg, hdec⟩ := (show HasCommonPole K 𝔣 from sorry)`
followed by the reduction — the single `sorry` *is* the obligation, and nothing else is missing.

## 3. The frontier movement

Same read as the scoping note (`frontier.py --ds --include-leaves --list`):

| figure | before | after | delta |
|---|---:|---:|---:|
| `needed [F terminal]` | 152 nodes / 81,338 lines | **150 / 69,110** | **−2 nodes, −12,228 lines** |
| `needed [literal]` | 165 / 85,038 | 164 / 84,936 | −1 node, −102 lines |
| unported `M4aTorus.` rows | 1 / 12,126 | **absent from the table** | −1 / −12,126 |
| unported `NumberField.` rows | 6 / 3,666 | 5 / 3,564 | −1 / −102 |

The 12,126-line silo leaves the *work* figure because its only in-cone consumer is now ported: the
frontier counts node files, and the consumer's wired source is the pin file taken over. The literal
figure moves only by the consumer itself (102), which is the honest reading — a literal-closure count
always sees a ported node's premises, and the work figure is the one to quote.

## 4. Instrument change (checker-wide)

The port homes the pin's supply blocks under subject namespaces, so a port statement says `IsParity`
where the pin says `M4aP2.IsParity`. `spec/lean_parser.py`'s `norm` now erases the three pin
qualifiers (`M4aTorus.`, `M4aP2.`, `Deep.NTSupply.`) on both sides, exactly as it already erased
`ModularCurve.` and `AlgebraicCurve.` for the same reason, and with the same monotone-direction
argument (it can only turn a mismatch into a match). Only the pin spelling carries a prefix, since the
port `open`s the namespaces; erasing a port namespace wholesale would also eat the `NumberField.` in
front of a fully qualified occurrence, which is why the erasure is one-sided.

Consequence for other work: the statement corpus must be rebuilt after this change
(`python3 spec/statement_db.py build`, 48 s) — a stale corpus keeps the pin's tokens and reports false
mismatches.

## 5. What was not delivered, and why

* `NumberField.exists_completedRayL_functionalEquation_of_modulus_top` (the `𝔣 = ⊤` sibling) — it is a
  premise of the second consumer in the pin's proof, not a consumer of this column. It stays on the
  shelf; wiring it would take the same treatment (statement verbatim, `sorry` body) if a column needs it.
* `NumberField.exists_continuousOn_exp_eq_rayClassLSeries` (684 silo) — a different subject (the Euler
  product and the logarithmic derivative), independent of the obligation above. It is not in this
  module and remains in the demand.
* Every other declaration of the pin's `S_M4aTorus_completedRayL_fe.lean` — the 12,126-line file's
  internal API (the partial zeta functions, the Gauss transform, the unit torus, the parity arithmetic).
  Delivering the consumers does not require it, and the note above is explicit that the pin's route to
  them is not the route the port took.

## 6. Residual obligation

`NumberField.HasCommonPole K 𝔣` for every `𝔣 ≠ ⊥`: the per-class analytic continuation with a
class-independent pole. Its price, and the two candidate routes (the per-class theta delta on the
landed completed-Dedekind-zeta layer, or the adelic/Tate route), are in
[../CARRY-FORWARD.md](../CARRY-FORWARD.md). The second consumer additionally needs the Gauss-sum
non-vanishing and the archimedean bookkeeping between `rayClassLSeries` and `completedRayL`.

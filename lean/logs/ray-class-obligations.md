# The narrow ray class L-function — the consumer statements, port record

**Status: landed 2026-11-28, reduced 2026-11-29.** Four modules, **78 statement-checked declarations**
(63 + 10 + 4 + 1) and 2 `own:` rows, pinned `aa2d8b3`, port at mathlib `v4.34.0`. The delivery is
*statement-level*: the **D–S** consumer is in the tree and wired, and the one statement whose proof is
still open is carried as a named `Prop` (`NumberField.HasCommonPole`) with its reduction to the
consumer **proved**. The second (Out-of-cone) consumer was moved out of the library with its `sorry`
on 2026-11-29 and is no longer counted anywhere (§5). The record below says what that means for the
frontier figure.

Pricing and the route: [../topics/deligneSerre/TOPIC-grh-lean-overlap.md](../topics/deligneSerre/TOPIC-grh-lean-overlap.md)
§4.1–§4.2. The mathematical obligation that remains is in
[../CARRY-FORWARD.md](../CARRY-FORWARD.md).

## 1. Measured table

| module | pin source | pin lines | port lines | decls | wired | `lake build` | checker |
|---|---|---:|---:|---:|---:|---|---|
| `NumberField/RayClass/NarrowRayClassGroup.lean` | `Definitions/Def_NarrowRayClassGroup` | 986 | 1,024 | 63 | 63 | silent | **63 ok**, 0 / 0 / 0 |
| `NumberField/RayClass/CharacterData.lean` | `Definitions/Def_NumberField_RayCharacterData` | 85 | 114 | 10 | 10 | silent | **10 ok**, 0 / 0 / 0 |
| `NumberField/CompletedRayL/Defs.lean` | `Definitions/Def_NumberField_CompletedRayL` | 34 | 52 | 4 | 4 | silent | **4 ok**, 0 / 0 / 0 |
| `NumberField/CompletedRayL/FunctionalEquation.lean` | the D–S row's `Theorems/` + `S_` copy | — | 116 | 3 | 1 | 1 `sorry` | **1 ok, 0 mismatch, 0 missing, 2 own** |
| **total** | | **1,105** | **1,306** | **80** | **78** | | **78 ok, 0 mismatch, 0 missing, 2 own, 0 kw** |

`lake build` on the last module: 5.3 s replayed / 3,525 jobs; no warnings but the one `sorry` of the
D–S row. The two out-of-cone statements are no longer counted here: they were moved, with their
`sorry` bodies and without a `spec-pin` wire, to `spec/RayClassArtinLConsumer.lean` (§5).

## 2. What was delivered

The definition layer (1,105 pin lines) is transcribed whole and renamed out of the pin's block tokens:
`Deep.NTSupply` → `NumberField.RayClass`, `M4aP2` → `NumberField.RayClassCharacter`, `M4aTorus` →
`NumberField.RayClassLSeries`. The statements are verbatim (the last two are no longer in this module; see §5):

| statement | role |
|---|---|
| `NumberField.exists_differentiable_eq_rayClassLSeries_of_ne_one` | the D–S cone's row (102 silo) |
| `NumberField.exists_completedRayL_functionalEquation_of_primitive` | the Artin-L column's row (283 silo) — **stated only, out of cone, parked in `spec/RayClassArtinLConsumer.lean`** (see §5) |
| `NumberField.exists_isGaussDatum` | a premise of the second — **stated only, parked with it** |
| `NumberField.exists_completedRayL_functionalEquation_of_modulus_top` | **not** stated at all (see §5) |

Plus two declarations of the port's own (both `own:` rows in `spec/decl_markers.tsv`):

* `NumberField.HasCommonPole` — the obligation, as a `Prop`. Every per-class Dirichlet series
  `rayZeta 𝔣 C` is an entire function plus **one and the same** pole function, on the convergence
  half-plane `1 < s.re` (the punctured-plane form was false; see the repair note in §6).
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

* `NumberField.exists_completedRayL_functionalEquation_of_primitive` (the abelian Artin-L column's
  283-line row) and its premise `NumberField.exists_isGaussDatum` — **out of the D–S cone and not
  deliverable at this time.** Both are parked as `sorry`-bodied statements in
  `spec/RayClassArtinLConsumer.lean`, outside the `FLTForHuman` library, with no `spec-pin` wire: a
  statement that is not proved claims no verification. They were moved out of the delivery module on
  2026-11-29 so that the module's only `sorry` is the in-cone obligation.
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
class-independent pole. Its price and the live route (the χ-side theta; the per-class coset theta
does not deliver the narrow statement) are in [../CARRY-FORWARD.md](../CARRY-FORWARD.md). The second consumer additionally needs the Gauss-sum
non-vanishing and the archimedean bookkeeping between `rayClassLSeries` and `completedRayL`.

**Statement repair, landed 2026-11-29.** The `HasCommonPole` quantifier was cut from
`s ≠ 0 → s ≠ 1 →` to `1 < s.re →`, in the `def` and in the reduction's hypothesis at once. The
whole-plane form cannot hold: `rayZeta` is `LSeries`, i.e. a `tsum`, whose value is `0` where the
family is not summable, so a `∀ s` identity forces `g C + pole` and `g C' + pole` to vanish on the open
set `s.re < 0`, hence (identity theorem) `g C = g C'` for all classes, hence `rayZeta C = rayZeta C'`
off `{0, 1}` — false. The module docstring now records this; the consumer and the reduction only use
a point with `1 < s.re`, so the repaired form delivers the row unchanged. What remains open is the
obligation itself, not its statement.

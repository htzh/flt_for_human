# SET-AF124 — the two definition layers AF112 deferred: the Tate curve's defect lines, and the padic Tate module

**Status: landed (2026-12-01) — four orders, 288 proof bodies, every gate green.** This set closes two entries of
[CARRY-FORWARD.md](../../CARRY-FORWARD.md) that SET-AF112 registered as definition-layer gates
(`§ The Tate curve's defect-line rows` and `§ The padic Tate-module rows`) and leaves the third
(the `point_mul` leaves) re-priced, because it is not a row's worth of work.

Why the register's prices were wrong, measured (`tools/deps/frontier.py` reads the docs-site **theorem**
graph; `Def_*` modules are `defmod`/`defdecl` kinds and are *not* nodes of it, so a row that stands on a
definition layer prices at its own `S_` file):

| row | register's price | measured closure (pin imports, absent declarations) |
|---|---:|---|
| `TateCurve.lineCoeff_eq_zero` | 142 silo, gate `Def_TateCurve_QShift` + `DefectLines` | 4,166 lines, 234 absent declarations behind it |
| `ModularCurve.rep_tateModule_jOne_comm` | 24 silo, gate `Def_EllipticCurve_TateModule` + `X1HeckeModule` | 3,112 lines, 149 absent (incl. `Def_HeckeGalois_EichlerShimura` by import only) |
| `TateCurve.point_mul_eq_add_of_norm_{le,eq}_one` | 471 + 247 silo, gate `TorsionParametrization` | **37,929 lines, 1,469 absent** over 53 modules |

The two `point_mul` leaves are **not statable** in the port today: their statements name `SymAddHyps`
(`Definitions/Def_TateCurve_XMultAlignment.lean`), `DiffHyp`/`OffLattice` (`…_KeystoneVocab.lean`), all
absent, and the tower behind those is the pin's keystone-17 packs (`S_TateCurve_ks17_*_exports`, 7 files,
~16,500 lines), `S_TateCurve_symAdd_sum_regional` (3,093), `S_TateCurve_diffHyp_unconditional` (1,814),
`Def_WeierstrassCurve_EDSEngine` and `…_DivPolyMulFormula`. That is a column, not a close-out: it stays
in CARRY-FORWARD, re-priced from the import closure.

## 1. The homes

| pin source | port module | declarations | pin lines |
|---|---|---:|---:|
| `Definitions/Def_NumberTheory_DivisorConvolution.lean` | `NumberTheory/DivisorConvolution.lean` (new) | 86 | 1,246 |
| `Definitions/Def_TateCurve_DefectLines.lean` | `TateCurve/DefectLines.lean` (new) | 128 (106 public, 22 private) | 1,801 |
| `Definitions/Def_TateCurve_QShift.lean` + `Theorems/Thm_TateCurve_lineCoeff_eq_zero.lean` | `TateCurve/QShift.lean` (new) | 41 + the row | 985 + 142 |
| `Definitions/Def_EllipticCurve_TateModule.lean` | `Elliptic/TateModule.lean` (new) | 100 | 883 |
| `Definitions/Def_ModularCurve_JZeroTateModule.lean` | `ModularCurve/X1/JZeroTateModule.lean` (new) | 14 | 113 |
| `Definitions/Def_ModularCurve_X1HeckeModule.lean` (Integral/Rational/Predicate) + `Thm_ModularCurve_rep_tateModule_jOne_comm` | `ModularCurve/X1/HeckeModule.lean` (existing; appended) | +15 | 93 + 24 |
| `Theorems/Thm_TateCurve_defectCoeff_one.lean` | `TateCurve/Defect.lean` (existing; appended) | +1 | 25 |

`DivisorConvolution` keeps the pin's `FLT.DivisorConvolution` namespaces: the identifiers occur inside
the statements of `DefectLines`, so a rename is a statement edit. The rest are at the pin's names in
their pin namespaces (`TateCurve`, `TateModule`, `ModularCurve`).

## 2. What was landed by the manager (2026-12-01)

1. **The five scaffolds**, generated statement-verbatim from the pin (`lean/tmp/af-cf/gen.py`): every
   `theorem`/`lemma` body is `sorry`, every `def`/`instance` body is the pin's (a `sorry` body would
   drop the section variables that occur only in the value and silently change the declaration's
   signature — the first generated attempt did exactly that with `TateCurve.Fz`).
   Section/variable scope is carried over, so the statements elaborate unchanged. Build green with
   `sorry`s; `check_port` on each: **86 / 106 / 40 / 100 / 44 ok, 0 mismatch, 0 missing**.
2. **Two promotions** in `TateCurve/SeriesIdentities.lean`: `norm_mul_growthBound_lt_one`,
   `summable_norm_{a₄,a₆,x,y}Series` were `private` there (AF106's copies of the pin's
   `Def_TateCurve_QShift` head section) and are now public at the pin's names, with
   `spec-pin: Definitions/Def_TateCurve_QShift.lean` added; `QShift.lean` imports them instead of
   restating them. `nodal_xfun_yfun'` and `defectCoeff_zero'` are the pin's local duplicates of the
   port's public `nodal_xfun_yfun`/`defectCoeff_zero` (same statement, stronger hypotheses in the port)
   and are dropped under the one-home rule.
3. **The padic row is closed**: `ModularCurve.rep_tateModule_jOne_comm` proved (its proof is the pin's
   four lines: `rep_apply` four times, then `JOne.galois_smul_heckeAlgOne_smul` level by level), and
   the seven `Def_ModularCurve_JZeroTateModule` rows are `rfl`/`adjoin` and done. Two linters are
   silenced at the row only (`linter.unusedVariables` for the pin's unused `hcomm`,
   `linter.style.haveILetI` for the local `letI`), with the reason in the source.

## 3. The orders

| order | module | proofs to write | pin lines |
|---|---|---:|---:|
| A | `NumberTheory/DivisorConvolution.lean` | 75 | 1,246 |
| B | `TateCurve/DefectLines.lean` + `defectCoeff_one` | 113 + 1 | 1,826 |
| C | `TateCurve/QShift.lean` (incl. the row) | 34 | 1,127 |
| D | `Elliptic/TateModule.lean` | 65 | 883 |

The orders are disjoint files; the three `TateCurve` ones form a proof chain (`DefectLines` ←
`Defect` ← `SeriesIdentities`, then `QShift` ← `DefectLines`) but every lower statement is already in
the tree, so all four run in parallel; the axiom gate is re-read at integration.

## 4. Landing, as it is measured

| order | module | lines | `check_port` | axioms | build | dedup / move_dead |
|---|---|---:|---|---|---|---|
| A | `NumberTheory/DivisorConvolution.lean` | 1,280 | **86 ok / 0 / 0** | clean (80 × the three, 6 × none, 0 `sorryAx`) | ✔ 13 s, silent | 0 clusters / 0 dead |
| B | `TateCurve/DefectLines.lean` + `defectCoeff_one` | 1,593 (+1 decl in `Defect`) | **106 + 29 ok / 0 / 0** | clean (135 decls, 0 `sorryAx`) | ✔, silent | 2 pin-private clusters / 1 pin-dead private helper, kept under the escape clause |
| C | `TateCurve/QShift.lean` | 1,119 | **40 ok / 0 / 0** | clean (38 × the three, 1 × `[propext, Quot.sound]`, 1 × none, 0 `sorryAx`) | ✔ 19 s, silent | 0 clusters / 0 dead |
| D | `Elliptic/TateModule.lean` | 904 | **100 ok / 0 / 0** | clean (68 × the three, 31 × `[propext, Quot.sound]`, 1 × `[propext]`, 0 `sorryAx`) | ✔ 18 s, silent | 0 clusters / 0 dead |

**B's cleanliness ruling.** `dedup` reads 2 intra-module clusters (`a₄Coeff_{1..4}_eq` /
`a₆Coeff_{1..4}_eq`, 24 removable lines) and `move_dead` one declaration (4 lines, the pin's unused
`private a₆Coeff_one_eq`). Both are the pin's own `private` surface, so they stay at the pin's text
under the escape clause, with the readings recorded in the module header (the precedent is
`TateCurve/SeriesIdentities.lean`'s own pair).

**The row and the padic entry.** `TateCurve.lineCoeff_eq_zero` (order C) and
`ModularCurve.rep_tateModule_jOne_comm` (landed with the padic layer in §2) are both proved and
axiom-clean, so the register's two AF112 entries are dealt with: the padic one is **deleted**, the
Tate-curve one is **re-written** to keep only the two `point_mul` leaves, now priced from the import
closure (37,929 lines / 1,469 absent declarations) instead of the 471 + 247 silos.

**Port deltas.** A: `push_cast at ih` a no-op at four sites. B: `b` added to a `simp` set in
`boundaryTerm_eq_neg_sum`, its `haveI` → `have`, and `linter.unusedSectionVars` silenced at
`defectCoeff_{two,three,four}` only. C: `if_pos`/`if_neg` → `ite_eq_left`/`ite_eq_right`, an `rfl` equation in the three
`summable_*Term` bounds (v4.34 builds the `Decidable` instance from `shiftPair p`), and
`(summable_nat_add_iff N₀).mpr hsum` needing the explicit `f` (a v4.34 higher-order-unification
regression, not a cap problem). D: `convert` already closing one goal, `if_pos`/`if_neg` →
`ite_eq_left`/`ite_eq_right`, and seven `haveI`/`letI` respelled `have`/`let` for
`linter.style.haveILetI`. All are body-level and recorded in the modules' headers; the two
linter/`mpr` classes are now rows of
[../TOPIC-mathlib-drift.md](../TOPIC-mathlib-drift.md).

**A's only port delta** (recorded in its header): `push_cast at ih` at pin `:368`, `:380`, `:722`, `:735`
is a no-op under v4.34 and trips `linter.unusedTactic`, so it is dropped at those four sites; the
following `linear_combination ih` still closes. Nothing else in the pin's 1,246 lines moved.

## 5. What this set does not do

* It does not touch `TateCurve.point_mul_eq_add_of_norm_{le,eq}_one` (the column of §0): no `XMult*`
  module, no ks17 pack, no EDS engine.
* It does not port `Def_HeckeGalois_EichlerShimura` (the `eigenIdeal`/`EichlerShimuraData` surface);
  `JZeroTateModule` needs only its `HeckeAlg` abbreviation, which the port already has in
  `ModularCurve/Defs/HeckeModule.lean`.
* It leaves two **stale comment claims** in place, deliberately: `ModularCurve/XH/Operators.lean` and
  `ModularCurve/XH/FunctionField.lean` still say the `TateModule` definition layer "is absent from the
  port" / "which the port does not carry". The layer is now `Elliptic/TateModule.lean` (SET-AF124), so
  the justification in those two headers is out of date — but the rows they defer (`tateGenOpH`,
  `tateGaloisRep`, `tateEnd`, `JHC`) really are still unported, and editing the two headers would
  rebuild the whole `XH` cascade for a comment. Refresh the sentence when those modules are next opened
  for a reason of their own.
* It does not port the ray-class definition waves (that AF112 entry was deleted: another column owns
  the ray-class theorems).

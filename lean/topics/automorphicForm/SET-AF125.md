# SET-AF125 — the cut of a cusp constituent: its Casimir's reality, its `su(2)`-strings, and its `rightConv` decomposition

**Status: landed (2026-12-01) — five orders, eight rows, every gate green.** The next set of the AF
column in the D–S cone, scoped per
[../deligneSerre/TOPIC-scoping-a-ds-set.md](../deligneSerre/TOPIC-scoping-a-ds-set.md) with
`--include-leaves`. SET-AF123 left the `CuspidalConstituent` block ready; this set takes **six of its
rows (2,069 silo)** plus the one 14-line row that SET-AF124's defect-line layer unblocked, in four
orders over three new modules and three insertions.

| # | order | rows | silo | net new | module |
|---|---|---:|---:|---:|---|
| K | the Casimir's reality and non-negativity on the cut | 2 | 908 | ~650 | `AutomorphicForm/Adelic/Cusp/CasimirReality.lean` (new) |
| L | a cut vector is a sum of `su(2)`-string highest weights | 1 | 458 | ~400 | `Cusp/CutSu2StringDecomposition.lean` (new) |
| M | a cut vector is a sum of `rightConv` translates | 1 | 607 | ~550 | `Cusp/CutRightConvDecomposition.lean` (new) |
| N | the three small rows | 3 | 110 | ~60 | insertions into `Cusp/CasimirEigenvalue.lean`, `Cusp/ConstituentDetermination.lean`, `TateCurve/QShift.lean` |
| P | the `∃`-form of the cyclic-quotient root dictionary | 1 | 292 | ~290 | insertion into `ModularCurve/ModularPolynomialCyclicQuotient.lean` |
| **total** | | **8** | **2,471** | **~2,040** | 3 new + 4 insertions |

## 0. The read

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json > build/shelf25.json
python3 frontier.py --ds --ready --include-leaves --selfcheck
```

| figure | value |
|---|---:|
| `needed [F terminal]` | **115 / 57,677** |
| frontier (union) | 2,330 / 1,075,353 |
| F inside the cone | 1,975 / 920,796 |
| ready rows, all namespaces | **9 / 2,115** |
| leaves, all namespaces | **4 / 1,635** |
| withheld by the FR-0044 guard | 6 / 1,970 |
| cone / avoided | 2,103 / 982,173 · **140 / 74,620** |
| `needed_literal` | 128 / 61,377 |

This is SET-AF123's and SET-AF124's post-landing read: AF123 removed 3,539 silo of the
`CuspidalConstituent` block (`needed` 127 / 62,092 → 115 / 57,677 with AF124's 4,166), and AF124
closed the two AF112 definition gates, which is why `TateCurve.lineCoeff_eq_zero` and
`ModularCurve.rep_tateModule_jOne_comm` are gone from the shelf and `TateCurve.defectCoeff_eq_zero`
appeared on it (it is AF124's consumer).

`--selfcheck` reads **INCONSISTENT**, with **21** `source node not covered by the name scan` lines: the
MD-005 phi-family inventory (`ModularCurve.PhiGen.*`, `exists_phiIrreducible*`, `phiIrreducible_all`,
`isInftySide_cuspInftyBar`), MD-007, `M4aTorus.completedRayL_fe`, `ModularCurve.JOne.degeneracyPullbackInputs`,
`ModularCurve.FullLevel.laurentBaseChange_gamma0_le_fieldBar` and
`AlgebraicCurve.Annulus.abv_evalAt_le_max_of_isAttached_both_ends`. They are the standing marker set —
no row this set cuts is touched by them (the phi family is the deferred modular-polynomial column).
The figure above is the **uncorrected** read; the corrected read (`--unport` on the MD-005 six plus
`ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1`) is not re-run here, because none of the
newly hidden rows is in this set's subject.

**The ready shelf, quoted whole** (`prem` = graph premises, `lev` = cone/project leverage):

| row (prefixes dropped) | silo | prem | lev | disposition |
|---|---:|---:|---|---|
| `CuspidalConstituent.exists_eq_sum_rightConv_eq_smul_of_mem_isotypicCuspSubmodule_inf_archCutSubmodule` | 607 | 19 | 1 / 2 | **M** |
| `CuspidalConstituent.exists_eq_sum_su2String_highestWeight_of_mem_cut_of_isComplex` | 458 | 7 | 2 / 2 | **L** |
| `CuspidalConstituent.casimir_im_eq_zero_and_nonneg_and_lower_ne_zero_of_mem_cut_ofChar_of_forall_isReal` | 454 | 9 | 1 / 1 | **K** |
| `CuspidalConstituent.casimir_im_eq_zero_and_nonneg_and_lower_ne_zero_of_mem_cut_of_forall_hasArchCharacterAt` | 454 | 9 | 1 / 1 | **K** |
| `WeierstrassCurve.exists_equiv_addSubgroup_isAddCyclic_isRoot_modularPolynomial_of_transcendental_j` | 292 | 4 | 2 / 3 | **not cut** (§3) |
| `AutomorphicForm.exists_finset_isCuspConstituent_le_iSup_of_cuspConstituentMeets` | 52 | 1 | 1 / 4 | **N** |
| `CuspidalConstituent.exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent` | 44 | 2 | 2 / 11 | **N** |
| `ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` | 36 | 2 | 1 / 3 | **not cut** (§3, false ready) |
| `TateCurve.defectCoeff_eq_zero` | 14 | 1 | 1 / 1 | **N** |

`leaves_rank` (its own block, all four non-AF): `NumberField.exists_continuousOn_exp_eq_rayClassLSeries`
(684), `TateCurve.point_mul_eq_add_of_norm_le_one` (471), `TateCurve.point_mul_eq_add_of_norm_eq_one`
(247), `NumberField.ncard_primesOver_eq_finrank_of_isCyclotomicExtension_of_absNorm_modEq_one` (233).
The two `point_mul` leaves are the column CARRY-FORWARD re-priced after SET-AF124; the ray-class leaf
belongs to that column; the fourth needs `Def_LanglandsTunnell_NormClass` (a definition wave).

Withheld (6 / 1,970) is the pruned complex-analytic subject, unchanged.

**Silo is not content.** 2,179 raw → **~1,662 net new** (`port_plan`: 2,083 raw over the six `S_`
files, 112 lines already in the port as 261 substitutions, 107 removable duplicate lines, 104 of them
the engine the two `casimir_*` variants share). The definition layer is **fully ported**:
`--with-defs` lists ten pin `Def_*` modules (`ArchDerivCasimir{,Complex}`, `ArchWeightCharTransport`,
`CuspidalConstituent`, `ProductionPinsGeneral`, `WhittakerCoefficient`, `AdelicTraceFin`,
`TateGlobalZeta`, `TateCurve_Defect`, `CuspidalSpectrumCarrier`) and every premise declaration is
already in the port, so this set has **no definition work** — the first AF set in a while that can say
so.

## 1. The stories

### K — the Casimir's reality and non-negativity on the cut (908 silo, ~650 net)

Two variants of one statement: for a vector of a cusp constituent's cut, the archimedean Casimir
eigenvalue is real, non-negative, and its constant part is non-zero. The `_of_forall_isReal` variant
assumes reality at every archimedean place, the `_of_forall_hasArchCharacterAt` variant a character;
the two `S_` files share **104 lines** (the Petersson-integral engine:
`setIntegral_norm_sq_ne_zero`, `left_invariant_and_continuous_of_mem_cuspKFiniteSubmodule`,
`peterssonIntegral_zero_eq`, the four `setIntegral_mul_conj_*`), which is why they are one order and
one module. This is the semiboundedness that makes the cut's Casimir block a spectral object; it
consumes AF123's `CutDerivBounds` (the derivative bound), `CutWeightIterate` (the raise/lower lattice),
`ArchCasimir`, `Petersson{SelfPairing,SkewAdjunction}` and `Siegel/SlabVolume`.

### L — a cut vector is a sum of `su(2)`-string highest weights (458 silo)

Every complex-archimedean vector of `isotypicCuspSubmodule ⊓ archCutSubmodule` is a finite sum of
highest-weight vectors of the archimedean `su(2)`-strings. The engine is `Su2Strings` +
`ArchRotCoordinate` + `ArchTypeSpan` with AF123's `CutDerivBounds`/`CutArchDerivatives`; it is the
decomposition the Casimir's spectral theory on the cut reads off, and the companion of K.

### M — a cut vector is a sum of `rightConv` translates (607 silo)

`rightConv` acts on the cut as a compact self-adjoint operator; its eigenspaces span, so every vector
of the cut is a finite sum of `rightConv` translates. 19 premises over 13 port modules
(`ConstituentRightConv`, `SpectrumEigenspaceDecomposition`, `IrreducibleSpine`,
`CentreCutVanishing`, `ConstituentCutFiniteness`, `ConstituentDetermination`, …): the most
glue-heavy row of the set, hence its own order.

### N — the three small rows (~110 silo, ~60 net)

* `CuspidalConstituent.exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent`
  (44, 1 public declaration) — the **glue** of AF123's two `exists_forall_isArchSmoothAt_…` rows
  (`_of_forall_isReal`, `_of_exists_isComplex`): its proof is the case split. Home: the module that
  holds them, `Cusp/CasimirEigenvalue.lean`.
* `exists_finset_isCuspConstituent_le_iSup_of_cuspConstituentMeets` (52, 1 public) — a constituent is
  bounded by the `iSup` of the finite set of constituents that meet it, over
  `eq_of_isCuspConstituent_of_cuspConstituentMeets_of_coversModCentre`. Home:
  `Cusp/ConstituentDetermination.lean`, whose subject it is.
* `TateCurve.defectCoeff_eq_zero` (14, 2 public + `solution`) — SET-AF124's consumer: the defect
  coefficients vanish identically, by `defectCoeff_eq_zero_of_lineCoeff_eq_zero` + the row
  `lineCoeff_eq_zero`. Home: `TateCurve/QShift.lean`, above both.

The manager takes N (its three proofs are 3, ~15 and 3 lines).

## 2. The homes

| row | home | why |
|---|---|---|
| K ×2 | `Cusp/CasimirReality.lean` (new) | above `CutDerivBounds`, `CutWeightIterate`, `ArchCasimir`, the Petersson modules and `Siegel/SlabVolume`; no existing module is above all of them and none is the Casimir's *reality* subject |
| L | `Cusp/CutSu2StringDecomposition.lean` (new) | above `Su2Strings`, `ArchRotCoordinate`, `ArchTypeSpan`, `CutDerivBounds`; the `su(2)` decomposition is its own role |
| M | `Cusp/CutRightConvDecomposition.lean` (new) | above its 13 premise modules; `ConstituentRightConv` is below `SpectrumEigenspaceDecomposition`, which is below this row |
| N glue | `Cusp/CasimirEigenvalue.lean` (insertion) | the two rows it glues live there |
| N finset | `Cusp/ConstituentDetermination.lean` (insertion) | its own subject; the row's single premise is there |
| N Tate | `TateCurve/QShift.lean` (insertion) | the row it consumes is there (SET-AF124) |

All three insertion targets carry their own `spec-pin:` wire (6 / 4 / 3 lines), so gate 1 applies to
them unchanged.

## 3. What is not cut, and why

* **`WeierstrassCurve.exists_equiv_addSubgroup_isAddCyclic_isRoot_modularPolynomial_of_transcendental_j`
  (292) — cut as order P, after correcting the shelf's own story.** The first read of this row (and
  SET-AF112's §5 before it) called it gated: its `S_` file imports
  `Theorems/Thm_WeierstrassCurve_bijOn_cyclicQuotientJ_…`, which was recorded as a false ready, and
  that row's premise `ModularCurve.phiIrreducible_all` as a 434-line unported node. Both are wrong.
  The `bijOn` row is **ported and checker-green** (`ModularCurve/ModularPolynomialCyclicQuotient.lean`,
  1 ok / 0 mismatch), its three premise rows are `twin_scan` TWIN-public
  (`cyclicQuotientJ_baseChange_map_eq_of_isAlgClosed`, `nonempty_torsionBy_addEquiv_zmod_prod_of_isAlgClosed`,
  `ModularPolynomialData_separable_map_ratFunc_of_natCast_ne_zero`), and the `phiIrreducible` block is a
  **refactored interface**, not unported mathematics
  ([../TOPIC-interface-changes.md](../TOPIC-interface-changes.md) Entry 10,
  [../../CARRY-FORWARD.md](../../CARRY-FORWARD.md) § *The `phiIrreducible` block*). So the row is a
  plain transcription against ported statements — 292 silo, 6 `private` helpers — and order P takes it,
  appended to its sibling's module.
* **`ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` (36) — false ready.** Its premise
  `ModularForm.exists_basis_gamma1_qCoeff_mem_range_ratCast` shadows; registered since SET-AF102.
* **The four leaves** and **the six withheld**: §0. None is this subject.

## 4. The orders

| order | module | proofs | pin lines |
|---|---|---:|---:|
| K | `Cusp/CasimirReality.lean` | 2 rows | 908 |
| L | `Cusp/CutSu2StringDecomposition.lean` | 1 row | 458 |
| M | `Cusp/CutRightConvDecomposition.lean` | 1 row | 607 |
| N | three insertions | 3 rows | 110 |

K, L and M touch disjoint files and have no dependency on each other; all their premises are landed,
so the three run in parallel. Work orders are `lean/tmp/af125/WO-{PREAMBLE,K,L,M}.md`.

**Set-end gates.** All seven modules built in one `flock`ed `lake build`; `#print axioms` on all eight
rows → `[propext, Classical.choice, Quot.sound]` (0 `sorryAx`); the consumer zone
`spec/SetAF125Consumer.lean` elaborates silently and composes the set's own rows with the ported layer:
(1) `TateCurve.defectCoeff_eq_zero` + the q-series dictionary ⇒ the Tate point lies on the curve with
**no** vanishing hypothesis left; (2) M's decomposition + AF123's
`mem_iSup_isCuspConstituent_of_mem_…_of_rightConv_eq_smul` summed over the finite family ⇒ every cut
vector lies in the `iSup` of the cusp constituents; (3) P's Galois-equivariant bijection ⇒ **the number
of cyclic subgroups of order `N` equals the number of roots of the fibre** at a transcendental `j`
(`Nat.card_congr` on the equiv), which is the dictionary statement in cardinality form.

## 5. Landing, as it is measured

| order | module | lines | `check_port` | axioms | build | dedup / move_dead |
|---|---|---:|---|---|---|---|
| K | `Cusp/CasimirReality.lean` | 550 (2 rows + 11 `private`) | **2 ok / 0 / 0** | clean on both rows | ✔ 11 s, silent | 0 clusters / 0 dead |
| L | `Cusp/CutSu2StringDecomposition.lean` | 474 (1 row + 7 `private`) | **1 ok / 0 / 0** | clean | ✔ 9 s, silent | 0 clusters / 0 dead |
| M | `Cusp/CutRightConvDecomposition.lean` | 727 (1 row + 18 `private`) | **1 ok / 0 / 0** | clean | ✔, silent | 0 clusters / 0 dead |
| N | `Cusp/CasimirEigenvalue.lean` (+1 row), `Cusp/ConstituentDetermination.lean` (+1), `TateCurve/QShift.lean` (+1) | +34 / +21 / +11 | **4 / 19 / 41 ok, 0 / 0 / 0** | clean on all three rows | silent | 0 / 0 |
| P | `ModularCurve/ModularPolynomialCyclicQuotient.lean` (+1 row, +208 lines) | 1,384 | **2 ok / 0 / 0** | clean (row **and** its sibling) | ✔ 17 s, silent | 0 clusters / 0 dead |

**P's engine was already in its home.** Four of the pin `S_` file's five helpers are port declarations
of the same module (`separable_fibre` = `separable_fibrePoly`, `exists_eq_of_nsmul_eq_zero`,
`natCard_torsion_of_isAlgClosed`, `nsmul_eq_zero_of_mem` = `nsmul_eq_zero_of_mem_cycSub`), and the
fifth, `mem_range_of_fixed`, is **inlined as a `have`** — the manager's ruling, on the precedent of
CARRY-FORWARD's *`P2.Artin.absNorm_coprime_of_not_dvd`* entry: one consumer, the pin's universe
polymorphism unused once the statement fixes `Ω`/`M`, so it is not a promotion candidate; if a second
consumer ever appears, lift it then. P's deltas are three: the dropped `Normal`/`Algebra.IsAlgebraic`
local instances (v4.34 supplies both — now a row of
[../TOPIC-mathlib-drift.md](../TOPIC-mathlib-drift.md)), one up-front
`IsAlgClosure.isAlgClosed` local instance, and the pin's own `change` before `rw [E.map_j]` (the pin's
step, because `baseChange` is a plain `def`).

**M's two substitutions.** Two of the pin's twenty helpers are public port copies and are imported
rather than restated (`CutWindow.window_mono_left`, `CutWindow.pos_of_coversModCentre`), so the
module has 19 declarations where the pin has 21 — FR-0274 in action. Its row body is the pin's
`BenchFS.finspec_all` verbatim; its deltas are proof-side (`setOf` → set-builder, seven Prop-valued
`haveI` → `have`, the pin's `attribute [-instance]`/`[-simp]` preamble and `[local instance] glBorel`
lines dropped because the port's narrow imports need neither). One premise is a **generalisation**:
the port's `iSup_inf_levelInvariantSubmodule_inf_archCutSubmodule_le` takes `IsCuspSubrep` where the
pin passes `IsCuspConstituent`, reached through `IsCuspConstituent.1` — no `own:` row, no delta.

**L's four substitutions.** Four of the pin's ten declarations were already public in the port and are
imported, not re-proved (`rightTranslate_one'`; the pin's
`rowIsometryInclAt₀_mul_comm_of_glArch_eq_one` = the port's
`commute_rowIsometryInclAt₀_of_mem_finiteAdelicGL2Subgroup` in `IrreducibleSpine`;
`eq_of_glArch_eq_of_glFin_eq` in `LevelCompactness`;
`rightTranslate_rowIsometryInclAt₀_mem_archCutSubmodule`), and all seven engine rows are the port's
public copies — the pin's 458 lines became 474 lines of module **including** its provenance header and
eight declarations. Its proof-side deltas (the `pins`/`lsXiMemberAt_iff` spelling instead of the pin's
`letI glBorel`, `ite_eq_left`/`eq_right`, `haveI` → `have`, and the row's `hX` referenced through
`have _ := hX` because the statement text is frozen) are in its header. The row's `hX` premise is
vacuous in the pin too — it stays, because the statement is the pin's.

**K's engine is imported, not copied — the ruling.** The pin writes a 104-line Petersson engine
(`rightTranslate_one`, `left_invariant_and_continuous_of_mem_cuspKFiniteSubmodule`,
`setIntegral_{mul_conj_self_eq,norm_sq_nonneg,mul_conj_smul,smul_mul_conj,zero_fun}`,
`peterssonIntegral_zero_eq`, `setIntegral_norm_sq_ne_zero`, plus `slab_around`) **twice**, once in each
`S_` file, and AF123's `Cusp/CasimirBounds.lean` already holds every one of them as a **public**
declaration (the complex-place twin; byte-identical where the places agree). So `CasimirReality`
imports that engine and carries no copy: the mathematics exists once in the tree, which is the port's
rule, and the order's one-line cost is that `CasimirReality` depends on `CasimirBounds`. A second
`private` transcription was offered and **declined** — the pin's duplication is not a port decision.

**K's port deltas** (recorded in its header; no drift row was needed — every premise's port signature
matched the pin's call site argument-for-argument): the pin's `core` (`:173`) and `main` (`:333`) are
written **once each** (`core_engine`, `main_engine`), the variant difference being how the vector's
archimedean character at `w` is obtained and the two membership facts of `lower y`/`raise y` — passed
as arguments; the two `cut_package`s collapse to `private structure CutData` + `cutData_mk` with two
entry points (`cutData_ofChar`, `cutData_ofHasArchCharacterAt`); pin `:141` is factored into
`hasArchCharacterAt_of_mem_ofChar`; pin `:260`'s `bnd2` is `bnd_pair`.

**N's three proofs are the pin's own**: the glue row is the two-case split of AF123's two branches
(`by_cases hreal : ∀ v, v.IsReal`, then `push Not` and `InfinitePlace.not_isReal_iff_isComplex`); the
finset row is the `Set.Subsingleton` + `Set.Finite.toFinset` + `le_iSup₂_of_le` argument; the
`TateCurve` row is three lines over `defectCoeff_eq_zero_of_lineCoeff_eq_zero` and
`lineCoeff_eq_zero` (SET-AF124). Two placement traps, both hit and fixed:

* the three rows are declared **outside** their module's namespace at the pin's fully-qualified name
  (`theorem AutomorphicForm.…` / `theorem TateCurve.…`), the shape `TateCurve/SeriesIdentities.lean`
  uses — inserted inside a `namespace` they would acquire a second prefix (Lean's `linter.dupNamespace`
  says so) and the checker's statement text would still match while the *ported* name was wrong;
* the `TateCurve` row's statement must keep the pin's *text* `defectCoeff u N = 0`, not
  `TateCurve.defectCoeff u N = 0`: the checker diffs text, so the row is written under a module-level
  `open TateCurve` (FR-0321's mirror image: a fully-qualified spelling of an *unqualified* pin
  statement is a mismatch).

Two linters were silenced at one declaration each, with the reason in the source:
`linter.unusedVariables` for the pin's unused `hN` in the finset row, and nothing else — the `push_neg`
of the pin's glue proof became `push Not` (deprecation, not a linter).

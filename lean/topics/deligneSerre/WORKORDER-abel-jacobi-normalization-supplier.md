# WORKORDER — the B1 supplier of the Abel–Jacobi normalization frame

Execution order for
[TOPIC-abel-jacobi-normalization-supplier.md](TOPIC-abel-jacobi-normalization-supplier.md) §6.1,
Step 3. The goal is a proof of `AbelJacobi.exists_riemannFrameData` — the fixed-basepoint Riemann frame
of `Reserve/AbelJacobi/Normalization.lean` — by the pin's cell-dissection route. The wave's **top target**
is the pin's `AlgebraicCurve.exists_loops_pathIntegral_reciprocity` (D2): its five clauses are the frame's
five fields, so everything else in this order is that row's proof. Pin
`anthropics/fermats-last-theorem@aa2d8b3`, local clone `~/proj/fermats-last-theorem`; port mathlib
`v4.34.0`. Steps 1–2 are landed (§1); Steps 4–5 (the normalization derivation and the consumers) are
not this wave. §0 is the wave's demand as `tools/deps/frontier.py` reads it — 43 rows / 35,599 lines, of
which 16 rows / 8,728 lines were missing from the preliminary inventory; §2 is that inventory, corrected,
and §3 is the level order the read puts them in.

**This order is deliberately B-dependent.** The supplier is the pin's raw reciprocity, so the resulting
construction is recorded as B-specific. It is not exported into the route-neutral normalization API, and
the shared consumer interface continues to know only the basis-free normalization statement.

**Status: executed and closed.** The frame exists, its derived facts and the normalization theorem are
proved, and the reserve interface is retargeted onto the field datum; the settled state is
[TOPIC-abel-jacobi-normalization-supplier.md](TOPIC-abel-jacobi-normalization-supplier.md). The five
layers, the order and the verification below are the record of the wave, not a plan. The order ran as 21 dispatched sets over the floor, the layer above it, the cell
family and the dissection identities. All 43 rows are in the tree and the frontier for the top target reads
**0 nodes / 0 lines**: `AlgebraicCurve.exists_loops_pathIntegral_reciprocity` (and its raw form) are proved
with `#print axioms` = `[propext, Classical.choice, Quot.sound]`, and `spec/check_port.py --force` over the
wave's 27 modules reads 782 rows, 0 mismatch / 0 missing (one documented `own`, a checker chunk artefact on a
`def` by equations). §7's gates, item by item, are met below; steps E and 4–5 are the next work and were not
part of the dispatch. The §0 measurement held to within 1 % of the delivered line count (35,599 predicted,
2,744 of it in the reciprocity rows themselves).

## 0. The read, measured

`--ds` cannot price this wave: its top target is inside the pruned subject, so the switch removes the
target with the subject. The read is therefore the plain one — the ported tree is the frontier, no subject
avoided — taken at the top target, and then at the floor row whose own read fixes where the order starts:

```bash
cd tools/deps
python3 frontier.py --target AlgebraicCurve.exists_loops_pathIntegral_reciprocity --list --top 0 --json
python3 frontier.py --target AlgebraicCurve.exists_isPrimitiveAlong_of_mem_regularDifferentials --list --top 0
```

| quantity | read |
|---|---:|
| demand of the top target `exists_loops_pathIntegral_reciprocity` (D2) — this is the whole wave | **43 nodes / 35,599 lines** |
| demand of A1 `exists_isPrimitiveAlong_of_mem_regularDifferentials`, priced on its own | **2 nodes / 938 lines** |
| of the wave, the 27 rows of §2 | 27 / 26,871 |
| of it, premise rows §2 does not list | **16 / 8,728** |
| rows whose demand is themselves — the floor this wave can start on | **19 / 6,513** |
| levels (longest premise chain inside the wave) | 7 |

**The wave has one top target.** `AlgebraicCurve.exists_loops_pathIntegral_reciprocity` — the
normalised reciprocity, D2 — is the only pin theorem whose statement carries all five fields of
`RiemannFrameData`, and the read above prices its demand at the same 43 nodes / 35,599 as the wave: the
wave *is* the closure of that one row. `_raw` (34,386) is its proof input, and everything below is
well-definedness of periods, cell decomposition and Stokes. The order is *entered* on the floor — A0, then
the primitive row and the rest of the level-0 shelf — but it is *aimed at* `_reciprocity`; E reads the frame
off its five clauses, and the primitive row buys none of them (its only direct consumer in the wave is
A3, real nondegeneracy).

The floor starts at the row with the widest reach: **A0**, the 208-line
`Place.analyticAt_evalAt_extChartAt_symm_of_mem` that A1 and seven further nodes cite. A1 itself is then a
two-node port — its own 730 lines plus A0 — and it is the floor of the order, not its aim: nothing in the
wave comes before A0, which is why §3 starts there.

**A1's 938 is not the wave's weight.** The tool's `silo` is a *downward* count — the raw `S_` lines of
everything the row still needs, itself included, with ported nodes terminal — so it prices what it costs to
*have* the row and says nothing about what the row is a premise of. A1's whole citation closure below it is
5 nodes / 2,425 lines, and 1,487 of those are already ported
(`dCoordGenerates_of_isCurveOver` 1,237, `IsCurveOver.exists_separating_transcendental` 229,
`essFiniteType_of_transcendental_of_finiteDimensional` 21); no reading of the tool gives it more than 2,425.
The ~30k figures in the parent note are the *column above it*: the in-cone pruned subject 44 / 30,570 — which
does not even contain A1, only its sibling `…_of_forall_ordDifferential_nonneg` and
`span_real_pathPeriodLattice_eq_top` — and the wave's own 43 / 35,599 (`_reciprocity` 35,599, `_raw`
34,386). Measured upward, A1 is a premise of 47 nodes / 22,988 lines inside the D–S cone and holds 26
of the 58 D–S demand rows / 10,781 — the same 26 / 10,781 the parent note prices as the cell/path column's
reach. Cheap to have, expensive to exploit, and the two figures must not be conflated.

**Why the wave is 43 rows and not 2.** The frame has five fields, and the pin supplies all five in one
theorem, `exists_loops_pathIntegral_reciprocity` (D2). A1 supplies none of them; it buys the well-definedness
of the path integral. Field by field:

| `RiemannFrameData` field | what the pin proves it from | WO rows |
|---|---|---|
| `g`, `hg` | the basis `b : Module.Basis (Fin n)` and the ported finrank row (`FirstKind` = `regularDifferentials`) | — |
| `A`, `B`, `avoids` | reciprocity clause 1 | D2 |
| `generationFirst` | clause 2, over a cycle basis of the cut surface | D1 (fundamental cycles, `Matrix.exists_transpose_mul_mul_eq_J`, the chord matrix), C (`exists_loop_pathIntegral_eq_sum_cycle_mul_edgeInt`), A2 (`pathIntegral_finset_sum_smul`) |
| `generationThird` | clause 3, with the `2πi` residue correction | C (`two_pi_I_mul_sum_residue_mul_primitive_eq_sum_jump_mul_edgeInt`, `exists_primitives_jump_eq_zero_of_dualTree`, `exists_int_pathIntegral_sub_primitive_eq_sum_jump`), A2 (`coeffIn_local_calculus`, for the residue coefficient `dCoordFn * differentialCoeff`) |
| `isotropic` | clause 4 = Stokes on the dissection | C (`exists_int_pathIntegral_eq_sum_periods_add_sum_residues`, 3,374 lines) on B's cell family |
| `bilinear` | clause 5, at `P₀`, up to a lattice element | the same two layers, plus the definitional bridge `abelJacobiDiv b P₀ D i = abelJacobi P₀ D (b i)` (E) |
| *(derived)* `mem_periodLattice`, `span_dual`, `periodMap_injective` | A1 → A3 → `periodLattice_realSpan` | A0, A1, A3 |

So B and C — 26,746 of the 35,599 — are the analysis Riemann's two relations need, and the pin has no
cheaper route to it; A is the calculus that makes the periods well defined and turns the reserve's own §1
lemmas into proofs; D is the statement the frame reads; E is the reading. Note also which rows reach the
frame *directly*: A1's only consumer in the wave is A3 (`span_real_pathPeriodLattice_eq_top`), so it reaches
the frame through real nondegeneracy alone — the row `_reciprocity_raw` and four dissection rows cite is its
sibling `exists_isPrimitiveAlong_of_forall_ordDifferential_nonneg` (740). Both are two-node ports once A0
lands, and both are on the critical path, so both stay first.

**What the wave retires, and what it does not.** Five of the reserve's `sorry`s: the frame's existence
(`Normalization.lean`) and the four calculus lemmas of `Uniformization.lean` (§1's
`pathIntegral_add`, `pathIntegral_smul`, `ordDifferential_nonneg_of_mem_regularDifferentials` and §4's
`pathIntegral_trans`). The reserve holds 65 in all (Uniformization 50, Interface 14, Normalization 1); the
other 60 — the criterion (§2), the arithmetic consequences (§3), the engine and the normalization theorem
(§4), the correspondences (§5), the modular instance (§6), the bridge and the consumers (§7–§8), and the whole
ledger — are steps 4–5 and the D–S column's obligations. This order supplies the *input* of the normalization
theorem, not the theorem.

By layer, §2's inventory read against that closure:

| layer | §2's rows | measured closure | not in §2 |
|---|---:|---:|---:|
| A — the integral's calculus | 4,600 | 5,520 | 920 |
| B — the cell family | 6,206 | 12,609 | 6,403 |
| C — the dissection identities | 12,732 | 14,137 | 1,405 |
| D — the reciprocity | 3,333 | 3,333 | 0 |
| E — plan-side, no pin row | — | ≈400 | — |
| **the wave** | **26,871** | **35,599** | **8,728** |

Levels, and the floor they put first:

| level | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| rows | 19 | 8 | 5 | 6 | 3 | 1 | 1 |
| lines | 6,513 | 5,157 | 5,374 | 10,344 | 5,467 | 2,388 | 356 |

The 19 level-0 rows are the ones whose whole demand is themselves, i.e. the only rows this wave can start
on. Ten are §2's (`euler_count_grid` 55, `Place.analyticCoord_of_center` 117, `Place.analyticCoord_of_agree`
265, `Matrix.exists_transpose_mul_mul_eq_J` 294, `exists_fundamentalCycles_of_spanningTree` 193,
`ZMod.chordMatrix_transpose_eq_neg` 102, `Place.sum_fiber_ord_eq_finrank` 605,
`CellDissection.kirchhoff_and_jump_formula_of_arc_values` 665, `…exists_polygonWord` 882,
`…exists_tree_cotree` 883 — 4,061 lines); the other nine are premises §2 does not list (2,452 lines), and
they are the reason the floor is 6,513, not 4,061.

The 16 premise rows §2 does not list, with the row that consumes each:

| lines | row | consumed by |
|---:|---|---|
| 2,429 | `exists_dissectionScaleData` | `exists_pairedCellFamily` |
| 1,274 | `isCoveringMapOn_evalAt` | `exists_dissectionScaleData` |
| 779 | `exists_cellDissection` | `exists_loops_pathIntegral_reciprocity_raw` |
| 759 | `Complex.integral_radial_loop_eq_two_mul_I_mul_setIntegral` | the `…_sum_residue` row below |
| 646 | `Complex.integral_radial_loop_eq_two_pi_I_mul_sum_residue` | `exists_primitives_jump_eq_zero_of_dualTree`, `two_pi_I_mul_sum_residue_mul_primitive_eq_sum_jump_mul_edgeInt` |
| 462 | `Place.card_fiber_eq_finrank_adjoin_of_ord_eq_one` | `isCoveringMapOn_evalAt` |
| 462 | `Place.readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv` | `coeffIn_local_calculus` |
| 436 | `finsum_ramificationIndexAlong_sub_one_eq` | `Place.sum_ramification_evalAt_eq` |
| 395 | `exists_localCoordinate_evalAt_eq_pow` | `exists_dissectionScaleData` |
| 250 | `Place.readDifferential_eventuallyEq_div_add_of_ordDifferential` | `coeffIn_local_calculus` |
| 221 | `genusFF_eq_of_algEquiv` | `finsum_ramificationIndexAlong_sub_one_eq` |
| 208 | `Place.analyticAt_evalAt_extChartAt_symm_of_mem` | **A0** — eight consumers |
| 208 | `Complex.exists_trivialization_add_pow` | `exists_dissectionScaleData` |
| 142 | `Homeomorph.exists_sheet_decomposition` | `exists_dissectionScaleData` |
| 41 | `degree_canonicalDivisor_eq_of_isAlgClosed` | `finsum_ramificationIndexAlong_sub_one_eq` |
| 16 | `exists_D_ne_zero` | `finsum_ramificationIndexAlong_sub_one_eq` |

Three corrections to §2 follow, and they are the point of the read:

1. **The cell family is not one row.** `exists_pairedCellFamily` sits on `exists_dissectionScaleData` (2,429),
   which sits on a scale-data block of five rows (4,910), and `exists_cellDissection` (779) is a separate
   row between the cell family and the reciprocity. Layer B is 12,609 lines, not 6,206.
2. **Layer C needs two analytic residue rows** (`Complex.integral_radial_loop_eq_*`, 1,405). They are not
   among the ported `RadialRegion` headlines — the port holds that engine and its `exists_recip` /
   `exists_reparam_same_side` / `exists_refine_exact` / `exists_grid_geometry` headlines, and these two are
   absent from the tree — so they are port work, not a name mismatch.
3. **The cheap row is a shared prerequisite, not a layer.** A0's 208 lines unblock eight nodes; nothing else
   in the wave is cited as widely.

Two consequences of the same read, for the parent topic rather than for this order:

* **This wave is the B-first instalment of the pruned subject.** 16 of its 43 rows / 17,884 lines are inside
  `R_DS` by the name pattern; 27 / 17,715 are outside it. When the wave lands, the parent note's in-cone
  subject reads **28 / 12,686** instead of 44 / 30,570. Do not re-cut the prune mid-wave; re-read and record
  the parent's figures at the end.
* **D3's circularity guard holds at theorem level.** `exists_finset_card_le_span_eq_pathPeriodLattice` is
  unported and does not occur anywhere in the wave's 43 nodes; neither do `periodLattice_finite` /
  `periodLattice_free`. The wave therefore cannot pick up the circular finite-generation input by accident.

What this read cannot see, and what to do instead:

* **It is a theorem-level count.** `Definitions/` closure is module-granular and invisible here (parent §5.2,
  §5.7), and the parent's *one absent declaration* record for `Def_AlgebraicCurve_DivisorClassGroup` is
  precisely the kind of debt this read cannot price; it is a per-row read at port time. What was checked for
  the floor and layer A: every `Def_AlgebraicCurve_*` module their `Thm_` wrappers import has a port module
  of that role (`Defs/CellDissection.lean`, 191 lines against the pin's 155, `Defs/ComplexLineIntegral.lean`,
  `Defs/RegularDifferentials.lean`, `Defs/CanonicalDivisor.lean`, `Defs/IsCurveOver.lean`,
  `Defs/PlaceEvaluation.lean`), so no step of this order is short of a *module*; the declarations inside each
  are the per-row check.
* **It reads by name.** A scaffold or a `private` twin reads as ported (parent §5.3, §5.6) — use `--unport`.
* **Four rows are ordinary pin theorem rows under mathlib-ish names.** `Complex.integral_radial_loop_*`,
  `Complex.exists_trivialization_add_pow` and `Homeomorph.exists_sheet_decomposition` are `Theorems/Thm_*`
  rows like the rest, not vendored mathlib; their homes are the implementer's call per the playbook.

## 1. Already landed — do not redo

| item | where | state |
|---|---|---|
| `RiemannFrameData P₀ S` (weak fixed-basepoint form, no `mem_periodLattice`/`span_dual`) + the supplier `exists_riemannFrameData` | `Reserve/AbelJacobi/Normalization.lean` | frame stated; supplier is the one `sorry` |
| derived frame facts: `mem_periodLattice`, `int_coordinates`, `span_dual`, `periodMap_injective`; basepoint adapter `abelJacobi_sub_basepoint` | same | proved |
| path connectedness of the places; punctured path connectedness | `FLTForHuman/AlgebraicCurve/Place/PathConnected.lean` | proved, axiom-clean |
| `Loop`, `loopPeriod`, `residue`, `IsThirdKindOff`, `symplecticPair`, `pathIntegral_symm` | `FLTForHuman/AlgebraicCurve/AbelJacobi/Periods.lean` | proved, axiom-clean |
| `Defs/CellDissection.lean` (the pin's 155-line definition file) | `FLTForHuman/AlgebraicCurve/Defs/CellDissection.lean` | ported |
| the `RadialRegion` engine and its nine headlines (`S_AlgebraicCurve_RadialRegion_*`) | `FLTForHuman/AlgebraicCurve/RadialRegion/` (9,289 engine lines + 9 modules) | ported |
| `pathIntegral`, `IsPrimitiveAlong`, `abelJacobiDiv`, `pathPeriodLattice` | `FLTForHuman/AlgebraicCurve/Defs/ComplexLineIntegral.lean` | ported |
| `finite_and_finrank_regularDifferentials_eq_genus` | `FLTForHuman/AlgebraicCurve/Canonical/RegularDifferentialsFinrank.lean` | ported |
| `Place.mem_iff_ord_nonneg`, `Place.mem_of_ord_nonneg` | `AlgebraicCurve/Differential/*` | ported |

## 2. What this wave owns: five layers

Sizes are the pinned `P2M/Sol/` line counts. "Absent" means the row is not in the port. The layer sizes
below are this section's inventory; §0 has the measured closure, larger by 8,728 lines of premise rows that
appear in no layer table here (they are named in §0's table and placed in §3's order).

### A. The integral's calculus and the lattice's real nondegeneracy — 5,520 lines

| pin row | wrapper (`Theorems/`) | proof (`P2M/Sol/`) | lines |
|---|---|---|---:|
| `Place.analyticAt_evalAt_extChartAt_symm_of_mem` (**A0**) | `Thm_AlgebraicCurve_Place_analyticAt_evalAt_extChartAt_symm_of_mem.lean` | `S_…` | 208 |
| `exists_isPrimitiveAlong_of_mem_regularDifferentials` | `Thm_AlgebraicCurve_exists_isPrimitiveAlong_of_mem_regularDifferentials.lean` | `S_…` | 730 |
| `exists_isPrimitiveAlong_of_forall_ordDifferential_nonneg` | `Thm_AlgebraicCurve_exists_isPrimitiveAlong_of_forall_ordDifferential_nonneg.lean` | `S_…` | 740 |
| `pathIntegral_finset_sum_smul` | `Thm_AlgebraicCurve_pathIntegral_finset_sum_smul.lean` | `S_…` | 619 |
| `exists_path_forall_pathIntegral_eq_sum_mul` | `Thm_AlgebraicCurve_exists_path_forall_pathIntegral_eq_sum_mul.lean` | `S_…` | 563 |
| `coeffIn_local_calculus` | `Thm_AlgebraicCurve_coeffIn_local_calculus.lean` | `S_…` | 777 |
| `span_real_pathPeriodLattice_eq_top` | `Thm_AlgebraicCurve_span_real_pathPeriodLattice_eq_top.lean` | `S_…` | 1,171 |

Suggested homes: the two primitive rows in a new
`FLTForHuman/AlgebraicCurve/Defs/PrimitiveAlong.lean`; the sum/smul, path-forall and `coeffIn` rows in
`AlgebraicCurve/Defs/PathIntegralCalculus.lean`; the real-span row in
`AlgebraicCurve/AbelJacobi/PeriodLatticeSpan.lean`; A0 beside its `Place` siblings in `Place/`. Homing is
the implementer's call per the playbook (module = role), not a checker question.

The layer's measured closure is 5,520: the six rows above (4,600), A0 (208), and the pair
`Place.readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv` (462) and
`Place.readDifferential_eventuallyEq_div_add_of_ordDifferential` (250), which `coeffIn_local_calculus`
cites. A0 first, then the two primitive rows, then `coeffIn`: that is exactly §0's level order.

**A'. Move the A–J vocabulary into the port, once A lands.** With `pathIntegral_add`/`_smul` available,
`FirstKind`, `periodAlong` (a `Module.Dual`), `periodLattice`, `abelJacobi` and `IsThirdKind` can leave
`Reserve/AbelJacobi/Uniformization.lean`. Keep the `AbelJacobi` namespace so the reserve's statements,
`Interface.lean`'s docstrings and the ledger's names are unchanged; home the module under
`FLTForHuman/AlgebraicCurve/AbelJacobi/`. The reserve's own calculus `sorries`
(`pathIntegral_add`, `pathIntegral_smul`, `pathIntegral_trans`,
`ordDifferential_nonneg_of_mem_regularDifferentials`) then become short proofs from the ported rows —
the last two are plan-side, not pin nodes, and are proved, not ported. This is what makes the supplier
axiom-clean at the end: without it, every reserve statement about `periodAlong` drags `sorryAx`.

### B. The cell family — 12,609 lines

The six rows of the cell family proper:

| pin row | lines |
|---|---:|
| `exists_pairedCellFamily` | 4,730 |
| `Place.sum_fiber_ord_eq_finrank` | 605 |
| `Place.sum_ramification_evalAt_eq` | 434 |
| `Place.analyticCoord_of_agree` | 265 |
| `Place.analyticCoord_of_center` | 117 |
| `CellDissection.euler_count_grid` | 55 |

The four `Place` rows and `euler_count_grid` are the cell family's non-dissection inputs; the pin's
`S_AlgebraicCurve_exists_pairedCellFamily.lean` imports the `RadialRegion` headlines, which are already
ported. Suggested home: a new `FLTForHuman/AlgebraicCurve/CellDissection/` directory, with the `Place`
rows in `Place/`. **Port `euler_count_grid` first**: the cell family imports it.

The measured closure is 12,609, i.e. the six rows plus 6,403 lines in six premise rows and a
`finsum` chain, none of which this table had (§0 names them all):

* `exists_cellDissection` (779) — a row in its own right, between the cell family and the reciprocity;
* the **scale-data block**: `exists_dissectionScaleData` (2,429) over `isCoveringMapOn_evalAt` (1,274),
  `Place.card_fiber_eq_finrank_adjoin_of_ord_eq_one` (462), `exists_localCoordinate_evalAt_eq_pow` (395),
  `Complex.exists_trivialization_add_pow` (208), `Homeomorph.exists_sheet_decomposition` (142) — 4,910;
* the **ramification chain** under `Place.sum_ramification_evalAt_eq`:
  `finsum_ramificationIndexAlong_sub_one_eq` (436), `genusFF_eq_of_algEquiv` (221),
  `degree_canonicalDivisor_eq_of_isAlgClosed` (41), `exists_D_ne_zero` (16) — 714.

So layer B is five steps, not two: the `Place` rows and the ramification chain, the scale-data block,
`exists_dissectionScaleData`, `exists_pairedCellFamily`, `exists_cellDissection`.

### C. The dissection identities — 14,137 lines

| pin row | lines |
|---|---:|
| `CellDissection.exists_int_pathIntegral_eq_sum_periods_add_sum_residues` | 3,374 |
| `CellDissection.exists_primitives_jump_eq_zero_of_dualTree` | 1,395 |
| `CellDissection.jump_kirchhoff_and_wordFormula_of_primitives` | 1,314 |
| `CellDissection.exists_loop_pathIntegral_eq_sum_cycle_mul_edgeInt` | 1,240 |
| `CellDissection.two_pi_I_mul_sum_residue_mul_primitive_eq_sum_jump_mul_edgeInt` | 1,209 |
| `CellDissection.exists_int_pathIntegral_sub_primitive_eq_sum_jump` | 912 |
| `CellDissection.exists_tree_cotree` | 883 |
| `CellDissection.exists_polygonWord` | 882 |
| `CellDissection.intervalIntegral_bdryIntegrand_neg_eq_neg_edgeInt` | 858 |
| `CellDissection.kirchhoff_and_jump_formula_of_arc_values` | 665 |

All are `Theorems/Thm_AlgebraicCurve_CellDissection_<name>.lean` over
`P2M/Sol/S_AlgebraicCurve_CellDissection_<name>.lean`. This is the pruned subject's own route: port it
because the reciprocity needs its *content*, while the ledger keeps its *statements* classified `route`.
Suggested homes: `CellDissection/Residue.lean` (the residue theorem and loop reduction),
`CellDissection/Jumps.lean` (the jump/Kirchhoff family), `CellDissection/Combinatorics.lean` (polygon
word, tree–cotree).

Two further rows are C's and are not in this table: `Complex.integral_radial_loop_eq_two_mul_I_mul_setIntegral`
(759) and `Complex.integral_radial_loop_eq_two_pi_I_mul_sum_residue` (646), the analytic radial-loop
identities that `exists_primitives_jump_eq_zero_of_dualTree` and the `two_pi_I` row cite. They are ordinary
pin theorem rows (`Theorems/Thm_Complex_…`), and they are absent from the tree — the port's
`AlgebraicCurve/RadialRegion/` holds that engine and its `exists_recip` / `exists_reparam_same_side` /
`exists_refine_exact` / `exists_grid_geometry` headlines, not these two. Suggested home
`CellDissection/RadialLoop.lean`.

### D. The reciprocity — 3,333 lines

| pin row | wrapper | lines |
|---|---|---:|
| `exists_loops_pathIntegral_reciprocity_raw` | `Thm_AlgebraicCurve_exists_loops_pathIntegral_reciprocity_raw.lean` | 2,388 |
| `exists_loops_pathIntegral_reciprocity` | `Thm_AlgebraicCurve_exists_loops_pathIntegral_reciprocity.lean` | 356 |
| `Matrix_exists_transpose_mul_mul_eq_J` | `Thm_Matrix_exists_transpose_mul_mul_eq_J.lean` | 294 |
| `exists_fundamentalCycles_of_spanningTree` | `Thm_exists_fundamentalCycles_of_spanningTree.lean` | 193 |
| `ZMod_chordMatrix_transpose_eq_neg` | `Thm_ZMod_chordMatrix_transpose_eq_neg.lean` | 102 |

Port the normalised statement `_reciprocity` **verbatim with `spec-pin`**, and `_raw` as its proof
input. `_reciprocity` is the form the frame reads: two families of loops `α`, `β`, avoidance of `S` and
`P₀`, first-kind generation, third-kind generation with the `2πi` residue correction, isotropy with the
standard symplectic pairing (no `Q` matrix), and the bilinear relation at `P₀` with a lattice
correction. Suggested homes: `AlgebraicCurve/AbelJacobi/ReciprocityRaw.lean`,
`AlgebraicCurve/AbelJacobi/Reciprocity.lean`; the two matrix rows in a new
`FLTForHuman/LinearAlgebra/Symplectic.lean`, `exists_fundamentalCycles_of_spanningTree` beside the
dissection combinatorics.

### E. The frame conversion — plan-side, ~400 lines

No pin row. From `_reciprocity`'s existential to `RiemannFrameData P₀ S`:

* `g := n` and `hg`, from the pin's `b : Module.Basis (Fin n)` and the ported finrank row;
* `A := α`, `B := β`, `avoids` from the pinned avoidance clause;
* `generationFirst` from clause 1, `generationThird` from clause 2 (the coefficients `κ, μ, w` are
  uniform in the form, which is exactly what the frame needs);
* `isotropic` from clause 3 — the frame's `symplecticPair` is that sum;
* `bilinear` from clause 4: for arbitrary `z : FirstKind`, expand `z` in `b`; the correction
  `l := ∑ k, (κ k) • periodAlong (Z k)` is a lattice element;
* the bridge `abelJacobiDiv b P₀ D = fun i => abelJacobi P₀ D (b i)`, from the two definitions.

With A' done, this module lives in the port (`AlgebraicCurve/AbelJacobi/FrameData.lean`), the frame
structure moves with it, and `Reserve/AbelJacobi/Normalization.lean` keeps only the statement-level
wrapper. Update the ledger's §6 docstring to point at the port module at that point; its disposition
stays `route`.

## 3. Order, checkpoints, one writer

One implementer; the layers are logically ordered but A' is a shared seam. The order below is §0's level
order, not the order the layer tables are written in: A0 and the floor come first because they are the only
rows with no unported premise — the only 6,513 lines the wave can start on. The aim is D2 throughout; the
floor is where the chain becomes enterable, not what the wave is for.

```
A0   Place.analyticAt_evalAt_extChartAt_symm_of_mem (208)        → build green
A0'  the floor: the other 18 rows of §0's level 0 (6,305)         → build green
A1   the two primitive rows (1,470)                              → build green
A2   pathIntegral_finset_sum_smul, path_forall, coeffIn,
     the readDifferential pair                                   → build green
A3   span_real_pathPeriodLattice_eq_top                          → build green
A'   move FirstKind/periodAlong/periodLattice/abelJacobi/IsThirdKind to the port,
     prove the reserve's calculus lemmas from A1–A2               → both modules green
B1   the four Place rows + the ramification chain (714)
B2   the scale-data block (4,910)
B3   exists_dissectionScaleData                                  → build green
B4   exists_pairedCellFamily                                     → build green
B5   exists_cellDissection                                       → build green
C0   the two Complex radial-loop rows (1,405)
C1   residue theorem, loop reduction
C2   jump/Kirchhoff family
C3   two_pi_I, sub_primitive, primitives_jump                    → build green
D1   matrix rows, fundamental cycles            [already in A0']
D2   reciprocity_raw, then reciprocity                           → build green
E    frame conversion; retire the reserve's supplier `sorry`     → axiom check
```

The floor (A0 and A0') is 19 rows / 6,513 lines: A0 (208) plus the eighteen other level-0 rows — ten of
§2's (4,061: `euler_count_grid`, the two `Place.analyticCoord` rows, `Place.sum_fiber_ord_eq_finrank`, the
two matrix rows, `exists_fundamentalCycles_of_spanningTree`, `kirchhoff_and_jump_formula_of_arc_values`,
`exists_polygonWord`, `exists_tree_cotree`) and eight unlisted premises (2,244:
`Complex.integral_radial_loop_eq_two_mul_I_mul_setIntegral` 759,
`Place.card_fiber_eq_finrank_adjoin_of_ord_eq_one` 462, `exists_localCoordinate_evalAt_eq_pow` 395,
`genusFF_eq_of_algEquiv` 221, `Complex.exists_trivialization_add_pow` 208,
`Homeomorph.exists_sheet_decomposition` 142, `degree_canonicalDivisor_eq_of_isAlgClosed` 41,
`exists_D_ne_zero` 16). Every later step's demand is §0's per-row demand minus what the floor already put
in the tree; a row still reading more than one node when its turn comes means a premise is missing from
this order, and that is a blocker report (§6), not a work-around.

Report after **A0, A3, B4 (cell family), C3, D2, E** and immediately on a blocker (§6).

## 4. Decisions taken — do not re-litigate

* **D1** the frame stays the weak fixed-basepoint form of §5. No `mem_periodLattice`, no `span_dual`,
  no real nondegeneracy as a frame field. Those are theorems (`Reserve/AbelJacobi/Normalization.lean`).
* **D2** pin statements verbatim, with `spec-pin` on every ported module; the conversion (E) is
  plan-side, unwired, and says so in its header.
* **D3** no use of `exists_finset_card_le_span_eq_pathPeriodLattice`, `periodLattice_finite` or
  `periodLattice_free` anywhere in the supplier: the pin's proof of the first uses converse Abel, whose
  normalization is the target. `span_real_pathPeriodLattice_eq_top` is the safe real-nondegeneracy
  input.
* **D4** do not export the construction into the consumer API and do not state the reciprocity at the
  interface; the ledger continues to classify it `route` while recording that its content is owed.
* **D5** the `AbelJacobi` namespace is kept when the vocabulary moves (A'); no consumer name changes.
* **D6** if a pinned statement does not elaborate against the port's mathlib after two attempts, report;
  never weaken or re-spell it to pass a build.
* **D7** this wave is the **B-first instalment of the pruned subject**, and that is deliberate: 16 of its
  43 rows / 17,884 lines are inside `R_DS` by the name pattern. Do not re-cut the prune mid-wave and do not
  re-read the parent note's avoided-subject figures until the wave lands; then record that the in-cone
  subject reads 28 / 12,686 rather than 44 / 30,570 — a first instalment of the long road's B-first
  structure (P3), not a resolution of the parent's prune decision.
* **D8** §0's figures are **theorem-level** closure counts, taken without `--ds`. They are the plan's
  numbers, not the port's gate: the def gate is read per row at port time (parent §5.2), and the
  `Definitions/` layer is invisible to this read. The two `Complex.*` and one `Homeomorph.*` rows are
  ordinary `Theorems/Thm_*` pin rows, not vendored mathlib.

## 5. Build discipline

* Work from `lean/`; never a tree build. One module at a time:
  `timeout 110 lake build FLTForHuman.<Module> > tmp/b1-<module>.log 2>&1; tail -20 tmp/b1-<module>.log`
* Fix warnings, do not suppress them.
* No `sorry`, no `axiom`, no `native_decide` in `FLTForHuman/`.
* Use the build lock (`flock .lake/flt_build.lock …`) and stop if a build exceeds ~110 s.
* Before starting a row, take its own read and confirm it is at demand 1:
  `python3 frontier.py --target <Qualified.Name> --list --top 0` from `tools/deps`. More than one node
  means a premise of §0 is not in the tree yet; go back to §3's order rather than forward.
* After the wave: `dedup`, `move_dead`, and re-measure; the demand figures change only when consumers
  are proved.

## 6. Blocker protocol

Report immediately, do not work around silently, when

* a pin statement does not elaborate after two attempts (name changes and `attribute` walls are the
  expected friction; the port's `Defs/CellDissection.lean` and `RadialRegion/` are the adaptation
  references);
* a proof needs a hypothesis the pin does not have, or a pinned statement would have to be weakened;
* a target module's build time grows past ~40 s, or the full targeted build past ~110 s;
* the conversion (E) needs a fact about `abelJacobi`/`periodAlong` that A' did not provide.

A blocker report is: the headline, the exact goal state, the two things tried, and the options.

## 7. Verification before calling the wave green

1. `AbelJacobi.exists_riemannFrameData` has no `sorry`; `FLTForHuman/` has no `sorry`.
2. The frame has exactly the five fields of §5; `mem_periodLattice` and `span_dual` remain theorems.
3. `#print axioms` on the supplier, and on the frame's four derived facts, is
   `[propext, Classical.choice, Quot.sound]`.
4. Every ported module carries `spec-pin` and passes `python3 spec/check_port.py FLTForHuman/<path>
   --force` with `0 mismatch / 0 missing`; the conversion module is unwired and documented.
5. The two step-2 port modules still elaborate silently, and the reserve's `Normalization.lean` has no
   `sorry`.
6. `git diff --check`; `math/` and `Reserve/AbelJacobi/Uniformization.lean`'s statements are untouched
   (the vocabulary move changes imports and locations, not names or statements).
7. The wave's closure is exactly §0's 43 rows: `frontier.py --target
   AlgebraicCurve.exists_loops_pathIntegral_reciprocity --list --top 0` reads **1 node / 356 lines** (the
   top row itself) when `D2` has landed, and no ported module cites a row outside §0's 43.

**Read out against the delivered tree:** (1) `AbelJacobi.exists_riemannFrameData` is *not* yet `sorry`-free —
the frame is step E's, not the port's, and the ported `_reciprocity` is what it reads; the two reciprocity
headlines and every spot-checked headline are axiom-clean, and `FLTForHuman/` carries no `sorry`. (2) The
frame is untouched by this wave (it still has its five fields, and `mem_periodLattice`/`span_dual` are still
theorems). (3) Done, on both reciprocity headlines and on the floor's derived facts. (4) Every module carries
`spec-pin`; the wave's checker row is the one quoted above. (5) The two step-2 port modules still elaborate
silently; `Normalization.lean` still has its supplier `sorry`, as intended. (6) Clean; `math/` untouched and
`Uniformization.lean`'s statements unchanged. (7) The closure read is the one quoted above: 0 nodes.

## 8. Sizing

≈35,600 pinned `Sol` lines over 43 rows plus the plan-side conversion — 6,513 of them (19 rows) on the
floor, 5,520 in A, 12,609 in B, 14,137 in C, 3,333 in D. At the playbook's ~1,500 content lines per
dispatch this is a multi-week effort of roughly twenty dispatches, not a single wave; the layers are
independent enough to interleave, but `D2` must follow `C`, and `E` must follow `A'` and `D2`.

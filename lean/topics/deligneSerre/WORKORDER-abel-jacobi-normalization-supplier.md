# WORKORDER — the B1 supplier of the Abel–Jacobi normalization frame

Execution order for
[TOPIC-abel-jacobi-normalization-supplier.md](TOPIC-abel-jacobi-normalization-supplier.md) §6.1,
Step 3. The goal is a proof of `AbelJacobi.exists_riemannFrameData` — the fixed-basepoint Riemann frame
of `Reserve/AbelJacobi/Normalization.lean` — by the pin's cell-dissection route. Pin
`anthropics/fermats-last-theorem@aa2d8b3`, local clone `~/proj/fermats-last-theorem`; port mathlib
`v4.34.0`. Steps 1–2 are landed (§1); Steps 4–5 (the normalization derivation and the consumers) are
not this wave.

**This order is deliberately B-dependent.** The supplier is the pin's raw reciprocity, so the resulting
construction is recorded as B-specific. It is not exported into the route-neutral normalization API, and
the shared consumer interface continues to know only the basis-free normalization statement.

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

Sizes are the pinned `P2M/Sol/` line counts. "Absent" means the row is not in the port.

### A. The integral's calculus and the lattice's real nondegeneracy — 4,600 lines

| pin row | wrapper (`Theorems/`) | proof (`P2M/Sol/`) | lines |
|---|---|---|---:|
| `exists_isPrimitiveAlong_of_mem_regularDifferentials` | `Thm_AlgebraicCurve_exists_isPrimitiveAlong_of_mem_regularDifferentials.lean` | `S_…` | 730 |
| `exists_isPrimitiveAlong_of_forall_ordDifferential_nonneg` | `Thm_AlgebraicCurve_exists_isPrimitiveAlong_of_forall_ordDifferential_nonneg.lean` | `S_…` | 740 |
| `pathIntegral_finset_sum_smul` | `Thm_AlgebraicCurve_pathIntegral_finset_sum_smul.lean` | `S_…` | 619 |
| `exists_path_forall_pathIntegral_eq_sum_mul` | `Thm_AlgebraicCurve_exists_path_forall_pathIntegral_eq_sum_mul.lean` | `S_…` | 563 |
| `coeffIn_local_calculus` | `Thm_AlgebraicCurve_coeffIn_local_calculus.lean` | `S_…` | 777 |
| `span_real_pathPeriodLattice_eq_top` | `Thm_AlgebraicCurve_span_real_pathPeriodLattice_eq_top.lean` | `S_…` | 1,171 |

Suggested homes: the two primitive rows in a new
`FLTForHuman/AlgebraicCurve/Defs/PrimitiveAlong.lean`; the sum/smul, path-forall and `coeffIn` rows in
`AlgebraicCurve/Defs/PathIntegralCalculus.lean`; the real-span row in
`AlgebraicCurve/AbelJacobi/PeriodLatticeSpan.lean`. Homing is the implementer's call per the playbook
(module = role), not a checker question.

**A'. Move the A–J vocabulary into the port, once A lands.** With `pathIntegral_add`/`_smul` available,
`FirstKind`, `periodAlong` (a `Module.Dual`), `periodLattice`, `abelJacobi` and `IsThirdKind` can leave
`Reserve/AbelJacobi/Uniformization.lean`. Keep the `AbelJacobi` namespace so the reserve's statements,
`Interface.lean`'s docstrings and the ledger's names are unchanged; home the module under
`FLTForHuman/AlgebraicCurve/AbelJacobi/`. The reserve's own calculus `sorries`
(`pathIntegral_add`, `pathIntegral_smul`, `pathIntegral_trans`,
`ordDifferential_nonneg_of_mem_regularDifferentials`) then become short proofs from the ported rows —
the last two are plan-side, not pin nodes, and are proved, not ported. This is what makes the supplier
axiom-clean at the end: without it, every reserve statement about `periodAlong` drags `sorryAx`.

### B. The cell family — 6,206 lines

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

### C. The dissection identities — 12,732 lines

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

One implementer; the layers are logically ordered but A' is a shared seam:

```
A1  primitive existence (two rows)                              → build green
A2  pathIntegral_finset_sum_smul, path_forall, coeffIn          → build green
A3  span_real_pathPeriodLattice_eq_top                          → build green
A'  move FirstKind/periodAlong/periodLattice/abelJacobi/IsThirdKind to the port,
    prove the reserve's calculus lemmas from A1–A2               → both modules green
B0  euler_count_grid + the four Place rows
B1  exists_pairedCellFamily                                     → build green
C1  residue theorem, loop reduction
C2  jump/Kirchhoff family
C3  polygon word, tree–cotree                                   → build green
D1  matrix rows, fundamental cycles
D2  reciprocity_raw, then reciprocity                           → build green
E   frame conversion; retire the reserve's supplier `sorry`     → axiom check
```

Report after **A3, B1, C3, D2, E** and immediately on a blocker (§6).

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

## 5. Build discipline

* Work from `lean/`; never a tree build. One module at a time:
  `timeout 110 lake build FLTForHuman.<Module> > tmp/b1-<module>.log 2>&1; tail -20 tmp/b1-<module>.log`
* Fix warnings, do not suppress them.
* No `sorry`, no `axiom`, no `native_decide` in `FLTForHuman/`.
* Use the build lock (`flock .lake/flt_build.lock …`) and stop if a build exceeds ~110 s.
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

## 8. Sizing

≈27,000 pinned `Sol` lines plus the plan-side conversion. At the playbook's ~1,500 content lines per
dispatch this is a multi-week effort of roughly a dozen dispatches, not a single wave; the layers are
independent enough to interleave, but `D2` must follow `C`, and `E` must follow `A'` and `D2`.

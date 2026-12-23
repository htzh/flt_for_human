# Rebuilt Hecke layer — cellPair adjoint route: findings, assets, and gaps

**Status: Phase 1 landed (the five commutation seals moved to `Hecke/HeckeCommute.lean`); Phase 2 landed in `RiemannSurface/CellFunctoriality.lean`; Phase 3 wiring/retirement landed (2026-12-21 follow-up; see §6.5).**
**Parent:** [TOPIC-rebuild-1-alg-correspondence.md](TOPIC-rebuild-1-alg-correspondence.md).
**Related decoupling note:** [TOPIC-period-comparison-decoupling.md](TOPIC-period-comparison-decoupling.md).

This note records what is actually available for replacing the
`PrimitiveFormBasis`-based Hermitian form in
`FLTForHuman/ModularCurve/BridgeHermitian.lean` by
`RiemannSurface.cellPair`, and where the pointed route has genuine gaps.
It also inventories the relevant clean assets and the current import-leak
paths.

## 0. Executive summary

1. `CellHermitianPairing.lean` and `CellRiemannBilinear.lean` already prove
   the five Hermitian-form properties of `cellPair` and the fixed-dissection
   Riemann bilinear identity.
2. They do **not** contain:
   - invariance of `cellPair` under automorphisms;
   - finite-map pullback scaling;
   - trace–pullback adjunction;
   - independence of `cellPair` from the cell dissection;
   - a transformation law for `cellPair` under finite morphisms.
3. The suggested local-sheet proof of trace–pullback adjunction uses field
   embeddings `F' → E` as if they were global automorphisms of the source
   curve. That is not true for a general finite cover; the modular α/β cover is
   not packaged as a Galois cover with deck transformations.
4. The pure period-algebra route is plausible in outline, but it needs one
   common period frame `p` with matrix `Q` satisfying **both**:
   - the `CellRiemannBilinear` formula for the chosen `cellPair`; and
   - the third-kind reciprocity relation for **all** degree-zero divisors.
   The existing reciprocity construction builds its own dissection and only
   states the third-kind relation for divisors supported in a fixed finite marked
   set. A fixed-dissection/universal-divisor version is not yet packaged.
5. There is an additional, separate import leak: even without
   `BridgeHermitian.lean`, `ModularCurveBridgeInstance.lean` currently reaches
   `PrimitiveFormBasis` and `Petersson*` through
   `PeriodDictionary → CuspFormFirstKind → CuspFormDifferentialGammaH`.
   Removing only `BridgeHermitian` therefore does not by itself clean the
   Instance cone.

## 1. Current leak paths

The current `ModularCurveBridgeInstance` cone contains:

- `FLTForHuman.ModularForms.PrimitiveFormBasis`,
- `FLTForHuman.ModularForms.NebentypusEigenbasis`,
- `FLTForHuman.ModularForms.PrimitiveFormSlash`,
- `FLTForHuman.ModularForms.PrimitiveFormLevelReduction`,
- `FLTForHuman.ModularForms.Defs.PrimitiveFormGamma1`,
- `FLTForHuman.ModularForms.Analytic.PeterssonHecke`,
- `FLTForHuman.ModularForms.Analytic.PeterssonHeckeTheorems`,
- `FLTForHuman.ModularForms.Analytic.Petersson`,
- `FLTForHuman.ModularForms.Analytic.PeterssonCoset`,
- plus Mathlib's `Petersson` module.

Two independent witnesses were found:

1. The obvious leak through
   `ModularCurveBridgeInstance → BridgeHermitian → PrimitiveFormBasis` (and
   `BridgeHermitian → Analytic.HeckeEigenvalueConj → Petersson*`).
2. The already-existing leak through
   `ModularCurveBridgeInstance → PeriodDictionary → CuspFormFirstKind →
   CuspFormDifferentialGammaH → PrimitiveFormBasis` and then
   `PrimitiveFormBasis → NebentypusEigenbasis → Analytic.HeckeEigenvalueConj →
   Petersson*`.

`PeriodLatticeComparison` inherits the second path via `PeriodDictionary`.

Consequences:

- Replacing `BridgeHermitian` alone will remove the first path but not the
  second.
- Any claim that the Instance cone is free of `PrimitiveFormBasis`/`Petersson*`
  must also address the `PeriodDictionary`/`CuspFormFirstKind`/
  `CuspFormDifferentialGammaH` chain, or accept that the decoupling is only
  partial.

Import-cone audit results measured for the relevant modules (counts are local
port modules in the transitive import closure):

| module | closure size | `PrimitiveForm*` / `NebentypusEigen*` | `Petersson` |
|---|---:|---|---|
| `RiemannSurface.CellHermitianPairing` | 503 | clean | clean |
| `RiemannSurface.CellRiemannBilinear` | 504 | clean | clean |
| `RiemannSurface.CellHodgeBijection` | 505 | clean | clean |
| `AlgebraicCurve.CellDissection.Assembly` | 424 | clean | clean |
| `AlgebraicCurve.AbelJacobi.ReciprocityRaw` | 452 | clean | clean |
| `AlgebraicCurve.AbelJacobi.Reciprocity` | 453 | clean | clean |
| `AlgebraicCurve.AbelJacobi.Frame` | 458 | clean | clean |
| `AlgebraicCurve.AbelJacobi.FrameExistence` | 461 | clean | clean |
| `AlgebraicCurve.AbelJacobi.Normalization` | 462 | clean | clean |
| `AlgebraicCurve.AbelJacobi.CorrespondenceVec` | 579 | clean | clean |
| `AlgebraicCurve.AbelJacobi.CorrespondencePeriodLattice` | 580 | clean | clean |
| `AlgebraicCurve.AbelJacobi.PeriodLatticeReal` | 458 | clean | clean |
| `AlgebraicCurve.AbelJacobi.PeriodLatticeSpan` | 328 | clean | clean |
| `AlgebraicCurve.AbelJacobi.Uniformization` | 505 | clean | clean |
| `AlgebraicCurve.AbelJacobi.JacobiInversion` | 472 | clean | clean |
| `AlgebraicCurve.AbelJacobi.ThirdKindExistence` | 229 | clean | clean |
| `AlgebraicCurve.Differential.PushPull` | 33 | clean | clean |
| `AlgebraicCurve.Place.RestrictAlongContinuity` | 307 | clean | clean |
| `ModularCurve.Period.PeriodMapHecke` | 83 | clean | clean |
| `ModularCurve.ModularCurveBridgeInterface` | 743 | clean | clean |
| `Hecke.HeckeSpectral` (before edits) | 771 | clean | clean |
| `ModularCurve.Period.PeriodDictionary` | 1072 | leaks via `CuspFormFirstKind` | leaks via `PrimitiveFormBasis` |
| `ModularCurve.Period.PeriodLatticeComparison` | 1136 | leaks via `PeriodDictionary` | leaks via `PeriodDictionary` |
| `ModularCurve.ModularCurveBridgeInstance` (before edits) | 1634 | leaks via `BridgeHermitian` (and `PeriodDictionary`) | leaks via `BridgeHermitian` (and `PeriodDictionary`) |
| `ModularCurve.Period.ModularUniformization` | 1658 | leaks | leaks |
| `ModularForms.EichlerShimura.WeightTwoCohomology` | 710 | leaks | leaks |
| `ModularForms.EichlerShimura.PeterssonPeriodPairing` | 562 | clean of `PrimitiveForm*` | has local `Petersson*` module names |
| `ModularCurve.Analytic.PeterssonBoundaryUnfolding` | 607 | clean of `PrimitiveForm*` | has local `Petersson*` module names |

The last two rows are **not** a replacement route without a further decision:
they are upper-half-plane Petersson modules and still contain `Petersson` in
their module names, even though they do not import
`PrimitiveFormBasis`/`NebentypusEigenbasis` or the legacy
`ModularForms.Analytic.Petersson*` modules.

## 2. Asset inventory

### 2.1 Cell pairing and Riesz geometry

- `lean/FLTForHuman/RiemannSurface/CellHermitianPairing.lean`
  - `cellPair` (line 143): the cell-sum Hermitian pairing.
  - `coeffIn_add_of_mem` (line 55), `coeffIn_smul_of_mem` (line 87),
    `continuousOn_coeffIn_of_mem` (line 117).
  - `cellPair_add_left` (line 188).
  - `cellPair_smul_left` (line 219).
  - `cellPair_conj_symm` (line 242).
  - `cellPair_self_nonneg` (line 290).
  - `eq_zero_of_cellPair_self_eq_zero` (line 430).
  - Final exports (line 481).
  - **Missing:** all change-of-variables / finite-map / automorphism laws.

- `lean/FLTForHuman/RiemannSurface/CellRiemannBilinear.lean`
  - `cell_area_eq_boundary_conj` (line 93): per-cell Green identity.
  - `two_mul_I_mul_cellPair_eq_sum_edgeInt_mul_conj_jump` (line 364):
    unfolding to edge integrals and jumps.
  - `edgeInt_add` (line 566), `edgeInt_smul` (line 585).
  - `period` (line 617), `period_add` (line 622), `period_smul` (line 628).
  - `two_mul_I_mul_cellPair_eq_bilinear` (line 821): the
    fixed-dissection conjugate Riemann bilinear identity.
  - `cellPair_eq_frame_pairing` (line 921).
  - Final exports (line 960).
  - **Missing:** transformation laws under automorphisms/finite maps;
    independence of the dissection; identification with a universal
    intersection form beyond the chosen dissection.

- `lean/FLTForHuman/RiemannSurface/CellHodgeBijection.lean`
  - `period_isotropy` (line 48): isotropy of the cotree period pairing.
  - `hodgePeriodMap` (line 158).
  - `hodgePeriodMap_bijective` (line 267).
  - `exists_hodgePeriodMap_bijective` (line 322).
  - **Used for:** nondegeneracy and real-linear period-map
    bijectivity; **not** for transformation laws.

### 2.2 Cell dissection machinery

- `lean/FLTForHuman/AlgebraicCurve/Defs/CellDissection.lean`
  - `RadialRegion` (line 47), `AnalyticCoord` (line 79), `Cell` (line 95),
    `CellDissection` (line 115).
  - `coeffIn` (line 170), `Cell.bdryIntegrand` (line 174),
    `CellDissection.arcOf` (line 177), `edgeInt` (line 181), `skeleton`
    (line 186).

- `lean/FLTForHuman/AlgebraicCurve/CellDissection/Assembly.lean`
  - `exists_cellDissection` (line 747).

- `lean/FLTForHuman/AlgebraicCurve/CellDissection/Combinatorics.lean`
  - `exists_tree_cotree` (line 1566).

- `lean/FLTForHuman/AlgebraicCurve/CellDissection/Residue.lean`
  - `pathIntegral_edgePath` (around line 850).
  - `exists_loop_pathIntegral_eq_sum_cycle_mul_edgeInt` (line 1146):
    realises cotree periods as loop periods of the skeleton.

- `lean/FLTForHuman/AlgebraicCurve/CellDissection/ArcValues.lean`
  - `FlowDecomp` (line 85), `zvA` (line 158).

- `lean/FLTForHuman/AlgebraicCurve/CellDissection/Jumps.lean`
  - `exists_normalised` is `private` here (line 708), so the normalisation
    construction is not directly reusable from outside the module.
  - `jump_kirchhoff_and_wordFormula_of_primitives` (around line 1410)
    and the polygon-word/jump machinery; consult the module if reconstructing
    a fixed-dissection variant.

### 2.3 Reciprocity, frames, and third-kind forms

- `lean/FLTForHuman/AlgebraicCurve/AbelJacobi/ReciprocityRaw.lean`
  - `isUnit_det_of_lattice` (line 588).
  - `wordMatrix` (line 678).
  - `bfam` (line 966), `bfam_regular` (line 972), `pathIntegral_expand`
    (around line 988).
  - `CellPeriods.i1_core` (line 1321): full frame/third-kind relation
    engine, parameterized by arbitrary dissection data.
  - `CellPeriods.i1_full` (line 1420): variant with explicit `hG2`/`hWD`.
  - `CellPeriods.i1` (around line 1500): public existence theorem with its
    own internally chosen dissection.
  - `AlgebraicCurve.exists_loops_pathIntegral_reciprocity_raw` (line 1633):
    loops, unimodular alternating `Q`, period generation, isotropy, and the
    third-kind relation for divisors supported in the given finite set `S`.
  - Note: the public existence theorem constructs its own `CellDissection`
    internally and does not expose it together with the loops/frame.

- `lean/FLTForHuman/AlgebraicCurve/AbelJacobi/Reciprocity.lean`
  - `exists_loops_pathIntegral_reciprocity` (the normalised symplectic-frame
    version).
  - Helper matrix algebra: `bilin_transfer`, `coeff_transfer`,
    `vec_invert`, `negJ_form`.

- `lean/FLTForHuman/LinearAlgebra/Symplectic.lean`
  - `Matrix.exists_transpose_mul_mul_eq_J`.
  - `SymplecticNormalFormZ.exists_basis`.

- `lean/FLTForHuman/AlgebraicCurve/AbelJacobi/Frame.lean`
  - `RiemannFrameData` (line 37): loops, first/third-kind generation,
    isotropy, bilinear relation.
  - `RiemannFrameData.mem_periodLattice` (line 69).
  - `RiemannFrameData.int_coordinates` (line 120).

- `lean/FLTForHuman/AlgebraicCurve/AbelJacobi/FrameExistence.lean`
  - `exists_riemannFrameData` (line 62).
  - `RiemannFrameData.span_dual` (line 157).
  - `RiemannFrameData.periodMap_injective` (line 193).

- `lean/FLTForHuman/AlgebraicCurve/AbelJacobi/Periods.lean`
  - `Loop`, `loopPeriod`, `residue`, `IsThirdKindOff`.
  - `symplecticPair` (line 54).

- `lean/FLTForHuman/AlgebraicCurve/AbelJacobi/Normalization.lean`
  - `frameDual` (around line 260).
  - `exists_firstKind_periodDifference` (`private`, line 412).
  - `exists_regular_sub_period_mem_two_pi_I_mul` (line 470).
  - The normalization step for a third-kind form whose Abel–Jacobi value is a
    period.

- `lean/FLTForHuman/AlgebraicCurve/AbelJacobi/ThirdKindExistence.lean`
  - `AlgebraicCurve.exists_ordDifferential_ge_neg_one_and_evalAt_eq_of_degree_eq_zero`
    (line 488): existence of a third-kind form with prescribed divisor.

### 2.4 Period lattice, Abel–Jacobi, and correspondences

- `lean/FLTForHuman/AlgebraicCurve/AbelJacobi/Surface.lean`
  - `FirstKind`, `periodAlong`, `periodLattice`, `abelJacobiPoint`,
    `abelJacobi`, `IsThirdKind` (line 195).

- `lean/FLTForHuman/AlgebraicCurve/AbelJacobi/PeriodLatticeReal.lean`
  - `firstKindBasis`.
  - `coordinatesOfBasis`.
  - `map_coordinates_periodLattice` (line 46).
  - `periodLattice_realSpan`.

- `lean/FLTForHuman/AlgebraicCurve/AbelJacobi/PeriodLatticeSpan.lean`
  - `span_real_pathPeriodLattice_eq_top` (line 671).

- `lean/FLTForHuman/AlgebraicCurve/AbelJacobi/CorrespondenceVec.lean`
  - `abelJacobiDiv_correspondence_sub_vecMul_mem_pathPeriodLattice`
    (line 216): period-lattice stability and Abel–Jacobi compatibility
    for a correspondence matrix on a basis.

- `lean/FLTForHuman/AlgebraicCurve/AbelJacobi/CorrespondencePeriodLattice.lean`
  - `Differential.correspondenceFirstKind` (line 30).
  - `periodLattice_correspondence_stable` (line 105).

- `lean/FLTForHuman/AlgebraicCurve/AbelJacobi/Uniformization.lean`
  - `nonempty_pic0_equiv_quotient_periodLattice` (line 74).

- `lean/FLTForHuman/AlgebraicCurve/AbelJacobi/JacobiInversion.lean`
  - `exists_degree_eq_zero_and_abelJacobi_sub_mem_periodLattice`
    (line 339).

- `lean/FLTForHuman/AlgebraicCurve/Defs/Correspondence.lean`
  - `Divisor.pullbackAlong` (line 129), `Divisor.pushforwardAlong`
    (line 161), `Divisor.correspondence` (line 199),
    `Pic0.correspondence` (line 245), `Place.restrictAlong`.

### 2.5 Differential pullback/trace and automorphism actions

- `lean/FLTForHuman/AlgebraicCurve/Differential/PushPull.lean`
  - `pullbackAlong` (line 47).
  - `traceAlong` (line 68).
  - `traceAlong_smul_pullbackAlong` (line 79).
  - `Differential.correspondence` (line 100).
  - `pullbackAlong_pullbackAlong` (around line 130).
  - `pullbackAlong_traceAlong_eq_sum_lifts` (line 212): sums over field
    embeddings into an algebraic closure, **not** deck automorphisms.

- `lean/FLTForHuman/AlgebraicCurve/Defs/SemilinearAut.lean`
  - `SemilinearAut`, `ofAlgAut`, action on `Place K F`, `ord_smul`,
    `deg_smul`.

- `lean/FLTForHuman/AlgebraicCurve/Place/RestrictAlongContinuity.lean`
  - `evalAt_restrictAlong` and `Place.continuous_restrictAlong` (around
    line 144). These give continuity of the place map but not a
    `cellPair` change-of-variables theorem.

- `lean/FLTForHuman/AlgebraicCurve/Defs/Correspondence.lean`
  - `Place.restrictAlong`, `ramificationIndexAlong`, `inertiaDegAlong`,
    `Divisor.pullbackAlong_apply`, `Divisor.pushforwardAlong_single`.

### 2.6 Modular period dictionary and conjugation assets

- `lean/FLTForHuman/ModularCurve/Period/PeriodDictionary.lean`
  - `periodNormalization` (line 29).
  - `periodNormalizedEquiv` (line 43).
  - `ptPullbackCompatible_periodNormalizedEquiv` (line 100).
  - `segmentPathsProjected_periodDictionary` (line 132).
  - `latticeSurjective_periodDictionary` (line 140).
  - `pathIntegral_projectedSegment_periodDictionary` (line 149).
  - `isPrincipal_of_mem_periodLattice_of_periodDictionary` (line 161).
  - Note: currently in the forbidden cone via `CuspFormFirstKind`.

- `lean/FLTForHuman/ModularCurve/Period/PeriodLatticeComparison.lean`
  - `curveAJ` (line 46), `curveAJ_mk` (line 58), `curveAJ_bijective`
    (line 66).
  - `comparisonMap` (line 127), `comparisonMap_mk` (line 140),
    `quotient_periodSum_eq_abelJacobi_mapDomain` (line 187),
    `comparisonMap_abelJacobi` (line 247),
    `periodNormalizedEquiv_map_periodLattice_eq` (line 308).
  - Note: inherits the forbidden cone through `PeriodDictionary`.

- `lean/FLTForHuman/ModularForms/EichlerShimura/PeriodOf.lean`
  - `periodAlongOf` (line 79), `periodOf` (line 140).
  - `periodAlongOf_eq_neg_conj_periodAlongOf_J_smul` (line 132): the
    upper-half-plane complex-conjugation period law.
  - `periodOf_mem_periodLatticeOf` (line 225).

- `lean/FLTForHuman/ModularCurve/Period/PeriodSumDivisor.lean`
  - `periodSum` (line 105), `periodSum_apply` (line 110),
    `periodSum_single` (line 117).
  - `periodAlongOf_smul_sub_mem_periodLatticeOf` (line 126).
  - `periodAlongOf_sub_mem_periodLatticeOf_of_pt_eq` (line 138).
  - `periodSum_sub_mem_of_mapDomain_eq` (line 212).
  - `principalPeriodSum` (named target).
  - Note: import cone only contains `Defs.PrimitiveFormGamma1`, not
    `PrimitiveFormBasis`/`NebentypusEigenbasis`; no `Petersson*` modules.

- `lean/FLTForHuman/ModularCurve/Period/PeriodMapHecke.lean`
  - Clean small cone (83 modules).
  - `periodMapOf_gammaH_eq_heckeT_of_coe_eq_heckeU`,
    `periodMapOf_gammaH_eq_diamondRaw_of_coe_eq_slash`,
    `periodMapOf_gammaH_eq_heckeT_of_coe_eq_heckeU_add_slash`,
    `periodMapOf_gammaH_eq_comp_of_coe_eq_slash`.
  - Could be useful for period/Hecke equivariance facts, but does not supply
    a `cellPair` adjunction law.

### 2.7 Current target and legacy bridge assets

- `lean/FLTForHuman/ModularCurve/BridgeHermitian.lean`
  - Current `exists_diagonalHermitian` (line 163) builds the form from
    `PrimitiveFormBasis`.
  - Contains the current five q-expansion commutation lemmas:
    `diamondLinH_one_mul` (line 404), `diamondLinH_comm` (line 438),
    `heckeTLinH_eq_of_qExpLaw` (line 448),
    `heckeTLinH_comm_diamond` (line 479),
    `heckeTLinH_comm_heckeTLinH` (line 518).
  - Imports `PrimitiveFormBasis`, `Analytic.HeckeEigenvalueConj`,
    `Hecke.CuspFormHecke`.

- `lean/FLTForHuman/ModularCurve/ModularCurveBridgeInterface.lean`
  - `hermitianPair` and its five properties, plus
    `hermitianPair_diamond_unitary`, `hermitianPair_heckeT_adjoint`
    (around lines 244-291).
  - Five commutation fields `diamondOp_one`, `diamondOp_mul`,
    `diamondOp_comm`, `heckeT_comm_diamond`, `heckeT_comm_heckeT`
    (around lines 292-338).
  - Interface import cone is clean (743 modules).

- `lean/FLTForHuman/ModularCurve/ModularCurveBridgeInstance.lean`
  - Current hermitian wiring at lines 2082-2113.
  - Imports `BridgeHermitian`, `PeriodDictionary`,
    `PeriodLatticeComparison`, and other Instance-only modules.

- Git history asset:
  - Commit `bc5d383` contains the earlier `cellPair`-based Instance:
    `let 𝒟 := Classical.choose (AlgebraicCurve.exists_cellDissection
    (XH M H) hfg hF P₀ ∅)` and fills the five Hermitian fields from
    `cellPair_add_left`, `cellPair_smul_left`, `cellPair_conj_symm`,
    `cellPair_self_nonneg`, `eq_zero_of_cellPair_self_eq_zero`.
  - Commit `e135476` contains the cell Hodge additions
    (`CellHodgeBijection`, `CellRiemannBilinear`, and the
    `CellHermitianPairing` adjustment).
  - Commit `ab6ab9c` introduced the current `BridgeHermitian` leak and the
    Interface adjoint/commutation fields.

- `lean/FLTForHuman/Hecke/HeckeSpectral.lean`
  - Currently consumes all five commutation fields directly in the
    `HasBridge` setting, and consumes the two Hermitian fields in
    `diamondOpV_inner` and `heckeTOpV_hermitian_adjoint`.
  - Its import cone is clean before the adjunction fields are removed from the
    Interface (and if it stops importing anything that brings the legacy chain).

- `lean/FLTForHuman/Hecke/InstanceWiring.lean`
  - Wires the unconditional stability triple from the rebuilt layer; not a
    source of the Hermitian leak, but beware of cycles if touching Instance.

## 3. Detailed gaps in the pointed route

### Gap A: missing transformation theory for `cellPair`

The pointed route says the transformation properties follow from the fact that
`cellPair` is the area integral

```text
(i/2) * integral_X omega_1 wedge conj(omega_2).
```

That interpretation is mathematically correct, but it is not formalized in the
tree. There is no measure/integration on the place surface `Place ℂ F` that
would let one apply Mathlib change-of-variables directly to `cellPair`. The
existing `cellPair` is a finite sum over chart regions of a chosen
`CellDissection`; changing the dissection or pulling it back requires new
cell-level theory.

Missing theorems:

1. `cellPair` independence of the cell dissection.
2. For a `ℂ`-algebra automorphism `σ : F ≃ₐ[ℂ] F`,
   `cellPair (pb_σ ω₁) (pb_σ ω₂) = cellPair ω₁ ω₂` (or a proof via the
   period-algebra route).
3. For an integral finite map `φ : F →ₐ[ℂ] F'`,
   `cellPair_{F'} (pb_φ ω₁) (pb_φ ω₂) = deg(φ) * cellPair_F ω₁ ω₂`.
4. For an integral finite separable map `φ` and differentials on the target/source,
   trace–pullback adjunction for `cellPair`.

No module currently contains any of these.

### Gap B: the local-sheet trace proof is not valid as stated

The displayed proof

```text
<trace_f eta, omega>_X
  = (1/d) <f^* trace_f eta, f^* omega>_{X'}
  = (1/d) sum_j <sigma_j^* eta, f^* omega>_{X'}
  = <eta, f^* omega>_{X'}
```

assumes:

- the pullback scaling law (Gap A);
- that the embeddings `sigma_j` from
  `pullbackAlong_traceAlong_eq_sum_lifts` are global automorphisms of `X'`
  preserving `cellPair`.

The theorem `pullbackAlong_traceAlong_eq_sum_lifts`
(`AlgebraicCurve/Differential/PushPull.lean`, line 212) only sums over
`F' →ₐ[ℂ] E` for an algebraically closed extension field `E`; it is a
local/algebraic trace identity, not a deck-group decomposition. For a
non-Galois cover there are no global deck transformations realising these
embeddings. The modular α/β cover is not packaged as Galois, and `W_C` is only
one automorphism, not a full set of `deg` deck transformations.

So the local-sheet route needs either:

- a genuine local finite-map change-of-variables proof on the cell
  decomposition (including branch points), or
- a period/homology proof of trace–pullback adjunction.

### Gap C: common frame and universal third-kind relation for the period-algebra route

There is a viable-looking pure period-algebra pattern. Suppose one has:

- a single frame `p` that is a `ℤ`-basis of `periodLattice F`;
- a matrix `Q` such that `cellPair` has the `CellRiemannBilinear` expression in
  this frame;
- the third-kind reciprocity relation
  `p(omega)^T Q p(theta) = 2*pi*I * (AJ(D)(omega) + l_theta(omega))`
  for every holomorphic `omega` and every third-kind `theta` with degree-zero
  residue divisor `D`, with an integral period functional `l_theta`.

Then one can compare

- `p(T omega_1)^T Q p(theta)` and
- `p(omega_1)^T Q p(T^t theta)`

using `CorrespondenceVec` and the divisor correspondence dual to `T`. The
difference produces an integer matrix identity modulo periods, and the
`2*pi*I` scaling can be handled by testing on all divisor classes and using
the period lattice as a discrete subgroup/countable group. This avoids any
analytic change-of-variables.

The problems are:

1. **No fixed-dissection common-frame theorem is packaged.**
   `CellRiemannBilinear` uses the cotree frame of an arbitrary supplied
   dissection. `ReciprocityRaw.i1` constructs its own dissection internally.
   `i1_core`/`i1_full` are public and could be instantiated for a supplied
   dissection, but one must replicate the full setup (basis normalization,
   spanning tree/cotree, fundamental cycles, primitive/jump data, polygon word)
   and make the output match the exact frame/Q of `CellRiemannBilinear`.
   `CellDissection.Jumps.exists_normalised` is `private`, which adds friction
   to reusing the normalisation construction from outside.
2. **The third-kind relation is finite-support only.**
   The statement in `ReciprocityRaw`/`Frame` quantifies over divisors `D`
   supported in a fixed finite set `S` (which for the old Instance cellPair is
   `∅`), not all degree-zero divisors. The matrix argument needs all divisor
   classes modulo the period lattice. One needs either:
   - a moving/avoidance lemma producing, for each degree-zero class, a
     representative with support in the allowed set (or at least off the cell
     skeleton), or
   - a generalized reciprocity theorem whose third-kind relation holds for all
     degree-zero divisors and a frame independent of the support set.
   `exists_degree_eq_zero_and_abelJacobi_sub_mem_periodLattice` gives an
   arbitrary representative modulo the period lattice but not the required
   support/avoidance control.
3. **The no-cotree branch.**
   `exists_hodgePeriodMap_bijective` has a branch where there is no edge
   outside the tree/cotree set and the jump matrix is `0`; any common-frame
   theorem must handle both branches. In genus zero the adjunction laws should
   be trivial, but the formal case split has to be written.

### Gap D: period matrix basis and transpose-correspondence finiteness

Supporting gaps not fundamental but currently unpackaged:

- `periodLattice_correspondence_stable` proves lattice preservation
  (`Membership`), not a packaged integer matrix on a chosen cell-cotree
  `ℤ`-basis. One must extract generation plus `ℤ`-linear independence of the
  cotree periods and construct the matrix.
- For `T = trace_beta ∘ pullback_alpha` and
  `T^t = trace_alpha ∘ pullback_beta`, stability of `T^t` requires
  finiteness/integrality of both maps. `HeckeInputsHAlong` bundles finiteness
  of `alpha`; finiteness of `beta` is available from
  `ModularCurve.HeckeInputsHAll.finiteAlong_of_hom` (and
  `finrankAlong_heckeBetaHBar`), but it is not in the standard
  `HeckeInputsHAlong` accessors.
- The `2*pi*I` sign/index convention between the `CellRiemannBilinear` matrix
  and the `ReciprocityRaw` matrix must be aligned explicitly.
- Any use of `B.diffEquiv` in the Hecke adjoint law has to be matched with the
  algebraic transpose correspondence via the `W_C` exchange
  `W_C ∘ beta = alpha`, `W_C ∘ alpha = beta ∘ diamondAut`; this is algebraic and
  likely closable, but it still has to be written.

### Gap E: moving the five commutation fields out of the Interface

This is independent of the `cellPair` transformation gap, but has its own
bookkeeping:

- The five fields are part of `ModularCurveBridgeData` and are read directly by
  `Hecke/HeckeSpectral.lean`.
- To move them into `FLTForHuman/Hecke/`, one must:
  1. add `B`-parameterized theorems in `FLTForHuman/Hecke/`;
  2. remove the fields from `ModularCurveBridgeData`;
  3. remove their fills from the Instance;
  4. update `HeckeSpectral` call sites;
  5. check whether any spec/check module or external consumer expects the old
     field names.
- The proofs in the current `BridgeHermitian` use the primitive-form basis and
  the legacy commutation theorem; they must be rewritten from
  `qCoeff_heckeTLinH`, `B.diamondOp_qExpansion`, equality of cusp forms from
  all q-coefficients, and `B.diffEquiv`.
- `diamondOp_one`, `diamondOp_mul`, and `diamondOp_comm` need the q-expansion
  law for `B.diamondOp` and its composites; the current Interface field is
  `diamondOp_qExpansion` for a single operator, so the exact composite
  q-expansion lemma must be checked.

## 4. Suggested next steps

Shortest paths that do not touch the legacy proof:

1. **First decide the target scope.**
   - If the goal is *only* to remove the
     `BridgeHermitian → PrimitiveFormBasis` path, that is not sufficient for
     an Instance cone free of `PrimitiveFormBasis`, because of the
     `PeriodDictionary → CuspFormFirstKind → CuspFormDifferentialGammaH`
     path. Decide whether `CuspFormFirstKind`/`CuspFormDifferentialGammaH`
     must be decoupled in the same pass or in a separate pass.
2. **Move the five commutation fields** to `FLTForHuman/Hecke/` now; this is a
   clean, independent change and reduces the Interface.
3. **For the two adjoint laws**, choose one:
   - **Period route:** build a clean new module that, for a supplied
     `CellDissection`, packages the common frame/Q, cellPair formula,
     third-kind relation for all degree-zero divisors, and correspondence
     lattice matrices. This needs the fixed-dissection reciprocity
     generalization and a moving-support/avoidance lemma, so budget for
     real work rather than a 150-line patch.
   - **Analytic route:** prove the `cellPair` pullback scaling and
     trace–pullback adjunction as genuine finite-map change-of-variables
     theorems (and cell dissection independence), which is also substantial.
4. **Only after an axiom-free proof of the two laws is available** should
   `BridgeHermitian.lean` be replaced by the `cellPair` version and the
   Instance rewired. At that point, re-run the import-cone audit over the
   Instance and the rebuilt Layer 3 modules.

## 5. Files checked for this audit

- `FLTForHuman/ModularCurve/BridgeHermitian.lean`
- `FLTForHuman/ModularCurve/ModularCurveBridgeInterface.lean`
- `FLTForHuman/ModularCurve/ModularCurveBridgeInstance.lean`
- `FLTForHuman/RiemannSurface/CellHermitianPairing.lean`
- `FLTForHuman/RiemannSurface/CellRiemannBilinear.lean`
- `FLTForHuman/RiemannSurface/CellHodgeBijection.lean`
- `FLTForHuman/AlgebraicCurve/Defs/CellDissection.lean`
- `FLTForHuman/AlgebraicCurve/CellDissection/Assembly.lean`
- `FLTForHuman/AlgebraicCurve/CellDissection/Combinatorics.lean`
- `FLTForHuman/AlgebraicCurve/CellDissection/Residue.lean`
- `FLTForHuman/AlgebraicCurve/CellDissection/ArcValues.lean`
- `FLTForHuman/AlgebraicCurve/CellDissection/Jumps.lean`
- `FLTForHuman/AlgebraicCurve/AbelJacobi/ReciprocityRaw.lean`
- `FLTForHuman/AlgebraicCurve/AbelJacobi/Reciprocity.lean`
- `FLTForHuman/AlgebraicCurve/AbelJacobi/Frame.lean`
- `FLTForHuman/AlgebraicCurve/AbelJacobi/FrameExistence.lean`
- `FLTForHuman/AlgebraicCurve/AbelJacobi/Normalization.lean`
- `FLTForHuman/AlgebraicCurve/AbelJacobi/Periods.lean`
- `FLTForHuman/AlgebraicCurve/AbelJacobi/Surface.lean`
- `FLTForHuman/AlgebraicCurve/AbelJacobi/PeriodLatticeReal.lean`
- `FLTForHuman/AlgebraicCurve/AbelJacobi/PeriodLatticeSpan.lean`
- `FLTForHuman/AlgebraicCurve/AbelJacobi/CorrespondenceVec.lean`
- `FLTForHuman/AlgebraicCurve/AbelJacobi/CorrespondencePeriodLattice.lean`
- `FLTForHuman/AlgebraicCurve/AbelJacobi/Uniformization.lean`
- `FLTForHuman/AlgebraicCurve/AbelJacobi/JacobiInversion.lean`
- `FLTForHuman/AlgebraicCurve/AbelJacobi/ThirdKindExistence.lean`
- `FLTForHuman/AlgebraicCurve/Defs/Correspondence.lean`
- `FLTForHuman/AlgebraicCurve/Differential/PushPull.lean`
- `FLTForHuman/AlgebraicCurve/Defs/SemilinearAut.lean`
- `FLTForHuman/AlgebraicCurve/Place/RestrictAlongContinuity.lean`
- `FLTForHuman/LinearAlgebra/Symplectic.lean`
- `FLTForHuman/ModularCurve/Period/PeriodDictionary.lean`
- `FLTForHuman/ModularCurve/Period/PeriodLatticeComparison.lean`
- `FLTForHuman/ModularCurve/Period/PeriodSumDivisor.lean`
- `FLTForHuman/ModularCurve/Period/PeriodMapHecke.lean`
- `FLTForHuman/ModularCurve/Period/ModularUniformization.lean`
- `FLTForHuman/ModularForms/EichlerShimura/PeriodOf.lean`
- `FLTForHuman/ModularForms/EichlerShimura/PeterssonPeriodPairing.lean`
- `FLTForHuman/ModularCurve/Analytic/PeterssonBoundaryUnfolding.lean`
- `FLTForHuman/ModularForms/Analytic/HeckeEigenvalueConj.lean`
- `FLTForHuman/ModularForms/PrimitiveFormBasis.lean`
- `FLTForHuman/Hecke/HeckeSpectral.lean`
- `FLTForHuman/Hecke/InstanceWiring.lean`

---

## 6. Phase 1 implementation status (this session) and Phase 2/3 scoping

### 6.1 Phase 1 landed

`FLTForHuman/Hecke/HeckeCommute.lean` now contains the five sealed commutation
laws as theorems of `ModularCurve.ModularCurveBridgeData`:

- `diamondOp_eq_diamondLinH`, `diamondOp_one`, `diamondOp_mul`,
  `diamondOp_comm`;
- `heckeTLinH_eq_of_qExpLaw`, `heckeT_comm_diamond`,
  `heckeT_comm_heckeT`.

The five fields were removed from `ModularCurveBridgeData`
(`ModularCurveBridgeInterface.lean`), their fills were removed from
`ModularCurveBridgeInstance.lean`, and `HeckeSpectral.lean` now imports
`Hecke/HeckeCommute.lean`.  The existing dot-notation call sites in
`HeckeSpectral` resolve to the new theorems unchanged.  The following
single-module builds are green:

- `FLTForHuman.ModularCurve.ModularCurveBridgeInterface`;
- `FLTForHuman.Hecke.HeckeCommute`;
- `FLTForHuman.Hecke.HeckeSpectral`;
- `FLTForHuman.ModularCurve.ModularCurveBridgeInstance`.

**Hole found in the Phase 1 plan.**  The three diamond laws do follow from
`B.diamondOp_qExpansion` and equality of cusp forms from q-coefficients: compare
the slash matrices modulo `Γ_H(M)` using
`CohCarrier.slash_mapGL_eq_of_gamma0Units_eq`.  The two `T_ℓ` commutation laws
do **not** follow from only `B.diamondOp_qExpansion`, `qCoeff_heckeTLinH`, and
`eq_of_forall_qCoeff_eq` as stated in the proposal: `qCoeff_heckeTLinH` leaves
the diamond term as `qCoeff (diamond d_ℓ f)`, and slash by a `Γ₀(M)` lift
(expansion at another cusp) is not coefficientwise on the q-expansion at `∞`.
Consequently `HeckeCommute.lean` currently imports
`FLTForHuman.ModularForms.PrimitiveFormBasis` for
`CuspForm.heckeTLinH_heckeULinH_diamondLinH_comm`.  This is marked as a
temporary bridge in the module docstring, and it means the Layer 3 cone is not
yet free of `PrimitiveFormBasis`.

Clean replacement route (scoped, not yet implemented): prove
`CuspForm.heckeTLinH` commutes with `CuspForm.diamondLinH` by the double-coset
argument instead of the primitive eigenbasis.  The needed ingredients already
exist in the `GammaHHecke`/`HeckeCosetGammaH` layer:

- `Γ_H(M)` is normal in `Γ₀(M)` (`CohCarrier.GammaH_normal_in_Gamma0`);
- `T_ℓ` is the coset sum over `Γ_H(M) / Γ_HUpper(M, ℓ)` with representatives
  `beta c` (`HeckeCosetGammaH.sum_beta_eq_heckeU_add`, `beta_mul`);
- the remaining lemma is conjugation-invariance of the double coset
  `Γ_H(M) D Γ_H(M)` under `γ ∈ Γ₀(M)`, together with the induced permutation of
  the left-coset decomposition.  For `D = heckeMatrix ℓ 0` (or
  `heckeDiagMatrix ℓ`) the congruence calculation modulo `M` shows
  `γ D γ⁻¹` lands in the same `Γ_H` double coset; the formal factor through
  `Γ_H` and the coset reindexing are the ~100–200 lines still to write.

### 6.2 Phase 2: assets and genuine holes

**Step 2.1 (intrinsic chart integral) is the closest to ready.  The needed
infrastructure largely exists, but it is not wired to `CellHermitianPairing`:**

- `RiemannSurface/ChartDiskCover.lean` provides canonical coordinate disks,
  `ChartDiskCover`, `exists_chartDiskCover`, and the disk shrinking/covering
  lemmas.
- `RiemannSurface/CechDolbeaultLocal.lean` provides `SmoothCoverPartition` and
  `exists_smoothCoverPartition` on a compact complex manifold.
- `AlgebraicCurve/AbelJacobi/Surface.lean` supplies
  `CompactSpace/T2Space/IsManifold/ConnectedSpace` instances for `Place ℂ F`.
- `RiemannSurface/AnalyticSerreDuality.lean` already has
  `integral_chartTransition` (chart-transition change of variables with the
  `|det D|` weight) and the private lemma `abs_det_fderiv_complex`
  (`|det D_ℝ f| = ‖deriv f‖²`); `MeasureTheory/MoebiusIntegral.lean` uses the
  same finite-dimensional area formula.  `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`
  is available in Mathlib.
- **Status:** this paragraph is superseded by §6.4.  Step 2.1 has now landed in
  `RiemannSurface/CellFunctoriality.lean` (`intrinsicPair`,
  `continuousOn_coeffIn_chart`, `intrinsicPair_independent`).  The originally
  listed missing pieces (definition, integrability, chart/partition
  independence) are implemented there.

**Step 2.2 (`cellPair = intrinsicPair`) — this paragraph is superseded by §6.4;
it is now landed in `RiemannSurface/CellFunctoriality.lean`.**  The original
asset gap notes follow:**


- `CellDissection` gives `cover : ⋃ C, carrier = univ`,
  `interior'_subset_carrier`, and disjointness of interiors
  (`eq_of_mem_interior''`), but there is **no** theorem that `skeleton 𝒟` or
  the radial boundary `R.K \ R.Kint` has 2D Lebesgue measure zero.  The
  skeleton is a finite union of arcs `C.arc k`, each the image of a compact
  interval under a smooth boundary loop in a chart; the measure-zero proof for
  one arc and finite unions is missing.
- `cellPair` integrates over the closed radial region `R.K`; moving to the open
  cell interiors requires the boundary-null lemma plus integral additivity /
  `setIntegral_eq_of_subset...` style bookkeeping (and the chart-transition
  change of variables for the cell charts, not only `ChartDiskCover` charts).
- Therefore Step 2.2 is a genuine ~150–300 line addition (measure-zero of
  skeleton + chartwise additivity), unless one takes the intrinsic integral as
  the definition and accepts a longer equivalence proof.

**Step 2.3 (finite maps, branch points, local sheets) — superseded by §6.4; this whole step has now landed.**

- `Differential/PushPull.lean` still only gives the field-embedding sum
  `pullbackAlong_traceAlong_eq_sum_lifts`; it does **not** provide local
  analytic sheets or deck transformations.
- `AlgebraicCurve/Place/CoveringMap.lean` (`isCoveringMapOn_evalAt`) and
  `Topology/Covering/Sheet.lean` (`SheetDecomposition.sheet_decomposition`)
  are substantial assets, but `isCoveringMapOn_evalAt` is for the coordinate
  map `P ↦ evalAt P x` of a **single transcendental function** `x : F` over
  `ℂ`, not for an arbitrary finite morphism of function fields
  `Place ℂ F' → Place ℂ F`.  To use them for a general finite separable map
  `φ : F →ₐ[ℂ] F'` one must either:
  1. choose `x ∈ F` transcendental, factor the two coordinate coverings over
     `ℂ` away from branch values, and group the `Place ℂ F'` sheets over each
     local sheet of `Place ℂ F`; or
  2. prove local biholomorphic branches directly from the inverse function
     theorem / Hensel for the finite extension.  Neither is currently packaged.
- `Differential/Hurwitz.lean` has `tameDifferentDivisor` and
  `exists_finset_unramified_off`, which give finite unramified support in the
  target field `F'`; this is useful raw material, but it does not package the
  finite branch set on the base `Place ℂ F`, nor the identification
  `ramificationIndexAlong φ w > 1` with the different support, nor the excision
  argument for the branch set.
- `RiemannSurface/MeroFieldBridge.ramificationIndex_eq_one` is only for the
  identity comparison `X ↔ MeroField X`; it does not apply to a general finite
  map `φ`.
- A general chart-coefficient chain rule for differential pullback is available
  in pieces (`Place/ReadDifferential.lean`, `AbelJacobi/PrimitiveAlong.lean`),
  but it must be assembled with the local sheet maps to get the two integral
  identities (`cellPair_pullbackAlong` and `cellPair_traceAlong_left`).

Realistic scope for Step 2.3: the clean proof is several hundred lines and
needs a deliberate choice between the coordinate-covering route and a
Hensel/inverse-function local-branch route.  The proposal's "two 10-line local
integral calculations" sit on top of the unpriced local-sheet theorem.

Landed across `FiniteMapSheets.lean` and `CellFunctoriality.lean`:
matched local-sheet trivialization
(`exists_local_sheet_trivialization`, `sheet_fiberAlong_eq_image`), the local
pullback/trace coefficient identities
(`coeffIn_pullbackAlong_sheet`, `coeffIn_traceAlong_sheet`), and the global
transformation laws
(`intrinsicPair_pullbackAlong`, `intrinsicPair_traceAlong_left`,
`cellPair_pullbackAlong`, `cellPair_traceAlong_left`).  The global laws use a
countable disjointification of matched-sheet neighborhoods, finite bad-set
excision, and the local coefficient identities; the `cellPair` forms are
derived from the `intrinsicPair` forms via `cellPair_eq_intrinsicPair`.
`lake build FLTForHuman.RiemannSurface.CellFunctoriality` is green.

### 6.3 Phase 3: wiring prerequisites and retirement blockers

- The cellPair wiring in `ModularCurveBridgeInstance.lean` is mechanical for
  the five Hermitian fields (the positive-definite/sesquilinearity exports of
  `CellHermitianPairing` already suffice, and the old commit `bc5d383` contains
  the `cellPair 𝒟` shape).  `hermitianPair_diamond_unitary` follows from
  automorphism pullback scaling at degree 1.
- The `T_ℓ` adjoint law follows from trace–pullback adjunction for the witness
  `β`, pullback unitarity for the Atkin–Lehner automorphism `W`, and the
  witness relations `W∘β = α`, `W∘α = β∘diamond`.  In particular this direction
  only needs degree-1 pullback scaling (for `W` and the bottom diamond) plus
  trace–pullback adjunction for `β`; it does not need the degree scaling law
  for `α` or `β`.  The orientation is the `d_ℓ⁻¹` one already in the
  Interface.  This is a Phase 3 payoff once Step 2.3 lands.
- Retirement of `BridgeHermitian` is blocked on both:
  1. replacing the temporary `PrimitiveFormBasis` import in
     `Hecke/HeckeCommute.lean` (Phase 1 hole above);
  2. replacing the two Hermitian fields in the Instance with `cellPair`
     (requires Step 2.3).
- Even after `BridgeHermitian.lean` is deleted, the Instance cone still
  contains `PrimitiveFormBasis`/`Petersson*` through
  `PeriodDictionary → CuspFormFirstKind → CuspFormDifferentialGammaH →
  PrimitiveFormBasis` (and `PeriodLatticeComparison` via `PeriodDictionary`).
  This path is unchanged by this session.  Direct legacy importers also
  include `ModularCurve/Period/AlgHeckeCommute.lean`,
  `ModularForms/WeightTwoMultiplicityOne.lean`,
  `ModularForms/EichlerShimura/WeightTwoCohomology.lean`,
  `LanglandsTunnell/WeightOneLiftNebentypusExists.lean`; a global retirement
  needs a decision about those consumers, not just the bridge.

### 6.4 Refined Phase 2 scope: three concrete lemmas

The following is the tighter Phase 2 scope after rechecking the existing Layer 1
assets.  It supersedes the pessimistic Step 2.3 assessment in §6.2: the
covering-map route is viable, but it still has two non-free glue lemmas listed
below.

**Step 2.1 — `intrinsicPair` on `ChartDiskCover` (landed this session).**

- Generalize `CellHermitianPairing.continuousOn_coeffIn_of_mem` from a `Cell F`
  to an arbitrary chart disk / compact chart target, using `chartsRead F`.
- Define `intrinsicPair` from a `ChartDiskCover (Place ℂ F)` and a
  `SmoothCoverPartition` (`ChartDiskCover.lean`;
  `CechDolbeaultLocal.exists_smoothCoverPartition`).
- Prove chart/partition independence using
  `AnalyticSerreDuality.integral_chartTransition` and the area formula
  (`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`;
  `abs_det_fderiv_complex` is already present privately in
  `AnalyticSerreDuality.lean` and only needs exposing or reproving).
- The heavy machinery is indeed in the tree; the new work is the definition,
  integrability, and independence bookkeeping.

Landed in `FLTForHuman/RiemannSurface/CellFunctoriality.lean`:
`continuousOn_coeffIn_chart` / `continuousOn_coeffIn_chartTarget`,
`intrinsicPair`, and `intrinsicPair_independent` (chart-cover and
partition independence, proved through chart-transition change of variables).
The module imports `ChartDiskCover`, `CechDolbeaultLocal`, `AnalyticSerreDuality`,
and `BddHolo`; `FLTForHuman.RiemannSurface.CellFunctoriality` builds green.

**Step 2.2 — `cell_boundary_measure_zero` + `cellPair_eq_intrinsicPair` (landed this session).**

- A cell boundary is a finite union of chart-mapped radial arcs; each is the
  image of an interval under a C¹/Lipschitz map into `ℂ`.
- Mathlib does not directly state "a C¹ curve `ℝ → ℝ²` has 2D Lebesgue measure
  zero".  `MeasureTheory.Measure.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`
  (Jacobian.lean:556) and
  `..._of_det_fderivWithin_eq_zero` (Jacobian.lean:645) are same-dimension
  results.  The clean route is the Lipschitz/Hausdorff argument: a C¹ curve on
  a compact interval is Lipschitz; use
  `MeasureTheory.hausdorffMeasure_prod_real` (`μH[2] = volume` on `ℝ × ℝ`) and
  the Lipschitz image bound on Hausdorff measure, or the standard box cover.
- Then finite unions of arcs have measure zero; use the existing interior
  disjointness (`eq_of_mem_interior''`) and `cover` to replace each cell
  integral over the closed radial region by the open interior integral, and
  compare with `intrinsicPair` via chart-transition change of variables.
- Still a genuine new lemma cluster (~150–300 lines), but now concretely scoped
  to arcs + integral additivity.

Landed in `FLTForHuman/RiemannSurface/CellFunctoriality.lean`:
`radialRegion_boundary_measure_zero`,
`cell_boundary_measure_zero`, and
`cellPair_eq_intrinsicPair` (for an arbitrary `CellDissection 𝒟`, chart-disk
cover `ℰ`, and subordinate smooth partition `ρ`).  The comparison uses the
Hausdorff-measure argument for C¹ loop arcs, drops the cell boundary from each
closed-cell integral, inserts the intrinsic partition of unity, and transfers
the open-cell integrals to the canonical charts of `ℰ` via generalized
analytic-chart change of variables and the density transition law.  The module
builds green with no warnings.

**Step 2.3 — local sheet trivialization from the single-coordinate covering (landed all stages this session).**

The suggested route is sound and avoids rebuilding covering-space theory:

- The actual map is `Place.restrictAlong φ hφ` (not `Place.map`); it needs the
  integrality hypothesis.  The compatibility is
  `Place.evalAt_restrictAlong` and continuity is
  `Place.continuous_restrictAlong`; surjectivity is
  `Place.restrictAlong_surjective`.
- `AlgebraicCurve.isCoveringMapOn_evalAt` gives, for a transcendental
  `x : F`, a finite exceptional set `B_F ⊂ ℂ` and a covering of
  `{P // x ∈ P.toValuationSubring}` over `ℂ \ B_F`; similarly for `φ x` on
  `F'`.  It is stated over `ℂ` (on integral places), not over `ℙ¹`; poles of
  `x` and `φ x` are finite and need separate local handling or a choice of
  coordinate avoiding them.
- Over a small disk `D` avoiding both branch-value sets, `SheetDecomposition.sheet_decomposition`
  gives sheets for both coverings.  Since `evalAt (restrictAlong φ hφ ·) x = evalAt · (φ x)`,
  the `Place ℂ F'` sheets over `D` group over the `Place ℂ F` sheets; for each
  base sheet this yields `deg(φ)` local biholomorphisms `s_j`.  The degree
  count uses `AlgebraicCurve.finrankAlong_comp` and separability/unramified
  fibre cardinality.
- Remaining non-free glue:
  1. **Generic coordinate:** for a given unramified point `P` of `φ`, one must
     choose a transcendental `x` that is a local coordinate at `P` and at the
     points of `φ⁻¹(P)` / avoids the finite branch-value sets.  A packaged
     "choose `x` avoiding finitely many ramification/pole conditions" lemma is
     not currently in the tree.
  2. **Field embeddings ↔ local sheets:** `pullbackAlong_traceAlong_eq_sum_lifts`
     sums over `F' →ₐ[ℂ] E`, while the sheet construction gives analytic local
     inverses `s_j`.  Matching the finite set of embeddings to the local
     branches (on a disk avoiding branch values) is the needed algebraic–
     analytic bridge; it is not currently packaged, but it is purely local once
     the sheets are constructed.
- After those glue lemmas, the two integral identities follow from the local
  change-of-variables formula: `cellPair_pullbackAlong` gives the `deg φ`
  scaling (each sheet contributes one copy of the base integral), and
  `cellPair_traceAlong_left` gives trace–pullback adjunction (sum over sheets,
  no degree factor).

### 6.5 Phase 3 execution log (2026-12-21 follow-up)

**Step 1 — `cellPair` wiring landed.** `ModularCurveBridgeInstance.lean` now uses
`hermitianPair := RiemannSurface.cellPair 𝒟` for a chosen cell dissection `𝒟`,
with the five Hermitian properties from `CellHermitianPairing`. The unitary law is
`cellPair_pullbackAlong` at the degree-one automorphism `diamondAut d`
(`finrankAlong_algEquiv_one`); the adjoint law uses `cellPair_traceAlong_left` for
`β`, `cellPair_pullbackAlong` at the degree-one Atkin–Lehner automorphism `W⁻¹`
from the level witness, and the witness relations `W ∘ β = α` /
`W ∘ α = β ∘ diamond`. The temporary `diffEquiv_hecke_comm` input in the instance
is proved directly by the witness `coeff_identity` and `diffQExp` injectivity.
`ModularCurve/BridgeHermitian.lean` is deleted; its primitive-form basis
dependency is gone. `FLTForHuman.ModularCurve.ModularCurveBridgeInstance` builds
green with no new warnings.

**Step 2 — temporary `PrimitiveFormBasis` import removed from Layer 3.**
`Hecke/HeckeCommute.lean` no longer imports `ModularForms/PrimitiveFormBasis.lean`.
The diamond commutation law `CuspForm.heckeTLinH_comm_diamond` is proved through
the Γ₁ operator `heckeTLinOne` and its Γ₀-slash compatibility
(`heckeTLinOne_slashOfMemGamma0`); the `T_ℓ`–`T_m` law
`CuspForm.heckeTLinH_comm_heckeTLinH` follows by a `q`-coefficient comparison using
the diamond commutation law and the pairwise commutation of diamonds. Transitive
import audit: `HeckeCommute`, `HeckeSpectral`, and `PeriodLatticeStability` cones
contain no `PrimitiveFormBasis`, `Petersson*`, or `BridgeHermitian`.

**Step 3 — legacy retirement audit and cleanup.**

* `ModularCurve/Period/HeckeAbelJacobi.lean` and
  `ModularCurve/Period/AbelJacobiMapHecke.lean`: moved to
  `Reserve/HeckeRefactor/`. The last live caller of the divisor-level row,
  `ModularUniformization.exists_abelJacobiUniformization`, was rewired: the
  Hecke-independent base layer (predicates, `abelJacobi_diamond`,
  `abelJacobi_conj`, period-sum helpers) moved to
  `ModularCurve/Period/ModularUniformizationBase.lean`, which
  `Pic0Equivariance.lean` now imports instead of `ModularUniformization.lean`;
  `ModularUniformization.lean` imports `ModularUniformizationBase` and
  `Pic0Equivariance` and proves the `T_ℓ`/`U_q`/diamond clauses from
  `algebraicAbelJacobi_modularCurveBridgeData_equivariant` plus its
  identification with `abelJacobi`. Thus no `FLTForHuman` module imports
  `HeckeAbelJacobi` any more.
* `Petersson*` audit. The dead analytic chain
  `ModularCurve/Analytic/PeterssonBoundaryUnfolding.lean` →
  `ModularForms/EichlerShimura/PeterssonPeriodPairing.lean` →
  `ModularCurve/Analytic/PeterssonPairing.lean` was found: the first two modules
  were moved to `Reserve/HeckeRefactor/` and all Reserve importers retargeted.
  `ModularCurve/Analytic/PeterssonPairing.lean` deliberately stays in
  `FLTForHuman/` (the legacy checker registers it and the moved Reserve pairing
  module still imports it). `ModularForms/Analytic/Petersson{,Coset,Hecke,HeckeTheorems}.lean`
  remain live in the `HeckeEigenvalueConj`/`NormSqPow`/`PrimitiveFormBasis`/
  `LanglandsTunnell` chain; `ModularForms/EichlerShimura/Petersson.lean` and its
  only consumer `spec/ModularCurveLeavesDefConsumer.lean` were **deleted** on
  2026-12-23 (the pin lines moved to `Reserve/ModularForms/EichlerShimuraPeterssonPins.lean`;
  see `TOPIC-rebuild-3-weight-two-switch.md` §6.2); the
  `AutomorphicForm/Adelic/*Petersson*` modules are part of the live automorphic
  stack. None of these has a replacement in `Pic0Equivariance`/`HeckeSpectral`
  yet, so they are not retired.
* `WeightTwoCohomology.lean` / `WeightTwoMultiplicityOne.lean` audit: their only
  consumers are the two pinned `spec/` consumers
  (`ModularFormsSetAF70BConsumer`, `ModularFormsSetAF68BConsumer`) plus
  `WeightTwoCohomology`'s use of `WeightTwoMultiplicityOne`. The new
  `HeckeSpectral` layer proves simultaneous diagonalizability/reducedness of the
  good Hecke algebra, not the full weight-two multiplicity-one or
  Eichler–Shimura cohomology headlines, so no equivalent rewiring is available;
  both modules remain in `FLTForHuman/`.
* `spec/decl_markers.tsv` paths for the moved `PeterssonBoundaryUnfolding`
  markers and the moved `ModularUniformization` predicates/helper were updated.
  Build checks: `ModularCurveBridgeInstance`, `ModularUniformizationBase`,
  `Pic0Equivariance`, `ModularUniformization`, and the four moved
  `Reserve.HeckeRefactor.*` targets build green.

### 6.6 Follow-up (2026-12-21): transitive leak cut; weight-two gap

The second leak path recorded above is now cut:

* `ModularCurve/Period/CuspFormDifferentialGammaH.lean` no longer imports
  `ModularForms.PrimitiveFormBasis` or `ModularCurve/X1/RegularDifferentialsCuspForm`.
  Its `exists_reg_F1` now uses
  `ModularCurve.exists_coeffMap_diffQExp_x1FunctionFieldBar_eq_qExpansion`
  (`ModularCurve/QExpansionDifferentialLift.lean`) plus
  `ModularCurve.mem_regularDifferentials_x1FunctionFieldBar_of_coeffMap_diffQExp_eq_qExpansion`
  (`ModularCurve/X1/GenusBound.lean`) instead of the eigenbasis/tensor-equivalence
  argument. `CuspFormFirstKind`'s previously transitive
  `GammaHFormBasis.one_mem_strictPeriods_Gamma1` use is now the local
  `OmegaGammaHCharZeroProof.one_mem_strictPeriods`.
* `NumberTheory/ModularForms/CongruenceSubgroupLattice.lean` imported
  `ModularForms.Analytic.NormSqPow` only for
  `CuspForm.LiNormSq.Gamma_le_Gamma1`; it now imports
  `NumberTheory/ModularForms/CongruenceSubgroupOrder.lean` (plus
  `Mathlib.RingTheory.Int.Basic`) and uses `CongruenceSubgroup.Gamma_le_Gamma1`.
  This removes the independent `Petersson*` branch from every lattice importer.

Post-cut source audit: the cones of `CuspFormDifferentialGammaH`,
`CuspFormFirstKind`, `PeriodDictionary`, `PeriodLatticeComparison`, and
`ModularCurveBridgeInstance` contain zero `PrimitiveFormBasis`, `Petersson*`,
`NebentypusEigenbasis`, or `NormSq*` modules (Instance cone 844 modules). No module
became newly orphaned, so no retirement to `Reserve/HeckeRefactor/` was needed. The
full build/check record and the weight-two switch gap survey (why `HeckeSpectral`
does not yet close the pinned `WeightTwoMultiplicityOne` / `WeightTwoCohomology`
headlines) are in `TOPIC-rebuild-1-alg-correspondence.md` §9. The planned
weight-two route without `Petersson*` — including the correction to the naive
`B_q ∘ U_q` q-expansion shortcut and the one-prime/multi-prime Atkin–Lehner–Li
argument — is recorded as a plan only in §9.3 there; no Lean work was done on it.

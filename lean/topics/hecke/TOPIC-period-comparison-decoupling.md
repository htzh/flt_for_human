# Period-comparison decoupling — building the analytic–algebraic bridge without Hecke inputs

**Status: in progress (Phase 0, Phase 1, the `GammaHDictionary → HeckeStability` cut, and the `ModularCurveBridgeData` freeze landed 2026-12-20).**
**Owner: this session.**
Tracking note for the refactoring that makes
`FLTForHuman/ModularCurve/Period/PeriodLatticeComparison.lean` (and the clean
geometry/analysis layers below it) importable without the circular Hecke inputs.
Not every module whose name mentions Hecke is a problem (for example the Hecke-matrix
definitions); the problem is the circular operators/correspondences that depend on the
period comparison.

Working rule: build the clean cone the bridge actually needs, rather than extracting
Hecke wholesale.  Temporary duplication is allowed when it is genuinely the cheapest
way to unblock this work, but **every introduced duplication must be recorded in §5
below**.  Prefer moving a declaration to its proper home over copying it; prefer a
Mathlib import over a new local lemma when the Mathlib result exists.

## 1. What `PeriodLatticeComparison` actually needs

`PeriodLatticeComparison` does **not** touch `T_ℓ`, `U_q`, `heckeOperatorHAlong`,
`heckeDivHBar`, or `heckeTLinH`.  Its modular input is exactly three concrete objects
and four properties:

1. the function field `F = C(X_H(M))` (`xHFunctionField M H`) with
   `[IsFunctionField ℂ (XH M H)]`;
2. the complex-place map `D.pt : ℍ → Place(ℂ, X_H(M))` and its divisor decomposition
   (`exists_decomp`);
3. the linear equivalence `Φ : S₂(Γ_H) ≃ FirstKind(X_H(M))`
   (`periodNormalizedEquiv`) — hence also `cuspFormFirstKindEquiv`;
4. the projected-segment integral identity
   (`segmentPathsProjected_periodDictionary`) and forward/converse Abel on
   `ℍ`-supported divisors (`CriterionC0XH`,
   `isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH`).

Anything that does not serve these is outside the boundary.

## 2. Measured starting point

Transitive import audit of the current tree (module imports, exact):

| root | modules in cone | `*Hecke*`-named modules |
|---|---:|---:|
| `PeriodLatticeComparison` | 1553 | 48 |
| `XH.Curve` | 1381 | 35 |

The three named silo leaks (`HeckeAbelJacobi`/`HeckeStability`, `X1.HeckeCorrespondence`,
`HeckeFiniteness.IntegralStructure`) are real, but they are not the whole cone: after
removing only those three edges, 77 non-Hecke → Hecke direct edges remain across 39
gateway modules.  Literal zero is therefore a multi-layer cleanup, not a single move.

## 3. Phase 0 — the cheap, safe steps (landed)

### 3.1 Drop the unused `HeckeFiniteness.IntegralStructure` import

`CuspFormFirstKind.lean` imported
`FLTForHuman.ModularForms.HeckeFiniteness.IntegralStructure` but referenced none of its
declarations (`hasIntegralStructure*`).  The import was deleted.  The module's actual
content (`CuspForm.hasIntegralStructure*`) stays in its original file for its real
consumers; nothing is rehomed or copied.

Removing the import also removed a transitive source of the `Fintype` instance for the
quotient `Γ_H(M) ⧸ Γ₁(M)` that `CuspFormFirstKind` was relying on implicitly.  The
file now declares, locally and explicitly,

```lean
local instance instFintypeQuotientΓ1ΓH :
    Fintype ((ΓHGL M H) ⧸ (Γ1GL M).subgroupOf (ΓHGL M H)) :=
  Fintype.ofFinite _
```

just after `instFiniteRelIndexΓ1ΓH`, so its `Fintype.card` statements elaborate without
a Hecke-side import.  The now-unused `Finset.card_univ` simp argument in
`trace_restrictCuspH` was dropped at the same time.

### 3.2 New `ModularCurve/QExpCalculus.lean`

Created `FLTForHuman/ModularCurve/QExpCalculus.lean` (Layer 2, no Hecke imports) and
**moved** (not copied) the generic `q`-expansion calculus into it:

* from `ModularCurve/Defs/HeckeDifferential.lean` (its Hecke-free
  `Euler`/`Shortcuts`/`QExpansion` sections):
  `qEulerFun`, `qEulerFun_coeff`, `support_qEulerFun_subset`,
  `algebraMap_laurentSeries_apply_alt`, `qEuler`, `qEuler_coeff`, `qEuler_single`,
  the four `IntermediateField` instances (`instAlgebraIntermediateFieldLaurent`,
  `instModuleKaehlerIntermediateFieldLaurent`,
  `instIsScalarTowerKaehlerIntermediateFieldLaurent`,
  `instIsScalarTowerIntermediateFieldLaurent`), `qEulerOn`, `qEulerOn_apply`,
  `diffQExp`, `diffQExp_D`, `diffQExp_smul_D`;
* from `ModularCurve/X1/HeckeCorrespondence.lean` (its generic `Twist`/`Euler`/`Pull`
  blocks): `twist`, `twist_coeff`, `twist_qExpand_of_pow_eq_one`, `qEuler_qExpand`,
  `diffQExp_pullbackAlong`, `diffQExp_smul`.

`Defs/HeckeDifferential.lean` now imports `QExpCalculus` and keeps only the Hecke/Bar
rows (`heckeDiffAlong`, `heckeDiffAlong_apply`, `heckeDiffBar`, `heckeDiffBar_eq`,
`diffQExpBar`, `regularDifferentialsBar`).  `X1/HeckeCorrespondence.lean` now imports
`QExpCalculus` instead of `Defs/HeckeDifferential.lean`; the moved names resolve through
the parent namespace `ModularCurve` inside `ModularCurve.X1HeckeCorrespondence`.

The generic-calculus importers were switched to `QExpCalculus` so that the bridge no
longer drags `Defs/HeckeDifferential` through them:

* `ModularCurve/Period/QExpansionDiff.lean`
* `ModularCurve/X1/Structure.lean`
* `ModularCurve/X1/DiamondCorrespondence.lean`

`CuspFormFirstKind.lean` now imports `QExpCalculus` instead of
`X1.HeckeCorrespondence`; its two uses of
`ModularCurve.X1HeckeCorrespondence.diffQExp_smul` were rewritten to
`ModularCurve.diffQExp_smul`.

### 3.3 Verification

* `lake build FLTForHuman.ModularCurve.QExpCalculus` — success.
* `lake build FLTForHuman.ModularCurve.Defs.HeckeDifferential` — success.
* `lake build FLTForHuman.ModularCurve.X1.HeckeCorrespondence` — success.
* `lake build FLTForHuman.ModularCurve.Period.QExpansionDiff`,
  `...X1.Structure`, `...X1.DiamondCorrespondence` — success.
* `lake build FLTForHuman.ModularCurve.Period.CuspFormFirstKind` — success.
* `spec/check_port.py --force` on the touched wired modules: **0 mismatch, 0 missing,
  0 own, 0 kw**.
* Import closure after the change: `CuspFormFirstKind` no longer contains either
  `ModularCurve.X1.HeckeCorrespondence` or `ModularCurve.Defs.HeckeDifferential`.
  `PeriodLatticeComparison` cone: 1542 modules / 42 Hecke-named (down from 48);
  `XH.Curve` cone: 1381 modules / 34 Hecke-named (down from 35).

### 3.4 Checker-coverage note for the move

Six declarations that used to be verified as part of the wired module
`X1.HeckeCorrespondence` (pin `S_ModularCurve_coeff_diffQExp_correspondence_...`) now
live in the tier-3 module `QExpCalculus`:

`twist`, `twist_coeff`, `twist_qExpand_of_pow_eq_one`, `qEuler_qExpand`,
`diffQExp_pullbackAlong`, `diffQExp_smul`.

`check_port` reports 172 ok (4 modules) instead of the previous 178; there is no
mismatch/missing failure.  Follow-up decision: either wire `QExpCalculus` against the
relevant pin source with the necessary `own:` markers, or restore the six declarations
as delegating aliases in `X1.HeckeCorrespondence` once that module is restructured.
Until then, `diffQExp_smul` is verified by `lake build` and its statement is unchanged.

## 4. Phase 1 — `GammaH` base/tail split and `PeriodSum.lean` (landed)

### 4.1 `ModularForms/Defs/GammaH.lean` split

`ModularForms/Defs/GammaH.lean` is now the base `Γ_H(M)` module: `GammaH`,
`mem_GammaH_iff`, `translation_mem_GammaH`, `gammaLift`, `diamondRaw`, `H1`, etc.
It no longer imports `ModularForms/Defs/HeckeOperator.lean` (it is Hecke-free).

The pin's `Def_CuspForm_HeckeOperatorFormsGammaH.lean` tail moved verbatim to the new
`ModularForms/Defs/GammaHHecke.lean`: `StableD`, `StableU`, `StableT`, and the three
operators `diamondLinH`, `heckeULinH`, `heckeTLinH` with their `…Of`/`_eq`/`coe_*`
lemmas.  The new module carries the same `spec-pin:` line.

Consumers of the tail now import `ModularForms.Defs.GammaHHecke` explicitly:
`Period.HeckeStability`, `Period.HeckeAbelJacobi`, `Period.ModularUniformization`,
`ModularForms.EichlerShimura.WeightTwoCohomology`, `ModularForms.Gamma1CuspStructure`,
`ModularForms.GammaHDictionary`, `ModularForms.PrimitiveFormBasis`,
`ModularForms.WeightTwoMultiplicityOne`.

### 4.2 New `ModularCurve/PeriodSum.lean`

Created `FLTForHuman/ModularCurve/PeriodSum.lean` with the Hecke-free period-sum
engine, **moved** out of `Period/HeckeStability.lean` and `Period/HeckeAbelJacobi.lean`:

* `IsPrimitive` (and `.add`, `.sum`, `.exists_const`), `exists_isPrimitive`,
  `IsPrimitive.integral_segment_eq`, `IsPrimitive.slash_two`,
  `slash_zero_apply_of_det_eq_one`, `slash_zero_apply_of_det_pos`, `GammaHGL`,
  `Φ`, `Φ_apply_of_isPrimitive`, `period_eq_Φ`, `Φ_smul_sub_Φ`, `Φ_smul_sub_Φ_mem`,
  `mkQ_Φ_smul`, `dualMap_period_eq`, `sum_mkQ_Φ_smul_eq`, `dualMap_period_mem`;
* `aj`, `aj_apply`, `aj_single`, `liftA`, `liftAHom`, `liftAHom_single`,
  `aj_liftA`, `dualMap_Φ_eq`, `aj_liftA_sub_dualMap`, `aj_liftAHom_sub_dualMap`,
  `aj_liftAHom_sub_dualMap_mem`, and `mapDomain_liftAHom`.

Its imports are only the Hecke-free `Defs/GammaH.lean`,
`ModularForms/EichlerShimura/PeriodOf.lean`, and mathlib's `UpperHalfPlane.Manifold`
(for the `MDiff` notation).  Its closure is **34 modules / 0 Hecke-named modules**.

`HeckeStability.lean` keeps only the three Hecke operator instances
(`heckeU_eq_sum`, `heckeTFamilyH`, `sum_slash_heckeTFamilyH`, `det_heckeTFamilyH`,
`heckeTLinH_dualMap_period_mem`, `heckeULinH_dualMap_period_mem`,
`diamondLinH_dualMap_period_mem`) and the `Final` section/headline.
`HeckeAbelJacobi.lean` keeps only its Hecke rows (`heckeUFamily`,
`aj_liftAHom_heckeT_sub_mem`, `aj_liftAHom_heckeU_sub_mem`, `main`, and the wrapper
theorem).

### 4.3 `XH.Curve` is Hecke-free

`XH.Curve` now defines `exists_transcendental_xH`, `isCurveOver_xH`, `deg_pt_eq_one`
and `degree_mapDomain_pt` itself (moved out of `Period/HeckeAbelJacobi.lean`), using
`X1.FunctionFieldBaseChange`, `ComplexPlaceDictionaryOf`, `Defs.GammaH`,
`AlgebraicCurve.IsCurveOver.Transcendental` and `PeriodOf`.  It imports no Hecke
module.  Closure: **555 modules / 0 Hecke-named modules** (was 1381 / 35).

The two references in `CuspFormFirstKind` were updated to `ModularCurve.isCurveOver_XH`;
`CuspFormRegularDifferentials` uses `ModularCurve.exists_transcendental_xH`;
`ModularAJBijection` uses `ModularCurve.degree_mapDomain_pt M H D`.  The
`CuspFormRegularDifferentials → HeckeAbelJacobi` import was dropped.  Because that
removed a transitive source of `ModularCurve.DegKDeuring.jqModC_mem_laurentBaseChange`,
`CuspFormFirstKind` now imports `X1.FunctionFieldFinrankIsAlgClosed` directly.

### 4.4 `PeriodSumDivisor` and `AbelJacobiMap`

* `PeriodSumDivisor` imports `ModularCurve.PeriodSum` instead of `Period.HeckeAbelJacobi`
  and refers to `PeriodSum.aj` / `PeriodSum.Φ_smul_sub_Φ`.
* `AbelJacobiMap` no longer imports `Period.HeckeAbelJacobi`.  Its last section, the
  `ℓ`-Hecke row `exists_mapDomain_heckeDivHBar`, was **moved** verbatim to the new
  `Period/AbelJacobiMapHecke.lean` (same namespace `ModularCurve.AbelJacobiMap`, same
  full name).
* To recover lemmas that had come transitively through the removed import,
  `AbelJacobiMap` now imports `ComplexPlaceDictionaryPoint` and
  `X1.FunctionFieldConstExt` directly (`exists_pt_eq_of_mem` and the `jqModC`
  transcendental-generator theorem).
* A second clean cut was needed to make the `XH.HeckeOperator` removal real:
  `X1.CoeffMap` imported `X1.DiamondCorrespondence` only for `intSeriesC_C`.  That
  constant case moved to the new Hecke-free module
  `ModularCurve/Defs/IntSeries.lean` (importing only `X1/Defs.lean`), and
  `X1.CoeffMap` now imports `X1.Defs`, `Defs.IntSeries`, `Defs.Jq`,
  `Frobenius.Defs`, `JqIntegralRatios` — all clean.  `X1.CoeffMap` is now
  **103 modules / 0 Hecke-named modules**.  `X1.FunctionFieldIndex` was given the
  same local priority fix as `CoeffMap` (`attribute [local instance 2000]
  Algebra.toSMul Algebra.toModule`) so its `transfer_finrank` no longer times out in
  typeclass search after the import change.

### 4.5 Phase 1 verification

* `lake build` success for: `GammaH`, `GammaHHecke`, all tail consumers above,
  `PeriodSum`, `HeckeStability`, `HeckeAbelJacobi`, `XH.Curve`,
  `PeriodSumDivisor`, `AbelJacobiMap`, `AbelJacobiMapHecke`, `ProjectedSegment`,
  `CuspFormRegularDifferentials`, `CuspFormFirstKind`, `ModularAJBijection`,
  `PeriodLatticeComparison`, `X1.Defs`, `Defs.IntSeries`, `X1.CoeffMap`,
  `X1.DiamondCorrespondence`, `X1.FunctionFieldIndex`.
* `spec/check_port.py --force`:
  `GammaH` **22 ok**, `GammaHHecke` **17 ok** (together 39 ok, exactly the previous
  `GammaH` count), `HeckeStability` **10 ok** (was 29), `HeckeAbelJacobi` **5 ok**
  (was 21); **0 mismatch / 0 missing / 0 kw** in all four.  `X1.CoeffMap` 95 ok,
  `X1.DiamondCorrespondence` 87 ok (was 88: `intSeriesC_C` moved to tier-3
  `Defs/IntSeries.lean`), `X1.Defs` 26 ok, `X1.FunctionFieldIndex` 3 ok.
* Closure after Phase 1:

| root | modules | Hecke-named | notes |
|---|---:|---:|---|
| `PeriodSum` | 34 | 0 | Hecke-free engine |
| `XH.Curve` | 555 | 0 | Hecke-free |
| `ProjectedSegment` | 625 | 5 | no `HeckeAbelJacobi`; no `XH.HeckeOperator` |
| `AbelJacobiMap` | 947 | 18 | no `HeckeAbelJacobi`; no `XH.HeckeOperator` |
| `PeriodLatticeComparison` | 1139 | 27 | was 1542 / 42 after Phase 0, 1553 / 48 initially |
| `X1.CoeffMap` | 103 | 0 | now clean |

`Period.HeckeAbelJacobi` and `XH.HeckeOperator` are absent from the closures of
`XH.Curve`, `ProjectedSegment`, `AbelJacobiMap` and `PeriodLatticeComparison`.
The five Hecke modules left in `ProjectedSegment` are all from
`ExistsEquivariantPrimitive → Gamma1Vanishing`: `ModularForms.Defs.HeckeOperator`,
`Defs.Gamma1HeckeOperators`, `Defs.HeckeRepresentatives`, `HeckeAnalytic`, `HeckeCusps`.

### 4.6 Checker-coverage note for Phase 1

The engine/`aj` declarations moved out of the wired modules
`HeckeStability.lean` (29 → 10 checked) and `HeckeAbelJacobi.lean` (21 → 5 checked)
into the tier-3 `PeriodSum.lean` / `XH.Curve.lean`; the 35 rows are still verified by
`lake build` but no longer by tier-1 `check_port`.  The base/tail split preserved the
`GammaH` coverage (22 + 17 = 39).  The `intSeriesC_C` move from wired
`DiamondCorrespondence` to `Defs/IntSeries.lean` loses one tier-1 row (88 → 87).
Follow-up: wire the new modules or restore delegating aliases once the surrounding
modules are restructured.

### 4.7 The `GammaHDictionary → Period.HeckeStability` cut (landed)

Three import moves make up this cut:

* `CuspForm.stableD`, `stableU`, `stableT` moved verbatim from
  `Period/HeckeStability.lean` to `ModularForms/Defs/GammaHHecke.lean`.  The six
  `spec-pin:` lines for the `stableD/U/T` wrappers moved with them, so
  `HeckeStability` now carries only the period-lattice Hecke rows
  (`heckeTFamilyH`, `heckeTLinH_dualMap_period_mem`, `heckeULinH_dualMap_period_mem`,
  `diamondLinH_dualMap_period_mem`, `periodLatticeOf_gammaH_heckeDiamondStable`).
* `GammaHDictionary.lean` dropped its `Period.HeckeStability` import; it still uses
  `CuspForm.diamondLinH` / `heckeTLinH` / `heckeULinH` (definitions in `GammaHHecke`)
  and the `Stable*` predicates, which are now all available from `GammaHHecke`.
* `QExpansionDifferentialLift.lean` dropped its (unused) `GammaHDictionary` import, and
  `ExistsEquivariantPrimitive.lean` dropped its (unused) `Gamma1Vanishing` import.  The
  latter removes the last Hecke chain from `ProjectedSegment`; the former removes
  `GammaHDictionary` from the `QExpansionDifferentialLift` cone.
* `ModularUniformization.lean` now imports `Period.HeckeAbelJacobi` explicitly, because
  the top-level Hecke wrapper is where the `ℓ`-Hecke row belongs and it previously got
  it transitively through `AbelJacobiMap`.

Closure after this cut:

| root | modules | Hecke-named | notes |
|---|---:|---:|---|
| `PeriodSum` | 34 | 0 | Hecke-free |
| `XH.Curve` | 555 | 0 | Hecke-free |
| `ProjectedSegment` | 609 | 0 | Hecke-free |
| `QExpansionDifferentialLift` | 306 | 3 | `CohCarrier.HeckeData`, `Defs.HeckeOperator`, `HeckeAnalytic` |
| `AbelJacobiMap` | 920 | 7 | all `ModularForms` (no `ModularCurve.*Hecke*`) |
| `GammaHDictionary` | 217 | 14 | all `ModularForms`; no `Period.HeckeStability` |
| `PeriodLatticeComparison` | 1138 | 26 | all remaining Hecke names are `ModularForms.*` |

`check_port --force` on the cut-touched wired modules: `GammaHHecke` **20 ok**
(17 + the three `stableD/U/T` rows), `HeckeStability` **7 ok** (was 10),
`GammaHDictionary` 4 ok, `ExistsEquivariantPrimitive` 3 ok,
`QExpansionDifferentialLift` 57 ok, `ModularUniformization` 1 ok;
**0 mismatch / 0 missing / 0 kw** throughout.  The `stableD/U/T` move preserved
tier-1 coverage (HeckeStability 10 + GammaHHecke 17 = 27 before; 7 + 20 = 27 after).
All touched modules build, including `ModularUniformization`.

## 5. Duplication log

None introduced in Phase 0, Phase 1, or the `GammaHDictionary` cut.  Every extraction is
a **move**: generic calculus has one home (`QExpCalculus.lean`), the period engine/`aj`
has one home (`PeriodSum.lean`), the `Γ_H` Hecke tail plus `stableD/U/T` has one home
(`GammaHHecke.lean`), and the `AbelJacobiMap` Hecke row has one home
(`AbelJacobiMapHecke.lean`).  Any future temporary copy must be entered here with its
source, its purpose, and the planned removal step.

## 6. Remaining Hecke leaks in the `PeriodLatticeComparison` cone (after the cut)

`Period.HeckeAbelJacobi`, `Period.HeckeStability` and `XH.HeckeOperator` are gone from
the cone.  `XH.Curve`, `PeriodSum`, `ProjectedSegment` and `X1.CoeffMap` are Hecke-free.
The remaining 26 Hecke-named modules are all under `FLTForHuman.ModularForms`:

* `ModularForms.Defs.GammaHHecke`, `Defs.HeckeOperator`, `Defs.Gamma1HeckeOperators`,
  `Defs.HeckeRepresentatives`, `Defs.FormalHeckeOperators`, `CohCarrier.HeckeData`;
* the eigenbasis/q-expansion chain
  `CuspFormDifferentialGammaH → PrimitiveFormBasis → PrimitiveFormLevelReduction →
  HeckeNebentypusExistence → DeligneSerre.Relevement`, plus
  `NebentypusEigenbasis → HeckeAnalytic / HeckeEigenNebentypus / HeckeTLinOneQCoeff /
  HeckeQCoeff`;
* the `Gamma1CuspStructure`/`GammaHDictionary` orbit:
  `HeckeULevel → HeckeQCoeff → HeckePrelude / HeckeCusps / HeckeQExpansion`;
* `Analytic.PeterssonHecke`, `Analytic.PeterssonHeckeTheorems`,
  `Analytic.HeckeEigenvalueConj`, `HeckeDiagDegeneracy`, `HeckeFricke`,
  `HeckeFrickeTrace`, `HeckeInvariance`, `HeckeCosetGammaH`, `HeckeNebentypus`.

`AbelJacobiMap` (7 modules) and `QExpansionDifferentialLift` (3) contain only a subset
of the same `ModularForms` chain.

**Update (2026-12-21).** The `CuspFormDifferentialGammaH → PrimitiveFormBasis` edge
and the independent `CongruenceSubgroupLattice → NormSqPow` edge are cut (see
`TOPIC-rebuild-1-alg-correspondence.md` §9.1). The
`PeriodLatticeComparison`/`ModularCurveBridgeInstance` cones now contain zero
`PrimitiveFormBasis`, `NebentypusEigenbasis`, `Petersson*`, or `NormSq*` modules;
the remaining Hecke-named modules in those cones are the modular-curve/Hecke
definition and commutation layer (`GammaHHecke`, `HeckeQCoeff`,
`HeckeInvariance`, `HeckeNebentypus`, etc.), not the primitive-form/Petersson
eigenbasis chain. The weight-two switch gap survey is in the same §9.2.

## 7. Phase 3 — freezing behind `ModularCurveBridgeData` (landed)

Two new modules implement the freeze:

### 7.1 `ModularCurve/ModularCurveBridgeInterface.lean` (0 Hecke imports)

Imports only `XH.Curve`, `Defs.GammaH`, `PeriodOf`, `QExpCalculus`,
`RiemannSurface.PlaceLineBundles` and `RiemannSurface.CellHermitianPairing`.  It defines

```lean
structure ModularCurveBridgeData (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) where
  diffEquiv : SH M H ≃ₗ[ℂ] FirstKind (XH M H)
  diffQExp_diffEquiv : ...  -- q-expansion of `diffEquiv`, with `(2πi)⁻¹`
  diffQExp_injective : ...  -- `diffQExp` is injective on `Ω[XH M H⁄ℂ]`
  hermitianPair : FirstKind (XH M H) → FirstKind (XH M H) → ℂ
  hermitianPair_add_left : ...
  hermitianPair_smul_left : ...
  hermitianPair_conj_symm : ...
  hermitianPair_self_nonneg : ...
  hermitianPair_eq_zero_of_self_eq_zero : ...
  ajEquiv : Pic0 ℂ (XH M H) ≃+ (Module.Dual ℂ (SH M H) ⧸ ΛH M H)
  latticeEq :
    Submodule.map (diffEquiv.dualMap.toLinearMap.restrictScalars ℤ)
      (AlgebraicCurve.periodLattice (XH M H)) = ΛH M H
  sturmVanishing : ...   -- RiemannSurface.LineBundle.sturm_vanishing (universal form)
  riemannRoch : ...      -- RiemannSurface.LineBundle.riemannRoch_ofDivisor
```

Closure: **0 Hecke-named modules** (282 port modules in the local graph; the
Stage-1 additions are `QExpCalculus` and the two q-exp fields).

Notes on the two fields that carry choices:

* `hermitianPair` is instantiated from a chosen `𝒟 : CellDissection (XH M H)` via
  `RiemannSurface.cellPair`; the structure exposes only the pairing and its
  sesquilinearity/conjugate-symmetry/nonnegativity/definiteness, not the dissection.
* `ajEquiv` and the proof of `latticeEq` use a chosen
  `D : ComplexPlaceDictionaryOf Γ (xHFunctionField M H)` (from
  `ModularCurve.exists_complexPlaceDictionaryOf`); `latticeEq` itself is
  dictionary-independent.

### 7.2 `ModularCurve/ModularCurveBridgeInstance.lean`

This is the only file that ties the interface to the heavy stack.  It imports
`ModularCurveBridgeInterface`, `ModularAJBijection`, `PeriodDictionary`,
`PeriodLatticeComparison`, `ComplexPlaceDictionaryAction` and
`CellDissection.Assembly`, then defines

```lean
noncomputable def modularCurveBridgeData : ModularCurveBridgeData M H
```

with:

* `diffEquiv := PeriodDictionary.periodNormalizedEquiv M H`;
* `hermitianPair := fun θ₁ θ₂ => RiemannSurface.cellPair 𝒟 θ₁ θ₂`, with the five
  properties from `CellHermitianPairing` (`cellPair_add_left`/`cellPair_smul_left`/
  `cellPair_conj_symm`/`cellPair_self_nonneg`/`eq_zero_of_cellPair_self_eq_zero`);
* `ajEquiv := AddEquiv.ofBijective v hv` from
  `ModularUniformization.exists_abelJacobi_bijective_mapDomain`;
* `latticeEq := PeriodLatticeComparison.periodNormalizedEquiv_map_periodLattice_eq`
  (for the chosen `D`);
* `sturmVanishing := RiemannSurface.LineBundle.sturm_vanishing`;
* `riemannRoch := RiemannSurface.LineBundle.riemannRoch_ofDivisor`.

Both modules build successfully.  The instance closure is 1235 modules / 26 Hecke-named
modules (the existing `PeriodLatticeComparison` stack, plus `CellDissection.Assembly`).

### 7.3 Freezing decision

The rebuilt Hecke layer should import **only** `ModularCurveBridgeInterface` (730
modules, 0 Hecke) and consume `modularCurveBridgeData` only at the final wiring layer.
The 26 `ModularForms` Hecke-named modules remain in the instance file's cone; we accept
them as the frozen ModularForms dependency set rather than rewriting
`PrimitiveFormBasis` / `Gamma1CuspStructure` inside ModularForms.  If the eigenbasis
route is ever replaced, the `AnalyticSerreDuality` result
(`finrank_holoOneForm_eq_genus`) is the alternative, and this instance file is the one
place to swap.

### 7.4 Why this breaks the cycle, and why it is temporary scaffolding

The Interface/Instance split breaks the dependency cycle in a precise way:

* `ModularCurveBridgeInterface.lean` states only the types of the sealed facts
  (`diffEquiv`, `latticeEq`, `ajEquiv`, `hermitianPair`, `sturmVanishing`,
  `riemannRoch`). It imports no `PeriodLatticeComparison`, no `ModularForms` eigenbasis
  files, and no Hecke file.
* The rebuilt Hecke layer imports **only the Interface**. It therefore never touches
  `PeriodLatticeComparison`, the old 26 `ModularForms` Hecke-named modules, or the
  1,235-module instance cone while Hecke algebra / Eichler–Shimura / q-expansion
  operators are being rewritten.
* `ModularCurveBridgeInstance.lean` imports `PeriodLatticeComparison` (and through it
  the 26 frozen `ModularForms` modules) to fill the Interface's proof fields. The
  rebuilt Hecke layer never imports the Instance, so there is no cycle and no rebuild
  pile-up during iteration.

This Interface/Instance pair is **temporary scaffolding**, not the intended permanent
style. It introduces indirection, forces every theorem below the rebuilt Hecke layer to
carry a `(B : ModularCurveBridgeData M H)` parameter, and hides the real mathematical
dependency graph. The retirement plan is:

1. **While rebuilding Hecke:** keep Interface and Instance strictly as a quarantine
   fence, so edits to Hecke algebra, Eichler–Shimura and q-expansion operators do not
   trigger the 1,200-module rebuild cone.
2. **Once the new Hecke layer is green:** the 26 remaining Hecke-named modules inside
   the `PeriodLatticeComparison` cone are mostly legacy `ModularForms` files
   (`GammaHHecke`, `PrimitiveFormBasis`, `HeckeQCoeff`, etc.) that the new layer will
   replace.
3. **Final cleanup (delete the scaffolding):** point `CuspFormFirstKind` /
   `GammaHDictionary` at the clean new `ModularForms` base (using
   `AnalyticSerreDuality` for dimension counts instead of the old Hecke eigenbasis
   chain), delete `ModularCurveBridgeInterface.lean` and
   `ModularCurveBridgeInstance.lean`, and have the new Hecke layer import
   `PeriodLatticeComparison` directly with zero wrapper structs and zero extra
   parameters.

## 8. Related references

* `lean/topics/modularCurve/WORKORDER-MC4a-period-lattice-stability.md` — the Hecke
  row that legitimately lives above this boundary.
* `lean/topics/modularCurve/WORKORDER-MC7c-hecke-correspondence.md` — source of the
  generic calculus moved out of `X1/HeckeCorrespondence`.
* `lean/topics/hecke/TOPIC-rebuild-1-alg-correspondence.md` — scoping note for the
  first rebuilt-Hecke target: algebraic correspondence, q-exp matching, and
  period-lattice stability.
* `lean/topics/hecke/TOPIC-m1-hecke-vocabulary.md` — the Hecke vocabulary proper
  (Layer 4), which the bridge must not import.

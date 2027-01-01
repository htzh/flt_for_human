# Part 2: non-compact uniformization — plan and existing assets

> **Status: Part 1 complete; Part 2 in progress, final `noncompact_uniformization` not yet
> proved.**  Part 1 (compact simply connected surfaces are biholomorphic to `OnePoint ℂ`)
> is complete; see `PLAN.md` and `Uniformization.md`.  For Part 2 the planar Schwarz,
> Hurwitz, Gronwall-area and Koebe-growth toolkit has landed.  The local-to-global splitting
> layer now has its interface (in `LocallyConstantCech.lean`), the refinement/root-gluing
> lemmas L1/L2, two-set gluing along connected overlaps, additive transfer, and holomorphic
> root gluing; `GreenFunction` is decoupled from simple connectivity.  The hole-filled
> domain core (`unboundedComplementaryComponents`, `holeFilledCore`,
> `holeFilledDomain`), finiteness of the unbounded complementary components under a
> relatively compact collar hypothesis, and the bundled `ExhaustionSplittingData` interface
> have also landed in `LocalToGlobal.lean`.  The barrier/Perron layer is now split across
> `FrontierBarrier.lean`, `ExhaustionGreenWitness.lean`, and `ChartDiskBarriers.lean`,
> with `NoncompactExhaustion.lean` as a thin `public import` facade; it contains the
> `FrontierBarrier` interface (with chart-harmonic `-barrier`), the non-circular
> barrier-decay theorem
> `tendsto_greenFunction_zero_of_frontier_barrier_of_lowerBound`, the conditional
> barrier reductions, and the Perron/Green-family gluing layer including the chart-disk
> `GreenFamilyLowerPoleBound` witness.  Gap 2 is now closed: the common-positive-direction
> slit witness, the finite-union `LocalBarrierWitness` assembly, the frontier-barrier
> corollaries for proper tangent-free finite chart-disk families, and generic
> tangency-free radius existence are landed in `ChartDiskBarriers.lean`.  In
> `NoncompactExhaustion.lean`, the nested finite-union exhaustion construction and its
> collars are now landed (`exists_chartDiskExhaustionData`,
> `chartDiskExhaustionData`, `exists_exhaustion_domains_and_stage_decay`), together with
> stage-wise frontier barriers, uniform pole-away bounds, and barrier decay of the Green
> function.  The exhaustion splitting theorem L3 itself (the hard topological core) and
> diagonal normal-family extraction are still missing.  The current route is recorded in
> §0.1; the detailed plan and asset inventory remain below for Part 2 and Part 3 (quotient
> uniformization).

## 0. Target statements

For a connected, second-countable, non-compact, simply connected complex surface `Y`, the
endpoint of Part 2 is a biholomorphic classification:

```text
theorem noncompact_uniformization
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y] [SimplyConnectedSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] :
    (∃ e : Y ≃ₜ Metric.ball (0 : ℂ) 1, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm) ∨
    (∃ e : Y ≃ₜ ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm)
```

The disk target is equipped with its charted-space/manifold structure from
`Metric.isOpen_ball.isOpenEmbedding_subtypeVal.singletonChartedSpace`, as already done in
`GreenFunction.uniformizer_injective_and_holomorphic_inverse`.

Part 3 will then apply this to the simply connected total space of the universal cover of a
compact connected Riemann surface `X`; when that total space is compact, Part 1 applies
instead.  The deck-transformation packaging already exists
(`RiemannSurface.Covering.UniversalCover`, `DeckTransformationGroup` in
`lean/FLTForHuman/RiemannSurface/Covering.lean`).

## 0.1 Current status and remaining gap

**Landed in the tree.**

* `Reserve/RiemannSurface/PlanarSchwarzKoebe.lean`:
  `unitDiskAut`, `diskAut`, the Schwarz wrappers
  `schwarz_deriv_le_radius_ratio` / `schwarz_eq_identity_of_eq_radius`, the bounded-injection
  and strictly-smaller-radius lemmas (`exists_bounded_injOn_of_ne_univ`,
  `exists_strictly_smaller_radius_of_not_surj_ball`), and the planar Hurwitz theorem
  `hurwitz_injOn` via locally uniform derivative convergence and circle-integral
  zero-counting.
* `Reserve/RiemannSurface/KoebeGrowth.lean`: `differentiableOn_of_pow_eq`,
  `GronwallB1Bound`, `norm_deriv_deriv_le_four_of_gronwall`, and
  `koebe_growth_of_gronwall`.
* `Reserve/RiemannSurface/GronwallArea.lean`: the unconditional
  `gronwallB1Bound : GronwallB1Bound` and `koebe_growth`.
* `Reserve/RiemannSurface/UniversalCover.lean`: `exists_countable_chartDisk_cover`, the
  countable chart-disk cover intended for diagonal Montel extraction.
* `Reserve/RiemannSurface/LocallyConstantCech.lean`:
  `LocallyConstantCocycle.exists_splitting` (with the additive `to_additive` twin), the
  group-valued splitting interface `HasLocallyConstantSplitting`, the additive interface
  `HasLocallyConstantAddSplitting`, their elimination lemmas, and the simply-connected
  constructors.  The additive interface transfers from the group interface via
  `Multiplicative`.
* `Reserve/RiemannSurface/LocalToGlobal.lean`: the refinement lemma L1
  `exists_splitting_of_refines`; the strengthened abstract root-gluing lemma L2
  `exists_global_root_of_splitting` (exposes the locally constant `rootsOfUnity`-valued
  cochain); the two-set connected-overlap gluing theorem (Building Block A)
  `hasLocallyConstantSplitting_union`; the holomorphic root theorem
  `exists_global_mdifferentiable_root_of_splitting` for a nonvanishing holomorphic `g` on
  a complex manifold; and the Option 1 induction tools: `perronChartDisk_homeomorph_ball`,
  `hasLocallyConstantSplitting_perronChartDisk` (chart disks have splitting),
  `hasLocallyConstantSplitting_of_homeomorph`, `hasLocallyConstantSplitting_union_sets`,
  and `hasLocallyConstantSplitting_chainPrefix` (chains with connected successive
  overlaps).  Building Block B infrastructure now also includes
  `unboundedComplementaryComponents`, `holeFilledCore`, `holeFilledDomain`,
  `subset_holeFilledCore`, `subset_holeFilledDomain_of_preconnected`,
  `isOpen_holeFilledCore`, `isOpen_holeFilledDomain`,
  `isConnected_holeFilledDomain`, `frontier_complementComponent_subset_closure`,
  `finite_unboundedComplementaryComponents` (assuming a relatively compact open collar
  `V` with `closure U ⊆ V`), and the `ExhaustionSplittingData` structure.
* Barrier/Perron layer, split as `Reserve/RiemannSurface/FrontierBarrier.lean`,
  `Reserve/RiemannSurface/ExhaustionGreenWitness.lean`, and
  `Reserve/RiemannSurface/ChartDiskBarriers.lean`, with
  `Reserve/RiemannSurface/NoncompactExhaustion.lean` as a thin `public import` facade
  (DAG: `FrontierBarrier → ExhaustionGreenWitness, ChartDiskBarriers →
  NoncompactExhaustion`): the `FrontierBarrier` structure
  (with `neg_harmonic : HarmonicOnCharts (nhd ∩ Ω) (fun p => -barrier)`), the
  `HarmonicOnCharts` chart-harmonicity predicate and its conversion to
  `SubharmonicOnCharts`, the locality helpers, the non-circular barrier-decay theorem
  `tendsto_greenFunction_zero_of_frontier_barrier_of_lowerBound` (gluing
  `max u₀ (-C * barrier)` into a `GreenFamily` member), the exterior-disk and
  slit-plane barrier constructors `frontierBarrier_of_exteriorDisk`,
  `frontierBarrier_of_slit`, and the rotated-slit constructor
  `frontierBarrier_of_slitRot` (with the quarter-root helpers `slitQuarterBarrier`,
  `slitQuarterBarrier_nonneg`, `slitQuarterBarrier_lower`,
  `harmonicOnNhd_slitQuarterBarrier_neg`, `continuousAt_slitQuarterBarrier`), the local
  barrier witness reductions (`ExteriorDiskBarrierWitness`, `SlitBarrierWitness`,
  `SlitBarrierWitnessRot`, `RotatedSlitBarrierWitness`, `LocalBarrierWitnessAt`,
  `LocalBarrierWitness`, `IsFiniteUnionChartDisks`,
  `frontier_holeFilledDomain_exists_frontierBarrier`,
  `frontier_holeFilledDomain_exists_frontierBarrier_disjoint`), the Green-family gluing
  theorem `greenFamilyLowerPoleBound_of_gluingData` (and its corollary
  `greenFamilyLowerPoleBound_of_gluingData'`), the bounded Perron family
  `perronFamilyWithBound` (now with the classical upper limsup boundary condition)
  with `perronFamilyWithBound_isPerronFamily` and
  `perronFunction_perronFamilyWithBound`, and the explicit chart-disk witness
  `greenFamilyLowerPoleBound_perronChartDisk`
  (`GreenFamilyLowerPoleBound (perronChartDisk p₀ r₀) p₀ r₀`).  The barrier interface
  now uses `ContinuousOn barrier (closure nhd ∩ closure Ω)` and the slit witness is
  restricted to `closure (perronChartDisk q δ) ∩ closure Ω`, so corner/slit barriers are
  inhabitable.  The annular Perron layer has landed:
  `isConnected_sdiff_closure_perronChartDisk`,
  `perronFamilyWithBound_le_radial`, `perronFunction_perronFamilyWithBound_le_radial`,
  `perronFunction_perronFamilyWithBound_inner_ineq`,
  `perronFunction_perronFamilyWithBound_neg`,
  `perronFunction_perronFamilyWithBound_le_neg_on_compact`,
  `perronFunction_perronFamilyWithBound_outer_ineq`, and
  `SubharmonicOn.le_of_frontier_of_limsup`, together with harmonic/subharmonic chart
  algebra helpers and chart-disk closure/annulus geometry lemmas.  The conditional gluing
  instantiation is also landed for a general connected open `Ω`: the barrier bump
  `exists_perronFamilyWithBound_barrier_bump`, the strict positivity propagation
  `perronFunction_perronFamilyWithBound_gt_neg_one`, the uniform outer-circle bound
  `perronFunction_perronFamilyWithBound_exists_alpha`, the general two-radius comparison
  `perronFamilyWithBound_le_radial_of_bound` /
  `perronFunction_perronFamilyWithBound_le_radial_of_bound`, the sharper inner inequality
  `perronFunction_perronFamilyWithBound_inner_ineq_of_bound`, the pole-upper estimate
  `perronFunction_perronFamilyWithBound_pole_upper`, and the final instantiation
  `greenFamilyLowerPoleBound_of_perronFunctionWithBound` /
  `greenFamilyLowerPoleBound_of_perronFamilyWithBound_gluing`.  The scalar parameters are
  now eliminated: `perronFunction_perronFamilyWithBound_exists_beta` supplies the uniform
  negative gap `β > 0`, and
  `greenFamilyLowerPoleBound_of_perronFamilyWithBound_of_barrier` is the full existential
  gluing theorem on a connected open `Ω` containing `closure (perronChartDisk p₀ r₀)`,
  given an outer frontier barrier whose neighbourhood avoids `perronChartDisk p₀ r₂`.
  The local single-disk barrier reduction is also conditional-ready:
  `exteriorDiskBarrierWitness_of_local_norm_sq` and
  `localBarrierWitness_of_local_norm_sq` consume the local squared-norm inequality.
  **Gap 1 is now closed in `ChartDiskBarriers.lean`:** the analytic chart-transition
  Taylor bound is proved as `taylor_bound_of_analyticAt` and
  `deriv_lipschitz_of_analyticAt`, the chart-transition squared-norm estimate is
  `local_norm_sq_abs_of_chart_transition` with its lower/upper consequences
  `local_norm_sq_of_chart_transition` and `local_norm_sq_upper_of_chart_transition`,
  and the outward normal is exposed as `chartDiskOutwardNormal` with the inner-product
  identity `inner_chartDiskOutwardNormal`.  Gap 2 is partially landed: the pure
  `S¹` min-max dichotomy is `sphere_dichotomy`, the rotated slit witness/constructor
  infrastructure exists in `FrontierBarrier.lean`, and the local monotonicity of the
  squared chart distance along a common outward direction is packaged as
  `generic_mono_along_v` and `local_mono_of_chart_transition`.  The finite-union
  family interface (`chartDiskFamilySet`, `IsProperChartDiskFamily`,
  `ChartDiskFamilyNoAntipodal`, and the frontier membership lemmas), the topological
  punctured-ball criterion `mem_holeFilledDomain_of_frontier_punctured_ball`, and the
  uniform-negative-case reduction
  `punctured_chartDisk_subset_of_uniform_negative`, together with the component lemma
  `exists_unboundedComponent_closure_of_not_mem_holeFilledDomain`, and the closure/inclusion
  helpers `mem_closure_chartDiskFamilySet_iff` and
  `chartDiskFamilySet_subset_holeFilledDomain_of_preconnected`, the slit-plane algebra
  `exists_real_smul_of_neg_conj_mul_not_slitPlane`, and the witness reduction
  `rotatedSlitBarrierWitness_of_ray_not_closure`, and the orthogonal decomposition
  `orthogonal_decomposition_of_unit`, are also landed.
  **Gap 2 is now closed.**  The common-positive-direction path to the unbounded
  complementary component is proved as
  `ray_not_mem_closure_holeFilledDomain_of_commonPositive`; the finite-union local barrier
  assembly is `localBarrierWitness_of_chartDiskFamily`, wired into
  `frontierBarrier_of_chartDiskFamily` / `frontierBarrier_disjoint_of_chartDiskFamily`
  (after restricting the `frontier_holeFilledDomain_exists_frontierBarrier*` hypotheses to
  frontier points outside the hole-filled domain).  Generic tangency-free radii are landed
  via `ChartDiskFamilyNoTangent`, `countable_criticalValues_of_analyticOn`,
  `diskTangencyFunction`, `exists_critical_of_parallel_normals`, and
  `exists_radius_chartDiskFamily_noTangent`.  In `ExhaustionGreenWitness.lean`,
  `GreenFamilyPoleAwayBound` and the strengthened wrappers
  `greenFamilyPoleAwayBound_of_perronFunctionWithBound` and
  `greenFamilyPoleAwayBound_of_perronFamilyWithBound_of_barrier` expose the uniform
  away-from-pole lower bound while preserving the old `GreenFamilyLowerPoleBound` wrappers.
  `NoncompactExhaustion.lean` now contains the stage-level helpers
  `exists_collar_of_chartDiskFamily`, `frontier_nonempty_of_isCompact_closure`,
  `exists_add_chartDisk`, the full stage theorem
  `chartDiskFamily_barriers_and_poleAway`, the stage barrier-decay theorem
  `tendsto_greenFunction_zero_of_chartDiskFamily`, the exhaustion interface
  `ChartDiskExhaustionData` with derived openness/connectedness/compact-closure/nesting/
  coverage and stage barrier-decay lemmas, and the unconditional construction
  `exists_chartDiskExhaustionData` / `chartDiskExhaustionData` from the countable
  chart-disk cover using the internal path-chain and compact-cover extension lemmas.  The
  summary theorem `exists_exhaustion_domains_and_stage_decay` packages the nested domains
  and stage-wise Green-function boundary decay.  Gap 3 is closed; the remaining global
  topological input is the separate L3 splitting theorem.
* `Reserve/RiemannSurface/GreenFunction.lean`: `GreenUniformizerAtlas.exists_globalPhi`
  now takes `HasLocallyConstantSplitting` on `Ω`; the global uniformizer is exposed as
  `exists_global_uniformizer_of_splitting`, with the old `exists_global_uniformizer`
  retained as the simply-connected corollary.

**Still missing (remaining gap).**

1. `Reserve/RiemannSurface/LocalToGlobal.lean` — the interface move, additive transfer,
   L1, L2, `GreenFunction` interface upgrade, holomorphic-root packaging, two-set gluing
   (Building Block A), and the hole-filled domain point-set core have landed.  Still
   missing is the full exhaustion theorem L3 (Building Block B): the compact-closure and
   boundary-control lemmas for `holeFilledDomain` in the exhaustion setting, the actual
   proof of `HasLocallyConstantSplitting ↥(holeFilledDomain (U n) p₀)` for a growing
   finite disk union `U n`, and the bundled `exists_exhaustion_splitting`.  The exhaustion
   topology is to be proved here in cocycle-splitting form, not by building new
   homology/homotopy infrastructure or a new path-homotopy proof of
   `SimplyConnectedSpace Ω_n`; see §1.6.  This remains the highest-risk item.
2. `Reserve/RiemannSurface/NormalFamilies.lean` — diagonal Čech–Montel subsequence
   extraction on `exists_countable_chartDisk_cover`, with locally uniform limit analyticity
   and derivative convergence.
3. `Reserve/RiemannSurface/NoncompactExhaustion.lean` — countable cover and nested filled
   disk domains `Ω_n`, consumption of the Risk 1 splitting theorem
   (`HasLocallyConstantSplitting Ω_n`, not a new path-homotopy proof of
   `SimplyConnectedSpace Ω_n`), construction of the general
   `GreenFamilyLowerPoleBound` witness `u₀` on the exhaustion domains (only the chart-disk
   case and the abstract gluing/Perron interfaces are currently proved), deriving the
   local exterior-disk/slit `LocalBarrierWitness` for actual finite unions of chart disks
   (including generic-position handling of curved cusps), and supplying the
   lower-bound/disjointness hypotheses of
   `tendsto_greenFunction_zero_of_frontier_barrier_of_lowerBound`.
4. `Reserve/RiemannSurface/NoncompactUniformization.lean` — uniformizers on `Ω_n`,
   normalized radii and Schwarz monotonicity, Hurwitz/Montel limits, the disk/plane
   dichotomy, and the final `noncompact_uniformization`.

## 1. Existing assets

### 1.1 Part 1 (complete)

* `Reserve/RiemannSurface/RiemannSphere.lean` — standard two-chart complex-manifold
  structure on `OnePoint ℂ`: `finiteChart`, `inftyChart`, `instChartedSpaceOnePointComplex`,
  `instIsManifoldOnePointComplex`, `chartAt_coe`, `chartAt_infty`, `extChartAt_coe`,
  `extChartAt_infty`, and membership lemmas.
* `Reserve/RiemannSurface/Uniformization.lean` — `genus_eq_zero_of_simplyConnected`,
  `ell_mapDivisor_pointDivisor_eq_two`, `isAnalyticPoleOrder_one_of_genus_eq_zero`,
  `sphereMap`, `mdifferentiable_sphereMap`,
  `mfderiv_sphereMap_ne_zero_of_pole`, `exists_homeomorph_onePoint`.
* `Reserve/RiemannSurface/DegreeOneHolo.lean` —
  `biholomorph_of_isProperMap_of_unique_preimage`; also local inverse/removable-singularity
  tools (`mdifferentiableAt_inv_of_regular`, `mdifferentiableAt_inv_of_isolated_critical`,
  `isLocalHomeomorphOn_regular_of_mfderiv_ne_zero`).

### 1.2 Universal cover and topology

All in `Reserve/RiemannSurface/UniversalCover.lean` (namespace
`RiemannSurface.UniversalCoverConstruction` unless noted):

* `exists_universalCover`, `exists_universalCoverAt`, `pathUniversalCover` — existence of
  the covering space `RiemannSurface.Covering.UniversalCover X`.
* `isCoveringMap_proj`, `proj_continuous`, `proj_isOpenMap`, `proj_isLocalHomeomorph`,
  `proj_mdifferentiable`, `carrierChartedSpace`, `carrierIsManifold`,
  `carrierSimplyConnected`, `carrierT2Space`, `carrierPathConnected`.
* `carrierSecondCountable` — the universal cover of a second-countable connected complex
  manifold is second countable.
* **Important for Part 2:** `exists_countable_chartDisk_cover` gives, on every
  second-countable complex manifold, a countable family of open chart disks `D i` with
  `D i = chartDisk c r`, `0 < r`, and `closedBall (extChartAt c c) r ⊆ (extChartAt c).target`,
  covering all points.  This is the right cover for a **non-compact** `Y`.
* Do not use `ChartDiskCover` for `Y`: `ChartDiskCover.exists_chartDiskCover` requires
  compactness and produces a finite cover.
* Also useful: `ChartDisk.exists_radius_disk_subset`, `chartDisk_mono`,
  `isOpen_chartDisk`, `center_mem_chartDisk`, `chartDisk_subset_source`.

There is **no** existing theorem proving `SimplyConnectedSpace Ω_n` for an exhaustion
obtained by filling holes in a finite disk union.  This is the main topological risk of
Part 2, and it is now planned as the hole-filling obligation of the separate
`LocalToGlobal.lean` module (§1.6 and §2.0), not of `NoncompactExhaustion.lean` itself.
The same module isolates the `GreenFunction` monodromy-gluing step behind a weaker
splitting interface, so the exhaustion package only defines `Ω_n` and consumes the
topological theorem.  The preferred form of that theorem is the cohomological statement
`HasLocallyConstantSplitting Ω_n`, proved directly with locally constant Čech cocycles;
we do not intend to build new homology/homotopy machinery or a path-homotopy proof of
`SimplyConnectedSpace Ω_n` on the filled disk unions.  Mathlib has
`IsSimplyConnected`/`SimplyConnectedSpace` and homotopy lifting, but no “simply connected
noncompact surface / filled disk union” criterion.

### 1.3 Potential theory and Green functions

In `Reserve/RiemannSurface/DiskPoisson.lean`, `Subharmonic.lean`, `Perron.lean`,
`GreenPotential.lean`, `GreenFunction.lean`:

* Planar Dirichlet/Harnack layer: `diskPoissonIntegral_eq_self`,
  `poissonKernel_bounds`, `tendsto_diskPoissonIntegral_boundary`, `harnack_inequality`,
  `harmonicOnNhd_of_tendstoLocallyUniformlyOn`.
* Subharmonic layer: `SubharmonicOnPlanar`, `SubharmonicOn`, strong maximum principle,
  `poissonModify_subharmonicOnPlanar`, `diskPoissonIntegralUSC`.
* Perron layer: `perronChartDisk`, `isOpen_perronChartDisk`,
  `extChartAt_symm_mem_perronChartDisk`, `SubharmonicOnCharts`,
  `poissonModifySurface_subharmonicOnCharts`, `PerronFamily.exists_harmonic_limit`,
  `perron_harmonicOn`.
* Green family (patched): `GreenFamily Ω p₀ r₀` with the **one-sided** pole bound
  `u p - log ‖e₀ p - e₀ p₀‖ ≤ -log r₀` (the old two-sided absolute bound made the family
  empty on large domains such as `B(0,100)` with `r₀ = 1/2`), plus
  `GreenFamily.max_mem`, `GreenFamily.poissonModify_mem`, `GreenFamily.pole_bound`,
  `GreenFamily.vanishing`, `GreenFamily.exists_compact_support_of_isCompact_closure`.
  **Sign convention (important):** members `u` of `GreenFamily` are finite-valued
  subharmonic functions on `Ω \ {p₀}` with `u ≤ 0` and a logarithmic pole going to `-∞`
  at `p₀`; `greenFunction Ω p₀ r₀ = - sSup {u p}` is the positive Green function.  The
  proposed positive cutoff `log(r₀ / ‖e₀·‖)` is *not* a member, and a nonpositive cutoff
  supported in a chart disk inside a larger `Ω` fails subharmonicity across the chart-disk
  boundary (maximum principle).  `NoncompactExhaustion.lean` now proves the chart-disk
  case `greenFamilyLowerPoleBound_perronChartDisk` with the witness
  `poleHarm p₀ p - log r₀`; the general Perron construction (Package B.5) is still
  required for the exhaustion domains.
* `GreenFamilyLowerPoleBound Ω p₀ r₀` — the extra hypothesis that the family contains an
  element `u₀` with `log ‖e₀ p - e₀ p₀‖ - C ≤ u₀ p` near `p₀` (a genuine logarithmically
  bounded pole).  `GreenFamilyLowerPoleBound.nonempty` gives
  `(GreenFamily Ω p₀ r₀).Nonempty`.  The near-pole chain below now takes this stronger
  hypothesis instead of bare `Nonempty`; Part 2 supplies it from the explicit construction
  in Package B.5.
* Green function: `greenFunction_eq_neg_sSup`, `greenFunction_harmonicOn`,
  `greenFunction_nonneg`, `greenFunction_pos_local`, `greenFunction_pos`,
  `greenFunction_add_poleHarm_ge` (one-sided lower bound from any nonempty family),
  `greenFunction_add_poleHarm_bounded` (takes `GreenFamilyLowerPoleBound` and returns
  `∃ M, |G + poleHarm| ≤ M`), `continuousAt_greenFunction`.
* Uniformizer construction: `exists_near_pole_localUniformizer`,
  `exists_near_pole_harmonic_extension`, `exists_global_uniformizer_of_global_lift`,
  `GreenUniformizerAtlas`, `GreenSolutionOn`, and the unconditional
  `GreenFunction.exists_global_uniformizer` (requires `[SimplyConnectedSpace Ω]` and
  `GreenFamilyLowerPoleBound`).
* Properness and degree one: `uniformizer_maps_ball`,
  `isProperMap_uniformizer_of_boundary`, `uniformizer_isOpenMap`,
  `uniformizer_surjective`, `exists_uniformizer_homeomorph`,
  `uniformizer_injective_and_holomorphic_inverse_of_green`.  The last theorem yields a
  homeomorphism `Ω ≃ₜ Metric.ball (0 : ℂ) 1` with holomorphic inverse from
  `hΩconn`, `hΦ_ball`, `hproper`, and `hderiv0 ≠ 0`.
* Barrier theorem interface: `tendsto_greenFunction_zero_of_barrier` and
  `tendsto_norm_uniformizer_one_of_barrier` still take
  `hb_mem : (fun p => c * b p) ∈ GreenFamily Ω p₀ r₀` for a barrier `b` continuous on
  `closure Ω`.  This hypothesis is not directly instantiable for a continuous barrier:
  since `p₀ ∈ Ω`, `b` is finite near `p₀`, while a member of `GreenFamily` must have a
  logarithmic pole at `p₀`.  Package B.6 replaces this interface by a direct maximum-
  principle comparison on `U ∩ Ω_n` (see §2.2.6), bypassing membership of `c * b` in the
  Green family.

**Critical missing hypothesis.**  There is now an explicit theorem constructing
`GreenFamilyLowerPoleBound` on a canonical chart disk:
`greenFamilyLowerPoleBound_perronChartDisk` in `NoncompactExhaustion.lean`, using the
witness `poleHarm p₀ p - log r₀` (which is nonpositive and has the logarithmic pole to
`-∞`).  There is still **no theorem constructing a nonempty Green family or a
`GreenFamilyLowerPoleBound` on a general relatively compact domain** (in particular on
the exhaustion domains `Ω_n` of Package B).  Package B.5's Perron construction remains
required work; the naive cutoff witness is not valid because of the sign/subharmonicity
issue recorded above.

### 1.4 Normal families and Montel compactness

In `lean/FLTForHuman/RiemannSurface/CechMontel.lean` and `BddHolo.lean`:

* Scalar planar Montel compactness:
  `isCompact_closure_restrict_bddHolo_of_compact`,
  `isCompact_closure_restrict_bddHolo`,
  `uniformEquicontinuousOn_of_bounded_analyticOn_of_compact`,
  `exists_cauchy_deriv_bound`, `exists_cauchy_lipschitz_bound`.
* Analyticity of locally uniform limits:
  `analyticOn_of_tendstoLocallyUniformlyOn`,
  and Mathlib `TendstoLocallyUniformlyOn.differentiableOn`.
* Intrinsic bounded holomorphic spaces on manifolds:
  `BddHolo.completeSpace`, `BddHolo.restrictCLM_isCompactOperator`,
  `BddHolo.chartImage`, `BddHolo.toPlanar`, `BddHolo.ofPlanar`,
  `BddHolo.toPlanar_fun`/isometry lemmas.
* Constant holomorphic functions on compact connected manifolds:
  `CechMontel.holo_eq_const_of_compactSpace`.

There is **no** packaged normal-family/Montel theorem for a locally bounded family on a
non-compact complex manifold, and no diagonal-subsequence extraction lemma yet.  The pieces
are present, but they still need to be assembled in the planned
`Reserve/RiemannSurface/NormalFamilies.lean` (§2.1), using the already available countable
cover `exists_countable_chartDisk_cover` from `UniversalCover.lean`.

### 1.5 Mathlib complex-analysis assets (already available)

These change the plan substantially: do not re-prove them.

* **Schwarz lemma:** `Mathlib/Analysis/Complex/Schwarz.lean`:
  `Complex.norm_deriv_le_div_of_mapsTo_ball`,
  `Complex.dist_le_div_mul_dist_of_mapsTo_ball`,
  `Complex.norm_dslope_le_div_of_mapsTo_ball`, and the equality/rigidity case
  `Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div`.
* **Branches of log and roots on simply connected open sets:**
  `Mathlib/Analysis/Complex/BranchLogRoot.lean`:
  `Complex.exists_continuousOn_eqOn_exp_comp` (continuous branch of `log ∘ g`),
  `Complex.exists_continuousOn_pow_eq` (continuous `n`-th root), and the `UnitDisc`
  version.  These give a continuous root on a simply connected domain; the root is
  holomorphic because `f = g / f` locally when `f ^ n = g` and `g` is nonvanishing.
* **Partial Riemann-mapping results:**
  `Mathlib/Analysis/Complex/RiemannMapping.lean` contains
  `Complex.exists_injective_not_dense_image_deriv_ne_zero` and
  `Complex.exists_mapsTo_unitBall_injOn_deriv_ne_zero`.  It is explicitly **not** the full
  Riemann Mapping Theorem (the complete proof is a pending Mathlib PR), but it already
  contains the square-root/bounded-injective-map step used in the non-surjectivity
  argument.
* **Locally uniform limits:**
  `Mathlib/Analysis/Complex/LocallyUniformLimit.lean`:
  `TendstoLocallyUniformlyOn.differentiableOn`,
  `TendstoLocallyUniformlyOn.deriv` (derivatives converge locally uniformly),
  `TendstoLocallyUniformlyOn.logDeriv_tendsto`.
* **Cauchy/circle integrals:** `Mathlib/Analysis/Complex/CauchyIntegral.lean` and
  `Mathlib/Analysis/MeasureTheory/Integral/CircleIntegral.lean` give the integration
  machinery, but there is no ready-made Rouché theorem or argument principle.
* **Unit disk:** `Mathlib/Analysis/Complex/UnitDisc/Basic.lean` has `Complex.UnitDisc`,
  `mk`, coercion, multiplication, and topology, but **no disk automorphisms**
  `z ↦ (z-a)/(1-conj a z)`; those are a small new library lemma.

Mathlib has no Hurwitz theorem, no Koebe growth theorem, and no area
theorem/Gronwall inequality.  In this repository those planar results are now implemented
in `PlanarSchwarzKoebe.lean`, `KoebeGrowth.lean`, and `GronwallArea.lean` (see §0.1); the
remaining new work in Package A is the diagonal normal-family extraction in
`NormalFamilies.lean`.

### 1.6 Local-to-global cohomological layer (`LocallyConstantCech` interface; `LocalToGlobal` L1, L2, two-set gluing, holomorphic roots landed; L3 planned)

`LocallyConstantCech.lean` already provides the reusable splitting theorem
`LocallyConstantCocycle.exists_splitting` (and its additive twin
`LocallyConstantAddCocycle.exists_splitting`) for a locally constant Čech `1`-cocycle on an
open cover of a path-connected, locally path-connected, simply connected space.  This is a
global topological statement.  To make the boundary between local analysis and global
cohomology explicit, add a dedicated module

```text
Reserve/RiemannSurface/LocalToGlobal.lean
```

extending `LocallyConstantCech.lean`.  All global topology/cohomology used by Part 2 should
live there; the analytic modules should not prove their own monodromy/splitting arguments.

**Proposed splitting interface.**  The central weakening of `SimplyConnectedSpace Ω` is

```lean
/-- Cohomological splitting property for an open domain `Ω` (weaker than
`SimplyConnectedSpace Ω`, and exactly what `GreenFunction` needs). -/
def HasLocallyConstantSplitting (Ω : Type*) [TopologicalSpace Ω] : Prop :=
  ∀ {ι : Type*} (U : ι → Set Ω), (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
    ∀ (G : Type*) [Group G] (c : LocallyConstantCocycle U G),
      ∃ a : ∀ i, ↥(U i) → G, (∀ i, IsLocallyConstant (a i)) ∧
        ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j),
          c.c i j x = (a i ⟨x, hi⟩)⁻¹ * a j ⟨x, hj⟩
```

with a `to_additive` twin `HasLocallyConstantAddSplitting` (or an explicit additive copy)
for additive cocycles.  The module should also expose the generic elimination lemma
`exists_splitting_of_hasLocallyConstantSplitting` and the simply-connected constructor

```text
hasLocallyConstantSplitting_of_simplyConnected :
  [PathConnectedSpace Ω] → [LocallyPathConnectedSpace Ω] → [SimplyConnectedSpace Ω] →
  HasLocallyConstantSplitting Ω
```

which is a direct wrapper around `LocallyConstantCocycle.exists_splitting`.
The group and additive interfaces, elimination lemmas, and simply-connected constructors
are now in `LocallyConstantCech.lean` (so `GreenFunction` can consume them without an
import cycle).  `LocalToGlobal.lean` has L1 (`exists_splitting_of_refines`), the
strengthened L2 root-gluing theorem (`exists_global_root_of_splitting`), the two-set
gluing theorem `hasLocallyConstantSplitting_union`, and the holomorphic-root theorem
`exists_global_mdifferentiable_root_of_splitting`; L3 remains.

**Local vs global separation.**

* **Purely local/analytic** (remains in `PlanarSchwarzKoebe`, `NormalFamilies`,
  `GreenPotential`, `GreenFunction`, plus the chart-level arguments):
  - planar complex analysis: disk automorphisms, Schwarz, Hurwitz/`logDeriv_tendsto`,
    Koebe growth;
  - local harmonic/Green potential theory: `GreenFamily`, `greenFunction`, harmonicity,
    `GreenFamilyLowerPoleBound`, barriers, near-pole local uniformizers;
  - non-cohomological patching: `NormalFamilies` diagonalization over
    `exists_countable_chartDisk_cover`, and `mdifferentiable_inv_of_injective_holo`
    (chartwise inverse function theorem).
* **Global/cohomological** (all isolated in `LocalToGlobal.lean`):
  - every locally constant cocycle split used by the uniformizer gluing;
  - gluing local holomorphic roots via a locally constant `ℤ/2ℤ` (or `μ_n`) cocycle;
  - the filled-disk-union / exhaustion theorem, stated directly as
    `HasLocallyConstantSplitting Ω_n` (Risk 1), not as a new path-homotopy or homology
    construction.

**Three obligations owned by the module.**

1. **Global uniformizer gluing (`GreenFunction` interface upgrade).  Landed.**  The
   named `HasLocallyConstantSplitting`/additive interfaces now live in
   `LocallyConstantCech.lean`, so `GreenUniformizerAtlas.exists_globalPhi` takes a
   splitting hypothesis on `Ω` instead of `[SimplyConnectedSpace Ω]`.  `GreenFunction`
   exposes `exists_global_uniformizer_of_splitting`; the old
   `exists_global_uniformizer` remains as the simply-connected corollary.  The import
   layering is `LocallyConstantCech → GreenFunction → LocalToGlobal →
   NoncompactExhaustion → NoncompactUniformization`, with `LocalToGlobal` not importing
   `NoncompactExhaustion`.  This decouples `GreenFunction`, `NoncompactExhaustion`, and
   `NoncompactUniformization` from how `HasLocallyConstantSplitting Ω_n` is proved.
2. **Global holomorphic roots (`BranchLogRoot` bridge).  Landed.**  For nonvanishing
   holomorphic `g : X → ℂ` on a complex manifold, local roots on canonical chart disks
   are produced with `Complex.exists_continuousOn_pow_eq` and upgraded to holomorphic
   roots with `PlanarSchwarz.differentiableOn_of_pow_eq`.  The overlap ratios form a
   locally constant `rootsOfUnity n ℂ` cocycle; splitting it and using the local
   constancy of the resulting `μ_n`-cochain gives the global holomorphic root.  This is
   packaged as `exists_global_mdifferentiable_root_of_splitting` and is the reusable
   root-gluing theorem for `PlanarSchwarzKoebe` and both cases of Package D.
3. **Exhaustion hole-filling theorem (Risk 1, primary target
   `HasLocallyConstantSplitting Ω_n`).**  Given `[SimplyConnectedSpace Y]`,
   `[NoncompactSpace Y]`, and a finite connected disk union `U_n`, define the filled domain
   `Ω_n := U_n ∪ ⋃ {K | K is a relatively compact connected component of Y \ U_n}`.
   `LocalToGlobal.lean` should own the topological theorem proving directly
   `HasLocallyConstantSplitting Ω_n` for this construction (the generic filled-disk-union
   formulation may be stated there for an arbitrary finite connected disk union, so the
   module does not need to import the full exhaustion package).  The planned tool is the
   cohomological/Čech argument described below, not a new path-homotopy contraction of
   `Ω_n`; `SimplyConnectedSpace Ω_n` is an optional independent target.  The existential
   package `exists_exhaustion_splitting` should bundle the construction of the nested
   `Ω_n`, including a boundary shape (for example piecewise-smooth/chart-disk collars)
   convenient for the cocycle extension argument, with the proof of
   `HasLocallyConstantSplitting Ω_n` for every `n`.

   **Landed infrastructure.**  `LocalToGlobal.lean` now defines
   `unboundedComplementaryComponents U` as the non-relatively-compact components of
   `(closure U)ᶜ`, `holeFilledCore U := univ \ ⋃ C ∈ unboundedComplementaryComponents U,
   closure C`, and `holeFilledDomain U p₀ := connectedComponentIn (holeFilledCore U) p₀`.
   It proves `U ⊆ holeFilledDomain U p₀` for preconnected open `U`, openness of the core
   and domain when the unbounded components are finite, connectedness, boundary control
   `frontier (connectedComponentIn (closure U)ᶜ y) ⊆ closure U`, and
   `finite_unboundedComplementaryComponents` when `closure U` has a relatively compact
   open neighbourhood `V` with `closure U ⊆ V` (this extra collar hypothesis is necessary:
   the raw set `unboundedComplementaryComponents U` is not finite for arbitrary `U`).
   The compact-closure lemma for `holeFilledDomain` is now also landed
   (`isCompact_closure_holeFilledDomain`, again under the relatively compact collar
   hypothesis); the explicit boundary description and above all
   `HasLocallyConstantSplitting ↥(holeFilledDomain …)` remain open.  The proposal's
   abelian 2-chain shortcut would require new 2-chain/homology machinery and only targets
   abelian coefficient groups; the current interface keeps arbitrary `G`.

**Preferred exhaustion strategy: cohomological, not homotopical.**  We want the local-to-
global route to use locally constant Čech cocycles and the existing splitting API, and
avoid building new homology/homotopy infrastructure such as path-homotopy on the filled
disk unions `Ω_n`.  The intended formalization organizes the work into three lemmas.

1. **Refinement (L1).**  If `{W_α}` refines `{V_i}` and every locally constant cocycle on
   `{W_α}` splits, then every locally constant cocycle on `{V_i}` splits.  Pull back the
   cocycle to `{W_α}`, split it there, and descend the splitting to `{V_i}` (a short
   refinement lemma in `LocalToGlobal.lean`).  This reduces the problem to connected
   chart-disk covers.
2. **Global holomorphic `n`-th roots (L2).**  Given nonvanishing holomorphic
   `g : Ω → ℂ` and `HasLocallyConstantSplitting Ω`, cover `Ω` by chart disks `D_i` and
   choose local holomorphic roots `h_i` on `D_i` using
   `Complex.exists_continuousOn_pow_eq` and `differentiableOn_of_pow_eq`.  On overlaps
   form the locally constant cocycle `c_ij = h_j / h_i` with values in
   `{z : ℂˣ | z ^ n = 1}` (equivalently `ℤ/nℤ`), split it as
   `c_ij = a_i⁻¹ * a_j`, and glue `h = h_i * a_i⁻¹` to obtain a global holomorphic
   `h` with `h ^ n = g`.  This is the root-gluing step used by `PlanarSchwarzKoebe` and
   Package D.
3. **Exhaustion splitting (L3).**  State `exists_exhaustion_splitting` cleanly in
   `LocalToGlobal.lean`: given a countable chart-disk cover of a connected, locally
   path-connected, simply connected, non-compact `Y` and a basepoint `p₀`, there exists a
   nested exhaustion `{Ω_n}` by relatively compact connected open sets containing `p₀`
   such that `HasLocallyConstantSplitting Ω_n` holds for every `n`.  Keeping the
   construction of `Ω_n` and its splitting property inside one existential theorem gives
   maximum freedom to choose the filled disk unions with chart-disk-collared boundaries.

**Why the cohomological picture suggests L3, and the exact subtlety.**  The motivating
argument is Mayer–Vietoris: for an open cover of `Y` by `Ω_n` and neighborhoods `F_1, ...,
F_k` of the unbounded components of `Y \ Ω_n`, the vanishing of `H¹(Y; G)` says that the
map from `H¹(Ω_n; G) ⊕ H¹(⋃_m F_m; G)` to `H¹(Ω_n ∩ ⋃_m F_m; G)` is injective.  Thus a
class on `Ω_n` is zero if its restriction to the collar `Ω_n ∩ ⋃_m F_m` agrees with the
restriction of a class coming from the `F_m`.  Since `U_n` is a finite union of chart
disks, one can aim to choose `Ω_n` (or a slight shrinking `Ω'_n ⋐ Ω_n`) so that there
are finitely many boundary collars and each `F_m ∩ Ω_n` is a connected chart-disk collar
around one end `E_m`.

The nontrivial step is **not** the injectivity in Mayer–Vietoris, but the assertion that
the required class on a collar extends to the end neighborhood `F_m`: that is, that
`H¹(F_m; G) → H¹(Ω_n ∩ F_m; G)` hits the class.  Simply connectedness of `Y` alone does
not make this formal: the boundary circle of a disk in `ℂ` is nontrivial in the exterior
neighborhood even though `H¹(ℂ; G) = 0`, and what makes the disk case work is precisely
that restriction from the exterior still hits the collar class.  Consequently L3 must
either prove the required extension/deformation statement for the chosen collars (using
the freedom in constructing `Ω_n`) or prove the splitting directly on the chart-disk
cover by the same cocycle calculation.  The Mayer–Vietoris/Seifert–van Kampen discussion
is mathematical guidance; the formalized statements should stay at the level of locally
constant Čech cocycles on covers and `HasLocallyConstantSplitting`, without introducing a
new singular homology, fundamental-group calculus, or path-homotopy development.

**Building Block A (landed) and what remains for L3.**  The two-set theorem
`hasLocallyConstantSplitting_union` proves that if `X = U ∪ V` with `U`, `V` open,
`U ∩ V` connected (which already includes nonemptiness), and both `U` and `V` have
`HasLocallyConstantSplitting`, then so does `X`.  The proof works purely on locally
constant Čech cocycles: split on `U` and `V`, form the discrepancy
`a_i^U (a_i^V)⁻¹` on `U ∩ V`, observe it is locally constant and hence constant because
`U ∩ V` is connected, adjust the `V`-splitting by that constant, and glue the two
cochains on each `W_i ∩ U` and `W_i ∩ V`.

This makes the remaining L3 route concrete (Building Block B): every canonical chart disk
is contractible (hence simply connected) and has `HasLocallyConstantSplitting`; finite
unions of chart disks attached along connected overlaps inherit it by
`hasLocallyConstantSplitting_union`.  The still-unproved part is filling holes: if
attaching a disk creates a disconnected overlap (closing a cycle), one must either adjoin
a finite chart-disk cover of the bounded complementary component so the overlap becomes
connected, or run the collar-extension argument on the shaped frontier.  The existential
`exists_exhaustion_splitting` signature keeps the construction of `Ω_n` free so this can
be arranged.  The module is present in the tree with the interface, L1, L2, Building
Block A, and holomorphic-root packaging; L3 is the remaining topological obligation.
Continue with Building Block B early so that Risk 1 and the `GreenFunction` monodromy
gluing have a single, testable interface.

**Option 1 experiment (inductive union/chain).**  The first round of the Option 1
experiment has landed.  `perronChartDisk_homeomorph_ball` identifies a canonical chart
disk with a planar ball, and `hasLocallyConstantSplitting_perronChartDisk` proves its
splitting property via contractibility.  Splitting is invariant under homeomorphisms
(`hasLocallyConstantSplitting_of_homeomorph`), which yields the ambient-subset union
version `hasLocallyConstantSplitting_union_sets`.  Finally
`hasLocallyConstantSplitting_chainPrefix` proves that for open sets `U n` each having
splitting, if every `U (n + 1)` meets the recursive prefix `chainPrefix U n` in a
connected set, then every prefix `chainPrefix U n` has splitting.  The remaining geometric
input is precisely the disconnected-overlap/hole-filling step: constructing a finite
chart-disk chain whose successive overlaps are connected, or adjoining a finite chart-disk
cover of the newly bounded complementary component when an overlap disconnects.  That is
the next experiment for L3.

**Why Option 2 was not chosen for this round.**  The direct Čech extension picture still
has to prove that a cocycle restricts to a split cocycle on each boundary collar (or
equivalently the needed extension/collar statement).  That is the same no-hole topology as
L3, not a generic cocycle formalization; the Mayer–Vietoris injectivity part is already
captured abstractly by the union/extension lemmas and is not the bottleneck.  So Option 1
gives the lower-overhead Lean route for the next step.

## 2. Work packages

The order below is dependency-driven.  Each package has a clear interface and can be built
independently of the uniformization assembly, except that Package L is the shared
local-to-global interface layer consumed by Packages B–D.

### 2.0 Package L: local-to-global cohomology (`LocalToGlobal.lean`)

Suggested module: `LocalToGlobal.lean`, extending `LocallyConstantCech.lean`; see §1.6 for
the proposed interface and the local/global separation.  **Status: interface, additive
transfer, L1, L2, Building Block A, holomorphic-root packaging, and the `GreenFunction`
interface upgrade are landed; the full exhaustion theorem L3 (Building Block B) is
outstanding.** This package owns the only global-topology obligations of Part 2.

1. **Splitting interface.  Landed.**  Group-valued `HasLocallyConstantSplitting`, its
   additive twin `HasLocallyConstantAddSplitting`, the elimination lemmas, and the
   simply-connected constructors live in `LocallyConstantCech.lean`; the additive
   interface is obtained from the group interface via `Multiplicative`.
2. **`GreenFunction` interface upgrade.  Landed.**  `GreenUniformizerAtlas.exists_globalPhi`
   takes `HasLocallyConstantSplitting Ω`; `exists_global_uniformizer_of_splitting` is the
   splitting version and `exists_global_uniformizer` remains its simply-connected
   corollary.
3. **Global holomorphic roots.**  From local holomorphic roots on chart disks, form the
   locally constant `ℤ/2ℤ` or `μ_n` cocycle and split it to obtain a global holomorphic
   `h` with `h ^ 2 = g` (or `h ^ n = g`).  This is the root-gluing theorem consumed by
   Package A and both cases of Package D.  This is landed as
   `exists_global_mdifferentiable_root_of_splitting` (with the abstract cocycle step
   `exists_global_root_of_splitting`).
4. **Filled-disk-union splitting (Risk 1, cohomological target).**  For a finite connected
   disk union `U_n`, prove `HasLocallyConstantSplitting Ω_n` directly for the filled
   exhaustion domain `Ω_n` defined in Package B.  Building Block A, the Option 1
   chart-disk/chain induction lemmas, and the hole-filled domain point-set core are
   landed; the remaining step is the splitting/hole-filling/disconnected-overlap
   construction (and the bundled existential exhaustion theorem L3 of §1.6).  Keep the
   generic topological theorem in `LocalToGlobal.lean`; Package B only supplies the
   concrete `Ω_n`.  This is the primary target; `SimplyConnectedSpace Ω_n` is optional and
   no new homology/homotopy machinery (in particular no path-homotopy on filled disk
   unions) is part of this route.

### 2.1 Package A: planar toolkit and normal families

Suggested modules: `PlanarSchwarzKoebe.lean` (or a small pair
`SchwarzTools.lean` + `KoebeGrowth.lean`) and `NormalFamilies.lean`.

**Status.** Items 1, 3, and 4 have landed in `PlanarSchwarzKoebe.lean`,
`KoebeGrowth.lean`, and `GronwallArea.lean` (including the unconditional Koebe growth
theorem via the repaired `GronwallArea.lean`).  Item 2's local holomorphic-root holomorphy
is present (`differentiableOn_of_pow_eq`, `differentiableOn_of_sq_eq`); the global
cocycle-level `√g` gluing has landed in `LocalToGlobal.lean` as
`exists_global_mdifferentiable_root_of_splitting`.  Item 5, the diagonal normal-family
extraction in `NormalFamilies.lean`, is still outstanding.

1. **Disk automorphisms and Schwarz wrappers.**
   * Define, for `0 < R` and `a ∈ ball 0 R`, the standard automorphism
     `diskAut a : ℂ → ℂ` (scale the unit-disk formula
     `z ↦ (z - a)/(1 - conj a z)` by `R`); prove it maps `ball 0 R` into itself,
     sends `a` to `0`, is an involution, and has explicit derivative at `a` and `0`.
   * Thin wrappers around Mathlib Schwarz:
     `schwarz_deriv_le_radius_ratio` and `schwarz_eq_identity_of_eq_radius`:
     if `h : ball 0 r → ball 0 R` is holomorphic, `h 0 = 0`, `h' 0 = 1`, then `r ≤ R`;
     if `r = R`, then `h = id`.
     Proofs are direct applications of `Complex.norm_deriv_le_div_of_mapsTo_ball` and
     `Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div`.
2. **Square-root / nonvanishing trick.**
   * Bridge `SimplyConnectedSpace Y` to `IsSimplyConnected (univ : Set Y)` (via the
     subtype homeomorphism), so `Complex.exists_continuousOn_pow_eq` applies to functions on
     `Y`.
   * Upgrade a continuous root `h` with `h ^ 2 = f` and `f` nonvanishing to a holomorphic
     root on an open set (`h = f / h`).  This is the exact pattern already visible in
     `RiemannMapping.exists_injective_not_dense_image_deriv_ne_zero`.
   * Package the standard normalization: from a simply connected planar domain
     `U ⊊ ℂ` and a point `a ∉ U` one can produce an injective holomorphic map into a
     bounded ball (using `Complex.exists_mapsTo_unitBall_injOn_deriv_ne_zero` plus a disk
     automorphism and scaling); record the derivative at the basepoint explicitly.
3. **Hurwitz theorem via `TendstoLocallyUniformlyOn.logDeriv_tendsto`.**
   * State and prove: if `f_n : U → ℂ` are injective holomorphic and `f_n → f` locally
     uniformly on a connected open `U`, and `f` is nonconstant (e.g. `f'(z₀) ≠ 0`), then
     `f` is injective.  For Riemann-surface domains it suffices to prove the planar
     version on chart balls and transfer by charts.
   * Minimal proof route (no general Rouché needed): suppose `f(a) = f(b)` with `a ≠ b`.
     Set `h_n(z) = f_n(z) - f_n(b)` and `h(z) = f(z) - f(b)`.  Choose `r > 0` so that
     `b ∉ closedBall a r` and `h` has no zeros on `closedBall a r \ {a}`.  Injectivity
     makes `h_n` nonzero on `closedBall a r` for all large `n` (indeed for all `n`),
     so by Cauchy's theorem `(2πi)⁻¹ ∮_{|z-a|=r} h_n'/h_n = 0`.  By
     `TendstoLocallyUniformlyOn.logDeriv_tendsto` this integral tends to
     `(2πi)⁻¹ ∮_{|z-a|=r} h'/h`, which equals the zero order `m ≥ 1` of `h` at `a`
     (write `h(z) = (z-a)^m g(z)` with `g` nonvanishing).  Contradiction.
   * This reuses `Mathlib/Analysis/Complex/LocallyUniformLimit.lean` and the existing
     Cauchy circle-integral API; only the small zero-count identity needs a new lemma.
4. **Koebe growth theorem.**
   * Target statement (enough for the plan):
     for univalent `h : ball 0 1 → ℂ` with `h 0 = 0` and `h' 0 = 1`,
     `‖h z‖ ≤ ‖z‖ / (1 - ‖z‖)^2`.
   * Proof route: the area theorem/Gronwall inequality for the exterior map
     `w ↦ 1/h(1/w) = w + b_0 + b_1/w + ...` gives `∑ n ‖b_n‖^2 ≤ 1`, in particular the
     Bieberbach bound `‖a_2‖ ≤ 2`; then use the Koebe transform
     `g_z(w) = (h((z+w)/(1+conj z w)) - h z)/((1-‖z‖^2) h'(z))`
     (univalent normalized on the unit disk) and apply the bound to its second
     coefficient to obtain the growth estimate.  The area computation uses only planar
     Lebesgue measure and power-series coefficients; it is not present in Mathlib and is
     the largest single analytic estimate in Part 2.
   * Only the growth bound on univalent maps from a disk is needed; do not aim for the
     full Bieberbach conjecture or Koebe 1/4 theorem.
5. **Normal-family theorem on non-compact manifolds.**
   * State: a family `F ⊆ (X → ℂ)` of holomorphic functions locally uniformly bounded on a
     complex manifold `X` has a sequence converging locally uniformly to a holomorphic
     function.
   * Proof using existing assets: take the countable chart-disk cover from
     `exists_countable_chartDisk_cover`; on each disk and each radius choose compact
     convex subdisks, use `CechMontel.isCompact_closure_restrict_bddHolo_of_compact` to
     extract convergent subsequences, and diagonalize over a countable nested exhaustion
     of compacts.  The limit is analytic by
     `CechMontel.analyticOn_of_tendstoLocallyUniformlyOn`; derivative convergence is
     `Mathlib.Analysis.Complex.LocallyUniformLimit.TendstoLocallyUniformlyOn.deriv`.
   * Variants needed for Part 2: a version for sequences with locally bounded norms on
     `Y`, and a version on a bounded planar domain `U ⊆ ℂ` used in the Case 1/2
     surjectivity arguments.
   * This package is new infrastructure; `CechMontel` currently packages scalar Montel
     compactness but not subsequence extraction on a non-compact base.

### 2.2 Package B: exhaustion and barriers

Suggested modules: `FrontierBarrier.lean`, `ExhaustionGreenWitness.lean`,
`ChartDiskBarriers.lean`, with `NoncompactExhaustion.lean` as the thin top-level
assembly/facade (imports `UniversalCover`, `LocalToGlobal`, and the three submodules).

**Status: partially implemented.**  The countable cover source
(`exists_countable_chartDisk_cover`) is available.  The barrier/Perron layer is split
across `FrontierBarrier.lean`, `ExhaustionGreenWitness.lean`, and
`ChartDiskBarriers.lean`, with `NoncompactExhaustion.lean` as a thin facade.  The
`FrontierBarrier` interface (with chart-harmonic `-barrier`), the
`HarmonicOnCharts` predicate and locality helpers, the non-circular barrier-decay theorem
`tendsto_greenFunction_zero_of_frontier_barrier_of_lowerBound` (which takes a
`GreenFamily` member `u₀` bounded below on the barrier neighbourhood and glues
`max u₀ (-C * barrier)` into a new `GreenFamily` member, avoiding any a priori boundary
regularity of `greenFunction`), and the explicit chart-disk
`GreenFamilyLowerPoleBound` witness `greenFamilyLowerPoleBound_perronChartDisk`, together
with the exterior-disk and slit-plane `FrontierBarrier` constructors
`frontierBarrier_of_exteriorDisk` and `frontierBarrier_of_slit`.  The barrier reduction
`frontier_holeFilledDomain_exists_frontierBarrier` (and its disjoint variant) now turns a
local `LocalBarrierWitness` at every point of `frontier U` into barriers on
`frontier (holeFilledDomain U p₀)`.  The Green-family gluing theorem
`greenFamilyLowerPoleBound_of_gluingData` and the bounded Perron family
`perronFamilyWithBound` are also landed.  The nested filled-disk exhaustion `Ω_n` as data,
deriving `LocalBarrierWitness` for actual finite unions of chart disks (single-disk
tangent exterior disk / multi-disk slit / generic-position cusp handling), and the
final gluing instantiation on `Ω_n` remain to be built.  The barrier bump, the uniform
`α < 1`, the uniform negative gap `β`, the two-radius comparison, the scalar feasibility
choice and the final gluing assembly on a general connected `Ω` are now all landed
(`greenFamilyLowerPoleBound_of_perronFamilyWithBound_of_barrier`).  The remaining gaps
are: deriving the local squared-norm inequality from the chart transition/Taylor
expansion (`exteriorDiskBarrierWitness_of_local_norm_sq` is the consuming interface),
the multi-disk corner/generic-radius witness, and the nested exhaustion geometry from the
countable chart-disk cover.

1. **Countable disk cover.**  Reuse `exists_countable_chartDisk_cover` on `Y` (it needs
   `[SecondCountableTopology Y]`; the universal cover gets this from
   `UniversalCoverConstruction.carrierSecondCountable`).
2. **Nested connected disk unions.**  Fix a basepoint `p₀`.  Choose a finite connected union
   `U_n` of cover disks containing `closure Ω_{n-1} ∪ D_n` (connect new disks to the old
   union by chains of overlapping chart disks; use connectedness of `Y`).  Define `Ω_n` by
   adjoining to `U_n` all relatively compact connected components of `Y \ U_n`.  Prove:
   * each `Ω_n` is open, connected/preconnected, relatively compact, and nested;
   * `⋃_n Ω_n = Y`;
   * `Ω_0` contains a chosen chart disk `perronChartDisk p₀ r₀` around `p₀`.
3. **Splitting of `Ω_n` (owned by Package L).**  This is the topological core, but its
   proof lives in `LocalToGlobal.lean` (§1.6 and §2.0), not in this exhaustion module.  The
   planned route is the cohomological/Čech argument of §1.6, proving
   `HasLocallyConstantSplitting Ω_n` directly for the filled domain via the refinement
   lemma L1, root gluing L2, and the bundled existential exhaustion theorem L3.  This
   replaces a path-partition/chart-disk homotopy proof of `SimplyConnectedSpace Ω_n`;
   `NoncompactExhaustion.lean` only defines `Ω_n` (or consumes the bundled construction)
   and calls the splitting theorem from `LocalToGlobal.lean`
   (`exists_exhaustion_splitting`).  `SimplyConnectedSpace Ω_n` remains optional and can
   be pursued separately, then plugged into
   `hasLocallyConstantSplitting_of_simplyConnected`.
4. **Frontier barriers.**  For every `ζ ∈ frontier Ω_n`, choose a cover disk `D_k` whose
   boundary circle passes through `ζ` on the exterior/unbounded side and construct an
   explicit local logarithmic exterior-disk barrier using the canonical chart coordinate
   and `log ‖z - c‖ / R` (the same sign convention as `poleHarm`/`GreenPotential`).
   Assemble a global continuous barrier supported in `closure Ω_n` with `b ζ = 0` and
   `b ≤ 0` on `closure Ω_n`.
5. **Green-family nonemptiness and `GreenFamilyLowerPoleBound` (new, explicit).**
   Fix `0 < r₀ < r₁ ≤ 1` with `perronChartDisk p₀ r₁ ⊆ Ω`; write `D_j =
   perronChartDisk p₀ r_j` and `A = Ω ∖ closure D₀`.  Solve the bounded Perron Dirichlet
   problem on `A` with boundary value `1` on `∂D₀` and `0` on `∂Ω` (the constant
   sub/supersolutions make the Perron family nonempty), obtaining a harmonic
   `ω : A → [0,1]`.  By the strong maximum principle on the connected component of `A`
   containing `∂D₁`, `M := sup_{∂D₁} ω < 1`.  Put `L = log(r₁/r₀) > 0`,
   `C = 2L/(1-M)`, and choose `K` with `C M < K < C - L`; define
   `u₀ = log(‖e₀ - e₀p₀‖/r₁) - K` on `closure D₀ \ {p₀}`,
   `u₀ = max(log(‖e₀ - e₀p₀‖/r₁) - K, -C ω)` on `D₁ \ closure D₀`, and
   `u₀ = -C ω` on `Ω \ D₁`.  Near `∂D₀` (and in particular near `p₀`) this has
   `u₀ - log‖e₀ - e₀p₀‖ = -log r₁ - K`, giving a `GreenFamilyLowerPoleBound`; near
   `∂D₁` it equals `-C ω` so it is subharmonic across the gluing boundary; and `u₀ < 0`
   on `Ω \ {p₀}`.  Thus `u₀ ∈ GreenFamily Ω p₀ r₀` and supplies the hypothesis needed by
   `exists_global_uniformizer_of_splitting` (or its simply-connected corollary).
   Existing ingredients: `SubharmonicOnPlanar.le_of_frontier`,
   `poissonModifySurface_subharmonicOnCharts`, `GreenFamily.max_mem`,
   `GreenFamily.poissonModify_mem`, `greenFunction_harmonicOn`,
   `perron_harmonicOn`.  **Acceptance criterion:** construct
   `GreenFamilyLowerPoleBound Ω_n p₀ r₀` (not merely `Nonempty`) for every `n`.

   **Progress and correction.**  The chart-disk case is now landed as
   `greenFamilyLowerPoleBound_perronChartDisk` in `NoncompactExhaustion.lean`: for
   `Ω = perronChartDisk p₀ r₀`, the function
   `u₀ p = poleHarm p₀ p - log r₀` on `Ω` and `0` outside `Ω` belongs to
   `GreenFamily Ω p₀ r₀` and satisfies the lower pole bound with constant `log r₀`.  This
   is the only currently proved construction.  The proposal's elementary cutoff
   `log(r₀ / ‖e₀·‖)` is **not** a member of `GreenFamily` (wrong sign; members are
   nonpositive and the positive cutoff is the positive Green function, not a Green-family
   member), and cutting a nonpositive logarithmic function off at `∂D₀` fails
   subharmonicity across `∂D₀` inside a larger domain.  Hence the Perron construction
   above is genuinely required on `Ω_n`; this remains open.
6. **Barrier decay via the maximum principle (interface repair).**  Once a member `u₀`
   with the logarithmic pole is available, do **not** put `c * b` into `GreenFamily`.
   **Landed (non-circular replacement):** `NoncompactExhaustion.lean` defines
   `FrontierBarrier Ω q` with fields `nhd`, `isOpen_nhd`, `mem_nhd`,
   `isCompact_closure_nhd`, `barrier`, `continuousOn`, `barrier_self`, `nonneg_on`,
   `pos_on_frontier`, and `neg_harmonic : HarmonicOnCharts (nhd ∩ Ω) (fun p => -barrier)`.
   It also defines `HarmonicOnCharts`, proves its conversion to `SubharmonicOnCharts`, and
   proves the non-circular theorem
   `tendsto_greenFunction_zero_of_frontier_barrier_of_lowerBound`.  That theorem takes
   `hu₀ : ∃ u₀ ∈ GreenFamily Ω p₀ r₀, ∃ K, ∀ p ∈ B.nhd ∩ Ω, -K ≤ u₀ p` and
   `hB_disj : ∀ p ∈ perronChartDisk p₀ r₀, p ∉ B.nhd`.  The proof chooses
   `C = 2 (max K 0 + 1) / c` and defines
   `v = max u₀ (-C * barrier)` on `nhd ∩ Ω` and `v = u₀` elsewhere.  On a neighbourhood
   `V` of the compact barrier frontier where `barrier ≥ c/2`, one has
   `-C * barrier < u₀`, so `v = u₀` across the boundary of `nhd ∩ Ω`; chart-harmonicity
   of `-barrier` and `SubharmonicOnCharts.max` give `v ∈ GreenFamily Ω p₀ r₀`.  Hence
   `G ≤ -v ≤ C * barrier` on `nhd ∩ Ω`, and `barrier → 0` at `q` gives `G → 0`.  In
   particular neither an a priori bound nor upper semicontinuity of `G` at the frontier is
   required (the earlier `hGusc` hypothesis was circular, since it already implied the
   conclusion).  The `FrontierBarrier` constructors
   `frontierBarrier_of_exteriorDisk` and `frontierBarrier_of_slit`, the local barrier
   reduction `frontier_holeFilledDomain_exists_frontierBarrier` (and its disjoint
   variant), the Green-family gluing theorem `greenFamilyLowerPoleBound_of_gluingData`,
   and the bounded Perron family `perronFamilyWithBound` are now proved.  The remaining
   obligations are deriving the local geometric witnesses for actual finite unions of
   chart disks, instantiating the Perron gluing inequalities on `Ω_n`, and verifying
   `hB_disj` by choosing the barrier neighbourhood disjoint from the fixed pole chart
   disk.  The conclusion feeds `isProperMap_uniformizer_of_boundary`.

### 2.3 Package C: exhaustion uniformizers and radii

Suggested module: `NoncompactUniformization.lean`.

**Status: not yet implemented.**  The normalized-radius and case-split argument below
depends on the completion of `LocalToGlobal.lean`, `NormalFamilies.lean`, and
`NoncompactExhaustion.lean`.

1. For each `Ω_n`, apply `GreenFunction.exists_global_uniformizer_of_splitting` (with
   `Ω = Ω_n`, `p₀ ∈ Ω_0`, a fixed small chart radius `r₀` around `p₀`, and the splitting
   `HasLocallyConstantSplitting Ω_n` supplied by Package L; if
   `SimplyConnectedSpace Ω_n` is available, use the `exists_global_uniformizer` corollary
   via `hasLocallyConstantSplitting_of_simplyConnected`) to obtain the global uniformizer
   `Φ_n`.
2. Use `uniformizer_maps_ball` and the barrier decay plus
   `isProperMap_uniformizer_of_boundary` to get properness; then
   `uniformizer_injective_and_holomorphic_inverse_of_green` gives a biholomorphism
   `Φ_n : Ω_n ≃ B(0,1)` (as a homeomorphism with holomorphic inverse) with
   `Φ_n(p₀) = 0` and nonzero derivative `d_n = deriv (Φ_n ∘ e₀⁻¹)(c₀)`.
   Normalize `f_n = Φ_n / d_n` (as a complex scalar on the target); then
   `f_n : Ω_n ≃ B(0,R_n)` with `f_n(p₀) = 0`, `(f_n ∘ e₀⁻¹)'(c₀) = 1`, and
   `R_n = 1 / ‖d_n‖`.  Record the chart derivatives carefully:
   `deriv (f_n ∘ e₀⁻¹) c₀ = 1` in the canonical coordinate at `p₀`.
3. For `m ≤ n`, `g_{m,n} = f_n ∘ f_m⁻¹ : B(0,R_m) → B(0,R_n)` has
   `g(0) = 0` and `g'(0) = 1`.  Apply the Schwarz wrapper from §2.1 to get
   `R_m ≤ R_n`; `(R_n)` is monotone nondecreasing and has a limit `R ∈ (0,∞]`.
4. Note for the record: the derivative normalization requires a source coordinate chart
   and a destination scaling; make these explicit in the module to avoid sign/coordinate
   mistakes.

### 2.4 Package D: the two cases

1. **Case `sup R_n = R < ∞` (disk case).**
   * On every `Ω_m`, `‖f_n‖ ≤ R` for all `n ≥ m` (since `f_n(Ω_n) ⊆ B(0,R_n) ⊆ B(0,R)`),
     and the finitely many initial terms are bounded on `closure Ω_m`; so the family is
     locally uniformly bounded.  Apply the normal-family theorem of §2.1 to extract a
     subsequence converging locally uniformly on `Y` to `f : Y → B(0,R)`.
   * Derivative convergence (`TendstoLocallyUniformlyOn.deriv`) gives
     `f(p₀) = 0` and `(f ∘ e₀⁻¹)'(c₀) = 1`.
   * Hurwitz (§2.1) gives injectivity of `f`.
   * Surjectivity `f(Y) = B(0,R)`: the recommended minimal route is the standard
     square-root/extremality argument: if `a ∈ B(0,R) \ f(Y)`, compose with a disk
     automorphism sending `a` to `0`, take a holomorphic square root on the simply
     connected `Y` (using the `LocalToGlobal.lean` root-gluing theorem with
     `HasLocallyConstantSplitting Y` from `hasLocallyConstantSplitting_of_simplyConnected`,
     or `Complex.exists_continuousOn_pow_eq` plus the same holomorphy/root glue), compose
     with a disk automorphism and rescale to derivative `1`.  This produces an injective
     holomorphic `F : Y → B(0,R')` with `F(p₀)=0`, `F'(p₀)=1`, and `R' < R` (strictly,
     because the square-root/automorphism construction increases the derivative in the
     unit-disk normalization); comparing `F` with `f_m` via Schwarz gives `R_m ≤ R'` for
     all `m`, hence `R ≤ R' < R`, contradiction.
     This avoids needing a separately proved Riemann mapping theorem for `f(Y)`.  If the
     alternative route via `GreenFunction` on `f(Y)` is preferred, note that it needs
     `GreenFamily.Nonempty` and barriers for the arbitrary planar domain `f(Y)` (an
     additional regularity assumption), so it is not the minimal plan.
   * Conclude `f : Y ≃ B(0,R) ≃ B(0,1)` (scale by `1/R`) with holomorphic inverse.  The
     inverse is holomorphic because an injective holomorphic map between Riemann surfaces
     is locally biholomorphic by the inverse function theorem and the local inverses glue
     (use `mdifferentiableAt_inv_of_regular` / the local-homeomorphism API in
     `DegreeOneHolo.lean`; a small general lemma `mdifferentiable_inv_of_injective_holo`
     is needed and reusable).
2. **Case `R_n → ∞` (plane case).**
   * Fix `m`.  The maps `φ_n = f_n ∘ f_m⁻¹ : B(0,R_m) → ℂ` are univalent with
     `φ_n(0)=0`, `φ_n'(0)=1`.  Rescale to the unit disk and apply Koebe growth (§2.1) to
     bound `‖φ_n(w)‖` on every compact `K ⊂ B(0,R_m)` independently of `n`.  Pull back by
     `f_m` to get local boundedness of `{f_n}` on every compact subset of `Y`.
   * Apply the normal-family theorem to extract a locally uniform limit
     `f : Y → ℂ`; derivative convergence gives `f(p₀)=0`, `f'(p₀)=1`; Hurwitz gives
     injectivity.
   * Surjectivity `f(Y) = ℂ`: if `a ∉ f(Y)`, translate `z ↦ z - a` so `0` is omitted.
     On the simply connected open planar domain `f(Y)` (or directly on `Y`), use the
     `LocalToGlobal.lean` root-gluing theorem (with the splitting of `Y`, or of the
     simply connected domain `f(Y) - a`) to obtain the nonvanishing square root
     `√(f(z)-a)`; it maps into a bounded disk, and a disk automorphism/rescaling +
     derivative normalization gives an injective map `Y → B(0,ρ)` with derivative `1` at
     `p₀`.  Comparing with `f_m` by Schwarz gives `R_m ≤ ρ` for all `m`, contradicting
     `R_m → ∞`.  The existing `Complex.exists_mapsTo_unitBall_injOn_deriv_ne_zero` is
     directly applicable to the open simply connected planar domain `f(Y) - a`; only the
     final automorphism/scaling normalization is new.
3. **Assembly.**  Combine the two cases into `noncompact_uniformization` (§0).  In the
   disk case, also record the radius `R = sup R_n` if useful for later normalization.

## 3. Part 3: quotient uniformization (after Part 2)

Suggested module: `QuotientUniformization.lean` (later).

* Given compact connected Riemann surface `X`, take the universal cover
  `U := pathUniversalCover` from `UniversalCover.lean`.  If `U.space` is compact, Part 1
  gives `U.space ≃ₜ OnePoint ℂ`; otherwise Part 2 gives `U.space ≃ₜ 𝔻` or `ℂ`.
* The deck group `Covering.DeckTransformationGroup U` acts freely and properly
  discontinuously; quotienting the model by the deck group yields `ℂ/Λ` and `ℍ/Γ`
  classifications.  Existing API: `IsCoveringMap`, `deck`, `proj_smul`, quotient topology
  and `UniversalCover` instance fields; missing: proper-discontinuous action packaging,
  quotient complex-manifold structure, and the classification of discrete subgroups of
  `Aut(𝔻)`/`Aut(ℂ)`.
* This part is out of scope until the noncompact theorem and the disk/plane classification
  are green.

## 4. Suggested module order and acceptance criteria

1. **`LocalToGlobal.lean`** (new; extends `LocallyConstantCech.lean`):
   `HasLocallyConstantSplitting` and additive twin, splitting-from-simply-connected
   wrapper, the `GreenFunction` splitting interface
   (`exists_global_uniformizer_of_splitting` and corollary), the global holomorphic-root
   gluing theorem, and the generic filled-disk-union/exhaustion topology theorem for
   Risk 1.  Start this early: it is the only global-topology module and decouples
   `GreenFunction` and the exhaustion package from the proof of simple connectivity.
2. **`PlanarSchwarzKoebe.lean`** (or split into `SchwarzTools.lean` and `KoebeGrowth.lean`):
   disk automorphisms, Schwarz wrappers, square-root holomorphy (consuming the root-gluing
   theorem from `LocalToGlobal` when using cocycle gluing), Rouché/zero-counting,
   Hurwitz, Koebe growth.  Build and verify independently; no manifold theory needed except
   optional transfer of Hurwitz to chart balls.
3. **`NormalFamilies.lean`**: diagonal Montel subsequence theorem on a countable
   chart-disk cover, locally uniform limit analytic and derivative convergence.  Verify
   against `CechMontel.isCompact_closure_restrict_bddHolo_of_compact` and `BddHolo`.
4. **`FrontierBarrier.lean` / `ExhaustionGreenWitness.lean` /
   `ChartDiskBarriers.lean`** (with `NoncompactExhaustion.lean` as the thin assembly
   facade): barrier geometry, Perron pole witness and gluing, chart-transition barrier
   witnesses; then countable cover, nested filled disk unions, consumption of the
   `LocalToGlobal` splitting/simple-connectivity theorem, and the final barrier/decay
   instantiation on the exhaustion domains.
5. **`NoncompactUniformization.lean`**: uniformizers on `Ω_n` via the splitting interface,
   normalized radii, Schwarz monotonicity, Hurwitz/Montel limits, disk/plane dichotomy,
   final `noncompact_uniformization`.
6. **`QuotientUniformization.lean`**: only after steps 1–5.

Acceptance tests:
* no `sorry`, `admit`, new axioms, `opaque`, `unsafe`, `implemented_by`, or `native_decide`;
* targeted module builds under the two-minute limit (`cd lean && timeout 115 lake build
  Reserve.RiemannSurface.<Module>`), no tree-wide build without permission;
* `#print axioms` on `HasLocallyConstantSplitting`-splitting theorems,
  `exists_global_uniformizer_of_splitting`, `noncompact_uniformization`, and the
  barrier/exhaustion lemmas reports only `propext`, `Classical.choice`, `Quot.sound`;
* keep `Uniformization.md`, `PLAN.md`, and this note aligned as packages land.

## 5. Risk register

* **Highest risk:** `HasLocallyConstantSplitting Ω_n` for the filled disk-union
  exhaustion.  The primary target is the direct cohomological/Čech splitting statement
  (L1–L3 in §1.6), not `SimplyConnectedSpace Ω_n` via a new path-homotopy proof; do not
  build new homology/homotopy infrastructure on the filled disk unions.  The interface,
  L1, L2, Building Block A (`hasLocallyConstantSplitting_union`), additive transfer,
  holomorphic-root gluing, and the hole-filled-domain point-set core (definitions,
  openness, connectedness, boundary control, and finiteness under a relatively compact
  collar) have landed with clean axioms, as have the Option 1 base/chain tools
  (`hasLocallyConstantSplitting_perronChartDisk`,
  `hasLocallyConstantSplitting_union_sets`, `hasLocallyConstantSplitting_chainPrefix`).
  L3 (Building Block B: the actual splitting theorem for the filled domain) is the
  remaining hard step.  The substantive
  point is the collar/end extension in L3: simply connectedness of `Y` gives vanishing of
  the global cohomology class, but the required extension of a class from a collar to the
  corresponding end neighborhood is not automatic and must be proved for the chosen
  construction of `Ω_n`.  Bundle the construction of `Ω_n` and its splitting property in
  `exists_exhaustion_splitting` so the boundary can be shaped (for example into finitely
  many connected chart-disk collars) for the cocycle argument.  The proposal's abelian
  2-chain shortcut cannot be used with the arbitrary-group interface without new
  homology/2-chain infrastructure, and the interface keeps arbitrary `G`.  Start this
  early in `LocalToGlobal.lean` (§2.0), before investing in the analytic packages, because
  a change in the exhaustion design propagates to barriers.  The interface
  `HasLocallyConstantSplitting Ω_n` is exactly what `GreenFunction` needs, so monodromy
  gluing no longer waits for simple connectivity.  If `SimplyConnectedSpace Ω_n` becomes
  available, it plugs into `hasLocallyConstantSplitting_of_simplyConnected`.
* **Second risk:** `GreenFamily.Nonempty`/`GreenFamilyLowerPoleBound` and the barrier
  interface.  The Green family has been patched to its one-sided pole bound (the old
  two-sided bound made large-domain families empty).  The chart-disk case of
  `GreenFamilyLowerPoleBound` is now proved
  (`greenFamilyLowerPoleBound_perronChartDisk`); the remaining work is the general
  Perron construction in B.5 for the exhaustion domains.  The maximum-principle barrier
  comparison is now implemented as
  `tendsto_greenFunction_zero_of_frontier_barrier_of_lowerBound` in
  `NoncompactExhaustion.lean`; it is non-circular, takes a `GreenFamily` member `u₀`
  bounded below on the barrier neighbourhood, and glues `max u₀ (-C * barrier)` into a new
  `GreenFamily` member, so no a priori boundary regularity of `greenFunction` is needed.
  The old `tendsto_greenFunction_zero_of_barrier` hypothesis `c * b ∈ GreenFamily` should
  not be used.  **Sign warning:** `GreenFamily` members are
  nonpositive with a `-∞` logarithmic pole and `greenFunction = - sSup GreenFamily`; the
  proposed positive cutoff `log(r₀/‖e₀·‖)` is not a member.
* **Local-to-global boundary:** all cocycle splitting, root gluing, and exhaustion
  topology are owned by `LocalToGlobal.lean`; analytic modules (`GreenFunction`,
  `GreenPotential`, `PlanarSchwarzKoebe`, `NormalFamilies`) must consume the interface
  rather than re-proving monodromy.  Keep the import direction acyclic:
  `LocallyConstantCech → GreenFunction → LocalToGlobal → NoncompactExhaustion →
  NoncompactUniformization` (with `PlanarSchwarzKoebe` allowed to import `LocalToGlobal`
  for the root-gluing theorem).  Preferred placement: put the named
  `HasLocallyConstantSplitting`/additive interface at the bottom of
  `LocallyConstantCech.lean` (or at the top of `LocalToGlobal.lean` before importing
  `GreenFunction.lean`), so `GreenFunction` can name it directly without a cycle; re-export
  it and the `exists_global_uniformizer_of_splitting` wrapper from `LocalToGlobal.lean`.
* **Third risk (now landed):** Rouché/Hurwitz and the Koebe area estimate were isolated
  in Package A and are now present in `PlanarSchwarzKoebe.lean`, `KoebeGrowth.lean`, and
  `GronwallArea.lean`.  The remaining planar infrastructure risk is the diagonal
  normal-family extraction in `NormalFamilies.lean`.
* **Circularity trap:** do not use the Riemann Mapping Theorem or Green uniformization for
  an arbitrary planar domain `f(Y)` in the Case 1 surjectivity proof unless that domain's
  Green-family nonemptiness/regularity is separately proved.  The square-root/extremality
  argument avoids this circularity.
* **Asset naming:** `Mathlib/Analysis/Complex/RiemannMapping.lean` is only a partial
  development; do not cite it as the full Riemann Mapping Theorem.

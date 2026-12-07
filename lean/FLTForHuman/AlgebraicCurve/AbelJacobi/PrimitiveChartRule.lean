/-
A primitive along a path lying in one chart, read off the chart at a single place.

The statement is transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof body is the port's.

Pin `P2M/Sol/S_AlgebraicCurve_isPrimitiveAlong_comp_extChartAt_of_hasDerivAt_readDifferential.lean`
is carried as its headline: on a path `γ` inside an open set `U` contained in the source of the
chart at `v`, with the form of nonnegative order on `U`, the coefficient and the coordinate of `v`
integral on `U`, and `Φ` a local primitive of the reading of the form in the chart at `v`, the
composite `t ↦ Φ (chart_v (γ t))` is a primitive of the form along `γ`.  The route is the chain
rule for the reading of a differential across a change of charts
(`readDifferential_change`): at each `t₀` the reading in the chart at `γ t₀` is the reading in the
chart at `v` composed with the transition map, times the derivative of the transition map, and
the composite's primitive is read off by the chain rule.

The pin's private prelude repeats the chart-reading prelude of
`AbelJacobi/PrimitiveAlong.lean`.  Where the port already homes a statement publicly it is
imported, not re-proved:

* `Place.analyticAt_evalAt_extChartAt_symm_of_mem` (`Place/ChartAnalytic.lean`);
* `Place.analyticAt_coordChange` (`Place/AnalyticCoord.lean`), the pin's analyticity of the
  coordinate change;
* `Place.readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv` (`Place/ReadDifferential.lean`),
  which replaces the pin's germ model of the chart reading
  (`readHom`/`readDeriv`/`liftKaehlerDifferential`) — the pin's `readDifferential_eventuallyEq`
  is its second component;
* `Place.evalAt_zero`, `Place.evalAt_one`, `Place.evalAt_algebraMap`, `Place.evalAt_mul`,
  `Place.evalAt_add`, `Place.isRational_of_isCurveOver`, `Place.mem_of_ord_nonneg`,
  `Place.ord_dCoordFn`, `Place.chartRead_apply`, `Place.readDifferential_apply`;
* `dCoordGenerates_of_isCurveOver` (`Canonical/DCoordGenerates.lean`),
  `essFiniteType_of_transcendental_of_finiteDimensional` (`IsCurveOver/EssFiniteType.lean`).

Left out of the carrier, because the port homes it elsewhere or the row above replaces it: the
pin's place calculus (`ord_pos_of_not_isUnit`, `ord_neg_of_not_mem`, `mem_of_ord_nonneg`,
`finite_setOf_not_mem`, `isRational_of_isAlgClosed`, `residue_algebraMap`, `evalAt_algebraMap'`,
`evalAt_zero'`, `evalAt_mul`, `evalAt_add`, `dCoordFn_mem`, `isRational`, `isOpen_setOf_mem`,
`eventually_mem_nhds`), and its germ model of the chart reading (`chartRead_{mul,add,one,zero,
algebraMap}`, `readHom`, `germAlgebra`, `isScalarTower_germ`, `smul_def'`, `eventually_target`,
`eventually_differentiableAt`, `deriv_chartRead_{add,mul,smul,one}`, `readDeriv`,
`readDeriv_apply`, `lift_smul_D`, `readDifferential_eventuallyEq_pf`, `analyticAt_readDifferential`).
The pin's `hfg` is threaded into the two chart-change helpers, as it is in `PeriodLatticeSpan.lean`:
the port's `readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv` takes it, and the pin's germ
model — which does not — is the row it replaces.

spec-pin: Theorems/Thm_AlgebraicCurve_isPrimitiveAlong_comp_extChartAt_of_hasDerivAt_readDifferential.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_isPrimitiveAlong_comp_extChartAt_of_hasDerivAt_readDifferential.lean
-/

import FLTForHuman.AlgebraicCurve.AbelJacobi.PrimitiveAlong
import FLTForHuman.AlgebraicCurve.Canonical.DCoordGenerates
import FLTForHuman.AlgebraicCurve.Defs.ComplexLineIntegral
import FLTForHuman.AlgebraicCurve.IsCurveOver.EssFiniteType
import FLTForHuman.AlgebraicCurve.Place.AnalyticCoord
import FLTForHuman.AlgebraicCurve.Place.ChartAnalytic
import FLTForHuman.AlgebraicCurve.Place.ReadDifferential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Path

set_option autoImplicit false

noncomputable section

open AlgebraicCurve Filter Set
open scoped Manifold ContDiff Topology

namespace AlgebraicCurve

namespace ChartPrimitiveRuleProof

section Surface

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

/-- The chart at a place. -/
private abbrev φ (v : Place ℂ F) : PartialEquiv (Place ℂ F) ℂ := extChartAt 𝓘(ℂ, ℂ) v

/-- The image of a place in its own chart. -/
private abbrev ctr (v : Place ℂ F) : ℂ := extChartAt 𝓘(ℂ, ℂ) v v

/-- The hypothesis that the chart at a place reads a function as a meromorphic function of the
place's order.  One home: `PrimitiveAlongProof.ChartCompatible` (`PrimitiveAlong.lean`). -/
private abbrev ChartCompatible := PrimitiveAlongProof.ChartCompatible

variable [IsCurveOver ℂ F] [T2Space (Place ℂ F)]

/-- An element integral at a place stays integral at the places read off a neighbourhood of the
image of that place in its chart. -/
private theorem eventually_mem_chart (v : Place ℂ F) {f : F}
    (hf : f ∈ v.toValuationSubring) :
    ∀ᶠ z in 𝓝 (ctr v), f ∈ ((φ v).symm z).toValuationSubring := by
  by_cases hf0 : f = 0
  · exact Filter.Eventually.of_forall fun z => by rw [hf0]; exact zero_mem _
  have hopen := Place.isOpen_setOf_mem_toValuationSubring (F := F) (f := f) hf0
  have hmem : (φ v).symm (ctr v) ∈ {Q : Place ℂ F | f ∈ Q.toValuationSubring} := by
    rw [extChartAt_to_inv]
    exact hf
  exact (continuousAt_extChartAt_symm v).preimage_mem_nhds (hopen.mem_nhds hmem)

variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

/-- The chart reading of an element integral at a place is differentiable at the image of any
place in the chart's source. -/
private theorem differentiableAt_chartRead_of_mem (hF : ChartCompatible F) {u v : Place ℂ F}
    (hu : u ∈ (φ v).source) {f : F} (hf : f ∈ u.toValuationSubring) :
    DifferentiableAt ℂ (v.chartRead f) (φ v u) := by
  have hy : φ v u ∈ (φ v).target := (φ v).map_source hu
  have hu' : (φ v).symm (φ v u) ∈ (φ u).source := by
    rw [(φ v).left_inv hu]
    exact mem_extChartAt_source u
  have h1 : AnalyticAt ℂ (u.chartRead f) ((φ u ∘ (φ v).symm) (φ v u)) := by
    have hcoe : (φ u ∘ (φ v).symm) (φ v u) = ctr u := by
      simp only [Function.comp_apply]
      rw [(φ v).left_inv hu]
    rw [hcoe]
    exact Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF u hf
  have h2 : AnalyticAt ℂ (φ u ∘ (φ v).symm) (φ v u) :=
    Place.analyticAt_coordChange v u u hu (mem_extChartAt_source u)
  have h3 : AnalyticAt ℂ (u.chartRead f ∘ (φ u ∘ (φ v).symm)) (φ v u) := h1.comp h2
  have heq : v.chartRead f =ᶠ[𝓝 (φ v u)] (u.chartRead f ∘ (φ u ∘ (φ v).symm)) := by
    filter_upwards [(continuousAt_extChartAt_symm'' hy).preimage_mem_nhds
      (extChartAt_source_mem_nhds' hu')] with z hz
    simp only [Place.chartRead_apply, Function.comp_apply]
    rw [(φ u).left_inv hz]
  exact (h3.congr heq.symm).differentiableAt

omit [IsCurveOver ℂ F] [T2Space (Place ℂ F)] in
/-- The coordinate change from the chart at one place to the chart at another is analytic at
every point of the domain where both charts are defined. -/
private theorem analyticAt_coordChange {v w : Place ℂ F} {ζ : ℂ}
    (hζ : ζ ∈ (φ w).target) (hs : (φ w).symm ζ ∈ (φ v).source) :
    AnalyticAt ℂ (φ v ∘ (φ w).symm) ζ := by
  have h := Place.analyticAt_coordChange w v ((φ w).symm ζ) ((φ w).map_target hζ) hs
  rwa [(φ w).right_inv hζ] at h

omit [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
/-- **The reading of a differential in the germ of a chart does not depend on which coordinate
generates it**, in the form the port's `Place/ReadDifferential.lean` proves it. -/
private theorem readDifferential_eventuallyEq (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ChartCompatible F) (w v : Place ℂ F) [w.DCoordGenerates] [v.DCoordGenerates]
    {η : Ω[F⁄ℂ]}
    (hh : v.differentialCoeff η ∈ w.toValuationSubring)
    (hπ : v.dCoordFn ∈ w.toValuationSubring) :
    w.readDifferential η =ᶠ[𝓝 (ctr w)]
      w.chartRead (v.differentialCoeff η) * deriv (w.chartRead v.dCoordFn) := by
  have hη : v.differentialCoeff η • KaehlerDifferential.D ℂ F v.dCoordFn = η := by
    rw [← v.dCoord_eq_D_dCoordFn, v.differentialCoeff_smul_dCoord]
  have h := (Place.readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv F hfg hF w hπ
    (v.differentialCoeff η)).2 hh
  rwa [hη] at h

/-- The chain rule for the reading of a differential across a change of charts. -/
private theorem readDifferential_change (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ChartCompatible F) {v w : Place ℂ F}
    [w.DCoordGenerates] [v.DCoordGenerates] {η : Ω[F⁄ℂ]} (hw : w ∈ (φ v).source)
    (hh : v.differentialCoeff η ∈ w.toValuationSubring)
    (hπ : v.dCoordFn ∈ w.toValuationSubring) :
    w.readDifferential η =ᶠ[𝓝 (ctr w)] fun z =>
      v.readDifferential η (φ v ((φ w).symm z)) * deriv (φ v ∘ (φ w).symm) z := by
  refine (readDifferential_eventuallyEq hfg hF w v hh hπ).trans ?_
  have hw' : (φ w).symm (ctr w) ∈ (φ v).source := by rw [extChartAt_to_inv]; exact hw
  have hsrc : ∀ᶠ z in 𝓝 (ctr w), (φ w).symm z ∈ (φ v).source :=
    (continuousAt_extChartAt_symm'' (mem_extChartAt_target w)).preimage_mem_nhds
      (extChartAt_source_mem_nhds' hw')
  have hπ' : ∀ᶠ z in 𝓝 (ctr w), v.dCoordFn ∈ ((φ w).symm z).toValuationSubring :=
    eventually_mem_chart w hπ
  have htgt : ∀ᶠ z in 𝓝 (ctr w), z ∈ (φ w).target := extChartAt_target_mem_nhds w
  filter_upwards [hsrc, hπ'.eventually_nhds, htgt, hsrc.eventually_nhds] with z hz hπz hzt hsz
  have hcomp : w.chartRead v.dCoordFn =ᶠ[𝓝 z] (v.chartRead v.dCoordFn ∘ (φ v ∘ (φ w).symm)) := by
    filter_upwards [hsz] with z' hz'
    simp only [Place.chartRead_apply, Function.comp_apply]
    rw [(φ v).left_inv hz']
  have hτ : AnalyticAt ℂ (φ v ∘ (φ w).symm) z := analyticAt_coordChange hzt hz
  have hread : DifferentiableAt ℂ (v.chartRead v.dCoordFn) ((φ v ∘ (φ w).symm) z) :=
    differentiableAt_chartRead_of_mem hF hz hπz.self_of_nhds
  have hderiv : deriv (w.chartRead v.dCoordFn) z =
      deriv (v.chartRead v.dCoordFn) ((φ v ∘ (φ w).symm) z) * deriv (φ v ∘ (φ w).symm) z := by
    rw [hcomp.deriv_eq]
    exact (hread.hasDerivAt.comp z hτ.differentiableAt.hasDerivAt).deriv
  have hread' : w.chartRead (v.differentialCoeff η) z
      = v.chartRead (v.differentialCoeff η) (φ v ((φ w).symm z)) := by
    simp only [Place.chartRead_apply]
    rw [(φ v).left_inv hz]
  rw [Pi.mul_apply, hderiv, hread', Place.readDifferential_apply]
  simp only [Function.comp_apply]
  ring

end Surface

end ChartPrimitiveRuleProof

end AlgebraicCurve

open ChartPrimitiveRuleProof in

/-- **A primitive in one chart is a primitive along the path.**  The pin's route: at each `t₀`
the reading of the form in the chart at `γ t₀` is the reading in the chart at `v`, composed with
the transition map, times the derivative of the transition map; differentiating the composite
`Φ ∘ chart_v ∘ chart_{γ t₀}⁻¹` by the chain rule gives the reading at `γ t₀`, and the two
composites agree along `γ` by the left inverse law of charts. -/
theorem AlgebraicCurve.isPrimitiveAlong_comp_extChartAt_of_hasDerivAt_readDifferential
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (η : Ω[F⁄ℂ]) (v : Place ℂ F) (U : Set (Place ℂ F)) (hU : IsOpen U)
    (hUv : U ⊆ (extChartAt 𝓘(ℂ, ℂ) v).source)
    (hηU : ∀ u ∈ U, 0 ≤ u.ordDifferential η)
    (hcoeff : ∀ u ∈ U, v.differentialCoeff η ∈ u.toValuationSubring)
    (hunif : ∀ u ∈ U, v.dCoordFn ∈ u.toValuationSubring)
    (Φ : ℂ → ℂ)
    (hΦ : ∀ u ∈ U, HasDerivAt Φ (v.readDifferential η (extChartAt 𝓘(ℂ, ℂ) v u))
      (extChartAt 𝓘(ℂ, ℂ) v u))
    {P Q : Place ℂ F} (γ : Path P Q) (hγ : ∀ t, γ t ∈ U) :
    IsPrimitiveAlong η γ (fun t => Φ (extChartAt 𝓘(ℂ, ℂ) v (γ t))) := by
  have hft : Algebra.EssFiniteType ℂ F := by
    obtain ⟨x, hx, hxfd⟩ := hfg
    exact essFiniteType_of_transcendental_of_finiteDimensional hx hxfd
  have hgen : ∀ w : Place ℂ F, w.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have hF' : ChartPrimitiveRuleProof.ChartCompatible F := hF
  intro t₀

  set w : Place ℂ F := γ t₀ with hw_def
  have hwU : w ∈ U := hγ t₀
  have hwsrc : w ∈ (ChartPrimitiveRuleProof.φ v).source := hUv hwU
  have hhw : w.differentialCoeff η ∈ w.toValuationSubring := by
    by_cases h0 : w.differentialCoeff η = 0
    · rw [h0]; exact zero_mem _
    · exact Place.mem_of_ord_nonneg w h0 (hηU w hwU)
  refine ⟨Φ ∘ (ChartPrimitiveRuleProof.φ v ∘ (ChartPrimitiveRuleProof.φ w).symm), ?_, ?_⟩
  ·
    have hchg := ChartPrimitiveRuleProof.readDifferential_change hfg hF' (v := v) (w := w)
      hwsrc (hcoeff w hwU) (hunif w hwU)
    have hzt : ∀ᶠ z in 𝓝 (ChartPrimitiveRuleProof.ctr w),
        z ∈ (ChartPrimitiveRuleProof.φ w).target := extChartAt_target_mem_nhds _
    have hzU : ∀ᶠ z in 𝓝 (ChartPrimitiveRuleProof.ctr w),
        (ChartPrimitiveRuleProof.φ w).symm z ∈ U := by
      refine (continuousAt_extChartAt_symm w).preimage_mem_nhds (hU.mem_nhds ?_)
      rw [extChartAt_to_inv]
      exact hwU
    filter_upwards [hchg, hzt, hzU] with z hz hzt hzU
    have hzs : (ChartPrimitiveRuleProof.φ w).symm z ∈ (ChartPrimitiveRuleProof.φ v).source :=
      hUv hzU
    have hd := (hΦ _ hzU).comp z
      (ChartPrimitiveRuleProof.analyticAt_coordChange hzt hzs).differentiableAt.hasDerivAt
    rw [hz]
    exact hd
  ·
    have hmem : ∀ᶠ t in 𝓝 t₀, γ t ∈ (ChartPrimitiveRuleProof.φ w).source :=
      Filter.Tendsto.eventually (γ.continuous.continuousAt (x := t₀))
        (extChartAt_source_mem_nhds (I := 𝓘(ℂ, ℂ)) w)
    filter_upwards [hmem] with t ht
    show Φ (ChartPrimitiveRuleProof.φ v (γ t)) =
      Φ (ChartPrimitiveRuleProof.φ v ((ChartPrimitiveRuleProof.φ w).symm
        (ChartPrimitiveRuleProof.φ w (γ t))))
    rw [(ChartPrimitiveRuleProof.φ w).left_inv ht]

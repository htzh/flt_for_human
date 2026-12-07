/-
The chart reading, the straight segments in a chart, and the local Abel–Jacobi rows.

The rows of this module:

* `eventually_chartRead_eq`, `analyticAt_chartRead`, `transition` — reading a function, and a
  differential, in a chart and across a change of charts.
* `PrimOK`, `pathIntegral_{eq,trans,symm}`, `abelJacobiVec_sub_mem` — a primitive along a path, and
  the period that the endpoints leave in the Abel–Jacobi vector.
* `exists_ball`, `segPath`, `isPrimitiveAlong_segPath`, `pathIntegral_segPath`, `abelJacobiVec_local`
  — a ball of primitives in the chart at a place, and the straight segment to a point of it.
* `chartRead_center`, `continuousAt_evalAt`, `deriv_coordChange_ne_zero`, `enat_map_eq_coe`,
  `analyticOrderAt_chartRead_sub`, `not_eventually_deriv_chartRead_eq_zero`, `D_ne_zero`,
  `ord_eq_analyticOrderNatAt`, `exists_eps_zeros_subset`, `local_data` — the order of a chart
  reading, the differential of a non-constant function, and the local data at a fibre place.
* `eventually_forall_sphere_ne`, `circleIntegral_div_sub_eq_sum`,
  `eq_of_hasDerivAt_zero_off_center`, `sum_eq_sum_sum` — the circle integrals and the regrouping of
  a sum over a fibre that the fibre-sum computation consumes.
-/

import FLTForHuman.AlgebraicCurve.AbelJacobi.PathIntegralCalculus
import FLTForHuman.AlgebraicCurve.AbelJacobi.PathPrimitive
import FLTForHuman.AlgebraicCurve.AbelJacobi.PrimitiveAlong
import FLTForHuman.AlgebraicCurve.Canonical.DCoordGenerates
import FLTForHuman.AlgebraicCurve.Canonical.HasCanonicalDivisor
import FLTForHuman.AlgebraicCurve.Defs.CanonicalDivisor
import FLTForHuman.AlgebraicCurve.Defs.ComplexLineIntegral
import FLTForHuman.AlgebraicCurve.Defs.LocalResidue
import FLTForHuman.AlgebraicCurve.Defs.PlaceEvaluation
import FLTForHuman.AlgebraicCurve.Defs.PlaceEvaluationAlgebra
import FLTForHuman.AlgebraicCurve.Defs.RegularDifferentials
import FLTForHuman.AlgebraicCurve.Differential.Coefficient
import FLTForHuman.AlgebraicCurve.Genus.RatFunc
import FLTForHuman.AlgebraicCurve.IsCurveOver.EssFiniteType
import FLTForHuman.AlgebraicCurve.LocalResidue.Instance
import FLTForHuman.AlgebraicCurve.Place.AnalyticCoord
import FLTForHuman.AlgebraicCurve.Place.ChartAnalytic
import FLTForHuman.AlgebraicCurve.Place.ReadDifferential
import FLTForHuman.AlgebraicCurve.ResidueTheorem.KFamily
import FLTForHuman.Analysis.Complex.CircleIntegralOrderNat
import FLTForHuman.Analysis.Complex.CircleIntegralResidue
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Trace.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.LocallyPathConnected

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicCurve Filter Set KaehlerDifferential IntermediateField
open scoped Manifold ContDiff Topology

namespace AlgebraicCurve

namespace FibreSumProof

section Surface

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

/-- The image of a place in its own chart. -/
private abbrev ctr (v : Place ℂ F) : ℂ := extChartAt 𝓘(ℂ, ℂ) v v

/-! ## The chart reading and its change of charts -/

variable [IsCurveOver ℂ F] [T2Space (Place ℂ F)]

/-- The places at which a function is integral form an open set. -/
theorem isOpen_setOf_mem (f : F) : IsOpen {w : Place ℂ F | f ∈ w.toValuationSubring} := by
  rcases eq_or_ne f 0 with h0 | h0
  · rw [h0]
    simp only [zero_mem]
    exact isOpen_univ
  · exact Place.isOpen_setOf_mem_toValuationSubring h0

/-- Reading a function in one chart and then in another: near the image of a common point of the
two sources the two readings agree. -/
theorem eventually_chartRead_eq (w P Q : Place ℂ F) (hw : Q ∈ (extChartAt 𝓘(ℂ, ℂ) w).source)
    (hP : Q ∈ (extChartAt 𝓘(ℂ, ℂ) P).source) :
    ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) w Q), ∀ f : F,
      w.chartRead f z =
        P.chartRead f (extChartAt 𝓘(ℂ, ℂ) P ((extChartAt 𝓘(ℂ, ℂ) w).symm z)) := by
  have hc : ContinuousAt (extChartAt 𝓘(ℂ, ℂ) w).symm (extChartAt 𝓘(ℂ, ℂ) w Q) :=
    continuousAt_extChartAt_symm' hw
  have hmem : (extChartAt 𝓘(ℂ, ℂ) P).source ∈
      𝓝 ((extChartAt 𝓘(ℂ, ℂ) w).symm (extChartAt 𝓘(ℂ, ℂ) w Q)) := by
    rw [(extChartAt 𝓘(ℂ, ℂ) w).left_inv hw]
    exact (isOpen_extChartAt_source P).mem_nhds hP
  filter_upwards [hc.preimage_mem_nhds hmem] with z hz f
  simp only [Place.chartRead_apply]
  rw [(extChartAt 𝓘(ℂ, ℂ) P).left_inv hz]

variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

/-- The chart reading of a function integral at a place is analytic at the image of any place of
the chart's source. -/
theorem analyticAt_chartRead (hF : PrimitiveAlongProof.ChartCompatible F) (w Q : Place ℂ F)
    (hQ : Q ∈ (extChartAt 𝓘(ℂ, ℂ) w).source) {f : F} (hf : f ∈ Q.toValuationSubring) :
    AnalyticAt ℂ (w.chartRead f) (extChartAt 𝓘(ℂ, ℂ) w Q) := by
  have hD : AnalyticAt ℂ (Q.chartRead f) (extChartAt 𝓘(ℂ, ℂ) Q Q) :=
    Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF Q hf
  have hτ := Place.analyticAt_coordChange w Q Q hQ (mem_extChartAt_source Q)
  have hcomp := hD.comp_of_eq hτ
    (by rw [Function.comp_apply, (extChartAt 𝓘(ℂ, ℂ) w).left_inv hQ])
  refine hcomp.congr ?_
  filter_upwards [eventually_chartRead_eq w Q Q hQ (mem_extChartAt_source Q)] with z hz
  exact (hz f).symm

/-- **The reading of a differential in a chart does not depend on the chart**: across a change of
charts, the reading at one place is the reading at the other times the derivative of the
coordinate change, near a common point of the two sources. -/
theorem transition (hF : PrimitiveAlongProof.ChartCompatible F)
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hgen : ∀ v : Place ℂ F, v.DCoordGenerates)
    {η : Ω[F⁄ℂ]} (P Q : Place ℂ F) (hQ : Q ∈ (extChartAt 𝓘(ℂ, ℂ) P).source)
    (hcoeff : P.differentialCoeff η ∈ Q.toValuationSubring)
    (hunif : P.dCoordFn ∈ Q.toValuationSubring) :
    ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) Q Q), Q.readDifferential η z =
      P.readDifferential η (extChartAt 𝓘(ℂ, ℂ) P ((extChartAt 𝓘(ℂ, ℂ) Q).symm z)) *
        deriv (extChartAt 𝓘(ℂ, ℂ) P ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm) z := by
  have hP : P.DCoordGenerates := hgen P
  have hQ' : Q.DCoordGenerates := hgen Q
  have hη' : P.differentialCoeff η • KaehlerDifferential.D ℂ F P.dCoordFn = η := by
    rw [← P.dCoord_eq_D_dCoordFn, P.differentialCoeff_smul_dCoord]
  have hDD := (Place.readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv
    F hfg hF Q hunif (P.differentialCoeff η)).2 hcoeff
  rw [hη'] at hDD
  have hτ := Place.analyticAt_coordChange Q P Q (mem_extChartAt_source Q) hQ
  have hreads := eventually_chartRead_eq Q P Q (mem_extChartAt_source Q) hQ
  have hsrc : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) Q Q),
      (extChartAt 𝓘(ℂ, ℂ) Q).symm z ∈ (extChartAt 𝓘(ℂ, ℂ) P).source := by
    refine (continuousAt_extChartAt_symm Q).preimage_mem_nhds ?_
    rw [extChartAt_to_inv]
    exact (isOpen_extChartAt_source P).mem_nhds hQ
  have hπ : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) Q Q),
      P.dCoordFn ∈ ((extChartAt 𝓘(ℂ, ℂ) Q).symm z).toValuationSubring :=
    (continuousAt_extChartAt_symm (I := 𝓘(ℂ, ℂ)) Q).preimage_mem_nhds
      (t := {w : Place ℂ F | P.dCoordFn ∈ w.toValuationSubring})
      (by
        rw [extChartAt_to_inv]
        exact (isOpen_setOf_mem P.dCoordFn).mem_nhds hunif)
  filter_upwards [hDD, hreads, hreads.eventually_nhds, hτ.eventually_analyticAt, hsrc, hπ]
    with z h1 h2 h3 h4 h5 h6
  rw [h1, h2, Place.readDifferential_apply]
  have hev : Q.chartRead P.dCoordFn =ᶠ[𝓝 z]
      (P.chartRead P.dCoordFn ∘ (extChartAt 𝓘(ℂ, ℂ) P ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm)) :=
    h3.mono fun y hy => hy P.dCoordFn
  have hA := analyticAt_chartRead hF P ((extChartAt 𝓘(ℂ, ℂ) Q).symm z) h5 h6
  rw [hev.deriv_eq, deriv_comp z hA.differentiableAt h4.differentiableAt]
  simp only [Function.comp_apply]
  ring

end Surface

/-! ## The primitive along a path: the pin's `PrimOK` -/

section PathCalculus

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

/-- A form has a primitive along every path, and any two primitives along one path differ by a
constant: the pin's hypothesis `PrimOK`, the output shape of
`exists_isPrimitiveAlong_of_mem_regularDifferentials`. -/
def PrimOK (η : Ω[F⁄ℂ]) : Prop :=
  ∀ {P Q : Place ℂ F} (γ : Path P Q),
    (∃ g : unitInterval → ℂ, IsPrimitiveAlong η γ g) ∧
      ∀ g g' : unitInterval → ℂ, IsPrimitiveAlong η γ g → IsPrimitiveAlong η γ g' →
        ∀ t, g t - g' t = g 0 - g' 0

/-- The endpoint law for the path integral. -/
theorem pathIntegral_eq {η : Ω[F⁄ℂ]} (_hη : PrimOK η) {P Q : Place ℂ F} {γ : Path P Q}
    {g : unitInterval → ℂ} (hg : IsPrimitiveAlong η γ g) : pathIntegral η γ = g 1 - g 0 :=
  CellPeriods.pathIntegral_eq_of_isPrimitiveAlong hg

/-- The integral is additive under concatenation. -/
theorem pathIntegral_trans {η : Ω[F⁄ℂ]} (hη : PrimOK η) {P Q R : Place ℂ F} (γ₁ : Path P Q)
    (γ₂ : Path Q R) :
    pathIntegral η (γ₁.trans γ₂) = pathIntegral η γ₁ + pathIntegral η γ₂ :=
  CellPeriods.pathIntegral_trans (hη γ₁).1 (hη γ₂).1

/-- Reversing a path negates the integral. -/
theorem pathIntegral_symm {η : Ω[F⁄ℂ]} (_hη : PrimOK η) {P Q : Place ℂ F} (γ : Path P Q) :
    pathIntegral η γ.symm = -pathIntegral η γ :=
  CellPeriods.pathIntegral_symm η γ

/-- The Abel–Jacobi vector of a family of forms, read along one path, differs from the vector at
the endpoint by a period. -/
theorem abelJacobiVec_sub_mem {n : ℕ} {b : Fin n → Ω[F⁄ℂ]} (hb : ∀ i, PrimOK (b i))
    {P₀ P : Place ℂ F} (γ : Path P₀ P) :
    abelJacobiVec b P₀ P - (fun i => pathIntegral (b i) γ) ∈ pathPeriodLattice b := by
  have hne : Nonempty (Path P₀ P) := ⟨γ⟩
  rw [abelJacobiVec_def, dite_eq_left hne]
  set γ₀ : Path P₀ P := Classical.choice hne
  have hloop := mem_pathPeriodLattice_of_loop b (γ₀.trans γ.symm)
  convert hloop using 1
  funext i
  simp only [Pi.sub_apply, pathIntegral_trans (hb i), pathIntegral_symm (hb i)]
  ring

end PathCalculus

/-! ## A ball of primitives and straight segments -/

section Local

variable {F : Type*} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

/-- **A ball of primitives, with the integrality of the coefficients.**  Every form of a finite
family of regular differentials has a primitive on a common ball around the image of a place in its
chart, and on that ball the coordinates of the place read integrally. -/
theorem exists_ball (hF : PrimitiveAlongProof.ChartCompatible F)
    (hgen : ∀ v : Place ℂ F, v.DCoordGenerates)
    {n : ℕ} (b : Fin n → Ω[F⁄ℂ]) (hb : ∀ i, b i ∈ regularDifferentials ℂ F) (P : Place ℂ F) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r ⊆ (extChartAt 𝓘(ℂ, ℂ) P).target ∧
      (∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r,
        P.dCoordFn ∈ ((extChartAt 𝓘(ℂ, ℂ) P).symm z).toValuationSubring ∧
        ∀ i, P.differentialCoeff (b i) ∈ ((extChartAt 𝓘(ℂ, ℂ) P).symm z).toValuationSubring) ∧
      ∀ i, ∃ Φ : ℂ → ℂ, ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r,
        HasDerivAt Φ (P.readDifferential (b i) z) z := by
  have hP : P.DCoordGenerates := hgen P

  set T : Set (Place ℂ F) := {w | P.dCoordFn ∈ w.toValuationSubring} ∩
    ⋂ i, {w | P.differentialCoeff (b i) ∈ w.toValuationSubring} with hT
  have hTo : IsOpen T :=
    (isOpen_setOf_mem _).inter (isOpen_iInter_of_finite fun i => isOpen_setOf_mem _)
  have hPT : P ∈ T :=
    ⟨by
      have hne : P.dCoordFn ≠ 0 := by
        intro h
        have h1 := Place.ord_dCoordFn P
        rw [h, Place.ord_zero] at h1
        exact one_ne_zero h1.symm
      exact Place.mem_of_ord_nonneg P hne (by rw [Place.ord_dCoordFn]; norm_num),
      Set.mem_iInter.2 fun i => PrimitiveAlongProof.differentialCoeff_mem (hb i) P⟩

  set U : Set ℂ := (extChartAt 𝓘(ℂ, ℂ) P).target ∩ (extChartAt 𝓘(ℂ, ℂ) P).symm ⁻¹' T with hU
  have hUo : IsOpen U :=
    (continuousOn_extChartAt_symm P).isOpen_inter_preimage (isOpen_extChartAt_target P) hTo
  have hPU : extChartAt 𝓘(ℂ, ℂ) P P ∈ U := by
    refine ⟨mem_extChartAt_target P, ?_⟩
    rw [Set.mem_preimage, extChartAt_to_inv]
    exact hPT
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo _ hPU
  have htarget : Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r ⊆ (extChartAt 𝓘(ℂ, ℂ) P).target :=
    fun z hz => (hrU hz).1
  have hgood : ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r,
      P.dCoordFn ∈ ((extChartAt 𝓘(ℂ, ℂ) P).symm z).toValuationSubring ∧
      ∀ i, P.differentialCoeff (b i) ∈ ((extChartAt 𝓘(ℂ, ℂ) P).symm z).toValuationSubring := by
    intro z hz
    have h := (hrU hz).2
    rw [Set.mem_preimage] at h
    exact ⟨h.1, fun i => Set.mem_iInter.1 h.2 i⟩
  refine ⟨r, hr, htarget, hgood, fun i => ?_⟩

  have hdiff : DifferentiableOn ℂ (P.readDifferential (b i))
      (Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r) := by
    intro z hz
    have hzT := htarget hz
    set Q : Place ℂ F := (extChartAt 𝓘(ℂ, ℂ) P).symm z with hQ
    have hQsrc : Q ∈ (extChartAt 𝓘(ℂ, ℂ) P).source := (extChartAt 𝓘(ℂ, ℂ) P).map_target hzT
    have hzQ : extChartAt 𝓘(ℂ, ℂ) P Q = z := (extChartAt 𝓘(ℂ, ℂ) P).right_inv hzT
    have h1 : AnalyticAt ℂ (P.chartRead (P.differentialCoeff (b i))) z := by
      rw [← hzQ]; exact analyticAt_chartRead hF P Q hQsrc ((hgood z hz).2 i)
    have h2 : AnalyticAt ℂ (P.chartRead P.dCoordFn) z := by
      rw [← hzQ]; exact analyticAt_chartRead hF P Q hQsrc (hgood z hz).1
    have h3 : AnalyticAt ℂ (P.readDifferential (b i)) z := by
      have : P.readDifferential (b i) =
          fun z => P.chartRead (P.differentialCoeff (b i)) z * deriv (P.chartRead P.dCoordFn) z :=
        funext fun z => P.readDifferential_apply _ _
      rw [this]
      exact h1.mul h2.deriv
    exact h3.differentiableAt.differentiableWithinAt
  obtain ⟨Φ, hΦ⟩ := hdiff.isExactOn_ball
  exact ⟨Φ, hΦ⟩

/-- The straight segment in a chart, read as a function of the parameter. -/
private def seg (P : Place ℂ F) (z : ℂ) (t : unitInterval) : ℂ :=
  ctr P + ((t : ℝ) : ℂ) * (z - ctr P)

private theorem seg_zero (P : Place ℂ F) (z : ℂ) : seg P z 0 = ctr P := by simp [seg]

private theorem seg_one (P : Place ℂ F) (z : ℂ) : seg P z 1 = z := by simp [seg]

private theorem continuous_seg (P : Place ℂ F) (z : ℂ) : Continuous (seg P z) := by
  unfold seg
  fun_prop

/-- The straight segment towards a point of the chart stays in the ball. -/
theorem line_mem_ball (P : Place ℂ F) {r : ℝ} {z : ℂ}
    (hz : z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r) (t : unitInterval) :
    extChartAt 𝓘(ℂ, ℂ) P P + ((t : ℝ) : ℂ) * (z - extChartAt 𝓘(ℂ, ℂ) P P) ∈
      Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r := by
  rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hsub : extChartAt 𝓘(ℂ, ℂ) P P + ((t : ℝ) : ℂ) * (z - extChartAt 𝓘(ℂ, ℂ) P P) -
      extChartAt 𝓘(ℂ, ℂ) P P = ((t : ℝ) : ℂ) * (z - extChartAt 𝓘(ℂ, ℂ) P P) := by
    ring
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
  calc (t : ℝ) * ‖z - extChartAt 𝓘(ℂ, ℂ) P P‖
      ≤ 1 * ‖z - extChartAt 𝓘(ℂ, ℂ) P P‖ :=
        mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
    _ = ‖z - extChartAt 𝓘(ℂ, ℂ) P P‖ := one_mul _
    _ < r := hz

/-- The path in the curve read off the straight segment in the chart at a place. -/
def segPath (P : Place ℂ F) {r : ℝ}
    (hr : Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r ⊆ (extChartAt 𝓘(ℂ, ℂ) P).target) {z : ℂ}
    (hz : z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r) :
    Path P ((extChartAt 𝓘(ℂ, ℂ) P).symm z) where
  toFun t := (extChartAt 𝓘(ℂ, ℂ) P).symm (seg P z t)
  continuous_toFun :=
    (continuousOn_extChartAt_symm P).comp_continuous (continuous_seg P z)
      fun t => hr (line_mem_ball P hz t)
  source' := by
    show (extChartAt 𝓘(ℂ, ℂ) P).symm (seg P z 0) = P
    rw [seg_zero, extChartAt_to_inv]
  target' := by
    show (extChartAt 𝓘(ℂ, ℂ) P).symm (seg P z 1) = (extChartAt 𝓘(ℂ, ℂ) P).symm z
    rw [seg_one]

theorem segPath_apply (P : Place ℂ F) {r : ℝ}
    (hr : Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r ⊆ (extChartAt 𝓘(ℂ, ℂ) P).target) {z : ℂ}
    (hz : z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r) (t : unitInterval) :
    segPath P hr hz t = (extChartAt 𝓘(ℂ, ℂ) P).symm (seg P z t) := rfl

/-- **The primitive along a straight segment**, from a primitive of the reading in the chart at
the base place. -/
theorem isPrimitiveAlong_segPath (hF : PrimitiveAlongProof.ChartCompatible F)
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hgen : ∀ v : Place ℂ F, v.DCoordGenerates)
    {η : Ω[F⁄ℂ]} (P : Place ℂ F) {r : ℝ}
    (hr : Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r ⊆ (extChartAt 𝓘(ℂ, ℂ) P).target)
    (hgood : ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r,
        P.dCoordFn ∈ ((extChartAt 𝓘(ℂ, ℂ) P).symm z).toValuationSubring ∧
        P.differentialCoeff η ∈ ((extChartAt 𝓘(ℂ, ℂ) P).symm z).toValuationSubring)
    {Φ : ℂ → ℂ}
    (hΦ : ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r, HasDerivAt Φ (P.readDifferential η z) z)
    {z : ℂ} (hz : z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r) :
    IsPrimitiveAlong η (segPath P hr hz) (fun t => Φ (seg P z t)) := by
  intro t₀
  have hz₀ : seg P z t₀ ∈ Metric.ball (ctr P) r := line_mem_ball P hz t₀
  set Q : Place ℂ F := (extChartAt 𝓘(ℂ, ℂ) P).symm (seg P z t₀) with hQdef
  have hQ : Q ∈ (extChartAt 𝓘(ℂ, ℂ) P).source := (extChartAt 𝓘(ℂ, ℂ) P).map_target (hr hz₀)
  have hφQ : extChartAt 𝓘(ℂ, ℂ) P Q = seg P z t₀ := (extChartAt 𝓘(ℂ, ℂ) P).right_inv (hr hz₀)
  have hpt : segPath P hr hz t₀ = Q := rfl
  set τ : ℂ → ℂ := extChartAt 𝓘(ℂ, ℂ) P ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm with hτdef
  have hτ : AnalyticAt ℂ τ (extChartAt 𝓘(ℂ, ℂ) Q Q) :=
    Place.analyticAt_coordChange Q P Q (mem_extChartAt_source Q) hQ
  have hτQ : τ (ctr Q) = seg P z t₀ := by
    simp only [hτdef, Function.comp_apply, extChartAt_to_inv]
    exact hφQ
  refine ⟨Φ ∘ τ, ?_, ?_⟩
  · rw [hpt]
    have htrans := transition hF hfg hgen P Q hQ (hgood _ hz₀).2 (hgood _ hz₀).1
    have hball : ∀ᶠ ζ in 𝓝 (ctr Q), τ ζ ∈ Metric.ball (ctr P) r := by
      refine hτ.continuousAt.preimage_mem_nhds ?_
      rw [hτQ]
      exact Metric.isOpen_ball.mem_nhds hz₀
    filter_upwards [htrans, hτ.eventually_analyticAt, hball] with ζ h1 h2 h3
    rw [h1]
    exact (hΦ _ h3).comp ζ h2.differentiableAt.hasDerivAt
  · have hmem : ∀ᶠ t in 𝓝 t₀, segPath P hr hz t ∈ (extChartAt 𝓘(ℂ, ℂ) Q).source := by
      have hc := (segPath P hr hz).continuous.continuousAt (x := t₀)
      rw [ContinuousAt, hpt] at hc
      exact hc.eventually ((isOpen_extChartAt_source Q).mem_nhds (mem_extChartAt_source Q))
    filter_upwards [hmem] with t ht
    rw [hpt]
    simp only [Function.comp_apply, hτdef]
    rw [(extChartAt 𝓘(ℂ, ℂ) Q).left_inv ht, segPath_apply]
    have hmem_ball : seg P z t ∈ Metric.ball (ctr P) r := line_mem_ball P hz t
    exact congrArg Φ ((extChartAt 𝓘(ℂ, ℂ) P).right_inv (hr hmem_ball)).symm

/-- The path integral along a straight segment is the endpoint difference of the primitive. -/
theorem pathIntegral_segPath (hF : PrimitiveAlongProof.ChartCompatible F)
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hgen : ∀ v : Place ℂ F, v.DCoordGenerates)
    {η : Ω[F⁄ℂ]} (hη : PrimOK η) (P : Place ℂ F) {r : ℝ}
    (hr : Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r ⊆ (extChartAt 𝓘(ℂ, ℂ) P).target)
    (hgood : ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r,
        P.dCoordFn ∈ ((extChartAt 𝓘(ℂ, ℂ) P).symm z).toValuationSubring ∧
        P.differentialCoeff η ∈ ((extChartAt 𝓘(ℂ, ℂ) P).symm z).toValuationSubring)
    {Φ : ℂ → ℂ}
    (hΦ : ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r, HasDerivAt Φ (P.readDifferential η z) z)
    {z : ℂ} (hz : z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r) :
    pathIntegral η (segPath P hr hz) = Φ z - Φ (ctr P) := by
  rw [pathIntegral_eq hη (isPrimitiveAlong_segPath hF hfg hgen P hr hgood hΦ hz)]
  show Φ (seg P z 1) - Φ (seg P z 0) = _
  rw [seg_one, seg_zero]

/-- **The local lift of the Abel–Jacobi map.**  On a ball of the chart at a place, the
Abel–Jacobi vector minus a vector of primitives is a period. -/
theorem abelJacobiVec_local (hF : PrimitiveAlongProof.ChartCompatible F)
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hgen : ∀ v : Place ℂ F, v.DCoordGenerates)
    {n : ℕ} {b : Fin n → Ω[F⁄ℂ]} (hb : ∀ i, PrimOK (b i)) {P₀ : Place ℂ F} (P : Place ℂ F)
    (γP : Path P₀ P) {r : ℝ}
    (hr : Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r ⊆ (extChartAt 𝓘(ℂ, ℂ) P).target)
    (hgood : ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r,
        P.dCoordFn ∈ ((extChartAt 𝓘(ℂ, ℂ) P).symm z).toValuationSubring ∧
        ∀ i, P.differentialCoeff (b i) ∈ ((extChartAt 𝓘(ℂ, ℂ) P).symm z).toValuationSubring)
    {Φ : Fin n → ℂ → ℂ}
    (hΦ : ∀ i, ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r,
      HasDerivAt (Φ i) (P.readDifferential (b i) z) z)
    {z : ℂ} (hz : z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r) :
    abelJacobiVec b P₀ ((extChartAt 𝓘(ℂ, ℂ) P).symm z) - abelJacobiVec b P₀ P -
        (fun i => Φ i z - Φ i (ctr P)) ∈ pathPeriodLattice b := by
  have h1 := abelJacobiVec_sub_mem hb (γP.trans (segPath P hr hz))
  have h2 := abelJacobiVec_sub_mem hb γP
  convert sub_mem h1 h2 using 1
  funext i
  simp only [Pi.sub_apply, pathIntegral_trans (hb i),
    pathIntegral_segPath hF hfg hgen (hb i) P hr
      (fun w hw => ⟨(hgood w hw).1, (hgood w hw).2 i⟩) (hΦ i) hz]
  ring

end Local

/-! ## The ord–order dictionary and the fibre of a function -/

section AbelFibre

variable {F : Type*} [Field F] [Algebra ℂ F]

variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

/-- The chart reading at the centre of the chart is the evaluation at the place. -/
theorem chartRead_center (P : Place ℂ F) (f : F) :
    P.chartRead f (extChartAt 𝓘(ℂ, ℂ) P P) = P.evalAt f := by
  rw [Place.chartRead_apply, extChartAt_to_inv]

/-- A curve has infinitely many places. -/
theorem infinite_place (P₀ : Place ℂ F) : Infinite (Place ℂ F) := by
  have h1 : ((extChartAt 𝓘(ℂ, ℂ) P₀).target).Infinite :=
    infinite_of_mem_nhds (extChartAt 𝓘(ℂ, ℂ) P₀ P₀) (extChartAt_target_mem_nhds P₀)
  have h2 : ((extChartAt 𝓘(ℂ, ℂ) P₀).symm '' (extChartAt 𝓘(ℂ, ℂ) P₀).target).Infinite :=
    h1.image (extChartAt 𝓘(ℂ, ℂ) P₀).symm.injOn
  exact Set.infinite_univ_iff.1 (h2.mono (Set.subset_univ _))

variable [IsCurveOver ℂ F] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

/-- Evaluation at a place is continuous in the place, for an integral element. -/
theorem continuousAt_evalAt (hF : PrimitiveAlongProof.ChartCompatible F) (w : Place ℂ F) {u : F}
    (hu : u ∈ w.toValuationSubring) :
    ContinuousAt (fun w' : Place ℂ F => w'.evalAt u) w := by
  have hA : ContinuousAt (w.chartRead u) (extChartAt 𝓘(ℂ, ℂ) w w) :=
    (Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF w hu).continuousAt
  have hφ : ContinuousAt (extChartAt 𝓘(ℂ, ℂ) w) w := continuousAt_extChartAt w
  have hcomp : ContinuousAt (w.chartRead u ∘ extChartAt 𝓘(ℂ, ℂ) w) w :=
    ContinuousAt.comp hA hφ
  refine hcomp.congr ?_
  filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℂ, ℂ)) w).mem_nhds
    (mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) w)] with w' hw'
  simp only [Function.comp_apply, Place.chartRead_apply, (extChartAt 𝓘(ℂ, ℂ) w).left_inv hw']

/-- The derivative of a coordinate change never vanishes. -/
theorem deriv_coordChange_ne_zero (v w : Place ℂ F) (hw : w ∈ (extChartAt 𝓘(ℂ, ℂ) v).source) :
    deriv (extChartAt 𝓘(ℂ, ℂ) v ∘ (extChartAt 𝓘(ℂ, ℂ) w).symm) (extChartAt 𝓘(ℂ, ℂ) w w) ≠ 0 := by
  set τ := extChartAt 𝓘(ℂ, ℂ) v ∘ (extChartAt 𝓘(ℂ, ℂ) w).symm with hτ
  set σ := extChartAt 𝓘(ℂ, ℂ) w ∘ (extChartAt 𝓘(ℂ, ℂ) v).symm with hσ
  have hτa : AnalyticAt ℂ τ (extChartAt 𝓘(ℂ, ℂ) w w) :=
    Place.analyticAt_coordChange w v w (mem_extChartAt_source w) hw
  have hσa : AnalyticAt ℂ σ (extChartAt 𝓘(ℂ, ℂ) v w) :=
    Place.analyticAt_coordChange v w w hw (mem_extChartAt_source w)
  have hτw : τ (extChartAt 𝓘(ℂ, ℂ) w w) = extChartAt 𝓘(ℂ, ℂ) v w := by
    simp [hτ]

  have hid : (σ ∘ τ) =ᶠ[𝓝 (extChartAt 𝓘(ℂ, ℂ) w w)] id := by
    have h1 : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) w w), z ∈ (extChartAt 𝓘(ℂ, ℂ) w).target :=
      extChartAt_target_mem_nhds w
    have h2 : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) w w),
        (extChartAt 𝓘(ℂ, ℂ) w).symm z ∈ (extChartAt 𝓘(ℂ, ℂ) v).source := by
      refine (continuousAt_extChartAt_symm (I := 𝓘(ℂ, ℂ)) w).preimage_mem_nhds ?_
      rw [extChartAt_to_inv]
      exact (isOpen_extChartAt_source (I := 𝓘(ℂ, ℂ)) v).mem_nhds hw
    filter_upwards [h1, h2] with z hz1 hz2
    simp only [hσ, hτ, Function.comp_apply, id_eq]
    rw [(extChartAt 𝓘(ℂ, ℂ) v).left_inv hz2, (extChartAt 𝓘(ℂ, ℂ) w).right_inv hz1]
  have hcomp : HasDerivAt (σ ∘ τ)
      (deriv σ (τ (extChartAt 𝓘(ℂ, ℂ) w w)) * deriv τ (extChartAt 𝓘(ℂ, ℂ) w w))
      (extChartAt 𝓘(ℂ, ℂ) w w) := by
    refine HasDerivAt.comp _ ?_ hτa.differentiableAt.hasDerivAt
    rw [hτw]
    exact hσa.differentiableAt.hasDerivAt
  have hone : deriv σ (τ (extChartAt 𝓘(ℂ, ℂ) w w)) * deriv τ (extChartAt 𝓘(ℂ, ℂ) w w) = 1 := by
    rw [← (hcomp.congr_of_eventuallyEq hid.symm).deriv, deriv_id]
  intro h0
  rw [h0, mul_zero] at hone
  exact zero_ne_one hone

/-- An extended natural number with integral image is finite, and its value is that image. -/
theorem enat_map_eq_coe {o : ℕ∞} {k : ℤ} (h : o.map (fun n : ℕ => (n : ℤ)) = (k : WithTop ℤ)) :
    o ≠ ⊤ ∧ ((o.toNat : ℕ) : ℤ) = k := by
  induction o using ENat.recTopCoe with
  | top => simp at h
  | coe m =>
    simp only [ENat.map_natCast, WithTop.coe_eq_coe] at h
    exact ⟨ENat.natCast_ne_top m, by simpa using h⟩

/-- The chart reading of `f - t` has order the order of `f - t` at the place. -/
theorem analyticOrderAt_chartRead_sub (hF : PrimitiveAlongProof.ChartCompatible F)
    (w : Place ℂ F) {f : F} (hf : f ∈ w.toValuationSubring) (t : ℂ)
    (hne : f - algebraMap ℂ F t ≠ 0) :
    (analyticOrderAt (fun z => w.chartRead f z - t) (extChartAt 𝓘(ℂ, ℂ) w w)).map
        (fun n : ℕ => (n : ℤ)) = ((w.ord (f - algebraMap ℂ F t) : ℤ) : WithTop ℤ) := by
  obtain ⟨-, hord⟩ := hF (f - algebraMap ℂ F t) hne w

  have hreg : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) w w),
      f ∈ ((extChartAt 𝓘(ℂ, ℂ) w).symm z).toValuationSubring := by
    have := (continuousAt_extChartAt_symm (I := 𝓘(ℂ, ℂ)) w).preimage_mem_nhds
      (t := {w' : Place ℂ F | f ∈ w'.toValuationSubring})
      (by rw [extChartAt_to_inv]; exact (isOpen_setOf_mem f).mem_nhds hf)
    exact this
  have hEq : (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) w).symm z) (f - algebraMap ℂ F t))
      =ᶠ[𝓝 (extChartAt 𝓘(ℂ, ℂ) w w)] fun z => w.chartRead f z - t := by
    filter_upwards [hreg] with z hz
    rw [Place.chartRead_apply, sub_eq_add_neg, ← map_neg,
      Place.evalAt_add _ (Place.isRational_of_isCurveOver _) hz (Place.algebraMap_mem' _ _), Place.evalAt_algebraMap]
    ring
  rw [meromorphicOrderAt_congr (hEq.filter_mono nhdsWithin_le_nhds)] at hord
  have hA : AnalyticAt ℂ (fun z => w.chartRead f z - t) (extChartAt 𝓘(ℂ, ℂ) w w) :=
    (Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF w hf).sub analyticAt_const
  rw [hA.meromorphicOrderAt_eq] at hord
  exact hord

/-- The derivative of a chart reading is not eventually zero, unless the function is constant. -/
theorem not_eventually_deriv_chartRead_eq_zero (hF : PrimitiveAlongProof.ChartCompatible F)
    (w : Place ℂ F) {f : F} (hf : f ∈ w.toValuationSubring) (hfc : ∀ a : ℂ, f ≠ algebraMap ℂ F a) :
    ¬ ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ, ℂ) w w), deriv (w.chartRead f) z = 0 := by
  intro hd
  set c := extChartAt 𝓘(ℂ, ℂ) w w with hc
  set R := w.chartRead f with hR
  have hA : AnalyticAt ℂ R c :=
    Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF w hf

  have hdc : deriv R c = 0 := by
    have hcont : ContinuousAt (deriv R) c := hA.deriv.continuousAt
    have h1 : Filter.Tendsto (deriv R) (𝓝[≠] c) (𝓝 (deriv R c)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (deriv R) (𝓝[≠] c) (𝓝 0) :=
      tendsto_const_nhds.congr' (hd.mono fun z hz => hz.symm)
    exact tendsto_nhds_unique h1 h2
  have hd' : ∀ᶠ z in 𝓝 c, deriv R z = 0 := by
    have := eventually_nhdsWithin_iff.1 hd
    filter_upwards [this] with z hz
    by_cases hzc : z = c
    · rw [hzc]; exact hdc
    · exact hz hzc

  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hd'.and hA.eventually_analyticAt)
  have hconst : ∀ z ∈ Metric.ball c ε, R z = R c := by
    intro z hz
    refine IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball (convex_ball c ε).isPreconnected
      (fun y hy => (hball y hy).2.differentiableAt.differentiableWithinAt)
      (fun y hy => (hball y hy).1) hz (Metric.mem_ball_self hε)
  have htop : analyticOrderAt (fun z => R z - R c) c = ⊤ := by
    rw [analyticOrderAt_eq_top]
    filter_upwards [Metric.ball_mem_nhds c hε] with z hz
    rw [hconst z hz, sub_self]
  have hne : f - algebraMap ℂ F (R c) ≠ 0 := fun h => hfc (R c) (sub_eq_zero.1 h)
  have hfin := analyticOrderAt_chartRead_sub hF w hf (R c) hne
  rw [htop] at hfin
  simp at hfin

/-- The differential of a non-constant function is a nonzero form. -/
theorem D_ne_zero (hF : PrimitiveAlongProof.ChartCompatible F)
    (hgen : ∀ v : Place ℂ F, v.DCoordGenerates)
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (P₀ : Place ℂ F) {f : F} (hfc : ∀ a : ℂ, f ≠ algebraMap ℂ F a) :
    KaehlerDifferential.D ℂ F f ≠ 0 := by
  have hinf : Infinite (Place ℂ F) := infinite_place P₀
  have hf0 : f ≠ 0 := fun h0 => hfc 0 (by rw [h0, map_zero])
  have hfin : {w : Place ℂ F | f ∉ w.toValuationSubring}.Finite :=
    (Place.ConnectedOfCharted.finite_setOf_ord_ne_zero (K := ℂ) hf0).subset fun w hw =>
      (Place.ord_neg_of_not_mem w hw).ne
  obtain ⟨w, hw⟩ := hfin.infinite_compl.nonempty
  have hfw : f ∈ w.toValuationSubring := by simpa using hw
  have hwgen : w.DCoordGenerates := hgen w
  intro hD
  have hDD := (Place.readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv
    F hfg hF w hfw (1 : F)).1
  rw [hD, smul_zero] at hDD
  apply not_eventually_deriv_chartRead_eq_zero hF w hfw hfc
  filter_upwards [hDD] with z hz
  have h0 : w.readDifferential 0 z = 0 := by
    rw [Place.readDifferential_apply, w.differentialCoeff_zero, Place.chartRead_apply,
      Place.evalAt_zero, zero_mul]
  have h1 : w.chartRead (1 : F) z = 1 := by
    rw [Place.chartRead_apply, Place.evalAt_one]
  rw [h0, h1, one_mul] at hz
  exact hz.symm

/-- The order of `f - t` at a place is the order of vanishing of its chart reading. -/
theorem ord_eq_analyticOrderNatAt (hF : PrimitiveAlongProof.ChartCompatible F)
    (v w : Place ℂ F) (hw : w ∈ (extChartAt 𝓘(ℂ, ℂ) v).source) {f : F}
    (hf : f ∈ w.toValuationSubring) (t : ℂ) (hne : f - algebraMap ℂ F t ≠ 0) :
    analyticOrderAt (fun z => v.chartRead f z - t) (extChartAt 𝓘(ℂ, ℂ) v w) ≠ ⊤ ∧
      w.ord (f - algebraMap ℂ F t) =
        (analyticOrderNatAt (fun z => v.chartRead f z - t) (extChartAt 𝓘(ℂ, ℂ) v w) : ℤ) := by
  have h1 := analyticOrderAt_chartRead_sub hF w hf t hne
  set τ := extChartAt 𝓘(ℂ, ℂ) v ∘ (extChartAt 𝓘(ℂ, ℂ) w).symm with hτ
  have hreads := eventually_chartRead_eq w v w (mem_extChartAt_source w) hw
  have hEq : (fun z => w.chartRead f z - t) =ᶠ[𝓝 (extChartAt 𝓘(ℂ, ℂ) w w)]
      ((fun z => v.chartRead f z - t) ∘ τ) :=
    hreads.mono fun z hz => by simp only [Function.comp_apply, hτ, hz f]
  rw [analyticOrderAt_congr hEq, analyticOrderAt_comp_of_deriv_ne_zero
      (Place.analyticAt_coordChange w v w (mem_extChartAt_source w) hw)
      (deriv_coordChange_ne_zero v w hw)] at h1
  simp only [Function.comp_apply, extChartAt_to_inv] at h1
  obtain ⟨htop, hk⟩ := enat_map_eq_coe h1
  exact ⟨htop, by rw [← hk]; rfl⟩

/-- **A neighbourhood of `t₀` keeps the fibre inside prescribed neighbourhoods.**  If every place
where `f - t₀` vanishes has an open neighbourhood `D v`, then for `t` close enough to `t₀` every
place where `f - t` vanishes lies in one of them. -/
theorem exists_eps_zeros_subset [CompactSpace (Place ℂ F)]
    (hF : PrimitiveAlongProof.ChartCompatible F) {f : F} (t₀ : ℂ)
    (hne : f - algebraMap ℂ F t₀ ≠ 0)
    (Z₀ : Finset (Place ℂ F)) (hZ₀ : ∀ v, v ∈ Z₀ ↔ 0 < v.ord (f - algebraMap ℂ F t₀))
    (D : Place ℂ F → Set (Place ℂ F)) (hDo : ∀ v ∈ Z₀, IsOpen (D v))
    (hDv : ∀ v ∈ Z₀, v ∈ D v) :
    ∃ ε > 0, ∀ t : ℂ, dist t t₀ < ε → ∀ w : Place ℂ F,
      0 < w.ord (f - algebraMap ℂ F t) → ∃ v ∈ Z₀, w ∈ D v := by
  set g₀ := f - algebraMap ℂ F t₀ with hg₀
  set u := g₀⁻¹ with hu
  set Kc : Set (Place ℂ F) := (⋃ v ∈ Z₀, D v)ᶜ with hKc
  have hKcl : IsClosed Kc := (isOpen_biUnion fun v hv => hDo v hv).isClosed_compl
  have hKcpt : IsCompact Kc := hKcl.isCompact
  have hureg : ∀ w ∈ Kc, u ∈ w.toValuationSubring := by
    intro w hw
    have hwZ : w ∉ Z₀ := fun hwZ => hw (Set.mem_biUnion (Finset.mem_coe.2 hwZ) (hDv w hwZ))
    have hord : ¬ 0 < w.ord g₀ := fun h => hwZ ((hZ₀ w).2 h)
    refine Place.mem_of_ord_nonneg w ?_ ?_
    · rw [hu]
      exact inv_ne_zero hne
    · rw [hu, Place.ord_inv]
      omega
  have hcont : ContinuousOn (fun w : Place ℂ F => ‖w.evalAt u‖) Kc := fun w hw =>
    ((continuousAt_evalAt hF w (hureg w hw)).norm).continuousWithinAt
  obtain ⟨M, hM⟩ := hKcpt.exists_bound_of_continuousOn hcont
  refine ⟨1 / (|M| + 1), by positivity, ?_⟩
  intro t ht w hw
  by_contra hcon
  push Not at hcon
  have hwK : w ∈ Kc := by
    simp only [hKc, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    exact fun v hv => hcon v hv
  set gt := f - algebraMap ℂ F t with hgt
  have hgt0 : gt ≠ 0 := fun h0 => by
    rw [h0, Place.ord_zero] at hw
    exact lt_irrefl _ hw
  have hgtmem : gt ∈ w.toValuationSubring := Place.mem_of_ord_nonneg w hgt0 hw.le
  have hval : w.evalAt gt = 0 := Place.evalAt_eq_zero_of_ord_pos w hgt0 hw
  have hdec : g₀ = gt + algebraMap ℂ F (t - t₀) := by
    simp only [hg₀, hgt, map_sub]; ring
  have hg₀mem : g₀ ∈ w.toValuationSubring := by
    rw [hdec]; exact add_mem hgtmem (w.algebraMap_mem' _)
  have hval₀ : w.evalAt g₀ = t - t₀ := by
    rw [hdec, Place.evalAt_add w (Place.isRational_of_isCurveOver w) hgtmem (w.algebraMap_mem' _), hval,
      Place.evalAt_algebraMap, zero_add]
  have hprod : w.evalAt g₀ * w.evalAt u = 1 := by
    rw [← Place.evalAt_mul w (Place.isRational_of_isCurveOver w) hg₀mem (hureg w hwK), hu, mul_inv_cancel₀ hne,
      Place.evalAt_one]
  have hbound : ‖w.evalAt u‖ ≤ |M| := le_trans (by simpa using hM w hwK) (le_abs_self M)
  have h1 : (1 : ℝ) ≤ ‖t - t₀‖ * |M| := by
    calc (1 : ℝ) = ‖w.evalAt g₀ * w.evalAt u‖ := by rw [hprod, norm_one]
      _ = ‖t - t₀‖ * ‖w.evalAt u‖ := by rw [norm_mul, hval₀]
      _ ≤ ‖t - t₀‖ * |M| := by gcongr
  rw [dist_eq_norm] at ht
  have hM0 : 0 ≤ |M| := abs_nonneg M
  have h2 : ‖t - t₀‖ * |M| < 1 := by
    calc ‖t - t₀‖ * |M| ≤ (1 / (|M| + 1)) * |M| := by gcongr
      _ < 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
        linarith
  linarith

end AbelFibre

/-! ## The circle integrals -/

section Analysis

/-- On a compact circle where a function avoids `t₀`, it avoids nearby `t` as well. -/
theorem eventually_forall_sphere_ne {R : ℂ → ℂ} {c t₀ : ℂ} {r : ℝ}
    (hcont : ContinuousOn R (Metric.sphere c r)) (hne : ∀ z ∈ Metric.sphere c r, R z ≠ t₀) :
    ∀ᶠ t in 𝓝 t₀, ∀ z ∈ Metric.sphere c r, R z ≠ t := by
  rcases (Metric.sphere c r).eq_empty_or_nonempty with hemp | hnonempty
  · exact Filter.Eventually.of_forall fun t z hz => by simp [hemp] at hz
  have hc' : ContinuousOn (fun z => ‖R z - t₀‖) (Metric.sphere c r) :=
    (hcont.sub continuousOn_const).norm
  obtain ⟨z₁, hz₁, hmin⟩ := (isCompact_sphere c r).exists_isMinOn hnonempty hc'
  set δ := ‖R z₁ - t₀‖ with hδ
  have hδpos : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 (hne z₁ hz₁))
  filter_upwards [Metric.ball_mem_nhds t₀ hδpos] with t ht z hz hzt
  have hle : δ ≤ ‖R z - t₀‖ := isMinOn_iff.1 hmin z hz
  rw [hzt] at hle
  rw [Metric.mem_ball, dist_eq_norm] at ht
  linarith

/-- **The circle integral of a quotient with simple zeros.**  With simple zeros of `R - t` on the
ball, the integral of `Ψ / (R - t)` is `2 π i` times the sum of `Ψ a / deriv R a`. -/
theorem circleIntegral_div_sub_eq_sum {R Ψ : ℂ → ℂ} {c t : ℂ} {r : ℝ} (hr : 0 < r)
    (hR : ∀ z ∈ Metric.closedBall c r, AnalyticAt ℂ R z)
    (hΨ : ∀ z ∈ Metric.closedBall c r, AnalyticAt ℂ Ψ z)
    (hne : ∀ z ∈ Metric.sphere c r, R z ≠ t) (Zf : Finset ℂ)
    (hZf : ∀ a, a ∈ Zf ↔ a ∈ Metric.ball c r ∧ R a = t) (hsimple : ∀ a ∈ Zf, deriv R a ≠ 0) :
    (∮ z in C(c, r), Ψ z / (R z - t)) =
      2 * Real.pi * Complex.I * ∑ a ∈ Zf, Ψ a / deriv R a := by
  refine Complex.circleIntegral_eq_sum_residue_of_simplePole hr (fun z => Ψ z / (R z - t))
    (fun a => Ψ a / deriv R a) Zf (fun a ha => ((hZf a).1 ha).1) ?_ ?_
  · intro z hz hzZ
    have hRt : R z - t ≠ 0 := by
      intro h0
      have hzt : R z = t := sub_eq_zero.1 h0
      rcases (Metric.mem_closedBall.1 hz).lt_or_eq with hlt | heq
      · exact hzZ ((hZf z).2 ⟨Metric.mem_ball.2 hlt, hzt⟩)
      · exact hne z (Metric.mem_sphere.2 heq) hzt
    exact (hΨ z hz).div ((hR z hz).sub analyticAt_const) hRt
  · intro a ha
    obtain ⟨haball, hRa⟩ := (hZf a).1 ha
    have ha' : a ∈ Metric.closedBall c r := Metric.ball_subset_closedBall haball
    have hRan : AnalyticAt ℂ R a := hR a ha'
    have hΨan : AnalyticAt ℂ Ψ a := hΨ a ha'
    have h1 : analyticOrderAt (fun z => R z - t) a = (1 : ℕ) := by
      have := hRan.analyticOrderAt_sub_eq_one_of_deriv_ne_zero (hsimple a ha)
      rw [hRa] at this
      rw [Nat.cast_one]
      exact this
    have hRt : AnalyticAt ℂ (fun z => R z - t) a := hRan.sub analyticAt_const
    obtain ⟨q, hqa, hq0, hfac⟩ := hRt.analyticOrderAt_eq_natCast.1 h1
    have hfun : (fun z => R z - t) =ᶠ[𝓝 a] fun z => (z - a) * q z :=
      hfac.mono fun z hz => by simpa only [pow_one, smul_eq_mul] using hz
    have hqd : deriv R a = q a := by
      have hd : HasDerivAt (fun z => (z - a) * q z) (1 * q a + (a - a) * deriv q a) a :=
        ((hasDerivAt_id a).sub_const a).mul hqa.differentiableAt.hasDerivAt
      have h2 : deriv (fun z => R z - t) a = q a := by rw [hfun.deriv_eq, hd.deriv]; ring
      rw [← h2, deriv_sub_const]

    set p : ℂ → ℂ := fun z => Ψ z / q z with hp
    have hpa : AnalyticAt ℂ p a := hΨan.div hqa hq0
    obtain ⟨pp, hpp⟩ := hpa
    have hds : AnalyticAt ℂ (dslope p a) a := ⟨_, hpp.has_fpower_series_dslope_fslope⟩
    refine ⟨dslope p a, hds, ?_⟩
    have hq_ne : ∀ᶠ z in 𝓝 a, q z ≠ 0 := hqa.continuousAt.eventually_ne hq0
    have hall : ∀ᶠ z in 𝓝[≠] a, q z ≠ 0 ∧ (R z - t = (z - a) * q z) ∧ z ≠ a := by
      refine (eventually_nhdsWithin_of_eventually_nhds (hq_ne.and hfun)).mp ?_
      filter_upwards [self_mem_nhdsWithin] with z hz h
      exact ⟨h.1, h.2, hz⟩
    filter_upwards [hall] with z ⟨hqz, hRz, hza⟩
    have hza' : z - a ≠ 0 := sub_ne_zero.2 hza
    rw [hRz, hqd, dslope_of_ne _ hza, slope_def_field, hp]
    field_simp
    ring

/-- A function on a ball whose derivative vanishes off the centre is constant. -/
theorem eq_of_hasDerivAt_zero_off_center {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {L L' : ℂ → E} {t₀ : ℂ} {ε : ℝ}
    (hL : ∀ t ∈ Metric.ball t₀ ε, HasDerivAt L (L' t) t)
    (h0 : ∀ t ∈ Metric.ball t₀ ε, t ≠ t₀ → L' t = 0) :
    ∀ t ∈ Metric.ball t₀ ε, L t = L t₀ := by
  intro t ht
  have hε : 0 < ε := Metric.pos_of_mem_ball ht
  have hdiff : DifferentiableOn ℂ L (Metric.ball t₀ ε) := fun s hs =>
    (hL s hs).differentiableAt.differentiableWithinAt
  have hderiv : ∀ s ∈ Metric.ball t₀ ε, deriv L s = L' s := fun s hs => (hL s hs).deriv
  have hA : AnalyticAt ℂ L t₀ := hdiff.analyticAt (Metric.ball_mem_nhds t₀ hε)
  have hc : ContinuousAt (deriv L) t₀ := hA.deriv.continuousAt
  have hd0 : deriv L t₀ = 0 := by
    have h1 : Filter.Tendsto (deriv L) (𝓝[≠] t₀) (𝓝 (deriv L t₀)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ s in 𝓝[≠] t₀, deriv L s = 0 := by
      have hb : ∀ᶠ s in 𝓝 t₀, s ∈ Metric.ball t₀ ε := Metric.ball_mem_nhds t₀ hε
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hb, self_mem_nhdsWithin]
        with s hs hs'
      rw [hderiv s hs, h0 s hs hs']
    have h2 : Filter.Tendsto (deriv L) (𝓝[≠] t₀) (𝓝 0) :=
      tendsto_const_nhds.congr' (hev.mono fun s hs => hs.symm)
    exact tendsto_nhds_unique h1 h2
  have hEq : Set.EqOn (deriv L) 0 (Metric.ball t₀ ε) := by
    intro s hs
    by_cases hst : s = t₀
    · rw [hst]; exact hd0
    · rw [hderiv s hs, h0 s hs hst]; rfl
  exact IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball (convex_ball t₀ ε).isPreconnected
    hdiff hEq ht (Metric.mem_ball_self hε)

end Analysis

/-! ## A double sum over a fibre -/

section Combinatorics

/-- **Regrouping a sum over a fibre.**  A sum over `S` is a sum over a finite index set `Z₀` and
the fibres `Zf v` of a surjection `sy`, provided `sy` is injective across distinct indices. -/
theorem sum_eq_sum_sum {α β γ M : Type*} [AddCommMonoid M]
    (S : Finset α) (Z₀ : Finset β) (Zf : β → Finset γ) (sy : β → γ → α)
    (hsurj : ∀ w ∈ S, ∃ v ∈ Z₀, ∃ a ∈ Zf v, sy v a = w)
    (hmem : ∀ v ∈ Z₀, ∀ a ∈ Zf v, sy v a ∈ S)
    (hinj : ∀ v ∈ Z₀, ∀ v' ∈ Z₀, ∀ a ∈ Zf v, ∀ a' ∈ Zf v', sy v a = sy v' a' → v = v' ∧ a = a')
    (cf : α → M) :
    ∑ w ∈ S, cf w = ∑ v ∈ Z₀, ∑ a ∈ Zf v, cf (sy v a) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ => sy x.1 x.2) ?_ ?_ ?_ ?_
  · rintro ⟨v, a⟩ hx
    obtain ⟨hv, ha⟩ := Finset.mem_sigma.1 hx
    exact hmem v hv a ha
  · rintro ⟨v, a⟩ hx ⟨v', a'⟩ hx' h
    obtain ⟨hv, ha⟩ := Finset.mem_sigma.1 hx
    obtain ⟨hv', ha'⟩ := Finset.mem_sigma.1 hx'
    obtain ⟨rfl, rfl⟩ := hinj v hv v' hv' a ha a' ha' h
    rfl
  · intro w hw
    obtain ⟨v, hv, a, ha, rfl⟩ := hsurj w hw
    exact ⟨⟨v, a⟩, Finset.mem_sigma.2 ⟨hv, ha⟩, rfl⟩
  · intros; rfl

end Combinatorics

/-! ## The local data at a fibre place -/

section LocalData

variable {F : Type*} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [ConnectedSpace (Place ℂ F)]

/-- **A ball of primitives, with the Abel–Jacobi membership**, at the chart hypothesis of this
module's rows: the pin's local-lift conclusion read on the ball of `exists_ball`. -/
private theorem exists_ball_abelJacobiVec_local
    (hF : PrimitiveAlongProof.ChartCompatible F)
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    {n : ℕ} (b : Fin n → Ω[F⁄ℂ]) (hb : ∀ i, b i ∈ regularDifferentials ℂ F) (P₀ P : Place ℂ F) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r ⊆ (extChartAt 𝓘(ℂ, ℂ) P).target ∧
      ∃ Φ : Fin n → ℂ → ℂ,
        (∀ i, ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r,
          HasDerivAt (Φ i) (P.readDifferential (b i) z) z) ∧
        ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) P P) r,
          abelJacobiVec b P₀ ((extChartAt 𝓘(ℂ, ℂ) P).symm z) - abelJacobiVec b P₀ P -
              (fun i => Φ i z - Φ i (extChartAt 𝓘(ℂ, ℂ) P P)) ∈ pathPeriodLattice b := by
  have hgen : ∀ v : Place ℂ F, v.DCoordGenerates := by
    obtain ⟨x, hx, hfd⟩ := hfg
    have hEff : Algebra.EssFiniteType ℂ F :=
      essFiniteType_of_transcendental_of_finiteDimensional hx hfd
    exact dCoordGenerates_of_isCurveOver
  have hprim : ∀ i, PrimOK (b i) := fun i {P Q} γ =>
    exists_isPrimitiveAlong_of_mem_regularDifferentials F hfg hF (b i) (hb i) γ
  have hpath : LocallyPathConnectedSpace (Place ℂ F) :=
    ChartedSpace.locallyPathConnectedSpace ℂ (Place ℂ F)
  have hconn : PathConnectedSpace (Place ℂ F) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨r, hr, htar, hgood, hΦex⟩ := exists_ball hF hgen b hb P
  choose Φ hΦ using hΦex
  refine ⟨r, hr, htar, Φ, hΦ, fun z hz => ?_⟩
  exact abelJacobiVec_local hF hfg hgen hprim P (PathConnectedSpace.somePath P₀ P) htar hgood hΦ hz

/-- **The local data at a simple fibre place.**  Near a place where `f - t₀` vanishes, the
chart reading of `f` has a simple zero, its derivative does not vanish off the centre, and the
reading of each basis form is the product of its coefficient with that derivative. -/
theorem local_data (hF : PrimitiveAlongProof.ChartCompatible F)
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    {n : ℕ} (bb : Fin n → Ω[F⁄ℂ]) (hbb : ∀ i, bb i ∈ regularDifferentials ℂ F) (P₀ : Place ℂ F)
    {f : F} (h : Fin n → F) (hh : ∀ i, bb i = h i • KaehlerDifferential.D ℂ F f)
    (hfc : ∀ a : ℂ, f ≠ algebraMap ℂ F a)
    (t₀ : ℂ) (v : Place ℂ F) (hv : 0 < v.ord (f - algebraMap ℂ F t₀))
    (O : Set (Place ℂ F)) (hO : IsOpen O) (hvO : v ∈ O) :
    ∃ ρ : ℝ, ∃ Φ : Fin n → ℂ → ℂ, 0 < ρ ∧
      Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ρ ⊆ (extChartAt 𝓘(ℂ, ℂ) v).target ∧
      (∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ρ,
        (extChartAt 𝓘(ℂ, ℂ) v).symm z ∈ O ∧
          f ∈ ((extChartAt 𝓘(ℂ, ℂ) v).symm z).toValuationSubring) ∧
      (∀ i, ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ρ,
        HasDerivAt (Φ i) (v.readDifferential (bb i) z) z) ∧
      (∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ρ,
        abelJacobiVec bb P₀ ((extChartAt 𝓘(ℂ, ℂ) v).symm z) - abelJacobiVec bb P₀ v -
            (fun i => Φ i z - Φ i (extChartAt 𝓘(ℂ, ℂ) v v)) ∈ pathPeriodLattice bb) ∧
      (∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ρ, AnalyticAt ℂ (v.chartRead f) z) ∧
      v.chartRead f (extChartAt 𝓘(ℂ, ℂ) v v) = t₀ ∧
      (∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ρ, z ≠ extChartAt 𝓘(ℂ, ℂ) v v →
        v.chartRead f z ≠ t₀ ∧ deriv (v.chartRead f) z ≠ 0 ∧
          ∀ i, v.readDifferential (bb i) z = v.chartRead (h i) z * deriv (v.chartRead f) z) := by
  set c := extChartAt 𝓘(ℂ, ℂ) v v with hc
  have hne : f - algebraMap ℂ F t₀ ≠ 0 := fun h0 => hfc t₀ (sub_eq_zero.1 h0)

  have hgv : f - algebraMap ℂ F t₀ ∈ v.toValuationSubring :=
    Place.mem_of_ord_nonneg v hne hv.le
  have hfv : f ∈ v.toValuationSubring := by
    have : f = (f - algebraMap ℂ F t₀) + algebraMap ℂ F t₀ := by ring
    rw [this]; exact add_mem hgv (v.algebraMap_mem' _)
  have hval : v.chartRead f c = t₀ := by
    rw [hc, chartRead_center]
    have : f = (f - algebraMap ℂ F t₀) + algebraMap ℂ F t₀ := by ring
    rw [this, Place.evalAt_add v (Place.isRational_of_isCurveOver v) hgv (v.algebraMap_mem' _),
      Place.evalAt_eq_zero_of_ord_pos v hne hv, Place.evalAt_algebraMap, zero_add]

  obtain ⟨r₁, hr₁, htar₁, Φ, hΦ, hAJ⟩ :=
    exists_ball_abelJacobiVec_local hF hfg bb hbb P₀ v

  have hRc : AnalyticAt ℂ (v.chartRead f) c :=
    Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF v hfv
  have hordfin : analyticOrderAt (fun z => v.chartRead f z - t₀) c ≠ ⊤ :=
    (enat_map_eq_coe (analyticOrderAt_chartRead_sub hF v hfv t₀ hne)).1
  have hR5 : ∀ᶠ z in 𝓝[≠] c, v.chartRead f z ≠ t₀ := by
    rcases (hRc.sub analyticAt_const : AnalyticAt ℂ (fun z => v.chartRead f z - t₀) c)
      |>.eventually_eq_zero_or_eventually_ne_zero with h0 | h1
    · exact absurd (analyticOrderAt_eq_top.2 h0) hordfin
    · exact h1.mono fun z hz h0 => hz (sub_eq_zero.2 h0)
  have hR6 : ∀ᶠ z in 𝓝[≠] c, deriv (v.chartRead f) z ≠ 0 := by
    rcases hRc.deriv.eventually_eq_zero_or_eventually_ne_zero with h0 | h1
    · exact absurd (h0.filter_mono nhdsWithin_le_nhds)
        (not_eventually_deriv_chartRead_eq_zero hF v hfv hfc)
    · exact h1
  have hR7 : ∀ᶠ z in 𝓝[≠] c,
      ∀ i, v.readDifferential (bb i) z = v.chartRead (h i) z * deriv (v.chartRead f) z := by
    refine Filter.eventually_all.2 fun i => ?_
    have := (Place.readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv
      F hfg hF v hfv (h i)).1
    rw [← hh i] at this
    exact this
  have hpunct : ∀ᶠ z in 𝓝 c, z ≠ c → v.chartRead f z ≠ t₀ ∧ deriv (v.chartRead f) z ≠ 0 ∧
      ∀ i, v.readDifferential (bb i) z = v.chartRead (h i) z * deriv (v.chartRead f) z :=
    eventually_nhdsWithin_iff.1 (hR5.and (hR6.and hR7))
  have hOf : ∀ᶠ z in 𝓝 c, (extChartAt 𝓘(ℂ, ℂ) v).symm z ∈ O ∧
      f ∈ ((extChartAt 𝓘(ℂ, ℂ) v).symm z).toValuationSubring := by
    have := (continuousAt_extChartAt_symm (I := 𝓘(ℂ, ℂ)) v).preimage_mem_nhds
      (t := O ∩ {w' : Place ℂ F | f ∈ w'.toValuationSubring})
      (by
        rw [extChartAt_to_inv]
        exact (hO.inter (isOpen_setOf_mem f)).mem_nhds ⟨hvO, hfv⟩)
    exact this
  have htarget : ∀ᶠ z in 𝓝 c, z ∈ (extChartAt 𝓘(ℂ, ℂ) v).target := extChartAt_target_mem_nhds v
  have hball₁ : ∀ᶠ z in 𝓝 c, z ∈ Metric.ball c r₁ := Metric.ball_mem_nhds c hr₁
  obtain ⟨ρ, hρ, hall⟩ := Metric.eventually_nhds_iff_ball.1
    (htarget.and (hOf.and (hball₁.and (hRc.eventually_analyticAt.and hpunct))))
  refine ⟨ρ, Φ, hρ, fun z hz => (hall z hz).1, fun z hz => (hall z hz).2.1,
    fun i z hz => hΦ i z (hall z hz).2.2.1, fun z hz => hAJ z (hall z hz).2.2.1,
    fun z hz => (hall z hz).2.2.2.1, hval, fun z hz hzc => (hall z hz).2.2.2.2 hzc⟩

end LocalData

end FibreSumProof

end AlgebraicCurve

/-
The forward Abel chain, level one: the Abel–Jacobi vector of a differential family is locally a
sum of primitives modulo the path period lattice, and the fibre sum of a simple zero divisor of a
function is constant.

The statements are transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof bodies are the port's. Pin sources
wired below.

The rows of this module:

* `exists_ball_abelJacobiVec_sub_sub_mem_pathPeriodLattice` — on a ball in the chart at a place,
  the difference `A(Q) − A(P) − (Φ(Q) − Φ(P))` of the Abel–Jacobi vector against a vector of
  primitives of the basis forms lies in the period lattice. This is the local lift of the
  Abel–Jacobi map; it is what makes the map well defined modulo the lattice, and it is the
  starting point of the fibre-sum argument.
* `sum_fibre_evalAt_eq_zero_of_smul_D_mem_regularDifferentials` — for a function with only simple
  zeros, the sum of the values of `h` over the fibre of `f` vanishes, when `h • Df` is a regular
  differential. The proof is the trace of residues over an alg-closed field: every fibre place is a
  simple pole of `h • Df / g`, the residues add to zero by the residue theorem, and each residue is
  the value of `h` there, the residue field being the base field.

Reused, not re-proved: `Place.ord_neg_of_not_mem`, `Place.mem_of_ord_nonneg` (`Defs/PushPull.lean`);
`Place.isOpen_setOf_mem_toValuationSubring` (`Place/ChartAnalytic.lean`);
`Place.analyticAt_coordChange` (`Place/AnalyticCoord.lean`);
`Place.readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv` (`Place/ReadDifferential.lean`);
`PrimitiveAlongProof.differentialCoeff_mem`, `AlgebraicCurve.exists_isPrimitiveAlong_of_mem_regularDifferentials`
(`AbelJacobi/PrimitiveAlong.lean`); `CellPeriods.pathIntegral_{trans,symm}`,
`CellPeriods.isPrimitiveAlong_symm`, `CellPeriods.pathIntegral_eq_of_isPrimitiveAlong`,
`CellPeriods.sub_eq_sub_of_isPrimitiveAlong` (`AbelJacobi/PathPrimitive.lean`);
`dCoordGenerates_of_isCurveOver` (`Canonical/DCoordGenerates.lean`),
`essFiniteType_of_transcendental_of_finiteDimensional` (`IsCurveOver/EssFiniteType.lean`).

The chart-reading prelude (`eventually_chartRead_eq`, `analyticAt_chartRead`, `transition`), the
straight-segment prelude (`segPath`, `isPrimitiveAlong_segPath`, `pathIntegral_segPath`), the ball
of primitives (`exists_ball`) and the local Abel–Jacobi rows (`PrimOK`, `abelJacobiVec_sub_mem`,
`abelJacobiVec_local`) are public here: they are the shared vocabulary of the pin's
`S_AlgebraicCurve_span_real_pathPeriodLattice_eq_top`-side rows too, and are homed once.

spec-pin: Theorems/Thm_AlgebraicCurve_exists_ball_abelJacobiVec_sub_sub_mem_pathPeriodLattice.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_exists_ball_abelJacobiVec_sub_sub_mem_pathPeriodLattice.lean
spec-pin: Theorems/Thm_AlgebraicCurve_sum_fibre_evalAt_eq_zero_of_smul_D_mem_regularDifferentials.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_sum_fibre_evalAt_eq_zero_of_smul_D_mem_regularDifferentials.lean
spec-pin: Theorems/Thm_AlgebraicCurve_eventually_abelJacobiDiv_fibre_sub_mem_pathPeriodLattice.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_eventually_abelJacobiDiv_fibre_sub_mem_pathPeriodLattice.lean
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

end FibreSumProof

open FibreSumProof in
/-- **The local lift of the Abel–Jacobi map, in the pin's form.**  For a family of regular
differentials and any two places, there is a ball in the chart at the second place on which the
Abel–Jacobi vector minus a vector of primitives is a period. -/
theorem exists_ball_abelJacobiVec_sub_sub_mem_pathPeriodLattice
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    {n : ℕ} (b : Fin n → Ω[F⁄ℂ]) (hb : ∀ i, b i ∈ regularDifferentials ℂ F)
    (P₀ P : Place ℂ F) :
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
  have hF' : PrimitiveAlongProof.ChartCompatible F := hF
  have hprim : ∀ i, PrimOK (b i) := fun i {P Q} γ =>
    exists_isPrimitiveAlong_of_mem_regularDifferentials F hfg hF (b i) (hb i) γ
  have hpath : LocallyPathConnectedSpace (Place ℂ F) :=
    ChartedSpace.locallyPathConnectedSpace ℂ (Place ℂ F)
  have hconn : PathConnectedSpace (Place ℂ F) := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨r, hr, htar, hgood, hΦex⟩ := exists_ball hF' hgen b hb P
  choose Φ hΦ using hΦex
  refine ⟨r, hr, htar, Φ, hΦ, fun z hz => ?_⟩
  exact abelJacobiVec_local hF' hfg hgen hprim P (PathConnectedSpace.somePath P₀ P) htar hgood hΦ hz

namespace SumFibreTraceProof

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- A unit of the valuation subring has order zero. -/
private theorem ord_eq_zero_of_isUnit (v : Place K F) {a : v.toValuationSubring}
    (ha : IsUnit a) : v.ord (a : F) = 0 := by
  have h := v.ord_coe_unit ha.unit
  rwa [IsUnit.unit_spec] at h

/-- At a simple zero of `g` the coefficient `g⁻¹ * e` of `h • D g = e • dCoord`, multiplied
by the uniformizer, has residue the residue of `h`: the chart reading of `h` near the
point. -/
private theorem local_simple_zero [∀ w : Place K F, w.DCoordGenerates]
    [Nontrivial (Ω[F⁄K])]
    (hreg : ∀ (w : Place K F) (u : F), u ≠ 0 → w.ord u = 0 →
      w.differentialCoeff (D K F u) = 0 ∨ 0 ≤ w.ord (w.differentialCoeff (D K F u)))
    (v : Place K F) {g h e : F} (hg1 : v.ord g = 1) (he : e ∈ v.toValuationSubring)
    (hωe : h • D K F g = e • v.dCoord) :
    ∃ (hh : h ∈ v.toValuationSubring)
      (hm : v.uniformizer * (g⁻¹ * e) ∈ v.toValuationSubring),
      IsLocalRing.residue v.toValuationSubring ⟨v.uniformizer * (g⁻¹ * e), hm⟩
        = IsLocalRing.residue v.toValuationSubring ⟨h, hh⟩ := by
  have hπ0 : v.uniformizer ≠ 0 := v.uniformizer_ne_zero
  have hπ1 : v.ord v.uniformizer = 1 := v.ord_uniformizer
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [v.ord_zero] at hg1
    exact zero_ne_one hg1

  set w : F := g * v.uniformizer⁻¹ with hwdef
  have hw0 : w ≠ 0 := mul_ne_zero hg0 (inv_ne_zero hπ0)
  have hw : v.ord w = 0 := by
    rw [hwdef, v.ord_mul hg0 (inv_ne_zero hπ0), v.ord_inv, hg1, hπ1]; norm_num
  have hgw : g = w * v.uniformizer := by rw [hwdef, inv_mul_cancel_right₀ hπ0]
  have wmem : w ∈ v.toValuationSubring := v.mem_toValuationSubring_of_ord_nonneg_alt hw0 hw.ge
  have wunit : IsUnit (⟨w, wmem⟩ : v.toValuationSubring) := v.isUnit_mk_of_ord_eq_zero hw0 hw

  set c : F := v.differentialCoeff (D K F w) with hcdef
  have hregc : c = 0 ∨ 0 ≤ v.ord c := hreg v w hw0 hw
  have hDw : D K F w = c • v.dCoord := (v.differentialCoeff_smul_dCoord _).symm
  have hDg : D K F g = (w + v.uniformizer * c) • v.dCoord := by
    rw [hgw, Derivation.leibniz, hDw, smul_smul, ← v.dCoord_eq, add_smul]
  have ha : v.differentialCoeff (D K F g) = w + v.uniformizer * c :=
    v.differentialCoeff_unique hDg
  have pcmem : v.uniformizer * c ∈ v.toValuationSubring := by
    rcases eq_or_ne c 0 with hc0 | hc0
    · rw [hc0, mul_zero]; exact zero_mem _
    · have hc := hregc.resolve_left hc0
      refine v.mem_toValuationSubring_of_ord_nonneg_alt (mul_ne_zero hπ0 hc0) ?_
      rw [v.ord_mul hπ0 hc0, hπ1]; omega
  have pcres : IsLocalRing.residue v.toValuationSubring ⟨v.uniformizer * c, pcmem⟩ = 0 := by
    rcases eq_or_ne c 0 with hc0 | hc0
    · have h0 : (⟨v.uniformizer * c, pcmem⟩ : v.toValuationSubring) = 0 := by
        apply Subtype.ext
        rw [ZeroMemClass.coe_zero]
        show v.uniformizer * c = 0
        rw [hc0, mul_zero]
      rw [h0, map_zero]
    · have hc := hregc.resolve_left hc0
      refine Place.residue_eq_zero_of_ord_pos v pcmem ?_
      rw [v.ord_mul hπ0 hc0, hπ1]; omega
  have amem : w + v.uniformizer * c ∈ v.toValuationSubring := add_mem wmem pcmem
  have hares : IsLocalRing.residue v.toValuationSubring ⟨w + v.uniformizer * c, amem⟩
      = IsLocalRing.residue v.toValuationSubring ⟨w, wmem⟩ := by
    have hsplit : (⟨w + v.uniformizer * c, amem⟩ : v.toValuationSubring)
        = ⟨w, wmem⟩ + ⟨v.uniformizer * c, pcmem⟩ := by
      apply Subtype.ext
      rw [AddMemClass.coe_add]
    rw [hsplit, map_add, pcres, add_zero]
  have aunit : IsUnit (⟨w + v.uniformizer * c, amem⟩ : v.toValuationSubring) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, hares, IsLocalRing.residue_ne_zero_iff_isUnit]
    exact wunit
  have ha0 : w + v.uniformizer * c ≠ 0 := by
    intro h0
    apply aunit.ne_zero
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero]
    exact h0
  have horda : v.ord (w + v.uniformizer * c) = 0 := by

    have h' := ord_eq_zero_of_isUnit v aunit
    exact h'

  have hcoef1 : v.differentialCoeff (h • D K F g) = e := v.differentialCoeff_unique hωe
  have hcoef2 : v.differentialCoeff (h • D K F g) = h * (w + v.uniformizer * c) := by
    rw [v.differentialCoeff_smul, ha]
  have heq : h * (w + v.uniformizer * c) = e := hcoef2.symm.trans hcoef1

  have hh : h ∈ v.toValuationSubring := by
    rcases eq_or_ne h 0 with hh0 | hh0
    · rw [hh0]; exact zero_mem _
    · have he0 : e ≠ 0 := by rw [← heq]; exact mul_ne_zero hh0 ha0
      have horde : 0 ≤ v.ord e := (Place.mem_iff_ord_nonneg v he0).mp he
      refine (Place.mem_iff_ord_nonneg v hh0).mpr ?_
      have hord := congrArg v.ord heq
      rw [v.ord_mul hh0 ha0, horda, add_zero] at hord
      rw [hord]; exact horde

  have hwinv_mem : w⁻¹ ∈ v.toValuationSubring :=
    v.mem_toValuationSubring_of_ord_nonneg_alt (inv_ne_zero hw0) (by rw [v.ord_inv, hw, neg_zero])
  have hπge : v.uniformizer * (g⁻¹ * e) = w⁻¹ * e := by
    rw [hgw, mul_inv, mul_comm w⁻¹, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hπ0, one_mul]
  have hm : v.uniformizer * (g⁻¹ * e) ∈ v.toValuationSubring := by
    rw [hπge]; exact mul_mem hwinv_mem he
  refine ⟨hh, hm, ?_⟩

  have hXW : (⟨v.uniformizer * (g⁻¹ * e), hm⟩ : v.toValuationSubring) * ⟨w, wmem⟩
      = ⟨h, hh⟩ * ⟨w + v.uniformizer * c, amem⟩ := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul]
    show v.uniformizer * (g⁻¹ * e) * w = h * (w + v.uniformizer * c)
    rw [heq, hπge, mul_comm w⁻¹ e, mul_assoc, inv_mul_cancel₀ hw0, mul_one]
  have hres := congrArg (IsLocalRing.residue v.toValuationSubring) hXW
  rw [map_mul, map_mul, hares] at hres
  exact mul_right_cancel₀ ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr wunit) hres

/-- The trace sum of the residue theorem over `K`, in the form the fibre computation
consumes: summing the `K`-traces of the canonical local residues of `a * coefficient`. -/
private theorem finsum_trace_res_eq_zero [IsAlgClosed K]
    [HasCanonicalDivisor (K := K) (F := F)] [∀ w : Place K F, w.DCoordGenerates]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [Module.Finite (RatFunc K) F]
    [Algebra.IsSeparable (RatFunc K) F] [IsCurveOver K F] [HasCanonicalLocalResidueKStar K F]
    {η : Ω[F⁄K]} (hη : η ≠ 0) (a : F) :
    ∑ᶠ v : Place K F, Algebra.trace K v.ResidueField
        ((HasCanonicalLocalResidueKStar.dataKStar v).res (a * v.differentialCoeff η)) = 0 := by
  classical
  have : Algebra.IsIntegral (RatFunc K) F := Algebra.IsIntegral.of_finite (RatFunc K) F
  have : IsCurveOver K (RatFunc K) := AlgebraicCurve.isCurveOver_ratFunc K
  have : FiniteDimensional (IntermediateField.adjoin K ({RatFunc.X} : Set (RatFunc K)))
      (RatFunc K) := by
    refine Module.Finite.of_surjective
      (Algebra.linearMap (IntermediateField.adjoin K ({RatFunc.X} : Set (RatFunc K)))
        (RatFunc K)) fun y => ?_
    refine ⟨⟨y, ?_⟩, rfl⟩
    rw [RatFunc.adjoin_X]
    exact IntermediateField.mem_top
  have : Algebra.EssFiniteType K (RatFunc K) :=
    AlgebraicCurve.essFiniteType_of_transcendental_of_finiteDimensional
      (RatFunc.transcendental_X (K := K)) inferInstance
  have : ∀ u : Place K (RatFunc K), u.DCoordGenerates :=
    AlgebraicCurve.dCoordGenerates_of_isCurveOver
  have hRT : ResidueTheoremK K F := AlgebraicCurve.residueTheoremK_of_isAlgClosed
  have h := hRT HasCanonicalLocalResidueKStar.dataKStar hη a
  rw [weilOfKaehlerK_apply] at h
  refine Eq.trans (finsum_congr fun v => ?_) h
  rw [kaehlerResidueTermKFam_apply]
  rfl

/-- The fibre computation: the trace sum of `finsum_trace_res_eq_zero` is supported in the
simple-zero fibre `Z`, where each term is `v.evalAt h`. -/
private theorem main [IsAlgClosed K] [CharZero K]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    [IsCurveOver K F]
    (f h : F) (hω : h • D K F f ∈ regularDifferentials K F) (t : K)
    (hsimple : ∀ v : Place K F,
      0 < v.ord (f - algebraMap K F t) → v.ord (f - algebraMap K F t) = 1)
    (Z : Finset (Place K F)) (hZ : ∀ v : Place K F, v ∈ Z ↔ 0 < v.ord (f - algebraMap K F t)) :
    ∑ v ∈ Z, v.evalAt h = 0 := by
  classical
  set g : F := f - algebraMap K F t with hgdef

  rcases eq_or_ne g 0 with hg0 | hg0
  · have hZe : Z = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by
      have hpos := (hZ v).mp hv
      rw [hg0, v.ord_zero] at hpos
      exact lt_irrefl _ hpos
    rw [hZe, Finset.sum_empty]
  obtain ⟨x, hx, hfd⟩ := hfg
  have := hfd

  have : Algebra.EssFiniteType K F :=
    AlgebraicCurve.essFiniteType_of_transcendental_of_finiteDimensional hx hfd
  have : ∀ w : Place K F, w.DCoordGenerates :=
    AlgebraicCurve.dCoordGenerates_of_isCurveOver
  have hreg := AlgebraicCurve.localUnitDerivativeRegular_of_isCurveOver (K := K) (F' := F)
  have hrat : ∀ v : Place K F, v.IsRational := fun v => Place.isRational_of_isCurveOver v

  have hDg : D K F g = D K F f := by
    rw [hgdef, map_sub, Derivation.map_algebraMap, sub_zero]
  have hωv : ∀ v : Place K F, ∃ e ∈ v.toValuationSubring, h • D K F g = e • v.dCoord := by
    intro v
    rw [hDg]
    exact (mem_regularDifferentials_iff.mp hω) v
  choose e he hωe using hωv
  have hcoef : ∀ v : Place K F, v.differentialCoeff (h • D K F f) = e v := fun v =>
    v.differentialCoeff_unique (by rw [← hDg]; exact hωe v)
  have hZ1 : ∀ v ∈ Z, v.ord g = 1 := fun v hv => hsimple v ((hZ v).mp hv)
  have hloc : ∀ v ∈ Z, ∃ (hh : h ∈ v.toValuationSubring)
      (hm : v.uniformizer * (g⁻¹ * e v) ∈ v.toValuationSubring),
      IsLocalRing.residue v.toValuationSubring ⟨v.uniformizer * (g⁻¹ * e v), hm⟩
        = IsLocalRing.residue v.toValuationSubring ⟨h, hh⟩ :=
    fun v hv => local_simple_zero hreg v (hZ1 v hv) (he v) (hωe v)
  by_cases hω0 : h • D K F f = 0
  ·
    refine Finset.sum_eq_zero fun v hv => ?_
    obtain ⟨hh, hm, hres⟩ := hloc v hv
    have he0 : e v = 0 := by rw [← hcoef v, hω0, v.differentialCoeff_zero]
    have hres0 : IsLocalRing.residue v.toValuationSubring ⟨h, hh⟩ = 0 := by
      rw [← hres]
      have h0 : (⟨v.uniformizer * (g⁻¹ * e v), hm⟩ : v.toValuationSubring) = 0 := by
        apply Subtype.ext
        rw [ZeroMemClass.coe_zero]
        show v.uniformizer * (g⁻¹ * e v) = 0
        rw [he0, mul_zero, mul_zero]
      rw [h0, map_zero]
    rw [v.evalAt_of_mem hh, hres0, ← map_zero (algebraMap K v.ResidueField),
      v.residueInv_algebraMap]
  ·
    have : HasCanonicalDivisor (K := K) (F := F) :=
      AlgebraicCurve.hasCanonicalDivisor_of_isCurveOver

    have : Algebra.IsSeparable K⟮x⟯ F := inferInstance
    set ex : RatFunc K ≃ₐ[K] K⟮x⟯ := RatFunc.algEquivOfTranscendental x hx with hex
    let : Algebra (RatFunc K) F := ((algebraMap K⟮x⟯ F).comp ex.toAlgHom.toRingHom).toAlgebra
    have hsq : RingHom.comp (algebraMap (RatFunc K) F) (ex.symm.toRingEquiv : K⟮x⟯ →+* RatFunc K)
        = RingHom.comp (RingEquiv.refl F : F →+* F) (algebraMap K⟮x⟯ F) := by
      refine RingHom.ext fun a => ?_
      show algebraMap K⟮x⟯ F (ex (ex.symm a)) = algebraMap K⟮x⟯ F a
      rw [ex.apply_symm_apply]
    have : IsScalarTower K (RatFunc K) F :=
      IsScalarTower.of_algebraMap_eq fun a => by
        show algebraMap K F a = algebraMap K⟮x⟯ F (ex (algebraMap K (RatFunc K) a))
        rw [ex.commutes, ← IsScalarTower.algebraMap_apply]
    have : Module.Finite (RatFunc K) F :=
      Module.Finite.of_equiv_equiv ex.symm.toRingEquiv (RingEquiv.refl F) hsq
    have : Algebra.IsSeparable (RatFunc K) F :=
      Algebra.IsSeparable.of_equiv_equiv ex.symm.toRingEquiv (RingEquiv.refl F) hsq

    let : HasCanonicalLocalResidueKStar K F :=
      ⟨fun v => Classical.choice ((AlgebraicCurve.hasCanonicalLocalResidueK K F).exists_data v)⟩
    set Rfam : ∀ v : Place K F, v.CanonicalLocalResidueDataK :=
      HasCanonicalLocalResidueKStar.dataKStar with hRfam
    have hsum := finsum_trace_res_eq_zero (K := K) (F := F) hω0 g⁻¹

    set T : Place K F → K := fun v => Algebra.trace K v.ResidueField
      ((Rfam v).res (g⁻¹ * v.differentialCoeff (h • D K F f))) with hT
    change ∑ᶠ v, T v = 0 at hsum
    have hT_out : ∀ v : Place K F, v ∉ Z → T v = 0 := by
      intro v hv
      have hord : v.ord g ≤ 0 := by
        by_contra hcon
        push Not at hcon
        exact hv ((hZ v).mpr hcon)
      have hmem : g⁻¹ * e v ∈ v.toValuationSubring :=
        mul_mem (v.mem_toValuationSubring_of_ord_nonneg_alt (inv_ne_zero hg0)
          (by rw [v.ord_inv]; omega)) (he v)
      show Algebra.trace K v.ResidueField
        ((Rfam v).res (g⁻¹ * v.differentialCoeff (h • D K F f))) = 0
      rw [hcoef v, (Rfam v).res_of_mem _ hmem, map_zero]
    have hT_in : ∀ v ∈ Z, T v = v.evalAt h := by
      intro v hv
      obtain ⟨hh, hm, hres⟩ := hloc v hv
      show Algebra.trace K v.ResidueField
        ((Rfam v).res (g⁻¹ * v.differentialCoeff (h • D K F f))) = v.evalAt h
      rw [hcoef v, (Rfam v).res_simplePole _ hm, hres, ← v.algebraMap_evalAt (hrat v) hh,
        Algebra.trace_algebraMap,
        show Module.finrank K v.ResidueField = 1 from IsCurveOver.deg_eq_one_of_isAlgClosed v,
        one_smul]
    have hsupp : Function.support T ⊆ ↑Z := by
      intro v hv
      by_contra hcon
      exact hv (hT_out v hcon)
    rw [finsum_eq_sum_of_support_subset _ hsupp] at hsum
    rw [← hsum]
    exact Finset.sum_congr rfl fun v hv => (hT_in v hv).symm

end SumFibreTraceProof

/-- The fibre sum of `evalAt` of a regular differential vanishes. -/
theorem sum_fibre_evalAt_eq_zero_of_smul_D_mem_regularDifferentials
    (K F : Type*) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    [IsCurveOver K F]
    (f h : F) (hω : h • KaehlerDifferential.D K F f ∈ regularDifferentials K F)
    (t : K)
    (hsimple : ∀ v : Place K F,
      0 < v.ord (f - algebraMap K F t) → v.ord (f - algebraMap K F t) = 1)
    (Z : Finset (Place K F)) (hZ : ∀ v : Place K F, v ∈ Z ↔ 0 < v.ord (f - algebraMap K F t)) :
    ∑ v ∈ Z, v.evalAt h = 0 :=
  SumFibreTraceProof.main hfg f h hω t hsimple Z hZ


/-! ## The ord–order dictionary and the fibre of a function -/

namespace FibreSumProof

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
    AlgebraicCurve.exists_ball_abelJacobiVec_sub_sub_mem_pathPeriodLattice F hfg hF bb hbb P₀ v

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


/-! ## The fibre sum is locally constant -/

end FibreSumProof

open FibreSumProof in
/-- **The Abel–Jacobi class of a fibre divisor is locally constant.**  For a function `f` and the
divisor `Z t` of its fibre over `t`, the Abel–Jacobi vector of `Z t` modulo the period lattice is
locally constant in `t`. -/
theorem eventually_abelJacobiDiv_fibre_sub_mem_pathPeriodLattice
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    {n : ℕ} (b : Fin n → ↥(regularDifferentials ℂ F)) (P₀ : Place ℂ F)
    (f : F) (Z : ℂ → Divisor ℂ F)
    (hZ : ∀ (t : ℂ) (v : Place ℂ F), Z t v = max (v.ord (f - algebraMap ℂ F t)) 0)
    (t₀ : ℂ) :
    ∀ᶠ t in 𝓝 t₀,
      abelJacobiDiv (fun i => (b i : Ω[F⁄ℂ])) P₀ (Z t) -
          abelJacobiDiv (fun i => (b i : Ω[F⁄ℂ])) P₀ (Z t₀) ∈
        pathPeriodLattice (fun i => (b i : Ω[F⁄ℂ])) := by
  classical
  set bb : Fin n → Ω[F⁄ℂ] := fun i => (b i : Ω[F⁄ℂ]) with hbbdef
  set Λ := pathPeriodLattice bb with hΛ

  by_cases hfc : ∃ a : ℂ, f = algebraMap ℂ F a
  · obtain ⟨a, rfl⟩ := hfc
    have hZ0 : ∀ t, Z t = 0 := fun t => by
      ext v
      rw [hZ t v, ← map_sub, Place.ord_algebraMap_base]
      simp
    exact Filter.Eventually.of_forall fun t => by simp [hZ0, Λ.zero_mem]
  push Not at hfc

  have hgen : ∀ v : Place ℂ F, v.DCoordGenerates := by
    obtain ⟨x, hx, hfd⟩ := hfg
    have hEff : Algebra.EssFiniteType ℂ F :=
      essFiniteType_of_transcendental_of_finiteDimensional hx hfd
    exact dCoordGenerates_of_isCurveOver
  have hF' : PrimitiveAlongProof.ChartCompatible F := hF
  have hN : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler (K := ℂ) (F := F)
  have hbb : ∀ i, bb i ∈ regularDifferentials ℂ F := fun i => (b i).2
  have hne : ∀ t : ℂ, f - algebraMap ℂ F t ≠ 0 := fun t h0 => hfc t (sub_eq_zero.1 h0)

  have hD : KaehlerDifferential.D ℂ F f ≠ 0 := D_ne_zero hF' hgen hfg P₀ hfc
  have hcoef : ∀ i, ∃ hi : F, hi • KaehlerDifferential.D ℂ F f = bb i := fun i =>
    (finrank_eq_one_iff_of_nonzero' _ hD).1 IsCurveOver.finrank_kaehler (bb i)
  choose h hh' using hcoef
  have hh : ∀ i, bb i = h i • KaehlerDifferential.D ℂ F f := fun i => (hh' i).symm
  have hhreg : ∀ i, h i • KaehlerDifferential.D ℂ F f ∈ regularDifferentials ℂ F := fun i => by
    rw [← hh i]; exact hbb i

  set Z₀ : Finset (Place ℂ F) := (Z t₀).support with hZ₀def
  have hsupp : ∀ (t : ℂ) (w : Place ℂ F),
      w ∈ (Z t).support ↔ 0 < w.ord (f - algebraMap ℂ F t) := by
    intro t w
    rw [Finsupp.mem_support_iff, hZ t w]
    omega
  have hZ₀ : ∀ v, v ∈ Z₀ ↔ 0 < v.ord (f - algebraMap ℂ F t₀) := hsupp t₀
  obtain ⟨O, hO, hOdisj⟩ := (Z₀ : Set (Place ℂ F)).toFinite.t2_separation

  have hloc : ∀ v : Place ℂ F, ∃ ρ : ℝ, ∃ Φ : Fin n → ℂ → ℂ, 0 < ρ ∧ (v ∈ Z₀ →
      Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ρ ⊆ (extChartAt 𝓘(ℂ, ℂ) v).target ∧
      (∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) ρ,
        (extChartAt 𝓘(ℂ, ℂ) v).symm z ∈ O v ∧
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
          ∀ i, v.readDifferential (bb i) z =
            v.chartRead (h i) z * deriv (v.chartRead f) z)) := by
    intro v
    by_cases hv : v ∈ Z₀
    · obtain ⟨ρ, Φ, hρ, hrest⟩ := local_data hF' hfg bb hbb P₀ h hh hfc t₀ v ((hZ₀ v).1 hv)
        (O v) (hO v).2 (hO v).1
      exact ⟨ρ, Φ, hρ, fun _ => hrest⟩
    · exact ⟨1, fun _ _ => 0, one_pos, fun h' => absurd h' hv⟩
  choose ρ Φ hρ hLD using hloc
  have htar : ∀ v ∈ Z₀, Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v) ⊆
      (extChartAt 𝓘(ℂ, ℂ) v).target := fun v hv => (hLD v hv).1
  have hOf : ∀ v ∈ Z₀, ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v),
      (extChartAt 𝓘(ℂ, ℂ) v).symm z ∈ O v ∧
        f ∈ ((extChartAt 𝓘(ℂ, ℂ) v).symm z).toValuationSubring := fun v hv => (hLD v hv).2.1
  have hΦd : ∀ v ∈ Z₀, ∀ i, ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v),
      HasDerivAt (Φ v i) (v.readDifferential (bb i) z) z := fun v hv => (hLD v hv).2.2.1
  have hAJloc : ∀ v ∈ Z₀, ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v),
      abelJacobiVec bb P₀ ((extChartAt 𝓘(ℂ, ℂ) v).symm z) - abelJacobiVec bb P₀ v -
        (fun i => Φ v i z - Φ v i (extChartAt 𝓘(ℂ, ℂ) v v)) ∈ pathPeriodLattice bb :=
    fun v hv => (hLD v hv).2.2.2.1
  have hRan : ∀ v ∈ Z₀, ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v),
      AnalyticAt ℂ (v.chartRead f) z := fun v hv => (hLD v hv).2.2.2.2.1
  have hRc : ∀ v ∈ Z₀, v.chartRead f (extChartAt 𝓘(ℂ, ℂ) v v) = t₀ :=
    fun v hv => (hLD v hv).2.2.2.2.2.1
  have hpunct : ∀ v ∈ Z₀, ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v),
      z ≠ extChartAt 𝓘(ℂ, ℂ) v v →
        v.chartRead f z ≠ t₀ ∧ deriv (v.chartRead f) z ≠ 0 ∧
          ∀ i, v.readDifferential (bb i) z = v.chartRead (h i) z * deriv (v.chartRead f) z :=
    fun v hv => (hLD v hv).2.2.2.2.2.2

  have hΦan : ∀ v ∈ Z₀, ∀ i, ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v),
      AnalyticAt ℂ (Φ v i) z := by
    intro v hv i z hz
    have hd : DifferentiableOn ℂ (Φ v i) (Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v)) :=
      fun y hy => (hΦd v hv i y hy).differentiableAt.differentiableWithinAt
    exact hd.analyticAt (Metric.isOpen_ball.mem_nhds hz)
  have hΨan : ∀ v ∈ Z₀, ∀ i, ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v),
      AnalyticAt ℂ (v.readDifferential (bb i)) z := by
    intro v hv i z hz
    have h1 : AnalyticAt ℂ (deriv (Φ v i)) z := (hΦan v hv i z hz).deriv
    refine h1.congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
    exact (hΦd v hv i y hy).deriv

  set r : Place ℂ F → ℝ := fun v => ρ v / 2 with hrdef
  have hr : ∀ v, 0 < r v := fun v => by simp only [hrdef]; linarith [hρ v]
  have hrρ : ∀ v, r v < ρ v := fun v => by simp only [hrdef]; linarith [hρ v]
  have hcb : ∀ v, Metric.closedBall (extChartAt 𝓘(ℂ, ℂ) v v) (r v) ⊆
      Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v) := fun v =>
    Metric.closedBall_subset_ball (hrρ v)
  have hbb' : ∀ v, Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (r v) ⊆
      Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v) := fun v =>
    Metric.ball_subset_ball (hrρ v).le
  have hsph : ∀ v, Metric.sphere (extChartAt 𝓘(ℂ, ℂ) v v) (r v) ⊆
      Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (ρ v) := fun v =>
    Metric.sphere_subset_closedBall.trans (hcb v)
  have hsph_ne : ∀ v, ∀ z ∈ Metric.sphere (extChartAt 𝓘(ℂ, ℂ) v v) (r v),
      z ≠ extChartAt 𝓘(ℂ, ℂ) v v := fun v z hz => Metric.ne_of_mem_sphere hz (hr v).ne'
  set Dv : Place ℂ F → Set (Place ℂ F) := fun v =>
    (extChartAt 𝓘(ℂ, ℂ) v).source ∩
      extChartAt 𝓘(ℂ, ℂ) v ⁻¹' Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (r v) with hDvdef
  have hDo : ∀ v ∈ Z₀, IsOpen (Dv v) := fun v _ =>
    isOpen_extChartAt_preimage' (I := 𝓘(ℂ, ℂ)) v Metric.isOpen_ball
  have hDv : ∀ v ∈ Z₀, v ∈ Dv v := fun v _ =>
    ⟨mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) v, Metric.mem_ball_self (hr v)⟩
  obtain ⟨ε₁, hε₁, hzeros⟩ := exists_eps_zeros_subset hF' t₀ (hne t₀) Z₀ hZ₀ Dv hDo hDv
  have hcirc : ∀ᶠ t in 𝓝 t₀, ∀ v ∈ Z₀, ∀ z ∈ Metric.sphere (extChartAt 𝓘(ℂ, ℂ) v v) (r v),
      v.chartRead f z ≠ t := by
    refine (Filter.eventually_all_finset Z₀).2 fun v hv => ?_
    refine eventually_forall_sphere_ne (fun z hz => (hRan v hv z (hsph v hz)).continuousAt
      |>.continuousWithinAt) fun z hz => (hpunct v hv z (hsph v hz) (hsph_ne v z hz)).1
  obtain ⟨ε, hε, hεball⟩ :=
    Metric.mem_nhds_iff.1 (Filter.inter_mem (Metric.ball_mem_nhds t₀ hε₁) hcirc)
  have hε₁' : ∀ t ∈ Metric.ball t₀ ε, dist t t₀ < ε₁ := fun t ht => Metric.mem_ball.1 (hεball ht).1
  have hcirc' : ∀ t ∈ Metric.ball t₀ ε, ∀ v ∈ Z₀,
      ∀ z ∈ Metric.sphere (extChartAt 𝓘(ℂ, ℂ) v v) (r v), v.chartRead f z ≠ t :=
    fun t ht => (hεball ht).2

  have hH1 : ∀ (v : Place ℂ F) (t : ℂ), ∃ Zf : Finset ℂ, v ∈ Z₀ → t ∈ Metric.ball t₀ ε →
      (∀ a, a ∈ Zf ↔ a ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (r v) ∧ v.chartRead f a = t) ∧
      (∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
          (fun _ => (1 : ℂ)) z * deriv (v.chartRead f) z / (v.chartRead f z - t)) =
        2 * Real.pi * Complex.I *
          ∑ a ∈ Zf, (analyticOrderNatAt (fun z => v.chartRead f z - t) a : ℂ) * 1 ∧
      ∀ i, (∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
          Φ v i z * deriv (v.chartRead f) z / (v.chartRead f z - t)) =
        2 * Real.pi * Complex.I *
          ∑ a ∈ Zf, (analyticOrderNatAt (fun z => v.chartRead f z - t) a : ℂ) * Φ v i a := by
    intro v t
    by_cases hv : v ∈ Z₀
    · by_cases ht : t ∈ Metric.ball t₀ ε
      · have hRcl : ∀ z ∈ Metric.closedBall (extChartAt 𝓘(ℂ, ℂ) v v) (r v),
            AnalyticAt ℂ (v.chartRead f) z := fun z hz => hRan v hv z (hcb v hz)
        obtain ⟨Zf, hZf, hint⟩ :=
          Complex.circleIntegral_mul_deriv_div_sub_eq_sum_analyticOrderNatAt (G := fun _ => (1 : ℂ))
            (hr v) hRcl (fun z _ => analyticAt_const) (hcirc' t ht v hv)
        refine ⟨Zf, fun _ _ => ⟨hZf, hint, fun i => ?_⟩⟩
        obtain ⟨Zf', hZf', hint'⟩ :=
          Complex.circleIntegral_mul_deriv_div_sub_eq_sum_analyticOrderNatAt (G := Φ v i)
            (hr v) hRcl (fun z hz => hΦan v hv i z (hcb v hz)) (hcirc' t ht v hv)
        have hZZ : Zf' = Zf := Finset.ext fun a => (hZf' a).trans (hZf a).symm
        rw [hint', hZZ]
      · exact ⟨∅, fun _ h' => absurd h' ht⟩
    · exact ⟨∅, fun h' => absurd h' hv⟩
  choose Zf hZfP using hH1
  have hZf : ∀ v ∈ Z₀, ∀ t ∈ Metric.ball t₀ ε, ∀ a,
      a ∈ Zf v t ↔ a ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (r v) ∧ v.chartRead f a = t :=
    fun v hv t ht => (hZfP v t hv ht).1
  have hI0 : ∀ v ∈ Z₀, ∀ t ∈ Metric.ball t₀ ε,
      (∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
          (fun _ => (1 : ℂ)) z * deriv (v.chartRead f) z / (v.chartRead f z - t)) =
        2 * Real.pi * Complex.I *
          ∑ a ∈ Zf v t, (analyticOrderNatAt (fun z => v.chartRead f z - t) a : ℂ) * 1 :=
    fun v hv t ht => (hZfP v t hv ht).2.1
  have hIΦ : ∀ v ∈ Z₀, ∀ t ∈ Metric.ball t₀ ε, ∀ i,
      (∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
          Φ v i z * deriv (v.chartRead f) z / (v.chartRead f z - t)) =
        2 * Real.pi * Complex.I *
          ∑ a ∈ Zf v t, (analyticOrderNatAt (fun z => v.chartRead f z - t) a : ℂ) * Φ v i a :=
    fun v hv t ht => (hZfP v t hv ht).2.2

  set A : Place ℂ F → (Fin n → ℂ) := fun v => abelJacobiVec bb P₀ v with hAdef
  set Φc : Place ℂ F → (Fin n → ℂ) := fun v i => Φ v i (extChartAt 𝓘(ℂ, ℂ) v v) with hΦcdef
  set m : Place ℂ F → ℂ → ℂ → ℕ := fun v t a =>
    analyticOrderNatAt (fun z => v.chartRead f z - t) a with hmdef
  set sy : Place ℂ F → ℂ → Place ℂ F := fun v a => (extChartAt 𝓘(ℂ, ℂ) v).symm a with hsydef

  have hfibA : ∀ t ∈ Metric.ball t₀ ε, ∀ w : Place ℂ F, 0 < w.ord (f - algebraMap ℂ F t) →
      ∃ v ∈ Z₀, w ∈ (extChartAt 𝓘(ℂ, ℂ) v).source ∧
        extChartAt 𝓘(ℂ, ℂ) v w ∈ Zf v t ∧
        (w.ord (f - algebraMap ℂ F t) : ℤ) = m v t (extChartAt 𝓘(ℂ, ℂ) v w) := by
    intro t ht w hw
    obtain ⟨v, hv, hwD⟩ := hzeros t (hε₁' t ht) w hw
    obtain ⟨hwsrc, hwball⟩ := hwD
    have hwball' : extChartAt 𝓘(ℂ, ℂ) v w ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (r v) := hwball
    have hfw : f ∈ w.toValuationSubring := by
      have := (hOf v hv _ (hbb' v hwball')).2
      rwa [(extChartAt 𝓘(ℂ, ℂ) v).left_inv hwsrc] at this
    obtain ⟨-, hord⟩ := ord_eq_analyticOrderNatAt hF' v w hwsrc hfw t (hne t)
    have hmpos : 0 < m v t (extChartAt 𝓘(ℂ, ℂ) v w) := by
      have := hw
      rw [hord] at this
      exact_mod_cast this
    have hRa : v.chartRead f (extChartAt 𝓘(ℂ, ℂ) v w) = t := by
      have := apply_eq_zero_of_analyticOrderNatAt_ne_zero hmpos.ne'
      exact sub_eq_zero.1 this
    exact ⟨v, hv, hwsrc, (hZf v hv t ht _).2 ⟨hwball', hRa⟩, hord⟩
  have hfibB : ∀ t ∈ Metric.ball t₀ ε, ∀ v ∈ Z₀, ∀ a ∈ Zf v t,
      sy v a ∈ (extChartAt 𝓘(ℂ, ℂ) v).source ∧ extChartAt 𝓘(ℂ, ℂ) v (sy v a) = a ∧
      a ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) (r v) ∧ v.chartRead f a = t ∧
      0 < (sy v a).ord (f - algebraMap ℂ F t) ∧
      ((sy v a).ord (f - algebraMap ℂ F t) : ℤ) = m v t a := by
    intro t ht v hv a ha
    obtain ⟨haball, hRa⟩ := (hZf v hv t ht a).1 ha
    have hatar : a ∈ (extChartAt 𝓘(ℂ, ℂ) v).target := htar v hv (hbb' v haball)
    have hsrc : sy v a ∈ (extChartAt 𝓘(ℂ, ℂ) v).source := (extChartAt 𝓘(ℂ, ℂ) v).map_target hatar
    have hφa : extChartAt 𝓘(ℂ, ℂ) v (sy v a) = a := (extChartAt 𝓘(ℂ, ℂ) v).right_inv hatar
    have hfw : f ∈ (sy v a).toValuationSubring := (hOf v hv a (hbb' v haball)).2
    obtain ⟨htop, hord⟩ := ord_eq_analyticOrderNatAt hF' v (sy v a) hsrc hfw t (hne t)
    rw [hφa] at htop hord
    have hmne : m v t a ≠ 0 := by
      have han : AnalyticAt ℂ (fun z => v.chartRead f z - t) a :=
        (hRan v hv a (hbb' v haball)).sub analyticAt_const
      have hne0 : analyticOrderAt (fun z => v.chartRead f z - t) a ≠ 0 := by
        rw [ne_eq, han.analyticOrderAt_eq_zero]
        simp [hRa]
      simp only [hmdef, analyticOrderNatAt, ne_eq, ENat.toNat_eq_zero, not_or]
      exact ⟨hne0, htop⟩
    refine ⟨hsrc, hφa, haball, hRa, ?_, hord⟩
    rw [hord]
    exact_mod_cast Nat.pos_of_ne_zero hmne

  have hsurj : ∀ t ∈ Metric.ball t₀ ε, ∀ w ∈ (Z t).support,
      ∃ v ∈ Z₀, ∃ a ∈ Zf v t, sy v a = w := by
    intro t ht w hw
    obtain ⟨v, hv, hwsrc, ha, -⟩ := hfibA t ht w ((hsupp t w).1 hw)
    exact ⟨v, hv, _, ha, (extChartAt 𝓘(ℂ, ℂ) v).left_inv hwsrc⟩
  have hmem : ∀ t ∈ Metric.ball t₀ ε, ∀ v ∈ Z₀, ∀ a ∈ Zf v t, sy v a ∈ (Z t).support := by
    intro t ht v hv a ha
    exact (hsupp t _).2 (hfibB t ht v hv a ha).2.2.2.2.1
  have hinj : ∀ t ∈ Metric.ball t₀ ε, ∀ v ∈ Z₀, ∀ v' ∈ Z₀, ∀ a ∈ Zf v t, ∀ a' ∈ Zf v' t,
      sy v a = sy v' a' → v = v' ∧ a = a' := by
    intro t ht v hv v' hv' a ha a' ha' heq
    obtain ⟨-, hφa, haball, -⟩ := hfibB t ht v hv a ha
    obtain ⟨-, hφa', haball', -⟩ := hfibB t ht v' hv' a' ha'
    have hO1 : sy v a ∈ O v := (hOf v hv a (hbb' v haball)).1
    have hO2 : sy v' a' ∈ O v' := (hOf v' hv' a' (hbb' v' haball')).1
    have hvv : v = v' := by
      by_contra hne'
      have hdisj := hOdisj (Finset.mem_coe.2 hv) (Finset.mem_coe.2 hv') hne'
      rw [← heq] at hO2
      exact Set.disjoint_left.1 hdisj hO1 hO2
    subst hvv
    exact ⟨rfl, by rw [← hφa, ← hφa', heq]⟩
  have hmult : ∀ t ∈ Metric.ball t₀ ε, ∀ v ∈ Z₀, ∀ a ∈ Zf v t,
      (Z t) (sy v a) = (m v t a : ℤ) := by
    intro t ht v hv a ha
    obtain ⟨-, -, -, -, hpos, hord⟩ := hfibB t ht v hv a ha
    rw [hZ, hord, max_eq_left]
    exact_mod_cast Nat.zero_le _

  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  set k : ℂ := (2 * Real.pi * Complex.I : ℂ)⁻¹ with hkdef
  set L : ℂ → (Fin n → ℂ) := fun t => ∑ v ∈ Z₀,
      ((k * ∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
          (fun _ => (1 : ℂ)) z * deriv (v.chartRead f) z / (v.chartRead f z - t)) • (A v - Φc v) +
        k • fun i => ∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
          Φ v i z * deriv (v.chartRead f) z / (v.chartRead f z - t)) with hLdef
  set L' : ℂ → (Fin n → ℂ) := fun t => ∑ v ∈ Z₀,
      ((k * ∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
          deriv (fun _ => (1 : ℂ)) z / (v.chartRead f z - t)) • (A v - Φc v) +
        k • fun i => ∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
          deriv (Φ v i) z / (v.chartRead f z - t)) with hL'def

  have hAJL : ∀ t ∈ Metric.ball t₀ ε, abelJacobiDiv bb P₀ (Z t) - L t ∈ Λ := by
    intro t ht
    have hAJ : abelJacobiDiv bb P₀ (Z t) =
        ∑ v ∈ Z₀, ∑ a ∈ Zf v t, (m v t a : ℂ) • A (sy v a) := by
      rw [abelJacobiDiv_apply, Finsupp.sum,
        sum_eq_sum_sum (Z t).support Z₀ (fun v => Zf v t) sy (hsurj t ht) (hmem t ht) (hinj t ht)]
      refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun a ha => ?_
      rw [hmult t ht v hv a ha, natCast_zsmul, Nat.cast_smul_eq_nsmul]
    have hL : L t = ∑ v ∈ Z₀, ((∑ a ∈ Zf v t, (m v t a : ℂ)) • (A v - Φc v) +
        fun i => ∑ a ∈ Zf v t, (m v t a : ℂ) * Φ v i a) := by
      simp only [hLdef]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hI0 v hv t ht]
      congr 1
      · congr 1
        rw [← mul_assoc, hkdef, inv_mul_cancel₀ h2pi, one_mul]
        simp only [mul_one]
        rfl
      · funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hIΦ v hv t ht i, ← mul_assoc, hkdef, inv_mul_cancel₀ h2pi, one_mul]
    rw [hAJ, hL, ← Finset.sum_sub_distrib]
    refine Λ.sum_mem fun v hv => ?_
    have hterm : ∑ a ∈ Zf v t, (m v t a : ℂ) • A (sy v a) -
        ((∑ a ∈ Zf v t, (m v t a : ℂ)) • (A v - Φc v) +
          fun i => ∑ a ∈ Zf v t, (m v t a : ℂ) * Φ v i a) =
        ∑ a ∈ Zf v t, (m v t a : ℂ) • (A (sy v a) - A v - ((fun i => Φ v i a) - Φc v)) := by
      have hfun : (fun i => ∑ a ∈ Zf v t, (m v t a : ℂ) * Φ v i a) =
          ∑ a ∈ Zf v t, (m v t a : ℂ) • (fun i => Φ v i a) := by
        funext i
        simp [Finset.sum_apply, smul_eq_mul]
      rw [hfun, Finset.sum_smul]
      simp only [smul_sub, Finset.sum_sub_distrib]
      abel
    rw [hterm]
    refine Λ.sum_mem fun a ha => ?_
    obtain ⟨-, -, haball, -⟩ := hfibB t ht v hv a ha
    rw [Nat.cast_smul_eq_nsmul ℂ, ← natCast_zsmul]
    exact Λ.smul_mem _ (hAJloc v hv a (hbb' v haball))

  have hLder : ∀ t ∈ Metric.ball t₀ ε, HasDerivAt L (L' t) t := by
    intro t ht
    simp only [hLdef, hL'def]
    refine HasDerivAt.fun_sum fun v hv => ?_
    have hsphR : ∀ z ∈ Metric.sphere (extChartAt 𝓘(ℂ, ℂ) v v) (r v),
        AnalyticAt ℂ (v.chartRead f) z := fun z hz => hRan v hv z (hsph v hz)
    have hB0 := Complex.hasDerivAt_circleIntegral_mul_deriv_div_sub (G := fun _ => (1 : ℂ))
      (hr v) hsphR (fun z _ => analyticAt_const) (hcirc' t ht v hv)
    have hBi : ∀ i, HasDerivAt (fun s => ∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
          Φ v i z * deriv (v.chartRead f) z / (v.chartRead f z - s))
        (∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v), deriv (Φ v i) z / (v.chartRead f z - t)) t :=
      fun i => Complex.hasDerivAt_circleIntegral_mul_deriv_div_sub (hr v) hsphR
        (fun z hz => hΦan v hv i z (hsph v hz)) (hcirc' t ht v hv)
    exact ((hB0.const_mul k).smul_const _).add
      (HasDerivAt.const_smul k (hasDerivAt_pi.2 fun i => hBi i))

  have hLder0 : ∀ t ∈ Metric.ball t₀ ε, t ≠ t₀ → L' t = 0 := by
    intro t ht htne
    have hJ0 : ∀ v : Place ℂ F, (∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
        deriv (fun _ : ℂ => (1 : ℂ)) z / (v.chartRead f z - t)) = 0 := fun v => by
      simp [circleIntegral]

    have hsimpleZ : ∀ v ∈ Z₀, ∀ a ∈ Zf v t, a ≠ extChartAt 𝓘(ℂ, ℂ) v v ∧
        deriv (v.chartRead f) a ≠ 0 ∧
        ∀ i, v.readDifferential (bb i) a = v.chartRead (h i) a * deriv (v.chartRead f) a := by
      intro v hv a ha
      obtain ⟨-, -, haball, hRa, -⟩ := hfibB t ht v hv a ha
      have hac : a ≠ extChartAt 𝓘(ℂ, ℂ) v v := fun h0 => htne (by rw [← hRa, h0, hRc v hv])
      exact ⟨hac, (hpunct v hv a (hbb' v haball) hac).2⟩
    have hJ : ∀ v ∈ Z₀, ∀ i, (∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
        deriv (Φ v i) z / (v.chartRead f z - t)) =
        2 * Real.pi * Complex.I * ∑ a ∈ Zf v t, (sy v a).evalAt (h i) := by
      intro v hv i
      have h1 : (∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
          deriv (Φ v i) z / (v.chartRead f z - t)) =
          ∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
            v.readDifferential (bb i) z / (v.chartRead f z - t) := by
        refine circleIntegral.integral_congr (hr v).le fun z hz => ?_
        simp only [(hΦd v hv i z (hsph v hz)).deriv]
      rw [h1, circleIntegral_div_sub_eq_sum (hr v) (fun z hz => hRan v hv z (hcb v hz))
        (fun z hz => hΨan v hv i z (hcb v hz)) (hcirc' t ht v hv) (Zf v t) (hZf v hv t ht)
        (fun a ha => (hsimpleZ v hv a ha).2.1)]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      obtain ⟨-, hda, hread⟩ := hsimpleZ v hv a ha
      rw [hread i, mul_div_cancel_right₀ _ hda, Place.chartRead_apply]

    have hsimple : ∀ w : Place ℂ F, 0 < w.ord (f - algebraMap ℂ F t) →
        w.ord (f - algebraMap ℂ F t) = 1 := by
      intro w hw
      obtain ⟨v, hv, hwsrc, ha, hord⟩ := hfibA t ht w hw
      obtain ⟨-, hda, -⟩ := hsimpleZ v hv _ ha
      obtain ⟨-, -, haball, hRa, -⟩ := hfibB t ht v hv _ ha
      have h1 : analyticOrderAt (fun z => v.chartRead f z - t) (extChartAt 𝓘(ℂ, ℂ) v w) = 1 := by
        have := (hRan v hv _ (hbb' v haball)).analyticOrderAt_sub_eq_one_of_deriv_ne_zero hda
        rwa [hRa] at this
      have hm1 : m v t (extChartAt 𝓘(ℂ, ℂ) v w) = 1 := by
        simp only [hmdef, analyticOrderNatAt, h1, ENat.toNat_one]
      rw [hord, hm1, Nat.cast_one]
    have htrace : ∀ i, ∑ w ∈ (Z t).support, w.evalAt (h i) = 0 := fun i =>
      AlgebraicCurve.sum_fibre_evalAt_eq_zero_of_smul_D_mem_regularDifferentials ℂ F hfg f (h i)
        (hhreg i) t hsimple (Z t).support (hsupp t)

    have hv_eq : ∀ v ∈ Z₀,
        ((k * ∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
            deriv (fun _ => (1 : ℂ)) z / (v.chartRead f z - t)) • (A v - Φc v) +
          k • fun i => ∮ z in C(extChartAt 𝓘(ℂ, ℂ) v v, r v),
            deriv (Φ v i) z / (v.chartRead f z - t)) =
        fun i => ∑ a ∈ Zf v t, (sy v a).evalAt (h i) := by
      intro v hv
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hJ0 v, hJ v hv i, mul_zero, zero_mul,
        zero_add]
      rw [← mul_assoc, hkdef, inv_mul_cancel₀ h2pi, one_mul]
    simp only [hL'def]
    rw [Finset.sum_congr rfl hv_eq]
    funext i
    rw [Finset.sum_apply, Pi.zero_apply,
      ← sum_eq_sum_sum (Z t).support Z₀ (fun v => Zf v t) sy (hsurj t ht) (hmem t ht) (hinj t ht)
        (fun w => w.evalAt (h i))]
    exact htrace i

  have hLconst : ∀ t ∈ Metric.ball t₀ ε, L t = L t₀ :=
    eq_of_hasDerivAt_zero_off_center hLder hLder0
  filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
  have h1 := hAJL t ht
  have h0 := hAJL t₀ (Metric.mem_ball_self hε)
  have hEq : abelJacobiDiv bb P₀ (Z t) - abelJacobiDiv bb P₀ (Z t₀) =
      (abelJacobiDiv bb P₀ (Z t) - L t) - (abelJacobiDiv bb P₀ (Z t₀) - L t₀) := by
    rw [hLconst t ht]; abel
  rw [hEq]
  exact Λ.sub_mem h1 h0

end AlgebraicCurve

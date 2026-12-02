/-
The path integral is additive and homogeneous over a finite sum of forms.

The statements are transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof bodies are
the port's. Pin source for each headline is wired below.

The route is the pin's. The chart reading of a differential is additive and homogeneous
on forms of nonnegative order (`readDifferential_add_eventually`, `…_smul_eventually`),
so primitives along a path combine (`IsPrimitiveAlong.add'`, `…_smul'`); the integral of a
combined primitive is the combination of the integrals, because `pathIntegral` is defined
as the endpoint difference of a primitive and any two primitives along one path differ by
a constant. The two chart-reading lemmas are `private` here: the public statements of the
same subject are `Place/ReadDifferential.lean`'s, and the pin's own `CellPeriods.Prim`
endpoint law is `private` too since `AbelJacobi/Periods.lean` already carries the pin's two
copies of it. The combination and integral laws are public — they are the calculus the later
Abel–Jacobi layers consume.

Reused, not re-proved: `pathIntegral`, `IsPrimitiveAlong` and the chart reading
(`Defs/ComplexLineIntegral.lean`); `Place.evalAt_add`, `Place.evalAt_zero`
(`Defs/PlaceCalculus.lean`); `Place.evalAt_mul_of_mem`, `Place.evalAt_algebraMap_eq`
(`Defs/PlaceEvaluationAlgebra.lean`); `Place.mem_toValuationSubring_of_ord_nonneg_alt`,
`Place.isRational_of_isCurveOver`, `Place.ord_nonneg_of_mem`;
`Place.isOpen_setOf_mem_toValuationSubring` (set W1, `Place/ChartAnalytic.lean`);
`dCoordGenerates_of_isCurveOver` (`Canonical/DCoordGenerates.lean`).

spec-pin: Theorems/Thm_AlgebraicCurve_pathIntegral_finset_sum_smul.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_pathIntegral_finset_sum_smul.lean
-/

import FLTForHuman.AlgebraicCurve.AbelJacobi.PrimitiveAlong
import FLTForHuman.AlgebraicCurve.Canonical.DCoordGenerates
import FLTForHuman.AlgebraicCurve.Defs.ComplexLineIntegral
import FLTForHuman.AlgebraicCurve.Defs.IsCurveOver
import FLTForHuman.AlgebraicCurve.Defs.PlaceCalculus
import FLTForHuman.AlgebraicCurve.Defs.PlaceEvaluationAlgebra
import FLTForHuman.AlgebraicCurve.Place.ChartAnalytic
import FLTForHuman.AlgebraicCurve.Place.OrdCalculus
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.LocallyConstant.Basic

set_option autoImplicit false

-- The pin's section carries the curve's instances (`Algebra.EssFiniteType`,
-- `IsManifold`) for the headline's statement; the private chart-reading lemmas do not
-- consume them, and the pin's `haveI` instance bricks trip `linter.style.haveILetI`.
-- Both are the work order's documented exceptions.
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

universe u

open AlgebraicCurve Complex Set
open scoped Manifold ContDiff Topology Real

namespace AlgebraicCurve

namespace CellPeriods

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

-- The chart compatibility hypothesis of the pin: the chart reading of a function is
-- meromorphic at the image of a place, with meromorphic order the place's `ord`.
variable (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
  MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
      (extChartAt 𝓘(ℂ, ℂ) v v) ∧
  meromorphicOrderAt
      (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
      (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))

/-- The coefficient of a form of nonnegative order is integral at the place: the order of
the form *is* the order of its coefficient (`Place.ordDifferential`), read on the
`DCoordGenerates` coordinate. -/
private theorem differentialCoeff_mem {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) [v.DCoordGenerates] {θ : Ω[F⁄K]}
    (hθ : 0 ≤ v.ordDifferential θ) : v.differentialCoeff θ ∈ v.toValuationSubring := by
  by_cases h0 : v.differentialCoeff θ = 0
  · rw [h0]; exact zero_mem _
  · exact v.mem_toValuationSubring_of_ord_nonneg_alt h0 hθ

/-- An element integral at a place is integral at the places near it: the places where an
element is not integral form a finite set, hence a closed one. -/
private theorem eventually_mem_toValuationSubring (Q : Place ℂ F) {u : F}
    (hu : u ∈ Q.toValuationSubring) :
    ∀ᶠ y in 𝓝 (extChartAt 𝓘(ℂ, ℂ) Q Q),
      u ∈ ((extChartAt 𝓘(ℂ, ℂ) Q).symm y).toValuationSubring := by
  by_cases hu0 : u = 0
  · exact Filter.Eventually.of_forall fun y => by rw [hu0]; exact zero_mem _
  have hopen := Place.isOpen_setOf_mem_toValuationSubring (F := F) (f := u) hu0
  have hmem : (extChartAt 𝓘(ℂ, ℂ) Q).symm (extChartAt 𝓘(ℂ, ℂ) Q Q) ∈
      {w : Place ℂ F | u ∈ w.toValuationSubring} := by
    rw [extChartAt_to_inv]
    exact hu
  exact (continuousAt_extChartAt_symm Q).preimage_mem_nhds (hopen.mem_nhds hmem)

/-- **The chart reading is additive** on forms of nonnegative order: near the image of the
place both coefficients are integral, and evaluation at a place is additive on integral
elements. -/
private theorem readDifferential_add_eventually
    (_hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (Q : Place ℂ F) {θ₁ θ₂ : Ω[F⁄ℂ]}
    (h₁ : 0 ≤ Q.ordDifferential θ₁) (h₂ : 0 ≤ Q.ordDifferential θ₂) :
    ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) Q Q),
      Q.readDifferential (θ₁ + θ₂) z = Q.readDifferential θ₁ z + Q.readDifferential θ₂ z := by
  haveI : Q.DCoordGenerates := dCoordGenerates_of_isCurveOver (K := ℂ) (F := F) Q
  haveI : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler
  have hm₁ := differentialCoeff_mem Q h₁
  have hm₂ := differentialCoeff_mem Q h₂
  filter_upwards [eventually_mem_toValuationSubring Q hm₁,
    eventually_mem_toValuationSubring Q hm₂] with z hz₁ hz₂
  have hrat := Place.isRational_of_isCurveOver ((extChartAt 𝓘(ℂ, ℂ) Q).symm z)
  have hcoeff : Q.differentialCoeff (θ₁ + θ₂) =
      Q.differentialCoeff θ₁ + Q.differentialCoeff θ₂ :=
    Q.differentialCoeff_unique (by
      rw [add_smul, Q.differentialCoeff_smul_dCoord, Q.differentialCoeff_smul_dCoord])
  simp only [Place.readDifferential_apply, Place.chartRead_apply, hcoeff,
    Place.evalAt_add _ hrat hz₁ hz₂, add_mul]

/-- **The chart reading is homogeneous** on forms of nonnegative order. -/
private theorem readDifferential_smul_eventually
    (_hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (Q : Place ℂ F) (c : ℂ) {θ : Ω[F⁄ℂ]} (h : 0 ≤ Q.ordDifferential θ) :
    ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) Q Q),
      Q.readDifferential (c • θ) z = c * Q.readDifferential θ z := by
  haveI : Q.DCoordGenerates := dCoordGenerates_of_isCurveOver (K := ℂ) (F := F) Q
  haveI : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler
  have hm := differentialCoeff_mem Q h
  filter_upwards [eventually_mem_toValuationSubring Q hm] with z hz
  have hrat := Place.isRational_of_isCurveOver ((extChartAt 𝓘(ℂ, ℂ) Q).symm z)
  have hcoeff : Q.differentialCoeff (c • θ) = algebraMap ℂ F c * Q.differentialCoeff θ := by
    rw [← Q.differentialCoeff_smul, algebraMap_smul]
  have hmul : ((extChartAt 𝓘(ℂ, ℂ) Q).symm z).evalAt
      (algebraMap ℂ F c * Q.differentialCoeff θ) =
        c * ((extChartAt 𝓘(ℂ, ℂ) Q).symm z).evalAt (Q.differentialCoeff θ) := by
    rw [Place.evalAt_mul_of_mem _ hrat (((extChartAt 𝓘(ℂ, ℂ) Q).symm z).algebraMap_mem' c) hz,
      Place.evalAt_algebraMap_eq]
  simp only [Place.readDifferential_apply, Place.chartRead_apply, hcoeff, hmul]
  ring

/-- **The endpoint-difference law.**  The path integral of a form along a path is the
endpoint difference of *any* primitive along that path.  Two primitives along one path
differ by a constant: their difference has zero derivative in every chart along the path,
and the parameter interval is connected. -/
private theorem pathIntegral_eq_endpoint_of_isPrimitiveAlong {θ : Ω[F⁄ℂ]} {P Q : Place ℂ F}
    {γ : Path P Q} (hex : ∃ g, IsPrimitiveAlong θ γ g) {g : unitInterval → ℂ}
    (hg : IsPrimitiveAlong θ γ g) : pathIntegral θ γ = g 1 - g 0 := by
  classical
  have hconst : ∀ t : unitInterval, g t - hex.choose t = g 0 - hex.choose 0 := by
    have hloc : IsLocallyConstant (fun s : unitInterval => g s - hex.choose s) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
      obtain ⟨Φ, hΦ, hgΦ⟩ := hg t₀
      obtain ⟨Φ', hΦ', hgΦ'⟩ := hex.choose_spec t₀
      set z₀ : ℂ := extChartAt 𝓘(ℂ, ℂ) (γ t₀) (γ t₀) with hz₀
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΦ.and hΦ')
      have hc : ∀ z ∈ Metric.ball z₀ r, Φ z - Φ' z = Φ z₀ - Φ' z₀ := by
        intro z hz
        have hd : ∀ w ∈ Metric.ball z₀ r, HasDerivAt (fun u => Φ u - Φ' u) 0 w := by
          intro w hw
          have h := (hball w hw).1.sub (hball w hw).2
          rw [sub_self] at h
          exact h
        exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected
          (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
          (fun w hw => (hd w hw).deriv) hz (Metric.mem_ball_self hr)
      have hcont : ContinuousAt (fun s : unitInterval => extChartAt 𝓘(ℂ, ℂ) (γ t₀) (γ s)) t₀ :=
        (continuousAt_extChartAt (I := 𝓘(ℂ, ℂ)) (γ t₀)).comp γ.continuous.continuousAt
      have hin : ∀ᶠ s in 𝓝 t₀, extChartAt 𝓘(ℂ, ℂ) (γ t₀) (γ s) ∈ Metric.ball z₀ r :=
        hcont (Metric.ball_mem_nhds z₀ hr)
      filter_upwards [hin, hgΦ, hgΦ'] with s hs hs1 hs2
      have h0 : g t₀ - hex.choose t₀ = Φ z₀ - Φ' z₀ := by
        rw [hgΦ.self_of_nhds, hgΦ'.self_of_nhds]
      rw [hs1, hs2, hc _ hs, h0]
    exact fun t => hloc.apply_eq_of_preconnectedSpace (x := t) (y := 0)
  rw [pathIntegral_def, dite_eq_left hex]
  have h1 := hconst 1
  linear_combination -h1

include hF in
/-- **Primitives combine additively**: the sum of two primitives is a primitive of the sum
of the forms, along a path on which both forms are of nonnegative order. -/
theorem IsPrimitiveAlong.add' {θ₁ θ₂ : Ω[F⁄ℂ]} {P P' : Place ℂ F} {γ : Path P P'}
    {g₁ g₂ : unitInterval → ℂ} (hθ₁ : ∀ t, 0 ≤ (γ t).ordDifferential θ₁)
    (hθ₂ : ∀ t, 0 ≤ (γ t).ordDifferential θ₂)
    (hg₁ : IsPrimitiveAlong θ₁ γ g₁) (hg₂ : IsPrimitiveAlong θ₂ γ g₂) :
    IsPrimitiveAlong (θ₁ + θ₂) γ (fun t => g₁ t + g₂ t) := by
  intro t₀
  obtain ⟨Φ₁, hΦ₁, hgΦ₁⟩ := hg₁ t₀
  obtain ⟨Φ₂, hΦ₂, hgΦ₂⟩ := hg₂ t₀
  refine ⟨fun z => Φ₁ z + Φ₂ z, ?_, ?_⟩
  · filter_upwards [hΦ₁, hΦ₂, readDifferential_add_eventually hF (γ t₀) (hθ₁ t₀) (hθ₂ t₀)]
      with z h1 h2 h3
    rw [h3]
    exact h1.add h2
  · filter_upwards [hgΦ₁, hgΦ₂] with t h1 h2
    rw [h1, h2]

include hF in
/-- **Primitives combine homogeneously**: a scalar multiple of a primitive is a primitive
of the scalar multiple of the form, along a path on which the form is of nonnegative
order. -/
theorem IsPrimitiveAlong.smul' {θ : Ω[F⁄ℂ]} {P P' : Place ℂ F} {γ : Path P P'}
    {g : unitInterval → ℂ} (hθ : ∀ t, 0 ≤ (γ t).ordDifferential θ) (c : ℂ)
    (hg : IsPrimitiveAlong θ γ g) :
    IsPrimitiveAlong (c • θ) γ (fun t => c * g t) := by
  intro t₀
  obtain ⟨Φ, hΦ, hgΦ⟩ := hg t₀
  refine ⟨fun z => c * Φ z, ?_, ?_⟩
  · filter_upwards [hΦ, readDifferential_smul_eventually hF (γ t₀) c (hθ t₀)] with z h1 h3
    rw [h3]
    exact h1.const_mul c
  · filter_upwards [hgΦ] with t h1
    rw [h1]

include hF in
/-- **The path integral is additive.** -/
theorem pathIntegral_add {θ₁ θ₂ : Ω[F⁄ℂ]} {P P' : Place ℂ F} {γ : Path P P'}
    (hθ₁ : ∀ t, 0 ≤ (γ t).ordDifferential θ₁) (hθ₂ : ∀ t, 0 ≤ (γ t).ordDifferential θ₂)
    (h₁ : ∃ g, IsPrimitiveAlong θ₁ γ g) (h₂ : ∃ g, IsPrimitiveAlong θ₂ γ g) :
    pathIntegral (θ₁ + θ₂) γ = pathIntegral θ₁ γ + pathIntegral θ₂ γ := by
  obtain ⟨g₁, hg₁⟩ := h₁
  obtain ⟨g₂, hg₂⟩ := h₂
  have hsum : ∃ g, IsPrimitiveAlong (θ₁ + θ₂) γ g :=
    ⟨_, IsPrimitiveAlong.add' hF hθ₁ hθ₂ hg₁ hg₂⟩
  rw [pathIntegral_eq_endpoint_of_isPrimitiveAlong hsum
      (IsPrimitiveAlong.add' hF hθ₁ hθ₂ hg₁ hg₂),
    pathIntegral_eq_endpoint_of_isPrimitiveAlong ⟨g₁, hg₁⟩ hg₁,
    pathIntegral_eq_endpoint_of_isPrimitiveAlong ⟨g₂, hg₂⟩ hg₂]
  ring

include hF in
/-- **The path integral is homogeneous.** -/
theorem pathIntegral_smul {θ : Ω[F⁄ℂ]} {P P' : Place ℂ F} {γ : Path P P'}
    (hθ : ∀ t, 0 ≤ (γ t).ordDifferential θ) (c : ℂ) (h : ∃ g, IsPrimitiveAlong θ γ g) :
    pathIntegral (c • θ) γ = c * pathIntegral θ γ := by
  obtain ⟨g, hg⟩ := h
  have hsmul : ∃ g, IsPrimitiveAlong (c • θ) γ g := ⟨_, IsPrimitiveAlong.smul' hF hθ c hg⟩
  rw [pathIntegral_eq_endpoint_of_isPrimitiveAlong hsmul (IsPrimitiveAlong.smul' hF hθ c hg),
    pathIntegral_eq_endpoint_of_isPrimitiveAlong ⟨g, hg⟩ hg]
  ring

include hF in
/-- **The path integral is linear over a finite sum of forms.**  The induction is the pin's:
the empty sum has the zero primitive, and the insert step combines the integral of the new
summand (`pathIntegral_smul`), of the rest (`pathIntegral_add`, by the induction
hypothesis) and the primitives (`IsPrimitiveAlong.add'`, `…_smul'`). -/
theorem pathIntegral_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (θ : ι → Ω[F⁄ℂ])
    {P P' : Place ℂ F} (γ : Path P P')
    (hreg : ∀ i ∈ s, ∀ t, 0 ≤ (γ t).ordDifferential (θ i))
    (hprim : ∀ i ∈ s, ∃ g, IsPrimitiveAlong (θ i) γ g)
    (hregsum : ∀ s' ⊆ s, ∀ t, 0 ≤ (γ t).ordDifferential (∑ i ∈ s', c i • θ i)) :
    (∃ g, IsPrimitiveAlong (∑ i ∈ s, c i • θ i) γ g) ∧
      pathIntegral (∑ i ∈ s, c i • θ i) γ = ∑ i ∈ s, c i * pathIntegral (θ i) γ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : IsPrimitiveAlong (∑ i ∈ (∅ : Finset ι), c i • θ i) γ (fun _ => 0) := by
      intro t₀
      refine ⟨fun _ => 0, Filter.Eventually.of_forall fun z => ?_, Filter.Eventually.of_forall fun _ => rfl⟩
      haveI : (γ t₀).DCoordGenerates := dCoordGenerates_of_isCurveOver (K := ℂ) (F := F) _
      haveI : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler
      have h0 : (γ t₀).readDifferential (0 : Ω[F⁄ℂ]) z = 0 := by
        simp only [Place.readDifferential_apply, Place.chartRead_apply,
          Place.differentialCoeff_zero, Place.evalAt_zero, zero_mul]
      rw [Finset.sum_empty, h0]
      exact hasDerivAt_const z 0
    refine ⟨⟨_, hz⟩, ?_⟩
    rw [pathIntegral_eq_endpoint_of_isPrimitiveAlong ⟨_, hz⟩ hz]
    simp
  | insert i s hi ih =>
    have hreg' : ∀ j ∈ s, ∀ t, 0 ≤ (γ t).ordDifferential (θ j) :=
      fun j hj => hreg j (Finset.mem_insert_of_mem hj)
    have hprim' : ∀ j ∈ s, ∃ g, IsPrimitiveAlong (θ j) γ g :=
      fun j hj => hprim j (Finset.mem_insert_of_mem hj)
    have hregsum' : ∀ s' ⊆ s, ∀ t, 0 ≤ (γ t).ordDifferential (∑ i ∈ s', c i • θ i) :=
      fun s' hs' => hregsum s' (hs'.trans (Finset.subset_insert i s))
    obtain ⟨ih1, ih2⟩ := ih hreg' hprim' hregsum'
    have hsmul_reg : ∀ t, 0 ≤ (γ t).ordDifferential (c i • θ i) := by
      intro t
      have := hregsum {i} (Finset.singleton_subset_iff.2 (Finset.mem_insert_self i s)) t
      simpa using this
    have hsmul_prim : ∃ g, IsPrimitiveAlong (c i • θ i) γ g := by
      obtain ⟨g, hg⟩ := hprim i (Finset.mem_insert_self i s)
      exact ⟨_, IsPrimitiveAlong.smul' hF (hreg i (Finset.mem_insert_self i s)) (c i) hg⟩
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine ⟨?_, ?_⟩
    · obtain ⟨g₁, hg₁⟩ := hsmul_prim
      obtain ⟨g₂, hg₂⟩ := ih1
      exact ⟨_, IsPrimitiveAlong.add' hF hsmul_reg (hregsum' s Finset.Subset.rfl) hg₁ hg₂⟩
    · rw [pathIntegral_add hF hsmul_reg (hregsum' s Finset.Subset.rfl) hsmul_prim ih1, ih2,
        pathIntegral_smul hF (hreg i (Finset.mem_insert_self i s)) (c i)
          (hprim i (Finset.mem_insert_self i s))]

end CellPeriods

section LinAux

variable {F : Type*} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]

/-- **Nonnegativity of the order is additive.** -/
theorem CellPeriods.ordDifferential_nonneg_add (v : Place ℂ F) {θ₁ θ₂ : Ω[F⁄ℂ]}
    (h₁ : 0 ≤ v.ordDifferential θ₁) (h₂ : 0 ≤ v.ordDifferential θ₂) :
    0 ≤ v.ordDifferential (θ₁ + θ₂) := by
  haveI : v.DCoordGenerates := dCoordGenerates_of_isCurveOver (K := ℂ) (F := F) v
  haveI : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler
  have hcoeff : v.differentialCoeff (θ₁ + θ₂) =
      v.differentialCoeff θ₁ + v.differentialCoeff θ₂ :=
    v.differentialCoeff_unique (by
      rw [add_smul, v.differentialCoeff_smul_dCoord, v.differentialCoeff_smul_dCoord])
  show 0 ≤ v.ord (v.differentialCoeff (θ₁ + θ₂))
  rw [hcoeff]
  exact v.ord_nonneg_of_mem
    (add_mem (CellPeriods.differentialCoeff_mem v h₁) (CellPeriods.differentialCoeff_mem v h₂))

/-- **Nonnegativity of the order is homogeneous.** -/
theorem CellPeriods.ordDifferential_nonneg_smul (v : Place ℂ F) (a : ℂ) {θ : Ω[F⁄ℂ]}
    (h : 0 ≤ v.ordDifferential θ) : 0 ≤ v.ordDifferential (a • θ) := by
  haveI : v.DCoordGenerates := dCoordGenerates_of_isCurveOver (K := ℂ) (F := F) v
  haveI : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler
  have hcoe : v.differentialCoeff (a • θ) = algebraMap ℂ F a * v.differentialCoeff θ := by
    rw [← v.differentialCoeff_smul, algebraMap_smul]
  show 0 ≤ v.ord (v.differentialCoeff (a • θ))
  rw [hcoe]
  exact v.ord_nonneg_of_mem
    (mul_mem (v.algebraMap_mem' a) (CellPeriods.differentialCoeff_mem v h))

/-- The zero form has nonnegative order. -/
theorem CellPeriods.ordDifferential_nonneg_zero (v : Place ℂ F) :
    0 ≤ v.ordDifferential (0 : Ω[F⁄ℂ]) := by
  haveI : v.DCoordGenerates := dCoordGenerates_of_isCurveOver (K := ℂ) (F := F) v
  haveI : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler
  have h0 : v.ordDifferential (0 : Ω[F⁄ℂ]) = 0 := by
    show v.ord (v.differentialCoeff 0) = 0
    rw [Place.differentialCoeff_zero, v.ord_zero]
  rw [h0]

/-- **Nonnegativity of the order passes to finite linear combinations.** -/
theorem CellPeriods.ordDifferential_nonneg_finset_sum (v : Place ℂ F) {ι : Type*}
    (s : Finset ι) (a : ι → ℂ) (θ : ι → Ω[F⁄ℂ]) (h : ∀ i ∈ s, 0 ≤ v.ordDifferential (θ i)) :
    0 ≤ v.ordDifferential (∑ i ∈ s, a i • θ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact CellPeriods.ordDifferential_nonneg_zero v
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact CellPeriods.ordDifferential_nonneg_add v
      (CellPeriods.ordDifferential_nonneg_smul v _ (h i (Finset.mem_insert_self i s)))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end LinAux

end AlgebraicCurve

theorem AlgebraicCurve.pathIntegral_finset_sum_smul
    (F : Type u) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (ι : Type) (s : Finset ι) (c : ι → ℂ) (θ : ι → Ω[F⁄ℂ])
    {P P' : Place ℂ F} (γ : Path P P')
    (hreg : ∀ i ∈ s, ∀ t, 0 ≤ (γ t).ordDifferential (θ i))
    (hprim : ∀ i ∈ s, ∃ g, IsPrimitiveAlong (θ i) γ g) :
    (∃ g, IsPrimitiveAlong (∑ i ∈ s, c i • θ i) γ g) ∧
      pathIntegral (∑ i ∈ s, c i • θ i) γ = ∑ i ∈ s, c i * pathIntegral (θ i) γ := by
  refine CellPeriods.pathIntegral_sum hF s c θ γ hreg hprim fun s' hs' t => ?_
  exact CellPeriods.ordDifferential_nonneg_finset_sum _ s' c θ fun i hi => hreg i (hs' hi) t

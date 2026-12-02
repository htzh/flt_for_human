/-
The path integral is additive and homogeneous over a finite sum of forms, and a path realising
a prescribed integer combination of first-kind periods exists.

The statements are transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof bodies are
the port's. Pin source for each headline is wired below.  The module carries the two pin `S_`
files of its two headlines, in the pin's order.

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

The second headline (the "prescribed periods" row) is the pin's `LoopRealisation` block:
`Place.evalAt`-free topology. The complement of the finite set `T` is path connected
(`isPreconnected_compl_of_finite`, from the punctured-ball argument), so every base loop `Z k`
is joined to `Q₀` avoiding `T`; concatenating the conjugates `c k · (Z k)^(m k) · (c k)⁻¹` and
using the additivity, reversion and integer-power laws of the integral gives the prescribed
combination.  A form of nonnegative order off `T` has a primitive along every path avoiding
`T` (`exists_isPrimitiveAlong_of_forall_ordDifferential_nonneg`, `AbelJacobi/PrimitiveAlong.lean`).
Everything in that block is `private`: the public statement is the headline.

Reused, not re-proved: `pathIntegral`, `IsPrimitiveAlong` and the chart reading
(`Defs/ComplexLineIntegral.lean`); `Place.evalAt_add`, `Place.evalAt_zero`
(`Defs/PlaceCalculus.lean`); `Place.evalAt_mul_of_mem`, `Place.evalAt_algebraMap_eq`
(`Defs/PlaceEvaluationAlgebra.lean`); `Place.mem_toValuationSubring_of_ord_nonneg_alt`,
`Place.isRational_of_isCurveOver`, `Place.ord_nonneg_of_mem`;
`Place.isOpen_setOf_mem_toValuationSubring` (set W1, `Place/ChartAnalytic.lean`);
`dCoordGenerates_of_isCurveOver` (`Canonical/DCoordGenerates.lean`);
`AlgebraicCurve.exists_isPrimitiveAlong_of_forall_ordDifferential_nonneg` (`AbelJacobi/PrimitiveAlong.lean`).

Adapted to mathlib `v4.34.0` (the pin's names, gone or renamed): `dif_pos` / `dif_neg` are
`dite_eq_left` / `dite_eq_right`, `if_pos` / `if_neg` are `ite_eq_left` / `ite_eq_right`,
`Set.mem_diff` / `Set.diff_subset` are `Set.mem_sdiff` / `Set.sdiff_subset`, and
`isConnected_sphere` needs `Mathlib.Analysis.Normed.Module.Connected`.

spec-pin: Theorems/Thm_AlgebraicCurve_pathIntegral_finset_sum_smul.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_pathIntegral_finset_sum_smul.lean
spec-pin: Theorems/Thm_AlgebraicCurve_exists_path_forall_pathIntegral_eq_sum_mul.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_exists_path_forall_pathIntegral_eq_sum_mul.lean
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.LocallyConstant.Basic

set_option autoImplicit false

-- The pin's section instances (`[Algebra.EssFiniteType]`, `[IsManifold]`, `[T2Space]`) are in scope for the
-- frozen headline's statement but unused by seven private chart-reading lemmas. The per-declaration
-- `omit … in` form does not silence this linter for auto-included section variables (verified: the six
-- clauses are ignored), so the remaining honest options are this file-level option or re-cutting the
-- section around each lemma; the `haveI` bricks themselves are `have` throughout.
set_option linter.unusedSectionVars false


-- The pin's section carries the curve's instances (`Algebra.EssFiniteType`,
-- `IsManifold`) for the headline's statement; the private chart-reading lemmas do not
-- consume them, and the pin's `have` instance bricks trip `linter.style.haveILetI`.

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
  have : Q.DCoordGenerates := dCoordGenerates_of_isCurveOver (K := ℂ) (F := F) Q
  have : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler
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
  have : Q.DCoordGenerates := dCoordGenerates_of_isCurveOver (K := ℂ) (F := F) Q
  have : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler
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

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
/-- **The endpoint-difference law.**  The path integral of a form along a path is the
endpoint difference of *any* primitive along that path.  Two primitives along one path
differ by a constant: their difference has zero derivative in every chart along the path,
and the parameter interval is connected.

Public: this is the one body of the pin's endpoint law in the tree (`AbelJacobi/Periods.lean`
uses it instead of a private copy, as does `PathIntegralCalculus`' own loop calculus).  The curve
instances of this section are `omit`ted: the law is pure interval calculus, and stating it
generally is what lets the plan-side `AbelJacobi/Periods.lean` import it.  The signature is the
pin's (`LoopRealisation.pathIntegral_eq_of_isPrimitiveAlong`, no separate existence witness: a
primitive is one). -/
theorem pathIntegral_eq_endpoint_of_isPrimitiveAlong {θ : Ω[F⁄ℂ]} {P Q : Place ℂ F}
    {γ : Path P Q} {g : unitInterval → ℂ} (hg : IsPrimitiveAlong θ γ g) :
    pathIntegral θ γ = g 1 - g 0 := by
  classical
  have hex : ∃ g, IsPrimitiveAlong θ γ g := ⟨g, hg⟩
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
  rw [pathIntegral_eq_endpoint_of_isPrimitiveAlong
      (IsPrimitiveAlong.add' hF hθ₁ hθ₂ hg₁ hg₂),
    pathIntegral_eq_endpoint_of_isPrimitiveAlong hg₁,
    pathIntegral_eq_endpoint_of_isPrimitiveAlong hg₂]
  ring

include hF in
/-- **The path integral is homogeneous.** -/
theorem pathIntegral_smul {θ : Ω[F⁄ℂ]} {P P' : Place ℂ F} {γ : Path P P'}
    (hθ : ∀ t, 0 ≤ (γ t).ordDifferential θ) (c : ℂ) (h : ∃ g, IsPrimitiveAlong θ γ g) :
    pathIntegral (c • θ) γ = c * pathIntegral θ γ := by
  obtain ⟨g, hg⟩ := h
  have hsmul : ∃ g, IsPrimitiveAlong (c • θ) γ g := ⟨_, IsPrimitiveAlong.smul' hF hθ c hg⟩
  rw [pathIntegral_eq_endpoint_of_isPrimitiveAlong (IsPrimitiveAlong.smul' hF hθ c hg),
    pathIntegral_eq_endpoint_of_isPrimitiveAlong hg]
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
      have : (γ t₀).DCoordGenerates := dCoordGenerates_of_isCurveOver (K := ℂ) (F := F) _
      have : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler
      have h0 : (γ t₀).readDifferential (0 : Ω[F⁄ℂ]) z = 0 := by
        simp only [Place.readDifferential_apply, Place.chartRead_apply,
          Place.differentialCoeff_zero, Place.evalAt_zero, zero_mul]
      rw [Finset.sum_empty, h0]
      exact hasDerivAt_const z 0
    refine ⟨⟨_, hz⟩, ?_⟩
    rw [pathIntegral_eq_endpoint_of_isPrimitiveAlong hz]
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
  have : v.DCoordGenerates := dCoordGenerates_of_isCurveOver (K := ℂ) (F := F) v
  have : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler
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
  have : v.DCoordGenerates := dCoordGenerates_of_isCurveOver (K := ℂ) (F := F) v
  have : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler
  have hcoe : v.differentialCoeff (a • θ) = algebraMap ℂ F a * v.differentialCoeff θ := by
    rw [← v.differentialCoeff_smul, algebraMap_smul]
  show 0 ≤ v.ord (v.differentialCoeff (a • θ))
  rw [hcoe]
  exact v.ord_nonneg_of_mem
    (mul_mem (v.algebraMap_mem' a) (CellPeriods.differentialCoeff_mem v h))

/-- The zero form has nonnegative order. -/
theorem CellPeriods.ordDifferential_nonneg_zero (v : Place ℂ F) :
    0 ≤ v.ordDifferential (0 : Ω[F⁄ℂ]) := by
  have : v.DCoordGenerates := dCoordGenerates_of_isCurveOver (K := ℂ) (F := F) v
  have : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler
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

/-! ## Loop realisation

The pin's `LoopRealisation` block, carried whole and `private`: path concatenation and reversion,
the integer powers of a loop, the preconnectedness of the complement of a finite set, the
avoidance lemmas, and the integrals along those constructions.  Nothing here is public: the
public faces of this module are the calculus lemmas above and the headline below.

The pin's `sub_eq_sub_of_isPrimitiveAlong` is not carried:
`CellPeriods.pathIntegral_eq_endpoint_of_isPrimitiveAlong` above *is* the pin's endpoint law
(it takes the primitive's existence at each use site, and its own proof is the pin's
"two primitives differ by a constant" argument); `AbelJacobi/Periods.lean` imports it from here
rather than carrying a second copy. -/

namespace LoopRealisation

open Filter

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
variable [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

/-- Two functions whose derivative difference vanishes identically near a point differ by a
constant there. -/
private theorem eventually_sub_eq {Φ₁ Φ₂ f : ℂ → ℂ} {z₀ : ℂ}
    (h₁ : ∀ᶠ z in 𝓝 z₀, HasDerivAt Φ₁ (f z) z)
    (h₂ : ∀ᶠ z in 𝓝 z₀, HasDerivAt Φ₂ (f z) z) :
    ∀ᶠ z in 𝓝 z₀, Φ₂ z - Φ₁ z = Φ₂ z₀ - Φ₁ z₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h₁.and h₂)
  have hd : ∀ w ∈ Metric.ball z₀ r, HasDerivAt (fun u => Φ₂ u - Φ₁ u) 0 w := fun w hw => by
    have h__af := (hball w hw).2.sub (hball w hw).1
    simp at h__af
    exact h__af
  filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hz (Metric.mem_ball_self hr)

/-- A constant is a primitive along a reflexive path on which a primitive exists. -/
private theorem isPrimitiveAlong_const_refl {θ : Ω[F⁄ℂ]} {P : Place ℂ F}
    {g : unitInterval → ℂ} (hg : IsPrimitiveAlong θ (Path.refl P) g) (c : ℂ) :
    IsPrimitiveAlong θ (Path.refl P) (fun _ => c) := by
  intro t₀
  obtain ⟨Φ, hΦ, -⟩ := hg t₀
  refine ⟨fun z => Φ z - Φ (extChartAt 𝓘(ℂ, ℂ) P P) + c, ?_, ?_⟩
  · filter_upwards [hΦ] with z hz
    simpa using (hz.sub_const (Φ (extChartAt 𝓘(ℂ, ℂ) P P))).add_const c
  · exact Filter.Eventually.of_forall fun t => by simp

/-- The integral along a reflexive path vanishes. -/
private theorem pathIntegral_refl {θ : Ω[F⁄ℂ]} {P : Place ℂ F}
    (h : ∃ g, IsPrimitiveAlong θ (Path.refl P) g) :
    pathIntegral θ (Path.refl P) = 0 := by
  obtain ⟨g, hg⟩ := h
  have hc : IsPrimitiveAlong θ (Path.refl P) (fun _ => (0 : ℂ)) :=
    isPrimitiveAlong_const_refl hg 0
  rw [CellPeriods.pathIntegral_eq_endpoint_of_isPrimitiveAlong hc]
  exact sub_self 0

/-- Reversing a path reverses its primitive. -/
private theorem isPrimitiveAlong_symm {θ : Ω[F⁄ℂ]} {P Q : Place ℂ F} {γ : Path P Q}
    {g : unitInterval → ℂ} (hg : IsPrimitiveAlong θ γ g) :
    IsPrimitiveAlong θ γ.symm (fun t => g (unitInterval.symm t)) := by
  intro t₀
  obtain ⟨Φ, hΦ, hgΦ⟩ := hg (unitInterval.symm t₀)
  refine ⟨Φ, hΦ, ?_⟩
  have hc : Tendsto (fun t : unitInterval => unitInterval.symm t) (𝓝 t₀)
      (𝓝 (unitInterval.symm t₀)) :=
    unitInterval.continuous_symm.continuousAt
  exact hc.eventually hgΦ

/-- Reversing a path negates its integral. -/
private theorem pathIntegral_symm {θ : Ω[F⁄ℂ]} {P Q : Place ℂ F} {γ : Path P Q}
    (h : ∃ g, IsPrimitiveAlong θ γ g) : pathIntegral θ γ.symm = -pathIntegral θ γ := by
  obtain ⟨g, hg⟩ := h
  have hs : IsPrimitiveAlong θ γ.symm (fun t => g (unitInterval.symm t)) :=
    isPrimitiveAlong_symm hg
  rw [CellPeriods.pathIntegral_eq_endpoint_of_isPrimitiveAlong hs,
    CellPeriods.pathIntegral_eq_endpoint_of_isPrimitiveAlong hg,
    unitInterval.symm_one, unitInterval.symm_zero]
  ring

/-- The doubling map of the interval. -/
private noncomputable def dbl (t : unitInterval) : unitInterval := projIcc 0 1 zero_le_one (2 * t)

/-- The shifted doubling map of the interval. -/
private noncomputable def dbl' (t : unitInterval) : unitInterval :=
  projIcc 0 1 zero_le_one (2 * t - 1)

private theorem continuous_dbl : Continuous (dbl : unitInterval → unitInterval) :=
  continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)

private theorem continuous_dbl' : Continuous (dbl' : unitInterval → unitInterval) :=
  continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)

private theorem trans_apply_of_le {P Q R : Place ℂ F} (γ : Path P Q) (γ' : Path Q R)
    (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) : (γ.trans γ') t = γ (dbl t) := by
  rw [Path.trans_apply, dite_eq_left ht, dbl, projIcc_of_mem]

private theorem trans_apply_of_not_le {P Q R : Place ℂ F} (γ : Path P Q) (γ' : Path Q R)
    (t : unitInterval) (ht : ¬ (t : ℝ) ≤ 1 / 2) : (γ.trans γ') t = γ' (dbl' t) := by
  rw [Path.trans_apply, dite_eq_right ht, dbl', projIcc_of_mem]

private theorem dbl_zero : dbl 0 = 0 := by
  apply Subtype.ext; simp [dbl]

private theorem dbl'_one : dbl' 1 = 1 := by
  apply Subtype.ext; norm_num [dbl']

private theorem dbl_half (t : unitInterval) (ht : (t : ℝ) = 1 / 2) : dbl t = 1 := by
  apply Subtype.ext; rw [dbl, ht]; norm_num

private theorem dbl'_half (t : unitInterval) (ht : (t : ℝ) = 1 / 2) : dbl' t = 0 := by
  apply Subtype.ext; rw [dbl', ht]; norm_num

/-- The primitive along a concatenation, glued at the half. -/
private noncomputable def transPrim (g g' : unitInterval → ℂ) (t : unitInterval) : ℂ :=
  if (t : ℝ) ≤ 1 / 2 then g (dbl t) else g 1 - g' 0 + g' (dbl' t)

private theorem isPrimitiveAlong_trans {θ : Ω[F⁄ℂ]} {P Q R : Place ℂ F} {γ : Path P Q}
    {γ' : Path Q R} {g g' : unitInterval → ℂ} (hg : IsPrimitiveAlong θ γ g)
    (hg' : IsPrimitiveAlong θ γ' g') :
    IsPrimitiveAlong θ (γ.trans γ') (transPrim g g') := by
  intro t₀
  rcases lt_trichotomy (t₀ : ℝ) (1 / 2) with hlt | heq | hgt
  ·
    obtain ⟨Φ, hΦ, hgΦ⟩ := hg (dbl t₀)
    refine ⟨Φ, by rw [trans_apply_of_le γ γ' t₀ hlt.le]; exact hΦ, ?_⟩
    have E1 : ∀ᶠ t : unitInterval in 𝓝 t₀, (t : ℝ) < 1 / 2 :=
      (isOpen_lt continuous_subtype_val continuous_const).mem_nhds hlt
    have E2 := (continuous_dbl.continuousAt (x := t₀)).eventually hgΦ
    filter_upwards [E1, E2] with t h1 h2
    rw [trans_apply_of_le γ γ' t₀ hlt.le, trans_apply_of_le γ γ' t h1.le, transPrim, ite_eq_left h1.le]
    exact h2
  ·
    have ht₀ : (γ.trans γ') t₀ = Q := by
      rw [trans_apply_of_le γ γ' t₀ heq.le, dbl_half t₀ heq, γ.target]
    obtain ⟨Φ₁, hΦ₁, hg₁⟩ := hg 1
    obtain ⟨Φ₂, hΦ₂, hg₂⟩ := hg' 0
    rw [γ.target] at hΦ₁ hg₁
    rw [γ'.source] at hΦ₂ hg₂
    set z₀ := extChartAt 𝓘(ℂ, ℂ) Q Q with hz₀
    have hc := eventually_sub_eq hΦ₁ hΦ₂
    have hv₁ : g 1 = Φ₁ z₀ := by rw [hg₁.self_of_nhds, γ.target]
    have hv₂ : g' 0 = Φ₂ z₀ := by rw [hg₂.self_of_nhds, γ'.source]
    refine ⟨Φ₁, by rw [ht₀]; exact hΦ₁, ?_⟩
    rw [ht₀]
    have hd : Tendsto (dbl : unitInterval → unitInterval) (𝓝 t₀) (𝓝 1) := by
      have h := continuous_dbl.continuousAt (x := t₀)
      rwa [ContinuousAt, dbl_half t₀ heq] at h
    have hd' : Tendsto (dbl' : unitInterval → unitInterval) (𝓝 t₀) (𝓝 0) := by
      have h := continuous_dbl'.continuousAt (x := t₀)
      rwa [ContinuousAt, dbl'_half t₀ heq] at h
    have E1 := hd.eventually hg₁
    have E2 := hd'.eventually hg₂
    have hw : Tendsto (fun t : unitInterval => extChartAt 𝓘(ℂ, ℂ) Q (γ' (dbl' t))) (𝓝 t₀)
        (𝓝 z₀) := by
      have h1 : Tendsto (fun s : unitInterval => γ' s) (𝓝 0) (𝓝 Q) := by
        have h := γ'.continuous.continuousAt (x := 0)
        rwa [ContinuousAt, γ'.source] at h
      exact ((continuousAt_extChartAt (I := 𝓘(ℂ, ℂ)) Q).tendsto.comp (h1.comp hd'))
    have E3 := hw.eventually hc
    filter_upwards [E1, E2, E3] with t e1 e2 e3
    by_cases hle : (t : ℝ) ≤ 1 / 2
    · rw [trans_apply_of_le γ γ' t hle, transPrim, ite_eq_left hle]
      exact e1
    · rw [trans_apply_of_not_le γ γ' t hle, transPrim, ite_eq_right hle, e2, hv₁, hv₂]
      linear_combination e3
  ·
    have hnot : ¬ (t₀ : ℝ) ≤ 1 / 2 := not_le.2 hgt
    obtain ⟨Φ, hΦ, hgΦ⟩ := hg' (dbl' t₀)
    refine ⟨fun z => g 1 - g' 0 + Φ z, ?_, ?_⟩
    · rw [trans_apply_of_not_le γ γ' t₀ hnot]
      filter_upwards [hΦ] with z hz
      exact hz.const_add _
    · have E1 : ∀ᶠ t : unitInterval in 𝓝 t₀, (1 / 2 : ℝ) < t :=
        (isOpen_lt continuous_const continuous_subtype_val).mem_nhds hgt
      have E2 := (continuous_dbl'.continuousAt (x := t₀)).eventually hgΦ
      filter_upwards [E1, E2] with t h1 h2
      rw [trans_apply_of_not_le γ γ' t₀ hnot, trans_apply_of_not_le γ γ' t (not_le.2 h1),
        transPrim, ite_eq_right (not_le.2 h1), h2]

/-- The path integral is additive under concatenation. -/
private theorem pathIntegral_trans {θ : Ω[F⁄ℂ]} {P Q R : Place ℂ F} {γ : Path P Q}
    {γ' : Path Q R} (h : ∃ g, IsPrimitiveAlong θ γ g) (h' : ∃ g', IsPrimitiveAlong θ γ' g') :
    pathIntegral θ (γ.trans γ') = pathIntegral θ γ + pathIntegral θ γ' := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  have ht : IsPrimitiveAlong θ (γ.trans γ') (transPrim g g') := isPrimitiveAlong_trans hg hg'
  rw [CellPeriods.pathIntegral_eq_endpoint_of_isPrimitiveAlong ht,
    CellPeriods.pathIntegral_eq_endpoint_of_isPrimitiveAlong hg,
    CellPeriods.pathIntegral_eq_endpoint_of_isPrimitiveAlong hg']
  have h0 : transPrim g g' 0 = g 0 := by
    rw [transPrim, ite_eq_left (by norm_num), dbl_zero]
  have h1 : transPrim g g' 1 = g 1 - g' 0 + g' 1 := by
    rw [transPrim, ite_eq_right (by norm_num), dbl'_one]
  rw [h0, h1]
  ring

private theorem exists_isPrimitiveAlong_trans {θ : Ω[F⁄ℂ]} {P Q R : Place ℂ F} {γ : Path P Q}
    {γ' : Path Q R} (h : ∃ g, IsPrimitiveAlong θ γ g) (h' : ∃ g', IsPrimitiveAlong θ γ' g') :
    ∃ G, IsPrimitiveAlong θ (γ.trans γ') G := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  exact ⟨_, isPrimitiveAlong_trans hg hg'⟩

private theorem exists_isPrimitiveAlong_symm {θ : Ω[F⁄ℂ]} {P Q : Place ℂ F} {γ : Path P Q}
    (h : ∃ g, IsPrimitiveAlong θ γ g) : ∃ G, IsPrimitiveAlong θ γ.symm G := by
  obtain ⟨g, hg⟩ := h
  exact ⟨_, isPrimitiveAlong_symm hg⟩

/-! ## The complement of a finite set is path connected -/

section Conn

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] [ConnectedSpace X]

/-- A punctured ball is preconnected: it is the image of a product of an interval and a sphere. -/
private theorem isPreconnected_ball_diff_center (c : ℂ) (r : ℝ) :
    IsPreconnected (Metric.ball c r \ {c}) := by
  have hsph : IsPreconnected (Metric.sphere (0 : ℂ) 1) :=
    (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ) zero_le_one).2
  have hprod : IsPreconnected ((Ioo (0 : ℝ) r) ×ˢ (Metric.sphere (0 : ℂ) 1)) :=
    isPreconnected_Ioo.prod hsph
  have himage : (fun q : ℝ × ℂ => c + (q.1 : ℂ) * q.2) ''
      ((Ioo (0 : ℝ) r) ×ˢ Metric.sphere 0 1) = Metric.ball c r \ {c} := by
    ext z
    simp only [mem_image, mem_prod, mem_Ioo, mem_sphere_iff_norm, sub_zero, Set.mem_sdiff,
      Metric.mem_ball, mem_singleton_iff, Prod.exists]
    constructor
    · rintro ⟨ρ, u, ⟨⟨hρ0, hρr⟩, hu⟩, rfl⟩
      have hn : ‖(ρ : ℂ) * u‖ = ρ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0, hu, mul_one]
      refine ⟨by rwa [dist_eq_norm, add_sub_cancel_left, hn], fun h => ?_⟩
      have : ‖(ρ : ℂ) * u‖ = 0 := by
        have h' : (ρ : ℂ) * u = 0 := by linear_combination h
        rw [h', norm_zero]
      rw [hn] at this
      exact hρ0.ne' this
    · rintro ⟨hz, hzc⟩
      have hne : z - c ≠ 0 := sub_ne_zero.2 hzc
      have hpos : 0 < ‖z - c‖ := norm_pos_iff.2 hne
      refine ⟨‖z - c‖, (‖z - c‖ : ℂ)⁻¹ * (z - c), ⟨⟨hpos, by rwa [dist_eq_norm] at hz⟩, ?_⟩, ?_⟩
      · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
          inv_mul_cancel₀ hpos.ne']
      · have h0 : (‖z - c‖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        field_simp
        ring
  rw [← himage]
  exact hprod.image _ (by fun_prop)

omit [T2Space X] [ConnectedSpace X] in
/-- Every point has a neighbourhood whose puncture is preconnected. -/
private theorem exists_open_puncture_preconnected (t : X) {W : Set X} (hW : W ∈ 𝓝 t) :
    ∃ P : Set X, IsOpen P ∧ t ∈ P ∧ P ⊆ W ∧ IsPreconnected (P \ {t}) := by
  set e := chartAt ℂ t with he
  have hsrc : e.source ∈ 𝓝 t := e.open_source.mem_nhds (mem_chart_source ℂ t)

  have hW' : e.target ∩ e.symm ⁻¹' (W ∩ e.source) ∈ 𝓝 (e t) := by
    apply Filter.inter_mem (e.open_target.mem_nhds (mem_chart_target ℂ t))
    refine e.continuousAt_symm (mem_chart_target ℂ t) ?_
    rw [e.left_inv (mem_chart_source ℂ t)]
    exact Filter.inter_mem hW hsrc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hW'
  refine ⟨e.symm '' Metric.ball (e t) r, ?_, ?_, ?_, ?_⟩
  · apply e.symm.isOpen_image_of_subset_source Metric.isOpen_ball
    exact fun z hz => (hball hz).1
  · exact ⟨e t, Metric.mem_ball_self hr, e.left_inv (mem_chart_source ℂ t)⟩
  · rintro x ⟨z, hz, rfl⟩
    exact (hball hz).2.1
  · have heq : e.symm '' Metric.ball (e t) r \ {t} = e.symm '' (Metric.ball (e t) r \ {e t}) := by
      ext x
      simp only [Set.mem_sdiff, mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hx⟩
        refine ⟨z, ⟨hz, fun h => hx ?_⟩, rfl⟩
        rw [h, e.left_inv (mem_chart_source ℂ t)]
      · rintro ⟨z, ⟨hz, hzt⟩, rfl⟩
        refine ⟨⟨z, hz, rfl⟩, fun h => hzt ?_⟩
        have := congrArg e h
        rwa [e.right_inv (hball hz).1] at this
    rw [heq]
    exact (isPreconnected_ball_diff_center (e t) r).image _
      (e.continuousOn_symm.mono fun z hz => (hball hz.1).1)

/-- The complement of a finite set in a connected charted space is preconnected. -/
private theorem isPreconnected_compl_of_finite {T : Set X} (hT : T.Finite) :
    IsPreconnected Tᶜ := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hsub huv

  have hTc : IsOpen Tᶜ := hT.isClosed.isOpen_compl
  set u' := u ∩ Tᶜ with hu'
  set v' := v ∩ Tᶜ with hv'
  have hu'o : IsOpen u' := hu.inter hTc
  have hv'o : IsOpen v' := hv.inter hTc
  have hcov : Tᶜ ⊆ u' ∪ v' := fun x hx => (hsub hx).elim (fun h => Or.inl ⟨h, hx⟩)
    (fun h => Or.inr ⟨h, hx⟩)
  have hdisj : u' ∩ v' = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨⟨hxu, hxT⟩, hxv, -⟩
    have : x ∈ Tᶜ ∩ (u ∩ v) := ⟨hxT, hxu, hxv⟩
    rw [huv] at this
    exact this

  have hP : ∀ t ∈ T, ∃ P : Set X, IsOpen P ∧ t ∈ P ∧ P ⊆ (T \ {t})ᶜ ∧ IsPreconnected (P \ {t}) := by
    intro t ht
    refine exists_open_puncture_preconnected t ?_
    exact (hT.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
  choose! P hPo hPt hPT hPc using hP

  have hPsub : ∀ t ∈ T, P t \ {t} ⊆ Tᶜ := by
    intro t ht x ⟨hx, hxt⟩ hxT
    exact hPT t ht hx ⟨hxT, hxt⟩
  have hPuv : ∀ t ∈ T, P t \ {t} ⊆ u' ∨ P t \ {t} ⊆ v' := by
    intro t ht
    refine (isPreconnected_iff_subset_of_disjoint.1 (hPc t ht)) u' v' hu'o hv'o
      ((hPsub t ht).trans hcov) ?_
    rw [hdisj, Set.inter_empty]

  set A : Set X := {t | t ∈ T ∧ P t \ {t} ⊆ u'} with hA
  set A' : Set X := {t | t ∈ T ∧ ¬ (P t \ {t} ⊆ u')} with hA'
  have hA'v : ∀ t ∈ A', P t \ {t} ⊆ v' := fun t ht => (hPuv t ht.1).resolve_left ht.2
  set U : Set X := u' ∪ ⋃ t ∈ A, P t with hU
  set V : Set X := v' ∪ ⋃ t ∈ A', P t with hV
  have hUo : IsOpen U := hu'o.union (isOpen_biUnion fun t ht => hPo t ht.1)
  have hVo : IsOpen V := hv'o.union (isOpen_biUnion fun t ht => hPo t ht.1)
  have hu'T : u' ⊆ Tᶜ := fun x hx => hx.2
  have hv'T : v' ⊆ Tᶜ := fun x hx => hx.2
  have hcover : (univ : Set X) ⊆ U ∪ V := by
    intro x _
    by_cases hxT : x ∈ T
    · by_cases hxA : P x \ {x} ⊆ u'
      · exact Or.inl (Or.inr (mem_biUnion (show x ∈ A from ⟨hxT, hxA⟩) (hPt x hxT)))
      · exact Or.inr (Or.inr (mem_biUnion (show x ∈ A' from ⟨hxT, hxA⟩) (hPt x hxT)))
    · rcases hcov hxT with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)

  have hPA : ∀ t ∈ A, ∀ x ∈ P t, x ≠ t → x ∈ u' := fun t ht x hx hxt => ht.2 ⟨hx, hxt⟩
  have hPA' : ∀ t ∈ A', ∀ x ∈ P t, x ≠ t → x ∈ v' := fun t ht x hx hxt => hA'v t ht ⟨hx, hxt⟩
  have hPeq : ∀ t ∈ T, ∀ x ∈ P t, x ∈ T → x = t := by
    intro t ht x hx hxT
    by_contra hne
    exact hPT t ht hx ⟨hxT, hne⟩
  have hnot2 : ∀ x, x ∈ u' → x ∈ v' → False := by
    intro x hxu hxv
    have : x ∈ u' ∩ v' := ⟨hxu, hxv⟩
    rw [hdisj] at this
    exact this
  have hdisjUV : (univ : Set X) ∩ (U ∩ V) = ∅ := by
    rw [Set.univ_inter, Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxU, hxV⟩
    rcases hxU with hxu | hxU
    · have hxT : x ∉ T := hu'T hxu
      rcases hxV with hxv | hxV
      · exact hnot2 x hxu hxv
      · rw [mem_iUnion₂] at hxV
        obtain ⟨t, ht, hx⟩ := hxV
        exact hnot2 x hxu (hPA' t ht x hx fun h => hxT (h ▸ ht.1))
    · rw [mem_iUnion₂] at hxU
      obtain ⟨s, hs, hxs⟩ := hxU
      rcases hxV with hxv | hxV
      · have hxT : x ∉ T := hv'T hxv
        exact hnot2 x (hPA s hs x hxs fun h => hxT (h ▸ hs.1)) hxv
      · rw [mem_iUnion₂] at hxV
        obtain ⟨t, ht, hxt⟩ := hxV
        by_cases hxT : x ∈ T
        · have h1 := hPeq s hs.1 x hxs hxT
          have h2 := hPeq t ht.1 x hxt hxT
          rw [← h1] at hs
          rw [← h2] at ht
          exact ht.2 hs.2
        · exact hnot2 x (hPA s hs x hxs fun h => hxT (h ▸ hs.1))
            (hPA' t ht x hxt fun h => hxT (h ▸ ht.1))
  rcases (isPreconnected_iff_subset_of_disjoint.1 isPreconnected_univ) U V hUo hVo hcover hdisjUV
    with h | h
  · left
    intro x hxT
    rcases h (mem_univ x) with hxu | hxU
    · exact hxu.1
    · rw [mem_iUnion₂] at hxU
      obtain ⟨t, ht, hx⟩ := hxU
      exact (hPA t ht x hx fun h' => hxT (h' ▸ ht.1)).1
  · right
    intro x hxT
    rcases h (mem_univ x) with hxv | hxV
    · exact hxv.1
    · rw [mem_iUnion₂] at hxV
      obtain ⟨t, ht, hx⟩ := hxV
      exact (hPA' t ht x hx fun h' => hxT (h' ▸ ht.1)).1

/-- The complement of a finite set in a connected charted space is path connected. -/
private theorem isPathConnected_compl_of_finite {T : Set X} (hT : T.Finite) (hne : Tᶜ.Nonempty) :
    IsPathConnected Tᶜ := by
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  exact (hT.isClosed.isOpen_compl.isConnected_iff_isPathConnected).1
    ⟨hne, isPreconnected_compl_of_finite hT⟩

end Conn

/-! ## Avoiding a finite set: concatenation, reversion and integer powers -/

section LoopsTop

variable {X : Type*} [TopologicalSpace X]

private theorem avoid_trans {T : Set X} {P Q R : X} {γ : Path P Q} {γ' : Path Q R}
    (h : ∀ t, γ t ∉ T) (h' : ∀ t, γ' t ∉ T) : ∀ t, (γ.trans γ') t ∉ T := by
  intro t
  have ht : (γ.trans γ') t ∈ range (γ.trans γ') := mem_range_self t
  rw [Path.trans_range] at ht
  rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]; exact h s
  · rw [← hs]; exact h' s

private theorem avoid_symm {T : Set X} {P Q : X} {γ : Path P Q} (h : ∀ t, γ t ∉ T) :
    ∀ t, γ.symm t ∉ T := fun t => h (unitInterval.symm t)

private noncomputable def npowLoop {P : X} (Z : Path P P) : ℕ → Path P P
  | 0 => Path.refl P
  | n + 1 => (npowLoop Z n).trans Z

private noncomputable def zpowLoop {P : X} (Z : Path P P) : ℤ → Path P P
  | Int.ofNat n => npowLoop Z n
  | Int.negSucc n => (npowLoop Z (n + 1)).symm

private theorem avoid_npowLoop {T : Set X} {P : X} {Z : Path P P} (h : ∀ t, Z t ∉ T) :
    ∀ n t, npowLoop Z n t ∉ T := by
  intro n
  induction n with
  | zero =>
    intro t
    have h0 := h 0
    rw [Z.source] at h0
    simpa [npowLoop] using h0
  | succ n ih => exact avoid_trans ih h

private theorem avoid_zpowLoop {T : Set X} {P : X} {Z : Path P P} (h : ∀ t, Z t ∉ T) :
    ∀ (n : ℤ) t, zpowLoop Z n t ∉ T := by
  rintro (n | n)
  · exact avoid_npowLoop h n
  · exact avoid_symm (avoid_npowLoop h (n + 1))

end LoopsTop

/-! ## The integrals along the loop constructions -/

section Loops

variable {T : Set (Place ℂ F)} {θ : Ω[F⁄ℂ]}
  (hP : ∀ {P Q : Place ℂ F} (γ : Path P Q), (∀ t, γ t ∉ T) → ∃ g, IsPrimitiveAlong θ γ g)
include hP

private theorem pathIntegral_npowLoop {P : Place ℂ F} {Z : Path P P} (h : ∀ t, Z t ∉ T)
    (n : ℕ) : pathIntegral θ (npowLoop Z n) = n * pathIntegral θ Z := by
  induction n with
  | zero =>
    simp only [npowLoop, Nat.cast_zero, zero_mul]
    exact pathIntegral_refl (hP _ (avoid_npowLoop h 0))
  | succ n ih =>
    simp only [npowLoop]
    rw [pathIntegral_trans (hP _ (avoid_npowLoop h n)) (hP _ h), ih]
    push_cast
    ring

private theorem pathIntegral_zpowLoop {P : Place ℂ F} {Z : Path P P} (h : ∀ t, Z t ∉ T)
    (n : ℤ) : pathIntegral θ (zpowLoop Z n) = n * pathIntegral θ Z := by
  rcases n with (n | n)
  · simp only [zpowLoop, Int.ofNat_eq_natCast, Int.cast_natCast]
    exact pathIntegral_npowLoop hP h n
  · simp only [zpowLoop]
    rw [pathIntegral_symm (hP _ (avoid_npowLoop h (n + 1))), pathIntegral_npowLoop hP h (n + 1),
      Int.cast_negSucc]
    push_cast
    ring

/-- The conjugated integer loop power has the integral of the power. -/
private theorem pathIntegral_conj {Q₀ P : Place ℂ F} {c : Path Q₀ P} {Z : Path P P}
    (hc : ∀ t, c t ∉ T) (h : ∀ t, Z t ∉ T) (n : ℤ) :
    pathIntegral θ (c.trans ((zpowLoop Z n).trans c.symm)) = n * pathIntegral θ Z := by
  rw [pathIntegral_trans (hP _ hc) (hP _ (avoid_trans (avoid_zpowLoop h n) (avoid_symm hc))),
    pathIntegral_trans (hP _ (avoid_zpowLoop h n)) (hP _ (avoid_symm hc)),
    pathIntegral_symm (hP _ hc), pathIntegral_zpowLoop hP h n]
  ring

end Loops

end LoopRealisation

open LoopRealisation in

theorem AlgebraicCurve.exists_path_forall_pathIntegral_eq_sum_mul
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F] [HasCanonicalDivisor (K := ℂ) (F := F)]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    {ι : Type*} [Fintype ι] (T : Finset (Place ℂ F)) {Pz : ι → Place ℂ F}
    (Z : ∀ k, Path (Pz k) (Pz k)) (hZ : ∀ k t, Z k t ∉ T) (m : ι → ℤ)
    (Q₀ : Place ℂ F) (hQ₀ : Q₀ ∉ T) :
    ∃ α : Path Q₀ Q₀, (∀ t, α t ∉ T) ∧
      ∀ θ : Ω[F⁄ℂ], (∀ v : Place ℂ F, v ∉ T → 0 ≤ v.ordDifferential θ) →
        pathIntegral θ α = ∑ k, (m k : ℂ) * pathIntegral θ (Z k) := by
  classical
  have hfg' := hfg
  obtain ⟨x, hx, hxfd⟩ := hfg'
  have : Algebra.EssFiniteType ℂ F :=
    essFiniteType_of_transcendental_of_finiteDimensional hx hxfd

  have hprim : ∀ θ : Ω[F⁄ℂ], (∀ v : Place ℂ F, v ∉ T → 0 ≤ v.ordDifferential θ) →
      ∀ {P Q : Place ℂ F} (γ : Path P Q), (∀ t, γ t ∉ (↑T : Set (Place ℂ F))) →
        ∃ g, IsPrimitiveAlong θ γ g := by
    intro θ hθ P Q γ hγ
    exact (AlgebraicCurve.exists_isPrimitiveAlong_of_forall_ordDifferential_nonneg F hfg hF θ γ
      (fun t => hθ _ (hγ t))).1

  have hTset : ∀ {x : Place ℂ F}, x ∉ (↑T : Set (Place ℂ F)) ↔ x ∉ T := fun {x} => by
    rw [Finset.mem_coe]
  have hpc : IsPathConnected ((↑T : Set (Place ℂ F))ᶜ) :=
    isPathConnected_compl_of_finite T.finite_toSet ⟨Q₀, hTset.2 hQ₀⟩
  have hc : ∀ k, ∃ c : Path Q₀ (Pz k), ∀ t, c t ∉ (↑T : Set (Place ℂ F)) := by
    intro k
    have hk : Pz k ∈ (↑T : Set (Place ℂ F))ᶜ := by
      have := hZ k 0
      rw [(Z k).source] at this
      exact hTset.2 this
    have hj := hpc.joinedIn Q₀ (hTset.2 hQ₀) (Pz k) hk
    exact ⟨hj.somePath, fun t => hj.somePath_mem t⟩
  choose c hc using hc
  have hZ' : ∀ k t, Z k t ∉ (↑T : Set (Place ℂ F)) := fun k t => hTset.2 (hZ k t)

  suffices h : ∀ s : Finset ι, ∃ α : Path Q₀ Q₀, (∀ t, α t ∉ (↑T : Set (Place ℂ F))) ∧
      ∀ θ : Ω[F⁄ℂ], (∀ v : Place ℂ F, v ∉ T → 0 ≤ v.ordDifferential θ) →
        pathIntegral θ α = ∑ k ∈ s, (m k : ℂ) * pathIntegral θ (Z k) by
    obtain ⟨α, hα, hαi⟩ := h Finset.univ
    exact ⟨α, fun t => hTset.1 (hα t), hαi⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Path.refl Q₀, fun t => by simpa using hTset.2 hQ₀, fun θ hθ => ?_⟩
    rw [Finset.sum_empty]
    exact pathIntegral_refl (hprim θ hθ _ fun t => by simpa using hTset.2 hQ₀)
  | insert k s hk ih =>
    obtain ⟨α, hα, hαi⟩ := ih
    refine ⟨α.trans ((c k).trans ((zpowLoop (Z k) (m k)).trans (c k).symm)), ?_, fun θ hθ => ?_⟩
    · exact avoid_trans hα (avoid_trans (hc k)
        (avoid_trans (avoid_zpowLoop (hZ' k) (m k)) (avoid_symm (hc k))))
    · rw [Finset.sum_insert hk,
        pathIntegral_trans (hprim θ hθ _ hα) (hprim θ hθ _ (avoid_trans (hc k)
          (avoid_trans (avoid_zpowLoop (hZ' k) (m k)) (avoid_symm (hc k))))),
        hαi θ hθ, pathIntegral_conj (hprim θ hθ) (hc k) (hZ' k) (m k)]
      ring

/-
Reading a differential in the chart at a place: the coefficient of the chart read, and its pole-order decomposition.

The statements are transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof bodies are
the port's. Pin source for each headline is wired below.

The two headlines say that the chart reading of a differential is what the definition of
`readDifferential` says it is: the read coefficient times the derivative of the coordinate.
The second is the pin's `defect` argument — the difference between the derivative of a chart
read and the reading of the corresponding `D` form is analytic and of arbitrarily high
`analyticOrderAt`, hence vanishes identically, which gives the first headline's identity on
a neighbourhood and, for `g` integral, including the point itself.

Reused, not re-proved: `Place.readDifferential`, `Place.chartRead`, `Place.dCoordFn` and
`Place.ord_dCoordFn` (`Defs/ComplexLineIntegral.lean`); `Place.analyticAt_evalAt_extChartAt_symm_of_mem`
(set W1, `Place/ChartAnalytic.lean`); `Place.evalAt_zero`, `Place.evalAt_add`,
`Place.evalAt_sub_algebraMap`, `Place.isRational_of_isCurveOver`, `Place.ord_zero`,
`Place.ord_mul`, `Place.mem_toValuationSubring_of_ord_nonneg_alt`, `Place.differentialCoeff_unique`,
`Place.differentialCoeff_smul`, `Place.differentialCoeff_zero`, `Place.evalAt_algebraMap`;
`AlgebraicCurve.differentialCoeff_D_mem` (`Differential/RegularDiffs.lean`, the pin's
`differentialCoeff_D_mem`); `dCoordGenerates_of_isCurveOver`
(`Canonical/DCoordGenerates.lean`); `essFiniteType_of_transcendental_of_finiteDimensional`
(`IsCurveOver/EssFiniteType.lean`).

spec-pin: Theorems/Thm_AlgebraicCurve_Place_readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Place_readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv.lean
spec-pin: Theorems/Thm_AlgebraicCurve_Place_readDifferential_eventuallyEq_div_add_of_ordDifferential.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Place_readDifferential_eventuallyEq_div_add_of_ordDifferential.lean
-/
module

public import FLTForHuman.AlgebraicCurve.Canonical.DCoordGenerates
public import FLTForHuman.AlgebraicCurve.Defs.CanonicalDivisor
public import FLTForHuman.AlgebraicCurve.Defs.ComplexLineIntegral
public import FLTForHuman.AlgebraicCurve.Defs.Divisor
public import FLTForHuman.AlgebraicCurve.Defs.IsCurveOver
public import FLTForHuman.AlgebraicCurve.Defs.PlaceEvaluation
public import FLTForHuman.AlgebraicCurve.Defs.RegularDifferentials
public import FLTForHuman.AlgebraicCurve.Differential.RegularDiffs
public import FLTForHuman.AlgebraicCurve.IsCurveOver.EssFiniteType
public import FLTForHuman.AlgebraicCurve.Place.ChartAnalytic
public import FLTForHuman.AlgebraicCurve.Place.OrdCalculus
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

set_option autoImplicit false

-- The pin's `have` instance bricks trip `linter.style.haveILetI`; this is the work order's
-- documented exception.

noncomputable section

open AlgebraicCurve Filter Set
open scoped Manifold ContDiff Topology

namespace AlgebraicCurve.Place

/-- An element is integral at a place where its evaluation does not vanish. -/
private theorem mem_of_evalAt_ne_zero {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) {f : F} (h : v.evalAt f ≠ 0) : f ∈ v.toValuationSubring := by
  by_contra hf
  exact h (Place.evalAt_of_not_mem v hf)

end AlgebraicCurve.Place

namespace AlgebraicCurve

namespace ReadDifferentialProof

section General

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- An element of order one at a place is a uniformiser there, hence nonzero and integral. -/
private theorem mem_of_ord_eq_one (v : Place K F) {t : F} (h : v.ord t = 1) :
    t ∈ v.toValuationSubring :=
  Place.mem_of_ord_nonneg v (Place.ne_zero_of_ord_eq_one v h) (by rw [h]; exact zero_le_one)

/-- The `D`-form of an element, expressed on the place's coordinate: its coefficient against
`D` of the coordinate function. -/
private theorem D_eq_differentialCoeff_smul (v : Place K F) [v.DCoordGenerates] (x : F) :
    KaehlerDifferential.D K F x =
      v.differentialCoeff (KaehlerDifferential.D K F x) • KaehlerDifferential.D K F v.dCoordFn := by
  rw [← Place.dCoord_eq_D_dCoordFn]
  exact (v.differentialCoeff_smul_dCoord _).symm

/-- The coefficient of `D` of `algebraMap a + π * r` against the coordinate `π`: the Leibniz
rule, with `D π` itself the coordinate form. -/
private theorem differentialCoeff_D_algebraMap_add_mul (v : Place K F) [v.DCoordGenerates]
    [Nontrivial Ω[F⁄K]] (a : K) (r : F) :
    v.differentialCoeff (KaehlerDifferential.D K F (algebraMap K F a + v.dCoordFn * r)) =
      v.dCoordFn * v.differentialCoeff (KaehlerDifferential.D K F r) + r := by
  apply v.differentialCoeff_unique
  rw [map_add, Derivation.map_algebraMap, zero_add, Derivation.leibniz, add_smul, ← smul_smul,
    Place.dCoord_eq_D_dCoordFn, ← D_eq_differentialCoeff_smul v r]

/-- A function integral at a place splits as its value plus a multiple of any uniformiser. -/
private theorem exists_eq_algebraMap_add_mul (v : Place K F) (hv : v.IsRational) {π : F}
    (hπ : v.ord π = 1) {g : F} (hg : g ∈ v.toValuationSubring) :
    ∃ r ∈ v.toValuationSubring, g = algebraMap K F (v.evalAt g) + π * r := by
  have hg' : g - algebraMap K F (v.evalAt g) ∈ v.toValuationSubring :=
    sub_mem hg (v.algebraMap_mem' _)
  by_cases h0 : g - algebraMap K F (v.evalAt g) = 0
  · exact ⟨0, zero_mem _, by rw [mul_zero, add_zero]; exact sub_eq_zero.1 h0⟩
  have hord : 0 < v.ord (g - algebraMap K F (v.evalAt g)) :=
    v.ord_sub_evalAt_pos hv hg h0
  have hπ0 : π ≠ 0 := by
    rintro rfl
    simp at hπ
  have hr0 : π⁻¹ * (g - algebraMap K F (v.evalAt g)) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hπ0) h0
  have hrord : 0 ≤ v.ord (π⁻¹ * (g - algebraMap K F (v.evalAt g))) := by
    rw [v.ord_mul (inv_ne_zero hπ0) h0, v.ord_inv, hπ]
    omega
  refine ⟨π⁻¹ * (g - algebraMap K F (v.evalAt g)),
    Place.mem_of_ord_nonneg v hr0 hrord, ?_⟩
  rw [← mul_assoc, mul_inv_cancel₀ hπ0, one_mul, add_sub_cancel]

end General

section Complex

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

/-- The chart compatibility hypothesis of the pin. -/
private def ChartCompatible (F : Type*) [Field F] [Algebra ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] : Prop :=
  ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
    MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
        (extChartAt 𝓘(ℂ, ℂ) v v) ∧
    meromorphicOrderAt
        (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
        (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ)

/-- Near the image of a place, the inverse chart does not return the place itself. -/
private theorem eventually_ne_nhdsWithin (v : Place ℂ F) :
    ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ, ℂ) v v), (extChartAt 𝓘(ℂ, ℂ) v).symm z ≠ v := by
  have htgt : ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ, ℂ) v v), z ∈ (extChartAt 𝓘(ℂ, ℂ) v).target :=
    eventually_nhdsWithin_of_eventually_nhds (extChartAt_target_mem_nhds (I := 𝓘(ℂ, ℂ)) v)
  filter_upwards [htgt, self_mem_nhdsWithin] with z hz hne
  intro h
  apply hne
  have := (extChartAt 𝓘(ℂ, ℂ) v).right_inv hz
  rw [h] at this
  exact this.symm

/-- The defect of the chart read of `x`: the derivative of the read minus the read of `D x`. -/
private def defect (v : Place ℂ F) (x : F) : ℂ → ℂ := fun z =>
  deriv (v.chartRead x) z - v.readDifferential (KaehlerDifferential.D ℂ F x) z

private theorem defect_apply (v : Place ℂ F) (x : F) (z : ℂ) :
    defect v x z = deriv (v.chartRead x) z -
      v.chartRead (v.differentialCoeff (KaehlerDifferential.D ℂ F x)) z *
        deriv (v.chartRead v.dCoordFn) z := rfl

/-- Where the defect of `g` vanishes, the chart reading of `h • D g` is the product of the
readings: the chain rule, with the coefficient of `h • D g` read as `h` times that of `D g`. -/
private theorem readDifferential_smul_D_eq [IsCurveOver ℂ F] (v : Place ℂ F) [v.DCoordGenerates]
    (h : F) {g : F} {z : ℂ}
    (hh : h ∈ ((extChartAt 𝓘(ℂ, ℂ) v).symm z).toValuationSubring)
    (hc : v.differentialCoeff (KaehlerDifferential.D ℂ F g) ∈
      ((extChartAt 𝓘(ℂ, ℂ) v).symm z).toValuationSubring)
    (hz : defect v g z = 0) :
    v.readDifferential (h • KaehlerDifferential.D ℂ F g) z =
      v.chartRead h z * deriv (v.chartRead g) z := by
  rw [defect_apply, sub_eq_zero] at hz
  rw [Place.readDifferential_apply, v.differentialCoeff_smul, hz]
  simp only [Place.chartRead_apply]
  rw [Place.evalAt_mul _ (Place.isRational_of_isCurveOver _) hh hc, mul_assoc]

variable [IsCurveOver ℂ F] [T2Space (Place ℂ F)]

/-- An element integral at a place is integral at the places near it. -/
private theorem eventually_mem_nhds (v : Place ℂ F) {f : F} (hf : f ∈ v.toValuationSubring) :
    ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) v v),
      f ∈ ((extChartAt 𝓘(ℂ, ℂ) v).symm z).toValuationSubring := by
  by_cases hf0 : f = 0
  · exact Filter.Eventually.of_forall fun z => by rw [hf0]; exact zero_mem _
  have hopen := Place.isOpen_setOf_mem_toValuationSubring (F := F) (f := f) hf0
  have hmem : (extChartAt 𝓘(ℂ, ℂ) v).symm (extChartAt 𝓘(ℂ, ℂ) v v) ∈
      {w : Place ℂ F | f ∈ w.toValuationSubring} := by
    rw [extChartAt_to_inv]
    exact hf
  exact (continuousAt_extChartAt_symm v).preimage_mem_nhds (hopen.mem_nhds hmem)

/-- **Every element is integral off the place itself, near the place**: an element has only
finitely many poles. -/
private theorem eventually_mem_nhdsWithin (v : Place ℂ F) (f : F) :
    ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ, ℂ) v v),
      f ∈ ((extChartAt 𝓘(ℂ, ℂ) v).symm z).toValuationSubring := by
  by_cases hf0 : f = 0
  · exact Filter.Eventually.of_forall fun z => by rw [hf0]; exact zero_mem _
  have hopen : IsOpen {w : Place ℂ F | f ∈ w.toValuationSubring ∨ w = v} := by
    have hfin : {w : Place ℂ F | f ∈ w.toValuationSubring ∨ w = v}ᶜ.Finite :=
      (Place.ConnectedOfCharted.finite_setOf_ord_ne_zero (K := ℂ) hf0).subset fun w hw => by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or] at hw
        exact (Place.ord_neg_of_not_mem w hw.1).ne
    have h := hfin.isClosed.isOpen_compl
    rwa [compl_compl] at h
  have hmem : (extChartAt 𝓘(ℂ, ℂ) v).symm (extChartAt 𝓘(ℂ, ℂ) v v) ∈
      {w : Place ℂ F | f ∈ w.toValuationSubring ∨ w = v} := by
    rw [extChartAt_to_inv]
    exact Or.inr rfl
  have h1 : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) v v),
      f ∈ ((extChartAt 𝓘(ℂ, ℂ) v).symm z).toValuationSubring ∨
        (extChartAt 𝓘(ℂ, ℂ) v).symm z = v :=
    (continuousAt_extChartAt_symm v).preimage_mem_nhds (hopen.mem_nhds hmem)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h1, eventually_ne_nhdsWithin v]
    with z hz hne
  exact hz.resolve_right hne

/-- The chart reading of an integral element is analytic. -/
private theorem analyticAt_chartRead (hF : ChartCompatible F) (v : Place ℂ F) {f : F}
    (hf : f ∈ v.toValuationSubring) :
    AnalyticAt ℂ (v.chartRead f) (extChartAt 𝓘(ℂ, ℂ) v v) :=
  Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF v hf

/-- The coordinate function of a place reads with analytic order one. -/
private theorem analyticOrderAt_chartRead_dCoordFn (hF : ChartCompatible F) (v : Place ℂ F) :
    analyticOrderAt (v.chartRead v.dCoordFn) (extChartAt 𝓘(ℂ, ℂ) v v) = 1 := by
  have han := analyticAt_chartRead hF v (mem_of_ord_eq_one v (Place.ord_dCoordFn v))
  have hord := (hF v.dCoordFn (Place.ne_zero_of_ord_eq_one v (Place.ord_dCoordFn v)) v).2
  rw [Place.ord_dCoordFn] at hord
  change meromorphicOrderAt (v.chartRead v.dCoordFn) _ = _ at hord
  rw [han.meromorphicOrderAt_eq] at hord
  cases h : analyticOrderAt (v.chartRead v.dCoordFn) (extChartAt 𝓘(ℂ, ℂ) v v)
  · rw [h] at hord
    simp at hord
  · rename_i n
    rw [h] at hord
    simp only [ENat.map_natCast] at hord
    have h1 : (n : ℤ) = 1 := by exact_mod_cast hord
    have hn : n = 1 := by exact_mod_cast h1
    rw [hn]
    rfl

variable [Algebra.EssFiniteType ℂ F] [∀ w : Place ℂ F, w.DCoordGenerates]

/-- The defect of an integral element is analytic. -/
private theorem analyticAt_defect (hF : ChartCompatible F) (v : Place ℂ F) {g : F}
    (hg : g ∈ v.toValuationSubring) :
    AnalyticAt ℂ (defect v g) (extChartAt 𝓘(ℂ, ℂ) v v) := by
  have h1 := (analyticAt_chartRead hF v hg).deriv
  have h2 := analyticAt_chartRead hF v (differentialCoeff_D_mem v hg)
  have h3 := (analyticAt_chartRead hF v (mem_of_ord_eq_one v (Place.ord_dCoordFn v))).deriv
  exact h1.sub (h2.mul h3)

/-- The defect satisfies the coordinate chain rule. -/
private theorem defect_eventuallyEq_mul (hF : ChartCompatible F) (v : Place ℂ F) (a : ℂ) {r : F}
    (hr : r ∈ v.toValuationSubring) :
    defect v (algebraMap ℂ F a + v.dCoordFn * r) =ᶠ[𝓝 (extChartAt 𝓘(ℂ, ℂ) v v)]
      fun z => v.chartRead v.dCoordFn z * defect v r z := by
  have hπ := mem_of_ord_eq_one v (Place.ord_dCoordFn v)
  have hcr := differentialCoeff_D_mem v hr
  have eπ := eventually_mem_nhds v hπ
  have er := eventually_mem_nhds v hr
  have ecr := eventually_mem_nhds v hcr
  have hRg : v.chartRead (algebraMap ℂ F a + v.dCoordFn * r) =ᶠ[𝓝 (extChartAt 𝓘(ℂ, ℂ) v v)]
      fun z => a + v.chartRead v.dCoordFn z * v.chartRead r z := by
    filter_upwards [eπ, er] with z hzπ hzr
    simp only [Place.chartRead_apply]
    rw [Place.evalAt_add _ (Place.isRational_of_isCurveOver _) (Place.algebraMap_mem' _ a)
        (mul_mem hzπ hzr),
      Place.evalAt_algebraMap, Place.evalAt_mul _ (Place.isRational_of_isCurveOver _) hzπ hzr]
  have hRc : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) v v),
      v.chartRead (v.differentialCoeff
          (KaehlerDifferential.D ℂ F (algebraMap ℂ F a + v.dCoordFn * r))) z =
        v.chartRead v.dCoordFn z *
            v.chartRead (v.differentialCoeff (KaehlerDifferential.D ℂ F r)) z +
          v.chartRead r z := by
    filter_upwards [eπ, er, ecr] with z hzπ hzr hzc
    simp only [Place.chartRead_apply]
    rw [differentialCoeff_D_algebraMap_add_mul,
      Place.evalAt_add _ (Place.isRational_of_isCurveOver _) (mul_mem hzπ hzc) hzr,
      Place.evalAt_mul _ (Place.isRational_of_isCurveOver _) hzπ hzc]
  have aπ := (analyticAt_chartRead hF v hπ).eventually_analyticAt
  have ar := (analyticAt_chartRead hF v hr).eventually_analyticAt
  have hderiv : deriv (v.chartRead (algebraMap ℂ F a + v.dCoordFn * r))
      =ᶠ[𝓝 (extChartAt 𝓘(ℂ, ℂ) v v)] fun z =>
        deriv (v.chartRead v.dCoordFn) z * v.chartRead r z +
          v.chartRead v.dCoordFn z * deriv (v.chartRead r) z := by
    filter_upwards [hRg.deriv, aπ, ar] with z hz hzπ hzr
    rw [hz]
    exact ((hzπ.differentiableAt.hasDerivAt.mul hzr.differentiableAt.hasDerivAt).const_add
      a).deriv
  filter_upwards [hderiv, hRc] with z h1 h2
  simp only [defect_apply]
  rw [h1, h2]
  ring

/-- The defect of an integral element is divisible, as an analytic function, by any power of the
coordinate reading. -/
private theorem defect_eventuallyEq_pow_mul (hF : ChartCompatible F) (v : Place ℂ F) (N : ℕ)
    {g : F} (hg : g ∈ v.toValuationSubring) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      defect v g =ᶠ[𝓝 (extChartAt 𝓘(ℂ, ℂ) v v)]
        fun z => v.chartRead v.dCoordFn z ^ N * E z := by
  induction N generalizing g with
  | zero =>
    refine ⟨defect v g, analyticAt_defect hF v hg, Filter.Eventually.of_forall fun z => ?_⟩
    simp only [pow_zero, one_mul]
  | succ N ih =>
    obtain ⟨r, hr, hgr⟩ :=
      exists_eq_algebraMap_add_mul v (Place.isRational_of_isCurveOver v) (Place.ord_dCoordFn v) hg
    obtain ⟨E, hE, hΔr⟩ := ih hr
    refine ⟨E, hE, ?_⟩
    have hstep := defect_eventuallyEq_mul hF v (v.evalAt g) hr
    rw [← hgr] at hstep
    filter_upwards [hstep, hΔr] with z h1 h2
    rw [h1, h2, pow_succ]
    ring

/-- The defect of an integral element vanishes identically: being analytic, vanishing to
infinite order forces it to be zero. -/
private theorem defect_eventuallyEq_zero (hF : ChartCompatible F) (v : Place ℂ F) {g : F}
    (hg : g ∈ v.toValuationSubring) :
    ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) v v), defect v g z = 0 := by
  have hΔ := analyticAt_defect hF v hg
  apply analyticOrderAt_eq_top.1
  rw [ENat.eq_top_iff_forall_ge]
  intro N
  obtain ⟨E, hE, hΔE⟩ := defect_eventuallyEq_pow_mul hF v N hg
  obtain ⟨u, hu, -, hπu⟩ :=
    ((analyticAt_chartRead hF v (mem_of_ord_eq_one v (Place.ord_dCoordFn v))).analyticOrderAt_eq_natCast).1
      (analyticOrderAt_chartRead_dCoordFn hF v)
  refine (natCast_le_analyticOrderAt hΔ).2 ⟨fun z => u z ^ N * E z, (hu.pow N).mul hE, ?_⟩
  filter_upwards [hΔE, hπu] with z h1 h2
  rw [h1, h2]
  simp only [pow_one, smul_eq_mul]
  rw [mul_pow]
  ring

end Complex

end ReadDifferentialProof

end AlgebraicCurve

open AlgebraicCurve.ReadDifferentialProof in

/-- **The chart reading of `h • D g` is the reading of `h` times the derivative of the reading
of `g`.**  The pin's proof: the defect (the derivative of the reading of `x` minus the reading
of `D x`) is analytic and divisible by every power of the coordinate reading, hence vanishes,
and the coefficient of `h • D g` is `h` times that of `D g`.  The identity holds on a
punctured neighbourhood, and on a full neighbourhood when `h` is integral too. -/
theorem AlgebraicCurve.Place.readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (v : Place ℂ F) {g : F} (hg : g ∈ v.toValuationSubring) (h : F) :
    (∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ, ℂ) v v),
        v.readDifferential (h • KaehlerDifferential.D ℂ F g) z =
          v.chartRead h z * deriv (v.chartRead g) z) ∧
    (h ∈ v.toValuationSubring → ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) v v),
        v.readDifferential (h • KaehlerDifferential.D ℂ F g) z =
          v.chartRead h z * deriv (v.chartRead g) z) := by
  obtain ⟨x, htr, hfd⟩ := hfg
  have : Algebra.EssFiniteType ℂ F :=
    essFiniteType_of_transcendental_of_finiteDimensional htr hfd
  have hDC : ∀ w : Place ℂ F, w.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have hF' : ChartCompatible F := hF
  have hzero := defect_eventuallyEq_zero hF' v hg
  have hc := eventually_mem_nhds v (differentialCoeff_D_mem v hg)
  refine ⟨?_, fun hh => ?_⟩
  · filter_upwards [eventually_mem_nhdsWithin v h,
      eventually_nhdsWithin_of_eventually_nhds hc,
      eventually_nhdsWithin_of_eventually_nhds hzero] with z h1 h2 h3
    exact readDifferential_smul_D_eq v h h1 h2 h3
  · filter_upwards [eventually_mem_nhds v hh, hc, hzero] with z h1 h2 h3
    exact readDifferential_smul_D_eq v h h1 h2 h3

/-- The chart reading of a differential at a place, near a place where the form is of order at
worst `-1`: it is `c / (z - z₀)` plus an analytic function, where `c` is the residue
coefficient read at the place. -/
theorem AlgebraicCurve.Place.readDifferential_eventuallyEq_div_add_of_ordDifferential
    (F : Type*) [Field F] [Algebra ℂ F]
    [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (v : Place ℂ F) (θ : Ω[F⁄ℂ]) (hθ : -1 ≤ v.ordDifferential θ) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ, ℂ) v v),
        v.readDifferential θ z =
          Place.evalAt v (v.dCoordFn * v.differentialCoeff θ) / (z - extChartAt 𝓘(ℂ, ℂ) v v) +
            G z := by
  have : v.DCoordGenerates := dCoordGenerates_of_isCurveOver (K := ℂ) (F := F) v
  have hrat : v.IsRational := Place.isRational_of_isCurveOver v
  have hπ1 : v.ord v.dCoordFn = 1 := v.ord_dCoordFn
  have hπ0 : v.dCoordFn ≠ 0 := by
    intro h0
    rw [h0, Place.ord_zero] at hπ1
    exact zero_ne_one hπ1
  have hπmem : v.dCoordFn ∈ v.toValuationSubring :=
    v.mem_toValuationSubring_of_ord_nonneg_alt hπ0 (by rw [hπ1]; exact zero_le_one)
  have hcentre : ∀ f : F, v.chartRead f (extChartAt 𝓘(ℂ, ℂ) v v) = v.evalAt f := by
    intro f
    show Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm (extChartAt 𝓘(ℂ, ℂ) v v)) f = _
    rw [(extChartAt 𝓘(ℂ, ℂ) v).left_inv (mem_extChartAt_source v)]
  by_cases hh0 : v.differentialCoeff θ = 0
  · refine ⟨0, analyticAt_const, Filter.Eventually.of_forall fun z => ?_⟩
    rw [hh0, mul_zero, Place.evalAt_zero, zero_div, zero_add, Pi.zero_apply,
      Place.readDifferential_apply, hh0]
    show Place.evalAt _ (0 : F) * _ = 0
    rw [Place.evalAt_zero, zero_mul]
  set z₀ : ℂ := extChartAt 𝓘(ℂ, ℂ) v v with hz₀
  set π : F := v.dCoordFn with hπ
  set h : F := v.differentialCoeff θ with hh
  set u : F := π * h with hu
  have hordh : -1 ≤ v.ord h := hθ
  have hu0 : u ≠ 0 := mul_ne_zero hπ0 hh0
  have hordu : 0 ≤ v.ord u := by
    rw [hu, v.ord_mul hπ0 hh0, hπ1]; omega
  have humem : u ∈ v.toValuationSubring := v.mem_toValuationSubring_of_ord_nonneg_alt hu0 hordu
  have hRπa : AnalyticAt ℂ (v.chartRead π) z₀ :=
    Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF v hπmem
  have hRua : AnalyticAt ℂ (v.chartRead u) z₀ :=
    Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF v humem
  obtain ⟨q, hqa, hq0, hπev⟩ :
      ∃ q : ℂ → ℂ, AnalyticAt ℂ q z₀ ∧ q z₀ ≠ 0 ∧
        ∀ᶠ z in 𝓝[≠] z₀, v.chartRead π z = (z - z₀) ^ (1 : ℤ) • q z := by
    have h1 := (hF π hπ0 v).2
    rw [hπ1] at h1
    exact (meromorphicOrderAt_eq_int_iff (hF π hπ0 v).1).1 h1
  obtain ⟨g, hga, hg0, hhev⟩ :
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ g z₀ ≠ 0 ∧
        ∀ᶠ z in 𝓝[≠] z₀, v.chartRead h z = (z - z₀) ^ (v.ord h) • g z :=
    (meromorphicOrderAt_eq_int_iff (hF h hh0 v).1).1 (hF h hh0 v).2
  have hqne : ∀ᶠ z in 𝓝 z₀, q z ≠ 0 := hqa.continuousAt.eventually_ne hq0
  have hgne : ∀ᶠ z in 𝓝 z₀, g z ≠ 0 := hga.continuousAt.eventually_ne hg0
  have hπne : ∀ᶠ z in 𝓝[≠] z₀, v.chartRead π z ≠ 0 := by
    filter_upwards [hπev, hqne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with z hz hq hzz
    rw [hz, zpow_one, smul_eq_mul]
    exact mul_ne_zero (sub_ne_zero.2 hzz) hq
  have hhne : ∀ᶠ z in 𝓝[≠] z₀, v.chartRead h z ≠ 0 := by
    filter_upwards [hhev, hgne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with z hz hg hzz
    rw [hz, smul_eq_mul]
    exact mul_ne_zero (zpow_ne_zero _ (sub_ne_zero.2 hzz)) hg
  have hdiv : ∀ᶠ z in 𝓝[≠] z₀, v.chartRead h z = v.chartRead u z / v.chartRead π z := by
    filter_upwards [hπne, hhne] with z hπz hhz
    set P := (extChartAt 𝓘(ℂ, ℂ) v).symm z with hP
    have hratP : P.IsRational := Place.isRational_of_isCurveOver P
    have hπz' : P.evalAt π ≠ 0 := hπz
    have hhz' : P.evalAt h ≠ 0 := hhz
    have hπP : π ∈ P.toValuationSubring := Place.mem_of_evalAt_ne_zero P hπz'
    have hhP : h ∈ P.toValuationSubring := Place.mem_of_evalAt_ne_zero P hhz'
    have hmul : P.evalAt u = P.evalAt π * P.evalAt h := P.evalAt_mul_of_mem hratP hπP hhP
    show P.evalAt h = P.evalAt u / P.evalAt π
    rw [hmul]
    field_simp
  have hπz₀ : v.chartRead π z₀ = 0 := by
    have hlim : Tendsto (v.chartRead π) (𝓝[≠] z₀) (𝓝 0) := by
      have h1 : Tendsto (fun z => (z - z₀) * q z) (𝓝[≠] z₀) (𝓝 0) := by
        have : Tendsto (fun z => (z - z₀) * q z) (𝓝 z₀) (𝓝 ((z₀ - z₀) * q z₀)) :=
          ((continuous_id.sub continuous_const).continuousAt.mul hqa.continuousAt).tendsto
        rw [sub_self, zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [hπev] with z hz
      rw [hz, zpow_one, smul_eq_mul]
    exact tendsto_nhds_unique (hRπa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim
  have hπfull : ∀ᶠ z in 𝓝 z₀, v.chartRead π z = (z - z₀) * q z := by
    rw [eventually_nhdsWithin_iff] at hπev
    filter_upwards [hπev] with z hz
    by_cases hzz : z = z₀
    · rw [hzz, hπz₀, sub_self, zero_mul]
    · rw [hz hzz, zpow_one, smul_eq_mul]
  have hqa' : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ q z := hqa.eventually_analyticAt
  have hderiv : ∀ᶠ z in 𝓝 z₀, deriv (v.chartRead π) z = q z + (z - z₀) * deriv q z := by
    filter_upwards [hπfull.eventually_nhds, hqa'] with z hz hqz
    have hz' : v.chartRead π =ᶠ[𝓝 z] fun y => (y - z₀) * q y := hz
    rw [hz'.deriv_eq]
    have hd : HasDerivAt (fun y => (y - z₀) * q y) (1 * q z + (z - z₀) * deriv q z) z :=
      ((hasDerivAt_id z).sub_const z₀).mul hqz.differentiableAt.hasDerivAt
    rw [hd.deriv, one_mul]
  have hc : v.chartRead u z₀ = v.evalAt u := hcentre u
  set G : ℂ → ℂ := fun z => dslope (v.chartRead u) z₀ z + v.chartRead u z * deriv q z / q z
    with hG
  have hGa : AnalyticAt ℂ G z₀ := by
    have hdsl : AnalyticAt ℂ (dslope (v.chartRead u) z₀) z₀ := by
      obtain ⟨p, hp⟩ := hRua
      exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
    exact hdsl.add ((hRua.mul hqa.deriv).div hqa hq0)
  refine ⟨G, hGa, ?_⟩
  filter_upwards [hdiv, hπfull.filter_mono nhdsWithin_le_nhds,
    hderiv.filter_mono nhdsWithin_le_nhds, hqne.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hdz hπz hdπz hqz hzz
  have hzz' : z - z₀ ≠ 0 := sub_ne_zero.2 hzz
  rw [Place.readDifferential_apply, hdz, hπz, hdπz, ← hc]
  simp only [hG, dslope_of_ne _ hzz, slope_def_field]
  field_simp
  ring

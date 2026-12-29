module

public import Reserve.RiemannSurface.PlanarSchwarzKoebe
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

open scoped Topology ComplexConjugate
open Filter Complex Metric Set

noncomputable section

namespace RiemannSurface.PlanarSchwarz

/-! ## 1. Gronwall `b₁` interface (discharged by `GronwallArea.lean`) -/

/-- Exterior Gronwall `b₁` bound: if `q : ball 0 1 → ℂ` is holomorphic and nonvanishing with
`q 0 = 1` and `z ↦ z * q (z^2)` injective on `ball 0 1`, then `‖deriv q 0‖ ≤ 1`. -/
def GronwallB1Bound : Prop :=
  ∀ {q : ℂ → ℂ}, DifferentiableOn ℂ q (ball 0 1) →
    (∀ z ∈ ball 0 1, q z ≠ 0) → q 0 = 1 →
    InjOn (fun z => z * q (z ^ 2)) (ball 0 1) →
    ‖deriv q 0‖ ≤ 1

/-! ## 2. General `n`-th root holomorphy & univalent nonvanishing derivative -/

private lemma geom_sum_factor (x y : ℂ) (m : ℕ) :
    (x - y) * (∑ k ∈ Finset.range m, x ^ k * y ^ (m - 1 - k)) = x ^ m - y ^ m := by
  rw [mul_comm]
  exact geom_sum₂_mul x y m

/-- A continuous `m`-th root (`m ≥ 1`) of a nonvanishing holomorphic function on an open set is
holomorphic. -/
theorem differentiableOn_of_pow_eq {U : Set ℂ} (hU : IsOpen U) {m : ℕ} (hm : 1 ≤ m)
    {h f : ℂ → ℂ} (hh_cont : ContinuousOn h U) (hf : DifferentiableOn ℂ f U)
    (hpow : ∀ z ∈ U, h z ^ m = f z) (hf0 : ∀ z ∈ U, f z ≠ 0) :
    DifferentiableOn ℂ h U := by
  intro z₀ hz₀
  have hU_nhds : U ∈ 𝓝 z₀ := hU.mem_nhds hz₀
  have hh0_ne : h z₀ ≠ 0 := by
    intro h0
    apply hf0 z₀ hz₀
    rw [← hpow z₀ hz₀, h0, zero_pow (by omega)]
  have hf_at : HasDerivAt f (deriv f z₀) z₀ :=
    ((hf z₀ hz₀).differentiableAt hU_nhds).hasDerivAt
  have hh_at : ContinuousAt h z₀ := hh_cont.continuousAt hU_nhds
  let denom : ℂ → ℂ := fun z => ∑ k ∈ Finset.range m, h z ^ k * h z₀ ^ (m - 1 - k)
  have hden0 : denom z₀ = (m : ℂ) * h z₀ ^ (m - 1) := by
    dsimp [denom]
    have hconst : ∀ k ∈ Finset.range m, h z₀ ^ k * h z₀ ^ (m - 1 - k) = h z₀ ^ (m - 1) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [← pow_add, show k + (m - 1 - k) = m - 1 by omega]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hden0_ne : denom z₀ ≠ 0 := by
    rw [hden0]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hh0_ne)
  have hden_tend : Tendsto denom (𝓝[≠] z₀) (𝓝 (denom z₀)) := by
    have hcont : Tendsto denom (𝓝 z₀) (𝓝 (denom z₀)) := by
      have hsum := tendsto_finsetSum (Finset.range m)
        (f := fun k z => h z ^ k * h z₀ ^ (m - 1 - k))
        (x := 𝓝 z₀) (a := fun k => h z₀ ^ k * h z₀ ^ (m - 1 - k))
        (fun k _ => ((hh_at.pow k).mul continuousAt_const).tendsto)
      simpa [denom, Finset.sum_apply] using hsum
    exact hcont.mono_left (nhdsWithin_le_nhds (s := {z₀}ᶜ))
  have hf_slope : Tendsto (slope f z₀) (𝓝[≠] z₀) (𝓝 (deriv f z₀)) :=
    hasDerivAt_iff_tendsto_slope.mp hf_at
  have hdiv_tend : Tendsto (fun z => slope f z₀ z / denom z)
      (𝓝[≠] z₀) (𝓝 (deriv f z₀ / denom z₀)) :=
    hf_slope.div hden_tend hden0_ne
  have hslope_eq : slope h z₀ =ᶠ[𝓝[≠] z₀] (fun z => slope f z₀ z / denom z) := by
    have hU_punct : U ∈ 𝓝[≠] z₀ := mem_nhdsWithin_of_mem_nhds hU_nhds
    have hden_nz : ∀ᶠ z in 𝓝[≠] z₀, denom z ≠ 0 := hden_tend.eventually_ne hden0_ne
    filter_upwards [hU_punct, hden_nz, self_mem_nhdsWithin] with z hzU hden_ne hzne
    have hzc : z ≠ z₀ := by simpa using hzne
    simp only [slope, vsub_eq_sub, smul_eq_mul]
    have hfac : (h z - h z₀) * denom z = f z - f z₀ := by
      rw [geom_sum_factor (h z) (h z₀) m, hpow z hzU, hpow z₀ hz₀]
    rw [← hfac]
    have hsub_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hzc
    field_simp [hsub_ne, hden_ne]
  have hh_deriv : HasDerivAt h (deriv f z₀ / denom z₀) z₀ :=
    hasDerivAt_iff_tendsto_slope.mpr (hdiv_tend.congr' hslope_eq.symm)
  exact hh_deriv.differentiableAt.differentiableWithinAt

/-! ## 3. Bieberbach `‖h''(0)‖ ≤ 4` from `GronwallB1Bound` -/

private lemma differentiableOn_dslope_of_injOn {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h (ball 0 1)) (h0 : h 0 = 0) (hderiv : deriv h 0 = 1)
    (hinj : InjOn h (ball 0 1)) :
    DifferentiableOn ℂ (dslope h 0) (ball 0 1) ∧ ∀ z ∈ ball 0 1, dslope h 0 z ≠ 0 := by
  have hdslope : DifferentiableOn ℂ (dslope h 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hd
  refine ⟨hdslope, fun z hz => ?_⟩
  by_cases hz0 : z = 0
  · subst hz0; simp [dslope_same, hderiv]
  · rw [dslope_of_ne h hz0, slope_def_module, h0, sub_zero, sub_zero, smul_eq_mul]
    intro hdiv
    have hhz : h z = 0 := (mul_eq_zero.mp hdiv).resolve_left (inv_ne_zero hz0)
    exact hz0 (hinj hz (mem_ball_self zero_lt_one) (hhz.trans h0.symm))

/-- From `GronwallB1Bound`, every univalent `h : ball 0 1 → ℂ` with `h 0 = 0`, `deriv h 0 = 1`
satisfies `‖deriv (deriv h) 0‖ ≤ 4` (`|a₂| ≤ 2`). -/
theorem norm_deriv_deriv_le_four_of_gronwall (hgron : GronwallB1Bound) {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h (ball 0 1)) (h0 : h 0 = 0) (hderiv : deriv h 0 = 1)
    (hinj : InjOn h (ball 0 1)) :
    ‖deriv (deriv h) 0‖ ≤ 4 := by
  obtain ⟨hf_diff, hf_nz⟩ := differentiableOn_dslope_of_injOn hd h0 hderiv hinj
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) := by
    have : ContractibleSpace (ball (0 : ℂ) 1) := contractibleSpace_ball zero_lt_one
    change SimplyConnectedSpace (ball (0 : ℂ) 1)
    infer_instance
  obtain ⟨q₀, hq₀_cont, hq₀_sq⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_ball
    hf_diff.continuousOn (by
      rintro ⟨z, hz, hz0⟩
      exact hf_nz z hz hz0) (by norm_num : (2 : ℕ) ≠ 0)
  have hq₀_sq' : ∀ z ∈ ball 0 1, q₀ z ^ 2 = dslope h 0 z := fun z _ => by simpa using hq₀_sq z
  have hq₀_diff : DifferentiableOn ℂ q₀ (ball 0 1) :=
    differentiableOn_of_sq_eq isOpen_ball hq₀_cont hf_diff hq₀_sq' hf_nz
  have hq₀_0_sq : q₀ 0 ^ 2 = 1 := by
    rw [hq₀_sq' 0 (mem_ball_self zero_lt_one), dslope_same, hderiv]
  let c : ℂ := q₀ 0
  have hc_sq : c ^ 2 = 1 := hq₀_0_sq
  let q : ℂ → ℂ := fun z => c * q₀ z
  have hq_diff : DifferentiableOn ℂ q (ball 0 1) := hq₀_diff.const_mul c
  have hq_sq : ∀ z ∈ ball 0 1, q z ^ 2 = dslope h 0 z := by
    intro z hz
    dsimp [q]
    rw [mul_pow, hc_sq, one_mul, hq₀_sq' z hz]
  have hq_nz : ∀ z ∈ ball 0 1, q z ≠ 0 := by
    intro z hz hqz
    apply hf_nz z hz
    rw [← hq_sq z hz, hqz, zero_pow two_ne_zero]
  have hq_one : q 0 = 1 := by
    dsimp [q, c]
    rw [← sq, hc_sq]
  have hodd_inj : InjOn (fun z => z * q (z ^ 2)) (ball 0 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hz₁_sq : z₁ ^ 2 ∈ ball 0 1 := by
      rw [mem_ball, dist_zero_right] at hz₁ ⊢
      rw [norm_pow]; nlinarith [norm_nonneg z₁]
    have hz₂_sq : z₂ ^ 2 ∈ ball 0 1 := by
      rw [mem_ball, dist_zero_right] at hz₂ ⊢
      rw [norm_pow]; nlinarith [norm_nonneg z₂]
    have hsq_eq : (z₁ * q (z₁ ^ 2)) ^ 2 = (z₂ * q (z₂ ^ 2)) ^ 2 := by
      simpa using congrArg (fun w : ℂ => w ^ 2) heq
    have h1 : (z₁ * q (z₁ ^ 2)) ^ 2 = h (z₁ ^ 2) := by
      rw [mul_pow, hq_sq (z₁ ^ 2) hz₁_sq]
      by_cases h0z : z₁ ^ 2 = 0
      · simp [h0z, h0]
      · rw [dslope_of_ne h h0z, slope_def_module, h0, sub_zero, sub_zero, smul_eq_mul]
        have hz1 : z₁ ≠ 0 := by
          intro hz; exact h0z (by rw [hz]; norm_num)
        field_simp [hz1]
    have h2 : (z₂ * q (z₂ ^ 2)) ^ 2 = h (z₂ ^ 2) := by
      rw [mul_pow, hq_sq (z₂ ^ 2) hz₂_sq]
      by_cases h0z : z₂ ^ 2 = 0
      · simp [h0z, h0]
      · rw [dslope_of_ne h h0z, slope_def_module, h0, sub_zero, sub_zero, smul_eq_mul]
        have hz2 : z₂ ≠ 0 := by
          intro hz; exact h0z (by rw [hz]; norm_num)
        field_simp [hz2]
    rw [h1, h2] at hsq_eq
    have hzsq_eq : z₁ ^ 2 = z₂ ^ 2 := hinj hz₁_sq hz₂_sq hsq_eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hzsq_eq with rfl | rfl
    · rfl
    · have heq' : (-z₂) * q (z₂ ^ 2) = z₂ * q (z₂ ^ 2) := by simpa [neg_sq] using heq
      have h2zq : 2 * (z₂ * q (z₂ ^ 2)) = 0 := by
        calc 2 * (z₂ * q (z₂ ^ 2)) = z₂ * q (z₂ ^ 2) - (-z₂) * q (z₂ ^ 2) := by ring
          _ = 0 := by rw [heq', sub_self]
      have hzq0 : z₂ * q (z₂ ^ 2) = 0 := (mul_eq_zero.mp h2zq).resolve_left two_ne_zero
      have hz₂0 : z₂ = 0 := (mul_eq_zero.mp hzq0).resolve_right (hq_nz (z₂ ^ 2) hz₂_sq)
      simp [hz₂0]
  have hb1_le : ‖deriv q 0‖ ≤ 1 := hgron hq_diff hq_nz hq_one hodd_inj
  have hball_nhds : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
  have h_eq_ev : h =ᶠ[𝓝 0] (fun z => z * q z ^ 2) := by
    filter_upwards [hball_nhds] with z hz
    rw [hq_sq z hz]
    by_cases hz0 : z = 0
    · simp [hz0, h0]
    · rw [dslope_of_ne h hz0, slope_def_module, h0, sub_zero, sub_zero, smul_eq_mul]
      field_simp [hz0]
  have hq_ana : AnalyticAt ℂ q 0 := hq_diff.analyticAt hball_nhds
  have h_deriv_ev : deriv h =ᶠ[𝓝 0] deriv (fun z => z * q z ^ 2) := by
    filter_upwards [h_eq_ev.eventuallyEq_nhds] with z hz
    exact hz.deriv_eq
  have hderiv_formula :
      deriv (fun z => z * q z ^ 2) =ᶠ[𝓝 0] (fun z => q z ^ 2 + 2 * z * q z * deriv q z) := by
    filter_upwards [hq_ana.eventually_analyticAt] with z hqz
    have hq_at : HasDerivAt q (deriv q z) z := hqz.differentiableAt.hasDerivAt
    have hpow : HasDerivAt (fun w => q w ^ 2) (2 * q z * deriv q z) z := by
      have h := hq_at.pow 2
      convert h using 1
      ring
    have hmul : HasDerivAt (fun w => w * q w ^ 2) (1 * q z ^ 2 + z * (2 * q z * deriv q z)) z :=
      (hasDerivAt_id z).mul hpow
    rw [hmul.deriv]
    ring
  have hderiv_rhs : HasDerivAt (fun z => q z ^ 2 + 2 * z * q z * deriv q z) (4 * deriv q 0) 0 := by
    have hq0 : HasDerivAt q (deriv q 0) 0 := hq_ana.differentiableAt.hasDerivAt
    have hq2 : HasDerivAt (fun z => q z ^ 2) (2 * q 0 * deriv q 0) 0 := by
      have h := hq0.pow 2
      convert h using 1
      ring
    have hdq0 : AnalyticAt ℂ (deriv q) 0 := hq_ana.deriv
    have hprod : HasDerivAt (fun z => 2 * z * q z * deriv q z)
        (2 * (q 0 * deriv q 0)) 0 := by
      have h1 : HasDerivAt (fun z : ℂ => 2 * z) 2 0 := by
        simpa using (hasDerivAt_id 0).const_mul (2 : ℂ)
      have h2 : HasDerivAt (fun z => q z * deriv q z)
          (deriv (fun z => q z * deriv q z) 0) 0 :=
        (hq_ana.mul hdq0).differentiableAt.hasDerivAt
      have hmul := h1.mul h2
      convert hmul using 1
      · funext z; simp [Pi.mul_apply]; ring
      · ring
    have hsum := hq2.add hprod
    convert hsum using 1
    simp [hq_one]; ring
  have hddh : deriv (deriv h) 0 = 4 * deriv q 0 := by
    have h1 : deriv h =ᶠ[𝓝 0] (fun z => q z ^ 2 + 2 * z * q z * deriv q z) :=
      h_deriv_ev.trans hderiv_formula
    rw [h1.deriv_eq, hderiv_rhs.deriv]
  rw [hddh, norm_mul, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]
  linarith

/-! ## 4. Koebe transform and growth theorem `‖h z‖ ≤ ‖z‖ / (1 - ‖z‖)^2` -/

/-- The Koebe transform of `h` at `a ∈ ball 0 1`:
`koebeTransform h a w = (h (unitDiskAut (-a) w) - h a) / ((1 - ‖a‖^2) * deriv h a)`. -/
def koebeTransform (h : ℂ → ℂ) (a w : ℂ) : ℂ :=
  (h (unitDiskAut (-a) w) - h a) / (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * deriv h a)

lemma koebeTransform_props {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1))
    (hinj : InjOn h (ball 0 1)) {a : ℂ} (ha : a ∈ ball 0 1) (hda : deriv h a ≠ 0) :
    DifferentiableOn ℂ (koebeTransform h a) (ball 0 1) ∧
      InjOn (koebeTransform h a) (ball 0 1) ∧
      koebeTransform h a 0 = 0 ∧
      deriv (koebeTransform h a) 0 = 1 ∧
      deriv (deriv (koebeTransform h a)) 0 =
        ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * deriv (deriv h) a / deriv h a - 2 * conj a := by
  have ha_norm : ‖a‖ < 1 := by simpa [mem_ball, dist_zero_right] using ha
  have hna_norm : ‖-a‖ < 1 := by simpa using ha_norm
  have h1ma_ne : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; nlinarith [norm_nonneg a]
  let C : ℂ := ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * deriv h a
  have hC_ne : C ≠ 0 := mul_ne_zero h1ma_ne hda
  have hφ_maps : MapsTo (unitDiskAut (-a)) (ball 0 1) (ball 0 1) :=
    unitDiskAut_mapsTo_ball hna_norm
  have hφ_diff : DifferentiableOn ℂ (unitDiskAut (-a)) (ball 0 1) :=
    differentiableOn_unitDiskAut hna_norm
  have hφ_inj : InjOn (unitDiskAut (-a)) (ball 0 1) := unitDiskAut_injOn hna_norm
  have h_diff : DifferentiableOn ℂ (koebeTransform h a) (ball 0 1) :=
    ((hd.comp hφ_diff hφ_maps).sub_const (h a)).div_const C
  have h_inj : InjOn (koebeTransform h a) (ball 0 1) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 := (div_left_inj' hC_ne).mp heq
    have h2 := sub_left_inj.mp h1
    exact hφ_inj hw₁ hw₂ (hinj (hφ_maps hw₁) (hφ_maps hw₂) h2)
  have h_0 : koebeTransform h a 0 = 0 := by
    simp [koebeTransform, unitDiskAut_zero]
  have hball_nhds : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
  have h_ana_a : AnalyticAt ℂ h a := hd.analyticAt (isOpen_ball.mem_nhds ha)
  have hφ_ana : AnalyticAt ℂ (unitDiskAut (-a)) 0 :=
    hφ_diff.analyticAt hball_nhds
  have hφ0 : unitDiskAut (-a) 0 = a := by simp
  have hd_φ0 : deriv (unitDiskAut (-a)) 0 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [deriv_unitDiskAut_zero hna_norm, norm_neg]
  have hd_comp0 : HasDerivAt (fun w => h (unitDiskAut (-a) w)) C 0 := by
    have h1 : HasDerivAt h (deriv h a) (unitDiskAut (-a) 0) := by
      rw [hφ0]; exact h_ana_a.differentiableAt.hasDerivAt
    have h2 : HasDerivAt (unitDiskAut (-a)) ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) 0 := by
      rw [← hd_φ0]; exact hφ_ana.differentiableAt.hasDerivAt
    simpa [C, mul_comm, Function.comp_def] using h1.comp 0 h2
  have hd_koebe0 : HasDerivAt (koebeTransform h a) 1 0 := by
    have h1 := (hd_comp0.sub_const (h a)).div_const C
    rwa [div_self hC_ne] at h1
  have hderiv_ev : deriv (koebeTransform h a) =ᶠ[𝓝 0]
      (fun w => deriv h (unitDiskAut (-a) w) * deriv (unitDiskAut (-a)) w / C) := by
    have hmem : ball (0 : ℂ) 1 ∈ 𝓝 (unitDiskAut (-a) 0) := by
      rw [hφ0]
      exact isOpen_ball.mem_nhds ha
    filter_upwards [hφ_ana.eventually_analyticAt,
      hφ_ana.continuousAt.preimage_mem_nhds hmem] with w hw_φ hw_ball
    have h1 : HasDerivAt h (deriv h (unitDiskAut (-a) w)) (unitDiskAut (-a) w) :=
      (hd.analyticAt (isOpen_ball.mem_nhds hw_ball)).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (unitDiskAut (-a)) (deriv (unitDiskAut (-a)) w) w :=
      hw_φ.differentiableAt.hasDerivAt
    have h3 : HasDerivAt (koebeTransform h a)
        (deriv h (unitDiskAut (-a) w) * deriv (unitDiskAut (-a)) w / C) w :=
      ((h1.comp w h2).sub_const (h a)).div_const C
    exact h3.deriv
  have hφ'_ev : deriv (unitDiskAut (-a)) =ᶠ[𝓝 0]
      (fun w => ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 + conj a * w) ^ 2) := by
    have hlt1 : ∀ᶠ w in 𝓝 (0 : ℂ), ‖w‖ < 1 := by
      have hball : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) :=
        Metric.isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) zero_lt_one)
      filter_upwards [hball] with w hw
      simpa [mem_ball, dist_zero_right] using hw
    filter_upwards [hlt1] with w hw
    have hd_w := (hasDerivAt_unitDiskAut hna_norm hw).deriv
    simpa [map_neg, norm_neg, neg_mul, sub_neg_eq_add] using hd_w
  have hφ''_at : HasDerivAt (deriv (unitDiskAut (-a)))
      (-2 * conj a * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)) 0 := by
    have hden_at : HasDerivAt (fun w : ℂ => (1 + conj a * w) ^ 2) (2 * conj a) 0 := by
      have hlin : HasDerivAt (fun w : ℂ => 1 + conj a * w) (conj a) 0 := by
        have hsum := (hasDerivAt_const 0 (1 : ℂ)).add ((hasDerivAt_id 0).const_mul (conj a))
        convert hsum using 1
        · funext w; rfl
        · ring
      have hpow := hlin.pow 2
      convert hpow using 1
      ring
    have hq := (hasDerivAt_const 0 ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)).div hden_at (by norm_num)
    have hq' : HasDerivAt (fun w => ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 + conj a * w) ^ 2)
        (-2 * conj a * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)) 0 := by
      convert hq using 1; ring
    exact hq'.congr_of_eventuallyEq hφ'_ev
  have hdh_comp_at : HasDerivAt (fun w => deriv h (unitDiskAut (-a) w))
      (deriv (deriv h) a * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)) 0 := by
    have h1 : HasDerivAt (deriv h) (deriv (deriv h) a) (unitDiskAut (-a) 0) := by
      rw [hφ0]; exact h_ana_a.deriv.differentiableAt.hasDerivAt
    have h2 : HasDerivAt (unitDiskAut (-a)) ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) 0 := by
      rw [← hd_φ0]; exact hφ_ana.differentiableAt.hasDerivAt
    exact h1.comp 0 h2
  have hmul_at : HasDerivAt (fun w => deriv h (unitDiskAut (-a) w) * deriv (unitDiskAut (-a)) w)
      (deriv (deriv h) a * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) +
        deriv h a * (-2 * conj a * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ))) 0 := by
    have h2 := hdh_comp_at.mul hφ''_at
    convert h2 using 1
    simp [hφ0, hd_φ0]
  have hdd_koebe : deriv (deriv (koebeTransform h a)) 0 =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * deriv (deriv h) a / deriv h a - 2 * conj a := by
    rw [hderiv_ev.deriv_eq, (hmul_at.div_const C).deriv]
    dsimp [C]
    field_simp [h1ma_ne, hda]
    ring
  exact ⟨h_diff, h_inj, h_0, hd_koebe0.deriv, hdd_koebe⟩

/-- A holomorphic injective map on an open disk has nonvanishing derivative everywhere. -/
private lemma deriv_ne_zero_of_injOn {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1))
    (_h0 : h 0 = 0) (hderiv : deriv h 0 = 1) (hinj : InjOn h (ball 0 1)) :
    ∀ a ∈ ball 0 1, deriv h a ≠ 0 := by
  intro a ha hd0
  have hana : AnalyticAt ℂ h a := hd.analyticAt (isOpen_ball.mem_nhds ha)
  have hnotc : ¬ ∀ᶠ w in 𝓝 a, h w = h a := by
    intro hev
    have heq := (hd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const isPreconnected_ball ha hev
    have h1 : deriv h 0 = 0 := by
      have h0ev : h =ᶠ[𝓝 0] (fun _ => h a) :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) heq
      rw [h0ev.deriv_eq, deriv_const]
    rw [hderiv] at h1
    exact one_ne_zero h1
  have hne_0 : ¬ ∀ᶠ w in 𝓝 a, h w - h a = 0 := by
    intro hev
    apply hnotc
    filter_upwards [hev] with w hw; exact sub_eq_zero.mp hw
  have hm_top : meromorphicOrderAt (fun w => h w - h a) a ≠ ⊤ := by
    intro htop
    apply hne_0
    have hev := (meromorphicOrderAt_eq_top_iff).mp htop
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with w hw
    by_cases hwa : w = a
    · subst hwa; simp
    · exact hw hwa
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hm_top
  have hana_sub : AnalyticAt ℂ (fun w => h w - h a) a := hana.sub analyticAt_const
  obtain ⟨q, hqa, hqne, hqev⟩ :=
    (meromorphicOrderAt_eq_int_iff hana_sub.meromorphicAt).1 hm.symm
  have hm_nonneg : 0 ≤ m := by
    have h0le : (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun w => h w - h a) a :=
      hana_sub.meromorphicOrderAt_nonneg
    rw [← hm] at h0le
    exact WithTop.coe_le_coe.mp h0le
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm_le1 : m ≤ 1 := by omega
    rcases Int.le_iff_lt_or_eq.mp hm_le1 with hm0 | hm1
    · have hm_eq0 : m = 0 := by omega
      subst hm_eq0
      have heq0 : (0 : ℂ) = q a := by
        have hq0 : (fun w => h w - h a) =ᶠ[𝓝[≠] a] q := by
          filter_upwards [hqev] with w hw; simpa using hw
        have := tendsto_nhds_unique_of_eventuallyEq
          (hana_sub.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (hqa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hq0
        simpa using this
      exact hqne heq0.symm
    · have hfac : (fun w => h w - h a) =ᶠ[𝓝 a] (fun w => (w - a) * q w) := by
        have hev : (fun w => h w - h a) =ᶠ[𝓝[≠] a] (fun w => (w - a) * q w) := by
          filter_upwards [hqev] with w hw; simpa [hm1, smul_eq_mul] using hw
        exact (hana_sub.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
          ((analyticAt_id.sub analyticAt_const).mul hqa).continuousAt).mp hev
      have hd_fac : HasDerivAt (fun w => (w - a) * q w) (q a) a := by
        have h1' : HasDerivAt (fun w : ℂ => w - a) 1 a := (hasDerivAt_id a).sub_const a
        have h2' : HasDerivAt q (deriv q a) a := hqa.differentiableAt.hasDerivAt
        have hmul := h1'.mul h2'
        convert hmul using 1
        ring
      have hd_sub : deriv (fun w => h w - h a) a = deriv h a := by simp
      rw [← hd_sub, hfac.deriv_eq, hd_fac.deriv] at hd0
      exact hqne hd0
  -- Choose a small ball around `a` on which `h w - h a = (w - a)^k * q w` (`k ≥ 2`) and `q ≠ 0`.
  let k : ℕ := m.toNat
  have hk_cast : (k : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
  have hk_ge2 : 2 ≤ k := by omega
  have hfac_nhds : ∀ᶠ w in 𝓝 a, h w - h a = (w - a) ^ k * q w := by
    have hev : (fun w => h w - h a) =ᶠ[𝓝[≠] a] (fun w => (w - a) ^ k * q w) := by
      filter_upwards [hqev] with w hw
      simpa [← hk_cast, smul_eq_mul] using hw
    exact (hana_sub.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (((analyticAt_id.sub analyticAt_const).pow k).mul hqa).continuousAt).mp hev
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (isOpen_ball.mem_nhds ha)
      (Filter.inter_mem (hqa.continuousAt.eventually_ne hqne)
        (Filter.inter_mem hqa.eventually_analyticAt hfac_nhds)))
  have hq_diff : DifferentiableOn ℂ q (ball a r) := fun w hw =>
    (hr_sub hw).2.2.1.differentiableAt.differentiableWithinAt
  have hq_nz : ∀ w ∈ ball a r, q w ≠ 0 := fun w hw => (hr_sub hw).2.1
  have hsc : IsSimplyConnected (ball a r) := by
    have : ContractibleSpace (ball a r) := contractibleSpace_ball hr_pos
    change SimplyConnectedSpace (ball a r)
    infer_instance
  obtain ⟨q₀, hq₀_cont, hq₀_pow⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_ball
    hq_diff.continuousOn (by
      rintro ⟨w, hw, hw0⟩
      exact hq_nz w hw hw0) (by omega : k ≠ 0)
  have hq₀_diff : DifferentiableOn ℂ q₀ (ball a r) :=
    differentiableOn_of_pow_eq isOpen_ball (by omega) hq₀_cont hq_diff
      (fun w _ => hq₀_pow w) hq_nz
  let u : ℂ → ℂ := fun w => (w - a) * q₀ w
  have hu_diff : DifferentiableOn ℂ u (ball a r) := by
    intro w hw
    exact (((hasDerivAt_id w).sub_const a).differentiableAt.mul
      ((hq₀_diff w hw).differentiableAt (isOpen_ball.mem_nhds hw))).differentiableWithinAt
  have hu_ana : AnalyticAt ℂ u a := hu_diff.analyticAt
    (isOpen_ball.mem_nhds (mem_ball_self hr_pos))
  have hq₀_a_ne : q₀ a ≠ 0 := by
    intro h0z
    apply hq_nz a (mem_ball_self hr_pos)
    rw [← hq₀_pow a, h0z, zero_pow (by omega)]
  have hu_deriv : HasStrictDerivAt u (q₀ a) a := by
    have h1 : HasStrictDerivAt (fun w : ℂ => w - a) 1 a := (hasStrictDerivAt_id a).sub_const a
    have h2 : HasStrictDerivAt q₀ (deriv q₀ a) a :=
      (hq₀_diff.analyticAt
        (isOpen_ball.mem_nhds (mem_ball_self hr_pos))).hasStrictDerivAt
    have hmul := h1.mul h2
    convert hmul using 1
    ring
  let φ := (hu_deriv.hasStrictFDerivAt_equiv hq₀_a_ne).toOpenPartialHomeomorph u
  have ha_src : a ∈ φ.source :=
    (hu_deriv.hasStrictFDerivAt_equiv hq₀_a_ne).mem_toOpenPartialHomeomorph_source
  have hφ_0 : φ a = 0 := by
    change u a = 0; simp [u]
  have h0_tgt : (0 : ℂ) ∈ φ.target := by
    rw [← hφ_0]; exact φ.map_source ha_src
  have htgt_inter : φ.target ∩ (φ.symm ⁻¹' ball a r) ∈ 𝓝 (0 : ℂ) := by
    refine Filter.inter_mem (φ.open_target.mem_nhds h0_tgt) ?_
    have hsymm0 : φ.symm 0 = a := by
      rw [← hφ_0]
      exact φ.left_inv ha_src
    exact (φ.continuousAt_symm h0_tgt).preimage_mem_nhds (by
      rw [hsymm0]
      exact isOpen_ball.mem_nhds (mem_ball_self hr_pos))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp htgt_inter
  let ζ₁ : ℂ := ((δ / 2 : ℝ) : ℂ)
  let ζ₂ : ℂ := ζ₁ * Complex.exp (2 * Real.pi * I / (k : ℂ))
  have hζ₁_mem : ζ₁ ∈ ball (0 : ℂ) δ := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hζ₂_norm : ‖ζ₂‖ = δ / 2 := by
    dsimp [ζ₂, ζ₁]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show (2 * Real.pi * I / (k : ℂ)) = (((2 * Real.pi / k : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hζ₂_mem : ζ₂ ∈ ball (0 : ℂ) δ := by
    rw [mem_ball, dist_zero_right, hζ₂_norm]; linarith
  have hζ_ne : ζ₁ ≠ ζ₂ := by
    intro heq
    have hζ₁_ne : ζ₁ ≠ 0 := by simp [ζ₁, hδ_pos.ne']
    have hexp1 : Complex.exp (2 * Real.pi * I / (k : ℂ)) = 1 := by
      simpa [ζ₂] using (mul_left_cancel₀ hζ₁_ne (by simpa [ζ₂] using heq)).symm
    rw [Complex.exp_eq_one_iff] at hexp1
    obtain ⟨n, hn⟩ := hexp1
    have hpiI : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hdiv : (1 : ℂ) / (k : ℂ) = (n : ℂ) := by
      have : (2 * Real.pi * I) * (1 / (k : ℂ)) = (2 * Real.pi * I) * (n : ℂ) := by
        calc (2 * Real.pi * I) * (1 / (k : ℂ)) = 2 * Real.pi * I / (k : ℂ) := by ring
          _ = (n : ℂ) * (2 * Real.pi * I) := hn
          _ = (2 * Real.pi * I) * (n : ℂ) := by ring
      exact mul_left_cancel₀ hpiI this
    have hn_re : (1 : ℝ) / (k : ℝ) = (n : ℝ) := by
      have := congrArg Complex.re hdiv
      simpa using this
    have hk_pos : (0 : ℝ) < k := by positivity
    have hlt1 : (1 : ℝ) / k < 1 := by
      rw [div_lt_one hk_pos]
      exact_mod_cast (by omega : 1 < k)
    have hgt0 : 0 < (1 : ℝ) / k := one_div_pos.mpr hk_pos
    have hn0 : 0 < n := by
      have : (0 : ℝ) < n := by linarith
      exact_mod_cast this
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    linarith
  let z₁ : ℂ := φ.symm ζ₁
  let z₂ : ℂ := φ.symm ζ₂
  have hz₁_ball : z₁ ∈ ball a r := (hδ_sub hζ₁_mem).2
  have hz₂_ball : z₂ ∈ ball a r := (hδ_sub hζ₂_mem).2
  have hz_ne : z₁ ≠ z₂ := by
    intro heq
    apply hζ_ne
    calc ζ₁ = φ z₁ := (φ.right_inv (hδ_sub hζ₁_mem).1).symm
      _ = φ z₂ := by rw [heq]
      _ = ζ₂ := φ.right_inv (hδ_sub hζ₂_mem).1
  have hpow_eq : ζ₁ ^ k = ζ₂ ^ k := by
    dsimp [ζ₂]
    rw [mul_pow, ← Complex.exp_nat_mul]
    have h2pi : (k : ℂ) * (2 * Real.pi * I / (k : ℂ)) = 2 * Real.pi * I := by
      field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0)]
    rw [h2pi, Complex.exp_two_pi_mul_I, mul_one]
  have hu_eq : ∀ w ∈ ball a r, h w - h a = u w ^ k := by
    intro w hw
    rw [(hr_sub hw).2.2.2, ← hq₀_pow w]
    dsimp [u]
    rw [mul_pow]
  have hh_eq : h z₁ = h z₂ := by
    have h1 : h z₁ - h a = u z₁ ^ k := hu_eq z₁ hz₁_ball
    have h2 : h z₂ - h a = u z₂ ^ k := hu_eq z₂ hz₂_ball
    have hu1 : u z₁ = ζ₁ := by
      change φ z₁ = ζ₁
      exact φ.right_inv (hδ_sub hζ₁_mem).1
    have hu2 : u z₂ = ζ₂ := by
      change φ z₂ = ζ₂
      exact φ.right_inv (hδ_sub hζ₂_mem).1
    rw [hu1] at h1
    rw [hu2] at h2
    rw [hpow_eq] at h1
    exact sub_left_inj.mp (h1.trans h2.symm)
  exact hz_ne (hinj (hr_sub hz₁_ball).1 (hr_sub hz₂_ball).1 hh_eq)

/-- **Koebe Growth Theorem** (derived from `GronwallB1Bound`): for any univalent holomorphic
`h : ball 0 1 → ℂ` with `h 0 = 0` and `deriv h 0 = 1`,
`‖h z‖ ≤ ‖z‖ / (1 - ‖z‖)^2` for all `z ∈ ball 0 1`. -/
theorem koebe_growth_of_gronwall (hgron : GronwallB1Bound) {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h (ball 0 1)) (h0 : h 0 = 0) (hderiv : deriv h 0 = 1)
    (hinj : InjOn h (ball 0 1)) :
    ∀ z ∈ ball 0 1, ‖h z‖ ≤ ‖z‖ / (1 - ‖z‖) ^ 2 := by
  have hda_ne := deriv_ne_zero_of_injOn hd h0 hderiv hinj
  have hlog_bound : ∀ a ∈ ball 0 1,
      ‖((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * deriv (deriv h) a / deriv h a - 2 * conj a‖ ≤ 4 := by
    intro a ha
    have hkt := koebeTransform_props hd hinj ha (hda_ne a ha)
    have hle := norm_deriv_deriv_le_four_of_gronwall hgron hkt.1 hkt.2.2.1 hkt.2.2.2.1 hkt.2.1
    simpa [hkt.2.2.2.2] using hle
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0; simp [h0]
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz_lt : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
  let r : ℝ := ‖z‖
  let u : ℂ := z / (r : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u, r]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, div_self hz_pos.ne']
  have hzu : (r : ℂ) * u = z := by
    dsimp [u, r]
    exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hz_pos.ne')
  have hderiv_bound : ∀ t ∈ Icc 0 r, ‖deriv h ((t : ℂ) * u)‖ ≤ (1 + t) / (1 - t) ^ 3 := by
    let q : ℝ → ℂ := fun t => deriv h ((t : ℂ) * u)
    let W : ℝ → ℝ := fun t => ((1 - t) ^ 6 / (1 + t) ^ 2) * ‖q t‖ ^ 2
    have hq_norm_ne : ∀ t ∈ Icc 0 r, q t ≠ 0 := by
      intro t ht
      apply hda_ne ((t : ℂ) * u)
      rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1,
        hu_norm, mul_one]
      exact lt_of_le_of_lt ht.2 hz_lt
    have hW_anti : AntitoneOn W (Icc 0 r) := by
      let W' : ℝ → ℝ := fun t =>
        (-(6 * (1 - t) ^ 5 * (1 + t) ^ 2) - (1 - t) ^ 6 * (2 * (1 + t))) /
            (1 + t) ^ 4 * ‖q t‖ ^ 2 +
          (1 - t) ^ 6 / (1 + t) ^ 2 *
            (2 * (starRingEnd ℂ (q t) * (u * deriv (deriv h) ((t : ℂ) * u))).re)
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 r) (f' := W')
      · have hq_cont : ContinuousOn q (Icc 0 r) := by
          intro t ht
          have hball : (t : ℂ) * u ∈ ball 0 1 := by
            rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1,
              hu_norm, mul_one]
            exact lt_of_le_of_lt ht.2 hz_lt
          have hana := hd.analyticAt (isOpen_ball.mem_nhds hball)
          have hline : ContinuousAt (fun s : ℝ => (s : ℂ) * u) t :=
            Complex.continuous_ofReal.continuousAt.mul continuousAt_const
          exact (ContinuousAt.comp'
            (f := fun s : ℝ => (s : ℂ) * u) (g := deriv h)
            hana.deriv.continuousAt hline).continuousWithinAt
        have h1 : ContinuousOn (fun t : ℝ => (1 - t) ^ 6 / (1 + t) ^ 2) (Icc 0 r) := by
          intro t ht
          refine (((continuousAt_const.sub continuousAt_id).pow 6).div
            ((continuousAt_const.add continuousAt_id).pow 2) ?_).continuousWithinAt
          have : 0 < 1 + t := by linarith [ht.1]
          exact pow_ne_zero 2 this.ne'
        exact h1.mul (hq_cont.norm.pow 2)
      · intro t ht
        have ht_mem : t ∈ Ioo 0 r := by simpa [interior_Icc] using ht
        have ht0 : 0 < t := ht_mem.1
        have ht1 : t < 1 := lt_trans ht_mem.2 hz_lt
        let a : ℂ := (t : ℂ) * u
        have ha_ball : a ∈ ball 0 1 := by
          rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le,
            hu_norm, mul_one]
          exact ht1
        have ha_norm : ‖a‖ = t := by
          dsimp [a]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hu_norm, mul_one]
        have hbound_a := hlog_bound a ha_ball
        rw [ha_norm] at hbound_a
        have hre_bound : (u * deriv (deriv h) a / deriv h a).re ≤ (4 + 2 * t) / (1 - t ^ 2) := by
          let Z : ℂ := ((1 - t ^ 2 : ℝ) : ℂ) * deriv (deriv h) a / deriv h a - 2 * conj a
          have hZ_re : (u * Z).re ≤ 4 := by
            calc (u * Z).re ≤ ‖u * Z‖ := Complex.re_le_norm _
              _ = ‖u‖ * ‖Z‖ := norm_mul _ _
              _ = ‖Z‖ := by rw [hu_norm, one_mul]
              _ ≤ 4 := hbound_a
          have hu_conj_a : u * conj a = (t : ℂ) := by
            dsimp [a]
            rw [map_mul, Complex.conj_ofReal]
            have huc : u * conj u = 1 := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; simp
            calc u * ((t : ℂ) * conj u) = (t : ℂ) * (u * conj u) := by ring
              _ = (t : ℂ) := by rw [huc, mul_one]
          have hZ_expand : (u * Z).re =
              (1 - t ^ 2) * (u * deriv (deriv h) a / deriv h a).re - 2 * t := by
            have heq : u * Z = ((1 - t ^ 2 : ℝ) : ℂ) * (u * deriv (deriv h) a / deriv h a) -
                2 * (t : ℂ) := by
              dsimp [Z]
              rw [mul_sub]
              have h1 : u * (((1 - t ^ 2 : ℝ) : ℂ) * deriv (deriv h) a / deriv h a) =
                  ((1 - t ^ 2 : ℝ) : ℂ) * (u * deriv (deriv h) a / deriv h a) := by ring
              have h2 : u * (2 * conj a) = 2 * (t : ℂ) := by
                calc u * (2 * conj a) = 2 * (u * conj a) := by ring
                  _ = 2 * (t : ℂ) := by rw [hu_conj_a]
              rw [h1, h2]
            rw [heq, Complex.sub_re, Complex.re_ofReal_mul]
            simp
          rw [hZ_expand] at hZ_re
          have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
          exact (le_div_iff₀ h1mt2).mpr (by linarith)
        have hana_a : AnalyticAt ℂ h a := hd.analyticAt (isOpen_ball.mem_nhds ha_ball)
        have hline_at : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u
        have hq_at : HasDerivAt q (u * deriv (deriv h) a) t := by
          have houter : HasDerivAt (deriv h) (deriv (deriv h) a) a :=
            hana_a.deriv.differentiableAt.hasDerivAt
          have hcomp := houter.scomp t hline_at
          simpa [q, a, Function.comp_def, smul_eq_mul] using hcomp
        have hqnorm_at : HasDerivAt (fun s : ℝ => ‖q s‖ ^ 2)
            (2 * (starRingEnd ℂ (q t) * (u * deriv (deriv h) ((t : ℂ) * u))).re) t := by
          have h := hq_at.norm_sq
          simpa [Complex.inner, mul_comm] using h
        have hpre_at : HasDerivAt (fun s : ℝ => (1 - s) ^ 6 / (1 + s) ^ 2)
            ((-(6 * (1 - t) ^ 5 * (1 + t) ^ 2) - (1 - t) ^ 6 * (2 * (1 + t))) / (1 + t) ^ 4) t := by
          have hnum : HasDerivAt (fun s : ℝ => (1 - s) ^ 6) (-6 * (1 - t) ^ 5) t := by
            have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
              have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
              convert h using 1
              · funext s; rfl
              · ring
            have hpow := h1.pow 6
            convert hpow using 1
            ring
          have hden : HasDerivAt (fun s : ℝ => (1 + s) ^ 2) (2 * (1 + t)) t := by
            have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
              have h := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
              convert h using 1
              · funext s; rfl
              · ring
            have hpow := h1.pow 2
            convert hpow using 1
            ring
          have hdiv := hnum.div hden (by positivity)
          convert hdiv using 1; ring
        have hW_at := hpre_at.mul hqnorm_at
        have hW_at' : HasDerivWithinAt W (W' t) (interior (Icc 0 r)) t := by
          convert hW_at.hasDerivWithinAt using 1
        exact hW_at'
      · intro t ht
        have ht_mem : t ∈ Ioo 0 r := by simpa [interior_Icc] using ht
        have ht0 : 0 < t := ht_mem.1
        have ht1 : t < 1 := lt_trans ht_mem.2 hz_lt
        let a : ℂ := (t : ℂ) * u
        have ha_ball : a ∈ ball 0 1 := by
          rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le,
            hu_norm, mul_one]
          exact ht1
        have ha_norm : ‖a‖ = t := by
          dsimp [a]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hu_norm, mul_one]
        have hbound_a := hlog_bound a ha_ball
        rw [ha_norm] at hbound_a
        have hre_bound : (u * deriv (deriv h) a / deriv h a).re ≤ (4 + 2 * t) / (1 - t ^ 2) := by
          let Z : ℂ := ((1 - t ^ 2 : ℝ) : ℂ) * deriv (deriv h) a / deriv h a - 2 * conj a
          have hZ_re : (u * Z).re ≤ 4 := by
            calc (u * Z).re ≤ ‖u * Z‖ := Complex.re_le_norm _
              _ = ‖u‖ * ‖Z‖ := norm_mul _ _
              _ = ‖Z‖ := by rw [hu_norm, one_mul]
              _ ≤ 4 := hbound_a
          have hu_conj_a : u * conj a = (t : ℂ) := by
            dsimp [a]
            rw [map_mul, Complex.conj_ofReal]
            have huc : u * conj u = 1 := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; simp
            calc u * ((t : ℂ) * conj u) = (t : ℂ) * (u * conj u) := by ring
              _ = (t : ℂ) := by rw [huc, mul_one]
          have hZ_expand : (u * Z).re =
              (1 - t ^ 2) * (u * deriv (deriv h) a / deriv h a).re - 2 * t := by
            have heq : u * Z = ((1 - t ^ 2 : ℝ) : ℂ) * (u * deriv (deriv h) a / deriv h a) -
                2 * (t : ℂ) := by
              dsimp [Z]
              rw [mul_sub]
              have h1 : u * (((1 - t ^ 2 : ℝ) : ℂ) * deriv (deriv h) a / deriv h a) =
                  ((1 - t ^ 2 : ℝ) : ℂ) * (u * deriv (deriv h) a / deriv h a) := by ring
              have h2 : u * (2 * conj a) = 2 * (t : ℂ) := by
                calc u * (2 * conj a) = 2 * (u * conj a) := by ring
                  _ = 2 * (t : ℂ) := by rw [hu_conj_a]
              rw [h1, h2]
            rw [heq, Complex.sub_re, Complex.re_ofReal_mul]
            simp
          rw [hZ_expand] at hZ_re
          have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
          exact (le_div_iff₀ h1mt2).mpr (by linarith)
        have hq_ne := hq_norm_ne t ⟨ht0.le, ht_mem.2.le⟩
        have hcross : (starRingEnd ℂ (q t) * (u * deriv (deriv h) a)).re =
            ‖q t‖ ^ 2 * (u * deriv (deriv h) a / q t).re := by
          have hprod : starRingEnd ℂ (q t) * (u * deriv (deriv h) a) =
              ((‖q t‖ ^ 2 : ℝ) : ℂ) * (u * deriv (deriv h) a / q t) := by
            have hconj : starRingEnd ℂ (q t) * q t = ((‖q t‖ ^ 2 : ℝ) : ℂ) := by
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            rw [← hconj]; field_simp [hq_ne]
          rw [hprod, Complex.re_ofReal_mul]
        dsimp [W']
        rw [hcross]
        have h1mt : 0 < 1 - t := sub_pos.mpr ht1
        have h1pt : 0 < 1 + t := by linarith
        have hfrac_le : 2 * (u * deriv (deriv h) a / q t).re ≤ (6 * (1 + t) + 2 * (1 - t)) /
            ((1 - t) * (1 + t)) := by
          have h1 : (6 * (1 + t) + 2 * (1 - t)) / ((1 - t) * (1 + t)) =
              2 * ((4 + 2 * t) / (1 - t ^ 2)) := by
            have h1mt2 : (1 - t ^ 2) ≠ 0 := by nlinarith
            field_simp [h1mt.ne', h1pt.ne', h1mt2]; ring
          rw [h1]
          exact mul_le_mul_of_nonneg_left hre_bound (by norm_num)
        have hcalc : (-(6 * (1 - t) ^ 5 * (1 + t) ^ 2) - (1 - t) ^ 6 * (2 * (1 + t))) /
            (1 + t) ^ 4 * ‖q t‖ ^ 2 +
            (1 - t) ^ 6 / (1 + t) ^ 2 * (2 * (‖q t‖ ^ 2 * (u * deriv (deriv h) a / q t).re)) =
            ((1 - t) ^ 6 / (1 + t) ^ 2 * ‖q t‖ ^ 2) *
              (2 * (u * deriv (deriv h) a / q t).re -
                (6 * (1 + t) + 2 * (1 - t)) / ((1 - t) * (1 + t))) := by
          have h1mt2 : (1 - t ^ 2) ≠ 0 := by nlinarith
          field_simp [h1mt.ne', h1pt.ne', h1mt2]; ring
        rw [hcalc]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hfrac_le)
    intro t ht
    have hWt : W t ≤ W 0 := hW_anti ⟨le_rfl, hz_pos.le⟩ ht ht.1
    have hW0 : W 0 = 1 := by simp [W, q, hderiv]
    rw [hW0] at hWt
    have ht1 : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_lt ht.2 hz_lt)
    have hpt : 0 < 1 + t := by linarith [ht.1]
    have hsq_le : ‖q t‖ ^ 2 ≤ ((1 + t) / (1 - t) ^ 3) ^ 2 := by
      have h1 : W t = ‖q t‖ ^ 2 / ((1 + t) / (1 - t) ^ 3) ^ 2 := by
        dsimp [W]; field_simp [ht1.ne', hpt.ne']
      rw [h1] at hWt
      exact (div_le_one (by positivity)).mp hWt
    have hrhs_nn : 0 ≤ (1 + t) / (1 - t) ^ 3 := by positivity
    nlinarith [norm_nonneg (q t)]
  have hFTC : h z - h 0 = ∫ t in (0 : ℝ)..r, u * deriv h ((t : ℂ) * u) := by
    have hderiv_seg : ∀ t ∈ uIcc (0 : ℝ) r,
        HasDerivAt (fun s : ℝ => h ((s : ℂ) * u)) (u * deriv h ((t : ℂ) * u)) t := by
      intro t ht
      rw [uIcc_of_le hz_pos.le] at ht
      have hball : (t : ℂ) * u ∈ ball 0 1 := by
        rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1,
          hu_norm, mul_one]
        exact lt_of_le_of_lt ht.2 hz_lt
      have hana := hd.analyticAt (isOpen_ball.mem_nhds hball)
      have hline : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u
      have houter : HasDerivAt h (deriv h ((t : ℂ) * u)) ((t : ℂ) * u) :=
        hana.differentiableAt.hasDerivAt
      have hcomp := houter.scomp t hline
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using hcomp
    have hint : IntervalIntegrable (fun t : ℝ => u * deriv h ((t : ℂ) * u)) MeasureTheory.volume 0 r := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hz_pos.le]
      intro t ht
      have hball : (t : ℂ) * u ∈ ball 0 1 := by
        rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1,
          hu_norm, mul_one]
        exact lt_of_le_of_lt ht.2 hz_lt
      have hana := hd.analyticAt (isOpen_ball.mem_nhds hball)
      have hline : ContinuousAt (fun s : ℝ => (s : ℂ) * u) t :=
        Complex.continuous_ofReal.continuousAt.mul continuousAt_const
      have hcomp : ContinuousAt (fun s : ℝ => deriv h ((s : ℂ) * u)) t :=
        ContinuousAt.comp' (f := fun s : ℝ => (s : ℂ) * u) (g := deriv h)
          hana.deriv.continuousAt hline
      exact (continuousAt_const.mul hcomp).continuousWithinAt
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_seg hint
    simpa [hzu] using heq.symm
  have hnorm_le : ‖h z‖ ≤ ∫ t in (0 : ℝ)..r, (1 + t) / (1 - t) ^ 3 := by
    calc ‖h z‖ = ‖h z - h 0‖ := by rw [h0, sub_zero]
      _ = ‖∫ t in (0 : ℝ)..r, u * deriv h ((t : ℂ) * u)‖ := by rw [hFTC]
      _ ≤ ∫ t in (0 : ℝ)..r, ‖u * deriv h ((t : ℂ) * u)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hz_pos.le
      _ = ∫ t in (0 : ℝ)..r, ‖deriv h ((t : ℂ) * u)‖ := by
          simp_rw [norm_mul, hu_norm, one_mul]
      _ ≤ ∫ t in (0 : ℝ)..r, (1 + t) / (1 - t) ^ 3 := by
          apply intervalIntegral.integral_mono_on hz_pos.le
          · apply ContinuousOn.intervalIntegrable
            rw [uIcc_of_le hz_pos.le]
            intro t ht
            have hball : (t : ℂ) * u ∈ ball 0 1 := by
              rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1,
                hu_norm, mul_one]
              exact lt_of_le_of_lt ht.2 hz_lt
            have hana := hd.analyticAt (isOpen_ball.mem_nhds hball)
            have hline : ContinuousAt (fun s : ℝ => (s : ℂ) * u) t :=
              Complex.continuous_ofReal.continuousAt.mul continuousAt_const
            have hcomp : ContinuousAt (fun s : ℝ => deriv h ((s : ℂ) * u)) t :=
              ContinuousAt.comp' (f := fun s : ℝ => (s : ℂ) * u) (g := deriv h)
                hana.deriv.continuousAt hline
            exact hcomp.norm.continuousWithinAt
          · apply ContinuousOn.intervalIntegrable
            rw [uIcc_of_le hz_pos.le]
            intro t ht
            have ht1 : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_lt ht.2 hz_lt)
            exact (((continuousAt_const.add continuousAt_id).div
              ((continuousAt_const.sub continuousAt_id).pow 3)
              (pow_ne_zero 3 ht1.ne'))).continuousWithinAt
          · exact hderiv_bound
  have hint_eval : (∫ t in (0 : ℝ)..r, (1 + t) / (1 - t) ^ 3) = r / (1 - r) ^ 2 := by
    have hprim : ∀ t ∈ uIcc (0 : ℝ) r,
        HasDerivAt (fun s : ℝ => s / (1 - s) ^ 2) ((1 + t) / (1 - t) ^ 3) t := by
      intro t ht
      rw [uIcc_of_le hz_pos.le] at ht
      have ht1 : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_lt ht.2 hz_lt)
      have hden : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (-2 * (1 - t)) t := by
        have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
          have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
          convert h using 1
          · funext s; rfl
          · ring
        have hpow := h1.pow 2
        convert hpow using 1
        ring
      have hdiv := (hasDerivAt_id t).div hden (pow_ne_zero 2 ht1.ne')
      convert hdiv using 1
      · funext s; simp [Pi.div_apply]
      · field_simp [ht1.ne']
        simp
        ring
    have hint : IntervalIntegrable (fun t : ℝ => (1 + t) / (1 - t) ^ 3) MeasureTheory.volume 0 r := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hz_pos.le]
      intro t ht
      have ht1 : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_lt ht.2 hz_lt)
      exact (((continuousAt_const.add continuousAt_id).div
        ((continuousAt_const.sub continuousAt_id).pow 3)
        (pow_ne_zero 3 ht1.ne'))).continuousWithinAt
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint
    simpa using heq
  exact hnorm_le.trans_eq hint_eval

end RiemannSurface.PlanarSchwarz

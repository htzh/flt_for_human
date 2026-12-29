module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Meromorphic.Order

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

open scoped Topology ComplexConjugate
open Filter Complex Metric Set

noncomputable section

namespace RiemannSurface.PlanarSchwarz

/-! ## 1. Disk automorphisms and Schwarz wrappers -/

/-- Standard Möbius automorphism of the unit disk sending `a ↦ 0` (`‖a‖ < 1`). -/
def unitDiskAut (a z : ℂ) : ℂ :=
  (z - a) / (1 - conj a * z)

/-- Scaled Möbius automorphism of `ball 0 R` sending `a ↦ 0` (`0 < R`, `‖a‖ < R`). -/
def diskAut (R : ℝ) (a z : ℂ) : ℂ :=
  (R : ℂ) * unitDiskAut (a / (R : ℂ)) (z / (R : ℂ))

/-- Fundamental algebraic identity for `unitDiskAut`:
`‖1 - conj a * z‖^2 - ‖z - a‖^2 = (1 - ‖a‖^2) * (1 - ‖z‖^2)`. -/
lemma norm_sq_one_sub_conj_mul_sub_norm_sq_sub (a z : ℂ) :
    ‖1 - conj a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, ← Complex.mul_conj,
    map_sub, map_mul, map_one, starRingEnd_self_apply]
  ring

lemma one_sub_conj_mul_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - conj a * z ≠ 0 := by
  intro h0
  have hid := norm_sq_one_sub_conj_mul_sub_norm_sq_sub a z
  rw [h0, norm_zero, zero_pow two_ne_zero, zero_sub] at hid
  have ha2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hz2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  nlinarith [sq_nonneg ‖z - a‖]

lemma norm_unitDiskAut_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖unitDiskAut a z‖ < 1 := by
  have hid := norm_sq_one_sub_conj_mul_sub_norm_sq_sub a z
  have ha2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hz2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hlt : ‖z - a‖ ^ 2 < ‖1 - conj a * z‖ ^ 2 := by nlinarith
  have hden : 0 < ‖1 - conj a * z‖ := norm_pos_iff.mpr (one_sub_conj_mul_ne_zero ha hz)
  rw [unitDiskAut, norm_div, div_lt_one hden]
  nlinarith [norm_nonneg (z - a), norm_nonneg (1 - conj a * z)]

lemma unitDiskAut_mapsTo_ball {a : ℂ} (ha : ‖a‖ < 1) :
    MapsTo (unitDiskAut a) (ball 0 1) (ball 0 1) := by
  intro z hz
  rw [mem_ball, dist_zero_right] at hz ⊢
  exact norm_unitDiskAut_lt_one ha hz

@[simp] lemma unitDiskAut_self (a : ℂ) : unitDiskAut a a = 0 := by
  simp [unitDiskAut]

@[simp] lemma unitDiskAut_zero (a : ℂ) : unitDiskAut a 0 = -a := by
  simp [unitDiskAut]

lemma unitDiskAut_inv {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    unitDiskAut (-a) (unitDiskAut a z) = z := by
  have hden1 : 1 - conj a * z ≠ 0 := one_sub_conj_mul_ne_zero ha hz
  have ha2 : (1 : ℂ) - conj a * a ≠ 0 := by
    have h : 1 - conj a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
        ← Complex.mul_conj', mul_comm]
    intro h0
    have h1 : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) = 0 := by rw [← h]; exact h0
    have hr : 1 - ‖a‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp h1
    nlinarith [norm_nonneg a]
  set d : ℂ := 1 - conj a * z with hd_def
  have hd : d ≠ 0 := by simpa [hd_def] using hden1
  have hden1_orig : (1 : ℂ) - conj a * z ≠ 0 := by
    rw [← hd_def]; exact hden1
  have hden1' : (1 : ℂ) - z * conj a ≠ 0 := by
    have : (1 : ℂ) - z * conj a = 1 - conj a * z := by ring
    rw [this]; exact hden1_orig
  dsimp [unitDiskAut]
  change (((z - a) / d - (-a)) / (1 - conj (-a) * ((z - a) / d))) = z
  rw [map_neg]
  have hnum : (z - a) / d - (-a) = z * (1 - conj a * a) / d := by
    rw [sub_neg_eq_add, hd_def]
    field_simp [hden1_orig, hden1']
    ring
  have hden : 1 - (-conj a) * ((z - a) / d) = (1 - conj a * a) / d := by
    rw [neg_mul, sub_neg_eq_add, hd_def]
    field_simp [hden1_orig, hden1']
    ring
  rw [hnum, hden]
  field_simp [hd, ha2]

lemma unitDiskAut_injOn {a : ℂ} (ha : ‖a‖ < 1) : InjOn (unitDiskAut a) (ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ h
  rw [mem_ball, dist_zero_right] at hz₁ hz₂
  have h1 := congrArg (unitDiskAut (-a)) h
  rwa [unitDiskAut_inv ha hz₁, unitDiskAut_inv ha hz₂] at h1

lemma differentiableOn_unitDiskAut {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (unitDiskAut a) (ball 0 1) := by
  intro z hz
  rw [mem_ball, dist_zero_right] at hz
  have hden : 1 - conj a * z ≠ 0 := one_sub_conj_mul_ne_zero ha hz
  exact ((differentiableAt_id.sub_const a).div
    (differentiableAt_const 1 |>.sub (differentiableAt_id.const_mul (conj a))) hden).differentiableWithinAt

lemma hasDerivAt_unitDiskAut {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (unitDiskAut a)
      (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - conj a * z) ^ 2) z := by
  have hden : 1 - conj a * z ≠ 0 := one_sub_conj_mul_ne_zero ha hz
  have h1 : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const a
  have h2 : HasDerivAt (fun w : ℂ => 1 - conj a * w) (-conj a) z := by
    convert (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).const_mul (conj a)) using 1
    · ext w; rfl
    · ring
  have hdiv := h1.div h2 hden
  convert hdiv using 1
  · ext w
    simp [Pi.div_apply, unitDiskAut]
  · have hnorm : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) = 1 - a * conj a := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← Complex.mul_conj']
    rw [hnorm]
    ring

lemma deriv_unitDiskAut_zero {a : ℂ} (ha : ‖a‖ < 1) :
    deriv (unitDiskAut a) 0 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
  have h := (hasDerivAt_unitDiskAut ha (by simp : ‖(0 : ℂ)‖ < 1)).deriv
  simpa using h

lemma deriv_unitDiskAut_self {a : ℂ} (ha : ‖a‖ < 1) :
    deriv (unitDiskAut a) a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)⁻¹ := by
  have h := (hasDerivAt_unitDiskAut ha ha).deriv
  have hnorm : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) = 1 - conj a * a := by
    simp [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
  have hne : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; nlinarith [norm_nonneg a]
  rw [h, ← hnorm]
  field_simp [hne]

lemma diskAut_mapsTo_ball {R : ℝ} (hR : 0 < R) {a : ℂ} (ha : ‖a‖ < R) :
    MapsTo (diskAut R a) (ball 0 R) (ball 0 R) := by
  intro z hz
  rw [mem_ball, dist_zero_right] at hz ⊢
  have ha' : ‖a / (R : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]; exact ha
  have hz' : ‖z / (R : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]; exact hz
  rw [diskAut, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  calc R * ‖unitDiskAut (a / (R : ℂ)) (z / (R : ℂ))‖ < R * 1 :=
        mul_lt_mul_of_pos_left (norm_unitDiskAut_lt_one ha' hz') hR
    _ = R := mul_one R

@[simp] lemma diskAut_self {R : ℝ} (a : ℂ) : diskAut R a a = 0 := by
  simp [diskAut]

lemma diskAut_zero {R : ℝ} (hR : 0 < R) (a : ℂ) : diskAut R a 0 = -a := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  simp only [diskAut, zero_div, unitDiskAut_zero, mul_neg]
  field_simp [hRc]

lemma diskAut_injOn {R : ℝ} (hR : 0 < R) {a : ℂ} (ha : ‖a‖ < R) :
    InjOn (diskAut R a) (ball 0 R) := by
  intro z₁ hz₁ z₂ hz₂ h
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  rw [mem_ball, dist_zero_right] at hz₁ hz₂
  have ha' : ‖a / (R : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]; exact ha
  have hz₁' : z₁ / (R : ℂ) ∈ ball 0 1 := by
    rw [mem_ball, dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le,
      div_lt_one hR]; exact hz₁
  have hz₂' : z₂ / (R : ℂ) ∈ ball 0 1 := by
    rw [mem_ball, dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le,
      div_lt_one hR]; exact hz₂
  have h1 := mul_left_cancel₀ hRc h
  have h2 := unitDiskAut_injOn ha' hz₁' hz₂' h1
  exact div_left_inj' hRc |>.mp h2

lemma differentiableOn_diskAut {R : ℝ} (hR : 0 < R) {a : ℂ} (ha : ‖a‖ < R) :
    DifferentiableOn ℂ (diskAut R a) (ball 0 R) := by
  intro z hz
  rw [mem_ball, dist_zero_right] at hz
  have ha' : ‖a / (R : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]; exact ha
  have hz' : z / (R : ℂ) ∈ ball 0 1 := by
    rw [mem_ball, dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le,
      div_lt_one hR]; exact hz
  have hd := (differentiableOn_unitDiskAut ha' (z / (R : ℂ)) hz').differentiableAt
    (isOpen_ball.mem_nhds hz')
  have hcomp : DifferentiableAt ℂ (fun w => unitDiskAut (a / (R : ℂ)) (w / (R : ℂ))) z := by
    have h1 := hd.comp z ((differentiableAt_id (x := z)).div_const (R : ℂ))
    simpa [Function.comp_def, Pi.div_apply] using h1
  exact (hcomp.const_mul (R : ℂ)).differentiableWithinAt

lemma deriv_diskAut_zero {R : ℝ} (hR : 0 < R) {a : ℂ} (ha : ‖a‖ < R) :
    deriv (diskAut R a) 0 = ((1 - ‖a‖ ^ 2 / R ^ 2 : ℝ) : ℂ) := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have ha' : ‖a / (R : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]; exact ha
  have h0 : HasDerivAt (fun w => w / (R : ℂ)) ((R : ℂ)⁻¹) 0 := by
    simpa [one_div, Pi.div_apply] using (hasDerivAt_id (0 : ℂ)).div_const (R : ℂ)
  have hd := hasDerivAt_unitDiskAut ha' (by simp : ‖(0 : ℂ)‖ < 1)
  have hcomp : HasDerivAt (diskAut R a) ((R : ℂ) *
      (((1 - ‖a / (R : ℂ)‖ ^ 2 : ℝ) : ℂ) / (1 - conj (a / (R : ℂ)) * 0) ^ 2 * (R : ℂ)⁻¹)) 0 := by
    have hd' : HasDerivAt (unitDiskAut (a / (R : ℂ)))
        (((1 - ‖a / (R : ℂ)‖ ^ 2 : ℝ) : ℂ) / (1 - conj (a / (R : ℂ)) * 0) ^ 2)
        ((fun w : ℂ => w / (R : ℂ)) 0) := by simpa using hd
    have hc := (hd'.comp (0 : ℂ) h0).const_mul (R : ℂ)
    change HasDerivAt (fun y : ℂ => (R : ℂ) * unitDiskAut (a / (R : ℂ)) (y / (R : ℂ)))
      ((R : ℂ) * (((1 - ‖a / (R : ℂ)‖ ^ 2 : ℝ) : ℂ) /
        (1 - conj (a / (R : ℂ)) * 0) ^ 2 * (R : ℂ)⁻¹)) 0
    convert hc using 1
    ext y
    simp
  rw [hcomp.deriv]
  simp only [mul_zero, sub_zero, one_pow, div_one, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hR.le, div_pow]
  field_simp [hRc]

/-- Schwarz radius-comparison wrapper: if `h : ball 0 r → closedBall 0 R` is holomorphic with
`h 0 = 0` and `deriv h 0 = 1`, then `r ≤ R`. -/
theorem schwarz_deriv_le_radius_ratio {r R : ℝ} (hr : 0 < r) (_hR : 0 < R) {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h (ball 0 r)) (h0 : h 0 = 0) (hderiv : deriv h 0 = 1)
    (hmaps : MapsTo h (ball 0 r) (closedBall 0 R)) :
    r ≤ R := by
  have hmaps' : MapsTo h (ball 0 r) (closedBall (h 0) R) := by simpa [h0] using hmaps
  have hle := Complex.norm_deriv_le_div_of_mapsTo_ball hd hmaps' hr
  rw [hderiv, norm_one] at hle
  exact (one_le_div hr).mp hle

/-- Schwarz equality-case wrapper: if `h : ball 0 r → closedBall 0 r` is holomorphic with
`h 0 = 0` and `deriv h 0 = 1`, then `h z = z` on `ball 0 r`. -/
theorem schwarz_eq_identity_of_eq_radius {r : ℝ} (hr : 0 < r) {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h (ball 0 r)) (h0 : h 0 = 0) (hderiv : deriv h 0 = 1)
    (hmaps : MapsTo h (ball 0 r) (closedBall 0 r)) :
    ∀ z ∈ ball 0 r, h z = z := by
  have hmaps' : MapsTo h (ball 0 r) (closedBall (h 0) r) := by simpa [h0] using hmaps
  have hdslope : ‖dslope h 0 0‖ = r / r := by
    rw [dslope_same, hderiv, norm_one, div_self hr.ne']
  have haff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hd hmaps'
    (mem_ball_self hr) hdslope
  intro z hz
  have hz_eq := haff hz
  simpa [h0, hderiv, smul_eq_mul] using hz_eq

/-! ## 2. Holomorphic square roots and non-surjectivity normalizations -/

/-- A continuous square root of a nonvanishing holomorphic function on an open set is
holomorphic. -/
theorem differentiableOn_of_sq_eq {U : Set ℂ} (hU : IsOpen U) {h f : ℂ → ℂ}
    (hh_cont : ContinuousOn h U) (hf : DifferentiableOn ℂ f U)
    (hsq : ∀ z ∈ U, h z ^ 2 = f z) (hf0 : ∀ z ∈ U, f z ≠ 0) :
    DifferentiableOn ℂ h U := by
  intro z₀ hz₀
  have hU_nhds : U ∈ 𝓝 z₀ := hU.mem_nhds hz₀
  have hh0_ne : h z₀ ≠ 0 := by
    intro h0
    apply hf0 z₀ hz₀
    rw [← hsq z₀ hz₀, h0]
    ring
  have hf_at : HasDerivAt f (deriv f z₀) z₀ :=
    (hf z₀ hz₀).differentiableAt hU_nhds |>.hasDerivAt
  have hh_at : ContinuousAt h z₀ := hh_cont.continuousAt hU_nhds
  have hsum_tend : Tendsto (fun z => h z + h z₀) (𝓝[≠] z₀) (𝓝 (2 * h z₀)) := by
    have h1 : Tendsto h (𝓝[≠] z₀) (𝓝 (h z₀)) :=
      hh_at.tendsto.mono_left (nhdsWithin_le_nhds (s := {z₀}ᶜ))
    simpa [two_mul] using h1.add tendsto_const_nhds
  have hf_slope : Tendsto (slope f z₀) (𝓝[≠] z₀) (𝓝 (deriv f z₀)) :=
    hasDerivAt_iff_tendsto_slope.mp hf_at
  have h2ne : 2 * h z₀ ≠ 0 := mul_ne_zero two_ne_zero hh0_ne
  have hdiv_tend : Tendsto (fun z => slope f z₀ z / (h z + h z₀))
      (𝓝[≠] z₀) (𝓝 (deriv f z₀ / (2 * h z₀))) :=
    hf_slope.div hsum_tend h2ne
  have hslope_eq : slope h z₀ =ᶠ[𝓝[≠] z₀] (fun z => slope f z₀ z / (h z + h z₀)) := by
    have hU_punct : U ∈ 𝓝[≠] z₀ := mem_nhdsWithin_of_mem_nhds hU_nhds
    have hsum_nz : ∀ᶠ z in 𝓝[≠] z₀, h z + h z₀ ≠ 0 := hsum_tend.eventually_ne h2ne
    filter_upwards [hU_punct, hsum_nz, self_mem_nhdsWithin] with z hzU hsum_ne hzne
    have hzc : z ≠ z₀ := by simpa using hzne
    simp only [slope, vsub_eq_sub, smul_eq_mul]
    have hdiff_sq : h z ^ 2 - h z₀ ^ 2 = f z - f z₀ := by
      rw [hsq z hzU, hsq z₀ hz₀]
    have hfac : (h z - h z₀) * (h z + h z₀) = f z - f z₀ := by
      calc (h z - h z₀) * (h z + h z₀) = h z ^ 2 - h z₀ ^ 2 := by ring
        _ = f z - f z₀ := hdiff_sq
    rw [← hfac]
    have hsub_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hzc
    field_simp [hsub_ne, hsum_ne]
  have hh_deriv : HasDerivAt h (deriv f z₀ / (2 * h z₀)) z₀ :=
    hasDerivAt_iff_tendsto_slope.mpr (hdiv_tend.congr' hslope_eq.symm)
  exact hh_deriv.differentiableAt.differentiableWithinAt

/-- **Case 1 surjectivity tool:** if a simply connected open `U ⊆ ball 0 R` omits some point
`a ∈ ball 0 R` (`0 ∈ U`), then there is an injective holomorphic map `F : U → ball 0 R'` with
`F 0 = 0`, `deriv F 0 = 1`, and strictly smaller radius `R' < R`. -/
theorem exists_strictly_smaller_radius_of_not_surj_ball {R : ℝ} (hR : 0 < R)
    {U : Set ℂ} (hUopen : IsOpen U) (hUsc : IsSimplyConnected U)
    (hUsub : U ⊆ ball 0 R) (h0U : (0 : ℂ) ∈ U) {a : ℂ} (haR : a ∈ ball 0 R) (haU : a ∉ U) :
    ∃ (F : ℂ → ℂ) (R' : ℝ), 0 < R' ∧ R' < R ∧ DifferentiableOn ℂ F U ∧ InjOn F U ∧
      MapsTo F U (ball 0 R') ∧ F 0 = 0 ∧ deriv F 0 = 1 := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have ha0 : a ≠ 0 := by intro h0; subst h0; exact haU h0U
  have ha_norm : ‖a‖ < R := by simpa [mem_ball, dist_zero_right] using haR
  let g₁ : ℂ → ℂ := fun z => diskAut R a z / (R : ℂ)
  have hg₁_diff : DifferentiableOn ℂ g₁ U :=
    ((differentiableOn_diskAut hR ha_norm).mono hUsub).div_const (R : ℂ)
  have hg₁_nz : ∀ z ∈ U, g₁ z ≠ 0 := by
    intro z hzU h0
    have hd0 : diskAut R a z = 0 := div_eq_zero_iff.mp h0 |>.resolve_right hRc
    have hzR : z ∈ ball 0 R := hUsub hzU
    have heq : z = a := diskAut_injOn hR ha_norm hzR haR (by rw [hd0, diskAut_self])
    exact haU (heq ▸ hzU)
  obtain ⟨h, hh_cont, hh_sq⟩ := Complex.exists_continuousOn_pow_eq hUsc hUopen
    hg₁_diff.continuousOn (by
      rintro ⟨z, hzU, hz0⟩
      exact hg₁_nz z hzU hz0) (by norm_num : (2 : ℕ) ≠ 0)
  have hh_sq' : ∀ z ∈ U, h z ^ 2 = g₁ z := fun z _ => by simpa using hh_sq z
  have hh_diff : DifferentiableOn ℂ h U :=
    differentiableOn_of_sq_eq hUopen hh_cont hg₁_diff hh_sq' hg₁_nz
  have hh_maps : MapsTo h U (ball 0 1) := by
    intro z hzU
    rw [mem_ball, dist_zero_right]
    have hlt1 : ‖g₁ z‖ < 1 := by
      have hzR := diskAut_mapsTo_ball hR ha_norm (hUsub hzU)
      rw [mem_ball, dist_zero_right] at hzR
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]
      exact hzR
    have hsq_norm : ‖h z‖ ^ 2 < 1 := by
      rw [← norm_pow, hh_sq' z hzU]; exact hlt1
    nlinarith [norm_nonneg (h z)]
  have hh_inj : InjOn h U := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hsq12 : g₁ z₁ = g₁ z₂ := by rw [← hh_sq' z₁ hz₁, ← hh_sq' z₂ hz₂, heq]
    have hd12 : diskAut R a z₁ = diskAut R a z₂ :=
      div_left_inj' hRc |>.mp hsq12
    exact diskAut_injOn hR ha_norm (hUsub hz₁) (hUsub hz₂) hd12
  let b : ℂ := h 0
  have hb_ball : b ∈ ball 0 1 := hh_maps h0U
  have hb_norm : ‖b‖ < 1 := by simpa [mem_ball, dist_zero_right] using hb_ball
  have hb_sq_norm : ‖b‖ ^ 2 = ‖a‖ / R := by
    have h0_eq : b ^ 2 = -a / (R : ℂ) := by
      calc b ^ 2 = g₁ 0 := hh_sq' 0 h0U
        _ = -a / (R : ℂ) := by dsimp [g₁]; rw [diskAut_zero hR a]
    rw [← norm_pow, h0_eq, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hb_pos : 0 < ‖b‖ := by
    rw [norm_pos_iff]
    intro h0
    have : ‖a‖ / R = 0 := by rw [← hb_sq_norm, h0, norm_zero, zero_pow two_ne_zero]
    have : ‖a‖ = 0 := (div_eq_zero_iff.mp this).resolve_right hR.ne'
    exact ha0 (norm_eq_zero.mp this)
  let F₀ : ℂ → ℂ := fun z => unitDiskAut b (h z)
  have hF₀_diff : DifferentiableOn ℂ F₀ U :=
    (differentiableOn_unitDiskAut hb_norm).comp hh_diff hh_maps
  have hF₀_inj : InjOn F₀ U :=
    (unitDiskAut_injOn hb_norm).comp hh_inj hh_maps
  have hF₀_maps : MapsTo F₀ U (ball 0 1) :=
    (unitDiskAut_mapsTo_ball hb_norm).comp hh_maps
  have hF₀_zero : F₀ 0 = 0 := unitDiskAut_self b
  have hU_nhds : U ∈ 𝓝 (0 : ℂ) := hUopen.mem_nhds h0U
  have hd_g₁ : HasDerivAt g₁ (((1 - ‖a‖ ^ 2 / R ^ 2 : ℝ) : ℂ) / (R : ℂ)) 0 := by
    have hd_aut := (differentiableOn_diskAut hR ha_norm 0 (mem_ball_self hR)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self hR)) |>.hasDerivAt
    rw [deriv_diskAut_zero hR ha_norm] at hd_aut
    exact hd_aut.div_const (R : ℂ)
  have hd_h : HasDerivAt h (deriv g₁ 0 / (2 * b)) 0 := by
    have hb2ne : 2 * b ≠ 0 := mul_ne_zero two_ne_zero (norm_pos_iff.mp hb_pos)
    have hsq_at : HasDerivAt (fun z => h z ^ 2) (2 * b * deriv h 0) 0 := by
      have hh0 := (hh_diff 0 h0U).differentiableAt hU_nhds |>.hasDerivAt
      have hpow := hh0.pow 2
      convert hpow using 1
      simp [b]
    have hsq_ev : (fun z => h z ^ 2) =ᶠ[𝓝 0] g₁ := by
      filter_upwards [hU_nhds] with z hz
      exact hh_sq' z hz
    have hderiv_eq : 2 * b * deriv h 0 = deriv g₁ 0 := by
      rw [← hsq_ev.deriv_eq, hsq_at.deriv]
    have hh0 := (hh_diff 0 h0U).differentiableAt hU_nhds |>.hasDerivAt
    have hderiv_eq' : deriv h 0 * (2 * b) = deriv g₁ 0 := by
      rw [mul_comm]; exact hderiv_eq
    have hval : deriv h 0 = deriv g₁ 0 / (2 * b) := eq_div_of_mul_eq hb2ne hderiv_eq'
    rwa [hval] at hh0
  have hd_F₀ : HasDerivAt F₀ (deriv (unitDiskAut b) b * deriv h 0) 0 :=
    (hasDerivAt_unitDiskAut hb_norm hb_norm).deriv ▸
      ((hasDerivAt_unitDiskAut hb_norm hb_norm).comp 0
        ((hh_diff 0 h0U).differentiableAt hU_nhds |>.hasDerivAt))
  have hderiv_F₀_norm : ‖deriv F₀ 0‖ = (1 + ‖b‖ ^ 2) / (2 * R * ‖b‖) := by
    have hd_val : deriv F₀ 0 =
        ((1 - ‖b‖ ^ 2 : ℝ) : ℂ)⁻¹ * (((1 - ‖a‖ ^ 2 / R ^ 2 : ℝ) : ℂ) / (R : ℂ) / (2 * b)) := by
      rw [hd_F₀.deriv, deriv_unitDiskAut_self hb_norm, hd_h.deriv, hd_g₁.deriv]
    rw [hd_val, norm_mul, norm_inv, norm_div, norm_div, norm_mul,
      Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith : 0 ≤ 1 - ‖b‖ ^ 2),
      Real.norm_of_nonneg (by
        have : ‖a‖ ^ 2 / R ^ 2 < 1 := by
          rw [div_lt_one (sq_pos_of_pos hR)]
          exact sq_lt_sq' (by linarith [norm_nonneg a]) ha_norm
        linarith),
      Real.norm_of_nonneg hR.le, Complex.norm_two]
    have hAR : ‖a‖ ^ 2 / R ^ 2 = ‖b‖ ^ 4 := by
      calc ‖a‖ ^ 2 / R ^ 2 = (‖a‖ / R) ^ 2 := by ring
        _ = (‖b‖ ^ 2) ^ 2 := by rw [← hb_sq_norm]
        _ = ‖b‖ ^ 4 := by ring
    rw [hAR]
    have h1mb : 1 - ‖b‖ ^ 2 ≠ 0 := by nlinarith
    have hfac : 1 - ‖b‖ ^ 4 = (1 - ‖b‖ ^ 2) * (1 + ‖b‖ ^ 2) := by ring
    rw [hfac]
    field_simp [h1mb, hR.ne', hb_pos.ne']
  let d : ℂ := deriv F₀ 0
  have hd_pos : 0 < ‖d‖ := by
    rw [hderiv_F₀_norm]
    positivity
  have hd_ne : d ≠ 0 := norm_pos_iff.mp hd_pos
  have hd_gt : 1 / R < ‖d‖ := by
    change 1 / R < ‖deriv F₀ 0‖
    rw [hderiv_F₀_norm]
    have hlt : 2 * ‖b‖ < 1 + ‖b‖ ^ 2 := by nlinarith [sq_pos_of_pos (show 0 < 1 - ‖b‖ by linarith)]
    have hpos_den : 0 < 2 * R * ‖b‖ := by positivity
    calc 1 / R = (2 * ‖b‖) / (2 * R * ‖b‖) := by field_simp [hR.ne', hb_pos.ne']
      _ < (1 + ‖b‖ ^ 2) / (2 * R * ‖b‖) := div_lt_div_of_pos_right hlt hpos_den
  let R' : ℝ := 1 / ‖d‖
  let F : ℂ → ℂ := fun z => F₀ z / d
  refine ⟨F, R', one_div_pos.mpr hd_pos, ?_, hF₀_diff.div_const d, ?_, ?_, ?_, ?_⟩
  · calc R' = 1 / ‖d‖ := rfl
      _ < 1 / (1 / R) := one_div_lt_one_div_of_lt (one_div_pos.mpr hR) hd_gt
      _ = R := one_div_one_div R
  · intro z₁ hz₁ z₂ hz₂ h12
    exact hF₀_inj hz₁ hz₂ ((div_left_inj' hd_ne).mp h12)
  · intro z hzU
    rw [mem_ball, dist_zero_right]
    have hz1 := hF₀_maps hzU
    rw [mem_ball, dist_zero_right] at hz1
    dsimp [F]
    rw [norm_div]
    exact div_lt_div_of_pos_right hz1 hd_pos
  · simp [F, hF₀_zero]
  · have hd0 : HasDerivAt F (d / d) 0 := by
      have h := (hF₀_diff 0 h0U).differentiableAt hU_nhds |>.hasDerivAt
      exact h.div_const d
    rw [hd0.deriv, div_self hd_ne]

/-- **Case 2 surjectivity tool:** if a simply connected open `U ⊊ ℂ` contains `0` and omits `a`,
there is an injective holomorphic map `F : U → ball 0 ρ` with `F 0 = 0` and `deriv F 0 = 1`. -/
theorem exists_bounded_injOn_of_ne_univ {U : Set ℂ} (hUopen : IsOpen U)
    (hUsc : IsSimplyConnected U) (h0U : (0 : ℂ) ∈ U) {a : ℂ} (haU : a ∉ U) :
    ∃ (F : ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧ DifferentiableOn ℂ F U ∧ InjOn F U ∧
      MapsTo F U (ball 0 ρ) ∧ F 0 = 0 ∧ deriv F 0 = 1 := by
  have ha0 : a ≠ 0 := by intro h0; subst h0; exact haU h0U
  let g₁ : ℂ → ℂ := fun z => z - a
  have hg₁_diff : DifferentiableOn ℂ g₁ U := fun z _ =>
    ((hasDerivAt_id z).sub_const a).differentiableAt.differentiableWithinAt
  have hg₁_nz : ∀ z ∈ U, g₁ z ≠ 0 := fun z hzU h0 =>
    haU (sub_eq_zero.mp h0 ▸ hzU)
  obtain ⟨h, hh_cont, hh_sq⟩ := Complex.exists_continuousOn_pow_eq hUsc hUopen
    hg₁_diff.continuousOn (by
      rintro ⟨z, hzU, hz0⟩
      exact haU (sub_eq_zero.mp (by simpa [g₁] using hz0) ▸ hzU))
    (by norm_num : (2 : ℕ) ≠ 0)
  have hh_sq' : ∀ z ∈ U, h z ^ 2 = z - a := fun z _ => by simpa [g₁] using hh_sq z
  have hh_diff : DifferentiableOn ℂ h U :=
    differentiableOn_of_sq_eq hUopen hh_cont hg₁_diff hh_sq' hg₁_nz
  have hh_inj : InjOn h U := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h12 : z₁ - a = z₂ - a := by rw [← hh_sq' z₁ hz₁, ← hh_sq' z₂ hz₂, heq]
    exact sub_left_inj.mp h12
  have hh0_ne : h 0 ≠ 0 := by
    intro h0
    have hsq0 := hh_sq' 0 h0U
    rw [h0, zero_pow two_ne_zero] at hsq0
    exact hg₁_nz 0 h0U (by simpa [g₁] using hsq0.symm)
  have hh_deriv0 : deriv h 0 ≠ 0 := by
    have hU_nhds : U ∈ 𝓝 (0 : ℂ) := hUopen.mem_nhds h0U
    have hh0 := (hh_diff 0 h0U).differentiableAt hU_nhds |>.hasDerivAt
    have hsq_at : HasDerivAt (fun z => h z ^ 2) (2 * h 0 * deriv h 0) 0 := by
      have hpow := hh0.pow 2
      convert hpow using 1
      ring
    have hsq_ev : (fun z => h z ^ 2) =ᶠ[𝓝 0] (fun z => z - a) := by
      filter_upwards [hU_nhds] with z hz; exact hh_sq' z hz
    have h1 : 2 * h 0 * deriv h 0 = 1 := by
      have hder : deriv (fun z => h z ^ 2) 0 = deriv (fun z : ℂ => z - a) 0 :=
        hsq_ev.deriv_eq
      rw [hsq_at.deriv] at hder
      have hg1 : deriv (fun z : ℂ => z - a) 0 = 1 := by
        simp
      rwa [hg1] at hder
    intro hd0
    rw [hd0, mul_zero] at h1
    exact zero_ne_one h1
  -- Open mapping at `0 ∈ U` puts a ball `ball (h 0) δ` inside `h '' U`.
  have hh_ana : AnalyticAt ℂ h 0 := hh_diff.analyticAt (hUopen.mem_nhds h0U)
  have hh_not_const : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), h z = h 0 := by
    intro hev
    have heq : h =ᶠ[𝓝 (0 : ℂ)] (fun _ => h 0) := hev
    have : deriv h 0 = 0 := by rw [heq.deriv_eq, deriv_const]
    exact hh_deriv0 this
  have hopen_map : 𝓝 (h 0) ≤ map h (𝓝 0) :=
    (hh_ana.eventually_constant_or_nhds_le_map_nhds).resolve_left hh_not_const
  have himg_nhds : h '' U ∈ 𝓝 (h 0) := hopen_map (image_mem_map (hUopen.mem_nhds h0U))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp himg_nhds
  -- Hence `h z` avoids `ball (-h 0) δ`, so `‖h z + h 0‖ ≥ δ` on `U`.
  have hdist_ge : ∀ z ∈ U, δ ≤ ‖h z + h 0‖ := by
    intro z hzU
    by_contra hlt
    push Not at hlt
    have hneg_mem : -h z ∈ ball (h 0) δ := by
      rw [mem_ball, dist_eq_norm, neg_sub_left, norm_neg, add_comm]
      exact hlt
    obtain ⟨w, hwU, hweq⟩ := hδ_sub hneg_mem
    have hzw : z = w := by
      have h12 : z - a = w - a := by
        calc z - a = h z ^ 2 := (hh_sq' z hzU).symm
          _ = h w ^ 2 := by rw [hweq]; ring
          _ = w - a := hh_sq' w hwU
      exact sub_left_inj.mp h12
    have hsum : h z + h z = 0 := by
      have hh_eq : h z = h w := by rw [hzw]
      calc h z + h z = h w + h z := congrArg (fun u => u + h z) hh_eq
        _ = (-h z) + h z := congrArg (fun u => u + h z) hweq
        _ = 0 := by ring
    have hz0 : h z = 0 := by
      have h2 : (2 : ℂ) * h z = 0 := by simpa [two_mul] using hsum
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hsq_z := hh_sq' z hzU
    rw [hz0, zero_pow two_ne_zero] at hsq_z
    exact hg₁_nz z hzU (by simpa [g₁] using hsq_z.symm)
  -- Map `z ↦ δ / (h z + h 0)` into `ball 0 1`, shift `0 ↦ 0` via `unitDiskAut`, and normalize.
  let F₀ : ℂ → ℂ := fun z => (δ : ℂ) / (h z + h 0)
  have hF₀_nz : ∀ z ∈ U, h z + h 0 ≠ 0 := fun z hz =>
    norm_pos_iff.mp (lt_of_lt_of_le hδ_pos (hdist_ge z hz))
  have hF₀_diff : DifferentiableOn ℂ F₀ U := fun z hz =>
    ((differentiableAt_const (δ : ℂ)).div
      ((hh_diff z hz).differentiableAt (hUopen.mem_nhds hz) |>.add_const (h 0))
      (hF₀_nz z hz)).differentiableWithinAt
  have hF₀_inj : InjOn F₀ U := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
    have h12 : h z₁ + h 0 = h z₂ + h 0 := by
      have := congrArg (fun u => (δ : ℂ) / u) heq
      simpa [F₀, hδc, hF₀_nz z₁ hz₁, hF₀_nz z₂ hz₂] using this
    exact hh_inj hz₁ hz₂ (add_right_cancel h12)
  have hF₀_maps : MapsTo F₀ U (closedBall 0 1) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    dsimp [F₀]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    exact div_le_one_of_le₀ (hdist_ge z hz) (norm_nonneg _)
  let F₁ : ℂ → ℂ := fun z => F₀ z - F₀ 0
  have hF₁_maps : MapsTo F₁ U (ball 0 (2 + 1)) := by
    intro z hz
    rw [mem_ball, dist_zero_right]
    have hz1 := hF₀_maps hz
    have h01 := hF₀_maps h0U
    rw [mem_closedBall, dist_zero_right] at hz1 h01
    calc ‖F₀ z - F₀ 0‖ ≤ ‖F₀ z‖ + ‖F₀ 0‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add hz1 h01
      _ < 2 + 1 := by norm_num
  have hF₁_deriv0 : deriv F₁ 0 ≠ 0 := by
    have hU_nhds : U ∈ 𝓝 (0 : ℂ) := hUopen.mem_nhds h0U
    have hh_at := (hh_diff 0 h0U).differentiableAt hU_nhds |>.hasDerivAt
    have hden_at : HasDerivAt (fun z => h z + h 0) (deriv h 0) 0 := hh_at.add_const (h 0)
    have hden0 : h 0 + h 0 ≠ 0 := hF₀_nz 0 h0U
    have hF₀_at : HasDerivAt F₀ (-((δ : ℂ) * deriv h 0) / (h 0 + h 0) ^ 2) 0 := by
      have hdiv := (hasDerivAt_const 0 (δ : ℂ)).div hden_at hden0
      convert hdiv using 1
      ring
    have hF₁_at : HasDerivAt F₁ (-((δ : ℂ) * deriv h 0) / (h 0 + h 0) ^ 2) 0 := by
      simpa [F₁] using hF₀_at.sub_const (F₀ 0)
    rw [hF₁_at.deriv]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hδ_pos.ne')
      hh_deriv0)) (pow_ne_zero 2 hden0)
  let d : ℂ := deriv F₁ 0
  let F : ℂ → ℂ := fun z => F₁ z / d
  refine ⟨F, 3 / ‖d‖, div_pos (by norm_num) (norm_pos_iff.mpr hF₁_deriv0),
    (hF₀_diff.sub_const (F₀ 0)).div_const d, ?_, ?_, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ h12
    exact hF₀_inj hz₁ hz₂ (sub_left_inj.mp ((div_left_inj' hF₁_deriv0).mp h12))
  · intro z hz
    rw [mem_ball, dist_zero_right]
    have hz3 := hF₁_maps hz
    rw [mem_ball, dist_zero_right] at hz3
    dsimp [F]
    rw [norm_div]
    exact div_lt_div_of_pos_right (by linarith) (norm_pos_iff.mpr hF₁_deriv0)
  · simp [F, F₁]
  · have hU_nhds : U ∈ 𝓝 (0 : ℂ) := hUopen.mem_nhds h0U
    have h1 := ((hF₀_diff.sub_const (F₀ 0)) 0 h0U).differentiableAt hU_nhds |>.hasDerivAt
    have h2 : HasDerivAt F (deriv F₁ 0 / d) 0 := h1.div_const d
    rw [h2.deriv]
    exact div_self hF₁_deriv0

/-! ## 3. Hurwitz's theorem for locally uniform limits of injective holomorphic maps -/

/-- **Planar Hurwitz theorem (univalent limit):** if `f_n : U → ℂ` are holomorphic and
injective on a connected open set `U` and converge locally uniformly on `U` to a nonconstant
function `g`, then `g` is injective on `U`. -/
theorem hurwitz_injOn {U : Set ℂ} (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf_diff : ∀ n, DifferentiableOn ℂ (f n) U)
    (hf_inj : ∀ n, InjOn (f n) U)
    (htend : TendstoLocallyUniformlyOn f g atTop U)
    (hg_nc : ¬ ∃ c : ℂ, ∀ z ∈ U, g z = c) :
    InjOn g U := by
  have hg_diff : DifferentiableOn ℂ g U :=
    htend.differentiableOn (Eventually.of_forall hf_diff) hUopen
  have hg_ana : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd hUopen
  have hderiv_tend : TendstoLocallyUniformlyOn (fun n => deriv (f n)) (deriv g) atTop U :=
    htend.deriv (Eventually.of_forall hf_diff) hUopen
  intro a ha b hb hab
  by_contra hne
  let h : ℂ → ℂ := fun z => g z - g b
  let hn : ℕ → ℂ → ℂ := fun n z => f n z - f n b
  have hh_ana : AnalyticOnNhd ℂ h U := hg_ana.sub analyticOnNhd_const
  have hh_not_ev0 : ¬ ∀ᶠ z in 𝓝 a, h z = 0 := by
    intro hev
    have heq0 : EqOn h 0 U :=
      hh_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUconn ha hev
    apply hg_nc
    refine ⟨g b, fun z hz => ?_⟩
    exact sub_eq_zero.mp (heq0 hz)
  have hha : h a = 0 := sub_eq_zero.mpr hab
  have hm_top : meromorphicOrderAt h a ≠ ⊤ := by
    intro htop
    apply hh_not_ev0
    have hev := (meromorphicOrderAt_eq_top_iff).mp htop
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with z hz
    by_cases hza : z = a
    · subst hza; exact hha
    · exact hz hza
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hm_top
  obtain ⟨q, hq_ana, hq_ne, hq_ev⟩ :=
    (meromorphicOrderAt_eq_int_iff (hh_ana a ha).meromorphicAt).1 hm.symm
  have hm_pos : 1 ≤ m := by
    have h0 : (0 : WithTop ℤ) ≤ meromorphicOrderAt h a := (hh_ana a ha).meromorphicOrderAt_nonneg
    have hne0 : m ≠ 0 := by
      intro hm0
      subst hm0
      have hval : h a = q a := by
        have hq0 : h =ᶠ[𝓝[≠] a] q := by
          filter_upwards [hq_ev] with z hz
          simpa using hz
        exact tendsto_nhds_unique_of_eventuallyEq
          ((hh_ana a ha).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (hq_ana.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hq0
      rw [hha] at hval
      exact hq_ne hval.symm
    have h0m : (0 : ℤ) ≤ m := by
      rw [← hm] at h0
      exact WithTop.coe_le_coe.mp h0
    omega
  -- Choose `r > 0` with `closedBall a r ⊆ U`, `b ∉ closedBall a r`, `q ≠ 0` on `closedBall a r`,
  -- and `h z = (z - a)^m * q z` on `closedBall a r`.
  have hU_nhds : U ∈ 𝓝 a := hUopen.mem_nhds ha
  have hb_nhds : ({b}ᶜ : Set ℂ) ∈ 𝓝 a := isOpen_compl_singleton.mem_nhds hne
  have hq_nz_nhds : ∀ᶠ z in 𝓝 a, q z ≠ 0 := hq_ana.continuousAt.eventually_ne hq_ne
  have hq_ana_nhds : ∀ᶠ z in 𝓝 a, AnalyticAt ℂ q z := hq_ana.eventually_analyticAt
  have hfac_nhds : ∀ᶠ z in 𝓝 a, h z = (z - a) ^ m * q z := by
    have hev : h =ᶠ[𝓝[≠] a] (fun z => (z - a) ^ m * q z) := by
      filter_upwards [hq_ev] with z hz
      simpa [smul_eq_mul] using hz
    exact ((hh_ana a ha).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (((analyticAt_id.sub analyticAt_const).zpow_nonneg (by omega)).mul hq_ana).continuousAt).mp hev
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hU_nhds (Filter.inter_mem hb_nhds
      (Filter.inter_mem hq_nz_nhds (Filter.inter_mem hq_ana_nhds hfac_nhds))))
  let r' : ℝ := r / 2
  have hr'_pos : 0 < r' := half_pos hr_pos
  have hcb_sub_ball : closedBall a r' ⊆ ball a r :=
    closedBall_subset_ball (half_lt_self hr_pos)
  have hcb_U : closedBall a r' ⊆ U := hcb_sub_ball.trans (hr_ball.trans inter_subset_left)
  have hb_not_cb : b ∉ closedBall a r' := fun hmem =>
    (hr_ball (hcb_sub_ball hmem)).2.1 rfl
  have hq_nz_cb : ∀ z ∈ closedBall a r', q z ≠ 0 := fun z hz =>
    (hr_ball (hcb_sub_ball hz)).2.2.1
  have hq_ana_cb : ∀ z ∈ closedBall a r', AnalyticAt ℂ q z := fun z hz =>
    (hr_ball (hcb_sub_ball hz)).2.2.2.1
  have hfac_cb : ∀ z ∈ closedBall a r', h z = (z - a) ^ m * q z := fun z hz =>
    (hr_ball (hcb_sub_ball hz)).2.2.2.2
  -- On `sphere a r'`, `h ≠ 0`.
  have hh_nz_sph : ∀ z ∈ sphere a r', h z ≠ 0 := by
    intro z hz
    have hz_cb : z ∈ closedBall a r' := sphere_subset_closedBall hz
    rw [hfac_cb z hz_cb]
    have hza : z - a ≠ 0 := sub_ne_zero.mpr (by
      intro h0
      subst h0
      rw [mem_sphere, dist_self] at hz
      linarith)
    exact mul_ne_zero (zpow_ne_zero m hza) (hq_nz_cb z hz_cb)
  -- Uniform convergence of `hn` and `deriv hn` on `sphere a r'`.
  have hf_unif : TendstoUniformlyOn f g atTop (closedBall a r') :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hUopen).mp htend
      (closedBall a r') hcb_U (isCompact_closedBall a r')
  have hfb_tend : Tendsto (fun n => f n b) atTop (𝓝 (g b)) :=
    htend.tendsto_at hb
  have hhn_unif : TendstoUniformlyOn hn h atTop (sphere a r') := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hf_ev := (Metric.tendstoUniformlyOn_iff.mp hf_unif) (ε / 2) (half_pos hε)
    have hb_ev := Filter.eventually_atTop.mpr
      ((Metric.tendsto_atTop.mp hfb_tend) (ε / 2) (half_pos hε))
    filter_upwards [hf_ev, hb_ev] with n hfn hbn z hz
    have h1 := hfn z (sphere_subset_closedBall hz)
    calc dist (h z) (hn n z)
        = ‖(g z - g b) - (f n z - f n b)‖ := by simp [dist_eq_norm, h, hn]
      _ = ‖(g z - f n z) + (f n b - g b)‖ := by ring_nf
      _ ≤ ‖g z - f n z‖ + ‖f n b - g b‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := by
          rw [← dist_eq_norm, ← dist_eq_norm]
          exact add_lt_add h1 hbn
      _ = ε := add_halves ε
  have hderiv_unif : TendstoUniformlyOn (fun n => deriv (hn n)) (deriv h) atTop (sphere a r') := by
    have hd : TendstoUniformlyOn (fun n => deriv (f n)) (deriv g) atTop (closedBall a r') :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hUopen).mp hderiv_tend
        (closedBall a r') hcb_U (isCompact_closedBall a r')
    have heq_n : ∀ n, EqOn (deriv (hn n)) (deriv (f n)) (sphere a r') := by
      intro n z hz
      have hU_z : U ∈ 𝓝 z := hUopen.mem_nhds (hcb_U (sphere_subset_closedBall hz))
      have hev : hn n =ᶠ[𝓝 z] (fun w => f n w - f n b) := Eventually.of_forall (fun _ => rfl)
      rw [hev.deriv_eq, deriv_sub_const]
    have heq_g : EqOn (deriv h) (deriv g) (sphere a r') := by
      intro z hz
      have hev : h =ᶠ[𝓝 z] (fun w => g w - g b) := Eventually.of_forall (fun _ => rfl)
      rw [hev.deriv_eq, deriv_sub_const]
    refine ((hd.mono sphere_subset_closedBall).congr
      (Eventually.of_forall fun n z hz => (heq_n n hz).symm)).congr_right ?_
    exact fun z hz => (heq_g hz).symm
  -- Hence `deriv (hn n) / hn n → deriv h / h` uniformly on `sphere a r'`.
  have hh_min : ∃ δ > 0, ∀ z ∈ sphere a r', δ ≤ ‖h z‖ := by
    have hcont : ContinuousOn (fun z => ‖h z‖) (sphere a r') :=
      (hh_ana.continuousOn.mono (sphere_subset_closedBall.trans hcb_U)).norm
    obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere a r').exists_isMinOn
      ⟨a + r', by simp [abs_of_pos hr'_pos]⟩ hcont
    exact ⟨‖h z₀‖, norm_pos_iff.mpr (hh_nz_sph z₀ hz₀), fun z hz => hmin hz⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hh_min
  have hlog_unif : TendstoUniformlyOn (fun n z => deriv (hn n) z / hn n z)
      (fun z => deriv h z / h z) atTop (sphere a r') := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    -- Bound `‖deriv h‖` on `sphere a r'`.
    have hdh_cont : ContinuousOn (fun z => ‖deriv h z‖) (sphere a r') :=
      ((hh_ana.deriv.continuousOn).mono (sphere_subset_closedBall.trans hcb_U)).norm
    obtain ⟨z₁, _, hmax⟩ := (isCompact_sphere a r').exists_isMaxOn
      ⟨a + r', by simp [abs_of_pos hr'_pos]⟩ hdh_cont
    let M : ℝ := max 1 ‖deriv h z₁‖
    have hM_pos : 0 < M := by positivity
    have hM_le : ∀ z ∈ sphere a r', ‖deriv h z‖ ≤ M := fun z hz =>
      le_trans (hmax hz) (le_max_right _ _)
    let η₁ : ℝ := min (δ / 2) (ε * δ ^ 2 / (4 * M))
    let η₂ : ℝ := ε * δ / 4
    have hη₁ : 0 < η₁ := lt_min (half_pos hδ_pos) (by positivity)
    have hη₂ : 0 < η₂ := by positivity
    have hf_ev := (Metric.tendstoUniformlyOn_iff.mp hhn_unif) η₁ hη₁
    have hd_ev := (Metric.tendstoUniformlyOn_iff.mp hderiv_unif) η₂ hη₂
    filter_upwards [hf_ev, hd_ev] with n hfn hdn z hz
    have hhz : δ ≤ ‖h z‖ := hδ_le z hz
    have hdhz : ‖deriv h z‖ ≤ M := hM_le z hz
    have hn_dist : ‖h z - hn n z‖ < η₁ := by simpa [dist_eq_norm] using hfn z hz
    have hdn_dist : ‖deriv h z - deriv (hn n) z‖ < η₂ := by simpa [dist_eq_norm] using hdn z hz
    have hhn_ge : δ / 2 < ‖hn n z‖ := by
      have h1 : ‖h z‖ - ‖hn n z‖ ≤ ‖h z - hn n z‖ := norm_sub_norm_le _ _
      have h2 : ‖h z - hn n z‖ < δ / 2 := lt_of_lt_of_le hn_dist (min_le_left _ _)
      linarith
    have hhn_ne : hn n z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hhz_ne : h z ≠ 0 := hh_nz_sph z hz
    have hdiff_eq : deriv h z / h z - deriv (hn n) z / hn n z =
        (deriv h z - deriv (hn n) z) / hn n z +
          deriv h z * (hn n z - h z) / (h z * hn n z) := by
      field_simp [hhz_ne, hhn_ne]; ring
    rw [dist_eq_norm, hdiff_eq]
    have hterm1 : ‖(deriv h z - deriv (hn n) z) / hn n z‖ < ε / 2 := by
      rw [norm_div]
      calc ‖deriv h z - deriv (hn n) z‖ / ‖hn n z‖
          < η₂ / (δ / 2) := div_lt_div₀ hdn_dist (le_of_lt hhn_ge) (by positivity) (by positivity)
        _ = ε / 2 := by dsimp [η₂]; field_simp [hδ_pos.ne']; norm_num
    have hterm2 : ‖deriv h z * (hn n z - h z) / (h z * hn n z)‖ < ε / 2 := by
      rw [norm_div, norm_mul, norm_mul]
      have hnum : ‖deriv h z‖ * ‖hn n z - h z‖ ≤ M * (ε * δ ^ 2 / (4 * M)) := by
        apply mul_le_mul hdhz ?_ (norm_nonneg _) hM_pos.le
        rw [norm_sub_rev]
        exact le_of_lt (lt_of_lt_of_le hn_dist (min_le_right _ _))
      have hden : δ * (δ / 2) < ‖h z‖ * ‖hn n z‖ :=
        mul_lt_mul' hhz hhn_ge (by positivity) (norm_pos_iff.mpr hhz_ne)
      calc ‖deriv h z‖ * ‖hn n z - h z‖ / (‖h z‖ * ‖hn n z‖)
          ≤ (M * (ε * δ ^ 2 / (4 * M))) / (‖h z‖ * ‖hn n z‖) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ < (M * (ε * δ ^ 2 / (4 * M))) / (δ * (δ / 2)) := by
            apply div_lt_div_of_pos_left (by positivity) (by positivity) hden
        _ = ε / 2 := by field_simp [hM_pos.ne', hδ_pos.ne']; norm_num
    calc ‖(deriv h z - deriv (hn n) z) / hn n z +
          deriv h z * (hn n z - h z) / (h z * hn n z)‖
        ≤ ‖(deriv h z - deriv (hn n) z) / hn n z‖ +
          ‖deriv h z * (hn n z - h z) / (h z * hn n z)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
      _ = ε := add_halves ε
  -- Circle integral limit
  have hcont_lim : ContinuousOn (fun z => deriv h z / h z) (sphere a r') :=
    (hh_ana.deriv.continuousOn.mono (sphere_subset_closedBall.trans hcb_U)).div
      (hh_ana.continuousOn.mono (sphere_subset_closedBall.trans hcb_U)) hh_nz_sph
  have hhn_nz_sph : ∀ n, ∀ z ∈ sphere a r', hn n z ≠ 0 := by
    intro n z hz h0
    have hfz : f n z = f n b := sub_eq_zero.mp h0
    have hzb : z = b := hf_inj n (hcb_U (sphere_subset_closedBall hz)) hb hfz
    exact hb_not_cb (hzb ▸ sphere_subset_closedBall hz)
  have hcont_seq : ∀ᶠ n in atTop,
      ContinuousOn (fun z => deriv (hn n) z / hn n z) (sphere a r') := by
    refine Eventually.of_forall fun n => ?_
    intro z hz
    have hzU : z ∈ U := hcb_U (sphere_subset_closedBall hz)
    have hfn_ana : AnalyticAt ℂ (f n) z :=
      (hf_diff n).analyticAt (hUopen.mem_nhds hzU)
    have hhn_ana : AnalyticAt ℂ (hn n) z := hfn_ana.sub analyticAt_const
    exact (hhn_ana.deriv.continuousAt.div hhn_ana.continuousAt
      (hhn_nz_sph n z hz)).continuousWithinAt
  have htend_int : Tendsto (fun n => ∮ z in C(a, r'), deriv (hn n) z / hn n z)
      atTop (𝓝 (∮ z in C(a, r'), deriv h z / h z)) :=
    hlog_unif.tendsto_circleIntegral_of_continuousOn hr'_pos.le hcont_seq
  -- Every `hn n` is nonvanishing on `closedBall a r'`, so its circle integral is `0`.
  have hint_zero : ∀ n, (∮ z in C(a, r'), deriv (hn n) z / hn n z) = 0 := by
    intro n
    have hhn_nz : ∀ z ∈ closedBall a r', hn n z ≠ 0 := by
      intro z hz h0
      have hfz : f n z = f n b := sub_eq_zero.mp h0
      have hzb : z = b := hf_inj n (hcb_U hz) hb hfz
      exact hb_not_cb (hzb ▸ hz)
    have hdiff_cb : ∀ z ∈ ball a r', DifferentiableAt ℂ (fun w => deriv (hn n) w / hn n w) z := by
      intro z hz
      have hzU : z ∈ U := hcb_U (ball_subset_closedBall hz)
      have hfn_ana : AnalyticAt ℂ (f n) z := (hf_diff n).analyticAt (hUopen.mem_nhds hzU)
      have hev_hn : hn n =ᶠ[𝓝 z] (fun w => f n w - f n b) := Eventually.of_forall (fun _ => rfl)
      have hhn_ana : AnalyticAt ℂ (hn n) z := hfn_ana.sub analyticAt_const
      exact hhn_ana.deriv.differentiableAt.div hhn_ana.differentiableAt
        (hhn_nz z (ball_subset_closedBall hz))
    have hcont_cb : ContinuousOn (fun w => deriv (hn n) w / hn n w) (closedBall a r') := by
      intro z hz
      have hzU : z ∈ U := hcb_U hz
      have hfn_ana : AnalyticAt ℂ (f n) z := (hf_diff n).analyticAt (hUopen.mem_nhds hzU)
      have hhn_ana : AnalyticAt ℂ (hn n) z := hfn_ana.sub analyticAt_const
      exact (hhn_ana.deriv.continuousAt.div hhn_ana.continuousAt (hhn_nz z hz)).continuousWithinAt
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr'_pos.le
      countable_empty hcont_cb (fun z hz => hdiff_cb z hz.1)
  have hlim_zero : (∮ z in C(a, r'), deriv h z / h z) = 0 :=
    tendsto_nhds_unique htend_int (by simp [hint_zero])
  -- On the other hand, `deriv h z / h z = (m : ℂ) * (z - a)⁻¹ + deriv q z / q z` on `sphere a r'`.
  have hq_int0 : (∮ z in C(a, r'), deriv q z / q z) = 0 := by
    have hdiff_q : ∀ z ∈ ball a r', DifferentiableAt ℂ (fun w => deriv q w / q w) z := by
      intro z hz
      have hqz := hq_ana_cb z (ball_subset_closedBall hz)
      exact hqz.deriv.differentiableAt.div hqz.differentiableAt
        (hq_nz_cb z (ball_subset_closedBall hz))
    have hcont_q : ContinuousOn (fun w => deriv q w / q w) (closedBall a r') := by
      intro z hz
      have hqz := hq_ana_cb z hz
      exact (hqz.deriv.continuousAt.div hqz.continuousAt (hq_nz_cb z hz)).continuousWithinAt
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr'_pos.le
      countable_empty hcont_q (fun z hz => hdiff_q z hz.1)
  have hsum_eq : EqOn (fun z => deriv h z / h z)
      (fun z => (m : ℂ) * (z - a)⁻¹ + deriv q z / q z) (sphere a r') := by
    intro z hz
    change deriv h z / h z = (m : ℂ) * (z - a)⁻¹ + deriv q z / q z
    have hz_cb : z ∈ closedBall a r' := sphere_subset_closedBall hz
    have hz_ball : z ∈ ball a r := hcb_sub_ball hz_cb
    have hev_fac : h =ᶠ[𝓝 z] (fun w => (w - a) ^ m * q w) := by
      filter_upwards [isOpen_ball.mem_nhds hz_ball] with w hw
      exact (hr_ball hw).2.2.2.2
    have hza : z - a ≠ 0 := sub_ne_zero.mpr (by
      intro h0; subst h0; rw [mem_sphere, dist_self] at hz; linarith)
    have hqa : AnalyticAt ℂ q z := hq_ana_cb z hz_cb
    have hqz : q z ≠ 0 := hq_nz_cb z hz_cb
    have hd_pow : HasDerivAt (fun w : ℂ => (w - a) ^ m) ((m : ℂ) * (z - a) ^ (m - 1)) z := by
      have hsub : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const a
      have hzpow : HasDerivAt (fun u : ℂ => u ^ m) ((m : ℂ) * (z - a) ^ (m - 1)) (z - a) :=
        hasDerivAt_zpow m (z - a) (Or.inl hza)
      simpa [Function.comp_def] using hzpow.comp z hsub
    have hd_fac : HasDerivAt (fun w => (w - a) ^ m * q w)
        ((m : ℂ) * (z - a) ^ (m - 1) * q z + (z - a) ^ m * deriv q z) z :=
      hd_pow.mul hqa.differentiableAt.hasDerivAt
    have hdh : deriv h z = (m : ℂ) * (z - a) ^ (m - 1) * q z + (z - a) ^ m * deriv q z := by
      rw [hev_fac.deriv_eq, hd_fac.deriv]
    rw [hdh, hfac_cb z hz_cb]
    have hpow_ne : (z - a) ^ m ≠ 0 := zpow_ne_zero m hza
    have hm_sub : (z - a) ^ (m - 1) / (z - a) ^ m = (z - a)⁻¹ := by
      rw [← zpow_sub₀ hza]; simp [sub_eq_add_neg]
    calc ((m : ℂ) * (z - a) ^ (m - 1) * q z + (z - a) ^ m * deriv q z) / ((z - a) ^ m * q z)
        = (m : ℂ) * ((z - a) ^ (m - 1) / (z - a) ^ m) + deriv q z / q z := by
          field_simp [hpow_ne, hqz]
      _ = (m : ℂ) * (z - a)⁻¹ + deriv q z / q z := by rw [hm_sub]
  have hint_eq : (∮ z in C(a, r'), deriv h z / h z) =
      ∮ z in C(a, r'), ((m : ℂ) * (z - a)⁻¹ + deriv q z / q z) :=
    circleIntegral.integral_congr hr'_pos.le hsum_eq
  have hci1 : CircleIntegrable (fun z => (m : ℂ) * (z - a)⁻¹) a r' := by
    have h := (circleIntegrable_sub_inv_iff (c := a) (w := a) (R := r')).mpr
      (Or.inr (by
        simp only [mem_sphere, dist_self, abs_of_pos hr'_pos]
        exact hr'_pos.ne'.symm))
    have hsm := CircleIntegrable.const_smul (a := (m : ℂ)) (f := fun z => (z - a)⁻¹) h
    convert hsm using 1
  have hci2 : CircleIntegrable (fun z => deriv q z / q z) a r' := by
    apply ContinuousOn.circleIntegrable hr'_pos.le
    intro z hz
    have hqz := hq_ana_cb z (sphere_subset_closedBall hz)
    exact (hqz.deriv.continuousAt.div hqz.continuousAt
      (hq_nz_cb z (sphere_subset_closedBall hz))).continuousWithinAt
  have h_int_eval : (∮ z in C(a, r'),
      ((m : ℂ) * (z - a)⁻¹ + deriv q z / q z)) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * I) := by
    rw [circleIntegral.integral_add hci1 hci2, hq_int0, add_zero,
      circleIntegral.integral_const_mul,
      circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hr'_pos)]
  have hmul_zero : (m : ℂ) * (2 * (Real.pi : ℂ) * I) = 0 := by
    rw [← h_int_eval, ← hint_eq, hlim_zero]
  have hm_ne : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hpi_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  exact mul_ne_zero hm_ne hpi_ne hmul_zero

end RiemannSurface.PlanarSchwarz

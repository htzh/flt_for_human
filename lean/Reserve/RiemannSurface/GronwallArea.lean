module

public import Reserve.RiemannSurface.KoebeGrowth
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

set_option autoImplicit false

open scoped Topology ComplexConjugate ENNReal
open Filter Complex Metric Set MeasureTheory

noncomputable section

namespace RiemannSurface.PlanarSchwarz

/-! ## 1. Conformal Jacobian wrappers (`MeasureTheory.Function.Jacobian`) -/

/-- The `ℝ`-linear map `w ↦ c * w` on `ℂ` has real determinant `‖c‖ ^ 2`. -/
lemma conformal_det (c : ℂ) :
    (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
      ℂ →ₗ[ℝ] ℂ).det = ‖c‖ ^ 2 := by
  let L : ℂ →ₗ[ℝ] ℂ :=
    (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
      ℂ →ₗ[ℝ] ℂ)
  rw [← LinearMap.det_toMatrix Complex.basisOneI L, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 0 0 = c.re := by
    simp [LinearMap.toMatrix_apply, L]
  have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 1 0 = c.im := by
    simp [LinearMap.toMatrix_apply, L]
  have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 0 1 = -c.im := by
    simp [LinearMap.toMatrix_apply, L]
  have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 1 1 = c.re := by
    simp [LinearMap.toMatrix_apply, L]
  rw [h00, h10, h01, h11, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma hasFDerivWithinAt_conformal {γ : ℂ → ℂ} {W : Set ℂ} {z : ℂ}
    (hγ : HasDerivAt γ (deriv γ z) z) :
    HasFDerivWithinAt γ
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv γ z)).restrictScalars ℝ) W z :=
  (hγ.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt

/-- Conformal area substitution for holomorphic maps on measurable subsets of `ℂ`. -/
theorem areaSubstitution {γ : ℂ → ℂ} {W : Set ℂ} (hW : MeasurableSet W)
    (hγ : ∀ z ∈ W, HasDerivAt γ (deriv γ z) z) (hinj : InjOn γ W) (F : ℂ → ℂ) :
    ∫ x in γ '' W, F x =
      ∫ w in W, F (γ w) * ((‖deriv γ w‖ ^ 2 : ℝ) : ℂ) := by
  have hf' : ∀ z ∈ W, HasFDerivWithinAt γ
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv γ z)).restrictScalars ℝ) W z :=
    fun z hz => hasFDerivWithinAt_conformal (hγ z hz)
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hW hf' hinj F]
  refine setIntegral_congr_fun hW (fun w _ => ?_)
  have hdet := conformal_det (deriv γ w)
  have hdet_nn : 0 ≤ ((((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (deriv γ w)).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ).det) := by
    rw [hdet]; positivity
  rw [ContinuousLinearMap.det, hdet, abs_of_nonneg (sq_nonneg ‖deriv γ w‖),
    Complex.real_smul, mul_comm]

/-- Volume of the image of a measurable set under an injective holomorphic map. -/
theorem volume_image_eq_lintegral_norm_deriv_sq {γ : ℂ → ℂ} {W : Set ℂ}
    (hW : MeasurableSet W) (hγ : ∀ z ∈ W, HasDerivAt γ (deriv γ z) z) (hinj : InjOn γ W) :
    volume (γ '' W) = ∫⁻ w in W, ENNReal.ofReal (‖deriv γ w‖ ^ 2) ∂volume := by
  have hf' : ∀ z ∈ W, HasFDerivWithinAt γ
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv γ z)).restrictScalars ℝ) W z :=
    fun z hz => hasFDerivWithinAt_conformal (hγ z hz)
  rw [← MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image volume hW hf' hinj]
  refine setLIntegral_congr_fun hW (fun w _ => ?_)
  have hdet := conformal_det (deriv γ w)
  rw [ContinuousLinearMap.det, hdet, abs_of_nonneg (sq_nonneg ‖deriv γ w‖)]

/-! ## 2. Polar annulus area integral via `PolarCoord` -/

/-- Polar-coordinate area integral on an annulus `{w : ℂ | r < ‖w‖ ∧ ‖w‖ < R}` (`0 ≤ r ≤ R`). -/
lemma lintegral_annulus_eq_polar {r R : ℝ} (hr : 0 ≤ r) (_hrR : r ≤ R)
    {φ : ℂ → ℝ} (_hφ_nn : ∀ w, 0 ≤ φ w) (hφ_meas : Measurable φ) :
    (∫⁻ w in {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R}, ENNReal.ofReal (φ w) ∂volume) =
      ∫⁻ ρ in Ioo r R, ENNReal.ofReal ρ *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (φ (ρ * Complex.exp (θ * I))) := by
  let A : Set ℂ := {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R}
  have hA : MeasurableSet A := by
    have : A = (fun w : ℂ => ‖w‖) ⁻¹' Ioo r R := rfl
    rw [this]
    exact measurableSet_Ioo.preimage continuous_norm.measurable
  let G : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal (φ w)
  have hG : Measurable G := ENNReal.measurable_ofReal.comp hφ_meas
  have hsymm_cont : Continuous (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    rw [show (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
        fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * I) by
      funext p
      exact Complex.polarCoord_symm_apply p]
    fun_prop
  let H : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal p.1 • (A.indicator G) (Complex.polarCoord.symm p)
  have hH : Measurable H := by
    exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((hG.indicator hA).comp hsymm_cont.measurable)
  rw [← lintegral_indicator hA]
  rw [← Complex.lintegral_comp_polarCoord_symm (A.indicator G)]
  change (∫⁻ p in Complex.polarCoord.target, H p ∂volume) = _
  rw [Complex.polarCoord_target, Measure.volume_eq_prod]
  rw [setLIntegral_prod H hH.aemeasurable.restrict]
  have hinner : ∀ ρ ∈ Ioi (0 : ℝ),
      (∫⁻ θ in Ioo (-Real.pi) Real.pi, H (ρ, θ)) =
        (Ioo r R).indicator (fun ρ : ℝ => ENNReal.ofReal ρ *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal (φ (ρ * Complex.exp (θ * I)))) ρ := by
    intro ρ hρ
    have hρpos : 0 < ρ := hρ
    have hnorm : ∀ θ : ℝ, ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by
      intro θ
      rw [Complex.norm_polarCoord_symm, abs_of_pos hρpos]
    have hsymm_eq : ∀ θ : ℝ,
        (Complex.polarCoord.symm (ρ, θ) : ℂ) = (ρ : ℂ) * Complex.exp (θ * I) := by
      intro θ
      rw [Complex.polarCoord_symm_apply, Complex.exp_ofReal_mul_I]
    have hmeasθ : Measurable (fun θ : ℝ => ENNReal.ofReal (φ (ρ * Complex.exp (θ * I)))) := by
      refine ENNReal.measurable_ofReal.comp (hφ_meas.comp ?_)
      fun_prop
    by_cases hρR : ρ ∈ Ioo r R
    · have hcongr : EqOn (fun θ : ℝ => H (ρ, θ))
          (fun θ : ℝ => ENNReal.ofReal ρ *
            ENNReal.ofReal (φ (ρ * Complex.exp (θ * I)))) (Ioo (-Real.pi) Real.pi) := by
        intro θ hθ
        dsimp [H]
        have hmem : Complex.polarCoord.symm (ρ, θ) ∈ A := by
          exact ⟨by rw [hnorm θ]; exact hρR.1, by rw [hnorm θ]; exact hρR.2⟩
        have hG_eq : (A.indicator G) (Complex.polarCoord.symm (ρ, θ)) =
            ENNReal.ofReal (φ ((ρ : ℂ) * Complex.exp (θ * I))) := by
          rw [Set.indicator_of_mem hmem]
          dsimp [G]
          rw [hsymm_eq θ]
        rw [hG_eq]
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
      rw [lintegral_const_mul _ hmeasθ]
      simp [Set.indicator_of_mem hρR]
    · have hzero : EqOn (fun θ : ℝ => H (ρ, θ)) (fun _ => 0)
          (Ioo (-Real.pi) Real.pi) := by
        intro θ hθ
        dsimp [H]
        have hnotmem : Complex.polarCoord.symm (ρ, θ) ∉ A := by
          intro hmem
          have hmemA : r < ‖Complex.polarCoord.symm (ρ, θ)‖ ∧
              ‖Complex.polarCoord.symm (ρ, θ)‖ < R := hmem
          rw [hnorm θ] at hmemA
          exact hρR hmemA
        have hG0 : (A.indicator G) (Complex.polarCoord.symm (ρ, θ)) = 0 :=
          Set.indicator_of_notMem hnotmem G
        rw [hG0, mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioo hzero]
      simp only [lintegral_zero, Set.indicator_of_notMem hρR]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  rw [setLIntegral_indicator measurableSet_Ioo]
  have hset : Ioo r R ∩ Ioi (0 : ℝ) = Ioo r R := by
    ext x
    constructor
    · exact fun hx => hx.1
    · intro hx
      exact ⟨hx, lt_of_le_of_lt hr hx.1⟩
  rw [hset]

private lemma circleAverage_comp_sq {F : ℂ → ℂ} (hF : ContinuousOn F (sphere 0 1)) :
    Real.circleAverage (fun z : ℂ => F (z ^ 2)) 0 1 = Real.circleAverage F 0 1 := by
  have hcont : Continuous (fun θ : ℝ => F (circleMap 0 1 θ)) := by
    exact hF.comp_continuous (continuous_circleMap 0 1)
      (fun θ => by simp)
  have hsq : ∀ θ : ℝ, (circleMap 0 1 θ) ^ 2 = circleMap 0 1 (2 * θ) := by
    intro θ
    simp only [circleMap_zero, Complex.ofReal_one, one_mul]
    rw [sq, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hper : Function.Periodic (fun θ : ℝ => F (circleMap 0 1 θ)) (2 * Real.pi) := by
    intro θ
    dsimp only
    congr 1
    exact periodic_circleMap 0 1 θ
  unfold Real.circleAverage
  congr 1
  have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), F ((circleMap 0 1 θ) ^ 2)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), F (circleMap 0 1 (2 * θ)) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [hsq θ]
  rw [h1]
  rw [intervalIntegral.integral_comp_mul_left
    (f := fun θ : ℝ => F (circleMap 0 1 θ)) (c := 2) (by norm_num : (2 : ℝ) ≠ 0)]
  have hi1 : IntervalIntegrable (fun θ : ℝ => F (circleMap 0 1 θ)) volume
      (0 : ℝ) (2 * Real.pi) := hcont.intervalIntegrable _ _
  have h4 : (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi := by ring
  rw [show (2 : ℝ) * 0 = 0 by ring, h4]
  have hi2 : IntervalIntegrable (fun θ : ℝ => F (circleMap 0 1 θ)) volume
      (2 * Real.pi) (4 * Real.pi) := hcont.intervalIntegrable _ _
  have hper2 : (∫ θ in (2 * Real.pi)..(4 * Real.pi),
        F (circleMap 0 1 θ)) = ∫ θ in (0 : ℝ)..(2 * Real.pi), F (circleMap 0 1 θ) := by
    have := hper.intervalIntegral_add_eq (2 * Real.pi) 0
    simpa [show (2 * Real.pi) + (2 * Real.pi) = 4 * Real.pi by ring, zero_add] using this
  have hsplit : (∫ θ in (0 : ℝ)..(4 * Real.pi), F (circleMap 0 1 θ)) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), F (circleMap 0 1 θ)) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi), F (circleMap 0 1 θ)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hper2]
  rw [hsplit]
  let J : ℂ := ∫ θ in (0 : ℝ)..(2 * Real.pi), F (circleMap 0 1 θ)
  have htwo : ((2 : ℝ)⁻¹) • (J + J) = J := by
    rw [show J + J = (2 : ℂ) * J by ring, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_ofNat]
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    field_simp
  exact htwo

private lemma circleAverage_comp_inv_pow_unit {F : ℂ → ℂ}
    (hF : ContinuousOn F (sphere 0 1)) :
    Real.circleAverage (fun z : ℂ => F ((z ^ 2)⁻¹)) 0 1 = Real.circleAverage F 0 1 := by
  have hzinv : ContinuousOn (fun z : ℂ => z⁻¹) (sphere 0 1) := by
    refine continuousOn_id.inv₀ ?_
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa using mem_sphere_iff_norm.mp hz
    intro h0
    have h0' : z = 0 := by simpa using h0
    rw [h0', norm_zero] at hz1
    norm_num at hz1
  have hFinv : ContinuousOn (fun z : ℂ => F z⁻¹) (sphere 0 1) := by
    refine hF.comp hzinv ?_
    intro z hz
    rw [mem_sphere_iff_norm] at hz ⊢
    simp only [sub_zero] at hz ⊢
    rw [norm_inv, hz, inv_one]
  calc Real.circleAverage (fun z : ℂ => F ((z ^ 2)⁻¹)) 0 1
      = Real.circleAverage (fun z : ℂ => (fun u : ℂ => F u⁻¹) (z ^ 2)) 0 1 := rfl
    _ = Real.circleAverage (fun u : ℂ => F u⁻¹) 0 1 := circleAverage_comp_sq hFinv
    _ = Real.circleAverage F 0 1 := Real.circleAverage_zero_one_congr_inv

private lemma circleAverage_comp_inv_pow {H : ℂ → ℂ} {ρ : ℝ} (hρ : 1 < ρ)
    (hH : DifferentiableOn ℂ H (ball 0 1)) :
    Real.circleAverage (fun w : ℂ => H ((w ^ 2)⁻¹)) 0 ρ =
      Real.circleAverage H 0 ((ρ ^ 2)⁻¹) := by
  set r : ℝ := (ρ ^ 2)⁻¹ with hr_def
  have hρpos : 0 < ρ := lt_trans zero_lt_one hρ
  have hr_pos : 0 < r := by rw [hr_def]; positivity
  have hr_lt : r < 1 := by
    rw [hr_def]
    exact inv_lt_one_of_one_lt₀ (by nlinarith [hρ])
  have hHc : ContinuousOn H (sphere 0 r) :=
    (hH.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hr_lt))).continuousOn
  have hF0_cont : ContinuousOn (fun u : ℂ => H ((r : ℂ) * u)) (sphere 0 1) := by
    refine hHc.comp (continuous_const.mul continuous_id).continuousOn ?_
    intro z hz
    rw [mem_sphere_iff_norm] at hz ⊢
    simp only [sub_zero] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hz, mul_one]
  have hcongr : EqOn (fun z : ℂ => (fun w : ℂ => H ((w ^ 2)⁻¹)) ((ρ : ℂ) * z))
      (fun z : ℂ => (fun u : ℂ => H ((r : ℂ) * u)) ((z ^ 2)⁻¹)) (sphere 0 1) := by
    intro z hz
    dsimp
    have hz_ne : z ≠ 0 := by
      have hz1 : ‖z‖ = 1 := by simpa using mem_sphere_iff_norm.mp hz
      intro h0
      rw [h0, norm_zero] at hz1
      norm_num at hz1
    have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρpos.ne'
    have hrc : ((r : ℝ) : ℂ) = ((ρ : ℂ) ^ 2)⁻¹ := by
      rw [hr_def, Complex.ofReal_inv, Complex.ofReal_pow]
    rw [mul_pow, mul_inv, hrc]
  calc Real.circleAverage (fun w : ℂ => H ((w ^ 2)⁻¹)) 0 ρ
      = Real.circleAverage
          (fun z : ℂ => (fun w : ℂ => H ((w ^ 2)⁻¹)) ((ρ : ℂ) * z + 0)) 0 1 := by
          rw [Real.circleAverage_eq_circleAverage_zero_one]
    _ = Real.circleAverage
          (fun z : ℂ => (fun u : ℂ => H ((r : ℂ) * u)) ((z ^ 2)⁻¹)) 0 1 := by
          apply Real.circleAverage_congr_sphere
          simpa using hcongr
    _ = Real.circleAverage (fun u : ℂ => H ((r : ℂ) * u)) 0 1 :=
          circleAverage_comp_inv_pow_unit hF0_cont
    _ = Real.circleAverage H 0 r := by
          simpa [mul_one, add_zero] using
            (Real.circleAverage_eq_circleAverage_zero_one (f := H) (c := 0) (R := r)).symm

private lemma circleAverage_inv_mul_eq_deriv {H : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hH : DifferentiableOn ℂ H (closedBall 0 r)) :
    Real.circleAverage (fun w : ℂ => H w * w⁻¹) 0 r = deriv H 0 := by
  rw [Real.circleAverage_eq_circleIntegral hr.ne']
  have hci : (∮ z in C(0, r), (z - 0)⁻¹ • (H z * z⁻¹)) =
      ∮ z in C(0, r), (1 / (z - 0) ^ 2) • H z := by
    refine circleIntegral.integral_congr hr.le fun z hz => ?_
    have hzr : ‖z‖ = r := by simpa using mem_sphere_iff_norm.mp hz
    have hz_ne : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hzr
      linarith
    field_simp [hz_ne]
    ring
  rw [hci, hH.deriv_eq_smul_circleIntegral hr, smul_smul]
  have hne : (2 * (Real.pi : ℂ) * I) ≠ 0 := two_pi_I_ne_zero
  rw [inv_mul_cancel₀ hne, one_smul]

private lemma circleAverage_comp_inv_pow_mul_sq {H : ℂ → ℂ} {ρ : ℝ} (hρ : 1 < ρ)
    (hH : DifferentiableOn ℂ H (ball 0 1)) :
    Real.circleAverage (fun w : ℂ => H ((w ^ 2)⁻¹) * (w ^ 2 / ((ρ : ℂ) ^ 2))) 0 ρ =
      (((ρ ^ 2)⁻¹ : ℝ) : ℂ) * deriv H 0 := by
  set r : ℝ := (ρ ^ 2)⁻¹ with hr_def
  have hρpos : 0 < ρ := lt_trans zero_lt_one hρ
  have hr_pos : 0 < r := by rw [hr_def]; positivity
  have hr_lt : r < 1 := by
    rw [hr_def]
    exact inv_lt_one_of_one_lt₀ (by nlinarith [hρ])
  have hHclosed : DifferentiableOn ℂ H (closedBall 0 r) :=
    hH.mono (closedBall_subset_ball hr_lt)
  have hHc : ContinuousOn H (sphere 0 r) :=
    (hH.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hr_lt))).continuousOn
  let J : ℂ → ℂ := fun u => H ((r : ℂ) * u⁻¹) * u
  have hJ_cont : ContinuousOn J (sphere 0 1) := by
    have hmap : MapsTo (fun u : ℂ => (r : ℂ) * u⁻¹) (sphere 0 1) (sphere 0 r) := by
      intro u hu
      rw [mem_sphere_iff_norm] at hu ⊢
      simp only [sub_zero] at hu ⊢
      have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_inv, hu, inv_one,
        mul_one]
    have hinv_cont : ContinuousOn (fun u : ℂ => (r : ℂ) * u⁻¹) (sphere 0 1) := by
      refine continuousOn_const.mul ?_
      refine continuousOn_id.inv₀ ?_
      intro u hu
      rw [mem_sphere_iff_norm] at hu
      simp only [sub_zero] at hu
      intro h0
      have h0' : u = 0 := by simpa using h0
      rw [h0', norm_zero] at hu
      norm_num at hu
    have hHcomp : ContinuousOn (fun u : ℂ => H ((r : ℂ) * u⁻¹)) (sphere 0 1) :=
      hHc.comp hinv_cont hmap
    exact hHcomp.mul continuousOn_id
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρpos.ne'
  have hrc : ((r : ℝ) : ℂ) = ((ρ : ℂ) ^ 2)⁻¹ := by
    rw [hr_def, Complex.ofReal_inv, Complex.ofReal_pow]
  have hcongr : EqOn
      (fun z : ℂ => (fun w : ℂ => H ((w ^ 2)⁻¹) * (w ^ 2 / ((ρ : ℂ) ^ 2))) ((ρ : ℂ) * z))
      (fun z : ℂ => J (z ^ 2)) (sphere 0 1) := by
    intro z hz
    dsimp [J]
    have hz_ne : z ≠ 0 := by
      have hz1 : ‖z‖ = 1 := by simpa using mem_sphere_iff_norm.mp hz
      intro h0; rw [h0, norm_zero] at hz1; norm_num at hz1
    have hsq : (((ρ : ℂ) * z) ^ 2)⁻¹ = (r : ℂ) * (z ^ 2)⁻¹ := by
      rw [mul_pow, mul_inv, hrc]
    rw [hsq]
    field_simp [hρc, hz_ne]
  calc Real.circleAverage
        (fun w : ℂ => H ((w ^ 2)⁻¹) * (w ^ 2 / ((ρ : ℂ) ^ 2))) 0 ρ
      = Real.circleAverage
          (fun z : ℂ => (fun w : ℂ => H ((w ^ 2)⁻¹) * (w ^ 2 / ((ρ : ℂ) ^ 2)))
            ((ρ : ℂ) * z + 0)) 0 1 := by
          rw [Real.circleAverage_eq_circleAverage_zero_one]
    _ = Real.circleAverage (fun z : ℂ => J (z ^ 2)) 0 1 := by
          apply Real.circleAverage_congr_sphere
          simpa using hcongr
    _ = Real.circleAverage J 0 1 := circleAverage_comp_sq hJ_cont
    _ = Real.circleAverage (fun z : ℂ => J z⁻¹) 0 1 :=
          Real.circleAverage_zero_one_congr_inv.symm
    _ = Real.circleAverage (fun z : ℂ => H ((r : ℂ) * z) * z⁻¹) 0 1 := by
          apply Real.circleAverage_congr_sphere
          intro z _
          dsimp [J]
          simp
    _ = ((r : ℝ) : ℂ) • Real.circleAverage (fun w : ℂ => H w * w⁻¹) 0 r := by
          have hscale := Real.circleAverage_eq_circleAverage_zero_one
            (f := fun w : ℂ => H w * w⁻¹) (c := 0) (R := r)
          have hsmul := Real.circleAverage_fun_smul (c := 0) (R := 1)
            (f := fun z : ℂ => (fun w : ℂ => H w * w⁻¹) ((r : ℂ) * z))
            (a := ((r : ℝ) : ℂ))
          have hpt : EqOn (fun z : ℂ => H ((r : ℂ) * z) * z⁻¹)
              (fun z : ℂ => ((r : ℝ) : ℂ) •
                ((fun w : ℂ => H w * w⁻¹) ((r : ℂ) * z))) (sphere 0 1) := by
            intro z hz
            have hz_ne : z ≠ 0 := by
              have hz1 : ‖z‖ = 1 := by simpa using mem_sphere_iff_norm.mp hz
              intro h0; rw [h0, norm_zero] at hz1; norm_num at hz1
            have hrc_ne : ((r : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr hr_pos.ne'
            simp only [smul_eq_mul]
            field_simp [hz_ne, hrc_ne]
          calc Real.circleAverage (fun z : ℂ => H ((r : ℂ) * z) * z⁻¹) 0 1
              = Real.circleAverage (fun z : ℂ => ((r : ℝ) : ℂ) •
                  ((fun w : ℂ => H w * w⁻¹) ((r : ℂ) * z))) 0 1 := by
                  apply Real.circleAverage_congr_sphere
                  simpa using hpt
            _ = ((r : ℝ) : ℂ) • Real.circleAverage
                  (fun z : ℂ => (fun w : ℂ => H w * w⁻¹) ((r : ℂ) * z)) 0 1 := by
                  rw [Real.circleAverage_fun_smul]
            _ = ((r : ℝ) : ℂ) • Real.circleAverage (fun w : ℂ => H w * w⁻¹) 0 r := by
                  have hsc : Real.circleAverage
                      (fun z : ℂ => (fun w : ℂ => H w * w⁻¹) ((r : ℂ) * z)) 0 1 =
                      Real.circleAverage (fun w : ℂ => H w * w⁻¹) 0 r := by
                    simpa [add_zero] using hscale.symm
                  rw [hsc]
    _ = ((r : ℝ) : ℂ) * deriv H 0 := by
          rw [circleAverage_inv_mul_eq_deriv hr_pos hHclosed]
          simp [smul_eq_mul]

private lemma fourier_coeff_on_zero {F : ℂ → ℂ} (_hF : ContinuousOn F (sphere 0 1))
    (h2pi : (0 : ℝ) < 2 * Real.pi) :
    fourierCoeffOn h2pi (fun θ : ℝ => F (circleMap 0 1 θ)) 0 =
      Real.circleAverage F 0 1 := by
  rw [fourierCoeffOn_eq_integral, Real.circleAverage_def]
  simp only [fourier_zero, Int.neg_zero, one_smul, sub_zero]
  congr 1
  rw [one_div]

private lemma fourier_coeff_on_neg_two {F : ℂ → ℂ} (_hF : ContinuousOn F (sphere 0 1))
    (h2pi : (0 : ℝ) < 2 * Real.pi) :
    fourierCoeffOn h2pi (fun θ : ℝ => F (circleMap 0 1 θ)) (-2) =
      Real.circleAverage (fun z : ℂ => F z * z ^ 2) 0 1 := by
  rw [fourierCoeffOn_eq_integral, Real.circleAverage_def]
  simp only [Int.neg_neg, sub_zero]
  congr 1
  · rw [one_div]
  · refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [fourier_coe_apply]
    simp only [circleMap_zero, Complex.ofReal_one, one_mul]
    rw [show 2 * ↑Real.pi * I * ((2 : ℤ) : ℂ) * ↑θ / ↑(2 * Real.pi - 0) =
      ((2 : ℕ) : ℂ) * (↑θ * I) by
        push_cast; field_simp [Real.pi_ne_zero]; ring]
    rw [← Complex.exp_nat_mul]
    simp [smul_eq_mul, mul_comm, mul_assoc]

private lemma circle_bessel {F : ℂ → ℂ} (hF : ContinuousOn F (sphere 0 1)) {A B : ℂ}
    (hA : Real.circleAverage F 0 1 = A)
    (hB : Real.circleAverage (fun z : ℂ => F z * z ^ 2) 0 1 = B) :
    ‖A‖ ^ 2 + ‖B‖ ^ 2 ≤ Real.circleAverage (fun z : ℂ => ‖F z‖ ^ 2) 0 1 := by
  let g : ℝ → ℂ := fun θ => F (circleMap 0 1 θ)
  have hg_cont : Continuous g := by
    exact hF.comp_continuous (continuous_circleMap 0 1) (fun θ => by simp)
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hIcc : IsCompact (Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc
  obtain ⟨C, hC⟩ := hIcc.exists_bound_of_continuousOn hg_cont.continuousOn
  have hL2 : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
    refine MemLp.of_bound hg_cont.aestronglyMeasurable C ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun x hx => hC x ⟨hx.1.le, hx.2⟩
  have hsum := hasSum_sq_fourierCoeffOn (a := (0 : ℝ)) (b := 2 * Real.pi) h2pi hL2
  have hle := Summable.sum_le_tsum (s := ({0, -2} : Finset ℤ))
    (f := fun i : ℤ => ‖fourierCoeffOn h2pi g i‖ ^ 2)
    (by intro i _; positivity) hsum.summable
  rw [hsum.tsum_eq] at hle
  have hc0 : fourierCoeffOn h2pi g 0 = A := by
    rw [fourier_coeff_on_zero hF h2pi, hA]
  have hcm2 : fourierCoeffOn h2pi g (-2) = B := by
    rw [fourier_coeff_on_neg_two hF h2pi, hB]
  simp only [Finset.sum_insert (by norm_num : (0 : ℤ) ∉ ({-2} : Finset ℤ)),
    Finset.sum_singleton, hc0, hcm2] at hle
  rw [Real.circleAverage_def]
  simpa [g, sub_zero] using hle

/-! ## 3. Exterior map `g(w) = 1 / (w⁻¹ * q (w⁻²))` and `GronwallB1Bound` -/

section GronwallProof

private lemma measurable_indicator_of_continuousOn_isOpen {s : Set ℂ} (hs : IsOpen s)
    {f : ℂ → ℝ} (hf : ContinuousOn f s) : Measurable (s.indicator f) := by
  classical
  rw [BorelSpace.measurable_eq (α := ℝ)]
  refine measurable_generateFrom fun t ht => ?_
  have h1 : s.indicator f ⁻¹' t = (s ∩ f ⁻¹' t) ∪ (if (0 : ℝ) ∈ t then sᶜ else ∅) := by
    ext z
    by_cases hzs : z ∈ s
    · simp [Set.indicator_of_mem hzs, hzs]
    · by_cases h0 : (0 : ℝ) ∈ t <;> simp [Set.indicator_of_notMem hzs, hzs, h0]
  rw [h1]
  refine (hf.isOpen_inter_preimage hs ht).measurableSet.union ?_
  split_ifs <;> simp [hs.isClosed_compl.measurableSet]

private lemma isPreconnected_annulus {r R : ℝ} (hr : 0 ≤ r) :
    IsPreconnected {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R} := by
  let φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp (p.2 * I)
  have hcont : Continuous φ := by fun_prop
  have himg : φ '' (Ioo r R ×ˢ univ) = {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R} := by
    ext w
    constructor
    · rintro ⟨⟨ρ, θ⟩, ⟨hρ, _⟩, rfl⟩
      have hρpos : 0 < ρ := lt_of_le_of_lt hr hρ.1
      have hnorm : ‖φ (ρ, θ)‖ = ρ := by
        dsimp [φ]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρpos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [mem_setOf_eq, hnorm]
      exact hρ
    · intro hw
      refine ⟨(‖w‖, Complex.arg w), ⟨hw, trivial⟩, ?_⟩
      dsimp [φ]
      exact Complex.norm_mul_exp_arg_mul_I w
  rw [← himg]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image φ hcont.continuousOn

private lemma exterior_second_order {p : ℂ → ℂ} (hp_diff : DifferentiableOn ℂ p (ball 0 1))
    (hp0 : p 0 = 1) {r : ℝ} (hr : 1 < r) :
    let b₁ : ℂ := -deriv p 0
    let H : ℂ → ℂ := fun z => p z - 2 * z * deriv p z
    let g : ℂ → ℂ := fun w => w * p ((w ^ 2)⁻¹)
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      (∀ w : ℂ, r ≤ ‖w‖ → ‖g w - (w - b₁ / w)‖ ≤ K₁ / ‖w‖ ^ 3) ∧
      (∀ w : ℂ, r ≤ ‖w‖ → ‖w * H ((w ^ 2)⁻¹) - (w + b₁ / w)‖ ≤ K₂ / ‖w‖ ^ 3) := by
  intro b₁ H g
  have hp_ana : AnalyticOnNhd ℂ p (ball 0 1) := hp_diff.analyticOnNhd isOpen_ball
  have hH_diff : DifferentiableOn ℂ H (ball 0 1) := by
    have hlin : DifferentiableOn ℂ (fun z : ℂ => 2 * z) (ball 0 1) := by fun_prop
    exact hp_diff.sub (hlin.mul hp_ana.deriv.differentiableOn)
  have hH0 : H 0 = 1 := by simp [H, hp0]
  have hdH0 : deriv H 0 = b₁ := by
    have hdp_ana : AnalyticAt ℂ (deriv p) 0 := (hp_ana 0 (mem_ball_self zero_lt_one)).deriv
    have hterm : HasDerivAt (fun z => 2 * z * deriv p z) (2 * deriv p 0) 0 := by
      have h1 : HasDerivAt (fun z : ℂ => 2 * z) 2 0 := by
        simpa using (hasDerivAt_id 0).const_mul (2 : ℂ)
      have h := h1.mul hdp_ana.differentiableAt.hasDerivAt
      convert h using 1
      ring
    have hp_at : HasDerivAt p (deriv p 0) 0 :=
      (hp_ana 0 (mem_ball_self zero_lt_one)).differentiableAt.hasDerivAt
    have hH_at : HasDerivAt H (deriv p 0 - 2 * deriv p 0) 0 := by
      have h := hp_at.sub hterm
      convert h using 1
    rw [hH_at.deriv]
    dsimp [b₁]; ring
  let ρ₀ : ℝ := (1 + r⁻¹) / 2
  have hr_inv_lt1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hρ₀_lt : ρ₀ < 1 := by dsimp [ρ₀]; linarith
  have hr_inv_lt : r⁻¹ < ρ₀ := by dsimp [ρ₀]; linarith
  have hball_nhds : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
  let dp1 := dslope p 0
  let dp2 := dslope dp1 0
  let dH1 := dslope H 0
  let dH2 := dslope dH1 0
  have hdp1_diff : DifferentiableOn ℂ dp1 (ball 0 1) :=
    (Complex.differentiableOn_dslope hball_nhds).mpr hp_diff
  have hdp2_diff : DifferentiableOn ℂ dp2 (ball 0 1) :=
    (Complex.differentiableOn_dslope hball_nhds).mpr hdp1_diff
  have hdH1_diff : DifferentiableOn ℂ dH1 (ball 0 1) :=
    (Complex.differentiableOn_dslope hball_nhds).mpr hH_diff
  have hdH2_diff : DifferentiableOn ℂ dH2 (ball 0 1) :=
    (Complex.differentiableOn_dslope hball_nhds).mpr hdH1_diff
  obtain ⟨K₁, hK₁⟩ := (isCompact_closedBall (0 : ℂ) ρ₀).exists_bound_of_continuousOn
    (hdp2_diff.continuousOn.mono (closedBall_subset_ball hρ₀_lt))
  obtain ⟨K₂, hK₂⟩ := (isCompact_closedBall (0 : ℂ) ρ₀).exists_bound_of_continuousOn
    (hdH2_diff.continuousOn.mono (closedBall_subset_ball hρ₀_lt))
  refine ⟨max 0 K₁, max 0 K₂, le_max_left _ _, le_max_left _ _, ?_, ?_⟩
  · intro w hw
    have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (lt_trans zero_lt_one hr) hw
    have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
    let z : ℂ := (w ^ 2)⁻¹
    have hz_ne : z ≠ 0 := inv_ne_zero (pow_ne_zero 2 hw_ne)
    have hz_mem : z ∈ closedBall (0 : ℂ) ρ₀ := by
      rw [mem_closedBall, dist_zero_right]
      dsimp [z]
      rw [norm_inv, norm_pow]
      have h1 : (‖w‖ ^ 2)⁻¹ ≤ ‖w‖⁻¹ := by
        rw [inv_le_inv₀ (sq_pos_of_pos hw_pos) hw_pos]
        nlinarith [lt_of_lt_of_le hr hw]
      exact h1.trans ((inv_anti₀ (lt_trans zero_lt_one hr) hw).trans hr_inv_lt.le)
    have hp_exp : p z - (1 - b₁ * z) = z ^ 2 * dp2 z := by
      have h1 : p z - 1 = z * dp1 z := by
        dsimp [dp1]
        rw [dslope_of_ne p hz_ne, slope_def_module, hp0, sub_zero, smul_eq_mul]
        field_simp [hz_ne]
      have h2 : dp1 z - (-b₁) = z * dp2 z := by
        have hdp1_0 : dp1 0 = -b₁ := by simp [dp1, dslope_same, b₁]
        dsimp [dp2]
        rw [dslope_of_ne dp1 hz_ne, slope_def_module, hdp1_0, sub_zero, smul_eq_mul]
        field_simp [hz_ne]
      calc p z - (1 - b₁ * z) = (p z - 1) - (-b₁) * z := by ring
        _ = z * (dp1 z - (-b₁)) := by rw [h1]; ring
        _ = z ^ 2 * dp2 z := by rw [h2]; ring
    have hg_exp : g w - (w - b₁ / w) = w * (z ^ 2 * dp2 z) := by
      have hz_mul : w * (b₁ * z) = b₁ / w := by dsimp [z]; field_simp [hw_ne]
      calc g w - (w - b₁ / w) = w * p z - w + b₁ / w := by
            dsimp [g, z]
            ring
        _ = w * p z - w + w * (b₁ * z) := by rw [hz_mul]
        _ = w * (p z - (1 - b₁ * z)) := by ring
        _ = w * (z ^ 2 * dp2 z) := by rw [hp_exp]
    rw [hg_exp, norm_mul, norm_mul, norm_pow]
    have hz_norm : ‖z‖ = (‖w‖ ^ 2)⁻¹ := by dsimp [z]; rw [norm_inv, norm_pow]
    rw [hz_norm]
    calc ‖w‖ * (((‖w‖ ^ 2)⁻¹) ^ 2 * ‖dp2 z‖)
        = ‖dp2 z‖ / ‖w‖ ^ 3 := by field_simp [hw_pos.ne']
      _ ≤ max 0 K₁ / ‖w‖ ^ 3 :=
          div_le_div_of_nonneg_right (le_trans (hK₁ z hz_mem) (le_max_right _ _)) (by positivity)
  · intro w hw
    have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (lt_trans zero_lt_one hr) hw
    have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
    let z : ℂ := (w ^ 2)⁻¹
    have hz_ne : z ≠ 0 := inv_ne_zero (pow_ne_zero 2 hw_ne)
    have hz_mem : z ∈ closedBall (0 : ℂ) ρ₀ := by
      rw [mem_closedBall, dist_zero_right]
      dsimp [z]
      rw [norm_inv, norm_pow]
      have h1 : (‖w‖ ^ 2)⁻¹ ≤ ‖w‖⁻¹ := by
        rw [inv_le_inv₀ (sq_pos_of_pos hw_pos) hw_pos]
        nlinarith [lt_of_lt_of_le hr hw]
      exact h1.trans ((inv_anti₀ (lt_trans zero_lt_one hr) hw).trans hr_inv_lt.le)
    have hH_exp : H z - (1 + b₁ * z) = z ^ 2 * dH2 z := by
      have h1 : H z - 1 = z * dH1 z := by
        dsimp [dH1]
        rw [dslope_of_ne H hz_ne, slope_def_module, hH0, sub_zero, smul_eq_mul]
        field_simp [hz_ne]
      have h2 : dH1 z - b₁ = z * dH2 z := by
        have hdH1_0 : dH1 0 = b₁ := by simp [dH1, dslope_same, hdH0]
        dsimp [dH2]
        rw [dslope_of_ne dH1 hz_ne, slope_def_module, hdH1_0, sub_zero, smul_eq_mul]
        field_simp [hz_ne]
      calc H z - (1 + b₁ * z) = (H z - 1) - b₁ * z := by ring
        _ = z * (dH1 z - b₁) := by rw [h1]; ring
        _ = z ^ 2 * dH2 z := by rw [h2]; ring
    have hwH_exp : w * H z - (w + b₁ / w) = w * (z ^ 2 * dH2 z) := by
      have hz_mul : w * (b₁ * z) = b₁ / w := by dsimp [z]; field_simp [hw_ne]
      calc w * H z - (w + b₁ / w) = w * H z - w - b₁ / w := by ring
        _ = w * H z - w - w * (b₁ * z) := by rw [hz_mul]
        _ = w * (H z - (1 + b₁ * z)) := by ring
        _ = w * (z ^ 2 * dH2 z) := by rw [hH_exp]
    rw [hwH_exp, norm_mul, norm_mul, norm_pow]
    have hz_norm : ‖z‖ = (‖w‖ ^ 2)⁻¹ := by dsimp [z]; rw [norm_inv, norm_pow]
    rw [hz_norm]
    calc ‖w‖ * (((‖w‖ ^ 2)⁻¹) ^ 2 * ‖dH2 z‖)
        = ‖dH2 z‖ / ‖w‖ ^ 3 := by field_simp [hw_pos.ne']
      _ ≤ max 0 K₂ / ‖w‖ ^ 3 :=
          div_le_div_of_nonneg_right (le_trans (hK₂ z hz_mem) (le_max_right _ _)) (by positivity)

private lemma bessel_annulus_lower_bound {q : ℂ → ℂ} (hq_diff : DifferentiableOn ℂ q (ball 0 1))
    (hq_nz : ∀ z ∈ ball 0 1, q z ≠ 0) (hq_one : q 0 = 1)
    (hodd_inj : InjOn (fun z => z * q (z ^ 2)) (ball 0 1))
    {r R : ℝ} (hr : 1 < r) (hrR : r < R) :
    let g : ℂ → ℂ := fun w => w * (q ((w ^ 2)⁻¹))⁻¹
    ENNReal.ofReal (Real.pi * (R ^ 2 - r ^ 2 + ‖deriv q 0‖ ^ 2 * (r ^ (-2 : ℤ) - R ^ (-2 : ℤ)))) ≤
      volume (g '' {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R}) := by
  intro g
  let p : ℂ → ℂ := fun z => (q z)⁻¹
  let H : ℂ → ℂ := fun z => p z - 2 * z * deriv p z
  have hp_diff : DifferentiableOn ℂ p (ball 0 1) := hq_diff.inv hq_nz
  have hp_ana : AnalyticOnNhd ℂ p (ball 0 1) := hp_diff.analyticOnNhd isOpen_ball
  have hp0 : p 0 = 1 := by simp [p, hq_one]
  have hdp0 : deriv p 0 = -deriv q 0 := by
    have hq_at : HasDerivAt q (deriv q 0) 0 :=
      ((hq_diff 0 (mem_ball_self zero_lt_one)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hp_at : HasDerivAt (fun z : ℂ => (q z)⁻¹) (-deriv q 0 / (q 0) ^ 2) 0 :=
      hq_at.inv (hq_nz 0 (mem_ball_self zero_lt_one))
    have h := hp_at.deriv
    simp only [p, hq_one] at h ⊢
    simpa using h
  have hH_diff : DifferentiableOn ℂ H (ball 0 1) := by
    have hlin : DifferentiableOn ℂ (fun z : ℂ => 2 * z) (ball 0 1) := by fun_prop
    exact hp_diff.sub (hlin.mul hp_ana.deriv.differentiableOn)
  have hH0 : H 0 = 1 := by simp [H, hp0]
  have hdH0 : deriv H 0 = deriv q 0 := by
    have hdp_ana : AnalyticAt ℂ (deriv p) 0 := (hp_ana 0 (mem_ball_self zero_lt_one)).deriv
    have hterm : HasDerivAt (fun z => 2 * z * deriv p z) (2 * deriv p 0) 0 := by
      have h1 : HasDerivAt (fun z : ℂ => 2 * z) 2 0 := by
        simpa using (hasDerivAt_id 0).const_mul (2 : ℂ)
      have h := h1.mul hdp_ana.differentiableAt.hasDerivAt
      convert h using 1
      ring
    have hp_at : HasDerivAt p (deriv p 0) 0 :=
      (hp_ana 0 (mem_ball_self zero_lt_one)).differentiableAt.hasDerivAt
    have hH_at : HasDerivAt H (deriv p 0 - 2 * deriv p 0) 0 := by
      have h := hp_at.sub hterm
      convert h using 1
    rw [hH_at.deriv, hdp0]; ring
  let A : Set ℂ := {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hA_meas : MeasurableSet A := hA_open.measurableSet
  have hg_deriv : ∀ w : ℂ, 1 < ‖w‖ → HasDerivAt g (H ((w ^ 2)⁻¹)) w := by
    intro w hw
    have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hw)
    have hz_ball : (w ^ 2)⁻¹ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_inv, norm_pow]
      exact inv_lt_one_of_one_lt₀ (by nlinarith)
    have hp_at : HasDerivAt p (deriv p ((w ^ 2)⁻¹)) ((w ^ 2)⁻¹) :=
      (hp_ana _ hz_ball).differentiableAt.hasDerivAt
    have hinv_at : HasDerivAt (fun u : ℂ => (u ^ 2)⁻¹) (-(2 * w) / (w ^ 2) ^ 2) w := by
      have hsq : HasDerivAt (fun u : ℂ => u ^ 2) (2 * w) w := by
        have h := (hasDerivAt_id w).pow 2
        convert h using 1
        · ext u; simp
        · simp [pow_one]
      exact hsq.inv (pow_ne_zero 2 hw_ne)
    have hmul := (hasDerivAt_id w).mul (hp_at.comp w hinv_at)
    convert hmul using 1
    · rfl
    · dsimp [H, p]
      field_simp [hw_ne]
      ring
  have hg_inj : InjOn g A := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hw₁_gt : 1 < ‖w₁‖ := lt_trans hr hw₁.1
    have hw₂_gt : 1 < ‖w₂‖ := lt_trans hr hw₂.1
    have hz₁ : w₁⁻¹ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_inv]; exact inv_lt_one_of_one_lt₀ hw₁_gt
    have hz₂ : w₂⁻¹ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_inv]; exact inv_lt_one_of_one_lt₀ hw₂_gt
    have hf_eq : w₁⁻¹ * q ((w₁⁻¹) ^ 2) = w₂⁻¹ * q ((w₂⁻¹) ^ 2) := by
      have hg₁ : (g w₁)⁻¹ = w₁⁻¹ * q ((w₁⁻¹) ^ 2) := by
        dsimp [g]; rw [inv_pow, mul_inv, inv_inv, mul_comm]
      have hg₂ : (g w₂)⁻¹ = w₂⁻¹ * q ((w₂⁻¹) ^ 2) := by
        dsimp [g]; rw [inv_pow, mul_inv, inv_inv, mul_comm]
      rw [← hg₁, ← hg₂, heq]
    exact inv_injective (hodd_inj hz₁ hz₂ hf_eq)
  have hvol := volume_image_eq_lintegral_norm_deriv_sq hA_meas
    (fun w hw => by
      have hd := hg_deriv w (lt_trans hr hw.1)
      rwa [hd.deriv])
    hg_inj
  have hcongr_deriv : Set.EqOn (fun w => ENNReal.ofReal (‖deriv g w‖ ^ 2))
      (fun w => ENNReal.ofReal (‖H ((w ^ 2)⁻¹)‖ ^ 2)) A := by
    intro w hw
    dsimp only
    rw [(hg_deriv w (lt_trans hr hw.1)).deriv]
  rw [hvol, setLIntegral_congr_fun hA_meas hcongr_deriv]
  let φ : ℂ → ℝ := A.indicator (fun w => ‖H ((w ^ 2)⁻¹)‖ ^ 2)
  have hH_cont_A : ContinuousOn (fun w => ‖H ((w ^ 2)⁻¹)‖ ^ 2) A := by
    intro w hw
    have hw_gt : 1 < ‖w‖ := lt_trans hr hw.1
    have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hw_gt)
    have hz_ball : (w ^ 2)⁻¹ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_inv, norm_pow]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
    have hinv_at : ContinuousAt (fun u : ℂ => (u ^ 2)⁻¹) w :=
      ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hw_ne))
    have hH_at : ContinuousAt H ((w ^ 2)⁻¹) :=
      (hH_diff _ hz_ball).continuousWithinAt.continuousAt (isOpen_ball.mem_nhds hz_ball)
    have hcomp_at : ContinuousAt (fun u : ℂ => H ((u ^ 2)⁻¹)) w :=
      ContinuousAt.comp (x := w) hH_at hinv_at
    exact ((hcomp_at.norm.pow 2)).continuousWithinAt
  have hφ_meas : Measurable φ := measurable_indicator_of_continuousOn_isOpen hA_open hH_cont_A
  have hφ_eq : (∫⁻ w in A, ENNReal.ofReal (‖H ((w ^ 2)⁻¹)‖ ^ 2)) =
      ∫⁻ w in A, ENNReal.ofReal (φ w) :=
    setLIntegral_congr_fun hA_meas (fun w hw => by simp [φ, Set.indicator_of_mem hw])
  rw [hφ_eq, lintegral_annulus_eq_polar (by linarith) hrR.le
    (fun w => by by_cases hw : w ∈ A <;> simp [φ, hw, sq_nonneg]) hφ_meas]
  have hρ_bound : ∀ ρ ∈ Ioo r R,
      ENNReal.ofReal (2 * Real.pi * (ρ + ‖deriv q 0‖ ^ 2 * ρ ^ (-3 : ℤ))) ≤
        ENNReal.ofReal ρ *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (φ (ρ * Complex.exp (θ * I))) := by
    intro ρ hρ
    have hρ1 : 1 < ρ := lt_trans hr hρ.1
    have hρpos : 0 < ρ := lt_trans zero_lt_one hρ1
    let F : ℂ → ℂ := fun z => H (((ρ : ℂ) * z) ^ 2)⁻¹
    have hF_cont : ContinuousOn F (sphere 0 1) := by
      intro z hz
      have hz1 : ‖z‖ = 1 := by simpa using mem_sphere_iff_norm.mp hz
      have hρz_ne : (ρ : ℂ) * z ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hρpos.ne')
          (norm_pos_iff.mp (by rw [hz1]; exact zero_lt_one))
      have hz_ball : (((ρ : ℂ) * z) ^ 2)⁻¹ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball, dist_zero_right, norm_inv, norm_pow, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρpos.le, hz1, mul_one]
        exact inv_lt_one_of_one_lt₀ (by nlinarith)
      have hcomp_at : ContinuousAt (fun u : ℂ => (((ρ : ℂ) * u) ^ 2)⁻¹) z :=
        ((continuousAt_const.mul continuousAt_id).pow 2).inv₀ (pow_ne_zero 2 hρz_ne)
      have hH_at : ContinuousAt H ((((ρ : ℂ) * z) ^ 2)⁻¹) :=
        (hH_diff _ hz_ball).continuousWithinAt.continuousAt (isOpen_ball.mem_nhds hz_ball)
      have hcomp2 : ContinuousAt (fun u : ℂ => H ((((ρ : ℂ) * u) ^ 2)⁻¹)) z :=
        ContinuousAt.comp (x := z) hH_at hcomp_at
      exact hcomp2.continuousWithinAt
    have hA_val : Real.circleAverage F 0 1 = 1 := by
      have h1 : Real.circleAverage F 0 1 = Real.circleAverage (fun w => H ((w ^ 2)⁻¹)) 0 ρ := by
        simpa [F, add_zero] using
          (Real.circleAverage_eq_circleAverage_zero_one (f := fun w => H ((w ^ 2)⁻¹))
            (c := 0) (R := ρ)).symm
      rw [h1, circleAverage_comp_inv_pow hρ1 hH_diff]
      have hrad : (ρ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
      have hcl : DiffContOnCl ℂ H (ball 0 |(ρ ^ 2)⁻¹|) := by
        rw [abs_of_pos (by positivity)]
        refine DifferentiableOn.diffContOnCl ?_
        rw [closure_ball (0 : ℂ) (by positivity)]
        exact hH_diff.mono (closedBall_subset_ball hrad)
      rw [hcl.circleAverage, hH0]
    have hB_val : Real.circleAverage (fun z => F z * z ^ 2) 0 1 =
        (((ρ ^ 2)⁻¹ : ℝ) : ℂ) * deriv q 0 := by
      have h1 : Real.circleAverage (fun z => F z * z ^ 2) 0 1 =
          Real.circleAverage (fun w => H ((w ^ 2)⁻¹) * (w ^ 2 / (ρ : ℂ) ^ 2)) 0 ρ := by
        have hsc := (Real.circleAverage_eq_circleAverage_zero_one
          (f := fun w => H ((w ^ 2)⁻¹) * (w ^ 2 / (ρ : ℂ) ^ 2)) (c := 0) (R := ρ)).symm
        rw [← hsc]
        apply Real.circleAverage_congr_sphere
        intro z _
        have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρpos.ne'
        dsimp [F]
        rw [add_zero, mul_pow]
        field_simp [hρc]
      rw [h1, circleAverage_comp_inv_pow_mul_sq hρ1 hH_diff, hdH0]
    have hbes := circle_bessel hF_cont hA_val hB_val
    have hbes_real : 1 + ‖deriv q 0‖ ^ 2 * ρ ^ (-4 : ℤ) ≤
        Real.circleAverage (fun z => ‖F z‖ ^ 2) 0 1 := by
      have h1 : ‖(1 : ℂ)‖ ^ 2 = 1 := by simp
      have h2 : ‖(((ρ ^ 2)⁻¹ : ℝ) : ℂ) * deriv q 0‖ ^ 2 = ‖deriv q 0‖ ^ 2 * ρ ^ (-4 : ℤ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
          inv_pow, ← pow_mul]
        have : (ρ ^ 4)⁻¹ = ρ ^ (-4 : ℤ) := by simp [zpow_neg, zpow_natCast]
        rw [this]; ring
      rwa [h1, h2] at hbes
    have hint_eq : (2 * Real.pi) * Real.circleAverage (fun z => ‖F z‖ ^ 2) 0 1 =
        ∫ θ in Ioo (-Real.pi) Real.pi, φ (ρ * Complex.exp (θ * I)) := by
      have hcontθ : Continuous (fun θ : ℝ => ‖F (circleMap 0 1 θ)‖ ^ 2) :=
        (hF_cont.comp_continuous (continuous_circleMap 0 1) (fun _ => by simp)).norm.pow 2
      have hper : Function.Periodic (fun θ : ℝ => ‖F (circleMap 0 1 θ)‖ ^ 2) (2 * Real.pi) := by
        intro θ; dsimp; rw [periodic_circleMap 0 1 θ]
      have hshift : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (circleMap 0 1 θ)‖ ^ 2) =
          ∫ θ in (-Real.pi)..Real.pi, ‖F (circleMap 0 1 θ)‖ ^ 2 := by
        simpa [sub_neg_eq_add, two_mul] using
          (hper.intervalIntegral_add_eq (-Real.pi) 0).symm
      have hcirc_val : (2 * Real.pi) * Real.circleAverage (fun z => ‖F z‖ ^ 2) 0 1 =
          ∫ θ in (-Real.pi)..Real.pi, ‖F (circleMap 0 1 θ)‖ ^ 2 := by
        rw [Real.circleAverage_def, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul, hshift]
      rw [hcirc_val, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
      have hmemA : (ρ : ℂ) * Complex.exp (θ * I) ∈ A := by
        change r < ‖(ρ : ℂ) * Complex.exp (θ * I)‖ ∧ ‖(ρ : ℂ) * Complex.exp (θ * I)‖ < R
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρpos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hρ
      dsimp [φ, F]
      rw [Set.indicator_of_mem hmemA]
      simp [circleMap_zero]
    have hRHS_eq : ENNReal.ofReal (∫ θ in Ioo (-Real.pi) Real.pi, φ (ρ * Complex.exp (θ * I))) =
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (φ (ρ * Complex.exp (θ * I))) := by
      have hcontθ : Continuous (fun θ : ℝ => ‖F (circleMap 0 1 θ)‖ ^ 2) :=
        (hF_cont.comp_continuous (continuous_circleMap 0 1) (fun _ => by simp)).norm.pow 2
      have hIcc_int : IntegrableOn (fun θ : ℝ => φ (ρ * Complex.exp (θ * I)))
          (Ioo (-Real.pi) Real.pi) := by
        have hcongr : EqOn (fun θ : ℝ => φ (ρ * Complex.exp (θ * I)))
            (fun θ : ℝ => ‖F (circleMap 0 1 θ)‖ ^ 2) (Ioo (-Real.pi) Real.pi) := by
          intro θ _
          have hmemA : (ρ : ℂ) * Complex.exp (θ * I) ∈ A := by
            change r < ‖(ρ : ℂ) * Complex.exp (θ * I)‖ ∧ ‖(ρ : ℂ) * Complex.exp (θ * I)‖ < R
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρpos.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hρ
          dsimp [φ, F]; rw [Set.indicator_of_mem hmemA]; simp [circleMap_zero]
        exact ((hcontθ.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
          hcongr.symm measurableSet_Ioo)
      rw [← ofReal_integral_eq_lintegral_ofReal hIcc_int
        (ae_of_all _ fun θ => by by_cases hw : (ρ : ℂ) * Complex.exp (θ * I) ∈ A <;>
          simp [φ, hw, sq_nonneg])]
    rw [← hRHS_eq, ← ENNReal.ofReal_mul hρpos.le]
    apply ENNReal.ofReal_le_ofReal
    rw [← hint_eq]
    have hmul : 2 * Real.pi * (ρ + ‖deriv q 0‖ ^ 2 * ρ ^ (-3 : ℤ)) =
        ρ * (2 * Real.pi * (1 + ‖deriv q 0‖ ^ 2 * ρ ^ (-4 : ℤ))) := by
      have hpow : ρ * ρ ^ (-4 : ℤ) = ρ ^ (-3 : ℤ) := by
        have h1 : (1 : ℤ) + (-4 : ℤ) = -3 := by norm_num
        rw [← zpow_one_add₀ hρpos.ne' (-4), h1]
      calc 2 * Real.pi * (ρ + ‖deriv q 0‖ ^ 2 * ρ ^ (-3 : ℤ))
          = 2 * Real.pi * ρ + (2 * Real.pi * ‖deriv q 0‖ ^ 2) * ρ ^ (-3 : ℤ) := by ring
        _ = 2 * Real.pi * ρ + (2 * Real.pi * ‖deriv q 0‖ ^ 2) * (ρ * ρ ^ (-4 : ℤ)) := by
            rw [hpow]
        _ = ρ * (2 * Real.pi * (1 + ‖deriv q 0‖ ^ 2 * ρ ^ (-4 : ℤ))) := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbes_real Real.two_pi_pos.le) hρpos.le
  have hlint_le :
      (∫⁻ ρ in Ioo r R, ENNReal.ofReal (2 * Real.pi * (ρ + ‖deriv q 0‖ ^ 2 * ρ ^ (-3 : ℤ)))) ≤
        ∫⁻ ρ in Ioo r R, ENNReal.ofReal ρ *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (φ (ρ * Complex.exp (θ * I))) :=
    setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun ρ hρ => hρ_bound ρ hρ)
  refine le_trans ?_ hlint_le
  have hint_fn : IntegrableOn
      (fun ρ : ℝ => 2 * Real.pi * (ρ + ‖deriv q 0‖ ^ 2 * ρ ^ (-3 : ℤ))) (Ioo r R) := by
    have hcont_on : ContinuousOn
        (fun ρ : ℝ => 2 * Real.pi * (ρ + ‖deriv q 0‖ ^ 2 * ρ ^ (-3 : ℤ))) (Icc r R) := by
      intro ρ hρ
      have hρpos : 0 < ρ := lt_of_lt_of_le (lt_trans zero_lt_one hr) (by linarith [hρ.1])
      exact (continuousAt_const.mul (continuousAt_id.add
        (continuousAt_const.mul (continuousAt_id.zpow₀ (-3) (Or.inl hρpos.ne'))))).continuousWithinAt
    exact hcont_on.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnn : ∀ᵐ ρ ∂volume.restrict (Ioo r R),
      0 ≤ 2 * Real.pi * (ρ + ‖deriv q 0‖ ^ 2 * ρ ^ (-3 : ℤ)) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact ae_of_all _ fun ρ hρ => by
      have : 0 < ρ := lt_trans zero_lt_one (lt_trans hr hρ.1)
      positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint_fn hnn,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hrR.le]
  have hFTC :
      (∫ ρ in r..R, 2 * Real.pi * (ρ + ‖deriv q 0‖ ^ 2 * ρ ^ (-3 : ℤ))) =
        Real.pi * (R ^ 2 - r ^ 2 + ‖deriv q 0‖ ^ 2 * (r ^ (-2 : ℤ) - R ^ (-2 : ℤ))) := by
    have hprim : ∀ ρ ∈ uIcc r R,
        HasDerivAt (fun x : ℝ => Real.pi * (x ^ 2 - ‖deriv q 0‖ ^ 2 * x ^ (-2 : ℤ)))
          (2 * Real.pi * (ρ + ‖deriv q 0‖ ^ 2 * ρ ^ (-3 : ℤ))) ρ := by
      intro ρ hρ
      rw [uIcc_of_le hrR.le] at hρ
      have hρpos : 0 < ρ := lt_trans zero_lt_one (lt_of_lt_of_le hr hρ.1)
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * ρ) ρ := by
        have h := (hasDerivAt_id ρ).pow 2
        convert h using 1
        · ext x; simp
        · simp [pow_one]
      have h2 : HasDerivAt (fun x : ℝ => x ^ (-2 : ℤ)) ((-2 : ℤ) * ρ ^ (-3 : ℤ)) ρ := by
        simpa using hasDerivAt_zpow (-2) ρ (Or.inl hρpos.ne')
      have h3 := (h1.sub (h2.const_mul (‖deriv q 0‖ ^ 2))).const_mul Real.pi
      convert h3 using 1
      norm_num; ring
    have hint_iv : IntervalIntegrable
        (fun ρ : ℝ => 2 * Real.pi * (ρ + ‖deriv q 0‖ ^ 2 * ρ ^ (-3 : ℤ))) volume r R := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrR.le,
        integrableOn_Ioc_iff_integrableOn_Ioo]
      exact hint_fn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint_iv]
    ring
  rw [hFTC]

set_option maxHeartbeats 1000000 in
/-- Upper bound on `volume (g '' A(r, R))` for large `R`, via the star-shaped polar map
`Ψ (t + θ * I) = t * g (R * exp (θ * I))` and `lintegral_abs_det_fderiv_eq_addHaar_image`. -/
private lemma star_polar_upper_bound {q : ℂ → ℂ} (hq_diff : DifferentiableOn ℂ q (ball 0 1))
    (hq_nz : ∀ z ∈ ball 0 1, q z ≠ 0) (hq_one : q 0 = 1)
    (hodd_inj : InjOn (fun z => z * q (z ^ 2)) (ball 0 1))
    {r : ℝ} (hr : 1 < r) :
    let g : ℂ → ℂ := fun w => w * (q ((w ^ 2)⁻¹))⁻¹
    ∃ (R₀ C_err : ℝ), r < R₀ ∧ 0 ≤ C_err ∧ ∀ R : ℝ, R₀ ≤ R →
      volume (g '' {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R}) ≤
        ENNReal.ofReal (Real.pi * R ^ 2 + C_err / R) := by
  intro g
  let p : ℂ → ℂ := fun z => (q z)⁻¹
  let H : ℂ → ℂ := fun z => p z - 2 * z * deriv p z
  have hp_diff : DifferentiableOn ℂ p (ball 0 1) := hq_diff.inv hq_nz
  have hp_ana : AnalyticOnNhd ℂ p (ball 0 1) := hp_diff.analyticOnNhd isOpen_ball
  have hp0 : p 0 = 1 := by simp [p, hq_one]
  let b₁ : ℂ := -deriv p 0
  obtain ⟨K₁, K₂, hK₁_nn, hK₂_nn, hg_asymp, hwH_asymp⟩ :=
    exterior_second_order hp_diff hp0 hr
  let C1 : ℝ := ‖b₁‖ + K₁
  let C2 : ℝ := ‖b₁‖ + K₂
  let M : ℝ := max C1 C2
  let R₀ : ℝ := max (2 * r) (max 8 (8 * M + 8))
  have hR₀_r : r < R₀ := by
    have : 2 * r ≤ R₀ := le_max_left _ _
    linarith
  have hM_nn : 0 ≤ M := le_max_of_le_left (by positivity)
  let B_err : ℝ := K₁ + K₂ + C1 * C2
  let C_err : ℝ := Real.pi * B_err
  have hB_nn : 0 ≤ B_err := by positivity
  have hC_err_nn : 0 ≤ C_err := by positivity
  refine ⟨R₀, C_err, hR₀_r, hC_err_nn, fun R hR => ?_⟩
  have hR_ge8 : 8 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hR_pos : 0 < R := by linarith
  have hRr : r < R := lt_of_lt_of_le hR₀_r hR
  have hg_close : ∀ w : ℂ, R / 2 ≤ ‖w‖ →
      ‖g w - w‖ ≤ C1 / ‖w‖ ∧ 3 / 4 * ‖w‖ ≤ ‖g w‖ ∧ g w ≠ 0 := by
    intro w hw
    have hw_r : r ≤ ‖w‖ := by
      have : 2 * r ≤ R := le_trans (le_max_left _ _) hR
      linarith
    have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (by linarith) hw
    have h1 := hg_asymp w hw_r
    have h2 : ‖g w - w‖ ≤ C1 / ‖w‖ := by
      have htri : ‖g w - w‖ ≤ ‖g w - (w - b₁ / w)‖ + ‖b₁ / w‖ := by
        have hle := norm_add_le (g w - (w - b₁ / w)) (-(b₁ / w))
        rw [norm_neg] at hle
        convert hle using 1
        ring
      calc ‖g w - w‖ ≤ ‖g w - (w - b₁ / w)‖ + ‖b₁ / w‖ := htri
        _ ≤ K₁ / ‖w‖ ^ 3 + ‖b₁‖ / ‖w‖ := by rw [norm_div]; exact add_le_add h1 le_rfl
        _ ≤ K₁ / ‖w‖ + ‖b₁‖ / ‖w‖ := by
            refine add_le_add ?_ le_rfl
            apply div_le_div_of_nonneg_left hK₁_nn hw_pos
            have h1lt : 1 < ‖w‖ := lt_of_lt_of_le hr hw_r
            nlinarith [sq_nonneg ‖w‖, hw_pos, h1lt]
        _ = C1 / ‖w‖ := by dsimp [C1]; ring
    have h4M : 4 * M + 4 ≤ ‖w‖ := by
      have : 8 * M + 8 ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
      linarith
    have hdiff_le : ‖g w - w‖ ≤ ‖w‖ / 4 := by
      calc ‖g w - w‖ ≤ C1 / ‖w‖ := h2
        _ ≤ M / ‖w‖ := div_le_div_of_nonneg_right (le_max_left _ _) hw_pos.le
        _ ≤ M := div_le_self hM_nn (by linarith)
        _ ≤ ‖w‖ / 4 := by linarith
    have hge : 3 / 4 * ‖w‖ ≤ ‖g w‖ := by
      have := norm_sub_norm_le w (g w)
      rw [norm_sub_rev] at this
      linarith
    exact ⟨h2, hge, norm_pos_iff.mp (by linarith)⟩
  have hlog_pos : ∀ w : ℂ, R ≤ ‖w‖ → 0 < (w * H ((w ^ 2)⁻¹) / g w).re ∧
      0 < (p ((w ^ 2)⁻¹)).re := by
    intro w hw
    have hw_r : r ≤ ‖w‖ := le_trans (le_of_lt hRr) hw
    have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hR_pos hw
    have h4M : 4 * M + 4 ≤ ‖w‖ := by
      have : 8 * M + 8 ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
      linarith
    obtain ⟨hg1, hg_ge, hg_ne⟩ := hg_close w (by linarith)
    have hwH1 : ‖w * H ((w ^ 2)⁻¹) - w‖ ≤ C2 / ‖w‖ := by
      have h1 := hwH_asymp w hw_r
      have htri : ‖w * H ((w ^ 2)⁻¹) - w‖ ≤
          ‖w * H ((w ^ 2)⁻¹) - (w + b₁ / w)‖ + ‖b₁ / w‖ := by
        have hle := norm_add_le (w * H ((w ^ 2)⁻¹) - (w + b₁ / w)) (b₁ / w)
        rw [sub_eq_add_neg, add_assoc] at hle
        convert hle using 1
        ring
      calc ‖w * H ((w ^ 2)⁻¹) - w‖
          ≤ ‖w * H ((w ^ 2)⁻¹) - (w + b₁ / w)‖ + ‖b₁ / w‖ := htri
        _ ≤ K₂ / ‖w‖ ^ 3 + ‖b₁‖ / ‖w‖ := by rw [norm_div]; exact add_le_add h1 le_rfl
        _ ≤ K₂ / ‖w‖ + ‖b₁‖ / ‖w‖ := by
            refine add_le_add ?_ le_rfl
            apply div_le_div_of_nonneg_left hK₂_nn hw_pos
            have h1lt : 1 < ‖w‖ := lt_of_lt_of_le hr hw_r
            nlinarith [sq_nonneg ‖w‖, hw_pos, h1lt]
        _ = C2 / ‖w‖ := by dsimp [C2]; ring
    have hp_close : ‖p ((w ^ 2)⁻¹) - 1‖ ≤ C1 / ‖w‖ ^ 2 := by
      have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
      have hmul : w * (p ((w ^ 2)⁻¹) - 1) = g w - w := by dsimp [g]; ring
      have hdiv : p ((w ^ 2)⁻¹) - 1 = (g w - w) / w := by
        rw [eq_div_iff_mul_eq hw_ne, mul_comm]
        exact hmul
      rw [hdiv, norm_div]
      calc ‖g w - w‖ / ‖w‖ ≤ (C1 / ‖w‖) / ‖w‖ := div_le_div_of_nonneg_right hg1 hw_pos.le
        _ = C1 / ‖w‖ ^ 2 := by ring
    have hp_lt : ‖p ((w ^ 2)⁻¹) - 1‖ < 1 / 4 := by
      calc ‖p ((w ^ 2)⁻¹) - 1‖ ≤ C1 / ‖w‖ ^ 2 := hp_close
        _ ≤ M / ‖w‖ := by
            refine div_le_div₀ hM_nn (le_max_left _ _) hw_pos ?_
            nlinarith
        _ < 1 / 4 := by rw [div_lt_iff₀ hw_pos]; linarith
    have hp_re : 0 < (p ((w ^ 2)⁻¹)).re := by
      have := Complex.abs_re_le_norm (p ((w ^ 2)⁻¹) - 1)
      have hre : (p ((w ^ 2)⁻¹) - 1).re = (p ((w ^ 2)⁻¹)).re - 1 := by simp
      linarith [abs_le.mp (le_of_lt (lt_of_le_of_lt this hp_lt))]
    have hnum_lt : ‖w * H ((w ^ 2)⁻¹) - g w‖ ≤ (C1 + C2) / ‖w‖ := by
      have htri : ‖w * H ((w ^ 2)⁻¹) - g w‖ ≤
          ‖w * H ((w ^ 2)⁻¹) - w‖ + ‖g w - w‖ := by
        have h := norm_sub_le_norm_sub_add_norm_sub (w * H ((w ^ 2)⁻¹)) w (g w)
        rw [← norm_sub_rev (g w) w] at h
        exact h
      calc ‖w * H ((w ^ 2)⁻¹) - g w‖
          ≤ ‖w * H ((w ^ 2)⁻¹) - w‖ + ‖g w - w‖ := htri
        _ ≤ C2 / ‖w‖ + C1 / ‖w‖ := add_le_add hwH1 hg1
        _ = (C1 + C2) / ‖w‖ := by ring
    have hratio_lt : ‖w * H ((w ^ 2)⁻¹) / g w - 1‖ < 1 / 2 := by
      have heq : w * H ((w ^ 2)⁻¹) / g w - 1 = (w * H ((w ^ 2)⁻¹) - g w) / g w := by
        field_simp [hg_ne]
      rw [heq, norm_div]
      have hC12 : C1 + C2 ≤ 2 * M := by
        have h1 : C1 ≤ M := le_max_left _ _
        have h2 : C2 ≤ M := le_max_right _ _
        linarith
      have hnum_le : (C1 + C2) / ‖w‖ ≤ 2 * M := by
        have hC12_nn : 0 ≤ C1 + C2 := by positivity
        have hden : 1 ≤ ‖w‖ := by linarith
        have hle : (C1 + C2) / ‖w‖ ≤ C1 + C2 := div_le_self hC12_nn hden
        linarith [hC12, hle]
      calc ‖w * H ((w ^ 2)⁻¹) - g w‖ / ‖g w‖
          ≤ ((C1 + C2) / ‖w‖) / (3 / 4 * ‖w‖) :=
            div_le_div₀ (by positivity) hnum_lt (by linarith) hg_ge
        _ ≤ (2 * M) / (3 / 4 * ‖w‖) := by
            refine div_le_div₀ (by linarith [hM_nn]) hnum_le (by linarith) le_rfl
        _ < 1 / 2 := by
            have hMlt : M < ‖w‖ / 8 := by
              have h8R : 8 * M + 8 ≤ R :=
                le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
              linarith
            rw [div_lt_iff₀ (by linarith)]
            nlinarith [hw_pos]
    have hratio_re : 0 < (w * H ((w ^ 2)⁻¹) / g w).re := by
      have := Complex.abs_re_le_norm (w * H ((w ^ 2)⁻¹) / g w - 1)
      have hre : (w * H ((w ^ 2)⁻¹) / g w - 1).re = (w * H ((w ^ 2)⁻¹) / g w).re - 1 := by simp
      linarith [abs_le.mp (le_of_lt (lt_of_le_of_lt this hratio_lt))]
    exact ⟨hratio_re, hp_re⟩
  let wCirc : ℝ → ℂ := fun θ => (R : ℂ) * Complex.exp (θ * I)
  have hwCirc_norm : ∀ θ : ℝ, ‖wCirc θ‖ = R := fun θ => by
    dsimp [wCirc]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  let Ψ : ℂ → ℂ := fun z => (z.re : ℂ) * g (wCirc z.im)
  let α : ℝ → ℝ := fun θ => θ + (Complex.log (p ((wCirc θ ^ 2)⁻¹))).im
  have hg_deriv_R : ∀ w : ℂ, 1 < ‖w‖ → HasDerivAt g (H ((w ^ 2)⁻¹)) w := by
    intro w hw
    have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hw)
    have hz_ball : (w ^ 2)⁻¹ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_inv, norm_pow]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
    have hp_at : HasDerivAt p (deriv p ((w ^ 2)⁻¹)) ((w ^ 2)⁻¹) :=
      (hp_ana _ hz_ball).differentiableAt.hasDerivAt
    have hinv_at : HasDerivAt (fun u : ℂ => (u ^ 2)⁻¹) (-(2 * w) / (w ^ 2) ^ 2) w := by
      have hsq : HasDerivAt (fun u : ℂ => u ^ 2) (2 * w) w := by
        have h := (hasDerivAt_id w).pow 2
        convert h using 1
        · ext u; simp
        · simp [pow_one]
      exact hsq.inv (pow_ne_zero 2 hw_ne)
    have hmul := (hasDerivAt_id w).mul (hp_at.comp w hinv_at)
    convert hmul using 1
    · rfl
    · dsimp [H, p]
      field_simp [hw_ne]
      ring
  have hα_deriv : ∀ θ : ℝ,
      HasDerivAt α ((wCirc θ * H ((wCirc θ ^ 2)⁻¹) / g (wCirc θ)).re) θ := by
    intro θ
    have hw_norm : R ≤ ‖wCirc θ‖ := (hwCirc_norm θ).ge
    have hw_ne : wCirc θ ≠ 0 := norm_pos_iff.mp (by rw [hwCirc_norm]; exact hR_pos)
    have hpos := hlog_pos (wCirc θ) hw_norm
    let u : ℝ → ℂ := fun t => p ((wCirc t ^ 2)⁻¹)
    have hu_slit : u θ ∈ Complex.slitPlane := Or.inl hpos.2
    have hw_at : HasDerivAt wCirc (I * wCirc θ) θ := by
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * I)) (I * Complex.exp (θ * I)) θ := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I θ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I
        simpa [mul_comm] using h1.cexp
      simpa [wCirc, mul_left_comm, mul_comm] using hexp.const_mul (R : ℂ)
    have hz_ball : (wCirc θ ^ 2)⁻¹ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_inv, norm_pow, hwCirc_norm θ]
      exact inv_lt_one_of_one_lt₀ (by nlinarith)
    have hp_at : HasDerivAt p (deriv p ((wCirc θ ^ 2)⁻¹)) ((wCirc θ ^ 2)⁻¹) :=
      (hp_ana _ hz_ball).differentiableAt.hasDerivAt
    have hinv_at : HasDerivAt (fun w : ℂ => (w ^ 2)⁻¹) (-(2 * wCirc θ) / (wCirc θ ^ 2) ^ 2)
        (wCirc θ) := by
      have hsq : HasDerivAt (fun w : ℂ => w ^ 2) (2 * wCirc θ) (wCirc θ) := by
        have h := (hasDerivAt_id (wCirc θ)).pow 2
        convert h using 1
        · ext u; simp
        · simp [pow_one]
      exact hsq.inv (pow_ne_zero 2 hw_ne)
    have hu_at : HasDerivAt u
        (deriv p ((wCirc θ ^ 2)⁻¹) * (-(2 * wCirc θ) / (wCirc θ ^ 2) ^ 2) * (I * wCirc θ)) θ := by
      have h := (hp_at.comp (wCirc θ) hinv_at).scomp θ hw_at
      convert h using 1
      · ext t; simp [u, Function.comp_def]
      · ring
    have hlog_at := (Complex.hasDerivAt_log hu_slit).scomp θ hu_at
    have him_at : HasDerivAt (fun t : ℝ => (Complex.log (u t)).im)
        ((deriv p ((wCirc θ ^ 2)⁻¹) * (-(2 * wCirc θ) / (wCirc θ ^ 2) ^ 2) * (I * wCirc θ)) / u θ).im θ := by
      have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hlog_at
      convert h1 using 1
      · ext t; simp [Function.comp_def]
      · simp only [div_eq_mul_inv, smul_eq_mul, Complex.imCLM_apply]
    have hu_ne : u θ ≠ 0 := Complex.slitPlane_ne_zero hu_slit
    have hqz_ne : q ((wCirc θ ^ 2)⁻¹) ≠ 0 := hq_nz _ hz_ball
    have hdiv_eq :
        (deriv p ((wCirc θ ^ 2)⁻¹) * (-(2 * wCirc θ) / (wCirc θ ^ 2) ^ 2) * (I * wCirc θ)) / u θ =
          I * (wCirc θ * H ((wCirc θ ^ 2)⁻¹) / g (wCirc θ) - 1) := by
      dsimp [g, H, u, p]
      field_simp [hw_ne, hqz_ne]
      ring
    have hsum_at : HasDerivAt α
        (1 + (deriv p ((wCirc θ ^ 2)⁻¹) * (-(2 * wCirc θ) / (wCirc θ ^ 2) ^ 2) * (I * wCirc θ) / u θ).im) θ := by
      have h := (hasDerivAt_id θ).add him_at
      convert h using 1
      ext t; rfl
    have hratio_eq : 1 + (deriv p ((wCirc θ ^ 2)⁻¹) * (-(2 * wCirc θ) / (wCirc θ ^ 2) ^ 2) * (I * wCirc θ) / u θ).im =
        (wCirc θ * H ((wCirc θ ^ 2)⁻¹) / g (wCirc θ)).re := by
      rw [hdiv_eq]
      simp [Complex.mul_im]
    rwa [hratio_eq] at hsum_at
  have hα_strictMono : StrictMono α := by
    apply strictMono_of_deriv_pos
    intro θ
    rw [(hα_deriv θ).deriv]
    exact (hlog_pos (wCirc θ) (hwCirc_norm θ).ge).1
  have hα_period : ∀ θ : ℝ, α (θ + 2 * Real.pi) = α θ + 2 * Real.pi := by
    intro θ
    have hper : wCirc (θ + 2 * Real.pi) = wCirc θ := by
      dsimp [wCirc]
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        show (2 : ℂ) * Real.pi * I = 2 * Real.pi * I by rfl, Complex.exp_two_pi_mul_I, mul_one]
    dsimp [α]; rw [hper]; ring
  have hα_surj : Function.Surjective α := by
    intro y
    have hcont : Continuous α := continuous_iff_continuousAt.mpr fun θ => (hα_deriv θ).continuousAt
    have hstep : ∀ n : ℕ, α (2 * Real.pi * n) = α 0 + 2 * Real.pi * n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, hα_period, ih]; ring
    have hstep_neg : ∀ n : ℕ, α (-(2 * Real.pi * n)) = α 0 - 2 * Real.pi * n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := hα_period (-(2 * Real.pi * (n + 1 : ℕ)))
        have h2 : -(2 * Real.pi * ((n + 1 : ℕ) : ℝ)) + 2 * Real.pi = -(2 * Real.pi * n) := by
          push_cast; ring
        rw [h2] at h1
        linarith
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt ((y - α 0) / (2 * Real.pi))
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt ((α 0 - y) / (2 * Real.pi))
    have h_above : y ≤ α (2 * Real.pi * n₁) := by
      rw [hstep n₁]; linarith [(div_lt_iff₀ Real.two_pi_pos).mp hn₁]
    have h_below : α (-(2 * Real.pi * n₂)) ≤ y := by
      rw [hstep_neg n₂]; linarith [(div_lt_iff₀ Real.two_pi_pos).mp hn₂]
    have hle : -(2 * Real.pi * n₂) ≤ 2 * Real.pi * n₁ := by
      by_contra hlt
      have : α (2 * Real.pi * n₁) < α (-(2 * Real.pi * n₂)) := hα_strictMono (lt_of_not_ge hlt)
      linarith
    obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨h_below, h_above⟩
    exact ⟨θ, hθ⟩
  have hpolar_g : ∀ θ : ℝ, g (wCirc θ) = (‖g (wCirc θ)‖ : ℂ) * Complex.exp (α θ * I) := by
    intro θ
    have hu_slit : p ((wCirc θ ^ 2)⁻¹) ∈ Complex.slitPlane :=
      Or.inl (hlog_pos (wCirc θ) (hwCirc_norm θ).ge).2
    have hu_ne : p ((wCirc θ ^ 2)⁻¹) ≠ 0 := Complex.slitPlane_ne_zero hu_slit
    have hlog := Complex.exp_log hu_ne
    have hu_norm_pos : 0 < ‖p ((wCirc θ ^ 2)⁻¹)‖ := norm_pos_iff.mpr hu_ne
    have hexp_re : Complex.exp ((Complex.log (p ((wCirc θ ^ 2)⁻¹))).re : ℂ) =
        (‖p ((wCirc θ ^ 2)⁻¹)‖ : ℂ) := by
      rw [Complex.log_re]
      norm_cast
      exact Real.exp_log hu_norm_pos
    have hsplit : p ((wCirc θ ^ 2)⁻¹) =
        (‖p ((wCirc θ ^ 2)⁻¹)‖ : ℂ) * Complex.exp ((Complex.log (p ((wCirc θ ^ 2)⁻¹))).im * I) := by
      calc p ((wCirc θ ^ 2)⁻¹) = Complex.exp (Complex.log (p ((wCirc θ ^ 2)⁻¹))) := hlog.symm
        _ = Complex.exp ((Complex.log (p ((wCirc θ ^ 2)⁻¹))).re +
              (Complex.log (p ((wCirc θ ^ 2)⁻¹))).im * I) := by
            rw [Complex.re_add_im]
        _ = Complex.exp ((Complex.log (p ((wCirc θ ^ 2)⁻¹))).re : ℂ) *
              Complex.exp ((Complex.log (p ((wCirc θ ^ 2)⁻¹))).im * I) :=
            Complex.exp_add _ _
        _ = (‖p ((wCirc θ ^ 2)⁻¹)‖ : ℂ) *
              Complex.exp ((Complex.log (p ((wCirc θ ^ 2)⁻¹))).im * I) := by
            rw [hexp_re]
    have hnorm_g : (‖g (wCirc θ)‖ : ℂ) = (R : ℂ) * (‖p ((wCirc θ ^ 2)⁻¹)‖ : ℂ) := by
      dsimp [g]; rw [norm_mul, hwCirc_norm θ, Complex.ofReal_mul]
    have hwCirc_eq : wCirc θ = (R : ℂ) * Complex.exp (θ * I) := rfl
    calc g (wCirc θ) = wCirc θ * p ((wCirc θ ^ 2)⁻¹) := rfl
      _ = (R : ℂ) * Complex.exp (θ * I) *
            ((‖p ((wCirc θ ^ 2)⁻¹)‖ : ℂ) *
              Complex.exp ((Complex.log (p ((wCirc θ ^ 2)⁻¹))).im * I)) := by
          conv_lhs => rw [hwCirc_eq, hsplit]
      _ = (‖g (wCirc θ)‖ : ℂ) * Complex.exp (α θ * I) := by
          rw [hnorm_g]
          have hα : α θ = θ + (Complex.log (p ((wCirc θ ^ 2)⁻¹))).im := rfl
          rw [hα]
          calc (R : ℂ) * Complex.exp (θ * I) *
                ((‖p ((wCirc θ ^ 2)⁻¹)‖ : ℂ) *
                  Complex.exp ((Complex.log (p ((wCirc θ ^ 2)⁻¹))).im * I))
              = ((R : ℂ) * (‖p ((wCirc θ ^ 2)⁻¹)‖ : ℂ)) *
                  (Complex.exp (θ * I) *
                    Complex.exp ((Complex.log (p ((wCirc θ ^ 2)⁻¹))).im * I)) := by ring
            _ = ((R : ℂ) * (‖p ((wCirc θ ^ 2)⁻¹)‖ : ℂ)) *
                  Complex.exp ((θ : ℂ) * I + (Complex.log (p ((wCirc θ ^ 2)⁻¹))).im * I) := by
                  rw [← Complex.exp_add]
            _ = ((R : ℂ) * (‖p ((wCirc θ ^ 2)⁻¹)‖ : ℂ)) *
                  Complex.exp (((θ + (Complex.log (p ((wCirc θ ^ 2)⁻¹))).im : ℝ) : ℂ) * I) := by
                  congr 1
                  push_cast
                  ring
  have hΨ_inj_strip : ∀ (a b : ℝ), b - a ≤ 2 * Real.pi →
      InjOn Ψ {z : ℂ | 0 < z.re ∧ a < z.im ∧ z.im < b} := by
    intro a b _ z₁ hz₁ z₂ hz₂ heq
    have hg1 : g (wCirc z₁.im) ≠ 0 := (hg_close (wCirc z₁.im) (by rw [hwCirc_norm]; linarith)).2.2
    have hg2 : g (wCirc z₂.im) ≠ 0 := (hg_close (wCirc z₂.im) (by rw [hwCirc_norm]; linarith)).2.2
    have hnorm1 : ‖Ψ z₁‖ = z₁.re * ‖g (wCirc z₁.im)‖ := by
      dsimp [Ψ]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hz₁.1.le]
    have hnorm2 : ‖Ψ z₂‖ = z₂.re * ‖g (wCirc z₂.im)‖ := by
      dsimp [Ψ]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hz₂.1.le]
    have hunit : Complex.exp (α z₁.im * I) = Complex.exp (α z₂.im * I) := by
      have hp1 : Ψ z₁ = (‖Ψ z₁‖ : ℂ) * Complex.exp (α z₁.im * I) := by
        calc Ψ z₁ = (z₁.re : ℂ) * g (wCirc z₁.im) := rfl
          _ = (z₁.re : ℂ) * ((‖g (wCirc z₁.im)‖ : ℂ) * Complex.exp (α z₁.im * I)) := by
              conv_lhs => rw [hpolar_g z₁.im]
          _ = ((z₁.re * ‖g (wCirc z₁.im)‖ : ℝ) : ℂ) * Complex.exp (α z₁.im * I) := by
              push_cast; ring
          _ = (‖Ψ z₁‖ : ℂ) * Complex.exp (α z₁.im * I) := by rw [hnorm1]
      have hp2 : Ψ z₂ = (‖Ψ z₂‖ : ℂ) * Complex.exp (α z₂.im * I) := by
        calc Ψ z₂ = (z₂.re : ℂ) * g (wCirc z₂.im) := rfl
          _ = (z₂.re : ℂ) * ((‖g (wCirc z₂.im)‖ : ℂ) * Complex.exp (α z₂.im * I)) := by
              conv_lhs => rw [hpolar_g z₂.im]
          _ = ((z₂.re * ‖g (wCirc z₂.im)‖ : ℝ) : ℂ) * Complex.exp (α z₂.im * I) := by
              push_cast; ring
          _ = (‖Ψ z₂‖ : ℂ) * Complex.exp (α z₂.im * I) := by rw [hnorm2]
      have hpos1 : (‖Ψ z₁‖ : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero, hnorm1]
        exact mul_ne_zero hz₁.1.ne' (norm_pos_iff.mpr hg1).ne'
      have hnorm_eq : ‖Ψ z₁‖ = ‖Ψ z₂‖ := congrArg norm heq
      rw [hp1, hp2, hnorm_eq] at heq
      exact mul_left_cancel₀ (by simpa [hnorm_eq] using hpos1) heq
    rw [Complex.exp_eq_exp_iff_exists_int] at hunit
    obtain ⟨n, hn⟩ := hunit
    have him : α z₁.im = α z₂.im + n * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simpa using this
    have him_diff : |z₁.im - z₂.im| < 2 * Real.pi := by
      rw [abs_lt]; constructor <;> linarith [hz₁.2.1, hz₁.2.2, hz₂.2.1, hz₂.2.2]
    have hα_lt : |α z₁.im - α z₂.im| < 2 * Real.pi := by
      rw [abs_lt]
      constructor
      · have h1 : z₂.im - 2 * Real.pi < z₁.im := by linarith [abs_lt.mp him_diff]
        have h2 := hα_strictMono h1
        have hp' : α (z₂.im - 2 * Real.pi) = α z₂.im - 2 * Real.pi := by
          have h := hα_period (z₂.im - 2 * Real.pi)
          have hx : z₂.im - 2 * Real.pi + 2 * Real.pi = z₂.im := by ring
          rw [hx] at h
          linarith
        linarith
      · have h1 : z₁.im < z₂.im + 2 * Real.pi := by linarith [abs_lt.mp him_diff]
        have h2 := hα_strictMono h1
        rw [hα_period] at h2
        linarith
    have hn0 : n = 0 := by
      have h1 : |(n : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
        simpa [him, sub_eq_add_neg] using hα_lt
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at h1
      have h2 : |(n : ℝ)| < 1 := by
        have := (mul_lt_iff_lt_one_left Real.two_pi_pos).mp h1
        simpa [mul_comm] using this
      have hn_lt : |n| < 1 := by exact_mod_cast h2
      have h3 := abs_lt.mp hn_lt
      omega
    have hz_im : z₁.im = z₂.im := hα_strictMono.injective (by simp [him, hn0])
    have hz_re : z₁.re = z₂.re := by
      have hnorm_eq : ‖Ψ z₁‖ = ‖Ψ z₂‖ := congrArg norm heq
      rw [hnorm1, hnorm2, hz_im] at hnorm_eq
      exact mul_right_cancel₀ (norm_pos_iff.mpr hg2).ne' hnorm_eq
    exact Complex.ext hz_re hz_im
  have hΨ_fderiv : ∀ z : ℂ, HasFDerivAt Ψ
      (Complex.reCLM.smulRight (g (wCirc z.im)) +
        Complex.imCLM.smulRight ((z.re : ℂ) * (I * wCirc z.im * H ((wCirc z.im ^ 2)⁻¹)))) z := by
    intro z
    have hre_at : HasFDerivAt (fun u : ℂ => (u.re : ℂ)) (Complex.reCLM.smulRight (1 : ℂ)) z := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt
      convert h using 1
      all_goals
        ext v
        simp [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
          smul_eq_mul]
    have hg_circ : HasDerivAt (fun t : ℝ => g (wCirc t))
        (I * wCirc z.im * H ((wCirc z.im ^ 2)⁻¹)) z.im := by
      have hw_at : HasDerivAt wCirc (I * wCirc z.im) z.im := by
        have hexp : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * I))
            (I * Complex.exp (z.im * I)) z.im := by
          have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I z.im := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := z.im)).mul_const I
          simpa [mul_comm] using h1.cexp
        simpa [wCirc, mul_left_comm, mul_comm] using hexp.const_mul (R : ℂ)
      have hg_at := hg_deriv_R (wCirc z.im) (by rw [hwCirc_norm]; linarith)
      have h := hg_at.scomp z.im hw_at
      convert h using 1
      ext t; rfl
    have hcomp_im : HasFDerivAt (fun u : ℂ => g (wCirc u.im))
        (Complex.imCLM.smulRight (I * wCirc z.im * H ((wCirc z.im ^ 2)⁻¹))) z := by
      have hf1 := hg_circ.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt
      convert hf1 using 1
      all_goals
        ext v
        simp [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply]
    have hmul := hre_at.mul hcomp_im
    convert hmul using 1
    ext v
    simp [ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  have hΨ_det : ∀ z : ℂ,
      (((Complex.reCLM.smulRight (g (wCirc z.im)) +
        Complex.imCLM.smulRight ((z.re : ℂ) * (I * wCirc z.im * H ((wCirc z.im ^ 2)⁻¹)))) :
        ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ).det =
      z.re * (conj (g (wCirc z.im)) * (wCirc z.im * H ((wCirc z.im ^ 2)⁻¹))).re := by
    intro z
    let u : ℂ := g (wCirc z.im)
    let v : ℂ := (z.re : ℂ) * (I * wCirc z.im * H ((wCirc z.im ^ 2)⁻¹))
    let L : ℂ →ₗ[ℝ] ℂ :=
      ((Complex.reCLM.smulRight u + Complex.imCLM.smulRight v : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
    rw [← LinearMap.det_toMatrix Complex.basisOneI L, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 0 0 = u.re := by
      simp [LinearMap.toMatrix_apply, L]
    have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 1 0 = u.im := by
      simp [LinearMap.toMatrix_apply, L]
    have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 0 1 = v.re := by
      simp [LinearMap.toMatrix_apply, L]
    have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 1 1 = v.im := by
      simp [LinearMap.toMatrix_apply, L]
    rw [h00, h10, h01, h11]
    dsimp [u, v]
    simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hdet_pos : ∀ z : ℂ, 0 < z.re →
      0 < (conj (g (wCirc z.im)) * (wCirc z.im * H ((wCirc z.im ^ 2)⁻¹))).re := by
    intro z _
    let w := wCirc z.im
    have hw_norm : R ≤ ‖w‖ := (hwCirc_norm z.im).ge
    obtain ⟨_, _, hg_ne⟩ := hg_close w (by linarith)
    have hr_pos := (hlog_pos w hw_norm).1
    have hprod : conj (g w) * (w * H ((w ^ 2)⁻¹)) =
        ((‖g w‖ ^ 2 : ℝ) : ℂ) * (w * H ((w ^ 2)⁻¹) / g w) := by
      have hc : conj (g w) * g w = ((‖g w‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← hc]; field_simp [hg_ne]
    rw [hprod]
    have hre : ((((‖g w‖ ^ 2 : ℝ) : ℂ) * (w * H ((w ^ 2)⁻¹) / g w)).re) =
        (‖g w‖ ^ 2) * (w * H ((w ^ 2)⁻¹) / g w).re := by
      rw [Complex.re_ofReal_mul]
    rw [hre]
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hg_ne)) hr_pos
  -- Partition `ℂ` into `U_in := {0} ∪ Ψ '' {0 < z.re < 1}` and `U_out := Ψ '' {1 < z.re}`.
  let U_in : Set ℂ := {0} ∪ Ψ '' {z : ℂ | 0 < z.re ∧ z.re < 1}
  let U_out : Set ℂ := Ψ '' {z : ℂ | 1 < z.re}
  have hΨ_openMap : ∀ S : Set ℂ, IsOpen S → S ⊆ {z : ℂ | 0 < z.re} → IsOpen (Ψ '' S) := by
    intro S hSopen hSpos
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨z, hzS, rfl⟩
    have hW_open : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hg_diff : DifferentiableOn ℂ g {w : ℂ | 1 < ‖w‖} := fun w hw =>
      (hg_deriv_R w hw).differentiableAt.differentiableWithinAt
    have hg_c : ContDiffOn ℝ 1 g {w : ℂ | 1 < ‖w‖} :=
      (hg_diff.contDiffOn hW_open).restrict_scalars ℝ
    have hwc_c : ContDiff ℝ 1 (fun u : ℂ => wCirc u.im) := by
      dsimp [wCirc]
      exact contDiff_const.mul (Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const))
    have hC1 : ContDiffAt ℝ 1 Ψ z :=
      (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).contDiffAt.mul
        ((hg_c.contDiffAt (hW_open.mem_nhds (by
            change 1 < ‖wCirc z.im‖
            rw [hwCirc_norm]; linarith))).comp z
          hwc_c.contDiffAt)
    let L : ℂ →L[ℝ] ℂ :=
      Complex.reCLM.smulRight (g (wCirc z.im)) +
        Complex.imCLM.smulRight ((z.re : ℂ) * (I * wCirc z.im * H ((wCirc z.im ^ 2)⁻¹)))
    have hstrict : HasStrictFDerivAt Ψ L z :=
      (hC1.hasStrictFDerivAt (by norm_num)).congr_fderiv
        ((hΨ_fderiv z).unique (hC1.hasStrictFDerivAt (by norm_num)).hasFDerivAt |>.symm)
    have hL_det_ne : ((L : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ).det ≠ 0 := by
      change (((Complex.reCLM.smulRight (g (wCirc z.im)) +
        Complex.imCLM.smulRight ((z.re : ℂ) * (I * wCirc z.im * H ((wCirc z.im ^ 2)⁻¹)))) :
        ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ).det ≠ 0
      rw [hΨ_det z]
      exact (mul_pos (hSpos hzS) (hdet_pos z (hSpos hzS))).ne'
    have hL_bij : Function.Bijective (L : ℂ →ₗ[ℝ] ℂ) := by
      have hdet : IsUnit ((L : ℂ →ₗ[ℝ] ℂ).det) := isUnit_iff_ne_zero.mpr hL_det_ne
      have hunit : IsUnit (L : ℂ →ₗ[ℝ] ℂ) := (LinearMap.isUnit_iff_isUnit_det _).mpr hdet
      exact (Module.End.isUnit_iff _).mp hunit
    let eL : ℂ ≃L[ℝ] ℂ :=
      { toLinearEquiv := LinearEquiv.ofBijective (L : ℂ →ₗ[ℝ] ℂ) hL_bij
        continuous_toFun := L.continuous
        continuous_invFun := by
          let e : ℂ ≃ₗ[ℝ] ℂ := LinearEquiv.ofBijective (L : ℂ →ₗ[ℝ] ℂ) hL_bij
          exact LinearMap.continuous_of_finiteDimensional (e.symm : ℂ →ₗ[ℝ] ℂ) }
    have hstrict_e : HasStrictFDerivAt Ψ (eL : ℂ →L[ℝ] ℂ) z := hstrict
    let φ := hstrict_e.toOpenPartialHomeomorph Ψ
    have hz_src : z ∈ φ.source := hstrict_e.mem_toOpenPartialHomeomorph_source
    have hφ_open : IsOpen (φ '' (S ∩ φ.source)) :=
      φ.isOpen_image_of_subset_source (hSopen.inter φ.open_source) inter_subset_right
    have hmem_φ : Ψ z ∈ φ '' (S ∩ φ.source) :=
      ⟨z, ⟨hzS, hz_src⟩, rfl⟩
    have hsub_φ : φ '' (S ∩ φ.source) ⊆ Ψ '' S := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨w, hw.1, rfl⟩
    exact ⟨φ '' (S ∩ φ.source), hsub_φ, hφ_open, hmem_φ⟩
  have hU_out_open : IsOpen U_out :=
    hΨ_openMap _ (isOpen_lt continuous_const Complex.continuous_re) (fun x hx => by
      have hx' : 1 < x.re := hx
      exact lt_trans zero_lt_one hx')
  have hball_sub : ball (0 : ℂ) (3 / 4 * R) ⊆ U_in := by
    intro p hp
    by_cases hp0 : p = 0
    · left; exact hp0
    · right
      rw [mem_ball, dist_zero_right] at hp
      obtain ⟨θ, hθ⟩ := hα_surj (Complex.arg p)
      have hg_ge : 3 / 4 * R ≤ ‖g (wCirc θ)‖ := by
        simpa [hwCirc_norm] using (hg_close (wCirc θ) (by rw [hwCirc_norm]; linarith)).2.1
      let t : ℝ := ‖p‖ / ‖g (wCirc θ)‖
      have ht_pos : 0 < t := div_pos (norm_pos_iff.mpr hp0) (by linarith)
      have ht_lt1 : t < 1 := by
        dsimp [t]; rw [div_lt_one (by linarith)]; exact lt_of_lt_of_le hp hg_ge
      refine ⟨(t : ℂ) + (θ : ℂ) * I, ⟨by simpa using ht_pos, by simpa using ht_lt1⟩, ?_⟩
      have hp_polar : (‖p‖ : ℂ) * Complex.exp (Complex.arg p * I) = p :=
        Complex.norm_mul_exp_arg_mul_I p
      dsimp [Ψ]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_mul, zero_add]
      rw [hpolar_g θ, ← mul_assoc]
      have hmul_real : (t : ℂ) * (‖g (wCirc θ)‖ : ℂ) = (‖p‖ : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        dsimp [t]
        field_simp [(show 0 < ‖g (wCirc θ)‖ by linarith).ne']
      rw [hmul_real, hθ, hp_polar]
  have hU_in_open : IsOpen U_in := by
    have hopen1 : IsOpen (Ψ '' {z : ℂ | 0 < z.re ∧ z.re < 1}) :=
      hΨ_openMap _ ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)) (fun _ hz => hz.1)
    have hU_in_eq : U_in = ball (0 : ℂ) (3 / 4 * R) ∪ Ψ '' {z : ℂ | 0 < z.re ∧ z.re < 1} := by
      ext p; constructor
      · rintro (rfl | hp)
        · exact Or.inl (mem_ball_self (by positivity))
        · exact Or.inr hp
      · rintro (hp | hp)
        · exact hball_sub hp
        · exact Or.inr hp
    rw [hU_in_eq]
    exact isOpen_ball.union hopen1
  have hU_disj : Disjoint U_in U_out := by
    rw [Set.disjoint_left]
    rintro p (rfl | ⟨z₁, hz₁, rfl⟩) ⟨z₂, hz₂, heq⟩
    · have hz₂' : 1 < z₂.re := hz₂
      have hge : 3 / 4 * R ≤ ‖g (wCirc z₂.im)‖ := by
        simpa [hwCirc_norm] using (hg_close (wCirc z₂.im) (by rw [hwCirc_norm]; linarith)).2.1
      have hpos : 0 < ‖Ψ z₂‖ := by
        dsimp [Ψ]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hz₂'])]
        exact mul_pos (by linarith [hz₂']) (by linarith)
      rw [heq, norm_zero] at hpos; linarith
    · -- Shift `z₁.im` by `2π k` so `|z₁'.im - z₂.im| < 2π` and apply `hΨ_inj_strip`!
      let k : ℤ := ⌊(z₂.im - z₁.im) / (2 * Real.pi)⌋
      let z₁' : ℂ := (z₁.re : ℂ) + ((z₁.im + k * (2 * Real.pi)) : ℂ) * I
      have hz₁'_re : z₁'.re = z₁.re := by simp [z₁']
      have hz₁'_im : z₁'.im = z₁.im + k * (2 * Real.pi) := by simp [z₁']
      have hΨ_shift : Ψ z₁' = Ψ z₁ := by
        dsimp [Ψ]
        rw [hz₁'_re, hz₁'_im]
        have hw_per : wCirc (z₁.im + k * (2 * Real.pi)) = wCirc z₁.im := by
          dsimp [wCirc]
          rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
            Complex.ofReal_intCast, show ((k : ℂ) * ↑(2 * Real.pi)) * I =
              (k : ℂ) * (2 * Real.pi * I) by push_cast; ring,
            Complex.exp_int_mul_two_pi_mul_I, mul_one]
        rw [hw_per]
      have hdiff_lo : z₂.im - 2 * Real.pi < z₁'.im := by
        have hk := Int.lt_floor_add_one ((z₂.im - z₁.im) / (2 * Real.pi))
        have h1 := (div_lt_iff₀ Real.two_pi_pos).mp hk
        rw [hz₁'_im]; linarith
      have hdiff_hi : z₁'.im ≤ z₂.im := by
        have hk := Int.floor_le ((z₂.im - z₁.im) / (2 * Real.pi))
        have h1 := (le_div_iff₀ Real.two_pi_pos).mp hk
        rw [hz₁'_im]; linarith
      let m : ℝ := (z₁'.im + z₂.im) / 2
      have hdiff_lt : z₂.im - z₁'.im < 2 * Real.pi := by linarith [hdiff_lo]
      have hdiff_ge : 0 ≤ z₂.im - z₁'.im := by linarith [hdiff_hi]
      have hinj_eq := hΨ_inj_strip (m - Real.pi) (m + Real.pi) (by dsimp [m]; linarith)
        (x₁ := z₁') ⟨by rw [hz₁'_re]; exact hz₁.1,
          by dsimp [m]; linarith,
          by dsimp [m]; linarith⟩
        (x₂ := z₂) ⟨by
            have hz₂' : 1 < z₂.re := hz₂
            linarith,
          by dsimp [m]; linarith,
          by dsimp [m]; linarith⟩
        (hΨ_shift.trans heq.symm)
      have hz₁_lt : z₁.re < 1 := hz₁.2
      have hz₂_gt : 1 < z₂.re := hz₂
      have := congrArg Complex.re hinj_eq
      rw [hz₁'_re] at this
      linarith
  let A : Set ℂ := {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R}
  have hg_disj_sph : ∀ w ∈ A, g w ∉ g '' sphere 0 R := by
    rintro w hw ⟨w', hw', heq⟩
    have hw_gt : 1 < ‖w‖ := lt_trans hr hw.1
    have hw'_gt : 1 < ‖w'‖ := by
      have : ‖w'‖ = R := by simpa using mem_sphere_iff_norm.mp hw'
      rw [this]; linarith
    have hz1 : w⁻¹ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_inv]; exact inv_lt_one_of_one_lt₀ hw_gt
    have hz2 : w'⁻¹ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_inv]; exact inv_lt_one_of_one_lt₀ hw'_gt
    have hinv_eq : w⁻¹ * q ((w⁻¹) ^ 2) = w'⁻¹ * q ((w'⁻¹) ^ 2) := by
      have hg1 : (g w)⁻¹ = w⁻¹ * q ((w⁻¹) ^ 2) := by
        dsimp [g]; rw [inv_pow, mul_inv, inv_inv, mul_comm]
      have hg2 : (g w')⁻¹ = w'⁻¹ * q ((w'⁻¹) ^ 2) := by
        dsimp [g]; rw [inv_pow, mul_inv, inv_inv, mul_comm]
      rw [← hg1, ← hg2, heq]
    have hww' : w = w' := inv_injective (hodd_inj hz1 hz2 hinv_eq)
    have hR' : ‖w'‖ = R := by simpa using mem_sphere_iff_norm.mp hw'
    linarith [hw.2, hR', congrArg norm hww']
  have hgA_sub_union : g '' A ⊆ U_in ∪ U_out := by
    rintro _ ⟨w, hw, rfl⟩
    by_cases hg0 : g w = 0
    · left; left; exact hg0
    · obtain ⟨θ, hθ⟩ := hα_surj (Complex.arg (g w))
      have hg_ne : g (wCirc θ) ≠ 0 := (hg_close (wCirc θ) (by rw [hwCirc_norm]; linarith)).2.2
      let t : ℝ := ‖g w‖ / ‖g (wCirc θ)‖
      have ht_pos : 0 < t := div_pos (norm_pos_iff.mpr hg0) (norm_pos_iff.mpr hg_ne)
      have hΨ_eq : Ψ ((t : ℂ) + (θ : ℂ) * I) = g w := by
        dsimp [Ψ]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
          Complex.mul_im, zero_mul, zero_add]
        have hmul_real : (t : ℂ) * (‖g (wCirc θ)‖ : ℂ) = (‖g w‖ : ℂ) := by
          rw [← Complex.ofReal_mul]
          congr 1
          dsimp [t]
          field_simp [(norm_pos_iff.mpr hg_ne).ne']
        rw [hpolar_g θ, ← mul_assoc, hmul_real, hθ,
          Complex.norm_mul_exp_arg_mul_I (g w)]
      have ht_ne1 : t ≠ 1 := by
        intro ht1
        apply hg_disj_sph w hw
        refine ⟨wCirc θ, by simp [mem_sphere_iff_norm, hwCirc_norm], ?_⟩
        rw [← hΨ_eq]
        dsimp [Ψ]
        rw [ht1]
        simp
      rcases lt_or_gt_of_ne ht_ne1 with ht_lt | ht_gt
      · left; right
        exact ⟨(t : ℂ) + (θ : ℂ) * I, ⟨by simpa using ht_pos, by simpa using ht_lt⟩, hΨ_eq⟩
      · right
        exact ⟨(t : ℂ) + (θ : ℂ) * I, by simpa using ht_gt, hΨ_eq⟩
  have hg_cont_A : ContinuousOn g A := fun w hw =>
    (hg_deriv_R w (lt_trans hr hw.1)).continuousAt.continuousWithinAt
  have hgA_pc : IsPreconnected (g '' A) :=
    (isPreconnected_annulus (by linarith)).image g hg_cont_A
  have hgA_sub_in : g '' A ⊆ U_in := by
    let w₀ : ℂ := ((5 / 8 * R : ℝ) : ℂ)
    have hw₀_norm : ‖w₀‖ = 5 / 8 * R := by
      dsimp [w₀]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hw₀_A : w₀ ∈ A := by
      refine ⟨?_, ?_⟩
      · have : 2 * r ≤ R := le_trans (le_max_left _ _) hR
        rw [hw₀_norm]; linarith
      · rw [hw₀_norm]; linarith
    have hw₀_ball : g w₀ ∈ ball (0 : ℂ) (3 / 4 * R) := by
      obtain ⟨hg1, _, _⟩ := hg_close w₀ (by rw [hw₀_norm]; linarith)
      have hg1' : ‖g w₀ - w₀‖ ≤ C1 / (5 / 8 * R) := by simpa [hw₀_norm] using hg1
      have hM_lt : M < R / 8 := by
        have : 8 * M + 8 ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
        linarith
      have hC1_lt : C1 / (5 / 8 * R) < R / 40 := by
        have hC1M : C1 ≤ M := le_max_left _ _
        have h5 : 5 ≤ 5 / 8 * R := by linarith
        calc C1 / (5 / 8 * R) ≤ M / 5 := div_le_div₀ hM_nn hC1M (by norm_num) h5
          _ < (R / 8) / 5 := div_lt_div_of_pos_right hM_lt (by norm_num)
          _ = R / 40 := by ring
      have hnorm_lt : ‖g w₀‖ < 3 / 4 * R := by
        have htri : ‖g w₀‖ ≤ ‖w₀‖ + ‖g w₀ - w₀‖ := by
          have h := norm_sub_le_norm_sub_add_norm_sub (g w₀) w₀ 0
          rw [sub_zero, sub_zero, add_comm] at h
          exact h
        have hstep1 : ‖w₀‖ + ‖g w₀ - w₀‖ ≤ 5 / 8 * R + C1 / (5 / 8 * R) := by
          rw [hw₀_norm]
          exact add_le_add le_rfl hg1'
        have hstep2 : 5 / 8 * R + C1 / (5 / 8 * R) < 5 / 8 * R + R / 40 :=
          add_lt_add_right hC1_lt (5 / 8 * R)
        have hstep3 : 5 / 8 * R + R / 40 < 3 / 4 * R := by
          have h1 : 5 / 8 * R + R / 40 = (13 / 20) * R := by ring
          have h2 : (13 / 20) * R < (3 / 4) * R :=
            mul_lt_mul_of_pos_right (by norm_num) hR_pos
          rw [h1]
          exact h2
        exact lt_of_le_of_lt (le_trans htri hstep1) (lt_trans hstep2 hstep3)
      rw [mem_ball, dist_zero_right]
      exact hnorm_lt
    have hw₀_in : g w₀ ∈ U_in := hball_sub hw₀_ball
    rcases hgA_pc.subset_or_subset hU_in_open hU_out_open hU_disj hgA_sub_union with hsub | hsub
    · exact hsub
    · exfalso
      have hw₀_out : g w₀ ∈ U_out := hsub ⟨w₀, hw₀_A, rfl⟩
      rcases hw₀_out with ⟨z₂, hz₂, heq⟩
      have hz₂' : 1 < z₂.re := hz₂
      have hge : 3 / 4 * R ≤ ‖g (wCirc z₂.im)‖ := by
        simpa [hwCirc_norm] using (hg_close (wCirc z₂.im) (by rw [hwCirc_norm]; linarith)).2.1
      have h_gt : 3 / 4 * R < ‖g w₀‖ := by
        rw [← heq]
        dsimp [Ψ]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hz₂'])]
        calc 3 / 4 * R = 1 * (3 / 4 * R) := (one_mul _).symm
          _ < z₂.re * (3 / 4 * R) := mul_lt_mul_of_pos_right hz₂' (by positivity)
          _ ≤ z₂.re * ‖g (wCirc z₂.im)‖ :=
              mul_le_mul_of_nonneg_left hge (by linarith [hz₂'])
      rw [mem_ball, dist_zero_right] at hw₀_ball
      linarith
  -- Bound `volume (Ψ '' Q_strip a b)` for any b` with `b - a ≤ 2π`.
  have hQ_vol : ∀ (a b : ℝ), a < b → b - a ≤ 2 * Real.pi →
      volume (Ψ '' {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ a < z.im ∧ z.im < b}) ≤
        ENNReal.ofReal (((b - a) / 2) * (R ^ 2 + B_err / R)) := by
    intro a b hab hba
    let Q : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ a < z.im ∧ z.im < b}
    have hQ_open : IsOpen Q := by
      change IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ a < z.im ∧ z.im < b}
      exact (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const)))
    have hQ_meas : MeasurableSet Q := hQ_open.measurableSet
    let dΨ : ℂ → (ℂ →L[ℝ] ℂ) := fun z =>
      Complex.reCLM.smulRight (g (wCirc z.im)) +
        Complex.imCLM.smulRight ((z.re : ℂ) * (I * wCirc z.im * H ((wCirc z.im ^ 2)⁻¹)))
    have hQ_fderiv : ∀ z ∈ Q, HasFDerivWithinAt Ψ (dΨ z) Q z := fun z _ =>
      (hΨ_fderiv z).hasFDerivWithinAt
    have hsubset_Q : Q ⊆ {z : ℂ | 0 < z.re ∧ a < z.im ∧ z.im < b} :=
      fun z hz => ⟨hz.1, hz.2.2.1, hz.2.2.2⟩
    have hinj_Q : InjOn Ψ Q := InjOn.mono hsubset_Q (hΨ_inj_strip a b hba)
    rw [← MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image volume hQ_meas hQ_fderiv hinj_Q]
    have hdet_bound : ∀ z ∈ Q,
        ENNReal.ofReal |(dΨ z : ℂ →ₗ[ℝ] ℂ).det| ≤
          ENNReal.ofReal (z.re * (R ^ 2 + B_err / R)) := by
      intro z hz
      apply ENNReal.ofReal_le_ofReal
      have hdet_eq : ((dΨ z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ).det =
          (((Complex.reCLM.smulRight (g (wCirc z.im)) +
            Complex.imCLM.smulRight ((z.re : ℂ) * (I * wCirc z.im * H ((wCirc z.im ^ 2)⁻¹)))) :
            ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ).det := rfl
      rw [hdet_eq, hΨ_det z]
      have hpos := mul_pos hz.1 (hdet_pos z hz.1)
      rw [abs_of_pos hpos]
      refine mul_le_mul_of_nonneg_left ?_ hz.1.le
      -- Bound `(conj (g w) *  H ((w^2)⁻¹))).re ≤ R^2 + B_err / R` for `w = wCirc z.im`:
      let w := wCirc z.im
      have hw_norm : ‖w‖ = R := hwCirc_norm z.im
      have hw_ne : w ≠ 0 := norm_pos_iff.mp (by rw [hw_norm]; exact hR_pos)
      have hw_r : r ≤ ‖w‖ := by rw [hw_norm]; exact hRr.le
      let E₁ : ℂ := g w - (w - b₁ / w)
      let E₂ : ℂ := w * H ((w ^ 2)⁻¹) - (w + b₁ / w)
      have hE₁ : ‖E₁‖ ≤ K₁ / R ^ 3 := by simpa [E₁, hw_norm] using hg_asymp w hw_r
      have hE₂ : ‖E₂‖ ≤ K₂ / R ^ 3 := by simpa [E₂, hw_norm] using hwH_asymp w hw_r
      have hg_eq : g w = (w - b₁ / w) + E₁ := by simp [E₁]
      have hwH_eq : w * H ((w ^ 2)⁻¹) = (w + b₁ / w) + E₂ := by simp [E₂]
      have hmain_re : (conj (w - b₁ / w) * (w + b₁ / w)).re = R ^ 2 - ‖b₁‖ ^ 2 / R ^ 2 := by
        have hcross_im : (conj w * (b₁ / w) - conj (b₁ / w) * w).re = 0 := by
          have h : conj (conj w * (b₁ / w)) = conj (b₁ / w) * w := by simp [mul_comm]
          rw [Complex.sub_re]
          have hre : (conj (conj w * (b₁ / w))).re = (conj (b₁ / w) * w).re := by rw [h]
          rw [Complex.conj_re] at hre
          rw [hre, sub_self]
        have hww : conj w * w = ((R ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_norm]
        have hbb : conj (b₁ / w) * (b₁ / w) = ((‖b₁‖ ^ 2 / R ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_div, hw_norm, div_pow]
        calc (conj (w - b₁ / w) * (w + b₁ / w)).re
            = (conj w * w - conj (b₁ / w) * (b₁ / w) +
                (conj w * (b₁ / w) - conj (b₁ / w) * w)).re := by
              congr 1; rw [map_sub]; ring
          _ = (conj w * w).re - (conj (b₁ / w) * (b₁ / w)).re +
                (conj w * (b₁ / w) - conj (b₁ / w) * w).re := by simp
          _ = R ^ 2 - ‖b₁‖ ^ 2 / R ^ 2 := by
              have hww_re : (conj w * w).re = R ^ 2 := by
                rw [hww]
                exact Complex.ofReal_re _
              have hbb_re : (conj (b₁ / w) * (b₁ / w)).re = ‖b₁‖ ^ 2 / R ^ 2 := by
                rw [hbb]
                exact Complex.ofReal_re _
              rw [hww_re, hbb_re, hcross_im]
              ring
      have hdiff_bound : ‖conj (g w) * (w * H ((w ^ 2)⁻¹)) - conj (w - b₁ / w) * (w + b₁ / w)‖ ≤
          B_err / R := by
        have h1 : ‖w - b₁ / w‖ ≤ R + ‖b₁‖ / R := by
          calc ‖w - b₁ / w‖ ≤ ‖w‖ + ‖b₁ / w‖ := norm_sub_le _ _
            _ = R + ‖b₁‖ / R := by rw [hw_norm, norm_div, hw_norm]
        have h2 : ‖w + b₁ / w‖ ≤ R + ‖b₁‖ / R := by
          calc ‖w + b₁ / w‖ ≤ ‖w‖ + ‖b₁ / w‖ := norm_add_le _ _
            _ = R + ‖b₁‖ / R := by rw [hw_norm, norm_div, hw_norm]
        have hexp : conj (g w) * (w * H ((w ^ 2)⁻¹)) - conj (w - b₁ / w) * (w + b₁ / w) =
            conj (w - b₁ / w) * E₂ + conj E₁ * (w + b₁ / w) + conj E₁ * E₂ := by
          rw [hg_eq, hwH_eq, map_add]; ring
        rw [hexp]
        have hR1 : 1 ≤ R := by linarith
        have hC1_bound : ‖b₁‖ ≤ C1 := by dsimp [C1]; linarith
        have hC2_bound : ‖b₁‖ ≤ C2 := by dsimp [C2]; linarith
        calc ‖conj (w - b₁ / w) * E₂ + conj E₁ * (w + b₁ / w) + conj E₁ * E₂‖
            ≤ ‖conj (w - b₁ / w) * E₂‖ + ‖conj E₁ * (w + b₁ / w)‖ + ‖conj E₁ * E₂‖ := by
              exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ = ‖w - b₁ / w‖ * ‖E₂‖ + ‖E₁‖ * ‖w + b₁ / w‖ + ‖E₁‖ * ‖E₂‖ := by
              simp only [norm_mul, Complex.norm_conj]
          _ ≤ (R + ‖b₁‖ / R) * (K₂ / R ^ 3) + (K₁ / R ^ 3) * (R + ‖b₁‖ / R) +
                (K₁ / R ^ 3) * (K₂ / R ^ 3) := by
              refine add_le_add (add_le_add ?_ ?_) ?_
              · exact mul_le_mul h1 hE₂ (norm_nonneg _) (by positivity)
              · exact mul_le_mul hE₁ h2 (norm_nonneg _) (by positivity)
              · exact mul_le_mul hE₁ hE₂ (norm_nonneg _) (by positivity)
          _ ≤ B_err / R := by
              -- Use `R ≥ 4` and `‖b₁‖ ≤ C1, C2` so `(R + ‖b₁‖/R)/R^3 ≤ ...`:
              have h_s1 : (R + ‖b₁‖ / R) * (K₂ / R ^ 3) ≤ (K₂ + ‖b₁‖ * K₂) / R := by
                have hR2 : 1 ≤ R ^ 2 := by nlinarith
                calc (R + ‖b₁‖ / R) * (K₂ / R ^ 3)
                    = K₂ / R ^ 2 + ‖b₁‖ * K₂ / R ^ 4 := by
                      field_simp [hR_pos.ne']
                  _ ≤ K₂ / R + ‖b₁‖ * K₂ / R := by
                      refine add_le_add ?_ ?_
                      · exact div_le_div_of_nonneg_left hK₂_nn hR_pos (by nlinarith)
                      · exact div_le_div_of_nonneg_left (by positivity) hR_pos (by nlinarith)
                  _ = (K₂ + ‖b₁‖ * K₂) / R := by ring
              have hR4 : R ≤ R ^ 4 := by
                have h1 : 1 ≤ R ^ 3 := one_le_pow₀ hR1
                calc R = R * 1 := (mul_one R).symm
                  _ ≤ R * R ^ 3 := mul_le_mul_of_nonneg_left h1 hR_pos.le
                  _ = R ^ 4 := by ring
              have h_s2 : (K₁ / R ^ 3) * (R + ‖b₁‖ / R) ≤ (K₁ + K₁ * ‖b₁‖) / R := by
                calc (K₁ / R ^ 3) * (R + ‖b₁‖ / R)
                    = K₁ / R ^ 2 + K₁ * ‖b₁‖ / R ^ 4 := by
                      field_simp [hR_pos.ne']
                  _ ≤ K₁ / R + K₁ * ‖b₁‖ / R := by
                      refine add_le_add ?_ ?_
                      · exact div_le_div_of_nonneg_left hK₁_nn hR_pos (by nlinarith [hR1])
                      · exact div_le_div_of_nonneg_left (by positivity) hR_pos hR4
                  _ = (K₁ + K₁ * ‖b₁‖) / R := by ring
              have h_s3 : (K₁ / R ^ 3) * (K₂ / R ^ 3) ≤ (K₁ * K₂) / R := by
                rw [div_mul_div_comm, ← pow_add]
                have hR6 : R ≤ R ^ (3 + 3) := by
                  have h1 : 1 ≤ R ^ 5 := one_le_pow₀ hR1
                  calc R = R * 1 := (mul_one R).symm
                    _ ≤ R * R ^ 5 := mul_le_mul_of_nonneg_left h1 hR_pos.le
                    _ = R ^ (3 + 3) := by ring
                exact div_le_div_of_nonneg_left (by positivity) hR_pos hR6
              calc (R + ‖b₁‖ / R) * (K₂ / R ^ 3) + (K₁ / R ^ 3) * (R + ‖b₁‖ / R) +
                    (K₁ / R ^ 3) * (K₂ / R ^ 3)
                  ≤ (K₂ + ‖b₁‖ * K₂) / R + (K₁ + K₁ * ‖b₁‖) / R + (K₁ * K₂) / R :=
                    add_le_add (add_le_add h_s1 h_s2) h_s3
            _ = (K₁ + K₂ + (‖b₁‖ * K₂ + K₁ * ‖b₁‖ + K₁ * K₂)) / R := by ring
                _ ≤ (K₁ + K₂ + (‖b₁‖ ^ 2 + ‖b₁‖ * K₂ + K₁ * ‖b₁‖ + K₁ * K₂)) / R := by
                    refine div_le_div_of_nonneg_right ?_ hR_pos.le
                    linarith [sq_nonneg ‖b₁‖]
                _ = B_err / R := by dsimp [B_err, C1, C2]; ring
      have hre_le : (conj (g w) * (w * H ((w ^ 2)⁻¹))).re ≤ R ^ 2 + B_err / R := by
        have h1 : (conj (g w) * (w * H ((w ^ 2)⁻¹)) -
              conj (w - b₁ / w) * (w + b₁ / w)).re ≤ B_err / R :=
          le_trans (Complex.re_le_norm _) hdiff_bound
        rw [Complex.sub_re, hmain_re] at h1
        have hbb_nn : 0 ≤ ‖b₁‖ ^ 2 / R ^ 2 := by positivity
        linarith
      exact hre_le
    have hlint_le : (∫⁻ z in Q, ENNReal.ofReal |(dΨ z : ℂ →ₗ[ℝ] ℂ).det|) ≤
        ∫⁻ z in Q, ENNReal.ofReal (R ^ 2 + B_err / R) * ENNReal.ofReal z.re := by
      refine setLIntegral_mono' hQ_meas fun z hz => ?_
      have := hdet_bound z hz
      rwa [mul_comm, ENNReal.ofReal_mul (by positivity)] at this
    refine le_trans hlint_le ?_
    rw [show (∫⁻ z in Q, ENNReal.ofReal (R ^ 2 + B_err / R) * ENNReal.ofReal z.re) =
        ENNReal.ofReal (R ^ 2 + B_err / R) * ∫⁻ z in Q, ENNReal.ofReal z.re from by
      rw [show (∫⁻ z in Q, ENNReal.ofReal (R ^ 2 + B_err / R) * ENNReal.ofReal z.re) =
          ∫⁻ z, ENNReal.ofReal (R ^ 2 + B_err / R) * ENNReal.ofReal z.re
            ∂(volume.restrict Q) from rfl]
      exact lintegral_const_mul _
        (ENNReal.measurable_ofReal.comp Complex.continuous_re.measurable)]
    have hQ_re_vol : (∫⁻ z in Q, ENNReal.ofReal z.re) = ENNReal.ofReal ((b - a) / 2) := by
      let e := Complex.equivRealProdCLM.toHomeomorph.toMeasurableEquiv
      have hmp : MeasurePreserving e volume volume := Complex.volume_preserving_equiv_real_prod
      have hQ_eq : Q = e ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo a b) := by
        ext z
        simp [Q, e, Complex.measurableEquivRealProd_apply]
        tauto
      rw [hQ_eq]
      have hfun : (fun z : ℂ => ENNReal.ofReal z.re) =
          fun z : ℂ => ENNReal.ofReal (e z).1 := by
        ext z; simp [e, Complex.measurableEquivRealProd_apply]
      rw [hfun]
      rw [hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
        (f := fun p : ℝ × ℝ => ENNReal.ofReal p.1)]
      rw [Measure.volume_eq_prod]
      have hmeas_prod : AEMeasurable (fun b : ℝ × ℝ => ENNReal.ofReal b.1)
          ((volume.prod volume).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo a b)) :=
        (ENNReal.measurable_ofReal.comp measurable_fst).aemeasurable.restrict
      rw [setLIntegral_prod (fun b : ℝ × ℝ => ENNReal.ofReal b.1) hmeas_prod]
      have hinner : ∀ t : ℝ, (∫⁻ θ in Ioo a b, ENNReal.ofReal t) =
          ENNReal.ofReal t * ENNReal.ofReal (b - a) := by
        intro t
        rw [setLIntegral_const, Real.volume_Ioo]
      simp_rw [hinner]
      rw [lintegral_mul_const _ (ENNReal.measurable_ofReal)]
      have ht_int : (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal t) = ENNReal.ofReal (1 / 2) := by
        have h1 : IntegrableOn (fun t : ℝ => t) (Ioo 0 1) :=
          continuous_id.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hnn : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ t := by
          rw [ae_restrict_iff' measurableSet_Ioo]
          exact ae_of_all _ fun t ht => ht.1.le
        rw [← ofReal_integral_eq_lintegral_ofReal h1 hnn,
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le zero_le_one]
        simp
      rw [ht_int, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    rw [hQ_re_vol, ← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq
    congr 1
    ring
  -- Cover `U_in \ {0}` by `Q₁` (`-π < θ < π`) and `Q_ε` (`-π - ε θ < -π + ε`) for any `0 < ε < π`.
  have hvol_le_eps : ∀ ε : ℝ, 0 < ε → ε < Real.pi →
      volume (g '' A) ≤ ENNReal.ofReal (Real.pi * (R ^ 2 + B_err / R)) +
        ENNReal.ofReal (ε * (R ^ 2 + B_err / R)) := by
    intro ε hε hεpi
    let Q₁ : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ -Real.pi < z.im ∧ z.im < Real.pi}
    let Qε : Set ℂ :=
      {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ -Real.pi - ε < z.im ∧ z.im < -Real.pi + ε}
    have hsub_cover : g '' A ⊆ {0} ∪ (Ψ '' Q₁ ∪ Ψ '' Qε) := by
      intro p hp
      rcases hgA_sub_in hp with rfl | ⟨z, hz, rfl⟩
      · left; rfl
      · right
        let k : ℤ := ⌊(z.im + Real.pi) / (2 * Real.pi)⌋
        let θ' : ℝ := z.im - k * (2 * Real.pi)
        have hθ'_lo : -Real.pi ≤ θ' := by
          have hk := Int.floor_le ((z.im + Real.pi) / (2 * Real.pi))
          have := (le_div_iff₀ Real.two_pi_pos).mp hk
          dsimp [θ']; linarith
        have hθ'_hi : θ' < Real.pi := by
          have hk := Int.lt_floor_add_one ((z.im + Real.pi) / (2 * Real.pi))
          have := (div_lt_iff₀ Real.two_pi_pos).mp hk
          dsimp [θ']; linarith
        have hΨ_shift : Ψ ((z.re : ℂ) + (θ' : ℂ) * I) = Ψ z := by
          dsimp [Ψ]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
            Complex.mul_im, zero_mul, zero_add]
          have hw_per : wCirc θ' = wCirc z.im := by
            dsimp [wCirc, θ']
            rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_mul,
              Complex.ofReal_intCast, show ((k : ℂ) * ↑(2 * Real.pi)) * I =
                (k : ℂ) * (2 * Real.pi * I) by push_cast; ring,
              Complex.exp_int_mul_two_pi_mul_I, div_one]
          rw [hw_per]
        rcases eq_or_lt_of_le hθ'_lo with h_eq | h_gt
        · right
          refine ⟨(z.re : ℂ) + (θ' : ℂ) * I,
            ⟨by simpa using hz.1, by simpa using hz.2, ?_, ?_⟩, hΨ_shift⟩
          · simp; linarith
          · simp; linarith
        · left
          refine ⟨(z.re : ℂ) + (θ' : ℂ) * I, ⟨by simpa using hz.1, by simpa using hz.2, ?_, ?_⟩,
            hΨ_shift⟩
          · simpa using h_gt
          · simpa using hθ'_hi
    calc volume (g '' A) ≤ volume ({0} ∪ (Ψ '' Q₁ ∪ Ψ '' Qε)) := measure_mono hsub_cover
      _ ≤ volume ({0} : Set ℂ) + (volume (Ψ '' Q₁) + volume (Ψ '' Qε)) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ = volume (Ψ '' Q₁) + volume (Ψ '' Qε) := by simp
      _ ≤ ENNReal.ofReal (((Real.pi - (-Real.pi)) / 2) * (R ^ 2 + B_err / R)) +
            ENNReal.ofReal ((((-Real.pi + ε) - (-Real.pi - ε)) / 2) * (R ^ 2 + B_err / R)) := by
          refine add_le_add (hQ_vol (-Real.pi) Real.pi (by linarith [Real.pi_pos]) (by ring_nf; rfl))
            (hQ_vol (-Real.pi - ε) (-Real.pi + ε) (by linarith) (by linarith [Real.pi_pos]))
      _ = ENNReal.ofReal (Real.pi * (R ^ 2 + B_err / R)) +
            ENNReal.ofReal (ε * (R ^ 2 + B_err / R)) := by
          congr 2 <;> ring
  have hvol_final : volume (g '' A) ≤ ENNReal.ofReal (Real.pi * (R ^ 2 + B_err / R)) := by
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ htop => ?_
    have hδpos : 0 < (δ : ℝ) := by exact_mod_cast hδ
    let D : ℝ := R ^ 2 + B_err / R
    let d : ℝ := min (Real.pi / 2) ((δ : ℝ) / (D + 1))
    have hd_pos : 0 < d := lt_min (by positivity)
      (div_pos hδpos (by positivity))
    have hd_lt : d < Real.pi := lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
    have hd_le : ENNReal.ofReal (d * D) ≤ (δ : ℝ≥0∞) := by
      have h1 : d * D ≤ (δ : ℝ) := by
        have hdm : d ≤ (δ : ℝ) / (D + 1) := min_le_right _ _
        calc d * D ≤ ((δ : ℝ) / (D + 1)) * D :=
              mul_le_mul_of_nonneg_right hdm (by positivity)
          _ ≤ (δ : ℝ) := by
              rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
              exact mul_le_mul_of_nonneg_left (by linarith) hδpos.le
      simpa using ENNReal.ofReal_le_ofReal h1
    have := (hvol_le_eps d hd_pos hd_lt).trans (add_le_add le_rfl hd_le)
    simpa [D] using this
  simpa [C_err, mul_add, mul_div_assoc] using hvol_final

/-- Main Gronwall theorem: if `q : ball 0 1 → ℂ` is holomorphic, nonvanishing, `q 0 = 1`, and
`f z := z * q (z^2)` is injective on `ball 0 1`, then `‖deriv q 0‖ ≤ 1`. -/
theorem gronwallB1Bound : GronwallB1Bound := by
  intro q hq_diff hq_nz hq_one hodd_inj
  have hr_bound : ∀ r : ℝ, 1 < r → ‖deriv q 0‖ ^ 2 * r ^ (-2 : ℤ) ≤ r ^ 2 := by
    intro r hr
    obtain ⟨R₀, C_err, hR₀_r, hC_err_nn, hup⟩ :=
      star_polar_upper_bound hq_diff hq_nz hq_one hodd_inj hr
    have hR_le : ∀ R : ℝ, max R₀ (r + 1) ≤ R →
        ‖deriv q 0‖ ^ 2 * (r ^ (-2 : ℤ) - R ^ (-2 : ℤ)) ≤
          r ^ 2 + C_err / (Real.pi * R) := by
      intro R hR
      have hR₀ : R₀ ≤ R := le_trans (le_max_left _ _) hR
      have hrR : r < R := by linarith [le_max_right R₀ (r + 1)]
      have hlow := bessel_annulus_lower_bound hq_diff hq_nz hq_one hodd_inj hr hrR
      have hupp := hup R hR₀
      have hle := hlow.trans hupp
      have hR_pos : 0 < R := lt_trans (lt_trans zero_lt_one hr) hrR
      have hreal : Real.pi * (R ^ 2 - r ^ 2 + ‖deriv q 0‖ ^ 2 * (r ^ (-2 : ℤ) - R ^ (-2 : ℤ))) ≤
          Real.pi * R ^ 2 + C_err / R :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
      have hpi : 0 < Real.pi := Real.pi_pos
      have heq : Real.pi * (R ^ 2 + C_err / (Real.pi * R)) =
          Real.pi * R ^ 2 + C_err / R := by
        field_simp [hpi.ne', hR_pos.ne']
      have hreal' : Real.pi * (R ^ 2 - r ^ 2 + ‖deriv q 0‖ ^ 2 *
          (r ^ (-2 : ℤ) - R ^ (-2 : ℤ))) ≤
          Real.pi * (R ^ 2 + C_err / (Real.pi * R)) := by
        rw [heq]
        exact hreal
      have hcancel := (mul_le_mul_iff_right₀ hpi).mp hreal'
      linarith
    -- Wait: let `R → ∞`!
    by_contra hgt
    push_neg at hgt
    let ε : ℝ := (‖deriv q 0‖ ^ 2 * r ^ (-2 : ℤ) - r ^ 2) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hr_pos : 0 < r := lt_trans zero_lt_one hr
    -- Choose `R` large enough that `C_err / (π * R) < ε / 2` and `‖deriv q 0‖^2 * R⁻² < ε / 2`.
    let R : ℝ := max (max R₀ (r + 1))
      (max (2 * C_err / (Real.pi * ε) + 1) (Real.sqrt (2 * ‖deriv q 0‖ ^ 2 / ε + 1)))
    have hR_ge : max R₀ (r + 1) ≤ R := le_max_left _ _
    have hR_pos : 0 < R := lt_of_lt_of_le (by linarith [le_max_right R₀ (r + 1)]) hR_ge
    have h1 : C_err / (Real.pi * R) < ε / 2 := by
      have hR1 : 2 * C_err / (Real.pi * ε) + 1 ≤ R :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hR1' : 2 * C_err / (Real.pi * ε) < R := by linarith
      rw [div_lt_iff₀ (mul_pos Real.pi_pos hR_pos)]
      have h2 := (div_lt_iff₀ (mul_pos Real.pi_pos hε)).mp hR1'
      nlinarith
    have h2 : ‖deriv q 0‖ ^ 2 * R ^ (-2 : ℤ) ≤ ε / 2 := by
      have hR2 : Real.sqrt (2 * ‖deriv q 0‖ ^ 2 / ε + 1) ≤ R :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hsq : 2 * ‖deriv q 0‖ ^ 2 / ε + 1 ≤ R ^ 2 := by
        calc 2 * ‖deriv q 0‖ ^ 2 / ε + 1
            = (Real.sqrt (2 * ‖deriv q 0‖ ^ 2 / ε + 1)) ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
          _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hR2 2
      have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR_pos
      have h3 : 2 * ‖deriv q 0‖ ^ 2 / ε ≤ R ^ 2 := by linarith
      have h4 := (div_le_iff₀ hε).mp h3
      have hzpow : R ^ (-2 : ℤ) = (R ^ 2)⁻¹ := by simp [zpow_neg, zpow_natCast]
      rw [hzpow, ← div_eq_mul_inv, div_le_iff₀ hR2_pos]
      linarith
    have hR_main := hR_le R hR_ge
    dsimp [ε] at h1 h2
    linarith
  -- Now let `r → 1⁺`:
  by_contra hgt
  push_neg at hgt
  have hsq_gt : 1 < ‖deriv q 0‖ ^ 2 := by
    nlinarith [norm_nonneg (deriv q 0), sq_nonneg (‖deriv q 0‖ - 1)]
  -- Pick `r := 1 + δ` with `r^4 < ‖deriv q 0‖^2`, contradicting `‖deriv q 0‖^2 * r⁻² ≤ r^2`!
  let δ : ℝ := min 1 ((‖deriv q 0‖ ^ 2 - 1) / 30)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith)
  let r : ℝ := 1 + δ
  have hr_gt : 1 < r := by linarith
  have hr_le2 : r ≤ 2 := by
    have : δ ≤ 1 := min_le_left _ _
    linarith
  have hr4_lt : r ^ 4 < ‖deriv q 0‖ ^ 2 := by
    have hδ_le : δ ≤ (‖deriv q 0‖ ^ 2 - 1) / 30 := min_le_right _ _
    have hr_bound_r4 : r ^ 4 - 1 ≤ 15 * δ := by
      have : r ^ 4 - 1 = δ * (4 + 6 * δ + 4 * δ ^ 2 + δ ^ 3) := by dsimp [r]; ring
      rw [this]
      have hδ0 : 0 ≤ δ := hδ_pos.le
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hsq : δ ^ 2 ≤ 1 := by nlinarith [sq_nonneg δ]
      have hcube : δ ^ 3 ≤ 1 := by
        calc δ ^ 3 = δ * δ ^ 2 := by ring
          _ ≤ 1 * 1 := mul_le_mul hδ1 hsq (sq_nonneg δ) zero_le_one
          _ = 1 := one_mul 1
      have hfac : 4 + 6 * δ + 4 * δ ^ 2 + δ ^ 3 ≤ 15 := by nlinarith
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hfac hδ0
    linarith
  have hmain := hr_bound r hr_gt
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos (by linarith)
  have hzpow : r ^ (-2 : ℤ) = (r ^ 2)⁻¹ := by simp [zpow_neg, zpow_natCast]
  rw [hzpow, ← div_eq_mul_inv, div_le_iff₀ hr2_pos] at hmain
  have : r ^ 2 * r ^ 2 = r ^ 4 := by ring
  linarith

end GronwallProof

/-- Unconditional **Koebe Growth Theorem**: for every univalent holomorphic `h : ball 0 1 → ℂ`
with `h 0 = 0` and `deriv h 0 = 1`, `‖h z‖ ≤ ‖z‖ / (1 - ‖z‖)^2` on `ball 0 1`. -/
theorem koebe_growth {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1))
    (h0 : h 0 = 0) (hderiv : deriv h 0 = 1) (hinj : InjOn h (ball 0 1)) :
    ∀ z ∈ ball 0 1, ‖h z‖ ≤ ‖z‖ / (1 - ‖z‖) ^ 2 :=
  koebe_growth_of_gronwall gronwallB1Bound hd h0 hderiv hinj

end RiemannSurface.PlanarSchwarz

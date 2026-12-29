/-
  The Petersson integral over the `Γ`-fundamental set, unfolded along its boundary.

  For a finite-index `Γ ⊆ SL(2, ℤ)` containing `-1` and two weight-two cusp forms `k`, `g`, the
  Petersson product `∫_gammaFundamentalSet Γ petersson 2 k g` is a sum over the cosets of the
  integrals of the slashed forms over the modular domain `𝒟`, and Green's theorem turns each of
  those into a boundary integral: the two vertical rays `±1/2 + iy` and the unit-circle arc. The
  two rays are exchanged by `T` and the two halves of the arc by `S`, up to the coset cocycles
  `pairElt Quotient.out T` and `pairElt Quotient.out S`; on `Γ` the equivariant primitive `U` of `k`
  satisfies the twist law `conj (U (γ • τ)) * g (γ • τ) / denom γ τ ^ 2
  = conj (U τ) * g τ + cχ γ * g τ` with `cχ γ = conj (periodOf Γ γ k)`, so the correction terms are
  the conjugates of the periods. Combining the area identity with the two side-pairing identities
  gives `I * ∫ petersson 2 k g = I/2 * ∑_q conj (periodOf Γ (γT q) k) · ray_q
  + ¼ * ∑_q conj (periodOf Γ (γS q) k) · arc_q`.

  The proof has four layers, each citing what the tree already has rather than re-proving it:
  * the cusp-form analytics — exponential decay of `slashAt g σ` and of its derivative, from
    `CuspFormClass.exp_decay_atImInfty'`, `CuspFormClass.exists_bound` and Cauchy's estimate
    `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`;
  * the primitive transport `V U σ` and its chain rule, from `UpperHalfPlane.ResidueTrace`'s
    `mob`, `hasDerivAt_mob`, `ofComplex_mob`, `im_mob_pos` and `UpperHalfPlane.mdifferentiable_iff`;
  * the area identity `tile_identity`, a five-line instantiation of
    `Complex.integral_modularFundamentalDomain_eq_boundary_of_hasFDerivAt` (the landed Green's
    theorem over `𝒟`) once the integrand's real derivative and its decay bounds are supplied;
  * the side pairing `side_pairing`, which is
    `ModularCurve.gammaFundamentalSet_boundary_sidePairing_of_slash_eq_add` instantiated at
    `φ = conj U * g`, `ψ = g`, `c = cχ`, `Φ = Φt`, `Ψ = slashAt`.
  The left-hand side is unfolded by the coset tiling of `gammaFundamentalSet Γ` and the `ℍ → ℂ`
  measure transport `∫_𝒟 H · im² = ∫_fdC H ∘ ofComplex`.

  `G`, `γT`, `γS` are parameters with their own hypotheses, as in the pin: `G` is the slash of `g`
  by the inverse coset representatives and `γT`, `γS` are the `Γ`-valued cocycles of `T` and `S`.
  The two abbreviations `pairElt` and `slashAt` (with the quotient-form bridge `slashAt_apply_div`)
  are the pin's own, shared with the side-pairing row and homed there.

  References (public mirror, pinned):
  <https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/P2M/Sol/S_ModularCurve_integral_petersson_gammaFundamentalSet_eq_sum_conj_periodOf_mul_edgeIntegral.lean>
  <https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/Theorems/Thm_ModularCurve_integral_petersson_gammaFundamentalSet_eq_sum_conj_periodOf_mul_edgeIntegral.lean>
  spec-pin: Theorems/Thm_ModularCurve_integral_petersson_gammaFundamentalSet_eq_sum_conj_periodOf_mul_edgeIntegral.lean
  spec-pin: P2M/Sol/S_ModularCurve_integral_petersson_gammaFundamentalSet_eq_sum_conj_periodOf_mul_edgeIntegral.lean
  spec-pin: Theorems/Thm_FLT_Gamma0FundamentalSet_integral_gammaFundamentalSet_eq_finsum_integral_fd.lean
  spec-pin: P2M/Sol/S_FLT_Gamma0FundamentalSet_integral_gammaFundamentalSet_eq_finsum_integral_fd.lean
-/
module

public import FLTForHuman.AutomorphicForm.UpperHalfPlane.ModularFundamentalDomain
public import FLTForHuman.ModularForms.Analytic.GammaFundamentalSetBoundary
public import FLTForHuman.ModularForms.Analytic.LevelOneResidue
public import FLTForHuman.ModularForms.EichlerShimura.ExistsEquivariantPrimitive
public import Reserve.HeckeRefactor.PeterssonPeriodPairing
public import FLTForHuman.ModularForms.FundamentalDomainStokes
public import Mathlib.NumberTheory.ModularForms.Bounds

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Set UpperHalfPlane Filter
open scoped MatrixGroups ModularForm ComplexConjugate Topology Pointwise Modular NNReal ENNReal
open ConjAct Pointwise

namespace ModularCurve

section Analytic

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]

private instance isArith (σ : SL(2, ℤ)) :
    (toConjAct ((σ : GL (Fin 2) ℝ)⁻¹) •
      Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) Γ).IsArithmetic := by
  have h := Subgroup.IsArithmetic.conj (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) Γ)
      (Matrix.SpecialLinearGroup.mapGL ℚ σ)⁻¹
  simp only [Matrix.SpecialLinearGroup.map_mapGL, map_inv,
    (show Rat.castHom ℝ = algebraMap ℚ ℝ from rfl)] at h
  exact h

/-- The modular fundamental domain as a region of `ℂ`, in the shape the Green identity uses. -/
def fdC : Set ℂ := {z : ℂ | |z.re| ≤ 1 / 2 ∧ 1 ≤ ‖z‖ ∧ 0 < z.im}

/-- The open box above the unit circle in which the boundary data is bounded. -/
def Ubox : Set ℂ := {z : ℂ | 1 / 2 < z.im ∧ |z.re| < 1}

lemma measurableSet_fdC : MeasurableSet fdC :=
  (measurableSet_le (continuous_abs.comp Complex.continuous_re).measurable measurable_const).inter
    ((measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_lt measurable_const Complex.continuous_im.measurable))

lemma isOpen_Ubox : IsOpen Ubox :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const)

lemma im_gt_of_mem_fdC {z : ℂ} (hz : z ∈ fdC) : 1 / 2 < z.im := by
  obtain ⟨hre, hn, _⟩ := hz
  have h1 : 1 ≤ z.re * z.re + z.im * z.im := by
    have h := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg z]
  have h2 : z.re * z.re ≤ 1 / 4 := by
    have := abs_le.mp hre
    nlinarith
  nlinarith

lemma fdC_subset_Ubox : fdC ⊆ Ubox :=
  fun _ hz => ⟨im_gt_of_mem_fdC hz, by have := hz.1; beta_reduce at this ⊢; linarith⟩

lemma im_pos_of_mem_Ubox {z : ℂ} (hz : z ∈ Ubox) : 0 < z.im := by
  have := hz.1; linarith

lemma sqrt3_div_two_gt : (1 : ℝ) / 2 < Real.sqrt 3 / 2 := by
  have h : (1 : ℝ) < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma ray_mem_Ubox {y : ℝ} (hy : y ∈ Set.Ioi (Real.sqrt 3 / 2)) :
    (-(1 / 2) + y * Complex.I : ℂ) ∈ Ubox := by
  refine ⟨?_, ?_⟩
  · show 1 / 2 < (-(1 / 2) + y * Complex.I : ℂ).im
    simpa using sqrt3_div_two_gt.trans hy
  · show |(-(1 / 2) + y * Complex.I : ℂ).re| < 1
    rw [show (-(1 / 2) + y * Complex.I : ℂ).re = -(1 / 2) by simp, abs_neg,
      abs_of_pos (by norm_num)]
    norm_num

private lemma exp_arc_im_pos {θ : ℝ} (h1 : 0 < θ) (h2 : θ < Real.pi) :
    0 < (Complex.exp (↑θ * Complex.I)).im := by
  simpa using Real.sin_pos_of_pos_of_lt_pi h1 h2

omit [Γ.FiniteIndex] in
private lemma slashAt_eq_translate (f : CuspForm Γ 2) (σ : SL(2, ℤ)) :
    slashAt f σ = ⇑(CuspForm.translate f (σ : GL (Fin 2) ℝ)) ∘ ofComplex := by
  funext z
  rw [Function.comp_apply, slashAt, ← CuspForm.coe_translate f σ]

private lemma tr_decay (f : CuspForm Γ 2) (σ : SL(2, ℤ)) {a : ℝ} (ha : 0 < a) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ τ : ℍ, a ≤ τ.im →
      ‖CuspForm.translate f (σ : GL (Fin 2) ℝ) τ‖ ≤ C * Real.exp (-c * τ.im) := by
  obtain ⟨c, hc, hO⟩ := CuspFormClass.exp_decay_atImInfty' (CuspForm.translate f (σ : GL (Fin 2) ℝ))
  obtain ⟨C₁, hC₁⟩ := hO.bound
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hC₁
  obtain ⟨C₂, hC₂⟩ := CuspFormClass.exists_bound (CuspForm.translate f (σ : GL (Fin 2) ℝ))
  refine ⟨c, hc, max (max C₁ 0) (|C₂| / a * Real.exp (c * max A 0)), ?_, fun τ hτ => ?_⟩
  · exact le_max_of_le_left (le_max_right _ _)
  rcases le_or_gt A τ.im with h | h
  · have h' := hA τ h
    simp only [Real.norm_eq_abs, Real.abs_exp] at h'
    refine h'.trans ?_
    gcongr
    exact le_max_of_le_left (le_max_left _ _)
  · have h2 := hC₂ τ
    have hk : ((2 : ℤ) : ℝ) / 2 = 1 := by norm_num
    rw [hk, Real.rpow_one] at h2
    have hpos := τ.im_pos
    calc ‖CuspForm.translate f (σ : GL (Fin 2) ℝ) τ‖ ≤ C₂ / τ.im := h2
      _ ≤ |C₂| / a := by
          rw [div_le_div_iff₀ hpos ha]
          calc C₂ * a ≤ |C₂| * a := by gcongr; exact le_abs_self _
            _ ≤ |C₂| * τ.im := by gcongr
      _ ≤ |C₂| / a * Real.exp (c * max A 0) * Real.exp (-c * τ.im) := by
          rw [mul_assoc, ← Real.exp_add]
          have hge : 0 ≤ c * max A 0 + -c * τ.im := by
            have : τ.im ≤ max A 0 := h.le.trans (le_max_left _ _)
            nlinarith
          calc |C₂| / a = |C₂| / a * 1 := (mul_one _).symm
            _ ≤ |C₂| / a * Real.exp (c * max A 0 + -c * τ.im) := by
                gcongr; exact Real.one_le_exp hge
      _ ≤ _ := by gcongr; exact le_max_right _ _

lemma slashAt_decay (f : CuspForm Γ 2) (σ : SL(2, ℤ)) {a : ℝ} (ha : 0 < a) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ z : ℂ, a ≤ z.im →
      ‖slashAt f σ z‖ ≤ C * Real.exp (-c * z.im) := by
  obtain ⟨c, hc, C, hC0, hC⟩ := tr_decay f σ ha
  refine ⟨c, hc, C, hC0, fun z hz => ?_⟩
  have hz0 : 0 < z.im := ha.trans_le hz
  have him : (ofComplex z : ℍ).im = z.im := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz0]
    rfl
  have h := hC (ofComplex z) (by rw [him]; exact hz)
  rw [him] at h
  rwa [slashAt_eq_translate, Function.comp_apply]

omit [Γ.FiniteIndex] in
lemma differentiableOn_slashAt (f : CuspForm Γ 2) (σ : SL(2, ℤ)) :
    DifferentiableOn ℂ (slashAt f σ) {z : ℂ | 0 < z.im} := by
  rw [slashAt_eq_translate]
  exact UpperHalfPlane.mdifferentiable_iff.mp (CuspFormClass.holo _)

omit [Γ.FiniteIndex] in
lemma hasDerivAt_slashAt (f : CuspForm Γ 2) (σ : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (slashAt f σ) (deriv (slashAt f σ) z) z :=
  ((differentiableOn_slashAt f σ).differentiableAt
    (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasDerivAt

omit [Γ.FiniteIndex] in
lemma continuousOn_slashAt (f : CuspForm Γ 2) (σ : SL(2, ℤ)) :
    ContinuousOn (slashAt f σ) {z : ℂ | 0 < z.im} :=
  (differentiableOn_slashAt f σ).continuousOn

lemma decay_weaken {φ : ℂ → ℂ} {a c δ C : ℝ} (hC : 0 ≤ C) (hδ : δ ≤ c) (ha : 0 ≤ a)
    (h : ∀ z : ℂ, a ≤ z.im → ‖φ z‖ ≤ C * Real.exp (-c * z.im)) :
    ∀ z : ℂ, a ≤ z.im → ‖φ z‖ ≤ C * Real.exp (-δ * z.im) := by
  intro z hz
  refine (h z hz).trans ?_
  gcongr
  nlinarith [ha.trans hz]

lemma deriv_slashAt_decay (f : CuspForm Γ 2) (σ : SL(2, ℤ)) {a : ℝ} (ha : 0 < a) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ z : ℂ, a ≤ z.im →
      ‖deriv (slashAt f σ) z‖ ≤ C * Real.exp (-c * z.im) := by
  have ha2 : 0 < a / 2 := by linarith
  obtain ⟨c, hc, C, hC0, hC⟩ := slashAt_decay f σ ha2
  refine ⟨c, hc, C * Real.exp (c * (a / 2)) / (a / 2), by positivity, fun z hz => ?_⟩
  have hball : Metric.closedBall z (a / 2) ⊆ {w : ℂ | 0 < w.im} := by
    intro w hw
    have h1 : |(w - z).im| ≤ ‖w - z‖ := Complex.abs_im_le_norm _
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have := (abs_le.mp (h1.trans hw)).1
    simp only [Complex.sub_im] at this
    show 0 < w.im
    linarith
  have hd : DiffContOnCl ℂ (slashAt f σ) (Metric.ball z (a / 2)) :=
    ((differentiableOn_slashAt f σ).mono hball).diffContOnCl_ball (subset_refl _)
  have hsph : ∀ w ∈ Metric.sphere z (a / 2),
      ‖slashAt f σ w‖ ≤ C * Real.exp (c * (a / 2)) * Real.exp (-c * z.im) := by
    intro w hw
    have h1 : |(w - z).im| ≤ ‖w - z‖ := Complex.abs_im_le_norm _
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    have him := (abs_le.mp (h1.trans hw.le)).1
    simp only [Complex.sub_im] at him
    have hwa : a / 2 ≤ w.im := by linarith
    refine (hC w hwa).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    nlinarith
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le ha2 hd hsph
  refine this.trans (le_of_eq ?_)
  ring

/-- The primitive `U` transported by `σ`. -/
def V (U : ℍ → ℂ) (σ : SL(2, ℤ)) (z : ℂ) : ℂ := U (σ • ofComplex z)

private lemma coe_smul_ofComplex (σ : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    ((σ • ofComplex z : ℍ) : ℂ) = CuspFormResidue.mob σ z := by
  have hz' : (ofComplex z : ℍ) = ⟨z, hz⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  rw [hz', ← UpperHalfPlane.ResidueTrace.ofComplex_mob σ hz,
    UpperHalfPlane.ofComplex_apply_of_im_pos (UpperHalfPlane.ResidueTrace.im_mob_pos σ hz)]

private lemma prim_eventuallyEq (U : ℍ → ℂ) (σ : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    V U σ =ᶠ[𝓝 z] (U ∘ ofComplex) ∘ CuspFormResidue.mob σ := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  show U (σ • ofComplex w) = (U ∘ ofComplex) (CuspFormResidue.mob σ w)
  rw [Function.comp_apply]
  have hw' : (ofComplex w : ℍ) = ⟨w, hw⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hw
  rw [hw', ← UpperHalfPlane.ResidueTrace.ofComplex_mob σ hw]

lemma hasDerivAt_V (k : ℍ → ℂ) {U : ℍ → ℂ}
    (hU : ∀ τ : ℍ, HasDerivAt (U ∘ ofComplex) (k τ) ↑τ) (σ : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (V U σ) (slashAt k σ z) z := by
  have h1 : HasDerivAt (U ∘ ofComplex) (k (σ • ofComplex z)) (CuspFormResidue.mob σ z) := by
    have := hU (σ • ofComplex z)
    rwa [coe_smul_ofComplex σ hz] at this
  have h2 := (h1.comp z (UpperHalfPlane.ResidueTrace.hasDerivAt_mob σ hz)).congr_of_eventuallyEq
    (prim_eventuallyEq U σ hz)
  refine h2.congr_deriv ?_
  have hzc : ((ofComplex z : ℍ) : ℂ) = z := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  rw [slashAt, ModularForm.SL_slash_apply, hzc, zpow_neg, zpow_ofNat]

lemma continuousOn_V (k : ℍ → ℂ) {U : ℍ → ℂ}
    (hU : ∀ τ : ℍ, HasDerivAt (U ∘ ofComplex) (k τ) ↑τ) (σ : SL(2, ℤ)) :
    ContinuousOn (V U σ) {z : ℂ | 0 < z.im} :=
  fun _ hz => (hasDerivAt_V k hU σ hz).continuousAt.continuousWithinAt

lemma V_bound (k : ℍ → ℂ) {U : ℍ → ℂ}
    (hU : ∀ τ : ℍ, HasDerivAt (U ∘ ofComplex) (k τ) ↑τ) (σ : SL(2, ℤ))
    (hL : ∃ L : ℂ, Tendsto (fun w : ℍ => U (σ • w)) atImInfty (𝓝 L)) :
    ∃ C, ∀ z : ℂ, 1 / 2 ≤ z.im → |z.re| ≤ 1 → ‖V U σ z‖ ≤ C := by
  obtain ⟨L, hL⟩ := hL
  have hev : ∀ᶠ w : ℍ in atImInfty, ‖U (σ • w)‖ ≤ ‖L‖ + 1 := by
    have := hL.norm.eventually (gt_mem_nhds (lt_add_one ‖L‖))
    exact this.mono fun w hw => hw.le
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hev
  set M : ℝ := max A 1
  set K : Set ℂ := Set.Icc (-1 : ℝ) 1 ×ℂ Set.Icc (1 / 2 : ℝ) M
  have hK : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.reProdIm isClosed_Icc)
      ((Metric.isBounded_Icc _ _).reProdIm (Metric.isBounded_Icc _ _))
  have hsub : K ⊆ {z : ℂ | 0 < z.im} := by
    intro z hz
    have := (Complex.mem_reProdIm.mp hz).2.1
    show 0 < z.im
    linarith
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn ((continuousOn_V k hU σ).mono hsub)
  refine ⟨max C₁ (‖L‖ + 1), fun z hz hre => ?_⟩
  have hz0 : 0 < z.im := by linarith
  rcases le_or_gt z.im M with h | h
  · refine (hC₁ z ?_).trans (le_max_left _ _)
    exact Complex.mem_reProdIm.mpr ⟨abs_le.mp hre, hz, h⟩
  · have hA' : A ≤ ((ofComplex z : ℍ)).im := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz0]
      exact (le_max_left A 1).trans h.le
    exact (hA (ofComplex z) hA').trans (le_max_right _ _)


end Analytic

section Deriv

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]

/-- The `ℝ`-linear map `v ↦ a * v + b * conj v`. -/
def D (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  a • ContinuousLinearMap.id ℝ ℂ + b • (Complex.conjCLE : ℂ →L[ℝ] ℂ)

lemma D_apply (a b v : ℂ) : D a b v = a * v + b * conj v := by
  simp [D]

lemma norm_D_le (a b : ℂ) : ‖D a b‖ ≤ ‖a‖ + ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [D_apply, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
  · rw [norm_mul, Complex.norm_conj]

lemma continuous_D : Continuous fun p : ℂ × ℂ => D p.1 p.2 :=
  (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

lemma I_smul_D_sub (a b : ℂ) : Complex.I • D a b 1 - D a b Complex.I = 2 * Complex.I * b := by
  simp only [D_apply, smul_eq_mul, map_one, Complex.conj_I]
  ring

private lemma hasFDerivAt_conj_mul {V G : ℂ → ℂ} {z K G' : ℂ} (hV : HasDerivAt V K z)
    (hG : HasDerivAt G G' z) :
    HasFDerivAt (fun w => conj (V w) * G w) (D (conj (V z) * G') (G z * conj K)) z := by
  have h1 : HasFDerivAt (fun w => conj (V w))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) K).restrictScalars ℝ)) z :=
    Complex.conjCLE.hasFDerivAt.comp z (hV.hasFDerivAt.restrictScalars ℝ)
  have h2 : HasFDerivAt G ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) G').restrictScalars ℝ) z :=
    hG.hasFDerivAt.restrictScalars ℝ
  refine (h1.mul h2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [D, mul_comm, mul_left_comm, mul_assoc]

/-- The integrand of the Petersson area integral: the primitive's conjugate against the slash of
the cusp form. -/
private def Φt (U g : ℍ → ℂ) (σ : SL(2, ℤ)) (z : ℂ) : ℂ := conj (V U σ z) * slashAt g σ z

/-- Its real derivative. -/
private def Φt' (U k g : ℍ → ℂ) (σ : SL(2, ℤ)) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  D (conj (V U σ z) * deriv (slashAt g σ) z) (slashAt g σ z * conj (slashAt k σ z))

omit [Γ.FiniteIndex] in
private lemma hasFDerivAt_Φt {U k : ℍ → ℂ}
    (hU : ∀ τ : ℍ, HasDerivAt (U ∘ ofComplex) (k τ) ↑τ) (g : CuspForm Γ 2) (σ : SL(2, ℤ))
    {z : ℂ} (hz : 0 < z.im) :
    HasFDerivAt (Φt U g σ) (Φt' U k g σ z) z :=
  hasFDerivAt_conj_mul (hasDerivAt_V k hU σ hz) (hasDerivAt_slashAt g σ hz)

omit [Γ.FiniteIndex] in
private lemma continuousOn_deriv_slashAt (g : CuspForm Γ 2) (σ : SL(2, ℤ)) :
    ContinuousOn (deriv (slashAt g σ)) {z : ℂ | 0 < z.im} :=
  ((differentiableOn_slashAt g σ).analyticOnNhd isOpen_upperHalfPlaneSet).deriv.continuousOn

omit [Γ.FiniteIndex] in
private lemma continuousOn_Φt {U k : ℍ → ℂ}
    (hU : ∀ τ : ℍ, HasDerivAt (U ∘ ofComplex) (k τ) ↑τ) (g : CuspForm Γ 2) (σ : SL(2, ℤ)) :
    ContinuousOn (Φt U g σ) {z : ℂ | 0 < z.im} :=
  (Complex.continuous_conj.comp_continuousOn' (continuousOn_V k hU σ)).mul
    (continuousOn_slashAt g σ)

omit [Γ.FiniteIndex] in
private lemma continuousOn_Φt' (k g : CuspForm Γ 2) {U : ℍ → ℂ}
    (hU : ∀ τ : ℍ, HasDerivAt (U ∘ ofComplex) (k τ) ↑τ) (σ : SL(2, ℤ)) :
    ContinuousOn (Φt' U k g σ) {z : ℂ | 0 < z.im} := by
  have h1 : ContinuousOn (fun z => conj (V U σ z)) {z : ℂ | 0 < z.im} :=
    Complex.continuous_conj.comp_continuousOn' (continuousOn_V k hU σ)
  have h2 : ContinuousOn (fun z => conj (slashAt k σ z)) {z : ℂ | 0 < z.im} :=
    Complex.continuous_conj.comp_continuousOn' (continuousOn_slashAt k σ)
  have ha : ContinuousOn (fun z => conj (V U σ z) * deriv (slashAt g σ) z) {z : ℂ | 0 < z.im} :=
    h1.mul (continuousOn_deriv_slashAt g σ)
  have hb : ContinuousOn (fun z => slashAt g σ z * conj (slashAt k σ z)) {z : ℂ | 0 < z.im} :=
    (continuousOn_slashAt g σ).mul h2
  have hp := ha.prodMk hb
  have e : Φt' U k g σ = (fun p : ℂ × ℂ => D p.1 p.2) ∘ fun z =>
      (conj (V U σ z) * deriv (slashAt g σ) z, slashAt g σ z * conj (slashAt k σ z)) := rfl
  rw [e]
  exact continuous_D.comp_continuousOn hp

private lemma Φt_bounds (k g : CuspForm Γ 2) {U : ℍ → ℂ}
    (hU : HasEquivariantPrimitiveOf Γ k U) (σ : SL(2, ℤ)) :
    ∃ δ > 0,
      (∃ C : ℝ, ∀ z ∈ Ubox, ‖Φt U g σ z‖ ≤ C * Real.exp (-δ * z.im)) ∧
      (∃ C : ℝ, ∀ z ∈ Ubox, ‖Φt' U k g σ z‖ ≤ C * Real.exp (-δ * z.im)) := by
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨c₁, hc₁, C₁, hC₁0, hC₁⟩ := slashAt_decay g σ h2
  obtain ⟨c₂, hc₂, C₂, hC₂0, hC₂⟩ := deriv_slashAt_decay g σ h2
  obtain ⟨c₃, hc₃, C₃, hC₃0, hC₃⟩ := slashAt_decay k σ h2
  obtain ⟨CV, hCV⟩ := V_bound k hU.1 σ (hU.2.2.2 σ)
  set δ := min c₁ (min c₂ c₃) with hδ
  have hδ₁ : δ ≤ c₁ := min_le_left _ _
  have hδ₂ : δ ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₃ : δ ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hG := decay_weaken hC₁0 hδ₁ h2.le hC₁
  have hG' := decay_weaken hC₂0 hδ₂ h2.le hC₂
  have hK := decay_weaken hC₃0 hδ₃ h2.le hC₃
  refine ⟨δ, lt_min hc₁ (lt_min hc₂ hc₃), ⟨CV * C₁, fun z hz => ?_⟩,
    ⟨CV * C₂ + C₁ * C₃, fun z hz => ?_⟩⟩
  · have hzi : 1 / 2 ≤ z.im := hz.1.le
    have hV := hCV z hzi hz.2.le
    rw [Φt, norm_mul, Complex.norm_conj, mul_assoc]
    exact mul_le_mul hV (hG z hzi) (norm_nonneg _) ((norm_nonneg _).trans hV)
  · have hzi : 1 / 2 ≤ z.im := hz.1.le
    have hV := hCV z hzi hz.2.le
    have hCV0 : 0 ≤ CV := (norm_nonneg _).trans hV
    have he : Real.exp (-δ * z.im) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 < δ := lt_min hc₁ (lt_min hc₂ hc₃)
      nlinarith
    refine (norm_D_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, add_mul]
    refine add_le_add ?_ ?_
    · rw [mul_assoc]
      exact mul_le_mul hV (hG' z hzi) (norm_nonneg _) hCV0
    · calc ‖slashAt g σ z‖ * ‖slashAt k σ z‖
          ≤ C₁ * (C₃ * Real.exp (-δ * z.im)) :=
            mul_le_mul ((hG z hzi).trans (by nlinarith)) (hK z hzi) (norm_nonneg _) hC₁0
        _ = C₁ * C₃ * Real.exp (-δ * z.im) := by ring

private lemma tile_identity (k g : CuspForm Γ 2) {U : ℍ → ℂ}
    (hU : HasEquivariantPrimitiveOf Γ k U) (σ : SL(2, ℤ)) :
    (∫ z in fdC, 2 * Complex.I * (slashAt g σ z * conj (slashAt k σ z))) =
      Complex.I • (∫ y in Set.Ioi (Real.sqrt 3 / 2), Φt U g σ (1 / 2 + y * Complex.I)) -
        Complex.I • (∫ y in Set.Ioi (Real.sqrt 3 / 2), Φt U g σ (-(1 / 2) + y * Complex.I)) -
        ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
          Φt U g σ (Complex.exp (θ * Complex.I)) * (Complex.I * Complex.exp (θ * Complex.I)) := by
  obtain ⟨δ, hδ, hΦ, hΦ'⟩ := Φt_bounds k g hU σ
  have hE := Complex.integral_modularFundamentalDomain_eq_boundary_of_hasFDerivAt (Φt U g σ)
    (Φt' U k g σ) Ubox δ hδ isOpen_Ubox fdC_subset_Ubox
    (fun z hz => hasFDerivAt_Φt hU.1 g σ (im_pos_of_mem_Ubox hz))
    ((continuousOn_Φt' k g hU.1 σ).mono fun z hz => im_pos_of_mem_Ubox hz) hΦ hΦ'
  rw [← hE]
  refine setIntegral_congr_fun measurableSet_fdC fun z _ => ?_
  simp only [Φt']
  rw [I_smul_D_sub]

lemma integrableOn_ray {F : ℂ → ℂ} (hc : ContinuousOn F {z : ℂ | 0 < z.im}) {C δ : ℝ}
    (hδ : 0 < δ) (hb : ∀ z ∈ Ubox, ‖F z‖ ≤ C * Real.exp (-δ * z.im)) :
    IntegrableOn (fun y : ℝ => F (-(1 / 2) + y * Complex.I)) (Set.Ioi (Real.sqrt 3 / 2)) := by
  have hpath : Continuous fun y : ℝ => (-(1 / 2) + y * Complex.I : ℂ) := by fun_prop
  have hcont : ContinuousOn (fun y : ℝ => F (-(1 / 2) + y * Complex.I))
      (Set.Ioi (Real.sqrt 3 / 2)) :=
    hc.comp hpath.continuousOn fun y hy => im_pos_of_mem_Ubox (ray_mem_Ubox hy)
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi _ hδ).const_mul C)
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_
  have := hb _ (ray_mem_Ubox hy)
  simpa using this

lemma intervalIntegrable_arc {F : ℂ → ℂ} (hc : ContinuousOn F {z : ℂ | 0 < z.im}) :
    IntervalIntegrable (fun θ : ℝ => F (Complex.exp (↑θ * Complex.I)) *
      (Complex.I * Complex.exp (↑θ * Complex.I))) volume (Real.pi / 3) (2 * Real.pi / 3) := by
  refine ContinuousOn.intervalIntegrable ?_
  have hpath : Continuous fun θ : ℝ => Complex.exp (↑θ * Complex.I) := by fun_prop
  have hmem : ∀ θ ∈ Set.uIcc (Real.pi / 3) (2 * Real.pi / 3),
      Complex.exp (↑θ * Complex.I) ∈ {z : ℂ | 0 < z.im} := by
    intro θ hθ
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    exact exp_arc_im_pos (by linarith [Real.pi_pos, hθ.1]) (by linarith [Real.pi_pos, hθ.2])
  have h2 : Continuous fun θ : ℝ => Complex.I * Complex.exp (↑θ * Complex.I) := by fun_prop
  exact (hc.comp hpath.continuousOn hmem).mul h2.continuousOn


end Deriv

section Pairing

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (k g : CuspForm Γ 2)

open Classical in
/-- The period cocycle of the twist law: the conjugate of `periodOf` on `Γ`, zero off `Γ`. -/
private def cχ (γ : SL(2, ℤ)) : ℂ := if h : γ ∈ Γ then conj (periodOf Γ ⟨γ, h⟩ k) else 0

omit [Γ.FiniteIndex] in
private lemma cχ_coe (γ : Γ) : cχ k γ = conj (periodOf Γ γ k) := by
  simp [cχ, γ.2]

omit [Γ.FiniteIndex] in
private lemma g_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (τ : ℍ) :
    g (γ • τ) = denom (γ : GL (Fin 2) ℝ) ↑τ ^ 2 * g τ := by
  have h := SlashInvariantForm.slash_action_eqn_SL'' (k := 2) g hγ τ
  simpa [zpow_ofNat] using h

omit [Γ.FiniteIndex] in
private lemma U_smul {U : ℍ → ℂ} (hU : HasEquivariantPrimitiveOf Γ k U)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (τ : ℍ) :
    U (γ • τ) = U τ + periodOf Γ ⟨γ, hγ⟩ k := by
  have h1 := hU.2.2.1.sub_eq_period ⟨γ, hγ⟩ τ
  have h2 := periodOf_apply_eq_sub_of_hasEquivariantPrimitiveOf Γ k hU ⟨γ, hγ⟩
  rw [h2]
  change U (γ • τ) - U τ = U (γ • (UpperHalfPlane.I : ℍ)) - U (UpperHalfPlane.I : ℍ) at h1
  change U (γ • τ) = U τ + (U (γ • (UpperHalfPlane.I : ℍ)) - U (UpperHalfPlane.I : ℍ))
  rw [← h1]; ring

omit [Γ.FiniteIndex] in
private lemma twist_law {U : ℍ → ℂ} (hU : HasEquivariantPrimitiveOf Γ k U)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Γ) (τ : ℍ) :
    conj (U (γ • τ)) * g (γ • τ) / denom (γ : GL (Fin 2) ℝ) ↑τ ^ 2 =
      conj (U τ) * g τ + cχ k γ * g τ := by
  have hD : denom (γ : GL (Fin 2) ℝ) ↑τ ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  rw [U_smul k hU hγ, g_smul g hγ, map_add, cχ, dite_eq_left hγ]
  field_simp

omit [Γ.FiniteIndex] in
private lemma Φt_eq {U : ℍ → ℂ} (σ : SL(2, ℤ)) (z : ℂ) :
    Φt U g σ z = conj (U (σ • ofComplex z)) * g (σ • ofComplex z) /
      denom (σ : GL (Fin 2) ℝ) (ofComplex z) ^ 2 := by
  rw [Φt, V, slashAt_apply_div, mul_div_assoc]

variable [Fintype (SL(2, ℤ) ⧸ Γ)]

private lemma side_pairing {U : ℍ → ℂ} (hU : HasEquivariantPrimitiveOf Γ k U) :
    ((∑ q : SL(2, ℤ) ⧸ Γ, ∫ y in Set.Ioi (Real.sqrt 3 / 2),
        Φt U g (Quotient.out q)⁻¹ (1 / 2 + y * Complex.I)) =
      (∑ q : SL(2, ℤ) ⧸ Γ, ∫ y in Set.Ioi (Real.sqrt 3 / 2),
        Φt U g (Quotient.out q)⁻¹ (-(1 / 2) + y * Complex.I)) +
      ∑ q : SL(2, ℤ) ⧸ Γ,
        cχ k (pairElt Γ Quotient.out ModularGroup.T q) *
          ∫ y in Set.Ioi (Real.sqrt 3 / 2),
            slashAt g (Quotient.out q)⁻¹ (-(1 / 2) + y * Complex.I)) ∧
    2 * (∑ q : SL(2, ℤ) ⧸ Γ, ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
        Φt U g (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
          (Complex.I * Complex.exp (θ * Complex.I))) =
      -∑ q : SL(2, ℤ) ⧸ Γ,
        cχ k (pairElt Γ Quotient.out ModularGroup.S q) *
          ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
            slashAt g (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
              (Complex.I * Complex.exp (θ * Complex.I)) := by
  refine gammaFundamentalSet_boundary_sidePairing_of_slash_eq_add Γ
    (fun τ => conj (U τ) * g τ) g (cχ k) (fun γ hγ τ => twist_law k g hU γ hγ τ)
    (fun σ z => Φt U g σ z) (fun σ z => slashAt g σ z)
    (fun σ z => Φt_eq g σ z) (fun σ z => slashAt_apply_div g σ z)
    (Set.Ioi (Real.sqrt 3 / 2)) measurableSet_Ioi (Set.Ioi_subset_Ioi (by positivity))
    (fun q => ?_) (fun q => ?_) (fun q => ?_) (fun q => ?_)
  · obtain ⟨δ, hδ, ⟨C, hC⟩, -⟩ := Φt_bounds k g hU (Quotient.out q)⁻¹
    exact integrableOn_ray (continuousOn_Φt hU.1 g _) hδ hC
  · obtain ⟨c, hc, C, -, hC⟩ := slashAt_decay g (Quotient.out q)⁻¹ (by norm_num : (0 : ℝ) < 1 / 2)
    exact integrableOn_ray (continuousOn_slashAt g _) hc fun z hz => hC z hz.1.le
  · exact intervalIntegrable_arc (continuousOn_Φt hU.1 g _)
  · exact intervalIntegrable_arc (continuousOn_slashAt g _)

end Pairing

section LHS

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Fintype (SL(2, ℤ) ⧸ Γ)]

omit [Γ.FiniteIndex] [Fintype (SL(2, ℤ) ⧸ Γ)] in
lemma measurableSet_fd : MeasurableSet ModularGroup.fd :=
  ModularGroup.isClosed_fd.measurableSet

omit [Γ.FiniteIndex] [Fintype (SL(2, ℤ) ⧸ Γ)] in
lemma preimage_fdC : UpperHalfPlane.coe ⁻¹' fdC = ModularGroup.fd := by
  ext τ
  simp only [fdC, Set.mem_preimage, Set.mem_ofPred_eq, ModularGroup.fd, UpperHalfPlane.coe_im,
    UpperHalfPlane.coe_re]
  rw [Complex.normSq_eq_norm_sq, one_le_sq_iff₀ (norm_nonneg _)]
  exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, τ.im_pos⟩⟩

omit [Γ.FiniteIndex] [Fintype (SL(2, ℤ) ⧸ Γ)] in
lemma fdC_subset_range : fdC ⊆ Set.range UpperHalfPlane.coe := by
  rw [UpperHalfPlane.range_coe]; exact fun z hz => hz.2.2

omit [Γ.FiniteIndex] [Fintype (SL(2, ℤ) ⧸ Γ)] in
/-- The hyperbolic weight `y⁻²` as a density of `volume` against the pullback measure along
`UpperHalfPlane.coe`. -/
private def wt (z : ℍ) : ℝ≥0 := ⟨(z.im : ℝ)⁻¹ ^ 2, by positivity⟩

omit [Γ.FiniteIndex] [Fintype (SL(2, ℤ) ⧸ Γ)] in
private lemma wt_coe (τ : ℍ) : ((wt τ : ℝ)) = (τ.im : ℝ)⁻¹ ^ 2 := rfl

omit [Γ.FiniteIndex] [Fintype (SL(2, ℤ) ⧸ Γ)] in
private lemma measurable_wt : Measurable wt := by
  have h : Measurable fun z : ℍ => (z.im : ℝ)⁻¹ ^ 2 :=
    (UpperHalfPlane.continuous_im.measurable.inv).pow_const 2
  exact h.subtype_mk

omit [Γ.FiniteIndex] [Fintype (SL(2, ℤ) ⧸ Γ)] in
private lemma volume_eq_withDensity :
    (volume : Measure ℍ) = (volume.comap UpperHalfPlane.coe).withDensity fun z => (wt z : ℝ≥0∞) := by
  rw [UpperHalfPlane.volume_def]
  congr 1 with z
  congr 1
  apply NNReal.coe_injective
  rw [wt_coe]
  push_cast
  rw [one_div, inv_pow]

omit [Γ.FiniteIndex] [Fintype (SL(2, ℤ) ⧸ Γ)] in
lemma setIntegral_fd_mul_im_sq (H : ℍ → ℂ) :
    ∫ τ in ModularGroup.fd, H τ * ((τ.im : ℝ) : ℂ) ^ 2 = ∫ z in fdC, H (ofComplex z) := by
  have mp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (Set.range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  have hc : ∀ τ : ℍ, (((wt τ : ℝ)) : ℂ) = (((τ.im : ℝ)⁻¹ : ℂ) ^ 2) := by
    intro τ
    rw [wt_coe]
    push_cast
    ring
  calc ∫ τ in ModularGroup.fd, H τ * ((τ.im : ℝ) : ℂ) ^ 2
      = ∫ τ in ModularGroup.fd, wt τ •
          (H τ * ((τ.im : ℝ) : ℂ) ^ 2) ∂(volume.comap UpperHalfPlane.coe) := by
        rw [volume_eq_withDensity]
        exact setIntegral_withDensity_eq_setIntegral_smul measurable_wt _ measurableSet_fd
    _ = ∫ τ in ModularGroup.fd, H (ofComplex (τ : ℂ)) ∂(volume.comap UpperHalfPlane.coe) := by
        refine setIntegral_congr_fun measurableSet_fd fun τ _ => ?_
        rw [NNReal.smul_def, Complex.real_smul, hc τ, UpperHalfPlane.ofComplex_apply]
        have h0 : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_pos.ne'
        field_simp
    _ = ∫ z in fdC, H (ofComplex z) ∂(volume.restrict (Set.range UpperHalfPlane.coe)) := by
        rw [← mp.setIntegral_preimage_emb UpperHalfPlane.measurableEmbedding_coe
          (fun z => H (ofComplex z)) fdC, preimage_fdC]
    _ = ∫ z in fdC, H (ofComplex z) := by
        rw [Measure.restrict_restrict measurableSet_fdC, Set.inter_eq_left.mpr fdC_subset_range]

namespace SmoothedReciprocityOf

section

variable (k g : CuspForm Γ 2)

omit [Fintype (SL(2, ℤ) ⧸ Γ)] in
theorem integrableOn_petersson :
    IntegrableOn (UpperHalfPlane.petersson 2 k g)
      (FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ) := by
  obtain ⟨C, hC⟩ := CuspFormClass.petersson_bounded_left 2 _ k g
  have hc : Continuous (UpperHalfPlane.petersson 2 k g) :=
    UpperHalfPlane.petersson_continuous 2 (CuspFormClass.holo k).continuous
      (CuspFormClass.holo g).continuous
  exact Measure.integrableOn_of_bounded
    (FLT.Gamma0FundamentalSet.volume_gammaFundamentalSet_lt_top Γ).ne hc.aestronglyMeasurable
    (Filter.Eventually.of_forall hC)

end

end SmoothedReciprocityOf

lemma measurableSet_smul_fd (γ : SL(2, ℤ)) : MeasurableSet (γ • (𝒟 : Set ℍ)) :=
  (ModularGroup.isClosed_fd.smul γ).measurableSet

lemma measurePreserving_smul (γ : SL(2, ℤ)) :
    MeasurePreserving (fun w : ℍ => γ • w) volume volume := by
  have hemb : MeasurableEmbedding (fun w : ℍ => γ • w) :=
    (Homeomorph.smul γ (α := ℍ)).measurableEmbedding
  exact ⟨hemb.measurable, by
    ext s hs
    rw [Measure.map_apply hemb.measurable hs, Set.preimage_smul,
      FLT.HyperbolicMeasure.volume_smul_sl2z]⟩

lemma setIntegral_smul_fd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : SL(2, ℤ)) (f : ℍ → E) :
    ∫ u in γ • (𝒟 : Set ℍ), f u = ∫ w in (𝒟 : Set ℍ), f (γ • w) := by
  rw [← Set.image_smul]
  exact (measurePreserving_smul γ).setIntegral_image_emb
    (Homeomorph.smul γ (α := ℍ)).measurableEmbedding f _

omit [Γ.FiniteIndex] [Fintype (SL(2, ℤ) ⧸ Γ)] in
lemma aedisjoint_tiles (hneg : (-1 : SL(2, ℤ)) ∈ Γ) {q q' : SL(2, ℤ) ⧸ Γ}
    (hqq' : q ≠ q') :
    AEDisjoint volume ((Quotient.out q)⁻¹ • (𝒟 : Set ℍ)) ((Quotient.out q')⁻¹ • (𝒟 : Set ℍ)) := by
  set a := (Quotient.out q : SL(2, ℤ)) with ha
  set b := (Quotient.out q' : SL(2, ℤ)) with hb
  have hset : a⁻¹ • (𝒟 : Set ℍ) ∩ b⁻¹ • (𝒟 : Set ℍ) =
      a⁻¹ • ((a * b⁻¹) • (𝒟 : Set ℍ) ∩ 𝒟) := by
    rw [Set.smul_set_inter, ← mul_smul, inv_mul_cancel_left, Set.inter_comm]
  have hne : ∀ ε : SL(2, ℤ), ε ∈ Γ → ε ∈ Subgroup.center SL(2, ℤ) → a * b⁻¹ ≠ ε := by
    intro ε hε hc h
    apply hqq'
    rw [← Quotient.out_eq q, ← Quotient.out_eq q']
    change (QuotientGroup.mk a : SL(2, ℤ) ⧸ Γ) = QuotientGroup.mk b
    rw [QuotientGroup.eq]
    have hthis : a = ε * b := by rw [← h, inv_mul_cancel_right]
    have hc' : b⁻¹ * ε⁻¹ = ε⁻¹ * b⁻¹ := Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hc) b⁻¹
    rw [hthis, mul_inv_rev, hc', mul_assoc, inv_mul_cancel, mul_one]
    exact Γ.inv_mem hε
  have h1 : a * b⁻¹ ≠ 1 := hne 1 Γ.one_mem (Subgroup.one_mem _)
  have h2 : a * b⁻¹ ≠ -1 := hne (-1) hneg (by
    rw [Subgroup.mem_center_iff]; intro g; simp)
  rw [AEDisjoint, hset, FLT.HyperbolicMeasure.volume_smul_sl2z]
  exact FLT.ModularFundamentalDomain.volume_smul_fd_inter_fd h1 h2

private lemma integral_gammaFundamentalSet_eq_sum_fd (hneg : (-1 : SL(2, ℤ)) ∈ Γ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℍ → E) (hf : IntegrableOn f (FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ)) :
    ∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ, f τ =
      ∑ q : SL(2, ℤ) ⧸ Γ, ∫ τ in ModularGroup.fd, f ((Quotient.out q)⁻¹ • τ) := by
  rw [FLT.Gamma0FundamentalSet.gammaFundamentalSet]
  rw [integral_iUnion_ae (fun q => (measurableSet_smul_fd _).nullMeasurableSet)
    (fun q q' h => aedisjoint_tiles hneg h) hf, tsum_fintype]
  exact Finset.sum_congr rfl fun q _ => setIntegral_smul_fd _ f

private lemma lhs_unfold (hneg : (-1 : SL(2, ℤ)) ∈ Γ) (k g : CuspForm Γ 2) :
    ∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ, UpperHalfPlane.petersson 2 k g τ =
      ∑ q : SL(2, ℤ) ⧸ Γ,
        ∫ z in fdC, slashAt g (Quotient.out q)⁻¹ z * conj (slashAt k (Quotient.out q)⁻¹ z) := by
  rw [integral_gammaFundamentalSet_eq_sum_fd hneg _ (SmoothedReciprocityOf.integrableOn_petersson k g)]
  refine Finset.sum_congr rfl fun q _ => ?_
  set σ : SL(2, ℤ) := (Quotient.out q)⁻¹ with hσ
  calc ∫ τ in ModularGroup.fd, UpperHalfPlane.petersson 2 k g (σ • τ)
      = ∫ τ in ModularGroup.fd,
          (slashAt g σ τ * conj (slashAt k σ τ)) * ((τ.im : ℝ) : ℂ) ^ 2 := by
        refine setIntegral_congr_fun measurableSet_fd fun τ _ => ?_
        rw [← UpperHalfPlane.petersson_slash_SL 2 k g σ τ, UpperHalfPlane.petersson]
        have h1 : (⇑k ∣[(2 : ℤ)] σ) τ = slashAt k σ ↑τ := by
          rw [slashAt, UpperHalfPlane.ofComplex_apply]
        have h2 : (⇑g ∣[(2 : ℤ)] σ) τ = slashAt g σ ↑τ := by
          rw [slashAt, UpperHalfPlane.ofComplex_apply]
        rw [h1, h2, mul_comm (slashAt g σ ↑τ) (conj (slashAt k σ ↑τ))]
        rfl
    _ = ∫ z in fdC, slashAt g σ (ofComplex z) * conj (slashAt k σ (ofComplex z)) :=
        setIntegral_fd_mul_im_sq _
    _ = ∫ z in fdC, slashAt g σ z * conj (slashAt k σ z) := by
        refine setIntegral_congr_fun measurableSet_fdC fun z hz => ?_
        have h : ((ofComplex z : ℍ) : ℂ) = z := by
          rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz.2.2]
        rw [h]


end LHS

section Headline

/-- **The Petersson integral unfolded along the boundary of the `Γ`-fundamental set.** The
Petersson product of two weight-two cusp forms over `gammaFundamentalSet Γ`, multiplied by `I`, is
`I/2` times the left-ray sum of the edge integrals weighted by the conjugates of the periods at the
`T`-cocycles plus `¼` times the arc sum weighted by the conjugates of the periods at the
`S`-cocycles. The `G`, `γT` and `γS` are parameters: `G` is the slash of `g` by the inverse coset
representatives, and `γT`, `γS` are the `Γ`-valued cocycles of `T` and `S`. -/
theorem integral_petersson_gammaFundamentalSet_eq_sum_conj_periodOf_mul_edgeIntegral
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hneg : (-1 : SL(2, ℤ)) ∈ Γ)
    [Fintype (SL(2, ℤ) ⧸ Γ)]
    (k g : CuspForm Γ 2)
    (γT γS : SL(2, ℤ) ⧸ Γ → Γ)
    (hT : ∀ q, ((γT q : Γ) : SL(2, ℤ)) =
      (Quotient.out (ModularGroup.T • q))⁻¹ * ModularGroup.T * Quotient.out q)
    (hS : ∀ q, ((γS q : Γ) : SL(2, ℤ)) =
      (Quotient.out (ModularGroup.S • q))⁻¹ * ModularGroup.S * Quotient.out q)
    (G : SL(2, ℤ) ⧸ Γ → ℂ → ℂ)
    (hG : ∀ q z, G q z = g ((Quotient.out q)⁻¹ • ofComplex z) /
      denom (((Quotient.out q)⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) (ofComplex z) ^ 2) :
    Complex.I * (∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ,
        UpperHalfPlane.petersson 2 k g τ) =
      Complex.I / 2 * ∑ q : SL(2, ℤ) ⧸ Γ,
          conj (periodOf Γ (γT q) k) *
            (∫ y in Set.Ioi (Real.sqrt 3 / 2), G q (-(1 / 2) + y * Complex.I)) +
        1 / 4 * ∑ q : SL(2, ℤ) ⧸ Γ,
          conj (periodOf Γ (γS q) k) *
            (∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
              G q (Complex.exp (θ * Complex.I)) * (Complex.I * Complex.exp (θ * Complex.I))) := by
  obtain ⟨U, hU⟩ := exists_hasEquivariantPrimitiveOf Γ k
  have hG' : G = fun q => slashAt g (Quotient.out q)⁻¹ := by
    funext q z
    rw [hG, slashAt_apply_div]
  subst hG'
  beta_reduce
  have hpairT : ∀ q : SL(2, ℤ) ⧸ Γ,
      pairElt Γ Quotient.out ModularGroup.T q = ((γT q : Γ) : SL(2, ℤ)) := fun q => by
    rw [pairElt, ← hT q]
  have hpairS : ∀ q : SL(2, ℤ) ⧸ Γ,
      pairElt Γ Quotient.out ModularGroup.S q = ((γS q : Γ) : SL(2, ℤ)) := fun q => by
    rw [pairElt, ← hS q]
  have hcT : ∀ q : SL(2, ℤ) ⧸ Γ,
      cχ k (pairElt Γ Quotient.out ModularGroup.T q) = conj (periodOf Γ (γT q) k) := fun q => by
    rw [hpairT q]
    exact cχ_coe k (γT q)
  have hcS : ∀ q : SL(2, ℤ) ⧸ Γ,
      cχ k (pairElt Γ Quotient.out ModularGroup.S q) = conj (periodOf Γ (γS q) k) := fun q => by
    rw [hpairS q]
    exact cχ_coe k (γS q)
  obtain ⟨e2, e3⟩ := side_pairing k g hU
  simp only [hcT, hcS] at e2 e3
  have e1 : ∀ q : SL(2, ℤ) ⧸ Γ,
      2 * Complex.I * (∫ z in fdC,
          slashAt g (Quotient.out q)⁻¹ z * conj (slashAt k (Quotient.out q)⁻¹ z)) =
        Complex.I * (∫ y in Set.Ioi (Real.sqrt 3 / 2),
            Φt U g (Quotient.out q)⁻¹ (1 / 2 + y * Complex.I)) -
          Complex.I * (∫ y in Set.Ioi (Real.sqrt 3 / 2),
            Φt U g (Quotient.out q)⁻¹ (-(1 / 2) + y * Complex.I)) -
          ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
            Φt U g (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
              (Complex.I * Complex.exp (θ * Complex.I)) := fun q => by
    conv_lhs => rw [← integral_const_mul]
    rw [tile_identity k g hU (Quotient.out q)⁻¹]
    simp only [smul_eq_mul]
  have e1s := Finset.sum_congr rfl fun q (_ : q ∈ Finset.univ) => e1 q
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at e1s
  rw [lhs_unfold hneg k g]
  linear_combination (1 / 2 : ℂ) * e1s + (Complex.I / 2) * e2 - (1 / 4 : ℂ) * e3

end Headline

end ModularCurve

namespace FLT.Gamma0FundamentalSet

/-- The integral over `gammaFundamentalSet Γ` of an integrable function unfolds as a finite sum
over the cosets of `Γ` of the integrals over the modular fundamental domain `𝒟`, transported by
the inverse representatives. -/
theorem integral_gammaFundamentalSet_eq_finsum_integral_fd
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (hΓ : (-1 : SL(2, ℤ)) ∈ Γ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℍ → E) (hf : IntegrableOn f (FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ)) :
    ∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ, f τ =
      ∑ᶠ q : SL(2, ℤ) ⧸ Γ, ∫ τ in ModularGroup.fd, f ((Quotient.out q)⁻¹ • τ) := by
  have : Fintype (SL(2, ℤ) ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex
  rw [finsum_eq_sum_of_fintype]
  exact ModularCurve.integral_gammaFundamentalSet_eq_sum_fd hΓ f hf

end FLT.Gamma0FundamentalSet

/-
  The holomorphic Riemann bilinear relation for the `Γ`-fundamental set.

  For a finite-index subgroup `Γ ≤ SL(2, ℤ)` containing `-1`, two weight-two cusp forms `k`, `g`
  and the cocycles `γT`, `γS` of the cosets at `T` and `S`, the sum of the periods of `k` at the
  `T`- and `S`-cocycles against the corresponding edge integrals of the slash of `g` vanishes.
  The identity is the boundary form of the holomorphic Riemann bilinear relation, obtained from
  Green's theorem on the modular domain `𝒟` applied to the non-holomorphic function
  `V U σ * slashC g σ`, where `V U σ` is an equivariant primitive of `k` transported by `σ`. The
  correction terms of the side pairing are the un-conjugated periods of `k`; the edge bounds are
  the analytic engine of `PeterssonBoundaryUnfolding`.

  spec-pin: Theorems/Thm_ModularCurve_sum_periodOf_mul_edgeIntegral_eq_zero.lean
  spec-pin: P2M/Sol/S_ModularCurve_sum_periodOf_mul_edgeIntegral_eq_zero.lean
-/
module

public import Reserve.HeckeRefactor.PeterssonBoundaryUnfolding

@[expose] public section

set_option autoImplicit false

noncomputable section

open UpperHalfPlane Filter Complex MeasureTheory Asymptotics
open scoped MatrixGroups Topology ModularForm ComplexConjugate Real NNReal Pointwise

namespace ModularCurve

/-- The weight-two slash of `φ` by `σ`, read in the quotient form of the automorphy factor. -/
def slashC (φ : ℍ → ℂ) (σ : SL(2, ℤ)) (z : ℂ) : ℂ :=
  φ (σ • ofComplex z) / denom (σ : GL (Fin 2) ℝ) (ofComplex z) ^ 2

private lemma slashC_eq_slashAt (φ : ℍ → ℂ) (σ : SL(2, ℤ)) :
    slashC φ σ = slashAt φ σ := by
  funext z
  rw [slashC, ← slashAt_apply_div]

/-- `slashC` in slash-operator form. -/
theorem slashC_eq_slash (φ : ℍ → ℂ) (σ : SL(2, ℤ)) (z : ℂ) :
    slashC φ σ z = (φ ∣[(2 : ℤ)] σ) (ofComplex z) := by
  rw [slashC, ← slashAt_apply_div]
  rfl

/-- `slashC` at a point of `ℍ`. -/
theorem slashC_coe (φ : ℍ → ℂ) (σ : SL(2, ℤ)) (τ : ℍ) :
    slashC φ σ τ = (φ ∣[(2 : ℤ)] σ) τ := by
  rw [slashC_eq_slash, ofComplex_apply]

/-- A weight-two cusp form slashed by `σ` has exponential decay in `Im z`, with exponent
`c > 0`. -/
theorem slashC_decay {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (f : CuspForm Γ 2)
    (σ : SL(2, ℤ)) {a : ℝ} (ha : 0 < a) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ z : ℂ, a ≤ z.im → ‖slashC f σ z‖ ≤ C * Real.exp (-c * z.im) := by
  simpa only [slashC_eq_slashAt] using slashAt_decay f σ ha

/-- The derivative of `slashC f σ` has exponential decay in `Im z`. -/
theorem deriv_slashC_decay {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (f : CuspForm Γ 2)
    (σ : SL(2, ℤ)) {a : ℝ} (ha : 0 < a) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ z : ℂ, a ≤ z.im →
      ‖deriv (slashC f σ) z‖ ≤ C * Real.exp (-c * z.im) := by
  have h : slashC f σ = slashAt f σ := slashC_eq_slashAt f σ
  rw [h]
  exact deriv_slashAt_decay f σ ha

/-- `slashC f σ` is complex differentiable on the upper half plane. -/
theorem differentiableOn_slashC {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (f : CuspForm Γ 2)
    (σ : SL(2, ℤ)) : DifferentiableOn ℂ (slashC f σ) {z : ℂ | 0 < z.im} := by
  have h : slashC f σ = slashAt f σ := slashC_eq_slashAt f σ
  rw [h]
  exact differentiableOn_slashAt f σ

/-- `slashC f σ` is differentiable at every point of the upper half plane. -/
theorem hasDerivAt_slashC {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (f : CuspForm Γ 2)
    (σ : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (slashC f σ) (deriv (slashC f σ) z) z := by
  have h : slashC f σ = slashAt f σ := slashC_eq_slashAt f σ
  rw [h]
  exact hasDerivAt_slashAt f σ hz

/-- `slashC f σ` is continuous on the upper half plane. -/
theorem continuousOn_slashC {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (f : CuspForm Γ 2)
    (σ : SL(2, ℤ)) : ContinuousOn (slashC f σ) {z : ℂ | 0 < z.im} := by
  have h : slashC f σ = slashAt f σ := slashC_eq_slashAt f σ
  rw [h]
  exact continuousOn_slashAt f σ

/-- The real derivative of a product of two holomorphic functions. -/
theorem hasFDerivAt_mul_holo {V₀ G : ℂ → ℂ} {z K G' : ℂ} (hV : HasDerivAt V₀ K z)
    (hG : HasDerivAt G G' z) :
    HasFDerivAt (fun w => V₀ w * G w) (D (V₀ z * G' + G z * K) 0) z := by
  have h : HasFDerivAt (fun w => V₀ w * G w)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (K * G z + V₀ z * G')).restrictScalars ℝ)
      z := (hV.mul hG).hasFDerivAt.restrictScalars ℝ
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  rw [D_apply, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply]
  change v * (K * G z + V₀ z * G') = (V₀ z * G' + G z * K) * v + 0 * (starRingEnd ℂ) v
  ring

/-- The integrand of the holomorphic area integral: the transported primitive times the slash
of `g`. -/
def Φh (U : ℍ → ℂ) (g : ℍ → ℂ) (σ : SL(2, ℤ)) (z : ℂ) : ℂ := V U σ z * slashC g σ z

/-- The real derivative of `Φh`. -/
def Φh' (U : ℍ → ℂ) (k g : ℍ → ℂ) (σ : SL(2, ℤ)) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  D (V U σ z * deriv (slashC g σ) z + slashC g σ z * slashC k σ z) 0

/-- `Φh` has the real derivative `Φh'` at every point of the upper half plane. -/
theorem hasFDerivAt_Φh {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k g : CuspForm Γ 2}
    {U : ℍ → ℂ} (hU : ModularCurve.HasEquivariantPrimitiveOf Γ k U) (σ : SL(2, ℤ)) {z : ℂ}
    (hz : 0 < z.im) : HasFDerivAt (Φh U g σ) (Φh' U k g σ z) z := by
  have hV : HasDerivAt (V U σ) (slashC k σ z) z := by
    have h := hasDerivAt_V k hU.1 σ hz
    simpa only [slashC_eq_slashAt] using h
  exact hasFDerivAt_mul_holo hV (hasDerivAt_slashC g σ hz)

/-- The derivative `deriv (slashC g σ)` is continuous on the upper half plane. -/
theorem continuousOn_deriv_slashC {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (g : CuspForm Γ 2)
    (σ : SL(2, ℤ)) :
    ContinuousOn (deriv (slashC g σ)) {z : ℂ | 0 < z.im} :=
  ((differentiableOn_slashC g σ).analyticOnNhd isOpen_upperHalfPlaneSet).deriv.continuousOn

/-- `Φh'` is continuous on the upper half plane. -/
theorem continuousOn_Φh' {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k g : CuspForm Γ 2}
    {U : ℍ → ℂ} (hU : ModularCurve.HasEquivariantPrimitiveOf Γ k U) (σ : SL(2, ℤ)) :
    ContinuousOn (Φh' U k g σ) {z : ℂ | 0 < z.im} := by
  have h1 : ContinuousOn (V U σ) {z : ℂ | 0 < z.im} := continuousOn_V k hU.1 σ
  have ha : ContinuousOn (fun z => V U σ z * deriv (slashC g σ) z + slashC g σ z * slashC k σ z)
      {z : ℂ | 0 < z.im} :=
    (h1.mul (continuousOn_deriv_slashC g σ)).add
      ((continuousOn_slashC g σ).mul (continuousOn_slashC k σ))
  have hp := ha.prodMk (continuousOn_const (c := (0 : ℂ)))
  have e : Φh' U k g σ = (fun p : ℂ × ℂ => D p.1 p.2) ∘ fun z =>
      (V U σ z * deriv (slashC g σ) z + slashC g σ z * slashC k σ z, (0 : ℂ)) := rfl
  rw [e]
  exact continuous_D.comp_continuousOn hp

/-- `Φh` and `Φh'` satisfy exponential decay bounds on the box `Ubox`. -/
theorem Φh_bounds {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (k g : CuspForm Γ 2) {U : ℍ → ℂ}
    (hU : ModularCurve.HasEquivariantPrimitiveOf Γ k U) (σ : SL(2, ℤ)) :
    ∃ δ > 0,
      (∃ C : ℝ, ∀ z ∈ Ubox, ‖Φh U g σ z‖ ≤ C * Real.exp (-δ * z.im)) ∧
      (∃ C : ℝ, ∀ z ∈ Ubox, ‖Φh' U k g σ z‖ ≤ C * Real.exp (-δ * z.im)) := by
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨c₁, hc₁, C₁, hC₁0, hC₁⟩ := slashC_decay g σ h2
  obtain ⟨c₂, hc₂, C₂, hC₂0, hC₂⟩ := deriv_slashC_decay g σ h2
  obtain ⟨c₃, hc₃, C₃, hC₃0, hC₃⟩ := slashC_decay k σ h2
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
    rw [Φh, norm_mul, mul_assoc]
    exact mul_le_mul hV (hG z hzi) (norm_nonneg _) ((norm_nonneg _).trans hV)
  · have hzi : 1 / 2 ≤ z.im := hz.1.le
    have hV := hCV z hzi hz.2.le
    have hCV0 : 0 ≤ CV := (norm_nonneg _).trans hV
    refine (norm_D_le _ _).trans ?_
    rw [norm_zero, add_zero, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, mul_assoc]
      exact mul_le_mul hV (hG' z hzi) (norm_nonneg _) hCV0
    · rw [norm_mul]
      calc ‖slashC g σ z‖ * ‖slashC k σ z‖
          ≤ C₁ * (C₃ * Real.exp (-δ * z.im)) := by
            refine mul_le_mul ((hG z hzi).trans ?_) (hK z hzi) (norm_nonneg _) hC₁0
            have he : Real.exp (-δ * z.im) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              have : 0 < δ := lt_min hc₁ (lt_min hc₂ hc₃)
              nlinarith
            nlinarith
        _ = C₁ * C₃ * Real.exp (-δ * z.im) := by ring

/-- The holomorphic area identity: Green's theorem on `𝒟` for `Φh`. -/
theorem tile_identity {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (k g : CuspForm Γ 2) {U : ℍ → ℂ}
    (hU : ModularCurve.HasEquivariantPrimitiveOf Γ k U) (σ : SL(2, ℤ)) :
    Complex.I • (∫ y in Set.Ioi (Real.sqrt 3 / 2), Φh U g σ (1 / 2 + y * Complex.I)) -
        Complex.I • (∫ y in Set.Ioi (Real.sqrt 3 / 2), Φh U g σ (-(1 / 2) + y * Complex.I)) -
        ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
          Φh U g σ (Complex.exp (θ * Complex.I)) * (Complex.I * Complex.exp (θ * Complex.I)) = 0 := by
  obtain ⟨δ, hδ, hΦ, hΦ'⟩ := Φh_bounds k g hU σ
  have hE := Complex.integral_modularFundamentalDomain_eq_boundary_of_hasFDerivAt (Φh U g σ)
    (Φh' U k g σ) Ubox δ hδ isOpen_Ubox fdC_subset_Ubox
    (fun z hz => hasFDerivAt_Φh hU σ (im_pos_of_mem_Ubox hz))
    ((continuousOn_Φh' hU σ).mono fun z hz => im_pos_of_mem_Ubox hz) hΦ hΦ'
  rw [← hE]
  have h0 : ∀ z : ℂ, Complex.I • Φh' U k g σ z 1 - Φh' U k g σ z Complex.I = 0 := fun z => by
    simp only [Φh']
    rw [I_smul_D_sub, mul_zero]
  simp only [h0, integral_zero]

open Classical in
/-- The period cocycle of the holomorphic twist law: `periodOf` on `Γ`, zero off `Γ`. -/
def cχ (Γ : Subgroup SL(2, ℤ)) (k : CuspForm Γ 2) (γ : SL(2, ℤ)) : ℂ :=
  if h : γ ∈ Γ then ModularCurve.periodOf Γ ⟨γ, h⟩ k else 0

/-- `cχ` at an element of `Γ` is `periodOf`. -/
theorem cχ_coe {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (k : CuspForm Γ 2) (γ : Γ) :
    cχ Γ k γ = ModularCurve.periodOf Γ γ k := by
  classical
  simp [cχ, γ.2]

/-- The slash invariance of `g` at `γ ∈ Γ`. -/
theorem g_smul {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (g : CuspForm Γ 2)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (τ : ℍ) :
    g (γ • τ) = denom (γ : GL (Fin 2) ℝ) τ ^ 2 * g τ := by
  have := SlashInvariantForm.slash_action_eqn_SL'' g hγ τ
  simpa using this

/-- The equivariance of the primitive `U` at `γ ∈ Γ`. -/
theorem U_smul {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (k : CuspForm Γ 2) {U : ℍ → ℂ}
    (hU : ModularCurve.HasEquivariantPrimitiveOf Γ k U) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (τ : ℍ) :
    U (γ • τ) = U τ + ModularCurve.periodOf Γ ⟨γ, hγ⟩ k := by
  have h1 := hU.2.2.1.sub_eq_period ⟨γ, hγ⟩ τ
  have h2 := ModularCurve.periodOf_apply_eq_sub_of_hasEquivariantPrimitiveOf Γ k hU ⟨γ, hγ⟩
  rw [h2]
  change U (γ • τ) - U τ = U (γ • UpperHalfPlane.I) - U UpperHalfPlane.I at h1
  change U (γ • τ) = U τ + (U (γ • UpperHalfPlane.I) - U UpperHalfPlane.I)
  rw [← h1]; ring

/-- The holomorphic twist law for `U * g`. -/
theorem twist_law {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (k g : CuspForm Γ 2) {U : ℍ → ℂ}
    (hU : ModularCurve.HasEquivariantPrimitiveOf Γ k U) (γ : SL(2, ℤ)) (hγ : γ ∈ Γ) (τ : ℍ) :
    U (γ • τ) * g (γ • τ) / denom (γ : GL (Fin 2) ℝ) τ ^ 2 =
      U τ * g τ + cχ Γ k γ * g τ := by
  have hD : denom (γ : GL (Fin 2) ℝ) τ ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  rw [U_smul k hU hγ, g_smul g hγ, cχ, dite_eq_left hγ]
  field_simp

/-- `Φh` in the quotient form of the automorphy factor. -/
theorem Φh_eq {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (g : CuspForm Γ 2) {U : ℍ → ℂ}
    (σ : SL(2, ℤ)) (z : ℂ) :
    Φh U g σ z = U (σ • ofComplex z) * g (σ • ofComplex z) /
      denom (σ : GL (Fin 2) ℝ) (ofComplex z) ^ 2 := by
  rw [Φh, V, slashC, mul_div_assoc]

/-- The two side-pairing identities for `Φh` and `slashC`, with the un-conjugated period
cocycle `cχ`. -/
theorem side_pairing {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (k g : CuspForm Γ 2) {U : ℍ → ℂ}
    (hU : ModularCurve.HasEquivariantPrimitiveOf Γ k U) [Fintype (SL(2, ℤ) ⧸ Γ)] :
    ((∑ q : SL(2, ℤ) ⧸ Γ, ∫ y in Set.Ioi (Real.sqrt 3 / 2),
        Φh U g (Quotient.out q)⁻¹ (1 / 2 + y * Complex.I)) =
      (∑ q : SL(2, ℤ) ⧸ Γ, ∫ y in Set.Ioi (Real.sqrt 3 / 2),
        Φh U g (Quotient.out q)⁻¹ (-(1 / 2) + y * Complex.I)) +
      ∑ q : SL(2, ℤ) ⧸ Γ,
        cχ Γ k ((Quotient.out (ModularGroup.T • q))⁻¹ * ModularGroup.T * Quotient.out q) *
          ∫ y in Set.Ioi (Real.sqrt 3 / 2),
            slashC g (Quotient.out q)⁻¹ (-(1 / 2) + y * Complex.I)) ∧
    2 * (∑ q : SL(2, ℤ) ⧸ Γ, ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
        Φh U g (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
          (Complex.I * Complex.exp (θ * Complex.I))) =
      -∑ q : SL(2, ℤ) ⧸ Γ,
        cχ Γ k ((Quotient.out (ModularGroup.S • q))⁻¹ * ModularGroup.S * Quotient.out q) *
          ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
            slashC g (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
              (Complex.I * Complex.exp (θ * Complex.I)) := by
  refine ModularCurve.gammaFundamentalSet_boundary_sidePairing_of_slash_eq_add
    Γ (fun τ => U τ * g τ) g (cχ Γ k)
    (fun γ hγ τ => twist_law k g hU γ hγ τ) (fun σ z => Φh U g σ z)
    (fun σ z => slashC g σ z) (fun σ z => Φh_eq g σ z)
    (fun σ z => rfl) (Set.Ioi (Real.sqrt 3 / 2)) measurableSet_Ioi
    (Set.Ioi_subset_Ioi (by positivity)) (fun q => ?_) (fun q => ?_) (fun q => ?_) (fun q => ?_)
  · obtain ⟨δ, hδ, ⟨C, hC⟩, -⟩ := Φh_bounds k g hU (Quotient.out q)⁻¹
    have hc : ContinuousOn (Φh U g (Quotient.out q)⁻¹) {z : ℂ | 0 < z.im} :=
      (continuousOn_V k hU.1 _).mul (continuousOn_slashC g _)
    exact integrableOn_ray hc hδ hC
  · obtain ⟨c, hc, C, -, hC⟩ := slashC_decay g (Quotient.out q)⁻¹ (by norm_num : (0 : ℝ) < 1 / 2)
    exact integrableOn_ray (continuousOn_slashC g _) hc fun z hz => hC z hz.1.le
  · exact intervalIntegrable_arc ((continuousOn_V k hU.1 _).mul (continuousOn_slashC g _))
  · exact intervalIntegrable_arc (continuousOn_slashC g _)

/-- **The holomorphic Riemann bilinear relation.** For a finite-index `Γ` containing `-1`, the
`T`- and `S`-period sums of `k` against the edge integrals of the slash of `g` vanish. -/
theorem sum_periodOf_mul_edgeIntegral_eq_zero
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
    Complex.I * ∑ q : SL(2, ℤ) ⧸ Γ,
          ModularCurve.periodOf Γ (γT q) k *
            (∫ y in Set.Ioi (Real.sqrt 3 / 2), G q (-(1 / 2) + y * Complex.I)) +
        1 / 2 * ∑ q : SL(2, ℤ) ⧸ Γ,
          ModularCurve.periodOf Γ (γS q) k *
            (∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
              G q (Complex.exp (θ * Complex.I)) * (Complex.I * Complex.exp (θ * Complex.I))) = 0 := by
  have _ : (-1 : SL(2, ℤ)) ∈ Γ := hneg
  obtain ⟨U, hU⟩ := ModularCurve.exists_hasEquivariantPrimitiveOf Γ k
  have hG' : G = fun q => slashC g (Quotient.out q)⁻¹ := by
    funext q z; exact hG q z
  subst hG'
  beta_reduce
  have hcT : ∀ q : SL(2, ℤ) ⧸ Γ,
      cχ Γ k ((Quotient.out (ModularGroup.T • q))⁻¹ * ModularGroup.T * Quotient.out q) =
        ModularCurve.periodOf Γ (γT q) k := fun q => by
    rw [← hT q, cχ_coe]
  have hcS : ∀ q : SL(2, ℤ) ⧸ Γ,
      cχ Γ k ((Quotient.out (ModularGroup.S • q))⁻¹ * ModularGroup.S * Quotient.out q) =
        ModularCurve.periodOf Γ (γS q) k := fun q => by
    rw [← hS q, cχ_coe]
  obtain ⟨e2, e3⟩ := side_pairing k g hU
  simp only [hcT, hcS] at e2 e3
  have e1 : ∀ q : SL(2, ℤ) ⧸ Γ,
      Complex.I * (∫ y in Set.Ioi (Real.sqrt 3 / 2),
            Φh U g (Quotient.out q)⁻¹ (1 / 2 + y * Complex.I)) -
          Complex.I * (∫ y in Set.Ioi (Real.sqrt 3 / 2),
            Φh U g (Quotient.out q)⁻¹ (-(1 / 2) + y * Complex.I)) -
          (∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
            Φh U g (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
              (Complex.I * Complex.exp (θ * Complex.I))) = 0 := fun q => by
    have := tile_identity k g hU (Quotient.out q)⁻¹
    simpa only [smul_eq_mul] using this
  have e1s := Finset.sum_congr rfl fun q (_ : q ∈ Finset.univ) => e1 q
  rw [Finset.sum_const_zero, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at e1s
  linear_combination e1s - Complex.I * e2 + (1 / 2 : ℂ) * e3

end ModularCurve

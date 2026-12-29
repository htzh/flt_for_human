/-
  A unitary multiplier at `X_H(M)` with period-plus-Petersson data.

  Let `M ≥ 1`, `H ≤ (ℤ/Mℤ)ˣ`, `D` a complex-place dictionary at `Γ_H(M)`, and `c : ℍ →₀ ℤ`
  a finitely supported integer divisor of degree zero.  Then there are a meromorphic function
  `F : ℍ → ℂ`, a unitary multiplier `χ : Γ_H(M) → ℂ` with nonzero cusp limits, and a cusp
  form `f` at `Γ_H(M)` such that:

  * the orders of `F` match `D.ramification τ · (D.pt_* c)(D.pt τ)`;
  * `χ γ = exp (2πi Re (periodOf Γ_H(M) γ f))`;
  * the period-plus-Petersson functional of `c` and `f` over the fundamental set of
    `Γ_H(M) ⊔ ⟨-1⟩` lies in `periodLatticeOf Γ_H(M)`.

  The construction is the pin's: a residue differential `ω` from the third-kind residue
  theorem (`ResidueAssembly`, row `445`) produces a meromorphic `F₀` with multiplier `χ₀`
  (`MeromorphicSmulEq`, row `814`); twisting by the exponential of an equivariant primitive
  of a cusp form realizing the real periods of `χ₀` makes the multiplier unitary
  (`exists_unitary`), while leaving the orders unchanged; the Petersson representation
  (`PeterssonPairing`) matches the period functional, and the multiplier formula at `Γ_H(M)`
  (`MultiplierGammaH`, row `242`) identifies `χ`.

  The general multiplier helpers are shared from `CuspFormMultiplier`; `multiplier_ne_zero`
  and the unitary twisting construction are local to this module.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_exists_norm_multiplier_eq_one_and_abelJacobi_add_petersson_mem_periodLatticeOf_gammaH.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_exists_norm_multiplier_eq_one_and_abelJacobi_add_petersson_mem_periodLatticeOf_gammaH.lean

  **Wiring.**

  spec-pin: Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_exists_norm_multiplier_eq_one_and_abelJacobi_add_petersson_mem_periodLatticeOf_gammaH.lean
  spec-pin: P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_exists_norm_multiplier_eq_one_and_abelJacobi_add_petersson_mem_periodLatticeOf_gammaH.lean
-/
module

public import Reserve.ModularConverseAbel.ModularCurve.Period.ResidueAssembly
public import FLTForHuman.ModularCurve.Period.MeromorphicSmulEq
public import Reserve.ModularConverseAbel.ModularCurve.Period.MultiplierGammaH
public import Reserve.ModularConverseAbel.ModularCurve.Period.CuspFormMultiplier
public import Reserve.HeckeRefactor.PeterssonPeriodPairing
public import FLTForHuman.ModularForms.EichlerShimura.ExistsEquivariantPrimitive
public import Reserve.ModularCurve.Analytic.PeterssonPairing
public import Mathlib.Analysis.Meromorphic.Order

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open UpperHalfPlane MeasureTheory Filter Topology
open ModularCurve.KbMultiplierExpOf ModularCurve.Period
open scoped MatrixGroups Topology

namespace ModularCurve
namespace AbelReciprocityThirdKindH

section Multiplier

variable {Γ : Subgroup SL(2, ℤ)} {F : ℍ → ℂ} {χ : Γ → ℂ}

private theorem multiplier_ne_zero
    (hχ : ∀ (γ : Γ) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) = χ γ * F τ)
    {τ₀ : ℍ} (h0 : F τ₀ ≠ 0) (γ : Γ) : χ γ ≠ 0 := by
  have h : χ γ * χ γ⁻¹ = 1 := by
    rw [← multiplier_mul hχ h0, mul_inv_cancel, multiplier_one hχ h0]
  exact left_ne_zero_of_mul_eq_one h

end Multiplier

section Unitary

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]

/-- Twisting by the exponential of an equivariant primitive of a cusp form makes the
multiplier unitary without changing the divisor data; the twisting cusp form and the
multiplier relation are exposed for the multiplier-killing consumer. -/
theorem exists_unitary_with_cuspForm (hΓ : CongruenceSubgroup.IsCongruenceSubgroup Γ) (m : ℍ → ℤ) (F : ℍ → ℂ) (χ : Γ → ℂ)
    (hF : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ))
    (hχ : ∀ (γ : Γ) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) = χ γ * F τ)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L))
    (hord : ∀ τ : ℍ, meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) =
      (m τ : WithTop ℤ)) :
    ∃ (F₁ : ℍ → ℂ) (χ₁ : Γ → ℂ) (f₁ : CuspForm Γ 2),
      (∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F₁ (ofComplex z)) (τ : ℂ)) ∧
      (∀ (γ : Γ) (τ : ℍ), F₁ ((γ : SL(2, ℤ)) • τ) = χ₁ γ * F₁ τ) ∧
      (∀ γ : Γ, ‖χ₁ γ‖ = 1) ∧
      (∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
        Filter.Tendsto (fun τ : ℍ => F₁ (σ • τ)) atImInfty (𝓝 L)) ∧
      (∀ τ : ℍ, meromorphicOrderAt (fun z : ℂ => F₁ (ofComplex z)) (τ : ℂ) =
        (m τ : WithTop ℤ)) ∧
      (∀ γ : Γ, χ₁ γ = χ γ * Complex.exp (-ModularCurve.periodOf Γ γ f₁)) := by
  classical

  obtain ⟨τ₀, hτ₀⟩ := exists_apply_ne_zero hcusp
  have hone : χ 1 = 1 := multiplier_one hχ hτ₀
  have hmul : ∀ γ δ : Γ, χ (γ * δ) = χ γ * χ δ := multiplier_mul hχ hτ₀
  have hne : ∀ γ : Γ, χ γ ≠ 0 := multiplier_ne_zero hχ hτ₀
  have hpar : ∀ γ : Γ, ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 = 4 → χ γ = 1 :=
    multiplier_eq_one_of_trace_sq hχ hcusp

  let φ : Additive Γ →+ ℝ :=
    { toFun := fun x => Real.log ‖χ (Additive.toMul x)‖
      map_zero' := by
        change Real.log ‖χ 1‖ = 0
        rw [hone, norm_one, Real.log_one]
      map_add' := fun x y => by
        change Real.log ‖χ (Additive.toMul x * Additive.toMul y)‖ = _
        rw [hmul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (hne _))
          (norm_ne_zero_iff.mpr (hne _))] }
  have hφ : ∀ γ : Γ, φ (Additive.ofMul γ) = Real.log ‖χ γ‖ := fun γ => rfl
  have hφpar : IsParabolicHom Γ φ := fun γ hγ => by
    rw [hφ, hpar γ hγ, norm_one, Real.log_one]

  obtain ⟨f₁, hf₁⟩ := ModularCurve.exists_cuspForm_re_period_eq Γ hΓ φ hφpar

  obtain ⟨Φ, hΦ⟩ := ModularCurve.exists_hasEquivariantPrimitiveOf Γ f₁
  have hΦper : ∀ (γ : Γ) (τ : ℍ),
      Φ ((γ : SL(2, ℤ)) • τ) = Φ τ + ModularCurve.periodOf Γ γ f₁ := by
    intro γ τ
    rw [ModularCurve.periodOf_apply_eq_sub_of_hasEquivariantPrimitiveOf Γ f₁ hΦ γ]
    have h := hΦ.2.2.1.sub_eq_period γ τ
    have h' : hΦ.2.2.1.period γ = Φ ((γ : SL(2, ℤ)) • UpperHalfPlane.I) - Φ UpperHalfPlane.I :=
      rfl
    rw [h'] at h
    linear_combination h

  have hG : ∀ τ : ℍ, AnalyticAt ℂ (fun z : ℂ => Complex.exp (-Φ (ofComplex z))) (τ : ℂ) := by
    intro τ
    have hdiff : DifferentiableOn ℂ (Φ ∘ ofComplex) {z : ℂ | 0 < z.im} := by
      intro z hz
      exact (hΦ.1 ⟨z, hz⟩).differentiableAt.differentiableWithinAt
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have han : AnalyticAt ℂ (Φ ∘ ofComplex) (τ : ℂ) :=
      hdiff.analyticAt (hopen.mem_nhds τ.im_pos)
    exact han.neg.cexp'

  obtain ⟨F₁, hF₁def⟩ : ∃ F₁ : ℍ → ℂ, F₁ = fun τ => F τ * Complex.exp (-Φ τ) := ⟨_, rfl⟩
  obtain ⟨χ₁, hχ₁def⟩ :
      ∃ χ₁ : Γ → ℂ, χ₁ = fun γ => χ γ * Complex.exp (-ModularCurve.periodOf Γ γ f₁) := ⟨_, rfl⟩
  have hprod : (fun z : ℂ => F₁ (ofComplex z)) =
      (fun z : ℂ => F (ofComplex z)) * fun z : ℂ => Complex.exp (-Φ (ofComplex z)) := by
    rw [hF₁def]; rfl
  have hF₁ : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F₁ (ofComplex z)) (τ : ℂ) := fun τ => by
    rw [hprod]
    exact (hF τ).mul (hG τ).meromorphicAt
  have hord₁ : ∀ τ : ℍ, meromorphicOrderAt (fun z : ℂ => F₁ (ofComplex z)) (τ : ℂ) =
      (m τ : WithTop ℤ) := by
    intro τ
    have h0 : analyticOrderAt (fun z : ℂ => Complex.exp (-Φ (ofComplex z))) (τ : ℂ) = 0 :=
      (hG τ).analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero _)
    rw [hprod, meromorphicOrderAt_mul (hF τ) (hG τ).meromorphicAt, hord τ,
      (hG τ).meromorphicOrderAt_eq, h0, ENat.map_zero, Nat.cast_zero, WithTop.coe_zero,
      add_zero]
  have hχ₁ : ∀ (γ : Γ) (τ : ℍ), F₁ ((γ : SL(2, ℤ)) • τ) = χ₁ γ * F₁ τ := by
    intro γ τ
    rw [hF₁def, hχ₁def]
    dsimp only
    rw [hχ γ τ, hΦper γ τ, neg_add, Complex.exp_add]
    ring
  have hunit₁ : ∀ γ : Γ, ‖χ₁ γ‖ = 1 := by
    intro γ
    rw [hχ₁def]
    dsimp only
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, hf₁ γ, hφ, Real.exp_neg,
      Real.exp_log (norm_pos_iff.mpr (hne γ)), mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hne γ))]
  have hcusp₁ : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Tendsto (fun τ : ℍ => F₁ (σ • τ)) atImInfty (𝓝 L) := by
    intro σ
    obtain ⟨L, hL0, hL⟩ := hcusp σ
    obtain ⟨L', hL'⟩ := hΦ.2.2.2 σ
    refine ⟨L * Complex.exp (-L'), mul_ne_zero hL0 (Complex.exp_ne_zero _), ?_⟩
    rw [hF₁def]
    exact hL.mul hL'.neg.cexp
  refine ⟨F₁, χ₁, f₁, hF₁, hχ₁, hunit₁, hcusp₁, hord₁, fun γ => ?_⟩
  rw [hχ₁def]

/-- Twisting by the exponential of an equivariant primitive of a cusp form makes the
multiplier unitary without changing the divisor data. -/
theorem exists_unitary (hΓ : CongruenceSubgroup.IsCongruenceSubgroup Γ) (m : ℍ → ℤ) (F : ℍ → ℂ) (χ : Γ → ℂ)
    (hF : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ))
    (hχ : ∀ (γ : Γ) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) = χ γ * F τ)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L))
    (hord : ∀ τ : ℍ, meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) =
      (m τ : WithTop ℤ)) :
    ∃ (F₁ : ℍ → ℂ) (χ₁ : Γ → ℂ),
      (∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F₁ (ofComplex z)) (τ : ℂ)) ∧
      (∀ (γ : Γ) (τ : ℍ), F₁ ((γ : SL(2, ℤ)) • τ) = χ₁ γ * F₁ τ) ∧
      (∀ γ : Γ, ‖χ₁ γ‖ = 1) ∧
      (∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
        Filter.Tendsto (fun τ : ℍ => F₁ (σ • τ)) atImInfty (𝓝 L)) ∧
      (∀ τ : ℍ, meromorphicOrderAt (fun z : ℂ => F₁ (ofComplex z)) (τ : ℂ) =
        (m τ : WithTop ℤ)) := by
  obtain ⟨F₁, χ₁, -, hF₁, hχ₁, hunit₁, hcusp₁, hord₁, -⟩ :=
    exists_unitary_with_cuspForm Γ hΓ m F χ hF hχ hcusp hord
  exact ⟨F₁, χ₁, hF₁, hχ₁, hunit₁, hcusp₁, hord₁⟩

end Unitary

section Main

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

local notation "Γ" => CohCarrier.GammaH M H

private theorem main
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (ModularCurve.xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ)
    (hdeg : AlgebraicCurve.Divisor.degree (Finsupp.mapDomain D.pt c) = 0) :
    ∃ (F : ℍ → ℂ) (χ : CohCarrier.GammaH M H → ℂ) (f : CuspForm (CohCarrier.GammaH M H) 2),
      (∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ)) ∧
      (∀ (γ : CohCarrier.GammaH M H) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) = χ γ * F τ) ∧
      (∀ γ : CohCarrier.GammaH M H, ‖χ γ‖ = 1) ∧
      (∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
        Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L)) ∧
      (∀ τ : ℍ, meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) =
        (((D.ramification τ : ℤ) * Finsupp.mapDomain D.pt c (D.pt τ) : ℤ) : WithTop ℤ)) ∧
      (∀ γ : CohCarrier.GammaH M H,
        χ γ = Complex.exp (2 * Real.pi * Complex.I * ((ModularCurve.periodOf (CohCarrier.GammaH M H) γ f).re : ℂ))) ∧
      ∃ Λ ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H), ∀ g : CuspForm (CohCarrier.GammaH M H) 2,
        (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) g +
          Complex.I * (∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet
            (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))), UpperHalfPlane.petersson 2 ⇑f ⇑g τ) = Λ g := by
  classical

  obtain ⟨ω, hωΓ, hωcusp, hωres⟩ :=
    ModularCurve.ComplexPlaceDictionaryOf.exists_slashInvariant_residue_eq_of_degree_eq_zero_gammaH M H D c hdeg

  obtain ⟨F₀, χ₀, hF₀, hχ₀, hcusp₀, hord₀⟩ :=
    ModularCurve.exists_meromorphic_smul_eq_mul_of_slashInvariant_residue
      Γ
      (fun τ => (D.ramification τ : ℤ) * Finsupp.mapDomain D.pt c (D.pt τ)) ω hωΓ hωcusp hωres

  have : (Γ).FiniteIndex := Subgroup.finiteIndex_of_le (CohCarrier.Gamma1_le_GammaH M H)
  have hΓc : CongruenceSubgroup.IsCongruenceSubgroup Γ :=
    CongruenceSubgroup.isCongruenceSubgroup_trans _ _ (CohCarrier.Gamma1_le_GammaH M H)
      (CongruenceSubgroup.Gamma1_is_congruence M)
  obtain ⟨F, χ, hF, hχ, hunit, hcusp, hord⟩ := exists_unitary Γ hΓc _ F₀ χ₀ hF₀ hχ₀ hcusp₀ hord₀

  obtain ⟨f, hf⟩ := ModularCurve.exists_cuspForm_petersson_eq_gammaH M H
    (-(c.sum fun τ n => n • ModularCurve.periodAlongOf Γ UpperHalfPlane.I τ))
  have hf0 : ∀ g : CuspForm (CohCarrier.GammaH M H) 2,
      (c.sum fun τ n => n • ModularCurve.periodAlongOf Γ UpperHalfPlane.I τ) g +
        Complex.I * (∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet
          (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))),
            UpperHalfPlane.petersson 2 ⇑f ⇑g τ) = 0 := by
    intro g
    rw [hf g, LinearMap.neg_apply, add_neg_cancel]

  have hrec :=
    ModularCurve.ComplexPlaceDictionaryOf.multiplier_eq_exp_of_abelJacobi_add_petersson_eq_zero_gammaH
      M H D c hdeg F χ f hF hχ hunit hcusp hord hf0
  refine ⟨F, χ, f, hF, hχ, hunit, hcusp, hord, hrec, 0, Submodule.zero_mem _, fun g => ?_⟩
  rw [hf0 g, LinearMap.zero_apply]

end Main

end AbelReciprocityThirdKindH
end ModularCurve

open scoped MatrixGroups Topology in
open UpperHalfPlane MeasureTheory ModularCurve.AbelReciprocityThirdKindH in
theorem ModularCurve.ComplexPlaceDictionaryOf.exists_norm_multiplier_eq_one_and_abelJacobi_add_petersson_mem_periodLatticeOf_gammaH
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (ModularCurve.xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ)
    (hdeg : AlgebraicCurve.Divisor.degree (Finsupp.mapDomain D.pt c) = 0) :
    ∃ (F : ℍ → ℂ) (χ : CohCarrier.GammaH M H → ℂ) (f : CuspForm (CohCarrier.GammaH M H) 2),
      (∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ)) ∧
      (∀ (γ : CohCarrier.GammaH M H) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) = χ γ * F τ) ∧
      (∀ γ : CohCarrier.GammaH M H, ‖χ γ‖ = 1) ∧
      (∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
        Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L)) ∧
      (∀ τ : ℍ, meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) =
        (((D.ramification τ : ℤ) * Finsupp.mapDomain D.pt c (D.pt τ) : ℤ) : WithTop ℤ)) ∧
      (∀ γ : CohCarrier.GammaH M H,
        χ γ = Complex.exp (2 * Real.pi * Complex.I * ((ModularCurve.periodOf (CohCarrier.GammaH M H) γ f).re : ℂ))) ∧
      ∃ Λ ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H), ∀ g : CuspForm (CohCarrier.GammaH M H) 2,
        (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) g +
          Complex.I * (∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet
            (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))), UpperHalfPlane.petersson 2 ⇑f ⇑g τ) = Λ g :=
  main D c hdeg

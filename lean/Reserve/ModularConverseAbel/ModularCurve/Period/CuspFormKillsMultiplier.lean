/-
  Killing a multiplier by a cusp form.

  Let `M ≥ 1`, `H ≤ (ℤ/Mℤ)ˣ`, `D` a complex-place dictionary at `Γ_H(M)`, and `c : ℍ →₀ ℤ` a
  finitely supported integer divisor of degree zero whose period sum lies in
  `periodLatticeOf Γ_H(M)`.  For a meromorphic function `F : ℍ → ℂ` with multiplier
  `χ : Γ_H(M) → ℂ`, nonzero cusp limits and orders matching
  `D.ramification τ · (D.pt_* c)(D.pt τ)`, there is a weight-two cusp form `f` such that
  `χ γ · exp (periodOf Γ_H(M) γ f) = 1` for every `γ ∈ Γ_H(M)`.

  The proof is the pin's: twisting `F` by the exponential of an equivariant primitive of a
  cusp form realizing the real periods of `χ` (the unitary twist
  `exists_unitary_with_cuspForm` of `NormMultiplierPetersson`, row `548`) produces a unitary
  multiplier `χ₁`, which is trivial by the multiplier criterion `MultiplierCriterion` (row
  `281`); the twisting relation then gives the claimed cusp form.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_exists_cuspForm_mul_exp_periodOf_eq_one_of_abelJacobi_mem_periodLatticeOf_gammaH.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_exists_cuspForm_mul_exp_periodOf_eq_one_of_abelJacobi_mem_periodLatticeOf_gammaH.lean

  **Wiring.**

  spec-pin: Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_exists_cuspForm_mul_exp_periodOf_eq_one_of_abelJacobi_mem_periodLatticeOf_gammaH.lean
  spec-pin: P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_exists_cuspForm_mul_exp_periodOf_eq_one_of_abelJacobi_mem_periodLatticeOf_gammaH.lean
-/
module

public import Reserve.ModularConverseAbel.ModularCurve.Period.MultiplierCriterion
public import Reserve.ModularConverseAbel.ModularCurve.Period.NormMultiplierPetersson

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open UpperHalfPlane MeasureTheory Filter Topology
open scoped MatrixGroups Topology

open ModularCurve.ComplexPlaceDictionaryOf in
theorem ModularCurve.ComplexPlaceDictionaryOf.exists_cuspForm_mul_exp_periodOf_eq_one_of_abelJacobi_mem_periodLatticeOf_gammaH
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (ModularCurve.xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ)
    (hdeg : AlgebraicCurve.Divisor.degree (Finsupp.mapDomain D.pt c) = 0)
    (hΛ : (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) ∈
      ModularCurve.periodLatticeOf (CohCarrier.GammaH M H))
    (F : UpperHalfPlane → ℂ) (χ : CohCarrier.GammaH M H → ℂ)
    (hF : ∀ τ : UpperHalfPlane, MeromorphicAt (fun z : ℂ => F (UpperHalfPlane.ofComplex z)) (τ : ℂ))
    (hχ : ∀ (γ : CohCarrier.GammaH M H) (τ : UpperHalfPlane), F ((γ : SL(2, ℤ)) • τ) = χ γ * F τ)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun τ : UpperHalfPlane => F (σ • τ)) UpperHalfPlane.atImInfty (𝓝 L))
    (hord : ∀ τ : UpperHalfPlane, meromorphicOrderAt (fun z : ℂ => F (UpperHalfPlane.ofComplex z)) (τ : ℂ) =
      (((D.ramification τ : ℤ) * Finsupp.mapDomain D.pt c (D.pt τ) : ℤ) : WithTop ℤ)) :
    ∃ f : CuspForm (CohCarrier.GammaH M H) 2,
      ∀ γ : CohCarrier.GammaH M H,
        χ γ * Complex.exp (ModularCurve.periodOf (CohCarrier.GammaH M H) γ f) = 1 := by
  classical
  have : (CohCarrier.GammaH M H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (CohCarrier.Gamma1_le_GammaH M H)
  have hΓc : CongruenceSubgroup.IsCongruenceSubgroup (CohCarrier.GammaH M H) :=
    CongruenceSubgroup.isCongruenceSubgroup_trans _ _ (CohCarrier.Gamma1_le_GammaH M H)
      (CongruenceSubgroup.Gamma1_is_congruence M)

  obtain ⟨F₁, χ₁, f₁, hF₁, hχ₁, hunit₁, hcusp₁, hord₁, hrel⟩ :=
    ModularCurve.AbelReciprocityThirdKindH.exists_unitary_with_cuspForm (CohCarrier.GammaH M H) hΓc
      (fun τ => (D.ramification τ : ℤ) * Finsupp.mapDomain D.pt c (D.pt τ))
      F χ hF hχ hcusp hord

  have key : ∀ γ : CohCarrier.GammaH M H, χ₁ γ = 1 := fun γ =>
    ModularCurve.ComplexPlaceDictionaryOf.multiplier_eq_one_of_norm_eq_one_of_abelJacobi_mem_periodLatticeOf_gammaH
      M H D c hdeg hΛ F₁ χ₁ hF₁ hχ₁ hunit₁ hcusp₁ hord₁ γ

  refine ⟨-f₁, fun γ => ?_⟩
  rw [map_neg]
  have h := key γ
  rw [hrel γ] at h
  exact h

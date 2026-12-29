/-
  The multiplier at `X_H(M)` is the exponential of the real period of a cusp form.

  Let `M ≥ 1`, `H ≤ (ℤ/Mℤ)ˣ`, `D` a complex-place dictionary at `Γ_H(M)`, `c : ℍ →₀ ℤ`
  a finitely supported integer divisor, and `F : ℍ → ℂ` meromorphic with a unitary
  multiplier `χ` under `Γ_H(M)` and nonzero cusp limits.  Assume the order hypothesis
  `ord_τ F = D.ramification τ · (D.pt_* c)(D.pt τ)`, and that for every weight-two cusp
  form `g` at `Γ_H(M)` the period sum of `c` plus `I` times the Petersson integral against
  `f` over the fundamental set of `Γ_H(M) ⊔ ⟨-1⟩` vanishes.  Then
  `χ γ = exp (2πi Re (periodOf Γ_H(M) γ f))` for all `γ ∈ Γ_H(M)`.

  The proof is the pin's: enlarge `Γ_H(M)` to `Gpm M H = Γ_H(M) ⊔ ⟨-1⟩`, transfer `χ` to
  a unitary multiplier `χ'` on `Gpm M H` using `-1`-invariance of the action, and transport
  the cusp form, the periods and the Petersson integral across the linear equivalence
  `exists_linearEquiv_cuspForm_sup_zpowers_neg_one_dualMap_periodOf` (`PeriodLatticeNegOne`,
  row `194`).  The translated period-plus-Petersson functional vanishes identically, its
  membership in the period lattice is trivial (`Λ = 0`), and the order law on `Gpm M H`
  comes from `two_mul_ramification_eq_card_stabilizer_gammaH` (`RamificationGammaH`) and
  `pt_eq_pt_iff_gammaH` (`ComplexPlaceDictionaryOrbit`).  The general-multiplier theorem
  `MultiplierExpPeriod` (row `121`) then gives the multiplier formula on `Gpm M H`, hence
  on `Γ_H(M)`.

  The two pin helpers `Gpm` and `mapDomain_apply_eq_sum` are private here (the
  `-1`-enlargement membership lemma is the tree's public
  `Matrix.SpecialLinearGroup.mem_sup_zpowers_neg_one_iff`), so the checker diffs only the
  headline.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_multiplier_eq_exp_of_abelJacobi_add_petersson_eq_zero_gammaH.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_multiplier_eq_exp_of_abelJacobi_add_petersson_eq_zero_gammaH.lean

  **Wiring.**

  spec-pin: Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_multiplier_eq_exp_of_abelJacobi_add_petersson_eq_zero_gammaH.lean
  spec-pin: P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_multiplier_eq_exp_of_abelJacobi_add_petersson_eq_zero_gammaH.lean
-/
module

public import Reserve.ModularConverseAbel.ModularCurve.Period.MultiplierExpPeriod
public import Reserve.ModularConverseAbel.ModularCurve.Period.PeriodLatticeNegOne
public import FLTForHuman.ModularCurve.ComplexPlaceDictionaryOf
public import FLTForHuman.ModularCurve.ComplexPlaceDictionaryOrbit
public import FLTForHuman.ModularCurve.RamificationGammaH
public import FLTForHuman.ModularCurve.XH.FunctionField
public import FLTForHuman.Modular.Algebra.GammaH
public import FLTForHuman.LinearAlgebra.Matrix.SpecialLinearGroupSign

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open UpperHalfPlane MeasureTheory
open scoped MatrixGroups Topology

namespace ModularCurve
namespace ComplexPlaceDictionaryOf

open Classical

private abbrev Gpm (M : ℕ) (H : Subgroup (ZMod M)ˣ) : Subgroup SL(2, ℤ) :=
  CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))

private theorem mapDomain_apply_eq_sum {α β M : Type*} [AddCommMonoid M] [DecidableEq β]
    (p : α → β) (c : α →₀ M) (b : β) :
    Finsupp.mapDomain p c b = c.sum (fun a m => if p a = b then m else 0) := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  refine Finsupp.sum_congr ?_
  intro a _
  rw [Finsupp.single_apply]

end ComplexPlaceDictionaryOf
end ModularCurve

open ModularCurve.ComplexPlaceDictionaryOf in
theorem ModularCurve.ComplexPlaceDictionaryOf.multiplier_eq_exp_of_abelJacobi_add_petersson_eq_zero_gammaH
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (ModularCurve.xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ)
    (hdeg : AlgebraicCurve.Divisor.degree (Finsupp.mapDomain D.pt c) = 0)
    (F : ℍ → ℂ) (χ : CohCarrier.GammaH M H → ℂ)
    (f : CuspForm (CohCarrier.GammaH M H) 2)
    (hF : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ))
    (hχ : ∀ (γ : CohCarrier.GammaH M H) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) = χ γ * F τ)
    (hunit : ∀ γ : CohCarrier.GammaH M H, ‖χ γ‖ = 1)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L))
    (hord : ∀ τ : ℍ, meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) =
      (((D.ramification τ : ℤ) * Finsupp.mapDomain D.pt c (D.pt τ) : ℤ) : WithTop ℤ))
    (hf : ∀ g : CuspForm (CohCarrier.GammaH M H) 2,
      (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) g +
        Complex.I * (∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet
          (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))), UpperHalfPlane.petersson 2 ⇑f ⇑g τ) = 0) :
    ∀ γ : CohCarrier.GammaH M H,
      χ γ = Complex.exp (2 * Real.pi * Complex.I * ((ModularCurve.periodOf (CohCarrier.GammaH M H) γ f).re : ℂ)) := by
  classical
  have hfi : (CohCarrier.GammaH M H).FiniteIndex :=
    (CongruenceSubgroup.isCongruenceSubgroup_trans _ _ (CohCarrier.Gamma1_le_GammaH M H)
      (CongruenceSubgroup.Gamma1_is_congruence M)).finiteIndex
  have : (Gpm M H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (K := (Gpm M H)) (H := (CohCarrier.GammaH M H)) le_sup_left
  have hneg : (-1 : SL(2, ℤ)) ∈ (Gpm M H) := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  have hcong : CongruenceSubgroup.IsCongruenceSubgroup (Gpm M H) :=
    CongruenceSubgroup.isCongruenceSubgroup_trans _ _
      ((CohCarrier.Gamma1_le_GammaH M H).trans le_sup_left)
      (CongruenceSubgroup.Gamma1_is_congruence M)

  obtain ⟨e, he₁, he₂, he₃, he₄, he₅, he₆⟩ :=
    ModularCurve.exists_linearEquiv_cuspForm_sup_zpowers_neg_one_dualMap_periodOf
      (CohCarrier.GammaH M H)

  have hmem : ∀ γ : (Gpm M H),
      ((γ : SL(2, ℤ)) ∈ (CohCarrier.GammaH M H)) ∨ (-(γ : SL(2, ℤ)) ∈ (CohCarrier.GammaH M H)) :=
    fun γ => (Matrix.SpecialLinearGroup.mem_sup_zpowers_neg_one_iff (CohCarrier.GammaH M H) γ).mp γ.2
  let χ' : (Gpm M H) → ℂ := fun γ =>
    if h : (γ : SL(2, ℤ)) ∈ (CohCarrier.GammaH M H) then χ ⟨γ, h⟩
    else χ ⟨-(γ : SL(2, ℤ)), (hmem γ).resolve_left h⟩
  have hχ' : ∀ (γ : (Gpm M H)) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) = χ' γ * F τ := by
    intro γ τ
    by_cases h : (γ : SL(2, ℤ)) ∈ (CohCarrier.GammaH M H)
    · simp only [χ', dite_eq_left h]
      exact hχ ⟨γ, h⟩ τ
    · simp only [χ', dite_eq_right h]
      have h2 : (γ : SL(2, ℤ)) • τ = (-(γ : SL(2, ℤ))) • τ := by
        rw [ModularGroup.SL_neg_smul]
      rw [h2]
      exact hχ ⟨-(γ : SL(2, ℤ)), (hmem γ).resolve_left h⟩ τ
  have hunit' : ∀ γ : (Gpm M H), ‖χ' γ‖ = 1 := by
    intro γ
    by_cases h : (γ : SL(2, ℤ)) ∈ (CohCarrier.GammaH M H)
    · simp only [χ', dite_eq_left h]; exact hunit _
    · simp only [χ', dite_eq_right h]; exact hunit _

  set f' : CuspForm (Gpm M H) 2 := e.symm f with hf'
  have hcoe : (⇑f' : ℍ → ℂ) = ⇑f := funext fun τ => he₂ f τ

  have horb : ∀ τ' τ : ℍ,
      (∃ γ ∈ (CohCarrier.GammaH M H), γ • τ' = τ) ↔
        ∃ γ : (Gpm M H), (γ : SL(2, ℤ)) • τ' = τ := by
    intro τ' τ
    constructor
    · rintro ⟨γ, hγ, h⟩
      exact ⟨⟨γ, Subgroup.mem_sup_left hγ⟩, h⟩
    · rintro ⟨γ, h⟩
      rcases hmem γ with h1 | h1
      · exact ⟨γ, h1, h⟩
      · refine ⟨-(γ : SL(2, ℤ)), h1, ?_⟩
        rw [ModularGroup.SL_neg_smul]; exact h

  have hord' : ∀ τ : ℍ, ∃ n : ℤ,
      meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) = (n : WithTop ℤ) ∧
        2 * n = (Nat.card (MulAction.stabilizer (Gpm M H) τ) : ℤ) *
          c.sum (fun τ' m => if ∃ γ : (Gpm M H), (γ : SL(2, ℤ)) • τ' = τ then m else 0) := by
    intro τ
    refine ⟨(D.ramification τ : ℤ) * Finsupp.mapDomain D.pt c (D.pt τ), hord τ, ?_⟩
    have hram : (2 : ℤ) * (D.ramification τ : ℤ) =
        (Nat.card (MulAction.stabilizer (Gpm M H) τ) : ℤ) := by
      exact_mod_cast ModularCurve.ComplexPlaceDictionaryOf.two_mul_ramification_eq_card_stabilizer_gammaH
        M H D τ
    have hfib : Finsupp.mapDomain D.pt c (D.pt τ) =
        c.sum (fun τ' m => if ∃ γ : (Gpm M H), (γ : SL(2, ℤ)) • τ' = τ then m else 0) := by
      rw [mapDomain_apply_eq_sum]
      refine Finsupp.sum_congr ?_
      intro τ' _
      have hiff : D.pt τ' = D.pt τ ↔ ∃ γ : (Gpm M H), (γ : SL(2, ℤ)) • τ' = τ :=
        (ModularCurve.ComplexPlaceDictionaryOf.pt_eq_pt_iff_gammaH M H D τ' τ).trans (horb τ' τ)
      by_cases h : ∃ γ : (Gpm M H), (γ : SL(2, ℤ)) • τ' = τ
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
    rw [hfib, ← mul_assoc, hram]

  have hf'' : ∃ Λ ∈ ModularCurve.periodLatticeOf (Gpm M H), ∀ g : CuspForm (Gpm M H) 2,
      (c.sum fun τ n => n • ModularCurve.periodAlongOf (Gpm M H) UpperHalfPlane.I τ) g +
        Complex.I * (∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet (Gpm M H),
          UpperHalfPlane.petersson 2 ⇑f' ⇑g τ) = Λ g := by
    refine ⟨0, Submodule.zero_mem _, fun g => ?_⟩
    have h1 : (c.sum fun τ n => n • ModularCurve.periodAlongOf (Gpm M H) UpperHalfPlane.I τ) g =
        (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) (e g) := by
      simp only [Finsupp.sum, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← he₃ UpperHalfPlane.I τ, LinearMap.dualMap_apply]
      rfl
    have h2 : (fun τ => UpperHalfPlane.petersson 2 ⇑f' ⇑g τ) =
        fun τ => UpperHalfPlane.petersson 2 ⇑f ⇑(e g) τ := by
      funext τ
      rw [hcoe]
      have : (⇑(e g) : ℍ → ℂ) = ⇑g := funext fun τ => he₁ g τ
      rw [this]
    rw [h1, show (∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet (Gpm M H),
          UpperHalfPlane.petersson 2 ⇑f' ⇑g τ)
        = ∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet (Gpm M H),
          UpperHalfPlane.petersson 2 ⇑f ⇑(e g) τ from by
          rw [h2], hf (e g), LinearMap.zero_apply]

  have key := ModularCurve.multiplier_eq_exp_of_periodAlongOf_add_petersson_mem_periodLatticeOf
    (Gpm M H) hneg hcong c F χ' f' hF hχ' hunit' hcusp hord' hf''
  intro γ
  have hγ' : ((γ : SL(2, ℤ))) ∈ (Gpm M H) := Subgroup.mem_sup_left γ.2
  have h := key ⟨γ, hγ'⟩
  have hχγ : χ' ⟨γ, hγ'⟩ = χ γ := by
    simp only [χ', dite_eq_left (show ((⟨(γ : SL(2, ℤ)), hγ'⟩ : (Gpm M H)) : SL(2, ℤ)) ∈
      (CohCarrier.GammaH M H) from γ.2)]
  have hper : ModularCurve.periodOf (Gpm M H) ⟨γ, hγ'⟩ f' =
      ModularCurve.periodOf (CohCarrier.GammaH M H) γ f := by
    rw [← he₄ γ, LinearMap.dualMap_apply, hf']
    show ModularCurve.periodOf (CohCarrier.GammaH M H) γ (e (e.symm f)) = _
    rw [LinearEquiv.apply_symm_apply]
  rw [hχγ, hper] at h
  exact h

end

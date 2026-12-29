/-
  The real rank bound for parabolic homomorphisms.

  For a congruence subgroup `Γ ≤ SL(2, ℤ)`, the real vector space of parabolic homomorphisms
  `Γ →+ ℝ` has dimension at most twice the dimension of the weight-two cusp forms `S₂(Γ)`.
  This is the inequality half of the public conjunction
  `ModularCurve.PeriodRealStructureOf.finrank_parabolicHoms_real_le`; the module keeps the pin's
  standalone statement for consumers that only need the inequality.

  spec-pin: Theorems/Thm_ModularCurve_finrank_real_parabolicHoms_le_two_mul_finrank_cuspForm_of_isCongruenceSubgroup.lean
  spec-pin: P2M/Sol/S_ModularCurve_finrank_real_parabolicHoms_le_two_mul_finrank_cuspForm_of_isCongruenceSubgroup.lean
-/
module

public import FLTForHuman.ModularCurve.Period.PeriodLatticeBasis

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped MatrixGroups

namespace ModularCurve

/-- **The real rank bound:** for a congruence subgroup `Γ`, the space of parabolic
homomorphisms `Γ →+ ℝ` has real dimension at most `2 · dim_ℂ S₂(Γ)`. -/
theorem finrank_real_parabolicHoms_le_two_mul_finrank_cuspForm_of_isCongruenceSubgroup
    (Γ : Subgroup SL(2, ℤ)) (hΓ : CongruenceSubgroup.IsCongruenceSubgroup Γ) :
    Module.finrank ℝ (ModularCurve.Period.parabolicHoms ℝ Γ ℝ) ≤
      2 * Module.finrank ℂ (CuspForm Γ 2) := by
  have : Γ.FiniteIndex := hΓ.finiteIndex
  exact (PeriodRealStructureOf.finrank_parabolicHoms_real_le Γ hΓ).2

end ModularCurve

/-
  # The ramification index at `X_H(M)` is half the stabiliser order

  The `Γ_H(M)` instance of `2 * ramification = #stab`: the pin states it as a separate row
  because at `Γ_H(M)` the separation hypothesis `hsep` of the general row is
  `ComplexPlaceDictionaryOf.pt_eq_pt_iff_gammaH`, and the finite index comes from
  `Γ₁(M) ≤ Γ_H(M)`.  Both are in the tree, so this is the general row applied, not a second
  proof: the equality `2 * D.ramification τ = Nat.card (stabilizer (Γ_H ⊔ ⟨-1⟩) τ)` is
  `ModularCurve.ComplexPlaceDictionaryOf.two_mul_ramification_eq_card_stabilizer`
  (`ModularCurve/RamificationEqCardStabilizer.lean`), whose reverse divisibility is
  `card_stabilizer_dvd_two_mul_ramification`
  (`ModularCurve/CardStabilizerRamification.lean`).

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_two_mul_ramification_eq_card_stabilizer_gammaH.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_two_mul_ramification_eq_card_stabilizer_gammaH.lean

  **Wiring.**

  spec-pin: Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_two_mul_ramification_eq_card_stabilizer_gammaH.lean
  spec-pin: P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_two_mul_ramification_eq_card_stabilizer_gammaH.lean
-/
module

public import FLTForHuman.ModularCurve.RamificationEqCardStabilizer
public import FLTForHuman.ModularCurve.ComplexPlaceDictionaryOrbit
public import FLTForHuman.ModularCurve.XH.FunctionField

@[expose] public section

set_option autoImplicit false

open scoped MatrixGroups

namespace ModularCurve
namespace ComplexPlaceDictionaryOf

/-- **Twice the ramification index at `X_H(M)` is the stabiliser order.** -/
theorem two_mul_ramification_eq_card_stabilizer_gammaH
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (ModularCurve.xHFunctionField M H))
    (τ : UpperHalfPlane) :
    2 * D.ramification τ =
      Nat.card (MulAction.stabilizer
        (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) τ) := by
  have hfi : (CohCarrier.GammaH M H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (CohCarrier.Gamma1_le_GammaH M H)
  exact ModularCurve.ComplexPlaceDictionaryOf.two_mul_ramification_eq_card_stabilizer
    (CohCarrier.GammaH M H) (CohCarrier.translation_mem_GammaH M H)
    (ModularCurve.xHFunctionField M H) rfl D
    (fun τ₁ τ₂ h => (ModularCurve.ComplexPlaceDictionaryOf.pt_eq_pt_iff_gammaH M H D τ₁ τ₂).mp h) τ

end ComplexPlaceDictionaryOf
end ModularCurve

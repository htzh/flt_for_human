/-
  The index of `Γ₀(N)` in `SL₂(ℤ)` is the Dedekind ψ function.

  This is the arithmetic capstone of the algebraic layer.  It combines the
  explicit coset bijection
  `SL₂(ℤ) ⧸ Γ₀(N) ≃ ℙ¹(ℤ/N)` (`BorelQuotient.gamma0QuotientEquivProjectiveLine`)
  with the projective-line count (`ProjectiveLineCount.card_projectiveLine_zmod`)
  to obtain `[SL₂(ℤ) : Γ₀(N)] = ψ(N)`.  The independent count of the primitive
  coset representatives lives in `PrimCosetReps.lean` (it needs the two count
  formulas there for the index-set equivalence).

  No geometric or function-field module is imported; the historical public
  names in `ModularCurve/Gamma0Index.lean` are re-exported by that compatibility
  module.
-/
import FLTForHuman.Modular.Algebra.BorelQuotient
import FLTForHuman.Modular.Algebra.ProjectiveLineCount
import FLTForHuman.Modular.Algebra.PrimCosetReps

set_option autoImplicit false

noncomputable section

open Matrix CongruenceSubgroup Finset
open scoped MatrixGroups

namespace Modular.Algebra

/-- `[SL₂(ℤ) : Γ₀(N)] = ψ(N)`: the index of `Γ₀(N)` in the full modular group is
the Dedekind psi function. -/
theorem Gamma0_index (N : ℕ) [NeZero N] :
    (CongruenceSubgroup.Gamma0 N).index = dedekindPsi N := by
  rw [Subgroup.index_eq_card]
  calc
    Nat.card (SpecialLinearGroup (Fin 2) ℤ ⧸ CongruenceSubgroup.Gamma0 N)
        = Nat.card (ProjectiveLine (ZMod N)) :=
          Nat.card_congr (gamma0QuotientEquivProjectiveLine N)
    _ = dedekindPsi N := card_projectiveLine_zmod N (NeZero.ne N)

end Modular.Algebra

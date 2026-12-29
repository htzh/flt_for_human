/-
  The lower-right character `d` on `Γ₀(M)`, as a unit — the pin's own block, in one home.

  This module exists for **one** reason: the pin (`Definitions/Def_CohCarrier_Level.lean:111–154`,
  `namespace CohCarrier`) defines `Gamma0_d_mul_a`, `gamma0Units` and `val_gamma0Units` right next
  to `GammaH`, so the port's pin-mirroring statements must spell them that way in that namespace.
  Three layers need them — the level/diamond layer (`ModularForms/Level/Diamond.lean`, for
  `isUnit_dd`), the `Γ_H` layer (`ModularForms/Defs/GammaH.lean`) and everything downstream of
  `Γ_H` — and this module is upstream of all of them.

  So the pin's name sits on **the definition**: there is no port-level alias here, and no
  re-export. Before this module existed the story was `CohCarrier.gamma0Units` (an `abbrev`) →
  `ModularForm.Level.gamma0Units` (a structure literal) → `Gamma0Map`, i.e. two port names and two
  port files in front of one mathlib function; with `Gamma0_d_mul_a` and `val_gamma0Units` each
  restated at the second name, that was five declarations in two modules for one character.

  The body is the pin's verbatim, which is deliberate: its `inv` field is the matrix entry
  `γ.1 0 0`, so `gamma0Units` at two matrices that agree on the lower-right entry is
  *definitionally* the same unit. Several downstream proofs (`CharInvolution.jConjSL_mem_GammaH`,
  `CohCarrierLower.conjLowerMat_mem_of_GammaHLower`) transport `∈ H` along exactly that
  definitional equality, and rewriting the body as `(Gamma0Map M).toHomUnits` breaks them: that
  form stores `inv` as `Gamma0Map M γ⁻¹`, which is equal but not definitionally equal.

  spec-pin: Definitions/Def_CohCarrier_Level.lean
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix CongruenceSubgroup Matrix.SpecialLinearGroup

open scoped MatrixGroups

namespace CohCarrier

variable (M : ℕ)

/-- Inside `Γ₀(M)`, the lower-right entry is the inverse of the upper-left one modulo `M`. -/
theorem Gamma0_d_mul_a (γ : Gamma0 M) :
    ((γ.1 1 1 : ℤ) : ZMod M) * ((γ.1 0 0 : ℤ) : ZMod M) = 1 := by
  have hdet := Matrix.SpecialLinearGroup.det_coe γ.1
  rw [Matrix.det_fin_two] at hdet
  have hc : ((γ.1 1 0 : ℤ) : ZMod M) = 0 := Gamma0_mem.mp γ.2
  have h := congrArg (fun z : ℤ => (z : ZMod M)) hdet
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, hc, mul_zero, sub_zero] at h
  rw [mul_comm]
  exact h

/-- The lower-right entry of a `Γ₀(M)`-matrix, as a unit of `ZMod M`: the character whose
kernel is `Γ₁(M)`. The `inv` field is the upper-left entry, which inverts it mod `M`. -/
def gamma0Units : Gamma0 M →* (ZMod M)ˣ where
  toFun γ :=
    { val := Gamma0Map M γ
      inv := ((γ.1 0 0 : ℤ) : ZMod M)
      val_inv := Gamma0_d_mul_a M γ
      inv_val := by rw [mul_comm]; exact Gamma0_d_mul_a M γ }
  map_one' := by ext; simp
  map_mul' γ δ := by ext; exact map_mul (Gamma0Map M) γ δ

@[simp]
theorem val_gamma0Units (γ : Gamma0 M) : (gamma0Units M γ : ZMod M) = Gamma0Map M γ :=
  rfl

/-- The inverse of the lower-right character is the upper-left entry. Not a pin statement: the
pin carries this as the `inv` field of the literal above. -/
@[simp]
theorem inv_gamma0Units (γ : Gamma0 M) :
    (((gamma0Units M γ)⁻¹ : (ZMod M)ˣ) : ZMod M) = ((γ.1 0 0 : ℤ) : ZMod M) :=
  rfl

end CohCarrier

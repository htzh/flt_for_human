/-
# The sign `-1` in `SL(2, ℤ)`

`-1` is an involution of `SL(2, ℤ)`, so the cyclic subgroup it generates is `{1, -1}`, that subgroup
is normal, and adjoining it to a subgroup `Γ` produces `Γ ∪ (−Γ)`. This is the "up to sign"
reduction the level structures of the modular curve rest on: `Γ ⊔ ⟨−1⟩` is the subgroup whose
orbits are the fibres of the modular map `ℍ → ℍ ⧸ Γ`, so its index is the count of the points a
modular form can distinguish, and a level structure is usually read modulo it.

`pmSubgroup Γ` is the group-theoretic form of the same set, `Γ ∪ (−Γ)`, with the multiplication
checked directly; the membership characterisation of `Γ ⊔ ⟨−1⟩` then follows from
`Γ ⊔ ⟨−1⟩ ≤ pmSubgroup Γ`.

  spec-pin: Theorems/Thm_Matrix_SpecialLinearGroup_mem_sup_zpowers_neg_one_iff.lean
  spec-pin: P2M/Sol/S_Matrix_SpecialLinearGroup_mem_sup_zpowers_neg_one_iff.lean
  spec-pin: P2M/Sol/S_CohCarrier_exists_bottomRow_eq_and_torsionOrbit_bottomRow_eq_iff.lean
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

@[expose] public section

set_option autoImplicit false

open scoped MatrixGroups

noncomputable section

/-- A power of an involution is the identity or the involution. -/
theorem zpow_eq_or_of_sq {G : Type*} [Group G] (g : G) (hg : g ^ 2 = 1) (k : ℤ) :
    g ^ k = 1 ∨ g ^ k = g := by
  have hk : g ^ k = g ^ (k % 2) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod k 2, zpow_add, zpow_mul]
    rw [show (g ^ (2 : ℤ)) = 1 by exact_mod_cast hg, one_zpow, one_mul]
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · left; rw [hk, h, zpow_zero]
  · right; rw [hk, h, zpow_one]

namespace Matrix.SpecialLinearGroup

/-- The subgroup `Γ ∪ (−Γ)` of `SL(2, ℤ)`: `Γ` together with its reflection. -/
def pmSubgroup (Γ : Subgroup SL(2, ℤ)) : Subgroup SL(2, ℤ) where
  carrier := {g | g ∈ Γ ∨ -g ∈ Γ}
  one_mem' := Or.inl Γ.one_mem
  mul_mem' := by
    intro a b ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (Γ.mul_mem ha hb)
    · right
      have : -(a * b) = a * -b := by rw [mul_neg]
      rw [this]
      exact Γ.mul_mem ha hb
    · right
      have : -(a * b) = -a * b := by rw [neg_mul]
      rw [this]
      exact Γ.mul_mem ha hb
    · left
      have : a * b = -a * -b := by rw [neg_mul_neg]
      rw [this]
      exact Γ.mul_mem ha hb
  inv_mem' := by
    intro a ha
    rcases ha with ha | ha
    · exact Or.inl (Γ.inv_mem ha)
    · right
      have hinv : (-a)⁻¹ = -a⁻¹ := by
        apply inv_eq_of_mul_eq_one_right
        rw [neg_mul_neg, mul_inv_cancel]
      have : -a⁻¹ ∈ Γ := by
        rw [← hinv]
        exact Γ.inv_mem ha
      exact this

/-- The carrier of `pmSubgroup Γ` is `Γ` together with its reflection, by definition. -/
theorem mem_pmSubgroup_iff (Γ : Subgroup SL(2, ℤ)) (g : SL(2, ℤ)) :
    g ∈ pmSubgroup Γ ↔ g ∈ Γ ∨ -g ∈ Γ := Iff.rfl

/-- The only elements of the sign subgroup are `1` and `-1`. -/
theorem mem_zpowers_neg_one_SL {n : SL(2, ℤ)} (hn : n ∈ Subgroup.zpowers (-1 : SL(2, ℤ))) :
    n = 1 ∨ n = -1 := by
  obtain ⟨k, rfl⟩ := hn
  exact zpow_eq_or_of_sq (-1 : SL(2, ℤ)) (by rw [neg_one_sq]) k

/-- The sign subgroup `⟨−1⟩` is normal in `SL(2, ℤ)`: it is the centre of `{1, -1}`-conjugation. -/
instance normal_zpowers_neg_one : (Subgroup.zpowers (-1 : SL(2, ℤ))).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rcases mem_zpowers_neg_one_SL hn with rfl | rfl
  · rw [mul_one, mul_inv_cancel]; exact Subgroup.one_mem _
  · rw [mul_neg_one, neg_mul, mul_inv_cancel]; exact Subgroup.mem_zpowers _

/-- **Membership in `Γ ⊔ ⟨−1⟩` is membership in `Γ` up to sign.** The pin's
`Matrix.SpecialLinearGroup.mem_sup_zpowers_neg_one_iff`, with the statement of the `Theorems/`
wrapper. -/
theorem mem_sup_zpowers_neg_one_iff (Γ : Subgroup SL(2, ℤ)) (g : SL(2, ℤ)) :
    g ∈ Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) ↔ g ∈ Γ ∨ -g ∈ Γ := by
  constructor
  · intro hg
    have hle : Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) ≤ pmSubgroup Γ := by
      refine sup_le (fun x hx => Or.inl hx) ?_
      rw [Subgroup.zpowers_le, mem_pmSubgroup_iff]
      right
      rw [neg_neg]
      exact Γ.one_mem
    exact (mem_pmSubgroup_iff Γ g).mp (hle hg)
  · rintro (hg | hg)
    · exact Subgroup.mem_sup_left hg
    · have : g = -g * -1 := by rw [neg_mul_neg, mul_one]
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hg)
        (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))

end Matrix.SpecialLinearGroup

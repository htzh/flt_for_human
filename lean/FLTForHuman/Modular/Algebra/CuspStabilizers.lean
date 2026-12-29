/-
  Pure `SL₂(ℤ)` cusp/coset and stabilizer arithmetic.

  Two families of `2 × 2` matrix/group-action computations:

  * **Finite-level cusp cosets.** `exists_perm_gamma0_cosetReps`: for a prime
    `ℓ`, the `ℓ + 1` representatives `1`, `S * T ^ b` of `Γ₀(ℓ)` are permuted
    by right multiplication up to `Γ₀(ℓ)`.
  * **Stabilizers at points of `ℍ`.** The central involution `-1`, the
    doubled group `Γ ⊔ ⟨-1⟩`, finiteness of point stabilizers, and the
    elliptic-point count `#stab_{SL₂(ℤ)}(2i) = 2`.

  These were the pure halves of
  `ModularCurve/Analytic/Gamma0Cosets.lean` and
  `ModularCurve/RamificationEqCardStabilizer.lean`; the old modules import this
  one and keep their public names.  The analytic/geometric layers
  (`discriminant_div_discriminant_heckeDiagMatrix_smul`,
  `two_mul_ramification_eq_card_stabilizer`) stay where they are and only plug
  in these algebraic facts.
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Group
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

-- `exists_perm_gamma0_cosetReps` needs `NeZero ℓ` (from `Fact (Nat.Prime ℓ)`) as a
-- local instance; the style linter's `have` suggestion cannot be taken here.
set_option linter.style.haveILetI false

noncomputable section

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups

namespace Modular.Algebra

namespace CuspStabilizers

/-! ## The `Γ₀(ℓ)`-coset representatives -/

private def rep (ℓ : ℕ) (i : Fin (ℓ + 1)) : SL(2, ℤ) :=
  Fin.cases 1 (fun b : Fin ℓ => ModularGroup.S * ModularGroup.T ^ (b : ℕ)) i

private theorem rep_zero (ℓ : ℕ) : rep ℓ 0 = 1 := by simp [rep]

private theorem rep_succ (ℓ : ℕ) (b : Fin ℓ) :
    rep ℓ b.succ = ModularGroup.S * ModularGroup.T ^ (b : ℕ) := by simp [rep]

private theorem val_mk {n v : ℕ} (h : v < n) : ((⟨v, h⟩ : Fin n) : ℕ) = v := rfl

private theorem coe_S_mul_T_pow (b : ℕ) :
    ((ModularGroup.S * ModularGroup.T ^ b : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
      = !![0, -1; 1, (b : ℤ)] := by
  rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, ← zpow_natCast,
    ModularGroup.coe_T_zpow, Matrix.mul_fin_two]
  norm_num

private theorem coe_S_mul_T_pow_inv (b : ℕ) :
    (((ModularGroup.S * ModularGroup.T ^ b)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
      = !![(b : ℤ), 1; -1, 0] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, coe_S_mul_T_pow, Matrix.adjugate_fin_two]
  norm_num

private theorem S_T_apply_one_zero (v : ℕ) :
    (ModularGroup.S * ModularGroup.T ^ v : SL(2, ℤ)) 1 0 = 1 :=
  (congrFun (congrFun (coe_S_mul_T_pow v) 1) 0).trans rfl

private theorem S_T_apply_one_one (v : ℕ) :
    (ModularGroup.S * ModularGroup.T ^ v : SL(2, ℤ)) 1 1 = (v : ℤ) :=
  (congrFun (congrFun (coe_S_mul_T_pow v) 1) 1).trans rfl

private theorem S_T_inv_apply_zero_zero (v : ℕ) :
    ((ModularGroup.S * ModularGroup.T ^ v)⁻¹ : SL(2, ℤ)) 0 0 = (v : ℤ) :=
  (congrFun (congrFun (coe_S_mul_T_pow_inv v) 0) 0).trans rfl

private theorem S_T_inv_apply_one_zero (v : ℕ) :
    ((ModularGroup.S * ModularGroup.T ^ v)⁻¹ : SL(2, ℤ)) 1 0 = -1 :=
  (congrFun (congrFun (coe_S_mul_T_pow_inv v) 1) 0).trans rfl

private theorem mul_apply_one_zero (A B : SL(2, ℤ)) :
    (A * B) 1 0 = A 1 0 * B 0 0 + A 1 1 * B 1 0 := by
  rw [congrFun (congrFun (Matrix.SpecialLinearGroup.coe_mul A B) 1) 0, Matrix.mul_apply,
    Fin.sum_univ_two]

private def slot (ℓ : ℕ) [NeZero ℓ] [Fact (Nat.Prime ℓ)] (δ : SL(2, ℤ)) : Fin (ℓ + 1) :=
  if ((δ 1 0 : ℤ) : ZMod ℓ) = 0 then 0
  else Fin.succ ⟨(((δ 1 1 : ℤ) : ZMod ℓ) / ((δ 1 0 : ℤ) : ZMod ℓ)).val, ZMod.val_lt _⟩

private theorem mul_rep_slot_inv_mem (ℓ : ℕ) [NeZero ℓ] [Fact (Nat.Prime ℓ)] (δ : SL(2, ℤ)) :
    δ * (rep ℓ (slot ℓ δ))⁻¹ ∈ Gamma0 ℓ := by
  unfold slot
  split_ifs with hc
  · rw [rep_zero, inv_one, mul_one, Gamma0_mem]
    exact hc
  · set y : ZMod ℓ := ((δ 1 1 : ℤ) : ZMod ℓ) / ((δ 1 0 : ℤ) : ZMod ℓ) with hy
    have hcy : ((δ 1 0 : ℤ) : ZMod ℓ) * y = ((δ 1 1 : ℤ) : ZMod ℓ) := by
      rw [hy]; exact mul_div_cancel₀ _ hc
    rw [rep_succ, Gamma0_mem, mul_apply_one_zero, S_T_inv_apply_zero_zero,
      S_T_inv_apply_one_zero, val_mk]
    push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination hcy

private theorem eq_of_mul_inv_mem (ℓ : ℕ) [NeZero ℓ] [Fact (Nat.Prime ℓ)] {i k : Fin (ℓ + 1)}
    (h : rep ℓ i * (rep ℓ k)⁻¹ ∈ Gamma0 ℓ) : i = k := by
  induction i using Fin.cases with
  | zero =>
    induction k using Fin.cases with
    | zero => rfl
    | succ b' =>
      exfalso
      rw [rep_zero, rep_succ, one_mul, Gamma0_mem, S_T_inv_apply_one_zero] at h
      rw [Int.cast_neg, Int.cast_one, neg_eq_zero] at h
      exact one_ne_zero h
  | succ b =>
    induction k using Fin.cases with
    | zero =>
      exfalso
      rw [rep_succ, rep_zero, inv_one, mul_one, Gamma0_mem, S_T_apply_one_zero] at h
      rw [Int.cast_one] at h
      exact one_ne_zero h
    | succ b' =>
      rw [rep_succ, rep_succ, Gamma0_mem, mul_apply_one_zero, S_T_apply_one_zero,
        S_T_apply_one_one, S_T_inv_apply_zero_zero, S_T_inv_apply_one_zero] at h
      push_cast at h
      have hb : ((b' : ℕ) : ZMod ℓ) = ((b : ℕ) : ZMod ℓ) := by linear_combination h
      have hval := congrArg ZMod.val hb
      rw [ZMod.val_cast_of_lt b'.isLt, ZMod.val_cast_of_lt b.isLt] at hval
      exact congrArg Fin.succ (Fin.ext hval.symm)

private theorem exists_perm (ℓ : ℕ) [NeZero ℓ] [Fact (Nat.Prime ℓ)]
    (γ : SL(2, ℤ)) :
    ∃ e : Equiv.Perm (Fin (ℓ + 1)), ∀ i : Fin (ℓ + 1),
      rep ℓ i * γ * (rep ℓ (e i))⁻¹ ∈ Gamma0 ℓ := by
  have hinj : Function.Injective fun i : Fin (ℓ + 1) => slot ℓ (rep ℓ i * γ) := by
    intro i k hik
    have hi := mul_rep_slot_inv_mem ℓ (rep ℓ i * γ)
    have hk := mul_rep_slot_inv_mem ℓ (rep ℓ k * γ)
    rw [show slot ℓ (rep ℓ i * γ) = slot ℓ (rep ℓ k * γ) from hik] at hi
    have hmem := (Gamma0 ℓ).mul_mem hi ((Gamma0 ℓ).inv_mem hk)
    have hgrp : rep ℓ i * γ * (rep ℓ (slot ℓ (rep ℓ k * γ)))⁻¹
        * (rep ℓ k * γ * (rep ℓ (slot ℓ (rep ℓ k * γ)))⁻¹)⁻¹ = rep ℓ i * (rep ℓ k)⁻¹ := by
      group
    rw [hgrp] at hmem
    exact eq_of_mul_inv_mem ℓ hmem
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj),
    fun i => mul_rep_slot_inv_mem ℓ (rep ℓ i * γ)⟩

/-- For a prime `ℓ`, right multiplication permutes the `ℓ + 1` coset
representatives `1`, `S * T ^ b` of `Γ₀(ℓ)`. -/
theorem exists_perm_gamma0_cosetReps (ℓ : ℕ) [Fact (Nat.Prime ℓ)]
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∃ e : Equiv.Perm (Fin (ℓ + 1)), ∀ i : Fin (ℓ + 1),
      (Fin.cases (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ)
        (fun b : Fin ℓ => ModularGroup.S * ModularGroup.T ^ (b : ℕ)) i :
          Matrix.SpecialLinearGroup (Fin 2) ℤ) * γ *
        (Fin.cases (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ)
          (fun b : Fin ℓ => ModularGroup.S * ModularGroup.T ^ (b : ℕ)) (e i) :
            Matrix.SpecialLinearGroup (Fin 2) ℤ)⁻¹ ∈ CongruenceSubgroup.Gamma0 ℓ := by
  haveI : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  exact exists_perm ℓ γ

/-! ## Elliptic-point and central-involution stabilizers -/

abbrev pm (Γ : Subgroup SL(2, ℤ)) : Subgroup SL(2, ℤ) := Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))

theorem le_pm (Γ : Subgroup SL(2, ℤ)) : Γ ≤ pm Γ := le_sup_left

theorem neg_one_mem_pm (Γ : Subgroup SL(2, ℤ)) : (-1 : SL(2, ℤ)) ∈ pm Γ :=
  Subgroup.mem_sup_right (Subgroup.mem_zpowers _)

scoped instance normal_zpowers_neg_one : (Subgroup.zpowers (-1 : SL(2, ℤ))).Normal := by
  refine ⟨fun a ha g => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  have hc : g * (-1 : SL(2, ℤ)) ^ k * g⁻¹ = (-1) ^ k := by
    rw [((Commute.neg_one_right g).zpow_right k).eq, mul_assoc, mul_inv_cancel, mul_one]
  rw [hc]
  exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) k

theorem mem_zpowers_neg_one_iff (a : SL(2, ℤ)) :
    a ∈ Subgroup.zpowers (-1 : SL(2, ℤ)) ↔ a = 1 ∨ a = -1 := by
  constructor
  · intro ha
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    rcases Int.even_or_odd k with hk | hk
    · left; rw [hk.neg_one_zpow]
    · right; rw [hk.neg_one_zpow]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

theorem mem_pm_iff (Γ : Subgroup SL(2, ℤ)) (γ : SL(2, ℤ)) : γ ∈ pm Γ ↔ γ ∈ Γ ∨ -γ ∈ Γ := by
  constructor
  · intro h
    have h' : γ ∈ ((pm Γ : Subgroup SL(2, ℤ)) : Set SL(2, ℤ)) := h
    rw [pm, Subgroup.mul_normal] at h'
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp h'
    rcases (mem_zpowers_neg_one_iff b).mp hb with rfl | rfl
    · left; simpa using ha
    · right; simpa using ha
  · rintro (h | h)
    · exact le_pm Γ h
    · have : γ = -γ * (-1) := by simp
      rw [this]
      exact mul_mem (le_pm Γ h) (neg_one_mem_pm Γ)

scoped instance (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] : (pm Γ).FiniteIndex :=
  Subgroup.finiteIndex_of_le (le_pm Γ)

scoped instance finite_stabilizer_SL (σ : ℍ) : Finite (MulAction.stabilizer SL(2, ℤ) σ) := by
  have hfin := ProperlyDiscontinuousSMul.finite_stabilizer (Γ := 𝒮ℒ) σ
  have : Finite (MulAction.stabilizer (𝒮ℒ) σ) := hfin
  refine Finite.of_injective
    (fun γ => (⟨⟨Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)), ⟨γ, rfl⟩⟩, γ.2⟩ :
      MulAction.stabilizer (𝒮ℒ) σ)) ?_
  intro a b h
  have := congrArg (fun x : MulAction.stabilizer (𝒮ℒ) σ => ((x : 𝒮ℒ) : GL (Fin 2) ℝ)) h
  exact Subtype.ext (Matrix.SpecialLinearGroup.mapGL_injective this)

scoped instance finite_stabilizer_sub (Γ' : Subgroup SL(2, ℤ)) (σ : ℍ) :
    Finite (MulAction.stabilizer Γ' σ) := by
  refine Finite.of_injective
    (fun γ => (⟨((γ : Γ') : SL(2, ℤ)), γ.2⟩ : MulAction.stabilizer SL(2, ℤ) σ)) ?_
  intro a b h
  have := congrArg (fun x : MulAction.stabilizer SL(2, ℤ) σ => (x : SL(2, ℤ))) h
  exact Subtype.ext (Subtype.ext this)

def negOne (σ : ℍ) : MulAction.stabilizer SL(2, ℤ) σ :=
  ⟨-1, by rw [MulAction.mem_stabilizer_iff, ModularGroup.SL_neg_smul, one_smul]⟩

theorem orderOf_negOne (σ : ℍ) : orderOf (negOne σ) = 2 := by
  apply orderOf_eq_prime
  · apply Subtype.ext
    simp [negOne]
  · intro h
    have := congrArg (fun γ : MulAction.stabilizer SL(2, ℤ) σ => ((γ : SL(2, ℤ)) 0 0)) h
    simp [negOne] at this

theorem two_dvd_card_stabilizer (σ : ℍ) : 2 ∣ Nat.card (MulAction.stabilizer SL(2, ℤ) σ) := by
  have h := orderOf_dvd_natCard (negOne σ)
  rwa [orderOf_negOne] at h

theorem two_le_card_stabilizer (σ : ℍ) : 2 ≤ Nat.card (MulAction.stabilizer SL(2, ℤ) σ) :=
  Nat.le_of_dvd Nat.card_pos (two_dvd_card_stabilizer σ)

/-- The elliptic point `2i`. -/
def twoI : ℍ := ⟨2 * Complex.I, by simp⟩

theorem twoI_mem_fd : twoI ∈ ModularGroup.fd := by
  constructor
  · show 1 ≤ Complex.normSq (2 * Complex.I)
    norm_num [Complex.normSq_apply]
  · show |(2 * Complex.I).re| ≤ 1 / 2
    simp

/-- The stabilizer of `2i` in `SL₂(ℤ)` is `{±1}`. -/
theorem card_stabilizer_twoI : Nat.card (MulAction.stabilizer SL(2, ℤ) twoI) = 2 := by
  have him : (twoI : ℂ).im = 2 := by simp [twoI]
  have hI : twoI ≠ UpperHalfPlane.I := by
    intro h
    have := congrArg (fun z : ℍ => (z : ℂ).im) h
    simp [twoI] at this
  have hρ : twoI ≠ UpperHalfPlane.ρ := by
    intro h
    have h2 : ((twoI : ℍ) : ℂ).im = ((UpperHalfPlane.ρ : ℍ) : ℂ).im := by rw [h]
    rw [him] at h2
    have h3 : ((UpperHalfPlane.ρ : ℍ) : ℂ).im ≤ 1 := by
      have := Real.sqrt_le_sqrt (show (3 : ℝ) ≤ 4 by norm_num)
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
      simp [UpperHalfPlane.ρ]
      linarith
    linarith
  have hρ' : twoI ≠ (1 : ℝ) +ᵥ UpperHalfPlane.ρ := by
    intro h
    have h2 : ((twoI : ℍ) : ℂ).im = (((1 : ℝ) +ᵥ UpperHalfPlane.ρ : ℍ) : ℂ).im := by rw [h]
    rw [him] at h2
    have h3 : (((1 : ℝ) +ᵥ UpperHalfPlane.ρ : ℍ) : ℂ).im ≤ 1 := by
      have := Real.sqrt_le_sqrt (show (3 : ℝ) ≤ 4 by norm_num)
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
      simp [UpperHalfPlane.ρ, UpperHalfPlane.coe_vadd]
      linarith
    linarith
  have hiff : ∀ g : SL(2, ℤ), g ∈ MulAction.stabilizer SL(2, ℤ) twoI ↔
      g ∈ ({1, -1} : Finset SL(2, ℤ)) := by
    intro g
    rw [MulAction.mem_stabilizer_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hg => ModularGroup.stabilizer_of_ne twoI_mem_fd hg hI hρ hρ', ?_⟩
    rintro (rfl | rfl)
    · exact one_smul _ _
    · rw [ModularGroup.SL_neg_smul, one_smul]
  rw [Nat.card_congr (Equiv.subtypeEquivRight
    (q := fun g => g ∈ ({1, -1} : Finset SL(2, ℤ))) hiff), Nat.card_eq_finsetCard]
  decide

end CuspStabilizers

end Modular.Algebra

end

/-
  Congruence-subgroup factorization arithmetic.

  This is the pure `SL₂(ℤ)` / `ZMod N` half of the Hecke-compositum group argument:
  the Bézout factorizations of `Γ₁(M)` and `Γ_H(M)` through the two level-`M ℓ` /
  `M ℓ'` intersections, and the resulting relative-index inequality.  The
  arithmetic engine is `Modular.Algebra.exists_coprime_residue` from
  `SL2Lift.lean`: `exists_isCoprime_add_mul` is derived from it rather than
  repeating the prime-selection proof.

  The `Γ_H` vocabulary (`CohCarrier.GammaH`, `Gamma1_le_GammaH`, `mem_GammaH_iff`,
  `gamma0Units`) lives in `Modular/Algebra/GammaH.lean`; this module only adds the
  factorization lemmas.  The historical private block in
  `ModularCurve/HeckeCompositum.lean` is gone and that file now imports this one.
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic
public import FLTForHuman.NumberTheory.ModularForms.CongruenceSubgroupOrder
public import FLTForHuman.Modular.Algebra.SL2Lift
public import FLTForHuman.Modular.Algebra.GammaH

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix CongruenceSubgroup
open scoped MatrixGroups

namespace Modular.Algebra

/-! ## Membership helpers -/

theorem mem_Gamma0_iff_dvd (n : ℕ) (A : SL(2, ℤ)) :
    A ∈ Gamma0 n ↔ (n : ℤ) ∣ A 1 0 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem T_mem_Gamma1 (M : ℕ) : ModularGroup.T ∈ Gamma1 M := by
  rw [Gamma1_mem]
  simp [ModularGroup.T]

theorem T_mem_Gamma0 (n : ℕ) : ModularGroup.T ∈ Gamma0 n := by
  rw [Gamma0_mem]
  simp [ModularGroup.T]

theorem T_zpow_mem_Gamma1 (M : ℕ) (j : ℤ) : ModularGroup.T ^ j ∈ Gamma1 M :=
  Subgroup.zpow_mem _ (T_mem_Gamma1 M) j

theorem T_zpow_mem_Gamma0 (n : ℕ) (j : ℤ) : ModularGroup.T ^ j ∈ Gamma0 n :=
  Subgroup.zpow_mem _ (T_mem_Gamma0 n) j

theorem T_mem_GammaH (M : ℕ) (H : Subgroup (ZMod M)ˣ) :
    ModularGroup.T ∈ CohCarrier.GammaH M H :=
  CohCarrier.translation_mem_GammaH M H

theorem T_mem_infH (M : ℕ) (H : Subgroup (ZMod M)ˣ) (t : ℕ) :
    ModularGroup.T ∈ CohCarrier.GammaH M H ⊓ Gamma0 t :=
  Subgroup.mem_inf.mpr ⟨T_mem_GammaH M H, T_mem_Gamma0 t⟩

/-! ## Congruence levels and Bézout arithmetic -/

theorem Gamma0_mul_inf_Gamma0_mul (M ℓ ℓ' : ℕ) (h : Nat.Coprime ℓ ℓ') :
    Gamma0 (M * ℓ) ⊓ Gamma0 (M * ℓ') = Gamma0 (M * ℓ * ℓ') := by
  ext A
  rw [Subgroup.mem_inf, mem_Gamma0_iff_dvd, mem_Gamma0_iff_dvd, mem_Gamma0_iff_dvd]
  constructor
  · rintro ⟨ha, hb⟩
    obtain ⟨k, hk⟩ := ha
    rcases eq_or_ne M 0 with rfl | hM
    · rw [hk]; simp
    · have h2 : (M : ℤ) * ℓ' ∣ (M : ℤ) * (ℓ * k) := by
        have : (A 1 0 : ℤ) = (M : ℤ) * (ℓ * k) := by rw [hk]; push_cast; ring
        rw [← this]; exact_mod_cast hb
      have h3 : (ℓ' : ℤ) ∣ (ℓ : ℤ) * k := (mul_dvd_mul_iff_left (by exact_mod_cast hM)).mp h2
      obtain ⟨k', rfl⟩ := (Nat.isCoprime_iff_coprime.mpr h).symm.dvd_of_dvd_mul_left h3
      exact ⟨k', by rw [hk]; push_cast; ring⟩
  · intro hab
    refine ⟨dvd_trans ?_ hab, dvd_trans ?_ hab⟩
    · exact_mod_cast (dvd_mul_right (M * ℓ) ℓ')
    · refine Int.natCast_dvd_natCast.mpr ⟨ℓ, by ring⟩

/-- In an arithmetic progression `d + j c` with `gcd c d = 1`, one can choose `j`
so that the result is coprime to a fixed nonzero integer `K`.

This is the same arithmetic step as `SL2Lift.exists_coprime_residue`; it is derived
from that theorem so there is a single prime-selection proof in the algebraic
layer. -/
theorem exists_isCoprime_add_mul {c d : ℤ} (hcd : IsCoprime c d) (K : ℤ) (hK : K ≠ 0) :
    ∃ j : ℤ, IsCoprime K (d + j * c) := by
  classical
  -- The nonnegative-`c` case is `exists_coprime_residue` with modulus `c`.
  suffices h : ∀ c : ℤ, 0 ≤ c → IsCoprime c d → K ≠ 0 →
      ∃ j : ℤ, IsCoprime K (d + j * c) by
    rcases le_or_gt 0 c with hc | hc
    · exact h c hc hcd hK
    · obtain ⟨j, hj⟩ := h (-c) (by omega) hcd.neg_left hK
      refine ⟨-j, ?_⟩
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hj
  intro c hc hcd hK
  rcases eq_or_ne c 0 with rfl | hc0
  · obtain ⟨x, y, hxy⟩ := hcd
    refine ⟨0, ?_⟩
    rw [zero_mul, add_zero]
    exact ⟨0, y, by simpa using hxy⟩
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have : NeZero c.natAbs := ⟨Int.natAbs_ne_zero.mpr hc0⟩
    have H : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (-d) → (p : ℤ) ∣ K →
        ¬(p : ℤ) ∣ (c.natAbs : ℤ) := by
      intro p hp hpd hKp hpm
      have hpd' : (p : ℤ) ∣ d := by simpa using hpd
      have hpc : (p : ℤ) ∣ c := by
        rw [← Int.natAbs_of_nonneg hc]
        exact hpm
      have hunit : IsUnit (p : ℤ) := hcd.isUnit_of_dvd' hpc hpd'
      rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hunit
      exact hp.one_lt.ne' hunit
    obtain ⟨y, hy, hgcd⟩ :=
      exists_coprime_residue (m := c.natAbs) (b := -d) (d := K) H hK
    have hcast : ((c.natAbs : ℕ) : ℤ) = c := Int.natAbs_of_nonneg hc
    have hdvd : (c : ℤ) ∣ y - d := by
      rw [← hcast]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (y - d) c.natAbs).mp
      push_cast
      rw [hy]
      simp
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_⟩
    have hyeq : d + k * c = y := by linarith
    rw [hyeq]
    exact (Int.isCoprime_iff_gcd_eq_one.mpr hgcd).symm

/-- The `Γ₁(M)` factorization through `Γ₁(M) ⊓ Γ₀(Mℓ)` and
`Γ₁(M) ⊓ Γ₀(Mℓ')` for coprime `ℓ, ℓ'`. -/
theorem exists_mul_eq_of_mem_Gamma1 (M ℓ ℓ' : ℕ) [NeZero ℓ'] (hcop : Nat.Coprime ℓ ℓ')
    {g : SL(2, ℤ)} (hg : g ∈ Gamma1 M) :
    ∃ a ∈ Gamma1 M ⊓ Gamma0 (M * ℓ), ∃ b ∈ Gamma1 M ⊓ Gamma0 (M * ℓ'), g = a * b := by
  classical
  by_cases hℓ1 : ℓ = 1
  · subst hℓ1
    refine ⟨g, Subgroup.mem_inf.mpr ⟨hg, ?_⟩, 1, one_mem _, (mul_one g).symm⟩
    rw [mul_one]
    exact Gamma1_in_Gamma0 M hg
  obtain ⟨u, v, huv⟩ : IsCoprime (ℓ : ℤ) (ℓ' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hv : v ≠ 0 := by
    rintro rfl
    simp only [zero_mul, add_zero] at huv
    have h1 : (ℓ : ℤ) ∣ 1 := ⟨u, by linarith⟩
    have : ℓ = 1 := by
      have := Int.eq_one_of_dvd_one (by positivity) h1
      exact_mod_cast this
    exact hℓ1 this
  obtain ⟨hg00, hg11, hg10⟩ := (Gamma1_mem M g).mp hg
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := Matrix.SpecialLinearGroup.det_coe g
    rw [Matrix.det_fin_two] at this
    linarith
  have hM10 : (M : ℤ) ∣ g 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hg10
  obtain ⟨c', hc'⟩ := hM10
  have hcd : IsCoprime (g 1 0) (g 1 1) := ⟨-g 0 1, g 0 0, by linarith⟩
  have hK : (ℓ' : ℤ) * v ≠ 0 := mul_ne_zero (by exact_mod_cast NeZero.ne ℓ') hv
  obtain ⟨j, hj⟩ := exists_isCoprime_add_mul hcd ((ℓ' : ℤ) * v) hK
  set d' : ℤ := g 1 1 + j * g 1 0 with hd'
  have hrs : IsCoprime ((ℓ' : ℤ) * v * g 1 0) d' := by
    refine IsCoprime.mul_left hj ?_
    obtain ⟨x, y, hxy⟩ := hcd
    exact ⟨x - y * j, y, by rw [hd']; linear_combination hxy⟩
  obtain ⟨x, y, hxy⟩ := hrs
  let b₀ : SL(2, ℤ) := ⟨!![y, -x; (ℓ' : ℤ) * v * g 1 0, d'], by
    rw [Matrix.det_fin_two_of]; linear_combination hxy⟩
  let a : SL(2, ℤ) := ⟨!![g 0 0 * d' - (g 0 1 + j * g 0 0) * ((ℓ' : ℤ) * v * g 1 0),
      g 0 0 * x + (g 0 1 + j * g 0 0) * y;
      g 1 0 * d' - d' * ((ℓ' : ℤ) * v * g 1 0), g 1 0 * x + d' * y], by
    rw [Matrix.det_fin_two_of]
    have h2 : g 0 0 * d' - (g 0 1 + j * g 0 0) * g 1 0 = 1 := by rw [hd']; linear_combination hdet
    linear_combination (x * ((ℓ' : ℤ) * v * g 1 0) + y * d') * h2 + hxy⟩
  have hb₀T : b₀ * ModularGroup.T ^ (-j) ∈ Gamma1 M ⊓ Gamma0 (M * ℓ') := by
    refine mul_mem (Subgroup.mem_inf.mpr ⟨?_, ?_⟩)
      (Subgroup.mem_inf.mpr ⟨T_zpow_mem_Gamma1 M _, T_zpow_mem_Gamma0 _ _⟩)
    · rw [Gamma1_mem]
      refine ⟨?_, ?_, ?_⟩
      · show ((y : ℤ) : ZMod M) = 1
        have h1 : ((x * ((ℓ' : ℤ) * v * g 1 0) + y * d' : ℤ) : ZMod M) = 1 := by
          rw [hxy]; simp
        have h2 : ((g 1 0 : ℤ) : ZMod M) = 0 := hg10
        have h3 : ((d' : ℤ) : ZMod M) = 1 := by
          rw [hd']; push_cast; rw [h2, hg11]; ring
        push_cast at h1
        rw [h2, h3] at h1
        simpa using h1
      · show ((d' : ℤ) : ZMod M) = 1
        rw [hd']; push_cast; rw [hg10, hg11]; ring
      · show (((ℓ' : ℤ) * v * g 1 0 : ℤ) : ZMod M) = 0
        push_cast; rw [hg10]; ring
    · rw [mem_Gamma0_iff_dvd]
      show ((M * ℓ' : ℕ) : ℤ) ∣ (ℓ' : ℤ) * v * g 1 0
      rw [hc']
      exact ⟨v * c', by push_cast; ring⟩
  have ha : a ∈ Gamma1 M ⊓ Gamma0 (M * ℓ) := by
    refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
    · rw [Gamma1_mem]
      have h2 : ((g 1 0 : ℤ) : ZMod M) = 0 := hg10
      have h3 : ((d' : ℤ) : ZMod M) = 1 := by
        rw [hd']; push_cast; rw [h2, hg11]; ring
      refine ⟨?_, ?_, ?_⟩
      · show ((g 0 0 * d' - (g 0 1 + j * g 0 0) * ((ℓ' : ℤ) * v * g 1 0) : ℤ) : ZMod M) = 1
        push_cast; rw [h2, h3, hg00]; ring
      · show ((g 1 0 * x + d' * y : ℤ) : ZMod M) = 1
        have h1 : ((x * ((ℓ' : ℤ) * v * g 1 0) + y * d' : ℤ) : ZMod M) = 1 := by
          rw [hxy]; simp
        push_cast at h1 ⊢
        rw [h2, h3] at h1 ⊢
        linear_combination h1
      · show ((g 1 0 * d' - d' * ((ℓ' : ℤ) * v * g 1 0) : ℤ) : ZMod M) = 0
        push_cast; rw [h2]; ring
    · rw [mem_Gamma0_iff_dvd]
      show ((M * ℓ : ℕ) : ℤ) ∣ g 1 0 * d' - d' * ((ℓ' : ℤ) * v * g 1 0)
      have : g 1 0 * d' - d' * ((ℓ' : ℤ) * v * g 1 0) = (M * ℓ : ℤ) * (c' * d' * u) := by
        have h1 : (1 : ℤ) - ℓ' * v = u * ℓ := by linarith
        rw [hc']
        linear_combination (M : ℤ) * c' * d' * h1
      rw [this]
      exact ⟨c' * d' * u, by push_cast; ring⟩
  refine ⟨a, ha, b₀ * ModularGroup.T ^ (-j), hb₀T, ?_⟩
  have hgT : g * ModularGroup.T ^ j = a * b₀ := by
    ext i j'
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j' <;>
      simp [a, b₀, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (-(g 0 0 : ℤ)) * hxy
    · linear_combination (-(g 0 1 + j * g 0 0 : ℤ)) * hxy
    · linear_combination (-(g 1 0 : ℤ)) * hxy
    · linear_combination (-d') * hxy - hd'
  calc g = g * ModularGroup.T ^ j * ModularGroup.T ^ (-j) := by
          rw [mul_assoc, ← _root_.zpow_add, add_neg_cancel, zpow_zero, mul_one]
    _ = a * (b₀ * ModularGroup.T ^ (-j)) := by rw [hgT, mul_assoc]

/-- A congruence-`Γ₁` correction: given `g ∈ Γ₀(M)`, find `δ ∈ Γ₀(MK)` with the
same (1,1)-entry modulo `M` and `g δ⁻¹ ∈ Γ₁(M)`. -/
theorem exists_delta (M : ℕ) [NeZero M] (K : ℕ) [NeZero K] {g : SL(2, ℤ)}
    (hg : g ∈ Gamma0 M) :
    ∃ δ : SL(2, ℤ), δ ∈ Gamma0 (M * K) ∧ ((δ 1 1 : ℤ) : ZMod M) = ((g 1 1 : ℤ) : ZMod M) ∧
      g * δ⁻¹ ∈ Gamma1 M := by
  obtain ⟨c', hc'⟩ := (mem_Gamma0_iff_dvd M g).mp hg
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := Matrix.SpecialLinearGroup.det_coe g
    rw [Matrix.det_fin_two] at this
    linarith
  have hcd : IsCoprime (M : ℤ) (g 1 1) :=
    ⟨-(g 0 1) * c', g 0 0, by rw [hc'] at hdet; linear_combination hdet⟩
  obtain ⟨j, hj⟩ := exists_isCoprime_add_mul hcd (K : ℤ) (by exact_mod_cast NeZero.ne K)
  set D : ℤ := g 1 1 + j * M with hD
  have hcdD : IsCoprime (M : ℤ) D := by
    obtain ⟨x, y, hxy⟩ := hcd
    exact ⟨x - y * j, y, by rw [hD]; linear_combination hxy⟩
  have hMK : IsCoprime ((M : ℤ) * K) D := IsCoprime.mul_left hcdD (by simpa [mul_comm] using hj)
  obtain ⟨x, y, hxy⟩ := hMK
  let δ : SL(2, ℤ) := ⟨!![y, -x; (M : ℤ) * K, D], by rw [Matrix.det_fin_two_of]; linear_combination hxy⟩
  have hinv00 : ((δ⁻¹) 0 0 : ℤ) = D := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp [δ]
  have hinv01 : ((δ⁻¹) 0 1 : ℤ) = x := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp [δ]
  have hinv10 : ((δ⁻¹) 1 0 : ℤ) = -((M : ℤ) * K) := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp [δ]
  have hinv11 : ((δ⁻¹) 1 1 : ℤ) = y := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp [δ]
  have e00 : ((g * δ⁻¹) 0 0 : ℤ) = g 0 0 * D - g 0 1 * ((M : ℤ) * K) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hinv00, hinv10]
    ring
  have e11 : ((g * δ⁻¹) 1 1 : ℤ) = g 1 0 * x + g 1 1 * y := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hinv01, hinv11]
  have e10 : ((g * δ⁻¹) 1 0 : ℤ) = g 1 0 * D - g 1 1 * ((M : ℤ) * K) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hinv00, hinv10]
    ring
  have h10 : ((g 1 0 : ℤ) : ZMod M) = 0 := by rw [hc']; push_cast; rw [ZMod.natCast_self, zero_mul]
  have hD' : ((D : ℤ) : ZMod M) = ((g 1 1 : ℤ) : ZMod M) := by
    rw [hD]; push_cast; rw [ZMod.natCast_self, mul_zero, add_zero]
  have hyD : ((y : ℤ) : ZMod M) * ((g 1 1 : ℤ) : ZMod M) = 1 := by
    have := congrArg (fun z : ℤ => (z : ZMod M)) hxy
    push_cast at this
    rw [ZMod.natCast_self, zero_mul, mul_zero, zero_add, hD'] at this
    exact this
  have had : ((g 0 0 : ℤ) : ZMod M) * ((g 1 1 : ℤ) : ZMod M) = 1 := by
    have := congrArg (fun z : ℤ => (z : ZMod M)) hdet
    push_cast at this
    rw [h10, mul_zero, sub_zero] at this
    exact this
  refine ⟨δ, ?_, ?_, ?_⟩
  · exact (mem_Gamma0_iff_dvd (M * K) δ).mpr ⟨1, by push_cast; simp [δ]⟩
  · show ((D : ℤ) : ZMod M) = ((g 1 1 : ℤ) : ZMod M)
    exact hD'
  · rw [Gamma1_mem]
    refine ⟨?_, ?_, ?_⟩
    · rw [e00]; push_cast; rw [hD', ZMod.natCast_self, zero_mul, mul_zero, sub_zero, had]
    · rw [e11]; push_cast; rw [h10, zero_mul, zero_add, mul_comm, hyD]
    · rw [e10]; push_cast; rw [h10, ZMod.natCast_self, zero_mul, zero_mul, mul_zero, sub_zero]

/-- The `Γ_H(M)` factorization through the two level-`M ℓ` / `M ℓ'`
intersections. -/
theorem exists_mul_eq_of_mem_GammaH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ ℓ' : ℕ)
    [NeZero ℓ] [NeZero ℓ'] (hcop : Nat.Coprime ℓ ℓ') {g : SL(2, ℤ)}
    (hg : g ∈ CohCarrier.GammaH M H) :
    ∃ a ∈ CohCarrier.GammaH M H ⊓ Gamma0 (M * ℓ),
      ∃ b ∈ CohCarrier.GammaH M H ⊓ Gamma0 (M * ℓ'), g = a * b := by
  obtain ⟨hg0, hgu⟩ := CohCarrier.mem_GammaH_iff.mp hg
  have hN : NeZero (ℓ * ℓ') := ⟨mul_ne_zero (NeZero.ne ℓ) (NeZero.ne ℓ')⟩
  obtain ⟨δ, hδ0, hδ11, hg1⟩ := exists_delta M (ℓ * ℓ') hg0
  have hδM : δ ∈ Gamma0 M := Gamma0_le_of_dvd (dvd_mul_right M (ℓ * ℓ')) hδ0
  have hδℓ : δ ∈ Gamma0 (M * ℓ) := Gamma0_le_of_dvd ⟨ℓ', by ring⟩ hδ0
  have hδℓ' : δ ∈ Gamma0 (M * ℓ') := Gamma0_le_of_dvd ⟨ℓ, by ring⟩ hδ0
  have hδH : δ ∈ CohCarrier.GammaH M H := by
    rw [CohCarrier.mem_GammaH_iff]
    refine ⟨hδM, ?_⟩
    have : CohCarrier.gamma0Units M ⟨δ, hδM⟩ = CohCarrier.gamma0Units M ⟨g, hg0⟩ := by
      apply Units.ext
      rw [CohCarrier.val_gamma0Units, CohCarrier.val_gamma0Units]
      exact hδ11
    rw [this]; exact hgu
  obtain ⟨a, ha, b, hb, hfac⟩ := exists_mul_eq_of_mem_Gamma1 M ℓ ℓ' hcop hg1
  refine ⟨a, Subgroup.mem_inf.mpr ⟨CohCarrier.Gamma1_le_GammaH M H ha.1, ha.2⟩, b * δ,
    Subgroup.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
  · exact mul_mem (CohCarrier.Gamma1_le_GammaH M H hb.1) hδH
  · exact mul_mem hb.2 hδℓ'
  · rw [← mul_assoc, ← hfac, inv_mul_cancel_right]

/-- The relative-index inequality used by the Hecke-compositum degree proof. -/
theorem relIndex_le_relIndex_infH (M : ℕ) (H : Subgroup (ZMod M)ˣ) (ℓ ℓ' : ℕ) [NeZero M]
    [NeZero ℓ] [NeZero ℓ'] (hcop : Nat.Coprime ℓ ℓ') :
    (CohCarrier.GammaH M H ⊓ Gamma0 (M * ℓ')).relIndex (CohCarrier.GammaH M H) ≤
      (CohCarrier.GammaH M H ⊓ Gamma0 (M * ℓ')).relIndex
        (CohCarrier.GammaH M H ⊓ Gamma0 (M * ℓ)) := by
  classical
  set B := CohCarrier.GammaH M H ⊓ Gamma0 (M * ℓ') with hB
  set A := CohCarrier.GammaH M H ⊓ Gamma0 (M * ℓ) with hA
  have hle : A ≤ CohCarrier.GammaH M H := inf_le_left
  let e := Subgroup.quotientSubgroupOfEmbeddingOfLE B hle
  have hsurj : Function.Surjective e := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨a, ha, b, hb, hgab⟩ := exists_mul_eq_of_mem_GammaH M H ℓ ℓ' hcop g.2
      refine ⟨QuotientGroup.mk ⟨a, ha⟩, ?_⟩
      rw [Subgroup.quotientSubgroupOfEmbeddingOfLE_apply_mk]
      apply QuotientGroup.eq.mpr
      rw [Subgroup.mem_subgroupOf]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion]
      rw [hgab, ← mul_assoc, inv_mul_cancel, one_mul]
      exact hb
  have hcard : Nat.card (↥A ⧸ B.subgroupOf A) =
      Nat.card (↥(CohCarrier.GammaH M H) ⧸ B.subgroupOf (CohCarrier.GammaH M H)) :=
    Nat.card_eq_of_bijective e ⟨e.injective, hsurj⟩
  show (B.subgroupOf (CohCarrier.GammaH M H)).index ≤ (B.subgroupOf A).index
  rw [Subgroup.index, Subgroup.index, hcard]

end Modular.Algebra

end

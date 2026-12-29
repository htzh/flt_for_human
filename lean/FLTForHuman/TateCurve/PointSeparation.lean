/-
  Auxiliary lemmas for the Tate-curve point-addition leaves: the
  `pointX`-separation factorization, the norm-window form of `OffLattice`,
  the two-torsion nonvanishing criterion, and roots-of-unity perturbation.
-/
module

public import FLTForHuman.TateCurve.AdditionAlgebra
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped NNReal
open IsUltrametricDist Filter
open Polynomial

namespace TateCurve

section NormOneHelpers

variable {K : Type*} [NontriviallyNormedField K]

theorem ne_zero_of_norm_eq_one {a : K} (ha : ‖a‖ = 1) : a ≠ 0 := by
  intro h
  rw [h, norm_zero] at ha
  exact zero_ne_one ha

theorem norm_eq_one_of_pow_eq_one {s : K} {n : ℕ} (hn : n ≠ 0) (hs : s ^ n = 1) :
    ‖s‖ = 1 := by
  have h1 : ‖s‖ ^ n = 1 := by rw [← norm_pow, hs, norm_one]
  rcases (pow_eq_one_iff_of_ne_zero hn).mp h1 with h | ⟨h, _⟩
  · exact h
  · exfalso
    have h2 := norm_nonneg s
    rw [h] at h2
    linarith

end NormOneHelpers

section NormWindow

variable {K : Type*} [NontriviallyNormedField K]
variable {q : K}

theorem offLattice_of_window (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a : K} {A B : ℤ}
    (hA : ‖q‖ ^ A < ‖a‖) (hB : ‖a‖ ≤ ‖q‖ ^ B)
    (hne : ∀ m : ℤ, B ≤ m → m < A → a ≠ q ^ m) : OffLattice q a := by
  intro n hn
  have hqpos : (0 : ℝ) < ‖q‖ := norm_pos_iff.mpr hq0
  have ha : a = q ^ (-n) := by
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_right hn
  have hnorm : ‖a‖ = ‖q‖ ^ (-n) := by rw [ha, norm_zpow]
  have h1 : -n < A := by
    by_contra h
    push Not at h
    have h2 : ‖q‖ ^ (-n) ≤ ‖q‖ ^ A :=
      zpow_le_zpow_right_of_le_one₀ hqpos hq.le h
    rw [← hnorm] at h2
    exact absurd (lt_of_lt_of_le hA h2) (lt_irrefl _)
  have h2 : B ≤ -n := by
    by_contra h
    push Not at h
    have h3 : ‖q‖ ^ B < ‖q‖ ^ (-n) :=
      zpow_lt_zpow_right_of_lt_one₀ hqpos hq h
    rw [← hnorm] at h3
    exact absurd (lt_of_le_of_lt hB h3) (lt_irrefl _)
  exact hne (-n) h2 h1 ha

theorem offLattice_of_annulus (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a : K}
    (hqa : ‖q‖ < ‖a‖) (ha1 : ‖a‖ ≤ 1) (ha : a ≠ 1) : OffLattice q a := by
  refine offLattice_of_window hq0 hq (A := 1) (B := 0) (by rwa [zpow_one]) (by rwa [zpow_zero]) ?_
  intro m h0 h1 h
  have hm : m = 0 := by omega
  rw [hm, zpow_zero] at h
  exact ha h

theorem offLattice_of_annulus_sq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a : K}
    (hqa : ‖q‖ ^ 2 < ‖a‖) (ha1 : ‖a‖ ≤ 1) (ha : a ≠ 1) (haq : a ≠ q) : OffLattice q a := by
  refine offLattice_of_window hq0 hq (A := 2) (B := 0) (by exact_mod_cast hqa)
    (by rwa [zpow_zero]) ?_
  intro m h0 h1 h
  rcases (show m = 0 ∨ m = 1 by omega) with hm | hm
  · rw [hm, zpow_zero] at h; exact ha h
  · rw [hm, zpow_one] at h; exact haq h

theorem offLattice_of_one_le (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a : K}
    (ha1 : 1 ≤ ‖a‖) (hqa : ‖a‖ < ‖q‖⁻¹) (ha : a ≠ 1) (haq : a ≠ q⁻¹) : OffLattice q a := by
  refine offLattice_of_window hq0 hq (A := 1) (B := -1)
    (by rw [zpow_one]; exact lt_of_lt_of_le hq ha1)
    (by rw [zpow_neg, zpow_one]; exact hqa.le) ?_
  intro m h0 h1 h
  rcases (show m = 0 ∨ m = -1 by omega) with hm | hm
  · rw [hm, zpow_zero] at h; exact ha h
  · rw [hm, zpow_neg, zpow_one] at h; exact haq h

theorem offLattice_of_norm_eq_one (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a : K} (ha : ‖a‖ = 1)
    (ha1 : a ≠ 1) : OffLattice q a :=
  offLattice_of_window hq0 hq (A := 1) (B := 0)
    (by rw [zpow_one]; simpa [ha] using hq)
    (by rw [zpow_zero]; exact ha.le) (by
      intro m h0 h1 h
      have hm : m = 0 := by omega
      rw [hm, zpow_zero] at h
      exact ha1 h)

section Nonsingular

variable [IsUltrametricDist K] [CompleteSpace K] [CharZero K]

theorem nonsingular_of_annulus (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) {a : K} (hqa : ‖q‖ < ‖a‖)
    (ha1 : ‖a‖ ≤ 1) (ha : a ≠ 1) : (curve q).toAffine.Nonsingular (pointX q a) (pointY q a) :=
  nonsingular_point hq0 hq (by
      intro h
      rw [h, norm_zero] at hqa
      exact (not_lt.mpr (norm_nonneg q)) hqa)
    (offLattice_of_annulus hq0 (by exact_mod_cast hq) hqa ha1 ha)

theorem nonsingular_of_norm_one (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) {a : K} (ha : ‖a‖ = 1)
    (ha1 : a ≠ 1) : (curve q).toAffine.Nonsingular (pointX q a) (pointY q a) :=
  nonsingular_point hq0 hq (ne_zero_of_norm_eq_one ha)
    (offLattice_of_norm_eq_one hq0 (by exact_mod_cast hq) ha ha1)

end Nonsingular

end NormWindow

section RootsOfUnity

theorem exists_pow_eq_one_forall_ne {L : Type*} [Field L] [IsAlgClosed L] [CharZero L]
    (l : List (L × L × ℕ)) (hl : ∀ t ∈ l, t.1 ≠ 0 ∧ t.2.2 ≠ 0) :
    ∃ s : L, ∃ n : ℕ, n ≠ 0 ∧ s ^ n = 1 ∧ ∀ t ∈ l, t.1 * s ^ t.2.2 ≠ t.2.1 := by
  classical
  let P : L[X] := (l.map fun t => C t.1 * X ^ t.2.2 - C t.2.1).prod
  have hfac : ∀ t ∈ l, (C t.1 * X ^ t.2.2 - C t.2.1 : L[X]) ≠ 0 := by
    intro t ht h
    have h2 := congrArg (fun p : L[X] => p.coeff t.2.2) h
    simp only [coeff_sub, coeff_C_mul, coeff_X_pow, ite_true, mul_one, coeff_C, (hl t ht).2,
      ite_false, sub_zero, coeff_zero] at h2
    exact (hl t ht).1 h2
  have hP : P ≠ 0 := by
    refine List.prod_ne_zero fun h0 => ?_
    obtain ⟨t, ht, ht0⟩ := List.mem_map.mp h0
    exact hfac t ht ht0
  let B : Finset L := P.roots.toFinset
  set n : ℕ := B.card + 1 with hn
  have hn0 : n ≠ 0 := Nat.succ_ne_zero _
  have : NeZero (n : L) := NeZero.charZero
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L n
  have hcard : B.card < (Polynomial.nthRootsFinset n (1 : L)).card := by
    rw [hζ.card_nthRootsFinset]
    omega
  obtain ⟨s, hs, hsB⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hn0)] at hs
  refine ⟨s, n, hn0, hs, fun t ht h => hsB ?_⟩
  rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def, eval_list_prod, List.prod_eq_zero_iff,
    List.map_map, List.mem_map]
  refine ⟨t, ht, ?_⟩
  simp only [Function.comp_apply, eval_sub, eval_mul, eval_C, eval_pow, eval_X, h, sub_self]

end RootsOfUnity

section Factorization

variable {K : Type*} [NontriviallyNormedField K]
variable {q u v : K}

noncomputable def xPairNum (u v : K) (d : ℕ) : K :=
  (d : K) * (∑ k ∈ Finset.range d, u ^ k * v ^ (d - 1 - k)) *
    (∑ j ∈ Finset.range d, (u * v) ^ j)

noncomputable def xPairCoeff (u v : K) (M : ℕ) : K :=
  (∑ d ∈ M.divisors, xPairNum u v d * (u * v) ^ (M - d)) / (u * v) ^ M

lemma xfun_sub_xfun (hu1 : u ≠ 1) (hv1 : v ≠ 1) :
    xfun u - xfun v = (u - v) * (1 - u * v) * ((1 - u) ^ 2 * (1 - v) ^ 2)⁻¹ := by
  have h1u : (1 : K) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
  have h1v : (1 : K) - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv1)
  rw [xfun, xfun]
  field_simp
  ring

lemma xDivTerm_sub_mul (hu0 : u ≠ 0) (hv0 : v ≠ 0) (d : ℕ) :
    (xDivTerm u d - xDivTerm v d) * (u * v) ^ d =
      -((u - v) * (1 - u * v)) * xPairNum u v d := by
  have hu' : u⁻¹ ^ d * (u * v) ^ d = v ^ d := by
    rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
  have hv' : v⁻¹ ^ d * (u * v) ^ d = u ^ d := by
    rw [← mul_pow, mul_comm u v, ← mul_assoc, inv_mul_cancel₀ hv0, one_mul]
  have hS : (∑ k ∈ Finset.range d, u ^ k * v ^ (d - 1 - k)) * (u - v) = u ^ d - v ^ d :=
    geom_sum₂_mul u v d
  have hT : (∑ j ∈ Finset.range d, (u * v) ^ j) * (u * v - 1) = (u * v) ^ d - 1 :=
    geom_sum_mul (u * v) d
  have step1 : (xDivTerm u d - xDivTerm v d) * (u * v) ^ d =
      (d : K) * ((u ^ d - v ^ d) * ((u * v) ^ d - 1)) := by
    rw [xDivTerm, xDivTerm]
    linear_combination ((d : K)) * hu' - (d : K) * hv'
  rw [step1, xPairNum, ← hS, ← hT]
  ring

lemma xCoeff_sub_xCoeff (hu0 : u ≠ 0) (hv0 : v ≠ 0) {M : ℕ} (hM : M ≠ 0) :
    xCoeff u M - xCoeff v M = -((u - v) * (1 - u * v)) * xPairCoeff u v M := by
  have hB : ((u * v) ^ M : K) ≠ 0 := pow_ne_zero M (mul_ne_zero hu0 hv0)
  rw [xPairCoeff, ← mul_div_assoc, eq_div_iff hB, xCoeff, xCoeff, ← Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdM : d ≤ M := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) (Nat.mem_divisors.mp hd).1
  have hsplit : (u * v) ^ M = (u * v) ^ d * (u * v) ^ (M - d) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit, ← mul_assoc, xDivTerm_sub_mul hu0 hv0 d, mul_assoc]

end Factorization

section FactorizationNorm

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {q u v : K}

omit [CompleteSpace K] in
lemma norm_xPairNum_le (hu1 : ‖u‖ ≤ 1) (hv1 : ‖v‖ ≤ 1) (d : ℕ) : ‖xPairNum u v d‖ ≤ 1 := by
  have huv1 : ‖u * v‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg v) hu1).trans hv1
  have hS : ‖∑ k ∈ Finset.range d, u ^ k * v ^ (d - 1 - k)‖ ≤ 1 := by
    refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
    rw [norm_mul, norm_pow, norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg v) _)
      (pow_le_one₀ (norm_nonneg u) hu1)).trans (pow_le_one₀ (norm_nonneg v) hv1)
  have hT : ‖∑ j ∈ Finset.range d, (u * v) ^ j‖ ≤ 1 := by
    refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) huv1
  calc ‖xPairNum u v d‖ = ‖(d : K)‖ * ‖∑ k ∈ Finset.range d, u ^ k * v ^ (d - 1 - k)‖ *
        ‖∑ j ∈ Finset.range d, (u * v) ^ j‖ := by
        rw [xPairNum, norm_mul, norm_mul]
    _ ≤ 1 * 1 * 1 :=
        mul_le_mul (mul_le_mul (norm_natCast_le_one K d) hS (norm_nonneg _) zero_le_one) hT
          (norm_nonneg _) (by norm_num)
    _ = 1 := by norm_num

omit [CompleteSpace K] in
lemma norm_xPairCoeff_le (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu1 : ‖u‖ ≤ 1) (hv1 : ‖v‖ ≤ 1) (M : ℕ) :
    ‖xPairCoeff u v M‖ ≤ (‖u * v‖⁻¹) ^ M := by
  have huv0 : ‖u * v‖ ≠ 0 := norm_ne_zero_iff.mpr (mul_ne_zero hu0 hv0)
  have huv1 : ‖u * v‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg v) hu1).trans hv1
  have hpos : (0 : ℝ) < ‖u * v‖ ^ M := pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm huv0)) M
  have hA : ‖∑ d ∈ M.divisors, xPairNum u v d * (u * v) ^ (M - d)‖ ≤ 1 := by
    refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun d _ => ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
      (norm_xPairNum_le hu1 hv1 d)).trans (pow_le_one₀ (norm_nonneg _) huv1)
  rw [xPairCoeff, norm_div, norm_pow, div_le_iff₀ hpos, inv_pow,
    inv_mul_cancel₀ (ne_of_gt hpos)]
  exact hA

lemma summable_xCoeff_mul_pow (hq : ‖q‖₊ < 1) (hqu : ‖q * u‖₊ < 1) (hqu' : ‖q * u⁻¹‖₊ < 1) :
    Summable (fun N : ℕ => xCoeff u (N + 1) * q ^ (N + 1)) := by
  have hC1 : (1 : ℝ) ≤ growthBound u := one_le_growthBound u
  have hr : ‖q‖ * growthBound u < 1 := norm_mul_growthBound_lt_one hq hqu hqu'
  have hr0 : (0 : ℝ) ≤ ‖q‖ * growthBound u :=
    mul_nonneg (norm_nonneg q) (zero_le_one.trans hC1)
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun N => norm_nonneg _) (fun N => ?_)
    ((summable_geometric_of_lt_one hr0 hr).mul_left (‖q‖ * growthBound u))
  rw [norm_mul, norm_pow]
  have h1 : ‖xCoeff u (N + 1)‖ ≤ growthBound u ^ (N + 1) := by
    refine norm_sum_le_of_forall_le_of_nonneg
      (pow_nonneg (zero_le_one.trans hC1) _) fun d hd => ?_
    have hdM : d ≤ N + 1 := Nat.le_of_dvd (Nat.succ_pos N) (Nat.mem_divisors.mp hd).1
    exact (norm_xDivTerm_le u d).trans (pow_le_pow_right₀ hC1 hdM)
  calc ‖xCoeff u (N + 1)‖ * ‖q‖ ^ (N + 1)
      ≤ growthBound u ^ (N + 1) * ‖q‖ ^ (N + 1) :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg q) _)
    _ = (‖q‖ * growthBound u) ^ (N + 1) := by rw [← mul_pow]; ring_nf
    _ = (‖q‖ * growthBound u) * (‖q‖ * growthBound u) ^ N := by rw [pow_succ]; ring

omit [CompleteSpace K] in
lemma norm_tsum_xPairCoeff_le (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu1 : ‖u‖ ≤ 1) (hv1 : ‖v‖ ≤ 1)
    (huv : ‖q‖ < ‖u * v‖) :
    ‖∑' N : ℕ, xPairCoeff u v (N + 1) * q ^ (N + 1)‖ ≤ ‖q‖ / ‖u * v‖ := by
  have huvpos : (0 : ℝ) < ‖u * v‖ := norm_pos_iff.mpr (mul_ne_zero hu0 hv0)
  have hr0 : (0 : ℝ) ≤ ‖q‖ / ‖u * v‖ := div_nonneg (norm_nonneg q) (norm_nonneg _)
  have hr1 : ‖q‖ / ‖u * v‖ ≤ 1 := le_of_lt ((div_lt_one huvpos).mpr huv)
  refine norm_tsum_le_of_forall_le_of_nonneg hr0 fun N => ?_
  rw [norm_mul, norm_pow]
  calc ‖xPairCoeff u v (N + 1)‖ * ‖q‖ ^ (N + 1)
      ≤ (‖u * v‖⁻¹) ^ (N + 1) * ‖q‖ ^ (N + 1) :=
        mul_le_mul_of_nonneg_right (norm_xPairCoeff_le hu0 hv0 hu1 hv1 (N + 1))
          (pow_nonneg (norm_nonneg q) _)
    _ = (‖q‖ / ‖u * v‖) ^ (N + 1) := by
        rw [← mul_pow]
        congr 1
        rw [div_eq_mul_inv, mul_comm]
    _ ≤ ‖q‖ / ‖u * v‖ := pow_le_of_le_one hr0 hr1 (Nat.succ_ne_zero N)

theorem pointX_sub_pointX_factor (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu : OffLattice q u) (hv : OffLattice q v) (hu1 : ‖u‖ ≤ 1) (hv1 : ‖v‖ ≤ 1)
    (huv : ‖q‖ < ‖u * v‖) :
    pointX q u - pointX q v =
      (u - v) * (1 - u * v) *
        (((1 - u) ^ 2 * (1 - v) ^ 2)⁻¹ - ∑' N : ℕ, xPairCoeff u v (N + 1) * q ^ (N + 1)) := by
  have hqR : ‖q‖ < 1 := by exact_mod_cast hq
  have hunorm : ‖q‖ < ‖u‖ := lt_of_lt_of_le huv (by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg u) hv1)
  have hvnorm : ‖q‖ < ‖v‖ := lt_of_lt_of_le huv (by
    rw [norm_mul, mul_comm]
    exact mul_le_of_le_one_right (norm_nonneg v) hu1)
  have hqu : ‖q * u‖₊ < 1 := by
    have h : ‖q * u‖ < 1 := lt_of_le_of_lt
      (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg q) hu1) hqR
    exact_mod_cast h
  have hqu' : ‖q * u⁻¹‖₊ < 1 := by
    have hupos : (0 : ℝ) < ‖u‖ := norm_pos_iff.mpr hu0
    have h : ‖q * u⁻¹‖ < 1 := by
      rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one hupos]
      exact hunorm
    exact_mod_cast h
  have hqv : ‖q * v‖₊ < 1 := by
    have h : ‖q * v‖ < 1 := lt_of_le_of_lt
      (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg q) hv1) hqR
    exact_mod_cast h
  have hqv' : ‖q * v⁻¹‖₊ < 1 := by
    have hvpos : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv0
    have h : ‖q * v⁻¹‖ < 1 := by
      rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one hvpos]
      exact hvnorm
    exact_mod_cast h

  have hu1' : u ≠ 1 := by
    have := hu 0
    rwa [zpow_zero, one_mul] at this
  have hv1' : v ≠ 1 := by
    have := hv 0
    rwa [zpow_zero, one_mul] at this
  have hsum_u : Summable (fun N : ℕ => xCoeff u (N + 1) * q ^ (N + 1)) :=
    summable_xCoeff_mul_pow hq hqu hqu'
  have hsum_v : Summable (fun N : ℕ => xCoeff v (N + 1) * q ^ (N + 1)) :=
    summable_xCoeff_mul_pow hq hqv hqv'
  have hxfun : xfun u - xfun v = (u - v) * (1 - u * v) * ((1 - u) ^ 2 * (1 - v) ^ 2)⁻¹ :=
    xfun_sub_xfun hu1' hv1'
  have htails : (∑' N : ℕ, xCoeff u (N + 1) * q ^ (N + 1)) -
      (∑' N : ℕ, xCoeff v (N + 1) * q ^ (N + 1)) =
      -((u - v) * (1 - u * v)) * ∑' N : ℕ, xPairCoeff u v (N + 1) * q ^ (N + 1) := by
    rw [← Summable.tsum_sub hsum_u hsum_v, ← tsum_mul_left]
    refine tsum_congr fun N => ?_
    rw [← sub_mul, xCoeff_sub_xCoeff hu0 hv0 (Nat.succ_ne_zero N), mul_assoc]
  rw [pointX_qExpansion hq0 hq hu0 hu hqu hqu', pointX_qExpansion hq0 hq hv0 hv hqv hqv']
  calc (xfun u + ∑' N : ℕ, xCoeff u (N + 1) * q ^ (N + 1)) -
        (xfun v + ∑' N : ℕ, xCoeff v (N + 1) * q ^ (N + 1))
      = (xfun u - xfun v) + ((∑' N : ℕ, xCoeff u (N + 1) * q ^ (N + 1)) -
          (∑' N : ℕ, xCoeff v (N + 1) * q ^ (N + 1))) := by ring
    _ = (u - v) * (1 - u * v) * ((1 - u) ^ 2 * (1 - v) ^ 2)⁻¹ +
          (-((u - v) * (1 - u * v)) * ∑' N : ℕ, xPairCoeff u v (N + 1) * q ^ (N + 1)) := by
        rw [hxfun, htails]
    _ = (u - v) * (1 - u * v) *
          (((1 - u) ^ 2 * (1 - v) ^ 2)⁻¹ -
            ∑' N : ℕ, xPairCoeff u v (N + 1) * q ^ (N + 1)) := by ring

theorem eq_or_mul_eq_one_of_pointX_eq (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu : OffLattice q u) (hv : OffLattice q v) (hu1 : ‖u‖ ≤ 1) (hv1 : ‖v‖ ≤ 1)
    (huv : ‖q‖ < ‖u * v‖) (hX : pointX q u = pointX q v) :
    u = v ∨ u * v = 1 := by
  have hu1' : u ≠ 1 := by
    have := hu 0
    rwa [zpow_zero, one_mul] at this
  have hv1' : v ≠ 1 := by
    have := hv 0
    rwa [zpow_zero, one_mul] at this
  have h1u : (1 : K) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1')
  have h1v : (1 : K) - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv1')

  have hG : ((1 - u) ^ 2 * (1 - v) ^ 2)⁻¹ -
      (∑' N : ℕ, xPairCoeff u v (N + 1) * q ^ (N + 1)) ≠ 0 := by
    intro h0
    have hmain_ne : ((1 - u) ^ 2 * (1 - v) ^ 2 : K) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 h1u) (pow_ne_zero 2 h1v)
    have h1u_le : ‖(1 : K) - u‖ ≤ 1 := by
      have h := nnnorm_add_le_max (1 : K) (-u)
      rw [nnnorm_neg, nnnorm_one, ← sub_eq_add_neg] at h
      have hu1'' : ‖u‖₊ ≤ 1 := by exact_mod_cast hu1
      have h2 : ‖(1 : K) - u‖₊ ≤ 1 := h.trans (max_le le_rfl hu1'')
      exact_mod_cast h2
    have h1v_le : ‖(1 : K) - v‖ ≤ 1 := by
      have h := nnnorm_add_le_max (1 : K) (-v)
      rw [nnnorm_neg, nnnorm_one, ← sub_eq_add_neg] at h
      have hv1'' : ‖v‖₊ ≤ 1 := by exact_mod_cast hv1
      have h2 : ‖(1 : K) - v‖₊ ≤ 1 := h.trans (max_le le_rfl hv1'')
      exact_mod_cast h2
    have hle : ‖((1 - u) ^ 2 * (1 - v) ^ 2 : K)‖ ≤ 1 := by
      rw [norm_mul, norm_pow, norm_pow]
      exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
        (pow_le_one₀ (norm_nonneg _) h1u_le)).trans (pow_le_one₀ (norm_nonneg _) h1v_le)
    have htail : ‖∑' N : ℕ, xPairCoeff u v (N + 1) * q ^ (N + 1)‖ ≤ ‖q‖ / ‖u * v‖ :=
      norm_tsum_xPairCoeff_le hu0 hv0 hu1 hv1 huv
    have hlt : ‖q‖ / ‖u * v‖ < 1 :=
      (div_lt_one (norm_pos_iff.mpr (mul_ne_zero hu0 hv0))).mpr huv
    have heq : (((1 - u) ^ 2 * (1 - v) ^ 2 : K))⁻¹ =
        ∑' N : ℕ, xPairCoeff u v (N + 1) * q ^ (N + 1) := sub_eq_zero.mp h0

    have hone : (1 : K) = ((1 - u) ^ 2 * (1 - v) ^ 2) *
        ∑' N : ℕ, xPairCoeff u v (N + 1) * q ^ (N + 1) := by
      rw [← heq, mul_inv_cancel₀ hmain_ne]
    have hnorm1 : (1 : ℝ) = ‖((1 - u) ^ 2 * (1 - v) ^ 2 : K)‖ *
        ‖∑' N : ℕ, xPairCoeff u v (N + 1) * q ^ (N + 1)‖ := by
      rw [← norm_mul, ← hone, norm_one]
    nlinarith [norm_nonneg ((1 - u) ^ 2 * (1 - v) ^ 2 : K),
      norm_nonneg (∑' N : ℕ, xPairCoeff u v (N + 1) * q ^ (N + 1))]

  have hfact := pointX_sub_pointX_factor hq0 hq hu0 hv0 hu hv hu1 hv1 huv
  rw [hX, sub_self] at hfact
  have h0 : (u - v) * (1 - u * v) = 0 := by
    rcases mul_eq_zero.mp hfact.symm with h | h
    · exact h
    · exact absurd h hG
  rcases mul_eq_zero.mp h0 with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h).symm

theorem pointX_ne_of_norm_one (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) {a b : K}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b)
    (hab1 : a * b ≠ 1) : pointX q a ≠ pointX q b := by
  intro hX
  have hq1 : ‖q‖ < 1 := by exact_mod_cast hq
  rcases eq_or_mul_eq_one_of_pointX_eq hq0 hq (ne_zero_of_norm_eq_one ha)
      (ne_zero_of_norm_eq_one hb) (offLattice_of_norm_eq_one hq0 hq1 ha ha1)
      (offLattice_of_norm_eq_one hq0 hq1 hb hb1) ha.le hb.le
      (by rw [norm_mul, ha, hb, one_mul]; exact hq1) hX with h | h
  · exact hab h
  · exact hab1 h

end FactorizationNorm

section FactorizationCharZero

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {q u v : K}

theorem eq_or_of_pointX_eq (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) {a b : K}
    (hqa : ‖q‖ < ‖a‖) (ha1 : ‖a‖ ≤ 1) (hqb : ‖q‖ < ‖b‖) (hb1 : ‖b‖ ≤ 1)
    (ha : OffLattice q a) (hb : OffLattice q b) (hside : ‖q‖ < ‖a * b‖ ∨ ‖a‖ ≠ ‖b‖)
    (hX : pointX q a = pointX q b) : a = b ∨ a * b = 1 ∨ a * b = q := by
  have hq1 : ‖q‖ < 1 := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < ‖q‖ := norm_pos_iff.mpr hq0
  have ha0 : a ≠ 0 := by
    intro h; rw [h, norm_zero] at hqa
    exact (not_lt.mpr (norm_nonneg q)) hqa
  have hb0 : b ≠ 0 := by
    intro h; rw [h, norm_zero] at hqb
    exact (not_lt.mpr (norm_nonneg q)) hqb
  have hapos : (0 : ℝ) < ‖a‖ := norm_pos_iff.mpr ha0
  have hbpos : (0 : ℝ) < ‖b‖ := norm_pos_iff.mpr hb0
  rcases hside with hside | hside
  · rcases eq_or_mul_eq_one_of_pointX_eq hq0 hq ha0 hb0 ha hb ha1 hb1 hside hX with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases lt_or_gt_of_ne hside with hlt | hlt
    · set a' : K := q * a⁻¹ with ha'
      have ha'0 : a' ≠ 0 := mul_ne_zero hq0 (inv_ne_zero ha0)
      have ha'off : OffLattice q a' := OffLattice.q_mul hq0 (OffLattice.inv hq0 ha)
      have hna' : ‖a'‖ = ‖q‖ * ‖a‖⁻¹ := by rw [ha', norm_mul, norm_inv]
      have ha'1 : ‖a'‖ ≤ 1 := by
        rw [hna', ← div_eq_mul_inv, div_le_one hapos]; exact hqa.le
      have hside' : ‖q‖ < ‖a' * b‖ := by
        rw [norm_mul, hna', mul_assoc, lt_mul_iff_one_lt_right hqpos, ← div_eq_inv_mul,
          one_lt_div hapos]
        exact hlt
      have hX' : pointX q a' = pointX q b := by
        rw [ha', pointX_q_mul hq0, pointX_inv hq0 ha0 ha]; exact hX
      rcases eq_or_mul_eq_one_of_pointX_eq hq0 hq ha'0 hb0 ha'off hb ha'1 hb1 hside' hX' with h | h
      · right; right
        rw [← h, ha']
        rw [mul_comm q a⁻¹, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
      · exfalso
        have hb' : b = a * q⁻¹ := by
          have h2 : a * q⁻¹ * (q * a⁻¹ * b) = a * q⁻¹ * 1 := by rw [← ha', h]
          rw [mul_one] at h2
          rw [← h2]; field_simp
        have hnb : ‖b‖ = ‖a‖ * ‖q‖⁻¹ := by rw [hb', norm_mul, norm_inv]
        have h3 : 1 < ‖a‖ * ‖q‖⁻¹ := by
          rw [← div_eq_mul_inv, one_lt_div hqpos]; exact hqa
        rw [← hnb] at h3
        exact absurd (lt_of_lt_of_le h3 hb1) (lt_irrefl _)
    · set b' : K := q * b⁻¹ with hb'
      have hb'0 : b' ≠ 0 := mul_ne_zero hq0 (inv_ne_zero hb0)
      have hb'off : OffLattice q b' := OffLattice.q_mul hq0 (OffLattice.inv hq0 hb)
      have hnb' : ‖b'‖ = ‖q‖ * ‖b‖⁻¹ := by rw [hb', norm_mul, norm_inv]
      have hb'1 : ‖b'‖ ≤ 1 := by
        rw [hnb', ← div_eq_mul_inv, div_le_one hbpos]; exact hqb.le
      have hside' : ‖q‖ < ‖a * b'‖ := by
        rw [norm_mul, hnb', mul_comm ‖a‖, mul_assoc, lt_mul_iff_one_lt_right hqpos,
          ← div_eq_inv_mul, one_lt_div hbpos]
        exact hlt
      have hX' : pointX q a = pointX q b' := by
        rw [hb', pointX_q_mul hq0, pointX_inv hq0 hb0 hb]; exact hX
      rcases eq_or_mul_eq_one_of_pointX_eq hq0 hq ha0 hb'0 ha hb'off ha1 hb'1 hside' hX' with h | h
      · right; right
        rw [h, hb', mul_assoc, inv_mul_cancel₀ hb0, mul_one]
      · exfalso
        have hbb : b = a * q := by
          have h2 : a * (q * b⁻¹) * b = 1 * b := by rw [← hb', h]
          rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hb0, mul_one, one_mul] at h2
          exact h2.symm
        have hnb : ‖b‖ ≤ ‖q‖ := by
          rw [hbb, norm_mul]
          calc ‖a‖ * ‖q‖ ≤ 1 * ‖q‖ := mul_le_mul_of_nonneg_right ha1 hqpos.le
            _ = ‖q‖ := one_mul _
        exact absurd (lt_of_lt_of_le hqb hnb) (lt_irrefl _)

end FactorizationCharZero

end TateCurve

namespace WeierstrassCurve

section Bezout

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

def bezF (x : F) : F :=
  (8 * W.b₂ ^ 3 * W.b₆ - 8 * W.b₂ ^ 2 * W.b₄ ^ 2 + 16 * W.b₂ ^ 2 * W.b₈ -
      336 * W.b₂ * W.b₄ * W.b₆ + 288 * W.b₄ ^ 3 - 384 * W.b₄ * W.b₈ + 1296 * W.b₆ ^ 2) * x ^ 2 +
    (2 * W.b₂ ^ 4 * W.b₆ - 2 * W.b₂ ^ 3 * W.b₄ ^ 2 - 80 * W.b₂ ^ 2 * W.b₄ * W.b₆ +
      72 * W.b₂ * W.b₄ ^ 3 + 32 * W.b₂ * W.b₄ * W.b₈ + 360 * W.b₂ * W.b₆ ^ 2 -
      144 * W.b₄ ^ 2 * W.b₆ - 576 * W.b₆ * W.b₈) * x +
    (-W.b₂ ^ 4 * W.b₈ + 5 * W.b₂ ^ 3 * W.b₄ * W.b₆ - 4 * W.b₂ ^ 2 * W.b₄ ^ 3 +
      48 * W.b₂ ^ 2 * W.b₄ * W.b₈ + W.b₂ ^ 2 * W.b₆ ^ 2 - 204 * W.b₂ * W.b₄ ^ 2 * W.b₆ -
      176 * W.b₂ * W.b₆ * W.b₈ + 144 * W.b₄ ^ 4 - 384 * W.b₄ ^ 2 * W.b₈ +
      864 * W.b₄ * W.b₆ ^ 2 + 256 * W.b₈ ^ 2)

def bezG (x : F) : F :=
  (-2 * W.b₂ ^ 3 * W.b₆ + 2 * W.b₂ ^ 2 * W.b₄ ^ 2 - 4 * W.b₂ ^ 2 * W.b₈ +
      84 * W.b₂ * W.b₄ * W.b₆ - 72 * W.b₄ ^ 3 + 96 * W.b₄ * W.b₈ - 324 * W.b₆ ^ 2) * x ^ 3 +
    (W.b₂ ^ 3 * W.b₈ - W.b₂ ^ 2 * W.b₄ * W.b₆ - 32 * W.b₂ * W.b₄ * W.b₈ - 9 * W.b₂ * W.b₆ ^ 2 +
      36 * W.b₄ ^ 2 * W.b₆ + 144 * W.b₆ * W.b₈) * x ^ 2 +
    (2 * W.b₂ ^ 3 * W.b₄ * W.b₆ - 2 * W.b₂ ^ 2 * W.b₄ ^ 3 + 2 * W.b₂ ^ 2 * W.b₄ * W.b₈ +
      2 * W.b₂ ^ 2 * W.b₆ ^ 2 - 84 * W.b₂ * W.b₄ ^ 2 * W.b₆ + 8 * W.b₂ * W.b₆ * W.b₈ +
      72 * W.b₄ ^ 4 - 48 * W.b₄ ^ 2 * W.b₈ + 270 * W.b₄ * W.b₆ ^ 2 - 64 * W.b₈ ^ 2) * x +
    (-W.b₂ ^ 3 * W.b₄ * W.b₈ + 4 * W.b₂ ^ 3 * W.b₆ ^ 2 - 3 * W.b₂ ^ 2 * W.b₄ ^ 2 * W.b₆ +
      7 * W.b₂ ^ 2 * W.b₆ * W.b₈ + 36 * W.b₂ * W.b₄ ^ 2 * W.b₈ - 162 * W.b₂ * W.b₄ * W.b₆ ^ 2 +
      16 * W.b₂ * W.b₈ ^ 2 + 108 * W.b₄ ^ 3 * W.b₆ - 432 * W.b₄ * W.b₆ * W.b₈ +
      729 * W.b₆ ^ 3)

theorem bezout_Φ_two_Ψ₂Sq (x : F) :
    W.bezF x * (W.Φ 2).eval x + W.bezG x * W.Ψ₂Sq.eval x = W.Δ ^ 2 := by
  rw [bezF, bezG, WeierstrassCurve.Affine.eval_Φ_two (W := W),
    WeierstrassCurve.Affine.eval_Ψ₂Sq (W := W)]
  simp only [WeierstrassCurve.Δ]
  linear_combination (-12 * W.b₂ ^ 2 * W.b₄ * W.b₈ - 4 * W.b₂ ^ 2 * W.b₆ ^ 2 +
    80 * W.b₂ * W.b₄ ^ 2 * W.b₆ + 32 * W.b₂ * W.b₆ * W.b₈ - 64 * W.b₄ ^ 4 +
    112 * W.b₄ ^ 2 * W.b₈ - 324 * W.b₄ * W.b₆ ^ 2 - 64 * W.b₈ ^ 2) * W.b_relation

theorem Δ_sq_eq_zero_of_eval_eq_zero {x : F} (hΦ : (W.Φ 2).eval x = 0)
    (hΨ : W.Ψ₂Sq.eval x = 0) : W.Δ ^ 2 = 0 := by
  rw [← W.bezout_Φ_two_Ψ₂Sq x, hΦ, hΨ, mul_zero, mul_zero, add_zero]

end Bezout

end WeierstrassCurve

namespace TateCurve

section TwoTorsion

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] [DecidableEq K]
variable {q u : K}

omit [CharZero K] in
lemma two_nsmul_point_ne_zero_of_dbl_at
    (hdbl : pointX q (u ^ 2) * ((curve q).Ψ₂Sq).eval (pointX q u) =
        ((curve q).Φ 2).eval (pointX q u))
    (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1)
    (hns : (curve q).toAffine.Nonsingular (pointX q u) (pointY q u)) :
    (2 : ℕ) • (WeierstrassCurve.Affine.Point.some (pointX q u) (pointY q u) hns :
      (curve q).toAffine.Point) ≠ 0 := by
  intro h2
  rw [two_nsmul] at h2
  by_cases hy : pointY q u = (curve q).toAffine.negY (pointX q u) (pointY q u)
  · have hΨ : ((curve q).toAffine.Ψ₂Sq).eval (pointX q u) = 0 := by
      have hsq := WeierstrassCurve.Affine.sq_sub_negY_eq_eval_Ψ₂Sq
        (W := (curve q).toAffine) hns.left
      have h0 : pointY q u - (curve q).toAffine.negY (pointX q u) (pointY q u) = 0 :=
        sub_eq_zero.mpr hy
      rw [h0] at hsq
      simpa using hsq.symm
    have hΦ : (((curve q).toAffine.Φ 2)).eval (pointX q u) = 0 := by
      have hser : pointX q (u ^ 2) * ((curve q).toAffine.Ψ₂Sq).eval (pointX q u) =
          (((curve q).toAffine.Φ 2)).eval (pointX q u) := hdbl
      rw [hΨ, mul_zero] at hser
      exact hser.symm
    have hΔ : (curve q).Δ ^ 2 = 0 :=
      WeierstrassCurve.Δ_sq_eq_zero_of_eval_eq_zero (W := curve q) hΦ hΨ
    exact pow_ne_zero 2 (Δ_ne_zero hq0 hq) hΔ
  · rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy] at h2
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ h2

omit [CharZero K] in
lemma two_nsmul_point_ne_zero_of_dbl
    (hdbl : ∀ u : K, u ≠ 0 → OffLattice q u → OffLattice q (u ^ 2) →
      pointX q (u ^ 2) * ((curve q).Ψ₂Sq).eval (pointX q u) =
        ((curve q).Φ 2).eval (pointX q u))
    (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1)
    (hu0 : u ≠ 0) (hu : OffLattice q u) (hu2 : OffLattice q (u ^ 2))
    (hns : (curve q).toAffine.Nonsingular (pointX q u) (pointY q u)) :
    (2 : ℕ) • (WeierstrassCurve.Affine.Point.some (pointX q u) (pointY q u) hns :
      (curve q).toAffine.Point) ≠ 0 :=
  two_nsmul_point_ne_zero_of_dbl_at (hdbl u hu0 hu hu2) hq0 hq hns

omit [CharZero K] in
lemma two_nsmul_point_ne_zero (hyps : SymAddHyps q) (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1)
    (hu0 : u ≠ 0) (hu : OffLattice q u) (hu2 : OffLattice q (u ^ 2))
    (hns : (curve q).toAffine.Nonsingular (pointX q u) (pointY q u)) :
    (2 : ℕ) • (WeierstrassCurve.Affine.Point.some (pointX q u) (pointY q u) hns :
      (curve q).toAffine.Point) ≠ 0 :=
  two_nsmul_point_ne_zero_of_dbl hyps.dbl hq0 hq hu0 hu hu2 hns

end TwoTorsion

end TateCurve

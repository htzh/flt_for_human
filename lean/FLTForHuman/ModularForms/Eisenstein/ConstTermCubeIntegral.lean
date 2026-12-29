/-
  The constant term of the weight-three Eisenstein series at the cusp `∞` is
  non-zero and integral up to powers of the level:

      `(∑' d : {d : ℤ // d ≡ 1 (N)}, d ^ (-3)) ≠ 0` for `N ≥ 3`, and for some `a`,
      `N ^ a * (2 / (2 π i)^3) * ∑' …` and its inverse are both integral over `ℤ`.

  The port of the pin leaf
  `EisensteinSeries.tsum_inv_cube_congr_one_ne_zero_and_exists_isIntegral`
  (`P2M/Sol/S_EisensteinSeries_tsum_inv_cube_congr_one_ne_zero_and_exists_isIntegral.lean`
  — 212 pin lines; the pin's `S_` development is `namespace EisensteinSeries.ConstTermSol`,
  kept here under the pin's own namespaces and its short names untouched), together
  with the statement of its `Theorems/` wrapper.

  It is a faithful transcription: no statement is weakened, no route is generalised,
  and the pin's proofs are carried verbatim (`spec/check_port.py` diffs every public
  declaration below against the two files named here).

  The mathematics: the residue class `1 mod N` is picked out by the root of unity
  `w = stdAddChar (-1)`, and the twisted power sum of
  `ZMod.tsum_intCast_pow_inv_eq_sum_bernoulliFun` (module
  `FLTForHuman/NumberTheory/ZModPowerTsum.lean`) evaluates it through the periodised
  Bernoulli polynomial `B₃ (t) = t³ - 3/2 t² + 1/2 t`. Writing
  `S₃ = ∑_{r < N} w^r r (2r - N) (r - N)`, summation by parts three times
  (`one_sub_mul_sum_pow_mul`, the telescoping identity `key_identity`) gives
  `S₃ = -6 N w (1 + w) / (1 - w)³`, so the constant term is
  `w (1 + w) / (N³ (1 - w)³)`. That is non-zero, and both it and its inverse are
  integral because `w` is a root of unity (`mem_integralClosure_of_pow_eq_one`) and
  `N = (1 - w) * c`, `N = (1 + w) * (1 - w) * c'` clear the denominators
  (`natCast_eq_one_sub_mul` applied to `w` and to `w ^ 2`).

  Assumes: `FLTForHuman.NumberTheory.ZModPowerTsum` (the twisted Bernoulli sum of
  the previous module) and mathlib `v4.34.0`.

  spec-pin: Theorems/Thm_EisensteinSeries_tsum_inv_cube_congr_one_ne_zero_and_exists_isIntegral.lean
  spec-pin: P2M/Sol/S_EisensteinSeries_tsum_inv_cube_congr_one_ne_zero_and_exists_isIntegral.lean
-/
module

public import FLTForHuman.NumberTheory.ZModPowerTsum
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option autoImplicit false

namespace EisensteinSeries

namespace ConstTermSol

open Finset Complex

/-- The summation-by-parts identity behind `key_identity`: for `w ^ N = 1`,
`(1 - w) ∑_{r < N} w^r f r = f 0 - f N + w ∑_{r < N} w^r (f (r+1) - f r)`. -/
theorem one_sub_mul_sum_pow_mul (w : ℂ) (N : ℕ) (hw : w ^ N = 1) (f : ℕ → ℂ) :
    (1 - w) * ∑ r ∈ range N, w ^ r * f r = f 0 - f N + w * ∑ r ∈ range N, w ^ r * (f (r + 1) - f r) := by
  have h1 : w * ∑ r ∈ range N, w ^ r * (f (r + 1) - f r) =
      (∑ r ∈ range N, w ^ (r + 1) * f (r + 1)) - w * ∑ r ∈ range N, w ^ r * f r := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [pow_succ]; ring
  have h2 : (∑ r ∈ range N, w ^ (r + 1) * f (r + 1)) = (∑ r ∈ range N, w ^ r * f r) - f 0 + f N := by
    have h3 := sum_range_succ' (fun r => w ^ r * f r) N
    have h4 := sum_range_succ (fun r => w ^ r * f r) N
    simp only [pow_zero, one_mul] at h3
    rw [hw, one_mul] at h4
    linear_combination h4 - h3
  rw [h1, h2]; ring

/-- For a primitive `N`-th root of unity `u ≠ 1`, `N = (1 - u) ∑_{i < N} ∑_{l < i} u^l`. -/
theorem natCast_eq_one_sub_mul (u : ℂ) (N : ℕ) (hu : u ^ N = 1) (hu1 : u ≠ 1) :
    (N : ℂ) = (1 - u) * ∑ i ∈ range N, ∑ l ∈ range i, u ^ l := by
  have hgeom : ∑ i ∈ range N, u ^ i = 0 := by
    have h := geom_sum_mul u N
    rw [hu, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hu1)
  rw [mul_sum]
  have : ∀ i ∈ range N, (1 - u) * ∑ l ∈ range i, u ^ l = 1 - u ^ i := fun i _ => by
    have h := geom_sum_mul u i
    linear_combination -h
  rw [sum_congr rfl this, sum_sub_distrib, hgeom, sub_zero, sum_const, card_range]
  simp

/-- The telescoping core of the constant-term computation:
`(1 - w)^3 ∑_{r < N} w^r r (2r - N) (r - N) = -6 N w (1 + w)`. -/
theorem key_identity (w : ℂ) (N : ℕ) (hw : w ^ N = 1) (hw1 : w ≠ 1) :
    (1 - w) ^ 3 * ∑ r ∈ range N, w ^ r * ((r : ℂ) * (2 * r - N) * (r - N)) = -6 * N * w * (1 + w) := by
  set f₃ : ℕ → ℂ := fun r => (r : ℂ) * (2 * r - N) * (r - N) with hf₃
  set g₂ : ℕ → ℂ := fun r => 6 * (r : ℂ) ^ 2 + 6 * r + 2 - 6 * N * r - 3 * N + (N : ℂ) ^ 2 with hg₂
  set g₁ : ℕ → ℂ := fun r => 12 * (r : ℂ) + 12 - 6 * N with hg₁
  have hΔ₃ : ∀ r : ℕ, f₃ (r + 1) - f₃ r = g₂ r := fun r => by simp only [hf₃, hg₂]; push_cast; ring
  have hΔ₂ : ∀ r : ℕ, g₂ (r + 1) - g₂ r = g₁ r := fun r => by simp only [hg₂, hg₁]; push_cast; ring
  have hΔ₁ : ∀ r : ℕ, g₁ (r + 1) - g₁ r = 12 := fun r => by simp only [hg₁]; push_cast; ring
  have hS₀ : ∑ r ∈ range N, w ^ r = 0 := by
    have h := geom_sum_mul w N
    rw [hw, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hw1)
  have e₃ := one_sub_mul_sum_pow_mul w N hw f₃
  have e₂ := one_sub_mul_sum_pow_mul w N hw g₂
  have e₁ := one_sub_mul_sum_pow_mul w N hw g₁
  simp only [hΔ₃, hΔ₂, hΔ₁] at e₃ e₂ e₁
  have hf0 : f₃ 0 = 0 := by simp [hf₃]
  have hfN : f₃ N = 0 := by simp [hf₃]
  have hg0 : g₂ 0 - g₂ N = -6 * N := by simp only [hg₂]; push_cast; ring
  have hg10 : g₁ 0 - g₁ N = -12 * N := by simp only [hg₁]; push_cast; ring
  have e₁' : (1 - w) * ∑ r ∈ range N, w ^ r * g₁ r = -12 * N := by
    rw [e₁, show ∑ r ∈ range N, w ^ r * (12 : ℂ) = 12 * ∑ r ∈ range N, w ^ r by rw [mul_sum]; simp [mul_comm], hS₀]
    linear_combination hg10

  have hne : (1 - w) ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
  have h4 : (1 - w) ^ 4 * ∑ r ∈ range N, w ^ r * f₃ r = -6 * N * w * (1 - w) * (1 + w) := by
    have := e₃
    rw [hf0, hfN] at this

    calc (1 - w) ^ 4 * ∑ r ∈ range N, w ^ r * f₃ r
        = (1 - w) ^ 3 * ((1 - w) * ∑ r ∈ range N, w ^ r * f₃ r) := by ring
      _ = (1 - w) ^ 3 * (w * ∑ r ∈ range N, w ^ r * g₂ r) := by rw [this]; ring
      _ = w * (1 - w) ^ 2 * ((1 - w) * ∑ r ∈ range N, w ^ r * g₂ r) := by ring
      _ = w * (1 - w) ^ 2 * (g₂ 0 - g₂ N + w * ∑ r ∈ range N, w ^ r * g₁ r) := by rw [e₂]
      _ = w * (1 - w) ^ 2 * (g₂ 0 - g₂ N) + w ^ 2 * (1 - w) * ((1 - w) * ∑ r ∈ range N, w ^ r * g₁ r) := by ring
      _ = w * (1 - w) ^ 2 * (-6 * N) + w ^ 2 * (1 - w) * (-12 * N) := by rw [hg0, e₁']
      _ = -6 * N * w * (1 - w) * (1 + w) := by ring
  have h4' : (1 - w) * ((1 - w) ^ 3 * ∑ r ∈ range N, w ^ r * f₃ r) = (1 - w) * (-6 * N * w * (1 + w)) := by
    linear_combination h4
  exact mul_left_cancel₀ hne h4'

/-- The periodised Bernoulli polynomial at `3`: `B₃ t = t³ - 3/2 t² + 1/2 t`. -/
theorem bernoulliFun_three (t : ℝ) : bernoulliFun 3 t = t ^ 3 - 3 / 2 * t ^ 2 + 1 / 2 * t := by
  have hb3 : bernoulli 3 = 0 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]; exact bernoulli'_three
  simp [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, hb3, bernoulli_two, bernoulli_one,
    bernoulli_zero, Nat.choose]
  ring

/-- A root of unity of order `N > 0` is integral over `ℤ`. -/
theorem mem_integralClosure_of_pow_eq_one {w : ℂ} {N : ℕ} (hN : 0 < N) (hw : w ^ N = 1) :
    w ∈ integralClosure ℤ ℂ := by
  rw [mem_integralClosure_iff]
  refine ⟨Polynomial.X ^ N - 1, Polynomial.monic_X_pow_sub_C 1 hN.ne', ?_⟩
  simp [hw]

end ConstTermSol

end EisensteinSeries

open EisensteinSeries.ConstTermSol Finset Complex in
/-- The weight-three constant term over the residue class `1 mod N` is non-zero, and
integral up to a power of the level, together with its inverse. -/
theorem EisensteinSeries.tsum_inv_cube_congr_one_ne_zero_and_exists_isIntegral
    (N : ℕ) (hN : 3 ≤ N) :
    (∑' d : {d : ℤ // (d : ZMod N) = 1}, ((d : ℂ) ^ 3)⁻¹) ≠ 0 ∧
    ∃ a : ℕ,
      IsIntegral ℤ ((N : ℂ) ^ a * (2 / (2 * Real.pi * Complex.I) ^ 3 *
        ∑' d : {d : ℤ // (d : ZMod N) = 1}, ((d : ℂ) ^ 3)⁻¹)) ∧
      IsIntegral ℤ ((N : ℂ) ^ a * (2 / (2 * Real.pi * Complex.I) ^ 3 *
        ∑' d : {d : ℤ // (d : ZMod N) = 1}, ((d : ℂ) ^ 3)⁻¹)⁻¹) := by
  have : NeZero N := ⟨by omega⟩
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)

  set w : ℂ := ZMod.stdAddChar (-1 : ZMod N) with hwdef
  have hwpow : ∀ j : ℕ, ZMod.stdAddChar (-(j : ZMod N)) = w ^ j := fun j => by
    rw [hwdef, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_neg, mul_one]
  have hwN : w ^ N = 1 := by rw [← hwpow N, ZMod.natCast_self, neg_zero, AddChar.map_zero_eq_one]
  have hw1 : w ≠ 1 := by
    intro h
    have h' : ZMod.stdAddChar (-1 : ZMod N) = ZMod.stdAddChar (0 : ZMod N) := by
      rw [← hwdef, h, AddChar.map_zero_eq_one]
    have h2 := ZMod.injective_stdAddChar h'
    rw [neg_eq_zero] at h2
    have h3 : ((1 : ℕ) : ZMod N) = 0 := by exact_mod_cast h2
    rw [ZMod.natCast_eq_zero_iff] at h3
    have := Nat.le_of_dvd Nat.one_pos h3
    omega
  have hw2 : w ^ 2 ≠ 1 := by
    intro h
    rw [← hwpow 2] at h
    have h' : ZMod.stdAddChar (-(2 : ℕ) : ZMod N) = ZMod.stdAddChar (0 : ZMod N) := by
      rw [AddChar.map_zero_eq_one]; exact_mod_cast h
    have h2 := ZMod.injective_stdAddChar h'
    rw [neg_eq_zero, ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  have hw0 : w ≠ 0 := fun h => by rw [h, zero_pow (by omega)] at hwN; exact zero_ne_one hwN
  have hne : (1 - w) ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
  have h1w : (1 + w) ≠ 0 := by
    intro h
    have : w = -1 := by linear_combination h
    apply hw2; rw [this]; norm_num

  have hz := ZMod.tsum_intCast_pow_inv_eq_sum_bernoulliFun N 3 (by norm_num) 1
  have hsum : ∑ r : ZMod N, ZMod.stdAddChar (-(r * 1)) * ((bernoulliFun 3 ((r.val : ℝ) / N) : ℝ) : ℂ)
      = (2 * (N : ℂ) ^ 3)⁻¹ * ∑ r ∈ range N, w ^ r * ((r : ℂ) * (2 * r - N) * (r - N)) := by
    have hterm : ∀ r : ZMod N, ZMod.stdAddChar (-(r * 1)) * ((bernoulliFun 3 ((r.val : ℝ) / N) : ℝ) : ℂ) =
        (2 * (N : ℂ) ^ 3)⁻¹ * (w ^ r.val * ((r.val : ℂ) * (2 * r.val - N) * (r.val - N))) := by
      intro r
      rw [mul_one, show -r = -((r.val : ℕ) : ZMod N) by rw [ZMod.natCast_zmod_val], hwpow, bernoulliFun_three]
      push_cast
      field_simp
      ring
    rw [Finset.sum_congr rfl fun r _ => hterm r, ← mul_sum]
    congr 1
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    exact Fin.sum_univ_eq_sum_range (fun j => w ^ j * ((j : ℂ) * (2 * j - (n + 1 : ℕ)) * (j - (n + 1 : ℕ)))) (n + 1)
  have hS := key_identity w N hwN hw1
  set S₃ := ∑ r ∈ range N, w ^ r * ((r : ℂ) * (2 * r - N) * (r - N)) with hS₃
  have hS' : S₃ = -6 * N * w * (1 + w) / (1 - w) ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hne), mul_comm]; exact hS
  have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]

  have hx : 2 / (2 * Real.pi * Complex.I) ^ 3 * ∑' d : {d : ℤ // (d : ZMod N) = 1}, ((d : ℂ) ^ 3)⁻¹ =
      w * (1 + w) / ((N : ℂ) ^ 3 * (1 - w) ^ 3) := by
    rw [hz, hsum, hS']
    have h6 : ((3 : ℕ).factorial : ℂ) = 6 := by norm_num [Nat.factorial]
    rw [h6]
    field_simp

  have hwint : w ∈ integralClosure ℤ ℂ := mem_integralClosure_of_pow_eq_one (by omega) hwN
  obtain hc := natCast_eq_one_sub_mul w N hwN hw1
  obtain hc' := natCast_eq_one_sub_mul (w ^ 2) N (by rw [← pow_mul, mul_comm, pow_mul, hwN, one_pow]) hw2
  set c : ℂ := ∑ i ∈ range N, ∑ l ∈ range i, w ^ l with hcdef
  set c' : ℂ := ∑ i ∈ range N, ∑ l ∈ range i, (w ^ 2) ^ l with hc'def
  have hcint : c ∈ integralClosure ℤ ℂ :=
    Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun l _ => Subalgebra.pow_mem _ hwint l
  have hc'int : c' ∈ integralClosure ℤ ℂ :=
    Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun l _ => Subalgebra.pow_mem _ (Subalgebra.pow_mem _ hwint 2) l
  have hNint : (N : ℂ) ∈ integralClosure ℤ ℂ := by
    exact Subalgebra.natCast_mem _ N
  have hc0 : c ≠ 0 := fun h => by rw [h, mul_zero] at hc; exact hN0 hc
  refine ⟨?_, 6, ?_, ?_⟩
  ·
    intro h0
    have := hx
    rw [h0, mul_zero] at this
    exact (div_ne_zero (mul_ne_zero hw0 h1w) (mul_ne_zero (pow_ne_zero 3 hN0) (pow_ne_zero 3 hne))) this.symm
  ·
    rw [hx, show (N : ℂ) ^ 6 * (w * (1 + w) / ((N : ℂ) ^ 3 * (1 - w) ^ 3)) = c ^ 3 * w * (1 + w) by
      rw [hc]; field_simp]
    exact (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hcint 3) hwint)
      (Subalgebra.add_mem _ (Subalgebra.one_mem _) hwint) : _ ∈ integralClosure ℤ ℂ)
  ·
    have hwinv : w ^ (N - 1) * w = 1 := by rw [← pow_succ, Nat.sub_add_cancel (by omega), hwN]
    have hkey : (1 + w) * ((1 - w) * c') = N := by
      rw [hc']; ring
    rw [hx, show (N : ℂ) ^ 6 * (w * (1 + w) / ((N : ℂ) ^ 3 * (1 - w) ^ 3))⁻¹ = (N : ℂ) ^ 8 * (1 - w) ^ 4 * c' * w ^ (N - 1) by
      rw [inv_div, mul_div_assoc']
      rw [div_eq_iff (mul_ne_zero hw0 h1w)]
      calc (N : ℂ) ^ 6 * ((N : ℂ) ^ 3 * (1 - w) ^ 3) = (N : ℂ) ^ 8 * (1 - w) ^ 3 * ((1 + w) * ((1 - w) * c')) * (w ^ (N - 1) * w) := by
            rw [hkey, hwinv]; ring
        _ = (N : ℂ) ^ 8 * (1 - w) ^ 4 * c' * w ^ (N - 1) * (w * (1 + w)) := by ring]
    exact (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ hNint 8) (Subalgebra.pow_mem _ (Subalgebra.sub_mem _ (Subalgebra.one_mem _) hwint) 4)) hc'int)
      (Subalgebra.pow_mem _ hwint _) : _ ∈ integralClosure ℤ ℂ)

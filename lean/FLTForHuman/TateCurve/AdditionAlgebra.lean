module

public import FLTForHuman.TateCurve.SeriesIdentities
public import FLTForHuman.TateCurve.QShift
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped NNReal
open IsUltrametricDist Filter

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] {W : Affine F}

lemma eval_Ψ₂Sq (x : F) : W.Ψ₂Sq.eval x = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
  simp [Ψ₂Sq]

lemma eval_Φ_two (x : F) :
    (W.Φ 2).eval x = x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ := by
  simp [Φ_two]

lemma sq_sub_negY_eq_eval_Ψ₂Sq {x y : F} (h : W.Equation x y) :
    (y - W.negY x y) ^ 2 = W.Ψ₂Sq.eval x := by
  rw [equation_iff] at h
  rw [eval_Ψ₂Sq, negY, b₂, b₄, b₆]
  linear_combination 4 * h

section slope

variable [DecidableEq F]

lemma addX_mul_sq_of_X_ne {x₁ x₂ : F} (y₁ y₂ : F) (hx : x₁ ≠ x₂) :
    W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) * (x₁ - x₂) ^ 2 =
      (y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 := by
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  rw [slope_of_X_ne hx, addX]
  field_simp
  ring

theorem addX_add_addX_negY_mul_sq {x₁ x₂ y₁ y₂ : F} (h₁ : W.Equation x₁ y₁)
    (h₂ : W.Equation x₂ y₂) (hx : x₁ ≠ x₂) :
    (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) +
        W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (W.negY x₂ y₂))) * (x₁ - x₂) ^ 2 =
      2 * (x₁ * x₂) * (x₁ + x₂) + W.b₂ * (x₁ * x₂) + W.b₄ * (x₁ + x₂) + W.b₆ := by
  have e₁ := addX_mul_sq_of_X_ne (W := W) y₁ y₂ hx
  have e₂ := addX_mul_sq_of_X_ne (W := W) y₁ (W.negY x₂ y₂) hx
  rw [equation_iff] at h₁ h₂
  rw [add_mul, e₁, e₂, negY, b₂, b₄, b₆]
  linear_combination 2 * h₁ + 2 * h₂

theorem addX_mul_addX_negY_mul_sq {x₁ x₂ y₁ y₂ : F} (h₁ : W.Equation x₁ y₁)
    (h₂ : W.Equation x₂ y₂) (hx : x₁ ≠ x₂) :
    W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) *
        W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (W.negY x₂ y₂)) * (x₁ - x₂) ^ 2 =
      (x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈ := by
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hd2 : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have e₁ := addX_mul_sq_of_X_ne (W := W) y₁ y₂ hx
  have e₂ := addX_mul_sq_of_X_ne (W := W) y₁ (W.negY x₂ y₂) hx
  have key : ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) -
        (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) *
      ((y₁ - W.negY x₂ y₂) ^ 2 + W.a₁ * (y₁ - W.negY x₂ y₂) * (x₁ - x₂) -
        (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) =
      ((x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈) * (x₁ - x₂) ^ 2 := by
    rw [equation_iff] at h₁ h₂
    rw [negY, b₄, b₆, b₈]
    linear_combination
      (W.a₁ ^ 2 * x₁ * x₂ - W.a₁ ^ 2 * x₂ ^ 2 + W.a₁ * W.a₃ * x₁ - W.a₁ * W.a₃ * x₂ +
          W.a₁ * x₁ * y₁ - 2 * W.a₁ * x₂ * y₂ - W.a₂ * x₁ ^ 2 + 4 * W.a₂ * x₁ * x₂ -
          2 * W.a₂ * x₂ ^ 2 + W.a₃ * y₁ - 2 * W.a₃ * y₂ + W.a₄ * x₁ + W.a₆ - x₁ ^ 3 +
          2 * x₁ ^ 2 * x₂ + 2 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3 + y₁ ^ 2 - 2 * y₂ ^ 2) * h₁ +
      (-W.a₁ ^ 2 * x₁ ^ 2 + W.a₁ ^ 2 * x₁ * x₂ - W.a₁ * W.a₃ * x₁ + W.a₁ * W.a₃ * x₂ +
          W.a₁ * x₂ * y₂ - 4 * W.a₂ * x₁ ^ 2 + 4 * W.a₂ * x₁ * x₂ - W.a₂ * x₂ ^ 2 +
          W.a₃ * y₂ - 2 * W.a₄ * x₁ + W.a₄ * x₂ - W.a₆ - 4 * x₁ ^ 3 + 2 * x₁ ^ 2 * x₂ +
          2 * x₁ * x₂ ^ 2 - x₂ ^ 3 + y₂ ^ 2) * h₂
  apply mul_left_cancel₀ hd2
  calc (x₁ - x₂) ^ 2 * (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) *
          W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (W.negY x₂ y₂)) * (x₁ - x₂) ^ 2)
      = (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) * (x₁ - x₂) ^ 2) *
          (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (W.negY x₂ y₂)) * (x₁ - x₂) ^ 2) := by ring
    _ = ((x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈) * (x₁ - x₂) ^ 2 := by
      rw [e₁, e₂]; exact key
    _ = (x₁ - x₂) ^ 2 * ((x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈) := by ring

theorem addX_self_mul_sq_of_Y_ne {x₁ y₁ : F} (hy : y₁ ≠ W.negY x₁ y₁) :
    W.addX x₁ x₁ (W.slope x₁ x₁ y₁ y₁) * (y₁ - W.negY x₁ y₁) ^ 2 =
      (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) ^ 2 +
        W.a₁ * (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) * (y₁ - W.negY x₁ y₁) -
        (W.a₂ + x₁ + x₁) * (y₁ - W.negY x₁ y₁) ^ 2 := by
  have hψ : y₁ - W.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
  rw [slope_of_Y_ne rfl hy, addX]
  field_simp [hψ]
  ring

theorem addX_self_mul_Ψ₂Sq {x₁ y₁ : F} (h₁ : W.Equation x₁ y₁) (hy : y₁ ≠ W.negY x₁ y₁) :
    W.addX x₁ x₁ (W.slope x₁ x₁ y₁ y₁) * W.Ψ₂Sq.eval x₁ = (W.Φ 2).eval x₁ := by
  rw [← sq_sub_negY_eq_eval_Ψ₂Sq h₁, addX_self_mul_sq_of_Y_ne hy, eval_Φ_two]
  rw [equation_iff] at h₁
  rw [negY, b₄, b₆, b₈]
  linear_combination (-W.a₁ ^ 2 - 4 * W.a₂ - 8 * x₁) * h₁

theorem addX_self_mul_ΨSq_two {x₁ y₁ : F} (h₁ : W.Equation x₁ y₁) (hy : y₁ ≠ W.negY x₁ y₁) :
    W.addX x₁ x₁ (W.slope x₁ x₁ y₁ y₁) * (W.ΨSq 2).eval x₁ = (W.Φ 2).eval x₁ := by
  rw [ΨSq_two]
  exact addX_self_mul_Ψ₂Sq h₁ hy

end slope

lemma addX_sub_addX_negY_mul_sq [DecidableEq F] {x₁ x₂ : F} (y₁ y₂ : F) (hx : x₁ ≠ x₂) :
    (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) -
        W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (W.negY x₂ y₂))) * (x₁ - x₂) ^ 2 =
      -((y₁ - W.negY x₁ y₁) * (y₂ - W.negY x₂ y₂)) := by
  have e₁ := addX_mul_sq_of_X_ne (W := W) y₁ y₂ hx
  have e₂ := addX_mul_sq_of_X_ne (W := W) y₁ (W.negY x₂ y₂) hx
  rw [sub_mul, e₁, e₂]
  simp only [negY]
  ring

end WeierstrassCurve.Affine

open WeierstrassCurve.Affine
open scoped NNReal
open IsUltrametricDist Filter

namespace TateCurve

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {q : K}

section Discriminant

theorem nnnorm_Δ_sub_le (hq : ‖q‖₊ < 1) : ‖(curve q).Δ - q‖₊ ≤ ‖q‖₊ ^ 2 := by
  have ha₄ := nnnorm_a₄_le hq
  have ha₆ := nnnorm_a₆_le hq
  have ha₆q := nnnorm_a₆_add_le hq
  have hsplit : (curve q).Δ - q =
      -(a₆ q + q) + a₄ q ^ 2 + -(64 * a₄ q ^ 3) + -(432 * a₆ q ^ 2) + 72 * a₄ q * a₆ q := by
    rw [curve_Δ]; ring
  rw [hsplit]
  have hq_sq : ‖q‖₊ ^ 3 ≤ ‖q‖₊ ^ 2 := pow_le_pow_of_le_one zero_le hq.le (by norm_num)
  have h64 : ‖(64 : K)‖₊ ≤ 1 := nnnorm_natCast_le_one K 64
  have h432 : ‖(432 : K)‖₊ ≤ 1 := nnnorm_natCast_le_one K 432
  have h72 : ‖(72 : K)‖₊ ≤ 1 := nnnorm_natCast_le_one K 72
  refine nnnorm_add_le_of_le (nnnorm_add_le_of_le (nnnorm_add_le_of_le (nnnorm_add_le_of_le
    ?_ ?_) ?_) ?_) ?_
  · rw [nnnorm_neg]; exact ha₆q
  · rw [nnnorm_pow]
    exact pow_le_pow_left' ha₄ 2
  · rw [nnnorm_neg, nnnorm_mul, nnnorm_pow]
    calc ‖(64 : K)‖₊ * ‖a₄ q‖₊ ^ 3 ≤ 1 * ‖q‖₊ ^ 3 :=
          mul_le_mul' h64 (pow_le_pow_left' ha₄ 3)
      _ = ‖q‖₊ ^ 3 := one_mul _
      _ ≤ ‖q‖₊ ^ 2 := hq_sq
  · rw [nnnorm_neg, nnnorm_mul, nnnorm_pow]
    calc ‖(432 : K)‖₊ * ‖a₆ q‖₊ ^ 2 ≤ 1 * ‖q‖₊ ^ 2 :=
          mul_le_mul' h432 (pow_le_pow_left' ha₆ 2)
      _ = ‖q‖₊ ^ 2 := one_mul _
  · rw [nnnorm_mul, nnnorm_mul]
    calc ‖(72 : K)‖₊ * ‖a₄ q‖₊ * ‖a₆ q‖₊ ≤ 1 * ‖q‖₊ * ‖q‖₊ :=
          mul_le_mul' (mul_le_mul' h72 ha₄) ha₆
      _ = ‖q‖₊ ^ 2 := by ring

theorem nnnorm_Δ (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) : ‖(curve q).Δ‖₊ = ‖q‖₊ := by
  refine nnnorm_eq_of_nnnorm_sub_lt ((nnnorm_Δ_sub_le hq).trans_lt ?_)
  have hq0' : 0 < ‖q‖₊ := by simpa [pos_iff_ne_zero] using hq0
  calc ‖q‖₊ ^ 2 = ‖q‖₊ * ‖q‖₊ := pow_two ‖q‖₊
    _ < 1 * ‖q‖₊ := mul_lt_mul_of_pos_right hq hq0'
    _ = ‖q‖₊ := one_mul _

theorem Δ_ne_zero (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) : (curve q).Δ ≠ 0 := by
  intro h
  apply hq0
  have := nnnorm_Δ hq0 hq
  rw [h, nnnorm_zero] at this
  rw [← nnnorm_eq_zero, ← this]

theorem isElliptic (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) : (curve q).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (Δ_ne_zero hq0 hq)⟩

end Discriminant

end TateCurve

namespace TateCurve

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

section SymPolynomials

variable (q x₁ x₂ : K)

noncomputable def symSumNum : K :=
  2 * (x₁ * x₂) * (x₁ + x₂) + x₁ * x₂ + 2 * a₄ q * (x₁ + x₂) + 4 * a₆ q

noncomputable def symProdNum : K :=
  (x₁ * x₂) ^ 2 - 2 * a₄ q * (x₁ * x₂) - 4 * a₆ q * (x₁ + x₂) - a₆ q + (a₄ q) ^ 2

variable {q x₁ x₂}

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma symSumNum_comm : symSumNum q x₂ x₁ = symSumNum q x₁ x₂ := by
  unfold symSumNum; ring

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma symProdNum_comm : symProdNum q x₂ x₁ = symProdNum q x₁ x₂ := by
  unfold symProdNum; ring

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma curve_b₂ : (curve q).b₂ = 1 := by
  simp only [WeierstrassCurve.b₂, curve_a₁, curve_a₂]; ring

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma curve_b₄ : (curve q).b₄ = 2 * a₄ q := by
  simp only [WeierstrassCurve.b₄, curve_a₁, curve_a₃, curve_a₄]; ring

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma curve_b₆ : (curve q).b₆ = 4 * a₆ q := by
  simp only [WeierstrassCurve.b₆, curve_a₃, curve_a₆]; ring

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma curve_b₈ : (curve q).b₈ = a₆ q - (a₄ q) ^ 2 := by
  simp only [WeierstrassCurve.b₈, curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆]; ring

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma symSumNum_eq_b :
    symSumNum q x₁ x₂ =
      2 * (x₁ * x₂) * (x₁ + x₂) + (curve q).b₂ * (x₁ * x₂) + (curve q).b₄ * (x₁ + x₂) +
        (curve q).b₆ := by
  rw [curve_b₂, curve_b₄, curve_b₆]; unfold symSumNum; ring

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma symProdNum_eq_b :
    symProdNum q x₁ x₂ =
      (x₁ * x₂) ^ 2 - (curve q).b₄ * (x₁ * x₂) - (curve q).b₆ * (x₁ + x₂) - (curve q).b₈ := by
  rw [curve_b₄, curve_b₆, curve_b₈]; unfold symProdNum; ring

end SymPolynomials

section Admissibility

variable {q u v w : K}

abbrev OffLattice (q w : K) : Prop := ∀ n : ℤ, q ^ n * w ≠ 1

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma OffLattice.zpow_mul (hq0 : q ≠ 0) (k : ℤ) (h : OffLattice q w) :
    OffLattice q (q ^ k * w) := by
  intro n hn
  apply h (n + k)
  rwa [← mul_assoc, ← zpow_add₀ hq0] at hn

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma OffLattice.q_mul (hq0 : q ≠ 0) (h : OffLattice q w) : OffLattice q (q * w) := by
  have h1 := h.zpow_mul hq0 1
  rwa [zpow_one] at h1

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma OffLattice.inv (hq0 : q ≠ 0) (h : OffLattice q w) : OffLattice q w⁻¹ := by
  intro n hn
  have hw : w ≠ 0 := by
    intro h0
    rw [h0, inv_zero, mul_zero] at hn
    exact zero_ne_one hn
  have hwq : q ^ n = w := by
    have h1 : q ^ n * w⁻¹ * w = 1 * w := by rw [hn]
    rwa [mul_assoc, inv_mul_cancel₀ hw, mul_one, one_mul] at h1
  apply h (-n)
  rw [← hwq, zpow_neg]
  exact inv_mul_cancel₀ (zpow_ne_zero n hq0)

structure AddParams (q u v : K) : Prop where
  q_ne_zero : q ≠ 0
  u_ne_zero : u ≠ 0
  v_ne_zero : v ≠ 0
  offLattice_u : OffLattice q u
  offLattice_v : OffLattice q v
  offLattice_mul : OffLattice q (u * v)
  offLattice_div : OffLattice q (u * v⁻¹)

namespace AddParams

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma swap (h : AddParams q u v) : AddParams q v u where
  q_ne_zero := h.q_ne_zero
  u_ne_zero := h.v_ne_zero
  v_ne_zero := h.u_ne_zero
  offLattice_u := h.offLattice_v
  offLattice_v := h.offLattice_u
  offLattice_mul := by rw [mul_comm]; exact h.offLattice_mul
  offLattice_div := by
    have h1 := OffLattice.inv h.q_ne_zero h.offLattice_div
    rwa [mul_inv_rev, inv_inv] at h1

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma inv_left (h : AddParams q u v) : AddParams q u⁻¹ v where
  q_ne_zero := h.q_ne_zero
  u_ne_zero := inv_ne_zero h.u_ne_zero
  v_ne_zero := h.v_ne_zero
  offLattice_u := OffLattice.inv h.q_ne_zero h.offLattice_u
  offLattice_v := h.offLattice_v
  offLattice_mul := by
    have h1 := OffLattice.inv h.q_ne_zero h.offLattice_div
    rwa [mul_inv_rev, inv_inv, mul_comm] at h1
  offLattice_div := by
    have h1 := OffLattice.inv h.q_ne_zero h.offLattice_mul
    rwa [mul_inv_rev, mul_comm] at h1

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma inv_right (h : AddParams q u v) : AddParams q u v⁻¹ where
  q_ne_zero := h.q_ne_zero
  u_ne_zero := h.u_ne_zero
  v_ne_zero := inv_ne_zero h.v_ne_zero
  offLattice_u := h.offLattice_u
  offLattice_v := OffLattice.inv h.q_ne_zero h.offLattice_v
  offLattice_mul := h.offLattice_div
  offLattice_div := by
    rw [inv_inv]
    exact h.offLattice_mul

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma q_mul_left (h : AddParams q u v) : AddParams q (q * u) v where
  q_ne_zero := h.q_ne_zero
  u_ne_zero := mul_ne_zero h.q_ne_zero h.u_ne_zero
  v_ne_zero := h.v_ne_zero
  offLattice_u := OffLattice.q_mul h.q_ne_zero h.offLattice_u
  offLattice_v := h.offLattice_v
  offLattice_mul := by
    rw [mul_assoc]
    exact OffLattice.q_mul h.q_ne_zero h.offLattice_mul
  offLattice_div := by
    rw [mul_assoc]
    exact OffLattice.q_mul h.q_ne_zero h.offLattice_div

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma q_mul_right (h : AddParams q u v) : AddParams q u (q * v) where
  q_ne_zero := h.q_ne_zero
  u_ne_zero := h.u_ne_zero
  v_ne_zero := mul_ne_zero h.q_ne_zero h.v_ne_zero
  offLattice_u := h.offLattice_u
  offLattice_v := OffLattice.q_mul h.q_ne_zero h.offLattice_v
  offLattice_mul := by
    rw [show u * (q * v) = q * (u * v) by ring]
    exact OffLattice.q_mul h.q_ne_zero h.offLattice_mul
  offLattice_div := by
    have h1 := OffLattice.zpow_mul h.q_ne_zero (-1) h.offLattice_div
    rw [zpow_neg_one] at h1
    rw [show u * (q * v)⁻¹ = q⁻¹ * (u * v⁻¹) by rw [mul_inv_rev]; ring]
    exact h1

end AddParams

end Admissibility

end TateCurve

namespace TateCurve

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] [DecidableEq K]
variable {q u v w : K}

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [DecidableEq K] in
lemma pointX_inv (hq0 : q ≠ 0) (hu0 : u ≠ 0) (hu : OffLattice q u) :
    pointX q u⁻¹ = pointX q u := by
  have hinv : ∀ n : ℤ, xTerm q (u⁻¹) (-n) = xTerm q u n := fun n => by
    rw [xTerm, xTerm, zpow_neg, ← mul_inv]
    exact xfun_inv (mul_ne_zero (zpow_ne_zero n hq0) hu0) (hu n)
  rw [pointX, pointX]
  congr 1
  calc ∑' n : ℤ, xTerm q (u⁻¹) n = ∑' n : ℤ, xTerm q (u⁻¹) (-n) := (tsum_comp_neg _).symm
    _ = ∑' n : ℤ, xTerm q u n := tsum_congr hinv

omit [CharZero K] [DecidableEq K] in
lemma pointY_inv (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) (hu0 : u ≠ 0) (hu : OffLattice q u) :
    pointY q u⁻¹ = -pointY q u - pointX q u := by
  have hinv : ∀ n : ℤ, yTerm q (u⁻¹) (-n) = -yTerm q u n - xTerm q u n := fun n => by
    rw [yTerm, yTerm, xTerm, zpow_neg, ← mul_inv]
    exact yfun_inv (mul_ne_zero (zpow_ne_zero n hq0) hu0) (hu n)
  have hs : HasSum (fun n : ℤ => -yTerm q u n - xTerm q u n)
      (-(∑' n : ℤ, yTerm q u n) - ∑' n : ℤ, xTerm q u n) :=
    ((summable_yTerm hq0 hq hu0).hasSum.neg).sub (summable_xTerm hq0 hq hu0).hasSum
  have h1 : ∑' n : ℤ, yTerm q (u⁻¹) n = -(∑' n : ℤ, yTerm q u n) - ∑' n : ℤ, xTerm q u n := by
    calc ∑' n : ℤ, yTerm q (u⁻¹) n = ∑' n : ℤ, yTerm q (u⁻¹) (-n) := (tsum_comp_neg _).symm
      _ = ∑' n : ℤ, (-yTerm q u n - xTerm q u n) := tsum_congr hinv
      _ = _ := hs.tsum_eq
  rw [pointY, pointY, pointX, h1]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [DecidableEq K] in
lemma sub_negY_curve (q x y : K) : y - (curve q).toAffine.negY x y = 2 * y + x := by
  rw [WeierstrassCurve.Affine.negY]
  show y - (-y - (curve q).a₁ * x - (curve q).a₃) = 2 * y + x
  rw [curve_a₁, curve_a₃]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [DecidableEq K] in
lemma point_some_congr {W : WeierstrassCurve.Affine K} {x x' y y' : K}
    (hx : x = x') (hy : y = y')
    (h : W.toAffine.Nonsingular x y) (h' : W.toAffine.Nonsingular x' y') :
    (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) =
      WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx; subst hy; rfl

structure SymAddHyps (q : K) : Prop where
  sum : ∀ u v : K, AddParams q u v →
    (pointX q (u * v) + pointX q (u * v⁻¹)) * (pointX q u - pointX q v) ^ 2 =
      symSumNum q (pointX q u) (pointX q v)
  prod : ∀ u v : K, AddParams q u v →
    pointX q (u * v) * pointX q (u * v⁻¹) * (pointX q u - pointX q v) ^ 2 =
      symProdNum q (pointX q u) (pointX q v)
  dbl : ∀ u : K, u ≠ 0 → OffLattice q u → OffLattice q (u ^ 2) →
    pointX q (u ^ 2) * ((curve q).Ψ₂Sq).eval (pointX q u) =
      ((curve q).Φ 2).eval (pointX q u)

variable (q) in
def DiffHyp : Prop :=
  ∀ u v : K, AddParams q u v →
    (pointX q (u * v) - pointX q (u * v⁻¹)) * (pointX q u - pointX q v) ^ 2 =
      -((2 * pointY q u + pointX q u) * (2 * pointY q v + pointX q v))

omit [DecidableEq K] in
lemma equation_point (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) (hu0 : u ≠ 0) (hu : OffLattice q u) :
    (curve q).toAffine.Equation (pointX q u) (pointY q u) := by
  have h := equation_pointX_pointY_of_defectCoeff_eq_zero
    (fun v hv0 hv1 N hN => defectCoeff_eq_zero hv0 hv1 hN) hq0 hq hu0 hu
  rw [WeierstrassCurve.Affine.equation_iff]
  show pointY q u ^ 2 + (curve q).a₁ * pointX q u * pointY q u + (curve q).a₃ * pointY q u =
      pointX q u ^ 3 + (curve q).a₂ * pointX q u ^ 2 + (curve q).a₄ * pointX q u + (curve q).a₆
  rw [curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆]
  linear_combination h

omit [DecidableEq K] in
lemma nonsingular_point (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) (hu0 : u ≠ 0) (hu : OffLattice q u) :
    (curve q).toAffine.Nonsingular (pointX q u) (pointY q u) :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    (Δ_ne_zero hq0 hq)).mp (equation_point hq0 hq hu0 hu)

omit [CharZero K] [DecidableEq K] in
lemma point_inv_eq_neg (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) (hu0 : u ≠ 0) (hu : OffLattice q u)
    (h₁ : (curve q).toAffine.Nonsingular (pointX q u⁻¹) (pointY q u⁻¹))
    (h₂ : (curve q).toAffine.Nonsingular (pointX q u) (pointY q u)) :
    (WeierstrassCurve.Affine.Point.some (pointX q u⁻¹) (pointY q u⁻¹) h₁ :
        (curve q).toAffine.Point)
      = -WeierstrassCurve.Affine.Point.some (pointX q u) (pointY q u) h₂ := by
  rw [WeierstrassCurve.Affine.Point.neg_some]
  refine point_some_congr (pointX_inv hq0 hu0 hu) ?_ h₁ _
  rw [pointY_inv hq0 hq hu0 hu, WeierstrassCurve.Affine.negY]
  show -pointY q u - pointX q u = -pointY q u - (curve q).a₁ * pointX q u - (curve q).a₃
  rw [curve_a₁, curve_a₃]
  ring

omit [CharZero K] [IsUltrametricDist K] [CompleteSpace K] in
theorem point_mul_eq_add_or_sub_of_symAddHyps (hyps : SymAddHyps q)
    (hp : AddParams q v w) (hxne : pointX q v ≠ pointX q w)
    (h₁ : (curve q).toAffine.Nonsingular (pointX q (v * w)) (pointY q (v * w)))
    (h₂ : (curve q).toAffine.Nonsingular (pointX q v) (pointY q v))
    (h₃ : (curve q).toAffine.Nonsingular (pointX q w) (pointY q w)) :
    (WeierstrassCurve.Affine.Point.some (pointX q (v * w)) (pointY q (v * w)) h₁ :
        (curve q).toAffine.Point)
        = WeierstrassCurve.Affine.Point.some (pointX q v) (pointY q v) h₂ +
          WeierstrassCurve.Affine.Point.some (pointX q w) (pointY q w) h₃ ∨
      (WeierstrassCurve.Affine.Point.some (pointX q (v * w)) (pointY q (v * w)) h₁ :
        (curve q).toAffine.Point)
        = -(WeierstrassCurve.Affine.Point.some (pointX q v) (pointY q v) h₂ +
          WeierstrassCurve.Affine.Point.some (pointX q w) (pointY q w) h₃) ∨
      (WeierstrassCurve.Affine.Point.some (pointX q (v * w)) (pointY q (v * w)) h₁ :
        (curve q).toAffine.Point)
        = WeierstrassCurve.Affine.Point.some (pointX q v) (pointY q v) h₂ -
          WeierstrassCurve.Affine.Point.some (pointX q w) (pointY q w) h₃ ∨
      (WeierstrassCurve.Affine.Point.some (pointX q (v * w)) (pointY q (v * w)) h₁ :
        (curve q).toAffine.Point)
        = -(WeierstrassCurve.Affine.Point.some (pointX q v) (pointY q v) h₂ -
          WeierstrassCurve.Affine.Point.some (pointX q w) (pointY q w) h₃) := by
  have hd2 : (pointX q v - pointX q w) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hxne)
  have hS1 := hyps.sum v w hp
  have hS2 := hyps.prod v w hp
  rw [symSumNum_eq_b] at hS1
  rw [symProdNum_eq_b] at hS2
  have hsum := WeierstrassCurve.Affine.addX_add_addX_negY_mul_sq (W := (curve q).toAffine)
    h₂.left h₃.left hxne
  have hprod := WeierstrassCurve.Affine.addX_mul_addX_negY_mul_sq (W := (curve q).toAffine)
    h₂.left h₃.left hxne
  have hsumEq : pointX q (v * w) + pointX q (v * w⁻¹) =
      (curve q).toAffine.addX (pointX q v) (pointX q w)
          ((curve q).toAffine.slope (pointX q v) (pointX q w) (pointY q v) (pointY q w)) +
        (curve q).toAffine.addX (pointX q v) (pointX q w)
          ((curve q).toAffine.slope (pointX q v) (pointX q w) (pointY q v)
            ((curve q).toAffine.negY (pointX q w) (pointY q w))) :=
    mul_right_cancel₀ hd2 (hS1.trans hsum.symm)
  have hprodEq : pointX q (v * w) * pointX q (v * w⁻¹) =
      (curve q).toAffine.addX (pointX q v) (pointX q w)
          ((curve q).toAffine.slope (pointX q v) (pointX q w) (pointY q v) (pointY q w)) *
        (curve q).toAffine.addX (pointX q v) (pointX q w)
          ((curve q).toAffine.slope (pointX q v) (pointX q w) (pointY q v)
            ((curve q).toAffine.negY (pointX q w) (pointY q w))) :=
    mul_right_cancel₀ hd2 (hS2.trans hprod.symm)
  have hroot : (pointX q (v * w) -
        (curve q).toAffine.addX (pointX q v) (pointX q w)
          ((curve q).toAffine.slope (pointX q v) (pointX q w) (pointY q v) (pointY q w))) *
      (pointX q (v * w) -
        (curve q).toAffine.addX (pointX q v) (pointX q w)
          ((curve q).toAffine.slope (pointX q v) (pointX q w) (pointY q v)
            ((curve q).toAffine.negY (pointX q w) (pointY q w)))) = 0 := by
    linear_combination pointX q (v * w) * hsumEq - hprodEq
  have hcond : ¬(pointX q v = pointX q w ∧
      pointY q v = (curve q).toAffine.negY (pointX q w) (pointY q w)) :=
    fun hxy => hxne hxy.left
  have hcond' : ¬(pointX q v = pointX q w ∧
      pointY q v = (curve q).toAffine.negY (pointX q w)
        ((curve q).toAffine.negY (pointX q w) (pointY q w))) :=
    fun hxy => hxne hxy.left
  rcases mul_eq_zero.mp hroot with hcase | hcase
  · have hxeq := sub_eq_zero.mp hcase
    have hns : (curve q).toAffine.Nonsingular
        ((curve q).toAffine.addX (pointX q v) (pointX q w)
          ((curve q).toAffine.slope (pointX q v) (pointX q w) (pointY q v) (pointY q w)))
        ((curve q).toAffine.addY (pointX q v) (pointX q w) (pointY q v)
          ((curve q).toAffine.slope (pointX q v) (pointX q w) (pointY q v) (pointY q w))) :=
      WeierstrassCurve.Affine.nonsingular_add h₂ h₃ hcond
    rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.left hns.left hxeq with hyeq | hyeq
    · left
      rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxne]
      exact point_some_congr hxeq hyeq h₁ _
    · right; left
      rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxne,
        WeierstrassCurve.Affine.Point.neg_some]
      exact point_some_congr hxeq hyeq h₁ _
  · have hxeq := sub_eq_zero.mp hcase
    have hns : (curve q).toAffine.Nonsingular
        ((curve q).toAffine.addX (pointX q v) (pointX q w)
          ((curve q).toAffine.slope (pointX q v) (pointX q w) (pointY q v)
            ((curve q).toAffine.negY (pointX q w) (pointY q w))))
        ((curve q).toAffine.addY (pointX q v) (pointX q w) (pointY q v)
          ((curve q).toAffine.slope (pointX q v) (pointX q w) (pointY q v)
            ((curve q).toAffine.negY (pointX q w) (pointY q w)))) :=
      WeierstrassCurve.Affine.nonsingular_add h₂
        ((WeierstrassCurve.Affine.nonsingular_neg _ _).mpr h₃) hcond'
    rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.left hns.left hxeq with hyeq | hyeq
    · right; right; left
      rw [sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.add_of_X_ne hxne]
      exact point_some_congr hxeq hyeq h₁ _
    · right; right; right
      rw [sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.add_of_X_ne hxne,
        WeierstrassCurve.Affine.Point.neg_some]
      exact point_some_congr hxeq hyeq h₁ _

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem point_mul_eq_add_or_neg_of_sum_of_diff
    (hS1 : (pointX q (v * w) + pointX q (v * w⁻¹)) * (pointX q v - pointX q w) ^ 2 =
      symSumNum q (pointX q v) (pointX q w))
    (hd1 : (pointX q (v * w) - pointX q (v * w⁻¹)) * (pointX q v - pointX q w) ^ 2 =
      -((2 * pointY q v + pointX q v) * (2 * pointY q w + pointX q w)))
    (_hp : AddParams q v w) (hxne : pointX q v ≠ pointX q w)
    (h₁ : (curve q).toAffine.Nonsingular (pointX q (v * w)) (pointY q (v * w)))
    (h₂ : (curve q).toAffine.Nonsingular (pointX q v) (pointY q v))
    (h₃ : (curve q).toAffine.Nonsingular (pointX q w) (pointY q w)) :
    (WeierstrassCurve.Affine.Point.some (pointX q (v * w)) (pointY q (v * w)) h₁ :
        (curve q).toAffine.Point)
        = WeierstrassCurve.Affine.Point.some (pointX q v) (pointY q v) h₂ +
          WeierstrassCurve.Affine.Point.some (pointX q w) (pointY q w) h₃ ∨
      (WeierstrassCurve.Affine.Point.some (pointX q (v * w)) (pointY q (v * w)) h₁ :
        (curve q).toAffine.Point)
        = -(WeierstrassCurve.Affine.Point.some (pointX q v) (pointY q v) h₂ +
          WeierstrassCurve.Affine.Point.some (pointX q w) (pointY q w) h₃) := by
  have hd2 : (pointX q v - pointX q w) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hxne)
  rw [symSumNum_eq_b] at hS1
  have hsum := WeierstrassCurve.Affine.addX_add_addX_negY_mul_sq (W := (curve q).toAffine)
    h₂.left h₃.left hxne
  have hsumEq : pointX q (v * w) + pointX q (v * w⁻¹) =
      (curve q).toAffine.addX (pointX q v) (pointX q w)
          ((curve q).toAffine.slope (pointX q v) (pointX q w) (pointY q v) (pointY q w)) +
        (curve q).toAffine.addX (pointX q v) (pointX q w)
          ((curve q).toAffine.slope (pointX q v) (pointX q w) (pointY q v)
            ((curve q).toAffine.negY (pointX q w) (pointY q w))) :=
    mul_right_cancel₀ hd2 (hS1.trans hsum.symm)
  have hdiffC := WeierstrassCurve.Affine.addX_sub_addX_negY_mul_sq (W := (curve q).toAffine)
    (pointY q v) (pointY q w) hxne
  rw [sub_negY_curve, sub_negY_curve] at hdiffC
  have hdiffEq : pointX q (v * w) - pointX q (v * w⁻¹) =
      (curve q).toAffine.addX (pointX q v) (pointX q w)
          ((curve q).toAffine.slope (pointX q v) (pointX q w) (pointY q v) (pointY q w)) -
        (curve q).toAffine.addX (pointX q v) (pointX q w)
          ((curve q).toAffine.slope (pointX q v) (pointX q w) (pointY q v)
            ((curve q).toAffine.negY (pointX q w) (pointY q w))) :=
    mul_right_cancel₀ hd2 (hd1.trans hdiffC.symm)
  have hxeq : pointX q (v * w) =
      (curve q).toAffine.addX (pointX q v) (pointX q w)
        ((curve q).toAffine.slope (pointX q v) (pointX q w) (pointY q v) (pointY q w)) := by
    have h2 : (2 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2
    linear_combination hsumEq + hdiffEq
  have hcond : ¬(pointX q v = pointX q w ∧
      pointY q v = (curve q).toAffine.negY (pointX q w) (pointY q w)) :=
    fun hxy => hxne hxy.left
  have hns : (curve q).toAffine.Nonsingular
      ((curve q).toAffine.addX (pointX q v) (pointX q w)
        ((curve q).toAffine.slope (pointX q v) (pointX q w) (pointY q v) (pointY q w)))
      ((curve q).toAffine.addY (pointX q v) (pointX q w) (pointY q v)
        ((curve q).toAffine.slope (pointX q v) (pointX q w) (pointY q v) (pointY q w))) :=
    WeierstrassCurve.Affine.nonsingular_add h₂ h₃ hcond
  rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.left hns.left hxeq with hyeq | hyeq
  · left
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxne]
    exact point_some_congr hxeq hyeq h₁ _
  · right
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxne,
      WeierstrassCurve.Affine.Point.neg_some]
    exact point_some_congr hxeq hyeq h₁ _

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem point_mul_eq_add_or_neg_of_symAddHyps_of_diff (hyps : SymAddHyps q)
    (hd1 : (pointX q (v * w) - pointX q (v * w⁻¹)) * (pointX q v - pointX q w) ^ 2 =
      -((2 * pointY q v + pointX q v) * (2 * pointY q w + pointX q w)))
    (hp : AddParams q v w) (hxne : pointX q v ≠ pointX q w)
    (h₁ : (curve q).toAffine.Nonsingular (pointX q (v * w)) (pointY q (v * w)))
    (h₂ : (curve q).toAffine.Nonsingular (pointX q v) (pointY q v))
    (h₃ : (curve q).toAffine.Nonsingular (pointX q w) (pointY q w)) :
    (WeierstrassCurve.Affine.Point.some (pointX q (v * w)) (pointY q (v * w)) h₁ :
        (curve q).toAffine.Point)
        = WeierstrassCurve.Affine.Point.some (pointX q v) (pointY q v) h₂ +
          WeierstrassCurve.Affine.Point.some (pointX q w) (pointY q w) h₃ ∨
      (WeierstrassCurve.Affine.Point.some (pointX q (v * w)) (pointY q (v * w)) h₁ :
        (curve q).toAffine.Point)
        = -(WeierstrassCurve.Affine.Point.some (pointX q v) (pointY q v) h₂ +
          WeierstrassCurve.Affine.Point.some (pointX q w) (pointY q w) h₃) :=
  point_mul_eq_add_or_neg_of_sum_of_diff (hyps.sum v w hp) hd1 hp hxne h₁ h₂ h₃

theorem point_mul_eq_add_of_sum_of_diff
    (hsum_vw : (pointX q (v * w) + pointX q (v * w⁻¹)) * (pointX q v - pointX q w) ^ 2 =
      symSumNum q (pointX q v) (pointX q w))
    (hsum_der : (pointX q ((v * w) * v⁻¹) + pointX q ((v * w) * v⁻¹⁻¹)) *
        (pointX q (v * w) - pointX q v⁻¹) ^ 2 =
      symSumNum q (pointX q (v * w)) (pointX q v⁻¹))
    (hdiff_vw : (pointX q (v * w) - pointX q (v * w⁻¹)) * (pointX q v - pointX q w) ^ 2 =
      -((2 * pointY q v + pointX q v) * (2 * pointY q w + pointX q w)))
    (hdiff_der : (pointX q ((v * w) * v⁻¹) - pointX q ((v * w) * v⁻¹⁻¹)) *
        (pointX q (v * w) - pointX q v⁻¹) ^ 2 =
      -((2 * pointY q (v * w) + pointX q (v * w)) *
        (2 * pointY q v⁻¹ + pointX q v⁻¹)))
    (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1)
    (hp : AddParams q v w) (hxne : pointX q v ≠ pointX q w)
    (hp' : AddParams q (v * w) v⁻¹) (hxne' : pointX q (v * w) ≠ pointX q v)
    (h₁ : (curve q).toAffine.Nonsingular (pointX q (v * w)) (pointY q (v * w)))
    (h₂ : (curve q).toAffine.Nonsingular (pointX q v) (pointY q v))
    (h₃ : (curve q).toAffine.Nonsingular (pointX q w) (pointY q w))
    (hP2 : (WeierstrassCurve.Affine.Point.some (pointX q v) (pointY q v) h₂ :
        (curve q).toAffine.Point)
        + WeierstrassCurve.Affine.Point.some (pointX q v) (pointY q v) h₂ ≠ 0) :
    (WeierstrassCurve.Affine.Point.some (pointX q (v * w)) (pointY q (v * w)) h₁ :
        (curve q).toAffine.Point)
      = WeierstrassCurve.Affine.Point.some (pointX q v) (pointY q v) h₂ +
        WeierstrassCurve.Affine.Point.some (pointX q w) (pointY q w) h₃ := by
  have hvw0 : v * w ≠ 0 := mul_ne_zero hp.u_ne_zero hp.v_ne_zero
  have hprod0 : (v * w) * v⁻¹ ≠ 0 := mul_ne_zero hvw0 (inv_ne_zero hp.u_ne_zero)
  have h₄ : (curve q).toAffine.Nonsingular (pointX q ((v * w) * v⁻¹))
      (pointY q ((v * w) * v⁻¹)) :=
    nonsingular_point hq0 hq hprod0 hp'.offLattice_mul
  have hinv0 : v⁻¹ ≠ 0 := inv_ne_zero hp.u_ne_zero
  have hinvOff : OffLattice q v⁻¹ := OffLattice.inv hq0 hp.offLattice_u
  have h₅ : (curve q).toAffine.Nonsingular (pointX q v⁻¹) (pointY q v⁻¹) :=
    nonsingular_point hq0 hq hinv0 hinvOff
  set R := (WeierstrassCurve.Affine.Point.some (pointX q (v * w)) (pointY q (v * w)) h₁ :
    (curve q).toAffine.Point) with hR_def
  set P := (WeierstrassCurve.Affine.Point.some (pointX q v) (pointY q v) h₂ :
    (curve q).toAffine.Point) with hP_def
  set Q := (WeierstrassCurve.Affine.Point.some (pointX q w) (pointY q w) h₃ :
    (curve q).toAffine.Point) with hQ_def
  have hxneDer : pointX q (v * w) ≠ pointX q v⁻¹ := by
    rw [pointX_inv hq0 hp.u_ne_zero hp.offLattice_u]
    exact hxne'
  have hder := point_mul_eq_add_or_neg_of_sum_of_diff hsum_der hdiff_der hp' hxneDer h₄ h₁ h₅
  have helem : (v * w) * v⁻¹ = w := by
    rw [mul_comm v w, mul_assoc, mul_inv_cancel₀ hp.u_ne_zero, mul_one]
  have e₄ : (WeierstrassCurve.Affine.Point.some (pointX q ((v * w) * v⁻¹))
      (pointY q ((v * w) * v⁻¹)) h₄ : (curve q).toAffine.Point) = Q :=
    point_some_congr (congrArg (pointX q) helem) (congrArg (pointY q) helem) h₄ h₃
  have e₅ : (WeierstrassCurve.Affine.Point.some (pointX q v⁻¹) (pointY q v⁻¹) h₅ :
      (curve q).toAffine.Point) = -P :=
    point_inv_eq_neg hq0 hq hp.u_ne_zero hp.offLattice_u h₅ h₂
  rw [e₄, e₅] at hder
  rcases hder with hder | hder
  · calc R = P + (R + -P) := by abel
      _ = P + Q := by rw [← hder]
  · rcases point_mul_eq_add_or_neg_of_sum_of_diff hsum_vw hdiff_vw hp hxne h₁ h₂ h₃
      with hmain | hmain
    · exact hmain
    · exfalso
      apply hP2
      have k1 : R + (P + Q) = 0 := by rw [hR_def, hmain]; abel
      have k2 : Q + (R + -P) = 0 := by rw [hder]; abel
      calc P + P = (R + (P + Q)) - (Q + (R + -P)) := by abel
        _ = 0 - 0 := by rw [k1, k2]
        _ = 0 := by abel

theorem point_mul_eq_add_of_symAddHyps_of_diffHyp (hyps : SymAddHyps q) (hdiff : DiffHyp q)
    (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1)
    (hp : AddParams q v w) (hxne : pointX q v ≠ pointX q w)
    (hp' : AddParams q (v * w) v⁻¹) (hxne' : pointX q (v * w) ≠ pointX q v)
    (h₁ : (curve q).toAffine.Nonsingular (pointX q (v * w)) (pointY q (v * w)))
    (h₂ : (curve q).toAffine.Nonsingular (pointX q v) (pointY q v))
    (h₃ : (curve q).toAffine.Nonsingular (pointX q w) (pointY q w))
    (hP2 : (WeierstrassCurve.Affine.Point.some (pointX q v) (pointY q v) h₂ :
        (curve q).toAffine.Point)
        + WeierstrassCurve.Affine.Point.some (pointX q v) (pointY q v) h₂ ≠ 0) :
    (WeierstrassCurve.Affine.Point.some (pointX q (v * w)) (pointY q (v * w)) h₁ :
        (curve q).toAffine.Point)
      = WeierstrassCurve.Affine.Point.some (pointX q v) (pointY q v) h₂ +
        WeierstrassCurve.Affine.Point.some (pointX q w) (pointY q w) h₃ :=
  point_mul_eq_add_of_sum_of_diff (hyps.sum v w hp)
    (hyps.sum (v * w) v⁻¹ hp') (hdiff v w hp) (hdiff (v * w) v⁻¹ hp')
    hq0 hq hp hxne hp' hxne' h₁ h₂ h₃ hP2

end TateCurve

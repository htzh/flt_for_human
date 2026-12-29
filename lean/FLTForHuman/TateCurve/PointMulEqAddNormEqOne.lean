/-
  The unit-circle point-addition law on the Tate curve.

  Ported statement (pin `aa2d8b3`):
  `Theorems/Thm_TateCurve_point_mul_eq_add_of_norm_eq_one.lean`.
  The proof is Route-2: the local addition theorem over the norm-one
  annulus from `TateCurve/PointAddAnnulus.lean`, together with the
  roots-of-unity perturbation avoiding collisions.

  spec-pin: Theorems/Thm_TateCurve_point_mul_eq_add_of_norm_eq_one.lean
  spec-pin: P2M/Sol/S_TateCurve_point_mul_eq_add_of_norm_eq_one.lean
-/
module

public import FLTForHuman.TateCurve.PointAddAnnulus

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped NNReal
open TateCurve WeierstrassCurve.Affine

private lemma point_mul_eq_add_of_norm_eq_one' {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [DecidableEq K] [IsAlgClosed K]
    {q : K} (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1)
    {v w : K} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hv1 : v ≠ 1) (hw1 : w ≠ 1)
    (hvw : v * w ≠ 1)
    (h₁ : (curve q).toAffine.Nonsingular (pointX q (v * w)) (pointY q (v * w)))
    (h₂ : (curve q).toAffine.Nonsingular (pointX q v) (pointY q v))
    (h₃ : (curve q).toAffine.Nonsingular (pointX q w) (pointY q w)) :
    (WeierstrassCurve.Affine.Point.some (pointX q (v * w)) (pointY q (v * w)) h₁ :
        (curve q).toAffine.Point)
      = WeierstrassCurve.Affine.Point.some (pointX q v) (pointY q v) h₂ +
        WeierstrassCurve.Affine.Point.some (pointX q w) (pointY q w) h₃ := by
  have hq1 : ‖q‖ < 1 := by exact_mod_cast hq
  have hv0 : v ≠ 0 := ne_zero_of_norm_eq_one hv
  have hw0 : w ≠ 0 := ne_zero_of_norm_eq_one hw
  have hvw0 : v * w ≠ 0 := mul_ne_zero hv0 hw0
  have hv20 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv0
  have hv2w0 : v ^ 2 * w ≠ 0 := mul_ne_zero hv20 hw0

  obtain ⟨s, n, hn0, hsn, hs⟩ := exists_pow_eq_one_forall_ne
    [((1 : K), (1 : K), 1), (v, 1, 1), (1, v, 1), (v, 1, 2), (1, 1, 2), (v * w, 1, 1), (v, w, 1),
      (v ^ 2 * w, 1, 2), (v ^ 2, 1, 2), (1, v * w, 1), (v * w, 1, 2)]
    (by
      intro t ht
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hv0, hw0])
  have c0 : (1 : K) * s ^ 1 ≠ 1 := hs ((1 : K), (1 : K), 1) (by simp)
  have c1 : v * s ^ 1 ≠ 1 := hs (v, 1, 1) (by simp)
  have c2 : (1 : K) * s ^ 1 ≠ v := hs (1, v, 1) (by simp)
  have c3 : v * s ^ 2 ≠ 1 := hs (v, 1, 2) (by simp)
  have c4 : (1 : K) * s ^ 2 ≠ 1 := hs (1, 1, 2) (by simp)
  have c5 : v * w * s ^ 1 ≠ 1 := hs (v * w, 1, 1) (by simp)
  have c6 : v * s ^ 1 ≠ w := hs (v, w, 1) (by simp)
  have c7 : v ^ 2 * w * s ^ 2 ≠ 1 := hs (v ^ 2 * w, 1, 2) (by simp)
  have c8 : v ^ 2 * s ^ 2 ≠ 1 := hs (v ^ 2, 1, 2) (by simp)
  have c9 : (1 : K) * s ^ 1 ≠ v * w := hs (1, v * w, 1) (by simp)
  have c10 : v * w * s ^ 2 ≠ 1 := hs (v * w, 1, 2) (by simp)
  simp only [one_mul, pow_one] at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10

  have hs1 : ‖s‖ = 1 := norm_eq_one_of_pow_eq_one hn0 hsn
  have hsv : ‖s * v‖ = 1 := by rw [norm_mul, hs1, hv, one_mul]
  have hvwn : ‖v * w‖ = 1 := by rw [norm_mul, hv, hw, one_mul]
  have hsvw : ‖s * v * w‖ = 1 := by rw [norm_mul, hsv, hw, one_mul]

  have e_sv1 : s * v ≠ 1 := by rwa [mul_comm] at c1
  have e_s_v : s ≠ v := c2
  have e_ssv : s ^ 2 * v ≠ 1 := by rwa [mul_comm] at c3
  have e_svw1 : s * v * w ≠ 1 := by
    intro h; apply c5; rw [← h]; ring
  have e_svw1' : s * (v * w) ≠ 1 := by rw [← mul_assoc]; exact e_svw1
  have e_sv_w : s * v ≠ w := by rwa [mul_comm] at c6
  have e_svsvw : (s * v) ^ 2 * w ≠ 1 := by
    intro h; apply c7; rw [← h]; ring
  have e_svsv : (s * v) ^ 2 ≠ 1 := by
    intro h; apply c8; rw [← h]; ring
  have e_s_vw : s ≠ v * w := c9
  have e_ssvw : s ^ 2 * (v * w) ≠ 1 := by
    intro h; apply c10; rw [← h]; ring

  have hns_s := nonsingular_of_norm_one hq0 hq hs1 c0
  have hns_sv := nonsingular_of_norm_one hq0 hq hsv e_sv1
  have hns_svw := nonsingular_of_norm_one hq0 hq hsvw e_svw1
  have hns_svw' : (curve q).toAffine.Nonsingular (pointX q (s * (v * w)))
      (pointY q (s * (v * w))) := by
    rw [← mul_assoc]; exact hns_svw

  have A1 := point_mul_eq_add_of_norm_one hq0 hq hs1 hv c0 hv1 e_sv1 e_s_v e_ssv c4
    hns_sv hns_s h₂
  have A2 := point_mul_eq_add_of_norm_one hq0 hq hsv hw e_sv1 hw1 e_svw1 e_sv_w e_svsvw e_svsv
    hns_svw hns_sv h₃
  have A3 := point_mul_eq_add_of_norm_one hq0 hq hs1 hvwn c0 hvw e_svw1' e_s_vw e_ssvw c4
    hns_svw' hns_s h₁

  have e13 : (WeierstrassCurve.Affine.Point.some (pointX q (s * v * w))
      (pointY q (s * v * w)) hns_svw : (curve q).toAffine.Point)
      = WeierstrassCurve.Affine.Point.some (pointX q (s * (v * w)))
        (pointY q (s * (v * w))) hns_svw' :=
    point_some_congr (by rw [mul_assoc]) (by rw [mul_assoc]) _ _
  have key : (WeierstrassCurve.Affine.Point.some (pointX q s) (pointY q s) hns_s :
      (curve q).toAffine.Point)
      + WeierstrassCurve.Affine.Point.some (pointX q (v * w)) (pointY q (v * w)) h₁
      = WeierstrassCurve.Affine.Point.some (pointX q s) (pointY q s) hns_s
        + (WeierstrassCurve.Affine.Point.some (pointX q v) (pointY q v) h₂
          + WeierstrassCurve.Affine.Point.some (pointX q w) (pointY q w) h₃) := by
    rw [← A3, ← e13, A2, A1, add_assoc]
  exact add_left_cancel key

universe u in
theorem TateCurve.point_mul_eq_add_of_norm_eq_one
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [DecidableEq K] [IsAlgClosed K]
    {q : K} (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) {v w : K} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hv1 : v ≠ 1) (hw1 : w ≠ 1) (hvw : v * w ≠ 1)
    (h₁ : (curve q).toAffine.Nonsingular (pointX q (v * w)) (pointY q (v * w)))
    (h₂ : (curve q).toAffine.Nonsingular (pointX q v) (pointY q v))
    (h₃ : (curve q).toAffine.Nonsingular (pointX q w) (pointY q w)) :
    (Point.some (pointX q (v * w)) (pointY q (v * w)) h₁ : (curve q).toAffine.Point)
      = Point.some (pointX q v) (pointY q v) h₂ + Point.some (pointX q w) (pointY q w) h₃ :=
  point_mul_eq_add_of_norm_eq_one' hq0 hq hv hw hv1 hw1 hvw h₁ h₂ h₃

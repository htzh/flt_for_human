/-
  The norm-at-most-one point-addition law on the Tate curve.

  Ported statement with the recorded deviation: the `norm_le_one` leaf carries
  the extra hypothesis `‖w‖ < 1` (satisfied at the WP1 call sites).  The proof
  is Route-2, via the annulus-local addition theorem and the norm-one
  perturbation avoiding collisions.
-/
module

public import FLTForHuman.TateCurve.PointAddAnnulus

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped NNReal
open TateCurve WeierstrassCurve.Affine

private lemma ne_zero_of_norm_lt {K : Type*} [NontriviallyNormedField K]
    {q a : K} (h : ‖q‖ < ‖a‖) : a ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at h
  exact (not_lt.mpr (norm_nonneg q)) h

private lemma main_of_le {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [DecidableEq K] [IsAlgClosed K]
    {q : K} (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1)
    {v w : K} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hqvw : ‖q‖ < ‖v * w‖)
    (hwv : ‖w‖ ≤ ‖v‖) (hwlt : ‖w‖ < 1)
    (hv1 : v ≠ 1) (hw1 : w ≠ 1) (hvw : v * w ≠ 1)
    (h₁ : (curve q).toAffine.Nonsingular (pointX q (v * w)) (pointY q (v * w)))
    (h₂ : (curve q).toAffine.Nonsingular (pointX q v) (pointY q v))
    (h₃ : (curve q).toAffine.Nonsingular (pointX q w) (pointY q w)) :
    (WeierstrassCurve.Affine.Point.some (pointX q (v * w)) (pointY q (v * w)) h₁ :
        (curve q).toAffine.Point)
      = WeierstrassCurve.Affine.Point.some (pointX q v) (pointY q v) h₂ +
        WeierstrassCurve.Affine.Point.some (pointX q w) (pointY q w) h₃ := by
  have hq1 : ‖q‖ < 1 := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < ‖q‖ := norm_pos_iff.mpr hq0

  set u : K := v * w with hu
  have hnu : ‖u‖ = ‖v‖ * ‖w‖ := norm_mul v w
  have hnu1 : ‖u‖ ≤ 1 := by rw [hnu]; exact (mul_le_of_le_one_left (norm_nonneg w) hv).trans hw
  have hqv : ‖q‖ < ‖v‖ := lt_of_lt_of_le hqvw (by
    rw [hnu]
    exact mul_le_of_le_one_right (norm_nonneg v) hw)
  have hqw : ‖q‖ < ‖w‖ := lt_of_lt_of_le hqvw (by
    rw [hnu]
    exact mul_le_of_le_one_left (norm_nonneg w) hv)
  have hv0 : v ≠ 0 := ne_zero_of_norm_lt hqv
  have hw0 : w ≠ 0 := ne_zero_of_norm_lt hqw
  have hu0 : u ≠ 0 := mul_ne_zero hv0 hw0
  have hvpos : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv0
  have hwpos : (0 : ℝ) < ‖w‖ := norm_pos_iff.mpr hw0
  have hv20 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv0
  have hv2w0 : v ^ 2 * w ≠ 0 := mul_ne_zero hv20 hw0
  have hvwi0 : v * w⁻¹ ≠ 0 := mul_ne_zero hv0 (inv_ne_zero hw0)

  obtain ⟨s, n, hn0, hsn, hs⟩ := exists_pow_eq_one_forall_ne
    [((1 : K), (1 : K), 1), (v, 1, 1), (1, v, 1), (v, 1, 2), (1, 1, 2), (u, 1, 1), (1, u, 1),
      (u, 1, 2), (v * w⁻¹, q⁻¹, 1), (v * w⁻¹, 1, 1), (v, w, 1), (v ^ 2 * w, 1, 2),
      (v ^ 2 * w, q, 2), (v ^ 2, 1, 2), (v ^ 2, q, 2)]
    (by
      intro t ht
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl <;>
        simp [hv0, hw0, hu0])
  have c1 : (1 : K) * s ^ 1 ≠ 1 := hs ((1 : K), (1 : K), 1) (by simp)
  have c2 : v * s ^ 1 ≠ 1 := hs (v, 1, 1) (by simp)
  have c3 : (1 : K) * s ^ 1 ≠ v := hs (1, v, 1) (by simp)
  have c5 : v * s ^ 2 ≠ 1 := hs (v, 1, 2) (by simp)
  have c6 : (1 : K) * s ^ 2 ≠ 1 := hs (1, 1, 2) (by simp)
  have c7 : u * s ^ 1 ≠ 1 := hs (u, 1, 1) (by simp)
  have c8 : (1 : K) * s ^ 1 ≠ u := hs (1, u, 1) (by simp)
  have c9 : u * s ^ 2 ≠ 1 := hs (u, 1, 2) (by simp)
  have c10 : v * w⁻¹ * s ^ 1 ≠ q⁻¹ := hs (v * w⁻¹, q⁻¹, 1) (by simp)
  have c11 : v * w⁻¹ * s ^ 1 ≠ 1 := hs (v * w⁻¹, 1, 1) (by simp)
  have c12 : v * s ^ 1 ≠ w := hs (v, w, 1) (by simp)
  have c13 : v ^ 2 * w * s ^ 2 ≠ 1 := hs (v ^ 2 * w, 1, 2) (by simp)
  have c14 : v ^ 2 * w * s ^ 2 ≠ q := hs (v ^ 2 * w, q, 2) (by simp)
  have c15 : v ^ 2 * s ^ 2 ≠ 1 := hs (v ^ 2, 1, 2) (by simp)
  have c16 : v ^ 2 * s ^ 2 ≠ q := hs (v ^ 2, q, 2) (by simp)
  simp only [one_mul, pow_one] at c1 c2 c3 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16

  have hs1 : ‖s‖ = 1 := norm_eq_one_of_pow_eq_one hn0 hsn
  have hs0 : s ≠ 0 := by intro h; rw [h, norm_zero] at hs1; exact zero_ne_one hs1
  have hns : ∀ x : K, ‖s * x‖ = ‖x‖ := fun x => by rw [norm_mul, hs1, one_mul]
  have hnss : ∀ x : K, ‖s ^ 2 * x‖ = ‖x‖ := fun x => by
    rw [norm_mul, norm_pow, hs1, one_pow, one_mul]

  have P_s : OffLattice q s := offLattice_of_norm_eq_one hq0 hq1 hs1 c1
  have P_ss : OffLattice q (s ^ 2) :=
    offLattice_of_norm_eq_one hq0 hq1 (by rw [norm_pow, hs1, one_pow]) c6
  have P_v : OffLattice q v := offLattice_of_annulus hq0 hq1 hqv hv hv1
  have P_w : OffLattice q w := offLattice_of_annulus hq0 hq1 hqw hw hw1
  have P_u : OffLattice q u := offLattice_of_annulus hq0 hq1 hqvw hnu1 hvw
  have P_sv : OffLattice q (s * v) :=
    offLattice_of_annulus hq0 hq1 (by rw [hns]; exact hqv) (by rw [hns]; exact hv)
      (by rwa [mul_comm] at c2)
  have P_su : OffLattice q (s * u) :=
    offLattice_of_annulus hq0 hq1 (by rw [hns]; exact hqvw) (by rw [hns]; exact hnu1)
      (by rwa [mul_comm] at c7)
  have P_siv : OffLattice q (s⁻¹ * v) := by
    refine offLattice_of_annulus hq0 hq1 (by rw [norm_mul, norm_inv, hs1, inv_one, one_mul]; exact hqv)
      (by rw [norm_mul, norm_inv, hs1, inv_one, one_mul]; exact hv) ?_
    intro h; apply c3
    have h2 : s * (s⁻¹ * v) = s * 1 := by rw [h]
    rw [← mul_assoc, mul_inv_cancel₀ hs0, one_mul, mul_one] at h2
    exact h2.symm
  have P_siu : OffLattice q (s⁻¹ * u) := by
    refine offLattice_of_annulus hq0 hq1 (by rw [norm_mul, norm_inv, hs1, inv_one, one_mul]; exact hqvw)
      (by rw [norm_mul, norm_inv, hs1, inv_one, one_mul]; exact hnu1) ?_
    intro h; apply c8
    have h2 : s * (s⁻¹ * u) = s * 1 := by rw [h]
    rw [← mul_assoc, mul_inv_cancel₀ hs0, one_mul, mul_one] at h2
    exact h2.symm
  have P_svi : OffLattice q (s * v⁻¹) := by
    have h := OffLattice.inv hq0 P_siv
    rwa [mul_inv_rev, inv_inv, mul_comm] at h
  have P_sui : OffLattice q (s * u⁻¹) := by
    have h := OffLattice.inv hq0 P_siu
    rwa [mul_inv_rev, inv_inv, mul_comm] at h
  have P_ssv : OffLattice q (s ^ 2 * v) :=
    offLattice_of_annulus hq0 hq1 (by rw [hnss]; exact hqv) (by rw [hnss]; exact hv)
      (by rwa [mul_comm] at c5)
  have P_ssu : OffLattice q (s ^ 2 * u) :=
    offLattice_of_annulus hq0 hq1 (by rw [hnss]; exact hqvw) (by rw [hnss]; exact hnu1)
      (by rwa [mul_comm] at c9)
  have P_svwi : OffLattice q (s * v * w⁻¹) := by
    have hnorm : ‖s * v * w⁻¹‖ = ‖v‖ * ‖w‖⁻¹ := by rw [norm_mul, hns, norm_inv]
    refine offLattice_of_one_le hq0 hq1 ?_ ?_ ?_ ?_
    · rw [hnorm, ← div_eq_mul_inv, one_le_div hwpos]; exact hwv
    · rw [hnorm]
      calc ‖v‖ * ‖w‖⁻¹ ≤ 1 * ‖w‖⁻¹ :=
            mul_le_mul_of_nonneg_right hv (inv_nonneg.mpr (norm_nonneg w))
        _ = ‖w‖⁻¹ := one_mul _
        _ < ‖q‖⁻¹ := (inv_lt_inv₀ hwpos hqpos).mpr hqw
    · intro h; apply c11; rw [← h]; ring
    · intro h; apply c10; rw [← h]; ring
  have hqsq_v2w : ‖q‖ ^ 2 < ‖v ^ 2 * w‖ := by
    have h : ‖v ^ 2 * w‖ = ‖v‖ * ‖u‖ := by rw [hu, norm_mul, norm_mul, norm_pow, sq, mul_assoc]
    rw [h, sq]
    exact mul_lt_mul'' hqv hqvw hqpos.le hqpos.le
  have hv2w1 : ‖v ^ 2 * w‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg w) (pow_le_one₀ (norm_nonneg v) hv)).trans hw
  have P_ssvvw : OffLattice q (s ^ 2 * (v ^ 2 * w)) :=
    offLattice_of_annulus_sq hq0 hq1 (by rw [hnss]; exact hqsq_v2w) (by rw [hnss]; exact hv2w1)
      (by intro h; apply c13; rw [← h]; ring) (by intro h; apply c14; rw [← h]; ring)
  have hqsq_v2 : ‖q‖ ^ 2 < ‖v ^ 2‖ := by
    rw [norm_pow]; exact pow_lt_pow_left₀ hqv hqpos.le two_ne_zero
  have hv21 : ‖v ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg v) hv
  have P_ssvv : OffLattice q (s ^ 2 * v ^ 2) :=
    offLattice_of_annulus_sq hq0 hq1 (by rw [hnss]; exact hqsq_v2) (by rw [hnss]; exact hv21)
      (by intro h; apply c15; rw [← h]; ring) (by intro h; apply c16; rw [← h]; ring)

  have hns_s : (curve q).toAffine.Nonsingular (pointX q s) (pointY q s) :=
    nonsingular_point hq0 hq hs0 P_s
  have hns_sv : (curve q).toAffine.Nonsingular (pointX q (s * v)) (pointY q (s * v)) :=
    nonsingular_point hq0 hq (mul_ne_zero hs0 hv0) P_sv
  have hns_su : (curve q).toAffine.Nonsingular (pointX q (s * u)) (pointY q (s * u)) :=
    nonsingular_point hq0 hq (mul_ne_zero hs0 hu0) P_su
  have hns_svw : (curve q).toAffine.Nonsingular (pointX q (s * v * w)) (pointY q (s * v * w)) := by
    rw [mul_assoc]; exact hns_su

  have X_s_v : pointX q s ≠ pointX q v := by
    intro hX
    rcases eq_or_mul_eq_one_of_pointX_eq hq0 hq hs0 hv0 P_s P_v hs1.le hv
      (by rw [hns]; exact hqv) hX with h | h
    · exact c3 h
    · exact c2 (by rwa [mul_comm] at h)
  have X_s_u : pointX q s ≠ pointX q u := by
    intro hX
    rcases eq_or_mul_eq_one_of_pointX_eq hq0 hq hs0 hu0 P_s P_u hs1.le hnu1
      (by rw [hns]; exact hqvw) hX with h | h
    · exact c8 h
    · exact c7 (by rwa [mul_comm] at h)
  have X_sv_s : pointX q (s * v) ≠ pointX q s := by
    intro hX
    rcases eq_or_mul_eq_one_of_pointX_eq hq0 hq (mul_ne_zero hs0 hv0) hs0 P_sv P_s
      (by rw [hns]; exact hv) hs1.le (by rw [mul_comm, hns, hns]; exact hqv) hX with h | h
    · apply hv1
      have h2 : s⁻¹ * (s * v) = s⁻¹ * s := by rw [h]
      rwa [← mul_assoc, inv_mul_cancel₀ hs0, one_mul] at h2
    · apply c5; rw [← h]; ring
  have X_su_s : pointX q (s * u) ≠ pointX q s := by
    intro hX
    rcases eq_or_mul_eq_one_of_pointX_eq hq0 hq (mul_ne_zero hs0 hu0) hs0 P_su P_s
      (by rw [hns]; exact hnu1) hs1.le (by rw [mul_comm, hns, hns]; exact hqvw) hX with h | h
    · apply hvw
      have h2 : s⁻¹ * (s * u) = s⁻¹ * s := by rw [h]
      rwa [← mul_assoc, inv_mul_cancel₀ hs0, one_mul] at h2
    · apply c9; rw [← h]; ring
  have X_sv_w : pointX q (s * v) ≠ pointX q w := by
    intro hX
    rcases eq_or_mul_eq_one_of_pointX_eq hq0 hq (mul_ne_zero hs0 hv0) hw0 P_sv P_w
      (by rw [hns]; exact hv) hw (by rw [mul_assoc, hns]; exact hqvw) hX with h | h
    · exact c12 (by rwa [mul_comm] at h)
    · apply c7; rw [← h, hu]; ring
  have X_svw_sv : pointX q (s * v * w) ≠ pointX q (s * v) := by
    intro hX
    have hside : ‖q‖ < ‖s * v * w * (s * v)‖ ∨ ‖s * v * w‖ ≠ ‖s * v‖ := by
      by_cases hw1' : ‖w‖ = 1
      · left
        have hv1' : ‖v‖ = 1 := le_antisymm hv (hw1' ▸ hwv)
        simp only [norm_mul, hs1, hv1', hw1', one_mul]; exact hq1
      · right
        simp only [norm_mul, hs1, one_mul]
        intro h
        apply hw1'
        have h2 : ‖v‖ * ‖w‖ = ‖v‖ * 1 := by rw [h, mul_one]
        exact mul_left_cancel₀ hvpos.ne' h2
    rcases eq_or_of_pointX_eq hq0 hq (by rw [mul_assoc, hns]; exact hqvw)
      (by rw [mul_assoc, hns]; exact hnu1) (by rw [hns]; exact hqv) (by rw [hns]; exact hv)
      (by rw [mul_assoc]; exact P_su) P_sv hside hX with h | h | h
    · apply hw1
      have h2 : (s * v)⁻¹ * (s * v * w) = (s * v)⁻¹ * (s * v) := by rw [h]
      rwa [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hs0 hv0), one_mul] at h2
    · apply c13; rw [← h]; ring
    · apply c14; rw [← h]; ring

  -- Norm-band data for the three local additions.
  have hbv : QBand q v := qband_of_bounds hq0 hq1 hqv hv
  have hbw : QBand q w := qband_of_bounds hq0 hq1 hqw hw
  have hbu : QBand q u := qband_of_bounds hq0 hq1 hqvw hnu1
  have hbs : QBand q s := qband_of_norm_eq_one hq0 hq1 hs1
  have hbs2 : QBand q (s ^ 2) :=
    qband_of_norm_eq_one hq0 hq1 (by rw [norm_pow, hs1, one_pow])
  have hbsv : QBand q (s * v) := qband_mul_norm_one_left hs1 hbv
  have hbsu : QBand q (s * u) := qband_mul_norm_one_left hs1 hbu
  have hbsvi : QBand q (s * v⁻¹) :=
    qband_mul_norm_one_left hs1 (qband_inv hq0 hbv)
  have hbsui : QBand q (s * u⁻¹) :=
    qband_mul_norm_one_left hs1 (qband_inv hq0 hbu)
  have hb_vw : QBand q (v * w⁻¹) :=
    qband_div_of_bounds hq0 hq1 hqv hv hqw hw
  have hbab2 : QBand q ((s * v) * w) := by
    have heq : (s * v) * w = s * u := by rw [hu]; ring
    rw [heq]; exact hbsu
  have hbabi2 : QBand q ((s * v) * w⁻¹) := by
    have heq : (s * v) * w⁻¹ = s * (v * w⁻¹) := by ring
    rw [heq]; exact qband_mul_norm_one_left hs1 hb_vw
  have hq_v2 : ‖q‖ < ‖v ^ 2‖ := by
    have hle : ‖u‖ ≤ ‖v ^ 2‖ := by
      rw [hu, norm_mul, norm_pow, pow_two]
      exact mul_le_mul_of_nonneg_left hwv (norm_nonneg v)
    exact lt_of_lt_of_le hqvw hle
  have hv2band : QBand q (v ^ 2) := qband_of_bounds hq0 hq1 hq_v2 hv21
  have hba2_2 : QBand q ((s * v) ^ 2) := by
    have heq : (s * v) ^ 2 = s ^ 2 * v ^ 2 := by ring
    rw [heq]
    exact qband_mul_norm_one_left (by rw [norm_pow, hs1, one_pow]) hv2band
  have hnorm_s2v : ‖s ^ 2 * v‖ = ‖v‖ := by rw [norm_mul, norm_pow, hs1, one_pow, one_mul]
  have hnorm_s2u : ‖s ^ 2 * u‖ = ‖u‖ := by rw [norm_mul, norm_pow, hs1, one_pow, one_mul]

  have A1 := point_mul_eq_add_of_qband (q := q) hq0 hq hs0 hv0 P_s P_v P_sv P_svi P_ss P_ssv
    X_s_v X_sv_s hns_sv hns_s h₂ hbs hbv hbsv hbsvi hbs2 hs1.le hv
    (Or.inl (by rw [hnorm_s2v]; exact hqv))
  have A3 := point_mul_eq_add_of_qband (q := q) hq0 hq hs0 hu0 P_s P_u P_su P_sui P_ss P_ssu
    X_s_u X_su_s hns_su hns_s h₁ hbs hbu hbsu hbsui hbs2 hs1.le hnu1
    (Or.inl (by rw [hnorm_s2u]; exact hqvw))
  have A2 := point_mul_eq_add_of_qband (q := q) hq0 hq (mul_ne_zero hs0 hv0) hw0 P_sv P_w
    (by rw [mul_assoc]; exact P_su) P_svwi
    (by rw [show (s * v) ^ 2 = s ^ 2 * v ^ 2 by ring]; exact P_ssvv)
    (by rw [show (s * v) ^ 2 * w = s ^ 2 * (v ^ 2 * w) by ring]; exact P_ssvvw)
    X_sv_w X_svw_sv hns_svw hns_sv h₃ hbsv hbw hbab2 hbabi2 hba2_2
    (by rw [hns v]; exact hv) hw (Or.inr hwlt)

  have e13 : (WeierstrassCurve.Affine.Point.some (pointX q (s * v * w))
      (pointY q (s * v * w)) hns_svw : (curve q).toAffine.Point)
      = WeierstrassCurve.Affine.Point.some (pointX q (s * u)) (pointY q (s * u)) hns_su :=
    point_some_congr (by rw [mul_assoc]) (by rw [mul_assoc]) _ _
  have key : (WeierstrassCurve.Affine.Point.some (pointX q s) (pointY q s) hns_s :
      (curve q).toAffine.Point)
      + WeierstrassCurve.Affine.Point.some (pointX q u) (pointY q u) h₁
      = WeierstrassCurve.Affine.Point.some (pointX q s) (pointY q s) hns_s
        + (WeierstrassCurve.Affine.Point.some (pointX q v) (pointY q v) h₂
          + WeierstrassCurve.Affine.Point.some (pointX q w) (pointY q w) h₃) := by
    rw [← A3, ← e13, A2, A1, add_assoc]
  exact add_left_cancel key

universe u in
theorem TateCurve.point_mul_eq_add_of_norm_le_one
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [DecidableEq K] [IsAlgClosed K]
    {q : K} (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) {v w : K} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hwlt : ‖w‖ < 1) (hqvw : ‖q‖ < ‖v * w‖) (hv1 : v ≠ 1) (hw1 : w ≠ 1) (hvw : v * w ≠ 1)
    (h₁ : (curve q).toAffine.Nonsingular (pointX q (v * w)) (pointY q (v * w)))
    (h₂ : (curve q).toAffine.Nonsingular (pointX q v) (pointY q v))
    (h₃ : (curve q).toAffine.Nonsingular (pointX q w) (pointY q w)) :
    (Point.some (pointX q (v * w)) (pointY q (v * w)) h₁ : (curve q).toAffine.Point)
      = Point.some (pointX q v) (pointY q v) h₂ + Point.some (pointX q w) (pointY q w) h₃ := by
  rcases le_total ‖w‖ ‖v‖ with hle | hle
  · exact main_of_le hq0 hq hv hw hqvw hle hwlt hv1 hw1 hvw h₁ h₂ h₃
  · have hqwv : ‖q‖ < ‖w * v‖ := by rwa [mul_comm]
    have hwv : w * v ≠ 1 := by rwa [mul_comm]
    have h₁' : (curve q).toAffine.Nonsingular (pointX q (w * v)) (pointY q (w * v)) := by
      rw [mul_comm]; exact h₁
    have hwlt' : ‖v‖ < 1 := lt_of_le_of_lt hle hwlt
    have h := main_of_le hq0 hq hw hv hqwv hle hwlt' hw1 hv1 hwv h₁' h₃ h₂
    rw [add_comm] at h
    rw [← h]
    exact point_some_congr (by rw [mul_comm]) (by rw [mul_comm]) _ _

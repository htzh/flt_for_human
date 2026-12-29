/-
  Annulus-local point addition for the Tate curve, using the Route-2
  universal identities transferred through `KPower` presentations.
-/
module

public import FLTForHuman.ModularCurve.TateXSeriesTransfer
public import FLTForHuman.TateCurve.PointSeparation

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped NNReal
open IsUltrametricDist Filter
open ModularCurve.TateX

namespace TateCurve

section QBand

variable {K : Type*} [NontriviallyNormedField K]

/-- The multiplicative band in which the two-sided `q`-series converge absolutely. -/
def QBand (q a : K) : Prop := ‖q‖ < ‖a‖ ∧ ‖a‖ < ‖q‖⁻¹

lemma qband_of_bounds {q a : K} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hqa : ‖q‖ < ‖a‖) (ha1 : ‖a‖ ≤ 1) : QBand q a := by
  have hqpos : (0 : ℝ) < ‖q‖ := norm_pos_iff.mpr hq0
  refine ⟨hqa, lt_of_le_of_lt ha1 ?_⟩
  exact (one_lt_inv_iff₀.mpr ⟨hqpos, hq⟩)

lemma qband_of_norm_eq_one {q a : K} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ha : ‖a‖ = 1) :
    QBand q a :=
  qband_of_bounds hq0 hq (by simpa [ha] using hq) ha.le

lemma qband_inv {q a : K} (hq0 : q ≠ 0) (h : QBand q a) : QBand q a⁻¹ := by
  have hqpos : (0 : ℝ) < ‖q‖ := norm_pos_iff.mpr hq0
  have hapos : (0 : ℝ) < ‖a‖ := lt_trans hqpos h.1
  constructor
  · rw [norm_inv]
    have hi := (inv_lt_inv₀ (inv_pos.mpr hqpos) hapos).2 h.2
    simpa using hi
  · rw [norm_inv]
    exact (inv_lt_inv₀ hapos hqpos).2 h.1

lemma qband_mul_norm_one_left {q a b : K} (ha : ‖a‖ = 1) (h : QBand q b) :
    QBand q (a * b) := by
  rcases h with ⟨h1, h2⟩
  constructor <;> simp only [norm_mul, ha, one_mul] <;> assumption

lemma qband_div_of_bounds {q a b : K} (hq0 : q ≠ 0) (_hq : ‖q‖ < 1)
    (hqa : ‖q‖ < ‖a‖) (ha1 : ‖a‖ ≤ 1) (hqb : ‖q‖ < ‖b‖) (hb1 : ‖b‖ ≤ 1) :
    QBand q (a * b⁻¹) := by
  have hqpos : (0 : ℝ) < ‖q‖ := norm_pos_iff.mpr hq0
  have hbpos : (0 : ℝ) < ‖b‖ := lt_trans hqpos hqb
  have hbinv : 1 ≤ ‖b‖⁻¹ := ((one_le_inv₀ hbpos).mpr hb1)
  have hqinvpos : (0 : ℝ) < ‖q‖⁻¹ := inv_pos.mpr hqpos
  constructor
  · rw [norm_mul, norm_inv]
    calc ‖q‖ < ‖a‖ := hqa
      _ = ‖a‖ * 1 := (mul_one ‖a‖).symm
      _ ≤ ‖a‖ * ‖b‖⁻¹ := mul_le_mul_of_nonneg_left hbinv (norm_nonneg a)
  · rw [norm_mul, norm_inv]
    have hb_lt : ‖b‖⁻¹ < ‖q‖⁻¹ := (inv_lt_inv₀ hbpos hqpos).2 hqb
    calc ‖a‖ * ‖b‖⁻¹ ≤ 1 * ‖b‖⁻¹ :=
          mul_le_mul_of_nonneg_right ha1 (inv_nonneg.mpr (norm_nonneg b))
      _ = ‖b‖⁻¹ := one_mul _
      _ < ‖q‖⁻¹ := hb_lt

lemma qband_inv_mul {q a : K} (hq0 : q ≠ 0) (_hq : ‖q‖ < 1)
    (hq2 : ‖q‖ ^ 2 < ‖a‖) (ha1 : ‖a‖ < 1) : QBand q (q⁻¹ * a) := by
  have hqpos : (0 : ℝ) < ‖q‖ := norm_pos_iff.mpr hq0
  have hqinvpos : (0 : ℝ) < ‖q‖⁻¹ := inv_pos.mpr hqpos
  constructor
  · rw [norm_mul, norm_inv]
    have hq2' : ‖q‖ * ‖q‖ < ‖a‖ := by simpa [pow_two] using hq2
    calc ‖q‖ = ‖q‖ * 1 := (mul_one _).symm
      _ = ‖q‖ * (‖q‖ * ‖q‖⁻¹) := by rw [mul_inv_cancel₀ (ne_of_gt hqpos), mul_one]
      _ = ‖q‖ * ‖q‖ * ‖q‖⁻¹ := by ring
      _ < ‖a‖ * ‖q‖⁻¹ := mul_lt_mul_of_pos_right hq2' hqinvpos
      _ = ‖q‖⁻¹ * ‖a‖ := by ring
  · rw [norm_mul, norm_inv]
    calc ‖q‖⁻¹ * ‖a‖ < ‖q‖⁻¹ * 1 :=
          mul_lt_mul_of_pos_left ha1 hqinvpos
      _ = ‖q‖⁻¹ := mul_one _

end QBand

section KPowerBand

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

lemma KPower_pointX_of_qband {q a : K} (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) (ha0 : a ≠ 0)
    (ha : OffLattice q a) (hb : QBand q a) :
    KPower q (XSeries K a) (pointX q a) := by
  have hq1 : ‖q‖ < 1 := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < ‖q‖ := norm_pos_iff.mpr hq0
  have hapos : (0 : ℝ) < ‖a‖ := norm_pos_iff.mpr ha0
  have hqa_lt1 : ‖q‖ * ‖a‖ < 1 := by
    have h := mul_lt_mul_of_pos_left hb.2 hqpos
    rwa [mul_inv_cancel₀ (ne_of_gt hqpos)] at h
  have hqu : ‖q * a‖₊ < 1 := by
    exact_mod_cast (by rwa [norm_mul] : ‖q * a‖ < 1)
  have hqa_inv_lt1 : ‖q‖ * ‖a‖⁻¹ < 1 := by
    have h := mul_lt_mul_of_pos_right hb.1 (inv_pos.mpr hapos)
    rwa [mul_inv_cancel₀ (ne_of_gt hapos)] at h
  have hqu' : ‖q * a⁻¹‖₊ < 1 := by
    exact_mod_cast (by rwa [norm_mul, norm_inv] : ‖q * a⁻¹‖ < 1)
  exact KPower_pointX hq0 hq ha0 ha hqu hqu'

lemma KPower_pointY_of_qband {q a : K} (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) (ha0 : a ≠ 0)
    (ha : OffLattice q a) (hb : QBand q a) :
    KPower q (YSeries K a) (pointY q a) := by
  have hq1 : ‖q‖ < 1 := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < ‖q‖ := norm_pos_iff.mpr hq0
  have hapos : (0 : ℝ) < ‖a‖ := norm_pos_iff.mpr ha0
  have hqa_lt1 : ‖q‖ * ‖a‖ < 1 := by
    have h := mul_lt_mul_of_pos_left hb.2 hqpos
    rwa [mul_inv_cancel₀ (ne_of_gt hqpos)] at h
  have hqu : ‖q * a‖₊ < 1 := by
    exact_mod_cast (by rwa [norm_mul] : ‖q * a‖ < 1)
  have hqa_inv_lt1 : ‖q‖ * ‖a‖⁻¹ < 1 := by
    have h := mul_lt_mul_of_pos_right hb.1 (inv_pos.mpr hapos)
    rwa [mul_inv_cancel₀ (ne_of_gt hapos)] at h
  have hqu' : ‖q * a⁻¹‖₊ < 1 := by
    exact_mod_cast (by rwa [norm_mul, norm_inv] : ‖q * a⁻¹‖ < 1)
  exact KPower_pointY hq0 hq ha0 ha hqu hqu'

end KPowerBand

section LocalIdentities

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {q : K}

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma qoff_one {a : K} (ha : OffLattice q a) : a ≠ 1 := by
  simpa using ha 0

lemma sum_of_qband {u v : K} (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu : OffLattice q u) (hv : OffLattice q v)
    (huv : OffLattice q (u * v)) (huvinv : OffLattice q (u * v⁻¹))
    (hne : u ≠ v)
    (hbu : QBand q u) (hbv : QBand q v)
    (hbuv : QBand q (u * v)) (hbuvinv : QBand q (u * v⁻¹)) :
    (pointX q (u * v) + pointX q (u * v⁻¹)) * (pointX q u - pointX q v) ^ 2 =
      symSumNum q (pointX q u) (pointX q v) := by
  have hu1 : u ≠ 1 := qoff_one hu
  have hv1 : v ≠ 1 := qoff_one hv
  have hcd : u * v ≠ 1 := by
    have h := huv 0
    simpa using h
  have hdc : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let f : ModularCurve.TateX.URing0 →+* K :=
    ModularCurve.TateX.evalL0 K u v hu0 hv0 hu1 hv1 hcd hdc
  have hmap := congrArg (fun p => PowerSeries.map f p)
    (ModularCurve.TateX.USumLeft_eq_USumRight)
  change PowerSeries.map f ModularCurve.TateX.USumLeft =
    PowerSeries.map f ModularCurve.TateX.USumRight at hmap
  rw [ModularCurve.TateX.map_USumLeft_evalL0 (F := K) u v hu0 hv0 hu1 hv1 hcd hdc,
    ModularCurve.TateX.map_USumRight_evalL0 (F := K) u v hu0 hv0 hu1 hv1 hcd hdc] at hmap
  exact sum_identity_of_series_eq
    (KPower_pointX_of_qband hq0 hq hu0 hu hbu)
    (KPower_pointX_of_qband hq0 hq hv0 hv hbv)
    (KPower_pointX_of_qband hq0 hq (mul_ne_zero hu0 hv0) huv hbuv)
    (KPower_pointX_of_qband hq0 hq (mul_ne_zero hu0 (inv_ne_zero hv0)) huvinv hbuvinv)
    (KPower_a4 (K := K) hq) (KPower_a6 (K := K) hq) hmap

lemma diff_of_qband {u v : K} (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu : OffLattice q u) (hv : OffLattice q v)
    (huv : OffLattice q (u * v)) (huvinv : OffLattice q (u * v⁻¹))
    (hne : u ≠ v)
    (hbu : QBand q u) (hbv : QBand q v)
    (hbuv : QBand q (u * v)) (hbuvinv : QBand q (u * v⁻¹)) :
    (pointX q (u * v) - pointX q (u * v⁻¹)) * (pointX q u - pointX q v) ^ 2 =
      -((2 * pointY q u + pointX q u) * (2 * pointY q v + pointX q v)) := by
  have hu1 : u ≠ 1 := qoff_one hu
  have hv1 : v ≠ 1 := qoff_one hv
  have hcd : u * v ≠ 1 := by
    have h := huv 0
    simpa using h
  have hdc : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let f : ModularCurve.TateX.URing0 →+* K :=
    ModularCurve.TateX.evalL0 K u v hu0 hv0 hu1 hv1 hcd hdc
  have hmap := congrArg (fun p => PowerSeries.map f p)
    (ModularCurve.TateX.UDiff_eq)
  change PowerSeries.map f ModularCurve.TateX.UDiffLeft =
    PowerSeries.map f ModularCurve.TateX.UDiffRight at hmap
  rw [ModularCurve.TateX.map_UDiffLeft_evalL0 (F := K) u v hu0 hv0 hu1 hv1 hcd hdc,
    ModularCurve.TateX.map_UDiffRight_evalL0 (F := K) u v hu0 hv0 hu1 hv1 hcd hdc] at hmap
  exact diff_identity_of_series_eq
    (KPower_pointX_of_qband hq0 hq hu0 hu hbu)
    (KPower_pointY_of_qband hq0 hq hu0 hu hbu)
    (KPower_pointX_of_qband hq0 hq hv0 hv hbv)
    (KPower_pointY_of_qband hq0 hq hv0 hv hbv)
    (KPower_pointX_of_qband hq0 hq (mul_ne_zero hu0 hv0) huv hbuv)
    (KPower_pointX_of_qband hq0 hq (mul_ne_zero hu0 (inv_ne_zero hv0)) huvinv hbuvinv)
    hmap

lemma dbl_of_qband {u : K} (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1)
    (hu0 : u ≠ 0) (hu : OffLattice q u) (hu2 : OffLattice q (u ^ 2))
    (hbu : QBand q u) (hbu2 : QBand q (u ^ 2)) :
    pointX q (u ^ 2) * ((curve q).Ψ₂Sq).eval (pointX q u) =
      ((curve q).Φ 2).eval (pointX q u) := by
  have hu1 : u ≠ 1 := qoff_one hu
  have hu2ne : u ^ 2 ≠ 1 := by simpa using hu2 0
  have hc2 : (1 : K) - u ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hu2ne)
  let f : ModularCurve.TateX.URingSq →+* K :=
    ModularCurve.TateX.evalLSq K u 1 hu0 one_ne_zero hu1 hc2
  have hmap := congrArg (fun p => PowerSeries.map f p)
    (ModularCurve.TateX.UDbl_eq)
  change PowerSeries.map f ModularCurve.TateX.UDblLeft =
    PowerSeries.map f ModularCurve.TateX.UDblRight at hmap
  rw [ModularCurve.TateX.map_UDblLeft_evalLSq (F := K) u 1 hu0 one_ne_zero hu1 hc2,
    ModularCurve.TateX.map_UDblRight_evalLSq (F := K) u 1 hu0 one_ne_zero hu1 hc2] at hmap
  have huu2 : u * u = u ^ 2 := by ring
  have hu2off' : OffLattice q (u * u) := by simpa [pow_two] using hu2
  have hbu2' : QBand q (u * u) := by simpa [pow_two] using hbu2
  have hXu2 : KPower q (XSeries K (u * u)) (pointX q (u * u)) :=
    KPower_pointX_of_qband hq0 hq (mul_ne_zero hu0 hu0) hu2off' hbu2'
  have hEq := hmap
  -- Rewrite the left/right series to the shape used by the transfer lemma.
  have hgoal := dbl_identity_of_series_eq
    (KPower_pointX_of_qband hq0 hq hu0 hu hbu)
    hXu2 (KPower_a4 (K := K) hq) (KPower_a6 (K := K) hq) hEq
  simpa [huu2] using hgoal

lemma pointX_q_inv_mul (hq0 : q ≠ 0) (w : K) :
    pointX q (q⁻¹ * w) = pointX q w := by
  simpa [zpow_neg_one] using pointX_zpow_mul (q := q) (u := w) hq0 (-1)

lemma pointY_q_inv_mul (hq0 : q ≠ 0) (w : K) :
    pointY q (q⁻¹ * w) = pointY q w := by
  simpa [zpow_neg_one] using pointY_zpow_mul (q := q) (u := w) hq0 (-1)

end LocalIdentities

section PointAddition

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

lemma point_mul_eq_add_of_qband {q a b : K}
    [CharZero K] [DecidableEq K]
    (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : OffLattice q a) (hb : OffLattice q b)
    (hab : OffLattice q (a * b)) (habi : OffLattice q (a * b⁻¹))
    (ha2 : OffLattice q (a ^ 2)) (ha2b : OffLattice q (a ^ 2 * b))
    (hxne : pointX q a ≠ pointX q b)
    (hxne' : pointX q (a * b) ≠ pointX q a)
    (h₁ : (curve q).toAffine.Nonsingular (pointX q (a * b)) (pointY q (a * b)))
    (h₂ : (curve q).toAffine.Nonsingular (pointX q a) (pointY q a))
    (h₃ : (curve q).toAffine.Nonsingular (pointX q b) (pointY q b))
    (hba : QBand q a) (hbb : QBand q b)
    (hbab : QBand q (a * b)) (hbabi : QBand q (a * b⁻¹))
    (hba2 : QBand q (a ^ 2))
    (ha1 : ‖a‖ ≤ 1) (hb1 : ‖b‖ ≤ 1)
    (hbd : ‖q‖ < ‖a ^ 2 * b‖ ∨ ‖b‖ < 1) :
    (WeierstrassCurve.Affine.Point.some (pointX q (a * b)) (pointY q (a * b)) h₁ :
        (curve q).toAffine.Point)
      = WeierstrassCurve.Affine.Point.some (pointX q a) (pointY q a) h₂ +
        WeierstrassCurve.Affine.Point.some (pointX q b) (pointY q b) h₃ := by
  have hq1 : ‖q‖ < 1 := by exact_mod_cast hq
  have ha_ne_b : a ≠ b := by
    intro h
    exact hxne (by rw [h])
  have hqpos : (0 : ℝ) < ‖q‖ := norm_pos_iff.mpr hq0
  have hp : AddParams q a b := ⟨hq0, ha0, hb0, ha, hb, hab, habi⟩
  have helem1 : a * b * a⁻¹ = b := by
    rw [mul_comm a b, mul_assoc, mul_inv_cancel₀ ha0, mul_one]
  have helem2 : a * b * a⁻¹⁻¹ = a ^ 2 * b := by rw [inv_inv]; ring
  have hp' : AddParams q (a * b) a⁻¹ := by
    refine ⟨hq0, mul_ne_zero ha0 hb0, inv_ne_zero ha0, hab, OffLattice.inv hq0 ha, ?_, ?_⟩
    · rw [helem1]; exact hb
    · rw [helem2]; exact ha2b
  have hbl : (pointX q (a * b) + pointX q (a * b⁻¹)) * (pointX q a - pointX q b) ^ 2 =
      symSumNum q (pointX q a) (pointX q b) :=
    sum_of_qband hq0 hq ha0 hb0 ha hb hab habi ha_ne_b hba hbb hbab hbabi
  have hdl : (pointX q (a * b) - pointX q (a * b⁻¹)) * (pointX q a - pointX q b) ^ 2 =
      -((2 * pointY q a + pointX q a) * (2 * pointY q b + pointX q b)) :=
    diff_of_qband hq0 hq ha0 hb0 ha hb hab habi ha_ne_b hba hbb hbab hbabi

  have hdbl_a := dbl_of_qband (q := q) hq0 hq ha0 ha ha2 hba hba2
  have hP2 : (WeierstrassCurve.Affine.Point.some (pointX q a) (pointY q a) h₂ :
      (curve q).toAffine.Point)
      + WeierstrassCurve.Affine.Point.some (pointX q a) (pointY q a) h₂ ≠ 0 := by
    have h := two_nsmul_point_ne_zero_of_dbl_at hdbl_a hq0 hq h₂
    rwa [two_nsmul] at h

  have hxneDer : pointX q (a * b) ≠ pointX q a⁻¹ := by
    rw [pointX_inv hq0 ha0 ha]
    exact hxne'
  have ha_ne_binv : a * b ≠ a⁻¹ := by
    intro h
    exact hxneDer (by rw [h])

  have hder_sum : (pointX q ((a * b) * a⁻¹) + pointX q ((a * b) * a⁻¹⁻¹)) *
      (pointX q (a * b) - pointX q a⁻¹) ^ 2 =
      symSumNum q (pointX q (a * b)) (pointX q a⁻¹) := by
    by_cases hlow : ‖q‖ < ‖a ^ 2 * b‖
    · have hba2b : QBand q (a ^ 2 * b) := by
        refine ⟨hlow, ?_⟩
        have hle : ‖a ^ 2 * b‖ ≤ 1 := by
          rw [norm_mul, norm_pow]
          exact (mul_le_of_le_one_left (norm_nonneg b) (pow_le_one₀ (norm_nonneg a) ha1)).trans hb1
        exact lt_of_le_of_lt hle (one_lt_inv_iff₀.mpr ⟨hqpos, hq1⟩)
      have hb_inv : OffLattice q (a * b * a⁻¹⁻¹) := by
        rw [helem2]; exact ha2b
      exact sum_of_qband hq0 hq (mul_ne_zero ha0 hb0) (inv_ne_zero ha0) hab
        (OffLattice.inv hq0 ha) (by rw [helem1]; exact hb) hb_inv ha_ne_binv
        hbab (qband_inv hq0 hba) (by rw [helem1]; exact hbb) (by rw [helem2]; exact hba2b)
    · have hb_lt : ‖b‖ < 1 := by
        rcases hbd with hlt | hlt
        · exact absurd hlt hlow
        · exact hlt
      let c' : K := q⁻¹ * (a * b)
      have hab_norm_lt1 : ‖a * b‖ < 1 := by
        by_contra hge
        have hge' : 1 ≤ ‖a * b‖ := le_of_not_gt hge
        have hnorm : ‖a ^ 2 * b‖ = ‖a‖ * ‖a * b‖ := by
          rw [show a ^ 2 * b = a * (a * b) by ring, norm_mul]
        have hgt : ‖q‖ < ‖a ^ 2 * b‖ := by
          rw [hnorm]
          calc ‖q‖ < ‖a‖ := hba.1
            _ = ‖a‖ * 1 := (mul_one _).symm
            _ ≤ ‖a‖ * ‖a * b‖ := mul_le_mul_of_nonneg_left hge' (norm_nonneg a)
        exact hlow hgt
      have hq2_ab : ‖q‖ ^ 2 < ‖a * b‖ := by
        rw [norm_mul, pow_two]
        calc ‖q‖ * ‖q‖ < ‖a‖ * ‖q‖ :=
              mul_lt_mul_of_pos_right hba.1 hqpos
          _ < ‖a‖ * ‖b‖ :=
              mul_lt_mul_of_pos_left hbb.1 (lt_trans hqpos hba.1)
      have hc'band : QBand q c' := qband_inv_mul hq0 hq1 hq2_ab hab_norm_lt1
      have hprod_eq : c' * a⁻¹ = q⁻¹ * b := by
        unfold c'
        calc q⁻¹ * (a * b) * a⁻¹ = q⁻¹ * ((a * b) * a⁻¹) := by ring
          _ = q⁻¹ * b := by rw [helem1]
      have hratio_eq : c' * a⁻¹⁻¹ = q⁻¹ * (a ^ 2 * b) := by
        unfold c'
        rw [inv_inv]
        ring
      have hq2_a2b : ‖q‖ ^ 2 < ‖a ^ 2 * b‖ := by
        have hnorm : ‖a ^ 2 * b‖ = ‖a‖ * ‖a * b‖ := by
          rw [show a ^ 2 * b = a * (a * b) by ring, norm_mul]
        rw [hnorm, pow_two]
        calc ‖q‖ * ‖q‖ < ‖a‖ * ‖q‖ :=
              mul_lt_mul_of_pos_right hba.1 hqpos
          _ < ‖a‖ * ‖a * b‖ :=
              mul_lt_mul_of_pos_left hbab.1 (lt_trans hqpos hba.1)
      have ha2b_lt1 : ‖a ^ 2 * b‖ < 1 := lt_of_le_of_lt (le_of_not_gt hlow) hq1
      have hband_prod_shift : QBand q (q⁻¹ * b) := by
        have hq2_b : ‖q‖ ^ 2 < ‖b‖ := by
          have hq2ltq : ‖q‖ ^ 2 < ‖q‖ := by nlinarith [hqpos, hq1]
          exact lt_trans hq2ltq hbb.1
        exact qband_inv_mul hq0 hq1 hq2_b hb_lt
      have hband_ratio_shift : QBand q (q⁻¹ * (a ^ 2 * b)) :=
        qband_inv_mul hq0 hq1 hq2_a2b ha2b_lt1
      have hc'0 : c' ≠ 0 :=
        mul_ne_zero (inv_ne_zero hq0) (mul_ne_zero ha0 hb0)
      have hc'off : OffLattice q c' := by
        have h := OffLattice.zpow_mul (q := q) hq0 (-1) hab
        simpa [c', zpow_neg_one] using h
      have hprod_off : OffLattice q (c' * a⁻¹) := by
        rw [hprod_eq]
        have h := OffLattice.zpow_mul (q := q) hq0 (-1) hb
        simpa [zpow_neg_one] using h
      have hratio_off : OffLattice q (c' * a⁻¹⁻¹) := by
        rw [hratio_eq]
        have h := OffLattice.zpow_mul (q := q) hq0 (-1) ha2b
        simpa [zpow_neg_one] using h
      have hc'pt : pointX q c' = pointX q (a * b) := by
        unfold c'
        exact pointX_q_inv_mul hq0 (a * b)
      have hprod_pt : pointX q (c' * a⁻¹) = pointX q (a * b * a⁻¹) := by
        have heq : c' * a⁻¹ = q⁻¹ * (a * b * a⁻¹) := by
          unfold c'
          ring
        rw [heq]
        exact pointX_q_inv_mul hq0 (a * b * a⁻¹)
      have hratio_pt : pointX q (c' * a⁻¹⁻¹) = pointX q (a * b * a⁻¹⁻¹) := by
        have heq : c' * a⁻¹⁻¹ = q⁻¹ * (a * b * a⁻¹⁻¹) := by
          unfold c'
          ring
        rw [heq]
        exact pointX_q_inv_mul hq0 (a * b * a⁻¹⁻¹)
      have hne_shift : c' ≠ a⁻¹ := by
        intro h
        apply hxneDer
        rw [← hc'pt, h]
      have hshift := sum_of_qband (q := q) hq0 hq hc'0 (inv_ne_zero ha0)
        hc'off (OffLattice.inv hq0 ha) hprod_off hratio_off hne_shift
        hc'band (qband_inv hq0 hba) (by rwa [hprod_eq]) (by rwa [hratio_eq])
      rw [hc'pt, hprod_pt, hratio_pt] at hshift
      exact hshift

  have hder_diff : (pointX q ((a * b) * a⁻¹) - pointX q ((a * b) * a⁻¹⁻¹)) *
      (pointX q (a * b) - pointX q a⁻¹) ^ 2 =
      -((2 * pointY q (a * b) + pointX q (a * b)) *
        (2 * pointY q a⁻¹ + pointX q a⁻¹)) := by
    by_cases hlow : ‖q‖ < ‖a ^ 2 * b‖
    · have hba2b : QBand q (a ^ 2 * b) := by
        refine ⟨hlow, ?_⟩
        have hle : ‖a ^ 2 * b‖ ≤ 1 := by
          rw [norm_mul, norm_pow]
          exact (mul_le_of_le_one_left (norm_nonneg b) (pow_le_one₀ (norm_nonneg a) ha1)).trans hb1
        exact lt_of_le_of_lt hle (one_lt_inv_iff₀.mpr ⟨hqpos, hq1⟩)
      have hb_inv : OffLattice q (a * b * a⁻¹⁻¹) := by
        rw [helem2]; exact ha2b
      exact diff_of_qband hq0 hq (mul_ne_zero ha0 hb0) (inv_ne_zero ha0) hab
        (OffLattice.inv hq0 ha) (by rw [helem1]; exact hb) hb_inv ha_ne_binv
        hbab (qband_inv hq0 hba) (by rw [helem1]; exact hbb) (by rw [helem2]; exact hba2b)
    · have hb_lt : ‖b‖ < 1 := by
        rcases hbd with hlt | hlt
        · exact absurd hlt hlow
        · exact hlt
      let c' : K := q⁻¹ * (a * b)
      have hab_norm_lt1 : ‖a * b‖ < 1 := by
        by_contra hge
        have hge' : 1 ≤ ‖a * b‖ := le_of_not_gt hge
        have hnorm : ‖a ^ 2 * b‖ = ‖a‖ * ‖a * b‖ := by
          rw [show a ^ 2 * b = a * (a * b) by ring, norm_mul]
        have hgt : ‖q‖ < ‖a ^ 2 * b‖ := by
          rw [hnorm]
          calc ‖q‖ < ‖a‖ := hba.1
            _ = ‖a‖ * 1 := (mul_one _).symm
            _ ≤ ‖a‖ * ‖a * b‖ := mul_le_mul_of_nonneg_left hge' (norm_nonneg a)
        exact hlow hgt
      have hq2_ab : ‖q‖ ^ 2 < ‖a * b‖ := by
        rw [norm_mul, pow_two]
        calc ‖q‖ * ‖q‖ < ‖a‖ * ‖q‖ :=
              mul_lt_mul_of_pos_right hba.1 hqpos
          _ < ‖a‖ * ‖b‖ :=
              mul_lt_mul_of_pos_left hbb.1 (lt_trans hqpos hba.1)
      have hc'band : QBand q c' := qband_inv_mul hq0 hq1 hq2_ab hab_norm_lt1
      have hprod_eq : c' * a⁻¹ = q⁻¹ * b := by
        unfold c'
        calc q⁻¹ * (a * b) * a⁻¹ = q⁻¹ * ((a * b) * a⁻¹) := by ring
          _ = q⁻¹ * b := by rw [helem1]
      have hratio_eq : c' * a⁻¹⁻¹ = q⁻¹ * (a ^ 2 * b) := by
        unfold c'
        rw [inv_inv]
        ring
      have hq2_a2b : ‖q‖ ^ 2 < ‖a ^ 2 * b‖ := by
        have hnorm : ‖a ^ 2 * b‖ = ‖a‖ * ‖a * b‖ := by
          rw [show a ^ 2 * b = a * (a * b) by ring, norm_mul]
        rw [hnorm, pow_two]
        calc ‖q‖ * ‖q‖ < ‖a‖ * ‖q‖ :=
              mul_lt_mul_of_pos_right hba.1 hqpos
          _ < ‖a‖ * ‖a * b‖ :=
              mul_lt_mul_of_pos_left hbab.1 (lt_trans hqpos hba.1)
      have ha2b_lt1 : ‖a ^ 2 * b‖ < 1 := lt_of_le_of_lt (le_of_not_gt hlow) hq1
      have hband_prod_shift : QBand q (q⁻¹ * b) := by
        have hq2_b : ‖q‖ ^ 2 < ‖b‖ := by
          have hq2ltq : ‖q‖ ^ 2 < ‖q‖ := by nlinarith [hqpos, hq1]
          exact lt_trans hq2ltq hbb.1
        exact qband_inv_mul hq0 hq1 hq2_b hb_lt
      have hband_ratio_shift : QBand q (q⁻¹ * (a ^ 2 * b)) :=
        qband_inv_mul hq0 hq1 hq2_a2b ha2b_lt1
      have hc'0 : c' ≠ 0 :=
        mul_ne_zero (inv_ne_zero hq0) (mul_ne_zero ha0 hb0)
      have hc'off : OffLattice q c' := by
        have h := OffLattice.zpow_mul (q := q) hq0 (-1) hab
        simpa [c', zpow_neg_one] using h
      have hprod_off : OffLattice q (c' * a⁻¹) := by
        rw [hprod_eq]
        have h := OffLattice.zpow_mul (q := q) hq0 (-1) hb
        simpa [zpow_neg_one] using h
      have hratio_off : OffLattice q (c' * a⁻¹⁻¹) := by
        rw [hratio_eq]
        have h := OffLattice.zpow_mul (q := q) hq0 (-1) ha2b
        simpa [zpow_neg_one] using h
      have hc'pt : pointX q c' = pointX q (a * b) := by
        unfold c'
        exact pointX_q_inv_mul hq0 (a * b)
      have hc'yt : pointY q c' = pointY q (a * b) := by
        unfold c'
        exact pointY_q_inv_mul hq0 (a * b)
      have hprod_pt : pointX q (c' * a⁻¹) = pointX q (a * b * a⁻¹) := by
        have heq : c' * a⁻¹ = q⁻¹ * (a * b * a⁻¹) := by
          unfold c'
          ring
        rw [heq]
        exact pointX_q_inv_mul hq0 (a * b * a⁻¹)
      have hratio_pt : pointX q (c' * a⁻¹⁻¹) = pointX q (a * b * a⁻¹⁻¹) := by
        have heq : c' * a⁻¹⁻¹ = q⁻¹ * (a * b * a⁻¹⁻¹) := by
          unfold c'
          ring
        rw [heq]
        exact pointX_q_inv_mul hq0 (a * b * a⁻¹⁻¹)
      have hne_shift : c' ≠ a⁻¹ := by
        intro h
        apply hxneDer
        rw [← hc'pt, h]
      have hshift := diff_of_qband (q := q) hq0 hq hc'0 (inv_ne_zero ha0)
        hc'off (OffLattice.inv hq0 ha) hprod_off hratio_off hne_shift
        hc'band (qband_inv hq0 hba) (by rwa [hprod_eq]) (by rwa [hratio_eq])
      rw [hc'pt, hc'yt, hprod_pt, hratio_pt] at hshift
      exact hshift

  exact point_mul_eq_add_of_sum_of_diff hbl hder_sum hdl hder_diff
    hq0 hq hp hxne hp' hxne' h₁ h₂ h₃ hP2

lemma point_mul_eq_add_of_norm_one {q a b : K}
    [CharZero K] [DecidableEq K]
    (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab1 : a * b ≠ 1)
    (hab : a ≠ b) (haab : a ^ 2 * b ≠ 1) (haa : a ^ 2 ≠ 1)
    (h₁ : (curve q).toAffine.Nonsingular (pointX q (a * b)) (pointY q (a * b)))
    (h₂ : (curve q).toAffine.Nonsingular (pointX q a) (pointY q a))
    (h₃ : (curve q).toAffine.Nonsingular (pointX q b) (pointY q b)) :
    (WeierstrassCurve.Affine.Point.some (pointX q (a * b)) (pointY q (a * b)) h₁ :
        (curve q).toAffine.Point)
      = WeierstrassCurve.Affine.Point.some (pointX q a) (pointY q a) h₂ +
        WeierstrassCurve.Affine.Point.some (pointX q b) (pointY q b) h₃ := by
  have hq1 : ‖q‖ < 1 := by exact_mod_cast hq
  have ha0 : a ≠ 0 := ne_zero_of_norm_eq_one ha
  have hb0 : b ≠ 0 := ne_zero_of_norm_eq_one hb
  have hnab : ‖a * b‖ = 1 := by rw [norm_mul, ha, hb, one_mul]
  have hnainv : ‖a⁻¹‖ = 1 := by rw [norm_inv, ha, inv_one]
  have hnabinv : ‖a * b⁻¹‖ = 1 := by rw [norm_mul, norm_inv, ha, hb, inv_one, one_mul]
  have hnaab : ‖a ^ 2 * b‖ = 1 := by rw [norm_mul, norm_pow, ha, hb]; norm_num
  have hnaa : ‖a ^ 2‖ = 1 := by rw [norm_pow, ha]; norm_num
  have habinv1 : a * b⁻¹ ≠ 1 := by
    intro h
    apply hab
    have h2 : a * b⁻¹ * b = 1 * b := by rw [h]
    rwa [mul_assoc, inv_mul_cancel₀ hb0, mul_one, one_mul] at h2
  have hainv1 : a⁻¹ ≠ 1 := by
    intro h
    apply ha1
    rw [← inv_inv a, h, inv_one]
  have hxne : pointX q a ≠ pointX q b :=
    pointX_ne_of_norm_one hq0 hq ha hb ha1 hb1 hab hab1
  have hxne' : pointX q (a * b) ≠ pointX q a := by
    refine pointX_ne_of_norm_one hq0 hq hnab ha hab1 ha1 ?_ ?_
    · intro h
      apply hb1
      exact mul_left_cancel₀ ha0 (by rw [h, mul_one])
    · rw [show a * b * a = a ^ 2 * b by ring]
      exact haab
  have hba : QBand q a := qband_of_norm_eq_one hq0 hq1 ha
  have hbb : QBand q b := qband_of_norm_eq_one hq0 hq1 hb
  have hbab : QBand q (a * b) := qband_of_norm_eq_one hq0 hq1 hnab
  have hbabi : QBand q (a * b⁻¹) := qband_of_norm_eq_one hq0 hq1 hnabinv
  have hba2 : QBand q (a ^ 2) := qband_of_norm_eq_one hq0 hq1 hnaa
  exact point_mul_eq_add_of_qband hq0 hq ha0 hb0
    (offLattice_of_norm_eq_one hq0 hq1 ha ha1)
    (offLattice_of_norm_eq_one hq0 hq1 hb hb1)
    (offLattice_of_norm_eq_one hq0 hq1 hnab hab1)
    (offLattice_of_norm_eq_one hq0 hq1 hnabinv habinv1)
    (offLattice_of_norm_eq_one hq0 hq1 hnaa haa)
    (offLattice_of_norm_eq_one hq0 hq1 hnaab haab)
    hxne hxne' h₁ h₂ h₃ hba hbb hbab hbabi hba2 ha.le hb.le
    (Or.inl (by rw [hnaab]; exact hq1))

end PointAddition

end TateCurve

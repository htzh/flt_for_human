/-
  Addition of two toric points on the Tate curve in characteristic zero:
  for `c, d ∈ F` with `c, d ≠ 0, 1`, the points `toricPoint F 1 c` and
  `toricPoint F 1 d` add to the zero point when `c * d = 1` and otherwise to
  `toricPoint F 1 (c * d)`.

  FLT provenance, pinned `aa2d8b3`:
  `Theorems/Thm_ModularCurve_toricPoint_add_toricPoint_of_charZero.lean` and
  `P2M/Sol/S_ModularCurve_toricPoint_add_toricPoint_of_charZero.lean`.
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_toricPoint_add_toricPoint_of_charZero.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_toricPoint_add_toricPoint_of_charZero.lean

  The proof follows the pin's `main_analytic`, with the point-addition step
  supplied by the unit-circle leaf
  `TateCurve.point_mul_eq_add_of_norm_eq_one`. Pin scaffold (`p2m_*`, attribute
  walls) and the duplicated valuation prelude are not transcribed.

  spec-pin: Theorems/Thm_ModularCurve_toricPoint_add_toricPoint_of_charZero.lean
  spec-pin: P2M/Sol/S_ModularCurve_toricPoint_add_toricPoint_of_charZero.lean
-/
module

public import FLTForHuman.ModularCurve.TateCurve.HahnRationalValuation
public import FLTForHuman.TateCurve.PointMulEqAddNormEqOne
public import FLTForHuman.ModularCurve.TateCurve.QPow
public import FLTForHuman.ModularCurve.Defs.KatzLevelPCusps
public import FLTForHuman.ModularCurve.Defs.Laurent

@[expose] public section

set_option autoImplicit false

noncomputable section

open HahnSeries HahnSeries.XAdicRat TateCurve WeierstrassCurve WeierstrassCurve.Affine
open scoped Topology Uniformity NNReal LaurentSeries.XAdic HahnSeries.XAdicRat

namespace ModularCurve

universe u
variable (F : Type u) [Field F]

private theorem curve_eq_tateLaurent :
    TateCurve.curve ((HahnSeries.single (1 : ℤ) (1 : F) : LaurentSeries F) ^ 1) = tateLaurent F := by
  rw [ModularCurve.tateCurve_curve_X_pow_eq_tateBase F 1]
  show (tateLaurent F).map (qExpand F 1) = tateLaurent F
  ext <;> simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, qExpand_one_apply]

private theorem pointX_C_eq {a : F} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    TateCurve.pointX ((HahnSeries.single (1 : ℤ) (1 : F) : LaurentSeries F) ^ 1)
      (HahnSeries.C a) = (toricPoint F 1 a).1 := by
  have h := ModularCurve.tateCurve_pointX_C_eq_tateToricPoint_fst F 1 (Units.mk0 a ha0)
    (by rw [Units.val_mk0]; exact ha1)
  rw [Units.val_mk0] at h
  rw [h, tateToricPoint_eq_toricPoint, Units.val_mk0]

private theorem pointY_C_eq {a : F} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    TateCurve.pointY ((HahnSeries.single (1 : ℤ) (1 : F) : LaurentSeries F) ^ 1)
      (HahnSeries.C a) = (toricPoint F 1 a).2 := by
  have h := ModularCurve.tateCurve_pointY_C_eq_tateToricPoint_snd F 1 (Units.mk0 a ha0)
    (by rw [Units.val_mk0]; exact ha1)
  rw [Units.val_mk0] at h
  rw [h, tateToricPoint_eq_toricPoint, Units.val_mk0]

variable [CharZero F]

private theorem main_analytic [DecidableEq (LaurentSeries F)]
    (c d : F) (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1) :
    let q : LaurentSeries F := (HahnSeries.single (1 : ℤ) (1 : F) : LaurentSeries F) ^ 1
    ∃ (hc : (curve q).toAffine.Nonsingular (pointX q (HahnSeries.C c)) (pointY q (HahnSeries.C c)))
      (hd : (curve q).toAffine.Nonsingular (pointX q (HahnSeries.C d)) (pointY q (HahnSeries.C d))),
      (c * d = 1 →
        (Point.some _ _ hc : (curve q).toAffine.Point) + Point.some _ _ hd = 0) ∧
      (c * d ≠ 1 →
        ∃ hcd : (curve q).toAffine.Nonsingular (pointX q (HahnSeries.C (c * d)))
            (pointY q (HahnSeries.C (c * d))),
          (Point.some _ _ hc : (curve q).toAffine.Point) + Point.some _ _ hd
            = Point.some _ _ hcd) := by
  intro q
  have : CharZero (LaurentSeries F) := LaurentSeries.XAdic.charZero F

  have hq0 : q ≠ 0 := LaurentSeries.XAdic.X_pow_ne_zero F 1
  have hqn : ‖q‖₊ < 1 := LaurentSeries.XAdic.nnnorm_X_pow_lt_one F one_ne_zero
  have hq1 : ‖q‖ < 1 := by exact_mod_cast hqn

  have hCn : ∀ {a : F}, a ≠ 0 → ‖(HahnSeries.C a : LaurentSeries F)‖ = 1 := fun ha =>
    LaurentSeries.XAdic.norm_C_eq_one ha
  have hC0 : ∀ {a : F}, a ≠ 0 → (HahnSeries.C a : LaurentSeries F) ≠ 0 := fun ha h =>
    ha (HahnSeries.C_injective (h.trans HahnSeries.C_zero.symm))
  have hC1 : ∀ {a : F}, a ≠ 1 → (HahnSeries.C a : LaurentSeries F) ≠ 1 := fun ha h =>
    ha (HahnSeries.C_injective (h.trans HahnSeries.C_one.symm))
  have hns : ∀ {a : F}, a ≠ 0 → a ≠ 1 →
      (curve q).toAffine.Nonsingular (pointX q (HahnSeries.C a)) (pointY q (HahnSeries.C a)) :=
    fun ha0 ha1 => nonsingular_point hq0 hqn (hC0 ha0)
      (offLattice_of_norm_eq_one hq0 hq1 (hCn ha0) (hC1 ha1))

  let Fb : Type u := AlgebraicClosure F
  let ι : LaurentSeries F →+* HahnSeries ℚ Fb := laurentEmb (algebraMap F Fb)
  have : IsAlgClosed (HahnSeries ℚ Fb) := HahnSeries.isAlgClosed_rat
  have : CharZero (HahnSeries ℚ Fb) :=
    charZero_of_injective_ringHom (f := (HahnSeries.C : Fb →+* HahnSeries ℚ Fb))
      HahnSeries.C_injective
  set qH : HahnSeries ℚ Fb := ι q with hqH
  have hqHt : qH = HahnSeries.single (1 : ℚ) (1 : Fb) := by
    rw [hqH]
    show laurentEmb (algebraMap F Fb) ((HahnSeries.single (1 : ℤ) (1 : F) : LaurentSeries F) ^ 1) = _
    rw [pow_one, laurentEmb_single, map_one, Int.cast_one]
  have hqH0 : qH ≠ 0 := (map_ne_zero ι).mpr hq0
  have hqHn : ‖qH‖₊ < 1 := by
    have h : ‖qH‖ < 1 := by
      rw [norm_lt_one_iff, hqHt, HahnSeries.orderTop_single one_ne_zero]
      exact_mod_cast one_pos
    exact_mod_cast h
  have hqH1 : ‖qH‖ < 1 := by exact_mod_cast hqHn

  have hιC : ∀ a : F, ι (HahnSeries.C a) = HahnSeries.C (algebraMap F Fb a) := fun a =>
    laurentEmb_C _ a
  have hιCn : ∀ {a : F}, a ≠ 0 → ‖ι (HahnSeries.C a)‖ = 1 := fun {a} ha => by
    rw [hιC]; exact norm_C_eq_one ((map_ne_zero (algebraMap F Fb)).mpr ha)
  have hιC0 : ∀ {a : F}, a ≠ 0 → ι (HahnSeries.C a) ≠ 0 := fun ha =>
    (map_ne_zero ι).mpr (hC0 ha)
  have hιC1 : ∀ {a : F}, a ≠ 1 → ι (HahnSeries.C a) ≠ 1 := fun ha h =>
    hC1 ha (ι.injective (h.trans (map_one ι).symm))
  have hnsH : ∀ {a : F}, a ≠ 0 → a ≠ 1 →
      (curve qH).toAffine.Nonsingular (pointX qH (ι (HahnSeries.C a)))
        (pointY qH (ι (HahnSeries.C a))) :=
    fun ha0 ha1 => nonsingular_point hqH0 hqHn (hιC0 ha0)
      (offLattice_of_norm_eq_one hqH0 hqH1 (hιCn ha0) (hιC1 ha1))

  have hX : ∀ {a : F}, a ≠ 0 →
      ι (pointX q (HahnSeries.C a)) = pointX qH (ι (HahnSeries.C a)) := fun ha => by
    rw [hqH]; exact laurentEmb_pointX _ hq0 hqn (hC0 ha)
  have hY : ∀ {a : F}, a ≠ 0 →
      ι (pointY q (HahnSeries.C a)) = pointY qH (ι (HahnSeries.C a)) := fun ha => by
    rw [hqH]; exact laurentEmb_pointY _ hq0 hqn (hC0 ha)
  have hcurve : (curve q).map ι = curve qH := by rw [hqH]; exact curve_map_laurentEmb _ hqn

  set xc := pointX q (HahnSeries.C c) with hxc
  set yc := pointY q (HahnSeries.C c) with hyc
  set xd := pointX q (HahnSeries.C d) with hxd
  set yd := pointY q (HahnSeries.C d) with hyd
  refine ⟨hns hc0 hc1, hns hd0 hd1, fun hcd => ?_, fun hcd => ?_⟩
  ·
    have hdc : d = c⁻¹ := eq_inv_of_mul_eq_one_right hcd
    have hv0 := hιC0 hc0
    have hvoff : OffLattice qH (ι (HahnSeries.C c)) :=
      offLattice_of_norm_eq_one hqH0 hqH1 (hιCn hc0) (hιC1 hc1)
    have hinvC : (ι (HahnSeries.C c))⁻¹ = ι (HahnSeries.C d) := by
      rw [hdc, map_inv₀, map_inv₀]
    have hnsInv : (curve qH).toAffine.Nonsingular (pointX qH (ι (HahnSeries.C c))⁻¹)
        (pointY qH (ι (HahnSeries.C c))⁻¹) := by
      rw [hinvC]; exact hnsH hd0 hd1
    have hneg := point_inv_eq_neg hqH0 hqHn hv0 hvoff hnsInv (hnsH hc0 hc1)
    rw [Point.neg_some] at hneg
    simp only [Point.some.injEq] at hneg
    obtain ⟨hxH, hyH⟩ := hneg
    rw [hinvC] at hxH hyH

    have hx : xd = xc := by
      apply ι.injective
      rw [hxd, hxc, hX hd0, hX hc0]; exact hxH
    have hy : yd = (curve q).toAffine.negY xc yc := by
      apply ι.injective
      rw [hyd, hY hd0, hyH, ← hX hc0, ← hY hc0, ← hcurve, map_negY]
    have hy' : yc = (curve q).toAffine.negY xd yd := by
      rw [hy, hx, negY_negY]
    exact Point.add_of_Y_eq hx.symm hy'
  ·
    have hcd0 : c * d ≠ 0 := mul_ne_zero hc0 hd0
    have hmulC : ι (HahnSeries.C (c * d)) = ι (HahnSeries.C c) * ι (HahnSeries.C d) := by
      rw [map_mul, map_mul]
    have hns1 : (curve qH).toAffine.Nonsingular
        (pointX qH (ι (HahnSeries.C c) * ι (HahnSeries.C d)))
        (pointY qH (ι (HahnSeries.C c) * ι (HahnSeries.C d))) := by
      rw [← hmulC]; exact hnsH hcd0 hcd
    have hvw1 : ι (HahnSeries.C c) * ι (HahnSeries.C d) ≠ 1 := by
      rw [← hmulC]; exact hιC1 hcd
    have hsum := TateCurve.point_mul_eq_add_of_norm_eq_one hqH0 hqHn (hιCn hc0) (hιCn hd0)
      (hιC1 hc1) (hιC1 hd1) hvw1 hns1 (hnsH hc0 hc1) (hnsH hd0 hd1)

    have hxyH : ¬(pointX qH (ι (HahnSeries.C c)) = pointX qH (ι (HahnSeries.C d)) ∧
        pointY qH (ι (HahnSeries.C c)) = (curve qH).toAffine.negY
          (pointX qH (ι (HahnSeries.C d))) (pointY qH (ι (HahnSeries.C d)))) := by
      rintro ⟨hx, hy⟩
      rw [Point.add_of_Y_eq hx hy] at hsum
      exact Point.some_ne_zero _ hsum
    rw [Point.add_some hxyH] at hsum
    simp only [Point.some.injEq] at hsum
    obtain ⟨hxH, hyH⟩ := hsum

    set xcd := pointX q (HahnSeries.C (c * d)) with hxcd
    set ycd := pointY q (HahnSeries.C (c * d)) with hycd
    have hxyF : ¬(xc = xd ∧ yc = (curve q).toAffine.negY xd yd) := by
      rintro ⟨hx, hy⟩
      apply hxyH
      refine ⟨?_, ?_⟩
      · rw [← hX hc0, ← hX hd0, ← hxc, ← hxd, hx]
      · rw [← hY hc0, ← hX hd0, ← hY hd0, ← hyc, ← hxd, ← hyd, hy, ← hcurve, map_negY]
    have hx3 : xcd = (curve q).toAffine.addX xc xd ((curve q).toAffine.slope xc xd yc yd) := by
      apply ι.injective
      rw [hxcd, hX hcd0, hmulC, hxH, ← hX hc0, ← hX hd0, ← hY hc0, ← hY hd0, ← hcurve,
        map_slope, map_addX]
    have hy3 : ycd = (curve q).toAffine.addY xc xd yc ((curve q).toAffine.slope xc xd yc yd) := by
      apply ι.injective
      rw [hycd, hY hcd0, hmulC, hyH, ← hX hc0, ← hX hd0, ← hY hc0, ← hY hd0, ← hcurve,
        map_slope, map_addY]
    refine ⟨hns hcd0 hcd, ?_⟩
    rw [Point.add_some hxyF]
    exact point_some_congr hx3.symm hy3.symm _ _

theorem toricPoint_add_toricPoint_of_charZero
    (F : Type u) [Field F] [CharZero F] [DecidableEq (LaurentSeries F)]
    (c d : F) (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1) :
    ∃ (hc : (tateLaurent F).toAffine.Nonsingular (toricPoint F 1 c).1 (toricPoint F 1 c).2)
      (hd : (tateLaurent F).toAffine.Nonsingular (toricPoint F 1 d).1 (toricPoint F 1 d).2),
      (c * d = 1 →
        (Point.some (toricPoint F 1 c).1 (toricPoint F 1 c).2 hc : (tateLaurent F).toAffine.Point)
          + Point.some (toricPoint F 1 d).1 (toricPoint F 1 d).2 hd = 0) ∧
      (c * d ≠ 1 →
        ∃ hcd : (tateLaurent F).toAffine.Nonsingular
            (toricPoint F 1 (c * d)).1 (toricPoint F 1 (c * d)).2,
          (Point.some (toricPoint F 1 c).1 (toricPoint F 1 c).2 hc : (tateLaurent F).toAffine.Point)
            + Point.some (toricPoint F 1 d).1 (toricPoint F 1 d).2 hd
            = Point.some (toricPoint F 1 (c * d)).1 (toricPoint F 1 (c * d)).2 hcd) := by
  obtain ⟨hc, hd, hinv, hmul⟩ := main_analytic F c d hc0 hd0 hc1 hd1
  rw [← curve_eq_tateLaurent F, ← pointX_C_eq F hc0 hc1, ← pointY_C_eq F hc0 hc1,
    ← pointX_C_eq F hd0 hd1, ← pointY_C_eq F hd0 hd1]
  refine ⟨hc, hd, hinv, fun hcd => ?_⟩
  obtain ⟨hcd', h⟩ := hmul hcd
  rw [← pointX_C_eq F (mul_ne_zero hc0 hd0) hcd, ← pointY_C_eq F (mul_ne_zero hc0 hd0) hcd]
  exact ⟨hcd', h⟩

end ModularCurve

end

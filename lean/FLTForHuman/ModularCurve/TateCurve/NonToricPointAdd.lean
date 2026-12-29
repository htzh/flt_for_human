/-
  Addition of a toric point with a non-toric point, of two non-toric points, and
  of a non-toric point with its inverse, on the Tate curve base changed at the
  `M`-th power of the Tate parameter, in characteristic zero.

  FLT provenance, pinned `aa2d8b3`:
  `Theorems/Thm_ModularCurve_toricPoint_add_nonToricPoint_of_charZero.lean` and
  `P2M/Sol/S_ModularCurve_toricPoint_add_nonToricPoint_of_charZero.lean`.
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_toricPoint_add_nonToricPoint_of_charZero.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_toricPoint_add_nonToricPoint_of_charZero.lean

  The proof follows the pin's three clauses, with the shared point-addition
  step supplied by the norm-at-most-one leaf
  `TateCurve.point_mul_eq_add_of_norm_le_one`. That leaf carries the extra
  hypothesis `‖w‖ < 1`; the internal helper `add_of_emb` takes it explicitly
  and each call site supplies it from the positive `tt`-exponent of the second
  factor. Pin scaffold (`p2m_*`, attribute walls) and the duplicated valuation
  prelude are not transcribed.

  spec-pin: Theorems/Thm_ModularCurve_toricPoint_add_nonToricPoint_of_charZero.lean
  spec-pin: P2M/Sol/S_ModularCurve_toricPoint_add_nonToricPoint_of_charZero.lean
-/
module

public import FLTForHuman.ModularCurve.TateCurve.HahnRationalValuation
public import FLTForHuman.TateCurve.PointMulEqAddNormLeOne
public import FLTForHuman.ModularCurve.TateCurve.QPow
public import FLTForHuman.ModularCurve.Defs.KatzLevelPCusps
public import FLTForHuman.ModularCurve.Defs.Laurent
public import FLTForHuman.ModularCurve.TateCanonicalModel

@[expose] public section

set_option autoImplicit false

noncomputable section

open HahnSeries HahnSeries.XAdicRat TateCurve WeierstrassCurve WeierstrassCurve.Affine
open scoped Topology Uniformity NNReal LaurentSeries.XAdic HahnSeries.XAdicRat

namespace ModularCurve

universe u
variable (F : Type u) [Field F] (M : ℕ) [NeZero M]

private theorem pointX_C_eq (c : Fˣ) (hc1 : (c : F) ≠ 1) :
    TateCurve.pointX (HahnSeries.single (1 : ℤ) (1 : F) ^ M) (HahnSeries.C (c : F))
      = (toricPoint F M (c : F)).1 := by
  rw [show TateCurve.pointX (HahnSeries.single (1 : ℤ) (1 : F) ^ M) (HahnSeries.C (c : F)) = _ from
    ModularCurve.tateCurve_pointX_C_eq_tateToricPoint_fst F M c hc1, tateToricPoint_eq_toricPoint]

private theorem pointY_C_eq (c : Fˣ) (hc1 : (c : F) ≠ 1) :
    TateCurve.pointY (HahnSeries.single (1 : ℤ) (1 : F) ^ M) (HahnSeries.C (c : F))
      = (toricPoint F M (c : F)).2 := by
  rw [show TateCurve.pointY (HahnSeries.single (1 : ℤ) (1 : F) ^ M) (HahnSeries.C (c : F)) = _ from
    ModularCurve.tateCurve_pointY_C_eq_tateToricPoint_snd F M c hc1, tateToricPoint_eq_toricPoint]

private theorem pointX_C_mul_eq (c : Fˣ) (j : ℕ) (hj : 0 < j) (hjM : j < M) :
    TateCurve.pointX (HahnSeries.single (1 : ℤ) (1 : F) ^ M)
        (HahnSeries.C (c : F) * HahnSeries.single (1 : ℤ) (1 : F) ^ j)
      = (nonToricPoint F M c j).1 :=
  ModularCurve.tateCurve_pointX_C_mul_X_pow_eq_nonToricPoint_fst F M c j hj hjM

private theorem pointY_C_mul_eq (c : Fˣ) (j : ℕ) (hj : 0 < j) (hjM : j < M) :
    TateCurve.pointY (HahnSeries.single (1 : ℤ) (1 : F) ^ M)
        (HahnSeries.C (c : F) * HahnSeries.single (1 : ℤ) (1 : F) ^ j)
      = (nonToricPoint F M c j).2 :=
  ModularCurve.tateCurve_pointY_C_mul_X_pow_eq_nonToricPoint_snd F M c j hj hjM

variable [CharZero F]

omit [CharZero F] in
private theorem nonsingular_C_mul (c : Fˣ) (j : ℕ) (hj : 0 < j) (hjM : j < M) :
    (TateCurve.curve (HahnSeries.single (1 : ℤ) (1 : F) ^ M)).toAffine.Nonsingular
        (TateCurve.pointX (HahnSeries.single (1 : ℤ) (1 : F) ^ M)
          (HahnSeries.C (c : F) * HahnSeries.single (1 : ℤ) (1 : F) ^ j))
        (TateCurve.pointY (HahnSeries.single (1 : ℤ) (1 : F) ^ M)
          (HahnSeries.C (c : F) * HahnSeries.single (1 : ℤ) (1 : F) ^ j)) := by
  rw [ModularCurve.tateCurve_curve_X_pow_eq_tateBase F M, pointX_C_mul_eq F M c j hj hjM,
    pointY_C_mul_eq F M c j hj hjM]
  exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp
    (ModularCurve.equation_tateBase_nonToricPoint F M c j hj hjM)

omit [CharZero F] in
private theorem C_ne_zero (c : Fˣ) : (HahnSeries.C (c : F) : LaurentSeries F) ≠ 0 := fun h =>
  c.ne_zero (HahnSeries.C_injective (h.trans HahnSeries.C_zero.symm))

omit [CharZero F] in
private theorem C_mul_ne_zero (c : Fˣ) (j : ℕ) :
    (HahnSeries.C (c : F) * HahnSeries.single (1 : ℤ) (1 : F) ^ j : LaurentSeries F) ≠ 0 :=
  mul_ne_zero (C_ne_zero F c) (LaurentSeries.XAdic.X_pow_ne_zero F j)

private theorem nonsingular_C (c : Fˣ) (hc1 : (c : F) ≠ 1) :
    (TateCurve.curve (HahnSeries.single (1 : ℤ) (1 : F) ^ M)).toAffine.Nonsingular
        (TateCurve.pointX (HahnSeries.single (1 : ℤ) (1 : F) ^ M) (HahnSeries.C (c : F)))
        (TateCurve.pointY (HahnSeries.single (1 : ℤ) (1 : F) ^ M) (HahnSeries.C (c : F))) := by
  have : CharZero (LaurentSeries F) := LaurentSeries.XAdic.charZero F
  have hq1 : ‖(HahnSeries.single (1 : ℤ) (1 : F) : LaurentSeries F) ^ M‖ < 1 := by
    exact_mod_cast LaurentSeries.XAdic.nnnorm_X_pow_lt_one F (NeZero.ne M)
  have hC1 : (HahnSeries.C (c : F) : LaurentSeries F) ≠ 1 := fun h =>
    hc1 (HahnSeries.C_injective (h.trans HahnSeries.C_one.symm))
  exact nonsingular_point (LaurentSeries.XAdic.X_pow_ne_zero F M)
    (LaurentSeries.XAdic.nnnorm_X_pow_lt_one F (NeZero.ne M)) (C_ne_zero F c)
    (offLattice_of_norm_eq_one (LaurentSeries.XAdic.X_pow_ne_zero F M) hq1
      (LaurentSeries.XAdic.norm_C_eq_one c.ne_zero) hC1)

private theorem add_of_emb [DecidableEq (LaurentSeries F)] {u₁ u₂ : LaurentSeries F}
    (hu₁0 : u₁ ≠ 0) (hu₂0 : u₂ ≠ 0)
    (n₁ : ‖laurentEmb (algebraMap F (AlgebraicClosure F)) u₁‖ ≤ 1)
    (n₂ : ‖laurentEmb (algebraMap F (AlgebraicClosure F)) u₂‖ ≤ 1)
    (h₂lt : ‖laurentEmb (algebraMap F (AlgebraicClosure F)) u₂‖ < 1)
    (n₁₂ : ‖laurentEmb (algebraMap F (AlgebraicClosure F))
        (HahnSeries.single (1 : ℤ) (1 : F) ^ M)‖
      < ‖laurentEmb (algebraMap F (AlgebraicClosure F)) u₁
          * laurentEmb (algebraMap F (AlgebraicClosure F)) u₂‖)
    (e₁ : laurentEmb (algebraMap F (AlgebraicClosure F)) u₁ ≠ 1)
    (e₂ : laurentEmb (algebraMap F (AlgebraicClosure F)) u₂ ≠ 1)
    (e₁₂ : laurentEmb (algebraMap F (AlgebraicClosure F)) u₁
      * laurentEmb (algebraMap F (AlgebraicClosure F)) u₂ ≠ 1)
    (h₁ : (TateCurve.curve (HahnSeries.single (1 : ℤ) (1 : F) ^ M)).toAffine.Nonsingular
      (TateCurve.pointX (HahnSeries.single (1 : ℤ) (1 : F) ^ M) (u₁ * u₂))
      (TateCurve.pointY (HahnSeries.single (1 : ℤ) (1 : F) ^ M) (u₁ * u₂)))
    (h₂ : (TateCurve.curve (HahnSeries.single (1 : ℤ) (1 : F) ^ M)).toAffine.Nonsingular
      (TateCurve.pointX (HahnSeries.single (1 : ℤ) (1 : F) ^ M) u₁)
      (TateCurve.pointY (HahnSeries.single (1 : ℤ) (1 : F) ^ M) u₁))
    (h₃ : (TateCurve.curve (HahnSeries.single (1 : ℤ) (1 : F) ^ M)).toAffine.Nonsingular
      (TateCurve.pointX (HahnSeries.single (1 : ℤ) (1 : F) ^ M) u₂)
      (TateCurve.pointY (HahnSeries.single (1 : ℤ) (1 : F) ^ M) u₂)) :
    (Point.some _ _ h₁ : (TateCurve.curve (HahnSeries.single (1 : ℤ) (1 : F) ^ M)).toAffine.Point)
      = Point.some _ _ h₂ + Point.some _ _ h₃ := by
  set q : LaurentSeries F := HahnSeries.single (1 : ℤ) (1 : F) ^ M with hqdef
  have : CharZero (LaurentSeries F) := LaurentSeries.XAdic.charZero F
  have hq0 : q ≠ 0 := LaurentSeries.XAdic.X_pow_ne_zero F M
  have hqn : ‖q‖₊ < 1 := LaurentSeries.XAdic.nnnorm_X_pow_lt_one F (NeZero.ne M)

  let Fb : Type u := AlgebraicClosure F
  let ι : LaurentSeries F →+* HahnSeries ℚ Fb := laurentEmb (algebraMap F Fb)
  have : IsAlgClosed (HahnSeries ℚ Fb) := HahnSeries.isAlgClosed_rat
  have : CharZero (HahnSeries ℚ Fb) :=
    charZero_of_injective_ringHom (f := (HahnSeries.C : Fb →+* HahnSeries ℚ Fb))
      HahnSeries.C_injective
  set qH : HahnSeries ℚ Fb := ι q with hqH
  have hqHt : qH = HahnSeries.single (M : ℚ) (1 : Fb) := by
    rw [hqH]
    show laurentEmb (algebraMap F Fb) (HahnSeries.single (1 : ℤ) (1 : F) ^ M) = _
    rw [map_pow, laurentEmb_single, map_one, Int.cast_one, HahnSeries.single_pow, one_pow]
    simp
  have hqH0 : qH ≠ 0 := (map_ne_zero ι).mpr hq0
  have hqHn : ‖qH‖₊ < 1 := by
    have h : ‖qH‖ < 1 := by
      rw [norm_lt_one_iff, hqHt, HahnSeries.orderTop_single one_ne_zero]
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
    exact_mod_cast h

  have hX : ∀ {a : LaurentSeries F}, a ≠ 0 → ι (pointX q a) = pointX qH (ι a) := fun ha => by
    rw [hqH]; exact laurentEmb_pointX _ hq0 hqn ha
  have hY : ∀ {a : LaurentSeries F}, a ≠ 0 → ι (pointY q a) = pointY qH (ι a) := fun ha => by
    rw [hqH]; exact laurentEmb_pointY _ hq0 hqn ha
  have hcurve : (curve q).map ι = curve qH := by rw [hqH]; exact curve_map_laurentEmb _ hqn
  have hιinj : Function.Injective ι := ι.injective

  have hns : ∀ {a : LaurentSeries F}, a ≠ 0 →
      (curve q).toAffine.Nonsingular (pointX q a) (pointY q a) →
      (curve qH).toAffine.Nonsingular (pointX qH (ι a)) (pointY qH (ι a)) := by
    intro a ha h
    have h2 : ((curve q).map ι).toAffine.Nonsingular (ι (pointX q a)) (ι (pointY q a)) :=
      (WeierstrassCurve.Affine.map_nonsingular (curve q) hιinj (pointX q a) (pointY q a)).mpr h
    rw [hcurve, hX ha, hY ha] at h2
    exact h2
  have hu0 : u₁ * u₂ ≠ 0 := mul_ne_zero hu₁0 hu₂0
  have hmul : ι (u₁ * u₂) = ι u₁ * ι u₂ := map_mul ι u₁ u₂
  have hns1 : (curve qH).toAffine.Nonsingular (pointX qH (ι u₁ * ι u₂))
      (pointY qH (ι u₁ * ι u₂)) := by
    rw [← hmul]; exact hns hu0 h₁
  have hn12 : ‖qH‖ < ‖ι u₁ * ι u₂‖ := n₁₂

  have hsum := TateCurve.point_mul_eq_add_of_norm_le_one hqH0 hqHn n₁ n₂ h₂lt hn12 e₁ e₂ e₁₂ hns1
    (hns hu₁0 h₂) (hns hu₂0 h₃)

  have hxyH : ¬(pointX qH (ι u₁) = pointX qH (ι u₂) ∧
      pointY qH (ι u₁) = (curve qH).toAffine.negY (pointX qH (ι u₂)) (pointY qH (ι u₂))) := by
    rintro ⟨hx, hy⟩
    rw [Point.add_of_Y_eq hx hy] at hsum
    exact Point.some_ne_zero _ hsum
  rw [Point.add_some hxyH] at hsum
  simp only [Point.some.injEq] at hsum
  obtain ⟨hxH, hyH⟩ := hsum

  set x₁ := pointX q u₁ with hx₁
  set y₁ := pointY q u₁ with hy₁
  set x₂ := pointX q u₂ with hx₂
  set y₂ := pointY q u₂ with hy₂
  have hxyF : ¬(x₁ = x₂ ∧ y₁ = (curve q).toAffine.negY x₂ y₂) := by
    rintro ⟨hx, hy⟩
    apply hxyH
    refine ⟨?_, ?_⟩
    · rw [← hX hu₁0, ← hX hu₂0, ← hx₁, ← hx₂, hx]
    · rw [← hY hu₁0, ← hX hu₂0, ← hY hu₂0, ← hy₁, ← hx₂, ← hy₂, hy, ← hcurve, map_negY]
  have hx3 : pointX q (u₁ * u₂)
      = (curve q).toAffine.addX x₁ x₂ ((curve q).toAffine.slope x₁ x₂ y₁ y₂) := by
    apply hιinj
    rw [hX hu0, hmul, hxH, ← hX hu₁0, ← hX hu₂0, ← hY hu₁0, ← hY hu₂0, ← hcurve,
      map_slope, map_addX]
  have hy3 : pointY q (u₁ * u₂)
      = (curve q).toAffine.addY x₁ x₂ y₁ ((curve q).toAffine.slope x₁ x₂ y₁ y₂) := by
    apply hιinj
    rw [hY hu0, hmul, hyH, ← hX hu₁0, ← hX hu₂0, ← hY hu₁0, ← hY hu₂0, ← hcurve,
      map_slope, map_addY]
  rw [Point.add_some hxyF]
  exact point_some_congr hx3 hy3 _ _

omit [CharZero F] in
private theorem norm_emb_C (a : Fˣ) :
    ‖laurentEmb (algebraMap F (AlgebraicClosure F)) (HahnSeries.C (a : F) : LaurentSeries F)‖ = 1 := by
  rw [laurentEmb_C]
  exact norm_C_eq_one ((map_ne_zero (algebraMap F (AlgebraicClosure F))).mpr a.ne_zero)

private theorem norm_emb_tt_lt_one :
    ‖laurentEmb (algebraMap F (AlgebraicClosure F))
      (HahnSeries.single (1 : ℤ) (1 : F) : LaurentSeries F)‖ < 1 := by
  rw [show laurentEmb (algebraMap F (AlgebraicClosure F))
        (HahnSeries.single (1 : ℤ) (1 : F) : LaurentSeries F)
      = HahnSeries.single (1 : ℚ) 1 by
    rw [laurentEmb_single, map_one, Int.cast_one], norm_lt_one_iff, HahnSeries.orderTop_single one_ne_zero]
  exact_mod_cast one_pos

omit [CharZero F] in
private theorem norm_emb_tt_pos :
    0 < ‖laurentEmb (algebraMap F (AlgebraicClosure F))
      (HahnSeries.single (1 : ℤ) (1 : F) : LaurentSeries F)‖ :=
  norm_pos_iff.mpr ((map_ne_zero _).mpr (LaurentSeries.XAdic.single_one_one_ne_zero F))

omit [CharZero F] in
private theorem emb_C_ne_one (c : Fˣ) (hc1 : (c : F) ≠ 1) :
    laurentEmb (algebraMap F (AlgebraicClosure F)) (HahnSeries.C (c : F) : LaurentSeries F) ≠ 1 := by
  rw [laurentEmb_C]
  intro h
  apply hc1
  have h2 := HahnSeries.C_injective (h.trans HahnSeries.C_one.symm)
  exact (algebraMap F (AlgebraicClosure F)).injective (h2.trans (map_one _).symm)

private theorem ne_one_of_norm_lt_one {L : Type*} [NormedField L] {a : L} (h : ‖a‖ < 1) : a ≠ 1 := by
  intro h1; rw [h1, norm_one] at h; exact lt_irrefl _ h

private theorem clause1 [DecidableEq (LaurentSeries F)] (c d : Fˣ) (j : ℕ) (hc1 : (c : F) ≠ 1)
    (hj : 0 < j) (hjM : j < M) :
    ∃ (hc : (tateBase F M).toAffine.Nonsingular (toricPoint F M (c : F)).1 (toricPoint F M (c : F)).2)
      (hd : (tateBase F M).toAffine.Nonsingular (nonToricPoint F M d j).1 (nonToricPoint F M d j).2)
      (hcd : (tateBase F M).toAffine.Nonsingular
        (nonToricPoint F M (c * d) j).1 (nonToricPoint F M (c * d) j).2),
      (Point.some (toricPoint F M (c : F)).1 (toricPoint F M (c : F)).2 hc :
          (tateBase F M).toAffine.Point)
        + Point.some (nonToricPoint F M d j).1 (nonToricPoint F M d j).2 hd
        = Point.some (nonToricPoint F M (c * d) j).1 (nonToricPoint F M (c * d) j).2 hcd := by
  set ι := laurentEmb (F := F) (algebraMap F (AlgebraicClosure F)) with hι
  set u₁ : LaurentSeries F := HahnSeries.C (c : F) with hu₁
  set u₂ : LaurentSeries F := HahnSeries.C (d : F) * HahnSeries.single (1 : ℤ) (1 : F) ^ j with hu₂
  have hprod : u₁ * u₂ = HahnSeries.C ((c * d : Fˣ) : F) * HahnSeries.single (1 : ℤ) (1 : F) ^ j := by
    rw [hu₁, hu₂, Units.val_mul, map_mul, mul_assoc]
  have h₂ := nonsingular_C F M c hc1
  have h₃ := nonsingular_C_mul F M d j hj hjM
  have h₁ : (TateCurve.curve (HahnSeries.single (1 : ℤ) (1 : F) ^ M)).toAffine.Nonsingular
      (TateCurve.pointX (HahnSeries.single (1 : ℤ) (1 : F) ^ M) (u₁ * u₂))
      (TateCurve.pointY (HahnSeries.single (1 : ℤ) (1 : F) ^ M) (u₁ * u₂)) := by
    rw [hprod]; exact nonsingular_C_mul F M (c * d) j hj hjM

  set ρ : ℝ := ‖ι (HahnSeries.single (1 : ℤ) (1 : F))‖ with hρ
  have hρ1 : ρ < 1 := norm_emb_tt_lt_one F
  have hρ0 : 0 < ρ := norm_emb_tt_pos F
  have hnu₁ : ‖ι u₁‖ = 1 := norm_emb_C F c
  have hnu₂ : ‖ι u₂‖ = ρ ^ j := by
    rw [hu₂, map_mul, map_pow, norm_mul, norm_pow, norm_emb_C, one_mul]
  have hnq : ‖ι (HahnSeries.single (1 : ℤ) (1 : F) ^ M)‖ = ρ ^ M := by rw [map_pow, norm_pow]
  have n₁ : ‖ι u₁‖ ≤ 1 := hnu₁.le
  have n₂ : ‖ι u₂‖ ≤ 1 := by rw [hnu₂]; exact pow_le_one₀ hρ0.le hρ1.le
  have n₁₂ : ‖ι (HahnSeries.single (1 : ℤ) (1 : F) ^ M)‖ < ‖ι u₁ * ι u₂‖ := by
    rw [hnq, norm_mul, hnu₁, hnu₂, one_mul]; exact pow_lt_pow_right_of_lt_one₀ hρ0 hρ1 hjM
  have e₁ : ι u₁ ≠ 1 := emb_C_ne_one F c hc1
  have hlt₂ : ‖ι u₂‖ < 1 := by rw [hnu₂]; exact pow_lt_one₀ hρ0.le hρ1 (by omega)
  have e₂ : ι u₂ ≠ 1 := ne_one_of_norm_lt_one hlt₂
  have e₁₂ : ι u₁ * ι u₂ ≠ 1 := ne_one_of_norm_lt_one (by rw [norm_mul, hnu₁, one_mul]; exact hlt₂)
  have hsum := add_of_emb F M (C_ne_zero F c) (C_mul_ne_zero F d j) n₁ n₂ hlt₂ n₁₂ e₁ e₂ e₁₂ h₁ h₂ h₃

  have ec : ∀ {W W' : WeierstrassCurve (LaurentSeries F)} (hW : W = W')
      {a₁ b₁ a₂ b₂ a₃ b₃ a₁' b₁' a₂' b₂' a₃' b₃' : LaurentSeries F}
      (ea₁ : a₁ = a₁') (eb₁ : b₁ = b₁') (ea₂ : a₂ = a₂') (eb₂ : b₂ = b₂') (ea₃ : a₃ = a₃') (eb₃ : b₃ = b₃')
      (g₁ : W.toAffine.Nonsingular a₁ b₁) (g₂ : W.toAffine.Nonsingular a₂ b₂)
      (g₃ : W.toAffine.Nonsingular a₃ b₃)
      (h : (Point.some a₃ b₃ g₃ : W.toAffine.Point) = Point.some a₁ b₁ g₁ + Point.some a₂ b₂ g₂),
      ∃ (g₁' : W'.toAffine.Nonsingular a₁' b₁') (g₂' : W'.toAffine.Nonsingular a₂' b₂')
        (g₃' : W'.toAffine.Nonsingular a₃' b₃'),
        (Point.some a₁' b₁' g₁' : W'.toAffine.Point) + Point.some a₂' b₂' g₂' = Point.some a₃' b₃' g₃' := by
    intro W W' hW a₁ b₁ a₂ b₂ a₃ b₃ a₁' b₁' a₂' b₂' a₃' b₃' ea₁ eb₁ ea₂ eb₂ ea₃ eb₃ g₁ g₂ g₃ h
    subst hW ea₁ eb₁ ea₂ eb₂ ea₃ eb₃
    exact ⟨g₁, g₂, g₃, h.symm⟩
  exact ec (ModularCurve.tateCurve_curve_X_pow_eq_tateBase F M)
    (pointX_C_eq F M c hc1) (pointY_C_eq F M c hc1)
    (pointX_C_mul_eq F M d j hj hjM) (pointY_C_mul_eq F M d j hj hjM)
    (by rw [hprod]; exact pointX_C_mul_eq F M (c * d) j hj hjM)
    (by rw [hprod]; exact pointY_C_mul_eq F M (c * d) j hj hjM) h₂ h₃ h₁ hsum

private theorem clause2 [DecidableEq (LaurentSeries F)] (c d : Fˣ) (i j : ℕ) (hi : 0 < i) (hj : 0 < j)
    (hijM : i + j < M) :
    ∃ (hc : (tateBase F M).toAffine.Nonsingular (nonToricPoint F M c i).1 (nonToricPoint F M c i).2)
      (hd : (tateBase F M).toAffine.Nonsingular (nonToricPoint F M d j).1 (nonToricPoint F M d j).2)
      (hcd : (tateBase F M).toAffine.Nonsingular
        (nonToricPoint F M (c * d) (i + j)).1 (nonToricPoint F M (c * d) (i + j)).2),
      (Point.some (nonToricPoint F M c i).1 (nonToricPoint F M c i).2 hc :
          (tateBase F M).toAffine.Point)
        + Point.some (nonToricPoint F M d j).1 (nonToricPoint F M d j).2 hd
        = Point.some (nonToricPoint F M (c * d) (i + j)).1 (nonToricPoint F M (c * d) (i + j)).2
            hcd := by
  set ι := laurentEmb (F := F) (algebraMap F (AlgebraicClosure F)) with hι
  set u₁ : LaurentSeries F := HahnSeries.C (c : F) * HahnSeries.single (1 : ℤ) (1 : F) ^ i with hu₁
  set u₂ : LaurentSeries F := HahnSeries.C (d : F) * HahnSeries.single (1 : ℤ) (1 : F) ^ j with hu₂
  have hprod : u₁ * u₂ = HahnSeries.C ((c * d : Fˣ) : F) * HahnSeries.single (1 : ℤ) (1 : F) ^ (i + j) := by
    rw [hu₁, hu₂, Units.val_mul, map_mul, _root_.pow_add]; ring
  have hiM : i < M := by omega
  have hjM : j < M := by omega
  have h₂ := nonsingular_C_mul F M c i hi hiM
  have h₃ := nonsingular_C_mul F M d j hj hjM
  have h₁ : (TateCurve.curve (HahnSeries.single (1 : ℤ) (1 : F) ^ M)).toAffine.Nonsingular
      (TateCurve.pointX (HahnSeries.single (1 : ℤ) (1 : F) ^ M) (u₁ * u₂))
      (TateCurve.pointY (HahnSeries.single (1 : ℤ) (1 : F) ^ M) (u₁ * u₂)) := by
    rw [hprod]; exact nonsingular_C_mul F M (c * d) (i + j) (by omega) hijM

  set ρ : ℝ := ‖ι (HahnSeries.single (1 : ℤ) (1 : F))‖ with hρ
  have hρ1 : ρ < 1 := norm_emb_tt_lt_one F
  have hρ0 : 0 < ρ := norm_emb_tt_pos F
  have hnu₁ : ‖ι u₁‖ = ρ ^ i := by
    rw [hu₁, map_mul, map_pow, norm_mul, norm_pow, norm_emb_C, one_mul]
  have hnu₂ : ‖ι u₂‖ = ρ ^ j := by
    rw [hu₂, map_mul, map_pow, norm_mul, norm_pow, norm_emb_C, one_mul]
  have hnq : ‖ι (HahnSeries.single (1 : ℤ) (1 : F) ^ M)‖ = ρ ^ M := by rw [map_pow, norm_pow]
  have hlt₁ : ‖ι u₁‖ < 1 := by rw [hnu₁]; exact pow_lt_one₀ hρ0.le hρ1 (by omega)
  have hlt₂ : ‖ι u₂‖ < 1 := by rw [hnu₂]; exact pow_lt_one₀ hρ0.le hρ1 (by omega)
  have n₁₂ : ‖ι (HahnSeries.single (1 : ℤ) (1 : F) ^ M)‖ < ‖ι u₁ * ι u₂‖ := by
    rw [hnq, norm_mul, hnu₁, hnu₂, ← _root_.pow_add]; exact pow_lt_pow_right_of_lt_one₀ hρ0 hρ1 hijM
  have e₁ : ι u₁ ≠ 1 := ne_one_of_norm_lt_one hlt₁
  have e₂ : ι u₂ ≠ 1 := ne_one_of_norm_lt_one hlt₂
  have e₁₂ : ι u₁ * ι u₂ ≠ 1 :=
    ne_one_of_norm_lt_one (by
      rw [norm_mul]
      calc ‖ι u₁‖ * ‖ι u₂‖ ≤ ‖ι u₁‖ * 1 :=
            mul_le_mul_of_nonneg_left hlt₂.le (norm_nonneg _)
        _ = ‖ι u₁‖ := mul_one _
        _ < 1 := hlt₁)
  have hsum := add_of_emb F M (C_mul_ne_zero F c i) (C_mul_ne_zero F d j) hlt₁.le hlt₂.le hlt₂ n₁₂ e₁ e₂
    e₁₂ h₁ h₂ h₃
  have ec : ∀ {W W' : WeierstrassCurve (LaurentSeries F)} (hW : W = W')
      {a₁ b₁ a₂ b₂ a₃ b₃ a₁' b₁' a₂' b₂' a₃' b₃' : LaurentSeries F}
      (ea₁ : a₁ = a₁') (eb₁ : b₁ = b₁') (ea₂ : a₂ = a₂') (eb₂ : b₂ = b₂') (ea₃ : a₃ = a₃') (eb₃ : b₃ = b₃')
      (g₁ : W.toAffine.Nonsingular a₁ b₁) (g₂ : W.toAffine.Nonsingular a₂ b₂)
      (g₃ : W.toAffine.Nonsingular a₃ b₃)
      (h : (Point.some a₃ b₃ g₃ : W.toAffine.Point) = Point.some a₁ b₁ g₁ + Point.some a₂ b₂ g₂),
      ∃ (g₁' : W'.toAffine.Nonsingular a₁' b₁') (g₂' : W'.toAffine.Nonsingular a₂' b₂')
        (g₃' : W'.toAffine.Nonsingular a₃' b₃'),
        (Point.some a₁' b₁' g₁' : W'.toAffine.Point) + Point.some a₂' b₂' g₂' = Point.some a₃' b₃' g₃' := by
    intro W W' hW a₁ b₁ a₂ b₂ a₃ b₃ a₁' b₁' a₂' b₂' a₃' b₃' ea₁ eb₁ ea₂ eb₂ ea₃ eb₃ g₁ g₂ g₃ h
    subst hW ea₁ eb₁ ea₂ eb₂ ea₃ eb₃
    exact ⟨g₁, g₂, g₃, h.symm⟩
  exact ec (ModularCurve.tateCurve_curve_X_pow_eq_tateBase F M)
    (pointX_C_mul_eq F M c i hi hiM) (pointY_C_mul_eq F M c i hi hiM)
    (pointX_C_mul_eq F M d j hj hjM) (pointY_C_mul_eq F M d j hj hjM)
    (by rw [hprod]; exact pointX_C_mul_eq F M (c * d) (i + j) (by omega) hijM)
    (by rw [hprod]; exact pointY_C_mul_eq F M (c * d) (i + j) (by omega) hijM) h₂ h₃ h₁ hsum

omit [CharZero F] in
omit [NeZero M] in
private theorem offLattice_C_mul (c : Fˣ) (j : ℕ) (hj : 0 < j) (hjM : j < M) :
    OffLattice (HahnSeries.single (1 : ℤ) (1 : F) ^ M)
      (HahnSeries.C (c : F) * HahnSeries.single (1 : ℤ) (1 : F) ^ j) := by
  intro n hn
  set r : ℝ := ‖(HahnSeries.single (1 : ℤ) (1 : F) : LaurentSeries F)‖ with hr
  have hr1 : r < 1 := LaurentSeries.XAdic.norm_X_lt_one F
  have hr0 : 0 < r := norm_pos_iff.mpr (LaurentSeries.XAdic.single_one_one_ne_zero F)
  have hnorm : ‖(HahnSeries.single (1 : ℤ) (1 : F) ^ M) ^ n *
      (HahnSeries.C (c : F) * HahnSeries.single (1 : ℤ) (1 : F) ^ j)‖ =
      r ^ ((M : ℤ) * n + j) := by
    rw [norm_mul, norm_zpow, norm_pow, norm_mul, norm_pow,
      LaurentSeries.XAdic.norm_C_eq_one c.ne_zero,
      one_mul, ← hr, zpow_add₀ hr0.ne', zpow_mul, zpow_natCast, zpow_natCast]
  rw [hn, norm_one] at hnorm
  have hinj := zpow_right_injective₀ hr0 hr1.ne (a₁ := (0 : ℤ)) (a₂ := (M : ℤ) * n + j)
    (show r ^ (0 : ℤ) = r ^ ((M : ℤ) * n + j) by rw [zpow_zero]; exact hnorm)
  have hj' : (0 : ℤ) < j := by exact_mod_cast hj
  have hjM' : (j : ℤ) < M := by exact_mod_cast hjM
  rcases lt_trichotomy n 0 with h | h | h
  · nlinarith
  · rw [h] at hinj; omega
  · nlinarith

private theorem clause3 [DecidableEq (LaurentSeries F)] (c : Fˣ) (j : ℕ) (hj : 0 < j) (hjM : j < M) :
    ∃ (hc : (tateBase F M).toAffine.Nonsingular (nonToricPoint F M c j).1 (nonToricPoint F M c j).2)
      (hc' : (tateBase F M).toAffine.Nonsingular
        (nonToricPoint F M c⁻¹ (M - j)).1 (nonToricPoint F M c⁻¹ (M - j)).2),
      (Point.some (nonToricPoint F M c j).1 (nonToricPoint F M c j).2 hc :
          (tateBase F M).toAffine.Point)
        + Point.some (nonToricPoint F M c⁻¹ (M - j)).1 (nonToricPoint F M c⁻¹ (M - j)).2 hc'
        = 0 := by
  have : CharZero (LaurentSeries F) := LaurentSeries.XAdic.charZero F
  set q : LaurentSeries F := HahnSeries.single (1 : ℤ) (1 : F) ^ M with hqdef
  have hq0 : q ≠ 0 := LaurentSeries.XAdic.X_pow_ne_zero F M
  have hqn : ‖q‖₊ < 1 := LaurentSeries.XAdic.nnnorm_X_pow_lt_one F (NeZero.ne M)
  set u : LaurentSeries F := HahnSeries.C (c : F) * HahnSeries.single (1 : ℤ) (1 : F) ^ j with hu
  set u' : LaurentSeries F :=
    HahnSeries.C ((c⁻¹ : Fˣ) : F) * HahnSeries.single (1 : ℤ) (1 : F) ^ (M - j) with hu'
  have hu0 : u ≠ 0 := C_mul_ne_zero F c j
  have hoff : OffLattice q u := offLattice_C_mul F M c j hj hjM
  have hMj : 0 < M - j := by omega
  have hMjM : M - j < M := by omega

  have hqu : q * u⁻¹ = u' := by
    have ht0 : (HahnSeries.single (1 : ℤ) (1 : F) : LaurentSeries F) ≠ 0 :=
      LaurentSeries.XAdic.single_one_one_ne_zero F
    rw [hqdef, hu, hu', mul_inv, ← map_inv₀, Units.val_inv_eq_inv_val,
      show (M : ℕ) = (M - j) + j by omega, _root_.pow_add]
    field_simp
    ring_nf
    rw [Nat.add_sub_cancel]
  have hXinv : pointX q u⁻¹ = pointX q u' := by rw [← hqu, pointX_q_mul hq0]
  have hYinv : pointY q u⁻¹ = pointY q u' := by
    rw [← hqu, show q * u⁻¹ = q ^ (1 : ℤ) * u⁻¹ by rw [zpow_one], pointY_zpow_mul hq0]
  have h₂ : (curve q).toAffine.Nonsingular (pointX q u) (pointY q u) := nonsingular_C_mul F M c j hj hjM
  have h₁' : (curve q).toAffine.Nonsingular (pointX q u') (pointY q u') :=
    nonsingular_C_mul F M c⁻¹ (M - j) hMj hMjM
  have h₁ : (curve q).toAffine.Nonsingular (pointX q u⁻¹) (pointY q u⁻¹) := by
    rw [hXinv, hYinv]; exact h₁'
  have hneg := point_inv_eq_neg hq0 hqn hu0 hoff h₁ h₂
  have hsum : (Point.some (pointX q u) (pointY q u) h₂ : (curve q).toAffine.Point)
      + Point.some (pointX q u') (pointY q u') h₁' = 0 := by
    rw [show (Point.some (pointX q u') (pointY q u') h₁' : (curve q).toAffine.Point)
        = Point.some (pointX q u⁻¹) (pointY q u⁻¹) h₁ from point_some_congr hXinv.symm hYinv.symm _ _,
      hneg, add_neg_cancel]
  have ec : ∀ {W W' : WeierstrassCurve (LaurentSeries F)} (hW : W = W')
      {a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂' : LaurentSeries F}
      (ea₁ : a₁ = a₁') (eb₁ : b₁ = b₁') (ea₂ : a₂ = a₂') (eb₂ : b₂ = b₂')
      (g₁ : W.toAffine.Nonsingular a₁ b₁) (g₂ : W.toAffine.Nonsingular a₂ b₂)
      (h : (Point.some a₁ b₁ g₁ : W.toAffine.Point) + Point.some a₂ b₂ g₂ = 0),
      ∃ (g₁' : W'.toAffine.Nonsingular a₁' b₁') (g₂' : W'.toAffine.Nonsingular a₂' b₂'),
        (Point.some a₁' b₁' g₁' : W'.toAffine.Point) + Point.some a₂' b₂' g₂' = 0 := by
    intro W W' hW a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂' ea₁ eb₁ ea₂ eb₂ g₁ g₂ h
    subst hW ea₁ eb₁ ea₂ eb₂
    exact ⟨g₁, g₂, h⟩
  exact ec (ModularCurve.tateCurve_curve_X_pow_eq_tateBase F M)
    (pointX_C_mul_eq F M c j hj hjM) (pointY_C_mul_eq F M c j hj hjM)
    (pointX_C_mul_eq F M c⁻¹ (M - j) hMj hMjM) (pointY_C_mul_eq F M c⁻¹ (M - j) hMj hMjM) h₂ h₁' hsum

theorem toricPoint_add_nonToricPoint_of_charZero
    (F : Type u) [Field F] [CharZero F] [DecidableEq (LaurentSeries F)] (M : ℕ) [NeZero M] :
    (∀ (c d : Fˣ) (j : ℕ), (c : F) ≠ 1 → 0 < j → j < M →
      ∃ (hc : (tateBase F M).toAffine.Nonsingular (toricPoint F M (c : F)).1 (toricPoint F M (c : F)).2)
        (hd : (tateBase F M).toAffine.Nonsingular (nonToricPoint F M d j).1 (nonToricPoint F M d j).2)
        (hcd : (tateBase F M).toAffine.Nonsingular
          (nonToricPoint F M (c * d) j).1 (nonToricPoint F M (c * d) j).2),
        (Point.some (toricPoint F M (c : F)).1 (toricPoint F M (c : F)).2 hc :
            (tateBase F M).toAffine.Point)
          + Point.some (nonToricPoint F M d j).1 (nonToricPoint F M d j).2 hd
          = Point.some (nonToricPoint F M (c * d) j).1 (nonToricPoint F M (c * d) j).2 hcd) ∧
    (∀ (c d : Fˣ) (i j : ℕ), 0 < i → 0 < j → i + j < M →
      ∃ (hc : (tateBase F M).toAffine.Nonsingular (nonToricPoint F M c i).1 (nonToricPoint F M c i).2)
        (hd : (tateBase F M).toAffine.Nonsingular (nonToricPoint F M d j).1 (nonToricPoint F M d j).2)
        (hcd : (tateBase F M).toAffine.Nonsingular
          (nonToricPoint F M (c * d) (i + j)).1 (nonToricPoint F M (c * d) (i + j)).2),
        (Point.some (nonToricPoint F M c i).1 (nonToricPoint F M c i).2 hc :
            (tateBase F M).toAffine.Point)
          + Point.some (nonToricPoint F M d j).1 (nonToricPoint F M d j).2 hd
          = Point.some (nonToricPoint F M (c * d) (i + j)).1 (nonToricPoint F M (c * d) (i + j)).2
              hcd) ∧
    (∀ (c : Fˣ) (j : ℕ), 0 < j → j < M →
      ∃ (hc : (tateBase F M).toAffine.Nonsingular (nonToricPoint F M c j).1 (nonToricPoint F M c j).2)
        (hc' : (tateBase F M).toAffine.Nonsingular
          (nonToricPoint F M c⁻¹ (M - j)).1 (nonToricPoint F M c⁻¹ (M - j)).2),
        (Point.some (nonToricPoint F M c j).1 (nonToricPoint F M c j).2 hc :
            (tateBase F M).toAffine.Point)
          + Point.some (nonToricPoint F M c⁻¹ (M - j)).1 (nonToricPoint F M c⁻¹ (M - j)).2 hc'
          = 0) :=
  ⟨fun c d j hc1 hj hjM => clause1 F M c d j hc1 hj hjM,
   fun c d i j hi hj hijM => clause2 F M c d i j hi hj hijM,
   fun c j hj hjM => clause3 F M c j hj hjM⟩

end ModularCurve

end

/-
  Transfer of the universal Tate-curve identities to `K`-valued `q`-series
  and the annulus-local point-addition identities over a complete ultrametric
  characteristic-zero field.
-/
module

public import FLTForHuman.ModularCurve.TateXTransfer

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped NNReal
open IsUltrametricDist

namespace ModularCurve.TateX

section GenericMaps

variable {F : Type*} [Field F]

lemma evalL0_dUinv (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1)
    (hcd : c * d ≠ 1) (hdc : d - c ≠ 0) :
    evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc dUinv = d⁻¹ := by
  have h := congrArg (evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc) dU_mul_dUinv
  rw [map_mul, map_one, evalL0_dU] at h
  exact eq_inv_of_mul_eq_one_right h

lemma map_XSeries_evalL0_cU (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1)
    (hcd : c * d ≠ 1) (hdc : d - c ≠ 0) :
    PowerSeries.map (evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc) (XSeries URing0 cU) =
      XSeries F c := by
  have h := map_XSeries (f := evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc) (u := cU)
    cU_isUnit isUnit_one_sub_cU
  simpa [evalL0_cU] using h

lemma map_XSeries_evalL0_dU (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1)
    (hcd : c * d ≠ 1) (hdc : d - c ≠ 0) :
    PowerSeries.map (evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc) (XSeries URing0 dU) =
      XSeries F d := by
  have h := map_XSeries (f := evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc) (u := dU)
    dU_isUnit isUnit_one_sub_dU
  simpa [evalL0_dU] using h

lemma map_YSeries_evalL0_cU (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1)
    (hcd : c * d ≠ 1) (hdc : d - c ≠ 0) :
    PowerSeries.map (evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc) (YSeries URing0 cU) =
      YSeries F c := by
  have h := map_YSeries (f := evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc) (u := cU)
    cU_isUnit isUnit_one_sub_cU
  simpa [evalL0_cU] using h

lemma map_YSeries_evalL0_dU (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1)
    (hcd : c * d ≠ 1) (hdc : d - c ≠ 0) :
    PowerSeries.map (evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc) (YSeries URing0 dU) =
      YSeries F d := by
  have h := map_YSeries (f := evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc) (u := dU)
    dU_isUnit isUnit_one_sub_dU
  simpa [evalL0_dU] using h

lemma map_XSeries_evalL0_cUdU (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1)
    (hcd : c * d ≠ 1) (hdc : d - c ≠ 0) :
    PowerSeries.map (evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc)
        (XSeries URing0 (cU * dU)) = XSeries F (c * d) := by
  have h := map_XSeries (f := evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc) (u := cU * dU)
    (cU_isUnit.mul dU_isUnit) isUnit_one_sub_cUdU
  simpa [map_mul, evalL0_cU, evalL0_dU] using h

lemma map_XSeries_evalL0_cUdUinv (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1)
    (hcd : c * d ≠ 1) (hdc : d - c ≠ 0) :
    PowerSeries.map (evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc)
        (XSeries URing0 (cU * dUinv)) = XSeries F (c * d⁻¹) := by
  have h := map_XSeries (f := evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc)
    (u := cU * dUinv) isUnit_cU_dUinv isUnit_one_sub_cU_dUinv
  simpa [map_mul, evalL0_cU, evalL0_dUinv c d hc0 hd0 hc1 hd1 hcd hdc] using h

lemma map_USumLeft_evalL0 (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1)
    (hcd : c * d ≠ 1) (hdc : d - c ≠ 0) :
    PowerSeries.map (evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc) USumLeft =
      ((XSeries F (c * d) + XSeries F (c * d⁻¹)) *
        (XSeries F c - XSeries F d)) * (XSeries F c - XSeries F d) := by
  simp only [USumLeft, map_add, map_mul, map_sub, map_XSeries_evalL0_cUdU,
    map_XSeries_evalL0_cUdUinv, map_XSeries_evalL0_cU, map_XSeries_evalL0_dU]

lemma map_USumRight_evalL0 (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1)
    (hcd : c * d ≠ 1) (hdc : d - c ≠ 0) :
    PowerSeries.map (evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc) USumRight =
      (PowerSeries.C 2 * (XSeries F c * XSeries F d)) *
          (XSeries F c + XSeries F d) +
        XSeries F c * XSeries F d +
        (PowerSeries.C 2 * a4Series F) * (XSeries F c + XSeries F d) +
        PowerSeries.C 4 * a6Series F := by
  simp only [USumRight, map_add, map_mul, map_XSeries_evalL0_cU,
    map_XSeries_evalL0_dU, map_a4Series, map_a6Series]
  simp [map_ofNat]

lemma map_UDiffLeft_evalL0 (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1)
    (hcd : c * d ≠ 1) (hdc : d - c ≠ 0) :
    PowerSeries.map (evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc) UDiffLeft =
      ((XSeries F (c * d) - XSeries F (c * d⁻¹)) *
        (XSeries F c - XSeries F d)) * (XSeries F c - XSeries F d) := by
  simp only [UDiffLeft, map_mul, map_sub, map_XSeries_evalL0_cUdU,
    map_XSeries_evalL0_cUdUinv, map_XSeries_evalL0_cU, map_XSeries_evalL0_dU]

lemma map_UDiffRight_evalL0 (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1)
    (hcd : c * d ≠ 1) (hdc : d - c ≠ 0) :
    PowerSeries.map (evalL0 F c d hc0 hd0 hc1 hd1 hcd hdc) UDiffRight =
      -((PowerSeries.C 2 * YSeries F c + XSeries F c) *
        (PowerSeries.C 2 * YSeries F d + XSeries F d)) := by
  simp only [UDiffRight, map_neg, map_mul, map_add, map_XSeries_evalL0_cU,
    map_XSeries_evalL0_dU, map_YSeries_evalL0_cU, map_YSeries_evalL0_dU]
  simp [map_ofNat]

lemma evalLSq_cSq (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hc2 : 1 - c ^ 2 ≠ 0) :
    evalLSq F c d hc0 hd0 hc1 hc2 cSq = c := by
  unfold cSq
  rw [evalLSq_varC]

lemma map_XSeries_evalLSq_cSq (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hc2 : 1 - c ^ 2 ≠ 0) :
    PowerSeries.map (evalLSq F c d hc0 hd0 hc1 hc2) (XSeries URingSq cSq) =
      XSeries F c := by
  have h := map_XSeries_Sq (f := evalLSq F c d hc0 hd0 hc1 hc2) (u := cSq)
    cSq_isUnit isUnit_one_sub_cSq
  simpa [evalLSq_cSq c d hc0 hd0 hc1 hc2] using h

lemma map_XSeries_evalLSq_cSq_mul (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hc2 : 1 - c ^ 2 ≠ 0) :
    PowerSeries.map (evalLSq F c d hc0 hd0 hc1 hc2) (XSeries URingSq (cSq * cSq)) =
      XSeries F (c * c) := by
  have h := map_XSeries_Sq (f := evalLSq F c d hc0 hd0 hc1 hc2) (u := cSq * cSq)
    (cSq_isUnit.mul cSq_isUnit) isUnit_one_sub_cSq_sq
  simpa [map_mul, evalLSq_cSq c d hc0 hd0 hc1 hc2] using h

lemma map_UDblLeft_evalLSq (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hc2 : 1 - c ^ 2 ≠ 0) :
    PowerSeries.map (evalLSq F c d hc0 hd0 hc1 hc2) UDblLeft =
      XSeries F (c * c) *
        (PowerSeries.C 4 * ((XSeries F c * XSeries F c) * XSeries F c) +
          XSeries F c * XSeries F c +
          (PowerSeries.C 4 * a4Series F) * XSeries F c +
          PowerSeries.C 4 * a6Series F) := by
  simp only [UDblLeft, map_add, map_mul, map_XSeries_evalLSq_cSq_mul,
    map_XSeries_evalLSq_cSq, map_a4Series_Sq, map_a6Series_Sq]
  simp [map_ofNat]

lemma map_UDblRight_evalLSq (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hc2 : 1 - c ^ 2 ≠ 0) :
    PowerSeries.map (evalLSq F c d hc0 hd0 hc1 hc2) UDblRight =
      (((XSeries F c * XSeries F c) * XSeries F c) * XSeries F c -
        (PowerSeries.C 2 * a4Series F) * (XSeries F c * XSeries F c) -
        (PowerSeries.C 8 * a6Series F) * XSeries F c -
        (a6Series F - a4Series F * a4Series F)) := by
  simp only [UDblRight, map_mul, map_sub, map_XSeries_evalLSq_cSq,
    map_a4Series_Sq, map_a6Series_Sq]
  simp [map_ofNat]

end GenericMaps

section KPowerTransfer

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

lemma KPower_pointX {q u : K} (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) (hu0 : u ≠ 0)
    (hu : ∀ n : ℤ, q ^ n * u ≠ 1) (hqu : ‖q * u‖₊ < 1) (hqu' : ‖q * u⁻¹‖₊ < 1) :
    KPower q (XSeries K u) (TateCurve.pointX q u) := by
  have h := KQ_pointX hq0 hq hu0 hu hqu hqu'
  have hcoeff : (fun n => (XSeries K u).coeff n) = TateCurve.xCoeffFull u := by
    funext n
    rw [XSeries, PowerSeries.coeff_mk]
    exact xSeriesCoeff_eq_xCoeffFull K u hu0 (by simpa using hu 0) n
  change KQ q (fun n => (XSeries K u).coeff n) (TateCurve.pointX q u)
  rw [hcoeff]
  exact h

lemma KPower_pointY {q u : K} (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) (hu0 : u ≠ 0)
    (hu : ∀ n : ℤ, q ^ n * u ≠ 1) (hqu : ‖q * u‖₊ < 1) (hqu' : ‖q * u⁻¹‖₊ < 1) :
    KPower q (YSeries K u) (TateCurve.pointY q u) := by
  have h := KQ_pointY hq0 hq hu0 hu hqu hqu'
  have hcoeff : (fun n => (YSeries K u).coeff n) = TateCurve.yCoeffFull u := by
    funext n
    rw [YSeries, PowerSeries.coeff_mk]
    exact ySeriesCoeff_eq_yCoeffFull K u hu0 (by simpa using hu 0) n
  change KQ q (fun n => (YSeries K u).coeff n) (TateCurve.pointY q u)
  rw [hcoeff]
  exact h

lemma KPower_a4 {q : K} (hq : ‖q‖₊ < 1) :
    KPower q (a4Series K) (TateCurve.a₄ q) := by
  change KQ q (fun n => (a4Series K).coeff n) (TateCurve.a₄ q)
  have hcoeff : (fun n => (a4Series K).coeff n) = TateCurve.a₄Coeff (K := K) := by
    funext n
    exact a4Series_coeff_eq_a4Coeff K n
  rw [hcoeff]
  exact KQ_a4 hq

lemma KPower_a6 {q : K} (hq : ‖q‖₊ < 1) :
    KPower q (a6Series K) (TateCurve.a₆ q) := by
  change KQ q (fun n => (a6Series K).coeff n) (TateCurve.a₆ q)
  have hcoeff : (fun n => (a6Series K).coeff n) = TateCurve.a₆Coeff (K := K) := by
    funext n
    exact a6Series_coeff_eq_a6Coeff K n
  rw [hcoeff]
  exact KQ_a6 hq

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma KPower.neg {q : K} {p : PowerSeries K} {x : K}
    (hx : KPower q p x) : KPower q (-p) (-x) := by
  have h := KPower.const_mul (-1) hx
  simpa using h

lemma sum_identity_of_series_eq {q u v : K}
    (hXu : KPower q (XSeries K u) (TateCurve.pointX q u))
    (hXv : KPower q (XSeries K v) (TateCurve.pointX q v))
    (hXuv : KPower q (XSeries K (u * v)) (TateCurve.pointX q (u * v)))
    (hXuvinv : KPower q (XSeries K (u * v⁻¹)) (TateCurve.pointX q (u * v⁻¹)))
    (hA4 : KPower q (a4Series K) (TateCurve.a₄ q))
    (hA6 : KPower q (a6Series K) (TateCurve.a₆ q))
    (hEq :
      ((XSeries K (u * v) + XSeries K (u * v⁻¹)) *
        (XSeries K u - XSeries K v)) * (XSeries K u - XSeries K v) =
      (PowerSeries.C 2 * (XSeries K u * XSeries K v)) *
          (XSeries K u + XSeries K v) +
        XSeries K u * XSeries K v +
        (PowerSeries.C 2 * a4Series K) * (XSeries K u + XSeries K v) +
        PowerSeries.C 4 * a6Series K) :
    (TateCurve.pointX q (u * v) + TateCurve.pointX q (u * v⁻¹)) *
        (TateCurve.pointX q u - TateCurve.pointX q v) ^ 2 =
      TateCurve.symSumNum q (TateCurve.pointX q u) (TateCurve.pointX q v) := by
  have hDiff : KPower q (XSeries K u - XSeries K v)
      (TateCurve.pointX q u - TateCurve.pointX q v) := KPower.sub hXu hXv
  have hSumUV : KPower q (XSeries K (u * v) + XSeries K (u * v⁻¹))
      (TateCurve.pointX q (u * v) + TateCurve.pointX q (u * v⁻¹)) :=
    KPower.add hXuv hXuvinv
  have hL : KPower q
      (((XSeries K (u * v) + XSeries K (u * v⁻¹)) *
        (XSeries K u - XSeries K v)) * (XSeries K u - XSeries K v))
      ((TateCurve.pointX q (u * v) + TateCurve.pointX q (u * v⁻¹)) *
        (TateCurve.pointX q u - TateCurve.pointX q v) *
        (TateCurve.pointX q u - TateCurve.pointX q v)) :=
    KPower.mul (KPower.mul hSumUV hDiff) hDiff
  have hUV : KPower q (XSeries K u * XSeries K v)
      (TateCurve.pointX q u * TateCurve.pointX q v) := KPower.mul hXu hXv
  have hUVsum : KPower q (XSeries K u + XSeries K v)
      (TateCurve.pointX q u + TateCurve.pointX q v) := KPower.add hXu hXv
  have h2UV : KPower q (PowerSeries.C 2 * (XSeries K u * XSeries K v))
      (2 * (TateCurve.pointX q u * TateCurve.pointX q v)) :=
    KPower.const_mul 2 hUV
  have hT1 : KPower q
      ((PowerSeries.C 2 * (XSeries K u * XSeries K v)) *
        (XSeries K u + XSeries K v))
      ((2 * (TateCurve.pointX q u * TateCurve.pointX q v)) *
        (TateCurve.pointX q u + TateCurve.pointX q v)) :=
    KPower.mul h2UV hUVsum
  have h2A4 : KPower q (PowerSeries.C 2 * a4Series K) (2 * TateCurve.a₄ q) :=
    KPower.const_mul 2 hA4
  have hT3 : KPower q
      ((PowerSeries.C 2 * a4Series K) * (XSeries K u + XSeries K v))
      ((2 * TateCurve.a₄ q) * (TateCurve.pointX q u + TateCurve.pointX q v)) :=
    KPower.mul h2A4 hUVsum
  have hT4 : KPower q (PowerSeries.C 4 * a6Series K) (4 * TateCurve.a₆ q) :=
    KPower.const_mul 4 hA6
  have hR : KPower q
      ((PowerSeries.C 2 * (XSeries K u * XSeries K v)) *
          (XSeries K u + XSeries K v) +
        XSeries K u * XSeries K v +
        (PowerSeries.C 2 * a4Series K) * (XSeries K u + XSeries K v) +
        PowerSeries.C 4 * a6Series K)
      ((2 * (TateCurve.pointX q u * TateCurve.pointX q v)) *
          (TateCurve.pointX q u + TateCurve.pointX q v) +
        TateCurve.pointX q u * TateCurve.pointX q v +
        (2 * TateCurve.a₄ q) * (TateCurve.pointX q u + TateCurve.pointX q v) +
        4 * TateCurve.a₆ q) :=
    KPower.add (KPower.add (KPower.add hT1 hUV) hT3) hT4
  have hR' : KPower q
      (((XSeries K (u * v) + XSeries K (u * v⁻¹)) *
        (XSeries K u - XSeries K v)) * (XSeries K u - XSeries K v))
      ((2 * (TateCurve.pointX q u * TateCurve.pointX q v)) *
          (TateCurve.pointX q u + TateCurve.pointX q v) +
        TateCurve.pointX q u * TateCurve.pointX q v +
        (2 * TateCurve.a₄ q) * (TateCurve.pointX q u + TateCurve.pointX q v) +
        4 * TateCurve.a₆ q) := by
    rw [← hEq] at hR
    exact hR
  have hval := KPower.eq_of_same hL hR'
  simpa only [TateCurve.symSumNum, pow_two, mul_assoc] using hval

lemma diff_identity_of_series_eq {q u v : K}
    (hXu : KPower q (XSeries K u) (TateCurve.pointX q u))
    (hYu : KPower q (YSeries K u) (TateCurve.pointY q u))
    (hXv : KPower q (XSeries K v) (TateCurve.pointX q v))
    (hYv : KPower q (YSeries K v) (TateCurve.pointY q v))
    (hXuv : KPower q (XSeries K (u * v)) (TateCurve.pointX q (u * v)))
    (hXuvinv : KPower q (XSeries K (u * v⁻¹)) (TateCurve.pointX q (u * v⁻¹)))
    (hEq :
      ((XSeries K (u * v) - XSeries K (u * v⁻¹)) *
        (XSeries K u - XSeries K v)) * (XSeries K u - XSeries K v) =
      -((PowerSeries.C 2 * YSeries K u + XSeries K u) *
        (PowerSeries.C 2 * YSeries K v + XSeries K v))) :
    (TateCurve.pointX q (u * v) - TateCurve.pointX q (u * v⁻¹)) *
        (TateCurve.pointX q u - TateCurve.pointX q v) ^ 2 =
      -((2 * TateCurve.pointY q u + TateCurve.pointX q u) *
        (2 * TateCurve.pointY q v + TateCurve.pointX q v)) := by
  have hDiff : KPower q (XSeries K u - XSeries K v)
      (TateCurve.pointX q u - TateCurve.pointX q v) := KPower.sub hXu hXv
  have hDiffUV : KPower q (XSeries K (u * v) - XSeries K (u * v⁻¹))
      (TateCurve.pointX q (u * v) - TateCurve.pointX q (u * v⁻¹)) :=
    KPower.sub hXuv hXuvinv
  have hL : KPower q
      (((XSeries K (u * v) - XSeries K (u * v⁻¹)) *
        (XSeries K u - XSeries K v)) * (XSeries K u - XSeries K v))
      ((TateCurve.pointX q (u * v) - TateCurve.pointX q (u * v⁻¹)) *
        (TateCurve.pointX q u - TateCurve.pointX q v) *
        (TateCurve.pointX q u - TateCurve.pointX q v)) :=
    KPower.mul (KPower.mul hDiffUV hDiff) hDiff
  have h2Yu : KPower q (PowerSeries.C 2 * YSeries K u) (2 * TateCurve.pointY q u) :=
    KPower.const_mul 2 hYu
  have h2Yv : KPower q (PowerSeries.C 2 * YSeries K v) (2 * TateCurve.pointY q v) :=
    KPower.const_mul 2 hYv
  have hFu : KPower q (PowerSeries.C 2 * YSeries K u + XSeries K u)
      (2 * TateCurve.pointY q u + TateCurve.pointX q u) := KPower.add h2Yu hXu
  have hFv : KPower q (PowerSeries.C 2 * YSeries K v + XSeries K v)
      (2 * TateCurve.pointY q v + TateCurve.pointX q v) := KPower.add h2Yv hXv
  have hR : KPower q
      (-((PowerSeries.C 2 * YSeries K u + XSeries K u) *
        (PowerSeries.C 2 * YSeries K v + XSeries K v)))
      (-((2 * TateCurve.pointY q u + TateCurve.pointX q u) *
        (2 * TateCurve.pointY q v + TateCurve.pointX q v))) :=
    KPower.neg (KPower.mul hFu hFv)
  have hR' : KPower q
      (((XSeries K (u * v) - XSeries K (u * v⁻¹)) *
        (XSeries K u - XSeries K v)) * (XSeries K u - XSeries K v))
      (-((2 * TateCurve.pointY q u + TateCurve.pointX q u) *
        (2 * TateCurve.pointY q v + TateCurve.pointX q v))) := by
    rw [← hEq] at hR
    exact hR
  have hval := KPower.eq_of_same hL hR'
  simpa only [pow_two, mul_assoc] using hval

lemma dbl_identity_of_series_eq {q u : K}
    (hXu : KPower q (XSeries K u) (TateCurve.pointX q u))
    (hXu2 : KPower q (XSeries K (u * u)) (TateCurve.pointX q (u * u)))
    (hA4 : KPower q (a4Series K) (TateCurve.a₄ q))
    (hA6 : KPower q (a6Series K) (TateCurve.a₆ q))
    (hEq :
      XSeries K (u * u) *
        (PowerSeries.C 4 * ((XSeries K u * XSeries K u) * XSeries K u) +
          XSeries K u * XSeries K u +
          (PowerSeries.C 4 * a4Series K) * XSeries K u +
          PowerSeries.C 4 * a6Series K) =
      (((XSeries K u * XSeries K u) * XSeries K u) * XSeries K u -
        (PowerSeries.C 2 * a4Series K) * (XSeries K u * XSeries K u) -
        (PowerSeries.C 8 * a6Series K) * XSeries K u -
        (a6Series K - a4Series K * a4Series K))) :
    TateCurve.pointX q (u ^ 2) * ((TateCurve.curve q).Ψ₂Sq).eval
        (TateCurve.pointX q u) =
      ((TateCurve.curve q).Φ 2).eval (TateCurve.pointX q u) := by
  have hXX : KPower q (XSeries K u * XSeries K u)
      (TateCurve.pointX q u * TateCurve.pointX q u) := KPower.mul hXu hXu
  have hXXX : KPower q ((XSeries K u * XSeries K u) * XSeries K u)
      ((TateCurve.pointX q u * TateCurve.pointX q u) * TateCurve.pointX q u) :=
    KPower.mul hXX hXu
  have h4XXX : KPower q (PowerSeries.C 4 * ((XSeries K u * XSeries K u) * XSeries K u))
      (4 * ((TateCurve.pointX q u * TateCurve.pointX q u) * TateCurve.pointX q u)) :=
    KPower.const_mul 4 hXXX
  have h4A4 : KPower q (PowerSeries.C 4 * a4Series K) (4 * TateCurve.a₄ q) :=
    KPower.const_mul 4 hA4
  have h4A4X : KPower q ((PowerSeries.C 4 * a4Series K) * XSeries K u)
      ((4 * TateCurve.a₄ q) * TateCurve.pointX q u) := KPower.mul h4A4 hXu
  have h4A6 : KPower q (PowerSeries.C 4 * a6Series K) (4 * TateCurve.a₆ q) :=
    KPower.const_mul 4 hA6
  have hInner : KPower q
      (PowerSeries.C 4 * ((XSeries K u * XSeries K u) * XSeries K u) +
        XSeries K u * XSeries K u +
        (PowerSeries.C 4 * a4Series K) * XSeries K u +
        PowerSeries.C 4 * a6Series K)
      (4 * ((TateCurve.pointX q u * TateCurve.pointX q u) * TateCurve.pointX q u) +
        TateCurve.pointX q u * TateCurve.pointX q u +
        (4 * TateCurve.a₄ q) * TateCurve.pointX q u +
        4 * TateCurve.a₆ q) :=
    KPower.add (KPower.add (KPower.add h4XXX hXX) h4A4X) h4A6
  have hL : KPower q
      (XSeries K (u * u) *
        (PowerSeries.C 4 * ((XSeries K u * XSeries K u) * XSeries K u) +
          XSeries K u * XSeries K u +
          (PowerSeries.C 4 * a4Series K) * XSeries K u +
          PowerSeries.C 4 * a6Series K))
      (TateCurve.pointX q (u * u) *
        (4 * ((TateCurve.pointX q u * TateCurve.pointX q u) * TateCurve.pointX q u) +
          TateCurve.pointX q u * TateCurve.pointX q u +
          (4 * TateCurve.a₄ q) * TateCurve.pointX q u +
          4 * TateCurve.a₆ q)) := KPower.mul hXu2 hInner
  have hXXXX : KPower q
      (((XSeries K u * XSeries K u) * XSeries K u) * XSeries K u)
      (((TateCurve.pointX q u * TateCurve.pointX q u) * TateCurve.pointX q u) *
        TateCurve.pointX q u) := KPower.mul hXXX hXu
  have h2A4 : KPower q (PowerSeries.C 2 * a4Series K) (2 * TateCurve.a₄ q) :=
    KPower.const_mul 2 hA4
  have h2A4XX : KPower q
      ((PowerSeries.C 2 * a4Series K) * (XSeries K u * XSeries K u))
      ((2 * TateCurve.a₄ q) * (TateCurve.pointX q u * TateCurve.pointX q u)) :=
    KPower.mul h2A4 hXX
  have h8A6 : KPower q (PowerSeries.C 8 * a6Series K) (8 * TateCurve.a₆ q) :=
    KPower.const_mul 8 hA6
  have h8A6X : KPower q ((PowerSeries.C 8 * a6Series K) * XSeries K u)
      ((8 * TateCurve.a₆ q) * TateCurve.pointX q u) := KPower.mul h8A6 hXu
  have hAA : KPower q (a4Series K * a4Series K)
      (TateCurve.a₄ q * TateCurve.a₄ q) := KPower.mul hA4 hA4
  have hLast : KPower q (a6Series K - a4Series K * a4Series K)
      (TateCurve.a₆ q - TateCurve.a₄ q * TateCurve.a₄ q) := KPower.sub hA6 hAA
  have hR : KPower q
      ((((XSeries K u * XSeries K u) * XSeries K u) * XSeries K u -
        (PowerSeries.C 2 * a4Series K) * (XSeries K u * XSeries K u) -
        (PowerSeries.C 8 * a6Series K) * XSeries K u -
        (a6Series K - a4Series K * a4Series K)))
      ((((TateCurve.pointX q u * TateCurve.pointX q u) * TateCurve.pointX q u) *
          TateCurve.pointX q u -
        (2 * TateCurve.a₄ q) * (TateCurve.pointX q u * TateCurve.pointX q u) -
        (8 * TateCurve.a₆ q) * TateCurve.pointX q u -
        (TateCurve.a₆ q - TateCurve.a₄ q * TateCurve.a₄ q))) :=
    KPower.sub (KPower.sub (KPower.sub hXXXX h2A4XX) h8A6X) hLast
  have hR' : KPower q
      (XSeries K (u * u) *
        (PowerSeries.C 4 * ((XSeries K u * XSeries K u) * XSeries K u) +
          XSeries K u * XSeries K u +
          (PowerSeries.C 4 * a4Series K) * XSeries K u +
          PowerSeries.C 4 * a6Series K))
      ((((TateCurve.pointX q u * TateCurve.pointX q u) * TateCurve.pointX q u) *
          TateCurve.pointX q u -
        (2 * TateCurve.a₄ q) * (TateCurve.pointX q u * TateCurve.pointX q u) -
        (8 * TateCurve.a₆ q) * TateCurve.pointX q u -
        (TateCurve.a₆ q - TateCurve.a₄ q * TateCurve.a₄ q))) := by
    rw [← hEq] at hR
    exact hR
  have hval := KPower.eq_of_same hL hR'
  -- Rewrite the two curve polynomials and `u * u = u ^ 2`.
  have hΨ : ((TateCurve.curve q).Ψ₂Sq).eval (TateCurve.pointX q u) =
      4 * ((TateCurve.pointX q u * TateCurve.pointX q u) * TateCurve.pointX q u) +
        TateCurve.pointX q u * TateCurve.pointX q u +
        (4 * TateCurve.a₄ q) * TateCurve.pointX q u +
        4 * TateCurve.a₆ q := by
    rw [WeierstrassCurve.Affine.eval_Ψ₂Sq, TateCurve.curve_b₂,
      TateCurve.curve_b₄, TateCurve.curve_b₆]
    ring
  have hΦ : ((TateCurve.curve q).Φ 2).eval (TateCurve.pointX q u) =
      (((TateCurve.pointX q u * TateCurve.pointX q u) * TateCurve.pointX q u) *
          TateCurve.pointX q u -
        (2 * TateCurve.a₄ q) * (TateCurve.pointX q u * TateCurve.pointX q u) -
        (8 * TateCurve.a₆ q) * TateCurve.pointX q u -
        (TateCurve.a₆ q - TateCurve.a₄ q * TateCurve.a₄ q)) := by
    rw [WeierstrassCurve.Affine.eval_Φ_two, TateCurve.curve_b₄,
      TateCurve.curve_b₆, TateCurve.curve_b₈]
    ring
  have hpow : TateCurve.pointX q (u ^ 2) = TateCurve.pointX q (u * u) := by
    rw [pow_two]
  rw [hpow, hΨ, hΦ]
  exact hval

end KPowerTransfer

end ModularCurve.TateX

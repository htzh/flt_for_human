/-
The analytic integral of a radial loop against a holomorphic differential.

The statements are transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof bodies are
the port's. Pin source for each headline is wired below.

The proof is Green's theorem in polar coordinates: the loop integral is written
as the `φ`-boundary term of the polar parametrization `(s, φ) ↦ c + s r φ · e^{iφ}`
of the radial region, whose `φ`-derivative closes up by the fundamental theorem
of calculus because the parametrization is `2π`-periodic; the area term is then
the polar-coordinate form of the planar integral of the Wirtinger-type kernel
`g P Q`. All of the pin's ~79 scaffolding declarations are proof-only, so they
are `private` here, with descriptive names (`unitCircle` for the pin's `u`,
`radialMap` for `Ψ`, `clampUnit` for `sc`, `greenKernel` for `g`,
`boundaryTerm`/`boundaryDeriv` for `A`/`Aφ`, `sliceTerm`/`sliceDeriv`/
`sliceDerivClamped` for `B`/`Bs`/`Bsc`, `radialDeriv` for `rd` (not `private`:
the residue theorem reuses the clamped derivative), `greenIntegrand` for `Tint`,
`boundaryIntegrand` for `bd`, `diskIntegrand`/`radialIntegral` for `F`/`V`).

spec-pin: Theorems/Thm_Complex_integral_radial_loop_eq_two_mul_I_mul_setIntegral.lean
spec-pin: P2M/Sol/S_Complex_integral_radial_loop_eq_two_mul_I_mul_setIntegral.lean
-/
module

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace RadialGreen

open Complex MeasureTheory Set Filter intervalIntegral
open scoped Real Topology Interval

private theorem clm_decomp (L : ℂ →L[ℝ] ℂ) (w : ℂ) :
    L w = (w.re : ℂ) * L 1 + (w.im : ℂ) * L I := by
  have hw : w = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • I := by
    rw [real_smul, real_smul, mul_one]; exact (re_add_im w).symm
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul, real_smul, real_smul]

private theorem clm_real_mul (L : ℂ →L[ℝ] ℂ) (t : ℝ) (w : ℂ) : L ((t : ℂ) * w) = (t : ℂ) * L w := by
  rw [← real_smul, map_smul, real_smul]

private theorem clm_wirtinger_bar (L : ℂ →L[ℝ] ℂ) (w : ℂ) :
    I * L w - L (I * w) = 2 * I * (starRingEnd ℂ) w * ((L 1 + I * L I) / 2) := by
  rw [clm_decomp L w, clm_decomp L (I * w)]
  have h1 : ((I * w).re : ℂ) = -(w.im : ℂ) := by simp
  have h2 : ((I * w).im : ℂ) = (w.re : ℂ) := by simp
  have h3 : (starRingEnd ℂ) w = (w.re : ℂ) - (w.im : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [h1, h2, h3]
  linear_combination (-(w.re : ℂ) * L I + (w.im : ℂ) * L 1 + I * (w.im : ℂ) * L I) * I_sq

private theorem clm_wirtinger (L : ℂ →L[ℝ] ℂ) (w : ℂ) :
    I * L w + L (I * w) = 2 * I * w * ((L 1 - I * L I) / 2) := by
  rw [clm_decomp L w, clm_decomp L (I * w)]
  have h1 : ((I * w).re : ℂ) = -(w.im : ℂ) := by simp
  have h2 : ((I * w).im : ℂ) = (w.re : ℂ) := by simp
  have h3 : w = (w.re : ℂ) + (w.im : ℂ) * I := (re_add_im w).symm
  rw [h1, h2]
  conv_rhs => rw [h3]
  linear_combination ((w.re : ℂ) * L I - (w.im : ℂ) * L 1 + I * (w.im : ℂ) * L I) * I_sq

private noncomputable def unitCircle (φ : ℝ) : ℂ := exp (φ * I)

private noncomputable def unitCircleConj (φ : ℝ) : ℂ := exp (-(φ * I))

private theorem unitCircle_mul_conj (φ : ℝ) : unitCircle φ * unitCircleConj φ = 1 := by
  rw [unitCircle, unitCircleConj, ← exp_add, add_neg_cancel, exp_zero]

private theorem conj_unitCircle (φ : ℝ) : (starRingEnd ℂ) (unitCircle φ) = unitCircleConj φ := by
  rw [unitCircle, unitCircleConj, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]

private theorem norm_unitCircle (φ : ℝ) : ‖unitCircle φ‖ = 1 := norm_exp_ofReal_mul_I φ

private theorem unitCircle_ne_zero (φ : ℝ) : unitCircle φ ≠ 0 := exp_ne_zero _

private theorem continuous_unitCircle : Continuous unitCircle := by unfold unitCircle; fun_prop

private theorem continuous_unitCircleConj : Continuous unitCircleConj := by unfold unitCircleConj; fun_prop

private theorem hasDerivAt_unitCircle (φ : ℝ) : HasDerivAt unitCircle (unitCircle φ * I) φ := by
  have h : HasDerivAt (fun x : ℝ => (x : ℂ) * I) (1 * I) φ := (hasDerivAt_id φ).ofReal_comp.mul_const I
  have := (Complex.hasDerivAt_exp ((φ : ℂ) * I)).comp φ h
  simp only [one_mul] at this
  exact this

private theorem hasDerivAt_unitCircleConj (φ : ℝ) : HasDerivAt unitCircleConj (unitCircleConj φ * (-I)) φ := by
  have h : HasDerivAt (fun x : ℝ => -((x : ℂ) * I)) (-(1 * I)) φ :=
    ((hasDerivAt_id φ).ofReal_comp.mul_const I).neg
  have := (Complex.hasDerivAt_exp (-((φ : ℂ) * I))).comp φ h
  simp [unitCircleConj, one_mul] at this ⊢
  exact this

private theorem unitCircle_add_two_pi (φ : ℝ) : unitCircle (φ + 2 * π) = unitCircle φ := by
  rw [unitCircle, unitCircle, ofReal_add, add_mul, exp_add]
  have : exp (((2 * π : ℝ) : ℂ) * I) = 1 := by
    rw [show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring]
    exact exp_two_pi_mul_I
  rw [this, mul_one]

private theorem unitCircleConj_add_two_pi (φ : ℝ) : unitCircleConj (φ + 2 * π) = unitCircleConj φ := by
  rw [← conj_unitCircle, ← conj_unitCircle, unitCircle_add_two_pi]

private theorem conj_coef_mul_unitCircle (x y φ : ℝ) :
    (starRingEnd ℂ) (((x : ℂ) + (y : ℂ) * I) * unitCircle φ) = ((x : ℂ) - (y : ℂ) * I) * unitCircleConj φ := by
  rw [map_mul, conj_unitCircle, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]
  ring

private theorem periodic_apply_arg {r : ℝ → ℝ} (hper : Function.Periodic r (2 * π)) {t : ℝ} (ht : 0 < t)
    (φ : ℝ) : r (arg ((t : ℂ) * unitCircle φ)) = r φ := by
  rw [arg_real_mul _ ht, unitCircle, arg_exp_mul_I, toIocMod]
  exact hper.sub_zsmul_eq _

section Setting

variable (c : ℂ) (r : ℝ → ℝ) (P Q : ℂ → ℂ)

private noncomputable def radialMap (φ s : ℝ) : ℂ := c + (s : ℂ) * (r φ : ℂ) * unitCircle φ

private noncomputable def clampUnit (s : ℝ) : ℝ := (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)

private theorem clampUnit_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : clampUnit s = s := by
  rw [clampUnit, projIcc_of_mem _ hs]

private theorem clampUnit_mem (s : ℝ) : clampUnit s ∈ Icc (0 : ℝ) 1 := (projIcc 0 1 zero_le_one s).2

private theorem continuous_clampUnit : Continuous clampUnit := continuous_subtype_val.comp continuous_projIcc

private noncomputable def radialMapClamped (φ s : ℝ) : ℂ := radialMap c r φ (clampUnit s)

private noncomputable def greenKernel (z : ℂ) : ℂ :=
  (fderiv ℝ P z 1 + I * fderiv ℝ P z I) / 2 - (fderiv ℝ Q z 1 - I * fderiv ℝ Q z I) / 2

private noncomputable def boundaryTerm (φ s : ℝ) : ℂ :=
  (P (radialMapClamped c r φ s) * unitCircle φ + Q (radialMapClamped c r φ s) * unitCircleConj φ) * r φ

noncomputable def radialDeriv (a b : ℝ) (hab : a ≤ b) (φ : ℝ) : ℝ :=
  derivWithin r (Icc a b) (projIcc a b hab φ : ℝ)

private noncomputable def boundaryDeriv (a b : ℝ) (hab : a ≤ b) (φ s : ℝ) : ℂ :=
  (fderiv ℝ P (radialMapClamped c r φ s) ((clampUnit s : ℂ) * ((radialDeriv r a b hab φ : ℂ) + (r φ : ℂ) * I) * unitCircle φ) * unitCircle φ +
      P (radialMapClamped c r φ s) * (unitCircle φ * I) +
      fderiv ℝ Q (radialMapClamped c r φ s) ((clampUnit s : ℂ) * ((radialDeriv r a b hab φ : ℂ) + (r φ : ℂ) * I) * unitCircle φ) * unitCircleConj φ +
      Q (radialMapClamped c r φ s) * (unitCircleConj φ * (-I))) * r φ +
    (P (radialMapClamped c r φ s) * unitCircle φ + Q (radialMapClamped c r φ s) * unitCircleConj φ) * radialDeriv r a b hab φ

private noncomputable def sliceTerm (a b : ℝ) (hab : a ≤ b) (φ s : ℝ) : ℂ :=
  P (radialMap c r φ s) * (s : ℂ) * (((radialDeriv r a b hab φ : ℂ) + (r φ : ℂ) * I) * unitCircle φ) +
    Q (radialMap c r φ s) * (s : ℂ) * (((radialDeriv r a b hab φ : ℂ) - (r φ : ℂ) * I) * unitCircleConj φ)

private noncomputable def sliceDeriv (a b : ℝ) (hab : a ≤ b) (φ s : ℝ) : ℂ :=
  (fderiv ℝ P (radialMap c r φ s) ((r φ : ℂ) * unitCircle φ) * (s : ℂ) + P (radialMap c r φ s) * 1) *
      (((radialDeriv r a b hab φ : ℂ) + (r φ : ℂ) * I) * unitCircle φ) +
    (fderiv ℝ Q (radialMap c r φ s) ((r φ : ℂ) * unitCircle φ) * (s : ℂ) + Q (radialMap c r φ s) * 1) *
      (((radialDeriv r a b hab φ : ℂ) - (r φ : ℂ) * I) * unitCircleConj φ)

private noncomputable def sliceDerivClamped (a b : ℝ) (hab : a ≤ b) (φ s : ℝ) : ℂ :=
  (fderiv ℝ P (radialMapClamped c r φ s) ((r φ : ℂ) * unitCircle φ) * (clampUnit s : ℂ) + P (radialMapClamped c r φ s) * 1) *
      (((radialDeriv r a b hab φ : ℂ) + (r φ : ℂ) * I) * unitCircle φ) +
    (fderiv ℝ Q (radialMapClamped c r φ s) ((r φ : ℂ) * unitCircle φ) * (clampUnit s : ℂ) + Q (radialMapClamped c r φ s) * 1) *
      (((radialDeriv r a b hab φ : ℂ) - (r φ : ℂ) * I) * unitCircleConj φ)

private noncomputable def greenIntegrand (φ s : ℝ) : ℂ :=
  2 * I * (clampUnit s : ℂ) * (r φ : ℂ) ^ 2 * greenKernel P Q (radialMapClamped c r φ s)

private theorem sliceDeriv_eq_clamped (a b : ℝ) (hab : a ≤ b) (φ : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    sliceDeriv c r P Q a b hab φ s = sliceDerivClamped c r P Q a b hab φ s := by
  simp only [sliceDeriv, sliceDerivClamped, radialMapClamped, clampUnit_of_mem hs]

private theorem sliceDerivClamped_eq (a b : ℝ) (hab : a ≤ b) (φ s : ℝ) :
    sliceDerivClamped c r P Q a b hab φ s = boundaryDeriv c r P Q a b hab φ s + greenIntegrand c r P Q φ s := by
  simp only [sliceDerivClamped, boundaryDeriv, greenIntegrand, greenKernel]
  set L := fderiv ℝ P (radialMapClamped c r φ s)
  set M := fderiv ℝ Q (radialMapClamped c r φ s)
  set p := P (radialMapClamped c r φ s)
  set q := Q (radialMapClamped c r φ s)
  have hUUb := unitCircle_mul_conj φ
  set U := unitCircle φ
  set Ub := unitCircleConj φ
  have hL1 : L ((r φ : ℂ) * U) = (r φ : ℂ) * L U := clm_real_mul L _ _
  have hM1 : M ((r φ : ℂ) * U) = (r φ : ℂ) * M U := clm_real_mul M _ _
  have hL2 : L ((clampUnit s : ℂ) * ((radialDeriv r a b hab φ : ℂ) + (r φ : ℂ) * I) * U) =
      (clampUnit s : ℂ) * ((radialDeriv r a b hab φ : ℂ) * L U + (r φ : ℂ) * L (I * U)) := by
    rw [mul_assoc, clm_real_mul, add_mul, map_add, clm_real_mul, mul_assoc, clm_real_mul]
  have hM2 : M ((clampUnit s : ℂ) * ((radialDeriv r a b hab φ : ℂ) + (r φ : ℂ) * I) * U) =
      (clampUnit s : ℂ) * ((radialDeriv r a b hab φ : ℂ) * M U + (r φ : ℂ) * M (I * U)) := by
    rw [mul_assoc, clm_real_mul, add_mul, map_add, clm_real_mul, mul_assoc, clm_real_mul]
  have hWP := clm_wirtinger_bar L U
  have hWQ := clm_wirtinger M U
  rw [conj_unitCircle] at hWP
  rw [hL1, hM1, hL2, hM2]
  linear_combination ((clampUnit s : ℂ) * (r φ : ℂ) ^ 2 * U) * hWP -
    ((clampUnit s : ℂ) * (r φ : ℂ) ^ 2 * Ub) * hWQ +
    (2 * I * (clampUnit s : ℂ) * (r φ : ℂ) ^ 2 *
      ((L 1 + I * L I) / 2 - (M 1 - I * M I) / 2)) * hUUb

end Setting

section Analysis

variable {c : ℂ} {r : ℝ → ℝ} {P Q : ℂ → ℂ} {U : Set ℂ}
  (hcont : Continuous r) (hper : Function.Periodic r (2 * π)) (hpos : ∀ φ, 0 < r φ)
  (hU : IsOpen U) (hKU : ∀ z : ℂ, ‖z - c‖ ≤ r (arg (z - c)) → z ∈ U)
  (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)

include hper hpos in
private theorem mem_K_radialMap (φ : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖radialMap c r φ s - c‖ ≤ r (arg (radialMap c r φ s - c)) := by
  have hradialMap : radialMap c r φ s - c = ((s * r φ : ℝ) : ℂ) * unitCircle φ := by
    simp only [radialMap]; push_cast; ring
  rw [hradialMap]
  rcases hs.1.eq_or_lt with h0 | h0
  · rw [← h0]
    simp only [zero_mul, ofReal_zero, norm_zero, arg_zero]
    exact (hpos 0).le
  · have ht : 0 < s * r φ := mul_pos h0 (hpos φ)
    rw [periodic_apply_arg hper ht, norm_mul, norm_unitCircle, mul_one, Complex.norm_of_nonneg ht.le]
    calc s * r φ ≤ 1 * r φ := by gcongr; exacts [(hpos φ).le, hs.2]
      _ = r φ := one_mul _

include hper hpos hKU in
private theorem radialMap_mem_U (φ : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : radialMap c r φ s ∈ U :=
  hKU _ (mem_K_radialMap hper hpos φ hs)

include hper hpos hKU in
private theorem radialMapClamped_mem_U (φ s : ℝ) : radialMapClamped c r φ s ∈ U :=
  radialMap_mem_U hper hpos hKU φ (clampUnit_mem s)

include hcont in
private theorem continuous_radialMapClamped : Continuous fun p : ℝ × ℝ => radialMapClamped c r p.1 p.2 := by
  unfold radialMapClamped radialMap
  have h1 : Continuous fun p : ℝ × ℝ => (clampUnit p.2 : ℂ) :=
    continuous_ofReal.comp (continuous_clampUnit.comp continuous_snd)
  have h2 : Continuous fun p : ℝ × ℝ => (r p.1 : ℂ) :=
    continuous_ofReal.comp (hcont.comp continuous_fst)
  have h3 : Continuous fun p : ℝ × ℝ => unitCircle p.1 := continuous_unitCircle.comp continuous_fst
  exact continuous_const.add ((h1.mul h2).mul h3)

include hcont hper hpos hKU hP in
private theorem continuous_P_radialMapClamped : Continuous fun p : ℝ × ℝ => P (radialMapClamped c r p.1 p.2) :=
  hP.continuousOn.comp_continuous (continuous_radialMapClamped hcont) fun p => radialMapClamped_mem_U hper hpos hKU p.1 p.2

include hcont hper hpos hU hKU hP in
private theorem continuous_DP_radialMapClamped {v : ℝ × ℝ → ℂ} (hv : Continuous v) :
    Continuous fun p : ℝ × ℝ => fderiv ℝ P (radialMapClamped c r p.1 p.2) (v p) :=
  ((hP.continuousOn_fderiv_of_isOpen hU le_rfl).comp_continuous (continuous_radialMapClamped hcont)
    fun p => radialMapClamped_mem_U hper hpos hKU p.1 p.2).clm_apply hv

private theorem continuous_radialDeriv {a b : ℝ} (hab : a < b) (hC : ContDiffOn ℝ 2 r (Icc a b)) :
    Continuous (radialDeriv r a b hab.le) :=
  (hC.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun φ => (projIcc a b hab.le φ).2

private theorem continuous_atoms (hcont : Continuous r) :
    (Continuous fun p : ℝ × ℝ => unitCircle p.1) ∧ (Continuous fun p : ℝ × ℝ => unitCircleConj p.1) ∧
      (Continuous fun p : ℝ × ℝ => (r p.1 : ℂ)) ∧ (Continuous fun p : ℝ × ℝ => (clampUnit p.2 : ℂ)) :=
  ⟨continuous_unitCircle.comp continuous_fst, continuous_unitCircleConj.comp continuous_fst,
    continuous_ofReal.comp (hcont.comp continuous_fst),
    continuous_ofReal.comp (continuous_clampUnit.comp continuous_snd)⟩

include hcont hper hpos hKU hP hQ in
private theorem continuous_boundaryTerm : Continuous fun p : ℝ × ℝ => boundaryTerm c r P Q p.1 p.2 := by
  obtain ⟨hu1, hub1, hr1, -⟩ := continuous_atoms (r := r) hcont
  have hPc := continuous_P_radialMapClamped hcont hper hpos hKU hP
  have hQc := continuous_P_radialMapClamped hcont hper hpos hKU hQ
  show Continuous fun p : ℝ × ℝ =>
    (P (radialMapClamped c r p.1 p.2) * unitCircle p.1 + Q (radialMapClamped c r p.1 p.2) * unitCircleConj p.1) * (r p.1 : ℂ)
  exact ((hPc.mul hu1).add (hQc.mul hub1)).mul hr1

include hcont hper hpos hU hKU hP hQ in
private theorem continuous_greenKernel_radialMapClamped : Continuous fun p : ℝ × ℝ => greenKernel P Q (radialMapClamped c r p.1 p.2) := by
  have h1 := continuous_DP_radialMapClamped hcont hper hpos hU hKU hP (continuous_const (y := (1 : ℂ)))
  have h2 := continuous_DP_radialMapClamped hcont hper hpos hU hKU hP (continuous_const (y := I))
  have h3 := continuous_DP_radialMapClamped hcont hper hpos hU hKU hQ (continuous_const (y := (1 : ℂ)))
  have h4 := continuous_DP_radialMapClamped hcont hper hpos hU hKU hQ (continuous_const (y := I))
  show Continuous fun p : ℝ × ℝ =>
    (fderiv ℝ P (radialMapClamped c r p.1 p.2) 1 + I * fderiv ℝ P (radialMapClamped c r p.1 p.2) I) / 2 -
      (fderiv ℝ Q (radialMapClamped c r p.1 p.2) 1 - I * fderiv ℝ Q (radialMapClamped c r p.1 p.2) I) / 2
  exact ((h1.add (continuous_const.mul h2)).div_const 2).sub
    ((h3.sub (continuous_const.mul h4)).div_const 2)

include hcont hper hpos hU hKU hP hQ in
private theorem continuous_greenIntegrand : Continuous fun p : ℝ × ℝ => greenIntegrand c r P Q p.1 p.2 := by
  obtain ⟨-, -, hr1, hsc2⟩ := continuous_atoms (r := r) hcont
  have hg := continuous_greenKernel_radialMapClamped hcont hper hpos hU hKU hP hQ
  show Continuous fun p : ℝ × ℝ =>
    2 * I * (clampUnit p.2 : ℂ) * (r p.1 : ℂ) ^ 2 * greenKernel P Q (radialMapClamped c r p.1 p.2)
  exact (((continuous_const.mul hsc2).mul (hr1.pow 2)).mul hg)

include hcont hper hpos hU hKU hP hQ in
private theorem continuous_boundaryDeriv {a b : ℝ} (hab : a < b) (hC : ContDiffOn ℝ 2 r (Icc a b)) :
    Continuous fun p : ℝ × ℝ => boundaryDeriv c r P Q a b hab.le p.1 p.2 := by
  obtain ⟨hu1, hub1, hr1, hsc2⟩ := continuous_atoms (r := r) hcont
  have hrd1 : Continuous fun p : ℝ × ℝ => (radialDeriv r a b hab.le p.1 : ℂ) :=
    continuous_ofReal.comp ((continuous_radialDeriv hab hC).comp continuous_fst)
  have hv : Continuous fun p : ℝ × ℝ =>
      (clampUnit p.2 : ℂ) * ((radialDeriv r a b hab.le p.1 : ℂ) + (r p.1 : ℂ) * I) * unitCircle p.1 :=
    (hsc2.mul (hrd1.add (hr1.mul continuous_const))).mul hu1
  have hPc := continuous_P_radialMapClamped hcont hper hpos hKU hP
  have hQc := continuous_P_radialMapClamped hcont hper hpos hKU hQ
  have hDP := continuous_DP_radialMapClamped hcont hper hpos hU hKU hP hv
  have hDQ := continuous_DP_radialMapClamped hcont hper hpos hU hKU hQ hv
  show Continuous fun p : ℝ × ℝ =>
    (fderiv ℝ P (radialMapClamped c r p.1 p.2)
          ((clampUnit p.2 : ℂ) * ((radialDeriv r a b hab.le p.1 : ℂ) + (r p.1 : ℂ) * I) * unitCircle p.1) * unitCircle p.1 +
        P (radialMapClamped c r p.1 p.2) * (unitCircle p.1 * I) +
        fderiv ℝ Q (radialMapClamped c r p.1 p.2)
          ((clampUnit p.2 : ℂ) * ((radialDeriv r a b hab.le p.1 : ℂ) + (r p.1 : ℂ) * I) * unitCircle p.1) * unitCircleConj p.1 +
        Q (radialMapClamped c r p.1 p.2) * (unitCircleConj p.1 * (-I))) * (r p.1 : ℂ) +
      (P (radialMapClamped c r p.1 p.2) * unitCircle p.1 + Q (radialMapClamped c r p.1 p.2) * unitCircleConj p.1) * (radialDeriv r a b hab.le p.1 : ℂ)
  exact (((((hDP.mul hu1).add (hPc.mul (hu1.mul continuous_const))).add (hDQ.mul hub1)).add
    (hQc.mul (hub1.mul continuous_const))).mul hr1).add (((hPc.mul hu1).add (hQc.mul hub1)).mul hrd1)

include hcont hper hpos hU hKU hP hQ in
private theorem continuous_sliceDerivClamped {a b : ℝ} (hab : a < b) (hC : ContDiffOn ℝ 2 r (Icc a b)) :
    Continuous fun p : ℝ × ℝ => sliceDerivClamped c r P Q a b hab.le p.1 p.2 := by
  obtain ⟨hu1, hub1, hr1, hsc2⟩ := continuous_atoms (r := r) hcont
  have hrd1 : Continuous fun p : ℝ × ℝ => (radialDeriv r a b hab.le p.1 : ℂ) :=
    continuous_ofReal.comp ((continuous_radialDeriv hab hC).comp continuous_fst)
  have hv : Continuous fun p : ℝ × ℝ => (r p.1 : ℂ) * unitCircle p.1 := hr1.mul hu1
  have hPc := continuous_P_radialMapClamped hcont hper hpos hKU hP
  have hQc := continuous_P_radialMapClamped hcont hper hpos hKU hQ
  have hDP := continuous_DP_radialMapClamped hcont hper hpos hU hKU hP hv
  have hDQ := continuous_DP_radialMapClamped hcont hper hpos hU hKU hQ hv
  show Continuous fun p : ℝ × ℝ =>
    (fderiv ℝ P (radialMapClamped c r p.1 p.2) ((r p.1 : ℂ) * unitCircle p.1) * (clampUnit p.2 : ℂ) + P (radialMapClamped c r p.1 p.2) * 1) *
        (((radialDeriv r a b hab.le p.1 : ℂ) + (r p.1 : ℂ) * I) * unitCircle p.1) +
      (fderiv ℝ Q (radialMapClamped c r p.1 p.2) ((r p.1 : ℂ) * unitCircle p.1) * (clampUnit p.2 : ℂ) + Q (radialMapClamped c r p.1 p.2) * 1) *
        (((radialDeriv r a b hab.le p.1 : ℂ) - (r p.1 : ℂ) * I) * unitCircleConj p.1)
  exact (((hDP.mul hsc2).add (hPc.mul continuous_const)).mul
      ((hrd1.add (hr1.mul continuous_const)).mul hu1)).add
    (((hDQ.mul hsc2).add (hQc.mul continuous_const)).mul
      ((hrd1.sub (hr1.mul continuous_const)).mul hub1))

private theorem continuous_slice_left {f : ℝ → ℝ → ℂ} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2)
    (φ : ℝ) : Continuous fun s => f φ s :=
  hf.comp (continuous_const.prodMk continuous_id)

private theorem continuous_slice_right {f : ℝ → ℝ → ℂ} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2)
    (s : ℝ) : Continuous fun φ => f φ s :=
  hf.comp (continuous_id.prodMk continuous_const)

private theorem continuous_param_integral {f : ℝ → ℝ → ℂ} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) :
    Continuous fun φ => ∫ s in (0 : ℝ)..1, f φ s :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := f) hf 0 1

private theorem hasDerivAt_radialMap_s (φ s : ℝ) : HasDerivAt (fun s : ℝ => radialMap c r φ s) ((r φ : ℂ) * unitCircle φ) s := by
  have h : (fun s : ℝ => radialMap c r φ s) = fun s : ℝ => c + (s : ℂ) * ((r φ : ℂ) * unitCircle φ) := by
    ext s; simp only [radialMap, mul_assoc]
  rw [h]
  exact (((hasDerivAt_id s).ofReal_comp.mul_const _).const_add c).congr_deriv (by simp)

private theorem hasDerivAt_radialMapClamped_φ {φ δ : ℝ} (hr : HasDerivAt r δ φ) (s : ℝ) :
    HasDerivAt (fun φ => radialMapClamped c r φ s) ((clampUnit s : ℂ) * ((δ : ℂ) + (r φ : ℂ) * I) * unitCircle φ) φ := by
  have h1 : HasDerivAt (fun φ => (r φ : ℂ)) (δ : ℂ) φ := hr.ofReal_comp
  have h2 := ((h1.mul (hasDerivAt_unitCircle φ)).const_mul (clampUnit s : ℂ)).const_add c
  have h : (fun φ => radialMapClamped c r φ s) = fun φ => c + (clampUnit s : ℂ) * ((r φ : ℂ) * unitCircle φ) := by
    ext φ; simp only [radialMapClamped, radialMap, mul_assoc]
  rw [h]
  exact h2.congr_deriv (by ring)

include hP hU in
private theorem hasFDerivAt_P {z : ℂ} (hz : z ∈ U) : HasFDerivAt P (fderiv ℝ P z) z :=
  ((hP.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)).hasFDerivAt

include hP hQ hU in
private theorem hasDerivAt_sliceTerm {a b : ℝ} (hab : a ≤ b) (φ : ℝ) {s : ℝ} (hs : radialMap c r φ s ∈ U) :
    HasDerivAt (fun s => sliceTerm c r P Q a b hab φ s) (sliceDeriv c r P Q a b hab φ s) s := by
  have hPz := (hasFDerivAt_P hU hP hs).comp_hasDerivAt s (hasDerivAt_radialMap_s (c := c) (r := r) φ s)
  have hQz := (hasFDerivAt_P hU hQ hs).comp_hasDerivAt s (hasDerivAt_radialMap_s (c := c) (r := r) φ s)
  have hs1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := (hasDerivAt_id s).ofReal_comp
  exact ((hPz.mul hs1).mul_const _).add ((hQz.mul hs1).mul_const _)

private theorem sliceTerm_zero {a b : ℝ} (hab : a ≤ b) (φ : ℝ) : sliceTerm c r P Q a b hab φ 0 = 0 := by
  simp [sliceTerm]

private theorem sliceTerm_one {a b : ℝ} (hab : a ≤ b) (φ : ℝ) :
    sliceTerm c r P Q a b hab φ 1 =
      P (c + (r φ : ℂ) * unitCircle φ) * (((radialDeriv r a b hab φ : ℂ) + (r φ : ℂ) * I) * unitCircle φ) +
        Q (c + (r φ : ℂ) * unitCircle φ) * (((radialDeriv r a b hab φ : ℂ) - (r φ : ℂ) * I) * unitCircleConj φ) := by
  simp [sliceTerm, radialMap]

include hcont hper hpos hU hKU hP hQ in

private theorem sliceTerm_one_eq_integral {a b : ℝ} (hab : a < b) (hC : ContDiffOn ℝ 2 r (Icc a b)) (φ : ℝ) :
    sliceTerm c r P Q a b hab.le φ 1 = ∫ s in (0 : ℝ)..1, sliceDerivClamped c r P Q a b hab.le φ s := by
  have hcs : Continuous fun s => sliceDerivClamped c r P Q a b hab.le φ s :=
    continuous_slice_left (continuous_sliceDerivClamped hcont hper hpos hU hKU hP hQ hab hC) φ
  have hcs' : ContinuousOn (fun s => sliceDeriv c r P Q a b hab.le φ s) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hcs.continuousOn.congr fun s hs => sliceDeriv_eq_clamped c r P Q a b hab.le φ hs
  have hftc := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun s => sliceTerm c r P Q a b hab.le φ s) (f' := fun s => sliceDeriv c r P Q a b hab.le φ s)
    (fun s hs => hasDerivAt_sliceTerm hU hP hQ hab.le φ
      (radialMap_mem_U hper hpos hKU φ (by rwa [uIcc_of_le zero_le_one] at hs)))
    hcs'.intervalIntegrable
  simp only [sliceTerm_zero, sub_zero] at hftc
  rw [← hftc]
  exact intervalIntegral.integral_congr fun s hs => sliceDeriv_eq_clamped c r P Q a b hab.le φ
    (by rwa [uIcc_of_le zero_le_one] at hs)

private theorem hasDerivAt_radialDeriv {a b : ℝ} (hab : a < b) (hC : ContDiffOn ℝ 2 r (Icc a b)) {φ : ℝ}
    (hφ : φ ∈ Ioo a b) : HasDerivAt r (radialDeriv r a b hab.le φ) φ := by
  have hmem : φ ∈ Icc a b := ⟨hφ.1.le, hφ.2.le⟩
  have hd : DifferentiableAt ℝ r φ :=
    (hC.differentiableOn (by norm_num)).differentiableAt (Icc_mem_nhds hφ.1 hφ.2)
  have : radialDeriv r a b hab.le φ = deriv r φ := by
    rw [radialDeriv, projIcc_of_mem hab.le hmem]
    exact hd.derivWithin (uniqueDiffOn_Icc hab φ hmem)
  rw [this]
  exact hd.hasDerivAt

include hper hpos hU hKU hP hQ in

private theorem hasDerivAt_boundaryTerm {a b : ℝ} (hab : a < b) (hC : ContDiffOn ℝ 2 r (Icc a b)) {φ : ℝ}
    (hφ : φ ∈ Ioo a b) (s : ℝ) :
    HasDerivAt (fun φ => boundaryTerm c r P Q φ s) (boundaryDeriv c r P Q a b hab.le φ s) φ := by
  have hr := hasDerivAt_radialDeriv hab hC hφ
  have hradialMap := hasDerivAt_radialMapClamped_φ (c := c) hr s
  have hPz := (hasFDerivAt_P hU hP (radialMapClamped_mem_U hper hpos hKU φ s)).comp_hasDerivAt φ hradialMap
  have hQz := (hasFDerivAt_P hU hQ (radialMapClamped_mem_U hper hpos hKU φ s)).comp_hasDerivAt φ hradialMap
  have h2 := ((hPz.mul (hasDerivAt_unitCircle φ)).add (hQz.mul (hasDerivAt_unitCircleConj φ))).mul hr.ofReal_comp
  refine h2.congr_deriv ?_
  simp only [boundaryDeriv, Function.comp_apply, Pi.mul_apply, Pi.add_apply]
  ring

include hcont hper hpos hU hKU hP hQ in

private theorem hasDerivAt_G {a b : ℝ} (hab : a < b) (hC : ContDiffOn ℝ 2 r (Icc a b)) {φ₀ : ℝ}
    (hφ₀ : φ₀ ∈ Ioo a b) :
    HasDerivAt (fun φ => ∫ s in (0 : ℝ)..1, boundaryTerm c r P Q φ s)
      (∫ s in (0 : ℝ)..1, boundaryDeriv c r P Q a b hab.le φ₀ s) φ₀ := by
  have hAc := continuous_boundaryTerm hcont hper hpos hKU hP hQ (c := c)
  have hboundaryDerivc := continuous_boundaryDeriv hcont hper hpos hU hKU hP hQ (c := c) hab hC
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc a b ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hboundaryDerivc.continuousOn
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (μ := volume) (a := (0 : ℝ)) (b := 1) (F := fun φ s => boundaryTerm c r P Q φ s)
    (F' := fun φ s => boundaryDeriv c r P Q a b hab.le φ s) (x₀ := φ₀) (s := Ioo a b) (bound := fun _ => M)
    (Ioo_mem_nhds hφ₀.1 hφ₀.2)
    (Filter.Eventually.of_forall fun φ => (continuous_slice_left hAc φ).aestronglyMeasurable)
    ((continuous_slice_left hAc φ₀).intervalIntegrable _ _)
    (continuous_slice_left hboundaryDerivc φ₀).aestronglyMeasurable
    (by
      refine Filter.Eventually.of_forall fun s hs φ hφ => hM (φ, s) ⟨⟨hφ.1.le, hφ.2.le⟩, ?_⟩
      rw [uIoc_of_le zero_le_one] at hs
      exact ⟨hs.1.le, hs.2⟩)
    _root_.intervalIntegrable_const
    (Filter.Eventually.of_forall fun s _ φ hφ => hasDerivAt_boundaryTerm hper hpos hU hKU hP hQ hab hC hφ s)
  exact key.2

end Analysis

section Arcs

variable {c : ℂ} {r : ℝ → ℝ} {P Q : ℂ → ℂ} {U : Set ℂ}
  (hcont : Continuous r) (hper : Function.Periodic r (2 * π)) (hpos : ∀ φ, 0 < r φ)
  (hU : IsOpen U) (hKU : ∀ z : ℂ, ‖z - c‖ ≤ r (arg (z - c)) → z ∈ U)
  (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)

private noncomputable def boundaryIntegrand (c : ℂ) (r : ℝ → ℝ) (P Q : ℂ → ℂ) (φ : ℝ) : ℂ :=
  P (c + r φ * exp (φ * I)) * ((((deriv r φ : ℝ) : ℂ) + r φ * I) * exp (φ * I)) +
    Q (c + r φ * exp (φ * I)) * (starRingEnd ℂ) ((((deriv r φ : ℝ) : ℂ) + r φ * I) * exp (φ * I))

private theorem conj_coef_mul_exp (x y φ : ℝ) :
    (starRingEnd ℂ) (((x : ℂ) + (y : ℂ) * I) * exp (φ * I)) = ((x : ℂ) - (y : ℂ) * I) * unitCircleConj φ :=
  conj_coef_mul_unitCircle x y φ

private theorem boundaryIntegrand_eq_sliceTerm_one {a b : ℝ} (hab : a < b) (hC : ContDiffOn ℝ 2 r (Icc a b)) {φ : ℝ}
    (hφ : φ ∈ Ioo a b) : boundaryIntegrand c r P Q φ = sliceTerm c r P Q a b hab.le φ 1 := by
  rw [boundaryIntegrand, sliceTerm_one, (hasDerivAt_radialDeriv hab hC hφ).deriv, conj_coef_mul_exp]
  rfl

include hcont hper hpos hU hKU hP hQ in

private theorem arc_integral {a b : ℝ} (hab : a < b) (hC : ContDiffOn ℝ 2 r (Icc a b)) :
    (∫ φ in a..b, boundaryIntegrand c r P Q φ) =
        ((∫ s in (0 : ℝ)..1, boundaryTerm c r P Q b s) - ∫ s in (0 : ℝ)..1, boundaryTerm c r P Q a s) +
          ∫ φ in a..b, ∫ s in (0 : ℝ)..1, greenIntegrand c r P Q φ s ∧
      IntervalIntegrable (boundaryIntegrand c r P Q) volume a b := by
  have hboundaryDerivc := continuous_boundaryDeriv hcont hper hpos hU hKU hP hQ (c := c) hab hC
  have hTc := continuous_greenIntegrand hcont hper hpos hU hKU hP hQ (c := c)
  have hAc := continuous_boundaryTerm hcont hper hpos hKU hP hQ (c := c)
  have hD : Continuous fun φ => ∫ s in (0 : ℝ)..1, boundaryDeriv c r P Q a b hab.le φ s :=
    continuous_param_integral hboundaryDerivc
  have hT : Continuous fun φ => ∫ s in (0 : ℝ)..1, greenIntegrand c r P Q φ s := continuous_param_integral hTc
  have hG : Continuous fun φ => ∫ s in (0 : ℝ)..1, boundaryTerm c r P Q φ s := continuous_param_integral hAc
  have hpt : ∀ φ ∈ Ioo a b, boundaryIntegrand c r P Q φ =
      (∫ s in (0 : ℝ)..1, boundaryDeriv c r P Q a b hab.le φ s) + ∫ s in (0 : ℝ)..1, greenIntegrand c r P Q φ s := by
    intro φ hφ
    rw [boundaryIntegrand_eq_sliceTerm_one hab hC hφ, sliceTerm_one_eq_integral hcont hper hpos hU hKU hP hQ hab hC φ,
      ← intervalIntegral.integral_add ((continuous_slice_left hboundaryDerivc φ).intervalIntegrable _ _)
        ((continuous_slice_left hTc φ).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun s _ => sliceDerivClamped_eq c r P Q a b hab.le φ s
  have hae : ∀ᵐ φ ∂(volume : Measure ℝ), φ ∈ Ι a b → boundaryIntegrand c r P Q φ =
      (∫ s in (0 : ℝ)..1, boundaryDeriv c r P Q a b hab.le φ s) + ∫ s in (0 : ℝ)..1, greenIntegrand c r P Q φ s := by
    have hb : ∀ᵐ φ ∂(volume : Measure ℝ), φ ∉ ({b} : Set ℝ) :=
      compl_mem_ae_iff.2 (measure_singleton b)
    filter_upwards [hb] with φ hφb hφI
    rw [uIoc_of_le hab.le] at hφI
    exact hpt φ ⟨hφI.1, lt_of_le_of_ne hφI.2 hφb⟩
  refine ⟨?_, ?_⟩
  · rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_add (hD.intervalIntegrable _ _) (hT.intervalIntegrable _ _),
      integral_eq_sub_of_hasDerivAt_of_le hab.le hG.continuousOn
        (fun φ hφ => hasDerivAt_G hcont hper hpos hU hKU hP hQ hab hC hφ) (hD.intervalIntegrable _ _)]
  · rw [intervalIntegrable_iff]
    refine (intervalIntegrable_iff.1 ((hD.add hT).intervalIntegrable a b)).congr ?_
    exact (ae_restrict_iff' measurableSet_uIoc).2 (hae.mono fun φ hφ hφI => (hφ hφI).symm)

include hper in
private theorem boundaryTerm_add_two_pi (φ s : ℝ) : boundaryTerm c r P Q (φ + 2 * π) s = boundaryTerm c r P Q φ s := by
  simp only [boundaryTerm, radialMapClamped, radialMap, hper φ, unitCircle_add_two_pi, unitCircleConj_add_two_pi]

include hcont hper hpos hU hKU hP hQ in

private theorem boundary_integral_eq (N : ℕ) (φs : Fin (N + 1) → ℝ) (hφ0 : φs 0 = 0)
    (hφN : φs (Fin.last N) = 2 * π) (hmono : StrictMono φs)
    (hC2 : ∀ i : Fin N, ContDiffOn ℝ 2 r (Icc (φs i.castSucc) (φs i.succ))) :
    (∫ φ in (0 : ℝ)..(2 * π), boundaryIntegrand c r P Q φ) =
      ∫ φ in (0 : ℝ)..(2 * π), ∫ s in (0 : ℝ)..1, greenIntegrand c r P Q φ s := by
  set aN : ℕ → ℝ := fun k => if h : k < N + 1 then φs ⟨k, h⟩ else 2 * π with haN
  have haN0 : aN 0 = 0 := by
    have h0 : 0 < N + 1 := Nat.succ_pos N
    have : aN 0 = φs ⟨0, h0⟩ := by simp only [haN, dite_eq_left h0]
    rw [this, show (⟨0, h0⟩ : Fin (N + 1)) = 0 from rfl, hφ0]
  have haNN : aN N = 2 * π := by
    have hN : N < N + 1 := Nat.lt_succ_self N
    have : aN N = φs ⟨N, hN⟩ := by simp only [haN, dite_eq_left hN]
    rw [this, show (⟨N, hN⟩ : Fin (N + 1)) = Fin.last N from rfl, hφN]
  have hk1 : ∀ k (hk : k < N), aN k = φs (⟨k, hk⟩ : Fin N).castSucc := by
    intro k hk
    have h : k < N + 1 := by omega
    simp only [haN, dite_eq_left h]; rfl
  have hk2 : ∀ k (hk : k < N), aN (k + 1) = φs (⟨k, hk⟩ : Fin N).succ := by
    intro k hk
    have h : k + 1 < N + 1 := by omega
    simp only [haN, dite_eq_left h]; rfl
  have hlt : ∀ k, k < N → aN k < aN (k + 1) := by
    intro k hk; rw [hk1 k hk, hk2 k hk]; exact hmono Fin.castSucc_lt_succ
  have hCk : ∀ k, k < N → ContDiffOn ℝ 2 r (Icc (aN k) (aN (k + 1))) := by
    intro k hk; rw [hk1 k hk, hk2 k hk]; exact hC2 _
  have harc := fun k (hk : k < N) =>
    arc_integral hcont hper hpos hU hKU hP hQ (c := c) (hlt k hk) (hCk k hk)
  have hT : Continuous fun φ => ∫ s in (0 : ℝ)..1, greenIntegrand c r P Q φ s :=
    continuous_param_integral (continuous_greenIntegrand hcont hper hpos hU hKU hP hQ)
  have hper' : (∫ s in (0 : ℝ)..1, boundaryTerm c r P Q (2 * π) s) = ∫ s in (0 : ℝ)..1, boundaryTerm c r P Q 0 s := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    have := boundaryTerm_add_two_pi hper (c := c) (P := P) (Q := Q) 0 s
    rwa [zero_add] at this
  have htel : ∑ k ∈ Finset.range N, ((∫ s in (0 : ℝ)..1, boundaryTerm c r P Q (aN (k + 1)) s) -
      ∫ s in (0 : ℝ)..1, boundaryTerm c r P Q (aN k) s) =
      (∫ s in (0 : ℝ)..1, boundaryTerm c r P Q (aN N) s) - ∫ s in (0 : ℝ)..1, boundaryTerm c r P Q (aN 0) s :=
    Finset.sum_range_sub (fun k => ∫ s in (0 : ℝ)..1, boundaryTerm c r P Q (aN k) s) N
  have key : (∫ φ in aN 0..aN N, boundaryIntegrand c r P Q φ) =
      ∫ φ in aN 0..aN N, ∫ s in (0 : ℝ)..1, greenIntegrand c r P Q φ s := by
    rw [← sum_integral_adjacent_intervals (a := aN) (n := N) fun k hk => (harc k hk).2,
      ← sum_integral_adjacent_intervals (a := aN) (n := N) fun k hk => hT.intervalIntegrable _ _,
      Finset.sum_congr rfl fun k hk => (harc k (Finset.mem_range.1 hk)).1, Finset.sum_add_distrib,
      htel, haNN, haN0, hper', sub_self, zero_add]
  rw [haN0, haNN] at key
  exact key

end Arcs

section Area

variable {c : ℂ} {r : ℝ → ℝ} {P Q : ℂ → ℂ} {U : Set ℂ}
  (hcont : Continuous r) (hper : Function.Periodic r (2 * π)) (hpos : ∀ φ, 0 < r φ)
  (hU : IsOpen U) (hKU : ∀ z : ℂ, ‖z - c‖ ≤ r (arg (z - c)) → z ∈ U)
  (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)

private theorem unitCircle_periodic : Function.Periodic unitCircle (2 * π) := unitCircle_add_two_pi

include hcont in
private theorem continuous_radialMap2 : Continuous fun p : ℝ × ℝ => radialMap c r p.1 p.2 := by
  unfold radialMap
  exact continuous_const.add (((continuous_ofReal.comp continuous_snd).mul
    (continuous_ofReal.comp (hcont.comp continuous_fst))).mul (continuous_unitCircle.comp continuous_fst))

include hcont hper hpos in

private theorem isCompact_K : IsCompact {z : ℂ | ‖z - c‖ ≤ r (arg (z - c))} := by
  have hK : {z : ℂ | ‖z - c‖ ≤ r (arg (z - c))} =
      (fun p : ℝ × ℝ => radialMap c r p.1 p.2) '' (Icc 0 (2 * π) ×ˢ Icc (0 : ℝ) 1) := by
    ext z
    simp only [mem_ofPred_eq, mem_image, mem_prod, mem_Icc, Prod.exists]
    constructor
    · intro hz
      by_cases hzc : z = c
      · exact ⟨0, 0, ⟨⟨le_rfl, by positivity⟩, le_rfl, zero_le_one⟩, by simp [radialMap, hzc]⟩
      have hw : z - c ≠ 0 := sub_ne_zero.2 hzc
      have hρ : 0 < ‖z - c‖ := norm_pos_iff.2 hw
      set θ := arg (z - c) with hθ
      have hrθ : 0 < r θ := hpos θ
      set φ := toIcoMod Real.two_pi_pos 0 θ with hφ
      have hφmem : φ ∈ Ico (0 : ℝ) (0 + 2 * π) := toIcoMod_mem_Ico _ _ _
      refine ⟨φ, ‖z - c‖ / r θ, ⟨⟨hφmem.1, by linarith [hφmem.2]⟩, div_nonneg hρ.le hrθ.le,
        (div_le_one hrθ).2 hz⟩, ?_⟩
      have hrφ : r φ = r θ := by rw [hφ, toIcoMod]; exact hper.sub_zsmul_eq _
      have huφ : unitCircle φ = unitCircle θ := by rw [hφ, toIcoMod]; exact unitCircle_periodic.sub_zsmul_eq _
      simp only [radialMap, hrφ, huφ]
      have h1 : ((‖z - c‖ / r θ : ℝ) : ℂ) * (r θ : ℂ) = (‖z - c‖ : ℂ) := by
        rw [← ofReal_mul, div_mul_cancel₀ _ hrθ.ne']
      rw [h1, unitCircle, hθ, norm_mul_exp_arg_mul_I, add_sub_cancel]
    · rintro ⟨φ, s, ⟨-, hs0, hs1⟩, rfl⟩
      exact mem_K_radialMap hper hpos φ ⟨hs0, hs1⟩
  rw [hK]
  exact (isCompact_Icc.prod isCompact_Icc).image (continuous_radialMap2 hcont)

include hcont hper in
private theorem r_bounded : ∃ R, ∀ φ, r φ ≤ R := by
  obtain ⟨φ₀, -, hφ₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by positivity :
    (0 : ℝ) ≤ 2 * π)) hcont.continuousOn
  refine ⟨r φ₀, fun φ => ?_⟩
  have hmem : toIcoMod Real.two_pi_pos 0 φ ∈ Icc (0 : ℝ) (2 * π) := by
    have := toIcoMod_mem_Ico Real.two_pi_pos 0 φ
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  have : r φ = r (toIcoMod Real.two_pi_pos 0 φ) := by
    rw [toIcoMod]; exact (hper.sub_zsmul_eq _).symm
  rw [this]
  exact hφ₀ hmem

private theorem measurable_greenKernel : Measurable (greenKernel P Q) := by
  unfold greenKernel
  exact (((measurable_fderiv_apply_const ℝ P (1 : ℂ)).add
    ((measurable_fderiv_apply_const ℝ P I).const_mul I)).div_const 2).sub
    (((measurable_fderiv_apply_const ℝ Q (1 : ℂ)).sub
      ((measurable_fderiv_apply_const ℝ Q I).const_mul I)).div_const 2)

include hU hP hQ in
private theorem continuousOn_greenKernel : ContinuousOn (greenKernel P Q) U := by
  have hP' := hP.continuousOn_fderiv_of_isOpen hU le_rfl
  have hQ' := hQ.continuousOn_fderiv_of_isOpen hU le_rfl
  unfold greenKernel
  exact (((hP'.clm_apply continuousOn_const).add
    (continuousOn_const.mul (hP'.clm_apply continuousOn_const))).div_const 2).sub
    (((hQ'.clm_apply continuousOn_const).sub
      (continuousOn_const.mul (hQ'.clm_apply continuousOn_const))).div_const 2)

private noncomputable def diskIntegrand (c : ℂ) (r : ℝ → ℝ) (P Q : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  if p.1 ≤ r p.2 then (p.1 : ℂ) * greenKernel P Q (c + (p.1 : ℂ) * unitCircle p.2) else 0

private noncomputable def radialIntegral (c : ℂ) (r : ℝ → ℝ) (P Q : ℂ → ℂ) (φ : ℝ) : ℂ :=
  (r φ : ℂ) * ∫ s in (0 : ℝ)..1, ((r φ * s : ℝ) : ℂ) * greenKernel P Q (c + ((r φ * s : ℝ) : ℂ) * unitCircle φ)

include hpos in
private theorem inner_integral (φ : ℝ) : ∫ ρ in Ioi (0 : ℝ), diskIntegrand c r P Q (ρ, φ) = radialIntegral c r P Q φ := by
  have h1 : (fun ρ : ℝ => diskIntegrand c r P Q (ρ, φ)) =
      (Iic (r φ)).indicator fun ρ : ℝ => (ρ : ℂ) * greenKernel P Q (c + (ρ : ℂ) * unitCircle φ) := by
    ext ρ; simp only [diskIntegrand, indicator_apply, mem_Iic]
  rw [h1, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le (hpos φ).le]
  have hsub := smul_integral_comp_mul_left
    (f := fun ρ : ℝ => (ρ : ℂ) * greenKernel P Q (c + (ρ : ℂ) * unitCircle φ)) (a := 0) (b := 1) (r φ)
  rw [mul_zero, mul_one] at hsub
  rw [← hsub, radialIntegral, real_smul]

include hper in
private theorem radialIntegral_add_two_pi (φ : ℝ) : radialIntegral c r P Q (φ + 2 * π) = radialIntegral c r P Q φ := by
  simp only [radialIntegral, hper φ, unitCircle_add_two_pi]

private theorem greenIntegrand_integral_eq (φ : ℝ) :
    (∫ s in (0 : ℝ)..1, greenIntegrand c r P Q φ s) = 2 * I * radialIntegral c r P Q φ := by
  rw [radialIntegral, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  simp only [greenIntegrand, radialMapClamped, radialMap, clampUnit_of_mem hs]
  have : c + ((r φ * s : ℝ) : ℂ) * unitCircle φ = c + (s : ℂ) * (r φ : ℂ) * unitCircle φ := by push_cast; ring
  rw [this]
  push_cast
  ring

include hcont hper hpos hU hKU hP hQ in

private theorem area_integral_eq :
    (∫ z in {z : ℂ | ‖z - c‖ ≤ r (arg (z - c))}, greenKernel P Q z) = ∫ φ in (0 : ℝ)..(2 * π), radialIntegral c r P Q φ := by
  set K := {z : ℂ | ‖z - c‖ ≤ r (arg (z - c))} with hKdef
  have hKc : IsCompact K := isCompact_K hcont hper hpos
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hKU' : K ⊆ U := fun z hz => hKU z hz
  obtain ⟨Mg, hMg⟩ := hKc.exists_bound_of_continuousOn ((continuousOn_greenKernel hU hP hQ).mono hKU')
  obtain ⟨R, hR⟩ := r_bounded hcont hper
  have hR0 : 0 ≤ R := (hpos 0).le.trans (hR 0)
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg c (by
    simp only [hKdef, mem_ofPred_eq, sub_self, norm_zero, arg_zero]; exact (hpos 0).le))

  have h12 : (∫ z in K, greenKernel P Q z) = ∫ w, K.indicator (greenKernel P Q) (c + w) := by
    rw [← MeasureTheory.integral_indicator hKm]
    exact (integral_add_left_eq_self (μ := (volume : Measure ℂ)) (K.indicator (greenKernel P Q)) c).symm

  have h3 := (Complex.integral_comp_polarCoord_symm fun w => K.indicator (greenKernel P Q) (c + w)).symm

  have htarget : (polarCoord.target : Set (ℝ × ℝ)) = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  have h4 : (∫ p in polarCoord.target, p.1 • K.indicator (greenKernel P Q) (c + Complex.polarCoord.symm p)) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, diskIntegrand c r P Q p := by
    rw [htarget]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    have hp1 : 0 < p.1 := hp.1
    have hsymm : Complex.polarCoord.symm p = (p.1 : ℂ) * unitCircle p.2 := by
      rw [Complex.polarCoord_symm_apply, unitCircle, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    have hmem : (c + (p.1 : ℂ) * unitCircle p.2 ∈ K) ↔ p.1 ≤ r p.2 := by
      simp only [hKdef, mem_ofPred_eq, add_sub_cancel_left, norm_mul, norm_unitCircle, mul_one,
        Complex.norm_of_nonneg hp1.le, periodic_apply_arg hper hp1]
    rw [hsymm]
    simp only [diskIntegrand, indicator_apply, hmem]
    split_ifs <;> simp [real_smul]

  have hmeasF : Measurable (diskIntegrand c r P Q) := by
    unfold diskIntegrand
    refine Measurable.ite (measurableSet_le measurable_fst (hcont.measurable.comp measurable_snd))
      ?_ measurable_const
    exact (measurable_ofReal.comp measurable_fst).mul (measurable_greenKernel.comp (measurable_const.add
      ((measurable_ofReal.comp measurable_fst).mul (continuous_unitCircle.measurable.comp measurable_snd))))
  have hbound : ∀ p : ℝ × ℝ, 0 < p.1 → ‖diskIntegrand c r P Q p‖ ≤ R * Mg := by
    intro p hp1
    unfold diskIntegrand
    split_ifs with h
    · have hzK : c + (p.1 : ℂ) * unitCircle p.2 ∈ K := by
        simp only [hKdef, mem_ofPred_eq, add_sub_cancel_left, norm_mul, norm_unitCircle, mul_one,
          Complex.norm_of_nonneg hp1.le, periodic_apply_arg hper hp1]
        exact h
      rw [norm_mul, Complex.norm_of_nonneg hp1.le]
      exact mul_le_mul (h.trans (hR _)) (hMg _ hzK) (norm_nonneg _) hR0
    · rw [norm_zero]; positivity
  have hint : IntegrableOn (fun z : ℝ × ℝ => diskIntegrand c r P Q z.swap) (Ioo (-π) π ×ˢ Ioi (0 : ℝ))
      ((volume : Measure ℝ).prod volume) := by
    rw [← Ioc_union_Ioi_eq_Ioi hR0, Set.prod_union]
    refine IntegrableOn.union ?_ ?_
    · refine Measure.integrableOn_of_bounded (M := R * Mg) ?_
        (hmeasF.comp measurable_swap).aestronglyMeasurable ?_
      · rw [Measure.prod_prod]
        exact (ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioc_lt_top).ne
      · refine (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioc)).2
          (Filter.Eventually.of_forall fun z hz => ?_)
        exact hbound z.swap hz.2.1
    · refine integrableOn_zero.congr_fun (fun z hz => ?_) (measurableSet_Ioo.prod measurableSet_Ioi)
      have hz2 : R < z.2 := hz.2
      simp only [diskIntegrand, Prod.swap]
      rw [ite_eq_right (not_le.2 ((hR _).trans_lt hz2))]
  have h5 : (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, diskIntegrand c r P Q p) =
      ∫ φ in Ioo (-π) π, ∫ ρ in Ioi (0 : ℝ), diskIntegrand c r P Q (ρ, φ) := by
    rw [Measure.volume_eq_prod, ← setIntegral_prod_swap, setIntegral_prod _ hint]
    rfl

  have h6 : (∫ φ in Ioo (-π) π, ∫ ρ in Ioi (0 : ℝ), diskIntegrand c r P Q (ρ, φ)) =
      ∫ φ in (0 : ℝ)..(2 * π), radialIntegral c r P Q φ := by
    simp_rw [inner_integral hpos]
    rw [setIntegral_congr_set (Ioo_ae_eq_Ioc (a := -π) (b := π)),
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
    have hV : Function.Periodic (radialIntegral c r P Q) (2 * π) := radialIntegral_add_two_pi hper
    have := hV.intervalIntegral_add_eq (-π) 0
    rw [zero_add, show -π + 2 * π = π by ring] at this
    exact this
  rw [h12, h3, h4, h5, h6]

end Area

end RadialGreen


open RadialGreen Complex MeasureTheory Set Filter intervalIntegral in
theorem Complex.integral_radial_loop_eq_two_mul_I_mul_setIntegral
    (c : ℂ) (r : ℝ → ℝ) (hcont : Continuous r) (hper : Function.Periodic r (2 * Real.pi))
    (hpos : ∀ φ, 0 < r φ)
    (N : ℕ) (φs : Fin (N + 1) → ℝ) (hφ0 : φs 0 = 0) (hφN : φs (Fin.last N) = 2 * Real.pi)
    (hmono : StrictMono φs)
    (hC2 : ∀ i : Fin N, ContDiffOn ℝ 2 r (Set.Icc (φs i.castSucc) (φs i.succ)))
    (P Q : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hKU : ∀ z : ℂ, ‖z - c‖ ≤ r (arg (z - c)) → z ∈ U)
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (P (c + r φ * exp (φ * I)) * ((((deriv r φ : ℝ) : ℂ) + r φ * I) * exp (φ * I)) +
          Q (c + r φ * exp (φ * I)) *
            (starRingEnd ℂ) ((((deriv r φ : ℝ) : ℂ) + r φ * I) * exp (φ * I))) =
      2 * I * ∫ z in {z : ℂ | ‖z - c‖ ≤ r (arg (z - c))},
        ((fderiv ℝ P z 1 + I * fderiv ℝ P z I) / 2 - (fderiv ℝ Q z 1 - I * fderiv ℝ Q z I) / 2) := by
  have h1 := boundary_integral_eq hcont hper hpos hU hKU hP hQ (c := c) N φs hφ0 hφN hmono hC2
  have h2 := area_integral_eq hcont hper hpos hU hKU hP hQ (c := c)
  change (∫ φ in (0 : ℝ)..(2 * Real.pi), boundaryIntegrand c r P Q φ) =
    2 * I * ∫ z in _, greenKernel P Q z
  rw [h1, h2, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun φ _ =>
    greenIntegrand_integral_eq (c := c) (r := r) (P := P) (Q := Q) φ

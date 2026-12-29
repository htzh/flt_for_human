/-
  The square mass of the Hecke coefficients of a weight-one eigenform.

  For a normalised weight-one cusp form `f` of level `Γ₁(N)` with Nebentypus `ε` that is an
  eigenform for every Hecke operator `T_p` with `p ∤ N`, the squares of its prime
  coefficients are summable with a logarithmic bound: there is `C` with

    `∑_{p ∤ N} ‖a_p‖² p^{-s} ≤ log (1 / (s - 1)) + C`   for every `1 < s < 2`.

  This is the analytic input to the coefficient ring and to the upper-density bounds of
  the Deligne–Serre argument.  The proof is the direct classical one: the q-coefficient
  square-mass bound comes from Parseval and the cusp-form height bound, followed by the
  finite local Rankin–Selberg product and the good-prime Hecke recurrence.  It does not
  pass through primitive forms, adelic realizations, or the Langlands–Tunnell factorization
  bound.

  spec-pin: Theorems/Thm_DeligneSerre_exists_tsum_norm_qCoeff_sq_mul_rpow_le_log_of_weightOne_hecke_eigen.lean
  spec-pin: P2M/Sol/S_DeligneSerre_exists_tsum_norm_qCoeff_sq_mul_rpow_le_log_of_weightOne_hecke_eigen.lean
-/
module

public import Mathlib.NumberTheory.ModularForms.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.ZetaValues
public import FLTForHuman.ModularForms.QCoeff

@[expose] public section
set_option autoImplicit false
noncomputable section
open Complex Function Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open CongruenceSubgroup
open scoped BigOperators Real MatrixGroups ModularForm Manifold Topology

namespace DirectQCoeff

section Part1
variable {N : ℕ} [NeZero N] (f : CuspForm (Gamma1 N) 1)

omit [NeZero N] in
lemma one_mem_strictPeriods_Gamma1 : (1 : ℝ) ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [CongruenceSubgroup.strictPeriods_Gamma1]
  simp

omit [NeZero N] in
lemma qCoeff_zero_cusp : ModularFormClass.qCoeff f 0 = 0 := by
  rw [ModularFormClass.qCoeff]
  apply CuspFormClass.qExpansion_coeff_zero
  · norm_num
  · exact one_mem_strictPeriods_Gamma1

lemma parseval_line_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, 0 < y →
      Summable (fun n : ℕ => ‖ModularFormClass.qCoeff f n‖ ^ 2 *
        Real.exp (-(4 * Real.pi * n * y))) ∧
      ∑' n : ℕ, ‖ModularFormClass.qCoeff f n‖ ^ 2 * Real.exp (-(4 * Real.pi * n * y)) ≤
        B ^ 2 / y := by
  obtain ⟨B, hB⟩ := CuspFormClass.exists_bound (f := f)
  refine ⟨|B|, abs_nonneg B, fun y hy => ?_⟩
  have hC : ∀ τ : UpperHalfPlane, ‖f τ‖ ^ 2 * τ.im ≤ B ^ 2 := by
    intro τ
    have hsq := pow_le_pow_left₀ (norm_nonneg (f τ)) (hB τ) 2
    have him : (τ.im ^ (((1 : ℤ) : ℝ) / 2)) ^ 2 = τ.im := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul τ.im_pos.le]
      norm_num
    have hsq' : ‖f τ‖ ^ 2 ≤ B ^ 2 / τ.im := by
      calc ‖f τ‖ ^ 2 ≤ (B / τ.im ^ (((1 : ℤ) : ℝ) / 2)) ^ 2 := hsq
        _ = B ^ 2 / τ.im := by rw [div_pow, him]
        _ = B ^ 2 / τ.im := rfl
    exact (le_div_iff₀ τ.im_pos).mp hsq'
  have hBle : B ^ 2 ≤ |B| ^ 2 := by rw [sq_abs]
  have hC' : ∀ τ : UpperHalfPlane, ‖f τ‖ ^ 2 * τ.im ≤ |B| ^ 2 :=
    fun τ => (hC τ).trans hBle
  have hper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) (1 : ℝ) :=
    SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_Gamma1
  have hhol := ModularFormClass.holo f
  have hbdd : UpperHalfPlane.IsBoundedAtImInfty (f : ℍ → ℂ) := ModularFormClass.bdd_at_infty f
  have hP := UpperHalfPlane.hasSum_norm_sq_qExpansion_coeff_mul_exp (f := (f : ℍ → ℂ))
    (h := 1) one_pos hper hhol hbdd hy
  have hint_le : ∫ x in (0 : ℝ)..1, ‖f ⟨x + y * UpperHalfPlane.I, by simpa using hy⟩‖ ^ 2 ≤
      |B| ^ 2 / y := by
    have hcont : Continuous (fun x : ℝ =>
        ‖f ⟨x + y * UpperHalfPlane.I, by simpa using hy⟩‖ ^ 2) := by fun_prop
    have hInt : IntervalIntegrable (fun x : ℝ =>
        ‖f ⟨x + y * UpperHalfPlane.I, by simpa using hy⟩‖ ^ 2) volume 0 1 :=
      hcont.intervalIntegrable 0 1
    calc ∫ x in (0 : ℝ)..1, ‖f ⟨x + y * UpperHalfPlane.I, by simpa using hy⟩‖ ^ 2
        ≤ ∫ _x in (0 : ℝ)..1, |B| ^ 2 / y := by
          refine intervalIntegral.integral_mono_on one_pos.le hInt intervalIntegrable_const ?_
          intro x _
          have h1 := hC' ⟨x + y * UpperHalfPlane.I, by simpa using hy⟩
          have him : (⟨x + y * UpperHalfPlane.I, by simpa using hy⟩ : UpperHalfPlane).im = y := by
            simp [UpperHalfPlane.I]
          rw [him] at h1
          exact (le_div_iff₀ hy).mpr h1
      _ = |B| ^ 2 / y := by simp
  have hP' : HasSum (fun n : ℕ => ‖ModularFormClass.qCoeff f n‖ ^ 2 *
      Real.exp (-(4 * Real.pi * n * y)))
      (∫ x in (0 : ℝ)..1, ‖f ⟨x + y * UpperHalfPlane.I, by simpa using hy⟩‖ ^ 2) := by
    simpa [ModularFormClass.qCoeff, one_div, sub_zero] using hP
  refine ⟨hP'.summable, ?_⟩
  rw [hP'.tsum_eq]
  exact hint_le

omit [NeZero N] in
lemma exp_tail_bound {B : ℝ}
    (hparse' : ∀ y : ℝ, 0 < y →
      Summable (fun n : ℕ => ‖ModularFormClass.qCoeff f n‖ ^ 2 *
        Real.exp (-(4 * Real.pi * n * y))) ∧
      ∑' n : ℕ, ‖ModularFormClass.qCoeff f n‖ ^ 2 * Real.exp (-(4 * Real.pi * n * y)) ≤
        B ^ 2 / y)
    (y : ℝ) (hy : 1 ≤ y) :
    ∑' n : ℕ, ‖ModularFormClass.qCoeff f n‖ ^ 2 * Real.exp (-(4 * Real.pi * n * y)) ≤
      B ^ 2 * Real.exp (-(4 * Real.pi * (y - 1))) := by
  have hypos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hLsum : Summable (fun n : ℕ => ‖ModularFormClass.qCoeff f n‖ ^ 2 *
      Real.exp (-(4 * Real.pi * n * y))) := (hparse' y hypos).1
  have hRsum : Summable (fun n : ℕ => Real.exp (-(4 * Real.pi * (y - 1))) *
      (‖ModularFormClass.qCoeff f n‖ ^ 2 *
        Real.exp (-(4 * Real.pi * n * (1 : ℝ))))) :=
    ((hparse' 1 zero_lt_one).1).mul_left _
  have hle : ∀ n : ℕ, ‖ModularFormClass.qCoeff f n‖ ^ 2 * Real.exp (-(4 * Real.pi * n * y)) ≤
      Real.exp (-(4 * Real.pi * (y - 1))) *
        (‖ModularFormClass.qCoeff f n‖ ^ 2 *
          Real.exp (-(4 * Real.pi * n * (1 : ℝ)))) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 := qCoeff_zero_cusp (f := f)
      simp [h0]
    · have h1 : Real.exp (-(4 * Real.pi * n * y)) =
          Real.exp (-(4 * Real.pi * n * (1 : ℝ))) *
            Real.exp (-(4 * Real.pi * (n : ℝ) * (y - 1))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h2 : Real.exp (-(4 * Real.pi * (n : ℝ) * (y - 1))) ≤
          Real.exp (-(4 * Real.pi * (y - 1))) := by
        apply Real.exp_le_exp.mpr
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hmul : (y - 1) ≤ (n : ℝ) * (y - 1) := by nlinarith [sub_nonneg.mpr hy]
        nlinarith [Real.pi_pos]
      calc ‖ModularFormClass.qCoeff f n‖ ^ 2 * Real.exp (-(4 * Real.pi * n * y))
          = ‖ModularFormClass.qCoeff f n‖ ^ 2 *
              (Real.exp (-(4 * Real.pi * n * (1 : ℝ))) *
                Real.exp (-(4 * Real.pi * (n : ℝ) * (y - 1)))) := by rw [h1]
        _ ≤ ‖ModularFormClass.qCoeff f n‖ ^ 2 *
              (Real.exp (-(4 * Real.pi * n * (1 : ℝ))) *
                Real.exp (-(4 * Real.pi * (y - 1)))) := by
              gcongr
        _ = Real.exp (-(4 * Real.pi * (y - 1))) *
              (‖ModularFormClass.qCoeff f n‖ ^ 2 *
                Real.exp (-(4 * Real.pi * n * (1 : ℝ)))) := by ring
  calc ∑' n : ℕ, ‖ModularFormClass.qCoeff f n‖ ^ 2 * Real.exp (-(4 * Real.pi * n * y))
      ≤ ∑' n : ℕ, Real.exp (-(4 * Real.pi * (y - 1))) *
          (‖ModularFormClass.qCoeff f n‖ ^ 2 *
            Real.exp (-(4 * Real.pi * n * (1 : ℝ)))) :=
        hLsum.tsum_le_tsum hle hRsum
    _ = Real.exp (-(4 * Real.pi * (y - 1))) *
          ∑' n : ℕ, ‖ModularFormClass.qCoeff f n‖ ^ 2 *
            Real.exp (-(4 * Real.pi * n * (1 : ℝ))) := by rw [tsum_mul_left]
    _ ≤ Real.exp (-(4 * Real.pi * (y - 1))) * (B ^ 2 / 1) := by
        gcongr
        exact (hparse' 1 zero_lt_one).2
    _ = B ^ 2 * Real.exp (-(4 * Real.pi * (y - 1))) := by ring

omit [NeZero N] in
lemma gamma_continuousOn_Icc : ContinuousOn Real.Gamma (Set.Icc (1 : ℝ) 2) := by
  have hdiff : DifferentiableOn ℝ Real.Gamma (Set.Icc (1 : ℝ) 2) := by
    intro s hs
    refine (Real.differentiableAt_Gamma ?_).differentiableWithinAt
    intro m
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  exact hdiff.continuousOn

omit [NeZero N] in
lemma gamma_bounds_Icc :
    ∃ m M : ℝ, 0 < m ∧ ∀ s ∈ Set.Icc (1 : ℝ) 2, m ≤ Real.Gamma s ∧ Real.Gamma s ≤ M := by
  have hne : (Set.Icc (1 : ℝ) 2).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn hne gamma_continuousOn_Icc
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn hne gamma_continuousOn_Icc
  refine ⟨Real.Gamma x, Real.Gamma y, Real.Gamma_pos_of_pos (lt_of_lt_of_le zero_lt_one hx.1), ?_⟩
  intro s hs
  exact ⟨hmin hs, hmax hs⟩

omit [NeZero N] in
lemma integral_rpow_mul_exp_neg_mul_Ioi_nat {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 0 < n) :
    ∫ y in Set.Ioi 0, y ^ (s - 1) * Real.exp (-(4 * Real.pi * (n : ℝ) * y)) =
      (1 / (4 * Real.pi * (n : ℝ))) ^ s * Real.Gamma s := by
  have hr : 0 < 4 * Real.pi * (n : ℝ) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := s) (r := 4 * Real.pi * (n : ℝ)) hs hr
  simpa [mul_assoc] using h

omit [NeZero N] in
lemma integrableOn_rpow_mul_exp_neg_mul_Ioi_nat {s : ℝ} (hs : 0 < s)
    {n : ℕ} (hn : 0 < n) :
    IntegrableOn (fun y : ℝ => y ^ (s - 1) * Real.exp (-(4 * Real.pi * (n : ℝ) * y)))
      (Set.Ioi 0) := by
  have hr : 0 < 4 * Real.pi * (n : ℝ) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := s - 1)
    (b := 4 * Real.pi * (n : ℝ)) (by linarith) one_pos hr
  simpa [Real.rpow_one, mul_assoc] using h

omit [NeZero N] in
lemma integrableOn_rpow_sub_two_exp_neg {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun y : ℝ => y ^ (s - 2) * Real.exp (-y)) (Set.Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := s - 1) (by linarith : 0 < s - 1)
  refine (integrableOn_congr_fun
    (f := fun y : ℝ => Real.exp (-y) * y ^ ((s - 1) - 1))
    (g := fun y : ℝ => y ^ (s - 2) * Real.exp (-y)) ?_ measurableSet_Ioi).mp h
  intro y _
  dsimp only
  rw [show (s - 1) - 1 = s - 2 by ring]
  exact mul_comm _ _

omit [NeZero N] in
lemma integrableOn_mul_exp_neg : IntegrableOn (fun y : ℝ => y * Real.exp (-y)) (Set.Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (2 : ℝ)) (by norm_num)
  refine (integrableOn_congr_fun
    (f := fun y : ℝ => Real.exp (-y) * y ^ ((2 : ℝ) - 1))
    (g := fun y : ℝ => y * Real.exp (-y)) ?_ measurableSet_Ioi).mp h
  intro y _
  norm_num [mul_comm]

omit [NeZero N] in
lemma integral_rpow_sub_two_exp_neg {s : ℝ} (hs : 1 < s) :
    ∫ y in Set.Ioi 0, y ^ (s - 2) * Real.exp (-y) = Real.Gamma (s - 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := s - 1) (r := 1) (by linarith) one_pos
  rw [show (s - 1) - 1 = s - 2 by ring] at h
  simpa using h

omit [NeZero N] in
lemma integral_mul_exp_neg :
    ∫ y in Set.Ioi 0, y * Real.exp (-y) = 1 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1) (by norm_num) one_pos
  have h2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  norm_num [h2] at h
  simpa using h

omit [NeZero N] in
lemma parseval_rpow_le_dom {B : ℝ}
    (hparse : ∀ y : ℝ, 0 < y →
      Summable (fun n : ℕ => ‖ModularFormClass.qCoeff f n‖ ^ 2 *
        Real.exp (-(4 * Real.pi * n * y))) ∧
      ∑' n : ℕ, ‖ModularFormClass.qCoeff f n‖ ^ 2 * Real.exp (-(4 * Real.pi * n * y)) ≤
        B ^ 2 / y)
    {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) {y : ℝ} (hy : 0 < y) :
    y ^ (s - 1) * (∑' n : ℕ, ‖ModularFormClass.qCoeff f n‖ ^ 2 *
        Real.exp (-(4 * Real.pi * n * y))) ≤
      B ^ 2 * (Real.exp 1 * y ^ (s - 2) * Real.exp (-y) +
        Real.exp (4 * Real.pi) * y * Real.exp (-y)) := by
  by_cases hy1 : y ≤ 1
  · have hF := (hparse y hy).2
    have hnonneg : 0 ≤ y ^ (s - 1) := Real.rpow_nonneg hy.le _
    have hmul : y ^ (s - 1) * (∑' n : ℕ, ‖ModularFormClass.qCoeff f n‖ ^ 2 *
        Real.exp (-(4 * Real.pi * n * y))) ≤ y ^ (s - 1) * (B ^ 2 / y) :=
      mul_le_mul_of_nonneg_left hF hnonneg
    have hyinv : y ^ (-1 : ℝ) = y⁻¹ := by
      rw [Real.rpow_neg hy.le (1 : ℝ), Real.rpow_one]
    have hEq : y ^ (s - 1) * (B ^ 2 / y) = B ^ 2 * y ^ (s - 2) := by
      calc y ^ (s - 1) * (B ^ 2 / y)
          = B ^ 2 * (y ^ (s - 1) * y ^ (-1 : ℝ)) := by
              rw [div_eq_mul_inv, ← hyinv]
              ring
        _ = B ^ 2 * y ^ (s - 2) := by
              rw [← Real.rpow_add hy]
              rw [show s - 1 + (-1 : ℝ) = s - 2 by ring]
    have hpow_nn : 0 ≤ y ^ (s - 2) := Real.rpow_nonneg hy.le _
    have hprod : 1 ≤ Real.exp 1 * Real.exp (-y) := by
      have h0 : Real.exp 0 ≤ Real.exp (1 + -y : ℝ) := Real.exp_le_exp.mpr (by linarith)
      simpa [Real.exp_add, sub_eq_add_neg] using h0
    have hstep1 : y ^ (s - 2) ≤ Real.exp 1 * y ^ (s - 2) * Real.exp (-y) := by
      calc y ^ (s - 2) = 1 * y ^ (s - 2) := by rw [one_mul]
        _ ≤ (Real.exp 1 * Real.exp (-y)) * y ^ (s - 2) :=
            mul_le_mul_of_nonneg_right hprod hpow_nn
        _ = Real.exp 1 * y ^ (s - 2) * Real.exp (-y) := by ring
    have hterm1 : B ^ 2 * y ^ (s - 2) ≤ B ^ 2 * (Real.exp 1 * y ^ (s - 2) * Real.exp (-y)) := by
      gcongr
    have hterm2_nn : 0 ≤ B ^ 2 * (Real.exp (4 * Real.pi) * y * Real.exp (-y)) := by positivity
    calc y ^ (s - 1) * (∑' n : ℕ, ‖ModularFormClass.qCoeff f n‖ ^ 2 *
          Real.exp (-(4 * Real.pi * n * y)))
        ≤ B ^ 2 * y ^ (s - 2) := hmul.trans (le_of_eq hEq)
      _ ≤ B ^ 2 * (Real.exp 1 * y ^ (s - 2) * Real.exp (-y)) := hterm1
      _ ≤ B ^ 2 * (Real.exp 1 * y ^ (s - 2) * Real.exp (-y) +
            Real.exp (4 * Real.pi) * y * Real.exp (-y)) := by linarith
  · have hygt : 1 < y := lt_of_not_ge hy1
    have hF := exp_tail_bound (f := f) hparse y hygt.le
    have hnonneg : 0 ≤ y ^ (s - 1) := Real.rpow_nonneg hy.le _
    have hmul : y ^ (s - 1) * (∑' n : ℕ, ‖ModularFormClass.qCoeff f n‖ ^ 2 *
        Real.exp (-(4 * Real.pi * n * y))) ≤
        y ^ (s - 1) * (B ^ 2 * Real.exp (-(4 * Real.pi * (y - 1)))) :=
      mul_le_mul_of_nonneg_left hF hnonneg
    have hpow_le : y ^ (s - 1) ≤ y := by
      have h := Real.rpow_le_rpow_of_exponent_le hygt.le (show s - 1 ≤ 1 by linarith)
      simpa using h
    have h1 : y ^ (s - 1) * (B ^ 2 * Real.exp (-(4 * Real.pi * (y - 1)))) ≤
        y * (B ^ 2 * Real.exp (-(4 * Real.pi * (y - 1)))) := by
      have hnn : 0 ≤ B ^ 2 * Real.exp (-(4 * Real.pi * (y - 1))) := by positivity
      exact mul_le_mul_of_nonneg_right hpow_le hnn
    have hexp_tail : Real.exp (-(4 * Real.pi * (y - 1))) ≤
        Real.exp (4 * Real.pi) * Real.exp (-y) := by
      have hEq : Real.exp (-(4 * Real.pi * (y - 1))) =
          Real.exp (4 * Real.pi) * Real.exp (-(4 * Real.pi * y)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hEq]
      gcongr
      have h4 : (1 : ℝ) ≤ 4 * Real.pi := by nlinarith [Real.pi_gt_three]
      exact (one_mul y).symm.trans_le (mul_le_mul_of_nonneg_right h4 hy.le)
    have h2 : y * (B ^ 2 * Real.exp (-(4 * Real.pi * (y - 1)))) ≤
        B ^ 2 * (Real.exp (4 * Real.pi) * y * Real.exp (-y)) := by
      calc y * (B ^ 2 * Real.exp (-(4 * Real.pi * (y - 1))))
          ≤ y * (B ^ 2 * (Real.exp (4 * Real.pi) * Real.exp (-y))) := by
              have hnn : 0 ≤ y * B ^ 2 := by positivity
              calc y * (B ^ 2 * Real.exp (-(4 * Real.pi * (y - 1))))
                  = (y * B ^ 2) * Real.exp (-(4 * Real.pi * (y - 1))) := by ring
                _ ≤ (y * B ^ 2) * (Real.exp (4 * Real.pi) * Real.exp (-y)) :=
                    mul_le_mul_of_nonneg_left hexp_tail hnn
                _ = y * (B ^ 2 * (Real.exp (4 * Real.pi) * Real.exp (-y))) := by ring
        _ = B ^ 2 * (Real.exp (4 * Real.pi) * y * Real.exp (-y)) := by ring
    have hterm1_nn : 0 ≤ B ^ 2 * (Real.exp 1 * y ^ (s - 2) * Real.exp (-y)) := by positivity
    calc y ^ (s - 1) * (∑' n : ℕ, ‖ModularFormClass.qCoeff f n‖ ^ 2 *
          Real.exp (-(4 * Real.pi * n * y)))
        ≤ y * (B ^ 2 * Real.exp (-(4 * Real.pi * (y - 1)))) := hmul.trans h1
      _ ≤ B ^ 2 * (Real.exp (4 * Real.pi) * y * Real.exp (-y)) := h2
      _ ≤ B ^ 2 * (Real.exp 1 * y ^ (s - 2) * Real.exp (-y) +
            Real.exp (4 * Real.pi) * y * Real.exp (-y)) := by linarith

omit [NeZero N] in
lemma lintegral_parseval_eq_tsum {B : ℝ}
    (hparse : ∀ y : ℝ, 0 < y →
      Summable (fun n : ℕ => ‖ModularFormClass.qCoeff f n‖ ^ 2 *
        Real.exp (-(4 * Real.pi * n * y))) ∧
      ∑' n : ℕ, ‖ModularFormClass.qCoeff f n‖ ^ 2 * Real.exp (-(4 * Real.pi * n * y)) ≤
        B ^ 2 / y)
    {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) :
    ∫⁻ y in Set.Ioi 0, ENNReal.ofReal (y ^ (s - 1) *
      (∑' n : ℕ, ‖ModularFormClass.qCoeff f n‖ ^ 2 * Real.exp (-(4 * Real.pi * n * y)))) =
      ∑' n : ℕ, ENNReal.ofReal (Real.Gamma s * (4 * Real.pi) ^ (-s) *
        (‖ModularFormClass.qCoeff f n‖ ^ 2 * (n : ℝ) ^ (-s))) := by
  have hpoint : ∀ y ∈ Set.Ioi 0, ENNReal.ofReal (y ^ (s - 1) *
      (∑' n : ℕ, ‖ModularFormClass.qCoeff f n‖ ^ 2 * Real.exp (-(4 * Real.pi * n * y)))) =
      ∑' n : ℕ, ENNReal.ofReal (‖ModularFormClass.qCoeff f n‖ ^ 2 * y ^ (s - 1) *
        Real.exp (-(4 * Real.pi * n * y))) := by
    intro y hy
    have hypos : 0 < y := hy
    have hc : 0 ≤ y ^ (s - 1) := Real.rpow_nonneg hypos.le _
    have hsum : Summable (fun n : ℕ => ‖ModularFormClass.qCoeff f n‖ ^ 2 *
        Real.exp (-(4 * Real.pi * n * y))) := (hparse y hypos).1
    have hscaled : Summable (fun n : ℕ => y ^ (s - 1) *
        (‖ModularFormClass.qCoeff f n‖ ^ 2 * Real.exp (-(4 * Real.pi * n * y)))) :=
      hsum.mul_left _
    have hof := ENNReal.ofReal_tsum_of_nonneg
      (f := fun n : ℕ => y ^ (s - 1) *
        (‖ModularFormClass.qCoeff f n‖ ^ 2 * Real.exp (-(4 * Real.pi * n * y))))
      (fun n => mul_nonneg hc (by positivity)) hscaled
    rw [tsum_mul_left] at hof
    refine hof.trans ?_
    apply tsum_congr
    intro n
    congr 1
    ring
  have hmeas : ∀ n : ℕ, AEMeasurable
      (fun y : ℝ => ENNReal.ofReal (‖ModularFormClass.qCoeff f n‖ ^ 2 * y ^ (s - 1) *
        Real.exp (-(4 * Real.pi * n * y)))) (volume.restrict (Set.Ioi 0)) := by
    intro n
    have h1 : Continuous (fun y : ℝ => y ^ (s - 1)) :=
      Real.continuous_rpow_const (by linarith : 0 ≤ s - 1)
    have h2 : Continuous (fun y : ℝ => Real.exp (-(4 * Real.pi * n * y))) := by fun_prop
    have hcont : Continuous (fun y : ℝ => ‖ModularFormClass.qCoeff f n‖ ^ 2 * y ^ (s - 1) *
        Real.exp (-(4 * Real.pi * n * y))) :=
      (continuous_const.mul h1).mul h2
    exact ((ENNReal.measurable_ofReal.comp hcont.measurable).aemeasurable).mono_measure
      Measure.restrict_le_self
  rw [setLIntegral_congr_fun measurableSet_Ioi hpoint]
  rw [MeasureTheory.lintegral_tsum
    (f := fun n : ℕ => fun y : ℝ => ENNReal.ofReal (‖ModularFormClass.qCoeff f n‖ ^ 2 *
      y ^ (s - 1) * Real.exp (-(4 * Real.pi * n * y)))) hmeas]
  apply tsum_congr
  intro n
  by_cases hn0 : n = 0
  · subst n
    have hzero : (fun y : ℝ => ENNReal.ofReal (‖ModularFormClass.qCoeff f 0‖ ^ 2 *
        y ^ (s - 1) * Real.exp (-(4 * Real.pi * (0 : ℕ) * y)))) = 0 := by
      ext y
      simp [qCoeff_zero_cusp (f := f)]
    rw [hzero]
    rw [lintegral_zero_fun]
    simp [qCoeff_zero_cusp (f := f)]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hinv_nn : 0 ≤ (n : ℝ) ^ (-s) := Real.rpow_nonneg hnR.le _
    have hbase := (integrableOn_rpow_mul_exp_neg_mul_Ioi_nat (s := s) (by linarith) hnpos)
    have hInt : IntegrableOn (fun y : ℝ => ‖ModularFormClass.qCoeff f n‖ ^ 2 * y ^ (s - 1) *
        Real.exp (-(4 * Real.pi * (n : ℝ) * y))) (Set.Ioi 0) := by
      refine (integrableOn_congr_fun
        (f := fun y : ℝ => ‖ModularFormClass.qCoeff f n‖ ^ 2 *
          (y ^ (s - 1) * Real.exp (-(4 * Real.pi * (n : ℝ) * y))))
        (g := fun y : ℝ => ‖ModularFormClass.qCoeff f n‖ ^ 2 * y ^ (s - 1) *
          Real.exp (-(4 * Real.pi * (n : ℝ) * y))) ?_ measurableSet_Ioi).mp
        (hbase.const_mul (‖ModularFormClass.qCoeff f n‖ ^ 2))
      intro y _
      ring
    have hInt_eq : ∫ y in Set.Ioi 0, (‖ModularFormClass.qCoeff f n‖ ^ 2 * y ^ (s - 1) *
        Real.exp (-(4 * Real.pi * (n : ℝ) * y))) =
        Real.Gamma s * (4 * Real.pi) ^ (-s) *
          (‖ModularFormClass.qCoeff f n‖ ^ 2 * (n : ℝ) ^ (-s)) := by
      have h1 := integral_rpow_mul_exp_neg_mul_Ioi_nat (s := s) (by linarith) hnpos
      have hshape : (fun y : ℝ => ‖ModularFormClass.qCoeff f n‖ ^ 2 * y ^ (s - 1) *
          Real.exp (-(4 * Real.pi * (n : ℝ) * y))) =
          fun y : ℝ => ‖ModularFormClass.qCoeff f n‖ ^ 2 *
            (y ^ (s - 1) * Real.exp (-(4 * Real.pi * (n : ℝ) * y))) := by
        ext y; ring
      rw [hshape, MeasureTheory.integral_const_mul, h1]
      have h4 : (0 : ℝ) < 4 * Real.pi := by positivity
      have hx : (0 : ℝ) < 4 * Real.pi * (n : ℝ) := mul_pos h4 hnR
      have hpow : (1 / (4 * Real.pi * (n : ℝ))) ^ s * Real.Gamma s =
          Real.Gamma s * (4 * Real.pi) ^ (-s) * (n : ℝ) ^ (-s) := by
        rw [one_div, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le s,
          Real.mul_rpow h4.le hnR.le]
        ring
      rw [hpow]
      ring
    have hlin_eq : ∫⁻ y in Set.Ioi 0, ENNReal.ofReal (‖ModularFormClass.qCoeff f n‖ ^ 2 *
        y ^ (s - 1) * Real.exp (-(4 * Real.pi * n * y))) =
        ENNReal.ofReal (Real.Gamma s * (4 * Real.pi) ^ (-s) *
          (‖ModularFormClass.qCoeff f n‖ ^ 2 * (n : ℝ) ^ (-s))) := by
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)]
          (fun y : ℝ => ‖ModularFormClass.qCoeff f n‖ ^ 2 * y ^ (s - 1) *
            Real.exp (-(4 * Real.pi * (n : ℝ) * y))) := by
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with y hy
        have hypos : 0 < y := hy
        have h1 : 0 ≤ y ^ (s - 1) := Real.rpow_nonneg hypos.le _
        have h2 : 0 ≤ Real.exp (-(4 * Real.pi * (n : ℝ) * y)) := (Real.exp_pos _).le
        exact mul_nonneg (mul_nonneg (sq_nonneg _) h1) h2
      rw [← ofReal_integral_eq_lintegral_ofReal hInt hnn]
      rw [hInt_eq]
    exact hlin_eq

omit [NeZero N] in
lemma integral_dom_bound {B M : ℝ} (hM : 0 < M)
    (hGamma_le : ∀ s ∈ Set.Icc (1 : ℝ) 2, Real.Gamma s ≤ M)
    {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) :
    ∫ y in Set.Ioi 0, B ^ 2 * (Real.exp 1 * y ^ (s - 2) * Real.exp (-y) +
        Real.exp (4 * Real.pi) * y * Real.exp (-y)) ≤
      B ^ 2 * (Real.exp 1 * M + Real.exp (4 * Real.pi)) / (s - 1) := by
  have hs : 0 < s - 1 := by linarith
  have h1int := integrableOn_rpow_sub_two_exp_neg (s := s) hs1
  have h2int := integrableOn_mul_exp_neg
  have hdint : IntegrableOn (fun y : ℝ => B ^ 2 * (Real.exp 1 * y ^ (s - 2) * Real.exp (-y) +
      Real.exp (4 * Real.pi) * y * Real.exp (-y))) (Set.Ioi 0) := by
    have h := (h1int.const_mul (B ^ 2 * Real.exp 1)).add
      (h2int.const_mul (B ^ 2 * Real.exp (4 * Real.pi)))
    refine (integrableOn_congr_fun
      (f := (fun y : ℝ => (B ^ 2 * Real.exp 1) * (y ^ (s - 2) * Real.exp (-y))) +
        (fun y : ℝ => (B ^ 2 * Real.exp (4 * Real.pi)) * (y * Real.exp (-y))))
      (g := fun y : ℝ => B ^ 2 * (Real.exp 1 * y ^ (s - 2) * Real.exp (-y) +
        Real.exp (4 * Real.pi) * y * Real.exp (-y))) ?_ measurableSet_Ioi).mp h
    intro y _
    simp only [Pi.add_apply]
    ring
  have hf1 := integral_rpow_sub_two_exp_neg (s := s) hs1
  have hf2 := integral_mul_exp_neg
  have hint_d : ∫ y in Set.Ioi 0, B ^ 2 * (Real.exp 1 * y ^ (s - 2) * Real.exp (-y) +
      Real.exp (4 * Real.pi) * y * Real.exp (-y)) =
      B ^ 2 * (Real.exp 1 * Real.Gamma (s - 1) + Real.exp (4 * Real.pi) * 1) := by
    have hshape : (fun y : ℝ => B ^ 2 * (Real.exp 1 * y ^ (s - 2) * Real.exp (-y) +
        Real.exp (4 * Real.pi) * y * Real.exp (-y))) =
        fun y : ℝ => (B ^ 2 * Real.exp 1) * (y ^ (s - 2) * Real.exp (-y)) +
          (B ^ 2 * Real.exp (4 * Real.pi)) * (y * Real.exp (-y)) := by
      ext y; ring
    rw [hshape, MeasureTheory.integral_add (h1int.const_mul _) (h2int.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hf1, hf2]
    ring
  have hGam_eq : Real.Gamma (s - 1) = Real.Gamma s / (s - 1) := by
    have h := Real.Gamma_add_one (s := s - 1) (by linarith : s - 1 ≠ 0)
    have hs' : s - 1 + 1 = s := by ring
    rw [hs'] at h
    rw [h]
    field_simp [show s - 1 ≠ 0 by linarith]
  have hM_s : Real.Gamma s ≤ M := hGamma_le s ⟨by linarith, by linarith⟩
  have hGam_le : Real.Gamma (s - 1) ≤ M / (s - 1) := by
    rw [hGam_eq]
    exact div_le_div_of_nonneg_right hM_s hs.le
  calc ∫ y in Set.Ioi 0, B ^ 2 * (Real.exp 1 * y ^ (s - 2) * Real.exp (-y) +
        Real.exp (4 * Real.pi) * y * Real.exp (-y))
      = B ^ 2 * (Real.exp 1 * Real.Gamma (s - 1) + Real.exp (4 * Real.pi) * 1) := hint_d
    _ ≤ B ^ 2 * (Real.exp 1 * M + Real.exp (4 * Real.pi)) / (s - 1) := by
        have hE : 0 ≤ Real.exp (4 * Real.pi) := (Real.exp_pos _).le
        have hExp1 : 0 ≤ Real.exp 1 := (Real.exp_pos _).le
        have hstep : Real.exp 1 * Real.Gamma (s - 1) + Real.exp (4 * Real.pi) * 1 ≤
            (Real.exp 1 * M + Real.exp (4 * Real.pi)) / (s - 1) := by
          rw [le_div_iff₀ hs]
          have h1 : Real.exp 1 * Real.Gamma (s - 1) ≤ Real.exp 1 * (M / (s - 1)) :=
            mul_le_mul_of_nonneg_left hGam_le hExp1
          have h2 : Real.exp 1 * (M / (s - 1)) * (s - 1) = Real.exp 1 * M := by
            field_simp
          have h3 : (s - 1) ≤ 1 := by linarith
          nlinarith [mul_le_mul_of_nonneg_left h1 hs.le, h2, hE, h3]
        have hEq2 : B ^ 2 * ((Real.exp 1 * M + Real.exp (4 * Real.pi)) / (s - 1)) =
            B ^ 2 * (Real.exp 1 * M + Real.exp (4 * Real.pi)) / (s - 1) := by ring
        rw [← hEq2]
        exact mul_le_mul_of_nonneg_left hstep (sq_nonneg B)

omit [NeZero N] in
lemma lintegral_parseval_le_bound {B M : ℝ}
    (hparse : ∀ y : ℝ, 0 < y →
      Summable (fun n : ℕ => ‖ModularFormClass.qCoeff f n‖ ^ 2 *
        Real.exp (-(4 * Real.pi * n * y))) ∧
      ∑' n : ℕ, ‖ModularFormClass.qCoeff f n‖ ^ 2 * Real.exp (-(4 * Real.pi * n * y)) ≤
        B ^ 2 / y)
    (hM : 0 < M)
    (hGamma_le : ∀ s ∈ Set.Icc (1 : ℝ) 2, Real.Gamma s ≤ M)
    {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) :
    ∫⁻ y in Set.Ioi 0, ENNReal.ofReal (y ^ (s - 1) *
      (∑' n : ℕ, ‖ModularFormClass.qCoeff f n‖ ^ 2 * Real.exp (-(4 * Real.pi * n * y)))) ≤
      ENNReal.ofReal (B ^ 2 * (Real.exp 1 * M + Real.exp (4 * Real.pi)) / (s - 1)) := by
  let d : ℝ → ℝ := fun y => B ^ 2 * (Real.exp 1 * y ^ (s - 2) * Real.exp (-y) +
    Real.exp (4 * Real.pi) * y * Real.exp (-y))
  have hd_nonneg : ∀ y : ℝ, 0 < y → 0 ≤ d y := by
    intro y hy
    have hy2 : 0 ≤ y ^ (s - 2) := (Real.rpow_pos_of_pos hy _).le
    have he1 : 0 ≤ Real.exp 1 := (Real.exp_pos _).le
    have hey : 0 ≤ Real.exp (-y) := (Real.exp_pos _).le
    have heE : 0 ≤ Real.exp (4 * Real.pi) := (Real.exp_pos _).le
    have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
    exact mul_nonneg hB2 (add_nonneg (mul_nonneg (mul_nonneg he1 hy2) hey)
      (mul_nonneg (mul_nonneg heE hy.le) hey))
  have hdom : ∀ y ∈ Set.Ioi 0, ENNReal.ofReal (y ^ (s - 1) *
      (∑' n : ℕ, ‖ModularFormClass.qCoeff f n‖ ^ 2 * Real.exp (-(4 * Real.pi * n * y)))) ≤
      ENNReal.ofReal (d y) := by
    intro y hy
    have hypos : 0 < y := hy
    exact (ENNReal.ofReal_le_ofReal_iff (hd_nonneg y hypos)).mpr
      (parseval_rpow_le_dom (f := f) hparse hs1 hs2 hypos)
  have h1int := integrableOn_rpow_sub_two_exp_neg (s := s) hs1
  have h2int := integrableOn_mul_exp_neg
  have hdint : IntegrableOn d (Set.Ioi 0) := by
    have h := (h1int.const_mul (B ^ 2 * Real.exp 1)).add
      (h2int.const_mul (B ^ 2 * Real.exp (4 * Real.pi)))
    refine (integrableOn_congr_fun
      (f := (fun y : ℝ => (B ^ 2 * Real.exp 1) * (y ^ (s - 2) * Real.exp (-y))) +
        (fun y : ℝ => (B ^ 2 * Real.exp (4 * Real.pi)) * (y * Real.exp (-y))))
      (g := d) ?_ measurableSet_Ioi).mp h
    intro y _
    simp only [Pi.add_apply, d]
    ring
  have hd_ae : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] d := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with y hy
    exact hd_nonneg y hy
  have hInt := integral_dom_bound (B := B) (M := M) hM hGamma_le hs1 hs2
  calc ∫⁻ y in Set.Ioi 0, ENNReal.ofReal (y ^ (s - 1) *
        (∑' n : ℕ, ‖ModularFormClass.qCoeff f n‖ ^ 2 * Real.exp (-(4 * Real.pi * n * y))))
      ≤ ∫⁻ y in Set.Ioi 0, ENNReal.ofReal (d y) := setLIntegral_mono' measurableSet_Ioi hdom
    _ = ENNReal.ofReal (∫ y in Set.Ioi 0, d y) :=
        (ofReal_integral_eq_lintegral_ofReal hdint hd_ae).symm
    _ ≤ ENNReal.ofReal (B ^ 2 * (Real.exp 1 * M + Real.exp (4 * Real.pi)) / (s - 1)) := by
        exact ENNReal.ofReal_le_ofReal hInt

theorem global_parseval_bound :
    ∃ C₁ : ℝ, ∀ s : ℝ, 1 < s → s < 2 →
      Summable (fun n : ℕ => ‖ModularFormClass.qCoeff f n‖ ^ 2 * (n : ℝ) ^ (-s)) ∧
      ∑' n : ℕ, ‖ModularFormClass.qCoeff f n‖ ^ 2 * (n : ℝ) ^ (-s) ≤ C₁ / (s - 1) := by
  obtain ⟨B, hB, hparse⟩ := parseval_line_bound (f := f)
  obtain ⟨m, M, hmpos, hbounds⟩ := gamma_bounds_Icc
  have hGamma_ge : ∀ s ∈ Set.Icc (1 : ℝ) 2, m ≤ Real.Gamma s :=
    fun s hs => (hbounds s hs).1
  have hGamma_le : ∀ s ∈ Set.Icc (1 : ℝ) 2, Real.Gamma s ≤ M :=
    fun s hs => (hbounds s hs).2
  have hMpos : 0 < M := by
    have h1 : m ≤ Real.Gamma 1 := hGamma_ge 1 ⟨by norm_num, by norm_num⟩
    have h2 : Real.Gamma 1 ≤ M := hGamma_le 1 ⟨by norm_num, by norm_num⟩
    exact lt_of_lt_of_le hmpos (le_trans h1 h2)
  let A : ℝ := B ^ 2 * (Real.exp 1 * M + Real.exp (4 * Real.pi))
  have hA_nn : 0 ≤ A := by
    dsimp [A]
    have hExp1 : 0 ≤ Real.exp 1 := (Real.exp_pos _).le
    have hExpE : 0 ≤ Real.exp (4 * Real.pi) := (Real.exp_pos _).le
    exact mul_nonneg (sq_nonneg B) (add_nonneg (mul_nonneg hExp1 hMpos.le) hExpE)
  refine ⟨A * (4 * Real.pi) ^ 2 / m, fun s hs1 hs2 => ?_⟩
  let C : ℝ := Real.Gamma s * (4 * Real.pi) ^ (-s)
  let b : ℕ → ℝ := fun n => ‖ModularFormClass.qCoeff f n‖ ^ 2 * (n : ℝ) ^ (-s)
  have hCpos : 0 < C := by
    dsimp [C]
    exact mul_pos (Real.Gamma_pos_of_pos (by linarith))
      (Real.rpow_pos_of_pos (by positivity) _)
  have h4pos : 0 < 4 * Real.pi := by positivity
  have hb_nonneg : ∀ n : ℕ, 0 ≤ b n := by
    intro n
    dsimp [b]
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hEq := lintegral_parseval_eq_tsum (f := f) hparse hs1 hs2
  have hBound := lintegral_parseval_le_bound (f := f) hparse hMpos hGamma_le hs1 hs2
  have hENN : ∑' n : ℕ, ENNReal.ofReal (C * b n) ≤
      ENNReal.ofReal (A / (s - 1)) := by
    have hEq' : ∑' n : ℕ, ENNReal.ofReal (C * b n) =
        ∫⁻ y in Set.Ioi 0, ENNReal.ofReal (y ^ (s - 1) *
          (∑' n : ℕ, ‖ModularFormClass.qCoeff f n‖ ^ 2 *
            Real.exp (-(4 * Real.pi * n * y)))) := by
      dsimp [C, b]
      exact hEq.symm
    rw [hEq']
    exact hBound.trans (by dsimp [A]; exact le_rfl)
  have hpart_real : ∀ N : ℕ, (∑ n ∈ Finset.range N, C * b n) ≤ A / (s - 1) := by
    intro N
    have hle : (∑ n ∈ Finset.range N, ENNReal.ofReal (C * b n)) ≤
        ENNReal.ofReal (A / (s - 1)) := by
      refine (ENNReal.sum_le_tsum (Finset.range N) (f := fun n : ℕ => ENNReal.ofReal (C * b n))).trans hENN
    rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.range N)
      (f := fun n => C * b n) (fun n _ => mul_nonneg hCpos.le (hb_nonneg n))] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ A / (s - 1))).mp hle
  have hpart_b : ∀ N : ℕ, (∑ n ∈ Finset.range N, b n) ≤ A / (C * (s - 1)) := by
    intro N
    have h := hpart_real N
    have hsumC : (∑ n ∈ Finset.range N, C * b n) = C * (∑ n ∈ Finset.range N, b n) := by
      rw [Finset.mul_sum]
    rw [hsumC] at h
    have htarget : A / (C * (s - 1)) = (A / (s - 1)) / C := by field_simp
    rw [htarget, le_div_iff₀ hCpos]
    have hcomm : (∑ n ∈ Finset.range N, b n) * C = C * (∑ n ∈ Finset.range N, b n) := by ring
    rw [hcomm]
    exact h
  have hsumm : Summable b := summable_of_sum_range_le hb_nonneg hpart_b
  have htsum_b : ∑' n : ℕ, b n ≤ A / (C * (s - 1)) :=
    Real.tsum_le_of_sum_range_le hb_nonneg hpart_b
  refine ⟨hsumm, ?_⟩
  have hC_ratio : A / C ≤ A * (4 * Real.pi) ^ 2 / m := by
    have hbase : (1 : ℝ) ≤ 4 * Real.pi := by nlinarith [Real.pi_gt_three]
    have hpow_ge : (4 * Real.pi) ^ (-2 : ℝ) ≤ (4 * Real.pi) ^ (-s) :=
      Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
    have hgamma_ge : m ≤ Real.Gamma s := hGamma_ge s ⟨by linarith, by linarith⟩
    have hprod : m * (4 * Real.pi) ^ (-2 : ℝ) ≤ C := by
      dsimp [C]
      exact mul_le_mul hgamma_ge hpow_ge (Real.rpow_nonneg (by positivity) _) (le_trans hmpos.le hgamma_ge)
    have hprod_pos : 0 < m * (4 * Real.pi) ^ (-2 : ℝ) :=
      mul_pos hmpos (Real.rpow_pos_of_pos h4pos _)
    have h1 : 1 / C ≤ 1 / (m * (4 * Real.pi) ^ (-2 : ℝ)) :=
      one_div_le_one_div_of_le hprod_pos hprod
    have h2 : 1 / (m * (4 * Real.pi) ^ (-2 : ℝ)) = (4 * Real.pi) ^ 2 / m := by
      have hrpow2 : (4 * Real.pi) ^ (-2 : ℝ) = ((4 * Real.pi) ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg (by positivity) ((2 : ℕ) : ℝ), Real.rpow_natCast]
      rw [hrpow2]
      field_simp
    have hratio : A / C = A * (1 / C) := by field_simp
    rw [hratio]
    calc A * (1 / C) ≤ A * (1 / (m * (4 * Real.pi) ^ (-2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hA_nn
      _ = A * ((4 * Real.pi) ^ 2 / m) := by rw [h2]
      _ = A * (4 * Real.pi) ^ 2 / m := by ring
  calc ∑' n : ℕ, b n ≤ A / (C * (s - 1)) := htsum_b
    _ = (A / C) / (s - 1) := by field_simp
    _ ≤ (A * (4 * Real.pi) ^ 2 / m) / (s - 1) := by
        exact div_le_div_of_nonneg_right hC_ratio (by linarith)

end Part1

section Part2
variable {N : ℕ} {ε : DirichletCharacter ℂ N} {f : CuspForm (Gamma1 N) 1}

lemma prime_pow_succ_succ
    (hT : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ n : ℕ,
        ModularFormClass.qCoeff f (p * n) +
            ε (p : ZMod N) * (if p ∣ n then ModularFormClass.qCoeff f (n / p) else 0) =
          ModularFormClass.qCoeff f p * ModularFormClass.qCoeff f n)
    (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N) (k : ℕ) :
    ModularFormClass.qCoeff f (p ^ (k + 2)) =
      ModularFormClass.qCoeff f p * ModularFormClass.qCoeff f (p ^ (k + 1)) -
        ε (p : ZMod N) * ModularFormClass.qCoeff f (p ^ k) := by
  have h := hT p hp hpN (p ^ (k + 1))
  have hdiv : p ∣ p ^ (k + 1) := by
    rw [pow_succ']
    exact dvd_mul_right p (p ^ k)
  rw [ite_eq_left hdiv] at h
  have hpow : p * p ^ (k + 1) = p ^ (k + 2) := by
    have := (pow_succ' p (k + 1)).symm
    exact this
  have hq : p ^ (k + 1) / p = p ^ k := by
    rw [pow_succ]
    exact Nat.mul_div_cancel (p ^ k) hp.pos
  rw [hpow, hq] at h
  linear_combination h

lemma qCoeff_mul_of_coprime (hf₁ : ModularFormClass.qCoeff f 1 = 1)
    (hT : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ n : ℕ,
        ModularFormClass.qCoeff f (p * n) +
            ε (p : ZMod N) * (if p ∣ n then ModularFormClass.qCoeff f (n / p) else 0) =
          ModularFormClass.qCoeff f p * ModularFormClass.qCoeff f n)
    (m n : ℕ) (hmn : Nat.Coprime m n) (hn0 : n ≠ 0)
    (hmN : ∀ p : ℕ, p.Prime → p ∣ m → ¬ p ∣ N)
    (hnN : ∀ p : ℕ, p.Prime → p ∣ n → ¬ p ∣ N) :
    ModularFormClass.qCoeff f (m * n) =
      ModularFormClass.qCoeff f m * ModularFormClass.qCoeff f n := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact absurd rfl hn0
    · by_cases hn1 : n = 1
      · subst n
        simp [hf₁]
      · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hn1
        set n' := n / p with hn'
        have hpn' : p * n' = n := Nat.mul_div_cancel' hpdvd
        have hpN : ¬ p ∣ N := hnN p hp hpdvd
        have hpnm : Nat.Coprime p m := by
          have : Nat.Coprime n m := hmn.symm
          exact this.of_dvd_left hpdvd
        have hpm : ¬ p ∣ m := (hp.coprime_iff_not_dvd).mp hpnm
        have hn'0 : n' ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hpn'
          exact hn0 hpn'.symm
        have hn'lt : n' < n := by
          rw [hn']
          exact Nat.div_lt_self hpos hp.one_lt
        have hmn' : Nat.Coprime m n' := hmn.of_dvd_right (by
          rw [← hpn']; exact dvd_mul_left n' p)
        have hmN' : ∀ q : ℕ, q.Prime → q ∣ m → ¬ q ∣ N := hmN
        have hn'N : ∀ q : ℕ, q.Prime → q ∣ n' → ¬ q ∣ N := by
          intro q hq hq'
          exact hnN q hq (dvd_trans hq' (by rw [← hpn']; exact dvd_mul_left n' p))
        have ih' := ih n' hn'lt m hmn' hn'0 hmN' hn'N
        have hT1 := hT p hp hpN n'
        have hT2 := hT p hp hpN (m * n')
        have hmn_eq : p * (m * n') = m * n := by
          calc p * (m * n') = m * (p * n') := by ring
            _ = m * n := by rw [hpn']
        rw [hmn_eq] at hT2
        have hdiveq : p ∣ m * n' ↔ p ∣ n' := by
          constructor
          · intro h
            rcases hp.dvd_mul.mp h with hpm' | hpn
            · exact absurd hpm' hpm
            · exact hpn
          · intro h
            exact dvd_mul_of_dvd_right h m
        by_cases hd : p ∣ n'
        · have hd2 : p ∣ m * n' := hdiveq.mpr hd
          rw [ite_eq_left hd2] at hT2
          rw [ite_eq_left hd] at hT1
          have hquot : (m * n') / p = m * (n' / p) := Nat.mul_div_assoc m hd
          rw [hquot] at hT2
          have hdiv_n : (n' / p) ∣ n :=
            (Nat.div_dvd_of_dvd hd).trans (by rw [← hpn']; exact dvd_mul_left n' p)
          have hrec := ih (n' / p) ((Nat.div_lt_self (Nat.pos_of_ne_zero hn'0) hp.one_lt).trans hn'lt) m
            (hmn.of_dvd_right hdiv_n)
            (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn'0) hd) hp.pos).ne'
            hmN' (fun q hq hq' => hnN q hq (hq'.trans hdiv_n))
          have hT1' : ModularFormClass.qCoeff f n =
              ModularFormClass.qCoeff f p * ModularFormClass.qCoeff f n' -
                ε (p : ZMod N) * ModularFormClass.qCoeff f (n' / p) := by
            rw [← hpn']
            linear_combination hT1
          calc
            ModularFormClass.qCoeff f (m * n)
                = ModularFormClass.qCoeff f p * ModularFormClass.qCoeff f (m * n') -
                    ε (p : ZMod N) * ModularFormClass.qCoeff f (m * (n' / p)) := by
                      linear_combination hT2
            _ = ModularFormClass.qCoeff f p * (ModularFormClass.qCoeff f m * ModularFormClass.qCoeff f n') -
                    ε (p : ZMod N) * (ModularFormClass.qCoeff f m * ModularFormClass.qCoeff f (n' / p)) := by
                      rw [ih', hrec]
            _ = ModularFormClass.qCoeff f m *
                  (ModularFormClass.qCoeff f p * ModularFormClass.qCoeff f n' -
                    ε (p : ZMod N) * ModularFormClass.qCoeff f (n' / p)) := by ring
            _ = ModularFormClass.qCoeff f m * ModularFormClass.qCoeff f n := by rw [← hT1']
        · have hd2 : ¬ p ∣ m * n' := fun h => hd (hdiveq.mp h)
          rw [ite_eq_right hd2] at hT2
          rw [ite_eq_right hd] at hT1
          have ih'2 := ih n' hn'lt m hmn' hn'0 hmN' hn'N
          have hT1' : ModularFormClass.qCoeff f n =
              ModularFormClass.qCoeff f p * ModularFormClass.qCoeff f n' := by
            rw [← hpn']
            linear_combination hT1
          calc
            ModularFormClass.qCoeff f (m * n)
                = ModularFormClass.qCoeff f p * ModularFormClass.qCoeff f (m * n') := by
                      linear_combination hT2
            _ = ModularFormClass.qCoeff f p * (ModularFormClass.qCoeff f m * ModularFormClass.qCoeff f n') := by
                      rw [ih'2]
            _ = ModularFormClass.qCoeff f m * ModularFormClass.qCoeff f n := by rw [hT1']; ring

end Part2


lemma exists_quadratic_roots (a ε : ℂ) : ∃ α β : ℂ, α + β = a ∧ α * β = ε := by
  let P : Polynomial ℂ :=
    Polynomial.C (1 : ℂ) * Polynomial.X ^ 2 + Polynomial.C (-a) * Polynomial.X + Polynomial.C ε
  have hdeg : P.degree = 2 := by
    have h := Polynomial.degree_quadratic (a := (1 : ℂ)) (b := -a) (c := ε) one_ne_zero
    simpa [P, sub_eq_add_neg, add_assoc] using h
  obtain ⟨α, hα⟩ := Complex.exists_root (by rw [hdeg]; norm_num : 0 < P.degree)
  refine ⟨α, a - α, by ring, ?_⟩
  have hroot : α ^ 2 - a * α + ε = 0 := by
    have h := hα
    simp [Polynomial.IsRoot, P] at h
    linear_combination h
  linear_combination -hroot

lemma recurrence_closed_form
    {a ε α β : ℂ} (hsum : α + β = a) (hprod : α * β = ε) (hne : α ≠ β)
    {u : ℕ → ℂ} (hu0 : u 0 = 1) (hu1 : u 1 = a)
    (hrec : ∀ k : ℕ, u (k + 2) = a * u (k + 1) - ε * u k) (k : ℕ) :
    u k = (α ^ (k + 1) - β ^ (k + 1)) / (α - β) := by
  have hne' : α - β ≠ 0 := sub_ne_zero.mpr hne
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | m
    · simp [hu0, hne']
    · rw [hu1, ← hsum]
      field_simp [hne']
      ring
    · rw [hrec m]
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      rw [ih1, ih0, ← hsum, ← hprod]
      field_simp [hne']
      ring

lemma normSq_closed_form
    {a ε α β : ℂ} (hsum : α + β = a) (hprod : α * β = ε) (hne : α ≠ β)
    {u : ℕ → ℂ} (hu0 : u 0 = 1) (hu1 : u 1 = a)
    (hrec : ∀ k : ℕ, u (k + 2) = a * u (k + 1) - ε * u k) (k : ℕ) :
    (↑(‖u k‖ ^ 2) : ℂ) =
      ((α * star α) ^ (k + 1) + (β * star β) ^ (k + 1)
        - (α * star β) ^ (k + 1) - (star α * β) ^ (k + 1)) /
      ((α - β) * (star α - star β)) := by
  have hne' : α - β ≠ 0 := sub_ne_zero.mpr hne
  have hmul : (↑(‖u k‖ ^ 2) : ℂ) = u k * star (u k) := by
    calc (↑(‖u k‖ ^ 2) : ℂ) = ↑(Complex.normSq (u k)) := by rw [Complex.normSq_eq_norm_sq]
      _ = u k * star (u k) := (Complex.mul_conj (u k)).symm
  have hcf := recurrence_closed_form hsum hprod hne hu0 hu1 hrec k
  rw [hmul, hcf]
  have hscf : star ((α ^ (k + 1) - β ^ (k + 1)) / (α - β)) =
      (star α ^ (k + 1) - star β ^ (k + 1)) / (star α - star β) := by
    simp
  rw [hscf]
  field_simp [hne]
  ring

lemma not_summable_of_eventually_ge_geom {r c : ℝ} (hr : 1 < r) (hc : 0 < c)
    {f : ℕ → ℝ} (h : ∀ᶠ k in atTop, c * r ^ k ≤ f k) : ¬ Summable f := by
  intro hf
  have hf0 : Tendsto f atTop (𝓝 0) := hf.tendsto_atTop_zero
  have hg : Tendsto (fun k : ℕ => c * r ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop hc
  have hfat : Tendsto f atTop atTop := tendsto_atTop_mono' atTop h hg
  have h1 : ∀ᶠ k in atTop, (1 : ℝ) ≤ f k := tendsto_atTop.1 hfat 1
  have h2 : ∀ᶠ k in atTop, f k < 1 :=
    hf0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  exact not_le_of_gt hk2 hk1

lemma root_bound_of_other
    {a ε : ℂ} {p : ℕ} (hp2 : 2 ≤ p) (hε : ‖ε‖ = 1)
    {u : ℕ → ℂ} (hu0 : u 0 = 1) (hu1 : u 1 = a)
    (hrec : ∀ k : ℕ, u (k + 2) = a * u (k + 1) - ε * u k)
    (hconv : ∀ X : ℝ, 0 ≤ X → X < 1 / (p : ℝ) →
      Summable (fun k : ℕ => ‖u k‖ ^ 2 * X ^ k))
    {γ δ : ℂ} (hsum : γ + δ = a) (hprod : γ * δ = ε) (hne : γ ≠ δ) :
    ‖γ‖ ^ 2 ≤ (p : ℝ) := by
  by_contra hnotle
  have hlt0 : (p : ℝ) < ‖γ‖ ^ 2 := not_le.mp hnotle
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hp2)
  have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  set A : ℝ := ‖γ‖ ^ 2
  set B : ℝ := ‖δ‖ ^ 2
  have hlt : (p : ℝ) < A := hlt0
  have hAeq : A = ‖γ‖ ^ 2 := rfl
  have hApos : 0 < A := by linarith
  have hA1 : 1 < A := by linarith
  have hprod_norm : ‖γ‖ * ‖δ‖ = 1 := by
    have h := congrArg norm hprod
    rw [norm_mul, hε] at h
    exact h
  have hprod_AB : A * B = 1 := by
    dsimp [A, B]
    calc ‖γ‖ ^ 2 * ‖δ‖ ^ 2 = (‖γ‖ * ‖δ‖) ^ 2 := by ring
      _ = 1 := by rw [hprod_norm]; norm_num
  have hBpos : 0 < B := by
    by_contra hb
    have hB0 : B = 0 := le_antisymm (not_lt.mp hb) (sq_nonneg _)
    rw [hB0, mul_zero] at hprod_AB
    norm_num at hprod_AB
  have hB_le_one : B ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (le_of_lt hA1) hBpos.le, hprod_AB]
  have hB_lt_one : B < 1 := by
    nlinarith [mul_lt_mul_of_pos_left hA1 hBpos, hprod_AB]
  set X0 : ℝ := (1 / A + 1 / (p : ℝ)) / 2
  have h1A_lt : 1 / A < 1 / (p : ℝ) :=
    one_div_lt_one_div_of_lt hp_pos (by simpa [A] using hlt0)
  have hX0_lt : X0 < 1 / (p : ℝ) := by
    dsimp [X0]; linarith
  have hX0_gt : 1 / A < X0 := by
    dsimp [X0]; linarith
  have hq_pos : 0 < 1 / A := one_div_pos.mpr hApos
  have hX0_pos : 0 < X0 := by linarith
  have hX0_nonneg : 0 ≤ X0 := le_of_lt hX0_pos
  have hSumm := hconv X0 hX0_nonneg hX0_lt
  set Δ : ℂ := (γ - δ) * (star γ - star δ)
  have hΔ_ne : Δ ≠ 0 := by
    dsimp [Δ]
    exact mul_ne_zero (sub_ne_zero.mpr hne)
      (sub_ne_zero.mpr (fun h => hne (star_injective h)))
  have hΔnorm_pos : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ_ne
  set AC : ℂ := γ * star γ
  set BC : ℂ := δ * star δ
  set CC : ℂ := γ * star δ
  set DC : ℂ := star γ * δ
  have hAC_norm : ‖AC‖ = A := by
    dsimp [AC, A]
    rw [norm_mul, Complex.norm_conj]
    ring
  have hBC_norm : ‖BC‖ = B := by
    dsimp [BC, B]
    rw [norm_mul, Complex.norm_conj]
    ring
  have hCC_norm : ‖CC‖ = 1 := by
    dsimp [CC]
    rw [norm_mul, Complex.norm_conj]
    exact hprod_norm
  have hDC_norm : ‖DC‖ = 1 := by
    dsimp [DC]
    rw [norm_mul, Complex.norm_conj]
    simpa [mul_comm] using hprod_norm
  set E : ℕ → ℂ := fun k =>
    (AC ^ (k + 1) + BC ^ (k + 1) - CC ^ (k + 1) - DC ^ (k + 1)) / Δ
  have hq_norm : ∀ k : ℕ, ‖u k‖ ^ 2 = ‖E k‖ := by
    intro k
    have h := normSq_closed_form hsum hprod hne hu0 hu1 hrec k
    have h2 := congrArg norm h
    have hleft : ‖(↑(‖u k‖ ^ 2) : ℂ)‖ = ‖u k‖ ^ 2 :=
      Complex.norm_of_nonneg (sq_nonneg ‖u k‖)
    rw [hleft] at h2
    simpa [E, AC, BC, CC, DC, Δ] using h2
  have hNum_lower : ∀ k : ℕ,
      A ^ (k + 1) - 3 ≤ ‖AC ^ (k + 1) + BC ^ (k + 1) - CC ^ (k + 1) - DC ^ (k + 1)‖ := by
    intro k
    have hBpow : ‖BC ^ (k + 1)‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (by rw [hBC_norm]; exact hB_le_one)
    have hCpow : ‖CC ^ (k + 1)‖ = 1 := by
      rw [norm_pow, hCC_norm]; norm_num
    have hDpow : ‖DC ^ (k + 1)‖ = 1 := by
      rw [norm_pow, hDC_norm]; norm_num
    have hrest : ‖BC ^ (k + 1) - CC ^ (k + 1) - DC ^ (k + 1)‖ ≤ 3 := by
      have h1 : ‖BC ^ (k + 1) - CC ^ (k + 1)‖ ≤ 2 := by
        have hle := norm_sub_le (BC ^ (k + 1)) (CC ^ (k + 1))
        linarith [hle, hBpow, hCpow]
      have hle2 := norm_sub_le (BC ^ (k + 1) - CC ^ (k + 1)) (DC ^ (k + 1))
      linarith [hle2, h1, hDpow]
    have hApow : ‖AC ^ (k + 1)‖ = A ^ (k + 1) := by rw [norm_pow, hAC_norm]
    have htri : ‖AC ^ (k + 1)‖ - ‖BC ^ (k + 1) - CC ^ (k + 1) - DC ^ (k + 1)‖ ≤
        ‖AC ^ (k + 1) + BC ^ (k + 1) - CC ^ (k + 1) - DC ^ (k + 1)‖ := by
      have h := norm_sub_norm_le (AC ^ (k + 1))
        (-(BC ^ (k + 1) - CC ^ (k + 1) - DC ^ (k + 1)))
      rw [norm_neg] at h
      convert h using 2
      ring
    rw [hApow] at htri
    linarith
  have hq_lower : ∀ k : ℕ, (A ^ (k + 1) - 3) / ‖Δ‖ ≤ ‖u k‖ ^ 2 := by
    intro k
    rw [hq_norm k]
    dsimp [E]
    rw [norm_div]
    exact div_le_div_of_nonneg_right (hNum_lower k) hΔnorm_pos.le
  have hA_pow_tendsto : Tendsto (fun k : ℕ => A ^ (k + 1)) atTop atTop := by
    have h := (tendsto_pow_atTop_atTop_of_one_lt hA1).const_mul_atTop hApos
    simpa [pow_succ'] using h
  have hev6 : ∀ᶠ k in atTop, (6 : ℝ) ≤ A ^ (k + 1) :=
    hA_pow_tendsto.eventually (eventually_ge_atTop 6)
  have hev_lower : ∀ᶠ k in atTop,
      (A / (2 * ‖Δ‖)) * (A * X0) ^ k ≤ ‖u k‖ ^ 2 * X0 ^ k := by
    filter_upwards [hev6] with k hk
    have hhalf : A ^ (k + 1) / 2 ≤ A ^ (k + 1) - 3 := by linarith
    have hdiv := div_le_div_of_nonneg_right hhalf hΔnorm_pos.le
    have hq' : A ^ (k + 1) / (2 * ‖Δ‖) ≤ ‖u k‖ ^ 2 := by
      have heq : A ^ (k + 1) / (2 * ‖Δ‖) = (A ^ (k + 1) / 2) / ‖Δ‖ := by ring
      rw [heq]
      exact hdiv.trans (hq_lower k)
    have hmul := mul_le_mul_of_nonneg_right hq' (pow_nonneg hX0_nonneg k)
    calc (A / (2 * ‖Δ‖)) * (A * X0) ^ k
        = (A ^ (k + 1) / (2 * ‖Δ‖)) * X0 ^ k := by
            rw [mul_pow, pow_succ']
            ring
      _ ≤ ‖u k‖ ^ 2 * X0 ^ k := hmul
  have hr : 1 < A * X0 := by
    have hm := mul_lt_mul_of_pos_left hX0_gt hApos
    have h1 : A * (1 / A) = 1 := by field_simp
    rwa [h1] at hm
  have hcpos : 0 < A / (2 * ‖Δ‖) := by positivity
  exact not_summable_of_eventually_ge_geom hr hcpos hev_lower hSumm

lemma root_growth_bound
    {a ε : ℂ} {p : ℕ} (hp2 : 2 ≤ p) (hε : ‖ε‖ = 1)
    {u : ℕ → ℂ} (hu0 : u 0 = 1) (hu1 : u 1 = a)
    (hrec : ∀ k : ℕ, u (k + 2) = a * u (k + 1) - ε * u k)
    (hconv : ∀ X : ℝ, 0 ≤ X → X < 1 / (p : ℝ) →
      Summable (fun k : ℕ => ‖u k‖ ^ 2 * X ^ k))
    {α β : ℂ} (hsum : α + β = a) (hprod : α * β = ε) :
    ‖α‖ ^ 2 ≤ (p : ℝ) ∧ ‖β‖ ^ 2 ≤ (p : ℝ) := by
  by_cases hne : α = β
  · subst β
    have hα2 : α ^ 2 = ε := by rw [← hprod]; ring
    have hnormSq : ‖α‖ ^ 2 = 1 := by
      have h := congrArg norm hα2
      rw [hε, norm_pow] at h
      simpa using h
    have hpR : (1 : ℝ) ≤ p := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      linarith
    constructor <;> rw [hnormSq] <;> exact hpR
  · have hα := root_bound_of_other (p := p) hp2 hε hu0 hu1 hrec hconv hsum hprod hne
    have hsum' : β + α = a := by rw [add_comm]; exact hsum
    have hprod' : β * α = ε := by rw [mul_comm]; exact hprod
    have hβ := root_bound_of_other (p := p) hp2 hε hu0 hu1 hrec hconv hsum' hprod' (Ne.symm hne)
    exact ⟨hα, hβ⟩

lemma recurrence_closed_form_diag
    {a ε α : ℂ} (hsum : α + α = a) (hprod : α * α = ε)
    {u : ℕ → ℂ} (hu0 : u 0 = 1) (hu1 : u 1 = a)
    (hrec : ∀ k : ℕ, u (k + 2) = a * u (k + 1) - ε * u k) (k : ℕ) :
    u k = (k + 1 : ℂ) * α ^ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | m
    · simp [hu0]
    · rw [hu1, ← hsum]; norm_num; ring
    · rw [hrec m]
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      rw [ih1, ih0, ← hsum, ← hprod]
      push_cast
      ring

lemma local_ineq_diag
    {a ε α : ℂ} {p : ℕ} (hp2 : 2 ≤ p) (hε : ‖ε‖ = 1)
    (hsum : α + α = a) (hprod : α * α = ε)
    {u : ℕ → ℂ} (hu0 : u 0 = 1) (hu1 : u 1 = a)
    (hrec : ∀ k : ℕ, u (k + 2) = a * u (k + 1) - ε * u k)
    {X : ℝ} (hX0 : 0 ≤ X) (hXp : X < 1 / (p : ℝ)) :
    ‖a‖ ^ 2 * X ≤ Real.log (1 / (1 - X ^ 2)) + Real.log (∑' k : ℕ, ‖u k‖ ^ 2 * X ^ k) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hp2)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hp2)
  have h1p_le : 1 / (p : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hp_pos]
    simpa using hp1
  have hX_lt_one : X < 1 := by linarith
  have hαnormSq : ‖α‖ ^ 2 = 1 := by
    have h := congrArg norm hprod
    rw [hε, norm_mul] at h
    nlinarith [h, norm_nonneg α]
  have hαnorm : ‖α‖ = 1 := by
    nlinarith [hαnormSq, norm_nonneg α]
  have ha_normSq : ‖a‖ ^ 2 = 4 := by
    rw [← hsum]
    have h2 : α + α = (2 : ℂ) * α := by ring
    rw [h2, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    nlinarith [hαnormSq]
  have hq : ∀ k : ℕ, ‖u k‖ ^ 2 = ((k : ℝ) + 1) ^ 2 := by
    intro k
    have hnorm : ‖u k‖ = ((k : ℝ) + 1) := by
      rw [recurrence_closed_form_diag hsum hprod hu0 hu1 hrec k]
      rw [norm_mul, norm_pow, hαnorm, one_pow, mul_one]
      have hkEq : (k + 1 : ℂ) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [hkEq, Complex.norm_natCast]
      push_cast
      ring
    rw [hnorm]
  have hQterm : ∀ k : ℕ, ((k : ℝ) + 1) ^ 2 =
      2 * ((k + 2).choose 2 : ℝ) - ((k + 1).choose 1 : ℝ) := by
    intro k
    rw [Nat.choose_one_right, Nat.cast_choose_two]
    push_cast
    field_simp
    ring
  have h1X : 0 < 1 - X := by linarith
  have h1pX : 0 < 1 + X := by linarith
  have hXabs : |X| < 1 := by rw [abs_of_nonneg hX0]; exact hX_lt_one
  have hXnorm : ‖X‖ < 1 := by rwa [Real.norm_eq_abs]
  have hchoose2 := hasSum_choose_mul_geometric_of_norm_lt_one (k := 2) (r := X) hXnorm
  have hchoose1 := hasSum_choose_mul_geometric_of_norm_lt_one (k := 1) (r := X) hXnorm
  have hHas2 : HasSum (fun k : ℕ => 2 * (((k + 2).choose 2 : ℝ) * X ^ k))
      (2 * (1 / (1 - X) ^ (2 + 1))) := hchoose2.mul_left 2
  have hHas1 : HasSum (fun k : ℕ => ((k + 1).choose 1 : ℝ) * X ^ k)
      (1 / (1 - X) ^ (1 + 1)) := hchoose1
  have hHas_sub := HasSum.sub hHas2 hHas1
  have hHas : HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * X ^ k)
      ((1 + X) / (1 - X) ^ 3) := by
    have hval : 2 * (1 / (1 - X) ^ (2 + 1)) - 1 / (1 - X) ^ (1 + 1) =
        (1 + X) / (1 - X) ^ 3 := by
      field_simp [h1X.ne']
      ring
    rw [← hval]
    refine hHas_sub.congr_fun (fun k => ?_)
    rw [hQterm k]
    ring
  have hsum_u : HasSum (fun k : ℕ => ‖u k‖ ^ 2 * X ^ k) ((1 + X) / (1 - X) ^ 3) := by
    refine hHas.congr_fun (fun k => ?_)
    rw [hq k]
  have hS_eq : (∑' k : ℕ, ‖u k‖ ^ 2 * X ^ k) = (1 + X) / (1 - X) ^ 3 := hsum_u.tsum_eq
  have hlogeq : Real.log (1 / (1 - X ^ 2)) +
      Real.log (∑' k : ℕ, ‖u k‖ ^ 2 * X ^ k) = -4 * Real.log (1 - X) := by
    have hX2 : 1 - X ^ 2 = (1 - X) * (1 + X) := by ring
    rw [hS_eq, hX2, one_div, Real.log_inv, Real.log_mul h1X.ne' h1pX.ne',
      Real.log_div h1pX.ne' (pow_ne_zero 3 h1X.ne'), Real.log_pow]
    ring
  have hlog_lower : 4 * X ≤ -4 * Real.log (1 - X) := by
    have h := Real.log_le_sub_one_of_pos h1X
    nlinarith [h]
  calc ‖a‖ ^ 2 * X = 4 * X := by rw [ha_normSq]
    _ ≤ -4 * Real.log (1 - X) := hlog_lower
    _ = Real.log (1 / (1 - X ^ 2)) + Real.log (∑' k : ℕ, ‖u k‖ ^ 2 * X ^ k) := by
        rw [hlogeq]

lemma complex_partial_fraction_identity
    {AC BC CC DC Δ : ℂ} (hΔ : Δ = AC + BC - CC - DC)
    (hACBC : AC * BC = 1) (hCCDC : CC * DC = 1)
    (X : ℂ)
    (h1 : 1 - AC * X ≠ 0) (h2 : 1 - BC * X ≠ 0)
    (h3 : 1 - CC * X ≠ 0) (h4 : 1 - DC * X ≠ 0) (hΔne : Δ ≠ 0) :
    (1 - X ^ 2) / ((1 - AC * X) * (1 - BC * X) * (1 - CC * X) * (1 - DC * X)) =
      (1 / Δ) * (AC / (1 - AC * X) + BC / (1 - BC * X) -
        CC / (1 - CC * X) - DC / (1 - DC * X)) := by
  subst hΔ
  have h1' : 1 - X * AC ≠ 0 := by simpa [mul_comm] using h1
  have h2' : 1 - X * BC ≠ 0 := by simpa [mul_comm] using h2
  have h3' : 1 - X * CC ≠ 0 := by simpa [mul_comm] using h3
  have h4' : 1 - X * DC ≠ 0 := by simpa [mul_comm] using h4
  have hACne : AC + BC - CC - DC ≠ 0 := hΔne
  field_simp [h1, h1', h2, h2', h3, h3', h4, h4', hACne]
  ring_nf
  have hAC_ne : AC ≠ 0 := by
    intro h; rw [h, zero_mul] at hACBC; norm_num at hACBC
  have hCC_ne : CC ≠ 0 := by
    intro h; rw [h, zero_mul] at hCCDC; norm_num at hCCDC
  have hBC_eq : BC = AC⁻¹ := eq_inv_of_mul_eq_one_right hACBC
  have hDC_eq : DC = CC⁻¹ := eq_inv_of_mul_eq_one_right hCCDC
  rw [hBC_eq, hDC_eq]
  field_simp [hAC_ne, hCC_ne]
  ring

lemma complex_power_sum_coeff (α β : ℂ) (n : ℕ) :
    (α * star α) ^ n + (β * star β) ^ n + (α * star β) ^ n + (star α * β) ^ n =
      (↑(‖α ^ n + β ^ n‖ ^ 2) : ℂ) := by
  have h := Complex.mul_conj (α ^ n + β ^ n)
  rw [Complex.normSq_eq_norm_sq] at h
  rw [← h]
  simp only [map_add, map_pow, mul_pow]
  simp only [show ∀ z : ℂ, star z = (starRingEnd ℂ) z from fun z => rfl]
  ring

lemma local_ineq_of_ne
    {a ε : ℂ} {p : ℕ} (hp2 : 2 ≤ p) (hε : ‖ε‖ = 1)
    {u : ℕ → ℂ} (hu0 : u 0 = 1) (hu1 : u 1 = a)
    (hrec : ∀ k : ℕ, u (k + 2) = a * u (k + 1) - ε * u k)
    (hconv : ∀ X : ℝ, 0 ≤ X → X < 1 / (p : ℝ) →
      Summable (fun k : ℕ => ‖u k‖ ^ 2 * X ^ k))
    {α β : ℂ} (hsum : α + β = a) (hprod : α * β = ε) (hne : α ≠ β)
    {X : ℝ} (hX0 : 0 ≤ X) (hXp : X < 1 / (p : ℝ)) :
    ‖a‖ ^ 2 * X ≤ Real.log (1 / (1 - X ^ 2)) + Real.log (∑' k : ℕ, ‖u k‖ ^ 2 * X ^ k) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hp2)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hp2)
  have h1p_le : 1 / (p : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hp_pos]
    simpa using hp1
  have hX_lt_one : X < 1 := by linarith
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hnorm_bounds := root_growth_bound (p := p) hp2 hε hu0 hu1 hrec hconv hsum hprod
  have hα_le : ‖α‖ ^ 2 ≤ (p : ℝ) := hnorm_bounds.1
  have hβ_le : ‖β‖ ^ 2 ≤ (p : ℝ) := hnorm_bounds.2
  let A : ℝ := ‖α‖ ^ 2
  let B : ℝ := ‖β‖ ^ 2
  let CC : ℂ := α * star β
  let DC : ℂ := star α * β
  let AC : ℂ := α * star α
  let BC : ℂ := β * star β
  let Δ : ℂ := (α - β) * (star α - star β)
  let c : ℝ := 2 * CC.re
  have hA_le : A ≤ (p : ℝ) := hα_le
  have hB_le : B ≤ (p : ℝ) := hβ_le
  have hΔ_ne : Δ ≠ 0 := by
    dsimp [Δ]
    exact mul_ne_zero (sub_ne_zero.mpr hne)
      (sub_ne_zero.mpr (fun h => hne (star_injective h)))
  have hΔ_eq : Δ = AC + BC - CC - DC := by
    dsimp [Δ, AC, BC, CC, DC]; ring
  have hεstar : ε * star ε = (1 : ℂ) := by
    have h := Complex.mul_conj ε
    rw [Complex.normSq_eq_norm_sq] at h
    rw [hε] at h
    norm_num at h
    exact h
  have hACBC : AC * BC = 1 := by
    dsimp [AC, BC]
    calc α * star α * (β * star β) = (α * β) * (star α * star β) := by ring
      _ = (α * β) * star (α * β) := by rw [star_mul]; ring
      _ = ε * star ε := by rw [hprod]
      _ = 1 := hεstar
  have hCCDC : CC * DC = 1 := by
    dsimp [CC, DC]
    calc α * star β * (star α * β) = (α * star α) * (β * star β) := by ring
      _ = AC * BC := by rfl
      _ = 1 := hACBC
  have hAC_norm : ‖AC‖ = A := by
    dsimp [AC, A]
    rw [norm_mul, Complex.norm_conj]; ring
  have hBC_norm : ‖BC‖ = B := by
    dsimp [BC, B]
    rw [norm_mul, Complex.norm_conj]; ring
  have hCC_norm : ‖CC‖ = 1 := by
    dsimp [CC]
    rw [norm_mul, Complex.norm_conj]
    have h := congrArg norm hprod
    rw [norm_mul, hε] at h
    exact h
  have hDC_norm : ‖DC‖ = 1 := by
    dsimp [DC]
    rw [norm_mul, Complex.norm_conj]
    have h := congrArg norm hprod
    rw [norm_mul, hε] at h
    simpa [mul_comm] using h
  have hAC_le : ‖AC‖ ≤ (p : ℝ) := by rw [hAC_norm]; exact hA_le
  have hBC_le : ‖BC‖ ≤ (p : ℝ) := by rw [hBC_norm]; exact hB_le
  have hCC_le : ‖CC‖ ≤ (p : ℝ) := by rw [hCC_norm]; linarith
  have hDC_le : ‖DC‖ ≤ (p : ℝ) := by rw [hDC_norm]; linarith
  have hnorm_X : ‖(X : ℂ)‖ = X := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hX0]
  have hpx_lt : (p : ℝ) * X < 1 := by
    have h := mul_lt_mul_of_pos_left hXp hp_pos
    have h1 : (p : ℝ) * (1 / (p : ℝ)) = 1 := by field_simp
    rwa [h1] at h
  have hXmul_lt : ∀ z : ℂ, ‖z‖ ≤ (p : ℝ) → ‖z * (X : ℂ)‖ < 1 := by
    intro z hz
    rw [norm_mul, hnorm_X]
    have hle : ‖z‖ * X ≤ (p : ℝ) * X := mul_le_mul_of_nonneg_right hz hX0
    linarith
  have hACX_lt : ‖AC * (X : ℂ)‖ < 1 := hXmul_lt AC hAC_le
  have hBCX_lt : ‖BC * (X : ℂ)‖ < 1 := hXmul_lt BC hBC_le
  have hCCX_lt : ‖CC * (X : ℂ)‖ < 1 := hXmul_lt CC hCC_le
  have hDCX_lt : ‖DC * (X : ℂ)‖ < 1 := hXmul_lt DC hDC_le
  have h1 : 1 - AC * (X : ℂ) ≠ 0 := by
    intro hzero
    have hone : AC * (X : ℂ) = 1 := (sub_eq_zero.mp hzero).symm
    rw [hone, norm_one] at hACX_lt
    norm_num at hACX_lt
  have h2 : 1 - BC * (X : ℂ) ≠ 0 := by
    intro hzero
    have hone : BC * (X : ℂ) = 1 := (sub_eq_zero.mp hzero).symm
    rw [hone, norm_one] at hBCX_lt
    norm_num at hBCX_lt
  have h3 : 1 - CC * (X : ℂ) ≠ 0 := by
    intro hzero
    have hone : CC * (X : ℂ) = 1 := (sub_eq_zero.mp hzero).symm
    rw [hone, norm_one] at hCCX_lt
    norm_num at hCCX_lt
  have h4 : 1 - DC * (X : ℂ) ≠ 0 := by
    intro hzero
    have hone : DC * (X : ℂ) = 1 := (sub_eq_zero.mp hzero).symm
    rw [hone, norm_one] at hDCX_lt
    norm_num at hDCX_lt
  have hACgeom : HasSum (fun k : ℕ => AC * (AC * (X : ℂ)) ^ k)
      (AC * (1 - AC * (X : ℂ))⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hACX_lt).mul_left AC
  have hBCgeom : HasSum (fun k : ℕ => BC * (BC * (X : ℂ)) ^ k)
      (BC * (1 - BC * (X : ℂ))⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hBCX_lt).mul_left BC
  have hCCgeom : HasSum (fun k : ℕ => CC * (CC * (X : ℂ)) ^ k)
      (CC * (1 - CC * (X : ℂ))⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hCCX_lt).mul_left CC
  have hDCgeom : HasSum (fun k : ℕ => DC * (DC * (X : ℂ)) ^ k)
      (DC * (1 - DC * (X : ℂ))⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hDCX_lt).mul_left DC
  have hcomb : HasSum (fun k : ℕ => AC * (AC * (X : ℂ)) ^ k + BC * (BC * (X : ℂ)) ^ k -
        CC * (CC * (X : ℂ)) ^ k - DC * (DC * (X : ℂ)) ^ k)
      (AC * (1 - AC * (X : ℂ))⁻¹ + BC * (1 - BC * (X : ℂ))⁻¹ -
        CC * (1 - CC * (X : ℂ))⁻¹ - DC * (1 - DC * (X : ℂ))⁻¹) := by
    have h12 := HasSum.add hACgeom hBCgeom
    have h123 := HasSum.sub h12 hCCgeom
    exact HasSum.sub h123 hDCgeom
  have hdiv : HasSum (fun k : ℕ => (AC * (AC * (X : ℂ)) ^ k + BC * (BC * (X : ℂ)) ^ k -
        CC * (CC * (X : ℂ)) ^ k - DC * (DC * (X : ℂ)) ^ k) / Δ)
      ((1 / Δ) * (AC * (1 - AC * (X : ℂ))⁻¹ + BC * (1 - BC * (X : ℂ))⁻¹ -
        CC * (1 - CC * (X : ℂ))⁻¹ - DC * (1 - DC * (X : ℂ))⁻¹)) := by
    have h := hcomb.mul_left (1 / Δ)
    refine h.congr_fun (fun k => ?_)
    rw [div_eq_mul_inv]
    ring
  have hfrac := complex_partial_fraction_identity (AC := AC) (BC := BC) (CC := CC)
    (DC := DC) (Δ := Δ) hΔ_eq hACBC hCCDC (X : ℂ) h1 h2 h3 h4 hΔ_ne
  have hfrac' : (1 / Δ) * (AC * (1 - AC * (X : ℂ))⁻¹ + BC * (1 - BC * (X : ℂ))⁻¹ -
        CC * (1 - CC * (X : ℂ))⁻¹ - DC * (1 - DC * (X : ℂ))⁻¹) =
      (1 - (X : ℂ) ^ 2) / ((1 - AC * (X : ℂ)) * (1 - BC * (X : ℂ)) *
        (1 - CC * (X : ℂ)) * (1 - DC * (X : ℂ))) := by
    rw [hfrac]
    simp only [div_eq_mul_inv]
  have hdiv' : HasSum (fun k : ℕ => (AC * (AC * (X : ℂ)) ^ k + BC * (BC * (X : ℂ)) ^ k -
        CC * (CC * (X : ℂ)) ^ k - DC * (DC * (X : ℂ)) ^ k) / Δ)
      ((1 - (X : ℂ) ^ 2) / ((1 - AC * (X : ℂ)) * (1 - BC * (X : ℂ)) *
        (1 - CC * (X : ℂ)) * (1 - DC * (X : ℂ)))) := by
    rw [← hfrac']
    exact hdiv
  have hterm : ∀ k : ℕ, (↑(‖u k‖ ^ 2) : ℂ) * (X : ℂ) ^ k =
      (AC * (AC * (X : ℂ)) ^ k + BC * (BC * (X : ℂ)) ^ k -
        CC * (CC * (X : ℂ)) ^ k - DC * (DC * (X : ℂ)) ^ k) / Δ := by
    intro k
    have h := normSq_closed_form hsum hprod hne hu0 hu1 hrec k
    have h' : (↑(‖u k‖ ^ 2) : ℂ) =
        (AC ^ (k + 1) + BC ^ (k + 1) - CC ^ (k + 1) - DC ^ (k + 1)) / Δ := by
      simpa [AC, BC, CC, DC, Δ] using h
    rw [h']
    simp only [mul_pow]
    field_simp [hΔ_ne]
    ring
  have hS_complex_has : HasSum (fun k : ℕ => (↑(‖u k‖ ^ 2) : ℂ) * (X : ℂ) ^ k)
      ((1 - (X : ℂ) ^ 2) / ((1 - AC * (X : ℂ)) * (1 - BC * (X : ℂ)) *
        (1 - CC * (X : ℂ)) * (1 - DC * (X : ℂ)))) :=
    hdiv'.congr_fun hterm
  have hS_complex : (↑(∑' k : ℕ, ‖u k‖ ^ 2 * X ^ k) : ℂ) =
      (1 - (X : ℂ) ^ 2) / ((1 - AC * (X : ℂ)) * (1 - BC * (X : ℂ)) *
        (1 - CC * (X : ℂ)) * (1 - DC * (X : ℂ))) := by
    rw [Complex.ofReal_tsum, ← hS_complex_has.tsum_eq]
    apply tsum_congr
    intro k
    push_cast
    ring
  let S : ℝ := ∑' k : ℕ, ‖u k‖ ^ 2 * X ^ k
  let P : ℂ := (1 - AC * (X : ℂ)) * (1 - BC * (X : ℂ)) *
    (1 - CC * (X : ℂ)) * (1 - DC * (X : ℂ))
  let Preal : ℝ := (1 - A * X) * (1 - B * X) * (1 - c * X + X ^ 2)
  have hS_complex' : (↑S : ℂ) = (1 - (X : ℂ) ^ 2) / P := by
    simpa [S, P] using hS_complex
  have hAC_repr : AC = (A : ℂ) := by
    dsimp [AC, A]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hBC_repr : BC = (B : ℂ) := by
    dsimp [BC, B]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hDC_star : DC = star CC := by
    dsimp [DC, CC]
    simp [map_mul]
  have hCCmul_one : CC * star CC = 1 := by
    have h := Complex.mul_conj CC
    rw [Complex.normSq_eq_norm_sq, hCC_norm] at h
    norm_num at h
    exact h
  have hCCadd : CC + star CC = (c : ℂ) := by
    apply Complex.ext
    · simp [c, Complex.add_re, Complex.conj_re]; ring
    · simp [Complex.add_im, Complex.conj_im]
  have hpair : (1 - CC * (X : ℂ)) * (1 - DC * (X : ℂ)) =
      (1 - (c : ℂ) * (X : ℂ) + (X : ℂ) ^ 2) := by
    rw [hDC_star]
    calc (1 - CC * (X : ℂ)) * (1 - star CC * (X : ℂ))
        = 1 - (CC + star CC) * (X : ℂ) + (CC * star CC) * (X : ℂ) ^ 2 := by ring
      _ = 1 - (c : ℂ) * (X : ℂ) + (X : ℂ) ^ 2 := by rw [hCCadd, hCCmul_one]; ring
  have hPreal_complex : P = (Preal : ℂ) := by
    dsimp [P, Preal]
    rw [hAC_repr, hBC_repr]
    have hcast : (((1 - A * X) * (1 - B * X) * (1 - c * X + X ^ 2) : ℝ) : ℂ) =
        (1 - (A : ℂ) * (X : ℂ)) * (1 - (B : ℂ) * (X : ℂ)) *
          (1 - (c : ℂ) * (X : ℂ) + (X : ℂ) ^ 2) := by
      push_cast
      ring
    rw [hcast]
    rw [← hpair]
    ring
  have hAX_lt : A * X < 1 := by
    have hle : A * X ≤ (p : ℝ) * X := mul_le_mul_of_nonneg_right hA_le hX0
    linarith
  have hBX_lt : B * X < 1 := by
    have hle : B * X ≤ (p : ℝ) * X := mul_le_mul_of_nonneg_right hB_le hX0
    linarith
  have h1AX : 0 < 1 - A * X := by linarith
  have h1BX : 0 < 1 - B * X := by linarith
  have hc_le_two : c ≤ 2 := by
    dsimp [c]
    have hre : CC.re ≤ ‖CC‖ := Complex.re_le_norm CC
    rw [hCC_norm] at hre
    linarith
  have hpair_pos : 0 < 1 - c * X + X ^ 2 := by
    have hcX : c * X ≤ 2 * X := mul_le_mul_of_nonneg_right hc_le_two hX0
    have hsq : 0 < (1 - X) ^ 2 := by nlinarith [hX_lt_one]
    nlinarith [hcX, hsq]
  have hPreal_pos : 0 < Preal := by
    dsimp [Preal]
    exact mul_pos (mul_pos h1AX h1BX) hpair_pos
  have hP_ne : P ≠ 0 := by
    rw [hPreal_complex]
    exact Complex.ofReal_ne_zero.mpr hPreal_pos.ne'
  have hS_summ : Summable (fun k : ℕ => ‖u k‖ ^ 2 * X ^ k) := hconv X hX0 hXp
  have hS_ge_one : 1 ≤ S := by
    have h := hS_summ.sum_le_tsum ({0} : Finset ℕ)
      (fun k _ => mul_nonneg (sq_nonneg _) (pow_nonneg hX0 k))
    simpa [S, hu0] using h
  have hS_pos : 0 < S := by linarith
  have h1X2 : 0 < 1 - X ^ 2 := by nlinarith [hX0, hX_lt_one]
  have hSP_complex : (↑S : ℂ) * P = 1 - (X : ℂ) ^ 2 := by
    rw [hS_complex']
    field_simp [hP_ne]
  have hSP_real : S * Preal = 1 - X ^ 2 := by
    have h1 : ((S * Preal : ℝ) : ℂ) = (↑S : ℂ) * P := by
      rw [hPreal_complex]
      push_cast
      ring
    have h2 : ((1 - X ^ 2 : ℝ) : ℂ) = 1 - (X : ℂ) ^ 2 := by push_cast; ring
    apply Complex.ofReal_inj.mp
    rw [h1, h2, hSP_complex]
  have hlog_main : Real.log (1 / (1 - X ^ 2)) + Real.log S = -Real.log Preal := by
    have hS_eq_quot : S = (1 - X ^ 2) / Preal := by
      rw [eq_div_iff hPreal_pos.ne']
      exact hSP_real
    have hlogS : Real.log S = Real.log (1 - X ^ 2) - Real.log Preal := by
      rw [hS_eq_quot, Real.log_div h1X2.ne' hPreal_pos.ne']
    calc Real.log (1 / (1 - X ^ 2)) + Real.log S
        = -Real.log (1 - X ^ 2) + (Real.log (1 - X ^ 2) - Real.log Preal) := by
            rw [hlogS, one_div, Real.log_inv]
      _ = -Real.log Preal := by ring
  have hlog_complex : HasSum (fun n : ℕ =>
      (AC * (X : ℂ)) ^ n / n + (BC * (X : ℂ)) ^ n / n +
        (CC * (X : ℂ)) ^ n / n + (DC * (X : ℂ)) ^ n / n)
      (-Complex.log (1 - AC * (X : ℂ)) - Complex.log (1 - BC * (X : ℂ)) -
        Complex.log (1 - CC * (X : ℂ)) - Complex.log (1 - DC * (X : ℂ))) := by
    have hA := Complex.hasSum_taylorSeries_neg_log hACX_lt
    have hB := Complex.hasSum_taylorSeries_neg_log hBCX_lt
    have hC := Complex.hasSum_taylorSeries_neg_log hCCX_lt
    have hD := Complex.hasSum_taylorSeries_neg_log hDCX_lt
    have h12 := HasSum.add hA hB
    have h123 := HasSum.add h12 hC
    exact HasSum.add h123 hD
  have h1AC : 1 - AC * (X : ℂ) = ((1 - A * X : ℝ) : ℂ) := by
    rw [hAC_repr]; push_cast; ring
  have h1BC : 1 - BC * (X : ℂ) = ((1 - B * X : ℝ) : ℂ) := by
    rw [hBC_repr]; push_cast; ring
  have h1DC_star : 1 - DC * (X : ℂ) = star (1 - CC * (X : ℂ)) := by
    rw [hDC_star]
    simp
  have hnorm_eq : ‖1 - DC * (X : ℂ)‖ = ‖1 - CC * (X : ℂ)‖ := by
    rw [h1DC_star]
    simpa using Complex.norm_conj (1 - CC * (X : ℂ))
  have hpair_norm : 1 - c * X + X ^ 2 = ‖1 - CC * (X : ℂ)‖ ^ 2 := by
    have hmul : (1 - CC * (X : ℂ)) * (1 - DC * (X : ℂ)) =
        (↑(‖1 - CC * (X : ℂ)‖ ^ 2) : ℂ) := by
      rw [h1DC_star]
      have h := Complex.mul_conj (1 - CC * (X : ℂ))
      rw [Complex.normSq_eq_norm_sq] at h
      exact h
    have hpair_cast : ((1 - c * X + X ^ 2 : ℝ) : ℂ) =
        1 - (c : ℂ) * (X : ℂ) + (X : ℂ) ^ 2 := by push_cast; ring
    have hcast : ((1 - c * X + X ^ 2 : ℝ) : ℂ) = (↑(‖1 - CC * (X : ℂ)‖ ^ 2) : ℂ) := by
      rw [hpair_cast, ← hpair]
      exact hmul
    exact Complex.ofReal_inj.mp hcast
  have hpair_log : Real.log (1 - c * X + X ^ 2) = 2 * Real.log ‖1 - CC * (X : ℂ)‖ := by
    rw [hpair_norm, Real.log_pow]
    norm_num
  have hlogPreal : Real.log Preal = Real.log (1 - A * X) + Real.log (1 - B * X) +
      Real.log (1 - c * X + X ^ 2) := by
    dsimp [Preal]
    rw [Real.log_mul (mul_pos h1AX h1BX).ne' hpair_pos.ne',
      Real.log_mul h1AX.ne' h1BX.ne']
  have hT_re : (-Complex.log (1 - AC * (X : ℂ)) - Complex.log (1 - BC * (X : ℂ)) -
        Complex.log (1 - CC * (X : ℂ)) - Complex.log (1 - DC * (X : ℂ))).re =
      -Real.log Preal := by
    have hACre : (Complex.log (1 - AC * (X : ℂ))).re = Real.log (1 - A * X) := by
      rw [h1AC, Complex.log_ofReal_re]
    have hBCre : (Complex.log (1 - BC * (X : ℂ))).re = Real.log (1 - B * X) := by
      rw [h1BC, Complex.log_ofReal_re]
    have hCCre : (Complex.log (1 - CC * (X : ℂ))).re = Real.log ‖1 - CC * (X : ℂ)‖ :=
      Complex.log_re _
    have hDCre : (Complex.log (1 - DC * (X : ℂ))).re = Real.log ‖1 - CC * (X : ℂ)‖ := by
      rw [Complex.log_re, hnorm_eq]
    simp only [Complex.sub_re, Complex.neg_re]
    rw [hACre, hBCre, hCCre, hDCre, hlogPreal, hpair_log]
    ring
  have hterm_re : ∀ n : ℕ, (((AC * (X : ℂ)) ^ n / n + (BC * (X : ℂ)) ^ n / n +
        (CC * (X : ℂ)) ^ n / n + (DC * (X : ℂ)) ^ n / n)).re =
      ‖α ^ n + β ^ n‖ ^ 2 * X ^ n / n := by
    intro n
    have hcoeff := complex_power_sum_coeff α β n
    have hcomplex : (AC * (X : ℂ)) ^ n / n + (BC * (X : ℂ)) ^ n / n +
        (CC * (X : ℂ)) ^ n / n + (DC * (X : ℂ)) ^ n / n =
        (↑(‖α ^ n + β ^ n‖ ^ 2) * (X : ℂ) ^ n) / n := by
      dsimp [AC, BC, CC, DC]
      calc (α * star α * (X : ℂ)) ^ n / n + (β * star β * (X : ℂ)) ^ n / n +
            (α * star β * (X : ℂ)) ^ n / n + (star α * β * (X : ℂ)) ^ n / n
          = ((α * star α) ^ n + (β * star β) ^ n + (α * star β) ^ n +
              (star α * β) ^ n) * (X : ℂ) ^ n / n := by
              simp only [mul_pow]
              ring
        _ = (↑(‖α ^ n + β ^ n‖ ^ 2) * (X : ℂ) ^ n) / n := by rw [hcoeff]
    rw [hcomplex]
    have hof : (↑(‖α ^ n + β ^ n‖ ^ 2) * (X : ℂ) ^ n) / (n : ℂ) =
        ((‖α ^ n + β ^ n‖ ^ 2 * X ^ n / n : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hof, Complex.ofReal_re]
  have hlog_real_has : HasSum (fun n : ℕ => ‖α ^ n + β ^ n‖ ^ 2 * X ^ n / n)
      (-Real.log Preal) := by
    have h := Complex.hasSum_re hlog_complex
    rw [hT_re] at h
    exact h.congr_fun (fun n => (hterm_re n).symm)
  have hfinal_le : ‖a‖ ^ 2 * X ≤ -Real.log Preal := by
    rw [← hlog_real_has.tsum_eq]
    have hle := hlog_real_has.summable.sum_le_tsum ({1} : Finset ℕ)
      (fun n _ => by
        have h1 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        exact div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hX0 n)) h1)
    simpa [Finset.sum_singleton, hsum] using hle
  change ‖a‖ ^ 2 * X ≤ Real.log (1 / (1 - X ^ 2)) + Real.log S
  rw [hlog_main]
  exact hfinal_le

lemma norm_dirichletCharacter_apply_prime_eq_one {M : ℕ} (ψ : DirichletCharacter ℂ M)
    {p : ℕ} (hp : p.Prime) (h : ¬ p ∣ M) : ‖ψ (p : ZMod M)‖ = 1 := by
  have hc : Nat.Coprime p M := (Nat.Prime.coprime_iff_not_dvd hp).mpr h
  have := ψ.unit_norm_eq_one (ZMod.unitOfCoprime p hc)
  simpa [ZMod.coe_unitOfCoprime] using this

lemma exists_s0_rpow_ge {p : ℕ} (hp2 : 2 ≤ p) {X : ℝ} (hX0 : 0 ≤ X)
    (hXp : X < 1 / (p : ℝ)) :
    ∃ s0 : ℝ, 1 < s0 ∧ s0 < 2 ∧ X ≤ (p : ℝ) ^ (-s0) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hp2)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hp2)
  rcases eq_or_lt_of_le hX0 with rfl | hXpos
  · refine ⟨(3 : ℝ) / 2, by norm_num, by norm_num, ?_⟩
    exact Real.rpow_nonneg hp_pos.le _
  · set pR : ℝ := (p : ℝ)
    have hpR_pos : 0 < pR := by dsimp [pR]; exact hp_pos
    have hpR_gt1 : 1 < pR := by dsimp [pR]; exact hp1
    have hlogp_pos : 0 < Real.log pR := Real.log_pos hpR_gt1
    have h1X_pos : 0 < 1 / X := one_div_pos.mpr hXpos
    have hp_lt : pR < 1 / X := by
      have hpx : pR * X < 1 := by
        have h := hXp
        dsimp [pR]
        have := mul_lt_mul_of_pos_left h hp_pos
        have h1 : (p : ℝ) * (1 / (p : ℝ)) = 1 := by field_simp
        rwa [h1] at this
      exact (lt_div_iff₀ hXpos).mpr hpx
    have hlogp_lt : Real.log pR < Real.log (1 / X) := Real.log_lt_log hpR_pos hp_lt
    set L : ℝ := Real.log (1 / X) / Real.log pR
    have hL1 : 1 < L := by
      dsimp [L]
      rw [lt_div_iff₀ hlogp_pos]
      simpa using hlogp_lt
    have hpL_eq : pR ^ (-L) = X := by
      rw [Real.rpow_def_of_pos hpR_pos, ← Real.exp_log hXpos]
      congr 1
      have hLval : L = -Real.log X / Real.log pR := by
        dsimp [L]
        rw [one_div, Real.log_inv]
      rw [hLval]
      field_simp [hlogp_pos.ne']
    by_cases hL2 : L < 2
    · refine ⟨L, hL1, hL2, ?_⟩
      exact le_of_eq hpL_eq.symm
    · have hL2' : 2 ≤ L := le_of_not_gt hL2
      have hlog_ge : Real.log (pR ^ 2) ≤ Real.log (1 / X) := by
        have h1 : 2 * Real.log pR ≤ Real.log (1 / X) := by
          have h := (le_div_iff₀ hlogp_pos).mp hL2'
          simpa [one_mul] using h
        rw [Real.log_pow]
        simpa [mul_comm] using h1
      have hle : pR ^ 2 ≤ 1 / X :=
        (Real.log_le_log_iff (by positivity) h1X_pos).mp hlog_ge
      have hX_le_inv2 : X ≤ 1 / pR ^ 2 := by
        have hsq_pos : 0 < pR ^ 2 := by positivity
        rw [le_div_iff₀ hsq_pos]
        have hmul := mul_le_mul_of_nonneg_right hle hXpos.le
        have h1 : (1 / X) * X = 1 := by field_simp
        have hmul' : pR ^ 2 * X ≤ 1 := by rwa [h1] at hmul
        simpa [mul_comm] using hmul' 
      have hneg2 : pR ^ (-2 : ℝ) = 1 / pR ^ 2 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg hpR_pos.le, Real.rpow_natCast, one_div]
      have hpow_le : pR ^ (-2 : ℝ) ≤ pR ^ (-((3 : ℝ) / 2)) := by
        apply Real.rpow_le_rpow_of_exponent_le hpR_gt1.le
        norm_num
      refine ⟨(3 : ℝ) / 2, by norm_num, by norm_num, ?_⟩
      calc X ≤ 1 / pR ^ 2 := hX_le_inv2
        _ = pR ^ (-2 : ℝ) := hneg2.symm
        _ ≤ pR ^ (-((3 : ℝ) / 2)) := hpow_le
        _ = (p : ℝ) ^ (-((3 : ℝ) / 2)) := by dsimp [pR]

lemma summable_prime_pow_of_global {a : ℕ → ℂ} {p : ℕ} (hp2 : 2 ≤ p)
    (hglob : ∀ s : ℝ, 1 < s → s < 2 →
      Summable (fun n : ℕ => ‖a n‖ ^ 2 * (n : ℝ) ^ (-s)))
    {X : ℝ} (hX0 : 0 ≤ X) (hXp : X < 1 / (p : ℝ)) :
    Summable (fun k : ℕ => ‖a (p ^ k)‖ ^ 2 * X ^ k) := by
  obtain ⟨s0, hs01, hs02, hX_le⟩ := exists_s0_rpow_ge hp2 hX0 hXp
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hp2)
  have hpow_eq : ∀ k : ℕ, (((p ^ k : ℕ) : ℝ) ^ (-s0)) = ((p : ℝ) ^ (-s0)) ^ k := by
    intro k
    calc (((p ^ k : ℕ) : ℝ)) ^ (-s0)
        = ((p : ℝ) ^ k) ^ (-s0) := by push_cast; ring
      _ = ((p : ℝ) ^ (k : ℝ)) ^ (-s0) := by rw [Real.rpow_natCast]
      _ = (p : ℝ) ^ ((k : ℝ) * (-s0)) := by rw [← Real.rpow_mul hp_pos.le]
      _ = (p : ℝ) ^ ((-s0) * (k : ℝ)) := by congr 1; ring
      _ = ((p : ℝ) ^ (-s0)) ^ (k : ℝ) := by rw [Real.rpow_mul hp_pos.le]
      _ = ((p : ℝ) ^ (-s0)) ^ k := by rw [Real.rpow_natCast]
  have hsub : Summable (fun k : ℕ => ‖a (p ^ k)‖ ^ 2 * ((p : ℝ) ^ (-s0)) ^ k) := by
    have h := (hglob s0 hs01 hs02).comp_injective (Nat.pow_right_injective hp2)
    refine h.congr (fun k => ?_)
    simp only [Function.comp_apply]
    rw [hpow_eq k]
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (pow_nonneg hX0 k)) ?_ hsub
  intro k
  have hXpow : X ^ k ≤ ((p : ℝ) ^ (-s0)) ^ k := pow_le_pow_left₀ hX0 hX_le k
  exact mul_le_mul_of_nonneg_left hXpow (sq_nonneg _)

lemma local_ineq
    {a ε : ℂ} {p : ℕ} (hp2 : 2 ≤ p) (hε : ‖ε‖ = 1)
    {u : ℕ → ℂ} (hu0 : u 0 = 1) (hu1 : u 1 = a)
    (hrec : ∀ k : ℕ, u (k + 2) = a * u (k + 1) - ε * u k)
    (hconv : ∀ X : ℝ, 0 ≤ X → X < 1 / (p : ℝ) →
      Summable (fun k : ℕ => ‖u k‖ ^ 2 * X ^ k))
    {X : ℝ} (hX0 : 0 ≤ X) (hXp : X < 1 / (p : ℝ)) :
    ‖a‖ ^ 2 * X ≤ Real.log (1 / (1 - X ^ 2)) +
      Real.log (∑' k : ℕ, ‖u k‖ ^ 2 * X ^ k) := by
  obtain ⟨α, β, hsum, hprod⟩ := exists_quadratic_roots a ε
  by_cases hne : α = β
  · subst β
    exact local_ineq_diag hp2 hε hsum hprod hu0 hu1 hrec hX0 hXp
  · exact local_ineq_of_ne hp2 hε hu0 hu1 hrec hconv hsum hprod hne hX0 hXp

lemma nat_pow_rpow_pow {p : ℕ} (hp2 : 2 ≤ p) (z : ℝ) (k : ℕ) :
    (((p ^ k : ℕ) : ℝ) ^ z) = ((p : ℝ) ^ z) ^ k := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hp2)
  calc (((p ^ k : ℕ) : ℝ)) ^ z
      = ((p : ℝ) ^ k) ^ z := by push_cast; ring
    _ = ((p : ℝ) ^ (k : ℝ)) ^ z := by rw [Real.rpow_natCast]
    _ = (p : ℝ) ^ ((k : ℝ) * z) := by rw [← Real.rpow_mul hp_pos.le]
    _ = (p : ℝ) ^ (z * (k : ℝ)) := by congr 1; ring
    _ = ((p : ℝ) ^ z) ^ (k : ℝ) := by rw [Real.rpow_mul hp_pos.le]
    _ = ((p : ℝ) ^ z) ^ k := by rw [Real.rpow_natCast]

lemma prod_inv_one_sub_le_zeta_two {s : ℝ} (hs : 1 < s) (sF : Finset ℕ)
    (hprime : ∀ p ∈ sF, p.Prime) :
    ∏ p ∈ sF, (1 - (p : ℝ) ^ (-(2 * s)))⁻¹ ≤ Real.pi ^ 2 / 6 := by
  let h : ℕ → ℝ := fun n => (n : ℝ) ^ (-(2 * s))
  have h_nonneg : ∀ n : ℕ, 0 ≤ h n := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h0 : h 0 = 0 := by
    dsimp [h]
    rw [Nat.cast_zero]
    exact Real.zero_rpow (by linarith : -(2 * s) ≠ 0)
  have h1 : h 1 = 1 := by
    dsimp [h]
    norm_num
  have hmul_h : ∀ {m n : ℕ}, Nat.Coprime m n → h (m * n) = h m * h n := by
    intro m n _
    dsimp [h]
    push_cast
    rw [Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  have h_le_zeta : ∀ n : ℕ, h n ≤ 1 / (n : ℝ) ^ 2 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp [h, Real.zero_rpow (by linarith : -(2 * s) ≠ 0)]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
      calc h n = (n : ℝ) ^ (-(2 * s)) := rfl
        _ ≤ (n : ℝ) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ = 1 / (n : ℝ) ^ 2 := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_natCast, one_div]
  have hsum_le : Summable h :=
    Summable.of_nonneg_of_le h_nonneg h_le_zeta hasSum_zeta_two.summable
  have hsum_norm : Summable (fun n : ℕ => ‖h n‖) := by
    refine hsum_le.congr (fun n => ?_)
    exact (Real.norm_of_nonneg (h_nonneg n)).symm
  have heuler := EulerProduct.prod_filter_prime_tsum_eq_tsum_factoredNumbers
    (f := h) h1 hmul_h hsum_norm sF
  have hfilter : sF.filter Nat.Prime = sF := Finset.filter_true_of_mem hprime
  rw [hfilter] at heuler
  have hlocal : ∀ p ∈ sF, (∑' n : ℕ, h (p ^ n)) =
      (1 - (p : ℝ) ^ (-(2 * s)))⁻¹ := by
    intro p hp
    have hp2 : 2 ≤ p := (hprime p hp).two_le
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hp2)
    have hp_gt1 : (1 : ℝ) < p := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hp2)
    have hr_nonneg : 0 ≤ (p : ℝ) ^ (-(2 * s)) := Real.rpow_nonneg hp_pos.le _
    have hr_lt : (p : ℝ) ^ (-(2 * s)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
    have hterm_eq : ∀ n : ℕ, h (p ^ n) = ((p : ℝ) ^ (-(2 * s))) ^ n := by
      intro n
      dsimp [h]
      exact nat_pow_rpow_pow hp2 (-(2 * s)) n
    rw [← (hasSum_geometric_of_lt_one hr_nonneg hr_lt).tsum_eq]
    exact tsum_congr (fun n => hterm_eq n)
  have heuler2 : (∏ p ∈ sF, (1 - (p : ℝ) ^ (-(2 * s)))⁻¹) =
      ∑' m : Nat.factoredNumbers sF, h m := by
    rw [← heuler]
    exact Finset.prod_congr rfl (fun p hp => (hlocal p hp).symm)
  have hfac_le : (∑' m : Nat.factoredNumbers sF, h m) ≤ ∑' n : ℕ, h n :=
    Summable.tsum_le_tsum_of_inj (fun m : Nat.factoredNumbers sF => (m : ℕ))
      Subtype.coe_injective (fun c _ => h_nonneg c) (fun m => le_rfl)
      (hsum_le.comp_injective Subtype.coe_injective) hsum_le
  have hzeta_le : (∑' n : ℕ, h n) ≤ Real.pi ^ 2 / 6 := by
    calc (∑' n : ℕ, h n) ≤ ∑' n : ℕ, (1 / (n : ℝ) ^ 2) :=
          hsum_le.tsum_le_tsum h_le_zeta hasSum_zeta_two.summable
      _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  calc ∏ p ∈ sF, (1 - (p : ℝ) ^ (-(2 * s)))⁻¹
      = ∑' m : Nat.factoredNumbers sF, h m := heuler2
    _ ≤ ∑' n : ℕ, h n := hfac_le
    _ ≤ Real.pi ^ 2 / 6 := hzeta_le

lemma prod_local_series_le_global {N : ℕ} [NeZero N]
    {ε : DirichletCharacter ℂ N} {f : CuspForm (Gamma1 N) 1}
    (hf₁ : ModularFormClass.qCoeff f 1 = 1)
    (hT : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ n : ℕ,
        ModularFormClass.qCoeff f (p * n) +
            ε (p : ZMod N) * (if p ∣ n then ModularFormClass.qCoeff f (n / p) else 0) =
          ModularFormClass.qCoeff f p * ModularFormClass.qCoeff f n)
    {s : ℝ} (hs : 1 < s)
    (hglob : Summable (fun n : ℕ =>
      ‖ModularFormClass.qCoeff f n‖ ^ 2 * (n : ℝ) ^ (-s)))
    (sF : Finset ℕ) (hprime : ∀ p ∈ sF, p.Prime) (hgoodN : ∀ p ∈ sF, ¬ p ∣ N) :
    (∏ p ∈ sF, (∑' k : ℕ,
        ‖ModularFormClass.qCoeff f (p ^ k)‖ ^ 2 * ((p : ℝ) ^ (-s)) ^ k)) ≤
      ∑' n : ℕ, ‖ModularFormClass.qCoeff f n‖ ^ 2 * (n : ℝ) ^ (-s) := by
  classical
  let g : ℕ → ℝ := fun n => ‖ModularFormClass.qCoeff f n‖ ^ 2 * (n : ℝ) ^ (-s)
  let good : ℕ → Prop := fun n => ∀ p : ℕ, p.Prime → p ∣ n → ¬ p ∣ N
  let an : ℕ → ℝ := fun n => if good n then g n else 0
  have hg_nonneg : ∀ n : ℕ, 0 ≤ g n := fun n =>
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have han_nonneg : ∀ n : ℕ, 0 ≤ an n := by
    intro n
    dsimp [an]
    split_ifs
    · exact hg_nonneg n
    · exact le_rfl
  have han_le_g : ∀ n : ℕ, an n ≤ g n := by
    intro n
    dsimp [an]
    split_ifs with h
    · exact le_rfl
    · exact hg_nonneg n
  have han_summ : Summable an :=
    Summable.of_nonneg_of_le han_nonneg han_le_g hglob
  have han_norm_summ : Summable (fun n : ℕ => ‖an n‖) := by
    refine han_summ.congr (fun n => ?_)
    exact (Real.norm_of_nonneg (han_nonneg n)).symm
  have hgood1 : good 1 := by
    intro p hp hdiv
    exact absurd hdiv hp.not_dvd_one
  have han1 : an 1 = 1 := by
    dsimp [an, g]
    rw [ite_eq_left hgood1]
    simp [hf₁]
  have han0 : an 0 = 0 := by
    by_cases h : good 0
    · simp [an, h, g, Real.zero_rpow (by linarith : -s ≠ 0)]
    · simp [an, h]
  have han_mul : ∀ {m n : ℕ}, Nat.Coprime m n → an (m * n) = an m * an n := by
    intro m n hmn
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp [han0]
    by_cases hgoodmn : good (m * n)
    · have hgoodm : good m := fun p hp hp_m => hgoodmn p hp (dvd_mul_of_dvd_left hp_m n)
      have hgoodn : good n := fun p hp hp_n => hgoodmn p hp (dvd_mul_of_dvd_right hp_n m)
      have hqmul := qCoeff_mul_of_coprime (f := f) hf₁ hT m n hmn (ne_of_gt hnpos) hgoodm hgoodn
      have han_mn : an (m * n) = g (m * n) := by simp [an, hgoodmn]
      have han_m : an m = g m := by simp [an, hgoodm]
      have han_n : an n = g n := by simp [an, hgoodn]
      rw [han_mn, han_m, han_n]
      dsimp [g]
      rw [hqmul, norm_mul, mul_pow, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
      ring
    · have han_mn : an (m * n) = 0 := by simp [an, hgoodmn]
      have hgood_mul : good m → good n → good (m * n) := by
        intro hm hn p hp hpdiv
        rcases hp.dvd_mul.mp hpdiv with hpm | hpn
        · exact hm p hp hpm
        · exact hn p hp hpn
      by_cases hgm : good m
      · by_cases hgn : good n
        · exact absurd (hgood_mul hgm hgn) hgoodmn
        · have hann : an n = 0 := by simp [an, hgn]
          rw [han_mn, hann, mul_zero]
      · have hanm : an m = 0 := by simp [an, hgm]
        rw [han_mn, hanm, zero_mul]
  have heuler := EulerProduct.prod_filter_prime_tsum_eq_tsum_factoredNumbers
    (f := an) han1 han_mul han_norm_summ sF
  have hfilter : sF.filter Nat.Prime = sF := Finset.filter_true_of_mem hprime
  rw [hfilter] at heuler
  have hlocal : ∀ p ∈ sF, (∑' k : ℕ, an (p ^ k)) =
      ∑' k : ℕ, ‖ModularFormClass.qCoeff f (p ^ k)‖ ^ 2 * ((p : ℝ) ^ (-s)) ^ k := by
    intro p hp
    have hp2 : 2 ≤ p := (hprime p hp).two_le
    have hpN : ¬ p ∣ N := hgoodN p hp
    have hgood_pow : ∀ k : ℕ, good (p ^ k) := by
      intro k q hq hqdiv
      have hqp : q = p := Nat.prime_eq_prime_of_dvd_pow hq (hprime p hp) hqdiv
      rw [hqp]
      exact hpN
    apply tsum_congr
    intro k
    have hgoodk := hgood_pow k
    dsimp [an, g]
    rw [ite_eq_left hgoodk]
    rw [nat_pow_rpow_pow hp2 (-s) k]
  have heuler2 : (∏ p ∈ sF, (∑' k : ℕ,
        ‖ModularFormClass.qCoeff f (p ^ k)‖ ^ 2 * ((p : ℝ) ^ (-s)) ^ k)) =
      ∑' m : Nat.factoredNumbers sF, an m := by
    rw [← heuler]
    exact Finset.prod_congr rfl (fun p hp => (hlocal p hp).symm)
  have hfac_le : (∑' m : Nat.factoredNumbers sF, an m) ≤ ∑' n : ℕ, an n :=
    Summable.tsum_le_tsum_of_inj (fun m : Nat.factoredNumbers sF => (m : ℕ))
      Subtype.coe_injective (fun c _ => han_nonneg c) (fun m => le_rfl)
      (han_summ.comp_injective Subtype.coe_injective) han_summ
  have hle_global : (∑' n : ℕ, an n) ≤ ∑' n : ℕ, g n :=
    han_summ.tsum_le_tsum han_le_g hglob
  calc (∏ p ∈ sF, (∑' k : ℕ,
        ‖ModularFormClass.qCoeff f (p ^ k)‖ ^ 2 * ((p : ℝ) ^ (-s)) ^ k))
      = ∑' m : Nat.factoredNumbers sF, an m := heuler2
    _ ≤ ∑' n : ℕ, an n := hfac_le
    _ ≤ ∑' n : ℕ, g n := hle_global

lemma finite_prime_sum_le {N : ℕ} [NeZero N]
    {ε : DirichletCharacter ℂ N} {f : CuspForm (Gamma1 N) 1}
    (hf₁ : ModularFormClass.qCoeff f 1 = 1)
    (hT : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ n : ℕ,
        ModularFormClass.qCoeff f (p * n) +
            ε (p : ZMod N) * (if p ∣ n then ModularFormClass.qCoeff f (n / p) else 0) =
          ModularFormClass.qCoeff f p * ModularFormClass.qCoeff f n)
    {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2)
    (hglob_all : ∀ s' : ℝ, 1 < s' → s' < 2 → Summable (fun n : ℕ =>
      ‖ModularFormClass.qCoeff f n‖ ^ 2 * (n : ℝ) ^ (-s')))
    {B : ℝ} (hB : 0 < B)
    (hglob_bound : (∑' n : ℕ,
      ‖ModularFormClass.qCoeff f n‖ ^ 2 * (n : ℝ) ^ (-s)) ≤ B / (s - 1))
    (sF : Finset ℕ) (hprime : ∀ p ∈ sF, p.Prime) (hgoodN : ∀ p ∈ sF, ¬ p ∣ N) :
    (∑ p ∈ sF, ‖ModularFormClass.qCoeff f p‖ ^ 2 * (p : ℝ) ^ (-s)) ≤
      Real.log (1 / (s - 1)) + (Real.log (Real.pi ^ 2 / 6) + Real.log B) := by
  have hglob_s : Summable (fun n : ℕ =>
      ‖ModularFormClass.qCoeff f n‖ ^ 2 * (n : ℝ) ^ (-s)) := hglob_all s hs1 hs2
  have hXp_of : ∀ p ∈ sF, (p : ℝ) ^ (-s) < 1 / (p : ℝ) := by
    intro p hp
    have hp2 : 2 ≤ p := (hprime p hp).two_le
    have hp_gt1 : (1 : ℝ) < p := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hp2)
    have hlt : (p : ℝ) ^ (-s) < (p : ℝ) ^ (-1 : ℝ) :=
      (Real.rpow_lt_rpow_left_iff hp_gt1).mpr (by linarith)
    have hinv : (p : ℝ) ^ (-1 : ℝ) = 1 / (p : ℝ) := by
      rw [Real.rpow_neg_one, one_div]
    rwa [hinv] at hlt
  have hloc : ∀ p ∈ sF, ‖ModularFormClass.qCoeff f p‖ ^ 2 * (p : ℝ) ^ (-s) ≤
      Real.log (1 / (1 - (p : ℝ) ^ (-(2 * s)))) +
        Real.log (∑' k : ℕ, ‖ModularFormClass.qCoeff f (p ^ k)‖ ^ 2 *
          ((p : ℝ) ^ (-s)) ^ k) := by
    intro p hp
    have hp_prime : p.Prime := hprime p hp
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hpN : ¬ p ∣ N := hgoodN p hp
    have hp_gt1 : (1 : ℝ) < p := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hp2)
    have hp_pos : (0 : ℝ) < p := by linarith
    have hX0 : 0 ≤ (p : ℝ) ^ (-s) := Real.rpow_nonneg hp_pos.le _
    have hXp : (p : ℝ) ^ (-s) < 1 / (p : ℝ) := hXp_of p hp
    have hε : ‖ε (p : ZMod N)‖ = 1 :=
      norm_dirichletCharacter_apply_prime_eq_one ε hp_prime hpN
    let u : ℕ → ℂ := fun k => ModularFormClass.qCoeff f (p ^ k)
    have hu0 : u 0 = 1 := by simp [u, hf₁]
    have hu1 : u 1 = ModularFormClass.qCoeff f p := by simp [u]
    have hrec : ∀ k : ℕ, u (k + 2) = ModularFormClass.qCoeff f p * u (k + 1) -
        ε (p : ZMod N) * u k := by
      intro k
      dsimp [u]
      rw [prime_pow_succ_succ (f := f) hT p hp_prime hpN k]
    have hconv : ∀ X : ℝ, 0 ≤ X → X < 1 / (p : ℝ) →
        Summable (fun k : ℕ => ‖u k‖ ^ 2 * X ^ k) := by
      intro X hX0 hXp
      dsimp [u]
      exact summable_prime_pow_of_global
        (a := fun n => ModularFormClass.qCoeff f n) (p := p) hp2 hglob_all hX0 hXp
    have hli := local_ineq (a := ModularFormClass.qCoeff f p)
      (ε := ε (p : ZMod N)) (p := p) hp2 hε hu0 hu1 hrec hconv hX0 hXp
    have hX2 : ((p : ℝ) ^ (-s)) ^ 2 = (p : ℝ) ^ (-(2 * s)) := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ (-s)) 2]
      rw [← Real.rpow_mul hp_pos.le]
      congr 1
      ring
    rw [hX2] at hli
    simpa [u] using hli
  have hden_pos : ∀ p ∈ sF, 0 < 1 - (p : ℝ) ^ (-(2 * s)) := by
    intro p hp
    have hp2 : 2 ≤ p := (hprime p hp).two_le
    have hp_gt1 : (1 : ℝ) < p := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hp2)
    have hlt : (p : ℝ) ^ (-(2 * s)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by nlinarith [hs1])
    linarith
  have hlocal_pos : ∀ p ∈ sF, 0 < ∑' k : ℕ,
      ‖ModularFormClass.qCoeff f (p ^ k)‖ ^ 2 * ((p : ℝ) ^ (-s)) ^ k := by
    intro p hp
    have hp2 : 2 ≤ p := (hprime p hp).two_le
    have hp_gt1 : (1 : ℝ) < p := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hp2)
    have hp_pos : (0 : ℝ) < p := by linarith
    have hX0 : 0 ≤ (p : ℝ) ^ (-s) := Real.rpow_nonneg hp_pos.le _
    have hXp : (p : ℝ) ^ (-s) < 1 / (p : ℝ) := hXp_of p hp
    have hsum := summable_prime_pow_of_global
      (a := fun n => ModularFormClass.qCoeff f n) (p := p) hp2 hglob_all hX0 hXp
    have hle := hsum.sum_le_tsum ({0} : Finset ℕ) (fun k _ =>
      mul_nonneg (sq_nonneg _) (pow_nonneg hX0 k))
    have hle1 : (1 : ℝ) ≤ ∑' k : ℕ,
        ‖ModularFormClass.qCoeff f (p ^ k)‖ ^ 2 * ((p : ℝ) ^ (-s)) ^ k := by
      simpa [hf₁] using hle
    linarith
  have hlog1 : (∑ p ∈ sF, Real.log (1 / (1 - (p : ℝ) ^ (-(2 * s))))) =
      Real.log (∏ p ∈ sF, (1 / (1 - (p : ℝ) ^ (-(2 * s))))) := by
    exact (Real.log_prod (s := sF) (f := fun p => 1 / (1 - (p : ℝ) ^ (-(2 * s))))
      (fun p hp => div_ne_zero one_ne_zero (hden_pos p hp).ne')).symm
  have hlog2 : (∑ p ∈ sF, Real.log (∑' k : ℕ,
        ‖ModularFormClass.qCoeff f (p ^ k)‖ ^ 2 * ((p : ℝ) ^ (-s)) ^ k)) =
      Real.log (∏ p ∈ sF, (∑' k : ℕ,
        ‖ModularFormClass.qCoeff f (p ^ k)‖ ^ 2 * ((p : ℝ) ^ (-s)) ^ k)) := by
    exact (Real.log_prod (s := sF) (f := fun p =>
      ∑' k : ℕ, ‖ModularFormClass.qCoeff f (p ^ k)‖ ^ 2 * ((p : ℝ) ^ (-s)) ^ k)
      (fun p hp => (hlocal_pos p hp).ne')).symm
  have hsum_le : (∑ p ∈ sF, ‖ModularFormClass.qCoeff f p‖ ^ 2 * (p : ℝ) ^ (-s)) ≤
      ∑ p ∈ sF, (Real.log (1 / (1 - (p : ℝ) ^ (-(2 * s)))) +
        Real.log (∑' k : ℕ, ‖ModularFormClass.qCoeff f (p ^ k)‖ ^ 2 *
          ((p : ℝ) ^ (-s)) ^ k)) :=
    Finset.sum_le_sum hloc
  have hP1_le : (∏ p ∈ sF, (1 / (1 - (p : ℝ) ^ (-(2 * s))))) ≤
      Real.pi ^ 2 / 6 := by
    have h := prod_inv_one_sub_le_zeta_two hs1 sF hprime
    simpa [one_div] using h
  have hP1_pos : 0 < ∏ p ∈ sF, (1 / (1 - (p : ℝ) ^ (-(2 * s)))) :=
    Finset.prod_pos (fun p hp => div_pos one_pos (hden_pos p hp))
  have hP2_le : (∏ p ∈ sF, (∑' k : ℕ,
        ‖ModularFormClass.qCoeff f (p ^ k)‖ ^ 2 * ((p : ℝ) ^ (-s)) ^ k)) ≤ B / (s - 1) := by
    refine (prod_local_series_le_global (f := f) hf₁ hT hs1 hglob_s sF hprime hgoodN).trans ?_
    exact hglob_bound
  have hP2_pos : 0 < ∏ p ∈ sF, (∑' k : ℕ,
      ‖ModularFormClass.qCoeff f (p ^ k)‖ ^ 2 * ((p : ℝ) ^ (-s)) ^ k) :=
    Finset.prod_pos hlocal_pos
  have hP1_log_le : Real.log (∏ p ∈ sF, (1 / (1 - (p : ℝ) ^ (-(2 * s))))) ≤
      Real.log (Real.pi ^ 2 / 6) := Real.log_le_log hP1_pos hP1_le
  have hP2_log_le : Real.log (∏ p ∈ sF, (∑' k : ℕ,
      ‖ModularFormClass.qCoeff f (p ^ k)‖ ^ 2 * ((p : ℝ) ^ (-s)) ^ k)) ≤
      Real.log (B / (s - 1)) := Real.log_le_log hP2_pos hP2_le
  have hlogBquot : Real.log (B / (s - 1)) = Real.log (1 / (s - 1)) + Real.log B := by
    have hs_pos : 0 < s - 1 := by linarith
    have h1 : Real.log (B / (s - 1)) = Real.log B - Real.log (s - 1) := by
      simpa using Real.log_div (x := B) (y := s - 1) hB.ne' (by linarith : s - 1 ≠ 0)
    have h2 : Real.log (1 / (s - 1)) = -Real.log (s - 1) := by
      rw [one_div, Real.log_inv]
    rw [h1, h2]
    ring
  calc (∑ p ∈ sF, ‖ModularFormClass.qCoeff f p‖ ^ 2 * (p : ℝ) ^ (-s))
      ≤ ∑ p ∈ sF, (Real.log (1 / (1 - (p : ℝ) ^ (-(2 * s)))) +
          Real.log (∑' k : ℕ, ‖ModularFormClass.qCoeff f (p ^ k)‖ ^ 2 *
            ((p : ℝ) ^ (-s)) ^ k)) := hsum_le
    _ = Real.log (∏ p ∈ sF, (1 / (1 - (p : ℝ) ^ (-(2 * s))))) +
          Real.log (∏ p ∈ sF, (∑' k : ℕ,
            ‖ModularFormClass.qCoeff f (p ^ k)‖ ^ 2 * ((p : ℝ) ^ (-s)) ^ k)) := by
        rw [Finset.sum_add_distrib, hlog1, hlog2]
    _ ≤ Real.log (Real.pi ^ 2 / 6) + Real.log (B / (s - 1)) :=
        add_le_add hP1_log_le hP2_log_le
    _ = Real.log (1 / (s - 1)) + (Real.log (Real.pi ^ 2 / 6) + Real.log B) := by
        rw [hlogBquot]
        ring

end DirectQCoeff

theorem DeligneSerre.exists_tsum_norm_qCoeff_sq_mul_rpow_le_log_of_weightOne_hecke_eigen
    (N : ℕ) [NeZero N] (ε : DirichletCharacter ℂ N) (f : CuspForm (Gamma1 N) 1)
    (hf₁ : ModularFormClass.qCoeff f 1 = 1)
    (hT : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ n : ℕ,
        ModularFormClass.qCoeff f (p * n) +
            ε (p : ZMod N) * (if p ∣ n then ModularFormClass.qCoeff f (n / p) else 0) =
          ModularFormClass.qCoeff f p * ModularFormClass.qCoeff f n) :
    ∃ C : ℝ, ∀ s : ℝ, 1 < s → s < 2 →
      Summable (fun p : {p : ℕ // p.Prime ∧ ¬ p ∣ N} =>
        ‖ModularFormClass.qCoeff f (p : ℕ)‖ ^ 2 * ((p : ℕ) : ℝ) ^ (-s)) ∧
      ∑' p : {p : ℕ // p.Prime ∧ ¬ p ∣ N},
          ‖ModularFormClass.qCoeff f (p : ℕ)‖ ^ 2 * ((p : ℕ) : ℝ) ^ (-s) ≤
        Real.log (1 / (s - 1)) + C := by
  classical
  obtain ⟨C₁, hC₁⟩ := DirectQCoeff.global_parseval_bound (f := f)
  let B : ℝ := max C₁ 1
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right C₁ 1)
  have hglob_all : ∀ s' : ℝ, 1 < s' → s' < 2 → Summable (fun n : ℕ =>
      ‖ModularFormClass.qCoeff f n‖ ^ 2 * (n : ℝ) ^ (-s')) :=
    fun s' hs1' hs2' => (hC₁ s' hs1' hs2').1
  refine ⟨Real.log (Real.pi ^ 2 / 6) + Real.log B, fun s hs1 hs2 => ?_⟩
  have hglob_s : Summable (fun n : ℕ =>
      ‖ModularFormClass.qCoeff f n‖ ^ 2 * (n : ℝ) ^ (-s)) := hglob_all s hs1 hs2
  have hglob_bound : (∑' n : ℕ,
      ‖ModularFormClass.qCoeff f n‖ ^ 2 * (n : ℝ) ^ (-s)) ≤ B / (s - 1) := by
    refine ((hC₁ s hs1 hs2).2).trans ?_
    exact div_le_div_of_nonneg_right (le_max_left C₁ 1) (by linarith : 0 ≤ s - 1)
  have hFinset_bound : ∀ S : Finset {p : ℕ // p.Prime ∧ ¬ p ∣ N},
      (∑ p ∈ S, ‖ModularFormClass.qCoeff f (p : ℕ)‖ ^ 2 * ((p : ℕ) : ℝ) ^ (-s)) ≤
        Real.log (1 / (s - 1)) + (Real.log (Real.pi ^ 2 / 6) + Real.log B) := by
    intro S
    let sF : Finset ℕ := S.image (fun p : {p : ℕ // p.Prime ∧ ¬ p ∣ N} => (p : ℕ))
    have hprime : ∀ q ∈ sF, q.Prime := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hpS, rfl⟩
      exact p.2.1
    have hgoodN : ∀ q ∈ sF, ¬ q ∣ N := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hpS, rfl⟩
      exact p.2.2
    have hsum_eq : (∑ p ∈ S,
          ‖ModularFormClass.qCoeff f (p : ℕ)‖ ^ 2 * ((p : ℕ) : ℝ) ^ (-s)) =
        ∑ q ∈ sF, ‖ModularFormClass.qCoeff f q‖ ^ 2 * (q : ℝ) ^ (-s) := by
      dsimp [sF]
      rw [Finset.sum_image]
      intro p _ q _ hpq
      exact Subtype.ext hpq
    rw [hsum_eq]
    exact DirectQCoeff.finite_prime_sum_le (f := f) hf₁ hT hs1 hs2 hglob_all hBpos
      hglob_bound sF hprime hgoodN
  have hnonneg : ∀ p : {p : ℕ // p.Prime ∧ ¬ p ∣ N},
      0 ≤ ‖ModularFormClass.qCoeff f (p : ℕ)‖ ^ 2 * ((p : ℕ) : ℝ) ^ (-s) := by
    intro p
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hsummable : Summable (fun p : {p : ℕ // p.Prime ∧ ¬ p ∣ N} =>
      ‖ModularFormClass.qCoeff f (p : ℕ)‖ ^ 2 * ((p : ℕ) : ℝ) ^ (-s)) :=
    summable_of_sum_le hnonneg hFinset_bound
  refine ⟨hsummable, ?_⟩
  exact Real.tsum_le_of_sum_le hnonneg hFinset_bound

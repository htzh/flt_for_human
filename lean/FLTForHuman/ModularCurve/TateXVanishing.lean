import FLTForHuman.ModularCurve.TateXAlgebra
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
set_option autoImplicit false
noncomputable section
open LaurentPolynomial AddMonoidAlgebra
open scoped BigOperators

namespace ModularCurve.TateX

variable {A B : Type*} [CommRing A] [CommRing B]

def tUnit : (LaurentPolynomial A)ˣ :=
  ⟨LaurentPolynomial.T (1 : ℤ), LaurentPolynomial.T (-1 : ℤ), by
    rw [← LaurentPolynomial.T_add]; norm_num, by
    rw [← LaurentPolynomial.T_add]; norm_num⟩

lemma tUnit_val : ((tUnit (A := A) : (LaurentPolynomial A)ˣ) : LaurentPolynomial A) =
    LaurentPolynomial.T (1 : ℤ) := rfl

def mapOuter (f : A →+* B) : LaurentPolynomial A →+* LaurentPolynomial B :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp f) (tUnit (A := B))

@[simp] lemma mapOuter_C (f : A →+* B) (a : A) :
    mapOuter f (LaurentPolynomial.C a) = LaurentPolynomial.C (f a) := by
  simp [mapOuter]

lemma tUnit_zpow_val (n : ℤ) :
    ((tUnit (A := B) : (LaurentPolynomial B)ˣ) ^ n).val = LaurentPolynomial.T n := by
  cases n with
  | ofNat k =>
      change (((tUnit (A := B) : (LaurentPolynomial B)ˣ) ^ (k : ℤ)).val) = _
      rw [zpow_natCast]
      change ((tUnit (A := B) : (LaurentPolynomial B)ˣ).val ^ k) = LaurentPolynomial.T (k : ℤ)
      rw [show ((tUnit (A := B) : (LaurentPolynomial B)ˣ).val) =
          LaurentPolynomial.T (1 : ℤ) from rfl, LaurentPolynomial.T_pow]
      ring_nf
  | negSucc k =>
      rw [zpow_negSucc, ← inv_pow]
      change ((((tUnit (A := B) : (LaurentPolynomial B)ˣ)⁻¹).val) ^ (k + 1)) = _
      rw [show (((tUnit (A := B) : (LaurentPolynomial B)ˣ)⁻¹).val) =
          LaurentPolynomial.T (-1 : ℤ) from rfl, LaurentPolynomial.T_pow]
      congr 1
      rw [Int.negSucc_eq]
      push_cast
      ring

@[simp] lemma mapOuter_T (f : A →+* B) (n : ℤ) :
    mapOuter f (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  simp only [mapOuter, LaurentPolynomial.eval₂_T]
  exact tUnit_zpow_val n

lemma mapOuter_sum_C_mul_T (f : A →+* B) (p : LaurentPolynomial A) :
    mapOuter f p = ∑ i ∈ p.coeff.support, LaurentPolynomial.C (f (p.coeff i)) *
      LaurentPolynomial.T i := by
  classical
  conv_lhs => rw [sum_C_mul_T p]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, mapOuter_C, mapOuter_T]

lemma eval₂_comp_mapOuter {C : Type*} [Field C]
    (f : A →+* B) (g : B →+* C) (x : Cˣ) (p : LaurentPolynomial A) :
    LaurentPolynomial.eval₂ g x (mapOuter f p) = LaurentPolynomial.eval₂ (g.comp f) x p := by
  classical
  rw [mapOuter_sum_C_mul_T, eval₂_sum_support (g.comp f) x p, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [LaurentPolynomial.eval₂_C_mul_T]

lemma coeff_mapOuter (f : A →+* B) (p : LaurentPolynomial A) (n : ℤ) :
    (mapOuter f p).coeff n = f (p.coeff n) := by
  classical
  let term : ℤ → LaurentPolynomial B := fun i =>
    LaurentPolynomial.C (f (p.coeff i)) * LaurentPolynomial.T i
  have hmap : mapOuter f p = ∑ i ∈ p.coeff.support, term i :=
    mapOuter_sum_C_mul_T f p
  rw [hmap]
  have hcoeff : (∑ i ∈ p.coeff.support, term i).coeff n =
      ∑ i ∈ p.coeff.support, (term i).coeff n := by
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  rw [hcoeff]
  by_cases hn : n ∈ p.coeff.support
  · rw [Finset.sum_eq_single n]
    · change (LaurentPolynomial.C (f (p.coeff n)) * LaurentPolynomial.T n).coeff n =
        f (p.coeff n)
      rw [← LaurentPolynomial.single_eq_C_mul_T]
      exact Finsupp.single_eq_same
    · intro i hi hin
      have hne : n ≠ i := Ne.symm hin
      change (LaurentPolynomial.C (f (p.coeff i)) * LaurentPolynomial.T i).coeff n = 0
      rw [← LaurentPolynomial.single_eq_C_mul_T]
      exact Finsupp.single_eq_of_ne hne
    · intro h; exact absurd hn h
  · have h0 : p.coeff n = 0 := by simpa using Finsupp.notMem_support_iff.mp hn
    rw [h0, map_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : n ≠ i := fun h => hn (h ▸ hi)
    change (LaurentPolynomial.C (f (p.coeff i)) * LaurentPolynomial.T i).coeff n = 0
    rw [← LaurentPolynomial.single_eq_C_mul_T]
    exact Finsupp.single_eq_of_ne hne

/-- Two-variable Laurent polynomial vanishing on an infinite product set of nonzero
complex numbers. -/
lemma laurent2_eval_eq_zero_of_infinite (p : LPoly2)
    {S1 S2 : Set ℂ} (hS1 : S1.Infinite) (hS2 : S2.Infinite)
    (h01 : ∀ x ∈ S1, x ≠ 0) (h02 : ∀ x ∈ S2, x ≠ 0)
    (h : ∀ c (hc : c ∈ S1), ∀ d (hd : d ∈ S2),
      evalR ℂ c d (h01 c hc) (h02 d hd) p = 0) : p = 0 := by
  classical
  apply LaurentPolynomial.ext
  intro i
  change p.coeff i = (0 : LaurentPolynomial ℤ)
  have hcoeff_eval : ∀ c (hc : c ∈ S1),
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Units.mk0 c (h01 c hc)) (p.coeff i) = 0 := by
    intro c hc
    let fc : LaurentPolynomial ℤ →+* ℂ :=
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Units.mk0 c (h01 c hc))
    let q : LaurentPolynomial ℂ := mapOuter fc p
    have hq_eval : ∀ d (hd : d ∈ S2),
        LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 d (h02 d hd)) q = 0 := by
      intro d hd
      show LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 d (h02 d hd)) (mapOuter fc p) = 0
      rw [eval₂_comp_mapOuter]
      have hcomp : (RingHom.id ℂ).comp fc = fc := rfl
      rw [hcomp]
      exact h c hc d hd
    have hq0 : q = 0 :=
      ModularCurve.TateX.laurent_eval_eq_zero_of_infinite (f := RingHom.id ℂ)
        Function.injective_id q hS2 h02 hq_eval
    have hcoeffq : q.coeff i = 0 := by rw [hq0]; simp
    rw [show q = mapOuter fc p from rfl, coeff_mapOuter] at hcoeffq
    exact hcoeffq
  exact ModularCurve.TateX.laurent_eval_eq_zero_of_infinite (f := Int.castRingHom ℂ)
    (Int.cast_injective (α := ℂ)) (p.coeff i) hS1 h01 hcoeff_eval

lemma exp_mul_I_eq_exp_mul_I_iff {a b : ℝ} :
    Complex.exp (a * Complex.I) = Complex.exp (b * Complex.I) ↔
      ∃ n : ℤ, a = b + n * (2 * Real.pi) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hmul : (a : ℂ) * Complex.I = ((b : ℂ) + n * (2 * Real.pi)) * Complex.I := by
      calc a * Complex.I = b * Complex.I + n * (2 * Real.pi * Complex.I) := hn
        _ = ((b : ℂ) + n * (2 * Real.pi)) * Complex.I := by ring
    have hcomplex : (a : ℂ) = (b : ℂ) + n * (2 * Real.pi) :=
      mul_right_cancel₀ Complex.I_ne_zero hmul
    exact_mod_cast hcomplex
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    ring

lemma exp_mul_I_inj_on_Ioo {a b : ℝ} (ha0 : 0 < a) (hb0 : 0 < b)
    (ha : a < Real.pi / 2) (hb : b < Real.pi / 2)
    (h : Complex.exp (a * Complex.I) = Complex.exp (b * Complex.I)) : a = b := by
  obtain ⟨n, hn⟩ := exp_mul_I_eq_exp_mul_I_iff.mp h
  have hbound : |a - b| < 2 * Real.pi := by
    rw [abs_lt]
    constructor <;> nlinarith [Real.pi_pos]
  have hnabs : |a - b| = |(n : ℝ)| * (2 * Real.pi) := by
    rw [hn, show b + (n : ℝ) * (2 * Real.pi) - b = (n : ℝ) * (2 * Real.pi) by ring,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hn0 : n = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
      exact_mod_cast this
    have : (2 * Real.pi) ≤ |(n : ℝ)| * (2 * Real.pi) := by
      nlinarith [show (0 : ℝ) < 2 * Real.pi by positivity]
    linarith
  rw [hn0] at hn
  simpa using hn

lemma exp_mul_I_inj_on_arc2 {a b : ℝ} (ha1 : Real.pi < a) (hb1 : Real.pi < b)
    (ha2 : a < 3 * Real.pi / 2) (hb2 : b < 3 * Real.pi / 2)
    (h : Complex.exp (a * Complex.I) = Complex.exp (b * Complex.I)) : a = b := by
  obtain ⟨n, hn⟩ := exp_mul_I_eq_exp_mul_I_iff.mp h
  have hbound : |a - b| < 2 * Real.pi := by
    rw [abs_lt]
    constructor <;> nlinarith [Real.pi_pos]
  have hnabs : |a - b| = |(n : ℝ)| * (2 * Real.pi) := by
    rw [hn, show b + (n : ℝ) * (2 * Real.pi) - b = (n : ℝ) * (2 * Real.pi) by ring,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hn0 : n = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
      exact_mod_cast this
    have : (2 * Real.pi) ≤ |(n : ℝ)| * (2 * Real.pi) := by
      nlinarith [show (0 : ℝ) < 2 * Real.pi by positivity]
    linarith
  rw [hn0] at hn
  simpa using hn

/-- The open arc `e^{iθ}` with `0 < θ < π/2`. -/
def arc1 : Set ℂ :=
  {z | ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi / 2 ∧ z = Complex.exp (θ * Complex.I)}

/-- The open arc `e^{iθ}` with `π < θ < 3π/2`. -/
def arc2 : Set ℂ :=
  {z | ∃ θ : ℝ, Real.pi < θ ∧ θ < 3 * Real.pi / 2 ∧
    z = Complex.exp (θ * Complex.I)}

lemma arc1_infinite : arc1.Infinite := by
  let f : ℕ → ℂ := fun n =>
    Complex.exp ((((Real.pi / (2 * ((n : ℝ) + 2)) : ℝ) : ℂ)) * Complex.I)
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro n m hnm
    have hn0 : 0 < Real.pi / (2 * ((n : ℝ) + 2)) := by positivity
    have hm0 : 0 < Real.pi / (2 * ((m : ℝ) + 2)) := by positivity
    have hn1 : Real.pi / (2 * ((n : ℝ) + 2)) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    have hm1 : Real.pi / (2 * ((m : ℝ) + 2)) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    have hnm' : Complex.exp ((((Real.pi / (2 * ((n : ℝ) + 2)) : ℝ) : ℂ)) * Complex.I) =
        Complex.exp ((((Real.pi / (2 * ((m : ℝ) + 2)) : ℝ) : ℂ)) * Complex.I) := by
      exact hnm
    have heq := exp_mul_I_inj_on_Ioo hn0 hm0 hn1 hm1 hnm'
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have h32 : (2 * ((n : ℝ) + 2)) = 2 * ((m : ℝ) + 2) := by
      field_simp at heq
      linarith
    have : (n : ℝ) = m := by linarith
    exact_mod_cast this
  · intro n
    refine ⟨Real.pi / (2 * ((n : ℝ) + 2)), by positivity, ?_, rfl⟩
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]

lemma arc2_infinite : arc2.Infinite := by
  let f : ℕ → ℂ := fun n =>
    Complex.exp ((((Real.pi + Real.pi / (2 * ((n : ℝ) + 2)) : ℝ) : ℂ)) * Complex.I)
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro n m hnm
    have hnlo : Real.pi < Real.pi + Real.pi / (2 * ((n : ℝ) + 2)) := by
      have : 0 < Real.pi / (2 * ((n : ℝ) + 2)) := by positivity
      linarith
    have hmlo : Real.pi < Real.pi + Real.pi / (2 * ((m : ℝ) + 2)) := by
      have : 0 < Real.pi / (2 * ((m : ℝ) + 2)) := by positivity
      linarith
    have hnhi : Real.pi + Real.pi / (2 * ((n : ℝ) + 2)) < 3 * Real.pi / 2 := by
      have h1 : Real.pi / (2 * ((n : ℝ) + 2)) < Real.pi / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.pi_pos]
      linarith
    have hmhi : Real.pi + Real.pi / (2 * ((m : ℝ) + 2)) < 3 * Real.pi / 2 := by
      have h1 : Real.pi / (2 * ((m : ℝ) + 2)) < Real.pi / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.pi_pos]
      linarith
    have hnm' : Complex.exp ((((Real.pi + Real.pi / (2 * ((n : ℝ) + 2)) : ℝ) : ℂ)) * Complex.I) =
        Complex.exp ((((Real.pi + Real.pi / (2 * ((m : ℝ) + 2)) : ℝ) : ℂ)) * Complex.I) := by
      exact hnm
    have heq := exp_mul_I_inj_on_arc2 hnlo hmlo hnhi hmhi hnm'
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have h32 : (2 * ((n : ℝ) + 2)) = 2 * ((m : ℝ) + 2) := by
      field_simp at heq
      linarith
    have : (n : ℝ) = m := by linarith
    exact_mod_cast this
  · intro n
    refine ⟨Real.pi + Real.pi / (2 * ((n : ℝ) + 2)), ?_, ?_, rfl⟩
    · have : 0 < Real.pi / (2 * ((n : ℝ) + 2)) := by positivity
      linarith
    · have h1 : Real.pi / (2 * ((n : ℝ) + 2)) < Real.pi / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.pi_pos]
      linarith

lemma exp_mul_I_ne_one_of_bounds {x : ℝ} {k : ℤ}
    (hlo : (k : ℝ) * (2 * Real.pi) < x)
    (hhi : x < ((k : ℝ) + 1) * (2 * Real.pi)) :
    Complex.exp (x * Complex.I) ≠ 1 := by
  intro h
  have h' : Complex.exp (x * Complex.I) = Complex.exp ((0 : ℝ) * Complex.I) := by
    simpa using h
  obtain ⟨n, hn⟩ := exp_mul_I_eq_exp_mul_I_iff.mp h'
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [zero_add] at hn
  have hk : (k : ℝ) < (n : ℝ) := by
    have := hlo
    rw [hn] at this
    nlinarith [Real.pi_pos]
  have hk2 : (n : ℝ) < (k : ℝ) + 1 := by
    have := hhi
    rw [hn] at this
    nlinarith [Real.pi_pos]
  have hki : k < n := by exact_mod_cast hk
  have hkn : n < k + 1 := by exact_mod_cast hk2
  omega

lemma exp_mul_I_sq (x : ℝ) :
    Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I) = Complex.exp ((x : ℂ) * Complex.I) ^ 2 := by
  rw [show (((2 * x : ℝ) : ℂ) * Complex.I) =
      (x : ℂ) * Complex.I + (x : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, pow_two]

lemma arc1_ne_zero {c : ℂ} (hc : c ∈ arc1) : c ≠ 0 := by
  obtain ⟨θ, _, _, rfl⟩ := hc
  exact Complex.exp_ne_zero _

lemma arc2_ne_zero {d : ℂ} (hd : d ∈ arc2) : d ≠ 0 := by
  obtain ⟨φ, _, _, rfl⟩ := hd
  exact Complex.exp_ne_zero _

lemma arc_denom_conditions {c d : ℂ} (hc : c ∈ arc1) (hd : d ∈ arc2) :
    c ≠ 0 ∧ d ≠ 0 ∧ c ≠ 1 ∧ d ≠ 1 ∧ c * d ≠ 1 ∧ d - c ≠ 0 ∧
      1 - c ^ 2 ≠ 0 ∧ 1 - d ^ 2 ≠ 0 := by
  obtain ⟨θ, hθ0, hθ1, rfl⟩ := hc
  obtain ⟨φ, hφ0, hφ1, rfl⟩ := hd
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  refine ⟨Complex.exp_ne_zero _, Complex.exp_ne_zero _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact exp_mul_I_ne_one_of_bounds (k := 0)
      (by simp only [Int.cast_zero, zero_mul]; linarith)
      (by simp only [Int.cast_zero, zero_add, one_mul]; nlinarith)
  · exact exp_mul_I_ne_one_of_bounds (k := 0)
      (by simp only [Int.cast_zero, zero_mul]; linarith)
      (by simp only [Int.cast_zero, zero_add, one_mul]; nlinarith)
  · intro h
    have hprod : Complex.exp (((θ + φ : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) := by
      rw [show (((θ + φ : ℝ) : ℂ) * Complex.I) =
          (θ : ℂ) * Complex.I + (φ : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add]
    have h1 : Complex.exp (((θ + φ : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [hprod]
      simpa using h
    exact exp_mul_I_ne_one_of_bounds (k := 0)
      (by simp only [Int.cast_zero, zero_mul]; linarith)
      (by simp only [Int.cast_zero, zero_add, one_mul]; nlinarith) h1
  · intro h
    have hne : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((φ : ℂ) * Complex.I) := by
      linear_combination -h
    have hmod := exp_mul_I_eq_exp_mul_I_iff.mp hne
    rcases hmod with ⟨n, hn⟩
    have hbound : |θ - φ| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> nlinarith
    have hnabs : |θ - φ| = |(n : ℝ)| * (2 * Real.pi) := by
      rw [hn, show φ + (n : ℝ) * (2 * Real.pi) - φ = (n : ℝ) * (2 * Real.pi) by ring,
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hn0 : n = 0 := by
      by_contra hne'
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        have : (1 : ℤ) ≤ |n| := Int.one_le_abs hne'
        exact_mod_cast this
      have : (2 * Real.pi) ≤ |(n : ℝ)| * (2 * Real.pi) := by
        nlinarith [show (0 : ℝ) < 2 * Real.pi by positivity]
      linarith
    rw [hn0] at hn
    simp only [Int.cast_zero, zero_mul, add_zero] at hn
    nlinarith
  · intro h
    have hE : Complex.exp ((θ : ℂ) * Complex.I) ^ 2 = 1 := by
      linear_combination -h
    have h' : Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [exp_mul_I_sq, hE]
    exact exp_mul_I_ne_one_of_bounds (k := 0)
      (by simp only [Int.cast_zero, zero_mul]; linarith)
      (by simp only [Int.cast_zero, zero_add, one_mul]; nlinarith) h'
  · intro h
    have hE : Complex.exp ((φ : ℂ) * Complex.I) ^ 2 = 1 := by
      linear_combination -h
    have h' : Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [exp_mul_I_sq, hE]
    exact exp_mul_I_ne_one_of_bounds (k := 1)
      (by simp only [Int.cast_one, one_mul]; linarith)
      (by simp only [Int.cast_one, one_add_one_eq_two]; nlinarith) h'

/-- Evaluation of the universal ring at a pair from the two arcs. -/
noncomputable def evalArc (c d : ℂ) (hc : c ∈ arc1) (hd : d ∈ arc2) : URing →+* ℂ := by
  have h := arc_denom_conditions hc hd
  exact evalL ℂ c d h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
    h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

lemma evalArc_algebraMap (c d : ℂ) (hc : c ∈ arc1) (hd : d ∈ arc2) (a : LPoly2) :
    evalArc c d hc hd (algebraMap LPoly2 URing a) =
      evalR ℂ c d (arc1_ne_zero hc) (arc2_ne_zero hd) a := by
  unfold evalArc
  rw [evalL, IsLocalization.Away.lift_eq]

lemma URing_eq_zero_of_evalArc_eq_zero {x : URing}
    (h : ∀ c (hc : c ∈ arc1) d (hd : d ∈ arc2), evalArc c d hc hd x = 0) : x = 0 := by
  obtain ⟨n, a, hx⟩ := IsLocalization.Away.surj denom x
  -- hx : x * (algebraMap denom)^n = algebraMap a
  have ha : a = 0 := by
    apply laurent2_eval_eq_zero_of_infinite a arc1_infinite arc2_infinite
      (fun x hx => arc1_ne_zero hx) (fun x hx => arc2_ne_zero hx)
    intro c hc d hd
    have hx' := congrArg (evalArc c d hc hd) hx
    rw [map_mul, map_pow, h c hc d hd, zero_mul, evalArc_algebraMap] at hx'
    exact hx'.symm
  rw [ha, map_zero] at hx
  have hu : IsUnit ((algebraMap LPoly2 URing denom) ^ n) :=
    (IsLocalization.Away.algebraMap_isUnit denom).pow n
  rcases hu with ⟨u, hu⟩
  have hx' := congrArg (fun y : URing => y * (u⁻¹ : URingˣ)) hx
  rw [← hu] at hx'
  simpa [mul_assoc] using hx'

end ModularCurve.TateX


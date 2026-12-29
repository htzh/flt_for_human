/-
  Summability of the theta kernel and the Poisson summation law.

  This is wave 2 of the `completedDedekindZeta` package. It proves that the theta
  term `thetaTerm A t b` and its dual `dualTerm A t b` are absolutely summable for
  positive-definite `A` (`summable_thetaTerm`, `summable_dualTerm`), through the
  one-dimensional Gaussian bound `summable_real_exp_quadratic_int` and the
  finite-product lemma `summable_prod_fin`; it lands the Schur-complement identities
  for the block matrix `fromBlocks P q qᵀ D`, the positive definiteness of the Schur
  complement `P - q * ⅟D * qᵀ`, and the induction step
  `poissonLawBlock_of_poissonLaw` for the `2 × 2` block form `PoissonLawBlock` of the
  Poisson law; and it assembles the rank-`n` Gaussian Poisson transformation law
  `poissonLaw_of_posDef` with its linear-term-free corollary
  `poissonSummation_posDef`.

  Transcribed from
  `P2M/Sol/S_NumberField_exists_completedDedekindZeta_package.lean:541–1599`
  (pinned `aa2d8b3`; see
  https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/P2M/Sol/S_NumberField_exists_completedDedekindZeta_package.lean),
  the pin's `FLT.Gapsw80T2RankNGaussianPoisson` block. The pin's obligation prefix and
  its `namespace FLT.Gapsw80T2RankNGaussianPoisson` are dropped; every declaration
  carries the pin's own name and line in the `-- pin:` comment above it
  (playbook §2.3, §4).

  The pin's `set_option maxHeartbeats 6400000` is file-wide there and is not
  transcribed; the port's global cap is `4000000`.
-/
module

public import FLTForHuman.NumberTheory.NumberField.CompletedDedekindZeta.Lattice
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

namespace NumberField.CompletedDedekindZeta

open Matrix
open Module
open WithLp
open Real
open NumberField.mixedEmbedding
open _root_.Complex hiding exp
open scoped Classical
open scoped RealInnerProductSpace

noncomputable section

/-! ### Summability of the theta terms -/

section Summability

variable {n : ℕ}

-- pin: gapsw80_t2_posDef_quadForm_lower (S_NumberField_exists_completedDedekindZeta_package.lean:541)
theorem posDef_quadForm_lower {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ, c * (x ⬝ᵥ x) ≤ realQuadForm A x := by
  classical
  rcases isEmpty_or_nonempty (Fin n) with hE | hNE
  · exact ⟨1, one_pos, fun x => by simp [realQuadForm, dotProduct]⟩
  obtain ⟨i₀, hmin⟩ := Finite.exists_min hA.1.eigenvalues
  refine ⟨hA.1.eigenvalues i₀, hA.eigenvalues_pos i₀, fun x => ?_⟩
  have hquad :=
    quadForm_eq_sum_eigen hA (WithLp.toLp 2 x)
  have hxx : x ⬝ᵥ x
      = ∑ i, (WithLp.ofLp (hA.1.eigenvectorBasis.repr (WithLp.toLp 2 x)) i) ^ 2 := by
    have h1 : x ⬝ᵥ x = inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 x) :=
      dotProduct_ofLp_eq_inner
        (WithLp.toLp 2 x) (WithLp.toLp 2 x)
    have h2 := (hA.1.eigenvectorBasis.repr.inner_map_map
      (WithLp.toLp 2 x) (WithLp.toLp 2 x)).symm
    have h3 := (dotProduct_ofLp_eq_inner
      (hA.1.eigenvectorBasis.repr (WithLp.toLp 2 x))
      (hA.1.eigenvectorBasis.repr (WithLp.toLp 2 x))).symm
    rw [h1, h2, h3]; simp only [dotProduct]
    exact Finset.sum_congr rfl fun i _ => (pow_two _).symm
  calc hA.1.eigenvalues i₀ * (x ⬝ᵥ x)
      = ∑ i, hA.1.eigenvalues i₀ *
          (WithLp.ofLp (hA.1.eigenvectorBasis.repr (WithLp.toLp 2 x)) i) ^ 2 := by
        rw [hxx, Finset.mul_sum]
    _ ≤ ∑ i, hA.1.eigenvalues i *
          (WithLp.ofLp (hA.1.eigenvectorBasis.repr (WithLp.toLp 2 x)) i) ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _)
    _ = realQuadForm A x := hquad.symm

-- pin: gapsw80_t2_summable_1D (S_NumberField_exists_completedDedekindZeta_package.lean:572)
lemma summable_norm_exp_quadratic_int {a : ℝ} (ha : 0 < a) (b : ℂ) :
    Summable fun k : ℤ =>
      ‖cexp (-(π : ℂ) * (a : ℂ) * (k : ℂ) ^ 2 + 2 * π * b * (k : ℂ))‖ := by
  have hre : (-(π : ℂ) * (a : ℂ)).re < 0 := by
    simp only [neg_mul, neg_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    exact neg_neg_of_pos (mul_pos pi_pos ha)
  have hO := (cexp_neg_quadratic_isLittleO_abs_rpow_cocompact hre (2 * π * b)
    (-2)).isBigO.comp_tendsto Int.tendsto_coe_cofinite
  simp only [Function.comp_def, Complex.ofReal_intCast] at hO
  exact (summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two) hO).norm

-- pin: gapsw80_t2_summable_prod_fin (S_NumberField_exists_completedDedekindZeta_package.lean:583)
lemma summable_prod_fin :
    ∀ {n : ℕ} {f : Fin n → ℤ → ℝ}, (∀ i k, 0 ≤ f i k) → (∀ i, Summable (f i)) →
      Summable fun v : Fin n → ℤ => ∏ i, f i (v i) := by
  intro n
  induction n with
  | zero =>
    intro f _ _
    have hU : Subsingleton (Fin 0 → ℤ) := inferInstance
    refine ⟨1, ?_⟩
    have hconst : (fun v : Fin 0 → ℤ => ∏ i, f i (v i)) = fun _ => 1 := by
      funext v; exact Finset.prod_empty
    rw [hconst]
    simp
  | succ m IH =>
    intro f hpos hsum
    set e : (Fin (m + 1) → ℤ) ≃ (Fin m → ℤ) × ℤ :=
      { toFun := fun v => ⟨v ∘ Fin.castSucc, v (Fin.last m)⟩
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun v => by
          funext i; dsimp only
          rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
          · simp [Fin.snoc_castSucc]
          · simp [Fin.snoc_last]
        right_inv := fun p => by
          ext
          · simp [Fin.snoc_castSucc]
          · simp [Fin.snoc_last] }
    have hIH : Summable fun v : Fin m → ℤ => ∏ i, f (Fin.castSucc i) (v i) :=
      IH (fun i k => hpos _ k) fun i => hsum _
    have hprod :
        Summable fun p : (Fin m → ℤ) × ℤ =>
          (∏ i, f (Fin.castSucc i) (p.1 i)) * f (Fin.last m) p.2 :=
      hIH.mul_of_nonneg (hsum _) (fun v => Finset.prod_nonneg fun i _ => hpos _ _)
        (fun k => hpos _ k)
    have hprod' :
        Summable fun p : (Fin m → ℤ) × ℤ =>
          ∏ i, f i ((Fin.snoc p.1 p.2 : Fin (m + 1) → ℤ) i) := by
      refine hprod.congr fun p => ?_
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact e.symm.summable_iff.mp hprod'

-- pin: gapsw80_t2_summable_1D_real (S_NumberField_exists_completedDedekindZeta_package.lean:625)
lemma summable_real_exp_quadratic_int {a : ℝ} (ha : 0 < a) (r : ℝ) :
    Summable fun k : ℤ => rexp (-(a * (k : ℝ) ^ 2) + r * (k : ℝ)) := by
  have hπ : (π : ℝ) ≠ 0 := pi_ne_zero
  have h := summable_norm_exp_quadratic_int (a := a / π) (div_pos ha pi_pos)
    (((r / (2 * π)) : ℝ) : ℂ)
  refine h.congr fun k => ?_
  have heq : (-(π : ℂ) * ((a / π : ℝ) : ℂ) * (k : ℂ) ^ 2
        + 2 * π * (((r / (2 * π)) : ℝ) : ℂ) * (k : ℂ))
      = (((-(a * (k : ℝ) ^ 2) + r * (k : ℝ)) : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [heq, Complex.norm_exp, Complex.ofReal_re]

-- pin: gapsw80_t2_summable_gaussian_Zn (S_NumberField_exists_completedDedekindZeta_package.lean:638)
lemma summable_exp_neg_mul_sum_sq_int {c : ℝ} (hc : 0 < c) :
    Summable fun v : Fin n → ℤ => rexp (-(c * ∑ i, (v i : ℝ) ^ 2)) := by
  have hrew : (fun v : Fin n → ℤ => rexp (-(c * ∑ i, (v i : ℝ) ^ 2)))
      = fun v => ∏ i, rexp (-(c * (v i : ℝ) ^ 2)) := by
    funext v; rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]
  rw [hrew]
  exact summable_prod_fin (n := n)
    (f := fun _ k => rexp (-(c * (k : ℝ) ^ 2)))
    (fun _ _ => (Real.exp_pos _).le)
    (fun _ => (summable_real_exp_quadratic_int hc 0).congr fun k => by
      rw [zero_mul, add_zero])

-- pin: gapsw80_t2_re_cQuad_liftC (S_NumberField_exists_completedDedekindZeta_package.lean:650)
lemma complexQuadForm_liftToComplex_re (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℂ) :
    (complexQuadForm (liftToComplex A) z).re
      = realQuadForm A (fun i => (z i).re) - realQuadForm A (fun i => (z i).im) := by
  have hmv : ∀ i, ((liftToComplex A) *ᵥ z) i = ∑ j, (A i j : ℂ) * z j := fun i => by
    simp only [Matrix.mulVec, dotProduct, liftToComplex, Matrix.map_apply]
  have hmvR : ∀ (x : Fin n → ℝ) i, (A *ᵥ x) i = ∑ j, A i j * x j := fun x i => by
    simp only [Matrix.mulVec, dotProduct]
  unfold complexQuadForm realQuadForm
  simp only [dotProduct, hmv, hmvR]
  rw [Complex.re_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_re, Complex.re_sum, Complex.im_sum]
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]

-- pin: gapsw80_t2_summable_thetaTerm (S_NumberField_exists_completedDedekindZeta_package.lean:664)
theorem summable_thetaTerm {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {t : ℝ} (ht : 0 < t) (b : Fin n → ℂ) :
    Summable fun v : Fin n → ℤ => ‖thetaTerm A t b v‖ := by
  obtain ⟨c, hc, hQ⟩ := posDef_quadForm_lower hA
  have hxx : ∀ v : Fin n → ℤ, intCastVec v ⬝ᵥ intCastVec v = ∑ i, (v i : ℝ) ^ 2 := fun v => by
    simp only [dotProduct, intCastVec]; exact Finset.sum_congr rfl fun i _ => (sq _).symm
  set g : Fin n → ℤ → ℝ := fun i k =>
    rexp (-(π * t * c * (k : ℝ) ^ 2) + 2 * π * (b i).re * (k : ℝ))
  have hmajor : Summable fun v : Fin n → ℤ => ∏ i, g i (v i) :=
    summable_prod_fin (n := n) (f := g)
      (fun _ _ => (Real.exp_pos _).le)
      (fun i => (summable_real_exp_quadratic_int (a := π * t * c) (by positivity)
          (2 * π * (b i).re)).congr
        fun k => by unfold g; ring_nf)
  refine hmajor.of_nonneg_of_le (fun v => norm_nonneg _) fun v => ?_
  unfold thetaTerm
  rw [Complex.norm_exp]
  have hre : (-(π : ℂ) * (t : ℂ) * (realQuadForm A (intCastVec v) : ℂ)
        + 2 * π * ∑ i, b i * (v i : ℂ)).re
      = -(π * t * realQuadForm A (intCastVec v)) + 2 * π * ∑ i, (b i).re * (v i : ℝ) := by
    have h1 : -(π : ℂ) * (t : ℂ) * (realQuadForm A (intCastVec v) : ℂ)
        = (((-(π * t * realQuadForm A (intCastVec v))) : ℝ) : ℂ) := by push_cast; ring
    have h2 : (2 : ℂ) * (π : ℂ) = (((2 * π) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.re_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by
      simp [Complex.mul_re, Complex.intCast_re, Complex.intCast_im]
  rw [hre, show (∏ i, g i (v i)) = rexp (∑ i,
      (-(π * t * c * (v i : ℝ) ^ 2) + 2 * π * (b i).re * (v i : ℝ))) from
    (Real.exp_sum _ _).symm]
  apply Real.exp_le_exp.mpr
  have hQv := hQ (intCastVec v); rw [hxx v] at hQv
  have hsplit : (∑ i, (-(π * t * c * (v i : ℝ) ^ 2) + 2 * π * (b i).re * (v i : ℝ)))
      = -(π * t) * (c * ∑ i, (v i : ℝ) ^ 2)
        + (2 * π) * ∑ i, (b i).re * (v i : ℝ) := by
    rw [Finset.sum_add_distrib]; congr 1
    · rw [← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit]
  nlinarith [mul_pos pi_pos ht]

-- pin: gapsw80_t2_summable_dualTerm (S_NumberField_exists_completedDedekindZeta_package.lean:708)
theorem summable_dualTerm {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {t : ℝ} (ht : 0 < t) (b : Fin n → ℂ) :
    Summable fun w : Fin n → ℤ => ‖dualTerm A t b w‖ := by
  obtain ⟨c, hc, hQ⟩ := posDef_quadForm_lower hA.inv
  set d : Fin n → ℝ := fun i => (b i).im
  set C₁ : ℝ := rexp (π / t * realQuadForm A⁻¹ (fun i => (b i).re))
  have hC₁ : 0 ≤ C₁ := (Real.exp_pos _).le

  have hconst : ∀ w : Fin n → ℤ,
      ‖dualTerm A t b w‖
        = C₁ * rexp (-(π / t) * realQuadForm A⁻¹ (fun i => (w i : ℝ) - d i)) := by
    intro w
    unfold dualTerm
    rw [Complex.norm_exp, ← Real.exp_add]
    congr 1
    have hcoef : -(π : ℂ) / (t : ℂ) = (((-(π / t)) : ℝ) : ℂ) := by push_cast; ring
    rw [hcoef, Complex.re_ofReal_mul, complexQuadForm_liftToComplex_re]
    have hre : (fun i => ((w i : ℂ) + Complex.I * b i).re)
        = fun i => (w i : ℝ) - d i := by
      funext i; simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, d]; ring
    have him : (fun i => ((w i : ℂ) + Complex.I * b i).im)
        = fun i => (b i).re := by
      funext i; simp [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    rw [hre, him]; ring

  set g : Fin n → ℤ → ℝ := fun i k => rexp (-(π * c / t) * ((k : ℝ) - d i) ^ 2)
  have hg_sum : ∀ i, Summable (g i) := fun i => by
    refine ((summable_real_exp_quadratic_int (a := π * c / t) (by positivity)
        (2 * (π * c / t) * d i)).mul_left (rexp (-(π * c / t) * (d i) ^ 2))).congr
      fun k => ?_
    unfold g; rw [← Real.exp_add]; ring_nf
  have hmajor : Summable fun w : Fin n → ℤ => ∏ i, g i (w i) :=
    summable_prod_fin (n := n) (f := g)
      (fun _ _ => (Real.exp_pos _).le) hg_sum
  refine (hmajor.mul_left C₁).of_nonneg_of_le (fun w => norm_nonneg _) fun w => ?_
  rw [hconst w]
  refine mul_le_mul_of_nonneg_left ?_ hC₁
  rw [show (∏ i, g i (w i))
      = rexp (∑ i, -(π * c / t) * ((w i : ℝ) - d i) ^ 2) from (Real.exp_sum _ _).symm]
  apply Real.exp_le_exp.mpr
  have hQw := hQ (fun i => (w i : ℝ) - d i)
  have hdot : (fun i => (w i : ℝ) - d i) ⬝ᵥ (fun i => (w i : ℝ) - d i)
      = ∑ i, ((w i : ℝ) - d i) ^ 2 := by
    simp only [dotProduct]; exact Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [hdot] at hQw
  rw [← Finset.mul_sum, show -(π * c / t) = -(π / t) * c by ring, mul_assoc]
  have hnp : -(π / t) ≤ 0 := neg_nonpos_of_nonneg (div_pos pi_pos ht).le
  exact mul_le_mul_of_nonpos_left hQw hnp

end Summability

/-! ### The Schur complement of a `2 × 2` block matrix -/

section BilinearSchur

variable {R : Type*} [CommRing R] {m k : ℕ}

-- pin: gapsw80_t2_bilin_schur_eq₂₂ (S_NumberField_exists_completedDedekindZeta_package.lean:765)
theorem schurComplement_bilin_eq
    (P : Matrix (Fin m) (Fin m) R) (q : Matrix (Fin m) (Fin k) R)
    (D : Matrix (Fin k) (Fin k) R) [Invertible D] (hD : Dᵀ = D)
    (x : Fin m → R) (y : Fin k → R) :
    (Sum.elim x y) ᵥ* (fromBlocks P q qᵀ D) ⬝ᵥ (Sum.elim x y)
      = ((⅟D * qᵀ) *ᵥ x + y) ᵥ* D ⬝ᵥ ((⅟D * qᵀ) *ᵥ x + y)
        + x ᵥ* (P - q * ⅟D * qᵀ) ⬝ᵥ x := by

  have hDinv : (⅟D)ᵀ = ⅟D := by
    have : Dᵀ * (⅟D)ᵀ = 1 := by rw [← Matrix.transpose_mul, invOf_mul_self,
      Matrix.transpose_one]
    rw [hD] at this
    exact (invOf_eq_right_inv this).symm
  have hz : ((⅟D * qᵀ) *ᵥ x) ᵥ* D = x ᵥ* q := by
    rw [← vecMul_transpose, Matrix.transpose_mul, hDinv, Matrix.transpose_transpose,
      vecMul_vecMul, Matrix.mul_assoc, invOf_mul_self, Matrix.mul_one]
  have hDz : D *ᵥ ((⅟D * qᵀ) *ᵥ x) = qᵀ *ᵥ x := by
    rw [mulVec_mulVec, ← Matrix.mul_assoc, mul_invOf_self, Matrix.one_mul]
  have hxy : x ᵥ* q ⬝ᵥ y = y ᵥ* qᵀ ⬝ᵥ x := by
    rw [← dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hqS : x ᵥ* (q * ⅟D * qᵀ) ⬝ᵥ x = x ᵥ* q ⬝ᵥ ((⅟D * qᵀ) *ᵥ x) := by
    rw [Matrix.mul_assoc, ← vecMul_vecMul, ← dotProduct_mulVec]
  have hyDz : y ᵥ* D ⬝ᵥ ((⅟D * qᵀ) *ᵥ x) = y ᵥ* qᵀ ⬝ᵥ x := by
    rw [← dotProduct_mulVec, hDz, dotProduct_mulVec]
  simp only [vecMul_fromBlocks, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_dotProduct_sumElim, add_vecMul, vecMul_sub, add_dotProduct,
    dotProduct_add, sub_dotProduct, hz, hyDz, hqS]
  ring

-- pin: gapsw80_t2_bilin_schur_eq₂₂' (S_NumberField_exists_completedDedekindZeta_package.lean:794)
theorem schurComplement_bilin_mulVec_eq
    (P : Matrix (Fin m) (Fin m) R) (q : Matrix (Fin m) (Fin k) R)
    (D : Matrix (Fin k) (Fin k) R) [Invertible D] (hD : Dᵀ = D)
    (x : Fin m → R) (y : Fin k → R) :
    (Sum.elim x y) ⬝ᵥ ((fromBlocks P q qᵀ D) *ᵥ (Sum.elim x y))
      = ((⅟D * qᵀ) *ᵥ x + y) ⬝ᵥ (D *ᵥ ((⅟D * qᵀ) *ᵥ x + y))
        + x ⬝ᵥ ((P - q * ⅟D * qᵀ) *ᵥ x) := by
  rw [dotProduct_mulVec, dotProduct_mulVec, dotProduct_mulVec]
  exact schurComplement_bilin_eq P q D hD x y

-- pin: gapsw80_t2_bilin_schur_inv_scalar (S_NumberField_exists_completedDedekindZeta_package.lean:804)
theorem schurComplement_inv_scalar_bilin_eq
    (P : Matrix (Fin m) (Fin m) R) (q : Matrix (Fin m) (Fin 1) R)
    (a : R) [Invertible a] (hP : Pᵀ = P)
    [Invertible (P - q * ⅟a • qᵀ)]
    (X : Fin m → R) (Y : R) :
    (Sum.elim X (fun _ => Y)) ⬝ᵥ
        ((fromBlocks P q qᵀ ((a : R) • (1 : Matrix (Fin 1) (Fin 1) R)))⁻¹
          *ᵥ (Sum.elim X (fun _ => Y)))
      = (X - (⅟a * Y) • (fun i => q i 0)) ⬝ᵥ
          ((P - q * ⅟a • qᵀ)⁻¹ *ᵥ (X - (⅟a * Y) • (fun i => q i 0)))
        + ⅟a * Y ^ 2 := by
  classical
  set D : Matrix (Fin 1) (Fin 1) R := (a : R) • 1 with hD
  have hDi : Invertible D :=
    ⟨⅟a • 1, by rw [hD, smul_mul_smul_comm, invOf_mul_self, one_mul, one_smul],
      by rw [hD, smul_mul_smul_comm, mul_invOf_self, one_mul, one_smul]⟩
  have hiD : ⅟D = (⅟a : R) • (1 : Matrix (Fin 1) (Fin 1) R) :=
    invOf_eq_right_inv
      (by rw [hD, smul_mul_smul_comm, mul_invOf_self, one_mul, one_smul])
  set S : Matrix (Fin m) (Fin m) R := P - q * ⅟a • qᵀ with hS
  have hSeq : P - q * ⅟D * qᵀ = S := by
    rw [hS, hiD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
  have : Invertible (P - q * ⅟D * qᵀ) := hSeq ▸ (inferInstance : Invertible S)
  have hMi : Invertible (fromBlocks P q qᵀ D) := fromBlocks₂₂Invertible P q qᵀ D

  set q₀ : Fin m → R := fun i => q i 0
  have hq0T : ∀ x : Fin m → R, qᵀ *ᵥ x = fun _ => q₀ ⬝ᵥ x := fun x => by
    funext j; fin_cases j; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, q₀]
  have hq0 : ∀ y : Fin 1 → R, q *ᵥ y = y 0 • q₀ := fun y => by
    funext i; simp [Matrix.mulVec, dotProduct, q₀, mul_comm]
  have hF1 : ∀ (c : R) (y : Fin 1 → R), (fun _ => c) ⬝ᵥ y = c * y 0 := fun c y => by
    simp [dotProduct]
  have hSiT : (⅟S)ᵀ = ⅟S := by
    have hST : Sᵀ = S := by
      rw [hS, Matrix.transpose_sub, hP, Matrix.transpose_mul, Matrix.transpose_smul,
        Matrix.transpose_transpose, Matrix.smul_mul, ← Matrix.mul_smul]
    have h1 : Sᵀ * (⅟S)ᵀ = 1 := by rw [← Matrix.transpose_mul, invOf_mul_self,
      Matrix.transpose_one]
    rw [hST] at h1; exact (invOf_eq_right_inv h1).symm
  have hswap : ∀ x y : Fin m → R, x ⬝ᵥ (⅟S *ᵥ y) = y ⬝ᵥ (⅟S *ᵥ x) := fun x y => by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose (⅟S) x, hSiT, dotProduct_comm]
  have hDy : ⅟D *ᵥ (fun _ => Y : Fin 1 → R) = fun _ => ⅟a * Y := by
    funext j; fin_cases j
    simp only [hiD, smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]

  rw [← Matrix.invOf_eq_nonsing_inv, invOf_fromBlocks₂₂_eq, Matrix.fromBlocks_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim]
  simp only [hSeq]

  have hTop : (⅟S *ᵥ X + (-(⅟S * q * ⅟D)) *ᵥ fun _ => Y)
      = ⅟S *ᵥ X - (⅟a * Y) • (⅟S *ᵥ q₀) := by
    rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDy,
      hq0, Matrix.mulVec_smul, sub_eq_add_neg]
  have hBot : ((-(⅟D * qᵀ * ⅟S)) *ᵥ X + (⅟D + ⅟D * qᵀ * ⅟S * q * ⅟D) *ᵥ fun _ => Y)
      = fun _ => -(⅟a * (q₀ ⬝ᵥ (⅟S *ᵥ X)))
          + (⅟a * Y + ⅟a ^ 2 * Y * (q₀ ⬝ᵥ (⅟S *ᵥ q₀))) := by
    funext j; fin_cases j
    simp only [Matrix.neg_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      hq0, Matrix.mulVec_smul, hq0T, hiD, smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, smul_smul]
    ring
  rw [hTop, hBot, hF1]
  rw [← Matrix.invOf_eq_nonsing_inv, Matrix.mulVec_sub, Matrix.mulVec_smul]
  simp only [dotProduct_sub, sub_dotProduct, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hswap X q₀]
  ring

-- pin: gapsw80_t2_posDef_schur (S_NumberField_exists_completedDedekindZeta_package.lean:871)
theorem schurComplement_posDef
    {P : Matrix (Fin m) (Fin m) ℝ} {q : Matrix (Fin m) (Fin k) ℝ}
    {D : Matrix (Fin k) (Fin k) ℝ} [Invertible D] (hD : D.IsHermitian)
    (hM : (fromBlocks P q qᵀ D).PosDef) :
    (P - q * ⅟D * qᵀ).PosDef := by
  have hMi := (posDef_iff_dotProduct_mulVec).mp hM
  have hDT : Dᵀ = D := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hD
  have hDiT : (⅟D)ᵀ = ⅟D := by
    have : Dᵀ * (⅟D)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, invOf_mul_self, Matrix.transpose_one]
    rw [hDT] at this; exact (invOf_eq_right_inv this).symm
  have hPherm : P.IsHermitian := (Matrix.isHermitian_fromBlocks_iff.mp hMi.1).1
  have hPT : Pᵀ = P := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hPherm
  have hSH : (P - q * ⅟D * qᵀ).IsHermitian := by
    show (P - q * ⅟D * qᵀ)ᴴ = P - q * ⅟D * qᵀ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hPT, hDiT, Matrix.mul_assoc]
  refine (posDef_iff_dotProduct_mulVec).mpr ⟨hSH, fun x hx => ?_⟩

  set y : Fin k → ℝ := -((⅟D * qᵀ) *ᵥ x) with hy
  have hxy : Sum.elim x y ≠ 0 := fun h => hx (funext fun i => by
    have := congrFun h (Sum.inl i); simpa using this)
  have key : 0 < star (Sum.elim x y) ⬝ᵥ ((fromBlocks P q qᵀ D) *ᵥ Sum.elim x y) :=
    hMi.2 hxy
  rw [show star (Sum.elim x y) = Sum.elim x y from rfl,
    schurComplement_bilin_mulVec_eq P q D hDT x y] at key
  simp only [hy] at key
  simpa [show star x = x from rfl] using key

end BilinearSchur

/-! ### The Poisson transformation law by induction on the rank -/

section InductionStep

variable {m : ℕ}

-- pin: PoissonLawBlock (S_NumberField_exists_completedDedekindZeta_package.lean:911)
def PoissonLawBlock (M : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℝ)
    (t : ℝ) (b : (Fin m ⊕ Fin 1) → ℂ) : Prop :=
  (∑' v : (Fin m ⊕ Fin 1) → ℤ,
      cexp (-(π : ℂ) * t *
          (((fun i => (v i : ℝ)) ⬝ᵥ (M *ᵥ fun i => (v i : ℝ)) : ℝ) : ℂ)
        + 2 * π * ∑ i, b i * (v i : ℂ)))
    = (((t ^ (m + 1) * M.det : ℝ) : ℂ)) ^ (-(1 / 2) : ℂ) *
      ∑' w : (Fin m ⊕ Fin 1) → ℤ,
        cexp (-(π : ℂ) / t *
          ((fun i => (w i : ℂ) + Complex.I * b i) ⬝ᵥ
            ((M⁻¹).map ((↑) : ℝ → ℂ) *ᵥ fun i => (w i : ℂ) + Complex.I * b i)))

-- pin: gapsw80_t2_poisson_step (S_NumberField_exists_completedDedekindZeta_package.lean:925)
theorem poissonLawBlock_of_poissonLaw
    (IH : ∀ (S : Matrix (Fin m) (Fin m) ℝ), S.PosDef →
      ∀ {t : ℝ}, 0 < t → ∀ b : Fin m → ℂ, PoissonLaw S t b)
    (M : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℝ) (hM : M.PosDef)
    {t : ℝ} (ht : 0 < t) (b : (Fin m ⊕ Fin 1) → ℂ) :
    PoissonLawBlock M t b := by
  classical

  set P : Matrix (Fin m) (Fin m) ℝ := M.toBlocks₁₁
  set q : Matrix (Fin m) (Fin 1) ℝ := M.toBlocks₁₂
  set a : ℝ := M (Sum.inr 0) (Sum.inr 0)
  set b' : Fin m → ℂ := b ∘ Sum.inl
  set b₁ : ℂ := b (Sum.inr 0)
  set q₀ : Fin m → ℝ := fun i => q i 0
  have hMT : Mᵀ = M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM.1
  have hMblock : M = fromBlocks P q qᵀ ((a : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    conv_lhs => rw [← M.fromBlocks_toBlocks]
    congr 1
    · ext i j
      have := congrFun (congrFun hMT (Sum.inl j)) (Sum.inr i)
      simp [Matrix.transpose_apply] at this
      exact this
    · ext i j; fin_cases i; fin_cases j
      simp [Matrix.toBlocks₂₂, a, Matrix.smul_apply]
  have ha : 0 < a := by
    set v₀ : (Fin m ⊕ Fin 1) → ℝ := Sum.elim 0 (fun _ => (1 : ℝ)) with hv₀
    have hne : v₀ ≠ 0 := fun h =>
      (one_ne_zero : (1 : ℝ) ≠ 0) (by have := congrFun h (Sum.inr 0); simp [hv₀] at this)
    have key : 0 < star v₀ ⬝ᵥ (M *ᵥ v₀) :=
      (posDef_iff_dotProduct_mulVec.mp hM).2 hne
    have heval : star v₀ ⬝ᵥ (M *ᵥ v₀) = a := by
      rw [show (star v₀ : _ → ℝ) = v₀ from rfl, hv₀, hMblock, fromBlocks_mulVec,
        sumElim_dotProduct_sumElim]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, zero_add,
        smul_mulVec, Matrix.one_mulVec, dotProduct,
        Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, mul_one, one_mul,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    rwa [heval] at key
  have haI : Invertible a := invertibleOfNonzero ha.ne'
  have haCI : Invertible (a : ℂ) := invertibleOfNonzero (Complex.ofReal_ne_zero.mpr ha.ne')
  have hia : (⅟a : ℝ) = a⁻¹ := invOf_eq_inv a
  have hiaC : (⅟(a : ℂ) : ℂ) = (a : ℂ)⁻¹ := invOf_eq_inv (a : ℂ)
  have hDi : Invertible ((a : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
    ⟨⅟a • 1, by rw [smul_mul_smul_comm, invOf_mul_self, one_mul, one_smul],
      by rw [smul_mul_smul_comm, mul_invOf_self, one_mul, one_smul]⟩
  have hiD : ⅟((a : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      = (⅟a : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    invOf_eq_right_inv (by rw [smul_mul_smul_comm, mul_invOf_self, one_mul, one_smul])
  set S : Matrix (Fin m) (Fin m) ℝ := P - q * ⅟a • qᵀ with hS
  have hSpd : S.PosDef := by
    have hDh : ((a : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHermitian := by
      show _ = _; rw [Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_smul, Matrix.transpose_one]
    have hSalt :
        (P - q * ⅟((a : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * qᵀ).PosDef :=
      schurComplement_posDef hDh (hMblock ▸ hM)
    rwa [hiD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      ← Matrix.mul_smul] at hSalt
  have hdetS : 0 < S.det := hSpd.det_pos
  have hSI : Invertible S :=
    Matrix.invertibleOfIsUnitDet S (isUnit_iff_ne_zero.mpr hdetS.ne')
  have hPT : Pᵀ = P := by
    ext i j
    have := congrFun (congrFun hMT (Sum.inl i)) (Sum.inl j)
    simpa [Matrix.transpose_apply, P, Matrix.toBlocks₁₁] using this

  set e : ((Fin m ⊕ Fin 1) → ℤ) ≃ (Fin m → ℤ) × ℤ :=
    { toFun := fun v => ⟨v ∘ Sum.inl, v (Sum.inr 0)⟩
      invFun := fun p => Sum.elim p.1 (fun _ => p.2)
      left_inv := fun v => by funext i; cases i with
        | inl i => rfl
        | inr j => fin_cases j; rfl
      right_inv := fun p => rfl }
  set q₀u : (Fin m → ℤ) → ℝ := fun u => ∑ i, q₀ i * (u i : ℝ)

  have hQsplit : ∀ (u : Fin m → ℤ) (k : ℤ),
      (fun i => ((Sum.elim u (fun _ => k) : (Fin m ⊕ Fin 1) → ℤ) i : ℝ))
          ⬝ᵥ (M *ᵥ fun i => ((Sum.elim u (fun _ => k) : (Fin m ⊕ Fin 1) → ℤ) i : ℝ))
        = a * (a⁻¹ * q₀u u + (k : ℝ)) ^ 2 + realQuadForm S (intCastVec u) := by
    intro u k
    have hcast : (fun i => ((Sum.elim u (fun _ => k) : (Fin m ⊕ Fin 1) → ℤ) i : ℝ))
        = Sum.elim (intCastVec u) (fun _ => (k : ℝ)) := by
      funext i; cases i with | inl i => rfl | inr j => rfl
    rw [hcast, hMblock,
      schurComplement_bilin_mulVec_eq P q ((a : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (by rw [Matrix.transpose_smul, Matrix.transpose_one])
        (intCastVec u) (fun _ => (k : ℝ))]
    have hSeq : P - q * ⅟((a : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * qᵀ = S := by
      rw [hiD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← Matrix.mul_smul]
    rw [hSeq]
    congr 1
    have hv : (⅟((a : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * qᵀ) *ᵥ intCastVec u
          + (fun _ => (k : ℝ))
        = fun _ => a⁻¹ * q₀u u + (k : ℝ) := by
      funext j
      simp only [hiD, Matrix.smul_mul, Matrix.one_mul, smul_mulVec, Matrix.mulVec,
        dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
        q₀u, q₀, intCastVec, hia, Fin.eq_zero j]
    rw [hv, smul_mulVec, Matrix.one_mulVec]
    simp only [dotProduct, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul]
    ring

  have hLsplit : ∀ (u : Fin m → ℤ) (k : ℤ),
      (∑ i, b i * ((Sum.elim u (fun _ => k) : (Fin m ⊕ Fin 1) → ℤ) i : ℂ))
        = (∑ i, b' i * (u i : ℂ)) + b₁ * (k : ℂ) := by
    intro u k
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one, b', b₁,
      Function.comp_apply]

  set β : (Fin m → ℤ) → ℂ := fun u => b₁ - (t : ℂ) * (q₀u u : ℂ)
  have htare : 0 < ((t * a : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; exact mul_pos ht ha

  have h1D : ∀ u : Fin m → ℤ,
      (∑' k : ℤ, cexp (-(π : ℂ) * ((t * a : ℝ) : ℂ) * (k : ℂ) ^ 2
          + 2 * π * (β u) * (k : ℂ)))
        = 1 / (((t * a : ℝ) : ℂ)) ^ (1 / 2 : ℂ)
          * ∑' w : ℤ, cexp (-(π : ℂ) / ((t * a : ℝ) : ℂ)
              * ((w : ℂ) + Complex.I * (β u)) ^ 2) :=
    fun u => Complex.tsum_exp_neg_quadratic htare (β u)

  set β' : ℤ → (Fin m → ℂ) :=
    fun w i => b' i + Complex.I * (a : ℂ)⁻¹ * ((w : ℂ) + Complex.I * b₁) * (q₀ i : ℂ)
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hqsum : ∀ u : Fin m → ℤ,
      (∑ i, (q₀ i : ℂ) * (u i : ℂ)) = ((q₀u u : ℝ) : ℂ) := fun u => by
    simp only [q₀u, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
  have hβ'sum : ∀ (w : ℤ) (u : Fin m → ℤ), (∑ i, (β' w) i * (u i : ℂ))
      = (∑ i, b' i * (u i : ℂ))
        + Complex.I * (a : ℂ)⁻¹ * ((w : ℂ) + Complex.I * b₁) * (q₀u u : ℂ) := fun w u => by
    rw [← hqsum u]
    simp only [β', add_mul, Finset.sum_add_distrib, Finset.mul_sum]; ring_nf

  have hExpEq : ∀ (u : Fin m → ℤ) (w : ℤ),
      (-(π : ℂ) * (t : ℂ)
            * ((a * (a⁻¹ * q₀u u) ^ 2 : ℝ) : ℂ)
          + 2 * π * (∑ i, b' i * (u i : ℂ))
          + (-(π : ℂ) / ((t * a : ℝ) : ℂ) * ((w : ℂ) + Complex.I * (β u)) ^ 2))
        = (-(π : ℂ) / ((t * a : ℝ) : ℂ) * ((w : ℂ) + Complex.I * b₁) ^ 2)
          + 2 * π * (∑ i, (β' w) i * (u i : ℂ)) := by
    intro u w
    rw [hβ'sum w u]
    simp only [β, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_inv]
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    field_simp
    ring_nf
    simp only [hI2]
    ring

  set Fuw : (Fin m → ℤ) × ℤ → ℂ := fun p =>
    cexp (-(π : ℂ) / ((t * a : ℝ) : ℂ) * ((p.2 : ℂ) + Complex.I * b₁) ^ 2)
      * thetaTerm S t (β' p.2) p.1
  have haiC : ((a : ℂ))⁻¹ = (((a⁻¹ : ℝ)) : ℂ) := by
    rw [Complex.ofReal_inv]
  have hReβ' : ∀ w i, (β' w i).re = (b' i).re - a⁻¹ * b₁.re * q₀ i := fun w i => by
    have h1 : β' w i
        = b' i + (((a⁻¹ * q₀ i : ℝ)) : ℂ) * (Complex.I * (w : ℂ) - b₁) := by
      simp only [β', haiC]; push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [h1, Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.intCast_im]
    ring
  have hR2' : Summable fun p : (Fin m → ℤ) × ℤ => ‖Fuw p‖ := by
    obtain ⟨c, hc, hQ⟩ := posDef_quadForm_lower hSpd
    set gU : Fin m → ℤ → ℝ := fun i k =>
      rexp (-(π * t * c * (k : ℝ) ^ 2)
        + 2 * π * ((b' i).re - a⁻¹ * b₁.re * q₀ i) * (k : ℝ))
    have hUmaj : Summable fun u : Fin m → ℤ => ∏ i, gU i (u i) :=
      summable_prod_fin (n := m) (f := gU)
        (fun _ _ => (Real.exp_pos _).le)
        (fun i => (summable_real_exp_quadratic_int (a := π * t * c) (by positivity)
            (2 * π * ((b' i).re - a⁻¹ * b₁.re * q₀ i))).congr
          fun k => by unfold gU; ring_nf)
    have hWmaj : Summable fun w : ℤ =>
        ‖cexp (-(π : ℂ) / ((t * a : ℝ) : ℂ)
          * ((w : ℂ) + Complex.I * b₁) ^ 2)‖ := by
      have hcoef : (-(π : ℂ) / ((t * a : ℝ) : ℂ))
          = (((-(π / (t * a))) : ℝ) : ℂ) := by push_cast; ring
      have hnorm : ∀ w : ℤ,
          ‖cexp (-(π : ℂ) / ((t * a : ℝ) : ℂ) * ((w : ℂ) + Complex.I * b₁) ^ 2)‖
            = rexp (-(π / (t * a)) * ((w : ℝ) - b₁.im) ^ 2)
              * rexp ((π / (t * a)) * b₁.re ^ 2) := fun w => by
        rw [Complex.norm_exp, hcoef, Complex.re_ofReal_mul, ← Real.exp_add]
        congr 1
        have : ((w : ℂ) + Complex.I * b₁).re = (w : ℝ) - b₁.im ∧
            ((w : ℂ) + Complex.I * b₁).im = b₁.re := by
          refine ⟨?_, ?_⟩ <;>
            simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
              Complex.mul_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
              Complex.intCast_im, zero_mul, one_mul, zero_sub,
              zero_add]; ring
        rw [show (((w : ℂ) + Complex.I * b₁) ^ 2).re
            = ((w : ℝ) - b₁.im) ^ 2 - b₁.re ^ 2 by
          rw [sq, Complex.mul_re, this.1, this.2]; ring]
        ring
      simp_rw [hnorm]
      exact (((summable_real_exp_quadratic_int (a := π / (t * a))
          (div_pos pi_pos (mul_pos ht ha)) (2 * (π / (t * a)) * b₁.im)).mul_left
        (rexp (-(π / (t * a)) * b₁.im ^ 2))).congr fun w => by
          rw [← Real.exp_add]; ring_nf).mul_right _

    have hbound : ∀ p : (Fin m → ℤ) × ℤ,
        ‖Fuw p‖ ≤ ‖cexp (-(π : ℂ) / ((t * a : ℝ) : ℂ)
            * ((p.2 : ℂ) + Complex.I * b₁) ^ 2)‖ * ∏ i, gU i (p.1 i) := fun p => by
      unfold Fuw
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      unfold thetaTerm
      rw [Complex.norm_exp,
        show (∏ i, gU i (p.1 i)) = rexp (∑ i,
          (-(π * t * c * (p.1 i : ℝ) ^ 2)
            + 2 * π * ((b' i).re - a⁻¹ * b₁.re * q₀ i) * (p.1 i : ℝ))) from
          (Real.exp_sum _ _).symm]
      apply Real.exp_le_exp.mpr
      have hre : (-(π : ℂ) * (t : ℂ) * (realQuadForm S (intCastVec p.1) : ℂ)
            + 2 * π * ∑ i, (β' p.2) i * (p.1 i : ℂ)).re
          = -(π * t * realQuadForm S (intCastVec p.1))
            + 2 * π * ∑ i, ((b' i).re - a⁻¹ * b₁.re * q₀ i) * (p.1 i : ℝ) := by
        have h1 : -(π : ℂ) * (t : ℂ) * (realQuadForm S (intCastVec p.1) : ℂ)
            = (((-(π * t * realQuadForm S (intCastVec p.1))) : ℝ) : ℂ) := by push_cast; ring
        have h2 : (2 : ℂ) * (π : ℂ) = (((2 * π) : ℝ) : ℂ) := by push_cast; ring
        rw [h1, h2, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
          Complex.re_sum]
        congr 2
        exact Finset.sum_congr rfl fun i _ => by
          rw [Complex.mul_re, hReβ' p.2 i, Complex.intCast_re, Complex.intCast_im,
            mul_zero, sub_zero]
      rw [hre]
      have hxx : intCastVec p.1 ⬝ᵥ intCastVec p.1 = ∑ i, (p.1 i : ℝ) ^ 2 := by
        simp only [dotProduct, intCastVec]
        exact Finset.sum_congr rfl fun i _ => (sq _).symm
      have hQv := hQ (intCastVec p.1); rw [hxx] at hQv
      have hsplit : (∑ i, (-(π * t * c * (p.1 i : ℝ) ^ 2)
            + 2 * π * ((b' i).re - a⁻¹ * b₁.re * q₀ i) * (p.1 i : ℝ)))
          = -(π * t) * (c * ∑ i, (p.1 i : ℝ) ^ 2)
            + (2 * π) * ∑ i, ((b' i).re - a⁻¹ * b₁.re * q₀ i) * (p.1 i : ℝ) := by
        rw [Finset.sum_add_distrib]; congr 1
        · rw [← mul_assoc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsplit]
      nlinarith [mul_pos pi_pos ht]
    exact (hUmaj.mul_of_nonneg hWmaj
        (fun u => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)
        (fun w => norm_nonneg _)).of_nonneg_of_le
      (fun p => norm_nonneg _)
      (fun p => by rw [mul_comm]; exact hbound p)

  have hdetM : M.det = a * S.det := by
    have hdD : ((a : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = a := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, pow_one]
    rw [hMblock, Matrix.det_fromBlocks₂₂, hdD, hiD, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, ← Matrix.mul_smul]
  have hpref : (1 / (((t * a : ℝ) : ℂ)) ^ (1 / 2 : ℂ))
        * (((t ^ m * S.det : ℝ) : ℂ)) ^ (-(1 / 2) : ℂ)
      = (((t ^ (m + 1) * M.det : ℝ) : ℂ)) ^ (-(1 / 2) : ℂ) := by
    have hta : (0 : ℝ) < t * a := mul_pos ht ha
    have htmS : (0 : ℝ) < t ^ m * S.det := mul_pos (pow_pos ht m) hdetS
    rw [one_div, ← Complex.cpow_neg,
      show ((t ^ (m + 1) * M.det : ℝ) : ℂ)
        = ((t * a : ℝ) : ℂ) * ((t ^ m * S.det : ℝ) : ℂ) by
          push_cast; rw [hdetM]; push_cast; ring,
      ← Complex.mul_cpow_ofReal_nonneg hta.le htmS.le]

  set Pc : Matrix (Fin m) (Fin m) ℂ := P.map ((↑) : ℝ → ℂ)
  set qc : Matrix (Fin m) (Fin 1) ℂ := q.map ((↑) : ℝ → ℂ)
  have hqcT : qcᵀ = qᵀ.map ((↑) : ℝ → ℂ) := by
    ext i j; simp [qc, Matrix.transpose_apply, Matrix.map_apply]
  have hPcT : Pcᵀ = Pc := by
    ext i j; simp only [Pc, Matrix.transpose_apply, Matrix.map_apply]
    rw [← congrFun (congrFun hPT i) j, Matrix.transpose_apply]
  have hMc : (M.map ((↑) : ℝ → ℂ))
      = fromBlocks Pc qc qcᵀ ((a : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    rw [hMblock]; ext (i | i) (j | j) <;>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.map_apply,
        Pc, qc, Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply,
        apply_ite ((↑) : ℝ → ℂ)]

  have hMI : Invertible M :=
    Matrix.invertibleOfIsUnitDet M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hMinvC : (M⁻¹).map ((↑) : ℝ → ℂ) = (M.map ((↑) : ℝ → ℂ))⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    have h1 : M.map ((↑) : ℝ → ℂ) * (M⁻¹).map ((↑) : ℝ → ℂ)
        = (M * M⁻¹).map ((↑) : ℝ → ℂ) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum,
        Complex.ofReal_mul]
    rw [h1, ← Matrix.invOf_eq_nonsing_inv, mul_invOf_self]
    ext i j; simp [Matrix.map_apply, Matrix.one_apply, apply_ite ((↑) : ℝ → ℂ)]
  have hSinvC' : (S⁻¹).map ((↑) : ℝ → ℂ) = (S.map ((↑) : ℝ → ℂ))⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    have h1 : S.map ((↑) : ℝ → ℂ) * (S⁻¹).map ((↑) : ℝ → ℂ)
        = (S * S⁻¹).map ((↑) : ℝ → ℂ) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum,
        Complex.ofReal_mul]
    rw [h1, ← Matrix.invOf_eq_nonsing_inv, mul_invOf_self]
    ext i j; simp [Matrix.map_apply, Matrix.one_apply, apply_ite ((↑) : ℝ → ℂ)]
  have hdetSc : (liftToComplex S).det = ((S.det : ℝ) : ℂ) := by
    have := (RingHom.map_det Complex.ofRealHom S).symm
    simp [RingHom.mapMatrix_apply] at this
    exact this
  have hSc : liftToComplex S = Pc - qc * ⅟(a : ℂ) • qcᵀ := by
    unfold liftToComplex; rw [hS]
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, Pc, qc,
      Matrix.smul_apply, Matrix.transpose_apply, Fin.sum_univ_one, hiaC, hia,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv, smul_eq_mul]
  have hScI : Invertible (Pc - qc * ⅟(a : ℂ) • qcᵀ) := by
    rw [← hSc]
    exact (liftToComplex S).invertibleOfIsUnitDet
      (hdetSc ▸ isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hdetS.ne'))
  have hSinvC : liftToComplex S⁻¹ = (Pc - qc * ⅟(a : ℂ) • qcᵀ)⁻¹ := by
    have h1 : liftToComplex S⁻¹ = (S⁻¹).map ((↑) : ℝ → ℂ) := rfl
    have h2 : S.map ((↑) : ℝ → ℂ) = liftToComplex S := rfl
    rw [h1, hSinvC', h2, hSc]
  have hDualSplit : ∀ (w' : Fin m → ℤ) (w : ℤ),
      cexp (-(π : ℂ) / (t : ℂ)
          * ((fun i => ((Sum.elim w' (fun _ => w) : (Fin m ⊕ Fin 1) → ℤ) i : ℂ)
                + Complex.I * b i)
            ⬝ᵥ ((M⁻¹).map ((↑) : ℝ → ℂ)
              *ᵥ fun i => ((Sum.elim w' (fun _ => w) : (Fin m ⊕ Fin 1) → ℤ) i : ℂ)
                + Complex.I * b i)))
        = cexp (-(π : ℂ) / ((t * a : ℝ) : ℂ) * ((w : ℂ) + Complex.I * b₁) ^ 2)
          * dualTerm S t (β' w) w' := by
    intro w' w
    set X : Fin m → ℂ := fun i => (w' i : ℂ) + Complex.I * b' i
    set Y : ℂ := (w : ℂ) + Complex.I * b₁
    have hcast : (fun i => ((Sum.elim w' (fun _ => w) : (Fin m ⊕ Fin 1) → ℤ) i : ℂ)
          + Complex.I * b i)
        = Sum.elim X (fun _ => Y) := by
      funext i; cases i with
      | inl i => simp [X, b']
      | inr j => fin_cases j; simp [Y, b₁]
    rw [hcast, hMinvC, hMc,
      schurComplement_inv_scalar_bilin_eq Pc qc (a : ℂ) hPcT X Y]
    unfold dualTerm complexQuadForm
    rw [hSinvC, ← Complex.exp_add]
    congr 1
    have hXshift : (X - (⅟(a : ℂ) * Y) • fun i => qc i 0)
        = fun i => (w' i : ℂ) + Complex.I * (β' w) i := by
      funext i
      have hlhs : (X - (⅟(a : ℂ) * Y) • fun i => qc i 0) i
          = ((w' i : ℂ) + Complex.I * b' i)
            - (a : ℂ)⁻¹ * ((w : ℂ) + Complex.I * b₁) * (q₀ i : ℂ) := by
        simp only [X, Y, qc, Matrix.map_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, hiaC, q₀]
      have hrhs : (w' i : ℂ) + Complex.I * (β' w) i
          = ((w' i : ℂ) + Complex.I * b' i)
            - (a : ℂ)⁻¹ * ((w : ℂ) + Complex.I * b₁) * (q₀ i : ℂ) := by
        have hβ'i : (β' w) i
            = b' i + Complex.I * (a : ℂ)⁻¹ * ((w : ℂ) + Complex.I * b₁)
              * (q₀ i : ℂ) := rfl
        rw [hβ'i, mul_add,
          show Complex.I * (Complex.I * (a : ℂ)⁻¹
              * ((w : ℂ) + Complex.I * b₁) * (q₀ i : ℂ))
            = -((a : ℂ)⁻¹ * ((w : ℂ) + Complex.I * b₁) * (q₀ i : ℂ)) by
              rw [show Complex.I * (Complex.I * (a : ℂ)⁻¹
                    * ((w : ℂ) + Complex.I * b₁) * (q₀ i : ℂ))
                  = (Complex.I * Complex.I) * ((a : ℂ)⁻¹
                    * ((w : ℂ) + Complex.I * b₁) * (q₀ i : ℂ)) from by ring,
                Complex.I_mul_I]; ring]
        ring
      rw [hlhs, hrhs]
    rw [hXshift, hiaC]
    have hcoef2 : (-(π : ℂ) / ((t * a : ℝ) : ℂ))
        = (-(π : ℂ) / (t : ℂ)) * (a : ℂ)⁻¹ := by push_cast; field_simp
    rw [hcoef2, mul_add]
    ring

  set eF : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
  have hA' : (Matrix.reindex eF eF M).PosDef := by
    refine (posDef_iff_dotProduct_mulVec).mpr ⟨?_, ?_⟩
    · show _ = _
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply,
        ← congrFun (congrFun hMT (eF.symm i)) (eF.symm j), Matrix.transpose_apply]
    · intro x hx
      have hxe : (fun i => x (eF i)) ≠ 0 := fun h => hx (funext fun j => by
        have := congrFun h (eF.symm j); simpa using this)
      have key := (posDef_iff_dotProduct_mulVec.mp hM).2 hxe
      refine lt_of_lt_of_eq key ?_
      simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply,
        Matrix.submatrix_apply, star_trivial]
      refine Fintype.sum_equiv eF (fun i => x (eF i) * ∑ j, M i j * x (eF j))
        (fun i => x i * ∑ j, M (eF.symm i) (eF.symm j) * x j) fun i => ?_
      simp only [Equiv.symm_apply_apply]
      congr 1
      exact Fintype.sum_equiv eF (fun j => M i j * x (eF j))
        (fun j => M i (eF.symm j) * x j) fun j => by
          simp only [Equiv.symm_apply_apply]

  set ePi : (Fin (m + 1) → ℤ) ≃ ((Fin m ⊕ Fin 1) → ℤ) :=
    ⟨fun w => w ∘ eF, fun v => v ∘ eF.symm,
      fun w => funext fun j => congrArg w (eF.apply_symm_apply j),
      fun v => funext fun i => congrArg v (eF.symm_apply_apply i)⟩

  have hQeq : ∀ w : Fin (m + 1) → ℤ,
      realQuadForm (Matrix.reindex eF eF M) (intCastVec w)
        = (fun i => ((ePi w) i : ℝ)) ⬝ᵥ (M *ᵥ fun i => ((ePi w) i : ℝ)) := fun w => by
    simp only [realQuadForm, intCastVec, dotProduct, Matrix.mulVec, Matrix.reindex_apply,
      Matrix.submatrix_apply, ePi, Equiv.coe_fn_mk, Function.comp_apply]
    exact Fintype.sum_equiv eF.symm _ _ fun i => by
      simp only [Equiv.apply_symm_apply]
      exact congrArg _ (Fintype.sum_equiv eF.symm _ _ fun i' => by
        simp only [Equiv.apply_symm_apply])
  have hLeq : ∀ w : Fin (m + 1) → ℤ,
      (∑ j, (b ∘ eF.symm) j * (w j : ℂ)) = ∑ i, b i * ((ePi w) i : ℂ) := fun w =>
    Fintype.sum_equiv eF.symm _ _ fun j => by
      simp only [ePi, Equiv.coe_fn_mk, Function.comp_apply, Equiv.apply_symm_apply]

  let LB : ((Fin m ⊕ Fin 1) → ℤ) → ℂ := fun v =>
    cexp (-(π : ℂ) * t
        * (((fun i => (v i : ℝ)) ⬝ᵥ (M *ᵥ fun i => (v i : ℝ)) : ℝ) : ℂ)
      + 2 * π * ∑ i, b i * (v i : ℂ))
  let RB : ((Fin m ⊕ Fin 1) → ℤ) → ℂ := fun v =>
    cexp (-(π : ℂ) / t *
      ((fun i => (v i : ℂ) + Complex.I * b i) ⬝ᵥ
        ((M⁻¹).map ((↑) : ℝ → ℂ) *ᵥ fun i => (v i : ℂ) + Complex.I * b i)))
  have hLBsum : Summable LB := by
    refine (Equiv.summable_iff ePi).mp
      (((summable_thetaTerm hA' ht (b ∘ eF.symm)).of_norm).congr fun w => ?_)
    show thetaTerm _ _ _ w = LB (ePi w)
    simp only [thetaTerm, LB, hQeq w, hLeq w]
  have hLHSsum : Summable fun p : (Fin m → ℤ) × ℤ => LB (e.symm p) :=
    (e.symm.summable_iff (f := LB)).mpr hLBsum

  have hRBsum : Summable RB := by
    refine (Equiv.summable_iff ePi).mp
      (((summable_dualTerm hA' ht (b ∘ eF.symm)).of_norm).congr fun w => ?_)
    show dualTerm _ _ _ w = RB (ePi w)
    simp only [dualTerm, complexQuadForm, liftToComplex, RB, Matrix.inv_reindex]
    congr 2
    simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.map_apply, ePi, Equiv.coe_fn_mk,
      Function.comp_apply]
    exact Fintype.sum_equiv eF.symm _ _ fun i => by
      simp only [Equiv.apply_symm_apply]
      exact congrArg₂ _ rfl (Fintype.sum_equiv eF.symm _ _ fun i' => by
        simp only [Equiv.apply_symm_apply])
  have hRHSsum : Summable fun p : (Fin m → ℤ) × ℤ => RB (e.symm p) :=
    (e.symm.summable_iff (f := RB)).mpr hRBsum

  have hLHSrw : ∀ p : (Fin m → ℤ) × ℤ,
      LB (e.symm p)
        = cexp (-(π : ℂ) * t * (realQuadForm S (intCastVec p.1) : ℂ)
              + 2 * π * (∑ i, b' i * (p.1 i : ℂ))
            + (-(π : ℂ) * t * ((a * (a⁻¹ * q₀u p.1) ^ 2 : ℝ) : ℂ)))
          * cexp (-(π : ℂ) * ((t * a : ℝ) : ℂ) * (p.2 : ℂ) ^ 2
              + 2 * π * (β p.1) * (p.2 : ℂ)) := fun p => by
    show cexp _ = _
    rw [show e.symm p = Sum.elim p.1 (fun _ => p.2) from rfl,
      hQsplit p.1 p.2, hLsplit p.1 p.2, ← Complex.exp_add]
    congr 1; simp only [β]; push_cast; field_simp; ring

  have hFuwEq : ∀ p : (Fin m → ℤ) × ℤ,
      cexp (-(π : ℂ) * t * (realQuadForm S (intCastVec p.1) : ℂ)
            + 2 * π * (∑ i, b' i * (p.1 i : ℂ))
          + (-(π : ℂ) * t * ((a * (a⁻¹ * q₀u p.1) ^ 2 : ℝ) : ℂ)))
        * cexp (-(π : ℂ) / ((t * a : ℝ) : ℂ) * ((p.2 : ℂ) + Complex.I * (β p.1)) ^ 2)
      = Fuw p := fun p => by
    unfold Fuw thetaTerm realQuadForm; rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have key := hExpEq p.1 p.2
    linear_combination key

  have hR2'a : Summable Fuw := hR2'.of_norm
  have hFuwcomm : (∑' u, ∑' w, Fuw (u, w)) = ∑' w, ∑' u, Fuw (u, w) :=
    (Summable.tsum_comm (f := fun u w => Fuw (u, w))
      (show Summable (Function.uncurry fun u w => Fuw (u, w)) from hR2'a)).symm
  have hRHScomm : (∑' (w' : Fin m → ℤ), ∑' (w : ℤ), RB (e.symm (w', w)))
      = ∑' (w : ℤ), ∑' (w' : Fin m → ℤ), RB (e.symm (w', w)) :=
    (Summable.tsum_comm (f := fun w' w => RB (e.symm (w', w)))
      (show Summable (Function.uncurry fun w' w => RB (e.symm (w', w))) from
        hRHSsum)).symm
  show (∑' v, LB v) = (((t ^ (m + 1) * M.det : ℝ) : ℂ)) ^ (-(1 / 2) : ℂ) * ∑' w, RB w
  calc (∑' v, LB v)
      = ∑' p : (Fin m → ℤ) × ℤ, LB (e.symm p) := (e.symm.tsum_eq LB).symm
    _ = ∑' u : Fin m → ℤ, ∑' k : ℤ,
          cexp (-(π : ℂ) * t * (realQuadForm S (intCastVec u) : ℂ)
                + 2 * π * (∑ i, b' i * (u i : ℂ))
              + (-(π : ℂ) * t * ((a * (a⁻¹ * q₀u u) ^ 2 : ℝ) : ℂ)))
            * cexp (-(π : ℂ) * ((t * a : ℝ) : ℂ) * (k : ℂ) ^ 2
                + 2 * π * (β u) * (k : ℂ)) := by
        rw [tsum_congr hLHSrw, (hLHSsum.congr hLHSrw).tsum_prod]
    _ = 1 / (((t * a : ℝ) : ℂ)) ^ (1 / 2 : ℂ)
          * ∑' u : Fin m → ℤ, ∑' w : ℤ, Fuw (u, w) := by
        rw [← tsum_mul_left]
        exact tsum_congr fun u => by
          rw [tsum_mul_left, h1D u, ← mul_assoc,
            mul_comm _ (1 / (((t * a : ℝ) : ℂ)) ^ (1 / 2 : ℂ)), mul_assoc,
            ← tsum_mul_left]
          exact congrArg _ (tsum_congr fun w => hFuwEq (u, w))
    _ = 1 / (((t * a : ℝ) : ℂ)) ^ (1 / 2 : ℂ)
          * ∑' w : ℤ, cexp (-(π : ℂ) / ((t * a : ℝ) : ℂ)
                * ((w : ℂ) + Complex.I * b₁) ^ 2)
              * ((((t ^ m * S.det : ℝ) : ℂ)) ^ (-(1 / 2) : ℂ)
                  * ∑' w', dualTerm S t (β' w) w') := by
        rw [hFuwcomm]
        exact congrArg _ (tsum_congr fun w => by
          simp only [Fuw]; rw [tsum_mul_left]
          exact congrArg _ (IH S hSpd ht (β' w)))
    _ = (((t ^ (m + 1) * M.det : ℝ) : ℂ)) ^ (-(1 / 2) : ℂ)
          * ∑' w : ℤ, ∑' w' : Fin m → ℤ, RB (e.symm (w', w)) := by
        have hperm : ∀ w : ℤ,
            cexp (-(π : ℂ) / ((t * a : ℝ) : ℂ) * ((w : ℂ) + Complex.I * b₁) ^ 2)
                * ((((t ^ m * S.det : ℝ) : ℂ)) ^ (-(1 / 2) : ℂ)
                    * ∑' w', dualTerm S t (β' w) w')
              = (((t ^ m * S.det : ℝ) : ℂ)) ^ (-(1 / 2) : ℂ)
                * ∑' w', RB (e.symm (w', w)) := fun w => by
          rw [← mul_assoc,
            mul_comm _ ((((t ^ m * S.det : ℝ) : ℂ)) ^ (-(1 / 2) : ℂ)), mul_assoc,
            ← tsum_mul_left]
          exact congrArg _ (tsum_congr fun w' => (hDualSplit w' w).symm)
        rw [tsum_congr hperm, tsum_mul_left, ← mul_assoc, hpref]
    _ = (((t ^ (m + 1) * M.det : ℝ) : ℂ)) ^ (-(1 / 2) : ℂ) * ∑' w, RB w := by
        rw [← hRHScomm, ← hRHSsum.tsum_prod, e.symm.tsum_eq]

end InductionStep

/-! ### Weighted summability and differentiation under `tsum` -/

section PolynomialWeight

variable {n : ℕ} {ι : Type*} {A : Matrix (Fin n) (Fin n) ℝ}

/-- The modulus of a theta term is the Gaussian `e^{-π t Q_A v + 2π b.re ⬝ v}`. -/
lemma norm_thetaTerm (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (b : Fin n → ℂ) (v : Fin n → ℤ) :
    ‖thetaTerm A t b v‖
      = rexp (-(π * t * realQuadForm A (intCastVec v)) + ∑ i, (2 * π * (b i).re) * (v i : ℝ)) := by
  unfold thetaTerm
  rw [Complex.norm_exp]
  congr 1
  have h1 : -(π : ℂ) * (t : ℂ) * (realQuadForm A (intCastVec v) : ℂ)
      = (((-(π * t * realQuadForm A (intCastVec v))) : ℝ) : ℂ) := by push_cast; ring
  have h2 : (2 : ℂ) * (π : ℂ) = (((2 * π) : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Complex.mul_re]
    simp only [Complex.intCast_re, Complex.intCast_im]
    ring

private lemma abs_linForm_le (γ : Fin n → ℝ) (v : Fin n → ℤ) :
    |∑ i, γ i * (v i : ℝ)| ≤ (∑ i, |γ i|) * (1 + ∑ i, (v i : ℝ) ^ 2) := by
  have h1 : |∑ i, γ i * (v i : ℝ)| ≤ ∑ i, |γ i| * |(v i : ℝ)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => abs_mul _ _
  have h2 : ∀ i, |γ i| * |(v i : ℝ)| ≤ |γ i| * (1 + ∑ j, (v j : ℝ) ^ 2) := by
    intro i
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hs := Finset.single_le_sum (f := fun j => (v j : ℝ) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
    nlinarith [abs_nonneg ((v i : ℝ)), sq_abs ((v i : ℝ))]
  calc |∑ i, γ i * (v i : ℝ)| ≤ ∑ i, |γ i| * |(v i : ℝ)| := h1
    _ ≤ ∑ i, |γ i| * (1 + ∑ j, (v j : ℝ) ^ 2) := Finset.sum_le_sum fun i _ => h2 i
    _ = (∑ i, |γ i|) * (1 + ∑ j, (v j : ℝ) ^ 2) := (Finset.sum_mul _ _ _).symm

private lemma summable_exp_neg_sum_sq_add_lin {c : ℝ} (hc : 0 < c) (r : Fin n → ℝ) :
    Summable fun v : Fin n → ℤ =>
      rexp (-(c * ∑ i, (v i : ℝ) ^ 2) + ∑ i, r i * (v i : ℝ)) := by
  have hkey : ∀ v : Fin n → ℤ, -(c * ∑ i, (v i : ℝ) ^ 2) + ∑ i, r i * (v i : ℝ)
      = ∑ i, (-(c * (v i : ℝ) ^ 2) + r i * (v i : ℝ)) := fun v => by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  have hrew : (fun v : Fin n → ℤ => rexp (-(c * ∑ i, (v i : ℝ) ^ 2) + ∑ i, r i * (v i : ℝ)))
      = fun v => ∏ i, rexp (-(c * (v i : ℝ) ^ 2) + r i * (v i : ℝ)) := by
    funext v
    rw [hkey v, Real.exp_sum]
  rw [hrew]
  exact summable_prod_fin (n := n) (f := fun i k => rexp (-(c * (k : ℝ) ^ 2) + r i * (k : ℝ)))
    (fun _ _ => (Real.exp_pos _).le)
    (fun i => summable_real_exp_quadratic_int hc (r i))

private lemma one_add_pow_le_mul_exp {M : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ M ≤ C * rexp (δ * x) := by
  have hpos : (0:ℝ) < δ / (M + 1) := by positivity
  have hmain : ∀ x : ℝ, 0 ≤ x → 1 + x ≤ (1 + 1 / (δ / (M + 1))) * rexp ((δ / (M + 1)) * x) := by
    intro x hx
    have h1 : 1 ≤ rexp ((δ / (M + 1)) * x) := Real.one_le_exp (by positivity)
    have h3 : (δ / (M + 1)) * x ≤ rexp ((δ / (M + 1)) * x) := by
      have := Real.add_one_le_exp ((δ / (M + 1)) * x)
      linarith
    have h2 : x ≤ (1 / (δ / (M + 1))) * rexp ((δ / (M + 1)) * x) := by
      calc x = (1 / (δ / (M + 1))) * ((δ / (M + 1)) * x) := by field_simp
        _ ≤ (1 / (δ / (M + 1))) * rexp ((δ / (M + 1)) * x) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
    calc 1 + x ≤ rexp ((δ / (M + 1)) * x) + (1 / (δ / (M + 1))) * rexp ((δ / (M + 1)) * x) :=
          add_le_add h1 h2
      _ = (1 + 1 / (δ / (M + 1))) * rexp ((δ / (M + 1)) * x) := by ring
  refine ⟨(1 + 1 / (δ / (M + 1))) ^ M, by positivity, fun x hx => ?_⟩
  have h := hmain x hx
  have hx0 : 0 ≤ 1 + x := by linarith
  have hexp : (rexp ((δ / (M + 1)) * x)) ^ M = rexp ((δ / (M + 1)) * x * M) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc (1 + x) ^ M ≤ ((1 + 1 / (δ / (M + 1))) * rexp ((δ / (M + 1)) * x)) ^ M :=
        pow_le_pow_left₀ hx0 h M
    _ = (1 + 1 / (δ / (M + 1))) ^ M * (rexp ((δ / (M + 1)) * x)) ^ M := mul_pow ..
    _ = (1 + 1 / (δ / (M + 1))) ^ M * rexp ((δ / (M + 1)) * x * M) := by rw [hexp]
    _ ≤ (1 + 1 / (δ / (M + 1))) ^ M * rexp (δ * x) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hx0' : 0 ≤ δ * x := by positivity
        have hle : (M : ℝ) / ((M : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        calc δ / ((M : ℝ) + 1) * x * (M : ℝ) = δ * x * ((M : ℝ) / ((M : ℝ) + 1)) := by ring
          _ ≤ δ * x * 1 := mul_le_mul_of_nonneg_left hle hx0'
          _ = δ * x := by ring

private lemma summable_poly_mul_exp_neg_sum_sq {c : ℝ} (hc : 0 < c) (M : ℕ) (r : Fin n → ℝ) :
    Summable fun v : Fin n → ℤ =>
      (1 + ∑ i, (v i : ℝ) ^ 2) ^ M * rexp (-(c * ∑ i, (v i : ℝ) ^ 2) + ∑ i, r i * (v i : ℝ)) := by
  obtain ⟨K, hK, hbound⟩ := one_add_pow_le_mul_exp (M := M) (δ := c / 2) (by positivity)
  refine ((summable_exp_neg_sum_sq_add_lin (c := c / 2) (by positivity) r).mul_left K).of_nonneg_of_le
    (fun v => by positivity) fun v => ?_
  have hx : 0 ≤ ∑ i, (v i : ℝ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h := hbound _ hx
  refine le_trans (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le) (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The modulus of a dual theta term is a Gaussian whose exponent is the difference of two quadratic forms in `A⁻¹`, one in the real and one in the imaginary part of the shift. -/
lemma norm_dualTerm (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (b : Fin n → ℂ) (w : Fin n → ℤ) :
    ‖dualTerm A t b w‖ = rexp ((π / t) * realQuadForm A⁻¹ (fun i => (b i).re)
      - (π / t) * realQuadForm A⁻¹ (fun i => (w i : ℝ) - (b i).im)) := by
  unfold dualTerm
  rw [Complex.norm_exp]
  congr 1
  have hcoef : -(π : ℂ) / (t : ℂ) = (((-(π / t)) : ℝ) : ℂ) := by push_cast; ring
  have hre : (fun i => ((w i : ℂ) + Complex.I * b i).re) = fun i => (w i : ℝ) - (b i).im := by
    funext i
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_add, sub_eq_add_neg]
  have him : (fun i => ((w i : ℂ) + Complex.I * b i).im) = fun i => (b i).re := by
    funext i
    simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_add]
  rw [hcoef, Complex.re_ofReal_mul, complexQuadForm_liftToComplex_re, hre, him]
  ring

private lemma abs_dualLin_le (B : Matrix (Fin n) (Fin n) ℂ) (Φ : Fin n → ℝ) (b : Fin n → ℂ)
    (w : Fin n → ℤ) :
    ‖∑ i, (Φ i : ℂ) * (B *ᵥ fun k => (w k : ℂ) + Complex.I * b k) i‖
      ≤ (∑ i, ‖Φ i‖ * ∑ k, ‖B i k‖) * (1 + ∑ k, ‖b k‖)
        * (1 + ∑ k, (w k : ℝ) ^ 2) := by
  set S : ℝ := ∑ i, ‖Φ i‖ * ∑ k, ‖B i k‖
  set Sb : ℝ := ∑ k, ‖b k‖
  set W : ℝ := 1 + ∑ k, (w k : ℝ) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun k _ => norm_nonneg _)
  have hSb : 0 ≤ Sb := Finset.sum_nonneg fun k _ => norm_nonneg _
  have hW : 1 ≤ W := by
    have h0 : 0 ≤ ∑ k, (w k : ℝ) ^ 2 := by positivity
    simp only [W]; linarith
  have hzk : ∀ k, ‖(w k : ℂ) + Complex.I * b k‖ ≤ (1 + Sb) * W := by
    intro k
    have h1 : ‖(w k : ℂ) + Complex.I * b k‖ ≤ ‖(w k : ℂ)‖ + ‖b k‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_I, one_mul]
    have h2 : ‖(w k : ℂ)‖ = |(w k : ℝ)| := Complex.norm_intCast _
    have h3 : |(w k : ℝ)| ≤ 1 + (w k : ℝ) ^ 2 := by
      nlinarith [abs_nonneg ((w k : ℝ)), sq_abs ((w k : ℝ))]
    have h4 : (w k : ℝ) ^ 2 ≤ ∑ j, (w j : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun j => (w j : ℝ) ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ k)
    have h5 : ‖b k‖ ≤ Sb :=
      Finset.single_le_sum (f := fun j => ‖b j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ k)
    have h6 : ‖b k‖ ≤ Sb * W := by
      have h := mul_le_mul h5 hW zero_le_one hSb
      simpa using h
    have h7 : (1 : ℝ) + (w k : ℝ) ^ 2 ≤ W := by simp only [W]; linarith
    have h8 : ‖(w k : ℂ)‖ ≤ 1 + (w k : ℝ) ^ 2 := by rw [h2]; exact h3
    have h9 : (1 + Sb) * W = W + Sb * W := by ring
    linarith
  calc ‖∑ i, (Φ i : ℂ) * (B *ᵥ fun k => (w k : ℂ) + Complex.I * b k) i‖
      ≤ ∑ i, ‖(Φ i : ℂ) * (B *ᵥ fun k => (w k : ℂ) + Complex.I * b k) i‖ :=
        norm_sum_le _ _
    _ = ∑ i, ‖Φ i‖ * ‖(B *ᵥ fun k => (w k : ℂ) + Complex.I * b k) i‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real]
    _ ≤ ∑ i, ‖Φ i‖ * (∑ k, ‖B i k‖ * ((1 + Sb) * W)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hstep : ‖(B *ᵥ fun k => (w k : ℂ) + Complex.I * b k) i‖
            ≤ ∑ k, ‖B i k‖ * ‖(w k : ℂ) + Complex.I * b k‖ := by
          simp only [Matrix.mulVec, dotProduct]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun k _ => by rw [norm_mul]
        refine hstep.trans (Finset.sum_le_sum fun k _ => ?_)
        exact mul_le_mul_of_nonneg_left (hzk k) (norm_nonneg _)
    _ = ∑ i, ‖Φ i‖ * (∑ k, ‖B i k‖) * ((1 + Sb) * W) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul]
        ring
    _ = S * (1 + Sb) * W := by
        rw [← Finset.sum_mul]
        simp only [S, Sb, W]
        ring
    _ = (∑ i, ‖Φ i‖ * ∑ k, ‖B i k‖) * (1 + ∑ k, ‖b k‖) * (1 + ∑ k, (w k : ℝ) ^ 2) := by
        simp only [S, Sb, W]

private lemma prod_le_prod_of_nonneg (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine mul_le_mul (h a (Finset.mem_insert_self a s)) (ih ?_ ?_)
      (Finset.prod_nonneg ?_) (le_trans (hf a (Finset.mem_insert_self a s))
        (h a (Finset.mem_insert_self a s)))
    · exact fun i hi => hf i (Finset.mem_insert_of_mem hi)
    · exact fun i hi => h i (Finset.mem_insert_of_mem hi)
    · exact fun i hi => hf i (Finset.mem_insert_of_mem hi)

private lemma prod_linForm_le (γ : Fin n → Fin n → ℝ) (T' : Finset (Fin n)) (v : Fin n → ℤ) :
    (∏ j ∈ T', ‖∑ i, γ j i * (v i : ℝ)‖)
      ≤ (∏ j ∈ T', ∑ i, ‖γ j i‖) * (1 + ∑ i, (v i : ℝ) ^ 2) ^ T'.card := by
  have h1 : ∀ j ∈ T', ‖∑ i, γ j i * (v i : ℝ)‖
      ≤ (∑ i, ‖γ j i‖) * (1 + ∑ i, (v i : ℝ) ^ 2) := fun j _ => abs_linForm_le (γ j) v
  calc (∏ j ∈ T', ‖∑ i, γ j i * (v i : ℝ)‖)
      ≤ ∏ j ∈ T', ((∑ i, ‖γ j i‖) * (1 + ∑ i, (v i : ℝ) ^ 2)) :=
        prod_le_prod_of_nonneg T' (fun j _ => norm_nonneg _) h1
    _ = (∏ j ∈ T', ∑ i, ‖γ j i‖) * (1 + ∑ i, (v i : ℝ) ^ 2) ^ T'.card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- A real functional paired against the complexified matrix applied to a real vector is the complexification of the real pairing. -/
lemma dualLin_liftToComplex (B : Matrix (Fin n) (Fin n) ℝ) (Φ γ : Fin n → ℝ) :
    (∑ i, (Φ i : ℂ) * ((liftToComplex B) *ᵥ fun k => (γ k : ℂ)) i)
      = ((Φ ⬝ᵥ (B *ᵥ γ) : ℝ) : ℂ) := by
  simp only [dotProduct, Matrix.mulVec, liftToComplex, Matrix.map_apply,
    Complex.ofReal_sum, Complex.ofReal_mul]

/-- The pairing of a real functional `Φ` with the matrix-`M` image of a complex point `z`. -/
def dualForm (Φ : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) : ℂ :=
  ∑ i, (Φ i : ℂ) * (M *ᵥ z) i

/-- The pairing `dualForm Φ M` is affine: shifting the point by `s • γ` subtracts `s * dualForm Φ M γ`. -/
lemma dualForm_shift (Φ : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℂ) (z γ : Fin n → ℂ) (s : ℂ) :
    dualForm Φ M (z - s • γ) = dualForm Φ M z - s * dualForm Φ M γ := by
  have hmv : M *ᵥ (z - s • γ) = M *ᵥ z - s • (M *ᵥ γ) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
  unfold dualForm
  rw [hmv]
  have hterm : ∀ i, (Φ i : ℂ) * ((M *ᵥ z - s • (M *ᵥ γ)) i)
      = ((Φ i : ℂ) * (M *ᵥ z) i - s * ((Φ i : ℂ) * (M *ᵥ γ) i)) := fun i => by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, Finset.mul_sum]

/-- The complex quadratic form of a symmetric matrix expands around a shifted point with the symmetric pairing in the cross term. -/
lemma cQuad_sub_smul {M : Matrix (Fin n) (Fin n) ℂ} (hM : Mᵀ = M) (z γ : Fin n → ℂ) (s : ℂ) :
    (z - s • γ) ⬝ᵥ (M *ᵥ (z - s • γ))
      = z ⬝ᵥ (M *ᵥ z) - 2 * s * (γ ⬝ᵥ (M *ᵥ z)) + s ^ 2 * (γ ⬝ᵥ (M *ᵥ γ)) := by
  have hsym : ∀ x y : Fin n → ℂ, x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
    intro x y
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]
  have hmv : M *ᵥ (z - s • γ) = M *ᵥ z - s • (M *ᵥ γ) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
  rw [hmv, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, hsym z γ]
  ring

/-- The complexification of the inverse of a positive definite matrix is symmetric. -/
lemma liftToComplex_inv_transpose (hA : A.PosDef) :
    (liftToComplex A⁻¹)ᵀ = liftToComplex A⁻¹ := by
  have hAs : Aᵀ = A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA.1
  have hinv : A⁻¹ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hAs]
  have hsym : ∀ i j, A⁻¹ i j = A⁻¹ j i := by
    intro i j
    have h := congrFun (congrFun hinv j) i
    simpa [Matrix.transpose_apply] using h
  unfold liftToComplex
  ext i j
  simp only [Matrix.transpose_apply, Matrix.map_apply, hsym i j]

private lemma summable_weighted_thetaTerm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {t : ℝ}
    (ht : 0 < t) {c : ℝ} (hc : 0 < c)
    (hQ : ∀ x : Fin n → ℝ, c * (x ⬝ᵥ x) ≤ realQuadForm A x)
    (b : Fin n → ℂ) (T' : Finset (Fin n)) (γ : Fin n → Fin n → ℝ) :
    Summable fun v : Fin n → ℤ =>
      (∏ j ∈ T', ‖∑ i, γ j i * (v i : ℝ)‖) * ‖thetaTerm A t b v‖ := by
  have _ := hA
  obtain ⟨C, hC, hbound⟩ :=
    one_add_pow_le_mul_exp (M := T'.card) (δ := π * t * c / 2) (by positivity)
  set r : Fin n → ℝ := fun i => 2 * π * (b i).re
  set Kp : ℝ := ∏ j ∈ T', ∑ i, ‖γ j i‖
  have hKp : 0 ≤ Kp := Finset.prod_nonneg fun j _ => Finset.sum_nonneg fun i _ => norm_nonneg _
  refine ((summable_exp_neg_sum_sq_add_lin (c := π * t * c / 2) (by positivity) r).mul_left
    (Kp * C)).of_nonneg_of_le (fun v => by positivity) fun v => ?_
  have hSg : 0 ≤ ∑ i, (v i : ℝ) ^ 2 := by positivity
  have hQv : c * ∑ i, (v i : ℝ) ^ 2 ≤ realQuadForm A (intCastVec v) := by
    rw [← intCastVec_dot v]; exact hQ _
  have hb1 : rexp (-(π * t * realQuadForm A (intCastVec v)) + ∑ i, r i * (v i : ℝ))
      ≤ rexp (-(π * t * c * ∑ i, (v i : ℝ) ^ 2) + ∑ i, r i * (v i : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hπt : 0 ≤ π * t := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hQv hπt]
  rw [norm_thetaTerm]
  refine (mul_le_mul (prod_linForm_le γ T' v) hb1 (Real.exp_pos _).le (by positivity)).trans
    ?_
  rw [show (∏ j ∈ T', ∑ i, ‖γ j i‖) = Kp from rfl]
  calc Kp * (1 + ∑ i, (v i : ℝ) ^ 2) ^ T'.card
        * rexp (-(π * t * c * ∑ i, (v i : ℝ) ^ 2) + ∑ i, r i * (v i : ℝ))
      = Kp * ((1 + ∑ i, (v i : ℝ) ^ 2) ^ T'.card
          * rexp (-(π * t * c * ∑ i, (v i : ℝ) ^ 2) + ∑ i, r i * (v i : ℝ))) := by ring
    _ ≤ Kp * ((C * rexp ((π * t * c / 2) * ∑ i, (v i : ℝ) ^ 2))
          * rexp (-(π * t * c * ∑ i, (v i : ℝ) ^ 2) + ∑ i, r i * (v i : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hKp
        exact mul_le_mul_of_nonneg_right (hbound _ hSg) (Real.exp_pos _).le
    _ = Kp * C * rexp (-(π * t * c / 2 * ∑ i, (v i : ℝ) ^ 2) + ∑ i, r i * (v i : ℝ)) := by
        have hexp : rexp ((π * t * c / 2) * ∑ i, (v i : ℝ) ^ 2)
            * rexp (-(π * t * c * ∑ i, (v i : ℝ) ^ 2) + ∑ i, r i * (v i : ℝ))
            = rexp (-(π * t * c / 2 * ∑ i, (v i : ℝ) ^ 2) + ∑ i, r i * (v i : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [show Kp * ((C * rexp ((π * t * c / 2) * ∑ i, (v i : ℝ) ^ 2))
              * rexp (-(π * t * c * ∑ i, (v i : ℝ) ^ 2) + ∑ i, r i * (v i : ℝ)))
            = Kp * C * (rexp ((π * t * c / 2) * ∑ i, (v i : ℝ) ^ 2)
              * rexp (-(π * t * c * ∑ i, (v i : ℝ) ^ 2) + ∑ i, r i * (v i : ℝ))) from by ring,
          hexp]

private lemma summable_weighted_dualTerm (_hA : A.PosDef) {t : ℝ}
    (ht : 0 < t) {c : ℝ} (hc : 0 < c)
    (hQ : ∀ x : Fin n → ℝ, c * (x ⬝ᵥ x) ≤ realQuadForm A⁻¹ x)
    (b : Fin n → ℂ) (T' : Finset (Fin n)) (γ : Fin n → Fin n → ℝ) :
    Summable fun w : Fin n → ℤ =>
      (∏ j ∈ T', ‖∑ i, (γ j i : ℂ) * ((liftToComplex A⁻¹) *ᵥ
          fun k => (w k : ℂ) + Complex.I * b k) i‖)
        * rexp (-(π * c / (4 * t) * ∑ i, (w i : ℝ) ^ 2)) := by
  have _ := hQ
  obtain ⟨C, hC, hbound⟩ :=
    one_add_pow_le_mul_exp (M := T'.card) (δ := π * c / (8 * t)) (by positivity)
  set r : Fin n → ℝ := fun _ => 0
  set Kp : ℝ := ∏ j ∈ T', ((∑ i, ‖γ j i‖ * ∑ k, ‖(liftToComplex A⁻¹) i k‖)
    * (1 + ∑ k, ‖b k‖))
  have hKp : 0 ≤ Kp := Finset.prod_nonneg fun j _ => by
    refine mul_nonneg (Finset.sum_nonneg fun i _ => ?_) (by positivity)
    exact mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun k _ => norm_nonneg _)
  refine ((summable_exp_neg_sum_sq_add_lin (c := π * c / (8 * t)) (by positivity) r).mul_left
    (Kp * C)).of_nonneg_of_le (fun w => by positivity) fun w => ?_
  have hSg : 0 ≤ ∑ i, (w i : ℝ) ^ 2 := by positivity
  have hprod : (∏ j ∈ T', ‖∑ i, (γ j i : ℂ) * ((liftToComplex A⁻¹) *ᵥ
        fun k => (w k : ℂ) + Complex.I * b k) i‖)
      ≤ Kp * (1 + ∑ i, (w i : ℝ) ^ 2) ^ T'.card := by
    have h1 : ∀ j ∈ T', ‖∑ i, (γ j i : ℂ) * ((liftToComplex A⁻¹) *ᵥ
          fun k => (w k : ℂ) + Complex.I * b k) i‖
        ≤ ((∑ i, ‖γ j i‖ * ∑ k, ‖(liftToComplex A⁻¹) i k‖) * (1 + ∑ k, ‖b k‖))
          * (1 + ∑ i, (w i : ℝ) ^ 2) := fun j _ => abs_dualLin_le _ (γ j) b w
    calc (∏ j ∈ T', ‖∑ i, (γ j i : ℂ) * ((liftToComplex A⁻¹) *ᵥ
          fun k => (w k : ℂ) + Complex.I * b k) i‖)
        ≤ ∏ j ∈ T', (((∑ i, ‖γ j i‖ * ∑ k, ‖(liftToComplex A⁻¹) i k‖)
            * (1 + ∑ k, ‖b k‖)) * (1 + ∑ i, (w i : ℝ) ^ 2)) :=
          prod_le_prod_of_nonneg T' (fun j _ => norm_nonneg _) h1
      _ = Kp * (1 + ∑ i, (w i : ℝ) ^ 2) ^ T'.card := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  refine (mul_le_mul hprod le_rfl (Real.exp_pos _).le (by positivity)).trans ?_
  have hr : ∑ i : Fin n, r i * (w i : ℝ) = 0 := by simp only [r]; simp
  calc Kp * (1 + ∑ i, (w i : ℝ) ^ 2) ^ T'.card * rexp (-(π * c / (4 * t) * ∑ i, (w i : ℝ) ^ 2))
      = Kp * ((1 + ∑ i, (w i : ℝ) ^ 2) ^ T'.card
          * rexp (-(π * c / (4 * t) * ∑ i, (w i : ℝ) ^ 2))) := by ring
    _ ≤ Kp * ((C * rexp ((π * c / (8 * t)) * ∑ i, (w i : ℝ) ^ 2))
          * rexp (-(π * c / (4 * t) * ∑ i, (w i : ℝ) ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ hKp
        exact mul_le_mul_of_nonneg_right (hbound _ hSg) (Real.exp_pos _).le
    _ = Kp * C * (rexp (-(π * c / (8 * t) * ∑ i, (w i : ℝ) ^ 2) + ∑ i, r i * (w i : ℝ))) := by
        rw [show Kp * ((C * rexp ((π * c / (8 * t)) * ∑ i, (w i : ℝ) ^ 2))
              * rexp (-(π * c / (4 * t) * ∑ i, (w i : ℝ) ^ 2)))
            = Kp * C * (rexp ((π * c / (8 * t)) * ∑ i, (w i : ℝ) ^ 2)
              * rexp (-(π * c / (4 * t) * ∑ i, (w i : ℝ) ^ 2))) from by ring]
        congr 3
        rw [← Real.exp_add]
        congr 1
        rw [hr]
        ring

private lemma hasDerivAt_tsum_theta (hA : A.PosDef) {t : ℝ} (ht : 0 < t)
    {c : ℝ} (hc : 0 < c) (hQ : ∀ x : Fin n → ℝ, c * (x ⬝ᵥ x) ≤ realQuadForm A x)
    (b : Fin n → ℂ) (γ : Fin n → ℝ) (F : (Fin n → ℤ) → ℂ)
    (hF0 : Summable fun v => F v * thetaTerm A t b v)
    (hF : Summable fun v => ‖F v‖ * (2 * π) * ‖(((∑ i, γ i * (v i : ℝ)) : ℝ) : ℂ)‖
      * ‖thetaTerm A t b v‖) :
    HasDerivAt (fun s : ℝ => ∑' v : Fin n → ℤ,
        F v * thetaTerm A t (fun i => b i + (s : ℂ) * (Complex.I * (γ i : ℂ))) v)
      (2 * π * Complex.I * ∑' v : Fin n → ℤ,
        F v * (((∑ i, γ i * (v i : ℝ)) : ℝ) : ℂ) * thetaTerm A t b v) 0 := by
  have _ := hA
  have _ := ht
  have _ := hc
  have _ := hQ
  set L : (Fin n → ℤ) → ℂ := fun v => Complex.I * (((2 * π * ∑ i, γ i * (v i : ℝ)) : ℝ) : ℂ)
  have hLre : ∀ v : Fin n → ℤ, (L v).re = 0 := by
    intro v
    simp only [L, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, zero_mul]
  have hLnorm : ∀ v : Fin n → ℤ,
      ‖L v‖ = 2 * π * ‖(((∑ i, γ i * (v i : ℝ)) : ℝ) : ℂ)‖ := by
    intro v
    simp only [L, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos pi_pos, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hpt : ∀ (v : Fin n → ℤ) (s : ℝ),
      thetaTerm A t (fun i => b i + (s : ℂ) * (Complex.I * (γ i : ℂ))) v
        = thetaTerm A t b v * cexp ((s : ℂ) * L v) := by
    intro v s
    have hsum : (∑ i, (b i + (s : ℂ) * (Complex.I * (γ i : ℂ))) * (v i : ℂ))
        = (∑ i, b i * (v i : ℂ))
          + ∑ i, ((s : ℂ) * Complex.I) * ((γ i : ℂ) * (v i : ℂ)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsum2 : (∑ i, ((s : ℂ) * Complex.I) * ((γ i : ℂ) * (v i : ℂ)))
        = (s : ℂ) * Complex.I * (∑ i, (γ i : ℂ) * (v i : ℂ)) := by
      rw [Finset.mul_sum]
    have hexp : -(π : ℂ) * (t : ℂ) * (realQuadForm A (intCastVec v) : ℂ)
          + 2 * π * (∑ i, (b i + (s : ℂ) * (Complex.I * (γ i : ℂ))) * (v i : ℂ))
        = (-(π : ℂ) * (t : ℂ) * (realQuadForm A (intCastVec v) : ℂ)
            + 2 * π * ∑ i, b i * (v i : ℂ)) + (s : ℂ) * L v := by
      rw [hsum, hsum2]
      simp only [L]
      push_cast
      ring
    unfold thetaTerm
    rw [← Complex.exp_add, hexp]
  have hg : ∀ (v : Fin n → ℤ) (s : ℝ),
      HasDerivAt (fun s : ℝ =>
          F v * thetaTerm A t (fun i => b i + (s : ℂ) * (Complex.I * (γ i : ℂ))) v)
        (F v * thetaTerm A t b v * cexp ((s : ℂ) * L v) * L v) s := by
    intro v s
    have hfun : (fun s : ℝ =>
        F v * thetaTerm A t (fun i => b i + (s : ℂ) * (Complex.I * (γ i : ℂ))) v)
        = fun s : ℝ => (F v * thetaTerm A t b v) * cexp ((s : ℂ) * L v) := by
      funext s
      rw [hpt]
      ring
    rw [hfun]
    have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * L v) (1 * L v) s := hid.mul_const (L v)
    have h2 : HasDerivAt (fun s : ℝ => cexp ((s : ℂ) * L v)) (cexp ((s : ℂ) * L v) * (1 * L v)) s :=
      h1.cexp
    have h3 := h2.const_mul (F v * thetaTerm A t b v)
    convert h3 using 1
    ring
  have hg' : ∀ (v : Fin n → ℤ) (s : ℝ),
      ‖F v * thetaTerm A t b v * cexp ((s : ℂ) * L v) * L v‖
        ≤ ‖F v‖ * (2 * π) * ‖(((∑ i, γ i * (v i : ℝ)) : ℝ) : ℂ)‖ * ‖thetaTerm A t b v‖ := by
    intro v s
    have hce : ‖cexp ((s : ℂ) * L v)‖ = 1 := by
      rw [Complex.norm_exp]
      have h0 : ((s : ℂ) * L v).re = 0 := by
        rw [Complex.mul_re]
        simp [hLre v]
      rw [h0, Real.exp_zero]
    refine le_of_eq ?_
    calc ‖F v * thetaTerm A t b v * cexp ((s : ℂ) * L v) * L v‖
        = ‖F v‖ * ‖thetaTerm A t b v‖ * ‖cexp ((s : ℂ) * L v)‖ * ‖L v‖ := by
          simp only [norm_mul]
      _ = ‖F v‖ * (2 * π) * ‖(((∑ i, γ i * (v i : ℝ)) : ℝ) : ℂ)‖
            * ‖thetaTerm A t b v‖ := by
          rw [hce, hLnorm v, mul_one]
          ring
  have hg0 : Summable fun v : Fin n → ℤ =>
      F v * thetaTerm A t (fun i => b i + ((0 : ℝ) : ℂ) * (Complex.I * (γ i : ℂ))) v := by
    simpa using hF0
  have hmain := hasDerivAt_tsum (𝕜 := ℝ) (u := fun v : Fin n → ℤ =>
      ‖F v‖ * (2 * π) * ‖(((∑ i, γ i * (v i : ℝ)) : ℝ) : ℂ)‖ * ‖thetaTerm A t b v‖)
    (g := fun v s => F v * thetaTerm A t (fun i => b i + (s : ℂ) * (Complex.I * (γ i : ℂ))) v)
    (g' := fun v s => F v * thetaTerm A t b v * cexp ((s : ℂ) * L v) * L v)
    hF hg hg' hg0 (0 : ℝ)
  have hval : (∑' v : Fin n → ℤ, F v * thetaTerm A t b v * cexp (((0 : ℝ) : ℂ) * L v) * L v)
      = 2 * π * Complex.I * ∑' v : Fin n → ℤ,
          F v * (((∑ i, γ i * (v i : ℝ)) : ℝ) : ℂ) * thetaTerm A t b v := by
    have e1 : ∀ v : Fin n → ℤ, F v * thetaTerm A t b v * cexp (((0 : ℝ) : ℂ) * L v) * L v
        = (2 * π * Complex.I)
          * (F v * (((∑ i, γ i * (v i : ℝ)) : ℝ) : ℂ) * thetaTerm A t b v) := by
      intro v
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, L]
      push_cast
      ring
    rw [tsum_congr e1, tsum_mul_left]
  rw [← hval]
  exact hmain

private lemma norm_dualTerm_bshift {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {t : ℝ} (ht : 0 < t)
    {c : ℝ} (hc : 0 < c) (hQ : ∀ x : Fin n → ℝ, c * (x ⬝ᵥ x) ≤ realQuadForm A⁻¹ x)
    (b : Fin n → ℂ) (γ : Fin n → ℝ) (w : Fin n → ℤ) {s : ℝ} (hs : |s| ≤ 2) :
    ‖dualTerm A t (fun i => b i + (s : ℂ) * (Complex.I * (γ i : ℂ))) w‖
      ≤ rexp ((π / t) * (realQuadForm A⁻¹ (fun i => (b i).re)
          + realQuadForm A⁻¹ (fun i => (b i).im) / 2 + 4 * realQuadForm A⁻¹ γ))
        * rexp (-(π * c / (4 * t) * ∑ i, (w i : ℝ) ^ 2)) := by
  have _ := hc
  set bs : Fin n → ℂ := fun i => b i + (s : ℂ) * (Complex.I * (γ i : ℂ))
  have hbsre : ∀ i, (bs i).re = (b i).re := by
    intro i
    simp only [bs, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, sub_zero, mul_zero, add_zero]
  have hbsim : ∀ i, (bs i).im = (b i).im + s * γ i := by
    intro i
    simp only [bs, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, zero_add, one_mul, add_zero]
  rw [norm_dualTerm]
  have hre1 : (fun i => (bs i).re) = fun i => (b i).re := funext hbsre
  have him1 : (fun i => (w i : ℝ) - (bs i).im) = (fun i => (w i : ℝ) - (b i).im - s * γ i) := by
    funext i
    simp only [hbsim i]
    ring
  rw [hre1, him1]
  have hK : (0:ℝ) < π / t := by positivity
  have hs2 : s ^ 2 ≤ 4 := by nlinarith [sq_abs s, abs_nonneg s, abs_le.mp hs]
  have hQγ : 0 ≤ realQuadForm A⁻¹ γ := realQuadForm_nonneg hA.inv γ
  have hQw : c * ∑ i, (w i : ℝ) ^ 2 ≤ realQuadForm A⁻¹ (fun i => (w i : ℝ)) := by
    rw [← intCastVec_dot]; exact hQ _
  have hstep1 : realQuadForm A⁻¹ (fun i => (w i : ℝ)) / 2 - realQuadForm A⁻¹ (fun i => (b i).im)
      ≤ realQuadForm A⁻¹ (fun i => (w i : ℝ) - (b i).im) := by
    have h := realQuadForm_add_le (hA := hA.inv) (x := fun i => (w i : ℝ) - (b i).im)
      (y := fun i => (b i).im)
    have hxy : (fun i => (w i : ℝ) - (b i).im) + (fun i => (b i).im) = fun i => (w i : ℝ) := by
      funext i; simp
    rw [hxy] at h
    linarith
  have hstep2 : realQuadForm A⁻¹ (fun i => (w i : ℝ) - (b i).im - s * γ i)
      ≥ realQuadForm A⁻¹ (fun i => (w i : ℝ) - (b i).im) / 2 - s ^ 2 * realQuadForm A⁻¹ γ := by
    have h := realQuadForm_sub_smul_lower (hA := hA.inv)
      (w := fun i => (w i : ℝ) - (b i).im) (γ := γ) (s := s)
    have he : ((fun i => (w i : ℝ) - (b i).im) - s • γ)
        = fun i => (w i : ℝ) - (b i).im - s * γ i := by
      funext i; simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [he] at h
    exact h
  have hcomb : realQuadForm A⁻¹ (fun i => (w i : ℝ) - (b i).im - s * γ i)
      ≥ realQuadForm A⁻¹ (fun i => (w i : ℝ)) / 4 - realQuadForm A⁻¹ (fun i => (b i).im) / 2
        - 4 * realQuadForm A⁻¹ γ := by
    nlinarith [hstep1, hstep2, hQγ, hs2]
  have hexp : -(π / t) * realQuadForm A⁻¹ (fun i => (w i : ℝ) - (b i).im - s * γ i)
      ≤ (π / t) * (realQuadForm A⁻¹ (fun i => (b i).im) / 2 + 4 * realQuadForm A⁻¹ γ)
        - ((π / t) * c / 4) * ∑ i, (w i : ℝ) ^ 2 := by
    have h1 : -(π / t) * realQuadForm A⁻¹ (fun i => (w i : ℝ) - (b i).im - s * γ i)
        ≤ -(π / t) * (realQuadForm A⁻¹ (fun i => (w i : ℝ)) / 4
            - realQuadForm A⁻¹ (fun i => (b i).im) / 2 - 4 * realQuadForm A⁻¹ γ) := by
      nlinarith [hcomb, hK]
    have h2 : -(π / t) * realQuadForm A⁻¹ (fun i => (w i : ℝ)) / 4
        ≤ -((π / t) * c / 4) * ∑ i, (w i : ℝ) ^ 2 := by
      nlinarith [hQw, hK]
    linarith [h1, h2]
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hkey : ((π / t) * c / 4) * ∑ i, (w i : ℝ) ^ 2
      = (π * c / (4 * t)) * ∑ i, (w i : ℝ) ^ 2 := by ring
  rw [hkey] at hexp
  linarith [hexp]

private lemma hasDerivAt_tsum_dual {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {t : ℝ} (ht : 0 < t)
    {c : ℝ} (hc : 0 < c) (hQ : ∀ x : Fin n → ℝ, c * (x ⬝ᵥ x) ≤ realQuadForm A⁻¹ x)
    (b : Fin n → ℂ) (γ : Fin n → ℝ) (F : (Fin n → ℤ) → ℂ) {Kγ Qγ : ℝ}
    (hKγ : 0 ≤ Kγ)
    (hP1 : ∀ w : Fin n → ℤ, ‖dualForm γ (liftToComplex A⁻¹)
      (fun i => (w i : ℂ) + Complex.I * b i)‖ ≤ Kγ * (1 + ∑ i, (w i : ℝ) ^ 2))
    (hP2 : dualForm γ (liftToComplex A⁻¹) (fun k => (γ k : ℂ)) = ((Qγ : ℝ) : ℂ))
    (hu : Summable fun w : Fin n → ℤ => ‖F w‖ * (1 + ∑ i, (w i : ℝ) ^ 2)
      * rexp (-(π * c / (4 * t) * ∑ i, (w i : ℝ) ^ 2))) :
    HasDerivAt (fun s : ℝ => ∑' w : Fin n → ℤ,
        F w * dualTerm A t (fun i => b i + (s : ℂ) * (Complex.I * (γ i : ℂ))) w)
      ((2 * π / t) * ∑' w : Fin n → ℤ,
        F w * dualForm γ (liftToComplex A⁻¹) (fun i => (w i : ℂ) + Complex.I * b i)
          * dualTerm A t b w) 0 := by
  set γc : Fin n → ℂ := fun i => (γ i : ℂ)
  set z0 : (Fin n → ℤ) → Fin n → ℂ := fun w i => (w i : ℂ) + Complex.I * b i
  set bs : ℝ → Fin n → ℂ := fun s i => b i + (s : ℂ) * (Complex.I * (γ i : ℂ))
  set P1 : (Fin n → ℤ) → ℂ := fun w => dualForm γ (liftToComplex A⁻¹) (z0 w)
  set P2 : ℂ := dualForm γ (liftToComplex A⁻¹) γc
  set C₂ : ℝ := rexp ((π / t) * (realQuadForm A⁻¹ (fun i => (b i).re)
    + realQuadForm A⁻¹ (fun i => (b i).im) / 2 + 4 * realQuadForm A⁻¹ γ))
  set gfun : (Fin n → ℤ) → ℝ → ℂ := fun w s =>
    -(π : ℂ) / (t : ℂ) * (-2 * (s : ℂ) * P1 w + (s : ℂ) ^ 2 * P2)
  set gder : (Fin n → ℤ) → ℝ → ℂ := fun w s =>
    -(π : ℂ) / (t : ℂ) * (-2 * P1 w + 2 * (s : ℂ) * P2)
  have hM : (liftToComplex A⁻¹)ᵀ = liftToComplex A⁻¹ := liftToComplex_inv_transpose hA
  have hC₂ : 0 < C₂ := Real.exp_pos _
  have hdual : ∀ (w : Fin n → ℤ) (s : ℝ), dualTerm A t (bs s) w
      = dualTerm A t b w * cexp (gfun w s) := by
    intro w s
    have hz : (fun i => (w i : ℂ) + Complex.I * bs s i) = z0 w - (s : ℂ) • γc := by
      funext i
      simp only [bs, z0, γc, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination ((s : ℂ) * (γ i : ℂ)) * hI
    unfold dualTerm complexQuadForm
    rw [hz, cQuad_sub_smul (M := liftToComplex A⁻¹) hM (z0 w) γc ((s : ℂ)), ← Complex.exp_add]
    congr 1
    simp only [gfun, P1, P2, γc, dualForm, dotProduct]
    ring
  have hnorm : ∀ (w : Fin n → ℤ) (s : ℝ), |s| ≤ 2 →
      ‖dualTerm A t (bs s) w‖ ≤ C₂ * rexp (-(π * c / (4 * t) * ∑ i, (w i : ℝ) ^ 2)) :=
    fun w s hs => norm_dualTerm_bshift hA ht hc hQ b γ w hs
  have hderiv : ∀ (w : Fin n → ℤ) (s : ℝ),
      HasDerivAt (fun s : ℝ => dualTerm A t (bs s) w)
        (dualTerm A t b w * (cexp (gfun w s) * gder w s)) s := by
    intro w s
    have hfun : (fun s : ℝ => dualTerm A t (bs s) w)
        = fun s : ℝ => dualTerm A t b w * cexp (gfun w s) := by
      funext s; rw [hdual]
    rw [hfun]
    have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have hq1 : HasDerivAt (fun s : ℝ => (s : ℂ) * P1 w) (1 * P1 w) s := hid.mul_const (P1 w)
    have hq2 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 2 * P2) ((2 * (s : ℂ) ^ (2 - 1) * 1) * P2) s :=
      (hid.pow 2).mul_const P2
    have hpoly : HasDerivAt (fun s : ℝ => (-2 : ℂ) * ((s : ℂ) * P1 w) + (s : ℂ) ^ 2 * P2)
        ((-2 : ℂ) * (1 * P1 w) + (2 * (s : ℂ) ^ (2 - 1) * 1) * P2) s :=
      (hq1.const_mul (-2 : ℂ)).add ((hid.pow 2).mul_const P2)
    have hg1 : HasDerivAt (gfun w) (gder w s) s := by
      have h := hpoly.const_mul (-(π : ℂ) / (t : ℂ))
      have hfun : (fun y : ℝ => -(π : ℂ) / (t : ℂ)
          * ((-2 : ℂ) * ((y : ℂ) * P1 w) + (y : ℂ) ^ 2 * P2)) = gfun w := by
        funext y
        simp only [gfun]
        ring
      rw [hfun] at h
      convert h using 1
      ring
    have hg2 : HasDerivAt (fun s : ℝ => cexp (gfun w s)) (cexp (gfun w s) * gder w s) s :=
      hg1.cexp
    exact hg2.const_mul (dualTerm A t b w)
  have htpos : (0:ℝ) < π / t := by positivity
  have hgnorm : ∀ (w : Fin n → ℤ) (s : ℝ), |s| ≤ 2 →
      ‖gder w s‖ ≤ (π / t) * ((2 * Kγ + 4 * |Qγ|) * (1 + ∑ i, (w i : ℝ) ^ 2)) := by
    intro w s hs
    have hc0 : ‖(-(π : ℂ) / (t : ℂ))‖ = π / t := by
      rw [norm_div, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos pi_pos, abs_of_pos ht]
    have hP2n : ‖P2‖ = |Qγ| := by
      rw [show P2 = ((Qγ : ℝ) : ℂ) from hP2, Complex.norm_real, Real.norm_eq_abs]
    have hSg : (0:ℝ) ≤ 1 + ∑ i, (w i : ℝ) ^ 2 := by positivity
    have h1 : ‖P1 w‖ ≤ Kγ * (1 + ∑ i, (w i : ℝ) ^ 2) := hP1 w
    have hA1 : ‖(-2 : ℂ) * P1 w‖ ≤ 2 * Kγ * (1 + ∑ i, (w i : ℝ) ^ 2) := by
      rw [show ‖(-2 : ℂ) * P1 w‖ = 2 * ‖P1 w‖ by
        rw [norm_mul, show ‖(-2 : ℂ)‖ = 2 by
          rw [show (-2 : ℂ) = -((2 : ℂ)) from rfl, norm_neg, Complex.norm_two]]]
      nlinarith [h1]
    have hA2 : ‖(2 : ℂ) * (s : ℂ) * P2‖ ≤ 4 * |Qγ| * (1 + ∑ i, (w i : ℝ) ^ 2) := by
      have hnorm2 : ‖(2 : ℂ) * (s : ℂ) * P2‖ = 2 * |s| * |Qγ| := by
        simp only [norm_mul, Complex.norm_two, hP2n, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm2]
      have hQ0 : 0 ≤ |Qγ| := abs_nonneg _
      have h1' : 2 * |s| * |Qγ| ≤ 4 * |Qγ| := by
        nlinarith [hQ0, mul_le_mul_of_nonneg_right hs hQ0]
      have h2' : 4 * |Qγ| ≤ 4 * |Qγ| * (1 + ∑ i, (w i : ℝ) ^ 2) := by
        have hSum : (0:ℝ) ≤ ∑ i, (w i : ℝ) ^ 2 := by positivity
        have h1le : (1:ℝ) ≤ 1 + ∑ i, (w i : ℝ) ^ 2 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h1le (by positivity : (0:ℝ) ≤ 4 * |Qγ|)]
      linarith
    have hsum : ‖(-2 : ℂ) * P1 w + (2 : ℂ) * (s : ℂ) * P2‖
        ≤ 2 * Kγ * (1 + ∑ i, (w i : ℝ) ^ 2) + 4 * |Qγ| * (1 + ∑ i, (w i : ℝ) ^ 2) :=
      (norm_add_le _ _).trans (add_le_add hA1 hA2)
    rw [show gder w s = -(π : ℂ) / (t : ℂ) *
      ((-2 : ℂ) * P1 w + (2 : ℂ) * (s : ℂ) * P2) from by simp only [gder]]
    rw [norm_mul, hc0]
    refine le_trans (mul_le_mul_of_nonneg_left hsum (by positivity)) (le_of_eq ?_)
    ring
  have hball : ∀ s : ℝ, s ∈ Metric.ball (0:ℝ) 2 → |s| ≤ 2 := by
    intro s hs
    have h : dist s 0 < 2 := Metric.mem_ball.mp hs
    rw [Real.dist_eq, sub_zero] at h
    exact le_of_lt h
  set u : (Fin n → ℤ) → ℝ := fun w =>
    (π / t) * (2 * Kγ + 4 * |Qγ|) * C₂ * (‖F w‖ * (1 + ∑ i, (w i : ℝ) ^ 2)
      * rexp (-(π * c / (4 * t) * ∑ i, (w i : ℝ) ^ 2)))
  have hu' : Summable u := hu.mul_left _
  have hbound : ∀ (w : Fin n → ℤ) (s : ℝ), s ∈ Metric.ball (0:ℝ) 2 →
      ‖F w * (dualTerm A t b w * (cexp (gfun w s) * gder w s))‖ ≤ u w := by
    intro w s hs
    have h1 : ‖F w * (dualTerm A t b w * (cexp (gfun w s) * gder w s))‖
        = ‖F w‖ * ‖dualTerm A t (bs s) w‖ * ‖gder w s‖ := by
      rw [show F w * (dualTerm A t b w * (cexp (gfun w s) * gder w s))
          = F w * (dualTerm A t b w * cexp (gfun w s)) * gder w s from by ring]
      rw [norm_mul, norm_mul]
      congr 2
      rw [← hdual w s]
    rw [h1]
    have h2 := hnorm w s (hball s hs)
    have h3 := hgnorm w s (hball s hs)
    have hF0 : 0 ≤ ‖F w‖ := norm_nonneg _
    have hE : 0 ≤ rexp (-(π * c / (4 * t) * ∑ i, (w i : ℝ) ^ 2)) := (Real.exp_pos _).le
    have hK : 0 ≤ (π / t) * ((2 * Kγ + 4 * |Qγ|) * (1 + ∑ i, (w i : ℝ) ^ 2)) := by positivity
    simp only [u]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h2 hF0) h3 (by positivity) (by positivity)).trans
      (le_of_eq ?_)
    ring
  have hg0 : Summable fun w : Fin n → ℤ => F w * dualTerm A t (bs 0) w := by
    have hbase : Summable fun w : Fin n → ℤ => C₂ * (‖F w‖ * (1 + ∑ i, (w i : ℝ) ^ 2)
        * rexp (-(π * c / (4 * t) * ∑ i, (w i : ℝ) ^ 2))) := by
      refine (hu.mul_left C₂).congr (fun (w : Fin n → ℤ) => ?_)
      ring
    refine hbase.of_norm_bounded (fun (w : Fin n → ℤ) => ?_)
    have hbs0 : bs 0 = b := by
      funext i
      simp only [bs, Complex.ofReal_zero, zero_mul, add_zero]
    have h := hnorm w 0 (by norm_num : |(0:ℝ)| ≤ 2)
    rw [hbs0] at h ⊢
    rw [norm_mul]
    have hF0 : 0 ≤ ‖F w‖ := norm_nonneg _
    have hE : 0 ≤ rexp (-(π * c / (4 * t) * ∑ i, (w i : ℝ) ^ 2)) := (Real.exp_pos _).le
    have hSum : (0:ℝ) ≤ ∑ i, (w i : ℝ) ^ 2 := by positivity
    have h1le : (1:ℝ) ≤ 1 + ∑ i, (w i : ℝ) ^ 2 := by linarith
    have hstep : ‖F w‖ ≤ ‖F w‖ * (1 + ∑ i, (w i : ℝ) ^ 2) := by
      simpa using mul_le_mul_of_nonneg_left h1le hF0
    have hstep2 : ‖F w‖ * rexp (-(π * c / (4 * t) * ∑ i, (w i : ℝ) ^ 2))
        ≤ (‖F w‖ * (1 + ∑ i, (w i : ℝ) ^ 2))
          * rexp (-(π * c / (4 * t) * ∑ i, (w i : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_right hstep hE
    calc ‖F w‖ * ‖dualTerm A t b w‖
        ≤ ‖F w‖ * (C₂ * rexp (-(π * c / (4 * t) * ∑ i, (w i : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left h hF0
      _ = C₂ * (‖F w‖ * rexp (-(π * c / (4 * t) * ∑ i, (w i : ℝ) ^ 2))) := by ring
      _ ≤ C₂ * ((‖F w‖ * (1 + ∑ i, (w i : ℝ) ^ 2))
            * rexp (-(π * c / (4 * t) * ∑ i, (w i : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left hstep2 (le_of_lt hC₂)
      _ = C₂ * (‖F w‖ * (1 + ∑ i, (w i : ℝ) ^ 2)
            * rexp (-(π * c / (4 * t) * ∑ i, (w i : ℝ) ^ 2))) := by ring
  have hmem : (0:ℝ) ∈ Metric.ball (0:ℝ) 2 := by rw [Metric.mem_ball]; simp
  have hmain := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (u := u)
    (g := fun w s => F w * dualTerm A t (bs s) w)
    (g' := fun w s => F w * (dualTerm A t b w * (cexp (gfun w s) * gder w s)))
    (t := Metric.ball (0:ℝ) 2) hu' Metric.isOpen_ball
    (convex_ball (0:ℝ) 2).isPreconnected
    (fun w y _ => (hderiv w y).const_mul (F w)) hbound
    hmem hg0 hmem
  have hval : (∑' w : Fin n → ℤ, F w * (dualTerm A t b w * (cexp (gfun w 0) * gder w 0)))
      = (2 * π / t) * ∑' w : Fin n → ℤ,
          F w * dualForm γ (liftToComplex A⁻¹) (fun i => (w i : ℂ) + Complex.I * b i)
            * dualTerm A t b w := by
    have e1 : ∀ w : Fin n → ℤ, F w * (dualTerm A t b w * (cexp (gfun w 0) * gder w 0))
        = (2 * π / t) * (F w * P1 w * dualTerm A t b w) := by
      intro w
      have h0 : gfun w 0 = 0 := by
        simp only [gfun, Complex.ofReal_zero]
        ring
      have h1 : gder w 0 = (2 * π / t : ℂ) * P1 w := by
        simp only [gder]
        rw [show ((0:ℝ) : ℂ) = 0 from rfl]
        field_simp
        ring
      rw [h0, h1, Complex.exp_zero]
      ring
    rw [tsum_congr e1, tsum_mul_left]
  rw [← hval]
  exact hmain

end PolynomialWeight

/-! ### The rank-`n` Poisson transformation law -/

section RankNGaussianPoisson

variable {n : ℕ}

-- pin: gapsw80_t2_poissonLaw_reindex (S_NumberField_exists_completedDedekindZeta_package.lean:1451)
lemma poissonLaw_reindex {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (t : ℝ) (b : Fin (m + 1) → ℂ) :
    PoissonLaw A t b ↔
      PoissonLawBlock (reindex finSumFinEquiv.symm finSumFinEquiv.symm A) t
        (b ∘ finSumFinEquiv) := by
  set eF : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
  set M := reindex eF.symm eF.symm A with hM
  set ePi : (Fin (m + 1) → ℤ) ≃ ((Fin m ⊕ Fin 1) → ℤ) :=
    ⟨fun w => w ∘ eF, fun v => v ∘ eF.symm,
      fun w => funext fun j => congrArg w (eF.apply_symm_apply j),
      fun v => funext fun i => congrArg v (eF.symm_apply_apply i)⟩
  have hMentry : ∀ i j, M i j = A (eF i) (eF j) := fun i j => by
    simp only [hM, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  have hdet : M.det = A.det := Matrix.det_reindex_self _ _
  have hMinv : ∀ i j, M⁻¹ i j = A⁻¹ (eF i) (eF j) := fun i j => by
    rw [hM, Matrix.inv_reindex]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  have hQeq : ∀ v : Fin (m + 1) → ℤ,
      realQuadForm A (intCastVec v)
        = (fun i => ((ePi v) i : ℝ)) ⬝ᵥ (M *ᵥ fun i => ((ePi v) i : ℝ)) := fun v => by
    simp only [realQuadForm, intCastVec, dotProduct, Matrix.mulVec, ePi, Equiv.coe_fn_mk,
      Function.comp_apply, hMentry]
    exact (Fintype.sum_equiv eF _ _ fun i => by
      exact congrArg _ (Fintype.sum_equiv eF _ _ fun i' => rfl)).symm
  have hLeq : ∀ v : Fin (m + 1) → ℤ,
      (∑ j, b j * (v j : ℂ)) = ∑ i, (b ∘ eF) i * ((ePi v) i : ℂ) := fun v =>
    (Fintype.sum_equiv eF _ _ fun i => rfl).symm
  have hDeq : ∀ w : Fin (m + 1) → ℤ,
      complexQuadForm (liftToComplex A⁻¹) (fun j => (w j : ℂ) + Complex.I * b j)
        = (fun i => ((ePi w) i : ℂ) + Complex.I * (b ∘ eF) i)
          ⬝ᵥ ((M⁻¹).map ((↑) : ℝ → ℂ)
            *ᵥ fun i => ((ePi w) i : ℂ) + Complex.I * (b ∘ eF) i) := fun w => by
    simp only [complexQuadForm, liftToComplex, dotProduct, Matrix.mulVec, Matrix.map_apply, ePi,
      Equiv.coe_fn_mk, Function.comp_apply, hMinv]
    refine (Fintype.sum_equiv eF _ _ fun i => ?_).symm
    exact congrArg _ (Fintype.sum_equiv eF _ _ fun i' => rfl)
  have hLHSeq : (∑' v, thetaTerm A t b v)
      = ∑' x : (Fin m ⊕ Fin 1) → ℤ,
        cexp (-(π : ℂ) * t
            * (((fun i => (x i : ℝ)) ⬝ᵥ (M *ᵥ fun i => (x i : ℝ)) : ℝ) : ℂ)
          + 2 * π * ∑ i, (b ∘ eF) i * (x i : ℂ)) := by
    rw [← ePi.tsum_eq]
    exact tsum_congr fun v => by unfold thetaTerm; rw [hQeq v, hLeq v]
  have hRHSeq : (∑' w, dualTerm A t b w)
      = ∑' x : (Fin m ⊕ Fin 1) → ℤ,
        cexp (-(π : ℂ) / t
            * ((fun i => (x i : ℂ) + Complex.I * (b ∘ eF) i)
              ⬝ᵥ ((M⁻¹).map ((↑) : ℝ → ℂ)
                *ᵥ fun i => (x i : ℂ) + Complex.I * (b ∘ eF) i))) := by
    rw [← ePi.tsum_eq]
    exact tsum_congr fun w => by unfold dualTerm; rw [hDeq w]
  unfold PoissonLaw PoissonLawBlock
  rw [hLHSeq, hRHSeq, hdet]

-- pin: gapsw80_t2_rankNGaussianPoisson (S_NumberField_exists_completedDedekindZeta_package.lean:1505)
theorem poissonLaw_of_posDef :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef →
      ∀ {t : ℝ}, 0 < t → ∀ b : Fin n → ℂ, PoissonLaw A t b := by
  intro n
  induction n with
  | zero =>
    intro A hA t ht b
    unfold PoissonLaw thetaTerm dualTerm realQuadForm complexQuadForm
    simp only [dotProduct, Matrix.mulVec, Finset.univ_eq_empty, Finset.sum_empty,
      Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero, pow_zero,
      one_mul, Matrix.det_fin_zero, Complex.ofReal_one, Complex.one_cpow]
  | succ m IH =>
    intro A hA t ht b
    rw [poissonLaw_reindex]
    refine poissonLawBlock_of_poissonLaw IH _ ?_ ht _
    have hAT : Aᵀ = A := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA.1
    refine (posDef_iff_dotProduct_mulVec).mpr ⟨?_, ?_⟩
    · show _ = _
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
        Equiv.symm_symm,
        ← congrFun (congrFun hAT (finSumFinEquiv i)) (finSumFinEquiv j)]
    · intro x hx
      have hxe : (fun j => x (finSumFinEquiv.symm j)) ≠ 0 := fun h =>
        hx (funext fun i => by
          have := congrFun h (finSumFinEquiv i); simpa using this)
      have key := (posDef_iff_dotProduct_mulVec.mp hA).2 hxe
      refine lt_of_lt_of_eq key ?_
      simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply,
        Matrix.submatrix_apply, star_trivial, Equiv.symm_symm]
      refine Fintype.sum_equiv finSumFinEquiv.symm _ _ fun j => ?_
      simp only [Equiv.apply_symm_apply]
      exact congrArg _ (Fintype.sum_equiv finSumFinEquiv.symm _ _ fun j' => by
        simp only [Equiv.apply_symm_apply])

-- pin: gapsw80_t2_rankNGaussianPoisson_real (S_NumberField_exists_completedDedekindZeta_package.lean:1542)
theorem poissonSummation_posDef
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) {t : ℝ} (ht : 0 < t) :
    (∑' v : Fin n → ℤ,
        cexp ((-(π * t * (intCastVec v ⬝ᵥ A *ᵥ intCastVec v)) : ℝ) : ℂ))
      = (((t ^ n * A.det) ^ (-(1/2) : ℝ) : ℝ) : ℂ) *
        ∑' w : Fin n → ℤ,
          cexp ((-(π * (intCastVec w ⬝ᵥ A⁻¹ *ᵥ intCastVec w) / t) : ℝ) : ℂ) := by
  have h := poissonLaw_of_posDef n A hA ht (fun _ => 0)
  have hpos : (0 : ℝ) < t ^ n * A.det := mul_pos (pow_pos ht n) hA.det_pos
  have hpref : (((t ^ n * A.det : ℝ) : ℂ)) ^ (-(1 / 2) : ℂ)
      = (((t ^ n * A.det) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
    rw [show (-(1 / 2) : ℂ) = (((-(1 / 2) : ℝ)) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hpos.le]
  have hθ0 : ∀ v, thetaTerm A t (fun _ => 0) v
      = cexp ((-(π * t * (intCastVec v ⬝ᵥ A *ᵥ intCastVec v)) : ℝ) : ℂ) := fun v => by
    unfold thetaTerm realQuadForm
    simp only [zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
    push_cast; ring_nf
  have hδ0 : ∀ w, dualTerm A t (fun _ => 0) w
      = cexp ((-(π * (intCastVec w ⬝ᵥ A⁻¹ *ᵥ intCastVec w) / t) : ℝ) : ℂ) := fun w => by
    unfold dualTerm complexQuadForm liftToComplex
    simp only [mul_zero, add_zero]
    congr 1
    have hQ : (fun i => (w i : ℂ)) ⬝ᵥ ((A⁻¹).map ((↑) : ℝ → ℂ) *ᵥ fun i => (w i : ℂ))
        = (((intCastVec w ⬝ᵥ A⁻¹ *ᵥ intCastVec w : ℝ)) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, intCastVec,
        Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
    rw [hQ]; push_cast; ring
  unfold PoissonLaw at h
  rw [tsum_congr hθ0, tsum_congr hδ0, hpref] at h
  exact h


/-- **The polynomial-weighted Poisson law.** A product of linear functionals of the lattice point is
transformed into the *product of the same functionals* of the dual point. The product formula is not
automatic: Wick's theorem contributes one Gaussian correction per pair of functionals, and the
hypothesis `horth` is exactly its vanishing — the functionals are pairwise orthogonal for the dual form
`A⁻¹`. In the ray application this holds because the functionals are the real place coordinates, which
are orthonormal for the trace form. `poissonLaw_of_posDef` is the case `T = ∅`.

The statement is the `|T|`-fold derivative of `PoissonLaw` in the shift `b`, taken along the imaginary
directions `i • γ j`: on the primal side each derivative produces the moment `2πi (γ j ⬝ v)`, on the
dual side the factor `-2πi/t (γ j ⬝ A⁻¹(w + i b))`. -/
theorem poissonLaw_poly (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) {t : ℝ} (ht : 0 < t)
    (b : Fin n → ℂ) (T : Finset (Fin n)) (γ : Fin n → Fin n → ℝ)
    (horth : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → γ j ⬝ᵥ ((A⁻¹) *ᵥ γ j') = 0) :
    (∑' v : Fin n → ℤ,
        (∏ j ∈ T, (((∑ i, γ j i * (v i : ℝ)) : ℝ) : ℂ)) * thetaTerm A t b v)
      = (((t ^ n * A.det : ℝ) : ℂ)) ^ (-(1 / 2) : ℂ)
        * ∑' w : Fin n → ℤ,
            (∏ j ∈ T, (-(Complex.I) * (∑ i, (γ j i : ℂ)
                * (((liftToComplex (A⁻¹)) *ᵥ fun i => (w i : ℂ) + Complex.I * b i) i)) / (t : ℂ)))
              * dualTerm A t b w := by
  classical
  obtain ⟨c₁, hc₁, hQ₁⟩ := posDef_quadForm_lower hA
  obtain ⟨c₂, hc₂, hQ₂⟩ := posDef_quadForm_lower hA.inv
  set C : ℂ := (((t ^ n * A.det : ℝ) : ℂ)) ^ (-(1 / 2) : ℂ) with hC
  have key : ∀ T : Finset (Fin n),
      (∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → γ j ⬝ᵥ ((A⁻¹) *ᵥ γ j') = 0) →
      ∀ b' : Fin n → ℂ,
      (∑' v : Fin n → ℤ,
          (∏ j ∈ T, (((∑ i, γ j i * (v i : ℝ)) : ℝ) : ℂ)) * thetaTerm A t b' v)
        = C * ∑' w : Fin n → ℤ,
            (∏ j ∈ T, (-(Complex.I) * (∑ i, (γ j i : ℂ)
                * (((liftToComplex (A⁻¹)) *ᵥ fun i => (w i : ℂ) + Complex.I * b' i) i)) / (t : ℂ)))
              * dualTerm A t b' w := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _ b'
      have h0 := poissonLaw_of_posDef n A hA ht b'
      unfold PoissonLaw at h0
      simpa only [Finset.prod_empty, one_mul, hC] using h0
    | insert j₀ T hj₀ ih =>
      intro horth' b'
      have horthT : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → γ j ⬝ᵥ ((A⁻¹) *ᵥ γ j') = 0 :=
        fun j hj j' hj' hne =>
          horth' j (Finset.mem_insert_of_mem hj) j' (Finset.mem_insert_of_mem hj') hne
      have horth0 : ∀ j ∈ T, γ j ⬝ᵥ ((A⁻¹) *ᵥ γ j₀) = 0 :=
        fun j hj => horth' j (Finset.mem_insert_of_mem hj) j₀ (Finset.mem_insert_self j₀ T)
          (fun h => hj₀ (h ▸ hj))
      set F : (Fin n → ℤ) → ℂ :=
        fun v => ∏ j ∈ T, (((∑ i, γ j i * (v i : ℝ)) : ℝ) : ℂ) with hF
      set Fd : (Fin n → ℤ) → ℂ :=
        fun w => ∏ j ∈ T, (-(Complex.I) * (∑ i, (γ j i : ℂ)
          * (((liftToComplex (A⁻¹)) *ᵥ fun i => (w i : ℂ) + Complex.I * b' i) i)) / (t : ℂ)) with hFd
      set bs : ℝ → Fin n → ℂ :=
        fun s i => b' i + (s : ℂ) * (Complex.I * ((γ j₀ i : ℝ) : ℂ)) with hbs
      have hconstD : ∀ (s : ℝ) (w : Fin n → ℤ) (j : Fin n), j ∈ T →
          dualForm (γ j) (liftToComplex (A⁻¹)) (fun i => (w i : ℂ) + Complex.I * bs s i)
            = dualForm (γ j) (liftToComplex (A⁻¹)) (fun i => (w i : ℂ) + Complex.I * b' i) := by
        intro s w j hj
        have hz : (fun i => (w i : ℂ) + Complex.I * bs s i)
            = (fun i => (w i : ℂ) + Complex.I * b' i)
              - (s : ℂ) • (fun i => ((γ j₀ i : ℝ) : ℂ)) := by
          funext i
          simp only [hbs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
          linear_combination ((s : ℂ) * ((γ j₀ i : ℝ) : ℂ)) * hI
        rw [hz, dualForm_shift]
        have hdl : dualForm (γ j) (liftToComplex (A⁻¹)) (fun i => ((γ j₀ i : ℝ) : ℂ))
            = ((γ j ⬝ᵥ ((A⁻¹) *ᵥ γ j₀) : ℝ) : ℂ) := by
          simp only [dualForm, dualLin_liftToComplex]
        rw [hdl, horth0 j hj]
        simp
      have hconst : ∀ (s : ℝ) (w : Fin n → ℤ),
          (∏ j ∈ T, (-(Complex.I) * (∑ i, (γ j i : ℂ)
              * (((liftToComplex (A⁻¹)) *ᵥ fun i => (w i : ℂ) + Complex.I * bs s i) i)) / (t : ℂ)))
            = Fd w := by
        intro s w
        rw [hFd]
        refine Finset.prod_congr rfl fun j hj => ?_
        have h := hconstD s w j hj
        simp only [dualForm] at h ⊢
        rw [h]
      have hEq : ∀ s : ℝ,
          (∑' v : Fin n → ℤ, F v * thetaTerm A t (bs s) v)
            = C * ∑' w : Fin n → ℤ, Fd w * dualTerm A t (bs s) w := by
        intro s
        have h' := ih horthT (bs s)
        have hR : (∑' w : Fin n → ℤ, (∏ j ∈ T, (-(Complex.I) * (∑ i, (γ j i : ℂ)
              * (((liftToComplex (A⁻¹)) *ᵥ fun i => (w i : ℂ) + Complex.I * bs s i) i)) / (t : ℂ)))
                * dualTerm A t (bs s) w)
            = ∑' w : Fin n → ℤ, Fd w * dualTerm A t (bs s) w :=
          tsum_congr fun w => by rw [hconst s w]
        rw [hR] at h'
        simpa only [hF] using h'
      have hnormF : ∀ v : Fin n → ℤ, ‖F v‖ = ∏ j ∈ T, ‖∑ i, γ j i * (v i : ℝ)‖ := by
        intro v
        rw [hF, Complex.norm_prod]
        exact Finset.prod_congr rfl fun j _ => by rw [Complex.norm_real, Real.norm_eq_abs]
      have hsumT := summable_weighted_thetaTerm (A := A) hA ht (c := c₁) hc₁ hQ₁ b' T γ
      have hF0 : Summable fun v : Fin n → ℤ => F v * thetaTerm A t b' v := by
        refine Summable.of_norm_bounded
          (f := fun v : Fin n → ℤ => F v * thetaTerm A t b' v) hsumT fun v => ?_
        rw [norm_mul, hnormF v]
      have hsumIns :=
        summable_weighted_thetaTerm (A := A) hA ht (c := c₁) hc₁ hQ₁ b' (insert j₀ T) γ
      have hFderiv : Summable fun v : Fin n → ℤ =>
          ‖F v‖ * (2 * π) * ‖(((∑ i, γ j₀ i * (v i : ℝ)) : ℝ) : ℂ)‖ * ‖thetaTerm A t b' v‖ := by
        refine (hsumIns.mul_left (2 * π)).of_nonneg_of_le (fun v => by positivity) fun v => ?_
        rw [Finset.prod_insert hj₀, hnormF v, Complex.norm_real, Real.norm_eq_abs]
        exact le_of_eq (by ring)
      set Φ : ℂ := ∑' v : Fin n → ℤ,
        F v * (((∑ i, γ j₀ i * (v i : ℝ)) : ℝ) : ℂ) * thetaTerm A t b' v with hΦ
      have hL : HasDerivAt (fun s : ℝ => ∑' v : Fin n → ℤ, F v * thetaTerm A t (bs s) v)
          (2 * π * Complex.I * Φ) 0 := by
        have h :=
          hasDerivAt_tsum_theta (A := A) hA ht (c := c₁) hc₁ hQ₁ b' (γ j₀) F hF0 hFderiv
        rw [hΦ]
        exact h
      set κ : Fin n → ℝ :=
        fun j => (∑ i, ‖γ j i‖ * ∑ k, ‖liftToComplex (A⁻¹) i k‖) * (1 + ∑ k, ‖b' k‖) with hκ
      have hκ0 : ∀ j, 0 ≤ κ j := by
        intro j
        rw [hκ]
        exact mul_nonneg
          (Finset.sum_nonneg fun i _ =>
            mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun k _ => norm_nonneg _))
          (by positivity)
      have hDb : ∀ (j : Fin n) (w : Fin n → ℤ),
          ‖dualForm (γ j) (liftToComplex (A⁻¹)) (fun i => (w i : ℂ) + Complex.I * b' i)‖
            ≤ κ j * (1 + ∑ i, (w i : ℝ) ^ 2) := by
        intro j w
        have h := abs_dualLin_le (liftToComplex (A⁻¹)) (γ j) b' w
        simp only [dualForm, hκ]
        exact h
      have hP1 : ∀ w : Fin n → ℤ, ‖dualForm (γ j₀) (liftToComplex (A⁻¹))
          (fun i => (w i : ℂ) + Complex.I * b' i)‖ ≤ κ j₀ * (1 + ∑ i, (w i : ℝ) ^ 2) :=
        fun w => hDb j₀ w
      have hP2 : dualForm (γ j₀) (liftToComplex (A⁻¹)) (fun k => ((γ j₀ k : ℝ) : ℂ))
          = (((γ j₀ ⬝ᵥ ((A⁻¹) *ᵥ γ j₀)) : ℝ) : ℂ) := by
        simp only [dualForm, dualLin_liftToComplex]
      have hnormFd : ∀ w : Fin n → ℤ, ‖Fd w‖ = ∏ j ∈ T,
          (‖dualForm (γ j) (liftToComplex (A⁻¹)) (fun i => (w i : ℂ) + Complex.I * b' i)‖ / t) := by
        intro w
        rw [hFd, Complex.norm_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos ht]
        congr 1
      have hFdbound : ∀ w : Fin n → ℤ, ‖Fd w‖ * (1 + ∑ i, (w i : ℝ) ^ 2)
          ≤ (∏ j ∈ T, (κ j / t)) * (1 + ∑ i, (w i : ℝ) ^ 2) ^ (T.card + 1) := by
        intro w
        have hS0 : (0 : ℝ) ≤ 1 + ∑ i, (w i : ℝ) ^ 2 := by positivity
        have hstep : ‖Fd w‖
            ≤ (∏ j ∈ T, (κ j / t)) * (1 + ∑ i, (w i : ℝ) ^ 2) ^ T.card := by
          rw [hnormFd w]
          calc ∏ j ∈ T, (‖dualForm (γ j) (liftToComplex (A⁻¹))
                (fun i => (w i : ℂ) + Complex.I * b' i)‖ / t)
              ≤ ∏ j ∈ T, ((κ j / t) * (1 + ∑ i, (w i : ℝ) ^ 2)) := by
                refine prod_le_prod_of_nonneg T (fun j _ => by positivity) fun j _ => ?_
                calc ‖dualForm (γ j) (liftToComplex (A⁻¹))
                      (fun i => (w i : ℂ) + Complex.I * b' i)‖ / t
                    ≤ (κ j * (1 + ∑ i, (w i : ℝ) ^ 2)) / t :=
                      div_le_div_of_nonneg_right (hDb j w) ht.le
                  _ = (κ j / t) * (1 + ∑ i, (w i : ℝ) ^ 2) := by ring
            _ = (∏ j ∈ T, (κ j / t)) * (1 + ∑ i, (w i : ℝ) ^ 2) ^ T.card := by
                rw [Finset.prod_mul_distrib, Finset.prod_const]
        calc ‖Fd w‖ * (1 + ∑ i, (w i : ℝ) ^ 2)
            ≤ ((∏ j ∈ T, (κ j / t)) * (1 + ∑ i, (w i : ℝ) ^ 2) ^ T.card)
                * (1 + ∑ i, (w i : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hstep hS0
          _ = (∏ j ∈ T, (κ j / t)) * (1 + ∑ i, (w i : ℝ) ^ 2) ^ (T.card + 1) := by
              rw [pow_succ]
              ring
      have hu : Summable fun w : Fin n → ℤ => ‖Fd w‖ * (1 + ∑ i, (w i : ℝ) ^ 2)
          * rexp (-(π * c₂ / (4 * t) * ∑ i, (w i : ℝ) ^ 2)) := by
        have hpoly : Summable fun w : Fin n → ℤ =>
            (1 + ∑ i, (w i : ℝ) ^ 2) ^ (T.card + 1)
              * rexp (-(π * c₂ / (4 * t) * ∑ i, (w i : ℝ) ^ 2)) :=
          (summable_poly_mul_exp_neg_sum_sq (c := π * c₂ / (4 * t)) (by positivity)
            (T.card + 1) (fun _ => 0)).congr fun w => by simp
        refine (hpoly.mul_left (∏ j ∈ T, (κ j / t))).of_nonneg_of_le
          (fun w => by positivity) fun w => ?_
        have hE : 0 ≤ rexp (-(π * c₂ / (4 * t) * ∑ i, (w i : ℝ) ^ 2)) := (Real.exp_pos _).le
        refine (mul_le_mul_of_nonneg_right (hFdbound w) hE).trans (le_of_eq ?_)
        ring
      set Ψ : ℂ := ∑' w : Fin n → ℤ, Fd w * dualForm (γ j₀) (liftToComplex (A⁻¹))
        (fun i => (w i : ℂ) + Complex.I * b' i) * dualTerm A t b' w with hΨ
      have hR : HasDerivAt (fun s : ℝ => ∑' w : Fin n → ℤ, Fd w * dualTerm A t (bs s) w)
          ((2 * π / t) * Ψ) 0 := by
        have h := hasDerivAt_tsum_dual (A := A) hA ht (c := c₂) hc₂ hQ₂ b' (γ j₀) Fd
          (Kγ := κ j₀) (Qγ := γ j₀ ⬝ᵥ ((A⁻¹) *ᵥ γ j₀)) (hκ0 j₀) hP1 hP2 hu
        rw [hΨ]
        exact h
      have hRC : HasDerivAt (fun s : ℝ => C * ∑' w : Fin n → ℤ, Fd w * dualTerm A t (bs s) w)
          (C * ((2 * π / t) * Ψ)) 0 := hR.const_mul C
      have hL' : HasDerivAt (fun s : ℝ => C * ∑' w : Fin n → ℤ, Fd w * dualTerm A t (bs s) w)
          (2 * π * Complex.I * Φ) 0 := hL.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => (hEq s).symm)
      have hderEq : 2 * π * Complex.I * Φ = C * ((2 * π / t) * Ψ) := hL'.unique hRC
      have hfinal : Φ = C * (-(Complex.I) / (t : ℂ) * Ψ) := by
        have hkey : (2 * (π : ℂ) * Complex.I) * (-(Complex.I) / (t : ℂ)) = 2 * π / (t : ℂ) := by
          calc (2 * (π : ℂ) * Complex.I) * (-(Complex.I) / (t : ℂ))
              = -(2 * (π : ℂ) * (Complex.I * Complex.I)) / (t : ℂ) := by ring
            _ = -(2 * (π : ℂ) * (-1)) / (t : ℂ) := by rw [Complex.I_mul_I]
            _ = 2 * π / (t : ℂ) := by ring
        have hcalc : (2 * (π : ℂ) * Complex.I) * (C * (-(Complex.I) / (t : ℂ) * Ψ))
            = C * ((2 * π / (t : ℂ)) * Ψ) := by
          calc (2 * (π : ℂ) * Complex.I) * (C * (-(Complex.I) / (t : ℂ) * Ψ))
              = ((2 * (π : ℂ) * Complex.I) * (-(Complex.I) / (t : ℂ))) * (C * Ψ) := by ring
            _ = (2 * π / (t : ℂ)) * (C * Ψ) := by rw [hkey]
            _ = C * ((2 * π / (t : ℂ)) * Ψ) := by ring
        have h2 : (2 * (π : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        refine mul_left_cancel₀ h2 ?_
        rw [hcalc, hderEq]
      have hLHSins : (∑' v : Fin n → ℤ,
            (∏ j ∈ insert j₀ T, (((∑ i, γ j i * (v i : ℝ)) : ℝ) : ℂ)) * thetaTerm A t b' v)
          = Φ := by
        rw [hΦ]
        refine tsum_congr fun v => ?_
        rw [Finset.prod_insert hj₀, hF]
        ring
      have hRHSins : (∑' w : Fin n → ℤ,
            (∏ j ∈ insert j₀ T, (-(Complex.I) * (∑ i, (γ j i : ℂ)
              * (((liftToComplex (A⁻¹)) *ᵥ fun i => (w i : ℂ) + Complex.I * b' i) i)) / (t : ℂ)))
              * dualTerm A t b' w) = (-(Complex.I) / (t : ℂ)) * Ψ := by
        rw [hΨ]
        calc (∑' w : Fin n → ℤ, (∏ j ∈ insert j₀ T, (-(Complex.I) * (∑ i, (γ j i : ℂ)
              * (((liftToComplex (A⁻¹)) *ᵥ fun i => (w i : ℂ) + Complex.I * b' i) i)) / (t : ℂ)))
              * dualTerm A t b' w)
            = ∑' w : Fin n → ℤ, (-(Complex.I) / (t : ℂ)) * (Fd w
                * dualForm (γ j₀) (liftToComplex (A⁻¹))
                  (fun i => (w i : ℂ) + Complex.I * b' i) * dualTerm A t b' w) := by
              refine tsum_congr fun w => ?_
              rw [Finset.prod_insert hj₀, hFd]
              simp only [dualForm]
              ring
          _ = (-(Complex.I) / (t : ℂ)) * ∑' w : Fin n → ℤ, Fd w
                * dualForm (γ j₀) (liftToComplex (A⁻¹))
                  (fun i => (w i : ℂ) + Complex.I * b' i) * dualTerm A t b' w :=
              tsum_mul_left
      rw [hLHSins, hRHSins]
      exact hfinal
  simpa only [hC] using key T horth b

/-- **The shifted polynomial-weighted Poisson law.** The Gaussian, its polynomial weight and the shift
`σ` are translated together on the left; on the right the shift has become the character
`e^{2πi (w ⬝ σ)}` and the polynomial weight is the product of the same functionals of the dual point.
This is the form in which the ray inversion consumes the law: `σ` is the coset representative, the
character is `addChar` of the trace pairing, and the dual polynomial is `rayPolyWeight` of the dual
lattice element. -/
theorem poissonLaw_poly_shift (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) {t : ℝ} (ht : 0 < t)
    (σ : Fin n → ℝ) (T : Finset (Fin n)) (γ : Fin n → Fin n → ℝ)
    (horth : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → γ j ⬝ᵥ ((A⁻¹) *ᵥ γ j') = 0) :
    (∑' v : Fin n → ℤ,
        (∏ j ∈ T, (((∑ i, γ j i * ((v i : ℝ) + σ i)) : ℝ) : ℂ))
          * cexp ((-(π * t * realQuadForm A (fun i => (v i : ℝ) + σ i)) : ℝ) : ℂ))
      = (((t ^ n * A.det : ℝ) : ℂ)) ^ (-(1 / 2) : ℂ)
        * ∑' w : Fin n → ℤ,
            (∏ j ∈ T, (-(Complex.I) / (t : ℂ))
                * (((∑ i, γ j i * (((A⁻¹) *ᵥ intCastVec w) i) : ℝ)) : ℂ))
              * cexp (-(π / t) * (realQuadForm (A⁻¹) (intCastVec w) : ℂ)
                  + 2 * π * Complex.I * (∑ i, (w i : ℂ) * (σ i : ℂ))) := by
  classical
  obtain ⟨c₁, hc₁, hQ₁⟩ := posDef_quadForm_lower hA
  obtain ⟨c₂, hc₂, hQ₂⟩ := posDef_quadForm_lower hA.inv
  have hAs : Aᵀ = A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA.1
  have hAdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hAdet
  have hsym : ∀ u v : Fin n → ℝ, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := fun u v => by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hAs, dotProduct_comm]
  have hQadd : ∀ p q : Fin n → ℝ,
      realQuadForm A (p + q)
        = realQuadForm A p + 2 * (p ⬝ᵥ (A *ᵥ q)) + realQuadForm A q := by
    intro p q
    simp only [realQuadForm, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
    rw [hsym q p]
    ring
  set b : Fin n → ℂ := fun i => ((-t * (A *ᵥ σ) i : ℝ) : ℂ) with hb
  set K : ℂ := cexp (((π * t * realQuadForm A σ) : ℝ) : ℂ) with hK
  set χ : (Fin n → ℤ) → ℂ := fun w => cexp (-(π / t) * (realQuadForm (A⁻¹) (intCastVec w) : ℂ)
    + 2 * π * Complex.I * (∑ i, (w i : ℂ) * (σ i : ℂ))) with hχ
  set ℓf : (Fin n → ℤ) → Fin n → ℝ := fun v j => ∑ i, γ j i * (v i : ℝ) with hℓf
  set sf : Fin n → ℂ := fun j => ((∑ i, γ j i * σ i : ℝ) : ℂ) with hsf
  set xf : (Fin n → ℤ) → Fin n → ℂ :=
    fun w j => (-(Complex.I) / (t : ℂ))
      * (((∑ i, γ j i * (((A⁻¹) *ᵥ intCastVec w) i) : ℝ)) : ℂ) with hxf
  have hKne : K ≠ 0 := by rw [hK]; exact Complex.exp_ne_zero _
  have hfac : ∀ (v : Fin n → ℤ) (j : Fin n),
      (((∑ i, γ j i * ((v i : ℝ) + σ i)) : ℝ) : ℂ) = ((ℓf v j : ℝ) : ℂ) + sf j := by
    intro v j
    rw [hℓf, hsf]
    push_cast
    simp only [mul_add, Finset.sum_add_distrib]
  have hθ : ∀ v : Fin n → ℤ, thetaTerm A t b v
      = K * cexp (((-(π * t * realQuadForm A (fun i => (v i : ℝ) + σ i))) : ℝ) : ℂ) := by
    intro v
    have hQv : realQuadForm A (fun i => (v i : ℝ) + σ i)
        = realQuadForm A (intCastVec v) + 2 * (intCastVec v ⬝ᵥ (A *ᵥ σ)) + realQuadForm A σ := by
      have h := hQadd (intCastVec v) σ
      have heq : (fun i => (v i : ℝ) + σ i) = (intCastVec v + σ) := by
        funext i; rfl
      rw [heq]
      exact h
    have hlin : (∑ i, b i * (v i : ℂ))
        = ((-(t * (intCastVec v ⬝ᵥ (A *ᵥ σ))) : ℝ) : ℂ) := by
      rw [hb]
      simp only [intCastVec, dotProduct]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    unfold thetaTerm
    rw [hQv, hlin, hK, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hcast : ∀ (p q : Fin n → ℝ),
      (fun i => ((p i : ℝ) : ℂ)) ⬝ᵥ ((liftToComplex (A⁻¹)) *ᵥ fun i => ((q i : ℝ) : ℂ))
        = ((p ⬝ᵥ (A⁻¹ *ᵥ q) : ℝ) : ℂ) := by
    intro p q
    simp only [dotProduct, Matrix.mulVec, liftToComplex, Matrix.map_apply, Complex.ofReal_sum,
      Complex.ofReal_mul]
  have hQ0 : ∀ w : Fin n → ℤ,
      (fun i => ((w i : ℝ) : ℂ)) ⬝ᵥ ((liftToComplex (A⁻¹)) *ᵥ fun i => ((w i : ℝ) : ℂ))
        = ((realQuadForm (A⁻¹) (intCastVec w) : ℝ) : ℂ) :=
    fun w => hcast (intCastVec w) (intCastVec w)
  have hQξu : ∀ w : Fin n → ℤ,
      (fun i => (((A *ᵥ σ) i : ℝ) : ℂ)) ⬝ᵥ ((liftToComplex (A⁻¹)) *ᵥ fun i => ((w i : ℝ) : ℂ))
        = ((∑ i, (w i : ℂ) * (σ i : ℂ))) := by
    intro w
    have hreal : (A *ᵥ σ) ⬝ᵥ (A⁻¹ *ᵥ intCastVec w) = ∑ i, (w i : ℝ) * σ i := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv, hAs]
      have hinv : A⁻¹ *ᵥ (A *ᵥ σ) = σ := by
        rw [Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec]
      rw [hinv]
      simp only [dotProduct, intCastVec]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcast (A *ᵥ σ) (intCastVec w), hreal, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_mul, Complex.ofReal_intCast]
  have hQξξ : (fun i => (((A *ᵥ σ) i : ℝ) : ℂ)) ⬝ᵥ ((liftToComplex (A⁻¹)) *ᵥ
        fun i => (((A *ᵥ σ) i : ℝ) : ℂ)) = ((realQuadForm A σ : ℝ) : ℂ) := by
    have hreal : (A *ᵥ σ) ⬝ᵥ (A⁻¹ *ᵥ (A *ᵥ σ)) = realQuadForm A σ := by
      have hinv : A⁻¹ *ᵥ (A *ᵥ σ) = σ := by
        rw [Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec]
      rw [hinv, realQuadForm]
      simp only [dotProduct]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcast (A *ᵥ σ) (A *ᵥ σ), hreal]
  have hIsq : (Complex.I * (t : ℂ)) ^ 2 = -((t : ℂ) ^ 2) := by
    calc (Complex.I * (t : ℂ)) ^ 2 = (Complex.I * Complex.I) * ((t : ℂ) ^ 2) := by ring
      _ = -((t : ℂ) ^ 2) := by rw [Complex.I_mul_I]; ring
  have hQz : ∀ w : Fin n → ℤ,
      complexQuadForm (liftToComplex (A⁻¹)) (fun i => (w i : ℂ) + Complex.I * b i)
        = ((realQuadForm (A⁻¹) (intCastVec w) : ℝ) : ℂ)
          - 2 * (Complex.I * (t : ℂ)) * ((∑ i, (w i : ℂ) * (σ i : ℂ)))
          - (t : ℂ) ^ 2 * ((realQuadForm A σ : ℝ) : ℂ) := by
    intro w
    have hM : (liftToComplex (A⁻¹))ᵀ = liftToComplex (A⁻¹) := liftToComplex_inv_transpose hA
    have hz : (fun i => (w i : ℂ) + Complex.I * b i)
        = (fun i => ((w i : ℝ) : ℂ))
          - (Complex.I * (t : ℂ)) • (fun i => (((A *ᵥ σ) i : ℝ) : ℂ)) := by
      funext i
      simp only [hb, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    unfold complexQuadForm
    rw [hz, cQuad_sub_smul hM, hQ0 w, hQξu w, hQξξ, hIsq]
    ring
  have hδ : ∀ w : Fin n → ℤ, dualTerm A t b w = K * χ w := by
    intro w
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hπC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    unfold dualTerm
    rw [hQz w, hK, hχ, ← Complex.exp_add]
    congr 1
    field_simp
    push_cast
    ring
  set C : ℂ := (((t ^ n * A.det : ℝ) : ℂ)) ^ (-(1 / 2) : ℂ) with hCdef
  have hθsum : ∀ S : Finset (Fin n), Summable fun v : Fin n → ℤ =>
      (∏ j ∈ S, ((ℓf v j : ℝ) : ℂ)) * thetaTerm A t b v := by
    intro S
    have hS := summable_weighted_thetaTerm (A := A) hA ht (c := c₁) hc₁ hQ₁ b S γ
    refine Summable.of_norm_bounded
      (f := fun v : Fin n → ℤ => (∏ j ∈ S, ((ℓf v j : ℝ) : ℂ)) * thetaTerm A t b v)
      hS fun v => ?_
    have h1 : ‖(∏ j ∈ S, ((ℓf v j : ℝ) : ℂ))‖ = ∏ j ∈ S, ‖ℓf v j‖ := by
      rw [Complex.norm_prod]
      exact Finset.prod_congr rfl fun j _ => by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, h1]
  have hRsum : ∀ S : Finset (Fin n), Summable fun w : Fin n → ℤ =>
      (∏ j ∈ S, (-(Complex.I) * (∑ i, (γ j i : ℂ)
        * ((liftToComplex (A⁻¹) *ᵥ fun k => (w k : ℂ) + Complex.I * b k) i)) / (t : ℂ)))
        * dualTerm A t b w := by
    intro S
    have hS := summable_weighted_dualTerm (A := A) hA ht (c := c₂) hc₂ hQ₂ b S γ
    set C₂ : ℝ := rexp ((π / t) * (realQuadForm A⁻¹ (fun i => (b i).re)
      + realQuadForm A⁻¹ (fun i => (b i).im) / 2
      + 4 * realQuadForm A⁻¹ (fun _ => (0 : ℝ)))) with hC₂
    have hbound : ∀ w : Fin n → ℤ, ‖dualTerm A t b w‖
        ≤ C₂ * rexp (-(π * c₂ / (4 * t) * ∑ i, (w i : ℝ) ^ 2)) := by
      intro w
      have h := norm_dualTerm_bshift (A := A) hA ht (c := c₂) hc₂ hQ₂ b (fun _ => (0 : ℝ)) w
        (s := 0) (by norm_num)
      simpa only [hC₂, Complex.ofReal_zero, zero_mul, add_zero] using h
    refine Summable.of_norm_bounded
      (f := fun w : Fin n → ℤ => (∏ j ∈ S, (-(Complex.I) * (∑ i, (γ j i : ℂ)
        * ((liftToComplex (A⁻¹) *ᵥ fun k => (w k : ℂ) + Complex.I * b k) i)) / (t : ℂ)))
          * dualTerm A t b w) ((hS.mul_left C₂).mul_left ((t ^ S.card)⁻¹)) fun w => ?_
    have hnorm : (∏ j ∈ S, ‖(-(Complex.I) * (∑ i, (γ j i : ℂ)
          * ((liftToComplex (A⁻¹) *ᵥ fun k => (w k : ℂ) + Complex.I * b k) i)) / (t : ℂ))‖)
        = (∏ j ∈ S, ‖∑ i, (γ j i : ℂ)
            * ((liftToComplex (A⁻¹) *ᵥ fun k => (w k : ℂ) + Complex.I * b k) i)‖) / t ^ S.card := by
      have h1 : ∀ j ∈ S, ‖(-(Complex.I) * (∑ i, (γ j i : ℂ)
            * ((liftToComplex (A⁻¹) *ᵥ fun k => (w k : ℂ) + Complex.I * b k) i)) / (t : ℂ))‖
          = ‖∑ i, (γ j i : ℂ)
            * ((liftToComplex (A⁻¹) *ᵥ fun k => (w k : ℂ) + Complex.I * b k) i)‖ / t := by
        intro j _
        rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos ht]
      rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, Finset.prod_const]
    rw [norm_mul, Complex.norm_prod, hnorm]
    calc (∏ j ∈ S, ‖∑ i, (γ j i : ℂ)
          * ((liftToComplex (A⁻¹) *ᵥ fun k => (w k : ℂ) + Complex.I * b k) i)‖) / t ^ S.card
          * ‖dualTerm A t b w‖
        ≤ (∏ j ∈ S, ‖∑ i, (γ j i : ℂ)
            * ((liftToComplex (A⁻¹) *ᵥ fun k => (w k : ℂ) + Complex.I * b k) i)‖) / t ^ S.card
          * (C₂ * rexp (-(π * c₂ / (4 * t) * ∑ i, (w i : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left (hbound w) (by positivity)
      _ = (t ^ S.card)⁻¹ * (C₂ * ((∏ j ∈ S, ‖∑ i, (γ j i : ℂ)
            * ((liftToComplex (A⁻¹) *ᵥ fun k => (w k : ℂ) + Complex.I * b k) i)‖)
          * rexp (-(π * c₂ / (4 * t) * ∑ i, (w i : ℝ) ^ 2)))) := by ring
  have hKa : K * (∑' v : Fin n → ℤ,
        (∏ j ∈ T, (((∑ i, γ j i * ((v i : ℝ) + σ i)) : ℝ) : ℂ))
          * cexp ((-(π * t * realQuadForm A (fun i => (v i : ℝ) + σ i)) : ℝ) : ℂ))
      = ∑' v : Fin n → ℤ, (∏ j ∈ T, (((ℓf v j : ℝ) : ℂ) + sf j)) * thetaTerm A t b v := by
    rw [← tsum_mul_left]
    refine tsum_congr fun v => ?_
    have hp : (∏ j ∈ T, (((∑ i, γ j i * ((v i : ℝ) + σ i)) : ℝ) : ℂ))
        = ∏ j ∈ T, (((ℓf v j : ℝ) : ℂ) + sf j) :=
      Finset.prod_congr rfl fun j _ => hfac v j
    rw [hp, hθ v]
    ring
  have hKb : K * (∑' w : Fin n → ℤ,
        (∏ j ∈ T, (-(Complex.I) / (t : ℂ))
            * (((∑ i, γ j i * (((A⁻¹) *ᵥ intCastVec w) i) : ℝ)) : ℂ))
          * cexp (-(π / t) * (realQuadForm (A⁻¹) (intCastVec w) : ℂ)
              + 2 * π * Complex.I * (∑ i, (w i : ℂ) * (σ i : ℂ))))
      = ∑' w : Fin n → ℤ, (∏ j ∈ T, xf w j) * dualTerm A t b w := by
    rw [← tsum_mul_left]
    refine tsum_congr fun w => ?_
    have hp : (∏ j ∈ T, (-(Complex.I) / (t : ℂ))
          * (((∑ i, γ j i * (((A⁻¹) *ᵥ intCastVec w) i) : ℝ)) : ℂ))
        = ∏ j ∈ T, xf w j := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hxf]
    have hχw : χ w = cexp (-(π / t) * (realQuadForm (A⁻¹) (intCastVec w) : ℂ)
        + 2 * π * Complex.I * (∑ i, (w i : ℂ) * (σ i : ℂ))) := congrFun hχ w
    rw [hp, ← hχw, hδ w]
    ring
  have hC1 : (∑' v : Fin n → ℤ, (∏ j ∈ T, (((ℓf v j : ℝ) : ℂ) + sf j)) * thetaTerm A t b v)
      = ∑ S ∈ T.powerset, (∏ j ∈ T \ S, sf j)
          * (∑' v : Fin n → ℤ, (∏ j ∈ S, ((ℓf v j : ℝ) : ℂ)) * thetaTerm A t b v) := by
    have hsumm : ∀ S ∈ T.powerset, Summable fun v : Fin n → ℤ => (∏ j ∈ T \ S, sf j)
        * ((∏ j ∈ S, ((ℓf v j : ℝ) : ℂ)) * thetaTerm A t b v) :=
      fun S _ => (hθsum S).mul_left _
    have hstep : (∑ S ∈ T.powerset, (∏ j ∈ T \ S, sf j)
          * (∑' v : Fin n → ℤ, (∏ j ∈ S, ((ℓf v j : ℝ) : ℂ)) * thetaTerm A t b v))
        = ∑ S ∈ T.powerset, ∑' v : Fin n → ℤ, (∏ j ∈ T \ S, sf j)
            * ((∏ j ∈ S, ((ℓf v j : ℝ) : ℂ)) * thetaTerm A t b v) :=
      Finset.sum_congr rfl fun S _ => by rw [tsum_mul_left]
    rw [hstep, ← Summable.tsum_finsetSum hsumm]
    refine tsum_congr fun v => ?_
    rw [Finset.prod_add (f := fun j => ((ℓf v j : ℝ) : ℂ)) (g := sf), Finset.sum_mul]
    exact Finset.sum_congr rfl fun S _ => by ring
  have hDfac : ∀ (w : Fin n → ℤ) (j : Fin n),
      (-(Complex.I) * (∑ i, (γ j i : ℂ)
        * ((liftToComplex (A⁻¹) *ᵥ fun k => (w k : ℂ) + Complex.I * b k) i)) / (t : ℂ))
        = xf w j - sf j := by
    intro w j
    have hMv : (liftToComplex (A⁻¹)) *ᵥ (fun k => (((A *ᵥ σ) k : ℝ) : ℂ))
        = fun k => ((σ k : ℝ) : ℂ) := by
      funext i
      have h2 : (∑ k, (A⁻¹) i k * (A *ᵥ σ) k) = σ i := by
        have h3 : (∑ k, (A⁻¹) i k * (A *ᵥ σ) k) = ((A⁻¹ *ᵥ (A *ᵥ σ)) i) := by
          simp only [Matrix.mulVec, dotProduct]
        rw [h3, Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec]
      show (∑ k, (((A⁻¹) i k : ℝ) : ℂ) * (((A *ᵥ σ) k : ℝ) : ℂ)) = ((σ i : ℝ) : ℂ)
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, h2]
    have hMuw : (∑ i, (γ j i : ℂ) * ((liftToComplex (A⁻¹) *ᵥ
          fun k => ((intCastVec w) k : ℂ)) i))
        = (((γ j ⬝ᵥ (A⁻¹ *ᵥ intCastVec w)) : ℝ) : ℂ) :=
      dualLin_liftToComplex (A⁻¹) (γ j) (intCastVec w)
    have hMw : (∑ i, (γ j i : ℂ) * ((liftToComplex (A⁻¹) *ᵥ fun k => b k) i))
        = ((-(t * (γ j ⬝ᵥ σ)) : ℝ) : ℂ) := by
      have hb' : (fun k => b k) = (-(t : ℂ)) • (fun k => (((A *ᵥ σ) k : ℝ) : ℂ)) := by
        funext k
        simp only [hb, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      rw [hb', Matrix.mulVec_smul, hMv]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hcast2 : (∑ i, ((γ j i : ℝ) : ℂ) * ((-(t : ℂ)) * ((σ i : ℝ) : ℂ)))
          = (((∑ i, γ j i * (-(t) * σ i)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Complex.ofReal_mul, Complex.ofReal_mul]
          push_cast
          ring
      rw [hcast2]
      congr 1
      rw [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsum : (∑ i, (γ j i : ℂ) * ((liftToComplex (A⁻¹) *ᵥ
          fun k => (w k : ℂ) + Complex.I * b k) i))
        = (((γ j ⬝ᵥ (A⁻¹ *ᵥ intCastVec w)) : ℝ) : ℂ)
          - (Complex.I * (t : ℂ)) * (((γ j ⬝ᵥ σ) : ℝ) : ℂ) := by
      have hsplit : (fun k => (w k : ℂ) + Complex.I * b k)
          = (fun k => ((intCastVec w) k : ℂ)) + Complex.I • (fun k => b k) := by
        funext k
        simp only [intCastVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_smul]
      rw [show (∑ i, (γ j i : ℂ) * (((liftToComplex (A⁻¹)) *ᵥ (fun k => ((intCastVec w) k : ℂ))
            + Complex.I • ((liftToComplex (A⁻¹)) *ᵥ fun k => b k)) i))
          = (∑ i, (γ j i : ℂ) * ((liftToComplex (A⁻¹)) *ᵥ (fun k => ((intCastVec w) k : ℂ))) i)
            + ∑ i, (γ j i : ℂ) * (Complex.I * ((liftToComplex (A⁻¹)) *ᵥ fun k => b k) i) from by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]]
      rw [hMuw]
      have h2 : (∑ i, (γ j i : ℂ) * (Complex.I * ((liftToComplex (A⁻¹)) *ᵥ fun k => b k) i))
          = Complex.I * (∑ i, (γ j i : ℂ) * ((liftToComplex (A⁻¹)) *ᵥ fun k => b k) i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h2, hMw]
      push_cast
      ring
    rw [hsum, hxf, hsf]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp
    simp only [dotProduct]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hExpR : (∑ S ∈ T.powerset, (∏ j ∈ T \ S, sf j)
        * (∑' w : Fin n → ℤ, (∏ j ∈ S, (-(Complex.I) * (∑ i, (γ j i : ℂ)
          * ((liftToComplex (A⁻¹) *ᵥ fun k => (w k : ℂ) + Complex.I * b k) i)) / (t : ℂ)))
            * dualTerm A t b w))
      = ∑' w : Fin n → ℤ, (∏ j ∈ T, xf w j) * dualTerm A t b w := by
    have hsumm : ∀ S ∈ T.powerset, Summable fun w : Fin n → ℤ => (∏ j ∈ T \ S, sf j)
        * ((∏ j ∈ S, (-(Complex.I) * (∑ i, (γ j i : ℂ)
          * ((liftToComplex (A⁻¹) *ᵥ fun k => (w k : ℂ) + Complex.I * b k) i)) / (t : ℂ)))
          * dualTerm A t b w) := fun S _ => (hRsum S).mul_left _
    have hstep : (∑ S ∈ T.powerset, (∏ j ∈ T \ S, sf j)
          * (∑' w : Fin n → ℤ, (∏ j ∈ S, (-(Complex.I) * (∑ i, (γ j i : ℂ)
            * ((liftToComplex (A⁻¹) *ᵥ fun k => (w k : ℂ) + Complex.I * b k) i)) / (t : ℂ)))
              * dualTerm A t b w))
        = ∑ S ∈ T.powerset, ∑' w : Fin n → ℤ, (∏ j ∈ T \ S, sf j)
            * ((∏ j ∈ S, (-(Complex.I) * (∑ i, (γ j i : ℂ)
              * ((liftToComplex (A⁻¹) *ᵥ fun k => (w k : ℂ) + Complex.I * b k) i)) / (t : ℂ)))
              * dualTerm A t b w) := by
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [tsum_mul_left]
    rw [hstep, ← Summable.tsum_finsetSum hsumm]
    refine tsum_congr fun w => ?_
    have hfac2 : ∀ S : Finset (Fin n), (∏ j ∈ S, (-(Complex.I) * (∑ i, (γ j i : ℂ)
          * ((liftToComplex (A⁻¹) *ᵥ fun k => (w k : ℂ) + Complex.I * b k) i)) / (t : ℂ)))
        = ∏ j ∈ S, (xf w j - sf j) := fun S => Finset.prod_congr rfl fun j _ => hDfac w j
    simp only [hfac2]
    have hstep2 : (∑ S ∈ T.powerset, (∏ j ∈ T \ S, sf j)
          * ((∏ j ∈ S, (xf w j - sf j)) * dualTerm A t b w))
        = (∑ S ∈ T.powerset, (∏ j ∈ S, (xf w j - sf j)) * (∏ j ∈ T \ S, sf j))
          * dualTerm A t b w := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun S _ => by ring
    rw [hstep2, ← Finset.prod_add (f := fun j => xf w j - sf j) (g := sf)]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by ring
  have hTsum : ∀ S ∈ T.powerset,
      (∑' v : Fin n → ℤ, (∏ j ∈ S, ((ℓf v j : ℝ) : ℂ)) * thetaTerm A t b v)
        = C * (∑' w : Fin n → ℤ, (∏ j ∈ S, (-(Complex.I) * (∑ i, (γ j i : ℂ)
            * ((liftToComplex (A⁻¹) *ᵥ fun k => (w k : ℂ) + Complex.I * b k) i)) / (t : ℂ)))
              * dualTerm A t b w) := by
    intro S hS
    have hsub : S ⊆ T := Finset.mem_powerset.mp hS
    have horthS : ∀ j ∈ S, ∀ j' ∈ S, j ≠ j' → γ j ⬝ᵥ ((A⁻¹) *ᵥ γ j') = 0 :=
      fun j hj j' hj' hne => horth j (hsub hj) j' (hsub hj') hne
    have h := poissonLaw_poly A hA ht b S γ horthS
    simpa only [hCdef, hℓf] using h
  have hfin : K * (∑' v : Fin n → ℤ,
        (∏ j ∈ T, (((∑ i, γ j i * ((v i : ℝ) + σ i)) : ℝ) : ℂ))
          * cexp ((-(π * t * realQuadForm A (fun i => (v i : ℝ) + σ i)) : ℝ) : ℂ))
      = K * (C * (∑' w : Fin n → ℤ,
            (∏ j ∈ T, (-(Complex.I) / (t : ℂ))
                * (((∑ i, γ j i * (((A⁻¹) *ᵥ intCastVec w) i) : ℝ)) : ℂ))
              * cexp (-(π / t) * (realQuadForm (A⁻¹) (intCastVec w) : ℂ)
                  + 2 * π * Complex.I * (∑ i, (w i : ℂ) * (σ i : ℂ))))) := by
    rw [hKa, hC1]
    calc ∑ S ∈ T.powerset, (∏ j ∈ T \ S, sf j)
          * (∑' v : Fin n → ℤ, (∏ j ∈ S, ((ℓf v j : ℝ) : ℂ)) * thetaTerm A t b v)
        = ∑ S ∈ T.powerset, (∏ j ∈ T \ S, sf j)
            * (C * (∑' w : Fin n → ℤ, (∏ j ∈ S, (-(Complex.I) * (∑ i, (γ j i : ℂ)
              * ((liftToComplex (A⁻¹) *ᵥ fun k => (w k : ℂ) + Complex.I * b k) i)) / (t : ℂ)))
              * dualTerm A t b w)) :=
          Finset.sum_congr rfl fun S hS => by rw [hTsum S hS]
      _ = C * ∑ S ∈ T.powerset, (∏ j ∈ T \ S, sf j)
            * (∑' w : Fin n → ℤ, (∏ j ∈ S, (-(Complex.I) * (∑ i, (γ j i : ℂ)
              * ((liftToComplex (A⁻¹) *ᵥ fun k => (w k : ℂ) + Complex.I * b k) i)) / (t : ℂ)))
              * dualTerm A t b w) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun S _ => by ring
      _ = C * (∑' w : Fin n → ℤ, (∏ j ∈ T, xf w j) * dualTerm A t b w) := by rw [hExpR]
      _ = C * (K * (∑' w : Fin n → ℤ,
            (∏ j ∈ T, (-(Complex.I) / (t : ℂ))
                * (((∑ i, γ j i * (((A⁻¹) *ᵥ intCastVec w) i) : ℝ)) : ℂ))
              * cexp (-(π / t) * (realQuadForm (A⁻¹) (intCastVec w) : ℂ)
                  + 2 * π * Complex.I * (∑ i, (w i : ℂ) * (σ i : ℂ))))) := by
          rw [hKb]
    ring
  refine mul_left_cancel₀ hKne ?_
  simpa only [hCdef] using hfin

end RankNGaussianPoisson

end

end NumberField.CompletedDedekindZeta

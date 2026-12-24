/-
  The Hecke matrices `heckeMatrix`/`heckeDiagMatrix` and their action on `ℍ`.

  These are the two substitutions `τ ↦ (τ + b)/ℓ` and `τ ↦ ℓτ` that generate the
  `ℓ + 1` cosets of the Hecke correspondence at `ℓ`. mathlib has **no** Hecke
  operator: `grep -rln heckeMatrix Mathlib/` is empty, and there is no
  `ModularForm.heckeU`/`heckeT`. FLT defines them in
  `Definitions/Def_ModularForm_HeckeOperator.lean` (204 lines, 41 declarations);
  the port first took only the 60-line subset the Φ_p cone used
  (`heckeMatrix`/`heckeDiagMatrix` and the two `coe_*_smul` facts), and the
  Hecke-operator topic (2026-09) extends it with the operator block, lines
  72–200, in full: `σ_hecke*`, `slash_hecke*_apply`, `heckeU`/`heckeT`, the
  three definitional rewrites, the `_zero_left`/`_zero`/`_apply` displays, the
  linearity algebra (`add`/`smul`/`neg`/`sub`) and `coeffHecke*` with its nine
  lemmas. This makes the file the verbatim subset of the pin's definition module
  that the port needs; the Tier-1 invariance results live in
  `FLTForHuman/ModularForms/HeckeInvariance.lean`.

  FLT provenance, pinned `aa2d8b3`:
  `Definitions/Def_ModularForm_HeckeOperator.lean` lines 11–200. All declarations
  are verbatim, including the pin's `@[simp]` attributes, and all are public as the
  pin has them: `heckeMatrix_zero`/`heckeDiagMatrix_zero`, the `det_*` family and
  the `denom_*` family were `private` here until 2026-10-18, when the `norm_sq`
  silo needed `det_heckeDiagMatrix{,_pos}` and the whole privatized family was
  promoted rather than leaving a private-name gap for the next consumer.
  `val_heckeMatrix` is public because the Fricke pair consumes it,
  `val_heckeDiagMatrix` because the analytic layer does, and
  `upperTriangularGL`/`val_upperTriangularGL` because the cusp-class layer's
  rational model needs them.
-/
import Mathlib.NumberTheory.ModularForms.SlashActions
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import FLTForHuman.Modular.Algebra.HeckeMatrix

set_option autoImplicit false

noncomputable section

open UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace ModularForm

/-! ## The operators `U_p` and `T_p`

FLT's `Def_ModularForm_HeckeOperator.lean` lines 72–200, verbatim: the `σ`-twists,
the two slash displays, the `Finset.range` operators, their `simp`/linearity
algebra, and the coefficient maps. -/

theorem σ_heckeMatrix (p j : ℕ) : UpperHalfPlane.σ (heckeMatrix p j) = .refl ℝ ℂ := by
  rw [UpperHalfPlane.σ, ite_eq_left (det_heckeMatrix_pos p j)]

theorem σ_heckeDiagMatrix (p : ℕ) : UpperHalfPlane.σ (heckeDiagMatrix p) = .refl ℝ ℂ := by
  rw [UpperHalfPlane.σ, ite_eq_left (det_heckeDiagMatrix_pos p)]

/-- The slash by `!![1, j; 0, p]` is the translate `τ ↦ (τ + j) / p` scaled by `p⁻¹`: the
automorphy factor is `(det γ) ^ (k - 1) * (c * τ + d) ^ (-k)`, and here `det γ = p` and
`c * τ + d = p`, so the two powers combine to `p ^ (k - 1) * p ^ (-k) = p⁻¹`. The `p⁻¹` is the
division by `p` of the average: `heckeU` sums the `p` translates, and this is what makes it
their mean. -/
theorem slash_heckeMatrix_apply (k : ℤ) {p : ℕ} (hp : p ≠ 0) (j : ℕ) (f : UpperHalfPlane → ℂ)
    (τ : UpperHalfPlane) :
    (f ∣[k] heckeMatrix p j) τ = (p : ℂ)⁻¹ * f (heckeMatrix p j • τ) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  rw [ModularForm.slash_apply, σ_heckeMatrix, det_heckeMatrix hp, denom_heckeMatrix hp]
  simp only [ContinuousAlgEquiv.refl_apply, Nat.abs_cast, Complex.ofReal_natCast]
  rw [mul_assoc, ← zpow_add₀ hp', show k - 1 + -k = -1 by ring, zpow_neg_one, mul_comm]

/-- The slash by `!![p, 0; 0, 1]` is the dilation `τ ↦ p * τ` scaled by `p ^ (k - 1)`: the
automorphy factor is `(det γ) ^ (k - 1) * (c * τ + d) ^ (-k)`, and here `det γ = p` and
`c * τ + d = 1`, so no division by `p` survives. This is the `p ^ (k - 1)` of the diagonal
summand of `T_p`. -/
theorem slash_heckeDiagMatrix_apply (k : ℤ) {p : ℕ} (hp : p ≠ 0) (f : UpperHalfPlane → ℂ)
    (τ : UpperHalfPlane) :
    (f ∣[k] heckeDiagMatrix p) τ = (p : ℂ) ^ (k - 1) * f (heckeDiagMatrix p • τ) := by
  rw [ModularForm.slash_apply, σ_heckeDiagMatrix, det_heckeDiagMatrix hp, denom_heckeDiagMatrix hp]
  simp only [ContinuousAlgEquiv.refl_apply, Nat.abs_cast, Complex.ofReal_natCast, one_zpow, mul_one]
  rw [mul_comm]

def heckeU (k : ℤ) (p : ℕ) (f : UpperHalfPlane → ℂ) : UpperHalfPlane → ℂ :=
  ∑ j ∈ Finset.range p, f ∣[k] heckeMatrix p j

def heckeT (k : ℤ) (p : ℕ) (f : UpperHalfPlane → ℂ) : UpperHalfPlane → ℂ :=
  heckeU k p f + f ∣[k] heckeDiagMatrix p

theorem heckeU_def (k : ℤ) (p : ℕ) (f : UpperHalfPlane → ℂ) :
    heckeU k p f = ∑ j ∈ Finset.range p, f ∣[k] heckeMatrix p j := rfl

theorem heckeT_eq_heckeU_add (k : ℤ) (p : ℕ) (f : UpperHalfPlane → ℂ) :
    heckeT k p f = heckeU k p f + f ∣[k] heckeDiagMatrix p := rfl

theorem heckeT_def (k : ℤ) (p : ℕ) (f : UpperHalfPlane → ℂ) :
    heckeT k p f = (∑ j ∈ Finset.range p, f ∣[k] heckeMatrix p j) + f ∣[k] heckeDiagMatrix p := rfl

@[simp] theorem heckeU_zero_left (k : ℤ) (f : UpperHalfPlane → ℂ) : heckeU k 0 f = 0 := by
  simp [heckeU]

@[simp] theorem heckeT_zero_left (k : ℤ) (f : UpperHalfPlane → ℂ) : heckeT k 0 f = f := by
  simp [heckeT]

theorem heckeU_apply (k : ℤ) {p : ℕ} (hp : p ≠ 0) (f : UpperHalfPlane → ℂ) (τ : UpperHalfPlane) :
    heckeU k p f τ = (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, f (heckeMatrix p j • τ) := by
  simp only [heckeU, Finset.sum_apply, slash_heckeMatrix_apply k hp, Finset.mul_sum]

theorem heckeT_apply (k : ℤ) {p : ℕ} (hp : p ≠ 0) (f : UpperHalfPlane → ℂ) (τ : UpperHalfPlane) :
    heckeT k p f τ = (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, f (heckeMatrix p j • τ)
      + (p : ℂ) ^ (k - 1) * f (heckeDiagMatrix p • τ) := by
  rw [heckeT, Pi.add_apply, heckeU_apply k hp, slash_heckeDiagMatrix_apply k hp]

@[simp] theorem heckeU_zero (k : ℤ) (p : ℕ) : heckeU k p (0 : UpperHalfPlane → ℂ) = 0 := by
  simp [heckeU]

@[simp] theorem heckeT_zero (k : ℤ) (p : ℕ) : heckeT k p (0 : UpperHalfPlane → ℂ) = 0 := by
  simp [heckeT]

theorem heckeU_add (k : ℤ) (p : ℕ) (f g : UpperHalfPlane → ℂ) :
    heckeU k p (f + g) = heckeU k p f + heckeU k p g := by
  simp [heckeU, Finset.sum_add_distrib]

theorem heckeT_add (k : ℤ) (p : ℕ) (f g : UpperHalfPlane → ℂ) :
    heckeT k p (f + g) = heckeT k p f + heckeT k p g := by
  simp only [heckeT, heckeU_add, SlashAction.add_slash]
  abel

theorem heckeU_smul (k : ℤ) (p : ℕ) (c : ℂ) (f : UpperHalfPlane → ℂ) :
    heckeU k p (c • f) = c • heckeU k p f := by
  simp only [heckeU, ModularForm.smul_slash, σ_heckeMatrix, ContinuousAlgEquiv.refl_apply,
    Finset.smul_sum]

theorem heckeT_smul (k : ℤ) (p : ℕ) (c : ℂ) (f : UpperHalfPlane → ℂ) :
    heckeT k p (c • f) = c • heckeT k p f := by
  rw [heckeT, heckeT, heckeU_smul, ModularForm.smul_slash, σ_heckeDiagMatrix,
    ContinuousAlgEquiv.refl_apply, smul_add]

theorem heckeU_neg (k : ℤ) (p : ℕ) (f : UpperHalfPlane → ℂ) : heckeU k p (-f) = -heckeU k p f := by
  simp [heckeU, Finset.sum_neg_distrib]

theorem heckeT_neg (k : ℤ) (p : ℕ) (f : UpperHalfPlane → ℂ) : heckeT k p (-f) = -heckeT k p f := by
  simp only [heckeT, heckeU_neg, SlashAction.neg_slash, neg_add]

theorem heckeU_sub (k : ℤ) (p : ℕ) (f g : UpperHalfPlane → ℂ) :
    heckeU k p (f - g) = heckeU k p f - heckeU k p g := by
  rw [sub_eq_add_neg, heckeU_add, heckeU_neg, ← sub_eq_add_neg]

theorem heckeT_sub (k : ℤ) (p : ℕ) (f g : UpperHalfPlane → ℂ) :
    heckeT k p (f - g) = heckeT k p f - heckeT k p g := by
  rw [sub_eq_add_neg, heckeT_add, heckeT_neg, ← sub_eq_add_neg]

def coeffHeckeT (k : ℤ) (p : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  a (n * p) + if p ∣ n then (p : ℂ) ^ (k - 1) * a (n / p) else 0

def coeffHeckeU (p : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  a (n * p)

/-- The formal dilation `V_p` on coefficient sequences: `a n` is placed at the exponent
`n * p`, and the other coefficients are zero. -/
def coeffHeckeV (p : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if p ∣ n then a (n / p) else 0

theorem coeffHeckeT_apply (k : ℤ) (p : ℕ) (a : ℕ → ℂ) (n : ℕ) :
    coeffHeckeT k p a n = a (n * p) + if p ∣ n then (p : ℂ) ^ (k - 1) * a (n / p) else 0 := rfl

theorem coeffHeckeU_apply (p : ℕ) (a : ℕ → ℂ) (n : ℕ) : coeffHeckeU p a n = a (n * p) := rfl

theorem coeffHeckeV_apply (p : ℕ) (a : ℕ → ℂ) (n : ℕ) :
    coeffHeckeV p a n = if p ∣ n then a (n / p) else 0 := rfl

theorem coeffHeckeT_of_dvd (k : ℤ) {p n : ℕ} (h : p ∣ n) (a : ℕ → ℂ) :
    coeffHeckeT k p a n = a (n * p) + (p : ℂ) ^ (k - 1) * a (n / p) := by
  rw [coeffHeckeT, ite_eq_left h]

theorem coeffHeckeT_of_not_dvd (k : ℤ) {p n : ℕ} (h : ¬ p ∣ n) (a : ℕ → ℂ) :
    coeffHeckeT k p a n = a (n * p) := by
  rw [coeffHeckeT, ite_eq_right h, add_zero]

theorem coeffHeckeT_eq_coeffHeckeU_add (k : ℤ) (p : ℕ) (a : ℕ → ℂ) (n : ℕ) :
    coeffHeckeT k p a n = coeffHeckeU p a n + if p ∣ n then (p : ℂ) ^ (k - 1) * a (n / p) else 0 := rfl

/-- The decomposition `T_p = U_p + p ^ (k - 1) • V_p` on coefficient sequences. -/
theorem coeffHeckeT_eq_add_smul (k : ℤ) (p : ℕ) :
    coeffHeckeT k p = coeffHeckeU p + (p : ℂ) ^ (k - 1) • coeffHeckeV p := by
  funext a n
  simp only [coeffHeckeT_apply, coeffHeckeU_apply, coeffHeckeV_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem coeffHeckeT_add (k : ℤ) (p : ℕ) (a b : ℕ → ℂ) :
    coeffHeckeT k p (a + b) = coeffHeckeT k p a + coeffHeckeT k p b := by
  funext n
  simp only [coeffHeckeT, Pi.add_apply]
  split_ifs <;> ring

theorem coeffHeckeT_smul (k : ℤ) (p : ℕ) (c : ℂ) (a : ℕ → ℂ) :
    coeffHeckeT k p (c • a) = c • coeffHeckeT k p a := by
  funext n
  simp only [coeffHeckeT, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem coeffHeckeU_add (p : ℕ) (a b : ℕ → ℂ) :
    coeffHeckeU p (a + b) = coeffHeckeU p a + coeffHeckeU p b := rfl

theorem coeffHeckeU_smul (p : ℕ) (c : ℂ) (a : ℕ → ℂ) :
    coeffHeckeU p (c • a) = c • coeffHeckeU p a := rfl

theorem coeffHeckeV_add (p : ℕ) (a b : ℕ → ℂ) :
    coeffHeckeV p (a + b) = coeffHeckeV p a + coeffHeckeV p b := by
  funext n
  by_cases h : p ∣ n <;> simp [coeffHeckeV, h]

theorem coeffHeckeV_smul (p : ℕ) (c : ℂ) (a : ℕ → ℂ) :
    coeffHeckeV p (c • a) = c • coeffHeckeV p a := by
  funext n
  by_cases h : p ∣ n <;> simp [coeffHeckeV, h]

end ModularForm

end

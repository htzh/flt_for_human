/-
  The pure `2 × 2` Hecke matrices and their action on `ℍ`.

  This is the matrix-definition layer carved out of
  `FLTForHuman/ModularForms/Defs/HeckeOperator.lean` so that the pure algebraic
  shelf (`FLTForHuman/Modular/Algebra/`) has no dependency on the
  `ModularForms/` tree.  The slash operators `U_p`/`T_p` and their algebra stay
  in `ModularForms/Defs/HeckeOperator.lean`, which imports this module and keeps
  the historical `ModularForm.*` names.

  Also carries the pure `tGL ℓ n = !![1, n/ℓ; 0, 1]` matrix/slash layer
  (`CuspForm.HeckeTGL.tGL` and its determinant, group/inverse and slash laws).
-/
module

public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace ModularForm

/-- `!![a, b; 0, d]` as an element of `GL (Fin 2) ℝ`, for `a * d ≠ 0`. -/
def upperTriangularGL (a b d : ℝ) (had : a * d ≠ 0) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; 0, d]
    (by rwa [Matrix.det_fin_two_of, mul_zero, sub_zero])

@[simp] theorem val_upperTriangularGL (a b d : ℝ) (had : a * d ≠ 0) :
    ((upperTriangularGL a b d had : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![a, b; 0, d] :=
  rfl

/-- The Hecke matrix `!![1, j; 0, p]` (the substitution `τ ↦ (τ + j)/p`). -/
def heckeMatrix (p j : ℕ) : GL (Fin 2) ℝ :=
  if hp : p = 0 then 1 else upperTriangularGL 1 j p (by rw [one_mul]; exact_mod_cast hp)

/-- The diagonal Hecke matrix `!![p, 0; 0, 1]` (the substitution `τ ↦ pτ`). -/
def heckeDiagMatrix (p : ℕ) : GL (Fin 2) ℝ :=
  if hp : p = 0 then 1 else upperTriangularGL p 0 1 (by rw [mul_one]; exact_mod_cast hp)

@[simp] theorem val_heckeMatrix {p : ℕ} (hp : p ≠ 0) (j : ℕ) :
    ((heckeMatrix p j : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(1 : ℝ), (j : ℝ); 0, (p : ℝ)] := by
  simp [heckeMatrix, hp]

@[simp] theorem val_heckeDiagMatrix {p : ℕ} (hp : p ≠ 0) :
    ((heckeDiagMatrix p : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(p : ℝ), 0; 0, 1] := by
  simp [heckeDiagMatrix, hp]

@[simp] theorem heckeMatrix_zero (j : ℕ) : heckeMatrix 0 j = 1 := by simp [heckeMatrix]

@[simp] theorem heckeDiagMatrix_zero : heckeDiagMatrix 0 = 1 := by simp [heckeDiagMatrix]

theorem det_heckeMatrix {p : ℕ} (hp : p ≠ 0) (j : ℕ) : ((heckeMatrix p j).det : ℝ) = p := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, val_heckeMatrix hp, Matrix.det_fin_two_of]
  ring

theorem det_heckeDiagMatrix {p : ℕ} (hp : p ≠ 0) : ((heckeDiagMatrix p).det : ℝ) = p := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, val_heckeDiagMatrix hp, Matrix.det_fin_two_of]
  ring

theorem det_heckeMatrix_pos (p j : ℕ) : 0 < ((heckeMatrix p j).det : ℝ) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [det_heckeMatrix hp]; exact_mod_cast Nat.pos_of_ne_zero hp

theorem det_heckeDiagMatrix_pos (p : ℕ) : 0 < ((heckeDiagMatrix p).det : ℝ) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [det_heckeDiagMatrix hp]; exact_mod_cast Nat.pos_of_ne_zero hp

theorem denom_heckeMatrix {p : ℕ} (hp : p ≠ 0) (j : ℕ) (τ : UpperHalfPlane) :
    UpperHalfPlane.denom (heckeMatrix p j) τ = p := by
  simp [UpperHalfPlane.denom, val_heckeMatrix hp]

theorem denom_heckeDiagMatrix {p : ℕ} (hp : p ≠ 0) (τ : UpperHalfPlane) :
    UpperHalfPlane.denom (heckeDiagMatrix p) τ = 1 := by
  simp [UpperHalfPlane.denom, val_heckeDiagMatrix hp]

/-- The action of the Hecke matrix on `ℍ`: `(heckeMatrix p j) • τ = (τ + j)/p`. -/
theorem coe_heckeMatrix_smul {p : ℕ} (hp : p ≠ 0) (j : ℕ) (τ : UpperHalfPlane) :
    ((heckeMatrix p j • τ : UpperHalfPlane) : ℂ) = ((τ : ℂ) + j) / p := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (det_heckeMatrix_pos p j)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, val_heckeMatrix hp]

/-- The action of the diagonal Hecke matrix on `ℍ`: `(heckeDiagMatrix p) • τ = pτ`. -/
theorem coe_heckeDiagMatrix_smul {p : ℕ} (hp : p ≠ 0) (τ : UpperHalfPlane) :
    ((heckeDiagMatrix p • τ : UpperHalfPlane) : ℂ) = (p : ℂ) * (τ : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (det_heckeDiagMatrix_pos p)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, val_heckeDiagMatrix hp]

end ModularForm

namespace CuspForm.HeckeTGL

-- pin: tGL (S_CuspForm_norm_sq_eq_pow_of_qCoeff_mul_eq_of_not_factorsThrough.lean:114)
def tGL (ℓ : ℕ) (n : ℤ) : GL (Fin 2) ℝ :=
  ModularForm.upperTriangularGL 1 ((n : ℝ) / ℓ) 1 (by norm_num)

-- pin: val_tGL (S_CuspForm_norm_sq_eq_pow_of_qCoeff_mul_eq_of_not_factorsThrough.lean:116)
@[scoped simp] theorem val_tGL (ℓ : ℕ) (n : ℤ) :
    ((tGL ℓ n : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![(1 : ℝ), (n : ℝ) / ℓ; 0, 1] := rfl

-- pin: det_tGL (S_CuspForm_norm_sq_eq_pow_of_qCoeff_mul_eq_of_not_factorsThrough.lean:119)
theorem det_tGL (ℓ : ℕ) (n : ℤ) : ((tGL ℓ n).det : ℝ) = 1 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, val_tGL, Matrix.det_fin_two_of]; ring

-- pin: det_tGL_pos (S_CuspForm_norm_sq_eq_pow_of_qCoeff_mul_eq_of_not_factorsThrough.lean:122)
theorem det_tGL_pos (ℓ : ℕ) (n : ℤ) : 0 < ((tGL ℓ n).det : ℝ) := by rw [det_tGL]; exact one_pos

-- pin: tGL_add (S_CuspForm_norm_sq_eq_pow_of_qCoeff_mul_eq_of_not_factorsThrough.lean:124)
theorem tGL_add (ℓ : ℕ) (m n : ℤ) : tGL ℓ m * tGL ℓ n = tGL ℓ (m + n) := by
  apply Units.ext
  rw [Units.val_mul, val_tGL, val_tGL, val_tGL]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring

-- pin: tGL_zero (S_CuspForm_norm_sq_eq_pow_of_qCoeff_mul_eq_of_not_factorsThrough.lean:130)
theorem tGL_zero (ℓ : ℕ) : tGL ℓ 0 = 1 := by
  apply Units.ext; rw [val_tGL]; ext i j; fin_cases i <;> fin_cases j <;> simp

-- pin: tGL_neg_mul (S_CuspForm_norm_sq_eq_pow_of_qCoeff_mul_eq_of_not_factorsThrough.lean:133)
theorem tGL_neg_mul (ℓ : ℕ) (n : ℤ) : tGL ℓ (-n) * tGL ℓ n = 1 := by
  rw [tGL_add, neg_add_cancel, tGL_zero]

-- pin: tGL_inv (S_CuspForm_norm_sq_eq_pow_of_qCoeff_mul_eq_of_not_factorsThrough.lean:136)
theorem tGL_inv (ℓ : ℕ) (n : ℤ) : (tGL ℓ n)⁻¹ = tGL ℓ (-n) :=
  inv_eq_of_mul_eq_one_left (tGL_neg_mul ℓ n)

-- pin: tGL_smul (S_CuspForm_norm_sq_eq_pow_of_qCoeff_mul_eq_of_not_factorsThrough.lean:146)
theorem tGL_smul (ℓ : ℕ) (n : ℤ) (τ : ℍ) : tGL ℓ n • τ = ((n : ℝ) / ℓ) +ᵥ τ := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos (det_tGL_pos ℓ n), coe_vadd]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, val_tGL]
  ring

-- pin: slash_tGL_apply (S_CuspForm_norm_sq_eq_pow_of_qCoeff_mul_eq_of_not_factorsThrough.lean:152)
theorem slash_tGL_apply (ℓ : ℕ) (n : ℤ) (k : ℤ) (F : ℍ → ℂ) (τ : ℍ) :
    (F ∣[k] tGL ℓ n) τ = F (tGL ℓ n • τ) := by
  rw [ModularForm.slash_apply]
  have hσ : UpperHalfPlane.σ (tGL ℓ n) = .refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left (det_tGL_pos ℓ n)]
  rw [hσ, det_tGL]
  simp [UpperHalfPlane.denom, val_tGL]

end CuspForm.HeckeTGL

end

/-
# The algebraic `tGL` translate sum

Extracted from `FLTForHuman/ModularForms/Analytic/NormSqPow.lean` (the pin's
`S_CuspForm_norm_sq_eq_pow_of_qCoeff_mul_eq_of_not_factorsThrough.lean`): the matrices
`tGL ℓ n = !![1, n/ℓ; 0, 1]`, their basic algebra, and the `q`-expansion identity

`∑_{u < ℓ} (F ∣[k] tGL ℓ u) = a * ℓ^(2-k) • (F ∣[k] heckeDiagMatrix ℓ)`

for a `Γ₁(M)` cusp form `F` with `qCoeff F (ℓ * n) = a * qCoeff F n`.

No Petersson inner product, `pair`, `Lam0`, or analytic continuation is used: the proof
is the root-of-unity sum on the `q`-expansion. The module is the clean algebraic home
for the identity the weight-two `NormSqPow` cell-pair argument will consume.
-/
import FLTForHuman.ModularForms.Defs.HeckeOperator
import FLTForHuman.ModularForms.QCoeff
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

noncomputable section

open UpperHalfPlane ModularForm Filter CongruenceSubgroup
open scoped MatrixGroups ModularForm ComplexConjugate

namespace CuspForm.HeckeTGL

-- pin: tGL (S_CuspForm_norm_sq_eq_pow_of_qCoeff_mul_eq_of_not_factorsThrough.lean:114)
def tGL (ℓ : ℕ) (n : ℤ) : GL (Fin 2) ℝ := upperTriangularGL 1 ((n : ℝ) / ℓ) 1 (by norm_num)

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

-- pin: tConjMat (S_CuspForm_norm_sq_eq_pow_of_qCoeff_mul_eq_of_not_factorsThrough.lean:160)

section qexp

local notation "Γ₁(" M ")" => ((Gamma1 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

variable {M : ℕ} {k : ℤ} {ℓ : ℕ}

-- pin: one_mem_strictPeriods (S_CuspForm_norm_sq_eq_pow_of_qCoeff_mul_eq_of_not_factorsThrough.lean:506)
theorem one_mem_strictPeriods (M : ℕ) : (1 : ℝ) ∈ (Γ₁(M)).strictPeriods := by
  rw [CongruenceSubgroup.strictPeriods_Gamma1]
  exact AddSubgroup.mem_zmultiples _

-- pin: hasSum_F (S_CuspForm_norm_sq_eq_pow_of_qCoeff_mul_eq_of_not_factorsThrough.lean:510)
-- the `Fact (IsCusp OnePoint.infty (Γ₁(M)))` binding is load-bearing: it is the instance
-- argument of `ModularFormClass.bdd_at_infty`.
theorem hasSum_F (F : CuspForm Γ₁(M) k) (z : ℍ) :
    HasSum (fun n : ℕ => (qExpansion 1 F).coeff n • Function.Periodic.qParam 1 (z : ℂ) ^ n) (F z) := by
  have : Fact (IsCusp OnePoint.infty (Γ₁(M))) :=
    ⟨(Γ₁(M)).isCusp_of_mem_strictPeriods one_pos (one_mem_strictPeriods M)⟩
  exact UpperHalfPlane.hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex F (one_mem_strictPeriods M))
    (CuspForm.holo' F) (ModularFormClass.bdd_at_infty F) z

-- pin: qParam_tGL_smul (S_CuspForm_norm_sq_eq_pow_of_qCoeff_mul_eq_of_not_factorsThrough.lean:518)
theorem qParam_tGL_smul (hℓ : ℓ ≠ 0) (u : ℕ) (τ : ℍ) :
    Function.Periodic.qParam 1 ((tGL ℓ (u : ℤ) • τ : ℍ) : ℂ)
      = Function.Periodic.qParam 1 (τ : ℂ) * Complex.exp (2 * Real.pi * Complex.I / ℓ) ^ u := by
  rw [tGL_smul, coe_vadd, Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 1
  push_cast
  have hℓ' : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ
  field_simp
  ring

-- pin: qParam_heckeDiag_smul (S_CuspForm_norm_sq_eq_pow_of_qCoeff_mul_eq_of_not_factorsThrough.lean:529)
theorem qParam_heckeDiag_smul (hℓ : ℓ ≠ 0) (τ : ℍ) :
    Function.Periodic.qParam 1 ((heckeDiagMatrix ℓ • τ : ℍ) : ℂ) = Function.Periodic.qParam 1 (τ : ℂ) ^ ℓ := by
  rw [coe_heckeDiagMatrix_smul hℓ, Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  ring

-- pin: geom_sum_root (S_CuspForm_norm_sq_eq_pow_of_qCoeff_mul_eq_of_not_factorsThrough.lean:535)
theorem geom_sum_root (hℓ : ℓ ≠ 0) (n : ℕ) :
    ∑ u ∈ Finset.range ℓ, (Complex.exp (2 * Real.pi * Complex.I / ℓ) ^ u) ^ n
      = if ℓ ∣ n then (ℓ : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp ℓ hℓ
  set ζ := Complex.exp (2 * Real.pi * Complex.I / ℓ)
  have hx : ∀ u : ℕ, (ζ ^ u) ^ n = (ζ ^ n) ^ u := fun u => by rw [← pow_mul, ← pow_mul, mul_comm]
  simp only [hx]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd n).mpr h]
    simp
  · have hne : ζ ^ n ≠ 1 := fun h1 => h ((hζ.pow_eq_one_iff_dvd n).mp h1)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]

-- pin: sum_apply_tGL_smul (S_CuspForm_norm_sq_eq_pow_of_qCoeff_mul_eq_of_not_factorsThrough.lean:548)
theorem sum_apply_tGL_smul (hℓ : ℓ ≠ 0) (F : CuspForm Γ₁(M) k) (a : ℂ)
    (ha : ∀ n : ℕ, ModularFormClass.qCoeff F (ℓ * n) = a * ModularFormClass.qCoeff F n) (τ : ℍ) :
    ∑ u ∈ Finset.range ℓ, F (tGL ℓ (u : ℤ) • τ) = (ℓ : ℂ) * a * F (heckeDiagMatrix ℓ • τ) := by
  set c : ℕ → ℂ := fun n => (qExpansion 1 F).coeff n with hc
  set q := Function.Periodic.qParam 1 (τ : ℂ) with hq
  set ζ := Complex.exp (2 * Real.pi * Complex.I / ℓ) with hζ
  have ha' : ∀ m : ℕ, c (ℓ * m) = a * c m := fun m => ha m

  set g : ℕ → ℂ := fun n => (if ℓ ∣ n then (ℓ : ℂ) else 0) * (c n * q ^ n) with hg

  have h1 : HasSum g (∑ u ∈ Finset.range ℓ, F (tGL ℓ (u : ℤ) • τ)) := by
    have hu : ∀ u ∈ Finset.range ℓ,
        HasSum (fun n : ℕ => c n * (q ^ n * (ζ ^ u) ^ n)) (F (tGL ℓ (u : ℤ) • τ)) := by
      intro u _
      have h := hasSum_F F (tGL ℓ (u : ℤ) • τ)
      simp only [qParam_tGL_smul hℓ u τ, smul_eq_mul, mul_pow] at h
      exact h
    have hs := hasSum_sum hu
    refine hs.congr_fun fun n => ?_
    show (if ℓ ∣ n then (ℓ : ℂ) else 0) * (c n * q ^ n) = ∑ i ∈ Finset.range ℓ, c n * (q ^ n * (ζ ^ i) ^ n)
    have : ∀ i : ℕ, c n * (q ^ n * (ζ ^ i) ^ n) = (c n * q ^ n) * (ζ ^ i) ^ n := fun i => by ring
    simp only [this]
    rw [← Finset.mul_sum, geom_sum_root hℓ n]
    ring

  have h2 : HasSum (fun m : ℕ => g (ℓ * m)) ((ℓ : ℂ) * a * F (heckeDiagMatrix ℓ • τ)) := by
    have h := (hasSum_F F (heckeDiagMatrix ℓ • τ)).mul_left ((ℓ : ℂ) * a)
    simp only [qParam_heckeDiag_smul hℓ τ, smul_eq_mul] at h
    refine h.congr_fun fun m => ?_
    simp only [hg, ite_eq_left (dvd_mul_right ℓ m), ha' m, ← hq, pow_mul]
    ring

  have h3 : HasSum g ((ℓ : ℂ) * a * F (heckeDiagMatrix ℓ • τ)) := by
    refine (Function.Injective.hasSum_iff (mul_right_injective₀ hℓ) ?_).mp h2
    intro x hx
    have hnd : ¬ ℓ ∣ x := fun ⟨m, hm⟩ => hx ⟨m, hm.symm⟩
    simp only [hg, ite_eq_right hnd, zero_mul]
  exact h1.unique h3

-- pin: sum_slash_tGL (S_CuspForm_norm_sq_eq_pow_of_qCoeff_mul_eq_of_not_factorsThrough.lean:587)
theorem sum_slash_tGL (hℓ : ℓ ≠ 0) (F : CuspForm Γ₁(M) k) (a : ℂ)
    (ha : ∀ n : ℕ, ModularFormClass.qCoeff F (ℓ * n) = a * ModularFormClass.qCoeff F n) :
    ∑ u ∈ Finset.range ℓ, ((⇑F : ℍ → ℂ) ∣[k] tGL ℓ (u : ℤ))
      = (a * (ℓ : ℂ) ^ (2 - k)) • ((⇑F : ℍ → ℂ) ∣[k] heckeDiagMatrix ℓ) := by
  funext τ
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, slash_heckeDiagMatrix_apply k hℓ]
  simp only [slash_tGL_apply]
  rw [sum_apply_tGL_smul hℓ F a ha τ]
  have hℓ' : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ
  rw [show (2 : ℤ) - k = 1 - (k - 1) by ring, zpow_sub₀ hℓ', zpow_one]
  field_simp

end qexp

end CuspForm.HeckeTGL

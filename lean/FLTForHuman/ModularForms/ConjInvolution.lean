/-
  The `j`-conjugation involution on cusp forms, and its period law.

  * `CuspForm.ConjInvolution.conjOf` — the conjugate cusp form `conj ∘ f ∘ J`, for a `Γ` normalised by
    the `J`-involution `jConjSL` of `ModularCurve.Period`;
  * `conjOf_apply` and `CuspForm.exists_apply_eq_conj_apply_J_smul_of_forall_jConjSL_mem` — its
    pointwise reading, and the existential form;
  * `jConjSL_entry_00`/`01`/`10`/`11`, `J_smul_sl_smul`, `J_smul_I` — the reflection action of `J` on
    `Γ ≤ SL(2, ℤ)`;
  * `periodOf_jConj` — the period law at `Γ_H(M)`: the period of `f` at `jConjGammaH γ` is minus the
    conjugate of the period of the conjugate form at `γ`.

  **Why this module exists (one home).** The general block was written inside
  `ModularForms/PrimitiveFormExistence.lean` and the reflection lemmas plus the period law inside
  `ModularForms/EichlerShimura/WeightTwoCohomology.lean` (both `private` there). The Abel–Jacobi
  bridge needs them and neither module is in its import cone — importing `PrimitiveFormExistence`
  costs an extra olean load for a whole newform-decomposition cone — so the declarations are promoted
  here and the two modules now import this one, their copies deleted. The pin's namespace
  (`CuspForm.ConjInvolution`) is kept, so every call site is unchanged.

  spec-pin: Theorems/Thm_CuspForm_exists_apply_eq_conj_apply_J_smul_of_forall_jConjSL_mem.lean
  spec-pin: P2M/Sol/S_CuspForm_exists_apply_eq_conj_apply_J_smul_of_forall_jConjSL_mem.lean
  spec-pin: Theorems/Thm_CohCarrier_exists_eichlerShimura_H1_gammaH.lean
  spec-pin: P2M/Sol/S_CohCarrier_exists_eichlerShimura_H1_gammaH.lean
-/
module

public import FLTForHuman.ModularForms.CohCarrier.CharInvolution
public import FLTForHuman.ModularForms.EichlerShimura.PeriodOf
public import Mathlib.NumberTheory.ModularForms.QExpansion

@[expose] public section

set_option autoImplicit false

noncomputable section

open UpperHalfPlane Matrix Matrix.SpecialLinearGroup
open CongruenceSubgroup ModularCurve ModularCurve.Period UpperHalfPlane
open scoped MatrixGroups ModularForm ComplexConjugate Pointwise

namespace CuspForm

namespace ConjInvolution
open CuspForm

theorem J_inv_mul_mapGL_mul_J (γ : SL(2, ℤ)) :
    UpperHalfPlane.J⁻¹ * (mapGL ℝ γ : GL (Fin 2) ℝ) * UpperHalfPlane.J =
      (mapGL ℝ (ModularCurve.Period.jConjSL γ) : GL (Fin 2) ℝ) := by
  have hJ : UpperHalfPlane.J⁻¹ = UpperHalfPlane.J := by
    rw [inv_eq_iff_mul_eq_one, ← sq, UpperHalfPlane.J_sq]
  rw [hJ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [UpperHalfPlane.J, Matrix.mul_apply, Fin.sum_univ_two, ModularCurve.Period.jConjMat,
      Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.vecMul, dotProduct]

theorem conjAct_J_inv_smul_eq (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ γ ∈ Γ, ModularCurve.Period.jConjSL γ ∈ Γ) :
    ConjAct.toConjAct (UpperHalfPlane.J)⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ)) =
      (Γ : Subgroup (GL (Fin 2) ℝ)) := by
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, inv_inv,
    ConjAct.toConjAct_smul]
  constructor
  · rintro ⟨γ, hγ, hx⟩
    refine ⟨ModularCurve.Period.jConjSL γ, hΓ γ hγ, ?_⟩
    rw [← J_inv_mul_mapGL_mul_J]
    rw [show (mapGL ℝ γ : GL (Fin 2) ℝ) = UpperHalfPlane.J * x * UpperHalfPlane.J⁻¹ from hx]
    group
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨ModularCurve.Period.jConjSL γ, hΓ γ hγ, ?_⟩
    change (mapGL ℝ (ModularCurve.Period.jConjSL γ) : GL (Fin 2) ℝ) = _
    rw [← J_inv_mul_mapGL_mul_J]
    have hJ : UpperHalfPlane.J⁻¹ = UpperHalfPlane.J := by
      rw [inv_eq_iff_mul_eq_one, ← sq, UpperHalfPlane.J_sq]
    rw [hJ]

def conjOf (Γ : Subgroup SL(2, ℤ)) (hΓ : ∀ γ ∈ Γ, ModularCurve.Period.jConjSL γ ∈ Γ) {k : ℤ}
    (f : CuspForm Γ k) : CuspForm Γ k :=
  (CuspForm.translate f UpperHalfPlane.J).copy ((⇑f) ∣[k] UpperHalfPlane.J) rfl
    (conjAct_J_inv_smul_eq Γ hΓ).symm

theorem conjOf_apply (Γ : Subgroup SL(2, ℤ)) (hΓ : ∀ γ ∈ Γ, ModularCurve.Period.jConjSL γ ∈ Γ) {k : ℤ}
    (f : CuspForm Γ k) (τ : ℍ) : conjOf Γ hΓ f τ = conj (f (UpperHalfPlane.J • τ)) := by
  show ((⇑f) ∣[k] UpperHalfPlane.J) τ = _
  rw [ModularForm.slash_def]
  simp [UpperHalfPlane.sigma_J, UpperHalfPlane.denom_J, UpperHalfPlane.det_J]

theorem jConjSL_entry_00 (γ : SL(2, ℤ)) : (jConjSL γ) 0 0 = γ 0 0 := by
  show jConjMat ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = _
  rw [jConjMat_apply_zero_zero]

theorem jConjSL_entry_01 (γ : SL(2, ℤ)) : (jConjSL γ) 0 1 = -(γ 0 1) := by
  show jConjMat ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = _
  rw [jConjMat_apply_zero_one]

theorem jConjSL_entry_10 (γ : SL(2, ℤ)) : (jConjSL γ) 1 0 = -(γ 1 0) := by
  show jConjMat ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = _
  rw [jConjMat_apply_one_zero]

theorem jConjSL_entry_11 (γ : SL(2, ℤ)) : (jConjSL γ) 1 1 = γ 1 1 := by
  show jConjMat ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = _
  rw [jConjMat_apply_one_one]

theorem J_smul_sl_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    UpperHalfPlane.J • (γ • τ) = jConjSL γ • (UpperHalfPlane.J • τ) := by
  ext1
  rw [coe_J_smul, UpperHalfPlane.coe_specialLinearGroup_apply,
    UpperHalfPlane.coe_specialLinearGroup_apply, coe_J_smul,
    jConjSL_entry_00, jConjSL_entry_01, jConjSL_entry_10, jConjSL_entry_11,
    map_neg, map_neg, Complex.ofReal_neg, Complex.ofReal_neg, map_div₀, map_add, map_add,
    map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_ofReal]
  ring

theorem J_smul_I : UpperHalfPlane.J • UpperHalfPlane.I = UpperHalfPlane.I := by
  ext1
  rw [coe_J_smul, coe_I, Complex.conj_I, neg_neg]

end ConjInvolution

end CuspForm

namespace CohCarrier

namespace EichlerShimuraGammaH

open CohCarrier

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

omit [NeZero M] in
theorem periodOf_jConj (f fρ : CuspForm (CohCarrier.GammaH M H) 2)
    (hρ : ∀ τ : ℍ, fρ τ = conj (f (UpperHalfPlane.J • τ))) (γ : ↥(CohCarrier.GammaH M H)) :
    periodOf (CohCarrier.GammaH M H) (jConjGammaH M H γ) f =
      -conj (periodOf (CohCarrier.GammaH M H) γ fρ) := by
  have h := periodAlongOf_eq_neg_conj_periodAlongOf_J_smul (CohCarrier.GammaH M H) f fρ hρ
    UpperHalfPlane.I ((γ : SL(2, ℤ)) • UpperHalfPlane.I)
  rw [CuspForm.ConjInvolution.J_smul_sl_smul, CuspForm.ConjInvolution.J_smul_I] at h
  show periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I
      (((jConjGammaH M H γ : ↥(CohCarrier.GammaH M H)) : SL(2, ℤ)) • UpperHalfPlane.I) f =
    -conj (periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I ((γ : SL(2, ℤ)) • UpperHalfPlane.I) fρ)
  rw [coe_jConjGammaH, h, map_neg, neg_neg, Complex.conj_conj]

end EichlerShimuraGammaH

end CohCarrier

theorem CuspForm.exists_apply_eq_conj_apply_J_smul_of_forall_jConjSL_mem
    (Γ : Subgroup SL(2, ℤ)) (hΓ : ∀ γ ∈ Γ, ModularCurve.Period.jConjSL γ ∈ Γ) (k : ℤ)
    (f : CuspForm Γ k) :
    ∃ g : CuspForm Γ k, ∀ τ : UpperHalfPlane, g τ = (starRingEnd ℂ) (f (UpperHalfPlane.J • τ)) := by
  exact ⟨CuspForm.ConjInvolution.conjOf Γ hΓ f, CuspForm.ConjInvolution.conjOf_apply Γ hΓ f⟩

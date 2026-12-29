/-
  m3 — the `Γ₀` coset permutation, the `SL₂` diagonal transport, and the
  `Δ`-ratio invariance.

  The two pure `SL₂` inputs now live in the algebra shelf:

  * `exists_perm_gamma0_cosetReps` —
    `Modular/Algebra/CuspStabilizers.lean` (finite-level cusp cosets);
  * `exists_sl2_heckeDiagMatrix_smul_eq` —
    `Modular/Algebra/HeckeDoubleCosets.lean` (diagonal Hecke conjugation).

  This compatibility module re-exports both and keeps the analytic third
  headline, `discriminant_div_discriminant_heckeDiagMatrix_smul`.

  FLT provenance, pinned `aa2d8b3`:
  * `P2M/Sol/S_ModularCurve_exists_perm_gamma0_cosetReps.lean` (134 lines)
  * `P2M/Sol/S_ModularCurve_exists_sl2_heckeDiagMatrix_smul_eq.lean` (68 lines)
  * `P2M/Sol/S_ModularCurve_discriminant_div_discriminant_heckeDiagMatrix_smul.lean` (55 lines)
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Group
public import FLTForHuman.ModularForms.Defs.HeckeOperator -- shake: keep
public import FLTForHuman.Modular.Algebra.CuspStabilizers -- shake: keep
public import FLTForHuman.Modular.Algebra.HeckeDoubleCosets

@[expose] public section

set_option autoImplicit false

noncomputable section

open CongruenceSubgroup UpperHalfPlane

open scoped MatrixGroups ModularForm

namespace ModularCurve

export Modular.Algebra.CuspStabilizers (exists_perm_gamma0_cosetReps)
export Modular.Algebra.HeckeDoubleCosets (exists_sl2_heckeDiagMatrix_smul_eq)

namespace QexpN

open Matrix.SpecialLinearGroup ModularForm

private theorem discriminant_div_discriminant_heckeDiagMatrix_smul' (N : ℕ) [NeZero N]
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hγ : γ ∈ CongruenceSubgroup.Gamma0 N)
    (τ : UpperHalfPlane) :
    ModularForm.discriminant (γ • τ)
        / ModularForm.discriminant (ModularForm.heckeDiagMatrix N • γ • τ)
      = ModularForm.discriminant τ
        / ModularForm.discriminant (ModularForm.heckeDiagMatrix N • τ) := by
  obtain ⟨γ', hact, hden⟩ := exists_sl2_heckeDiagMatrix_smul_eq N γ hγ
  have hγSL : (mapGL ℝ γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
  have hγ'SL : (mapGL ℝ γ' : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ', rfl⟩
  have hΔγ : ModularForm.discriminant (γ • τ)
      = UpperHalfPlane.denom (γ : Matrix.GeneralLinearGroup (Fin 2) ℝ) (τ : ℂ) ^ (12 : ℤ)
        * ModularForm.discriminant τ := by
    have h := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hγSL τ
    simp [CuspForm.coe_discriminant] at h
    exact h
  have hΔγ' : ModularForm.discriminant (γ' • ModularForm.heckeDiagMatrix N • τ)
      = UpperHalfPlane.denom (γ' : Matrix.GeneralLinearGroup (Fin 2) ℝ)
          (((ModularForm.heckeDiagMatrix N • τ : UpperHalfPlane)) : ℂ) ^ (12 : ℤ)
        * ModularForm.discriminant (ModularForm.heckeDiagMatrix N • τ) := by
    have h := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hγ'SL
        (ModularForm.heckeDiagMatrix N • τ)
    simp [CuspForm.coe_discriminant] at h
    exact h
  rw [hact τ, hΔγ, hΔγ', hden τ,
    mul_div_mul_left _ _ (zpow_ne_zero 12 (UpperHalfPlane.denom_ne_zero _ _))]

end QexpN

theorem discriminant_div_discriminant_heckeDiagMatrix_smul (N : ℕ) [NeZero N]
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hγ : γ ∈ CongruenceSubgroup.Gamma0 N)
    (τ : UpperHalfPlane) :
    ModularForm.discriminant (γ • τ) / ModularForm.discriminant (ModularForm.heckeDiagMatrix N • γ • τ) =
      ModularForm.discriminant τ / ModularForm.discriminant (ModularForm.heckeDiagMatrix N • τ) :=
  QexpN.discriminant_div_discriminant_heckeDiagMatrix_smul' N γ hγ τ

end ModularCurve

end

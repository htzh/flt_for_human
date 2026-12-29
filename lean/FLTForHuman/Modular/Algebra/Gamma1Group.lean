/-
  The lower-unipotent subgroup elements `S T^m S⁻¹` and the elementary
  translation/conjugation lemmas used in the `Γ₁` level-lowering arguments.

  The declarations were moved out of the `NebentypusSeparation` development so
  that they live in the pure `Modular/Algebra` layer and can be imported by the
  weight-two level-lowering code without reaching into that module.
-/
module

public import Mathlib.NumberTheory.ModularForms.Basic -- shake: keep
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open CongruenceSubgroup Matrix SpecialLinearGroup

open scoped MatrixGroups ModularForm

namespace CuspForm
namespace Gamma1Group


def gL (m : ℤ) : SL(2, ℤ) := ModularGroup.S * ModularGroup.T ^ m * ModularGroup.S⁻¹


lemma coe_gL (m : ℤ) : (gL m : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -m, 1] := by
  rw [gL, ModularGroup.S_inv, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.SpecialLinearGroup.coe_neg,
    ModularGroup.coe_S]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma gL_apply (m : ℤ) (i j : Fin 2) : (gL m) i j = !![(1 : ℤ), 0; -m, 1] i j := by
  rw [← coe_gL]

lemma gL_mem_Gamma (m : ℕ) : gL (m : ℤ) ∈ CongruenceSubgroup.Gamma m := by
  rw [Gamma_mem]; simp [gL_apply]

lemma gL_comm (m m' : ℤ) : gL m * gL m' = gL m' * gL m := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_gL, coe_gL]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

lemma comm_gL_eq_one (m m' : ℤ) : gL m * gL m' * (gL m)⁻¹ * (gL m')⁻¹ = 1 := by
  rw [gL_comm, mul_inv_cancel_right, mul_inv_cancel]

lemma conj_gL_mem_Gamma (N : ℕ) {h : SL(2, ℤ)} (hh : h ∈ Gamma1 N) (c : ℤ)
    (hbc : (N : ℤ) ∣ h 0 1 * c) : h * gL c * h⁻¹ * (gL c)⁻¹ ∈ CongruenceSubgroup.Gamma N := by
  rw [Gamma_mem']
  simp only [map_mul, map_inv]
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  rw [Gamma1_mem] at hh
  obtain ⟨ha, hd, hc0⟩ := hh
  have hbc' : ((h 0 1 : ℤ) : ZMod N) * (c : ZMod N) = 0 := by
    rw [← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hbc
  have hcb : (c : ZMod N) * ((h 0 1 : ℤ) : ZMod N) = 0 := by rw [mul_comm]; exact hbc'
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, gL_apply, ha, hd, hc0,
      mul_neg, neg_mul, hbc', hcb]

lemma T_zpow_mem_Gamma1 (N : ℕ) (b : ℤ) : ModularGroup.T ^ b ∈ Gamma1 N := by
  rw [Gamma1_mem]; simp [ModularGroup.coe_T_zpow]

lemma T_zpow_neg_mul_mem_Gamma {M : ℕ} {m : SL(2, ℤ)} (hm : m ∈ Gamma1 M) :
    ModularGroup.T ^ (-(m 0 1)) * m ∈ CongruenceSubgroup.Gamma M := by
  rw [Gamma1_mem] at hm
  obtain ⟨ha, hd, hc⟩ := hm
  rw [Gamma_mem]
  have e : ∀ i j, (ModularGroup.T ^ (-(m 0 1)) * m) i j
      = !![m 0 0 - m 0 1 * m 1 0, m 0 1 - m 0 1 * m 1 1; m 1 0, m 1 1] i j := by
    intro i j
    show ((ModularGroup.T ^ (-(m 0 1)) * m : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j = _
    rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  simp only [e, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  push_cast
  rw [ha, hd, hc]
  exact ⟨by ring, by ring, rfl, rfl⟩


end Gamma1Group
end CuspForm

end

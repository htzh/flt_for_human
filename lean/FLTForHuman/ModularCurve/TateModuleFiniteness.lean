/-
# The Tate module of the Jacobian is finite and free

`J_H(M)` and `J₁(M)` are the Jacobians of the modular curves `X_H(M)` and `X₁(M)` over `ℚ̄`, i.e. the
degree-zero divisor class groups of their function fields.  Their Tate modules `lim J[pⁿ]` are finite
free `ℤ_[p]`-modules.

**The route.**  Both fields are function fields over an algebraically closed field of characteristic
zero reached by a transcendental generator with finite-degree simple subextension, so
`Pic0.abelJacobiCard_genus` counts the torsion: `#J[pⁿ] = p ^ (2 g n)`.  Divisibility of `Pic⁰` makes
multiplication by `p` onto, so the rank-`d` Tate-module rows (`TateModule.RankD`) apply with
`d = 2 g`, and the torsion of `J` is definitionally the torsion of `Pic⁰` of the same field.  The
genus is read off from the field, not from the curve, so nothing about the model enters.

The two rows differ only in the field: `J₁` is `X₁`'s function field and `J_H` is `X_H`'s, and both
field bundles (`IsCurveOver`, `HasCanonicalDivisor`, the transcendental generator) are already rows
of the tree at those fields.

Wire: `spec/check_port.py` diffs every public declaration of this module against the pin files
named by the `spec-pin:` lines below.

spec-pin: Theorems/Thm_ModularCurve_moduleFinite_and_free_padicInt_tateModule_jH.lean
spec-pin: P2M/Sol/S_ModularCurve_moduleFinite_and_free_padicInt_tateModule_jH.lean
spec-pin: Theorems/Thm_ModularCurve_moduleFinite_padicInt_tateModule_jOne.lean
spec-pin: P2M/Sol/S_ModularCurve_moduleFinite_padicInt_tateModule_jOne.lean
-/
import FLTForHuman.AlgebraicCurve.Pic0.DivisibilityGeneral
import FLTForHuman.Elliptic.TateModuleRankD
import FLTForHuman.ModularCurve.X1.FunctionFieldBaseChange
import FLTForHuman.ModularCurve.X1.Structure
import FLTForHuman.ModularCurve.XH.FunctionField
import FLTForHuman.ModularForms.Gamma1CuspStructure

set_option autoImplicit false

noncomputable section

open AlgebraicCurve ModularCurve

namespace ModularCurve

namespace TateModuleFinite

open scoped MatrixGroups

/-- A finite-degree simple subextension makes a field essentially of finite type: the generator
together with a basis of the subextension generates everything. -/
private theorem essFiniteType_of_presentation {K F : Type*} [Field K] [Field F] [Algebra K F]
    {x : F} (hfin : FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F) :
    Algebra.EssFiniteType K F := by
  classical
  have := hfin
  let K₀ := IntermediateField.adjoin K ({x} : Set F)
  have : Module.Free K₀ F := Module.Free.of_divisionRing _ _
  let b := Module.finBasis K₀ F
  rw [← IntermediateField.fg_top_iff, IntermediateField.fg_def]
  refine ⟨insert x (Set.range b), (Set.finite_range b).insert x, ?_⟩
  refine le_antisymm le_top ?_
  intro y _
  have hy := b.sum_repr y
  rw [← hy]
  refine sum_mem fun j _ => ?_
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
  refine mul_mem ?_ (IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩))
  exact IntermediateField.adjoin.mono K _ _ (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    (b.repr y j).2

namespace JHPort

open scoped MatrixGroups

open AlgebraicCurve ModularCurve
open scoped MatrixGroups

theorem finiteIndex_GammaH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    (CohCarrier.GammaH M H).FiniteIndex :=
  Subgroup.finiteIndex_of_le (CohCarrier.Gamma1_le_GammaH M H)

theorem exists_transcendental_finiteDimensional_xHFunctionFieldBar (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) :
    ∃ x : xHFunctionFieldBar M H, Transcendental (AlgebraicClosure ℚ) x ∧
      FiniteDimensional
        (IntermediateField.adjoin (AlgebraicClosure ℚ) ({x} : Set (xHFunctionFieldBar M H)))
        (xHFunctionFieldBar M H) := by
  have := finiteIndex_GammaH M H
  exact ModularCurve.JOneES.exists_transcendental_finiteDimensional_laurentBaseChange
    (AlgebraicClosure ℚ) (CohCarrier.GammaH M H) (CohCarrier.translation_mem_GammaH M H)


theorem isCurveOver_xHFunctionFieldBar (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    IsCurveOver (AlgebraicClosure ℚ) (xHFunctionFieldBar M H) := by
  obtain ⟨x, hx, hfin⟩ := exists_transcendental_finiteDimensional_xHFunctionFieldBar M H
  exact AlgebraicCurve.isCurveOver_of_transcendental_of_perfectField hx hfin

theorem hasCanonicalDivisor_xHFunctionFieldBar (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    HasCanonicalDivisor (K := AlgebraicClosure ℚ) (F := xHFunctionFieldBar M H) := by
  obtain ⟨x, hx, hfin⟩ := exists_transcendental_finiteDimensional_xHFunctionFieldBar M H
  have := isCurveOver_xHFunctionFieldBar M H
  have : Algebra.EssFiniteType (AlgebraicClosure ℚ) (xHFunctionFieldBar M H) :=
    essFiniteType_of_presentation hfin
  have : PerfectField (AlgebraicClosure ℚ) := PerfectField.ofCharZero
  exact AlgebraicCurve.hasCanonicalDivisor_of_isCurveOver

theorem card_torsionBy_jH (M p : ℕ) [NeZero M] [Fact p.Prime] (H : Subgroup (ZMod M)ˣ) (n : ℕ) :
    Nat.card (Submodule.torsionBy ℤ (ModularCurve.JH M H) ((p ^ n : ℕ) : ℤ)) =
      (p ^ n) ^ (2 * @AlgebraicCurve.genus (AlgebraicClosure ℚ) (ModularCurve.xHFunctionFieldBar M H)
        _ _ _ (hasCanonicalDivisor_xHFunctionFieldBar M H)) := by
  have := isCurveOver_xHFunctionFieldBar M H
  have := hasCanonicalDivisor_xHFunctionFieldBar M H
  have hAJ := AlgebraicCurve.Pic0.abelJacobiCard_genus (AlgebraicClosure ℚ)
    (ModularCurve.xHFunctionFieldBar M H)
    (exists_transcendental_finiteDimensional_xHFunctionFieldBar M H) p
  have h := hAJ n
  have e : Nat.card (Submodule.torsionBy ℤ (ModularCurve.JH M H) ((p ^ n : ℕ) : ℤ)) =
      Nat.card (AlgebraicCurve.Pic0.torsion (AlgebraicClosure ℚ)
        (ModularCurve.xHFunctionFieldBar M H) (p ^ n)) := rfl
  rw [e, h, mul_comm (2 * _) n, pow_mul]
end JHPort

namespace JOnePort

open scoped MatrixGroups

open AlgebraicCurve ModularCurve

open AlgebraicCurve ModularCurve
open scoped MatrixGroups

theorem T_mem_Gamma1 (M : ℕ) : ModularGroup.T ∈ CongruenceSubgroup.Gamma1 M := by
  rw [CongruenceSubgroup.Gamma1_mem]; simp [ModularGroup.T]

theorem exists_transcendental_finiteDimensional_x1FunctionFieldBar (M : ℕ) [NeZero M] :
    ∃ x : x1FunctionFieldBar M, Transcendental (AlgebraicClosure ℚ) x ∧
      FiniteDimensional (IntermediateField.adjoin (AlgebraicClosure ℚ) ({x} : Set (x1FunctionFieldBar M)))
        (x1FunctionFieldBar M) :=
  ModularCurve.JOneES.exists_transcendental_finiteDimensional_laurentBaseChange (AlgebraicClosure ℚ)
    (CongruenceSubgroup.Gamma1 M) (T_mem_Gamma1 M)


theorem isCurveOver_x1FunctionFieldBar (M : ℕ) [NeZero M] :
    IsCurveOver (AlgebraicClosure ℚ) (x1FunctionFieldBar M) := by
  obtain ⟨x, hx, hfin⟩ := exists_transcendental_finiteDimensional_x1FunctionFieldBar M
  exact AlgebraicCurve.isCurveOver_of_transcendental_of_perfectField hx hfin

theorem hasCanonicalDivisor_x1FunctionFieldBar (M : ℕ) [NeZero M] :
    HasCanonicalDivisor (K := AlgebraicClosure ℚ) (F := x1FunctionFieldBar M) := by
  obtain ⟨x, hx, hfin⟩ := exists_transcendental_finiteDimensional_x1FunctionFieldBar M
  have := isCurveOver_x1FunctionFieldBar M
  have : Algebra.EssFiniteType (AlgebraicClosure ℚ) (x1FunctionFieldBar M) := essFiniteType_of_presentation hfin
  have : PerfectField (AlgebraicClosure ℚ) := PerfectField.ofCharZero
  exact AlgebraicCurve.hasCanonicalDivisor_of_isCurveOver
end JOnePort

end TateModuleFinite

open TateModuleFinite

/-- The Tate module of `J_H(M)` is a finite free `ℤ_[p]`-module. -/
theorem moduleFinite_and_free_padicInt_tateModule_jH (M p : ℕ) [NeZero M] [Fact p.Prime]
    (H : Subgroup (ZMod M)ˣ) :
    Module.Finite ℤ_[p] (TateModule p (ModularCurve.JH M H)) ∧
      Module.Free ℤ_[p] (TateModule p (ModularCurve.JH M H)) :=
  TateModule.RankD.moduleFinite_and_free (JHPort.card_torsionBy_jH M p H)

/-- The Tate module of `J₁(M)` is a finite `ℤ_[p]`-module. -/
theorem moduleFinite_padicInt_tateModule_jOne (M p : ℕ) [NeZero M] [Fact p.Prime] :
    Module.Finite ℤ_[p] (TateModule p (ModularCurve.JOne M)) := by
  have := JOnePort.isCurveOver_x1FunctionFieldBar M
  have := JOnePort.hasCanonicalDivisor_x1FunctionFieldBar M
  have hAJ := AlgebraicCurve.Pic0.abelJacobiCard_genus (AlgebraicClosure ℚ)
    (ModularCurve.x1FunctionFieldBar M)
    (JOnePort.exists_transcendental_finiteDimensional_x1FunctionFieldBar M) p
  refine TateModule.RankD.moduleFinite
    (d := 2 * AlgebraicCurve.genus (AlgebraicClosure ℚ) (ModularCurve.x1FunctionFieldBar M))
    fun n => ?_
  have h := hAJ n
  have e : Nat.card (Submodule.torsionBy ℤ (ModularCurve.JOne M) ((p ^ n : ℕ) : ℤ)) =
      Nat.card (AlgebraicCurve.Pic0.torsion (AlgebraicClosure ℚ)
        (ModularCurve.x1FunctionFieldBar M) (p ^ n)) := rfl
  rw [e, h, mul_comm (2 * _) n, pow_mul]

end ModularCurve

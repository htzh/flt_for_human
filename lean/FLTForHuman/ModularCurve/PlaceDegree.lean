/-
spec-pin: Theorems/Thm_ModularCurve_inertiaDegAlong_eq_one_laurentBaseChange_qExpFunctionFieldC.lean
spec-pin: P2M/Sol/S_ModularCurve_inertiaDegAlong_eq_one_laurentBaseChange_qExpFunctionFieldC.lean
spec-pin: Theorems/Thm_ModularCurve_place_deg_eq_one_laurentBaseChange_qExpFunctionFieldC.lean
spec-pin: P2M/Sol/S_ModularCurve_place_deg_eq_one_laurentBaseChange_qExpFunctionFieldC.lean
-/
module

public import FLTForHuman.ModularCurve.Defs.Laurent
public import FLTForHuman.ModularCurve.X1.FunctionFieldConstExt
public import FLTForHuman.AlgebraicCurve.Genus.Index
public import FLTForHuman.AlgebraicCurve.Place.OrbitCardinality
public import FLTForHuman.ModularCurve.JqIntegralRatios
public import FLTForHuman.ModularCurve.X1.FunctionFieldFinrankIsAlgClosed

@[expose] public section

set_option autoImplicit false

open scoped MatrixGroups

theorem ModularCurve.place_deg_eq_one_laurentBaseChange_qExpFunctionFieldC
    (L : Type*) [Field L] [Algebra ℚ L] [IsAlgClosed L]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ)
    (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) (hF : F₀ = ModularCurve.qExpFunctionFieldC ℚ Γ)
    (W : AlgebraicCurve.Place L ↥(ModularCurve.laurentBaseChange L F₀)) :
    W.deg = 1 := by
  subst hF
  obtain ⟨htr, hfin⟩ :=
    ModularCurve.transcendental_and_finiteDimensional_adjoin_laurentBaseChange_qExpFunctionFieldC_of_coe_eq_jqModC
      L Γ hT ⟨jqModC L, ModularCurve.DegKDeuring.jqModC_mem_laurentBaseChange L Γ⟩ rfl
  have := hfin
  exact AlgebraicCurve.Place.deg_eq_one_of_isAlgClosed W
    (AlgebraicCurve.Place.deg_ne_zero_of_finiteDimensional_adjoin _ htr W)

namespace AlgebraicCurve
namespace InertiaOne

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

theorem inertiaDegAlong_eq_one_of_deg_target_eq_one (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (w : Place K F') (hw : w.deg = 1) : w.inertiaDegAlong φ hφ = 1 := by
  let := algebraAlong φ
  have := isScalarTower_along φ
  have := isIntegral_along φ hφ
  have h : (w.restrict F).deg * w.inertiaDeg F = 1 := hw ▸ w.deg_restrict_mul_inertiaDeg
  exact Nat.eq_one_of_mul_eq_one_left h

end AlgebraicCurve.InertiaOne

theorem ModularCurve.inertiaDegAlong_eq_one_laurentBaseChange_qExpFunctionFieldC
    {L : Type*} [Field L] [Algebra ℚ L] [IsAlgClosed L]
    {F : Type*} [Field F] [Algebra L F]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ)
    (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) (hF : F₀ = ModularCurve.qExpFunctionFieldC ℚ Γ)
    (φ : F →ₐ[L] ↥(ModularCurve.laurentBaseChange L F₀))
    (hφ : φ.toRingHom.IsIntegral)
    (W : AlgebraicCurve.Place L ↥(ModularCurve.laurentBaseChange L F₀)) :
    W.inertiaDegAlong φ hφ = 1 :=
  AlgebraicCurve.InertiaOne.inertiaDegAlong_eq_one_of_deg_target_eq_one φ hφ W
    (ModularCurve.place_deg_eq_one_laurentBaseChange_qExpFunctionFieldC L Γ hT F₀ hF W)

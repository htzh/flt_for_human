/-
# `ModularCurveBridgeData` instance from `PeriodLatticeComparison`

This file is the *only* place where the sealed analytic–period stack is tied to the
lightweight `ModularCurveBridgeInterface`.  It imports the heavy
`PeriodLatticeComparison`/`ModularAJBijection`/`PeriodDictionary` stack once, picks a
complex-place dictionary and a cell dissection, and fills every field of
`ModularCurveBridgeData`.

The rebuilt Hecke layer should import the interface (zero Hecke imports) and not this
file, so iterating on Hecke operators stays fast.
-/
import FLTForHuman.ModularCurve.ModularCurveBridgeInterface
import FLTForHuman.ModularCurve.Period.ModularAJBijection
import FLTForHuman.ModularCurve.Period.PeriodDictionary
import FLTForHuman.ModularCurve.Period.PeriodLatticeComparison
import FLTForHuman.ModularCurve.ComplexPlaceDictionaryAction
import FLTForHuman.AlgebraicCurve.CellDissection.Assembly

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicCurve
open scoped Manifold ContDiff Topology MatrixGroups ModularForm

namespace ModularCurve

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

/-- The bridge data, instantiated from `PeriodLatticeComparison` and
`CellHermitianPairing`. -/
noncomputable def modularCurveBridgeData : ModularCurveBridgeData M H := by
  classical
  let Γ : Subgroup SL(2, ℤ) := CohCarrier.GammaH M H
  have hT : ModularGroup.T ∈ Γ := CohCarrier.translation_mem_GammaH M H
  have hD : Nonempty (ComplexPlaceDictionaryOf Γ (xHFunctionField M H)) :=
    ModularCurve.exists_complexPlaceDictionaryOf Γ hT (xHFunctionField M H) rfl
  let D : ComplexPlaceDictionaryOf Γ (xHFunctionField M H) := Classical.choice hD
  have hfg : ∃ x : XH M H, Transcendental ℂ x ∧
      FiniteDimensional
        (IntermediateField.adjoin ℂ ({x} : Set (XH M H))) (XH M H) :=
    IsFunctionField.exists_transcendental (K := ℂ) (F := XH M H)
  let hF := AlgebraicCurve.chartsRead (XH M H)
  let P₀ : Place ℂ (XH M H) :=
    Classical.choice (inferInstance : Nonempty (Place ℂ (XH M H)))
  let 𝒟 : CellDissection (XH M H) :=
    Classical.choose
      (AlgebraicCurve.exists_cellDissection (XH M H) hfg hF P₀ ∅)
  have hAJ := ModularCurve.ModularUniformization.exists_abelJacobi_bijective_mapDomain M H D
  let v : Pic0 ℂ (XH M H) →+ (Module.Dual ℂ (SH M H) ⧸ ΛH M H) :=
    Classical.choose hAJ
  have hv : Function.Bijective v := (Classical.choose_spec hAJ).1
  let E : SH M H ≃ₗ[ℂ] FirstKind (XH M H) := PeriodDictionary.periodNormalizedEquiv M H
  refine
    { diffEquiv := E
      diffQExp_diffEquiv := ?_
      diffQExp_injective := ?_
      hermitianPair := fun θ₁ θ₂ => RiemannSurface.cellPair 𝒟 θ₁ θ₂
      hermitianPair_add_left := ?_
      hermitianPair_smul_left := ?_
      hermitianPair_conj_symm := ?_
      hermitianPair_self_nonneg := ?_
      hermitianPair_eq_zero_of_self_eq_zero := ?_
      ajEquiv := AddEquiv.ofBijective v hv
      latticeEq := ?_
      sturmVanishing := ?_
      riemannRoch := ?_ }
  · intro f
    have hE : (E f : Ω[XH M H⁄ℂ]) =
        PeriodDictionary.periodNormalization •
          (CuspFormFirstKind.cuspFormFirstKindEquiv M H f : Ω[XH M H⁄ℂ]) := by
      change (PeriodDictionary.periodNormalizedEquiv M H f : Ω[XH M H⁄ℂ]) =
        PeriodDictionary.periodNormalization •
          (CuspFormFirstKind.cuspFormFirstKindEquiv M H f : Ω[XH M H⁄ℂ])
      exact congrArg
        (fun x : FirstKind (XH M H) => (x : Ω[XH M H⁄ℂ]))
        (PeriodDictionary.periodNormalizedEquiv_apply M H f)
    rw [hE]
    rw [← IsScalarTower.algebraMap_smul (R := ℂ)
      (A := laurentBaseChange ℂ (xHFunctionField M H))
      PeriodDictionary.periodNormalization
      (CuspFormFirstKind.cuspFormFirstKindEquiv M H f : Ω[XH M H⁄ℂ])]
    rw [ModularCurve.diffQExp_smul (laurentBaseChange ℂ (xHFunctionField M H))
      (algebraMap ℂ (laurentBaseChange ℂ (xHFunctionField M H))
        PeriodDictionary.periodNormalization)
      (CuspFormFirstKind.cuspFormFirstKindEquiv M H f : Ω[XH M H⁄ℂ])]
    rw [CuspFormFirstKind.cuspFormFirstKindEquiv_diffQExp M H f]
    change ((algebraMap ℂ (laurentBaseChange ℂ (xHFunctionField M H))
        PeriodDictionary.periodNormalization :
          XH M H) : LaurentSeries ℂ) *
        HahnSeries.ofPowerSeries ℤ ℂ
          (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)) =
      PeriodDictionary.periodNormalization •
        HahnSeries.ofPowerSeries ℤ ℂ
          (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ))
    rw [IntermediateField.coe_algebraMap_apply]
    rw [algebraMap_laurentSeries_eq_single, ← HahnSeries.C_apply,
      HahnSeries.C_mul_eq_smul]
  · exact CuspFormFirstKind.diffQExp_FX_injective M H
  · intro θ₁ θ₁' θ₂
    exact RiemannSurface.cellPair_add_left hfg hF 𝒟 θ₁ θ₁' θ₂
  · intro c θ₁ θ₂
    exact RiemannSurface.cellPair_smul_left hfg hF 𝒟 c θ₁ θ₂
  · intro θ₁ θ₂
    exact RiemannSurface.cellPair_conj_symm 𝒟 θ₁ θ₂
  · intro θ
    exact RiemannSurface.cellPair_self_nonneg 𝒟 θ
  · intro θ hzero
    exact RiemannSurface.eq_zero_of_cellPair_self_eq_zero hfg hF 𝒟 θ hzero
  · simpa [E] using
      (PeriodLatticeComparison.periodNormalizedEquiv_map_periodLattice_eq (M := M) (H := H) D)
  · exact RiemannSurface.LineBundle.sturm_vanishing
  · exact RiemannSurface.LineBundle.riemannRoch_ofDivisor

end ModularCurve

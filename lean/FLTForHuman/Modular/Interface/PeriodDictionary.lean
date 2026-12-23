/-
# Public period dictionary on `X_H(M)`

The concrete, unconditional period-normalized dictionary
`periodNormalizedEquiv : S₂(Γ_H) ≃ₗ[ℂ] FirstKind (X_H(M))`, its `q`-expansion
formula, the period-lattice identification `Φ^*(periodLattice X_H) = Λ_H`, and the
Abel–Jacobi additive equivalence.

All names are public and require no bridge parameter.
-/
import FLTForHuman.ModularCurve.Period.PeriodDictionary
import FLTForHuman.ModularCurve.Period.PeriodLatticeComparison
import FLTForHuman.ModularCurve.Period.ModularAJBijection
import FLTForHuman.ModularCurve.Period.CuspFormFirstKind
import FLTForHuman.ModularCurve.ComplexPlaceDictionaryAction
import FLTForHuman.ModularCurve.Defs.QAdicPlace
import FLTForHuman.ModularCurve.Analytic.CuspBookkeeping
import FLTForHuman.ModularCurve.Degree.LaurentGlue
import FLTForHuman.Modular.Algebra.QExpCalculus
import FLTForHuman.Modular.Algebra.GammaH

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicCurve
open Complex
open scoped Manifold ContDiff Topology ComplexConjugate MatrixGroups ModularForm

namespace ModularCurve

/-- Canonical high-priority `Algebra K ↥A` instance (see
`Modular/Analysis/DiamondHelpers.lean`); needed for the moved `laurentBaseChange`
proofs. -/
private instance (priority := 10000) algebra_canon {K L : Type*} [Field K] [Field L]
    [Algebra K L] (A : IntermediateField K L) : Algebra K ↥A :=
  @SubalgebraClass.toAlgebra (IntermediateField K L) K L _ _ _ _ _ _ A

/-- The matching canonical `Semiring ↥A` instance for `algebra_canon`. -/
private instance (priority := 10000) semiring_canon {K L : Type*} [Field K] [Field L]
    [Algebra K L] (A : IntermediateField K L) : Semiring ↥A :=
  @CommSemiring.toSemiring ↥A
    (@SubsemiringClass.toCommSemiring (IntermediateField K L) A L _ _ _)

/-- The period-normalized differential dictionary
`S₂(Γ_H(M)) ≃ₗ[ℂ] FirstKind (X_H(M))`. -/
noncomputable def periodNormalizedEquiv (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) :
    SH M H ≃ₗ[ℂ] FirstKind (XH M H) :=
  PeriodDictionary.periodNormalizedEquiv M H

@[simp] theorem periodNormalizedEquiv_apply (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (f : SH M H) :
    periodNormalizedEquiv M H f =
      PeriodDictionary.periodNormalization •
        (CuspFormFirstKind.cuspFormFirstKindEquiv M H f) :=
  PeriodDictionary.periodNormalizedEquiv_apply M H f

/-- `diffQExp` of the period-normalized differential is the period-normalized
`q`-expansion of the cusp form. -/
theorem diffQExp_periodNormalizedEquiv (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (f : SH M H) :
    diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
        ((periodNormalizedEquiv M H f : FirstKind (XH M H)) :
          Ω[XH M H⁄ℂ]) =
      (2 * ↑Real.pi * Complex.I)⁻¹ •
        HahnSeries.ofPowerSeries ℤ ℂ
          (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)) := by
  let E : SH M H ≃ₗ[ℂ] FirstKind (XH M H) := periodNormalizedEquiv M H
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

/-- Coefficient form of `diffQExp_periodNormalizedEquiv`. -/
theorem coeff_diffQExp_periodNormalizedEquiv (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (f : SH M H) (n : ℤ) :
    (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
      ((periodNormalizedEquiv M H f : FirstKind (XH M H)) :
        Ω[XH M H⁄ℂ])).coeff n =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (if 0 ≤ n then
          ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) n.toNat else 0) := by
  rw [diffQExp_periodNormalizedEquiv]
  rw [HahnSeries.coeff_smul, smul_eq_mul]
  congr 1
  by_cases hn : 0 ≤ n
  · rw [ite_eq_left hn]
    have hcast : n = ((n.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hn).symm
    rw [hcast, HahnSeries.ofPowerSeries_apply_coeff]
    rfl
  · rw [ite_eq_right hn]
    have hneg : n < 0 := lt_of_not_ge hn
    exact ModularCurve.coe_powerSeries_coeff_of_neg
      (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)) hneg

/-- The curve period lattice and the modular period lattice agree under
`periodNormalizedEquiv`. -/
theorem periodLattice_eq (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    Submodule.map
      ((periodNormalizedEquiv M H).dualMap.toLinearMap.restrictScalars ℤ)
      (AlgebraicCurve.periodLattice (XH M H)) = ΛH M H := by
  classical
  let Γ : Subgroup SL(2, ℤ) := CohCarrier.GammaH M H
  have hT : ModularGroup.T ∈ Γ := CohCarrier.translation_mem_GammaH M H
  have hD : Nonempty (ComplexPlaceDictionaryOf Γ (xHFunctionField M H)) :=
    ModularCurve.exists_complexPlaceDictionaryOf Γ hT (xHFunctionField M H) rfl
  let D : ComplexPlaceDictionaryOf Γ (xHFunctionField M H) := Classical.choice hD
  simpa [periodNormalizedEquiv] using
    (PeriodLatticeComparison.periodNormalizedEquiv_map_periodLattice_eq
      (M := M) (H := H) D)

/-- The modular Abel–Jacobi additive equivalence
`Pic⁰(X_H(M)) ≃ Dual(S₂(Γ_H)) ⧸ Λ_H`. -/
noncomputable def ajEquiv (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    Pic0 ℂ (XH M H) ≃+ (Module.Dual ℂ (SH M H) ⧸ ΛH M H) := by
  classical
  let Γ : Subgroup SL(2, ℤ) := CohCarrier.GammaH M H
  have hT : ModularGroup.T ∈ Γ := CohCarrier.translation_mem_GammaH M H
  have hD : Nonempty (ComplexPlaceDictionaryOf Γ (xHFunctionField M H)) :=
    ModularCurve.exists_complexPlaceDictionaryOf Γ hT (xHFunctionField M H) rfl
  let D : ComplexPlaceDictionaryOf Γ (xHFunctionField M H) := Classical.choice hD
  have hAJ := ModularCurve.ModularUniformization.exists_abelJacobi_bijective_mapDomain M H D
  let v : Pic0 ℂ (XH M H) →+ (Module.Dual ℂ (SH M H) ⧸ ΛH M H) :=
    Classical.choose hAJ
  have hv : Function.Bijective v := (Classical.choose_spec hAJ).1
  exact AddEquiv.ofBijective v hv

end ModularCurve

end

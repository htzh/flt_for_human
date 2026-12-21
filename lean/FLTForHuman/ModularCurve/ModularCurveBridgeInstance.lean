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
import FLTForHuman.ModularForms.Defs.GammaHHecke

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicCurve
open scoped Manifold ContDiff Topology MatrixGroups ModularForm

namespace ModularCurve

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

private theorem diffQExp_ne_zero_of_ne {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    {ξ : Ω[XH M H⁄ℂ]} (hξ : ξ ≠ 0) :
    diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) ξ ≠ 0 := by
  classical
  obtain ⟨t, htr, hfin⟩ := ModularCurve.exists_transcendental_xH M H
  have hD : KaehlerDifferential.D ℂ (XH M H) t ≠ 0 :=
    AlgebraicCurve.D_ne_zero_of_transcendental ℂ (XH M H) ⟨t, htr, hfin⟩ htr
  have hrank : Module.finrank (XH M H) Ω[XH M H⁄ℂ] = 1 :=
    IsCurveOver.finrank_kaehler (K := ℂ) (F := XH M H)
  obtain ⟨f, hf⟩ :=
    (finrank_eq_one_iff_of_nonzero' (KaehlerDifferential.D ℂ (XH M H) t) hD).mp hrank ξ
  have hf0 : f ≠ 0 := by
    intro hf0
    apply hξ
    rw [← hf, hf0, zero_smul]
  have hqEuler_ne : qEuler ℂ (t : LaurentSeries ℂ) ≠ 0 := by
    intro hq0
    have hsupp : ∀ n : ℤ, n ≠ 0 → (t : LaurentSeries ℂ).coeff n = 0 := by
      intro n hn
      have hc := congrArg (fun y : LaurentSeries ℂ => y.coeff n) hq0
      simp only [qEuler_coeff, HahnSeries.coeff_zero] at hc
      exact (mul_eq_zero.mp hc).resolve_left (by exact_mod_cast hn)
    have htconst : (t : LaurentSeries ℂ) =
        algebraMap ℂ (LaurentSeries ℂ) ((t : LaurentSeries ℂ).coeff 0) := by
      rw [algebraMap_laurentSeries_eq_single]
      ext n
      by_cases hn : n = 0
      · subst hn
        simp
      · rw [hsupp n hn, HahnSeries.coeff_single_of_ne hn]
    have ht_eq : t = algebraMap ℂ (XH M H) ((t : LaurentSeries ℂ).coeff 0) := by
      apply Subtype.ext
      rw [IntermediateField.coe_algebraMap_apply]
      exact htconst
    apply htr
    rw [ht_eq]
    exact isAlgebraic_algebraMap _
  intro hzero
  rw [← hf, diffQExp_smul_D] at hzero
  have hfbar : (f : LaurentSeries ℂ) ≠ 0 := fun hfbar => hf0 (Subtype.ext hfbar)
  exact (mul_ne_zero hfbar hqEuler_ne) hzero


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
      ordDifferential_cuspInfty_of_diffQExp_eq_zero := ?_
      diamondOp := fun d => CuspForm.diamondLinH 2 d
      diamondOp_qExpansion := ?_
      hermitianPair := fun θ₁ θ₂ => RiemannSurface.cellPair 𝒟 θ₁ θ₂
      hermitianPair_add_left := ?_
      hermitianPair_smul_left := ?_
      hermitianPair_conj_symm := ?_
      hermitianPair_self_nonneg := ?_
      hermitianPair_eq_zero_of_self_eq_zero := ?_
      ajEquiv := AddEquiv.ofBijective v hv
      latticeEq := ?_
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
  · intro ξ hξ hzero
    exact absurd hzero (diffQExp_ne_zero_of_ne hξ)
  · intro d f
    change UpperHalfPlane.qExpansion 1
        (⇑(CuspForm.diamondLinH 2 d f) : UpperHalfPlane → ℂ) =
      UpperHalfPlane.qExpansion 1
        ((⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
          ((Matrix.SpecialLinearGroup.mapGL ℝ
            (CohCarrier.gammaLift M d : SL(2, ℤ)) : GL (Fin 2) ℝ)))
    rw [CuspForm.coe_diamondLinH_apply 2 (CuspForm.stableD M H 2) d f]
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
  · exact RiemannSurface.LineBundle.riemannRoch_ofDivisor

end ModularCurve

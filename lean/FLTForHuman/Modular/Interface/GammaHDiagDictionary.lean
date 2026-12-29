/-
# The diagonal pullback in the `Γ_H(M q, ker)` period dictionary

This module identifies the period dictionary on `XH (M * q) (diagKernel M q)` with
the pullback along the diagonal map `q ↦ q ^ q` from `X₁(M) = XH M ⊥`.  The map is
`heckeBetaHBar ℂ M ⊥ q` transported across `xHTopEquivXH`.
-/
module

public import FLTForHuman.Modular.Interface.GammaHDiagKernel
public import FLTForHuman.Modular.Interface.CellPairing
public import FLTForHuman.ModularCurve.XH.HeckeInputs
public import FLTForHuman.ModularForms.HeckeQCoeff
public import FLTForHuman.Modular.Series.QExpCalculus

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

noncomputable section

open AlgebraicCurve
open Matrix CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane ModularForm
open scoped MatrixGroups ModularForm Pointwise ConjAct
open ConjAct

namespace ModularCurve.FullLevel

private noncomputable def cuspToForm {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (f : CuspForm Γ k) : ModularForm Γ k :=
  ModularFormClass.modularForm f

@[simp] private theorem coe_cuspToForm {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (f : CuspForm Γ k) : (⇑(cuspToForm f) : ℍ → ℂ) = ⇑f := rfl

/-- The identification of `XHTop` with `XH (M q) (diagKernel M q)` is the identity on
the underlying Laurent series. -/
theorem coe_xHTopEquivXH (M q : ℕ) [NeZero M] [NeZero q]
    (x : XHTop M ⊥ (M * q)) :
    ((xHTopEquivXH M q x : XH (M * q) (diagKernel M q)) : LaurentSeries ℂ) =
      (x : LaurentSeries ℂ) := by
  change ((IntermediateField.equivOfEq (xHTopLBC_bot_mul_eq_diagKernel M q) x :
      XH (M * q) (diagKernel M q)) : LaurentSeries ℂ) = _
  rw [IntermediateField.equivOfEq_apply]

/-- The diagonal degeneracy map `X₁(M) → X_H(M q, ker)`, i.e. `β_q` followed by
the identification of the top field with `XH (M q) (diagKernel M q)`, together with
its period-dictionary compatibility and the weight-two diagonal norm scaling factor
`q` for prime `q ∣ M`. -/
noncomputable def diagPullback (M q : ℕ) [NeZero M] [NeZero q] :
    XH M ⊥ →ₐ[ℂ] XH (M * q) (diagKernel M q) :=
  (xHTopEquivXH M q).toAlgHom.comp (ModularCurve.heckeBetaHBar ℂ M ⊥ q)

/-- The `q`-expansion formula of `diagPullback`. -/
theorem coe_diagPullback (M q : ℕ) [NeZero M] [NeZero q] (x : XH M ⊥) :
    (diagPullback M q x : LaurentSeries ℂ) =
      ModularCurve.qExpand ℂ q (x : LaurentSeries ℂ) := by
  have hβ : ModularCurve.HeckeBetaHDefined M ⊥ q :=
    ModularCurve.HeckeInputsHAll.heckeBetaHDefined
  change (((xHTopEquivXH M q) (ModularCurve.heckeBetaHBar ℂ M ⊥ q x) :
      XH (M * q) (diagKernel M q)) : LaurentSeries ℂ) = _
  rw [coe_xHTopEquivXH, ModularCurve.coe_heckeBetaHBar (L := ℂ) M ⊥ q hβ x]

noncomputable def cuspGamma1OfBotForm (M : ℕ) [NeZero M] (F : SH M ⊥) :
    CuspForm (CongruenceSubgroup.Gamma1 M) 2 :=
  ModularCurve.OmegaGammaHCharZeroProof.restrictCusp
    (by
      have hle : ((CongruenceSubgroup.Gamma1 M : Subgroup SL(2, ℤ)) :
          Subgroup (GL (Fin 2) ℝ)) ≤
          ((CohCarrier.GammaH M ⊥ : Subgroup SL(2, ℤ)) :
            Subgroup (GL (Fin 2) ℝ)) := by
        rw [CohCarrier.GammaH_bot]
      exact hle) F

private theorem coe_cuspGamma1OfBot (M : ℕ) [NeZero M] (F : SH M ⊥) :
    (⇑(cuspGamma1OfBotForm M F) : ℍ → ℂ) = ⇑F := rfl

private theorem qL_cuspToForm_congr {M : ℕ} [NeZero M]
    {F G : CuspForm (CohCarrier.GammaH M ⊥) 2}
    (h : (⇑F : ℍ → ℂ) = ⇑G) :
    RatioFieldOfGroup.qL (Γ := CohCarrier.GammaH M ⊥) (cuspToForm F) =
      RatioFieldOfGroup.qL (Γ := CohCarrier.GammaH M ⊥) (cuspToForm G) := by
  simp only [RatioFieldOfGroup.qL, coe_cuspToForm, h]

/-- The `q`-expansion of the diagonal slash `F ∣[2] diag(q)` on `Γ_H(M q, ker)`. -/
private theorem qL_diagSlashCusp (M q : ℕ) [NeZero M] [NeZero q]
    (F : CuspForm (CongruenceSubgroup.Gamma1 M) 2) :
    RatioFieldOfGroup.qL (Γ := CohCarrier.GammaH (M * q) (diagKernel M q))
        (cuspToForm (diagSlashCusp M q F)) =
      HahnSeries.C (q : ℂ) * ModularCurve.qExpand ℂ q
        (RatioFieldOfGroup.qL (Γ := CongruenceSubgroup.Gamma1 M) (cuspToForm F)) := by
  have hΓ : (1 : ℝ) ∈
      ((CongruenceSubgroup.Gamma1 M : Subgroup SL(2, ℤ)) :
        Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma1]
    exact AddSubgroup.mem_zmultiples 1
  have hHas : HasQCoeff (⇑F : ℍ → ℂ) :=
    hasQCoeff_of_hasSum (ModularFormClass.hasSum_qCoeff F hΓ)
  have hHasComp : HasQCoeff (fun τ : ℍ => (⇑F : ℍ → ℂ)
      (ModularForm.heckeDiagMatrix q • τ)) :=
    hasSum_qCoeff_comp_heckeDiagMatrix_smul (NeZero.ne q) hHas
  have hanComp : AnalyticAt ℂ
      (cuspFunction 1 (fun τ : ℍ => (⇑F : ℍ → ℂ)
        (ModularForm.heckeDiagMatrix q • τ))) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero_of_hasSum_qCoeff hHasComp
  rw [RatioFieldOfGroup.qL, coe_cuspToForm, coe_diagSlashCusp]
  have hfunc : ((⇑F : ℍ → ℂ) ∣[(2 : ℤ)] ModularForm.heckeDiagMatrix q) =
      (q : ℂ) • (fun τ : ℍ => (⇑F : ℍ → ℂ)
        (ModularForm.heckeDiagMatrix q • τ)) := by
    funext τ
    rw [ModularForm.slash_heckeDiagMatrix_apply 2 (NeZero.ne q)]
    simp
  rw [hfunc, UpperHalfPlane.qExpansion_smul hanComp]
  rw [PowerSeries.smul_eq_C_mul, map_mul, HahnSeries.ofPowerSeries_C]
  rw [show ((UpperHalfPlane.qExpansion 1 (fun τ : ℍ => (⇑F : ℍ → ℂ)
        (ModularForm.heckeDiagMatrix q • τ)) : PowerSeries ℂ) : LaurentSeries ℂ) =
      ModularCurve.qExpand ℂ q
        ((UpperHalfPlane.qExpansion 1 (⇑F : ℍ → ℂ) : PowerSeries ℂ) :
          LaurentSeries ℂ) from
    UpperHalfPlane.qExpansion_heckeDiagMatrix_smul_eq_qExpand hHas q]
  rfl

/-- **The diagonal dictionary compatibility**: under `periodNormalizedEquiv`, the
diagonal slash `F ∣[2] diag(q)` corresponds to pull-back along `diagPullback`. -/
theorem diffEquiv_diagSlashCusp (M q : ℕ) [NeZero M] [NeZero q]
    (F : SH M ⊥) :
    (ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
        (diagSlashCusp M q (cuspGamma1OfBotForm M F)) :
        Ω[XH (M * q) (diagKernel M q)⁄ℂ]) =
      Differential.pullbackAlong (diagPullback M q)
        (ModularCurve.periodNormalizedEquiv M ⊥ F : Ω[XH M ⊥⁄ℂ]) := by
  have hFcoe : (⇑(cuspGamma1OfBotForm M F) : ℍ → ℂ) = ⇑F :=
    coe_cuspGamma1OfBot M F
  have hFqL : RatioFieldOfGroup.qL (Γ := CongruenceSubgroup.Gamma1 M)
      (cuspToForm (cuspGamma1OfBotForm M F)) =
      RatioFieldOfGroup.qL (Γ := CohCarrier.GammaH M ⊥) (cuspToForm F) := by
    simp only [RatioFieldOfGroup.qL, coe_cuspToForm, hFcoe]
  have hqL : RatioFieldOfGroup.qL (Γ := CohCarrier.GammaH (M * q) (diagKernel M q))
      (cuspToForm (diagSlashCusp M q (cuspGamma1OfBotForm M F))) =
      HahnSeries.C (q : ℂ) * ModularCurve.qExpand ℂ q
        (RatioFieldOfGroup.qL (Γ := CohCarrier.GammaH M ⊥) (cuspToForm F)) := by
    rw [qL_diagSlashCusp M q (cuspGamma1OfBotForm M F), hFqL]
  let E₁ := ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M ⊥)
  let E₂ := ModularCurve.laurentBaseChange ℂ
    (ModularCurve.xHFunctionField (M * q) (diagKernel M q))
  let θ : Ω[XH M ⊥⁄ℂ] :=
    (ModularCurve.periodNormalizedEquiv M ⊥ F : Ω[XH M ⊥⁄ℂ])
  have hdiff := ModularCurve.diffQExp_pullbackAlong
    (L := ℂ) E₁ E₂ (diagPullback M q) (ModularCurve.qExpand ℂ q) (q : ℂ)
    (fun x => coe_diagPullback M q x)
    (fun y => ModularCurve.qEuler_qExpand q y) θ
  have hθ : ModularCurve.diffQExp E₁ θ =
      HahnSeries.C PeriodDictionary.periodNormalization *
        RatioFieldOfGroup.qL (Γ := CohCarrier.GammaH M ⊥) (cuspToForm F) := by
    change ModularCurve.diffQExp (ModularCurve.laurentBaseChange ℂ
      (ModularCurve.xHFunctionField M ⊥))
      ((ModularCurve.periodNormalizedEquiv M ⊥ F : FirstKind (XH M ⊥)) :
        Ω[XH M ⊥⁄ℂ]) = _
    rw [ModularCurve.diffQExp_periodNormalizedEquiv]
    rw [← HahnSeries.C_mul_eq_smul]
    rfl
  have hLHS : ModularCurve.diffQExp E₂
      ((ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
        (diagSlashCusp M q (cuspGamma1OfBotForm M F)) :
          FirstKind (XH (M * q) (diagKernel M q))) :
            Ω[XH (M * q) (diagKernel M q)⁄ℂ]) =
      HahnSeries.C PeriodDictionary.periodNormalization *
        RatioFieldOfGroup.qL (Γ := CohCarrier.GammaH (M * q) (diagKernel M q))
          (cuspToForm (diagSlashCusp M q (cuspGamma1OfBotForm M F))) := by
    rw [ModularCurve.diffQExp_periodNormalizedEquiv]
    rw [← HahnSeries.C_mul_eq_smul]
    rfl
  have hRHS : ModularCurve.diffQExp E₂
      (Differential.pullbackAlong (diagPullback M q) θ) =
      HahnSeries.C PeriodDictionary.periodNormalization *
        RatioFieldOfGroup.qL (Γ := CohCarrier.GammaH (M * q) (diagKernel M q))
          (cuspToForm (diagSlashCusp M q (cuspGamma1OfBotForm M F))) := by
    rw [hdiff]
    change HahnSeries.C (q : ℂ) * ModularCurve.qExpand ℂ q
        (ModularCurve.diffQExp E₁ θ) = _
    rw [hθ, map_mul, ModularCurve.qExpand_C]
    rw [← mul_assoc, mul_comm (HahnSeries.C (q : ℂ))
      (HahnSeries.C PeriodDictionary.periodNormalization), mul_assoc]
    rw [← hqL]
  apply CuspFormFirstKind.diffQExp_FX_injective (M * q) (diagKernel M q)
  exact hLHS.trans hRHS.symm


/-- Weight-two diagonal norm scaling: the diagonal slash scales the cell pairing by
`q` for prime `q ∣ M`. -/
theorem xhHermitianPair_diagSlashCusp (M q : ℕ) [NeZero M] [NeZero q]
    [Fact q.Prime] (hqM : q ∣ M) (F G : SH M ⊥) :
    xhHermitianPair (M * q) (diagKernel M q)
      (ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
        (diagSlashCusp M q (cuspGamma1OfBotForm M F)))
      (ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
        (diagSlashCusp M q (cuspGamma1OfBotForm M G))) =
    (q : ℂ) * xhHermitianPair M ⊥
      (ModularCurve.periodNormalizedEquiv M ⊥ F)
      (ModularCurve.periodNormalizedEquiv M ⊥ G) := by
  have hfinβ : AlgebraicCurve.FiniteAlong ℂ (ModularCurve.heckeBetaHBar ℂ M ⊥ q) :=
    ModularCurve.HeckeInputsHAll.finiteAlong_of_hom ℂ M ⊥ q _
  have hfin_e : AlgebraicCurve.FiniteAlong ℂ (xHTopEquivXH M q).toAlgHom :=
    AlgebraicCurve.finiteAlong_of_surjective (xHTopEquivXH M q).toAlgHom
      (xHTopEquivXH M q).surjective
  have hfin_diag : AlgebraicCurve.FiniteAlong ℂ (diagPullback M q) := by
    change AlgebraicCurve.FiniteAlong ℂ
      ((xHTopEquivXH M q).toAlgHom.comp (ModularCurve.heckeBetaHBar ℂ M ⊥ q))
    exact AlgebraicCurve.finiteAlong_comp _ _ hfinβ hfin_e
  have hint_diag : (diagPullback M q).toRingHom.IsIntegral :=
    ModularCurve.HeckeInputsHAll.isIntegral_of_finiteAlong _ hfin_diag
  haveI : CharZero (XH M ⊥) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (XH M ⊥)).injective
  have hsep_diag : AlgebraicCurve.SeparableAlong ℂ (diagPullback M q) :=
    AlgebraicCurve.separableAlong_of_charZero _ hint_diag
  have hdeg_e : AlgebraicCurve.finrankAlong ℂ
      (xHTopEquivXH M q).toAlgHom = 1 :=
    finrankAlong_algEquiv_eq_one_of_equiv (xHTopEquivXH M q)
  have hdegβ : AlgebraicCurve.finrankAlong ℂ
      (ModularCurve.heckeBetaHBar ℂ M ⊥ q) = q := by
    rw [ModularCurve.finrankAlong_heckeBetaHBar ℂ M ⊥ q]
    simp [hqM]
  have hdeg : AlgebraicCurve.finrankAlong ℂ (diagPullback M q) = q := by
    change AlgebraicCurve.finrankAlong ℂ
      ((xHTopEquivXH M q).toAlgHom.comp
        (ModularCurve.heckeBetaHBar ℂ M ⊥ q)) = q
    rw [AlgebraicCurve.finrankAlong_comp, hdegβ, hdeg_e, mul_one]
  let pb : FirstKind (XH M ⊥) → FirstKind (XH (M * q) (diagKernel M q)) := fun θ =>
    ⟨Differential.pullbackAlong (diagPullback M q) (θ : Ω[XH M ⊥⁄ℂ]),
      Differential.CorrespondenceRegular.pullbackAlong_mem (diagPullback M q)
        hint_diag hfin_diag
        (IsFunctionField.exists_transcendental (K := ℂ) (F := XH M ⊥)) θ.2⟩
  have hF : ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
      (diagSlashCusp M q (cuspGamma1OfBotForm M F)) =
      pb (ModularCurve.periodNormalizedEquiv M ⊥ F) := by
    apply Subtype.ext
    exact diffEquiv_diagSlashCusp M q F
  have hG : ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
      (diagSlashCusp M q (cuspGamma1OfBotForm M G)) =
      pb (ModularCurve.periodNormalizedEquiv M ⊥ G) := by
    apply Subtype.ext
    exact diffEquiv_diagSlashCusp M q G
  rw [hF, hG]
  have hpb := xhHermitianPair_pullbackAlong_eq_finrankAlong M ⊥ (M * q)
    (diagKernel M q) (diagPullback M q) hint_diag hfin_diag hsep_diag
    (ModularCurve.periodNormalizedEquiv M ⊥ F)
    (ModularCurve.periodNormalizedEquiv M ⊥ G)
  rw [hdeg] at hpb
  exact hpb

end ModularCurve.FullLevel

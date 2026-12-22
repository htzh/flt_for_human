/-
# `ModularCurveBridgeData` instance from `PeriodLatticeComparison`

This file is the *only* place where the sealed analytic–period stack is tied to the
lightweight `ModularCurveBridgeInterface`.  It imports the heavy
`PeriodLatticeComparison`/`ModularAJBijection`/`PeriodDictionary` stack once, picks a
complex-place dictionary, builds the Hermitian form as the cell-area pairing
`RiemannSurface.cellPair` (with its functoriality from `CellFunctoriality`), and fills
every field of `ModularCurveBridgeData`.

The rebuilt Hecke layer should import the interface (zero Hecke imports) and not this
file, so iterating on Hecke operators stays fast.
-/
import FLTForHuman.ModularCurve.ModularCurveBridgeInterface
import FLTForHuman.RiemannSurface.CellFunctoriality
import FLTForHuman.ModularCurve.Period.ModularAJBijection
import FLTForHuman.ModularCurve.Period.PeriodDictionary
import FLTForHuman.ModularCurve.Period.PeriodLatticeComparison
import FLTForHuman.ModularCurve.ComplexPlaceDictionaryAction
import FLTForHuman.AlgebraicCurve.CellDissection.Assembly
import FLTForHuman.ModularForms.Defs.GammaHHecke
import FLTForHuman.ModularCurve.XH.Inputs
import FLTForHuman.ModularCurve.XH.QExpandNorm
import FLTForHuman.ModularCurve.XH.JHDescent
import FLTForHuman.ModularCurve.XH.PrincipalClosure
import FLTForHuman.ModularCurve.XH.CuspExpansionSlash
import FLTForHuman.ModularCurve.Analytic.JqInverseIntegral
import FLTForHuman.ModularCurve.Defs.TateFormal
import FLTForHuman.ModularCurve.X1.FunctionField
import FLTForHuman.ModularCurve.X1.FunctionFieldDegree
import FLTForHuman.ModularCurve.X1.IntegralityJqNModC
import FLTForHuman.AlgebraicCurve.Differential.AutTrace
import FLTForHuman.ModularCurve.HeckeDiamondCommute
import FLTForHuman.Hecke.CuspFormHecke

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open AlgebraicCurve
open scoped Manifold ContDiff Topology MatrixGroups ModularForm

namespace ModularCurve

open scoped JHDescent

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

/-- Canonical, high-priority `Algebra K ↥A` instance.  Imported private instances
keyed on concrete carriers (`XHHeckeCommute.algebra_KK`/`algebra_KT`/`algebra_KT'`) are
picked over the generic mathlib candidate and do not match the instances frozen in
earlier modules' definitions; pinning the generic one here avoids the resulting
definitional-equality blowup on `laurentBaseChange`. -/
private instance (priority := 10000) algebra_canon {K L : Type*} [Field K] [Field L]
    [Algebra K L] (A : IntermediateField K L) : Algebra K ↥A :=
  @SubalgebraClass.toAlgebra (IntermediateField K L) K L _ _ _ _ _ _ A

/-- The matching canonical `Semiring ↥A` instance for `algebra_canon`. -/
private instance (priority := 10000) semiring_canon {K L : Type*} [Field K] [Field L]
    [Algebra K L] (A : IntermediateField K L) : Semiring ↥A :=
  @CommSemiring.toSemiring ↥A
    (@SubsemiringClass.toCommSemiring (IntermediateField K L) A L _ _ _)

/-- The chosen lift of a `ℚ̄`-automorphism of the `X_H(M)` function field to `ℂ`. -/
private noncomputable def diamondLift (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (σ : xHFunctionFieldBar M H ≃ₐ[AlgebraicClosure ℚ] xHFunctionFieldBar M H) :
    XH M H ≃ₐ[ℂ] XH M H :=
  Classical.choose (JHDescent.exists_extend (F₀ := xHFunctionField M H) σ)

private theorem diamondLift_spec (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (σ : xHFunctionFieldBar M H ≃ₐ[AlgebraicClosure ℚ] xHFunctionFieldBar M H) :
    ∀ y : xHFunctionFieldBar M H,
      diamondLift M H σ (JHDescent.phi (xHFunctionField M H) y) =
        JHDescent.phi (xHFunctionField M H) (σ y) :=
  Classical.choose_spec (JHDescent.exists_extend (F₀ := xHFunctionField M H) σ)

/-- Two `ℂ`-algebra automorphisms of a base-changed function field that agree on the
coefficient image of the `ℚ̄`-field are equal. -/
private theorem ext_of_agree_phi {F₀ : IntermediateField ℚ (LaurentSeries ℚ)}
    [Fact (JHDescent.HFG (AlgebraicClosure ℚ) F₀)]
    [Fact (JHDescent.HFG ℂ F₀)]
    {τ τ' : ↥(laurentBaseChange ℂ F₀) ≃ₐ[ℂ] ↥(laurentBaseChange ℂ F₀)}
    (h : ∀ y : ↥(laurentBaseChange (AlgebraicClosure ℚ) F₀),
      τ (JHDescent.phi F₀ y) = τ' (JHDescent.phi F₀ y)) : τ = τ' := by
  let : Algebra ↥(laurentBaseChange (AlgebraicClosure ℚ) F₀)
      ↥(laurentBaseChange ℂ F₀) := (JHDescent.phi F₀).toAlgebra
  apply AlgEquiv.ext
  intro x
  have htop := JHDescent.adjoin_range_algebraMap F₀
  rw [show algebraMap (↥(laurentBaseChange (AlgebraicClosure ℚ) F₀))
      (↥(laurentBaseChange ℂ F₀)) = JHDescent.phi F₀ from rfl] at htop
  have hx : x ∈ IntermediateField.adjoin ℂ (Set.range (JHDescent.phi F₀)) := by
    rw [htop]
    exact trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
      obtain ⟨z, rfl⟩ := hy
      exact h z
  | algebraMap c =>
      rw [AlgEquiv.commutes, AlgEquiv.commutes]
  | add y z hy hz ihy ihz =>
      rw [map_add, map_add, ihy, ihz]
  | inv y hy ihy =>
      rw [map_inv₀, map_inv₀, ihy]
  | mul y z hy hz ihy ihz =>
      rw [map_mul, map_mul, ihy, ihz]

/-- The identity automorphism satisfies the diamond predicate at `1`. -/
private theorem isDiamondAutHBar_one_refl (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    IsDiamondAutHBar M H 1 (AlgEquiv.refl :
      xHFunctionFieldBar M H ≃ₐ[AlgebraicClosure ℚ] xHFunctionFieldBar M H) := by
  intro k f g pf pg hf hg hg0 gamma hgamma hgamma1
  have hgammaH : gamma ∈ CohCarrier.GammaH M H := by
    rw [CohCarrier.mem_GammaH_iff]
    refine ⟨hgamma, ?_⟩
    have hupper : ((gamma 0 0 : ℤ) : ZMod M) = 1 := by
      simpa using hgamma1
    have hlow : ((gamma 1 1 : ℤ) : ZMod M) = 1 := by
      have h := CohCarrier.Gamma0_d_mul_a M ⟨gamma, hgamma⟩
      rw [hupper, mul_one] at h
      exact h
    have hgunit : CohCarrier.gamma0Units M ⟨gamma, hgamma⟩ = 1 := by
      ext
      change ((gamma 1 1 : ℤ) : ZMod M) = ((1 : (ZMod M)ˣ) : ZMod M)
      rw [hlow]; simp
    simp [hgunit, one_mem H]
  have hslash : ∀ (F : ModularForm (CohCarrier.GammaH M H : Subgroup (GL (Fin 2) ℝ)) k),
      (⇑F : UpperHalfPlane → ℂ) ∣[k] (gamma : GL (Fin 2) ℝ) = ⇑F := by
    intro F
    rw [← ModularForm.SL_slash]
    exact SlashInvariantFormClass.slash_action_eq F _
      (Subgroup.mem_map_of_mem (Matrix.SpecialLinearGroup.mapGL ℝ) hgammaH)
  refine ⟨intSeriesC ℚ pf / intSeriesC ℚ pg,
    div_mem_qExpFunctionFieldC f g hf hg hg0, ?_, ?_⟩
  · rfl
  · rw [hslash f, hslash g]
    have hQg : ModularCurve.DiamondCorrespondence.QQ (⇑g : UpperHalfPlane → ℂ) ≠ 0 := by
      intro h
      have h1 : intSeriesC ℂ pg = 0 := by
        rw [ModularCurve.DiamondCorrespondence.intSeriesC_eq_of_isIntegralQExp hg]
        exact h
      have hpg : pg = 0 := (intSeriesC_eq_zero_iff ℂ pg).mp h1
      exact hg0 (by rw [hpg]; simp [intSeriesC])
    have hf' := ModularCurve.DiamondCorrespondence.intSeriesC_eq_of_isIntegralQExp hf
    have hg' := ModularCurve.DiamondCorrespondence.intSeriesC_eq_of_isIntegralQExp hg
    rw [map_div₀, ModularCurve.DiamondCorrespondence.coeffMap_intSeriesC,
      ModularCurve.DiamondCorrespondence.coeffMap_intSeriesC, hf', hg']
    exact div_mul_cancel₀ _ hQg

private theorem diamondAutHBar_one (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    diamondAutHBar M H 1 = AlgEquiv.refl := by
  apply XHDiaMul.isDiamondAutHBar_unique
  · exact (heckeDiamondInputsHAll M H).isDiamondAutHBar 1
  · exact isDiamondAutHBar_one_refl M H

private theorem diamondAutHBar_inv (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (d : (ZMod M)ˣ) :
    diamondAutHBar M H (d⁻¹) = (diamondAutHBar M H d)⁻¹ := by
  have hmul := XHDiaMul.diamondAutHBar_mul (M := M) (H := H) d d⁻¹
  rw [mul_inv_cancel, diamondAutHBar_one] at hmul
  exact eq_inv_of_mul_eq_one_right hmul.symm

/-- The complex diamond automorphism, obtained by lifting the inverse of
`diamondAutHBar` (equivalently, lifting `diamondAutHBar` at `d⁻¹`). -/
private noncomputable def diamondAutXH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (d : (ZMod M)ˣ) : XH M H ≃ₐ[ℂ] XH M H :=
  diamondLift M H (diamondAutHBar M H d⁻¹)

private theorem diamondAutXH_spec (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (d : (ZMod M)ˣ) :
    ∀ y : xHFunctionFieldBar M H,
      diamondAutXH M H d (JHDescent.phi (xHFunctionField M H) y) =
        JHDescent.phi (xHFunctionField M H) (diamondAutHBar M H d⁻¹ y) :=
  diamondLift_spec M H (diamondAutHBar M H d⁻¹)

private abbrev GammaHGL (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    Subgroup (GL (Fin 2) ℝ) :=
  (CohCarrier.GammaH M H : Subgroup (GL (Fin 2) ℝ))

private theorem one_mem_strictPeriods_GammaH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    (1 : ℝ) ∈ (GammaHGL M H).strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem (CohCarrier.translation_mem_GammaH M H)]
  exact AddSubgroup.mem_zmultiples _

private noncomputable def E4H (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    ModularForm (GammaHGL M H) 4 :=
  restrictForm (Subgroup.map_le_range _ (CohCarrier.GammaH M H)) ModularForm.E₄

private theorem coe_E4H (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    (⇑(E4H M H) : UpperHalfPlane → ℂ) = ⇑ModularForm.E₄ := rfl

private theorem isIntegralQExp_E4H (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    IsIntegralQExp (E4H M H : UpperHalfPlane → ℂ) eisenstein4 := by
  rw [IsIntegralQExp, coe_E4H]
  exact ModularCurve.qExpansion_E4_eq_map_eisenstein4.symm

private noncomputable def E6H (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    ModularForm (GammaHGL M H) 6 :=
  restrictForm (Subgroup.map_le_range _ (CohCarrier.GammaH M H)) ModularForm.E₆

private theorem coe_E6H (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    (⇑(E6H M H) : UpperHalfPlane → ℂ) = ⇑ModularForm.E₆ := rfl

private theorem isIntegralQExp_E6H (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    IsIntegralQExp (E6H M H : UpperHalfPlane → ℂ) eisenstein6 := by
  rw [IsIntegralQExp, coe_E6H]
  exact ModularCurve.qExpansion_E6_eq_map_mk.symm

private noncomputable def DeltaH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    ModularForm (GammaHGL M H) 12 :=
  restrictForm (Subgroup.map_le_range _ (CohCarrier.GammaH M H))
    (CuspForm.discriminant : ModularForm 𝒮ℒ 12)

private theorem coe_DeltaH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    (⇑(DeltaH M H) : UpperHalfPlane → ℂ) = ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) := rfl

private theorem isIntegralQExp_DeltaH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    IsIntegralQExp (DeltaH M H : UpperHalfPlane → ℂ) (PowerSeries.X * dedekindEtaUnit) := by
  rw [IsIntegralQExp, coe_DeltaH]
  exact ModularCurve.qExpansion_discriminant_eq_map_X_mul_dedekindEtaUnit.symm

private noncomputable def G14H (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    ModularForm (GammaHGL M H) 14 :=
  (((E4H M H).pow 2).mul (E6H M H)).mcast (by norm_num)

private theorem isIntegralQExp_G14H (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    IsIntegralQExp (G14H M H : UpperHalfPlane → ℂ)
      (eisenstein4 ^ 2 * eisenstein6) := by
  have hE4 : IsIntegralQExp (E4H M H : UpperHalfPlane → ℂ) eisenstein4 :=
    isIntegralQExp_E4H M H
  have hE6 : IsIntegralQExp (E6H M H : UpperHalfPlane → ℂ) eisenstein6 :=
    isIntegralQExp_E6H M H
  have hpow : IsIntegralQExp ((E4H M H).pow 2 : UpperHalfPlane → ℂ) (eisenstein4 ^ 2) :=
    XHCuspEmbed.isIntegralQExp_pow' hE4 2
  have hmul : IsIntegralQExp (((E4H M H).pow 2).mul (E6H M H) : UpperHalfPlane → ℂ)
      (eisenstein4 ^ 2 * eisenstein6) :=
    XHCuspEmbed.isIntegralQExp_mul' hpow hE6
  simpa [G14H] using hmul

private noncomputable def F14H (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (f : SH M H) :
    ModularForm (GammaHGL M H) 14 :=
  ModularForm.mcast (by norm_num)
    ((ModularFormClass.modularForm f).mul (DeltaH M H))

private theorem isIntegralQExp_F14H (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (f : SH M H) {pf : PowerSeries ℤ}
    (hf : IsIntegralQExp (ModularFormClass.modularForm f : UpperHalfPlane → ℂ) pf) :
    IsIntegralQExp (F14H M H f : UpperHalfPlane → ℂ)
      (pf * (PowerSeries.X * dedekindEtaUnit)) := by
  have hD : IsIntegralQExp (DeltaH M H : UpperHalfPlane → ℂ)
      (PowerSeries.X * dedekindEtaUnit) := isIntegralQExp_DeltaH M H
  have hmul : IsIntegralQExp
      (((ModularFormClass.modularForm f).mul (DeltaH M H)) : UpperHalfPlane → ℂ)
      (pf * (PowerSeries.X * dedekindEtaUnit)) :=
    XHCuspEmbed.isIntegralQExp_mul' hf hD
  simpa [F14H] using hmul

private theorem phi_coeffEmb_Qb (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {y : LaurentSeries ℚ} (hy : y ∈ xHFunctionField M H) :
    JHDescent.phi (xHFunctionField M H)
        ⟨coeffEmb (AlgebraicClosure ℚ) y,
          coeffEmb_mem_laurentBaseChange (AlgebraicClosure ℚ) hy⟩ =
      (⟨coeffEmb ℂ y, coeffEmb_mem_laurentBaseChange ℂ hy⟩ : XH M H) := by
  apply Subtype.ext
  change coeffMap JHDescent.sigmaR (coeffEmb (AlgebraicClosure ℚ) y) = coeffEmb ℂ y
  exact JHDescent.coeffMap_sigma_coeffEmb y

private instance instNormalizesGammaH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    DiamondLift.Normalizes (CongruenceSubgroup.Gamma0 M) (CohCarrier.GammaH M H) :=
  ⟨fun _ _ hγ hA => CohCarrier.conj_mem_GammaH M H ⟨_, hγ⟩ ⟨_, hA⟩⟩

private theorem gammaLift_upperLeft (M : ℕ) [NeZero M] (d : (ZMod M)ˣ) :
    ((((CohCarrier.gammaLift M d : CongruenceSubgroup.Gamma0 M) : SL(2, ℤ)) 0 0 : ℤ) :
      ZMod M) = ((d⁻¹ : (ZMod M)ˣ) : ZMod M) := by
  have h := CohCarrier.inv_gamma0Units M (CohCarrier.gammaLift M d)
  rw [CohCarrier.gamma0Units_gammaLift] at h
  exact h.symm

private theorem slash_levelOne (k : ℤ) (γ : SL(2, ℤ))
    (F : ModularForm 𝒮ℒ k) :
    (⇑F : UpperHalfPlane → ℂ) ∣[k] (γ : GL (Fin 2) ℝ) = ⇑F := by
  rw [← ModularForm.SL_slash]
  exact SlashInvariantFormClass.slash_action_eq F _ ⟨γ, rfl⟩

private lemma slash_E4H (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (γ : SL(2, ℤ)) :
    (⇑(E4H M H) : UpperHalfPlane → ℂ) ∣[(4 : ℤ)] (γ : GL (Fin 2) ℝ) = ⇑(E4H M H) := by
  change (⇑ModularForm.E₄ : UpperHalfPlane → ℂ) ∣[(4 : ℤ)] (γ : GL (Fin 2) ℝ) = ⇑ModularForm.E₄
  exact slash_levelOne 4 γ ModularForm.E₄

private lemma slash_E6H (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (γ : SL(2, ℤ)) :
    (⇑(E6H M H) : UpperHalfPlane → ℂ) ∣[(6 : ℤ)] (γ : GL (Fin 2) ℝ) = ⇑(E6H M H) := by
  change (⇑ModularForm.E₆ : UpperHalfPlane → ℂ) ∣[(6 : ℤ)] (γ : GL (Fin 2) ℝ) = ⇑ModularForm.E₆
  exact slash_levelOne 6 γ ModularForm.E₆

private lemma slash_DeltaH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (γ : SL(2, ℤ)) :
    (⇑(DeltaH M H) : UpperHalfPlane → ℂ) ∣[(12 : ℤ)] (γ : GL (Fin 2) ℝ) = ⇑(DeltaH M H) := by
  change (⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) : UpperHalfPlane → ℂ) ∣[(12 : ℤ)]
      (γ : GL (Fin 2) ℝ) = ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12)
  exact slash_levelOne 12 γ (CuspForm.discriminant : ModularForm 𝒮ℒ 12)

private lemma slash_G14H (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (γ : SL(2, ℤ)) :
    (⇑(G14H M H) : UpperHalfPlane → ℂ) ∣[(14 : ℤ)] (γ : GL (Fin 2) ℝ) = ⇑(G14H M H) := by
  change ((⇑(E4H M H) ^ 2 * ⇑(E6H M H)) : UpperHalfPlane → ℂ) ∣[(14 : ℤ)]
      (γ : GL (Fin 2) ℝ) = (⇑(E4H M H) ^ 2 * ⇑(E6H M H))
  have hpow : ((⇑(E4H M H) : UpperHalfPlane → ℂ) ^ 2) ∣[(8 : ℤ)] (γ : GL (Fin 2) ℝ) =
      (⇑(E4H M H) : UpperHalfPlane → ℂ) ^ 2 := by
    have h2 : ((⇑(E4H M H) : UpperHalfPlane → ℂ) * ⇑(E4H M H)) ∣[(8 : ℤ)]
        (γ : GL (Fin 2) ℝ) =
        (⇑(E4H M H) ∣[(4 : ℤ)] (γ : GL (Fin 2) ℝ)) *
          (⇑(E4H M H) ∣[(4 : ℤ)] (γ : GL (Fin 2) ℝ)) := by
      rw [← ModularForm.SL_slash]
      exact ModularForm.mul_slash_SL2 4 4 γ _ _
    simpa [pow_two, slash_E4H M H γ] using h2
  have hmul : ((⇑(E4H M H) ^ 2 * ⇑(E6H M H)) : UpperHalfPlane → ℂ) ∣[(14 : ℤ)]
      (γ : GL (Fin 2) ℝ) =
      ((⇑(E4H M H) ^ 2) ∣[(8 : ℤ)] (γ : GL (Fin 2) ℝ)) *
        (⇑(E6H M H) ∣[(6 : ℤ)] (γ : GL (Fin 2) ℝ)) := by
    rw [← ModularForm.SL_slash]
    exact ModularForm.mul_slash_SL2 8 6 γ _ _
  rw [hmul, hpow, slash_E6H M H γ]

private lemma slash_F14H (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (d : (ZMod M)ˣ) (f : SH M H) :
    (⇑(F14H M H f) : UpperHalfPlane → ℂ) ∣[(14 : ℤ)]
        (((CohCarrier.gammaLift M d : CongruenceSubgroup.Gamma0 M) : SL(2, ℤ)) : GL (Fin 2) ℝ) =
      ((⇑(ModularFormClass.modularForm f) : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        (((CohCarrier.gammaLift M d : CongruenceSubgroup.Gamma0 M) : SL(2, ℤ)) : GL (Fin 2) ℝ)) *
        (⇑(DeltaH M H) : UpperHalfPlane → ℂ) := by
  change ((⇑(ModularFormClass.modularForm f) * ⇑(DeltaH M H)) : UpperHalfPlane → ℂ) ∣[(14 : ℤ)]
      (((CohCarrier.gammaLift M d : CongruenceSubgroup.Gamma0 M) : SL(2, ℤ)) : GL (Fin 2) ℝ) = _
  rw [← ModularForm.SL_slash]
  have h := ModularForm.mul_slash_SL2 (2 : ℤ) 12
    (((CohCarrier.gammaLift M d : CongruenceSubgroup.Gamma0 M) : SL(2, ℤ)))
    (⇑(ModularFormClass.modularForm f) : UpperHalfPlane → ℂ)
    (⇑(DeltaH M H) : UpperHalfPlane → ℂ)
  rw [show (2 : ℤ) + 12 = 14 by norm_num] at h
  refine h.trans ?_
  simp only [ModularForm.SL_slash, slash_DeltaH M H]

private noncomputable def qExpForm (F : UpperHalfPlane → ℂ) : LaurentSeries ℂ :=
  HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 F)

private lemma qExpForm_mul (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {k₁ k₂ : ℤ} (F : ModularForm (GammaHGL M H) k₁) (G : ModularForm (GammaHGL M H) k₂) :
    qExpForm ((⇑F * ⇑G : UpperHalfPlane → ℂ)) = qExpForm F * qExpForm G := by
  unfold qExpForm
  rw [ModularForm.qExpansion_mul_coe one_pos
    (one_mem_strictPeriods_GammaH M H) F G, map_mul]

private lemma qExpForm_isIntegral {F : UpperHalfPlane → ℂ} {p : PowerSeries ℤ}
    (h : IsIntegralQExp F p) : qExpForm F = intSeriesC ℂ p := by
  rw [qExpForm, ← h]
  rfl

private lemma qExpForm_E4H_ne_zero (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    qExpForm (E4H M H : UpperHalfPlane → ℂ) ≠ 0 := by
  rw [qExpForm_isIntegral (isIntegralQExp_E4H M H)]
  intro h
  have hp : eisenstein4 = 0 := (intSeriesC_eq_zero_iff ℂ eisenstein4).mp h
  have hc := congrArg PowerSeries.constantCoeff hp
  simp [constantCoeff_eisenstein4] at hc

private lemma qExpForm_E6H_ne_zero (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    qExpForm (E6H M H : UpperHalfPlane → ℂ) ≠ 0 := by
  rw [qExpForm_isIntegral (isIntegralQExp_E6H M H)]
  intro h
  have hp : eisenstein6 = 0 := (intSeriesC_eq_zero_iff ℂ eisenstein6).mp h
  have hc := congrArg PowerSeries.constantCoeff hp
  simp [constantCoeff_eisenstein6] at hc

private lemma qExpForm_DeltaH_ne_zero (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    qExpForm (DeltaH M H : UpperHalfPlane → ℂ) ≠ 0 := by
  have h := qExpForm_isIntegral (isIntegralQExp_DeltaH M H)
  rw [h]
  exact FIdxRat.intSeriesC_PΔ_ne_zero ℂ

private lemma thetaL_jqModC_mul_DeltaH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    thetaL ℂ (jqModC ℂ) * qExpForm (DeltaH M H : UpperHalfPlane → ℂ) =
      -(qExpForm (E4H M H : UpperHalfPlane → ℂ) ^ 2 *
        qExpForm (E6H M H : UpperHalfPlane → ℂ)) := by
  rw [ThetaLJqModCGlue.jqModC_complex_eq_coeffEmb_jq]
  have h := IsIntegralAdjoinCoeffEmbJqInv.thetaL_coeffEmb_jq_mul
  simpa [qExpForm, IsIntegralAdjoinCoeffEmbJqInv.qL, DeltaH, E4H, E6H,
    ModularCurve.coe_restrictForm] using h

private lemma x_of_cuspFormFirstKind_eq_ratio (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (f : SH M H) (x : XH M H)
    (hxq : (x : LaurentSeries ℂ) * thetaL ℂ (jqModC ℂ) =
      qExpForm (⇑f : UpperHalfPlane → ℂ)) :
    (x : LaurentSeries ℂ) =
      -(qExpForm (⇑f : UpperHalfPlane → ℂ) *
          qExpForm (DeltaH M H : UpperHalfPlane → ℂ)) /
        (qExpForm (E4H M H : UpperHalfPlane → ℂ) ^ 2 *
          qExpForm (E6H M H : UpperHalfPlane → ℂ)) := by
  have hθ : thetaL ℂ (jqModC ℂ) ≠ 0 :=
    OmegaGammaHCharZeroProof.thetaL_jqModC_ne_zero (L := ℂ)
  have hE4 := qExpForm_E4H_ne_zero M H
  have hE6 := qExpForm_E6H_ne_zero M H
  have hG : qExpForm (E4H M H : UpperHalfPlane → ℂ) ^ 2 *
      qExpForm (E6H M H : UpperHalfPlane → ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hE4) hE6
  have hθΔ := thetaL_jqModC_mul_DeltaH M H
  have hxdiv : (x : LaurentSeries ℂ) = qExpForm (⇑f) / thetaL ℂ (jqModC ℂ) := by
    rw [eq_div_iff hθ]
    exact hxq
  rw [hxdiv]
  rw [div_eq_div_iff hθ hG]
  -- goal: qExpForm f * (E4^2 E6) = -(qExpForm f * Delta) * theta
  have hGneg : qExpForm (E4H M H : UpperHalfPlane → ℂ) ^ 2 *
      qExpForm (E6H M H : UpperHalfPlane → ℂ) =
        -(thetaL ℂ (jqModC ℂ) * qExpForm (DeltaH M H : UpperHalfPlane → ℂ)) := by
    rw [hθΔ, neg_neg]
  rw [hGneg]
  ring

private theorem diamondAutXH_ratio
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (e : (ZMod M)ˣ) (k : ℤ)
    (F G : ModularForm (GammaHGL M H) k)
    (pf pg : PowerSeries ℤ)
    (hF : IsIntegralQExp (F : UpperHalfPlane → ℂ) pf)
    (hG : IsIntegralQExp (G : UpperHalfPlane → ℂ) pg)
    (hG0 : intSeriesC ℚ pg ≠ 0)
    (gamma : SL(2, ℤ)) (hgamma : gamma ∈ CongruenceSubgroup.Gamma0 M)
    (hgammad : ((gamma 0 0 : ℤ) : ZMod M) = (e : ZMod M)) :
    ∃ (y : LaurentSeries ℚ) (hy : y ∈ xHFunctionField M H),
      diamondAutXH M H e⁻¹
        ⟨coeffEmb ℂ (intSeriesC ℚ pf / intSeriesC ℚ pg),
          coeffEmb_mem_laurentBaseChange ℂ
            (div_mem_qExpFunctionFieldC F G hF hG hG0)⟩ =
        (⟨coeffEmb ℂ y, coeffEmb_mem_laurentBaseChange ℂ hy⟩ : XH M H) ∧
      coeffMap (algebraMap ℚ ℂ) y *
        HahnSeries.ofPowerSeries ℤ ℂ
          (UpperHalfPlane.qExpansion 1 (⇑G ∣[k] (gamma : GL (Fin 2) ℝ))) =
      HahnSeries.ofPowerSeries ℤ ℂ
          (UpperHalfPlane.qExpansion 1 (⇑F ∣[k] (gamma : GL (Fin 2) ℝ))) := by
  obtain ⟨y, hyF, hσQ, hyq⟩ :=
    (heckeDiamondInputsHAll M H).isDiamondAutHBar e k F G pf pg hF hG hG0 gamma hgamma hgammad
  let ratioQ : xHFunctionFieldBar M H :=
    ⟨coeffEmb (AlgebraicClosure ℚ) (intSeriesC ℚ pf / intSeriesC ℚ pg),
      coeffEmb_mem_laurentBaseChange (AlgebraicClosure ℚ)
        (div_mem_qExpFunctionFieldC F G hF hG hG0)⟩
  let ratioC : XH M H :=
    ⟨coeffEmb ℂ (intSeriesC ℚ pf / intSeriesC ℚ pg),
      coeffEmb_mem_laurentBaseChange ℂ
        (div_mem_qExpFunctionFieldC F G hF hG hG0)⟩
  have hphi : JHDescent.phi (xHFunctionField M H) ratioQ = ratioC := by
    apply Subtype.ext
    change coeffMap JHDescent.sigmaR
        (coeffEmb (AlgebraicClosure ℚ) (intSeriesC ℚ pf / intSeriesC ℚ pg)) =
      coeffEmb ℂ (intSeriesC ℚ pf / intSeriesC ℚ pg)
    exact JHDescent.coeffMap_sigma_coeffEmb _
  have hspec := diamondAutXH_spec M H e⁻¹ ratioQ
  rw [inv_inv] at hspec
  have hσQ' : diamondAutHBar M H e ratioQ =
      (⟨coeffEmb (AlgebraicClosure ℚ) y,
        coeffEmb_mem_laurentBaseChange (AlgebraicClosure ℚ) hyF⟩ :
        xHFunctionFieldBar M H) := Subtype.ext hσQ
  have hact : diamondAutXH M H e⁻¹ ratioC =
      (⟨coeffEmb ℂ y, coeffEmb_mem_laurentBaseChange ℂ hyF⟩ : XH M H) := by
    rw [← hphi, hspec, hσQ']
    exact phi_coeffEmb_Qb M H hyF
  exact ⟨y, hyF, hact, by simpa using hyq⟩

private lemma qExpForm_pow (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {k : ℤ} (F : ModularForm (GammaHGL M H) k) (n : ℕ) :
    qExpForm (⇑(F.pow n) : UpperHalfPlane → ℂ) =
      qExpForm (⇑F : UpperHalfPlane → ℂ) ^ n := by
  unfold qExpForm
  rw [ModularForm.qExpansion_pow one_pos (one_mem_strictPeriods_GammaH M H) F n, map_pow]

private lemma ratioEl_val (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {k : ℤ}
    (F G : ModularForm (GammaHGL M H) k) (pf pg : PowerSeries ℤ)
    (hF : IsIntegralQExp (F : UpperHalfPlane → ℂ) pf)
    (hG : IsIntegralQExp (G : UpperHalfPlane → ℂ) pg)
    (hG0 : intSeriesC ℚ pg ≠ 0) :
    ((⟨coeffEmb ℂ (intSeriesC ℚ pf / intSeriesC ℚ pg),
        coeffEmb_mem_laurentBaseChange ℂ
          (div_mem_qExpFunctionFieldC F G hF hG hG0)⟩ : XH M H) : LaurentSeries ℂ) =
      qExpForm (F : UpperHalfPlane → ℂ) / qExpForm (G : UpperHalfPlane → ℂ) := by
  rw [qExpForm_isIntegral hF, qExpForm_isIntegral hG]
  have hmap : coeffEmb ℂ (intSeriesC ℚ pf / intSeriesC ℚ pg) =
      intSeriesC ℂ pf / intSeriesC ℂ pg := by
    rw [map_div₀, ModularCurve.coeffEmb_intSeriesC, ModularCurve.coeffEmb_intSeriesC]
  change coeffEmb ℂ (intSeriesC ℚ pf / intSeriesC ℚ pg) =
    intSeriesC ℂ pf / intSeriesC ℂ pg
  exact hmap

private theorem intSeriesC_eisenstein4_sq_eisenstein6_ne_zero :
    intSeriesC ℚ (eisenstein4 ^ 2 * eisenstein6) ≠ 0 := by
  intro h
  have hp : eisenstein4 ^ 2 * eisenstein6 = 0 :=
    (intSeriesC_eq_zero_iff ℚ (eisenstein4 ^ 2 * eisenstein6)).mp h
  have hc := congrArg PowerSeries.constantCoeff hp
  simp [map_mul, map_pow, constantCoeff_eisenstein4, constantCoeff_eisenstein6] at hc

private theorem diffQExp_periodNormalizedEquiv_apply
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (f : SH M H) :
    diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
      ((PeriodDictionary.periodNormalizedEquiv M H f : FirstKind (XH M H)) :
        Ω[XH M H⁄ℂ]) =
      HahnSeries.C PeriodDictionary.periodNormalization *
        qExpForm (⇑f : UpperHalfPlane → ℂ) := by
  have hE : ((PeriodDictionary.periodNormalizedEquiv M H f : FirstKind (XH M H)) :
        Ω[XH M H⁄ℂ]) =
      PeriodDictionary.periodNormalization •
        (CuspFormFirstKind.cuspFormFirstKindEquiv M H f : Ω[XH M H⁄ℂ]) := by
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
      PeriodDictionary.periodNormalization : XH M H) : LaurentSeries ℂ) *
      HahnSeries.ofPowerSeries ℤ ℂ
        (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)) =
    HahnSeries.C PeriodDictionary.periodNormalization *
      HahnSeries.ofPowerSeries ℤ ℂ
        (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ))
  rw [IntermediateField.coe_algebraMap_apply]
  rw [algebraMap_laurentSeries_eq_single, ← HahnSeries.C_apply, HahnSeries.C_mul_eq_smul]

private theorem diamondAutXH_mul_theta_of_integral
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (d : (ZMod M)ˣ) (f : SH M H) (pf : PowerSeries ℤ)
    (hf : IsIntegralQExp (ModularFormClass.modularForm f : UpperHalfPlane → ℂ) pf)
    (x : XH M H)
    (hxq : (x : LaurentSeries ℂ) * thetaL ℂ (jqModC ℂ) =
      qExpForm (⇑f : UpperHalfPlane → ℂ)) :
    ((diamondAutXH M H d x : XH M H) : LaurentSeries ℂ) * thetaL ℂ (jqModC ℂ) =
      qExpForm ((⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        (((CohCarrier.gammaLift M d : CongruenceSubgroup.Gamma0 M) : SL(2, ℤ)) :
          GL (Fin 2) ℝ)) := by
  classical
  let pΔ : PowerSeries ℤ := PowerSeries.X * dedekindEtaUnit
  let pG : PowerSeries ℤ := eisenstein4 ^ 2 * eisenstein6
  let F := F14H M H f
  let G := G14H M H
  have hpF : IsIntegralQExp (F : UpperHalfPlane → ℂ) (pf * pΔ) :=
    isIntegralQExp_F14H M H f hf
  have hpG : IsIntegralQExp (G : UpperHalfPlane → ℂ) pG :=
    isIntegralQExp_G14H M H
  have hpG0 : intSeriesC ℚ pG ≠ 0 :=
    intSeriesC_eisenstein4_sq_eisenstein6_ne_zero
  let gamma0 : CongruenceSubgroup.Gamma0 M := CohCarrier.gammaLift M d
  let gamma : SL(2, ℤ) := gamma0
  have hgamma : gamma ∈ CongruenceSubgroup.Gamma0 M := gamma0.2
  have hgammaD : ((gamma 0 0 : ℤ) : ZMod M) = ((d⁻¹ : (ZMod M)ˣ) : ZMod M) :=
    gammaLift_upperLeft M d
  obtain ⟨y, hy, hact, hq⟩ :=
    diamondAutXH_ratio M H (d⁻¹) 14 F G (pf * pΔ) pG hpF hpG hpG0
      gamma hgamma hgammaD
  have hact' : diamondAutXH M H d
      (⟨coeffEmb ℂ (intSeriesC ℚ (pf * pΔ) / intSeriesC ℚ pG),
        coeffEmb_mem_laurentBaseChange ℂ
          (div_mem_qExpFunctionFieldC F G hpF hpG hpG0)⟩ : XH M H) =
      (⟨coeffEmb ℂ y, coeffEmb_mem_laurentBaseChange ℂ hy⟩ : XH M H) := by
    simpa [inv_inv] using hact
  have hFq : qExpForm (F : UpperHalfPlane → ℂ) =
      qExpForm (⇑f : UpperHalfPlane → ℂ) *
        qExpForm (DeltaH M H : UpperHalfPlane → ℂ) := by
    change qExpForm (((⇑(ModularFormClass.modularForm f) : UpperHalfPlane → ℂ) *
      ⇑(DeltaH M H)) : UpperHalfPlane → ℂ) = _
    rw [qExpForm_mul M H (ModularFormClass.modularForm f) (DeltaH M H)]
    rfl
  have hGq : qExpForm (G : UpperHalfPlane → ℂ) =
      qExpForm (E4H M H : UpperHalfPlane → ℂ) ^ 2 *
        qExpForm (E6H M H : UpperHalfPlane → ℂ) := by
    change qExpForm ((⇑((E4H M H).pow 2) * ⇑(E6H M H)) : UpperHalfPlane → ℂ) = _
    rw [qExpForm_mul M H ((E4H M H).pow 2) (E6H M H), qExpForm_pow M H (E4H M H) 2]
  have hratio_val :
      ((⟨coeffEmb ℂ (intSeriesC ℚ (pf * pΔ) / intSeriesC ℚ pG),
        coeffEmb_mem_laurentBaseChange ℂ
          (div_mem_qExpFunctionFieldC F G hpF hpG hpG0)⟩ : XH M H) : LaurentSeries ℂ) =
        qExpForm (F : UpperHalfPlane → ℂ) / qExpForm (G : UpperHalfPlane → ℂ) :=
    ratioEl_val M H F G (pf * pΔ) pG hpF hpG hpG0
  have hxratio := x_of_cuspFormFirstKind_eq_ratio M H f x hxq
  have hxneg_val : (x : LaurentSeries ℂ) =
      -((⟨coeffEmb ℂ (intSeriesC ℚ (pf * pΔ) / intSeriesC ℚ pG),
        coeffEmb_mem_laurentBaseChange ℂ
          (div_mem_qExpFunctionFieldC F G hpF hpG hpG0)⟩ : XH M H) : LaurentSeries ℂ) := by
    rw [hratio_val, hxratio, hFq, hGq]
    ring
  have hxneg : x = -(⟨coeffEmb ℂ (intSeriesC ℚ (pf * pΔ) / intSeriesC ℚ pG),
        coeffEmb_mem_laurentBaseChange ℂ
          (div_mem_qExpFunctionFieldC F G hpF hpG hpG0)⟩ : XH M H) :=
    Subtype.ext hxneg_val
  have hsig : diamondAutXH M H d x =
      -(⟨coeffEmb ℂ y, coeffEmb_mem_laurentBaseChange ℂ hy⟩ : XH M H) := by
    rw [hxneg, map_neg, hact']
  have hsig_val : ((diamondAutXH M H d x : XH M H) : LaurentSeries ℂ) =
      -coeffMap (algebraMap ℚ ℂ) y := by
    rw [hsig]
    rfl
  -- slash of G and F under gamma
  have hslashG := slash_G14H M H gamma
  have hslashF := slash_F14H M H d f
  have hq_form : coeffMap (algebraMap ℚ ℂ) y *
      qExpForm (G : UpperHalfPlane → ℂ) =
      qExpForm ((⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (gamma : GL (Fin 2) ℝ)) *
        qExpForm (DeltaH M H : UpperHalfPlane → ℂ) := by
    have h0 : coeffMap (algebraMap ℚ ℂ) y *
        qExpForm ((⇑G : UpperHalfPlane → ℂ) ∣[(14 : ℤ)] (gamma : GL (Fin 2) ℝ)) =
        qExpForm ((⇑F : UpperHalfPlane → ℂ) ∣[(14 : ℤ)] (gamma : GL (Fin 2) ℝ)) := by
      simpa [qExpForm] using hq
    rw [hslashG] at h0
    rw [hslashF] at h0
    let slashF := DiamondLift.slashForm (Γ := CohCarrier.GammaH M H)
      (Δ := CongruenceSubgroup.Gamma0 M) gamma hgamma
      (ModularFormClass.modularForm f)
    have hfun : ((⇑(ModularFormClass.modularForm f) : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        (gamma : GL (Fin 2) ℝ)) =
        (⇑slashF : UpperHalfPlane → ℂ) := by
      rw [DiamondLift.coe_slashForm]
    rw [hfun] at h0
    rw [qExpForm_mul M H slashF (DeltaH M H)] at h0
    change coeffMap (algebraMap ℚ ℂ) y * qExpForm (G : UpperHalfPlane → ℂ) =
      qExpForm ((⇑(ModularFormClass.modularForm f) : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        (gamma : GL (Fin 2) ℝ)) * qExpForm (DeltaH M H : UpperHalfPlane → ℂ)
    rw [← hfun] at h0
    exact h0
  have hG_eq : qExpForm (E4H M H : UpperHalfPlane → ℂ) ^ 2 *
      qExpForm (E6H M H : UpperHalfPlane → ℂ) =
      -(thetaL ℂ (jqModC ℂ) *
        qExpForm (DeltaH M H : UpperHalfPlane → ℂ)) := by
    rw [thetaL_jqModC_mul_DeltaH M H, neg_neg]
  have hDne : qExpForm (DeltaH M H : UpperHalfPlane → ℂ) ≠ 0 :=
    qExpForm_DeltaH_ne_zero M H
  have hcancel : (-(coeffMap (algebraMap ℚ ℂ) y * thetaL ℂ (jqModC ℂ))) *
      qExpForm (DeltaH M H : UpperHalfPlane → ℂ) =
      qExpForm ((⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (gamma : GL (Fin 2) ℝ)) *
        qExpForm (DeltaH M H : UpperHalfPlane → ℂ) := by
    calc
      (-(coeffMap (algebraMap ℚ ℂ) y * thetaL ℂ (jqModC ℂ))) *
          qExpForm (DeltaH M H : UpperHalfPlane → ℂ) =
          coeffMap (algebraMap ℚ ℂ) y *
            (-(thetaL ℂ (jqModC ℂ) *
              qExpForm (DeltaH M H : UpperHalfPlane → ℂ))) := by ring
      _ = coeffMap (algebraMap ℚ ℂ) y * (qExpForm (E4H M H : UpperHalfPlane → ℂ) ^ 2 *
            qExpForm (E6H M H : UpperHalfPlane → ℂ)) := by rw [← hG_eq]
      _ = coeffMap (algebraMap ℚ ℂ) y * qExpForm (G : UpperHalfPlane → ℂ) := by rw [← hGq]
      _ = _ := hq_form
  have hfinal : -(coeffMap (algebraMap ℚ ℂ) y * thetaL ℂ (jqModC ℂ)) =
      qExpForm ((⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (gamma : GL (Fin 2) ℝ)) :=
    mul_right_cancel₀ hDne hcancel
  rw [hsig_val]
  calc
    (-coeffMap (algebraMap ℚ ℂ) y) * thetaL ℂ (jqModC ℂ) =
        -((coeffMap (algebraMap ℚ ℂ) y) * thetaL ℂ (jqModC ℂ)) := by ring
    _ = qExpForm ((⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (gamma : GL (Fin 2) ℝ)) := hfinal

private theorem jq_mem_xHInstance (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    jq ∈ xHFunctionField M H := by
  have hmem : jqModC ℚ ∈ intFormRatiosC ℚ (CohCarrier.GammaH M H) :=
    jqModC_mem_intFormRatiosC ℚ (CohCarrier.GammaH M H)
  have hmem' : jq ∈ intFormRatiosC ℚ (CohCarrier.GammaH M H) := by
    rwa [jqModC_rat] at hmem
  have h := intFormRatiosC_subset ℚ (CohCarrier.GammaH M H) hmem'
  simpa [xHFunctionField, xHFunctionFieldC] using h

private theorem diamondAutXH_fixes_cuspJq (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (d : (ZMod M)ˣ) :
    diamondAutXH M H d (cuspJqXH M H) = cuspJqXH M H := by
  have hjq := jq_mem_xHInstance M H
  have hjF : coeffEmb (AlgebraicClosure ℚ) (jqModC ℚ) ∈ xHFunctionFieldBar M H := by
    have h : jqModC ℚ ∈ xHFunctionField M H := by rw [jqModC_rat]; exact hjq
    exact coeffEmb_mem_laurentBaseChange (AlgebraicClosure ℚ) h
  have hfix := PrincipalClosure.diamond_j (M := M) (H := H)
    (heckeDiamondInputsHAll M H) d⁻¹ hjF
  have hphi : JHDescent.phi (xHFunctionField M H)
      ⟨coeffEmb (AlgebraicClosure ℚ) (jqModC ℚ), hjF⟩ = cuspJqXH M H := by
    have h1 := phi_coeffEmb_Qb M H (y := jqModC ℚ) (by rw [jqModC_rat]; exact hjq)
    -- the subtype value of coeffEmb Qb (jqModC ℚ) is definitionally coeffEmb Qb jq
    refine h1.trans ?_
    apply Subtype.ext
    change coeffEmb ℂ (jqModC ℚ) = coeffEmb ℂ jq
    rw [jqModC_rat]
  rw [← hphi, diamondAutXH_spec M H d, hfix, hphi]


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
private theorem diffQExp_injective_all (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    Function.Injective (fun ξ : Ω[XH M H⁄ℂ] =>
      diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) ξ) := by
  intro a b hab
  change diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) a =
    diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) b at hab
  by_contra hne
  have hzero : diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  exact diffQExp_ne_zero_of_ne (sub_ne_zero.mpr hne) hzero

private theorem algHom_ext_of_agree_phi_bottom
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [NeZero ℓ]
    {F G : XH M H →ₐ[ℂ] XHTop M H (M * ℓ)}
    (h : ∀ y : xHFunctionFieldBar M H,
      F (JHDescent.phi (xHFunctionField M H) y) =
        G (JHDescent.phi (xHFunctionField M H) y)) : F = G := by
  apply AlgHom.ext
  intro x
  have htop := JHDescent.adjoin_range_algebraMap (F₀ := xHFunctionField M H)
  let : Algebra ↥(laurentBaseChange (AlgebraicClosure ℚ) (xHFunctionField M H))
      ↥(laurentBaseChange ℂ (xHFunctionField M H)) :=
    (JHDescent.phi (xHFunctionField M H)).toAlgebra
  have htop' : IntermediateField.adjoin ℂ
      (Set.range (JHDescent.phi (xHFunctionField M H))) = ⊤ := htop
  have hx : x ∈ IntermediateField.adjoin ℂ
      (Set.range (JHDescent.phi (xHFunctionField M H))) := by
    rw [htop']
    exact trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
      obtain ⟨z, rfl⟩ := hy
      exact h z
  | algebraMap c =>
      rw [AlgHom.commutes, AlgHom.commutes]
  | add y z hy hz ihy ihz =>
      rw [map_add, map_add, ihy, ihz]
  | inv y hy ihy =>
      rw [map_inv₀, map_inv₀, ihy]
  | mul y z hy hz ihy ihz =>
      rw [map_mul, map_mul, ihy, ihz]

private noncomputable def topValHom (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (ℓ : ℕ) [NeZero ℓ] : XHTop M H (M * ℓ) →ₐ[ℂ] LaurentSeries ℂ where
  toFun v := (v : LaurentSeries ℂ)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private structure BridgeData (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [NeZero ℓ] where
  α : XH M H →ₐ[ℂ] XHTop M H (M * ℓ)
  β : XH M H →ₐ[ℂ] XHTop M H (M * ℓ)
  hαcoe : ∀ x : XH M H, (α x : LaurentSeries ℂ) = (x : LaurentSeries ℂ)
  hβcoe : ∀ x : XH M H,
    (β x : LaurentSeries ℂ) = qExpand ℂ ℓ (x : LaurentSeries ℂ)
  d : (ZMod M)ˣ
  WC : XHTop M H (M * ℓ) ≃ₐ[ℂ] XHTop M H (M * ℓ)
  hWC_beta : ∀ x : XH M H, WC (β x) = α x
  hWC_alpha : ∀ x : XH M H, WC (α x) = β (diamondAutXH M H d x)
  hfinβ : FiniteAlong ℂ β
  hsepβ : SeparableAlong ℂ β
  ζ : ℂˣ
  hζ : IsPrimitiveRoot (ζ : ℂ) ℓ
  trace_qExp_proof : ∀ v : XHTop M H (M * ℓ),
    (letI := algebraAlong β;
     qExpand ℂ ℓ
       ((Algebra.trace (XH M H) (XHTop M H (M * ℓ)) v : XH M H) :
         LaurentSeries ℂ)) =
      rootSum ζ ℓ (v : LaurentSeries ℂ) + qExpand ℂ ℓ (WC v : LaurentSeries ℂ)

private theorem bridge_diffQExp_pullback_beta {ℓ : ℕ} [NeZero ℓ] (B : BridgeData M H ℓ) :
    ∀ eta : Ω[XH M H⁄ℂ],
        diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) (Differential.pullbackAlong B.β eta) =
          HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta) := by
      let α := B.α
      let β := B.β
      let hαcoe := B.hαcoe
      let hβcoe := B.hβcoe
      let d := B.d
      let WC := B.WC
      let hWC_beta := B.hWC_beta
      let hWC_alpha := B.hWC_alpha
      let hfinβ := B.hfinβ
      let hsepβ := B.hsepβ
      let ζ := B.ζ
      let hζ := B.hζ
      let trace_qExp_proof := B.trace_qExp_proof
      intro eta
      have h := ModularCurve.diffQExp_pullbackAlong
        (laurentBaseChange ℂ (xHFunctionField M H)) (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) β (qExpand ℂ ℓ) (ℓ : ℂ)
        (fun x => by
          change (β x : LaurentSeries ℂ) = qExpand ℂ ℓ (x : LaurentSeries ℂ)
          exact hβcoe x)
        (fun y => qEuler_qExpand ℓ y) eta
      exact h


private theorem bridge_diffQExp_pullback_W_beta {ℓ : ℕ} [NeZero ℓ] (B : BridgeData M H ℓ) :
    ∀ eta : Ω[XH M H⁄ℂ],
        diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) (Differential.pullbackAlong (B.WC.toAlgHom.comp B.β) eta) =
          diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta := by
      let α := B.α
      let β := B.β
      let hαcoe := B.hαcoe
      let hβcoe := B.hβcoe
      let d := B.d
      let WC := B.WC
      let hWC_beta := B.hWC_beta
      let hWC_alpha := B.hWC_alpha
      let hfinβ := B.hfinβ
      let hsepβ := B.hsepβ
      let ζ := B.ζ
      let hζ := B.hζ
      let trace_qExp_proof := B.trace_qExp_proof
      intro eta
      have h := ModularCurve.diffQExp_pullbackAlong
        (laurentBaseChange ℂ (xHFunctionField M H)) (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) (WC.toAlgHom.comp β)
        (RingHom.id _) (1 : ℂ)
        (fun x => by
          change (WC (β x) : LaurentSeries ℂ) = (x : LaurentSeries ℂ)
          rw [hWC_beta x]
          exact hαcoe x)
        (fun y => by
          rw [RingHom.id_apply]
          simp) eta
      simpa using h


private theorem bridge_diffQExp_pullback_W_alpha {ℓ : ℕ} [NeZero ℓ] (B : BridgeData M H ℓ) :
    ∀ eta : Ω[XH M H⁄ℂ],
        diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) (Differential.pullbackAlong (B.WC.toAlgHom.comp B.α) eta) =
          HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
            (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.pullbackAlong (diamondAutXH M H B.d).toAlgHom eta)) := by
      let α := B.α
      let β := B.β
      let hαcoe := B.hαcoe
      let hβcoe := B.hβcoe
      let d := B.d
      let WC := B.WC
      let hWC_beta := B.hWC_beta
      let hWC_alpha := B.hWC_alpha
      let hfinβ := B.hfinβ
      let hsepβ := B.hsepβ
      let ζ := B.ζ
      let hζ := B.hζ
      let trace_qExp_proof := B.trace_qExp_proof
      intro eta
      have hcomp : (WC.toAlgHom.comp α) =
          β.comp (diamondAutXH M H d).toAlgHom := by
        apply AlgHom.ext
        intro x
        exact hWC_alpha x
      rw [hcomp]
      rw [← AlgebraicCurve.TraceAtPoints.pullbackAlong_pullbackAlong
        (ψ := (diamondAutXH M H d).toAlgHom) (σ := β) eta]
      exact bridge_diffQExp_pullback_beta B (Differential.pullbackAlong
        (diamondAutXH M H d).toAlgHom eta)


private theorem bridge_twist_fix {ℓ : ℕ} [NeZero ℓ] (B : BridgeData M H ℓ) :
    ∀ (j : ℕ) (z : LaurentSeries ℂ),
        twist (B.ζ ^ j) (HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ z) =
          HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ z := by
      let α := B.α
      let β := B.β
      let hαcoe := B.hαcoe
      let hβcoe := B.hβcoe
      let d := B.d
      let WC := B.WC
      let hWC_beta := B.hWC_beta
      let hWC_alpha := B.hWC_alpha
      let hfinβ := B.hfinβ
      let hsepβ := B.hsepβ
      let ζ := B.ζ
      let hζ := B.hζ
      let trace_qExp_proof := B.trace_qExp_proof
      intro j z
      rw [map_mul, twist_C]
      congr 1
      have hpow : (ζ ^ j : ℂˣ) ^ ℓ = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_one, Units.val_pow_eq_pow_val]
        change ((ζ : ℂ) ^ j) ^ ℓ = 1
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      exact twist_qExpand_of_pow_eq_one (ζ ^ j) ℓ hpow z


private noncomputable def bridgeMC {ℓ : ℕ} [NeZero ℓ] (B : BridgeData M H ℓ) :
    Ω[XHTop M H (M * ℓ)⁄ℂ] → Prop :=
  let S := laurentBaseChange ℂ (xHFunctionField M H)
  let T := laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))
  fun xi => ∀ v : XHTop M H (M * ℓ),
    HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
      (diffQExp S (Differential.traceAlong B.β (v • xi))) =
    rootSum B.ζ ℓ ((v : LaurentSeries ℂ) * diffQExp T xi) +
      HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
        (diffQExp T (Differential.pullbackAlong B.WC.toAlgHom (v • xi)))

private theorem bridge_MC_base {ℓ : ℕ} [NeZero ℓ] (B : BridgeData M H ℓ) :
    ∀ eta : Ω[XH M H⁄ℂ],
        (bridgeMC B) (Differential.pullbackAlong B.β eta) := by
      let α := B.α
      let β := B.β
      let hαcoe := B.hαcoe
      let hβcoe := B.hβcoe
      let d := B.d
      let WC := B.WC
      let hWC_beta := B.hWC_beta
      let hWC_alpha := B.hWC_alpha
      let hfinβ := B.hfinβ
      let hsepβ := B.hsepβ
      let ζ := B.ζ
      let hζ := B.hζ
      let trace_qExp_proof := B.trace_qExp_proof
      intro eta v
      rw [Differential.traceAlong_smul_pullbackAlong β hsepβ v eta]
      rw [diffQExp_smul]
      rw [map_mul]
      rw [trace_qExp_proof v]
      rw [bridge_diffQExp_pullback_beta B]
      rw [show (v : LaurentSeries ℂ) * (HahnSeries.C (ℓ : ℂ) *
          qExpand ℂ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta)) =
          (v : LaurentSeries ℂ) * (HahnSeries.C (ℓ : ℂ) *
            qExpand ℂ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta)) from rfl]
      rw [rootSum_mul_of_fixed ζ ℓ (v : LaurentSeries ℂ)
        (HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta))
        (fun j => bridge_twist_fix B j (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta))]
      rw [Differential.pullbackAlong_smul]
      rw [AlgebraicCurve.TraceAtPoints.pullbackAlong_pullbackAlong]
      rw [diffQExp_smul]
      rw [bridge_diffQExp_pullback_W_beta B]
      rw [map_mul]
      rw [show (qExpand ℂ ℓ) (((WC.toAlgHom) v : XHTop M H (M * ℓ)) :
          LaurentSeries ℂ) = (qExpand ℂ ℓ) ((WC v : XHTop M H (M * ℓ)) :
            LaurentSeries ℂ) from rfl]
      ring


private theorem bridge_MC_smul {ℓ : ℕ} [NeZero ℓ] (B : BridgeData M H ℓ) :
    ∀ (xi : Ω[XHTop M H (M * ℓ)⁄ℂ]), (bridgeMC B) xi →
        ∀ u' : XHTop M H (M * ℓ), (bridgeMC B) (u' • xi) := by
      let α := B.α
      let β := B.β
      let hαcoe := B.hαcoe
      let hβcoe := B.hβcoe
      let d := B.d
      let WC := B.WC
      let hWC_beta := B.hWC_beta
      let hWC_alpha := B.hWC_alpha
      let hfinβ := B.hfinβ
      let hsepβ := B.hsepβ
      let ζ := B.ζ
      let hζ := B.hζ
      let trace_qExp_proof := B.trace_qExp_proof
      intro xi hxi u' v
      have e1 : v • (u' • xi) = (v * u') • xi := smul_smul v u' xi
      have e2 : (v : LaurentSeries ℂ) * diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) (u' • xi) =
          ((v * u' : XHTop M H (M * ℓ)) : LaurentSeries ℂ) * diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) xi := by
        rw [diffQExp_smul, ← mul_assoc]
        rfl
      rw [e1, e2]
      exact hxi (v * u')


private theorem bridge_MC_add {ℓ : ℕ} [NeZero ℓ] (B : BridgeData M H ℓ) :
    ∀ (xi1 xi2 : Ω[XHTop M H (M * ℓ)⁄ℂ]), (bridgeMC B) xi1 → (bridgeMC B) xi2 →
        (bridgeMC B) (xi1 + xi2) := by
      let α := B.α
      let β := B.β
      let hαcoe := B.hαcoe
      let hβcoe := B.hβcoe
      let d := B.d
      let WC := B.WC
      let hWC_beta := B.hWC_beta
      let hWC_alpha := B.hWC_alpha
      let hfinβ := B.hfinβ
      let hsepβ := B.hsepβ
      let ζ := B.ζ
      let hζ := B.hζ
      let trace_qExp_proof := B.trace_qExp_proof
      intro xi1 xi2 h1 h2 v
      let L : Ω[XHTop M H (M * ℓ)⁄ℂ] → LaurentSeries ℂ := fun xi =>
        HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
          (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
            (Differential.traceAlong β (v • xi)))
      let R : Ω[XHTop M H (M * ℓ)⁄ℂ] → LaurentSeries ℂ := fun xi =>
        rootSum ζ ℓ ((v : LaurentSeries ℂ) *
          diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) xi) +
          HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
            (diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ)))
              (Differential.pullbackAlong WC.toAlgHom (v • xi)))
      change L (xi1 + xi2) = R (xi1 + xi2)
      have hL : L (xi1 + xi2) = L xi1 + L xi2 := by
        simp only [L, smul_add, map_add, mul_add]
      have hR : R (xi1 + xi2) = R xi1 + R xi2 := by
        simp only [R, smul_add, map_add, mul_add, rootSum_add]
        abel
      have h1v : L xi1 = R xi1 := h1 v
      have h2v : L xi2 = R xi2 := h2 v
      rw [hL, hR, h1v, h2v]


private theorem bridge_MC_zero {ℓ : ℕ} [NeZero ℓ] (B : BridgeData M H ℓ) :
    (bridgeMC B) 0 := by
      let α := B.α
      let β := B.β
      let hαcoe := B.hαcoe
      let hβcoe := B.hβcoe
      let d := B.d
      let WC := B.WC
      let hWC_beta := B.hWC_beta
      let hWC_alpha := B.hWC_alpha
      let hfinβ := B.hfinβ
      let hsepβ := B.hsepβ
      let ζ := B.ζ
      let hζ := B.hζ
      let trace_qExp_proof := B.trace_qExp_proof
      intro v
      simp only [smul_zero, map_zero, mul_zero, rootSum_zero, add_zero]


private theorem bridge_MC_all {ℓ : ℕ} [NeZero ℓ] (B : BridgeData M H ℓ) :
    ∀ xi : Ω[XHTop M H (M * ℓ)⁄ℂ], (bridgeMC B) xi := by
      let α := B.α
      let β := B.β
      let hαcoe := B.hαcoe
      let hβcoe := B.hβcoe
      let d := B.d
      let WC := B.WC
      let hWC_beta := B.hWC_beta
      let hWC_alpha := B.hWC_alpha
      let hfinβ := B.hfinβ
      let hsepβ := B.hsepβ
      let ζ := B.ζ
      let hζ := B.hζ
      let trace_qExp_proof := B.trace_qExp_proof
      intro xi
      let : Algebra (XH M H) (XHTop M H (M * ℓ)) := algebraAlong β
      have : Module.Finite (XH M H) (XHTop M H (M * ℓ)) := hfinβ
      have : Algebra.IsSeparable (XH M H) (XHTop M H (M * ℓ)) := hsepβ
      have : Algebra.FormallyEtale (XH M H) (XHTop M H (M * ℓ)) :=
        Algebra.FormallyEtale.of_isSeparable _ _
      obtain ⟨t, rfl⟩ :=
        (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale
          ℂ (XH M H) (XHTop M H (M * ℓ))).surjective xi
      induction t using TensorProduct.inductionOn with
      | tmul u' eta =>
          rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
            KaehlerDifferential.mapBaseChange_tmul]
          exact bridge_MC_smul B _ (bridge_MC_base B eta) u'
      | add x y hx hy =>
          rw [map_add]
          exact bridge_MC_add B _ _ hx hy


private theorem bridge_key_induction {ℓ : ℕ} [NeZero ℓ] (B : BridgeData M H ℓ) :
    ∀ eta : Ω[XH M H⁄ℂ],
      HahnSeries.C (ℓ : ℂ) *
          qExpand ℂ ℓ
            (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
              (Differential.correspondence B.β B.α eta)) =
        rootSum B.ζ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta) +
          HahnSeries.C (ℓ : ℂ) *
            (HahnSeries.C (ℓ : ℂ) *
              qExpand ℂ ℓ (qExpand ℂ ℓ
                (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                  (Differential.pullbackAlong (diamondAutXH M H B.d).toAlgHom eta)))) := by
      let α := B.α
      let β := B.β
      let hαcoe := B.hαcoe
      let hβcoe := B.hβcoe
      let d := B.d
      let WC := B.WC
      let hWC_beta := B.hWC_beta
      let hWC_alpha := B.hWC_alpha
      let hfinβ := B.hfinβ
      let hsepβ := B.hsepβ
      let ζ := B.ζ
      let hζ := B.hζ
      let trace_qExp_proof := B.trace_qExp_proof
      intro eta
      have key : ∀ eta : Ω[XH M H⁄ℂ],
        eta ∈ Submodule.span (XH M H)
          (Set.range (KaehlerDifferential.D ℂ (XH M H))) →
        ∀ f : XH M H,
          HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
            (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.correspondence B.β B.α (f • eta))) =
          rootSum B.ζ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (f • eta)) +
            HahnSeries.C (ℓ : ℂ) * (HahnSeries.C (ℓ : ℂ) *
              qExpand ℂ ℓ (qExpand ℂ ℓ
                (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.pullbackAlong
                  (diamondAutXH M H B.d).toAlgHom (f • eta))))) := by
        intro eta heta
        induction heta using Submodule.span_induction with
        | mem eta h =>
            obtain ⟨g, rfl⟩ := h
            intro f
            have hM := bridge_MC_all B (KaehlerDifferential.D ℂ (XHTop M H (M * ℓ)) (α g)) (α f)
            have hW2 : diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ)))
                (Differential.pullbackAlong WC.toAlgHom
                  ((α f) • KaehlerDifferential.D ℂ (XHTop M H (M * ℓ)) (α g))) =
                HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
                  (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.pullbackAlong
                    (diamondAutXH M H d).toAlgHom
                    (f • KaehlerDifferential.D ℂ (XH M H) g))) := by
              have e1 : (α f) • KaehlerDifferential.D ℂ (XHTop M H (M * ℓ)) (α g) =
                  Differential.pullbackAlong α
                    (f • KaehlerDifferential.D ℂ (XH M H) g) := by
                rw [Differential.pullbackAlong_smul, Differential.pullbackAlong_D]
              rw [e1, AlgebraicCurve.TraceAtPoints.pullbackAlong_pullbackAlong]
              exact bridge_diffQExp_pullback_W_alpha B
                (f • KaehlerDifferential.D ℂ (XH M H) g)
            have hleft : diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.correspondence β α
                (f • KaehlerDifferential.D ℂ (XH M H) g)) =
                diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.traceAlong β
                  ((α f) • KaehlerDifferential.D ℂ (XHTop M H (M * ℓ)) (α g))) := by
              rw [Differential.correspondence_apply, Differential.pullbackAlong_smul,
                Differential.pullbackAlong_D]
            have hroot : rootSum ζ ℓ
                (((α f : XHTop M H (M * ℓ)) : LaurentSeries ℂ) *
                  diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) (KaehlerDifferential.D ℂ (XHTop M H (M * ℓ)) (α g))) =
                rootSum ζ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (f • KaehlerDifferential.D ℂ (XH M H) g)) := by
              rw [diffQExp_D, diffQExp_smul_D]
              congr 1
              rw [hαcoe f, hαcoe g]
            calc
              HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
                  (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.correspondence β α
                    (f • KaehlerDifferential.D ℂ (XH M H) g))) =
                  HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
                    (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.traceAlong β
                      ((α f) • KaehlerDifferential.D ℂ (XHTop M H (M * ℓ)) (α g)))) := by
                    rw [hleft]
              _ = rootSum ζ ℓ
                    (((α f : XHTop M H (M * ℓ)) : LaurentSeries ℂ) *
                      diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) (KaehlerDifferential.D ℂ (XHTop M H (M * ℓ)) (α g))) +
                    HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
                      (diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) (Differential.pullbackAlong WC.toAlgHom
                        ((α f) • KaehlerDifferential.D ℂ (XHTop M H (M * ℓ)) (α g)))) := hM
              _ = rootSum ζ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                    (f • KaehlerDifferential.D ℂ (XH M H) g)) +
                    HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
                      (diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) (Differential.pullbackAlong WC.toAlgHom
                        ((α f) • KaehlerDifferential.D ℂ (XHTop M H (M * ℓ)) (α g)))) := by
                    rw [hroot]
              _ = rootSum ζ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                    (f • KaehlerDifferential.D ℂ (XH M H) g)) +
                    HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
                      (HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ
                        (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.pullbackAlong
                          (diamondAutXH M H d).toAlgHom
                          (f • KaehlerDifferential.D ℂ (XH M H) g)))) := by
                    rw [hW2]
              _ = rootSum ζ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                    (f • KaehlerDifferential.D ℂ (XH M H) g)) +
                    HahnSeries.C (ℓ : ℂ) *
                      (HahnSeries.C (ℓ : ℂ) * qExpand ℂ ℓ (qExpand ℂ ℓ
                        (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.pullbackAlong
                          (diamondAutXH M H d).toAlgHom
                          (f • KaehlerDifferential.D ℂ (XH M H) g))))) := by
                    rw [map_mul (qExpand ℂ ℓ), qExpand_C]
        | zero =>
            intro f
            simp [rootSum_zero]
        | add x y hx hy ihx ihy =>
            intro f
            have hfs : f • (x + y) = f • x + f • y := smul_add f x y
            have hc : Differential.correspondence β α (f • (x + y)) =
                Differential.correspondence β α (f • x) +
                  Differential.correspondence β α (f • y) := by
              rw [hfs, map_add]
            have hp : Differential.pullbackAlong (diamondAutXH M H d).toAlgHom
                  (f • (x + y)) =
                Differential.pullbackAlong (diamondAutXH M H d).toAlgHom (f • x) +
                  Differential.pullbackAlong (diamondAutXH M H d).toAlgHom (f • y) := by
              rw [hfs, map_add]
            have hL_add : diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.correspondence β α (f • (x + y))) =
                diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.correspondence β α (f • x)) +
                  diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.correspondence β α (f • y)) := by
              rw [hc, map_add]
            have hR_add : rootSum ζ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (f • (x + y))) =
                rootSum ζ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (f • x)) +
                  rootSum ζ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (f • y)) := by
              rw [hfs, map_add, rootSum_add]
            have hP_add : qExpand ℂ ℓ (qExpand ℂ ℓ
                  (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.pullbackAlong (diamondAutXH M H d).toAlgHom
                    (f • (x + y))))) =
                qExpand ℂ ℓ (qExpand ℂ ℓ
                  (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.pullbackAlong (diamondAutXH M H d).toAlgHom
                    (f • x)))) +
                qExpand ℂ ℓ (qExpand ℂ ℓ
                  (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (Differential.pullbackAlong (diamondAutXH M H d).toAlgHom
                    (f • y)))) := by
              rw [hp, map_add (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))), map_add (qExpand ℂ ℓ),
                map_add (qExpand ℂ ℓ)]
            rw [hL_add, map_add (qExpand ℂ ℓ), mul_add, hR_add, hP_add,
              mul_add, mul_add, ihx f, ihy f]
            ring
        | smul a x hx ihx =>
            intro f
            rw [smul_smul]
            exact ihx (f * a)
      have h := key eta (by rw [KaehlerDifferential.span_range_derivation]; trivial) 1
      simpa using h


private structure BridgeDataDvd (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (q : ℕ)
    [NeZero q] where
  α : XH M H →ₐ[ℂ] XHTop M H (M * q)
  β : XH M H →ₐ[ℂ] XHTop M H (M * q)
  hαcoe : ∀ x : XH M H, (α x : LaurentSeries ℂ) = (x : LaurentSeries ℂ)
  hβcoe : ∀ x : XH M H,
    (β x : LaurentSeries ℂ) = qExpand ℂ q (x : LaurentSeries ℂ)
  hfinβ : FiniteAlong ℂ β
  hsepβ : SeparableAlong ℂ β
  ζ : ℂˣ
  hζ : IsPrimitiveRoot (ζ : ℂ) q
  trace_qExp_proof : ∀ v : XHTop M H (M * q),
    (letI := algebraAlong β;
     letI : Module.Finite (XH M H) (XHTop M H (M * q)) := hfinβ;
     qExpand ℂ q
       ((Algebra.trace (XH M H) (XHTop M H (M * q)) v : XH M H) :
         LaurentSeries ℂ)) =
      rootSum ζ q (v : LaurentSeries ℂ)

private theorem bridgeDvd_diffQExp_pullback_beta {q : ℕ} [NeZero q]
    (B : BridgeDataDvd M H q) :
    ∀ eta : Ω[XH M H⁄ℂ],
      diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * q)))
          (Differential.pullbackAlong B.β eta) =
        HahnSeries.C (q : ℂ) * qExpand ℂ q
          (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta) := by
  intro eta
  have h := ModularCurve.diffQExp_pullbackAlong
    (laurentBaseChange ℂ (xHFunctionField M H))
    (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * q)))
    B.β (qExpand ℂ q) (q : ℂ)
    (fun x => by
      change (B.β x : LaurentSeries ℂ) = qExpand ℂ q (x : LaurentSeries ℂ)
      exact B.hβcoe x)
    (fun y => qEuler_qExpand q y) eta
  exact h

private theorem bridgeDvd_twist_fix {q : ℕ} [NeZero q]
    (B : BridgeDataDvd M H q) :
    ∀ (j : ℕ) (z : LaurentSeries ℂ),
      twist (B.ζ ^ j) (HahnSeries.C (q : ℂ) * qExpand ℂ q z) =
        HahnSeries.C (q : ℂ) * qExpand ℂ q z := by
  intro j z
  rw [map_mul, twist_C]
  congr 1
  have hpow : (B.ζ ^ j : ℂˣ) ^ q = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, Units.val_pow_eq_pow_val]
    change ((B.ζ : ℂ) ^ j) ^ q = 1
    rw [← pow_mul, mul_comm, pow_mul, B.hζ.pow_eq_one, one_pow]
  exact twist_qExpand_of_pow_eq_one (B.ζ ^ j) q hpow z

private noncomputable def bridgeDvdMC {q : ℕ} [NeZero q]
    (B : BridgeDataDvd M H q) :
    Ω[XHTop M H (M * q)⁄ℂ] → Prop :=
  let S := laurentBaseChange ℂ (xHFunctionField M H)
  let T := laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * q))
  fun xi => ∀ v : XHTop M H (M * q),
    HahnSeries.C (q : ℂ) * qExpand ℂ q
      (diffQExp S (Differential.traceAlong B.β (v • xi))) =
    rootSum B.ζ q ((v : LaurentSeries ℂ) * diffQExp T xi)

private theorem bridgeDvd_MC_base {q : ℕ} [NeZero q]
    (B : BridgeDataDvd M H q) :
    ∀ eta : Ω[XH M H⁄ℂ],
      (bridgeDvdMC B) (Differential.pullbackAlong B.β eta) := by
  intro eta v
  rw [Differential.traceAlong_smul_pullbackAlong B.β B.hsepβ v eta]
  rw [diffQExp_smul]
  rw [map_mul]
  rw [B.trace_qExp_proof v]
  rw [bridgeDvd_diffQExp_pullback_beta B]
  rw [rootSum_mul_of_fixed B.ζ q (v : LaurentSeries ℂ)
    (HahnSeries.C (q : ℂ) * qExpand ℂ q
      (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta))
    (fun j => bridgeDvd_twist_fix B j _)]
  ring

private theorem bridgeDvd_MC_smul {q : ℕ} [NeZero q]
    (B : BridgeDataDvd M H q) :
    ∀ (xi : Ω[XHTop M H (M * q)⁄ℂ]), (bridgeDvdMC B) xi →
      ∀ u' : XHTop M H (M * q), (bridgeDvdMC B) (u' • xi) := by
  intro xi hxi u' v
  have e1 : v • (u' • xi) = (v * u') • xi := smul_smul v u' xi
  have e2 : (v : LaurentSeries ℂ) *
      diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * q)))
        (u' • xi) =
      ((v * u' : XHTop M H (M * q)) : LaurentSeries ℂ) *
        diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * q))) xi := by
    rw [diffQExp_smul, ← mul_assoc]
    rfl
  rw [e1, e2]
  exact hxi (v * u')

private theorem bridgeDvd_MC_add {q : ℕ} [NeZero q]
    (B : BridgeDataDvd M H q) :
    ∀ (xi1 xi2 : Ω[XHTop M H (M * q)⁄ℂ]),
      (bridgeDvdMC B) xi1 → (bridgeDvdMC B) xi2 →
      (bridgeDvdMC B) (xi1 + xi2) := by
  intro xi1 xi2 h1 h2 v
  let L : Ω[XHTop M H (M * q)⁄ℂ] → LaurentSeries ℂ := fun xi =>
    HahnSeries.C (q : ℂ) * qExpand ℂ q
      (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
        (Differential.traceAlong B.β (v • xi)))
  let R : Ω[XHTop M H (M * q)⁄ℂ] → LaurentSeries ℂ := fun xi =>
    rootSum B.ζ q ((v : LaurentSeries ℂ) *
      diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * q))) xi)
  change L (xi1 + xi2) = R (xi1 + xi2)
  have hL : L (xi1 + xi2) = L xi1 + L xi2 := by
    simp only [L, smul_add, map_add, mul_add]
  have hR : R (xi1 + xi2) = R xi1 + R xi2 := by
    simp only [R, map_add, mul_add, rootSum_add]
  have h1v : L xi1 = R xi1 := h1 v
  have h2v : L xi2 = R xi2 := h2 v
  rw [hL, hR, h1v, h2v]

private theorem bridgeDvd_MC_zero {q : ℕ} [NeZero q]
    (B : BridgeDataDvd M H q) : (bridgeDvdMC B) 0 := by
  intro v
  simp only [smul_zero, map_zero, mul_zero, rootSum_zero]

private theorem bridgeDvd_MC_all {q : ℕ} [NeZero q]
    (B : BridgeDataDvd M H q) :
    ∀ xi : Ω[XHTop M H (M * q)⁄ℂ], (bridgeDvdMC B) xi := by
  intro xi
  let : Algebra (XH M H) (XHTop M H (M * q)) := algebraAlong B.β
  have : Module.Finite (XH M H) (XHTop M H (M * q)) := B.hfinβ
  have : Algebra.IsSeparable (XH M H) (XHTop M H (M * q)) := B.hsepβ
  have : Algebra.FormallyEtale (XH M H) (XHTop M H (M * q)) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  obtain ⟨t, rfl⟩ :=
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale
      ℂ (XH M H) (XHTop M H (M * q))).surjective xi
  induction t using TensorProduct.inductionOn with
  | tmul u' eta =>
      rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul]
      exact bridgeDvd_MC_smul B _ (bridgeDvd_MC_base B eta) u'
  | add x y hx hy =>
      rw [map_add]
      exact bridgeDvd_MC_add B _ _ hx hy

private theorem bridgeDvd_key_induction {q : ℕ} [NeZero q]
    (B : BridgeDataDvd M H q) :
    ∀ eta : Ω[XH M H⁄ℂ],
      HahnSeries.C (q : ℂ) *
          qExpand ℂ q
            (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
              (Differential.correspondence B.β B.α eta)) =
        rootSum B.ζ q (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta) := by
  let α := B.α
  let β := B.β
  let hαcoe := B.hαcoe
  let hfinβ := B.hfinβ
  let hsepβ := B.hsepβ
  let ζ := B.ζ
  intro eta
  have key : ∀ eta : Ω[XH M H⁄ℂ],
      eta ∈ Submodule.span (XH M H)
        (Set.range (KaehlerDifferential.D ℂ (XH M H))) →
      ∀ f : XH M H,
        HahnSeries.C (q : ℂ) * qExpand ℂ q
          (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
            (Differential.correspondence β α (f • eta))) =
        rootSum ζ q
          (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (f • eta)) := by
    intro eta heta
    induction heta using Submodule.span_induction with
    | mem eta h =>
        obtain ⟨g, rfl⟩ := h
        intro f
        have hM := bridgeDvd_MC_all B
          (KaehlerDifferential.D ℂ (XHTop M H (M * q)) (α g)) (α f)
        have hleft : diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
            (Differential.correspondence β α
              (f • KaehlerDifferential.D ℂ (XH M H) g)) =
            diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
              (Differential.traceAlong β
                ((α f) • KaehlerDifferential.D ℂ (XHTop M H (M * q)) (α g))) := by
          rw [Differential.correspondence_apply, Differential.pullbackAlong_smul,
            Differential.pullbackAlong_D]
        have hroot : rootSum ζ q
            (((α f : XHTop M H (M * q)) : LaurentSeries ℂ) *
              diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * q)))
                (KaehlerDifferential.D ℂ (XHTop M H (M * q)) (α g))) =
            rootSum ζ q
              (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                (f • KaehlerDifferential.D ℂ (XH M H) g)) := by
          rw [diffQExp_D, diffQExp_smul_D]
          congr 1
          rw [hαcoe f, hαcoe g]
        calc
          HahnSeries.C (q : ℂ) * qExpand ℂ q
              (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                (Differential.correspondence β α
                  (f • KaehlerDifferential.D ℂ (XH M H) g))) =
              HahnSeries.C (q : ℂ) * qExpand ℂ q
                (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                  (Differential.traceAlong β
                    ((α f) • KaehlerDifferential.D ℂ (XHTop M H (M * q)) (α g)))) := by
                rw [hleft]
          _ = rootSum ζ q
                (((α f : XHTop M H (M * q)) : LaurentSeries ℂ) *
                  diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * q)))
                    (KaehlerDifferential.D ℂ (XHTop M H (M * q)) (α g))) := hM
          _ = rootSum ζ q
                (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                  (f • KaehlerDifferential.D ℂ (XH M H) g)) := by
                rw [hroot]
    | zero =>
        intro f
        simp [rootSum_zero]
    | add x y hx hy ihx ihy =>
        intro f
        have hfs : f • (x + y) = f • x + f • y := smul_add f x y
        have hc : Differential.correspondence β α (f • (x + y)) =
            Differential.correspondence β α (f • x) +
              Differential.correspondence β α (f • y) := by
          rw [hfs, map_add]
        have hL_add : diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
              (Differential.correspondence β α (f • (x + y))) =
            diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                (Differential.correspondence β α (f • x)) +
              diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                (Differential.correspondence β α (f • y)) := by
          rw [hc, map_add]
        have hR_add : rootSum ζ q
              (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                (f • (x + y))) =
            rootSum ζ q
                (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (f • x)) +
              rootSum ζ q
                (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (f • y)) := by
          rw [hfs, map_add, rootSum_add]
        rw [hL_add, map_add (qExpand ℂ q), mul_add, hR_add, ihx f, ihy f]
    | smul a x hx ihx =>
        intro f
        rw [smul_smul]
        exact ihx (f * a)
  have h := key eta (by rw [KaehlerDifferential.span_range_derivation]; trivial) 1
  simpa using h

private noncomputable def heckeLevelWitness_standard
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    HeckeLevelWitness M H ℓ
      (ModularCurve.heckeAlphaHBar ℂ M H ℓ)
      (ModularCurve.heckeBetaHBar ℂ M H ℓ) := by
  classical
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  let α : XH M H →ₐ[ℂ] XHTop M H (M * ℓ) := ModularCurve.heckeAlphaHBar ℂ M H ℓ
  let β : XH M H →ₐ[ℂ] XHTop M H (M * ℓ) := ModularCurve.heckeBetaHBar ℂ M H ℓ
  let d : (ZMod M)ˣ := CohCarrier.unitOfPrimeNotDvd hℓ hℓM
  have h0 : HeckeBetaHDefined M H ℓ :=
    ModularCurve.HeckeInputsHAll.heckeBetaHDefined (M := M) (H := H) (ℓ := ℓ)
  have hExists := exists_algEquiv_atkinLehner_heckeAlphaHBar_heckeBetaHBar M H hℓM
      (heckeDiamondInputsHAll M H)
  let w := Classical.choose hExists
  have hw := Classical.choose_spec hExists
  have hwα := hw.1
  have hwβ := hw.2
  let WQ : ↥(laurentBaseChange (AlgebraicClosure ℚ)
        (xHTopFunctionFieldC ℚ M H (M * ℓ))) ≃ₐ[AlgebraicClosure ℚ]
      ↥(laurentBaseChange (AlgebraicClosure ℚ)
        (xHTopFunctionFieldC ℚ M H (M * ℓ))) := w.symm
  have hWQβ : ∀ y : xHFunctionFieldBar M H,
      WQ (ModularCurve.heckeBetaHBar (AlgebraicClosure ℚ) M H ℓ y) =
        ModularCurve.heckeAlphaHBar (AlgebraicClosure ℚ) M H ℓ y := by
    intro y
    exact w.symm_apply_eq.mpr (hwα y).symm
  have hWQα : ∀ y : xHFunctionFieldBar M H,
      WQ (ModularCurve.heckeAlphaHBar (AlgebraicClosure ℚ) M H ℓ y) =
        ModularCurve.heckeBetaHBar (AlgebraicClosure ℚ) M H ℓ
          (diamondAutHBar M H d⁻¹ y) := by
    intro y
    refine w.symm_apply_eq.mpr ?_
    rw [hwβ]
    have hu : (ZMod.unitOfCoprime ℓ
        ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hℓM) : (ZMod M)ˣ) = d := by
      apply Units.ext
      simp [d, CohCarrier.unitOfPrimeNotDvd]
    rw [hu]
    have hσ : diamondAutHBar M H d (diamondAutHBar M H d⁻¹ y) = y := by
      rw [diamondAutHBar_inv]
      exact AlgEquiv.apply_symm_apply _ y
    rw [hσ]
  let WC : XHTop M H (M * ℓ) ≃ₐ[ℂ] XHTop M H (M * ℓ) :=
    Classical.choose (JHDescent.exists_extend
      (F₀ := xHTopFunctionFieldC ℚ M H (M * ℓ)) WQ)
  have hWCspec : ∀ y : ↥(laurentBaseChange (AlgebraicClosure ℚ)
        (xHTopFunctionFieldC ℚ M H (M * ℓ))),
      WC (JHDescent.phi (xHTopFunctionFieldC ℚ M H (M * ℓ)) y) =
        JHDescent.phi (xHTopFunctionFieldC ℚ M H (M * ℓ)) (WQ y) :=
    Classical.choose_spec (JHDescent.exists_extend
      (F₀ := xHTopFunctionFieldC ℚ M H (M * ℓ)) WQ)
  have hWC_beta_phi : ∀ y : xHFunctionFieldBar M H,
      WC (β (JHDescent.phi (xHFunctionField M H) y)) =
        α (JHDescent.phi (xHFunctionField M H) y) := by
    intro y
    have hβphi := JHDescent.phi_heckeBetaHBar (M := M) (H := H) (ℓ := ℓ) h0 y
    rw [show β (JHDescent.phi (xHFunctionField M H) y) =
      JHDescent.phi (xHTopFunctionFieldC ℚ M H (M * ℓ))
        (ModularCurve.heckeBetaHBar (AlgebraicClosure ℚ) M H ℓ y) from hβphi.symm]
    rw [hWCspec, hWQβ]
    exact JHDescent.phi_heckeAlphaHBar (M := M) (H := H) (ℓ := ℓ) y
  have hWC_beta : ∀ x : XH M H, WC (β x) = α x := by
    have hEq : WC.toAlgHom.comp β = α :=
      algHom_ext_of_agree_phi_bottom M H ℓ (fun y => hWC_beta_phi y)
    intro x
    exact DFunLike.congr_fun hEq x
  have hWC_alpha_phi : ∀ y : xHFunctionFieldBar M H,
      WC (α (JHDescent.phi (xHFunctionField M H) y)) =
        β (diamondAutXH M H d (JHDescent.phi (xHFunctionField M H) y)) := by
    intro y
    have hαphi := JHDescent.phi_heckeAlphaHBar (M := M) (H := H) (ℓ := ℓ) y
    rw [show α (JHDescent.phi (xHFunctionField M H) y) =
      JHDescent.phi (xHTopFunctionFieldC ℚ M H (M * ℓ))
        (ModularCurve.heckeAlphaHBar (AlgebraicClosure ℚ) M H ℓ y) from hαphi.symm]
    rw [hWCspec, hWQα]
    have hβphi := JHDescent.phi_heckeBetaHBar (M := M) (H := H) (ℓ := ℓ) h0
      (diamondAutHBar M H d⁻¹ y)
    rw [hβphi]
    rw [diamondAutXH_spec M H d y]
  have hWC_alpha : ∀ x : XH M H,
      WC (α x) = β (diamondAutXH M H d x) := by
    have hEq : WC.toAlgHom.comp α =
        β.comp (diamondAutXH M H d).toAlgHom :=
      algHom_ext_of_agree_phi_bottom M H ℓ (fun y => hWC_alpha_phi y)
    intro x
    exact DFunLike.congr_fun hEq x
  have hfinβ : FiniteAlong ℂ β := by
    have hrank : AlgebraicCurve.finrankAlong ℂ β = ℓ + 1 := by
      have h := ModularCurve.finrankAlong_heckeBetaHBar ℂ M H ℓ
      change AlgebraicCurve.finrankAlong ℂ
        (ModularCurve.heckeBetaHBar ℂ M H ℓ) = if ℓ ∣ M then ℓ else ℓ + 1 at h
      rw [ite_eq_right hℓM] at h
      exact h
    let : Algebra (XH M H) (XHTop M H (M * ℓ)) := algebraAlong β
    apply Module.finite_of_finrank_pos
    change 0 < AlgebraicCurve.finrankAlong ℂ β
    rw [hrank]
    exact Nat.succ_pos ℓ
  have hβint : β.toRingHom.IsIntegral :=
    ModularCurve.isIntegral_of_finiteAlong β hfinβ
  have hsepβ : SeparableAlong ℂ β :=
    AlgebraicCurve.separableAlong_of_charZero β hβint
  have : NeZero ((ℓ : ℕ) : ℂ) := NeZero.charZero
  let ζc := Classical.choose (HasEnoughRootsOfUnity.exists_primitiveRoot ℂ ℓ)
  have hζc := Classical.choose_spec (HasEnoughRootsOfUnity.exists_primitiveRoot ℂ ℓ)
  let ζ : ℂˣ := Units.mk0 ζc (hζc.ne_zero (NeZero.ne ℓ))
  have hζ : IsPrimitiveRoot (ζ : ℂ) ℓ := hζc
  let emb : Option (Fin ℓ) → (XHTop M H (M * ℓ) →ₐ[ℂ] LaurentSeries ℂ)
    | none => (qExpandAlg ℂ ℓ).comp
        ((topValHom M H ℓ).comp WC.toAlgHom)
    | some j => (twist (ζ ^ (j : ℕ))).comp (topValHom M H ℓ)
  have emb_beta_proof : ∀ (o : Option (Fin ℓ)) (x : XH M H),
      emb o (β x) = qExpand ℂ ℓ (x : LaurentSeries ℂ) := by
    intro o x
    cases o with
    | none =>
        change qExpand ℂ ℓ ((WC (β x) : XHTop M H (M * ℓ)) : LaurentSeries ℂ) =
          qExpand ℂ ℓ (x : LaurentSeries ℂ)
        rw [hWC_beta x]
        rw [ModularCurve.coe_heckeAlphaHBar (L := ℂ) M H ℓ x]
    | some j =>
        change twist (ζ ^ (j : ℕ)) (β x : LaurentSeries ℂ) =
          qExpand ℂ ℓ (x : LaurentSeries ℂ)
        rw [ModularCurve.coe_heckeBetaHBar (L := ℂ) M H ℓ h0 x]
        have hpow : (ζ ^ (j : ℕ) : ℂˣ) ^ ℓ = 1 := by
          apply Units.ext
          rw [Units.val_pow_eq_pow_val, Units.val_one, Units.val_pow_eq_pow_val]
          change ((ζ : ℂ) ^ (j : ℕ)) ^ ℓ = 1
          rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
        exact twist_qExpand_of_pow_eq_one (ζ ^ (j : ℕ)) ℓ hpow (x : LaurentSeries ℂ)
  have hβcoe : ∀ x : XH M H,
      (β x : LaurentSeries ℂ) = qExpand ℂ ℓ (x : LaurentSeries ℂ) :=
    fun x => ModularCurve.coe_heckeBetaHBar (L := ℂ) M H ℓ h0 x
  have hαcoe : ∀ x : XH M H,
      (α x : LaurentSeries ℂ) = (x : LaurentSeries ℂ) :=
    fun x => ModularCurve.coe_heckeAlphaHBar (L := ℂ) M H ℓ x
  have trace_qExp_proof : ∀ v : XHTop M H (M * ℓ),
      (letI := algebraAlong β;
       qExpand ℂ ℓ
         ((Algebra.trace (XH M H) (XHTop M H (M * ℓ)) v : XH M H) :
           LaurentSeries ℂ)) =
      rootSum ζ ℓ (v : LaurentSeries ℂ) + qExpand ℂ ℓ (WC v : LaurentSeries ℂ) := by
    intro v
    let Om := AlgebraicClosure (LaurentSeries ℂ)
    have iota_inj : Function.Injective (algebraMap (LaurentSeries ℂ) Om) :=
      (algebraMap (LaurentSeries ℂ) Om).injective
    let : Algebra (XH M H) Om :=
      ((((algebraMap (LaurentSeries ℂ) Om).comp
          ((algebraMap (XHTop M H (M * ℓ)) (LaurentSeries ℂ)).comp β.toRingHom))).toAlgebra)
    let : Algebra (XH M H) (XHTop M H (M * ℓ)) := algebraAlong β
    have : Module.Finite (XH M H) (XHTop M H (M * ℓ)) := hfinβ
    have : Algebra.IsSeparable (XH M H) (XHTop M H (M * ℓ)) := hsepβ
    let tau (o : Option (Fin ℓ)) : XHTop M H (M * ℓ) →ₐ[XH M H] Om :=
    { toFun := fun w => (algebraMap (LaurentSeries ℂ) Om) (emb o w)
      map_one' := by simp
      map_mul' := fun a b => by simp [map_mul]
      map_zero' := by simp
      map_add' := fun a b => by simp [map_add]
      commutes' := fun x => by
        change (algebraMap (LaurentSeries ℂ) Om) (emb o (β x)) =
          (algebraMap (LaurentSeries ℂ) Om)
            ((β x : XHTop M H (M * ℓ)) : LaurentSeries ℂ)
        rw [emb_beta_proof o x, hβcoe x] }
    have hfinrank : Module.finrank (XH M H) (XHTop M H (M * ℓ)) = ℓ + 1 := by
      have h := ModularCurve.finrankAlong_heckeBetaHBar ℂ M H ℓ
      change AlgebraicCurve.finrankAlong ℂ β = if ℓ ∣ M then ℓ else ℓ + 1 at h
      rw [ite_eq_right hℓM] at h
      exact h
    have hcard : Fintype.card (XHTop M H (M * ℓ) →ₐ[XH M H] Om) = ℓ + 1 := by
      rw [AlgHom.card (XH M H) (XHTop M H (M * ℓ)) Om, hfinrank]
    let x1 : XH M H := cuspJqXH M H
    have hx1coeff : (x1 : LaurentSeries ℂ).coeff (-1) = 1 := by
      change (coeffEmb ℂ jq).coeff (-1) = 1
      exact coeff_coeffEmb_jq_neg_one
    have hnotdvd : ¬ ((ℓ : ℤ) ∣ (-1 : ℤ)) := by
      intro h
      obtain ⟨k, hk⟩ := h
      have h1 : (ℓ : ℤ) ∣ 1 := by
        refine ⟨-k, ?_⟩
        linear_combination -hk
      have h2 : (ℓ : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h1
      exact hℓ.one_lt.ne' (by exact_mod_cast h2)
    have hnone_coeff : ((emb none (α x1) : LaurentSeries ℂ).coeff (-1)) = 0 := by
      change ((qExpandAlg ℂ ℓ) ((topValHom M H ℓ) (WC (α x1)))).coeff (-1) = 0
      rw [qExpandAlg_apply]
      change (qExpand ℂ ℓ ((WC (α x1) : XHTop M H (M * ℓ)) : LaurentSeries ℂ)).coeff (-1) = 0
      rw [hWC_alpha x1]
      rw [hβcoe (diamondAutXH M H d x1)]
      exact qExpand_coeff_of_not_dvd (N := ℓ) (f :=
        qExpand ℂ ℓ ((diamondAutXH M H d x1 : XH M H) : LaurentSeries ℂ)) hnotdvd
    have hsome_coeff : ∀ j : Fin ℓ,
        ((emb (some j) (α x1) : LaurentSeries ℂ).coeff (-1)) =
          (((ζ ^ (j : ℕ))⁻¹ : ℂˣ) : ℂ) := by
      intro j
      change (twist (ζ ^ (j : ℕ)) (α x1 : LaurentSeries ℂ)).coeff (-1) = _
      rw [twist_coeff, zpow_neg_one, hαcoe x1, hx1coeff, mul_one]
    have hinj_tau : Function.Injective tau := by
      intro o1 o2 h
      have h' := congrArg (fun σ : XHTop M H (M * ℓ) →ₐ[XH M H] Om => σ (α x1)) h
      change (algebraMap (LaurentSeries ℂ) Om) (emb o1 (α x1)) =
        (algebraMap (LaurentSeries ℂ) Om) (emb o2 (α x1)) at h'
      have h'' : emb o1 (α x1) = emb o2 (α x1) := iota_inj h'
      rcases o1 with _ | j1 <;> rcases o2 with _ | j2
      · rfl
      · exfalso
        have hc := congrArg (fun z : LaurentSeries ℂ => z.coeff (-1)) h''
        rw [hnone_coeff, hsome_coeff j2] at hc
        have hu : (((ζ ^ (j2 : ℕ))⁻¹ : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
        exact hu hc.symm
      · exfalso
        have hc := congrArg (fun z : LaurentSeries ℂ => z.coeff (-1)) h''
        rw [hnone_coeff, hsome_coeff j1] at hc
        have hu : (((ζ ^ (j1 : ℕ))⁻¹ : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
        exact hu hc
      · have hc := congrArg (fun z : LaurentSeries ℂ => z.coeff (-1)) h''
        rw [hsome_coeff j1, hsome_coeff j2] at hc
        have hcu : (ζ ^ (j1 : ℕ))⁻¹ = (ζ ^ (j2 : ℕ))⁻¹ := by
          apply Units.ext
          exact hc
        have hcu' : (ζ ^ (j1 : ℕ)) = ζ ^ (j2 : ℕ) := by
          rw [← inv_inj]
          exact hcu
        have hv : (ζ : ℂ) ^ (j1 : ℕ) = (ζ : ℂ) ^ (j2 : ℕ) := by
          have := congrArg (fun u : ℂˣ => (u : ℂ)) hcu'
          simpa [Units.val_pow_eq_pow_val] using this
        exact congrArg some (Fin.ext (hζ.pow_inj j1.2 j2.2 hv))
    have hbij : Function.Bijective tau :=
      (Fintype.bijective_iff_injective_and_card tau).mpr
        ⟨hinj_tau, by rw [Fintype.card_option, Fintype.card_fin, hcard]⟩
    have hnone_eval : tau none v =
        (algebraMap (LaurentSeries ℂ) Om) (qExpand ℂ ℓ (WC v : LaurentSeries ℂ)) := by
      simp [tau, emb, topValHom, qExpandAlg_apply]
    have hsome_eval : ∀ j : Fin ℓ, tau (some j) v =
        (algebraMap (LaurentSeries ℂ) Om)
          (twist (ζ ^ (j : ℕ)) (v : LaurentSeries ℂ)) := by
      intro j
      simp [tau, emb, topValHom]
    have halgtrace : (algebraMap (XH M H) Om)
        (Algebra.trace (XH M H) (XHTop M H (M * ℓ)) v) =
        (algebraMap (LaurentSeries ℂ) Om)
          (qExpand ℂ ℓ ((Algebra.trace (XH M H) (XHTop M H (M * ℓ)) v :
            XH M H) : LaurentSeries ℂ)) := by
      change (algebraMap (LaurentSeries ℂ) Om)
          ((β (Algebra.trace (XH M H) (XHTop M H (M * ℓ)) v) :
            XHTop M H (M * ℓ)) : LaurentSeries ℂ) = _
      rw [hβcoe (Algebra.trace (XH M H) (XHTop M H (M * ℓ)) v)]
    apply iota_inj
    rw [← halgtrace]
    rw [trace_eq_sum_embeddings (K := XH M H) (L := XHTop M H (M * ℓ))
      (E := Om) (x := v)]
    rw [← (hbij.sum_comp (fun σ : XHTop M H (M * ℓ) →ₐ[XH M H] Om => σ v))]
    rw [Fintype.sum_option]
    simp only [hnone_eval, hsome_eval]
    rw [rootSum_apply, map_add, map_sum, Finset.sum_range]
    rw [add_comm]
  have key_identity_proof : ∀ eta : Ω[XH M H⁄ℂ],
      HahnSeries.C (ℓ : ℂ) *
          qExpand ℂ ℓ
            (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
              (Differential.correspondence β α eta)) =
        rootSum ζ ℓ (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta) +
          HahnSeries.C (ℓ : ℂ) *
            (HahnSeries.C (ℓ : ℂ) *
              qExpand ℂ ℓ (qExpand ℂ ℓ
                (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
                  (Differential.pullbackAlong (diamondAutXH M H d).toAlgHom eta)))) := by
    let B : BridgeData M H ℓ :=
      { α := α
        β := β
        hαcoe := hαcoe
        hβcoe := hβcoe
        d := d
        WC := WC
        hWC_beta := hWC_beta
        hWC_alpha := hWC_alpha
        hfinβ := hfinβ
        hsepβ := hsepβ
        ζ := ζ
        hζ := hζ
        trace_qExp_proof := trace_qExp_proof }
    exact bridge_key_induction B
  refine
    { ζ := ζ
      hζ := hζ
      W := WC
      diamond := diamondAutXH M H d
      alpha_coe := fun x => ModularCurve.coe_heckeAlphaHBar (L := ℂ) M H ℓ x
      beta_coe := fun x => ModularCurve.coe_heckeBetaHBar (L := ℂ) M H ℓ h0 x
      W_beta := fun x => hWC_beta x
      W_alpha := fun x => hWC_alpha x
      beta_integral := hβint
      beta_finite := hfinβ
      beta_separable := hsepβ
      emb := emb
      emb_none := by
        intro v
        simp [emb, topValHom, qExpandAlg_apply]
      emb_some := by
        intro j v
        simp [emb, topValHom]
      emb_beta := emb_beta_proof
      trace_qExp := trace_qExp_proof
      key_identity := key_identity_proof }

private noncomputable def heckeLevelWitnessDvd_standard
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (q : ℕ) [NeZero q]
    (hq : q.Prime) (hqM : q ∣ M) :
    HeckeLevelWitnessDvd M H q
      (ModularCurve.heckeAlphaHBar ℂ M H q)
      (ModularCurve.heckeBetaHBar ℂ M H q) := by
  classical
  haveI : Fact q.Prime := ⟨hq⟩
  let α : XH M H →ₐ[ℂ] XHTop M H (M * q) := ModularCurve.heckeAlphaHBar ℂ M H q
  let β : XH M H →ₐ[ℂ] XHTop M H (M * q) := ModularCurve.heckeBetaHBar ℂ M H q
  have h0 : HeckeBetaHDefined M H q :=
    ModularCurve.HeckeInputsHAll.heckeBetaHDefined (M := M) (H := H) (ℓ := q)
  have hfinβ : FiniteAlong ℂ β := by
    have hrank : AlgebraicCurve.finrankAlong ℂ β = q := by
      have h := ModularCurve.finrankAlong_heckeBetaHBar ℂ M H q
      change AlgebraicCurve.finrankAlong ℂ β = if q ∣ M then q else q + 1 at h
      rw [ite_eq_left hqM] at h
      exact h
    let : Algebra (XH M H) (XHTop M H (M * q)) := algebraAlong β
    apply Module.finite_of_finrank_pos
    change 0 < AlgebraicCurve.finrankAlong ℂ β
    rw [hrank]
    exact hq.pos
  have hβint : β.toRingHom.IsIntegral :=
    ModularCurve.isIntegral_of_finiteAlong β hfinβ
  have hsepβ : SeparableAlong ℂ β :=
    AlgebraicCurve.separableAlong_of_charZero β hβint
  have : NeZero ((q : ℕ) : ℂ) := NeZero.charZero
  let ζc := Classical.choose (HasEnoughRootsOfUnity.exists_primitiveRoot ℂ q)
  have hζc := Classical.choose_spec (HasEnoughRootsOfUnity.exists_primitiveRoot ℂ q)
  let ζ : ℂˣ := Units.mk0 ζc (hζc.ne_zero (NeZero.ne q))
  have hζ : IsPrimitiveRoot (ζ : ℂ) q := hζc
  let emb : Fin q → (XHTop M H (M * q) →ₐ[ℂ] LaurentSeries ℂ) :=
    fun j => (twist (ζ ^ (j : ℕ))).comp (topValHom M H q)
  have emb_twist_proof : ∀ (j : Fin q) (v : XHTop M H (M * q)),
      emb j v = twist (ζ ^ (j : ℕ)) (v : LaurentSeries ℂ) := by
    intro j v
    simp [emb, topValHom]
  have emb_beta_proof : ∀ (j : Fin q) (x : XH M H),
      emb j (β x) = qExpand ℂ q (x : LaurentSeries ℂ) := by
    intro j x
    change twist (ζ ^ (j : ℕ)) (β x : LaurentSeries ℂ) =
      qExpand ℂ q (x : LaurentSeries ℂ)
    rw [ModularCurve.coe_heckeBetaHBar (L := ℂ) M H q h0 x]
    have hpow : (ζ ^ (j : ℕ) : ℂˣ) ^ q = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one, Units.val_pow_eq_pow_val]
      change ((ζ : ℂ) ^ (j : ℕ)) ^ q = 1
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    exact twist_qExpand_of_pow_eq_one (ζ ^ (j : ℕ)) q hpow (x : LaurentSeries ℂ)
  have hβcoe : ∀ x : XH M H,
      (β x : LaurentSeries ℂ) = qExpand ℂ q (x : LaurentSeries ℂ) :=
    fun x => ModularCurve.coe_heckeBetaHBar (L := ℂ) M H q h0 x
  have hαcoe : ∀ x : XH M H,
      (α x : LaurentSeries ℂ) = (x : LaurentSeries ℂ) :=
    fun x => ModularCurve.coe_heckeAlphaHBar (L := ℂ) M H q x
  have trace_qExp_proof : ∀ v : XHTop M H (M * q),
      (letI := algebraAlong β;
       qExpand ℂ q
         ((Algebra.trace (XH M H) (XHTop M H (M * q)) v : XH M H) :
           LaurentSeries ℂ)) =
      rootSum ζ q (v : LaurentSeries ℂ) := by
    intro v
    let Om := AlgebraicClosure (LaurentSeries ℂ)
    have iota_inj : Function.Injective (algebraMap (LaurentSeries ℂ) Om) :=
      (algebraMap (LaurentSeries ℂ) Om).injective
    let : Algebra (XH M H) Om :=
      ((((algebraMap (LaurentSeries ℂ) Om).comp
          ((algebraMap (XHTop M H (M * q)) (LaurentSeries ℂ)).comp β.toRingHom))).toAlgebra)
    let : Algebra (XH M H) (XHTop M H (M * q)) := algebraAlong β
    have : Module.Finite (XH M H) (XHTop M H (M * q)) := hfinβ
    have : Algebra.IsSeparable (XH M H) (XHTop M H (M * q)) := hsepβ
    let tau (j : Fin q) : XHTop M H (M * q) →ₐ[XH M H] Om :=
    { toFun := fun w => (algebraMap (LaurentSeries ℂ) Om) (emb j w)
      map_one' := by simp
      map_mul' := fun a b => by simp [map_mul]
      map_zero' := by simp
      map_add' := fun a b => by simp [map_add]
      commutes' := fun x => by
        change (algebraMap (LaurentSeries ℂ) Om) (emb j (β x)) =
          (algebraMap (LaurentSeries ℂ) Om)
            ((β x : XHTop M H (M * q)) : LaurentSeries ℂ)
        rw [emb_beta_proof j x, hβcoe x] }
    have hfinrank : Module.finrank (XH M H) (XHTop M H (M * q)) = q := by
      have h := ModularCurve.finrankAlong_heckeBetaHBar ℂ M H q
      change AlgebraicCurve.finrankAlong ℂ β = if q ∣ M then q else q + 1 at h
      rw [ite_eq_left hqM] at h
      exact h
    have hcard : Fintype.card (XHTop M H (M * q) →ₐ[XH M H] Om) = q := by
      rw [AlgHom.card (XH M H) (XHTop M H (M * q)) Om, hfinrank]
    let x1 : XH M H := cuspJqXH M H
    have hx1coeff : (x1 : LaurentSeries ℂ).coeff (-1) = 1 := by
      change (coeffEmb ℂ jq).coeff (-1) = 1
      exact coeff_coeffEmb_jq_neg_one
    have hsome_coeff : ∀ j : Fin q,
        ((emb j (α x1) : LaurentSeries ℂ).coeff (-1)) =
          (((ζ ^ (j : ℕ))⁻¹ : ℂˣ) : ℂ) := by
      intro j
      change (twist (ζ ^ (j : ℕ)) (α x1 : LaurentSeries ℂ)).coeff (-1) = _
      rw [twist_coeff, zpow_neg_one, hαcoe x1, hx1coeff, mul_one]
    have hinj_tau : Function.Injective tau := by
      intro j1 j2 h
      have h' := congrArg (fun σ : XHTop M H (M * q) →ₐ[XH M H] Om => σ (α x1)) h
      change (algebraMap (LaurentSeries ℂ) Om) (emb j1 (α x1)) =
        (algebraMap (LaurentSeries ℂ) Om) (emb j2 (α x1)) at h'
      have h'' : emb j1 (α x1) = emb j2 (α x1) := iota_inj h'
      have hc := congrArg (fun z : LaurentSeries ℂ => z.coeff (-1)) h''
      rw [hsome_coeff j1, hsome_coeff j2] at hc
      have hcu : (ζ ^ (j1 : ℕ))⁻¹ = (ζ ^ (j2 : ℕ))⁻¹ := by
        apply Units.ext
        exact hc
      have hcu' : (ζ ^ (j1 : ℕ)) = ζ ^ (j2 : ℕ) := by
        rw [← inv_inj]
        exact hcu
      have hv : (ζ : ℂ) ^ (j1 : ℕ) = (ζ : ℂ) ^ (j2 : ℕ) := by
        have := congrArg (fun u : ℂˣ => (u : ℂ)) hcu'
        simpa [Units.val_pow_eq_pow_val] using this
      exact Fin.ext (hζ.pow_inj j1.2 j2.2 hv)
    have hbij : Function.Bijective tau :=
      (Fintype.bijective_iff_injective_and_card tau).mpr
        ⟨hinj_tau, by rw [Fintype.card_fin, hcard]⟩
    have hsome_eval : ∀ j : Fin q, tau j v =
        (algebraMap (LaurentSeries ℂ) Om)
          (twist (ζ ^ (j : ℕ)) (v : LaurentSeries ℂ)) := by
      intro j
      simp [tau, emb, topValHom]
    have halgtrace : (algebraMap (XH M H) Om)
        (Algebra.trace (XH M H) (XHTop M H (M * q)) v) =
        (algebraMap (LaurentSeries ℂ) Om)
          (qExpand ℂ q ((Algebra.trace (XH M H) (XHTop M H (M * q)) v :
            XH M H) : LaurentSeries ℂ)) := by
      change (algebraMap (LaurentSeries ℂ) Om)
          ((β (Algebra.trace (XH M H) (XHTop M H (M * q)) v) :
            XHTop M H (M * q)) : LaurentSeries ℂ) = _
      rw [hβcoe (Algebra.trace (XH M H) (XHTop M H (M * q)) v)]
    apply iota_inj
    rw [← halgtrace]
    rw [trace_eq_sum_embeddings (K := XH M H) (L := XHTop M H (M * q))
      (E := Om) (x := v)]
    rw [← (hbij.sum_comp (fun σ : XHTop M H (M * q) →ₐ[XH M H] Om => σ v))]
    simp only [hsome_eval]
    rw [rootSum_apply, map_sum, ← Fin.sum_univ_eq_sum_range
      (fun i => (algebraMap (LaurentSeries ℂ) Om)
        (twist (ζ ^ i) (v : LaurentSeries ℂ)))]
  have key_identity_proof : ∀ eta : Ω[XH M H⁄ℂ],
      HahnSeries.C (q : ℂ) *
          qExpand ℂ q
            (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
              (Differential.correspondence β α eta)) =
        rootSum ζ q (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) eta) := by
    let B : BridgeDataDvd M H q :=
      { α := α
        β := β
        hαcoe := hαcoe
        hβcoe := hβcoe
        hfinβ := hfinβ
        hsepβ := hsepβ
        ζ := ζ
        hζ := hζ
        trace_qExp_proof := trace_qExp_proof }
    exact bridgeDvd_key_induction B
  refine
    { ζ := ζ
      hζ := hζ
      alpha_coe := fun x => ModularCurve.coe_heckeAlphaHBar (L := ℂ) M H q x
      beta_coe := fun x => ModularCurve.coe_heckeBetaHBar (L := ℂ) M H q h0 x
      beta_integral := hβint
      beta_finite := hfinβ
      beta_separable := hsepβ
      emb := emb
      emb_twist := emb_twist_proof
      emb_beta := emb_beta_proof
      trace_qExp := trace_qExp_proof
      key_identity := key_identity_proof }

private theorem diffEquiv_diamond_of_integral
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (d : (ZMod M)ˣ) (f : SH M H)
    (pf : PowerSeries ℤ)
    (hf : IsIntegralQExp (ModularFormClass.modularForm f : UpperHalfPlane → ℂ) pf) :
    ((PeriodDictionary.periodNormalizedEquiv M H (CuspForm.diamondLinH 2 d f) :
        FirstKind (XH M H)) : Ω[XH M H⁄ℂ]) =
      Differential.pullbackAlong (diamondAutXH M H d).toAlgHom
        ((PeriodDictionary.periodNormalizedEquiv M H f : FirstKind (XH M H)) :
          Ω[XH M H⁄ℂ]) := by
  classical
  let S := laurentBaseChange ℂ (xHFunctionField M H)
  let σ := diamondAutXH M H d
  let γ : SL(2, ℤ) := (CohCarrier.gammaLift M d : CongruenceSubgroup.Gamma0 M)
  have hγGL : ((Matrix.SpecialLinearGroup.mapGL ℝ
      (CohCarrier.gammaLift M d : SL(2, ℤ)) : GL (Fin 2) ℝ)) =
      (γ : GL (Fin 2) ℝ) := rfl
  have hcoe : (⇑(CuspForm.diamondLinH 2 d f) : UpperHalfPlane → ℂ) =
      (⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (γ : GL (Fin 2) ℝ) := by
    rw [CuspForm.coe_diamondLinH_apply 2 (CuspForm.stableD M H 2) d f]
    rfl
  have hL : diffQExp S
      ((PeriodDictionary.periodNormalizedEquiv M H (CuspForm.diamondLinH 2 d f) :
        FirstKind (XH M H)) : Ω[XH M H⁄ℂ]) =
      HahnSeries.C PeriodDictionary.periodNormalization *
        qExpForm ((⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (γ : GL (Fin 2) ℝ)) := by
    rw [diffQExp_periodNormalizedEquiv_apply M H (CuspForm.diamondLinH 2 d f)]
    congr 1
    unfold qExpForm
    rw [hcoe]
  obtain ⟨x, hxD, hxq⟩ :=
    CuspFormFirstKind.cuspFormFirstKindEquiv_eq_smul_D_j M H f
  have hEf : ((PeriodDictionary.periodNormalizedEquiv M H f : FirstKind (XH M H)) :
        Ω[XH M H⁄ℂ]) =
      PeriodDictionary.periodNormalization •
        (x • KaehlerDifferential.D ℂ (XH M H) (CuspFormFirstKind.jX M H)) := by
    have hE : ((PeriodDictionary.periodNormalizedEquiv M H f : FirstKind (XH M H)) :
          Ω[XH M H⁄ℂ]) =
        PeriodDictionary.periodNormalization •
          (CuspFormFirstKind.cuspFormFirstKindEquiv M H f : Ω[XH M H⁄ℂ]) := by
      exact congrArg
        (fun y : FirstKind (XH M H) => (y : Ω[XH M H⁄ℂ]))
        (PeriodDictionary.periodNormalizedEquiv_apply M H f)
    rw [hE, hxD]
  have hjXval : (CuspFormFirstKind.jX M H : LaurentSeries ℂ) = jqModC ℂ := rfl
  have hfix : diamondAutXH M H d (CuspFormFirstKind.jX M H) =
      CuspFormFirstKind.jX M H := by
    have h1 : CuspFormFirstKind.jX M H = cuspJqXH M H := by
      apply Subtype.ext
      change jqModC ℂ = coeffEmb ℂ jq
      exact ThetaLJqModCGlue.jqModC_complex_eq_coeffEmb_jq
    rw [h1]
    exact diamondAutXH_fixes_cuspJq M H d
  have hpull : Differential.pullbackAlong (diamondAutXH M H d).toAlgHom
      (PeriodDictionary.periodNormalization •
        (x • KaehlerDifferential.D ℂ (XH M H) (CuspFormFirstKind.jX M H))) =
      PeriodDictionary.periodNormalization •
        ((diamondAutXH M H d x) •
          KaehlerDifferential.D ℂ (XH M H) (CuspFormFirstKind.jX M H)) := by
    rw [map_smul]
    congr 1
    rw [Differential.pullbackAlong_smul, Differential.pullbackAlong_D]
    have hfix' : (diamondAutXH M H d).toAlgHom (CuspFormFirstKind.jX M H) =
        CuspFormFirstKind.jX M H := hfix
    rw [hfix']
    rfl
  have hθ := diamondAutXH_mul_theta_of_integral M H d f pf hf x hxq
  have hR : diffQExp S
      (Differential.pullbackAlong (diamondAutXH M H d).toAlgHom
        ((PeriodDictionary.periodNormalizedEquiv M H f : FirstKind (XH M H)) :
          Ω[XH M H⁄ℂ])) =
      HahnSeries.C PeriodDictionary.periodNormalization *
        qExpForm ((⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (γ : GL (Fin 2) ℝ)) := by
    rw [hEf, hpull]
    rw [← IsScalarTower.algebraMap_smul (R := ℂ)
      (A := laurentBaseChange ℂ (xHFunctionField M H))
      PeriodDictionary.periodNormalization
      ((diamondAutXH M H d x) •
        KaehlerDifferential.D ℂ (XH M H) (CuspFormFirstKind.jX M H))]
    rw [ModularCurve.diffQExp_smul S
      (algebraMap ℂ S PeriodDictionary.periodNormalization)
      ((diamondAutXH M H d x) •
        KaehlerDifferential.D ℂ (XH M H) (CuspFormFirstKind.jX M H))]
    rw [ModularCurve.diffQExp_smul_D]
    have hθ' : ((diamondAutXH M H d x : XH M H) : LaurentSeries ℂ) *
        qEuler ℂ (CuspFormFirstKind.jX M H : LaurentSeries ℂ) =
        qExpForm ((⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (γ : GL (Fin 2) ℝ)) := by
      rw [qEuler_eq_thetaL]
      have h1 : (CuspFormFirstKind.jX M H : LaurentSeries ℂ) = jqModC ℂ := hjXval
      rw [h1]
      exact hθ
    rw [hθ']
    change ((algebraMap ℂ S PeriodDictionary.periodNormalization : XH M H) :
        LaurentSeries ℂ) * _ =
      HahnSeries.C PeriodDictionary.periodNormalization * _
    rw [IntermediateField.coe_algebraMap_apply, algebraMap_laurentSeries_eq_single,
      ← HahnSeries.C_apply]
  apply diffQExp_injective_all M H
  change diffQExp S
      ((PeriodDictionary.periodNormalizedEquiv M H (CuspForm.diamondLinH 2 d f) :
        FirstKind (XH M H)) : Ω[XH M H⁄ℂ]) =
    diffQExp S (Differential.pullbackAlong (diamondAutXH M H d).toAlgHom
      ((PeriodDictionary.periodNormalizedEquiv M H f : FirstKind (XH M H)) :
        Ω[XH M H⁄ℂ]))
  rw [hL, hR]

private theorem finrankAlong_algEquiv_one {F : Type} [Field F] [Algebra ℂ F]
    (σ : F ≃ₐ[ℂ] F) :
    AlgebraicCurve.finrankAlong ℂ (σ : F →ₐ[ℂ] F) = 1 := by
  have hcomp : ((σ.symm : F →ₐ[ℂ] F).comp (σ : F →ₐ[ℂ] F)) = AlgHom.id ℂ F := by
    ext x
    simp
  have h := AlgebraicCurve.finrankAlong_comp (K := ℂ)
    (φ := (σ : F →ₐ[ℂ] F)) (χ := (σ.symm : F →ₐ[ℂ] F))
  rw [hcomp, AlgebraicCurve.finrankAlong_id] at h
  have hdvd : AlgebraicCurve.finrankAlong ℂ (σ : F →ₐ[ℂ] F) ∣ 1 :=
    ⟨AlgebraicCurve.finrankAlong ℂ (σ.symm : F →ₐ[ℂ] F), h⟩
  exact Nat.dvd_one.mp hdvd

private theorem cellPair_pullbackAlong_algEquiv {F : Type} [Field F] [Algebra ℂ F]
    [IsFunctionField ℂ F] [CharZero F] (𝒟 : CellDissection F) (σ : F ≃ₐ[ℂ] F)
    (θ₁ θ₂ : FirstKind F) :
    RiemannSurface.cellPair 𝒟
      ⟨Differential.pullbackAlong (σ : F →ₐ[ℂ] F) (θ₁ : Ω[F⁄ℂ]),
        Differential.CorrespondenceRegular.pullbackAlong_mem (σ : F →ₐ[ℂ] F)
          (RingHom.isIntegral_of_surjective _ σ.surjective)
          (finiteAlong_of_surjective _ σ.surjective)
          (IsFunctionField.exists_transcendental (K := ℂ) (F := F)) θ₁.2⟩
      ⟨Differential.pullbackAlong (σ : F →ₐ[ℂ] F) (θ₂ : Ω[F⁄ℂ]),
        Differential.CorrespondenceRegular.pullbackAlong_mem (σ : F →ₐ[ℂ] F)
          (RingHom.isIntegral_of_surjective _ σ.surjective)
          (finiteAlong_of_surjective _ σ.surjective)
          (IsFunctionField.exists_transcendental (K := ℂ) (F := F)) θ₂.2⟩ =
      RiemannSurface.cellPair 𝒟 θ₁ θ₂ := by
  have hfg := IsFunctionField.exists_transcendental (K := ℂ) (F := F)
  have hF := AlgebraicCurve.chartsRead F
  have hint : (σ : F →ₐ[ℂ] F).toRingHom.IsIntegral :=
    RingHom.isIntegral_of_surjective _ σ.surjective
  have hfin : AlgebraicCurve.FiniteAlong ℂ (σ : F →ₐ[ℂ] F) :=
    finiteAlong_of_surjective _ σ.surjective
  have hsep : AlgebraicCurve.SeparableAlong ℂ (σ : F →ₐ[ℂ] F) :=
    AlgebraicCurve.separableAlong_of_charZero _ hint
  have hdeg : AlgebraicCurve.finrankAlong ℂ (σ : F →ₐ[ℂ] F) = 1 :=
    finrankAlong_algEquiv_one σ
  have h := RiemannSurface.cellPair_pullbackAlong (F := F) (F' := F)
    hfg hF hfg hF (σ : F →ₐ[ℂ] F) hint hfin hsep 𝒟 𝒟 θ₁ θ₂
  rw [hdeg] at h
  simpa using h

private theorem coeff_diffQExp_periodNormalizedEquiv
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (f : SH M H) (n : ℤ) :
    (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
      ((PeriodDictionary.periodNormalizedEquiv M H f : FirstKind (XH M H)) :
        Ω[XH M H⁄ℂ])).coeff n =
      PeriodDictionary.periodNormalization *
        (if 0 ≤ n then
          ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) n.toNat else 0) := by
  rw [diffQExp_periodNormalizedEquiv_apply]
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  congr 1
  unfold qExpForm
  by_cases hn : 0 ≤ n
  · rw [ite_eq_left hn]
    have hcast : n = ((n.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hn).symm
    rw [hcast, HahnSeries.ofPowerSeries_apply_coeff]
    rfl
  · rw [ite_eq_right hn]
    have hneg : n < 0 := lt_of_not_ge hn
    exact ModularCurve.coe_powerSeries_coeff_of_neg
      (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)) hneg

private theorem diamondAutXH_inv (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (d : (ZMod M)ˣ) :
    diamondAutXH M H d⁻¹ = (diamondAutXH M H d)⁻¹ := by
  refine ext_of_agree_phi (F₀ := xHFunctionField M H) (τ := diamondAutXH M H d⁻¹)
    (τ' := (diamondAutXH M H d)⁻¹) ?_
  intro y
  rw [diamondAutXH_spec M H d⁻¹ y, inv_inv]
  let z : XH M H := JHDescent.phi (xHFunctionField M H) (diamondAutHBar M H d y)
  have hz : diamondAutXH M H d z = JHDescent.phi (xHFunctionField M H) y := by
    dsimp [z]
    rw [diamondAutXH_spec M H d (diamondAutHBar M H d y)]
    have hmul := XHDiaMul.diamondAutHBar_mul (M := M) (H := H) d⁻¹ d
    rw [inv_mul_cancel, diamondAutHBar_one] at hmul
    have hy := congrArg
      (fun e : xHFunctionFieldBar M H ≃ₐ[AlgebraicClosure ℚ] xHFunctionFieldBar M H =>
        e y) hmul
    have hy' := congrArg (JHDescent.phi (xHFunctionField M H)) hy.symm
    simpa [z] using hy'
  have hinv : (diamondAutXH M H d)⁻¹ (JHDescent.phi (xHFunctionField M H) y) = z := by
    rw [← hz]
    exact (diamondAutXH M H d).symm_apply_apply z
  exact hinv.symm

private theorem heckeTLinH_eq_of_qExpLaw_local
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (T : SH M H →ₗ[ℂ] SH M H)
    (hTlaw : ∀ (f : SH M H) (n : ℕ),
      (UpperHalfPlane.qExpansion 1 (⇑(T f) : UpperHalfPlane → ℂ)).coeff n =
        (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * ℓ) +
          (ℓ : ℂ) *
            (if ℓ ∣ n then
              (UpperHalfPlane.qExpansion 1
                (⇑(CuspForm.diamondLinH (H := H) 2
                  (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) :
                  UpperHalfPlane → ℂ)).coeff (n / ℓ)
            else 0)) :
    T = CuspForm.heckeTLinH (H := H) 2 hℓ hℓM := by
  apply LinearMap.ext
  intro f
  apply ModularFormClass.eq_of_forall_qCoeff_eq (one_mem_strictPeriods_GammaH M H)
  intro n
  change (UpperHalfPlane.qExpansion 1 (⇑(T f) : UpperHalfPlane → ℂ)).coeff n =
    (UpperHalfPlane.qExpansion 1
      (⇑(CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f) : UpperHalfPlane → ℂ)).coeff n
  rw [hTlaw f n]
  have hlaw := ModularCurve.Hecke.qCoeff_heckeTLinH M H hℓ hℓM f n
  change (UpperHalfPlane.qExpansion 1
      (⇑(CuspForm.heckeTLinH 2 hℓ hℓM f) : UpperHalfPlane → ℂ)).coeff n =
    ((UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * ℓ) +
      (ℓ : ℂ) *
        (if ℓ ∣ n then
          (UpperHalfPlane.qExpansion 1
            (⇑(CuspForm.diamondLinH 2
              (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) : UpperHalfPlane → ℂ)).coeff
            (n / ℓ)
        else 0)) at hlaw
  rw [hlaw]

noncomputable def modularCurveBridgeData : ModularCurveBridgeData M H := by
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
  let E : SH M H ≃ₗ[ℂ] FirstKind (XH M H) := PeriodDictionary.periodNormalizedEquiv M H
  have hEdiamond : ∀ (d : (ZMod M)ˣ) (f : SH M H),
      (E (CuspForm.diamondLinH 2 d f) : Ω[XH M H⁄ℂ]) =
        Differential.pullbackAlong (diamondAutXH M H d).toAlgHom
          (E f : Ω[XH M H⁄ℂ]) := by
    intro d f
    classical
    obtain ⟨n, T, a, ha, hspan⟩ := CuspFormFirstKind.exists_spanning_qCoeff_intCast M H
    let incl : FirstKind (XH M H) →ₗ[ℂ] Ω[XH M H⁄ℂ] :=
      (AlgebraicCurve.regularDifferentials ℂ (XH M H)).subtype
    let L : SH M H →ₗ[ℂ] Ω[XH M H⁄ℂ] :=
      incl.comp (E.toLinearMap.comp (CuspForm.diamondLinH 2 d))
    let R : SH M H →ₗ[ℂ] Ω[XH M H⁄ℂ] :=
      (Differential.pullbackAlong (diamondAutXH M H d).toAlgHom).comp
        (incl.comp E.toLinearMap)
    change L f = R f
    have hLR : L = R := by
      apply LinearMap.ext
      intro g
      have hg : g ∈ Submodule.span ℂ (Set.range T) := by rw [hspan]; trivial
      induction hg using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        let pf : PowerSeries ℤ := PowerSeries.mk (a i)
        have hfint : IsIntegralQExp
            (ModularFormClass.modularForm (T i) : UpperHalfPlane → ℂ) pf := by
          rw [IsIntegralQExp]
          ext m
          rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, eq_intCast]
          change ((a i m : ℤ) : ℂ) =
            ModularFormClass.qCoeff (⇑(T i) : UpperHalfPlane → ℂ) m
          exact (ha i m).symm
        exact diffEquiv_diamond_of_integral M H d (T i) pf hfint
      | zero => simp [L, R]
      | add x y hx hy ihx ihy => simp [L, R, map_add, ihx, ihy]
      | smul c x hx ih => simp [L, R, map_smul, ih]
    exact congrArg (fun φ => φ f) hLR
  have hEhecke : ∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) (f : SH M H),
      (E (CuspForm.heckeTLinH 2 hℓ hℓM f) : Ω[XH M H⁄ℂ]) =
        Differential.traceAlong (ModularCurve.heckeBetaHBar ℂ M H ℓ)
          (Differential.pullbackAlong (ModularCurve.heckeAlphaHBar ℂ M H ℓ)
            (E f : Ω[XH M H⁄ℂ])) := by
    intro ℓ _ hℓ hℓM f
    apply diffQExp_injective_all M H
    ext n
    let d : (ZMod M)ˣ := CohCarrier.unitOfPrimeNotDvd hℓ hℓM
    let w := heckeLevelWitness_standard M H ℓ hℓ hℓM
    have hd : w.diamond = diamondAutXH M H d := rfl
    have hleft := coeff_diffQExp_periodNormalizedEquiv M H
      (CuspForm.heckeTLinH 2 hℓ hℓM f) n
    have hterm1 := coeff_diffQExp_periodNormalizedEquiv M H f (n * ℓ)
    have hterm2 : (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
        (Differential.pullbackAlong (diamondAutXH M H d).toAlgHom
          (E f : Ω[XH M H⁄ℂ]))).coeff (n / ℓ) =
        PeriodDictionary.periodNormalization *
          (if 0 ≤ n / ℓ then
            ModularFormClass.qCoeff
              (⇑(CuspForm.diamondLinH 2 d f) : UpperHalfPlane → ℂ)
              (n / ℓ).toNat else 0) := by
      rw [← hEdiamond d f]
      exact coeff_diffQExp_periodNormalizedEquiv M H
        (CuspForm.diamondLinH 2 d f) (n / ℓ)
    have hc := w.coeff_identity (E f : Ω[XH M H⁄ℂ]) n
    rw [hd] at hc
    rw [hleft]
    change PeriodDictionary.periodNormalization *
        (if 0 ≤ n then
          ModularFormClass.qCoeff
            (⇑(CuspForm.heckeTLinH 2 hℓ hℓM f) : UpperHalfPlane → ℂ)
            n.toNat else 0) =
      (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
        (Differential.correspondence (ModularCurve.heckeBetaHBar ℂ M H ℓ)
          (ModularCurve.heckeAlphaHBar ℂ M H ℓ)
          (E f : Ω[XH M H⁄ℂ]))).coeff n
    rw [hc, hterm1, hterm2]
    by_cases hn : 0 ≤ n
    · have hℓposZ : (0 : ℤ) < (ℓ : ℤ) := by exact_mod_cast hℓ.pos
      have hprod_nonneg : 0 ≤ n * (ℓ : ℤ) := mul_nonneg hn hℓposZ.le
      have hnat : n = ((n.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hn).symm
      have htoNat_mul : (n * (ℓ : ℤ)).toNat = n.toNat * ℓ := by
        conv_lhs => rw [hnat]
        rfl
      rw [ite_eq_left hn, ite_eq_left hprod_nonneg]
      by_cases hdiv : (ℓ : ℤ) ∣ n
      · have hdiv_nat : ℓ ∣ n.toNat := by
          have hdiv' : (ℓ : ℤ) ∣ ((n.toNat : ℕ) : ℤ) := by
            rw [← hnat]
            exact hdiv
          exact Int.natCast_dvd_natCast.mp hdiv'
        have hquot_nonneg : 0 ≤ n / (ℓ : ℤ) := by
          obtain ⟨k, hk⟩ := hdiv
          rw [Int.ediv_eq_of_eq_mul_right (by exact_mod_cast (NeZero.ne ℓ)) hk]
          have hk_nonneg : 0 ≤ k := by
            have hprod_nonneg : 0 ≤ (ℓ : ℤ) * k := by rw [← hk]; exact hn
            exact nonneg_of_mul_nonneg_right hprod_nonneg hℓposZ
          exact hk_nonneg
        have hquot_cast : n / (ℓ : ℤ) = ((n.toNat / ℓ : ℕ) : ℤ) := by
          conv_lhs => rw [hnat]
          exact (Int.natCast_div n.toNat ℓ).symm
        rw [ite_eq_left hdiv, ite_eq_left hquot_nonneg, htoNat_mul, hquot_cast,
          Int.toNat_natCast]
        have hq := ModularCurve.Hecke.qCoeff_heckeTLinH M H hℓ hℓM f n.toNat
        rw [ite_eq_left hdiv_nat] at hq
        rw [hq]
        ring
      · have hdiv_nat : ¬ ℓ ∣ n.toNat := by
          intro h
          apply hdiv
          rw [hnat]
          exact Int.natCast_dvd_natCast.mpr h
        rw [ite_eq_right hdiv]
        have hq := ModularCurve.Hecke.qCoeff_heckeTLinH M H hℓ hℓM f n.toNat
        rw [ite_eq_right hdiv_nat] at hq
        rw [htoNat_mul]
        rw [hq]
        ring
    · have hneg : n < 0 := lt_of_not_ge hn
      have hℓposZ : (0 : ℤ) < (ℓ : ℤ) := by exact_mod_cast hℓ.pos
      have hprod_neg : n * (ℓ : ℤ) < 0 := by nlinarith
      have hquot_neg : n / (ℓ : ℤ) < 0 := by
        change n.ediv (ℓ : ℤ) < 0
        rw [Int.ediv_of_neg_of_pos hneg hℓposZ]
        have hnonneg : 0 ≤ (-n - 1) / (ℓ : ℤ) :=
          Int.ediv_nonneg (by omega) hℓposZ.le
        omega
      have hnot : ¬ 0 ≤ n / (ℓ : ℤ) := not_le.mpr hquot_neg
      rw [ite_eq_right hn, ite_eq_right (not_le.mpr hprod_neg)]
      by_cases hdiv : (ℓ : ℤ) ∣ n
      · rw [ite_eq_left hdiv, ite_eq_right hnot]
        simp
      · rw [ite_eq_right hdiv]
        simp
  have hfgXH := IsFunctionField.exists_transcendental (K := ℂ) (F := XH M H)
  have hFXH := AlgebraicCurve.chartsRead (XH M H)
  let P₀ : Place ℂ (XH M H) :=
    Classical.choice (inferInstance : Nonempty (Place ℂ (XH M H)))
  let 𝒟 : CellDissection (XH M H) :=
    Classical.choose
      (AlgebraicCurve.exists_cellDissection (XH M H) hfgXH hFXH P₀ ∅)
  let hpair : FirstKind (XH M H) → FirstKind (XH M H) → ℂ :=
    fun θ₁ θ₂ => RiemannSurface.cellPair 𝒟 θ₁ θ₂
  have hUnitary :
      ∀ (d : (ZMod M)ˣ) (f₁ f₂ : SH M H),
        hpair (E (CuspForm.diamondLinH 2 d f₁))
            (E (CuspForm.diamondLinH 2 d f₂)) =
          hpair (E f₁) (E f₂) := by
    intro d f₁ f₂
    haveI hchar : CharZero (XH M H) :=
      charZero_of_injective_algebraMap (algebraMap ℂ (XH M H)).injective
    let σ : XH M H ≃ₐ[ℂ] XH M H := diamondAutXH M H d
    let pb : FirstKind (XH M H) → FirstKind (XH M H) := fun θ =>
      ⟨Differential.pullbackAlong σ.toAlgHom (θ : Ω[XH M H⁄ℂ]),
        Differential.CorrespondenceRegular.pullbackAlong_mem σ.toAlgHom
          (RingHom.isIntegral_of_surjective _ σ.surjective)
          (finiteAlong_of_surjective _ σ.surjective)
          hfgXH θ.2⟩
    have h1 : E (CuspForm.diamondLinH 2 d f₁) = pb (E f₁) := by
      apply Subtype.ext
      exact hEdiamond d f₁
    have h2 : E (CuspForm.diamondLinH 2 d f₂) = pb (E f₂) := by
      apply Subtype.ext
      exact hEdiamond d f₂
    change RiemannSurface.cellPair 𝒟
        (E (CuspForm.diamondLinH 2 d f₁))
        (E (CuspForm.diamondLinH 2 d f₂)) =
      RiemannSurface.cellPair 𝒟 (E f₁) (E f₂)
    rw [h1, h2]
    have hscale := cellPair_pullbackAlong_algEquiv (F := XH M H) 𝒟 σ (E f₁) (E f₂)
    convert hscale using 2
  have hAdjoint :
      ∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
        (T : SH M H →ₗ[ℂ] SH M H),
        (∀ (f : SH M H) (n : ℕ),
          (UpperHalfPlane.qExpansion 1 (⇑(T f) : UpperHalfPlane → ℂ)).coeff n =
            (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * ℓ) +
              (ℓ : ℂ) *
                (if ℓ ∣ n then
                  (UpperHalfPlane.qExpansion 1
                    (⇑(CuspForm.diamondLinH (H := H) 2
                      (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) :
                      UpperHalfPlane → ℂ)).coeff (n / ℓ)
                else 0)) →
        ∀ (f₁ f₂ : SH M H),
          hpair (E (T f₁)) (E f₂) =
            hpair (E f₁)
              (E (T (CuspForm.diamondLinH (H := H) 2
                (CohCarrier.unitOfPrimeNotDvd hℓ hℓM)⁻¹ f₂))) := by
    intro ℓ _ hℓ hℓM T hTlaw f₁ f₂
    have hTeq : T = CuspForm.heckeTLinH (H := H) 2 hℓ hℓM :=
      heckeTLinH_eq_of_qExpLaw_local M H hℓ hℓM T hTlaw
    rw [hTeq]
    let d : (ZMod M)ˣ := CohCarrier.unitOfPrimeNotDvd hℓ hℓM
    let α : XH M H →ₐ[ℂ] XHTop M H (M * ℓ) := ModularCurve.heckeAlphaHBar ℂ M H ℓ
    let β : XH M H →ₐ[ℂ] XHTop M H (M * ℓ) := ModularCurve.heckeBetaHBar ℂ M H ℓ
    let w := heckeLevelWitness_standard M H ℓ hℓ hℓM
    have hd : w.diamond = diamondAutXH M H d := rfl
    obtain ⟨h0, hαint, hβint, hP, hfinα, hFI, hN⟩ :=
      ModularCurve.heckeInputsHAlong ℂ M H ℓ
    have hαint' : α.toRingHom.IsIntegral := hαint
    have hfinα' : AlgebraicCurve.FiniteAlong ℂ α := hfinα
    haveI htopFF : IsFunctionField ℂ (XHTop M H (M * ℓ)) :=
      ⟨ModularCurve.exists_transcendental_XHTop M H ℓ⟩
    haveI htopChar : CharZero (XHTop M H (M * ℓ)) :=
      charZero_of_injective_algebraMap
        (algebraMap ℂ (XHTop M H (M * ℓ))).injective
    have hfgTop := IsFunctionField.exists_transcendental (K := ℂ)
      (F := XHTop M H (M * ℓ))
    have hFTop := AlgebraicCurve.chartsRead (XHTop M H (M * ℓ))
    let P₁ : Place ℂ (XHTop M H (M * ℓ)) :=
      Classical.choice (inferInstance : Nonempty (Place ℂ (XHTop M H (M * ℓ))))
    let 𝒟' : CellDissection (XHTop M H (M * ℓ)) :=
      Classical.choose
        (AlgebraicCurve.exists_cellDissection (XHTop M H (M * ℓ)) hfgTop hFTop P₁ ∅)
    let pbα : FirstKind (XH M H) → FirstKind (XHTop M H (M * ℓ)) := fun θ =>
      ⟨Differential.pullbackAlong α (θ : Ω[XH M H⁄ℂ]),
        Differential.CorrespondenceRegular.pullbackAlong_mem α hαint' hfinα' hfgXH θ.2⟩
    let pbβ : FirstKind (XH M H) → FirstKind (XHTop M H (M * ℓ)) := fun θ =>
      ⟨Differential.pullbackAlong β (θ : Ω[XH M H⁄ℂ]),
        Differential.CorrespondenceRegular.pullbackAlong_mem β
          w.beta_integral w.beta_finite hfgXH θ.2⟩
    let trβ : FirstKind (XHTop M H (M * ℓ)) → FirstKind (XH M H) := fun v =>
      ⟨Differential.traceAlong β (v : Ω[XHTop M H (M * ℓ)⁄ℂ]),
        Differential.CorrespondenceRegular.traceAlong_mem β
          w.beta_integral hfgTop v.2⟩
    let Dinv : XH M H ≃ₐ[ℂ] XH M H := (diamondAutXH M H d).symm
    let pbDinv : FirstKind (XH M H) → FirstKind (XH M H) := fun θ =>
      ⟨Differential.pullbackAlong (Dinv : XH M H →ₐ[ℂ] XH M H) (θ : Ω[XH M H⁄ℂ]),
        Differential.CorrespondenceRegular.pullbackAlong_mem (Dinv : XH M H →ₐ[ℂ] XH M H)
          (RingHom.isIntegral_of_surjective _ Dinv.surjective)
          (finiteAlong_of_surjective _ Dinv.surjective)
          hfgXH θ.2⟩
    let W : XHTop M H (M * ℓ) ≃ₐ[ℂ] XHTop M H (M * ℓ) := w.W
    let pbW : FirstKind (XHTop M H (M * ℓ)) → FirstKind (XHTop M H (M * ℓ)) := fun v =>
      ⟨Differential.pullbackAlong (W.symm : XHTop M H (M * ℓ) →ₐ[ℂ] XHTop M H (M * ℓ))
          (v : Ω[XHTop M H (M * ℓ)⁄ℂ]),
        Differential.CorrespondenceRegular.pullbackAlong_mem
          (W.symm : XHTop M H (M * ℓ) →ₐ[ℂ] XHTop M H (M * ℓ))
          (RingHom.isIntegral_of_surjective _ W.symm.surjective)
          (finiteAlong_of_surjective _ W.symm.surjective)
          hfgTop v.2⟩
    have htr_adj : ∀ (v : FirstKind (XHTop M H (M * ℓ))) (θ : FirstKind (XH M H)),
        RiemannSurface.cellPair 𝒟 (trβ v) θ =
          RiemannSurface.cellPair 𝒟' v (pbβ θ) := by
      intro v θ
      convert RiemannSurface.cellPair_traceAlong_left hfgXH hFXH hfgTop hFTop
        β w.beta_integral w.beta_finite w.beta_separable 𝒟 𝒟' v θ using 2
    have hW_unit : ∀ v₁ v₂ : FirstKind (XHTop M H (M * ℓ)),
        RiemannSurface.cellPair 𝒟' (pbW v₁) (pbW v₂) =
          RiemannSurface.cellPair 𝒟' v₁ v₂ := by
      intro v₁ v₂
      convert cellPair_pullbackAlong_algEquiv (F := XHTop M H (M * ℓ))
        𝒟' W.symm v₁ v₂ using 2
    have hWα : (W.symm : XHTop M H (M * ℓ) →ₐ[ℂ] XHTop M H (M * ℓ)).comp α = β := by
      apply AlgHom.ext
      intro x
      change W.symm (α x) = β x
      rw [← w.W_beta x, AlgEquiv.symm_apply_apply]
    have hWβ : (W.symm : XHTop M H (M * ℓ) →ₐ[ℂ] XHTop M H (M * ℓ)).comp β =
        α.comp Dinv.toAlgHom := by
      apply AlgHom.ext
      intro x
      change W.symm (β x) = α (Dinv x)
      have h := w.W_alpha (Dinv x)
      rw [hd] at h
      have hD : diamondAutXH M H d (Dinv x) = x :=
        (diamondAutXH M H d).apply_symm_apply x
      rw [hD] at h
      rw [← h, AlgEquiv.symm_apply_apply]
    have hpbWα : ∀ θ : FirstKind (XH M H), pbW (pbα θ) = pbβ θ := by
      intro θ
      apply Subtype.ext
      change Differential.pullbackAlong
          (W.symm : XHTop M H (M * ℓ) →ₐ[ℂ] XHTop M H (M * ℓ))
          (Differential.pullbackAlong α (θ : Ω[XH M H⁄ℂ])) =
        Differential.pullbackAlong β (θ : Ω[XH M H⁄ℂ])
      rw [AlgebraicCurve.TraceAtPoints.pullbackAlong_pullbackAlong
        α (W.symm : XHTop M H (M * ℓ) →ₐ[ℂ] XHTop M H (M * ℓ)), hWα]
    have hpbWβ : ∀ θ : FirstKind (XH M H),
        pbW (pbβ θ) = pbα (pbDinv θ) := by
      intro θ
      apply Subtype.ext
      change Differential.pullbackAlong
          (W.symm : XHTop M H (M * ℓ) →ₐ[ℂ] XHTop M H (M * ℓ))
          (Differential.pullbackAlong β (θ : Ω[XH M H⁄ℂ])) =
        Differential.pullbackAlong α
          (Differential.pullbackAlong (Dinv : XH M H →ₐ[ℂ] XH M H)
            (θ : Ω[XH M H⁄ℂ]))
      rw [AlgebraicCurve.TraceAtPoints.pullbackAlong_pullbackAlong
          β (W.symm : XHTop M H (M * ℓ) →ₐ[ℂ] XHTop M H (M * ℓ)),
        AlgebraicCurve.TraceAtPoints.pullbackAlong_pullbackAlong
          (Dinv : XH M H →ₐ[ℂ] XH M H) α]
      rw [hWβ]
    have hEdinv : E (CuspForm.diamondLinH 2 d⁻¹ f₂) =
        pbDinv (E f₂) := by
      apply Subtype.ext
      have h := hEdiamond d⁻¹ f₂
      rw [diamondAutXH_inv M H d] at h
      exact h
    let θ₁ : FirstKind (XH M H) := E f₁
    let θ₂ : FirstKind (XH M H) := E f₂
    have hE1 : E (CuspForm.heckeTLinH 2 hℓ hℓM f₁) = trβ (pbα θ₁) := by
      apply Subtype.ext
      change (E (CuspForm.heckeTLinH 2 hℓ hℓM f₁) : Ω[XH M H⁄ℂ]) =
        Differential.traceAlong β
          (Differential.pullbackAlong α (E f₁ : Ω[XH M H⁄ℂ]))
      exact hEhecke ℓ hℓ hℓM f₁
    have hE2 : E (CuspForm.heckeTLinH 2 hℓ hℓM
          (CuspForm.diamondLinH 2 d⁻¹ f₂)) =
        trβ (pbα (pbDinv θ₂)) := by
      apply Subtype.ext
      change (E (CuspForm.heckeTLinH 2 hℓ hℓM
          (CuspForm.diamondLinH 2 d⁻¹ f₂)) : Ω[XH M H⁄ℂ]) =
        Differential.traceAlong β
          (Differential.pullbackAlong α
            (Differential.pullbackAlong (Dinv : XH M H →ₐ[ℂ] XH M H)
              (E f₂ : Ω[XH M H⁄ℂ])))
      rw [hEhecke ℓ hℓ hℓM (CuspForm.diamondLinH 2 d⁻¹ f₂)]
      have h2 := congrArg
        (fun x : FirstKind (XH M H) => (x : Ω[XH M H⁄ℂ])) hEdinv
      rw [h2]
    change hpair (E (CuspForm.heckeTLinH 2 hℓ hℓM f₁)) (E f₂) =
      hpair (E f₁) (E (CuspForm.heckeTLinH 2 hℓ hℓM
        (CuspForm.diamondLinH 2 d⁻¹ f₂)))
    rw [hE1, hE2]
    change RiemannSurface.cellPair 𝒟 (trβ (pbα θ₁)) θ₂ =
      RiemannSurface.cellPair 𝒟 θ₁ (trβ (pbα (pbDinv θ₂)))
    have hB :
        RiemannSurface.cellPair 𝒟' (pbα θ₁) (pbβ θ₂) =
          RiemannSurface.cellPair 𝒟' (pbβ θ₁) (pbα (pbDinv θ₂)) := by
      have h := hW_unit (pbα θ₁) (pbβ θ₂)
      rw [hpbWα θ₁, hpbWβ θ₂] at h
      exact h.symm
    have hC :
        RiemannSurface.cellPair 𝒟' (pbβ θ₁) (pbα (pbDinv θ₂)) =
          RiemannSurface.cellPair 𝒟 θ₁ (trβ (pbα (pbDinv θ₂))) := by
      let v : FirstKind (XHTop M H (M * ℓ)) := pbα (pbDinv θ₂)
      calc
        RiemannSurface.cellPair 𝒟' (pbβ θ₁) v =
            starRingEnd ℂ (RiemannSurface.cellPair 𝒟' v (pbβ θ₁)) :=
          RiemannSurface.cellPair_conj_symm 𝒟' v (pbβ θ₁)
        _ = starRingEnd ℂ (RiemannSurface.cellPair 𝒟 (trβ v) θ₁) := by
          rw [htr_adj v θ₁]
        _ = RiemannSurface.cellPair 𝒟 θ₁ (trβ v) :=
          (RiemannSurface.cellPair_conj_symm 𝒟 (trβ v) θ₁).symm
    have hstep1 := htr_adj (pbα θ₁) θ₂
    exact hstep1.trans (hB.trans hC)
  refine
    { diffEquiv := E
      diffQExp_diffEquiv := ?_
      ordDifferential_cuspInfty_of_diffQExp_eq_zero := ?_
      diamondOp := fun d => CuspForm.diamondLinH 2 d
      diamondOp_qExpansion := ?_
      diamondAut := fun d => diamondAutXH M H d
      diamondAut_fixes_cuspJq := ?_
      diffEquiv_diamond := hEdiamond
      heckeLevelWitness := ?_
      heckeLevelWitness_diamond := ?_
      heckeLevelWitnessDvd := ?_
      hermitianPair := hpair
      hermitianPair_add_left := ?_
      hermitianPair_smul_left := ?_
      hermitianPair_conj_symm := ?_
      hermitianPair_self_nonneg := ?_
      hermitianPair_eq_zero_of_self_eq_zero := ?_
      hermitianPair_diamond_unitary := hUnitary
      hermitianPair_heckeT_adjoint := hAdjoint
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
  · intro d
    exact diamondAutXH_fixes_cuspJq M H d
  · intro ℓ _ hℓ hℓM α β hα hβ
    classical
    let w := heckeLevelWitness_standard M H ℓ hℓ hℓM
    have h0 : HeckeBetaHDefined M H ℓ :=
      ModularCurve.HeckeInputsHAll.heckeBetaHDefined (M := M) (H := H) (ℓ := ℓ)
    have hαeq : α = ModularCurve.heckeAlphaHBar ℂ M H ℓ := by
      apply AlgHom.ext
      intro x
      apply Subtype.ext
      rw [show (α x : LaurentSeries ℂ) = (x : LaurentSeries ℂ) from hα x]
      exact (ModularCurve.coe_heckeAlphaHBar (L := ℂ) M H ℓ x).symm
    have hβeq : β = ModularCurve.heckeBetaHBar ℂ M H ℓ := by
      apply AlgHom.ext
      intro x
      apply Subtype.ext
      rw [show (β x : LaurentSeries ℂ) = qExpand ℂ ℓ (x : LaurentSeries ℂ) from hβ x]
      exact (ModularCurve.coe_heckeBetaHBar (L := ℂ) M H ℓ h0 x).symm
    refine
      { w with
        alpha_coe := hα
        beta_coe := hβ
        W_beta := ?_
        W_alpha := ?_
        beta_integral := ?_
        beta_finite := ?_
        beta_separable := ?_
        emb_beta := ?_
        trace_qExp := ?_
        key_identity := ?_ }
    · intro x
      rw [hβeq, hαeq]
      exact w.W_beta x
    · intro x
      rw [hβeq, hαeq]
      exact w.W_alpha x
    · rw [hβeq]
      exact w.beta_integral
    · rw [hβeq]
      exact w.beta_finite
    · rw [hβeq]
      exact w.beta_separable
    · intro o x
      rw [hβeq]
      exact w.emb_beta o x
    · rw [hβeq]
      exact w.trace_qExp
    · rw [hαeq, hβeq]
      exact w.key_identity
  · intro ℓ _ hℓ hℓM α β hα hβ
    rfl
  · intro q _ hq hqM α β hα hβ
    classical
    let w := heckeLevelWitnessDvd_standard M H q hq hqM
    have h0 : HeckeBetaHDefined M H q :=
      ModularCurve.HeckeInputsHAll.heckeBetaHDefined (M := M) (H := H) (ℓ := q)
    have hαeq : α = ModularCurve.heckeAlphaHBar ℂ M H q := by
      apply AlgHom.ext
      intro x
      apply Subtype.ext
      rw [show (α x : LaurentSeries ℂ) = (x : LaurentSeries ℂ) from hα x]
      exact (ModularCurve.coe_heckeAlphaHBar (L := ℂ) M H q x).symm
    have hβeq : β = ModularCurve.heckeBetaHBar ℂ M H q := by
      apply AlgHom.ext
      intro x
      apply Subtype.ext
      rw [show (β x : LaurentSeries ℂ) = qExpand ℂ q (x : LaurentSeries ℂ) from hβ x]
      exact (ModularCurve.coe_heckeBetaHBar (L := ℂ) M H q h0 x).symm
    refine
      { w with
        alpha_coe := hα
        beta_coe := hβ
        beta_integral := ?_
        beta_finite := ?_
        beta_separable := ?_
        emb_beta := ?_
        trace_qExp := ?_
        key_identity := ?_ }
    · rw [hβeq]
      exact w.beta_integral
    · rw [hβeq]
      exact w.beta_finite
    · rw [hβeq]
      exact w.beta_separable
    · intro j x
      rw [hβeq]
      exact w.emb_beta j x
    · rw [hβeq]
      exact w.trace_qExp
    · rw [hαeq, hβeq]
      exact w.key_identity
  · intro θ₁ θ₁' θ₂
    exact RiemannSurface.cellPair_add_left hfgXH hFXH 𝒟 θ₁ θ₁' θ₂
  · intro c θ₁ θ₂
    exact RiemannSurface.cellPair_smul_left hfgXH hFXH 𝒟 c θ₁ θ₂
  · intro θ₁ θ₂
    exact RiemannSurface.cellPair_conj_symm 𝒟 θ₁ θ₂
  · intro θ
    exact RiemannSurface.cellPair_self_nonneg 𝒟 θ
  · intro θ hzero
    exact RiemannSurface.eq_zero_of_cellPair_self_eq_zero hfgXH hFXH 𝒟 θ hzero
  · simpa [E] using
      (PeriodLatticeComparison.periodNormalizedEquiv_map_periodLattice_eq (M := M) (H := H) D)
  · exact RiemannSurface.LineBundle.riemannRoch_ofDivisor

end ModularCurve

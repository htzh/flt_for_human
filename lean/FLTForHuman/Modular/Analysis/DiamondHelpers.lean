/-
# `X_H(M)` diamond-automorphism analytic helpers

The analytic/`ℍ`-side helpers behind `Modular/Interface/DiamondDictionary.lean`:
the lift of the `ℚ̄`-diamond automorphism to `ℂ`, the weight-14 ratio construction
(`E4H`, `E6H`, `DeltaH`, `G14H`, `F14H`, `slash_F14H`, `qExpansionLaurentSeries`), and the
`diffEquiv`/diamond pull-back compatibility.

This module is part of `FLTForHuman/Modular/Analysis/`.  Consumers in
`FLTForHuman/Hecke/` must go through `FLTForHuman/Modular/Interface/`.
-/
module

public import FLTForHuman.Modular.Interface.CuspOrder
public import FLTForHuman.ModularForms.Defs.GammaHHecke
public import FLTForHuman.ModularCurve.XH.JHDescent
public import FLTForHuman.ModularCurve.XH.PrincipalClosure
public import FLTForHuman.ModularCurve.XH.Inputs
public import FLTForHuman.ModularCurve.HeckeDiamondCommute
public import FLTForHuman.ModularCurve.Period.CuspFormFirstKind
public import FLTForHuman.ModularCurve.Analytic.JqInverseIntegral
public import FLTForHuman.ModularCurve.Defs.TateFormal
public import FLTForHuman.ModularCurve.X1.FunctionField
public import FLTForHuman.ModularCurve.X1.FunctionFieldDegree
public import FLTForHuman.ModularCurve.X1.IntegralityJqNModC
public import FLTForHuman.AlgebraicCurve.Differential.AutTrace
public import FLTForHuman.ModularCurve.XH.CuspExpansionSlash
public import FLTForHuman.ModularCurve.Period.PeriodDictionary
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.SimpleGraph.Init

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve
open scoped Manifold ContDiff Topology MatrixGroups ModularForm

namespace ModularCurve

open scoped JHDescent

/-- Canonical, high-priority `Algebra K ↥A` instance.  Imported private instances
keyed on concrete carriers (`XHHeckeCommute.algebra_KK`/`algebra_KT`/`algebra_KT'`) are
picked over the generic mathlib candidate and do not match the instances frozen in
earlier modules' definitions; pinning the generic one here avoids the resulting
definitional-equality blowup on `laurentBaseChange`. -/
private local instance (priority := 10000) algebra_canon {K L : Type*} [Field K] [Field L]
    [Algebra K L] (A : IntermediateField K L) : Algebra K ↥A :=
  @SubalgebraClass.toAlgebra (IntermediateField K L) K L _ _ _ _ _ _ A

/-- The matching canonical `Semiring ↥A` instance for `algebra_canon`. -/
private local instance (priority := 10000) semiring_canon {K L : Type*} [Field K] [Field L]
    [Algebra K L] (A : IntermediateField K L) : Semiring ↥A :=
  @CommSemiring.toSemiring ↥A
    (@SubsemiringClass.toCommSemiring (IntermediateField K L) A L _ _ _)

/-- The chosen lift of a `ℚ̄`-automorphism of the `X_H(M)` function field to `ℂ`. -/
noncomputable def diamondAutomorphismLift (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (σ : xHFunctionFieldBar M H ≃ₐ[AlgebraicClosure ℚ] xHFunctionFieldBar M H) :
    XH M H ≃ₐ[ℂ] XH M H :=
  Classical.choose (JHDescent.exists_extend (F₀ := xHFunctionField M H) σ)

theorem diamondAutomorphismLift_spec (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (σ : xHFunctionFieldBar M H ≃ₐ[AlgebraicClosure ℚ] xHFunctionFieldBar M H) :
    ∀ y : xHFunctionFieldBar M H,
      diamondAutomorphismLift M H σ (JHDescent.phi (xHFunctionField M H) y) =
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

theorem diamondAutHBar_inv (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (d : (ZMod M)ˣ) :
    diamondAutHBar M H (d⁻¹) = (diamondAutHBar M H d)⁻¹ := by
  have hmul := XHDiaMul.diamondAutHBar_mul (M := M) (H := H) d d⁻¹
  rw [mul_inv_cancel, diamondAutHBar_one] at hmul
  exact eq_inv_of_mul_eq_one_right hmul.symm

/-- The complex diamond automorphism, obtained by lifting the inverse of
`diamondAutHBar` (equivalently, lifting `diamondAutHBar` at `d⁻¹`). -/
noncomputable def diamondAutXH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (d : (ZMod M)ˣ) : XH M H ≃ₐ[ℂ] XH M H :=
  diamondAutomorphismLift M H (diamondAutHBar M H d⁻¹)

theorem diamondAutXH_spec (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (d : (ZMod M)ˣ) :
    ∀ y : xHFunctionFieldBar M H,
      diamondAutXH M H d (JHDescent.phi (xHFunctionField M H) y) =
        JHDescent.phi (xHFunctionField M H) (diamondAutHBar M H d⁻¹ y) :=
  diamondAutomorphismLift_spec M H (diamondAutHBar M H d⁻¹)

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

noncomputable def qExpansionLaurentSeries (F : UpperHalfPlane → ℂ) : LaurentSeries ℂ :=
  HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 F)

private lemma qExpForm_mul (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {k₁ k₂ : ℤ} (F : ModularForm (GammaHGL M H) k₁) (G : ModularForm (GammaHGL M H) k₂) :
    qExpansionLaurentSeries ((⇑F * ⇑G : UpperHalfPlane → ℂ)) = qExpansionLaurentSeries F * qExpansionLaurentSeries G := by
  unfold qExpansionLaurentSeries
  rw [ModularForm.qExpansion_mul_coe one_pos
    (one_mem_strictPeriods_GammaH M H) F G, map_mul]

private lemma qExpForm_isIntegral {F : UpperHalfPlane → ℂ} {p : PowerSeries ℤ}
    (h : IsIntegralQExp F p) : qExpansionLaurentSeries F = intSeriesC ℂ p := by
  rw [qExpansionLaurentSeries, ← h]
  rfl

private lemma qExpForm_E4H_ne_zero (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    qExpansionLaurentSeries (E4H M H : UpperHalfPlane → ℂ) ≠ 0 := by
  rw [qExpForm_isIntegral (isIntegralQExp_E4H M H)]
  intro h
  have hp : eisenstein4 = 0 := (intSeriesC_eq_zero_iff ℂ eisenstein4).mp h
  have hc := congrArg PowerSeries.constantCoeff hp
  simp [constantCoeff_eisenstein4] at hc

private lemma qExpForm_E6H_ne_zero (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    qExpansionLaurentSeries (E6H M H : UpperHalfPlane → ℂ) ≠ 0 := by
  rw [qExpForm_isIntegral (isIntegralQExp_E6H M H)]
  intro h
  have hp : eisenstein6 = 0 := (intSeriesC_eq_zero_iff ℂ eisenstein6).mp h
  have hc := congrArg PowerSeries.constantCoeff hp
  simp [constantCoeff_eisenstein6] at hc

private lemma qExpForm_DeltaH_ne_zero (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    qExpansionLaurentSeries (DeltaH M H : UpperHalfPlane → ℂ) ≠ 0 := by
  have h := qExpForm_isIntegral (isIntegralQExp_DeltaH M H)
  rw [h]
  exact FIdxRat.intSeriesC_PΔ_ne_zero ℂ

private lemma thetaL_jqModC_mul_DeltaH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    thetaL ℂ (jqModC ℂ) * qExpansionLaurentSeries (DeltaH M H : UpperHalfPlane → ℂ) =
      -(qExpansionLaurentSeries (E4H M H : UpperHalfPlane → ℂ) ^ 2 *
        qExpansionLaurentSeries (E6H M H : UpperHalfPlane → ℂ)) := by
  rw [ThetaLJqModCGlue.jqModC_complex_eq_coeffEmb_jq]
  have h := IsIntegralAdjoinCoeffEmbJqInv.thetaL_coeffEmb_jq_mul
  simpa [qExpansionLaurentSeries, IsIntegralAdjoinCoeffEmbJqInv.qL, DeltaH, E4H, E6H,
    ModularCurve.coe_restrictForm] using h

private lemma x_of_cuspFormFirstKind_eq_ratio (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (f : SH M H) (x : XH M H)
    (hxq : (x : LaurentSeries ℂ) * thetaL ℂ (jqModC ℂ) =
      qExpansionLaurentSeries (⇑f : UpperHalfPlane → ℂ)) :
    (x : LaurentSeries ℂ) =
      -(qExpansionLaurentSeries (⇑f : UpperHalfPlane → ℂ) *
          qExpansionLaurentSeries (DeltaH M H : UpperHalfPlane → ℂ)) /
        (qExpansionLaurentSeries (E4H M H : UpperHalfPlane → ℂ) ^ 2 *
          qExpansionLaurentSeries (E6H M H : UpperHalfPlane → ℂ)) := by
  have hθ : thetaL ℂ (jqModC ℂ) ≠ 0 :=
    OmegaGammaHCharZeroProof.thetaL_jqModC_ne_zero (L := ℂ)
  have hE4 := qExpForm_E4H_ne_zero M H
  have hE6 := qExpForm_E6H_ne_zero M H
  have hG : qExpansionLaurentSeries (E4H M H : UpperHalfPlane → ℂ) ^ 2 *
      qExpansionLaurentSeries (E6H M H : UpperHalfPlane → ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hE4) hE6
  have hθΔ := thetaL_jqModC_mul_DeltaH M H
  have hxdiv : (x : LaurentSeries ℂ) = qExpansionLaurentSeries (⇑f) / thetaL ℂ (jqModC ℂ) := by
    rw [eq_div_iff hθ]
    exact hxq
  rw [hxdiv]
  rw [div_eq_div_iff hθ hG]
  -- goal: qExpansionLaurentSeries f * (E4^2 E6) = -(qExpansionLaurentSeries f * Delta) * theta
  have hGneg : qExpansionLaurentSeries (E4H M H : UpperHalfPlane → ℂ) ^ 2 *
      qExpansionLaurentSeries (E6H M H : UpperHalfPlane → ℂ) =
        -(thetaL ℂ (jqModC ℂ) * qExpansionLaurentSeries (DeltaH M H : UpperHalfPlane → ℂ)) := by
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
    qExpansionLaurentSeries (⇑(F.pow n) : UpperHalfPlane → ℂ) =
      qExpansionLaurentSeries (⇑F : UpperHalfPlane → ℂ) ^ n := by
  unfold qExpansionLaurentSeries
  rw [ModularForm.qExpansion_pow one_pos (one_mem_strictPeriods_GammaH M H) F n, map_pow]

private lemma ratioEl_val (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {k : ℤ}
    (F G : ModularForm (GammaHGL M H) k) (pf pg : PowerSeries ℤ)
    (hF : IsIntegralQExp (F : UpperHalfPlane → ℂ) pf)
    (hG : IsIntegralQExp (G : UpperHalfPlane → ℂ) pg)
    (hG0 : intSeriesC ℚ pg ≠ 0) :
    ((⟨coeffEmb ℂ (intSeriesC ℚ pf / intSeriesC ℚ pg),
        coeffEmb_mem_laurentBaseChange ℂ
          (div_mem_qExpFunctionFieldC F G hF hG hG0)⟩ : XH M H) : LaurentSeries ℂ) =
      qExpansionLaurentSeries (F : UpperHalfPlane → ℂ) / qExpansionLaurentSeries (G : UpperHalfPlane → ℂ) := by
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

theorem diffQExp_periodNormalizedEquiv_apply
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (f : SH M H) :
    diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
      ((PeriodDictionary.periodNormalizedEquiv M H f : FirstKind (XH M H)) :
        Ω[XH M H⁄ℂ]) =
      HahnSeries.C PeriodDictionary.periodNormalization *
        qExpansionLaurentSeries (⇑f : UpperHalfPlane → ℂ) := by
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

theorem diamondAutXH_mul_theta_of_integral
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (d : (ZMod M)ˣ) (f : SH M H) (pf : PowerSeries ℤ)
    (hf : IsIntegralQExp (ModularFormClass.modularForm f : UpperHalfPlane → ℂ) pf)
    (x : XH M H)
    (hxq : (x : LaurentSeries ℂ) * thetaL ℂ (jqModC ℂ) =
      qExpansionLaurentSeries (⇑f : UpperHalfPlane → ℂ)) :
    ((diamondAutXH M H d x : XH M H) : LaurentSeries ℂ) * thetaL ℂ (jqModC ℂ) =
      qExpansionLaurentSeries ((⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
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
  have hFq : qExpansionLaurentSeries (F : UpperHalfPlane → ℂ) =
      qExpansionLaurentSeries (⇑f : UpperHalfPlane → ℂ) *
        qExpansionLaurentSeries (DeltaH M H : UpperHalfPlane → ℂ) := by
    change qExpansionLaurentSeries (((⇑(ModularFormClass.modularForm f) : UpperHalfPlane → ℂ) *
      ⇑(DeltaH M H)) : UpperHalfPlane → ℂ) = _
    rw [qExpForm_mul M H (ModularFormClass.modularForm f) (DeltaH M H)]
    rfl
  have hGq : qExpansionLaurentSeries (G : UpperHalfPlane → ℂ) =
      qExpansionLaurentSeries (E4H M H : UpperHalfPlane → ℂ) ^ 2 *
        qExpansionLaurentSeries (E6H M H : UpperHalfPlane → ℂ) := by
    change qExpansionLaurentSeries ((⇑((E4H M H).pow 2) * ⇑(E6H M H)) : UpperHalfPlane → ℂ) = _
    rw [qExpForm_mul M H ((E4H M H).pow 2) (E6H M H), qExpForm_pow M H (E4H M H) 2]
  have hratio_val :
      ((⟨coeffEmb ℂ (intSeriesC ℚ (pf * pΔ) / intSeriesC ℚ pG),
        coeffEmb_mem_laurentBaseChange ℂ
          (div_mem_qExpFunctionFieldC F G hpF hpG hpG0)⟩ : XH M H) : LaurentSeries ℂ) =
        qExpansionLaurentSeries (F : UpperHalfPlane → ℂ) / qExpansionLaurentSeries (G : UpperHalfPlane → ℂ) :=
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
      qExpansionLaurentSeries (G : UpperHalfPlane → ℂ) =
      qExpansionLaurentSeries ((⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (gamma : GL (Fin 2) ℝ)) *
        qExpansionLaurentSeries (DeltaH M H : UpperHalfPlane → ℂ) := by
    have h0 : coeffMap (algebraMap ℚ ℂ) y *
        qExpansionLaurentSeries ((⇑G : UpperHalfPlane → ℂ) ∣[(14 : ℤ)] (gamma : GL (Fin 2) ℝ)) =
        qExpansionLaurentSeries ((⇑F : UpperHalfPlane → ℂ) ∣[(14 : ℤ)] (gamma : GL (Fin 2) ℝ)) := by
      simpa [qExpansionLaurentSeries] using hq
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
    change coeffMap (algebraMap ℚ ℂ) y * qExpansionLaurentSeries (G : UpperHalfPlane → ℂ) =
      qExpansionLaurentSeries ((⇑(ModularFormClass.modularForm f) : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        (gamma : GL (Fin 2) ℝ)) * qExpansionLaurentSeries (DeltaH M H : UpperHalfPlane → ℂ)
    rw [← hfun] at h0
    exact h0
  have hG_eq : qExpansionLaurentSeries (E4H M H : UpperHalfPlane → ℂ) ^ 2 *
      qExpansionLaurentSeries (E6H M H : UpperHalfPlane → ℂ) =
      -(thetaL ℂ (jqModC ℂ) *
        qExpansionLaurentSeries (DeltaH M H : UpperHalfPlane → ℂ)) := by
    rw [thetaL_jqModC_mul_DeltaH M H, neg_neg]
  have hDne : qExpansionLaurentSeries (DeltaH M H : UpperHalfPlane → ℂ) ≠ 0 :=
    qExpForm_DeltaH_ne_zero M H
  have hcancel : (-(coeffMap (algebraMap ℚ ℂ) y * thetaL ℂ (jqModC ℂ))) *
      qExpansionLaurentSeries (DeltaH M H : UpperHalfPlane → ℂ) =
      qExpansionLaurentSeries ((⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (gamma : GL (Fin 2) ℝ)) *
        qExpansionLaurentSeries (DeltaH M H : UpperHalfPlane → ℂ) := by
    calc
      (-(coeffMap (algebraMap ℚ ℂ) y * thetaL ℂ (jqModC ℂ))) *
          qExpansionLaurentSeries (DeltaH M H : UpperHalfPlane → ℂ) =
          coeffMap (algebraMap ℚ ℂ) y *
            (-(thetaL ℂ (jqModC ℂ) *
              qExpansionLaurentSeries (DeltaH M H : UpperHalfPlane → ℂ))) := by ring
      _ = coeffMap (algebraMap ℚ ℂ) y * (qExpansionLaurentSeries (E4H M H : UpperHalfPlane → ℂ) ^ 2 *
            qExpansionLaurentSeries (E6H M H : UpperHalfPlane → ℂ)) := by rw [← hG_eq]
      _ = coeffMap (algebraMap ℚ ℂ) y * qExpansionLaurentSeries (G : UpperHalfPlane → ℂ) := by rw [← hGq]
      _ = _ := hq_form
  have hfinal : -(coeffMap (algebraMap ℚ ℂ) y * thetaL ℂ (jqModC ℂ)) =
      qExpansionLaurentSeries ((⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (gamma : GL (Fin 2) ℝ)) :=
    mul_right_cancel₀ hDne hcancel
  rw [hsig_val]
  calc
    (-coeffMap (algebraMap ℚ ℂ) y) * thetaL ℂ (jqModC ℂ) =
        -((coeffMap (algebraMap ℚ ℂ) y) * thetaL ℂ (jqModC ℂ)) := by ring
    _ = qExpansionLaurentSeries ((⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (gamma : GL (Fin 2) ℝ)) := hfinal

private theorem jq_mem_xHInstance (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    jq ∈ xHFunctionField M H := by
  have hmem : jqModC ℚ ∈ intFormRatiosC ℚ (CohCarrier.GammaH M H) :=
    jqModC_mem_intFormRatiosC ℚ (CohCarrier.GammaH M H)
  have hmem' : jq ∈ intFormRatiosC ℚ (CohCarrier.GammaH M H) := by
    rwa [jqModC_rat] at hmem
  have h := intFormRatiosC_subset ℚ (CohCarrier.GammaH M H) hmem'
  simpa [xHFunctionField, xHFunctionFieldC] using h

theorem diamondAutXH_fixes_cuspJq (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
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

theorem diffEquiv_diamond_of_integral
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
        qExpansionLaurentSeries ((⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (γ : GL (Fin 2) ℝ)) := by
    rw [diffQExp_periodNormalizedEquiv_apply M H (CuspForm.diamondLinH 2 d f)]
    congr 1
    unfold qExpansionLaurentSeries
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
        qExpansionLaurentSeries ((⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (γ : GL (Fin 2) ℝ)) := by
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
        qExpansionLaurentSeries ((⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (γ : GL (Fin 2) ℝ)) := by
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


theorem diamondAutXH_inv (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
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

end ModularCurve

end

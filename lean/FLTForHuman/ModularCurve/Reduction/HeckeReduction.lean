/-
  The two Hecke-reduction headlines for the good-reduction Eichler--Shimura congruence:
  `ModularCurve.reductionQExpModL_gammaH_heckeOperatorHAlong` and
  `ModularCurve.reductionQExpModL_gamma1_heckeOperatorOneBar`.

  Transcribed from the pinned FLT `aa2d8b3` `Theorems/` and `P2M/Sol/S_` files for the
  two rows; the shared engines live in `HeckeReductionPrelude.lean` and
  `Gamma1ReductionPrelude.lean`, and the genus-equality producer in `GenusEquality.lean`.
  The pin's `set_option` caps/suppressions are not transcribed.

  spec-pin: Theorems/Thm_ModularCurve_reductionQExpModL_gammaH_heckeOperatorHAlong.lean
  spec-pin: P2M/Sol/S_ModularCurve_reductionQExpModL_gammaH_heckeOperatorHAlong.lean
  spec-pin: Theorems/Thm_ModularCurve_reductionQExpModL_gamma1_heckeOperatorOneBar.lean
  spec-pin: P2M/Sol/S_ModularCurve_reductionQExpModL_gamma1_heckeOperatorOneBar.lean
-/
module

public import FLTForHuman.ModularCurve.Reduction.HeckeReductionPrelude
public import FLTForHuman.ModularCurve.Reduction.Gamma1ReductionPrelude
public import FLTForHuman.ModularCurve.QExpNaturality.GenusEquality
public import Mathlib.Tactic
public import FLTForHuman.ModularCurve.XH.PrincipalClosure

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve ModularCurve HahnSeries IntermediateField CongruenceSubgroup CohCarrier
open scoped MatrixGroups

namespace ModularCurve

open ESGammaHSol ES1SolReduction

theorem reductionQExpModL_gammaH_heckeOperatorHAlong (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    [CharP (IsLocalRing.ResidueField A) ℓ]
    (hin : ModularCurve.HeckeDiamondInputsHAll M H)
    (h : ModularCurve.ReductionInputsQExpModL A (CohCarrier.GammaH M H))
    (z : ModularCurve.JH M H) :
    ModularCurve.reductionQExpModL A (CohCarrier.GammaH M H)
        (ModularCurve.heckeOperatorHAlong (AlgebraicClosure ℚ) M H ℓ z) =
      ModularCurve.qExpFrobeniusPushforwardModL (IsLocalRing.ResidueField A)
          (CohCarrier.GammaH M H) ℓ
          (ModularCurve.reductionQExpModL A (CohCarrier.GammaH M H)
            (ModularCurve.diamondHBar M H
              (ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hℓM)) z))
        + ModularCurve.qExpFrobeniusPullbackModL (IsLocalRing.ResidueField A)
            (CohCarrier.GammaH M H) ℓ
            (ModularCurve.reductionQExpModL A (CohCarrier.GammaH M H) z) := by

  obtain ⟨h0, hα, hβ, hP, hfin, hFI, hN⟩ := hin.heckeInputsHAlong ℓ Fact.out
  have := hP
  have : IsAlgClosed (IsLocalRing.ResidueField A) := ValuationSubring.isAlgClosed_residueField A
  have hF : ∃ x : qExpFunctionFieldC (IsLocalRing.ResidueField A) (CohCarrier.GammaH M H),
      Transcendental (IsLocalRing.ResidueField A) x ∧
        FiniteDimensional (IntermediateField.adjoin (IsLocalRing.ResidueField A)
          ({x} : Set (qExpFunctionFieldC (IsLocalRing.ResidueField A) (CohCarrier.GammaH M H))))
          (qExpFunctionFieldC (IsLocalRing.ResidueField A) (CohCarrier.GammaH M H)) :=
    (ModularCurve.exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd M H hℓM A hA).1
  obtain ⟨⟨hPk, hfin', hFI', hN'⟩, hrank⟩ :=
    ModularCurve.qExpFrobeniusInputsModL_and_finrankAlong_of_transcendental (IsLocalRing.ResidueField A)
      (ℓ := ℓ) (CohCarrier.GammaH M H) hF
  have := hPk

  obtain ⟨D, rfl⟩ := Pic0.mk_surjective z
  have hcorr : ∀ D' : Divisor.degZero (K := AlgebraicClosure ℚ) (F := xHFunctionFieldBar M H),
      (Pic0.correspondence (heckeBetaHBar (AlgebraicClosure ℚ) M H ℓ)
        (heckeAlphaHBar (AlgebraicClosure ℚ) M H ℓ) hβ hα hFI hfin hN) (Pic0.mk D') =
        Pic0.mk (Pic0.degZeroCorrespondence (heckeBetaHBar (AlgebraicClosure ℚ) M H ℓ)
          (heckeAlphaHBar (AlgebraicClosure ℚ) M H ℓ) hβ hα hFI D') := fun D' => rfl
  rw [heckeOperatorHAlong_eq h0 hα hβ hFI hfin hN, heckePic0HBar, hcorr,
    diamondHBar_apply, SemilinearAut.pic0_smul_mk]
  have hred : ∀ D' : Divisor.degZero (K := AlgebraicClosure ℚ) (F := xHFunctionFieldBar M H),
      reductionQExpModL A (CohCarrier.GammaH M H) (Pic0.mk D') =
        Pic0.mk (laurentReductionDegZero (placeReductionQExpModL h)
          (isPlaceReductionQExpModL_placeReductionQExpModL h).1 D') :=
    fun D' => reductionQExpModL_mk h D'
  erw [hred, hred, hred]
  rw [qExpFrobeniusPushforwardModL_mk hfin' hFI' hN', qExpFrobeniusPullbackModL_mk hfin' hFI' hN',
    ← Pic0.mk_add]
  refine congrArg Pic0.mk (Subtype.ext ?_)

  exact divisor_identity hℓM hin (isPlaceReductionQExpModL_placeReductionQExpModL h) hα hβ hfin hN hfin' hN'
    hrank (ModularCurve.principal_le_closure_divisor_laurentIntegral_diamondAutHBar M H hℓM A hA hin _)
    (jH_divisible M H) D.2

theorem reductionQExpModL_gamma1_heckeOperatorOneBar (M : ℕ) [NeZero M]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    [CharP (IsLocalRing.ResidueField A) ℓ]
    (hin : ModularCurve.HeckeDiamondInputsAll M)
    (h : ModularCurve.ReductionInputsQExpModL A (CongruenceSubgroup.Gamma1 M))
    (z : ModularCurve.JOne M) :
    ModularCurve.reductionQExpModL A (CongruenceSubgroup.Gamma1 M)
        (ModularCurve.heckeOperatorOneBar M ⟨ℓ, Fact.out⟩ z) =
      ModularCurve.qExpFrobeniusPushforwardModL (IsLocalRing.ResidueField A)
          (CongruenceSubgroup.Gamma1 M) ℓ
          (ModularCurve.reductionQExpModL A (CongruenceSubgroup.Gamma1 M)
            (ModularCurve.diamondOneBar M ℓ z))
        + ModularCurve.qExpFrobeniusPullbackModL (IsLocalRing.ResidueField A)
            (CongruenceSubgroup.Gamma1 M) ℓ
            (ModularCurve.reductionQExpModL A (CongruenceSubgroup.Gamma1 M) z) := by
  have hcop : ℓ.Coprime M := (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hℓM
  have hin1 : HeckeInputsOneAlong (AlgebraicClosure ℚ) M ℓ := hin.1 ⟨ℓ, Fact.out⟩
  have hinH : HeckeInputsHAlong (AlgebraicClosure ℚ) M ⊥ ℓ :=
    (ModularCurve.heckeDiamondInputsHAll M ⊥).heckeInputsHAlong ℓ Fact.out
  have key : ∀ (hΓ : ReductionInputsQExpModL A (CohCarrier.GammaH M ⊥)) (w : JH M ⊥),
      ESRel A (CohCarrier.GammaH M ⊥) ℓ
        (fun w : JH M ⊥ => heckeOperatorHAlong (AlgebraicClosure ℚ) M ⊥ ℓ w)
        (fun w : JH M ⊥ =>
          SemilinearAut.ofAlgAut (diamondAutHBar M ⊥ (ZMod.unitOfCoprime ℓ hcop)) • w) w :=
    fun hΓ w => ModularCurve.reductionQExpModL_gammaH_heckeOperatorHAlong M ⊥ hℓM A hA
      (ModularCurve.heckeDiamondInputsHAll M ⊥) hΓ w
  have hT : HEq (fun w : JH M ⊥ => heckeOperatorHAlong (AlgebraicClosure ℚ) M ⊥ ℓ w)
      (fun z : JOne M => heckeOperatorOneAlong (AlgebraicClosure ℚ) M ℓ z) :=
    heckeOperator_heq (AlgebraicClosure ℚ) M ℓ hinH hin1
  have hδ : HEq (fun w : JH M ⊥ =>
        SemilinearAut.ofAlgAut (diamondAutHBar M ⊥ (ZMod.unitOfCoprime ℓ hcop)) • w)
      (fun z : JOne M => SemilinearAut.ofAlgAut (diamondAutBar M ℓ) • z) :=
    smul_heq (GammaH_bot M) _ _ (diamondAut_heq hin hcop)
  exact esRel_transport A ℓ (GammaH_bot M) hT hδ key h z

end ModularCurve

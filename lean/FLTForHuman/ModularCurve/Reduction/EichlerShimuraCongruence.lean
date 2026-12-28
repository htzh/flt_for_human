/-
  The two WP1 Eichler--Shimura congruence headlines assembled over the landed
  good-reduction engines, genus equality and Hecke-reduction rows:
  `ModularCurve.rep_tateModule_jOne_eq_self_of_mem_inertiaSubgroupIn` and
  `ModularCurve.frobeniusQuadratic_tateModule_jOne`.

  Transcribed from the pinned FLT `aa2d8b3` `Theorems/` and `P2M/Sol/S_` files for the
  two rows, together with the independent helper draft
  (`lean/tmp/wo-wp1-congruence/Draft.lean`); the pin's `set_option` caps are not
  transcribed.

  spec-pin: Theorems/Thm_ModularCurve_rep_tateModule_jOne_eq_self_of_mem_inertiaSubgroupIn.lean
  spec-pin: P2M/Sol/S_ModularCurve_rep_tateModule_jOne_eq_self_of_mem_inertiaSubgroupIn.lean
  spec-pin: Theorems/Thm_ModularCurve_frobeniusQuadratic_tateModule_jOne.lean
  spec-pin: P2M/Sol/S_ModularCurve_frobeniusQuadratic_tateModule_jOne.lean
-/
import FLTForHuman.AlgebraicCurve.Genus.ConstantReductionTorsion
import FLTForHuman.AlgebraicCurve.ConstantReductionCorrespondence
import FLTForHuman.AlgebraicCurve.Pic0.DivisibilityGeneral
import FLTForHuman.Elliptic.TorsionZMod
import FLTForHuman.Elliptic.TateModule
import FLTForHuman.ModularCurve.Reduction.JHGalois
import FLTForHuman.ModularCurve.Reduction.QExpModL
import FLTForHuman.ModularCurve.Reduction.HeckeReduction
import FLTForHuman.ModularCurve.Reduction.QExpTorsionInjective
import FLTForHuman.ModularCurve.Frobenius.QExpModL
import FLTForHuman.ModularCurve.QExpNaturality.GenusEquality
import FLTForHuman.ModularCurve.X1.Pic0Correspondence
import FLTForHuman.ModularCurve.X1.HeckeModule
import FLTForHuman.ModularCurve.X1.TorsionDefinedOver
import FLTForHuman.ModularCurve.HeckeDiamondCommute
import FLTForHuman.ModularCurve.TateModuleFiniteness
import FLTForHuman.WeierstrassCurve.Reduction.ReduceHomSurjective
import FLTForHuman.WeierstrassCurve.Reduction.InertiaReduction
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open AlgebraicCurve CohCarrier CongruenceSubgroup

namespace ModularCurve

section Commute

variable {L : Type*} [Field L] [Algebra ℚ L] {F₀ : IntermediateField ℚ (LaurentSeries ℚ)}

/-- The conjugate of a base-change automorphism by an arithmetic automorphism. -/
def conjAlgHom (σ : L ≃ₐ[ℚ] L) (τ : laurentBaseChange L F₀ ≃ₐ[L] laurentBaseChange L F₀) :
    laurentBaseChange L F₀ →ₐ[L] laurentBaseChange L F₀ :=
  { (((arithmeticRingAut F₀ σ.symm).trans (τ : laurentBaseChange L F₀ ≃+* laurentBaseChange L F₀)).trans
      (arithmeticRingAut F₀ σ)).toRingHom with
    commutes' := fun c => by
      show arithmeticRingAut F₀ σ (τ (arithmeticRingAut F₀ σ.symm (algebraMap L _ c))) = algebraMap L _ c
      rw [arithmeticRingAut_algebraMap, AlgEquiv.commutes, arithmeticRingAut_algebraMap,
        AlgEquiv.apply_symm_apply] }

theorem conjAlgHom_apply (σ : L ≃ₐ[ℚ] L) (τ : laurentBaseChange L F₀ ≃ₐ[L] laurentBaseChange L F₀)
    (x : laurentBaseChange L F₀) :
    conjAlgHom σ τ x = arithmeticRingAut F₀ σ (τ (arithmeticRingAut F₀ σ.symm x)) :=
  rfl

theorem arithmeticRingAut_comm_of_isBaseChangeAutOf {σ₀ : F₀ ≃ₐ[ℚ] F₀}
    {τ : laurentBaseChange L F₀ ≃ₐ[L] laurentBaseChange L F₀} (hτ : IsBaseChangeAutOf L σ₀ τ)
    (σ : L ≃ₐ[ℚ] L) (x : laurentBaseChange L F₀) :
    arithmeticRingAut F₀ σ (τ x) = τ (arithmeticRingAut F₀ σ x) := by

  have key : conjAlgHom σ τ = τ.toAlgHom := by
    refine IntermediateField.adjoin_algHom_ext L fun y hy => ?_
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    show arithmeticRingAut F₀ σ (τ (arithmeticRingAut F₀ σ.symm ⟨coeffEmb L y₀, _⟩)) = τ ⟨coeffEmb L y₀, _⟩

    have h1 : arithmeticRingAut F₀ σ.symm ⟨coeffEmb L y₀, coeffEmb_mem_laurentBaseChange L hy₀⟩ =
        ⟨coeffEmb L y₀, coeffEmb_mem_laurentBaseChange L hy₀⟩ :=
      Subtype.ext (coeffMap_coeffEmb σ.symm y₀)
    rw [h1]

    have h2 := hτ ⟨y₀, hy₀⟩
    refine Subtype.ext ?_
    rw [coe_arithmeticRingAut_apply, h2, coeffMap_coeffEmb]
  have h := congrArg (fun φ : laurentBaseChange L F₀ →ₐ[L] laurentBaseChange L F₀ =>
    φ (arithmeticRingAut F₀ σ x)) key
  simp only [conjAlgHom_apply, AlgEquiv.toAlgHom_apply] at h
  rw [← h]
  congr 2
  exact Subtype.ext (by
    rw [coe_arithmeticRingAut_apply, coe_arithmeticRingAut_apply, coeffMap_coeffMap,
      coeffMap_congr (g := RingHom.id L) (RingHom.ext fun a => σ.symm_apply_apply a), coeffMap_id])

theorem arithmeticGalois_mul_ofAlgAut_baseChangeAut (σ₀ : F₀ ≃ₐ[ℚ] F₀) (σ : L ≃ₐ[ℚ] L) :
    arithmeticGalois F₀ σ * SemilinearAut.ofAlgAut (baseChangeAut L σ₀) =
      SemilinearAut.ofAlgAut (baseChangeAut L σ₀) * arithmeticGalois F₀ σ := by
  rcases Classical.em
      (∃ τ : laurentBaseChange L F₀ ≃ₐ[L] laurentBaseChange L F₀, IsBaseChangeAutOf L σ₀ τ) with h | h
  · have hτ := isBaseChangeAutOf_baseChangeAut h
    refine Subtype.ext (Prod.ext (RingEquiv.ext fun x => ?_) ?_)
    · exact arithmeticRingAut_comm_of_isBaseChangeAutOf hτ σ x
    · show σ.toRingEquiv * 1 = 1 * σ.toRingEquiv
      rw [mul_one, one_mul]
  · rw [baseChangeAut_of_not h, show (AlgEquiv.refl : laurentBaseChange L F₀ ≃ₐ[L] laurentBaseChange L F₀)
      = 1 from rfl, map_one, mul_one, one_mul]

end Commute

theorem smul_diamondOneBar (M d : ℕ) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (z : JOne M) :
    σ • diamondOneBar M d z = diamondOneBar M d (σ • z) := by
  rw [diamondOneBar_apply, diamondOneBar_apply, galois_smul_pic0_def, galois_smul_pic0_def,
    ← mul_smul, ← mul_smul, diamondAutBar, arithmeticGalois_mul_ofAlgAut_baseChangeAut]

theorem reductionQExpModL_smul_eq_of_eq (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (hΓ : CohCarrier.GammaH M H = Γ)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (h : ReductionInputsQExpModL A Γ)
    (τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hτ : τ ∈ A.inertiaSubgroupIn ℚ)
    (z : AlgebraicCurve.Pic0 (AlgebraicClosure ℚ)
      (laurentBaseChange (AlgebraicClosure ℚ) (qExpFunctionFieldC ℚ Γ))) :
    reductionQExpModL A Γ (τ • z) = reductionQExpModL A Γ z := by
  subst hΓ
  exact reductionQExpModL_gammaH_smul_eq_self_of_mem_inertiaSubgroupIn M H A h τ hτ z


theorem reductionInputsQExpModL_of_eq (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (hΓ : CohCarrier.GammaH M H = Γ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ) :
    ReductionInputsQExpModL A Γ := by
  subst hΓ
  exact (exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd M H hℓM A hA).2

theorem eq_zero_of_reductionQExpModL_eq_zero_of_eq (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (hΓ : CohCarrier.GammaH M H = Γ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    (h : ReductionInputsQExpModL A Γ)
    (m : ℕ) (hm : ¬ ℓ ∣ m)
    (z : AlgebraicCurve.Pic0 (AlgebraicClosure ℚ)
      (laurentBaseChange (AlgebraicClosure ℚ) (qExpFunctionFieldC ℚ Γ)))
    (hmz : m • z = 0) (hz : reductionQExpModL A Γ z = 0) :
    z = 0 := by
  subst hΓ
  exact eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero M H hℓM A hA h m hm z hmz hz

theorem smul_eq_self_of_nsmul_eq_zero_of_eq (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (hΓ : CohCarrier.GammaH M H = Γ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : σ ∈ A.inertiaSubgroupIn ℚ)
    (m : ℕ) (hm : ¬ ℓ ∣ m)
    (z : AlgebraicCurve.Pic0 (AlgebraicClosure ℚ)
      (laurentBaseChange (AlgebraicClosure ℚ) (qExpFunctionFieldC ℚ Γ)))
    (hmz : m • z = 0) :
    σ • z = z := by
  have hred : ReductionInputsQExpModL A Γ := reductionInputsQExpModL_of_eq M H Γ hΓ hℓM A hA
  rw [← sub_eq_zero]
  refine eq_zero_of_reductionQExpModL_eq_zero_of_eq M H Γ hΓ hℓM A hA hred m hm (σ • z - z) ?_ ?_
  · rw [nsmul_sub, smul_comm, hmz, sub_zero]
    exact smul_zero (A := AlgebraicCurve.Pic0 (AlgebraicClosure ℚ)
      (laurentBaseChange (AlgebraicClosure ℚ) (qExpFunctionFieldC ℚ Γ))) σ
  · rw [map_sub, reductionQExpModL_smul_eq_of_eq M H Γ hΓ A hred σ hσ z, sub_self]

section Transport

variable (M : ℕ) [NeZero M] {ℓ : ℕ} [Fact ℓ.Prime]
  (A : ValuationSubring (AlgebraicClosure ℚ)) (hℓM : ¬ ℓ ∣ M) (hA : A.LiesOverPrime ℓ)

include hℓM hA


theorem D1_gamma1 :
    (∃ x : qExpFunctionFieldC (IsLocalRing.ResidueField A) (CongruenceSubgroup.Gamma1 M),
        Transcendental (IsLocalRing.ResidueField A) x ∧
          FiniteDimensional
            (IntermediateField.adjoin (IsLocalRing.ResidueField A)
              ({x} : Set (qExpFunctionFieldC (IsLocalRing.ResidueField A) (CongruenceSubgroup.Gamma1 M))))
            (qExpFunctionFieldC (IsLocalRing.ResidueField A) (CongruenceSubgroup.Gamma1 M))) ∧
      ReductionInputsQExpModL A (CongruenceSubgroup.Gamma1 M) := by
  have h := exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd M ⊥ hℓM A hA
  rw [← CohCarrier.GammaH_bot]
  exact h

theorem D2_gamma1 [CharP (IsLocalRing.ResidueField A) ℓ]
    (h : ReductionInputsQExpModL A (CongruenceSubgroup.Gamma1 M))
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : A.IsFrobeniusAt σ ℓ) (z : JOne M) :
    reductionQExpModL A (CongruenceSubgroup.Gamma1 M) (σ • z) =
      qExpFrobeniusPushforwardModL (IsLocalRing.ResidueField A) (CongruenceSubgroup.Gamma1 M) ℓ
        (reductionQExpModL A (CongruenceSubgroup.Gamma1 M) z) := by
  have key : ∀ Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ), Γ = CohCarrier.GammaH M ⊥ →
      ∀ (hΓ : ReductionInputsQExpModL A Γ)
        (w : Pic0 (AlgebraicClosure ℚ) (laurentBaseChange (AlgebraicClosure ℚ) (qExpFunctionFieldC ℚ Γ))),
        reductionQExpModL A Γ (σ • w) =
          qExpFrobeniusPushforwardModL (IsLocalRing.ResidueField A) Γ ℓ (reductionQExpModL A Γ w) := by
    rintro Γ rfl hΓ w
    exact reductionQExpModL_gammaH_smul_of_isFrobeniusAt M ⊥ hℓM A hA hΓ σ hσ w
  exact key (CongruenceSubgroup.Gamma1 M) (CohCarrier.GammaH_bot M).symm h z


theorem D4_gamma1 (h : ReductionInputsQExpModL A (CongruenceSubgroup.Gamma1 M))
    (m : ℕ) (hm : ¬ ℓ ∣ m) (z : JOne M) (hmz : m • z = 0)
    (hz : reductionQExpModL A (CongruenceSubgroup.Gamma1 M) z = 0) : z = 0 := by
  have key : ∀ Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ), Γ = CohCarrier.GammaH M ⊥ →
      ∀ (hΓ : ReductionInputsQExpModL A Γ)
        (w : Pic0 (AlgebraicClosure ℚ) (laurentBaseChange (AlgebraicClosure ℚ) (qExpFunctionFieldC ℚ Γ))),
        m • w = 0 → reductionQExpModL A Γ w = 0 → w = 0 := by
    rintro Γ rfl hΓ w hmw hw
    exact eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero M ⊥ hℓM A hA hΓ m hm w hmw hw
  exact key (CongruenceSubgroup.Gamma1 M) (GammaH_bot M).symm h z hmz hz

end Transport


theorem map_quadratic_eq_zero {J Jb : Type*} [AddCommGroup J] [AddCommGroup Jb]
    (red : J →+ Jb) (s T Dm : J → J) (Fr V : Jb → Jb) (ℓ : ℕ)
    (hcomm : ∀ w, s (Dm w) = Dm (s w))
    (hs : ∀ w, red (s w) = Fr (red w))
    (hT : ∀ w, red (T w) = Fr (red (Dm w)) + V (red w))
    (hE : ∀ y, V (Fr y) = ℓ • y) (z : J) :
    red (Dm (s (s z)) - T (s z) + ℓ • z) = 0 := by
  rw [map_add, map_sub, map_nsmul, ← hcomm, hs, hT, hs, hE]
  abel


theorem torsion_key (M : ℕ) [NeZero M] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ) (hℓM : ¬ ℓ ∣ M)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : A.IsFrobeniusAt σ ℓ)
    (z : JOne M) (m : ℕ) (hm : ¬ ℓ ∣ m) (hz : m • z = 0) :
    diamondOneBar M ℓ (σ • σ • z) - heckeOperatorOneBar M ⟨ℓ, hℓ⟩ (σ • z) + ℓ • z = 0 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : CharP (IsLocalRing.ResidueField A) ℓ := A.charP_residueField_of_liesOverPrime_def hℓ hA
  have : IsAlgClosed (IsLocalRing.ResidueField A) := ValuationSubring.isAlgClosed_residueField A
  obtain ⟨hcurve, hred⟩ := D1_gamma1 M A hℓM hA
  refine D4_gamma1 M A hℓM hA hred m hm _ ?_ ?_
  ·
    have h0 : σ • (0 : JOne M) = 0 := smul_zero (A := JOne M) σ
    have h1 : m • diamondOneBar M ℓ (σ • σ • z) = 0 := by
      rw [← map_nsmul, smul_comm, smul_comm m σ z, hz, h0, h0, map_zero]
    have h2 : m • heckeOperatorOneBar M ⟨ℓ, hℓ⟩ (σ • z) = 0 := by
      rw [← map_nsmul, smul_comm, hz, h0, map_zero]
    have h3 : m • (ℓ • z) = 0 := by
      rw [smul_comm, hz, smul_zero]
    rw [nsmul_add, nsmul_sub, h1, h2, h3, sub_zero, add_zero]
  ·
    exact map_quadratic_eq_zero (reductionQExpModL A (CongruenceSubgroup.Gamma1 M)) (σ • ·)
      (heckeOperatorOneBar M ⟨ℓ, hℓ⟩) (diamondOneBar M ℓ)
      (qExpFrobeniusPushforwardModL (IsLocalRing.ResidueField A) (CongruenceSubgroup.Gamma1 M) ℓ)
      (qExpFrobeniusPullbackModL (IsLocalRing.ResidueField A) (CongruenceSubgroup.Gamma1 M) ℓ) ℓ
      (fun w => smul_diamondOneBar M ℓ σ w)
      (fun w => D2_gamma1 M A hℓM hA hred σ hσ w)
      (fun w => reductionQExpModL_gamma1_heckeOperatorOneBar M hℓM A hA (heckeDiamondInputsAll M) hred w)
      (fun y => qExpFrobeniusPullbackModL_qExpFrobeniusPushforwardModL_of_transcendental
        (IsLocalRing.ResidueField A) (CongruenceSubgroup.Gamma1 M) hcurve y) z


theorem rep_tateModule_jOne_eq_self_of_mem_inertiaSubgroupIn (M p : ℕ) [NeZero M]
    [Fact p.Prime]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓMp : ¬ ℓ ∣ M * p)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : σ ∈ A.inertiaSubgroupIn ℚ)
    (x : TateModule p (ModularCurve.JOne M)) :
    TateModule.rep p (ModularCurve.JOne M) (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ x = x := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓM : ¬ ℓ ∣ M := fun h => hℓMp (dvd_mul_of_dvd_left h p)
  have hℓp : ¬ ℓ ∣ p := fun h => hℓMp (dvd_mul_of_dvd_right h M)
  refine Subtype.ext (funext fun n => ?_)
  rw [TateModule.rep_apply]
  set z : JOne M := (x : ℕ → JOne M) n with hz_def
  have hz : (p ^ n : ℕ) • z = 0 := by
    rw [← natCast_zsmul]
    exact TateModule.torsion x n
  have hℓpn : ¬ ℓ ∣ p ^ n := fun h => hℓp (hℓ.dvd_of_dvd_pow h)
  exact ModularCurve.smul_eq_self_of_nsmul_eq_zero_of_eq M ⊥ (Gamma1 M)
    (GammaH_bot M) hℓM A hA σ hσ (p ^ n) hℓpn z hz

theorem frobeniusQuadratic_tateModule_jOne (M p : ℕ) [NeZero M] [Fact p.Prime]
    (hcomm : ModularCurve.HeckeDiamondCommuteBar M)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓMp : ¬ ℓ ∣ M * p)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : A.IsFrobeniusAt σ ℓ)
    (x : TateModule p (ModularCurve.JOne M)) :
    letI := ModularCurve.heckeModuleOneBar M
    TateModule.rep p (ModularCurve.JOne M) ModularCurve.HeckeAlgOne (ModularCurve.diamondGen ℓ)
        (TateModule.rep p (ModularCurve.JOne M) (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ
          (TateModule.rep p (ModularCurve.JOne M) (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ x))
      - TateModule.rep p (ModularCurve.JOne M) ModularCurve.HeckeAlgOne
          (ModularCurve.heckeGenOne ⟨ℓ, hℓ⟩)
          (TateModule.rep p (ModularCurve.JOne M) (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ x)
      + ℓ • x = 0 := by
  let := ModularCurve.heckeModuleOneBar M
  have hℓM : ¬ ℓ ∣ M := fun h => hℓMp (dvd_mul_of_dvd_left h p)
  have hℓp : ¬ ℓ ∣ p := fun h => hℓMp (dvd_mul_of_dvd_right h M)
  refine Subtype.ext (funext fun n => ?_)
  let pℓ : Nat.Primes := ⟨ℓ, hℓ⟩
  change (diamondGen ℓ : HeckeAlgOne) • (σ • σ • (x : ℕ → JOne M) n)
      - (heckeGenOne pℓ : HeckeAlgOne) • (σ • (x : ℕ → JOne M) n) + ℓ • (x : ℕ → JOne M) n = 0
  rw [heckeModuleOneBar_heckeGenOne_smul hcomm pℓ, heckeModuleOneBar_diamondGen_smul hcomm]
  have hz : (p ^ n : ℕ) • (x : ℕ → JOne M) n = 0 := by
    rw [← natCast_zsmul]
    exact TateModule.torsion x n
  have hℓpn : ¬ ℓ ∣ p ^ n := fun h => hℓp (hℓ.dvd_of_dvd_pow h)
  exact torsion_key M hℓ A hA hℓM σ hσ _ (p ^ n) hℓpn hz


end ModularCurve

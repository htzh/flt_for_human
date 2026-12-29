/-
  The genus-equality chain for the `X_H(M)` reduction inputs:
  `genusFF_xHFunctionFieldC_eq_genusFF_xHFunctionFieldBar_of_not_dvd`,
  `genusFF_gammaH_residueField_eq_of_not_dvd`, and
  `exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd`.

  Transcribed from the pinned FLT `aa2d8b3` `S_` and `Theorems` files for the three rows
  (public mirror:
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_genusFF_xHFunctionFieldC_eq_genusFF_xHFunctionFieldBar_of_not_dvd.lean>).
  The pin's `set_option maxHeartbeats`/`synthInstance.maxHeartbeats` are not transcribed.

  spec-pin: Theorems/Thm_ModularCurve_genusFF_xHFunctionFieldC_eq_genusFF_xHFunctionFieldBar_of_not_dvd.lean
  spec-pin: P2M/Sol/S_ModularCurve_genusFF_xHFunctionFieldC_eq_genusFF_xHFunctionFieldBar_of_not_dvd.lean
  spec-pin: Theorems/Thm_ModularCurve_genusFF_gammaH_residueField_eq_of_not_dvd.lean
  spec-pin: P2M/Sol/S_ModularCurve_genusFF_gammaH_residueField_eq_of_not_dvd.lean
  spec-pin: Theorems/Thm_ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd.lean
-/
module

public import FLTForHuman.ModularCurve.QExpNaturality.GenusBoundHard
public import FLTForHuman.ModularCurve.X1.QExpRegularProlongation
public import FLTForHuman.ModularCurve.X1.FunctionFieldResidue
public import FLTForHuman.ModularCurve.X1.FunctionFieldConstExt
public import FLTForHuman.ModularCurve.X1.FunctionFieldIsAlgClosed
public import FLTForHuman.ModularCurve.XH.ResidueFieldFinrank
public import FLTForHuman.ModularCurve.Reduction.QExpModL
public import FLTForHuman.AlgebraicCurve.Genus.GenusFFKrullDim
public import FLTForHuman.NumberTheory.FrobeniusAtPlace
public import FLTForHuman.FieldTheory.ValuationSubringValuedField
public import FLTForHuman.FieldTheory.ValuationSubringResidueField
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped MatrixGroups
open IntermediateField AlgebraicCurve ModularCurve IsLocalRing HahnSeries CohCarrier


private theorem finrank_pos_intermediate {L M : Type*} [Field L] [Field M] [Algebra L M]
    (E : IntermediateField L M) [FiniteDimensional E M] : 0 < Module.finrank E M := Module.finrank_pos

private theorem finiteDimensional_of_finrank_pos_intermediate {L M : Type*} [Field L] [Field M]
    [Algebra L M] (E : IntermediateField L M) (h : 0 < Module.finrank E M) :
    FiniteDimensional E M := by
  apply Module.finite_of_finrank_pos
  exact h

namespace ModularCurve
namespace IgusaGenusXH

local notation "ℚ̄" => AlgebraicClosure ℚ

section Residue

variable {ℓ : ℕ} [Fact ℓ.Prime] (A : ValuationSubring ℚ̄)

theorem charP_residueField (hA : A.LiesOverPrime ℓ) : CharP (ResidueField A) ℓ := by
  have hmem : ((ℓ : A) : ℚ̄) ∈ A.nonunits := by
    have : ((ℓ : A) : ℚ̄) = (ℓ : ℚ̄) := by simp
    rw [this]; exact hA
  have hmax : (ℓ : A) ∈ maximalIdeal A := (ValuationSubring.coe_mem_nonunits_iff).mp hmem
  have h0 : (ℓ : ResidueField A) = 0 := by
    rw [← map_natCast (residue A), residue_eq_zero_iff]
    exact hmax
  exact (CharP.charP_iff_prime_eq_zero Fact.out).mpr h0

theorem isAlgebraic_residueField [CharP (ResidueField A) ℓ] :
    letI : Algebra (ZMod ℓ) (ResidueField A) := ZMod.algebra _ ℓ
    Algebra.IsAlgebraic (ZMod ℓ) (ResidueField A) := by
  let : Algebra (ZMod ℓ) (ResidueField A) := ZMod.algebra _ ℓ
  refine ⟨fun z => ?_⟩
  obtain ⟨x, rfl⟩ := residue_surjective z

  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
    convert AlgebraicClosure.isAlgebraic ℚ
  have halgQ : IsAlgebraic ℚ (x : ℚ̄) := Algebra.IsAlgebraic.isAlgebraic _
  have halgZ : IsAlgebraic ℤ (x : ℚ̄) := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℚ̄).mpr halgQ
  obtain ⟨P, hP0, hPx⟩ := halgZ

  set Q : Polynomial ℤ := P.primPart with hQ
  have hQprim : Q.IsPrimitive := P.isPrimitive_primPart
  have hcont : (P.content : ℚ̄) ≠ 0 := by
    have : P.content ≠ 0 := fun h => hP0 (Polynomial.content_eq_zero_iff.mp h)
    exact_mod_cast this
  have hQx : Polynomial.aeval (x : ℚ̄) Q = 0 := by
    have h1 : Polynomial.aeval (x : ℚ̄) P =
        (P.content : ℚ̄) * Polynomial.aeval (x : ℚ̄) Q := by
      conv_lhs => rw [P.eq_C_content_mul_primPart]
      rw [map_mul, Polynomial.aeval_C]
      congr 1
    rw [hPx] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hcont

  have hQxA : Polynomial.eval₂ (Int.castRingHom A) x Q = 0 := by
    apply Subtype.val_injective
    change A.subtype (Polynomial.eval₂ (Int.castRingHom A) x Q) = ((0 : A) : ℚ̄)
    rw [Polynomial.hom_eval₂, ZeroMemClass.coe_zero]
    have : (A.subtype).comp (Int.castRingHom A) = algebraMap ℤ ℚ̄ := RingHom.ext_int _ _
    rw [this]
    exact hQx

  have hQbar : Polynomial.aeval (residue A x) (Q.map (Int.castRingHom (ZMod ℓ))) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have : (algebraMap (ZMod ℓ) (ResidueField A)).comp (Int.castRingHom (ZMod ℓ)) =
        (residue A).comp (Int.castRingHom A) := RingHom.ext_int _ _
    rw [this, ← Polynomial.hom_eval₂, hQxA, map_zero]

  have hQbar0 : Q.map (Int.castRingHom (ZMod ℓ)) ≠ 0 := by
    intro h0
    have hdvd : ∀ n, (ℓ : ℤ) ∣ Q.coeff n := by
      intro n
      have h1 : (Q.map (Int.castRingHom (ZMod ℓ))).coeff n = 0 := by rw [h0, Polynomial.coeff_zero]
      rw [Polynomial.coeff_map, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
      exact h1
    have hC : Polynomial.C (ℓ : ℤ) ∣ Q := (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr hdvd
    have hunit : IsUnit (ℓ : ℤ) := hQprim _ hC
    rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hunit
    exact (Fact.out : ℓ.Prime).one_lt.ne' hunit
  exact ⟨_, hQbar0, hQbar⟩

theorem exists_ringHom_residueField [CharP (ResidueField A) ℓ]
    (k : Type*) [Field k] [IsAlgClosed k] [CharP k ℓ] :
    Nonempty (ResidueField A →+* k) := by
  let : Algebra (ZMod ℓ) (ResidueField A) := ZMod.algebra _ ℓ
  let : Algebra (ZMod ℓ) k := ZMod.algebra _ ℓ
  have : Algebra.IsAlgebraic (ZMod ℓ) (ResidueField A) := isAlgebraic_residueField A
  exact ⟨(IsAlgClosed.lift (R := ZMod ℓ) (S := ResidueField A) (M := k)).toRingHom⟩

end Residue

section DeuringLE

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [Fact ℓ.Prime]

local notation "Γ" => CohCarrier.GammaH M H
local notation "FF" => laurentBaseChange (AlgebraicClosure ℚ) (qExpFunctionFieldC ℚ Γ)

scoped instance finiteIndex_gammaH : (CohCarrier.GammaH M H).FiniteIndex :=
  Subgroup.finiteIndex_of_le (Gamma1_le_GammaH M H)

omit [NeZero M] in
theorem coeffMap_jqModC_mem (A : ValuationSubring ℚ̄) :
    coeffMap A.subtype (jqModC A) ∈ FF := by
  have h1 : coeffMap A.subtype (jqModC A) = coeffEmb ℚ̄ (jqModC ℚ) := by
    change (jqModC A).map A.subtype = (jqModC ℚ).map (algebraMap ℚ ℚ̄)
    rw [map_jqModC, map_jqModC]
  rw [h1]
  exact coeffEmb_mem_laurentBaseChange ℚ̄
    (intFormRatiosC_subset ℚ Γ (jqModC_mem_intFormRatiosC ℚ Γ))


theorem genusFF_residueField_le (hℓM : ¬ ℓ ∣ M) (A : ValuationSubring ℚ̄) (hA : A.LiesOverPrime ℓ) :
    genusFF (ResidueField A) (qExpFunctionFieldC (ResidueField A) Γ) ≤
      genusFF ℚ̄ FF := by
  have hT : ModularGroup.T ∈ Γ := translation_mem_GammaH M H

  obtain ⟨R, -, hRres⟩ :=
    exists_regularProlongation_laurentBaseChange_qExpFunctionFieldC ℚ̄ A Γ hT

  have hjF : coeffMap A.subtype (jqModC A) ∈ FF := coeffMap_jqModC_mem M H A
  set y : FF := ⟨coeffMap A.subtype (jqModC A), hjF⟩ with hydef
  have hycoe : (y : LaurentSeries ℚ̄) = jqModC ℚ̄ := by
    change (jqModC A).map A.subtype = jqModC ℚ̄
    exact map_jqModC _
  obtain ⟨hO, hres⟩ := hRres (jqModC A) hjF
  set xb : qExpFunctionFieldC (ResidueField A) Γ := R.residue ⟨y, hO⟩ with hxbdef
  have hxbcoe : (xb : LaurentSeries (ResidueField A)) = jqModC (ResidueField A) := by
    rw [hxbdef, hres]
    exact map_jqModC _

  have htrL : Transcendental ℚ̄ y := by
    have h := transcendental_jqModC ℚ̄
    rw [← hycoe] at h
    exact (transcendental_algebraMap_iff
      (FaithfulSMul.algebraMap_injective FF (LaurentSeries ℚ̄))).mp h
  have htr : Transcendental (ResidueField A) xb := by
    have h := transcendental_jqModC (ResidueField A)
    rw [← hxbcoe] at h
    exact (transcendental_algebraMap_iff
      (FaithfulSMul.algebraMap_injective (qExpFunctionFieldC (ResidueField A) Γ)
        (LaurentSeries (ResidueField A)))).mp h

  obtain ⟨x₁, hx₁, -, hfin₁, hle₁⟩ :=
    exists_transcendental_finiteDimensional_qExpFunctionFieldC_residueField ℚ̄ A Γ hT
  have hx₁xb : x₁ = xb := Subtype.ext (hx₁.trans hxbcoe.symm)
  subst hx₁xb
  have hle : Module.finrank (IntermediateField.adjoin (ResidueField A)
        ({xb} : Set (qExpFunctionFieldC (ResidueField A) Γ))) (qExpFunctionFieldC (ResidueField A) Γ) ≤
      Module.finrank (IntermediateField.adjoin ℚ̄ ({y} : Set FF)) FF := hle₁ y hycoe

  have hge : Module.finrank (IntermediateField.adjoin ℚ̄ ({y} : Set FF)) FF ≤
      Module.finrank (IntermediateField.adjoin (ResidueField A)
        ({xb} : Set (qExpFunctionFieldC (ResidueField A) Γ))) (qExpFunctionFieldC (ResidueField A) Γ) :=
    finrank_gammaH_le_finrank_gammaH_residueField_of_not_dvd M H hℓM A hA xb y hxbcoe hycoe
  have heq := le_antisymm hle hge

  have : FiniteDimensional (IntermediateField.adjoin (ResidueField A)
      ({xb} : Set (qExpFunctionFieldC (ResidueField A) Γ))) (qExpFunctionFieldC (ResidueField A) Γ) :=
    hfin₁
  have hpos : 0 < Module.finrank (IntermediateField.adjoin (ResidueField A)
      ({xb} : Set (qExpFunctionFieldC (ResidueField A) Γ))) (qExpFunctionFieldC (ResidueField A) Γ) :=
    finrank_pos_intermediate _
  have hfd : FiniteDimensional (IntermediateField.adjoin ℚ̄ ({y} : Set FF)) FF :=
    finiteDimensional_of_finrank_pos_intermediate _ (by omega)

  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
    convert AlgebraicClosure.isAlgebraic ℚ
  have : Ring.KrullDimLE 1 A := ValuationSubring.krullDimLE_one_of_isAlgebraic_rat A

  have key := RegularProlongation.sum_genusFF_le_of_sum_finrank_eq_of_krullDimLE_one
    (L := ℚ̄) A (F := FF) (ι := Unit) (fun _ => qExpFunctionFieldC (ResidueField A) Γ)
    (fun _ => R) (fun _ _ _ => Subsingleton.elim _ _) (y : FF) (fun _ => hO) htrL hfd
    (fun _ => htr) (by rw [Fintype.sum_unique]; exact heq)
  rwa [Fintype.sum_unique] at key

end DeuringLE

section Main

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [Fact ℓ.Prime]

theorem main (hℓM : ¬ ℓ ∣ M) (k : Type*) [Field k] [IsAlgClosed k] [CharP k ℓ] :
    genusFF k (xHFunctionFieldC k M H) = genusFF ℚ̄ (xHFunctionFieldBar M H) := by

  obtain ⟨A, hA⟩ := ValuationSubring.exists_liesOverPrime_algebraicClosure_rat ⟨ℓ, Fact.out⟩
  have : IsAlgClosed (ResidueField A) := ValuationSubring.isAlgClosed_residueField A
  have : CharP (ResidueField A) ℓ := charP_residueField A hA
  obtain ⟨φ⟩ := exists_ringHom_residueField A k
  have hT : ModularGroup.T ∈ CohCarrier.GammaH M H := translation_mem_GammaH M H

  have hfg : ∃ x : qExpFunctionFieldC (ResidueField A) (CohCarrier.GammaH M H),
      Transcendental (ResidueField A) x ∧
      FiniteDimensional (IntermediateField.adjoin (ResidueField A)
        ({x} : Set (qExpFunctionFieldC (ResidueField A) (CohCarrier.GammaH M H))))
        (qExpFunctionFieldC (ResidueField A) (CohCarrier.GammaH M H)) := by
    obtain ⟨x, -, htr, hfin, -⟩ :=
      exists_transcendental_finiteDimensional_qExpFunctionFieldC_residueField ℚ̄ A
        (CohCarrier.GammaH M H) hT
    exact ⟨x, htr, hfin⟩

  have htrans : genusFF k (qExpFunctionFieldC k (CohCarrier.GammaH M H)) =
      genusFF (ResidueField A) (qExpFunctionFieldC (ResidueField A) (CohCarrier.GammaH M H)) :=
    genusFF_qExpFunctionFieldC_eq_of_ringHom φ (CohCarrier.GammaH M H) hfg

  have hle := genusFF_residueField_le M H hℓM A hA

  have hge : genusFF ℚ̄ (xHFunctionFieldBar M H) ≤
      genusFF k (qExpFunctionFieldC k (CohCarrier.GammaH M H)) :=
    genusFF_xHFunctionFieldBar_le_genusFF_xHFunctionFieldC_of_not_dvd M H hℓM k
  change genusFF k (qExpFunctionFieldC k (CohCarrier.GammaH M H)) =
    genusFF ℚ̄ (laurentBaseChange ℚ̄ (qExpFunctionFieldC ℚ (CohCarrier.GammaH M H)))
  change genusFF ℚ̄ (laurentBaseChange ℚ̄ (qExpFunctionFieldC ℚ (CohCarrier.GammaH M H))) ≤ _ at hge
  exact le_antisymm (htrans.le.trans hle) hge

end Main

end ModularCurve.IgusaGenusXH

namespace ModularCurve

open IgusaGenusXH in
theorem genusFF_xHFunctionFieldC_eq_genusFF_xHFunctionFieldBar_of_not_dvd
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M)
    (k : Type*) [Field k] [IsAlgClosed k] [CharP k ℓ] :
    genusFF k (ModularCurve.xHFunctionFieldC k M H) =
      genusFF (AlgebraicClosure ℚ) (ModularCurve.xHFunctionFieldBar M H) :=
  IgusaGenusXH.main M H hℓM k

end ModularCurve

namespace GenusGammaHGlue

theorem charP_residueField (ℓ : ℕ) [Fact ℓ.Prime] (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime ℓ) : CharP (IsLocalRing.ResidueField A) ℓ := by
  have hmem : ((ℓ : A) : AlgebraicClosure ℚ) ∈ A.nonunits := by
    have h : ((ℓ : A) : AlgebraicClosure ℚ) = (ℓ : AlgebraicClosure ℚ) := by push_cast; rfl
    rw [h]
    exact hA
  have hmax : (ℓ : A) ∈ IsLocalRing.maximalIdeal A :=
    ValuationSubring.coe_mem_nonunits_iff.mp hmem
  have h0 : (ℓ : IsLocalRing.ResidueField A) = 0 := by
    rw [← map_natCast (IsLocalRing.residue A), IsLocalRing.residue_eq_zero_iff]
    exact hmax
  exact (CharP.charP_iff_prime_eq_zero Fact.out).mpr h0

end GenusGammaHGlue

namespace ModularCurve

open GenusGammaHGlue in
theorem genusFF_gammaH_residueField_eq_of_not_dvd (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ) :
    AlgebraicCurve.genusFF (IsLocalRing.ResidueField A)
        (ModularCurve.qExpFunctionFieldC (IsLocalRing.ResidueField A) (CohCarrier.GammaH M H)) =
      AlgebraicCurve.genusFF (AlgebraicClosure ℚ)
        (ModularCurve.laurentBaseChange (AlgebraicClosure ℚ)
          (ModularCurve.qExpFunctionFieldC ℚ (CohCarrier.GammaH M H))) := by
  have := ValuationSubring.isAlgClosed_residueField A
  have := GenusGammaHGlue.charP_residueField ℓ A hA
  exact ModularCurve.genusFF_xHFunctionFieldC_eq_genusFF_xHFunctionFieldBar_of_not_dvd M H hℓM
    (IsLocalRing.ResidueField A)

theorem exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd (M : ℕ)
    [NeZero M] (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ) :
    (∃ x : ModularCurve.xHFunctionFieldC (IsLocalRing.ResidueField A) M H,
        Transcendental (IsLocalRing.ResidueField A) x ∧
          FiniteDimensional
            (IntermediateField.adjoin (IsLocalRing.ResidueField A)
              ({x} : Set (ModularCurve.xHFunctionFieldC (IsLocalRing.ResidueField A) M H)))
            (ModularCurve.xHFunctionFieldC (IsLocalRing.ResidueField A) M H)) ∧
      ModularCurve.ReductionInputsQExpModL A (CohCarrier.GammaH M H) := by
  have : (CohCarrier.GammaH M H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (Gamma1_le_GammaH M H)
  have hT : ModularGroup.T ∈ CohCarrier.GammaH M H := translation_mem_GammaH M H
  obtain ⟨x, -, htr, hfin, -⟩ :=
    ModularCurve.exists_transcendental_finiteDimensional_qExpFunctionFieldC_residueField
      (AlgebraicClosure ℚ) A (CohCarrier.GammaH M H) hT
  refine ⟨⟨x, htr, hfin⟩, ?_⟩
  exact ModularCurve.reductionInputsQExpModL_of_finrank_le_of_genusFF_eq (CohCarrier.GammaH M H) hT A
    (fun x y hx hy =>
      ModularCurve.finrank_gammaH_le_finrank_gammaH_residueField_of_not_dvd M H hℓM A hA x y hx hy)
    (ModularCurve.genusFF_gammaH_residueField_eq_of_not_dvd M H hℓM A hA)

end ModularCurve

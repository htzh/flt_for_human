/-
  The hard Igusa genus inequality
  `ModularCurve.genusFF_xHFunctionFieldBar_le_genusFF_xHFunctionFieldC_of_not_dvd`.

  Transcribed from the pinned FLT `aa2d8b3`
  `Theorems/Thm_ModularCurve_genusFF_xHFunctionFieldBar_le_genusFF_xHFunctionFieldC_of_not_dvd.lean`
  and its `P2M/Sol/S_...` proof file.
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_genusFF_xHFunctionFieldBar_le_genusFF_xHFunctionFieldC_of_not_dvd.lean>

  Reuses the landed `QExpNaturality/WildIndexBound.lean` (`two_mul_index...`, the
  separability helper), `QExpNaturality/FibreCount.lean`
  (`card_fibres_jqModC_qExpFunctionFieldC_gammaH_le_natCard_doubleCoset`), the ported
  Riemann--Hurwitz count (`X1/GenusBound.lean`) and the ported residue-field dictionary
  (`XH/ResidueFieldIndex.lean`, `X1/FunctionFieldResidue.lean`).  The pin's
  `set_option maxHeartbeats` lines are not transcribed.

  spec-pin: Theorems/Thm_ModularCurve_genusFF_xHFunctionFieldBar_le_genusFF_xHFunctionFieldC_of_not_dvd.lean
  spec-pin: P2M/Sol/S_ModularCurve_genusFF_xHFunctionFieldBar_le_genusFF_xHFunctionFieldC_of_not_dvd.lean
-/
module

public import FLTForHuman.ModularCurve.QExpNaturality.WildIndexBound
public import FLTForHuman.ModularCurve.QExpNaturality.FibreCount
public import FLTForHuman.ModularCurve.X1.GenusBound
public import FLTForHuman.ModularCurve.X1.FunctionFieldDegree
public import FLTForHuman.ModularCurve.X1.FunctionFieldResidue
public import FLTForHuman.ModularCurve.X1.FunctionFieldConstExt
public import FLTForHuman.ModularCurve.X1.FunctionFieldIsAlgClosed
public import FLTForHuman.ModularCurve.XH.ResidueFieldIndex
public import FLTForHuman.ModularCurve.LevelN.GenusFF
public import FLTForHuman.AlgebraicCurve.IsCurveOver.Transcendental
public import FLTForHuman.AlgebraicCurve.Genus.Index
public import FLTForHuman.AlgebraicCurve.Genus.HurwitzBound
public import FLTForHuman.ModularCurve.XH.ZModDictionary
public import FLTForHuman.ModularCurve.XH.DiamondPullbackBotCriterion
public import FLTForHuman.ModularCurve.Defs.JqCoeff
public import Mathlib.Tactic
public import FLTForHuman.FieldTheory.ValuationSubringResidueField
public import FLTForHuman.ModularCurve.ConstantReductionQExp
public import FLTForHuman.ModularCurve.XH.FunctionField

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped MatrixGroups
open IntermediateField AlgebraicCurve ModularCurve IsLocalRing HahnSeries KaehlerDifferential CohCarrier
open ModularCurve.RiemannHurwitzCount
open ModularCurve.XHDiamondModL
open ModularCurve.QExpBaseChange
open XHIgusaDegree
open IgusaWildGammaH

namespace ModularCurve

namespace IgusaGenusLB

local notation "ℚ̄" => AlgebraicClosure ℚ

section Groups

open CohCarrier CongruenceSubgroup

variable {M : ℕ}

theorem neg_one_mem_GammaH_sup (H : Subgroup (ZMod M)ˣ) :
    (-1 : SL(2, ℤ)) ∈ GammaH M (H ⊔ Subgroup.zpowers (-1)) := by
  have h1 : (1 : SL(2, ℤ)) ∈ Gamma0 M := Subgroup.one_mem _
  refine mem_GammaH_iff.mpr ⟨neg_mem_Gamma0 h1, ?_⟩
  rw [gamma0Units_neg 1 h1]
  have : gamma0Units M ⟨1, h1⟩ = 1 := by
    have : (⟨1, h1⟩ : Gamma0 M) = 1 := rfl
    rw [this, map_one]
  rw [this]
  exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)

theorem GammaH_sup_eq (H : Subgroup (ZMod M)ˣ) :
    GammaH M (H ⊔ Subgroup.zpowers (-1)) = GammaH M H ⊔ Subgroup.zpowers (-1) := by
  refine le_antisymm ?_ (sup_le (GammaH_mono le_sup_left) ?_)
  · intro γ hγ
    rcases mem_or_neg_mem_of_mem_GammaH_sup (H := H) γ hγ with h | h
    · exact Subgroup.mem_sup_left h
    · have : γ = -γ * -1 := by rw [mul_neg_one, neg_neg]
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left h)
        (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
  · rw [Subgroup.zpowers_le]
    exact neg_one_mem_GammaH_sup H

end Groups

abbrev dcZero (Γ : Subgroup SL(2, ℤ)) : ℕ :=
  Nat.card (DoubleCoset.Quotient (Γ : Set SL(2, ℤ))
    (Subgroup.zpowers (ModularGroup.S * ModularGroup.T) : Set SL(2, ℤ)))

abbrev dc1728 (Γ : Subgroup SL(2, ℤ)) : ℕ :=
  Nat.card (DoubleCoset.Quotient (Γ : Set SL(2, ℤ)) (Subgroup.zpowers ModularGroup.S : Set SL(2, ℤ)))

abbrev dcInf (Γ : Subgroup SL(2, ℤ)) : ℕ :=
  Nat.card (DoubleCoset.Quotient (Γ : Set SL(2, ℤ))
    ((Subgroup.zpowers ModularGroup.T ⊔ Subgroup.zpowers (-1) : Subgroup SL(2, ℤ)) : Set SL(2, ℤ)))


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


section CharL

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [Fact ℓ.Prime]
variable (K : Type*) [Field K] [IsAlgClosed K] [CharP K ℓ]

local notation "Γ" => CohCarrier.GammaH M H
local notation "FB" => qExpFunctionFieldC K (CohCarrier.GammaH M H)

omit [IsAlgClosed K] in
theorem cast_1728_ne_zero (hℓ : 5 ≤ ℓ) : ((1728 : ℕ) : K) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff K ℓ] at h
  have hp : ℓ.Prime := Fact.out
  have h1728 : (1728 : ℕ) = 2 ^ 6 * 3 ^ 3 := by norm_num
  rw [h1728] at h
  rcases (Nat.Prime.dvd_mul hp).mp h with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h3); omega

theorem charL_bound_of_five_le (hℓM : ¬ ℓ ∣ M) (hℓ : 5 ≤ ℓ) (x : FB)
    (hx : (x : LaurentSeries K) = jqModC K) (htr : Transcendental K x)
    [FiniteDimensional K⟮x⟯ FB] :
    (Module.finrank K⟮x⟯ FB : ℤ) - dcInf Γ - dcZero Γ - dc1728 Γ ≤
      2 * (genusFF K FB : ℤ) - 2 := by
  classical
  have : IsCurveOver K FB := isCurveOver_of_transcendental_of_perfectField htr inferInstance
  have : Algebra.IsSeparable K⟮x⟯ FB := isSeparable_adjoin_of_coe_eq_jqModC x hx
  have hx0 : x ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
  have hx1728 : x - algebraMap K FB 1728 ≠ 0 := by
    intro h; apply htr; rw [sub_eq_zero] at h; rw [h]; exact isAlgebraic_algebraMap _

  obtain ⟨S₀, hS₀⟩ := exists_finset_zeros (K := K) hx0
  obtain ⟨S₁, hS₁⟩ := exists_finset_zeros (K := K) hx1728
  obtain ⟨Sinf, hSinf⟩ := exists_finset_poles (K := K) hx0

  have hS₁' : ∀ Q, Q ∈ S₁ ↔ 0 < Q.ord (x - 1728) := by
    intro Q; rw [hS₁]; simp [map_ofNat]
  obtain ⟨hb₀, hb₁, hbinf⟩ :=
    card_fibres_jqModC_qExpFunctionFieldC_gammaH_le_natCard_doubleCoset M H hℓM K x hx S₀ S₁ Sinf
      hS₀ hS₁' hSinf

  have h1728 : (0 : K) ≠ 1728 := by
    have := cast_1728_ne_zero K hℓ
    intro h; apply this; rw [Nat.cast_ofNat]; exact h.symm
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro Q hQ0 hQ1
    rw [hS₀] at hQ0
    rw [hS₁] at hQ1
    have hQ0' : 0 < Q.ord (x - algebraMap K FB 0) := by rwa [map_zero, sub_zero]
    exact not_ord_sub_pos_of_ord_sub_pos Q h1728 hQ0' hQ1

  set a : Place K FB → K := fun Q => if Q ∈ S₀ then 0 else 1728 with ha
  have hT : ∀ Q ∈ S₀ ∪ S₁, 0 < Q.ord (x - algebraMap K FB (a Q)) := by
    intro Q hQ
    rcases Finset.mem_union.mp hQ with h | h
    · rw [ha]; simp only [h, ite_true, map_zero, sub_zero]; exact (hS₀ Q).mp h
    · have hn : Q ∉ S₀ := Finset.disjoint_right.mp hdisj h
      rw [ha]; simp only [hn, ite_false]; exact (hS₁ Q).mp h
  have hTinf : ∀ Q ∈ Sinf, Q.ord x < 0 := fun Q hQ => (hSinf Q).mp hQ
  have hRH := sum_ord_sub_one_le_two_mul_genusFF_of_isSeparable K x htr inferInstance inferInstance
    (S₀ ∪ S₁) a hT Sinf hTinf

  have hsum₀ : ∑ Q ∈ S₀, (Q.ord (x - algebraMap K FB (a Q)) - 1) =
      (Module.finrank K⟮x⟯ FB : ℤ) - S₀.card := by
    have h1 : ∑ Q ∈ S₀, (Q.ord (x - algebraMap K FB (a Q)) - 1) =
        ∑ Q ∈ S₀, (Q.ord (x - algebraMap K FB 0) - 1) := by
      refine Finset.sum_congr rfl fun Q hQ => ?_
      rw [ha]; simp only [hQ, ite_true]
    rw [h1, Finset.sum_sub_distrib, sum_ord_sub_algebraMap_eq_finrank htr 0 S₀
      (fun Q => by rw [hS₀, map_zero, sub_zero])]
    simp
  have hsum₁ : ∑ Q ∈ S₁, (Q.ord (x - algebraMap K FB (a Q)) - 1) =
      (Module.finrank K⟮x⟯ FB : ℤ) - S₁.card := by
    have h1 : ∑ Q ∈ S₁, (Q.ord (x - algebraMap K FB (a Q)) - 1) =
        ∑ Q ∈ S₁, (Q.ord (x - algebraMap K FB 1728) - 1) := by
      refine Finset.sum_congr rfl fun Q hQ => ?_
      have hn : Q ∉ S₀ := Finset.disjoint_right.mp hdisj hQ
      rw [ha]; simp only [hn, ite_false]
    rw [h1, Finset.sum_sub_distrib, sum_ord_sub_algebraMap_eq_finrank htr 1728 S₁ hS₁]
    simp
  have hsuminf : ∑ Q ∈ Sinf, (-Q.ord x - 1) = (Module.finrank K⟮x⟯ FB : ℤ) - Sinf.card := by
    have h1 : ∑ Q ∈ Sinf, (-Q.ord x - 1) = ∑ Q ∈ Sinf, (-Q.ord x) - ∑ Q ∈ Sinf, (1 : ℤ) := by
      rw [← Finset.sum_sub_distrib]
    rw [h1, sum_neg_ord_eq_finrank htr Sinf hSinf]
    simp
  rw [Finset.sum_union hdisj, hsum₀, hsum₁, hsuminf] at hRH
  have hb₀' : (S₀.card : ℤ) ≤ dcZero Γ := by exact_mod_cast hb₀
  have hb₁' : (S₁.card : ℤ) ≤ dc1728 Γ := by exact_mod_cast hb₁
  have hbinf' : (Sinf.card : ℤ) ≤ dcInf Γ := by exact_mod_cast hbinf
  linarith
theorem charL_bound_of_lt_five (hℓM : ¬ ℓ ∣ M) (hℓ : ℓ < 5) (x : FB)
    (hx : (x : LaurentSeries K) = jqModC K) (htr : Transcendental K x)
    [FiniteDimensional K⟮x⟯ FB] :
    2 * ((CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1)).index : ℤ) - dcZero Γ - dc1728 Γ - dcInf Γ -
        (Module.finrank K⟮x⟯ FB : ℤ) ≤
      2 * (genusFF K FB : ℤ) - 2 := by
  classical
  have : IsCurveOver K FB := isCurveOver_of_transcendental_of_perfectField htr inferInstance
  have : Algebra.IsSeparable K⟮x⟯ FB := isSeparable_adjoin_of_coe_eq_jqModC x hx
  have hx0 : x ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
  have hx1728 : x - algebraMap K FB 1728 ≠ 0 := by
    intro h; apply htr; rw [sub_eq_zero] at h; rw [h]; exact isAlgebraic_algebraMap _
  obtain ⟨S₀, hS₀⟩ := exists_finset_zeros (K := K) hx0
  obtain ⟨S₁, hS₁⟩ := exists_finset_zeros (K := K) hx1728
  obtain ⟨Sinf, hSinf⟩ := exists_finset_poles (K := K) hx0
  have hS₁' : ∀ Q, Q ∈ S₁ ↔ 0 < Q.ord (x - 1728) := by
    intro Q; rw [hS₁]; simp [map_ofNat]
  obtain ⟨-, -, hbinf⟩ :=
    card_fibres_jqModC_qExpFunctionFieldC_gammaH_le_natCard_doubleCoset M H hℓM K x hx S₀ S₁ Sinf
      hS₀ hS₁' hSinf

  have hW := two_mul_index_le_sum_ordDiff_D_add_natCard_doubleCoset_of_lt_five M H hℓ hℓM K x hx
    S₀ hS₀

  have hT : ∀ Q ∈ S₀, 0 ≤ Q.ord x := fun Q hQ => ((hS₀ Q).mp hQ).le
  have hTinf : ∀ Q ∈ Sinf, Q.ord x < 0 := fun Q hQ => (hSinf Q).mp hQ
  have hRH := sum_ordDiff_D_le_two_mul_genusFF_of_isSeparable K x htr inferInstance inferInstance
    S₀ hT Sinf hTinf
  have hsuminf : ∑ Q ∈ Sinf, (-Q.ord x - 1) = (Module.finrank K⟮x⟯ FB : ℤ) - Sinf.card := by
    have h1 : ∑ Q ∈ Sinf, (-Q.ord x - 1) = ∑ Q ∈ Sinf, (-Q.ord x) - ∑ Q ∈ Sinf, (1 : ℤ) := by
      rw [← Finset.sum_sub_distrib]
    rw [h1, sum_neg_ord_eq_finrank htr Sinf hSinf]
    simp
  rw [hsuminf] at hRH
  have hbinf' : (Sinf.card : ℤ) ≤ dcInf Γ := by exact_mod_cast hbinf
  change 2 * ((CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1)).index : ℤ) ≤
      _ + (dcZero Γ : ℤ) + (dc1728 Γ : ℤ) at hW
  linarith

end CharL


section CharZero

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

local notation "Γ" => CohCarrier.GammaH M H
local notation "FF" => laurentBaseChange (AlgebraicClosure ℚ) (qExpFunctionFieldC ℚ (CohCarrier.GammaH M H))

theorem charZero_bound (y : FF) (hy : (y : LaurentSeries ℚ̄) = jqModC ℚ̄)
    (hfull : Module.finrank ℚ̄⟮y⟯ FF = (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1)).index) :
    2 * genusFF ℚ̄ FF + dcInf Γ + dcZero Γ + dc1728 Γ ≤ Module.finrank ℚ̄⟮y⟯ FF + 2 := by
  have hΓ₁ : CongruenceSubgroup.Gamma1 M ≤ Γ := Gamma1_le_GammaH M H
  have hRH := two_mul_genusFF_add_card_fibres_le_finrank_add_two_of_gamma1_le M Γ hΓ₁ y hy
  obtain ⟨h₀, h₁, hinf⟩ := natCard_doubleCoset_le_card_fibres_of_finrank_eq_index M Γ hΓ₁ y hy hfull
  change dcZero Γ ≤ _ at h₀
  change dc1728 Γ ≤ _ at h₁
  change dcInf Γ ≤ _ at hinf
  omega

end CharZero


section Main

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [Fact ℓ.Prime]

local notation "Γ" => CohCarrier.GammaH M H
local notation "FF" => laurentBaseChange (AlgebraicClosure ℚ) (qExpFunctionFieldC ℚ (CohCarrier.GammaH M H))

scoped instance finiteIndex_gammaH : (CohCarrier.GammaH M H).FiniteIndex :=
  Subgroup.finiteIndex_of_le (Gamma1_le_GammaH M H)

omit [NeZero M] in
theorem coeffEmb_jqModC_mem : coeffEmb ℚ̄ (jqModC ℚ) ∈ FF :=
  coeffEmb_mem_laurentBaseChange ℚ̄ (intFormRatiosC_subset ℚ Γ (jqModC_mem_intFormRatiosC ℚ Γ))
theorem genusFF_le_residueField (hℓM : ¬ ℓ ∣ M) (A : ValuationSubring ℚ̄) (hA : A.LiesOverPrime ℓ) :
    genusFF ℚ̄ FF ≤ genusFF (ResidueField A) (qExpFunctionFieldC (ResidueField A) Γ) := by
  have : IsAlgClosed (ResidueField A) := ValuationSubring.isAlgClosed_residueField A
  have : CharP (ResidueField A) ℓ := charP_residueField A hA
  have hT : ModularGroup.T ∈ Γ := translation_mem_GammaH M H

  set y : FF := ⟨coeffEmb ℚ̄ (jqModC ℚ), coeffEmb_jqModC_mem M H⟩ with hydef
  have hy : (y : LaurentSeries ℚ̄) = jqModC ℚ̄ := by
    change (jqModC ℚ).map (algebraMap ℚ ℚ̄) = jqModC ℚ̄
    exact map_jqModC _
  obtain ⟨x, hx, htr, hfin, hle⟩ :=
    exists_transcendental_finiteDimensional_qExpFunctionFieldC_residueField ℚ̄ A Γ hT
  have := hfin

  have hdle : Module.finrank ℚ̄⟮y⟯ FF ≤ (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1)).index := by
    have h := finrank_adjoin_jqModC_laurentBaseChange_qExpFunctionFieldC_le_index ℚ̄ Γ hT
      (CohCarrier.GammaH M (H ⊔ Subgroup.zpowers (-1))) (GammaH_mono le_sup_left)
      (fun γ hγ => mem_or_neg_mem_of_mem_GammaH_sup (H := H) γ hγ) y hy
    rwa [GammaH_sup_eq] at h
  have hμle : (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1)).index ≤
      Module.finrank (ResidueField A)⟮x⟯ (qExpFunctionFieldC (ResidueField A) Γ) := by
    have h := index_gammaH_le_finrank_adjoin_jqModC_qExpFunctionFieldC_residueField M H hℓM A hA x hx
    rwa [GammaH_sup_eq] at h
  have hdbarle : Module.finrank (ResidueField A)⟮x⟯ (qExpFunctionFieldC (ResidueField A) Γ) ≤
      Module.finrank ℚ̄⟮y⟯ FF := hle y hy
  have hfull : Module.finrank ℚ̄⟮y⟯ FF = (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1)).index := by
    omega
  have hdeq : Module.finrank (ResidueField A)⟮x⟯ (qExpFunctionFieldC (ResidueField A) Γ) =
      Module.finrank ℚ̄⟮y⟯ FF := by omega

  have h0 := charZero_bound M H y hy hfull
  have hp : ℓ.Prime := Fact.out
  rcases le_or_gt 5 ℓ with hℓ5 | hℓ5
  · have hL := charL_bound_of_five_le M H (ResidueField A) hℓM hℓ5 x hx htr
    rw [hdeq] at hL
    have h0' : (2 * genusFF ℚ̄ FF + dcInf Γ + dcZero Γ + dc1728 Γ : ℤ) ≤
        (Module.finrank ℚ̄⟮y⟯ FF : ℤ) + 2 := by exact_mod_cast h0
    have : (genusFF ℚ̄ FF : ℤ) ≤ genusFF (ResidueField A) (qExpFunctionFieldC (ResidueField A) Γ) := by
      linarith
    exact_mod_cast this
  · have hL := charL_bound_of_lt_five M H (ResidueField A) hℓM hℓ5 x hx htr
    rw [hdeq, hfull] at hL
    have h0' : (2 * genusFF ℚ̄ FF + dcInf Γ + dcZero Γ + dc1728 Γ : ℤ) ≤
        (Module.finrank ℚ̄⟮y⟯ FF : ℤ) + 2 := by exact_mod_cast h0
    rw [hfull] at h0'
    have : (genusFF ℚ̄ FF : ℤ) ≤ genusFF (ResidueField A) (qExpFunctionFieldC (ResidueField A) Γ) := by
      linarith
    exact_mod_cast this

theorem main (hℓM : ¬ ℓ ∣ M) (k : Type*) [Field k] [IsAlgClosed k] [CharP k ℓ] :
    genusFF ℚ̄ (xHFunctionFieldBar M H) ≤ genusFF k (xHFunctionFieldC k M H) := by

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

  have hle := genusFF_le_residueField M H hℓM A hA
  change genusFF ℚ̄ (laurentBaseChange ℚ̄ (qExpFunctionFieldC ℚ (CohCarrier.GammaH M H))) ≤
    genusFF k (qExpFunctionFieldC k (CohCarrier.GammaH M H))
  rw [htrans]
  exact hle

end Main


end IgusaGenusLB

end ModularCurve

namespace ModularCurve

open IgusaGenusLB in
theorem genusFF_xHFunctionFieldBar_le_genusFF_xHFunctionFieldC_of_not_dvd
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M)
    (k : Type*) [Field k] [IsAlgClosed k] [CharP k ℓ] :
    genusFF (AlgebraicClosure ℚ) (ModularCurve.xHFunctionFieldBar M H) ≤
      genusFF k (ModularCurve.xHFunctionFieldC k M H) :=
  IgusaGenusLB.main M H hℓM k

end ModularCurve

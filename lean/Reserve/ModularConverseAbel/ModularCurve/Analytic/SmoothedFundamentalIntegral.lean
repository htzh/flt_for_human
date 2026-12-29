/-
  Integrals against the smoothed fundamental-domain partition.

  This module hosts the two analytic limit rows for the smoothed fundamental-domain
  partition of unity:
  * `FLT.Gamma0FundamentalSet.tendsto_integral_mul_smoothedFundamental`: for a
    `Γ`-invariant function `P`, the plane integral of `P` against the smoothed
    fundamental-domain partition times `y⁻²` tends to halfway the integral of `P`
    over the `Γ`-fundamental set;
  * `ModularCurve.tendsto_integral_mul_smoothedFundamental_mul_finsum_translate`:
    the integral of a weight-two-`Γ`-equivariant function times the smoothed
    partition times the `Γ`-translate sum of a compactly supported function tends
    to the integral of the product against the compactly supported function.

  Both proofs reuse the landed partition-of-unity API `ModularCurve.smoothedFundamental`
  and `ModularCurve.contDiff_and_finsum_smoothedFundamental_eq_one`
  (`ModularCurve/Analytic/SmoothedFundamental.lean`), the tiled transport
  `integral_gammaFundamentalSet_eq_finsum_integral_fd`
  (`ModularCurve/Analytic/PeterssonBoundaryUnfolding.lean`), and the group-action
  bookkeeping `finite_moving`/`im_smul_le_max` from
  `ModularForms/Analytic/LevelOneResidue.lean`.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_FLT_Gamma0FundamentalSet_tendsto_integral_mul_smoothedFundamental.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_tendsto_integral_mul_smoothedFundamental_mul_finsum_translate.lean

  spec-pin: Theorems/Thm_FLT_Gamma0FundamentalSet_tendsto_integral_mul_smoothedFundamental.lean
  spec-pin: P2M/Sol/S_FLT_Gamma0FundamentalSet_tendsto_integral_mul_smoothedFundamental.lean
  spec-pin: Theorems/Thm_ModularCurve_tendsto_integral_mul_smoothedFundamental_mul_finsum_translate.lean
  spec-pin: P2M/Sol/S_ModularCurve_tendsto_integral_mul_smoothedFundamental_mul_finsum_translate.lean
-/
module

public import Reserve.HeckeRefactor.PeterssonBoundaryUnfolding
public import Reserve.ModularConverseAbel.ModularCurve.Analytic.UnfoldingPrelude
public import Reserve.ModularConverseAbel.ModularCurve.Analytic.SmoothedFundamental
public import FLTForHuman.AutomorphicForm.UpperHalfPlane.ModularFundamentalDomain

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open UpperHalfPlane hiding I
open Filter Complex Set MeasureTheory MulAction
open ModularCurve.DivisorFunctionOf
open scoped MatrixGroups Topology Modular Pointwise NNReal ENNReal ComplexConjugate

namespace FLT.Gamma0FundamentalSet

local notation "𝕌" => UpperHalfPlane.upperHalfPlaneSet

private abbrev hT (Γ : Subgroup SL(2, ℤ)) (T : ℝ) : ℂ → ℝ :=
  ModularCurve.smoothedFundamental Γ T

private def HT (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (T : ℝ) (τ : ℍ) : ℝ :=
  ∑ᶠ γ : Γ, hT Γ T (((γ : SL(2, ℤ)) • τ : ℍ) : ℂ)

private theorem hT_continuous (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (T : ℝ) :
    Continuous (hT Γ T) :=
  ((ModularCurve.contDiff_and_finsum_smoothedFundamental_eq_one Γ T).1 0).continuous

private theorem hT_nonneg (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (T : ℝ) (z : ℂ) :
    0 ≤ hT Γ T z :=
  (ModularCurve.contDiff_and_finsum_smoothedFundamental_eq_one Γ T).2.2.2.1 z

private theorem hT_hasCompactSupport (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (T : ℝ) :
    HasCompactSupport (hT Γ T) :=
  (ModularCurve.contDiff_and_finsum_smoothedFundamental_eq_one Γ T).2.1

private theorem tsupport_hT (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (T : ℝ) :
    tsupport (hT Γ T) ⊆ 𝕌 :=
  (ModularCurve.contDiff_and_finsum_smoothedFundamental_eq_one Γ T).2.2.1

private theorem hT_eq_zero_of_im_nonpos (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] {T : ℝ}
    {z : ℂ} (hz : ¬ 0 < z.im) : hT Γ T z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_hT Γ T h)

private theorem finite_support (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (T : ℝ) (τ : ℍ) :
    (Function.support fun γ : Γ => hT Γ T (((γ : SL(2, ℤ)) • τ : ℍ) : ℂ)).Finite :=
  (ModularCurve.contDiff_and_finsum_smoothedFundamental_eq_one Γ T).2.2.2.2.1 τ

private theorem HT_le_one (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (T : ℝ) (τ : ℍ) :
    HT Γ T τ ≤ 1 :=
  (ModularCurve.contDiff_and_finsum_smoothedFundamental_eq_one Γ T).2.2.2.2.2.1 τ

private theorem HT_nonneg (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (T : ℝ) (τ : ℍ) :
    0 ≤ HT Γ T τ :=
  finsum_nonneg fun _ => hT_nonneg Γ T _

private theorem HT_eq_one (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] {T : ℝ} {τ : ℍ}
    (h : max τ.im τ.im⁻¹ ≤ T) : HT Γ T τ = 1 :=
  (ModularCurve.contDiff_and_finsum_smoothedFundamental_eq_one Γ T).2.2.2.2.2.2.1 τ h

private theorem tendsto_HT (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (τ : ℍ) :
    Tendsto (fun T : ℝ => HT Γ T τ) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (max τ.im τ.im⁻¹)] with T hT'
    exact (HT_eq_one Γ hT').symm)

private theorem hT_le_one (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (T : ℝ) (τ : ℍ) :
    hT Γ T τ ≤ 1 := by
  refine le_trans ?_ (HT_le_one Γ T τ)
  have := single_le_finsum (1 : Γ) (finite_support Γ T τ) fun γ => hT_nonneg Γ T _
  simpa [HT] using this

private theorem measurable_HT (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (T : ℝ) :
    Measurable (HT Γ T) := by
  have hterm : ∀ γ : Γ, Measurable fun τ : ℍ =>
      ENNReal.ofReal (hT Γ T (((γ : SL(2, ℤ)) • τ : ℍ) : ℂ)) := fun γ =>
    ENNReal.measurable_ofReal.comp
      ((hT_continuous Γ T).measurable.comp (continuous_coe.measurable.comp
        (continuous_const_smul (γ : SL(2, ℤ))).measurable))
  have hsum : Measurable fun τ : ℍ =>
      ∑' γ : Γ, ENNReal.ofReal (hT Γ T (((γ : SL(2, ℤ)) • τ : ℍ) : ℂ)) :=
    Measurable.tsum hterm
  have heq : HT Γ T = fun τ =>
      (∑' γ : Γ, ENNReal.ofReal (hT Γ T (((γ : SL(2, ℤ)) • τ : ℍ) : ℂ))).toReal := by
    funext τ
    have hfin := finite_support Γ T τ
    have hfin' : (Function.support fun γ : Γ =>
        ENNReal.ofReal (hT Γ T (((γ : SL(2, ℤ)) • τ : ℍ) : ℂ))).Finite :=
      hfin.subset fun γ hγ h0 => hγ (by
        have h0' : hT Γ T (((γ : SL(2, ℤ)) • τ : ℍ) : ℂ) = 0 := h0
        simp only [h0', ENNReal.ofReal_zero])
    rw [HT, finsum_eq_sum _ hfin, tsum_eq_sum (s := hfin'.toFinset)
        (fun γ hγ => by simpa using hγ), ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    have hsub : hfin.toFinset = hfin'.toFinset := by
      ext γ
      simp only [Set.Finite.mem_toFinset, Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact ⟨fun h => lt_of_le_of_ne (hT_nonneg Γ T _) (Ne.symm h), fun h => h.ne'⟩
    rw [hsub]
    exact Finset.sum_congr rfl fun γ _ => (ENNReal.toReal_ofReal (hT_nonneg Γ T _)).symm
  rw [heq]
  exact hsum.ennreal_toReal

private theorem integral_plane_eq_integral_uhp (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (P : ℍ → ℂ) (T : ℝ) :
    ∫ z : ℂ, P (ofComplex z) * (((z.im ^ 2)⁻¹ * hT Γ T z : ℝ) : ℂ) =
      ∫ τ : ℍ, P τ * (hT Γ T τ : ℂ) := by
  have mp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (Set.range UpperHalfPlane.coe)) :=
    ⟨measurable_coe, by rw [measurableEmbedding_coe.map_comap]⟩
  have hmeas : Measurable fun z : ℍ => (1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2 := by
    refine Measurable.pow_const (Measurable.const_div ?_ 1) 2
    exact UpperHalfPlane.continuous_im.measurable.subtype_mk
  symm
  calc ∫ τ : ℍ, P τ * (hT Γ T τ : ℂ)
      = ∫ τ : ℍ, (1 / NNReal.mk τ.im τ.im_pos.le : ℝ≥0) ^ 2 • (P τ * (hT Γ T τ : ℂ))
          ∂(volume.comap UpperHalfPlane.coe) := by
        rw [UpperHalfPlane.volume_def]
        exact integral_withDensity_eq_integral_smul hmeas _
    _ = ∫ τ : ℍ, (fun z : ℂ => P (ofComplex z) * (((z.im ^ 2)⁻¹ * hT Γ T z : ℝ) : ℂ))
          (τ : ℂ) ∂(volume.comap UpperHalfPlane.coe) := by
        refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
        have h0 : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_pos.ne'
        simp only [ofComplex_apply, NNReal.smul_def, Complex.real_smul, UpperHalfPlane.coe_im]
        push_cast
        field_simp
    _ = ∫ z in Set.range UpperHalfPlane.coe,
          P (ofComplex z) * (((z.im ^ 2)⁻¹ * hT Γ T z : ℝ) : ℂ) :=
        mp.integral_comp measurableEmbedding_coe
          (fun z : ℂ => P (ofComplex z) * (((z.im ^ 2)⁻¹ * hT Γ T z : ℝ) : ℂ))
    _ = ∫ z : ℂ, P (ofComplex z) * (((z.im ^ 2)⁻¹ * hT Γ T z : ℝ) : ℂ) := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
        rw [UpperHalfPlane.range_coe] at hz
        rw [hT_eq_zero_of_im_nonpos Γ hz]
        simp

private theorem tendsto_integral_HT (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (P : ℍ → ℂ) (hPm : AEStronglyMeasurable P volume)
    (hPi : IntegrableOn P (FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ) volume) :
    Tendsto (fun T : ℝ => ∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ,
        P τ * (HT Γ T τ : ℂ)) atTop
      (𝓝 (∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ, P τ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun τ => ‖P τ‖) ?_ ?_ hPi.norm ?_
  · refine Eventually.of_forall fun T => ?_
    exact hPm.restrict.mul (Complex.continuous_ofReal.measurable.comp
      (measurable_HT Γ T)).aestronglyMeasurable
  · refine Eventually.of_forall fun T => Eventually.of_forall fun τ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (HT_nonneg Γ T τ)]
    exact mul_le_of_le_one_right (norm_nonneg _) (HT_le_one Γ T τ)
  · refine Eventually.of_forall fun τ => ?_
    have := ((Complex.continuous_ofReal.tendsto 1).comp (tendsto_HT Γ τ)).const_mul (P τ)
    simpa using this

section Unfold

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (T : ℝ)

private scoped instance instFintypeQuot : Fintype (SL(2, ℤ) ⧸ Γ) := Fintype.ofFinite _

private def KH : Set ℍ := ((↑) : ℍ → ℂ) ⁻¹' tsupport (hT Γ T)

private theorem isCompact_KH : IsCompact (KH Γ T) := by
  refine isEmbedding_coe.isCompact_iff.2 ?_
  rw [KH, image_preimage_eq_of_subset]
  · exact hT_hasCompactSupport Γ T
  · intro z hz; exact ⟨⟨z, tsupport_hT Γ T hz⟩, rfl⟩

private theorem mem_KH_of_ne_zero {τ : ℍ} (h : hT Γ T τ ≠ 0) : τ ∈ KH Γ T := subset_tsupport _ h

private theorem exists_height_bound : ∃ C : ℝ, ∀ τ ∈ KH Γ T, max τ.im τ.im⁻¹ ≤ C := by
  have hc : ContinuousOn (fun τ : ℍ => max τ.im τ.im⁻¹) (KH Γ T) :=
    (UpperHalfPlane.continuous_im.max (UpperHalfPlane.continuous_im.inv₀
      fun τ => τ.im_pos.ne')).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_KH Γ T).bddAbove_image hc
  exact ⟨C, fun τ hτ => hC ⟨τ, hτ, rfl⟩⟩

private def Dfin : Finset SL(2, ℤ) :=
  (finite_moving (KH Γ T) (ModularGroup.truncatedFundamentalDomain (exists_height_bound Γ T).choose)
    (isCompact_KH Γ T) (ModularGroup.isCompact_truncatedFundamentalDomain _)).toFinset

private theorem mem_Dfin {δ : SL(2, ℤ)} {τ : ℍ} (hτ : τ ∈ KH Γ T) (hδ : δ • τ ∈ 𝒟) :
    δ ∈ Dfin Γ T := by
  simp only [Dfin, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨δ • τ, ⟨τ, hτ, rfl⟩, hδ, ?_⟩
  exact (im_smul_le_max δ τ).trans ((exists_height_bound Γ T).choose_spec τ hτ)

private theorem two_mul_eq_sum (P : ℍ → ℂ) {τ : ℍ}
    (hgood : τ ∈ FLT.ModularFundamentalDomain.goodSet) :
    (2 : ℂ) * (P τ * (hT Γ T τ : ℂ)) =
      ∑ δ ∈ Dfin Γ T, ((δ⁻¹ • (𝒟 : Set ℍ)).indicator (fun τ => P τ * (hT Γ T τ : ℂ)) τ) := by
  classical
  by_cases h0 : hT Γ T τ = 0
  · symm
    refine (Finset.sum_eq_zero fun δ _ => ?_).trans (by simp [h0])
    rw [Set.indicator_apply_eq_zero]
    intro _; simp [h0]
  have hτ : τ ∈ KH Γ T := mem_KH_of_ne_zero Γ T h0
  obtain ⟨δ₀, hpair⟩ := FLT.ModularFundamentalDomain.setOf_smul_mem_fd_eq_pair hgood
  have hmem : ∀ δ : SL(2, ℤ), δ • τ ∈ 𝒟 ↔ δ = δ₀ ∨ δ = -δ₀ := by
    intro δ
    have := Set.ext_iff.1 hpair δ
    simpa using this
  have hind : ∀ δ : SL(2, ℤ),
      (δ⁻¹ • (𝒟 : Set ℍ)).indicator (fun τ => P τ * (hT Γ T τ : ℂ)) τ =
      if δ • τ ∈ 𝒟 then P τ * (hT Γ T τ : ℂ) else 0 := by
    intro δ
    rw [Set.indicator_apply]
    simp only [Set.mem_inv_smul_set_iff]
  simp_rw [hind]
  rw [← Finset.sum_filter]
  have hfilter : (Dfin Γ T).filter (fun δ => δ • τ ∈ 𝒟) = {δ₀, -δ₀} := by
    ext δ
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => (hmem δ).1 h.2
    · intro h
      have hδ : δ • τ ∈ 𝒟 := (hmem δ).2 h
      exact ⟨mem_Dfin Γ T hτ hδ, hδ⟩
  rw [hfilter, Finset.sum_pair (FLT.ModularFundamentalDomain.ne_neg_self δ₀)]
  ring

variable {Γ}

variable (hΓ : (-1 : SL(2, ℤ)) ∈ Γ) (P : ℍ → ℂ) (hP : ∀ γ ∈ Γ, ∀ τ : ℍ, P (γ • τ) = P τ)
  (hPm : AEStronglyMeasurable P volume)
  (hPi : IntegrableOn P (FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ) volume)

include hP hPi in
private theorem integrableOn_translate (γ : SL(2, ℤ)) (hγ : γ ∈ Γ) (q : SL(2, ℤ) ⧸ Γ) :
    IntegrableOn P (γ • ((Quotient.out q)⁻¹ • (𝒟 : Set ℍ))) volume := by
  have h1 : IntegrableOn P ((Quotient.out q)⁻¹ • (𝒟 : Set ℍ)) volume :=
    hPi.mono_set (Set.subset_iUnion (fun q : SL(2, ℤ) ⧸ Γ => (Quotient.out q)⁻¹ • (𝒟 : Set ℍ)) q)
  have hemb : MeasurableEmbedding (fun w : ℍ => γ • w) :=
    (Homeomorph.smul γ (α := ℍ)).measurableEmbedding
  have key := (ModularCurve.measurePreserving_smul γ).integrableOn_comp_preimage hemb (f := P)
    (s := γ • ((Quotient.out q)⁻¹ • (𝒟 : Set ℍ)))
  rw [Set.preimage_smul, inv_smul_smul] at key
  have hfun : (P ∘ fun w : ℍ => γ • w) = P := funext fun w => hP γ hγ w
  rw [hfun] at key
  exact key.1 h1

private theorem inv_eq_mul_out_inv (δ : SL(2, ℤ)) :
    ∃ γ ∈ Γ, δ⁻¹ = γ * (Quotient.out (QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ))⁻¹ := by
  refine ⟨δ⁻¹ * Quotient.out (QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ), ?_, by group⟩
  have h : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ)) : SL(2, ℤ) ⧸ Γ) =
      QuotientGroup.mk δ := QuotientGroup.out_eq' _
  exact QuotientGroup.eq.1 h.symm

include hP hPi in
private theorem integrableOn_P_tile (δ : SL(2, ℤ)) : IntegrableOn P (δ⁻¹ • (𝒟 : Set ℍ)) volume := by
  obtain ⟨γ, hγ, hδ⟩ := inv_eq_mul_out_inv (Γ := Γ) δ
  rw [hδ, mul_smul]
  exact integrableOn_translate P hP hPi γ hγ _

include hP hPi in
private theorem integrableOn_PhT_tile (δ : SL(2, ℤ)) :
    IntegrableOn (fun τ => P τ * (hT Γ T τ : ℂ)) (δ⁻¹ • (𝒟 : Set ℍ)) volume := by
  refine (integrableOn_P_tile P hP hPi δ).mul_bdd (c := 1) ?_ ?_
  · exact (Complex.continuous_ofReal.comp ((hT_continuous Γ T).comp continuous_coe)).aestronglyMeasurable
  · refine Eventually.of_forall fun τ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hT_nonneg Γ T _)]
    exact hT_le_one Γ T τ

private theorem measurableSet_fd' : MeasurableSet (𝒟 : Set ℍ) := ModularGroup.isClosed_fd.measurableSet

open scoped Classical in
private theorem fiber_sum (q : SL(2, ℤ) ⧸ Γ) {w : ℍ} (hw : w ∈ 𝒟) :
    ∑ δ ∈ (Dfin Γ T).filter (fun δ => (QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ) = q),
        hT Γ T ((δ⁻¹ • w : ℍ) : ℂ) =
      HT Γ T ((Quotient.out q)⁻¹ • w) := by
  classical
  set σ : SL(2, ℤ) := Quotient.out q with hσ
  have hfin := finite_support Γ T (σ⁻¹ • w)
  rw [HT, finsum_eq_sum _ hfin, ← Finset.sum_filter_ne_zero]
  refine Finset.sum_bij' (fun δ hδ => (⟨δ⁻¹ * σ, ?_⟩ : Γ)) (fun γ _ => σ * ((γ : SL(2, ℤ)))⁻¹)
    ?_ ?_ ?_ ?_ ?_
  ·
    have hq' : (QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ) = q :=
      (Finset.mem_filter.1 (Finset.mem_filter.1 hδ).1).2
    have hq : (QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ) = QuotientGroup.mk σ := by
      rw [hq', hσ, QuotientGroup.out_eq']
    exact QuotientGroup.eq.1 hq
  · intro δ hδ
    have hne := (Finset.mem_filter.1 hδ).2
    simp only [Set.Finite.mem_toFinset, Function.mem_support]
    rw [smul_smul, mul_inv_cancel_right]
    exact hne
  · intro γ hγ
    simp only [Set.Finite.mem_toFinset, Function.mem_support] at hγ
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨?_, ?_⟩, ?_⟩
    · refine mem_Dfin Γ T (mem_KH_of_ne_zero Γ T hγ) ?_
      rw [smul_smul, smul_smul]
      simpa using hw
    · rw [QuotientGroup.mk_mul_of_mem _ (Γ.inv_mem γ.2), hσ, QuotientGroup.out_eq']
    · rw [mul_inv_rev, inv_inv, mul_smul]
      exact hγ
  · intro δ hδ
    simp only [mul_inv_rev, inv_inv]
    group
  · intro γ hγ
    ext
    simp only [mul_inv_rev, inv_inv]
    group
  · intro δ hδ
    rw [smul_smul, mul_inv_cancel_right]

include hΓ hP hPm hPi in
private theorem two_mul_integral_eq :
    2 * ∫ τ : ℍ, P τ * (hT Γ T τ : ℂ) =
      ∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ, P τ * (HT Γ T τ : ℂ) := by
  classical

  have hint : ∀ δ : SL(2, ℤ), Integrable (fun τ : ℍ =>
      (δ⁻¹ • (𝒟 : Set ℍ)).indicator (fun τ => P τ * (hT Γ T τ : ℂ)) τ) := fun δ =>
    (integrableOn_PhT_tile T P hP hPi δ).integrable_indicator (ModularCurve.measurableSet_smul_fd _)
  have hae : ∀ᵐ τ : ℍ, τ ∈ FLT.ModularFundamentalDomain.goodSet :=
    mem_ae_iff.2 FLT.ModularFundamentalDomain.volume_compl_goodSet
  have hA : 2 * ∫ τ : ℍ, P τ * (hT Γ T τ : ℂ) =
      ∑ δ ∈ Dfin Γ T, ∫ τ : ℍ, (δ⁻¹ • (𝒟 : Set ℍ)).indicator (fun τ => P τ * (hT Γ T τ : ℂ)) τ := by
    rw [← integral_const_mul, ← integral_finsetSum _ fun δ _ => hint δ]
    refine integral_congr_ae ?_
    filter_upwards [hae] with τ hτ
    rw [two_mul_eq_sum Γ T P hτ]

  have hB : ∀ δ : SL(2, ℤ),
      ∫ τ : ℍ, (δ⁻¹ • (𝒟 : Set ℍ)).indicator (fun τ => P τ * (hT Γ T τ : ℂ)) τ =
        ∫ w in (𝒟 : Set ℍ), P ((Quotient.out (QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ))⁻¹ • w) *
          (hT Γ T ((δ⁻¹ • w : ℍ) : ℂ) : ℂ) := by
    intro δ
    rw [integral_indicator (ModularCurve.measurableSet_smul_fd _), ModularCurve.setIntegral_smul_fd]
    refine setIntegral_congr_fun measurableSet_fd' fun w _ => ?_
    obtain ⟨γ, hγ, hδ⟩ := inv_eq_mul_out_inv (Γ := Γ) δ
    congr 1
    conv_lhs => rw [hδ, mul_smul, hP γ hγ]

  have hC : ∑ δ ∈ Dfin Γ T, ∫ w in (𝒟 : Set ℍ),
        P ((Quotient.out (QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ))⁻¹ • w) *
          (hT Γ T ((δ⁻¹ • w : ℍ) : ℂ) : ℂ) =
      ∑ q : SL(2, ℤ) ⧸ Γ, ∫ w in (𝒟 : Set ℍ),
        P ((Quotient.out q)⁻¹ • w) * (HT Γ T ((Quotient.out q)⁻¹ • w) : ℂ) := by
    rw [← Finset.sum_fiberwise (Dfin Γ T) (fun δ => (QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ))]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hintq : ∀ δ ∈ (Dfin Γ T).filter (fun δ => (QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ) = q),
        Integrable (fun w => P ((Quotient.out (QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ))⁻¹ • w) *
          (hT Γ T ((δ⁻¹ • w : ℍ) : ℂ) : ℂ)) (volume.restrict (𝒟 : Set ℍ)) := by
      intro δ hδ
      rw [(Finset.mem_filter.1 hδ).2]
      have h1 : IntegrableOn (fun w => P ((Quotient.out q)⁻¹ • w)) (𝒟 : Set ℍ) volume := by
        have hemb : MeasurableEmbedding (fun w : ℍ => (Quotient.out q)⁻¹ • w) :=
          (Homeomorph.smul (Quotient.out q)⁻¹ (α := ℍ)).measurableEmbedding
        have key := (ModularCurve.measurePreserving_smul (Quotient.out q)⁻¹).integrableOn_comp_preimage hemb
          (f := P) (s := (Quotient.out q)⁻¹ • (𝒟 : Set ℍ))
        rw [Set.preimage_smul, inv_smul_smul] at key
        exact key.2 (integrableOn_translate P hP hPi 1 Γ.one_mem q |>.congr_set_ae
          (by rw [one_smul]))
      refine h1.mul_bdd (c := 1) ?_ ?_
      · exact (Complex.continuous_ofReal.comp ((hT_continuous Γ T).comp
          (continuous_coe.comp (continuous_const_smul δ⁻¹)))).aestronglyMeasurable
      · refine Eventually.of_forall fun w => ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hT_nonneg Γ T _)]
        exact hT_le_one Γ T _
    rw [← integral_finsetSum _ hintq]
    refine setIntegral_congr_fun measurableSet_fd' fun w hw => ?_
    have hrew : ∀ δ ∈ (Dfin Γ T).filter (fun δ => (QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ) = q),
        P ((Quotient.out (QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ))⁻¹ • w) *
          (hT Γ T ((δ⁻¹ • w : ℍ) : ℂ) : ℂ) =
        P ((Quotient.out q)⁻¹ • w) * (hT Γ T ((δ⁻¹ • w : ℍ) : ℂ) : ℂ) := by
      intro δ hδ; rw [(Finset.mem_filter.1 hδ).2]
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, ← fiber_sum T q hw]
    push_cast
    rfl

  have hD : ∑ q : SL(2, ℤ) ⧸ Γ, ∫ w in (𝒟 : Set ℍ),
        P ((Quotient.out q)⁻¹ • w) * (HT Γ T ((Quotient.out q)⁻¹ • w) : ℂ) =
      ∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ, P τ * (HT Γ T τ : ℂ) := by
    have hi : IntegrableOn (fun τ => P τ * (HT Γ T τ : ℂ))
        (FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ) volume := by
      refine hPi.mul_bdd (c := 1) ?_ ?_
      · exact (Complex.continuous_ofReal.measurable.comp (measurable_HT Γ T)).aestronglyMeasurable
      · refine Eventually.of_forall fun τ => ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (HT_nonneg Γ T _)]
        exact HT_le_one Γ T _
    rw [FLT.Gamma0FundamentalSet.integral_gammaFundamentalSet_eq_finsum_integral_fd hΓ _ hi,
      finsum_eq_sum_of_fintype]
  rw [hA, Finset.sum_congr rfl fun δ _ => hB δ, hC, hD]

end Unfold

theorem tendsto_integral_mul_smoothedFundamental
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (hΓ : (-1 : SL(2, ℤ)) ∈ Γ)
    (P : ℍ → ℂ) (hP : ∀ γ ∈ Γ, ∀ τ : ℍ, P (γ • τ) = P τ)
    (hPm : AEStronglyMeasurable P volume)
    (hPi : IntegrableOn P (FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ) volume) :
    Tendsto (fun T : ℝ => ∫ z : ℂ, P (ofComplex z) *
        ((z.im ^ 2)⁻¹ * ModularCurve.smoothedFundamental Γ T z : ℝ)) atTop
      (𝓝 ((1 / 2 : ℂ) * ∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ, P τ)) := by
  have heq : ∀ T : ℝ, ∫ z : ℂ, P (ofComplex z) *
      ((z.im ^ 2)⁻¹ * ModularCurve.smoothedFundamental Γ T z : ℝ) =
      (1 / 2 : ℂ) * ∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ, P τ * (HT Γ T τ : ℂ) := by
    intro T
    rw [integral_plane_eq_integral_uhp Γ P T, ← two_mul_integral_eq T hΓ P hP hPm hPi]
    ring
  simp_rw [heq]
  exact (tendsto_integral_HT Γ P hPm hPi).const_mul _

end FLT.Gamma0FundamentalSet

namespace ModularCurve
namespace SmoothedTransportAux

local notation "𝕌" => UpperHalfPlane.upperHalfPlaneSet

private theorem sm_image (σ : SL(2, ℤ)) : sm σ '' 𝕌 = 𝕌 := by
  ext w
  constructor
  · rintro ⟨z, -, rfl⟩; exact im_sm_pos σ z
  · intro hw
    exact ⟨sm σ⁻¹ w, im_sm_pos _ _, by rw [← sm_mul, mul_inv_cancel, sm_one hw]⟩

private theorem continuousAt_ofComplex' {z : ℂ} (hz : 0 < z.im) : ContinuousAt ofComplex z :=
  (mdifferentiableAt_ofComplex hz).continuousAt

private theorem continuousOn_sm (σ : SL(2, ℤ)) : ContinuousOn (sm σ) 𝕌 := fun z hz =>
  (hasFDerivAt_sm σ hz).continuousAt.continuousWithinAt

private theorem hasFDerivAt_sm_smulFDeriv (σ : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    HasFDerivAt (sm σ) (UpperHalfPlane.smulFDeriv (σ : GL (Fin 2) ℝ) z) z := by
  have := (UpperHalfPlane.hasStrictFDerivAt_smul (σ : GL (Fin 2) ℝ) ⟨z, hz⟩).hasFDerivAt
  simp [sm, ModularGroup.sl_moeb] at this
  exact this

private theorem denom_ofComplex {σ : SL(2, ℤ)} {z : ℂ} (hz : 0 < z.im) :
    denom (σ : GL (Fin 2) ℝ) (ofComplex z) = denom (σ : GL (Fin 2) ℝ) z := by
  simp only [denom, coe_ofComplex hz]

private theorem denom_ne_zero' (σ : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    denom (σ : GL (Fin 2) ℝ) z ≠ 0 := by
  rw [← denom_ofComplex hz]; exact denom_ne_zero _ _

private theorem continuousOn_dsm (σ : SL(2, ℤ)) : ContinuousOn (dsm σ) 𝕌 := by
  have h : ContinuousOn (fun z : ℂ => 1 / denom (σ : GL (Fin 2) ℝ) z ^ 2) 𝕌 := by
    refine continuousOn_const.div ?_ fun z hz => pow_ne_zero _ (denom_ne_zero' σ hz)
    simp only [denom]
    exact ((continuous_const.mul continuous_id).add continuous_const).continuousOn.pow 2
  refine h.congr fun z hz => ?_
  simp only [dsm, denom_ofComplex (σ := σ) hz]

private theorem eq_zero_of_notMem {ψ : ℂ → ℂ} (hψV : tsupport ψ ⊆ 𝕌) {z : ℂ}
    (hz : ¬ 0 < z.im) : ψ z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hz (hψV h)

section CoV

variable (Γ : Subgroup SL(2, ℤ)) (F : ℂ → ℂ) (hF : Continuous F) (hFs : HasCompactSupport F)
  (hFU : tsupport F ⊆ 𝕌) (g : ℍ → ℂ) (hg : Continuous g)
  (hgw : ∀ γ ∈ Γ, ∀ τ : ℍ, g (γ • τ) = denom (γ : GL (Fin 2) ℝ) τ ^ 2 * g τ)
  (h : ℂ → ℂ) (hh : Continuous h) (hhs : HasCompactSupport h) (hhU : tsupport h ⊆ 𝕌)

include hg in
private theorem continuousOn_goc : ContinuousOn (fun z => g (ofComplex z)) 𝕌 := fun z hz =>
  (hg.continuousAt.comp (continuousAt_ofComplex' hz)).continuousWithinAt

private theorem det_identity (γ : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    ((|(UpperHalfPlane.smulFDeriv (γ : GL (Fin 2) ℝ) z).det| : ℝ) : ℂ) *
        denom (γ : GL (Fin 2) ℝ) z ^ 2 = conj (dsm γ z) := by
  have hdet : ((γ : GL (Fin 2) ℝ).det : ℝ) = 1 := by
    simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.det_coe]
  set d := denom (γ : GL (Fin 2) ℝ) z with hd
  have hd0 : d ≠ 0 := denom_ne_zero' γ hz
  have hdsm : dsm γ z = 1 / d ^ 2 := by rw [dsm, denom_ofComplex hz]
  have hn : (0 : ℝ) < ‖d‖ ^ 4 := by positivity
  have h1 : |(UpperHalfPlane.smulFDeriv (γ : GL (Fin 2) ℝ) z).det| = (‖d‖ ^ 4)⁻¹ := by
    rw [UpperHalfPlane.det_smulFDeriv, hdet, ← hd]
    simp [abs_of_pos hn]
  rw [h1, hdsm]
  have hkey : ((‖d‖ : ℝ) : ℂ) ^ 4 = d ^ 2 * conj d ^ 2 := by
    have : (d * conj d) = ((‖d‖ : ℝ) : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    calc ((‖d‖ : ℝ) : ℂ) ^ 4 = ((((‖d‖ : ℝ) : ℂ)) ^ 2) ^ 2 := by ring
      _ = (d * conj d) ^ 2 := by rw [this]
      _ = d ^ 2 * conj d ^ 2 := by ring
  have hc0 : conj d ≠ 0 := (map_ne_zero _).2 hd0
  push_cast
  rw [hkey, map_div₀, map_one, map_pow]
  field_simp

include hF hFU hg hgw hh hhU in
private theorem integral_term (γ : SL(2, ℤ)) (hγ : γ ∈ Γ) :
    ∫ z, g (ofComplex z) * h z * (F (sm γ z) * conj (dsm γ z)) =
      ∫ w, g (ofComplex w) * F w * h (sm γ⁻¹ w) := by
  set G : ℂ → ℂ := fun w => g (ofComplex w) * F w * h (sm γ⁻¹ w) with hG

  have hL : ∫ z, g (ofComplex z) * h z * (F (sm γ z) * conj (dsm γ z)) =
      ∫ z in 𝕌, g (ofComplex z) * h z * (F (sm γ z) * conj (dsm γ z)) := by
    rw [← integral_indicator isOpen_upperHalfPlaneSet.measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ 𝕌
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]; dsimp only
      rw [eq_zero_of_notMem hhU hz]; ring
  have hR : ∫ w, G w = ∫ w in 𝕌, G w := by
    rw [← integral_indicator isOpen_upperHalfPlaneSet.measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ 𝕌
    · rw [indicator_of_mem hw]
    · rw [indicator_of_notMem hw, hG]; dsimp only
      rw [eq_zero_of_notMem hFU hw]; ring
  rw [hL, hR, ← sm_image γ]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume isOpen_upperHalfPlaneSet.measurableSet
    (f' := fun z => UpperHalfPlane.smulFDeriv (γ : GL (Fin 2) ℝ) z)
    (fun z hz => (hasFDerivAt_sm_smulFDeriv γ hz).hasFDerivWithinAt)
    (fun z hz w hw hzw => sm_inj γ hz hw hzw) G]
  rw [sm_image]
  refine setIntegral_congr_fun isOpen_upperHalfPlaneSet.measurableSet fun z hz => ?_
  have hz' : 0 < z.im := hz
  simp only [hG]
  rw [sm_inv_sm γ hz', Complex.real_smul]

  have hgz : g (ofComplex (sm γ z)) = denom (γ : GL (Fin 2) ℝ) z ^ 2 * g (ofComplex z) := by
    rw [sm, ofComplex_coe, hgw γ hγ, denom_ofComplex hz']
  rw [hgz]
  have := det_identity γ hz'
  linear_combination -(g (ofComplex z) * F (sm γ z) * h z) * this

include hF hFU hg hh hhs hhU in
private theorem integrable_term (γ : SL(2, ℤ)) :
    Integrable fun z => g (ofComplex z) * h z * (F (sm γ z) * conj (dsm γ z)) := by
  have hc : Continuous fun z => (g (ofComplex z) * (F (sm γ z) * conj (dsm γ z))) * h z := by
    refine Complex.continuous_mul_of_tsupport_subset isOpen_upperHalfPlaneSet ((continuousOn_goc g hg).mul ?_) hh hhU
    exact ((hF.comp_continuousOn (continuousOn_sm γ)).mul
      (Complex.continuous_conj.comp_continuousOn (continuousOn_dsm γ)))
  have : (fun z => g (ofComplex z) * h z * (F (sm γ z) * conj (dsm γ z))) =
      fun z => (g (ofComplex z) * (F (sm γ z) * conj (dsm γ z))) * h z := by
    funext z; ring
  rw [this]
  exact hc.integrable_of_hasCompactSupport hhs.mul_left

include hF hFs hFU hg hh hhU in
private theorem integrable_term' (γ : SL(2, ℤ)) :
    Integrable fun w => g (ofComplex w) * F w * h (sm γ⁻¹ w) := by
  have hc : Continuous fun w => (g (ofComplex w) * h (sm γ⁻¹ w)) * F w :=
    Complex.continuous_mul_of_tsupport_subset isOpen_upperHalfPlaneSet ((continuousOn_goc g hg).mul
      (hh.comp_continuousOn (continuousOn_sm γ⁻¹))) hF hFU
  have : (fun w => g (ofComplex w) * F w * h (sm γ⁻¹ w)) =
      fun w => (g (ofComplex w) * h (sm γ⁻¹ w)) * F w := by
    funext w; ring
  rw [this]
  exact hc.integrable_of_hasCompactSupport hFs.mul_left

end CoV

private theorem main (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (F : ℂ → ℂ) (hF : Continuous F) (hFs : HasCompactSupport F) (hFU : tsupport F ⊆ 𝕌)
    (g : ℍ → ℂ) (hg : Continuous g)
    (hgw : ∀ γ ∈ Γ, ∀ τ : ℍ, g (γ • τ) = denom (γ : GL (Fin 2) ℝ) τ ^ 2 * g τ)
    (h : ℝ → ℂ → ℂ) (hh : ∀ T z, h T z = (ModularCurve.smoothedFundamental Γ T z : ℂ)) :
    (∀ T : ℝ, Integrable fun z : ℂ => g (ofComplex z) * h T z *
        ∑ᶠ γ : Γ, F (sm (γ : SL(2, ℤ)) z) * conj (dsm (γ : SL(2, ℤ)) z)) ∧
    Tendsto (fun T : ℝ => ∫ z : ℂ, g (ofComplex z) * h T z *
        ∑ᶠ γ : Γ, F (sm (γ : SL(2, ℤ)) z) * conj (dsm (γ : SL(2, ℤ)) z)) atTop
      (𝓝 (∫ z : ℂ, g (ofComplex z) * F z)) := by
  classical
  set sF := ModularCurve.smoothedFundamental Γ with hsF
  have hS := fun T => ModularCurve.contDiff_and_finsum_smoothedFundamental_eq_one Γ T

  have hfun : ∀ T, h T = fun z => ((sF T z : ℝ) : ℂ) := fun T => funext (hh T)
  have hhc : ∀ T, Continuous (h T) := fun T => by
    rw [hfun T]; exact Complex.continuous_ofReal.comp ((hS T).1 0).continuous
  have hhs : ∀ T, HasCompactSupport (h T) := fun T => by
    rw [hfun T]; exact (hS T).2.1.comp_left Complex.ofReal_zero
  have hhU : ∀ T, tsupport (h T) ⊆ 𝕌 := fun T => by
    rw [hfun T]
    exact (tsupport_comp_subset (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero _).trans (hS T).2.2.1

  set L := tsupport F with hL
  have hLc : IsCompact L := hFs
  have hfinA : ∀ T, {γ : SL(2, ℤ) | ∃ z ∈ tsupport (h T), sm γ z ∈ L}.Finite := fun T =>
    finite_moving' (hhs T) (hhU T) hLc hFU
  have hfinG : ∀ T, {γ : Γ | ∃ z ∈ tsupport (h T), sm (γ : SL(2, ℤ)) z ∈ L}.Finite := fun T =>
    (hfinA T).preimage (f := fun γ : Γ => (γ : SL(2, ℤ))) Subtype.val_injective.injOn
  set G : ℝ → Finset Γ := fun T => (hfinG T).toFinset with hG
  have hGmem : ∀ T (γ : Γ) z, h T z ≠ 0 → F (sm (γ : SL(2, ℤ)) z) ≠ 0 → γ ∈ G T := by
    intro T γ z hz hFz
    rw [hG, Set.Finite.mem_toFinset]
    exact ⟨z, subset_tsupport _ hz, subset_tsupport _ hFz⟩

  set term : Γ → ℂ → ℂ := fun γ z => F (sm (γ : SL(2, ℤ)) z) * conj (dsm (γ : SL(2, ℤ)) z) with hterm
  have hE1 : ∀ T, (fun z : ℂ => g (ofComplex z) * h T z * ∑ᶠ γ : Γ, term γ z) =
      fun z => ∑ γ ∈ G T, g (ofComplex z) * h T z * term γ z := by
    intro T; funext z
    by_cases hz : h T z = 0
    · simp [hz]
    · rw [finsum_eq_sum_of_support_subset _ (s := G T), Finset.mul_sum]
      intro γ hγ
      rw [Function.mem_support] at hγ
      exact hGmem T γ z hz (left_ne_zero_of_mul hγ)
  have hint : ∀ T, Integrable fun z : ℂ => g (ofComplex z) * h T z * ∑ᶠ γ : Γ, term γ z := by
    intro T
    rw [hE1 T]
    exact integrable_finsetSum _ fun γ _ =>
      integrable_term F hF hFU g hg (h T) (hhc T) (hhs T) (hhU T) (γ : SL(2, ℤ))
  refine ⟨hint, ?_⟩

  set H : ℝ → ℂ → ℂ := fun T w => ∑ᶠ γ : Γ, h T (sm (γ : SL(2, ℤ)) w) with hH
  have hHfin : ∀ T, ∀ w ∈ L, ∑ γ ∈ G T, h T (sm ((γ : SL(2, ℤ))⁻¹) w) = H T w := by
    intro T w hwL
    have hw : 0 < w.im := hFU hwL
    rw [hH]; dsimp only
    rw [← finsum_comp_equiv (Equiv.inv Γ) (f := fun γ : Γ => h T (sm (γ : SL(2, ℤ)) w))]
    simp only [Equiv.inv_apply, Subgroup.coe_inv]
    symm
    apply finsum_eq_sum_of_support_subset
    intro γ hγ
    rw [Function.mem_support] at hγ
    rw [Finset.mem_coe, hG, Set.Finite.mem_toFinset]
    refine ⟨sm ((γ : SL(2, ℤ))⁻¹) w, subset_tsupport _ hγ, ?_⟩
    rw [← sm_mul, mul_inv_cancel, sm_one hw]
    exact hwL
  have hE2 : ∀ T, ∫ z : ℂ, g (ofComplex z) * h T z * ∑ᶠ γ : Γ, term γ z =
      ∫ w : ℂ, g (ofComplex w) * F w * H T w := by
    intro T
    rw [hE1 T]
    have step1 : ∫ z : ℂ, ∑ γ ∈ G T, g (ofComplex z) * h T z * term γ z =
        ∑ γ ∈ G T, ∫ z : ℂ, g (ofComplex z) * h T z * term γ z :=
      integral_finsetSum (G T) fun γ _ =>
        integrable_term F hF hFU g hg (h T) (hhc T) (hhs T) (hhU T) (γ : SL(2, ℤ))
    have h1 : ∀ γ ∈ G T, ∫ z : ℂ, g (ofComplex z) * h T z * term γ z =
        ∫ w, g (ofComplex w) * F w * h T (sm ((γ : SL(2, ℤ))⁻¹) w) := fun γ _ =>
      integral_term Γ F hF hFU g hg hgw (h T) (hhc T) (hhU T) (γ : SL(2, ℤ)) γ.2
    have step2 : ∫ w : ℂ, ∑ γ ∈ G T, g (ofComplex w) * F w * h T (sm ((γ : SL(2, ℤ))⁻¹) w) =
        ∑ γ ∈ G T, ∫ w : ℂ, g (ofComplex w) * F w * h T (sm ((γ : SL(2, ℤ))⁻¹) w) :=
      integral_finsetSum (G T) fun γ _ =>
        integrable_term' F hF hFs hFU g hg (h T) (hhc T) (hhU T) (γ : SL(2, ℤ))
    rw [step1, Finset.sum_congr rfl h1, ← step2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    show ∑ γ ∈ G T, g (ofComplex w) * F w * h T (sm ((γ : SL(2, ℤ))⁻¹) w) =
      g (ofComplex w) * F w * H T w
    by_cases hwL : w ∈ L
    · rw [← Finset.mul_sum, hHfin T w hwL]
    · simp [image_eq_zero_of_notMem_tsupport hwL]

  have hHreal : ∀ T w, H T w =
      ((∑ᶠ γ : Γ, sF T (((γ : SL(2, ℤ)) • ofComplex w : ℍ) : ℂ) : ℝ) : ℂ) := by
    intro T w
    rw [hH]; dsimp only
    simp only [hh, sm]
    have key := AddMonoidHom.map_finsum (Complex.ofRealHom : ℝ →+* ℂ).toAddMonoidHom
      ((hS T).2.2.2.2.1 (ofComplex w))
    simpa using key.symm
  have hH01 : ∀ T w, ‖H T w‖ ≤ 1 := by
    intro T w
    rw [hHreal, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor
    · linarith [finsum_nonneg (f := fun γ : Γ => sF T (((γ : SL(2, ℤ)) • ofComplex w : ℍ) : ℂ))
        fun γ => (hS T).2.2.2.1 _]
    · exact (hS T).2.2.2.2.2.1 _
  have hHlim : ∀ w : ℂ, 0 < w.im → ∀ᶠ T in atTop, H T w = 1 := by
    intro w hw
    filter_upwards [eventually_ge_atTop (max (ofComplex w).im (ofComplex w).im⁻¹)] with T hT
    rw [hHreal, (hS T).2.2.2.2.2.2.1 _ hT]; simp

  have hgF : Continuous fun w => g (ofComplex w) * F w :=
    Complex.continuous_mul_of_tsupport_subset isOpen_upperHalfPlaneSet (continuousOn_goc g hg) hF hFU
  have hgFi : Integrable fun w => g (ofComplex w) * F w :=
    hgF.integrable_of_hasCompactSupport hFs.mul_left
  have hmeas : ∀ T, AEStronglyMeasurable (fun w => g (ofComplex w) * F w * H T w) volume := by
    intro T
    have : (fun w => g (ofComplex w) * F w * H T w) =
        fun w => ∑ γ ∈ G T, g (ofComplex w) * F w * h T (sm ((γ : SL(2, ℤ))⁻¹) w) := by
      funext w
      by_cases hwL : w ∈ L
      · rw [← Finset.mul_sum, hHfin T w hwL]
      · simp [image_eq_zero_of_notMem_tsupport hwL]
    rw [this]
    have hi : Integrable fun w : ℂ => ∑ γ ∈ G T, g (ofComplex w) * F w * h T (sm ((γ : SL(2, ℤ))⁻¹) w) :=
      integrable_finsetSum (G T) fun γ _ =>
        integrable_term' F hF hFs hFU g hg (h T) (hhc T) (hhU T) (γ : SL(2, ℤ))
    exact hi.aestronglyMeasurable
  have hdct : Tendsto (fun T => ∫ w : ℂ, g (ofComplex w) * F w * H T w) atTop
      (𝓝 (∫ w : ℂ, g (ofComplex w) * F w)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖g (ofComplex w) * F w‖)
      (Filter.Eventually.of_forall hmeas) (Filter.Eventually.of_forall fun T =>
        Filter.Eventually.of_forall fun w => ?_) hgFi.norm (Filter.Eventually.of_forall fun w => ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hH01 T w)
    · by_cases hw : 0 < w.im
      · refine (tendsto_const_nhds (x := g (ofComplex w) * F w)).congr' ?_
        filter_upwards [hHlim w hw] with T hT
        rw [hT, mul_one]
      · have : F w = 0 := eq_zero_of_notMem hFU hw
        simp [this]
  have : (fun T : ℝ => ∫ z : ℂ, g (ofComplex z) * h T z * ∑ᶠ γ : Γ, term γ z) =
      fun T => ∫ w : ℂ, g (ofComplex w) * F w * H T w := funext hE2
  rw [this]
  exact hdct

end SmoothedTransportAux

theorem tendsto_integral_mul_smoothedFundamental_mul_finsum_translate
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (F : ℂ → ℂ) (hF : Continuous F) (hFs : HasCompactSupport F)
    (hFU : tsupport F ⊆ {z : ℂ | 0 < z.im})
    (g : ℍ → ℂ) (hg : Continuous g)
    (hgw : ∀ γ ∈ Γ, ∀ τ : ℍ, g (γ • τ) = denom (γ : GL (Fin 2) ℝ) τ ^ 2 * g τ)
    (h : ℝ → ℂ → ℂ) (hh : ∀ T z, h T z = (ModularCurve.smoothedFundamental Γ T z : ℂ)) :
    (∀ T : ℝ, Integrable fun z : ℂ => g (ofComplex z) * h T z *
        ∑ᶠ γ : Γ, F (((γ : SL(2, ℤ)) • ofComplex z : ℍ) : ℂ) *
          conj (1 / denom ((γ : SL(2, ℤ)) : GL (Fin 2) ℝ) (ofComplex z) ^ 2)) ∧
    Tendsto (fun T : ℝ => ∫ z : ℂ, g (ofComplex z) * h T z *
        ∑ᶠ γ : Γ, F (((γ : SL(2, ℤ)) • ofComplex z : ℍ) : ℂ) *
          conj (1 / denom ((γ : SL(2, ℤ)) : GL (Fin 2) ℝ) (ofComplex z) ^ 2)) atTop
      (𝓝 (∫ z : ℂ, g (ofComplex z) * F z)) := by
  simpa only [sm, dsm] using
    SmoothedTransportAux.main Γ F hF hFs hFU g hg hgw h hh

end ModularCurve

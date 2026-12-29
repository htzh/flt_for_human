/-
The unipotent average of a realisation, the local insertion, and the `K`-finite span.

The unipotent average `∫ u, φ (u(n) g)` of a realisation against its Whittaker coefficient, the local insertion that peels one place at a time, and the `K`-finite span that carries the average back to a finite sum of translates.

## The seam

This module is the home of the vocabulary the later modules of the row import: the
public declarations below are stated exactly as the pin states them, so a later module
imports them instead of re-proving them.  The module's private development (the unipotent
average, the peel of one place, the `K`-finite span, and the pairing's covariance) is
proved here: every declaration carries the pin's proof.

The pin's two inlined blocks are imported, not transcribed: the F-level pairing
(`AutomorphicForm/Adelic/PeterssonSlabPairing.lean`) and the `RightConvRegularity`
bundle (`AutomorphicForm/Adelic/RightConvRegularity.lean`).

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/S_AutomorphicForm_exists_setLIntegral_sub_sum_translate_sq_lt_of_agreesAwayFromFinite_of_coversModCentre_ample.lean>

spec-pin: Theorems/Thm_AutomorphicForm_exists_setLIntegral_sub_sum_translate_sq_lt_of_agreesAwayFromFinite_of_coversModCentre_ample.lean
spec-pin: P2M/Sol/S_AutomorphicForm_exists_setLIntegral_sub_sum_translate_sq_lt_of_agreesAwayFromFinite_of_coversModCentre_ample.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.Basic
public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.PeterssonSlabPairing
public import FLTForHuman.AutomorphicForm.Adelic.RightConvRegularity
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.SlabCovering
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.SlabCoveringTheorems
public import FLTForHuman.AutomorphicForm.Adelic.TestFnTop
public import FLTForHuman.NumberTheory.AdelicHaar.MulRightInvariant
public import FLTForHuman.AutomorphicForm.Adelic.HeckeCosetSeam
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerCoefficient
public import FLTForHuman.RepTheory.LocalLanglands.UnramifiedWhittaker
public import FLTForHuman.AutomorphicForm.Adelic.KfSmoothTensor
public import FLTForHuman.NumberTheory.AdelicDock.LocalEmbedding
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.Defs
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.AmpleWindowData
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.CompactSlabComparison

public import FLTForHuman.AutomorphicForm.Adelic.ShellMeasureIntegral
public import FLTForHuman.AutomorphicForm.Adelic.RightTranslateSpan
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CentralCharacter
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.SlabVolume
public import FLTForHuman.NumberTheory.AdelicHaar.PlaceMeasure
public import FLTForHuman.NumberTheory.NumberField.GlobalAddChar.Circle
public import FLTForHuman.AutomorphicForm.Adelic.LsXiBound
public import FLTForHuman.AutomorphicForm.Adelic.RightConvSupBound
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

set_option autoImplicit false
-- the row's statements bind `letI`/instances for the adelic measures
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory Matrix Filter Topology
open NumberField.AdelicHaar
open AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open FundamentalDomainSlab AdelicDock HeckeIntegralSeam UnramifiedWhittaker
open scoped Classical ENNReal NNReal ProbabilityTheory nonZeroDivisors

attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.glBorel
attribute [local instance] NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.borelSpace_glBorel
attribute [local instance] NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar

noncomputable section

open CompactSlabComparison
open FundamentalDomainSlab NumberField.TateGlobal
open AutomorphicForm.WindowedSiegel IsDedekindDomain LocalGL2 AdelicDock Filter Topology
open scoped Pointwise ENNReal

namespace AutomorphicForm

variable {K : Type} [Field K] [NumberField K]


attribute [local instance] NumberField.AdelicHaar.borelSpace_glBorel NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.glBorel NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.isAddHaarMeasure_adelicAddHaar RightConvRegularity.instNG RightConvRegularity.instNS NumberField.AdeleRing.secondCountableTopology

namespace UnipotentAverage

private theorem translate_mem_translateSpan {f y : AdelicGL2 (𝓞 K) K → ℂ} (hy : y ∈ translateSpan K f)
    (g : AdelicGL2 (𝓞 K) K) : (fun z => y (z * g)) ∈ translateSpan K f := by
  rw [mem_translateSpan_iff] at hy ⊢
  induction hy using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨h, rfl⟩ := hu
    exact Submodule.subset_span ⟨g * h, by funext z; simp only [mul_assoc]⟩
  | zero => exact Submodule.zero_mem _
  | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
  | smul r u _ hu => exact Submodule.smul_mem _ r hu

theorem translate_mem_sup {f f' x : AdelicGL2 (𝓞 K) K → ℂ}
    (hx : x ∈ translateSpan K f ⊔ translateSpan K f') (g : AdelicGL2 (𝓞 K) K) :
    (fun z => x (z * g)) ∈ translateSpan K f ⊔ translateSpan K f' := by
  obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_, translate_mem_translateSpan hy g, _, translate_mem_translateSpan hy' g, rfl⟩

theorem isMatchVector_translate_unipotent_of_adapted (D : Set (AdelicGL2 (𝓞 K) K))
    (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) (ω : (AdeleRing (𝓞 K) K)ˣ → ℂ) (N : Ideal (𝓞 K))
    (exc : Finset (HeightOneSpectrum (𝓞 K))) (a b : HeightOneSpectrum (𝓞 K) → ℂ) {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hφ : IsMatchVector K D ψ ω N exc a b φ) {x : AdeleRing (𝓞 K) K} (hx : Adapted K N exc x) :
    IsMatchVector K D ψ ω N exc a b (fun z => φ (z * unipotentGL2 x)) := by
  obtain ⟨z₀, hz₀, hℓ⟩ := hx
  have h₁ := isMatchVector_mul_right_of_glFin_mem D ψ ω N exc a b hφ (z₀⁻¹ * unipotentGL2 x) hℓ
  have h₂ := isMatchVector_mul_right_of_mem_excPlaces D ψ ω N exc a b h₁ z₀ hz₀
  have hfun : (fun w : AdelicGL2 (𝓞 K) K => φ (w * z₀ * (z₀⁻¹ * unipotentGL2 x)))
      = fun w => φ (w * unipotentGL2 x) := by
    funext w; rw [mul_assoc, mul_inv_cancel_left]
  exact hfun ▸ h₂

theorem neg_mem_integralOutside {exc : Finset (HeightOneSpectrum (𝓞 K))} {x : AdeleRing (𝓞 K) K}
    (hx : x ∈ integralOutside exc) : -x ∈ integralOutside exc := by
  intro v hv
  have h := hx v hv
  exact neg_mem h

theorem detNorm_unipotentGL2 (x : AdeleRing (𝓞 K) K) : detNorm (unipotentGL2 x) = 1 := by
  show ideleNorm K (Matrix.GeneralLinearGroup.det (unipotentGL2 x)) = 1
  have h : Matrix.GeneralLinearGroup.det (unipotentGL2 (R := AdeleRing (𝓞 K) K) x) = 1 := by
    ext
    simp [unipotentGL2, Matrix.det_fin_two]
  rw [h]
  exact (NumberField.TateGlobal.mem_normOneIdeles_iff (F := K) 1).mp (one_mem _)

theorem setIntegral_norm_sq_comp_mul_right {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hΓ : ∀ (γ : GL (Fin 2) K) (w : AdelicGL2 (𝓞 K) K), φ (globalPoints (𝓞 K) K γ * w) = φ w)
    {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ}
    (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β))) (hSs : S ⊆ detSlab K α β)
    {g : AdelicGL2 (𝓞 K) K} (hg : detNorm g = 1) :
    ∫ w in S, ‖φ (w * g)‖ ^ 2 ∂(haarGL K) = ∫ w in S, ‖φ w‖ ^ 2 ∂(haarGL K) := by
  haveI : (haarGL K).IsMulRightInvariant := NumberField.AdelicHaar.isMulRightInvariant_adelicGLHaar K
  have hslab : (fun w : AdelicGL2 (𝓞 K) K => w * g⁻¹) ⁻¹' detSlab K α β = detSlab K α β := by
    ext w
    show detNorm (w * g⁻¹) ∈ Set.Icc α β ↔ detNorm w ∈ Set.Icc α β
    rw [detNorm_mul, detNorm_inv, hg, inv_one, mul_one]
  have hSg := isFundamentalDomain_image_mul_right (rationalPoints K) (haarGL K) hS g hslab
  have hsub : (fun w : AdelicGL2 (𝓞 K) K => w * g) '' S ⊆ detSlab K α β := by
    have := image_mul_right_subset_detSlab hSs g
    rwa [hg, mul_one, mul_one] at this
  have hinv : ∀ (γ : ↥(rationalPoints K)) (w : AdelicGL2 (𝓞 K) K), ‖φ (γ • w)‖ ^ 2 = ‖φ w‖ ^ 2 := by
    rintro ⟨_, γ, rfl⟩ w
    simp only [Subgroup.smul_def, smul_eq_mul]
    rw [hΓ]
  haveI : SMulInvariantMeasure ↥(rationalPoints K) (AdelicGL2 (𝓞 K) K) ((haarGL K).restrict (detSlab K α β)) :=
    CompactSlabComparison.smulInvariantMeasure_detSlab α β
  have key := hSg.setIntegral_eq hS (f := fun w => ‖φ w‖ ^ 2) hinv
  rw [Measure.restrict_restrict₀ hSg.nullMeasurableSet, Measure.restrict_restrict₀ hS.nullMeasurableSet,
    Set.inter_eq_self_of_subset_left hsub, Set.inter_eq_self_of_subset_left hSs] at key
  rw [← key]
  exact (measurePreserving_mul_right (haarGL K) g).restrict_image_emb (measurableEmbedding_mulRight g) S
    |>.integral_comp (measurableEmbedding_mulRight g) (fun w => ‖φ w‖ ^ 2)

theorem secondCountableTopology_adelicGL2 [SecondCountableTopology (AdeleRing (𝓞 K) K)] :
    SecondCountableTopology (AdelicGL2 (𝓞 K) K) := by
  haveI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → AdeleRing (𝓞 K) K))
  haveI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  exact (Units.isInducing_embedProduct (M := Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K))).secondCountableTopology

theorem whittaker_average (D : Set (AdelicGL2 (𝓞 K) K)) {ψ : AddChar (AdeleRing (𝓞 K) K) ℂ}
    (hψ : IsGlobalAddChar K ψ) {φ : AdelicGL2 (𝓞 K) K → ℂ} (hφc : Continuous φ) (hφb : SlabBounded K φ)
    {B : AdeleRing (𝓞 K) K → ℂ} (hB_int : Integrable B (adelicAddHaar (𝓞 K) K)) {Φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hΦ : ∀ h : AdelicGL2 (𝓞 K) K, Φ h = ∫ x, B x * φ (h * unipotentGL2 x) ∂(adelicAddHaar (𝓞 K) K))
    (α : K) (g : AdelicGL2 (𝓞 K) K) :
    whittakerCoefficient K (pinsOf K D) ψ Φ α g
        = ∫ t, B t * whittakerCoefficient K (pinsOf K D) ψ (fun z => φ (z * unipotentGL2 t)) α g
            ∂(adelicAddHaar (𝓞 K) K) ∧
      Integrable (fun t => B t * whittakerCoefficient K (pinsOf K D) ψ (fun z => φ (z * unipotentGL2 t)) α g)
        (adelicAddHaar (𝓞 K) K) := by
  haveI : SecondCountableTopology (AdeleRing (𝓞 K) K) := NumberField.AdeleRing.secondCountableTopology K
  set ν : Measure (AdeleRing (𝓞 K) K) := (pinsOf K D).ν
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_cond_adelicBox (K := K)
  obtain ⟨M, hM⟩ := hφb (detNorm g) (detNorm g) (detNorm_pos g)
  have hMg : ∀ q t : AdeleRing (𝓞 K) K, ‖φ (unipotentGL2 q * g * unipotentGL2 t)‖ ≤ M := fun q t => hM _ (by
    show detNorm (unipotentGL2 q * g * unipotentGL2 t) ∈ Set.Icc (detNorm g) (detNorm g)
    rw [detNorm_mul, detNorm_mul, detNorm_unipotentGL2, detNorm_unipotentGL2, one_mul, mul_one]
    exact ⟨le_rfl, le_rfl⟩)
  have hint' : Integrable (fun p : AdeleRing (𝓞 K) K × AdeleRing (𝓞 K) K =>
      B p.2 * (φ (unipotentGL2 p.1 * g * unipotentGL2 p.2) * ψ (-(algebraMap K (AdeleRing (𝓞 K) K) α * p.1))))
      (ν.prod (adelicAddHaar (𝓞 K) K)) := by
    have hmeas : AEStronglyMeasurable (fun p : AdeleRing (𝓞 K) K × AdeleRing (𝓞 K) K =>
        B p.2 * (φ (unipotentGL2 p.1 * g * unipotentGL2 p.2) * ψ (-(algebraMap K (AdeleRing (𝓞 K) K) α * p.1))))
        (ν.prod (adelicAddHaar (𝓞 K) K)) := by
      refine (hB_int.aestronglyMeasurable.comp_snd).mul ?_
      refine Continuous.aestronglyMeasurable ?_
      exact (hφc.comp (((continuous_unipotentGL2.comp continuous_fst).mul continuous_const).mul
        (continuous_unipotentGL2.comp continuous_snd))).mul
        (hψ.continuous.comp (continuous_const.mul continuous_fst).neg)
    refine ((hB_int.norm.comp_snd ν).mul_const M).mono' hmeas (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, norm_apply_eq_one_of_isGlobalAddChar K hψ, mul_one]
    exact mul_le_mul_of_nonneg_left (hMg p.1 p.2) (norm_nonneg _)
  have hint : Integrable (Function.uncurry fun q t : AdeleRing (𝓞 K) K =>
      B t * (φ (unipotentGL2 q * g * unipotentGL2 t) * ψ (-(algebraMap K (AdeleRing (𝓞 K) K) α * q))))
      (ν.prod (adelicAddHaar (𝓞 K) K)) := hint'
  refine ⟨?_, ?_⟩
  · calc whittakerCoefficient K (pinsOf K D) ψ Φ α g
        = ∫ q, ∫ t, B t * (φ (unipotentGL2 q * g * unipotentGL2 t)
            * ψ (-(algebraMap K (AdeleRing (𝓞 K) K) α * q))) ∂(adelicAddHaar (𝓞 K) K) ∂ν := by
          unfold whittakerCoefficient
          refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
          simp only [hΦ (unipotentGL2 q * g), ← integral_mul_const, mul_assoc]
      _ = ∫ t, ∫ q, B t * (φ (unipotentGL2 q * g * unipotentGL2 t)
            * ψ (-(algebraMap K (AdeleRing (𝓞 K) K) α * q))) ∂ν ∂(adelicAddHaar (𝓞 K) K) :=
          integral_integral_swap hint
      _ = _ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          dsimp only
          rw [integral_const_mul]
          rfl
  · refine hint.integral_prod_right.congr (Filter.Eventually.of_forall fun t => ?_)
    show ∫ q, B t * (φ (unipotentGL2 q * g * unipotentGL2 t) * ψ (-(algebraMap K (AdeleRing (𝓞 K) K) α * q))) ∂ν
      = _
    rw [integral_const_mul]
    rfl

theorem peterssonIntegral_average {α β : ℝ} (hα : 0 < α) (s : ℝ) {S : Set (AdelicGL2 (𝓞 K) K)}
    (hSs : S ⊆ detSlab K α β) (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β)))
    {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hφΓ : ∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), φ (globalPoints (𝓞 K) K γ * g) = φ g) (hφc : Continuous φ)
    (hφmem : ∀ y : AdelicGL2 (𝓞 K) K, MemLp (fun z => φ (z * y)) 2 ((haarGL K).restrict S))
    {f : AdelicGL2 (𝓞 K) K → ℂ} (hf : MemLp f 2 ((haarGL K).restrict S)) {B : AdeleRing (𝓞 K) K → ℂ}
    (hB_int : Integrable B (adelicAddHaar (𝓞 K) K)) {Φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hΦ : ∀ h : AdelicGL2 (𝓞 K) K, Φ h = ∫ x, B x * φ (h * unipotentGL2 x) ∂(adelicAddHaar (𝓞 K) K))
    (y : AdelicGL2 (𝓞 K) K) :
    peterssonIntegral K s S (fun z => Φ (z * y)) f
      = ∫ t, B t * peterssonIntegral K s S (fun z => φ (z * (y * unipotentGL2 t))) f ∂(adelicAddHaar (𝓞 K) K) := by
  haveI : SecondCountableTopology (AdeleRing (𝓞 K) K) := NumberField.AdeleRing.secondCountableTopology K
  haveI : SecondCountableTopology (AdelicGL2 (𝓞 K) K) := secondCountableTopology_adelicGL2
  set μA : Measure (AdeleRing (𝓞 K) K) := adelicAddHaar (𝓞 K) K with hμA
  set μS : Measure (AdelicGL2 (𝓞 K) K) := (haarGL K).restrict S with hμS
  haveI : SFinite μA := by rw [hμA]; infer_instance
  haveI : SFinite μS := by rw [hμS]; infer_instance
  have hwt_meas : AEStronglyMeasurable (fun w => detNorm w ^ (-s)) μS :=
    (continuous_detNorm_rpow (-s)).aestronglyMeasurable
  have hwt_bound : ∀ᵐ w ∂μS, ‖detNorm w ^ (-s)‖ ≤ max (α ^ (-s)) (β ^ (-s)) := by
    have hμS' : μS = ((haarGL K).restrict (detSlab K α β)).restrict S := by
      rw [hμS, Measure.restrict_restrict_of_subset hSs]
    rw [hμS']
    refine ae_restrict_of_ae ((ae_restrict_mem (measurableSet_detSlab (K := K) α β)).mono fun w hw => ?_)
    exact rpow_le_of_mem_detSlab hα (-s) hw
  set F : AdeleRing (𝓞 K) K × AdelicGL2 (𝓞 K) K → ℂ := fun p =>
    B p.1 * (φ (p.2 * (y * unipotentGL2 p.1)) * (starRingEnd ℂ) (f p.2) * ((detNorm p.2 ^ (-s) : ℝ) : ℂ)) with hF
  have hφnorm : ∀ t : AdeleRing (𝓞 K) K,
      ∫ w in S, ‖φ (w * (y * unipotentGL2 t))‖ ^ 2 ∂(haarGL K) = ∫ w in S, ‖φ (w * y)‖ ^ 2 ∂(haarGL K) := by
    intro t
    have hdet : detNorm (y * unipotentGL2 t * y⁻¹) = 1 := by
      rw [detNorm_mul, detNorm_mul, detNorm_unipotentGL2, mul_one, detNorm_inv, mul_inv_cancel₀ (detNorm_pos y).ne']
    have h := setIntegral_norm_sq_comp_mul_right (φ := fun w => φ (w * y))
      (fun γ w => by
        show φ (globalPoints (𝓞 K) K γ * w * y) = φ (w * y)
        rw [mul_assoc, hφΓ]) hS hSs hdet
    refine Eq.trans ?_ h
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    show ‖φ (w * (y * unipotentGL2 t))‖ ^ 2 = ‖φ (w * (y * unipotentGL2 t * y⁻¹) * y)‖ ^ 2
    rw [mul_assoc w, inv_mul_cancel_right]
  have hF_meas : AEStronglyMeasurable F (μA.prod μS) := by
    rw [hF]
    refine (hB_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (μ := μA) (ν := μS))).mul
      (AEStronglyMeasurable.mul (AEStronglyMeasurable.mul ?_ ?_) ?_)
    · exact (hφc.comp (continuous_snd.mul (continuous_const.mul
        (continuous_unipotentGL2.comp continuous_fst)))).aestronglyMeasurable
    · exact (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := μA) (ν := μS))
    · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hwt_meas).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := μA) (ν := μS))
  have hCw : 0 ≤ max (α ^ (-s)) (β ^ (-s)) := le_max_of_le_left (Real.rpow_nonneg hα.le _)
  have hG : MemLp (fun w => ‖f w‖ * ‖detNorm w ^ (-s)‖) 2 μS := by
    refine (hf.norm.const_mul (max (α ^ (-s)) (β ^ (-s)))).of_le
      (hf.aestronglyMeasurable.norm.mul hwt_meas.norm) (hwt_bound.mono fun w hw => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.norm_of_nonneg (mul_nonneg hCw (norm_nonneg _)), mul_comm (max _ _)]
    exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
  set C : ℝ := (∫ w in S, ‖φ (w * y)‖ ^ 2 ∂(haarGL K)) ^ (1 / 2 : ℝ)
      * (∫ w, (‖f w‖ * ‖detNorm w ^ (-s)‖) ^ (2 : ℝ) ∂μS) ^ (1 / 2 : ℝ) with hC
  have hsection : ∀ t : AdeleRing (𝓞 K) K, ∫ w, ‖F (t, w)‖ ∂μS ≤ ‖B t‖ * C := by
    intro t
    simp only [hF, norm_mul, Complex.norm_conj, Complex.norm_real]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μS) Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun w => norm_nonneg (φ (w * (y * unipotentGL2 t))))
      (Filter.Eventually.of_forall fun w => mul_nonneg (norm_nonneg (f w)) (norm_nonneg (detNorm w ^ (-s))))
      (by simpa using (hφmem (y * unipotentGL2 t)).norm) (by simpa using hG)
    refine le_trans (le_of_eq ?_) (hH.trans (le_of_eq ?_))
    · refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp only [mul_assoc]
    · rw [hC]
      congr 2
      rw [hμS, ← hφnorm t]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp only [Real.rpow_two]
  have hFint : Integrable F (μA.prod μS) := by
    refine (integrable_prod_iff hF_meas).2 ⟨Filter.Eventually.of_forall fun t => ?_, ?_⟩
    · simp only [hF]
      exact (integrable_mul_conj_mul (hφmem (y * unipotentGL2 t)) hf hwt_meas hwt_bound).const_mul (B t)
    · refine (hB_int.norm.mul_const C).mono' hF_meas.norm.integral_prod_right'
        (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hsection t
  calc peterssonIntegral K s S (fun z => Φ (z * y)) f
      = ∫ w, (∫ t, B t * φ (w * (y * unipotentGL2 t)) ∂μA) * (starRingEnd ℂ) (f w)
          * ((detNorm w ^ (-s) : ℝ) : ℂ) ∂μS := by
        show ∫ w in S, Φ (w * y) * (starRingEnd ℂ) (f w) * _ ∂(haarGL K) = _
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        simp only [hΦ (w * y), mul_assoc]
    _ = ∫ w, ∫ t, F (t, w) ∂μA ∂μS := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        simp only [hF]
        rw [← integral_mul_const, ← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        simp only; ring
    _ = ∫ t, ∫ w, F (t, w) ∂μS ∂μA := (integral_prod_symm F hFint).symm.trans (integral_prod F hFint)
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        simp only [hF]
        rw [peterssonIntegral_eq, ← integral_const_mul]

end UnipotentAverage

namespace UnipotentAverage

theorem peterssonIntegral_rightConv_eq_integral [SigmaFinite (adelicGLHaar (Fin 2) (𝓞 K) K)] (s : ℝ)
    (S : Set (AdelicGL2 (𝓞 K) K))
    (ξ R F : AdelicGL2 (𝓞 K) K → ℂ) (g₀ : AdelicGL2 (𝓞 K) K)
    (hint : Integrable (Function.uncurry fun (g y : AdelicGL2 (𝓞 K) K) =>
        ξ g * (starRingEnd ℂ) (R (g * g₀ * y) * F y) *
          ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (-s) : ℝ) : ℂ))
      (((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S).prod (adelicGLHaar (Fin 2) (𝓞 K) K))) :
    peterssonIntegral K s S ξ (fun z => rightConv K R F (z * g₀)) =
      ∫ y, (starRingEnd ℂ) (F y) * peterssonIntegral K s S ξ (fun z => R (z * g₀ * y))
        ∂(adelicGLHaar (Fin 2) (𝓞 K) K) := by
  unfold peterssonIntegral
  simp only [rightConv_apply]
  have hinner : ∀ g : AdelicGL2 (𝓞 K) K,
      ξ g * (starRingEnd ℂ) (∫ y, R (g * g₀ * y) * F y ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) *
          ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (-s) : ℝ) : ℂ) =
        ∫ y, ξ g * (starRingEnd ℂ) (R (g * g₀ * y) * F y) *
          ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (-s) : ℝ) : ℂ)
          ∂(adelicGLHaar (Fin 2) (𝓞 K) K) := by
    intro g
    rw [← integral_conj, ← integral_const_mul, ← integral_mul_const]
  simp_rw [hinner]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  beta_reduce
  rw [map_mul]
  ring

private theorem lintegral_enorm_sq_le_of_isCoveredBy {D S : Set (AdelicGL2 (𝓞 K) K)} {a b : ℝ}
    {N : Finset (AdeleRing (𝓞 K) K)ˣ} {f : AdelicGL2 (𝓞 K) K → ℂ} {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ}
    (hΓ : ∀ (γ : GL (Fin 2) K) (w : AdelicGL2 (𝓞 K) K), f (globalPoints (𝓞 K) K γ * w) = f w)
    (hZ : ∀ (n : (AdeleRing (𝓞 K) K)ˣ) (w : AdelicGL2 (𝓞 K) K), f (centralScalar (𝓞 K) K n * w) = χ n * f w)
    (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K a b))) (hSs : S ⊆ detSlab K a b)
    (hX : IsCoveredBy D N (detSlab K a b)) :
    ∫⁻ w in S, ‖f w‖ₑ ^ (2 : ℝ) ∂(haarGL K)
      ≤ (∑ n ∈ N, ‖χ n‖ₑ ^ (2 : ℝ)) * ∫⁻ w in D, ‖f w‖ₑ ^ (2 : ℝ) ∂(haarGL K) := by
  haveI := smulInvariantMeasure_detSlab (K := K) a b
  have hcovE : S ⊆ ⋃ γ : ↥(rationalPoints K), (γ • ·) ⁻¹'
      ((⋃ n ∈ N, (fun w => centralScalar (𝓞 K) K n * w) '' D) ∩ detSlab K a b) := fun g hg => by
    obtain ⟨γ, n, hn, h⟩ := hX g (hSs hg)
    refine Set.mem_iUnion.mpr ⟨⟨globalPoints (𝓞 K) K γ, γ, rfl⟩, Set.mem_iUnion₂.mpr ⟨n, hn, _, h, ?_⟩, ?_⟩
    · exact mul_inv_cancel_left _ _
    · exact subtype_mul_mem_detSlab ⟨globalPoints (𝓞 K) K γ, γ, rfl⟩ (hSs hg)
  have hF : ∀ (γ : ↥(rationalPoints K)) (w : AdelicGL2 (𝓞 K) K), ‖f (γ • w)‖ₑ ^ (2 : ℝ) = ‖f w‖ₑ ^ (2 : ℝ) := by
    rintro ⟨_, γ, rfl⟩ w
    show ‖f (globalPoints (𝓞 K) K γ * w)‖ₑ ^ (2 : ℝ) = _
    rw [hΓ]
  calc ∫⁻ w in S, ‖f w‖ₑ ^ (2 : ℝ) ∂(haarGL K)
      = ∫⁻ w in S, ‖f w‖ₑ ^ (2 : ℝ) ∂((haarGL K).restrict (detSlab K a b)) := by
        rw [Measure.restrict_restrict_of_subset hSs]
    _ ≤ ∫⁻ w in (⋃ n ∈ N, (fun w => centralScalar (𝓞 K) K n * w) '' D) ∩ detSlab K a b,
          ‖f w‖ₑ ^ (2 : ℝ) ∂((haarGL K).restrict (detSlab K a b)) :=
        setLIntegral_fd_le_of_cover hS hcovE _ hF
    _ ≤ ∫⁻ w in ⋃ n ∈ N, (fun w => centralScalar (𝓞 K) K n * w) '' D, ‖f w‖ₑ ^ (2 : ℝ) ∂(haarGL K) :=
        lintegral_mono' (Measure.restrict_mono Set.inter_subset_left Measure.restrict_le_self) le_rfl
    _ ≤ ∑ n ∈ N, ‖χ n‖ₑ ^ (2 : ℝ) * ∫⁻ w in D, ‖f w‖ₑ ^ (2 : ℝ) ∂(haarGL K) :=
        setLIntegral_biUnion_translates_le (haarGL K) _ N (fun n => centralScalar (𝓞 K) K n)
          (fun n => ‖χ n‖ₑ ^ (2 : ℝ)) (fun n => ENNReal.rpow_ne_top_of_nonneg (by norm_num) enorm_ne_top)
          (fun n w => by rw [hZ, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)])
    _ = (∑ n ∈ N, ‖χ n‖ₑ ^ (2 : ℝ)) * ∫⁻ w in D, ‖f w‖ₑ ^ (2 : ℝ) ∂(haarGL K) := by
        rw [Finset.sum_mul]

private theorem setLIntegral_comp_mul_right (S : Set (AdelicGL2 (𝓞 K) K)) (F : AdelicGL2 (𝓞 K) K → ℝ≥0∞)
    (h : AdelicGL2 (𝓞 K) K) :
    ∫⁻ z in S, F (z * h) ∂(haarGL K) = ∫⁻ w in (fun w => w * h) '' S, F w ∂(haarGL K) := by
  haveI : (haarGL K).IsMulRightInvariant := NumberField.AdelicHaar.isMulRightInvariant_adelicGLHaar K
  exact ((measurePreserving_mul_right (haarGL K) h).restrict_image_emb (measurableEmbedding_mulRight h)
    S).lintegral_comp_emb (measurableEmbedding_mulRight h) F

private theorem exists_forall_lintegral_enorm_sq_translate_le {D S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ}
    (hα : 0 < α) {f : AdelicGL2 (𝓞 K) K → ℂ} {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ}
    (hmem : MemLp f 2 ((haarGL K).restrict D))
    (hΓ : ∀ (γ : GL (Fin 2) K) (w : AdelicGL2 (𝓞 K) K), f (globalPoints (𝓞 K) K γ * w) = f w)
    (hZ : ∀ (n : (AdeleRing (𝓞 K) K)ˣ) (w : AdelicGL2 (𝓞 K) K), f (centralScalar (𝓞 K) K n * w) = χ n * f w)
    (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β))) (hSs : S ⊆ detSlab K α β)
    (hcov : ∀ a b : ℝ, 0 < a → ∃ N : Finset (AdeleRing (𝓞 K) K)ˣ, IsCoveredBy D N (detSlab K a b))
    {m M : ℝ} (hm : 0 < m) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ h : AdelicGL2 (𝓞 K) K, detNorm h ∈ Set.Icc m M →
      ∫⁻ z in S, ‖f (z * h)‖ₑ ^ (2 : ℝ) ∂(haarGL K) ≤ C := by
  haveI : (haarGL K).IsMulRightInvariant := NumberField.AdelicHaar.isMulRightInvariant_adelicGLHaar K
  obtain ⟨N, hN⟩ := hcov (α * m) (β * M) (mul_pos hα hm)
  refine ⟨(∑ n ∈ N, ‖χ n‖ₑ ^ (2 : ℝ)) * ∫⁻ w in D, ‖f w‖ₑ ^ (2 : ℝ) ∂(haarGL K), ?_, fun h hh => ?_⟩
  · refine ENNReal.mul_ne_top ?_ (lintegral_lt_top_of_memLp_two hmem).ne
    exact (ENNReal.sum_lt_top.mpr fun n _ => ENNReal.rpow_lt_top_of_nonneg (by norm_num) enorm_ne_top).ne
  · have hsub : detSlab K (α * detNorm h) (β * detNorm h) ⊆ detSlab K (α * m) (β * M) := fun g hg => by
      have hβ : 0 ≤ β := (mul_nonneg_iff_of_pos_right (detNorm_pos h)).1 ((detNorm_pos g).le.trans hg.2)
      exact ⟨(mul_le_mul_of_nonneg_left hh.1 hα.le).trans hg.1, hg.2.trans (mul_le_mul_of_nonneg_left hh.2 hβ)⟩
    have hX : IsCoveredBy D N (detSlab K (α * detNorm h) (β * detNorm h)) := fun g hg => hN g (hsub hg)
    rw [setLIntegral_comp_mul_right S (fun w => ‖f w‖ₑ ^ (2 : ℝ)) h]
    exact lintegral_enorm_sq_le_of_isCoveredBy hΓ hZ
      (isFundamentalDomain_image_mul_right (rationalPoints K) (haarGL K) hS h (preimage_mul_right_detSlab h))
      (image_mul_right_subset_detSlab hSs h) hX

private theorem exists_forall_integral_norm_sq_translate_le {D S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ}
    (hα : 0 < α) {f : AdelicGL2 (𝓞 K) K → ℂ} {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ} (hf : Continuous f)
    (hmem : MemLp f 2 ((haarGL K).restrict D))
    (hΓ : ∀ (γ : GL (Fin 2) K) (w : AdelicGL2 (𝓞 K) K), f (globalPoints (𝓞 K) K γ * w) = f w)
    (hZ : ∀ (n : (AdeleRing (𝓞 K) K)ˣ) (w : AdelicGL2 (𝓞 K) K), f (centralScalar (𝓞 K) K n * w) = χ n * f w)
    (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β))) (hSs : S ⊆ detSlab K α β)
    (hcov : ∀ a b : ℝ, 0 < a → ∃ N : Finset (AdeleRing (𝓞 K) K)ˣ, IsCoveredBy D N (detSlab K a b))
    {m M : ℝ} (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : AdelicGL2 (𝓞 K) K, detNorm h ∈ Set.Icc m M →
      ∫ z in S, ‖f (z * h)‖ ^ 2 ∂(haarGL K) ≤ C := by
  obtain ⟨C, hC, hle⟩ := exists_forall_lintegral_enorm_sq_translate_le hα hmem hΓ hZ hS hSs hcov hm
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun h hh => ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z => sq_nonneg ‖f (z * h)‖)
    ((hf.comp (continuous_mul_const h)).norm.pow 2).aestronglyMeasurable]
  refine ENNReal.toReal_mono hC (le_trans (le_of_eq ?_) (hle h hh))
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]

private theorem integrable_pairing_rightConv_integrand [SigmaFinite (haarGL K)]
    [SecondCountableTopology (AdelicGL2 (𝓞 K) K)] {D : Set (AdelicGL2 (𝓞 K) K)}
    (hcovN : ∀ a b : ℝ, 0 < a → ∃ N : Finset (AdeleRing (𝓞 K) K)ˣ, ∀ g : AdelicGL2 (𝓞 K) K,
      NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc a b →
        ∃ γ : GL (Fin 2) K, ∃ n ∈ N, globalPoints (𝓞 K) K γ * g ∈ (· * centralScalar (𝓞 K) K n) '' D)
    {α β : ℝ} (hα : 0 < α) {S : Set (AdelicGL2 (𝓞 K) K)} (hSs : S ⊆ detSlab K α β)
    (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β))) (s : ℝ)
    {ξ R F : AdelicGL2 (𝓞 K) K → ℂ} (hξ : MemLp ξ 2 ((haarGL K).restrict S)) (hRc : Continuous R)
    (hRΓ : ∀ (γ : GL (Fin 2) K) (w : AdelicGL2 (𝓞 K) K), R (globalPoints (𝓞 K) K γ * w) = R w)
    {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ}
    (hRZ : ∀ (n : (AdeleRing (𝓞 K) K)ˣ) (w : AdelicGL2 (𝓞 K) K), R (centralScalar (𝓞 K) K n * w) = χ n * R w)
    (hRD : MemLp R 2 ((haarGL K).restrict D)) (hFc : Continuous F) (hFs : HasCompactSupport F)
    (g₀ : AdelicGL2 (𝓞 K) K) :
    Integrable (Function.uncurry fun (g y : AdelicGL2 (𝓞 K) K) =>
        ξ g * (starRingEnd ℂ) (R (g * g₀ * y) * F y) *
          ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (-s) : ℝ) : ℂ))
      (((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S).prod (adelicGLHaar (Fin 2) (𝓞 K) K)) := by
  haveI : (haarGL K).IsMulRightInvariant := NumberField.AdelicHaar.isMulRightInvariant_adelicGLHaar K
  have hcov : ∀ a b : ℝ, 0 < a → ∃ N : Finset (AdeleRing (𝓞 K) K)ˣ, IsCoveredBy D N (detSlab K a b) := by
    intro a b ha
    obtain ⟨N, hN⟩ := hcovN a b ha
    exact ⟨N, isCoveredBy_detSlab_of_forall hN⟩
  have hwt_meas : AEStronglyMeasurable (fun z : AdelicGL2 (𝓞 K) K => detNorm z ^ (-s)) ((haarGL K).restrict S) :=
    (continuous_detNorm_rpow (-s)).aestronglyMeasurable
  have hwt_bound : ∀ᵐ z ∂(haarGL K).restrict S, ‖detNorm z ^ (-s)‖ ≤ max (α ^ (-s)) (β ^ (-s)) :=
    ae_restrict_of_ae_restrict_of_subset hSs
      ((ae_restrict_mem (measurableSet_detSlab α β)).mono fun z hz => rpow_le_of_mem_detSlab hα (-s) hz)
  have hW0 : 0 ≤ max (α ^ (-s)) (β ^ (-s)) := le_max_of_le_left (Real.rpow_nonneg hα.le _)
  have hRy : ∀ y : AdelicGL2 (𝓞 K) K, MemLp (fun z => R (z * g₀ * y)) 2 ((haarGL K).restrict S) := by
    intro y
    have h := memLp_translate_of_cover hα hRc hRD hRΓ hRZ hS hSs hcov (g₀ * y)
    simpa only [mul_assoc] using h
  have hKc : IsCompact ((fun y => g₀ * y) '' tsupport F) := IsCompact.image hFs (continuous_const.mul continuous_id)
  obtain ⟨C, hC0, hCle⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ tsupport F,
      ∫ z in S, ‖R (z * g₀ * y)‖ ^ 2 ∂(haarGL K) ≤ C := by
    rcases (tsupport F).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, fun y hy => by simp [hemp] at hy⟩
    have hne' : ((fun y => g₀ * y) '' tsupport F).Nonempty := hne.image _
    obtain ⟨hmin, -, hmin_le⟩ := hKc.exists_isMinOn hne' continuous_detNorm.continuousOn
    obtain ⟨hmax, -, hle_max⟩ := hKc.exists_isMaxOn hne' continuous_detNorm.continuousOn
    obtain ⟨C, hC0, hC⟩ := exists_forall_integral_norm_sq_translate_le hα hRc hRD hRΓ hRZ hS hSs hcov
      (M := detNorm hmax) (detNorm_pos hmin)
    refine ⟨C, hC0, fun y hy => ?_⟩
    have h := hC (g₀ * y) ⟨hmin_le ⟨y, hy, rfl⟩, hle_max ⟨y, hy, rfl⟩⟩
    simpa only [mul_assoc] using h
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (g y : AdelicGL2 (𝓞 K) K) =>
      ξ g * (starRingEnd ℂ) (R (g * g₀ * y) * F y) *
        ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (-s) : ℝ) : ℂ))
      (((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S).prod (adelicGLHaar (Fin 2) (𝓞 K) K)) := by
    have h1 : AEStronglyMeasurable (fun p : AdelicGL2 (𝓞 K) K × AdelicGL2 (𝓞 K) K => ξ p.1)
        (((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S).prod (adelicGLHaar (Fin 2) (𝓞 K) K)) :=
      hξ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have h2 : Continuous (fun p : AdelicGL2 (𝓞 K) K × AdelicGL2 (𝓞 K) K =>
        (starRingEnd ℂ) (R (p.1 * g₀ * p.2) * F p.2)) :=
      Complex.continuous_conj.comp
        ((hRc.comp ((continuous_fst.mul continuous_const).mul continuous_snd)).mul (hFc.comp continuous_snd))
    have h3 : Continuous (fun p : AdelicGL2 (𝓞 K) K × AdelicGL2 (𝓞 K) K =>
        ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det p.1) ^ (-s) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_detNorm_rpow (-s)).comp continuous_fst)
    exact (h1.mul h2.aestronglyMeasurable).mul h3.aestronglyMeasurable
  refine (integrable_prod_iff' hmeas).2 ⟨Filter.Eventually.of_forall fun y => ?_, ?_⟩
  ·
    have h := (integrable_mul_conj_mul hξ (hRy y) hwt_meas hwt_bound).mul_const ((starRingEnd ℂ) (F y))
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry_apply_pair, map_mul]
    ring
  ·
    have hnorm : ∀ z y : AdelicGL2 (𝓞 K) K,
        ‖ξ z * (starRingEnd ℂ) (R (z * g₀ * y) * F y) *
            ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det z) ^ (-s) : ℝ) : ℂ)‖ =
          ‖F y‖ * (‖ξ z‖ * (‖R (z * g₀ * y)‖ * ‖detNorm z ^ (-s)‖)) := by
      intro z y
      simp only [norm_mul, Complex.norm_conj, Complex.norm_real]
      ring
    set A : ℝ := (∫ z in S, ‖ξ z‖ ^ (2 : ℝ) ∂(haarGL K)) ^ (1 / 2 : ℝ) with hA
    have hA0 : 0 ≤ A := Real.rpow_nonneg (integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _) _
    set K₀ : ℝ := A * (max (α ^ (-s)) (β ^ (-s)) ^ 2 * C) ^ (1 / 2 : ℝ) with hK₀
    have hK₀0 : 0 ≤ K₀ := mul_nonneg hA0 (Real.rpow_nonneg (mul_nonneg (sq_nonneg _) hC0) _)
    have hslice : ∀ y : AdelicGL2 (𝓞 K) K,
        ∫ z in S, ‖ξ z * (starRingEnd ℂ) (R (z * g₀ * y) * F y) *
            ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det z) ^ (-s) : ℝ) : ℂ)‖ ∂(haarGL K)
          ≤ ‖F y‖ * K₀ := by
      intro y
      simp only [hnorm]
      rw [integral_const_mul]
      by_cases hy : y ∈ tsupport F
      · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hG : MemLp (fun z => ‖R (z * g₀ * y)‖ * ‖detNorm z ^ (-s)‖) 2 ((haarGL K).restrict S) := by
          refine ((hRy y).norm.const_mul (max (α ^ (-s)) (β ^ (-s)))).of_le
            ((hRy y).aestronglyMeasurable.norm.mul hwt_meas.norm) (hwt_bound.mono fun z hz => ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
            Real.norm_of_nonneg (mul_nonneg hW0 (norm_nonneg _)), mul_comm (max _ _)]
          exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
        have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (haarGL K).restrict S) Real.HolderConjugate.two_two
          (Filter.Eventually.of_forall fun z => norm_nonneg (ξ z))
          (Filter.Eventually.of_forall fun z =>
            mul_nonneg (norm_nonneg (R (z * g₀ * y))) (norm_nonneg (detNorm z ^ (-s))))
          (by simpa using hξ.norm) (by simpa using hG)
        refine hH.trans (mul_le_mul_of_nonneg_left ?_ hA0)
        refine Real.rpow_le_rpow (integral_nonneg fun z => Real.rpow_nonneg (mul_nonneg (norm_nonneg _)
          (norm_nonneg _)) _) ?_ (by norm_num)
        have hint : Integrable (fun z => ‖R (z * g₀ * y)‖ ^ 2 * max (α ^ (-s)) (β ^ (-s)) ^ 2)
            ((haarGL K).restrict S) :=
          integrable_norm_sq_mul (hRy y) aestronglyMeasurable_const
            (Filter.Eventually.of_forall fun _ => le_rfl)
        calc ∫ z in S, (‖R (z * g₀ * y)‖ * ‖detNorm z ^ (-s)‖) ^ (2 : ℝ) ∂(haarGL K)
            ≤ ∫ z in S, ‖R (z * g₀ * y)‖ ^ 2 * max (α ^ (-s)) (β ^ (-s)) ^ 2 ∂(haarGL K) := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => Real.rpow_nonneg
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _) hint (hwt_bound.mono fun z hz => ?_)
              simp only [Real.rpow_two, mul_pow]
              gcongr
          _ = max (α ^ (-s)) (β ^ (-s)) ^ 2 * ∫ z in S, ‖R (z * g₀ * y)‖ ^ 2 ∂(haarGL K) := by
              rw [integral_mul_const]
              ring
          _ ≤ max (α ^ (-s)) (β ^ (-s)) ^ 2 * C := mul_le_mul_of_nonneg_left (hCle y hy) (sq_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero, zero_mul, zero_mul]
    refine (((hFc.integrable_of_hasCompactSupport hFs).norm.mul_const K₀).mono' ?_
      (Filter.Eventually.of_forall fun y => ?_))
    · exact (hmeas.norm.prod_swap).integral_prod_right'
    · simp only [Function.uncurry_apply_pair]
      rw [Real.norm_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
      exact hslice y

theorem peterssonIntegral_comm_conj (s : ℝ) (S : Set (AdelicGL2 (𝓞 K) K)) (x y : AdelicGL2 (𝓞 K) K → ℂ) :
    peterssonIntegral K s S x y = (starRingEnd ℂ) (peterssonIntegral K s S y x) := by
  unfold peterssonIntegral
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

private theorem rightConv_globalPoints_mul {R : AdelicGL2 (𝓞 K) K → ℂ}
    (hRΓ : ∀ (γ : GL (Fin 2) K) (w : AdelicGL2 (𝓞 K) K), R (globalPoints (𝓞 K) K γ * w) = R w)
    (F : AdelicGL2 (𝓞 K) K → ℂ) (γ : GL (Fin 2) K) (w : AdelicGL2 (𝓞 K) K) :
    rightConv K R F (globalPoints (𝓞 K) K γ * w) = rightConv K R F w := by
  simp only [rightConv_apply, mul_assoc, hRΓ]

-- port note: the pin's own form of this row states the per-`y` bound with `eLpNorm` against the
-- local measure `μS`; that term does not elaborate inside the module's 200 000-heartbeat budget
-- (the port's `eLpNorm` is measurability-gated), so the bound is carried in `∫⁻` form and
-- converted once, by `eLpNorm_two_le_of_lintegral_le`, at the only place that needs it.
private theorem eLpNorm_two_le_of_lintegral_le {μ : Measure (AdelicGL2 (𝓞 K) K)}
    {f : AdelicGL2 (𝓞 K) K → ℂ} {C : ℝ≥0∞} (hf : AEStronglyMeasurable f μ)
    (h : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ ≤ C) : eLpNorm f 2 μ ≤ C ^ (1 / (2 : ℝ)) := by
  have hsq : eLpNorm f 2 μ ^ 2 = ∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    exact MeasureTheory.ennreal_rpow_half_sq _
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, hsq, MeasureTheory.ennreal_rpow_half_sq]
  exact h

-- the port's `memLp_integral_mul` carries the `eLpNorm` bound; this variant takes it in `∫⁻` form
private theorem memLp_integral_mul_of_lintegral_le {μ ν : Measure (AdelicGL2 (𝓞 K) K)} [SFinite μ] [SFinite ν]
    {Φ : AdelicGL2 (𝓞 K) K → AdelicGL2 (𝓞 K) K → ℂ} {b : AdelicGL2 (𝓞 K) K → ℂ} {D : ℝ≥0∞}
    (hD : D ≠ ∞) (hΦ : AEMeasurable (Function.uncurry Φ) (μ.prod ν)) (hb : Integrable b ν)
    (h : ∀ᵐ y ∂ν, ∫⁻ z, ‖Φ z y‖ₑ ^ 2 ∂μ ≤ D) :
    MemLp (fun z => ∫ y, b y * Φ z y ∂ν) 2 μ := by
  have hm : ∀ᵐ y ∂ν, AEStronglyMeasurable (fun z => Φ z y) μ := hΦ.aestronglyMeasurable.prodMk_right
  refine MeasureTheory.memLp_integral_mul (Φ := Φ) (b := b) (C := D ^ (1 / (2 : ℝ)))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD) hΦ hb ?_
  exact (hm.and h).mono fun y hy => eLpNorm_two_le_of_lintegral_le hy.1 hy.2

private theorem memLp_rightConv_mul_right [SigmaFinite (haarGL K)] [SecondCountableTopology (AdelicGL2 (𝓞 K) K)]
    {D : Set (AdelicGL2 (𝓞 K) K)}
    (hcov : ∀ a b : ℝ, 0 < a → ∃ N : Finset (AdeleRing (𝓞 K) K)ˣ, IsCoveredBy D N (detSlab K a b))
    {α β : ℝ} (hα : 0 < α) {S : Set (AdelicGL2 (𝓞 K) K)} (hSs : S ⊆ detSlab K α β)
    (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β)))
    {R : AdelicGL2 (𝓞 K) K → ℂ}
    (hRΓ : ∀ (γ : GL (Fin 2) K) (w : AdelicGL2 (𝓞 K) K), R (globalPoints (𝓞 K) K γ * w) = R w)
    {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ}
    (hRZ : ∀ (n : (AdeleRing (𝓞 K) K)ˣ) (w : AdelicGL2 (𝓞 K) K), R (centralScalar (𝓞 K) K n * w) = χ n * R w)
    (hRD : MemLp R 2 ((haarGL K).restrict D)) (hRc : Continuous R) {F : AdelicGL2 (𝓞 K) K → ℂ} (hFc : Continuous F)
    (hFs : HasCompactSupport F) (g : AdelicGL2 (𝓞 K) K) :
    MemLp (fun z => rightConv K R F (z * g)) 2 ((haarGL K).restrict S) := by
  set μS : Measure (AdelicGL2 (𝓞 K) K) := (haarGL K).restrict S with hμS
  set ν : Measure (AdelicGL2 (𝓞 K) K) := (haarGL K).restrict (tsupport F) with hν
  haveI : SFinite μS := by rw [hμS]; infer_instance
  haveI : SFinite ν := by rw [hν]; infer_instance
  obtain ⟨C, hC, hCle⟩ : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ y ∈ tsupport F,
      ∫⁻ z, ‖R (z * g * y)‖ₑ ^ 2 ∂μS ≤ C := by
    rcases (tsupport F).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, ENNReal.zero_ne_top, fun y hy => by simp [hemp] at hy⟩
    have hKc : IsCompact ((fun y => g * y) '' tsupport F) := IsCompact.image hFs (continuous_const_mul g)
    obtain ⟨hmin, -, hmin_le⟩ := hKc.exists_isMinOn (hne.image _) continuous_detNorm.continuousOn
    obtain ⟨hmax, -, hle_max⟩ := hKc.exists_isMaxOn (hne.image _) continuous_detNorm.continuousOn
    obtain ⟨C, hC, hle⟩ := exists_forall_lintegral_enorm_sq_translate_le hα hRD hRΓ hRZ hS hSs hcov
      (M := detNorm hmax) (detNorm_pos hmin)
    exact ⟨C, hC, fun y hy => by
      have h := hle (g * y) ⟨hmin_le ⟨y, hy, rfl⟩, hle_max ⟨y, hy, rfl⟩⟩
      rw [hμS]
      simpa only [mul_assoc, ENNReal.rpow_two] using h⟩
  have hF_int : Integrable F ν := by
    rw [hν]
    exact (hFc.integrable_of_hasCompactSupport hFs).integrableOn
  have hfun : (fun z => rightConv K R F (z * g)) =
      fun z => ∫ y, F y * (fun (z y : AdelicGL2 (𝓞 K) K) => R (z * g * y)) z y ∂ν := by
    funext z
    have hzero : ∀ y ∉ tsupport F, F y * R (z * g * y) = 0 := fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    simp only [rightConv_apply]
    rw [hν, setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)
  rw [hfun]
  refine memLp_integral_mul_of_lintegral_le (Φ := fun z y => R (z * g * y)) (b := F) hC ?_ hF_int ?_
  · exact (hRc.comp ((continuous_fst.mul continuous_const).mul continuous_snd)).measurable.aemeasurable
  · rw [hν]
    exact (ae_restrict_mem (isClosed_tsupport F).measurableSet).mono fun y hy => hCle y hy


theorem isMatchVector_mul_right_of_adaptedElem {D : Set (AdelicGL2 (𝓞 K) K)}
    {ψ : AddChar (AdeleRing (𝓞 K) K) ℂ} {ω : (AdeleRing (𝓞 K) K)ˣ → ℂ} {N : Ideal (𝓞 K)}
    {exc : Finset (HeightOneSpectrum (𝓞 K))} {a b : HeightOneSpectrum (𝓞 K) → ℂ} {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hφ : IsMatchVector K D ψ ω N exc a b φ) {y : AdelicGL2 (𝓞 K) K} (hy : AdaptedElem K N exc y) :
    IsMatchVector K D ψ ω N exc a b (fun z => φ (z * y)) := by
  obtain ⟨z₀, hz₀, hℓ⟩ := hy
  have h₁ := isMatchVector_mul_right_of_glFin_mem D ψ ω N exc a b hφ (z₀⁻¹ * y) hℓ
  have h₂ := isMatchVector_mul_right_of_mem_excPlaces D ψ ω N exc a b h₁ z₀ hz₀
  have hfun : (fun w : AdelicGL2 (𝓞 K) K => φ (w * z₀ * (z₀⁻¹ * y))) = fun w => φ (w * y) := by
    funext w
    rw [mul_assoc, mul_inv_cancel_left]
  exact hfun ▸ h₂

private theorem isMatchVector_mul_right_of_glFin_mem_of_level {D : Set (AdelicGL2 (𝓞 K) K)}
    {ψ : AddChar (AdeleRing (𝓞 K) K) ℂ} {ω : (AdeleRing (𝓞 K) K)ˣ → ℂ} {N N' : Ideal (𝓞 K)}
    {exc : Finset (HeightOneSpectrum (𝓞 K))}
    (hN : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc → ¬ v.asIdeal ∣ N ∧ ¬ v.asIdeal ∣ N')
    {a b : HeightOneSpectrum (𝓞 K) → ℂ} {φ : AdelicGL2 (𝓞 K) K → ℂ} (hφ : IsMatchVector K D ψ ω N' exc a b φ)
    {y : AdelicGL2 (𝓞 K) K} (hy : glFin (𝓞 K) K y ∈ finiteLevelOne (𝓞 K) K N) :
    IsMatchVector K D ψ ω N' exc a b (fun z => φ (z * y)) := by
  have hN' : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc → ¬ v.asIdeal ∣ N' ∧ ¬ v.asIdeal ∣ N :=
    fun v hv => ⟨(hN v hv).2, (hN v hv).1⟩
  have hab : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc → a v = a v ∧ b v = b v := fun _ _ => ⟨rfl, rfl⟩
  have h₁ := isMatchVector_of_level D ψ ω N' N exc exc (Finset.Subset.refl exc) hN' a b a b hab hφ
  have h₂ := isMatchVector_mul_right_of_glFin_mem D ψ ω N exc a b h₁ y hy
  exact isMatchVector_of_level D ψ ω N N' exc exc (Finset.Subset.refl exc) hN a b a b hab h₂

theorem peterssonIntegral_unipotentAverage_rightConv_eq_zero
    (D : Set (AdelicGL2 (𝓞 K) K))
    (hcovN : ∀ a b : ℝ, 0 < a → ∃ N : Finset (AdeleRing (𝓞 K) K)ˣ, ∀ g : AdelicGL2 (𝓞 K) K,
      NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc a b →
        ∃ γ : GL (Fin 2) K, ∃ n ∈ N,
          globalPoints (𝓞 K) K γ * g ∈ (· * centralScalar (𝓞 K) K n) '' D)
    (Θ Θ' : HeckeEigensystem K ℂ)
    (R : SmoothCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ.toRawCentral)
    (hR : IsGenuineCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ.toRawCentral R)
    (R' : SmoothCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ'.toRawCentral)
    (s : ℝ)
    (α β : ℝ) (hα : 0 < α)
    (S : Set (AdelicGL2 (𝓞 K) K))
    (hSs : S ⊆ {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β})
    (hS : IsFundamentalDomain (globalPoints (𝓞 K) K).range S
      ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict
        {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β}))
    (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) (exc : Finset (HeightOneSpectrum (𝓞 K)))
    (hlevel : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc →
      ¬ v.asIdeal ∣ Θ.toRawCentral.level ∧ ¬ v.asIdeal ∣ Θ'.toRawCentral.level)
    (hRm : IsMatchVector K D ψ
          (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
          Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b R.toFun)
    {ξ : AdelicGL2 (𝓞 K) K → ℂ}
    (hξmem : ∀ y : AdelicGL2 (𝓞 K) K, MemLp (fun z => ξ (z * y)) 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S))
    (hξorth : ∀ h : AdelicGL2 (𝓞 K) K, IsMatchVector K D ψ
          (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
          Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b (fun z => R.toFun (z * h)) →
      peterssonIntegral K s S ξ (fun z => R.toFun (z * h)) = 0)
    {U : Subgroup (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K))} {F : AdelicGL2 (𝓞 K) K → ℂ}
    (hF : IsSmoothingKernel K Θ.toRawCentral.level U F)
    {h₀ : AdelicGL2 (𝓞 K) K} (hh₀ : AdaptedElem K Θ'.toRawCentral.level exc h₀)
    (B : AdeleRing (𝓞 K) K → ℂ) (hB : StandardOutside K exc B)
    (Φ : AdelicGL2 (𝓞 K) K → ℂ)
    (hΦ : ∀ h : AdelicGL2 (𝓞 K) K, Φ h = (letI := adeleBorel (𝓞 K) K
        ∫ x, B x * rightConv K R.toFun F (h * unipotentGL2 x * h₀) ∂(adelicAddHaar (𝓞 K) K))) :
    peterssonIntegral K s S ξ Φ = 0 := by
  classical
  letI := adeleBorel (𝓞 K) K
  haveI : SecondCountableTopology (AdelicGL2 (𝓞 K) K) := secondCountable_adelicGL2 K
  haveI : SigmaFinite (haarGL K) := sigmaFinite_adelicGLHaar K
  have hfact : IsFactorizableTestFn K F := isFactorizableTestFn_of_isSmoothingKernel K hF
  obtain ⟨hFc, hFs⟩ := continuous_and_hasCompactSupport_of_isFactorizableTestFn K F hfact
  have hRc : Continuous R.toFun := hR
  obtain ⟨hconv, -⟩ := continuous_rightConv_and_contDiff_of_isFactorizableTestFn K R.toFun hRc F hfact
  obtain ⟨hRΓ, hRZ, hRD⟩ := realization_laws R
  have hcov : ∀ a b : ℝ, 0 < a → ∃ N : Finset (AdeleRing (𝓞 K) K)ˣ, IsCoveredBy D N (detSlab K a b) :=
    fun a b ha => let ⟨N, hN⟩ := hcovN a b ha; ⟨N, isCoveredBy_detSlab_of_forall hN⟩
  have hB_int : Integrable B (adelicAddHaar (𝓞 K) K) :=
    NumberField.AdelicFourier.integrable_of_mem_schwartzBruhat K _ hB.1
  have hξ : MemLp ξ 2 ((haarGL K).restrict S) := by simpa only [mul_one] using hξmem 1
  set ρ : AdelicGL2 (𝓞 K) K → ℂ := fun w => rightConv K R.toFun F (w * h₀) with hρ
  have hρΓ : ∀ (γ : GL (Fin 2) K) (w : AdelicGL2 (𝓞 K) K), ρ (globalPoints (𝓞 K) K γ * w) = ρ w := by
    intro γ w
    simp only [hρ, mul_assoc, rightConv_globalPoints_mul hRΓ]
  have hρc : Continuous ρ := hconv.comp (continuous_mul_const h₀)
  have hρmem : ∀ y : AdelicGL2 (𝓞 K) K, MemLp (fun z => ρ (z * y)) 2 ((haarGL K).restrict S) := by
    intro y
    have h := memLp_rightConv_mul_right hcov hα hSs hS hRΓ hRZ hRD hRc hFc hFs (y * h₀)
    simpa only [hρ, mul_assoc] using h
  have hΦ' : ∀ h : AdelicGL2 (𝓞 K) K, Φ h = ∫ x, B x * ρ (h * unipotentGL2 x) ∂(adelicAddHaar (𝓞 K) K) := hΦ
  have hterm : ∀ t : AdeleRing (𝓞 K) K, (starRingEnd ℂ) (B t) *
      (∫ y, (starRingEnd ℂ) (F y) * peterssonIntegral K s S ξ (fun z => R.toFun (z * (unipotentGL2 t * h₀) * y))
        ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) = 0 := by
    intro t
    by_cases hBt : B t = 0
    · rw [hBt, map_zero, zero_mul]
    have ht : AdaptedElem K Θ'.toRawCentral.level exc (unipotentGL2 t) :=
      adapted_of_mem_integralOutside Θ'.toRawCentral.level exc (hB.2.1 t hBt)
    have hinner : ∀ y : AdelicGL2 (𝓞 K) K, (starRingEnd ℂ) (F y) *
        peterssonIntegral K s S ξ (fun z => R.toFun (z * (unipotentGL2 t * h₀) * y)) = 0 := by
      intro y
      by_cases hFy : F y = 0
      · rw [hFy, map_zero, zero_mul]
      have h₁ := isMatchVector_mul_right_of_glFin_mem_of_level hlevel hRm (hF.2.2.1 (glFin_mem_of_ne_zero K hF hFy))
      have h₂ := isMatchVector_mul_right_of_adaptedElem h₁ hh₀
      have h₃ := isMatchVector_mul_right_of_adaptedElem h₂ ht
      have h₄ := hξorth (unipotentGL2 t * h₀ * y) (by simpa only [mul_assoc] using h₃)
      have h₅ : peterssonIntegral K s S ξ (fun z => R.toFun (z * (unipotentGL2 t * h₀) * y)) = 0 := by
        simpa only [mul_assoc] using h₄
      rw [h₅, mul_zero]
    simp only [hinner, integral_zero, mul_zero]
  calc peterssonIntegral K s S ξ Φ
      = (starRingEnd ℂ) (peterssonIntegral K s S (fun z => Φ (z * 1)) ξ) := by
        rw [peterssonIntegral_comm_conj s S ξ Φ]
        simp only [mul_one]
    _ = (starRingEnd ℂ) (∫ t, B t * peterssonIntegral K s S (fun z => ρ (z * (1 * unipotentGL2 t))) ξ
          ∂(adelicAddHaar (𝓞 K) K)) := by
        rw [UnipotentAverage.peterssonIntegral_average hα s hSs hS hρΓ hρc hρmem hξ hB_int hΦ' 1]
    _ = ∫ t, (starRingEnd ℂ) (B t) * peterssonIntegral K s S ξ (fun z => ρ (z * unipotentGL2 t))
          ∂(adelicAddHaar (𝓞 K) K) := by
        rw [← integral_conj]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        beta_reduce
        simp only [one_mul, map_mul]
        rw [peterssonIntegral_comm_conj s S ξ]
    _ = ∫ t, (starRingEnd ℂ) (B t) *
          (∫ y, (starRingEnd ℂ) (F y) * peterssonIntegral K s S ξ (fun z => R.toFun (z * (unipotentGL2 t * h₀) * y))
            ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) ∂(adelicAddHaar (𝓞 K) K) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        beta_reduce
        have hfun : (fun z => ρ (z * unipotentGL2 t)) =
            fun z => rightConv K R.toFun F (z * (unipotentGL2 t * h₀)) := by
          funext z
          simp only [hρ, mul_assoc]
        rw [hfun, peterssonIntegral_rightConv_eq_integral s S ξ R.toFun F (unipotentGL2 t * h₀)
          (integrable_pairing_rightConv_integrand hcovN hα hSs hS s hξ hRc hRΓ hRZ hRD hFc hFs _)]
    _ = 0 := by
        simp only [hterm, integral_zero]

theorem eq_zero_of_ae_eq_zero_restrict_of_left_invariant (α β : ℝ) (S : Set (AdelicGL2 (𝓞 K) K))
    (hSs : S ⊆ {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β})
    (hS : IsFundamentalDomain (globalPoints (𝓞 K) K).range S
      ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict
        {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β}))
    {φ : AdelicGL2 (𝓞 K) K → ℂ} (hφc : Continuous φ)
    (hφinv : ∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), φ (globalPoints (𝓞 K) K γ * g) = φ g)
    (hφ0 : φ =ᵐ[(adelicGLHaar (Fin 2) (𝓞 K) K).restrict S] 0) (g : AdelicGL2 (𝓞 K) K)
    (hg : NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Ioo α β) : φ g = 0 := by
  have _ := hSs
  set T : Set (AdelicGL2 (𝓞 K) K) := {w | φ w ≠ 0} with hT
  have hTopen : IsOpen T := isOpen_ne.preimage hφc
  have hTinv : ∀ γ : ↥(rationalPoints K), γ • T = T := by
    intro γ
    obtain ⟨γ₀, hγ₀⟩ := MonoidHom.mem_range.1 γ.2
    ext w
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    have hw : (γ⁻¹ • w : AdelicGL2 (𝓞 K) K) = globalPoints (𝓞 K) K γ₀⁻¹ * w := by
      rw [map_inv, hγ₀]
      rfl
    show φ (γ⁻¹ • w) ≠ 0 ↔ φ w ≠ 0
    rw [hw, hφinv]
  have hTS : haarGL K (T ∩ S) = 0 := by
    have h := hφ0
    rw [Filter.EventuallyEq, ae_iff] at h
    simp only [Pi.zero_apply] at h
    rwa [Measure.restrict_apply hTopen.measurableSet] at h
  have hS' : IsFundamentalDomain (rationalPoints K) S ((haarGL K).restrict (detSlab K α β)) := hS
  haveI := smulInvariantMeasure_detSlab (K := K) α β
  have hTslab : (haarGL K).restrict (detSlab K α β) T = 0 :=
    hS'.measure_zero_of_invariant T hTinv
      (le_antisymm ((Measure.le_iff'.1 Measure.restrict_le_self (T ∩ S)).trans hTS.le) zero_le)
  rw [Measure.restrict_apply hTopen.measurableSet] at hTslab
  by_contra hne
  have hU : IsOpen (T ∩ {w : AdelicGL2 (𝓞 K) K | detNorm w ∈ Set.Ioo α β}) :=
    hTopen.inter (isOpen_Ioo.preimage continuous_detNorm)
  have hUpos : 0 < haarGL K (T ∩ {w : AdelicGL2 (𝓞 K) K | detNorm w ∈ Set.Ioo α β}) :=
    hU.measure_pos (μ := haarGL K) ⟨g, hne, hg⟩
  have hsub : T ∩ {w : AdelicGL2 (𝓞 K) K | detNorm w ∈ Set.Ioo α β} ⊆ T ∩ detSlab K α β :=
    Set.inter_subset_inter_right _ fun w hw => Set.Ioo_subset_Icc_self hw
  exact hUpos.ne' (measure_mono_null hsub hTslab)

end UnipotentAverage

variable (K)

private def spliceOneHom (v : HeightOneSpectrum (𝓞 K)) : v.adicCompletion K →* FiniteAdeleRing (𝓞 K) K where
  toFun t := AdelicDock.splice (𝓞 K) K v 1 t
  map_one' := by
    ext w
    by_cases hw : w = v
    · subst hw
      rw [AdelicDock.splice_apply_self]
      rfl
    · rw [AdelicDock.splice_apply_of_ne (𝓞 K) K v 1 1 hw]
  map_mul' s t := by
    ext w
    by_cases hw : w = v
    · subst hw
      change ((AdelicDock.splice (𝓞 K) K w 1 (s * t)) w).toCompletion =
        ((AdelicDock.splice (𝓞 K) K w 1 s) w * (AdelicDock.splice (𝓞 K) K w 1 t) w).toCompletion
      simp only [AdelicDock.splice_apply_self]
    · change ((AdelicDock.splice (𝓞 K) K v 1 (s * t)) w).toCompletion =
        ((AdelicDock.splice (𝓞 K) K v 1 s) w * (AdelicDock.splice (𝓞 K) K v 1 t) w).toCompletion
      rw [AdelicDock.splice_apply_of_ne (𝓞 K) K v 1 (s * t) hw,
        AdelicDock.splice_apply_of_ne (𝓞 K) K v 1 s hw,
        AdelicDock.splice_apply_of_ne (𝓞 K) K v 1 t hw]
      rw [show (1 : FiniteAdeleRing (𝓞 K) K) w = 1 from rfl]
      simp

private theorem spliceOneHom_apply_self (v : HeightOneSpectrum (𝓞 K)) (t : v.adicCompletion K) :
    spliceOneHom K v t v = t :=
  AdelicDock.splice_apply_self (𝓞 K) K v 1 t

private theorem spliceOneHom_apply_of_ne (v : HeightOneSpectrum (𝓞 K)) (t : v.adicCompletion K)
    {w : HeightOneSpectrum (𝓞 K)} (hw : w ≠ v) : spliceOneHom K v t w = 1 :=
  AdelicDock.splice_apply_of_ne (𝓞 K) K v 1 t hw

private theorem continuous_spliceOneHom (v : HeightOneSpectrum (𝓞 K)) : Continuous (spliceOneHom K v) :=
  continuous_splice K v 1

private def finIdele : (FiniteAdeleRing (𝓞 K) K)ˣ →* (AdeleRing (𝓞 K) K)ˣ :=
  Units.map (NumberField.AdelicLevel.finIncl (𝓞 K) K)

private def finPart : (AdeleRing (𝓞 K) K)ˣ →* (FiniteAdeleRing (𝓞 K) K)ˣ :=
  Units.map (NumberField.AdelicLevel.adeleFin (𝓞 K) K).toMonoidHom

private theorem continuous_finIdele : Continuous (finIdele K) :=
  Continuous.units_map _ (continuous_const.prodMk continuous_id :
    Continuous fun x : FiniteAdeleRing (𝓞 K) K => (((1 : InfiniteAdeleRing K), x) : AdeleRing (𝓞 K) K))

private def torusInsert (v : HeightOneSpectrum (𝓞 K)) : (v.adicCompletion K)ˣ →* AdelicGL2 (𝓞 K) K :=
  (diagOne : (AdeleRing (𝓞 K) K)ˣ →* AdelicGL2 (𝓞 K) K).comp ((finIdele K).comp (Units.map (spliceOneHom K v)))

private theorem continuous_torusInsert (v : HeightOneSpectrum (𝓞 K)) : Continuous (torusInsert K v) :=
  (SPart.continuous_diagOne (K := K)).comp ((continuous_finIdele K).comp
    (Continuous.units_map _ (continuous_spliceOneHom K v)))

private theorem glArch_diagOne_finIdele (u : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    glArch (𝓞 K) K (diagOne (finIdele K u)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

variable {K}

theorem whittakerCoefficient_mul_right (D : Set (AdelicGL2 (𝓞 K) K)) (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ)
    (φ : AdelicGL2 (𝓞 K) K → ℂ) (α : K) (g y : AdelicGL2 (𝓞 K) K) :
    whittakerCoefficient K (pinsOf K D) ψ (fun z => φ (z * y)) α g
      = whittakerCoefficient K (pinsOf K D) ψ φ α (g * y) := by
  unfold whittakerCoefficient
  simp only [mul_assoc]

private theorem finAdele_mul_apply (x y : FiniteAdeleRing (𝓞 K) K) (v : HeightOneSpectrum (𝓞 K)) :
    (x * y) v = x v * y v :=
  rfl

private theorem finAdele_one_apply (v : HeightOneSpectrum (𝓞 K)) : (1 : FiniteAdeleRing (𝓞 K) K) v = 1 :=
  rfl

private theorem finIdeleUnit_inv_apply_mul (u : (FiniteAdeleRing (𝓞 K) K)ˣ) (v : HeightOneSpectrum (𝓞 K)) :
    ((u⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v * (u : FiniteAdeleRing (𝓞 K) K) v = 1 := by
  have h : ((u⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) * u : FiniteAdeleRing (𝓞 K) K) v = (1 : FiniteAdeleRing (𝓞 K) K) v := by
    rw [Units.inv_mul]
  rwa [finAdele_mul_apply, finAdele_one_apply] at h

private theorem finIdeleUnit_apply_ne_zero (u : (FiniteAdeleRing (𝓞 K) K)ˣ) (v : HeightOneSpectrum (𝓞 K)) :
    (u : FiniteAdeleRing (𝓞 K) K) v ≠ 0 := by
  intro h0
  have h := finIdeleUnit_inv_apply_mul u v
  rw [h0, mul_zero] at h
  exact zero_ne_one h

private theorem exists_isOpen_forall_apply_mul_eq_of_isKfSmooth {φ : AdelicGL2 (𝓞 K) K → ℂ} (hφ : IsKfSmooth K φ) :
    ∃ W : Set (AdelicGL2 (𝓞 K) K), IsOpen W ∧ (1 : AdelicGL2 (𝓞 K) K) ∈ W ∧
      ∀ k ∈ W, glArch (𝓞 K) K k = 1 → ∀ x : AdelicGL2 (𝓞 K) K, φ (x * k) = φ x := by
  rw [isKfSmooth_iff, FLT.SmoothVectors.isSmoothVector_iff_isOpen_stabilizer] at hφ
  obtain ⟨W, hWo, hW⟩ := isOpen_induced_iff.mp hφ
  refine ⟨W, hWo, ?_, ?_⟩
  · have h1 : (1 : finiteAdelicGL2Subgroup K) ∈ Subtype.val ⁻¹' W := by
      rw [hW]
      exact Subgroup.one_mem _
    exact h1
  · intro k hkW hk x
    have hmem : (⟨k, (mem_finiteAdelicGL2Subgroup_iff K k).mpr hk⟩ : finiteAdelicGL2Subgroup K) ∈
        Subtype.val ⁻¹' W := hkW
    rw [hW] at hmem
    have hfix := MulAction.mem_stabilizer_iff.mp hmem
    have hx := congrArg (fun f => FLT.SmoothVectors.RightTranslationFn.toFun f x) hfix
    exact hx

private theorem exists_radius_torusInsert_mem (v : HeightOneSpectrum (𝓞 K)) {W : Set (AdelicGL2 (𝓞 K) K)}
    (hW : W ∈ 𝓝 (1 : AdelicGL2 (𝓞 K) K)) :
    ∃ ρ : WithZero (Multiplicative ℤ), IsClopen {y : v.adicCompletion K | Valued.v y < ρ} ∧ 0 < ρ ∧
      ∀ y : v.adicCompletion K, Valued.v (y - 1) < ρ →
        ∃ hy : y ≠ 0, Valued.v y = 1 ∧ torusInsert K v (Units.mk0 y hy) ∈ W := by
  have hc : ContinuousAt (torusInsert K v) 1 := (continuous_torusInsert K v).continuousAt
  have hpre : torusInsert K v ⁻¹' W ∈ 𝓝 (1 : (v.adicCompletion K)ˣ) :=
    hc.preimage_mem_nhds (by rw [map_one]; exact hW)
  rw [Units.isEmbedding_val₀.toIsInducing.nhds_eq_comap, Filter.mem_comap] at hpre
  obtain ⟨s, hs, hsW⟩ := hpre
  rw [Units.val_one] at hs
  have h1 := Valued.locally_const (x := (1 : v.adicCompletion K)) (by rw [Valuation.map_one]; exact one_ne_zero)
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp (Filter.inter_mem hs h1)
  refine ⟨MonoidWithZeroHom.ValueGroup₀.embedding γ.1, ?_, ?_, fun y hy => ?_⟩
  · have h := Valued.isClopen_ball (v.adicCompletion K) γ.1
    simp only [Valuation.restrict_lt_iff_lt_embedding] at h
    exact h
  · exact WithZero.pos_iff_ne_zero.mpr ((_root_.map_ne_zero _).mpr γ.ne_zero)
  have hyγ : y ∈ {y : v.adicCompletion K | Valued.v.restrict (y - 1) < γ.1} := by
    simp only [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
    exact hy
  obtain ⟨hys, hy1⟩ := hγ hyγ
  have hvy : Valued.v y = 1 := by
    have h : Valued.v y = Valued.v (1 : v.adicCompletion K) := hy1
    rwa [Valuation.map_one] at h
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hvy
    exact zero_ne_one hvy
  exact ⟨hy0, hvy, hsW (show ((Units.mk0 y hy0 : (v.adicCompletion K)ˣ) : v.adicCompletion K) ∈ s from hys)⟩

private def finIndicatorSet (exc : Finset (HeightOneSpectrum (𝓞 K))) (c : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (ρ : HeightOneSpectrum (𝓞 K) → WithZero (Multiplicative ℤ)) : Set (FiniteAdeleRing (𝓞 K) K) :=
  {x | (∀ v ∈ exc,
      Valued.v (((c⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v * x v - 1) < ρ v) ∧
    ∀ v, v ∉ exc → x v ∈ v.adicCompletionIntegers K}

private theorem isClopen_finIndicatorSet (exc : Finset (HeightOneSpectrum (𝓞 K))) (c : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (ρ : HeightOneSpectrum (𝓞 K) → WithZero (Multiplicative ℤ))
    (hρ : ∀ v : HeightOneSpectrum (𝓞 K), IsClopen {y : v.adicCompletion K | Valued.v y < ρ v}) :
    IsClopen (finIndicatorSet exc c ρ) := by
  have hev : ∀ v : HeightOneSpectrum (𝓞 K), Continuous fun x : FiniteAdeleRing (𝓞 K) K => x v :=
    fun v => NumberField.AdelicLevel.continuous_finAdeleEval (𝓞 K) K v
  have h1 : IsClopen {x : FiniteAdeleRing (𝓞 K) K | ∀ v ∈ exc,
      Valued.v (((c⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v * x v - 1) < ρ v} := by
    have heq : {x : FiniteAdeleRing (𝓞 K) K | ∀ v ∈ exc,
        Valued.v (((c⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v * x v - 1) < ρ v} =
        ⋂ v ∈ exc, (fun x : FiniteAdeleRing (𝓞 K) K =>
          ((c⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v * x v - 1) ⁻¹'
            {y : v.adicCompletion K | Valued.v y < ρ v} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    rw [heq]
    exact isClopen_biInter_finset fun v _ => (hρ v).preimage ((continuous_const.mul (hev v)).sub continuous_const)
  have hs2 : {x : FiniteAdeleRing (𝓞 K) K | ∀ v, v ∉ exc → x v ∈ v.adicCompletionIntegers K} =
      ⋂ (v : HeightOneSpectrum (𝓞 K)) (_ : v ∉ exc), (fun x : FiniteAdeleRing (𝓞 K) K => x v) ⁻¹'
        (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
  have h2c : IsClosed {x : FiniteAdeleRing (𝓞 K) K | ∀ v, v ∉ exc → x v ∈ v.adicCompletionIntegers K} := by
    rw [hs2]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      (NumberField.AdelicLevel.isClosed_adicCompletionIntegers (K := K) v).preimage (hev v)
  have h2o : IsOpen {x : FiniteAdeleRing (𝓞 K) K | ∀ v, v ∉ exc → x v ∈ v.adicCompletionIntegers K} := by
    show IsOpen {x : RestrictedProduct (fun w : HeightOneSpectrum (𝓞 K) => w.adicCompletion K)
        (fun w => (w.adicCompletionIntegers K : Set (w.adicCompletion K))) Filter.cofinite |
          ∀ w, w ∉ exc → x.1 w ∈ (w.adicCompletionIntegers K : Set (w.adicCompletion K))}
    exact RestrictedProduct.isOpen_forall_imp_mem (R := fun w : HeightOneSpectrum (𝓞 K) => w.adicCompletion K)
      (A := fun w => (w.adicCompletionIntegers K : Set (w.adicCompletion K))) (p := fun w => w ∉ exc)
      fun w => Valued.isOpen_valuationSubring (w.adicCompletion K)
  exact h1.inter ⟨h2c, h2o⟩

private theorem finIndicatorSet_subset_image (exc : Finset (HeightOneSpectrum (𝓞 K)))
    (c : (FiniteAdeleRing (𝓞 K) K)ˣ) (hc1 : ∀ v, v ∉ exc → (c : FiniteAdeleRing (𝓞 K) K) v = 1)
    (ρ : HeightOneSpectrum (𝓞 K) → WithZero (Multiplicative ℤ))
    (hρ1 : ∀ (v : HeightOneSpectrum (𝓞 K)) (y : v.adicCompletion K), Valued.v (y - 1) < ρ v → Valued.v y = 1) :
    finIndicatorSet exc c ρ ⊆
      (fun y => (c : FiniteAdeleRing (𝓞 K) K) * y) '' NumberField.AdelicLevel.integralFiniteAdeles (𝓞 K) K := by
  intro x hx
  refine ⟨((c⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) * x, ?_, ?_⟩
  · intro v
    show (((c⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) * x) v ∈ v.adicCompletionIntegers K
    rw [finAdele_mul_apply]
    by_cases hv : v ∈ exc
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v]
      exact (hρ1 v _ (hx.1 v hv)).le
    · have hci : ((c⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v = 1 := by
        have h := finIdeleUnit_inv_apply_mul c v
        rwa [hc1 v hv, mul_one] at h
      rw [hci, one_mul]
      exact hx.2 v hv
  · show (c : FiniteAdeleRing (𝓞 K) K) * (((c⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) * x) = x
    rw [Units.mul_inv_cancel_left]

private theorem isOpen_archUnits_mixedSpace : IsOpen (archUnits K) := by
  have h : archUnits K = {z : mixedEmbedding.mixedSpace K | IsUnit z} := by
    ext z
    simp only [archUnits, Set.mem_ofPred_eq]
    constructor
    · intro hz
      have h' := hz.map (InfiniteAdeleRing.ringEquiv_mixedSpace K)
      rwa [RingEquiv.apply_symm_apply] at h'
    · intro hz
      exact hz.map (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
  rw [h]
  exact Units.isOpen

private theorem diagOne_eq_archTorus_mul (t : (AdeleRing (𝓞 K) K)ˣ) :
    diagOne t = archTorus K (InfiniteAdeleRing.ringEquiv_mixedSpace K (t : AdeleRing (𝓞 K) K).1) *
      diagOne (finIdele K (finPart K t)) := by
  have hzu : IsUnit ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
      (InfiniteAdeleRing.ringEquiv_mixedSpace K (t : AdeleRing (𝓞 K) K).1)) := by
    rw [RingEquiv.symm_apply_apply]
    exact (Units.map (NumberField.AdelicLevel.adeleArch (𝓞 K) K).toMonoidHom t).isUnit
  have key : t = (show (AdeleRing (𝓞 K) K)ˣ from
      MulEquiv.prodUnits.symm (hzu.unit, (1 : (FiniteAdeleRing (𝓞 K) K)ˣ))) * finIdele K (finPart K t) := by
    refine Units.ext (Prod.ext ?_ ?_)
    · show (t : AdeleRing (𝓞 K) K).1 = (hzu.unit : InfiniteAdeleRing K) * 1
      rw [mul_one, IsUnit.unit_spec, RingEquiv.symm_apply_apply]
    · show (t : AdeleRing (𝓞 K) K).2 = 1 * (finPart K t : FiniteAdeleRing (𝓞 K) K)
      rw [one_mul]
      rfl
  rw [archTorus_of_isUnit K hzu]
  exact (congrArg diagOne key).trans (map_mul diagOne _ _)

private theorem contDiff_ofReal_mul_of_contDiffOn {β : mixedEmbedding.mixedSpace K → ℝ}
    (hβs : tsupport β ⊆ archUnits K) (hβd : ContDiff ℝ (⊤ : ℕ∞) β)
    {A : mixedEmbedding.mixedSpace K → ℂ} (hA : ContDiffOn ℝ (⊤ : ℕ∞) A (archUnits K)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => ((β z : ℝ) : ℂ) * A z) := by
  have hβc : ContDiff ℝ (⊤ : ℕ∞) (fun z => ((β z : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp hβd : ContDiff ℝ (⊤ : ℕ∞) (fun z => ((β z : ℝ) : ℂ)))
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ archUnits K
  · exact hβc.contDiffAt.mul (hA.contDiffAt ((isOpen_archUnits_mixedSpace (K := K)).mem_nhds hz))
  · have hz' : z ∉ tsupport β := fun h' => hz (hβs h')
    have h0 : (fun w => ((β w : ℝ) : ℂ) * A w) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds hz'] with w hw
      rw [image_eq_zero_of_notMem_tsupport hw, Complex.ofReal_zero, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq h0

theorem exists_standardOutside_mul_whittakerCoefficient_diagOne_eq
    (D : Set (AdelicGL2 (𝓞 K) K)) (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) (exc : Finset (HeightOneSpectrum (𝓞 K)))
    {φ₁ φ₂ : AdelicGL2 (𝓞 K) K → ℂ} (hφ₁ : IsKfSmooth K φ₁) (hφ₂ : IsKfSmooth K φ₂)
    (hφ₁t : ∀ g₀ : AdelicGL2 (𝓞 K) K, ArchTorusSmooth K D ψ φ₁ g₀)
    (hφ₂t : ∀ g₀ : AdelicGL2 (𝓞 K) K, ArchTorusSmooth K D ψ φ₂ g₀)
    (t₀ : (AdeleRing (𝓞 K) K)ˣ)
    (ht₀ : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc → ((t₀ : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) v = 1)
    (h₁ : whittakerCoefficient K (pinsOf K D) ψ φ₁ 1 (diagOne t₀) ≠ 0)
    (h₂ : whittakerCoefficient K (pinsOf K D) ψ φ₂ 1 (diagOne t₀) ≠ 0) :
    ∃ b₁ b₂ : AdeleRing (𝓞 K) K → ℂ, StandardOutside K exc b₁ ∧ StandardOutside K exc b₂ ∧
      (∀ t : (AdeleRing (𝓞 K) K)ˣ,
        (∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc → ((t : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) v = 1) →
          b₁ (t : AdeleRing (𝓞 K) K) * whittakerCoefficient K (pinsOf K D) ψ φ₁ 1 (diagOne t) =
            b₂ (t : AdeleRing (𝓞 K) K) * whittakerCoefficient K (pinsOf K D) ψ φ₂ 1 (diagOne t)) ∧
      b₁ (t₀ : AdeleRing (𝓞 K) K) * whittakerCoefficient K (pinsOf K D) ψ φ₁ 1 (diagOne t₀) ≠ 0 := by
  classical
  have hcval : ∀ v, (finPart K t₀ : FiniteAdeleRing (𝓞 K) K) v =
      ((t₀ : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) v := fun v => rfl
  have hc1 : ∀ v, v ∉ exc → (finPart K t₀ : FiniteAdeleRing (𝓞 K) K) v = 1 := fun v hv => by
    rw [hcval]
    exact ht₀ v hv
  obtain ⟨W₁, hW₁o, hW₁1, hW₁⟩ := exists_isOpen_forall_apply_mul_eq_of_isKfSmooth hφ₁
  obtain ⟨W₂, hW₂o, hW₂1, hW₂⟩ := exists_isOpen_forall_apply_mul_eq_of_isKfSmooth hφ₂
  have hW : W₁ ∩ W₂ ∈ 𝓝 (1 : AdelicGL2 (𝓞 K) K) := Filter.inter_mem (hW₁o.mem_nhds hW₁1) (hW₂o.mem_nhds hW₂1)
  choose ρ hρc hρ0 hρ using fun v : HeightOneSpectrum (𝓞 K) => exists_radius_torusInsert_mem (K := K) v hW
  have hρ1 : ∀ (v : HeightOneSpectrum (𝓞 K)) (y : v.adicCompletion K), Valued.v (y - 1) < ρ v → Valued.v y = 1 := by
    intro v y hy
    obtain ⟨_, h1, _⟩ := hρ v y hy
    exact h1
  set E : Set (FiniteAdeleRing (𝓞 K) K) := finIndicatorSet exc (finPart K t₀) ρ with hE
  have hEcl : IsClopen E := isClopen_finIndicatorSet exc (finPart K t₀) ρ hρc
  have hElc : IsLocallyConstant (E.indicator (1 : FiniteAdeleRing (𝓞 K) K → ℂ)) :=
    isLocallyConstant_indicator_one hEcl.isOpen hEcl.isClosed
  have hEsub : E ⊆ (fun y => (finPart K t₀ : FiniteAdeleRing (𝓞 K) K) * y) ''
      NumberField.AdelicLevel.integralFiniteAdeles (𝓞 K) K :=
    finIndicatorSet_subset_image exc (finPart K t₀) hc1 ρ hρ1
  have hEc : IsCompact E :=
    ((NumberField.AdelicLevel.isCompact_integralFiniteAdeles (𝓞 K) K).image
      (continuous_const_mul _)).of_isClosed_subset hEcl.isClosed hEsub
  have hEcs : HasCompactSupport (E.indicator (1 : FiniteAdeleRing (𝓞 K) K → ℂ)) :=
    HasCompactSupport.intro' hEc hEcl.isClosed fun x hx => Set.indicator_of_notMem hx _
  have hcE : (finPart K t₀ : FiniteAdeleRing (𝓞 K) K) ∈ E := by
    refine ⟨fun v _ => ?_, fun v hv => ?_⟩
    · rw [finIdeleUnit_inv_apply_mul, sub_self, Valuation.map_zero]
      exact hρ0 v
    · rw [hc1 v hv]
      exact one_mem _
  have hz₀u : InfiniteAdeleRing.ringEquiv_mixedSpace K (t₀ : AdeleRing (𝓞 K) K).1 ∈ archUnits K := by
    show IsUnit ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
      (InfiniteAdeleRing.ringEquiv_mixedSpace K (t₀ : AdeleRing (𝓞 K) K).1))
    rw [RingEquiv.symm_apply_apply]
    exact (Units.map (NumberField.AdelicLevel.adeleArch (𝓞 K) K).toMonoidHom t₀).isUnit
  obtain ⟨β, hβs, hβcs, hβd, -, hβ1⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) ((isOpen_archUnits_mixedSpace (K := K)).mem_nhds hz₀u)
  have hgcs : ∀ A : mixedEmbedding.mixedSpace K → ℂ, HasCompactSupport (fun z => ((β z : ℝ) : ℂ) * A z) := fun A =>
    ((hβcs.comp_left (show Complex.ofReal 0 = 0 from Complex.ofReal_zero) :
      HasCompactSupport (fun z => ((β z : ℝ) : ℂ))).mul_right :
      HasCompactSupport (fun z => ((β z : ℝ) : ℂ) * A z))
  have hG : ∀ (φ : AdelicGL2 (𝓞 K) K → ℂ), (∀ g₀ : AdelicGL2 (𝓞 K) K, ArchTorusSmooth K D ψ φ g₀) →
      ∃ G : SchwartzMap (mixedEmbedding.mixedSpace K) ℂ, ∀ z, G z = ((β z : ℝ) : ℂ) *
        whittakerCoefficient K (pinsOf K D) ψ φ 1 (archTorus K z * diagOne (finIdele K (finPart K t₀))) :=
    fun φ hφt =>
      ⟨(hgcs fun z => whittakerCoefficient K (pinsOf K D) ψ φ 1
          (archTorus K z * diagOne (finIdele K (finPart K t₀)))).toSchwartzMap
        (contDiff_ofReal_mul_of_contDiffOn hβs hβd (hφt (diagOne (finIdele K (finPart K t₀))))),
        fun z => rfl⟩
  obtain ⟨G₁, hG₁⟩ := hG φ₂ hφ₂t
  obtain ⟨G₂, hG₂⟩ := hG φ₁ hφ₁t
  have hSO : ∀ G : SchwartzMap (mixedEmbedding.mixedSpace K) ℂ,
      StandardOutside K exc (fun x => G (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) * E.indicator 1 x.2) := by
    intro G
    refine ⟨NumberField.AdelicFourier.mem_schwartzBruhat_of_mem_pureTensorSet
      (NumberField.AdelicFourier.tensor_mem_pureTensorSet G (E.indicator 1) hElc hEcs), ?_, ?_⟩
    · intro x hx v hv
      have hx2 : E.indicator (1 : FiniteAdeleRing (𝓞 K) K → ℂ) x.2 ≠ 0 := right_ne_zero_of_mul hx
      exact (Set.mem_of_indicator_ne_zero hx2).2 v hv
    · intro x y hxy hexc hxI hyI
      have hiff : x.2 ∈ E ↔ y.2 ∈ E := by
        constructor
        · rintro ⟨hb, -⟩
          exact ⟨fun v hv => by rw [← hexc v hv]; exact hb v hv, fun v hv => hyI v hv⟩
        · rintro ⟨hb, -⟩
          exact ⟨fun v hv => by rw [hexc v hv]; exact hb v hv, fun v hv => hxI v hv⟩
      have hh' : E.indicator (1 : FiniteAdeleRing (𝓞 K) K → ℂ) x.2 = E.indicator 1 y.2 := by
        by_cases hxE : x.2 ∈ E
        · simp only [Set.indicator_of_mem hxE, Set.indicator_of_mem (hiff.mp hxE), Pi.one_apply]
        · rw [Set.indicator_of_notMem hxE, Set.indicator_of_notMem (fun hy => hxE (hiff.mpr hy))]
      show G (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) * E.indicator 1 x.2 =
        G (InfiniteAdeleRing.ringEquiv_mixedSpace K y.1) * E.indicator 1 y.2
      rw [hxy, hh']
  refine ⟨fun x => G₁ (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) * E.indicator 1 x.2,
    fun x => G₂ (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) * E.indicator 1 x.2, hSO G₁, hSO G₂, ?_, ?_⟩
  ·
    intro t ht
    by_cases htE : ((t : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) ∈ E
    ·
      have huv : ∀ v, (((finPart K t₀)⁻¹ * finPart K t : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v =
          (((finPart K t₀)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v *
            ((t : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) v := fun v => rfl
      have hy : ∀ v ∈ exc,
          Valued.v ((((finPart K t₀)⁻¹ * finPart K t : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v - 1)
            < ρ v := fun v hv => by
        rw [huv]
        exact htE.1 v hv
      have hu1 : ∀ v, v ∉ exc →
          (((finPart K t₀)⁻¹ * finPart K t : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v = 1 := by
        intro v hv
        have hci := finIdeleUnit_inv_apply_mul (finPart K t₀) v
        rw [hc1 v hv, mul_one] at hci
        rw [huv, hci, one_mul]
        exact ht v hv
      have hu0 : ∀ v,
          (((finPart K t₀)⁻¹ * finPart K t : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v ≠ 0 :=
        finIdeleUnit_apply_ne_zero _
      let U : (v : HeightOneSpectrum (𝓞 K)) → (v.adicCompletion K)ˣ := fun v => Units.mk0 _ (hu0 v)
      have hUW : ∀ v ∈ exc, torusInsert K v (U v) ∈ W₁ ∩ W₂ := by
        intro v hv
        obtain ⟨hy0, -, hmem⟩ := hρ v _ (hy v hv)
        exact hmem
      have hfixprod : ∀ s : Finset (HeightOneSpectrum (𝓞 K)), s ⊆ exc →
          (∀ x, φ₁ (x * diagOne (finIdele K (∏ v ∈ s, Units.map
              (spliceOneHom K v : v.adicCompletion K →* FiniteAdeleRing (𝓞 K) K) (U v)))) = φ₁ x) ∧
          ∀ x, φ₂ (x * diagOne (finIdele K (∏ v ∈ s, Units.map
              (spliceOneHom K v : v.adicCompletion K →* FiniteAdeleRing (𝓞 K) K) (U v)))) = φ₂ x := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _
          rw [Finset.prod_empty, map_one, map_one]
          exact ⟨fun x => by rw [mul_one], fun x => by rw [mul_one]⟩
        | insert a s ha ih =>
          intro hsub
          obtain ⟨h1, h2⟩ := ih ((Finset.subset_insert a s).trans hsub)
          have haexc : a ∈ exc := hsub (Finset.mem_insert_self a s)
          have hga : glArch (𝓞 K) K (torusInsert K a (U a)) = 1 :=
            glArch_diagOne_finIdele K
              (Units.map (spliceOneHom K a : a.adicCompletion K →* FiniteAdeleRing (𝓞 K) K) (U a))
          have h1a : ∀ x, φ₁ (x * torusInsert K a (U a)) = φ₁ x := hW₁ _ (hUW a haexc).1 hga
          have h2a : ∀ x, φ₂ (x * torusInsert K a (U a)) = φ₂ x := hW₂ _ (hUW a haexc).2 hga
          rw [Finset.prod_insert ha, map_mul, map_mul]
          refine ⟨fun x => ?_, fun x => ?_⟩
          · rw [← mul_assoc, h1]
            exact h1a x
          · rw [← mul_assoc, h2]
            exact h2a x
      have hfix := hfixprod exc subset_rfl
      set P : (FiniteAdeleRing (𝓞 K) K)ˣ :=
        ∏ v ∈ exc, Units.map (spliceOneHom K v : v.adicCompletion K →* FiniteAdeleRing (𝓞 K) K) (U v) with hP
      have huprod : (finPart K t₀)⁻¹ * finPart K t = P := by
        ext w
        rw [hP, Units.coe_prod, UnipotentDepth.finAdele_prod_apply]
        simp only [Units.coe_map]
        by_cases hw : w ∈ exc
        · rw [Finset.prod_eq_single_of_mem w hw]
          · rw [spliceOneHom_apply_self]
            rfl
          · intro v _ hvw
            exact spliceOneHom_apply_of_ne K v _ (Ne.symm hvw)
        · rw [Finset.prod_eq_one]
          · exact congrArg HeightOneSpectrum.adicCompletion.toCompletion (hu1 w hw)
          · intro v hv
            exact spliceOneHom_apply_of_ne K v _ (by rintro rfl; exact hw hv)
      have hsplit : finPart K t = finPart K t₀ * ((finPart K t₀)⁻¹ * finPart K t) := by rw [mul_inv_cancel_left]
      have hdiag : diagOne t = archTorus K (InfiniteAdeleRing.ringEquiv_mixedSpace K (t : AdeleRing (𝓞 K) K).1) *
          diagOne (finIdele K (finPart K t₀)) * diagOne (finIdele K P) := by
        rw [← huprod, mul_assoc, ← map_mul, ← map_mul, ← hsplit]
        exact diagOne_eq_archTorus_mul t
      have hW1 : whittakerCoefficient K (pinsOf K D) ψ φ₁ 1 (diagOne t) =
          whittakerCoefficient K (pinsOf K D) ψ φ₁ 1
            (archTorus K (InfiniteAdeleRing.ringEquiv_mixedSpace K (t : AdeleRing (𝓞 K) K).1) *
              diagOne (finIdele K (finPart K t₀))) := by
        rw [hdiag, ← whittakerCoefficient_mul_right,
          (funext hfix.1 : (fun w => φ₁ (w * diagOne (finIdele K P))) = φ₁)]
      have hW2 : whittakerCoefficient K (pinsOf K D) ψ φ₂ 1 (diagOne t) =
          whittakerCoefficient K (pinsOf K D) ψ φ₂ 1
            (archTorus K (InfiniteAdeleRing.ringEquiv_mixedSpace K (t : AdeleRing (𝓞 K) K).1) *
              diagOne (finIdele K (finPart K t₀))) := by
        rw [hdiag, ← whittakerCoefficient_mul_right,
          (funext hfix.2 : (fun w => φ₂ (w * diagOne (finIdele K P))) = φ₂)]
      have hht : E.indicator (1 : FiniteAdeleRing (𝓞 K) K → ℂ) ((t : AdeleRing (𝓞 K) K).2) = 1 :=
        Set.indicator_of_mem htE _
      show G₁ (InfiniteAdeleRing.ringEquiv_mixedSpace K (t : AdeleRing (𝓞 K) K).1) *
            E.indicator 1 (t : AdeleRing (𝓞 K) K).2 * whittakerCoefficient K (pinsOf K D) ψ φ₁ 1 (diagOne t) =
          G₂ (InfiniteAdeleRing.ringEquiv_mixedSpace K (t : AdeleRing (𝓞 K) K).1) *
            E.indicator 1 (t : AdeleRing (𝓞 K) K).2 * whittakerCoefficient K (pinsOf K D) ψ φ₂ 1 (diagOne t)
      rw [hG₁, hG₂, hht, hW1, hW2]
      ring
    · have h0 : E.indicator (1 : FiniteAdeleRing (𝓞 K) K → ℂ) ((t : AdeleRing (𝓞 K) K).2) = 0 :=
        Set.indicator_of_notMem htE _
      show G₁ (InfiniteAdeleRing.ringEquiv_mixedSpace K (t : AdeleRing (𝓞 K) K).1) *
            E.indicator 1 (t : AdeleRing (𝓞 K) K).2 * whittakerCoefficient K (pinsOf K D) ψ φ₁ 1 (diagOne t) =
          G₂ (InfiniteAdeleRing.ringEquiv_mixedSpace K (t : AdeleRing (𝓞 K) K).1) *
            E.indicator 1 (t : AdeleRing (𝓞 K) K).2 * whittakerCoefficient K (pinsOf K D) ψ φ₂ 1 (diagOne t)
      rw [h0, mul_zero, mul_zero, zero_mul, zero_mul]
  ·
    have hdiag₀ : diagOne t₀ = archTorus K (InfiniteAdeleRing.ringEquiv_mixedSpace K (t₀ : AdeleRing (𝓞 K) K).1) *
        diagOne (finIdele K (finPart K t₀)) := diagOne_eq_archTorus_mul t₀
    have hht₀ : E.indicator (1 : FiniteAdeleRing (𝓞 K) K → ℂ) ((t₀ : AdeleRing (𝓞 K) K).2) = 1 :=
      Set.indicator_of_mem hcE _
    show G₁ (InfiniteAdeleRing.ringEquiv_mixedSpace K (t₀ : AdeleRing (𝓞 K) K).1) *
        E.indicator 1 (t₀ : AdeleRing (𝓞 K) K).2 * whittakerCoefficient K (pinsOf K D) ψ φ₁ 1 (diagOne t₀) ≠ 0
    rw [hG₁, hht₀, hβ1, ← hdiag₀]
    simp only [Complex.ofReal_one, one_mul, mul_one]
    exact mul_ne_zero h₂ h₁

theorem whittakerCoefficientIntegrable_of_continuous (D : Set (AdelicGL2 (𝓞 K) K))
    {ψ : AddChar (AdeleRing (𝓞 K) K) ℂ} (hψ : IsGlobalAddChar K ψ) {f : AdelicGL2 (𝓞 K) K → ℂ} (hf : Continuous f)
    (α : K) (g : AdelicGL2 (𝓞 K) K) : WhittakerCoefficientIntegrable K (pinsOf K D) ψ f α g := by
  unfold WhittakerCoefficientIntegrable
  haveI : IsProbabilityMeasure (pinsOf K D).ν := isProbabilityMeasure_cond_adelicBox K
  have hu : Continuous (fun x : AdeleRing (𝓞 K) K => unipotentGL2 x) := continuous_unipotentGL2
  obtain ⟨C₀, hC₀, hbox⟩ := exists_isCompact_adelicBox_subset K
  have hc : Continuous (fun x : AdeleRing (𝓞 K) K =>
      f (unipotentGL2 x * g) * ψ (-(algebraMap K (AdeleRing (𝓞 K) K) α * x))) :=
    (hf.comp (hu.mul continuous_const)).mul (hψ.continuous.comp (continuous_const.mul continuous_id).neg)
  obtain ⟨M, hM⟩ := hC₀.exists_bound_of_continuousOn hc.continuousOn
  refine (integrable_const M).mono' hc.aestronglyMeasurable ?_
  have hae : ∀ᵐ x ∂(pinsOf K D).ν, x ∈ adelicBox K := ProbabilityTheory.ae_cond_mem (measurableSet_adelicBox K)
  exact hae.mono fun x hx => hM x (hbox hx)

theorem isMatchVector_of_realization (D : Set (AdelicGL2 (𝓞 K) K))
    (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) (hψ : IsGlobalAddChar K ψ) (Φ : HeckeEigensystem K ℂ)
    (R : SmoothCuspRealizationAt K (pinsOf K D) Φ.toRawCentral)
    (hR : IsGenuineCuspRealizationAt K (pinsOf K D) Φ.toRawCentral R)
    (exc : Finset (HeightOneSpectrum (𝓞 K))) (hexc : R.exceptionalSet ⊆ exc)
    (hlevel : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc → ¬ v.asIdeal ∣ Φ.toRawCentral.level) :
    IsMatchVector K D ψ (fun x => ((R.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
      Φ.toRawCentral.level exc Φ.toRawCentral.a Φ.toRawCentral.b R.toFun := by
  have hcusp : IsCuspAutomorphicFnAt K (pinsOf K D) R.centralChar R.toFun := R.smoothCusp.1
  have hls : IsLsXiFunction (𝓞 K) K (pinsOf K D).Z R.centralChar R.toFun := by
    letI := (pinsOf K D).mS
    exact ((lsXiMemberAt_iff (𝓞 K) K (pinsOf K D).μ (pinsOf K D).Z R.centralChar (pinsOf K D).D R.toFun).mp
      R.smoothCusp.1.1).1
  have hint : ∀ (α : K) (g : AdelicGL2 (𝓞 K) K), WhittakerCoefficientIntegrable K (pinsOf K D) ψ R.toFun α g :=
    whittakerCoefficientIntegrable_of_continuous D hψ hR
  have hv' : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc → v ∉ R.exceptionalSet := fun v hv h => hv (hexc h)
  exact
    { left_invariant := fun γ g => R.left_invariant γ g
      continuous := hR
      off_exc_invariant := fun _ _ _ hk g => R.level_invariant g _ hk
      central := fun x g => hls.central_transform ⟨x, Subgroup.mem_top x⟩ g
      integrable := hint
      cusp := hcusp.2
      hecke := fun v hv g => by
        haveI := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
        letI : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
        have hcard : Fintype.card (𝓞 K ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
          rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
        have h :=
          SmoothCuspRealizationAt.sum_whittakerCoefficient_mul_placeEmbed_repSome_add_eq_a_mul_whittakerCoefficient
            K D Φ.toRawCentral R ψ hint v (hv' v hv) (heckePi K v) (heckePi_ne_zero K v)
            (fun c => algebraMap (𝓞 K) (v.adicCompletionIntegers K) (heckeSec K v c)) hcard
            ((heckeSec_spec K v).2 _ (hlevel v hv)) 1 g
        rw [finsum_eq_sum_of_fintype]
        exact h
      central_hecke := fun v hv ϖ hϖ0 hgen g =>
        SmoothCuspRealizationAt.whittakerCoefficient_mul_placeEmbed_scalarPi_eq_b_mul_whittakerCoefficient
          K D Φ.toRawCentral R ψ v (hv' v hv) ϖ hϖ0 hgen 1 g }

namespace CompactSlabComparison

theorem isKfSmooth_mul_right {φ : AdelicGL2 (𝓞 K) K → ℂ} (hφ : IsKfSmooth K φ) (h : AdelicGL2 (𝓞 K) K) :
    IsKfSmooth K (fun z => φ (z * h)) := by
  rw [isKfSmooth_iff] at hφ ⊢
  rw [FLT.SmoothVectors.isSmoothVector_iff_isOpen_stabilizer] at hφ
  have hmem : ∀ u : finiteAdelicGL2Subgroup K,
      ((MulAut.conj h⁻¹).toMonoidHom.comp (finiteAdelicGL2Subgroup K).subtype) u ∈ finiteAdelicGL2Subgroup K := by
    intro u
    have hu : glArch (𝓞 K) K (u : AdelicGL2 (𝓞 K) K) = 1 := (mem_finiteAdelicGL2Subgroup_iff K u).mp u.2
    rw [mem_finiteAdelicGL2Subgroup_iff]
    simp [map_mul, map_inv, hu]
  set c : finiteAdelicGL2Subgroup K →* finiteAdelicGL2Subgroup K :=
    ((MulAut.conj h⁻¹).toMonoidHom.comp (finiteAdelicGL2Subgroup K).subtype).codRestrict _ hmem with hc
  refine FLT.SmoothVectors.IsSmoothVector.of_isOpen_subgroup
    ((MulAction.stabilizer (finiteAdelicGL2Subgroup K) (FLT.SmoothVectors.RightTranslationFn.mk φ)).comap c) ?_ ?_
  · rw [Subgroup.coe_comap]
    refine hφ.preimage ?_
    exact continuous_induced_rng.2 ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  · rw [FLT.SmoothVectors.isSmoothVector_iff_isOpen_stabilizer]
    convert isOpen_univ
    ext u
    simp only [SetLike.mem_coe, Set.mem_univ, iff_true, MulAction.mem_stabilizer_iff]
    obtain ⟨u, hu⟩ := u
    have hfix : c u • FLT.SmoothVectors.RightTranslationFn.mk φ = FLT.SmoothVectors.RightTranslationFn.mk φ :=
      MulAction.mem_stabilizer_iff.mp (Subgroup.mem_comap.mp hu)
    have hcu : ((c u : finiteAdelicGL2Subgroup K) : AdelicGL2 (𝓞 K) K) = h⁻¹ * u * h := by
      simp [hc]
    refine FLT.SmoothVectors.RightTranslationFn.ext fun x => ?_
    have hx := congrArg (fun f => FLT.SmoothVectors.RightTranslationFn.toFun f (x * h)) hfix
    simp only [Subgroup.smul_def, FLT.SmoothVectors.RightTranslationFn.toFun_smul] at hx
    rw [hcu] at hx
    change φ (x * h * (h⁻¹ * u * h)) = φ (x * h) at hx
    change φ (x * u * h) = φ (x * h)
    simpa only [mul_assoc, mul_inv_cancel_left] using hx

end CompactSlabComparison

section CoreVars

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {wt : α → ℝ} {C : ℝ}

private def wpair (μ : Measure α) (wt : α → ℝ) (x y : α → ℂ) : ℂ :=
  ∫ a, x a * (starRingEnd ℂ) (y a) * ((wt a : ℝ) : ℂ) ∂μ

private def wsq (μ : Measure α) (wt : α → ℝ) (x : α → ℂ) : ℝ :=
  ∫ a, ‖x a‖ ^ 2 * wt a ∂μ

private theorem wpair_self (x : α → ℂ) : wpair μ wt x x = ((wsq μ wt x : ℝ) : ℂ) := by
  unfold wpair wsq
  have h : ∀ a, x a * (starRingEnd ℂ) (x a) * ((wt a : ℝ) : ℂ) = ((‖x a‖ ^ 2 * wt a : ℝ) : ℂ) :=
    fun a => by
      rw [Complex.mul_conj, Complex.ofReal_mul, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp_rw [h]
  exact integral_ofReal

private theorem wsq_nonneg (hpos : ∀ a, 0 ≤ wt a) (x : α → ℂ) : 0 ≤ wsq μ wt x :=
  integral_nonneg fun a => mul_nonneg (sq_nonneg _) (hpos a)

private theorem norm_wpair_self (hpos : ∀ a, 0 ≤ wt a) (x : α → ℂ) : ‖wpair μ wt x x‖ = wsq μ wt x := by
  rw [wpair_self, Complex.norm_real, Real.norm_of_nonneg (wsq_nonneg hpos x)]

private theorem wsq_congr {x y : α → ℂ} (h : ∀ a, x a = y a) : wsq μ wt x = wsq μ wt y := by
  unfold wsq; simp only [h]

private theorem wsq_sub_add_wsq_add (hwt : AEStronglyMeasurable wt μ) (hC : ∀ᵐ a ∂μ, ‖wt a‖ ≤ C)
    {x y : α → ℂ} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) :
    wsq μ wt (fun a => x a - y a) + wsq μ wt (fun a => x a + y a) = 2 * wsq μ wt x + 2 * wsq μ wt y := by
  have hxy : MemLp (fun a => x a - y a) 2 μ := hx.sub hy
  have hxy' : MemLp (fun a => x a + y a) 2 μ := hx.add hy
  unfold wsq
  rw [← integral_add (integrable_norm_sq_mul hxy hwt hC) (integrable_norm_sq_mul hxy' hwt hC),
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_norm_sq_mul hx hwt hC).const_mul 2) ((integrable_norm_sq_mul hy hwt hC).const_mul 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  have h := parallelogram_law_with_norm ℂ (x a) (y a)
  have h' : ‖x a - y a‖ ^ 2 + ‖x a + y a‖ ^ 2 = 2 * ‖x a‖ ^ 2 + 2 * ‖y a‖ ^ 2 := by
    simp only [sq]; linarith [h]
  calc ‖x a - y a‖ ^ 2 * wt a + ‖x a + y a‖ ^ 2 * wt a
      = (‖x a - y a‖ ^ 2 + ‖x a + y a‖ ^ 2) * wt a := by ring
    _ = (2 * ‖x a‖ ^ 2 + 2 * ‖y a‖ ^ 2) * wt a := by rw [h']
    _ = 2 * (‖x a‖ ^ 2 * wt a) + 2 * (‖y a‖ ^ 2 * wt a) := by ring

private theorem wsq_two_smul (x : α → ℂ) : wsq μ wt (fun a => 2 * x a) = 4 * wsq μ wt x := by
  unfold wsq
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  simp only [norm_mul, Complex.norm_ofNat, mul_pow]
  ring

private theorem wsq_sub_smul (hwt : AEStronglyMeasurable wt μ) (hC : ∀ᵐ a ∂μ, ‖wt a‖ ≤ C)
    {w t : α → ℂ} (hw : MemLp w 2 μ) (ht : MemLp t 2 μ) (l : ℂ) :
    wsq μ wt (fun a => w a - l * t a) =
      wsq μ wt w - 2 * ((starRingEnd ℂ) l * wpair μ wt w t).re + ‖l‖ ^ 2 * wsq μ wt t := by
  have h1 := integrable_norm_sq_mul hw hwt hC
  have h2 := integrable_norm_sq_mul ht hwt hC
  have h3 := integrable_mul_conj_mul hw ht hwt hC
  have hpt : ∀ a, ‖w a - l * t a‖ ^ 2 * wt a =
      ‖w a‖ ^ 2 * wt a - 2 * ((starRingEnd ℂ) l * (w a * (starRingEnd ℂ) (t a) * ((wt a : ℝ) : ℂ))).re +
        ‖l‖ ^ 2 * (‖t a‖ ^ 2 * wt a) := by
    intro a
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hY :
      Integrable (fun a => 2 * ((starRingEnd ℂ) l * (w a * (starRingEnd ℂ) (t a) * ((wt a : ℝ) : ℂ))).re) μ :=
    (h3.const_mul _).re.const_mul 2
  have hZ : Integrable (fun a => ‖l‖ ^ 2 * (‖t a‖ ^ 2 * wt a)) μ := h2.const_mul _
  have hYeq : ∫ a, 2 * ((starRingEnd ℂ) l * (w a * (starRingEnd ℂ) (t a) * ((wt a : ℝ) : ℂ))).re ∂μ =
      2 * ((starRingEnd ℂ) l * wpair μ wt w t).re := by
    rw [integral_const_mul]
    congr 1
    exact (integral_re (h3.const_mul _)).trans (by rw [integral_const_mul]; rfl)
  unfold wsq
  simp_rw [hpt]
  have hXY : Integrable (fun a => ‖w a‖ ^ 2 * wt a -
      2 * ((starRingEnd ℂ) l * (w a * (starRingEnd ℂ) (t a) * ((wt a : ℝ) : ℂ))).re) μ := h1.sub hY
  rw [integral_add hXY hZ, integral_sub h1 hY, hYeq, integral_const_mul]

private theorem exists_minimizing_sequence (hwt : AEStronglyMeasurable wt μ) (hC : ∀ᵐ a ∂μ, ‖wt a‖ ≤ C)
    (hpos : ∀ a, 0 ≤ wt a) (V : Submodule ℂ (α → ℂ)) (hV : ∀ u ∈ V, MemLp u 2 μ) {f : α → ℂ}
    (hf : MemLp f 2 μ) :
    ∃ u : ℕ → α → ℂ, (∀ n, u n ∈ V) ∧
      (∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ m n, n₀ ≤ m → n₀ ≤ n →
        wsq μ wt (fun a => (f a - u m a) - (f a - u n a)) < η) ∧
      ∀ t ∈ V, Tendsto (fun n => wpair μ wt (fun a => f a - u n a) t) atTop (𝓝 0) := by
  classical
  set N : (α → ℂ) → ℝ := fun v => wsq μ wt (fun a => f a - v a) with hN
  have hNnn : ∀ v, 0 ≤ N v := fun v => wsq_nonneg hpos _
  have hbdd : BddBelow (N '' (V : Set (α → ℂ))) := ⟨0, by rintro _ ⟨v, -, rfl⟩; exact hNnn v⟩
  have hne : (N '' (V : Set (α → ℂ))).Nonempty := ⟨N 0, 0, V.zero_mem, rfl⟩
  set d : ℝ := sInf (N '' (V : Set (α → ℂ))) with hd
  have hd_le : ∀ v ∈ V, d ≤ N v := fun v hv => csInf_le hbdd ⟨v, hv, rfl⟩
  have hchoice : ∀ n : ℕ, ∃ v ∈ V, N v < d + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : sInf (N '' (V : Set (α → ℂ))) < d + 1 / ((n : ℝ) + 1) := by
      rw [← hd]; exact lt_add_of_pos_right d (by positivity)
    obtain ⟨_, ⟨v, hv, rfl⟩, hvlt⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨v, hv, hvlt⟩
  choose u hu hu_lt using hchoice
  refine ⟨u, hu, ?_, ?_⟩
  ·
    intro η hη
    obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt (show (0 : ℝ) < η / 4 by positivity)
    refine ⟨n₀, fun m n hm hn => ?_⟩
    have hxm : MemLp (fun a => f a - u m a) 2 μ := hf.sub (hV _ (hu m))
    have hxn : MemLp (fun a => f a - u n a) 2 μ := hf.sub (hV _ (hu n))
    have hpar := wsq_sub_add_wsq_add hwt hC hxm hxn
    beta_reduce at hpar
    have hmid : ((1 / 2 : ℂ) • (u m + u n)) ∈ V := V.smul_mem _ (V.add_mem (hu m) (hu n))
    have hmid_le : d ≤ N ((1 / 2 : ℂ) • (u m + u n)) := hd_le _ hmid
    have hsum : wsq μ wt (fun a => (f a - u m a) + (f a - u n a)) = 4 * N ((1 / 2 : ℂ) • (u m + u n)) := by
      rw [hN]; simp only []
      rw [← wsq_two_smul]
      refine wsq_congr fun a => ?_
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    have hm' : 1 / ((m : ℝ) + 1) ≤ 1 / ((n₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
    have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((n₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    have h1 := hu_lt m
    have h2 := hu_lt n
    simp only [hN] at h1 h2 hmid_le
    have key : wsq μ wt (fun a => (f a - u m a) - (f a - u n a)) ≤ 4 * (1 / ((n₀ : ℝ) + 1)) := by
      rw [hsum] at hpar
      simp only [hN] at hpar
      linarith
    calc wsq μ wt (fun a => (f a - u m a) - (f a - u n a)) ≤ 4 * (1 / ((n₀ : ℝ) + 1)) := key
      _ < 4 * (η / 4) := by gcongr
      _ = η := by ring
  ·
    intro t ht
    have htm : MemLp t 2 μ := hV t ht
    set Qt : ℝ := wsq μ wt t with hQt
    have hQt0 : 0 ≤ Qt := wsq_nonneg hpos t
    have hbound : ∀ n, ‖wpair μ wt (fun a => f a - u n a) t‖ ^ 2 ≤ (Qt + 1) ^ 2 * (1 / ((n : ℝ) + 1)) := by
      intro n
      set w : α → ℂ := fun a => f a - u n a with hw
      have hwm : MemLp w 2 μ := hf.sub (hV _ (hu n))
      set p : ℂ := wpair μ wt w t with hp
      set r : ℝ := 1 / (Qt + 1) with hr
      have hr0 : 0 < r := by positivity
      have hmem : (u n + ((r : ℂ) * p) • t) ∈ V := V.add_mem (hu n) (V.smul_mem _ ht)
      have hge : d ≤ N (u n + ((r : ℂ) * p) • t) := hd_le _ hmem
      have hexp : N (u n + ((r : ℂ) * p) • t) = wsq μ wt w - 2 * ((starRingEnd ℂ) ((r : ℂ) * p) * p).re +
          ‖(r : ℂ) * p‖ ^ 2 * Qt := by
        simp only [hN]
        rw [← wsq_sub_smul hwt hC hwm htm ((r : ℂ) * p)]
        refine wsq_congr fun a => ?_
        simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hre : ((starRingEnd ℂ) ((r : ℂ) * p) * p).re = r * ‖p‖ ^ 2 := by
        rw [map_mul, Complex.conj_ofReal, mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.re_ofReal_mul,
          Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hnorm : ‖(r : ℂ) * p‖ ^ 2 = r ^ 2 * ‖p‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_pow]
      have hNn : wsq μ wt w < d + 1 / ((n : ℝ) + 1) := hu_lt n
      have hineq : 2 * r * ‖p‖ ^ 2 - r ^ 2 * ‖p‖ ^ 2 * Qt ≤ 1 / ((n : ℝ) + 1) := by
        rw [hexp, hre, hnorm] at hge
        nlinarith [hge, hNn]
      have hr_eq : r * (Qt + 1) = 1 := by rw [hr]; field_simp
      have hp0 : 0 ≤ ‖p‖ ^ 2 := sq_nonneg _
      have hr_sq : r = r ^ 2 * (Qt + 1) := by
        calc r = r * (r * (Qt + 1)) := by rw [hr_eq, mul_one]
          _ = r ^ 2 * (Qt + 1) := by ring
      have h2 : 2 * r * ‖p‖ ^ 2 - r ^ 2 * ‖p‖ ^ 2 * Qt = r ^ 2 * ‖p‖ ^ 2 * (Qt + 2) := by
        calc 2 * r * ‖p‖ ^ 2 - r ^ 2 * ‖p‖ ^ 2 * Qt
            = 2 * (r ^ 2 * (Qt + 1)) * ‖p‖ ^ 2 - r ^ 2 * ‖p‖ ^ 2 * Qt := by rw [← hr_sq]
          _ = r ^ 2 * ‖p‖ ^ 2 * (Qt + 2) := by ring
      rw [h2] at hineq
      have hr2 : r ^ 2 * (Qt + 1) ^ 2 = 1 := by
        calc r ^ 2 * (Qt + 1) ^ 2 = (r * (Qt + 1)) ^ 2 := by ring
          _ = 1 := by rw [hr_eq, one_pow]
      have hmul := mul_le_mul_of_nonneg_right hineq (sq_nonneg (Qt + 1))
      have hlhs : r ^ 2 * ‖p‖ ^ 2 * (Qt + 2) * (Qt + 1) ^ 2 = ‖p‖ ^ 2 * (Qt + 2) := by
        calc r ^ 2 * ‖p‖ ^ 2 * (Qt + 2) * (Qt + 1) ^ 2 = ‖p‖ ^ 2 * (Qt + 2) * (r ^ 2 * (Qt + 1) ^ 2) := by ring
          _ = ‖p‖ ^ 2 * (Qt + 2) := by rw [hr2, mul_one]
      rw [hlhs] at hmul
      calc ‖p‖ ^ 2 ≤ ‖p‖ ^ 2 * (Qt + 2) := le_mul_of_one_le_right hp0 (by linarith)
        _ ≤ 1 / ((n : ℝ) + 1) * (Qt + 1) ^ 2 := hmul
        _ = (Qt + 1) ^ 2 * (1 / ((n : ℝ) + 1)) := mul_comm _ _
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε ^ 2 / (Qt + 1) ^ 2 by positivity)
    refine ⟨n₀, fun n hn => ?_⟩
    rw [dist_zero_right]
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((n₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    have hsq : ‖wpair μ wt (fun a => f a - u n a) t‖ ^ 2 < ε ^ 2 := by
      calc ‖wpair μ wt (fun a => f a - u n a) t‖ ^ 2 ≤ (Qt + 1) ^ 2 * (1 / ((n : ℝ) + 1)) := hbound n
        _ ≤ (Qt + 1) ^ 2 * (1 / ((n₀ : ℝ) + 1)) := by gcongr
        _ < (Qt + 1) ^ 2 * (ε ^ 2 / (Qt + 1) ^ 2) := by gcongr
        _ = ε ^ 2 := by field_simp
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

end CoreVars

private theorem isKfSmooth_add' {φ χ : AdelicGL2 (𝓞 K) K → ℂ} (hφ : IsKfSmooth K φ)
    (hχ : IsKfSmooth K χ) :
    IsKfSmooth K (φ + χ) := by
  rw [isKfSmooth_iff] at hφ hχ ⊢
  exact hφ.add hχ

private theorem isKfSmooth_smul' (c : ℂ) {φ : AdelicGL2 (𝓞 K) K → ℂ} (hφ : IsKfSmooth K φ) :
    IsKfSmooth K (c • φ) := by
  rw [isKfSmooth_iff] at hφ ⊢
  rw [FLT.SmoothVectors.isSmoothVector_iff_isOpen_stabilizer] at hφ ⊢
  refine Subgroup.isOpen_mono (fun u hu => ?_) hφ
  rw [MulAction.mem_stabilizer_iff] at hu ⊢
  refine FLT.SmoothVectors.RightTranslationFn.ext fun x => ?_
  have hx := congrArg (fun f => FLT.SmoothVectors.RightTranslationFn.toFun f x) hu
  simp only [Subgroup.smul_def, FLT.SmoothVectors.RightTranslationFn.toFun_smul] at hx
  change c * φ (x * (u : AdelicGL2 (𝓞 K) K)) = c * φ x
  change φ (x * (u : AdelicGL2 (𝓞 K) K)) = φ x at hx
  rw [hx]

private theorem isKfSmooth_fun_sub {φ χ : AdelicGL2 (𝓞 K) K → ℂ} (hφ : IsKfSmooth K φ)
    (hχ : IsKfSmooth K χ) :
    IsKfSmooth K (fun z => φ z - χ z) := by
  have h := isKfSmooth_add' hφ (isKfSmooth_smul' (-1 : ℂ) hχ)
  convert h using 1
  funext z
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul, sub_eq_add_neg]

private theorem isKfSmooth_of_mem_goodSpan (D : Set (AdelicGL2 (𝓞 K) K)) (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ)
    (ω : (AdeleRing (𝓞 K) K)ˣ → ℂ) (N : Ideal (𝓞 K)) (exc : Finset (HeightOneSpectrum (𝓞 K)))
    (a b : HeightOneSpectrum (𝓞 K) → ℂ) {f : AdelicGL2 (𝓞 K) K → ℂ} (hf : IsKfSmooth K f)
    {u : AdelicGL2 (𝓞 K) K → ℂ} (hu : u ∈ goodSpan K D ψ ω N exc a b f) : IsKfSmooth K u := by
  refine Submodule.span_induction (p := fun x _ => IsKfSmooth K x) ?_ ?_ ?_ ?_ hu
  · rintro x ⟨⟨h, rfl⟩, -⟩
    exact isKfSmooth_mul_right hf h
  · exact isKfSmooth_zero K
  · intro x y _ _ hx hy
    exact isKfSmooth_add' hx hy
  · intro c x _ hx
    exact isKfSmooth_smul' c hx

theorem exists_match_sequence
    (K : Type) [Field K] [NumberField K]
    (D : Set (AdelicGL2 (𝓞 K) K))
    (hcovN : ∀ a b : ℝ, 0 < a → ∃ N : Finset (AdeleRing (𝓞 K) K)ˣ, ∀ g : AdelicGL2 (𝓞 K) K,
      NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc a b →
        ∃ γ : GL (Fin 2) K, ∃ n ∈ N,
          globalPoints (𝓞 K) K γ * g ∈ (· * centralScalar (𝓞 K) K n) '' D)
    (Θ Θ' : HeckeEigensystem K ℂ)
    (hΘ : Θ.AgreesAwayFromFinite Θ')
    (R : SmoothCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ.toRawCentral)
    (hR : IsGenuineCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ.toRawCentral R)
    (R' : SmoothCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ'.toRawCentral)
    (hR' : IsGenuineCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ'.toRawCentral R')
    (s : ℝ)
    (hs : ∀ x : (AdeleRing (𝓞 K) K)ˣ,
      ‖((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K x ^ s)
    (α β : ℝ) (hα : 0 < α) (hαβ : α < β)
    (S : Set (AdelicGL2 (𝓞 K) K))
    (hSs : S ⊆ {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β})
    (hS : IsFundamentalDomain (globalPoints (𝓞 K) K).range S
      ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict
        {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β}))
    (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) (hψ : IsGlobalAddChar K ψ)
    (exc : Finset (HeightOneSpectrum (𝓞 K)))
    (hexcR : R.exceptionalSet ⊆ exc) (hexcR' : R'.exceptionalSet ⊆ exc)
    (hagree : ∀ v ∉ exc, Θ.toRawCentral.a v = Θ'.toRawCentral.a v ∧ Θ.toRawCentral.b v = Θ'.toRawCentral.b v)
    (hlevel : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc →
      ¬ v.asIdeal ∣ Θ.toRawCentral.level ∧ ¬ v.asIdeal ∣ Θ'.toRawCentral.level)
    (hadapted : ∀ b : AdeleRing (𝓞 K) K → ℂ,
      StandardOutside K exc b →
        ∃ B : AdeleRing (𝓞 K) K → ℂ,
          StandardOutside K exc B ∧
          ∀ (α : K) (t : (AdeleRing (𝓞 K) K)ˣ),
            (letI := adeleBorel (𝓞 K) K
              ∫ x, B x * ψ (algebraMap K (AdeleRing (𝓞 K) K) α * ((t : AdeleRing (𝓞 K) K) * x))
                ∂(adelicAddHaar (𝓞 K) K))
              = b (algebraMap K (AdeleRing (𝓞 K) K) α * (t : AdeleRing (𝓞 K) K)))
    (hnot : ¬ ∀ η : ℝ, 0 < η → ∃ u ∈ translateSpan K R.toFun,
      ‖peterssonIntegral K s S (fun z => R'.toFun z - u z) (fun z => R'.toFun z - u z)‖ < η) :
    ∃ w : ℕ → AdelicGL2 (𝓞 K) K → ℂ,
      (∀ n, IsMatchVector K D ψ
          (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
          Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b (w n)) ∧
      (∀ n, IsKfSmooth K (w n)) ∧
      (∀ n, ∃ u ∈ goodSpan K D ψ
            (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
            Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b R.toFun, w n = fun z => R'.toFun z - u z) ∧
      (∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ m n, n₀ ≤ m → n₀ ≤ n →
        ‖peterssonIntegral K s S (fun z => w m z - w n z) (fun z => w m z - w n z)‖ < η) ∧
      (∀ h : AdelicGL2 (𝓞 K) K, IsMatchVector K D ψ
          (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
          Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b (fun z => R.toFun (z * h)) →
        Tendsto (fun n => peterssonIntegral K s S (w n) (fun z => R.toFun (z * h))) atTop (𝓝 0)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖peterssonIntegral K s S (w n) (w n)‖ := by
  have _ := hΘ; have _ := hs; have _ := hαβ; have _ := hexcR; have _ := hagree; have _ := hadapted
  haveI : (adelicGLHaar (Fin 2) (𝓞 K) K).IsMulRightInvariant :=
    NumberField.AdelicHaar.isMulRightInvariant_adelicGLHaar K
  obtain ⟨hRΓ, hRZ, hRD⟩ := CompactSlabComparison.realization_laws R
  obtain ⟨hR'Γ, hR'Z, hR'D⟩ := CompactSlabComparison.realization_laws R'
  have hRc : Continuous R.toFun := hR
  have hR'c : Continuous R'.toFun := hR'
  have hcov : ∀ a b : ℝ, 0 < a → ∃ N : Finset (AdeleRing (𝓞 K) K)ˣ,
      CompactSlabComparison.IsCoveredBy D N (CompactSlabComparison.detSlab K a b) := by
    intro a b ha
    obtain ⟨N, hN⟩ := hcovN a b ha
    exact ⟨N, CompactSlabComparison.isCoveredBy_detSlab_of_forall hN⟩
  have hgenR : ∀ h : AdelicGL2 (𝓞 K) K,
      MemLp (fun z => R.toFun (z * h)) 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S) :=
    fun h => CompactSlabComparison.memLp_translate_of_cover hα hRc hRD hRΓ hRZ hS hSs hcov h
  have hR'S : MemLp R'.toFun 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S) := by
    have h := CompactSlabComparison.memLp_translate_of_cover hα hR'c hR'D hR'Γ hR'Z hS hSs hcov 1
    simpa only [mul_one] using h
  have hVmem : ∀ u ∈ goodSpan K D ψ (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
      Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b R.toFun,
      MemLp u 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S) :=
    fun u hu => CompactSlabComparison.memLp_of_mem_translateSpan hgenR (goodSpan_le_translateSpan _ _ _ _ _ _ _ _ _ hu)
  have hwt : AEStronglyMeasurable (fun w : AdelicGL2 (𝓞 K) K => CompactSlabComparison.detNorm w ^ (-s))
      ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S) :=
    (CompactSlabComparison.continuous_detNorm_rpow (-s)).aestronglyMeasurable
  have hpos : ∀ w : AdelicGL2 (𝓞 K) K, 0 ≤ CompactSlabComparison.detNorm w ^ (-s) :=
    fun w => Real.rpow_nonneg (CompactSlabComparison.detNorm_pos w).le _
  have hCw : ∀ᵐ w ∂((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S),
      ‖CompactSlabComparison.detNorm w ^ (-s)‖ ≤ max (α ^ (-s)) (β ^ (-s)) :=
    ae_restrict_of_ae_restrict_of_subset hSs
      ((ae_restrict_mem (CompactSlabComparison.measurableSet_detSlab α β)).mono fun w hw =>
        CompactSlabComparison.rpow_le_of_mem_detSlab hα (-s) hw)
  have hbridge : ∀ x y : AdelicGL2 (𝓞 K) K → ℂ, peterssonIntegral K s S x y =
      wpair ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S) (fun w => CompactSlabComparison.detNorm w ^ (-s)) x y :=
    fun x y => rfl
  obtain ⟨u, huV, hcauchy, horth⟩ := exists_minimizing_sequence hwt hCw hpos _ hVmem hR'S
  obtain ⟨η₀, hη₀⟩ := not_forall.mp hnot
  obtain ⟨hη₀pos, hη₀⟩ := Classical.not_imp.mp hη₀
  have hbelow : ∀ v ∈ translateSpan K R.toFun,
      η₀ ≤ ‖peterssonIntegral K s S (fun z => R'.toFun z - v z) (fun z => R'.toFun z - v z)‖ :=
    fun v hv => not_lt.mp fun hlt => hη₀ ⟨v, hv, hlt⟩
  have hR'mem := isMatchVector_of_realization D ψ hψ Θ' R' hR' exc hexcR' (fun v hv => (hlevel v hv).2)
  have hR'kf : IsKfSmooth K R'.toFun := R'.smoothCusp.2
  have hRkf : IsKfSmooth K R.toFun := R.smoothCusp.2
  refine ⟨fun n z => R'.toFun z - u n z, fun n => ?_, fun n => ?_, fun n => ⟨u n, huV n, rfl⟩, ?_, ?_, ?_⟩
  · exact isMatchVector_sub D ψ _ _ _ _ _ hR'mem (isMatchVector_of_mem_goodSpan D ψ _ _ _ _ _ _ (huV n))
  · exact isKfSmooth_fun_sub hR'kf (isKfSmooth_of_mem_goodSpan D ψ _ _ _ _ _ hRkf (huV n))
  · intro η hη
    obtain ⟨n₀, hn₀⟩ := hcauchy η hη
    refine ⟨n₀, fun m n hm hn => ?_⟩
    rw [hbridge, norm_wpair_self hpos]
    exact hn₀ m n hm hn
  · intro h hh
    have hgen : (fun z => R.toFun (z * h)) ∈ goodSpan K D ψ
        (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
        Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b R.toFun :=
      Submodule.subset_span ⟨⟨h, rfl⟩, hh⟩
    simpa only [hbridge] using horth _ hgen
  · exact ⟨η₀, hη₀pos, fun n => hbelow (u n) (goodSpan_le_translateSpan _ _ _ _ _ _ _ _ _ (huV n))⟩

private theorem lintegral_compact_le_of_mem_span
    (K : Type) [Field K] [NumberField K]
    (D : Set (AdelicGL2 (𝓞 K) K))
    (hcovN : ∀ a b : ℝ, 0 < a → ∃ N : Finset (AdeleRing (𝓞 K) K)ˣ, ∀ g : AdelicGL2 (𝓞 K) K,
      NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc a b →
        ∃ γ : GL (Fin 2) K, ∃ n ∈ N,
          globalPoints (𝓞 K) K γ * g ∈ (· * centralScalar (𝓞 K) K n) '' D)
    (Θ Θ' : HeckeEigensystem K ℂ)
    (hΘ : Θ.AgreesAwayFromFinite Θ')
    (R : SmoothCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ.toRawCentral)
    (hR : IsGenuineCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ.toRawCentral R)
    (R' : SmoothCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ'.toRawCentral)
    (hR' : IsGenuineCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ'.toRawCentral R')
    (s : ℝ)
    (hs : ∀ x : (AdeleRing (𝓞 K) K)ˣ,
      ‖((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K x ^ s)
    (α β : ℝ) (hα : 0 < α) (hαβ : α < β)
    (S : Set (AdelicGL2 (𝓞 K) K))
    (hSs : S ⊆ {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β})
    (hS : IsFundamentalDomain (globalPoints (𝓞 K) K).range S
      ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict
        {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β}))
    (C : Set (AdelicGL2 (𝓞 K) K)) (hC : IsCompact C) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ φ : AdelicGL2 (𝓞 K) K → ℂ,
      φ ∈ translateSpan K R.toFun ⊔ translateSpan K R'.toFun →
      ∫⁻ g in C, ‖φ g‖ₑ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K) ≤
        ENNReal.ofReal (c * ‖peterssonIntegral K s S φ φ‖) := by
  have _ := hs
  haveI : (adelicGLHaar (Fin 2) (𝓞 K) K).IsMulRightInvariant :=
    NumberField.AdelicHaar.isMulRightInvariant_adelicGLHaar K
  have hchar := SmoothCuspRealizationAt.centralChar_eq_of_agreesAwayFromFinite K D Θ Θ' hΘ R hR R' hR'
  obtain ⟨hRΓ, hRZ, hRD⟩ := realization_laws R
  obtain ⟨hR'Γ, hR'Z, hR'D⟩ := realization_laws R'
  have hRZ' : ∀ (n : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K),
      R.toFun (centralScalar (𝓞 K) K n * g) = centralValue R' n * R.toFun g := by
    intro n g
    rw [hRZ n g]
    simp only [centralValue, hchar]
  have hRc : Continuous R.toFun := hR
  have hR'c : Continuous R'.toFun := hR'
  have hcov : ∀ a b : ℝ, 0 < a → ∃ N : Finset (AdeleRing (𝓞 K) K)ˣ, IsCoveredBy D N (detSlab K a b) := by
    intro a b ha
    obtain ⟨N, hN⟩ := hcovN a b ha
    exact ⟨N, isCoveredBy_detSlab_of_forall hN⟩
  obtain ⟨M, hM⟩ :=
    exists_forall_setLIntegral_nnnorm_sq_le_mul_setLIntegral_of_isLsXiFunction_of_isCompact_of_isFundamentalDomain
      K R'.centralChar hC α β (hα.trans hαβ) hαβ S hS
  have hw0 : 0 ≤ max (α ^ s) (β ^ s) := le_max_of_le_left (Real.rpow_nonneg hα.le s)
  refine ⟨max M 0 * max (α ^ s) (β ^ s), mul_nonneg (le_max_right _ _) hw0, fun φ hφ => ?_⟩
  have hφΓ : ∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), φ (globalPoints (𝓞 K) K γ * g) = φ g :=
    fun γ => apply_mul_eq_of_mem_sup (globalPoints (𝓞 K) K γ) (hRΓ γ) (hR'Γ γ) hφ
  have hφZ : ∀ (n : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K),
      φ (centralScalar (𝓞 K) K n * g) = centralValue R' n * φ g :=
    fun n => apply_mul_of_mem_sup (centralScalar (𝓞 K) K n) (centralValue R' n) (hRZ' n) (hR'Z n) hφ
  have hlsxi : IsLsXiFunction (𝓞 K) K ⊤ R'.centralChar φ := ⟨hφΓ, fun z g => hφZ z g⟩
  have hφc : Continuous φ := continuous_of_mem_sup hRc hR'c hφ
  have hφS : MemLp φ 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S) :=
    memLp_of_mem_sup (fun h => memLp_translate_of_cover hα hRc hRD hRΓ hRZ' hS hSs hcov h)
      (fun h => memLp_translate_of_cover hα hR'c hR'D hR'Γ hR'Z hS hSs hcov h) hφ
  calc ∫⁻ g in C, ‖φ g‖ₑ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K)
      ≤ ENNReal.ofReal M * ∫⁻ g in S, ‖φ g‖ₑ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K) := hM φ hlsxi hφc
    _ ≤ ENNReal.ofReal (max M 0) *
          (ENNReal.ofReal (max (α ^ s) (β ^ s)) * ENNReal.ofReal ‖peterssonIntegral K s S φ φ‖) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) (lintegral_enorm_sq_le_of_memLp hα hSs s hφS)
    _ = ENNReal.ofReal (max M 0 * max (α ^ s) (β ^ s) * ‖peterssonIntegral K s S φ φ‖) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (le_max_right _ _) hw0), ENNReal.ofReal_mul (le_max_right _ _),
          mul_assoc]

namespace CompactSlabComparison

private theorem rightConv_globalPoints_mul {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hΓ : ∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), φ (globalPoints (𝓞 K) K γ * g) = φ g)
    (f : AdelicGL2 (𝓞 K) K → ℂ) (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K) :
    rightConv K φ f (globalPoints (𝓞 K) K γ * g) = rightConv K φ f g := by
  rw [rightConv_apply, rightConv_apply]
  simp only [mul_assoc, hΓ]

private theorem eLpNorm_toReal_le_of_memLp {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ} (hα : 0 < α)
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {f : AdelicGL2 (𝓞 K) K → ℂ} (hf : MemLp f 2 ((haarGL K).restrict S)) :
    (eLpNorm f 2 ((haarGL K).restrict S)).toReal
      ≤ (max (α ^ s) (β ^ s) * ‖peterssonIntegral K s S f f‖) ^ (1 / 2 : ℝ) := by
  have hM0 : 0 ≤ max (α ^ s) (β ^ s) := le_max_of_le_left (Real.rpow_nonneg hα.le s)
  have hprod0 : 0 ≤ max (α ^ s) (β ^ s) * ‖peterssonIntegral K s S f f‖ := mul_nonneg hM0 (norm_nonneg _)
  have hnat : ∀ w, ‖f w‖ₑ ^ (2 : ℝ) = ‖f w‖ₑ ^ 2 := fun w => by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  have hlin : ∫⁻ w in S, ‖f w‖ₑ ^ (2 : ℝ) ∂(haarGL K)
      ≤ ENNReal.ofReal (max (α ^ s) (β ^ s) * ‖peterssonIntegral K s S f f‖) := by
    simp_rw [hnat]
    rw [ENNReal.ofReal_mul hM0]
    exact lintegral_enorm_sq_le_of_memLp hα hSs s hf
  have hsn : eLpNorm f 2 ((haarGL K).restrict S)
      = (∫⁻ w in S, ‖f w‖ₑ ^ (2 : ℝ) ∂(haarGL K)) ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
  rw [hsn]
  refine ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hprod0 _) ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg hprod0 (by norm_num)]
  exact ENNReal.rpow_le_rpow hlin (by norm_num)

end CompactSlabComparison

theorem exists_forall_norm_rightConv_le_of_mem_span_of_isCuspidalFn
    (K : Type) [Field K] [NumberField K]
    (D : Set (AdelicGL2 (𝓞 K) K))
    (hcovN : ∀ a b : ℝ, 0 < a → ∃ N : Finset (AdeleRing (𝓞 K) K)ˣ, ∀ g : AdelicGL2 (𝓞 K) K,
      NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc a b →
        ∃ γ : GL (Fin 2) K, ∃ n ∈ N,
          globalPoints (𝓞 K) K γ * g ∈ (· * centralScalar (𝓞 K) K n) '' D)
    (Θ Θ' : HeckeEigensystem K ℂ)
    (hΘ : Θ.AgreesAwayFromFinite Θ')
    (R : SmoothCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ.toRawCentral)
    (hR : IsGenuineCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ.toRawCentral R)
    (R' : SmoothCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ'.toRawCentral)
    (hR' : IsGenuineCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ'.toRawCentral R')
    (s : ℝ)
    (hs : ∀ x : (AdeleRing (𝓞 K) K)ˣ,
      ‖((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K x ^ s)
    (α β : ℝ) (hα : 0 < α) (hαβ : α < β)
    (S : Set (AdelicGL2 (𝓞 K) K))
    (hSs : S ⊆ {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β})
    (hS : IsFundamentalDomain (globalPoints (𝓞 K) K).range S
      ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict
        {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β}))
    (f : AdelicGL2 (𝓞 K) K → ℂ) (hf : IsFactorizableTestFn K f) (a b : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ φ : AdelicGL2 (𝓞 K) K → ℂ,
      φ ∈ translateSpan K R.toFun ⊔ translateSpan K R'.toFun →
      IsCuspidalFn ((adelicAddHaar (𝓞 K) K)[|adelicBox K]) unipotentGL2 φ →
      ∀ g : AdelicGL2 (𝓞 K) K,
        NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc a b →
          ‖rightConv K φ f g‖ ≤ c * ‖peterssonIntegral K s S φ φ‖ ^ (1 / 2 : ℝ) := by
  have _ := hs
  haveI : (adelicGLHaar (Fin 2) (𝓞 K) K).IsMulRightInvariant :=
    NumberField.AdelicHaar.isMulRightInvariant_adelicGLHaar K
  have hchar := SmoothCuspRealizationAt.centralChar_eq_of_agreesAwayFromFinite K D Θ Θ' hΘ R hR R' hR'
  obtain ⟨hRΓ, hRZ, hRD⟩ := realization_laws R
  obtain ⟨hR'Γ, hR'Z, hR'D⟩ := realization_laws R'
  have hRZ' : ∀ (n : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K),
      R.toFun (centralScalar (𝓞 K) K n * g) = centralValue R' n * R.toFun g := by
    intro n g
    rw [hRZ n g]
    simp only [centralValue, hchar]
  have hRc : Continuous R.toFun := hR
  have hR'c : Continuous R'.toFun := hR'
  have hcov : ∀ a b : ℝ, 0 < a → ∃ N : Finset (AdeleRing (𝓞 K) K)ˣ, IsCoveredBy D N (detSlab K a b) := by
    intro a b ha
    obtain ⟨N, hN⟩ := hcovN a b ha
    exact ⟨N, isCoveredBy_detSlab_of_forall hN⟩
  obtain ⟨T, c₀, hc₀, u, hwin⟩ := SiegelCovering.exists_finset_coversModCentre_iUnion_mul_centreCutSiegelSet K
  obtain ⟨T', hT'⟩ := exists_finset_slab_covering_of_coversModCentre K c₀ u 1 2 T one_lt_two
    (hwin 1 2 two_pos one_le_two) a b ha
  obtain ⟨C, hC⟩ :=
    exists_forall_norm_rightConv_le_mul_eLpNorm_of_isLsXiFunction_of_isCuspidalFn_of_isFundamentalDomain
      K R'.centralChar f hf c₀ u 1 2 T' hc₀ one_pos α β (hα.trans hαβ) hαβ S hS
  have hM0 : 0 ≤ max (α ^ s) (β ^ s) := le_max_of_le_left (Real.rpow_nonneg hα.le s)
  refine ⟨max C 0 * max (α ^ s) (β ^ s) ^ (1 / 2 : ℝ),
    mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hM0 _), fun φ hφ hcusp g hg => ?_⟩
  have hφΓ : ∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), φ (globalPoints (𝓞 K) K γ * g) = φ g :=
    fun γ => apply_mul_eq_of_mem_sup (globalPoints (𝓞 K) K γ) (hRΓ γ) (hR'Γ γ) hφ
  have hφZ : ∀ (n : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K),
      φ (centralScalar (𝓞 K) K n * g) = centralValue R' n * φ g :=
    fun n => apply_mul_of_mem_sup (centralScalar (𝓞 K) K n) (centralValue R' n) (hRZ' n) (hR'Z n) hφ
  have hlsxi : IsLsXiFunction (𝓞 K) K ⊤ R'.centralChar φ := ⟨hφΓ, fun z g => hφZ z g⟩
  have hφc : Continuous φ := continuous_of_mem_sup hRc hR'c hφ
  have hφS : MemLp φ 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S) :=
    memLp_of_mem_sup (fun h => memLp_translate_of_cover hα hRc hRD hRΓ hRZ' hS hSs hcov h)
      (fun h => memLp_translate_of_cover hα hR'c hR'D hR'Γ hR'Z hS hSs hcov h) hφ
  obtain ⟨γ, hγ⟩ := hT' g hg
  have h1 := hC φ hlsxi hcusp hφc hφS (globalPoints (𝓞 K) K γ * g) hγ
  rw [CompactSlabComparison.rightConv_globalPoints_mul hφΓ f γ g] at h1
  have h2 := eLpNorm_toReal_le_of_memLp hα hSs s hφS
  calc ‖rightConv K φ f g‖
      ≤ C * (eLpNorm φ 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S)).toReal := h1
    _ ≤ max C 0 * (max (α ^ s) (β ^ s) * ‖peterssonIntegral K s S φ φ‖) ^ (1 / 2 : ℝ) :=
        mul_le_mul (le_max_left _ _) h2 ENNReal.toReal_nonneg (le_max_right _ _)
    _ = max C 0 * max (α ^ s) (β ^ s) ^ (1 / 2 : ℝ) * ‖peterssonIntegral K s S φ φ‖ ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow hM0 (norm_nonneg _)]
        ring

private theorem integrable_joint (D : Set (AdelicGL2 (𝓞 K) K)) {ψ : AddChar (AdeleRing (𝓞 K) K) ℂ}
    (hψ : IsGlobalAddChar K ψ) {φ F : AdelicGL2 (𝓞 K) K → ℂ} (hφ : Continuous φ) (hFc : Continuous F)
    (hFs : HasCompactSupport F) (α : K) (h : AdelicGL2 (𝓞 K) K) :
    Integrable (fun p : AdeleRing (𝓞 K) K × AdelicGL2 (𝓞 K) K =>
        F p.2 * (φ (unipotentGL2 p.1 * (h * p.2)) * ψ (-(algebraMap K (AdeleRing (𝓞 K) K) α * p.1))))
      ((pinsOf K D).ν.prod (adelicGLHaar (Fin 2) (𝓞 K) K)) := by
  haveI := sigmaFinite_adelicGLHaar K
  haveI := isProbabilityMeasure_pins_ν K D
  haveI : IsProbabilityMeasure (pinsOf K D).ν := isProbabilityMeasure_cond_adelicBox K
  have hνbox : ∀ᵐ x ∂(pinsOf K D).ν, x ∈ adelicBox K := ProbabilityTheory.ae_cond_mem (measurableSet_adelicBox K)
  have hu : Continuous (fun x : AdeleRing (𝓞 K) K => unipotentGL2 x) := continuous_unipotentGL2
  obtain ⟨C₀, hC₀, hbox⟩ := exists_isCompact_adelicBox_subset K
  have hKc : IsCompact ((fun p : AdeleRing (𝓞 K) K × AdelicGL2 (𝓞 K) K => unipotentGL2 p.1 * (h * p.2)) ''
      (C₀ ×ˢ tsupport F)) :=
    (hC₀.prod hFs).image ((hu.comp continuous_fst).mul (continuous_const.mul continuous_snd))
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hφ.continuousOn
  have hFint : Integrable F (adelicGLHaar (Fin 2) (𝓞 K) K) := hFc.integrable_of_hasCompactSupport hFs
  have hmeas : AEStronglyMeasurable (fun p : AdeleRing (𝓞 K) K × AdelicGL2 (𝓞 K) K =>
      F p.2 * (φ (unipotentGL2 p.1 * (h * p.2)) * ψ (-(algebraMap K (AdeleRing (𝓞 K) K) α * p.1))))
      ((pinsOf K D).ν.prod (adelicGLHaar (Fin 2) (𝓞 K) K)) := by
    refine Continuous.aestronglyMeasurable ?_
    exact (hFc.comp continuous_snd).mul
      ((hφ.comp ((hu.comp continuous_fst).mul (continuous_const.mul continuous_snd))).mul
        (hψ.continuous.comp (continuous_const.mul continuous_fst).neg))
  have hae : ∀ᵐ p : AdeleRing (𝓞 K) K × AdelicGL2 (𝓞 K) K ∂((pinsOf K D).ν.prod (adelicGLHaar (Fin 2) (𝓞 K) K)),
      p.1 ∈ adelicBox K :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hνbox
  refine ((hFint.norm.comp_snd (pinsOf K D).ν).mul_const M).mono' hmeas (hae.mono fun p hp => ?_)
  rw [norm_mul, norm_mul, norm_apply_eq_one_of_isGlobalAddChar K hψ, mul_one]
  by_cases hy : p.2 ∈ tsupport F
  · exact mul_le_mul_of_nonneg_left (hM _ ⟨p, ⟨hbox hp, hy⟩, rfl⟩) (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hy]

private theorem whittakerCoefficient_rightConv (D : Set (AdelicGL2 (𝓞 K) K)) {ψ : AddChar (AdeleRing (𝓞 K) K) ℂ}
    (hψ : IsGlobalAddChar K ψ) {φ F : AdelicGL2 (𝓞 K) K → ℂ} (hφ : Continuous φ) (hFc : Continuous F)
    (hFs : HasCompactSupport F) (α : K) (g : AdelicGL2 (𝓞 K) K) :
    whittakerCoefficient K (pinsOf K D) ψ (rightConv K φ F) α g
      = ∫ y, F y * whittakerCoefficient K (pinsOf K D) ψ φ α (g * y) ∂(adelicGLHaar (Fin 2) (𝓞 K) K) := by
  haveI := sigmaFinite_adelicGLHaar K
  haveI := isProbabilityMeasure_pins_ν K D
  have hW : whittakerCoefficient K (pinsOf K D) ψ (rightConv K φ F) α g
      = ∫ x, (∫ y, F y * (φ (unipotentGL2 x * (g * y)) * ψ (-(algebraMap K (AdeleRing (𝓞 K) K) α * x)))
          ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) ∂(pinsOf K D).ν := by
    unfold whittakerCoefficient
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [rightConv_apply, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    beta_reduce
    simp only [mul_assoc]
    ring
  rw [hW, integral_integral_swap (integrable_joint D hψ hφ hFc hFs α g)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [integral_const_mul]
  rfl

private theorem integrable_kernel_mul_whittakerCoefficient (D : Set (AdelicGL2 (𝓞 K) K))
    {ψ : AddChar (AdeleRing (𝓞 K) K) ℂ} (hψ : IsGlobalAddChar K ψ) {φ F : AdelicGL2 (𝓞 K) K → ℂ} (hφ : Continuous φ)
    (hFc : Continuous F) (hFs : HasCompactSupport F) (α : K) (h : AdelicGL2 (𝓞 K) K) :
    Integrable (fun y => F y * whittakerCoefficient K (pinsOf K D) ψ φ α (h * y)) (adelicGLHaar (Fin 2) (𝓞 K) K) := by
  haveI := sigmaFinite_adelicGLHaar K
  haveI := isProbabilityMeasure_pins_ν K D
  refine (integrable_joint D hψ hφ hFc hFs α h).integral_prod_right.congr
    (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [integral_const_mul]
  rfl

private theorem isMatchVector_rightConv_member (D : Set (AdelicGL2 (𝓞 K) K)) (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ)
    (hψ : IsGlobalAddChar K ψ) (ω : (AdeleRing (𝓞 K) K)ˣ → ℂ) (N : Ideal (𝓞 K))
    (exc : Finset (HeightOneSpectrum (𝓞 K))) (a b : HeightOneSpectrum (𝓞 K) → ℂ)
    {U : Subgroup (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K))}
    {F φ : AdelicGL2 (𝓞 K) K → ℂ} (hF : IsSmoothingKernel K N U F) (hφ : IsMatchVector K D ψ ω N exc a b φ) :
    IsMatchVector K D ψ ω N exc a b (rightConv K φ F) := by
  have hfact : IsFactorizableTestFn K F := isFactorizableTestFn_of_isSmoothingKernel K hF
  obtain ⟨hFc, hFs⟩ := continuous_and_hasCompactSupport_of_isFactorizableTestFn K F hfact
  obtain ⟨hcont, -⟩ := continuous_rightConv_and_contDiff_of_isFactorizableTestFn K φ hφ.continuous F hfact
  have hT1 : ∀ y : AdelicGL2 (𝓞 K) K, F y ≠ 0 → IsMatchVector K D ψ ω N exc a b (fun z => φ (z * y)) :=
    fun y hy =>
      isMatchVector_mul_right_of_glFin_mem D ψ ω N exc a b hφ y (hF.2.2.1 (glFin_mem_of_ne_zero K hF hy))
  have hQ5 : ∀ (α : K) (g : AdelicGL2 (𝓞 K) K), whittakerCoefficient K (pinsOf K D) ψ (rightConv K φ F) α g
      = ∫ y, F y * whittakerCoefficient K (pinsOf K D) ψ φ α (g * y) ∂(adelicGLHaar (Fin 2) (𝓞 K) K) :=
    whittakerCoefficient_rightConv D hψ hφ.continuous hFc hFs
  have hmarg : ∀ (α : K) (h : AdelicGL2 (𝓞 K) K),
      Integrable (fun y => F y * whittakerCoefficient K (pinsOf K D) ψ φ α (h * y)) (adelicGLHaar (Fin 2) (𝓞 K) K) :=
    integrable_kernel_mul_whittakerCoefficient D hψ hφ.continuous hFc hFs
  refine ⟨?_, hcont, ?_, ?_, fun α g => whittakerCoefficientIntegrable_of_continuous D hψ hcont α g, ?_, ?_, ?_⟩
  · intro γ g
    simp only [rightConv_apply, mul_assoc, hφ.left_invariant]
  · intro v hv k hk g
    simp only [rightConv_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    beta_reduce
    by_cases hy : F y = 0
    · simp [hy]
    · have hfield := (hT1 y hy).off_exc_invariant v hv k hk g
      beta_reduce at hfield
      rw [hfield]
  · intro x g
    simp only [rightConv_apply]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    beta_reduce
    by_cases hy : F y = 0
    · simp [hy]
    · have hfield := (hT1 y hy).central x g
      beta_reduce at hfield
      rw [hfield]
      ring
  · intro g
    rw [← whittakerCoefficient_zero_eq_constantTerm K (pinsOf K D) ψ, hQ5]
    have hzero : ∀ y : AdelicGL2 (𝓞 K) K, F y * whittakerCoefficient K (pinsOf K D) ψ φ 0 (g * y) = 0 := by
      intro y
      by_cases hy : F y = 0
      · simp [hy]
      · have hcusp := (hT1 y hy).cusp g
        rw [← whittakerCoefficient_zero_eq_constantTerm K (pinsOf K D) ψ, whittakerCoefficient_mul_right] at hcusp
        simp [hcusp]
    simp only [hzero, integral_zero]
  · intro v hv g
    haveI := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
    letI : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
    simp only [hQ5, finsum_eq_sum_of_fintype]
    rw [← integral_finsetSum _ (fun c _ => hmarg 1 _),
      ← integral_add (integrable_finsetSum _ (fun c _ => hmarg 1 _)) (hmarg 1 _), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    beta_reduce
    by_cases hy : F y = 0
    · simp [hy]
    · have hfield := (hT1 y hy).hecke v hv g
      simp only [finsum_eq_sum_of_fintype, whittakerCoefficient_mul_right] at hfield
      rw [← Finset.mul_sum, ← mul_add, hfield]
      ring
  · intro v hv ϖ hϖ0 hgen g
    simp only [hQ5]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    beta_reduce
    by_cases hy : F y = 0
    · simp [hy]
    · have hfield := (hT1 y hy).central_hecke v hv ϖ hϖ0 hgen g
      simp only [whittakerCoefficient_mul_right] at hfield
      rw [hfield]
      ring

theorem isMatchVector_rightConv (D : Set (AdelicGL2 (𝓞 K) K)) (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ)
    (hψ : IsGlobalAddChar K ψ) (ω : (AdeleRing (𝓞 K) K)ˣ → ℂ) (N : Ideal (𝓞 K))
    (exc : Finset (HeightOneSpectrum (𝓞 K))) (a b : HeightOneSpectrum (𝓞 K) → ℂ)
    {U : Subgroup (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K))} {F φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hF : IsSmoothingKernel K N U F) (hφ : IsMatchVector K D ψ ω N exc a b φ) (hφsm : IsKfSmooth K φ) :
    IsMatchVector K D ψ ω N exc a b (rightConv K φ F) ∧
      (∀ g : AdelicGL2 (𝓞 K) K, ∀ u ∈ U, rightConv K φ F (g * finEmbed (𝓞 K) K u) = rightConv K φ F g) ∧
      IsKfSmooth K (rightConv K φ F) ∧ IsArchRegular K (rightConv K φ F) := by
  have _ := hφsm
  have hfact : IsFactorizableTestFn K F := isFactorizableTestFn_of_isSmoothingKernel K hF
  obtain ⟨-, hreg⟩ := continuous_rightConv_and_contDiff_of_isFactorizableTestFn K φ hφ.continuous F hfact
  have hinv : ∀ g : AdelicGL2 (𝓞 K) K, ∀ u ∈ U,
      rightConv K φ F (g * finEmbed (𝓞 K) K u) = rightConv K φ F g := by
    intro g u hu
    rw [rightConv_apply_mul_eq_rightConv_comp_inv_mul_apply]
    congr 1
    funext y
    exact smoothingKernel_finEmbed_inv_mul K hF hu y
  exact ⟨isMatchVector_rightConv_member D ψ hψ ω N exc a b hF hφ, hinv,
    isKfSmooth_of_finEmbed_invariant K U hF.1 hinv, hreg⟩

variable (K)

namespace CompactSlabComparison

theorem exists_detSlab_of_isCompact {C : Set (AdelicGL2 (𝓞 K) K)} (hC : IsCompact C) :
    ∃ a b : ℝ, 0 < a ∧ C ⊆ detSlab K a b := by
  rcases C.eq_empty_or_nonempty with hCe | hCne
  · exact ⟨1, 1, one_pos, by simp [hCe]⟩
  obtain ⟨g₀, -, hg₀⟩ := hC.exists_isMinOn hCne (continuous_detNorm (K := K)).continuousOn
  obtain ⟨g₁, -, hg₁⟩ := hC.exists_isMaxOn hCne (continuous_detNorm (K := K)).continuousOn
  exact ⟨detNorm g₀, detNorm g₁, detNorm_pos g₀, fun g hg => ⟨hg₀ hg, hg₁ hg⟩⟩

private theorem exists_slab_limit {v : ℕ → AdelicGL2 (𝓞 K) K → ℂ} (hvc : ∀ n, Continuous (v n))
    (hcau : ∀ a b : ℝ, 0 < a → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ m → n₀ ≤ n →
      ∀ g ∈ detSlab K a b, ‖v m g - v n g‖ ≤ η) :
    ∃ δ : AdelicGL2 (𝓞 K) K → ℂ, Continuous δ ∧ (∀ g, Tendsto (fun n => v n g) atTop (𝓝 (δ g))) ∧
      ∀ a b : ℝ, 0 < a → TendstoUniformlyOn v δ atTop (detSlab K a b) := by
  have hpt : ∀ g : AdelicGL2 (𝓞 K) K, ∃ l : ℂ, Tendsto (fun n => v n g) atTop (𝓝 l) := by
    intro g
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨n₀, hn₀⟩ := hcau (detNorm g) (detNorm g) (detNorm_pos g) (ε / 2) (half_pos hε)
    refine ⟨n₀, fun m hm n hn => ?_⟩
    have hg : g ∈ detSlab K (detNorm g) (detNorm g) := ⟨le_rfl, le_rfl⟩
    calc dist (v m g) (v n g) = ‖v m g - v n g‖ := dist_eq_norm _ _
      _ ≤ ε / 2 := hn₀ m n hm hn g hg
      _ < ε := half_lt_self hε
  choose δ hδ using hpt
  have hunif : ∀ a b : ℝ, 0 < a → TendstoUniformlyOn v δ atTop (detSlab K a b) := by
    intro a b ha
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    obtain ⟨n₀, hn₀⟩ := hcau a b ha (ε / 2) (half_pos hε)
    refine Filter.eventually_atTop.2 ⟨n₀, fun n hn g hg => ?_⟩
    have hlim : Tendsto (fun m => dist (v m g) (v n g)) atTop (𝓝 (dist (δ g) (v n g))) :=
      (hδ g).dist tendsto_const_nhds
    have hle : dist (δ g) (v n g) ≤ ε / 2 := by
      refine le_of_tendsto hlim (Filter.eventually_atTop.2 ⟨n₀, fun m hm => ?_⟩)
      rw [dist_eq_norm]
      exact hn₀ m n hm hn g hg
    exact lt_of_le_of_lt hle (half_lt_self hε)
  refine ⟨δ, ?_, hδ, hunif⟩
  refine continuous_iff_continuousAt.2 fun g => ?_
  have hd := detNorm_pos g
  have hcont : ContinuousOn δ (detSlab K (detNorm g / 2) (2 * detNorm g)) :=
    (hunif _ _ (half_pos hd)).continuousOn (Filter.Eventually.of_forall fun n => (hvc n).continuousOn).frequently
  refine hcont.continuousAt ?_
  have hopen : IsOpen {h : AdelicGL2 (𝓞 K) K | detNorm h ∈ Set.Ioo (detNorm g / 2) (2 * detNorm g)} :=
    isOpen_Ioo.preimage (continuous_detNorm (K := K))
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨half_lt_self hd, by linarith⟩) fun h hh => ⟨hh.1.le, hh.2.le⟩

end CompactSlabComparison

private theorem isArchTestFactor_const_smul {fa : GL (Fin 2) (InfiniteAdeleRing K) → ℂ} (hfa : IsArchTestFactor K fa)
    (c : ℂ) : IsArchTestFactor K (c • fa) := by
  obtain ⟨⟨Φ, hΦ, hfaeq⟩, hcs⟩ := hfa
  unfold IsArchTestFactor
  refine ⟨⟨c • Φ, hΦ.const_smul c, fun g => ?_⟩, hcs.mono (Function.support_const_smul_subset c fa)⟩
  simp only [Pi.smul_apply, hfaeq g]

theorem isSmoothingKernel_of_levelOne_invariant {N : Ideal (𝓞 K)} (hN : N ≠ ⊥) {f : AdelicGL2 (𝓞 K) K → ℂ}
    (hfact : IsFactorizableTestFn K f)
    (hlinv : ∀ k ∈ levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K, ∀ x, f (k * x) = f x)
    (hsupp : ∀ x, f x ≠ 0 → ∃ a k : AdelicGL2 (𝓞 K) K,
      glFin (𝓞 K) K a = 1 ∧ k ∈ levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K ∧ x = a * k)
    (hne : ∃ x, f x ≠ 0) : IsSmoothingKernel K N (finiteLevelOne (𝓞 K) K N) f := by
  obtain ⟨fa, ff, hfa, -, hf⟩ := hfact
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨a₀, k₀, ha₀, hk₀, rfl⟩ := hsupp x₀ hx₀
  have hk₀arch : glArch (𝓞 K) K k₀ = 1 := (mem_finiteAdelicGL2Subgroup_iff K k₀).mp hk₀.2
  have hfa0 : fa (glArch (𝓞 K) K a₀) ≠ 0 := by
    intro h0
    apply hx₀
    rw [hf, map_mul, hk₀arch, mul_one, h0, zero_mul]
  have hffU : ∀ u ∈ finiteLevelOne (𝓞 K) K N, ff u = ff 1 := by
    intro u hu
    have hk : finEmbed (𝓞 K) K u ∈ levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K :=
      ⟨(finEmbed_mem_levelOne_iff (𝓞 K) K u).mpr hu,
        (mem_finiteAdelicGL2Subgroup_iff K _).mpr (glArch_finEmbed (𝓞 K) K u)⟩
    have hlin := hlinv _ hk a₀
    rw [hf, hf, map_mul, map_mul, glArch_finEmbed, glFin_finEmbed, one_mul, ha₀, mul_one] at hlin
    exact mul_left_cancel₀ hfa0 hlin
  have hff0 : ∀ u, u ∉ finiteLevelOne (𝓞 K) K N → ff u = 0 := by
    intro u hu
    by_contra hne0
    have hfx : f (a₀ * finEmbed (𝓞 K) K u) ≠ 0 := by
      rw [hf, map_mul, map_mul, glArch_finEmbed, glFin_finEmbed, mul_one, ha₀, one_mul]
      exact mul_ne_zero hfa0 hne0
    obtain ⟨a, k, ha, hk, hx⟩ := hsupp _ hfx
    have hglFin : glFin (𝓞 K) K k = u := by
      have h1 := congrArg (glFin (𝓞 K) K) hx
      rw [map_mul, map_mul, glFin_finEmbed, ha₀, one_mul, ha, one_mul] at h1
      exact h1.symm
    exact hu (hglFin ▸ mem_levelOne_iff.mp hk.1)
  unfold IsSmoothingKernel
  refine ⟨isOpen_finiteLevelOne (R := 𝓞 K) (K := K) (N := N) hN,
    isCompact_finiteLevelOne (R := 𝓞 K) (K := K) (N := N), le_rfl, ff 1 • fa, isArchTestFactor_const_smul K hfa (ff 1),
    fun y => ?_⟩
  rw [hf]
  by_cases hy : glFin (𝓞 K) K y ∈ finiteLevelOne (𝓞 K) K N
  · rw [hffU _ hy, ite_eq_left hy]
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    ring
  · rw [hff0 _ hy, ite_eq_right hy, mul_zero, mul_zero]

variable {K}

private theorem tendsto_whittakerCoefficient (D : Set (AdelicGL2 (𝓞 K) K)) {ψ : AddChar (AdeleRing (𝓞 K) K) ℂ}
    (hψ : IsGlobalAddChar K ψ) {v : ℕ → AdelicGL2 (𝓞 K) K → ℂ} {δ : AdelicGL2 (𝓞 K) K → ℂ}
    (hvc : ∀ n, Continuous (v n)) (hlim : ∀ g, Tendsto (fun n => v n g) atTop (𝓝 (δ g)))
    (hbdd : ∀ C : Set (AdelicGL2 (𝓞 K) K), IsCompact C → ∃ M : ℝ, ∀ n, ∀ g ∈ C, ‖v n g‖ ≤ M) (α : K)
    (g : AdelicGL2 (𝓞 K) K) :
    Tendsto (fun n => whittakerCoefficient K (pinsOf K D) ψ (v n) α g) atTop
      (𝓝 (whittakerCoefficient K (pinsOf K D) ψ δ α g)) := by
  unfold whittakerCoefficient
  haveI : IsProbabilityMeasure (pinsOf K D).ν := isProbabilityMeasure_cond_adelicBox K
  have hu : Continuous (fun x : AdeleRing (𝓞 K) K => unipotentGL2 x) := continuous_unipotentGL2
  obtain ⟨C₀, hC₀, hbox⟩ := exists_isCompact_adelicBox_subset K
  obtain ⟨M, hM⟩ := hbdd ((fun x : AdeleRing (𝓞 K) K => unipotentGL2 x * g) '' C₀)
    (hC₀.image (hu.mul continuous_const))
  have hae : ∀ᵐ x ∂(pinsOf K D).ν, x ∈ adelicBox K := ProbabilityTheory.ae_cond_mem (measurableSet_adelicBox K)
  refine tendsto_integral_of_dominated_convergence (fun _ => M) (fun n => ?_) (integrable_const M) (fun n => ?_) ?_
  · exact (((hvc n).comp (hu.mul continuous_const)).mul
      (hψ.continuous.comp (continuous_const.mul continuous_id).neg)).aestronglyMeasurable
  · refine hae.mono fun x hx => ?_
    rw [norm_mul, norm_apply_eq_one_of_isGlobalAddChar K hψ, mul_one]
    exact hM n _ ⟨x, hbox hx, rfl⟩
  · exact Filter.Eventually.of_forall fun x => (hlim _).mul tendsto_const_nhds

private theorem isMatchVector_of_tendsto (D : Set (AdelicGL2 (𝓞 K) K)) {ψ : AddChar (AdeleRing (𝓞 K) K) ℂ}
    (hψ : IsGlobalAddChar K ψ) (ω : (AdeleRing (𝓞 K) K)ˣ → ℂ) (N : Ideal (𝓞 K))
    (exc : Finset (HeightOneSpectrum (𝓞 K))) (a b : HeightOneSpectrum (𝓞 K) → ℂ) {v : ℕ → AdelicGL2 (𝓞 K) K → ℂ}
    {δ : AdelicGL2 (𝓞 K) K → ℂ} (hv : ∀ n, IsMatchVector K D ψ ω N exc a b (v n)) (hδc : Continuous δ)
    (hlim : ∀ g, Tendsto (fun n => v n g) atTop (𝓝 (δ g)))
    (hbdd : ∀ C : Set (AdelicGL2 (𝓞 K) K), IsCompact C → ∃ M : ℝ, ∀ n, ∀ g ∈ C, ‖v n g‖ ≤ M) :
    IsMatchVector K D ψ ω N exc a b δ := by
  have hW := tendsto_whittakerCoefficient D hψ (fun n => (hv n).continuous) hlim hbdd
  refine ⟨?_, hδc, ?_, ?_, fun α g => whittakerCoefficientIntegrable_of_continuous D hψ hδc α g, ?_, ?_, ?_⟩
  · intro γ g
    have h : ∀ n, v n (globalPoints (𝓞 K) K γ * g) = v n g := fun n => (hv n).left_invariant γ g
    refine tendsto_nhds_unique (hlim _) ?_
    simp only [h]
    exact hlim g
  · intro w hw k hk g
    have h : ∀ n, v n (g * finEmbed (𝓞 K) K (localEmbed (𝓞 K) K w k)) = v n g := fun n =>
      (hv n).off_exc_invariant w hw k hk g
    refine tendsto_nhds_unique (hlim _) ?_
    simp only [h]
    exact hlim g
  · intro x g
    have h : ∀ n, v n (centralScalar (𝓞 K) K x * g) = ω x * v n g := fun n => (hv n).central x g
    refine tendsto_nhds_unique (hlim _) ?_
    simp only [h]
    exact tendsto_const_nhds.mul (hlim g)
  · intro g
    rw [← whittakerCoefficient_zero_eq_constantTerm K (pinsOf K D) ψ]
    have h : ∀ n, whittakerCoefficient K (pinsOf K D) ψ (v n) 0 g = 0 := fun n => by
      rw [whittakerCoefficient_zero_eq_constantTerm]
      exact (hv n).cusp g
    refine tendsto_nhds_unique (hW 0 g) ?_
    simp only [h]
    exact tendsto_const_nhds
  · intro w hw g
    haveI := w.asIdeal.finiteQuotientOfFreeOfNeBot w.ne_bot
    letI : Fintype (𝓞 K ⧸ w.asIdeal) := Fintype.ofFinite _
    have h := fun n => (hv n).hecke w hw g
    simp only [finsum_eq_sum_of_fintype] at h ⊢
    refine tendsto_nhds_unique ((tendsto_finsetSum _ fun c _ => hW 1 _).add (hW 1 _)) ?_
    simp only [h]
    exact tendsto_const_nhds.mul (hW 1 g)
  · intro w hw ϖ hϖ0 hgen g
    have h := fun n => (hv n).central_hecke w hw ϖ hϖ0 hgen g
    refine tendsto_nhds_unique (hW 1 _) ?_
    simp only [h]
    exact tendsto_const_nhds.mul (hW 1 g)

private theorem integrable_constantTermIntegrand_of_continuous {f : AdelicGL2 (𝓞 K) K → ℂ} (hf : Continuous f)
    (g : AdelicGL2 (𝓞 K) K) :
    Integrable (constantTermIntegrand unipotentGL2 f g) ((adelicAddHaar (𝓞 K) K)[|adelicBox K]) := by
  haveI : IsProbabilityMeasure ((adelicAddHaar (𝓞 K) K)[|adelicBox K]) := isProbabilityMeasure_cond_adelicBox K
  obtain ⟨C₀, hC₀, hbox⟩ := exists_isCompact_adelicBox_subset K
  have hcont : Continuous (constantTermIntegrand unipotentGL2 f g) :=
    hf.comp (continuous_unipotentGL2.mul continuous_const)
  obtain ⟨M, hM⟩ := hC₀.exists_bound_of_continuousOn hcont.continuousOn
  refine (integrable_const M).mono' hcont.aestronglyMeasurable ?_
  exact (ProbabilityTheory.ae_cond_mem (measurableSet_adelicBox K)).mono fun x hx => hM x (hbox hx)

private theorem isCuspidalFn_sub {φ₁ φ₂ : AdelicGL2 (𝓞 K) K → ℂ} (h₁ : Continuous φ₁) (h₂ : Continuous φ₂)
    (hc₁ : IsCuspidalFn ((adelicAddHaar (𝓞 K) K)[|adelicBox K]) unipotentGL2 φ₁)
    (hc₂ : IsCuspidalFn ((adelicAddHaar (𝓞 K) K)[|adelicBox K]) unipotentGL2 φ₂) :
    IsCuspidalFn ((adelicAddHaar (𝓞 K) K)[|adelicBox K]) unipotentGL2 (fun z => φ₁ z - φ₂ z) := by
  intro g
  have e₁ := hc₁ g
  have e₂ := hc₂ g
  simp only [constantTerm] at e₁ e₂ ⊢
  have hsub : constantTermIntegrand unipotentGL2 (fun z => φ₁ z - φ₂ z) g =
      fun q => constantTermIntegrand unipotentGL2 φ₁ g q - constantTermIntegrand unipotentGL2 φ₂ g q := rfl
  rw [hsub, integral_sub (integrable_constantTermIntegrand_of_continuous h₁ g)
    (integrable_constantTermIntegrand_of_continuous h₂ g), e₁, e₂, sub_zero]

private theorem rightConv_sub_apply {φ₁ φ₂ F : AdelicGL2 (𝓞 K) K → ℂ} (h₁ : Continuous φ₁) (h₂ : Continuous φ₂)
    (hFc : Continuous F) (hFs : HasCompactSupport F) (g : AdelicGL2 (𝓞 K) K) :
    rightConv K (fun z => φ₁ z - φ₂ z) F g = rightConv K φ₁ F g - rightConv K φ₂ F g := by
  simp only [rightConv_apply, sub_mul]
  refine integral_sub ?_ ?_
  · exact ((h₁.comp (continuous_const.mul continuous_id)).mul hFc).integrable_of_hasCompactSupport hFs.mul_left
  · exact ((h₂.comp (continuous_const.mul continuous_id)).mul hFc).integrable_of_hasCompactSupport hFs.mul_left

private theorem rpow_half_le_of_le_sq {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) (h : r ≤ ε ^ 2) :
    r ^ (1 / 2 : ℝ) ≤ ε := by
  calc r ^ (1 / 2 : ℝ) ≤ (ε ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hr h (by norm_num)
    _ = ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε]
      norm_num

private theorem exists_forall_norm_le_of_uniformly_cauchy {T : Set (AdelicGL2 (𝓞 K) K)}
    {v : ℕ → AdelicGL2 (𝓞 K) K → ℂ} {B : ℕ → ℝ} (hB0 : ∀ n, 0 ≤ B n) (hB : ∀ n, ∀ g ∈ T, ‖v n g‖ ≤ B n)
    (hcau : ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ m → n₀ ≤ n → ∀ g ∈ T, ‖v m g - v n g‖ ≤ 1) :
    ∃ M : ℝ, ∀ n, ∀ g ∈ T, ‖v n g‖ ≤ M := by
  obtain ⟨n₀, hn₀⟩ := hcau
  refine ⟨B n₀ + 1 + ∑ k ∈ Finset.range n₀, B k, fun n g hg => ?_⟩
  have hsum : 0 ≤ ∑ k ∈ Finset.range n₀, B k := Finset.sum_nonneg fun k _ => hB0 k
  rcases le_or_gt n₀ n with hn | hn
  · have h₁ := hn₀ n n₀ hn le_rfl g hg
    have h₂ := norm_sub_norm_le (v n g) (v n₀ g)
    have h₃ := hB n₀ g hg
    linarith
  · have h₁ := hB n g hg
    have h₂ : B n ≤ ∑ k ∈ Finset.range n₀, B k :=
      Finset.single_le_sum (fun k _ => hB0 k) (Finset.mem_range.2 hn)
    have h₃ := hB0 n₀
    linarith

theorem mem_sup_of_hspan
    (D : Set (AdelicGL2 (𝓞 K) K)) (Θ Θ' : HeckeEigensystem K ℂ)
    (R : SmoothCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ.toRawCentral)
    (R' : SmoothCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ'.toRawCentral)
    (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) (exc : Finset (HeightOneSpectrum (𝓞 K))) {w : AdelicGL2 (𝓞 K) K → ℂ}
    (hspan : ∃ u ∈ goodSpan K D ψ
            (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
            Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b R.toFun, w = fun z => R'.toFun z - u z) :
    w ∈ translateSpan K R.toFun ⊔ translateSpan K R'.toFun := by
  obtain ⟨u, hu, rfl⟩ := hspan
  have hR' : R'.toFun ∈ translateSpan K R'.toFun :=
    Submodule.subset_span ⟨1, by funext z; simp only [mul_one]⟩
  have hu' : u ∈ translateSpan K R.toFun := goodSpan_le_translateSpan K D ψ _ _ _ _ _ _ hu
  exact Submodule.sub_mem _ (Submodule.mem_sup_right hR') (Submodule.mem_sup_left hu')

theorem exists_slab_limit_rightConv
    (D : Set (AdelicGL2 (𝓞 K) K))
    (hcovN : ∀ a b : ℝ, 0 < a → ∃ N : Finset (AdeleRing (𝓞 K) K)ˣ, ∀ g : AdelicGL2 (𝓞 K) K,
      NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc a b →
        ∃ γ : GL (Fin 2) K, ∃ n ∈ N,
          globalPoints (𝓞 K) K γ * g ∈ (· * centralScalar (𝓞 K) K n) '' D)
    (Θ Θ' : HeckeEigensystem K ℂ)
    (hΘ : Θ.AgreesAwayFromFinite Θ')
    (R : SmoothCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ.toRawCentral)
    (hR : IsGenuineCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ.toRawCentral R)
    (R' : SmoothCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ'.toRawCentral)
    (hR' : IsGenuineCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ'.toRawCentral R')
    (s : ℝ)
    (hs : ∀ x : (AdeleRing (𝓞 K) K)ˣ,
      ‖((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K x ^ s)
    (α β : ℝ) (hα : 0 < α) (hαβ : α < β)
    (S : Set (AdelicGL2 (𝓞 K) K))
    (hSs : S ⊆ {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β})
    (hS : IsFundamentalDomain (globalPoints (𝓞 K) K).range S
      ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict
        {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β}))
    (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) (hψ : IsGlobalAddChar K ψ)
    (exc : Finset (HeightOneSpectrum (𝓞 K)))
    (w : ℕ → AdelicGL2 (𝓞 K) K → ℂ)
    (hw : ∀ n, IsMatchVector K D ψ
          (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
          Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b (w n))
    (hwsm : ∀ n, IsKfSmooth K (w n))
    (hspan : ∀ n, ∃ u ∈ goodSpan K D ψ
            (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
            Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b R.toFun, w n = fun z => R'.toFun z - u z)
    (hcauchy : ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ m n, n₀ ≤ m → n₀ ≤ n →
      ‖peterssonIntegral K s S (fun z => w m z - w n z) (fun z => w m z - w n z)‖ < η)
    {U₁ : Subgroup (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K))} {F₁ : AdelicGL2 (𝓞 K) K → ℂ}
    (hF₁ : IsSmoothingKernel K Θ'.toRawCentral.level U₁ F₁) :
    ∃ δ₁ : AdelicGL2 (𝓞 K) K → ℂ,
      Continuous δ₁ ∧
      IsMatchVector K D ψ (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
        Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b δ₁ ∧
      (∀ g : AdelicGL2 (𝓞 K) K, ∀ u ∈ U₁, δ₁ (g * finEmbed (𝓞 K) K u) = δ₁ g) ∧
      IsKfSmooth K δ₁ ∧
      (∀ a b : ℝ, 0 < a → ∃ M : ℝ, ∀ n, ∀ g ∈ detSlab K a b, ‖rightConv K (w n) F₁ g‖ ≤ M) ∧
      (∀ a b : ℝ, 0 < a → ∃ M : ℝ, ∀ g ∈ detSlab K a b, ‖δ₁ g‖ ≤ M) ∧
      (∀ g, Tendsto (fun n => rightConv K (w n) F₁ g) atTop (𝓝 (δ₁ g))) ∧
      ∀ a b : ℝ, 0 < a → TendstoUniformlyOn (fun n => rightConv K (w n) F₁) δ₁ atTop (detSlab K a b) := by
  have _ := hΘ
  have _ := hs
  have hf₁ : IsFactorizableTestFn K F₁ := isFactorizableTestFn_of_isSmoothingKernel K hF₁
  obtain ⟨hF₁c, hF₁s⟩ := continuous_and_hasCompactSupport_of_isFactorizableTestFn K F₁ hf₁
  have hv := fun n => isMatchVector_rightConv D ψ hψ
    (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ)) Θ'.toRawCentral.level exc Θ'.toRawCentral.a
    Θ'.toRawCentral.b hF₁ (hw n) (hwsm n)
  have hvc : ∀ n, Continuous (rightConv K (w n) F₁) := fun n => (hv n).1.continuous
  have hmem : ∀ n, w n ∈ translateSpan K R.toFun ⊔ translateSpan K R'.toFun :=
    fun n => mem_sup_of_hspan D Θ Θ' R R' ψ exc (hspan n)
  have hcusp : ∀ n, IsCuspidalFn ((adelicAddHaar (𝓞 K) K)[|adelicBox K]) unipotentGL2 (w n) := fun n => (hw n).cusp
  have hwc : ∀ n, Continuous (w n) := fun n => (hw n).continuous
  have hP5b : ∀ a b : ℝ, 0 < a → ∃ c : ℝ, 0 ≤ c ∧
      (∀ n, ∀ g ∈ detSlab K a b,
        ‖rightConv K (w n) F₁ g‖ ≤ c * ‖peterssonIntegral K s S (w n) (w n)‖ ^ (1 / 2 : ℝ)) ∧
      ∀ m n, ∀ g ∈ detSlab K a b, ‖rightConv K (w m) F₁ g - rightConv K (w n) F₁ g‖ ≤
        c * ‖peterssonIntegral K s S (fun z => w m z - w n z) (fun z => w m z - w n z)‖ ^ (1 / 2 : ℝ) := by
    intro a b ha
    obtain ⟨c, hc0, hc⟩ := exists_forall_norm_rightConv_le_of_mem_span_of_isCuspidalFn K D hcovN Θ Θ' hΘ R hR R' hR'
      s hs α β hα hαβ S hSs hS F₁ hf₁ a b ha
    refine ⟨c, hc0, fun n g hg => hc (w n) (hmem n) (hcusp n) g hg, fun m n g hg => ?_⟩
    rw [← rightConv_sub_apply (hwc m) (hwc n) hF₁c hF₁s g]
    exact hc _ (Submodule.sub_mem _ (hmem m) (hmem n)) (isCuspidalFn_sub (hwc m) (hwc n) (hcusp m) (hcusp n)) g hg
  have hcau : ∀ a b : ℝ, 0 < a → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ m → n₀ ≤ n →
      ∀ g ∈ detSlab K a b, ‖rightConv K (w m) F₁ g - rightConv K (w n) F₁ g‖ ≤ η := by
    intro a b ha η hη
    obtain ⟨c, hc0, -, hdiff⟩ := hP5b a b ha
    have hc1 : 0 < c + 1 := by linarith
    obtain ⟨n₀, hn₀⟩ := hcauchy ((η / (c + 1)) ^ 2) (by positivity)
    refine ⟨n₀, fun m n hm hn g hg => (hdiff m n g hg).trans ?_⟩
    have hroot : ‖peterssonIntegral K s S (fun z => w m z - w n z) (fun z => w m z - w n z)‖ ^ (1 / 2 : ℝ)
        ≤ η / (c + 1) :=
      rpow_half_le_of_le_sq (norm_nonneg _) (by positivity) (hn₀ m n hm hn).le
    calc c * ‖peterssonIntegral K s S (fun z => w m z - w n z) (fun z => w m z - w n z)‖ ^ (1 / 2 : ℝ)
        ≤ c * (η / (c + 1)) := mul_le_mul_of_nonneg_left hroot hc0
      _ ≤ (c + 1) * (η / (c + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = η := mul_div_cancel₀ η hc1.ne'
  have hbdd : ∀ a b : ℝ, 0 < a → ∃ M : ℝ, ∀ n, ∀ g ∈ detSlab K a b, ‖rightConv K (w n) F₁ g‖ ≤ M := by
    intro a b ha
    obtain ⟨c, hc0, hterm, -⟩ := hP5b a b ha
    exact exists_forall_norm_le_of_uniformly_cauchy
      (fun n => mul_nonneg hc0 (Real.rpow_nonneg (norm_nonneg _) _)) hterm (hcau a b ha 1 one_pos)
  obtain ⟨δ₁, hδc, hlim, hunif⟩ := exists_slab_limit K hvc hcau
  refine ⟨δ₁, hδc, ?_, ?_, ?_, hbdd, ?_, hlim, hunif⟩
  ·
    refine isMatchVector_of_tendsto D hψ _ _ _ _ _ (fun n => (hv n).1) hδc hlim fun C hC => ?_
    obtain ⟨a, b, ha, hCs⟩ := exists_detSlab_of_isCompact K hC
    obtain ⟨M, hM⟩ := hbdd a b ha
    exact ⟨M, fun n g hg => hM n g (hCs hg)⟩
  ·
    intro g u hu
    refine tendsto_nhds_unique (hlim (g * finEmbed (𝓞 K) K u)) ?_
    simpa only [(hv _).2.1 g u hu] using hlim g
  ·
    refine isKfSmooth_of_finEmbed_invariant K U₁ hF₁.1 fun g u hu => ?_
    refine tendsto_nhds_unique (hlim (g * finEmbed (𝓞 K) K u)) ?_
    simpa only [(hv _).2.1 g u hu] using hlim g
  ·
    intro a b ha
    obtain ⟨M, hM⟩ := hbdd a b ha
    exact ⟨M, fun g hg => le_of_tendsto' (hlim g).norm fun n => hM n g hg⟩

namespace PairingCovariance

section GenericVars

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]

private theorem isFundamentalDomain_image_mul_left (Γ : Subgroup G) (μ : Measure G)
    [μ.IsMulLeftInvariant] {S T T' : Set G} (hS : IsFundamentalDomain ↥Γ S (μ.restrict T))
    (z : G) (hz : ∀ γ : ↥Γ, z * (γ : G) = (γ : G) * z)
    (hTT' : (fun w : G => z⁻¹ * w) ⁻¹' T = T') :
    IsFundamentalDomain ↥Γ ((fun w : G => z * w) '' S) (μ.restrict T') := by
  have hmp : MeasurePreserving (fun w : G => z⁻¹ * w) (μ.restrict T') (μ.restrict T) := by
    rw [← hTT']
    exact (measurePreserving_mul_left μ z⁻¹).restrict_preimage_emb (measurableEmbedding_mulLeft z⁻¹) T
  have h := hS.image_of_equiv (ν := μ.restrict T') (Equiv.mulLeft z)
    (by simpa using hmp.quasiMeasurePreserving) (Equiv.refl _)
    (fun γ w => show z * ((γ : G) * w) = (γ : G) * (z * w) by rw [← mul_assoc, hz γ, mul_assoc])
  simpa using h

private theorem setIntegral_mul_right_eq_of_isFundamentalDomain
    (Γ : Subgroup G) [Countable ↥Γ] [MeasurableConstSMul ↥Γ G] (μ : Measure G)
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [SMulInvariantMeasure ↥Γ G μ]
    {S T T' : Set G} (hS : IsFundamentalDomain ↥Γ S (μ.restrict T)) (hST : S ⊆ T)
    (g z : G) (hz : ∀ γ : ↥Γ, z * (γ : G) = (γ : G) * z)
    (hT' : MeasurableSet T') (hΓT' : ∀ γ : ↥Γ, (fun w : G => γ • w) ⁻¹' T' = T')
    (hgT : (fun w : G => w * g⁻¹) ⁻¹' T = T') (hzT : (fun w : G => z⁻¹ * w) ⁻¹' T = T')
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Φ : G → E)
    (hΦΓ : ∀ (γ : ↥Γ) (w : G), Φ (γ • w) = Φ w) (hΦz : ∀ w, Φ (z * w) = Φ w) :
    ∫ w in S, Φ (w * g) ∂μ = ∫ w in S, Φ w ∂μ := by
  haveI : SMulInvariantMeasure ↥Γ G (μ.restrict T') := smulInvariantMeasure_restrict Γ μ hT' hΓT'
  have hFDg := isFundamentalDomain_image_mul_right Γ μ hS g hgT
  have hFDz := isFundamentalDomain_image_mul_left Γ μ hS z hz hzT
  have hSg : (fun w => w * g) '' S ⊆ T' := by
    rintro _ ⟨w, hw, rfl⟩
    rw [← hgT]
    show w * g * g⁻¹ ∈ T
    rw [mul_inv_cancel_right]
    exact hST hw
  have hSz : (fun w => z * w) '' S ⊆ T' := by
    rintro _ ⟨w, hw, rfl⟩
    rw [← hzT]
    show z⁻¹ * (z * w) ∈ T
    rw [inv_mul_cancel_left]
    exact hST hw
  calc ∫ w in S, Φ (w * g) ∂μ
      = ∫ w in (fun w => w * g) '' S, Φ w ∂μ :=
        ((measurePreserving_mul_right μ g).setIntegral_image_emb (measurableEmbedding_mulRight g) Φ S).symm
    _ = ∫ w in (fun w => w * g) '' S, Φ w ∂(μ.restrict T') := by
        rw [Measure.restrict_restrict_of_subset hSg]
    _ = ∫ w in (fun w => z * w) '' S, Φ w ∂(μ.restrict T') := hFDg.setIntegral_eq hFDz fun γ w => hΦΓ γ w
    _ = ∫ w in (fun w => z * w) '' S, Φ w ∂μ := by
        rw [Measure.restrict_restrict_of_subset hSz]
    _ = ∫ w in S, Φ (z * w) ∂μ :=
        (measurePreserving_mul_left μ z).setIntegral_image_emb (measurableEmbedding_mulLeft z) Φ S
    _ = ∫ w in S, Φ w ∂μ := by simp_rw [hΦz]


end GenericVars
private theorem detNorm_centralScalar (n : (AdeleRing (𝓞 K) K)ˣ) :
    detNorm (centralScalar (𝓞 K) K n) = ideleNorm K n ^ 2 := by
  show ideleNorm K (Matrix.GeneralLinearGroup.det (centralScalar (𝓞 K) K n)) = _
  rw [show centralScalar (𝓞 K) K = Matrix.GeneralLinearGroup.scalar (Fin 2) from rfl,
    Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
  unfold ideleNorm
  rw [map_pow, NNReal.coe_pow]

private theorem detNorm_centralScalar_mul (n : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K) :
    detNorm (centralScalar (𝓞 K) K n * g) = ideleNorm K n ^ 2 * detNorm g := by
  rw [detNorm_mul, detNorm_centralScalar]

private theorem preimage_mul_left_detSlab (n : (AdeleRing (𝓞 K) K)ˣ) {a b : ℝ} :
    (fun w : AdelicGL2 (𝓞 K) K => (centralScalar (𝓞 K) K n)⁻¹ * w) ⁻¹' detSlab K a b
      = detSlab K (a * ideleNorm K n ^ 2) (b * ideleNorm K n ^ 2) := by
  ext w
  have h1 : ideleNorm K (Matrix.GeneralLinearGroup.det ((centralScalar (𝓞 K) K n)⁻¹ * w))
      = detNorm w / ideleNorm K n ^ 2 := by
    rw [div_eq_mul_inv, ← detNorm_centralScalar, ← detNorm_inv, mul_comm (detNorm w)]
    exact detNorm_mul _ w
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc]
  rw [h1, le_div_iff₀ (pow_pos (ideleNorm_pos n) 2), div_le_iff₀ (pow_pos (ideleNorm_pos n) 2)]

private theorem centralScalar_comm_subtype (n : (AdeleRing (𝓞 K) K)ˣ) (γ : ↥(rationalPoints K)) :
    centralScalar (𝓞 K) K n * (γ : AdelicGL2 (𝓞 K) K) = (γ : AdelicGL2 (𝓞 K) K) * centralScalar (𝓞 K) K n :=
  (mul_centralScalar_comm n _).symm

omit [NumberField K] in
private theorem exists_norm_eq (v : InfinitePlace K) {r : ℝ} (hr : 0 < r) : ∃ a : v.Completion, ‖a‖ = r := by
  rcases InfinitePlace.isReal_or_isComplex v with hv | hv
  · refine ⟨(InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm r, ?_⟩
    have h := (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).norm_map_of_map_zero
      (map_zero _) ((InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm r)
    rw [← InfinitePlace.Completion.ringEquivRealOfIsReal_apply hv, RingEquiv.apply_symm_apply,
      Real.norm_eq_abs, abs_of_pos hr] at h
    exact h.symm
  · refine ⟨(InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm (r : ℂ), ?_⟩
    have h := (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero
      (map_zero _) ((InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm (r : ℂ))
    rw [← InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply hv, RingEquiv.apply_symm_apply,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h
    exact h.symm

omit [NumberField K] in
theorem exists_norm_pow_mult_eq (v : InfinitePlace K) {r : ℝ} (hr : 0 < r) :
    ∃ a : v.Completion, ‖a‖ ^ v.mult = r := by
  rcases InfinitePlace.isReal_or_isComplex v with hv | hv
  · obtain ⟨a, ha⟩ := exists_norm_eq v hr
    exact ⟨a, by rw [InfinitePlace.mult, ite_eq_left hv, pow_one, ha]⟩
  · obtain ⟨a, ha⟩ := exists_norm_eq v (Real.sqrt_pos.mpr hr)
    exact ⟨a, by
      rw [InfinitePlace.mult, ite_eq_right (InfinitePlace.not_isReal_iff_isComplex.mpr hv), ha, Real.sq_sqrt hr.le]⟩

theorem exists_ideleNorm_eq {t : ℝ} (ht : 0 < t) :
    ∃ n : (AdeleRing (𝓞 K) K)ˣ, ideleNorm K n = t := by
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace K) := inferInstance
  obtain ⟨a, ha⟩ := exists_norm_pow_mult_eq v₀ ht
  have ha0 : a ≠ 0 := fun h => by
    rw [h, norm_zero, zero_pow (InfinitePlace.mult_pos (w := v₀)).ne'] at ha
    exact ht.ne' ha.symm
  refine ⟨NumberField.AdelicVolume.archCentralUnit K v₀ (Units.mk0 a ha0), ?_⟩
  unfold ideleNorm
  rw [NumberField.AdeleRing.distribHaarChar_eq_prod_norm_pow_mult_of_snd_eq_one_impl K _
    (NumberField.AdelicVolume.archCentralUnit_snd v₀ _)]
  rw [Finset.prod_eq_single v₀ (fun w _ hw => by
      rw [NumberField.AdelicVolume.archCentralUnit_fst_of_ne v₀ _ hw, norm_one, one_pow])
    (fun h => absurd (Finset.mem_univ v₀) h)]
  rw [NumberField.AdelicVolume.archCentralUnit_fst_self, Units.val_mk0, ha]

private theorem exists_detNorm_centralScalar_eq {t : ℝ} (ht : 0 < t) :
    ∃ n : (AdeleRing (𝓞 K) K)ˣ, ideleNorm K n ^ 2 = t := by
  obtain ⟨n, hn⟩ := exists_ideleNorm_eq (K := K) (Real.sqrt_pos.mpr ht)
  exact ⟨n, by rw [hn, Real.sq_sqrt ht.le]⟩

private theorem pairingIntegrand_invariant (s : ℝ) {x y : AdelicGL2 (𝓞 K) K → ℂ} {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ}
    (hxΓ : ∀ (γ : GL (Fin 2) K) (w : AdelicGL2 (𝓞 K) K), x (globalPoints (𝓞 K) K γ * w) = x w)
    (hxZ : ∀ (n : (AdeleRing (𝓞 K) K)ˣ) (w : AdelicGL2 (𝓞 K) K), x (centralScalar (𝓞 K) K n * w) = χ n * x w)
    (hyΓ : ∀ (γ : GL (Fin 2) K) (w : AdelicGL2 (𝓞 K) K), y (globalPoints (𝓞 K) K γ * w) = y w)
    (hyZ : ∀ (n : (AdeleRing (𝓞 K) K)ˣ) (w : AdelicGL2 (𝓞 K) K), y (centralScalar (𝓞 K) K n * w) = χ n * y w)
    (hχ : ∀ n : (AdeleRing (𝓞 K) K)ˣ, ‖χ n‖ = ideleNorm K n ^ s) :
    (∀ (γ : ↥(rationalPoints K)) (w : AdelicGL2 (𝓞 K) K),
      pairingIntegrand s x y ((γ : AdelicGL2 (𝓞 K) K) * w) = pairingIntegrand s x y w) ∧
    (∀ (n : (AdeleRing (𝓞 K) K)ˣ) (w : AdelicGL2 (𝓞 K) K),
      pairingIntegrand s x y (centralScalar (𝓞 K) K n * w) = pairingIntegrand s x y w) := by
  refine ⟨?_, fun n w => ?_⟩
  · rintro ⟨_, γ, rfl⟩ w
    show x (globalPoints (𝓞 K) K γ * w) * (starRingEnd ℂ) (y (globalPoints (𝓞 K) K γ * w))
        * ((detNorm (globalPoints (𝓞 K) K γ * w) ^ (-s) : ℝ) : ℂ)
        = x w * (starRingEnd ℂ) (y w) * ((detNorm w ^ (-s) : ℝ) : ℂ)
    rw [hxΓ, hyΓ, detNorm_globalPoints_mul]
  · show x (centralScalar (𝓞 K) K n * w) * (starRingEnd ℂ) (y (centralScalar (𝓞 K) K n * w))
        * ((detNorm (centralScalar (𝓞 K) K n * w) ^ (-s) : ℝ) : ℂ)
        = x w * (starRingEnd ℂ) (y w) * ((detNorm w ^ (-s) : ℝ) : ℂ)
    rw [hxZ, hyZ, detNorm_centralScalar_mul, map_mul (starRingEnd ℂ),
      Real.mul_rpow (pow_nonneg (ideleNorm_pos n).le 2) (detNorm_pos w).le, Complex.ofReal_mul]
    have h1 : ideleNorm K n ^ s * ideleNorm K n ^ (-s) = 1 := by
      rw [← Real.rpow_add (ideleNorm_pos n), add_neg_cancel, Real.rpow_zero]
    have hkeyR : (ideleNorm K n ^ s) ^ 2 * (ideleNorm K n ^ 2) ^ (-s) = 1 := by
      rw [pow_two, pow_two, Real.mul_rpow (ideleNorm_pos n).le (ideleNorm_pos n).le]
      calc ideleNorm K n ^ s * ideleNorm K n ^ s * (ideleNorm K n ^ (-s) * ideleNorm K n ^ (-s))
          = (ideleNorm K n ^ s * ideleNorm K n ^ (-s)) * (ideleNorm K n ^ s * ideleNorm K n ^ (-s)) := by ring
        _ = 1 := by rw [h1, one_mul]
    have hkey : χ n * (starRingEnd ℂ) (χ n) * (((ideleNorm K n ^ 2) ^ (-s) : ℝ) : ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hχ n, ← Complex.ofReal_mul, hkeyR, Complex.ofReal_one]
    calc χ n * x w * ((starRingEnd ℂ) (χ n) * (starRingEnd ℂ) (y w))
          * ((((ideleNorm K n ^ 2) ^ (-s) : ℝ) : ℂ) * ((detNorm w ^ (-s) : ℝ) : ℂ))
        = (χ n * (starRingEnd ℂ) (χ n) * (((ideleNorm K n ^ 2) ^ (-s) : ℝ) : ℂ))
            * (x w * (starRingEnd ℂ) (y w) * ((detNorm w ^ (-s) : ℝ) : ℂ)) := by ring
      _ = x w * (starRingEnd ℂ) (y w) * ((detNorm w ^ (-s) : ℝ) : ℂ) := by rw [hkey, one_mul]

private theorem pairingIntegrand_translate (s : ℝ) (x y : AdelicGL2 (𝓞 K) K → ℂ) (g w : AdelicGL2 (𝓞 K) K) :
    pairingIntegrand s (fun z => x (z * g)) (fun z => y (z * g)) w
      = ((detNorm g ^ s : ℝ) : ℂ) * pairingIntegrand s x y (w * g) := by
  show x (w * g) * (starRingEnd ℂ) (y (w * g)) * ((detNorm w ^ (-s) : ℝ) : ℂ)
      = ((detNorm g ^ s : ℝ) : ℂ) * (x (w * g) * (starRingEnd ℂ) (y (w * g)) * ((detNorm (w * g) ^ (-s) : ℝ) : ℂ))
  rw [detNorm_mul, Real.mul_rpow (detNorm_pos w).le (detNorm_pos g).le, Complex.ofReal_mul]
  have h : ((detNorm g ^ s : ℝ) : ℂ) * ((detNorm g ^ (-s) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (detNorm_pos g), add_neg_cancel, Real.rpow_zero, Complex.ofReal_one]
  calc x (w * g) * (starRingEnd ℂ) (y (w * g)) * ((detNorm w ^ (-s) : ℝ) : ℂ)
      = (((detNorm g ^ s : ℝ) : ℂ) * ((detNorm g ^ (-s) : ℝ) : ℂ))
          * (x (w * g) * (starRingEnd ℂ) (y (w * g)) * ((detNorm w ^ (-s) : ℝ) : ℂ)) := by rw [h, one_mul]
    _ = ((detNorm g ^ s : ℝ) : ℂ) * (x (w * g) * (starRingEnd ℂ) (y (w * g))
          * (((detNorm w ^ (-s) : ℝ) : ℂ) * ((detNorm g ^ (-s) : ℝ) : ℂ))) := by ring

theorem peterssonIntegral_translate [(haarGL K).IsMulRightInvariant] {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ}
    (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β)))
    (hSs : S ⊆ detSlab K α β) (s : ℝ)
    {x y : AdelicGL2 (𝓞 K) K → ℂ} {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ}
    (hxΓ : ∀ (γ : GL (Fin 2) K) (w : AdelicGL2 (𝓞 K) K), x (globalPoints (𝓞 K) K γ * w) = x w)
    (hxZ : ∀ (n : (AdeleRing (𝓞 K) K)ˣ) (w : AdelicGL2 (𝓞 K) K), x (centralScalar (𝓞 K) K n * w) = χ n * x w)
    (hyΓ : ∀ (γ : GL (Fin 2) K) (w : AdelicGL2 (𝓞 K) K), y (globalPoints (𝓞 K) K γ * w) = y w)
    (hyZ : ∀ (n : (AdeleRing (𝓞 K) K)ˣ) (w : AdelicGL2 (𝓞 K) K), y (centralScalar (𝓞 K) K n * w) = χ n * y w)
    (hχ : ∀ n : (AdeleRing (𝓞 K) K)ˣ, ‖χ n‖ = ideleNorm K n ^ s) (g : AdelicGL2 (𝓞 K) K) :
    peterssonIntegral K s S (fun z => x (z * g)) (fun z => y (z * g))
      = ((detNorm g ^ s : ℝ) : ℂ) * peterssonIntegral K s S x y := by
  obtain ⟨hΓ, hZ⟩ := pairingIntegrand_invariant s hxΓ hxZ hyΓ hyZ hχ
  obtain ⟨n, hn⟩ := exists_detNorm_centralScalar_eq (K := K) (detNorm_pos g)
  rw [peterssonIntegral_eq, peterssonIntegral_eq]
  simp_rw [pairingIntegrand_translate s x y g]
  rw [integral_const_mul]
  congr 1
  refine setIntegral_mul_right_eq_of_isFundamentalDomain (rationalPoints K) (haarGL K) hS hSs
    g (centralScalar (𝓞 K) K n) (centralScalar_comm_subtype n) (measurableSet_detSlab (α * detNorm g) (β * detNorm g))
    (fun γ => preimage_subtype_mul_detSlab γ _ _) (preimage_mul_right_detSlab g) ?_ (pairingIntegrand s x y) hΓ (hZ n)
  rw [preimage_mul_left_detSlab, hn]

private theorem measure_fd_lt_top {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β))) (hSs : S ⊆ detSlab K α β) :
    haarGL K S < ⊤ := by
  have h := AutomorphicForm.adelicGLHaar_inter_setOf_ideleNorm_det_mem_Icc_lt_top_of_isFundamentalDomain K α β hα hαβ
    S hS
  rwa [Set.inter_eq_left.mpr hSs] at h

theorem isFiniteMeasure_restrict_fd {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β))) (hSs : S ⊆ detSlab K α β) :
    IsFiniteMeasure ((haarGL K).restrict S) :=
  MeasureTheory.isFiniteMeasure_restrict.mpr (measure_fd_lt_top hα hαβ hS hSs).ne

end PairingCovariance

end AutomorphicForm

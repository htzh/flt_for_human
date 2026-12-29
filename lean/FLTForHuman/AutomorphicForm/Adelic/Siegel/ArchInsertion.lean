/-
The limit vector and the archimedean insertion.

The limit vector: the smoothed limits, the archimedean insertion of a factorised test function, and the neighbourhoods in which the insertion is continuous.

## The seam

This module is the home of the vocabulary the later modules of the row import: the
declarations below are public and stated exactly as the pin states them, so a later
module imports them instead of re-proving them.  Every declaration here carries the pin's own
proof, transcribed from the `S_` file; the six seam rows and the one row a later module calls
are public, the rest are `private` exactly as the pin has them.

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
public import FLTForHuman.AutomorphicForm.Adelic.ArchPeterssonPairing
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerPositivity
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerSmoothSummability
public import FLTForHuman.AutomorphicForm.Adelic.RightConvNeZero
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerDiagOneBound
public import FLTForHuman.NumberTheory.AdelicDock.LocalEmbedding
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.Defs
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.AmpleWindowData
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.CompactSlabComparison
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.UnipotentAveragePairing
import FLTForHuman.AutomorphicForm.Adelic.RationalCentreHaar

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

attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.glBorel NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.borelSpace_glBorel NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar

noncomputable section

open CompactSlabComparison UnipotentAverage PairingCovariance
open StringUnipotent NumberField.TateGlobal
namespace AutomorphicForm

variable {K : Type} [Field K] [NumberField K]

namespace LimitVector

open FundamentalDomainSlab

private theorem integrable_pairingIntegrand {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ} (hα : 0 < α)
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {x y : AdelicGL2 (𝓞 K) K → ℂ} (hx : MemLp x 2 ((haarGL K).restrict S))
    (hy : MemLp y 2 ((haarGL K).restrict S)) :
    Integrable (pairingIntegrand s x y) ((haarGL K).restrict S) := by
  refine integrable_mul_conj_mul hx hy (continuous_detNorm_rpow (-s)).aestronglyMeasurable
    (C := max (α ^ (-s)) (β ^ (-s))) ?_
  exact ae_restrict_of_ae_restrict_of_subset hSs
    ((ae_restrict_mem (measurableSet_detSlab α β)).mono fun w hw => rpow_le_of_mem_detSlab hα (-s) hw)

private theorem peterssonIntegral_add_left (s : ℝ) (S : Set (AdelicGL2 (𝓞 K) K))
    {x₁ x₂ y : AdelicGL2 (𝓞 K) K → ℂ} (h₁ : Integrable (pairingIntegrand s x₁ y) ((haarGL K).restrict S))
    (h₂ : Integrable (pairingIntegrand s x₂ y) ((haarGL K).restrict S)) :
    peterssonIntegral K s S (x₁ + x₂) y = peterssonIntegral K s S x₁ y + peterssonIntegral K s S x₂ y := by
  rw [peterssonIntegral_eq, peterssonIntegral_eq, peterssonIntegral_eq, ← integral_add h₁ h₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [pairingIntegrand, Pi.add_apply]
  ring

private theorem peterssonIntegral_smul_left (s : ℝ) (S : Set (AdelicGL2 (𝓞 K) K)) (a : ℂ)
    (x y : AdelicGL2 (𝓞 K) K → ℂ) :
    peterssonIntegral K s S (a • x) y = a * peterssonIntegral K s S x y := by
  rw [peterssonIntegral_eq, peterssonIntegral_eq, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [pairingIntegrand, Pi.smul_apply, smul_eq_mul]
  ring

private theorem peterssonIntegral_add_right (s : ℝ) (S : Set (AdelicGL2 (𝓞 K) K))
    {x y₁ y₂ : AdelicGL2 (𝓞 K) K → ℂ} (h₁ : Integrable (pairingIntegrand s x y₁) ((haarGL K).restrict S))
    (h₂ : Integrable (pairingIntegrand s x y₂) ((haarGL K).restrict S)) :
    peterssonIntegral K s S x (y₁ + y₂) = peterssonIntegral K s S x y₁ + peterssonIntegral K s S x y₂ := by
  rw [peterssonIntegral_eq, peterssonIntegral_eq, peterssonIntegral_eq, ← integral_add h₁ h₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [pairingIntegrand, Pi.add_apply, map_add]
  ring

private theorem peterssonIntegral_smul_right (s : ℝ) (S : Set (AdelicGL2 (𝓞 K) K)) (a : ℂ)
    (x y : AdelicGL2 (𝓞 K) K → ℂ) :
    peterssonIntegral K s S x (a • y) = (starRingEnd ℂ) a * peterssonIntegral K s S x y := by
  rw [peterssonIntegral_eq, peterssonIntegral_eq, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [pairingIntegrand, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

private theorem peterssonIntegral_sub_left {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ} (hα : 0 < α)
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {x₁ x₂ y : AdelicGL2 (𝓞 K) K → ℂ} (h₁ : MemLp x₁ 2 ((haarGL K).restrict S))
    (h₂ : MemLp x₂ 2 ((haarGL K).restrict S)) (hy : MemLp y 2 ((haarGL K).restrict S)) :
    peterssonIntegral K s S (fun z => x₁ z - x₂ z) y =
      peterssonIntegral K s S x₁ y - peterssonIntegral K s S x₂ y := by
  rw [peterssonIntegral_eq, peterssonIntegral_eq, peterssonIntegral_eq,
    ← integral_sub (integrable_pairingIntegrand hα hSs s h₁ hy) (integrable_pairingIntegrand hα hSs s h₂ hy)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [pairingIntegrand]
  ring

private theorem peterssonIntegral_sub_right {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ} (hα : 0 < α)
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {x y₁ y₂ : AdelicGL2 (𝓞 K) K → ℂ} (hx : MemLp x 2 ((haarGL K).restrict S))
    (h₁ : MemLp y₁ 2 ((haarGL K).restrict S)) (h₂ : MemLp y₂ 2 ((haarGL K).restrict S)) :
    peterssonIntegral K s S x (fun z => y₁ z - y₂ z) =
      peterssonIntegral K s S x y₁ - peterssonIntegral K s S x y₂ := by
  rw [peterssonIntegral_eq, peterssonIntegral_eq, peterssonIntegral_eq,
    ← integral_sub (integrable_pairingIntegrand hα hSs s hx h₁) (integrable_pairingIntegrand hα hSs s hx h₂)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [pairingIntegrand, map_sub]
  ring

private theorem norm_peterssonIntegral_self (s : ℝ) (S : Set (AdelicGL2 (𝓞 K) K)) (f : AdelicGL2 (𝓞 K) K → ℂ) :
    ‖peterssonIntegral K s S f f‖ = ∫ z in S, ‖f z‖ ^ 2 * detNorm z ^ (-s) ∂(haarGL K) := by
  rw [peterssonIntegral_self]
  exact Complex.norm_of_nonneg
    (integral_nonneg fun z => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (detNorm_pos z).le _))

private theorem memLp_norm_mul_sqrt_weight {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ} (hα : 0 < α)
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {f : AdelicGL2 (𝓞 K) K → ℂ} (hf : MemLp f 2 ((haarGL K).restrict S)) :
    MemLp (fun z => ‖f z‖ * Real.sqrt (detNorm z ^ (-s))) 2 ((haarGL K).restrict S) ∧
      ∫ z in S, (‖f z‖ * Real.sqrt (detNorm z ^ (-s))) ^ (2 : ℝ) ∂(haarGL K) = ‖peterssonIntegral K s S f f‖ := by
  have hsq : ∀ z : AdelicGL2 (𝓞 K) K, (‖f z‖ * Real.sqrt (detNorm z ^ (-s))) ^ 2 = ‖f z‖ ^ 2 * detNorm z ^ (-s) := by
    intro z
    rw [mul_pow, Real.sq_sqrt (Real.rpow_nonneg (detNorm_pos z).le _)]
  have hmeas : AEStronglyMeasurable (fun z => ‖f z‖ * Real.sqrt (detNorm z ^ (-s))) ((haarGL K).restrict S) :=
    hf.aestronglyMeasurable.norm.mul (Real.continuous_sqrt.comp (continuous_detNorm_rpow (-s))).aestronglyMeasurable
  refine ⟨(memLp_two_iff_integrable_sq hmeas).2 ?_, ?_⟩
  · simp only [hsq]
    exact integrable_norm_sq_weight hα hSs s hf
  · rw [norm_peterssonIntegral_self]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simpa only [Real.rpow_two] using hsq z

private theorem norm_peterssonIntegral_le {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ} (hα : 0 < α)
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {x y : AdelicGL2 (𝓞 K) K → ℂ} (hx : MemLp x 2 ((haarGL K).restrict S))
    (hy : MemLp y 2 ((haarGL K).restrict S)) :
    ‖peterssonIntegral K s S x y‖ ≤
      Real.sqrt ‖peterssonIntegral K s S x x‖ * Real.sqrt ‖peterssonIntegral K s S y y‖ := by
  obtain ⟨hxw, hxm⟩ := memLp_norm_mul_sqrt_weight hα hSs s hx
  obtain ⟨hyw, hym⟩ := memLp_norm_mul_sqrt_weight hα hSs s hy
  have hpt : ∀ z : AdelicGL2 (𝓞 K) K, ‖pairingIntegrand s x y z‖ =
      (‖x z‖ * Real.sqrt (detNorm z ^ (-s))) * (‖y z‖ * Real.sqrt (detNorm z ^ (-s))) := by
    intro z
    have hw : 0 ≤ detNorm z ^ (-s) := Real.rpow_nonneg (detNorm_pos z).le _
    simp only [pairingIntegrand, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hw]
    rw [show ‖x z‖ * Real.sqrt (detNorm z ^ (-s)) * (‖y z‖ * Real.sqrt (detNorm z ^ (-s)))
        = ‖x z‖ * ‖y z‖ * (Real.sqrt (detNorm z ^ (-s)) * Real.sqrt (detNorm z ^ (-s))) by ring,
      Real.mul_self_sqrt hw]
  calc ‖peterssonIntegral K s S x y‖
      ≤ ∫ z in S, ‖pairingIntegrand s x y z‖ ∂(haarGL K) := by
        rw [peterssonIntegral_eq]
        exact norm_integral_le_integral_norm _
    _ = ∫ z in S, (‖x z‖ * Real.sqrt (detNorm z ^ (-s))) * (‖y z‖ * Real.sqrt (detNorm z ^ (-s))) ∂(haarGL K) :=
        integral_congr_ae (Filter.Eventually.of_forall fun z => hpt z)
    _ ≤ (∫ z in S, (‖x z‖ * Real.sqrt (detNorm z ^ (-s))) ^ (2 : ℝ) ∂(haarGL K)) ^ (1 / 2 : ℝ) *
          (∫ z in S, (‖y z‖ * Real.sqrt (detNorm z ^ (-s))) ^ (2 : ℝ) ∂(haarGL K)) ^ (1 / 2 : ℝ) :=
        integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (haarGL K).restrict S) Real.HolderConjugate.two_two
          (Filter.Eventually.of_forall fun z => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
          (Filter.Eventually.of_forall fun z => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
          (by simpa using hxw) (by simpa using hyw)
    _ = Real.sqrt ‖peterssonIntegral K s S x x‖ * Real.sqrt ‖peterssonIntegral K s S y y‖ := by
        rw [hxm, hym, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

private theorem exists_forall_norm_self_le {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ} (hα : 0 < α)
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {w : ℕ → AdelicGL2 (𝓞 K) K → ℂ} (hw : ∀ n, MemLp (w n) 2 ((haarGL K).restrict S))
    (hcauchy : ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ m n, n₀ ≤ m → n₀ ≤ n →
      ‖peterssonIntegral K s S (fun z => w m z - w n z) (fun z => w m z - w n z)‖ < η) :
    ∃ B : ℝ, ∀ n, ‖peterssonIntegral K s S (w n) (w n)‖ ≤ B := by
  obtain ⟨n₀, hn₀⟩ := hcauchy 1 one_pos
  set a₀ : ℝ := Real.sqrt ‖peterssonIntegral K s S (w n₀) (w n₀)‖
  have htail : ∀ n, n₀ ≤ n → ‖peterssonIntegral K s S (w n) (w n)‖ ≤ (a₀ + 1) ^ 2 := by
    intro n hn
    have hd : MemLp (fun z => w n₀ z - w n z) 2 ((haarGL K).restrict S) := (hw n₀).sub (hw n)
    have hsplit : peterssonIntegral K s S (w n) (w n) =
        peterssonIntegral K s S (w n₀) (w n) - peterssonIntegral K s S (fun z => w n₀ z - w n z) (w n) := by
      rw [← peterssonIntegral_sub_left hα hSs s (hw n₀) hd (hw n)]
      congr 1
      funext z
      simp
    set X : ℝ := Real.sqrt ‖peterssonIntegral K s S (w n) (w n)‖
    have hX0 : 0 ≤ X := Real.sqrt_nonneg _
    have hXX : ‖peterssonIntegral K s S (w n) (w n)‖ = X * X := (Real.mul_self_sqrt (norm_nonneg _)).symm
    have hdd : Real.sqrt ‖peterssonIntegral K s S (fun z => w n₀ z - w n z) (fun z => w n₀ z - w n z)‖ ≤ 1 := by
      rw [Real.sqrt_le_left zero_le_one, one_pow]
      exact (hn₀ n₀ n le_rfl hn).le
    have hbound : X * X ≤ (a₀ + 1) * X := by
      rw [← hXX, hsplit]
      calc ‖peterssonIntegral K s S (w n₀) (w n) - peterssonIntegral K s S (fun z => w n₀ z - w n z) (w n)‖
          ≤ ‖peterssonIntegral K s S (w n₀) (w n)‖ +
              ‖peterssonIntegral K s S (fun z => w n₀ z - w n z) (w n)‖ := norm_sub_le _ _
        _ ≤ a₀ * X + 1 * X := by
            gcongr
            · exact norm_peterssonIntegral_le hα hSs s (hw n₀) (hw n)
            · exact (norm_peterssonIntegral_le hα hSs s hd (hw n)).trans (mul_le_mul_of_nonneg_right hdd hX0)
        _ = (a₀ + 1) * X := by ring
    have hXle : X ≤ a₀ + 1 := by
      rcases hX0.lt_or_eq with hpos | hzero
      · exact le_of_mul_le_mul_right hbound hpos
      · rw [← hzero]
        positivity
    rw [hXX]
    calc X * X ≤ (a₀ + 1) * (a₀ + 1) := mul_le_mul hXle hXle hX0 (by positivity)
      _ = (a₀ + 1) ^ 2 := by ring
  refine ⟨(a₀ + 1) ^ 2 + ∑ k ∈ Finset.range n₀, ‖peterssonIntegral K s S (w k) (w k)‖, fun n => ?_⟩
  rcases le_or_gt n₀ n with hn | hn
  · exact (htail n hn).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  · calc ‖peterssonIntegral K s S (w n) (w n)‖
        ≤ ∑ k ∈ Finset.range n₀, ‖peterssonIntegral K s S (w k) (w k)‖ :=
          Finset.single_le_sum (f := fun k => ‖peterssonIntegral K s S (w k) (w k)‖) (fun _ _ => norm_nonneg _)
            (Finset.mem_range.2 hn)
      _ ≤ (a₀ + 1) ^ 2 + ∑ k ∈ Finset.range n₀, ‖peterssonIntegral K s S (w k) (w k)‖ :=
          le_add_of_nonneg_left (sq_nonneg _)

theorem memLp_translate_of_slabBounded {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β))) (hSs : S ⊆ detSlab K α β)
    {φ : AdelicGL2 (𝓞 K) K → ℂ} (hφc : Continuous φ) (hφb : SlabBounded K φ) (y : AdelicGL2 (𝓞 K) K) :
    MemLp (fun z => φ (z * y)) 2 ((haarGL K).restrict S) := by
  haveI := isFiniteMeasure_restrict_fd hα hαβ hS hSs
  have hy : 0 < detNorm y := detNorm_pos y
  obtain ⟨M, hM⟩ := hφb (α * detNorm y) (β * detNorm y) (mul_pos hα hy)
  refine MemLp.of_bound (hφc.comp (continuous_id.mul continuous_const)).aestronglyMeasurable M ?_
  refine ae_restrict_of_ae_restrict_of_subset hSs ((ae_restrict_mem (measurableSet_detSlab α β)).mono fun z hz => ?_)
  refine hM (z * y) ?_
  have hdet : detNorm (z * y) = detNorm z * detNorm y := detNorm_mul z y
  change detNorm (z * y) ∈ Set.Icc (α * detNorm y) (β * detNorm y)
  rw [hdet]
  exact ⟨mul_le_mul_of_nonneg_right hz.1 hy.le, mul_le_mul_of_nonneg_right hz.2 hy.le⟩

private theorem comp_mul_right_mem_translateSpan {f x : AdelicGL2 (𝓞 K) K → ℂ} (hx : x ∈ translateSpan K f)
    (y : AdelicGL2 (𝓞 K) K) : (fun z => x (z * y)) ∈ translateSpan K f := by
  rw [mem_translateSpan_iff] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨h, rfl⟩ := hu
    refine Submodule.subset_span ⟨y * h, ?_⟩
    funext z
    simp only [mul_assoc]
  | zero => exact Submodule.zero_mem _
  | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
  | smul r u _ hu => exact Submodule.smul_mem _ r hu

private theorem comp_mul_right_mem_sup {f f' x : AdelicGL2 (𝓞 K) K → ℂ}
    (hx : x ∈ translateSpan K f ⊔ translateSpan K f') (y : AdelicGL2 (𝓞 K) K) :
    (fun z => x (z * y)) ∈ translateSpan K f ⊔ translateSpan K f' := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  exact Submodule.add_mem _ (Submodule.mem_sup_left (comp_mul_right_mem_translateSpan ha y))
    (Submodule.mem_sup_right (comp_mul_right_mem_translateSpan hb y))

private theorem integral_norm_pairingIntegrand_le {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ} (hα : 0 < α)
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {x y : AdelicGL2 (𝓞 K) K → ℂ} (hx : MemLp x 2 ((haarGL K).restrict S))
    (hy : MemLp y 2 ((haarGL K).restrict S)) :
    ∫ z in S, ‖pairingIntegrand s x y z‖ ∂(haarGL K) ≤
      Real.sqrt ‖peterssonIntegral K s S x x‖ * Real.sqrt ‖peterssonIntegral K s S y y‖ := by
  obtain ⟨hxw, hxm⟩ := memLp_norm_mul_sqrt_weight hα hSs s hx
  obtain ⟨hyw, hym⟩ := memLp_norm_mul_sqrt_weight hα hSs s hy
  have hpt : ∀ z : AdelicGL2 (𝓞 K) K, ‖pairingIntegrand s x y z‖ =
      (‖x z‖ * Real.sqrt (detNorm z ^ (-s))) * (‖y z‖ * Real.sqrt (detNorm z ^ (-s))) := by
    intro z
    have hw : 0 ≤ detNorm z ^ (-s) := Real.rpow_nonneg (detNorm_pos z).le _
    simp only [pairingIntegrand, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hw]
    rw [show ‖x z‖ * Real.sqrt (detNorm z ^ (-s)) * (‖y z‖ * Real.sqrt (detNorm z ^ (-s)))
        = ‖x z‖ * ‖y z‖ * (Real.sqrt (detNorm z ^ (-s)) * Real.sqrt (detNorm z ^ (-s))) by ring,
      Real.mul_self_sqrt hw]
  calc ∫ z in S, ‖pairingIntegrand s x y z‖ ∂(haarGL K)
      = ∫ z in S, (‖x z‖ * Real.sqrt (detNorm z ^ (-s))) * (‖y z‖ * Real.sqrt (detNorm z ^ (-s))) ∂(haarGL K) :=
        integral_congr_ae (Filter.Eventually.of_forall fun z => hpt z)
    _ ≤ (∫ z in S, (‖x z‖ * Real.sqrt (detNorm z ^ (-s))) ^ (2 : ℝ) ∂(haarGL K)) ^ (1 / 2 : ℝ) *
          (∫ z in S, (‖y z‖ * Real.sqrt (detNorm z ^ (-s))) ^ (2 : ℝ) ∂(haarGL K)) ^ (1 / 2 : ℝ) :=
        integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (haarGL K).restrict S) Real.HolderConjugate.two_two
          (Filter.Eventually.of_forall fun z => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
          (Filter.Eventually.of_forall fun z => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
          (by simpa using hxw) (by simpa using hyw)
    _ = Real.sqrt ‖peterssonIntegral K s S x x‖ * Real.sqrt ‖peterssonIntegral K s S y y‖ := by
        rw [hxm, hym, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

private theorem norm_peterssonIntegral_translate_self [(haarGL K).IsMulRightInvariant] {S : Set (AdelicGL2 (𝓞 K) K)}
    {α β : ℝ} (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β)))
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {f : AdelicGL2 (𝓞 K) K → ℂ} {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ}
    (hfΓ : ∀ (γ : GL (Fin 2) K) (w : AdelicGL2 (𝓞 K) K), f (globalPoints (𝓞 K) K γ * w) = f w)
    (hfZ : ∀ (n : (AdeleRing (𝓞 K) K)ˣ) (w : AdelicGL2 (𝓞 K) K), f (centralScalar (𝓞 K) K n * w) = χ n * f w)
    (hχ : ∀ n : (AdeleRing (𝓞 K) K)ˣ, ‖χ n‖ = ideleNorm K n ^ s) (y : AdelicGL2 (𝓞 K) K) :
    ‖peterssonIntegral K s S (fun z => f (z * y)) (fun z => f (z * y))‖ =
      detNorm y ^ s * ‖peterssonIntegral K s S f f‖ := by
  rw [peterssonIntegral_translate hS hSs s hfΓ hfZ hfΓ hfZ hχ y, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (detNorm_pos y).le _)]

private theorem peterssonIntegral_rightConv_left [(haarGL K).IsMulRightInvariant] {S : Set (AdelicGL2 (𝓞 K) K)}
    {α β : ℝ} (hα : 0 < α) (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β)))
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {f : AdelicGL2 (𝓞 K) K → ℂ} {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ} (hfc : Continuous f)
    (hfΓ : ∀ (γ : GL (Fin 2) K) (w : AdelicGL2 (𝓞 K) K), f (globalPoints (𝓞 K) K γ * w) = f w)
    (hfZ : ∀ (n : (AdeleRing (𝓞 K) K)ˣ) (w : AdelicGL2 (𝓞 K) K), f (centralScalar (𝓞 K) K n * w) = χ n * f w)
    (hχ : ∀ n : (AdeleRing (𝓞 K) K)ˣ, ‖χ n‖ = ideleNorm K n ^ s)
    (hfy : ∀ y : AdelicGL2 (𝓞 K) K, MemLp (fun z => f (z * y)) 2 ((haarGL K).restrict S))
    {ξ : AdelicGL2 (𝓞 K) K → ℂ} (hξ : MemLp ξ 2 ((haarGL K).restrict S)) {F : AdelicGL2 (𝓞 K) K → ℂ}
    (hFc : Continuous F) (hFs : HasCompactSupport F) :
    peterssonIntegral K s S (rightConv K f F) ξ =
        ∫ y, F y * peterssonIntegral K s S (fun z => f (z * y)) ξ ∂(haarGL K) ∧
      AEStronglyMeasurable (fun y => F y * peterssonIntegral K s S (fun z => f (z * y)) ξ) (haarGL K) := by
  haveI := secondCountable_adelicGL2 K
  haveI := sigmaFinite_adelicGLHaar K
  set J : AdelicGL2 (𝓞 K) K × AdelicGL2 (𝓞 K) K → ℂ := fun p =>
    ξ p.1 * (starRingEnd ℂ) (f (p.1 * p.2) * F p.2) *
      ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det p.1) ^ (-s) : ℝ) : ℂ) with hJ
  have hmeas : AEStronglyMeasurable J (((haarGL K).restrict S).prod (haarGL K)) := by
    have h1 : AEStronglyMeasurable (fun p : AdelicGL2 (𝓞 K) K × AdelicGL2 (𝓞 K) K => ξ p.1)
        (((haarGL K).restrict S).prod (haarGL K)) :=
      hξ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have h2 : Continuous (fun p : AdelicGL2 (𝓞 K) K × AdelicGL2 (𝓞 K) K =>
        (starRingEnd ℂ) (f (p.1 * p.2) * F p.2)) :=
      Complex.continuous_conj.comp ((hfc.comp (continuous_fst.mul continuous_snd)).mul (hFc.comp continuous_snd))
    have h3 : Continuous (fun p : AdelicGL2 (𝓞 K) K × AdelicGL2 (𝓞 K) K =>
        ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det p.1) ^ (-s) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_detNorm_rpow (-s)).comp continuous_fst)
    exact (h1.mul h2.aestronglyMeasurable).mul h3.aestronglyMeasurable
  have hsliceJ : ∀ y z : AdelicGL2 (𝓞 K) K,
      J (z, y) = pairingIntegrand s ξ (fun g => f (g * y)) z * (starRingEnd ℂ) (F y) := by
    intro y z
    simp only [hJ, pairingIntegrand, map_mul]
    ring
  set c : ℝ := Real.sqrt ‖peterssonIntegral K s S ξ ξ‖ with hc
  have hslice_le : ∀ y : AdelicGL2 (𝓞 K) K, ∫ z in S, ‖J (z, y)‖ ∂(haarGL K) ≤
      ‖F y‖ * (c * Real.sqrt (detNorm y ^ s * ‖peterssonIntegral K s S f f‖)) := by
    intro y
    have hpt : ∀ z, ‖J (z, y)‖ = ‖F y‖ * ‖pairingIntegrand s ξ (fun g => f (g * y)) z‖ := by
      intro z
      rw [hsliceJ, norm_mul, Complex.norm_conj, mul_comm]
    simp only [hpt]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← norm_peterssonIntegral_translate_self hS hSs s hfΓ hfZ hχ y]
    exact integral_norm_pairingIntegrand_le hα hSs s hξ (hfy y)
  have hint : Integrable J (((haarGL K).restrict S).prod (haarGL K)) := by
    refine (integrable_prod_iff' hmeas).2 ⟨Filter.Eventually.of_forall fun y => ?_, ?_⟩
    · have h := (integrable_pairingIntegrand hα hSs s hξ (hfy y)).mul_const ((starRingEnd ℂ) (F y))
      exact h.congr (Filter.Eventually.of_forall fun z => (hsliceJ y z).symm)
    · have hdom : Integrable (fun y => ‖F y‖ * (c * Real.sqrt (detNorm y ^ s * ‖peterssonIntegral K s S f f‖)))
          (haarGL K) := by
        refine Continuous.integrable_of_hasCompactSupport ?_ (hFs.mono fun y hy h0 => hy (by simp [h0]))
        exact hFc.norm.mul (continuous_const.mul (Real.continuous_sqrt.comp
          ((continuous_detNorm_rpow s).mul continuous_const)))
      refine hdom.mono' (hmeas.norm.prod_swap).integral_prod_right' (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
      exact hslice_le y
  have hint' : Integrable (Function.uncurry fun (g y : AdelicGL2 (𝓞 K) K) =>
      ξ g * (starRingEnd ℂ) (f (g * 1 * y) * F y) *
        ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (-s) : ℝ) : ℂ))
      (((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S).prod (adelicGLHaar (Fin 2) (𝓞 K) K)) := by
    first | simpa only [mul_one] using hint | (simp only [mul_one]; exact hint)
  have hfub := peterssonIntegral_rightConv_eq_integral s S ξ f F 1 hint'
  simp only [mul_one] at hfub
  have hconj : ∀ y : AdelicGL2 (𝓞 K) K, F y * peterssonIntegral K s S (fun z => f (z * y)) ξ =
      (starRingEnd ℂ) ((starRingEnd ℂ) (F y) * peterssonIntegral K s S ξ (fun z => f (z * y))) := by
    intro y
    rw [map_mul, Complex.conj_conj, peterssonIntegral_comm_conj s S (fun z => f (z * y)) ξ]
  have hmeas_y : AEStronglyMeasurable
      (fun y => (starRingEnd ℂ) (F y) * peterssonIntegral K s S ξ (fun z => f (z * y))) (haarGL K) := by
    refine (hint.integral_prod_right).aestronglyMeasurable.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [peterssonIntegral_eq, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [hsliceJ y z]
    ring
  refine ⟨?_, ?_⟩
  · rw [peterssonIntegral_comm_conj, hfub, ← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => (hconj y).symm)
  · refine (Complex.continuous_conj.comp_aestronglyMeasurable hmeas_y).congr
      (Filter.Eventually.of_forall fun y => ?_)
    exact (hconj y).symm

private theorem tendsto_peterssonIntegral_rightConv [(haarGL K).IsMulRightInvariant] {S : Set (AdelicGL2 (𝓞 K) K)}
    {α β : ℝ} (hα : 0 < α) (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β)))
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {w : ℕ → AdelicGL2 (𝓞 K) K → ℂ} {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ}
    (hwc : ∀ n, Continuous (w n))
    (hwΓ : ∀ n (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), w n (globalPoints (𝓞 K) K γ * g) = w n g)
    (hwZ : ∀ n (x : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K), w n (centralScalar (𝓞 K) K x * g) = χ x * w n g)
    (hχ : ∀ x : (AdeleRing (𝓞 K) K)ˣ, ‖χ x‖ = ideleNorm K x ^ s)
    (hwy : ∀ n (y : AdelicGL2 (𝓞 K) K), MemLp (fun z => w n (z * y)) 2 ((haarGL K).restrict S))
    {B : ℝ} (hB : ∀ n, ‖peterssonIntegral K s S (w n) (w n)‖ ≤ B) {ξ : AdelicGL2 (𝓞 K) K → ℂ}
    (hξ : MemLp ξ 2 ((haarGL K).restrict S)) {F : AdelicGL2 (𝓞 K) K → ℂ} (hFc : Continuous F)
    (hFs : HasCompactSupport F)
    {Λ : AdelicGL2 (𝓞 K) K → ℂ} (hlim : ∀ y : AdelicGL2 (𝓞 K) K, F y ≠ 0 →
      Tendsto (fun n => peterssonIntegral K s S (fun z => w n (z * y)) ξ) atTop (𝓝 (Λ y))) :
    Tendsto (fun n => peterssonIntegral K s S (rightConv K (w n) F) ξ) atTop
      (𝓝 (∫ y, F y * Λ y ∂(haarGL K))) := by
  have hrepr := fun n => peterssonIntegral_rightConv_left hα hS hSs s (hwc n) (hwΓ n) (hwZ n) hχ (hwy n) hξ hFc hFs
  have hrw : (fun n => peterssonIntegral K s S (rightConv K (w n) F) ξ) =
      fun n => ∫ y, F y * peterssonIntegral K s S (fun z => w n (z * y)) ξ ∂(haarGL K) :=
    funext fun n => (hrepr n).1
  rw [hrw]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set c : ℝ := Real.sqrt ‖peterssonIntegral K s S ξ ξ‖ with hc
  have hdom : Integrable (fun y => ‖F y‖ * (Real.sqrt (detNorm y ^ s * B) * c)) (haarGL K) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (hFs.mono fun y hy h0 => hy (by simp [h0]))
    exact hFc.norm.mul ((Real.continuous_sqrt.comp ((continuous_detNorm_rpow s).mul continuous_const)).mul
      continuous_const)
  have h := tendsto_integral_of_dominated_convergence (μ := haarGL K)
    (F := fun n y => F y * peterssonIntegral K s S (fun z => w n (z * y)) ξ) (f := fun y => F y * Λ y)
    (fun y => ‖F y‖ * (Real.sqrt (detNorm y ^ s * B) * c)) (fun n => (hrepr n).2) hdom ?_ ?_
  · exact h
  · intro n
    refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_peterssonIntegral_le hα hSs s (hwy n y) hξ).trans ?_
    rw [norm_peterssonIntegral_translate_self hS hSs s (hwΓ n) (hwZ n) hχ y]
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left (hB n) (Real.rpow_nonneg (detNorm_pos y).le _)
  · refine Filter.Eventually.of_forall fun y => ?_
    by_cases hy : F y = 0
    · simp only [hy, zero_mul]
      exact tendsto_const_nhds
    · exact (hlim y hy).const_mul (F y)

private theorem tendsto_peterssonIntegral_rightConv_zero [(haarGL K).IsMulRightInvariant] {S : Set (AdelicGL2 (𝓞 K) K)}
    {α β : ℝ} (hα : 0 < α) (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β)))
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {w : ℕ → AdelicGL2 (𝓞 K) K → ℂ} {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ}
    (hwc : ∀ n, Continuous (w n))
    (hwΓ : ∀ n (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), w n (globalPoints (𝓞 K) K γ * g) = w n g)
    (hwZ : ∀ n (x : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K), w n (centralScalar (𝓞 K) K x * g) = χ x * w n g)
    (hχ : ∀ x : (AdeleRing (𝓞 K) K)ˣ, ‖χ x‖ = ideleNorm K x ^ s)
    (hwy : ∀ n (y : AdelicGL2 (𝓞 K) K), MemLp (fun z => w n (z * y)) 2 ((haarGL K).restrict S))
    {B : ℝ} (hB : ∀ n, ‖peterssonIntegral K s S (w n) (w n)‖ ≤ B) {ξ : AdelicGL2 (𝓞 K) K → ℂ}
    (hξ : MemLp ξ 2 ((haarGL K).restrict S)) {F : AdelicGL2 (𝓞 K) K → ℂ} (hFc : Continuous F)
    (hFs : HasCompactSupport F)
    (hlim : ∀ y : AdelicGL2 (𝓞 K) K, F y ≠ 0 →
      Tendsto (fun n => peterssonIntegral K s S (fun z => w n (z * y)) ξ) atTop (𝓝 0)) :
    Tendsto (fun n => peterssonIntegral K s S (rightConv K (w n) F) ξ) atTop (𝓝 0) := by
  have h := tendsto_peterssonIntegral_rightConv hα hS hSs s hwc hwΓ hwZ hχ hwy hB hξ hFc hFs
    (Λ := fun _ => (0 : ℂ)) hlim
  simpa using h

private theorem tendsto_peterssonIntegral_of_tendsto {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ} (hα : 0 < α)
    (hαβ : α < β) (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β)))
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {v : ℕ → AdelicGL2 (𝓞 K) K → ℂ} {δ₁ : AdelicGL2 (𝓞 K) K → ℂ}
    (hvc : ∀ n, Continuous (v n)) (_hδc : Continuous δ₁) {M : ℝ} (hM : ∀ n, ∀ g ∈ detSlab K α β, ‖v n g‖ ≤ M)
    (hpt : ∀ g, Tendsto (fun n => v n g) atTop (𝓝 (δ₁ g))) {ξ : AdelicGL2 (𝓞 K) K → ℂ}
    (hξ : MemLp ξ 2 ((haarGL K).restrict S)) :
    Tendsto (fun n => peterssonIntegral K s S (v n) ξ) atTop (𝓝 (peterssonIntegral K s S δ₁ ξ)) := by
  haveI := isFiniteMeasure_restrict_fd hα hαβ hS hSs
  have hξ1 : Integrable ξ ((haarGL K).restrict S) := hξ.integrable one_le_two
  have hbound : ∀ n, ∀ᵐ z ∂(haarGL K).restrict S,
      ‖pairingIntegrand s (v n) ξ z‖ ≤ |M| * max (α ^ (-s)) (β ^ (-s)) * ‖ξ z‖ := by
    intro n
    refine ae_restrict_of_ae_restrict_of_subset hSs ((ae_restrict_mem (measurableSet_detSlab α β)).mono fun z hz => ?_)
    have hw : 0 ≤ detNorm z ^ (-s) := Real.rpow_nonneg (detNorm_pos z).le _
    simp only [pairingIntegrand, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hw]
    calc ‖v n z‖ * ‖ξ z‖ * detNorm z ^ (-s) ≤ |M| * ‖ξ z‖ * max (α ^ (-s)) (β ^ (-s)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right ((hM n z hz).trans (le_abs_self M)) (norm_nonneg _))
            ((le_abs_self _).trans (by simpa using rpow_le_of_mem_detSlab hα (-s) hz)) hw (by positivity)
      _ = |M| * max (α ^ (-s)) (β ^ (-s)) * ‖ξ z‖ := by ring
  have hmeas : ∀ n, AEStronglyMeasurable (pairingIntegrand s (v n) ξ) ((haarGL K).restrict S) := fun n =>
    ((hvc n).aestronglyMeasurable.mul (Complex.continuous_conj.comp_aestronglyMeasurable hξ.aestronglyMeasurable)).mul
      (Complex.continuous_ofReal.comp (continuous_detNorm_rpow (-s))).aestronglyMeasurable
  simp only [peterssonIntegral_eq]
  refine tendsto_integral_of_dominated_convergence (fun z => |M| * max (α ^ (-s)) (β ^ (-s)) * ‖ξ z‖) hmeas
    (hξ1.norm.const_mul _) hbound (Filter.Eventually.of_forall fun z => ?_)
  simp only [pairingIntegrand]
  exact ((hpt z).mul tendsto_const_nhds).mul tendsto_const_nhds

private theorem peterssonIntegral_limit_eq_zero_of_tendsto {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ} (hα : 0 < α)
    (hαβ : α < β) (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β)))
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {v : ℕ → AdelicGL2 (𝓞 K) K → ℂ} {δ₁ : AdelicGL2 (𝓞 K) K → ℂ}
    (hvc : ∀ n, Continuous (v n)) (hδc : Continuous δ₁) {M : ℝ} (hM : ∀ n, ∀ g ∈ detSlab K α β, ‖v n g‖ ≤ M)
    (hpt : ∀ g, Tendsto (fun n => v n g) atTop (𝓝 (δ₁ g))) {ξ : AdelicGL2 (𝓞 K) K → ℂ}
    (hξ : MemLp ξ 2 ((haarGL K).restrict S))
    (hv : Tendsto (fun n => peterssonIntegral K s S (v n) ξ) atTop (𝓝 0)) :
    peterssonIntegral K s S δ₁ ξ = 0 := by
  exact tendsto_nhds_unique (tendsto_peterssonIntegral_of_tendsto hα hαβ hS hSs s hvc hδc hM hpt hξ) hv

private theorem peterssonIntegral_rightConv_eq_zero [(haarGL K).IsMulRightInvariant] {S : Set (AdelicGL2 (𝓞 K) K)}
    {α β : ℝ} (hα : 0 < α) (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β)))
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {f : AdelicGL2 (𝓞 K) K → ℂ} {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ} (hfc : Continuous f)
    (hfΓ : ∀ (γ : GL (Fin 2) K) (w : AdelicGL2 (𝓞 K) K), f (globalPoints (𝓞 K) K γ * w) = f w)
    (hfZ : ∀ (n : (AdeleRing (𝓞 K) K)ˣ) (w : AdelicGL2 (𝓞 K) K), f (centralScalar (𝓞 K) K n * w) = χ n * f w)
    (hχ : ∀ n : (AdeleRing (𝓞 K) K)ˣ, ‖χ n‖ = ideleNorm K n ^ s)
    (hfy : ∀ y : AdelicGL2 (𝓞 K) K, MemLp (fun z => f (z * y)) 2 ((haarGL K).restrict S))
    {ξ : AdelicGL2 (𝓞 K) K → ℂ} (hξ : MemLp ξ 2 ((haarGL K).restrict S)) {F : AdelicGL2 (𝓞 K) K → ℂ}
    (hFc : Continuous F) (hFs : HasCompactSupport F)
    (hzero : ∀ y : AdelicGL2 (𝓞 K) K, F y ≠ 0 → peterssonIntegral K s S (fun z => f (z * y)) ξ = 0) :
    peterssonIntegral K s S (rightConv K f F) ξ = 0 := by
  rw [(peterssonIntegral_rightConv_left hα hS hSs s hfc hfΓ hfZ hχ hfy hξ hFc hFs).1]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : F y = 0
  · simp [hy]
  · simp [hzero y hy]

private theorem peterssonIntegral_translate_left [(haarGL K).IsMulRightInvariant] {S : Set (AdelicGL2 (𝓞 K) K)}
    {α β : ℝ} (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β)))
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {f ξ : AdelicGL2 (𝓞 K) K → ℂ} {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ}
    (hfΓ : ∀ (γ : GL (Fin 2) K) (w : AdelicGL2 (𝓞 K) K), f (globalPoints (𝓞 K) K γ * w) = f w)
    (hfZ : ∀ (n : (AdeleRing (𝓞 K) K)ˣ) (w : AdelicGL2 (𝓞 K) K), f (centralScalar (𝓞 K) K n * w) = χ n * f w)
    (hξΓ : ∀ (γ : GL (Fin 2) K) (w : AdelicGL2 (𝓞 K) K), ξ (globalPoints (𝓞 K) K γ * w) = ξ w)
    (hξZ : ∀ (n : (AdeleRing (𝓞 K) K)ˣ) (w : AdelicGL2 (𝓞 K) K), ξ (centralScalar (𝓞 K) K n * w) = χ n * ξ w)
    (hχ : ∀ n : (AdeleRing (𝓞 K) K)ˣ, ‖χ n‖ = ideleNorm K n ^ s) (y : AdelicGL2 (𝓞 K) K) :
    peterssonIntegral K s S (fun z => f (z * y)) ξ =
      ((detNorm y ^ s : ℝ) : ℂ) * peterssonIntegral K s S f (fun z => ξ (z * y⁻¹)) := by
  have hξy : ξ = fun z => (fun u => ξ (u * y⁻¹)) (z * y) := by
    funext z
    simp only [mul_inv_cancel_right]
  conv_lhs => rw [hξy]
  have hξ'Γ : ∀ (γ : GL (Fin 2) K) (w : AdelicGL2 (𝓞 K) K),
      (fun u => ξ (u * y⁻¹)) (globalPoints (𝓞 K) K γ * w) = (fun u => ξ (u * y⁻¹)) w := by
    intro γ w
    simp only [mul_assoc, hξΓ]
  have hξ'Z : ∀ (n : (AdeleRing (𝓞 K) K)ˣ) (w : AdelicGL2 (𝓞 K) K),
      (fun u => ξ (u * y⁻¹)) (centralScalar (𝓞 K) K n * w) = χ n * (fun u => ξ (u * y⁻¹)) w := by
    intro n w
    simp only [mul_assoc, hξZ]
  exact peterssonIntegral_translate (y := fun u => ξ (u * y⁻¹)) hS hSs s hfΓ hfZ hξ'Γ hξ'Z hχ y

private theorem slabBounded_rightConv {φ : AdelicGL2 (𝓞 K) K → ℂ} (_hφc : Continuous φ) (hφb : SlabBounded K φ)
    {F : AdelicGL2 (𝓞 K) K → ℂ} (hFc : Continuous F) (hFs : HasCompactSupport F) :
    SlabBounded K (rightConv K φ F) := by
  intro a b ha
  obtain ⟨m, M, hm, hmM⟩ := exists_detSlab_of_isCompact K (C := tsupport F) hFs
  obtain ⟨C, hC⟩ := hφb (a * m) (b * M) (mul_pos ha hm)
  have hFint : Integrable F (haarGL K) := hFc.integrable_of_hasCompactSupport hFs
  refine ⟨|C| * ∫ y, ‖F y‖ ∂(haarGL K), fun g hg => ?_⟩
  rw [rightConv_apply]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg _) (hFint.norm.const_mul _)
    (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [norm_mul]
  by_cases hy : y ∈ tsupport F
  · refine mul_le_mul_of_nonneg_right ((hC (g * y) ?_).trans (le_abs_self C)) (norm_nonneg _)
    have hy' : detNorm y ∈ Set.Icc m M := hmM hy
    have hg' : detNorm g ∈ Set.Icc a b := hg
    change detNorm (g * y) ∈ Set.Icc (a * m) (b * M)
    rw [detNorm_mul]
    exact ⟨mul_le_mul hg'.1 hy'.1 hm.le (ha.le.trans hg'.1),
      mul_le_mul hg'.2 hy'.2 (detNorm_pos y).le (ha.le.trans (hg'.1.trans hg'.2))⟩
  · simp [image_eq_zero_of_notMem_tsupport hy]

private theorem exists_tendsto_of_norm_sub_le (s : ℝ) (S : Set (AdelicGL2 (𝓞 K) K)) {w : ℕ → AdelicGL2 (𝓞 K) K → ℂ}
    (hcauchy : ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ m n, n₀ ≤ m → n₀ ≤ n →
      ‖peterssonIntegral K s S (fun z => w m z - w n z) (fun z => w m z - w n z)‖ < η)
    {u : ℕ → ℂ} {A : ℝ} (hu : ∀ m n, ‖u m - u n‖ ≤
      A * Real.sqrt ‖peterssonIntegral K s S (fun z => w m z - w n z) (fun z => w m z - w n z)‖) :
    ∃ L : ℂ, Tendsto u atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  have hA : 0 < |A| + 1 := by positivity
  obtain ⟨n₀, hn₀⟩ := hcauchy ((ε / (|A| + 1)) ^ 2) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have h₁ := hu n n₀
  have h₂ : Real.sqrt ‖peterssonIntegral K s S (fun z => w n z - w n₀ z) (fun z => w n z - w n₀ z)‖ ≤
      ε / (|A| + 1) := by
    rw [show ε / (|A| + 1) = Real.sqrt ((ε / (|A| + 1)) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (hn₀ n n₀ hn le_rfl).le
  have h₃ : |A| * (ε / (|A| + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hA]
    nlinarith [abs_nonneg A]
  calc ‖u n - u n₀‖ ≤ A * Real.sqrt ‖peterssonIntegral K s S (fun z => w n z - w n₀ z) (fun z => w n z - w n₀ z)‖ :=
        h₁
    _ ≤ |A| * (ε / (|A| + 1)) :=
        mul_le_mul (le_abs_self A) h₂ (Real.sqrt_nonneg _) (abs_nonneg A)
    _ < ε := h₃

private theorem sub_laws {w : ℕ → AdelicGL2 (𝓞 K) K → ℂ} {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ}
    (hwΓ : ∀ n (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), w n (globalPoints (𝓞 K) K γ * g) = w n g)
    (hwZ : ∀ n (x : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K), w n (centralScalar (𝓞 K) K x * g) = χ x * w n g)
    (m n : ℕ) :
    (∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K),
        (fun z => w m z - w n z) (globalPoints (𝓞 K) K γ * g) = (fun z => w m z - w n z) g) ∧
      ∀ (x : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K),
        (fun z => w m z - w n z) (centralScalar (𝓞 K) K x * g) = χ x * (fun z => w m z - w n z) g := by
  refine ⟨fun γ g => ?_, fun x g => ?_⟩
  · simp only [hwΓ]
  · simp only [hwZ, mul_sub]

private theorem norm_term_sub_term_le [(haarGL K).IsMulRightInvariant] {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ}
    (hα : 0 < α) (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β)))
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {w : ℕ → AdelicGL2 (𝓞 K) K → ℂ} {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ}
    (hwΓ : ∀ n (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), w n (globalPoints (𝓞 K) K γ * g) = w n g)
    (hwZ : ∀ n (x : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K), w n (centralScalar (𝓞 K) K x * g) = χ x * w n g)
    (hχ : ∀ x : (AdeleRing (𝓞 K) K)ˣ, ‖χ x‖ = NumberField.TateGlobal.ideleNorm K x ^ s)
    (hwy : ∀ n (y : AdelicGL2 (𝓞 K) K), MemLp (fun z => w n (z * y)) 2 ((haarGL K).restrict S))
    {ξ : AdelicGL2 (𝓞 K) K → ℂ} (hξ : MemLp ξ 2 ((haarGL K).restrict S)) (y : AdelicGL2 (𝓞 K) K) (m n : ℕ) :
    ‖peterssonIntegral K s S (fun z => w m (z * y)) ξ - peterssonIntegral K s S (fun z => w n (z * y)) ξ‖ ≤
      Real.sqrt (detNorm y ^ s) * Real.sqrt ‖peterssonIntegral K s S ξ ξ‖ *
        Real.sqrt ‖peterssonIntegral K s S (fun z => w m z - w n z) (fun z => w m z - w n z)‖ := by
  obtain ⟨hdΓ, hdZ⟩ := sub_laws hwΓ hwZ m n
  have hdy : MemLp (fun z => w m (z * y) - w n (z * y)) 2 ((haarGL K).restrict S) := (hwy m y).sub (hwy n y)
  rw [← peterssonIntegral_sub_left hα hSs s (hwy m y) (hwy n y) hξ]
  refine (norm_peterssonIntegral_le hα hSs s hdy hξ).trans (le_of_eq ?_)
  rw [norm_peterssonIntegral_translate_self (f := fun z => w m z - w n z) hS hSs s hdΓ hdZ hχ y,
    Real.sqrt_mul (Real.rpow_nonneg (detNorm_pos y).le _)]
  ring

private theorem exists_tendsto_peterssonIntegral_translate [(haarGL K).IsMulRightInvariant]
    {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ} (hα : 0 < α)
    (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β))) (hSs : S ⊆ detSlab K α β)
    (s : ℝ) {w : ℕ → AdelicGL2 (𝓞 K) K → ℂ} {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ}
    (hwΓ : ∀ n (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), w n (globalPoints (𝓞 K) K γ * g) = w n g)
    (hwZ : ∀ n (x : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K), w n (centralScalar (𝓞 K) K x * g) = χ x * w n g)
    (hχ : ∀ x : (AdeleRing (𝓞 K) K)ˣ, ‖χ x‖ = NumberField.TateGlobal.ideleNorm K x ^ s)
    (hwy : ∀ n (y : AdelicGL2 (𝓞 K) K), MemLp (fun z => w n (z * y)) 2 ((haarGL K).restrict S))
    (hcauchy : ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ m n, n₀ ≤ m → n₀ ≤ n →
      ‖peterssonIntegral K s S (fun z => w m z - w n z) (fun z => w m z - w n z)‖ < η)
    {ξ : AdelicGL2 (𝓞 K) K → ℂ} (hξ : MemLp ξ 2 ((haarGL K).restrict S)) (y : AdelicGL2 (𝓞 K) K) :
    ∃ L : ℂ, Tendsto (fun n => peterssonIntegral K s S (fun z => w n (z * y)) ξ) atTop (𝓝 L) := by
  exact exists_tendsto_of_norm_sub_le s S hcauchy
    (A := Real.sqrt (detNorm y ^ s) * Real.sqrt ‖peterssonIntegral K s S ξ ξ‖)
    fun m n => norm_term_sub_term_le hα hS hSs s hwΓ hwZ hχ hwy hξ y m n

private theorem norm_limit_translate_le [(haarGL K).IsMulRightInvariant] {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ}
    (hα : 0 < α) (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β)))
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {w : ℕ → AdelicGL2 (𝓞 K) K → ℂ} {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ}
    (hwΓ : ∀ n (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), w n (globalPoints (𝓞 K) K γ * g) = w n g)
    (hwZ : ∀ n (x : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K), w n (centralScalar (𝓞 K) K x * g) = χ x * w n g)
    (hχ : ∀ x : (AdeleRing (𝓞 K) K)ˣ, ‖χ x‖ = NumberField.TateGlobal.ideleNorm K x ^ s)
    (hwy : ∀ n (y : AdelicGL2 (𝓞 K) K), MemLp (fun z => w n (z * y)) 2 ((haarGL K).restrict S))
    {B : ℝ} (hB : ∀ n, ‖peterssonIntegral K s S (w n) (w n)‖ ≤ B) {ξ : AdelicGL2 (𝓞 K) K → ℂ}
    (hξ : MemLp ξ 2 ((haarGL K).restrict S)) {y : AdelicGL2 (𝓞 K) K} {L : ℂ}
    (hL : Tendsto (fun n => peterssonIntegral K s S (fun z => w n (z * y)) ξ) atTop (𝓝 L)) :
    ‖L‖ ≤ Real.sqrt (detNorm y ^ s * B) * Real.sqrt ‖peterssonIntegral K s S ξ ξ‖ := by
  refine le_of_tendsto hL.norm (Filter.Eventually.of_forall fun n => ?_)
  refine (norm_peterssonIntegral_le hα hSs s (hwy n y) hξ).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  rw [norm_peterssonIntegral_translate_self hS hSs s (hwΓ n) (hwZ n) hχ y]
  exact mul_le_mul_of_nonneg_left (hB n) (Real.rpow_nonneg (detNorm_pos y).le _)

private theorem tendsto_peterssonIntegral_of_mem_span {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ} (hα : 0 < α)
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {w : ℕ → AdelicGL2 (𝓞 K) K → ℂ}
    (hwn : ∀ n, MemLp (w n) 2 ((haarGL K).restrict S)) {T : Set (AdelicGL2 (𝓞 K) K → ℂ)}
    (hTmem : ∀ t ∈ T, MemLp t 2 ((haarGL K).restrict S))
    (hT : ∀ t ∈ T, Tendsto (fun n => peterssonIntegral K s S (w n) t) atTop (𝓝 0)) {u : AdelicGL2 (𝓞 K) K → ℂ}
    (hu : u ∈ Submodule.span ℂ T) :
    MemLp u 2 ((haarGL K).restrict S) ∧ Tendsto (fun n => peterssonIntegral K s S (w n) u) atTop (𝓝 0) := by
  induction hu using Submodule.span_induction with
  | mem t ht => exact ⟨hTmem t ht, hT t ht⟩
  | zero =>
    refine ⟨MemLp.zero, ?_⟩
    have h : ∀ n, peterssonIntegral K s S (w n) 0 = 0 := fun n => by
      simp [peterssonIntegral_eq, pairingIntegrand]
    simp only [h]
    exact tendsto_const_nhds
  | add a b _ _ ha hb =>
    refine ⟨ha.1.add hb.1, ?_⟩
    have h : ∀ n, peterssonIntegral K s S (w n) (a + b) =
        peterssonIntegral K s S (w n) a + peterssonIntegral K s S (w n) b := fun n =>
      peterssonIntegral_add_right s S (integrable_pairingIntegrand hα hSs s (hwn n) ha.1)
        (integrable_pairingIntegrand hα hSs s (hwn n) hb.1)
    simp only [h]
    simpa using ha.2.add hb.2
  | smul r a _ ha =>
    refine ⟨ha.1.const_smul r, ?_⟩
    have h : ∀ n, peterssonIntegral K s S (w n) (r • a) = (starRingEnd ℂ) r * peterssonIntegral K s S (w n) a :=
      fun n => peterssonIntegral_smul_right s S r (w n) a
    simp only [h]
    simpa using ha.2.const_mul ((starRingEnd ℂ) r)

private theorem le_norm_limit_of_forall_le {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ} (hα : 0 < α)
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {w : ℕ → AdelicGL2 (𝓞 K) K → ℂ}
    (hwn : ∀ n, MemLp (w n) 2 ((haarGL K).restrict S)) {ξ : AdelicGL2 (𝓞 K) K → ℂ}
    (_hξ : MemLp ξ 2 ((haarGL K).restrict S)) {u : ℕ → AdelicGL2 (𝓞 K) K → ℂ}
    (hun : ∀ n, MemLp (u n) 2 ((haarGL K).restrict S))
    (hdecomp : ∀ n, w n = fun z => ξ z - u n z)
    (hu0 : ∀ m, Tendsto (fun n => peterssonIntegral K s S (w n) (u m)) atTop (𝓝 0))
    (hcauchy : ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ m n, n₀ ≤ m → n₀ ≤ n →
      ‖peterssonIntegral K s S (fun z => w m z - w n z) (fun z => w m z - w n z)‖ < η)
    {B : ℝ} (hB : ∀ n, ‖peterssonIntegral K s S (w n) (w n)‖ ≤ B) {c : ℝ}
    (hc : ∀ n, c ≤ ‖peterssonIntegral K s S (w n) (w n)‖) {L : ℂ}
    (hL : Tendsto (fun n => peterssonIntegral K s S (w n) ξ) atTop (𝓝 L)) : c ≤ ‖L‖ := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hξeq : ∀ n, ξ = w n + u n := fun n => by
    funext z
    rw [hdecomp n]
    simp
  have hsplit : ∀ n, peterssonIntegral K s S (w n) ξ =
      peterssonIntegral K s S (w n) (w n) + peterssonIntegral K s S (w n) (u n) := fun n => by
    conv_lhs => rw [hξeq n]
    exact peterssonIntegral_add_right s S (integrable_pairingIntegrand hα hSs s (hwn n) (hwn n))
      (integrable_pairingIntegrand hα hSs s (hwn n) (hun n))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set ε₁ : ℝ := ε / (2 * (Real.sqrt B + 1)) with hε₁
  have hε₁pos : 0 < ε₁ := by rw [hε₁]; positivity
  obtain ⟨n₀, hn₀⟩ := hcauchy (ε₁ ^ 2) (pow_pos hε₁pos 2)
  have hudiff : ∀ n, u n = u n₀ + fun z => w n₀ z - w n z := fun n => by
    funext z
    have h₁ := congrFun (hdecomp n) z
    have h₂ := congrFun (hdecomp n₀) z
    beta_reduce at h₁ h₂
    simp only [Pi.add_apply]
    linear_combination h₁ - h₂
  have hdiffmem : ∀ n, MemLp (fun z => w n₀ z - w n z) 2 ((haarGL K).restrict S) := fun n => (hwn n₀).sub (hwn n)
  have htail : ∀ᶠ n in atTop, ‖peterssonIntegral K s S (w n) (u n)‖ ≤ ε₁ + Real.sqrt B * ε₁ := by
    have hsmall : ∀ᶠ n in atTop, ‖peterssonIntegral K s S (w n) (u n₀)‖ ≤ ε₁ :=
      (hu0 n₀).norm.eventually (ge_mem_nhds (by simpa using hε₁pos))
    filter_upwards [hsmall, Filter.eventually_ge_atTop n₀] with n hn hnn₀
    have hrw : peterssonIntegral K s S (w n) (u n) =
        peterssonIntegral K s S (w n) (u n₀) + peterssonIntegral K s S (w n) (fun z => w n₀ z - w n z) := by
      conv_lhs => rw [hudiff n]
      exact peterssonIntegral_add_right s S (integrable_pairingIntegrand hα hSs s (hwn n) (hun n₀))
        (integrable_pairingIntegrand hα hSs s (hwn n) (hdiffmem n))
    have hcs : ‖peterssonIntegral K s S (w n) (fun z => w n₀ z - w n z)‖ ≤ Real.sqrt B * ε₁ := by
      refine (norm_peterssonIntegral_le hα hSs s (hwn n) (hdiffmem n)).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))
      · exact Real.sqrt_le_sqrt (hB n)
      · rw [show ε₁ = Real.sqrt (ε₁ ^ 2) from (Real.sqrt_sq hε₁pos.le).symm]
        exact Real.sqrt_le_sqrt (hn₀ n₀ n le_rfl hnn₀).le
    rw [hrw]
    exact (norm_add_le _ _).trans (add_le_add hn hcs)
  have hev : ∀ᶠ n in atTop, c - (ε₁ + Real.sqrt B * ε₁) ≤ ‖peterssonIntegral K s S (w n) ξ‖ := by
    filter_upwards [htail] with n hn
    have h₁ := hc n
    have h₂ : ‖peterssonIntegral K s S (w n) (w n)‖ ≤
        ‖peterssonIntegral K s S (w n) ξ‖ + ‖peterssonIntegral K s S (w n) (u n)‖ := by
      have := norm_sub_le (peterssonIntegral K s S (w n) ξ) (peterssonIntegral K s S (w n) (u n))
      rw [hsplit n] at this ⊢
      simpa using this
    linarith
  have hlim : c - (ε₁ + Real.sqrt B * ε₁) ≤ ‖L‖ := ge_of_tendsto hL.norm hev
  have herr : ε₁ + Real.sqrt B * ε₁ = ε / 2 := by
    have hne : Real.sqrt B + 1 ≠ 0 := by positivity
    rw [hε₁]
    field_simp
    ring
  linarith

private theorem limit_finEmbed_mul [(haarGL K).IsMulRightInvariant] {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ}
    (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β))) (hSs : S ⊆ detSlab K α β)
    (s : ℝ) {w : ℕ → AdelicGL2 (𝓞 K) K → ℂ} {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ}
    (hwΓ : ∀ n (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), w n (globalPoints (𝓞 K) K γ * g) = w n g)
    (hwZ : ∀ n (x : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K), w n (centralScalar (𝓞 K) K x * g) = χ x * w n g)
    (hχ : ∀ x : (AdeleRing (𝓞 K) K)ˣ, ‖χ x‖ = NumberField.TateGlobal.ideleNorm K x ^ s) {ξ : AdelicGL2 (𝓞 K) K → ℂ}
    (hξΓ : ∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), ξ (globalPoints (𝓞 K) K γ * g) = ξ g)
    (hξZ : ∀ (x : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K), ξ (centralScalar (𝓞 K) K x * g) = χ x * ξ g)
    {U : Subgroup (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K))}
    (hξU : ∀ u ∈ U, ∀ z : AdelicGL2 (𝓞 K) K, ξ (z * finEmbed (𝓞 K) K u) = ξ z) {Λ : AdelicGL2 (𝓞 K) K → ℂ}
    (hΛ : ∀ y, Tendsto (fun n => peterssonIntegral K s S (fun z => w n (z * y)) ξ) atTop (𝓝 (Λ y)))
    {u : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)} (hu : u ∈ U) (y₀ : AdelicGL2 (𝓞 K) K) :
    Λ (finEmbed (𝓞 K) K u * y₀) = ((detNorm (finEmbed (𝓞 K) K u) ^ s : ℝ) : ℂ) * Λ y₀ := by
  have htr : (fun z => ξ (z * (finEmbed (𝓞 K) K u * y₀)⁻¹)) = fun z => ξ (z * y₀⁻¹) := by
    funext z
    rw [_root_.mul_inv_rev, ← map_inv (finEmbed (𝓞 K) K) u, ← mul_assoc]
    exact hξU u⁻¹ (U.inv_mem hu) _
  have hterm : ∀ n, peterssonIntegral K s S (fun z => w n (z * (finEmbed (𝓞 K) K u * y₀))) ξ =
      ((detNorm (finEmbed (𝓞 K) K u) ^ s : ℝ) : ℂ) * peterssonIntegral K s S (fun z => w n (z * y₀)) ξ := by
    intro n
    rw [peterssonIntegral_translate_left hS hSs s (hwΓ n) (hwZ n) hξΓ hξZ hχ, htr,
      peterssonIntegral_translate_left hS hSs s (hwΓ n) (hwZ n) hξΓ hξZ hχ y₀, detNorm_mul, Real.mul_rpow
      (detNorm_pos _).le (detNorm_pos _).le]
    push_cast
    ring
  have h₁ := hΛ (finEmbed (𝓞 K) K u * y₀)
  simp only [hterm] at h₁
  exact tendsto_nhds_unique h₁ ((hΛ y₀).const_mul _)

private theorem exists_isCompact_norm_peterssonIntegral_sub_indicator_le {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ}
    (hα : 0 < α) (hSs : S ⊆ detSlab K α β) (s : ℝ) {ξ : AdelicGL2 (𝓞 K) K → ℂ}
    (hξ : MemLp ξ 2 ((haarGL K).restrict S)) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : Set (AdelicGL2 (𝓞 K) K), IsCompact C ∧
      ‖peterssonIntegral K s S (fun z => ξ z - C.indicator ξ z) (fun z => ξ z - C.indicator ξ z)‖ ≤ θ := by
  haveI := secondCountable_adelicGL2 K
  set h : AdelicGL2 (𝓞 K) K → ℝ := fun z => ‖ξ z‖ ^ 2 * detNorm z ^ (-s) with hh
  have hint : Integrable h ((haarGL K).restrict S) := integrable_norm_sq_weight hα hSs s hξ
  have hval : ∀ n : ℕ, ‖peterssonIntegral K s S (fun z => ξ z - (compactCovering (AdelicGL2 (𝓞 K) K) n).indicator ξ z)
      (fun z => ξ z - (compactCovering (AdelicGL2 (𝓞 K) K) n).indicator ξ z)‖ =
      ∫ z in S, (compactCovering (AdelicGL2 (𝓞 K) K) n)ᶜ.indicator h z ∂(haarGL K) := by
    intro n
    rw [norm_peterssonIntegral_self]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ compactCovering (AdelicGL2 (𝓞 K) K) n
    · simp [hz]
    · simp [hz, hh]
  have hlim : Tendsto (fun n : ℕ => ∫ z in S, (compactCovering (AdelicGL2 (𝓞 K) K) n)ᶜ.indicator h z ∂(haarGL K)) atTop
      (𝓝 (∫ z in S, (0 : ℝ) ∂(haarGL K))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖h z‖) (fun n => ?_) hint.norm (fun n => ?_) ?_
    · exact hint.aestronglyMeasurable.indicator
        (isCompact_compactCovering (AdelicGL2 (𝓞 K) K) n).isClosed.measurableSet.compl
    · exact Filter.Eventually.of_forall fun z => norm_indicator_le_norm_self h z
    · refine Filter.Eventually.of_forall fun z => ?_
      obtain ⟨n₀, hn₀⟩ := exists_mem_compactCovering z
      refine tendsto_atTop_of_eventually_const (i₀ := n₀) fun n hn => ?_
      exact Set.indicator_of_notMem
        (fun hz => (Set.mem_compl_iff _ _).1 hz (compactCovering_subset (AdelicGL2 (𝓞 K) K) hn hn₀)) _
  rw [integral_zero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (ge_mem_nhds hθ)).exists
  exact ⟨compactCovering (AdelicGL2 (𝓞 K) K) n, isCompact_compactCovering (AdelicGL2 (𝓞 K) K) n, (hval n).trans_le hn⟩

private theorem continuousAt_peterssonIntegral_translate_indicator {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ}
    (hα : 0 < α) (hSs : S ⊆ detSlab K α β) (s : ℝ) {f : AdelicGL2 (𝓞 K) K → ℂ} (hfc : Continuous f)
    {ξ : AdelicGL2 (𝓞 K) K → ℂ} (hξ : MemLp ξ 2 ((haarGL K).restrict S)) {C : Set (AdelicGL2 (𝓞 K) K)}
    (hC : IsCompact C) :
    ContinuousAt (fun y => peterssonIntegral K s S (fun z => f (z * y)) (C.indicator ξ)) 1 := by
  obtain ⟨V, hVc, hV⟩ := exists_compact_mem_nhds (1 : AdelicGL2 (𝓞 K) K)
  obtain ⟨M, hM⟩ := (hC.mul hVc).exists_bound_of_continuousOn hfc.continuousOn
  have hCfin : (haarGL K).restrict S C ≠ ⊤ :=
    ((Measure.le_iff'.1 Measure.restrict_le_self C).trans_lt hC.measure_lt_top).ne
  have hξC1 : Integrable (C.indicator ξ) ((haarGL K).restrict S) :=
    memLp_one_iff_integrable.1 ((hξ.indicator hC.isClosed.measurableSet).mono_exponent_of_measure_support_ne_top
      (fun z hz => Set.indicator_of_notMem hz ξ) hCfin one_le_two)
  have hξm : AEStronglyMeasurable (C.indicator ξ) ((haarGL K).restrict S) := hξC1.aestronglyMeasurable
  haveI := secondCountable_adelicGL2 K
  simp only [peterssonIntegral_eq]
  refine continuousAt_of_dominated (bound := fun z => |M| * max (α ^ (-s)) (β ^ (-s)) * ‖C.indicator ξ z‖) ?_ ?_
    (hξC1.norm.const_mul _) ?_
  · refine Filter.Eventually.of_forall fun y => ?_
    exact ((hfc.comp (continuous_mul_const y)).aestronglyMeasurable.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable hξm)).mul
      (Complex.continuous_ofReal.comp (continuous_detNorm_rpow (-s))).aestronglyMeasurable
  · refine Filter.eventually_of_mem hV fun y hy => ?_
    refine ae_restrict_of_ae_restrict_of_subset hSs ((ae_restrict_mem (measurableSet_detSlab α β)).mono fun z hz => ?_)
    have hw : 0 ≤ detNorm z ^ (-s) := Real.rpow_nonneg (detNorm_pos z).le _
    have hwle : detNorm z ^ (-s) ≤ max (α ^ (-s)) (β ^ (-s)) :=
      (le_abs_self _).trans (by simpa using rpow_le_of_mem_detSlab hα (-s) hz)
    simp only [pairingIntegrand, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hw]
    by_cases hzC : z ∈ C
    · rw [Set.indicator_of_mem hzC]
      have hfz : ‖f (z * y)‖ ≤ |M| := (hM (z * y) (Set.mul_mem_mul hzC hy)).trans (le_abs_self M)
      calc ‖f (z * y)‖ * ‖ξ z‖ * detNorm z ^ (-s) ≤ |M| * ‖ξ z‖ * max (α ^ (-s)) (β ^ (-s)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hfz (norm_nonneg _)) hwle hw (by positivity)
        _ = |M| * max (α ^ (-s)) (β ^ (-s)) * ‖ξ z‖ := by ring
    · rw [Set.indicator_of_notMem hzC]
      simp only [norm_zero, mul_zero, zero_mul]
      positivity
  · refine Filter.Eventually.of_forall fun z => ?_
    simp only [pairingIntegrand]
    exact (((hfc.comp (continuous_const.mul continuous_id)).mul continuous_const).mul continuous_const).continuousAt

private theorem norm_limit_sub_limit_le [(haarGL K).IsMulRightInvariant] {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ}
    (hα : 0 < α) (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β)))
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {w : ℕ → AdelicGL2 (𝓞 K) K → ℂ} {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ}
    (hwΓ : ∀ n (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), w n (globalPoints (𝓞 K) K γ * g) = w n g)
    (hwZ : ∀ n (x : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K), w n (centralScalar (𝓞 K) K x * g) = χ x * w n g)
    (hχ : ∀ x : (AdeleRing (𝓞 K) K)ˣ, ‖χ x‖ = NumberField.TateGlobal.ideleNorm K x ^ s)
    (hwy : ∀ n (y : AdelicGL2 (𝓞 K) K), MemLp (fun z => w n (z * y)) 2 ((haarGL K).restrict S))
    {B : ℝ} (hB : ∀ n, ‖peterssonIntegral K s S (w n) (w n)‖ ≤ B) {ξ₁ ξ₂ : AdelicGL2 (𝓞 K) K → ℂ}
    (hξ₁ : MemLp ξ₁ 2 ((haarGL K).restrict S)) (hξ₂ : MemLp ξ₂ 2 ((haarGL K).restrict S)) {y : AdelicGL2 (𝓞 K) K}
    {L₁ L₂ : ℂ} (hL₁ : Tendsto (fun n => peterssonIntegral K s S (fun z => w n (z * y)) ξ₁) atTop (𝓝 L₁))
    (hL₂ : Tendsto (fun n => peterssonIntegral K s S (fun z => w n (z * y)) ξ₂) atTop (𝓝 L₂)) :
    ‖L₁ - L₂‖ ≤ Real.sqrt (detNorm y ^ s * B) *
      Real.sqrt ‖peterssonIntegral K s S (fun z => ξ₁ z - ξ₂ z) (fun z => ξ₁ z - ξ₂ z)‖ := by
  have hd : MemLp (fun z => ξ₁ z - ξ₂ z) 2 ((haarGL K).restrict S) := hξ₁.sub hξ₂
  refine le_of_tendsto (hL₁.sub hL₂).norm (Filter.Eventually.of_forall fun n => ?_)
  rw [← peterssonIntegral_sub_right hα hSs s (hwy n y) hξ₁ hξ₂]
  refine (norm_peterssonIntegral_le hα hSs s (hwy n y) hd).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  rw [norm_peterssonIntegral_translate_self hS hSs s (hwΓ n) (hwZ n) hχ y]
  exact mul_le_mul_of_nonneg_left (hB n) (Real.rpow_nonneg (detNorm_pos y).le _)

private theorem norm_limit_sub_term_le [(haarGL K).IsMulRightInvariant] {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ}
    (hα : 0 < α) (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β)))
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {w : ℕ → AdelicGL2 (𝓞 K) K → ℂ} {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ}
    (hwΓ : ∀ n (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), w n (globalPoints (𝓞 K) K γ * g) = w n g)
    (hwZ : ∀ n (x : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K), w n (centralScalar (𝓞 K) K x * g) = χ x * w n g)
    (hχ : ∀ x : (AdeleRing (𝓞 K) K)ˣ, ‖χ x‖ = NumberField.TateGlobal.ideleNorm K x ^ s)
    (hwy : ∀ n (y : AdelicGL2 (𝓞 K) K), MemLp (fun z => w n (z * y)) 2 ((haarGL K).restrict S))
    {ξ : AdelicGL2 (𝓞 K) K → ℂ} (hξ : MemLp ξ 2 ((haarGL K).restrict S)) {η' : ℝ} {n₀ : ℕ}
    (hn₀ : ∀ m n, n₀ ≤ m → n₀ ≤ n →
      ‖peterssonIntegral K s S (fun z => w m z - w n z) (fun z => w m z - w n z)‖ < η')
    {y : AdelicGL2 (𝓞 K) K} {L : ℂ}
    (hL : Tendsto (fun n => peterssonIntegral K s S (fun z => w n (z * y)) ξ) atTop (𝓝 L)) {n : ℕ} (hn : n₀ ≤ n) :
    ‖L - peterssonIntegral K s S (fun z => w n (z * y)) ξ‖ ≤
      Real.sqrt (detNorm y ^ s) * Real.sqrt ‖peterssonIntegral K s S ξ ξ‖ * Real.sqrt η' := by
  refine le_of_tendsto (hL.sub_const _).norm ?_
  filter_upwards [Filter.eventually_ge_atTop n₀] with m hm
  refine (norm_term_sub_term_le hα hS hSs s hwΓ hwZ hχ hwy hξ y m n).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hn₀ m n hm hn).le) (by positivity)

private theorem exists_mem_nhds_forall_norm_limit_sub_le [(haarGL K).IsMulRightInvariant]
    {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ} (hα : 0 < α)
    (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β))) (hSs : S ⊆ detSlab K α β)
    (s : ℝ) {w : ℕ → AdelicGL2 (𝓞 K) K → ℂ} {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ} (hwc : ∀ n, Continuous (w n))
    (hwΓ : ∀ n (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), w n (globalPoints (𝓞 K) K γ * g) = w n g)
    (hwZ : ∀ n (x : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K), w n (centralScalar (𝓞 K) K x * g) = χ x * w n g)
    (hχ : ∀ x : (AdeleRing (𝓞 K) K)ˣ, ‖χ x‖ = NumberField.TateGlobal.ideleNorm K x ^ s)
    (hwy : ∀ n (y : AdelicGL2 (𝓞 K) K), MemLp (fun z => w n (z * y)) 2 ((haarGL K).restrict S))
    (hcauchy : ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ m n, n₀ ≤ m → n₀ ≤ n →
      ‖peterssonIntegral K s S (fun z => w m z - w n z) (fun z => w m z - w n z)‖ < η)
    {B : ℝ} (hB : ∀ n, ‖peterssonIntegral K s S (w n) (w n)‖ ≤ B) {ξ : AdelicGL2 (𝓞 K) K → ℂ}
    (hξ : MemLp ξ 2 ((haarGL K).restrict S)) {Λ : AdelicGL2 (𝓞 K) K → ℂ}
    (hΛ : ∀ y, Tendsto (fun n => peterssonIntegral K s S (fun z => w n (z * y)) ξ) atTop (𝓝 (Λ y))) {η : ℝ}
    (hη : 0 < η) : ∃ V ∈ 𝓝 (1 : AdelicGL2 (𝓞 K) K), ∀ a ∈ V, ‖Λ a - Λ 1‖ ≤ η := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hdet1 : detNorm (1 : AdelicGL2 (𝓞 K) K) = 1 := by
    have h := detNorm_mul (1 : AdelicGL2 (𝓞 K) K) 1
    rw [mul_one] at h
    exact mul_left_cancel₀ (detNorm_pos (1 : AdelicGL2 (𝓞 K) K)).ne' (h.symm.trans (mul_one _).symm)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = η / (12 * (Real.sqrt B + 1)) := ⟨_, rfl⟩
  have hθpos : 0 < θ := by rw [hθ]; exact div_pos hη (by positivity)
  have hθeq : Real.sqrt B * θ + θ = η / 12 := by
    have hne : Real.sqrt B + 1 ≠ 0 := by positivity
    rw [hθ]
    field_simp
  obtain ⟨C, hC, hCt⟩ := exists_isCompact_norm_peterssonIntegral_sub_indicator_le hα hSs s hξ (pow_pos hθpos 2)
  have hCt' : Real.sqrt ‖peterssonIntegral K s S (fun z => ξ z - C.indicator ξ z) (fun z => ξ z - C.indicator ξ z)‖ ≤
      θ := by
    rw [show θ = Real.sqrt (θ ^ 2) from (Real.sqrt_sq hθpos.le).symm]
    exact Real.sqrt_le_sqrt hCt
  have hξC : MemLp (C.indicator ξ) 2 ((haarGL K).restrict S) := hξ.indicator hC.isClosed.measurableSet
  choose Λc hΛc using fun y => exists_tendsto_peterssonIntegral_translate hα hS hSs s hwΓ hwZ hχ hwy hcauchy hξC y
  obtain ⟨mC, hmC⟩ : ∃ m : ℝ, m = Real.sqrt ‖peterssonIntegral K s S (C.indicator ξ) (C.indicator ξ)‖ := ⟨_, rfl⟩
  have hmC0 : 0 ≤ mC := hmC ▸ Real.sqrt_nonneg _
  have hmC1 : 0 < mC + 1 := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = η / (12 * (mC + 1)) := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by rw [hρ]; exact div_pos hη (by positivity)
  have hρeq : mC * ρ + ρ = η / 12 := by
    have hne : mC + 1 ≠ 0 := hmC1.ne'
    rw [hρ]
    field_simp
  obtain ⟨n₀, hn₀⟩ := hcauchy (ρ ^ 2) (pow_pos hρpos 2)
  have hsqρ : Real.sqrt (ρ ^ 2) = ρ := Real.sqrt_sq hρpos.le
  have hcont := continuousAt_peterssonIntegral_translate_indicator hα hSs s (hwc n₀) hξ hC
  have hV₁ : (fun y => peterssonIntegral K s S (fun z => w n₀ (z * y)) (C.indicator ξ)) ⁻¹'
      Metric.closedBall (peterssonIntegral K s S (fun z => w n₀ (z * 1)) (C.indicator ξ)) (η / 4) ∈
        𝓝 (1 : AdelicGL2 (𝓞 K) K) :=
    hcont.preimage_mem_nhds (Metric.closedBall_mem_nhds _ (by positivity))
  have hV₀ : (fun a => detNorm a ^ s) ⁻¹' Set.Iio 4 ∈ 𝓝 (1 : AdelicGL2 (𝓞 K) K) := by
    refine (continuous_detNorm_rpow s).continuousAt.preimage_mem_nhds ?_
    simp only [hdet1, Real.one_rpow]
    exact Iio_mem_nhds (by norm_num)
  refine ⟨_, Filter.inter_mem hV₀ hV₁, fun a ha => ?_⟩
  obtain ⟨ha₀, ha₁⟩ := ha
  have ha₀' : detNorm a ^ s < 4 := ha₀
  have hdeta : Real.sqrt (detNorm a ^ s) ≤ 2 := by
    rw [← h4]
    exact Real.sqrt_le_sqrt ha₀'.le
  have t₁ : ‖Λ a - Λc a‖ ≤ 2 * (Real.sqrt B * θ) := by
    refine (norm_limit_sub_limit_le hα hS hSs s hwΓ hwZ hχ hwy hB hξ hξC (hΛ a) (hΛc a)).trans ?_
    rw [Real.sqrt_mul (Real.rpow_nonneg (detNorm_pos a).le _)]
    calc Real.sqrt (detNorm a ^ s) * Real.sqrt B * Real.sqrt _ ≤ 2 * Real.sqrt B * θ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hdeta (Real.sqrt_nonneg _)) hCt' (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * (Real.sqrt B * θ) := by ring
  have t₅ : ‖Λ 1 - Λc 1‖ ≤ Real.sqrt B * θ := by
    refine (norm_limit_sub_limit_le hα hS hSs s hwΓ hwZ hχ hwy hB hξ hξC (hΛ 1) (hΛc 1)).trans ?_
    rw [hdet1, Real.one_rpow, one_mul]
    exact mul_le_mul_of_nonneg_left hCt' (Real.sqrt_nonneg _)
  have t₂ : ‖Λc a - peterssonIntegral K s S (fun z => w n₀ (z * a)) (C.indicator ξ)‖ ≤ 2 * (mC * ρ) := by
    refine (norm_limit_sub_term_le hα hS hSs s hwΓ hwZ hχ hwy hξC hn₀ (hΛc a) le_rfl).trans ?_
    rw [hsqρ, ← hmC]
    calc Real.sqrt (detNorm a ^ s) * mC * ρ ≤ 2 * mC * ρ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdeta hmC0) hρpos.le
      _ = 2 * (mC * ρ) := by ring
  have t₄ : ‖Λc 1 - peterssonIntegral K s S (fun z => w n₀ (z * 1)) (C.indicator ξ)‖ ≤ mC * ρ := by
    refine (norm_limit_sub_term_le hα hS hSs s hwΓ hwZ hχ hwy hξC hn₀ (hΛc 1) le_rfl).trans ?_
    rw [hsqρ, hdet1, Real.one_rpow, Real.sqrt_one, one_mul, ← hmC]
  have t₃ : ‖peterssonIntegral K s S (fun z => w n₀ (z * a)) (C.indicator ξ) -
      peterssonIntegral K s S (fun z => w n₀ (z * 1)) (C.indicator ξ)‖ ≤ η / 4 := by
    have h := ha₁
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm] at h
    exact h
  have hsplit : Λ a - Λ 1 = (Λ a - Λc a) + (Λc a - peterssonIntegral K s S (fun z => w n₀ (z * a)) (C.indicator ξ)) +
      (peterssonIntegral K s S (fun z => w n₀ (z * a)) (C.indicator ξ) -
        peterssonIntegral K s S (fun z => w n₀ (z * 1)) (C.indicator ξ)) -
      (Λc 1 - peterssonIntegral K s S (fun z => w n₀ (z * 1)) (C.indicator ξ)) - (Λ 1 - Λc 1) := by ring
  have hnorm : ‖Λ a - Λ 1‖ ≤ ‖Λ a - Λc a‖ +
      ‖Λc a - peterssonIntegral K s S (fun z => w n₀ (z * a)) (C.indicator ξ)‖ +
      ‖peterssonIntegral K s S (fun z => w n₀ (z * a)) (C.indicator ξ) -
        peterssonIntegral K s S (fun z => w n₀ (z * 1)) (C.indicator ξ)‖ +
      ‖Λc 1 - peterssonIntegral K s S (fun z => w n₀ (z * 1)) (C.indicator ξ)‖ + ‖Λ 1 - Λc 1‖ := by
    rw [hsplit]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
  have hθB : 0 ≤ Real.sqrt B * θ := by positivity
  have hmρ : 0 ≤ mC * ρ := by positivity
  linarith

private theorem exists_mem_nhds_forall_norm_rpow_mul_limit_sub_le [(haarGL K).IsMulRightInvariant]
    {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ} (hα : 0 < α)
    (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β))) (hSs : S ⊆ detSlab K α β)
    (s : ℝ) {w : ℕ → AdelicGL2 (𝓞 K) K → ℂ} {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ} (hwc : ∀ n, Continuous (w n))
    (hwΓ : ∀ n (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), w n (globalPoints (𝓞 K) K γ * g) = w n g)
    (hwZ : ∀ n (x : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K), w n (centralScalar (𝓞 K) K x * g) = χ x * w n g)
    (hχ : ∀ x : (AdeleRing (𝓞 K) K)ˣ, ‖χ x‖ = NumberField.TateGlobal.ideleNorm K x ^ s)
    (hwy : ∀ n (y : AdelicGL2 (𝓞 K) K), MemLp (fun z => w n (z * y)) 2 ((haarGL K).restrict S))
    (hcauchy : ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ m n, n₀ ≤ m → n₀ ≤ n →
      ‖peterssonIntegral K s S (fun z => w m z - w n z) (fun z => w m z - w n z)‖ < η)
    {B : ℝ} (hB : ∀ n, ‖peterssonIntegral K s S (w n) (w n)‖ ≤ B) {ξ : AdelicGL2 (𝓞 K) K → ℂ}
    (hξ : MemLp ξ 2 ((haarGL K).restrict S)) {Λ : AdelicGL2 (𝓞 K) K → ℂ}
    (hΛ : ∀ y, Tendsto (fun n => peterssonIntegral K s S (fun z => w n (z * y)) ξ) atTop (𝓝 (Λ y))) {c : ℝ}
    (hc : 0 < c) : ∃ V ∈ 𝓝 (1 : AdelicGL2 (𝓞 K) K), ∀ a ∈ V,
      ‖((detNorm a ^ (-s) : ℝ) : ℂ) * Λ a - Λ 1‖ ≤ c / 2 := by
  obtain ⟨V₁, hV₁, hV₁le⟩ := exists_mem_nhds_forall_norm_limit_sub_le hα hS hSs s hwc hwΓ hwZ hχ hwy hcauchy hB hξ hΛ
    (show (0 : ℝ) < c / 8 by positivity)
  have hdet1 : detNorm (1 : AdelicGL2 (𝓞 K) K) = 1 := by
    have h := detNorm_mul (1 : AdelicGL2 (𝓞 K) K) 1
    rw [mul_one] at h
    exact mul_left_cancel₀ (detNorm_pos (1 : AdelicGL2 (𝓞 K) K)).ne' (h.symm.trans (mul_one _).symm)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min 1 (c / (4 * (‖Λ 1‖ + 1))) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; exact lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := hδ ▸ min_le_left _ _
  have hδc : δ * ‖Λ 1‖ ≤ c / 4 := by
    have h1 : δ ≤ c / (4 * (‖Λ 1‖ + 1)) := hδ ▸ min_le_right _ _
    have h2 : 0 < ‖Λ 1‖ + 1 := by positivity
    calc δ * ‖Λ 1‖ ≤ c / (4 * (‖Λ 1‖ + 1)) * ‖Λ 1‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ c / (4 * (‖Λ 1‖ + 1)) * (‖Λ 1‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = c / 4 := by field_simp
  have hV₂ : (fun a => detNorm a ^ (-s)) ⁻¹' Metric.closedBall 1 δ ∈ 𝓝 (1 : AdelicGL2 (𝓞 K) K) := by
    refine (continuous_detNorm_rpow (-s)).continuousAt.preimage_mem_nhds ?_
    simp only [hdet1, Real.one_rpow]
    exact Metric.closedBall_mem_nhds _ hδpos
  refine ⟨_, Filter.inter_mem hV₁ hV₂, fun a ha => ?_⟩
  obtain ⟨ha₁, ha₂⟩ := ha
  have hclose : |detNorm a ^ (-s) - 1| ≤ δ := by
    have h : detNorm a ^ (-s) ∈ Metric.closedBall (1 : ℝ) δ := ha₂
    rwa [Metric.mem_closedBall, Real.dist_eq] at h
  have hw0 : 0 ≤ detNorm a ^ (-s) := Real.rpow_nonneg (detNorm_pos a).le _
  have hw2 : detNorm a ^ (-s) ≤ 2 := by
    have := (abs_le.1 hclose).2
    linarith
  have hΛa := hV₁le a ha₁
  have hsplit : ((detNorm a ^ (-s) : ℝ) : ℂ) * Λ a - Λ 1 =
      ((detNorm a ^ (-s) : ℝ) : ℂ) * (Λ a - Λ 1) + (((detNorm a ^ (-s) - 1 : ℝ) : ℂ)) * Λ 1 := by
    push_cast
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hw0, Real.norm_eq_abs]
  have h₁ : detNorm a ^ (-s) * ‖Λ a - Λ 1‖ ≤ 2 * (c / 8) :=
    mul_le_mul hw2 hΛa (norm_nonneg _) (by norm_num)
  have h₂ : |detNorm a ^ (-s) - 1| * ‖Λ 1‖ ≤ δ * ‖Λ 1‖ := mul_le_mul_of_nonneg_right hclose (norm_nonneg _)
  linarith

private theorem integral_mul_limit_ne_zero [(haarGL K).IsMulRightInvariant] {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ}
    (hα : 0 < α) (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β)))
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {w : ℕ → AdelicGL2 (𝓞 K) K → ℂ} {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ}
    (hwc : ∀ n, Continuous (w n))
    (hwΓ : ∀ n (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), w n (globalPoints (𝓞 K) K γ * g) = w n g)
    (hwZ : ∀ n (x : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K), w n (centralScalar (𝓞 K) K x * g) = χ x * w n g)
    (hχ : ∀ x : (AdeleRing (𝓞 K) K)ˣ, ‖χ x‖ = NumberField.TateGlobal.ideleNorm K x ^ s)
    (hwy : ∀ n (y : AdelicGL2 (𝓞 K) K), MemLp (fun z => w n (z * y)) 2 ((haarGL K).restrict S))
    {ξ : AdelicGL2 (𝓞 K) K → ℂ} (hξ : MemLp ξ 2 ((haarGL K).restrict S)) {Λ : AdelicGL2 (𝓞 K) K → ℂ}
    (hΛ : ∀ y, Tendsto (fun n => peterssonIntegral K s S (fun z => w n (z * y)) ξ) atTop (𝓝 (Λ y)))
    {U : Subgroup (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K))}
    (hΛU : ∀ u ∈ U, ∀ y₀, Λ (finEmbed (𝓞 K) K u * y₀) = ((detNorm (finEmbed (𝓞 K) K u) ^ s : ℝ) : ℂ) * Λ y₀)
    {c : ℝ} (hc : 0 < c) (hΛ1 : c ≤ ‖Λ 1‖) {V : Set (AdelicGL2 (𝓞 K) K)}
    (hV : ∀ a ∈ V, ‖((detNorm a ^ (-s) : ℝ) : ℂ) * Λ a - Λ 1‖ ≤ c / 2) {F : AdelicGL2 (𝓞 K) K → ℂ}
    (hFc : Continuous F) (hFs : HasCompactSupport F) (hFre : ∀ y, ∃ r : ℝ, 0 ≤ r ∧ F y = r) (hF1 : F 1 ≠ 0)
    (hFsupp : ∀ y, F y ≠ 0 → ∃ u ∈ U, (finEmbed (𝓞 K) K u)⁻¹ * y ∈ V) :
    ∫ y, F y * Λ y ∂(haarGL K) ≠ 0 := by
  have hFeq : ∀ y, F y = ((F y).re : ℂ) := fun y => by
    obtain ⟨r, -, hr⟩ := hFre y
    rw [hr, Complex.ofReal_re]
  have hFre0 : ∀ y, 0 ≤ (F y).re := fun y => by
    obtain ⟨r, hr0, hr⟩ := hFre y
    rw [hr, Complex.ofReal_re]
    exact hr0
  set ω : AdelicGL2 (𝓞 K) K → ℝ := fun y => (F y).re * detNorm y ^ s with hω
  have hωc : Continuous ω := (Complex.continuous_re.comp hFc).mul (continuous_detNorm_rpow s)
  have hωs : HasCompactSupport ω := hFs.mono fun y hy h0 => hy (by simp [hω, h0])
  have hωi : Integrable ω (haarGL K) := hωc.integrable_of_hasCompactSupport hωs
  have hω0 : ∀ y, 0 ≤ ω y := fun y => mul_nonneg (hFre0 y) (Real.rpow_nonneg (detNorm_pos y).le _)
  have hωpos : 0 < ∫ y, ω y ∂(haarGL K) := by
    refine (integral_pos_iff_support_of_nonneg hω0 hωi).2 ?_
    have hopen : IsOpen {y : AdelicGL2 (𝓞 K) K | F y ≠ 0} := isOpen_ne_fun hFc continuous_const
    refine lt_of_lt_of_le (hopen.measure_pos (μ := haarGL K) ⟨1, hF1⟩) (measure_mono fun y hy => ?_)
    have hy' : F y ≠ 0 := hy
    have hre : (F y).re ≠ 0 := fun h => hy' (by rw [hFeq y, h, Complex.ofReal_zero])
    refine Function.mem_support.2 ?_
    simp only [hω]
    exact mul_ne_zero hre (Real.rpow_pos_of_pos (detNorm_pos y) s).ne'
  have hpt : ∀ y, ‖F y * Λ y - ((ω y : ℝ) : ℂ) * Λ 1‖ ≤ c / 2 * ω y := by
    intro y
    by_cases hy : F y = 0
    · have hωy : ω y = 0 := by simp [hω, hy]
      simp [hy, hωy]
    obtain ⟨u, hu, haV⟩ := hFsupp y hy
    set a : AdelicGL2 (𝓞 K) K := (finEmbed (𝓞 K) K u)⁻¹ * y with ha
    have hya : y = finEmbed (𝓞 K) K u * a := by rw [ha, mul_inv_cancel_left]
    have hΛy : Λ y = ((detNorm (finEmbed (𝓞 K) K u) ^ s : ℝ) : ℂ) * Λ a := by
      conv_lhs => rw [hya]
      exact hΛU u hu a
    have hdety : detNorm y ^ s = detNorm (finEmbed (𝓞 K) K u) ^ s * detNorm a ^ s := by
      conv_lhs => rw [hya, detNorm_mul]
      exact Real.mul_rpow (detNorm_pos _).le (detNorm_pos _).le
    have hda : detNorm a ^ (-s) * detNorm a ^ s = 1 := by
      rw [Real.rpow_neg (detNorm_pos a).le]
      exact inv_mul_cancel₀ (Real.rpow_pos_of_pos (detNorm_pos a) s).ne'
    have hdetyC : ((detNorm y ^ s : ℝ) : ℂ) =
        ((detNorm (finEmbed (𝓞 K) K u) ^ s : ℝ) : ℂ) * ((detNorm a ^ s : ℝ) : ℂ) := by exact_mod_cast hdety
    have hdaC : ((detNorm a ^ (-s) : ℝ) : ℂ) * ((detNorm a ^ s : ℝ) : ℂ) = 1 := by exact_mod_cast hda
    have hkey : F y * Λ y - ((ω y : ℝ) : ℂ) * Λ 1 =
        ((ω y : ℝ) : ℂ) * (((detNorm a ^ (-s) : ℝ) : ℂ) * Λ a - Λ 1) := by
      rw [hΛy]
      conv_lhs => rw [hFeq y]
      simp only [hω, Complex.ofReal_mul]
      linear_combination (-(((F y).re : ℂ) * Λ a * ((detNorm (finEmbed (𝓞 K) K u) ^ s : ℝ) : ℂ))) * hdaC +
        (-(((F y).re : ℂ) * Λ a * ((detNorm a ^ (-s) : ℝ) : ℂ))) * hdetyC
    rw [hkey, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hω0 y), mul_comm]
    exact mul_le_mul_of_nonneg_right (hV a haV) (hω0 y)
  have hmeas : AEStronglyMeasurable (fun y => F y * Λ y) (haarGL K) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n =>
      (peterssonIntegral_rightConv_left hα hS hSs s (hwc n) (hwΓ n) (hwZ n) hχ (hwy n) hξ hFc hFs).2) ?_
    exact Filter.Eventually.of_forall fun y => (hΛ y).const_mul (F y)
  have hHc : Continuous fun y => ((ω y : ℝ) : ℂ) * Λ 1 := (Complex.continuous_ofReal.comp hωc).mul continuous_const
  have hHi : Integrable (fun y => ((ω y : ℝ) : ℂ) * Λ 1) (haarGL K) :=
    hHc.integrable_of_hasCompactSupport (hωs.mono fun y hy h0 => hy (by simp [h0]))
  have hdiff : Integrable (fun y => F y * Λ y - ((ω y : ℝ) : ℂ) * Λ 1) (haarGL K) :=
    (hωi.const_mul (c / 2)).mono' (hmeas.sub hHi.aestronglyMeasurable) (Filter.Eventually.of_forall hpt)
  have hGi : Integrable (fun y => F y * Λ y) (haarGL K) := by
    have h := hdiff.add hHi
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    simp
  have hH : ∫ y, ((ω y : ℝ) : ℂ) * Λ 1 ∂(haarGL K) = ((∫ y, ω y ∂(haarGL K) : ℝ) : ℂ) * Λ 1 := by
    rw [integral_mul_const, integral_complex_ofReal]
  have hest : ‖(∫ y, F y * Λ y ∂(haarGL K)) - ((∫ y, ω y ∂(haarGL K) : ℝ) : ℂ) * Λ 1‖ ≤
      c / 2 * ∫ y, ω y ∂(haarGL K) := by
    rw [← hH, ← integral_sub hGi hHi, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hωi.const_mul _) (Filter.Eventually.of_forall hpt)
  have hHnorm : ‖((∫ y, ω y ∂(haarGL K) : ℝ) : ℂ) * Λ 1‖ = (∫ y, ω y ∂(haarGL K)) * ‖Λ 1‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hωpos.le]
  have hlow : c * ∫ y, ω y ∂(haarGL K) ≤ ‖((∫ y, ω y ∂(haarGL K) : ℝ) : ℂ) * Λ 1‖ := by
    rw [hHnorm, mul_comm]
    exact mul_le_mul_of_nonneg_left hΛ1 hωpos.le
  intro h0
  rw [h0, zero_sub, norm_neg] at hest
  have hcω : 0 < c * ∫ y, ω y ∂(haarGL K) := mul_pos hc hωpos
  linarith

end LimitVector

open LimitVector

variable (K)
private def archMatOfEntries (E : Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K) :
    Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K) :=
  (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm.toRingHom.mapMatrix (Matrix.of E)

omit [NumberField K] in
private theorem archMatOfEntries_apply (E : Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K) (i j : Fin 2) :
    archMatOfEntries K E i j = (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (E i j) := rfl

omit [NumberField K] in
private theorem continuous_archMatOfEntries : Continuous (archMatOfEntries K) := by
  refine continuous_matrix fun i j => ?_
  exact (RightConvRegularity.continuous_symm_ringEquiv_mixedSpace K).comp
    ((continuous_apply j).comp (continuous_apply i))

private def entriesDet (E : Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K) : mixedEmbedding.mixedSpace K :=
  E 0 0 * E 1 1 - E 0 1 * E 1 0

omit [NumberField K] in
private theorem continuous_entriesDet : Continuous (entriesDet K) := by
  unfold entriesDet
  fun_prop

private def entriesInv (E : Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K) :
    Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K :=
  ![![E 1 1 * Ring.inverse (entriesDet K E), -(E 0 1 * Ring.inverse (entriesDet K E))],
    ![-(E 1 0 * Ring.inverse (entriesDet K E)), E 0 0 * Ring.inverse (entriesDet K E)]]

private def entriesUnits : Set (Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K) :=
  {E | entriesDet K E ∈ archUnits K}

private theorem isOpen_entriesUnits : IsOpen (entriesUnits K) :=
  (isOpen_archUnits K).preimage (continuous_entriesDet K)

private theorem continuousOn_entriesInv : ContinuousOn (entriesInv K) (entriesUnits K) := by
  have hinv : ContinuousOn (fun E => Ring.inverse (entriesDet K E)) (entriesUnits K) :=
    (continuousOn_ringInverse_archUnits K).comp (continuous_entriesDet K).continuousOn fun E hE => hE
  have h00 : Continuous fun E : Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K => E 0 0 :=
    (continuous_apply (0 : Fin 2)).comp (continuous_apply (0 : Fin 2))
  have h01 : Continuous fun E : Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K => E 0 1 :=
    (continuous_apply (1 : Fin 2)).comp (continuous_apply (0 : Fin 2))
  have h10 : Continuous fun E : Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K => E 1 0 :=
    (continuous_apply (0 : Fin 2)).comp (continuous_apply (1 : Fin 2))
  have h11 : Continuous fun E : Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K => E 1 1 :=
    (continuous_apply (1 : Fin 2)).comp (continuous_apply (1 : Fin 2))
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [entriesInv, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one]
  · exact h11.continuousOn.mul hinv
  · exact (h01.continuousOn.mul hinv).neg
  · exact (h10.continuousOn.mul hinv).neg
  · exact h00.continuousOn.mul hinv

omit [NumberField K] in
private theorem of_mul_of_entriesInv {E : Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K} (hE : E ∈ entriesUnits K) :
    Matrix.of E * Matrix.of (entriesInv K E) = 1 ∧ Matrix.of (entriesInv K E) * Matrix.of E = 1 := by
  have hu : entriesDet K E * Ring.inverse (entriesDet K E) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_of_mem_archUnits K hE)
  have hd : entriesDet K E = E 0 0 * E 1 1 - E 0 1 * E 1 0 := rfl
  refine ⟨Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩ <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, entriesInv, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, ite_true, ite_false,
      one_ne_zero, zero_ne_one]
  · linear_combination hu - Ring.inverse (entriesDet K E) * hd
  · ring1
  · ring1
  · linear_combination hu - Ring.inverse (entriesDet K E) * hd
  · linear_combination hu - Ring.inverse (entriesDet K E) * hd
  · ring1
  · ring1
  · linear_combination hu - Ring.inverse (entriesDet K E) * hd

private def archGLOfEntries (E : Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K) (hE : E ∈ entriesUnits K) :
    GL (Fin 2) (InfiniteAdeleRing K) where
  val := archMatOfEntries K E
  inv := archMatOfEntries K (entriesInv K E)
  val_inv := by
    unfold archMatOfEntries
    rw [← map_mul, (of_mul_of_entriesInv K hE).1, map_one]
  inv_val := by
    unfold archMatOfEntries
    rw [← map_mul, (of_mul_of_entriesInv K hE).2, map_one]

private theorem continuous_archGLOfEntries_restrict :
    Continuous fun E : entriesUnits K => archGLOfEntries K E.1 E.2 := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact (continuous_archMatOfEntries K).comp continuous_subtype_val
  · exact (continuous_archMatOfEntries K).comp (continuousOn_iff_continuous_domRestrict.1 (continuousOn_entriesInv K))

omit [NumberField K] in
private theorem archEntries_mem_entriesUnits (g : GL (Fin 2) (InfiniteAdeleRing K)) :
    archEntries K g ∈ entriesUnits K := by
  show IsUnit ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (entriesDet K (archEntries K g)))
  have hdet : (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (entriesDet K (archEntries K g))
      = Matrix.det (g : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K)) := by
    simp only [entriesDet, archEntries_apply, map_sub, map_mul, RingEquiv.symm_apply_apply, Matrix.det_fin_two]
  rw [hdet]
  exact (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit

omit [NumberField K] in
private theorem archGLOfEntries_archEntries (g : GL (Fin 2) (InfiniteAdeleRing K)) :
    archGLOfEntries K (archEntries K g) (archEntries_mem_entriesUnits K g) = g := by
  ext i j
  simp only [archGLOfEntries, archMatOfEntries_apply, archEntries_apply, RingEquiv.symm_apply_apply]

private noncomputable def archGLOfEntries' (E : Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K) :
    GL (Fin 2) (InfiniteAdeleRing K) :=
  if hE : E ∈ entriesUnits K then archGLOfEntries K E hE else 1

omit [NumberField K] in
private theorem archGLOfEntries'_archEntries (g : GL (Fin 2) (InfiniteAdeleRing K)) :
    archGLOfEntries' K (archEntries K g) = g := by
  rw [archGLOfEntries', dite_eq_left (archEntries_mem_entriesUnits K g), archGLOfEntries_archEntries]

private theorem continuousAt_archGLOfEntries' {E : Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K}
    (hE : E ∈ entriesUnits K) : ContinuousAt (archGLOfEntries' K) E := by
  have hcont : ContinuousOn (archGLOfEntries' K) (entriesUnits K) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_archGLOfEntries_restrict K).congr fun F => ?_
    simp only [Set.domRestrict_apply, archGLOfEntries', dite_eq_left F.2]
  exact hcont.continuousAt ((isOpen_entriesUnits K).mem_nhds hE)

private def archInsert (g : GL (Fin 2) (InfiniteAdeleRing K)) : AdelicGL2 (𝓞 K) K where
  val := SiegelVolume.infMat K (g : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K))
  inv := SiegelVolume.infMat K
    ((g⁻¹ : GL (Fin 2) (InfiniteAdeleRing K)) : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K))
  val_inv := by rw [← SiegelVolume.infMat_mul, Units.mul_inv, SiegelVolume.infMat_one]
  inv_val := by rw [← SiegelVolume.infMat_mul, Units.inv_mul, SiegelVolume.infMat_one]

private theorem continuous_infMat : Continuous (SiegelVolume.infMat K) := by
  refine continuous_matrix fun i j => ?_
  simp only [SiegelVolume.infMat]
  exact ((continuous_apply j).comp (continuous_apply i)).prodMk continuous_const

private theorem continuous_archInsert : Continuous (archInsert K) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact (continuous_infMat K).comp Units.continuous_val
  · exact (continuous_infMat K).comp Units.continuous_coe_inv

private theorem archInsert_one : archInsert K 1 = 1 := by
  ext : 1
  simp only [archInsert, Units.val_one, SiegelVolume.infMat_one]

private theorem archInsert_glArch_of_glFin_eq_one {a : AdelicGL2 (𝓞 K) K} (ha : glFin (𝓞 K) K a = 1) :
    archInsert K (glArch (𝓞 K) K a) = a := by
  ext : 1
  show SiegelVolume.infMat K ((glArch (𝓞 K) K a : GL (Fin 2) (InfiniteAdeleRing K)) :
      Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K)) = (a : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K))
  refine SiegelVolume.matrix_eq_of_arch_fin K ?_ ?_
  · rw [SiegelVolume.adeleArch_mapMatrix_infMat]
    rfl
  · rw [SiegelVolume.adeleFin_mapMatrix_infMat]
    have h := congrArg
      (fun g : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K) => (g : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K))) ha
    exact h.symm

private theorem exists_pos_forall_mem_of_mem_nhds_one {V : Set (AdelicGL2 (𝓞 K) K)}
    (hV : V ∈ 𝓝 (1 : AdelicGL2 (𝓞 K) K)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : AdelicGL2 (𝓞 K) K, glFin (𝓞 K) K a = 1 →
      dist (archEntries K (glArch (𝓞 K) K a)) (archEntries K 1) < ε → a ∈ V := by
  have h1 : archInsert K (archGLOfEntries' K (archEntries K 1)) = 1 := by
    rw [archGLOfEntries'_archEntries, archInsert_one]
  have hcont : ContinuousAt (fun E => archInsert K (archGLOfEntries' K E)) (archEntries K 1) :=
    (continuous_archInsert K).continuousAt.comp (continuousAt_archGLOfEntries' K (archEntries_mem_entriesUnits K 1))
  have hpre : (fun E => archInsert K (archGLOfEntries' K E)) ⁻¹' V ∈ 𝓝 (archEntries K 1) := by
    refine hcont.preimage_mem_nhds ?_
    rw [h1]
    exact hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
  refine ⟨ε, hε, fun a ha hdist => ?_⟩
  have hmem := hball hdist
  simp only [Set.mem_preimage, archGLOfEntries'_archEntries, archInsert_glArch_of_glFin_eq_one K ha] at hmem
  exact hmem

attribute [local instance] RightConvRegularity.instNG RightConvRegularity.instNS in
private theorem exists_archTestFactor_of_pos {ε : ℝ} (hε : 0 < ε) :
    ∃ fa : GL (Fin 2) (InfiniteAdeleRing K) → ℂ, IsArchTestFactor K fa ∧ (∀ g, ∃ r : ℝ, 0 ≤ r ∧ fa g = r) ∧
      fa 1 ≠ 0 ∧ ∀ g, fa g ≠ 0 → dist (archEntries K g) (archEntries K 1) < ε := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 (isOpen_entriesUnits K) _ (archEntries_mem_entriesUnits K 1)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min r ε / 2 := ⟨_, rfl⟩
  have hmin : 0 < min r ε := lt_min hr hε
  have hρpos : 0 < ρ := by rw [hρ]; exact half_pos hmin
  have hρr : ρ < r := by rw [hρ]; exact (half_lt_self hmin).trans_le (min_le_left _ _)
  have hρε : ρ < ε := by rw [hρ]; exact (half_lt_self hmin).trans_le (min_le_right _ _)
  let b : ContDiffBump (archEntries K 1) := ⟨ρ / 2, ρ, half_pos hρpos, half_lt_self hρpos⟩
  have hsupp : Function.support (⇑Complex.ofRealCLM ∘ ⇑b) ⊆ Function.support b := by
    intro E hE
    rw [Function.mem_support] at hE ⊢
    intro h0
    apply hE
    simp [h0]
  have htsupp : tsupport (⇑Complex.ofRealCLM ∘ ⇑b) ⊆ tsupport b := closure_mono hsupp
  have hc : HasCompactSupport (⇑Complex.ofRealCLM ∘ ⇑b) :=
    IsCompact.of_isClosed_subset b.hasCompactSupport isClosed_closure htsupp
  have hU : tsupport (⇑Complex.ofRealCLM ∘ ⇑b) ⊆ {E | IsUnit (Matrix.det (Matrix.of E))} := by
    refine htsupp.trans ?_
    rw [b.tsupport_eq]
    refine (Metric.closedBall_subset_ball (show b.rOut < r from hρr)).trans (hrU.trans fun E hE => ?_)
    have hE' : entriesDet K E ∈ archUnits K := hE
    simpa [entriesDet, Matrix.det_fin_two] using isUnit_of_mem_archUnits K hE'
  have hfa : IsArchTestFactor K fun g => (⇑Complex.ofRealCLM ∘ ⇑b) (archEntries K g) :=
    isArchTestFactor_of_contDiff_of_hasCompactSupport_of_tsupport_subset_isUnit_det K _
      (Complex.ofRealCLM.contDiff.comp b.contDiff) hc hU
  refine ⟨fun g => (⇑Complex.ofRealCLM ∘ ⇑b) (archEntries K g), hfa, fun g => ⟨b (archEntries K g), b.nonneg, ?_⟩,
    ?_, fun g hg => ?_⟩
  · simp
  · have h1 : b (archEntries K 1) = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    simp [h1]
  · have hb : b (archEntries K g) ≠ 0 := by
      intro h0
      apply hg
      simp [h0]
    have hmem : archEntries K g ∈ Function.support b := Function.mem_support.2 hb
    rw [b.support_eq, Metric.mem_ball] at hmem
    exact hmem.trans hρε

variable {K}
private theorem exists_isSmoothingKernel_of_mem_nhds_one {N : Ideal (𝓞 K)} (hN : N ≠ ⊥)
    {V : Set (AdelicGL2 (𝓞 K) K)} (hV : V ∈ 𝓝 (1 : AdelicGL2 (𝓞 K) K)) :
    ∃ F : AdelicGL2 (𝓞 K) K → ℂ, IsSmoothingKernel K N (finiteLevelOne (𝓞 K) K N) F ∧ Continuous F ∧
      HasCompactSupport F ∧ (∀ y, ∃ r : ℝ, 0 ≤ r ∧ F y = r) ∧ F 1 ≠ 0 ∧
        ∀ y, F y ≠ 0 → ∃ u ∈ finiteLevelOne (𝓞 K) K N, (finEmbed (𝓞 K) K u)⁻¹ * y ∈ V := by
  obtain ⟨ε, hε, hεV⟩ := exists_pos_forall_mem_of_mem_nhds_one K hV
  obtain ⟨fa, hfa, hfare, hfa1, hfasupp⟩ := exists_archTestFactor_of_pos K hε
  obtain ⟨F, hF⟩ : ∃ F : AdelicGL2 (𝓞 K) K → ℂ, F = fun y =>
      fa (glArch (𝓞 K) K y) * (if glFin (𝓞 K) K y ∈ finiteLevelOne (𝓞 K) K N then 1 else 0) := ⟨_, rfl⟩
  have hker : IsSmoothingKernel K N (finiteLevelOne (𝓞 K) K N) F := by
    unfold IsSmoothingKernel
    exact ⟨isOpen_finiteLevelOne (R := 𝓞 K) (K := K) (N := N) hN,
      isCompact_finiteLevelOne (R := 𝓞 K) (K := K) (N := N), le_rfl, fa, hfa, fun y => by rw [hF]⟩
  obtain ⟨hFc, hFs⟩ := continuous_and_hasCompactSupport_of_isFactorizableTestFn K F
    (isFactorizableTestFn_of_isSmoothingKernel K hker)
  refine ⟨F, hker, hFc, hFs, fun y => ?_, ?_, fun y hy => ?_⟩
  · obtain ⟨r, hr0, hr⟩ := hfare (glArch (𝓞 K) K y)
    by_cases hu : glFin (𝓞 K) K y ∈ finiteLevelOne (𝓞 K) K N
    · exact ⟨r, hr0, by simp [hF, hu, hr]⟩
    · exact ⟨0, le_rfl, by simp [hF, hu]⟩
  · have h1 : (1 : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)) ∈ finiteLevelOne (𝓞 K) K N := one_mem _
    simp only [hF, map_one, h1, ite_true, mul_one]
    exact hfa1
  · have hu : glFin (𝓞 K) K y ∈ finiteLevelOne (𝓞 K) K N := by
      by_contra hu
      exact hy (by simp [hF, hu])
    have hfay : fa (glArch (𝓞 K) K y) ≠ 0 := by
      intro h0
      exact hy (by simp [hF, h0])
    refine ⟨glFin (𝓞 K) K y, hu, hεV _ ?_ ?_⟩
    · rw [map_mul, map_inv, glFin_finEmbed, inv_mul_cancel]
    · rw [map_mul, map_inv, glArch_finEmbed, inv_one, one_mul]
      exact hfasupp _ hfay

attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.glBorel
  NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.borelSpace_glBorel
  NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar in
attribute [local instance] NumberField.AdelicHaar.borelSpace_glBorel NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar RightConvRegularity.instNG RightConvRegularity.instNS
theorem exists_smoothed_limit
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
    (horth : ∀ h : AdelicGL2 (𝓞 K) K, IsMatchVector K D ψ
          (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
          Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b (fun z => R.toFun (z * h)) →
      Tendsto (fun n => peterssonIntegral K s S (w n) (fun z => R.toFun (z * h))) atTop (𝓝 0))
    (hbelow : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖peterssonIntegral K s S (w n) (w n)‖) :
    ∃ δ : AdelicGL2 (𝓞 K) K → ℂ,
      (IsMatchVector K D ψ
          (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
          Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b (δ) ∧
          IsKfSmooth K (δ) ∧ IsArchRegular K (δ) ∧ SlabBounded K (δ) ∧
          (∀ y : AdelicGL2 (𝓞 K) K,
            MemLp (fun z => δ (z * y)) 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S)) ∧
          (∀ (y : AdelicGL2 (𝓞 K) K) (x : AdelicGL2 (𝓞 K) K → ℂ),
            x ∈ translateSpan K R.toFun ⊔ translateSpan K R'.toFun →
              peterssonIntegral K s S (fun z => δ (z * y)) (fun z => x (z * y)) =
                ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det y) ^ s : ℝ) : ℂ) *
                  peterssonIntegral K s S (δ) x) ∧
          (∀ y : AdelicGL2 (𝓞 K) K,
            peterssonIntegral K s S (fun z => δ (z * y)) (fun z => δ (z * y)) =
              ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det y) ^ s : ℝ) : ℂ) *
                peterssonIntegral K s S (δ) (δ)) ∧
          (∀ h : AdelicGL2 (𝓞 K) K, IsMatchVector K D ψ
          (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
          Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b (fun z => R.toFun (z * h)) →
            peterssonIntegral K s S (δ) (fun z => R.toFun (z * h)) = 0) ∧
          (∀ g₀ : AdelicGL2 (𝓞 K) K, ArchTorusSmooth K D ψ δ g₀)) ∧ δ ≠ 0 := by
  have _ := hexcR
  have _ := hexcR'
  have _ := hagree
  have _ := hlevel
  have _ := hadapted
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
  have hgenR : ∀ h : AdelicGL2 (𝓞 K) K,
      MemLp (fun z => R.toFun (z * h)) 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S) :=
    fun h => memLp_translate_of_cover hα hRc hRD hRΓ hRZ' hS hSs hcov h
  have hgenR' : ∀ h : AdelicGL2 (𝓞 K) K,
      MemLp (fun z => R'.toFun (z * h)) 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S) :=
    fun h => memLp_translate_of_cover hα hR'c hR'D hR'Γ hR'Z hS hSs hcov h
  have hξ : MemLp R'.toFun 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S) := by simpa using hgenR' 1
  have hχ : ∀ x : (AdeleRing (𝓞 K) K)ˣ, ‖centralValue R' x‖ = NumberField.TateGlobal.ideleNorm K x ^ s :=
    fun x => hs x
  have hN : Θ'.toRawCentral.level ≠ ⊥ := Θ'.toRawCentral.level_ne_bot
  have hwc : ∀ n, Continuous (w n) := fun n => (hw n).continuous
  have hwΓ : ∀ n (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), w n (globalPoints (𝓞 K) K γ * g) = w n g :=
    fun n => (hw n).left_invariant
  have hwZ : ∀ n (x : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K),
      w n (centralScalar (𝓞 K) K x * g) = centralValue R' x * w n g :=
    fun n x g => (hw n).central x g
  have hwsup : ∀ n, w n ∈ translateSpan K R.toFun ⊔ translateSpan K R'.toFun :=
    fun n => mem_sup_of_hspan D Θ Θ' R R' ψ exc (hspan n)
  have hwn : ∀ n, MemLp (w n) 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S) :=
    fun n => memLp_of_mem_sup hgenR hgenR' (hwsup n)
  have hwy : ∀ n (y : AdelicGL2 (𝓞 K) K),
      MemLp (fun z => w n (z * y)) 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S) :=
    fun n y => memLp_of_mem_sup hgenR hgenR' (comp_mul_right_mem_sup (hwsup n) y)
  obtain ⟨B, hB⟩ := exists_forall_norm_self_le hα hSs s hwn hcauchy
  obtain ⟨c, hc0, hcle⟩ := hbelow
  choose Λ hΛ using fun y => exists_tendsto_peterssonIntegral_translate hα hS hSs s hwΓ hwZ hχ hwy hcauchy hξ y
  choose u hu hdecomp using fun n => hspan n
  have hΛ1 : c ≤ ‖Λ 1‖ := by
    refine le_norm_limit_of_forall_le hα hSs s hwn hξ ?_ hdecomp ?_ hcauchy hB hcle ?_
    · intro n
      exact memLp_of_mem_sup hgenR hgenR'
        (Submodule.mem_sup_left (goodSpan_le_translateSpan K D ψ _ _ exc _ _ R.toFun (hu n)))
    · intro m
      refine (tendsto_peterssonIntegral_of_mem_span hα hSs s hwn ?_ ?_ (hu m)).2
      · rintro t ⟨⟨h, rfl⟩, -⟩
        exact hgenR h
      · rintro t ⟨⟨h, rfl⟩, hgood⟩
        exact horth h hgood
    · refine (hΛ 1).congr fun n => ?_
      simp only [mul_one]
  obtain ⟨V, hVnhds, hV⟩ :=
    exists_mem_nhds_forall_norm_rpow_mul_limit_sub_le hα hS hSs s hwc hwΓ hwZ hχ hwy hcauchy hB hξ hΛ hc0
  obtain ⟨F₁, hker₁, hF₁c, hF₁s, hF₁re, hF₁1, hF₁supp⟩ := exists_isSmoothingKernel_of_mem_nhds_one hN hVnhds
  have hξU : ∀ k ∈ finiteLevelOne (𝓞 K) K Θ'.toRawCentral.level, ∀ z : AdelicGL2 (𝓞 K) K,
      R'.toFun (z * finEmbed (𝓞 K) K k) = R'.toFun z := by
    intro k hk z
    exact R'.level_invariant z _ ⟨(finEmbed_mem_levelOne_iff (𝓞 K) K k).mpr hk,
      (mem_finiteAdelicGL2Subgroup_iff K _).mpr (glArch_finEmbed (𝓞 K) K k)⟩
  have hΛU : ∀ k ∈ finiteLevelOne (𝓞 K) K Θ'.toRawCentral.level, ∀ y₀ : AdelicGL2 (𝓞 K) K,
      Λ (finEmbed (𝓞 K) K k * y₀) = ((detNorm (finEmbed (𝓞 K) K k) ^ s : ℝ) : ℂ) * Λ y₀ :=
    fun k hk y₀ => limit_finEmbed_mul hS hSs s hwΓ hwZ hχ hR'Γ hR'Z hξU hΛ hk y₀
  have hint : ∫ y, F₁ y * Λ y ∂(adelicGLHaar (Fin 2) (𝓞 K) K) ≠ 0 :=
    integral_mul_limit_ne_zero hα hS hSs s hwc hwΓ hwZ hχ hwy hξ hΛ hΛU hc0 hΛ1 hV hF₁c hF₁s hF₁re hF₁1 hF₁supp
  obtain ⟨δ₁, hδ₁c, hδ₁M, hδ₁U, hδ₁kf, hunif, hδ₁b, hpt, -⟩ :=
    exists_slab_limit_rightConv D hcovN Θ Θ' hΘ R hR R' hR' s hs α β hα hαβ S hSs hS ψ hψ exc w hw hwsm hspan
      hcauchy hker₁
  obtain ⟨M, hM⟩ := hunif α β hα
  have hvc : ∀ n, Continuous (rightConv K (w n) F₁) :=
    fun n => (isMatchVector_rightConv D ψ hψ _ _ _ _ _ hker₁ (hw n) (hwsm n)).1.continuous
  have hδ₁R' : peterssonIntegral K s S δ₁ R'.toFun ≠ 0 := by
    have h₁ := tendsto_peterssonIntegral_of_tendsto hα hαβ hS hSs s hvc hδ₁c hM hpt hξ
    have h₂ := tendsto_peterssonIntegral_rightConv hα hS hSs s hwc hwΓ hwZ hχ hwy hB hξ hF₁c hF₁s fun y _ => hΛ y
    rw [tendsto_nhds_unique h₁ h₂]
    exact hint
  have hδ₁ne : ∃ g, δ₁ g ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hδ₁R'
    rw [show δ₁ = 0 from funext hall, peterssonIntegral_eq]
    simp [pairingIntegrand]
  have hδ₁Γ : ∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), δ₁ (globalPoints (𝓞 K) K γ * g) = δ₁ g :=
    hδ₁M.left_invariant
  have hδ₁Z : ∀ (x : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K),
      δ₁ (centralScalar (𝓞 K) K x * g) = centralValue R' x * δ₁ g :=
    fun x g => hδ₁M.central x g
  have hδ₁b' : SlabBounded K δ₁ := hδ₁b
  have hδ₁y : ∀ y : AdelicGL2 (𝓞 K) K,
      MemLp (fun z => δ₁ (z * y)) 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S) :=
    fun y => memLp_translate_of_slabBounded hα hαβ hS hSs hδ₁c hδ₁b' y
  have hRhΓ : ∀ h (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K),
      R.toFun (globalPoints (𝓞 K) K γ * g * h) = R.toFun (g * h) := by
    intro h γ g
    rw [mul_assoc]
    exact hRΓ γ (g * h)
  have hRhZ : ∀ h (x : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K),
      R.toFun (centralScalar (𝓞 K) K x * g * h) = centralValue R' x * R.toFun (g * h) := by
    intro h x g
    rw [mul_assoc]
    exact hRZ' x (g * h)
  have hgood_mul : ∀ (h y : AdelicGL2 (𝓞 K) K),
      IsMatchVector K D ψ (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
        Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b (fun z => R.toFun (z * h)) →
      glFin (𝓞 K) K y ∈ finiteLevelOne (𝓞 K) K Θ'.toRawCentral.level →
      IsMatchVector K D ψ (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
        Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b (fun z => R.toFun (z * (y⁻¹ * h))) := by
    intro h y hgood hy
    have hy' : glFin (𝓞 K) K y⁻¹ ∈ finiteLevelOne (𝓞 K) K Θ'.toRawCentral.level := by
      rw [map_inv]
      exact inv_mem hy
    have e : (fun z => R.toFun (z * (y⁻¹ * h))) = fun z => R.toFun (z * y⁻¹ * h) := by
      funext z
      rw [mul_assoc]
    rw [e]
    exact isMatchVector_mul_right_of_glFin_mem D ψ _ _ exc _ _ hgood y⁻¹ hy'
  have hδ₁orth : ∀ h : AdelicGL2 (𝓞 K) K,
      IsMatchVector K D ψ (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
        Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b (fun z => R.toFun (z * h)) →
      peterssonIntegral K s S δ₁ (fun z => R.toFun (z * h)) = 0 := by
    intro h hgood
    refine peterssonIntegral_limit_eq_zero_of_tendsto hα hαβ hS hSs s hvc hδ₁c hM hpt (hgenR h) ?_
    refine tendsto_peterssonIntegral_rightConv_zero hα hS hSs s hwc hwΓ hwZ hχ hwy hB (hgenR h) hF₁c hF₁s ?_
    intro y hy
    have hgood' := hgood_mul h y hgood (glFin_mem_of_ne_zero K hker₁ hy)
    have hterm : ∀ n, peterssonIntegral K s S (fun z => w n (z * y)) (fun z => R.toFun (z * h)) =
        ((detNorm y ^ s : ℝ) : ℂ) * peterssonIntegral K s S (w n) (fun z => R.toFun (z * (y⁻¹ * h))) := by
      intro n
      rw [peterssonIntegral_translate_left (ξ := fun z => R.toFun (z * h)) hS hSs s (hwΓ n) (hwZ n) (hRhΓ h)
        (hRhZ h) hχ y]
      simp only [mul_assoc]
    simp only [hterm]
    rw [show (0 : ℂ) = ((detNorm y ^ s : ℝ) : ℂ) * 0 from (mul_zero _).symm]
    exact (horth _ hgood').const_mul _
  have hlev : ∀ g : AdelicGL2 (𝓞 K) K, ∀ k ∈ levelOne (𝓞 K) K Θ'.toRawCentral.level ⊓ finiteAdelicGL2Subgroup K,
      δ₁ (g * k) = δ₁ g := by
    intro g k hk
    have hkfin : glFin (𝓞 K) K k ∈ finiteLevelOne (𝓞 K) K Θ'.toRawCentral.level := mem_levelOne_iff.mp hk.1
    have hk' : k = finEmbed (𝓞 K) K (glFin (𝓞 K) K k) := by
      apply eq_of_glArch_eq_of_glFin_eq
      · rw [glArch_finEmbed]
        exact (mem_finiteAdelicGL2Subgroup_iff K k).mp hk.2
      · rw [glFin_finEmbed]
    rw [hk']
    exact hδ₁U g _ hkfin
  obtain ⟨f, hfact, hlinv, hsupp, g₂, hg₂⟩ :=
    exists_isFactorizableTestFn_rightConv_ne_zero_of_levelOne_invariant K Θ'.toRawCentral.level hN δ₁ hδ₁c hδ₁ne
      hlev
  have hfne : ∃ x, f x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hg₂
    rw [rightConv_apply]
    simp [hall]
  have hker₂ : IsSmoothingKernel K Θ'.toRawCentral.level (finiteLevelOne (𝓞 K) K Θ'.toRawCentral.level) f :=
    isSmoothingKernel_of_levelOne_invariant K hN hfact hlinv hsupp hfne
  obtain ⟨hfc, hfs⟩ := continuous_and_hasCompactSupport_of_isFactorizableTestFn K f hfact
  obtain ⟨hδM, -, hδkf, hδreg⟩ := isMatchVector_rightConv D ψ hψ _ _ _ _ _ hker₂ hδ₁M hδ₁kf
  have hδb : SlabBounded K (rightConv K δ₁ f) := slabBounded_rightConv hδ₁c hδ₁b' hfc hfs
  have hδΓ : ∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K),
      rightConv K δ₁ f (globalPoints (𝓞 K) K γ * g) = rightConv K δ₁ f g :=
    hδM.left_invariant
  have hδZ : ∀ (x : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K),
      rightConv K δ₁ f (centralScalar (𝓞 K) K x * g) = centralValue R' x * rightConv K δ₁ f g :=
    fun x g => hδM.central x g
  refine ⟨rightConv K δ₁ f, ⟨hδM, hδkf, hδreg, hδb, fun y => ?_, fun y x hx => ?_, fun y => ?_, fun h hgood => ?_,
    fun g₀ => ?_⟩, fun h0 => hg₂ (congrFun h0 g₂)⟩
  · exact memLp_translate_of_slabBounded hα hαβ hS hSs hδM.continuous hδb y
  · have hxΓ : ∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), x (globalPoints (𝓞 K) K γ * g) = x g :=
      fun γ => apply_mul_eq_of_mem_sup (globalPoints (𝓞 K) K γ) (hRΓ γ) (hR'Γ γ) hx
    have hxZ : ∀ (n : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K),
        x (centralScalar (𝓞 K) K n * g) = centralValue R' n * x g :=
      fun n => apply_mul_of_mem_sup (centralScalar (𝓞 K) K n) (centralValue R' n) (hRZ' n) (hR'Z n) hx
    exact peterssonIntegral_translate hS hSs s hδΓ hδZ hxΓ hxZ hχ y
  · exact peterssonIntegral_translate hS hSs s hδΓ hδZ hδΓ hδZ hχ y
  · refine peterssonIntegral_rightConv_eq_zero hα hS hSs s hδ₁c hδ₁Γ hδ₁Z hχ hδ₁y (hgenR h) hfc hfs ?_
    intro y hy
    have hgood' := hgood_mul h y hgood (glFin_mem_of_ne_zero K hker₂ hy)
    rw [peterssonIntegral_translate_left (ξ := fun z => R.toFun (z * h)) hS hSs s hδ₁Γ hδ₁Z (hRhΓ h) (hRhZ h) hχ y]
    have key : peterssonIntegral K s S δ₁ (fun z => R.toFun (z * y⁻¹ * h)) = 0 := by
      have e : (fun z => R.toFun (z * y⁻¹ * h)) = fun z => R.toFun (z * (y⁻¹ * h)) := by
        funext z
        rw [mul_assoc]
      rw [e]
      exact hδ₁orth _ hgood'
    simp only [key, mul_zero]
  · exact archTorusSmooth_rightConv (K := K) D ψ hψ Θ'.toRawCentral.level hker₂ hδ₁c g₀

attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.isAddHaarMeasure_adelicAddHaar NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar NumberField.AdelicHaar.borelSpace_glBorel

private theorem glArch_unipotentGL2 (x : AdeleRing (𝓞 K) K) :
    glArch (𝓞 K) K (unipotentGL2 x) = unipotentGL2 x.1 := by
  ext i j
  rw [glArch_apply]
  fin_cases i <;> fin_cases j <;> simp [unipotentGL2_coe] <;> rfl

private theorem adelicGL2_eq_of_glArch_eq_of_glFin_eq {g g' : AdelicGL2 (𝓞 K) K}
    (ha : glArch (𝓞 K) K g = glArch (𝓞 K) K g') (hf : glFin (𝓞 K) K g = glFin (𝓞 K) K g') : g = g' := by
  ext i j
  refine Prod.ext ?_ ?_
  · have := congrArg
      (fun k : GL (Fin 2) (InfiniteAdeleRing K) => (k : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K)) i j) ha
    simpa only [glArch_apply] using this
  · have := congrArg
      (fun k : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K) => (k : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)) i j) hf
    simpa only [glFin_apply] using this

private noncomputable def finUnipotent (t : FiniteAdeleRing (𝓞 K) K) : AdelicGL2 (𝓞 K) K :=
  unipotentGL2 (((0 : InfiniteAdeleRing K), t) : AdeleRing (𝓞 K) K)

private theorem finUnipotent_mem (t : FiniteAdeleRing (𝓞 K) K) : finUnipotent t ∈ finiteAdelicGL2Subgroup K := by
  rw [mem_finiteAdelicGL2Subgroup_iff, finUnipotent]
  exact (glArch_unipotentGL2 (((0 : InfiniteAdeleRing K), t) : AdeleRing (𝓞 K) K)).trans
    unipotentGL2_zero

private theorem finUnipotent_neg_mul (t : FiniteAdeleRing (𝓞 K) K) : finUnipotent (-t) * finUnipotent t = 1 := by
  show unipotentGL2 (((0 : InfiniteAdeleRing K), -t) : AdeleRing (𝓞 K) K) *
      unipotentGL2 (((0 : InfiniteAdeleRing K), t) : AdeleRing (𝓞 K) K) = 1
  rw [← unipotentGL2_add, ← unipotentGL2_zero]
  congr 1
  exact Prod.ext (add_zero (0 : InfiniteAdeleRing K)) (neg_add_cancel t)

private theorem finUnipotent_mul_neg (t : FiniteAdeleRing (𝓞 K) K) : finUnipotent t * finUnipotent (-t) = 1 := by
  show unipotentGL2 (((0 : InfiniteAdeleRing K), t) : AdeleRing (𝓞 K) K) *
      unipotentGL2 (((0 : InfiniteAdeleRing K), -t) : AdeleRing (𝓞 K) K) = 1
  rw [← unipotentGL2_add, ← unipotentGL2_zero]
  congr 1
  exact Prod.ext (add_zero (0 : InfiniteAdeleRing K)) (add_neg_cancel t)

private theorem continuous_finUnipotent : Continuous (finUnipotent (K := K)) :=
  continuous_unipotentGL2.comp (continuous_const.prodMk continuous_id)

private theorem unipotentGL2_eq_mul_finUnipotent (x : AdeleRing (𝓞 K) K) :
    unipotentGL2 x =
      unipotentGL2 (R := AdeleRing (𝓞 K) K) (x.1, (0 : FiniteAdeleRing (𝓞 K) K)) * finUnipotent x.2 := by
  show unipotentGL2 x =
      unipotentGL2 (((x.1, (0 : FiniteAdeleRing (𝓞 K) K)) : AdeleRing (𝓞 K) K)) *
        unipotentGL2 (((0 : InfiniteAdeleRing K), x.2) : AdeleRing (𝓞 K) K)
  rw [← unipotentGL2_add]
  congr 1
  exact Prod.ext (add_zero x.1).symm (zero_add x.2).symm

private theorem mem_finiteAdelicGL2Subgroup_comm {u : AdelicGL2 (𝓞 K) K} (hu : u ∈ finiteAdelicGL2Subgroup K)
    (a : InfiniteAdeleRing K) :
    u * unipotentGL2 (R := AdeleRing (𝓞 K) K) (a, (0 : FiniteAdeleRing (𝓞 K) K)) =
      unipotentGL2 (R := AdeleRing (𝓞 K) K) (a, (0 : FiniteAdeleRing (𝓞 K) K)) * u := by
  rw [mem_finiteAdelicGL2Subgroup_iff] at hu
  refine adelicGL2_eq_of_glArch_eq_of_glFin_eq ?_ ?_
  · rw [map_mul, map_mul, hu, one_mul, mul_one]
  · rw [map_mul, map_mul]
    have h := glFin_unipotentGL2 (((a, (0 : FiniteAdeleRing (𝓞 K) K)) : AdeleRing (𝓞 K) K))
    rw [h]
    simp only [unipotentGL2_zero, one_mul, mul_one]

private theorem isKfSmooth_unipotentAverage {φ : AdelicGL2 (𝓞 K) K → ℂ} (hφsm : IsKfSmooth K φ)
    {B : AdeleRing (𝓞 K) K → ℂ} (hB : B ∈ NumberField.AdelicFourier.schwartzBruhat K) {Φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hΦ : ∀ h : AdelicGL2 (𝓞 K) K, Φ h = ∫ x, B x * φ (h * unipotentGL2 x) ∂(adelicAddHaar (𝓞 K) K)) :
    IsKfSmooth K Φ := by
  classical
  have hsupp : ∃ C : Set (FiniteAdeleRing (𝓞 K) K), IsCompact C ∧ ∀ x : AdeleRing (𝓞 K) K, x.2 ∉ C → B x = 0 := by
    refine Submodule.span_induction (p := fun f _ => ∃ C : Set (FiniteAdeleRing (𝓞 K) K), IsCompact C ∧
      ∀ x : AdeleRing (𝓞 K) K, x.2 ∉ C → f x = 0) ?_ ?_ ?_ ?_ hB
    · rintro f ⟨g, h, -, hcs, rfl⟩
      exact ⟨tsupport h, hcs, fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]⟩
    · exact ⟨∅, isCompact_empty, fun _ _ => rfl⟩
    · rintro f₁ f₂ - - ⟨C₁, hC₁, h₁⟩ ⟨C₂, hC₂, h₂⟩
      exact ⟨C₁ ∪ C₂, hC₁.union hC₂, fun x hx =>
        by simp [h₁ x fun h => hx (Set.mem_union_left _ h), h₂ x fun h => hx (Set.mem_union_right _ h)]⟩
    · rintro c f - ⟨C, hC, h⟩
      exact ⟨C, hC, fun x hx => by simp [h x hx]⟩
  obtain ⟨C, hC, hBC⟩ := hsupp
  rw [isKfSmooth_iff, FLT.SmoothVectors.isSmoothVector_iff_isOpen_stabilizer] at hφsm ⊢
  let cj : FiniteAdeleRing (𝓞 K) K × finiteAdelicGL2Subgroup K → finiteAdelicGL2Subgroup K := fun p =>
    ⟨finUnipotent (-p.1) * (p.2 : AdelicGL2 (𝓞 K) K) * finUnipotent p.1,
      mul_mem (mul_mem (finUnipotent_mem _) p.2.2) (finUnipotent_mem _)⟩
  have hcj : Continuous cj := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_finUnipotent.comp (continuous_neg.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).mul (continuous_finUnipotent.comp continuous_fst)
  have hW : IsOpen (cj ⁻¹' (MulAction.stabilizer (finiteAdelicGL2Subgroup K)
      (FLT.SmoothVectors.RightTranslationFn.mk φ) : Set (finiteAdelicGL2Subgroup K))) := hφsm.preimage hcj
  have hone : ∀ t : FiniteAdeleRing (𝓞 K) K, cj (t, 1) ∈ (MulAction.stabilizer (finiteAdelicGL2Subgroup K)
      (FLT.SmoothVectors.RightTranslationFn.mk φ) : Set (finiteAdelicGL2Subgroup K)) := by
    intro t
    have h1 : cj (t, 1) = 1 := Subtype.ext (by
      show finUnipotent (-t) * ((1 : finiteAdelicGL2Subgroup K) : AdelicGL2 (𝓞 K) K) * finUnipotent t = 1
      rw [OneMemClass.coe_one, mul_one, finUnipotent_neg_mul])
    rw [h1]
    exact (MulAction.stabilizer _ _).one_mem
  have hev : ∀ᶠ u : finiteAdelicGL2Subgroup K in 𝓝 1, ∀ t ∈ C, cj (t, u) ∈ (MulAction.stabilizer
      (finiteAdelicGL2Subgroup K) (FLT.SmoothVectors.RightTranslationFn.mk φ) : Set (finiteAdelicGL2Subgroup K)) := by
    refine hC.eventually_forall_of_forall_eventually (x₀ := (1 : finiteAdelicGL2Subgroup K))
      (P := fun u t => cj (t, u) ∈ (MulAction.stabilizer (finiteAdelicGL2Subgroup K)
        (FLT.SmoothVectors.RightTranslationFn.mk φ) : Set (finiteAdelicGL2Subgroup K))) fun t _ => ?_
    have hmem : ((1 : finiteAdelicGL2Subgroup K), t) ∈ Prod.swap ⁻¹' (cj ⁻¹' (MulAction.stabilizer
        (finiteAdelicGL2Subgroup K) (FLT.SmoothVectors.RightTranslationFn.mk φ) : Set (finiteAdelicGL2Subgroup K))) :=
      hone t
    exact (hW.preimage continuous_swap).mem_nhds hmem
  refine Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset hev fun u hu => ?_)
  show u ∈ MulAction.stabilizer (finiteAdelicGL2Subgroup K) (FLT.SmoothVectors.RightTranslationFn.mk Φ)
  refine MulAction.mem_stabilizer_iff.2 (FLT.SmoothVectors.RightTranslationFn.ext fun z => ?_)
  show Φ (z * (u : AdelicGL2 (𝓞 K) K)) = Φ z
  rw [hΦ, hΦ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show B x * φ (z * (u : AdelicGL2 (𝓞 K) K) * unipotentGL2 x) = B x * φ (z * unipotentGL2 x)
  by_cases hBx : B x = 0
  · rw [hBx, zero_mul, zero_mul]
  have hxC : x.2 ∈ C := by
    by_contra hx
    exact hBx (hBC x hx)
  have hfix := MulAction.mem_stabilizer_iff.1 (SetLike.mem_coe.1 (hu x.2 hxC))
  have hpt := congrArg (fun f => FLT.SmoothVectors.RightTranslationFn.toFun f (z * unipotentGL2 x)) hfix
  change φ (z * unipotentGL2 x * (finUnipotent (-x.2) * (u : AdelicGL2 (𝓞 K) K) * finUnipotent x.2)) =
    φ (z * unipotentGL2 x) at hpt
  rw [← hpt]
  congr 2
  rw [unipotentGL2_eq_mul_finUnipotent x]
  simp only [mul_assoc]
  rw [← mul_assoc (u : AdelicGL2 (𝓞 K) K), mem_finiteAdelicGL2Subgroup_comm u.2, mul_assoc,
    ← mul_assoc (finUnipotent x.2) (finUnipotent (-x.2)), finUnipotent_mul_neg, one_mul]

private theorem memLp_unipotentAverage {α β : ℝ} {S : Set (AdelicGL2 (𝓞 K) K)}
    (hSs : S ⊆ {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β})
    (hS : IsFundamentalDomain (globalPoints (𝓞 K) K).range S
      ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict
        {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β}))
    {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hφΓ : ∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), φ (globalPoints (𝓞 K) K γ * g) = φ g) (hφc : Continuous φ)
    (hφmem : ∀ y : AdelicGL2 (𝓞 K) K, MemLp (fun z => φ (z * y)) 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S))
    {B : AdeleRing (𝓞 K) K → ℂ} (hB : B ∈ NumberField.AdelicFourier.schwartzBruhat K) {Φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hΦ : ∀ h : AdelicGL2 (𝓞 K) K, Φ h = ∫ x, B x * φ (h * unipotentGL2 x) ∂(adelicAddHaar (𝓞 K) K))
    (y : AdelicGL2 (𝓞 K) K) : MemLp (fun z => Φ (z * y)) 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S) := by
  classical
  letI := adeleBorel (𝓞 K) K
  haveI : SecondCountableTopology (AdeleRing (𝓞 K) K) := NumberField.AdeleRing.secondCountableTopology K
  haveI : SecondCountableTopology (AdelicGL2 (𝓞 K) K) := secondCountableTopology_adelicGL2
  set μS : Measure (AdelicGL2 (𝓞 K) K) := (haarGL K).restrict S with hμS
  set μA : Measure (AdeleRing (𝓞 K) K) := adelicAddHaar (𝓞 K) K with hμA
  haveI : SFinite μA := by rw [hμA]; infer_instance
  haveI : SFinite μS := by rw [hμS]; infer_instance
  have hB_int : Integrable B μA := NumberField.AdelicFourier.integrable_of_mem_schwartzBruhat K μA hB
  set C : ℝ≥0∞ := eLpNorm (fun z => φ (z * y)) 2 μS with hC
  have hCfin : C ≠ ∞ := (hφmem y).eLpNorm_lt_top.ne
  have hnorm : ∀ t : AdeleRing (𝓞 K) K,
      ∫ w in S, ‖φ (w * (y * unipotentGL2 t))‖ ^ 2 ∂(haarGL K) = ∫ w in S, ‖φ (w * y)‖ ^ 2 ∂(haarGL K) := by
    intro t
    have hΓy : ∀ (γ : GL (Fin 2) K) (w : AdelicGL2 (𝓞 K) K), φ (globalPoints (𝓞 K) K γ * w * y) = φ (w * y) :=
      fun γ w => by rw [mul_assoc, hφΓ]
    have hdet : detNorm (y * unipotentGL2 t * y⁻¹) = 1 := by
      rw [detNorm_mul, detNorm_mul, detNorm_unipotentGL2, mul_one, detNorm_inv, mul_inv_cancel₀ (detNorm_pos y).ne']
    have h := setIntegral_norm_sq_comp_mul_right (φ := fun w => φ (w * y)) hΓy hS hSs hdet
    refine Eq.trans ?_ h
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    show ‖φ (w * (y * unipotentGL2 t))‖ ^ 2 = ‖φ (w * (y * unipotentGL2 t * y⁻¹) * y)‖ ^ 2
    rw [mul_assoc w, mul_assoc (y * unipotentGL2 t), inv_mul_cancel, mul_one]
  have hsame : ∀ t : AdeleRing (𝓞 K) K, eLpNorm (fun z => φ (z * (y * unipotentGL2 t))) 2 μS ≤ C := by
    intro t
    rw [hC, (hφmem (y * unipotentGL2 t)).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      (hφmem y).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    refine le_of_eq ?_
    congr 2
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [hμS]
    exact hnorm t
  have hfun : (fun z => Φ (z * y)) = fun z => ∫ t,
      B t * (fun (z : AdelicGL2 (𝓞 K) K) (t : AdeleRing (𝓞 K) K) => φ (z * (y * unipotentGL2 t))) z t ∂μA := by
    funext z
    simp only [hΦ, mul_assoc]
  rw [hfun]
  refine MeasureTheory.memLp_integral_mul hCfin ?_ hB_int (Filter.Eventually.of_forall hsame)
  exact (hφc.comp (continuous_fst.mul (continuous_const.mul (continuous_unipotentGL2.comp
    continuous_snd)))).measurable.aemeasurable

private theorem peterssonIntegral_unipotentAverage_covariant {α β : ℝ} (hα : 0 < α) (s : ℝ)
    {S : Set (AdelicGL2 (𝓞 K) K)}
    (hSs : S ⊆ {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β})
    (hS : IsFundamentalDomain (globalPoints (𝓞 K) K).range S
      ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict
        {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β}))
    {f f' φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hφΓ : ∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), φ (globalPoints (𝓞 K) K γ * g) = φ g) (hφc : Continuous φ)
    (hφmem : ∀ y : AdelicGL2 (𝓞 K) K, MemLp (fun z => φ (z * y)) 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S))
    (hgen : ∀ h : AdelicGL2 (𝓞 K) K, MemLp (fun z => f (z * h)) 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S))
    (hgen' : ∀ h : AdelicGL2 (𝓞 K) K, MemLp (fun z => f' (z * h)) 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S))
    (hφcov : ∀ (y : AdelicGL2 (𝓞 K) K) (x : AdelicGL2 (𝓞 K) K → ℂ), x ∈ translateSpan K f ⊔ translateSpan K f' →
      peterssonIntegral K s S (fun z => φ (z * y)) (fun z => x (z * y)) =
        ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det y) ^ s : ℝ) : ℂ) *
          peterssonIntegral K s S φ x)
    {B : AdeleRing (𝓞 K) K → ℂ} (hB : B ∈ NumberField.AdelicFourier.schwartzBruhat K) {Φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hΦ : ∀ h : AdelicGL2 (𝓞 K) K, Φ h = ∫ x, B x * φ (h * unipotentGL2 x) ∂(adelicAddHaar (𝓞 K) K))
    (y : AdelicGL2 (𝓞 K) K) (x : AdelicGL2 (𝓞 K) K → ℂ) (hx : x ∈ translateSpan K f ⊔ translateSpan K f') :
    peterssonIntegral K s S (fun z => Φ (z * y)) (fun z => x (z * y)) =
      ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det y) ^ s : ℝ) : ℂ) *
        peterssonIntegral K s S Φ x := by
  classical
  letI := adeleBorel (𝓞 K) K
  have hB_int : Integrable B (adelicAddHaar (𝓞 K) K) :=
    NumberField.AdelicFourier.integrable_of_mem_schwartzBruhat K _ hB
  have hxmem : MemLp x 2 ((haarGL K).restrict S) := CompactSlabComparison.memLp_of_mem_sup hgen hgen' hx
  have hxymem : MemLp (fun z => x (z * y)) 2 ((haarGL K).restrict S) :=
    CompactSlabComparison.memLp_of_mem_sup hgen hgen' (UnipotentAverage.translate_mem_sup hx y)
  have hΦ1 : peterssonIntegral K s S Φ x = peterssonIntegral K s S (fun z => Φ (z * 1)) x := by simp only [mul_one]
  rw [UnipotentAverage.peterssonIntegral_average hα s hSs hS hφΓ hφc hφmem hxymem hB_int hΦ y, hΦ1,
    UnipotentAverage.peterssonIntegral_average hα s hSs hS hφΓ hφc hφmem hxmem hB_int hΦ 1, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [one_mul]
  have hx' : (fun w => x (w * unipotentGL2 (-t))) ∈ translateSpan K f ⊔ translateSpan K f' :=
    UnipotentAverage.translate_mem_sup hx _
  have e1 : (fun z => x (z * (y * unipotentGL2 t) * unipotentGL2 (-t))) = fun z => x (z * y) := funext fun z => by
    show x (z * (y * unipotentGL2 t) * unipotentGL2 (-t)) = x (z * y)
    rw [mul_assoc z, mul_assoc y, ← unipotentGL2_add, add_neg_cancel, unipotentGL2_zero, mul_one]
  have e2 : (fun z => x (z * unipotentGL2 t * unipotentGL2 (-t))) = x := funext fun z => by
    show x (z * unipotentGL2 t * unipotentGL2 (-t)) = x z
    rw [mul_assoc, ← unipotentGL2_add, add_neg_cancel, unipotentGL2_zero, mul_one]
  have h1 : peterssonIntegral K s S (fun z => φ (z * (y * unipotentGL2 t)))
      (fun z => x (z * (y * unipotentGL2 t) * unipotentGL2 (-t))) = _ :=
    hφcov (y * unipotentGL2 t) (fun w => x (w * unipotentGL2 (-t))) hx'
  have h2 : peterssonIntegral K s S (fun z => φ (z * unipotentGL2 t))
      (fun z => x (z * unipotentGL2 t * unipotentGL2 (-t))) = _ :=
    hφcov (unipotentGL2 t) (fun w => x (w * unipotentGL2 (-t))) hx'
  rw [e1] at h1
  rw [e2] at h2
  have hdet1 : ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det (y * unipotentGL2 t)) ^ s : ℝ) : ℂ)
      = ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det y) ^ s : ℝ) : ℂ) := by
    show ((detNorm (y * unipotentGL2 t) ^ s : ℝ) : ℂ) = ((detNorm y ^ s : ℝ) : ℂ)
    rw [detNorm_mul, UnipotentAverage.detNorm_unipotentGL2, mul_one]
  have hdet2 :
      ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det (unipotentGL2 t)) ^ s : ℝ) : ℂ) = 1 := by
    show ((detNorm (unipotentGL2 t) ^ s : ℝ) : ℂ) = 1
    rw [UnipotentAverage.detNorm_unipotentGL2, Real.one_rpow, Complex.ofReal_one]
  rw [h1, h2, hdet1, hdet2, one_mul]
  ring

attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.isAddHaarMeasure_adelicAddHaar NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar NumberField.AdelicHaar.borelSpace_glBorel
theorem isMatchVector_unipotentAverage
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
    (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) (hψ : IsGlobalAddChar K ψ) (exc : Finset (HeightOneSpectrum (𝓞 K)))
    {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hφ : IsMatchVector K D ψ
          (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
          Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b φ)
    (hφsm : IsKfSmooth K φ) (hφb : SlabBounded K φ)
    (hφmem : ∀ y : AdelicGL2 (𝓞 K) K, MemLp (fun z => φ (z * y)) 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S))
    (hφcov : ∀ (y : AdelicGL2 (𝓞 K) K) (x : AdelicGL2 (𝓞 K) K → ℂ),
      x ∈ translateSpan K R.toFun ⊔ translateSpan K R'.toFun →
        peterssonIntegral K s S (fun z => φ (z * y)) (fun z => x (z * y)) =
          ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det y) ^ s : ℝ) : ℂ) *
            peterssonIntegral K s S φ x)
    (B : AdeleRing (𝓞 K) K → ℂ) (hB : StandardOutside K exc B)
    (Φ : AdelicGL2 (𝓞 K) K → ℂ)
    (hΦ : ∀ h : AdelicGL2 (𝓞 K) K, Φ h = (letI := adeleBorel (𝓞 K) K
        ∫ x, B x * φ (h * unipotentGL2 x) ∂(adelicAddHaar (𝓞 K) K))) :
    IsMatchVector K D ψ
          (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
          Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b Φ ∧
      IsKfSmooth K Φ ∧ SlabBounded K Φ ∧
      (∀ y : AdelicGL2 (𝓞 K) K, MemLp (fun z => Φ (z * y)) 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S)) ∧
      ∀ (y : AdelicGL2 (𝓞 K) K) (x : AdelicGL2 (𝓞 K) K → ℂ),
        x ∈ translateSpan K R.toFun ⊔ translateSpan K R'.toFun →
          peterssonIntegral K s S (fun z => Φ (z * y)) (fun z => x (z * y)) =
            ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det y) ^ s : ℝ) : ℂ) *
              peterssonIntegral K s S Φ x := by
  have _ := hΘ; have _ := hs; have _ := hαβ
  classical
  letI := adeleBorel (𝓞 K) K
  obtain ⟨hBsb, hBsupp, -⟩ := hB
  have hB_int : Integrable B (adelicAddHaar (𝓞 K) K) :=
    NumberField.AdelicFourier.integrable_of_mem_schwartzBruhat K _ hBsb
  have hφc : Continuous φ := hφ.continuous
  haveI : (haarGL K).IsMulRightInvariant := NumberField.AdelicHaar.isMulRightInvariant_adelicGLHaar K
  have hΦ' : ∀ h : AdelicGL2 (𝓞 K) K, Φ h = ∫ x, B x * φ (h * unipotentGL2 x) ∂(adelicAddHaar (𝓞 K) K) := hΦ
  have hmem : ∀ t : AdeleRing (𝓞 K) K, B t ≠ 0 →
      IsMatchVector K D ψ (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
        Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b (fun z => φ (z * unipotentGL2 t)) :=
    fun t ht => UnipotentAverage.isMatchVector_translate_unipotent_of_adapted D ψ _ _ exc _ _ hφ
      (adapted_of_mem_integralOutside Θ'.toRawCentral.level exc (hBsupp t ht))
  have hpt : ∀ (h h' : AdelicGL2 (𝓞 K) K) (c : ℂ),
      (∀ t, B t ≠ 0 → φ (h * unipotentGL2 t) = c * φ (h' * unipotentGL2 t)) → Φ h = c * Φ h' := by
    intro h h' c hc
    rw [hΦ' h, hΦ' h', ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : B t = 0
    · simp [ht]
    · simp only
      rw [hc t ht]
      ring
  have hWav := fun (α' : K) (g : AdelicGL2 (𝓞 K) K) =>
    UnipotentAverage.whittaker_average D hψ hφc hφb hB_int hΦ' α' g
  have hW : ∀ (α' : K) (g : AdelicGL2 (𝓞 K) K), whittakerCoefficient K (pinsOf K D) ψ Φ α' g
      = ∫ t, B t * whittakerCoefficient K (pinsOf K D) ψ (fun z => φ (z * unipotentGL2 t)) α' g
          ∂(adelicAddHaar (𝓞 K) K) := fun α' g => (hWav α' g).1
  have hWi : ∀ (α' : K) (g : AdelicGL2 (𝓞 K) K), Integrable
      (fun t => B t * whittakerCoefficient K (pinsOf K D) ψ (fun z => φ (z * unipotentGL2 t)) α' g)
      (adelicAddHaar (𝓞 K) K) := fun α' g => (hWav α' g).2
  have hlin : ∀ {ι : Type} (F : Finset ι) (pts : ι → AdelicGL2 (𝓞 K) K) (p g : AdelicGL2 (𝓞 K) K) (c : ℂ),
      (∀ t, B t ≠ 0 →
        (∑ i ∈ F, whittakerCoefficient K (pinsOf K D) ψ (fun z => φ (z * unipotentGL2 t)) 1 (pts i))
            + whittakerCoefficient K (pinsOf K D) ψ (fun z => φ (z * unipotentGL2 t)) 1 p
          = c * whittakerCoefficient K (pinsOf K D) ψ (fun z => φ (z * unipotentGL2 t)) 1 g) →
      (∑ i ∈ F, whittakerCoefficient K (pinsOf K D) ψ Φ 1 (pts i)) + whittakerCoefficient K (pinsOf K D) ψ Φ 1 p
        = c * whittakerCoefficient K (pinsOf K D) ψ Φ 1 g := by
    intro ι F pts p g c hc
    simp only [hW]
    rw [← integral_finsetSum F (fun i _ => hWi 1 (pts i)),
      ← integral_add (integrable_finsetSum F fun i _ => hWi 1 (pts i)) (hWi 1 p), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : B t = 0
    · simp [ht]
    · simp only
      rw [← Finset.mul_sum, ← mul_add, hc t ht]
      ring
  have hsc : ∀ (p g : AdelicGL2 (𝓞 K) K) (c : ℂ),
      (∀ t, B t ≠ 0 → whittakerCoefficient K (pinsOf K D) ψ (fun z => φ (z * unipotentGL2 t)) 1 p
          = c * whittakerCoefficient K (pinsOf K D) ψ (fun z => φ (z * unipotentGL2 t)) 1 g) →
      whittakerCoefficient K (pinsOf K D) ψ Φ 1 p = c * whittakerCoefficient K (pinsOf K D) ψ Φ 1 g := by
    intro p g c hc
    have h := hlin (∅ : Finset Unit) (fun _ => p) p g c (fun t ht => by rw [Finset.sum_empty, zero_add]; exact hc t ht)
    rwa [Finset.sum_empty, zero_add] at h
  have hΦc : Continuous Φ := by
    have hΦfun : Φ = fun h => ∫ t, B t * φ (h * unipotentGL2 t) ∂(adelicAddHaar (𝓞 K) K) := funext hΦ'
    rw [hΦfun, continuous_iff_continuousAt]
    intro h₀
    obtain ⟨M, hM⟩ := hφb (detNorm h₀ / 2) (2 * detNorm h₀) (half_pos (detNorm_pos h₀))
    have hd : 0 < detNorm h₀ := detNorm_pos h₀
    have hnhds : ∀ᶠ h in 𝓝 h₀, detNorm h ∈ Set.Icc (detNorm h₀ / 2) (2 * detNorm h₀) :=
      continuous_detNorm.continuousAt.eventually_mem (Icc_mem_nhds (half_lt_self hd) (lt_two_mul_self hd))
    haveI : SecondCountableTopology (AdeleRing (𝓞 K) K) := NumberField.AdeleRing.secondCountableTopology K
    haveI : SecondCountableTopology (AdelicGL2 (𝓞 K) K) := UnipotentAverage.secondCountableTopology_adelicGL2
    refine continuousAt_of_dominated (bound := fun t => ‖B t‖ * M) ?_ ?_ (hB_int.norm.mul_const M) ?_
    · refine Filter.Eventually.of_forall fun h => hB_int.aestronglyMeasurable.mul ?_
      exact (hφc.comp (continuous_const.mul continuous_unipotentGL2)).aestronglyMeasurable
    · refine hnhds.mono fun h hh => Filter.Eventually.of_forall fun t => ?_
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left (hM _ ?_) (norm_nonneg _)
      show detNorm (h * unipotentGL2 t) ∈ Set.Icc (detNorm h₀ / 2) (2 * detNorm h₀)
      rw [detNorm_mul, UnipotentAverage.detNorm_unipotentGL2, mul_one]
      exact hh
    · exact Filter.Eventually.of_forall fun t =>
        (continuous_const.mul (hφc.comp (continuous_mul_const (unipotentGL2 t)))).continuousAt
  have hΦb : SlabBounded K Φ := by
    intro lo hi hlo
    obtain ⟨M, hM⟩ := hφb lo hi hlo
    refine ⟨(∫ t, ‖B t‖ ∂(adelicAddHaar (𝓞 K) K)) * M, fun h hh => ?_⟩
    rw [hΦ' h]
    calc ‖∫ t, B t * φ (h * unipotentGL2 t) ∂(adelicAddHaar (𝓞 K) K)‖
        ≤ ∫ t, ‖B t‖ * M ∂(adelicAddHaar (𝓞 K) K) := by
          refine norm_integral_le_of_norm_le (hB_int.norm.mul_const M) (Filter.Eventually.of_forall fun t => ?_)
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left (hM _ ?_) (norm_nonneg _)
          show detNorm (h * unipotentGL2 t) ∈ Set.Icc lo hi
          rw [detNorm_mul, UnipotentAverage.detNorm_unipotentGL2, mul_one]
          exact hh
      _ = (∫ t, ‖B t‖ ∂(adelicAddHaar (𝓞 K) K)) * M := integral_mul_const M _
  have hcov : ∀ a b : ℝ, 0 < a → ∃ N : Finset (AdeleRing (𝓞 K) K)ˣ, IsCoveredBy D N (detSlab K a b) :=
    fun a b ha => let ⟨N, hN⟩ := hcovN a b ha; ⟨N, isCoveredBy_detSlab_of_forall hN⟩
  obtain ⟨hRΓ, hRZ, hRD⟩ := realization_laws R
  obtain ⟨hR'Γ, hR'Z, hR'D⟩ := realization_laws R'
  have hRc : Continuous R.toFun := hR
  have hR'c : Continuous R'.toFun := hR'
  have hgenR : ∀ h : AdelicGL2 (𝓞 K) K, MemLp (fun z => R.toFun (z * h)) 2 ((haarGL K).restrict S) :=
    fun h => memLp_translate_of_cover hα hRc hRD hRΓ hRZ hS hSs hcov h
  have hgenR' : ∀ h : AdelicGL2 (𝓞 K) K, MemLp (fun z => R'.toFun (z * h)) 2 ((haarGL K).restrict S) :=
    fun h => memLp_translate_of_cover hα hR'c hR'D hR'Γ hR'Z hS hSs hcov h
  refine ⟨?_, isKfSmooth_unipotentAverage hφsm hBsb hΦ', hΦb,
    fun y => memLp_unipotentAverage hSs hS hφ.left_invariant hφc hφmem hBsb hΦ' y,
    fun y x hx => peterssonIntegral_unipotentAverage_covariant hα s hSs hS hφ.left_invariant hφc hφmem hgenR hgenR'
      hφcov hBsb hΦ' y x hx⟩
  refine
    { left_invariant := fun γ h => (hpt (globalPoints (𝓞 K) K γ * h) h 1 fun t _ => by
        rw [one_mul, mul_assoc, hφ.left_invariant]).trans (one_mul _)
      continuous := hΦc
      off_exc_invariant := fun v hv k hk h => (hpt (h * finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v k)) h 1 fun t ht => by
        rw [one_mul]
        exact (hmem t ht).off_exc_invariant v hv k hk h).trans (one_mul _)
      central := fun x h => hpt (centralScalar (𝓞 K) K x * h) h _ fun t _ => by rw [mul_assoc]; exact hφ.central x _
      integrable := fun α' g => whittakerCoefficientIntegrable_of_continuous D hψ hΦc α' g
      cusp := ?_
      hecke := ?_
      central_hecke := ?_ }
  ·
    intro g
    rw [← whittakerCoefficient_zero_eq_constantTerm K (pinsOf K D) ψ Φ g, hW 0 g]
    have hz : ∀ t, B t * whittakerCoefficient K (pinsOf K D) ψ (fun z => φ (z * unipotentGL2 t)) 0 g = 0 := by
      intro t
      by_cases ht : B t = 0
      · simp [ht]
      · rw [whittakerCoefficient_zero_eq_constantTerm K (pinsOf K D) ψ _ g, (hmem t ht).cusp g, mul_zero]
    simp only [hz, integral_zero]
  ·
    intro v hv g
    haveI := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
    letI : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype]
    refine hlin Finset.univ _ _ g _ fun t ht => ?_
    have e := (hmem t ht).hecke v hv g
    rwa [finsum_eq_sum_of_fintype] at e
  ·
    intro v hv ϖ hϖ0 hgen g
    exact hsc _ g _ fun t ht => (hmem t ht).central_hecke v hv ϖ hϖ0 hgen g

attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.isAddHaarMeasure_adelicAddHaar NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar NumberField.AdelicHaar.borelSpace_glBorel
theorem peterssonIntegral_unipotentAverage_eq_zero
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
    (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) (hψ : IsGlobalAddChar K ψ) (exc : Finset (HeightOneSpectrum (𝓞 K)))
    {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hφ : IsMatchVector K D ψ
          (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
          Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b φ)
    (hφb : SlabBounded K φ)
    (hφmem : ∀ y : AdelicGL2 (𝓞 K) K, MemLp (fun z => φ (z * y)) 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S))
    (hφcov : ∀ (y : AdelicGL2 (𝓞 K) K) (x : AdelicGL2 (𝓞 K) K → ℂ),
      x ∈ translateSpan K R.toFun ⊔ translateSpan K R'.toFun →
        peterssonIntegral K s S (fun z => φ (z * y)) (fun z => x (z * y)) =
          ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det y) ^ s : ℝ) : ℂ) *
            peterssonIntegral K s S φ x)
    (hφorth : ∀ h : AdelicGL2 (𝓞 K) K, IsMatchVector K D ψ
          (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
          Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b (fun z => R.toFun (z * h)) →
      peterssonIntegral K s S φ (fun z => R.toFun (z * h)) = 0)
    (B : AdeleRing (𝓞 K) K → ℂ) (hB : StandardOutside K exc B)
    (Φ : AdelicGL2 (𝓞 K) K → ℂ)
    (hΦ : ∀ h : AdelicGL2 (𝓞 K) K, Φ h = (letI := adeleBorel (𝓞 K) K
        ∫ x, B x * φ (h * unipotentGL2 x) ∂(adelicAddHaar (𝓞 K) K))) :
    ∀ h : AdelicGL2 (𝓞 K) K, IsMatchVector K D ψ
          (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
          Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b (fun z => R.toFun (z * h)) →
      peterssonIntegral K s S Φ (fun z => R.toFun (z * h)) = 0 := by
  have _ := hΘ; have _ := hR'; have _ := hs; have _ := hαβ; have _ := hψ; have _ := hφb
  classical
  intro h hh
  letI := adeleBorel (𝓞 K) K
  haveI : (haarGL K).IsMulRightInvariant := NumberField.AdelicHaar.isMulRightInvariant_adelicGLHaar K
  haveI : SecondCountableTopology (AdeleRing (𝓞 K) K) := NumberField.AdeleRing.secondCountableTopology K
  haveI : SecondCountableTopology (AdelicGL2 (𝓞 K) K) := UnipotentAverage.secondCountableTopology_adelicGL2
  obtain ⟨hBsb, hBsupp, -⟩ := hB
  set μA : Measure (AdeleRing (𝓞 K) K) := adelicAddHaar (𝓞 K) K with hμA
  set μS : Measure (AdelicGL2 (𝓞 K) K) := (haarGL K).restrict S with hμS
  haveI : SFinite μA := by rw [hμA]; infer_instance
  haveI : SFinite μS := by rw [hμS]; infer_instance
  set Rh : AdelicGL2 (𝓞 K) K → ℂ := fun z => R.toFun (z * h) with hRh_def
  obtain ⟨hRΓ, hRZ, hRD⟩ := realization_laws R
  have hRc : Continuous R.toFun := hR
  have hcov : ∀ a b : ℝ, 0 < a → ∃ N : Finset (AdeleRing (𝓞 K) K)ˣ, IsCoveredBy D N (detSlab K a b) :=
    fun a b ha => let ⟨N, hN⟩ := hcovN a b ha; ⟨N, isCoveredBy_detSlab_of_forall hN⟩
  have hRh : MemLp Rh 2 μS := memLp_translate_of_cover hα hRc hRD hRΓ hRZ hS hSs hcov h
  have hB_int : Integrable B μA := NumberField.AdelicFourier.integrable_of_mem_schwartzBruhat K μA hBsb
  have hterm : ∀ x : AdeleRing (𝓞 K) K,
      B x * peterssonIntegral K s S (fun z => φ (z * unipotentGL2 x)) Rh = 0 := by
    intro x
    by_cases hx : B x = 0
    · simp [hx]
    have hxint := hBsupp x hx
    have hgood : IsMatchVector K D ψ (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
        Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b
        (fun z => R.toFun (z * (unipotentGL2 (-x) * h))) := by
      have h₁ := UnipotentAverage.isMatchVector_translate_unipotent_of_adapted D ψ _ _ exc _ _ hh
        (adapted_of_mem_integralOutside Θ'.toRawCentral.level exc
          (UnipotentAverage.neg_mem_integralOutside hxint))
      have hfun : (fun z : AdelicGL2 (𝓞 K) K => R.toFun (z * unipotentGL2 (-x) * h))
          = fun z => R.toFun (z * (unipotentGL2 (-x) * h)) := by funext z; rw [mul_assoc]
      exact hfun ▸ h₁
    have hx' : (fun z => R.toFun (z * (unipotentGL2 (-x) * h)))
        ∈ translateSpan K R.toFun ⊔ translateSpan K R'.toFun :=
      Submodule.mem_sup_left (Submodule.subset_span ⟨unipotentGL2 (-x) * h, rfl⟩)
    have hcovx := hφcov (unipotentGL2 x) _ hx'
    have hback : (fun z : AdelicGL2 (𝓞 K) K => R.toFun (z * unipotentGL2 x * (unipotentGL2 (-x) * h))) = Rh := by
      funext z
      rw [hRh_def]
      simp only
      rw [mul_assoc, ← mul_assoc (unipotentGL2 x), ← unipotentGL2_add, add_neg_cancel, unipotentGL2_zero, one_mul]
    rw [hback] at hcovx
    rw [hcovx]
    have hdet : ((ideleNorm K (Matrix.GeneralLinearGroup.det (unipotentGL2 x)) ^ s : ℝ) : ℂ) = 1 := by
      have := UnipotentAverage.detNorm_unipotentGL2 (K := K) x
      simp only [detNorm] at this
      rw [this, Real.one_rpow, Complex.ofReal_one]
    rw [hdet, one_mul, hφorth _ hgood, mul_zero]
  have hwt_meas : AEStronglyMeasurable (fun w => detNorm w ^ (-s)) μS :=
    (continuous_detNorm_rpow (-s)).aestronglyMeasurable
  have hwt_bound : ∀ᵐ w ∂μS, ‖detNorm w ^ (-s)‖ ≤ max (α ^ (-s)) (β ^ (-s)) := by
    have hμS' : μS = ((haarGL K).restrict (detSlab K α β)).restrict S := by
      rw [hμS, Measure.restrict_restrict_of_subset hSs]
    rw [hμS']
    refine ae_restrict_of_ae ((ae_restrict_mem (measurableSet_detSlab (K := K) α β)).mono fun w hw => ?_)
    exact rpow_le_of_mem_detSlab hα (-s) hw
  set F : AdeleRing (𝓞 K) K × AdelicGL2 (𝓞 K) K → ℂ := fun p =>
    B p.1 * (φ (p.2 * unipotentGL2 p.1) * (starRingEnd ℂ) (Rh p.2) * ((detNorm p.2 ^ (-s) : ℝ) : ℂ)) with hF
  have hφnorm : ∀ x : AdeleRing (𝓞 K) K,
      ∫ w in S, ‖φ (w * unipotentGL2 x)‖ ^ 2 ∂(haarGL K) = ∫ w in S, ‖φ w‖ ^ 2 ∂(haarGL K) :=
    fun x => UnipotentAverage.setIntegral_norm_sq_comp_mul_right hφ.left_invariant hS hSs
      (UnipotentAverage.detNorm_unipotentGL2 x)
  have hF_meas : AEStronglyMeasurable F (μA.prod μS) := by
    rw [hF]
    refine (hB_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (μ := μA) (ν := μS))).mul
      (AEStronglyMeasurable.mul (AEStronglyMeasurable.mul ?_ ?_) ?_)
    · exact (hφ.continuous.comp (continuous_snd.mul
        (continuous_unipotentGL2.comp continuous_fst))).aestronglyMeasurable
    · exact (Complex.continuous_conj.comp_aestronglyMeasurable hRh.aestronglyMeasurable).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := μA) (ν := μS))
    · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hwt_meas).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := μA) (ν := μS))
  have hCw : 0 ≤ max (α ^ (-s)) (β ^ (-s)) := le_max_of_le_left (Real.rpow_nonneg hα.le _)
  have hG : MemLp (fun w => ‖Rh w‖ * ‖detNorm w ^ (-s)‖) 2 μS := by
    refine (hRh.norm.const_mul (max (α ^ (-s)) (β ^ (-s)))).of_le
      (hRh.aestronglyMeasurable.norm.mul hwt_meas.norm) (hwt_bound.mono fun w hw => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.norm_of_nonneg (mul_nonneg hCw (norm_nonneg _)), mul_comm (max _ _)]
    exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
  set C : ℝ := (∫ w in S, ‖φ w‖ ^ 2 ∂(haarGL K)) ^ (1 / 2 : ℝ)
      * (∫ w, (‖Rh w‖ * ‖detNorm w ^ (-s)‖) ^ (2 : ℝ) ∂μS) ^ (1 / 2 : ℝ) with hC
  have hsection : ∀ x : AdeleRing (𝓞 K) K, ∫ w, ‖F (x, w)‖ ∂μS ≤ ‖B x‖ * C := by
    intro x
    simp only [hF, norm_mul, Complex.norm_conj, Complex.norm_real]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μS) Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun w => norm_nonneg (φ (w * unipotentGL2 x)))
      (Filter.Eventually.of_forall fun w => mul_nonneg (norm_nonneg (Rh w)) (norm_nonneg (detNorm w ^ (-s))))
      (by simpa using (hφmem (unipotentGL2 x)).norm) (by simpa using hG)
    refine le_trans (le_of_eq ?_) (hH.trans (le_of_eq ?_))
    · refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp only [mul_assoc]
    · rw [hC]
      congr 2
      rw [hμS, ← hφnorm x]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp only [Real.rpow_two]
  have hFint : Integrable F (μA.prod μS) := by
    refine (integrable_prod_iff hF_meas).2 ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
    · simp only [hF]
      exact (integrable_mul_conj_mul (hφmem (unipotentGL2 x)) hRh hwt_meas hwt_bound).const_mul (B x)
    · refine (hB_int.norm.mul_const C).mono' hF_meas.norm.integral_prod_right'
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hsection x
  have hΦfun : ∀ w : AdelicGL2 (𝓞 K) K, Φ w = ∫ x, B x * φ (w * unipotentGL2 x) ∂μA := hΦ
  calc peterssonIntegral K s S Φ Rh
      = ∫ w, (∫ x, B x * φ (w * unipotentGL2 x) ∂μA) * (starRingEnd ℂ) (Rh w)
          * ((detNorm w ^ (-s) : ℝ) : ℂ) ∂μS := by
        show ∫ w in S, Φ w * (starRingEnd ℂ) (Rh w) * _ ∂(haarGL K) = _
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        simp only [hΦfun w]
    _ = ∫ w, ∫ x, F (x, w) ∂μA ∂μS := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        simp only [hF]
        rw [← integral_mul_const, ← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only; ring
    _ = ∫ x, ∫ w, F (x, w) ∂μS ∂μA := (integral_prod_symm F hFint).symm.trans (integral_prod F hFint)
    _ = ∫ x, B x * peterssonIntegral K s S (fun z => φ (z * unipotentGL2 x)) Rh ∂μA := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [hF]
        rw [peterssonIntegral_eq, ← integral_const_mul]
    _ = 0 := by simp only [hterm, integral_zero]

attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.isAddHaarMeasure_adelicAddHaar
open AutomorphicForm IsDedekindDomain AdelicDock Filter Topology

variable (K)
private theorem exists_norm_le_of_continuous_of_forall_algebraMap_add
    (H : AdeleRing (𝓞 K) K → ℂ) (hHc : Continuous H)
    (hH : ∀ (β : K) (u : AdeleRing (𝓞 K) K), H (algebraMap K (AdeleRing (𝓞 K) K) β + u) = H u) :
    ∃ M : ℝ, ∀ u, ‖H u‖ ≤ M := by
  obtain ⟨C, hC, hbox⟩ := exists_isCompact_adelicBox_subset K
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hHc.continuousOn
  refine ⟨M, fun u => ?_⟩
  obtain ⟨β, hβ, -⟩ := existsUnique_algebraMap_add_mem_adelicBox K u
  rw [← hH β u]
  exact hM _ (hbox hβ)

theorem diagOne_mul_unipotentGL2 (a : (AdeleRing (𝓞 K) K)ˣ) (y : AdeleRing (𝓞 K) K) :
    diagOne a * unipotentGL2 y = unipotentGL2 ((a : AdeleRing (𝓞 K) K) * y) * diagOne a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, diagOne_coe_apply]

attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.isAddHaarMeasure_adelicAddHaar
variable {K}
theorem whittakerCoefficient_unipotentAverage_diagOne_eq_mul
    (D : Set (AdelicGL2 (𝓞 K) K))
    (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) (hψ : AutomorphicForm.IsGlobalAddChar K ψ)
    (G : AdelicGL2 (𝓞 K) K → ℂ) (hGc : Continuous G)
    (hGleft : ∀ (β : K) (g : AdelicGL2 (𝓞 K) K),
      G (AutomorphicForm.unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) β) * g) = G g)
    (B : AdeleRing (𝓞 K) K → ℂ) (hB : B ∈ NumberField.AdelicFourier.schwartzBruhat K)
    (Φ : AdelicGL2 (𝓞 K) K → ℂ)
    (hΦ : ∀ h : AdelicGL2 (𝓞 K) K, Φ h = (letI := adeleBorel (𝓞 K) K
        ∫ x, B x * G (h * AutomorphicForm.unipotentGL2 x) ∂(adelicAddHaar (𝓞 K) K)))
    (α : K) (a : (AdeleRing (𝓞 K) K)ˣ) :
    AutomorphicForm.whittakerCoefficient K
        (productionPinsOf K D (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
          (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
        ψ Φ α (diagOne a)
      = (letI := adeleBorel (𝓞 K) K
          ∫ x, B x * ψ (algebraMap K (AdeleRing (𝓞 K) K) α * ((a : AdeleRing (𝓞 K) K) * x))
            ∂(adelicAddHaar (𝓞 K) K))
        * AutomorphicForm.whittakerCoefficient K
            (productionPinsOf K D (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
          (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
            ψ G α (diagOne a) := by
  letI := adeleBorel (𝓞 K) K
  haveI : SecondCountableTopology (AdeleRing (𝓞 K) K) := NumberField.AdeleRing.secondCountableTopology K
  set pins := (productionPinsOf K D (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
          (fun v => heckeGen (𝓞 K) K v) (adelicBox K)) with hpins
  set ν : Measure (AdeleRing (𝓞 K) K) := pins.ν
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_cond_adelicBox (K := K)
  have hconj : ∀ x y : AdeleRing (𝓞 K) K,
      unipotentGL2 x * diagOne a * unipotentGL2 y
        = unipotentGL2 x * (unipotentGL2 ((a : AdeleRing (𝓞 K) K) * y) * diagOne a) := by
    intro x y; rw [mul_assoc, diagOne_mul_unipotentGL2]
  have hper : ∀ (g : AdelicGL2 (𝓞 K) K) (β : K) (u : AdeleRing (𝓞 K) K),
      G (unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) β + u) * g) = G (unipotentGL2 u * g) := by
    intro g β u; rw [unipotentGL2_add, mul_assoc, hGleft]
  obtain ⟨M, hM⟩ := exists_norm_le_of_continuous_of_forall_algebraMap_add K
    (fun z => G (unipotentGL2 z * diagOne a))
    (hGc.comp (continuous_unipotentGL2.mul continuous_const))
    (fun β u => by simpa using hper (diagOne a) β u)
  have hB_int : Integrable B (adelicAddHaar (𝓞 K) K) :=
    NumberField.AdelicFourier.integrable_of_mem_schwartzBruhat K _ hB
  have hW : whittakerCoefficient K pins ψ Φ α (diagOne a)
      = ∫ x, (∫ y, B y * (G (unipotentGL2 x * (unipotentGL2 ((a : AdeleRing (𝓞 K) K) * y) * diagOne a))
          * ψ (-(algebraMap K (AdeleRing (𝓞 K) K) α * x))) ∂(adelicAddHaar (𝓞 K) K)) ∂ν := by
    unfold whittakerCoefficient
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hΦ, hconj, ← integral_mul_const, mul_assoc]
  have hint' : Integrable (fun p : AdeleRing (𝓞 K) K × AdeleRing (𝓞 K) K =>
      B p.2 * (G (unipotentGL2 p.1 * (unipotentGL2 ((a : AdeleRing (𝓞 K) K) * p.2) * diagOne a))
        * ψ (-(algebraMap K (AdeleRing (𝓞 K) K) α * p.1)))) (ν.prod (adelicAddHaar (𝓞 K) K)) := by
    have hmeas : AEStronglyMeasurable (fun p : AdeleRing (𝓞 K) K × AdeleRing (𝓞 K) K =>
        B p.2 * (G (unipotentGL2 p.1 * (unipotentGL2 ((a : AdeleRing (𝓞 K) K) * p.2) * diagOne a))
          * ψ (-(algebraMap K (AdeleRing (𝓞 K) K) α * p.1)))) (ν.prod (adelicAddHaar (𝓞 K) K)) := by
      refine (hB_int.aestronglyMeasurable.comp_snd).mul ?_
      refine Continuous.aestronglyMeasurable ?_
      exact (hGc.comp ((continuous_unipotentGL2.comp continuous_fst).mul
        ((continuous_unipotentGL2.comp (continuous_const.mul continuous_snd)).mul continuous_const))).mul
        (hψ.continuous.comp (continuous_const.mul continuous_fst).neg)
    refine ((hB_int.norm.comp_snd ν).mul_const M).mono' hmeas (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, AutomorphicForm.norm_apply_eq_one_of_isGlobalAddChar K hψ, mul_one]
    have hG' : ‖G (unipotentGL2 p.1 * (unipotentGL2 ((a : AdeleRing (𝓞 K) K) * p.2) * diagOne a))‖ ≤ M := by
      simpa [mul_assoc, unipotentGL2_add] using hM (p.1 + (a : AdeleRing (𝓞 K) K) * p.2)
    exact mul_le_mul_of_nonneg_left hG' (norm_nonneg _)
  have hint : Integrable (Function.uncurry fun x y : AdeleRing (𝓞 K) K =>
      B y * (G (unipotentGL2 x * (unipotentGL2 ((a : AdeleRing (𝓞 K) K) * y) * diagOne a))
        * ψ (-(algebraMap K (AdeleRing (𝓞 K) K) α * x)))) (ν.prod (adelicAddHaar (𝓞 K) K)) := hint'
  rw [hW, integral_integral_swap hint]
  have hinner : ∀ y : AdeleRing (𝓞 K) K,
      (∫ x, B y * (G (unipotentGL2 x * (unipotentGL2 ((a : AdeleRing (𝓞 K) K) * y) * diagOne a))
          * ψ (-(algebraMap K (AdeleRing (𝓞 K) K) α * x))) ∂ν)
        = B y * (ψ (algebraMap K (AdeleRing (𝓞 K) K) α * ((a : AdeleRing (𝓞 K) K) * y))
            * whittakerCoefficient K pins ψ G α (diagOne a)) := by
    intro y
    rw [integral_const_mul]
    congr 1
    have h := whittakerCoefficient_unipotentGL2_mul K D
      (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
      ψ hψ.1 G (diagOne a) (hper (diagOne a)) α ((a : AdeleRing (𝓞 K) K) * y)
    rw [← hpins] at h
    rw [← h]
    unfold whittakerCoefficient
    rfl
  simp_rw [hinner]
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  ring

attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.glBorel
  NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.borelSpace_glBorel
  NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar
open AutomorphicForm IsDedekindDomain LocalGL2 AdelicDock Filter Topology

variable (K)
private theorem exists_exc_of_realization (D : Set (AdelicGL2 (𝓞 K) K)) (Φ : HeckeEigensystem K ℂ)
    (R : SmoothCuspRealizationAt K (pinsOf K D) Φ.toRawCentral) :
    ∃ exc : Finset (HeightOneSpectrum (𝓞 K)), R.exceptionalSet ⊆ exc ∧
      ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc → ¬ v.asIdeal ∣ Φ.toRawCentral.level := by
  classical
  have hfin := Ideal.finite_factors Φ.toRawCentral.level_ne_bot
  refine ⟨R.exceptionalSet ∪ hfin.toFinset, Finset.subset_union_left, fun v hv hdvd => ?_⟩
  exact hv (Finset.mem_union_right _ (hfin.mem_toFinset.mpr hdvd))

attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.glBorel
  NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.borelSpace_glBorel
  NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar in
variable {K}
theorem exists_kernel_whittakerCoefficient_rightConv_ne_zero (D : Set (AdelicGL2 (𝓞 K) K))
    (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) (hψ : IsGlobalAddChar K ψ) (Φ : HeckeEigensystem K ℂ)
    (R : SmoothCuspRealizationAt K (pinsOf K D) Φ.toRawCentral)
    (hR : IsGenuineCuspRealizationAt K (pinsOf K D) Φ.toRawCentral R) :
    ∃ (U : Subgroup (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K))) (F : AdelicGL2 (𝓞 K) K → ℂ) (g₁ : AdelicGL2 (𝓞 K) K),
      IsSmoothingKernel K Φ.toRawCentral.level U F ∧
        whittakerCoefficient K (pinsOf K D) ψ (rightConv K R.toFun F) 1 g₁ ≠ 0 := by
  obtain ⟨f, hfact, hlinv, hsupp, g₀, hg₀⟩ :=
    exists_isFactorizableTestFn_rightConv_ne_zero_of_levelOne_invariant K Φ.toRawCentral.level
      Φ.toRawCentral.level_ne_bot R.toFun hR R.exists_ne_zero (fun g k hk => R.level_invariant g k hk)
  have hfne : ∃ x, f x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hg₀
    rw [rightConv_apply]
    simp [hall]
  have hker : IsSmoothingKernel K Φ.toRawCentral.level (finiteLevelOne (𝓞 K) K Φ.toRawCentral.level) f :=
    isSmoothingKernel_of_levelOne_invariant K Φ.toRawCentral.level_ne_bot hfact hlinv hsupp hfne
  obtain ⟨exc, hexc, hlevel⟩ := exists_exc_of_realization K D Φ R
  obtain ⟨hM, -, hKf, hreg⟩ := isMatchVector_rightConv D ψ hψ _ _ _ _ _ hker
    (isMatchVector_of_realization D ψ hψ Φ R hR exc hexc hlevel) R.smoothCusp.2
  have hleft : ∀ (β : K) (g : AdelicGL2 (𝓞 K) K),
      rightConv K R.toFun f (unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) β) * g) = rightConv K R.toFun f g := by
    intro β g
    rw [← globalPoints_unipotentGL2]
    exact hM.left_invariant _ g
  obtain ⟨-, hsum⟩ := whittakerCoefficientIntegrable_and_summable_of_isKfSmooth_of_contDiff_mixedSpace K D
    (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) ψ hψ
    (rightConv K R.toFun f) hleft hKf hreg
  have hu : Continuous (fun x : AdeleRing (𝓞 K) K => unipotentGL2 x) := continuous_unipotentGL2
  obtain ⟨g₁, hg₁⟩ := exists_whittakerCoefficient_one_ne_zero K D
    (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) ψ hψ
    (rightConv K R.toFun f) hM.left_invariant g₀
    (by rw [whittakerCoefficient_zero_eq_constantTerm]; exact hM.cusp g₀)
    (hM.continuous.comp (hu.mul continuous_const)) (hsum g₀) hg₀
  exact ⟨_, f, g₁, hker, hg₁⟩

end AutomorphicForm

/-
The convolution operator preserves the isotypic-and-arch-cut intersection.

For a unit factorizable test function `f` above a type family `tys` and a cusp form at level whose
window is ample, the convolution operator `convOp f` maps the isotypic cusp submodule — intersected with
the archimedean cut of `tys` — into itself. It is the operator-level statement behind
`AutomorphicForm.exists_archTypeFamily_isotypicCuspSubmodule_inf_archCutSubmodule_ne_bot`
(SET-AF118's order A), which is the existence form of the same intersection.

The pin's engine is its own 64-declaration block (30 of them new to the port, ~615 lines): the
factorizability of the convolution kernel at the archimedean places (`isUnitFactorizableAboveOfType`),
the transport of `rightConv` across the isotypic eigenvalue, and the Siegel-window boundedness of the
result (SET-AF118's `Siegel/RightConvWindowBound.lean`, which is this row's fourth premise).

## The rows

* `AutomorphicForm.convOp_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_isUnitFactorizableAboveOfType` — 1,231 pin `S_` lines.

## Port deltas

The pin's own block is transcribed `private` at the pin's names into three subject namespaces — the
pin's generated label namespaces `Q09StabH` / `Q09StabH.ConvLeg` become `HeckeStabiliser` /
`RightConvTransport`, and the pin's `Q09` and `Q09RowIso` blocks are already public in the port, so they
are imported and never restated (`ArchApproxIdentity` in
`RepTheory/{TypeReproducer,ConvolutionLimit}.lean` and `ArchEntryBall` in
`AutomorphicForm/Adelic/ArchApproxIdentity/EntryBall.lean`).

* `RightConvTransport.integralCLM` … `integral_integral_eq_zero` (pin 459–553): transcribed from the
  port's own copy in `RightConvStructurePreservation.lean`; its two local deltas (a `have _compactS`
  instead of the pin's `haveI : CompactSpace S`, and `Subtype.val` without a type ascription) are kept,
  the rest is verbatim.
* `LevelFiniteFactor.exists_heightOneSpectrum_comap_eq_span` (pin 26–37): the last step runs through
  `Ideal.under ℤ ⊥` (`hbot`, as in `UnitFactorizableEngine.lean`); `Nat.infinite_setOf_prime` is
  `Nat.infinite_setOfPred_prime` in mathlib `v4.34.0` (pin 46).
* `RightConvTransport.isLocalLevelOne_of_integral` (pin 796–799): the pin's anonymous constructor is
  elaborated through the public `IsLocalLevelOne`'s `integral` field and
  `HeightOneSpectrum.mem_adicCompletionIntegers`, as the port does in `HeckeCosetSeam.lean`.
* `RightConvTransport.isHeckeCosetEigenfunctionAt_rightConv` (pin 837–935): `isKfSmooth_iff`,
  `isSmoothVector_iff_exists_isOpen_subgroup` and `RightTranslationFn.ext` are the port's
  `FLT.SmoothVectors` names (the pin had them under a bare `open`).
* The pin's `private abbrev pinsL` / `window` are kept `private`: they abbreviate the production pins and
  the Siegel window, and are `abbrev`s so that the headline's explicit `productionPinsOf` term and the
  engine's `pinsL` term are the same term.

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_convOp_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_isUnitFactorizableAboveOfType.lean>

spec-pin: Theorems/Thm_AutomorphicForm_convOp_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_isUnitFactorizableAboveOfType.lean
spec-pin: P2M/Sol/S_AutomorphicForm_convOp_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_isUnitFactorizableAboveOfType.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.ArchApproximation -- shake: keep
public import FLTForHuman.AutomorphicForm.Adelic.BruhatEisensteinWhittakerSummability -- shake: keep
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentModulus -- shake: keep
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentRightConv -- shake: keep
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumCarrierAPI -- shake: keep
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumConvAction -- shake: keep
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumLift -- shake: keep
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumTranslation -- shake: keep
public import FLTForHuman.AutomorphicForm.Adelic.RightConvDerivatives -- shake: keep
public import FLTForHuman.AutomorphicForm.Adelic.RightConvNeZero -- shake: keep
public import FLTForHuman.AutomorphicForm.Adelic.RightConvStructurePreservation -- shake: keep
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerSystem -- shake: keep
public import FLTForHuman.LanglandsTunnell.WeightOneLiftCuspidal -- shake: keep
public import FLTForHuman.NumberTheory.AdelicHaar.MulRightInvariant -- shake: keep
public import FLTForHuman.AutomorphicForm.Adelic.Basic
public import FLTForHuman.AutomorphicForm.Adelic.ConstantTerm
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.Constituent
public import FLTForHuman.AutomorphicForm.Adelic.IsotypicCuspSpace
public import FLTForHuman.AutomorphicForm.Adelic.KfSmoothTensor
public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.RightConvRegularity
public import FLTForHuman.AutomorphicForm.Adelic.RightConvolution
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.RightConvWindowBound
public import FLTForHuman.AutomorphicForm.Adelic.TestFnTop
public import FLTForHuman.AutomorphicForm.Adelic.UnipotentKernelDecay
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.Defs
public import FLTForHuman.AutomorphicForm.Adelic.ArchApproxIdentity
public import FLTForHuman.AutomorphicForm.Adelic.TwistedOrbital
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

@[expose] public section

set_option autoImplicit false
-- the rows' statements bind `letI`/instances for the adelic measures
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory Matrix AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open NumberField.AdelicHaar NumberField.TateGlobal Filter Topology
open AutomorphicForm.CuspidalConstituent AutomorphicForm.CuspidalSpectrum
open AutomorphicForm.SmoothCusp FLT.SmoothVectors AdelicDock
open scoped Classical ENNReal NNReal ProbabilityTheory nonZeroDivisors
open scoped TensorProduct TensorProduct.RightActions

namespace AutomorphicForm

noncomputable section

/-! ## 1. The level finite-factor helpers (pin `…LevelFiniteFactor`) -/

namespace LevelFiniteFactor

variable {K : Type} [Field K] [NumberField K]

private theorem exists_heightOneSpectrum_comap_eq_span (p : ℕ) (hp : p.Prime) :
    ∃ P : HeightOneSpectrum (𝓞 K),
      Ideal.comap (algebraMap ℤ (𝓞 K)) P.asIdeal = Ideal.span {(p : ℤ)} := by
  have hinj : Function.Injective (algebraMap ℤ (𝓞 K)) := RingHom.injective_int _
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hp0).2 (Nat.prime_iff_prime_int.1 hp)
  obtain ⟨Q, -, hQprime, hQcomap⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (Ideal.span {(p : ℤ)}) (⊥ : Ideal (𝓞 K)) (Ideal.comap_bot_le_of_injective _ hinj)
  refine ⟨⟨Q, hQprime, fun hQ => ?_⟩, hQcomap⟩
  have hbot : Ideal.under ℤ (⊥ : Ideal (𝓞 K)) = ⊥ := Ideal.comap_bot_of_injective _ hinj
  rw [hQ, hbot] at hQcomap
  exact hp0 (Ideal.span_singleton_eq_bot.1 hQcomap.symm)

private theorem ne_bot_of_forall_dvd_mem {N : Ideal (𝓞 K)} {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hNS : ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ N → p ∈ S) : N ≠ ⊥ := by
  rintro rfl
  have hall : ∀ p : HeightOneSpectrum (𝓞 K), p ∈ S := fun p =>
    hNS p (by rw [← Ideal.zero_eq_bot]; exact dvd_zero _)
  choose P hP using fun q : {p : ℕ | Nat.Prime p} =>
    exists_heightOneSpectrum_comap_eq_span (K := K) q.1 q.2
  have : Infinite {p : ℕ | Nat.Prime p} := Set.infinite_coe_iff.2 Nat.infinite_setOfPred_prime
  refine not_injective_infinite_finite (fun q : {p : ℕ | Nat.Prime p} => (⟨P q, hall (P q)⟩ : S))
    fun q₁ q₂ h => ?_
  have h' : P q₁ = P q₂ := congrArg Subtype.val h
  have hspan : Ideal.span {((q₁ : ℕ) : ℤ)} = Ideal.span {((q₂ : ℕ) : ℤ)} := by
    rw [← hP q₁, ← hP q₂, h']
  have hq := Int.eq_of_associated_of_nonneg (Ideal.span_singleton_eq_span_singleton.1 hspan)
    (by positivity) (by positivity)
  exact Subtype.ext (by exact_mod_cast hq)

end LevelFiniteFactor

namespace LevelFiniteFactor

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

omit [NumberField K] [NumberField L] in
private theorem map_algebraMap_ne_bot {NK : Ideal (𝓞 K)} (hNK : NK ≠ ⊥) :
    Ideal.map (algebraMap (𝓞 K) (𝓞 L)) NK ≠ ⊥ :=
  fun h => hNK ((Ideal.map_eq_bot_iff_of_injective (RingOfIntegers.algebraMap.injective K L)).1 h)

end LevelFiniteFactor

/-! ## 2. The bad-place level bound and the span transport (pin `Q09StabH`) -/

namespace BadPlaceStabiliser

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private theorem idealBound_map_eq_one_of_not_mem {NK : Ideal (𝓞 K)} {SK : Finset (HeightOneSpectrum (𝓞 K))}
    {SL : Finset (HeightOneSpectrum (𝓞 L))} (hSL : ∀ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 K) ∈ SK → w ∈ SL)
    (hNS : ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ NK → p ∈ SK)
    (hN : Ideal.map (algebraMap (𝓞 K) (𝓞 L)) NK ≠ ⊥)
    {w : HeightOneSpectrum (𝓞 L)} (hw : w ∉ SL) :
    idealBound (𝓞 L) (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) NK) w = 1 := by
  apply idealBound_eq_one_of_not_dvd hN
  intro hdvd
  refine hw (hSL w (hNS _ ?_))
  show (w.asIdeal.under (𝓞 K)) ∣ NK
  rw [Ideal.dvd_iff_le] at hdvd ⊢
  exact Ideal.le_comap_map.trans (Ideal.comap_mono hdvd)

end BadPlaceStabiliser

/-! ## 3. The convolution transport engine (pin `Q09StabH.ConvLeg`) -/

namespace RightConvTransport

open MeasureTheory

private abbrev pinsL (L : Type) [Field L] [NumberField L] (X : Set (AdelicGL2 (𝓞 L) L)) : CarrierPins L :=
  productionPinsOf L X (fun N => levelOne (𝓞 L) L N ⊓ finiteAdelicGL2Subgroup L) (fun v => heckeGen (𝓞 L) L v)
    (adelicBox L)

private abbrev window (L : Type) [Field L] [NumberField L] (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 L) L)) :
    Set (AdelicGL2 (𝓞 L) L) :=
  ⋃ x ∈ T, (· * x) '' centreCutSiegelSet L c u d₁ d₂

section Pins

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private theorem mem_Z (X : Set (AdelicGL2 (𝓞 L) L)) (z : (AdeleRing (𝓞 L) L)ˣ) : z ∈ (pinsL L X).Z := by
  show z ∈ (⊤ : Subgroup (AdeleRing (𝓞 L) L)ˣ)
  exact Subgroup.mem_top z

private def toZ (X : Set (AdelicGL2 (𝓞 L) L)) (z : (AdeleRing (𝓞 L) L)ˣ) : (pinsL L X).Z := ⟨z, mem_Z X z⟩

@[scoped simp] private theorem coe_toZ (X : Set (AdelicGL2 (𝓞 L) L)) (z : (AdeleRing (𝓞 L) L)ˣ) :
    ((toZ X z : (pinsL L X).Z) : (AdeleRing (𝓞 L) L)ˣ) = z := rfl

private theorem toZ_coe (X : Set (AdelicGL2 (𝓞 L) L)) (z : (pinsL L X).Z) :
    toZ X (z : (AdeleRing (𝓞 L) L)ˣ) = z :=
  Subtype.ext rfl

end Pins

section Interchange

private noncomputable def integralCLM {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (ρ : Measure Y) [IsFiniteMeasure ρ] :
    C(Y, ℂ) →L[ℝ] ℂ :=
  haveI : IsFiniteMeasureOnCompacts ρ :=
    isFiniteMeasure_iff_isFiniteMeasureOnCompacts_of_compactSpace.mp inferInstance
  have hint : ∀ F : C(Y, ℂ), Integrable (fun y => F y) ρ := fun F =>
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  LinearMap.mkContinuous
    { toFun := fun F => ∫ y, F y ∂ρ
      map_add' := fun F₁ F₂ => by
        simp only [ContinuousMap.add_apply]
        exact integral_add (hint F₁) (hint F₂)
      map_smul' := fun r F => by
        simp only [ContinuousMap.smul_apply, RingHom.id_apply]
        exact integral_smul r fun y => F y }
    (ρ.real Set.univ) fun F => by
      refine (norm_integral_le_of_norm_le_const (μ := ρ)
        (Filter.Eventually.of_forall fun y => F.norm_coe_le_norm y)).trans ?_
      rw [mul_comm]

private theorem integralCLM_apply {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (ρ : Measure Y) [IsFiniteMeasure ρ]
    (F : C(Y, ℂ)) : integralCLM ρ F = ∫ y, F y ∂ρ :=
  rfl

section Slices

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {Q : Type*} [TopologicalSpace Q] (S : Set Q)
  {u : Q → G} (hu : Continuous u) {φ : G → ℂ} (hφ : Continuous φ) {f : G → ℂ} (hf : Continuous f)
  (g : G)

private def sliceFn : C(G × S, ℂ) :=
  ⟨fun p => φ (u p.2 * g * p.1) * f p.1, by fun_prop⟩

private noncomputable def slice (x : G) : C(S, ℂ) :=
  (sliceFn S hu hφ hf g).curry x

private theorem slice_apply (x : G) (q : S) : slice S hu hφ hf g x q = φ (u q * g * x) * f x :=
  rfl

private theorem continuous_slice : Continuous (slice S hu hφ hf g) :=
  (sliceFn S hu hφ hf g).curry.continuous

private theorem hasCompactSupport_slice (hfs : HasCompactSupport f) :
    HasCompactSupport (slice S hu hφ hf g) := by
  refine hfs.mono fun x hx => ?_
  rw [Function.mem_support] at hx ⊢
  intro hfx
  apply hx
  ext q
  rw [slice_apply, hfx, mul_zero, ContinuousMap.zero_apply]

end Slices

private theorem integral_integral_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G] [MeasurableSpace G]
    [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {Q : Type*} [TopologicalSpace Q] [T2Space Q] [MeasurableSpace Q] [OpensMeasurableSpace Q]
    (ν : Measure Q) [IsFiniteMeasure ν] {S : Set Q} (hS : IsCompact S) (hνS : ∀ᵐ q ∂ν, q ∈ S)
    {u : Q → G} (hu : Continuous u) {φ : G → ℂ} (hφ : Continuous φ) {f : G → ℂ}
    (hf : Continuous f) (hfs : HasCompactSupport f) (g : G)
    (hzero : ∀ h : G, ∫ q, φ (u q * h) ∂ν = 0) :
    ∫ q, (∫ x, φ (u q * g * x) * f x ∂μ) ∂ν = 0 := by
  have _compactS : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  have hres : ν.restrict S = ν := Measure.restrict_eq_self_of_ae_mem hνS
  have hsub : ∀ h : Q → ℂ, ∫ q : S, h q ∂(ν.comap Subtype.val) = ∫ q, h q ∂ν := fun h => by
    rw [integral_subtype_comap hSm, hres]
  have hΦi : Integrable (slice S hu hφ hf g) μ :=
    (continuous_slice S hu hφ hf g).integrable_of_hasCompactSupport
      (hasCompactSupport_slice S hu hφ hf g hfs)
  have hJΦ : ∀ x, integralCLM (ν.comap (Subtype.val : S → Q)) (slice S hu hφ hf g x) = 0 :=
    fun x => by
      rw [integralCLM_apply]
      simp only [slice_apply]
      rw [hsub fun q => φ (u q * g * x) * f x, integral_mul_const]
      simp only [mul_assoc]
      rw [hzero (g * x), zero_mul]
  have hev : ∀ q : S, (∫ x, slice S hu hφ hf g x ∂μ) q = ∫ x, φ (u q * g * x) * f x ∂μ :=
    fun q => by
      rw [ContinuousMap.integral_apply hΦi q]
      simp only [slice_apply]
  calc ∫ q, (∫ x, φ (u q * g * x) * f x ∂μ) ∂ν
      = ∫ q : S, (∫ x, slice S hu hφ hf g x ∂μ) q ∂(ν.comap (Subtype.val : S → Q)) := by
        rw [← hsub fun q => ∫ x, φ (u q * g * x) * f x ∂μ]
        exact integral_congr_ae (Filter.Eventually.of_forall fun q => (hev q).symm)
    _ = integralCLM (ν.comap (Subtype.val : S → Q)) (∫ x, slice S hu hφ hf g x ∂μ) :=
        (integralCLM_apply _ _).symm
    _ = ∫ x, integralCLM (ν.comap (Subtype.val : S → Q)) (slice S hu hφ hf g x) ∂μ :=
        (ContinuousLinearMap.integral_comp_comm _ hΦi).symm
    _ = 0 := by simp only [hJΦ, integral_zero]

end Interchange

section Conv

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private theorem isFactorizableTestFn_of_tier {tys : ArchTypeFamily L} {U : Subgroup (AdelicGL2 (𝓞 L) L)}
    {SK : Finset (HeightOneSpectrum (𝓞 K))} {φ : AdelicGL2 (𝓞 L) L → ℂ}
    (hφ : IsUnitFactorizableAboveOfType K L tys U SK φ) : IsFactorizableTestFn L φ := by
  obtain ⟨φa, φf, φS, h₁, h₂, -, -, -, h₆⟩ := hφ.1.2
  exact ⟨φa, φf, h₁, h₂, h₆⟩

private theorem rightConv_mul_eq_of_tier {tys : ArchTypeFamily L} {U : Subgroup (AdelicGL2 (𝓞 L) L)}
    {SK : Finset (HeightOneSpectrum (𝓞 K))} {φ : AdelicGL2 (𝓞 L) L → ℂ}
    (hφ : IsUnitFactorizableAboveOfType K L tys U SK φ) (u : AdelicGL2 (𝓞 L) L → ℂ)
    (g : AdelicGL2 (𝓞 L) L) {k : AdelicGL2 (𝓞 L) L} (hk : k ∈ U) :
    rightConv L u φ (g * k) = rightConv L u φ g := by
  rw [rightConv_apply_mul_eq_rightConv_comp_inv_mul_apply L u φ g k]
  have hφk : (fun y => φ (k⁻¹ * y)) = φ := funext fun y => (hφ.1.1 k⁻¹ (inv_mem hk) y).1
  rw [hφk]

private theorem measurableSet_window (c v d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 L) L)) :
    (letI := glBorel (Fin 2) (𝓞 L) L; MeasurableSet (window L c v d₁ d₂ T)) := by
  letI := glBorel (Fin 2) (𝓞 L) L
  haveI := borelSpace_glBorel (Fin 2) (𝓞 L) L
  refine Finset.measurableSet_biUnion T fun x _ => ?_
  have himg : (· * x) '' centreCutSiegelSet L c v d₁ d₂ = (· * x⁻¹) ⁻¹' centreCutSiegelSet L c v d₁ d₂ := by
    ext g
    simp [Set.mem_preimage]
  rw [himg]
  exact measurable_mul_const x⁻¹ (measurableSet_centreCutSiegelSet (F := L) c v d₁ d₂)

private theorem measure_window_lt_top {c : ℝ} (hc : 0 < c) (v : ℝ) {d₁ : ℝ} (hd₁ : 0 < d₁) (d₂ : ℝ)
    (T : Finset (AdelicGL2 (𝓞 L) L)) :
    (letI := glBorel (Fin 2) (𝓞 L) L; adelicGLHaar (Fin 2) (𝓞 L) L (window L c v d₁ d₂ T) < ⊤) := by
  letI := glBorel (Fin 2) (𝓞 L) L
  refine (measure_biUnion_finset_le T _).trans_lt (ENNReal.sum_lt_top.mpr fun x _ => ?_)
  exact adelicGLHaar_mul_right_centreCutSiegelSet_lt_top L hc v hd₁ d₂ x

private theorem isIsotypicCuspFormAt_rightConv_of_hecke
    (c v d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 L) L)) (hc : 0 < c) (hd₁ : 0 < d₁)
    (c' v' d₁' d₂' : ℝ) (T' : Finset (AdelicGL2 (𝓞 L) L)) (hd' : d₁' < d₂')
    (hcov' : CoversModCentre L (window L c' v' d₁' d₂' T'))
    (ξ : (pinsL L (window L c v d₁ d₂ T)).Z →* ℂˣ) (ξ' : (pinsL L (window L c' v' d₁' d₂' T')).Z →* ℂˣ)
    (hξ : ∀ z : (AdeleRing (𝓞 L) L)ˣ, ξ' (toZ _ z) = ξ (toZ _ z))
    {N : Ideal (𝓞 L)} (hN : N ≠ ⊥) (S : Finset (HeightOneSpectrum (𝓞 L))) (Ψ : HeckeEigensystem L ℂ)
    {tys : ArchTypeFamily L} {SK : Finset (HeightOneSpectrum (𝓞 K))} {φ : AdelicGL2 (𝓞 L) L → ℂ}
    (hφ : IsUnitFactorizableAboveOfType K L tys (levelOne (𝓞 L) L N ⊓ finiteAdelicGL2Subgroup L) SK φ)
    {u : AdelicGL2 (𝓞 L) L → ℂ} (hu : IsIsotypicCuspFormAt L (pinsL L (window L c' v' d₁' d₂' T')) ξ' N S Ψ u)
    (hhecke : ∀ w : HeightOneSpectrum (𝓞 L), w ∉ S →
      IsHeckeCosetEigenfunctionAt L ((pinsL L (window L c v d₁ d₂ T)).U N) ((pinsL L (window L c v d₁ d₂ T)).gen w)
        w (rightConv L u φ) (Ψ.a w)) :
    IsIsotypicCuspFormAt L (pinsL L (window L c v d₁ d₂ T)) ξ N S Ψ (rightConv L u φ) := by
  have hfact : IsFactorizableTestFn L φ := isFactorizableTestFn_of_tier hφ
  obtain ⟨hφc, hφs⟩ := continuous_and_hasCompactSupport_of_isFactorizableTestFn L φ hfact
  have hucont : Continuous u := hu.continuous
  letI : MeasurableSpace (AdelicGL2 (𝓞 L) L) := glBorel (Fin 2) (𝓞 L) L
  haveI : BorelSpace (AdelicGL2 (𝓞 L) L) := borelSpace_glBorel (Fin 2) (𝓞 L) L
  haveI := isHaarMeasure_adelicGLHaar (Fin 2) (𝓞 L) L
  letI : MeasurableSpace (AdeleRing (𝓞 L) L) := adeleBorel (𝓞 L) L
  haveI : BorelSpace (AdeleRing (𝓞 L) L) := borelSpace_adeleBorel (𝓞 L) L
  haveI : IsProbabilityMeasure ((adelicAddHaar (𝓞 L) L)[|adelicBox L]) :=
    isProbabilityMeasure_cond_adelicBox L

  have hls : IsLsXiFunction (𝓞 L) L (pinsL L (window L c' v' d₁' d₂' T')).Z ξ' u :=
    ((lsXiMemberAt_iff (𝓞 L) L _ _ ξ' _ u).mp hu.smoothCusp.1.1).1

  have hlevel : ∀ g : AdelicGL2 (𝓞 L) L, ∀ k ∈ levelOne (𝓞 L) L N ⊓ finiteAdelicGL2Subgroup L,
      rightConv L u φ (g * k) = rightConv L u φ g := fun g k hk => rightConv_mul_eq_of_tier hφ u g hk

  have hcont : Continuous (rightConv L u φ) :=
    (continuous_rightConv_and_contDiff_of_isFactorizableTestFn L u hucont φ hfact).1
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hcont, hlevel, hhecke, ?_⟩
  ·
    refine (lsXiMemberAt_iff (𝓞 L) L _ _ ξ _ _).mpr ⟨⟨?_, ?_⟩, ?_⟩
    · intro γ g
      show (∫ x, u (globalPoints (𝓞 L) L γ * g * x) * φ x ∂(adelicGLHaar (Fin 2) (𝓞 L) L)) =
        ∫ x, u (g * x) * φ x ∂(adelicGLHaar (Fin 2) (𝓞 L) L)
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
        simp only [mul_assoc, hls.left_invariant])
    · intro z g
      have hz : ∀ y : AdelicGL2 (𝓞 L) L,
          u (centralScalar (𝓞 L) L (z : (AdeleRing (𝓞 L) L)ˣ) * y) =
            ((ξ' (toZ _ (z : (AdeleRing (𝓞 L) L)ˣ)) : ℂˣ) : ℂ) * u y :=
        fun y => hls.central_transform (toZ _ (z : (AdeleRing (𝓞 L) L)ˣ)) y
      have hval : ((ξ' (toZ _ (z : (AdeleRing (𝓞 L) L)ˣ)) : ℂˣ) : ℂ) = ((ξ z : ℂˣ) : ℂ) := by
        rw [hξ, toZ_coe]
      show (∫ x, u (centralScalar (𝓞 L) L (z : (AdeleRing (𝓞 L) L)ˣ) * g * x) * φ x
          ∂(adelicGLHaar (Fin 2) (𝓞 L) L)) =
        ((ξ z : ℂˣ) : ℂ) * ∫ x, u (g * x) * φ x ∂(adelicGLHaar (Fin 2) (𝓞 L) L)
      rw [← hval]
      exact (integral_congr_ae (Filter.Eventually.of_forall fun x => by
        rw [mul_assoc, hz, mul_assoc])).trans (integral_const_mul _ _)
    ·
      have hbdd : IsBoundedOnSiegelWindows L (rightConv L u φ) :=
        isBoundedOnSiegelWindows_rightConv_of_isCuspAutomorphicFnAt_of_coversModCentre L c' v' d₁' d₂' T' hd'
          hcov' ξ' u hu.smoothCusp.1 hucont φ hfact
      obtain ⟨C, hC⟩ := hbdd c v d₁ d₂ T hc hd₁
      have hlt : adelicGLHaar (Fin 2) (𝓞 L) L (window L c v d₁ d₂ T) < ⊤ :=
        measure_window_lt_top hc v hd₁ d₂ T
      haveI : IsFiniteMeasure ((adelicGLHaar (Fin 2) (𝓞 L) L).restrict (window L c v d₁ d₂ T)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hlt⟩
      show MemLp (rightConv L u φ) 2 ((adelicGLHaar (Fin 2) (𝓞 L) L).restrict (window L c v d₁ d₂ T))
      refine MemLp.of_bound hcont.aestronglyMeasurable C ?_
      exact ae_restrict_of_forall_mem (measurableSet_window c v d₁ d₂ T) hC
  ·
    intro g
    obtain ⟨S₀, hS₀, hBS⟩ := exists_isCompact_adelicBox_subset L
    have hνS : ∀ᵐ q ∂((adelicAddHaar (𝓞 L) L)[|adelicBox L]), q ∈ S₀ :=
      (ProbabilityTheory.ae_cond_mem (measurableSet_adelicBox L)).mono fun q hq => hBS hq
    have hcusp : ∀ h : AdelicGL2 (𝓞 L) L,
        ∫ q, u (unipotentGL2 q * h) ∂((adelicAddHaar (𝓞 L) L)[|adelicBox L]) = 0 :=
      fun h => hu.smoothCusp.1.2 h
    show ∫ q, rightConv L u φ (unipotentGL2 q * g) ∂((adelicAddHaar (𝓞 L) L)[|adelicBox L]) = 0
    exact integral_integral_eq_zero (adelicGLHaar (Fin 2) (𝓞 L) L) ((adelicAddHaar (𝓞 L) L)[|adelicBox L]) hS₀
      hνS continuous_unipotentGL2 hucont hφc hφs g hcusp
  ·
    rw [isKfSmooth_iff, isSmoothVector_iff_exists_isOpen_subgroup]
    refine ⟨(levelOne (𝓞 L) L N).comap (finiteAdelicGL2Subgroup L).subtype, ?_, ?_⟩
    · rw [Subgroup.coe_comap, Subgroup.coe_subtype]
      exact (isOpen_levelOne (𝓞 L) L hN).preimage continuous_subtype_val
    · intro w hw
      rw [Subgroup.smul_def]
      exact RightTranslationFn.ext fun x =>
        hlevel x w (Subgroup.mem_inf.mpr ⟨Subgroup.mem_comap.mp hw, w.2⟩)
  ·
    intro w hw g
    have hce : ∀ y : AdelicGL2 (𝓞 L) L,
        u (centralScalar (𝓞 L) L (Matrix.GeneralLinearGroup.det (heckeGen (𝓞 L) L w)) * y) =
          Ψ.toRawCentral.b w * u y :=
      fun y => hu.central_eigen w hw y
    show (∫ x, u (centralScalar (𝓞 L) L (Matrix.GeneralLinearGroup.det (heckeGen (𝓞 L) L w)) * g * x) * φ x
        ∂(adelicGLHaar (Fin 2) (𝓞 L) L)) =
      Ψ.toRawCentral.b w * ∫ x, u (g * x) * φ x ∂(adelicGLHaar (Fin 2) (𝓞 L) L)
    exact (integral_congr_ae (Filter.Eventually.of_forall fun x => by
      rw [mul_assoc, hce, mul_assoc])).trans (integral_const_mul _ _)

end Conv

section OnePlace

variable {L : Type} [Field L] [NumberField L]

private def placeAt (w : HeightOneSpectrum (𝓞 L)) : GL (Fin 2) (w.adicCompletion L) →* AdelicGL2 (𝓞 L) L :=
  (finEmbed (𝓞 L) L).comp (localEmbed (𝓞 L) L w)

variable (w : HeightOneSpectrum (𝓞 L))

private theorem glArch_placeAt (m : GL (Fin 2) (w.adicCompletion L)) : glArch (𝓞 L) L (placeAt w m) = 1 :=
  glArch_finEmbed (𝓞 L) L _

private theorem finComponent_glFin_placeAt_self (m : GL (Fin 2) (w.adicCompletion L)) :
    finComponent (𝓞 L) L w (glFin (𝓞 L) L (placeAt w m)) = m := by
  show finComponent (𝓞 L) L w (glFin (𝓞 L) L (finEmbed (𝓞 L) L (localEmbed (𝓞 L) L w m))) = m
  rw [glFin_finEmbed, finComponent_localEmbed_self]

private theorem finComponent_glFin_placeAt_of_ne (m : GL (Fin 2) (w.adicCompletion L))
    {w' : HeightOneSpectrum (𝓞 L)}
    (h : w' ≠ w) : finComponent (𝓞 L) L w' (glFin (𝓞 L) L (placeAt w m)) = 1 := by
  show finComponent (𝓞 L) L w' (glFin (𝓞 L) L (finEmbed (𝓞 L) L (localEmbed (𝓞 L) L w m))) = 1
  rw [glFin_finEmbed, finComponent_localEmbed_of_ne (𝓞 L) L w m h]

variable {w}

private theorem adelicGL2_ext {a b : AdelicGL2 (𝓞 L) L} (h₁ : glArch (𝓞 L) L a = glArch (𝓞 L) L b)
    (h₂ : ∀ w' : HeightOneSpectrum (𝓞 L),
      finComponent (𝓞 L) L w' (glFin (𝓞 L) L a) = finComponent (𝓞 L) L w' (glFin (𝓞 L) L b)) : a = b := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  refine Prod.ext ?_ ?_
  · have h := congrArg
      (fun g : GL (Fin 2) (InfiniteAdeleRing L) => (g : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing L)) i j) h₁
    simpa only [glArch_apply] using h
  · refine FiniteAdeleRing.ext L fun w' => ?_
    have h := congrArg
      (fun g : GL (Fin 2) (w'.adicCompletion L) => (g : Matrix (Fin 2) (Fin 2) (w'.adicCompletion L)) i j)
      (h₂ w')
    simpa only [finComponent_apply, glFin_apply] using h

private theorem placeAt_mul_eq_mul_placeAt (m : GL (Fin 2) (w.adicCompletion L)) {y : AdelicGL2 (𝓞 L) L}
    (hy : finComponent (𝓞 L) L w (glFin (𝓞 L) L y) = 1) : placeAt w m * y = y * placeAt w m := by
  refine adelicGL2_ext ?_ fun w' => ?_
  · simp only [map_mul, glArch_placeAt, one_mul, mul_one]
  · simp only [map_mul]
    by_cases h : w' = w
    · subst h
      rw [finComponent_glFin_placeAt_self, hy, mul_one, one_mul]
    · rw [finComponent_glFin_placeAt_of_ne w m h, one_mul, mul_one]

private theorem finComponent_glFin_mul_inv_placeAt (x : AdelicGL2 (𝓞 L) L) :
    finComponent (𝓞 L) L w
      (glFin (𝓞 L) L (x * (placeAt w (finComponent (𝓞 L) L w (glFin (𝓞 L) L x)))⁻¹)) = 1 := by
  simp only [map_mul, map_inv, finComponent_glFin_placeAt_self, mul_inv_cancel]

private theorem heckeGen_eq_placeAt :
    heckeGen (𝓞 L) L w = placeAt w (finComponent (𝓞 L) L w (glFin (𝓞 L) L (heckeGen (𝓞 L) L w))) := by
  refine adelicGL2_ext ?_ fun w' => ?_
  · rw [glArch_placeAt]
    refine Matrix.GeneralLinearGroup.ext fun i j => ?_
    rw [glArch_apply, Units.val_one]
    exact heckeGenAt_fst _ i j
  · by_cases h : w' = w
    · subst h
      rw [finComponent_glFin_placeAt_self]
    · rw [finComponent_glFin_placeAt_of_ne w _ h]
      refine Matrix.GeneralLinearGroup.ext fun i j => ?_
      rw [finComponent_apply, glFin_apply, Units.val_one]
      exact heckeGenAt_snd_apply_of_ne _ h i j

private theorem normalise_aux {G : Type*} [Group G] {p q h y u₁ u₂ : G} (hy : y = u₁ * p⁻¹) (hq : q = p * h)
    (hcomm : q * y = y * q) : u₁ * h * u₂ = q * (y * u₂) := by
  subst hy
  calc u₁ * h * u₂ = (u₁ * p⁻¹) * (p * h) * u₂ := by group
    _ = (u₁ * p⁻¹) * q * u₂ := by rw [hq]
    _ = q * (u₁ * p⁻¹) * u₂ := by rw [← hcomm]
    _ = q * (u₁ * p⁻¹ * u₂) := by rw [mul_assoc]

private theorem mul_heckeGen_mul_eq (u₁ u₂ : AdelicGL2 (𝓞 L) L) :
    u₁ * heckeGen (𝓞 L) L w * u₂ =
      placeAt w (finComponent (𝓞 L) L w (glFin (𝓞 L) L u₁) *
          finComponent (𝓞 L) L w (glFin (𝓞 L) L (heckeGen (𝓞 L) L w))) *
        ((u₁ * (placeAt w (finComponent (𝓞 L) L w (glFin (𝓞 L) L u₁)))⁻¹) * u₂) :=
  normalise_aux rfl (by rw [map_mul, ← heckeGen_eq_placeAt])
    (placeAt_mul_eq_mul_placeAt _ (finComponent_glFin_mul_inv_placeAt u₁))

private theorem isLocalLevelOne_of_integral {N : Ideal (𝓞 L)} (hb : idealBound (𝓞 L) N w = 1)
    (M : Matrix (Fin 2) (Fin 2) (w.adicCompletion L)) (hM : ∀ i j, M i j ∈ w.adicCompletionIntegers L) :
    IsLocalLevelOne (𝓞 L) L w N M := by
  refine ⟨hM, ?_, ?_⟩
  · rw [hb]
    exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (hM 1 0)
  · rw [hb]
    exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (sub_mem (hM 1 1) (one_mem _))

private theorem placeAt_mem_of_integral {N : Ideal (𝓞 L)} (hb : idealBound (𝓞 L) N w = 1)
    (m : GL (Fin 2) (w.adicCompletion L))
    (hm : ∀ i j, (m : Matrix (Fin 2) (Fin 2) (w.adicCompletion L)) i j ∈ w.adicCompletionIntegers L)
    (hm' : ∀ i j, ((m⁻¹ : GL (Fin 2) (w.adicCompletion L)) : Matrix (Fin 2) (Fin 2) (w.adicCompletion L)) i j ∈
      w.adicCompletionIntegers L) :
    placeAt w m ∈ levelOne (𝓞 L) L N ⊓ finiteAdelicGL2Subgroup L := by
  refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
  · show finEmbed (𝓞 L) L (localEmbed (𝓞 L) L w m) ∈ levelOne (𝓞 L) L N
    rw [finEmbed_mem_levelOne_iff, localEmbed_mem_finiteLevelOne_iff, mem_localLevelOne_iff]
    exact ⟨isLocalLevelOne_of_integral hb _ hm, isLocalLevelOne_of_integral hb _ hm'⟩
  · show glArch (𝓞 L) L (placeAt w m) = 1
    exact glArch_placeAt w m

private theorem finComponent_integral_of_mem_levelOne {N : Ideal (𝓞 L)} {k : AdelicGL2 (𝓞 L) L}
    (hk : k ∈ levelOne (𝓞 L) L N) (i j : Fin 2) :
    (finComponent (𝓞 L) L w (glFin (𝓞 L) L k) : Matrix (Fin 2) (Fin 2) (w.adicCompletion L)) i j ∈
      w.adicCompletionIntegers L := by
  rw [finComponent_apply]
  have h : (glFin (𝓞 L) L k : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 L) L)) i j ∈
      AdelicLevel.integralFiniteAdeles (𝓞 L) L :=
    (mem_finiteLevelOne_iff.mp (mem_levelOne_iff.mp hk)).1.integral i j
  exact h w

private theorem finComponent_inv_integral_of_mem_levelOne {N : Ideal (𝓞 L)} {k : AdelicGL2 (𝓞 L) L}
    (hk : k ∈ levelOne (𝓞 L) L N) (i j : Fin 2) :
    (((finComponent (𝓞 L) L w (glFin (𝓞 L) L k))⁻¹ : GL (Fin 2) (w.adicCompletion L)) :
      Matrix (Fin 2) (Fin 2) (w.adicCompletion L)) i j ∈ w.adicCompletionIntegers L := by
  rw [← map_inv, ← map_inv]
  exact finComponent_integral_of_mem_levelOne (inv_mem hk) i j

end OnePlace

section Hecke

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private theorem isHeckeCosetEigenfunctionAt_rightConv {N : Ideal (𝓞 L)} {w : HeightOneSpectrum (𝓞 L)}
    (hb : idealBound (𝓞 L) N w = 1) {tys : ArchTypeFamily L} {SK : Finset (HeightOneSpectrum (𝓞 K))}
    {φ : AdelicGL2 (𝓞 L) L → ℂ}
    (hφ : IsUnitFactorizableAboveOfType K L tys (levelOne (𝓞 L) L N ⊓ finiteAdelicGL2Subgroup L) SK φ)
    (hsupp : ∀ x : AdelicGL2 (𝓞 L) L, φ x ≠ 0 →
      (∀ i j, (finComponent (𝓞 L) L w (glFin (𝓞 L) L x) : Matrix (Fin 2) (Fin 2) (w.adicCompletion L)) i j ∈
          w.adicCompletionIntegers L) ∧
      (∀ i j, (((finComponent (𝓞 L) L w (glFin (𝓞 L) L x))⁻¹ : GL (Fin 2) (w.adicCompletion L)) :
          Matrix (Fin 2) (Fin 2) (w.adicCompletion L)) i j ∈ w.adicCompletionIntegers L))
    {u : AdelicGL2 (𝓞 L) L → ℂ} (hucont : Continuous u)
    (hinv : ∀ h : AdelicGL2 (𝓞 L) L, ∀ k ∈ levelOne (𝓞 L) L N ⊓ finiteAdelicGL2Subgroup L, u (h * k) = u h)
    {a : ℂ}
    (heu : IsHeckeCosetEigenfunctionAt L (levelOne (𝓞 L) L N ⊓ finiteAdelicGL2Subgroup L) (heckeGen (𝓞 L) L w) w
      u a) :
    IsHeckeCosetEigenfunctionAt L (levelOne (𝓞 L) L N ⊓ finiteAdelicGL2Subgroup L) (heckeGen (𝓞 L) L w) w
      (rightConv L u φ) a := by
  obtain ⟨reps, hsys, heig⟩ := heu
  obtain ⟨hφc, hφs⟩ :=
    continuous_and_hasCompactSupport_of_isFactorizableTestFn L φ (isFactorizableTestFn_of_tier hφ)
  letI : MeasurableSpace (AdelicGL2 (𝓞 L) L) := glBorel (Fin 2) (𝓞 L) L
  haveI : BorelSpace (AdelicGL2 (𝓞 L) L) := borelSpace_glBorel (Fin 2) (𝓞 L) L
  haveI := isHaarMeasure_adelicGLHaar (Fin 2) (𝓞 L) L

  have hdc : ∀ i, ∃ u₁ ∈ levelOne (𝓞 L) L N ⊓ finiteAdelicGL2Subgroup L,
      ∃ u₂ ∈ levelOne (𝓞 L) L N ⊓ finiteAdelicGL2Subgroup L, u₁ * heckeGen (𝓞 L) L w * u₂ = reps i :=
    fun i => HeckePair.mem_doubleCoset_iff.mp (hsys.mem_doubleCoset i)
  choose u₁ hu₁ u₂ hu₂ hrep using hdc

  obtain ⟨r, hr⟩ : ∃ r : Fin (Ideal.absNorm w.asIdeal + 1) → AdelicGL2 (𝓞 L) L, ∀ i,
      r i = placeAt w (finComponent (𝓞 L) L w (glFin (𝓞 L) L (u₁ i)) *
        finComponent (𝓞 L) L w (glFin (𝓞 L) L (heckeGen (𝓞 L) L w))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin (Ideal.absNorm w.asIdeal + 1) → AdelicGL2 (𝓞 L) L, ∀ i,
      s i = (u₁ i * (placeAt w (finComponent (𝓞 L) L w (glFin (𝓞 L) L (u₁ i))))⁻¹) * u₂ i :=
    ⟨_, fun _ => rfl⟩
  have hreps : reps = fun i => r i * s i := funext fun i => by
    show reps i = r i * s i
    rw [← hrep i, hr, hs]
    exact mul_heckeGen_mul_eq (u₁ i) (u₂ i)
  have hsU : ∀ i, s i ∈ levelOne (𝓞 L) L N ⊓ finiteAdelicGL2Subgroup L := fun i => by
    rw [hs]
    have hp : placeAt w (finComponent (𝓞 L) L w (glFin (𝓞 L) L (u₁ i))) ∈
        levelOne (𝓞 L) L N ⊓ finiteAdelicGL2Subgroup L :=
      placeAt_mem_of_integral hb _ (finComponent_integral_of_mem_levelOne (Subgroup.mem_inf.mp (hu₁ i)).1)
        (finComponent_inv_integral_of_mem_levelOne (Subgroup.mem_inf.mp (hu₁ i)).1)
    exact mul_mem (mul_mem (hu₁ i) (inv_mem hp)) (hu₂ i)

  have heig' : ∀ h : AdelicGL2 (𝓞 L) L, (∑ i, u (h * r i)) = a * u h := fun h => by
    have h1 := heig h
    rw [hreps, heckeCosetSum_mul_right L (fun g k hk => hinv g k hk) r s hsU h] at h1
    exact h1

  have hlevel : ∀ g : AdelicGL2 (𝓞 L) L, ∀ k ∈ levelOne (𝓞 L) L N ⊓ finiteAdelicGL2Subgroup L,
      rightConv L u φ (g * k) = rightConv L u φ g := fun g k hk => rightConv_mul_eq_of_tier hφ u g hk

  have hL1 : ∀ h : AdelicGL2 (𝓞 L) L,
      Integrable (fun x => u (h * x) * φ x) (adelicGLHaar (Fin 2) (𝓞 L) L) := fun h =>
    ((hucont.comp (continuous_const.mul continuous_id)).mul hφc).integrable_of_hasCompactSupport hφs.mul_left

  have hpt : ∀ (g x : AdelicGL2 (𝓞 L) L), (∑ i, u (g * r i * x) * φ x) = a * (u (g * x) * φ x) := by
    intro g x
    by_cases hx : φ x = 0
    · simp only [hx, mul_zero, Finset.sum_const_zero]
    obtain ⟨hx₁, hx₂⟩ := hsupp x hx
    have hxw : placeAt w (finComponent (𝓞 L) L w (glFin (𝓞 L) L x)) ∈
        levelOne (𝓞 L) L N ⊓ finiteAdelicGL2Subgroup L :=
      placeAt_mem_of_integral hb _ hx₁ hx₂

    obtain ⟨x', hx'⟩ : ∃ x' : AdelicGL2 (𝓞 L) L,
        x' = x * (placeAt w (finComponent (𝓞 L) L w (glFin (𝓞 L) L x)))⁻¹ := ⟨_, rfl⟩
    have hxx : x = x' * placeAt w (finComponent (𝓞 L) L w (glFin (𝓞 L) L x)) := by
      rw [hx', inv_mul_cancel_right]
    have hx'w : finComponent (𝓞 L) L w (glFin (𝓞 L) L x') = 1 := by
      rw [hx']
      exact finComponent_glFin_mul_inv_placeAt x
    have hterm : ∀ i, u (g * r i * x) = u (g * x' * r i) := fun i => by
      have hcr : r i * x' = x' * r i := by
        rw [hr]
        exact placeAt_mul_eq_mul_placeAt _ hx'w
      rw [hxx, ← mul_assoc, hinv _ _ hxw, mul_assoc, hcr, ← mul_assoc]
    rw [← Finset.sum_mul, ← mul_assoc]
    congr 1
    simp only [hterm]
    rw [heig' (g * x'), hxx, ← mul_assoc, hinv _ _ hxw]

  refine ⟨reps, hsys, fun g => ?_⟩
  have hsum : heckeCosetSum L reps (rightConv L u φ) g = heckeCosetSum L r (rightConv L u φ) g := by
    rw [hreps]
    exact heckeCosetSum_mul_right L (fun h k hk => hlevel h k hk) r s hsU g
  rw [hsum]
  show (∑ i, ∫ x, u (g * r i * x) * φ x ∂(adelicGLHaar (Fin 2) (𝓞 L) L)) =
    a * ∫ x, u (g * x) * φ x ∂(adelicGLHaar (Fin 2) (𝓞 L) L)
  have hswap : (∑ i, ∫ x, u (g * r i * x) * φ x ∂(adelicGLHaar (Fin 2) (𝓞 L) L)) =
      ∫ x, (∑ i, u (g * r i * x) * φ x) ∂(adelicGLHaar (Fin 2) (𝓞 L) L) :=
    (integral_finsetSum Finset.univ fun i _ => hL1 (g * r i)).symm
  have hpt' : (∫ x, (∑ i, u (g * r i * x) * φ x) ∂(adelicGLHaar (Fin 2) (𝓞 L) L)) =
      ∫ x, a * (u (g * x) * φ x) ∂(adelicGLHaar (Fin 2) (𝓞 L) L) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => hpt g x)
  rw [hswap, hpt', integral_const_mul]

end Hecke

/-! ## 4. The semi-local dictionary (pin `…ConvLeg.Dictionary`) -/

section Dictionary

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable (v : HeightOneSpectrum (𝓞 K))

private theorem semiLocalHomeomorph_semiLocalEval (a : FiniteAdeleRing (𝓞 L) L) (w : v.Extension (𝓞 L)) :
    semiLocalHomeomorph K L v (semiLocalEval K L v a) w = AdelicLevel.finAdeleEval (𝓞 L) L w.1 a := by
  show HeightOneSpectrum.adicCompletion.baseChangeAlgEquiv K L (𝓞 L) v
      ((HeightOneSpectrum.adicCompletion.baseChangeAlgEquiv K L (𝓞 L) v).symm
        (fun w' : v.Extension (𝓞 L) => AdelicLevel.finAdeleEval (𝓞 L) L w'.1 a)) w =
    AdelicLevel.finAdeleEval (𝓞 L) L w.1 a
  rw [AlgEquiv.apply_symm_apply]

private theorem forall_of_mem_semiLocalIntegers (t : L ⊗[K] v.adicCompletion K) (ht : t ∈ semiLocalIntegers K L v)
    (w : v.Extension (𝓞 L)) : semiLocalHomeomorph K L v t w ∈ w.1.adicCompletionIntegers L := by
  rw [semiLocalIntegers_eq_preimage, Set.mem_preimage, piIntegers, Set.mem_univ_pi] at ht
  exact ht w

end Dictionary

section Discharge

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private theorem finComponent_integral_of_ne_zero {tys : ArchTypeFamily L} {U : Subgroup (AdelicGL2 (𝓞 L) L)}
    {SK : Finset (HeightOneSpectrum (𝓞 K))} {φ : AdelicGL2 (𝓞 L) L → ℂ}
    (hφ : IsUnitFactorizableAboveOfType K L tys U SK φ) {w : HeightOneSpectrum (𝓞 L)}
    (hw : w.under (𝓞 K) ∉ SK) (x : AdelicGL2 (𝓞 L) L) (hx : φ x ≠ 0) :
      (∀ i j, (finComponent (𝓞 L) L w (glFin (𝓞 L) L x) : Matrix (Fin 2) (Fin 2) (w.adicCompletion L)) i j ∈
          w.adicCompletionIntegers L) ∧
      (∀ i j, (((finComponent (𝓞 L) L w (glFin (𝓞 L) L x))⁻¹ : GL (Fin 2) (w.adicCompletion L)) :
          Matrix (Fin 2) (Fin 2) (w.adicCompletion L)) i j ∈ w.adicCompletionIntegers L)
    := by
  obtain ⟨φa, φf, φS, -, -, -, -, h₅, h₆⟩ := hφ.1.2
  have hf : φf (glFin (𝓞 L) L x) ≠ 0 := fun h0 => hx (by rw [h₆ x, h0, mul_zero])
  have hmem : semiLocalComponent K L (w.under (𝓞 K)) (glFin (𝓞 L) L x) ∈
      semiLocalIntegralSet K L (w.under (𝓞 K)) := by
    by_contra hc
    exact hf (h₅ _ ⟨w.under (𝓞 K), hw, hc⟩)
  unfold semiLocalIntegralSet at hmem
  obtain ⟨hm, hm'⟩ := mem_integralUnitsSet.mp hmem

  let wE : (w.under (𝓞 K)).Extension (𝓞 L) := ⟨w, rfl⟩
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have h : semiLocalHomeomorph K L (w.under (𝓞 K))
        (semiLocalEval K L (w.under (𝓞 K))
          ((glFin (𝓞 L) L x : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 L) L)) i j)) wE ∈
        w.adicCompletionIntegers L :=
      forall_of_mem_semiLocalIntegers K L (w.under (𝓞 K)) _ (hm i j) wE
    rw [semiLocalHomeomorph_semiLocalEval] at h
    exact h
  · have hm'' := hm' i j
    rw [← map_inv (semiLocalComponent K L (w.under (𝓞 K))) (glFin (𝓞 L) L x)] at hm''
    have h : semiLocalHomeomorph K L (w.under (𝓞 K))
        (semiLocalEval K L (w.under (𝓞 K))
          ((((glFin (𝓞 L) L x)⁻¹ : GL (Fin 2) (FiniteAdeleRing (𝓞 L) L)) :
            Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 L) L)) i j)) wE ∈
        w.adicCompletionIntegers L :=
      forall_of_mem_semiLocalIntegers K L (w.under (𝓞 K)) _ hm'' wE
    rw [semiLocalHomeomorph_semiLocalEval] at h
    rw [← map_inv (finComponent (𝓞 L) L w) (glFin (𝓞 L) L x)]
    exact h

private theorem isIsotypicCuspFormAt_rightConv_of_tier
    (c v d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 L) L)) (hc : 0 < c) (hd₁ : 0 < d₁)
    (c' v' d₁' d₂' : ℝ) (T' : Finset (AdelicGL2 (𝓞 L) L)) (hd' : d₁' < d₂')
    (hcov' : CoversModCentre L (window L c' v' d₁' d₂' T'))
    (ξ : (pinsL L (window L c v d₁ d₂ T)).Z →* ℂˣ) (ξ' : (pinsL L (window L c' v' d₁' d₂' T')).Z →* ℂˣ)
    (hξ : ∀ z : (AdeleRing (𝓞 L) L)ˣ, ξ' (toZ _ z) = ξ (toZ _ z))
    {NK : Ideal (𝓞 K)} (hN : Ideal.map (algebraMap (𝓞 K) (𝓞 L)) NK ≠ ⊥)
    {SK : Finset (HeightOneSpectrum (𝓞 K))} {SL : Finset (HeightOneSpectrum (𝓞 L))}
    (hSL : ∀ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 K) ∈ SK → w ∈ SL)
    (hbound : ∀ w : HeightOneSpectrum (𝓞 L), w ∉ SL →
      idealBound (𝓞 L) (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) NK) w = 1)
    (Ψ : HeckeEigensystem L ℂ) {tys : ArchTypeFamily L} {φ : AdelicGL2 (𝓞 L) L → ℂ}
    (hφ : IsUnitFactorizableAboveOfType K L tys
      (levelOne (𝓞 L) L (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) NK) ⊓ finiteAdelicGL2Subgroup L) SK φ)
    {u : AdelicGL2 (𝓞 L) L → ℂ}
    (hu : IsIsotypicCuspFormAt L (pinsL L (window L c' v' d₁' d₂' T')) ξ'
      (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) NK) SL Ψ u) :
    IsIsotypicCuspFormAt L (pinsL L (window L c v d₁ d₂ T)) ξ (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) NK) SL Ψ
      (rightConv L u φ) :=
  isIsotypicCuspFormAt_rightConv_of_hecke c v d₁ d₂ T hc hd₁ c' v' d₁' d₂' T' hd' hcov' ξ ξ' hξ hN SL Ψ hφ hu
    fun w hw =>
      isHeckeCosetEigenfunctionAt_rightConv (hbound w hw) hφ
        (fun x hx => finComponent_integral_of_ne_zero hφ (fun h => hw (hSL w h)) x hx)
        hu.continuous hu.level_invariant (hu.hecke_eigen w hw)

end Discharge

section Arch

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private theorem rightConv_mem_archCutSubmodule {tys : ArchTypeFamily L} {U : Subgroup (AdelicGL2 (𝓞 L) L)}
    {SK : Finset (HeightOneSpectrum (𝓞 K))} {φ : AdelicGL2 (𝓞 L) L → ℂ}
    (hφ : IsUnitFactorizableAboveOfType K L tys U SK φ)
    (hinj : ∀ w : InfinitePlace L, Function.Injective (rowIsometryInclAt₀ L w))
    {u : AdelicGL2 (𝓞 L) L → ℂ} (hu : Continuous u) : rightConv L u φ ∈ archCutSubmodule L tys := by
  obtain ⟨hφc, hφs⟩ :=
    continuous_and_hasCompactSupport_of_isFactorizableTestFn L φ (isFactorizableTestFn_of_tier hφ)
  letI : MeasurableSpace (AdelicGL2 (𝓞 L) L) := glBorel (Fin 2) (𝓞 L) L
  haveI : BorelSpace (AdelicGL2 (𝓞 L) L) := borelSpace_glBorel (Fin 2) (𝓞 L) L
  haveI := isHaarMeasure_adelicGLHaar (Fin 2) (𝓞 L) L
  have hdom : (fun x => φ x⁻¹) ∈ ArchApproxIdentity.convDomain (adelicGLHaar (Fin 2) (𝓞 L) L) u := by
    rw [ArchApproxIdentity.mem_convDomain_iff]
    intro y
    simp only [inv_inv]
    exact ((hu.comp (continuous_const.mul continuous_id)).mul hφc).integrable_of_hasCompactSupport
      hφs.mul_left
  have hconv : ArchApproxIdentity.convOpOn (adelicGLHaar (Fin 2) (𝓞 L) L) u ⟨fun x => φ x⁻¹, hdom⟩ =
      rightConv L u φ := by
    funext y
    rw [ArchApproxIdentity.convOpOn_apply]
    show (∫ x, u (y * x) * (fun x => φ x⁻¹) x⁻¹ ∂(adelicGLHaar (Fin 2) (𝓞 L) L)) =
      ∫ x, u (y * x) * φ x ∂(adelicGLHaar (Fin 2) (𝓞 L) L)
    simp only [inv_inv]
  rw [mem_archCutSubmodule_iff]
  intro w
  rw [← hconv]
  exact ArchApproxIdentity.convOpOn_mem_iSup_typeSubmodule _ u (hinj w) (fun i => (tys.rep w i).ρ) _
    ((mem_archCutSubmodule_iff L tys _).mp hφ.2.1 w)

end Arch

/-! ## 5. The span transport (pin `Q09StabH.T3ppGlue`) -/

section SpanTransport

variable {L : Type} [Field L] [NumberField L]

private theorem convOp_mem_isotypicCuspSubmodule_of_forms {pins : CarrierPins L} {ξ : pins.Z →* ℂˣ}
    {N : Ideal (𝓞 L)} {S : Finset (HeightOneSpectrum (𝓞 L))} {Ψ : HeckeEigensystem L ℂ}
    {φ : AdelicGL2 (𝓞 L) L → ℂ} (hφc : Continuous φ) (hφs : HasCompactSupport φ)
    (hconv : ∀ v : AdelicGL2 (𝓞 L) L → ℂ, IsIsotypicCuspFormAt L pins ξ N S Ψ v →
      IsIsotypicCuspFormAt L pins ξ N S Ψ (rightConv L v φ))
    {u : AdelicGL2 (𝓞 L) L → ℂ} (hu : u ∈ isotypicCuspSubmodule L pins ξ N S Ψ) :
    convOp L φ u ∈ isotypicCuspSubmodule L pins ξ N S Ψ := by
  refine Submodule.span_induction (p := fun u _ => convOp L φ u ∈ isotypicCuspSubmodule L pins ξ N S Ψ)
    ?_ ?_ ?_ ?_ hu
  · intro g hg
    rw [convOp_apply]
    exact (hconv g hg).mem_isotypicCuspSubmodule
  · simp only [convOp_zero, Submodule.zero_mem]
  · intro x y hx hy ihx ihy
    rw [convOp_add (K := L) hφc hφs (continuous_of_mem_isotypicCuspSubmodule hx)
      (continuous_of_mem_isotypicCuspSubmodule hy)]
    exact Submodule.add_mem _ ihx ihy
  · intro a x _ ih
    rw [convOp_smul]
    exact Submodule.smul_mem _ a ih

end SpanTransport

end RightConvTransport

/-! ## 6. The headline -/

theorem convOp_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_isUnitFactorizableAboveOfType
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (cL uL d₁L d₂L : ℝ) (TL : Finset (AdelicGL2 (𝓞 L) L))
    (hdL : d₁L < d₂L) (hcL : 0 < cL) (hd₁L : 0 < d₁L)
    (hcovL : CoversModCentre L (⋃ x ∈ TL, (· * x) '' centreCutSiegelSet L cL uL d₁L d₂L))
    (ξL : (productionPinsOf L (⋃ x ∈ TL, (· * x) '' centreCutSiegelSet L cL uL d₁L d₂L)
        (fun N => levelOne (𝓞 L) L N ⊓ finiteAdelicGL2Subgroup L) (fun v => heckeGen (𝓞 L) L v)
        (adelicBox L)).Z →* ℂˣ)
    (NK : Ideal (𝓞 K)) (SK : Finset (HeightOneSpectrum (𝓞 K))) (SL : Finset (HeightOneSpectrum (𝓞 L)))
    (hSL : ∀ w : HeightOneSpectrum (𝓞 L), HeightOneSpectrum.under (𝓞 K) w ∈ SK → w ∈ SL)
    (hNS : ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ NK → p ∈ SK)
    (Ψ : HeckeEigensystem L ℂ)
    (tysL : ArchTypeFamily L) (φ : AdelicGL2 (𝓞 L) L → ℂ)
    (hφ : IsUnitFactorizableAboveOfType K L tysL
      (levelOne (𝓞 L) L (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) NK) ⊓ finiteAdelicGL2Subgroup L) SK φ) :
    ∀ u ∈ isotypicCuspSubmodule L
          (productionPinsOf L (⋃ x ∈ TL, (· * x) '' centreCutSiegelSet L cL uL d₁L d₂L)
            (fun N => levelOne (𝓞 L) L N ⊓ finiteAdelicGL2Subgroup L) (fun v => heckeGen (𝓞 L) L v)
            (adelicBox L)) ξL (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) NK) SL Ψ
        ⊓ archCutSubmodule L tysL,
      convOp L φ u ∈ isotypicCuspSubmodule L
          (productionPinsOf L (⋃ x ∈ TL, (· * x) '' centreCutSiegelSet L cL uL d₁L d₂L)
            (fun N => levelOne (𝓞 L) L N ⊓ finiteAdelicGL2Subgroup L) (fun v => heckeGen (𝓞 L) L v)
            (adelicBox L)) ξL (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) NK) SL Ψ
        ⊓ archCutSubmodule L tysL := by
  intro u hu
  rw [Submodule.mem_inf] at hu ⊢
  have hN : Ideal.map (algebraMap (𝓞 K) (𝓞 L)) NK ≠ ⊥ :=
    LevelFiniteFactor.map_algebraMap_ne_bot (LevelFiniteFactor.ne_bot_of_forall_dvd_mem hNS)
  obtain ⟨hφc, hφs⟩ := continuous_and_hasCompactSupport_of_isFactorizableTestFn L φ
    (RightConvTransport.isFactorizableTestFn_of_tier hφ)
  refine ⟨RightConvTransport.convOp_mem_isotypicCuspSubmodule_of_forms hφc hφs (fun v hv => ?_) hu.1, ?_⟩
  · exact RightConvTransport.isIsotypicCuspFormAt_rightConv_of_tier cL uL d₁L d₂L TL hcL hd₁L cL uL d₁L d₂L TL
      hdL hcovL ξL ξL (fun _ => rfl) hN hSL
      (fun w hw => BadPlaceStabiliser.idealBound_map_eq_one_of_not_mem hSL hNS hN hw) Ψ hφ hv
  · rw [convOp_apply]
    exact RightConvTransport.rightConv_mem_archCutSubmodule hφ (ArchEntryBall.rowIsometryInclAt₀_injective L)
      (continuous_of_mem_isotypicCuspSubmodule hu.1)

end

end AutomorphicForm

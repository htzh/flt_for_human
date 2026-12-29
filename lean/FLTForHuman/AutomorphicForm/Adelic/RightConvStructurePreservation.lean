/-
  What right convolution preserves.

  Let `R` be a smooth cusp realization at the production pins, and let `f` be a factorizable test
  function supported on the positive part of the level subgroup (its non-vanishing points are `a * k`
  with `glFin a = 1` and `k` in the level subgroup). Then

    `isCuspidalFn_isKfSmooth_levelInvariant_isHeckeCosetEigenfunctionAt_rightConv_of_isFactorizableTestFn_of_support_subset`

  says that `rightConv R.toFun f` is again cuspidal, `K_f`-smooth, invariant under the level subgroup on
  the right, and a Hecke-coset eigenfunction at every place outside `R.exceptionalSet` — the four
  structures the cuspidal-spectrum development reads off a right convolution.

  Transcribed from the pin `S_` file and its `Theorems/` wrapper (pinned `aa2d8b3`):

  * `P2M/Sol/S_AutomorphicForm_isCuspidalFn_isKfSmooth_levelInvariant_isHeckeCosetEigenfunctionAt_rightConv_of_isFactorizableTestFn_of_support_subset.lean`
  * `Theorems/Thm_AutomorphicForm_isCuspidalFn_isKfSmooth_levelInvariant_isHeckeCosetEigenfunctionAt_rightConv_of_isFactorizableTestFn_of_support_subset.lean`

  The pin's namespace `RightConvPreserve` is the subject name and is kept.

  **Visibility follows the pin's**: a `private` prelude of fourteen helpers (the pin's fifteen minus
  `eq_of_glArch_eq_of_glFin_eq`, which is the shared fact of `AutomorphicForm/Adelic/LevelCompactness.lean`
  and is imported, not re-proved) and the one public headline.

  **Wiring.** `spec/check_port.py` owns the public declaration here: the wrapper and the `S_` file are the
  wire.
  spec-pin: Theorems/Thm_AutomorphicForm_isCuspidalFn_isKfSmooth_levelInvariant_isHeckeCosetEigenfunctionAt_rightConv_of_isFactorizableTestFn_of_support_subset.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_isCuspidalFn_isKfSmooth_levelInvariant_isHeckeCosetEigenfunctionAt_rightConv_of_isFactorizableTestFn_of_support_subset.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.RightConvolution
public import FLTForHuman.AutomorphicForm.Adelic.ConstantTerm
public import FLTForHuman.AutomorphicForm.Adelic.LevelCompactness
public import FLTForHuman.AutomorphicForm.Adelic.SmoothAutomorphicFn
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SmoothRealization
public import FLTForHuman.AutomorphicForm.Adelic.FactorizableTestFn
-- The pin's file imports
-- `Theorems/Thm_AutomorphicForm_continuous_and_hasCompactSupport_of_isFactorizableTestFn` (line 6):
-- the continuity and compact support of the test function are what carry the dominated-convergence
-- argument and the slice compactness, and the port's home is `AutomorphicForm/Adelic/TestFnTop.lean`.
public import FLTForHuman.AutomorphicForm.Adelic.TestFnTop
public import FLTForHuman.AutomorphicForm.Adelic.HeckeEigensystem
public import FLTForHuman.AutomorphicForm.Adelic.WindowedSiegel.CentreCutSet
public import FLTForHuman.AutomorphicForm.Adelic.WindowedSiegel.Set
public import FLTForHuman.NumberTheory.AdelicBox
public import FLTForHuman.NumberTheory.AdelicLevel.Level
public import FLTForHuman.NumberTheory.AdelicLevel.HeckeGen
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

@[expose] public section

set_option autoImplicit false

noncomputable section

open IsDedekindDomain NumberField MeasureTheory Matrix
open NumberField.InfinitePlace NumberField.AdelicLevel
open NumberField.AdelicBox NumberField.AdelicHaar
open AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SmoothCusp FLT.SmoothVectors
open scoped ProbabilityTheory

namespace AutomorphicForm

namespace LocalIntertwining

namespace RightConvPreserve

open AutomorphicForm.SmoothCusp FLT.SmoothVectors
open scoped ProbabilityTheory

variable {K : Type} [Field K] [NumberField K]

private theorem mul_comm_of_glFin_eq_one_of_glArch_eq_one {a y : AdelicGL2 (𝓞 K) K}
    (ha : glFin (𝓞 K) K a = 1) (hy : glArch (𝓞 K) K y = 1) : a * y = y * a :=
  eq_of_glArch_eq_of_glFin_eq K (by rw [map_mul, map_mul, hy, mul_one, one_mul])
    (by rw [map_mul, map_mul, ha, mul_one, one_mul])

private theorem glArch_eq_one_of_mem {N : Ideal (𝓞 K)} {k : AdelicGL2 (𝓞 K) K}
    (hk : k ∈ levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) : glArch (𝓞 K) K k = 1 :=
  (mem_finiteAdelicGL2Subgroup_iff K k).mp (Subgroup.mem_inf.mp hk).2

private theorem glArch_heckeGen (v : HeightOneSpectrum (𝓞 K)) :
    glArch (𝓞 K) K (heckeGen (𝓞 K) K v) = 1 :=
  Matrix.GeneralLinearGroup.ext fun i j => heckeGenAt_fst _ i j

private theorem glArch_eq_one_of_mem_doubleCoset {N : Ideal (𝓞 K)} {v : HeightOneSpectrum (𝓞 K)}
    {x : AdelicGL2 (𝓞 K) K}
    (hx : x ∈ HeckePair.doubleCoset (levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
      (heckeGen (𝓞 K) K v)) :
    glArch (𝓞 K) K x = 1 := by
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := HeckePair.mem_doubleCoset_iff.mp hx
  rw [map_mul, map_mul, glArch_eq_one_of_mem hu₁, glArch_eq_one_of_mem hu₂, glArch_heckeGen,
    mul_one, mul_one]

private theorem apply_mul_mul_eq {N : Ideal (𝓞 K)} {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hinv : ∀ h : AdelicGL2 (𝓞 K) K, ∀ u ∈ levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K,
      φ (h * u) = φ h)
    {a k : AdelicGL2 (𝓞 K) K} (ha : glFin (𝓞 K) K a = 1)
    (hk : k ∈ levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
    (g : AdelicGL2 (𝓞 K) K) {y : AdelicGL2 (𝓞 K) K} (hy : glArch (𝓞 K) K y = 1) :
    φ (g * y * (a * k)) = φ (g * a * y) := by
  have hcomm : a * y = y * a := mul_comm_of_glFin_eq_one_of_glArch_eq_one ha hy
  have hrw : g * y * (a * k) = g * a * y * k := by
    calc g * y * (a * k) = g * (y * a) * k := by simp only [mul_assoc]
      _ = g * (a * y) * k := by rw [hcomm]
      _ = g * a * y * k := by simp only [mul_assoc]
  rw [hrw]
  exact hinv (g * a * y) k hk

private theorem apply_mul_eq {N : Ideal (𝓞 K)} {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hinv : ∀ h : AdelicGL2 (𝓞 K) K, ∀ u ∈ levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K,
      φ (h * u) = φ h)
    {a k : AdelicGL2 (𝓞 K) K} (hk : k ∈ levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
    (g : AdelicGL2 (𝓞 K) K) : φ (g * (a * k)) = φ (g * a) := by
  rw [← mul_assoc]
  exact hinv (g * a) k hk

private theorem integrand_level {N : Ideal (𝓞 K)} {φ f : AdelicGL2 (𝓞 K) K → ℂ}
    (hinv : ∀ h : AdelicGL2 (𝓞 K) K, ∀ u ∈ levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K,
      φ (h * u) = φ h)
    (hfs : ∀ x, f x ≠ 0 → ∃ a k : AdelicGL2 (𝓞 K) K,
      glFin (𝓞 K) K a = 1 ∧ k ∈ levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K ∧ x = a * k)
    (g : AdelicGL2 (𝓞 K) K) {k₀ : AdelicGL2 (𝓞 K) K}
    (hk₀ : k₀ ∈ levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (x : AdelicGL2 (𝓞 K) K) :
    φ (g * k₀ * x) * f x = φ (g * x) * f x := by
  by_cases hfx : f x = 0
  · rw [hfx, mul_zero, mul_zero]
  · obtain ⟨a, k, ha, hk, rfl⟩ := hfs x hfx
    rw [apply_mul_mul_eq hinv ha hk g (glArch_eq_one_of_mem hk₀), hinv (g * a) k₀ hk₀,
      apply_mul_eq hinv hk g]

private theorem integrand_hecke {N : Ideal (𝓞 K)} {φ f : AdelicGL2 (𝓞 K) K → ℂ}
    (hinv : ∀ h : AdelicGL2 (𝓞 K) K, ∀ u ∈ levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K,
      φ (h * u) = φ h)
    (hfs : ∀ x, f x ≠ 0 → ∃ a k : AdelicGL2 (𝓞 K) K,
      glFin (𝓞 K) K a = 1 ∧ k ∈ levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K ∧ x = a * k)
    {n : ℕ} {reps : Fin n → AdelicGL2 (𝓞 K) K} (harch : ∀ i, glArch (𝓞 K) K (reps i) = 1)
    {c : ℂ} (heig : ∀ h : AdelicGL2 (𝓞 K) K, (∑ i, φ (h * reps i)) = c * φ h)
    (g x : AdelicGL2 (𝓞 K) K) :
    (∑ i, φ (g * reps i * x) * f x) = c * (φ (g * x) * f x) := by
  by_cases hfx : f x = 0
  · simp only [hfx, mul_zero, Finset.sum_const_zero]
  · obtain ⟨a, k, ha, hk, rfl⟩ := hfs x hfx
    calc (∑ i, φ (g * reps i * (a * k)) * f (a * k))
        = (∑ i, φ (g * a * reps i)) * f (a * k) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [apply_mul_mul_eq hinv ha hk g (harch i)]
      _ = c * (φ (g * (a * k)) * f (a * k)) := by
          rw [heig (g * a), apply_mul_eq hinv hk g, mul_assoc]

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


end RightConvPreserve

end LocalIntertwining

open LocalIntertwining.RightConvPreserve in
theorem isCuspidalFn_isKfSmooth_levelInvariant_isHeckeCosetEigenfunctionAt_rightConv_of_isFactorizableTestFn_of_support_subset
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (Ψ : HeckeEigensystem K ℂ)
    (R : SmoothCuspRealizationAt K
      (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) Ψ)
    (hcont : Continuous R.toFun)
    (f : AdelicGL2 (𝓞 K) K → ℂ) (hf : IsFactorizableTestFn K f)
    (hfs : ∀ x, f x ≠ 0 → ∃ a k : AdelicGL2 (𝓞 K) K,
      glFin (𝓞 K) K a = 1 ∧ k ∈ levelOne (𝓞 K) K Ψ.level ⊓ finiteAdelicGL2Subgroup K ∧ x = a * k) :
    @IsCuspidalFn _ (adeleBorel (𝓞 K) K) _ _
        (@ProbabilityTheory.cond _ (adeleBorel (𝓞 K) K) (adelicAddHaar (𝓞 K) K) (adelicBox K))
        unipotentGL2 (rightConv K R.toFun f) ∧
      IsKfSmooth K (rightConv K R.toFun f) ∧
      (∀ g : AdelicGL2 (𝓞 K) K, ∀ k ∈ levelOne (𝓞 K) K Ψ.level ⊓ finiteAdelicGL2Subgroup K,
        rightConv K R.toFun f (g * k) = rightConv K R.toFun f g) ∧
      ∀ v : HeightOneSpectrum (𝓞 K), v ∉ R.exceptionalSet →
        IsHeckeCosetEigenfunctionAt K (levelOne (𝓞 K) K Ψ.level ⊓ finiteAdelicGL2Subgroup K)
          (heckeGen (𝓞 K) K v) v (rightConv K R.toFun f) (Ψ.a v) := by
  obtain ⟨hfc, hfsupp⟩ := continuous_and_hasCompactSupport_of_isFactorizableTestFn K f hf
  let _measG : MeasurableSpace (AdelicGL2 (𝓞 K) K) := glBorel (Fin 2) (𝓞 K) K
  have _borelG : BorelSpace (AdelicGL2 (𝓞 K) K) := borelSpace_glBorel (Fin 2) (𝓞 K) K
  have _haar : (adelicGLHaar (Fin 2) (𝓞 K) K).IsHaarMeasure :=
    isHaarMeasure_adelicGLHaar (Fin 2) (𝓞 K) K
  let _measA : MeasurableSpace (AdeleRing (𝓞 K) K) := adeleBorel (𝓞 K) K
  have _borelA : BorelSpace (AdeleRing (𝓞 K) K) := borelSpace_adeleBorel (𝓞 K) K
  have _prob : IsProbabilityMeasure ((adelicAddHaar (𝓞 K) K)[|adelicBox K]) :=
    isProbabilityMeasure_cond_adelicBox K

  have hinv : ∀ h : AdelicGL2 (𝓞 K) K,
      ∀ k ∈ levelOne (𝓞 K) K Ψ.level ⊓ finiteAdelicGL2Subgroup K, R.toFun (h * k) = R.toFun h :=
    fun h k hk => R.level_invariant h k hk

  have hL1 : ∀ h : AdelicGL2 (𝓞 K) K,
      Integrable (fun x => R.toFun (h * x) * f x) (adelicGLHaar (Fin 2) (𝓞 K) K) := fun h =>
    ((hcont.comp (continuous_const.mul continuous_id)).mul hfc).integrable_of_hasCompactSupport
      hfsupp.mul_left

  have hlevel : ∀ g : AdelicGL2 (𝓞 K) K, ∀ k ∈ levelOne (𝓞 K) K Ψ.level ⊓ finiteAdelicGL2Subgroup K,
      rightConv K R.toFun f (g * k) = rightConv K R.toFun f g := fun g k hk => by
    show (∫ x, R.toFun (g * k * x) * f x ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) =
      ∫ x, R.toFun (g * x) * f x ∂(adelicGLHaar (Fin 2) (𝓞 K) K)
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => integrand_level hinv hfs g hk x)
  refine ⟨?_, ?_, hlevel, ?_⟩
  ·
    intro g
    obtain ⟨S, hS, hBS⟩ := exists_isCompact_adelicBox_subset K
    have hνS : ∀ᵐ q ∂((adelicAddHaar (𝓞 K) K)[|adelicBox K]), q ∈ S :=
      (ProbabilityTheory.ae_cond_mem (measurableSet_adelicBox K)).mono fun q hq => hBS hq
    have hcusp : ∀ h : AdelicGL2 (𝓞 K) K,
        ∫ q, R.toFun (unipotentGL2 q * h) ∂((adelicAddHaar (𝓞 K) K)[|adelicBox K]) = 0 :=
      fun h => R.smoothCusp.1.2 h
    show ∫ q, rightConv K R.toFun f (unipotentGL2 q * g) ∂((adelicAddHaar (𝓞 K) K)[|adelicBox K])
      = 0
    exact integral_integral_eq_zero (adelicGLHaar (Fin 2) (𝓞 K) K)
      ((adelicAddHaar (𝓞 K) K)[|adelicBox K]) hS hνS continuous_unipotentGL2 hcont hfc hfsupp g
      hcusp
  ·
    rw [isKfSmooth_iff, isSmoothVector_iff_exists_isOpen_subgroup]
    refine ⟨(levelOne (𝓞 K) K Ψ.level).comap (finiteAdelicGL2Subgroup K).subtype, ?_, ?_⟩
    · rw [Subgroup.coe_comap, Subgroup.coe_subtype]
      exact (isOpen_levelOne (𝓞 K) K Ψ.level_ne_bot).preimage continuous_subtype_val
    · intro w hw
      rw [Subgroup.smul_def]
      exact RightTranslationFn.ext fun x =>
        hlevel x w (Subgroup.mem_inf.mpr ⟨Subgroup.mem_comap.mp hw, w.2⟩)
  ·
    intro v hv
    obtain ⟨reps, hsys, heig⟩ := R.hecke_eigen v hv
    have harch : ∀ i, glArch (𝓞 K) K (reps i) = 1 := fun i =>
      glArch_eq_one_of_mem_doubleCoset (hsys.mem_doubleCoset i)
    have heig' : ∀ h : AdelicGL2 (𝓞 K) K, (∑ i, R.toFun (h * reps i)) = Ψ.a v * R.toFun h :=
      fun h => heig h
    refine ⟨reps, hsys, fun g => ?_⟩
    show (∑ i, ∫ x, R.toFun (g * reps i * x) * f x ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) =
      Ψ.a v * ∫ x, R.toFun (g * x) * f x ∂(adelicGLHaar (Fin 2) (𝓞 K) K)
    have hswap : (∑ i, ∫ x, R.toFun (g * reps i * x) * f x ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) =
        ∫ x, (∑ i, R.toFun (g * reps i * x) * f x) ∂(adelicGLHaar (Fin 2) (𝓞 K) K) :=
      (integral_finsetSum Finset.univ fun i _ => hL1 (g * reps i)).symm
    have hpt : (∫ x, (∑ i, R.toFun (g * reps i * x) * f x) ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) =
        ∫ x, Ψ.a v * (R.toFun (g * x) * f x) ∂(adelicGLHaar (Fin 2) (𝓞 K) K) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x =>
        integrand_hecke hinv hfs harch heig' g x)
    rw [hswap, hpt, integral_const_mul]

end AutomorphicForm

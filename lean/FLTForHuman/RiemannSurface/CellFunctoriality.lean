/-
# Intrinsic pairing on a compact Riemann surface (Step 2.1)

This module starts the dissection-independent replacement for
`CellHermitianPairing.cellPair`.  It defines the chart-integral pairing on
`Place ℂ F` using a `ChartDiskCover` and a `SmoothCoverPartition`, and proves
the basic chart/partition independence statements used by the cell-pair
comparison.

The analytic machinery (chart-disk covers, smooth partitions of unity, and the
complex change-of-variables formula along chart transitions) is imported from
`RiemannSurface/ChartDiskCover.lean`, `RiemannSurface/CechDolbeaultLocal.lean`,
and `RiemannSurface/AnalyticSerreDuality.lean`.
-/
import FLTForHuman.RiemannSurface.CellHermitianPairing
import FLTForHuman.RiemannSurface.ChartDiskCover
import FLTForHuman.RiemannSurface.CechDolbeaultLocal
import FLTForHuman.RiemannSurface.AnalyticSerreDuality
import FLTForHuman.RiemannSurface.BddHolo
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Filter MeasureTheory Set Complex TopologicalSpace

namespace RiemannSurface

open AlgebraicCurve
open RiemannSurface.CechDolbeaultLocal
open RiemannSurface.AnalyticSerreDuality
open RiemannSurface.BddHoloSpace

local notation "chartTarget" => CechDolbeaultLocal.chartTarget

variable {F : Type} [Field F] [Algebra ℂ F]
  [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

variable
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))

/-- The canonical chart as an open partial homeomorphism. -/
private noncomputable def chart (p : Place ℂ F) :
    OpenPartialHomeomorph (Place ℂ F) ℂ :=
  chartAt ℂ p

private lemma chart_apply_eq_extChartAt (p x : Place ℂ F) :
    chart p x = extChartAt 𝓘(ℂ, ℂ) p x := by
  simp [chart]

private lemma chart_source_eq_extChartAt (p : Place ℂ F) :
    (chart p).source = (extChartAt 𝓘(ℂ, ℂ) p).source := by
  simp [chart]

private lemma chart_target_eq_extChartAt (p : Place ℂ F) :
    (chart p).target = (extChartAt 𝓘(ℂ, ℂ) p).target := by
  simp [chart]

private lemma chart_symm_apply_eq_extChartAt_symm (p : Place ℂ F) (z : ℂ) :
    (chart p).symm z = (extChartAt 𝓘(ℂ, ℂ) p).symm z := by
  simp [chart]

private lemma ordDifferential_nonneg_of_mem_regular'
    {θ : Ω[F⁄ℂ]} (hθ : θ ∈ regularDifferentials ℂ F) (v : Place ℂ F) :
    0 ≤ v.ordDifferential θ := by
  haveI : v.DCoordGenerates := dCoordGenerates_of_isCurveOver (K := ℂ) (F := F) v
  haveI : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler (K := ℂ) (F := F)
  obtain ⟨f, hf, rfl⟩ := (mem_regularDifferentials_iff (K := ℂ) (F := F)).1 hθ v
  have hcoeff : v.differentialCoeff (f • v.dCoord) = f := v.differentialCoeff_unique rfl
  change 0 ≤ v.ord (v.differentialCoeff (f • v.dCoord))
  rw [hcoeff]
  exact v.ord_nonneg_of_mem hf

/-! ## Continuity of chart coefficients on a chart disk -/

include hfg hF in
/-- The chart coefficient of a regular differential is analytic, hence continuous,
on the canonical chart target of any chart disk of a `ChartDiskCover`. -/
lemma continuousOn_coeffIn_chartTarget
    (𝒟 : ChartDiskCover (Place ℂ F)) (i : Fin 𝒟.n)
    {θ : Ω[F⁄ℂ]} (hθ : θ ∈ regularDifferentials ℂ F) :
    ContinuousOn
      (coeffIn (chart (𝒟.center i)) θ)
      (chartTarget 𝒟 i) := by
  intro z hz
  let e : OpenPartialHomeomorph (Place ℂ F) ℂ := chart (𝒟.center i)
  let Q : Place ℂ F := e.symm z
  have hzT : z ∈ e.target := by
    have hz' : z ∈ (extChartAt 𝓘(ℂ, ℂ) (𝒟.center i)).target :=
      chartTarget_subset_target (𝒟 := 𝒟) i hz
    simpa [e, chart_target_eq_extChartAt] using hz'
  have hQsrc : Q ∈ e.source := e.map_target hzT
  have hQsrcEx : Q ∈ (extChartAt 𝓘(ℂ, ℂ) (𝒟.center i)).source := by
    simpa [e, chart_source_eq_extChartAt] using hQsrc
  have hQord : 0 ≤ Q.ordDifferential θ :=
    ordDifferential_nonneg_of_mem_regular' hθ Q
  have hza : AnalyticAt ℂ (e ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm)
      (extChartAt 𝓘(ℂ, ℂ) Q Q) := by
    have h := Place.analyticAt_coordChange Q (𝒟.center i) Q
      (mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) Q) hQsrcEx
    simpa [e, chart] using h
  have hzd : deriv (e ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm)
      (extChartAt 𝓘(ℂ, ℂ) Q Q) ≠ 0 := by
    have h := AlgebraicCurve.FibreSumProof.deriv_coordChange_ne_zero
      (𝒟.center i) Q hQsrcEx
    simpa [e, chart] using h
  have hnear := (CellCoeffProof.coeff_eq_near (F := F) hfg hF e hQsrc hza hzd hQord).2
  have hzQ : z = e Q := (e.right_inv hzT).symm
  rw [hzQ]
  exact hnear.continuousAt.continuousWithinAt


/-! ## Chart-transition change of variables and density transformation -/

private lemma det_smul_one_complex' (a : ℂ) :
    ((a • (1 : ℂ →L[ℝ] ℂ)).det) = Complex.normSq a := by
  rw [← Complex.restrictScalars_toSpanSingleton a]
  change LinearMap.det
    ((ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ a) : ℂ →L[ℝ] ℂ) :
      ℂ →ₗ[ℝ] ℂ) = Complex.normSq a
  rw [show ((ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ a) :
      ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      ((ContinuousLinearMap.toSpanSingleton ℂ a : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ from rfl]
  rw [LinearMap.det_restrictScalars]
  have hdetC : ((ContinuousLinearMap.toSpanSingleton ℂ a : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).det = a := by
    change (ContinuousLinearMap.toSpanSingleton ℂ a : ℂ →L[ℂ] ℂ).det = a
    exact ContinuousLinearMap.det_toSpanSingleton a
  rw [hdetC, Algebra.norm_complex_apply]

private lemma abs_det_fderiv_complex' (f : ℂ → ℂ) {x : ℂ} (hf : DifferentiableAt ℂ f x) :
    |(fderiv ℝ f x).det| = ‖deriv f x‖ ^ 2 := by
  have hderiv : HasDerivAt f (deriv f x) x := hf.hasDerivAt
  have hfd : HasFDerivAt f ((deriv f x) • (1 : ℂ →L[ℝ] ℂ)) x :=
    hderiv.complexToReal_fderiv
  rw [hfd.fderiv, det_smul_one_complex', Complex.normSq_eq_norm_sq]
  exact abs_of_nonneg (sq_nonneg _)

private lemma analyticAt_chartTransition_general
    (p q : Place ℂ F) {z : ℂ} (hz : z ∈ (chart p).target)
    (hq : (chart p).symm z ∈ (chart q).source) :
    AnalyticAt ℂ ((chart q) ∘ (chart p).symm) z := by
  have h := Place.analyticAt_coordChange p q ((chart p).symm z)
    (by simpa [chart_source_eq_extChartAt] using (chart p).map_target hz)
    (by simpa [chart_source_eq_extChartAt] using hq)
  have hz' : (extChartAt 𝓘(ℂ, ℂ) p) ((chart p).symm z) = z := by
    rw [← chart_apply_eq_extChartAt]
    exact (chart p).right_inv hz
  have h' : AnalyticAt ℂ ((chart q) ∘ (chart p).symm)
      ((extChartAt 𝓘(ℂ, ℂ) p) ((chart p).symm z)) := by
    simpa [chart] using h
  rwa [hz'] at h'

private lemma injOn_chartTransition_general
    (p q : Place ℂ F) {D : Set ℂ} (hDsub : D ⊆ (chart p).target)
    (hDq : ∀ z ∈ D, (chart p).symm z ∈ (chart q).source) :
    Set.InjOn ((chart q) ∘ (chart p).symm) D := by
  intro z₁ hz₁ z₂ hz₂ h
  have h₁ : (chart q) ((chart p).symm z₁) = (chart q) ((chart p).symm z₂) := h
  have h₂ : (chart p).symm z₁ = (chart p).symm z₂ :=
    (chart q).injOn (hDq z₁ hz₁) (hDq z₂ hz₂) h₁
  calc z₁ = (chart p) ((chart p).symm z₁) := ((chart p).right_inv (hDsub hz₁)).symm
    _ = (chart p) ((chart p).symm z₂) := by rw [h₂]
    _ = z₂ := (chart p).right_inv (hDsub hz₂)

/-- Change of variables between two arbitrary canonical charts of a place surface. -/
private lemma integral_chartTransition_general
    (p q : Place ℂ F) {D : Set ℂ} (hDopen : IsOpen D)
    (hDsub : D ⊆ (chart p).target)
    (hDq : ∀ z ∈ D, (chart p).symm z ∈ (chart q).source)
    (φ : ℂ → ℂ)
    (hφsupp : Function.support φ ∩ (chart q).target ⊆
      ((chart q) ∘ (chart p).symm) '' D) :
    ∫ w in (chart q).target, φ w =
      ∫ z in D, |(fderiv ℝ ((chart q) ∘ (chart p).symm) z).det| •
        φ (((chart q) ∘ (chart p).symm) z) := by
  classical
  let τ := (chart q) ∘ (chart p).symm
  let E := τ '' D
  have hEsub : E ⊆ (chart q).target := by
    rintro _ ⟨z, hz, rfl⟩
    exact (chart q).map_source (hDq z hz)
  have hEmeas : MeasurableSet (chart q).target := (chart q).open_target.measurableSet
  have hzero : ∀ x ∈ (chart q).target \ E, φ x = 0 := by
    intro x hx
    by_contra hne
    exact hx.2 (hφsupp ⟨Function.mem_support.mpr hne, hx.1⟩)
  have h1 : ∫ w in (chart q).target, φ w = ∫ w in E, φ w :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hEmeas hEsub hzero
  rw [h1]
  refine MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) (f := τ) (f' := fun z => fderiv ℝ τ z) (s := D)
    hDopen.measurableSet ?_ ?_ φ
  · intro z hz
    have hdiff : DifferentiableAt ℝ τ z :=
      ((analyticAt_chartTransition_general p q (hDsub hz) (hDq z hz)).differentiableAt).restrictScalars ℝ
    exact hdiff.hasFDerivAt.hasFDerivWithinAt
  · exact injOn_chartTransition_general p q hDsub hDq

/-- The chart-coefficient transition law between two canonical charts. -/
private lemma coeffIn_chart_transition
    (p q : Place ℂ F) {Q : Place ℂ F}
    (hQp : Q ∈ (chart p).source) (hQq : Q ∈ (chart q).source)
    (θ : Ω[F⁄ℂ]) :
    coeffIn (chart p) θ (chart p Q) =
      coeffIn (chart q) θ (chart q Q) *
        deriv ((chart q) ∘ (chart p).symm) (chart p Q) := by
  let z := chart p Q
  let w := chart q Q
  let τ := (chart q) ∘ (chart p).symm
  have hzT : z ∈ (chart p).target := (chart p).map_source hQp
  have hwT : w ∈ (chart q).target := (chart q).map_source hQq
  have hτz : τ z = w := by
    dsimp [τ, z, w]
    rw [(chart p).left_inv hQp]
  have hp := CellPeriods.coeff_apply_self (chart p) hQp θ
  have hq := CellPeriods.coeff_apply_self (chart q) hQq θ
  rw [hp, hq]
  -- derivative chain rule along `e_Q ∘ (chart p).symm = (e_Q ∘ (chart q).symm) ∘ τ`
  let eP := extChartAt 𝓘(ℂ, ℂ) Q
  have hq' : (chart p).symm (chart p Q) ∈ (chart q).source := by
    rw [(chart p).left_inv hQp]; exact hQq
  have hAnQ : AnalyticAt ℂ (eP ∘ (chart q).symm) w := by
    have h := Place.analyticAt_coordChange q Q Q
      (by simpa [chart_source_eq_extChartAt] using hQq)
      (mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) Q)
    have hfun : (extChartAt 𝓘(ℂ, ℂ) Q ∘ (extChartAt 𝓘(ℂ, ℂ) q).symm) =
        (eP ∘ (chart q).symm) := by
      funext z
      simp only [eP, Function.comp_apply]
      rw [chart_symm_apply_eq_extChartAt_symm]
    have hw : (extChartAt 𝓘(ℂ, ℂ) q) Q = w := by
      simp [w, chart]
    rw [hfun, hw] at h
    exact h
  have hτa : AnalyticAt ℂ τ z :=
    analyticAt_chartTransition_general p q hzT hq'
  have hqsrc : ∀ᶠ z' in 𝓝 z, (chart p).symm z' ∈ (chart q).source := by
    have hmem : (chart p).symm z = Q := (chart p).left_inv hQp
    have hsrc := (chart q).open_source.mem_nhds hQq
    have hcont : ContinuousAt (chart p).symm z :=
      ((chart p).continuousOn_symm).continuousAt
        ((chart p).open_target.mem_nhds hzT)
    rw [← hmem] at hsrc
    exact hcont.preimage_mem_nhds hsrc
  have hev : (eP ∘ (chart p).symm) =ᶠ[𝓝 z] (eP ∘ (chart q).symm) ∘ τ := by
    filter_upwards [hqsrc] with z' hq''
    show eP ((chart p).symm z') = eP ((chart q).symm ((chart q) ((chart p).symm z')))
    rw [(chart q).left_inv hq'']
  have hAnQτ : AnalyticAt ℂ (eP ∘ (chart q).symm) (τ z) := by rwa [hτz]
  have hcomp : HasDerivAt ((eP ∘ (chart q).symm) ∘ τ)
      (deriv (eP ∘ (chart q).symm) w * deriv τ z) z := by
    have hc := (hAnQτ.differentiableAt.hasDerivAt).comp z hτa.differentiableAt.hasDerivAt
    rwa [hτz] at hc
  have hder : HasDerivAt (eP ∘ (chart p).symm)
      (deriv (eP ∘ (chart q).symm) w * deriv τ z) z :=
    hcomp.congr_of_eventuallyEq hev
  rw [hder.deriv]
  ring

/-- The product of two chart coefficients transforms with the real Jacobian weight. -/
private lemma coeffIn_product_transition
    (p q : Place ℂ F) {Q : Place ℂ F}
    (hQp : Q ∈ (chart p).source) (hQq : Q ∈ (chart q).source)
    (θ₁ θ₂ : Ω[F⁄ℂ]) :
    coeffIn (chart p) θ₁ (chart p Q) * conj (coeffIn (chart p) θ₂ (chart p Q)) =
      (((|(fderiv ℝ ((chart q) ∘ (chart p).symm) (chart p Q)).det| : ℝ) : ℂ) *
        (coeffIn (chart q) θ₁ (chart q Q) * conj (coeffIn (chart q) θ₂ (chart q Q)))) := by
  rw [coeffIn_chart_transition p q hQp hQq θ₁,
    coeffIn_chart_transition p q hQp hQq θ₂]
  have hzT : chart p Q ∈ (chart p).target := (chart p).map_source hQp
  have hq : (chart p).symm (chart p Q) = Q := (chart p).left_inv hQp
  have hq' : (chart p).symm (chart p Q) ∈ (chart q).source := by
    rw [hq]; exact hQq
  have hdiff : DifferentiableAt ℂ ((chart q) ∘ (chart p).symm) (chart p Q) :=
    (analyticAt_chartTransition_general p q hzT hq').differentiableAt
  have hdet := abs_det_fderiv_complex' ((chart q) ∘ (chart p).symm) hdiff
  have hnorm : (deriv ((chart q) ∘ (chart p).symm) (chart p Q) *
      conj (deriv ((chart q) ∘ (chart p).symm) (chart p Q))) =
      ((|(fderiv ℝ ((chart q) ∘ (chart p).symm) (chart p Q)).det| : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hdet]
  calc
    (coeffIn (chart q) θ₁ (chart q Q) *
        deriv ((chart q) ∘ (chart p).symm) (chart p Q)) *
      conj (coeffIn (chart q) θ₂ (chart q Q) *
        deriv ((chart q) ∘ (chart p).symm) (chart p Q)) =
      (coeffIn (chart q) θ₁ (chart q Q) * conj (coeffIn (chart q) θ₂ (chart q Q))) *
        (deriv ((chart q) ∘ (chart p).symm) (chart p Q) *
          conj (deriv ((chart q) ∘ (chart p).symm) (chart p Q))) := by
        rw [map_mul]; ring
    _ = _ := by rw [hnorm]; ring

/-! ## The intrinsic chart pairing -/

/-- A function on the surface read in the canonical chart at `p`. -/
private noncomputable def partitionChart (f : Place ℂ F → ℝ)
    (p : Place ℂ F) (z : ℂ) : ℂ :=
  ((f ((extChartAt 𝓘(ℂ, ℂ) p).symm z) : ℝ) : ℂ)

/-- A partition function read in the canonical chart at `p`. -/
private noncomputable def partitionRead {ι : Type*} (ρ : ι → Place ℂ F → ℝ)
    (p : Place ℂ F) (i : ι) (z : ℂ) : ℂ :=
  partitionChart (ρ i) p z

/-- Smoothness of a function read in a canonical chart target. -/
private lemma partitionChart_contDiffOn (f : Place ℂ F → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) (∞ : ℕ∞ω) f) (p : Place ℂ F) :
    ContDiffOn ℝ (⊤ : ℕ∞) (partitionChart f p) (chart p).target := by
  classical
  haveI : IsManifold 𝓘(ℝ, ℂ) (∞ : ℕ∞ω) (Place ℂ F) :=
    CechDolbeaultLocal.isManifold_real_of_complex
  let e := chart p
  let er := extChartAt 𝓘(ℝ, ℂ) p
  have hcomp : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) (∞ : ℕ∞ω)
      (fun z : ℂ => f (er.symm z)) er.target :=
    hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (n := (∞ : ℕ∞ω)) p)
  have hcdR : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ => f (er.symm z)) er.target := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hcomp
  have hfun : (fun z : ℂ => f (er.symm z)) =
      (fun z : ℂ => f ((extChartAt 𝓘(ℂ, ℂ) p).symm z)) := by
    funext z
    simp [er]
  rw [hfun] at hcdR
  have htarget : er.target = (chart p).target := by
    simp [er, chart]
  rw [htarget] at hcdR
  have hcast : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℂ => ((f ((extChartAt 𝓘(ℂ, ℂ) p).symm z) : ℝ) : ℂ))
      (chart p).target :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hcdR
  have hfun2 : (fun z : ℂ => ((f ((extChartAt 𝓘(ℂ, ℂ) p).symm z) : ℝ) : ℂ)) =
      partitionChart f p := rfl
  rwa [hfun2] at hcast

/-- A function that vanishes outside a chart disk is zero in that chart outside the disk. -/
private lemma partitionChart_eq_zero_of_notMem_support
    (f : Place ℂ F → ℝ) (p : Place ℂ F) {z : ℂ}
    (hP : (extChartAt 𝓘(ℂ, ℂ) p).symm z ∉ Function.support f) :
    partitionChart f p z = 0 := by
  have hP' : (chart p).symm z ∉ Function.support f := by
    rwa [chart_symm_apply_eq_extChartAt_symm p z]
  rw [partitionChart, ← chart_symm_apply_eq_extChartAt_symm p z]
  simp [Function.notMem_support.mp hP']

/-- Reading a function in two charts at corresponding points of their overlap. -/
private lemma partitionChart_eq_chartTransition
    (f : Place ℂ F → ℝ) (p q : Place ℂ F) {z : ℂ}
    (_hz : z ∈ (chart p).target) (hq : (chart p).symm z ∈ (chart q).source) :
    partitionChart f p z =
      partitionChart f q ((chart q) ((chart p).symm z)) := by
  have hz' : (extChartAt 𝓘(ℂ, ℂ) p).symm z = (chart p).symm z :=
    chart_symm_apply_eq_extChartAt_symm p z
  have hq' : (extChartAt 𝓘(ℂ, ℂ) q).symm ((chart q) ((chart p).symm z)) =
      (chart q).symm ((chart q) ((chart p).symm z)) :=
    chart_symm_apply_eq_extChartAt_symm q _
  rw [partitionChart, partitionChart, hz', hq', (chart q).left_inv hq]

/-- The density `|coeff|²` transforms with the real Jacobian weight. -/
private lemma density_transition
    (p q : Place ℂ F) {z : ℂ} (hz : z ∈ (chart p).target)
    (hq : (chart p).symm z ∈ (chart q).source) (θ₁ θ₂ : Ω[F⁄ℂ]) :
    coeffIn (chart p) θ₁ z * conj (coeffIn (chart p) θ₂ z) =
      (((|(fderiv ℝ ((chart q) ∘ (chart p).symm) z).det| : ℝ) : ℂ) *
        (coeffIn (chart q) θ₁ ((chart q) ((chart p).symm z)) *
          conj (coeffIn (chart q) θ₂ ((chart q) ((chart p).symm z))))) := by
  let Q := (chart p).symm z
  have hQp : Q ∈ (chart p).source := (chart p).map_target hz
  have hzQ : (chart p) Q = z := (chart p).right_inv hz
  have hzτ : (chart q) ((chart p).symm z) = (chart q) Q := rfl
  have h := coeffIn_product_transition p q hQp hq θ₁ θ₂
  rw [hzQ] at h
  simpa [Q, hzτ] using h

-- Keep the chart coefficient continuous on the whole chart target.
include hfg hF in
lemma continuousOn_coeffIn_chart (p : Place ℂ F) {θ : Ω[F⁄ℂ]}
    (hθ : θ ∈ regularDifferentials ℂ F) :
    ContinuousOn (coeffIn (chart p) θ) (chart p).target := by
  intro z hz
  let e : OpenPartialHomeomorph (Place ℂ F) ℂ := chart p
  let Q : Place ℂ F := e.symm z
  have hQsrc : Q ∈ e.source := e.map_target hz
  have hQsrcEx : Q ∈ (extChartAt 𝓘(ℂ, ℂ) p).source := by
    simpa [e, chart_source_eq_extChartAt] using hQsrc
  have hQord : 0 ≤ Q.ordDifferential θ :=
    ordDifferential_nonneg_of_mem_regular' hθ Q
  have hza : AnalyticAt ℂ (e ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm)
      (extChartAt 𝓘(ℂ, ℂ) Q Q) := by
    have h := Place.analyticAt_coordChange Q p Q
      (mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) Q) hQsrcEx
    simpa [e, chart] using h
  have hzd : deriv (e ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm)
      (extChartAt 𝓘(ℂ, ℂ) Q Q) ≠ 0 := by
    have h := AlgebraicCurve.FibreSumProof.deriv_coordChange_ne_zero p Q hQsrcEx
    simpa [e, chart] using h
  have hnear := (CellCoeffProof.coeff_eq_near (F := F) hfg hF e hQsrc hza hzd hQord).2
  have hzQ : z = e Q := (e.right_inv hz).symm
  rw [hzQ]
  exact hnear.continuousAt.continuousWithinAt

/-- The chart-integral (intrinsic) Hermitian pairing on regular differentials,
computed from a chart-disk cover and a subordinate smooth partition of unity. -/
noncomputable def intrinsicPair (𝒟 : ChartDiskCover (Place ℂ F))
    (ρ : SmoothCoverPartition 𝒟)
    (θ₁ θ₂ : ↥(regularDifferentials ℂ F)) : ℂ :=
  ∑ i : Fin 𝒟.n,
    ∫ z in chartTarget 𝒟 i,
      partitionRead ρ.rho (𝒟.center i) i z *
        coeffIn (chart (𝒟.center i)) (θ₁ : Ω[F⁄ℂ]) z *
          conj (coeffIn (chart (𝒟.center i)) (θ₂ : Ω[F⁄ℂ]) z)

/-! ## Integrability and independence statements for `intrinsicPair` -/

include hfg hF in
private lemma continuousOn_density_chart (p : Place ℂ F)
    {θ₁ θ₂ : Ω[F⁄ℂ]}
    (hθ₁ : θ₁ ∈ regularDifferentials ℂ F)
    (hθ₂ : θ₂ ∈ regularDifferentials ℂ F) :
    ContinuousOn
      (fun z : ℂ => coeffIn (chart p) θ₁ z * conj (coeffIn (chart p) θ₂ z))
      (chart p).target := by
  have h1 := continuousOn_coeffIn_chart (F := F) hfg hF p hθ₁
  have h2 := continuousOn_coeffIn_chart (F := F) hfg hF p hθ₂
  exact h1.mul (Complex.continuous_conj.comp_continuousOn' h2)

include hfg hF in
private lemma integrableOn_chartTarget_partition_mul_density
    (𝒟 : ChartDiskCover (Place ℂ F)) (i : Fin 𝒟.n)
    (f g : Place ℂ F → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) (∞ : ℕ∞ω) f)
    (hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) (∞ : ℕ∞ω) g)
    {θ₁ θ₂ : Ω[F⁄ℂ]}
    (hθ₁ : θ₁ ∈ regularDifferentials ℂ F)
    (hθ₂ : θ₂ ∈ regularDifferentials ℂ F) :
    IntegrableOn
      (fun z : ℂ => partitionChart f (𝒟.center i) z *
        partitionChart g (𝒟.center i) z *
          (coeffIn (chart (𝒟.center i)) θ₁ z *
            conj (coeffIn (chart (𝒟.center i)) θ₂ z)))
      (chartTarget 𝒟 i) volume := by
  let p := 𝒟.center i
  have hpc : ContinuousOn (partitionChart f p) (chart p).target :=
    (partitionChart_contDiffOn f hf p).continuousOn
  have hgc : ContinuousOn (partitionChart g p) (chart p).target :=
    (partitionChart_contDiffOn g hg p).continuousOn
  have hden : ContinuousOn
      (fun z : ℂ => coeffIn (chart p) θ₁ z * conj (coeffIn (chart p) θ₂ z))
      (chart p).target :=
    continuousOn_density_chart (F := F) hfg hF p hθ₁ hθ₂
  have hprod : ContinuousOn
      (fun z : ℂ => partitionChart f p z * partitionChart g p z *
        (coeffIn (chart p) θ₁ z * conj (coeffIn (chart p) θ₂ z)))
      (chart p).target :=
    (hpc.mul hgc).mul hden
  have hclosed : Metric.closedBall (extChartAt 𝓘(ℂ, ℂ) p p) (𝒟.innerRadius i) ⊆
      (chart p).target := by
    rw [chart_target_eq_extChartAt p]
    exact 𝒟.closedBall_inner_subset_target i
  have hintClosed : IntegrableOn
      (fun z : ℂ => partitionChart f p z * partitionChart g p z *
        (coeffIn (chart p) θ₁ z * conj (coeffIn (chart p) θ₂ z)))
      (Metric.closedBall (extChartAt 𝓘(ℂ, ℂ) p p) (𝒟.innerRadius i)) volume :=
    (hprod.mono hclosed).integrableOn_compact (isCompact_closedBall _ _)
  refine hintClosed.mono_set ?_
  intro z hz
  have hzball : z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) p p) (𝒟.innerRadius i) := by
    have hz' := (CechDolbeaultLocal.mem_chartTarget_iff 𝒟 i).mp hz
    simpa [p] using hz'
  exact Metric.ball_subset_closedBall hzball

private lemma sum_partitionChart_eq_one
    {𝒟 : ChartDiskCover (Place ℂ F)} (σ : SmoothCoverPartition 𝒟)
    (p : Place ℂ F) {z : ℂ} :
    ∑ j : Fin 𝒟.n, partitionChart (σ.rho j) p z = 1 := by
  have hsum := σ.sum_eq_one ((extChartAt 𝓘(ℂ, ℂ) p).symm z)
  calc
    ∑ j : Fin 𝒟.n, partitionChart (σ.rho j) p z =
        ((∑ j : Fin 𝒟.n, σ.rho j ((extChartAt 𝓘(ℂ, ℂ) p).symm z) : ℝ) : ℂ) := by
      simp [partitionChart, Complex.ofReal_sum]
    _ = 1 := by
      rw [hsum]
      simp

private lemma setIntegral_chartTarget_eq_target
    (𝒟 : ChartDiskCover (Place ℂ F)) (i : Fin 𝒟.n) {φ : ℂ → ℂ}
    (hφ : Function.support φ ∩ (chart (𝒟.center i)).target ⊆ chartTarget 𝒟 i) :
    ∫ w in chartTarget 𝒟 i, φ w =
      ∫ w in (chart (𝒟.center i)).target, φ w := by
  have hsub : chartTarget 𝒟 i ⊆ (chart (𝒟.center i)).target := by
    rw [chart_target_eq_extChartAt]
    exact chartTarget_subset_target (𝒟 := 𝒟) i
  have hzero : ∀ w ∈ (chart (𝒟.center i)).target \ chartTarget 𝒟 i, φ w = 0 := by
    intro w hw
    by_contra hne
    exact hw.2 (hφ ⟨Function.mem_support.mpr hne, hw.1⟩)
  symm
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    ((chart (𝒟.center i)).open_target.measurableSet) hsub hzero

/-- **Partition and chart-cover independence of `intrinsicPair`.** -/
theorem intrinsicPair_independent
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (𝒟 : ChartDiskCover (Place ℂ F))
    (ρ : SmoothCoverPartition 𝒟)
    (𝒟' : ChartDiskCover (Place ℂ F))
    (σ : SmoothCoverPartition 𝒟')
    (θ₁ θ₂ : ↥(regularDifferentials ℂ F)) :
    intrinsicPair 𝒟 ρ θ₁ θ₂ = intrinsicPair 𝒟' σ θ₁ θ₂ := by
  classical
  let P : Fin 𝒟.n → Place ℂ F := 𝒟.center
  let Q : Fin 𝒟'.n → Place ℂ F := 𝒟'.center
  let den : Place ℂ F → ℂ → ℂ := fun p z =>
    coeffIn (chart p) (θ₁ : Ω[F⁄ℂ]) z * conj (coeffIn (chart p) (θ₂ : Ω[F⁄ℂ]) z)
  let T1 : Fin 𝒟.n → Fin 𝒟'.n → ℂ → ℂ := fun i j z =>
    partitionChart (ρ.rho i) (P i) z * partitionChart (σ.rho j) (P i) z * den (P i) z
  let T2 : Fin 𝒟.n → Fin 𝒟'.n → ℂ → ℂ := fun i j w =>
    partitionChart (ρ.rho i) (Q j) w * partitionChart (σ.rho j) (Q j) w * den (Q j) w
  have hT1_int : ∀ i j, IntegrableOn (T1 i j) (chartTarget 𝒟 i) volume := by
    intro i j
    exact integrableOn_chartTarget_partition_mul_density (F := F) hfg hF 𝒟 i
      (ρ.rho i) (σ.rho j) (ρ.smooth i) (σ.smooth j) θ₁.2 θ₂.2
  have hT2_int : ∀ i j, IntegrableOn (T2 i j) (chartTarget 𝒟' j) volume := by
    intro i j
    exact integrableOn_chartTarget_partition_mul_density (F := F) hfg hF 𝒟' j
      (ρ.rho i) (σ.rho j) (ρ.smooth i) (σ.smooth j) θ₁.2 θ₂.2
  have hI1 : intrinsicPair 𝒟 ρ θ₁ θ₂ =
      ∑ i : Fin 𝒟.n, ∑ j : Fin 𝒟'.n, ∫ z in chartTarget 𝒟 i, T1 i j z := by
    unfold intrinsicPair
    simp only [partitionRead, mul_assoc]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpt : Set.EqOn
        (fun z : ℂ => partitionChart (ρ.rho i) (𝒟.center i) z *
          (coeffIn (chart (𝒟.center i)) (θ₁ : Ω[F⁄ℂ]) z *
            conj (coeffIn (chart (𝒟.center i)) (θ₂ : Ω[F⁄ℂ]) z)))
        (fun z : ℂ => ∑ j : Fin 𝒟'.n, T1 i j z) (chartTarget 𝒟 i) := by
      intro z hz
      have hsum : ∑ j : Fin 𝒟'.n, partitionChart (σ.rho j) (𝒟.center i) z = 1 :=
        sum_partitionChart_eq_one σ (𝒟.center i)
      simp only [T1, P, den]
      calc
        partitionChart (ρ.rho i) (𝒟.center i) z *
            (coeffIn (chart (𝒟.center i)) (θ₁ : Ω[F⁄ℂ]) z *
              conj (coeffIn (chart (𝒟.center i)) (θ₂ : Ω[F⁄ℂ]) z)) =
            (partitionChart (ρ.rho i) (𝒟.center i) z *
              (∑ j : Fin 𝒟'.n, partitionChart (σ.rho j) (𝒟.center i) z)) *
                (coeffIn (chart (𝒟.center i)) (θ₁ : Ω[F⁄ℂ]) z *
                  conj (coeffIn (chart (𝒟.center i)) (θ₂ : Ω[F⁄ℂ]) z)) := by
              rw [hsum, mul_one]
        _ = ∑ j : Fin 𝒟'.n, T1 i j z := by
              rw [Finset.mul_sum, Finset.sum_mul]
    refine (setIntegral_congr_fun
      (CechDolbeaultLocal.isOpen_chartTarget 𝒟 i).measurableSet hpt).trans ?_
    rw [integral_finsetSum (Finset.univ)]
    intro j _
    exact hT1_int i j
  have hI2 : intrinsicPair 𝒟' σ θ₁ θ₂ =
      ∑ j : Fin 𝒟'.n, ∑ i : Fin 𝒟.n, ∫ w in chartTarget 𝒟' j, T2 i j w := by
    unfold intrinsicPair
    simp only [partitionRead, mul_assoc]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpt : Set.EqOn
        (fun w : ℂ => partitionChart (σ.rho j) (𝒟'.center j) w *
          (coeffIn (chart (𝒟'.center j)) (θ₁ : Ω[F⁄ℂ]) w *
            conj (coeffIn (chart (𝒟'.center j)) (θ₂ : Ω[F⁄ℂ]) w)))
        (fun w : ℂ => ∑ i : Fin 𝒟.n, T2 i j w) (chartTarget 𝒟' j) := by
      intro w hw
      have hsum : ∑ i : Fin 𝒟.n, partitionChart (ρ.rho i) (𝒟'.center j) w = 1 :=
        sum_partitionChart_eq_one ρ (𝒟'.center j)
      simp only [T2, Q, den]
      calc
        partitionChart (σ.rho j) (𝒟'.center j) w *
            (coeffIn (chart (𝒟'.center j)) (θ₁ : Ω[F⁄ℂ]) w *
              conj (coeffIn (chart (𝒟'.center j)) (θ₂ : Ω[F⁄ℂ]) w)) =
            (partitionChart (σ.rho j) (𝒟'.center j) w *
              (∑ i : Fin 𝒟.n, partitionChart (ρ.rho i) (𝒟'.center j) w)) *
                (coeffIn (chart (𝒟'.center j)) (θ₁ : Ω[F⁄ℂ]) w *
                  conj (coeffIn (chart (𝒟'.center j)) (θ₂ : Ω[F⁄ℂ]) w)) := by
              rw [hsum, mul_one]
        _ = ∑ i : Fin 𝒟.n, T2 i j w := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [T2]
              ring
    refine (setIntegral_congr_fun
      (CechDolbeaultLocal.isOpen_chartTarget 𝒟' j).measurableSet hpt).trans ?_
    rw [integral_finsetSum (Finset.univ)]
    intro i _
    exact hT2_int i j
  rw [hI1, hI2]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  let D : Set ℂ := chartImage (P i)
    ((𝒟.innerDisk i ⊓ 𝒟'.innerDisk j : Opens (Place ℂ F)))
  have hDopen : IsOpen D := isOpen_chartImage (P i)
    (fun x hx => 𝒟.inner_subset_chart_source i hx.1)
  have hDsub_target_i : D ⊆ chartTarget 𝒟 i := by
    rintro z ⟨x, hx, rfl⟩
    exact ⟨x, hx.1, rfl⟩
  have hDsub : D ⊆ (chart (P i)).target := by
    intro z hz
    have hz' := chartTarget_subset_target (𝒟 := 𝒟) i (hDsub_target_i hz)
    simpa [chart_target_eq_extChartAt] using hz'
  have hDq : ∀ z ∈ D, (chart (P i)).symm z ∈ (chart (Q j)).source := by
    rintro z ⟨x, hx, rfl⟩
    have hxsrc : x ∈ (chart (Q j)).source := by
      have h := 𝒟'.inner_subset_chart_source j hx.2
      simpa [chart_source_eq_extChartAt] using h
    have hsymm : (chart (P i)).symm (extChartAt 𝓘(ℂ, ℂ) (P i) x) = x := by
      rw [chart_symm_apply_eq_extChartAt_symm]
      exact (extChartAt 𝓘(ℂ, ℂ) (P i)).left_inv (𝒟.inner_subset_chart_source i hx.1)
    rwa [hsymm]
  have hT1_supp : Function.support (T1 i j) ∩ chartTarget 𝒟 i ⊆ D := by
    rintro z ⟨hznz, hzT⟩
    by_contra hzD
    have hP : (extChartAt 𝓘(ℂ, ℂ) (P i)).symm z ∉ Function.support (σ.rho j) := by
      intro hmem
      have hxin : (extChartAt 𝓘(ℂ, ℂ) (P i)).symm z ∈
          ((𝒟'.innerDisk j : Opens (Place ℂ F)) : Set (Place ℂ F)) :=
        σ.support j (subset_tsupport (σ.rho j) hmem)
      have hzD' : z ∈ D :=
        ⟨(extChartAt 𝓘(ℂ, ℂ) (P i)).symm z,
          Opens.mem_inf.mpr ⟨
            CechDolbeaultLocal.extChartAt_symm_mem_innerDisk_of_mem_chartTarget i hzT,
            hxin⟩,
          (extChartAt 𝓘(ℂ, ℂ) (P i)).right_inv
            (chartTarget_subset_target (𝒟 := 𝒟) i hzT)⟩
      exact hzD hzD'
    have hzero := partitionChart_eq_zero_of_notMem_support (σ.rho j) (P i) hP
    apply hznz
    simp [T1, hzero]
  have hT2_supp : Function.support (T2 i j) ∩ (chart (Q j)).target ⊆
      ((chart (Q j)) ∘ (chart (P i)).symm) '' D := by
    rintro w ⟨hwnz, hwT⟩
    have hσ : partitionChart (σ.rho j) (Q j) w ≠ 0 := by
      intro h0
      apply hwnz
      simp [T2, h0]
    have hρ : partitionChart (ρ.rho i) (Q j) w ≠ 0 := by
      intro h0
      apply hwnz
      simp [T2, h0]
    have hPσ : (extChartAt 𝓘(ℂ, ℂ) (Q j)).symm w ∈
        ((𝒟'.innerDisk j : Opens (Place ℂ F)) : Set (Place ℂ F)) := by
      have hmem : (extChartAt 𝓘(ℂ, ℂ) (Q j)).symm w ∈ Function.support (σ.rho j) := by
        intro hnot
        exact hσ (by rw [partitionChart, hnot]; simp)
      exact σ.support j (subset_tsupport (σ.rho j) hmem)
    have hPρ : (extChartAt 𝓘(ℂ, ℂ) (Q j)).symm w ∈
        ((𝒟.innerDisk i : Opens (Place ℂ F)) : Set (Place ℂ F)) := by
      have hmem : (extChartAt 𝓘(ℂ, ℂ) (Q j)).symm w ∈ Function.support (ρ.rho i) := by
        intro hnot
        exact hρ (by rw [partitionChart, hnot]; simp)
      exact ρ.support i (subset_tsupport (ρ.rho i) hmem)
    let x := (extChartAt 𝓘(ℂ, ℂ) (Q j)).symm w
    have hwTex : w ∈ (extChartAt 𝓘(ℂ, ℂ) (Q j)).target := by
      simpa [chart_target_eq_extChartAt] using hwT
    have hzD : extChartAt 𝓘(ℂ, ℂ) (P i) x ∈ D :=
      ⟨x, Opens.mem_inf.mpr ⟨hPρ, hPσ⟩, rfl⟩
    refine ⟨extChartAt 𝓘(ℂ, ℂ) (P i) x, hzD, ?_⟩
    simp only [Function.comp_apply, chart_symm_apply_eq_extChartAt_symm]
    rw [(extChartAt 𝓘(ℂ, ℂ) (P i)).left_inv (𝒟.inner_subset_chart_source i hPρ)]
    dsimp [x]
    simpa [chart] using (extChartAt 𝓘(ℂ, ℂ) (Q j)).right_inv hwTex
  have hτD_subset : ((chart (Q j)) ∘ (chart (P i)).symm) '' D ⊆ chartTarget 𝒟' j := by
    rintro w ⟨z, hz, rfl⟩
    rcases hz with ⟨x, hx, rfl⟩
    refine ⟨x, hx.2, ?_⟩
    simp only [Function.comp_apply, chart_symm_apply_eq_extChartAt_symm]
    rw [(extChartAt 𝓘(ℂ, ℂ) (P i)).left_inv (𝒟.inner_subset_chart_source i hx.1)]
    exact chart_apply_eq_extChartAt (Q j) x
  have hT2_supp_target : Function.support (T2 i j) ∩ (chart (Q j)).target ⊆
      chartTarget 𝒟' j :=
    hT2_supp.trans hτD_subset
  have htrans_eq : ∫ z in chartTarget 𝒟 i, T1 i j z =
      ∫ w in chartTarget 𝒟' j, T2 i j w := by
    have hzero_i : ∀ z ∈ chartTarget 𝒟 i \ D, T1 i j z = 0 := by
      intro z hz
      by_contra hne
      exact hz.2 (hT1_supp ⟨Function.mem_support.mpr hne, hz.1⟩)
    have hleft : ∫ z in chartTarget 𝒟 i, T1 i j z = ∫ z in D, T1 i j z :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        ((CechDolbeaultLocal.isOpen_chartTarget 𝒟 i).measurableSet) hDsub_target_i hzero_i
    have htarget2 : ∫ w in chartTarget 𝒟' j, T2 i j w =
        ∫ w in (chart (Q j)).target, T2 i j w :=
      setIntegral_chartTarget_eq_target 𝒟' j hT2_supp_target
    have hchange := integral_chartTransition_general (P i) (Q j) hDopen hDsub hDq
      (T2 i j) hT2_supp
    have hpoint : Set.EqOn (T1 i j)
        (fun z : ℂ => |(fderiv ℝ ((chart (Q j)) ∘ (chart (P i)).symm) z).det| •
          T2 i j (((chart (Q j)) ∘ (chart (P i)).symm) z)) D := by
      intro z hz
      have hzT : z ∈ (chart (P i)).target := hDsub hz
      have hq : (chart (P i)).symm z ∈ (chart (Q j)).source := hDq z hz
      have hρp := partitionChart_eq_chartTransition (ρ.rho i) (P i) (Q j) hzT hq
      have hσp := partitionChart_eq_chartTransition (σ.rho j) (P i) (Q j) hzT hq
      have hdenp := density_transition (P i) (Q j) hzT hq (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ])
      simp only [T1, T2, den, hρp, hσp, hdenp, Complex.real_smul, Function.comp_apply]
      ring
    have hright : ∫ z in D, T1 i j z =
        ∫ z in D, |(fderiv ℝ ((chart (Q j)) ∘ (chart (P i)).symm) z).det| •
          T2 i j (((chart (Q j)) ∘ (chart (P i)).symm) z) := by
      refine setIntegral_congr_fun hDopen.measurableSet ?_
      exact hpoint
    have hchange' : ∫ w in (chart (Q j)).target, T2 i j w =
        ∫ z in D, |(fderiv ℝ ((chart (Q j)) ∘ (chart (P i)).symm) z).det| •
          T2 i j (((chart (Q j)) ∘ (chart (P i)).symm) z) := hchange
    calc
      ∫ z in chartTarget 𝒟 i, T1 i j z = ∫ z in D, T1 i j z := hleft
      _ = ∫ z in D, |(fderiv ℝ ((chart (Q j)) ∘ (chart (P i)).symm) z).det| •
          T2 i j (((chart (Q j)) ∘ (chart (P i)).symm) z) := hright
      _ = ∫ w in (chart (Q j)).target, T2 i j w := hchange'.symm
      _ = ∫ w in chartTarget 𝒟' j, T2 i j w := htarget2.symm
  exact htrans_eq

/-! ## Measure zero of radial boundaries and cell boundaries -/

/-- A set in `ℂ` whose two-dimensional Hausdorff measure vanishes also has vanishing
Lebesgue measure. -/
private lemma volume_complex_eq_zero_of_hausdorffMeasure_two_eq_zero {s : Set ℂ}
    (hs : MeasureTheory.Measure.hausdorffMeasure 2 s = 0) : volume s = 0 := by
  have hvol : (volume : Measure ℂ) =
      (MeasureTheory.Measure.euclideanHausdorffMeasure 2 : Measure ℂ) := by
    rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℂ),
      Complex.finrank_real_complex]
  rw [hvol, MeasureTheory.Measure.euclideanHausdorffMeasure_def]
  rw [Measure.smul_apply]
  have hs' : MeasureTheory.Measure.hausdorffMeasure ((2 : ℕ) : ℝ) s = 0 := by
    simpa using hs
  rw [hs']
  simp

/-- The radial loop is `C¹` on each angular arc of a `RadialRegion`. -/
private lemma contDiffOn_loop_arc (R : AlgebraicCurve.RadialRegion) (k : Fin R.N) :
    ContDiffOn ℝ 1 R.loop (R.arcIcc k) := by
  have hr : ContDiffOn ℝ 1 R.r (R.arcIcc k) :=
    (R.hC2 k).of_le (by norm_num)
  have hrC : ContDiffOn ℝ 1 (fun φ : ℝ => (R.r φ : ℂ)) (R.arcIcc k) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hr
  have hφ : ContDiffOn ℝ 1 (fun φ : ℝ => (φ : ℂ) * Complex.I) (R.arcIcc k) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_id).mul contDiffOn_const
  have hexp : ContDiffOn ℝ 1 (fun φ : ℝ => Complex.exp ((φ : ℂ) * Complex.I))
      (R.arcIcc k) := hφ.cexp
  have hfun : R.loop = fun φ : ℝ =>
      R.q + (R.r φ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    funext φ
    simp [AlgebraicCurve.RadialRegion.loop]
  rw [hfun]
  exact contDiffOn_const.add (hrC.mul hexp)

/-- The angular intervals of a `RadialRegion` cover the whole period. -/
private lemma radial_exists_mem_arcIcc (R : AlgebraicCurve.RadialRegion) {φ : ℝ}
    (hφ : φ ∈ Icc (0 : ℝ) (2 * π)) :
    ∃ k : Fin R.N, φ ∈ R.arcIcc k := by
  have hNpos : 0 < R.N := by
    by_contra h
    have h0 : R.N = 0 := Nat.eq_zero_of_not_pos h
    have hlast_eq : (Fin.last R.N : Fin (R.N + 1)) = 0 := by
      ext
      simp [Fin.last, h0]
    have hzero : (0 : ℝ) = 2 * π := by
      calc
        (0 : ℝ) = R.φs 0 := R.hφ0.symm
        _ = R.φs (Fin.last R.N) := by rw [hlast_eq]
        _ = 2 * π := R.hφN
    linarith [Real.pi_pos]
  classical
  let S : Finset (Fin R.N) :=
    Finset.univ.filter (fun k => R.φs k.castSucc ≤ φ)
  have hne : S.Nonempty := by
    refine ⟨⟨0, hNpos⟩, ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [R.hφ0] using hφ.1
  let k := S.max' hne
  have hkS : k ∈ S := Finset.max'_mem S hne
  have hkle : R.φs k.castSucc ≤ φ := (Finset.mem_filter.mp hkS).2
  refine ⟨k, hkle, ?_⟩
  by_contra hle
  have hlt : R.φs k.succ < φ := lt_of_not_ge hle
  by_cases hkn : k.val + 1 < R.N
  · let k' : Fin R.N := ⟨k.val + 1, hkn⟩
    have hk'cast : k'.castSucc = k.succ := by
      ext
      simp [Fin.castSucc, Fin.succ, k']
    have hk'le : R.φs k'.castSucc ≤ φ := by
      rw [hk'cast]
      exact hlt.le
    have hk'mem : k' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'le⟩
    have hmax : k' ≤ k := Finset.le_max' S k' hk'mem
    have hval : k'.val ≤ k.val := hmax
    simp [k'] at hval
  · have hval : k.val + 1 = R.N := by omega
    have hsucc_last : k.succ = Fin.last R.N := by
      ext
      simp [Fin.succ, Fin.last, hval]
    have htop : R.φs k.succ = 2 * π := by
      rw [hsucc_last]
      exact R.hφN
    rw [htop] at hlt
    exact (not_lt_of_ge hφ.2) hlt

/-- The topological boundary of a radial region is a finite union of angular arcs. -/
private lemma radial_K_sdiff_Kint_subset_arcs (R : AlgebraicCurve.RadialRegion) :
    R.K \ R.Kint ⊆ ⋃ k : Fin R.N, R.arcSet k := by
  intro z hz
  rcases hz with ⟨hzK, hzKint⟩
  rw [CellPeriods.K_eq_image R] at hzK
  obtain ⟨⟨φ, t⟩, hmem, rfl⟩ := hzK
  have hφI : φ ∈ Icc (0 : ℝ) (2 * π) := hmem.1
  have htI : t ∈ Icc (0 : ℝ) 1 := hmem.2
  have ht : t = 1 := by
    by_contra htne
    have hlt : t < 1 := lt_of_le_of_ne htI.2 htne
    apply hzKint
    have hpos : 0 < R.r φ := R.hpos φ
    change ‖(R.q + ((t * R.r φ : ℝ) : ℂ) * exp ((φ : ℂ) * I)) - R.q‖ <
      R.r (arg ((R.q + ((t * R.r φ : ℝ) : ℂ) * exp ((φ : ℂ) * I)) - R.q))
    rw [add_sub_cancel_left]
    rcases htI.1.lt_or_eq with htpos | ht0
    · have hpos' : 0 < t * R.r φ := mul_pos htpos hpos
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos',
        Complex.norm_exp_ofReal_mul_I, mul_one,
        CellPeriods.periodic_apply_arg R.hper hpos' φ]
      nlinarith
    · rw [← ht0]
      simp [Complex.arg_zero, R.hpos 0]
  have hzloop : R.q + ((t * R.r φ : ℝ) : ℂ) * exp ((φ : ℂ) * I) = R.loop φ := by
    rw [ht]
    simp [AlgebraicCurve.RadialRegion.loop]
  obtain ⟨k, hk⟩ := radial_exists_mem_arcIcc R hφI
  rw [Set.mem_iUnion]
  refine ⟨k, ?_⟩
  refine ⟨φ, hk, ?_⟩
  exact hzloop.symm

/-- Each angular arc image has two-dimensional Hausdorff measure zero. -/
private lemma hausdorffMeasure_two_arcSet_zero (R : AlgebraicCurve.RadialRegion)
    (k : Fin R.N) :
    MeasureTheory.Measure.hausdorffMeasure 2 (R.arcSet k) = 0 := by
  have hdim : dimH (R.arcIcc k) < ((2 : NNReal) : ENNReal) := by
    calc
      dimH (R.arcIcc k) ≤ dimH (Set.univ : Set ℝ) := dimH_mono (subset_univ _)
      _ = 1 := Real.dimH_univ
      _ < 2 := by norm_num
  have hzero : MeasureTheory.Measure.hausdorffMeasure 2 (R.arcIcc k) = 0 := by
    have h := hausdorffMeasure_of_dimH_lt (d := (2 : NNReal)) hdim
    rw [show ((2 : NNReal) : ℝ) = 2 by norm_num] at h
    exact h
  have hdiff : DifferentiableOn ℝ R.loop (R.arcIcc k) :=
    (contDiffOn_loop_arc R k).differentiableOn (by norm_num)
  rw [AlgebraicCurve.RadialRegion.arcSet]
  exact hdiff.hausdorffMeasure_image_eq_zero (d := 2) (by norm_num : (0 : ℝ) ≤ 2) hzero

/-- **Boundary measure zero.**  The boundary `R.K \ R.Kint` of a radial region is
two-dimensional Lebesgue-null in chart coordinates. -/
theorem radialRegion_boundary_measure_zero (R : AlgebraicCurve.RadialRegion) :
    volume (R.K \ R.Kint) = 0 := by
  have hsub := radial_K_sdiff_Kint_subset_arcs R
  have hmeas : volume (⋃ k : Fin R.N, R.arcSet k) = 0 := by
    refine measure_iUnion_null ?_
    intro k
    exact volume_complex_eq_zero_of_hausdorffMeasure_two_eq_zero
      (hausdorffMeasure_two_arcSet_zero R k)
  exact measure_mono_null hsub hmeas

/-- **Boundary measure zero for a cell.**  The radial boundary of every cell has
two-dimensional Lebesgue measure zero in the cell's own analytic chart. -/
theorem cell_boundary_measure_zero (C : AlgebraicCurve.Cell F) :
    volume (C.R.K \ C.R.Kint) = 0 :=
  radialRegion_boundary_measure_zero C.R

/-! ## Analytic chart transitions from arbitrary analytic charts -/

private lemma analyticAt_chart_at (p Q : Place ℂ F) (hQ : Q ∈ (chart p).source) :
    AnalyticAt ℂ ((chart p) ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm)
      (extChartAt 𝓘(ℂ, ℂ) Q Q) := by
  have h := Place.analyticAt_coordChange Q p Q
    (mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) Q)
    (by simpa [chart_source_eq_extChartAt] using hQ)
  simpa [chart] using h

private lemma deriv_chart_at_ne_zero (p Q : Place ℂ F) (hQ : Q ∈ (chart p).source) :
    deriv ((chart p) ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm)
      (extChartAt 𝓘(ℂ, ℂ) Q Q) ≠ 0 := by
  have h := AlgebraicCurve.FibreSumProof.deriv_coordChange_ne_zero p Q
    (by simpa [chart_source_eq_extChartAt] using hQ)
  simpa [chart] using h

/-- The inverse chart map of an analytic chart is analytic at the image point. -/
private lemma analyticAt_inv_of_analytic (ζ : OpenPartialHomeomorph (Place ℂ F) ℂ)
    {Q : Place ℂ F} (hQ : Q ∈ ζ.source)
    (hζa : AnalyticAt ℂ (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm)
      (extChartAt 𝓘(ℂ, ℂ) Q Q))
    (hζd : deriv (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm)
      (extChartAt 𝓘(ℂ, ℂ) Q Q) ≠ 0) :
    AnalyticAt ℂ ((extChartAt 𝓘(ℂ, ℂ) Q) ∘ ζ.symm) (ζ Q) := by
  have hQchart : Q ∈ (chart Q).source := by
    simp [chart_source_eq_extChartAt]
  have hchartA := analyticAt_chart_at Q Q hQchart
  have h := CellPeriods.analyticAt_transition ζ (chart Q) hQ hζa hζd hchartA
  simpa [chart] using h

/-- The chart-coefficient transition law for two arbitrary analytic charts. -/
private lemma coeffIn_transition_analytic
    (ζ₁ ζ₂ : OpenPartialHomeomorph (Place ℂ F) ℂ) {Q : Place ℂ F}
    (hQ₁ : Q ∈ ζ₁.source) (hQ₂ : Q ∈ ζ₂.source)
    (hζ₁a : AnalyticAt ℂ (ζ₁ ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm)
      (extChartAt 𝓘(ℂ, ℂ) Q Q))
    (hζ₁d : deriv (ζ₁ ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm)
      (extChartAt 𝓘(ℂ, ℂ) Q Q) ≠ 0)
    (hζ₂a : AnalyticAt ℂ (ζ₂ ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm)
      (extChartAt 𝓘(ℂ, ℂ) Q Q))
    (hζ₂d : deriv (ζ₂ ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm)
      (extChartAt 𝓘(ℂ, ℂ) Q Q) ≠ 0)
    (θ : Ω[F⁄ℂ]) :
    coeffIn ζ₁ θ (ζ₁ Q) =
      coeffIn ζ₂ θ (ζ₂ Q) * deriv (ζ₂ ∘ ζ₁.symm) (ζ₁ Q) := by
  let z := ζ₁ Q
  let w := ζ₂ Q
  let τ := ζ₂ ∘ ζ₁.symm
  let eQ := extChartAt 𝓘(ℂ, ℂ) Q
  have hzT : z ∈ ζ₁.target := ζ₁.map_source hQ₁
  have hwT : w ∈ ζ₂.target := ζ₂.map_source hQ₂
  have hτz : τ z = w := by
    dsimp [τ, z, w]
    rw [ζ₁.left_inv hQ₁]
  have hp := CellPeriods.coeff_apply_self ζ₁ hQ₁ θ
  have hq := CellPeriods.coeff_apply_self ζ₂ hQ₂ θ
  rw [hp, hq]
  have hAnQ : AnalyticAt ℂ (eQ ∘ ζ₂.symm) w := by
    simpa [eQ, w] using analyticAt_inv_of_analytic ζ₂ hQ₂ hζ₂a hζ₂d
  have hτa : AnalyticAt ℂ τ z :=
    CellPeriods.analyticAt_transition ζ₁ ζ₂ hQ₁ hζ₁a hζ₁d hζ₂a
  have hqsrc : ∀ᶠ z' in 𝓝 z, ζ₁.symm z' ∈ ζ₂.source := by
    have hmem : ζ₁.symm z = Q := by
      dsimp [z]
      exact ζ₁.left_inv hQ₁
    have hsrc := ζ₂.open_source.mem_nhds hQ₂
    have hcont : ContinuousAt ζ₁.symm z :=
      (ζ₁.continuousOn_symm).continuousAt (ζ₁.open_target.mem_nhds hzT)
    rw [← hmem] at hsrc
    exact hcont.preimage_mem_nhds hsrc
  have hev : (eQ ∘ ζ₁.symm) =ᶠ[𝓝 z] (eQ ∘ ζ₂.symm) ∘ τ := by
    filter_upwards [hqsrc] with z' hq''
    show eQ (ζ₁.symm z') = eQ (ζ₂.symm (ζ₂ (ζ₁.symm z')))
    rw [ζ₂.left_inv hq'']
  have hAnQτ : AnalyticAt ℂ (eQ ∘ ζ₂.symm) (τ z) := by rwa [hτz]
  have hcomp : HasDerivAt ((eQ ∘ ζ₂.symm) ∘ τ)
      (deriv (eQ ∘ ζ₂.symm) w * deriv τ z) z := by
    have hc := (hAnQτ.differentiableAt.hasDerivAt).comp z hτa.differentiableAt.hasDerivAt
    rwa [hτz] at hc
  have hder : HasDerivAt (eQ ∘ ζ₁.symm)
      (deriv (eQ ∘ ζ₂.symm) w * deriv τ z) z :=
    hcomp.congr_of_eventuallyEq hev
  rw [hder.deriv]
  ring

/-- The product of two chart coefficients transforms with the real Jacobian weight,
for two arbitrary analytic charts. -/
private lemma density_transition_analytic
    (ζ₁ ζ₂ : OpenPartialHomeomorph (Place ℂ F) ℂ) {Q : Place ℂ F}
    (hQ₁ : Q ∈ ζ₁.source) (hQ₂ : Q ∈ ζ₂.source)
    (hζ₁a : AnalyticAt ℂ (ζ₁ ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm)
      (extChartAt 𝓘(ℂ, ℂ) Q Q))
    (hζ₁d : deriv (ζ₁ ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm)
      (extChartAt 𝓘(ℂ, ℂ) Q Q) ≠ 0)
    (hζ₂a : AnalyticAt ℂ (ζ₂ ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm)
      (extChartAt 𝓘(ℂ, ℂ) Q Q))
    (hζ₂d : deriv (ζ₂ ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm)
      (extChartAt 𝓘(ℂ, ℂ) Q Q) ≠ 0)
    (θ₁ θ₂ : Ω[F⁄ℂ]) :
    coeffIn ζ₁ θ₁ (ζ₁ Q) * conj (coeffIn ζ₁ θ₂ (ζ₁ Q)) =
      (((|(fderiv ℝ (ζ₂ ∘ ζ₁.symm) (ζ₁ Q)).det| : ℝ) : ℂ) *
        (coeffIn ζ₂ θ₁ (ζ₂ Q) * conj (coeffIn ζ₂ θ₂ (ζ₂ Q)))) := by
  rw [coeffIn_transition_analytic ζ₁ ζ₂ hQ₁ hQ₂ hζ₁a hζ₁d hζ₂a hζ₂d θ₁,
    coeffIn_transition_analytic ζ₁ ζ₂ hQ₁ hQ₂ hζ₁a hζ₁d hζ₂a hζ₂d θ₂]
  have hτa : AnalyticAt ℂ (ζ₂ ∘ ζ₁.symm) (ζ₁ Q) :=
    CellPeriods.analyticAt_transition ζ₁ ζ₂ hQ₁ hζ₁a hζ₁d hζ₂a
  have hdiff : DifferentiableAt ℂ (ζ₂ ∘ ζ₁.symm) (ζ₁ Q) := hτa.differentiableAt
  have hdet := abs_det_fderiv_complex' (ζ₂ ∘ ζ₁.symm) hdiff
  have hnorm : (deriv (ζ₂ ∘ ζ₁.symm) (ζ₁ Q) *
      conj (deriv (ζ₂ ∘ ζ₁.symm) (ζ₁ Q))) =
      ((|(fderiv ℝ (ζ₂ ∘ ζ₁.symm) (ζ₁ Q)).det| : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hdet]
  calc
    (coeffIn ζ₂ θ₁ (ζ₂ Q) * deriv (ζ₂ ∘ ζ₁.symm) (ζ₁ Q)) *
        conj (coeffIn ζ₂ θ₂ (ζ₂ Q) * deriv (ζ₂ ∘ ζ₁.symm) (ζ₁ Q)) =
      (coeffIn ζ₂ θ₁ (ζ₂ Q) * conj (coeffIn ζ₂ θ₂ (ζ₂ Q))) *
        (deriv (ζ₂ ∘ ζ₁.symm) (ζ₁ Q) *
          conj (deriv (ζ₂ ∘ ζ₁.symm) (ζ₁ Q))) := by
        rw [map_mul]; ring
    _ = _ := by rw [hnorm]; ring

/-- Change of variables for the image of an open set under the transition between
two arbitrary charts. -/
private lemma integral_image_chartTransition
    (e₁ e₂ : OpenPartialHomeomorph (Place ℂ F) ℂ)
    {D : Set ℂ} (hDopen : IsOpen D)
    (hDsub : D ⊆ e₁.target)
    (hDsrc : ∀ z ∈ D, e₁.symm z ∈ e₂.source)
    (hDana : ∀ z ∈ D, AnalyticAt ℂ (e₂ ∘ e₁.symm) z)
    (φ : ℂ → ℂ) :
    ∫ w in ((e₂ ∘ e₁.symm) '' D), φ w =
      ∫ z in D, |(fderiv ℝ (e₂ ∘ e₁.symm) z).det| • φ ((e₂ ∘ e₁.symm) z) := by
  classical
  let τ := e₂ ∘ e₁.symm
  refine MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) (f := τ) (f' := fun z => fderiv ℝ τ z) (s := D)
    hDopen.measurableSet ?_ ?_ φ
  · intro z hz
    have hdiff : DifferentiableAt ℝ τ z :=
      (hDana z hz).differentiableAt.restrictScalars ℝ
    exact hdiff.hasFDerivAt.hasFDerivWithinAt
  · intro z₁ hz₁ z₂ hz₂ h
    have h₁ : e₂ (e₁.symm z₁) = e₂ (e₁.symm z₂) := h
    have h₂ : e₁.symm z₁ = e₁.symm z₂ :=
      e₂.injOn (hDsrc z₁ hz₁) (hDsrc z₂ hz₂) h₁
    calc z₁ = e₁ (e₁.symm z₁) := (e₁.right_inv (hDsub hz₁)).symm
      _ = e₁ (e₁.symm z₂) := by rw [h₂]
      _ = z₂ := e₁.right_inv (hDsub hz₂)

private lemma isOpen_radialRegion_Kint (R : AlgebraicCurve.RadialRegion) :
    IsOpen R.Kint := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  rcases eq_or_ne z R.q with rfl | hzne
  · obtain ⟨m, M, hm, hmin, hmax⟩ :=
      CellPeriods.exists_bounds R.hcont R.hper R.hpos
    refine Filter.mem_of_superset (Metric.ball_mem_nhds R.q hm) ?_
    intro w hw
    have hw' : ‖w - R.q‖ < m := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    exact lt_of_lt_of_le hw' (hmin (arg (w - R.q)))
  · have hsubne : z - R.q ≠ 0 := sub_ne_zero.mpr hzne
    have hshift : ContinuousAt (fun w : ℂ => w - R.q) z :=
      continuousAt_id.sub continuousAt_const
    have harg0 : ContinuousAt (fun w : ℂ => R.r (arg w)) (z - R.q) :=
      CellPeriods.continuousAt_r_arg R.hcont R.hper hsubne
    have harg : ContinuousAt (fun w : ℂ => R.r (arg (w - R.q))) z :=
      harg0.comp (f := fun w : ℂ => w - R.q) (x := z) hshift
    have hfcont : ContinuousAt
        (fun w : ℂ => ‖w - R.q‖ - R.r (arg (w - R.q))) z :=
      (hshift.norm).sub harg
    have hz' : ‖z - R.q‖ - R.r (arg (z - R.q)) < 0 := sub_lt_zero.mpr hz
    have hnhd : {w : ℂ | ‖w - R.q‖ - R.r (arg (w - R.q)) < 0} ∈ 𝓝 z :=
      hfcont.preimage_mem_nhds (isOpen_Iio.mem_nhds hz')
    refine Filter.mem_of_superset hnhd fun w hw => ?_
    show ‖w - R.q‖ < R.r (arg (w - R.q))
    exact sub_lt_zero.mp hw

private lemma isOpen_cell_interior' (C : AlgebraicCurve.Cell F) :
    IsOpen C.interior' :=
  C.ζ.isOpen_image_symm_of_subset_target (isOpen_radialRegion_Kint C.R)
    (fun _ hz => C.hKt (CellPeriods.Kint_subset_K C.R hz))

private lemma cell_carrier_sdiff_interior_subset_skeleton (𝒟 : CellDissection F)
    {C : 𝒟.ιC} {x : Place ℂ F}
    (hx : x ∈ (𝒟.cell C).carrier) (hxi : x ∉ (𝒟.cell C).interior') :
    x ∈ 𝒟.skeleton := by
  rcases hx with ⟨z, hzK, rfl⟩
  have hznot : z ∉ (𝒟.cell C).R.Kint := by
    intro hzKint
    exact hxi ⟨z, hzKint, rfl⟩
  have hzbd : z ∈ (𝒟.cell C).R.K \ (𝒟.cell C).R.Kint := ⟨hzK, hznot⟩
  have hzarcs := radial_K_sdiff_Kint_subset_arcs (𝒟.cell C).R hzbd
  rw [Set.mem_iUnion] at hzarcs
  obtain ⟨k, hk⟩ := hzarcs
  rw [CellDissection.skeleton, Set.mem_iUnion]
  exact ⟨⟨C, k⟩, ⟨z, hk, rfl⟩⟩

private lemma volume_chart_image_skeleton_inter_zero (𝒟 : CellDissection F)
    (q : Place ℂ F) {U : Set (Place ℂ F)} (hU : U ⊆ (chart q).source) :
    volume ((chart q) '' (𝒟.skeleton ∩ U)) = 0 := by
  classical
  have hsub : (chart q) '' (𝒟.skeleton ∩ U) ⊆
      ⋃ p : (Σ C : 𝒟.ιC, Fin (𝒟.cell C).R.N),
        (chart q) '' ((𝒟.cell p.1).arc p.2 ∩ U) := by
    intro w hw
    rcases hw with ⟨x, hxskel, rfl⟩
    have hx := hxskel.1
    rw [CellDissection.skeleton, Set.mem_iUnion] at hx
    obtain ⟨p, hp⟩ := hx
    rw [Set.mem_iUnion]
    exact ⟨p, x, ⟨hp, hxskel.2⟩, rfl⟩
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null ?_
  rintro ⟨C, k⟩
  let R := (𝒟.cell C).R
  let τ : ℂ → ℂ := (chart q) ∘ (𝒟.cell C).ζ.symm
  let A : Set ℂ := {z | z ∈ R.arcSet k ∧ (𝒟.cell C).ζ.symm z ∈ U}
  have hAzero : volume A = 0 := by
    refine measure_mono_null ?_ (volume_complex_eq_zero_of_hausdorffMeasure_two_eq_zero
      (hausdorffMeasure_two_arcSet_zero R k))
    intro z hz
    exact hz.1
  have hdiffA : DifferentiableOn ℝ τ A := by
    intro z hzA
    have hzK : z ∈ (𝒟.cell C).R.K := by
      rcases hzA.1 with ⟨φ, hφ, rfl⟩
      exact CellPeriods.loop_mem_K (𝒟.cell C).R φ
    let Q := (𝒟.cell C).ζ.symm z
    have hQζ : Q ∈ (𝒟.cell C).ζ.source :=
      (𝒟.cell C).ζ.map_target ((𝒟.cell C).hKt hzK)
    have hQq : Q ∈ (chart q).source := hU hzA.2
    have hτa : AnalyticAt ℂ τ z := by
      have h := CellPeriods.analyticAt_transition (𝒟.cell C).ζ (chart q) hQζ
        ((𝒟.cell C).analytic Q hQζ) ((𝒟.cell C).deriv_ne Q hQζ)
        (analyticAt_chart_at q Q hQq)
      have hζQ : (𝒟.cell C).ζ Q = z := (𝒟.cell C).ζ.right_inv ((𝒟.cell C).hKt hzK)
      simpa [τ, Q, hζQ] using h
    exact (hτa.differentiableAt.restrictScalars ℝ).differentiableWithinAt
  have himg : (chart q) '' ((𝒟.cell C).arc k ∩ U) = τ '' A := by
    ext w
    constructor
    · rintro ⟨x, ⟨⟨z, hzk, rfl⟩, hxU⟩, rfl⟩
      exact ⟨z, ⟨hzk, hxU⟩, rfl⟩
    · rintro ⟨z, ⟨hzk, hzU⟩, rfl⟩
      exact ⟨(𝒟.cell C).ζ.symm z, ⟨⟨z, hzk, rfl⟩, hzU⟩, rfl⟩
  have hzero : volume (τ '' A) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      (μ := volume) (f := τ) (s := A) hdiffA hAzero
  rw [himg]
  exact hzero

private lemma chartTarget_eq_chart_image_innerDisk
    (ℰ : ChartDiskCover (Place ℂ F)) (j : Fin ℰ.n) :
    chartTarget ℰ j = (chart (ℰ.center j)) ''
      ((ℰ.innerDisk j : Opens (Place ℂ F)) : Set (Place ℂ F)) := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (chart_apply_eq_extChartAt (ℰ.center j) x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, chart_apply_eq_extChartAt (ℰ.center j) x⟩

/-! ## Comparison of `cellPair` and `intrinsicPair` -/

/-- **Cell-pair comparison.**  For any cell dissection, chart-disk cover and subordinate
smooth partition of unity, the cell-sum Hermitian pairing agrees with the intrinsic
chart-integral pairing. -/
theorem cellPair_eq_intrinsicPair
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (𝒟 : CellDissection F)
    (ℰ : ChartDiskCover (Place ℂ F))
    (ρ : SmoothCoverPartition ℰ)
    (θ₁ θ₂ : ↥(regularDifferentials ℂ F)) :
    cellPair 𝒟 θ₁ θ₂ = intrinsicPair ℰ ρ θ₁ θ₂ := by
  classical
  let q : Fin ℰ.n → Place ℂ F := ℰ.center
  let φ : Fin ℰ.n → ℂ → ℂ := fun j w =>
    partitionRead ρ.rho (q j) j w *
      coeffIn (chart (q j)) (θ₁ : Ω[F⁄ℂ]) w *
        conj (coeffIn (chart (q j)) (θ₂ : Ω[F⁄ℂ]) w)
  let cden : 𝒟.ιC → ℂ → ℂ := fun C z =>
    coeffIn (𝒟.cell C).ζ (θ₁ : Ω[F⁄ℂ]) z *
      conj (coeffIn (𝒟.cell C).ζ (θ₂ : Ω[F⁄ℂ]) z)
  let g : 𝒟.ιC → Fin ℰ.n → ℂ → ℂ := fun C j z =>
    cden C z * ((ρ.rho j ((𝒟.cell C).ζ.symm z) : ℝ) : ℂ)
  let D : 𝒟.ιC → Fin ℰ.n → Set ℂ := fun C j =>
    {z : ℂ | z ∈ (𝒟.cell C).R.Kint ∧
      (𝒟.cell C).ζ.symm z ∈ ((ℰ.innerDisk j : Opens (Place ℂ F)) : Set (Place ℂ F))}
  let τ : 𝒟.ιC → Fin ℰ.n → ℂ → ℂ := fun C j =>
    (chart (q j)) ∘ (𝒟.cell C).ζ.symm
  let E : 𝒟.ιC → Fin ℰ.n → Set ℂ := fun C j => τ C j '' D C j
  have hcont_rho : ∀ j : Fin ℰ.n,
      Continuous (fun x : Place ℂ F => ((ρ.rho j x : ℝ) : ℂ)) := by
    intro j
    exact Complex.continuous_ofReal.comp (ρ.smooth j).continuous
  have hcont_cden : ∀ C : 𝒟.ιC,
      ContinuousOn (cden C) (𝒟.cell C).R.K := by
    intro C
    have h1 := continuousOn_coeffIn_of_mem hfg hF (𝒟.cell C) θ₁.2
    have h2 := Complex.continuous_conj.comp_continuousOn'
      (continuousOn_coeffIn_of_mem hfg hF (𝒟.cell C) θ₂.2)
    exact h1.mul h2
  have hcont_g : ∀ (C : 𝒟.ιC) (j : Fin ℰ.n),
      ContinuousOn (g C j) (𝒟.cell C).R.K := by
    intro C j
    have hsymm : ContinuousOn (𝒟.cell C).ζ.symm (𝒟.cell C).R.K :=
      (𝒟.cell C).ζ.continuousOn_symm.mono fun _ hz => (𝒟.cell C).hKt hz
    have hrhoK : ContinuousOn
        (fun z : ℂ => ((ρ.rho j ((𝒟.cell C).ζ.symm z) : ℝ) : ℂ))
        (𝒟.cell C).R.K :=
      (hcont_rho j).comp_continuousOn hsymm
    exact (hcont_cden C).mul hrhoK
  have hint_g_K : ∀ (C : 𝒟.ιC) (j : Fin ℰ.n),
      IntegrableOn (g C j) (𝒟.cell C).R.K volume := by
    intro C j
    exact (hcont_g C j).integrableOn_compact
      (CellPeriods.isCompact_K (𝒟.cell C).R)
  have hint_g_Kint : ∀ (C : 𝒟.ιC) (j : Fin ℰ.n),
      IntegrableOn (g C j) (𝒟.cell C).R.Kint volume := by
    intro C j
    exact (hint_g_K C j).mono_set (CellPeriods.Kint_subset_K (𝒟.cell C).R)
  have hcell : cellPair 𝒟 θ₁ θ₂ =
      ∑ C : 𝒟.ιC, ∑ j : Fin ℰ.n, ∫ z in D C j, g C j z := by
    unfold cellPair
    refine Finset.sum_congr rfl fun C _ => ?_
    change ∫ z in (𝒟.cell C).R.K, cden C z =
      ∑ j : Fin ℰ.n, ∫ z in D C j, g C j z
    have hKint : ∫ z in (𝒟.cell C).R.K, cden C z =
        ∫ z in (𝒟.cell C).R.Kint, cden C z := by
      have hnull := cell_boundary_measure_zero (F := F) (𝒟.cell C)
      have hsub := CellPeriods.Kint_subset_K (𝒟.cell C).R
      have hae : (𝒟.cell C).R.Kint =ᵐ[volume] (𝒟.cell C).R.K := by
        rw [ae_eq_set]
        refine ⟨?_, hnull⟩
        have hempty : (𝒟.cell C).R.Kint \ (𝒟.cell C).R.K = ∅ := by
          ext z
          simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hzKint hzKnot
          exact hzKnot (hsub hzKint)
        rw [hempty]
        simp
      exact (setIntegral_congr_set hae).symm
    have hpoint : Set.EqOn (cden C)
        (fun z : ℂ => ∑ j : Fin ℰ.n, g C j z) (𝒟.cell C).R.Kint := by
      intro z hz
      have hsum := ρ.sum_eq_one ((𝒟.cell C).ζ.symm z)
      calc
        cden C z = cden C z *
            ((∑ j : Fin ℰ.n, ρ.rho j ((𝒟.cell C).ζ.symm z) : ℝ) : ℂ) := by
          rw [hsum]
          simp
        _ = ∑ j : Fin ℰ.n, g C j z := by
          rw [Complex.ofReal_sum, Finset.mul_sum]
    have hsum_int :
        ∫ z in (𝒟.cell C).R.Kint, (fun z : ℂ => ∑ j : Fin ℰ.n, g C j z) z =
          ∑ j : Fin ℰ.n, ∫ z in (𝒟.cell C).R.Kint, g C j z :=
      integral_finsetSum Finset.univ (fun j _ => hint_g_Kint C j)
    have hDint : ∀ j : Fin ℰ.n,
        ∫ z in (𝒟.cell C).R.Kint, g C j z = ∫ z in D C j, g C j z := by
      intro j
      have hDsub : D C j ⊆ (𝒟.cell C).R.Kint := fun z hz => hz.1
      have hzero : ∀ z ∈ (𝒟.cell C).R.Kint \ D C j, g C j z = 0 := by
        intro z hz
        have hzKint := hz.1
        have hznot : (𝒟.cell C).ζ.symm z ∉
            ((ℰ.innerDisk j : Opens (Place ℂ F)) : Set (Place ℂ F)) := by
          intro hmem
          exact hz.2 ⟨hzKint, hmem⟩
        have hrho0 : ρ.rho j ((𝒟.cell C).ζ.symm z) = 0 := by
          by_contra hne
          have hmem : (𝒟.cell C).ζ.symm z ∈ Function.support (ρ.rho j) :=
            Function.mem_support.mpr hne
          exact hznot (ρ.support j (subset_tsupport (ρ.rho j) hmem))
        simp [g, hrho0]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (isOpen_radialRegion_Kint (𝒟.cell C).R).measurableSet hDsub hzero
    calc
      ∫ z in (𝒟.cell C).R.K, cden C z =
          ∫ z in (𝒟.cell C).R.Kint, cden C z := hKint
      _ = ∫ z in (𝒟.cell C).R.Kint, ∑ j : Fin ℰ.n, g C j z :=
        setIntegral_congr_fun (isOpen_radialRegion_Kint (𝒟.cell C).R).measurableSet hpoint
      _ = ∑ j : Fin ℰ.n, ∫ z in (𝒟.cell C).R.Kint, g C j z := hsum_int
      _ = ∑ j : Fin ℰ.n, ∫ z in D C j, g C j z :=
        Finset.sum_congr rfl fun j _ => hDint j
  have hD_to_E : ∀ (C : 𝒟.ιC) (j : Fin ℰ.n),
      ∫ z in D C j, g C j z = ∫ w in E C j, φ j w := by
    intro C j
    have hDopen : IsOpen (D C j) := by
      have hpre : IsOpen ((𝒟.cell C).ζ.target ∩
          (𝒟.cell C).ζ.symm ⁻¹'
            ((ℰ.innerDisk j : Opens (Place ℂ F)) : Set (Place ℂ F))) :=
        (𝒟.cell C).ζ.continuousOn_symm.isOpen_inter_preimage
          (𝒟.cell C).ζ.open_target (ℰ.innerDisk j).isOpen
      have hDeq : D C j = (𝒟.cell C).R.Kint ∩
          ((𝒟.cell C).ζ.target ∩
            (𝒟.cell C).ζ.symm ⁻¹'
              ((ℰ.innerDisk j : Opens (Place ℂ F)) : Set (Place ℂ F))) := by
        ext z
        constructor
        · intro hz
          exact ⟨hz.1, (𝒟.cell C).hKt (CellPeriods.Kint_subset_K (𝒟.cell C).R hz.1), hz.2⟩
        · rintro ⟨h1, _, h2⟩
          exact ⟨h1, h2⟩
      rw [hDeq]
      exact (isOpen_radialRegion_Kint (𝒟.cell C).R).inter hpre
    have hDsub : D C j ⊆ (𝒟.cell C).ζ.target := by
      intro z hz
      exact (𝒟.cell C).hKt (CellPeriods.Kint_subset_K (𝒟.cell C).R hz.1)
    have hDsrc : ∀ z ∈ D C j,
        (𝒟.cell C).ζ.symm z ∈ (chart (q j)).source := by
      intro z hz
      have hsrcEx := ℰ.inner_subset_chart_source j hz.2
      rw [chart_source_eq_extChartAt]
      exact hsrcEx
    have hDana : ∀ z ∈ D C j, AnalyticAt ℂ (τ C j) z := by
      intro z hz
      have hzK := CellPeriods.Kint_subset_K (𝒟.cell C).R hz.1
      have hzT := (𝒟.cell C).hKt hzK
      let Q := (𝒟.cell C).ζ.symm z
      have hQζ : Q ∈ (𝒟.cell C).ζ.source := (𝒟.cell C).ζ.map_target hzT
      have hQq : Q ∈ (chart (q j)).source := hDsrc z hz
      have h := CellPeriods.analyticAt_transition (𝒟.cell C).ζ (chart (q j)) hQζ
        ((𝒟.cell C).analytic Q hQζ) ((𝒟.cell C).deriv_ne Q hQζ)
        (analyticAt_chart_at (q j) Q hQq)
      have hQz : (𝒟.cell C).ζ Q = z := (𝒟.cell C).ζ.right_inv hzT
      simpa [τ, Q, hQz] using h
    have hchange := integral_image_chartTransition ((𝒟.cell C).ζ) (chart (q j))
      hDopen hDsub hDsrc hDana (φ j)
    have hpoint : Set.EqOn (g C j)
        (fun z : ℂ => |(fderiv ℝ (τ C j) z).det| • φ j (τ C j z)) (D C j) := by
      intro z hz
      have hzKint := hz.1
      have hzK := CellPeriods.Kint_subset_K (𝒟.cell C).R hzKint
      have hzT : z ∈ (𝒟.cell C).ζ.target := (𝒟.cell C).hKt hzK
      let Q := (𝒟.cell C).ζ.symm z
      have hQζ : Q ∈ (𝒟.cell C).ζ.source := (𝒟.cell C).ζ.map_target hzT
      have hQq : Q ∈ (chart (q j)).source := hDsrc z hz
      have hζQ : (𝒟.cell C).ζ Q = z := (𝒟.cell C).ζ.right_inv hzT
      have hden := density_transition_analytic ((𝒟.cell C).ζ) (chart (q j))
        hQζ hQq ((𝒟.cell C).analytic Q hQζ) ((𝒟.cell C).deriv_ne Q hQζ)
        (analyticAt_chart_at (q j) Q hQq) (deriv_chart_at_ne_zero (q j) Q hQq)
        (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ])
      have hden' : cden C z =
          (((|(fderiv ℝ (τ C j) z).det| : ℝ) : ℂ) *
            (coeffIn (chart (q j)) (θ₁ : Ω[F⁄ℂ]) (τ C j z) *
              conj (coeffIn (chart (q j)) (θ₂ : Ω[F⁄ℂ]) (τ C j z)))) := by
        simpa [cden, τ, Q, hζQ, (𝒟.cell C).ζ.left_inv hQζ] using hden
      have hpart : partitionRead ρ.rho (q j) j (τ C j z) =
          ((ρ.rho j ((𝒟.cell C).ζ.symm z) : ℝ) : ℂ) := by
        have hleft : (extChartAt 𝓘(ℂ, ℂ) (q j)).symm (τ C j z) =
            (𝒟.cell C).ζ.symm z := by
          simp only [τ, Function.comp_apply]
          rw [← chart_symm_apply_eq_extChartAt_symm (q j)
            ((chart (q j)) ((𝒟.cell C).ζ.symm z))]
          exact (chart (q j)).left_inv hQq
        unfold partitionRead partitionChart
        rw [hleft]
      calc
        g C j z = cden C z * ((ρ.rho j ((𝒟.cell C).ζ.symm z) : ℝ) : ℂ) := rfl
        _ = (((|(fderiv ℝ (τ C j) z).det| : ℝ) : ℂ) *
              (coeffIn (chart (q j)) (θ₁ : Ω[F⁄ℂ]) (τ C j z) *
                conj (coeffIn (chart (q j)) (θ₂ : Ω[F⁄ℂ]) (τ C j z)))) *
              partitionRead ρ.rho (q j) j (τ C j z) := by
              rw [hden', hpart]
        _ = |(fderiv ℝ (τ C j) z).det| • φ j (τ C j z) := by
              simp [φ, Complex.real_smul]
              ring
    calc
      ∫ z in D C j, g C j z =
          ∫ z in D C j, |(fderiv ℝ (τ C j) z).det| • φ j (τ C j z) :=
        setIntegral_congr_fun hDopen.measurableSet hpoint
      _ = ∫ w in E C j, φ j w := hchange.symm
  have hsum_j : ∀ j : Fin ℰ.n,
      ∑ C : 𝒟.ιC, ∫ z in D C j, g C j z = ∫ w in chartTarget ℰ j, φ j w := by
    intro j
    have hEeq : ∀ C : 𝒟.ιC, E C j =
        (chart (q j)) '' ((𝒟.cell C).interior' ∩
          ((ℰ.innerDisk j : Opens (Place ℂ F)) : Set (Place ℂ F))) := by
      intro C
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨(𝒟.cell C).ζ.symm z, ⟨⟨z, hz.1, rfl⟩, hz.2⟩, rfl⟩
      · rintro ⟨x, ⟨hxint, hxdisk⟩, rfl⟩
        rcases hxint with ⟨z, hzKint, rfl⟩
        exact ⟨z, ⟨hzKint, hxdisk⟩, rfl⟩
    have hEopen : ∀ C : 𝒟.ιC, IsOpen (E C j) := by
      intro C
      rw [hEeq C]
      have hUopen : IsOpen ((𝒟.cell C).interior' ∩
          ((ℰ.innerDisk j : Opens (Place ℂ F)) : Set (Place ℂ F))) :=
        (isOpen_cell_interior' (𝒟.cell C)).inter (ℰ.innerDisk j).isOpen
      have hUSub : ((𝒟.cell C).interior' ∩
          ((ℰ.innerDisk j : Opens (Place ℂ F)) : Set (Place ℂ F))) ⊆
          (chart (q j)).source := by
        intro x hx
        have hsrcEx := ℰ.inner_subset_chart_source j hx.2
        rw [chart_source_eq_extChartAt]
        exact hsrcEx
      exact (chart (q j)).isOpen_image_of_subset_source hUopen hUSub
    have hEsub : ∀ C : 𝒟.ιC, E C j ⊆ chartTarget ℰ j := by
      intro C w hw
      rw [hEeq C] at hw
      rcases hw with ⟨x, hx, rfl⟩
      rw [chartTarget_eq_chart_image_innerDisk]
      exact ⟨x, hx.2, rfl⟩
    have hdisj : Pairwise (Function.onFun Disjoint fun C : 𝒟.ιC => E C j) := by
      intro C C' hne
      change Disjoint (E C j) (E C' j)
      rw [Set.disjoint_left]
      intro w hwC hwC'
      rw [hEeq C] at hwC
      rw [hEeq C'] at hwC'
      rcases hwC with ⟨x, ⟨hxintC, hxdiskC⟩, rfl⟩
      rcases hwC' with ⟨x', ⟨hxintC', hxdiskC'⟩, hxx'⟩
      have hxsrc : x ∈ (chart (q j)).source := by
        have hsrcEx := ℰ.inner_subset_chart_source j hxdiskC
        rwa [chart_source_eq_extChartAt]
      have hx'src : x' ∈ (chart (q j)).source := by
        have hsrcEx := ℰ.inner_subset_chart_source j hxdiskC'
        rwa [chart_source_eq_extChartAt]
      have hxeq : x' = x := (chart (q j)).injOn hx'src hxsrc hxx'
      have hxintC'x : x ∈ (𝒟.cell C').interior' := by
        rw [← hxeq]
        exact hxintC'
      have hCC : C' = C := CellPeriods.eq_of_mem_interior'' hxintC
        (CellPeriods.interior'_subset_carrier _ hxintC'x)
      exact hne hCC.symm
    have hTsub : chartTarget ℰ j \ (⋃ C : 𝒟.ιC, E C j) ⊆
        (chart (q j)) '' (𝒟.skeleton ∩
          ((ℰ.innerDisk j : Opens (Place ℂ F)) : Set (Place ℂ F))) := by
      intro w hw
      rcases hw with ⟨hwT, hwnot⟩
      rw [chartTarget_eq_chart_image_innerDisk] at hwT
      rcases hwT with ⟨x, hxdisk, rfl⟩
      refine ⟨x, ⟨?_, hxdisk⟩, rfl⟩
      by_contra hxskel
      have hxcover : x ∈ ⋃ C : 𝒟.ιC, (𝒟.cell C).carrier := by
        rw [𝒟.cover]
        trivial
      rw [Set.mem_iUnion] at hxcover
      obtain ⟨C, hxC⟩ := hxcover
      by_cases hxint : x ∈ (𝒟.cell C).interior'
      · apply hwnot
        rw [Set.mem_iUnion]
        refine ⟨C, ?_⟩
        rw [hEeq C]
        exact ⟨x, ⟨hxint, hxdisk⟩, rfl⟩
      · exact hxskel (cell_carrier_sdiff_interior_subset_skeleton 𝒟 hxC hxint)
    have hUsub : ((ℰ.innerDisk j : Opens (Place ℂ F)) : Set (Place ℂ F)) ⊆
        (chart (q j)).source := by
      intro x hx
      have hsrcEx := ℰ.inner_subset_chart_source j hx
      rw [chart_source_eq_extChartAt]
      exact hsrcEx
    have hnull : volume (chartTarget ℰ j \ ⋃ C : 𝒟.ιC, E C j) = 0 :=
      measure_mono_null hTsub (volume_chart_image_skeleton_inter_zero 𝒟 (q j) hUsub)
    have hint_chart : IntegrableOn (φ j) (chartTarget ℰ j) volume := by
      have hbase := integrableOn_chartTarget_partition_mul_density (F := F) hfg hF ℰ j
        (ρ.rho j) (fun _ : Place ℂ F => (1 : ℝ)) (ρ.smooth j) contMDiff_const θ₁.2 θ₂.2
      simpa [φ, q, partitionRead, partitionChart, mul_assoc] using hbase
    have hint_E : ∀ C : 𝒟.ιC, IntegrableOn (φ j) (E C j) volume :=
      fun C => hint_chart.mono_set (hEsub C)
    have hUnionSub : (⋃ C : 𝒟.ιC, E C j) ⊆ chartTarget ℰ j :=
      Set.iUnion_subset hEsub
    have hzero_ae : ∀ᵐ w ∂volume,
        w ∈ chartTarget ℰ j \ (⋃ C : 𝒟.ιC, E C j) → φ j w = 0 := by
      have hae := measure_eq_zero_iff_ae_notMem.mp hnull
      filter_upwards [hae] with w hw hmem
      exact (hw hmem).elim
    have h1 : ∫ w in chartTarget ℰ j, φ j w =
        ∫ w in ⋃ C : 𝒟.ιC, E C j, φ j w :=
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        ((CechDolbeaultLocal.isOpen_chartTarget ℰ j).measurableSet.nullMeasurableSet)
        hUnionSub hzero_ae
    have h2 : ∫ w in ⋃ C : 𝒟.ιC, E C j, φ j w =
        ∑ C : 𝒟.ιC, ∫ w in E C j, φ j w :=
      integral_iUnion_fintype (fun C => (hEopen C).measurableSet) hdisj hint_E
    calc
      ∑ C : 𝒟.ιC, ∫ z in D C j, g C j z =
          ∑ C : 𝒟.ιC, ∫ w in E C j, φ j w :=
        Finset.sum_congr rfl fun C _ => hD_to_E C j
      _ = ∫ w in ⋃ C : 𝒟.ιC, E C j, φ j w := h2.symm
      _ = ∫ w in chartTarget ℰ j, φ j w := h1.symm
  have hintrinsic : intrinsicPair ℰ ρ θ₁ θ₂ =
      ∑ j : Fin ℰ.n, ∫ w in chartTarget ℰ j, φ j w := by
    unfold intrinsicPair
    rfl
  calc
    cellPair 𝒟 θ₁ θ₂ =
        ∑ C : 𝒟.ιC, ∑ j : Fin ℰ.n, ∫ z in D C j, g C j z := hcell
    _ = ∑ j : Fin ℰ.n, ∑ C : 𝒟.ιC, ∫ z in D C j, g C j z := Finset.sum_comm
    _ = ∑ j : Fin ℰ.n, ∫ w in chartTarget ℰ j, φ j w :=
      Finset.sum_congr rfl fun j _ => hsum_j j
    _ = intrinsicPair ℰ ρ θ₁ θ₂ := hintrinsic.symm

end RiemannSurface

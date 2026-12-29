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
module

public import FLTForHuman.RiemannSurface.CellHermitianPairing
public import FLTForHuman.RiemannSurface.ChartDiskCover
public import FLTForHuman.RiemannSurface.CechDolbeaultLocal
public import FLTForHuman.RiemannSurface.AnalyticSerreDuality -- shake: keep
public import FLTForHuman.RiemannSurface.BddHolo
public import FLTForHuman.RiemannSurface.FiniteMapSheets
public import FLTForHuman.AlgebraicCurve.Place.EvalAtTrace
public import FLTForHuman.AlgebraicCurve.Differential.CorrespondenceRegular
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import FLTForHuman.RiemannSurface.HoloOneForm
public import Mathlib.RingTheory.Complex

@[expose] public section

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
noncomputable def chart (p : Place ℂ F) :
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
noncomputable def partitionChart (f : Place ℂ F → ℝ)
    (p : Place ℂ F) (z : ℂ) : ℂ :=
  ((f ((extChartAt 𝓘(ℂ, ℂ) p).symm z) : ℝ) : ℂ)

/-- A partition function read in the canonical chart at `p`. -/
noncomputable def partitionRead {ι : Type*} (ρ : ι → Place ℂ F → ℝ)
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

/-! ## Local analytic sheet coefficients for finite morphisms -/

/-- Near a point where `f - t` has order one, the chart reading of `f` has nonzero
derivative. -/
private lemma deriv_chartRead_ne_zero_of_ord_eq_one
    {F : Type} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (P : Place ℂ F) {f : F} (hf : f ∈ P.toValuationSubring) {t : ℂ}
    (htval : Place.evalAt P f = t)
    (hne : f - algebraMap ℂ F t ≠ 0)
    (hord : P.ord (f - algebraMap ℂ F t) = 1) :
    deriv (P.chartRead f) (extChartAt 𝓘(ℂ, ℂ) P P) ≠ 0 := by
  let g : ℂ → ℂ := fun z => P.chartRead f z - t
  let cP := extChartAt 𝓘(ℂ, ℂ) P P
  have hA : AnalyticAt ℂ g cP :=
    (Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF P hf).sub analyticAt_const
  have h0 : g cP = 0 := by
    have hP : Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) P).symm cP) f = t := by
      have hc : (extChartAt 𝓘(ℂ, ℂ) P).symm cP = P := by simp [cP]
      rw [hc, htval]
    simpa [g, cP, Place.chartRead_apply] using sub_eq_zero.mpr hP
  have hmap := FibreSumProof.analyticOrderAt_chartRead_sub hF P hf t hne
  rw [hord] at hmap
  obtain ⟨htop, hk⟩ := FibreSumProof.enat_map_eq_coe hmap
  have htoNat : (analyticOrderAt g cP).toNat = 1 := by
    have hk' : ((analyticOrderAt g cP).toNat : ℤ) = 1 := hk
    omega
  have hordg : analyticOrderAt g cP = 1 := by
    rw [← ENat.natCast_toNat htop]
    exact_mod_cast htoNat
  have hder0 : analyticOrderAt (deriv g) cP = (0 : ℕ) := by
    apply (analyticOrderAt_deriv_eq_iff (hf := hA) (hzero := h0) (n := 0)).mp
    simpa using hordg
  have hder_ne : deriv g cP ≠ 0 :=
    (hA.deriv.analyticOrderAt_eq_zero).mp hder0
  have hder_eq : deriv g cP = deriv (P.chartRead f) cP := by
    dsimp [g]
    simp
  rwa [hder_eq] at hder_ne

/-- An unramified sheet of a coordinate is an analytic coordinate chart. -/
private lemma sheet_analyticAt
    {F : Type} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    {x : F} (hx : Transcendental ℂ x)
    {V : Set ℂ} {ζ : OpenPartialHomeomorph (Place ℂ F) ℂ}
    (hζtarg : ζ.target = V)
    (hζsrc : ∀ P ∈ ζ.source, x ∈ P.toValuationSubring ∧ ζ P = Place.evalAt P x)
    (hord : ∀ z ∈ V, ∀ P : Place ℂ F, x ∈ P.toValuationSubring →
      Place.evalAt P x = z → P.ord (x - algebraMap ℂ F z) = 1)
    {P : Place ℂ F} (hP : P ∈ ζ.source) :
    AnalyticAt ℂ (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) P).symm)
        (extChartAt 𝓘(ℂ, ℂ) P P) ∧
      deriv (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) P).symm)
        (extChartAt 𝓘(ℂ, ℂ) P P) ≠ 0 := by
  let cP := extChartAt 𝓘(ℂ, ℂ) P P
  obtain ⟨hPx, hPζ⟩ := hζsrc P hP
  have hPtV : ζ P ∈ V := by
    have hmem : ζ P ∈ ζ.target := ζ.map_source hP
    simpa [hζtarg] using hmem
  have hPord := hord (ζ P) hPtV P hPx hPζ.symm
  have hcont : ContinuousAt (extChartAt 𝓘(ℂ, ℂ) P).symm cP :=
    continuousAt_extChartAt_symm P
  have hsrc_ev : ∀ᶠ z in 𝓝 cP, (extChartAt 𝓘(ℂ, ℂ) P).symm z ∈ ζ.source := by
    have hmem : (extChartAt 𝓘(ℂ, ℂ) P).symm cP = P := by simp [cP]
    have hopen : ζ.source ∈ 𝓝 ((extChartAt 𝓘(ℂ, ℂ) P).symm cP) := by
      rw [hmem]
      exact ζ.open_source.mem_nhds hP
    exact hcont.preimage_mem_nhds hopen
  have hEq : (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) P).symm) =ᶠ[𝓝 cP]
      (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) P).symm z) x) := by
    filter_upwards [hsrc_ev] with z hz
    exact (hζsrc _ hz).2
  have hEval : AnalyticAt ℂ
      (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) P).symm z) x) cP :=
    Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF P hPx
  refine ⟨hEval.congr hEq.symm, ?_⟩
  have hne : x - algebraMap ℂ F (ζ P) ≠ 0 := by
    intro hzero
    apply hx
    rw [sub_eq_zero.mp hzero]
    exact isAlgebraic_algebraMap _
  have hd_eval : deriv (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) P).symm z) x) cP ≠ 0 := by
    have hfun : (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) P).symm z) x) = P.chartRead x := by
      funext z
      rfl
    rw [hfun]
    have hPval : Place.evalAt P x = ζ P := hPζ.symm
    exact deriv_chartRead_ne_zero_of_ord_eq_one hF P hPx hPval hne hPord
  rw [Filter.EventuallyEq.deriv_eq hEq]
  exact hd_eval

/-- On an unramified sheet coordinate `x`, the coefficient of `h · dx` is the value of `h`
at the place. -/
private lemma coeffIn_smul_D_coord_sheet
    {F : Type} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    {x : F} (hx : Transcendental ℂ x)
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F]
    {V : Set ℂ} {ζ : OpenPartialHomeomorph (Place ℂ F) ℂ}
    (hζtarg : ζ.target = V)
    (hζsrc : ∀ P ∈ ζ.source, x ∈ P.toValuationSubring ∧ ζ P = Place.evalAt P x)
    (hord : ∀ z ∈ V, ∀ P : Place ℂ F, x ∈ P.toValuationSubring →
      Place.evalAt P x = z → P.ord (x - algebraMap ℂ F z) = 1)
    {P : Place ℂ F} (hP : P ∈ ζ.source)
    {h : F} (hh : h ∈ P.toValuationSubring) :
    coeffIn ζ (h • KaehlerDifferential.D ℂ F x) (ζ P) = Place.evalAt P h := by
  classical
  have hfgF : ∃ y : F, Transcendental ℂ y ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({y} : Set F)) F :=
    ⟨x, hx, inferInstance⟩
  obtain ⟨hPx, hPζ⟩ := hζsrc P hP
  have hPval : Place.evalAt P x = ζ P := hPζ.symm
  have hPtV : ζ P ∈ V := by
    have hmem : ζ P ∈ ζ.target := ζ.map_source hP
    simpa [hζtarg] using hmem
  have hPord := hord (ζ P) hPtV P hPx hPval
  let cP := extChartAt 𝓘(ℂ, ℂ) P P
  let inner : ℂ → ℂ := (extChartAt 𝓘(ℂ, ℂ) P) ∘ ζ.symm
  have hζ_an := sheet_analyticAt hF hx hζtarg hζsrc hord hP
  have hP_an : AnalyticAt ℂ (P.chartRead x) cP :=
    Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF P hPx
  have hinner_an : AnalyticAt ℂ inner (ζ P) := by
    have h := analyticAt_inv_of_analytic ζ hP hζ_an.1 hζ_an.2
    simpa [inner] using h
  have hinner_c : inner (ζ P) = cP := by
    dsimp [inner, cP]
    rw [ζ.left_inv hP]
  have hread_ev : (fun u : ℂ => P.readDifferential (h • KaehlerDifferential.D ℂ F x) u)
      =ᶠ[𝓝 cP] fun u : ℂ => P.chartRead h u * deriv (P.chartRead x) u := by
    have hread0 := (AlgebraicCurve.Place.readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv
      F hfgF hF P hPx h).2 hh
    have h' : ∀ᶠ u in 𝓝 cP,
        P.readDifferential (h • KaehlerDifferential.D ℂ F x) u =
          P.chartRead h u * deriv (P.chartRead x) u := by
      dsimp [cP]
      exact hread0
    exact h'
  have hread := hread_ev.eq_of_nhds
  have hchart_h : P.chartRead h cP = Place.evalAt P h := by
    rw [Place.chartRead_apply]
    have hc : (extChartAt 𝓘(ℂ, ℂ) P).symm cP = P := by simp [cP]
    rw [hc]
  have hcomp_id : (fun z : ℂ => P.chartRead x (inner z)) =ᶠ[𝓝 (ζ P)] id := by
    have hsrc : ∀ᶠ z in 𝓝 (ζ P), z ∈ ζ.target :=
      ζ.open_target.mem_nhds (ζ.map_source hP)
    have hext : ∀ᶠ z in 𝓝 (ζ P), ζ.symm z ∈ (extChartAt 𝓘(ℂ, ℂ) P).source := by
      have hcont : ContinuousAt ζ.symm (ζ P) :=
        (ζ.continuousOn_symm).continuousAt (ζ.open_target.mem_nhds (ζ.map_source hP))
      have hmem : ζ.symm (ζ P) = P := ζ.left_inv hP
      have hopen : (extChartAt 𝓘(ℂ, ℂ) P).source ∈ 𝓝 (ζ.symm (ζ P)) := by
        rw [hmem]
        exact (isOpen_extChartAt_source P).mem_nhds (mem_extChartAt_source P)
      exact hcont.preimage_mem_nhds hopen
    filter_upwards [hsrc, hext] with z hz hzext
    have hzsrc : ζ.symm z ∈ ζ.source := ζ.map_target hz
    have hval : (extChartAt 𝓘(ℂ, ℂ) P).symm (inner z) = ζ.symm z := by
      dsimp [inner]
      exact (extChartAt 𝓘(ℂ, ℂ) P).left_inv hzext
    rw [Place.chartRead_apply, hval]
    show Place.evalAt (ζ.symm z) x = z
    rw [← (hζsrc (ζ.symm z) hzsrc).2]
    exact ζ.right_inv hz
  have hderiv_prod : deriv (P.chartRead x) cP * deriv inner (ζ P) = 1 := by
    have hderiv_left : deriv (fun z : ℂ => P.chartRead x (inner z)) (ζ P) =
        deriv (P.chartRead x) cP * deriv inner (ζ P) := by
      have h1 : HasDerivAt (P.chartRead x) (deriv (P.chartRead x) cP) (inner (ζ P)) := by
        rw [hinner_c]
        exact hP_an.differentiableAt.hasDerivAt
      have h2 : HasDerivAt inner (deriv inner (ζ P)) (ζ P) :=
        hinner_an.differentiableAt.hasDerivAt
      have hcomp := h1.comp (ζ P) h2
      simpa [Function.comp_def] using hcomp.deriv
    have hid := hcomp_id.deriv_eq
    rw [← hderiv_left]
    simpa using hid
  rw [CellPeriods.coeff_apply_self ζ hP (h • KaehlerDifferential.D ℂ F x)]
  change P.readDifferential (h • KaehlerDifferential.D ℂ F x) cP * deriv inner (ζ P) =
    Place.evalAt P h
  rw [hread, hchart_h]
  calc
    Place.evalAt P h * deriv (P.chartRead x) cP * deriv inner (ζ P) =
        Place.evalAt P h * (deriv (P.chartRead x) cP * deriv inner (ζ P)) := by ring
    _ = Place.evalAt P h := by rw [hderiv_prod, mul_one]

/-- **Local pullback coefficient on an unramified sheet.**  On a sheet of `x` on `F`
and a sheet of `φ x` on `F'` mapped to it by `Place.restrictAlong φ`, the chart
coefficient of a pulled-back regular differential in the upper sheet equals the chart
coefficient of the original differential in the lower sheet, at the same coordinate. -/
theorem coeffIn_pullbackAlong_sheet
    {F F' : Type}
    [Field F] [Algebra ℂ F] [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
    [Field F'] [Algebra ℂ F'] [IsCurveOver ℂ F'] [Algebra.EssFiniteType ℂ F']
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]
    [TopologicalSpace (Place ℂ F')] [ChartedSpace ℂ (Place ℂ F')]
    [T2Space (Place ℂ F')] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F')]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (hF' : ∀ f : F', f ≠ 0 → ∀ v : Place ℂ F',
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (φ : F →ₐ[ℂ] F') (hφ : φ.toRingHom.IsIntegral)
    (hfin : AlgebraicCurve.FiniteAlong ℂ φ)
    {x : F} (hx : Transcendental ℂ x)
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F]
    {V : Set ℂ} {ζ : OpenPartialHomeomorph (Place ℂ F) ℂ}
    {η : OpenPartialHomeomorph (Place ℂ F') ℂ}
    (hζtarg : ζ.target = V)
    (hζsrc : ∀ P ∈ ζ.source, x ∈ P.toValuationSubring ∧ ζ P = Place.evalAt P x)
    (hηtarg : η.target = V)
    (hηsrc : ∀ W ∈ η.source,
      φ x ∈ W.toValuationSubring ∧ η W = Place.evalAt W (φ x))
    (hζord : ∀ z ∈ V, ∀ P : Place ℂ F, x ∈ P.toValuationSubring →
      Place.evalAt P x = z → P.ord (x - algebraMap ℂ F z) = 1)
    (hηord : ∀ z ∈ V, ∀ W : Place ℂ F',
      φ x ∈ W.toValuationSubring → Place.evalAt W (φ x) = z →
        W.ord (φ x - algebraMap ℂ F' z) = 1)
    (hrel : ∀ W ∈ η.source,
      W.restrictAlong φ hφ ∈ ζ.source ∧
        ζ (W.restrictAlong φ hφ) = η W)
    {θ : Ω[F⁄ℂ]} (hθ : θ ∈ regularDifferentials ℂ F)
    {z : ℂ} (hz : z ∈ V) :
    coeffIn η (Differential.pullbackAlong φ θ) z = coeffIn ζ θ z := by
  classical
  haveI hgenF : ∀ v : Place ℂ F, v.DCoordGenerates :=
    dCoordGenerates_of_isCurveOver (K := ℂ) (F := F)
  have htrφx : Transcendental ℂ (φ x) := by
    rintro ⟨p, hp0, hp⟩
    refine hx ⟨p, hp0, ?_⟩
    rw [Polynomial.aeval_algHom_apply] at hp
    exact (map_eq_zero_iff φ (RingHom.injective (φ : F →+* F'))).mp hp
  haveI hfd' : FiniteDimensional (IntermediateField.adjoin ℂ ({φ x} : Set F')) F' :=
    AlgebraicCurve.ConstantFieldDescent.finiteDimensional_adjoin_map (k := ℂ) (x := x)
      (by infer_instance : FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F) φ hfin
  have hfgF : ∃ y : F, Transcendental ℂ y ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({y} : Set F)) F :=
    ⟨x, hx, inferInstance⟩
  have hfgF' : ∃ y : F', Transcendental ℂ y ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({y} : Set F')) F' :=
    ⟨φ x, htrφx, inferInstance⟩
  let W : Place ℂ F' := η.symm z
  let P : Place ℂ F := ζ.symm z
  have hzη : z ∈ η.target := by simpa [hηtarg] using hz
  have hzζ : z ∈ ζ.target := by simpa [hζtarg] using hz
  have hWη : W ∈ η.source := η.map_target hzη
  have hPζ : P ∈ ζ.source := ζ.map_target hzζ
  have hηW : η W = z := η.right_inv hzη
  have hζP : ζ P = z := ζ.right_inv hzζ
  have hrelW := hrel W hWη
  have hρWmem : W.restrictAlong φ hφ ∈ ζ.source := hrelW.1
  have hρWcoord : ζ (W.restrictAlong φ hφ) = z := by
    rw [hrelW.2, hηW]
  have hρW_P : W.restrictAlong φ hφ = P := by
    apply ζ.injOn hρWmem hPζ
    rw [hρWcoord, hζP]
  have hPx : x ∈ P.toValuationSubring := (hζsrc P hPζ).1
  have hPval : Place.evalAt P x = z := by
    rw [← hζP]
    exact (hζsrc P hPζ).2.symm
  have hWxmem : φ x ∈ W.toValuationSubring := by
    rw [← Place.mem_restrictAlong_iff φ hφ W x, hρW_P]
    exact hPx
  have hWval : Place.evalAt W (φ x) = z := by
    rw [← hηW]
    exact (hηsrc W hWη).2.symm
  have hPord : P.ord (x - algebraMap ℂ F z) = 1 := hζord z hz P hPx hPval
  have hWord : W.ord (φ x - algebraMap ℂ F' z) = 1 := hηord z hz W hWxmem hWval
  let c : F := P.differentialCoeff θ
  let t : F := P.dCoordFn
  have hrep : θ = c • KaehlerDifferential.D ℂ F t := by
    have h := (P.differentialCoeff_smul_dCoord θ).symm
    simpa [c, t, Place.dCoord_eq_D_dCoordFn] using h
  have hcmemP : c ∈ P.toValuationSubring := PrimitiveAlongProof.differentialCoeff_mem hθ P
  have htmemP : t ∈ P.toValuationSubring :=
    Place.mem_of_ord_nonneg P (Place.ne_zero_of_ord_eq_one P (Place.ord_dCoordFn P))
      (by rw [Place.ord_dCoordFn]; exact zero_le_one)
  have hcmemW : φ c ∈ W.toValuationSubring := by
    apply (Place.mem_restrictAlong_iff φ hφ W c).mp
    rwa [hρW_P]
  have hφtmemW : φ t ∈ W.toValuationSubring := by
    apply (Place.mem_restrictAlong_iff φ hφ W t).mp
    rwa [hρW_P]
  have hpull : Differential.pullbackAlong φ θ =
      φ c • KaehlerDifferential.D ℂ F' (φ t) := by
    rw [hrep, Differential.pullbackAlong_smul, Differential.pullbackAlong_D]
  have hcPval : Place.evalAt P c = Place.evalAt W (φ c) := by
    rw [← hρW_P]
    exact ContinuousRestrictProof.evalAt_restrictAlong φ hφ W
      (Place.isRational_of_isCurveOver W) (Place.isRational_of_isCurveOver _) c
  have hφcval : Place.evalAt W (φ c) = Place.evalAt P c := hcPval.symm
  have htPval : Place.evalAt P t = Place.evalAt W (φ t) := by
    rw [← hρW_P]
    exact ContinuousRestrictProof.evalAt_restrictAlong φ hφ W
      (Place.isRational_of_isCurveOver W) (Place.isRational_of_isCurveOver _) t
  have hφtval : Place.evalAt W (φ t) = Place.evalAt P t := htPval.symm
  let cP := extChartAt 𝓘(ℂ, ℂ) P P
  let cW := extChartAt 𝓘(ℂ, ℂ) W W
  have hc_readP : (fun u : ℂ => P.readDifferential θ u) =ᶠ[𝓝 cP]
      fun u : ℂ => P.chartRead c u * deriv (P.chartRead t) u := by
    have h := (AlgebraicCurve.Place.readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv
      F hfgF hF P htmemP c).2 hcmemP
    have h' : ∀ᶠ u in 𝓝 cP,
        P.readDifferential (c • KaehlerDifferential.D ℂ F t) u =
          P.chartRead c u * deriv (P.chartRead t) u := by
      dsimp [cP]
      exact h
    filter_upwards [h'] with u hu
    simpa [hrep] using hu
  have hc_readW : (fun u : ℂ => W.readDifferential (Differential.pullbackAlong φ θ) u)
      =ᶠ[𝓝 cW] fun u : ℂ =>
        W.chartRead (φ c) u * deriv (W.chartRead (φ t)) u := by
    have h := (AlgebraicCurve.Place.readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv
      F' hfgF' hF' W hφtmemW (φ c)).2 hcmemW
    have h' : ∀ᶠ u in 𝓝 cW,
        W.readDifferential (φ c • KaehlerDifferential.D ℂ F' (φ t)) u =
          W.chartRead (φ c) u * deriv (W.chartRead (φ t)) u := by
      dsimp [cW]
      exact h
    filter_upwards [h'] with u hu
    simpa [hpull] using hu
  have hreadP : P.readDifferential θ cP =
      P.chartRead c cP * deriv (P.chartRead t) cP := hc_readP.eq_of_nhds
  have hreadW : W.readDifferential (Differential.pullbackAlong φ θ) cW =
      W.chartRead (φ c) cW * deriv (W.chartRead (φ t)) cW := hc_readW.eq_of_nhds
  have hchart_c : W.chartRead (φ c) cW = P.chartRead c cP := by
    rw [Place.chartRead_apply, Place.chartRead_apply]
    have hWc : (extChartAt 𝓘(ℂ, ℂ) W).symm cW = W := by simp [cW]
    have hPc : (extChartAt 𝓘(ℂ, ℂ) P).symm cP = P := by simp [cP]
    rw [hWc, hPc]
    exact hφcval
  have hP_an : AnalyticAt ℂ (P.chartRead t) cP :=
    Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF P htmemP
  have hW_an : AnalyticAt ℂ (W.chartRead (φ t)) cW :=
    Place.analyticAt_evalAt_extChartAt_symm_of_mem F' hF' W hφtmemW
  have hζ_an := sheet_analyticAt hF hx hζtarg hζsrc hζord hPζ
  have hη_an := sheet_analyticAt hF' htrφx hηtarg hηsrc hηord hWη
  have hP_inv_an : AnalyticAt ℂ ((extChartAt 𝓘(ℂ, ℂ) P) ∘ ζ.symm) z := by
    have h := analyticAt_inv_of_analytic ζ hPζ hζ_an.1 hζ_an.2
    simpa [hζP] using h
  have hW_inv_an : AnalyticAt ℂ ((extChartAt 𝓘(ℂ, ℂ) W) ∘ η.symm) z := by
    have h := analyticAt_inv_of_analytic η hWη hη_an.1 hη_an.2
    simpa [hηW] using h
  let innerP : ℂ → ℂ := (extChartAt 𝓘(ℂ, ℂ) P) ∘ ζ.symm
  let innerW : ℂ → ℂ := (extChartAt 𝓘(ℂ, ℂ) W) ∘ η.symm
  have hinnerPz : innerP z = cP := by
    dsimp [innerP, cP]
  have hinnerWz : innerW z = cW := by
    dsimp [innerW, cW]
  have hInner_eq : (fun z' : ℂ => P.chartRead t (innerP z')) =ᶠ[𝓝 z]
      fun z' : ℂ => W.chartRead (φ t) (innerW z') := by
    have hsrcP : ∀ᶠ z' in 𝓝 z, z' ∈ ζ.target :=
      ζ.open_target.mem_nhds hzζ
    have hsrcW : ∀ᶠ z' in 𝓝 z, z' ∈ η.target :=
      η.open_target.mem_nhds hzη
    have hmemPext : ∀ᶠ z' in 𝓝 z, ζ.symm z' ∈ (extChartAt 𝓘(ℂ, ℂ) P).source := by
      have hcont : ContinuousAt ζ.symm z :=
        (ζ.continuousOn_symm).continuousAt (ζ.open_target.mem_nhds hzζ)
      have hmem : ζ.symm z = P := by dsimp [P]
      have hopen : (extChartAt 𝓘(ℂ, ℂ) P).source ∈ 𝓝 P :=
        (isOpen_extChartAt_source P).mem_nhds (mem_extChartAt_source P)
      rw [← hmem] at hopen
      exact hcont.preimage_mem_nhds hopen
    have hmemWext : ∀ᶠ z' in 𝓝 z, η.symm z' ∈ (extChartAt 𝓘(ℂ, ℂ) W).source := by
      have hcont : ContinuousAt η.symm z :=
        (η.continuousOn_symm).continuousAt (η.open_target.mem_nhds hzη)
      have hmem : η.symm z = W := by dsimp [W]
      have hopen : (extChartAt 𝓘(ℂ, ℂ) W).source ∈ 𝓝 W :=
        (isOpen_extChartAt_source W).mem_nhds (mem_extChartAt_source W)
      rw [← hmem] at hopen
      exact hcont.preimage_mem_nhds hopen
    filter_upwards [hsrcP, hsrcW, hmemPext, hmemWext] with z' hz'P hz'W hz'Pext hz'Wext
    have hζ_src : ζ.symm z' ∈ ζ.source := ζ.map_target hz'P
    have hη_src : η.symm z' ∈ η.source := η.map_target hz'W
    have hrel' := hrel (η.symm z') hη_src
    have hζsymm_eq : ζ.symm z' = (η.symm z').restrictAlong φ hφ := by
      apply ζ.injOn hζ_src hrel'.1
      rw [hrel'.2, η.right_inv hz'W]
      exact ζ.right_inv hz'P
    have hφt_eq : Place.evalAt (η.symm z') (φ t) = Place.evalAt (ζ.symm z') t := by
      have h := ContinuousRestrictProof.evalAt_restrictAlong φ hφ (η.symm z')
        (Place.isRational_of_isCurveOver _) (Place.isRational_of_isCurveOver _) t
      rw [← hζsymm_eq] at h
      exact h.symm
    have hleft : P.chartRead t (innerP z') = Place.evalAt (ζ.symm z') t := by
      rw [Place.chartRead_apply]
      have hval : (extChartAt 𝓘(ℂ, ℂ) P).symm (innerP z') = ζ.symm z' := by
        dsimp [innerP]
        exact (extChartAt 𝓘(ℂ, ℂ) P).left_inv hz'Pext
      rw [hval]
    have hright : W.chartRead (φ t) (innerW z') = Place.evalAt (η.symm z') (φ t) := by
      rw [Place.chartRead_apply]
      have hval : (extChartAt 𝓘(ℂ, ℂ) W).symm (innerW z') = η.symm z' := by
        dsimp [innerW]
        exact (extChartAt 𝓘(ℂ, ℂ) W).left_inv hz'Wext
      rw [hval]
    rw [hleft, hright]
    exact hφt_eq.symm
  have hEq_deriv := hInner_eq.deriv_eq
  have hderW : deriv (fun z' : ℂ => W.chartRead (φ t) (innerW z')) z =
      deriv (W.chartRead (φ t)) cW * deriv innerW z := by
    have h1 : HasDerivAt (W.chartRead (φ t)) (deriv (W.chartRead (φ t)) cW)
        (innerW z) := by
      rw [hinnerWz]
      exact hW_an.differentiableAt.hasDerivAt
    have h2 : HasDerivAt innerW (deriv innerW z) z :=
      hW_inv_an.differentiableAt.hasDerivAt
    have hcomp := h1.comp z h2
    simpa [Function.comp_def] using hcomp.deriv
  have hderP : deriv (fun z' : ℂ => P.chartRead t (innerP z')) z =
      deriv (P.chartRead t) cP * deriv innerP z := by
    have h1 : HasDerivAt (P.chartRead t) (deriv (P.chartRead t) cP) (innerP z) := by
      rw [hinnerPz]
      exact hP_an.differentiableAt.hasDerivAt
    have h2 : HasDerivAt innerP (deriv innerP z) z :=
      hP_inv_an.differentiableAt.hasDerivAt
    have hcomp := h1.comp z h2
    simpa [Function.comp_def] using hcomp.deriv
  have hderiv_eq : deriv (P.chartRead t) cP * deriv innerP z =
      deriv (W.chartRead (φ t)) cW * deriv innerW z := by
    have h' := hEq_deriv
    rw [hderP, hderW] at h'
    exact h'
  have hfin_eq : deriv (W.chartRead (φ t)) cW * deriv innerW z =
      deriv (P.chartRead t) cP * deriv innerP z := hderiv_eq.symm
  conv_lhs => rw [← hηW]
  conv_rhs => rw [← hζP]
  rw [CellPeriods.coeff_apply_self η hWη (Differential.pullbackAlong φ θ),
      CellPeriods.coeff_apply_self ζ hPζ θ]
  rw [hηW, hζP]
  change W.readDifferential (Differential.pullbackAlong φ θ) cW *
      deriv innerW z = P.readDifferential θ cP * deriv innerP z
  rw [hreadW, hreadP, hchart_c]
  calc
    P.chartRead c cP * deriv (W.chartRead (φ t)) cW * deriv innerW z =
        P.chartRead c cP * (deriv (W.chartRead (φ t)) cW * deriv innerW z) := by ring
    _ = P.chartRead c cP * (deriv (P.chartRead t) cP * deriv innerP z) := by rw [hfin_eq]
    _ = P.chartRead c cP * deriv (P.chartRead t) cP * deriv innerP z := by ring


/-- **Trace values on an unramified sheet family.**  The value at a base-sheet point
`P = (ζ i)⁻¹ z` of the trace of a function regular on the fibre is the sum of its values
on the matched sheets of `φ x` above that base sheet. -/
private lemma evalAt_traceAlong_sheet_aux
    {F F' : Type}
    [Field F] [Algebra ℂ F] [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
    [Field F'] [Algebra ℂ F'] [IsCurveOver ℂ F'] [Algebra.EssFiniteType ℂ F']
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]
    [TopologicalSpace (Place ℂ F')] [ChartedSpace ℂ (Place ℂ F')]
    [T2Space (Place ℂ F')] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F')]
    (φ : F →ₐ[ℂ] F') (hφ : φ.toRingHom.IsIntegral)
    (hfin : AlgebraicCurve.FiniteAlong ℂ φ)
    (hsep : AlgebraicCurve.SeparableAlong ℂ φ)
    {x : F} (_hx : Transcendental ℂ x)
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F]
    {V : Set ℂ} {n m : ℕ}
    {ζ : Fin n → OpenPartialHomeomorph (Place ℂ F) ℂ}
    (hζ : ScaleData.IsSheetFam x V ζ)
    {η : Fin m → OpenPartialHomeomorph (Place ℂ F') ℂ}
    (hη : ScaleData.IsSheetFam (φ x) V η)
    (rel : Fin m → Fin n)
    (hrel : ∀ (j : Fin m) (W : Place ℂ F'), W ∈ (η j).source →
      W.restrictAlong φ hφ ∈ (ζ (rel j)).source ∧
        (ζ (rel j)) (W.restrictAlong φ hφ) = (η j) W)
    (hcard_rel : ∀ i : Fin n,
      Nat.card {j : Fin m // rel j = i} = finrankAlong ℂ φ)
    (hζord : ∀ z ∈ V, ∀ P : Place ℂ F, x ∈ P.toValuationSubring →
      Place.evalAt P x = z → P.ord (x - algebraMap ℂ F z) = 1)
    (hηord : ∀ z ∈ V, ∀ W : Place ℂ F', φ x ∈ W.toValuationSubring →
      Place.evalAt W (φ x) = z → W.ord (φ x - algebraMap ℂ F' z) = 1)
    {i : Fin n} {z : ℂ} (hz : z ∈ V) (g : F')
    (hg_reg : ∀ j : {j : Fin m // rel j = i},
      0 ≤ ((η j.1).symm z).ord g) :
    (letI : Algebra F F' := algebraAlong φ;
      Place.evalAt ((ζ i).symm z) (Algebra.trace F F' g)) =
      ∑ j : {j : Fin m // rel j = i},
        Place.evalAt ((η j.1).symm z) g := by
  classical
  letI : Algebra F F' := algebraAlong φ
  haveI := isScalarTower_along φ
  haveI hFin : Module.Finite F F' := hfin
  haveI hSep : Algebra.IsSeparable F F' := hsep
  have hζ0 := hζ
  have hη0 := hη
  rcases hζ with ⟨hζtarg, hζsrc, hζdisj, hζcov⟩
  rcases hη with ⟨hηtarg, hηsrc, hηdisj, hηcov⟩
  let P : Place ℂ F := (ζ i).symm z
  have hzζ : z ∈ (ζ i).target := by simpa [hζtarg i] using hz
  have hPζ : P ∈ (ζ i).source := (ζ i).map_target hzζ
  have hζP : (ζ i) P = z := (ζ i).right_inv hzζ
  have hPx : x ∈ P.toValuationSubring := (hζsrc i P hPζ).1
  have hPval : Place.evalAt P x = z := by
    rw [← hζP]
    exact (hζsrc i P hPζ).2.symm
  have hPord : P.ord (x - algebraMap ℂ F z) = 1 := hζord z hz P hPx hPval
  let Wj : {j : Fin m // rel j = i} → Place ℂ F' :=
    fun j => (η j.1).symm z
  have hWj_src : ∀ j : {j : Fin m // rel j = i},
      Wj j ∈ (η j.1).source := fun j =>
    (η j.1).map_target (by simpa [hηtarg j.1] using hz)
  have hWj_val : ∀ j : {j : Fin m // rel j = i},
      Place.evalAt (Wj j) (φ x) = z := by
    intro j
    have hsrc := hηsrc j.1 (Wj j) (hWj_src j)
    rw [← hsrc.2]
    exact (η j.1).right_inv (by simpa [hηtarg j.1] using hz)
  have hfiber_set : P.fiber F' = Finset.univ.image Wj := by
    have h := sheet_fiberAlong_eq_image (φ := φ) (i := i) hφ hζ0 hη0 rel hrel hz
    simpa [P, Place.fiberAlong] using h
  have hWj_inj : Function.Injective Wj := by
    intro j k hjk
    by_contra hne
    have hne1 : j.1 ≠ k.1 := fun h => hne (Subtype.ext h)
    exact Set.disjoint_left.mp (hηdisj hne1) (hWj_src j) (by rw [hjk]; exact hWj_src k)
  have hWj_fiber : ∀ j : {j : Fin m // rel j = i}, Wj j ∈ P.fiber F' := by
    intro j
    rw [hfiber_set]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hfiber_sum : ∑ W ∈ P.fiber F', W.evalAt g =
      ∑ j : {j : Fin m // rel j = i}, (Wj j).evalAt g := by
    rw [hfiber_set, Finset.sum_image (fun j _ k _ h => hWj_inj h)]
  have hpos_deg : 0 < finrankAlong ℂ φ := Module.finrank_pos
  have hnonempty_idx : Nonempty {j : Fin m // rel j = i} := by
    have hcard_fin : Fintype.card {j : Fin m // rel j = i} = finrankAlong ℂ φ := by
      rw [← Nat.card_eq_fintype_card]
      exact hcard_rel i
    exact Fintype.card_pos_iff.mp (by rw [hcard_fin]; exact hpos_deg)
  let T : Finset ℂ :=
    Finset.univ.image (fun j : {j : Fin m // rel j = i} => - (Wj j).evalAt g)
  obtain ⟨c, hcT⟩ := Infinite.exists_notMem_finset T
  have hc_val : ∀ j : {j : Fin m // rel j = i}, (Wj j).evalAt g + c ≠ 0 := by
    intro j h0
    apply hcT
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
    exact neg_eq_of_add_eq_zero_right h0
  let gc : F' := g + algebraMap ℂ F' c
  have hgc_eval : ∀ j : {j : Fin m // rel j = i}, (Wj j).evalAt gc = (Wj j).evalAt g + c := by
    intro j
    have hgmem : g ∈ (Wj j).toValuationSubring := by
      by_cases hg0 : g = 0
      · rw [hg0]; exact zero_mem _
      · exact Place.mem_of_ord_nonneg (Wj j) hg0 (hg_reg j)
    have hcmem : algebraMap ℂ F' c ∈ (Wj j).toValuationSubring :=
      (Wj j).algebraMap_mem' c
    dsimp [gc]
    rw [Place.evalAt_add (Wj j) (Place.isRational_of_isCurveOver (Wj j)) hgmem hcmem,
      Place.evalAt_algebraMap]
  have hgcmem : ∀ j : {j : Fin m // rel j = i}, gc ∈ (Wj j).toValuationSubring := by
    intro j
    have hgmem : g ∈ (Wj j).toValuationSubring := by
      by_cases hg0 : g = 0
      · rw [hg0]; exact zero_mem _
      · exact Place.mem_of_ord_nonneg (Wj j) hg0 (hg_reg j)
    exact add_mem hgmem ((Wj j).algebraMap_mem' c)
  have hgc_ne : gc ≠ 0 := by
    intro h0
    obtain ⟨j0⟩ := hnonempty_idx
    have h0eval : (Wj j0).evalAt gc = 0 := by rw [h0, Place.evalAt_zero]
    rw [hgc_eval j0] at h0eval
    exact (hc_val j0) h0eval
  have hgc_eval_ne : ∀ j : {j : Fin m // rel j = i}, (Wj j).evalAt gc ≠ 0 := by
    intro j
    rw [hgc_eval j]
    exact hc_val j
  have hgc_ord : ∀ W ∈ P.fiber F', W.ord gc = 0 := by
    intro W hW
    rw [hfiber_set] at hW
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hW
    have hnn : 0 ≤ (Wj j).ord gc :=
      Place.ord_nonneg_of_mem (Wj j) (hgcmem j)
    have hle : (Wj j).ord gc ≤ 0 := by
      by_contra hnot
      have hpos : 0 < (Wj j).ord gc := lt_of_not_ge hnot
      exact hgc_eval_ne j ((Wj j).evalAt_eq_zero_of_ord_pos hgc_ne hpos)
    exact le_antisymm hle hnn
  have htrace_formula := AlgebraicCurve.Place.evalAt_trace_eq_sum_fiber
    (K := ℂ) (F := F) (F' := F') (v := P)
    (Place.isRational_of_isCurveOver P)
    (fun W _ => Place.isRational_of_isCurveOver W) gc hgc_ne hgc_ord
  have hram_one : ∀ W ∈ P.fiber F', W.ramificationIndex F = 1 := by
    intro W hW
    rw [Place.mem_fiber] at hW
    have hWrest : W.restrictAlong φ hφ = P := by simpa [Place.restrictAlong] using hW
    have hWxmem : φ x ∈ W.toValuationSubring := by
      rw [← Place.mem_restrictAlong_iff φ hφ W x, hWrest]
      exact hPx
    have hWval : Place.evalAt W (φ x) = z := by
      have hval := ContinuousRestrictProof.evalAt_restrictAlong φ hφ W
        (Place.isRational_of_isCurveOver W) (Place.isRational_of_isCurveOver _) x
      rw [hWrest, hPval] at hval
      exact hval.symm
    have hordφ := hηord z hz W hWxmem hWval
    have hordrel := Place.ord_restrictAlong φ hφ W (x - algebraMap ℂ F z)
    have hleft : φ (x - algebraMap ℂ F z) = φ x - algebraMap ℂ F' z := by simp
    rw [hleft, hordφ, hWrest, hPord, mul_one] at hordrel
    have hramZ : (W.ramificationIndexAlong φ : ℤ) = 1 := hordrel.symm
    have hram : W.ramificationIndexAlong φ = 1 := by exact_mod_cast hramZ
    simpa [Place.ramificationIndexAlong] using hram
  have htrace_formula' : P.evalAt (Algebra.trace F F' gc) =
      ∑ W ∈ P.fiber F', W.evalAt gc := by
    rw [htrace_formula]
    refine Finset.sum_congr rfl fun W hW => ?_
    rw [hram_one W hW, one_smul]
  have hsum_gc : ∑ W ∈ P.fiber F', W.evalAt gc =
      ∑ W ∈ P.fiber F', W.evalAt g + (finrankAlong ℂ φ : ℂ) * c := by
    have hsum_eq : ∑ W ∈ P.fiber F', W.evalAt gc =
        ∑ W ∈ P.fiber F', (W.evalAt g + c) := by
      refine Finset.sum_congr rfl fun W hW => ?_
      rw [hfiber_set] at hW
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hW
      exact hgc_eval j
    rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_const]
    congr 1
    have hcard_fib : (P.fiber F').card = finrankAlong ℂ φ := by
      rw [hfiber_set, Finset.card_image_of_injective _ hWj_inj]
      simp only [Finset.card_univ]
      rw [← Nat.card_eq_fintype_card]
      exact hcard_rel i
    rw [hcard_fib]
    simp [nsmul_eq_mul]
  have hmem_trace_g : Algebra.trace F F' g ∈ P.toValuationSubring := by
    apply AlgebraicCurve.Place.TraceDifferentBound.trace_mem_of_le_ord
      (K := ℂ) (F := F) (F' := F') P g
    intro W hW
    have hWrest : W.restrictAlong φ hφ = P := by simpa [Place.restrictAlong] using hW
    have hWmem : W ∈ P.fiber F' :=
      Place.mem_fiber.mpr (by simpa [Place.restrictAlong] using hWrest)
    have hram := hram_one W hWmem
    have hg_nonneg : 0 ≤ W.ord g := by
      rw [hfiber_set] at hWmem
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hWmem
      exact hg_reg j
    rw [hram]
    simp only [Nat.cast_one, sub_self]
    exact hg_nonneg
  have hmem_trace_const : Algebra.trace F F' (algebraMap ℂ F' c) ∈ P.toValuationSubring := by
    have htower : algebraMap ℂ F' c = algebraMap F F' (algebraMap ℂ F c) := by
      rw [IsScalarTower.algebraMap_apply ℂ F F']
    rw [htower, Algebra.trace_algebraMap]
    have hsmul : Module.finrank F F' • (algebraMap ℂ F c) =
        algebraMap ℂ F ((finrankAlong ℂ φ : ℕ) • c) := by
      have hfr : finrankAlong ℂ φ = Module.finrank F F' := rfl
      simp [hfr, Algebra.smul_def, map_mul, map_natCast]
    rw [hsmul]
    exact P.algebraMap_mem' _
  have hconst_eval : P.evalAt (Algebra.trace F F' (algebraMap ℂ F' c)) =
      (finrankAlong ℂ φ : ℂ) * c := by
    have htower : algebraMap ℂ F' c = algebraMap F F' (algebraMap ℂ F c) := by
      rw [IsScalarTower.algebraMap_apply ℂ F F']
    rw [htower, Algebra.trace_algebraMap]
    have hsmul : Module.finrank F F' • (algebraMap ℂ F c) =
        algebraMap ℂ F ((finrankAlong ℂ φ : ℕ) • c) := by
      have hfr : finrankAlong ℂ φ = Module.finrank F F' := rfl
      simp [hfr, Algebra.smul_def, map_mul, map_natCast]
    rw [hsmul, Place.evalAt_algebraMap]
    simp [nsmul_eq_mul]
  have htrace_gc : P.evalAt (Algebra.trace F F' gc) =
      P.evalAt (Algebra.trace F F' g) + (finrankAlong ℂ φ : ℂ) * c := by
    have hgc_split : gc = g + algebraMap ℂ F' c := rfl
    have htrace_split : Algebra.trace F F' gc =
        Algebra.trace F F' g + Algebra.trace F F' (algebraMap ℂ F' c) := by
      dsimp [gc]
      rw [map_add]
    have heval_add := Place.evalAt_add P (Place.isRational_of_isCurveOver P)
      hmem_trace_g hmem_trace_const
    calc
      P.evalAt (Algebra.trace F F' gc) =
          P.evalAt (Algebra.trace F F' g + Algebra.trace F F' (algebraMap ℂ F' c)) := by
            rw [htrace_split]
      _ = P.evalAt (Algebra.trace F F' g) +
          P.evalAt (Algebra.trace F F' (algebraMap ℂ F' c)) := heval_add
      _ = P.evalAt (Algebra.trace F F' g) + (finrankAlong ℂ φ : ℂ) * c := by
            rw [hconst_eval]
  have hstep : P.evalAt (Algebra.trace F F' gc) =
      ∑ W ∈ P.fiber F', W.evalAt gc := htrace_formula'
  rw [hstep, hsum_gc, hfiber_sum] at htrace_gc
  exact (add_right_cancel htrace_gc).symm


/-- **Local trace coefficient on matched unramified sheets.**  For a regular differential
`η'` on `F'`, the chart coefficient of its trace in a lower sheet equals the sum of the
chart coefficients of `η'` in the matched upper sheets above that sheet. -/
theorem coeffIn_traceAlong_sheet
    {F F' : Type}
    [Field F] [Algebra ℂ F] [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
    [Field F'] [Algebra ℂ F'] [IsCurveOver ℂ F'] [Algebra.EssFiniteType ℂ F']
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]
    [TopologicalSpace (Place ℂ F')] [ChartedSpace ℂ (Place ℂ F')]
    [T2Space (Place ℂ F')] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F')]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (hF' : ∀ f : F', f ≠ 0 → ∀ v : Place ℂ F',
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (φ : F →ₐ[ℂ] F') (hφ : φ.toRingHom.IsIntegral)
    (hfin : AlgebraicCurve.FiniteAlong ℂ φ)
    (hsep : AlgebraicCurve.SeparableAlong ℂ φ)
    {x : F} (hx : Transcendental ℂ x)
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F]
    {V : Set ℂ} {n m : ℕ}
    {ζ : Fin n → OpenPartialHomeomorph (Place ℂ F) ℂ}
    (hζ : ScaleData.IsSheetFam x V ζ)
    {η : Fin m → OpenPartialHomeomorph (Place ℂ F') ℂ}
    (hη : ScaleData.IsSheetFam (φ x) V η)
    (rel : Fin m → Fin n)
    (hrel : ∀ (j : Fin m) (W : Place ℂ F'), W ∈ (η j).source →
      W.restrictAlong φ hφ ∈ (ζ (rel j)).source ∧
        (ζ (rel j)) (W.restrictAlong φ hφ) = (η j) W)
    (hcard_rel : ∀ i : Fin n,
      Nat.card {j : Fin m // rel j = i} = finrankAlong ℂ φ)
    (hζord : ∀ z ∈ V, ∀ P : Place ℂ F, x ∈ P.toValuationSubring →
      Place.evalAt P x = z → P.ord (x - algebraMap ℂ F z) = 1)
    (hηord : ∀ z ∈ V, ∀ W : Place ℂ F', φ x ∈ W.toValuationSubring →
      Place.evalAt W (φ x) = z → W.ord (φ x - algebraMap ℂ F' z) = 1)
    {η' : Ω[F'⁄ℂ]} (hη' : η' ∈ regularDifferentials ℂ F')
    {i : Fin n} {z : ℂ} (hz : z ∈ V) :
    coeffIn (ζ i) (Differential.traceAlong φ η') z =
      ∑ j : {j : Fin m // rel j = i}, coeffIn (η j.1) η' z := by
  classical
  letI : Algebra F F' := algebraAlong φ
  haveI := isScalarTower_along φ
  haveI hFin : Module.Finite F F' := hfin
  haveI hSep : Algebra.IsSeparable F F' := hsep
  have htrφx : Transcendental ℂ (φ x) := by
    rintro ⟨p, hp0, hp⟩
    refine hx ⟨p, hp0, ?_⟩
    rw [Polynomial.aeval_algHom_apply] at hp
    exact (map_eq_zero_iff φ (RingHom.injective (φ : F →+* F'))).mp hp
  haveI hfd' : FiniteDimensional (IntermediateField.adjoin ℂ ({φ x} : Set F')) F' :=
    AlgebraicCurve.ConstantFieldDescent.finiteDimensional_adjoin_map (k := ℂ) (x := x)
      (by infer_instance : FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F) φ hfin
  haveI hInt_adjoin : Algebra.IsIntegral
      (IntermediateField.adjoin ℂ ({φ x} : Set F')) F' :=
    Algebra.IsIntegral.of_finite _ _
  haveI hsep_adjoin : Algebra.IsSeparable
      (IntermediateField.adjoin ℂ ({φ x} : Set F')) F' :=
    Algebra.IsSeparable.of_integral (IntermediateField.adjoin ℂ ({φ x} : Set F')) F'
  haveI halg_adjoin : Algebra.IsAlgebraic
      (IntermediateField.adjoin ℂ ({φ x} : Set F')) F' :=
    Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨g, hg_eq⟩ :=
    (KaehlerDifferential.exists_unique_smul_D_of_transcendental ℂ (φ x) htrφx η').exists
  have hpull_eq : η' = g • Differential.pullbackAlong φ (KaehlerDifferential.D ℂ F x) := by
    rw [hg_eq, Differential.pullbackAlong_D]
  have htrace_eq : Differential.traceAlong φ η' =
      (Algebra.trace F F' g) • KaehlerDifferential.D ℂ F x := by
    have h := Differential.traceAlong_smul_pullbackAlong φ hsep g (KaehlerDifferential.D ℂ F x)
    simpa [← hpull_eq] using h
  have hζ0 := hζ
  have hη0 := hη
  rcases hζ with ⟨hζtarg, hζsrc, hζdisj, hζcov⟩
  rcases hη with ⟨hηtarg, hηsrc, hηdisj, hηcov⟩
  let P : Place ℂ F := (ζ i).symm z
  have hzζ : z ∈ (ζ i).target := by simpa [hζtarg i] using hz
  have hPζ : P ∈ (ζ i).source := (ζ i).map_target hzζ
  have hζP : (ζ i) P = z := (ζ i).right_inv hzζ
  have hPx : x ∈ P.toValuationSubring := (hζsrc i P hPζ).1
  have hPval : Place.evalAt P x = z := by
    rw [← hζP]
    exact (hζsrc i P hPζ).2.symm
  have hPord : P.ord (x - algebraMap ℂ F z) = 1 := hζord z hz P hPx hPval
  let Wj : {j : Fin m // rel j = i} → Place ℂ F' :=
    fun j => (η j.1).symm z
  have hWj_src : ∀ j : {j : Fin m // rel j = i},
      Wj j ∈ (η j.1).source := fun j =>
    (η j.1).map_target (by simpa [hηtarg j.1] using hz)
  have hWj_val : ∀ j : {j : Fin m // rel j = i},
      Place.evalAt (Wj j) (φ x) = z := by
    intro j
    have hsrc := hηsrc j.1 (Wj j) (hWj_src j)
    rw [← hsrc.2]
    exact (η j.1).right_inv (by simpa [hηtarg j.1] using hz)
  -- `g` is regular at every matched point, from regularity of `η' = g · d(φ x)`.
  have hg_reg : ∀ j : {j : Fin m // rel j = i}, 0 ≤ (Wj j).ord g := by
    intro j
    let W := Wj j
    have hWs : W ∈ (η j.1).source := hWj_src j
    have hWval : W.evalAt (φ x) = z := hWj_val j
    have hWxmem : φ x ∈ W.toValuationSubring := (hηsrc j.1 W hWs).1
    have hordφ : W.ord (φ x - algebraMap ℂ F' z) = 1 := hηord z hz W hWxmem hWval
    have hWreg : 0 ≤ W.ordDifferential η' :=
      ordDifferential_nonneg_of_mem_regular' hη' W
    have hWreg' : 0 ≤ W.ordDiff η' := by
      simpa [Place.ordDiff_eq_ordDifferential] using hWreg
    by_cases hg0 : g = 0
    · rw [hg0, Place.ord_zero]
    · have hD_ne : KaehlerDifferential.D ℂ F' (φ x) ≠ 0 := by
        have := KaehlerDifferential.D_ne_zero_of_transcendental ℂ (φ x) htrφx
        exact this
      have hD_ord : W.ordDiff (KaehlerDifferential.D ℂ F' (φ x)) = 0 := by
        have hf : φ x - algebraMap ℂ F' z ≠ 0 := by
          intro h0
          have hxeq : φ x = algebraMap ℂ F' z := sub_eq_zero.mp h0
          exact htrφx (hxeq ▸ isAlgebraic_algebraMap z)
        have hordne : W.ord (φ x - algebraMap ℂ F' z) ≠ 0 := by
          rw [hordφ]; norm_num
        have h := AlgebraicCurve.Place.ordDiff_D_eq_ord_sub_one (φ x) W hordne
        have hD : KaehlerDifferential.D ℂ F' (φ x - algebraMap ℂ F' z) =
            KaehlerDifferential.D ℂ F' (φ x) := by
          simp
        rw [hD, hordφ] at h
        simpa using h
      have hsmul := AlgebraicCurve.Place.ordDiff_smul_of_perfectField (φ x) W hg0 hD_ne
      -- hsmul : W.ordDiff (g • D (φ x)) = W.ord g + W.ordDiff (D (φ x))
      have hη'_eq : η' = g • KaehlerDifferential.D ℂ F' (φ x) := hg_eq
      rw [hη'_eq, hsmul, hD_ord] at hWreg'
      simpa [W] using hWreg'
  -- Membership of `trace g` at `P`, using the trace-integrality criterion.
  have hram_one : ∀ W ∈ P.fiber F', W.ramificationIndex F = 1 := by
    intro W hW
    rw [Place.mem_fiber] at hW
    have hWrest : W.restrictAlong φ hφ = P := by simpa [Place.restrictAlong] using hW
    have hWxmem : φ x ∈ W.toValuationSubring := by
      rw [← Place.mem_restrictAlong_iff φ hφ W x, hWrest]
      exact hPx
    have hWval : Place.evalAt W (φ x) = z := by
      have hval := ContinuousRestrictProof.evalAt_restrictAlong φ hφ W
        (Place.isRational_of_isCurveOver W) (Place.isRational_of_isCurveOver _) x
      rw [hWrest, hPval] at hval
      exact hval.symm
    have hordφ := hηord z hz W hWxmem hWval
    have hordrel := Place.ord_restrictAlong φ hφ W (x - algebraMap ℂ F z)
    have hleft : φ (x - algebraMap ℂ F z) = φ x - algebraMap ℂ F' z := by simp
    rw [hleft, hordφ, hWrest, hPord, mul_one] at hordrel
    have hramZ : (W.ramificationIndexAlong φ : ℤ) = 1 := hordrel.symm
    have hram : W.ramificationIndexAlong φ = 1 := by exact_mod_cast hramZ
    simpa [Place.ramificationIndexAlong] using hram
  have hmem_trace_g : Algebra.trace F F' g ∈ P.toValuationSubring := by
    apply AlgebraicCurve.Place.TraceDifferentBound.trace_mem_of_le_ord
      (K := ℂ) (F := F) (F' := F') P g
    intro W hW
    have hWrest : W.restrictAlong φ hφ = P := by simpa [Place.restrictAlong] using hW
    have hWmem : W ∈ P.fiber F' :=
      Place.mem_fiber.mpr (by simpa [Place.restrictAlong] using hWrest)
    have hram := hram_one W hWmem
    have hg_nonneg : 0 ≤ W.ord g := by
      have hfib := sheet_fiberAlong_eq_image (φ := φ) (i := i) hφ hζ0 hη0 rel hrel hz
      have hW' : W ∈ Place.fiberAlong φ hφ P := by
        simpa [P, Place.fiberAlong] using hWmem
      rw [hfib] at hW'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hW'
      exact hg_reg j
    rw [hram]
    simp only [Nat.cast_one, sub_self]
    exact hg_nonneg
  -- Evaluate both sides sheet by sheet.
  have htrace_coeff : coeffIn (ζ i) (Differential.traceAlong φ η') z =
      Place.evalAt P (Algebra.trace F F' g) := by
    rw [htrace_eq, ← hζP]
    exact coeffIn_smul_D_coord_sheet hF hx (hζtarg i)
      (fun Q hQ => hζsrc i Q hQ) hζord hPζ hmem_trace_g
  have hsum_coeff : ∑ j : {j : Fin m // rel j = i}, coeffIn (η j.1) η' z =
      ∑ j : {j : Fin m // rel j = i}, (Wj j).evalAt g := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hWs : Wj j ∈ (η j.1).source := hWj_src j
    have hzηj : z ∈ (η j.1).target := by simpa [hηtarg j.1] using hz
    have hηj_coord : (η j.1) (Wj j) = z := (η j.1).right_inv hzηj
    have hg_mem : g ∈ (Wj j).toValuationSubring := by
      by_cases hg0 : g = 0
      · rw [hg0]; exact zero_mem _
      · exact Place.mem_of_ord_nonneg (Wj j) hg0 (hg_reg j)
    have hcoeff := coeffIn_smul_D_coord_sheet hF' htrφx (hηtarg j.1)
      (fun W hW => hηsrc j.1 W hW) hηord hWs hg_mem
    -- `hcoeff : coeffIn (η j) (g • D (φ x)) ((η j) (Wj j)) = evalAt (Wj j) g`
    rw [← hηj_coord]
    rw [hg_eq]
    exact hcoeff
  have heval_sum := evalAt_traceAlong_sheet_aux (φ := φ) hφ hfin hsep hx hζ0 hη0
    rel hrel hcard_rel hζord hηord hz g hg_reg
  -- `heval_sum` has an explicit local algebra instance, matching ours.
  rw [htrace_coeff, hsum_coeff, ← heval_sum]


/-! ## Global assembly: chart decomposition helpers -/

section GlobalAssembly

/-- The density of two differentials in the canonical chart at `p`. -/
private noncomputable def canonicalDensity (p : Place ℂ F) (θ₁ θ₂ : Ω[F⁄ℂ]) (z : ℂ) : ℂ :=
  coeffIn (chart p) θ₁ z * conj (coeffIn (chart p) θ₂ z)

/-- The density of two differentials in an arbitrary chart `ζ`. -/
private noncomputable def chartDensity (ζ : OpenPartialHomeomorph (Place ℂ F) ℂ)
    (θ₁ θ₂ : Ω[F⁄ℂ]) (z : ℂ) : ℂ :=
  coeffIn ζ θ₁ z * conj (coeffIn ζ θ₂ z)

/-- A partition function read through a canonical chart, as a complex-valued function. -/
private lemma partitionRead_eq_chart_symm {ι : Type*} (ρ : ι → Place ℂ F → ℝ)
    (p : Place ℂ F) (i : ι) (z : ℂ) :
    partitionRead ρ p i z = ((ρ i ((chart p).symm z) : ℝ) : ℂ) := by
  simp [partitionRead, partitionChart, chart_symm_apply_eq_extChartAt_symm]

/-- The preimage under the inverse of a canonical chart of an open set, intersected
with the chart target, is open (and hence measurable) in the plane. -/
private lemma measurableSet_chartTarget_preimage_open
    (p : Place ℂ F) {U : Set (Place ℂ F)} (hU : IsOpen U) :
    MeasurableSet {z : ℂ | z ∈ (chart p).target ∧ (chart p).symm z ∈ U} := by
  have hset : {z : ℂ | z ∈ (chart p).target ∧ (chart p).symm z ∈ U}
      = (chart p) '' ((chart p).source ∩ U) := by
    ext z
    constructor
    · rintro ⟨hzt, hzU⟩
      exact ⟨(chart p).symm z, ⟨(chart p).map_target hzt, hzU⟩,
        (chart p).right_inv hzt⟩
    · rintro ⟨x, ⟨hxs, hxU⟩, rfl⟩
      refine ⟨(chart p).map_source hxs, ?_⟩
      rw [(chart p).left_inv hxs]
      exact hxU
  rw [hset]
  exact ((chart p).isOpen_image_source_inter hU).measurableSet

/-- Measurability of the chart-coordinate piece of a Borel set of the form
`U q \ ⋃ k < q, U k` with open `U k`. -/
private lemma measurableSet_chartTarget_preimage_open_diff
    (𝒟 : ChartDiskCover (Place ℂ F)) (i : Fin 𝒟.n)
    (U : ℕ → Set (Place ℂ F)) (hUopen : ∀ k, IsOpen (U k)) (q : ℕ) :
    MeasurableSet {z : ℂ | z ∈ chartTarget 𝒟 i ∧
      (chart (𝒟.center i)).symm z ∈ U q \ ⋃ k ∈ Finset.range q, U k} := by
  let p := 𝒟.center i
  let A : ℕ → Set ℂ := fun k =>
    {z : ℂ | z ∈ chartTarget 𝒟 i ∧ (chart p).symm z ∈ U k}
  have hAm : ∀ k, MeasurableSet (A k) := by
    intro k
    have h := measurableSet_chartTarget_preimage_open p (hUopen k)
    have hset : A k = chartTarget 𝒟 i ∩
        {z : ℂ | z ∈ (chart p).target ∧ (chart p).symm z ∈ U k} := by
      ext z
      constructor
      · rintro ⟨hzT, hk⟩
        have hpt : z ∈ (chart p).target := by
          have h0 := chartTarget_subset_target (𝒟 := 𝒟) i hzT
          simpa [chart_target_eq_extChartAt p] using h0
        exact ⟨hzT, hpt, hk⟩
      · rintro ⟨hzT, -, hk⟩
        exact ⟨hzT, hk⟩
    rw [hset]
    exact (isOpen_chartTarget 𝒟 i).measurableSet.inter h
  have hset : {z : ℂ | z ∈ chartTarget 𝒟 i ∧
      (chart p).symm z ∈ U q \ ⋃ k ∈ Finset.range q, U k}
      = A q \ ⋃ k ∈ Finset.range q, A k := by
    ext z
    simp only [A, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion,
      Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨hzT, hqz, hnot⟩
      refine ⟨⟨hzT, hqz⟩, ?_⟩
      rintro ⟨k, hk, _, hkz⟩
      exact hnot ⟨k, hk, hkz⟩
    · rintro ⟨⟨hzT, hqz⟩, hnot⟩
      refine ⟨hzT, hqz, ?_⟩
      rintro ⟨k, hk, hkz⟩
      exact hnot ⟨k, hk, hzT, hkz⟩
  rw [hset]
  exact (hAm q).diff
    (MeasurableSet.biUnion (Finset.countable_toSet _) fun k _ => hAm k)

include hfg hF in
/-- **Chart decomposition of `intrinsicPair`.**  Given a countable disjoint family of
measurable pieces covering the complement of a finite bad set, `intrinsicPair` is the
sum over pieces of the corresponding chart integrals. -/
private lemma intrinsicPair_eq_sum_pieces
    (𝒟 : ChartDiskCover (Place ℂ F)) (ρ : SmoothCoverPartition 𝒟)
    (θ₁ θ₂ : ↥(regularDifferentials ℂ F))
    {ι : Type*} [Countable ι] (S : ι → Set (Place ℂ F))
    (Bad : Set (Place ℂ F)) (hBad : Bad.Finite)
    (hdisj : Pairwise fun a b => Disjoint (S a) (S b))
    (hcover : (⋃ q, S q) = Badᶜ)
    (hmeas : ∀ (q : ι) (i : Fin 𝒟.n),
      MeasurableSet {z : ℂ | z ∈ chartTarget 𝒟 i ∧
        (chart (𝒟.center i)).symm z ∈ S q}) :
    (HasSum (fun q : ι => ∑ i : Fin 𝒟.n,
        ∫ z in {z : ℂ | z ∈ chartTarget 𝒟 i ∧
            (chart (𝒟.center i)).symm z ∈ S q},
          partitionRead ρ.rho (𝒟.center i) i z *
            canonicalDensity (𝒟.center i) (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) z)
        (intrinsicPair 𝒟 ρ θ₁ θ₂)) ∧
    (∀ i : Fin 𝒟.n, Summable (fun q : ι =>
        ∫ z in {z : ℂ | z ∈ chartTarget 𝒟 i ∧
            (chart (𝒟.center i)).symm z ∈ S q},
          partitionRead ρ.rho (𝒟.center i) i z *
            canonicalDensity (𝒟.center i) (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) z)) := by
  classical
  let f : Fin 𝒟.n → ι → ℂ := fun i q =>
    ∫ z in {z : ℂ | z ∈ chartTarget 𝒟 i ∧
        (chart (𝒟.center i)).symm z ∈ S q},
      partitionRead ρ.rho (𝒟.center i) i z *
        canonicalDensity (𝒟.center i) (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) z
  have hInt : ∀ i : Fin 𝒟.n, IntegrableOn
      (fun z : ℂ => partitionRead ρ.rho (𝒟.center i) i z *
        canonicalDensity (𝒟.center i) (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) z)
      (chartTarget 𝒟 i) volume := by
    intro i
    have h := integrableOn_chartTarget_partition_mul_density (F := F) hfg hF 𝒟 i
      (ρ.rho i) (fun _ => (1 : ℝ)) (ρ.smooth i) contMDiff_const θ₁.2 θ₂.2
    have hEq : (fun z : ℂ => partitionChart (ρ.rho i) (𝒟.center i) z *
          partitionChart (fun _ => (1 : ℝ)) (𝒟.center i) z *
            (coeffIn (chart (𝒟.center i)) (θ₁ : Ω[F⁄ℂ]) z *
              conj (coeffIn (chart (𝒟.center i)) (θ₂ : Ω[F⁄ℂ]) z)))
        = (fun z : ℂ => partitionRead ρ.rho (𝒟.center i) i z *
            canonicalDensity (𝒟.center i) (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) z) := by
      funext z
      have h1 : partitionChart (fun _ : Place ℂ F => (1 : ℝ)) (𝒟.center i) z = 1 := by
        simp [partitionChart]
      rw [h1]
      simp only [partitionRead, canonicalDensity]
      ring
    rw [hEq] at h
    exact h
  have hHas : ∀ i : Fin 𝒟.n,
      HasSum (fun q : ι => f i q)
        (∫ z in chartTarget 𝒟 i,
          partitionRead ρ.rho (𝒟.center i) i z *
            canonicalDensity (𝒟.center i) (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) z) := by
    intro i
    let p := 𝒟.center i
    let e : OpenPartialHomeomorph (Place ℂ F) ℂ := chart p
    let g : ℂ → ℂ := fun z => partitionRead ρ.rho p i z *
      canonicalDensity p (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) z
    let A : ι → Set ℂ := fun q =>
      {z : ℂ | z ∈ chartTarget 𝒟 i ∧ e.symm z ∈ S q}
    let Fi : Set ℂ := {z : ℂ | z ∈ chartTarget 𝒟 i ∧ e.symm z ∈ Bad}
    have hFi_sub : Fi ⊆ e '' Bad := by
      intro z hz
      refine ⟨e.symm z, hz.2, ?_⟩
      have hzT : z ∈ e.target := by
        have hzT0 := chartTarget_subset_target (𝒟 := 𝒟) i hz.1
        simpa [e, chart, chart_target_eq_extChartAt p] using hzT0
      exact e.right_inv hzT
    have hFi_fin : Fi.Finite := (hBad.image e).subset hFi_sub
    have hFi_zero : volume Fi = 0 := hFi_fin.measure_zero volume
    have hunion : (⋃ q : ι, A q) = chartTarget 𝒟 i \ Fi := by
      ext z
      simp only [A, Fi, Set.mem_iUnion, Set.mem_sdiff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨q, hzT, hzq⟩
        refine ⟨hzT, ?_⟩
        rintro ⟨-, hzBad⟩
        have hgood : e.symm z ∈ Badᶜ := by
          rw [← hcover]
          exact Set.mem_iUnion.mpr ⟨q, hzq⟩
        exact hgood hzBad
      · rintro ⟨hzT, hznot⟩
        have hgood : e.symm z ∈ Badᶜ := fun h => hznot ⟨hzT, h⟩
        rw [← hcover] at hgood
        obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hgood
        exact ⟨q, hzT, hq⟩
    have hdisjA : Pairwise fun q q' => Disjoint (A q) (A q') := by
      intro q q' hne
      rw [Set.disjoint_left]
      intro z hz hz'
      exact Set.disjoint_left.mp (hdisj hne) hz.2 hz'.2
    have hmeasA : ∀ q : ι, MeasurableSet (A q) := fun q => hmeas q i
    have hfi_union : IntegrableOn g (⋃ q : ι, A q) volume := by
      rw [hunion]
      exact (hInt i).mono_set Set.sdiff_subset
    have hae : chartTarget 𝒟 i \ Fi =ᵐ[volume] chartTarget 𝒟 i := by
      rw [ae_eq_set]
      constructor
      · simp
      · have hset : chartTarget 𝒟 i \ (chartTarget 𝒟 i \ Fi) = Fi := by
          ext z
          by_cases h1 : z ∈ chartTarget 𝒟 i <;> simp [h1, Fi]
        rw [hset]
        exact hFi_zero
    have hhas0 : HasSum (fun q : ι => ∫ z in A q, g z)
        (∫ z in ⋃ q : ι, A q, g z) :=
      hasSum_integral_iUnion hmeasA hdisjA hfi_union
    have hEqInt : (∫ z in ⋃ q : ι, A q, g z) =
        ∫ z in chartTarget 𝒟 i, g z := by
      rw [hunion]
      exact setIntegral_congr_set hae
    rw [hEqInt] at hhas0
    simpa [f, g, A, p] using hhas0
  have hLHS : intrinsicPair 𝒟 ρ θ₁ θ₂ =
      ∑ i : Fin 𝒟.n, ∫ z in chartTarget 𝒟 i,
        partitionRead ρ.rho (𝒟.center i) i z *
          canonicalDensity (𝒟.center i) (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) z := by
    unfold intrinsicPair
    refine Finset.sum_congr rfl fun i _ => ?_
    refine setIntegral_congr_fun (isOpen_chartTarget 𝒟 i).measurableSet ?_
    intro z _
    simp only [canonicalDensity, partitionRead]
    ring
  have hHasAll : HasSum (fun q : ι => ∑ i : Fin 𝒟.n, f i q)
      (∑ i : Fin 𝒟.n, ∫ z in chartTarget 𝒟 i,
        partitionRead ρ.rho (𝒟.center i) i z *
          canonicalDensity (𝒟.center i) (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) z) :=
    hasSum_sum (s := Finset.univ) (fun i _ => hHas i)
  rw [hLHS.symm] at hHasAll
  exact ⟨hHasAll, fun i => (hHas i).summable⟩

/-! ### Chart replacement by an arbitrary analytic chart -/

/-- Change of variables for the image of a measurable set under the transition between
two arbitrary charts. -/
private lemma integral_image_chartTransition_measurable
    (e₁ e₂ : OpenPartialHomeomorph (Place ℂ F) ℂ)
    {D : Set ℂ} (hDmeas : MeasurableSet D)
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
    hDmeas ?_ ?_ φ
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

/-- Density transition from a canonical chart to an arbitrary analytic chart, integrated
over a measurable set. -/
private lemma integral_density_transition_sheet
    (p : Place ℂ F) (ζ : OpenPartialHomeomorph (Place ℂ F) ℂ)
    (hζ : ∀ Q ∈ ζ.source,
      AnalyticAt ℂ (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm) (extChartAt 𝓘(ℂ, ℂ) Q Q) ∧
      deriv (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm) (extChartAt 𝓘(ℂ, ℂ) Q Q) ≠ 0)
    {D : Set ℂ} (hDmeas : MeasurableSet D) (hDsub : D ⊆ (chart p).target)
    (hDsrc : ∀ z ∈ D, (chart p).symm z ∈ ζ.source)
    (ρ : Place ℂ F → ℝ) (θ₁ θ₂ : Ω[F⁄ℂ]) :
    ∫ z in D,
        (((ρ ((chart p).symm z) : ℝ) : ℂ) *
          canonicalDensity p θ₁ θ₂ z)
      = ∫ w in ((ζ ∘ (chart p).symm) '' D),
          (((ρ (ζ.symm w) : ℝ) : ℂ) *
            chartDensity ζ θ₁ θ₂ w) := by
  classical
  let τ := ζ ∘ (chart p).symm
  have hDana : ∀ z ∈ D, AnalyticAt ℂ τ z := by
    intro z hz
    let Q := (chart p).symm z
    have hQp : Q ∈ (chart p).source := (chart p).map_target (hDsub hz)
    have hQζ : Q ∈ ζ.source := hDsrc z hz
    have h := CellPeriods.analyticAt_transition (chart p) ζ hQp
      (analyticAt_chart_at p Q hQp) (deriv_chart_at_ne_zero p Q hQp) (hζ Q hQζ).1
    have hzQ : (chart p) Q = z := (chart p).right_inv (hDsub hz)
    simpa [τ, Q, hzQ] using h
  have hpt : Set.EqOn
      (fun z : ℂ => (((ρ ((chart p).symm z) : ℝ) : ℂ) *
          canonicalDensity p θ₁ θ₂ z))
      (fun z : ℂ => |(fderiv ℝ τ z).det| • ((((ρ (ζ.symm (τ z)) : ℝ) : ℂ) *
          chartDensity ζ θ₁ θ₂ (τ z)))) D := by
    intro z hz
    let Q := (chart p).symm z
    have hQp : Q ∈ (chart p).source := (chart p).map_target (hDsub hz)
    have hQζ : Q ∈ ζ.source := hDsrc z hz
    have hzQ : (chart p) Q = z := (chart p).right_inv (hDsub hz)
    have hden := density_transition_analytic (chart p) ζ hQp hQζ
      (analyticAt_chart_at p Q hQp) (deriv_chart_at_ne_zero p Q hQp)
      (hζ Q hQζ).1 (hζ Q hQζ).2 θ₁ θ₂
    have hden' : coeffIn (chart p) θ₁ z * conj (coeffIn (chart p) θ₂ z) =
        (((|(fderiv ℝ τ z).det| : ℝ) : ℂ) *
          (coeffIn ζ θ₁ (ζ Q) * conj (coeffIn ζ θ₂ (ζ Q)))) := by
      simpa [τ, Q, hzQ] using hden
    have hτQ : τ z = ζ Q := by simp [τ, Q]
    have hsymm : ζ.symm (τ z) = Q := by
      rw [hτQ]
      exact ζ.left_inv hQζ
    simp only [Complex.real_smul]
    rw [hsymm]
    change ((ρ Q : ℝ) : ℂ) * (coeffIn (chart p) θ₁ z * conj (coeffIn (chart p) θ₂ z)) =
      (((|(fderiv ℝ τ z).det| : ℝ) : ℂ) *
        (((ρ Q : ℝ) : ℂ) *
          (coeffIn ζ θ₁ (τ z) * conj (coeffIn ζ θ₂ (τ z)))))
    rw [hden', hτQ]
    ring
  calc
    ∫ z in D, (((ρ ((chart p).symm z) : ℝ) : ℂ) *
          canonicalDensity p θ₁ θ₂ z)
        = ∫ z in D, |(fderiv ℝ τ z).det| • ((((ρ (ζ.symm (τ z)) : ℝ) : ℂ) *
            chartDensity ζ θ₁ θ₂ (τ z))) := by
          refine setIntegral_congr_fun hDmeas ?_
          intro z hz
          exact hpt hz
    _ = ∫ w in ((ζ ∘ (chart p).symm) '' D),
          (((ρ (ζ.symm w) : ℝ) : ℂ) *
            chartDensity ζ θ₁ θ₂ w) :=
          (integral_image_chartTransition_measurable (chart p) ζ hDmeas hDsub hDsrc
            hDana (fun w => (((ρ (ζ.symm w) : ℝ) : ℂ) *
              chartDensity ζ θ₁ θ₂ w))).symm

include hfg hF in
/-- **Sheet-chart replacement.**  Summing the chart integrals of a chart cover over a set
`S` contained in the source of an analytic chart `ζ` gives the integral of the density in
the `ζ`-coordinate over `ζ '' S`. -/
private lemma sheet_piece_sum_eq_integral
    (𝒟 : ChartDiskCover (Place ℂ F)) (ρ : SmoothCoverPartition 𝒟)
    (θ₁ θ₂ : ↥(regularDifferentials ℂ F))
    (ζ : OpenPartialHomeomorph (Place ℂ F) ℂ)
    (hζ : ∀ Q ∈ ζ.source,
      AnalyticAt ℂ (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm) (extChartAt 𝓘(ℂ, ℂ) Q Q) ∧
      deriv (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm) (extChartAt 𝓘(ℂ, ℂ) Q Q) ≠ 0)
    (S : Set (Place ℂ F)) (hSsub : S ⊆ ζ.source)
    (hWmeas : MeasurableSet (ζ '' S))
    (hmeas : ∀ i : Fin 𝒟.n,
      MeasurableSet {z : ℂ | z ∈ chartTarget 𝒟 i ∧
        (chart (𝒟.center i)).symm z ∈ S}) :
    ((∑ i : Fin 𝒟.n,
        ∫ z in {z : ℂ | z ∈ chartTarget 𝒟 i ∧
            (chart (𝒟.center i)).symm z ∈ S},
          partitionRead ρ.rho (𝒟.center i) i z *
            canonicalDensity (𝒟.center i) (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) z)
      = ∫ w in ζ '' S, chartDensity ζ (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) w) ∧
    IntegrableOn (chartDensity ζ (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ])) (ζ '' S) volume := by
  classical
  let W : Set ℂ := ζ '' S
  have hInt : ∀ i : Fin 𝒟.n, IntegrableOn
      (fun z : ℂ => partitionRead ρ.rho (𝒟.center i) i z *
        canonicalDensity (𝒟.center i) (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) z)
      (chartTarget 𝒟 i) volume := by
    intro i
    have h := integrableOn_chartTarget_partition_mul_density (F := F) hfg hF 𝒟 i
      (ρ.rho i) (fun _ => (1 : ℝ)) (ρ.smooth i) contMDiff_const θ₁.2 θ₂.2
    have hEq : (fun z : ℂ => partitionChart (ρ.rho i) (𝒟.center i) z *
          partitionChart (fun _ => (1 : ℝ)) (𝒟.center i) z *
            (coeffIn (chart (𝒟.center i)) (θ₁ : Ω[F⁄ℂ]) z *
              conj (coeffIn (chart (𝒟.center i)) (θ₂ : Ω[F⁄ℂ]) z)))
        = (fun z : ℂ => partitionRead ρ.rho (𝒟.center i) i z *
            canonicalDensity (𝒟.center i) (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) z) := by
      funext z
      have h1 : partitionChart (fun _ : Place ℂ F => (1 : ℝ)) (𝒟.center i) z = 1 := by
        simp [partitionChart]
      rw [h1]
      simp only [partitionRead, canonicalDensity]
      ring
    rw [hEq] at h
    exact h
  let fi : Fin 𝒟.n → ℂ → ℂ := fun i w =>
    (((ρ.rho i (ζ.symm w) : ℝ) : ℂ) *
      chartDensity ζ (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) w)
  have hpiece : ∀ i : Fin 𝒟.n,
      ∫ z in {z : ℂ | z ∈ chartTarget 𝒟 i ∧
          (chart (𝒟.center i)).symm z ∈ S},
        partitionRead ρ.rho (𝒟.center i) i z *
          canonicalDensity (𝒟.center i) (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) z
        = ∫ w in ζ '' (S ∩ ((𝒟.innerDisk i : Opens (Place ℂ F)) :
            Set (Place ℂ F))),
          fi i w := by
    intro i
    let p := 𝒟.center i
    let τ := ζ ∘ (chart p).symm
    let D : Set ℂ := {z : ℂ | z ∈ chartTarget 𝒟 i ∧ (chart p).symm z ∈ S}
    let Wi : Set ℂ := ζ '' (S ∩ ((𝒟.innerDisk i : Opens (Place ℂ F)) :
      Set (Place ℂ F)))
    have hDmeas : MeasurableSet D := hmeas i
    have hDsub : D ⊆ (chart p).target := by
      intro z hz
      have h0 := chartTarget_subset_target (𝒟 := 𝒟) i hz.1
      simpa [p, chart_target_eq_extChartAt p] using h0
    have hDsrc : ∀ z ∈ D, (chart p).symm z ∈ ζ.source := fun z hz =>
      hSsub hz.2
    have hτD : τ '' D = Wi := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hzT : z ∈ (chart p).target := hDsub hz
        have hPinner : (chart p).symm z ∈ ((𝒟.innerDisk i : Opens (Place ℂ F)) :
            Set (Place ℂ F)) := by
          have h0 := extChartAt_symm_mem_innerDisk_of_mem_chartTarget (𝒟 := 𝒟) i hz.1
          simpa [p, chart_symm_apply_eq_extChartAt_symm] using h0
        refine ⟨(chart p).symm z, ⟨hz.2, hPinner⟩, ?_⟩
        simp [τ]
      · rintro ⟨P, ⟨hPS, hPinner⟩, rfl⟩
        have hPsrc : P ∈ (chart p).source := by
          have h0 := 𝒟.inner_subset_chart_source i hPinner
          simpa [p, chart_source_eq_extChartAt] using h0
        refine ⟨chart p P, ?_, ?_⟩
        · constructor
          · have hzT : chart p P ∈ chartTarget 𝒟 i := by
              have h := chartTarget_eq_chart_image_innerDisk (F := F) 𝒟 i
              rw [h]
              exact ⟨P, hPinner, rfl⟩
            exact hzT
          · rw [(chart p).left_inv hPsrc]
            exact hPS
        · simp [τ, (chart p).left_inv hPsrc]
    have hEq := integral_density_transition_sheet p ζ hζ hDmeas hDsub hDsrc
      (ρ.rho i) (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ])
    -- align the integrands
    have hEq' : (∫ z in D,
          partitionRead ρ.rho p i z *
            canonicalDensity p (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) z)
        = ∫ w in (τ '' D), fi i w := by
      have hleft : (fun z : ℂ => partitionRead ρ.rho p i z *
          canonicalDensity p (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) z)
          = (fun z : ℂ => (((ρ.rho i ((chart p).symm z) : ℝ) : ℂ) *
            canonicalDensity p (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) z)) := by
        funext z
        rw [partitionRead_eq_chart_symm]
      rw [hleft]
      simpa [fi, τ] using hEq
    rw [hEq', hτD]
  have hone : ∀ i : Fin 𝒟.n,
      ∫ w in ζ '' (S ∩ ((𝒟.innerDisk i : Opens (Place ℂ F)) :
          Set (Place ℂ F))),
        fi i w = ∫ w in W, fi i w := by
    intro i
    have hsub : ζ '' (S ∩ ((𝒟.innerDisk i : Opens (Place ℂ F)) :
        Set (Place ℂ F))) ⊆ W := by
      rintro w ⟨P, ⟨hPS, -⟩, rfl⟩
      exact ⟨P, hPS, rfl⟩
    have hzero : ∀ w ∈ W \ ζ '' (S ∩ ((𝒟.innerDisk i : Opens (Place ℂ F)) :
        Set (Place ℂ F))), fi i w = 0 := by
      intro w hw
      rcases hw.1 with ⟨P, hPS, rfl⟩
      have hPnot : P ∉ ((𝒟.innerDisk i : Opens (Place ℂ F)) :
          Set (Place ℂ F)) := by
        intro hPin
        exact hw.2 ⟨P, ⟨hPS, hPin⟩, rfl⟩
      have hPsrc : P ∈ ζ.source := hSsub hPS
      have hsymm : ζ.symm (ζ P) = P := ζ.left_inv hPsrc
      have hρzero : ρ.rho i P = 0 := by
        by_contra hne
        have hmem : P ∈ Function.support (ρ.rho i) := hne
        have htsup : P ∈ tsupport (ρ.rho i) := subset_tsupport (ρ.rho i) hmem
        exact hPnot (ρ.support i htsup)
      simp only [fi, hsymm, hρzero]
      simp
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hWmeas hsub hzero).symm
  have hint_W : ∀ i : Fin 𝒟.n, IntegrableOn (fi i) W volume := by
    intro i
    let p := 𝒟.center i
    let τ := ζ ∘ (chart p).symm
    let D : Set ℂ := {z : ℂ | z ∈ chartTarget 𝒟 i ∧ (chart p).symm z ∈ S}
    let Wi : Set ℂ := ζ '' (S ∩ ((𝒟.innerDisk i : Opens (Place ℂ F)) :
      Set (Place ℂ F)))
    have hDmeas : MeasurableSet D := hmeas i
    have hDsub : D ⊆ (chart p).target := by
      intro z hz
      have h0 := chartTarget_subset_target (𝒟 := 𝒟) i hz.1
      simpa [p, chart_target_eq_extChartAt p] using h0
    have hDsrc : ∀ z ∈ D, (chart p).symm z ∈ ζ.source := fun z hz =>
      hSsub hz.2
    have hDana : ∀ z ∈ D, AnalyticAt ℂ τ z := by
      intro z hz
      let Q := (chart p).symm z
      have hQp : Q ∈ (chart p).source := (chart p).map_target (hDsub hz)
      have hQζ : Q ∈ ζ.source := hDsrc z hz
      have h := CellPeriods.analyticAt_transition (chart p) ζ hQp
        (analyticAt_chart_at p Q hQp) (deriv_chart_at_ne_zero p Q hQp) (hζ Q hQζ).1
      have hzQ : (chart p) Q = z := (chart p).right_inv (hDsub hz)
      simpa [τ, Q, hzQ] using h
    have hinj : Set.InjOn τ D := by
      intro z₁ hz₁ z₂ hz₂ h
      have h₁ : ζ ((chart p).symm z₁) = ζ ((chart p).symm z₂) := h
      have h₂ : (chart p).symm z₁ = (chart p).symm z₂ :=
        ζ.injOn (hDsrc z₁ hz₁) (hDsrc z₂ hz₂) h₁
      calc z₁ = (chart p) ((chart p).symm z₁) := ((chart p).right_inv (hDsub hz₁)).symm
        _ = (chart p) ((chart p).symm z₂) := by rw [h₂]
        _ = z₂ := (chart p).right_inv (hDsub hz₂)
    have hτD : τ '' D = Wi := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hPinner : (chart p).symm z ∈ ((𝒟.innerDisk i : Opens (Place ℂ F)) :
            Set (Place ℂ F)) := by
          have h0 := extChartAt_symm_mem_innerDisk_of_mem_chartTarget (𝒟 := 𝒟) i hz.1
          simpa [p, chart_symm_apply_eq_extChartAt_symm] using h0
        exact ⟨(chart p).symm z, ⟨hz.2, hPinner⟩, rfl⟩
      · rintro ⟨P, ⟨hPS, hPinner⟩, rfl⟩
        have hPsrc : P ∈ (chart p).source := by
          have h0 := 𝒟.inner_subset_chart_source i hPinner
          simpa [p, chart_source_eq_extChartAt] using h0
        refine ⟨chart p P, ?_, ?_⟩
        · constructor
          · have h := chartTarget_eq_chart_image_innerDisk (F := F) 𝒟 i
            rw [h]
            exact ⟨P, hPinner, rfl⟩
          · rw [(chart p).left_inv hPsrc]
            exact hPS
        · simp [τ, (chart p).left_inv hPsrc]
    -- pointwise integrand identity
    have hpt : ∀ z ∈ D,
        |(fderiv ℝ τ z).det| • fi i (τ z) =
          partitionRead ρ.rho p i z *
            canonicalDensity p (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) z := by
      intro z hz
      let Q := (chart p).symm z
      have hQp : Q ∈ (chart p).source := (chart p).map_target (hDsub hz)
      have hQζ : Q ∈ ζ.source := hDsrc z hz
      have hzQ : (chart p) Q = z := (chart p).right_inv (hDsub hz)
      have hden := density_transition_analytic (chart p) ζ hQp hQζ
        (analyticAt_chart_at p Q hQp) (deriv_chart_at_ne_zero p Q hQp)
        (hζ Q hQζ).1 (hζ Q hQζ).2 (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ])
      have hden' : coeffIn (chart p) θ₁ z * conj (coeffIn (chart p) θ₂ z) =
          (((|(fderiv ℝ τ z).det| : ℝ) : ℂ) *
            (coeffIn ζ θ₁ (ζ Q) * conj (coeffIn ζ θ₂ (ζ Q)))) := by
        simpa [τ, Q, hzQ] using hden
      have hτQ : τ z = ζ Q := by simp [τ, Q]
      have hsymm : ζ.symm (τ z) = Q := by
        rw [hτQ]
        exact ζ.left_inv hQζ
      simp only [Complex.real_smul]
      simp only [fi]
      rw [hsymm]
      have hcast : ((ρ.rho i Q : ℝ) : ℂ) = partitionRead ρ.rho p i z := by
        rw [partitionRead_eq_chart_symm]
      rw [hcast, hτQ]
      change ((|(fderiv ℝ τ z).det| : ℝ) : ℂ) *
          (((ρ.rho i Q : ℝ) : ℂ) *
            (coeffIn ζ θ₁ (ζ Q) * conj (coeffIn ζ θ₂ (ζ Q))))
        = ((ρ.rho i Q : ℝ) : ℂ) *
            (coeffIn (chart p) θ₁ z * conj (coeffIn (chart p) θ₂ z))
      rw [hden']
      ring
    have hintD : IntegrableOn (fun z : ℂ => |(fderiv ℝ τ z).det| • fi i (τ z))
        D volume := by
      have h : IntegrableOn
          (fun z : ℂ => partitionRead ρ.rho p i z *
            canonicalDensity p (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) z) D volume :=
        (hInt i).mono_set (fun z hz => hz.1)
      refine h.congr_fun ?_ hDmeas
      intro z hz
      exact (hpt z hz).symm
    have hintWi : IntegrableOn (fi i) (τ '' D) volume := by
      refine (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
        (μ := volume) (f := τ) (f' := fun z => fderiv ℝ τ z) (s := D)
        hDmeas ?_ hinj (fi i)).mpr ?_
      · intro z hz
        exact ((hDana z hz).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
      · exact hintD
    rw [hτD] at hintWi
    have hzero : ∀ w ∈ W \ Wi, fi i w = 0 := by
      intro w hw
      rcases hw.1 with ⟨P, hPS, rfl⟩
      have hPnot : P ∉ ((𝒟.innerDisk i : Opens (Place ℂ F)) :
          Set (Place ℂ F)) := by
        intro hPin
        exact hw.2 ⟨P, ⟨hPS, hPin⟩, rfl⟩
      have hPsrc : P ∈ ζ.source := hSsub hPS
      have hsymm : ζ.symm (ζ P) = P := ζ.left_inv hPsrc
      have hρzero : ρ.rho i P = 0 := by
        by_contra hne
        have hmem : P ∈ Function.support (ρ.rho i) := hne
        have htsup : P ∈ tsupport (ρ.rho i) := subset_tsupport (ρ.rho i) hmem
        exact hPnot (ρ.support i htsup)
      simp only [fi, hsymm, hρzero]
      simp
    exact hintWi.of_forall_sdiff_eq_zero hWmeas hzero
  -- sum over charts and combine
  have hden_eq : ∀ w ∈ W, ∑ i : Fin 𝒟.n, fi i w =
      chartDensity ζ (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) w := by
    intro w hw
    rcases hw with ⟨P, hPS, rfl⟩
    have hPsrc : P ∈ ζ.source := hSsub hPS
    have hsymm : ζ.symm (ζ P) = P := ζ.left_inv hPsrc
    have hsum : (∑ i : Fin 𝒟.n, ((ρ.rho i P : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum]
      have h := ρ.sum_eq_one P
      simp [h]
    simp only [fi, hsymm]
    rw [← Finset.sum_mul]
    simp only [chartDensity]
    rw [hsum]
    ring
  have hintSum : IntegrableOn (fun w : ℂ => ∑ i : Fin 𝒟.n, fi i w) W volume := by
    have h := integrable_finsetSum (μ := volume.restrict W) (s := Finset.univ)
      (f := fun (i : Fin 𝒟.n) (w : ℂ) => fi i w) (fun i _ => hint_W i)
    simpa [IntegrableOn, Finset.sum_apply] using h
  have hintDens : IntegrableOn (chartDensity ζ (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ])) W volume :=
    hintSum.congr_fun hden_eq hWmeas
  refine ⟨?_, hintDens⟩
  calc
    (∑ i : Fin 𝒟.n,
        ∫ z in {z : ℂ | z ∈ chartTarget 𝒟 i ∧
            (chart (𝒟.center i)).symm z ∈ S},
          partitionRead ρ.rho (𝒟.center i) i z *
            canonicalDensity (𝒟.center i) (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) z)
        = ∑ i : Fin 𝒟.n, ∫ w in W, fi i w := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hpiece i, hone i]
    _ = ∫ w in W, ∑ i : Fin 𝒟.n, fi i w := by
          rw [integral_finsetSum]
          intro i _
          exact hint_W i
    _ = ∫ w in W, chartDensity ζ (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) w := by
          refine setIntegral_congr_fun hWmeas ?_
          intro w hw
          exact hden_eq w hw

/-! ### Countable local-sheet cover data for a finite map -/

section FiniteMapCoverData

/-- Local sheet data over a single open set `V` in the coordinate plane. -/
structure BallSheetData
    (Fe : Type) [Field Fe] [Algebra ℂ Fe] [IsCurveOver ℂ Fe] [Algebra.EssFiniteType ℂ Fe]
    [TopologicalSpace (Place ℂ Fe)] [ChartedSpace ℂ (Place ℂ Fe)] [T2Space (Place ℂ Fe)]
    (Fe' : Type) [Field Fe'] [Algebra ℂ Fe'] [IsCurveOver ℂ Fe']
    [Algebra.EssFiniteType ℂ Fe']
    [TopologicalSpace (Place ℂ Fe')] [ChartedSpace ℂ (Place ℂ Fe')]
    [T2Space (Place ℂ Fe')]
    (φ : Fe →ₐ[ℂ] Fe') (hφ : φ.toRingHom.IsIntegral)
    (x : Fe) (n m : ℕ) (V : Set ℂ) where
  Vopen : IsOpen V
  ζ : Fin n → OpenPartialHomeomorph (Place ℂ Fe) ℂ
  η : Fin m → OpenPartialHomeomorph (Place ℂ Fe') ℂ
  rel : Fin m → Fin n
  isSheetζ : ScaleData.IsSheetFam x V ζ
  isSheetη : ScaleData.IsSheetFam (φ x) V η
  matched : ∀ j W, W ∈ (η j).source →
    W.restrictAlong φ hφ ∈ (ζ (rel j)).source ∧
      (ζ (rel j)) (W.restrictAlong φ hφ) = (η j) W
  card_rel : ∀ i, Nat.card {j : Fin m // rel j = i} = finrankAlong ℂ φ
  ordζ : ∀ z, z ∈ V → ∀ P : Place ℂ Fe,
    x ∈ P.toValuationSubring → Place.evalAt P x = z →
      P.ord (x - algebraMap ℂ Fe z) = 1
  ordη : ∀ z, z ∈ V → ∀ W : Place ℂ Fe',
    φ x ∈ W.toValuationSubring → Place.evalAt W (φ x) = z →
      W.ord (φ x - algebraMap ℂ Fe' z) = 1

/-- A countable family of coordinate balls carrying matched sheets for both curves. -/
structure SheetCoverData
    (Fe : Type) [Field Fe] [Algebra ℂ Fe] [IsCurveOver ℂ Fe] [Algebra.EssFiniteType ℂ Fe]
    [TopologicalSpace (Place ℂ Fe)] [ChartedSpace ℂ (Place ℂ Fe)] [T2Space (Place ℂ Fe)]
    (Fe' : Type) [Field Fe'] [Algebra ℂ Fe'] [IsCurveOver ℂ Fe']
    [Algebra.EssFiniteType ℂ Fe']
    [TopologicalSpace (Place ℂ Fe')] [ChartedSpace ℂ (Place ℂ Fe')]
    [T2Space (Place ℂ Fe')]
    (φ : Fe →ₐ[ℂ] Fe') (hφ : φ.toRingHom.IsIntegral) where
  x : Fe
  hx : Transcendental ℂ x
  hfd : FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set Fe)) Fe
  B : Finset ℂ
  n : ℕ
  m : ℕ
  V : ℕ → Set ℂ
  data : ∀ q, BallSheetData Fe Fe' φ hφ x n m (V q)
  VnotB : ∀ q, ∀ b ∈ B, b ∉ V q
  Vcover : ∀ t : ℂ, t ∉ (B : Set ℂ) → ∃ q, t ∈ V q

variable {F' : Type} [Field F'] [Algebra ℂ F'] [IsCurveOver ℂ F']
  [Algebra.EssFiniteType ℂ F']
  [TopologicalSpace (Place ℂ F')] [ChartedSpace ℂ (Place ℂ F')]
  [T2Space (Place ℂ F')] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F')]

include hF in
/-- **Existence of countable local-sheet cover data.**  Apply the local sheet theorem on
a countable subcover of the good value set. -/
private lemma exists_sheetCoverData
    [CompactSpace (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    [CompactSpace (Place ℂ F')] [ConnectedSpace (Place ℂ F')]
    (hF' : ∀ f : F', f ≠ 0 → ∀ v : Place ℂ F',
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (φ : F →ₐ[ℂ] F') (hφ : φ.toRingHom.IsIntegral)
    (hfin : AlgebraicCurve.FiniteAlong ℂ φ) (hsep : AlgebraicCurve.SeparableAlong ℂ φ)
    {x : F} (hx : Transcendental ℂ x)
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F] :
    Nonempty (SheetCoverData (Fe := F) (Fe' := F') φ hφ) := by
  classical
  obtain ⟨B, n, m, hn, hm, -, -, hprop⟩ :=
    exists_local_sheet_trivialization (F := F) (F' := F') hF hF' φ hφ hfin hsep hx
  have hP : ∀ t : {t : ℂ // t ∉ (B : Set ℂ)},
      ∃ V : Set ℂ, (t : ℂ) ∈ V ∧ (∀ b ∈ B, b ∉ V) ∧
        Nonempty (BallSheetData (Fe := F) (Fe' := F') φ hφ x n m V) := by
    intro t
    have htB : t.1 ∉ B := fun hb => t.2 (Finset.mem_coe.mpr hb)
    obtain ⟨r, hr, hsub, ζ, η, rel, hζ, hη, hmatch, hcard, hordζ, hordη⟩ :=
      hprop t.1 htB
    refine ⟨Metric.ball t.1 r, Metric.mem_ball_self hr, ?_, ?_⟩
    · intro b hb hmem
      exact (hsub hmem) (Finset.mem_coe.mpr hb)
    · exact ⟨
        { Vopen := Metric.isOpen_ball
          ζ := ζ
          η := η
          rel := rel
          isSheetζ := hζ
          isSheetη := hη
          matched := hmatch
          card_rel := hcard
          ordζ := hordζ
          ordη := hordη }⟩
  let Vf : {t : ℂ // t ∉ (B : Set ℂ)} → Set ℂ := fun t => Classical.choose (hP t)
  have hVf : ∀ t, (t : ℂ) ∈ Vf t ∧ (∀ b ∈ B, b ∉ Vf t) ∧
      Nonempty (BallSheetData (Fe := F) (Fe' := F') φ hφ x n m (Vf t)) :=
    fun t => Classical.choose_spec (hP t)
  let Bd : ∀ t : {t : ℂ // t ∉ (B : Set ℂ)},
      BallSheetData (Fe := F) (Fe' := F') φ hφ x n m (Vf t) :=
    fun t => Classical.choice (hVf t).2.2
  have hcoverSet : (↑B : Set ℂ)ᶜ ⊆
      ⋃ t : {t : ℂ // t ∉ (B : Set ℂ)}, Vf t := by
    intro t ht
    exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, (hVf ⟨t, ht⟩).1⟩
  have hUopen : ∀ t : {t : ℂ // t ∉ (B : Set ℂ)}, IsOpen (Vf t) :=
    fun t => (Bd t).Vopen
  have hLin : IsLindelof ((↑B : Set ℂ)ᶜ) := by
    haveI : HereditarilyLindelofSpace ℂ := inferInstance
    exact HereditarilyLindelofSpace.isLindelof _
  haveI : Nonempty {t : ℂ // t ∉ (B : Set ℂ)} := by
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset B
    exact ⟨⟨t, fun h => ht (Finset.mem_coe.mp h)⟩⟩
  obtain ⟨f, hf⟩ := IsLindelof.indexed_countable_subcover
    (s := (↑B : Set ℂ)ᶜ) (U := fun t : {t : ℂ // t ∉ (B : Set ℂ)} => Vf t)
    hLin hUopen hcoverSet
  refine ⟨{
    x := x
    hx := hx
    hfd := inferInstance
    B := B
    n := n
    m := m
    V := fun q => Vf (f q)
    data := fun q => Bd (f q)
    VnotB := fun q b hb => (hVf (f q)).2.1 b hb
    Vcover := fun t ht => by
      have hmem := hf ht
      rw [Set.mem_iUnion] at hmem
      obtain ⟨q, hq⟩ := hmem
      exact ⟨q, hq⟩ }⟩

/-- The union of the base sheet sources over the `q`-th good ball. -/
private noncomputable def sheetCoverBaseU
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) (q : ℕ) :
    Set (Place ℂ F) :=
  ⋃ i : Fin cover.n, ((cover.data q).ζ i).source

/-- The union of the upper sheet sources over the `q`-th good ball. -/
private noncomputable def sheetCoverUpperU
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) (q : ℕ) :
    Set (Place ℂ F') :=
  ⋃ j : Fin cover.m, ((cover.data q).η j).source

/-- The `q`-th base piece: `U q` with all earlier `U k` removed. -/
private noncomputable def sheetCoverBaseE
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) (q : ℕ) :
    Set (Place ℂ F) :=
  sheetCoverBaseU cover q \ ⋃ k ∈ Finset.range q, sheetCoverBaseU cover k

/-- The `(q,i)`-th base sheet piece. -/
private noncomputable def sheetCoverBasePiece
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) (q : ℕ) (i : Fin cover.n) :
    Set (Place ℂ F) :=
  sheetCoverBaseE cover q ∩ ((cover.data q).ζ i).source

/-- The image of the `(q,i)`-th base sheet piece under its sheet coordinate. -/
private noncomputable def sheetCoverBaseImage
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) (q : ℕ) (i : Fin cover.n) :
    Set ℂ :=
  ((cover.data q).ζ i) '' sheetCoverBasePiece cover q i

/-- The `(q,j)`-th upper sheet piece: the part of the `j`-th upper sheet lying over the
`q`-th base piece. -/
private noncomputable def sheetCoverUpperPiece
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) (q : ℕ) (j : Fin cover.m) :
    Set (Place ℂ F') :=
  ((cover.data q).η j).source ∩
    {W : Place ℂ F' | W.restrictAlong φ hφ ∈ sheetCoverBaseE cover q}

/-- The bad base set: the complement of the union of all good balls. -/
private noncomputable def sheetCoverBad
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) :
    Set (Place ℂ F) :=
  (⋃ q, sheetCoverBaseU cover q)ᶜ

/-- The bad upper set: the complement of the union of all good upper balls. -/
private noncomputable def sheetCoverUpperBad
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) :
    Set (Place ℂ F') :=
  (⋃ q, sheetCoverUpperU cover q)ᶜ

private lemma transcendental_map {x : F} (hx : Transcendental ℂ x)
    (φ : F →ₐ[ℂ] F') : Transcendental ℂ (φ x) := by
  rintro ⟨p, hp0, hp⟩
  refine hx ⟨p, hp0, ?_⟩
  rw [Polynomial.aeval_algHom_apply] at hp
  exact (map_eq_zero_iff φ (RingHom.injective (φ : F →+* F'))).mp hp

private lemma mem_sheetCoverBaseU_iff
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) (q : ℕ) (P : Place ℂ F) :
    P ∈ sheetCoverBaseU cover q ↔
      cover.x ∈ P.toValuationSubring ∧
        Place.evalAt P cover.x ∈ cover.V q := by
  obtain ⟨hζtarg, hζsrc, -, hζcov⟩ := (cover.data q).isSheetζ
  constructor
  · intro hP
    rw [sheetCoverBaseU] at hP
    rw [Set.mem_iUnion] at hP
    obtain ⟨i, hi⟩ := hP
    refine ⟨(hζsrc i P hi).1, ?_⟩
    rw [← (hζsrc i P hi).2]
    have hmem : ((cover.data q).ζ i) P ∈ ((cover.data q).ζ i).target :=
      ((cover.data q).ζ i).map_source hi
    simpa [hζtarg i] using hmem
  · rintro ⟨hxP, hval⟩
    rw [sheetCoverBaseU, Set.mem_iUnion]
    exact hζcov P hxP hval

private lemma mem_sheetCoverUpperU_iff
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) (q : ℕ) (W : Place ℂ F') :
    W ∈ sheetCoverUpperU cover q ↔
      φ cover.x ∈ W.toValuationSubring ∧
        Place.evalAt W (φ cover.x) ∈ cover.V q := by
  obtain ⟨hηtarg, hηsrc, -, hηcov⟩ := (cover.data q).isSheetη
  constructor
  · intro hW
    rw [sheetCoverUpperU] at hW
    rw [Set.mem_iUnion] at hW
    obtain ⟨j, hj⟩ := hW
    refine ⟨(hηsrc j W hj).1, ?_⟩
    rw [← (hηsrc j W hj).2]
    have hmem : ((cover.data q).η j) W ∈ ((cover.data q).η j).target :=
      ((cover.data q).η j).map_source hj
    simpa [hηtarg j] using hmem
  · rintro ⟨hWx, hval⟩
    rw [sheetCoverUpperU, Set.mem_iUnion]
    exact hηcov W hWx hval

private lemma isOpen_sheetCoverBaseU
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) (q : ℕ) :
    IsOpen (sheetCoverBaseU cover q) := by
  rw [sheetCoverBaseU]
  exact isOpen_iUnion fun i => ((cover.data q).ζ i).open_source

private lemma isOpen_sheetCoverUpperU
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) (q : ℕ) :
    IsOpen (sheetCoverUpperU cover q) := by
  rw [sheetCoverUpperU]
  exact isOpen_iUnion fun j => ((cover.data q).η j).open_source

private lemma sheetCoverBaseGood_iff
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) (P : Place ℂ F) :
    P ∈ (⋃ q, sheetCoverBaseU cover q) ↔
      cover.x ∈ P.toValuationSubring ∧
        Place.evalAt P cover.x ∉ (cover.B : Set ℂ) := by
  constructor
  · intro hP
    rw [Set.mem_iUnion] at hP
    obtain ⟨q, hq⟩ := hP
    obtain ⟨hxP, hval⟩ := (mem_sheetCoverBaseU_iff cover q P).mp hq
    refine ⟨hxP, ?_⟩
    intro hB
    exact cover.VnotB q (Place.evalAt P cover.x) (Finset.mem_coe.mp hB) hval
  · rintro ⟨hxP, hval⟩
    obtain ⟨q, hq⟩ := cover.Vcover (Place.evalAt P cover.x) hval
    exact Set.mem_iUnion.mpr ⟨q, (mem_sheetCoverBaseU_iff cover q P).mpr ⟨hxP, hq⟩⟩

private lemma sheetCoverUpperGood_iff
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) (W : Place ℂ F') :
    W ∈ (⋃ q, sheetCoverUpperU cover q) ↔
      φ cover.x ∈ W.toValuationSubring ∧
        Place.evalAt W (φ cover.x) ∉ (cover.B : Set ℂ) := by
  constructor
  · intro hW
    rw [Set.mem_iUnion] at hW
    obtain ⟨q, hq⟩ := hW
    obtain ⟨hxW, hval⟩ := (mem_sheetCoverUpperU_iff cover q W).mp hq
    refine ⟨hxW, ?_⟩
    intro hB
    exact cover.VnotB q (Place.evalAt W (φ cover.x)) (Finset.mem_coe.mp hB) hval
  · rintro ⟨hxW, hval⟩
    obtain ⟨q, hq⟩ := cover.Vcover (Place.evalAt W (φ cover.x)) hval
    exact Set.mem_iUnion.mpr ⟨q, (mem_sheetCoverUpperU_iff cover q W).mpr ⟨hxW, hq⟩⟩

private lemma sheetCoverBad_finite
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) :
    (sheetCoverBad cover).Finite := by
  classical
  let S1 : Set (Place ℂ F) := {P | cover.x ∉ P.toValuationSubring}
  let S2 : Set (Place ℂ F) :=
    ⋃ b ∈ (cover.B : Set ℂ),
      {P : Place ℂ F | cover.x ∈ P.toValuationSubring ∧
        Place.evalAt P cover.x = b}
  have hbad_eq : sheetCoverBad cover = S1 ∪ S2 := by
    ext P
    rw [sheetCoverBad, Set.mem_compl_iff, sheetCoverBaseGood_iff]
    simp only [S1, S2, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro h
      by_cases hxP : cover.x ∈ P.toValuationSubring
      · right
        refine ⟨Place.evalAt P cover.x, ?_, hxP, rfl⟩
        by_contra hnot
        exact h ⟨hxP, hnot⟩
      · exact Or.inl hxP
    · rintro (hnot | ⟨b, hb, hxP, hval⟩)
      · exact fun h => hnot h.1
      · rintro ⟨-, hvalmem⟩
        exact hvalmem (by rw [hval]; exact Finset.mem_coe.mpr hb)
  rw [hbad_eq]
  have hx0 : cover.x ≠ 0 := by
    intro h0
    exact cover.hx (h0 ▸ isAlgebraic_zero)
  have h1 : S1.Finite := by
    have hfin := AlgebraicCurve.Place.ConnectedOfCharted.finite_setOf_ord_ne_zero
      (K := ℂ) (F := F) hx0
    refine hfin.subset ?_
    intro P hP
    exact (Place.ord_neg_of_not_mem P hP).ne
  have h2b : ∀ b : ℂ, ({P : Place ℂ F | cover.x ∈ P.toValuationSubring ∧
      Place.evalAt P cover.x = b}).Finite := by
    intro b
    have hxb : cover.x - algebraMap ℂ F b ≠ 0 := by
      intro h0
      exact cover.hx (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap b)
    have hfin := AlgebraicCurve.Place.ConnectedOfCharted.finite_setOf_ord_ne_zero
      (K := ℂ) (F := F) hxb
    refine hfin.subset ?_
    intro P hP
    obtain ⟨hxP, hval⟩ := hP
    have hmem : cover.x - algebraMap ℂ F b ∈ P.toValuationSubring :=
      sub_mem hxP (P.algebraMap_mem' b)
    have hzero : Place.evalAt P (cover.x - algebraMap ℂ F b) = 0 := by
      rw [Place.evalAt_sub_algebraMap P (Place.isRational_of_isCurveOver P) hxP b, hval,
        sub_self]
    exact (Place.ord_pos_of_evalAt_eq_zero P (Place.isRational_of_isCurveOver P) hxb hmem
      hzero).ne'
  have h2 : S2.Finite := by
    exact cover.B.finite_toSet.biUnion (fun b _ => h2b b)
  exact h1.union h2

private lemma sheetCoverUpperBad_finite
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) :
    (sheetCoverUpperBad cover).Finite := by
  classical
  let S1 : Set (Place ℂ F') := {W | φ cover.x ∉ W.toValuationSubring}
  let S2 : Set (Place ℂ F') :=
    ⋃ b ∈ (cover.B : Set ℂ),
      {W : Place ℂ F' | φ cover.x ∈ W.toValuationSubring ∧
        Place.evalAt W (φ cover.x) = b}
  have hbad_eq : sheetCoverUpperBad cover = S1 ∪ S2 := by
    ext W
    rw [sheetCoverUpperBad, Set.mem_compl_iff, sheetCoverUpperGood_iff]
    simp only [S1, S2, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro h
      by_cases hxW : φ cover.x ∈ W.toValuationSubring
      · right
        refine ⟨Place.evalAt W (φ cover.x), ?_, hxW, rfl⟩
        by_contra hnot
        exact h ⟨hxW, hnot⟩
      · exact Or.inl hxW
    · rintro (hnot | ⟨b, hb, hxW, hval⟩)
      · exact fun h => hnot h.1
      · rintro ⟨-, hvalmem⟩
        exact hvalmem (by rw [hval]; exact Finset.mem_coe.mpr hb)
  rw [hbad_eq]
  have htr : Transcendental ℂ (φ cover.x) := transcendental_map cover.hx φ
  have hx0 : φ cover.x ≠ 0 := by
    intro h0
    exact htr (h0 ▸ isAlgebraic_zero)
  have h1 : S1.Finite := by
    have hfin := AlgebraicCurve.Place.ConnectedOfCharted.finite_setOf_ord_ne_zero
      (K := ℂ) (F := F') hx0
    refine hfin.subset ?_
    intro W hW
    exact (Place.ord_neg_of_not_mem W hW).ne
  have h2b : ∀ b : ℂ, ({W : Place ℂ F' | φ cover.x ∈ W.toValuationSubring ∧
      Place.evalAt W (φ cover.x) = b}).Finite := by
    intro b
    have hxb : φ cover.x - algebraMap ℂ F' b ≠ 0 := by
      intro h0
      exact htr (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap b)
    have hfin := AlgebraicCurve.Place.ConnectedOfCharted.finite_setOf_ord_ne_zero
      (K := ℂ) (F := F') hxb
    refine hfin.subset ?_
    intro W hW
    obtain ⟨hxW, hval⟩ := hW
    have hmem : φ cover.x - algebraMap ℂ F' b ∈ W.toValuationSubring :=
      sub_mem hxW (W.algebraMap_mem' b)
    have hzero : Place.evalAt W (φ cover.x - algebraMap ℂ F' b) = 0 := by
      rw [Place.evalAt_sub_algebraMap W (Place.isRational_of_isCurveOver W) hxW b, hval,
        sub_self]
    exact (Place.ord_pos_of_evalAt_eq_zero W (Place.isRational_of_isCurveOver W) hxb hmem
      hzero).ne'
  have h2 : S2.Finite := by
    exact cover.B.finite_toSet.biUnion (fun b _ => h2b b)
  exact h1.union h2


private lemma sheetCoverBaseE_disjoint
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) {q q' : ℕ} (hne : q ≠ q') :
    Disjoint (sheetCoverBaseE cover q) (sheetCoverBaseE cover q') := by
  rw [Set.disjoint_left]
  intro P hq hq'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : P ∈ ⋃ k ∈ Finset.range q', sheetCoverBaseU cover k := by
      simp only [Set.mem_iUnion, Finset.mem_range]
      exact ⟨q, hlt, hq.1⟩
    exact hq'.2 hmem
  · have hmem : P ∈ ⋃ k ∈ Finset.range q, sheetCoverBaseU cover k := by
      simp only [Set.mem_iUnion, Finset.mem_range]
      exact ⟨q', hgt, hq'.1⟩
    exact hq.2 hmem

private lemma exists_mem_sheetCoverBaseE
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) {P : Place ℂ F}
    (hP : P ∈ ⋃ q, sheetCoverBaseU cover q) :
    ∃ q, P ∈ sheetCoverBaseE cover q := by
  classical
  have hex : ∃ q, P ∈ sheetCoverBaseU cover q := by
    rw [Set.mem_iUnion] at hP
    exact hP
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro hmem
  simp only [Set.mem_iUnion, Finset.mem_range] at hmem
  obtain ⟨k, hk, hkU⟩ := hmem
  exact Nat.find_min hex hk hkU

private lemma sheetCoverBasePiece_disjoint
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) :
    Pairwise fun p p' : (Σ _ : ℕ, Fin cover.n) =>
      Disjoint (sheetCoverBasePiece cover p.1 p.2)
        (sheetCoverBasePiece cover p'.1 p'.2) := by
  rintro ⟨q, i⟩ ⟨q', i'⟩ hne
  rw [Set.disjoint_left]
  intro P hP hP'
  by_cases hq : q = q'
  · subst hq
    have hi : i ≠ i' := by
      intro hii
      exact hne (by simp [hii])
    obtain ⟨-, -, hdisj, -⟩ := (cover.data q).isSheetζ
    exact Set.disjoint_left.mp (hdisj hi) hP.2 hP'.2
  · exact Set.disjoint_left.mp (sheetCoverBaseE_disjoint cover hq) hP.1 hP'.1

private lemma sheetCoverBasePiece_cover
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) :
    (⋃ p : (Σ _ : ℕ, Fin cover.n),
        sheetCoverBasePiece cover p.1 p.2) = (sheetCoverBad cover)ᶜ := by
  rw [sheetCoverBad, compl_compl]
  ext P
  constructor
  · intro hP
    rw [Set.mem_iUnion] at hP
    obtain ⟨⟨q, i⟩, hP⟩ := hP
    exact Set.mem_iUnion.mpr ⟨q, hP.1.1⟩
  · intro hP
    obtain ⟨q, hEq⟩ := exists_mem_sheetCoverBaseE cover hP
    have hqU : P ∈ sheetCoverBaseU cover q := hEq.1
    obtain ⟨hxP, hval⟩ := (mem_sheetCoverBaseU_iff cover q P).mp hqU
    obtain ⟨-, hζsrc, -, hζcov⟩ := (cover.data q).isSheetζ
    obtain ⟨i, hi⟩ := hζcov P hxP hval
    exact Set.mem_iUnion.mpr ⟨⟨q, i⟩, hEq, hi⟩

private lemma sheetCoverUpperPiece_disjoint
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) :
    Pairwise fun p p' : (Σ _ : ℕ, Fin cover.m) =>
      Disjoint (sheetCoverUpperPiece cover p.1 p.2)
        (sheetCoverUpperPiece cover p'.1 p'.2) := by
  rintro ⟨q, j⟩ ⟨q', j'⟩ hne
  rw [Set.disjoint_left]
  intro W hW hW'
  by_cases hq : q = q'
  · subst hq
    have hj : j ≠ j' := by
      intro hjj
      exact hne (by simp [hjj])
    obtain ⟨-, -, hdisj, -⟩ := (cover.data q).isSheetη
    exact Set.disjoint_left.mp (hdisj hj) hW.1 hW'.1
  · exact Set.disjoint_left.mp (sheetCoverBaseE_disjoint cover hq)
      hW.2 hW'.2

private lemma sheetCoverUpperPiece_cover
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) :
    (⋃ p : (Σ _ : ℕ, Fin cover.m),
        sheetCoverUpperPiece cover p.1 p.2) = (sheetCoverUpperBad cover)ᶜ := by
  rw [sheetCoverUpperBad, compl_compl]
  ext W
  constructor
  · intro hW
    rw [Set.mem_iUnion] at hW
    obtain ⟨⟨q, j⟩, hW⟩ := hW
    have hWmem : W ∈ ⋃ q, sheetCoverUpperU cover q := by
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      rw [sheetCoverUpperU, Set.mem_iUnion]
      exact ⟨j, hW.1⟩
    exact hWmem
  · intro hW
    have hgood := (sheetCoverUpperGood_iff cover W).mp hW
    obtain ⟨hWx, hWval⟩ := hgood
    let P : Place ℂ F := W.restrictAlong φ hφ
    have hPx : cover.x ∈ P.toValuationSubring := by
      rw [show cover.x ∈ (W.restrictAlong φ hφ).toValuationSubring ↔
        φ cover.x ∈ W.toValuationSubring from Place.mem_restrictAlong_iff φ hφ W cover.x]
      exact hWx
    have hPval : Place.evalAt P cover.x = Place.evalAt W (φ cover.x) := by
      have h := ContinuousRestrictProof.evalAt_restrictAlong φ hφ W
        (Place.isRational_of_isCurveOver W)
        (Place.isRational_of_isCurveOver (W.restrictAlong φ hφ)) cover.x
      exact h
    have hPgood : P ∈ ⋃ q, sheetCoverBaseU cover q := by
      exact (sheetCoverBaseGood_iff cover P).mpr ⟨hPx, by rw [hPval]; exact hWval⟩
    obtain ⟨q, hEq⟩ := exists_mem_sheetCoverBaseE cover hPgood
    have hqU : P ∈ sheetCoverBaseU cover q := hEq.1
    obtain ⟨-, hvalV⟩ := (mem_sheetCoverBaseU_iff cover q P).mp hqU
    have hWq : W ∈ sheetCoverUpperU cover q := by
      exact (mem_sheetCoverUpperU_iff cover q W).mpr ⟨hWx, by rw [← hPval]; exact hvalV⟩
    obtain ⟨-, hηsrc, -, hηcov⟩ := (cover.data q).isSheetη
    obtain ⟨j, hj⟩ := hηcov W hWx (by
      rw [← hPval]
      exact hvalV)
    exact Set.mem_iUnion.mpr ⟨⟨q, j⟩, hj, by
      show W.restrictAlong φ hφ ∈ sheetCoverBaseE cover q
      exact hEq⟩

private lemma sheetCoverUpperPiece_image_eq
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) (q : ℕ) (j : Fin cover.m) :
    ((cover.data q).η j) '' (sheetCoverUpperPiece cover q j) =
      sheetCoverBaseImage cover q ((cover.data q).rel j) := by
  classical
  let l := (cover.data q).rel j
  obtain ⟨hζtarg, hζsrc, hζdisj, hζcov⟩ := (cover.data q).isSheetζ
  obtain ⟨hηtarg, hηsrc, hηdisj, hηcov⟩ := (cover.data q).isSheetη
  ext w
  constructor
  · rintro ⟨W, hW, rfl⟩
    have hWsrc : W ∈ ((cover.data q).η j).source := hW.1
    have hWrest : W.restrictAlong φ hφ ∈ sheetCoverBaseE cover q := hW.2
    have hm := (cover.data q).matched j W hWsrc
    have hmem : W.restrictAlong φ hφ ∈ sheetCoverBasePiece cover q l :=
      ⟨hWrest, hm.1⟩
    exact ⟨W.restrictAlong φ hφ, hmem, hm.2⟩
  · rintro ⟨P, ⟨hPE, hPsrc⟩, rfl⟩
    have hPsrcζ : P ∈ ((cover.data q).ζ l).source := hPsrc
    have hPval : Place.evalAt P cover.x = ((cover.data q).ζ l) P := (hζsrc l P hPsrcζ).2.symm
    have hwV : ((cover.data q).ζ l) P ∈ cover.V q := by
      have hmem := ((cover.data q).ζ l).map_source hPsrcζ
      simpa [hζtarg l] using hmem
    have hwT : ((cover.data q).ζ l) P ∈ ((cover.data q).η j).target := by
      rw [hηtarg j]
      exact hwV
    let W : Place ℂ F' := ((cover.data q).η j).symm (((cover.data q).ζ l) P)
    have hWsrc : W ∈ ((cover.data q).η j).source :=
      ((cover.data q).η j).map_target hwT
    have hηW : ((cover.data q).η j) W = ((cover.data q).ζ l) P :=
      ((cover.data q).η j).right_inv hwT
    have hm := (cover.data q).matched j W hWsrc
    have hrel : (cover.data q).rel j = l := rfl
    have hrestsrc : W.restrictAlong φ hφ ∈ ((cover.data q).ζ l).source := by
      simpa [l] using hm.1
    have hcoord : ((cover.data q).ζ l) (W.restrictAlong φ hφ) = ((cover.data q).ζ l) P := by
      simpa [l] using hm.2.trans hηW
    have hPrest : W.restrictAlong φ hφ = P := by
      apply ((cover.data q).ζ l).injOn hrestsrc hPsrcζ
      exact hcoord
    refine ⟨W, ?_, hηW⟩
    refine ⟨hWsrc, ?_⟩
    show W.restrictAlong φ hφ ∈ sheetCoverBaseE cover q
    rw [hPrest]
    exact hPE

private lemma measurableSet_chartTarget_preimage_open'
    (𝒟 : ChartDiskCover (Place ℂ F)) (k : Fin 𝒟.n)
    {U : Set (Place ℂ F)} (hU : IsOpen U) :
    MeasurableSet {z : ℂ | z ∈ chartTarget 𝒟 k ∧
      (chart (𝒟.center k)).symm z ∈ U} := by
  let p := 𝒟.center k
  have h := measurableSet_chartTarget_preimage_open p hU
  have hset : {z : ℂ | z ∈ chartTarget 𝒟 k ∧ (chart p).symm z ∈ U}
      = chartTarget 𝒟 k ∩
          {z : ℂ | z ∈ (chart p).target ∧ (chart p).symm z ∈ U} := by
    ext z
    constructor
    · rintro ⟨hzT, hzU⟩
      refine ⟨hzT, ?_, hzU⟩
      have h0 := chartTarget_subset_target (𝒟 := 𝒟) k hzT
      simpa [p, chart_target_eq_extChartAt p] using h0
    · rintro ⟨hzT, -, hzU⟩
      exact ⟨hzT, hzU⟩
  rw [hset]
  exact (isOpen_chartTarget 𝒟 k).measurableSet.inter h

private lemma measurableSet_chartTarget_preimage_basePiece
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ)
    (𝒟 : ChartDiskCover (Place ℂ F)) (k : Fin 𝒟.n) (q : ℕ) (i : Fin cover.n) :
    MeasurableSet {z : ℂ | z ∈ chartTarget 𝒟 k ∧
      (chart (𝒟.center k)).symm z ∈ sheetCoverBasePiece cover q i} := by
  have hE : MeasurableSet {z : ℂ | z ∈ chartTarget 𝒟 k ∧
      (chart (𝒟.center k)).symm z ∈ sheetCoverBaseE cover q} :=
    measurableSet_chartTarget_preimage_open_diff 𝒟 k
      (fun m => sheetCoverBaseU cover m) (isOpen_sheetCoverBaseU cover) q
  have hsrc : MeasurableSet {z : ℂ | z ∈ chartTarget 𝒟 k ∧
      (chart (𝒟.center k)).symm z ∈ ((cover.data q).ζ i).source} :=
    measurableSet_chartTarget_preimage_open' 𝒟 k
      ((cover.data q).ζ i).open_source
  have hset : {z : ℂ | z ∈ chartTarget 𝒟 k ∧
      (chart (𝒟.center k)).symm z ∈ sheetCoverBasePiece cover q i}
      = {z : ℂ | z ∈ chartTarget 𝒟 k ∧
          (chart (𝒟.center k)).symm z ∈ sheetCoverBaseE cover q} ∩
        {z : ℂ | z ∈ chartTarget 𝒟 k ∧
          (chart (𝒟.center k)).symm z ∈ ((cover.data q).ζ i).source} := by
    ext z
    simp only [sheetCoverBasePiece, Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  rw [hset]
  exact hE.inter hsrc

include hF in
private lemma measurableSet_chartTarget_preimage_upperPiece
    [CompactSpace (Place ℂ F)]
    (hF' : ∀ f : F', f ≠ 0 → ∀ v : Place ℂ F',
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ)
    (ℰ : ChartDiskCover (Place ℂ F')) (k : Fin ℰ.n) (q : ℕ) (j : Fin cover.m) :
    MeasurableSet {z : ℂ | z ∈ chartTarget ℰ k ∧
      (chart (ℰ.center k)).symm z ∈ sheetCoverUpperPiece cover q j} := by
  let ρfun : Place ℂ F' → Place ℂ F := fun W => W.restrictAlong φ hφ
  have hcont : Continuous ρfun :=
    Place.continuous_restrictAlong F F' hF hF' φ hφ
  let U' : ℕ → Set (Place ℂ F') := fun m => ρfun ⁻¹' sheetCoverBaseU cover m
  have hU'open : ∀ m, IsOpen (U' m) := fun m =>
    hcont.isOpen_preimage _ (isOpen_sheetCoverBaseU cover m)
  have hE : MeasurableSet {z : ℂ | z ∈ chartTarget ℰ k ∧
      (chart (ℰ.center k)).symm z ∈ ρfun ⁻¹' sheetCoverBaseE cover q} := by
    have h := measurableSet_chartTarget_preimage_open_diff ℰ k U' hU'open q
    have hset : {z : ℂ | z ∈ chartTarget ℰ k ∧
        (chart (ℰ.center k)).symm z ∈ U' q \ ⋃ m ∈ Finset.range q, U' m}
        = {z : ℂ | z ∈ chartTarget ℰ k ∧
          (chart (ℰ.center k)).symm z ∈ ρfun ⁻¹' sheetCoverBaseE cover q} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range,
        U', Set.mem_preimage, sheetCoverBaseE]
    rw [← hset]
    exact h
  have hsrc : MeasurableSet {z : ℂ | z ∈ chartTarget ℰ k ∧
      (chart (ℰ.center k)).symm z ∈ ((cover.data q).η j).source} :=
    measurableSet_chartTarget_preimage_open' ℰ k
      ((cover.data q).η j).open_source
  have hset : {z : ℂ | z ∈ chartTarget ℰ k ∧
      (chart (ℰ.center k)).symm z ∈ sheetCoverUpperPiece cover q j}
      = {z : ℂ | z ∈ chartTarget ℰ k ∧
          (chart (ℰ.center k)).symm z ∈ ρfun ⁻¹' sheetCoverBaseE cover q} ∩
        {z : ℂ | z ∈ chartTarget ℰ k ∧
          (chart (ℰ.center k)).symm z ∈ ((cover.data q).η j).source} := by
    ext z
    simp only [sheetCoverUpperPiece, Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  rw [hset]
  exact hE.inter hsrc


private lemma measurableSet_chart_preimage_open
    (ζ : OpenPartialHomeomorph (Place ℂ F) ℂ) {U : Set (Place ℂ F)} (hU : IsOpen U) :
    MeasurableSet {w : ℂ | w ∈ ζ.target ∧ ζ.symm w ∈ U} := by
  have hset : {w : ℂ | w ∈ ζ.target ∧ ζ.symm w ∈ U}
      = ζ '' (ζ.source ∩ U) := by
    ext w
    constructor
    · rintro ⟨hwt, hwU⟩
      exact ⟨ζ.symm w, ⟨ζ.map_target hwt, hwU⟩, ζ.right_inv hwt⟩
    · rintro ⟨P, ⟨hPs, hPU⟩, rfl⟩
      refine ⟨ζ.map_source hPs, ?_⟩
      rw [ζ.left_inv hPs]
      exact hPU
  rw [hset]
  exact (ζ.isOpen_image_source_inter hU).measurableSet

private lemma measurableSet_sheetCoverBaseImage
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ) (q : ℕ) (i : Fin cover.n) :
    MeasurableSet (sheetCoverBaseImage cover q i) := by
  let ζ : OpenPartialHomeomorph (Place ℂ F) ℂ := (cover.data q).ζ i
  have hset : sheetCoverBaseImage cover q i =
      {w : ℂ | w ∈ ζ.target ∧ ζ.symm w ∈ sheetCoverBaseE cover q} := by
    ext w
    constructor
    · rintro ⟨P, hP, rfl⟩
      refine ⟨ζ.map_source hP.2, ?_⟩
      rw [ζ.left_inv hP.2]
      exact hP.1
    · rintro ⟨hwt, hwE⟩
      refine ⟨ζ.symm w, ⟨hwE, ζ.map_target hwt⟩, ?_⟩
      exact ζ.right_inv hwt
  rw [hset]
  have hdiff : {w : ℂ | w ∈ ζ.target ∧ ζ.symm w ∈ sheetCoverBaseE cover q}
      = {w : ℂ | w ∈ ζ.target ∧ ζ.symm w ∈ sheetCoverBaseU cover q} \
          ⋃ m ∈ Finset.range q,
            {w : ℂ | w ∈ ζ.target ∧ ζ.symm w ∈ sheetCoverBaseU cover m} := by
    ext w
    simp only [sheetCoverBaseE, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion,
      Finset.mem_range]
    constructor
    · rintro ⟨hT, hUq, hnot⟩
      refine ⟨⟨hT, hUq⟩, ?_⟩
      rintro ⟨m, hm, _, hUm⟩
      exact hnot ⟨m, hm, hUm⟩
    · rintro ⟨⟨hT, hUq⟩, hnot⟩
      refine ⟨hT, hUq, ?_⟩
      rintro ⟨m, hm, hUm⟩
      exact hnot ⟨m, hm, hT, hUm⟩
  rw [hdiff]
  exact (measurableSet_chart_preimage_open ζ
      (isOpen_sheetCoverBaseU cover q)).diff
    (MeasurableSet.biUnion (Finset.countable_toSet _) fun m _ =>
      measurableSet_chart_preimage_open ζ (isOpen_sheetCoverBaseU cover m))

include hfg hF in
private lemma intrinsicPair_base_sheet_hasSum
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ)
    (𝒟 : ChartDiskCover (Place ℂ F)) (ρ : SmoothCoverPartition 𝒟)
    (θ₁ θ₂ : ↥(regularDifferentials ℂ F)) :
    HasSum (fun p : (Σ _ : ℕ, Fin cover.n) =>
        ∫ w in sheetCoverBaseImage cover p.1 p.2,
          chartDensity ((cover.data p.1).ζ p.2) (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) w)
      (intrinsicPair 𝒟 ρ θ₁ θ₂) := by
  classical
  have hhas := (intrinsicPair_eq_sum_pieces (F := F) hfg hF 𝒟 ρ θ₁ θ₂
      (fun p : (Σ _ : ℕ, Fin cover.n) => sheetCoverBasePiece cover p.1 p.2)
      (sheetCoverBad cover) (sheetCoverBad_finite cover)
      (sheetCoverBasePiece_disjoint cover) (sheetCoverBasePiece_cover cover)
      (fun p k => measurableSet_chartTarget_preimage_basePiece cover 𝒟 k p.1 p.2)).1
  refine hhas.congr_fun ?_
  intro p
  obtain ⟨q, i⟩ := p
  have hζan : ∀ Q ∈ ((cover.data q).ζ i).source,
      AnalyticAt ℂ (((cover.data q).ζ i) ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm)
          (extChartAt 𝓘(ℂ, ℂ) Q Q) ∧
        deriv (((cover.data q).ζ i) ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm)
          (extChartAt 𝓘(ℂ, ℂ) Q Q) ≠ 0 := by
    intro Q hQ
    obtain ⟨hζtarg, hζsrc, -, -⟩ := (cover.data q).isSheetζ
    exact sheet_analyticAt (F := F) hF cover.hx (hζtarg i)
      (fun P hP => hζsrc i P hP) (cover.data q).ordζ hQ
  have hSsub : sheetCoverBasePiece cover q i ⊆ ((cover.data q).ζ i).source :=
    Set.inter_subset_right
  have hWmeas : MeasurableSet (((cover.data q).ζ i) '' sheetCoverBasePiece cover q i) :=
    measurableSet_sheetCoverBaseImage cover q i
  have hmeas : ∀ k : Fin 𝒟.n, MeasurableSet {z : ℂ | z ∈ chartTarget 𝒟 k ∧
      (chart (𝒟.center k)).symm z ∈ sheetCoverBasePiece cover q i} :=
    fun k => measurableSet_chartTarget_preimage_basePiece cover 𝒟 k q i
  have hEq := (sheet_piece_sum_eq_integral (F := F) hfg hF 𝒟 ρ θ₁ θ₂
    (((cover.data q).ζ i)) hζan (sheetCoverBasePiece cover q i) hSsub hWmeas hmeas).1
  exact hEq.symm

include hF in
private lemma intrinsicPair_upper_sheet_hasSum
    [CompactSpace (Place ℂ F)]
    (hF' : ∀ f : F', f ≠ 0 → ∀ v : Place ℂ F',
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (hfg' : ∃ x : F', Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F')) F')
    {φ : F →ₐ[ℂ] F'} {hφ : φ.toRingHom.IsIntegral}
    (cover : SheetCoverData (Fe := F) (Fe' := F') φ hφ)
    (ℰ : ChartDiskCover (Place ℂ F')) (ρ : SmoothCoverPartition ℰ)
    (η₁ η₂ : ↥(regularDifferentials ℂ F')) :
    HasSum (fun p : (Σ _ : ℕ, Fin cover.m) =>
        ∫ w in sheetCoverBaseImage cover p.1 ((cover.data p.1).rel p.2),
          chartDensity ((cover.data p.1).η p.2) (η₁ : Ω[F'⁄ℂ]) (η₂ : Ω[F'⁄ℂ]) w)
      (intrinsicPair (F := F') ℰ ρ η₁ η₂) := by
  classical
  have hhas := (intrinsicPair_eq_sum_pieces (F := F') hfg' hF' ℰ ρ η₁ η₂
      (fun p : (Σ _ : ℕ, Fin cover.m) => sheetCoverUpperPiece cover p.1 p.2)
      (sheetCoverUpperBad cover) (sheetCoverUpperBad_finite cover)
      (sheetCoverUpperPiece_disjoint cover) (sheetCoverUpperPiece_cover cover)
      (fun p k => measurableSet_chartTarget_preimage_upperPiece (F := F) hF hF' (cover := cover) (ℰ := ℰ) (k := k) (q := p.1) (j := p.2))).1
  refine hhas.congr_fun ?_
  intro p
  obtain ⟨q, j⟩ := p
  have hζan : ∀ Q ∈ ((cover.data q).η j).source,
      AnalyticAt ℂ (((cover.data q).η j) ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm)
          (extChartAt 𝓘(ℂ, ℂ) Q Q) ∧
        deriv (((cover.data q).η j) ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm)
          (extChartAt 𝓘(ℂ, ℂ) Q Q) ≠ 0 := by
    intro Q hQ
    obtain ⟨hηtarg, hηsrc, -, -⟩ := (cover.data q).isSheetη
    exact sheet_analyticAt (F := F') hF' (transcendental_map cover.hx φ) (hηtarg j)
      (fun W hW => hηsrc j W hW) (cover.data q).ordη hQ
  have hSsub : sheetCoverUpperPiece cover q j ⊆ ((cover.data q).η j).source :=
    Set.inter_subset_left
  have hWmeas : MeasurableSet (((cover.data q).η j) '' sheetCoverUpperPiece cover q j) := by
    rw [sheetCoverUpperPiece_image_eq]
    exact measurableSet_sheetCoverBaseImage cover q ((cover.data q).rel j)
  have hmeas : ∀ k : Fin ℰ.n, MeasurableSet {z : ℂ | z ∈ chartTarget ℰ k ∧
      (chart (ℰ.center k)).symm z ∈ sheetCoverUpperPiece cover q j} :=
    fun k => measurableSet_chartTarget_preimage_upperPiece (F := F) hF hF' (cover := cover) (ℰ := ℰ) (k := k) (q := q) (j := j)
  have hEq := (sheet_piece_sum_eq_integral (F := F') hfg' hF' ℰ ρ η₁ η₂
    (((cover.data q).η j)) hζan (sheetCoverUpperPiece cover q j) hSsub hWmeas hmeas).1
  rw [sheetCoverUpperPiece_image_eq] at hEq
  exact hEq.symm


/-- **Global pullback scaling law for the intrinsic pairing.** -/
theorem intrinsicPair_pullbackAlong
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (hfg' : ∃ x : F', Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F')) F')
    (hF' : ∀ f : F', f ≠ 0 → ∀ v : Place ℂ F',
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    [CompactSpace (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    [CompactSpace (Place ℂ F')] [ConnectedSpace (Place ℂ F')]
    (φ : F →ₐ[ℂ] F') (hφ : φ.toRingHom.IsIntegral)
    (hfin : AlgebraicCurve.FiniteAlong ℂ φ)
    (hsep : AlgebraicCurve.SeparableAlong ℂ φ)
    (𝒟 : ChartDiskCover (Place ℂ F)) (ρ : SmoothCoverPartition 𝒟)
    (ℰ : ChartDiskCover (Place ℂ F')) (ρ' : SmoothCoverPartition ℰ)
    (θ₁ θ₂ : ↥(regularDifferentials ℂ F)) :
    intrinsicPair ℰ ρ'
      ⟨Differential.pullbackAlong φ (θ₁ : Ω[F⁄ℂ]),
        Differential.CorrespondenceRegular.pullbackAlong_mem φ hφ hfin hfg θ₁.2⟩
      ⟨Differential.pullbackAlong φ (θ₂ : Ω[F⁄ℂ]),
        Differential.CorrespondenceRegular.pullbackAlong_mem φ hφ hfin hfg θ₂.2⟩
      = (AlgebraicCurve.finrankAlong ℂ φ : ℂ) * intrinsicPair 𝒟 ρ θ₁ θ₂ := by
  classical
  have hfgBase := hfg
  obtain ⟨x, hx, hfd⟩ := hfg
  letI : FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F := hfd
  obtain ⟨cover⟩ := exists_sheetCoverData (F := F) (F' := F') hF hF' φ hφ hfin hsep hx
  haveI : FiniteDimensional (IntermediateField.adjoin ℂ ({cover.x} : Set F)) F := cover.hfd
  let pb₁ : ↥(regularDifferentials ℂ F') :=
    ⟨Differential.pullbackAlong φ (θ₁ : Ω[F⁄ℂ]),
      Differential.CorrespondenceRegular.pullbackAlong_mem φ hφ hfin hfgBase θ₁.2⟩
  let pb₂ : ↥(regularDifferentials ℂ F') :=
    ⟨Differential.pullbackAlong φ (θ₂ : Ω[F⁄ℂ]),
      Differential.CorrespondenceRegular.pullbackAlong_mem φ hφ hfin hfgBase θ₂.2⟩
  have hBase := intrinsicPair_base_sheet_hasSum (F := F) (F' := F') hfgBase hF
    (cover := cover) 𝒟 ρ θ₁ θ₂
  have hUp := intrinsicPair_upper_sheet_hasSum (F := F) (F' := F') hF hF' hfg'
    (φ := φ) (hφ := hφ) cover ℰ ρ' pb₁ pb₂
  let BaseIdx := Σ _ : ℕ, Fin cover.n
  let UpperIdx := Σ _ : ℕ, Fin cover.m
  let idx : BaseIdx → ℂ := fun p =>
    ∫ w in sheetCoverBaseImage cover p.1 p.2,
      chartDensity ((cover.data p.1).ζ p.2) (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) w
  let uterm : UpperIdx → ℂ := fun p =>
    ∫ w in sheetCoverBaseImage cover p.1 ((cover.data p.1).rel p.2),
      chartDensity ((cover.data p.1).η p.2) (pb₁ : Ω[F'⁄ℂ]) (pb₂ : Ω[F'⁄ℂ]) w
  let relMap : UpperIdx → BaseIdx := fun p => ⟨p.1, (cover.data p.1).rel p.2⟩
  have hBaseIdx : HasSum idx (intrinsicPair 𝒟 ρ θ₁ θ₂) := hBase
  have hUpTerm : HasSum uterm (intrinsicPair ℰ ρ' pb₁ pb₂) := hUp
  have hlocal : ∀ p : UpperIdx, uterm p = idx (relMap p) := by
    intro p
    obtain ⟨q, j⟩ := p
    obtain ⟨hζtarg, hζsrc, hζdisj, hζcov⟩ := (cover.data q).isSheetζ
    obtain ⟨hηtarg, hηsrc, hηdisj, hηcov⟩ := (cover.data q).isSheetη
    have hWmeas : MeasurableSet (sheetCoverBaseImage cover q ((cover.data q).rel j)) :=
      measurableSet_sheetCoverBaseImage cover q ((cover.data q).rel j)
    have hfun : Set.EqOn
        (fun w : ℂ => chartDensity ((cover.data q).η j)
          (pb₁ : Ω[F'⁄ℂ]) (pb₂ : Ω[F'⁄ℂ]) w)
        (fun w : ℂ => chartDensity ((cover.data q).ζ ((cover.data q).rel j))
          (θ₁ : Ω[F⁄ℂ]) (θ₂ : Ω[F⁄ℂ]) w)
        (sheetCoverBaseImage cover q ((cover.data q).rel j)) := by
      intro w hw
      have hwV : w ∈ cover.V q := by
        rcases hw with ⟨P, hP, rfl⟩
        have hmem := ((cover.data q).ζ ((cover.data q).rel j)).map_source hP.2
        simpa [hζtarg ((cover.data q).rel j)] using hmem
      have hp1 := coeffIn_pullbackAlong_sheet (F := F) (F' := F') hF hF'
        (φ := φ) hφ hfin (x := cover.x) cover.hx
        (V := cover.V q) (ζ := (cover.data q).ζ ((cover.data q).rel j))
        (η := (cover.data q).η j)
        (hζtarg ((cover.data q).rel j)) (fun P hP => hζsrc _ P hP)
        (hηtarg j) (fun W hW => hηsrc j W hW)
        (cover.data q).ordζ (cover.data q).ordη
        (fun W hW => (cover.data q).matched j W hW)
        (θ := (θ₁ : Ω[F⁄ℂ])) θ₁.2 hwV
      have hp2 := coeffIn_pullbackAlong_sheet (F := F) (F' := F') hF hF'
        (φ := φ) hφ hfin (x := cover.x) cover.hx
        (V := cover.V q) (ζ := (cover.data q).ζ ((cover.data q).rel j))
        (η := (cover.data q).η j)
        (hζtarg ((cover.data q).rel j)) (fun P hP => hζsrc _ P hP)
        (hηtarg j) (fun W hW => hηsrc j W hW)
        (cover.data q).ordζ (cover.data q).ordη
        (fun W hW => (cover.data q).matched j W hW)
        (θ := (θ₂ : Ω[F⁄ℂ])) θ₂.2 hwV
      simp only [chartDensity]
      rw [hp1, hp2]
    simp only [uterm, idx, relMap]
    exact setIntegral_congr_fun hWmeas hfun
  have hUp' : HasSum (fun p : UpperIdx => idx (relMap p))
      (intrinsicPair ℰ ρ' pb₁ pb₂) :=
    hUpTerm.congr_fun (fun p => (hlocal p).symm)
  let c : ℂ := (AlgebraicCurve.finrankAlong ℂ φ : ℂ)
  have hsumm_idx : Summable idx := hBaseIdx.summable
  have hsumm_upper : Summable (fun p : UpperIdx => idx (relMap p)) := hUp'.summable
  have hSplitUpper : (∑' p : UpperIdx, idx (relMap p)) =
      ∑' q : ℕ, ∑' j : Fin cover.m, idx ⟨q, (cover.data q).rel j⟩ := by
    rw [Summable.tsum_sigma hsumm_upper]
  have hInner : ∀ q : ℕ,
      (∑' j : Fin cover.m, idx ⟨q, (cover.data q).rel j⟩) =
        c * ∑ l : Fin cover.n, idx ⟨q, l⟩ := by
    intro q
    let G : Fin cover.m → ℂ := fun j => idx ⟨q, (cover.data q).rel j⟩
    have h1 : (∑' j : Fin cover.m, G j) = ∑ j : Fin cover.m, G j :=
      tsum_fintype G
    rw [h1]
    have h2 : (∑ j : Fin cover.m, G j) =
        ∑ l : Fin cover.n,
          ∑ j : {j : Fin cover.m // (cover.data q).rel j = l}, G j.1 := by
      exact (Fintype.sum_fiberwise
        (g := fun j : Fin cover.m => (cover.data q).rel j) (f := G)).symm
    rw [h2]
    have hstep : ∀ l : Fin cover.n,
        (∑ j : {j : Fin cover.m // (cover.data q).rel j = l}, G j.1) =
          c * idx ⟨q, l⟩ := by
      intro l
      have hconst : ∀ j : {j : Fin cover.m // (cover.data q).rel j = l},
          G j.1 = idx ⟨q, l⟩ := by
        intro j
        simp only [G]
        rw [j.2]
      have hsum3 : (∑ j : {j : Fin cover.m // (cover.data q).rel j = l}, G j.1) =
          ∑ _j : {j : Fin cover.m // (cover.data q).rel j = l}, idx ⟨q, l⟩ := by
        refine Finset.sum_congr rfl fun j _ => hconst j
      rw [hsum3]
      have hcard : Fintype.card
          {j : Fin cover.m // (cover.data q).rel j = l} = finrankAlong ℂ φ := by
        rw [← Nat.card_eq_fintype_card]
        exact (cover.data q).card_rel l
      simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, c]
    rw [Finset.sum_congr rfl (fun l _ => hstep l)]
    rw [← Finset.mul_sum]
  have hUpperEq : (∑' p : UpperIdx, idx (relMap p)) =
      c * ∑' p : BaseIdx, idx p := by
    calc
      (∑' p : UpperIdx, idx (relMap p))
          = ∑' q : ℕ, ∑' j : Fin cover.m, idx ⟨q, (cover.data q).rel j⟩ :=
              hSplitUpper
      _ = ∑' q : ℕ, c * ∑ l : Fin cover.n, idx ⟨q, l⟩ := by
              refine tsum_congr fun q => hInner q
      _ = c * ∑' q : ℕ, ∑ l : Fin cover.n, idx ⟨q, l⟩ := by
              rw [tsum_mul_left]
      _ = c * ∑' p : BaseIdx, idx p := by
              congr 1
              rw [Summable.tsum_sigma hsumm_idx]
              refine tsum_congr fun q => ?_
              exact (tsum_fintype (fun l : Fin cover.n => idx ⟨q, l⟩)).symm
  calc
    intrinsicPair ℰ ρ' pb₁ pb₂
        = ∑' p : UpperIdx, uterm p := hUpTerm.tsum_eq.symm
    _ = ∑' p : UpperIdx, idx (relMap p) := by
          refine tsum_congr fun p => hlocal p
    _ = c * ∑' p : BaseIdx, idx p := hUpperEq
    _ = c * intrinsicPair 𝒟 ρ θ₁ θ₂ := by rw [hBaseIdx.tsum_eq]


/-- **Global trace–pullback adjunction for the intrinsic pairing.** -/
theorem intrinsicPair_traceAlong_left
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (hfg' : ∃ x : F', Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F')) F')
    (hF' : ∀ f : F', f ≠ 0 → ∀ v : Place ℂ F',
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    [CompactSpace (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    [CompactSpace (Place ℂ F')] [ConnectedSpace (Place ℂ F')]
    (φ : F →ₐ[ℂ] F') (hφ : φ.toRingHom.IsIntegral)
    (hfin : AlgebraicCurve.FiniteAlong ℂ φ)
    (hsep : AlgebraicCurve.SeparableAlong ℂ φ)
    (𝒟 : ChartDiskCover (Place ℂ F)) (ρ : SmoothCoverPartition 𝒟)
    (ℰ : ChartDiskCover (Place ℂ F')) (ρ' : SmoothCoverPartition ℰ)
    (η : ↥(regularDifferentials ℂ F')) (θ : ↥(regularDifferentials ℂ F)) :
    intrinsicPair 𝒟 ρ
      ⟨Differential.traceAlong φ (η : Ω[F'⁄ℂ]),
        Differential.CorrespondenceRegular.traceAlong_mem φ hφ hfg' η.2⟩ θ
      = intrinsicPair ℰ ρ' η
      ⟨Differential.pullbackAlong φ (θ : Ω[F⁄ℂ]),
        Differential.CorrespondenceRegular.pullbackAlong_mem φ hφ hfin hfg θ.2⟩ := by
  classical
  have hfgBase := hfg
  obtain ⟨x, hx, hfd⟩ := hfg
  letI : FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F := hfd
  obtain ⟨cover⟩ := exists_sheetCoverData (F := F) (F' := F') hF hF' φ hφ hfin hsep hx
  haveI : FiniteDimensional (IntermediateField.adjoin ℂ ({cover.x} : Set F)) F := cover.hfd
  let trη : ↥(regularDifferentials ℂ F) :=
    ⟨Differential.traceAlong φ (η : Ω[F'⁄ℂ]),
      Differential.CorrespondenceRegular.traceAlong_mem φ hφ hfg' η.2⟩
  let pullθ : ↥(regularDifferentials ℂ F') :=
    ⟨Differential.pullbackAlong φ (θ : Ω[F⁄ℂ]),
      Differential.CorrespondenceRegular.pullbackAlong_mem φ hφ hfin hfgBase θ.2⟩
  have hBase := intrinsicPair_base_sheet_hasSum (F := F) (F' := F') hfgBase hF
    (cover := cover) 𝒟 ρ trη θ
  have hUp := intrinsicPair_upper_sheet_hasSum (F := F) (F' := F') hF hF' hfg'
    (φ := φ) (hφ := hφ) cover ℰ ρ' η pullθ
  let BaseIdx := Σ _ : ℕ, Fin cover.n
  let UpperIdx := Σ _ : ℕ, Fin cover.m
  let baseTerm : BaseIdx → ℂ := fun p =>
    ∫ w in sheetCoverBaseImage cover p.1 p.2,
      chartDensity ((cover.data p.1).ζ p.2) (trη : Ω[F⁄ℂ]) (θ : Ω[F⁄ℂ]) w
  let upperTerm : UpperIdx → ℂ := fun p =>
    ∫ w in sheetCoverBaseImage cover p.1 ((cover.data p.1).rel p.2),
      chartDensity ((cover.data p.1).η p.2) (η : Ω[F'⁄ℂ]) (pullθ : Ω[F'⁄ℂ]) w
  have hBaseTerm : HasSum baseTerm (intrinsicPair 𝒟 ρ trη θ) := hBase
  have hUpperTerm : HasSum upperTerm (intrinsicPair ℰ ρ' η pullθ) := hUp
  have hLocal : ∀ (q : ℕ) (l : Fin cover.n),
      baseTerm ⟨q, l⟩ =
        ∑ j : {j : Fin cover.m // (cover.data q).rel j = l}, upperTerm ⟨q, j.1⟩ := by
    intro q l
    obtain ⟨hζtarg, hζsrc, hζdisj, hζcov⟩ := (cover.data q).isSheetζ
    obtain ⟨hηtarg, hηsrc, hηdisj, hηcov⟩ := (cover.data q).isSheetη
    have hint : ∀ j : {j : Fin cover.m // (cover.data q).rel j = l},
        IntegrableOn (fun w : ℂ => chartDensity ((cover.data q).η j.1)
          (η : Ω[F'⁄ℂ]) (pullθ : Ω[F'⁄ℂ]) w)
          (sheetCoverBaseImage cover q l) volume := by
      intro j
      have hζan : ∀ Q ∈ ((cover.data q).η j.1).source,
          AnalyticAt ℂ (((cover.data q).η j.1) ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm)
              (extChartAt 𝓘(ℂ, ℂ) Q Q) ∧
            deriv (((cover.data q).η j.1) ∘ (extChartAt 𝓘(ℂ, ℂ) Q).symm)
              (extChartAt 𝓘(ℂ, ℂ) Q Q) ≠ 0 := by
        intro Q hQ
        have hxφ : Transcendental ℂ (φ cover.x) := transcendental_map cover.hx φ
        exact sheet_analyticAt (F := F') hF' hxφ (hηtarg j.1)
          (fun W hW => hηsrc j.1 W hW) (cover.data q).ordη hQ
      have hSsub : sheetCoverUpperPiece cover q j.1 ⊆ ((cover.data q).η j.1).source :=
        Set.inter_subset_left
      have hWmeas : MeasurableSet
          (((cover.data q).η j.1) '' sheetCoverUpperPiece cover q j.1) := by
        rw [sheetCoverUpperPiece_image_eq]
        exact measurableSet_sheetCoverBaseImage cover q ((cover.data q).rel j.1)
      have hmeas : ∀ k : Fin ℰ.n, MeasurableSet {z : ℂ | z ∈ chartTarget ℰ k ∧
          (chart (ℰ.center k)).symm z ∈ sheetCoverUpperPiece cover q j.1} :=
        fun k => measurableSet_chartTarget_preimage_upperPiece (F := F) hF hF'
          (cover := cover) (ℰ := ℰ) (k := k) (q := q) (j := j.1)
      have hintd := (sheet_piece_sum_eq_integral (F := F') hfg' hF' ℰ ρ' η pullθ
        (((cover.data q).η j.1)) hζan (sheetCoverUpperPiece cover q j.1) hSsub hWmeas
        hmeas).2
      rw [sheetCoverUpperPiece_image_eq] at hintd
      rw [j.2] at hintd
      exact hintd
    have hpoint : ∀ w ∈ sheetCoverBaseImage cover q l,
        chartDensity ((cover.data q).ζ l) (trη : Ω[F⁄ℂ]) (θ : Ω[F⁄ℂ]) w =
          ∑ j : {j : Fin cover.m // (cover.data q).rel j = l},
            chartDensity ((cover.data q).η j.1) (η : Ω[F'⁄ℂ]) (pullθ : Ω[F'⁄ℂ]) w := by
      intro w hw
      have hwV : w ∈ cover.V q := by
        rcases hw with ⟨P, hP, rfl⟩
        have hmem := ((cover.data q).ζ l).map_source hP.2
        simpa [hζtarg l] using hmem
      have htracecoeff : coeffIn ((cover.data q).ζ l)
          (Differential.traceAlong φ (η : Ω[F'⁄ℂ])) w =
          ∑ j : {j : Fin cover.m // (cover.data q).rel j = l},
            coeffIn ((cover.data q).η j.1) (η : Ω[F'⁄ℂ]) w := by
        exact coeffIn_traceAlong_sheet (F := F) (F' := F') hF hF' (φ := φ) hφ hfin hsep
          (x := cover.x) cover.hx (V := cover.V q) (ζ := (cover.data q).ζ)
          (hζ := (cover.data q).isSheetζ) (η := (cover.data q).η)
          (hη := (cover.data q).isSheetη) (rel := (cover.data q).rel)
          (hrel := (cover.data q).matched) (hcard_rel := (cover.data q).card_rel)
          (hζord := (cover.data q).ordζ) (hηord := (cover.data q).ordη)
          (η' := (η : Ω[F'⁄ℂ])) (hη' := η.2) (i := l) (hz := hwV)
      have hpull : ∀ j : {j : Fin cover.m // (cover.data q).rel j = l},
          coeffIn ((cover.data q).ζ l) (θ : Ω[F⁄ℂ]) w =
            coeffIn ((cover.data q).η j.1)
              (Differential.pullbackAlong φ (θ : Ω[F⁄ℂ])) w := by
        intro j
        have h := coeffIn_pullbackAlong_sheet (F := F) (F' := F') hF hF'
          (φ := φ) hφ hfin (x := cover.x) cover.hx
          (V := cover.V q) (ζ := (cover.data q).ζ ((cover.data q).rel j.1))
          (η := (cover.data q).η j.1)
          (hζtarg ((cover.data q).rel j.1)) (fun P hP => hζsrc _ P hP)
          (hηtarg j.1) (fun W hW => hηsrc j.1 W hW)
          (cover.data q).ordζ (cover.data q).ordη
          (fun W hW => (cover.data q).matched j.1 W hW)
          (θ := (θ : Ω[F⁄ℂ])) θ.2 hwV
        rw [j.2] at h
        exact h.symm
      simp only [chartDensity]
      rw [htracecoeff]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpull j]
    have hIntEq : baseTerm ⟨q, l⟩ =
        ∫ w in sheetCoverBaseImage cover q l,
          ∑ j : {j : Fin cover.m // (cover.data q).rel j = l},
            chartDensity ((cover.data q).η j.1) (η : Ω[F'⁄ℂ]) (pullθ : Ω[F'⁄ℂ]) w := by
      simp only [baseTerm, trη]
      exact setIntegral_congr_fun (measurableSet_sheetCoverBaseImage cover q l) hpoint
    rw [hIntEq]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [upperTerm]
      rw [j.2]
    · intro j _
      exact hint j
  have hBaseSplit : (∑' p : BaseIdx, baseTerm p) =
      ∑' q : ℕ, ∑' l : Fin cover.n, baseTerm ⟨q, l⟩ := by
    rw [Summable.tsum_sigma hBaseTerm.summable]
  have hGroup : ∀ q : ℕ,
      (∑ l : Fin cover.n, baseTerm ⟨q, l⟩) =
        ∑ j : Fin cover.m, upperTerm ⟨q, j⟩ := by
    intro q
    have hstep : (∑ l : Fin cover.n, baseTerm ⟨q, l⟩) =
        ∑ l : Fin cover.n,
          ∑ j : {j : Fin cover.m // (cover.data q).rel j = l}, upperTerm ⟨q, j.1⟩ := by
      refine Finset.sum_congr rfl fun l _ => hLocal q l
    rw [hstep]
    exact Fintype.sum_fiberwise (g := fun j : Fin cover.m => (cover.data q).rel j)
      (f := fun j : Fin cover.m => upperTerm ⟨q, j⟩)
  have hBaseToUpper : (∑' p : BaseIdx, baseTerm p) =
      ∑' p : UpperIdx, upperTerm p := by
    calc
      (∑' p : BaseIdx, baseTerm p)
          = ∑' q : ℕ, ∑' l : Fin cover.n, baseTerm ⟨q, l⟩ := hBaseSplit
      _ = ∑' q : ℕ, ∑ l : Fin cover.n, baseTerm ⟨q, l⟩ := by
            refine tsum_congr fun q => tsum_fintype _
      _ = ∑' q : ℕ, ∑ j : Fin cover.m, upperTerm ⟨q, j⟩ := by
            refine tsum_congr fun q => hGroup q
      _ = ∑' p : UpperIdx, upperTerm p := by
            rw [Summable.tsum_sigma hUpperTerm.summable]
            refine tsum_congr fun q => ?_
            exact (tsum_fintype (fun j : Fin cover.m => upperTerm ⟨q, j⟩)).symm
  calc
    intrinsicPair 𝒟 ρ trη θ = ∑' p : BaseIdx, baseTerm p := hBaseTerm.tsum_eq.symm
    _ = ∑' p : UpperIdx, upperTerm p := hBaseToUpper
    _ = intrinsicPair ℰ ρ' η pullθ := hUpperTerm.tsum_eq


/-- **Cell-pair pullback scaling law.** -/
theorem cellPair_pullbackAlong
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (hfg' : ∃ x : F', Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F')) F')
    (hF' : ∀ f : F', f ≠ 0 → ∀ v : Place ℂ F',
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    [CompactSpace (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    [CompactSpace (Place ℂ F')] [ConnectedSpace (Place ℂ F')]
    (φ : F →ₐ[ℂ] F') (hφ : φ.toRingHom.IsIntegral)
    (hfin : AlgebraicCurve.FiniteAlong ℂ φ)
    (hsep : AlgebraicCurve.SeparableAlong ℂ φ)
    (𝒟 : CellDissection F) (𝒟' : CellDissection F')
    (θ₁ θ₂ : ↥(regularDifferentials ℂ F)) :
    cellPair 𝒟'
      ⟨Differential.pullbackAlong φ (θ₁ : Ω[F⁄ℂ]),
        Differential.CorrespondenceRegular.pullbackAlong_mem φ hφ hfin hfg θ₁.2⟩
      ⟨Differential.pullbackAlong φ (θ₂ : Ω[F⁄ℂ]),
        Differential.CorrespondenceRegular.pullbackAlong_mem φ hφ hfin hfg θ₂.2⟩
      = (AlgebraicCurve.finrankAlong ℂ φ : ℂ) * cellPair 𝒟 θ₁ θ₂ := by
  classical
  obtain ⟨ℰ, -⟩ := exists_chartDiskCover (X := Place ℂ F')
  let ρ' : SmoothCoverPartition ℰ :=
    Classical.choice (RiemannSurface.CechDolbeaultLocal.exists_smoothCoverPartition ℰ)
  obtain ⟨𝒟c, -⟩ := exists_chartDiskCover (X := Place ℂ F)
  let ρ : SmoothCoverPartition 𝒟c :=
    Classical.choice (RiemannSurface.CechDolbeaultLocal.exists_smoothCoverPartition 𝒟c)
  let pb₁ : ↥(regularDifferentials ℂ F') :=
    ⟨Differential.pullbackAlong φ (θ₁ : Ω[F⁄ℂ]),
      Differential.CorrespondenceRegular.pullbackAlong_mem φ hφ hfin hfg θ₁.2⟩
  let pb₂ : ↥(regularDifferentials ℂ F') :=
    ⟨Differential.pullbackAlong φ (θ₂ : Ω[F⁄ℂ]),
      Differential.CorrespondenceRegular.pullbackAlong_mem φ hφ hfin hfg θ₂.2⟩
  have hpb := intrinsicPair_pullbackAlong (F := F) (F' := F')
    hfg hF hfg' hF' φ hφ hfin hsep 𝒟c ρ ℰ ρ' θ₁ θ₂
  calc
    cellPair 𝒟' pb₁ pb₂
        = intrinsicPair ℰ ρ' pb₁ pb₂ :=
          cellPair_eq_intrinsicPair (F := F') hfg' hF' 𝒟' ℰ ρ' pb₁ pb₂
    _ = (AlgebraicCurve.finrankAlong ℂ φ : ℂ) * intrinsicPair 𝒟c ρ θ₁ θ₂ := hpb
    _ = (AlgebraicCurve.finrankAlong ℂ φ : ℂ) * cellPair 𝒟 θ₁ θ₂ := by
          rw [cellPair_eq_intrinsicPair (F := F) hfg hF 𝒟 𝒟c ρ θ₁ θ₂]

/-- **Cell-pair trace–pullback adjunction.** -/
theorem cellPair_traceAlong_left
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (hfg' : ∃ x : F', Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F')) F')
    (hF' : ∀ f : F', f ≠ 0 → ∀ v : Place ℂ F',
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    [CompactSpace (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    [CompactSpace (Place ℂ F')] [ConnectedSpace (Place ℂ F')]
    (φ : F →ₐ[ℂ] F') (hφ : φ.toRingHom.IsIntegral)
    (hfin : AlgebraicCurve.FiniteAlong ℂ φ)
    (hsep : AlgebraicCurve.SeparableAlong ℂ φ)
    (𝒟 : CellDissection F) (𝒟' : CellDissection F')
    (η : ↥(regularDifferentials ℂ F')) (θ : ↥(regularDifferentials ℂ F)) :
    cellPair 𝒟
      ⟨Differential.traceAlong φ (η : Ω[F'⁄ℂ]),
        Differential.CorrespondenceRegular.traceAlong_mem φ hφ hfg' η.2⟩ θ
      = cellPair 𝒟' η
      ⟨Differential.pullbackAlong φ (θ : Ω[F⁄ℂ]),
        Differential.CorrespondenceRegular.pullbackAlong_mem φ hφ hfin hfg θ.2⟩ := by
  classical
  obtain ⟨ℰ, -⟩ := exists_chartDiskCover (X := Place ℂ F')
  let ρ' : SmoothCoverPartition ℰ :=
    Classical.choice (RiemannSurface.CechDolbeaultLocal.exists_smoothCoverPartition ℰ)
  obtain ⟨𝒟c, -⟩ := exists_chartDiskCover (X := Place ℂ F)
  let ρ : SmoothCoverPartition 𝒟c :=
    Classical.choice (RiemannSurface.CechDolbeaultLocal.exists_smoothCoverPartition 𝒟c)
  let trη : ↥(regularDifferentials ℂ F) :=
    ⟨Differential.traceAlong φ (η : Ω[F'⁄ℂ]),
      Differential.CorrespondenceRegular.traceAlong_mem φ hφ hfg' η.2⟩
  let pullθ : ↥(regularDifferentials ℂ F') :=
    ⟨Differential.pullbackAlong φ (θ : Ω[F⁄ℂ]),
      Differential.CorrespondenceRegular.pullbackAlong_mem φ hφ hfin hfg θ.2⟩
  have hadj := intrinsicPair_traceAlong_left (F := F) (F' := F')
    hfg hF hfg' hF' φ hφ hfin hsep 𝒟c ρ ℰ ρ' η θ
  calc
    cellPair 𝒟 trη θ
        = intrinsicPair 𝒟c ρ trη θ :=
          cellPair_eq_intrinsicPair (F := F) hfg hF 𝒟 𝒟c ρ trη θ
    _ = intrinsicPair ℰ ρ' η pullθ := hadj
    _ = cellPair 𝒟' η pullθ :=
          (cellPair_eq_intrinsicPair (F := F') hfg' hF' 𝒟' ℰ ρ' η pullθ).symm


end FiniteMapCoverData


end GlobalAssembly


end RiemannSurface

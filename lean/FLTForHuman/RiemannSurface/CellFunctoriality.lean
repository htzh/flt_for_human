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

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open scoped Manifold ContDiff Topology ComplexConjugate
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

end RiemannSurface

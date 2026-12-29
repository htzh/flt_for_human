/-
# Local Dolbeault–Čech data: compactly supported local solutions and spanning

Layer 2 of `SerreDuality.md` (§3, §6.4): for compactly supported smooth `(0,1)`-data in a
chart disk we solve `∂̄` chartwise via the bounded compact-support Cauchy transform and form
the holomorphic Čech cocycle `c_ij = v_j - v_i`; on the bounded model this gives a continuous
linear map into `Z1Bdd`/`H1Bdd`, exactness on `∂̄`-exact data, and the partition-of-unity
spanning identity.
-/
module

public import FLTForHuman.RiemannSurface.CechBound
public import FLTForHuman.RiemannSurface.PlanarDbarBounded
public import FLTForHuman.RiemannSurface.PlanarCousin
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped Manifold ContDiff Topology
open TopologicalSpace Filter Metric

namespace RiemannSurface.CechDolbeaultLocal

open RiemannSurface
open RiemannSurface.CechBound
open RiemannSurface.BddHoloSpace
open RiemannSurface.CechMontel
open RiemannSurface.AnalyticOD
open RiemannSurface.CoverBound
open RiemannSurface.Sheaf
open scoped ComplexConjugate

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-! ### Chart coordinate helpers for the fixed chart-disk cover -/

/-- The image in `ℂ` of an inner chart disk of `𝒟`. -/
noncomputable def chartTarget (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) : Set ℂ :=
  (extChartAt 𝓘(ℂ) (𝒟.center i)) '' ((𝒟.innerDisk i : Opens X) : Set X)

/-- The chart transition `τ_ij = ψ_j ∘ ψ_i⁻¹` on the overlap of two inner chart disks. -/
noncomputable def chartTransition (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n) (z : ℂ) : ℂ :=
  extChartAt 𝓘(ℂ) (𝒟.center j) ((extChartAt 𝓘(ℂ) (𝒟.center i)).symm z)

/-- The overlap of two inner chart disks, read in the chart `i`. -/
noncomputable def chartOverlap (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n) : Set ℂ :=
  { z | z ∈ chartTarget 𝒟 i ∧
    (extChartAt 𝓘(ℂ) (𝒟.center i)).symm z ∈ ((𝒟.innerDisk j : Opens X) : Set X) }

lemma mem_chartTarget_iff (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) {z : ℂ} :
    z ∈ chartTarget 𝒟 i ↔
      z ∈ Metric.ball (extChartAt 𝓘(ℂ) (𝒟.center i) (𝒟.center i)) (𝒟.innerRadius i) := by
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact (𝒟.mem_innerDisk_iff.mp hP).2
  · intro hz
    let e := extChartAt 𝓘(ℂ) (𝒟.center i)
    have hzt : z ∈ e.target :=
      𝒟.closedBall_inner_subset_target i (Metric.ball_subset_closedBall hz)
    refine ⟨e.symm z, ?_, ?_⟩
    · rw [𝒟.mem_innerDisk_iff]
      exact ⟨e.map_target hzt, by rw [e.right_inv hzt]; exact hz⟩
    · exact e.right_inv hzt

lemma chartTarget_subset_target {𝒟 : ChartDiskCover X} (i : Fin 𝒟.n) :
    chartTarget 𝒟 i ⊆ (extChartAt 𝓘(ℂ) (𝒟.center i)).target := by
  intro z hz
  exact 𝒟.closedBall_inner_subset_target i
    (Metric.ball_subset_closedBall ((mem_chartTarget_iff 𝒟 i).mp hz))

lemma extChartAt_symm_mem_innerDisk_of_mem_chartTarget {𝒟 : ChartDiskCover X} (i : Fin 𝒟.n)
    {z : ℂ} (hz : z ∈ chartTarget 𝒟 i) :
    (extChartAt 𝓘(ℂ) (𝒟.center i)).symm z ∈ ((𝒟.innerDisk i : Opens X) : Set X) := by
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  have hzt : z ∈ e.target := chartTarget_subset_target i hz
  rw [𝒟.mem_innerDisk_iff]
  refine ⟨e.map_target hzt, ?_⟩
  rw [e.right_inv hzt]
  exact (mem_chartTarget_iff 𝒟 i).mp hz

lemma mem_chartOverlap_iff {𝒟 : ChartDiskCover X} {i j : Fin 𝒟.n} {z : ℂ} :
    z ∈ chartOverlap 𝒟 i j ↔
      z ∈ chartTarget 𝒟 i ∧
        (extChartAt 𝓘(ℂ) (𝒟.center i)).symm z ∈ ((𝒟.innerDisk j : Opens X) : Set X) :=
  Iff.rfl

lemma chartOverlap_mem_chartTarget_left {𝒟 : ChartDiskCover X} {i j : Fin 𝒟.n} {z : ℂ}
    (hz : z ∈ chartOverlap 𝒟 i j) : z ∈ chartTarget 𝒟 i := hz.1

lemma chartOverlap_symm_mem_innerDisk_left {𝒟 : ChartDiskCover X} {i j : Fin 𝒟.n} {z : ℂ}
    (hz : z ∈ chartOverlap 𝒟 i j) :
    (extChartAt 𝓘(ℂ) (𝒟.center i)).symm z ∈ ((𝒟.innerDisk i : Opens X) : Set X) :=
  extChartAt_symm_mem_innerDisk_of_mem_chartTarget i hz.1

lemma chartOverlap_symm_mem_innerDisk_right {𝒟 : ChartDiskCover X} {i j : Fin 𝒟.n} {z : ℂ}
    (hz : z ∈ chartOverlap 𝒟 i j) :
    (extChartAt 𝓘(ℂ) (𝒟.center i)).symm z ∈ ((𝒟.innerDisk j : Opens X) : Set X) :=
  (mem_chartOverlap_iff).mp hz |>.2

lemma chartTransition_mem_chartTarget {𝒟 : ChartDiskCover X} (i j : Fin 𝒟.n) {z : ℂ}
    (hz : z ∈ chartOverlap 𝒟 i j) :
    chartTransition 𝒟 i j z ∈ chartTarget 𝒟 j := by
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  let Q := e.symm z
  have hzt : z ∈ e.target := chartTarget_subset_target i hz.1
  have hQj : Q ∈ ((𝒟.innerDisk j : Opens X) : Set X) := (mem_chartOverlap_iff).mp hz |>.2
  refine ⟨Q, hQj, ?_⟩
  simp only [chartTransition, Q]
  rfl

lemma chartOverlap_mem_chartTarget_right {𝒟 : ChartDiskCover X} {i j : Fin 𝒟.n} {z : ℂ}
    (hz : z ∈ chartOverlap 𝒟 i j) :
    chartTransition 𝒟 i j z ∈ chartTarget 𝒟 j :=
  chartTransition_mem_chartTarget i j hz

lemma eventually_mem_chartOverlap {𝒟 : ChartDiskCover X} {i j : Fin 𝒟.n} {z : ℂ}
    (hz : z ∈ chartOverlap 𝒟 i j) :
    ∀ᶠ w in 𝓝 z, w ∈ chartOverlap 𝒟 i j := by
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  let Q := e.symm z
  have hzT : z ∈ chartTarget 𝒟 i := hz.1
  have hzt : z ∈ e.target := chartTarget_subset_target i hzT
  have hQj : Q ∈ ((𝒟.innerDisk j : Opens X) : Set X) := (mem_chartOverlap_iff).mp hz |>.2
  have hcont : Tendsto e.symm (𝓝 z) (𝓝 Q) :=
    (continuousAt_extChartAt_symm'' hzt).tendsto
  have hVj : ∀ᶠ w in 𝓝 z, e.symm w ∈ ((𝒟.innerDisk j : Opens X) : Set X) :=
    hcont.eventually ((𝒟.innerDisk j).isOpen.mem_nhds hQj)
  have hball : ∀ᶠ w in 𝓝 z,
      w ∈ Metric.ball (e (𝒟.center i)) (𝒟.innerRadius i) :=
    (Metric.isOpen_ball).mem_nhds ((mem_chartTarget_iff 𝒟 i).mp hzT)
  filter_upwards [hVj, hball] with w hwj hwb
  exact ⟨(mem_chartTarget_iff 𝒟 i).mpr hwb, hwj⟩

/-- Analyticity of the transition between canonical charts at arbitrary points of overlap. -/
lemma analyticAt_chartTransition_aux (P Q : X) {w : ℂ}
    (hw : w ∈ (extChartAt 𝓘(ℂ) Q).target)
    (hx : (extChartAt 𝓘(ℂ) Q).symm w ∈ (extChartAt 𝓘(ℂ) P).source) :
    AnalyticAt ℂ (extChartAt 𝓘(ℂ) P ∘ (extChartAt 𝓘(ℂ) Q).symm) w := by
  have hcd := contDiffOn_ext_coord_change (I := 𝓘(ℂ)) (n := ω) P Q
  have hsrc : ((extChartAt 𝓘(ℂ) Q).symm ≫ extChartAt 𝓘(ℂ) P).source ∈ 𝓝 w := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    refine Filter.inter_mem (extChartAt_target_mem_nhds' hw) ?_
    exact (continuousAt_extChartAt_symm'' hw).preimage_mem_nhds
      (extChartAt_source_mem_nhds' hx)
  exact (hcd.contDiffAt hsrc).analyticAt

lemma analyticAt_chartTransition {𝒟 : ChartDiskCover X} (i j : Fin 𝒟.n) {z : ℂ}
    (hz : z ∈ chartOverlap 𝒟 i j) :
    AnalyticAt ℂ (chartTransition 𝒟 i j) z := by
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  have hzt : z ∈ e.target := chartTarget_subset_target i (chartOverlap_mem_chartTarget_left hz)
  have hQj : e.symm z ∈ ((𝒟.innerDisk j : Opens X) : Set X) :=
    chartOverlap_symm_mem_innerDisk_right hz
  have hx : e.symm z ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).source :=
    𝒟.inner_subset_chart_source j hQj
  exact analyticAt_chartTransition_aux (𝒟.center j) (𝒟.center i) hzt hx

lemma deriv_chartTransition_ne_zero {𝒟 : ChartDiskCover X} (i j : Fin 𝒟.n) {z : ℂ}
    (hz : z ∈ chartOverlap 𝒟 i j) :
    deriv (chartTransition 𝒟 i j) z ≠ 0 := by
  let φP := extChartAt 𝓘(ℂ) (𝒟.center j)
  let φQ := extChartAt 𝓘(ℂ) (𝒟.center i)
  let τ : ℂ → ℂ := chartTransition 𝒟 i j
  let σ : ℂ → ℂ := chartTransition 𝒟 j i
  have hzt : z ∈ φQ.target := chartTarget_subset_target i hz.1
  have hQj : φQ.symm z ∈ ((𝒟.innerDisk j : Opens X) : Set X) :=
    chartOverlap_symm_mem_innerDisk_right hz
  have hx : φQ.symm z ∈ φP.source := 𝒟.inner_subset_chart_source j hQj
  have hτw_tgt : τ z ∈ φP.target := chartTarget_subset_target j (chartTransition_mem_chartTarget i j hz)
  have hτw_inv : φP.symm (τ z) = φQ.symm z := by
    simp only [τ, chartTransition]
    exact φP.left_inv hx
  have hτa : AnalyticAt ℂ τ z := analyticAt_chartTransition i j hz
  have hσa : AnalyticAt ℂ σ (τ z) := by
    have hz' : τ z ∈ chartOverlap 𝒟 j i := by
      refine ⟨chartOverlap_mem_chartTarget_right hz, ?_⟩
      change (extChartAt 𝓘(ℂ) (𝒟.center j)).symm (chartTransition 𝒟 i j z) ∈
        ((𝒟.innerDisk i : Opens X) : Set X)
      rw [hτw_inv]
      exact chartOverlap_symm_mem_innerDisk_left hz
    exact analyticAt_chartTransition j i hz'
  have hid : (σ ∘ τ) =ᶠ[𝓝 z] id := by
    have h1 : ∀ᶠ w in 𝓝 z, w ∈ φQ.target :=
      (isOpen_extChartAt_target (I := 𝓘(ℂ)) (𝒟.center i)).mem_nhds hzt
    have h2 : ∀ᶠ w in 𝓝 z, φQ.symm w ∈ φP.source := by
      refine (continuousAt_extChartAt_symm'' hzt).preimage_mem_nhds ?_
      exact (isOpen_extChartAt_source (I := 𝓘(ℂ)) (𝒟.center j)).mem_nhds hx
    filter_upwards [h1, h2] with w hw1 hw2
    simp only [σ, τ, chartTransition, Function.comp_apply, id_eq]
    rw [φP.left_inv hw2, φQ.right_inv hw1]
  have hcomp : HasDerivAt (σ ∘ τ) (deriv σ (τ z) * deriv τ z) z := by
    have hτder : HasDerivAt τ (deriv τ z) z := hτa.differentiableAt.hasDerivAt
    have hσder : HasDerivAt σ (deriv σ (τ z)) (τ z) := hσa.differentiableAt.hasDerivAt
    exact HasDerivAt.comp (h := τ) (x := z) hσder hτder
  have hone : deriv σ (τ z) * deriv τ z = 1 := by
    rw [← hcomp.deriv]
    rw [hid.deriv_eq]
    exact deriv_id z
  intro h0
  rw [h0, mul_zero] at hone
  exact zero_ne_one hone

/-! ### Planar ∂̄ composition with a holomorphic map -/

/-- Chain rule for the Wirtinger derivative along a holomorphic transition:
`∂̄ (F ∘ τ)(z) = (∂̄ F)(τ z) · conj(τ'(z))`. -/
lemma dbar_comp_analytic {F τ : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℝ F (τ z)) (hτ : DifferentiableAt ℂ τ z) :
    PlanarDbarDisk.dbar (fun w => F (τ w)) z =
      PlanarDbarDisk.dbar F (τ z) * starRingEnd ℂ (deriv τ z) := by
  have hτ' := differentiableAt_complex_iff_differentiableAt_real.mp hτ
  have hτR : DifferentiableAt ℝ τ z := hτ'.1
  have hCR : fderiv ℝ τ z Complex.I = Complex.I • fderiv ℝ τ z 1 := hτ'.2
  have hcomp : HasFDerivAt (fun w => F (τ w))
      ((fderiv ℝ F (τ z)).comp (fderiv ℝ τ z)) z :=
    hF.hasFDerivAt.comp z hτR.hasFDerivAt
  rw [PlanarDbarDisk.dbar, PlanarDbarDisk.dbar, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  have ha : fderiv ℝ τ z 1 = deriv τ z := (complexOfReal_deriv hτR hCR).symm
  have hIa : fderiv ℝ τ z Complex.I = Complex.I * deriv τ z := by
    rw [hCR, smul_eq_mul, ha]
  rw [ha, hIa]
  set A := fderiv ℝ F (τ z) 1
  set B := fderiv ℝ F (τ z) Complex.I
  set a := deriv τ z
  have hreim : a = (a.re : ℂ) + (a.im : ℂ) * Complex.I := (Complex.re_add_im a).symm
  have hF_a : fderiv ℝ F (τ z) a = (a.re : ℂ) * A + (a.im : ℂ) * B := by
    have h := PlanarDbarDisk.fderiv_apply_basis F (τ z) a.re a.im
    rw [← hreim] at h
    exact h
  have hI_a : Complex.I * a = ((-a.im : ℝ) : ℂ) + (a.re : ℝ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  have hF_Ia : fderiv ℝ F (τ z) (Complex.I * a) =
      ((-a.im : ℝ) : ℂ) * A + (a.re : ℂ) * B := by
    rw [hI_a, PlanarDbarDisk.fderiv_apply_basis F (τ z) (-a.im) a.re]
  have hconj : starRingEnd ℂ a = (a.re : ℂ) - (a.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  change (2 : ℂ)⁻¹ * (fderiv ℝ F (τ z) a
      + Complex.I * fderiv ℝ F (τ z) (Complex.I * a)) =
    (2 : ℂ)⁻¹ * (A + Complex.I * B) * starRingEnd ℂ a
  rw [hF_a, hF_Ia, hconj]
  rw [show ((-a.im : ℝ) : ℂ) = -(a.im : ℂ) by simp]
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ### Smooth cutoffs on each chart target -/

/-- Midpoint radius between the inner and outer radii of a chart disk. -/
noncomputable def cutoffRadius (𝒟 : ChartDiskCover X) (j : Fin 𝒟.n) : ℝ :=
  (𝒟.innerRadius j + 𝒟.outerRadius j) / 2

lemma cutoffRadius_lt_outerRadius (𝒟 : ChartDiskCover X) (j : Fin 𝒟.n) :
    cutoffRadius 𝒟 j < 𝒟.outerRadius j := by
  unfold cutoffRadius
  linarith [𝒟.innerRadius_lt_outerRadius j]

lemma innerRadius_lt_cutoffRadius (𝒟 : ChartDiskCover X) (j : Fin 𝒟.n) :
    𝒟.innerRadius j < cutoffRadius 𝒟 j := by
  unfold cutoffRadius
  linarith [𝒟.innerRadius_lt_outerRadius j]

lemma cutoffRadius_pos (𝒟 : ChartDiskCover X) (j : Fin 𝒟.n) : 0 < cutoffRadius 𝒟 j :=
  lt_trans (𝒟.innerRadius_pos j) (innerRadius_lt_cutoffRadius 𝒟 j)

lemma closedBall_cutoffRadius_subset_target (𝒟 : ChartDiskCover X) (j : Fin 𝒟.n) :
    Metric.closedBall (extChartAt 𝓘(ℂ) (𝒟.center j) (𝒟.center j)) (cutoffRadius 𝒟 j) ⊆
      (extChartAt 𝓘(ℂ) (𝒟.center j)).target :=
  (Metric.closedBall_subset_closedBall (le_of_lt (cutoffRadius_lt_outerRadius 𝒟 j))).trans
    (𝒟.closedBall_outer_subset_target j)

/-- The chosen bump cutoff on the coordinate chart `j`, equal to `1` on the closed inner ball and
supported in the closed ball of radius `cutoffRadius`. -/
noncomputable def cutoffBump (𝒟 : ChartDiskCover X) (j : Fin 𝒟.n) :
    ContDiffBump (extChartAt 𝓘(ℂ) (𝒟.center j) (𝒟.center j)) where
  rIn := 𝒟.innerRadius j
  rOut := cutoffRadius 𝒟 j
  rIn_pos := 𝒟.innerRadius_pos j
  rIn_lt_rOut := innerRadius_lt_cutoffRadius 𝒟 j

/-- The complex-valued smooth cutoff on chart `j`. -/
noncomputable def cutoff (𝒟 : ChartDiskCover X) (j : Fin 𝒟.n) : ℂ → ℂ :=
  fun z => ((cutoffBump 𝒟 j z : ℝ) : ℂ)

lemma cutoff_contDiff (𝒟 : ChartDiskCover X) (j : Fin 𝒟.n) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoff 𝒟 j) := by
  exact Complex.ofRealCLM.contDiff.comp (cutoffBump 𝒟 j).contDiff

lemma cutoff_tsupport_subset (𝒟 : ChartDiskCover X) (j : Fin 𝒟.n) :
    tsupport (cutoff 𝒟 j) ⊆
      Metric.closedBall (extChartAt 𝓘(ℂ) (𝒟.center j) (𝒟.center j)) (cutoffRadius 𝒟 j) := by
  have hsub : tsupport (cutoff 𝒟 j) ⊆
      tsupport (cutoffBump 𝒟 j : ℂ → ℝ) := by
    apply closure_mono
    intro z hz
    simp only [Function.mem_support, cutoff] at hz ⊢
    intro h0
    apply hz
    rw [h0]
    simp
  refine hsub.trans ?_
  have hts : tsupport (cutoffBump 𝒟 j : ℂ → ℝ) =
      Metric.closedBall (extChartAt 𝓘(ℂ) (𝒟.center j) (𝒟.center j)) (cutoffRadius 𝒟 j) := by
    rw [(cutoffBump 𝒟 j).tsupport_eq]
    rfl
  rw [hts]

lemma cutoff_hasCompactSupport (𝒟 : ChartDiskCover X) (j : Fin 𝒟.n) :
    HasCompactSupport (cutoff 𝒟 j) := by
  refine HasCompactSupport.intro (K := Metric.closedBall
    (extChartAt 𝓘(ℂ) (𝒟.center j) (𝒟.center j)) (cutoffRadius 𝒟 j))
    (isCompact_closedBall _ _) ?_
  intro x hx
  exact image_eq_zero_of_notMem_tsupport fun hmem =>
    hx (cutoff_tsupport_subset 𝒟 j hmem)

lemma cutoff_eq_one_on_chartTarget (𝒟 : ChartDiskCover X) (j : Fin 𝒟.n) {z : ℂ}
    (hz : z ∈ chartTarget 𝒟 j) : cutoff 𝒟 j z = 1 := by
  have hb : z ∈ Metric.ball (extChartAt 𝓘(ℂ) (𝒟.center j) (𝒟.center j)) (𝒟.innerRadius j) :=
    (mem_chartTarget_iff 𝒟 j).mp hz
  have hcb : z ∈ Metric.closedBall (extChartAt 𝓘(ℂ) (𝒟.center j) (𝒟.center j))
      (cutoffBump 𝒟 j).rIn := Metric.ball_subset_closedBall hb
  have h := (cutoffBump 𝒟 j).one_of_mem_closedBall hcb
  change (((cutoffBump 𝒟 j) z : ℝ) : ℂ) = 1
  rw [h]
  simp

lemma cutoff_eq_zero_of_notMem_target (𝒟 : ChartDiskCover X) (j : Fin 𝒟.n) {z : ℂ}
    (hz : z ∉ (extChartAt 𝓘(ℂ) (𝒟.center j)).target) : cutoff 𝒟 j z = 0 := by
  have hnot : z ∉ tsupport (cutoff 𝒟 j) := by
    intro hmem
    exact hz (closedBall_cutoffRadius_subset_target 𝒟 j (cutoff_tsupport_subset 𝒟 j hmem))
  exact image_eq_zero_of_notMem_tsupport hnot

lemma cutoff_eventually_zero_of_notMem_target (𝒟 : ChartDiskCover X) (j : Fin 𝒟.n) {z : ℂ}
    (hz : z ∉ (extChartAt 𝓘(ℂ) (𝒟.center j)).target) :
    ∀ᶠ w in 𝓝 z, cutoff 𝒟 j w = 0 := by
  have hnot : z ∉ tsupport (cutoff 𝒟 j) := by
    intro hmem
    exact hz (closedBall_cutoffRadius_subset_target 𝒟 j (cutoff_tsupport_subset 𝒟 j hmem))
  filter_upwards [(isClosed_tsupport (cutoff 𝒟 j)).isOpen_compl.mem_nhds hnot] with w hw
  exact image_eq_zero_of_notMem_tsupport hw

/-! ### Chart coefficient of a local compactly supported `(0,1)` datum -/

/-- The chart-`j` coefficient of the `(0,1)`-form supported in the chart disk `k` with coordinate
coefficient `g`.  Outside the coordinate source of the transition it is set to zero. -/
noncomputable def rawCoeff (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (g : ℂ → ℂ) : ℂ → ℂ := by
  classical
  exact fun w => if w ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target ∧
      (extChartAt 𝓘(ℂ) (𝒟.center j)).symm w ∈ (extChartAt 𝓘(ℂ) (𝒟.center k)).source
    then g (chartTransition 𝒟 j k w) * starRingEnd ℂ (deriv (chartTransition 𝒟 j k) w)
    else 0

/-- The smooth compactly supported chart coefficient obtained by cutting off `rawCoeff`. -/
noncomputable def chartCoeff (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (g : ℂ → ℂ) : ℂ → ℂ :=
  fun w => cutoff 𝒟 j w * rawCoeff 𝒟 k j g w

lemma closure_innerDisk_subset_source (𝒟 : ChartDiskCover X) (k : Fin 𝒟.n) :
    closure (((𝒟.innerDisk k : Opens X) : Set X)) ⊆
      (extChartAt 𝓘(ℂ) (𝒟.center k)).source := by
  let e := extChartAt 𝓘(ℂ) (𝒟.center k)
  let K : Set X := e.symm '' Metric.closedBall (e (𝒟.center k)) (𝒟.innerRadius k)
  have hKcomp : IsCompact K := by
    refine (isCompact_closedBall _ _).image_of_continuousOn ?_
    exact (continuousOn_extChartAt_symm (I := 𝓘(ℂ)) (𝒟.center k)).mono
      (𝒟.closedBall_inner_subset_target k)
  have hsub : ((𝒟.innerDisk k : Opens X) : Set X) ⊆ K := by
    intro x hx
    obtain ⟨hxs, hxb⟩ := 𝒟.mem_innerDisk_iff.mp hx
    refine ⟨e x, ?_, ?_⟩
    · exact Metric.ball_subset_closedBall hxb
    · exact e.left_inv hxs
  have hKsrc : K ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (𝒟.closedBall_inner_subset_target k hz)
  exact (closure_minimal hsub hKcomp.isClosed).trans hKsrc

/-- Local smoothness of the raw coefficient at points of the chart target. -/
lemma rawCoeff_contDiffAt_of_mem_target {𝒟 : ChartDiskCover X} {k j : Fin 𝒟.n}
    {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgsupp : tsupport g ⊆ chartTarget 𝒟 k) {w : ℂ}
    (hw : w ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target) :
    ContDiffAt ℝ (⊤ : ℕ∞) (rawCoeff 𝒟 k j g) w := by
  classical
  by_cases hxsrc : (extChartAt 𝓘(ℂ) (𝒟.center j)).symm w ∈
      (extChartAt 𝓘(ℂ) (𝒟.center k)).source
  · -- formula branch is eventually true
    have hev : ∀ᶠ v in 𝓝 w, v ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target ∧
        (extChartAt 𝓘(ℂ) (𝒟.center j)).symm v ∈ (extChartAt 𝓘(ℂ) (𝒟.center k)).source := by
      refine Filter.inter_mem
        ((isOpen_extChartAt_target (I := 𝓘(ℂ)) (𝒟.center j)).mem_nhds hw) ?_
      exact (continuousAt_extChartAt_symm'' hw).preimage_mem_nhds
        ((isOpen_extChartAt_source (I := 𝓘(ℂ)) (𝒟.center k)).mem_nhds hxsrc)
    have hτan : AnalyticAt ℂ (chartTransition 𝒟 j k) w :=
      analyticAt_chartTransition_aux (𝒟.center k) (𝒟.center j) hw hxsrc
    have hτcd : ContDiffAt ℝ (⊤ : ℕ∞) (chartTransition 𝒟 j k) w :=
      (hτan.restrictScalars (𝕜 := ℝ)).contDiffAt
    have hdercd : ContDiffAt ℝ (⊤ : ℕ∞) (deriv (chartTransition 𝒟 j k)) w :=
      (hτan.deriv.restrictScalars (𝕜 := ℝ)).contDiffAt
    have hgcomp : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => g (chartTransition 𝒟 j k v)) w :=
      (hg.contDiffAt (x := chartTransition 𝒟 j k w)).comp w hτcd
    have hconj : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun v => starRingEnd ℂ (deriv (chartTransition 𝒟 j k) v)) w :=
      (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt).comp w hdercd
    have hprod : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun v => g (chartTransition 𝒟 j k v) *
          starRingEnd ℂ (deriv (chartTransition 𝒟 j k) v)) w :=
      hgcomp.mul hconj
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [hev] with v hv
    simp only [rawCoeff]
    rw [if_pos hv]
  · -- branch is eventually false, or `g` vanishes because the point is outside the support disk
    have hxnotcl : (extChartAt 𝓘(ℂ) (𝒟.center j)).symm w ∉
        closure (((𝒟.innerDisk k : Opens X) : Set X)) := by
      intro hcl
      exact hxsrc (closure_innerDisk_subset_source 𝒟 k hcl)
    have hevout : ∀ᶠ v in 𝓝 w,
        (extChartAt 𝓘(ℂ) (𝒟.center j)).symm v ∉
          closure (((𝒟.innerDisk k : Opens X) : Set X)) := by
      have hcont : Tendsto (extChartAt 𝓘(ℂ) (𝒟.center j)).symm (𝓝 w)
          (𝓝 ((extChartAt 𝓘(ℂ) (𝒟.center j)).symm w)) :=
        (continuousAt_extChartAt_symm'' hw).tendsto
      exact hcont.eventually
        ((isClosed_closure).isOpen_compl.mem_nhds hxnotcl)
    have hevzero : ∀ᶠ v in 𝓝 w, rawCoeff 𝒟 k j g v = 0 := by
      filter_upwards [hevout] with v hv
      by_cases hbr : v ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target ∧
          (extChartAt 𝓘(ℂ) (𝒟.center j)).symm v ∈ (extChartAt 𝓘(ℂ) (𝒟.center k)).source
      · simp only [rawCoeff]
        rw [if_pos hbr]
        have hnotV : (extChartAt 𝓘(ℂ) (𝒟.center j)).symm v ∉
            ((𝒟.innerDisk k : Opens X) : Set X) := fun h => hv (subset_closure h)
        have hnotT : chartTransition 𝒟 j k v ∉ chartTarget 𝒟 k := by
          intro hmem
          have hpre := extChartAt_symm_mem_innerDisk_of_mem_chartTarget k hmem
          have hleft : (extChartAt 𝓘(ℂ) (𝒟.center k)).symm (chartTransition 𝒟 j k v) =
              (extChartAt 𝓘(ℂ) (𝒟.center j)).symm v := by
            simp only [chartTransition]
            exact (extChartAt 𝓘(ℂ) (𝒟.center k)).left_inv hbr.2
          exact hnotV (hleft ▸ hpre)
        have hg0 : g (chartTransition 𝒟 j k v) = 0 := by
          by_contra hne
          exact hnotT (hgsupp (subset_tsupport _ hne))
        rw [hg0, zero_mul]
      · simp only [rawCoeff]
        rw [if_neg hbr]
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hevzero] with v hv
    simp [hv]

/-! ### Local compactly supported data and their chart coefficients -/

/-- The complex vector space of smooth compactly supported functions on `ℂ` whose support lies
inside the inner chart target of chart `k`. -/
noncomputable def localData (𝒟 : ChartDiskCover X) (k : Fin 𝒟.n) :
    Submodule ℂ PlanarDbarBounded.CcSmooth where
  carrier := {g | tsupport (g : ℂ → ℂ) ⊆ chartTarget 𝒟 k}
  zero_mem' := by
    have h0 : ((0 : PlanarDbarBounded.CcSmooth) : ℂ → ℂ) = 0 := rfl
    show tsupport ((0 : PlanarDbarBounded.CcSmooth) : ℂ → ℂ) ⊆ chartTarget 𝒟 k
    rw [h0]
    simp
  add_mem' := by
    intro f g hf hg
    have hf' : tsupport (f : ℂ → ℂ) ⊆ chartTarget 𝒟 k := hf
    have hg' : tsupport (g : ℂ → ℂ) ⊆ chartTarget 𝒟 k := hg
    show tsupport (((f + g : PlanarDbarBounded.CcSmooth)) : ℂ → ℂ) ⊆ chartTarget 𝒟 k
    have hsum : (((f + g : PlanarDbarBounded.CcSmooth)) : ℂ → ℂ) =
        (f : ℂ → ℂ) + (g : ℂ → ℂ) := rfl
    rw [hsum]
    exact (tsupport_add (f : ℂ → ℂ) (g : ℂ → ℂ)).trans (Set.union_subset hf' hg')
  smul_mem' := by
    intro c f hf
    have hf' : tsupport (f : ℂ → ℂ) ⊆ chartTarget 𝒟 k := hf
    show tsupport (((c • f : PlanarDbarBounded.CcSmooth)) : ℂ → ℂ) ⊆ chartTarget 𝒟 k
    have hsm : (((c • f : PlanarDbarBounded.CcSmooth)) : ℂ → ℂ) =
        c • (f : ℂ → ℂ) := rfl
    rw [hsm]
    exact (tsupport_smul_subset_right (fun _ : ℂ => c) (f : ℂ → ℂ)).trans hf'

abbrev LocalData (𝒟 : ChartDiskCover X) (k : Fin 𝒟.n) : Type := localData 𝒟 k

/-- The underlying function of a local datum. -/
def LocalData.toFun {𝒟 : ChartDiskCover X} {k : Fin 𝒟.n} (g : LocalData 𝒟 k) : ℂ → ℂ :=
  (g.1 : ℂ → ℂ)

lemma LocalData.toFun_mem {𝒟 : ChartDiskCover X} {k : Fin 𝒟.n} (g : LocalData 𝒟 k) :
    ContDiff ℝ (⊤ : ℕ∞) g.toFun ∧ HasCompactSupport g.toFun ∧
      tsupport g.toFun ⊆ chartTarget 𝒟 k := by
  refine ⟨g.1.2.1, g.1.2.2, ?_⟩
  exact g.2

lemma chartCoeff_contDiff {𝒟 : ChartDiskCover X} {k j : Fin 𝒟.n} {g : ℂ → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgsupp : tsupport g ⊆ chartTarget 𝒟 k) :
    ContDiff ℝ (⊤ : ℕ∞) (chartCoeff 𝒟 k j g) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target
  · exact (cutoff_contDiff 𝒟 j).contDiffAt.mul
      (rawCoeff_contDiffAt_of_mem_target hg hgsupp hw)
  · have hev : ∀ᶠ v in 𝓝 w, cutoff 𝒟 j v = 0 :=
      cutoff_eventually_zero_of_notMem_target 𝒟 j hw
    have hzero : chartCoeff 𝒟 k j g =ᶠ[𝓝 w] 0 := by
      filter_upwards [hev] with v hv
      simp [chartCoeff, hv]
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hzero

lemma chartCoeff_hasCompactSupport {𝒟 : ChartDiskCover X} {k j : Fin 𝒟.n} {g : ℂ → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgsupp : tsupport g ⊆ chartTarget 𝒟 k) :
    HasCompactSupport (chartCoeff 𝒟 k j g) := by
  refine HasCompactSupport.intro (K := Metric.closedBall
    (extChartAt 𝓘(ℂ) (𝒟.center j) (𝒟.center j)) (cutoffRadius 𝒟 j))
    (isCompact_closedBall _ _) ?_
  intro x hx
  have hcx : cutoff 𝒟 j x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact hx (cutoff_tsupport_subset 𝒟 j hmem)
  simp [chartCoeff, hcx]

/-- The chart coefficient of a local datum, packaged as a compactly supported smooth function. -/
noncomputable def chartCoeffCc (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (g : LocalData 𝒟 k) :
    PlanarDbarBounded.CcSmooth :=
  ⟨chartCoeff 𝒟 k j g.toFun,
    chartCoeff_contDiff g.toFun_mem.1 g.toFun_mem.2.2,
    chartCoeff_hasCompactSupport g.toFun_mem.1 g.toFun_mem.2.2⟩

@[simp] lemma chartCoeffCc_coe (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (g : LocalData 𝒟 k) :
    ((chartCoeffCc 𝒟 k j g : PlanarDbarBounded.CcSmooth) : ℂ → ℂ) =
      chartCoeff 𝒟 k j g.toFun := rfl

lemma rawCoeff_add (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (g h : ℂ → ℂ) :
    rawCoeff 𝒟 k j (g + h) = rawCoeff 𝒟 k j g + rawCoeff 𝒟 k j h := by
  classical
  funext w
  unfold rawCoeff
  simp only [Pi.add_apply]
  by_cases hbr : w ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target ∧
      (extChartAt 𝓘(ℂ) (𝒟.center j)).symm w ∈ (extChartAt 𝓘(ℂ) (𝒟.center k)).source
  · rw [if_pos hbr, if_pos hbr, if_pos hbr]
    ring
  · rw [if_neg hbr, if_neg hbr, if_neg hbr]
    simp

lemma rawCoeff_smul (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (c : ℂ) (g : ℂ → ℂ) :
    rawCoeff 𝒟 k j (c • g) = c • rawCoeff 𝒟 k j g := by
  classical
  funext w
  unfold rawCoeff
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hbr : w ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target ∧
      (extChartAt 𝓘(ℂ) (𝒟.center j)).symm w ∈ (extChartAt 𝓘(ℂ) (𝒟.center k)).source
  · rw [if_pos hbr, if_pos hbr]
    ring
  · rw [if_neg hbr, if_neg hbr]
    simp

lemma chartCoeff_add (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (g h : LocalData 𝒟 k) :
    chartCoeff 𝒟 k j (g.toFun + h.toFun) =
      chartCoeff 𝒟 k j g.toFun + chartCoeff 𝒟 k j h.toFun := by
  funext w
  simp only [chartCoeff, rawCoeff_add, Pi.add_apply, mul_add]

lemma chartCoeff_smul (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (c : ℂ) (g : LocalData 𝒟 k) :
    chartCoeff 𝒟 k j (c • g.toFun) = c • chartCoeff 𝒟 k j g.toFun := by
  funext w
  simp only [chartCoeff, rawCoeff_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The chart coefficient as a complex-linear map into the compactly supported smooth space. -/
noncomputable def chartCoeffLinear (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) :
    LocalData 𝒟 k →ₗ[ℂ] PlanarDbarBounded.CcSmooth where
  toFun := chartCoeffCc 𝒟 k j
  map_add' g h := by
    apply Subtype.ext
    funext w
    exact congrFun (chartCoeff_add 𝒟 k j g h) w
  map_smul' c g := by
    apply Subtype.ext
    funext w
    exact congrFun (chartCoeff_smul 𝒟 k j c g) w

/-! ### Transition law for chart coefficients -/

lemma chartTransition_self_eventuallyEq (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) {z : ℂ}
    (hz : z ∈ (extChartAt 𝓘(ℂ) (𝒟.center i)).target) :
    chartTransition 𝒟 i i =ᶠ[𝓝 z] id := by
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  have h1 : ∀ᶠ w in 𝓝 z, w ∈ e.target :=
    (isOpen_extChartAt_target (I := 𝓘(ℂ)) (𝒟.center i)).mem_nhds hz
  filter_upwards [h1] with w hw
  simp only [chartTransition, id_eq]
  exact e.right_inv hw

lemma deriv_chartTransition_self (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) {z : ℂ}
    (hz : z ∈ (extChartAt 𝓘(ℂ) (𝒟.center i)).target) :
    deriv (chartTransition 𝒟 i i) z = 1 := by
  have h := (chartTransition_self_eventuallyEq 𝒟 i hz).deriv_eq
  rw [h]
  simp

lemma chartTransition_comp {𝒟 : ChartDiskCover X} {i j k : Fin 𝒟.n} {z : ℂ}
    (hz : z ∈ chartOverlap 𝒟 i j) :
    chartTransition 𝒟 i k z = chartTransition 𝒟 j k (chartTransition 𝒟 i j z) := by
  let ei := extChartAt 𝓘(ℂ) (𝒟.center i)
  let ej := extChartAt 𝓘(ℂ) (𝒟.center j)
  let ek := extChartAt 𝓘(ℂ) (𝒟.center k)
  have hzT : z ∈ ei.target := chartTarget_subset_target i hz.1
  have hxj : ei.symm z ∈ ((𝒟.innerDisk j : Opens X) : Set X) :=
    chartOverlap_symm_mem_innerDisk_right hz
  have hxjsrc : ei.symm z ∈ ej.source := 𝒟.inner_subset_chart_source j hxj
  have hej : ej (ei.symm z) ∈ ej.target := ej.map_source hxjsrc
  simp only [chartTransition]
  rw [ej.left_inv hxjsrc]

lemma chartTransition_comp_eventuallyEq {𝒟 : ChartDiskCover X} {i j k : Fin 𝒟.n} {z : ℂ}
    (hz : z ∈ chartOverlap 𝒟 i j) :
    chartTransition 𝒟 i k =ᶠ[𝓝 z] chartTransition 𝒟 j k ∘ chartTransition 𝒟 i j := by
  filter_upwards [eventually_mem_chartOverlap (𝒟 := 𝒟) (i := i) (j := j) hz] with w hw
  simp only [Function.comp_apply]
  exact chartTransition_comp hw

lemma deriv_chartTransition_comp {𝒟 : ChartDiskCover X} {i j k : Fin 𝒟.n} {z : ℂ}
    (hz : z ∈ chartOverlap 𝒟 i j)
    (hxsrc : (extChartAt 𝓘(ℂ) (𝒟.center i)).symm z ∈
      (extChartAt 𝓘(ℂ) (𝒟.center k)).source) :
    deriv (chartTransition 𝒟 i k) z =
      deriv (chartTransition 𝒟 j k) (chartTransition 𝒟 i j z) *
        deriv (chartTransition 𝒟 i j) z := by
  let ei := extChartAt 𝓘(ℂ) (𝒟.center i)
  let ej := extChartAt 𝓘(ℂ) (𝒟.center j)
  have hzT : z ∈ ei.target := chartTarget_subset_target i hz.1
  have hxjsrc : ei.symm z ∈ ej.source :=
    𝒟.inner_subset_chart_source j (chartOverlap_symm_mem_innerDisk_right hz)
  have hτij : AnalyticAt ℂ (chartTransition 𝒟 i j) z := analyticAt_chartTransition i j hz
  have hτjk : AnalyticAt ℂ (chartTransition 𝒟 j k) (chartTransition 𝒟 i j z) :=
    analyticAt_chartTransition_aux (𝒟.center k) (𝒟.center j)
      (chartTarget_subset_target j (chartTransition_mem_chartTarget i j hz))
      (by
        have hleft : ej.symm (chartTransition 𝒟 i j z) = ei.symm z := by
          simp only [chartTransition]
          exact ej.left_inv hxjsrc
        rw [hleft]
        exact hxsrc)
  have heq := chartTransition_comp_eventuallyEq (𝒟 := 𝒟) (i := i) (j := j) (k := k) hz
  rw [heq.deriv_eq]
  rw [deriv_comp z hτjk.differentiableAt hτij.differentiableAt]

/-- The chart-image description of an overlap. -/
lemma chartImage_innerInter_eq_chartOverlap (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n) :
    chartImage (𝒟.center i) ((𝒟.innerDisk i ⊓ 𝒟.innerDisk j : Opens X)) =
      chartOverlap 𝒟 i j := by
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxsrc : x ∈ e.source := 𝒟.inner_subset_chart_source i hx.1
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    change e.symm (e x) ∈ ((𝒟.innerDisk j : Opens X) : Set X)
    rw [e.left_inv hxsrc]
    exact hx.2
  · rintro ⟨hzT, hzj⟩
    have hzt : z ∈ e.target := chartTarget_subset_target i hzT
    have hzV : e.symm z ∈ ((𝒟.innerDisk i : Opens X) : Set X) :=
      extChartAt_symm_mem_innerDisk_of_mem_chartTarget i hzT
    refine ⟨e.symm z, ⟨hzV, hzj⟩, ?_⟩
    exact e.right_inv hzt

lemma isOpen_chartOverlap (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n) :
    IsOpen (chartOverlap 𝒟 i j) := by
  rw [← chartImage_innerInter_eq_chartOverlap 𝒟 i j]
  exact isOpen_chartImage (𝒟.center i)
    (fun x hx => 𝒟.inner_subset_chart_source i hx.1)

lemma chartOverlap_subset_target_left (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n) :
    chartOverlap 𝒟 i j ⊆ (extChartAt 𝓘(ℂ) (𝒟.center i)).target :=
  fun z hz => chartTarget_subset_target (𝒟 := 𝒟) i hz.1

lemma chartCoeff_tsupport_subset (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (g : ℂ → ℂ) :
    tsupport (chartCoeff 𝒟 k j g) ⊆
      Metric.closedBall (extChartAt 𝓘(ℂ) (𝒟.center j) (𝒟.center j)) (cutoffRadius 𝒟 j) := by
  have hsub : tsupport (chartCoeff 𝒟 k j g) ⊆ tsupport (cutoff 𝒟 j) := by
    apply closure_mono
    intro z hz
    simp only [Function.mem_support, chartCoeff] at hz ⊢
    intro h0
    apply hz
    rw [h0, zero_mul]
  exact hsub.trans (cutoff_tsupport_subset 𝒟 j)

lemma chartCoeff_self (𝒟 : ChartDiskCover X) (k : Fin 𝒟.n) {g : ℂ → ℂ}
    (hgsupp : tsupport g ⊆ chartTarget 𝒟 k) :
    chartCoeff 𝒟 k k g = g := by
  classical
  funext z
  by_cases hzt : z ∈ (extChartAt 𝓘(ℂ) (𝒟.center k)).target
  · have hxsrc : (extChartAt 𝓘(ℂ) (𝒟.center k)).symm z ∈
        (extChartAt 𝓘(ℂ) (𝒟.center k)).source :=
      (extChartAt 𝓘(ℂ) (𝒟.center k)).map_target hzt
    have hbr : z ∈ (extChartAt 𝓘(ℂ) (𝒟.center k)).target ∧
        (extChartAt 𝓘(ℂ) (𝒟.center k)).symm z ∈
          (extChartAt 𝓘(ℂ) (𝒟.center k)).source := ⟨hzt, hxsrc⟩
    have hτval : chartTransition 𝒟 k k z = z := by
      simp only [chartTransition]
      exact (extChartAt 𝓘(ℂ) (𝒟.center k)).right_inv hzt
    have hder : deriv (chartTransition 𝒟 k k) z = 1 :=
      deriv_chartTransition_self 𝒟 k hzt
    have hraw : rawCoeff 𝒟 k k g z = g z := by
      unfold rawCoeff
      rw [if_pos hbr]
      simp [hτval, hder]
    simp only [chartCoeff, hraw]
    by_cases hzc : z ∈ chartTarget 𝒟 k
    · rw [cutoff_eq_one_on_chartTarget 𝒟 k hzc, one_mul]
    · have hg0 : g z = 0 := by
        by_contra hne
        exact hzc (hgsupp (subset_tsupport _ hne))
      rw [hg0, mul_zero]
  · have hg0 : g z = 0 := by
      by_contra hne
      have hmem : z ∈ chartTarget 𝒟 k := hgsupp (subset_tsupport _ hne)
      exact hzt (chartTarget_subset_target k hmem)
    have hcut : cutoff 𝒟 k z = 0 := cutoff_eq_zero_of_notMem_target 𝒟 k hzt
    simp [chartCoeff, hcut, hg0]

/-- Transition law for the chart coefficients of a local datum. -/
lemma chartCoeff_transition (𝒟 : ChartDiskCover X) (k i j : Fin 𝒟.n) (g : LocalData 𝒟 k)
    {z : ℂ} (hz : z ∈ chartOverlap 𝒟 i j) :
    chartCoeff 𝒟 k i g.toFun z =
      chartCoeff 𝒟 k j g.toFun (chartTransition 𝒟 i j z) *
        starRingEnd ℂ (deriv (chartTransition 𝒟 i j) z) := by
  classical
  have hzi : z ∈ chartTarget 𝒟 i := chartOverlap_mem_chartTarget_left hz
  have hτz : chartTransition 𝒟 i j z ∈ chartTarget 𝒟 j :=
    chartTransition_mem_chartTarget i j hz
  have hcuti : cutoff 𝒟 i z = 1 := cutoff_eq_one_on_chartTarget 𝒟 i hzi
  have hcutj : cutoff 𝒟 j (chartTransition 𝒟 i j z) = 1 :=
    cutoff_eq_one_on_chartTarget 𝒟 j hτz
  have hzti : z ∈ (extChartAt 𝓘(ℂ) (𝒟.center i)).target :=
    chartTarget_subset_target i hzi
  have hztj : chartTransition 𝒟 i j z ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target :=
    chartTarget_subset_target j hτz
  have hxleft : (extChartAt 𝓘(ℂ) (𝒟.center j)).symm (chartTransition 𝒟 i j z) =
      (extChartAt 𝓘(ℂ) (𝒟.center i)).symm z := by
    simp only [chartTransition]
    exact (extChartAt 𝓘(ℂ) (𝒟.center j)).left_inv
      (𝒟.inner_subset_chart_source j (chartOverlap_symm_mem_innerDisk_right hz))
  by_cases hxsrc : (extChartAt 𝓘(ℂ) (𝒟.center i)).symm z ∈
      (extChartAt 𝓘(ℂ) (𝒟.center k)).source
  · have hxsrcj : (extChartAt 𝓘(ℂ) (𝒟.center j)).symm (chartTransition 𝒟 i j z) ∈
        (extChartAt 𝓘(ℂ) (𝒟.center k)).source := by rwa [hxleft]
    have hbri : z ∈ (extChartAt 𝓘(ℂ) (𝒟.center i)).target ∧
        (extChartAt 𝓘(ℂ) (𝒟.center i)).symm z ∈
          (extChartAt 𝓘(ℂ) (𝒟.center k)).source := ⟨hzti, hxsrc⟩
    have hbrj : chartTransition 𝒟 i j z ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target ∧
        (extChartAt 𝓘(ℂ) (𝒟.center j)).symm (chartTransition 𝒟 i j z) ∈
          (extChartAt 𝓘(ℂ) (𝒟.center k)).source := ⟨hztj, hxsrcj⟩
    simp only [chartCoeff, hcuti, hcutj, one_mul]
    unfold rawCoeff
    rw [if_pos hbri, if_pos hbrj]
    have hcomp := chartTransition_comp (𝒟 := 𝒟) (i := i) (j := j) (k := k) hz
    have hder := deriv_chartTransition_comp (𝒟 := 𝒟) (i := i) (j := j) (k := k) hz hxsrc
    rw [hcomp, hder, map_mul]
    ring
  · have hxsrcj : (extChartAt 𝓘(ℂ) (𝒟.center j)).symm (chartTransition 𝒟 i j z) ∉
        (extChartAt 𝓘(ℂ) (𝒟.center k)).source := by rwa [hxleft]
    have hbri : ¬ (z ∈ (extChartAt 𝓘(ℂ) (𝒟.center i)).target ∧
        (extChartAt 𝓘(ℂ) (𝒟.center i)).symm z ∈
          (extChartAt 𝓘(ℂ) (𝒟.center k)).source) := fun h => hxsrc h.2
    have hbrj : ¬ (chartTransition 𝒟 i j z ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target ∧
        (extChartAt 𝓘(ℂ) (𝒟.center j)).symm (chartTransition 𝒟 i j z) ∈
          (extChartAt 𝓘(ℂ) (𝒟.center k)).source) := fun h => hxsrcj h.2
    simp only [chartCoeff, hcuti, hcutj, one_mul]
    unfold rawCoeff
    rw [if_neg hbri, if_neg hbrj]
    simp

/-! ### The local ∂̄-solution operator and holomorphic cocycle -/

/-- The chart-`j` local solution of a datum supported in chart `k`. -/
noncomputable def localSolutionLinear (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) :
    LocalData 𝒟 k →ₗ[ℂ] (ℂ → ℂ) :=
  PlanarDbarBounded.compactSupportSolution.comp (chartCoeffLinear 𝒟 k j)

/-- The chart-`j` local solution of a datum supported in chart `k`. -/
noncomputable def localSolution (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (g : LocalData 𝒟 k) :
    ℂ → ℂ :=
  localSolutionLinear 𝒟 k j g

@[simp] lemma localSolution_apply (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (g : LocalData 𝒟 k) :
    localSolution 𝒟 k j g =
      PlanarDbarBounded.compactSupportSolution (chartCoeffLinear 𝒟 k j g) := rfl

@[simp] lemma localSolution_add (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (g h : LocalData 𝒟 k) :
    localSolution 𝒟 k j (g + h) = localSolution 𝒟 k j g + localSolution 𝒟 k j h := by
  simpa [localSolution] using map_add (localSolutionLinear 𝒟 k j) g h

@[simp] lemma localSolution_smul (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (c : ℂ)
    (g : LocalData 𝒟 k) :
    localSolution 𝒟 k j (c • g) = c • localSolution 𝒟 k j g := by
  simpa [localSolution] using map_smul (localSolutionLinear 𝒟 k j) c g

lemma localSolution_contDiff (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (g : LocalData 𝒟 k) :
    ContDiff ℝ (⊤ : ℕ∞) (localSolution 𝒟 k j g) := by
  rw [localSolution_apply]
  exact PlanarDbarBounded.compactSupportSolution_contDiff (chartCoeffLinear 𝒟 k j g)

lemma localSolution_dbar (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (g : LocalData 𝒟 k) (z : ℂ) :
    PlanarDbarDisk.dbar (localSolution 𝒟 k j g) z = chartCoeff 𝒟 k j g.toFun z := by
  rw [localSolution_apply]
  have h := PlanarDbarBounded.compactSupportSolution_dbar (chartCoeffLinear 𝒟 k j g) z
  simpa [chartCoeffLinear, chartCoeffCc_coe] using h

lemma localSolution_bdd (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (g : LocalData 𝒟 k) :
    ∃ C : ℝ, ∀ z : ℂ, ‖localSolution 𝒟 k j g z‖ ≤ C := by
  obtain ⟨C, hCnonneg, hC⟩ := PlanarDbarBounded.exists_bound_compactSupportSolution
    (K := Metric.closedBall (extChartAt 𝓘(ℂ) (𝒟.center j) (𝒟.center j))
      (cutoffRadius 𝒟 j)) (isCompact_closedBall _ _)
  refine ⟨C * PlanarDbarBounded.supNorm
      ((chartCoeffLinear 𝒟 k j g : PlanarDbarBounded.CcSmooth) : ℂ → ℂ), fun z => ?_⟩
  have hsub : tsupport ((chartCoeffLinear 𝒟 k j g : PlanarDbarBounded.CcSmooth) : ℂ → ℂ) ⊆
      Metric.closedBall (extChartAt 𝓘(ℂ) (𝒟.center j) (𝒟.center j))
        (cutoffRadius 𝒟 j) := by
    simpa [chartCoeffLinear, chartCoeffCc_coe] using
      chartCoeff_tsupport_subset 𝒟 k j g.toFun
  have h := hC (chartCoeffLinear 𝒟 k j g) hsub z
  simpa [localSolution, localSolutionLinear] using h

lemma dbar_congr_of_eventuallyEq {f g : ℂ → ℂ} {z : ℂ}
    (h : f =ᶠ[𝓝 z] g) :
    PlanarDbarDisk.dbar f z = PlanarDbarDisk.dbar g z := by
  simp only [PlanarDbarDisk.dbar]
  rw [h.fderiv_eq]

/-- The local cocycle reading `v_j - v_i` in chart `i`, extended by zero off the overlap. -/
noncomputable def cocyclePlanar (𝒟 : ChartDiskCover X) (k i j : Fin 𝒟.n) (g : LocalData 𝒟 k) :
    ℂ → ℂ := by
  classical
  exact fun z => if z ∈ chartOverlap 𝒟 i j then
    localSolution 𝒟 k j g (chartTransition 𝒟 i j z) - localSolution 𝒟 k i g z else 0

lemma cocyclePlanar_apply_of_mem (𝒟 : ChartDiskCover X) (k i j : Fin 𝒟.n)
    (g : LocalData 𝒟 k) {z : ℂ} (hz : z ∈ chartOverlap 𝒟 i j) :
    cocyclePlanar 𝒟 k i j g z =
      localSolution 𝒟 k j g (chartTransition 𝒟 i j z) - localSolution 𝒟 k i g z := by
  classical
  simp [cocyclePlanar, hz]

lemma cocyclePlanar_apply_of_notMem (𝒟 : ChartDiskCover X) (k i j : Fin 𝒟.n)
    (g : LocalData 𝒟 k) {z : ℂ} (hz : z ∉ chartOverlap 𝒟 i j) :
    cocyclePlanar 𝒟 k i j g z = 0 := by
  classical
  simp [cocyclePlanar, hz]

lemma localSolution_differentiableAt_real (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n)
    (g : LocalData 𝒟 k) (z : ℂ) :
    DifferentiableAt ℝ (localSolution 𝒟 k j g) z :=
  (localSolution_contDiff 𝒟 k j g).differentiable (by norm_num) z

lemma cocyclePlanar_formula_differentiableAt_real (𝒟 : ChartDiskCover X) (k i j : Fin 𝒟.n)
    (g : LocalData 𝒟 k) {z : ℂ} (hz : z ∈ chartOverlap 𝒟 i j) :
    DifferentiableAt ℝ
      (fun w => localSolution 𝒟 k j g (chartTransition 𝒟 i j w) -
        localSolution 𝒟 k i g w) z := by
  have hτ : DifferentiableAt ℂ (chartTransition 𝒟 i j) z :=
    (analyticAt_chartTransition (𝒟 := 𝒟) i j hz).differentiableAt
  have hτR : DifferentiableAt ℝ (chartTransition 𝒟 i j) z :=
    (differentiableAt_complex_iff_differentiableAt_real.mp hτ).1
  have hcomp : DifferentiableAt ℝ
      (fun w => localSolution 𝒟 k j g (chartTransition 𝒟 i j w)) z :=
    (localSolution_differentiableAt_real 𝒟 k j g
      (chartTransition 𝒟 i j z)).comp z hτR
  exact hcomp.sub (localSolution_differentiableAt_real 𝒟 k i g z)

lemma dbar_cocyclePlanar_formula (𝒟 : ChartDiskCover X) (k i j : Fin 𝒟.n)
    (g : LocalData 𝒟 k) {z : ℂ} (hz : z ∈ chartOverlap 𝒟 i j) :
    PlanarDbarDisk.dbar
      (fun w => localSolution 𝒟 k j g (chartTransition 𝒟 i j w) -
        localSolution 𝒟 k i g w) z = 0 := by
  have hτ : DifferentiableAt ℂ (chartTransition 𝒟 i j) z :=
    (analyticAt_chartTransition (𝒟 := 𝒟) i j hz).differentiableAt
  have hτR : DifferentiableAt ℝ (chartTransition 𝒟 i j) z :=
    (differentiableAt_complex_iff_differentiableAt_real.mp hτ).1
  have hcomp : DifferentiableAt ℝ
      (fun w => localSolution 𝒟 k j g (chartTransition 𝒟 i j w)) z :=
    (localSolution_differentiableAt_real 𝒟 k j g
      (chartTransition 𝒟 i j z)).comp z hτR
  rw [PlanarDbarOpenDisk.dbar_sub hcomp (localSolution_differentiableAt_real 𝒟 k i g z)]
  rw [dbar_comp_analytic (localSolution_differentiableAt_real 𝒟 k j g
    (chartTransition 𝒟 i j z)) hτ]
  rw [localSolution_dbar, localSolution_dbar]
  rw [← chartCoeff_transition (𝒟 := 𝒟) k i j g hz]
  ring

lemma cocyclePlanar_differentiableAt_complex (𝒟 : ChartDiskCover X) (k i j : Fin 𝒟.n)
    (g : LocalData 𝒟 k) {z : ℂ} (hz : z ∈ chartOverlap 𝒟 i j) :
    DifferentiableAt ℂ (cocyclePlanar 𝒟 k i j g) z := by
  let F : ℂ → ℂ := fun w => localSolution 𝒟 k j g (chartTransition 𝒟 i j w) -
    localSolution 𝒟 k i g w
  have hev : cocyclePlanar 𝒟 k i j g =ᶠ[𝓝 z] F := by
    filter_upwards [eventually_mem_chartOverlap (𝒟 := 𝒟) (i := i) (j := j) hz] with w hw
    exact cocyclePlanar_apply_of_mem 𝒟 k i j g hw
  have hdiffF : DifferentiableAt ℝ F z :=
    cocyclePlanar_formula_differentiableAt_real 𝒟 k i j g hz
  have hdiff : DifferentiableAt ℝ (cocyclePlanar 𝒟 k i j g) z :=
    hdiffF.congr_of_eventuallyEq hev
  have hdbar : PlanarDbarDisk.dbar (cocyclePlanar 𝒟 k i j g) z = 0 := by
    rw [dbar_congr_of_eventuallyEq hev]
    exact dbar_cocyclePlanar_formula 𝒟 k i j g hz
  exact PlanarCousin.differentiableAt_of_dbar_eq_zero_local hdiff hdbar

lemma cocyclePlanar_analyticOn (𝒟 : ChartDiskCover X) (k i j : Fin 𝒟.n)
    (g : LocalData 𝒟 k) :
    AnalyticOn ℂ (cocyclePlanar 𝒟 k i j g) (chartOverlap 𝒟 i j) := by
  have hdiff : DifferentiableOn ℂ (cocyclePlanar 𝒟 k i j g) (chartOverlap 𝒟 i j) :=
    fun z hz => (cocyclePlanar_differentiableAt_complex 𝒟 k i j g hz).differentiableWithinAt
  exact hdiff.analyticOn (isOpen_chartOverlap 𝒟 i j)

lemma cocyclePlanar_mem_BddHol (𝒟 : ChartDiskCover X) (k i j : Fin 𝒟.n)
    (g : LocalData 𝒟 k) :
    cocyclePlanar 𝒟 k i j g ∈
      BddHolCarrier (chartImage (𝒟.center i) ((𝒟.innerDisk i ⊓ 𝒟.innerDisk j : Opens X))) := by
  rw [chartImage_innerInter_eq_chartOverlap 𝒟 i j]
  refine ⟨cocyclePlanar_analyticOn 𝒟 k i j g, ?_, ?_⟩
  · intro z hz
    exact cocyclePlanar_apply_of_notMem 𝒟 k i j g hz
  · obtain ⟨Ci, hCi⟩ := localSolution_bdd 𝒟 k i g
    obtain ⟨Cj, hCj⟩ := localSolution_bdd 𝒟 k j g
    refine ⟨Ci + Cj, fun z hz => ?_⟩
    rw [cocyclePlanar_apply_of_mem 𝒟 k i j g hz]
    calc ‖localSolution 𝒟 k j g (chartTransition 𝒟 i j z) - localSolution 𝒟 k i g z‖
        ≤ ‖localSolution 𝒟 k j g (chartTransition 𝒟 i j z)‖ +
            ‖localSolution 𝒟 k i g z‖ := norm_sub_le _ _
      _ ≤ Cj + Ci := add_le_add (hCj _) (hCi _)
      _ = Ci + Cj := by ring

/-- The bounded holomorphic cocycle component `c_ij = v_j - v_i` on the inner overlap. -/
noncomputable def cocycleComponent (𝒟 : ChartDiskCover X) (k i j : Fin 𝒟.n)
    (g : LocalData 𝒟 k) : BddHolo (X := X) (𝒟.innerDisk i ⊓ 𝒟.innerDisk j) :=
  ofPlanar (𝒟.center i)
    (by
      rintro x ⟨hxi, _⟩
      exact 𝒟.inner_subset_chart_source i hxi)
    ⟨cocyclePlanar 𝒟 k i j g, cocyclePlanar_mem_BddHol 𝒟 k i j g⟩

lemma cocycleComponent_apply (𝒟 : ChartDiskCover X) (k i j : Fin 𝒟.n)
    (g : LocalData 𝒟 k)
    (x : (𝒟.innerDisk i ⊓ 𝒟.innerDisk j : Opens X)) :
    ((cocycleComponent 𝒟 k i j g).1.1 x) =
      cocyclePlanar 𝒟 k i j g (extChartAt 𝓘(ℂ) (𝒟.center i) x) := rfl

lemma cocycleComponent_apply_sub (𝒟 : ChartDiskCover X) (k i j : Fin 𝒟.n)
    (g : LocalData 𝒟 k)
    (x : (𝒟.innerDisk i ⊓ 𝒟.innerDisk j : Opens X)) :
    ((cocycleComponent 𝒟 k i j g).1.1 x) =
      localSolution 𝒟 k j g (extChartAt 𝓘(ℂ) (𝒟.center j) x) -
        localSolution 𝒟 k i g (extChartAt 𝓘(ℂ) (𝒟.center i) x) := by
  rw [cocycleComponent_apply]
  have hxsrc : (x : X) ∈ (extChartAt 𝓘(ℂ) (𝒟.center i)).source :=
    𝒟.inner_subset_chart_source i x.2.1
  have hz : extChartAt 𝓘(ℂ) (𝒟.center i) (x : X) ∈ chartOverlap 𝒟 i j := by
    refine ⟨⟨(x : X), x.2.1, rfl⟩, ?_⟩
    change (extChartAt 𝓘(ℂ) (𝒟.center i)).symm
      (extChartAt 𝓘(ℂ) (𝒟.center i) (x : X)) ∈ ((𝒟.innerDisk j : Opens X) : Set X)
    rw [(extChartAt 𝓘(ℂ) (𝒟.center i)).left_inv hxsrc]
    exact x.2.2
  rw [cocyclePlanar_apply_of_mem 𝒟 k i j g hz]
  have hτ : chartTransition 𝒟 i j (extChartAt 𝓘(ℂ) (𝒟.center i) (x : X)) =
      extChartAt 𝓘(ℂ) (𝒟.center j) (x : X) := by
    simp only [chartTransition]
    rw [(extChartAt 𝓘(ℂ) (𝒟.center i)).left_inv hxsrc]
  rw [hτ]

/-! ### The holomorphic Čech cocycle and its linearity -/

@[simp] lemma bddHolo_zero_apply {U : Opens X} (x : U) :
    ((0 : BddHolo (X := X) U).1.1 x) = 0 := rfl

@[simp] lemma bddHolo_value_sub {U : Opens X} (f g : BddHolo (X := X) U) (x : U) :
    ((f - g).1.1 x) = f.1.1 x - g.1.1 x := rfl

@[simp] lemma bddHolo_value_add {U : Opens X} (f g : BddHolo (X := X) U) (x : U) :
    ((f + g).1.1 x) = f.1.1 x + g.1.1 x := rfl

@[simp] lemma bddHolo_value_smul {U : Opens X} (c : ℂ) (f : BddHolo (X := X) U) (x : U) :
    ((c • f).1.1 x) = c * f.1.1 x := rfl

@[simp] lemma bddHolo_restrict_apply_value {U V : Opens X} (h : V ≤ U)
    (f : BddHolo (X := X) U) (x : ↥(V : Set X)) :
    ((BddHolo.restrict h f).1.1 x) = f.1.1 ⟨x.1, h x.2⟩ := rfl

lemma cocycleComponent_add (𝒟 : ChartDiskCover X) (k i j : Fin 𝒟.n)
    (g h : LocalData 𝒟 k) :
    cocycleComponent 𝒟 k i j (g + h) =
      cocycleComponent 𝒟 k i j g + cocycleComponent 𝒟 k i j h := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change ((cocycleComponent 𝒟 k i j (g + h)).1.1 x) =
    ((cocycleComponent 𝒟 k i j g).1.1 x) + ((cocycleComponent 𝒟 k i j h).1.1 x)
  rw [cocycleComponent_apply_sub, cocycleComponent_apply_sub,
    cocycleComponent_apply_sub]
  simp only [localSolution_add, Pi.add_apply]
  ring

lemma cocycleComponent_smul (𝒟 : ChartDiskCover X) (k i j : Fin 𝒟.n)
    (c : ℂ) (g : LocalData 𝒟 k) :
    cocycleComponent 𝒟 k i j (c • g) =
      c • cocycleComponent 𝒟 k i j g := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change ((cocycleComponent 𝒟 k i j (c • g)).1.1 x) =
    c * ((cocycleComponent 𝒟 k i j g).1.1 x)
  rw [cocycleComponent_apply_sub, cocycleComponent_apply_sub]
  simp only [localSolution_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The bounded holomorphic Čech `1`-cocycle associated to a local datum. -/
noncomputable def localCocycle (𝒟 : ChartDiskCover X) (k : Fin 𝒟.n)
    (g : LocalData 𝒟 k) : Z1Bdd 𝒟 :=
  ⟨fun i j => cocycleComponent 𝒟 k i j g, by
    show bddDelta1 𝒟.innerDisk (fun i j => cocycleComponent 𝒟 k i j g) = 0
    funext i j l
    apply Subtype.ext
    apply Subtype.ext
    funext x
    rw [bddDelta1_eval_at 𝒟.innerDisk (fun i j => cocycleComponent 𝒟 k i j g) i j l x]
    -- evaluate the three cocycle components at the restriction points
    have hxij : x.1 ∈ (𝒟.innerDisk i ⊓ 𝒟.innerDisk j : Opens X) :=
      (Opens.mem_inf.mp x.2).1
    have hxl : x.1 ∈ 𝒟.innerDisk l := (Opens.mem_inf.mp x.2).2
    have hxi : x.1 ∈ 𝒟.innerDisk i := (Opens.mem_inf.mp hxij).1
    have hxj : x.1 ∈ 𝒟.innerDisk j := (Opens.mem_inf.mp hxij).2
    have hjl := cocycleComponent_apply_sub 𝒟 k j l g
      ⟨x.1, Opens.mem_inf.mpr ⟨hxj, hxl⟩⟩
    have hil := cocycleComponent_apply_sub 𝒟 k i l g
      ⟨x.1, Opens.mem_inf.mpr ⟨hxi, hxl⟩⟩
    have hij := cocycleComponent_apply_sub 𝒟 k i j g
      ⟨x.1, Opens.mem_inf.mpr ⟨hxi, hxj⟩⟩
    rw [hjl, hil, hij]
    ring_nf
    rfl⟩

/-- The class of a local datum in `Ȟ¹_bdd`. -/
noncomputable def localClass (𝒟 : ChartDiskCover X) (k : Fin 𝒟.n)
    (g : LocalData 𝒟 k) : H1Bdd 𝒟 :=
  h1BddMk 𝒟 (localCocycle 𝒟 k g)

/-- The local cocycle map is complex-linear into `Z¹_bdd`. -/
noncomputable def localCocycleLinear (𝒟 : ChartDiskCover X) (k : Fin 𝒟.n) :
    LocalData 𝒟 k →ₗ[ℂ] Z1Bdd 𝒟 where
  toFun := localCocycle 𝒟 k
  map_add' g h := by
    apply Subtype.ext
    funext i j
    exact cocycleComponent_add 𝒟 k i j g h
  map_smul' c g := by
    apply Subtype.ext
    funext i j
    exact cocycleComponent_smul 𝒟 k i j c g

/-- The local class map is complex-linear into `Ȟ¹_bdd`. -/
noncomputable def localH1Linear (𝒟 : ChartDiskCover X) (k : Fin 𝒟.n) :
    LocalData 𝒟 k →ₗ[ℂ] H1Bdd 𝒟 :=
  (Submodule.mkQ (LinearMap.range (deltaBdd 𝒟).toLinearMap)).comp (localCocycleLinear 𝒟 k)

@[simp] lemma localH1Linear_apply (𝒟 : ChartDiskCover X) (k : Fin 𝒟.n)
    (g : LocalData 𝒟 k) :
    localH1Linear 𝒟 k g = localClass 𝒟 k g := rfl

/-! ### `∂̄`-closedness of the local complex and the lift of a local datum -/

lemma contDiff_dbar (𝒟 : ChartDiskCover X) {g : ℂ → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (PlanarDbarDisk.dbar g) := by
  have hD : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × ℂ => (fderiv ℝ g p.1) p.2) :=
    hg.contDiff_fderiv_apply (m := (⊤ : ℕ∞)) (by simp)
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun z => (fderiv ℝ g z) 1) :=
    hD.comp (contDiff_id.prodMk contDiff_const)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z => (fderiv ℝ g z) Complex.I) :=
    hD.comp (contDiff_id.prodMk contDiff_const)
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun z =>
      (2 : ℂ)⁻¹ * ((fderiv ℝ g z) 1 + Complex.I * (fderiv ℝ g z) Complex.I)) :=
    contDiff_const.mul (h1.add (contDiff_const.mul h2))
  convert h3 using 1
  funext z
  simp [PlanarDbarDisk.dbar]

lemma tsupport_dbar_subset (g : ℂ → ℂ) :
    tsupport (PlanarDbarDisk.dbar g) ⊆ tsupport g := by
  have hsupp : Function.support (PlanarDbarDisk.dbar g) ⊆ tsupport g := by
    intro z hz
    by_contra hznot
    have hzero : g =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hznot] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    have hfd : fderiv ℝ g z = fderiv ℝ (0 : ℂ → ℂ) z := hzero.fderiv_eq
    have hdb0 : PlanarDbarDisk.dbar g z = 0 := by
      simp [PlanarDbarDisk.dbar, hfd]
    exact hz hdb0
  exact closure_minimal hsupp (isClosed_tsupport g)

/-- The local datum `∂̄ φ` of a compactly supported smooth function in chart `k`. -/
noncomputable def dbarData (𝒟 : ChartDiskCover X) (k : Fin 𝒟.n) (φ : LocalData 𝒟 k) :
    LocalData 𝒟 k := by
  refine ⟨⟨PlanarDbarDisk.dbar φ.toFun,
    contDiff_dbar 𝒟 φ.toFun_mem.1,
    PlanarDbarDisk.hasCompactSupport_dbar φ.toFun_mem.2.1⟩, ?_⟩
  exact (tsupport_dbar_subset φ.toFun).trans φ.toFun_mem.2.2

@[simp] lemma dbarData_toFun (𝒟 : ChartDiskCover X) (k : Fin 𝒟.n) (φ : LocalData 𝒟 k) :
    (dbarData 𝒟 k φ).toFun = PlanarDbarDisk.dbar φ.toFun := rfl

/-- The chart-`j` reading of the global smooth function obtained by extending `φ` by zero off the
inner disk `k`. -/
noncomputable def liftChart (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (φ : ℂ → ℂ) : ℂ → ℂ := by
  classical
  exact fun z => if z ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target ∧
      (extChartAt 𝓘(ℂ) (𝒟.center j)).symm z ∈ ((𝒟.innerDisk k : Opens X) : Set X)
    then φ (chartTransition 𝒟 j k z) else 0

lemma liftChart_chart_apply_of_mem (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (φ : ℂ → ℂ)
    {x : X} (hx : x ∈ ((𝒟.innerDisk j : Opens X) : Set X))
    (hxk : x ∈ ((𝒟.innerDisk k : Opens X) : Set X)) :
    liftChart 𝒟 k j φ (extChartAt 𝓘(ℂ) (𝒟.center j) x) =
      φ (extChartAt 𝓘(ℂ) (𝒟.center k) x) := by
  classical
  have hxsrc : x ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).source :=
    𝒟.inner_subset_chart_source j hx
  have hzt : extChartAt 𝓘(ℂ) (𝒟.center j) x ∈
      (extChartAt 𝓘(ℂ) (𝒟.center j)).target :=
    (extChartAt 𝓘(ℂ) (𝒟.center j)).map_source hxsrc
  have hcond : extChartAt 𝓘(ℂ) (𝒟.center j) x ∈
      (extChartAt 𝓘(ℂ) (𝒟.center j)).target ∧
      (extChartAt 𝓘(ℂ) (𝒟.center j)).symm
        (extChartAt 𝓘(ℂ) (𝒟.center j) x) ∈ ((𝒟.innerDisk k : Opens X) : Set X) := by
    refine ⟨hzt, ?_⟩
    rw [(extChartAt 𝓘(ℂ) (𝒟.center j)).left_inv hxsrc]
    exact hxk
  unfold liftChart
  rw [if_pos hcond]
  simp only [chartTransition]
  rw [(extChartAt 𝓘(ℂ) (𝒟.center j)).left_inv hxsrc]

lemma liftChart_chart_apply_of_notMem (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (φ : ℂ → ℂ)
    {x : X} (hx : x ∈ ((𝒟.innerDisk j : Opens X) : Set X))
    (hxk : x ∉ ((𝒟.innerDisk k : Opens X) : Set X)) :
    liftChart 𝒟 k j φ (extChartAt 𝓘(ℂ) (𝒟.center j) x) = 0 := by
  classical
  have hxsrc : x ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).source :=
    𝒟.inner_subset_chart_source j hx
  have hcond : ¬ (extChartAt 𝓘(ℂ) (𝒟.center j) x ∈
      (extChartAt 𝓘(ℂ) (𝒟.center j)).target ∧
      (extChartAt 𝓘(ℂ) (𝒟.center j)).symm
        (extChartAt 𝓘(ℂ) (𝒟.center j) x) ∈ ((𝒟.innerDisk k : Opens X) : Set X)) := by
    intro h
    apply hxk
    have h2 := h.2
    rwa [(extChartAt 𝓘(ℂ) (𝒟.center j)).left_inv hxsrc] at h2
  unfold liftChart
  rw [if_neg hcond]

lemma liftChart_eventually_zero_of_notMem_innerDisk (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n)
    {φ : ℂ → ℂ} (hφcomp : HasCompactSupport φ)
    (hφsupp : tsupport φ ⊆ chartTarget 𝒟 k)
    {z : ℂ} (hz : z ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target)
    (hxnotV : (extChartAt 𝓘(ℂ) (𝒟.center j)).symm z ∉
      ((𝒟.innerDisk k : Opens X) : Set X)) :
    liftChart 𝒟 k j φ =ᶠ[𝓝 z] 0 := by
  classical
  let e := extChartAt 𝓘(ℂ) (𝒟.center k)
  let K : Set X := e.symm '' tsupport φ
  have hKcomp : IsCompact K := by
    exact hφcomp.isCompact.image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := 𝓘(ℂ)) (𝒟.center k)).mono
        (hφsupp.trans (chartTarget_subset_target k)))
  have hKsub : K ⊆ ((𝒟.innerDisk k : Opens X) : Set X) := by
    rintro _ ⟨w, hw, rfl⟩
    exact extChartAt_symm_mem_innerDisk_of_mem_chartTarget k (hφsupp hw)
  have hxnotK : (extChartAt 𝓘(ℂ) (𝒟.center j)).symm z ∉ K :=
    fun h => hxnotV (hKsub h)
  have hevK : ∀ᶠ w in 𝓝 z,
      (extChartAt 𝓘(ℂ) (𝒟.center j)).symm w ∉ K := by
    have hcont : Tendsto (extChartAt 𝓘(ℂ) (𝒟.center j)).symm (𝓝 z)
        (𝓝 ((extChartAt 𝓘(ℂ) (𝒟.center j)).symm z)) :=
      (continuousAt_extChartAt_symm'' hz).tendsto
    exact hcont.eventually (hKcomp.isClosed.isOpen_compl.mem_nhds hxnotK)
  filter_upwards [hevK] with w hw
  unfold liftChart
  by_cases hcond : w ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target ∧
      (extChartAt 𝓘(ℂ) (𝒟.center j)).symm w ∈ ((𝒟.innerDisk k : Opens X) : Set X)
  · rw [if_pos hcond]
    by_contra hne
    have hmem : chartTransition 𝒟 j k w ∈ tsupport φ := subset_tsupport _ hne
    have hxk : (extChartAt 𝓘(ℂ) (𝒟.center j)).symm w ∈
        ((𝒟.innerDisk k : Opens X) : Set X) := hcond.2
    have hxksrc : (extChartAt 𝓘(ℂ) (𝒟.center j)).symm w ∈ e.source :=
      𝒟.inner_subset_chart_source k hxk
    have hleft : e.symm (chartTransition 𝒟 j k w) =
        (extChartAt 𝓘(ℂ) (𝒟.center j)).symm w := by
      simp only [chartTransition, e]
      exact e.left_inv hxksrc
    apply hw
    refine ⟨chartTransition 𝒟 j k w, hmem, ?_⟩
    exact hleft
  · rw [if_neg hcond]
    rfl

lemma liftChart_eventuallyEq_comp_of_mem_innerDisk (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n)
    (φ : ℂ → ℂ) {z : ℂ} (hz : z ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target)
    (hxV : (extChartAt 𝓘(ℂ) (𝒟.center j)).symm z ∈
      ((𝒟.innerDisk k : Opens X) : Set X)) :
    liftChart 𝒟 k j φ =ᶠ[𝓝 z] (fun w => φ (chartTransition 𝒟 j k w)) := by
  classical
  have hT : ∀ᶠ w in 𝓝 z, w ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target :=
    (isOpen_extChartAt_target (I := 𝓘(ℂ)) (𝒟.center j)).mem_nhds hz
  have hV : ∀ᶠ w in 𝓝 z, (extChartAt 𝓘(ℂ) (𝒟.center j)).symm w ∈
      ((𝒟.innerDisk k : Opens X) : Set X) :=
    (continuousAt_extChartAt_symm'' hz).preimage_mem_nhds
      ((𝒟.innerDisk k).isOpen.mem_nhds hxV)
  filter_upwards [hT, hV] with w hwT hwV
  unfold liftChart
  rw [if_pos ⟨hwT, hwV⟩]

lemma liftChart_contDiffAt_of_mem_target (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n)
    {φ : ℂ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφcomp : HasCompactSupport φ)
    (hφsupp : tsupport φ ⊆ chartTarget 𝒟 k)
    {z : ℂ} (hz : z ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target) :
    ContDiffAt ℝ (⊤ : ℕ∞) (liftChart 𝒟 k j φ) z := by
  classical
  by_cases hxV : (extChartAt 𝓘(ℂ) (𝒟.center j)).symm z ∈
      ((𝒟.innerDisk k : Opens X) : Set X)
  · have hxsrc : (extChartAt 𝓘(ℂ) (𝒟.center j)).symm z ∈
        (extChartAt 𝓘(ℂ) (𝒟.center k)).source :=
      𝒟.inner_subset_chart_source k hxV
    have hτ : AnalyticAt ℂ (chartTransition 𝒟 j k) z :=
      analyticAt_chartTransition_aux (𝒟.center k) (𝒟.center j) hz hxsrc
    have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => φ (chartTransition 𝒟 j k w)) z :=
      (hφ.contDiffAt).comp z (hτ.restrictScalars (𝕜 := ℝ)).contDiffAt
    exact hcomp.congr_of_eventuallyEq
      (liftChart_eventuallyEq_comp_of_mem_innerDisk 𝒟 k j φ hz hxV)
  · have hev : liftChart 𝒟 k j φ =ᶠ[𝓝 z] 0 :=
      liftChart_eventually_zero_of_notMem_innerDisk 𝒟 k j hφcomp hφsupp hz hxV
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev

lemma liftChart_bdd (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) {φ : ℂ → ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφcomp : HasCompactSupport φ) :
    ∃ C : ℝ, ∀ z : ℂ, ‖liftChart 𝒟 k j φ z‖ ≤ C := by
  classical
  obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hφcomp
  refine ⟨max C 0, fun z => ?_⟩
  by_cases hcond : z ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target ∧
      (extChartAt 𝓘(ℂ) (𝒟.center j)).symm z ∈ ((𝒟.innerDisk k : Opens X) : Set X)
  · unfold liftChart
    rw [if_pos hcond]
    exact (hC _).trans (le_max_left _ _)
  · unfold liftChart
    rw [if_neg hcond]
    simp [le_max_right]

lemma chartCoeff_dbar_eq_dbar_lift (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n)
    (φ : LocalData 𝒟 k) {z : ℂ} (hz : z ∈ chartTarget 𝒟 j) :
    chartCoeff 𝒟 k j (PlanarDbarDisk.dbar φ.toFun) z =
      PlanarDbarDisk.dbar (liftChart 𝒟 k j φ.toFun) z := by
  classical
  have hzi : z ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target :=
    chartTarget_subset_target j hz
  have hxVj : (extChartAt 𝓘(ℂ) (𝒟.center j)).symm z ∈
      ((𝒟.innerDisk j : Opens X) : Set X) :=
    extChartAt_symm_mem_innerDisk_of_mem_chartTarget j hz
  have hxsrcj : (extChartAt 𝓘(ℂ) (𝒟.center j)).symm z ∈
      (extChartAt 𝓘(ℂ) (𝒟.center j)).source :=
    𝒟.inner_subset_chart_source j hxVj
  have hcut : cutoff 𝒟 j z = 1 := cutoff_eq_one_on_chartTarget 𝒟 j hz
  show cutoff 𝒟 j z * rawCoeff 𝒟 k j (PlanarDbarDisk.dbar φ.toFun) z =
    PlanarDbarDisk.dbar (liftChart 𝒟 k j φ.toFun) z
  rw [hcut, one_mul]
  by_cases hxV : (extChartAt 𝓘(ℂ) (𝒟.center j)).symm z ∈
      ((𝒟.innerDisk k : Opens X) : Set X)
  · have hxsrc : (extChartAt 𝓘(ℂ) (𝒟.center j)).symm z ∈
        (extChartAt 𝓘(ℂ) (𝒟.center k)).source :=
      𝒟.inner_subset_chart_source k hxV
    have hbr : z ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target ∧
        (extChartAt 𝓘(ℂ) (𝒟.center j)).symm z ∈
          (extChartAt 𝓘(ℂ) (𝒟.center k)).source := ⟨hzi, hxsrc⟩
    have hτ : AnalyticAt ℂ (chartTransition 𝒟 j k) z :=
      analyticAt_chartTransition_aux (𝒟.center k) (𝒟.center j) hzi hxsrc
    have hev := liftChart_eventuallyEq_comp_of_mem_innerDisk 𝒟 k j φ.toFun hzi hxV
    rw [dbar_congr_of_eventuallyEq hev]
    rw [dbar_comp_analytic (F := φ.toFun) (τ := chartTransition 𝒟 j k) (z := z)
      (φ.toFun_mem.1.differentiable (by norm_num) _)
      hτ.differentiableAt]
    unfold rawCoeff
    rw [if_pos hbr]
  · have hraw0 : rawCoeff 𝒟 k j (PlanarDbarDisk.dbar φ.toFun) z = 0 := by
      unfold rawCoeff
      by_cases hxsrc : (extChartAt 𝓘(ℂ) (𝒟.center j)).symm z ∈
          (extChartAt 𝓘(ℂ) (𝒟.center k)).source
      · have hbr : z ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target ∧
            (extChartAt 𝓘(ℂ) (𝒟.center j)).symm z ∈
              (extChartAt 𝓘(ℂ) (𝒟.center k)).source := ⟨hzi, hxsrc⟩
        rw [if_pos hbr]
        have hnotTarget : chartTransition 𝒟 j k z ∉ chartTarget 𝒟 k := by
          intro hmem
          have hpre := extChartAt_symm_mem_innerDisk_of_mem_chartTarget k hmem
          have hleft : (extChartAt 𝓘(ℂ) (𝒟.center k)).symm (chartTransition 𝒟 j k z) =
              (extChartAt 𝓘(ℂ) (𝒟.center j)).symm z := by
            simp only [chartTransition]
            exact (extChartAt 𝓘(ℂ) (𝒟.center k)).left_inv hxsrc
          exact hxV (hleft ▸ hpre)
        have hdbar0 : PlanarDbarDisk.dbar φ.toFun (chartTransition 𝒟 j k z) = 0 := by
          by_contra hne
          have hmem : chartTransition 𝒟 j k z ∈ tsupport (PlanarDbarDisk.dbar φ.toFun) :=
            subset_tsupport _ hne
          exact hnotTarget ((tsupport_dbar_subset φ.toFun).trans φ.toFun_mem.2.2 hmem)
        rw [hdbar0, zero_mul]
      · have hbr : ¬ (z ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target ∧
            (extChartAt 𝓘(ℂ) (𝒟.center j)).symm z ∈
              (extChartAt 𝓘(ℂ) (𝒟.center k)).source) := fun h => hxsrc h.2
        rw [if_neg hbr]
    rw [hraw0]
    have hev : liftChart 𝒟 k j φ.toFun =ᶠ[𝓝 z] 0 :=
      liftChart_eventually_zero_of_notMem_innerDisk 𝒟 k j φ.toFun_mem.2.1
        φ.toFun_mem.2.2 hzi hxV
    rw [dbar_congr_of_eventuallyEq hev]
    simp [PlanarDbarDisk.dbar]

/-! ### Exactness on `∂̄`-exact compactly supported data -/

lemma chartTarget_eq_ball (𝒟 : ChartDiskCover X) (j : Fin 𝒟.n) :
    chartTarget 𝒟 j =
      Metric.ball (extChartAt 𝓘(ℂ) (𝒟.center j) (𝒟.center j)) (𝒟.innerRadius j) := by
  ext z
  exact mem_chartTarget_iff 𝒟 j

lemma isOpen_chartTarget (𝒟 : ChartDiskCover X) (j : Fin 𝒟.n) :
    IsOpen (chartTarget 𝒟 j) := by
  rw [chartTarget_eq_ball 𝒟 j]
  exact Metric.isOpen_ball

lemma chartImage_innerDisk_eq_chartTarget (𝒟 : ChartDiskCover X) (j : Fin 𝒟.n) :
    chartImage (𝒟.center j) ((𝒟.innerDisk j : Opens X)) = chartTarget 𝒟 j := rfl

/-- The planar chart-`j` representative of the holomorphic coboundary produced by `∂̄ φ`. -/
noncomputable def exactPlanar (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (φ : LocalData 𝒟 k) :
    ℂ → ℂ := by
  classical
  exact fun z => if z ∈ chartTarget 𝒟 j then
    localSolution 𝒟 k j (dbarData 𝒟 k φ) z - liftChart 𝒟 k j φ.toFun z else 0

lemma exactPlanar_apply_of_mem (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (φ : LocalData 𝒟 k)
    {z : ℂ} (hz : z ∈ chartTarget 𝒟 j) :
    exactPlanar 𝒟 k j φ z =
      localSolution 𝒟 k j (dbarData 𝒟 k φ) z - liftChart 𝒟 k j φ.toFun z := by
  classical
  simp [exactPlanar, hz]

lemma exactPlanar_apply_of_notMem (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (φ : LocalData 𝒟 k)
    {z : ℂ} (hz : z ∉ chartTarget 𝒟 j) :
    exactPlanar 𝒟 k j φ z = 0 := by
  classical
  simp [exactPlanar, hz]

lemma exactPlanar_formula_differentiableAt_real (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n)
    (φ : LocalData 𝒟 k) {z : ℂ} (hz : z ∈ chartTarget 𝒟 j) :
    DifferentiableAt ℝ
      (fun w => localSolution 𝒟 k j (dbarData 𝒟 k φ) w - liftChart 𝒟 k j φ.toFun w) z := by
  have hloc : DifferentiableAt ℝ (localSolution 𝒟 k j (dbarData 𝒟 k φ)) z :=
    localSolution_differentiableAt_real 𝒟 k j (dbarData 𝒟 k φ) z
  have hzT : z ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target :=
    chartTarget_subset_target j hz
  have hlift : DifferentiableAt ℝ (liftChart 𝒟 k j φ.toFun) z :=
    (liftChart_contDiffAt_of_mem_target 𝒟 k j φ.toFun_mem.1 φ.toFun_mem.2.1 φ.toFun_mem.2.2
      hzT).differentiableAt (by norm_num)
  exact hloc.sub hlift

lemma dbar_exactPlanar_formula (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (φ : LocalData 𝒟 k)
    {z : ℂ} (hz : z ∈ chartTarget 𝒟 j) :
    PlanarDbarDisk.dbar
      (fun w => localSolution 𝒟 k j (dbarData 𝒟 k φ) w - liftChart 𝒟 k j φ.toFun w) z = 0 := by
  have hzT : z ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target :=
    chartTarget_subset_target j hz
  have hloc : DifferentiableAt ℝ (localSolution 𝒟 k j (dbarData 𝒟 k φ)) z :=
    localSolution_differentiableAt_real 𝒟 k j (dbarData 𝒟 k φ) z
  have hlift : DifferentiableAt ℝ (liftChart 𝒟 k j φ.toFun) z :=
    (liftChart_contDiffAt_of_mem_target 𝒟 k j φ.toFun_mem.1 φ.toFun_mem.2.1 φ.toFun_mem.2.2
      hzT).differentiableAt (by norm_num)
  rw [PlanarDbarOpenDisk.dbar_sub hloc hlift]
  rw [localSolution_dbar]
  change chartCoeff 𝒟 k j (PlanarDbarDisk.dbar φ.toFun) z -
    PlanarDbarDisk.dbar (liftChart 𝒟 k j φ.toFun) z = 0
  rw [chartCoeff_dbar_eq_dbar_lift 𝒟 k j φ hz]
  ring

lemma exactPlanar_differentiableAt_complex (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n)
    (φ : LocalData 𝒟 k) {z : ℂ} (hz : z ∈ chartTarget 𝒟 j) :
    DifferentiableAt ℂ (exactPlanar 𝒟 k j φ) z := by
  let F : ℂ → ℂ := fun w =>
    localSolution 𝒟 k j (dbarData 𝒟 k φ) w - liftChart 𝒟 k j φ.toFun w
  have hev : exactPlanar 𝒟 k j φ =ᶠ[𝓝 z] F := by
    filter_upwards [(isOpen_chartTarget 𝒟 j).mem_nhds hz] with w hw
    exact exactPlanar_apply_of_mem 𝒟 k j φ hw
  have hdiffF : DifferentiableAt ℝ F z :=
    exactPlanar_formula_differentiableAt_real 𝒟 k j φ hz
  have hdiff : DifferentiableAt ℝ (exactPlanar 𝒟 k j φ) z :=
    hdiffF.congr_of_eventuallyEq hev
  have hdbar : PlanarDbarDisk.dbar (exactPlanar 𝒟 k j φ) z = 0 := by
    rw [dbar_congr_of_eventuallyEq hev]
    exact dbar_exactPlanar_formula 𝒟 k j φ hz
  exact PlanarCousin.differentiableAt_of_dbar_eq_zero_local hdiff hdbar

lemma exactPlanar_analyticOn (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (φ : LocalData 𝒟 k) :
    AnalyticOn ℂ (exactPlanar 𝒟 k j φ) (chartTarget 𝒟 j) := by
  have hdiff : DifferentiableOn ℂ (exactPlanar 𝒟 k j φ) (chartTarget 𝒟 j) :=
    fun z hz => (exactPlanar_differentiableAt_complex 𝒟 k j φ hz).differentiableWithinAt
  exact hdiff.analyticOn (isOpen_chartTarget 𝒟 j)

lemma exactPlanar_mem_BddHol (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (φ : LocalData 𝒟 k) :
    exactPlanar 𝒟 k j φ ∈
      BddHolCarrier (chartImage (𝒟.center j) ((𝒟.innerDisk j : Opens X))) := by
  rw [chartImage_innerDisk_eq_chartTarget 𝒟 j]
  refine ⟨exactPlanar_analyticOn 𝒟 k j φ, ?_, ?_⟩
  · intro z hz
    exact exactPlanar_apply_of_notMem 𝒟 k j φ hz
  · obtain ⟨Cs, hCs⟩ := localSolution_bdd 𝒟 k j (dbarData 𝒟 k φ)
    obtain ⟨Cl, hCl⟩ := liftChart_bdd 𝒟 k j φ.toFun_mem.1 φ.toFun_mem.2.1
    refine ⟨Cs + Cl, fun z hz => ?_⟩
    rw [exactPlanar_apply_of_mem 𝒟 k j φ hz]
    calc ‖localSolution 𝒟 k j (dbarData 𝒟 k φ) z - liftChart 𝒟 k j φ.toFun z‖
        ≤ ‖localSolution 𝒟 k j (dbarData 𝒟 k φ) z‖ + ‖liftChart 𝒟 k j φ.toFun z‖ :=
          norm_sub_le _ _
      _ ≤ Cs + Cl := add_le_add (hCs z) (hCl z)

/-- The bounded holomorphic degree-zero cochain splitting the cocycle of `∂̄ φ`. -/
noncomputable def exactHolo (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (φ : LocalData 𝒟 k) :
    BddHolo (X := X) (𝒟.innerDisk j) :=
  ofPlanar (𝒟.center j)
    (fun x hx => 𝒟.inner_subset_chart_source j hx)
    ⟨exactPlanar 𝒟 k j φ, exactPlanar_mem_BddHol 𝒟 k j φ⟩

lemma exactHolo_apply (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n) (φ : LocalData 𝒟 k)
    (x : (𝒟.innerDisk j : Opens X)) :
    ((exactHolo 𝒟 k j φ).1.1 x) =
      exactPlanar 𝒟 k j φ (extChartAt 𝓘(ℂ) (𝒟.center j) x) := rfl

/-- The bounded holomorphic degree-zero cochain associated to an exact local datum. -/
noncomputable def exactCochain0 (𝒟 : ChartDiskCover X) (k : Fin 𝒟.n) (φ : LocalData 𝒟 k) :
    BddCochain0 𝒟 :=
  fun j => exactHolo 𝒟 k j φ

lemma exactCochain0_value_on_overlap (𝒟 : ChartDiskCover X) (k i j : Fin 𝒟.n)
    (φ : LocalData 𝒟 k)
    (x : ↥(((𝒟.innerDisk i ⊓ 𝒟.innerDisk j : Opens X) : Set X))) :
    ((exactHolo 𝒟 k j φ).1.1 ⟨x.1, x.2.2⟩) =
      localSolution 𝒟 k j (dbarData 𝒟 k φ) (extChartAt 𝓘(ℂ) (𝒟.center j) (x : X)) -
        liftChart 𝒟 k j φ.toFun (extChartAt 𝓘(ℂ) (𝒟.center j) (x : X)) := by
  rw [exactHolo_apply]
  have hxT : extChartAt 𝓘(ℂ) (𝒟.center j) (x : X) ∈ chartTarget 𝒟 j :=
    ⟨(x : X), x.2.2, rfl⟩
  exact exactPlanar_apply_of_mem 𝒟 k j φ hxT

lemma exactHolo_chart_value_eq (𝒟 : ChartDiskCover X) (k i j : Fin 𝒟.n)
    (φ : LocalData 𝒟 k)
    (x : ↥(((𝒟.innerDisk i ⊓ 𝒟.innerDisk j : Opens X) : Set X))) :
    ((exactHolo 𝒟 k j φ).1.1 ⟨x.1, x.2.2⟩) -
        ((exactHolo 𝒟 k i φ).1.1 ⟨x.1, x.2.1⟩) =
      ((cocycleComponent 𝒟 k i j (dbarData 𝒟 k φ)).1.1 x) := by
  rw [cocycleComponent_apply_sub]
  change ((exactHolo 𝒟 k j φ).1.1 ⟨x.1, x.2.2⟩) -
      ((exactHolo 𝒟 k i φ).1.1 ⟨x.1, x.2.1⟩) =
    localSolution 𝒟 k j (dbarData 𝒟 k φ) (extChartAt 𝓘(ℂ) (𝒟.center j) (x : X)) -
      localSolution 𝒟 k i (dbarData 𝒟 k φ) (extChartAt 𝓘(ℂ) (𝒟.center i) (x : X))
  have h_i : ((exactHolo 𝒟 k i φ).1.1 ⟨x.1, x.2.1⟩) =
      localSolution 𝒟 k i (dbarData 𝒟 k φ) (extChartAt 𝓘(ℂ) (𝒟.center i) (x : X)) -
        liftChart 𝒟 k i φ.toFun (extChartAt 𝓘(ℂ) (𝒟.center i) (x : X)) := by
    rw [exactHolo_apply]
    have hxTi : extChartAt 𝓘(ℂ) (𝒟.center i) (x : X) ∈ chartTarget 𝒟 i :=
      ⟨(x : X), x.2.1, rfl⟩
    exact exactPlanar_apply_of_mem 𝒟 k i φ hxTi
  rw [exactCochain0_value_on_overlap 𝒟 k i j φ x, h_i]
  have hxi : x.1 ∈ ((𝒟.innerDisk i : Opens X) : Set X) := x.2.1
  have hxj : x.1 ∈ ((𝒟.innerDisk j : Opens X) : Set X) := x.2.2
  by_cases hxk : x.1 ∈ ((𝒟.innerDisk k : Opens X) : Set X)
  · rw [liftChart_chart_apply_of_mem (𝒟 := 𝒟) (k := k) (j := j) (φ := φ.toFun) hxj hxk,
      liftChart_chart_apply_of_mem (𝒟 := 𝒟) (k := k) (j := i) (φ := φ.toFun) hxi hxk]
    ring
  · rw [liftChart_chart_apply_of_notMem (𝒟 := 𝒟) (k := k) (j := j) (φ := φ.toFun) hxj hxk,
      liftChart_chart_apply_of_notMem (𝒟 := 𝒟) (k := k) (j := i) (φ := φ.toFun) hxi hxk]
    ring

lemma deltaBdd_exactCochain0 (𝒟 : ChartDiskCover X) (k : Fin 𝒟.n) (φ : LocalData 𝒟 k) :
    deltaBdd 𝒟 (exactCochain0 𝒟 k φ) = localCocycle 𝒟 k (dbarData 𝒟 k φ) := by
  apply Subtype.ext
  funext i j
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change ((delta0 𝒟 (exactCochain0 𝒟 k φ) i j).1.1 x) =
    ((cocycleComponent 𝒟 k i j (dbarData 𝒟 k φ)).1.1 x)
  rw [delta0_apply, bddHolo_value_sub]
  rw [bddHolo_restrict_apply_value, bddHolo_restrict_apply_value]
  exact exactHolo_chart_value_eq 𝒟 k i j φ x

/-- **Exactness on `∂̄`-exact data.**  If a local datum is `∂̄ φ` for a compactly supported smooth
function `φ` in chart `k`, its class in `Ȟ¹_bdd` vanishes. -/
lemma localClass_dbarData_eq_zero (𝒟 : ChartDiskCover X) (k : Fin 𝒟.n)
    (φ : LocalData 𝒟 k) :
    localClass 𝒟 k (dbarData 𝒟 k φ) = 0 := by
  have hmem : localCocycle 𝒟 k (dbarData 𝒟 k φ) ∈
      LinearMap.range (deltaBdd 𝒟).toLinearMap :=
    ⟨exactCochain0 𝒟 k φ, deltaBdd_exactCochain0 𝒟 k φ⟩
  rw [localClass, h1BddMk_eq]
  exact (Submodule.Quotient.mk_eq_zero
    (p := LinearMap.range (deltaBdd 𝒟).toLinearMap)).mpr hmem

lemma isManifold_real_of_complex : IsManifold 𝓘(ℝ, ℂ) (∞ : ℕ∞ω) X := by
  haveI : IsManifold 𝓘(ℂ) (∞ : ℕ∞ω) X := inferInstance
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have hmem := (contDiffGroupoid (∞ : ℕ∞ω) 𝓘(ℂ)).compatible he he'
  have hmd : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) (∞ : ℕ∞ω) (e.symm ≫ₕ e')
      (e.symm ≫ₕ e').source := contMDiffOn_of_mem_contDiffGroupoid hmem
  have hcd : ContDiffOn ℂ (∞ : ℕ∞ω) (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hmd
  have hcdR : ContDiffOn ℝ (∞ : ℕ∞ω) (e.symm ≫ₕ e') (e.symm ≫ₕ e').source :=
    hcd.restrict_scalars ℝ
  simpa using hcdR

/-! ### Smooth partitions of unity on the inner cover -/

/-- A smooth real partition of unity subordinate to the inner chart cover. -/
structure SmoothCoverPartition (𝒟 : ChartDiskCover X) where
  /-- The partition functions. -/
  rho : Fin 𝒟.n → X → ℝ
  /-- Smoothness of each partition function. -/
  smooth : ∀ k, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) (∞ : ℕ∞ω) (rho k)
  /-- Support containment in the corresponding inner chart disk. -/
  support : ∀ k, tsupport (rho k) ⊆ ((𝒟.innerDisk k : Opens X) : Set X)
  /-- Sum to one everywhere. -/
  sum_eq_one : ∀ x : X, ∑ k, rho k x = 1
  /-- Nonnegativity. -/
  nonneg : ∀ k x, 0 ≤ rho k x
  /-- Upper bound by one. -/
  le_one : ∀ k x, rho k x ≤ 1

/-- Existence of a smooth partition of unity on the compact manifold `X`, subordinate to the
inner cover of any `ChartDiskCover`. -/
theorem exists_smoothCoverPartition [CompactSpace X] (𝒟 : ChartDiskCover X) :
    Nonempty (SmoothCoverPartition 𝒟) := by
  classical
  haveI : IsManifold 𝓘(ℝ, ℂ) (∞ : ℕ∞ω) X := isManifold_real_of_complex
  haveI : SigmaCompactSpace X := inferInstance
  have hcover : (Set.univ : Set X) ⊆
      ⋃ k, ((𝒟.innerDisk k : Opens X) : Set X) := by
    intro x _
    obtain ⟨k, hk⟩ := 𝒟.exists_mem_innerDisk x
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, ℂ))
    (s := (Set.univ : Set X)) isClosed_univ
    (fun k : Fin 𝒟.n => ((𝒟.innerDisk k : Opens X) : Set X))
    (fun k => (𝒟.innerDisk k).isOpen) hcover
  refine ⟨{
    rho := fun k x => ρ k x
    smooth := fun k => (ρ k).contMDiff
    support := fun k => hρ k
    sum_eq_one := fun x => ?_
    nonneg := fun k x => ρ.nonneg k x
    le_one := fun k x => ρ.le_one k x }⟩
  have h := ρ.sum_eq_one (Set.mem_univ x)
  rwa [finsum_eq_sum_of_fintype] at h

/-- Chart coordinate expression of a partition-of-unity function. -/
noncomputable def rhoChart (𝒟 : ChartDiskCover X) (ρ : SmoothCoverPartition 𝒟)
    (k j : Fin 𝒟.n) : ℂ → ℂ :=
  fun z => ((ρ.rho k ((extChartAt 𝓘(ℂ) (𝒟.center j)).symm z) : ℝ) : ℂ)

lemma extChartAt_target_real_eq (𝒟 : ChartDiskCover X) (j : Fin 𝒟.n) :
    (extChartAt 𝓘(ℝ, ℂ) (𝒟.center j)).target =
      (extChartAt 𝓘(ℂ) (𝒟.center j)).target := by
  simp [extChartAt_target]

lemma extChartAt_symm_real_eq (𝒟 : ChartDiskCover X) (j : Fin 𝒟.n) (z : ℂ) :
    (extChartAt 𝓘(ℝ, ℂ) (𝒟.center j)).symm z =
      (extChartAt 𝓘(ℂ) (𝒟.center j)).symm z := by
  simp [extChartAt_coe_symm]

lemma rhoChart_contDiffOn (𝒟 : ChartDiskCover X) (ρ : SmoothCoverPartition 𝒟)
    (k j : Fin 𝒟.n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (rhoChart 𝒟 ρ k j)
      (extChartAt 𝓘(ℂ) (𝒟.center j)).target := by
  classical
  haveI : IsManifold 𝓘(ℝ, ℂ) (∞ : ℕ∞ω) X := isManifold_real_of_complex
  let e := extChartAt 𝓘(ℂ) (𝒟.center j)
  let er := extChartAt 𝓘(ℝ, ℂ) (𝒟.center j)
  have hcomp : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) (∞ : ℕ∞ω)
      (fun z : ℂ => ρ.rho k (er.symm z)) er.target :=
    (ρ.smooth k).comp_contMDiffOn
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (n := (∞ : ℕ∞ω)) (𝒟.center j))
  have hcdR : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ => ρ.rho k (er.symm z)) er.target := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hcomp
  have hfun : (fun z : ℂ => ρ.rho k (er.symm z)) =
      (fun z : ℂ => ρ.rho k (e.symm z)) := by
    funext z
    rw [extChartAt_symm_real_eq 𝒟 j z]
  rw [extChartAt_target_real_eq 𝒟 j] at hcdR
  rw [hfun] at hcdR
  have hcast : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℂ => ((ρ.rho k (e.symm z) : ℝ) : ℂ)) e.target :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hcdR
  exact hcast

lemma contDiffOn_dbar {s : Set ℂ} (hs : IsOpen s) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) :
    ContDiffOn ℝ (⊤ : ℕ∞) (PlanarDbarDisk.dbar f) s := by
  rw [hs.contDiffOn_iff] at hf ⊢
  intro z hz
  have hfat : ContDiffAt ℝ (⊤ : ℕ∞) f z := hf hz
  have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => fderiv ℝ f w) z :=
    hfat.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => (fderiv ℝ f w) 1) z :=
    hfd.clm_apply contDiffAt_const
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => (fderiv ℝ f w) Complex.I) z :=
    hfd.clm_apply contDiffAt_const
  have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun w =>
      (2 : ℂ)⁻¹ * ((fderiv ℝ f w) 1 + Complex.I * (fderiv ℝ f w) Complex.I)) z :=
    contDiffAt_const.mul (h1.add (contDiffAt_const.mul h2))
  convert h3 using 1
  funext w
  simp [PlanarDbarDisk.dbar]

/-- The Čech splitting function `s_i = ∑_k ρ_k c_{ki}` read in chart `i`. -/
noncomputable def sChart (𝒟 : ChartDiskCover X) (ρ : SmoothCoverPartition 𝒟)
    (c : Z1Bdd 𝒟) (i : Fin 𝒟.n) : ℂ → ℂ := by
  classical
  exact fun z => if z ∈ chartTarget 𝒟 i then
    ∑ k : Fin 𝒟.n, rhoChart 𝒟 ρ k i z *
      holoRead (X := X) (𝒟.innerDisk k ⊓ 𝒟.innerDisk i) (𝒟.center i)
        ((c.1 k i).1) z
    else 0

lemma sChart_apply_of_mem (𝒟 : ChartDiskCover X) (ρ : SmoothCoverPartition 𝒟)
    (c : Z1Bdd 𝒟) (i : Fin 𝒟.n) {z : ℂ} (hz : z ∈ chartTarget 𝒟 i) :
    sChart 𝒟 ρ c i z =
      ∑ k : Fin 𝒟.n, rhoChart 𝒟 ρ k i z *
        holoRead (X := X) (𝒟.innerDisk k ⊓ 𝒟.innerDisk i) (𝒟.center i)
          ((c.1 k i).1) z := by
  classical
  simp [sChart, hz]

/-- Local smoothness of each summand of the Čech splitting function. -/
lemma sChart_term_contDiffAt (𝒟 : ChartDiskCover X) (ρ : SmoothCoverPartition 𝒟)
    (c : Z1Bdd 𝒟) (i k : Fin 𝒟.n) {z : ℂ} (hz : z ∈ chartTarget 𝒟 i) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w => rhoChart 𝒟 ρ k i w *
        holoRead (X := X) (𝒟.innerDisk k ⊓ 𝒟.innerDisk i) (𝒟.center i)
          ((c.1 k i).1) w) z := by
  classical
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  have hzT : z ∈ e.target := chartTarget_subset_target i hz
  have hxV : e.symm z ∈ ((𝒟.innerDisk i : Opens X) : Set X) :=
    extChartAt_symm_mem_innerDisk_of_mem_chartTarget i hz
  have hrho : ContDiffAt ℝ (⊤ : ℕ∞) (rhoChart 𝒟 ρ k i) z :=
    (rhoChart_contDiffOn 𝒟 ρ k i).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℂ)) (𝒟.center i)).mem_nhds hzT)
  by_cases hx : e.symm z ∈ ((𝒟.innerDisk k : Opens X) : Set X)
  · -- the holomorphic cocycle component is analytic at the point
    have hU : (((𝒟.innerDisk k ⊓ 𝒟.innerDisk i : Opens X) : Set X)) ⊆ e.source :=
      fun x hx' => 𝒟.inner_subset_chart_source i hx'.2
    have hmem : z ∈ chartImage (𝒟.center i) (𝒟.innerDisk k ⊓ 𝒟.innerDisk i : Opens X) := by
      exact ⟨e.symm z, Opens.mem_inf.mpr ⟨hx, hxV⟩, e.right_inv hzT⟩
    have hAn : AnalyticAt ℂ
        (holoRead (X := X) (𝒟.innerDisk k ⊓ 𝒟.innerDisk i) (𝒟.center i)
          ((c.1 k i).1)) z :=
      analyticAt_holoRead_mem_chartImage (X := X) (𝒟.center i) hU ((c.1 k i).1) hmem
    have hholo : ContDiffAt ℝ (⊤ : ℕ∞)
        (holoRead (X := X) (𝒟.innerDisk k ⊓ 𝒟.innerDisk i) (𝒟.center i)
          ((c.1 k i).1)) z :=
      (hAn.restrictScalars (𝕜 := ℝ)).contDiffAt
    exact hrho.mul hholo
  · -- the partition function vanishes in a neighbourhood of the point
    have hnot : e.symm z ∉ tsupport (ρ.rho k) :=
      fun h => hx (ρ.support k h)
    have hevx : ∀ᶠ w in 𝓝 (e.symm z), ρ.rho k w = 0 := by
      filter_upwards [(isClosed_tsupport (ρ.rho k)).isOpen_compl.mem_nhds hnot] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    have hevz : ∀ᶠ w in 𝓝 z, rhoChart 𝒟 ρ k i w = 0 := by
      have hcont : Tendsto e.symm (𝓝 z) (𝓝 (e.symm z)) :=
        (continuousAt_extChartAt_symm'' hzT).tendsto
      filter_upwards [hcont.eventually hevx] with w hw
      have hw' : ρ.rho k ((extChartAt 𝓘(ℂ) (𝒟.center i)).symm w) = 0 := hw
      rw [extChartAt_coe_symm] at hw'
      simp only [Function.comp_apply, modelWithCornersSelf_coe_symm, id_eq] at hw'
      simpa [rhoChart] using hw' 
    have hzero : (fun w => rhoChart 𝒟 ρ k i w *
        holoRead (X := X) (𝒟.innerDisk k ⊓ 𝒟.innerDisk i) (𝒟.center i)
          ((c.1 k i).1) w) =ᶠ[𝓝 z] 0 := by
      filter_upwards [hevz] with w hw
      simp [hw]
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hzero

lemma sChart_contDiffOn (𝒟 : ChartDiskCover X) (ρ : SmoothCoverPartition 𝒟)
    (c : Z1Bdd 𝒟) (i : Fin 𝒟.n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (sChart 𝒟 ρ c i) (chartTarget 𝒟 i) := by
  rw [(isOpen_chartTarget 𝒟 i).contDiffOn_iff]
  intro z hz
  have hev : sChart 𝒟 ρ c i =ᶠ[𝓝 z]
      (fun w => ∑ k : Fin 𝒟.n, rhoChart 𝒟 ρ k i w *
        holoRead (X := X) (𝒟.innerDisk k ⊓ 𝒟.innerDisk i) (𝒟.center i)
          ((c.1 k i).1) w) := by
    filter_upwards [(isOpen_chartTarget 𝒟 i).mem_nhds hz] with w hw
    exact sChart_apply_of_mem 𝒟 ρ c i hw
  have hsum : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w => ∑ k : Fin 𝒟.n, rhoChart 𝒟 ρ k i w *
        holoRead (X := X) (𝒟.innerDisk k ⊓ 𝒟.innerDisk i) (𝒟.center i)
          ((c.1 k i).1) w) z :=
    ContDiffAt.sum fun k _ => sChart_term_contDiffAt 𝒟 ρ c i k hz
  exact hsum.congr_of_eventuallyEq hev

/-- The local `(0,1)` datum `η_i = ∂̄ s_i` read in chart `i`. -/
noncomputable def etaChart (𝒟 : ChartDiskCover X) (ρ : SmoothCoverPartition 𝒟)
    (c : Z1Bdd 𝒟) (i : Fin 𝒟.n) : ℂ → ℂ :=
  PlanarDbarDisk.dbar (sChart 𝒟 ρ c i)

lemma etaChart_contDiffOn (𝒟 : ChartDiskCover X) (ρ : SmoothCoverPartition 𝒟)
    (c : Z1Bdd 𝒟) (i : Fin 𝒟.n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (etaChart 𝒟 ρ c i) (chartTarget 𝒟 i) :=
  contDiffOn_dbar (isOpen_chartTarget 𝒟 i) (sChart_contDiffOn 𝒟 ρ c i)

lemma chartTarget_eventually_notMem_of_notMem_target (𝒟 : ChartDiskCover X)
    (k : Fin 𝒟.n) {z : ℂ} (hz : z ∉ (extChartAt 𝓘(ℂ) (𝒟.center k)).target) :
    ∀ᶠ w in 𝓝 z, w ∉ chartTarget 𝒟 k := by
  let c := extChartAt 𝓘(ℂ) (𝒟.center k) (𝒟.center k)
  let R := 𝒟.outerRadius k
  have hzout : z ∉ Metric.closedBall c R := by
    intro hmem
    exact hz (𝒟.closedBall_outer_subset_target k hmem)
  have hdist : R < dist z c := by
    rw [Metric.mem_closedBall] at hzout
    exact not_le.mp hzout
  let δ := (dist z c - R) / 2
  have hδpos : 0 < δ := by
    unfold δ
    linarith
  filter_upwards [Metric.ball_mem_nhds z hδpos] with w hw
  intro hwT
  have hwb : w ∈ Metric.ball c (𝒟.innerRadius k) := (mem_chartTarget_iff 𝒟 k).mp hwT
  have hRinner : 𝒟.innerRadius k ≤ R := le_of_lt (𝒟.innerRadius_lt_outerRadius k)
  have hwdist : dist w c < 𝒟.innerRadius k := Metric.mem_ball.mp hwb
  have hw_z : dist w z < δ := Metric.mem_ball.mp hw
  have htri : dist w c ≥ dist z c - dist w z := by
    have h := dist_triangle z w c
    rw [dist_comm z w] at h
    linarith
  have hgt : R < dist w c := by
    calc R < dist z c - δ := by unfold δ; linarith
      _ < dist z c - dist w z := by linarith
      _ ≤ dist w c := htri
  linarith

/-- The compactly supported smooth local datum in chart `k` obtained by multiplying `η_k` with
the `k`-th partition function. -/
noncomputable def spanDataFun (𝒟 : ChartDiskCover X) (ρ : SmoothCoverPartition 𝒟)
    (c : Z1Bdd 𝒟) (k : Fin 𝒟.n) : ℂ → ℂ := by
  classical
  exact fun z => if z ∈ chartTarget 𝒟 k then
    rhoChart 𝒟 ρ k k z * etaChart 𝒟 ρ c k z else 0

lemma spanDataFun_contDiff (𝒟 : ChartDiskCover X) (ρ : SmoothCoverPartition 𝒟)
    (c : Z1Bdd 𝒟) (k : Fin 𝒟.n) :
    ContDiff ℝ (⊤ : ℕ∞) (spanDataFun 𝒟 ρ c k) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro z
  let e := extChartAt 𝓘(ℂ) (𝒟.center k)
  by_cases hz : z ∈ chartTarget 𝒟 k
  · have hzT : z ∈ e.target := chartTarget_subset_target k hz
    have hrho : ContDiffAt ℝ (⊤ : ℕ∞) (rhoChart 𝒟 ρ k k) z :=
      (rhoChart_contDiffOn 𝒟 ρ k k).contDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℂ)) (𝒟.center k)).mem_nhds hzT)
    have heta : ContDiffAt ℝ (⊤ : ℕ∞) (etaChart 𝒟 ρ c k) z :=
      (etaChart_contDiffOn 𝒟 ρ c k).contDiffAt ((isOpen_chartTarget 𝒟 k).mem_nhds hz)
    have hprod := hrho.mul heta
    have hev : spanDataFun 𝒟 ρ c k =ᶠ[𝓝 z]
        (fun w => rhoChart 𝒟 ρ k k w * etaChart 𝒟 ρ c k w) := by
      filter_upwards [(isOpen_chartTarget 𝒟 k).mem_nhds hz] with w hw
      simp [spanDataFun, hw]
    exact hprod.congr_of_eventuallyEq hev
  · have hzero : spanDataFun 𝒟 ρ c k =ᶠ[𝓝 z] 0 := by
      by_cases hzT : z ∈ e.target
      · have hxV : e.symm z ∉ ((𝒟.innerDisk k : Opens X) : Set X) := by
          intro hV
          apply hz
          exact ⟨e.symm z, hV, e.right_inv hzT⟩
        have hnot : e.symm z ∉ tsupport (ρ.rho k) := fun h => hxV (ρ.support k h)
        have hevx : ∀ᶠ w in 𝓝 (e.symm z), ρ.rho k w = 0 := by
          filter_upwards [(isClosed_tsupport (ρ.rho k)).isOpen_compl.mem_nhds hnot] with w hw
          exact image_eq_zero_of_notMem_tsupport hw
        have hevrho : ∀ᶠ w in 𝓝 z, rhoChart 𝒟 ρ k k w = 0 := by
          have hcont : Tendsto e.symm (𝓝 z) (𝓝 (e.symm z)) :=
            (continuousAt_extChartAt_symm'' hzT).tendsto
          filter_upwards [hcont.eventually hevx] with w hw
          have hw' : ρ.rho k ((extChartAt 𝓘(ℂ) (𝒟.center k)).symm w) = 0 := hw
          rw [extChartAt_coe_symm] at hw'
          simp only [Function.comp_apply, modelWithCornersSelf_coe_symm, id_eq] at hw'
          simpa [rhoChart] using hw'
        filter_upwards [hevrho] with w hw
        by_cases hwT : w ∈ chartTarget 𝒟 k
        · simp [spanDataFun, hwT, hw]
        · simp [spanDataFun, hwT]
      · have hev := chartTarget_eventually_notMem_of_notMem_target 𝒟 k hzT
        filter_upwards [hev] with w hw
        simp [spanDataFun, hw]
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hzero

lemma spanDataFun_tsupport_subset [CompactSpace X] (𝒟 : ChartDiskCover X)
    (ρ : SmoothCoverPartition 𝒟) (c : Z1Bdd 𝒟) (k : Fin 𝒟.n) :
    tsupport (spanDataFun 𝒟 ρ c k) ⊆ chartTarget 𝒟 k := by
  classical
  let e := extChartAt 𝓘(ℂ) (𝒟.center k)
  let K : Set ℂ := e '' tsupport (ρ.rho k)
  have hKcomp : IsCompact K := by
    refine (isClosed_tsupport (ρ.rho k)).isCompact.image_of_continuousOn ?_
    exact (continuousOn_extChartAt (I := 𝓘(ℂ)) (𝒟.center k)).mono
      (fun x hx => 𝒟.inner_subset_chart_source k (ρ.support k hx))
  have hKsub : K ⊆ chartTarget 𝒟 k := by
    rintro z ⟨x, hx, rfl⟩
    exact ⟨x, ρ.support k hx, rfl⟩
  have hsupp : Function.support (spanDataFun 𝒟 ρ c k) ⊆ K := by
    intro z hz
    by_contra hzK
    apply hz
    by_cases hzT : z ∈ chartTarget 𝒟 k
    · have hzT' : z ∈ e.target := chartTarget_subset_target k hzT
      have hxnot : e.symm z ∉ tsupport (ρ.rho k) := by
        intro hmem
        exact hzK ⟨e.symm z, hmem, e.right_inv hzT'⟩
      have h0 : (ρ.rho k (e.symm z) : ℂ) = 0 := by
        have hreal : ρ.rho k (e.symm z) = 0 := image_eq_zero_of_notMem_tsupport hxnot
        simp [hreal]
      have hrc : rhoChart 𝒟 ρ k k z = 0 := h0
      simp [spanDataFun, hzT, hrc]
    · simp [spanDataFun, hzT]
  exact (closure_minimal hsupp hKcomp.isClosed).trans hKsub

lemma spanDataFun_hasCompactSupport [CompactSpace X] (𝒟 : ChartDiskCover X)
    (ρ : SmoothCoverPartition 𝒟) (c : Z1Bdd 𝒟) (k : Fin 𝒟.n) :
    HasCompactSupport (spanDataFun 𝒟 ρ c k) := by
  classical
  let e := extChartAt 𝓘(ℂ) (𝒟.center k)
  let K : Set ℂ := e '' tsupport (ρ.rho k)
  have hKcomp : IsCompact K := by
    refine (isClosed_tsupport (ρ.rho k)).isCompact.image_of_continuousOn ?_
    exact (continuousOn_extChartAt (I := 𝓘(ℂ)) (𝒟.center k)).mono
      (fun x hx => 𝒟.inner_subset_chart_source k (ρ.support k hx))
  refine HasCompactSupport.intro hKcomp ?_
  intro z hz
  by_cases hzT : z ∈ chartTarget 𝒟 k
  · have hzT' : z ∈ e.target := chartTarget_subset_target k hzT
    have hxnot : e.symm z ∉ tsupport (ρ.rho k) := by
      intro hmem
      exact hz ⟨e.symm z, hmem, e.right_inv hzT'⟩
    have h0 : (ρ.rho k (e.symm z) : ℂ) = 0 := by
      have hreal : ρ.rho k (e.symm z) = 0 := image_eq_zero_of_notMem_tsupport hxnot
      simp [hreal]
    have hrc : rhoChart 𝒟 ρ k k z = 0 := h0
    simp [spanDataFun, hzT, hrc]
  · simp [spanDataFun, hzT]

/-- The local datum `ρ_k η_k` in chart `k`. -/
noncomputable def spanDataLocal [CompactSpace X] (𝒟 : ChartDiskCover X)
    (ρ : SmoothCoverPartition 𝒟) (c : Z1Bdd 𝒟) (k : Fin 𝒟.n) : LocalData 𝒟 k :=
  ⟨⟨spanDataFun 𝒟 ρ c k,
    spanDataFun_contDiff 𝒟 ρ c k,
    spanDataFun_hasCompactSupport 𝒟 ρ c k⟩,
    spanDataFun_tsupport_subset 𝒟 ρ c k⟩

@[simp] lemma spanDataLocal_toFun [CompactSpace X] (𝒟 : ChartDiskCover X)
    (ρ : SmoothCoverPartition 𝒟) (c : Z1Bdd 𝒟) (k : Fin 𝒟.n) :
    (spanDataLocal 𝒟 ρ c k).toFun = spanDataFun 𝒟 ρ c k := rfl

/-! ### Chart readings of the splitting cocycle -/

lemma holoRead_chart_apply_of_mem {V : Opens X} (p : X) {x : X}
    (hxsrc : x ∈ (extChartAt 𝓘(ℂ) p).source)
    (hxV : x ∈ (V : Set X)) (f : Holo (X := X) V) :
    holoRead V p f (extChartAt 𝓘(ℂ) p x) = f.1 ⟨x, hxV⟩ := by
  unfold holoRead
  have hleft : (extChartAt 𝓘(ℂ) p).symm (extChartAt 𝓘(ℂ) p x) = x :=
    (extChartAt 𝓘(ℂ) p).left_inv hxsrc
  rw [hleft]
  exact extendByZero_apply_of_mem hxV

lemma holoRead_chart_apply_of_notMem {V : Opens X} (p : X) {x : X}
    (hxsrc : x ∈ (extChartAt 𝓘(ℂ) p).source)
    (hxV : x ∉ (V : Set X)) (f : Holo (X := X) V) :
    holoRead V p f (extChartAt 𝓘(ℂ) p x) = 0 := by
  unfold holoRead
  have hleft : (extChartAt 𝓘(ℂ) p).symm (extChartAt 𝓘(ℂ) p x) = x :=
    (extChartAt 𝓘(ℂ) p).left_inv hxsrc
  rw [hleft]
  exact extendByZero_apply_of_not_mem hxV

lemma rhoChart_chart_apply (𝒟 : ChartDiskCover X) (ρ : SmoothCoverPartition 𝒟)
    (k j : Fin 𝒟.n) {x : X} (hx : x ∈ ((𝒟.innerDisk j : Opens X) : Set X)) :
    rhoChart 𝒟 ρ k j (extChartAt 𝓘(ℂ) (𝒟.center j) x) = (ρ.rho k x : ℂ) := by
  have hxsrc : x ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).source :=
    𝒟.inner_subset_chart_source j hx
  unfold rhoChart
  rw [(extChartAt 𝓘(ℂ) (𝒟.center j)).left_inv hxsrc]

open Classical in
lemma sChart_chart_apply (𝒟 : ChartDiskCover X) (ρ : SmoothCoverPartition 𝒟)
    (c : Z1Bdd 𝒟) (i : Fin 𝒟.n) {x : X}
    (hx : x ∈ ((𝒟.innerDisk i : Opens X) : Set X)) :
    sChart 𝒟 ρ c i (extChartAt 𝓘(ℂ) (𝒟.center i) x) =
      ∑ k : Fin 𝒟.n, (ρ.rho k x : ℂ) *
        (if hk : x ∈ ((𝒟.innerDisk k : Opens X) : Set X) then
          (c.1 k i).1.1 ⟨x, Opens.mem_inf.mpr ⟨hk, hx⟩⟩ else 0) := by
  classical
  have hz : extChartAt 𝓘(ℂ) (𝒟.center i) x ∈ chartTarget 𝒟 i :=
    ⟨x, hx, rfl⟩
  rw [sChart_apply_of_mem 𝒟 ρ c i hz]
  apply Finset.sum_congr rfl
  intro k _
  rw [rhoChart_chart_apply 𝒟 ρ k i hx]
  have hxsrc : x ∈ (extChartAt 𝓘(ℂ) (𝒟.center i)).source :=
    𝒟.inner_subset_chart_source i hx
  by_cases hk : x ∈ ((𝒟.innerDisk k : Opens X) : Set X)
  · rw [dif_pos hk]
    congr 1
    have hVsub : (((𝒟.innerDisk k ⊓ 𝒟.innerDisk i : Opens X) : Set X)) ⊆
        (extChartAt 𝓘(ℂ) (𝒟.center i)).source :=
      fun y hy => 𝒟.inner_subset_chart_source i hy.2
    have hxV : x ∈ ((𝒟.innerDisk k ⊓ 𝒟.innerDisk i : Opens X) : Set X) :=
      Opens.mem_inf.mpr ⟨hk, hx⟩
    exact holoRead_chart_apply_of_mem (𝒟.center i) hxsrc hxV ((c.1 k i).1)
  · rw [dif_neg hk]
    have hxV : x ∉ ((𝒟.innerDisk k ⊓ 𝒟.innerDisk i : Opens X) : Set X) :=
      fun h => hk (Opens.mem_inf.mp h).1
    rw [holoRead_chart_apply_of_notMem (𝒟.center i) hxsrc hxV ((c.1 k i).1)]

lemma rho_eq_zero_of_notMem_innerDisk (𝒟 : ChartDiskCover X) (ρ : SmoothCoverPartition 𝒟)
    (k : Fin 𝒟.n) {x : X} (hx : x ∉ ((𝒟.innerDisk k : Opens X) : Set X)) :
    ρ.rho k x = 0 := by
  by_contra hne
  exact hx (ρ.support k (subset_tsupport _ hne))

lemma sChart_chart_sub (𝒟 : ChartDiskCover X) (ρ : SmoothCoverPartition 𝒟)
    (c : Z1Bdd 𝒟) {i j : Fin 𝒟.n} {x : X}
    (hi : x ∈ ((𝒟.innerDisk i : Opens X) : Set X))
    (hj : x ∈ ((𝒟.innerDisk j : Opens X) : Set X)) :
    sChart 𝒟 ρ c j (extChartAt 𝓘(ℂ) (𝒟.center j) x) -
        sChart 𝒟 ρ c i (extChartAt 𝓘(ℂ) (𝒟.center i) x) =
      (c.1 i j).1.1 ⟨x, Opens.mem_inf.mpr ⟨hi, hj⟩⟩ := by
  classical
  rw [sChart_chart_apply 𝒟 ρ c j hj, sChart_chart_apply 𝒟 ρ c i hi, ← Finset.sum_sub_distrib]
  -- cocycle identity
  have hcocy : bddDelta1 𝒟.innerDisk (fun a b => c.1 a b) = 0 := c.2
  have hsum : ∀ k : Fin 𝒟.n,
      (ρ.rho k x : ℂ) *
        (if hk : x ∈ ((𝒟.innerDisk k : Opens X) : Set X) then
          (c.1 k j).1.1 ⟨x, Opens.mem_inf.mpr ⟨hk, hj⟩⟩ else 0) -
      (ρ.rho k x : ℂ) *
        (if hk : x ∈ ((𝒟.innerDisk k : Opens X) : Set X) then
          (c.1 k i).1.1 ⟨x, Opens.mem_inf.mpr ⟨hk, hi⟩⟩ else 0) =
      (ρ.rho k x : ℂ) *
        (c.1 i j).1.1 ⟨x, Opens.mem_inf.mpr ⟨hi, hj⟩⟩ := by
    intro k
    by_cases hk : x ∈ ((𝒟.innerDisk k : Opens X) : Set X)
    · rw [dif_pos hk, dif_pos hk]
      have htri : x ∈ (((𝒟.innerDisk k ⊓ 𝒟.innerDisk i) ⊓ 𝒟.innerDisk j : Opens X) : Set X) :=
        Opens.mem_inf.mpr ⟨Opens.mem_inf.mpr ⟨hk, hi⟩, hj⟩
      have hval : (bddDelta1 𝒟.innerDisk (fun a b => c.1 a b) k i j).1.1
          ⟨x, htri⟩ = 0 := by
        have hki := congrFun (congrFun (congrFun hcocy k) i) j
        have := congrArg (fun f : BddHolo (X := X)
          (((𝒟.innerDisk k ⊓ 𝒟.innerDisk i) ⊓ 𝒟.innerDisk j : Opens X)) =>
            f.1.1 ⟨x, htri⟩) hki
        simpa using this
      have heval := bddDelta1_eval_at 𝒟.innerDisk (fun a b => c.1 a b) k i j ⟨x, htri⟩
      rw [heval] at hval
      have hval' : (c.1 i j).1.1 ⟨x, Opens.mem_inf.mpr ⟨hi, hj⟩⟩ -
          (c.1 k j).1.1 ⟨x, Opens.mem_inf.mpr ⟨hk, hj⟩⟩ +
          (c.1 k i).1.1 ⟨x, Opens.mem_inf.mpr ⟨hk, hi⟩⟩ = 0 := by
        simpa using hval
      have hrel : (c.1 k j).1.1 ⟨x, Opens.mem_inf.mpr ⟨hk, hj⟩⟩ -
          (c.1 k i).1.1 ⟨x, Opens.mem_inf.mpr ⟨hk, hi⟩⟩ =
          (c.1 i j).1.1 ⟨x, Opens.mem_inf.mpr ⟨hi, hj⟩⟩ := by
        linear_combination -hval'
      rw [← mul_sub, hrel]
    · rw [dif_neg hk, dif_neg hk]
      have hrho0 : ρ.rho k x = 0 := rho_eq_zero_of_notMem_innerDisk 𝒟 ρ k hk
      simp [hrho0]
  rw [Finset.sum_congr rfl (fun k _ => hsum k)]
  rw [← Finset.sum_mul]
  have hsum1 : (∑ k : Fin 𝒟.n, (ρ.rho k x : ℂ)) = 1 := by
    have hreal : (∑ k : Fin 𝒟.n, ρ.rho k x) = 1 := ρ.sum_eq_one x
    have hcast : ((∑ k : Fin 𝒟.n, ρ.rho k x : ℝ) : ℂ) = 1 := by
      rw [hreal]
      simp
    simpa [Complex.ofReal_sum] using hcast
  rw [hsum1, one_mul]

lemma sChart_comp_sub_holo (𝒟 : ChartDiskCover X) (ρ : SmoothCoverPartition 𝒟)
    (c : Z1Bdd 𝒟) (j k : Fin 𝒟.n) {z : ℂ} (hz : z ∈ chartOverlap 𝒟 j k) :
    (fun w => sChart 𝒟 ρ c k (chartTransition 𝒟 j k w) -
        sChart 𝒟 ρ c j w) =ᶠ[𝓝 z]
      holoRead (X := X) (𝒟.innerDisk j ⊓ 𝒟.innerDisk k) (𝒟.center j)
        ((c.1 j k).1) := by
  classical
  filter_upwards [eventually_mem_chartOverlap (𝒟 := 𝒟) (i := j) (j := k) hz] with w hw
  let ew := extChartAt 𝓘(ℂ) (𝒟.center j)
  let xw := ew.symm w
  have hwT : w ∈ ew.target := chartTarget_subset_target j hw.1
  have hxwj : xw ∈ ((𝒟.innerDisk j : Opens X) : Set X) :=
    chartOverlap_symm_mem_innerDisk_left hw
  have hxwk : xw ∈ ((𝒟.innerDisk k : Opens X) : Set X) :=
    chartOverlap_symm_mem_innerDisk_right hw
  have hτ : chartTransition 𝒟 j k w = extChartAt 𝓘(ℂ) (𝒟.center k) xw := rfl
  have hw_eq : w = ew xw := (ew.right_inv hwT).symm
  rw [hτ]
  have hsub := sChart_chart_sub 𝒟 ρ c (i := j) (j := k) hxwj hxwk
  rw [← hw_eq] at hsub
  rw [hsub]
  have hxsrc : xw ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).source :=
    𝒟.inner_subset_chart_source j hxwj
  have hxV : xw ∈ ((𝒟.innerDisk j ⊓ 𝒟.innerDisk k : Opens X) : Set X) :=
    Opens.mem_inf.mpr ⟨hxwj, hxwk⟩
  have hholo := holoRead_chart_apply_of_mem (𝒟.center j) hxsrc hxV ((c.1 j k).1)
  rw [← hw_eq] at hholo
  exact hholo.symm

lemma etaChart_transition (𝒟 : ChartDiskCover X) (ρ : SmoothCoverPartition 𝒟)
    (c : Z1Bdd 𝒟) (j k : Fin 𝒟.n) {z : ℂ} (hz : z ∈ chartOverlap 𝒟 j k) :
    etaChart 𝒟 ρ c j z =
      etaChart 𝒟 ρ c k (chartTransition 𝒟 j k z) *
        starRingEnd ℂ (deriv (chartTransition 𝒟 j k) z) := by
  classical
  have hzTj : z ∈ chartTarget 𝒟 j := chartOverlap_mem_chartTarget_left hz
  have hzTj' : z ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target :=
    chartTarget_subset_target j hzTj
  have hτz : chartTransition 𝒟 j k z ∈ chartTarget 𝒟 k :=
    chartTransition_mem_chartTarget j k hz
  have hτzT : chartTransition 𝒟 j k z ∈
      (extChartAt 𝓘(ℂ) (𝒟.center k)).target :=
    chartTarget_subset_target k hτz
  have hFcont : ContDiffAt ℝ (⊤ : ℕ∞) (sChart 𝒟 ρ c k) (chartTransition 𝒟 j k z) :=
    (sChart_contDiffOn 𝒟 ρ c k).contDiffAt ((isOpen_chartTarget 𝒟 k).mem_nhds hτz)
  have hF : DifferentiableAt ℝ (sChart 𝒟 ρ c k) (chartTransition 𝒟 j k z) :=
    hFcont.differentiableAt (by norm_num)
  have hτan : AnalyticAt ℂ (chartTransition 𝒟 j k) z :=
    analyticAt_chartTransition j k hz
  have hτ : DifferentiableAt ℂ (chartTransition 𝒟 j k) z := hτan.differentiableAt
  have hcomp : DifferentiableAt ℝ (fun w => sChart 𝒟 ρ c k (chartTransition 𝒟 j k w)) z :=
    hF.comp z ((differentiableAt_complex_iff_differentiableAt_real.mp hτ).1)
  have hsj : DifferentiableAt ℝ (sChart 𝒟 ρ c j) z :=
    (((sChart_contDiffOn 𝒟 ρ c j).contDiffAt
      ((isOpen_chartTarget 𝒟 j).mem_nhds hzTj))).differentiableAt (by norm_num)
  -- the difference is holomorphic, hence has vanishing `∂̄`
  have hev := sChart_comp_sub_holo 𝒟 ρ c j k hz
  have hUsub : (((𝒟.innerDisk j ⊓ 𝒟.innerDisk k : Opens X) : Set X)) ⊆
      (extChartAt 𝓘(ℂ) (𝒟.center j)).source :=
    fun x hx => 𝒟.inner_subset_chart_source j hx.1
  have hmem : z ∈ chartImage (𝒟.center j) (𝒟.innerDisk j ⊓ 𝒟.innerDisk k : Opens X) := by
    rw [chartImage_innerInter_eq_chartOverlap 𝒟 j k]
    exact hz
  have hAn : AnalyticAt ℂ
      (holoRead (X := X) (𝒟.innerDisk j ⊓ 𝒟.innerDisk k) (𝒟.center j)
        ((c.1 j k).1)) z :=
    analyticAt_holoRead_mem_chartImage (X := X) (𝒟.center j) hUsub ((c.1 j k).1) hmem
  have hDzero : PlanarDbarDisk.dbar
      (fun w => sChart 𝒟 ρ c k (chartTransition 𝒟 j k w) - sChart 𝒟 ρ c j w) z = 0 := by
    rw [dbar_congr_of_eventuallyEq hev]
    exact PlanarDbarDisk.dbar_eq_zero_of_differentiableAt hAn.differentiableAt
  have hsub := PlanarDbarOpenDisk.dbar_sub hcomp hsj
  have hcomp_eq : PlanarDbarDisk.dbar
      (fun w => sChart 𝒟 ρ c k (chartTransition 𝒟 j k w)) z =
      PlanarDbarDisk.dbar (sChart 𝒟 ρ c j) z := by
    have h := hsub
    rw [hDzero] at h
    exact sub_eq_zero.mp h.symm
  have hchain := dbar_comp_analytic (F := sChart 𝒟 ρ c k)
    (τ := chartTransition 𝒟 j k) (z := z) hF hτ
  change PlanarDbarDisk.dbar (sChart 𝒟 ρ c j) z =
    PlanarDbarDisk.dbar (sChart 𝒟 ρ c k) (chartTransition 𝒟 j k z) *
      starRingEnd ℂ (deriv (chartTransition 𝒟 j k) z)
  rw [← hcomp_eq]
  exact hchain

lemma sum_chartCoeff_spanData (𝒟 : ChartDiskCover X) (ρ : SmoothCoverPartition 𝒟)
    (c : Z1Bdd 𝒟) (j : Fin 𝒟.n) {z : ℂ} (hz : z ∈ chartTarget 𝒟 j) :
    ∑ k : Fin 𝒟.n, chartCoeff 𝒟 k j (spanDataFun 𝒟 ρ c k) z =
      etaChart 𝒟 ρ c j z := by
  classical
  let e := extChartAt 𝓘(ℂ) (𝒟.center j)
  let x := e.symm z
  have hzT : z ∈ e.target := chartTarget_subset_target j hz
  have hxVj : x ∈ ((𝒟.innerDisk j : Opens X) : Set X) :=
    extChartAt_symm_mem_innerDisk_of_mem_chartTarget j hz
  have hxsrcj : x ∈ e.source := 𝒟.inner_subset_chart_source j hxVj
  have hcut : cutoff 𝒟 j z = 1 := cutoff_eq_one_on_chartTarget 𝒟 j hz
  have hterm : ∀ k : Fin 𝒟.n, chartCoeff 𝒟 k j (spanDataFun 𝒟 ρ c k) z =
      (ρ.rho k x : ℂ) * etaChart 𝒟 ρ c j z := by
    intro k
    by_cases hxk : x ∈ ((𝒟.innerDisk k : Opens X) : Set X)
    · have hzk : z ∈ chartOverlap 𝒟 j k := ⟨hz, hxk⟩
      have hxsrc : x ∈ (extChartAt 𝓘(ℂ) (𝒟.center k)).source :=
        𝒟.inner_subset_chart_source k hxk
      have hbr : z ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target ∧
          (extChartAt 𝓘(ℂ) (𝒟.center j)).symm z ∈
            (extChartAt 𝓘(ℂ) (𝒟.center k)).source := ⟨hzT, hxsrc⟩
      have hτz : chartTransition 𝒟 j k z = extChartAt 𝓘(ℂ) (𝒟.center k) x := rfl
      have hτtarget : chartTransition 𝒟 j k z ∈ chartTarget 𝒟 k := by
        rw [hτz]
        exact ⟨x, hxk, rfl⟩
      have hcc : chartCoeff 𝒟 k j (spanDataFun 𝒟 ρ c k) z =
          spanDataFun 𝒟 ρ c k (chartTransition 𝒟 j k z) *
            starRingEnd ℂ (deriv (chartTransition 𝒟 j k) z) := by
        show cutoff 𝒟 j z * rawCoeff 𝒟 k j (spanDataFun 𝒟 ρ c k) z = _
        rw [hcut, one_mul]
        unfold rawCoeff
        rw [if_pos hbr]
      rw [hcc]
      have hspan : spanDataFun 𝒟 ρ c k (chartTransition 𝒟 j k z) =
          (ρ.rho k x : ℂ) * etaChart 𝒟 ρ c k (chartTransition 𝒟 j k z) := by
        rw [hτz]
        have hzck : extChartAt 𝓘(ℂ) (𝒟.center k) x ∈ chartTarget 𝒟 k := ⟨x, hxk, rfl⟩
        unfold spanDataFun
        rw [if_pos hzck]
        have hrc : rhoChart 𝒟 ρ k k (extChartAt 𝓘(ℂ) (𝒟.center k) x) = (ρ.rho k x : ℂ) :=
          rhoChart_chart_apply 𝒟 ρ k k hxk
        rw [hrc]
      rw [hspan]
      have heta := etaChart_transition 𝒟 ρ c j k hzk
      rw [heta]
      rw [hτz]
      ring
    · have hrho0 : ρ.rho k x = 0 := rho_eq_zero_of_notMem_innerDisk 𝒟 ρ k hxk
      have hcc0 : chartCoeff 𝒟 k j (spanDataFun 𝒟 ρ c k) z = 0 := by
        show cutoff 𝒟 j z * rawCoeff 𝒟 k j (spanDataFun 𝒟 ρ c k) z = 0
        have hraw0 : rawCoeff 𝒟 k j (spanDataFun 𝒟 ρ c k) z = 0 := by
          unfold rawCoeff
          by_cases hxsrc : (extChartAt 𝓘(ℂ) (𝒟.center j)).symm z ∈
              (extChartAt 𝓘(ℂ) (𝒟.center k)).source
          · have hbr : z ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target ∧
                (extChartAt 𝓘(ℂ) (𝒟.center j)).symm z ∈
                  (extChartAt 𝓘(ℂ) (𝒟.center k)).source := ⟨hzT, hxsrc⟩
            rw [if_pos hbr]
            have hτz : chartTransition 𝒟 j k z = extChartAt 𝓘(ℂ) (𝒟.center k) x := rfl
            have hnotTarget : chartTransition 𝒟 j k z ∉ chartTarget 𝒟 k := by
              rw [hτz]
              intro hmem
              have hpre := extChartAt_symm_mem_innerDisk_of_mem_chartTarget k hmem
              have hleft : (extChartAt 𝓘(ℂ) (𝒟.center k)).symm
                  (extChartAt 𝓘(ℂ) (𝒟.center k) x) = x :=
                (extChartAt 𝓘(ℂ) (𝒟.center k)).left_inv hxsrc
              rw [hleft] at hpre
              exact hxk hpre
            have hspan0 : spanDataFun 𝒟 ρ c k (chartTransition 𝒟 j k z) = 0 := by
              unfold spanDataFun
              rw [if_neg hnotTarget]
            rw [hspan0, zero_mul]
          · have hbr : ¬ (z ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target ∧
                (extChartAt 𝓘(ℂ) (𝒟.center j)).symm z ∈
                  (extChartAt 𝓘(ℂ) (𝒟.center k)).source) := fun h => hxsrc h.2
            rw [if_neg hbr]
        rw [hraw0, mul_zero]
      rw [hcc0, hrho0]
      simp
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  rw [← Finset.sum_mul]
  have hsum : (∑ k : Fin 𝒟.n, (ρ.rho k x : ℂ)) = 1 := by
    have hreal : (∑ k : Fin 𝒟.n, ρ.rho k x) = 1 := ρ.sum_eq_one x
    have hcast : ((∑ k : Fin 𝒟.n, ρ.rho k x : ℝ) : ℂ) = 1 := by
      rw [hreal]
      simp
    simpa [Complex.ofReal_sum] using hcast
  rw [hsum, one_mul]

/-! ### Bounds for the splitting functions -/

lemma holoRead_bddHolo_norm_le {V : Opens X} (p : X) (f : BddHolo (X := X) V) (z : ℂ) :
    ‖holoRead (X := X) V p f.1 z‖ ≤ ‖f‖ := by
  classical
  unfold holoRead
  by_cases hz : (extChartAt 𝓘(ℂ) p).symm z ∈ (V : Set X)
  · rw [extendByZero_apply_of_mem hz]
    exact f.norm_toFun_le ⟨_, hz⟩
  · rw [extendByZero_apply_of_not_mem hz]
    simp [norm_nonneg]

lemma rhoChart_norm_le (𝒟 : ChartDiskCover X) (ρ : SmoothCoverPartition 𝒟)
    (k j : Fin 𝒟.n) (z : ℂ) : ‖rhoChart 𝒟 ρ k j z‖ ≤ 1 := by
  unfold rhoChart
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg k _)]
  exact ρ.le_one k _

lemma sChart_norm_le (𝒟 : ChartDiskCover X) (ρ : SmoothCoverPartition 𝒟)
    (c : Z1Bdd 𝒟) (i : Fin 𝒟.n) {z : ℂ} (hz : z ∈ chartTarget 𝒟 i) :
    ‖sChart 𝒟 ρ c i z‖ ≤ ∑ k : Fin 𝒟.n, ‖c.1 k i‖ := by
  classical
  rw [sChart_apply_of_mem 𝒟 ρ c i hz]
  calc ‖∑ k : Fin 𝒟.n, rhoChart 𝒟 ρ k i z *
        holoRead (X := X) (𝒟.innerDisk k ⊓ 𝒟.innerDisk i) (𝒟.center i)
          ((c.1 k i).1) z‖
      ≤ ∑ k : Fin 𝒟.n, ‖rhoChart 𝒟 ρ k i z *
        holoRead (X := X) (𝒟.innerDisk k ⊓ 𝒟.innerDisk i) (𝒟.center i)
          ((c.1 k i).1) z‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin 𝒟.n, ‖c.1 k i‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      calc ‖rhoChart 𝒟 ρ k i z‖ *
            ‖holoRead (X := X) (𝒟.innerDisk k ⊓ 𝒟.innerDisk i) (𝒟.center i)
              ((c.1 k i).1) z‖
          ≤ 1 * ‖c.1 k i‖ := by
            exact mul_le_mul (rhoChart_norm_le 𝒟 ρ k i z)
              (holoRead_bddHolo_norm_le (𝒟.center i) (c.1 k i) z)
              (norm_nonneg _) zero_le_one
        _ = ‖c.1 k i‖ := one_mul _

/-- The planar representative of the holomorphic coboundary produced by the partition-of-unity
splitting. -/
noncomputable def splitHoloPlanar [CompactSpace X] (𝒟 : ChartDiskCover X)
    (ρ : SmoothCoverPartition 𝒟) (c : Z1Bdd 𝒟) (j : Fin 𝒟.n) : ℂ → ℂ := by
  classical
  exact fun z => if z ∈ chartTarget 𝒟 j then
    (∑ k : Fin 𝒟.n, localSolution 𝒟 k j (spanDataLocal 𝒟 ρ c k) z) -
      sChart 𝒟 ρ c j z else 0

lemma splitHoloPlanar_apply_of_mem [CompactSpace X] (𝒟 : ChartDiskCover X)
    (ρ : SmoothCoverPartition 𝒟) (c : Z1Bdd 𝒟) (j : Fin 𝒟.n) {z : ℂ}
    (hz : z ∈ chartTarget 𝒟 j) :
    splitHoloPlanar 𝒟 ρ c j z =
      (∑ k : Fin 𝒟.n, localSolution 𝒟 k j (spanDataLocal 𝒟 ρ c k) z) -
        sChart 𝒟 ρ c j z := by
  classical
  simp [splitHoloPlanar, hz]

lemma splitHoloPlanar_apply_of_notMem [CompactSpace X] (𝒟 : ChartDiskCover X)
    (ρ : SmoothCoverPartition 𝒟) (c : Z1Bdd 𝒟) (j : Fin 𝒟.n) {z : ℂ}
    (hz : z ∉ chartTarget 𝒟 j) :
    splitHoloPlanar 𝒟 ρ c j z = 0 := by
  classical
  simp [splitHoloPlanar, hz]

lemma splitHoloPlanar_differentiableAt_complex [CompactSpace X]
    (𝒟 : ChartDiskCover X) (ρ : SmoothCoverPartition 𝒟) (c : Z1Bdd 𝒟)
    (j : Fin 𝒟.n) {z : ℂ} (hz : z ∈ chartTarget 𝒟 j) :
    DifferentiableAt ℂ (splitHoloPlanar 𝒟 ρ c j) z := by
  classical
  let F : ℂ → ℂ := fun w =>
    (∑ k : Fin 𝒟.n, localSolution 𝒟 k j (spanDataLocal 𝒟 ρ c k) w) -
      sChart 𝒟 ρ c j w
  have hev : splitHoloPlanar 𝒟 ρ c j =ᶠ[𝓝 z] F := by
    filter_upwards [(isOpen_chartTarget 𝒟 j).mem_nhds hz] with w hw
    exact splitHoloPlanar_apply_of_mem 𝒟 ρ c j hw
  have hsumdiff : DifferentiableAt ℝ
      (fun w => ∑ k : Fin 𝒟.n, localSolution 𝒟 k j (spanDataLocal 𝒟 ρ c k) w) z :=
    DifferentiableAt.fun_sum (u := Finset.univ)
      (A := fun k w => localSolution 𝒟 k j (spanDataLocal 𝒟 ρ c k) w)
      (fun k _ => localSolution_differentiableAt_real 𝒟 k j _ z)
  have hsdiff : DifferentiableAt ℝ (sChart 𝒟 ρ c j) z :=
    (((sChart_contDiffOn 𝒟 ρ c j).contDiffAt
      ((isOpen_chartTarget 𝒟 j).mem_nhds hz))).differentiableAt (by norm_num)
  have hdiffF : DifferentiableAt ℝ F z := hsumdiff.sub hsdiff
  have hdiff : DifferentiableAt ℝ (splitHoloPlanar 𝒟 ρ c j) z :=
    hdiffF.congr_of_eventuallyEq hev
  have hdbar : PlanarDbarDisk.dbar (splitHoloPlanar 𝒟 ρ c j) z = 0 := by
    rw [dbar_congr_of_eventuallyEq hev]
    have hsumdbar : PlanarDbarDisk.dbar
        (fun w => ∑ k : Fin 𝒟.n, localSolution 𝒟 k j (spanDataLocal 𝒟 ρ c k) w) z =
        ∑ k : Fin 𝒟.n, chartCoeff 𝒟 k j (spanDataFun 𝒟 ρ c k) z := by
      rw [PlanarCousin.dbar_finset_sum Finset.univ
        (fun k w => localSolution 𝒟 k j (spanDataLocal 𝒟 ρ c k) w)
        (fun k _ => localSolution_differentiableAt_real 𝒟 k j _ z)]
      apply Finset.sum_congr rfl
      intro k _
      rw [localSolution_dbar]
      rfl
    have hsub := PlanarDbarOpenDisk.dbar_sub hsumdiff hsdiff
    change PlanarDbarDisk.dbar
      (fun w => (∑ k : Fin 𝒟.n, localSolution 𝒟 k j (spanDataLocal 𝒟 ρ c k) w) -
        sChart 𝒟 ρ c j w) z = 0
    rw [hsub, hsumdbar, sum_chartCoeff_spanData 𝒟 ρ c j hz]
    unfold etaChart
    ring
  exact PlanarCousin.differentiableAt_of_dbar_eq_zero_local hdiff hdbar

lemma splitHoloPlanar_analyticOn [CompactSpace X] (𝒟 : ChartDiskCover X)
    (ρ : SmoothCoverPartition 𝒟) (c : Z1Bdd 𝒟) (j : Fin 𝒟.n) :
    AnalyticOn ℂ (splitHoloPlanar 𝒟 ρ c j) (chartTarget 𝒟 j) := by
  have hdiff : DifferentiableOn ℂ (splitHoloPlanar 𝒟 ρ c j) (chartTarget 𝒟 j) :=
    fun z hz => (splitHoloPlanar_differentiableAt_complex 𝒟 ρ c j hz).differentiableWithinAt
  exact hdiff.analyticOn (isOpen_chartTarget 𝒟 j)

lemma splitHoloPlanar_bdd [CompactSpace X] (𝒟 : ChartDiskCover X)
    (ρ : SmoothCoverPartition 𝒟) (c : Z1Bdd 𝒟) (j : Fin 𝒟.n) :
    ∃ C : ℝ, ∀ z ∈ chartTarget 𝒟 j, ‖splitHoloPlanar 𝒟 ρ c j z‖ ≤ C := by
  classical
  have hloc : ∀ k : Fin 𝒟.n, ∃ C, ∀ z : ℂ,
      ‖localSolution 𝒟 k j (spanDataLocal 𝒟 ρ c k) z‖ ≤ C :=
    fun k => localSolution_bdd 𝒟 k j (spanDataLocal 𝒟 ρ c k)
  choose Cl hCl using hloc
  refine ⟨(∑ k : Fin 𝒟.n, Cl k) + (∑ k : Fin 𝒟.n, ‖c.1 k j‖), fun z hz => ?_⟩
  rw [splitHoloPlanar_apply_of_mem 𝒟 ρ c j hz]
  calc ‖(∑ k : Fin 𝒟.n, localSolution 𝒟 k j (spanDataLocal 𝒟 ρ c k) z) -
        sChart 𝒟 ρ c j z‖
      ≤ ‖∑ k : Fin 𝒟.n, localSolution 𝒟 k j (spanDataLocal 𝒟 ρ c k) z‖ +
          ‖sChart 𝒟 ρ c j z‖ := norm_sub_le _ _
    _ ≤ (∑ k : Fin 𝒟.n, Cl k) + (∑ k : Fin 𝒟.n, ‖c.1 k j‖) := by
      gcongr
      · calc ‖∑ k : Fin 𝒟.n, localSolution 𝒟 k j (spanDataLocal 𝒟 ρ c k) z‖
            ≤ ∑ k : Fin 𝒟.n, ‖localSolution 𝒟 k j (spanDataLocal 𝒟 ρ c k) z‖ :=
              norm_sum_le _ _
          _ ≤ ∑ k : Fin 𝒟.n, Cl k := Finset.sum_le_sum fun k _ => hCl k z
      · exact sChart_norm_le 𝒟 ρ c j hz

lemma splitHoloPlanar_mem_BddHol [CompactSpace X] (𝒟 : ChartDiskCover X)
    (ρ : SmoothCoverPartition 𝒟) (c : Z1Bdd 𝒟) (j : Fin 𝒟.n) :
    splitHoloPlanar 𝒟 ρ c j ∈
      BddHolCarrier (chartImage (𝒟.center j) ((𝒟.innerDisk j : Opens X))) := by
  rw [chartImage_innerDisk_eq_chartTarget 𝒟 j]
  refine ⟨splitHoloPlanar_analyticOn 𝒟 ρ c j, ?_, ?_⟩
  · intro z hz
    exact splitHoloPlanar_apply_of_notMem 𝒟 ρ c j hz
  · exact splitHoloPlanar_bdd 𝒟 ρ c j

/-- The bounded holomorphic degree-zero cochain produced by the partition-of-unity splitting. -/
noncomputable def splitHolo [CompactSpace X] (𝒟 : ChartDiskCover X)
    (ρ : SmoothCoverPartition 𝒟) (c : Z1Bdd 𝒟) (j : Fin 𝒟.n) :
    BddHolo (X := X) (𝒟.innerDisk j) :=
  ofPlanar (𝒟.center j)
    (fun x hx => 𝒟.inner_subset_chart_source j hx)
    ⟨splitHoloPlanar 𝒟 ρ c j, splitHoloPlanar_mem_BddHol 𝒟 ρ c j⟩

lemma splitHolo_apply [CompactSpace X] (𝒟 : ChartDiskCover X)
    (ρ : SmoothCoverPartition 𝒟) (c : Z1Bdd 𝒟) (j : Fin 𝒟.n)
    (x : (𝒟.innerDisk j : Opens X)) :
    ((splitHolo 𝒟 ρ c j).1.1 x) =
      splitHoloPlanar 𝒟 ρ c j (extChartAt 𝓘(ℂ) (𝒟.center j) x) := rfl

/-- The bounded holomorphic degree-zero cochain for the splitting. -/
noncomputable def splitCochain0 [CompactSpace X] (𝒟 : ChartDiskCover X)
    (ρ : SmoothCoverPartition 𝒟) (c : Z1Bdd 𝒟) : BddCochain0 𝒟 :=
  fun j => splitHolo 𝒟 ρ c j

lemma bddHolo_finset_sum_apply {ι : Type*} {U : Opens X} (s : Finset ι)
    (f : ι → BddHolo (X := X) U) (x : U) :
    ((∑ i ∈ s, f i).1.1 x) = ∑ i ∈ s, (f i).1.1 x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, bddHolo_value_add, ih]

lemma splitCochain0_delta_eq [CompactSpace X] (𝒟 : ChartDiskCover X)
    (ρ : SmoothCoverPartition 𝒟) (c : Z1Bdd 𝒟) :
    deltaBdd 𝒟 (splitCochain0 𝒟 ρ c) =
      (∑ k : Fin 𝒟.n, localCocycle 𝒟 k (spanDataLocal 𝒟 ρ c k)) - c := by
  classical
  apply Subtype.ext
  funext i j
  apply Subtype.ext
  apply Subtype.ext
  funext x
  -- left side: evaluate `δ⁰` of the splitting cochain
  change ((delta0 𝒟 (splitCochain0 𝒟 ρ c) i j).1.1 x) =
    (((((∑ k : Fin 𝒟.n, localCocycle 𝒟 k (spanDataLocal 𝒟 ρ c k)) - c :
      Z1Bdd 𝒟).1 : BddCochain1 𝒟) i j).1.1 x)
  rw [delta0_apply, bddHolo_value_sub, bddHolo_restrict_apply_value,
    bddHolo_restrict_apply_value]
  change ((splitHolo 𝒟 ρ c j).1.1 ⟨x.1, x.2.2⟩) -
      ((splitHolo 𝒟 ρ c i).1.1 ⟨x.1, x.2.1⟩) = _
  rw [splitHolo_apply, splitHolo_apply]
  have hxjT : extChartAt 𝓘(ℂ) (𝒟.center j) (x : X) ∈ chartTarget 𝒟 j :=
    ⟨(x : X), x.2.2, rfl⟩
  have hxiT : extChartAt 𝓘(ℂ) (𝒟.center i) (x : X) ∈ chartTarget 𝒟 i :=
    ⟨(x : X), x.2.1, rfl⟩
  rw [splitHoloPlanar_apply_of_mem 𝒟 ρ c j hxjT,
    splitHoloPlanar_apply_of_mem 𝒟 ρ c i hxiT]
  -- identify the right side
  have hR : (((((∑ k : Fin 𝒟.n, localCocycle 𝒟 k (spanDataLocal 𝒟 ρ c k)) - c :
      Z1Bdd 𝒟).1 : BddCochain1 𝒟) i j).1.1 x) =
      (∑ k : Fin 𝒟.n,
        ((cocycleComponent 𝒟 k i j (spanDataLocal 𝒟 ρ c k)).1.1 x)) -
        (c.1 i j).1.1 x := by
    simp only [Submodule.coe_sub, Pi.sub_apply, bddHolo_value_sub,
      Submodule.coe_sum, Finset.sum_apply]
    congr 1
    apply bddHolo_finset_sum_apply
  rw [hR]
  -- compare the sums and use the cocycle difference formula
  have hcomp : ∀ k : Fin 𝒟.n,
      ((cocycleComponent 𝒟 k i j (spanDataLocal 𝒟 ρ c k)).1.1 x) =
        localSolution 𝒟 k j (spanDataLocal 𝒟 ρ c k)
            (extChartAt 𝓘(ℂ) (𝒟.center j) (x : X)) -
          localSolution 𝒟 k i (spanDataLocal 𝒟 ρ c k)
            (extChartAt 𝓘(ℂ) (𝒟.center i) (x : X)) := by
    intro k
    exact cocycleComponent_apply_sub 𝒟 k i j (spanDataLocal 𝒟 ρ c k) x
  rw [Finset.sum_congr rfl (fun k _ => hcomp k)]
  rw [Finset.sum_sub_distrib]
  have hs := sChart_chart_sub 𝒟 ρ c (i := i) (j := j) x.2.1 x.2.2
  -- rewrite `sChart j (e_j x)` and `sChart i (e_i x)` in the goal
  have hs' : sChart 𝒟 ρ c j (extChartAt 𝓘(ℂ) (𝒟.center j) (x : X)) -
      sChart 𝒟 ρ c i (extChartAt 𝓘(ℂ) (𝒟.center i) (x : X)) =
      (c.1 i j).1.1 ⟨x.1, Opens.mem_inf.mpr ⟨x.2.1, x.2.2⟩⟩ := hs
  have hxij : (⟨x.1, Opens.mem_inf.mpr ⟨x.2.1, x.2.2⟩⟩ :
      ↥(((𝒟.innerDisk i ⊓ 𝒟.innerDisk j : Opens X) : Set X))) = x := rfl
  rw [hxij] at hs'
  -- final algebra
  rw [← hs']
  ring

/-! ### The partition-of-unity spanning theorem -/

lemma h1BddMk_sub (𝒟 : ChartDiskCover X) (x y : Z1Bdd 𝒟) :
    h1BddMk 𝒟 (x - y) = h1BddMk 𝒟 x - h1BddMk 𝒟 y := by
  change (Submodule.mkQ (LinearMap.range (deltaBdd 𝒟).toLinearMap)) (x - y) =
    (Submodule.mkQ (LinearMap.range (deltaBdd 𝒟).toLinearMap)) x -
      (Submodule.mkQ (LinearMap.range (deltaBdd 𝒟).toLinearMap)) y
  exact map_sub (Submodule.mkQ (LinearMap.range (deltaBdd 𝒟).toLinearMap)) x y

lemma h1BddMk_sum {ι : Type*} (𝒟 : ChartDiskCover X) (s : Finset ι)
    (f : ι → Z1Bdd 𝒟) :
    h1BddMk 𝒟 (∑ i ∈ s, f i) = ∑ i ∈ s, h1BddMk 𝒟 (f i) := by
  change (Submodule.mkQ (LinearMap.range (deltaBdd 𝒟).toLinearMap))
      (∑ i ∈ s, f i) = ∑ i ∈ s,
        (Submodule.mkQ (LinearMap.range (deltaBdd 𝒟).toLinearMap)) (f i)
  exact map_sum (Submodule.mkQ (LinearMap.range (deltaBdd 𝒟).toLinearMap)) f s

/-- **Spanning by compactly supported local data.**  For any smooth partition of unity `ρ`
subordinate to the inner cover, every bounded holomorphic Čech class is a sum of the classes of
the local compactly supported pieces `ρ_k η_k`, where `η = ∂̄ s` is the glued `(0,1)`-datum of the
partition-of-unity splitting. -/
theorem spanning_of_partition [CompactSpace X] (𝒟 : ChartDiskCover X)
    (ρ : SmoothCoverPartition 𝒟) (c : Z1Bdd 𝒟) :
    h1BddMk 𝒟 c =
      ∑ k : Fin 𝒟.n, localClass 𝒟 k (spanDataLocal 𝒟 ρ c k) := by
  have hEq := splitCochain0_delta_eq 𝒟 ρ c
  have hq0 : h1BddMk 𝒟 (deltaBdd 𝒟 (splitCochain0 𝒟 ρ c)) = 0 := by
    rw [h1BddMk_eq]
    exact (Submodule.Quotient.mk_eq_zero
      (p := LinearMap.range (deltaBdd 𝒟).toLinearMap)).mpr
      ⟨splitCochain0 𝒟 ρ c, rfl⟩
  rw [hEq, h1BddMk_sub] at hq0
  have hsum : h1BddMk 𝒟
      (∑ k : Fin 𝒟.n, localCocycle 𝒟 k (spanDataLocal 𝒟 ρ c k)) =
      ∑ k : Fin 𝒟.n, localClass 𝒟 k (spanDataLocal 𝒟 ρ c k) := by
    rw [h1BddMk_sum]
    rfl
  rw [hsum] at hq0
  exact (sub_eq_zero.mp hq0).symm

/-- Existence form of the spanning theorem: for every chart-disk cover and bounded cocycle there
exists a smooth partition of unity subordinate to the inner cover such that the class is the sum
of the classes of compactly supported local data in the individual chart disks. -/
theorem exists_localClass_spanning [CompactSpace X] (𝒟 : ChartDiskCover X) (c : Z1Bdd 𝒟) :
    ∃ ρ : SmoothCoverPartition 𝒟,
      h1BddMk 𝒟 c =
        ∑ k : Fin 𝒟.n, localClass 𝒟 k (spanDataLocal 𝒟 ρ c k) := by
  obtain ⟨ρ⟩ := exists_smoothCoverPartition 𝒟
  exact ⟨ρ, spanning_of_partition 𝒟 ρ c⟩

/-! ### Boundedness of the local map in the sup norm -/

lemma cutoff_norm_le (𝒟 : ChartDiskCover X) (j : Fin 𝒟.n) (w : ℂ) :
    ‖cutoff 𝒟 j w‖ ≤ 1 := by
  unfold cutoff
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (cutoffBump 𝒟 j).nonneg]
  exact (cutoffBump 𝒟 j).le_one

lemma exists_bound_chartTransition_deriv (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n)
    (K : Set ℂ) (hK : IsCompact K) (hKsub : K ⊆ chartTarget 𝒟 k) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w : ℂ,
      w ∈ Metric.closedBall (extChartAt 𝓘(ℂ) (𝒟.center j) (𝒟.center j))
          (cutoffRadius 𝒟 j) →
      (extChartAt 𝓘(ℂ) (𝒟.center j)).symm w ∈
          (extChartAt 𝓘(ℂ) (𝒟.center k)).source →
      chartTransition 𝒟 j k w ∈ K →
      ‖deriv (chartTransition 𝒟 j k) w‖ ≤ D := by
  classical
  let ej := extChartAt 𝓘(ℂ) (𝒟.center j)
  let ek := extChartAt 𝓘(ℂ) (𝒟.center k)
  let Kj := Metric.closedBall (ej (𝒟.center j)) (cutoffRadius 𝒟 j)
  let Sj : Set X := ej.symm '' Kj
  let Sk : Set X := ek.symm '' K
  have hKj_target : Kj ⊆ ej.target := closedBall_cutoffRadius_subset_target 𝒟 j
  have hK_target : K ⊆ ek.target := hKsub.trans (chartTarget_subset_target k)
  have hSj_comp : IsCompact Sj :=
    hKj_target |> fun hsub => (isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := 𝓘(ℂ)) (𝒟.center j)).mono hsub)
  have hSk_comp : IsCompact Sk :=
    hK.image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := 𝓘(ℂ)) (𝒟.center k)).mono hK_target)
  have hSj_src : Sj ⊆ ej.source := by
    rintro x ⟨z, hz, rfl⟩
    exact ej.map_target (hKj_target hz)
  have hSk_src : Sk ⊆ ek.source := by
    rintro x ⟨z, hz, rfl⟩
    exact ek.map_target (hK_target hz)
  let W : Set ℂ := ej '' (Sj ∩ Sk)
  have hW_comp : IsCompact W := by
    refine (hSj_comp.inter_right hSk_comp.isClosed).image_of_continuousOn ?_
    exact (continuousOn_extChartAt (I := 𝓘(ℂ)) (𝒟.center j)).mono
      ((Set.inter_subset_left).trans hSj_src)
  have hderiv_cont : ContinuousOn (fun w => deriv (chartTransition 𝒟 j k) w) W := by
    intro w hw
    rcases hw with ⟨x, hxint, rfl⟩
    have hx_j : x ∈ ej.source := hSj_src hxint.1
    have hx_k : x ∈ ek.source := hSk_src hxint.2
    have hwT : ej x ∈ ej.target := ej.map_source hx_j
    have hτan : AnalyticAt ℂ (chartTransition 𝒟 j k) (ej x) := by
      refine analyticAt_chartTransition_aux (𝒟.center k) (𝒟.center j) hwT ?_
      rw [ej.left_inv hx_j]
      exact hx_k
    exact (hτan.deriv.continuousAt).continuousWithinAt
  obtain ⟨D0, hD0⟩ := hW_comp.exists_bound_of_continuousOn hderiv_cont
  refine ⟨max D0 0, le_max_right _ _, fun w hwball hxsrc hτK => ?_⟩
  have hwt : w ∈ ej.target := hKj_target hwball
  have hx_j : ej.symm w ∈ ej.source := ej.map_target hwt
  have hx_k : ej.symm w ∈ ek.source := hxsrc
  have hright : ej (ej.symm w) = w := ej.right_inv hwt
  have hτval : chartTransition 𝒟 j k w = ek (ej.symm w) := rfl
  have hleft : ek.symm (chartTransition 𝒟 j k w) = ej.symm w := by
    rw [hτval]
    exact ek.left_inv hx_k
  have hxSj : ej.symm w ∈ Sj := ⟨w, hwball, rfl⟩
  have hxSk : ej.symm w ∈ Sk := ⟨chartTransition 𝒟 j k w, hτK, hleft⟩
  have hwW : w ∈ W := ⟨ej.symm w, ⟨hxSj, hxSk⟩, hright⟩
  exact (hD0 w hwW).trans (le_max_left _ _)

lemma exists_bound_chartCoeff (𝒟 : ChartDiskCover X) (k : Fin 𝒟.n)
    (K : Set ℂ) (hK : IsCompact K) (hKsub : K ⊆ chartTarget 𝒟 k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : LocalData 𝒟 k), tsupport g.toFun ⊆ K → ∀ j : Fin 𝒟.n,
      PlanarDbarBounded.supNorm (chartCoeff 𝒟 k j g.toFun) ≤
        C * PlanarDbarBounded.supNorm g.toFun := by
  classical
  have hD : ∀ j : Fin 𝒟.n, ∃ D : ℝ, 0 ≤ D ∧ ∀ w : ℂ,
      w ∈ Metric.closedBall (extChartAt 𝓘(ℂ) (𝒟.center j) (𝒟.center j))
          (cutoffRadius 𝒟 j) →
      (extChartAt 𝓘(ℂ) (𝒟.center j)).symm w ∈
          (extChartAt 𝓘(ℂ) (𝒟.center k)).source →
      chartTransition 𝒟 j k w ∈ K →
      ‖deriv (chartTransition 𝒟 j k) w‖ ≤ D :=
    fun j => exists_bound_chartTransition_deriv 𝒟 k j K hK hKsub
  choose D hDnonneg hD using hD
  refine ⟨∑ j : Fin 𝒟.n, D j, Finset.sum_nonneg fun j _ => hDnonneg j, fun g hgsupp j => ?_⟩
  have hDle : D j ≤ ∑ l : Fin 𝒟.n, D l :=
    Finset.single_le_sum (fun l _ => hDnonneg l) (Finset.mem_univ j)
  have hgsmooth := g.toFun_mem.1
  have hgcomp := g.toFun_mem.2.1
  have hsup_nonneg : 0 ≤ PlanarDbarBounded.supNorm g.toFun :=
    PlanarDbarBounded.supNorm_nonneg
      (PlanarDbarBounded.bddAbove_range_norm_of_hasCompactSupport hgsmooth.continuous hgcomp)
  have hsup_nonneg' : 0 ≤ PlanarDbarBounded.supNorm g.toFun := hsup_nonneg
  have hbound : ∀ w : ℂ,
      ‖chartCoeff 𝒟 k j g.toFun w‖ ≤
        (∑ l : Fin 𝒟.n, D l) * PlanarDbarBounded.supNorm g.toFun := by
    intro w
    by_cases hc0 : cutoff 𝒟 j w = 0
    · simp [chartCoeff, hc0]
      exact mul_nonneg (Finset.sum_nonneg fun l _ => hDnonneg l) hsup_nonneg
    · have hwball : w ∈ Metric.closedBall
          (extChartAt 𝓘(ℂ) (𝒟.center j) (𝒟.center j)) (cutoffRadius 𝒟 j) := by
        by_contra hw
        apply hc0
        have hnot : w ∉ tsupport (cutoff 𝒟 j) := by
          intro hmem
          exact hw (cutoff_tsupport_subset 𝒟 j hmem)
        exact image_eq_zero_of_notMem_tsupport hnot
      have hzt : w ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target :=
        closedBall_cutoffRadius_subset_target 𝒟 j hwball
      have hrawbound : ‖rawCoeff 𝒟 k j g.toFun w‖ ≤
          (∑ l : Fin 𝒟.n, D l) * PlanarDbarBounded.supNorm g.toFun := by
        classical
        unfold rawCoeff
        by_cases hbr : w ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).target ∧
            (extChartAt 𝓘(ℂ) (𝒟.center j)).symm w ∈
              (extChartAt 𝓘(ℂ) (𝒟.center k)).source
        · rw [if_pos hbr]
          rw [norm_mul]
          have hconj : ‖starRingEnd ℂ (deriv (chartTransition 𝒟 j k) w)‖ =
              ‖deriv (chartTransition 𝒟 j k) w‖ := by
            change ‖conj (deriv (chartTransition 𝒟 j k) w)‖ = _
            exact Complex.norm_conj _
          rw [hconj]
          by_cases hmem : chartTransition 𝒟 j k w ∈ tsupport g.toFun
          · have hKmem : chartTransition 𝒟 j k w ∈ K := hgsupp hmem
            have hτder := hD j w hwball hbr.2 hKmem
            have hgval : ‖g.toFun (chartTransition 𝒟 j k w)‖ ≤
                PlanarDbarBounded.supNorm g.toFun :=
              PlanarDbarBounded.norm_le_supNorm hgsmooth.continuous hgcomp _
            have hτder' : ‖deriv (chartTransition 𝒟 j k) w‖ ≤ ∑ l, D l :=
              (hτder).trans hDle
            calc ‖g.toFun (chartTransition 𝒟 j k w)‖ *
                  ‖deriv (chartTransition 𝒟 j k) w‖
                ≤ PlanarDbarBounded.supNorm g.toFun * (∑ l, D l) :=
                  mul_le_mul hgval hτder' (norm_nonneg _) hsup_nonneg
              _ = (∑ l, D l) * PlanarDbarBounded.supNorm g.toFun := by ring
          · have hg0 : g.toFun (chartTransition 𝒟 j k w) = 0 :=
              image_eq_zero_of_notMem_tsupport hmem
            rw [hg0]
            simp only [norm_zero, zero_mul]
            exact mul_nonneg (Finset.sum_nonneg fun l _ => hDnonneg l) hsup_nonneg
        · rw [if_neg hbr, norm_zero]
          exact mul_nonneg (Finset.sum_nonneg fun l _ => hDnonneg l) hsup_nonneg
      have hcut := cutoff_norm_le 𝒟 j w
      have hchart : chartCoeff 𝒟 k j g.toFun w =
          cutoff 𝒟 j w * rawCoeff 𝒟 k j g.toFun w := rfl
      rw [hchart, norm_mul]
      calc ‖cutoff 𝒟 j w‖ * ‖rawCoeff 𝒟 k j g.toFun w‖
          ≤ 1 * ((∑ l : Fin 𝒟.n, D l) * PlanarDbarBounded.supNorm g.toFun) :=
            mul_le_mul hcut hrawbound (norm_nonneg _) zero_le_one
        _ = (∑ l : Fin 𝒟.n, D l) * PlanarDbarBounded.supNorm g.toFun := one_mul _
  refine ciSup_le (fun w => ?_)
  exact hbound w

lemma exists_bound_localSolution (𝒟 : ChartDiskCover X) (k j : Fin 𝒟.n)
    (K : Set ℂ) (hK : IsCompact K) (hKsub : K ⊆ chartTarget 𝒟 k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : LocalData 𝒟 k), tsupport g.toFun ⊆ K →
      ∀ z : ℂ, ‖localSolution 𝒟 k j g z‖ ≤ C * PlanarDbarBounded.supNorm g.toFun := by
  classical
  obtain ⟨B, hBnonneg, hB⟩ := exists_bound_chartCoeff 𝒟 k K hK hKsub
  obtain ⟨L, hLnonneg, hL⟩ := PlanarDbarBounded.exists_bound_compactSupportSolution
    (K := Metric.closedBall (extChartAt 𝓘(ℂ) (𝒟.center j) (𝒟.center j))
      (cutoffRadius 𝒟 j)) (isCompact_closedBall _ _)
  refine ⟨L * B, mul_nonneg hLnonneg hBnonneg, fun g hgsupp z => ?_⟩
  have hsub : tsupport ((chartCoeffLinear 𝒟 k j g : PlanarDbarBounded.CcSmooth) : ℂ → ℂ) ⊆
      Metric.closedBall (extChartAt 𝓘(ℂ) (𝒟.center j) (𝒟.center j))
        (cutoffRadius 𝒟 j) := by
    simpa [chartCoeffLinear, chartCoeffCc_coe] using
      chartCoeff_tsupport_subset 𝒟 k j g.toFun
  have h1 := hL (chartCoeffLinear 𝒟 k j g) hsub z
  have h2 := hB g hgsupp j
  have hsup_eq : PlanarDbarBounded.supNorm
      ((chartCoeffLinear 𝒟 k j g : PlanarDbarBounded.CcSmooth) : ℂ → ℂ) =
      PlanarDbarBounded.supNorm (chartCoeff 𝒟 k j g.toFun) := by
    simp [chartCoeffLinear, chartCoeffCc_coe]
  have hloc : localSolution 𝒟 k j g =
      PlanarDbarBounded.compactSupportSolution (chartCoeffLinear 𝒟 k j g) := rfl
  rw [hloc]
  calc ‖PlanarDbarBounded.compactSupportSolution (chartCoeffLinear 𝒟 k j g) z‖
      ≤ L * PlanarDbarBounded.supNorm
          ((chartCoeffLinear 𝒟 k j g : PlanarDbarBounded.CcSmooth) : ℂ → ℂ) := h1
    _ = L * PlanarDbarBounded.supNorm (chartCoeff 𝒟 k j g.toFun) := by rw [hsup_eq]
    _ ≤ L * (B * PlanarDbarBounded.supNorm g.toFun) :=
        mul_le_mul_of_nonneg_left h2 hLnonneg
    _ = (L * B) * PlanarDbarBounded.supNorm g.toFun := by ring

lemma bddHolo_norm_le_of_pointwise {U : Opens X} {f : BddHolo (X := X) U} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ x : U, ‖f.1.1 x‖ ≤ M) : ‖f‖ ≤ M := by
  rw [BddHolo.norm_def]
  refine (BoundedContinuousFunction.norm_le hM).mpr fun x => ?_
  change ‖f.1.1 x‖ ≤ M
  exact h x

lemma bddCochain1_norm_le (𝒟 : ChartDiskCover X) {f : BddCochain1 𝒟} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i j : Fin 𝒟.n, ‖f i j‖ ≤ M) : ‖f‖ ≤ M := by
  rw [pi_norm_le_iff_of_nonneg hM]
  intro i
  rw [pi_norm_le_iff_of_nonneg hM]
  intro j
  exact h i j

/-- **Sup-norm boundedness of the local cocycle map.**  On data supported in a fixed compact
subset `K` of a chart target, the local cocycle is bounded in the Čech sup norm by a constant
times the sup norm of the datum. -/
theorem exists_bound_localCocycle [CompactSpace X] (𝒟 : ChartDiskCover X) (k : Fin 𝒟.n)
    (K : Set ℂ) (hK : IsCompact K) (hKsub : K ⊆ chartTarget 𝒟 k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : LocalData 𝒟 k), tsupport g.toFun ⊆ K →
      ‖localCocycle 𝒟 k g‖ ≤ C * PlanarDbarBounded.supNorm g.toFun := by
  classical
  have hloc : ∀ j : Fin 𝒟.n, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : LocalData 𝒟 k), tsupport g.toFun ⊆ K →
        ∀ z : ℂ, ‖localSolution 𝒟 k j g z‖ ≤ C * PlanarDbarBounded.supNorm g.toFun :=
    fun j => exists_bound_localSolution 𝒟 k j K hK hKsub
  choose Lj hLjnonneg hLj using hloc
  let Ctot : ℝ := 2 * ∑ l : Fin 𝒟.n, Lj l
  have hCtot_nonneg : 0 ≤ Ctot := by
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun l _ => hLjnonneg l)
  refine ⟨Ctot, hCtot_nonneg, fun g hgsupp => ?_⟩
  have hgsmooth := g.toFun_mem.1
  have hgcomp := g.toFun_mem.2.1
  have hsup_nonneg : 0 ≤ PlanarDbarBounded.supNorm g.toFun :=
    PlanarDbarBounded.supNorm_nonneg
      (PlanarDbarBounded.bddAbove_range_norm_of_hasCompactSupport hgsmooth.continuous hgcomp)
  have hM_nonneg : 0 ≤ Ctot * PlanarDbarBounded.supNorm g.toFun :=
    mul_nonneg hCtot_nonneg hsup_nonneg
  have hcomp_bound : ∀ i j : Fin 𝒟.n,
      ‖cocycleComponent 𝒟 k i j g‖ ≤ Ctot * PlanarDbarBounded.supNorm g.toFun := by
    intro i j
    refine bddHolo_norm_le_of_pointwise hM_nonneg fun x => ?_
    rw [cocycleComponent_apply_sub]
    have hi := hLj i g hgsupp
    have hj := hLj j g hgsupp
    have hsingle_ij : Lj i + Lj j ≤ Ctot := by
      have hi_le : Lj i ≤ ∑ l : Fin 𝒟.n, Lj l :=
        Finset.single_le_sum (fun l _ => hLjnonneg l) (Finset.mem_univ i)
      have hj_le : Lj j ≤ ∑ l : Fin 𝒟.n, Lj l :=
        Finset.single_le_sum (fun l _ => hLjnonneg l) (Finset.mem_univ j)
      unfold Ctot
      linarith
    calc ‖localSolution 𝒟 k j g (extChartAt 𝓘(ℂ) (𝒟.center j) (x : X)) -
          localSolution 𝒟 k i g (extChartAt 𝓘(ℂ) (𝒟.center i) (x : X))‖
        ≤ ‖localSolution 𝒟 k j g (extChartAt 𝓘(ℂ) (𝒟.center j) (x : X))‖ +
            ‖localSolution 𝒟 k i g (extChartAt 𝓘(ℂ) (𝒟.center i) (x : X))‖ :=
          norm_sub_le _ _
      _ ≤ Lj j * PlanarDbarBounded.supNorm g.toFun +
            Lj i * PlanarDbarBounded.supNorm g.toFun :=
          add_le_add (hj _) (hi _)
      _ = (Lj i + Lj j) * PlanarDbarBounded.supNorm g.toFun := by ring
      _ ≤ Ctot * PlanarDbarBounded.supNorm g.toFun :=
          mul_le_mul_of_nonneg_right hsingle_ij hsup_nonneg
  show ‖(localCocycle 𝒟 k g : BddCochain1 𝒟)‖ ≤ Ctot * PlanarDbarBounded.supNorm g.toFun
  exact bddCochain1_norm_le 𝒟 hM_nonneg fun i j => hcomp_bound i j

/-- Sup-norm boundedness of the induced class map into `Ȟ¹_bdd`. -/
theorem exists_bound_localClass [CompactSpace X] (𝒟 : ChartDiskCover X) (k : Fin 𝒟.n)
    (K : Set ℂ) (hK : IsCompact K) (hKsub : K ⊆ chartTarget 𝒟 k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : LocalData 𝒟 k), tsupport g.toFun ⊆ K →
      ‖localClass 𝒟 k g‖ ≤ C * PlanarDbarBounded.supNorm g.toFun := by
  obtain ⟨C, hCnonneg, hC⟩ := exists_bound_localCocycle 𝒟 k K hK hKsub
  refine ⟨C, hCnonneg, fun g hgsupp => ?_⟩
  have hquot : ‖localClass 𝒟 k g‖ ≤ ‖localCocycle 𝒟 k g‖ := by
    change ‖(Submodule.Quotient.mk (localCocycle 𝒟 k g) : H1Bdd 𝒟)‖ ≤ ‖localCocycle 𝒟 k g‖
    exact Submodule.Quotient.norm_mk_le
      (S := LinearMap.range (deltaBdd 𝒟).toLinearMap) (m := localCocycle 𝒟 k g)
  exact hquot.trans (hC g hgsupp)

/-! ### Interface for Layer 4: local functionals -/

/-- The local functional `T_i(g) = lam([c(g)])` on compactly supported data in the inner disk `i`,
with `lam` a complex-linear functional on the bounded Čech group `Ȟ¹_bdd`. -/
noncomputable def localFunctionalH1 (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n)
    (lam : H1Bdd 𝒟 →ₗ[ℂ] ℂ) : LocalData 𝒟 i →ₗ[ℂ] ℂ :=
  lam.comp (localH1Linear 𝒟 i)

@[simp] lemma localFunctionalH1_apply (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n)
    (lam : H1Bdd 𝒟 →ₗ[ℂ] ℂ) (g : LocalData 𝒟 i) :
    localFunctionalH1 𝒟 i lam g = lam (localClass 𝒟 i g) := rfl

/-- The local functional on the fixed-cover holomorphic Čech `H¹`:
`T_i(g) = lam(j_𝒟([c(g)]))`. -/
noncomputable def localFunctionalCech (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n)
    (lam : RiemannSurface.Sheaf.CechH1 (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ) :
    LocalData 𝒟 i →ₗ[ℂ] ℂ :=
  lam.comp ((jBdd 𝒟).comp (localH1Linear 𝒟 i))

@[simp] lemma localFunctionalCech_apply (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n)
    (lam : RiemannSurface.Sheaf.CechH1 (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ)
    (g : LocalData 𝒟 i) :
    localFunctionalCech 𝒟 i lam g = lam (jBdd 𝒟 (localClass 𝒟 i g)) := rfl

/-- **Local sup-norm boundedness for `T_i`.**  On data supported in a compact subset of a chart
target, the local functional is bounded by a constant times the sup norm of the datum. -/
theorem localFunctionalH1_bound [CompactSpace X] (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n)
    (lam : H1Bdd 𝒟 →ₗ[ℂ] ℂ)
    (K : Set ℂ) (hK : IsCompact K) (hKsub : K ⊆ chartTarget 𝒟 i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : LocalData 𝒟 i), tsupport g.toFun ⊆ K →
      ‖lam (localClass 𝒟 i g)‖ ≤ C * PlanarDbarBounded.supNorm g.toFun := by
  classical
  haveI : FiniteDimensional ℂ (H1Bdd 𝒟) := finiteDimensional_H1Bdd_chartDisk 𝒟
  let lamc : H1Bdd 𝒟 →L[ℂ] ℂ := lam.toContinuousLinearMap
  obtain ⟨C0, hC0nonneg, hC0⟩ := exists_bound_localClass 𝒟 i K hK hKsub
  refine ⟨‖lamc‖ * C0, mul_nonneg (norm_nonneg _) hC0nonneg, fun g hgsupp => ?_⟩
  have h1 : ‖lamc (localClass 𝒟 i g)‖ ≤ ‖lamc‖ * ‖localClass 𝒟 i g‖ :=
    lamc.le_opNorm _
  have h2 : ‖lam (localClass 𝒟 i g)‖ = ‖lamc (localClass 𝒟 i g)‖ := by
    change ‖lamc (localClass 𝒟 i g)‖ = ‖lamc (localClass 𝒟 i g)‖
    rfl
  rw [h2]
  calc ‖lamc (localClass 𝒟 i g)‖
      ≤ ‖lamc‖ * ‖localClass 𝒟 i g‖ := h1
    _ ≤ ‖lamc‖ * (C0 * PlanarDbarBounded.supNorm g.toFun) :=
        mul_le_mul_of_nonneg_left (hC0 g hgsupp) (norm_nonneg _)
    _ = (‖lamc‖ * C0) * PlanarDbarBounded.supNorm g.toFun := by ring

/-- Boundedness of the local functionals arising from a functional on the fixed-cover Čech
`H¹`. -/
theorem localFunctionalCech_bound [CompactSpace X] (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n)
    (lam : RiemannSurface.Sheaf.CechH1 (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ)
    (K : Set ℂ) (hK : IsCompact K) (hKsub : K ⊆ chartTarget 𝒟 i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : LocalData 𝒟 i), tsupport g.toFun ⊆ K →
      ‖lam (jBdd 𝒟 (localClass 𝒟 i g))‖ ≤
        C * PlanarDbarBounded.supNorm g.toFun := by
  have h := localFunctionalH1_bound 𝒟 i (lam.comp (jBdd 𝒟)) K hK hKsub
  simpa [localFunctionalH1] using h

/-- **Annihilation of `∂̄`-exact data** for the local functionals on `Ȟ¹_bdd`. -/
theorem localFunctionalH1_annihilates_dbar [CompactSpace X] (𝒟 : ChartDiskCover X)
    (i : Fin 𝒟.n) (lam : H1Bdd 𝒟 →ₗ[ℂ] ℂ) (φ : LocalData 𝒟 i) :
    lam (localClass 𝒟 i (dbarData 𝒟 i φ)) = 0 := by
  rw [localClass_dbarData_eq_zero, map_zero]

/-- **Annihilation of `∂̄`-exact data** for the local functionals on the fixed-cover Čech `H¹`. -/
theorem localFunctionalCech_annihilates_dbar [CompactSpace X] (𝒟 : ChartDiskCover X)
    (i : Fin 𝒟.n)
    (lam : RiemannSurface.Sheaf.CechH1 (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ)
    (φ : LocalData 𝒟 i) :
    lam (jBdd 𝒟 (localClass 𝒟 i (dbarData 𝒟 i φ))) = 0 := by
  rw [localClass_dbarData_eq_zero, map_zero, map_zero]

/-! ### Extensions to the vector space of all functions -/

/-- The submodule of smooth compactly supported functions on `ℂ` whose support lies in the
inner chart target `i`, viewed inside all functions `ℂ → ℂ`. -/
noncomputable def localDataFunSubmodule (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) :
    Submodule ℂ (ℂ → ℂ) where
  carrier := {g | ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
    tsupport g ⊆ chartTarget 𝒟 i}
  zero_mem' := by
    refine ⟨contDiff_const, ?_, ?_⟩
    · refine HasCompactSupport.intro isCompact_empty fun x hx => ?_
      rfl
    · simp
  add_mem' := by
    rintro f g ⟨hf, hfc, hfs⟩ ⟨hg, hgc, hgs⟩
    refine ⟨hf.add hg, hfc.add hgc, ?_⟩
    exact (tsupport_add f g).trans (Set.union_subset hfs hgs)
  smul_mem' := by
    rintro c f ⟨hf, hfc, hfs⟩
    refine ⟨ContDiff.const_smul c hf, ?_, ?_⟩
    · have h := HasCompactSupport.smul_left (f := fun _ : ℂ => c) (f' := f) hfc
      convert h using 1
    · refine (tsupport_smul_subset_right (fun _ : ℂ => c) f).trans hfs

/-- A smooth compactly supported function supporting in a chart target, packaged as a local
datum. -/
noncomputable def LocalData.ofFun (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) {g : ℂ → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ chartTarget 𝒟 i) : LocalData 𝒟 i :=
  ⟨⟨g, hg, hgc⟩, hgs⟩

@[simp] lemma LocalData.ofFun_toFun (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) {g : ℂ → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ chartTarget 𝒟 i) :
    (LocalData.ofFun 𝒟 i hg hgc hgs).toFun = g := rfl

/-- Linear equivalence between `LocalData` and its image as a submodule of all functions. -/
noncomputable def localDataEquivFun (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) :
    LocalData 𝒟 i ≃ₗ[ℂ] localDataFunSubmodule 𝒟 i where
  toFun g := ⟨g.toFun, g.toFun_mem⟩
  invFun g := LocalData.ofFun 𝒟 i g.2.1 g.2.2.1 g.2.2.2
  map_add' g h := by apply Subtype.ext; rfl
  map_smul' c g := by apply Subtype.ext; rfl
  left_inv g := by apply Subtype.ext; rfl
  right_inv g := by apply Subtype.ext; rfl

/-- An extension of the local functional to all functions `ℂ → ℂ`, via the algebraic extension of
linear maps from a subspace.  On functions supported in the chart target it agrees with
`localFunctionalH1`. -/
noncomputable def localFunctionalVecH1 (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n)
    (lam : H1Bdd 𝒟 →ₗ[ℂ] ℂ) : (ℂ → ℂ) →ₗ[ℂ] ℂ :=
  Classical.choose (LinearMap.exists_extend
    ((localFunctionalH1 𝒟 i lam).comp (localDataEquivFun 𝒟 i).symm.toLinearMap))

lemma localFunctionalVecH1_apply_localData (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n)
    (lam : H1Bdd 𝒟 →ₗ[ℂ] ℂ) (g : LocalData 𝒟 i) :
    localFunctionalVecH1 𝒟 i lam g.toFun = lam (localClass 𝒟 i g) := by
  classical
  let p := localDataFunSubmodule 𝒟 i
  let e := localDataEquivFun 𝒟 i
  let f := (localFunctionalH1 𝒟 i lam).comp e.symm.toLinearMap
  have h := Classical.choose_spec (LinearMap.exists_extend f)
  have hval := congrArg (fun (L : p →ₗ[ℂ] ℂ) => L (e g)) h
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hval
  have hcoeeq : (((localDataEquivFun 𝒟 i) g : localDataFunSubmodule 𝒟 i) : ℂ → ℂ) =
      g.toFun := rfl
  rw [hcoeeq] at hval
  have hsymm : e.symm (e g) = g := e.symm_apply_apply g
  simp only [f, LinearMap.comp_apply, localFunctionalH1] at hval
  change (Classical.choose (LinearMap.exists_extend
    ((localFunctionalH1 𝒟 i lam).comp
      (localDataEquivFun 𝒟 i).symm.toLinearMap))) g.toFun =
    lam (localClass 𝒟 i g)
  exact hval

/-- Extension to all functions of a local functional on the fixed-cover Čech `H¹`. -/
noncomputable def localFunctionalVecCech (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n)
    (lam : RiemannSurface.Sheaf.CechH1 (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ) :
    (ℂ → ℂ) →ₗ[ℂ] ℂ :=
  localFunctionalVecH1 𝒟 i (lam.comp (jBdd 𝒟))

lemma localFunctionalVecCech_apply_localData (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n)
    (lam : RiemannSurface.Sheaf.CechH1 (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ)
    (g : LocalData 𝒟 i) :
    localFunctionalVecCech 𝒟 i lam g.toFun = lam (jBdd 𝒟 (localClass 𝒟 i g)) := by
  rw [localFunctionalVecCech, localFunctionalVecH1_apply_localData]
  rfl

/-- The exact Planar-Weyl interface hypotheses: sup-norm boundedness on a compact subset `K`
of a chart target. -/
theorem localFunctionalVecH1_bound [CompactSpace X] (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n)
    (lam : H1Bdd 𝒟 →ₗ[ℂ] ℂ) (K : Set ℂ) (hK : IsCompact K)
    (hKsub : K ⊆ chartTarget 𝒟 i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℂ → ℂ), ContDiff ℝ (⊤ : ℕ∞) g →
      HasCompactSupport g → tsupport g ⊆ K →
      ‖localFunctionalVecH1 𝒟 i lam g‖ ≤ C * PlanarDbarBounded.supNorm g := by
  obtain ⟨C, hCnonneg, hC⟩ := localFunctionalH1_bound 𝒟 i lam K hK hKsub
  refine ⟨C, hCnonneg, fun g hg hgc hgs => ?_⟩
  have hgs' : tsupport g ⊆ chartTarget 𝒟 i := hgs.trans hKsub
  let gd : LocalData 𝒟 i := LocalData.ofFun 𝒟 i hg hgc hgs'
  have hfun : gd.toFun = g := rfl
  have hsub : tsupport gd.toFun ⊆ K := by
    change tsupport g ⊆ K
    exact hgs
  have h := hC gd hsub
  have hEq : localFunctionalVecH1 𝒟 i lam g = lam (localClass 𝒟 i gd) := by
    rw [← hfun]
    exact localFunctionalVecH1_apply_localData 𝒟 i lam gd
  rw [hEq]
  simpa [hfun] using h

theorem localFunctionalVecCech_bound [CompactSpace X] (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n)
    (lam : RiemannSurface.Sheaf.CechH1 (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ)
    (K : Set ℂ) (hK : IsCompact K) (hKsub : K ⊆ chartTarget 𝒟 i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℂ → ℂ), ContDiff ℝ (⊤ : ℕ∞) g →
      HasCompactSupport g → tsupport g ⊆ K →
      ‖localFunctionalVecCech 𝒟 i lam g‖ ≤ C * PlanarDbarBounded.supNorm g := by
  have h := localFunctionalVecH1_bound 𝒟 i (lam.comp (jBdd 𝒟)) K hK hKsub
  simpa [localFunctionalVecCech] using h

/-- **Planar-Weyl annihilation** in vector-space form: for a compactly supported smooth
function `φ` in chart `i`, the extended local functional vanishes on `∂̄ φ`. -/
theorem localFunctionalVecH1_annihilates_dbar [CompactSpace X] (𝒟 : ChartDiskCover X)
    (i : Fin 𝒟.n) (lam : H1Bdd 𝒟 →ₗ[ℂ] ℂ) (φ : ℂ → ℂ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ chartTarget 𝒟 i) :
    localFunctionalVecH1 𝒟 i lam (PlanarDbarDisk.dbar φ) = 0 := by
  let φd : LocalData 𝒟 i := LocalData.ofFun 𝒟 i hφ hφc hφs
  have hfun : (dbarData 𝒟 i φd).toFun = PlanarDbarDisk.dbar φ := rfl
  have h := localFunctionalVecH1_apply_localData 𝒟 i lam (dbarData 𝒟 i φd)
  rw [hfun] at h
  rw [h, localFunctionalH1_annihilates_dbar]

theorem localFunctionalVecCech_annihilates_dbar [CompactSpace X] (𝒟 : ChartDiskCover X)
    (i : Fin 𝒟.n)
    (lam : RiemannSurface.Sheaf.CechH1 (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ) (φ : ℂ → ℂ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ chartTarget 𝒟 i) :
    localFunctionalVecCech 𝒟 i lam (PlanarDbarDisk.dbar φ) = 0 := by
  rw [localFunctionalVecCech]
  exact localFunctionalVecH1_annihilates_dbar 𝒟 i (lam.comp (jBdd 𝒟)) φ hφ hφc hφs

end RiemannSurface.CechDolbeaultLocal

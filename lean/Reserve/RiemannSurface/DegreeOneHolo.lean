/-
# Degree-one proper holomorphic maps are biholomorphisms

Generalizes the Gap 4 "degree one / holomorphic inverse" argument from
`GreenFunction.lean` to arbitrary connected Hausdorff Riemann surfaces `M` and `N`.

The main theorem `biholomorph_of_isProperMap_of_unique_preimage` says that a proper
holomorphic map `f : M → N` with a unique preimage `x₀` of some `y₀` and nonzero derivative
at `x₀` is a homeomorphism (indeed a biholomorphism, with holomorphic inverse).

The proof follows the Gap 4 route:
* the critical set is closed and discrete;
* its image is closed and locally finite;
* the complement of the critical values is preconnected and dense;
* over the regular values the map is a covering and fibers have constant cardinality;
* the unique unramified preimage `y₀` pins this cardinality to one;
* open mapping plus density of regular values gives injectivity;
* the inverse is holomorphic away from critical values by the inverse function theorem
  and extends across isolated critical values by the removable-singularity theorem.
-/
module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Geometry.Manifold.Complex
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false

open scoped Topology Manifold ContDiff
open Filter Complex Metric Real Set

noncomputable section

namespace RiemannSurface

/-! ## Chart descriptions and derivatives -/

/-- Universe-polymorphic coordinate disk around a point. -/
def chartDisk' {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (x : X) (r : ℝ) : Set X :=
  (extChartAt 𝓘(ℂ) x).source ∩
    (extChartAt 𝓘(ℂ) x) ⁻¹' Metric.ball (extChartAt 𝓘(ℂ) x x) r

lemma isOpen_chartDisk' {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (x : X) (r : ℝ) : IsOpen (chartDisk' x r) := by
  unfold chartDisk'
  exact (continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) Metric.isOpen_ball

lemma center_mem_chartDisk' {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {x : X} {r : ℝ} (hr : 0 < r) : x ∈ chartDisk' x r :=
  ⟨mem_extChartAt_source x, by
    simp only [Set.mem_preimage]
    exact Metric.mem_ball_self hr⟩

lemma chartDisk_subset_source' {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (x : X) (r : ℝ) : chartDisk' x r ⊆ (extChartAt 𝓘(ℂ) x).source :=
  Set.inter_subset_left

lemma chartDisk_mono' {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {x : X} {r R : ℝ} (hrR : r ≤ R) : chartDisk' x r ⊆ chartDisk' x R := by
  rintro y ⟨hysrc, hyball⟩
  exact ⟨hysrc, Metric.ball_subset_ball hrR hyball⟩

lemma exists_radius_disk_subset' {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (x : X) (V : Set X) (hVopen : IsOpen V) (hxV : x ∈ V) :
    ∃ ρ > 0,
      Metric.closedBall (extChartAt 𝓘(ℂ) x x) ρ ⊆ (extChartAt 𝓘(ℂ) x).target ∧
      chartDisk' x ρ ⊆ V := by
  set e := extChartAt 𝓘(ℂ) x with he
  set c := e x with hc
  have hsymmnhd : e.symm ⁻¹' V ∈ nhds c := by
    have hVnhd : V ∈ nhds (e.symm c) := by
      rw [hc, he, extChartAt_to_inv (I := 𝓘(ℂ)) x]
      exact hVopen.mem_nhds hxV
    have := (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) x).preimage_mem_nhds hVnhd
    simpa [he, hc] using this
  have htgtnhd : e.target ∈ nhds c :=
    (isOpen_extChartAt_target (I := 𝓘(ℂ)) x).mem_nhds (mem_extChartAt_target x)
  obtain ⟨ρ₁, hρ₁pos, hρ₁sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hsymmnhd htgtnhd)
  refine ⟨ρ₁ / 2, half_pos hρ₁pos, ?_, ?_⟩
  · exact (Metric.closedBall_subset_ball (half_lt_self hρ₁pos)).trans
      (hρ₁sub.trans Set.inter_subset_right)
  · rintro y ⟨hysrc, hyball⟩
    have hyball' : e y ∈ Metric.ball c ρ₁ := Metric.ball_subset_ball (by linarith) hyball
    have hmem : e y ∈ e.symm ⁻¹' V := (hρ₁sub hyball').1
    rwa [Set.mem_preimage, e.left_inv hysrc] at hmem

lemma extChartAt_symm_mem_chartDisk' {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {x : X} {r : ℝ} (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) x x) r ⊆
      (extChartAt 𝓘(ℂ) x).target) {w : ℂ}
    (hw : w ∈ Metric.ball (extChartAt 𝓘(ℂ) x x) r) :
    (extChartAt 𝓘(ℂ) x).symm w ∈ chartDisk' x r := by
  refine ⟨(extChartAt 𝓘(ℂ) x).map_target (hclosed (Metric.ball_subset_closedBall hw)), ?_⟩
  set e := extChartAt 𝓘(ℂ) x with he
  have hright : e (e.symm w) = w :=
    e.right_inv (hclosed (Metric.ball_subset_closedBall hw))
  change e (e.symm w) ∈ Metric.ball (e x) r
  rw [hright]
  exact hw

/-- For the self-model on `ℂ`, extended charts agree with charts as partial equivalences. -/
lemma extChartAt_eq_chartAt_toPartialEquiv' {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (x : X) : extChartAt 𝓘(ℂ) x = (chartAt ℂ x).toPartialEquiv := by
  apply PartialEquiv.ext
  · intro y
    rw [extChartAt_coe]
    simp [modelWithCornersSelf_coe]
  · intro z
    rw [extChartAt_coe_symm]
    simp [modelWithCornersSelf_coe_symm]
  · exact extChartAt_source (I := 𝓘(ℂ)) x

/-- Vanishing of the manifold derivative of a holomorphic map at `x` is equivalent to
vanishing of the derivative of its expression in any pair of charts. -/
lemma mfderiv_eq_zero_iff_deriv_chartPair {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    {eX : OpenPartialHomeomorph X ℂ} (heX_md : eX.MDifferentiable 𝓘(ℂ) 𝓘(ℂ))
    {eY : OpenPartialHomeomorph Y ℂ} (heY_md : eY.MDifferentiable 𝓘(ℂ) 𝓘(ℂ))
    {x : X} (hx : x ∈ eX.source) (hcx : f x ∈ eY.source) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) f x = 0 ↔
      deriv (fun w : ℂ => eY (f (eX.symm w))) (eX x) = 0 := by
  classical
  let c := eX x
  let g : ℂ → ℂ := fun w => eY (f (eX.symm w))
  have hsymm : eX.symm c = x := eX.left_inv hx
  have hfx : f (eX.symm c) = f x := by rw [hsymm]
  have hf_q : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (eX.symm c) := by
    rw [hsymm]
    exact hf x
  have heX_symm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) eX.symm c :=
    heX_md.mdifferentiableAt_symm (eX.map_source hx)
  have hf_symm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ => f (eX.symm w)) c := by
    have h := hf_q.comp c heX_symm
    simpa [Function.comp_def] using h
  have hcomp1 : mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ => f (eX.symm w)) c =
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) f (eX.symm c)).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) eX.symm c) := by
    have h := mfderiv_comp (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)) (I'' := 𝓘(ℂ))
      (g := f) (f := eX.symm) (x := c) hf_q heX_symm
    simpa [Function.comp_def] using h
  have hYat : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) eY (f (eX.symm c)) := by
    simpa [hfx] using heY_md.mdifferentiableAt hcx
  have hcomp2 : mfderiv 𝓘(ℂ) 𝓘(ℂ) g c =
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) eY (f (eX.symm c))).comp
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ => f (eX.symm w)) c) := by
    have h := mfderiv_comp (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)) (I'' := 𝓘(ℂ))
      (g := eY) (f := fun w : ℂ => f (eX.symm w)) (x := c) hYat hf_symm
    simpa [g, Function.comp_def] using h
  have hgd : mfderiv 𝓘(ℂ) 𝓘(ℂ) g c = fderiv ℂ g c := by
    simpa using (mfderiv_eq_fderiv (𝕜 := ℂ) (f := g) (x := c))
  constructor
  · intro hzero
    have hzero' : mfderiv 𝓘(ℂ) 𝓘(ℂ) f (eX.symm c) = 0 := by
      rwa [hsymm]
    have h1 : mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ => f (eX.symm w)) c = 0 := by
      rw [hcomp1, hzero']
      exact ContinuousLinearMap.zero_comp _
    have h2 : mfderiv 𝓘(ℂ) 𝓘(ℂ) g c = 0 := by
      rw [hcomp2, h1]
      exact ContinuousLinearMap.comp_zero _
    have hfderiv0 : fderiv ℂ g c = 0 := by
      rw [← hgd]
      exact h2
    have h3 : fderiv ℂ g c 1 = 0 := by
      rw [hfderiv0]
      simp
    rw [fderiv_apply_one_eq_deriv] at h3
    simpa [g, c] using h3
  · intro hderiv
    have hderiv_g : deriv g c = 0 := by
      simpa [g, c] using hderiv
    have hfderiv0 : fderiv ℂ g c = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      simp [hderiv_g]
    have hgzero : mfderiv 𝓘(ℂ) 𝓘(ℂ) g c = 0 := by
      rw [hgd]
      exact hfderiv0
    have hcx' : f (eX.symm c) ∈ eY.source := by
      rwa [hfx]
    have hfderiv_ne : Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ) eY (f (eX.symm c))) :=
      heY_md.mfderiv_injective hcx'
    have hcomp0 : (mfderiv 𝓘(ℂ) 𝓘(ℂ) eY (f (eX.symm c))).comp
        ((mfderiv 𝓘(ℂ) 𝓘(ℂ) f (eX.symm c)).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) eX.symm c)) = 0 := by
      rw [← hcomp1, ← hcomp2, hgzero]
    have hzero_f : ∀ v : ℂ, mfderiv 𝓘(ℂ) 𝓘(ℂ) f (eX.symm c)
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) eX.symm c v) = 0 := by
      intro v
      have h0 : (mfderiv 𝓘(ℂ) 𝓘(ℂ) eY (f (eX.symm c)))
          ((mfderiv 𝓘(ℂ) 𝓘(ℂ) f (eX.symm c))
            ((mfderiv 𝓘(ℂ) 𝓘(ℂ) eX.symm c) v)) = 0 := by
        have h := congrArg
          (fun T : TangentSpace 𝓘(ℂ) (eX.symm c) →L[ℂ]
              TangentSpace 𝓘(ℂ) (eY (f (eX.symm c))) => T v) hcomp0
        have hz : (0 : TangentSpace 𝓘(ℂ) (eX.symm c) →L[ℂ]
            TangentSpace 𝓘(ℂ) (eY (f (eX.symm c)))) v = 0 := zero_apply v
        change (mfderiv 𝓘(ℂ) 𝓘(ℂ) eY (f (eX.symm c)))
            ((mfderiv 𝓘(ℂ) 𝓘(ℂ) f (eX.symm c))
              ((mfderiv 𝓘(ℂ) 𝓘(ℂ) eX.symm c) v)) =
            (0 : TangentSpace 𝓘(ℂ) (eX.symm c) →L[ℂ]
              TangentSpace 𝓘(ℂ) (eY (f (eX.symm c)))) v at h
        exact h.trans hz
      have hz : (mfderiv 𝓘(ℂ) 𝓘(ℂ) f (eX.symm c))
          ((mfderiv 𝓘(ℂ) 𝓘(ℂ) eX.symm c) v) = 0 := by
        apply hfderiv_ne
        rw [h0, map_zero]
      exact hz
    have hzero_f' : mfderiv 𝓘(ℂ) 𝓘(ℂ) f (eX.symm c) = 0 := by
      apply ContinuousLinearMap.ext
      intro u
      obtain ⟨v, hv⟩ := heX_md.symm.mfderiv_surjective (eX.map_source hx) u
      rw [← hv]
      exact hzero_f v
    rw [hsymm] at hzero_f'
    exact hzero_f'

/-- Vanishing of the manifold derivative of a holomorphic map at `x` is equivalent to
vanishing of the derivative of its expression in the canonical charts. -/
lemma mfderiv_eq_zero_iff_deriv_chartOf {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (x : X) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) f x = 0 ↔
      deriv (fun w : ℂ => (chartAt ℂ (f x)) (f ((chartAt ℂ x).symm w)))
        ((chartAt ℂ x) x) = 0 := by
  exact mfderiv_eq_zero_iff_deriv_chartPair hf
    (mdifferentiable_chart (H := ℂ) (I := 𝓘(ℂ)) x)
    (mdifferentiable_chart (H := ℂ) (I := 𝓘(ℂ)) (f x))
    (mem_chart_source ℂ x) (mem_chart_source ℂ (f x))

/-- Chart-derivative form of regularity for a holomorphic map between Riemann surfaces. -/
lemma mfderiv_ne_zero_iff_deriv_chartAt {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (x : X) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) f x ≠ 0 ↔
      deriv (fun w : ℂ => (chartAt ℂ (f x)) (f ((chartAt ℂ x).symm w)))
        ((chartAt ℂ x) x) ≠ 0 := by
  rw [Ne, mfderiv_eq_zero_iff_deriv_chartOf hf x, Ne]

/-- A small chart radius around `x` such that the chart disk maps into the target chart
source around `f x`. -/
lemma exists_chart_radius_for_map {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (x : X) :
    ∃ R : ℝ, 0 < R ∧
      Metric.closedBall (extChartAt 𝓘(ℂ) x x) R ⊆ (extChartAt 𝓘(ℂ) x).target ∧
      chartDisk' x R ⊆ f ⁻¹' (chartAt ℂ (f x)).source := by
  have hUopen : IsOpen (f ⁻¹' (chartAt ℂ (f x)).source) :=
    hf.continuous.isOpen_preimage _ (chartAt ℂ (f x)).open_source
  have hxU : x ∈ f ⁻¹' (chartAt ℂ (f x)).source := mem_chart_source ℂ (f x)
  exact exists_radius_disk_subset' x _ hUopen hxU

/-- In charts, a holomorphic map between Riemann surfaces is differentiable on the
coordinate ball. -/
lemma differentiableOn_chartMap_of_mdifferentiable {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {x : X} {R : ℝ}
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) x x) R ⊆ (extChartAt 𝓘(ℂ) x).target)
    (hmaps : chartDisk' x R ⊆ f ⁻¹' (chartAt ℂ (f x)).source) :
    DifferentiableOn ℂ
      (fun w : ℂ => (chartAt ℂ (f x)) (f ((extChartAt 𝓘(ℂ) x).symm w)))
      (Metric.ball (extChartAt 𝓘(ℂ) x x) R) := by
  have hsrc : chartDisk' x R ⊆ (chartAt ℂ x).source := by
    intro y hy
    have := hy.1
    rwa [extChartAt_eq_chartAt_toPartialEquiv'] at this
  have hdiff := ((mdifferentiableOn_iff_of_subset_source
    (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)) (H := ℂ) (H' := ℂ) hsrc hmaps).mp
    (hf.mdifferentiableOn)).2
  have himg : extChartAt 𝓘(ℂ) x '' chartDisk' x R =
      Metric.ball (extChartAt 𝓘(ℂ) x x) R := by
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp.2
    · intro hw
      refine ⟨(extChartAt 𝓘(ℂ) x).symm w, ?_, ?_⟩
      · exact extChartAt_symm_mem_chartDisk' hclosed hw
      · exact (extChartAt 𝓘(ℂ) x).right_inv
          (hclosed (Metric.ball_subset_closedBall hw))
  rw [himg] at hdiff
  refine hdiff.congr ?_
  intro w _hw
  simp only [Function.comp_apply, extChartAt_eq_chartAt_toPartialEquiv']
  rfl


/-! ## Identity theorem for holomorphic maps -/

/-- Identity theorem for holomorphic maps between Riemann surfaces: a holomorphic map
which is constant on a nonempty open set is constant everywhere. -/
lemma eq_const_of_mdifferentiable_of_eqOn_nonempty_open {X Y : Type*} [TopologicalSpace X]
    [T2Space X] [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    {V : Set X} (hVopen : IsOpen V) (hVne : V.Nonempty) {c : Y}
    (hVc : ∀ x ∈ V, f x = c) : ∀ x, f x = c := by
  classical
  let C : Set X := {x | f x = c}
  have hVsubC : V ⊆ C := fun x hx => hVc x hx
  let U : Set X := interior C
  have hUopen : IsOpen U := isOpen_interior
  have hUsubC : U ⊆ C := interior_subset
  have hUne : U.Nonempty := hVne.mono (fun x hx => interior_maximal hVsubC hVopen hx)
  have hclosure : closure U ⊆ U := by
    intro x hxcl
    -- First, `f x = c` by continuity and closedness of the singleton `{c}`.
    have hfx : f x = c := by
      have hpre : closure U ⊆ f ⁻¹' ({c} : Set Y) := by
        have hsubpre : U ⊆ f ⁻¹' ({c} : Set Y) := fun u hu => hUsubC hu
        refine (closure_mono hsubpre).trans ?_
        have h := hf.continuous.closure_preimage_subset ({c} : Set Y)
        simpa using h
      exact Set.mem_singleton_iff.mp (hpre hxcl)
    obtain ⟨R, hRpos, hclosed, hmaps⟩ := exists_chart_radius_for_map hf x
    let e := extChartAt 𝓘(ℂ) x
    let eY := chartAt ℂ (f x)
    let g : ℂ → ℂ := fun w => eY (f (e.symm w))
    have hdiff : DifferentiableOn ℂ g (Metric.ball (e x) R) := by
      have h := differentiableOn_chartMap_of_mdifferentiable hf hclosed hmaps
      simpa [g, e, eY] using h
    have hana : AnalyticOnNhd ℂ g (Metric.ball (e x) R) :=
      hdiff.analyticOnNhd Metric.isOpen_ball
    let D : Set X := chartDisk' x R
    have hDopen : IsOpen D := isOpen_chartDisk' x R
    obtain ⟨z, hzD, hzU⟩ :=
      mem_closure_iff.mp hxcl D hDopen (center_mem_chartDisk' hRpos)
    have hUDopen : IsOpen (U ∩ D) := hUopen.inter hDopen
    have hUDne : (U ∩ D).Nonempty := ⟨z, hzU, hzD⟩
    let W : Set ℂ := e '' (U ∩ D)
    have hWopen : IsOpen W := by
      have hsrc : U ∩ D ⊆ (chartAt ℂ x).source := by
        intro y hy
        have hyD : y ∈ chartDisk' x R := hy.2
        have hysrc : y ∈ (extChartAt 𝓘(ℂ) x).source := hyD.1
        rwa [extChartAt_eq_chartAt_toPartialEquiv'] at hysrc
      have hchartopen : IsOpen ((chartAt ℂ x) '' (U ∩ D)) :=
        (chartAt ℂ x).isOpen_image_of_subset_source hUDopen hsrc
      convert hchartopen using 2
      simp [e, extChartAt_eq_chartAt_toPartialEquiv']
    have hzW : e z ∈ W := ⟨z, ⟨hzU, hzD⟩, rfl⟩
    have hEqOn : Set.EqOn g (fun _ : ℂ => eY c) W := by
      rintro w ⟨y, hy, rfl⟩
      have hyU : y ∈ U := hy.1
      have hyD : y ∈ D := hy.2
      have hyC : f y = c := hUsubC hyU
      have hysrc : y ∈ e.source := hyD.1
      have hleft : e.symm (e y) = y := e.left_inv hysrc
      change eY (f (e.symm (e y))) = eY c
      rw [hleft, hyC]
    have hzball : e z ∈ Metric.ball (e x) R := hzD.2
    have hev : g =ᶠ[𝓝 (e z)] (fun _ : ℂ => eY c) :=
      Filter.eventuallyEq_of_mem (hWopen.mem_nhds hzW) hEqOn
    have hconst := hana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      Metric.isPreconnected_ball hzball hev
    have hDsubC : D ⊆ C := by
      intro y hy
      have hyball : e y ∈ Metric.ball (e x) R := hy.2
      have hgy : g (e y) = eY c := hconst hyball
      have hysrc : y ∈ e.source := hy.1
      have hleft : e.symm (e y) = y := e.left_inv hysrc
      have hfy_src : f y ∈ eY.source := hmaps hy
      have hc_src : c ∈ eY.source := by
        rw [← hfx]
        exact mem_chart_source ℂ (f x)
      have hval : eY (f y) = eY c := by
        simpa [g, hleft] using hgy
      exact eY.injOn hfy_src hc_src hval
    exact interior_maximal hDsubC hDopen (center_mem_chartDisk' hRpos)
  have hUclosed : IsClosed U := closure_subset_iff_isClosed.mp hclosure
  have hUclopen : IsClopen U := ⟨hUclosed, hUopen⟩
  have hUne' : (Set.univ ∩ U : Set X).Nonempty := by simpa using hUne
  have hUniv : (Set.univ : Set X) ⊆ U :=
    isPreconnected_univ.subset_isClopen hUclopen hUne'
  intro x
  exact hUsubC (hUniv (Set.mem_univ x))


/-! ## Open mapping theorem for holomorphic maps -/

/-- A holomorphic map with nonzero derivative somewhere is not constant. -/
lemma not_const_of_mfderiv_ne_zero {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {f : X → Y} {x₀ : X} (hreg : mfderiv 𝓘(ℂ) 𝓘(ℂ) f x₀ ≠ 0) :
    ¬ ∃ c : Y, ∀ x, f x = c := by
  rintro ⟨c, hc⟩
  have hf : f = fun _ : X => c := funext hc
  rw [hf, mfderiv_const] at hreg
  exact hreg rfl

/-- Open mapping theorem for holomorphic maps between Riemann surfaces. -/
lemma isOpenMap_of_mdifferentiable_of_mfderiv_ne_zero {X Y : Type*} [TopologicalSpace X]
    [T2Space X] [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {x₀ : X}
    (hreg : mfderiv 𝓘(ℂ) 𝓘(ℂ) f x₀ ≠ 0) :
    IsOpenMap f := by
  classical
  have hnotconst : ¬ ∃ c : Y, ∀ x, f x = c := not_const_of_mfderiv_ne_zero hreg
  rw [isOpenMap_iff_nhds_le]
  intro x
  obtain ⟨R, hRpos, hclosed, hmaps⟩ := exists_chart_radius_for_map hf x
  let eX := extChartAt 𝓘(ℂ) x
  let eY := extChartAt 𝓘(ℂ) (f x)
  let c := eX x
  let g : ℂ → ℂ := fun w => eY (f (eX.symm w))
  have hmaps' : chartDisk' x R ⊆ f ⁻¹' eY.source := by
    simpa [eY, extChartAt_eq_chartAt_toPartialEquiv'] using hmaps
  have hdiff : DifferentiableOn ℂ g (Metric.ball c R) := by
    have h := differentiableOn_chartMap_of_mdifferentiable hf hclosed hmaps
    simpa [g, c, eX, eY, extChartAt_eq_chartAt_toPartialEquiv'] using h
  have hana : AnalyticOnNhd ℂ g (Metric.ball c R) :=
    hdiff.analyticOnNhd Metric.isOpen_ball
  have hcball : c ∈ Metric.ball c R := Metric.mem_ball_self hRpos
  have hgana : AnalyticAt ℂ g c := hana c hcball
  have hg_not : ¬ ∀ᶠ w in 𝓝 c, g w = g c := by
    intro hev
    obtain ⟨ε, hεpos, hεsub⟩ :=
      Metric.mem_nhds_iff.mp (Filter.inter_mem (Metric.ball_mem_nhds c hRpos) hev)
    let δ : ℝ := min ε R
    have hδpos : 0 < δ := lt_min hεpos hRpos
    have hδR : δ ≤ R := min_le_right _ _
    have hδε : δ ≤ ε := min_le_left _ _
    have hVopen : IsOpen (chartDisk' x δ) := isOpen_chartDisk' x δ
    have hVne : (chartDisk' x δ).Nonempty := ⟨x, center_mem_chartDisk' hδpos⟩
    have hVconst : ∀ y ∈ chartDisk' x δ, f y = f x := by
      intro y hy
      have hyR : y ∈ chartDisk' x R := chartDisk_mono' hδR hy
      have hysrc : y ∈ eX.source := hy.1
      have hyballδ : eX y ∈ Metric.ball c δ := hy.2
      have hyballε : eX y ∈ Metric.ball c ε := Metric.ball_subset_ball hδε hyballδ
      have hgy : g (eX y) = g c := (hεsub hyballε).2
      have hleft : eX.symm (eX y) = y := eX.left_inv hysrc
      have hleftc : eX.symm c = x := by
        simpa [c] using eX.left_inv (mem_extChartAt_source (I := 𝓘(ℂ)) x)
      have hfy_src : f y ∈ eY.source := by
        exact hmaps' hyR
      have hfx_src : f x ∈ eY.source := mem_extChartAt_source (I := 𝓘(ℂ)) (f x)
      have hval : eY (f y) = eY (f x) := by
        have h1 : g (eX y) = eY (f y) := by simp [g, hleft]
        have h2 : g c = eY (f x) := by simp [g, hleftc]
        rw [← h1, hgy, h2]
      exact eY.injOn hfy_src hfx_src hval
    have hall := eq_const_of_mdifferentiable_of_eqOn_nonempty_open hf hVopen hVne
      (c := f x) hVconst
    exact hnotconst ⟨f x, hall⟩
  have hle_g : 𝓝 (g c) ≤ map g (𝓝 c) :=
    (hgana.eventually_constant_or_nhds_le_map_nhds).resolve_left hg_not
  have hgc : g c = eY (f x) := by
    simp [g, c, eX, eY]
  have hmap_eX : map eX (𝓝 x) = 𝓝 c := by
    simpa [eX, c] using map_extChartAt_nhds_of_boundaryless (I := 𝓘(ℂ)) x
  have hmap_symm : map eX.symm (𝓝 c) = 𝓝 x := by
    have h := map_extChartAt_symm_nhdsWithin_range (I := 𝓘(ℂ)) x
    rw [ModelWithCorners.Boundaryless.range_eq_univ, nhdsWithin_univ] at h
    simpa [eX, c] using h
  have hmap_eY : map eY (𝓝 (f x)) = 𝓝 (eY (f x)) := by
    simpa [eY] using map_extChartAt_nhds_of_boundaryless (I := 𝓘(ℂ)) (f x)
  have hmap_g : map g (𝓝 c) = map eY (map f (𝓝 x)) := by
    calc
      map g (𝓝 c) = map (fun w => eY (f (eX.symm w))) (𝓝 c) := rfl
      _ = map eY (map f (map eX.symm (𝓝 c))) := by
            simp only [Filter.map_map, Function.comp_def]
      _ = map eY (map f (𝓝 x)) := by rw [hmap_symm]
  have hle_eY : map eY (𝓝 (f x)) ≤ map eY (map f (𝓝 x)) := by
    rw [hmap_eY]
    rw [hmap_g] at hle_g
    simpa [hgc] using hle_g
  have hleft : map eY.symm (map eY (𝓝 (f x))) = 𝓝 (f x) := by
    rw [hmap_eY]
    have h := map_extChartAt_symm_nhdsWithin_range (I := 𝓘(ℂ)) (f x)
    rw [ModelWithCorners.Boundaryless.range_eq_univ, nhdsWithin_univ] at h
    simpa [eY] using h
  have hright : map eY.symm (map eY (map f (𝓝 x))) = map f (𝓝 x) := by
    calc
      map eY.symm (map eY (map f (𝓝 x)))
          = map (eY.symm ∘ eY) (map f (𝓝 x)) := by rw [Filter.map_map]
      _ = map id (map f (𝓝 x)) := by
            apply Filter.map_congr
            apply Filter.eventuallyEq_of_mem
            · exact Filter.mem_map.mpr
                (hf.continuous.continuousAt.preimage_mem_nhds
                  ((isOpen_extChartAt_source (I := 𝓘(ℂ)) (f x)).mem_nhds
                    (mem_extChartAt_source (I := 𝓘(ℂ)) (f x))))
            · intro y hy
              exact eY.left_inv hy
      _ = map f (𝓝 x) := by simp
  have hmono : map eY.symm (map eY (𝓝 (f x))) ≤ map eY.symm (map eY (map f (𝓝 x))) :=
    Filter.map_mono (m := eY.symm) hle_eY
  rw [hleft, hright] at hmono
  exact hmono


/-! ## Critical set of a holomorphic map -/

/-- If a holomorphic map is not constant, the chart derivative of its local expression is
not eventually zero. -/
lemma chart_deriv_not_eventually_zero {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hnotconst : ¬ ∃ c : Y, ∀ x, f x = c) (p : X) :
    ¬ ∀ᶠ w in 𝓝 ((chartAt ℂ p) p),
      deriv (fun z : ℂ => (chartAt ℂ (f p)) (f ((chartAt ℂ p).symm z))) w = 0 := by
  classical
  let e := chartAt ℂ p
  let eY := chartAt ℂ (f p)
  let c := e p
  let g : ℂ → ℂ := fun w => eY (f (e.symm w))
  obtain ⟨R, hRpos, hclosed_ext, hmaps⟩ := exists_chart_radius_for_map hf p
  have hcenter : extChartAt 𝓘(ℂ) p p = c := by
    simp [e, c, extChartAt_eq_chartAt_toPartialEquiv']
  have hdiff : DifferentiableOn ℂ g (Metric.ball c R) := by
    have h := differentiableOn_chartMap_of_mdifferentiable hf hclosed_ext hmaps
    simpa [g, e, eY, c, extChartAt_eq_chartAt_toPartialEquiv'] using h
  have hcball : c ∈ Metric.ball c R := Metric.mem_ball_self hRpos
  have hana : AnalyticOnNhd ℂ (deriv g) (Metric.ball c R) :=
    (hdiff.deriv Metric.isOpen_ball).analyticOnNhd Metric.isOpen_ball
  intro hev
  have hzero : Set.EqOn (deriv g) 0 (Metric.ball c R) :=
    hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero Metric.isPreconnected_ball hcball hev
  have hconstg : ∀ w ∈ Metric.ball c R, g w = g c := fun w hw =>
    Metric.isOpen_ball.is_const_of_deriv_eq_zero Metric.isPreconnected_ball hdiff hzero hw hcball
  have hVopen : IsOpen (chartDisk' p R) := isOpen_chartDisk' p R
  have hVne : (chartDisk' p R).Nonempty := ⟨p, center_mem_chartDisk' hRpos⟩
  have hVconst : ∀ y ∈ chartDisk' p R, f y = f p := by
    intro y hy
    have hysrc : y ∈ e.source := by
      have h := hy.1
      rw [extChartAt_eq_chartAt_toPartialEquiv'] at h
      exact h
    have hyball : e y ∈ Metric.ball c R := by
      have h := hy.2
      have hcenter' : extChartAt 𝓘(ℂ) p p = c := hcenter
      simpa [e, c, extChartAt_eq_chartAt_toPartialEquiv', hcenter'] using h
    have hleft : e.symm (e y) = y := e.left_inv hysrc
    have hleftc : e.symm c = p := e.left_inv (mem_chart_source ℂ p)
    have hgy : g (e y) = g c := hconstg (e y) hyball
    have hval : eY (f y) = eY (f p) := by
      have h1 : g (e y) = eY (f y) := by simp [g, hleft]
      have h2 : g c = eY (f p) := by simp [g, hleftc]
      rw [← h1, hgy, h2]
    exact eY.injOn (hmaps hy) (mem_chart_source ℂ (f p)) hval
  have hall := eq_const_of_mdifferentiable_of_eqOn_nonempty_open hf hVopen hVne
    (c := f p) hVconst
  exact hnotconst ⟨f p, hall⟩

/-- The set of points where a holomorphic map has nonzero derivative is open. -/
lemma isOpen_mfderiv_ne_zero_general {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    IsOpen {x : X | mfderiv 𝓘(ℂ) 𝓘(ℂ) f x ≠ 0} := by
  classical
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  let e := chartAt ℂ p
  let eY := chartAt ℂ (f p)
  let c := e p
  let g : ℂ → ℂ := fun w => eY (f (e.symm w))
  obtain ⟨R, hRpos, hclosed_ext, hmaps⟩ := exists_chart_radius_for_map hf p
  have hcenter : extChartAt 𝓘(ℂ) p p = c := by
    simp [e, c, extChartAt_eq_chartAt_toPartialEquiv']
  have hdiff : DifferentiableOn ℂ g (Metric.ball c R) := by
    have h := differentiableOn_chartMap_of_mdifferentiable hf hclosed_ext hmaps
    simpa [g, e, eY, c, extChartAt_eq_chartAt_toPartialEquiv'] using h
  have hderiv_cont : ContinuousAt (deriv g) c := by
    have hd : DifferentiableOn ℂ (deriv g) (Metric.ball c R) :=
      hdiff.deriv Metric.isOpen_ball
    exact hd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hRpos))
  have hderiv_ne : deriv g c ≠ 0 := by
    intro hzero
    have hreg0 : mfderiv 𝓘(ℂ) 𝓘(ℂ) f p ≠ 0 := hp
    exact hreg0 ((mfderiv_eq_zero_iff_deriv_chartOf hf p).mpr (by simpa [g, c, e, eY] using hzero))
  have hev : ∀ᶠ w in 𝓝 c, deriv g w ≠ 0 := hderiv_cont.eventually_ne hderiv_ne
  obtain ⟨ε, hεpos, hεball⟩ := Metric.mem_nhds_iff.mp hev
  let δ := min R ε
  have hδpos : 0 < δ := lt_min hRpos hεpos
  have hδR : δ ≤ R := min_le_left _ _
  have hδε : δ ≤ ε := min_le_right _ _
  refine ⟨chartDisk' p δ, ?_, isOpen_chartDisk' p δ, center_mem_chartDisk' hδpos⟩
  intro q hq
  have hqR : q ∈ chartDisk' p R := chartDisk_mono' hδR hq
  have hqsrc : q ∈ e.source := by
    have h := hqR.1
    rw [extChartAt_eq_chartAt_toPartialEquiv'] at h
    exact h
  have hfqsrc : f q ∈ eY.source := hmaps hqR
  have hqball : e q ∈ Metric.ball c ε := by
    have h := hq.2
    have hcenter' : extChartAt 𝓘(ℂ) p p = c := hcenter
    have hext : extChartAt 𝓘(ℂ) p q = e q := by
      rw [extChartAt_eq_chartAt_toPartialEquiv']
      rfl
    have hball : extChartAt 𝓘(ℂ) p q ∈ Metric.ball (extChartAt 𝓘(ℂ) p p) δ := h
    rw [hext, hcenter'] at hball
    exact Metric.ball_subset_ball hδε hball
  have hderiv_q_ne : deriv (fun w => eY (f (e.symm w))) (e q) ≠ 0 := by
    simpa [g, e, eY, c] using hεball hqball
  intro hzero_mf
  exact hderiv_q_ne ((mfderiv_eq_zero_iff_deriv_chartPair hf
    (mdifferentiable_chart (H := ℂ) (I := 𝓘(ℂ)) p)
    (mdifferentiable_chart (H := ℂ) (I := 𝓘(ℂ)) (f p))
    hqsrc hfqsrc).mp hzero_mf |> fun h => by simpa [g, e, eY] using h)

/-- The critical set of a holomorphic map between Riemann surfaces is closed. -/
lemma isClosed_mfderiv_eq_zero_general {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    IsClosed {x : X | mfderiv 𝓘(ℂ) 𝓘(ℂ) f x = 0} := by
  rw [← isOpen_compl_iff]
  have hset : {x : X | mfderiv 𝓘(ℂ) 𝓘(ℂ) f x = 0}ᶜ =
      {x : X | mfderiv 𝓘(ℂ) 𝓘(ℂ) f x ≠ 0} := by
    ext x
    simp
  rw [hset]
  exact isOpen_mfderiv_ne_zero_general hf

/-- The critical set of a nonconstant holomorphic map between Riemann surfaces is discrete. -/
lemma isDiscrete_mfderiv_eq_zero_general {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hnotconst : ¬ ∃ c : Y, ∀ x, f x = c) :
    IsDiscrete {x : X | mfderiv 𝓘(ℂ) 𝓘(ℂ) f x = 0} := by
  classical
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro p hp
  let e := chartAt ℂ p
  let eY := chartAt ℂ (f p)
  let c := e p
  let g : ℂ → ℂ := fun w => eY (f (e.symm w))
  have hderiv_zero : deriv g c = 0 := by
    have h := (mfderiv_eq_zero_iff_deriv_chartOf hf p).mp hp
    simpa [g, c, e, eY] using h
  obtain ⟨R, hRpos, hclosed_ext, hmaps⟩ := exists_chart_radius_for_map hf p
  have hcenter : extChartAt 𝓘(ℂ) p p = c := by
    simp [e, c, extChartAt_eq_chartAt_toPartialEquiv']
  have hdiff : DifferentiableOn ℂ g (Metric.ball c R) := by
    have h := differentiableOn_chartMap_of_mdifferentiable hf hclosed_ext hmaps
    simpa [g, e, eY, c, extChartAt_eq_chartAt_toPartialEquiv'] using h
  have hcball : c ∈ Metric.ball c R := Metric.mem_ball_self hRpos
  have hana : AnalyticOnNhd ℂ (deriv g) (Metric.ball c R) :=
    (hdiff.deriv Metric.isOpen_ball).analyticOnNhd Metric.isOpen_ball
  have hnot_ev_zero : ¬ ∀ᶠ w in 𝓝 c, deriv g w = 0 := by
    have h := chart_deriv_not_eventually_zero hf hnotconst p
    simpa [g, e, eY, c] using h
  have hnev : ∀ᶠ w in 𝓝[≠] c, deriv g w ≠ 0 :=
    ((hana c hcball).eventually_eq_zero_or_eventually_ne_zero).resolve_left hnot_ev_zero
  rw [eventually_nhdsWithin_iff] at hnev
  obtain ⟨ε, hεpos, hεball⟩ := Metric.mem_nhds_iff.mp hnev
  let δ := min R ε
  have hδpos : 0 < δ := lt_min hRpos hεpos
  have hδR : δ ≤ R := min_le_left _ _
  have hδε : δ ≤ ε := min_le_right _ _
  refine ⟨chartDisk' p δ, isOpen_chartDisk' p δ, ?_⟩
  apply Set.ext
  intro q
  constructor
  · rintro ⟨hqδ, hqZ⟩
    have hqR : q ∈ chartDisk' p R := chartDisk_mono' hδR hqδ
    have hqsrc : q ∈ e.source := by
      have h := hqR.1
      rw [extChartAt_eq_chartAt_toPartialEquiv'] at h
      exact h
    have hfqsrc : f q ∈ eY.source := hmaps hqR
    have hqball : e q ∈ Metric.ball c δ := by
      have h := hqδ.2
      have hext : extChartAt 𝓘(ℂ) p q = e q := by
        rw [extChartAt_eq_chartAt_toPartialEquiv']
        rfl
      have hball : extChartAt 𝓘(ℂ) p q ∈ Metric.ball (extChartAt 𝓘(ℂ) p p) δ := h
      rw [hext, hcenter] at hball
      exact hball
    have hqderiv : deriv g (e q) = 0 := by
      have h := (mfderiv_eq_zero_iff_deriv_chartPair hf
        (mdifferentiable_chart (H := ℂ) (I := 𝓘(ℂ)) p)
        (mdifferentiable_chart (H := ℂ) (I := 𝓘(ℂ)) (f p))
        hqsrc hfqsrc).mp hqZ
      simpa [g, e, eY] using h
    have hqballε : e q ∈ Metric.ball c ε := Metric.ball_subset_ball hδε hqball
    have hqe : e q = c := by
      by_contra hne
      exact hεball hqballε hne hqderiv
    have hqp : q = p := by
      calc q = e.symm (e q) := (e.left_inv hqsrc).symm
        _ = e.symm c := by rw [hqe]
        _ = p := e.left_inv (mem_chart_source ℂ p)
    simpa [Set.mem_singleton_iff] using hqp
  · intro hq
    rw [Set.mem_singleton_iff] at hq
    subst q
    exact ⟨center_mem_chartDisk' hδpos, hp⟩


/-- A holomorphic map with nonzero derivative at `x` agrees near `x` with an open partial
homeomorphism (a local biholomorphic chart). -/
lemma exists_openPartialHomeomorph_of_mfderiv_ne_zero_general {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {x : X}
    (hreg : mfderiv 𝓘(ℂ) 𝓘(ℂ) f x ≠ 0) :
    ∃ φ : OpenPartialHomeomorph X Y, x ∈ φ.source ∧ Set.EqOn f φ φ.source := by
  classical
  let eX := chartAt ℂ x
  let eY := chartAt ℂ (f x)
  let c := eX x
  let g : ℂ → ℂ := fun w => eY (f (eX.symm w))
  have hderiv_ne : deriv g c ≠ 0 := by
    have h := (mfderiv_ne_zero_iff_deriv_chartAt hf x).mp hreg
    simpa [g, eX, eY, c] using h
  obtain ⟨R, hRpos, hclosed_ext, hmaps⟩ := exists_chart_radius_for_map hf x
  have hdiff : DifferentiableOn ℂ g (Metric.ball c R) := by
    have h := differentiableOn_chartMap_of_mdifferentiable hf hclosed_ext hmaps
    simpa [g, eX, eY, c, extChartAt_eq_chartAt_toPartialEquiv'] using h
  have hcball : c ∈ Metric.ball c R := Metric.mem_ball_self hRpos
  have hana : AnalyticAt ℂ g c := hdiff.analyticOnNhd Metric.isOpen_ball c hcball
  have hstrict : HasStrictDerivAt g (deriv g c) c := hana.hasStrictDerivAt
  let hloc : OpenPartialHomeomorph ℂ ℂ :=
    (hstrict.hasStrictFDerivAt_equiv hderiv_ne).toOpenPartialHomeomorph g
  have hc_source : c ∈ hloc.source :=
    (hstrict.hasStrictFDerivAt_equiv hderiv_ne).mem_toOpenPartialHomeomorph_source
  have hcoe : (hloc : ℂ → ℂ) = g :=
    (hstrict.hasStrictFDerivAt_equiv hderiv_ne).toOpenPartialHomeomorph_coe
  let φ0 : OpenPartialHomeomorph X Y := (eX.trans hloc).trans eY.symm
  have hx1 : x ∈ (eX.trans hloc).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_chart_source ℂ x, hc_source⟩
  have hloc_val_x : hloc (eX x) = eY (f x) := by
    have h : hloc (eX x) = g (eX x) := congrFun hcoe (eX x)
    rw [h]
    have hleft : eX.symm (eX x) = x := eX.left_inv (mem_chart_source ℂ x)
    simp [g, hleft]
  have hx2 : (eX.trans hloc) x ∈ eY.symm.source := by
    rw [OpenPartialHomeomorph.symm_source]
    change hloc (eX x) ∈ eY.target
    rw [hloc_val_x]
    exact eY.map_source (mem_chart_source ℂ (f x))
  have hxφ0 : x ∈ φ0.source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hx1, ?_⟩
    rw [Set.mem_preimage]
    exact hx2
  let V : Set X := f ⁻¹' eY.source
  have hVopen : IsOpen V := eY.open_source.preimage hf.continuous
  have hxV : x ∈ V := mem_chart_source ℂ (f x)
  refine ⟨φ0.restrOpen V hVopen, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hxφ0, hxV⟩
  · intro y hy
    rw [OpenPartialHomeomorph.restrOpen_source] at hy
    have hyφ0 : y ∈ φ0.source := hy.1
    have hyV : f y ∈ eY.source := hy.2
    have hy1 : y ∈ (eX.trans hloc).source := by
      have h := hyφ0
      rw [OpenPartialHomeomorph.trans_source] at h
      exact h.1
    have hysrc : y ∈ eX.source := by
      have h := hy1
      rw [OpenPartialHomeomorph.trans_source] at h
      exact h.1
    have hyhloc : eX y ∈ hloc.source := by
      have h := hy1
      rw [OpenPartialHomeomorph.trans_source] at h
      exact h.2
    have hleft : eX.symm (eX y) = y := eX.left_inv hysrc
    have hloc_val : hloc (eX y) = eY (f y) := by
      have h : hloc (eX y) = g (eX y) := congrFun hcoe (eX y)
      rw [h]
      simp [g, hleft]
    have hφ0y : φ0 y = eY.symm (eY (f y)) := by
      change eY.symm (hloc (eX y)) = eY.symm (eY (f y))
      rw [hloc_val]
    change f y = φ0 y
    rw [hφ0y]
    exact (eY.left_inv hyV).symm

/-- Near a regular point, a holomorphic map is a local homeomorphism. -/
lemma isLocalHomeomorphOn_regular_of_mfderiv_ne_zero {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    IsLocalHomeomorphOn f {x : X | mfderiv 𝓘(ℂ) 𝓘(ℂ) f x ≠ 0} := by
  refine IsLocalHomeomorphOn.mk f _ ?_
  intro x hx
  obtain ⟨φ, hxφ, hEqφ⟩ := exists_openPartialHomeomorph_of_mfderiv_ne_zero_general hf hx
  exact ⟨φ, hxφ, hEqφ⟩


/-! ## Regular values: topology of the complement of a locally finite set -/

/-- A punctured open coordinate ball with finitely many points removed is preconnected. -/
lemma isPreconnected_ball_diff_finite {c : ℂ} {R : ℝ} (hR : 0 < R)
    {S : Set ℂ} (hS : S.Finite) :
    IsPreconnected (Metric.ball c R \ S) := by
  classical
  let e0 : ℂ ≃ₜ Metric.ball (0 : ℂ) 1 := Homeomorph.unitBall (E := ℂ)
  let e1 : Metric.ball (0 : ℂ) 1 ≃ₜ Metric.ball c R :=
    (OpenPartialHomeomorph.unitBallBall c R hR).toHomeomorphSourceTarget
  let e : ℂ ≃ₜ Metric.ball c R := e0.trans e1
  let S' : Set (Metric.ball c R) := Subtype.val ⁻¹' S
  let T : Set ℂ := e ⁻¹' S'
  have hS'count : S'.Countable := hS.countable.preimage Subtype.val_injective
  have hTcount : T.Countable := hS'count.preimage e.injective
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hpc : IsPreconnected Tᶜ :=
    (hTcount.isPathConnected_compl_of_one_lt_rank hrank).isConnected.isPreconnected
  have himg_e : e '' Tᶜ = (Set.univ : Set (Metric.ball c R)) \ S' := by
    have hpre : Tᶜ = e ⁻¹' ((Set.univ : Set (Metric.ball c R)) \ S') := by
      ext z
      simp [T]
    rw [hpre, Set.image_preimage_eq _ e.surjective]
  have hpc' : IsPreconnected ((Set.univ : Set (Metric.ball c R)) \ S') := by
    rw [← himg_e]
    exact hpc.image e e.continuous.continuousOn
  have hpre_val : (Set.univ : Set (Metric.ball c R)) \ S' =
      Subtype.val ⁻¹' (Metric.ball c R \ S) := by
    ext x
    constructor
    · intro hx
      exact ⟨x.2, hx.2⟩
    · intro hx
      exact ⟨trivial, hx.2⟩
  have himg_val : Subtype.val '' ((Set.univ : Set (Metric.ball c R)) \ S') =
      Metric.ball c R \ S := by
    rw [hpre_val]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨⟨y, hy.1⟩, hy, rfl⟩
  rw [← himg_val]
  exact hpc'.image Subtype.val continuous_subtype_val.continuousOn

/-- A finite set cannot fill a nontrivial open ball. -/
lemma nonempty_ball_diff_finite {c : ℂ} {R : ℝ} (hR : 0 < R)
    {T : Set ℂ} (hT : T.Finite) :
    (Metric.ball c R \ T).Nonempty := by
  classical
  let e0 : ℂ ≃ₜ Metric.ball (0 : ℂ) 1 := Homeomorph.unitBall (E := ℂ)
  let e1 : Metric.ball (0 : ℂ) 1 ≃ₜ Metric.ball c R :=
    (OpenPartialHomeomorph.unitBallBall c R hR).toHomeomorphSourceTarget
  let e : ℂ ≃ₜ Metric.ball c R := e0.trans e1
  let S' : Set (Metric.ball c R) := Subtype.val ⁻¹' T
  have hS'fin : S'.Finite := hT.preimage Subtype.val_injective.injOn
  have hinfC : (Set.univ : Set ℂ).Infinite := Set.infinite_univ
  have hinf_ball : (Set.univ : Set (Metric.ball c R)).Infinite := by
    have h : (e '' (Set.univ : Set ℂ)).Infinite :=
      Set.Infinite.image (f := e) e.injective.injOn hinfC
    rwa [Set.image_univ, e.surjective.range_eq] at h
  obtain ⟨w, -, hwS⟩ := hinf_ball.exists_notMem_finite hS'fin
  exact ⟨w.1, w.2, hwS⟩

/-- A local finite closed set has, at every point, an open coordinate disk whose complement
is nonempty and preconnected. -/
lemma exists_chartDisk_diff_preconnected_of_localFinite {X : Type*} [TopologicalSpace X]
    [T2Space X] [ChartedSpace ℂ X] {S : Set X}
    (hlocal : ∀ s ∈ S, ∃ U : Set X, IsOpen U ∧ s ∈ U ∧ (S ∩ U).Finite)
    {s : X} (hs : s ∈ S) :
    ∃ D : Set X, IsOpen D ∧ s ∈ D ∧ (S ∩ D).Finite ∧
      (D \ S).Nonempty ∧ IsPreconnected (D \ S) := by
  classical
  obtain ⟨U, hUopen, hsU, hSUfin⟩ := hlocal s hs
  obtain ⟨R, hRpos, hclosed, hDsubU⟩ := exists_radius_disk_subset' s U hUopen hsU
  let D : Set X := chartDisk' s R
  let e := extChartAt 𝓘(ℂ) s
  let c := e s
  have hDopen : IsOpen D := isOpen_chartDisk' s R
  have hsD : s ∈ D := center_mem_chartDisk' hRpos
  have hSDfin : (S ∩ D).Finite := (hSUfin.subset (fun x hx => ⟨hx.1, hDsubU hx.2⟩))
  let T : Set ℂ := e '' (S ∩ D)
  have hTfin : T.Finite := hSDfin.image e
  have hpc_ball : IsPreconnected (Metric.ball c R \ T) :=
    isPreconnected_ball_diff_finite hRpos hTfin
  have hD_diff : D \ S = e.symm '' (Metric.ball c R \ T) := by
    ext y
    constructor
    · intro hy
      have hyD : y ∈ D := hy.1
      have hyS : y ∉ S := hy.2
      refine ⟨e y, ?_, ?_⟩
      · refine ⟨hyD.2, ?_⟩
        intro hyT
        rcases hyT with ⟨z, hz, hzy⟩
        have hzD : z ∈ D := hz.2
        have hzsrc : z ∈ e.source := hzD.1
        have hysrc : y ∈ e.source := hyD.1
        have hzy' : e z = e y := hzy
        have hzy_eq : z = y := e.injOn hzsrc hysrc hzy'
        exact hyS (hzy_eq ▸ hz.1)
      · have hysrc : y ∈ e.source := hyD.1
        exact e.left_inv hysrc
    · rintro ⟨w, hw, rfl⟩
      have hwball : w ∈ Metric.ball c R := hw.1
      have hwT : w ∉ T := hw.2
      have hwtarget : w ∈ e.target := hclosed (Metric.ball_subset_closedBall hwball)
      have hDmem : e.symm w ∈ D := by
        exact extChartAt_symm_mem_chartDisk' hclosed hwball
      refine ⟨hDmem, ?_⟩
      intro hS
      apply hwT
      refine ⟨e.symm w, ⟨hS, hDmem⟩, ?_⟩
      exact e.right_inv hwtarget
  have hc : extChartAt 𝓘(ℂ) s s = c := by
    simp [e, c, extChartAt_eq_chartAt_toPartialEquiv']
  have hball_target : Metric.ball c R ⊆ (extChartAt 𝓘(ℂ) s).target := by
    have hclosed' := hclosed
    rw [hc] at hclosed'
    exact (Metric.ball_subset_closedBall).trans hclosed'
  have hcont : ContinuousOn e.symm (Metric.ball c R) :=
    (continuousOn_extChartAt_symm (I := 𝓘(ℂ)) s).mono hball_target
  refine ⟨D, hDopen, hsD, hSDfin, ?_, ?_⟩
  · rw [hD_diff]
    exact Set.image_nonempty.mpr (nonempty_ball_diff_finite hRpos hTfin)
  · rw [hD_diff]
    exact hpc_ball.image e.symm (hcont.mono Set.diff_subset)


/-- A nonempty open subset of a complex manifold is infinite. -/
lemma isOpen_infinite_of_nonempty {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : Set X} (hUopen : IsOpen U) (hUne : U.Nonempty) : U.Infinite := by
  classical
  obtain ⟨x, hxU⟩ := hUne
  obtain ⟨R, hRpos, hclosed, hRsub⟩ := exists_radius_disk_subset' x U hUopen hxU
  let e := extChartAt 𝓘(ℂ) x
  let c := e x
  have hc : c = e x := rfl
  have hinfinite_ball : (Metric.ball c R).Infinite := by
    let e0 : ℂ ≃ₜ Metric.ball (0 : ℂ) 1 := Homeomorph.unitBall (E := ℂ)
    let e1 : Metric.ball (0 : ℂ) 1 ≃ₜ Metric.ball c R :=
      (OpenPartialHomeomorph.unitBallBall c R hRpos).toHomeomorphSourceTarget
    let h : ℂ ≃ₜ Metric.ball c R := e0.trans e1
    have hinfC : (Set.univ : Set ℂ).Infinite := Set.infinite_univ
    have hh : ((fun z : ℂ => (h z : ℂ)) '' (Set.univ : Set ℂ)).Infinite :=
      Set.Infinite.image (f := fun z : ℂ => (h z : ℂ))
        (Subtype.val_injective.comp h.injective).injOn hinfC
    have hrange : Set.range (fun z : ℂ => (h z : ℂ)) = Metric.ball c R := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact (h z).2
      · intro hy
        refine ⟨h.symm ⟨y, hy⟩, ?_⟩
        exact congrArg Subtype.val (h.apply_symm_apply ⟨y, hy⟩)
    rw [Set.image_univ, hrange] at hh
    exact hh
  have hinj : Set.InjOn e.symm (Metric.ball c R) := by
    intro a ha b hb hab
    have haT : a ∈ e.target := hclosed (Metric.ball_subset_closedBall ha)
    have hbT : b ∈ e.target := hclosed (Metric.ball_subset_closedBall hb)
    calc a = e (e.symm a) := (e.right_inv haT).symm
      _ = e (e.symm b) := by rw [hab]
      _ = b := e.right_inv hbT
  have himg : e.symm '' (Metric.ball c R) = chartDisk' x R := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact extChartAt_symm_mem_chartDisk' hclosed hw
    · intro hy
      refine ⟨e y, hy.2, ?_⟩
      exact e.left_inv hy.1
  have hDinf : (chartDisk' x R).Infinite := by
    have h := hinfinite_ball.image hinj
    rwa [himg] at h
  exact hDinf.mono hRsub

/-- If `S` is locally finite in the sense of having finite intersection with some open
neighbourhood at each of its points, then `S` has empty interior. -/
lemma interior_eq_empty_of_localFinite {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {S : Set X}
    (hlocal : ∀ s ∈ S, ∃ U : Set X, IsOpen U ∧ s ∈ U ∧ (S ∩ U).Finite) :
    interior S = ∅ := by
  classical
  ext x
  constructor
  · intro hx
    have hxS : x ∈ S := interior_subset hx
    obtain ⟨U, hUopen, hxU, hSUfin⟩ := hlocal x hxS
    let W : Set X := U ∩ interior S
    have hWopen : IsOpen W := hUopen.inter isOpen_interior
    have hxW : x ∈ W := ⟨hxU, hx⟩
    have hWne : W.Nonempty := ⟨x, hxW⟩
    have hWinf : W.Infinite := isOpen_infinite_of_nonempty hWopen hWne
    have hWsub : W ⊆ S ∩ U := by
      intro y hy
      exact ⟨interior_subset hy.2, hy.1⟩
    exact hWinf.not_finite (hSUfin.subset hWsub)
  · intro h
    exact h.elim

/-- The complement of a closed set with empty interior and locally preconnected punctured
chart disks is preconnected and dense. -/
lemma isPreconnected_and_dense_compl_of_localChart {X : Type*} [TopologicalSpace X]
    [T2Space X] [ConnectedSpace X] [ChartedSpace ℂ X]
    {S : Set X} (hSclosed : IsClosed S) (hSint : interior S = ∅)
    (hlocal : ∀ s ∈ S, ∃ D : Set X, IsOpen D ∧ s ∈ D ∧
      (D \ S).Nonempty ∧ IsPreconnected (D \ S)) :
    IsPreconnected (Sᶜ) ∧ Dense (Sᶜ) := by
  classical
  have hdense : Dense (Sᶜ) := by
    rw [← interior_eq_empty_iff_dense_compl]
    exact hSint
  refine ⟨?_, hdense⟩
  unfold IsPreconnected
  intro u v hu hv hcover hAu hBv
  by_contra hno
  let A : Set X := Sᶜ ∩ u
  let B : Set X := Sᶜ ∩ v
  have hAopen : IsOpen A := hSclosed.isOpen_compl.inter hu
  have hBopen : IsOpen B := hSclosed.isOpen_compl.inter hv
  have hAB : A ∪ B = Sᶜ := by
    ext x
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx
      rcases hcover hx with hxu | hxv
      · exact Or.inl ⟨hx, hxu⟩
      · exact Or.inr ⟨hx, hxv⟩
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    apply hno
    refine ⟨x, ⟨hxA.1, hxA.2, hxB.2⟩⟩
  have hcl_disj : Disjoint (closure A) (closure B) := by
    rw [Set.disjoint_left]
    intro x hxAcl hxBcl
    by_cases hxS : x ∈ S
    · obtain ⟨D, hDopen, hxD, hne, hpc⟩ := hlocal x hxS
      obtain ⟨y, hyD, hyA⟩ := mem_closure_iff.mp hxAcl D hDopen hxD
      obtain ⟨z, hzD, hzB⟩ := mem_closure_iff.mp hxBcl D hDopen hxD
      have hyDS : y ∈ D \ S := ⟨hyD, hyA.1⟩
      have hzDS : z ∈ D \ S := ⟨hzD, hzB.1⟩
      have hcoverDS : D \ S ⊆ u ∪ v := fun w hw => hcover hw.2
      have hneU : ((D \ S) ∩ u).Nonempty := ⟨y, hyDS, hyA.2⟩
      have hneV : ((D \ S) ∩ v).Nonempty := ⟨z, hzDS, hzB.2⟩
      obtain ⟨w, hwDS, hwu, hwv⟩ := hpc u v hu hv hcoverDS hneU hneV
      exact hno ⟨w, ⟨hwDS.2, hwu, hwv⟩⟩
    · have hxSc : x ∈ Sᶜ := hxS
      have hxA : x ∈ A := by
        have hcoverx := hAB ▸ hxSc
        rcases hcoverx with hxA | hxB
        · exact hxA
        · exfalso
          have hmem := mem_closure_iff.mp hxAcl B hBopen hxB
          rcases hmem with ⟨y, hyB, hyA⟩
          exact Set.disjoint_left.mp hdisj hyA hyB
      have hxB : x ∈ B := by
        have hcoverx := hAB ▸ hxSc
        rcases hcoverx with hxA | hxB
        · exfalso
          have hmem := mem_closure_iff.mp hxBcl A hAopen hxA
          rcases hmem with ⟨y, hyA, hyB⟩
          exact Set.disjoint_left.mp hdisj hyA hyB
        · exact hxB
      exact Set.disjoint_left.mp hdisj hxA hxB
  have hcl_cover : closure A ∪ closure B = Set.univ := by
    rw [← closure_union, hAB, closure_compl, hSint, compl_empty]
  have hAne : A.Nonempty := hAu
  have hBne : B.Nonempty := hBv
  let U : Set X := (closure A)ᶜ
  let V : Set X := (closure B)ᶜ
  have hUopen : IsOpen U := isClosed_closure.isOpen_compl
  have hVopen : IsOpen V := isClosed_closure.isOpen_compl
  have hUsub : B ⊆ U := by
    intro x hx
    have hxcl : x ∈ closure B := subset_closure hx
    have hnotA : x ∉ closure A := fun h => Set.disjoint_left.mp hcl_disj h hxcl
    exact hnotA
  have hVsub : A ⊆ V := by
    intro x hx
    have hxcl : x ∈ closure A := subset_closure hx
    have hnotB : x ∉ closure B := fun h => Set.disjoint_left.mp hcl_disj hxcl h
    exact hnotB
  have hUneV : ((Set.univ : Set X) ∩ U).Nonempty := by
    obtain ⟨x, hx⟩ := hBne
    exact ⟨x, trivial, hUsub hx⟩
  have hVne : ((Set.univ : Set X) ∩ V).Nonempty := by
    obtain ⟨x, hx⟩ := hAne
    exact ⟨x, trivial, hVsub hx⟩
  have hcovX : (Set.univ : Set X) ⊆ U ∪ V := by
    intro x hx
    by_cases hxA : x ∈ closure A
    · right
      have hnotB : x ∉ closure B := fun h => Set.disjoint_left.mp hcl_disj hxA h
      exact hnotB
    · left
      have hnotA : x ∉ closure A := hxA
      exact hnotA
  have hcontra := isPreconnected_univ U V hUopen hVopen hcovX hUneV hVne
  rcases hcontra with ⟨x, -, hxU, hxV⟩
  have hmem : x ∈ closure A ∪ closure B := by
    rw [hcl_cover]
    exact Set.mem_univ x
  rcases hmem with hxA | hxB
  · exact hxU hxA
  · exact hxV hxB


/-- An open neighbourhood of a point avoiding a finite set not containing it. -/
lemma exists_open_nhds_notMem_finset {X : Type*} [TopologicalSpace X] [T2Space X]
    (t : Finset X) {y : X} (hy : y ∉ t) :
    ∃ O : Set X, IsOpen O ∧ y ∈ O ∧ ∀ z ∈ t, z ∉ O := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨Set.univ, isOpen_univ, Set.mem_univ y, by simp⟩
  | @insert a s ha ih =>
      have hya : a ≠ y := by
        intro h
        exact hy (by rw [h]; exact Finset.mem_insert_self y s)
      have hys : y ∉ s := fun h => hy (Finset.mem_insert_of_mem h)
      obtain ⟨O, hOopen, hyO, hOavoid⟩ := ih hys
      obtain ⟨U, V, hUopen, hVopen, hyU, haV, hUV⟩ := t2_separation hya.symm
      refine ⟨O ∩ U, hOopen.inter hUopen, ⟨hyO, hyU⟩, ?_⟩
      intro z hz hzmem
      rcases Finset.mem_insert.mp hz with rfl | hzs
      · exact Set.disjoint_left.mp hUV hzmem.2 haV
      · exact hOavoid z hzs hzmem.1

/-- If every point has an open neighbourhood meeting a set finitely, the set is discrete. -/
lemma isDiscrete_of_locallyFinite {X : Type*} [TopologicalSpace X] [T2Space X]
    {S : Set X} (hloc : ∀ y : X, ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ (S ∩ U).Finite) :
    IsDiscrete S := by
  classical
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro y hy
  obtain ⟨U, hUopen, hyU, hSUfin⟩ := hloc y
  let F : Set X := (S ∩ U) \ {y}
  have hFfin : F.Finite := hSUfin.subset Set.diff_subset
  have hyF : y ∉ F := by simp [F]
  let t : Finset X := hFfin.toFinset
  have hyt : y ∉ t := by
    simpa [t] using hyF
  obtain ⟨O, hOopen, hyO, hOavoid⟩ := exists_open_nhds_notMem_finset t hyt
  refine ⟨U ∩ O, hUopen.inter hOopen, ?_⟩
  apply Set.Subset.antisymm
  · intro w hw
    rw [Set.mem_singleton_iff]
    by_contra hne
    have hwF : w ∈ F := ⟨⟨hw.2, hw.1.1⟩, hne⟩
    have hwt : w ∈ t := by
      have := hFfin.mem_toFinset.mpr hwF
      simpa [t] using this
    exact hOavoid w hwt hw.1.2
  · intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst w
    exact ⟨⟨hyU, hyO⟩, hy⟩

/-- If every point of `S` has an open neighbourhood meeting `S` finitely, then each `y ∈ S`
has an open neighbourhood isolating `y` in `S`. -/
lemma exists_open_isolating_of_locallyFinite {X : Type*} [TopologicalSpace X] [T2Space X]
    {S : Set X} (hloc : ∀ y : X, ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ (S ∩ U).Finite)
    {y : X} (hy : y ∈ S) :
    ∃ V : Set X, IsOpen V ∧ y ∈ V ∧ ∀ w ∈ V, w ∈ S → w = y := by
  classical
  obtain ⟨U, hUopen, hyU, hSUfin⟩ := hloc y
  let F : Set X := (S ∩ U) \ {y}
  have hFfin : F.Finite := hSUfin.subset Set.diff_subset
  have hyF : y ∉ F := by simp [F]
  let t : Finset X := hFfin.toFinset
  have hyt : y ∉ t := by
    simpa [t] using hyF
  obtain ⟨O, hOopen, hyO, hOavoid⟩ := exists_open_nhds_notMem_finset t hyt
  refine ⟨U ∩ O, hUopen.inter hOopen, ⟨hyU, hyO⟩, ?_⟩
  intro w hw hwS
  by_contra hne
  have hwF : w ∈ F := by exact ⟨⟨hwS, hw.1⟩, hne⟩
  have hwt : w ∈ t := by
    have := hFfin.mem_toFinset.mpr hwF
    simpa [t] using this
  exact hOavoid w hwt hw.2

/-- A point and a compact set are separated by disjoint open neighbourhoods. -/
lemma exists_open_nhds_disjoint_finite {X : Type*} [TopologicalSpace X] [T2Space X]
    {y : X} {F : Set X} (hF : F.Finite) (hy : y ∉ F) :
    ∃ O : Set X, IsOpen O ∧ y ∈ O ∧ ∀ z ∈ F, z ∉ O := by
  classical
  let t : Finset X := hF.toFinset
  have hyt : y ∉ t := by
    intro h
    have : y ∈ F := hF.mem_toFinset.mp (by simpa [t] using h)
    exact hy this
  obtain ⟨O, hOopen, hyO, hOavoid⟩ := exists_open_nhds_notMem_finset t hyt
  refine ⟨O, hOopen, hyO, ?_⟩
  intro z hz hzO
  have hzt : z ∈ t := by
    have := hF.mem_toFinset.mpr hz
    simpa [t] using this
  exact hOavoid z hzt hzO


/-- The critical values of a proper holomorphic map form a closed locally finite subset of
the target. -/
lemma isClosed_and_locallyFinite_criticalValues_of_proper {M N : Type*} [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) ω N]
    {f : M → N} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hproper : IsProperMap f)
    (hnotconst : ¬ ∃ c : N, ∀ x, f x = c) :
    IsClosed (f '' {x : M | mfderiv 𝓘(ℂ) 𝓘(ℂ) f x = 0}) ∧
      ∀ y : N, ∃ U : Set N, IsOpen U ∧ y ∈ U ∧
        ((f '' {x : M | mfderiv 𝓘(ℂ) 𝓘(ℂ) f x = 0}) ∩ U).Finite := by
  classical
  let Z : Set M := {x : M | mfderiv 𝓘(ℂ) 𝓘(ℂ) f x = 0}
  have hZclosed : IsClosed Z := isClosed_mfderiv_eq_zero_general hf
  have hZdisc : IsDiscrete Z := isDiscrete_mfderiv_eq_zero_general hf hnotconst
  refine ⟨hproper.isClosedMap Z hZclosed, ?_⟩
  intro y
  obtain ⟨R, hRpos, hclosed, -⟩ := exists_radius_disk_subset' y Set.univ isOpen_univ (Set.mem_univ y)
  let e := extChartAt 𝓘(ℂ) y
  let c := e y
  let K : Set N := e.symm '' Metric.closedBall c R
  have hKcomp : IsCompact K := by
    refine (isCompact_closedBall c R).image_of_continuousOn ?_
    exact (continuousOn_extChartAt_symm (I := 𝓘(ℂ)) y).mono hclosed
  let U : Set N := chartDisk' y R
  have hUopen : IsOpen U := isOpen_chartDisk' y R
  have hyU : y ∈ U := center_mem_chartDisk' hRpos
  have hUsubK : U ⊆ K := by
    intro z hz
    refine ⟨e z, Metric.ball_subset_closedBall hz.2, ?_⟩
    exact e.left_inv hz.1
  refine ⟨U, hUopen, hyU, ?_⟩
  have hprecomp : IsCompact (f ⁻¹' K) := hproper.isCompact_preimage hKcomp
  have hZprec : IsCompact (Z ∩ f ⁻¹' K) := hprecomp.inter_left hZclosed
  have hZprecfin : (Z ∩ f ⁻¹' K).Finite :=
    hZprec.finite (hZdisc.mono Set.inter_subset_left)
  have hSsub : (f '' Z) ∩ U ⊆ f '' (Z ∩ f ⁻¹' K) := by
    rintro w ⟨⟨z, hzZ, rfl⟩, hwU⟩
    refine ⟨z, ⟨hzZ, ?_⟩, rfl⟩
    exact hUsubK hwU
  exact (hZprecfin.image f).subset hSsub

/-- In a trivialization over `U`, all fibers over points of `U` have the same cardinality. -/
lemma natCard_fiber_eq_of_homeomorph_general {E X I : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [TopologicalSpace I] {f : E → X} {U : Set X} {y : X}
    (H : f ⁻¹' U ≃ₜ U × I)
    (hH : ∀ x : f ⁻¹' U, (H x).1.1 = f x)
    (hy : y ∈ U) :
    Nat.card (f ⁻¹' {y}) = Nat.card I := by
  classical
  let j : f ⁻¹' {y} → f ⁻¹' U := fun x =>
    ⟨x.1, by
      show f x.1 ∈ U
      rw [show f x.1 = y from x.2]
      exact hy⟩
  let toI : f ⁻¹' {y} → I := fun x => (H (j x)).2
  let fromI : I → f ⁻¹' {y} := fun i =>
    let z : f ⁻¹' U := H.symm (⟨y, hy⟩, i)
    ⟨z.1, by
      change f z.1 = y
      have hz : H z = (⟨y, hy⟩, i) := H.apply_symm_apply _
      have hval : (H z).1.1 = f z.1 := hH z
      rw [← hval, hz]⟩
  let e : (f ⁻¹' {y}) ≃ I :=
  { toFun := toI
    invFun := fromI
    left_inv := fun x => by
      apply Subtype.ext
      dsimp only [fromI, toI]
      have hfirst : (H (j x)).1 = ⟨y, hy⟩ := by
        apply Subtype.ext
        have hval : (H (j x)).1.1 = f (j x).1 := hH (j x)
        change (H (j x)).1.1 = y
        rw [hval]
        exact x.2
      have hx : H (j x) = (⟨y, hy⟩, (H (j x)).2) := by
        rw [← hfirst]
      have hsymm : H.symm (⟨y, hy⟩, (H (j x)).2) = j x := by
        rw [← hx]
        exact H.symm_apply_apply (j x)
      exact congrArg Subtype.val hsymm
    right_inv := fun i => by
      set z : f ⁻¹' U := H.symm (⟨y, hy⟩, i) with hzdef
      have hz : H z = (⟨y, hy⟩, i) := H.apply_symm_apply _
      have hj : j (fromI i) = z := by
        apply Subtype.ext
        rfl
      change (H (j (fromI i))).2 = i
      rw [hj, hz] }
  exact Nat.card_congr e

/-- For a covering map on `U`, the cardinality of the fibers is locally constant on `U`. -/
lemma isLocallyConstant_natCard_fiber_general {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} {U : Set X} (hcover : IsCoveringMapOn f U) :
    IsLocallyConstant (fun x : U => Nat.card (f ⁻¹' {x.1})) := by
  classical
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  rcases hcover x.1 x.2 with ⟨hdiscrete, V, hxV, hVopen, hfVopen, H, hH⟩
  refine ⟨{y : U | y.1 ∈ V}, hVopen.preimage continuous_subtype_val, hxV, ?_⟩
  intro y hy
  have hcard := natCard_fiber_eq_of_homeomorph_general (f := f) H hH hy
  simpa using hcard

/-- A proper holomorphic map is a covering map over the complement of its critical values. -/
lemma isCoveringMapOn_regularValues_of_proper {M N : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) ω N]
    {f : M → N} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hproper : IsProperMap f) :
    IsCoveringMapOn f ((f '' {x : M | mfderiv 𝓘(ℂ) 𝓘(ℂ) f x = 0})ᶜ) := by
  classical
  let Z : Set M := {x : M | mfderiv 𝓘(ℂ) 𝓘(ℂ) f x = 0}
  let S : Set N := f '' Z
  let U : Set N := Sᶜ
  have hloc0 : IsLocalHomeomorphOn f {x : M | mfderiv 𝓘(ℂ) 𝓘(ℂ) f x ≠ 0} :=
    isLocalHomeomorphOn_regular_of_mfderiv_ne_zero hf
  have hloc : IsLocalHomeomorphOn f (f ⁻¹' U) := by
    refine hloc0.mono ?_
    intro x hx
    change f x ∉ S at hx
    intro hzero
    exact hx ⟨x, hzero, rfl⟩
  have hfin : ∀ w ∈ U, (f ⁻¹' {w}).Finite := by
    intro w hw
    let P : Set M := f ⁻¹' {w}
    have hPU : P ⊆ f ⁻¹' U := by
      intro x hx
      change f x ∈ U
      have hxw : f x = w := hx
      rw [hxw]
      exact hw
    have hlocfib : IsLocalHomeomorphOn f P := hloc.mono hPU
    haveI : Subsingleton (f '' P) := by
      refine (Set.subsingleton_coe _).mpr ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hxw : f x = w := hx
      have hyw : f y = w := hy
      rw [hxw, hyw]
    haveI : DiscreteTopology P := hlocfib.discreteTopology_of_image
    have hcompact : IsCompact P := by
      have hsingle : IsCompact ({w} : Set N) := isCompact_singleton
      simpa [P] using hproper.isCompact_preimage hsingle
    haveI : CompactSpace P := isCompact_iff_compactSpace.mp hcompact
    change P.Finite
    exact Set.finite_coe_iff.mpr (finite_of_compact_of_discrete (X := P))
  exact hproper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn hfin hloc


/-- If a bijective holomorphic map has nonzero derivative at the preimage of `y`, then its
inverse is holomorphic at `y`. -/
lemma mdifferentiableAt_inv_of_regular {M N : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) ω N]
    {f : M → N} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    {e : M ≃ₜ N} (he : ∀ x, e x = f x) {y : N}
    (hreg : mfderiv 𝓘(ℂ) 𝓘(ℂ) f (e.symm y) ≠ 0) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm y := by
  classical
  have hcont : ContinuousAt e.symm y := e.symm.continuous.continuousAt
  let p : M := e.symm y
  let eX := chartAt ℂ p
  let eY := chartAt ℂ y
  let c := eX p
  let g : ℂ → ℂ := fun w => eY (f (eX.symm w))
  have hEp : e p = y := e.apply_symm_apply y
  have hfp : f p = y := by rw [← he p]; exact hEp
  have hcsource : p ∈ eX.source := mem_chart_source ℂ p
  have hcsymm : eX.symm c = p := eX.left_inv hcsource
  obtain ⟨R, hRpos, hclosed_ext, hmaps⟩ := exists_chart_radius_for_map hf p
  have hcenter : extChartAt 𝓘(ℂ) p p = c := by
    simp [eX, c, extChartAt_eq_chartAt_toPartialEquiv']
  have hmapsY : chartDisk' p R ⊆ f ⁻¹' eY.source := by
    simpa [eY, hfp] using hmaps
  have hdiff : DifferentiableOn ℂ g (Metric.ball c R) := by
    have h := differentiableOn_chartMap_of_mdifferentiable hf hclosed_ext hmaps
    simpa [g, eX, eY, c, hcenter, hfp, extChartAt_eq_chartAt_toPartialEquiv'] using h
  have hcball : c ∈ Metric.ball c R := Metric.mem_ball_self hRpos
  have hana : AnalyticAt ℂ g c := hdiff.analyticOnNhd Metric.isOpen_ball c hcball
  have hderiv_ne : deriv g c ≠ 0 := by
    intro hzero
    have hzero_mf : mfderiv 𝓘(ℂ) 𝓘(ℂ) f p = 0 := by
      apply (mfderiv_eq_zero_iff_deriv_chartPair hf
        (mdifferentiable_chart (H := ℂ) (I := 𝓘(ℂ)) p)
        (mdifferentiable_chart (H := ℂ) (I := 𝓘(ℂ)) y)
        hcsource (by rw [hfp]; exact mem_chart_source ℂ y)).mpr
      simpa [g, eX, eY, c] using hzero
    exact hreg hzero_mf
  have hstrict : HasStrictDerivAt g (deriv g c) c := hana.hasStrictDerivAt
  let ycoord : ℂ := eY y
  have hy_source : y ∈ eY.source := mem_chart_source ℂ y
  have hycoord_mem : ycoord ∈ eY.target := eY.map_source hy_source
  have hY_symm : ∀ w : ℂ, (extChartAt 𝓘(ℂ) y).symm w = eY.symm w := by
    intro w
    rw [extChartAt_eq_chartAt_toPartialEquiv']
    rfl
  have hX_apply : ∀ z : M, (extChartAt 𝓘(ℂ) p) z = eX z := by
    intro z
    rw [extChartAt_eq_chartAt_toPartialEquiv']
    rfl
  let hfun : ℂ → ℂ := fun w => eX (e.symm (eY.symm w))
  have hfun_at : hfun ycoord = c := by
    change eX (e.symm (eY.symm (eY y))) = c
    rw [eY.left_inv hy_source]
  have hincl_cont : ContinuousAt (eY.symm : ℂ → N) ycoord :=
    eY.continuousAt_symm hycoord_mem
  have hinner_cont : ContinuousAt (fun w : ℂ => e.symm (eY.symm w)) ycoord :=
    e.symm.continuous.continuousAt.comp hincl_cont
  have hy_val : e.symm (eY.symm ycoord) = p := by
    change e.symm (eY.symm (eY y)) = p
    rw [eY.left_inv hy_source]
  have hfun_cont : ContinuousAt hfun ycoord := by
    have heX_at : ContinuousAt (eX : M → ℂ) (e.symm (eY.symm ycoord)) := by
      rw [hy_val]
      exact eX.continuousAt hcsource
    have hcomp := ContinuousAt.comp (f := fun w : ℂ => e.symm (eY.symm w))
      heX_at hinner_cont
    simpa [hfun, Function.comp_def] using hcomp
  have hlocal_left : ∀ᶠ w in 𝓝 ycoord, g (hfun w) = w := by
    have htarget_ev : ∀ᶠ w in 𝓝 ycoord, w ∈ eY.target :=
      eY.open_target.mem_nhds hycoord_mem
    have hsource_ev : ∀ᶠ w in 𝓝 ycoord, e.symm (eY.symm w) ∈ eX.source := by
      have hmem : eX.source ∈ 𝓝 (e.symm (eY.symm ycoord)) := by
        rw [hy_val]
        exact eX.open_source.mem_nhds hcsource
      exact hinner_cont.preimage_mem_nhds hmem
    filter_upwards [htarget_ev, hsource_ev] with w hwtgt hwsrc
    have hright : eY (eY.symm w) = w := eY.right_inv hwtgt
    have he_symm : e (e.symm (eY.symm w)) = eY.symm w := e.apply_symm_apply _
    have hleftX : eX.symm (eX (e.symm (eY.symm w))) = e.symm (eY.symm w) :=
      eX.left_inv hwsrc
    have hfval : f (e.symm (eY.symm w)) = eY.symm w := by
      rw [← he (e.symm (eY.symm w)), he_symm]
    change eY (f (eX.symm (eX (e.symm (eY.symm w))))) = w
    rw [hleftX, hfval, hright]
  have hstrict_h : HasStrictDerivAt hfun (deriv g c)⁻¹ ycoord := by
    refine HasStrictDerivAt.of_local_left_inverse hfun_cont ?_ hderiv_ne hlocal_left
    simpa [hfun_at, hcsymm] using hstrict
  have hdiff_h : DifferentiableAt ℂ hfun ycoord :=
    hstrict_h.hasStrictFDerivAt.differentiableAt
  have hwritten : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) y e.symm = hfun := by
    funext w
    unfold writtenInExtChartAt
    simp only [Function.comp_apply, hY_symm]
    change (extChartAt 𝓘(ℂ) p) (e.symm (eY.symm w)) = eX (e.symm (eY.symm w))
    rw [hX_apply]
  rw [mdifferentiableAt_iff]
  refine ⟨hcont, ?_⟩
  rw [ModelWithCorners.Boundaryless.range_eq_univ, differentiableWithinAt_univ, hwritten]
  have hchart_y : (extChartAt 𝓘(ℂ) y) y = ycoord := by
    rw [extChartAt_eq_chartAt_toPartialEquiv']
    rfl
  rw [hchart_y]
  exact hdiff_h


/-- If the only possible critical value of a bijective holomorphic map in an open set `V`
is the point `y` itself, then the inverse extends holomorphically across `y` by removable
singularity. -/
lemma mdifferentiableAt_inv_of_isolated_critical {M N : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) ω N]
    {f : M → N} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    {e : M ≃ₜ N} (he : ∀ x, e x = f x) {y : N}
    {V : Set N} (hVopen : IsOpen V) (hyV : y ∈ V)
    (hregV : ∀ w ∈ V, w ≠ y → mfderiv 𝓘(ℂ) 𝓘(ℂ) f (e.symm w) ≠ 0) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm y := by
  classical
  have hcont : ContinuousAt e.symm y := e.symm.continuous.continuousAt
  let p : M := e.symm y
  let eX := chartAt ℂ p
  let eY := chartAt ℂ y
  let ycoord : ℂ := eY y
  let c : ℂ := eX p
  have hcsource : p ∈ eX.source := mem_chart_source ℂ p
  have hy_source : y ∈ eY.source := mem_chart_source ℂ y
  have hycoord_mem : ycoord ∈ eY.target := eY.map_source hy_source
  have hY_symm : ∀ w : ℂ, (extChartAt 𝓘(ℂ) y).symm w = eY.symm w := by
    intro w
    rw [extChartAt_eq_chartAt_toPartialEquiv']
    rfl
  have hX_apply : ∀ z : M, (extChartAt 𝓘(ℂ) p) z = eX z := by
    intro z
    rw [extChartAt_eq_chartAt_toPartialEquiv']
    rfl
  let hfun : ℂ → ℂ := fun w => eX (e.symm (eY.symm w))
  have hwritten : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) y e.symm = hfun := by
    funext w
    unfold writtenInExtChartAt
    simp only [Function.comp_apply, hY_symm]
    change (extChartAt 𝓘(ℂ) p) (e.symm (eY.symm w)) = eX (e.symm (eY.symm w))
    rw [hX_apply]
  have hincl_cont : ContinuousAt (eY.symm : ℂ → N) ycoord :=
    eY.continuousAt_symm hycoord_mem
  have hinner_cont : ContinuousAt (fun w : ℂ => e.symm (eY.symm w)) ycoord :=
    e.symm.continuous.continuousAt.comp hincl_cont
  have hy_val_inner : e.symm (eY.symm ycoord) = p := by
    change e.symm (eY.symm (eY y)) = p
    rw [eY.left_inv hy_source]
  have hfun_cont : ContinuousAt hfun ycoord := by
    have heX_at : ContinuousAt (eX : M → ℂ) (e.symm (eY.symm ycoord)) := by
      rw [hy_val_inner]
      exact eX.continuousAt hcsource
    have hcomp := ContinuousAt.comp (f := fun w : ℂ => e.symm (eY.symm w))
      heX_at hinner_cont
    simpa [hfun, Function.comp_def] using hcomp
  have hcontFy : ContinuousAt (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) y e.symm) ycoord := by
    rw [hwritten]
    exact hfun_cont
  -- choose a small coordinate neighborhood of `ycoord`
  have hmem1 : eY.target ∈ 𝓝 ycoord := eY.open_target.mem_nhds hycoord_mem
  have hmem2 : (eY.symm : ℂ → N) ⁻¹' V ∈ 𝓝 ycoord := by
    have hVnhd : V ∈ 𝓝 (eY.symm ycoord) := by
      have : eY.symm ycoord = y := by
        change eY.symm (eY y) = y
        exact eY.left_inv hy_source
      rw [this]
      exact hVopen.mem_nhds hyV
    exact hincl_cont.preimage_mem_nhds hVnhd
  have hmem3 : (fun w : ℂ => e.symm (eY.symm w)) ⁻¹' eX.source ∈ 𝓝 ycoord := by
    have hmem : eX.source ∈ 𝓝 ((fun w : ℂ => e.symm (eY.symm w)) ycoord) := by
      change eX.source ∈ 𝓝 (e.symm (eY.symm ycoord))
      rw [hy_val_inner]
      exact eX.open_source.mem_nhds hcsource
    exact hinner_cont.preimage_mem_nhds hmem
  have hinter : (eY.target ∩
      ((eY.symm : ℂ → N) ⁻¹' V ∩
        (fun w : ℂ => e.symm (eY.symm w)) ⁻¹' eX.source)) ∈ 𝓝 ycoord :=
    Filter.inter_mem hmem1 (Filter.inter_mem hmem2 hmem3)
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp hinter
  have hpunct : ∀ᶠ w in 𝓝[≠] ycoord,
      DifferentiableAt ℂ (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) y e.symm) w := by
    have hW : ∀ᶠ w in 𝓝 ycoord, w ∈ Metric.ball ycoord ε :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hεpos)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hW] with w hwW hwne
    have hwne' : w ≠ ycoord := by simpa using hwne
    have hw_all := hεsub hwW
    have hwtarget : w ∈ eY.target := hw_all.1
    have hwV : eY.symm w ∈ V := hw_all.2.1
    have hwsrc : e.symm (eY.symm w) ∈ eX.source := hw_all.2.2
    let z0 : N := eY.symm w
    have hz0_source : z0 ∈ eY.source := eY.map_target hwtarget
    have hz0_val : eY z0 = w := eY.right_inv hwtarget
    have hz0_ne_y : z0 ≠ y := by
      intro hzy
      apply hwne'
      calc w = eY z0 := hz0_val.symm
        _ = eY y := by rw [hzy]
        _ = ycoord := rfl
    have hreg_z0 : mfderiv 𝓘(ℂ) 𝓘(ℂ) f (e.symm z0) ≠ 0 :=
      hregV z0 hwV hz0_ne_y
    have hMDz : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm z0 :=
      mdifferentiableAt_inv_of_regular hf he hreg_z0
    have hxsource : z0 ∈ (chartAt ℂ y).source := hz0_source
    have hysource : e.symm z0 ∈ (chartAt ℂ p).source := hwsrc
    have hchart_diff := (mdifferentiableAt_iff_of_mem_source
      (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)) (f := e.symm) (x := y) (y := p)
      (x' := z0) hxsource hysource).mp hMDz
    have hpoint : (extChartAt 𝓘(ℂ) y) z0 = w := by
      simp [z0, eY, ycoord, hz0_val, extChartAt_eq_chartAt_toPartialEquiv']
    have hdw : DifferentiableAt ℂ (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) y e.symm) w := by
      have hd2 := hchart_diff.2
      rw [ModelWithCorners.Boundaryless.range_eq_univ] at hd2
      rw [hpoint] at hd2
      simpa [writtenInExtChartAt] using hd2.differentiableAt
    exact hdw
  have hanalytic : AnalyticAt ℂ (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) y e.symm) ycoord :=
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hpunct hcontFy
  rw [mdifferentiableAt_iff]
  refine ⟨hcont, ?_⟩
  have hchart_y : (extChartAt 𝓘(ℂ) y) y = ycoord := by
    rw [extChartAt_eq_chartAt_toPartialEquiv']
    rfl
  rw [ModelWithCorners.Boundaryless.range_eq_univ, differentiableWithinAt_univ, hwritten, hchart_y]
  exact hanalytic.differentiableAt


/-- **Degree-one proper holomorphic maps are homeomorphisms with holomorphic inverse.**
Let `f : M → N` be a proper holomorphic map between connected Hausdorff Riemann surfaces.
If some fibre `f ⁻¹' {y₀}` is a singleton `{x₀}` and `f` is unramified at `x₀`, then `f` is a
homeomorphism, and its inverse is holomorphic. -/
theorem biholomorph_of_isProperMap_of_unique_preimage
    {M N : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M]
    [TopologicalSpace N] [T2Space N] [ConnectedSpace N]
    [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) ω N]
    {f : M → N} (hf_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hf_prop : IsProperMap f) {x₀ : M} {y₀ : N}
    (hf_uniq : f ⁻¹' {y₀} = {x₀})
    (hf_deriv : mfderiv 𝓘(ℂ) 𝓘(ℂ) f x₀ ≠ 0) :
    ∃ e : M ≃ₜ N, (∀ x, e x = f x) ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := by
  classical
  have hnotconst : ¬ ∃ c : N, ∀ x, f x = c := not_const_of_mfderiv_ne_zero hf_deriv
  let Z : Set M := {x : M | mfderiv 𝓘(ℂ) 𝓘(ℂ) f x = 0}
  let S : Set N := f '' Z
  have hcrit := isClosed_and_locallyFinite_criticalValues_of_proper hf_holo hf_prop hnotconst
  have hSclosed : IsClosed S := hcrit.1
  have hSloc : ∀ y : N, ∃ U : Set N, IsOpen U ∧ y ∈ U ∧ (S ∩ U).Finite := hcrit.2
  have hSint : interior S = ∅ := interior_eq_empty_of_localFinite (fun s _ => hSloc s)
  have hlocal : ∀ s ∈ S, ∃ D : Set N, IsOpen D ∧ s ∈ D ∧ (S ∩ D).Finite ∧
      (D \ S).Nonempty ∧ IsPreconnected (D \ S) :=
    fun s hs => exists_chartDisk_diff_preconnected_of_localFinite (fun s _ => hSloc s) hs
  have hUdata := isPreconnected_and_dense_compl_of_localChart hSclosed hSint
    (fun s hs => by
      obtain ⟨D, hDopen, hsD, -, hne, hpc⟩ := hlocal s hs
      exact ⟨D, hDopen, hsD, hne, hpc⟩)
  have hUconn : IsPreconnected (Sᶜ) := hUdata.1
  have hUdense : Dense (Sᶜ) := hUdata.2
  have hfx0 : f x₀ = y₀ := by
    have h : x₀ ∈ f ⁻¹' {y₀} := by rw [hf_uniq]; rfl
    simpa using h
  have hy0U : y₀ ∈ Sᶜ := by
    change y₀ ∉ S
    rintro ⟨z, hzZ, hfz⟩
    have hzmem : z ∈ f ⁻¹' {y₀} := by simpa using hfz
    rw [hf_uniq] at hzmem
    have hzx : z = x₀ := by simpa using hzmem
    rw [hzx] at hzZ
    exact hf_deriv hzZ
  have hcover : IsCoveringMapOn f (Sᶜ) :=
    isCoveringMapOn_regularValues_of_proper hf_holo hf_prop
  have hLC : IsLocallyConstant (fun w : ↥(Sᶜ) => Nat.card (f ⁻¹' {w.1})) :=
    isLocallyConstant_natCard_fiber_general hcover
  have hcard0 : Nat.card (f ⁻¹' {y₀}) = 1 := by
    rw [hf_uniq]
    haveI : Nonempty ({x₀} : Set M) := ⟨⟨x₀, rfl⟩⟩
    haveI : Subsingleton ({x₀} : Set M) := by
      constructor
      intro a b
      exact Subtype.ext (by rw [Set.mem_singleton_iff.mp a.2, Set.mem_singleton_iff.mp b.2])
    exact Nat.card_unique
  haveI : PreconnectedSpace ↥(Sᶜ) := isPreconnected_iff_preconnectedSpace.mp hUconn
  have hcard_regular : ∀ w : N, w ∈ Sᶜ → Nat.card (f ⁻¹' {w}) = 1 := by
    intro w hw
    have h := hLC.apply_eq_of_preconnectedSpace
      (x := (⟨y₀, hy0U⟩ : ↥(Sᶜ))) (y := (⟨w, hw⟩ : ↥(Sᶜ)))
    exact h.symm.trans hcard0
  have hopen : IsOpenMap f :=
    isOpenMap_of_mdifferentiable_of_mfderiv_ne_zero hf_holo hf_deriv
  have hinj : Function.Injective f := by
    intro x x' hxx
    by_contra hne
    obtain ⟨U1, U2, hU1open, hU2open, hxU1, hx'U2, hdisj⟩ := t2_separation hne
    let O1 : Set N := f '' U1
    let O2 : Set N := f '' U2
    have hO1open : IsOpen O1 := hopen U1 hU1open
    have hO2open : IsOpen O2 := hopen U2 hU2open
    have hw0O1 : f x ∈ O1 := ⟨x, hxU1, rfl⟩
    have hw0O2 : f x ∈ O2 := ⟨x', hx'U2, hxx.symm⟩
    let V : Set N := O1 ∩ O2
    have hVopen : IsOpen V := hO1open.inter hO2open
    have hVne : V.Nonempty := ⟨f x, hw0O1, hw0O2⟩
    obtain ⟨w, hwV, hwU⟩ := hUdense.inter_open_nonempty V hVopen hVne
    obtain ⟨p', hp'U1, hp'w⟩ := hwV.1
    obtain ⟨q', hq'U2, hq'w⟩ := hwV.2
    have hcard := hcard_regular w hwU
    haveI : Subsingleton (f ⁻¹' {w}) := (Nat.card_eq_one_iff_unique.mp hcard).1
    let pfib : f ⁻¹' {w} := ⟨p', hp'w⟩
    let qfib : f ⁻¹' {w} := ⟨q', hq'w⟩
    have hpq_sub : pfib = qfib := Subsingleton.elim pfib qfib
    have hpq : p' = q' := congrArg Subtype.val hpq_sub
    have hp'U2 : p' ∈ U2 := by rwa [hpq]
    exact Set.disjoint_left.mp hdisj hp'U1 hp'U2
  have hsurj : Function.Surjective f := by
    have hRangeOpen : IsOpen (Set.range f) := by
      simpa [Set.image_univ] using hopen Set.univ isOpen_univ
    have hRangeClosed : IsClosed (Set.range f) := hf_prop.isClosed_range
    have hRangeNe : (Set.univ ∩ Set.range f : Set N).Nonempty := by
      refine ⟨y₀, trivial, ?_⟩
      exact ⟨x₀, hfx0⟩
    have hsub : (Set.univ : Set N) ⊆ Set.range f :=
      isPreconnected_univ.subset_isClopen ⟨hRangeClosed, hRangeOpen⟩ hRangeNe
    intro y
    have hy : y ∈ Set.range f := hsub (Set.mem_univ y)
    simpa [Set.mem_range] using hy
  let e : M ≃ₜ N :=
    (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed
      hf_holo.continuous hf_prop.isClosedMap
  have he : ∀ x, e x = f x := by
    intro x
    rfl
  refine ⟨e, he, ?_⟩
  intro y
  by_cases hreg : mfderiv 𝓘(ℂ) 𝓘(ℂ) f (e.symm y) ≠ 0
  · exact mdifferentiableAt_inv_of_regular hf_holo he hreg
  · have hycrit : mfderiv 𝓘(ℂ) 𝓘(ℂ) f (e.symm y) = 0 := by
      by_contra hne
      exact hreg hne
    have hyS : y ∈ S := by
      refine ⟨e.symm y, hycrit, ?_⟩
      rw [← he (e.symm y)]
      exact e.apply_symm_apply y
    obtain ⟨V, hVopen, hyV, hisol⟩ := exists_open_isolating_of_locallyFinite hSloc hyS
    exact mdifferentiableAt_inv_of_isolated_critical hf_holo he hVopen hyV
      (fun w hwV hwne => by
        intro hzero
        have hwS : w ∈ S := by
          refine ⟨e.symm w, hzero, ?_⟩
          rw [← he (e.symm w)]
          exact e.apply_symm_apply w
        have hwy : w = y := hisol w hwV hwS
        exact hwne hwy)

end RiemannSurface

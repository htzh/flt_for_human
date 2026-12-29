/-
# Perron's theorem on a complex manifold

This module develops the Perron supremum method for the Laplace equation on a complex
manifold `X` modelled on `ℂ`.

Main contents:

* canonical coordinate disks `perronChartDisk p R`;
* the strong local subharmonicity predicate `SubharmonicOnCharts`, which requires planar
  subharmonicity in every canonical chart ball (this is the chart-compatible form of
  `SubharmonicOn` needed for the surface Poisson modification);
* the surface Poisson modification `poissonModifySurface`, together with its agreement,
  domination, harmonicity and subharmonicity preservation properties;
* `PerronFamily` and `perronFunction`;
* Perron's theorem: the supremum of a Perron family is harmonic in every canonical chart.
-/
module

public import Reserve.RiemannSurface.Subharmonic
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

open scoped Topology Manifold ContDiff
open Filter Complex Metric Real Set
open MeasureTheory

noncomputable section

namespace RiemannSurface

open RiemannSurface.DiskPoisson

/-! ## Canonical coordinate disks -/

/-- The canonical coordinate disk of radius `R` about `p`. -/
def perronChartDisk {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (p : X) (R : ℝ) : Set X :=
  (extChartAt 𝓘(ℂ) p).source ∩
    (extChartAt 𝓘(ℂ) p) ⁻¹' Metric.ball (extChartAt 𝓘(ℂ) p p) R

lemma isOpen_perronChartDisk {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (p : X) (R : ℝ) : IsOpen (perronChartDisk p R) := by
  unfold perronChartDisk
  exact (continuousOn_extChartAt (I := 𝓘(ℂ)) p).isOpen_inter_preimage
    (isOpen_extChartAt_source (I := 𝓘(ℂ)) p) Metric.isOpen_ball

lemma center_mem_perronChartDisk {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {p : X} {R : ℝ} (hR : 0 < R) : p ∈ perronChartDisk p R :=
  ⟨mem_extChartAt_source p, Metric.mem_ball_self hR⟩

lemma perronChartDisk_subset_source {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (p : X) (R : ℝ) : perronChartDisk p R ⊆ (extChartAt 𝓘(ℂ) p).source :=
  Set.inter_subset_left

lemma perronChartDisk_mono {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {p : X} {r R : ℝ} (hrR : r ≤ R) : perronChartDisk p r ⊆ perronChartDisk p R := by
  rintro y ⟨hysrc, hyball⟩
  exact ⟨hysrc, Metric.ball_subset_ball hrR hyball⟩

/-- The local shrinking lemma for canonical coordinate disks. -/
theorem exists_perronRadius_disk_subset {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (p : X) (V : Set X) (hVopen : IsOpen V) (hpV : p ∈ V) :
    ∃ ρ > 0,
      Metric.closedBall (extChartAt 𝓘(ℂ) p p) ρ ⊆ (extChartAt 𝓘(ℂ) p).target ∧
      perronChartDisk p ρ ⊆ V := by
  set e := extChartAt 𝓘(ℂ) p with he
  set c := e p with hc
  have hsymmnhd : e.symm ⁻¹' V ∈ nhds c := by
    have hVnhd : V ∈ nhds (e.symm c) := by
      rw [hc, he, extChartAt_to_inv (I := 𝓘(ℂ)) p]
      exact hVopen.mem_nhds hpV
    have := (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) p).preimage_mem_nhds hVnhd
    simpa [he, hc] using this
  have htgtnhd : e.target ∈ nhds c :=
    (isOpen_extChartAt_target (I := 𝓘(ℂ)) p).mem_nhds (mem_extChartAt_target p)
  obtain ⟨ρ₁, hρ₁pos, hρ₁sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hsymmnhd htgtnhd)
  refine ⟨ρ₁ / 2, half_pos hρ₁pos, ?_, ?_⟩
  · exact (Metric.closedBall_subset_ball (half_lt_self hρ₁pos)).trans
      (hρ₁sub.trans Set.inter_subset_right)
  · rintro y ⟨hysrc, hyball⟩
    have hyball' : e y ∈ Metric.ball c ρ₁ := Metric.ball_subset_ball (by linarith) hyball
    have hmem : e y ∈ e.symm ⁻¹' V := (hρ₁sub hyball').1
    rwa [Set.mem_preimage, e.left_inv hysrc] at hmem

lemma extChartAt_symm_mem_perronChartDisk {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {p : X} {R : ℝ}
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p p) R ⊆ (extChartAt 𝓘(ℂ) p).target)
    {w : ℂ} (hw : w ∈ Metric.ball (extChartAt 𝓘(ℂ) p p) R) :
    (extChartAt 𝓘(ℂ) p).symm w ∈ perronChartDisk p R := by
  set e := extChartAt 𝓘(ℂ) p with he
  have hwcl : w ∈ Metric.closedBall (e p) R := Metric.ball_subset_closedBall hw
  have hwt : w ∈ e.target := hclosed hwcl
  refine ⟨e.map_target hwt, ?_⟩
  rw [Set.mem_preimage]
  change e (e.symm w) ∈ Metric.ball (e p) R
  rw [e.right_inv hwt]
  exact hw

lemma perronChartDisk_subset_ball {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {p : X} {R : ℝ} {q : X} (hq : q ∈ perronChartDisk p R) :
    extChartAt 𝓘(ℂ) p q ∈ Metric.ball (extChartAt 𝓘(ℂ) p p) R :=
  hq.2

/-! ## Chart-compatible subharmonicity -/

/-- Strong local subharmonicity: in every canonical chart centered at a point of `U`, the
chart pullback of `u` is planar subharmonic on every chart ball contained in `U`.  This is
the chart-compatible form of `SubharmonicOn`; it implies `SubharmonicOn` on open sets. -/
def SubharmonicOnCharts {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (U : Set X) (u : X → ℝ) : Prop :=
  UpperSemicontinuousOn u U ∧
    ∀ p ∈ U, ∀ R : ℝ, 0 < R →
      Metric.closedBall (extChartAt 𝓘(ℂ) p p) R ⊆ (extChartAt 𝓘(ℂ) p).target →
      perronChartDisk p R ⊆ U →
      SubharmonicOnPlanar (Metric.ball (extChartAt 𝓘(ℂ) p p) R)
        (fun w => u ((extChartAt 𝓘(ℂ) p).symm w))

lemma SubharmonicOnCharts.toSubharmonicOn {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : Set X} {u : X → ℝ} (hU : IsOpen U) (hu : SubharmonicOnCharts U u) :
    SubharmonicOn U u := by
  constructor
  · exact hu.1
  · intro p hp
    obtain ⟨R, hR, hclosed, hsub⟩ := exists_perronRadius_disk_subset p U hU hp
    have hR2 : 0 < R / 2 := half_pos hR
    have hclosed2 : Metric.closedBall (extChartAt 𝓘(ℂ) p p) (R / 2) ⊆
        (extChartAt 𝓘(ℂ) p).target :=
      (Metric.closedBall_subset_closedBall (half_le_self hR.le)).trans hclosed
    have hmap : ∀ w ∈ Metric.closedBall (extChartAt 𝓘(ℂ) p p) (R / 2),
        (extChartAt 𝓘(ℂ) p).symm w ∈ U := by
      intro w hw
      have hwball : w ∈ Metric.ball (extChartAt 𝓘(ℂ) p p) R := by
        rw [Metric.mem_ball]
        have hw' : dist w (extChartAt 𝓘(ℂ) p p) ≤ R / 2 := Metric.mem_closedBall.mp hw
        linarith
      have hmem : (extChartAt 𝓘(ℂ) p).symm w ∈ perronChartDisk p R :=
        extChartAt_symm_mem_perronChartDisk hclosed hwball
      exact hsub hmem
    have hplan : SubharmonicOnPlanar (Metric.ball (extChartAt 𝓘(ℂ) p p) (R / 2))
        (fun w => u ((extChartAt 𝓘(ℂ) p).symm w)) :=
      (hu.2 p hp R hR hclosed hsub).mono (Metric.ball_subset_ball (half_le_self hR.le))
        Metric.isOpen_ball
    exact ⟨R / 2, hR2, hclosed2, hmap, hplan⟩

lemma SubharmonicOnCharts.mono {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U V : Set X} {u : X → ℝ} (hu : SubharmonicOnCharts U u)
    (hVU : V ⊆ U) (hV : IsOpen V) : SubharmonicOnCharts V u := by
  constructor
  · exact hu.1.mono hVU
  · intro p hp R hR hclosed hsub
    exact hu.2 p (hVU hp) R hR hclosed (hsub.trans hVU)

/-! ## Planar auxiliary lemmas -/

/-- If `u ≤ g` on the circle and `g` is upper semicontinuous, then circle integrability of
`u` implies circle integrability of `g`.  Variant of
`circleIntegrable_of_ge_of_upperSemicontinuousOn` with the inequality only on the sphere. -/
private lemma circleIntegrable_of_ge_on_sphere {g u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    {U : Set ℂ} (hR : 0 < R)
    (hg_usc : UpperSemicontinuousOn g U)
    (hsphere : Metric.sphere c R ⊆ U)
    (huge : ∀ z ∈ Metric.sphere c R, u z ≤ g z)
    (hu_int : CircleIntegrable u c R) :
    CircleIntegrable g c R := by
  have hcomp : UpperSemicontinuousOn (g ∘ fun θ : ℝ => circleMap c R θ) Set.univ := by
    apply hg_usc.comp
    · exact (continuous_circleMap c R).continuousOn
    · intro θ _
      exact hsphere (by simpa [abs_of_pos hR] using circleMap_mem_sphere' c R θ)
  have hg_usc_univ : UpperSemicontinuous (g ∘ fun θ : ℝ => circleMap c R θ) :=
    upperSemicontinuousOn_univ_iff.mp hcomp
  have hmeas : Measurable (fun θ : ℝ => g (circleMap c R θ)) := by
    simpa [Function.comp_def] using hg_usc_univ.measurable
  have hae : AEStronglyMeasurable (fun θ : ℝ => g (circleMap c R θ))
      (volume.restrict (uIoc (0 : ℝ) (2 * Real.pi))) :=
    hmeas.aestronglyMeasurable
  have hbdd_img : BddAbove (g '' Metric.sphere c R) :=
    (hg_usc.mono hsphere).bddAbove_of_isCompact (isCompact_sphere c R)
  rcases hbdd_img with ⟨C, hC⟩
  let Cpos : ℝ := max C 0
  have hCpos_nonneg : 0 ≤ Cpos := le_max_right C 0
  have hgy_bound : ∀ z ∈ Metric.sphere c R, g z ≤ Cpos := by
    intro z hz
    exact (hC ⟨z, hz, rfl⟩).trans (le_max_left C 0)
  have hdom_mem : CircleIntegrable (fun z : ℂ => Cpos + |u z|) c R :=
    (circleIntegrable_const Cpos c R).add hu_int.abs
  have hdom : IntervalIntegrable (fun θ : ℝ => Cpos + |u (circleMap c R θ)|)
      volume 0 (2 * Real.pi) := hdom_mem
  have hle : (fun θ : ℝ => ‖g (circleMap c R θ)‖) ≤ᵐ[volume.restrict (uIoc (0 : ℝ) (2 * Real.pi))]
      fun θ : ℝ => Cpos + |u (circleMap c R θ)| := by
    apply Filter.Eventually.of_forall
    intro θ
    have hθsphere : circleMap c R θ ∈ Metric.sphere c R := by
      simpa [abs_of_pos hR] using circleMap_mem_sphere' c R θ
    have hgle : g (circleMap c R θ) ≤ Cpos := hgy_bound _ hθsphere
    have hgu : u (circleMap c R θ) ≤ g (circleMap c R θ) := huge _ hθsphere
    have hneg : -|u (circleMap c R θ)| ≤ g (circleMap c R θ) :=
      le_trans (neg_abs_le (u (circleMap c R θ))) hgu
    change ‖g (circleMap c R θ)‖ ≤ Cpos + |u (circleMap c R θ)|
    have habs : ‖g (circleMap c R θ)‖ = |g (circleMap c R θ)| := Real.norm_eq_abs _
    rw [habs, abs_le]
    constructor <;> nlinarith [abs_nonneg (u (circleMap c R θ)), hCpos_nonneg]
  exact hdom.mono_fun' hae hle

/-- A planar harmonic replacement lemma: if `u` is subharmonic on `U`, `v ≥ u` on `U`,
`v = u` outside an open set `D` (including on its boundary), and `v` is harmonic on `D`,
then `v` is subharmonic on `U`.  No shape assumption on `D` is needed. -/
lemma SubharmonicOnPlanar.of_harmonic_replace {U D : Set ℂ} {u v : ℂ → ℝ}
    (hDopen : IsOpen D) (hDU : D ⊆ U)
    (hu : SubharmonicOnPlanar U u)
    (hv_usc : UpperSemicontinuousOn v U)
    (hle : ∀ z ∈ U, u z ≤ v z)
    (hout : ∀ z ∈ U, z ∉ D → v z = u z)
    (hv_harm : InnerProductSpace.HarmonicOnNhd v D) :
    SubharmonicOnPlanar U v := by
  constructor
  · exact hv_usc
  · intro z hz
    by_cases hzD : z ∈ D
    · obtain ⟨r, hr, hballD⟩ := Metric.isOpen_iff.mp hDopen z hzD
      refine ⟨r / 2, half_pos hr, ?_, ?_⟩
      · intro y hy
        apply hDU
        apply hballD
        rw [Metric.mem_ball]
        have hy' : dist y z ≤ r / 2 := Metric.mem_closedBall.mp hy
        linarith
      · intro ρ hρ hρR
        have hρr : ρ ≤ r := by linarith
        have hcl_ballD : Metric.closedBall z ρ ⊆ D := by
          intro y hy
          apply hballD
          rw [Metric.mem_ball]
          have hy' : dist y z ≤ ρ := Metric.mem_closedBall.mp hy
          linarith
        have hH : InnerProductSpace.HarmonicOnNhd v (Metric.closedBall z |ρ|) := by
          simpa [abs_of_pos hρ] using hv_harm.mono hcl_ballD
        have hcont_sphere : ContinuousOn v (Metric.sphere z ρ) :=
          hv_harm.continuousOn.mono (Metric.sphere_subset_closedBall.trans hcl_ballD)
        have hInt : CircleIntegrable v z ρ := hcont_sphere.circleIntegrable hρ.le
        refine ⟨hInt, ?_⟩
        have hcirc : Real.circleAverage v z ρ = v z := by
          have h := InnerProductSpace.HarmonicOnNhd.circleAverage_eq hH
          simpa using h
        exact le_of_eq hcirc.symm
    · obtain ⟨R, hR, hballU, hucond⟩ := hu.2 z hz
      refine ⟨R, hR, hballU, ?_⟩
      intro ρ hρ hρR
      obtain ⟨hIntU, hineqU⟩ := hucond ρ hρ hρR
      have hsphereU : Metric.sphere z ρ ⊆ U :=
        (Metric.sphere_subset_closedBall).trans
          ((Metric.closedBall_subset_closedBall hρR).trans hballU)
      have hIntV : CircleIntegrable v z ρ :=
        circleIntegrable_of_ge_on_sphere hρ hv_usc hsphereU
          (fun y hy => hle y (hsphereU hy)) hIntU
      refine ⟨hIntV, ?_⟩
      have havg : Real.circleAverage u z ρ ≤ Real.circleAverage v z ρ := by
        apply Real.circleAverage_mono hIntU hIntV
        intro y hy
        exact hle y (hsphereU (by simpa [abs_of_pos hρ] using hy))
      have hzu : v z = u z := hout z hz hzD
      rw [hzu]
      exact le_trans hineqU havg

/-- Monotonicity of the Poisson integral of upper semicontinuous data with respect to
pointwise domination on the boundary sphere. -/
lemma diskPoissonIntegralUSC_mono
    {U : Set ℂ} {u v : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hball : Metric.closedBall c R ⊆ U)
    (hu : SubharmonicOnPlanar U u) (hv : SubharmonicOnPlanar U v)
    (huv : ∀ z ∈ Metric.sphere c R, u z ≤ v z)
    {w : ℂ} (hw : w ∈ Metric.ball c R) :
    diskPoissonIntegralUSC c R u w ≤ diskPoissonIntegralUSC c R v w := by
  let Su : Set ℝ :=
    { y : ℝ | ∃ f : ℂ → ℝ, ContinuousOn f (Metric.closedBall c R) ∧
        (∀ z ∈ Metric.sphere c R, u z ≤ f z) ∧ y = diskPoissonIntegral c R f w }
  let Sv : Set ℝ :=
    { y : ℝ | ∃ f : ℂ → ℝ, ContinuousOn f (Metric.closedBall c R) ∧
        (∀ z ∈ Metric.sphere c R, v z ≤ f z) ∧ y = diskPoissonIntegral c R f w }
  have hv_usc_sphere : UpperSemicontinuousOn v (Metric.sphere c R) :=
    hv.1.mono ((Metric.sphere_subset_closedBall).trans hball)
  have hv_bdd : BddAbove (v '' Metric.sphere c R) :=
    hv_usc_sphere.bddAbove_of_isCompact (isCompact_sphere c R)
  have hSv_ne : Sv.Nonempty := by
    obtain ⟨f, hfc, hfm⟩ := exists_continuousOn_majorant hv_bdd
    exact ⟨diskPoissonIntegral c R f w, f, hfc, hfm, rfl⟩
  have hSu_bdd : BddBelow Su := by
    refine ⟨u w, ?_⟩
    rintro y ⟨f, hfc, hfm, rfl⟩
    exact subharmonic_le_diskPoissonIntegral hR hU hball hu hfc hfm hw
  unfold diskPoissonIntegralUSC
  apply le_csInf hSv_ne
  rintro y ⟨f, hfc, hfm, rfl⟩
  have hfm_u : ∀ z ∈ Metric.sphere c R, u z ≤ f z := by
    intro z hz
    exact le_trans (huv z hz) (hfm z hz)
  exact csInf_le hSu_bdd ⟨f, hfc, hfm_u, rfl⟩

/-- Monotonicity of the planar Poisson modification on the open ball. -/
lemma poissonModify_mono_on_ball
    {U : Set ℂ} {u v : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hball : Metric.closedBall c R ⊆ U)
    (hu : SubharmonicOnPlanar U u) (hv : SubharmonicOnPlanar U v)
    (huv : ∀ z, u z ≤ v z) {w : ℂ} (hw : w ∈ Metric.ball c R) :
    poissonModify c R u w ≤ poissonModify c R v w := by
  rw [poissonModify_eq_diskPoissonIntegralUSC_of_mem hw,
    poissonModify_eq_diskPoissonIntegralUSC_of_mem hw]
  apply diskPoissonIntegralUSC_mono hR hU hball hu hv
  · intro z hz
    exact huv z
  · exact hw

/-- Composition of a planar harmonic function with a holomorphic map is harmonic. -/
lemma harmonicOnNhd_comp_differentiableOn
    {W V : Set ℂ} (hW : IsOpen W) (hV : IsOpen V)
    {h : ℂ → ℝ} (hh : InnerProductSpace.HarmonicOnNhd h V)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f W) (hmap : MapsTo f W V) :
    InnerProductSpace.HarmonicOnNhd (fun z => h (f z)) W := by
  intro z hz
  have hzV : f z ∈ V := hmap hz
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hV (f z) hzV
  have hhball : InnerProductSpace.HarmonicOnNhd h (Metric.ball (f z) r) :=
    hh.mono hrsub
  obtain ⟨F, hFanal, hFre⟩ :=
    InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hhball
  have hf_at : DifferentiableAt ℂ f z := hf.differentiableAt (hW.mem_nhds hz)
  have hev_ball : ∀ᶠ z' in nhds z, f z' ∈ Metric.ball (f z) r :=
    hf_at.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (f z) hrpos)
  let S : Set ℂ := W ∩ f ⁻¹' Metric.ball (f z) r
  have hSopen : IsOpen S :=
    hf.continuousOn.isOpen_inter_preimage hW Metric.isOpen_ball
  have hzS : z ∈ S := by
    refine ⟨hz, ?_⟩
    rw [Set.mem_preimage]
    exact Metric.mem_ball_self hrpos
  have hFdiffOn : DifferentiableOn ℂ F (Metric.ball (f z) r) :=
    fun w hw => (hFanal w hw).differentiableAt.differentiableWithinAt
  have hCompDiffOn : DifferentiableOn ℂ (fun z' => F (f z')) S :=
    hFdiffOn.comp (hf.mono Set.inter_subset_left) (fun z' hz' => hz'.2)
  have hFcomp_analytic : AnalyticAt ℂ (fun z' => F (f z')) z :=
    hCompDiffOn.analyticAt (hSopen.mem_nhds hzS)
  have hRe_harm : InnerProductSpace.HarmonicAt (fun z' => (F (f z')).re) z :=
    hFcomp_analytic.harmonicAt.comp_CLM Complex.reCLM
  have heq : (fun z' => h (f z')) =ᶠ[nhds z] (fun z' => (F (f z')).re) := by
    filter_upwards [hev_ball] with z' hz'
    exact (hFre hz').symm
  exact (InnerProductSpace.harmonicAt_congr_nhds heq).mpr hRe_harm

/-- Differentiability of a chart transition in the direction from the `q`-chart to the
`p`-chart. -/
lemma differentiableAt_extChartAt_comp_symm {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (p q : X) {z : ℂ}
    (hz : z ∈ (extChartAt 𝓘(ℂ) q).target)
    (hsrc : (extChartAt 𝓘(ℂ) q).symm z ∈ (extChartAt 𝓘(ℂ) p).source) :
    DifferentiableAt ℂ
      (fun w => extChartAt 𝓘(ℂ) p ((extChartAt 𝓘(ℂ) q).symm w)) z := by
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (extChartAt 𝓘(ℂ) p)
      ((extChartAt 𝓘(ℂ) q).symm z) := by
    apply mdifferentiableAt_extChartAt
    simpa [extChartAt_source] using hsrc
  have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (extChartAt 𝓘(ℂ) q).symm z :=
    ((mdifferentiableOn_extChartAt_symm (I := 𝓘(ℂ)) (x := q)) z hz).mdifferentiableAt
      ((isOpen_extChartAt_target (I := 𝓘(ℂ)) q).mem_nhds hz)
  have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      ((extChartAt 𝓘(ℂ) p) ∘ (extChartAt 𝓘(ℂ) q).symm) z := by
    refine MDifferentiableAt.comp (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)) (I'' := 𝓘(ℂ))
      (M := ℂ) (M' := X) (M'' := ℂ)
      (f := (extChartAt 𝓘(ℂ) q).symm) (g := extChartAt 𝓘(ℂ) p) (x := z) ?_ ?_
    · exact h1
    · exact h2
  exact mdifferentiableAt_iff_differentiableAt.mp hcomp

/-! ## Surface Poisson modification -/

/-- The Poisson modification of `u` on the canonical coordinate disk `perronChartDisk p₀ R`:
inside the disk it is replaced by the planar Poisson extension in the `p₀` chart, and it
is left unchanged outside. -/
noncomputable def poissonModifySurface {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (p₀ : X) (R : ℝ) (hR : 0 < R)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) R ⊆ (extChartAt 𝓘(ℂ) p₀).target)
    (u : X → ℝ) : X → ℝ := by
  classical
  exact fun p =>
    if p ∈ perronChartDisk p₀ R then
      poissonModify (extChartAt 𝓘(ℂ) p₀ p₀) R
        (fun w => u ((extChartAt 𝓘(ℂ) p₀).symm w))
        ((extChartAt 𝓘(ℂ) p₀) p)
    else u p

lemma poissonModifySurface_of_mem {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {p₀ : X} {R : ℝ} {hR : 0 < R}
    {hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) R ⊆ (extChartAt 𝓘(ℂ) p₀).target}
    {u : X → ℝ} {p : X} (hp : p ∈ perronChartDisk p₀ R) :
    poissonModifySurface p₀ R hR hclosed u p =
      poissonModify (extChartAt 𝓘(ℂ) p₀ p₀) R
        (fun w => u ((extChartAt 𝓘(ℂ) p₀).symm w))
        ((extChartAt 𝓘(ℂ) p₀) p) := by
  classical
  simp [poissonModifySurface, hp]

lemma poissonModifySurface_of_not_mem {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {p₀ : X} {R : ℝ} {hR : 0 < R}
    {hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) R ⊆ (extChartAt 𝓘(ℂ) p₀).target}
    {u : X → ℝ} {p : X} (hp : p ∉ perronChartDisk p₀ R) :
    poissonModifySurface p₀ R hR hclosed u p = u p := by
  classical
  simp [poissonModifySurface, hp]

lemma poissonModifySurface_eq_self_on_sphere {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {p₀ : X} {R : ℝ} {hR : 0 < R}
    {hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) R ⊆ (extChartAt 𝓘(ℂ) p₀).target}
    {u : X → ℝ} {p : X} (hp_src : p ∈ (extChartAt 𝓘(ℂ) p₀).source)
    (hp_sph : extChartAt 𝓘(ℂ) p₀ p ∈ Metric.sphere (extChartAt 𝓘(ℂ) p₀ p₀) R) :
    poissonModifySurface p₀ R hR hclosed u p = u p := by
  apply poissonModifySurface_of_not_mem
  intro hp
  have hball : extChartAt 𝓘(ℂ) p₀ p ∈ Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) R := hp.2
  have hball' : dist (extChartAt 𝓘(ℂ) p₀ p) (extChartAt 𝓘(ℂ) p₀ p₀) < R :=
    Metric.mem_ball.mp hball
  have hsph' : dist (extChartAt 𝓘(ℂ) p₀ p) (extChartAt 𝓘(ℂ) p₀ p₀) = R :=
    Metric.mem_sphere.mp hp_sph
  linarith

/-- Domination: the surface Poisson modification dominates `u` on its domain. -/
lemma le_poissonModifySurface {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : Set X} (hU : IsOpen U) {u : X → ℝ} (hu : SubharmonicOnCharts U u)
    (p₀ : X) (R R' : ℝ) (hR : 0 < R) (hRR' : R < R')
    (hclosed' : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) R' ⊆ (extChartAt 𝓘(ℂ) p₀).target)
    (hsub : perronChartDisk p₀ R' ⊆ U) :
    ∀ p ∈ U, u p ≤
      poissonModifySurface p₀ R hR
        ((fun w hw => hclosed' (Metric.closedBall_subset_closedBall hRR'.le hw))) u p := by
  classical
  set e := extChartAt 𝓘(ℂ) p₀ with he
  set c := e p₀ with hc
  have hR' : 0 < R' := lt_trans hR hRR'
  have hp₀mem : p₀ ∈ U := hsub (center_mem_perronChartDisk hR')
  have hplan : SubharmonicOnPlanar (Metric.ball c R') (fun w => u (e.symm w)) :=
    hu.2 p₀ hp₀mem R' hR' hclosed' hsub
  have hball_closed : Metric.closedBall c R ⊆ Metric.ball c R' :=
    Metric.closedBall_subset_ball hRR'
  intro p hp
  by_cases hpc : p ∈ perronChartDisk p₀ R
  · have hpsrc : p ∈ e.source := hpc.1
    have hle := le_poissonModify (c := c) (R := R) (U := Metric.ball c R')
      (u := fun w => u (e.symm w)) hR Metric.isOpen_ball hball_closed hplan (e p)
    have heq := poissonModifySurface_of_mem (p₀ := p₀) (R := R) (hR := hR)
      (hclosed := (fun w hw => hclosed' (Metric.closedBall_subset_closedBall hRR'.le hw))) (u := u) hpc
    rw [heq]
    have hleft : u (e.symm (e p)) = u p := by rw [e.left_inv hpsrc]
    rw [← hleft]
    exact hle
  · rw [poissonModifySurface_of_not_mem (p₀ := p₀) (R := R) (hR := hR)
      (hclosed := (fun w hw => hclosed' (Metric.closedBall_subset_closedBall hRR'.le hw))) (u := u) hpc]

/-- Harmonicity of the surface Poisson modification in the `p₀` chart. -/
lemma poissonModifySurface_harmonicOnNhd_ball {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {U : Set X} {u : X → ℝ} (hu : SubharmonicOnCharts U u)
    (p₀ : X) (R R' : ℝ) (hR : 0 < R) (hRR' : R < R')
    (hclosed' : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) R' ⊆ (extChartAt 𝓘(ℂ) p₀).target)
    (hsub : perronChartDisk p₀ R' ⊆ U) :
    InnerProductSpace.HarmonicOnNhd
      (fun q => poissonModifySurface p₀ R hR
        ((fun w hw => hclosed' (Metric.closedBall_subset_closedBall hRR'.le hw))) u
        ((extChartAt 𝓘(ℂ) p₀).symm q))
      (Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) R) := by
  classical
  set e := extChartAt 𝓘(ℂ) p₀ with he
  set c := e p₀ with hc
  have hclosedR : Metric.closedBall c R ⊆ e.target :=
    (fun w hw => hclosed' (Metric.closedBall_subset_closedBall hRR'.le hw))
  have hR' : 0 < R' := lt_trans hR hRR'
  have hp₀mem : p₀ ∈ U := hsub (center_mem_perronChartDisk hR')
  have hplan : SubharmonicOnPlanar (Metric.ball c R') (fun w => u (e.symm w)) :=
    hu.2 p₀ hp₀mem R' hR' hclosed' hsub
  have hball_closed : Metric.closedBall c R ⊆ Metric.ball c R' :=
    Metric.closedBall_subset_ball hRR'
  have hP_harm : InnerProductSpace.HarmonicOnNhd
      (poissonModify c R (fun w => u (e.symm w))) (Metric.ball c R) :=
    poissonModify_harmonicOnNhd_ball hR Metric.isOpen_ball hball_closed hplan
  have hEq : ∀ w ∈ Metric.ball c R,
      poissonModifySurface p₀ R hR hclosedR u (e.symm w) =
        poissonModify c R (fun z => u (e.symm z)) w := by
    intro w hw
    have hwcl : w ∈ Metric.closedBall c R := Metric.ball_subset_closedBall hw
    have hwt : w ∈ e.target := hclosedR hwcl
    have hchart : e.symm w ∈ perronChartDisk p₀ R := extChartAt_symm_mem_perronChartDisk hclosedR hw
    rw [poissonModifySurface_of_mem (p₀ := p₀) (R := R) (hR := hR)
      (hclosed := hclosedR) (u := u) hchart, e.right_inv hwt]
  intro w hw
  have hEquiv : (fun q => poissonModifySurface p₀ R hR hclosedR u (e.symm q)) =ᶠ[nhds w]
      poissonModify c R (fun z => u (e.symm z)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with y hy
    exact hEq y hy
  exact (InnerProductSpace.harmonicAt_congr_nhds hEquiv).mpr (hP_harm w hw)

/-- Upper semicontinuity of the surface Poisson modification. -/
lemma poissonModifySurface_upperSemicontinuousOn {X : Type*} [TopologicalSpace X]
    [T2Space X] [ChartedSpace ℂ X] {U : Set X} (hU : IsOpen U) {u : X → ℝ}
    (hu : SubharmonicOnCharts U u) (p₀ : X) (R R' : ℝ) (hR : 0 < R) (hRR' : R < R')
    (hclosed' : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) R' ⊆ (extChartAt 𝓘(ℂ) p₀).target)
    (hsub : perronChartDisk p₀ R' ⊆ U) :
    UpperSemicontinuousOn
      (poissonModifySurface p₀ R hR
        ((fun w hw => hclosed' (Metric.closedBall_subset_closedBall hRR'.le hw))) u) U := by
  classical
  set e := extChartAt 𝓘(ℂ) p₀ with he
  set c := e p₀ with hc
  have hclosedR : Metric.closedBall c R ⊆ e.target :=
    (fun w hw => hclosed' (Metric.closedBall_subset_closedBall hRR'.le hw))
  have hR' : 0 < R' := lt_trans hR hRR'
  have hp₀mem : p₀ ∈ U := hsub (center_mem_perronChartDisk hR')
  have hplan : SubharmonicOnPlanar (Metric.ball c R') (fun w => u (e.symm w)) :=
    hu.2 p₀ hp₀mem R' hR' hclosed' hsub
  have hball_closed : Metric.closedBall c R ⊆ Metric.ball c R' :=
    Metric.closedBall_subset_ball hRR'
  let P : ℂ → ℝ := poissonModify c R (fun w => u (e.symm w))
  have hP_sub : SubharmonicOnPlanar (Metric.ball c R') P :=
    poissonModify_subharmonicOnPlanar hR Metric.isOpen_ball hball_closed hplan
  have hP_usc : UpperSemicontinuousOn P (Metric.ball c R') := hP_sub.1
  -- `v` agrees with `P ∘ e` on `perronChartDisk p₀ R'`
  have hfun : ∀ w ∈ Metric.ball c R',
      poissonModifySurface p₀ R hR hclosedR u (e.symm w) = P w := by
    intro w hw
    have hwcl : w ∈ Metric.closedBall c R' := Metric.ball_subset_closedBall hw
    have hwt : w ∈ e.target := hclosed' hwcl
    by_cases hwR : w ∈ Metric.ball c R
    · have hchart : e.symm w ∈ perronChartDisk p₀ R :=
        extChartAt_symm_mem_perronChartDisk hclosedR hwR
      rw [poissonModifySurface_of_mem (p₀ := p₀) (R := R) (hR := hR)
        (hclosed := hclosedR) (u := u) hchart, e.right_inv hwt]
    · have hchartnot : e.symm w ∉ perronChartDisk p₀ R := by
        intro hchart
        have hwb : e (e.symm w) ∈ Metric.ball c R := hchart.2
        rw [e.right_inv hwt] at hwb
        exact hwR hwb
      rw [poissonModifySurface_of_not_mem (p₀ := p₀) (R := R) (hR := hR)
        (hclosed := hclosedR) (u := u) hchartnot]
      dsimp [P]
      rw [poissonModify_eq_self_of_not_mem_ball (c := c) (R := R) hwR]
  -- upper semicontinuity on `perronChartDisk p₀ R'`
  let v : X → ℝ := poissonModifySurface p₀ R hR hclosedR u
  have hEqA : ∀ y ∈ perronChartDisk p₀ R', v y = (P ∘ e) y := by
    intro y hy
    have hyw : e y ∈ Metric.ball c R' := hy.2
    have h := hfun (e y) hyw
    have hysrc : y ∈ e.source := hy.1
    simpa [v, Function.comp_def, e.left_inv hysrc] using h
  have hvA : UpperSemicontinuousOn v (perronChartDisk p₀ R') := by
    have hPcomp : UpperSemicontinuousOn (P ∘ e) (perronChartDisk p₀ R') := by
      apply hP_usc.comp
      · exact (continuousOn_extChartAt (I := 𝓘(ℂ)) p₀).mono (perronChartDisk_subset_source p₀ R')
      · intro x hx
        exact hx.2
    intro x hx
    change ∀ b : ℝ, v x < b → ∀ᶠ y in nhdsWithin x (perronChartDisk p₀ R'), v y < b
    intro b hb
    have hbP : (P ∘ e) x < b := by
      rw [← hEqA x hx]
      exact hb
    have hEv := (upperSemicontinuousWithinAt_iff.mp (hPcomp x hx)) b hbP
    filter_upwards [hEv, self_mem_nhdsWithin] with y hy hyA
    rw [hEqA y hyA]
    exact hy
  -- compact closed disk image and the open complement where `v = u`
  let K : Set X := e.symm '' Metric.closedBall c R
  have hKcompact : IsCompact K := by
    have hcont : ContinuousOn (fun w => e.symm w) (Metric.closedBall c R) :=
      (continuousOn_extChartAt_symm p₀).mono hclosedR
    exact (isCompact_closedBall c R).image_of_continuousOn hcont
  have hKclosed : IsClosed K := hKcompact.isClosed
  have hKsubA : K ⊆ perronChartDisk p₀ R' := by
    rintro x ⟨w, hw, rfl⟩
    refine ⟨e.map_target (hclosedR hw), ?_⟩
    rw [Set.mem_preimage]
    change e (e.symm w) ∈ Metric.ball c R'
    rw [e.right_inv (hclosedR hw)]
    exact Metric.closedBall_subset_ball hRR' hw
  let B : Set X := U \ K
  have hBopen : IsOpen B := hU.sdiff hKclosed
  have hEqB : ∀ x ∈ B, v x = u x := by
    intro x hx
    apply poissonModifySurface_of_not_mem (p₀ := p₀) (R := R) (hR := hR)
      (hclosed := hclosedR) (u := u)
    intro hchart
    apply hx.2
    exact ⟨e x, Metric.ball_subset_closedBall hchart.2, e.left_inv hchart.1⟩
  have hvB : UpperSemicontinuousOn v B := by
    have huB : UpperSemicontinuousOn u B := hu.1.mono (fun x hx => hx.1)
    intro x hx
    change ∀ b : ℝ, v x < b → ∀ᶠ y in nhdsWithin x B, v y < b
    intro b hb
    have hb' : u x < b := by
      rw [← hEqB x hx]
      exact hb
    have hEv := (upperSemicontinuousWithinAt_iff.mp (huB x hx)) b hb'
    filter_upwards [hEv, self_mem_nhdsWithin] with y hy hyB
    rw [hEqB y hyB]
    exact hy
  -- glue over `U = perronChartDisk p₀ R' ∪ B`
  intro x hxU
  change ∀ b : ℝ, v x < b → ∀ᶠ y in nhdsWithin x U, v y < b
  intro b hb
  by_cases hxA : x ∈ perronChartDisk p₀ R'
  · have hev := (upperSemicontinuousWithinAt_iff.mp (hvA x hxA)) b hb
    have hev_nhds : ∀ᶠ y in 𝓝 x, v y < b := by
      rwa [nhdsWithin_eq_nhds.mpr ((isOpen_perronChartDisk p₀ R').mem_nhds hxA)] at hev
    exact Eventually.filter_mono nhdsWithin_le_nhds hev_nhds
  · have hxB : x ∈ B := by
      refine ⟨hxU, ?_⟩
      intro hxK
      exact hxA (hKsubA hxK)
    have hev := (upperSemicontinuousWithinAt_iff.mp (hvB x hxB)) b hb
    have hev_nhds : ∀ᶠ y in 𝓝 x, v y < b := by
      rwa [nhdsWithin_eq_nhds.mpr (hBopen.mem_nhds hxB)] at hev
    exact Eventually.filter_mono nhdsWithin_le_nhds hev_nhds

/-- The surface Poisson modification preserves chart-compatible subharmonicity. -/
theorem poissonModifySurface_subharmonicOnCharts {X : Type*} [TopologicalSpace X]
    [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {U : Set X} (hU : IsOpen U) {u : X → ℝ} (hu : SubharmonicOnCharts U u)
    (p₀ : X) (R R' : ℝ) (hR : 0 < R) (hRR' : R < R')
    (hclosed' : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) R' ⊆ (extChartAt 𝓘(ℂ) p₀).target)
    (hsub : perronChartDisk p₀ R' ⊆ U) :
    SubharmonicOnCharts U
      (poissonModifySurface p₀ R hR
        ((fun w hw => hclosed' (Metric.closedBall_subset_closedBall hRR'.le hw))) u) := by
  classical
  set e0 := extChartAt 𝓘(ℂ) p₀ with he0
  set c0 := e0 p₀ with hc0
  have hclosedR : Metric.closedBall c0 R ⊆ e0.target :=
    (fun w hw => hclosed' (Metric.closedBall_subset_closedBall hRR'.le hw))
  let v : X → ℝ := poissonModifySurface p₀ R hR hclosedR u
  have hv_usc : UpperSemicontinuousOn v U :=
    poissonModifySurface_upperSemicontinuousOn hU hu p₀ R R' hR hRR' hclosed' hsub
  constructor
  · exact hv_usc
  · intro p hp ρ hρ hclosedp hsubp
    set ep := extChartAt 𝓘(ℂ) p with hep
    set cp := ep p with hcp
    let u_p : ℂ → ℝ := fun w => u (ep.symm w)
    let v_p : ℂ → ℝ := fun w => v (ep.symm w)
    have hR' : 0 < R' := lt_trans hR hRR'
    have hp₀mem : p₀ ∈ U := hsub (center_mem_perronChartDisk hR')
    have hplan_p0 : SubharmonicOnPlanar (Metric.ball c0 R') (fun w => u (e0.symm w)) :=
      hu.2 p₀ hp₀mem R' hR' hclosed' hsub
    have hball_closed0 : Metric.closedBall c0 R ⊆ Metric.ball c0 R' :=
      Metric.closedBall_subset_ball hRR'
    let P : ℂ → ℝ := poissonModify c0 R (fun w => u (e0.symm w))
    have hP_harm : InnerProductSpace.HarmonicOnNhd P (Metric.ball c0 R) :=
      poissonModify_harmonicOnNhd_ball hR Metric.isOpen_ball hball_closed0 hplan_p0
    -- the planar pullback `u_p` is subharmonic on `ball cp ρ`
    have hu_p : SubharmonicOnPlanar (Metric.ball cp ρ) u_p :=
      hu.2 p hp ρ hρ hclosedp hsubp
    -- the planar pullback `v_p` is upper semicontinuous on `ball cp ρ`
    have hv_p_usc : UpperSemicontinuousOn v_p (Metric.ball cp ρ) := by
      have hcont : ContinuousOn (fun w => ep.symm w) (Metric.ball cp ρ) :=
        (continuousOn_extChartAt_symm p).mono
          ((Metric.ball_subset_closedBall).trans hclosedp)
      have hmaps : MapsTo (fun w => ep.symm w) (Metric.ball cp ρ) U := by
        intro w hw
        have hchart : ep.symm w ∈ perronChartDisk p ρ :=
          extChartAt_symm_mem_perronChartDisk hclosedp hw
        exact hsubp hchart
      exact hv_usc.comp hcont hmaps
    -- domination
    have hle_p : ∀ w ∈ Metric.ball cp ρ, u_p w ≤ v_p w := by
      intro w hw
      have hchart : ep.symm w ∈ perronChartDisk p ρ :=
        extChartAt_symm_mem_perronChartDisk hclosedp hw
      exact le_poissonModifySurface hU hu p₀ R R' hR hRR' hclosed' hsub
        (ep.symm w) (hsubp hchart)
    -- agreement outside the modification region
    have hout_p : ∀ w ∈ Metric.ball cp ρ, w ∉
        Metric.ball cp ρ ∩ (ep.target ∩ ep.symm ⁻¹' perronChartDisk p₀ R) →
        v_p w = u_p w := by
      intro w hw hnotD
      have hqnot : ep.symm w ∉ perronChartDisk p₀ R := by
        intro hqmem
        have hwtarget : w ∈ ep.target :=
          (Metric.ball_subset_closedBall.trans hclosedp) hw
        exact hnotD ⟨hw, hwtarget, hqmem⟩
      exact poissonModifySurface_of_not_mem (p₀ := p₀) (R := R) (hR := hR)
        (hclosed := hclosedR) (u := u) hqnot
    -- harmonicity of `v_p` on the modification region
    let D : Set ℂ := Metric.ball cp ρ ∩ (ep.target ∩ ep.symm ⁻¹' perronChartDisk p₀ R)
    have hDopen : IsOpen D := by
      have hpre : IsOpen (ep.target ∩ ep.symm ⁻¹' perronChartDisk p₀ R) :=
        (continuousOn_extChartAt_symm p).isOpen_inter_preimage
          (isOpen_extChartAt_target (I := 𝓘(ℂ)) p) (isOpen_perronChartDisk p₀ R)
      exact Metric.isOpen_ball.inter hpre
    have hv_harm_p : InnerProductSpace.HarmonicOnNhd v_p D := by
      let ψ : ℂ → ℂ := fun w => e0 (ep.symm w)
      have hψ_diff : DifferentiableOn ℂ ψ D := by
        intro w hw
        have hwt : w ∈ ep.target := hw.2.1
        have hsrc : ep.symm w ∈ e0.source := hw.2.2.1
        exact (differentiableAt_extChartAt_comp_symm p₀ p hwt hsrc).differentiableWithinAt
      have hψ_maps : MapsTo ψ D (Metric.ball c0 R) := by
        intro w hw
        have hqmem : ep.symm w ∈ perronChartDisk p₀ R := hw.2.2
        exact hqmem.2
      have hPψ_harm : InnerProductSpace.HarmonicOnNhd (fun w => P (ψ w)) D :=
        harmonicOnNhd_comp_differentiableOn hDopen Metric.isOpen_ball hP_harm hψ_diff hψ_maps
      have hEqD : ∀ w ∈ D, v_p w = P (ψ w) := by
        intro w hw
        have hqmem : ep.symm w ∈ perronChartDisk p₀ R := hw.2.2
        have heq := poissonModifySurface_of_mem (p₀ := p₀) (R := R) (hR := hR)
          (hclosed := hclosedR) (u := u) hqmem
        have hψ : ψ w = e0 (ep.symm w) := rfl
        rw [hψ]
        exact heq
      intro w hw
      have heq : v_p =ᶠ[nhds w] (fun z => P (ψ z)) := by
        filter_upwards [hDopen.mem_nhds hw] with z hz
        exact hEqD z hz
      exact (InnerProductSpace.harmonicAt_congr_nhds heq).mpr (hPψ_harm w hw)
    exact SubharmonicOnPlanar.of_harmonic_replace hDopen (fun w hw => hw.1)
      hu_p hv_p_usc hle_p hout_p hv_harm_p

/-! ## Perron families and the Perron supremum -/

/-- The Perron supremum of a family `ℱ` at a point `p`. -/
noncomputable def perronFunction {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (ℱ : Set (X → ℝ)) (p : X) : ℝ :=
  sSup ((fun u : X → ℝ => u p) '' ℱ)

/-- A Perron family of subharmonic functions on `U`: nonempty, locally bounded above, closed
under finite maxima and Poisson modifications.  Besides the usual `SubharmonicOn` field we
keep the chart-compatible form `SubharmonicOnCharts`, which is what makes the Poisson
modification closure available without a separate chart-change theorem for subharmonicity. -/
structure PerronFamily {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (U : Set X) (ℱ : Set (X → ℝ)) where
  nonempty : ℱ.Nonempty
  subharmonic : ∀ u ∈ ℱ, SubharmonicOn U u
  chart_subharmonic : ∀ u ∈ ℱ, SubharmonicOnCharts U u
  bddAbove_local : ∀ p ∈ U, ∃ V ∈ 𝓝 p, ∃ M : ℝ, ∀ u ∈ ℱ, ∀ q ∈ V, u q ≤ M
  max_mem : ∀ u ∈ ℱ, ∀ v ∈ ℱ, (fun p => Max.max (u p) (v p)) ∈ ℱ
  poissonModify_mem : ∀ u ∈ ℱ, ∀ (p₀ : X) (R R' : ℝ) (hR : 0 < R) (hRR' : R < R')
    (hclosed' : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) R' ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hsub : perronChartDisk p₀ R' ⊆ U),
    poissonModifySurface p₀ R hR
      (fun w hw => hclosed' (Metric.closedBall_subset_closedBall hRR'.le hw)) u ∈ ℱ

lemma PerronFamily.bddAbove_perronFunction {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {U : Set X} {ℱ : Set (X → ℝ)} (hℱ : PerronFamily U ℱ)
    {p : X} (hp : p ∈ U) :
    BddAbove ((fun u : X → ℝ => u p) '' ℱ) := by
  obtain ⟨V, hV, M, hM⟩ := hℱ.bddAbove_local p hp
  refine ⟨M, ?_⟩
  rintro y ⟨u, hu, rfl⟩
  exact hM u hu p (mem_of_mem_nhds hV)

lemma PerronFamily.le_perronFunction {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {U : Set X} {ℱ : Set (X → ℝ)} (hℱ : PerronFamily U ℱ)
    {p : X} (hp : p ∈ U) {u : X → ℝ} (hu : u ∈ ℱ) :
    u p ≤ perronFunction ℱ p := by
  unfold perronFunction
  exact le_csSup (hℱ.bddAbove_perronFunction hp) ⟨u, hu, rfl⟩

/-- A sequence in a Perron family converging to the Perron supremum at a point. -/
lemma PerronFamily.exists_maximizing_sequence {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {U : Set X} {ℱ : Set (X → ℝ)} (hℱ : PerronFamily U ℱ)
    {p : X} (hp : p ∈ U) :
    ∃ a : ℕ → (X → ℝ), (∀ n, a n ∈ ℱ) ∧
      Tendsto (fun n => a n p) atTop (nhds (perronFunction ℱ p)) := by
  let S : Set ℝ := (fun u : X → ℝ => u p) '' ℱ
  have hSne : S.Nonempty := by
    obtain ⟨u, hu⟩ := hℱ.nonempty
    exact ⟨u p, u, hu, rfl⟩
  have hSbdd : BddAbove S := hℱ.bddAbove_perronFunction hp
  obtain ⟨y, -, hy_tend, hy_mem⟩ := exists_seq_tendsto_sSup (S := S) hSne hSbdd
  have hex : ∀ n, ∃ a : X → ℝ, a ∈ ℱ ∧ a p = y n := by
    intro n
    obtain ⟨a, ha, hay⟩ := hy_mem n
    exact ⟨a, ha, hay⟩
  choose a ha_mem ha_eq using hex
  refine ⟨a, ha_mem, ?_⟩
  have hfun : (fun n => a n p) = y := funext ha_eq
  rw [hfun]
  exact hy_tend

/-- Given an increasing sequence in the Perron family, the sequence of Poisson modifications
on a coordinate disk converges locally uniformly to a harmonic function on that disk, which
stays below the Perron supremum. -/
lemma PerronFamily.exists_harmonic_limit {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {U : Set X} {ℱ : Set (X → ℝ)} (hℱ : PerronFamily U ℱ)
    {p₀ : X} (hp₀ : p₀ ∈ U) {R R' : ℝ} (hR : 0 < R) (hRR' : R < R')
    (hclosed' : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) R' ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hsub : perronChartDisk p₀ R' ⊆ U)
    {w : ℕ → X → ℝ} (hw_mem : ∀ n, w n ∈ ℱ)
    (hw_mono : ∀ n m, n ≤ m → ∀ x, w n x ≤ w m x) :
    ∃ H : ℂ → ℝ,
      InnerProductSpace.HarmonicOnNhd H (Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) R) ∧
      (∀ q ∈ Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) R,
        H q ≤ perronFunction ℱ ((extChartAt 𝓘(ℂ) p₀).symm q)) ∧
      (∀ q ∈ Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) R,
        Tendsto (fun n => poissonModifySurface p₀ R hR
          (fun z hz => hclosed' (Metric.closedBall_subset_closedBall hRR'.le hz)) (w n)
          ((extChartAt 𝓘(ℂ) p₀).symm q)) atTop (nhds (H q))) := by
  classical
  set e := extChartAt 𝓘(ℂ) p₀ with he
  set c := e p₀ with hc
  have hclosedR : Metric.closedBall c R ⊆ e.target :=
    fun z hz => hclosed' (Metric.closedBall_subset_closedBall hRR'.le hz)
  have hR' : 0 < R' := lt_trans hR hRR'
  have hp₀mem : p₀ ∈ U := hsub (center_mem_perronChartDisk hR')
  have hball_closed : Metric.closedBall c R ⊆ Metric.ball c R' :=
    Metric.closedBall_subset_ball hRR'
  let v : ℕ → X → ℝ := fun n =>
    poissonModifySurface p₀ R hR hclosedR (w n)
  have hv_mem : ∀ n, v n ∈ ℱ := by
    intro n
    exact hℱ.poissonModify_mem (w n) (hw_mem n) p₀ R R' hR hRR' hclosed' hsub
  let V : ℕ → ℂ → ℝ := fun n q => v n (e.symm q)
  have hplan : ∀ n, SubharmonicOnPlanar (Metric.ball c R')
      (fun z => w n (e.symm z)) := by
    intro n
    exact (hℱ.chart_subharmonic (w n) (hw_mem n)).2 p₀ hp₀mem R' hR' hclosed' hsub
  have hV_harm : ∀ n, InnerProductSpace.HarmonicOnNhd (V n) (Metric.ball c R) := by
    intro n
    exact poissonModifySurface_harmonicOnNhd_ball (hu := hℱ.chart_subharmonic (w n) (hw_mem n))
      p₀ R R' hR hRR' hclosed' hsub
  have hV_mono : ∀ {n m : ℕ}, n ≤ m → ∀ q ∈ Metric.ball c R, V n q ≤ V m q := by
    intro n m hnm q hq
    have hqcl : q ∈ Metric.closedBall c R := Metric.ball_subset_closedBall hq
    have hqt : q ∈ e.target := hclosedR hqcl
    have hchart : e.symm q ∈ perronChartDisk p₀ R := extChartAt_symm_mem_perronChartDisk hclosedR hq
    have hn : V n q = poissonModify c R (fun z => w n (e.symm z)) q := by
      dsimp [V, v]
      rw [poissonModifySurface_of_mem (p₀ := p₀) (R := R) (hR := hR)
        (hclosed := hclosedR) (u := w n) hchart, e.right_inv hqt]
    have hm : V m q = poissonModify c R (fun z => w m (e.symm z)) q := by
      dsimp [V, v]
      rw [poissonModifySurface_of_mem (p₀ := p₀) (R := R) (hR := hR)
        (hclosed := hclosedR) (u := w m) hchart, e.right_inv hqt]
    rw [hn, hm]
    exact poissonModify_mono_on_ball hR Metric.isOpen_ball hball_closed
      (hplan n) (hplan m) (fun z => hw_mono n m hnm (e.symm z)) hq
  have hV_bdd : ∀ q ∈ Metric.ball c R, BddAbove (Set.range (fun n => V n q)) := by
    intro q hq
    have hqU : e.symm q ∈ U := by
      have hchartR' : e.symm q ∈ perronChartDisk p₀ R' :=
        extChartAt_symm_mem_perronChartDisk hclosed'
          (Metric.ball_subset_ball hRR'.le hq)
      exact hsub hchartR'
    obtain ⟨Vnhd, hVnhd, M, hM⟩ := hℱ.bddAbove_local (e.symm q) hqU
    refine ⟨M, ?_⟩
    rintro y ⟨n, rfl⟩
    exact hM (v n) (hv_mem n) (e.symm q) (mem_of_mem_nhds hVnhd)
  let H : ℂ → ℝ := fun q => ⨆ n, V n q
  have hH_tend : ∀ q ∈ Metric.ball c R,
      Tendsto (fun n => V n q) atTop (nhds (H q)) := by
    intro q hq
    exact tendsto_atTop_ciSup (fun n m hnm => hV_mono hnm q hq) (hV_bdd q hq)
  have hloc : TendstoLocallyUniformlyOn V H atTop (Metric.ball c R) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball]
    intro K hKsub hKcompact
    apply UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto
    · rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      by_cases hKne : K.Nonempty
      · obtain ⟨xmax, hxmaxK, hxmax⟩ := hKcompact.exists_isMaxOn hKne
          (continuous_id.dist continuous_const).continuousOn
        let ρ : ℝ := dist xmax c
        have hρR : ρ < R := by
          have hmem := Metric.mem_ball.mp (hKsub hxmaxK)
          simpa [ρ] using hmem
        have hρ_nonneg : 0 ≤ ρ := dist_nonneg
        let R1 : ℝ := (ρ + R) / 2
        have hR1pos : 0 < R1 := by dsimp [R1]; linarith
        have hR1lt : R1 < R := by dsimp [R1]; linarith
        have hρR1 : ρ < R1 := by dsimp [R1]; linarith
        let C : ℝ := (R1 + ρ) / (R1 - ρ)
        have hden : 0 < R1 - ρ := by linarith
        have hCpos : 0 < C := by
          dsimp [C]
          exact div_pos (by linarith) hden
        have hgap_le : ∀ {n m : ℕ}, n ≤ m → ∀ q : ℂ, dist c q ≤ ρ →
            V m q - V n q ≤ C * (V m c - V n c) := by
          intro n m hnm q hqρ
          have hqR1 : q ∈ Metric.ball c R1 := by
            rw [Metric.mem_ball]
            have hqc : dist q c ≤ ρ := by simpa [dist_comm] using hqρ
            dsimp [R1]
            linarith
          have hD_harm : InnerProductSpace.HarmonicOnNhd
              (fun z => V m z - V n z) (Metric.ball c R1) := by
            have h1 : InnerProductSpace.HarmonicOnNhd (V m) (Metric.ball c R1) :=
              (hV_harm m).mono (Metric.ball_subset_ball hR1lt.le)
            have h2 : InnerProductSpace.HarmonicOnNhd (V n) (Metric.ball c R1) :=
              (hV_harm n).mono (Metric.ball_subset_ball hR1lt.le)
            simpa [Pi.sub_def] using h1.sub h2
          have hD_cont : ContinuousOn (fun z => V m z - V n z)
              (Metric.closedBall c R1) := by
            have h1 : ContinuousOn (V m) (Metric.closedBall c R1) :=
              (hV_harm m).continuousOn.mono (Metric.closedBall_subset_ball hR1lt)
            have h2 : ContinuousOn (V n) (Metric.closedBall c R1) :=
              (hV_harm n).continuousOn.mono (Metric.closedBall_subset_ball hR1lt)
            simpa [Pi.sub_def] using h1.sub h2
          have hnonneg : ∀ z ∈ Metric.sphere c R1, 0 ≤ V m z - V n z := by
            intro z hz
            have hzball : z ∈ Metric.ball c R := by
              rw [Metric.mem_ball]
              have hzd : dist z c = R1 := Metric.mem_sphere.mp hz
              linarith
            have hle := hV_mono hnm z hzball
            linarith
          have hh := harnack_inequality (c := c) (w := q) (R := R1)
            hR1pos hqR1 hD_harm hD_cont hnonneg
          have hcoef_le : (R1 + dist c q) / (R1 - dist c q) ≤ C := by
            dsimp [C]
            rw [div_le_div_iff₀ (by linarith [hqρ, hρR1, hR1pos]) hden]
            nlinarith [hqρ, hρ_nonneg, hR1pos]
          have hcoef_nonneg : 0 ≤ (R1 + dist c q) / (R1 - dist c q) := by
            have hdq : 0 ≤ dist c q := dist_nonneg
            exact div_nonneg (by linarith [hqρ, hρR1, hdq])
              (by linarith [hqρ, hρR1])
          have hDc_nonneg : 0 ≤ V m c - V n c := by
            have hle := hV_mono hnm c (Metric.mem_ball_self hR)
            linarith
          have hmul := mul_le_mul_of_nonneg_right hcoef_le hDc_nonneg
          linarith [hh.2]
        have hcenter_cauchy : CauchySeq (fun n : ℕ => V n c) :=
          (hH_tend c (Metric.mem_ball_self hR)).cauchySeq
        obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hcenter_cauchy)
          (ε / (C + 1)) (div_pos hε (by linarith))
        refine ⟨N, ?_⟩
        intro m hm n hn q hqK
        have hqρ : dist c q ≤ ρ := by
          have hqKq : dist q c ≤ ρ := by
            have h := (isMaxOn_iff.mp hxmax) q hqK
            simpa [ρ] using h
          simpa [dist_comm] using hqKq
        have hcenter_diff_lt : ∀ {a b : ℕ}, a ≤ b → a ≥ N → b ≥ N →
            V b c - V a c < ε / (C + 1) := by
          intro a b hab ha hb
          have hle : V a c ≤ V b c := hV_mono hab c (Metric.mem_ball_self hR)
          have hdist_lt := hN b hb a ha
          have habs : dist (V b c) (V a c) = V b c - V a c := by
            rw [Real.dist_eq, abs_of_nonneg]
            linarith
          linarith
        have hcalc : C * (ε / (C + 1)) < ε := by
          have hpos : 0 < C + 1 := by linarith
          have hmuldiv : C * (ε / (C + 1)) = (C * ε) / (C + 1) := by ring
          rw [hmuldiv, div_lt_iff₀ hpos]
          nlinarith [hε]
        rcases le_total m n with hmn | hnm
        · have hle_w : V m q ≤ V n q := hV_mono hmn q (hKsub hqK)
          have hgap := hgap_le hmn q hqρ
          have hcd := hcenter_diff_lt hmn hm hn
          have hdist_eq : dist (V m q) (V n q) = V n q - V m q := by
            rw [Real.dist_eq, abs_of_nonpos]
            · ring
            · linarith
          rw [hdist_eq]
          have hmul := mul_lt_mul_of_pos_left hcd hCpos
          linarith
        · have hle_w : V n q ≤ V m q := hV_mono hnm q (hKsub hqK)
          have hgap := hgap_le hnm q hqρ
          have hcd := hcenter_diff_lt hnm hn hm
          have hdist_eq : dist (V m q) (V n q) = V m q - V n q := by
            rw [Real.dist_eq, abs_of_nonneg]
            linarith
          rw [hdist_eq]
          have hmul := mul_lt_mul_of_pos_left hcd hCpos
          linarith
      · refine ⟨0, ?_⟩
        intro m hm n hn q hqK
        exact (hKne ⟨q, hqK⟩).elim
    · intro q hq
      exact hH_tend q (hKsub hq)
  have hH_harm : InnerProductSpace.HarmonicOnNhd H (Metric.ball c R) :=
    harmonicOnNhd_of_tendstoLocallyUniformlyOn Metric.isOpen_ball hV_harm hloc
  have hH_le : ∀ q ∈ Metric.ball c R,
      H q ≤ perronFunction ℱ (e.symm q) := by
    intro q hq
    have hqU : e.symm q ∈ U := by
      have hchartR' : e.symm q ∈ perronChartDisk p₀ R' :=
        extChartAt_symm_mem_perronChartDisk hclosed'
          (Metric.ball_subset_ball hRR'.le hq)
      exact hsub hchartR'
    refine ciSup_le ?_
    intro n
    have hle := hℱ.le_perronFunction hqU (hv_mem n)
    have hVeq : V n q = v n (e.symm q) := rfl
    rw [hVeq]
    exact hle
  refine ⟨H, hH_harm, hH_le, ?_⟩
  intro q hq
  exact hH_tend q hq

/-- Perron's theorem on a coordinate ball: if `R < R'` and the chart disk of radius `R'`
lies in `U`, then the Perron supremum is harmonic in the chart on the disk of radius `R`. -/
theorem perron_harmonicOn_of_lt {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : Set X} (hU : IsOpen U) {ℱ : Set (X → ℝ)} (hℱ : PerronFamily U ℱ)
    {p₀ : X} (hp₀ : p₀ ∈ U) {R R' : ℝ} (hR : 0 < R) (hRR' : R < R')
    (hclosed' : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) R' ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hsub : perronChartDisk p₀ R' ⊆ U) :
    InnerProductSpace.HarmonicOnNhd
      (fun q => perronFunction ℱ ((extChartAt 𝓘(ℂ) p₀).symm q))
      (Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) R) := by
  classical
  set e := extChartAt 𝓘(ℂ) p₀ with he
  set c := e p₀ with hc
  have hclosedR : Metric.closedBall c R ⊆ e.target :=
    fun z hz => hclosed' (Metric.closedBall_subset_closedBall hRR'.le hz)
  have hR' : 0 < R' := lt_trans hR hRR'
  have hp₀mem : p₀ ∈ U := hsub (center_mem_perronChartDisk hR')
  have hball_closed : Metric.closedBall c R ⊆ Metric.ball c R' :=
    Metric.closedBall_subset_ball hRR'
  -- a maximizing sequence at the center `p₀`
  obtain ⟨u, hu_mem, hu_tend⟩ := hℱ.exists_maximizing_sequence hp₀
  -- cumulative maxima of the maximizing sequence
  let w : ℕ → X → ℝ := fun n =>
    Nat.rec (motive := fun _ => X → ℝ) (u 0)
      (fun k prev => fun x => Max.max (prev x) (u (k + 1) x)) n
  have hw_zero : w 0 = u 0 := rfl
  have hw_succ : ∀ n, w (n + 1) = fun x => Max.max (w n x) (u (n + 1) x) := fun _ => rfl
  have hw_mem : ∀ n, w n ∈ ℱ := by
    intro n
    induction n with
    | zero => simpa [hw_zero] using hu_mem 0
    | succ n ih =>
        rw [hw_succ n]
        exact hℱ.max_mem (w n) ih (u (n + 1)) (hu_mem (n + 1))
  have hw_succ_le : ∀ n x, w n x ≤ w (n + 1) x := by
    intro n x
    rw [hw_succ n]
    exact le_max_left _ _
  have hw_mono : ∀ n m, n ≤ m → ∀ x, w n x ≤ w m x := by
    intro n m hnm
    induction m with
    | zero =>
        have hn0 : n = 0 := Nat.le_zero.mp hnm
        subst hn0
        intro x
        exact le_rfl
    | succ m ih =>
        by_cases hnm' : n ≤ m
        · intro x
          exact le_trans (ih hnm' x) (hw_succ_le m x)
        · have hnm_eq : n = m + 1 := by omega
          subst hnm_eq
          intro x
          exact le_rfl
  have hw_ge_u : ∀ n x, u n x ≤ w n x := by
    intro n
    induction n with
    | zero =>
        intro x
        simp [hw_zero]
    | succ n ih =>
        intro x
        rw [hw_succ n]
        exact le_max_right _ _
  have hplan : ∀ n, SubharmonicOnPlanar (Metric.ball c R')
      (fun z => w n (e.symm z)) := by
    intro n
    exact (hℱ.chart_subharmonic (w n) (hw_mem n)).2 p₀ hp₀mem R' hR' hclosed' hsub
  -- the harmonic limit from the Poisson-modified cumulative maxima
  obtain ⟨H, hH_harm, hH_le, hH_tend⟩ :=
    hℱ.exists_harmonic_limit hp₀ hR hRR' hclosed' hsub hw_mem hw_mono
  let v : ℕ → X → ℝ := fun n =>
    poissonModifySurface p₀ R hR hclosedR (w n)
  let V : ℕ → ℂ → ℝ := fun n q => v n (e.symm q)
  have hV_tend : ∀ q ∈ Metric.ball c R,
      Tendsto (fun n => V n q) atTop (nhds (H q)) := hH_tend
  have hsymm_c : e.symm c = p₀ := by
    rw [hc]
    exact extChartAt_to_inv p₀
  -- value at the center
  have hHc_eq : H c = perronFunction ℱ p₀ := by
    apply le_antisymm
    · have h := hH_le c (Metric.mem_ball_self hR)
      have h' : H c ≤ perronFunction ℱ (e.symm c) := by rwa [← he] at h
      rw [hsymm_c] at h'
      exact h'
    · have hVctend : Tendsto (fun n => V n c) atTop (nhds (H c)) :=
        hV_tend c (Metric.mem_ball_self hR)
      have hVctend' : Tendsto (fun n => v n p₀) atTop (nhds (H c)) := by
        simpa [V, hsymm_c] using hVctend
      have hle_seq : ∀ n, u n p₀ ≤ v n p₀ := by
        intro n
        refine le_trans (hw_ge_u n p₀) ?_
        exact le_poissonModifySurface hU (hℱ.chart_subharmonic (w n) (hw_mem n))
          p₀ R R' hR hRR' hclosed' hsub p₀ hp₀
      exact le_of_tendsto_of_tendsto' hu_tend hVctend' hle_seq
  -- comparison with the Perron supremum at an arbitrary point of the ball
  have hH_eq : ∀ q ∈ Metric.ball c R,
      H q = perronFunction ℱ (e.symm q) := by
    intro q hq
    have hqU : e.symm q ∈ U := by
      have hchartR' : e.symm q ∈ perronChartDisk p₀ R' :=
        extChartAt_symm_mem_perronChartDisk hclosed' (Metric.ball_subset_ball hRR'.le hq)
      exact hsub hchartR'
    obtain ⟨a, ha_mem, ha_tend⟩ := hℱ.exists_maximizing_sequence hqU
    -- a new cumulative maximum dominating both `w` and `a`
    let w' : ℕ → X → ℝ := fun n =>
      Nat.rec (motive := fun _ => X → ℝ)
        (fun x => Max.max (w 0 x) (a 0 x))
        (fun k prev => fun x =>
          Max.max (prev x) (Max.max (w (k + 1) x) (a (k + 1) x))) n
    have hw'_zero : w' 0 = fun x => Max.max (w 0 x) (a 0 x) := rfl
    have hw'_succ : ∀ n, w' (n + 1) = fun x =>
        Max.max (w' n x) (Max.max (w (n + 1) x) (a (n + 1) x)) := fun _ => rfl
    have hw'_mem : ∀ n, w' n ∈ ℱ := by
      intro n
      induction n with
      | zero =>
          rw [hw'_zero]
          exact hℱ.max_mem (w 0) (hw_mem 0) (a 0) (ha_mem 0)
      | succ n ih =>
          rw [hw'_succ n]
          exact hℱ.max_mem (w' n) ih
            (fun x => Max.max (w (n + 1) x) (a (n + 1) x))
            (hℱ.max_mem (w (n + 1)) (hw_mem (n + 1)) (a (n + 1)) (ha_mem (n + 1)))
    have hw'_ge_w : ∀ n x, w n x ≤ w' n x := by
      intro n
      induction n with
      | zero =>
          intro x
          simp [hw'_zero]
      | succ n ih =>
          intro x
          rw [hw'_succ n]
          exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hw'_ge_a : ∀ n x, a n x ≤ w' n x := by
      intro n
      induction n with
      | zero =>
          intro x
          simp [hw'_zero]
      | succ n ih =>
          intro x
          rw [hw'_succ n]
          exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hw'_succ_le : ∀ n x, w' n x ≤ w' (n + 1) x := by
      intro n x
      rw [hw'_succ n]
      exact le_max_left _ _
    have hw'_mono : ∀ n m, n ≤ m → ∀ x, w' n x ≤ w' m x := by
      intro n m hnm
      induction m with
      | zero =>
          have hn0 : n = 0 := Nat.le_zero.mp hnm
          subst hn0
          intro x
          exact le_rfl
      | succ m ih =>
          by_cases hnm' : n ≤ m
          · intro x
            exact le_trans (ih hnm' x) (hw'_succ_le m x)
          · have hnm_eq : n = m + 1 := by omega
            subst hnm_eq
            intro x
            exact le_rfl
    obtain ⟨G, hG_harm, hG_le, hG_tend⟩ :=
      hℱ.exists_harmonic_limit hp₀ hR hRR' hclosed' hsub hw'_mem hw'_mono
    let v' : ℕ → X → ℝ := fun n =>
      poissonModifySurface p₀ R hR hclosedR (w' n)
    let V' : ℕ → ℂ → ℝ := fun n q => v' n (e.symm q)
    have hV'_tend : ∀ q' ∈ Metric.ball c R,
        Tendsto (fun n => V' n q') atTop (nhds (G q')) := hG_tend
    -- `G` is above `H`
    have hHG : ∀ q' ∈ Metric.ball c R, H q' ≤ G q' := by
      intro q' hq'
      refine le_of_tendsto_of_tendsto' (hH_tend q' hq') (hG_tend q' hq') ?_
      intro n
      have hq'cl : q' ∈ Metric.closedBall c R := Metric.ball_subset_closedBall hq'
      have hq't : q' ∈ e.target := hclosedR hq'cl
      have hchart : e.symm q' ∈ perronChartDisk p₀ R := extChartAt_symm_mem_perronChartDisk hclosedR hq'
      have hVeq : V n q' = poissonModify c R (fun z => w n (e.symm z)) q' := by
        dsimp [V, v]
        rw [poissonModifySurface_of_mem (p₀ := p₀) (R := R) (hR := hR)
          (hclosed := hclosedR) (u := w n) hchart, e.right_inv hq't]
      have hV'eq : V' n q' = poissonModify c R (fun z => w' n (e.symm z)) q' := by
        dsimp [V', v']
        rw [poissonModifySurface_of_mem (p₀ := p₀) (R := R) (hR := hR)
          (hclosed := hclosedR) (u := w' n) hchart, e.right_inv hq't]
      calc
        V n q' = poissonModify c R (fun z => w n (e.symm z)) q' := hVeq
        _ ≤ poissonModify c R (fun z => w' n (e.symm z)) q' :=
          poissonModify_mono_on_ball hR Metric.isOpen_ball hball_closed
            (hplan n)
            ((hℱ.chart_subharmonic (w' n) (hw'_mem n)).2 p₀ hp₀mem R' hR' hclosed' hsub)
            (fun z => hw'_ge_w n (e.symm z)) hq'
        _ = V' n q' := hV'eq.symm
    -- value of `G` at `q` and at the center
    have hGq : G q = perronFunction ℱ (e.symm q) := by
      apply le_antisymm
      · exact hG_le q hq
      · have hV'qtend : Tendsto (fun n => V' n q) atTop (nhds (G q)) :=
          hV'_tend q hq
        have hle_seq : ∀ n, a n (e.symm q) ≤ V' n q := by
          intro n
          have hps : e.symm q ∈ U := hqU
          have hle := le_trans (hw'_ge_a n (e.symm q))
            (le_poissonModifySurface hU (hℱ.chart_subharmonic (w' n) (hw'_mem n))
              p₀ R R' hR hRR' hclosed' hsub (e.symm q) hps)
          simpa [V', v'] using hle
        exact le_of_tendsto_of_tendsto' ha_tend hV'qtend hle_seq
    have hGc_eq : G c = H c := by
      apply le_antisymm
      · have h := hG_le c (Metric.mem_ball_self hR)
        have h' : G c ≤ perronFunction ℱ (e.symm c) := by rwa [← he] at h
        rw [hsymm_c] at h'
        rw [hHc_eq]
        exact h'
      · exact hHG c (Metric.mem_ball_self hR)
    -- strong maximum principle for `G - H ≥ 0`
    let D : ℂ → ℝ := fun z => G z - H z
    have hD_harm : InnerProductSpace.HarmonicOnNhd D (Metric.ball c R) := by
      have hsub := hG_harm.sub hH_harm
      simpa [D, Pi.sub_def, c, hc, e, he] using hsub
    have hD_nonneg : ∀ z ∈ Metric.ball c R, 0 ≤ D z := by
      intro z hz
      exact sub_nonneg.mpr (hHG z hz)
    have hD_zero_c : D c = 0 := by
      dsimp [D]
      rw [hGc_eq]
      ring
    have hneg_sub : SubharmonicOnPlanar (Metric.ball c R) (fun z => -D z) :=
      HarmonicOnNhd.subharmonicOnPlanar Metric.isOpen_ball hD_harm.neg
    have hneg_max : IsMaxOn (fun z => -D z) (Metric.ball c R) c := by
      rw [isMaxOn_iff]
      intro z hz
      have h := hD_nonneg z hz
      have hc0 := hD_zero_c
      linarith
    have hneg_const := SubharmonicOnPlanar.eq_const_of_isMaxOn
      Metric.isOpen_ball Metric.isPreconnected_ball hneg_sub
      (Metric.mem_ball_self hR) hneg_max
    have hD_zero : D q = 0 := by
      have h := hneg_const q hq
      have hc0 : -D c = 0 := by rw [hD_zero_c]; ring
      linarith
    have hGHq : G q = H q := by
      dsimp [D] at hD_zero
      linarith
    rw [← hGHq, hGq]
  -- transfer harmonicity from `H` to the Perron supremum
  intro q hq
  have hEq : (fun z => perronFunction ℱ (e.symm z)) =ᶠ[nhds q] H := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hq] with z hz
    exact (hH_eq z hz).symm
  exact (InnerProductSpace.harmonicAt_congr_nhds hEq).mpr (hH_harm q hq)

/-- Perron's theorem: the supremum of a Perron family is harmonic on `U` in every canonical
chart. -/
theorem perron_harmonicOn {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : Set X} (hU : IsOpen U) {ℱ : Set (X → ℝ)} (hℱ : PerronFamily U ℱ)
    {p₀ : X} (hp₀ : p₀ ∈ U) :
    ∃ R > 0,
      Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) R ⊆ (extChartAt 𝓘(ℂ) p₀).target ∧
      perronChartDisk p₀ R ⊆ U ∧
      InnerProductSpace.HarmonicOnNhd
        (fun q => perronFunction ℱ ((extChartAt 𝓘(ℂ) p₀).symm q))
        (Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) R) := by
  obtain ⟨ρ, hρpos, hclosedρ, hsubρ⟩ := exists_perronRadius_disk_subset p₀ U hU hp₀
  refine ⟨ρ / 2, half_pos hρpos, ?_, ?_, ?_⟩
  · exact (Metric.closedBall_subset_closedBall (half_le_self hρpos.le)).trans hclosedρ
  · exact (perronChartDisk_mono (half_le_self hρpos.le)).trans hsubρ
  · exact perron_harmonicOn_of_lt hU hℱ hp₀ (half_pos hρpos) (by linarith) hclosedρ hsubρ

end RiemannSurface

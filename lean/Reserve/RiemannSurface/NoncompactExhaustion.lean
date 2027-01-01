/-
# Non-compact exhaustion: barriers and the explicit chart-disk Green witness

This module implements the analytic frontier-barrier layer of Package B.  The
hole-filled exhaustion itself lives in `LocalToGlobal.lean` (Building Block B).

The barrier comparison is stated directly on the Green function as a maximum
principle for `G - C * barrier`, avoiding the unusable hypothesis that
`C * barrier` belongs to the Green family.  The statement records the local
regularity assumptions on `G` explicitly.

We also record the exact sign convention of `GreenPotential.lean`: members of
`GreenFamily` are nonpositive subharmonic functions with a logarithmic pole
going to `-∞` at `p₀`, and `greenFunction = - sSup GreenFamily` is the positive
Green function.  As a concrete existence result, on a canonical chart disk the
explicit function `poleHarm p₀ p - log r₀` is a Green-family member with a lower
pole bound.
-/
module

public import Reserve.RiemannSurface.GreenFunction
public import Reserve.RiemannSurface.LocalToGlobal
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false

open scoped Topology Manifold ContDiff InnerProductSpace
open Filter Complex Metric Real Set

noncomputable section

namespace RiemannSurface

open RiemannSurface.DiskPoisson

/-! ## A local barrier interface -/

/-- Local chart-wise harmonicity: near every point of `U`, `u` is harmonic in the
canonical chart of that point. -/
def HarmonicOnCharts {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    (U : Set Y) (u : Y → ℝ) : Prop :=
  ∀ q ∈ U, ∃ R > 0,
    Metric.closedBall (extChartAt 𝓘(ℂ) q q) R ⊆ (extChartAt 𝓘(ℂ) q).target ∧
    perronChartDisk q R ⊆ U ∧
    InnerProductSpace.HarmonicOnNhd
      (fun w => u ((extChartAt 𝓘(ℂ) q).symm w))
      (Metric.ball (extChartAt 𝓘(ℂ) q q) R)

/-- A local barrier at a frontier point `q ∈ frontier Ω`.

The exterior-disk and slit-plane barriers are harmonic away from the singular set,
so `-barrier` is harmonic (hence chart-compatible subharmonic) on `nhd ∩ Ω`.
Harmonicity is what lets the gluing argument transfer the barrier to any canonical
chart without proving a general chart-change theorem for subharmonic functions. -/
structure FrontierBarrier {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    (Ω : Set Y) (q : Y) where
  nhd : Set Y
  isOpen_nhd : IsOpen nhd
  mem_nhd : q ∈ nhd
  isCompact_closure_nhd : IsCompact (closure nhd)
  barrier : Y → ℝ
  continuousOn : ContinuousOn barrier (closure nhd ∩ closure Ω)
  barrier_self : barrier q = 0
  nonneg_on : ∀ p ∈ closure nhd ∩ closure Ω, 0 ≤ barrier p
  pos_on_frontier : ∃ c > 0, ∀ p ∈ frontier nhd ∩ closure Ω, c ≤ barrier p
  neg_harmonic : HarmonicOnCharts (nhd ∩ Ω) (fun p => -barrier p)

/-! ## Basic Green-function facts -/

lemma greenFunction_eq_zero_of_not_mem {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {Ω : Set X} {p₀ : X} {r₀ : ℝ}
    (hne : (GreenFamily Ω p₀ r₀).Nonempty) {p : X} (hp : p ∉ Ω) :
    greenFunction Ω p₀ r₀ p = 0 := by
  unfold greenFunction perronFunction
  have himg : (fun u : X → ℝ => u p) '' GreenFamily Ω p₀ r₀ = {0} := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      simp [GreenFamily.vanishing hu hp]
    · intro hy
      simp only [Set.mem_singleton_iff] at hy
      subst y
      rcases hne with ⟨u, hu⟩
      exact ⟨u, hu, GreenFamily.vanishing hu hp⟩
  rw [himg]
  simp

/-- The Green function is subharmonic on `Ω \ {p₀}` (it is harmonic there). -/
lemma subharmonicOn_greenFunction {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hne : (GreenFamily Ω p₀ r₀).Nonempty) :
    SubharmonicOn (Ω \ {p₀}) (fun p => greenFunction Ω p₀ r₀ p) := by
  constructor
  · have hcont : ContinuousOn (fun p => greenFunction Ω p₀ r₀ p) (Ω \ {p₀}) := by
      intro p hp
      exact (continuousAt_greenFunction hΩ hr₀ hclosed₀ hne hp).continuousWithinAt
    exact hcont.upperSemicontinuousOn
  · intro p hp
    obtain ⟨R, hR, hclosedR, hsubR, hharm⟩ :=
      greenFunction_harmonicOn hΩ hr₀ hclosed₀ hne hp
    set e := extChartAt 𝓘(ℂ) p with he
    refine ⟨R / 2, half_pos hR, ?_, ?_, ?_⟩
    · exact (Metric.closedBall_subset_closedBall (half_le_self hR.le)).trans hclosedR
    · intro w hw
      have hwball : w ∈ Metric.ball (e p) R := by
        rw [Metric.mem_ball]
        have hw' : dist w (e p) ≤ R / 2 := Metric.mem_closedBall.mp hw
        linarith
      exact hsubR (extChartAt_symm_mem_perronChartDisk hclosedR hwball)
    · have hmono : InnerProductSpace.HarmonicOnNhd
          (fun q => greenFunction Ω p₀ r₀ (e.symm q))
          (Metric.ball (e p) (R / 2)) :=
        hharm.mono (Metric.ball_subset_ball (half_le_self hR.le))
      exact HarmonicOnNhd.subharmonicOnPlanar Metric.isOpen_ball hmono

/-! ## Locality and chart-compatibility helpers -/

/-- Planar subharmonicity is local: it suffices to have a subharmonic neighborhood at
every point. -/
lemma SubharmonicOnPlanar.of_local {U : Set ℂ} (hU : IsOpen U) {u : ℂ → ℝ}
    (hloc : ∀ z ∈ U, ∃ r > 0, Metric.ball z r ⊆ U ∧
      SubharmonicOnPlanar (Metric.ball z r) u) :
    SubharmonicOnPlanar U u := by
  constructor
  · intro z hz
    obtain ⟨r, hr, hball, hsub⟩ := hloc z hz
    intro y hy
    have hmem : ∀ᶠ x in 𝓝[Metric.ball z r] z, u x < y :=
      hsub.1 z (Metric.mem_ball_self hr) y hy
    have hmem' : ∀ᶠ x in 𝓝 z, u x < y := by
      rwa [nhdsWithin_eq_nhds.2 (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))] at hmem
    exact nhdsWithin_le_nhds hmem'
  · intro z hz
    obtain ⟨r, hr, hball, hsub⟩ := hloc z hz
    obtain ⟨R, hR, hcl, hcond⟩ := hsub.2 z (Metric.mem_ball_self hr)
    exact ⟨R, hR, hcl.trans hball, hcond⟩

/-- Upper semicontinuity is local. -/
lemma UpperSemicontinuousOn.of_local {X : Type*} [TopologicalSpace X] {U : Set X}
    {f : X → ℝ}
    (hloc : ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      UpperSemicontinuousOn f V) :
    UpperSemicontinuousOn f U := by
  intro x hx
  obtain ⟨V, hVopen, hxV, hVsub, hVusc⟩ := hloc x hx
  intro y hy
  have hmem : {z | f z < y} ∈ 𝓝[V] x := hVusc x hxV y hy
  have hmem' : {z | f z < y} ∈ 𝓝 x := by
    rwa [nhdsWithin_eq_nhds.2 (hVopen.mem_nhds hxV)] at hmem
  exact nhdsWithin_le_nhds hmem'

/-- Chart-compatible subharmonicity is stable under nonnegative scalar multiplication. -/
lemma SubharmonicOnCharts.const_smul {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : Set X} {u : X → ℝ} {c : ℝ} (hc : 0 ≤ c) (hu : SubharmonicOnCharts U u) :
    SubharmonicOnCharts U (fun p => c * u p) := by
  constructor
  · have hcomp : (fun p : X => c * u p) = (fun y : ℝ => c * y) ∘ u := rfl
    rw [hcomp]
    apply Continuous.comp_upperSemicontinuousOn
    · exact continuous_const.mul continuous_id
    · exact hu.1
    · intro x y hxy
      exact mul_le_mul_of_nonneg_left hxy hc
  · intro p hp R hR hclosed hsub
    exact SubharmonicOnPlanar.const_smul hc (hu.2 p hp R hR hclosed hsub)

/-- Chart-compatible subharmonicity is closed under addition. -/
lemma SubharmonicOnCharts.add {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : Set X} {u v : X → ℝ} (hu : SubharmonicOnCharts U u)
    (hv : SubharmonicOnCharts U v) :
    SubharmonicOnCharts U (fun p => u p + v p) := by
  constructor
  · exact hu.1.add hv.1
  · intro p hp R hR hclosed hsub
    exact (hu.2 p hp R hR hclosed hsub).add (hv.2 p hp R hR hclosed hsub)

/-- Negation preserves local harmonicity. -/
lemma HarmonicOnCharts.neg {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : Set X} {u : X → ℝ} (h : HarmonicOnCharts U u) :
    HarmonicOnCharts U (fun p => -u p) := by
  intro q hq
  obtain ⟨R, hR, hclosed, hsub, hharm⟩ := h q hq
  exact ⟨R, hR, hclosed, hsub, hharm.neg⟩

/-- Constant functions are locally harmonic on an open set. -/
lemma HarmonicOnCharts.const {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {U : Set X} (hU : IsOpen U) (c : ℝ) :
    HarmonicOnCharts U (fun _ : X => c) := by
  intro q hq
  obtain ⟨R, hR, hclosed, hsub⟩ := exists_perronRadius_disk_subset q U hU hq
  exact ⟨R, hR, hclosed, hsub, InnerProductSpace.harmonicOnNhd_const c⟩

/-- Local harmonicity is closed under addition. -/
lemma HarmonicOnCharts.add {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {U : Set X} {u v : X → ℝ} (hu : HarmonicOnCharts U u)
    (hv : HarmonicOnCharts U v) :
    HarmonicOnCharts U (fun p => u p + v p) := by
  intro q hq
  obtain ⟨R₁, hR₁, hclosed₁, hsub₁, hharm₁⟩ := hu q hq
  obtain ⟨R₂, hR₂, hclosed₂, hsub₂, hharm₂⟩ := hv q hq
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, ?_, ?_, ?_⟩
  · exact (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hclosed₁
  · exact (perronChartDisk_mono (min_le_left _ _)).trans hsub₁
  · have h₁ : InnerProductSpace.HarmonicOnNhd
        (fun w => u ((extChartAt 𝓘(ℂ) q).symm w))
        (Metric.ball (extChartAt 𝓘(ℂ) q q) (min R₁ R₂)) :=
      hharm₁.mono (Metric.ball_subset_ball (min_le_left _ _))
    have h₂ : InnerProductSpace.HarmonicOnNhd
        (fun w => v ((extChartAt 𝓘(ℂ) q).symm w))
        (Metric.ball (extChartAt 𝓘(ℂ) q q) (min R₁ R₂)) :=
      hharm₂.mono (Metric.ball_subset_ball (min_le_right _ _))
    have hsum := h₁.add h₂
    simpa [Pi.add_def] using hsum

/-- Local harmonicity is closed under scalar multiplication. -/
lemma HarmonicOnCharts.const_smul {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {U : Set X} {u : X → ℝ} (c : ℝ) (hu : HarmonicOnCharts U u) :
    HarmonicOnCharts U (fun p => c * u p) := by
  intro q hq
  obtain ⟨R, hR, hclosed, hsub, hharm⟩ := hu q hq
  refine ⟨R, hR, hclosed, hsub, ?_⟩
  have hcs := hharm.const_smul (c := c)
  have hfun : (c • fun w => u ((extChartAt 𝓘(ℂ) q).symm w)) =
      (fun w => c * u ((extChartAt 𝓘(ℂ) q).symm w)) := by
    funext w
    simp [smul_eq_mul]
  rwa [hfun] at hcs

/-- Local harmonicity restricts to open subsets. -/
lemma HarmonicOnCharts.mono {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {U V : Set X} {u : X → ℝ} (h : HarmonicOnCharts U u)
    (hVU : V ⊆ U) (hV : IsOpen V) : HarmonicOnCharts V u := by
  intro q hq
  obtain ⟨R₀, hR₀, hclosed₀, hsub₀, hharm₀⟩ := h q (hVU hq)
  obtain ⟨R₁, hR₁, hclosed₁, hsub₁⟩ := exists_perronRadius_disk_subset q V hV hq
  refine ⟨min R₀ R₁, lt_min hR₀ hR₁, ?_, ?_, ?_⟩
  · exact (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hclosed₀
  · exact (perronChartDisk_mono (min_le_right _ _)).trans hsub₁
  · exact hharm₀.mono (Metric.ball_subset_ball (min_le_left _ _))

/-- A locally harmonic function is planar subharmonic in any canonical chart. -/
lemma HarmonicOnCharts.planar_subharmonic_at {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {U : Set X} {u : X → ℝ} (h : HarmonicOnCharts U u)
    (p : X) {z : ℂ} (hz : z ∈ (extChartAt 𝓘(ℂ) p).target)
    (hq : (extChartAt 𝓘(ℂ) p).symm z ∈ U) :
    ∃ δ > 0, Metric.ball z δ ⊆ (extChartAt 𝓘(ℂ) p).target ∧
      SubharmonicOnPlanar (Metric.ball z δ)
        (fun w => u ((extChartAt 𝓘(ℂ) p).symm w)) := by
  classical
  set ep := extChartAt 𝓘(ℂ) p with hep
  set q : X := ep.symm z with hqdef
  have hqU : q ∈ U := hq
  obtain ⟨r, hr, hclosed_q, hsub_q, hharm_q⟩ := h q hqU
  set eq := extChartAt 𝓘(ℂ) q with heq
  have hqsrc_eq : q ∈ eq.source := mem_extChartAt_source q
  let φ : ℂ → ℂ := fun w => eq (ep.symm w)
  have hφz : φ z = eq q := by simp [φ, hqdef]
  have hdiff_z : DifferentiableAt ℂ φ z := by
    exact differentiableAt_extChartAt_comp_symm q p hz hqsrc_eq
  have hcont_symm : ContinuousAt ep.symm z :=
    (continuousOn_extChartAt_symm p).continuousAt
      ((isOpen_extChartAt_target (I := 𝓘(ℂ)) p).mem_nhds hz)
  have hcont_φ : ContinuousAt φ z := hdiff_z.continuousAt
  have hmem_target : ep.target ∈ 𝓝 z :=
    (isOpen_extChartAt_target (I := 𝓘(ℂ)) p).mem_nhds hz
  have hmem_src : ep.symm ⁻¹' eq.source ∈ 𝓝 z :=
    hcont_symm.preimage_mem_nhds (isOpen_extChartAt_source (I := 𝓘(ℂ)) q |>.mem_nhds hqsrc_eq)
  have hmem_ball : φ ⁻¹' Metric.ball (eq q) r ∈ 𝓝 z := by
    apply hcont_φ.preimage_mem_nhds
    rw [hφz]
    exact Metric.ball_mem_nhds _ hr
  have hmem_all : ep.target ∩ (ep.symm ⁻¹' eq.source ∩
      φ ⁻¹' Metric.ball (eq q) r) ∈ 𝓝 z := by
    refine Filter.inter_mem hmem_target (Filter.inter_mem hmem_src hmem_ball)
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.mem_nhds_iff.mp hmem_all
  have hφdiff : DifferentiableOn ℂ φ (Metric.ball z δ) := by
    intro w hw
    have hwT : w ∈ ep.target := (hball_sub hw).1
    have hwS : ep.symm w ∈ eq.source := (hball_sub hw).2.1
    exact (differentiableAt_extChartAt_comp_symm q p hwT hwS).differentiableWithinAt
  have hφmap : MapsTo φ (Metric.ball z δ) (Metric.ball (eq q) r) :=
    fun w hw => (hball_sub hw).2.2
  have hcomp : InnerProductSpace.HarmonicOnNhd
      (fun w => u (eq.symm (φ w))) (Metric.ball z δ) := by
    have h1 := harmonicOnNhd_comp_differentiableOn Metric.isOpen_ball Metric.isOpen_ball
      hharm_q hφdiff hφmap
    simpa [Function.comp_def, φ] using h1
  have hEqOn : Set.EqOn (fun w => u (ep.symm w))
      (fun w => u (eq.symm (φ w))) (Metric.ball z δ) := by
    intro w hw
    change u (ep.symm w) = u (eq.symm (φ w))
    have hwS : ep.symm w ∈ eq.source := (hball_sub hw).2.1
    have hφw : φ w = eq (ep.symm w) := rfl
    rw [hφw, eq.left_inv hwS]
  have hharm : InnerProductSpace.HarmonicOnNhd
      (fun w => u (ep.symm w)) (Metric.ball z δ) := by
    intro w hw
    have hev : (fun w' => u (ep.symm w')) =ᶠ[𝓝 w]
        (fun w' => u (eq.symm (φ w'))) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with w' hw'
      exact hEqOn hw'
    exact (InnerProductSpace.harmonicAt_congr_nhds hev).mpr (hcomp w hw)
  exact ⟨δ, hδ, fun w hw => (hball_sub hw).1,
    HarmonicOnNhd.subharmonicOnPlanar Metric.isOpen_ball hharm⟩

/-- Local chart-wise harmonicity implies continuity on the domain. -/
lemma HarmonicOnCharts.continuousOn {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {U : Set X} {u : X → ℝ} (h : HarmonicOnCharts U u) :
    ContinuousOn u U := by
  intro q hq
  obtain ⟨r, hr, hclosed, hsub, hharm⟩ := h q hq
  have hcont_chart : ContinuousOn (fun w => u ((extChartAt 𝓘(ℂ) q).symm w))
      (Metric.ball (extChartAt 𝓘(ℂ) q q) r) := hharm.continuousOn
  have hmem_ball : Metric.ball (extChartAt 𝓘(ℂ) q q) r ∈ 𝓝 (extChartAt 𝓘(ℂ) q q) :=
    Metric.ball_mem_nhds _ hr
  have hcont_q : ContinuousAt
      (fun x => u ((extChartAt 𝓘(ℂ) q).symm (extChartAt 𝓘(ℂ) q x))) q :=
    (hcont_chart.continuousAt hmem_ball).comp (continuousAt_extChartAt q)
  have hev : u =ᶠ[𝓝 q]
      (fun x => u ((extChartAt 𝓘(ℂ) q).symm (extChartAt 𝓘(ℂ) q x))) := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℂ)) q] with x hx
    rw [(extChartAt 𝓘(ℂ) q).left_inv hx]
  exact (hcont_q.congr hev.symm).continuousWithinAt

/-- Local chart-wise harmonicity implies the strong chart-compatible subharmonicity
predicate. -/
lemma HarmonicOnCharts.toSubharmonicOnCharts {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {U : Set X} {u : X → ℝ} (h : HarmonicOnCharts U u) :
    SubharmonicOnCharts U u := by
  constructor
  · exact h.continuousOn.upperSemicontinuousOn
  · intro p hp R hR hclosed hsub
    apply SubharmonicOnPlanar.of_local Metric.isOpen_ball
    intro z hz
    have hzT : z ∈ (extChartAt 𝓘(ℂ) p).target :=
      hclosed (Metric.ball_subset_closedBall hz)
    have hq : (extChartAt 𝓘(ℂ) p).symm z ∈ U := by
      exact hsub (extChartAt_symm_mem_perronChartDisk hclosed hz)
    obtain ⟨δ, hδ, hballT, hplan⟩ := h.planar_subharmonic_at p hzT hq
    obtain ⟨ρ, hρ, hballρ⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz
    refine ⟨min δ ρ, lt_min hδ hρ, ?_, ?_⟩
    · intro w hw
      exact hballρ (Metric.ball_subset_ball (min_le_right _ _) hw)
    · exact hplan.mono (Metric.ball_subset_ball (min_le_left _ _)) Metric.isOpen_ball

/-- A chart-subharmonic function minus a locally harmonic function on an open subset is
chart-subharmonic. -/
lemma SubharmonicOnCharts.sub_harmonic {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {U V : Set X} {u φ : X → ℝ} (hVU : V ⊆ U) (hV : IsOpen V)
    (hu : SubharmonicOnCharts U u) (hφ : HarmonicOnCharts V φ) :
    SubharmonicOnCharts V (fun p => u p - φ p) := by
  have huV : SubharmonicOnCharts V u := hu.mono hVU hV
  have hneg : SubharmonicOnCharts V (fun p => -φ p) :=
    hφ.neg.toSubharmonicOnCharts
  have hadd := SubharmonicOnCharts.add huV hneg
  have hfun : (fun p => u p + -φ p) = (fun p => u p - φ p) := by
    funext p
    ring
  rwa [hfun] at hadd

/-! ## A boundary maximum principle on a component -/

/-- Congruence of planar subharmonicity on a set. -/
lemma SubharmonicOnPlanar.congr {U : Set ℂ} {u v : ℂ → ℝ}
    (hu : SubharmonicOnPlanar U u) (huv : ∀ z ∈ U, u z = v z) :
    SubharmonicOnPlanar U v := by
  constructor
  · intro x hx y hy
    have hy' : u x < y := by rwa [huv x hx]
    have hev := hu.1 x hx y hy'
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hzU
    rwa [huv z hzU] at hz
  · intro z hz
    obtain ⟨R, hR, hcl, hcond⟩ := hu.2 z hz
    refine ⟨R, hR, hcl, fun r hr hrR => ?_⟩
    have hcond' := hcond r hr hrR
    have hsub : Metric.closedBall z r ⊆ Metric.closedBall z R :=
      Metric.closedBall_subset_closedBall hrR
    have hsphere : Set.EqOn u v (Metric.sphere z r) := by
      intro w hw
      exact huv w (hcl (Metric.sphere_subset_closedBall.trans hsub hw))
    have hev : u =ᶠ[Filter.codiscreteWithin (Metric.sphere z |r|)] v := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨Metric.sphere z |r|, ?_, ?_⟩
      · rw [mem_codiscreteWithin_iff_forall_mem_nhdsNE]
        intro x _
        simp
      · intro w hw
        have hrpos : (0 : ℝ) < r := hr
        rw [abs_of_pos hrpos] at hw
        exact hsphere hw
    have hint : CircleIntegrable v z r :=
      (circleIntegrable_congr_codiscreteWithin (c := z) (R := r) hev).mp hcond'.1
    refine ⟨hint, ?_⟩
    have hzU : z ∈ U := hcl (Metric.mem_closedBall_self hR.le)
    have hval : circleAverage v z r = circleAverage u z r := by
      apply circleAverage_congr_sphere
      intro w hw
      have hrpos : (0 : ℝ) < r := hr
      rw [abs_of_pos hrpos] at hw
      exact (hsphere hw).symm
    calc
      v z = u z := (huv z hzU).symm
      _ ≤ circleAverage u z r := hcond'.2
      _ = circleAverage v z r := hval.symm

/-- Congruence of chart-compatible subharmonicity on a set. -/
lemma SubharmonicOnCharts.congr {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : Set X} {u v : X → ℝ} (hu : SubharmonicOnCharts U u)
    (huv : ∀ x ∈ U, u x = v x) : SubharmonicOnCharts U v := by
  constructor
  · intro x hx y hy
    have hy' : u x < y := by rwa [huv x hx]
    have hev := hu.1 x hx y hy'
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hzU
    rwa [huv z hzU] at hz
  · intro p hp R hR hclosed hsub
    have hplan := hu.2 p hp R hR hclosed hsub
    have hfun : ∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p p) R,
        u ((extChartAt 𝓘(ℂ) p).symm w) = v ((extChartAt 𝓘(ℂ) p).symm w) := by
      intro w hw
      have hmem : (extChartAt 𝓘(ℂ) p).symm w ∈ perronChartDisk p R :=
        extChartAt_symm_mem_perronChartDisk hclosed hw
      exact huv _ (hsub hmem)
    exact SubharmonicOnPlanar.congr hplan hfun

/-- Maximum principle for a subharmonic function on an arbitrary open set with compact
closure, in a connected locally connected ambient space: the function need not be
connected, and the boundary bound is applied componentwise. -/
lemma SubharmonicOn.le_of_frontier_of_connected_ambient
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [PreconnectedSpace X] [LocallyConnectedSpace X]
    {D : Set X} (hD : IsOpen D) (hDcomp : IsCompact (closure D))
    (hDuniv : D ≠ Set.univ)
    {w : X → ℝ} (hw : SubharmonicOn D w)
    (hw_usc : UpperSemicontinuousOn w (closure D)) {C : ℝ}
    (hbd : ∀ x ∈ frontier D, w x ≤ C) :
    ∀ x ∈ D, w x ≤ C := by
  intro x hx
  set F : Set X := connectedComponentIn D x with hF
  have hFnonempty : F.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  have hFopen : IsOpen F := hD.connectedComponentIn
  have hFsubD : F ⊆ D := connectedComponentIn_subset D x
  have hFproper : F ≠ Set.univ := by
    intro hFuniv
    apply hDuniv
    rw [Set.eq_univ_iff_forall]
    intro y
    have hyF : y ∈ F := by rw [hFuniv]; trivial
    exact hFsubD hyF
  have hfrontF_ne : (frontier F).Nonempty :=
    (nonempty_frontier_iff).mpr ⟨hFnonempty, hFproper⟩
  obtain ⟨z, hzfront⟩ := hfrontF_ne
  have hzcl : z ∈ closure F := frontier_subset_closure hzfront
  have hznotF : z ∉ F := by
    have hz' := hzfront
    rw [hFopen.frontier_eq] at hz'
    exact hz'.2
  have hFcomp : IsCompact (closure F) :=
    hDcomp.of_isClosed_subset isClosed_closure (closure_mono hFsubD)
  have hfrontF_sub : frontier F ⊆ frontier D := by
    intro y hy
    have hyclF : y ∈ closure F := frontier_subset_closure hy
    have hynotF : y ∉ F := by
      have hy' := hy
      rw [hFopen.frontier_eq] at hy'
      exact hy'.2
    have hyclD : y ∈ closure D := closure_mono hFsubD hyclF
    have hynotD : y ∉ D := by
      intro hyD
      have hDopen_y : IsOpen (connectedComponentIn D y) := hD.connectedComponentIn
      have hyDmem : y ∈ connectedComponentIn D y := mem_connectedComponentIn hyD
      have hdisj : Disjoint F (connectedComponentIn D y) := by
        rw [Set.disjoint_left]
        intro w hwF hwDy
        have hFF : F = connectedComponentIn D w := connectedComponentIn_eq hwF
        have hDY : connectedComponentIn D y = connectedComponentIn D w :=
          connectedComponentIn_eq hwDy
        have hyF : y ∈ F := by
          rw [hFF, ← hDY]
          exact hyDmem
        exact hynotF hyF
      obtain ⟨w, hwDy, hwF⟩ := mem_closure_iff.mp hyclF
        (connectedComponentIn D y) hDopen_y hyDmem
      exact Set.disjoint_left.mp hdisj hwF hwDy
    rw [hD.frontier_eq]
    exact ⟨hyclD, hynotD⟩
  have hwF : SubharmonicOn F w := hw.mono hFsubD hFopen
  have hwF_usc : UpperSemicontinuousOn w (closure F) :=
    hw_usc.mono (closure_mono hFsubD)
  have hconnC : ∃ C₀ : Set X, IsPreconnected C₀ ∧ F ⊆ C₀ ∧ ∃ y ∈ C₀, y ∉ F := by
    refine ⟨closure F, ?_, subset_closure, z, hzcl, hznotF⟩
    exact isPreconnected_connectedComponentIn.closure
  have hbdF : ∀ y ∈ frontier F, w y ≤ C := by
    intro y hy
    exact hbd y (hfrontF_sub hy)
  have hleF : ∀ y ∈ F, w y ≤ C :=
    SubharmonicOn.le_of_frontier hFopen hFcomp hconnC hwF hwF_usc hbdF
  exact hleF x (mem_connectedComponentIn hx)

/-- Constant functions are subharmonic on an open set. -/
lemma SubharmonicOn.const_of_isOpen {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : Set X} (hU : IsOpen U) (c : ℝ) : SubharmonicOn U (fun _ : X => c) := by
  constructor
  · exact continuousOn_const.upperSemicontinuousOn
  · intro p hp
    obtain ⟨R, hR, hclosed, hsub⟩ := exists_perronRadius_disk_subset p U hU hp
    refine ⟨R / 2, half_pos hR, ?_, ?_, ?_⟩
    · exact (Metric.closedBall_subset_closedBall (half_le_self hR.le)).trans hclosed
    · intro w hw
      have hwball : w ∈ Metric.ball (extChartAt 𝓘(ℂ) p p) R := by
        rw [Metric.mem_ball]
        have hw' : dist w (extChartAt 𝓘(ℂ) p p) ≤ R / 2 := Metric.mem_closedBall.mp hw
        linarith
      exact hsub (extChartAt_symm_mem_perronChartDisk hclosed hwball)
    · have hconst : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => c)
          (Metric.ball (extChartAt 𝓘(ℂ) p p) (R / 2)) :=
        InnerProductSpace.harmonicOnNhd_const c
      simpa using HarmonicOnNhd.subharmonicOnPlanar Metric.isOpen_ball hconst

/-- Subharmonicity on `U` only depends on the values on `U`. -/
lemma SubharmonicOn.congr_of_eq {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : Set X} {u v : X → ℝ} (hu : SubharmonicOn U u)
    (huv : ∀ x ∈ U, u x = v x) : SubharmonicOn U v := by
  constructor
  · intro x hx y hy
    have hy' : u x < y := by rwa [huv x hx]
    have h := hu.1 x hx y hy'
    filter_upwards [h, self_mem_nhdsWithin] with z hz hzU
    rwa [huv z hzU] at hz
  · intro p hp
    obtain ⟨R, hR, hclosed, hmap, hplan⟩ := hu.2 p hp
    refine ⟨R, hR, hclosed, hmap, ?_⟩
    have hfun : ∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p p) R,
        u ((extChartAt 𝓘(ℂ) p).symm w) = v ((extChartAt 𝓘(ℂ) p).symm w) := by
      intro w hw
      exact huv _ (hmap w (Metric.ball_subset_closedBall hw))
    exact SubharmonicOnPlanar.congr hplan hfun

/-- Boundary maximum principle with a one-sided upper limsup condition on the frontier:
if `w` is subharmonic on `D` and for every frontier point `x` and `ε > 0` one has
`w ≤ C + ε` eventually inside `D` near `x`, then `w ≤ C` on `D`. -/
lemma SubharmonicOn.le_of_frontier_of_limsup
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {D : Set X} (hD : IsOpen D) (hDcomp : IsCompact (closure D))
    (hDconn : ∃ C₀ : Set X, IsPreconnected C₀ ∧ D ⊆ C₀ ∧ ∃ x ∈ C₀, x ∉ D)
    {w : X → ℝ} (hw : SubharmonicOn D w) {C : ℝ}
    (hlim : ∀ x ∈ frontier D, ∀ ε > 0, ∀ᶠ y in 𝓝[D] x, w y ≤ C + ε) :
    ∀ x ∈ D, w x ≤ C := by
  classical
  let v : X → ℝ := fun x => if x ∈ D then Max.max (w x) C else C
  have hvD : SubharmonicOn D v := by
    have hmax : SubharmonicOn D (fun p => Max.max (w p) C) :=
      hw.max (SubharmonicOn.const_of_isOpen hD C)
    exact SubharmonicOn.congr_of_eq hmax (fun p hp => by simp [v, hp])
  have hv_usc : UpperSemicontinuousOn v (closure D) := by
    intro x hx y hy
    have hmem : x ∈ closure D := hx
    rw [closure_eq_self_union_frontier] at hmem
    rcases hmem with hxD | hxfront
    · have hvx : v x = Max.max (w x) C := by simp [v, hxD]
      have hy' := hy
      rw [hvx] at hy'
      have hwx : w x < y := lt_of_le_of_lt (le_max_left _ _) hy'
      have hCy : C < y := lt_of_le_of_lt (le_max_right _ _) hy'
      have hEv : ∀ᶠ z in 𝓝 x, w z < y := by
        have h := hw.1 x hxD y hwx
        rwa [nhdsWithin_eq_nhds.2 (hD.mem_nhds hxD)] at h
      have hEv' : ∀ᶠ z in 𝓝[closure D] x, w z < y :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds hEv
      filter_upwards [hEv'] with z hz
      by_cases hzD : z ∈ D
      · simp [v, hzD, max_lt hz hCy]
      · simp [v, hzD, hCy]
    · have hxnotD : x ∉ D := by
        have hx' := hxfront
        rw [hD.frontier_eq] at hx'
        exact hx'.2
      have hvx : v x = C := by simp [v, hxnotD]
      have hy' := hy
      rw [hvx] at hy'
      have hε : 0 < (y - C) / 2 := by linarith
      have hlimx := hlim x hxfront ((y - C) / 2) hε
      rw [eventually_nhdsWithin_iff]
      filter_upwards [eventually_nhdsWithin_iff.mp hlimx] with z hz hzcl
      by_cases hzD : z ∈ D
      · have hvz : v z = Max.max (w z) C := by simp [v, hzD]
        rw [hvz]
        exact max_lt (by linarith [hz hzD]) hy'
      · simp [v, hzD, hy']
  have hbd : ∀ x ∈ frontier D, v x ≤ C := by
    intro x hx
    have hxnotD : x ∉ D := by
      have hx' := hx
      rw [hD.frontier_eq] at hx'
      exact hx'.2
    simp [v, hxnotD]
  have hle : ∀ x ∈ D, v x ≤ C :=
    SubharmonicOn.le_of_frontier hD hDcomp hDconn hvD hv_usc hbd
  intro x hx
  have hmaxle : Max.max (w x) C ≤ C := by
    simpa [v, hx] using hle x hx
  exact (max_le_iff.mp hmaxle).1

/-! ## Barrier decay for the Green function -/

/-- On a compact barrier frontier, continuity upgrades a pointwise lower bound for the
barrier to a uniform lower bound on an open neighbourhood. -/
lemma exists_open_barrier_lower_bound {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] {Ω : Set X} {q : X} (B : FrontierBarrier Ω q)
    {c : ℝ} (hc : 0 < c)
    (hc_bound : ∀ p ∈ frontier B.nhd ∩ closure Ω, c ≤ B.barrier p) :
    ∃ V : Set X, IsOpen V ∧ frontier B.nhd ∩ closure Ω ⊆ V ∧
      ∀ p ∈ V ∩ closure B.nhd ∩ closure Ω, c / 2 ≤ B.barrier p := by
  classical
  let K : Set X := frontier B.nhd ∩ closure Ω
  have hKcompact : IsCompact K := by
    have hfront_compact : IsCompact (frontier B.nhd) :=
      B.isCompact_closure_nhd.of_isClosed_subset isClosed_frontier frontier_subset_closure
    exact hfront_compact.of_isClosed_subset (isClosed_frontier.inter isClosed_closure)
      (fun x hx => hx.1)
  let M : Set X := closure B.nhd ∩ closure Ω
  have hUexists : ∀ x : K, ∃ U : Set X, IsOpen U ∧ (x : X) ∈ U ∧
      ∀ y ∈ U ∩ M, c / 2 < B.barrier y := by
    intro x
    have hxK : (x : X) ∈ K := x.2
    have hxM : (x : X) ∈ M :=
      ⟨frontier_subset_closure hxK.1, hxK.2⟩
    have hb : c ≤ B.barrier (x : X) := hc_bound x hxK
    have hmem : B.barrier ⁻¹' Set.Ioi (c / 2) ∈ 𝓝[M] (x : X) :=
      (B.continuousOn.continuousWithinAt hxM).preimage_mem_nhdsWithin
        (isOpen_Ioi.mem_nhds (by
          rw [Set.mem_Ioi]
          linarith))
    obtain ⟨S, hS, hSsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hmem
    obtain ⟨U, hUS, hUopen, hxU⟩ := _root_.mem_nhds_iff.mp hS
    refine ⟨U, hUopen, hxU, ?_⟩
    intro y hy
    exact hSsub ⟨hUS hy.1, hy.2⟩
  let U : K → Set X := fun x => Classical.choose (hUexists x)
  have hUopen : ∀ x : K, IsOpen (U x) := fun x => (Classical.choose_spec (hUexists x)).1
  have hxU : ∀ x : K, (x : X) ∈ U x := fun x => (Classical.choose_spec (hUexists x)).2.1
  have hUbar : ∀ x : K, ∀ y ∈ U x ∩ M, c / 2 < B.barrier y :=
    fun x => (Classical.choose_spec (hUexists x)).2.2
  have hKcover : K ⊆ ⋃ x : K, U x := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hKcompact.elim_finite_subcover U hUopen hKcover
  let V : Set X := ⋃ x ∈ t, U x
  have hVopen : IsOpen V := isOpen_biUnion fun x _ => hUopen x
  refine ⟨V, hVopen, ?_, ?_⟩
  · intro x hx
    exact ht hx
  · intro y hy
    rcases hy with ⟨⟨hyV, hyN⟩, hyΩ⟩
    have hyM : y ∈ M := ⟨hyN, hyΩ⟩
    rcases Set.mem_iUnion₂.mp hyV with ⟨x, hxt, hyU⟩
    exact le_of_lt (hUbar x y ⟨hyU, hyM⟩)

/-- **Non-circular boundary decay from a local barrier.**  If `u₀ ∈ GreenFamily Ω p₀ r₀`
is bounded below on `nhd ∩ Ω`, gluing `u₀` with `-C * barrier` gives a Green-family
member `v` with `v ≥ -C * barrier` there.  Since `greenFunction = - sSup GreenFamily`,
this forces `G ≤ C * barrier` and hence `G → 0` at the barrier point.  No a priori
boundary regularity of `G` is required. -/
theorem tendsto_greenFunction_zero_of_frontier_barrier_of_lowerBound
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {Ω : Set X} (hΩ : IsOpen Ω) {p₀ : X} {r₀ : ℝ}
    {q : X} (hq : q ∈ frontier Ω) (B : FrontierBarrier Ω q)
    (hp₀not : p₀ ∉ closure B.nhd)
    (hB_disj : ∀ p ∈ perronChartDisk p₀ r₀, p ∉ B.nhd)
    (hu₀ : ∃ u₀ ∈ GreenFamily Ω p₀ r₀, ∃ K : ℝ,
      ∀ p ∈ B.nhd ∩ Ω, -K ≤ u₀ p) :
    Tendsto (fun p => greenFunction Ω p₀ r₀ p) (𝓝[Ω] q) (𝓝 0) := by
  classical
  obtain ⟨u₀, hu₀G, K, hK⟩ := hu₀
  have hne : (GreenFamily Ω p₀ r₀).Nonempty := ⟨u₀, hu₀G⟩
  obtain ⟨c, hc, hc_bound⟩ := B.pos_on_frontier
  let K₀ : ℝ := max K 0
  let C : ℝ := 2 * (K₀ + 1) / c
  have hK₀_nonneg : 0 ≤ K₀ := le_max_right K 0
  have hCpos : 0 < C := by
    dsimp [C]
    exact div_pos (by linarith) hc
  have hCnonneg : 0 ≤ C := hCpos.le
  obtain ⟨V, hVopen, hfront_sub_V, hVbar⟩ :=
    exists_open_barrier_lower_bound B hc hc_bound
  let D : Set X := B.nhd ∩ Ω
  let U : Set X := Ω \ {p₀}
  have hDopen : IsOpen D := B.isOpen_nhd.inter hΩ
  have hUopen : IsOpen U := hΩ.sdiff isClosed_singleton
  have hDsubU : D ⊆ U := by
    intro p hp
    refine ⟨hp.2, ?_⟩
    intro hpeq
    apply hp₀not
    apply subset_closure
    rw [hpeq] at hp
    exact hp.1
  let term : X → ℝ := fun p => C * (-B.barrier p)
  let v : X → ℝ := fun p => if p ∈ D then max (u₀ p) (term p) else u₀ p
  have hnegSub : SubharmonicOnCharts D (fun p => -B.barrier p) :=
    B.neg_harmonic.toSubharmonicOnCharts
  have hterm_charts : SubharmonicOnCharts D term :=
    SubharmonicOnCharts.const_smul hCnonneg hnegSub
  have hu₀_charts : SubharmonicOnCharts U u₀ := GreenFamily.chart_subharmonic hu₀G
  -- The glued function agrees with `u₀` on `V ∩ Ω`.
  have hVterm_le : ∀ p ∈ V ∩ D, term p ≤ u₀ p := by
    intro p hp
    have hpD : p ∈ D := hp.2
    have hpclN : p ∈ closure B.nhd := subset_closure hpD.1
    have hb_ge : c / 2 ≤ B.barrier p :=
      hVbar p ⟨⟨hp.1, hpclN⟩, subset_closure hpD.2⟩
    have hKp : -K ≤ u₀ p := hK p hpD
    have hKle : K ≤ K₀ := le_max_left K 0
    have hCb_ge : K₀ + 1 ≤ C * B.barrier p := by
      have hCeq : C * (c / 2) = K₀ + 1 := by
        dsimp [C]
        field_simp [hc.ne']
      rw [← hCeq]
      exact mul_le_mul_of_nonneg_left hb_ge hCnonneg
    have hterm_eq : term p = -(C * B.barrier p) := by
      dsimp [term]
      ring
    rw [hterm_eq]
    linarith
  have hVv : ∀ p ∈ V ∩ Ω, v p = u₀ p := by
    intro p hp
    by_cases hpD : p ∈ D
    · have hle := hVterm_le p ⟨hp.1, hpD⟩
      simp [v, hpD, max_eq_left hle]
    · simp [v, hpD]
  -- Upper semicontinuity of the glued function.
  have hv_usc_D : UpperSemicontinuousOn v D := by
    intro p hp y hy
    have hvp : v p = max (u₀ p) (term p) := by simp [v, hp]
    rw [hvp] at hy
    have hu_lt : u₀ p < y := lt_of_le_of_lt (le_max_left _ _) hy
    have ht_lt : term p < y := lt_of_le_of_lt (le_max_right _ _) hy
    have hu_ev := (hu₀_charts.1.mono (fun q hq => hDsubU hq)) p hp y hu_lt
    have ht_ev := hterm_charts.1 p hp y ht_lt
    filter_upwards [hu_ev, ht_ev, self_mem_nhdsWithin] with q hq1 hq2 hqD
    have hvq : v q = max (u₀ q) (term q) := by simp [v, hqD]
    rw [hvq]
    exact max_lt hq1 hq2
  have hv_usc_O : UpperSemicontinuousOn v (V ∩ U) := by
    intro p hp y hy
    have hpΩ : p ∈ Ω := hp.2.1
    have hpEq : v p = u₀ p := hVv p ⟨hp.1, hpΩ⟩
    have hy' : u₀ p < y := by rwa [hpEq] at hy
    have hu_ev := (hu₀_charts.1.mono (fun q hq => hq.2)) p hp y hy'
    filter_upwards [hu_ev, self_mem_nhdsWithin] with q hq hqO
    rw [hVv q ⟨hqO.1, hqO.2.1⟩]
    exact hq
  have hv_usc_O2 : UpperSemicontinuousOn v (U \ closure D) := by
    intro p hp y hy
    have hnotD : p ∉ D := fun hD => hp.2 (subset_closure hD)
    have hpEq : v p = u₀ p := by simp [v, hnotD]
    have hy' : u₀ p < y := by rwa [hpEq] at hy
    have hu_ev := (hu₀_charts.1.mono (fun q hq => hq.1)) p hp y hy'
    filter_upwards [hu_ev, self_mem_nhdsWithin] with q hq hqO
    have hqnotD : q ∉ D := fun hD => hqO.2 (subset_closure hD)
    have hqEq : v q = u₀ q := by simp [v, hqnotD]
    rw [hqEq]
    exact hq
  have hv_usc_U : UpperSemicontinuousOn v U := by
    apply UpperSemicontinuousOn.of_local
    intro p hp
    by_cases hpD : p ∈ D
    · exact ⟨D, hDopen, hpD, hDsubU, hv_usc_D⟩
    · by_cases hpcl : p ∈ closure D
      · have hpV : p ∈ V := by
          apply hfront_sub_V
          refine ⟨?_, ?_⟩
          · have hpclN : p ∈ closure B.nhd :=
              closure_mono (fun x hx => hx.1) hpcl
            have hpnotN : p ∉ B.nhd := by
              intro hpN
              exact hpD ⟨hpN, hp.1⟩
            rw [B.isOpen_nhd.frontier_eq]
            exact ⟨hpclN, hpnotN⟩
          · exact subset_closure hp.1
        exact ⟨V ∩ U, hVopen.inter hUopen, ⟨hpV, hp⟩,
          fun q hq => hq.2, hv_usc_O⟩
      · exact ⟨U \ closure D, hUopen.sdiff isClosed_closure, ⟨hp, hpcl⟩,
          fun q hq => hq.1, hv_usc_O2⟩
  -- Local planar subharmonicity of the glued function in each canonical chart.
  have hv_planar : ∀ p ∈ U, ∀ R > 0,
      Metric.closedBall (extChartAt 𝓘(ℂ) p p) R ⊆ (extChartAt 𝓘(ℂ) p).target →
      perronChartDisk p R ⊆ U →
      SubharmonicOnPlanar (Metric.ball (extChartAt 𝓘(ℂ) p p) R)
        (fun w => v ((extChartAt 𝓘(ℂ) p).symm w)) := by
    intro p hpU R hR hclosed hsub
    let ep := extChartAt 𝓘(ℂ) p
    have hu0_plan : SubharmonicOnPlanar (Metric.ball (ep p) R)
        (fun w => u₀ (ep.symm w)) := hu₀_charts.2 p hpU R hR hclosed hsub
    apply SubharmonicOnPlanar.of_local Metric.isOpen_ball
    intro z hz
    have hzT : z ∈ ep.target := hclosed (Metric.ball_subset_closedBall hz)
    have hqU : ep.symm z ∈ U := hsub (extChartAt_symm_mem_perronChartDisk hclosed hz)
    have hqΩ : ep.symm z ∈ Ω := hqU.1
    set q : X := ep.symm z with hqdef
    have hcont_symm : ContinuousAt ep.symm z :=
      (continuousOn_extChartAt_symm p).continuousAt
        ((isOpen_extChartAt_target (I := 𝓘(ℂ)) p).mem_nhds hzT)
    obtain ⟨ρ1, hρ1, hρ1sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz
    by_cases hqD : q ∈ D
    · obtain ⟨ρ2, hρ2, hρ2sub⟩ := Metric.mem_nhds_iff.mp
        (hcont_symm.preimage_mem_nhds (hDopen.mem_nhds hqD))
      obtain ⟨δb, hδb, _hballTb, hplan_b⟩ :=
        B.neg_harmonic.planar_subharmonic_at p hzT hqD
      let δ : ℝ := min (min ρ1 ρ2) δb
      have hδ : 0 < δ := lt_min (lt_min hρ1 hρ2) hδb
      have hδ1 : δ ≤ ρ1 := (min_le_left _ _).trans (min_le_left _ _)
      have hδ2 : δ ≤ ρ2 := (min_le_left _ _).trans (min_le_right _ _)
      have hδb' : δ ≤ δb := min_le_right _ _
      have hu_plan_local : SubharmonicOnPlanar (Metric.ball z δ)
          (fun w => u₀ (ep.symm w)) := by
        refine hu0_plan.mono ?_ Metric.isOpen_ball
        intro w hw
        exact hρ1sub (Metric.ball_subset_ball hδ1 hw)
      have hb_plan_local : SubharmonicOnPlanar (Metric.ball z δ)
          (fun w => -B.barrier (ep.symm w)) :=
        hplan_b.mono (Metric.ball_subset_ball hδb') Metric.isOpen_ball
      have ht_plan_local : SubharmonicOnPlanar (Metric.ball z δ)
          (fun w => term (ep.symm w)) := hb_plan_local.const_smul hCnonneg
      have hmax_plan : SubharmonicOnPlanar (Metric.ball z δ)
          (fun w => max (u₀ (ep.symm w)) (term (ep.symm w))) :=
        hu_plan_local.max ht_plan_local
      have hcongr : ∀ w ∈ Metric.ball z δ,
          max (u₀ (ep.symm w)) (term (ep.symm w)) = v (ep.symm w) := by
        intro w hw
        have hwD : ep.symm w ∈ D := hρ2sub (Metric.ball_subset_ball hδ2 hw)
        simp [v, hwD]
      refine ⟨δ, hδ, ?_, hmax_plan.congr hcongr⟩
      intro w hw
      exact hρ1sub (Metric.ball_subset_ball hδ1 hw)
    · by_cases hqcl : q ∈ closure D
      · have hqV : q ∈ V := by
          apply hfront_sub_V
          refine ⟨?_, ?_⟩
          · have hqclN : q ∈ closure B.nhd :=
              closure_mono (fun x hx => hx.1) hqcl
            have hqnotN : q ∉ B.nhd := by
              intro hqN
              exact hqD ⟨hqN, hqΩ⟩
            rw [B.isOpen_nhd.frontier_eq]
            exact ⟨hqclN, hqnotN⟩
          · exact subset_closure hqΩ
        obtain ⟨ρ2, hρ2, hρ2sub⟩ := Metric.mem_nhds_iff.mp
          (hcont_symm.preimage_mem_nhds (hVopen.mem_nhds hqV))
        let δ : ℝ := min ρ1 ρ2
        have hδ : 0 < δ := lt_min hρ1 hρ2
        have hδ1 : δ ≤ ρ1 := min_le_left _ _
        have hδ2 : δ ≤ ρ2 := min_le_right _ _
        have hu_plan_local : SubharmonicOnPlanar (Metric.ball z δ)
            (fun w => u₀ (ep.symm w)) := by
          refine hu0_plan.mono ?_ Metric.isOpen_ball
          intro w hw
          exact hρ1sub (Metric.ball_subset_ball hδ1 hw)
        have hcongr : ∀ w ∈ Metric.ball z δ,
            u₀ (ep.symm w) = v (ep.symm w) := by
          intro w hw
          have hwV : ep.symm w ∈ V := hρ2sub (Metric.ball_subset_ball hδ2 hw)
          have hwB : w ∈ Metric.ball (ep p) R := hρ1sub (Metric.ball_subset_ball hδ1 hw)
          have hwΩ : ep.symm w ∈ Ω :=
            (hsub (extChartAt_symm_mem_perronChartDisk hclosed hwB)).1
          exact (hVv (ep.symm w) ⟨hwV, hwΩ⟩).symm
        refine ⟨δ, hδ, ?_, hu_plan_local.congr hcongr⟩
        intro w hw
        exact hρ1sub (Metric.ball_subset_ball hδ1 hw)
      · obtain ⟨ρ2, hρ2, hρ2sub⟩ := Metric.mem_nhds_iff.mp
          (hcont_symm.preimage_mem_nhds
            (isClosed_closure.isOpen_compl.mem_nhds hqcl))
        let δ : ℝ := min ρ1 ρ2
        have hδ : 0 < δ := lt_min hρ1 hρ2
        have hδ1 : δ ≤ ρ1 := min_le_left _ _
        have hδ2 : δ ≤ ρ2 := min_le_right _ _
        have hu_plan_local : SubharmonicOnPlanar (Metric.ball z δ)
            (fun w => u₀ (ep.symm w)) := by
          refine hu0_plan.mono ?_ Metric.isOpen_ball
          intro w hw
          exact hρ1sub (Metric.ball_subset_ball hδ1 hw)
        have hcongr : ∀ w ∈ Metric.ball z δ,
            u₀ (ep.symm w) = v (ep.symm w) := by
          intro w hw
          have hwnotcl : ep.symm w ∉ closure D := hρ2sub (Metric.ball_subset_ball hδ2 hw)
          have hwnotD : ep.symm w ∉ D := fun hD => hwnotcl (subset_closure hD)
          simp [v, hwnotD]
        refine ⟨δ, hδ, ?_, hu_plan_local.congr hcongr⟩
        intro w hw
        exact hρ1sub (Metric.ball_subset_ball hδ1 hw)
  have hv_charts : SubharmonicOnCharts U v := ⟨hv_usc_U, hv_planar⟩
  have hv_sub : SubharmonicOn U v := hv_charts.toSubharmonicOn hUopen
  have hv_mem : v ∈ GreenFamily Ω p₀ r₀ := by
    refine ⟨hv_sub, hv_charts, ?_, ?_, ?_⟩
    · intro p hp
      by_cases hpD : p ∈ D
      · have hvp : v p = max (u₀ p) (term p) := by simp [v, hpD]
        rw [hvp]
        refine max_le (GreenFamily.le_zero hu₀G (hDsubU hpD)) ?_
        have hb_nonneg : 0 ≤ B.barrier p :=
          B.nonneg_on p ⟨subset_closure hpD.1, subset_closure hpD.2⟩
        dsimp [term]
        nlinarith
      · simp [v, hpD, GreenFamily.le_zero hu₀G hp]
    · intro p hpΩ
      have hpnotD : p ∉ D := fun hD => hpΩ hD.2
      simp [v, hpnotD, GreenFamily.vanishing hu₀G hpΩ]
    · intro p hpPole
      have hpnotD : p ∉ D := by
        intro hD
        exact hB_disj p hpPole.1 hD.1
      have hv_eq : v p = u₀ p := by simp [v, hpnotD]
      rw [hv_eq]
      exact GreenFamily.pole_bound hu₀G hpPole
  have hD_le : ∀ p ∈ D, greenFunction Ω p₀ r₀ p ≤ C * B.barrier p := by
    intro p hpD
    have hpU : p ∈ U := hDsubU hpD
    have hv_ge : -C * B.barrier p ≤ v p := by
      have hvp : v p = max (u₀ p) (term p) := by simp [v, hpD]
      rw [hvp]
      have hterm_eq : term p = C * (-B.barrier p) := rfl
      rw [hterm_eq]
      have hmax : C * (-B.barrier p) ≤ max (u₀ p) (C * (-B.barrier p)) :=
        le_max_right _ _
      linarith
    have hGle := greenFunction_le_neg_of_mem hΩ hv_mem (p := p) hpU
    linarith
  -- The barrier tends to zero at `q`, and `0 ≤ G ≤ C * barrier` on `nhd ∩ Ω`.
  have hb_tend : Tendsto B.barrier (𝓝[Ω] q) (𝓝 0) := by
    have hqM : q ∈ closure B.nhd ∩ closure Ω :=
      ⟨subset_closure B.mem_nhd, frontier_subset_closure hq⟩
    have hM0 : Tendsto B.barrier (𝓝[closure B.nhd ∩ closure Ω] q) (𝓝 0) := by
      have hwithin : Tendsto B.barrier (𝓝[closure B.nhd ∩ closure Ω] q)
          (𝓝 (B.barrier q)) :=
        (B.continuousOn.continuousWithinAt hqM).tendsto
      simpa [B.barrier_self] using hwithin
    have hM_nhds : (closure B.nhd ∩ closure Ω) ∈ 𝓝[Ω] q := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (Filter.mem_of_superset (B.isOpen_nhd.mem_nhds B.mem_nhd) subset_closure),
        self_mem_nhdsWithin] with p hpN hpΩ
      exact ⟨hpN, subset_closure hpΩ⟩
    have hsub : 𝓝[Ω] q ≤ 𝓝[closure B.nhd ∩ closure Ω] q :=
      nhdsWithin_le_iff.mpr hM_nhds
    exact hM0.mono_left hsub
  have hright : Tendsto (fun p => C * B.barrier p) (𝓝[Ω] q) (𝓝 0) := by
    have h := hb_tend.const_mul C
    simpa using h
  have hqne : q ≠ p₀ := by
    intro h
    apply hp₀not
    rw [← h]
    exact subset_closure B.mem_nhd
  have hev_ne : ∀ᶠ p in 𝓝[Ω] q, p ≠ p₀ := by
    have hmem : ({p₀}ᶜ : Set X) ∈ 𝓝 q :=
      isOpen_compl_singleton.mem_nhds (by simpa using hqne)
    exact eventually_nhdsWithin_of_eventually_nhds hmem
  have hev_D : ∀ᶠ p in 𝓝[Ω] q, p ∈ D := by
    have hnhd : B.nhd ∈ 𝓝 q := B.isOpen_nhd.mem_nhds B.mem_nhd
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hnhd,
      self_mem_nhdsWithin] with p hpN hpΩ
    exact ⟨hpN, hpΩ⟩
  have hge : ∀ᶠ p in 𝓝[Ω] q, 0 ≤ greenFunction Ω p₀ r₀ p := by
    filter_upwards [self_mem_nhdsWithin, hev_ne] with p hpΩ hpne
    exact greenFunction_nonneg hne ⟨hpΩ, by simpa using hpne⟩
  have hle : ∀ᶠ p in 𝓝[Ω] q,
      greenFunction Ω p₀ r₀ p ≤ C * B.barrier p := by
    filter_upwards [hev_D] with p hpD
    exact hD_le p hpD
  have hzero : Tendsto (fun _ : X => (0 : ℝ)) (𝓝[Ω] q) (𝓝 0) :=
    tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hright hge hle

/-! ## Explicit Green-family witness on a chart disk -/

/-- Continuity/harmonicity of the positive logarithmic term on the punctured canonical
chart disk. -/
lemma subharmonicOnCharts_poleHarm_sub {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {p₀ : X} {r₀ : ℝ}
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target) :
    SubharmonicOnCharts (perronChartDisk p₀ r₀ \ {p₀})
      (fun p => poleHarm p₀ p - Real.log r₀) := by
  classical
  set e₀ := extChartAt 𝓘(ℂ) p₀ with he₀
  set c₀ := e₀ p₀ with hc₀
  have hsrc₀ : perronChartDisk p₀ r₀ ⊆ e₀.source := perronChartDisk_subset_source p₀ r₀
  have hp₀not : p₀ ∉ perronChartDisk p₀ r₀ \ {p₀} := by simp
  have hsrcU : perronChartDisk p₀ r₀ \ {p₀} ⊆ e₀.source :=
    fun p hp => hsrc₀ hp.1
  have hcont : ContinuousOn (fun p => poleHarm p₀ p - Real.log r₀)
      (perronChartDisk p₀ r₀ \ {p₀}) :=
    (continuousOn_poleHarm hsrcU hp₀not).sub continuousOn_const
  constructor
  · exact hcont.upperSemicontinuousOn
  · intro p hp R hR hclosedp hsubp
    set ep := extChartAt 𝓘(ℂ) p with hep
    let φ : ℂ → ℂ := fun q => e₀ (ep.symm q)
    have hφdiff : DifferentiableOn ℂ φ (Metric.ball (ep p) R) := by
      intro q hq
      have hqt : q ∈ ep.target := hclosedp (Metric.ball_subset_closedBall hq)
      have hqs : ep.symm q ∈ perronChartDisk p R :=
        extChartAt_symm_mem_perronChartDisk hclosedp hq
      have hqsrc : ep.symm q ∈ e₀.source := hsrc₀ (hsubp hqs).1
      exact (differentiableAt_extChartAt_comp_symm p₀ p hqt hqsrc).differentiableWithinAt
    have hφmaps : MapsTo φ (Metric.ball (ep p) R) ({c₀}ᶜ) := by
      intro q hq
      have hqs : ep.symm q ∈ perronChartDisk p R :=
        extChartAt_symm_mem_perronChartDisk hclosedp hq
      have hmemU := hsubp hqs
      have hqsrc : ep.symm q ∈ e₀.source := hsrc₀ hmemU.1
      have hqne : ep.symm q ≠ p₀ := fun h => hmemU.2 (by simp [h])
      intro hzero
      have heq : e₀ (ep.symm q) = e₀ p₀ := hzero
      have := congrArg e₀.symm heq
      rw [e₀.left_inv hqsrc, extChartAt_to_inv] at this
      exact hqne this
    have hlogharm : InnerProductSpace.HarmonicOnNhd
        (fun w : ℂ => Real.log ‖w - c₀‖) ({c₀}ᶜ) :=
      harmonicOnNhd_log_norm_sub isOpen_compl_singleton (by simp)
    have hcomp : InnerProductSpace.HarmonicOnNhd
        (fun q => Real.log ‖φ q - c₀‖) (Metric.ball (ep p) R) :=
      harmonicOnNhd_comp_differentiableOn Metric.isOpen_ball isOpen_compl_singleton
        hlogharm hφdiff hφmaps
    have hcomp' : InnerProductSpace.HarmonicOnNhd
        (fun q => Real.log ‖φ q - c₀‖ - Real.log r₀) (Metric.ball (ep p) R) :=
      hcomp.sub (InnerProductSpace.harmonicOnNhd_const (Real.log r₀))
    have hfun : (fun q => poleHarm p₀ (ep.symm q) - Real.log r₀) =
        (fun q => Real.log ‖φ q - c₀‖ - Real.log r₀) := by
      funext q
      rfl
    rw [hfun]
    exact HarmonicOnNhd.subharmonicOnPlanar Metric.isOpen_ball hcomp'

/-- The explicit Green-family witness on a canonical chart disk: the family is nonempty
and satisfies the lower pole bound.  This confirms the sign convention of
`GreenPotential.lean` (the witness is `poleHarm - log r₀`, nonpositive and blowing up to
`-∞` at the pole). -/
theorem greenFamilyLowerPoleBound_perronChartDisk
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target) :
    GreenFamilyLowerPoleBound (perronChartDisk p₀ r₀) p₀ r₀ := by
  classical
  let Ω : Set X := perronChartDisk p₀ r₀
  let U : Set X := Ω \ {p₀}
  have hUopen : IsOpen U := (isOpen_perronChartDisk p₀ r₀).sdiff isClosed_singleton
  let u : X → ℝ := fun p => if p ∈ Ω then poleHarm p₀ p - Real.log r₀ else 0
  have hEq : ∀ p ∈ U, u p = poleHarm p₀ p - Real.log r₀ := by
    intro p hp
    simp [u, hp.1]
  have hcharts : SubharmonicOnCharts U u :=
    (subharmonicOnCharts_poleHarm_sub (p₀ := p₀) (r₀ := r₀) hclosed).congr
      (fun p hp => (hEq p hp).symm)
  have hsub : SubharmonicOn U u := hcharts.toSubharmonicOn hUopen
  have hu_mem : u ∈ GreenFamily Ω p₀ r₀ := by
    refine ⟨hsub, hcharts, ?_, ?_, ?_⟩
    · intro p hp
      have hmem : p ∈ Ω := hp.1
      have hpne : p ≠ p₀ := by
        intro h; exact hp.2 (by simp [h])
      have hdist : ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ < r₀ := by
        have hd : dist (extChartAt 𝓘(ℂ) p₀ p) (extChartAt 𝓘(ℂ) p₀ p₀) < r₀ :=
          Metric.mem_ball.mp hmem.2
        rwa [dist_eq_norm] at hd
      have hpos : 0 < ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ := by
        apply norm_pos_iff.mpr
        intro hzero
        have heq : extChartAt 𝓘(ℂ) p₀ p = extChartAt 𝓘(ℂ) p₀ p₀ := sub_eq_zero.mp hzero
        have hsrc : p ∈ (extChartAt 𝓘(ℂ) p₀).source := hmem.1
        have hleft := (extChartAt 𝓘(ℂ) p₀).left_inv hsrc
        have hval := congrArg (extChartAt 𝓘(ℂ) p₀).symm heq
        rw [hleft, extChartAt_to_inv] at hval
        exact hpne hval
      have hloglt : Real.log ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ <
          Real.log r₀ := Real.log_lt_log hpos hdist
      rw [hEq p hp]
      change Real.log ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ -
        Real.log r₀ ≤ 0
      linarith
    · intro p hp
      simp [u, hp]
    · intro p hp
      have hmem : p ∈ Ω := hp.1
      rw [hEq p hp]
      change Real.log ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ -
        Real.log r₀ -
        Real.log ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ ≤ -Real.log r₀
      linarith
  refine ⟨u, hu_mem, Real.log r₀, ?_⟩
  intro p hp
  rw [hEq p hp]
  change Real.log ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ -
    Real.log r₀ ≤ Real.log ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ -
    Real.log r₀
  exact le_rfl

/-! ## Exterior-disk barrier instances -/

/-- A canonical chart-disk barrier built from an exterior disk in the chart at `q`.

In the shifted canonical coordinate `z = e_q p - e_q q`, an open exterior disk
`B(a, ρ)` with `‖a‖ = ρ` touches the origin and is disjoint from `closure Ω ∩ nhd`.
Halving it and using `barrier p = log ‖z - a/2‖ - log (ρ/2)` gives a harmonic
(superharmonic-positive) barrier with the required frontier lower bound. -/
noncomputable def frontierBarrier_of_exteriorDisk
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {Ω : Set X} (hΩ : IsOpen Ω) {q : X} {a : ℂ} {ρ δ : ℝ}
    (hρ : 0 < ρ) (hnorm : ‖a‖ = ρ)
    (hδ : 0 < δ) (hδlt : δ < ρ / 2)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ ⊆
      (extChartAt 𝓘(ℂ) q).target)
    (hgeom : ∀ p ∈ closure (perronChartDisk q δ) ∩ closure Ω,
      ρ ≤ ‖extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q - a‖) :
    FrontierBarrier Ω q := by
  classical
  set e := extChartAt 𝓘(ℂ) q with he
  set c := e q with hc
  let nhd : Set X := perronChartDisk q δ
  let center : ℂ := c + a / 2
  let β : X → ℝ := fun p => Real.log ‖e p - center‖ - Real.log (ρ / 2)
  have hnhdopen : IsOpen nhd := isOpen_perronChartDisk q δ
  have hqnhd : q ∈ nhd := center_mem_perronChartDisk hδ
  have hnhd_sub_source : nhd ⊆ e.source := perronChartDisk_subset_source q δ
  have hcl_sub : closure nhd ⊆ e.symm '' Metric.closedBall c δ :=
    closure_chartDisk_subset_image_closedBall hδ hclosed
  have hcl_norm_le : ∀ p ∈ closure nhd, ‖e p - c‖ ≤ δ := by
    intro p hp
    rcases hcl_sub hp with ⟨w, hw, rfl⟩
    have hwt : w ∈ e.target := hclosed hw
    rw [e.right_inv hwt]
    have hd : dist w c ≤ δ := Metric.mem_closedBall.mp hw
    rwa [dist_eq_norm] at hd
  have hcl_norm_lt : ∀ p ∈ closure nhd, ‖e p - c‖ < ρ / 2 := by
    intro p hp
    exact lt_of_le_of_lt (hcl_norm_le p hp) hδlt
  have hnhd_compact : IsCompact (closure nhd) := by
    have himg : IsCompact (e.symm '' Metric.closedBall c δ) := by
      exact (isCompact_closedBall c δ).image_of_continuousOn
        ((continuousOn_extChartAt_symm q).mono hclosed)
    exact himg.of_isClosed_subset isClosed_closure hcl_sub
  have hcenter_not_ball : center ∉ Metric.ball c δ := by
    intro hmem
    have hd : dist center c < δ := Metric.mem_ball.mp hmem
    have hcenter_dist : dist center c = ρ / 2 := by
      dsimp [center]
      rw [dist_eq_norm]
      have : c + a / 2 - c = a / 2 := by ring
      rw [this, norm_div, hnorm]
      norm_num
    linarith
  have hbar_cont : ContinuousOn β (closure nhd) := by
    have he_cont : ContinuousOn (fun p => e p) (closure nhd) :=
      (continuousOn_extChartAt q).mono (hcl_sub.trans (by
        rintro _ ⟨w, hw, rfl⟩; exact e.map_target (hclosed hw)))
    have hsub_cont : ContinuousOn (fun p => e p - center) (closure nhd) :=
      he_cont.sub continuousOn_const
    have hnz : ∀ p ∈ closure nhd, ‖e p - center‖ ≠ 0 := by
      intro p hp hzero
      have hcenter_eq : e p = center := sub_eq_zero.mp (norm_eq_zero.mp hzero)
      have heq : e p - c = a / 2 := by
        dsimp [center] at hcenter_eq
        rw [hcenter_eq]
        ring
      have hnorm_eq : ‖e p - c‖ = ρ / 2 := by
        rw [heq, norm_div, hnorm]
        norm_num
      linarith [hcl_norm_lt p hp]
    have hnorm_cont : ContinuousOn (fun p => ‖e p - center‖) (closure nhd) :=
      hsub_cont.norm
    have hlog_cont : ContinuousOn (fun p => Real.log ‖e p - center‖) (closure nhd) :=
      hnorm_cont.log (fun p hp => hnz p hp)
    exact hlog_cont.sub continuousOn_const
  have hbar_self : β q = 0 := by
    have hnormq : ‖e q - center‖ = ρ / 2 := by
      have heq : e q - center = -(a / 2) := by
        dsimp [center]
        rw [← hc]
        ring
      rw [heq, norm_neg, norm_div, hnorm]
      norm_num
    dsimp [β]
    rw [hnormq]
    exact sub_self _
  have hbar_nonneg : ∀ p ∈ closure nhd ∩ closure Ω, 0 ≤ β p := by
    intro p hp
    have hgeom_p : ρ ≤ ‖e p - c - a‖ := hgeom p hp
    have hhalf : ‖a / 2‖ = ρ / 2 := by
      rw [norm_div, hnorm]; norm_num
    have htri : ‖e p - c - a‖ ≤ ‖e p - center‖ + ‖a / 2‖ := by
      have heq : e p - c - a = (e p - center) - a / 2 := by
        dsimp [center]; ring
      rw [heq]
      simpa [sub_eq_add_neg] using norm_add_le (e p - center) (-(a / 2))
    have hge : ρ / 2 ≤ ‖e p - center‖ := by linarith
    dsimp [β]
    have hpos : 0 < ρ / 2 := half_pos hρ
    have hlog : Real.log (ρ / 2) ≤ Real.log ‖e p - center‖ :=
      Real.log_le_log hpos hge
    linarith
  have hbar_pos_frontier : ∃ c₀ > 0, ∀ p ∈ frontier nhd ∩ closure Ω, c₀ ≤ β p := by
    have hboundary_sphere : ∀ p ∈ frontier nhd, ‖e p - c‖ = δ := by
      intro p hp
      have hpcl : p ∈ closure nhd := frontier_subset_closure hp
      have hpnot : p ∉ nhd := by
        have hp' := hp
        rw [hnhdopen.frontier_eq] at hp'
        exact hp'.2
      have hpsrc : p ∈ e.source := by
        rcases hcl_sub hpcl with ⟨w, hw, hpe⟩
        rw [← hpe]
        exact e.map_target (hclosed hw)
      have hle : ‖e p - c‖ ≤ δ := hcl_norm_le p hpcl
      have hnotlt : ¬ ‖e p - c‖ < δ := by
        intro hlt
        apply hpnot
        refine ⟨hpsrc, ?_⟩
        change e p ∈ Metric.ball c δ
        rw [Metric.mem_ball, dist_eq_norm]
        exact hlt
      exact le_antisymm hle (le_of_not_gt hnotlt)
    -- Strict positivity on the compact barrier frontier, then compactness.
    have hstrict : ∀ p ∈ frontier nhd ∩ closure Ω, 0 < β p := by
      intro p hp
      have hsphere := hboundary_sphere p hp.1
      have hgeom_p : ρ ≤ ‖e p - c - a‖ := hgeom p (⟨frontier_subset_closure hp.1, hp.2⟩)
      have hnorm_a : ‖a‖ = ρ := hnorm
      have hhalf : ‖a / 2‖ = ρ / 2 := by rw [norm_div, hnorm]; norm_num
      have hsq1 : ‖e p - c - a‖ ^ 2 = ‖e p - c‖ ^ 2 - 2 * ⟪e p - c, a⟫_ℝ + ‖a‖ ^ 2 := by
        simpa using norm_sub_sq_real (e p - c) a
      have hsq2 : ‖e p - c - a / 2‖ ^ 2 =
          ‖e p - c‖ ^ 2 - 2 * ⟪e p - c, a / 2⟫_ℝ + ‖a / 2‖ ^ 2 := by
        simpa using norm_sub_sq_real (e p - c) (a / 2)
      have hinner : ⟪e p - c, a / 2⟫_ℝ = (1 / 2 : ℝ) * ⟪e p - c, a⟫_ℝ := by
        have hhalf_eq : a / 2 = (1 / 2 : ℝ) • a := by
          rw [Complex.real_smul]
          push_cast
          ring
        rw [hhalf_eq, inner_smul_right]
      have hsq_lower : (ρ / 2) ^ 2 + δ ^ 2 / 2 ≤ ‖e p - c - a / 2‖ ^ 2 := by
        have hsq_geom : ρ ^ 2 ≤ ‖e p - c - a‖ ^ 2 := by
          nlinarith [hgeom_p, norm_nonneg (e p - c - a), hρ]
        nlinarith [hsq_geom, hsq1, hsq2, hinner, hsphere, hnorm_a, hρ]
      have hposnorm : 0 < ‖e p - c - a / 2‖ := by
        have hpossq : 0 < ‖e p - c - a / 2‖ ^ 2 := by
          nlinarith [hsq_lower, sq_pos_of_pos (half_pos hρ), sq_pos_of_pos hδ]
        by_contra hnot
        have hzero : ‖e p - c - a / 2‖ = 0 :=
          le_antisymm (le_of_not_gt hnot) (norm_nonneg _)
        rw [hzero] at hpossq
        norm_num at hpossq
      have hcenter_eq : e p - center = e p - c - a / 2 := by dsimp [center]; ring
      dsimp [β]
      rw [hcenter_eq]
      have hlogpos : 0 < Real.log ‖e p - c - a / 2‖ - Real.log (ρ / 2) := by
        have hhalfpos : 0 < ρ / 2 := half_pos hρ
        have hmul : ρ / 2 < ‖e p - c - a / 2‖ := by
          have hsq_gt : (ρ / 2) ^ 2 < ‖e p - c - a / 2‖ ^ 2 := by
            nlinarith [hsq_lower, sq_pos_of_pos hδ]
          nlinarith [hsq_gt, norm_nonneg (e p - c - a / 2), half_pos hρ]
        exact sub_pos.mpr (Real.log_lt_log hhalfpos hmul)
      linarith
    -- Compactness of the frontier set gives a uniform positive lower bound.
    let K : Set X := frontier nhd ∩ closure Ω
    have hKcompact : IsCompact K := by
      have hfront_compact : IsCompact (frontier nhd) :=
        hnhd_compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
      exact hfront_compact.of_isClosed_subset (isClosed_frontier.inter isClosed_closure)
        (fun x hx => hx.1)
    have hcontK : ContinuousOn β K :=
      hbar_cont.mono (fun x hx => frontier_subset_closure hx.1)
    by_cases hKempty : K = ∅
    · refine ⟨1, by norm_num, ?_⟩
      intro p hp
      have hpK : p ∈ K := hp
      rw [hKempty] at hpK
      exact hpK.elim
    · have hKne' : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKempty
      obtain ⟨pmin, hpminK, hpmin⟩ :=
        hKcompact.exists_isMinOn hKne' hcontK
      exact ⟨β pmin, hstrict pmin hpminK, fun p hp => hpmin hp⟩
  have hneg_harm : HarmonicOnCharts (nhd ∩ Ω) (fun p => -β p) := by
    intro p hp
    have hUopen : IsOpen (nhd ∩ Ω) := hnhdopen.inter hΩ
    obtain ⟨R, hR, hclosedR, hsubR⟩ :=
      exists_perronRadius_disk_subset p (nhd ∩ Ω) hUopen hp
    set ep := extChartAt 𝓘(ℂ) p with hep
    let φ : ℂ → ℂ := fun w => e (ep.symm w)
    let g : ℂ → ℝ := fun v => -(Real.log ‖v - center‖ - Real.log (ρ / 2))
    have hlogharm : InnerProductSpace.HarmonicOnNhd
        (fun v : ℂ => Real.log ‖v - center‖) (Metric.ball c δ) :=
      harmonicOnNhd_log_norm_sub Metric.isOpen_ball hcenter_not_ball
    have hg : InnerProductSpace.HarmonicOnNhd g (Metric.ball c δ) := by
      have h1 : InnerProductSpace.HarmonicOnNhd
          (fun v : ℂ => Real.log ‖v - center‖ - Real.log (ρ / 2)) (Metric.ball c δ) :=
        hlogharm.sub (InnerProductSpace.harmonicOnNhd_const (Real.log (ρ / 2)))
      have hneg := h1.neg
      have hg_eq : (-(fun v : ℂ => Real.log ‖v - center‖ - Real.log (ρ / 2))) = g := by
        funext v
        rfl
      rwa [hg_eq] at hneg
    have hφdiff : DifferentiableOn ℂ φ (Metric.ball (ep p) R) := by
      intro w hw
      have hwT : w ∈ ep.target := hclosedR (Metric.ball_subset_closedBall hw)
      have hmem : ep.symm w ∈ nhd ∩ Ω :=
        hsubR (extChartAt_symm_mem_perronChartDisk hclosedR hw)
      have hsrcq : ep.symm w ∈ e.source := hnhd_sub_source hmem.1
      exact (differentiableAt_extChartAt_comp_symm q p hwT hsrcq).differentiableWithinAt
    have hφmap : MapsTo φ (Metric.ball (ep p) R) (Metric.ball c δ) := by
      intro w hw
      have hmem : ep.symm w ∈ nhd ∩ Ω :=
        hsubR (extChartAt_symm_mem_perronChartDisk hclosedR hw)
      exact hmem.1.2
    have hcomp := harmonicOnNhd_comp_differentiableOn Metric.isOpen_ball Metric.isOpen_ball
      hg hφdiff hφmap
    refine ⟨R, hR, hclosedR, hsubR, ?_⟩
    simpa [g, φ, β, center] using hcomp
  exact
  { nhd := nhd
    isOpen_nhd := hnhdopen
    mem_nhd := hqnhd
    isCompact_closure_nhd := hnhd_compact
    barrier := β
    continuousOn := hbar_cont.mono Set.inter_subset_left
    barrier_self := hbar_self
    nonneg_on := hbar_nonneg
    pos_on_frontier := hbar_pos_frontier
    neg_harmonic := hneg_harm }

/-! ## Slit-plane (corner) barrier instances -/

/-- The real part of the principal quarter root on the slit plane. -/
noncomputable def slitQuarterBarrier (z : ℂ) : ℝ :=
  (z ^ (((1 : ℝ) / 4 : ℝ) : ℂ)).re

lemma slitQuarterBarrier_zero : slitQuarterBarrier 0 = 0 := by
  dsimp [slitQuarterBarrier]
  rw [show (0 : ℂ) ^ (((1 : ℝ) / 4 : ℝ) : ℂ) = 0 from
    Complex.zero_cpow (by norm_num)]
  simp

lemma slitQuarterBarrier_nonneg {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 ≤ slitQuarterBarrier z := by
  have hzarg : |z.arg| < Real.pi := by
    have hnot : z.arg ≠ Real.pi := (Complex.mem_slitPlane_iff_arg.mp hz).1
    have hle : z.arg ≤ Real.pi := Complex.arg_le_pi z
    have hgt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
    rw [abs_lt]
    exact ⟨hgt, lt_of_le_of_ne hle hnot⟩
  dsimp [slitQuarterBarrier]
  rw [Complex.cpow_ofReal_re]
  apply mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _)
  apply Real.cos_nonneg_of_mem_Icc
  have hlow : -Real.pi < z.arg := (abs_lt.mp hzarg).1
  have hup : z.arg < Real.pi := (abs_lt.mp hzarg).2
  constructor <;> nlinarith [hlow, hup, Real.pi_pos]

lemma slitQuarterBarrier_lower {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    (Real.sqrt 2 / 2) * ‖z‖ ^ ((1 : ℝ) / 4 : ℝ) ≤ slitQuarterBarrier z := by
  have hzarg : |z.arg| < Real.pi := by
    have hnot : z.arg ≠ Real.pi := (Complex.mem_slitPlane_iff_arg.mp hz).1
    have hle : z.arg ≤ Real.pi := Complex.arg_le_pi z
    have hgt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
    rw [abs_lt]
    exact ⟨hgt, lt_of_le_of_ne hle hnot⟩
  have harg_abs : |z.arg * ((1 : ℝ) / 4)| ≤ Real.pi / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (1 / 4 : ℝ))]
    nlinarith [hzarg]
  have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos (z.arg * ((1 : ℝ) / 4)) := by
    have h1 : Real.cos (|z.arg * ((1 : ℝ) / 4)|) ≥ Real.cos (Real.pi / 4) := by
      apply Real.cos_le_cos_of_nonneg_of_le_pi
      · positivity
      · nlinarith [Real.pi_pos]
      · exact harg_abs
    have h2 : Real.cos (z.arg * ((1 : ℝ) / 4)) = Real.cos (|z.arg * ((1 : ℝ) / 4)|) := by
      rw [Real.cos_abs]
    rw [Real.cos_pi_div_four] at h1
    rw [h2]
    exact h1
  dsimp [slitQuarterBarrier]
  rw [Complex.cpow_ofReal_re]
  have hnorm_nonneg : 0 ≤ ‖z‖ ^ ((1 : ℝ) / 4 : ℝ) :=
    Real.rpow_nonneg (norm_nonneg z) _
  calc
    (Real.sqrt 2 / 2) * ‖z‖ ^ ((1 : ℝ) / 4 : ℝ)
        ≤ Real.cos (z.arg * ((1 : ℝ) / 4)) * ‖z‖ ^ ((1 : ℝ) / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hcos_ge hnorm_nonneg
    _ = ‖z‖ ^ ((1 : ℝ) / 4 : ℝ) * Real.cos (z.arg * ((1 : ℝ) / 4)) := by ring

/-- Real part of the principal quarter root is harmonic on the slit plane. -/
lemma harmonicOnNhd_slitQuarterBarrier_neg :
    InnerProductSpace.HarmonicOnNhd (fun z : ℂ => -slitQuarterBarrier z) Complex.slitPlane := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => z ^ (((1 : ℝ) / 4 : ℝ) : ℂ))
      Complex.slitPlane := by
    refine DifferentiableOn.cpow_const
      (differentiableOn_id : DifferentiableOn ℂ (fun z : ℂ => z) Complex.slitPlane) ?_
    intro z hz
    exact hz
  have hana : AnalyticOnNhd ℂ (fun z : ℂ => z ^ (((1 : ℝ) / 4 : ℝ) : ℂ))
      Complex.slitPlane :=
    hdiff.analyticOnNhd Complex.isOpen_slitPlane
  intro z hz
  exact (hana z hz).harmonicAt_re.neg

/-- Continuity of the quarter-root barrier at any point of the slit plane or at the
origin. -/
lemma continuousAt_slitQuarterBarrier {z : ℂ} (hz : z ∈ Complex.slitPlane ∨ z = 0) :
    ContinuousAt slitQuarterBarrier z := by
  have hcond : 0 ≤ z.re ∨ z.im ≠ 0 := by
    rcases hz with hz | rfl
    · rcases Complex.mem_slitPlane_iff.mp hz with hre | him
      · exact Or.inl hre.le
      · exact Or.inr him
    · exact Or.inl le_rfl
  have hcp : ContinuousAt (fun z : ℂ => z ^ (((1 : ℝ) / 4 : ℝ) : ℂ)) z :=
    Complex.continuousAt_cpow_const_of_re_pos hcond (by norm_num)
  have hre : ContinuousAt (fun z : ℂ => (z ^ (((1 : ℝ) / 4 : ℝ) : ℂ)).re) z :=
    Complex.continuous_re.continuousAt.comp hcp
  change ContinuousAt (fun z : ℂ => (z ^ (((1 : ℝ) / 4 : ℝ) : ℂ)).re) z
  exact hre

/-- A `FrontierBarrier` from a slit-plane (corner) geometry in the canonical chart at
`q`.  In the shifted coordinate `z = e_q p - e_q q`, the part of the closure of the chart
disk lying in `closure Ω` stays in the slit plane (or at the origin), and the principal
quarter-root provides the barrier there.  The slit ray itself may pass through the
complement of `Ω`. -/
noncomputable def frontierBarrier_of_slit
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {Ω : Set X} (hΩ : IsOpen Ω) {q : X} {δ : ℝ}
    (hδ : 0 < δ)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ ⊆
      (extChartAt 𝓘(ℂ) q).target)
    (hqnot : q ∉ Ω)
    (hslit : ∀ p ∈ closure (perronChartDisk q δ) ∩ closure Ω,
      (extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q ∈ Complex.slitPlane) ∨
        extChartAt 𝓘(ℂ) q p = extChartAt 𝓘(ℂ) q q) :
    FrontierBarrier Ω q := by
  classical
  set e := extChartAt 𝓘(ℂ) q with he
  set c := e q with hc
  let nhd : Set X := perronChartDisk q δ
  let zfun : X → ℂ := fun p => e p - c
  let β : X → ℝ := fun p => slitQuarterBarrier (zfun p)
  have hnhdopen : IsOpen nhd := isOpen_perronChartDisk q δ
  have hqnhd : q ∈ nhd := center_mem_perronChartDisk hδ
  have hnhd_sub_source : nhd ⊆ e.source := perronChartDisk_subset_source q δ
  have hcl_sub : closure nhd ⊆ e.symm '' Metric.closedBall c δ :=
    closure_chartDisk_subset_image_closedBall hδ hclosed
  have hcl_norm_le : ∀ p ∈ closure nhd, ‖e p - c‖ ≤ δ := by
    intro p hp
    rcases hcl_sub hp with ⟨w, hw, rfl⟩
    have hwt : w ∈ e.target := hclosed hw
    rw [e.right_inv hwt]
    have hd : dist w c ≤ δ := Metric.mem_closedBall.mp hw
    rwa [dist_eq_norm] at hd
  have hcl_src : ∀ p ∈ closure nhd, p ∈ e.source := by
    intro p hp
    rcases hcl_sub hp with ⟨w, hw, rfl⟩
    exact e.map_target (hclosed hw)
  have hnhd_compact : IsCompact (closure nhd) := by
    have himg : IsCompact (e.symm '' Metric.closedBall c δ) := by
      exact (isCompact_closedBall c δ).image_of_continuousOn
        ((continuousOn_extChartAt_symm q).mono hclosed)
    exact himg.of_isClosed_subset isClosed_closure hcl_sub
  have hboundary_sphere : ∀ p ∈ frontier nhd, ‖e p - c‖ = δ := by
    intro p hp
    have hpcl : p ∈ closure nhd := frontier_subset_closure hp
    have hpnot : p ∉ nhd := by
      have hp' := hp
      rw [hnhdopen.frontier_eq] at hp'
      exact hp'.2
    have hle : ‖e p - c‖ ≤ δ := hcl_norm_le p hpcl
    have hnotlt : ¬ ‖e p - c‖ < δ := by
      intro hlt
      apply hpnot
      refine ⟨hcl_src p hpcl, ?_⟩
      change e p ∈ Metric.ball c δ
      rw [Metric.mem_ball, dist_eq_norm]
      exact hlt
    exact le_antisymm hle (le_of_not_gt hnotlt)
  have hβ_cont : ContinuousOn β (closure nhd ∩ closure Ω) := by
    have hz_cont : ContinuousOn zfun (closure nhd ∩ closure Ω) := by
      exact ((continuousOn_extChartAt q).mono (fun p hp => hcl_src p hp.1)).sub
        continuousOn_const
    intro p hp
    have hzp : zfun p ∈ Complex.slitPlane ∨ zfun p = 0 := by
      rcases hslit p hp with hz | hpc
      · exact Or.inl hz
      · right
        dsimp [zfun]
        rw [hpc, sub_self]
    exact (continuousAt_slitQuarterBarrier hzp).comp_continuousWithinAt (hz_cont p hp)
  have hβ_self : β q = 0 := by
    dsimp [β, zfun]
    rw [sub_self, slitQuarterBarrier_zero]
  have hβ_nonneg : ∀ p ∈ closure nhd ∩ closure Ω, 0 ≤ β p := by
    intro p hp
    rcases hslit p hp with hz | hpc
    · exact slitQuarterBarrier_nonneg hz
    · have hzero : zfun p = 0 := by
        dsimp [zfun]; rw [hpc, sub_self]
      dsimp [β]
      rw [hzero, slitQuarterBarrier_zero]
  have hβ_pos_frontier : ∃ c₀ > 0, ∀ p ∈ frontier nhd ∩ closure Ω, c₀ ≤ β p := by
    refine ⟨(Real.sqrt 2 / 2) * δ ^ ((1 : ℝ) / 4 : ℝ), ?_, ?_⟩
    · exact mul_pos (by positivity) (Real.rpow_pos_of_pos hδ _)
    · intro p hp
      have hsphere := hboundary_sphere p hp.1
      have hz : zfun p ∈ Complex.slitPlane := by
        rcases hslit p ⟨frontier_subset_closure hp.1, hp.2⟩ with hz | hpc
        · exact hz
        · exfalso
          have hzero : ‖e p - c‖ = 0 := by rw [hpc, sub_self, norm_zero]
          linarith [hsphere, hδ]
      have hlow := slitQuarterBarrier_lower hz
      have hnorm : ‖zfun p‖ = δ := hsphere
      dsimp [β]
      rw [hnorm] at hlow
      exact hlow
  have hneg_harm : HarmonicOnCharts (nhd ∩ Ω) (fun p => -β p) := by
    intro p hp
    have hUopen : IsOpen (nhd ∩ Ω) := hnhdopen.inter hΩ
    obtain ⟨R, hR, hclosedR, hsubR⟩ :=
      exists_perronRadius_disk_subset p (nhd ∩ Ω) hUopen hp
    set ep := extChartAt 𝓘(ℂ) p with hep
    let φ : ℂ → ℂ := fun w => e (ep.symm w) - c
    let g : ℂ → ℝ := fun v => -slitQuarterBarrier v
    have hφdiff : DifferentiableOn ℂ φ (Metric.ball (ep p) R) := by
      intro w hw
      have hwT : w ∈ ep.target := hclosedR (Metric.ball_subset_closedBall hw)
      have hmem : ep.symm w ∈ nhd ∩ Ω :=
        hsubR (extChartAt_symm_mem_perronChartDisk hclosedR hw)
      have hsrcq : ep.symm w ∈ e.source := hnhd_sub_source hmem.1
      have htrans := differentiableAt_extChartAt_comp_symm q p hwT hsrcq
      exact (htrans.sub_const c).differentiableWithinAt
    have hφmap : MapsTo φ (Metric.ball (ep p) R) Complex.slitPlane := by
      intro w hw
      have hmem : ep.symm w ∈ nhd ∩ Ω :=
        hsubR (extChartAt_symm_mem_perronChartDisk hclosedR hw)
      have hclmem : ep.symm w ∈ closure nhd := subset_closure hmem.1
      have hclΩ : ep.symm w ∈ closure Ω := subset_closure hmem.2
      rcases hslit (ep.symm w) ⟨hclmem, hclΩ⟩ with hz | hpc
      · simpa [φ] using hz
      · exfalso
        have hpeq : ep.symm w = q := by
          apply e.injOn (hcl_src (ep.symm w) hclmem) (mem_extChartAt_source q)
          simpa using hpc
        exact hqnot (hpeq ▸ hmem.2)
    have hcomp := harmonicOnNhd_comp_differentiableOn Metric.isOpen_ball
      Complex.isOpen_slitPlane harmonicOnNhd_slitQuarterBarrier_neg hφdiff hφmap
    refine ⟨R, hR, hclosedR, hsubR, ?_⟩
    simpa [g, φ, β, zfun, slitQuarterBarrier] using hcomp
  exact
  { nhd := nhd
    isOpen_nhd := hnhdopen
    mem_nhd := hqnhd
    isCompact_closure_nhd := hnhd_compact
    barrier := β
    continuousOn := hβ_cont
    barrier_self := hβ_self
    nonneg_on := hβ_nonneg
    pos_on_frontier := hβ_pos_frontier
    neg_harmonic := hneg_harm }


/-! ## Local geometric barrier reductions on hole-filled domains -/

/-- An exterior-disk barrier witness in the canonical chart at `q`, with prescribed
chart-disk radius `δ`.  This packages exactly the geometric hypotheses consumed by
`frontierBarrier_of_exteriorDisk`. -/
def ExteriorDiskBarrierWitness {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (Ω : Set X) (q : X) (δ : ℝ) : Prop :=
  ∃ (a : ℂ) (ρ : ℝ), 0 < ρ ∧ ‖a‖ = ρ ∧ 0 < δ ∧ δ < ρ / 2 ∧
    Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ ⊆ (extChartAt 𝓘(ℂ) q).target ∧
    ∀ p ∈ closure (perronChartDisk q δ) ∩ closure Ω,
      ρ ≤ ‖extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q - a‖

/-- A slit-plane barrier witness in the canonical chart at `q`, with prescribed chart-disk
radius `δ`.  This packages exactly the geometric hypotheses consumed by
`frontierBarrier_of_slit`. -/
def SlitBarrierWitness {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (Ω : Set X) (q : X) (δ : ℝ) : Prop :=
  0 < δ ∧
    Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ ⊆ (extChartAt 𝓘(ℂ) q).target ∧
    q ∉ Ω ∧
    ∀ p ∈ closure (perronChartDisk q δ) ∩ closure Ω,
      (extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q ∈ Complex.slitPlane) ∨
        extChartAt 𝓘(ℂ) q p = extChartAt 𝓘(ℂ) q q

/-- A local exterior-disk or slit-plane barrier witness at `q` with prescribed radius. -/
def LocalBarrierWitnessAt {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (Ω : Set X) (q : X) (δ : ℝ) : Prop :=
  ExteriorDiskBarrierWitness Ω q δ ∨ SlitBarrierWitness Ω q δ

/-- A local exterior-disk or slit-plane barrier witness at `q`, with some radius. -/
def LocalBarrierWitness {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (Ω : Set X) (q : X) : Prop :=
  ∃ δ : ℝ, LocalBarrierWitnessAt Ω q δ

/-- A local squared-norm comparison in a canonical chart ball produces an exterior-disk
barrier witness.  The hypothesis says that on `closure (perronChartDisk q δ) ∩ closure Ω`
the squared distance to the disk center dominates the first-order term with a quadratic
error `C ‖z‖²`, while the disk side condition `‖·‖ ≤ r` holds. -/
theorem exteriorDiskBarrierWitness_of_local_norm_sq
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {Ω : Set X} {q c : X} {r δ vnorm C : ℝ} {u : ℂ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hr : 0 < r) (hvn : 0 < vnorm) (hu : ‖u‖ = 1)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ ⊆
      (extChartAt 𝓘(ℂ) q).target)
    (hside : ∀ p ∈ closure (perronChartDisk q δ) ∩ closure Ω,
      ‖extChartAt 𝓘(ℂ) c p - extChartAt 𝓘(ℂ) c c‖ ≤ r)
    (hgeom : ∀ p ∈ closure (perronChartDisk q δ) ∩ closure Ω,
      ‖extChartAt 𝓘(ℂ) c p - extChartAt 𝓘(ℂ) c c‖ ^ 2 - r ^ 2 ≥
        2 * r * vnorm *
          ((extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q).re * u.re +
            (extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q).im * u.im) -
        C * ‖extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q‖ ^ 2) :
    ∃ δ' : ℝ, ExteriorDiskBarrierWitness Ω q δ' := by
  classical
  by_cases hCzero : C = 0
  · -- With `C = 0`, the geometry is immediate for any small radius.
    let δ' : ℝ := δ / 4
    let ρ : ℝ := δ
    have hδ'pos : 0 < δ' := by dsimp [δ']; linarith
    have hδρ : δ' < ρ / 2 := by dsimp [δ', ρ]; linarith
    have hδ'le : δ' ≤ δ := by dsimp [δ']; linarith
    have hρpos : 0 < ρ := by dsimp [ρ]; linarith
    let a : ℂ := (ρ : ℂ) * u
    have hnorm_a : ‖a‖ = ρ := by
      dsimp [a]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos, hu, mul_one]
    have hclosed' : Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ' ⊆
        (extChartAt 𝓘(ℂ) q).target :=
      (Metric.closedBall_subset_closedBall hδ'le).trans hclosed
    refine ⟨δ', ?_⟩
    refine ⟨a, ρ, hρpos, hnorm_a, hδ'pos, hδρ, hclosed', ?_⟩
    intro p hp
    have hpδ : p ∈ closure (perronChartDisk q δ) ∩ closure Ω :=
      ⟨closure_mono (perronChartDisk_mono hδ'le) hp.1, hp.2⟩
    have hsidep := hside p hpδ
    have hgeomp := hgeom p hpδ
    rw [hCzero, zero_mul, sub_zero] at hgeomp
    have hsqside : ‖extChartAt 𝓘(ℂ) c p - extChartAt 𝓘(ℂ) c c‖ ^ 2 ≤ r ^ 2 := by
      have hnonneg : 0 ≤ ‖extChartAt 𝓘(ℂ) c p - extChartAt 𝓘(ℂ) c c‖ := norm_nonneg _
      exact sq_le_sq' (by linarith [hnonneg, hr]) hsidep
    let z : ℂ := extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q
    have hS : z.re * u.re + z.im * u.im ≤ 0 := by
      have hpos : 0 < 2 * r * vnorm := by positivity
      have hlin : 2 * r * vnorm * (z.re * u.re + z.im * u.im) ≤ 0 := by
        have := hgeomp
        dsimp [z] at this
        linarith [hsqside, this]
      by_contra hnot
      have hposS : 0 < z.re * u.re + z.im * u.im := lt_of_not_ge hnot
      nlinarith
    have hinner_eq : ⟪z, a⟫_ℝ = ρ * (z.re * u.re + z.im * u.im) := by
      dsimp [a]
      simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hSρ : (2 * (z.re * u.re + z.im * u.im)) * ρ ≤ ‖z‖ ^ 2 := by
      have hs : ρ * (z.re * u.re + z.im * u.im) ≤ 0 := by
        have := mul_le_mul_of_nonneg_left hS hρpos.le
        simpa using this
      have hnorm_nonneg : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
      nlinarith
    have hsq : ‖z - a‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, a⟫_ℝ + ‖a‖ ^ 2 :=
      norm_sub_sq_real z a
    have hsquare : ρ ^ 2 ≤ ‖z - a‖ ^ 2 := by
      rw [hsq, hinner_eq, hnorm_a]
      nlinarith [hSρ]
    have hnorm_ge : ρ ≤ ‖z - a‖ := by
      have hnonneg : 0 ≤ ‖z - a‖ := norm_nonneg _
      nlinarith [hsquare, hρpos, hnonneg]
    simpa [z, a] using hnorm_ge
  · -- With `C > 0`, choose `ρ = r * vnorm / (2 * C)`.
    have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hCzero)
    let ρ : ℝ := r * vnorm / (2 * C)
    have hρpos : 0 < ρ := by
      dsimp [ρ]
      positivity
    let δ' : ℝ := min (δ / 2) (ρ / 4)
    have hδ'pos : 0 < δ' := lt_min (by linarith) (by linarith)
    have hδ'le : δ' ≤ δ := by
      dsimp [δ']
      exact (min_le_left _ _).trans (by linarith)
    have hδρ : δ' < ρ / 2 := by
      dsimp [δ']
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    let a : ℂ := (ρ : ℂ) * u
    have hnorm_a : ‖a‖ = ρ := by
      dsimp [a]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos, hu, mul_one]
    have hclosed' : Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ' ⊆
        (extChartAt 𝓘(ℂ) q).target :=
      (Metric.closedBall_subset_closedBall hδ'le).trans hclosed
    refine ⟨δ', ?_⟩
    refine ⟨a, ρ, hρpos, hnorm_a, hδ'pos, hδρ, hclosed', ?_⟩
    intro p hp
    have hpδ : p ∈ closure (perronChartDisk q δ) ∩ closure Ω :=
      ⟨closure_mono (perronChartDisk_mono hδ'le) hp.1, hp.2⟩
    have hsidep := hside p hpδ
    have hgeomp := hgeom p hpδ
    have hsqside : ‖extChartAt 𝓘(ℂ) c p - extChartAt 𝓘(ℂ) c c‖ ^ 2 ≤ r ^ 2 := by
      have hnonneg : 0 ≤ ‖extChartAt 𝓘(ℂ) c p - extChartAt 𝓘(ℂ) c c‖ := norm_nonneg _
      exact sq_le_sq' (by linarith [hnonneg, hr]) hsidep
    let z : ℂ := extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q
    have hlin_raw : 2 * r * vnorm * (z.re * u.re + z.im * u.im) ≤ C * ‖z‖ ^ 2 := by
      have := hgeomp
      dsimp [z] at this
      linarith [hsqside, this]
    have hCρ : C * ρ = r * vnorm / 2 := by
      dsimp [ρ]
      field_simp [hCpos.ne']
    have hSρ : (2 * (z.re * u.re + z.im * u.im)) * ρ ≤ ‖z‖ ^ 2 := by
      have h1 : (2 * r * vnorm * (z.re * u.re + z.im * u.im)) * ρ ≤
          (C * ‖z‖ ^ 2) * ρ := mul_le_mul_of_nonneg_right hlin_raw hρpos.le
      have h2 : (C * ‖z‖ ^ 2) * ρ = (r * vnorm / 2) * ‖z‖ ^ 2 := by
        calc
          (C * ‖z‖ ^ 2) * ρ = (C * ρ) * ‖z‖ ^ 2 := by ring
          _ = (r * vnorm / 2) * ‖z‖ ^ 2 := by rw [hCρ]
      have hrv : 0 < r * vnorm := mul_pos hr hvn
      have h3 : (r * vnorm) * ((2 * (z.re * u.re + z.im * u.im)) * ρ) ≤
          (r * vnorm / 2) * ‖z‖ ^ 2 := by
        have h1' : (r * vnorm) * ((2 * (z.re * u.re + z.im * u.im)) * ρ) =
            (2 * r * vnorm * (z.re * u.re + z.im * u.im)) * ρ := by ring
        rw [← h1', h2] at h1
        exact h1
      nlinarith [h3, hrv]
    have hinner_eq : ⟪z, a⟫_ℝ = ρ * (z.re * u.re + z.im * u.im) := by
      dsimp [a]
      simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hsq : ‖z - a‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, a⟫_ℝ + ‖a‖ ^ 2 :=
      norm_sub_sq_real z a
    have hsquare : ρ ^ 2 ≤ ‖z - a‖ ^ 2 := by
      rw [hsq, hinner_eq, hnorm_a]
      nlinarith [hSρ]
    have hnorm_ge : ρ ≤ ‖z - a‖ := by
      have hnonneg : 0 ≤ ‖z - a‖ := norm_nonneg _
      nlinarith [hsquare, hρpos, hnonneg]
    simpa [z, a] using hnorm_ge

/-- Conditional local barrier witness from a local squared-norm comparison. -/
theorem localBarrierWitness_of_local_norm_sq
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {Ω : Set X} {q c : X} {r δ vnorm C : ℝ} {u : ℂ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hr : 0 < r) (hvn : 0 < vnorm) (hu : ‖u‖ = 1)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ ⊆
      (extChartAt 𝓘(ℂ) q).target)
    (hside : ∀ p ∈ closure (perronChartDisk q δ) ∩ closure Ω,
      ‖extChartAt 𝓘(ℂ) c p - extChartAt 𝓘(ℂ) c c‖ ≤ r)
    (hgeom : ∀ p ∈ closure (perronChartDisk q δ) ∩ closure Ω,
      ‖extChartAt 𝓘(ℂ) c p - extChartAt 𝓘(ℂ) c c‖ ^ 2 - r ^ 2 ≥
        2 * r * vnorm *
          ((extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q).re * u.re +
            (extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q).im * u.im) -
        C * ‖extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q‖ ^ 2) :
    LocalBarrierWitness Ω q := by
  obtain ⟨δ', hw⟩ :=
    exteriorDiskBarrierWitness_of_local_norm_sq hδ hC hr hvn hu hclosed hside hgeom
  exact ⟨δ', Or.inl hw⟩

lemma LocalBarrierWitnessAt.pos {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Ω : Set X} {q : X} {δ : ℝ} (h : LocalBarrierWitnessAt Ω q δ) : 0 < δ := by
  rcases h with h | h
  · rcases h with ⟨_a, _ρ, _hρ, _hnorm, hδ, _hδlt, _hclosed, _hgeom⟩
    exact hδ
  · exact h.1

/-- Shrinking the chart-disk radius of a local barrier witness preserves the witness. -/
lemma LocalBarrierWitnessAt.mono {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Ω : Set X} {q : X} {δ δ' : ℝ} (h : LocalBarrierWitnessAt Ω q δ)
    (hδ' : 0 < δ') (hle : δ' ≤ δ) : LocalBarrierWitnessAt Ω q δ' := by
  rcases h with hex | hsl
  · rcases hex with ⟨a, ρ, hρ, hnorm, _hδ, hδlt, hclosed, hgeom⟩
    refine Or.inl ⟨a, ρ, hρ, hnorm, hδ', lt_of_le_of_lt hle hδlt,
      (Metric.closedBall_subset_closedBall hle).trans hclosed, ?_⟩
    intro p hp
    apply hgeom p
    have hclsub : closure (perronChartDisk q δ') ⊆ closure (perronChartDisk q δ) :=
      closure_mono (perronChartDisk_mono hle)
    exact ⟨hclsub hp.1, hp.2⟩
  · rcases hsl with ⟨_hδ, hclosed, hqnot, hslit⟩
    refine Or.inr ⟨hδ', (Metric.closedBall_subset_closedBall hle).trans hclosed, hqnot, ?_⟩
    intro p hp
    exact hslit p ⟨closure_mono (perronChartDisk_mono hle) hp.1, hp.2⟩

/-- A local barrier witness may be shrunk so that its chart-disk neighbourhood avoids any
closed set not containing `q`. -/
lemma LocalBarrierWitness.exists_at_disjoint
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {Ω : Set X} {q : X} (h : LocalBarrierWitness Ω q)
    {S : Set X} (hS : IsClosed S) (hqS : q ∉ S) :
    ∃ δ > 0, LocalBarrierWitnessAt Ω q δ ∧ perronChartDisk q δ ⊆ Sᶜ := by
  classical
  obtain ⟨δ, hδw⟩ := h
  have hδpos : 0 < δ := hδw.pos
  have hVopen : IsOpen Sᶜ := hS.isOpen_compl
  have hqV : q ∈ Sᶜ := hqS
  obtain ⟨δ₀, hδ₀pos, _hclosed₀, hsub₀⟩ :=
    exists_perronRadius_disk_subset q Sᶜ hVopen hqV
  refine ⟨min δ δ₀, lt_min hδpos hδ₀pos, ?_, ?_⟩
  · exact hδw.mono (lt_min hδpos hδ₀pos) (min_le_left _ _)
  · exact (perronChartDisk_mono (min_le_right _ _)).trans hsub₀

/-- The `FrontierBarrier` built from an exterior-disk witness has the claimed chart-disk
neighbourhood. -/
lemma frontierBarrier_of_exteriorDisk_nhd
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {Ω : Set X} (hΩ : IsOpen Ω) {q : X} {a : ℂ} {ρ δ : ℝ}
    (hρ : 0 < ρ) (hnorm : ‖a‖ = ρ)
    (hδ : 0 < δ) (hδlt : δ < ρ / 2)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ ⊆
      (extChartAt 𝓘(ℂ) q).target)
    (hgeom : ∀ p ∈ closure (perronChartDisk q δ) ∩ closure Ω,
      ρ ≤ ‖extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q - a‖) :
    (frontierBarrier_of_exteriorDisk hΩ hρ hnorm hδ hδlt hclosed hgeom).nhd =
      perronChartDisk q δ := rfl

/-- The `FrontierBarrier` built from a slit-plane witness has the claimed chart-disk
neighbourhood. -/
lemma frontierBarrier_of_slit_nhd
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {Ω : Set X} (hΩ : IsOpen Ω) {q : X} {δ : ℝ}
    (hδ : 0 < δ)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ ⊆
      (extChartAt 𝓘(ℂ) q).target)
    (hqnot : q ∉ Ω)
    (hslit : ∀ p ∈ closure (perronChartDisk q δ) ∩ closure Ω,
      (extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q ∈ Complex.slitPlane) ∨
        extChartAt 𝓘(ℂ) q p = extChartAt 𝓘(ℂ) q q) :
    (frontierBarrier_of_slit hΩ hδ hclosed hqnot hslit).nhd =
      perronChartDisk q δ := rfl

/-- Existence of a frontier barrier with a prescribed chart-disk neighbourhood from a local
barrier witness. -/
theorem exists_frontierBarrier_nhd_of_localBarrierWitnessAt
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {Ω : Set X} (hΩ : IsOpen Ω) {q : X} {δ : ℝ}
    (h : LocalBarrierWitnessAt Ω q δ) :
    ∃ B : FrontierBarrier Ω q, B.nhd = perronChartDisk q δ := by
  rcases h with hex | hsl
  · rcases hex with ⟨a, ρ, hρ, hnorm, hδ, hδlt, hclosed, hgeom⟩
    exact ⟨frontierBarrier_of_exteriorDisk hΩ hρ hnorm hδ hδlt hclosed hgeom,
      frontierBarrier_of_exteriorDisk_nhd hΩ hρ hnorm hδ hδlt hclosed hgeom⟩
  · rcases hsl with ⟨hδ, hclosed, hqnot, hslit⟩
    exact ⟨frontierBarrier_of_slit hΩ hδ hclosed hqnot hslit,
      frontierBarrier_of_slit_nhd hΩ hδ hclosed hqnot hslit⟩

/-- Construct the `FrontierBarrier` from a local barrier witness. -/
noncomputable def frontierBarrier_of_localBarrierWitnessAt
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {Ω : Set X} (hΩ : IsOpen Ω) {q : X} {δ : ℝ}
    (h : LocalBarrierWitnessAt Ω q δ) : FrontierBarrier Ω q :=
  Classical.choose (exists_frontierBarrier_nhd_of_localBarrierWitnessAt hΩ h)

/-- Construct the `FrontierBarrier` from an unrestricted local barrier witness. -/
noncomputable def frontierBarrier_of_localBarrierWitness
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {Ω : Set X} (hΩ : IsOpen Ω) {q : X} (h : LocalBarrierWitness Ω q) :
    FrontierBarrier Ω q := by
  classical
  exact frontierBarrier_of_localBarrierWitnessAt hΩ (Classical.choose_spec h)

/-- Existence of a frontier barrier from a local barrier witness, together with avoidance
of a prescribed closed set not containing the frontier point. -/
theorem exists_frontierBarrier_disjoint_of_localBarrierWitness
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {Ω : Set X} (hΩ : IsOpen Ω) {q : X} (hW : LocalBarrierWitness Ω q)
    {S : Set X} (hS : IsClosed S) (hqS : q ∉ S) :
    ∃ B : FrontierBarrier Ω q, ∀ p ∈ B.nhd, p ∉ S := by
  obtain ⟨δ, _hδpos, hWδ, hsubS⟩ := hW.exists_at_disjoint hS hqS
  obtain ⟨B, hBnhd⟩ := exists_frontierBarrier_nhd_of_localBarrierWitnessAt hΩ hWδ
  refine ⟨B, ?_⟩
  intro p hp
  have hp' : p ∈ perronChartDisk q δ := by
    rw [← hBnhd]
    exact hp
  exact hsubS hp'

/-- The frontier of the hole-filled domain lies in the frontier of the original finite
union of canonical chart disks. -/
lemma frontier_holeFilledDomain_subset_frontier
    {Y : Type*} [TopologicalSpace Y] [LocallyConnectedSpace Y]
    {U : Set Y} (hU : IsOpen U) {p₀ : Y}
    (hfin : (unboundedComplementaryComponents U).Finite) :
    frontier (holeFilledDomain U p₀) ⊆ frontier U := by
  classical
  set G : Set Y := ⋃ C ∈ unboundedComplementaryComponents U, closure C with hG
  have hcore : holeFilledCore U = Gᶜ := by
    unfold holeFilledCore
    rw [Set.compl_eq_univ_sdiff]
  have hΩopen : IsOpen (holeFilledDomain U p₀) := isOpen_holeFilledDomain hfin
  intro x hx
  have hxcl : x ∈ closure (holeFilledDomain U p₀) := frontier_subset_closure hx
  have hxnotΩ : x ∉ holeFilledDomain U p₀ := by
    have hx' := hx
    rw [hΩopen.frontier_eq] at hx'
    exact hx'.2
  have hxG : x ∈ G := by
    by_contra hxnotG
    have hxcore : x ∈ holeFilledCore U := by
      rw [hcore]
      exact hxnotG
    let D : Set Y := connectedComponentIn (holeFilledCore U) x
    have hDopen : IsOpen D := (isOpen_holeFilledCore hfin).connectedComponentIn
    have hxmemD : x ∈ D := mem_connectedComponentIn hxcore
    have hDdisj : Disjoint D (holeFilledDomain U p₀) := by
      rw [Set.disjoint_left]
      intro z hzD hzΩ
      have hD_eq : D = connectedComponentIn (holeFilledCore U) z :=
        connectedComponentIn_eq hzD
      have hΩ_eq : holeFilledDomain U p₀ =
          connectedComponentIn (holeFilledCore U) z := connectedComponentIn_eq hzΩ
      have hxDΩ : x ∈ holeFilledDomain U p₀ := by
        rw [hΩ_eq, ← hD_eq]
        exact hxmemD
      exact hxnotΩ hxDΩ
    obtain ⟨z, hzD, hzΩ⟩ := mem_closure_iff.mp hxcl D hDopen hxmemD
    exact Set.disjoint_left.mp hDdisj hzD hzΩ
  obtain ⟨C, hC, hxCcl⟩ := Set.mem_iUnion₂.mp hxG
  rcases hC with ⟨⟨y, hy, rfl⟩, hCunb⟩
  set C : Set Y := connectedComponentIn (closure U)ᶜ y with hCdef
  have hCopen : IsOpen C := isOpen_complementComponent U y
  have hCnot : x ∉ C := by
    intro hxC
    have hCsubG : C ⊆ G := by
      intro z hz
      apply Set.mem_iUnion₂.mpr
      refine ⟨C, ?_, subset_closure hz⟩
      refine ⟨⟨y, hy, rfl⟩, ?_⟩
      intro hcompact
      exact hCunb hcompact
    have hdisj : Disjoint C (holeFilledDomain U p₀) := by
      rw [Set.disjoint_left]
      intro z hzC hzΩ
      have hzcore : z ∈ holeFilledCore U := connectedComponentIn_subset _ _ hzΩ
      have hzG : z ∈ G := hCsubG hzC
      have hznotG : z ∉ G := by
        intro hzG'
        have hzcomp : z ∈ Gᶜ := by
          rw [← hcore]
          exact hzcore
        exact hzcomp hzG'
      exact hznotG hzG
    obtain ⟨z, hzC, hzΩ⟩ := mem_closure_iff.mp hxcl C hCopen hxC
    exact Set.disjoint_left.mp hdisj hzC hzΩ
  have hxCfront : x ∈ frontier C := by
    rw [hCopen.frontier_eq]
    exact ⟨hxCcl, hCnot⟩
  have hxclU : x ∈ closure U :=
    (frontier_complementComponent_subset_closure U hy) hxCfront
  have hxnotU : x ∉ U := by
    intro hxU
    have hxcore : x ∈ holeFilledCore U := subset_holeFilledCore hU hxU
    have hxnotG : x ∉ G := by
      intro hxG'
      have hxcomp : x ∈ Gᶜ := by
        rw [← hcore]
        exact hxcore
      exact hxcomp hxG'
    exact hxnotG hxG
  rw [hU.frontier_eq]
  exact ⟨hxclU, hxnotU⟩

/-- A finite union of canonical chart disks. -/
def IsFiniteUnionChartDisks {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (U : Set X) : Prop :=
  ∃ s : Finset (X × ℝ), U = ⋃ i ∈ (s : Set (X × ℝ)), perronChartDisk i.1 i.2

lemma IsFiniteUnionChartDisks.isOpen {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : Set X} (h : IsFiniteUnionChartDisks U) : IsOpen U := by
  rcases h with ⟨s, rfl⟩
  exact isOpen_biUnion (fun i _ => isOpen_perronChartDisk i.1 i.2)

/-- **Barrier existence on a hole-filled exhaustion domain**, reduced to the local geometric
exterior-disk/slit witnesses at frontier points of the underlying finite union of chart
disks. -/
theorem frontier_holeFilledDomain_exists_frontierBarrier
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [LocallyConnectedSpace X]
    {U : Set X} {p₀ : X}
    (hUfin : IsFiniteUnionChartDisks U)
    (hfin : (unboundedComplementaryComponents U).Finite)
    (hgeo : ∀ q ∈ frontier U,
      LocalBarrierWitness (holeFilledDomain U p₀) q) :
    ∀ q ∈ frontier (holeFilledDomain U p₀),
      Nonempty (FrontierBarrier (holeFilledDomain U p₀) q) := by
  classical
  have hUopen : IsOpen U := hUfin.isOpen
  have hΩopen : IsOpen (holeFilledDomain U p₀) := isOpen_holeFilledDomain hfin
  intro q hq
  have hqU : q ∈ frontier U :=
    frontier_holeFilledDomain_subset_frontier hUopen hfin hq
  exact ⟨frontierBarrier_of_localBarrierWitness hΩopen (hgeo q hqU)⟩

/-- Variant of `frontier_holeFilledDomain_exists_frontierBarrier` producing a barrier whose
chart-disk neighbourhood avoids a prescribed closed set disjoint from the frontier of the
hole-filled domain (for example the closure of the pole chart disk). -/
theorem frontier_holeFilledDomain_exists_frontierBarrier_disjoint
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [LocallyConnectedSpace X]
    {U : Set X} {p₀ : X}
    (hUfin : IsFiniteUnionChartDisks U)
    (hfin : (unboundedComplementaryComponents U).Finite)
    (hgeo : ∀ q ∈ frontier U,
      LocalBarrierWitness (holeFilledDomain U p₀) q)
    {S : Set X} (hS : IsClosed S)
    (hdisj : ∀ q ∈ frontier (holeFilledDomain U p₀), q ∉ S) :
    ∀ q ∈ frontier (holeFilledDomain U p₀),
      ∃ B : FrontierBarrier (holeFilledDomain U p₀) q, ∀ p ∈ B.nhd, p ∉ S := by
  classical
  have hUopen : IsOpen U := hUfin.isOpen
  have hΩopen : IsOpen (holeFilledDomain U p₀) := isOpen_holeFilledDomain hfin
  intro q hq
  have hqU : q ∈ frontier U :=
    frontier_holeFilledDomain_subset_frontier hUopen hfin hq
  exact exists_frontierBarrier_disjoint_of_localBarrierWitness hΩopen
    (hgeo q hqU) hS (hdisj q hq)


/-- Upper semicontinuity is invariant under pointwise equality on the ambient set. -/
lemma UpperSemicontinuousOn.congr {X : Type*} [TopologicalSpace X] {U : Set X}
    {f g : X → ℝ} (hf : UpperSemicontinuousOn f U)
    (hfg : ∀ x ∈ U, f x = g x) : UpperSemicontinuousOn g U := by
  intro x hx y hy
  have hy' : f x < y := by rwa [hfg x hx]
  have hmem := hf x hx y hy'
  obtain ⟨S, hS, hSsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hmem
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨S, hS, ?_⟩
  intro z hz
  have hz' : f z < y := hSsub hz
  rw [hfg z hz.2] at hz'
  exact hz' 

lemma norm_extChartAt_sub_le_of_mem_closure_perronChartDisk
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {p : X} {r : ℝ} (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p p) r ⊆
      (extChartAt 𝓘(ℂ) p).target)
    {q : X} (hq : q ∈ closure (perronChartDisk p r)) :
    ‖extChartAt 𝓘(ℂ) p q - extChartAt 𝓘(ℂ) p p‖ ≤ r := by
  set e := extChartAt 𝓘(ℂ) p with he
  set c := e p with hc
  have hclsub := closure_chartDisk_subset_image_closedBall hr hclosed
  rcases hclsub hq with ⟨w, hw, rfl⟩
  have hwt : w ∈ e.target := hclosed hw
  rw [e.right_inv hwt]
  have hd : dist w c ≤ r := Metric.mem_closedBall.mp hw
  rwa [dist_eq_norm] at hd

lemma norm_extChartAt_sub_eq_of_mem_frontier_perronChartDisk
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {p : X} {r : ℝ} (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p p) r ⊆
      (extChartAt 𝓘(ℂ) p).target)
    {q : X} (hq : q ∈ frontier (perronChartDisk p r)) :
    ‖extChartAt 𝓘(ℂ) p q - extChartAt 𝓘(ℂ) p p‖ = r := by
  set e := extChartAt 𝓘(ℂ) p with he
  set c := e p with hc
  have hqcl : q ∈ closure (perronChartDisk p r) := frontier_subset_closure hq
  have hle : ‖e q - c‖ ≤ r :=
    norm_extChartAt_sub_le_of_mem_closure_perronChartDisk hr hclosed hqcl
  have hqnot : q ∉ perronChartDisk p r := by
    have hq' := hq
    rw [(isOpen_perronChartDisk p r).frontier_eq] at hq'
    exact hq'.2
  have hge : r ≤ ‖e q - c‖ := by
    by_contra hlt
    have hlt' : ‖e q - c‖ < r := lt_of_not_ge hlt
    apply hqnot
    have hclsub := closure_chartDisk_subset_image_closedBall hr hclosed
    rcases hclsub hqcl with ⟨w, hw, hqeq⟩
    have hwt : w ∈ e.target := hclosed hw
    have hqsrc : q ∈ e.source := by
      rw [← hqeq]
      exact e.map_target hwt
    refine ⟨hqsrc, ?_⟩
    change e q ∈ Metric.ball c r
    rw [Metric.mem_ball, dist_eq_norm]
    have heq : e q = w := by
      rw [← hqeq, e.right_inv hwt]
    simpa [heq] using hlt' 
  exact le_antisymm hle hge

/-- The closure of a canonical chart disk with the closed coordinate ball in the chart
target is compact. -/
lemma isCompact_closure_perronChartDisk {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] {p : X} {r : ℝ} (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p p) r ⊆ (extChartAt 𝓘(ℂ) p).target) :
    IsCompact (closure (perronChartDisk p r)) := by
  set e := extChartAt 𝓘(ℂ) p
  have hsub := closure_chartDisk_subset_image_closedBall hr hclosed
  have himg : IsCompact (e.symm '' Metric.closedBall (e p) r) :=
    (isCompact_closedBall (e p) r).image_of_continuousOn
      ((continuousOn_extChartAt_symm p).mono hclosed)
  exact himg.of_isClosed_subset isClosed_closure hsub

/-- Continuity of the logarithmic pole function at points of the chart source away from
the pole. -/
lemma continuousAt_poleHarm {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {p₀ p : X} (hp : p ∈ (extChartAt 𝓘(ℂ) p₀).source)
    (hne : extChartAt 𝓘(ℂ) p₀ p ≠ extChartAt 𝓘(ℂ) p₀ p₀) :
    ContinuousAt (fun q => poleHarm p₀ q) p := by
  set e := extChartAt 𝓘(ℂ) p₀ with he
  have hcont_e : ContinuousAt e p :=
    (continuousOn_extChartAt (I := 𝓘(ℂ)) p₀).continuousAt
      ((isOpen_extChartAt_source (I := 𝓘(ℂ)) p₀).mem_nhds hp)
  have hne' : e p - e p₀ ≠ 0 := sub_ne_zero.mpr hne
  have hnorm : ContinuousAt (fun q => ‖e q - e p₀‖) p :=
    (hcont_e.sub continuousAt_const).norm
  have hlog : ContinuousAt (fun q => Real.log ‖e q - e p₀‖) p :=
    ContinuousAt.comp' (f := fun q => ‖e q - e p₀‖)
      (Real.continuousAt_log (norm_ne_zero_iff.mpr hne')) hnorm
  have hfun : (fun q => poleHarm p₀ q) = (fun q => Real.log ‖e q - e p₀‖) := by
    funext q
    simp [poleHarm, he]
  rwa [hfun]

/-- The inverse canonical chart maps the coordinate ball onto the chart disk. -/
lemma image_ball_extChartAt_symm {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] {p : X} {r : ℝ} (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p p) r ⊆ (extChartAt 𝓘(ℂ) p).target) :
    (extChartAt 𝓘(ℂ) p).symm '' Metric.ball (extChartAt 𝓘(ℂ) p p) r =
      perronChartDisk p r := by
  set e := extChartAt 𝓘(ℂ) p
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hwt : w ∈ e.target := hclosed (Metric.ball_subset_closedBall hw)
    refine ⟨e.map_target hwt, ?_⟩
    change e (e.symm w) ∈ Metric.ball (e p) r
    rwa [e.right_inv hwt]
  · rintro ⟨hxsrc, hxball⟩
    exact ⟨e x, hxball, e.left_inv hxsrc⟩

/-- The closure of a canonical chart disk is the inverse-chart image of the closed
coordinate ball. -/
lemma closure_perronChartDisk_eq_image_closedBall {X : Type*} [TopologicalSpace X]
    [T2Space X] [ChartedSpace ℂ X] {p : X} {r : ℝ} (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p p) r ⊆ (extChartAt 𝓘(ℂ) p).target) :
    closure (perronChartDisk p r) =
      (extChartAt 𝓘(ℂ) p).symm '' Metric.closedBall (extChartAt 𝓘(ℂ) p p) r := by
  set e := extChartAt 𝓘(ℂ) p
  apply Subset.antisymm
  · exact closure_chartDisk_subset_image_closedBall hr hclosed
  · have hball : e.symm '' Metric.ball (e p) r = perronChartDisk p r :=
      image_ball_extChartAt_symm hr hclosed
    have hcont : ContinuousOn e.symm (closure (Metric.ball (e p) r)) := by
      rw [closure_ball (e p) hr.ne']
      exact (continuousOn_extChartAt_symm (I := 𝓘(ℂ)) p).mono hclosed
    have himg := hcont.image_closure (f := e.symm) (s := Metric.ball (e p) r)
    rw [closure_ball (e p) hr.ne', hball] at himg
    exact himg

/-- The planar annulus between radii `r` and `R` is preconnected. -/
lemma isPreconnected_planar_annulus (c : ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    IsPreconnected (Metric.ball c R \ Metric.closedBall c r) := by
  classical
  let S : Set (ℝ × ℂ) := Set.Ioo r R ×ˢ Metric.sphere (0 : ℂ) 1
  have hSpre : IsPreconnected S := by
    refine IsPreconnected.prod isPreconnected_Ioo ?_
    have hsphere : IsConnected (Metric.sphere (0 : ℂ) 1) :=
      isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 (by norm_num)
    exact hsphere.isPreconnected
  let Φ : ℝ × ℂ → ℂ := fun p => c + (p.1 : ℂ) * p.2
  have hΦcont : Continuous Φ := by fun_prop
  have hpre : IsPreconnected (Φ '' S) := hSpre.image Φ hΦcont.continuousOn
  have himage : Φ '' S = Metric.ball c R \ Metric.closedBall c r := by
    ext z
    constructor
    · rintro ⟨⟨ρ, u⟩, ⟨hρ, hu⟩, rfl⟩
      have hnorm_u : ‖u‖ = 1 := by
        have := Metric.mem_sphere.mp hu
        simpa using this
      have hnorm : ‖c + (ρ : ℂ) * u - c‖ = ρ := by
        have hsub : c + (ρ : ℂ) * u - c = (ρ : ℂ) * u := by ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_trans hr hρ.1),
          hnorm_u, mul_one]
      constructor
      · rw [Metric.mem_ball, dist_eq_norm, hnorm]
        exact hρ.2
      · intro hcl
        have hd : dist (c + (ρ : ℂ) * u) c ≤ r := Metric.mem_closedBall.mp hcl
        rw [dist_eq_norm, hnorm] at hd
        linarith [hρ.1]
    · intro hz
      have hzball : dist z c < R := Metric.mem_ball.mp hz.1
      have hznot : r < dist z c := by
        by_contra hle
        exact hz.2 (Metric.mem_closedBall.mpr (le_of_not_gt hle))
      set ρ : ℝ := dist z c with hρdef
      have hρ_mem : ρ ∈ Set.Ioo r R := ⟨hznot, hzball⟩
      have hρ_pos : 0 < ρ := lt_trans hr hρ_mem.1
      let u : ℂ := (((ρ : ℝ) : ℂ)⁻¹) * (z - c)
      have hρc : ((ρ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hρ_pos)
      have hz_dist : ‖z - c‖ = ρ := by
        rw [hρdef, dist_eq_norm]
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos,
          hz_dist]
        field_simp [hρc]
      have hu_mem : u ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        exact hu_norm
      refine ⟨⟨ρ, u⟩, ⟨hρ_mem, hu_mem⟩, ?_⟩
      have hcz : c + (ρ : ℂ) * u = z := by
        dsimp [u]
        field_simp [hρc]
        ring
      exact hcz
  rwa [himage] at hpre

/-- The surface annulus `D₀ \ closure D₁` is preconnected. -/
lemma isPreconnected_perronChartDisk_sdiff_closure
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {p : X} {r₁ r₀ : ℝ} (hr₁ : 0 < r₁) (hr₁₀ : r₁ < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p p) r₀ ⊆
      (extChartAt 𝓘(ℂ) p).target) :
    IsPreconnected (perronChartDisk p r₀ \ closure (perronChartDisk p r₁)) := by
  classical
  set e := extChartAt 𝓘(ℂ) p with he
  have hr₀ : 0 < r₀ := lt_trans hr₁ hr₁₀
  have hclosed₁ : Metric.closedBall (e p) r₁ ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hr₁₀.le).trans hclosed₀
  have hpreC : IsPreconnected (Metric.ball (e p) r₀ \ Metric.closedBall (e p) r₁) :=
    isPreconnected_planar_annulus (e p) hr₁ hr₁₀
  have hcont : ContinuousOn e.symm (Metric.ball (e p) r₀ \ Metric.closedBall (e p) r₁) :=
    (continuousOn_extChartAt_symm (I := 𝓘(ℂ)) p).mono
      (fun z hz => hclosed₀ (Metric.ball_subset_closedBall hz.1))
  have himage := hpreC.image e.symm hcont
  have h0 : e.symm '' Metric.ball (e p) r₀ = perronChartDisk p r₀ :=
    image_ball_extChartAt_symm hr₀ hclosed₀
  have h1 : e.symm '' Metric.closedBall (e p) r₁ = closure (perronChartDisk p r₁) :=
    (closure_perronChartDisk_eq_image_closedBall hr₁ hclosed₁).symm
  have hEq : e.symm '' (Metric.ball (e p) r₀ \ Metric.closedBall (e p) r₁) =
      perronChartDisk p r₀ \ closure (perronChartDisk p r₁) := by
    ext x
    constructor
    · rintro ⟨w, ⟨hw0, hwnot⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← h0]
        exact ⟨w, hw0, rfl⟩
      · intro hmem
        rw [← h1] at hmem
        rcases hmem with ⟨v, hv, hveq⟩
        have hvt : v ∈ e.target := hclosed₁ hv
        have hwt : w ∈ e.target := hclosed₀ (Metric.ball_subset_closedBall hw0)
        have hvw : v = w := by
          calc v = e (e.symm v) := (e.right_inv hvt).symm
            _ = e (e.symm w) := by rw [hveq]
            _ = w := e.right_inv hwt
        exact hwnot (hvw ▸ hv)
    · intro hx
      rcases hx with ⟨hxD0, hxnot⟩
      rw [← h0] at hxD0
      rcases hxD0 with ⟨w, hw0, rfl⟩
      refine ⟨w, ⟨hw0, ?_⟩, rfl⟩
      intro hwcl
      apply hxnot
      rw [← h1]
      exact ⟨w, hwcl, rfl⟩
  rwa [hEq] at himage

/-- The annulus between two canonical chart disks is nonempty. -/
lemma exists_mem_perronChartDisk_sdiff_closure
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {p₀ : X} {r₁ r₀ : ℝ} (hr₁ : 0 < r₁) (hr₁₀ : r₁ < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target) :
    ∃ p, p ∈ perronChartDisk p₀ r₀ \ closure (perronChartDisk p₀ r₁) := by
  classical
  set e := extChartAt 𝓘(ℂ) p₀ with he
  set c := e p₀ with hc
  set m : ℝ := (r₁ + r₀) / 2 with hm
  have hm_gt : r₁ < m := by dsimp [m]; linarith
  have hm_lt : m < r₀ := by dsimp [m]; linarith
  have hm_pos : 0 < m := lt_trans hr₁ hm_gt
  let w : ℂ := c + ((m : ℝ) : ℂ)
  have hdist : dist w c = m := by
    rw [dist_eq_norm]
    have hsub : w - c = ((m : ℝ) : ℂ) := by dsimp [w]; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm_pos]
  have hwball : w ∈ Metric.ball c r₀ := by
    rw [Metric.mem_ball, hdist]
    exact hm_lt
  have hw_not_closed : w ∉ Metric.closedBall c r₁ := by
    intro h
    have hd : dist w c ≤ r₁ := Metric.mem_closedBall.mp h
    rw [hdist] at hd
    linarith
  have hw_target : w ∈ e.target := hclosed₀ (Metric.ball_subset_closedBall hwball)
  have hclosed₁ : Metric.closedBall c r₁ ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hr₁₀.le).trans hclosed₀
  refine ⟨e.symm w, ⟨?_, ?_⟩⟩
  · refine ⟨e.map_target hw_target, ?_⟩
    change e (e.symm w) ∈ Metric.ball c r₀
    rw [e.right_inv hw_target]
    exact hwball
  · intro hmem
    rcases closure_chartDisk_subset_image_closedBall hr₁ hclosed₁ hmem with ⟨v, hv, hveq⟩
    have hvt : v ∈ e.target := hclosed₁ hv
    have hvw : v = w := by
      calc v = e (e.symm v) := (e.right_inv hvt).symm
        _ = e (e.symm w) := by rw [hveq]
        _ = w := e.right_inv hw_target
    exact hw_not_closed (hvw ▸ hv)

/-- Removing the closure of an inner canonical chart disk from a connected open set
containing the closure of a larger concentric chart disk leaves a connected open set. -/
theorem isConnected_sdiff_closure_perronChartDisk
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [LocallyConnectedSpace X]
    {Ω : Set X} (hΩ : IsOpen Ω) (hΩconn : IsConnected Ω)
    {p₀ : X} {r₁ r₀ : ℝ} (hr₁ : 0 < r₁) (hr₁₀ : r₁ < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hclD₀ : closure (perronChartDisk p₀ r₀) ⊆ Ω) :
    IsConnected (Ω \ closure (perronChartDisk p₀ r₁)) := by
  classical
  set D₀ : Set X := perronChartDisk p₀ r₀ with hD₀def
  set D₁ : Set X := perronChartDisk p₀ r₁ with hD₁def
  set K : Set X := closure D₁ with hKdef
  set A : Set X := Ω \ K with hAdef
  set B : Set X := D₀ \ K with hBdef
  have hK_sub_D₀ : K ⊆ D₀ := closure_chartDisk_subset_chartDisk hr₁ hr₁₀ hclosed₀
  have hD₀_sub_Ω : D₀ ⊆ Ω := subset_closure.trans hclD₀
  have hAopen : IsOpen A := hΩ.sdiff isClosed_closure
  have hBpre : IsPreconnected B :=
    isPreconnected_perronChartDisk_sdiff_closure hr₁ hr₁₀ hclosed₀
  have hB_sub_A : B ⊆ A := fun p hp => ⟨hD₀_sub_Ω hp.1, hp.2⟩
  obtain ⟨x₀, hx₀B⟩ := exists_mem_perronChartDisk_sdiff_closure hr₁ hr₁₀ hclosed₀
  have hx₀A : x₀ ∈ A := hB_sub_A hx₀B
  set W : Set X := connectedComponentIn A x₀ with hWdef
  have hWopen : IsOpen W := hAopen.connectedComponentIn
  have hW_sub_A : W ⊆ A := connectedComponentIn_subset A x₀
  have hB_sub_W : B ⊆ W := hBpre.subset_connectedComponentIn hx₀B hB_sub_A
  let F : Set X := A \ W
  have hF_sub_Ω : F ⊆ Ω := fun x hx => hx.1.1
  have hF_sub_ΩD₀ : F ⊆ Ω \ D₀ := by
    intro x hx
    refine ⟨hx.1.1, ?_⟩
    intro hxD₀
    have hxB : x ∈ B := ⟨hxD₀, hx.1.2⟩
    exact hx.2 (hB_sub_W hxB)
  have hFopen : IsOpen F := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    let C : Set X := connectedComponentIn A y
    have hyA : y ∈ A := hy.1
    have hCopen : IsOpen C := hAopen.connectedComponentIn
    have hyC : y ∈ C := mem_connectedComponentIn hyA
    refine ⟨C, ?_, hCopen, hyC⟩
    intro z hzC
    refine ⟨connectedComponentIn_subset A y hzC, ?_⟩
    intro hzW
    have hCW : C = W := by
      calc C = connectedComponentIn A z := connectedComponentIn_eq hzC
        _ = W := (connectedComponentIn_eq hzW).symm
    have hyW : y ∈ W := hCW ▸ hyC
    exact hy.2 hyW
  have hUF_eq : Ω \ F = D₀ ∪ W := by
    ext x
    constructor
    · intro hx
      have hxΩ : x ∈ Ω := hx.1
      have hxnotF : x ∉ F := hx.2
      by_cases hxK : x ∈ K
      · left
        exact hK_sub_D₀ hxK
      · right
        have hxA : x ∈ A := ⟨hxΩ, hxK⟩
        by_contra hxnotW
        exact hxnotF ⟨hxA, hxnotW⟩
    · intro hx
      have hxΩ : x ∈ Ω := by
        rcases hx with hxD₀ | hxW
        · exact hD₀_sub_Ω hxD₀
        · exact (hW_sub_A hxW).1
      refine ⟨hxΩ, ?_⟩
      intro hxF
      rcases hx with hxD₀ | hxW
      · exact (hF_sub_ΩD₀ hxF).2 hxD₀
      · exact hxF.2 hxW
  have hUFopen : IsOpen (Ω \ F) := by
    rw [hUF_eq]
    exact (isOpen_perronChartDisk p₀ r₀).union hWopen
  have hdisj : Disjoint (Ω \ F) F := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hx1.2 hx2
  have hcover : Ω ⊆ (Ω \ F) ∪ F := by
    intro x hx
    by_cases hxF : x ∈ F
    · exact Or.inr hxF
    · exact Or.inl ⟨hx, hxF⟩
  have hUF_nonempty : (Ω ∩ (Ω \ F)).Nonempty := by
    refine ⟨x₀, ?_, ?_⟩
    · exact hx₀A.1
    · exact ⟨hx₀A.1, fun hF => hF.2 (mem_connectedComponentIn hx₀A)⟩
  have hΩ_sub_UF : Ω ⊆ Ω \ F :=
    hΩconn.isPreconnected.subset_left_of_subset_union hUFopen hFopen hdisj hcover hUF_nonempty
  have hF_empty : F = ∅ := by
    apply Set.eq_empty_of_subset_empty
    intro x hxF
    have hxΩ : x ∈ Ω := hF_sub_Ω hxF
    have hxUF := hΩ_sub_UF hxΩ
    exact hxUF.2 hxF
  have hA_sub_W : A ⊆ W := by
    intro x hx
    by_contra hxnotW
    have hxF : x ∈ F := ⟨hx, hxnotW⟩
    rw [hF_empty] at hxF
    exact hxF
  have hA_eq_W : A = W := Set.Subset.antisymm hA_sub_W hW_sub_A
  have hWconn : IsConnected W := isConnected_connectedComponentIn_iff.mpr hx₀A
  simpa [hA_eq_W] using hWconn

/-- Harmonicity of `poleHarm p₀ · - C` on the punctured canonical chart disk. -/
lemma harmonicOnCharts_poleHarm_sub_const
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {p₀ : X} {r₀ : ℝ} (C : ℝ)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target) :
    HarmonicOnCharts (perronChartDisk p₀ r₀ \ {p₀})
      (fun p => poleHarm p₀ p - C) := by
  classical
  set e₀ := extChartAt 𝓘(ℂ) p₀ with he₀
  set c₀ := e₀ p₀ with hc₀
  have hsrc₀ : perronChartDisk p₀ r₀ ⊆ e₀.source := perronChartDisk_subset_source p₀ r₀
  have hUopen : IsOpen (perronChartDisk p₀ r₀ \ {p₀}) :=
    (isOpen_perronChartDisk p₀ r₀).sdiff isClosed_singleton
  intro p hp
  obtain ⟨R, hR, hclosedp, hsubp⟩ := exists_perronRadius_disk_subset p _ hUopen hp
  set ep := extChartAt 𝓘(ℂ) p with hep
  let φ : ℂ → ℂ := fun q => e₀ (ep.symm q)
  have hφdiff : DifferentiableOn ℂ φ (Metric.ball (ep p) R) := by
    intro q hq
    have hqt : q ∈ ep.target := hclosedp (Metric.ball_subset_closedBall hq)
    have hqs : ep.symm q ∈ perronChartDisk p R :=
      extChartAt_symm_mem_perronChartDisk hclosedp hq
    have hqsrc : ep.symm q ∈ e₀.source := hsrc₀ (hsubp hqs).1
    exact (differentiableAt_extChartAt_comp_symm p₀ p hqt hqsrc).differentiableWithinAt
  have hφmaps : MapsTo φ (Metric.ball (ep p) R) ({c₀}ᶜ) := by
    intro q hq
    have hqs : ep.symm q ∈ perronChartDisk p R :=
      extChartAt_symm_mem_perronChartDisk hclosedp hq
    have hmemU := hsubp hqs
    have hqsrc : ep.symm q ∈ e₀.source := hsrc₀ hmemU.1
    have hqne : ep.symm q ≠ p₀ := fun h => hmemU.2 (by simp [h])
    intro hzero
    have heq : e₀ (ep.symm q) = e₀ p₀ := hzero
    have := congrArg e₀.symm heq
    rw [e₀.left_inv hqsrc, extChartAt_to_inv] at this
    exact hqne this
  have hlogharm : InnerProductSpace.HarmonicOnNhd
      (fun w : ℂ => Real.log ‖w - c₀‖) ({c₀}ᶜ) :=
    harmonicOnNhd_log_norm_sub isOpen_compl_singleton (by simp)
  have hcomp : InnerProductSpace.HarmonicOnNhd
      (fun q => Real.log ‖φ q - c₀‖) (Metric.ball (ep p) R) :=
    harmonicOnNhd_comp_differentiableOn Metric.isOpen_ball isOpen_compl_singleton
      hlogharm hφdiff hφmaps
  have hcomp' : InnerProductSpace.HarmonicOnNhd
      (fun q => Real.log ‖φ q - c₀‖ - C) (Metric.ball (ep p) R) :=
    hcomp.sub (InnerProductSpace.harmonicOnNhd_const C)
  have hfun : (fun q => poleHarm p₀ (ep.symm q) - C) =
      (fun q => Real.log ‖φ q - c₀‖ - C) := by
    funext q
    rfl
  refine ⟨R, hR, hclosedp, hsubp, ?_⟩
  rw [hfun]
  exact hcomp'


/-! ## Gluing a Perron function into a Green-family member -/

/-- **Gluing lemma for the Green family.**  Suppose `h` is harmonic on the annulus
`A = Ω \ closure D₁`, nonpositive and bounded below by `-1` there, and satisfies the
quantitative boundary inequalities encoded by `hinner`, `houter` and `hpole_upper`.
Then gluing the logarithmic pole `poleHarm p₀ - C` inside `D₁` with `max (poleHarm p₀ - C)
(K h)` in the annulus `D₂ \ D₁` and `K h` on `Ω \ D₂` produces a member of
`GreenFamily Ω p₀ r₀` with both a lower pole bound and a uniform lower bound away from
`p₀`. -/
theorem greenFamilyLowerPoleBound_of_gluingData
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {Ω : Set X} (hΩ : IsOpen Ω) {p₀ : X} (hp₀ : p₀ ∈ Ω)
    {r₁ r₂ r₀ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₀ : r₂ < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hD₀ : perronChartDisk p₀ r₀ ⊆ Ω)
    {h : X → ℝ}
    (hh_harm : HarmonicOnCharts (Ω \ closure (perronChartDisk p₀ r₁)) h)
    (hh_nonpos : ∀ p ∈ Ω \ closure (perronChartDisk p₀ r₁), h p ≤ 0)
    (hh_ge : ∀ p ∈ Ω \ closure (perronChartDisk p₀ r₁), -1 ≤ h p)
    {K C : ℝ} (hK : 0 < K)
    (hC : Real.log r₀ ≤ C)
    (hinner : ∃ V : Set X, IsOpen V ∧ frontier (perronChartDisk p₀ r₁) ⊆ V ∧
      ∀ p ∈ V ∩ (perronChartDisk p₀ r₂ \ perronChartDisk p₀ r₁),
        K * h p ≤ poleHarm p₀ p - C)
    (houter : ∃ W : Set X, IsOpen W ∧ frontier (perronChartDisk p₀ r₂) ⊆ W ∧
      ∀ p ∈ W ∩ (perronChartDisk p₀ r₂ \ closure (perronChartDisk p₀ r₁)),
        poleHarm p₀ p - C ≤ K * h p)
    (hpole_upper : ∀ p ∈ perronChartDisk p₀ r₀ \ closure (perronChartDisk p₀ r₁),
      K * h p ≤ Real.log r₁ - Real.log r₀) :
    ∃ u ∈ GreenFamily Ω p₀ r₀, ∃ C_low : ℝ,
      (∀ p ∈ perronChartDisk p₀ r₀ \ {p₀},
        Real.log ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ - C_low ≤ u p) ∧
      (∃ K_low : ℝ, ∀ p ∈ Ω \ perronChartDisk p₀ r₁, -K_low ≤ u p) := by
  classical
  set e := extChartAt 𝓘(ℂ) p₀ with he
  set c := e p₀ with hc
  let D1 : Set X := perronChartDisk p₀ r₁
  let D2 : Set X := perronChartDisk p₀ r₂
  let D0 : Set X := perronChartDisk p₀ r₀
  let A : Set X := Ω \ closure D1
  let uin : X → ℝ := fun p => poleHarm p₀ p - C
  let u : X → ℝ := fun p =>
    if p ∉ Ω then 0 else if p ∈ D1 then uin p
    else if p ∈ D2 then max (uin p) (K * h p) else K * h p
  have hD2_sub_D0 : D2 ⊆ D0 := perronChartDisk_mono hr₂₀.le
  have hD1_sub_D2 : D1 ⊆ D2 := perronChartDisk_mono hr₁₂.le
  have hD1_sub_D0 : D1 ⊆ D0 := hD1_sub_D2.trans hD2_sub_D0
  have hclosed₂ : Metric.closedBall c r₂ ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hr₂₀.le).trans hclosed₀
  have hclosed₁ : Metric.closedBall c r₁ ⊆ e.target :=
    (Metric.closedBall_subset_closedBall (le_trans hr₁₂.le hr₂₀.le)).trans hclosed₀
  have hclD1_sub_D2 : closure D1 ⊆ D2 :=
    closure_chartDisk_subset_chartDisk hr₁ hr₁₂ hclosed₂
  have hclD1_sub_D0 : closure D1 ⊆ D0 := hclD1_sub_D2.trans hD2_sub_D0
  have hclD2_sub_D0 : closure D2 ⊆ D0 :=
    closure_chartDisk_subset_chartDisk (lt_trans hr₁ hr₁₂) hr₂₀ hclosed₀
  have hD2_sub_Ω : D2 ⊆ Ω := hD2_sub_D0.trans hD₀
  have hD1_sub_Ω : D1 ⊆ Ω := hD1_sub_D0.trans hD₀
  have hAopen : IsOpen A := hΩ.sdiff isClosed_closure
  obtain ⟨V, hVopen, hfront₁_sub_V, hVineq⟩ := hinner
  obtain ⟨W, hWopen, hfront₂_sub_W, hWineq⟩ := houter
  let W' : Set X := W ∩ (closure D1)ᶜ ∩ D0
  have hW'open : IsOpen W' :=
    (hWopen.inter isClosed_closure.isOpen_compl).inter (isOpen_perronChartDisk p₀ r₀)
  have hfront₂_sub_W' : frontier D2 ⊆ W' := by
    intro q hq
    have hqclD2 : q ∈ closure D2 := frontier_subset_closure hq
    have hqD0 : q ∈ D0 := hclD2_sub_D0 hqclD2
    have hnorm2 : ‖e q - c‖ = r₂ :=
      norm_extChartAt_sub_eq_of_mem_frontier_perronChartDisk (lt_trans hr₁ hr₁₂) hclosed₂ hq
    have hqnotclD1 : q ∉ closure D1 := by
      intro hqcl₁
      have hle1 : ‖e q - c‖ ≤ r₁ :=
        norm_extChartAt_sub_le_of_mem_closure_perronChartDisk hr₁ hclosed₁ hqcl₁
      linarith
    exact ⟨⟨hfront₂_sub_W hq, hqnotclD1⟩, hqD0⟩
  let U : Set X := Ω \ {p₀}
  have hUopen : IsOpen U := hΩ.sdiff isClosed_singleton
  let U1 : Set X := D1 \ {p₀}
  let Uin : Set X := (V ∩ D2) \ {p₀}
  let Umid : Set X := D2 \ closure D1
  let UW : Set X := W'
  let Uout : Set X := Ω \ closure D2
  have hU1open : IsOpen U1 := (isOpen_perronChartDisk p₀ r₁).sdiff isClosed_singleton
  have hUinopen : IsOpen Uin :=
    (hVopen.inter (isOpen_perronChartDisk p₀ r₂)).sdiff isClosed_singleton
  have hUmidopen : IsOpen Umid := (isOpen_perronChartDisk p₀ r₂).sdiff isClosed_closure
  have hUWopen : IsOpen UW := hW'open
  have hUoutopen : IsOpen Uout := hΩ.sdiff isClosed_closure
  have hp0memD1 : p₀ ∈ D1 := center_mem_perronChartDisk hr₁
  have hp0clD1 : p₀ ∈ closure D1 := subset_closure hp0memD1
  have hp0memD2 : p₀ ∈ D2 := center_mem_perronChartDisk (lt_trans hr₁ hr₁₂)
  have hp0clD2 : p₀ ∈ closure D2 := subset_closure hp0memD2
  have hU1_sub_U : U1 ⊆ U := by
    intro p hp; exact ⟨hD1_sub_Ω hp.1, hp.2⟩
  have hUin_sub_U : Uin ⊆ U := by
    intro p hp; exact ⟨hD2_sub_Ω hp.1.2, hp.2⟩
  have hUmid_sub_U : Umid ⊆ U := by
    intro p hp
    refine ⟨hD2_sub_Ω hp.1, ?_⟩
    intro hmem
    have hpeq : p = p₀ := by simpa using hmem
    apply hp.2
    rw [hpeq]
    exact hp0clD1
  have hUW_sub_U : UW ⊆ U := by
    intro p hp
    have hpD0 : p ∈ D0 := hp.2
    have hpnotcl1 : p ∉ closure D1 := hp.1.2
    refine ⟨hD₀ hpD0, ?_⟩
    intro hmem
    have hpeq : p = p₀ := by simpa using hmem
    apply hpnotcl1
    rw [hpeq]
    exact hp0clD1
  have hUout_sub_U : Uout ⊆ U := by
    intro p hp
    refine ⟨hp.1, ?_⟩
    intro hmem
    have hpeq : p = p₀ := by simpa using hmem
    apply hp.2
    rw [hpeq]
    exact hp0clD2
  have hu_eq_U1 : ∀ p ∈ U1, u p = uin p := by
    intro p hp
    have hpΩ : p ∈ Ω := hD1_sub_Ω hp.1
    simp [u, hpΩ, hp.1]
  have hu_eq_Uin : ∀ p ∈ Uin, u p = uin p := by
    intro p hp
    have hpV : p ∈ V := hp.1.1
    have hpD2 : p ∈ D2 := hp.1.2
    have hpΩ : p ∈ Ω := hD2_sub_Ω hpD2
    by_cases hpD1 : p ∈ D1
    · simp [u, hpΩ, hpD1]
    · have hineq := hVineq p ⟨hpV, hpD2, hpD1⟩
      have hmax : max (uin p) (K * h p) = uin p := max_eq_left hineq
      simp [u, hpΩ, hpD1, hpD2, hmax]
  have hu_eq_Umid : ∀ p ∈ Umid, u p = max (uin p) (K * h p) := by
    intro p hp
    have hpD2 : p ∈ D2 := hp.1
    have hpnotD1 : p ∉ D1 := fun h => hp.2 (subset_closure h)
    have hpΩ : p ∈ Ω := hD2_sub_Ω hpD2
    simp [u, hpΩ, hpnotD1, hpD2]
  have hu_eq_UW : ∀ p ∈ UW, u p = K * h p := by
    intro p hp
    have hpW : p ∈ W := hp.1.1
    have hpnotcl1 : p ∉ closure D1 := hp.1.2
    have hpD0 : p ∈ D0 := hp.2
    have hpnotD1 : p ∉ D1 := fun h => hpnotcl1 (subset_closure h)
    have hpΩ : p ∈ Ω := hD₀ hpD0
    by_cases hpD2 : p ∈ D2
    · have hineq := hWineq p ⟨hpW, hpD2, hpnotcl1⟩
      have hmax : max (uin p) (K * h p) = K * h p := max_eq_right hineq
      simp [u, hpΩ, hpnotD1, hpD2, hmax]
    · simp [u, hpΩ, hpnotD1, hpD2]
  have hu_eq_Uout : ∀ p ∈ Uout, u p = K * h p := by
    intro p hp
    have hpΩ : p ∈ Ω := hp.1
    have hpnotcl2 : p ∉ closure D2 := hp.2
    have hpnotD2 : p ∉ D2 := fun h => hpnotcl2 (subset_closure h)
    have hpnotD1 : p ∉ D1 := fun h =>
      hpnotcl2 (closure_mono hD1_sub_D2 (subset_closure h))
    simp [u, hpΩ, hpnotD1, hpnotD2]
  have hcover : ∀ p ∈ U, p ∈ U1 ∨ p ∈ Uin ∨ p ∈ Umid ∨ p ∈ UW ∨ p ∈ Uout := by
    intro p hp
    have hpΩ : p ∈ Ω := hp.1
    have hpnotp0 : p ∉ {p₀} := hp.2
    by_cases hpD1 : p ∈ D1
    · exact Or.inl ⟨hpD1, hpnotp0⟩
    · by_cases hpcl1 : p ∈ closure D1
      · have hpfront1 : p ∈ frontier D1 := by
          rw [(isOpen_perronChartDisk p₀ r₁).frontier_eq]
          exact ⟨hpcl1, hpD1⟩
        have hpV : p ∈ V := hfront₁_sub_V hpfront1
        have hpD2 : p ∈ D2 := hclD1_sub_D2 hpcl1
        exact Or.inr (Or.inl ⟨⟨hpV, hpD2⟩, hpnotp0⟩)
      · by_cases hpD2 : p ∈ D2
        · exact Or.inr (Or.inr (Or.inl ⟨hpD2, hpcl1⟩))
        · by_cases hpW : p ∈ W'
          · exact Or.inr (Or.inr (Or.inr (Or.inl hpW)))
          · have hpcl2 : p ∉ closure D2 := by
              intro hcl2
              have hpfront2 : p ∈ frontier D2 := by
                rw [(isOpen_perronChartDisk p₀ r₂).frontier_eq]
                exact ⟨hcl2, hpD2⟩
              exact hpW (hfront₂_sub_W' hpfront2)
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hpΩ, hpcl2⟩)))
  have huin_harm : HarmonicOnCharts (D0 \ {p₀}) uin :=
    harmonicOnCharts_poleHarm_sub_const (p₀ := p₀) (r₀ := r₀) C hclosed₀
  have huin_charts : SubharmonicOnCharts (D0 \ {p₀}) uin :=
    huin_harm.toSubharmonicOnCharts
  have hKh_charts : SubharmonicOnCharts A (fun p => K * h p) :=
    SubharmonicOnCharts.const_smul hK.le hh_harm.toSubharmonicOnCharts
  have hU1_sub_D0p : U1 ⊆ D0 \ {p₀} := by
    intro p hp; exact ⟨hD1_sub_D0 hp.1, hp.2⟩
  have hUin_sub_D0p : Uin ⊆ D0 \ {p₀} := by
    intro p hp; exact ⟨hD2_sub_D0 hp.1.2, hp.2⟩
  have hUmid_sub_A : Umid ⊆ A := by
    intro p hp; exact ⟨hD2_sub_Ω hp.1, hp.2⟩
  have hUmid_sub_D0p : Umid ⊆ D0 \ {p₀} := by
    intro p hp
    refine ⟨hD2_sub_D0 hp.1, ?_⟩
    intro hmem
    have hpeq : p = p₀ := Set.mem_singleton_iff.mp hmem
    apply hp.2
    rw [hpeq]
    exact hp0clD1
  have hUW_sub_A : UW ⊆ A := by
    intro p hp; exact ⟨hD₀ hp.2, hp.1.2⟩
  have hUout_sub_A : Uout ⊆ A := by
    intro p hp
    refine ⟨hp.1, ?_⟩
    intro hcl1
    exact hp.2 (closure_mono hD1_sub_D2 hcl1)
  -- Upper semicontinuity on each patch of the open cover.
  have hu_usc_U1 : UpperSemicontinuousOn u U1 := by
    have h := (huin_charts.mono hU1_sub_D0p hU1open).1
    exact UpperSemicontinuousOn.congr h (fun p hp => (hu_eq_U1 p hp).symm)
  have hu_usc_Uin : UpperSemicontinuousOn u Uin := by
    have h := (huin_charts.mono hUin_sub_D0p hUinopen).1
    exact UpperSemicontinuousOn.congr h (fun p hp => (hu_eq_Uin p hp).symm)
  have hu_usc_Umid : UpperSemicontinuousOn u Umid := by
    have hmax : SubharmonicOnCharts Umid (fun p => Max.max (uin p) (K * h p)) :=
      SubharmonicOnCharts.max
        (huin_charts.mono hUmid_sub_D0p hUmidopen)
        (hKh_charts.mono hUmid_sub_A hUmidopen)
    exact UpperSemicontinuousOn.congr hmax.1 (fun p hp => (hu_eq_Umid p hp).symm)
  have hu_usc_UW : UpperSemicontinuousOn u UW := by
    have h := (hKh_charts.mono hUW_sub_A hUWopen).1
    exact UpperSemicontinuousOn.congr h (fun p hp => (hu_eq_UW p hp).symm)
  have hu_usc_Uout : UpperSemicontinuousOn u Uout := by
    have h := (hKh_charts.mono hUout_sub_A hUoutopen).1
    exact UpperSemicontinuousOn.congr h (fun p hp => (hu_eq_Uout p hp).symm)
  have hu_usc_U : UpperSemicontinuousOn u U := by
    apply UpperSemicontinuousOn.of_local
    intro p hp
    rcases hcover p hp with h1 | hin | hmid | hW | hout
    · exact ⟨U1, hU1open, h1, hU1_sub_U, hu_usc_U1⟩
    · exact ⟨Uin, hUinopen, hin, hUin_sub_U, hu_usc_Uin⟩
    · exact ⟨Umid, hUmidopen, hmid, hUmid_sub_U, hu_usc_Umid⟩
    · exact ⟨UW, hUWopen, hW, hUW_sub_U, hu_usc_UW⟩
    · exact ⟨Uout, hUoutopen, hout, hUout_sub_U, hu_usc_Uout⟩
  -- Planarity in every canonical chart, checked locally on the same cover.
  have hu_planar : ∀ p ∈ U, ∀ R > 0,
      Metric.closedBall (extChartAt 𝓘(ℂ) p p) R ⊆ (extChartAt 𝓘(ℂ) p).target →
      perronChartDisk p R ⊆ U →
      SubharmonicOnPlanar (Metric.ball (extChartAt 𝓘(ℂ) p p) R)
        (fun w => u ((extChartAt 𝓘(ℂ) p).symm w)) := by
    intro p hp R hR hclosedp hsubp
    set ep := extChartAt 𝓘(ℂ) p with hep
    apply SubharmonicOnPlanar.of_local Metric.isOpen_ball
    intro z hz
    have hzT : z ∈ ep.target := hclosedp (Metric.ball_subset_closedBall hz)
    have hqU : ep.symm z ∈ U :=
      hsubp (extChartAt_symm_mem_perronChartDisk hclosedp hz)
    have hcont_symm : ContinuousAt ep.symm z :=
      (continuousOn_extChartAt_symm p).continuousAt
        ((isOpen_extChartAt_target (I := 𝓘(ℂ)) p).mem_nhds hzT)
    obtain ⟨ρR, hρR, hballR⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz
    rcases hcover (ep.symm z) hqU with h1 | hin | hmid | hW | hout
    · obtain ⟨δu, hδu, _hballTu, hplanu⟩ :=
        huin_harm.planar_subharmonic_at p hzT ⟨hD1_sub_D0 h1.1, h1.2⟩
      have hSnhd : ep.symm ⁻¹' U1 ∈ 𝓝 z :=
        hcont_symm.preimage_mem_nhds (hU1open.mem_nhds h1)
      obtain ⟨ρS, hρS, hballS⟩ := Metric.mem_nhds_iff.mp hSnhd
      let δ := min (min δu ρS) ρR
      have hδpos : 0 < δ := lt_min (lt_min hδu hρS) hρR
      refine ⟨δ, hδpos, ?_, ?_⟩
      · intro w hw
        exact hballR (Metric.ball_subset_ball (min_le_right _ _) hw)
      · have hplan_sub : SubharmonicOnPlanar (Metric.ball z δ)
            (fun w => uin (ep.symm w)) :=
          hplanu.mono
            (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
            Metric.isOpen_ball
        refine hplan_sub.congr ?_
        intro w hw
        have hwS : w ∈ Metric.ball z ρS :=
          Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw
        have hqw : ep.symm w ∈ U1 := hballS hwS
        exact (hu_eq_U1 (ep.symm w) hqw).symm
    · obtain ⟨δu, hδu, _hballTu, hplanu⟩ :=
        huin_harm.planar_subharmonic_at p hzT ⟨hD2_sub_D0 hin.1.2, hin.2⟩
      have hSnhd : ep.symm ⁻¹' Uin ∈ 𝓝 z :=
        hcont_symm.preimage_mem_nhds (hUinopen.mem_nhds hin)
      obtain ⟨ρS, hρS, hballS⟩ := Metric.mem_nhds_iff.mp hSnhd
      let δ := min (min δu ρS) ρR
      have hδpos : 0 < δ := lt_min (lt_min hδu hρS) hρR
      refine ⟨δ, hδpos, ?_, ?_⟩
      · intro w hw
        exact hballR (Metric.ball_subset_ball (min_le_right _ _) hw)
      · have hplan_sub : SubharmonicOnPlanar (Metric.ball z δ)
            (fun w => uin (ep.symm w)) :=
          hplanu.mono
            (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
            Metric.isOpen_ball
        refine hplan_sub.congr ?_
        intro w hw
        have hwS : w ∈ Metric.ball z ρS :=
          Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw
        have hqw : ep.symm w ∈ Uin := hballS hwS
        exact (hu_eq_Uin (ep.symm w) hqw).symm
    · have hqA : ep.symm z ∈ A := ⟨hD2_sub_Ω hmid.1, hmid.2⟩
      obtain ⟨δu, hδu, _hballTu, hplanu⟩ :=
        huin_harm.planar_subharmonic_at p hzT
          ⟨hD2_sub_D0 hmid.1, by
            intro hmem
            have hpeq : ep.symm z = p₀ := Set.mem_singleton_iff.mp hmem
            apply hmid.2
            rw [hpeq]
            exact hp0clD1⟩
      obtain ⟨δh, hδh, _hballTh, hplanh⟩ :=
        hh_harm.planar_subharmonic_at p hzT hqA
      have hplanKh : SubharmonicOnPlanar (Metric.ball z δh)
          (fun w => K * h (ep.symm w)) :=
        hplanh.const_smul hK.le
      have hSnhd : ep.symm ⁻¹' Umid ∈ 𝓝 z :=
        hcont_symm.preimage_mem_nhds (hUmidopen.mem_nhds hmid)
      obtain ⟨ρS, hρS, hballS⟩ := Metric.mem_nhds_iff.mp hSnhd
      let δ := min (min (min δu δh) ρS) ρR
      have hδpos : 0 < δ := lt_min (lt_min (lt_min hδu hδh) hρS) hρR
      refine ⟨δ, hδpos, ?_, ?_⟩
      · intro w hw
        exact hballR (Metric.ball_subset_ball (min_le_right _ _) hw)
      · have hδu_le : δ ≤ δu :=
          (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
        have hδh_le : δ ≤ δh :=
          (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
        have hplanu' := hplanu.mono (Metric.ball_subset_ball hδu_le) Metric.isOpen_ball
        have hplanKh' := hplanKh.mono (Metric.ball_subset_ball hδh_le) Metric.isOpen_ball
        have hmax := SubharmonicOnPlanar.max hplanu' hplanKh'
        refine hmax.congr ?_
        intro w hw
        have hwS : w ∈ Metric.ball z ρS :=
          Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw
        have hqw : ep.symm w ∈ Umid := hballS hwS
        exact (hu_eq_Umid (ep.symm w) hqw).symm
    · have hqW : ep.symm z ∈ W := hW.1.1
      have hqnotcl1 : ep.symm z ∉ closure D1 := hW.1.2
      have hqD0 : ep.symm z ∈ D0 := hW.2
      have hqA : ep.symm z ∈ A := ⟨hD₀ hqD0, hqnotcl1⟩
      obtain ⟨δh, hδh, _hballTh, hplanh⟩ :=
        hh_harm.planar_subharmonic_at p hzT hqA
      have hplanKh : SubharmonicOnPlanar (Metric.ball z δh)
          (fun w => K * h (ep.symm w)) :=
        hplanh.const_smul hK.le
      have hSnhd : ep.symm ⁻¹' UW ∈ 𝓝 z :=
        hcont_symm.preimage_mem_nhds (hUWopen.mem_nhds hW)
      obtain ⟨ρS, hρS, hballS⟩ := Metric.mem_nhds_iff.mp hSnhd
      let δ := min (min δh ρS) ρR
      have hδpos : 0 < δ := lt_min (lt_min hδh hρS) hρR
      refine ⟨δ, hδpos, ?_, ?_⟩
      · intro w hw
        exact hballR (Metric.ball_subset_ball (min_le_right _ _) hw)
      · have hplan_sub : SubharmonicOnPlanar (Metric.ball z δ)
            (fun w => K * h (ep.symm w)) :=
          hplanKh.mono
            (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
            Metric.isOpen_ball
        refine hplan_sub.congr ?_
        intro w hw
        have hwS : w ∈ Metric.ball z ρS :=
          Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw
        have hqw : ep.symm w ∈ UW := hballS hwS
        exact (hu_eq_UW (ep.symm w) hqw).symm
    · have hqΩ : ep.symm z ∈ Ω := hout.1
      have hqnotcl2 : ep.symm z ∉ closure D2 := hout.2
      have hqnotcl1 : ep.symm z ∉ closure D1 := by
        intro hcl1
        exact hqnotcl2 (closure_mono hD1_sub_D2 hcl1)
      have hqA : ep.symm z ∈ A := ⟨hqΩ, hqnotcl1⟩
      obtain ⟨δh, hδh, _hballTh, hplanh⟩ :=
        hh_harm.planar_subharmonic_at p hzT hqA
      have hplanKh : SubharmonicOnPlanar (Metric.ball z δh)
          (fun w => K * h (ep.symm w)) :=
        hplanh.const_smul hK.le
      have hSnhd : ep.symm ⁻¹' Uout ∈ 𝓝 z :=
        hcont_symm.preimage_mem_nhds (hUoutopen.mem_nhds hout)
      obtain ⟨ρS, hρS, hballS⟩ := Metric.mem_nhds_iff.mp hSnhd
      let δ := min (min δh ρS) ρR
      have hδpos : 0 < δ := lt_min (lt_min hδh hρS) hρR
      refine ⟨δ, hδpos, ?_, ?_⟩
      · intro w hw
        exact hballR (Metric.ball_subset_ball (min_le_right _ _) hw)
      · have hplan_sub : SubharmonicOnPlanar (Metric.ball z δ)
            (fun w => K * h (ep.symm w)) :=
          hplanKh.mono
            (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
            Metric.isOpen_ball
        refine hplan_sub.congr ?_
        intro w hw
        have hwS : w ∈ Metric.ball z ρS :=
          Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw
        have hqw : ep.symm w ∈ Uout := hballS hwS
        exact (hu_eq_Uout (ep.symm w) hqw).symm
  have hu_charts : SubharmonicOnCharts U u := ⟨hu_usc_U, hu_planar⟩
  have hu_sub : SubharmonicOn U u := hu_charts.toSubharmonicOn hUopen
  have huin_nonpos : ∀ p ∈ D0 \ {p₀}, uin p ≤ 0 := by
    intro p hp
    have hpD0 : p ∈ D0 := hp.1
    have hpne : p ≠ p₀ := by
      intro h; exact hp.2 (by simp [h])
    have hsrc : p ∈ e.source := perronChartDisk_subset_source p₀ r₀ hpD0
    have hnorm_lt : ‖e p - c‖ < r₀ := by
      have hd : dist (e p) c < r₀ := Metric.mem_ball.mp hpD0.2
      rwa [dist_eq_norm] at hd
    have hnorm_pos : 0 < ‖e p - c‖ := by
      apply norm_pos_iff.mpr
      intro hzero
      have heq : e p = c := sub_eq_zero.mp hzero
      have hval := congrArg e.symm heq
      rw [e.left_inv hsrc, extChartAt_to_inv] at hval
      exact hpne hval
    have hloglt : Real.log ‖e p - c‖ < Real.log r₀ :=
      Real.log_lt_log hnorm_pos hnorm_lt
    change Real.log ‖e p - c‖ - C ≤ 0
    linarith
  have hu_le_zero : ∀ p ∈ U, u p ≤ 0 := by
    intro p hp
    rcases hcover p hp with h1 | hin | hmid | hW | hout
    · rw [hu_eq_U1 p h1]
      exact huin_nonpos p ⟨hD1_sub_D0 h1.1, h1.2⟩
    · rw [hu_eq_Uin p hin]
      exact huin_nonpos p ⟨hD2_sub_D0 hin.1.2, hin.2⟩
    · rw [hu_eq_Umid p hmid]
      apply max_le
      · exact huin_nonpos p ⟨hD2_sub_D0 hmid.1, by
          intro hmem
          have hpeq : p = p₀ := by simpa using hmem
          apply hmid.2
          rw [hpeq]
          exact hp0clD1⟩
      · exact mul_nonpos_of_nonneg_of_nonpos hK.le
          (hh_nonpos p ⟨hD2_sub_Ω hmid.1, hmid.2⟩)
    · rw [hu_eq_UW p hW]
      exact mul_nonpos_of_nonneg_of_nonpos hK.le (hh_nonpos p (hUW_sub_A hW))
    · rw [hu_eq_Uout p hout]
      exact mul_nonpos_of_nonneg_of_nonpos hK.le (hh_nonpos p (hUout_sub_A hout))
  have hu_vanishing : ∀ p ∉ Ω, u p = 0 := by
    intro p hp
    simp [u, hp]
  have hu_pole_bound : ∀ p ∈ D0 \ {p₀},
      u p - Real.log ‖e p - c‖ ≤ -Real.log r₀ := by
    intro p hp
    have hpD0 : p ∈ D0 := hp.1
    have hpne : p ≠ p₀ := by
      intro h; exact hp.2 (by simp [h])
    have hpΩ : p ∈ Ω := hD₀ hpD0
    have hsrc : p ∈ e.source := perronChartDisk_subset_source p₀ r₀ hpD0
    have hnorm_lt : ‖e p - c‖ < r₀ := by
      have hd : dist (e p) c < r₀ := Metric.mem_ball.mp hpD0.2
      rwa [dist_eq_norm] at hd
    have hnorm_pos : 0 < ‖e p - c‖ := by
      apply norm_pos_iff.mpr
      intro hzero
      have heq : e p = c := sub_eq_zero.mp hzero
      have hval := congrArg e.symm heq
      rw [e.left_inv hsrc, extChartAt_to_inv] at hval
      exact hpne hval
    have hloglt : Real.log ‖e p - c‖ < Real.log r₀ :=
      Real.log_lt_log hnorm_pos hnorm_lt
    have hlogle : Real.log ‖e p - c‖ ≤ Real.log r₀ := hloglt.le
    by_cases hpD1 : p ∈ D1
    · have hu_eq : u p = uin p := by simp [u, hpΩ, hpD1]
      rw [hu_eq]
      change Real.log ‖e p - c‖ - C - Real.log ‖e p - c‖ ≤ -Real.log r₀
      linarith
    · by_cases hpcl1 : p ∈ closure D1
      · have hpfront1 : p ∈ frontier D1 := by
          rw [(isOpen_perronChartDisk p₀ r₁).frontier_eq]
          exact ⟨hpcl1, hpD1⟩
        have hpV : p ∈ V := hfront₁_sub_V hpfront1
        have hpD2 : p ∈ D2 := hclD1_sub_D2 hpcl1
        have hineq := hVineq p ⟨hpV, hpD2, hpD1⟩
        have hmax : max (uin p) (K * h p) = uin p := max_eq_left hineq
        have hu_eq : u p = uin p := by simp [u, hpΩ, hpD1, hpD2, hmax]
        rw [hu_eq]
        change Real.log ‖e p - c‖ - C - Real.log ‖e p - c‖ ≤ -Real.log r₀
        linarith
      · by_cases hpD2 : p ∈ D2
        · have hu_eq : u p = max (uin p) (K * h p) := by
            simp [u, hpΩ, hpD1, hpD2]
          rw [hu_eq]
          have hnorm_ge : r₁ ≤ ‖e p - c‖ := by
            by_contra hnot
            have hlt : ‖e p - c‖ < r₁ := lt_of_not_ge hnot
            apply hpD1
            refine ⟨hsrc, ?_⟩
            change e p ∈ Metric.ball c r₁
            rw [Metric.mem_ball, dist_eq_norm]
            exact hlt
          have hlog_ge : Real.log r₁ ≤ Real.log ‖e p - c‖ :=
            Real.log_le_log hr₁ hnorm_ge
          have hmaxle : max (uin p) (K * h p) ≤
              Real.log ‖e p - c‖ - Real.log r₀ := by
            apply max_le
            · change Real.log ‖e p - c‖ - C ≤ Real.log ‖e p - c‖ - Real.log r₀
              linarith
            · have hup := hpole_upper p ⟨hpD0, hpcl1⟩
              linarith
          linarith
        · have hu_eq : u p = K * h p := by
            simp [u, hpΩ, hpD1, hpD2]
          rw [hu_eq]
          have hup := hpole_upper p ⟨hpD0, hpcl1⟩
          have hnorm_ge : r₁ ≤ ‖e p - c‖ := by
            by_contra hnot
            have hlt : ‖e p - c‖ < r₁ := lt_of_not_ge hnot
            apply hpD1
            refine ⟨hsrc, ?_⟩
            change e p ∈ Metric.ball c r₁
            rw [Metric.mem_ball, dist_eq_norm]
            exact hlt
          have hlog_ge : Real.log r₁ ≤ Real.log ‖e p - c‖ :=
            Real.log_le_log hr₁ hnorm_ge
          linarith
  have hu_mem : u ∈ GreenFamily Ω p₀ r₀ :=
    ⟨hu_sub, hu_charts, hu_le_zero, hu_vanishing, hu_pole_bound⟩
  -- Lower bound at the pole, and uniform lower bound away from `D₁`.
  have hpole_low : ∀ p ∈ D0 \ {p₀},
      Real.log ‖e p - c‖ - max C (K + Real.log r₀) ≤ u p := by
    intro p hp
    have hpD0 : p ∈ D0 := hp.1
    have hpne : p ≠ p₀ := by
      intro h; exact hp.2 (by simp [h])
    have hpΩ : p ∈ Ω := hD₀ hpD0
    have hsrc : p ∈ e.source := perronChartDisk_subset_source p₀ r₀ hpD0
    have hnorm_lt : ‖e p - c‖ < r₀ := by
      have hd : dist (e p) c < r₀ := Metric.mem_ball.mp hpD0.2
      rwa [dist_eq_norm] at hd
    have hnorm_pos : 0 < ‖e p - c‖ := by
      apply norm_pos_iff.mpr
      intro hzero
      have heq : e p = c := sub_eq_zero.mp hzero
      have hval := congrArg e.symm heq
      rw [e.left_inv hsrc, extChartAt_to_inv] at hval
      exact hpne hval
    have hC_le : C ≤ max C (K + Real.log r₀) := le_max_left _ _
    by_cases hpD1 : p ∈ D1
    · have hu_eq : u p = uin p := by simp [u, hpΩ, hpD1]
      rw [hu_eq]
      change Real.log ‖e p - c‖ - max C (K + Real.log r₀) ≤
        Real.log ‖e p - c‖ - C
      linarith
    · by_cases hpD2 : p ∈ D2
      · have hu_eq : u p = max (uin p) (K * h p) := by
          simp [u, hpΩ, hpD1, hpD2]
        rw [hu_eq]
        have huin_low : Real.log ‖e p - c‖ - max C (K + Real.log r₀) ≤ uin p := by
          change Real.log ‖e p - c‖ - max C (K + Real.log r₀) ≤
            Real.log ‖e p - c‖ - C
          linarith
        exact huin_low.trans (le_max_left _ _)
      · have hpnotcl1 : p ∉ closure D1 := fun h => hpD2 (hclD1_sub_D2 h)
        have hpA : p ∈ A := ⟨hpΩ, hpnotcl1⟩
        have hu_eq : u p = K * h p := by
          simp [u, hpΩ, hpD1, hpD2]
        rw [hu_eq]
        have hge : -1 ≤ h p := hh_ge p hpA
        have hKh_low : -K ≤ K * h p := by nlinarith
        have hlog_lt : Real.log ‖e p - c‖ < Real.log r₀ :=
          Real.log_lt_log hnorm_pos hnorm_lt
        have hKlog_le : K + Real.log r₀ ≤ max C (K + Real.log r₀) := le_max_right _ _
        linarith
  have haway_low : ∃ K_low : ℝ, ∀ p ∈ Ω \ D1, -K_low ≤ u p := by
    refine ⟨max (C - Real.log r₁) K, ?_⟩
    intro p hp
    have hpΩ : p ∈ Ω := hp.1
    have hpnotD1 : p ∉ D1 := hp.2
    by_cases hpD2 : p ∈ D2
    · have hpD0 : p ∈ D0 := hD2_sub_D0 hpD2
      have hpne : p ≠ p₀ := by
        intro h
        apply hpnotD1
        rw [h]
        exact hp0memD1
      have hsrc : p ∈ e.source := perronChartDisk_subset_source p₀ r₀ hpD0
      have hnorm_ge : r₁ ≤ ‖e p - c‖ := by
        by_contra hnot
        have hlt : ‖e p - c‖ < r₁ := lt_of_not_ge hnot
        apply hpnotD1
        refine ⟨hsrc, ?_⟩
        change e p ∈ Metric.ball c r₁
        rw [Metric.mem_ball, dist_eq_norm]
        exact hlt
      have hnorm_pos : 0 < ‖e p - c‖ := lt_of_lt_of_le hr₁ hnorm_ge
      have hlog_ge : Real.log r₁ ≤ Real.log ‖e p - c‖ :=
        Real.log_le_log hr₁ hnorm_ge
      have hu_eq : u p = max (uin p) (K * h p) := by
        simp [u, hpΩ, hpnotD1, hpD2]
      rw [hu_eq]
      have huin_low : -(max (C - Real.log r₁) K) ≤ uin p := by
        change -(max (C - Real.log r₁) K) ≤ Real.log ‖e p - c‖ - C
        have hle : C - Real.log r₁ ≤ max (C - Real.log r₁) K := le_max_left _ _
        linarith
      exact huin_low.trans (le_max_left _ _)
    · have hpnotcl1 : p ∉ closure D1 := fun h => hpD2 (hclD1_sub_D2 h)
      have hpA : p ∈ A := ⟨hpΩ, hpnotcl1⟩
      have hu_eq : u p = K * h p := by
        simp [u, hpΩ, hpnotD1, hpD2]
      rw [hu_eq]
      have hge : -1 ≤ h p := hh_ge p hpA
      have hKh_low : -K ≤ K * h p := by nlinarith
      have hK_le : K ≤ max (C - Real.log r₁) K := le_max_right _ _
      linarith
  exact ⟨u, hu_mem, max C (K + Real.log r₀), hpole_low, haway_low⟩


/-! ## Perron families with prescribed constant bounds -/

/-- Constant functions are chart-subharmonically subharmonic. -/
lemma SubharmonicOnCharts.const {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (U : Set X) (c : ℝ) : SubharmonicOnCharts U (fun _ : X => c) := by
  constructor
  · exact continuousOn_const.upperSemicontinuousOn
  · intro p _hp R _hR _hclosed _hsub
    have hconst : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => c)
        (Metric.ball (extChartAt 𝓘(ℂ) p p) R) :=
      InnerProductSpace.harmonicOnNhd_const c
    simpa using HarmonicOnNhd.subharmonicOnPlanar Metric.isOpen_ball hconst

/-- A Perron family whose elements are subharmonic on `U`, lie in `[m, 0]` on `U`, and
take the prescribed boundary value `m` on a set `F` disjoint from `U`.  The last clause is
the classical upper boundary condition: near every point of `F`, an element of the family
is eventually at most `m + ε` inside `U`. -/
def perronFamilyWithBound {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (U : Set X) (m : ℝ) (F : Set X) : Set (X → ℝ) :=
  {u | SubharmonicOnCharts U u ∧
    (∀ p ∈ U, m ≤ u p ∧ u p ≤ 0) ∧
    (∀ q ∈ F, u q = m) ∧
    (∀ ζ ∈ F, ∀ ε > 0, ∃ V : Set X, IsOpen V ∧ ζ ∈ V ∧
      ∀ z ∈ V ∩ U, u z ≤ m + ε)}

/-- The bounded Perron family with a prescribed constant boundary value on a set disjoint
from the domain is indeed a `PerronFamily`. -/
theorem perronFamilyWithBound_isPerronFamily
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {U : Set X} {m : ℝ} {F : Set X} (hU : IsOpen U) (hm : m ≤ 0)
    (hF : ∀ q ∈ F, q ∉ U) :
    PerronFamily U (perronFamilyWithBound U m F) where
  nonempty := by
    refine ⟨fun _ : X => m, ?_⟩
    refine ⟨SubharmonicOnCharts.const U m, ?_, ?_, ?_⟩
    · intro p _hp
      exact ⟨le_rfl, hm⟩
    · intro q _hq
      rfl
    · intro ζ _hζ ε hε
      refine ⟨Set.univ, isOpen_univ, Set.mem_univ ζ, ?_⟩
      intro z _hz
      linarith
  subharmonic := fun u hu => hu.1.toSubharmonicOn hU
  chart_subharmonic := fun u hu => hu.1
  bddAbove_local := by
    intro p hp
    refine ⟨U, hU.mem_nhds hp, 0, ?_⟩
    intro u hu q hq
    exact (hu.2.1 q hq).2
  max_mem := by
    intro u hu v hv
    refine ⟨SubharmonicOnCharts.max hu.1 hv.1, ?_, ?_, ?_⟩
    · intro p hp
      exact ⟨le_max_of_le_left (hu.2.1 p hp).1,
        max_le (hu.2.1 p hp).2 (hv.2.1 p hp).2⟩
    · intro q hq
      change max (u q) (v q) = m
      rw [hu.2.2.1 q hq, hv.2.2.1 q hq]
      exact max_self m
    · intro ζ hζ ε hε
      obtain ⟨Vu, hVuopen, hζVu, hVu⟩ := hu.2.2.2 ζ hζ ε hε
      obtain ⟨Vv, hVvopen, hζVv, hVv⟩ := hv.2.2.2 ζ hζ ε hε
      refine ⟨Vu ∩ Vv, hVuopen.inter hVvopen, ⟨hζVu, hζVv⟩, ?_⟩
      intro z hz
      have hzU : z ∈ U := hz.2
      exact max_le (hVu z ⟨hz.1.1, hzU⟩) (hVv z ⟨hz.1.2, hzU⟩)
  poissonModify_mem := by
    intro u hu p R R' hR hRR' hclosed' hsub
    have hRclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p p) R ⊆
        (extChartAt 𝓘(ℂ) p).target :=
      fun w hw => hclosed' (Metric.closedBall_subset_closedBall hRR'.le hw)
    have hcharts : SubharmonicOnCharts U
        (poissonModifySurface p R hR hRclosed u) :=
      poissonModifySurface_subharmonicOnCharts hU hu.1 p R R' hR hRR' hclosed' hsub
    have hmono : ∀ q ∈ U, u q ≤ poissonModifySurface p R hR hRclosed u q :=
      le_poissonModifySurface hU hu.1 p R R' hR hRR' hclosed' hsub
    have hle0 : ∀ q ∈ U, poissonModifySurface p R hR hRclosed u q ≤ 0 :=
      poissonModifySurface_le_zero hU hu.1 (fun q hq => (hu.2.1 q hq).2)
        p R R' hR hRR' hclosed' hsub
    refine ⟨hcharts, ?_, ?_, ?_⟩
    · intro q hq
      exact ⟨(hu.2.1 q hq).1.trans (hmono q hq), hle0 q hq⟩
    · intro q hq
      have hqnotU : q ∉ U := hF q hq
      have hqnotR : q ∉ perronChartDisk p R := by
        intro hmem
        exact hqnotU (hsub (perronChartDisk_mono hRR'.le hmem))
      change poissonModifySurface p R hR hRclosed u q = m
      rw [poissonModifySurface_of_not_mem (p₀ := p) (R := R) (hR := hR)
        (hclosed := hRclosed) (u := u) hqnotR]
      exact hu.2.2.1 q hq
    · intro ζ hζ ε hε
      obtain ⟨V, hVopen, hζV, hV⟩ := hu.2.2.2 ζ hζ ε hε
      have hclsub : closure (perronChartDisk p R) ⊆ perronChartDisk p R' :=
        closure_chartDisk_subset_chartDisk hR hRR' hclosed'
      have hζnotcl : ζ ∉ closure (perronChartDisk p R) := by
        intro hmem
        exact hF ζ hζ (hsub (hclsub hmem))
      refine ⟨V ∩ (closure (perronChartDisk p R))ᶜ,
        hVopen.inter isClosed_closure.isOpen_compl, ⟨hζV, hζnotcl⟩, ?_⟩
      intro z hz
      have hzV : z ∈ V := hz.1.1
      have hzU : z ∈ U := hz.2
      have hznotcl : z ∉ closure (perronChartDisk p R) := hz.1.2
      have hznotmem : z ∉ perronChartDisk p R := fun hmem => hznotcl (subset_closure hmem)
      change poissonModifySurface p R hR hRclosed u z ≤ m + ε
      rw [poissonModifySurface_of_not_mem (p₀ := p) (R := R) (hR := hR)
        (hclosed := hRclosed) (u := u) hznotmem]
      exact hV z ⟨hzV, hzU⟩

/-- The Perron function of `perronFamilyWithBound` is harmonic on `U`, lies in `[m, 0]`,
and takes the value `m` on `F`. -/
theorem perronFunction_perronFamilyWithBound
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {U : Set X} {m : ℝ} {F : Set X} (hU : IsOpen U) (hm : m ≤ 0)
    (hF : ∀ q ∈ F, q ∉ U) :
    let ℱ := perronFamilyWithBound U m F
    HarmonicOnCharts U (perronFunction ℱ) ∧
      (∀ p ∈ U, m ≤ perronFunction ℱ p ∧ perronFunction ℱ p ≤ 0) ∧
      (∀ q ∈ F, perronFunction ℱ q = m) := by
  classical
  intro ℱ
  have hℱ : PerronFamily U ℱ :=
    perronFamilyWithBound_isPerronFamily hU hm hF
  have hharm : HarmonicOnCharts U (perronFunction ℱ) := by
    intro p hp
    exact perron_harmonicOn hU hℱ hp
  have hconst_mem : (fun _ : X => m) ∈ ℱ := by
    refine ⟨SubharmonicOnCharts.const U m, ?_, ?_, ?_⟩
    · intro p _hp
      exact ⟨le_rfl, hm⟩
    · intro q _hq
      rfl
    · intro ζ _hζ ε hε
      refine ⟨Set.univ, isOpen_univ, Set.mem_univ ζ, ?_⟩
      intro z _hz
      linarith
  have hbdd : ∀ p ∈ U, perronFunction ℱ p ≤ 0 := by
    intro p hp
    unfold perronFunction
    apply csSup_le
    · obtain ⟨u, hu⟩ := hℱ.nonempty
      exact ⟨u p, u, hu, rfl⟩
    · rintro y ⟨u, hu, rfl⟩
      exact (hu.2.1 p hp).2
  have hlow : ∀ p ∈ U, m ≤ perronFunction ℱ p := by
    intro p hp
    exact hℱ.le_perronFunction hp hconst_mem
  have hFval : ∀ q ∈ F, perronFunction ℱ q = m := by
    intro q hq
    unfold perronFunction
    have himg : (fun u : X → ℝ => u q) '' ℱ = {m} := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact Set.mem_singleton_iff.mpr (hu.2.2.1 q hq)
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        subst y
        obtain ⟨u, hu⟩ := hℱ.nonempty
        exact ⟨u, hu, hu.2.2.1 q hq⟩
    rw [himg]
    simp
  exact ⟨hharm, fun p hp => ⟨hlow p hp, hbdd p hp⟩, hFval⟩

/-- Radial upper comparison for members of the bounded Perron family: on the annulus
`D₀ \ closure D₁`, every element is bounded above by the harmonic function
`-1 + log(‖e₀‖/r₁) / log(r₀/r₁)`. -/
lemma perronFamilyWithBound_le_radial
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X]
    {Ω : Set X} {p₀ : X} {r₁ r₀ : ℝ}
    (hΩ : IsOpen Ω) (hr₁ : 0 < r₁) (hr₁₀ : r₁ < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hD₀ : perronChartDisk p₀ r₀ ⊆ Ω)
    (hclD₀ : closure (perronChartDisk p₀ r₀) ⊆ Ω)
    {u : X → ℝ}
    (hu : u ∈ perronFamilyWithBound (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
      (frontier (perronChartDisk p₀ r₁))) :
    ∀ p ∈ perronChartDisk p₀ r₀ \ closure (perronChartDisk p₀ r₁),
      u p ≤ -1 + (Real.log ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ -
        Real.log r₁) / Real.log (r₀ / r₁) := by
  classical
  set D₀ : Set X := perronChartDisk p₀ r₀ with hD₀def
  set D₁ : Set X := perronChartDisk p₀ r₁ with hD₁def
  set A : Set X := D₀ \ closure D₁ with hAdef
  set U : Set X := Ω \ closure D₁ with hUdef
  set e := extChartAt 𝓘(ℂ) p₀ with he
  set c := e p₀ with hc
  set L : ℝ := Real.log (r₀ / r₁) with hL
  let φ : X → ℝ := fun p => -1 + (Real.log ‖e p - c‖ - Real.log r₁) / L
  have hr₀ : 0 < r₀ := lt_trans hr₁ hr₁₀
  have hLpos : 0 < L := by
    rw [hL]
    apply Real.log_pos
    rw [one_lt_div hr₁]
    exact hr₁₀
  have hclosed₁ : Metric.closedBall (e p₀) r₁ ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hr₁₀.le).trans hclosed₀
  have hD₁_sub_D₀ : D₁ ⊆ D₀ := perronChartDisk_mono hr₁₀.le
  have hA_sub_D₀ : A ⊆ D₀ := Set.sdiff_subset
  have hclD₁_sub_D₀ : closure D₁ ⊆ D₀ :=
    closure_chartDisk_subset_chartDisk hr₁ hr₁₀ hclosed₀
  have hAopen : IsOpen A := (isOpen_perronChartDisk p₀ r₀).sdiff isClosed_closure
  have hUopen : IsOpen U := hΩ.sdiff isClosed_closure
  have hA_sub_U : A ⊆ U := fun p hp => ⟨hD₀ hp.1, hp.2⟩
  have hp₀clD₁ : p₀ ∈ closure D₁ := subset_closure (center_mem_perronChartDisk hr₁)
  have hA_sub_punct : A ⊆ D₀ \ {p₀} := by
    intro p hp
    refine ⟨hp.1, ?_⟩
    intro hpeq
    exact hp.2 (hpeq ▸ hp₀clD₁)
  have hD₀comp : IsCompact (closure D₀) := isCompact_closure_perronChartDisk hr₀ hclosed₀
  have hAcomp : IsCompact (closure A) :=
    hD₀comp.of_isClosed_subset isClosed_closure (closure_mono hA_sub_D₀)
  have hAconn : ∃ C₀ : Set X, IsPreconnected C₀ ∧ A ⊆ C₀ ∧ ∃ x ∈ C₀, x ∉ A := by
    refine ⟨Set.univ, isPreconnected_univ, subset_univ A, p₀, Set.mem_univ p₀, ?_⟩
    intro hpA
    exact hpA.2 hp₀clD₁
  have hbase : HarmonicOnCharts (D₀ \ {p₀}) (fun p => poleHarm p₀ p - Real.log r₁) :=
    harmonicOnCharts_poleHarm_sub_const (p₀ := p₀) (r₀ := r₀) (Real.log r₁) hclosed₀
  have hbaseA : HarmonicOnCharts A (fun p => poleHarm p₀ p - Real.log r₁) :=
    hbase.mono hA_sub_punct hAopen
  have hscaled : HarmonicOnCharts A
      (fun p => L⁻¹ * (poleHarm p₀ p - Real.log r₁)) :=
    HarmonicOnCharts.const_smul L⁻¹ hbaseA
  have hconst : HarmonicOnCharts A (fun _ : X => (-1 : ℝ)) :=
    HarmonicOnCharts.const hAopen (-1)
  have hsum := HarmonicOnCharts.add hconst hscaled
  have hφ_harm : HarmonicOnCharts A φ := by
    have hfun : (fun p => (-1) + L⁻¹ * (poleHarm p₀ p - Real.log r₁)) = φ := by
      funext p
      simp [φ, poleHarm, div_eq_mul_inv, e, c, mul_comm]
    rwa [hfun] at hsum
  have hsubdiff : SubharmonicOn A (fun p => u p - φ p) :=
    (SubharmonicOnCharts.sub_harmonic hA_sub_U hAopen hu.1 hφ_harm).toSubharmonicOn hAopen
  have hA_sub_D₁compl : A ⊆ D₁ᶜ := by
    intro y hy hyD₁
    exact hy.2 (subset_closure hyD₁)
  have hxnotD₁_of_frontA : ∀ x ∈ frontier A, x ∉ D₁ := by
    intro x hx
    exact closure_minimal hA_sub_D₁compl (isOpen_perronChartDisk p₀ r₁).isClosed_compl
      (frontier_subset_closure hx)
  have hlim : ∀ x ∈ frontier A, ∀ ε > 0,
      ∀ᶠ y in 𝓝[A] x, (fun p => u p - φ p) y ≤ 0 + ε := by
    intro x hx ε hε
    have hxclA : x ∈ closure A := frontier_subset_closure hx
    have hxnotA : x ∉ A := by
      have hx' := hx
      rw [hAopen.frontier_eq] at hx'
      exact hx'.2
    have hxclD₀ : x ∈ closure D₀ := closure_mono hA_sub_D₀ hxclA
    have hxnotD₁ : x ∉ D₁ := hxnotD₁_of_frontA x hx
    by_cases hxfront₀ : x ∈ frontier D₀
    · -- Outer boundary of the annulus: use `u ≤ 0` and `φ x = 0`.
      have hnormx : ‖e x - c‖ = r₀ :=
        norm_extChartAt_sub_eq_of_mem_frontier_perronChartDisk hr₀ hclosed₀ hxfront₀
      have hφx : φ x = 0 := by
        dsimp [φ]
        rw [hnormx]
        have hlog : Real.log r₀ - Real.log r₁ = L := by
          rw [hL, Real.log_div hr₀.ne' hr₁.ne']
        rw [hlog]
        field_simp [hLpos.ne']
        ring
      have hxsrc : x ∈ e.source := by
        rcases closure_chartDisk_subset_image_closedBall hr₀ hclosed₀ hxclD₀ with
          ⟨w, hw, hweq⟩
        rw [← hweq]
        exact e.map_target (hclosed₀ hw)
      have hne : e x ≠ c := by
        intro h
        have hzero : ‖e x - c‖ = 0 := by rw [h, sub_self, norm_zero]
        linarith
      have hcont_e : ContinuousAt e x :=
        (continuousOn_extChartAt (I := 𝓘(ℂ)) p₀).continuousAt
          ((isOpen_extChartAt_source (I := 𝓘(ℂ)) p₀).mem_nhds hxsrc)
      have hne' : e x - c ≠ 0 := sub_ne_zero.mpr hne
      have hnorm_cont : ContinuousAt (fun q : X => ‖e q - c‖) x :=
        (hcont_e.sub continuousAt_const).norm
      have hlog_cont : ContinuousAt (fun q : X => Real.log ‖e q - c‖) x :=
        ContinuousAt.comp' (f := fun q : X => ‖e q - c‖)
          (Real.continuousAt_log (norm_ne_zero_iff.mpr hne')) hnorm_cont
      have hcont_φ : ContinuousAt φ x := by
        have h2 : ContinuousAt (fun p : X => (Real.log ‖e p - c‖ - Real.log r₁) / L) x :=
          (hlog_cont.sub continuousAt_const).div_const L
        exact continuousAt_const.add h2
      have hxnotclD₁ : x ∉ closure D₁ := by
        intro hmem
        have hxnotD₀ : x ∉ D₀ := by
          have hx' := hxfront₀
          rw [(isOpen_perronChartDisk p₀ r₀).frontier_eq] at hx'
          exact hx'.2
        exact hxnotD₀ (hclD₁_sub_D₀ hmem)
      have hxU : x ∈ U := ⟨hclD₀ hxclD₀, hxnotclD₁⟩
      have hevA : ∀ᶠ y in 𝓝[A] x, y ∈ A := self_mem_nhdsWithin
      have hevU : ∀ᶠ y in 𝓝[A] x, y ∈ U := hevA.mono (fun y hy => hA_sub_U hy)
      have hφsmall : ∀ᶠ y in 𝓝[A] x, -φ y < ε := by
        have h : ∀ᶠ y in 𝓝 x, φ y > -ε :=
          hcont_φ.preimage_mem_nhds
            (isOpen_Ioi.mem_nhds (by rw [Set.mem_Ioi, hφx]; linarith))
        filter_upwards [h.filter_mono nhdsWithin_le_nhds] with y hy
        linarith
      filter_upwards [hevU, hφsmall] with y hyU hyφ
      have huy : u y ≤ 0 := (hu.2.1 y hyU).2
      have : u y - φ y < ε := by linarith
      linarith
    · -- Inner boundary of the annulus: x lies on `frontier D₁`.
      have hxD₀ : x ∈ D₀ := by
        have hxmem := hxclD₀
        rw [closure_eq_self_union_frontier] at hxmem
        rcases hxmem with h | h
        · exact h
        · exact absurd h hxfront₀
      have hxclD₁ : x ∈ closure D₁ := by
        by_contra hnot
        exact hxnotA ⟨hxD₀, hnot⟩
      have hxfront₁ : x ∈ frontier D₁ := by
        rw [(isOpen_perronChartDisk p₀ r₁).frontier_eq]
        exact ⟨hxclD₁, hxnotD₁⟩
      have hnormx : ‖e x - c‖ = r₁ :=
        norm_extChartAt_sub_eq_of_mem_frontier_perronChartDisk hr₁ hclosed₁ hxfront₁
      have hφx : φ x = -1 := by
        dsimp [φ]
        rw [hnormx]
        ring
      have hxsrc : x ∈ e.source := by
        rcases closure_chartDisk_subset_image_closedBall hr₁ hclosed₁ hxclD₁ with
          ⟨w, hw, hweq⟩
        rw [← hweq]
        exact e.map_target (hclosed₁ hw)
      have hne : e x ≠ c := by
        intro h
        have hzero : ‖e x - c‖ = 0 := by rw [h, sub_self, norm_zero]
        linarith
      have hcont_e : ContinuousAt e x :=
        (continuousOn_extChartAt (I := 𝓘(ℂ)) p₀).continuousAt
          ((isOpen_extChartAt_source (I := 𝓘(ℂ)) p₀).mem_nhds hxsrc)
      have hne' : e x - c ≠ 0 := sub_ne_zero.mpr hne
      have hnorm_cont : ContinuousAt (fun q : X => ‖e q - c‖) x :=
        (hcont_e.sub continuousAt_const).norm
      have hlog_cont : ContinuousAt (fun q : X => Real.log ‖e q - c‖) x :=
        ContinuousAt.comp' (f := fun q : X => ‖e q - c‖)
          (Real.continuousAt_log (norm_ne_zero_iff.mpr hne')) hnorm_cont
      have hcont_φ : ContinuousAt φ x := by
        have h2 : ContinuousAt (fun p : X => (Real.log ‖e p - c‖ - Real.log r₁) / L) x :=
          (hlog_cont.sub continuousAt_const).div_const L
        exact continuousAt_const.add h2
      obtain ⟨V, hVopen, hxV, hV⟩ := hu.2.2.2 x hxfront₁ (ε / 2) (half_pos hε)
      have hφsmall : ∀ᶠ y in 𝓝[A] x, -1 - ε / 2 < φ y := by
        have h : ∀ᶠ y in 𝓝 x, φ y > -1 - ε / 2 :=
          hcont_φ.preimage_mem_nhds
            (isOpen_Ioi.mem_nhds (by rw [Set.mem_Ioi, hφx]; linarith))
        filter_upwards [h.filter_mono nhdsWithin_le_nhds] with y hy
        linarith
      have hVA : ∀ᶠ y in 𝓝[A] x, y ∈ V :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (hVopen.mem_nhds hxV)
      have hevA : ∀ᶠ y in 𝓝[A] x, y ∈ A := self_mem_nhdsWithin
      filter_upwards [hVA, hevA, hφsmall] with y hyV hyA hyφ
      have huy : u y ≤ -1 + ε / 2 := hV y ⟨hyV, hA_sub_U hyA⟩
      have : u y - φ y < ε := by linarith
      linarith
  have hle : ∀ p ∈ A, u p - φ p ≤ 0 :=
    SubharmonicOn.le_of_frontier_of_limsup hAopen hAcomp hAconn hsubdiff hlim
  intro p hp
  have hpA : p ∈ A := hp
  have h := hle p hpA
  have hup : u p ≤ φ p := by linarith
  simpa [φ, L, D₀, D₁, A, e, c] using hup

/-- General radial upper comparison for a member of the bounded Perron family, with outer
radius `R` and arbitrary outer bound `M`. -/
lemma perronFamilyWithBound_le_radial_of_bound
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X]
    {Ω : Set X} {p₀ : X} {r₁ R M : ℝ}
    (hΩ : IsOpen Ω) (hr₁ : 0 < r₁) (hr₁R : r₁ < R)
    (hclosedR : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) R ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hD_R : perronChartDisk p₀ R ⊆ Ω)
    (hclD_R : closure (perronChartDisk p₀ R) ⊆ Ω)
    {u : X → ℝ}
    (hu : u ∈ perronFamilyWithBound (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
      (frontier (perronChartDisk p₀ r₁)))
    (hM : ∀ p ∈ frontier (perronChartDisk p₀ R), u p ≤ M) :
    ∀ p ∈ perronChartDisk p₀ R \ closure (perronChartDisk p₀ r₁),
      u p ≤ -1 + (M + 1) * (Real.log ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ -
        Real.log r₁) / (Real.log R - Real.log r₁) := by
  classical
  set D_R : Set X := perronChartDisk p₀ R with hD_Rdef
  set D₁ : Set X := perronChartDisk p₀ r₁ with hD₁def
  set A : Set X := D_R \ closure D₁ with hAdef
  set U : Set X := Ω \ closure D₁ with hUdef
  set e := extChartAt 𝓘(ℂ) p₀ with he
  set c := e p₀ with hc
  set S : ℝ := Real.log R - Real.log r₁ with hS
  let ψ : X → ℝ := fun p => -1 + ((M + 1) / S) * (poleHarm p₀ p - Real.log r₁)
  have hRpos : 0 < R := lt_trans hr₁ hr₁R
  have hSpos : 0 < S := by
    rw [hS]
    exact sub_pos.mpr (Real.log_lt_log hr₁ hr₁R)
  have hSne : S ≠ 0 := hSpos.ne'
  have hclosed₁ : Metric.closedBall (e p₀) r₁ ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hr₁R.le).trans hclosedR
  have hA_sub_D_R : A ⊆ D_R := Set.sdiff_subset
  have hclD₁_sub_D_R : closure D₁ ⊆ D_R :=
    closure_chartDisk_subset_chartDisk hr₁ hr₁R hclosedR
  have hAopen : IsOpen A := (isOpen_perronChartDisk p₀ R).sdiff isClosed_closure
  have hUopen : IsOpen U := hΩ.sdiff isClosed_closure
  have hA_sub_U : A ⊆ U := fun p hp => ⟨hD_R hp.1, hp.2⟩
  have hp₀clD₁ : p₀ ∈ closure D₁ := subset_closure (center_mem_perronChartDisk hr₁)
  have hA_sub_punct : A ⊆ D_R \ {p₀} := by
    intro p hp
    refine ⟨hp.1, ?_⟩
    intro hpeq
    exact hp.2 (hpeq ▸ hp₀clD₁)
  have hD_Rcomp : IsCompact (closure D_R) := isCompact_closure_perronChartDisk hRpos hclosedR
  have hAcomp : IsCompact (closure A) :=
    hD_Rcomp.of_isClosed_subset isClosed_closure (closure_mono hA_sub_D_R)
  have hAconn : ∃ C₀ : Set X, IsPreconnected C₀ ∧ A ⊆ C₀ ∧ ∃ x ∈ C₀, x ∉ A := by
    refine ⟨Set.univ, isPreconnected_univ, subset_univ A, p₀, Set.mem_univ p₀, ?_⟩
    intro hpA
    exact hpA.2 hp₀clD₁
  have hbase : HarmonicOnCharts (D_R \ {p₀}) (fun p => poleHarm p₀ p - Real.log r₁) :=
    harmonicOnCharts_poleHarm_sub_const (p₀ := p₀) (r₀ := R) (Real.log r₁) hclosedR
  have hbaseA : HarmonicOnCharts A (fun p => poleHarm p₀ p - Real.log r₁) :=
    hbase.mono hA_sub_punct hAopen
  have hscaled : HarmonicOnCharts A
      (fun p => ((M + 1) / S) * (poleHarm p₀ p - Real.log r₁)) :=
    HarmonicOnCharts.const_smul ((M + 1) / S) hbaseA
  have hconst : HarmonicOnCharts A (fun _ : X => (-1 : ℝ)) :=
    HarmonicOnCharts.const hAopen (-1)
  have hsum := HarmonicOnCharts.add hconst hscaled
  have hψ_harm : HarmonicOnCharts A ψ := by
    have hfun : (fun p => (-1) + ((M + 1) / S) * (poleHarm p₀ p - Real.log r₁)) = ψ := by
      rfl
    rwa [hfun] at hsum
  have hsubdiff : SubharmonicOn A (fun p => u p - ψ p) :=
    (SubharmonicOnCharts.sub_harmonic hA_sub_U hAopen hu.1 hψ_harm).toSubharmonicOn hAopen
  have hA_sub_D₁compl : A ⊆ D₁ᶜ := by
    intro y hy hyD₁
    exact hy.2 (subset_closure hyD₁)
  have hxnotD₁_of_frontA : ∀ x ∈ frontier A, x ∉ D₁ := by
    intro x hx
    exact closure_minimal hA_sub_D₁compl (isOpen_perronChartDisk p₀ r₁).isClosed_compl
      (frontier_subset_closure hx)
  have hlim : ∀ x ∈ frontier A, ∀ ε > 0,
      ∀ᶠ y in 𝓝[A] x, (fun p => u p - ψ p) y ≤ 0 + ε := by
    intro x hx ε hε
    have hxclA : x ∈ closure A := frontier_subset_closure hx
    have hxnotA : x ∉ A := by
      have hx' := hx
      rw [hAopen.frontier_eq] at hx'
      exact hx'.2
    have hxclD_R : x ∈ closure D_R := closure_mono hA_sub_D_R hxclA
    have hxnotD₁ : x ∉ D₁ := hxnotD₁_of_frontA x hx
    by_cases hxfront_R : x ∈ frontier D_R
    · -- Outer boundary of the annulus: use `u ≤ M` and `ψ x = M`.
      have hnormx : ‖e x - c‖ = R :=
        norm_extChartAt_sub_eq_of_mem_frontier_perronChartDisk hRpos hclosedR hxfront_R
      have hψx : ψ x = M := by
        have hpole : poleHarm p₀ x = Real.log R := by
          unfold poleHarm
          rw [hnormx]
        dsimp [ψ]
        rw [hpole]
        have hlog : Real.log R - Real.log r₁ = S := rfl
        rw [hlog]
        field_simp [hSne]
        ring
      have hxnotD_R : x ∉ D_R := by
        have hx' := hxfront_R
        rw [(isOpen_perronChartDisk p₀ R).frontier_eq] at hx'
        exact hx'.2
      have hxU : x ∈ U :=
        ⟨hclD_R hxclD_R, fun hmem => hxnotD_R (hclD₁_sub_D_R hmem)⟩
      have hxsrc : x ∈ e.source := by
        rcases closure_chartDisk_subset_image_closedBall hRpos hclosedR hxclD_R with
          ⟨w, hw, hweq⟩
        rw [← hweq]
        exact e.map_target (hclosedR hw)
      have hne : e x ≠ c := by
        intro h
        have hzero : ‖e x - c‖ = 0 := by rw [h, sub_self, norm_zero]
        linarith
      have hcont_pole : ContinuousAt (fun p => poleHarm p₀ p) x :=
        continuousAt_poleHarm hxsrc hne
      have hcont_ψ : ContinuousAt ψ x := by
        have h1 : ContinuousAt (fun p : X => poleHarm p₀ p - Real.log r₁) x :=
          hcont_pole.sub continuousAt_const
        have h2 : ContinuousAt (fun p : X => ((M + 1) / S) * (poleHarm p₀ p - Real.log r₁)) x :=
          continuousAt_const.mul h1
        exact continuousAt_const.add h2
      have hux : u x ≤ M := hM x hxfront_R
      have hu_ev : ∀ᶠ y in 𝓝[A] x, u y < u x + ε / 2 := by
        have h := hu.1.1 x hxU (u x + ε / 2) (by linarith)
        exact Filter.Eventually.filter_mono (nhdsWithin_mono x hA_sub_U) h
      have hψ_ev : ∀ᶠ y in 𝓝[A] x, M - ε / 2 < ψ y := by
        have h : ∀ᶠ y in 𝓝 x, M - ε / 2 < ψ y :=
          hcont_ψ.preimage_mem_nhds
            (isOpen_Ioi.mem_nhds (by rw [Set.mem_Ioi, hψx]; linarith))
        filter_upwards [h.filter_mono nhdsWithin_le_nhds] with y hy
        exact hy
      filter_upwards [hu_ev, hψ_ev] with y huy hyψ
      linarith
    · -- Inner boundary of the annulus: x lies on `frontier D₁`.
      have hxD_R : x ∈ D_R := by
        have hxmem := hxclD_R
        rw [closure_eq_self_union_frontier] at hxmem
        rcases hxmem with h | h
        · exact h
        · exact absurd h hxfront_R
      have hxclD₁ : x ∈ closure D₁ := by
        by_contra hnot
        exact hxnotA ⟨hxD_R, hnot⟩
      have hxfront₁ : x ∈ frontier D₁ := by
        rw [(isOpen_perronChartDisk p₀ r₁).frontier_eq]
        exact ⟨hxclD₁, hxnotD₁⟩
      have hnormx : ‖e x - c‖ = r₁ :=
        norm_extChartAt_sub_eq_of_mem_frontier_perronChartDisk hr₁ hclosed₁ hxfront₁
      have hψx : ψ x = -1 := by
        have hpole : poleHarm p₀ x = Real.log r₁ := by
          unfold poleHarm
          rw [hnormx]
        dsimp [ψ]
        rw [hpole, sub_self, mul_zero, add_zero]
      have hxsrc : x ∈ e.source := by
        rcases closure_chartDisk_subset_image_closedBall hr₁ hclosed₁ hxclD₁ with
          ⟨w, hw, hweq⟩
        rw [← hweq]
        exact e.map_target (hclosed₁ hw)
      have hne : e x ≠ c := by
        intro h
        have hzero : ‖e x - c‖ = 0 := by rw [h, sub_self, norm_zero]
        linarith
      have hcont_pole : ContinuousAt (fun p => poleHarm p₀ p) x :=
        continuousAt_poleHarm hxsrc hne
      have hcont_ψ : ContinuousAt ψ x := by
        have h1 : ContinuousAt (fun p : X => poleHarm p₀ p - Real.log r₁) x :=
          hcont_pole.sub continuousAt_const
        have h2 : ContinuousAt (fun p : X => ((M + 1) / S) * (poleHarm p₀ p - Real.log r₁)) x :=
          continuousAt_const.mul h1
        exact continuousAt_const.add h2
      obtain ⟨V, hVopen, hxV, hV⟩ := hu.2.2.2 x hxfront₁ (ε / 2) (half_pos hε)
      have hψ_ev : ∀ᶠ y in 𝓝[A] x, -1 - ε / 2 < ψ y := by
        have h : ∀ᶠ y in 𝓝 x, -1 - ε / 2 < ψ y :=
          hcont_ψ.preimage_mem_nhds
            (isOpen_Ioi.mem_nhds (by rw [Set.mem_Ioi, hψx]; linarith))
        filter_upwards [h.filter_mono nhdsWithin_le_nhds] with y hy
        exact hy
      have hVA : ∀ᶠ y in 𝓝[A] x, y ∈ V :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (hVopen.mem_nhds hxV)
      have hevA : ∀ᶠ y in 𝓝[A] x, y ∈ A := self_mem_nhdsWithin
      filter_upwards [hVA, hevA, hψ_ev] with y hyV hyA hyψ
      have huy : u y ≤ -1 + ε / 2 := hV y ⟨hyV, hA_sub_U hyA⟩
      have : u y - ψ y < ε := by linarith
      linarith
  have hle : ∀ p ∈ A, u p - ψ p ≤ 0 :=
    SubharmonicOn.le_of_frontier_of_limsup hAopen hAcomp hAconn hsubdiff hlim
  intro p hp
  have hpA : p ∈ A := hp
  have h := hle p hpA
  have hup : u p ≤ ψ p := by linarith
  have hlogeq : poleHarm p₀ p = Real.log ‖e p - c‖ := by
    unfold poleHarm
    simp [e, c]
  have hψ_formula : ψ p = -1 + (M + 1) * (Real.log ‖e p - c‖ - Real.log r₁) /
      (Real.log R - Real.log r₁) := by
    dsimp [ψ, S]
    rw [hlogeq]
    field_simp [hSne]
  rw [hψ_formula] at hup
  simpa [he, hc, e, c] using hup

/-- General radial upper comparison for the Perron function, with outer radius `R` and
outer upper bound `M`. -/
theorem perronFunction_perronFamilyWithBound_le_radial_of_bound
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X]
    {Ω : Set X} {p₀ : X} {r₁ R M : ℝ}
    (hΩ : IsOpen Ω) (hr₁ : 0 < r₁) (hr₁R : r₁ < R)
    (hclosedR : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) R ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hD_R : perronChartDisk p₀ R ⊆ Ω)
    (hclD_R : closure (perronChartDisk p₀ R) ⊆ Ω)
    (hM : ∀ p ∈ frontier (perronChartDisk p₀ R),
      perronFunction (perronFamilyWithBound
        (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
        (frontier (perronChartDisk p₀ r₁))) p ≤ M) :
    ∀ p ∈ perronChartDisk p₀ R \ closure (perronChartDisk p₀ r₁),
      perronFunction (perronFamilyWithBound
        (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
        (frontier (perronChartDisk p₀ r₁))) p
        ≤ -1 + (M + 1) * (Real.log ‖extChartAt 𝓘(ℂ) p₀ p -
          extChartAt 𝓘(ℂ) p₀ p₀‖ - Real.log r₁) / (Real.log R - Real.log r₁) := by
  classical
  set U : Set X := Ω \ closure (perronChartDisk p₀ r₁) with hUdef
  set h : X → ℝ := perronFunction (perronFamilyWithBound U (-1)
    (frontier (perronChartDisk p₀ r₁))) with hdef
  have hUopen : IsOpen U := hΩ.sdiff isClosed_closure
  have hF : ∀ q ∈ frontier (perronChartDisk p₀ r₁), q ∉ U := by
    intro q hq hqU
    exact hqU.2 (frontier_subset_closure hq)
  have hℱ : PerronFamily U (perronFamilyWithBound U (-1)
      (frontier (perronChartDisk p₀ r₁))) :=
    perronFamilyWithBound_isPerronFamily hUopen (by norm_num) hF
  have hRpos : 0 < R := lt_trans hr₁ hr₁R
  have hclosed₁ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₁ ⊆
      (extChartAt 𝓘(ℂ) p₀).target :=
    (Metric.closedBall_subset_closedBall hr₁R.le).trans hclosedR
  have hclD₁_sub_D_R : closure (perronChartDisk p₀ r₁) ⊆ perronChartDisk p₀ R :=
    closure_chartDisk_subset_chartDisk hr₁ hr₁R hclosedR
  have hfront_sub_U : frontier (perronChartDisk p₀ R) ⊆ U := by
    intro x hx
    have hxcl : x ∈ closure (perronChartDisk p₀ R) := frontier_subset_closure hx
    have hxnotD_R : x ∉ perronChartDisk p₀ R := by
      have hx' := hx
      rw [(isOpen_perronChartDisk p₀ R).frontier_eq] at hx'
      exact hx'.2
    refine ⟨hclD_R hxcl, ?_⟩
    intro hmem
    exact hxnotD_R (hclD₁_sub_D_R hmem)
  intro p hp
  rw [hdef]
  unfold perronFunction
  apply csSup_le
  · obtain ⟨u, hu⟩ := hℱ.nonempty
    exact ⟨u p, u, hu, rfl⟩
  · rintro y ⟨u, hu, rfl⟩
    have hM_u : ∀ x ∈ frontier (perronChartDisk p₀ R), u x ≤ M := by
      intro x hx
      have hxU : x ∈ U := hfront_sub_U hx
      have hle : u x ≤ h x := by
        have := hℱ.le_perronFunction hxU hu
        simpa [h, U] using this
      exact hle.trans (hM x hx)
    exact perronFamilyWithBound_le_radial_of_bound hΩ hr₁ hr₁R hclosedR hD_R hclD_R hu hM_u p hp

/-- The Perron function of the bounded family is bounded above by the radial harmonic
function on the annulus `D₀ \ closure D₁`. -/
theorem perronFunction_perronFamilyWithBound_le_radial
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X]
    {Ω : Set X} {p₀ : X} {r₁ r₀ : ℝ}
    (hΩ : IsOpen Ω) (hr₁ : 0 < r₁) (hr₁₀ : r₁ < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hD₀ : perronChartDisk p₀ r₀ ⊆ Ω)
    (hclD₀ : closure (perronChartDisk p₀ r₀) ⊆ Ω) :
    ∀ p ∈ perronChartDisk p₀ r₀ \ closure (perronChartDisk p₀ r₁),
      perronFunction (perronFamilyWithBound
        (Ω \ closure (perronChartDisk p₀ r₁)) (-1) (frontier (perronChartDisk p₀ r₁))) p
        ≤ -1 + (Real.log ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ -
          Real.log r₁) / Real.log (r₀ / r₁) := by
  classical
  have hℱ : PerronFamily (Ω \ closure (perronChartDisk p₀ r₁))
      (perronFamilyWithBound (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
        (frontier (perronChartDisk p₀ r₁))) :=
    perronFamilyWithBound_isPerronFamily (hΩ.sdiff isClosed_closure) (by norm_num)
      (fun q hq hqU => hqU.2 (frontier_subset_closure hq))
  intro p hp
  unfold perronFunction
  apply csSup_le
  · obtain ⟨u, hu⟩ := hℱ.nonempty
    exact ⟨u p, u, hu, rfl⟩
  · rintro y ⟨u, hu, rfl⟩
    exact perronFamilyWithBound_le_radial hΩ hr₁ hr₁₀ hclosed₀ hD₀ hclD₀ hu p hp

/-- Inner gluing inequality for the Perron function of the bounded family: on the
annulus, with `K = log (r₀ / r₁)` and `C = log r₀`, the pole term `poleHarm - log r₀`
dominates `K * h` near the inner circle. -/
theorem perronFunction_perronFamilyWithBound_inner_ineq
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X]
    {Ω : Set X} {p₀ : X} {r₁ r₂ r₀ : ℝ}
    (hΩ : IsOpen Ω) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₀ : r₂ < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hD₀ : perronChartDisk p₀ r₀ ⊆ Ω)
    (hclD₀ : closure (perronChartDisk p₀ r₀) ⊆ Ω) :
    ∃ V : Set X, IsOpen V ∧ frontier (perronChartDisk p₀ r₁) ⊆ V ∧
      ∀ p ∈ V ∩ (perronChartDisk p₀ r₂ \ perronChartDisk p₀ r₁),
        Real.log (r₀ / r₁) * perronFunction (perronFamilyWithBound
          (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
          (frontier (perronChartDisk p₀ r₁))) p
        ≤ poleHarm p₀ p - Real.log r₀ := by
  classical
  set D₀ : Set X := perronChartDisk p₀ r₀ with hD₀def
  set D₁ : Set X := perronChartDisk p₀ r₁ with hD₁def
  set D₂ : Set X := perronChartDisk p₀ r₂ with hD₂def
  set U : Set X := Ω \ closure D₁ with hUdef
  set L : ℝ := Real.log (r₀ / r₁) with hL
  have hr₁₀ : r₁ < r₀ := lt_trans hr₁₂ hr₂₀
  have hr₀ : 0 < r₀ := lt_trans hr₁ hr₁₀
  have hLpos : 0 < L := by
    rw [hL]
    apply Real.log_pos
    rw [one_lt_div hr₁]
    exact hr₁₀
  have hUopen : IsOpen U := hΩ.sdiff isClosed_closure
  have hF : ∀ q ∈ frontier D₁, q ∉ U := by
    intro q hq hqU
    exact hqU.2 (frontier_subset_closure hq)
  obtain ⟨hharm, hbounds, hFval⟩ := perronFunction_perronFamilyWithBound
    hUopen (by norm_num : (-1 : ℝ) ≤ 0) hF
  have hrad := perronFunction_perronFamilyWithBound_le_radial
    hΩ hr₁ hr₁₀ hclosed₀ hD₀ hclD₀
  have hclD₁_sub_D₀ : closure D₁ ⊆ D₀ :=
    closure_chartDisk_subset_chartDisk hr₁ hr₁₀ hclosed₀
  have hD₂_sub_D₀ : D₂ ⊆ D₀ := perronChartDisk_mono hr₂₀.le
  have hclosed₁ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₁ ⊆
      (extChartAt 𝓘(ℂ) p₀).target :=
    (Metric.closedBall_subset_closedBall hr₁₀.le).trans hclosed₀
  have hL_eq : L = Real.log r₀ - Real.log r₁ := by
    rw [hL]
    exact Real.log_div hr₀.ne' hr₁.ne'
  refine ⟨D₀, isOpen_perronChartDisk p₀ r₀, ?_, ?_⟩
  · exact (frontier_subset_closure).trans hclD₁_sub_D₀
  · intro p hp
    have hpD₀ : p ∈ D₀ := hp.1
    have hpD₂ : p ∈ D₂ := hp.2.1
    have hpnotD₁ : p ∉ D₁ := hp.2.2
    by_cases hpcl : p ∈ closure D₁
    · have hpfront : p ∈ frontier D₁ := by
        rw [(isOpen_perronChartDisk p₀ r₁).frontier_eq]
        exact ⟨hpcl, hpnotD₁⟩
      have hval : perronFunction (perronFamilyWithBound U (-1) (frontier D₁)) p = -1 :=
        hFval p hpfront
      have hnorm : ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ = r₁ :=
        norm_extChartAt_sub_eq_of_mem_frontier_perronChartDisk hr₁ hclosed₁ hpfront
      rw [hval]
      have hpole : poleHarm p₀ p = Real.log r₁ := by
        unfold poleHarm
        rw [hnorm]
      rw [hpole, hL_eq]
      linarith
    · have hpA : p ∈ D₀ \ closure D₁ := ⟨hpD₀, hpcl⟩
      have hle := hrad p hpA
      have hle' : perronFunction (perronFamilyWithBound U (-1) (frontier D₁)) p ≤
          -1 + (poleHarm p₀ p - Real.log r₁) / L := by
        simpa [poleHarm, L, U] using hle
      have hmul : L * perronFunction (perronFamilyWithBound U (-1) (frontier D₁)) p ≤
          L * (-1 + (poleHarm p₀ p - Real.log r₁) / L) :=
        mul_le_mul_of_nonneg_left hle' hLpos.le
      have hkey : L * (-1 + (poleHarm p₀ p - Real.log r₁) / L) =
          poleHarm p₀ p - Real.log r₀ := by
        field_simp [hLpos.ne']
        rw [hL_eq]
        ring
      linarith

/-- General inner gluing inequality derived from the two-radius radial comparison.  The
outer radius `R` of the comparison may be chosen anywhere in `(r₁, r₀]`, and `M` is any
upper bound for the Perron function on `frontier (perronChartDisk p₀ R)`. -/
theorem perronFunction_perronFamilyWithBound_inner_ineq_of_bound
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X]
    {Ω : Set X} {p₀ : X} {r₁ r₂ r₀ R M K C : ℝ}
    (hΩ : IsOpen Ω) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₀ : r₂ < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hD₀ : perronChartDisk p₀ r₀ ⊆ Ω)
    (hclD₀ : closure (perronChartDisk p₀ r₀) ⊆ Ω)
    (hR : r₁ < R) (hRr₀ : R ≤ r₀)
    (hM : ∀ p ∈ frontier (perronChartDisk p₀ R),
      perronFunction (perronFamilyWithBound
        (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
        (frontier (perronChartDisk p₀ r₁))) p ≤ M)
    (hK : 0 < K)
    (hinner_alg : ∀ s ∈ Set.Icc (0 : ℝ) (Real.log R - Real.log r₁),
        K * (-1 + (M + 1) * (s / (Real.log R - Real.log r₁)))
          ≤ Real.log r₁ + s - C) :
    ∃ V : Set X, IsOpen V ∧ frontier (perronChartDisk p₀ r₁) ⊆ V ∧
      ∀ p ∈ V ∩ (perronChartDisk p₀ r₂ \ perronChartDisk p₀ r₁),
        K * perronFunction (perronFamilyWithBound
          (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
          (frontier (perronChartDisk p₀ r₁))) p ≤ poleHarm p₀ p - C := by
  classical
  set U : Set X := Ω \ closure (perronChartDisk p₀ r₁) with hUdef
  set h : X → ℝ := perronFunction (perronFamilyWithBound U (-1)
    (frontier (perronChartDisk p₀ r₁))) with hdef
  have hUopen : IsOpen U := hΩ.sdiff isClosed_closure
  have hF : ∀ q ∈ frontier (perronChartDisk p₀ r₁), q ∉ U := by
    intro q hq hqU
    exact hqU.2 (frontier_subset_closure hq)
  obtain ⟨_hharm, _hbounds, hFval⟩ := perronFunction_perronFamilyWithBound hUopen
    (by norm_num : (-1 : ℝ) ≤ 0) hF
  set e := extChartAt 𝓘(ℂ) p₀ with he
  set c := e p₀ with hc
  set S : ℝ := Real.log R - Real.log r₁ with hS
  have hr₁₀ : r₁ < r₀ := lt_trans hr₁₂ hr₂₀
  have hRpos : 0 < R := lt_trans hr₁ hR
  have hSpos : 0 < S := by
    rw [hS]
    exact sub_pos.mpr (Real.log_lt_log hr₁ hR)
  have hSraw_pos : 0 < Real.log R - Real.log r₁ := by simpa [hS] using hSpos
  have hclosed₁ : Metric.closedBall (e p₀) r₁ ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hr₁₀.le).trans hclosed₀
  have hclosedR : Metric.closedBall (e p₀) R ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hRr₀).trans hclosed₀
  have hD_R : perronChartDisk p₀ R ⊆ Ω :=
    (perronChartDisk_mono hRr₀).trans hD₀
  have hclD_R : closure (perronChartDisk p₀ R) ⊆ Ω :=
    ((closure_mono (perronChartDisk_mono hRr₀))).trans hclD₀
  have hM' : ∀ p ∈ frontier (perronChartDisk p₀ R), h p ≤ M := by
    simpa [h, U] using hM
  have hrad := perronFunction_perronFamilyWithBound_le_radial_of_bound
    hΩ hr₁ hR hclosedR hD_R hclD_R hM'
  refine ⟨perronChartDisk p₀ R, isOpen_perronChartDisk p₀ R, ?_, ?_⟩
  · exact (frontier_subset_closure).trans
      (closure_chartDisk_subset_chartDisk hr₁ hR hclosedR)
  · intro p hp
    have hpDR : p ∈ perronChartDisk p₀ R := hp.1
    have hpnotD1 : p ∉ perronChartDisk p₀ r₁ := hp.2.2
    by_cases hpcl : p ∈ closure (perronChartDisk p₀ r₁)
    · have hpfront : p ∈ frontier (perronChartDisk p₀ r₁) := by
        rw [(isOpen_perronChartDisk p₀ r₁).frontier_eq]
        exact ⟨hpcl, hpnotD1⟩
      have hval : h p = -1 := hFval p hpfront
      have hnorm : ‖e p - c‖ = r₁ :=
        norm_extChartAt_sub_eq_of_mem_frontier_perronChartDisk hr₁ hclosed₁ hpfront
      have hpole : poleHarm p₀ p = Real.log r₁ := by
        unfold poleHarm
        rw [hnorm]
      rw [hval, hpole]
      have hs0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.log R - Real.log r₁) :=
        ⟨le_rfl, hSraw_pos.le⟩
      have halg := hinner_alg 0 hs0
      have halg' : K * (-1) ≤ Real.log r₁ - C := by
        simpa using halg
      linarith
    · have hpA : p ∈ perronChartDisk p₀ R \ closure (perronChartDisk p₀ r₁) :=
        ⟨hpDR, hpcl⟩
      have hle := hrad p hpA
      have hnorm_lt : ‖e p - c‖ < R := by
        have hmem : e p ∈ Metric.ball (e p₀) R := by
          simpa only [Set.mem_preimage] using hpDR.2
        rw [Metric.mem_ball, dist_eq_norm] at hmem
        exact hmem
      have hnorm_gt : r₁ < ‖e p - c‖ := by
        by_contra hle'
        have hle'' : ‖e p - c‖ ≤ r₁ := le_of_not_gt hle'
        have hmem_closed : e p ∈ Metric.closedBall (e p₀) r₁ := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact hle''
        have hmem_image : p ∈ e.symm '' Metric.closedBall (e p₀) r₁ :=
          ⟨e p, hmem_closed, e.left_inv hpDR.1⟩
        have hcl' : p ∈ closure (perronChartDisk p₀ r₁) := by
          rw [closure_perronChartDisk_eq_image_closedBall hr₁ hclosed₁]
          exact hmem_image
        exact hpcl hcl'
      have hnorm_pos : 0 < ‖e p - c‖ := lt_trans hr₁ hnorm_gt
      have hlog_gt : 0 < Real.log ‖e p - c‖ - Real.log r₁ :=
        sub_pos.mpr (Real.log_lt_log hr₁ hnorm_gt)
      have hlog_lt : Real.log ‖e p - c‖ - Real.log r₁ < S := by
        rw [hS]
        have := Real.log_lt_log hnorm_pos hnorm_lt
        linarith
      let s : ℝ := poleHarm p₀ p - Real.log r₁
      have hs_val : s = Real.log ‖e p - c‖ - Real.log r₁ := by
        dsimp [s]
        unfold poleHarm
        simp [e, c]
      have hs' : s ∈ Set.Icc (0 : ℝ) (Real.log R - Real.log r₁) := by
        constructor
        · linarith [hs_val, hlog_gt]
        · rw [← hS]
          linarith [hs_val, hlog_lt]
      have halg := hinner_alg s hs'
      have hrad' : h p ≤ -1 + (M + 1) * (Real.log ‖e p - c‖ - Real.log r₁) /
          (Real.log R - Real.log r₁) := by
        simp only [h, U]
        have hEq : ‖e p - c‖ = ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ := by
          simp [e, c]
        rw [hEq]
        exact hle
      have hrad_s : h p ≤ -1 + (M + 1) * (s / S) := by
        rw [hs_val, hS]
        have hEq : (M + 1) * (Real.log ‖e p - c‖ - Real.log r₁) /
            (Real.log R - Real.log r₁) =
            (M + 1) * ((Real.log ‖e p - c‖ - Real.log r₁) /
              (Real.log R - Real.log r₁)) := by
          field_simp [hSraw_pos.ne']
        rwa [hEq] at hrad'
      have hmul : K * h p ≤ K * (-1 + (M + 1) * (s / S)) :=
        mul_le_mul_of_nonneg_left hrad_s hK.le
      have hpole_eq : poleHarm p₀ p - C = Real.log r₁ + s - C := by
        dsimp [s]
        ring
      linarith

/-- The Perron function of the bounded family is strictly negative on the connected
excision domain `Ω \ closure D₁`. -/
theorem perronFunction_perronFamilyWithBound_neg
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X]
    {Ω : Set X} {p₀ : X} {r₁ r₀ : ℝ}
    (hΩ : IsOpen Ω) (hr₁ : 0 < r₁) (hr₁₀ : r₁ < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hD₀ : perronChartDisk p₀ r₀ ⊆ Ω)
    (hclD₀ : closure (perronChartDisk p₀ r₀) ⊆ Ω)
    (hUconn : IsConnected (Ω \ closure (perronChartDisk p₀ r₁))) :
    ∀ p ∈ Ω \ closure (perronChartDisk p₀ r₁),
      perronFunction (perronFamilyWithBound
        (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
        (frontier (perronChartDisk p₀ r₁))) p < 0 := by
  classical
  set U : Set X := Ω \ closure (perronChartDisk p₀ r₁) with hUdef
  set h : X → ℝ := perronFunction (perronFamilyWithBound U (-1)
    (frontier (perronChartDisk p₀ r₁))) with hdef
  have hUopen : IsOpen U := hΩ.sdiff isClosed_closure
  have hF : ∀ q ∈ frontier (perronChartDisk p₀ r₁), q ∉ U := by
    intro q hq hqU
    exact hqU.2 (frontier_subset_closure hq)
  obtain ⟨hharm, hbounds, _hFval⟩ := perronFunction_perronFamilyWithBound
    hUopen (by norm_num : (-1 : ℝ) ≤ 0) hF
  have hsub : SubharmonicOn U h := hharm.toSubharmonicOnCharts.toSubharmonicOn hUopen
  have hrad := perronFunction_perronFamilyWithBound_le_radial
    hΩ hr₁ hr₁₀ hclosed₀ hD₀ hclD₀
  have hr₀ : 0 < r₀ := lt_trans hr₁ hr₁₀
  have hLpos : 0 < Real.log (r₀ / r₁) := by
    apply Real.log_pos
    rw [one_lt_div hr₁]
    exact hr₁₀
  have hL_eq : Real.log (r₀ / r₁) = Real.log r₀ - Real.log r₁ :=
    Real.log_div hr₀.ne' hr₁.ne'
  -- A point in the annulus where the radial bound is strictly negative.
  obtain ⟨pA, hpA⟩ := exists_mem_perronChartDisk_sdiff_closure hr₁ hr₁₀ hclosed₀
  have hpA_D₀ : pA ∈ perronChartDisk p₀ r₀ := hpA.1
  have hpA_notcl : pA ∉ closure (perronChartDisk p₀ r₁) := hpA.2
  have hpA_U : pA ∈ U := ⟨hD₀ hpA_D₀, hpA_notcl⟩
  have hpA_lt : h pA < 0 := by
    have hle := hrad pA hpA
    have hball : extChartAt 𝓘(ℂ) p₀ pA ∈
        Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) r₀ := by
      simpa only [Set.mem_preimage] using hpA_D₀.2
    have hnorm_lt : ‖extChartAt 𝓘(ℂ) p₀ pA - extChartAt 𝓘(ℂ) p₀ p₀‖ < r₀ := by
      rw [Metric.mem_ball, dist_eq_norm] at hball
      exact hball
    have hpA_ne : pA ≠ p₀ := by
      intro hpeq
      apply hpA_notcl
      rw [hpeq]
      exact subset_closure (center_mem_perronChartDisk hr₁)
    have hnorm_pos : 0 < ‖extChartAt 𝓘(ℂ) p₀ pA - extChartAt 𝓘(ℂ) p₀ p₀‖ := by
      by_contra hnot
      have hzero : ‖extChartAt 𝓘(ℂ) p₀ pA - extChartAt 𝓘(ℂ) p₀ p₀‖ = 0 :=
        le_antisymm (le_of_not_gt hnot) (norm_nonneg _)
      have heq : extChartAt 𝓘(ℂ) p₀ pA = extChartAt 𝓘(ℂ) p₀ p₀ := by
        exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
      apply hpA_ne
      apply (extChartAt 𝓘(ℂ) p₀).injOn (perronChartDisk_subset_source p₀ r₀ hpA_D₀)
        (mem_extChartAt_source p₀)
      simpa using heq
    have hlog_lt : Real.log ‖extChartAt 𝓘(ℂ) p₀ pA - extChartAt 𝓘(ℂ) p₀ p₀‖ <
        Real.log r₀ := Real.log_lt_log hnorm_pos hnorm_lt
    have hfrac_lt :
        (Real.log ‖extChartAt 𝓘(ℂ) p₀ pA - extChartAt 𝓘(ℂ) p₀ p₀‖ - Real.log r₁) /
          Real.log (r₀ / r₁) < 1 := by
      rw [div_lt_one hLpos]
      rw [hL_eq]
      linarith
    have hbound : h pA ≤ -1 + (Real.log ‖extChartAt 𝓘(ℂ) p₀ pA -
        extChartAt 𝓘(ℂ) p₀ p₀‖ - Real.log r₁) / Real.log (r₀ / r₁) := by
      simpa [h, U] using hle
    linarith
  -- Strict negativity everywhere follows from the strong maximum principle.
  intro p hp
  have hpU : p ∈ U := hp
  have hle0 : h p ≤ 0 := (hbounds p hpU).2
  by_contra hnotneg
  have hpzero : h p = 0 := le_antisymm hle0 (le_of_not_gt hnotneg)
  have hmax : IsMaxOn h U p := by
    rw [isMaxOn_iff]
    intro q hq
    rw [hpzero]
    exact (hbounds q hq).2
  have hconst := SubharmonicOn.eq_const_of_isMaxOn hUopen hUconn.isPreconnected hsub hpU hmax
  have hpA_eq : h pA = 0 := by
    rw [hconst pA hpA_U, hpzero]
  linarith
/-- On any compact subset of the connected excision domain, the Perron function is bounded
away from zero by a uniform negative constant. -/
theorem perronFunction_perronFamilyWithBound_le_neg_on_compact
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X]
    {Ω : Set X} {p₀ : X} {r₁ r₀ : ℝ}
    (hΩ : IsOpen Ω) (hr₁ : 0 < r₁) (hr₁₀ : r₁ < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hD₀ : perronChartDisk p₀ r₀ ⊆ Ω)
    (hclD₀ : closure (perronChartDisk p₀ r₀) ⊆ Ω)
    (hUconn : IsConnected (Ω \ closure (perronChartDisk p₀ r₁)))
    {K : Set X} (hK : IsCompact K)
    (hKU : K ⊆ Ω \ closure (perronChartDisk p₀ r₁)) :
    ∃ β > 0, ∀ p ∈ K,
      perronFunction (perronFamilyWithBound
        (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
        (frontier (perronChartDisk p₀ r₁))) p ≤ -β := by
  classical
  set U : Set X := Ω \ closure (perronChartDisk p₀ r₁) with hUdef
  set h : X → ℝ := perronFunction (perronFamilyWithBound U (-1)
    (frontier (perronChartDisk p₀ r₁))) with hdef
  have hUopen : IsOpen U := hΩ.sdiff isClosed_closure
  have hF : ∀ q ∈ frontier (perronChartDisk p₀ r₁), q ∉ U := by
    intro q hq hqU
    exact hqU.2 (frontier_subset_closure hq)
  have hharm : HarmonicOnCharts U h := by
    obtain ⟨h1, _, _⟩ := perronFunction_perronFamilyWithBound hUopen
      (by norm_num : (-1 : ℝ) ≤ 0) hF
    simpa [h, U] using h1
  have hneg : ∀ p ∈ U, h p < 0 := by
    simpa [h, U] using
      perronFunction_perronFamilyWithBound_neg hΩ hr₁ hr₁₀ hclosed₀ hD₀ hclD₀ hUconn
  have hcont : ContinuousOn h U := hharm.continuousOn
  by_cases hKempty : K = ∅
  · refine ⟨1, by norm_num, ?_⟩
    intro p hp
    rw [hKempty] at hp
    exact hp.elim
  · have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKempty
    have hcontK : ContinuousOn h K := hcont.mono hKU
    obtain ⟨x, hxK, hxmax⟩ := hK.exists_isMaxOn hKne hcontK
    have hxneg : h x < 0 := hneg x (hKU hxK)
    refine ⟨-(h x) / 2, by linarith, ?_⟩
    intro p hp
    have hle : h p ≤ h x := (isMaxOn_iff.mp hxmax) p hp
    linarith

/-- Uniform negative gap for the Perron function on `closure D₀ \ closure D₁`, obtained
by closing the outer compact part and using the radial upper bound on the inner part. -/
lemma perronFunction_perronFamilyWithBound_exists_beta
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X]
    {Ω : Set X} {p₀ : X} {r₁ r₂ r₀ : ℝ}
    (hΩ : IsOpen Ω) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₀ : r₂ < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hD₀ : perronChartDisk p₀ r₀ ⊆ Ω)
    (hclD₀ : closure (perronChartDisk p₀ r₀) ⊆ Ω)
    (hUconn : IsConnected (Ω \ closure (perronChartDisk p₀ r₁))) :
    ∃ β > 0, ∀ p ∈ closure (perronChartDisk p₀ r₀) \ closure (perronChartDisk p₀ r₁),
      perronFunction (perronFamilyWithBound
        (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
        (frontier (perronChartDisk p₀ r₁))) p ≤ -β := by
  classical
  set D₀ : Set X := perronChartDisk p₀ r₀ with hD₀def
  set D₁ : Set X := perronChartDisk p₀ r₁ with hD₁def
  set D₂ : Set X := perronChartDisk p₀ r₂ with hD₂def
  set U : Set X := Ω \ closure D₁ with hUdef
  set h : X → ℝ := perronFunction (perronFamilyWithBound U (-1) (frontier D₁)) with hdef
  set e := extChartAt 𝓘(ℂ) p₀ with he
  set c := e p₀ with hc
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  have hr₁₀ : r₁ < r₀ := lt_trans hr₁₂ hr₂₀
  have hr₀ : 0 < r₀ := lt_trans hr₁ hr₁₀
  have hclosed₂ : Metric.closedBall (e p₀) r₂ ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hr₂₀.le).trans hclosed₀
  have hclosed₁ : Metric.closedBall (e p₀) r₁ ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hr₁₀.le).trans hclosed₀
  have hclD₁_sub_D₂ : closure D₁ ⊆ D₂ :=
    closure_chartDisk_subset_chartDisk hr₁ hr₁₂ hclosed₂
  have hclD₂_sub_D₀ : closure D₂ ⊆ D₀ :=
    closure_chartDisk_subset_chartDisk hr₂ hr₂₀ hclosed₀
  let Kout : Set X := closure D₀ \ D₂
  have hKout_closed : IsClosed Kout :=
    isClosed_closure.inter (isOpen_perronChartDisk p₀ r₂).isClosed_compl
  have hKout_comp : IsCompact Kout :=
    (isCompact_closure_perronChartDisk hr₀ hclosed₀).of_isClosed_subset
      hKout_closed (fun p hp => hp.1)
  have hKout_sub_U : Kout ⊆ U := by
    intro p hp
    refine ⟨hclD₀ hp.1, ?_⟩
    intro hmem
    exact hp.2 (hclD₁_sub_D₂ hmem)
  obtain ⟨βout, hβoutpos, hβout⟩ :=
    perronFunction_perronFamilyWithBound_le_neg_on_compact hΩ hr₁ hr₁₀ hclosed₀
      hD₀ hclD₀ hUconn hKout_comp hKout_sub_U
  set L0 : ℝ := Real.log (r₀ / r₁) with hL0
  set L2 : ℝ := Real.log (r₂ / r₁) with hL2
  have hdiv₀ : 0 < r₀ / r₁ := div_pos hr₀ hr₁
  have hdiv₂ : 0 < r₂ / r₁ := div_pos hr₂ hr₁
  have hL0pos : 0 < L0 := by
    rw [hL0]
    exact Real.log_pos (by rw [one_lt_div hr₁]; exact hr₁₀)
  have hL2pos : 0 < L2 := by
    rw [hL2]
    exact Real.log_pos (by rw [one_lt_div hr₁]; exact hr₁₂)
  have hL2_eq : L2 = Real.log r₂ - Real.log r₁ := by
    rw [hL2]
    exact Real.log_div hr₂.ne' hr₁.ne'
  have hL2_lt : L2 < L0 := by
    rw [hL0, hL2]
    rw [Real.log_div hr₀.ne' hr₁.ne', Real.log_div hr₂.ne' hr₁.ne']
    have := Real.log_lt_log hr₂ hr₂₀
    linarith
  let βin : ℝ := 1 - L2 / L0
  have hβinpos : 0 < βin := by
    dsimp [βin]
    rw [sub_pos, div_lt_one hL0pos]
    exact hL2_lt
  have hrad := perronFunction_perronFamilyWithBound_le_radial
    hΩ hr₁ hr₁₀ hclosed₀ hD₀ hclD₀
  have hgap_inner : ∀ p ∈ closure D₂ \ closure D₁, h p ≤ -βin := by
    intro p hp
    have hpclD2 : p ∈ closure D₂ := hp.1
    have hpnotclD1 : p ∉ closure D₁ := hp.2
    have hpD₀ : p ∈ D₀ := hclD₂_sub_D₀ hpclD2
    have hpA : p ∈ D₀ \ closure D₁ := ⟨hpD₀, hpnotclD1⟩
    have hle := hrad p hpA
    have hnorm_le : ‖e p - c‖ ≤ r₂ := by
      have hpclD2' := hpclD2
      rw [closure_perronChartDisk_eq_image_closedBall hr₂ hclosed₂] at hpclD2'
      rcases hpclD2' with ⟨w, hw, hweq⟩
      have hwt : w ∈ e.target := hclosed₂ hw
      have hp_e : e p = w := by
        rw [← hweq]
        exact e.right_inv hwt
      calc
        ‖e p - c‖ = ‖w - e p₀‖ := by rw [hp_e]
        _ = dist w (e p₀) := by rw [dist_eq_norm]
        _ ≤ r₂ := Metric.mem_closedBall.mp hw
    have hnorm_gt : r₁ < ‖e p - c‖ := by
      by_contra hle'
      have hle'' : ‖e p - c‖ ≤ r₁ := le_of_not_gt hle'
      have hmc : e p ∈ Metric.closedBall (e p₀) r₁ := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hle''
      have hsrc : p ∈ e.source := perronChartDisk_subset_source p₀ r₀ hpD₀
      have hmi : p ∈ e.symm '' Metric.closedBall (e p₀) r₁ :=
        ⟨e p, hmc, e.left_inv hsrc⟩
      have hcl' : p ∈ closure D₁ := by
        rw [closure_perronChartDisk_eq_image_closedBall hr₁ hclosed₁]
        exact hmi
      exact hpnotclD1 hcl'
    have hnorm_pos : 0 < ‖e p - c‖ := lt_trans hr₁ hnorm_gt
    have hlog_le : Real.log ‖e p - c‖ - Real.log r₁ ≤ L2 := by
      rw [hL2_eq]
      have := Real.log_le_log hnorm_pos hnorm_le
      linarith
    have hle' : h p ≤ -1 + (Real.log ‖e p - c‖ - Real.log r₁) / L0 := by
      have hnorm_eq : ‖e p - c‖ =
          ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ := by
        simp [e, c]
      rw [hnorm_eq, hL0]
      simpa [h, U] using hle
    have hle'' : h p ≤ -1 + L2 / L0 := by
      have := div_le_div_of_nonneg_right hlog_le hL0pos.le
      linarith
    have hβin_eq : -βin = -1 + L2 / L0 := by
      dsimp [βin]
      ring
    linarith [hβin_eq]
  let β : ℝ := min βout βin
  have hβpos : 0 < β := lt_min hβoutpos hβinpos
  refine ⟨β, hβpos, ?_⟩
  intro p hp
  have hpclD0 : p ∈ closure D₀ := hp.1
  have hpnotclD1 : p ∉ closure D₁ := hp.2
  by_cases hpD₂ : p ∈ D₂
  · have hle : h p ≤ -βin :=
      hgap_inner p ⟨subset_closure hpD₂, hpnotclD1⟩
    have hmin : β ≤ βin := min_le_right _ _
    have : -βin ≤ -β := by linarith
    have hle' : h p ≤ -β := by linarith
    simpa [h, U] using hle'
  · have hpKout : p ∈ Kout := ⟨hpclD0, hpD₂⟩
    have hle : perronFunction (perronFamilyWithBound U (-1) (frontier D₁)) p ≤ -βout :=
      hβout p hpKout
    have hle' : h p ≤ -βout := by simpa [h, U] using hle
    have hmin : β ≤ βout := min_le_left _ _
    have : -βout ≤ -β := by linarith
    have hres : h p ≤ -β := by linarith
    simpa [h, U] using hres

/-! ## Outer gluing inequality -/

/-- Outer gluing inequality for the Perron function of the bounded family, assuming a
uniform lower bound `h ≥ -α` (`α < 1`) on the outer frontier circle. -/
theorem perronFunction_perronFamilyWithBound_outer_ineq
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X]
    {Ω : Set X} {p₀ : X} {r₁ r₂ r₀ : ℝ}
    (hΩ : IsOpen Ω) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₀ : r₂ < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hD₀ : perronChartDisk p₀ r₀ ⊆ Ω)
    (hclD₀ : closure (perronChartDisk p₀ r₀) ⊆ Ω)
    {K C α : ℝ} (hK : 0 < K) (hα : α < 1)
    (hα_bound : ∀ p ∈ frontier (perronChartDisk p₀ r₂),
      -α ≤ perronFunction (perronFamilyWithBound
        (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
        (frontier (perronChartDisk p₀ r₁))) p)
    (hC : Real.log r₂ + K * α < C) :
    ∃ W : Set X, IsOpen W ∧ frontier (perronChartDisk p₀ r₂) ⊆ W ∧
      ∀ p ∈ W ∩ (perronChartDisk p₀ r₂ \ closure (perronChartDisk p₀ r₁)),
        poleHarm p₀ p - C ≤ K * perronFunction (perronFamilyWithBound
          (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
          (frontier (perronChartDisk p₀ r₁))) p := by
  classical
  set D₀ : Set X := perronChartDisk p₀ r₀ with hD₀def
  set D₁ : Set X := perronChartDisk p₀ r₁ with hD₁def
  set D₂ : Set X := perronChartDisk p₀ r₂ with hD₂def
  set U : Set X := Ω \ closure D₁ with hUdef
  set h : X → ℝ := perronFunction (perronFamilyWithBound U (-1) (frontier D₁)) with hdef
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  have hUopen : IsOpen U := hΩ.sdiff isClosed_closure
  have hF : ∀ q ∈ frontier D₁, q ∉ U := by
    intro q hq hqU
    exact hqU.2 (frontier_subset_closure hq)
  obtain ⟨hharm, _, _⟩ := perronFunction_perronFamilyWithBound hUopen
    (by norm_num : (-1 : ℝ) ≤ 0) hF
  have hclosed₂ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₂ ⊆
      (extChartAt 𝓘(ℂ) p₀).target :=
    (Metric.closedBall_subset_closedBall hr₂₀.le).trans hclosed₀
  have hclD₁_sub_D₂ : closure D₁ ⊆ D₂ :=
    closure_chartDisk_subset_chartDisk hr₁ hr₁₂ hclosed₂
  have hclD₂_sub_D₀ : closure D₂ ⊆ D₀ :=
    closure_chartDisk_subset_chartDisk hr₂ hr₂₀ hclosed₀
  -- Open domain of continuity for both sides of the inequality.
  let S : Set X := (D₀ \ {p₀}) ∩ U
  have hD₀punct_open : IsOpen (D₀ \ {p₀}) :=
    (isOpen_perronChartDisk p₀ r₀).sdiff isClosed_singleton
  have hSopen : IsOpen S := hD₀punct_open.inter hUopen
  have hS_sub_source : S ⊆ (extChartAt 𝓘(ℂ) p₀).source :=
    fun p hp => perronChartDisk_subset_source p₀ r₀ hp.1.1
  have hp₀_not_S : p₀ ∉ S := by
    intro hp
    exact hp.1.2 (Set.mem_singleton p₀)
  have hpole_cont : ContinuousOn (fun p => poleHarm p₀ p) S :=
    (continuousOn_poleHarm hS_sub_source hp₀_not_S) -- need correct invocation
  have hh_cont : ContinuousOn h S := (hharm.continuousOn).mono Set.inter_subset_right
  let f : X → ℝ := fun p => poleHarm p₀ p - C - K * h p
  have hf_cont : ContinuousOn f S :=
    (hpole_cont.sub continuousOn_const).sub (hh_cont.const_mul K)
  let W : Set X := S ∩ f ⁻¹' Set.Iio 0
  have hWopen : IsOpen W := hf_cont.isOpen_inter_preimage hSopen isOpen_Iio
  have hfront_sub : frontier D₂ ⊆ W := by
    intro p hp
    have hnorm : ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ = r₂ :=
      norm_extChartAt_sub_eq_of_mem_frontier_perronChartDisk hr₂ hclosed₂ hp
    have hp_cl : p ∈ closure D₂ := frontier_subset_closure hp
    have hp_notD₂ : p ∉ D₂ := by
      have hp' := hp
      rw [(isOpen_perronChartDisk p₀ r₂).frontier_eq] at hp'
      exact hp'.2
    have hpD₀ : p ∈ D₀ := hclD₂_sub_D₀ hp_cl
    have hpU : p ∈ U := by
      refine ⟨hD₀ hpD₀, ?_⟩
      intro hmem
      exact hp_notD₂ (hclD₁_sub_D₂ hmem)
    have hpneq : p ≠ p₀ := by
      intro hpeq
      have hzero : ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ = 0 := by
        rw [hpeq, sub_self, norm_zero]
      linarith
    have hpS : p ∈ S := ⟨⟨hpD₀, hpneq⟩, hpU⟩
    have hpole : poleHarm p₀ p = Real.log r₂ := by
      unfold poleHarm
      rw [hnorm]
    have hh_ge : -α ≤ h p := by
      simpa [h, U, D₁] using hα_bound p hp
    have hKmul : K * (-α) ≤ K * h p :=
      mul_le_mul_of_nonneg_left hh_ge hK.le
    have hstrict : f p < 0 := by
      dsimp [f]
      rw [hpole]
      linarith
    exact ⟨hpS, hstrict⟩
  refine ⟨W, hWopen, hfront_sub, ?_⟩
  intro p hp
  have hpW : p ∈ W := hp.1
  have hflt : f p < 0 := hpW.2
  dsimp [f] at hflt
  linarith

/-- A barrier bump belongs to the bounded Perron family and takes a value strictly above
`-1` somewhere inside `Ω \ closure D₁`. -/
theorem exists_perronFamilyWithBound_barrier_bump
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {Ω : Set X} (hΩ : IsOpen Ω) {p₀ : X} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hclosed₂ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₂ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    {q : X} (hq : q ∈ frontier Ω) (B : FrontierBarrier Ω q)
    (hB_disj : ∀ p ∈ perronChartDisk p₀ r₂, p ∉ B.nhd) :
    ∃ u ∈ perronFamilyWithBound (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
          (frontier (perronChartDisk p₀ r₁)),
        ∃ p ∈ Ω \ closure (perronChartDisk p₀ r₁), -1 < u p := by
  classical
  set U0 : Set X := Ω \ closure (perronChartDisk p₀ r₁) with hU0def
  set F : Set X := frontier (perronChartDisk p₀ r₁) with hFdef
  have hU0open : IsOpen U0 := hΩ.sdiff isClosed_closure
  obtain ⟨c, hc, hc_bound⟩ := B.pos_on_frontier
  let C : ℝ := 2 / c
  have hCpos : 0 < C := div_pos (by norm_num) hc
  obtain ⟨V, hVopen, hfront_sub_V, hVbar⟩ :=
    exists_open_barrier_lower_bound B hc hc_bound
  let D : Set X := B.nhd ∩ U0
  have hDopen : IsOpen D := B.isOpen_nhd.inter hU0open
  let term : X → ℝ := fun p => C * (-B.barrier p)
  let v : X → ℝ := fun p => if p ∈ D then max (-1) (term p) else -1
  have hnegD : HarmonicOnCharts D (fun p => -B.barrier p) :=
    B.neg_harmonic.mono (fun p hp => ⟨hp.1, hp.2.1⟩) hDopen
  have hterm_charts : SubharmonicOnCharts D term :=
    SubharmonicOnCharts.const_smul hCpos.le hnegD.toSubharmonicOnCharts
  have hVterm_le : ∀ p ∈ V ∩ D, term p ≤ -1 := by
    intro p hp
    have hpD : p ∈ D := hp.2
    have hpclN : p ∈ closure B.nhd := subset_closure hpD.1
    have hb_ge : c / 2 ≤ B.barrier p :=
      hVbar p ⟨⟨hp.1, hpclN⟩, subset_closure hpD.2.1⟩
    have hCb_ge : 1 ≤ C * B.barrier p := by
      have hCeq : C * (c / 2) = 1 := by
        dsimp [C]
        field_simp [hc.ne']
      rw [← hCeq]
      exact mul_le_mul_of_nonneg_left hb_ge hCpos.le
    have hterm_eq : term p = -(C * B.barrier p) := by
      dsimp [term]
      ring
    rw [hterm_eq]
    linarith
  have hVv : ∀ p ∈ V ∩ U0, v p = -1 := by
    intro p hp
    by_cases hpD : p ∈ D
    · have hle := hVterm_le p ⟨hp.1, hpD⟩
      simp [v, hpD, max_eq_left hle]
    · simp [v, hpD]
  -- Upper semicontinuity of the glued function.
  have hv_usc_D : UpperSemicontinuousOn v D := by
    intro p hp y hy
    have hvp : v p = max (-1) (term p) := by simp [v, hp]
    rw [hvp] at hy
    have h1 : (-1 : ℝ) < y := lt_of_le_of_lt (le_max_left _ _) hy
    have ht_lt : term p < y := lt_of_le_of_lt (le_max_right _ _) hy
    have ht_ev := (hterm_charts.1 p hp y ht_lt)
    filter_upwards [ht_ev, self_mem_nhdsWithin] with q hq1 hqD
    have hvq : v q = max (-1) (term q) := by simp [v, hqD]
    rw [hvq]
    exact max_lt h1 hq1
  have hv_usc_V : UpperSemicontinuousOn v (V ∩ U0) := by
    intro p hp y hy
    have hvp : v p = -1 := hVv p hp
    have h1 : (-1 : ℝ) < y := by rwa [hvp] at hy
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [hVv q hq]
    exact h1
  have hv_usc_O2 : UpperSemicontinuousOn v (U0 \ closure D) := by
    intro p hp y hy
    have hpnotD : p ∉ D := fun hD => hp.2 (subset_closure hD)
    have hvp : v p = -1 := by simp [v, hpnotD]
    have h1 : (-1 : ℝ) < y := by rwa [hvp] at hy
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hqnotD : q ∉ D := fun hD => hq.2 (subset_closure hD)
    simp [v, hqnotD, h1]
  have hv_usc_U0 : UpperSemicontinuousOn v U0 := by
    apply UpperSemicontinuousOn.of_local
    intro p hp
    by_cases hpD : p ∈ D
    · exact ⟨D, hDopen, hpD, fun q hq => hq.2, hv_usc_D⟩
    · by_cases hpcl : p ∈ closure D
      · have hpV : p ∈ V := by
          apply hfront_sub_V
          refine ⟨?_, ?_⟩
          · have hpclN : p ∈ closure B.nhd :=
              closure_mono (fun x hx => hx.1) hpcl
            have hpnotN : p ∉ B.nhd := by
              intro hpN
              exact hpD ⟨hpN, hp⟩
            rw [B.isOpen_nhd.frontier_eq]
            exact ⟨hpclN, hpnotN⟩
          · exact subset_closure hp.1
        exact ⟨V ∩ U0, hVopen.inter hU0open, ⟨hpV, hp⟩,
          fun q hq => hq.2, hv_usc_V⟩
      · exact ⟨U0 \ closure D, hU0open.sdiff isClosed_closure, ⟨hp, hpcl⟩,
          fun q hq => hq.1, hv_usc_O2⟩
  -- Local planar subharmonicity in each canonical chart.
  have hv_planar : ∀ p ∈ U0, ∀ R > 0,
      Metric.closedBall (extChartAt 𝓘(ℂ) p p) R ⊆ (extChartAt 𝓘(ℂ) p).target →
      perronChartDisk p R ⊆ U0 →
      SubharmonicOnPlanar (Metric.ball (extChartAt 𝓘(ℂ) p p) R)
        (fun w => v ((extChartAt 𝓘(ℂ) p).symm w)) := by
    intro p hpU R hR hclosed hsub
    let ep := extChartAt 𝓘(ℂ) p
    have hconst_plan : SubharmonicOnPlanar (Metric.ball (ep p) R)
        (fun _ : ℂ => (-1 : ℝ)) := by
      have hc : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => (-1 : ℝ))
          (Metric.ball (ep p) R) := InnerProductSpace.harmonicOnNhd_const (-1)
      simpa using HarmonicOnNhd.subharmonicOnPlanar Metric.isOpen_ball hc
    apply SubharmonicOnPlanar.of_local Metric.isOpen_ball
    intro z hz
    have hzT : z ∈ ep.target := hclosed (Metric.ball_subset_closedBall hz)
    have hqU : ep.symm z ∈ U0 := hsub (extChartAt_symm_mem_perronChartDisk hclosed hz)
    have hqΩ : ep.symm z ∈ Ω := hqU.1
    set q : X := ep.symm z with hqdef
    have hcont_symm : ContinuousAt ep.symm z :=
      (continuousOn_extChartAt_symm p).continuousAt
        ((isOpen_extChartAt_target (I := 𝓘(ℂ)) p).mem_nhds hzT)
    obtain ⟨ρ1, hρ1, hρ1sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz
    by_cases hqD : q ∈ D
    · obtain ⟨ρ2, hρ2, hρ2sub⟩ := Metric.mem_nhds_iff.mp
        (hcont_symm.preimage_mem_nhds (hDopen.mem_nhds hqD))
      have hqBΩ : q ∈ B.nhd ∩ Ω := ⟨hqD.1, hqΩ⟩
      obtain ⟨δb, hδb, _hballTb, hplan_b⟩ :=
        B.neg_harmonic.planar_subharmonic_at p hzT hqBΩ
      let δ : ℝ := min (min ρ1 ρ2) δb
      have hδ : 0 < δ := lt_min (lt_min hρ1 hρ2) hδb
      have hδ1 : δ ≤ ρ1 := (min_le_left _ _).trans (min_le_left _ _)
      have hδ2 : δ ≤ ρ2 := (min_le_left _ _).trans (min_le_right _ _)
      have hδb' : δ ≤ δb := min_le_right _ _
      have hconst_local : SubharmonicOnPlanar (Metric.ball z δ)
          (fun _ : ℂ => (-1 : ℝ)) :=
        hconst_plan.mono (fun w hw => hρ1sub (Metric.ball_subset_ball hδ1 hw)) Metric.isOpen_ball
      have hb_plan_local : SubharmonicOnPlanar (Metric.ball z δ)
          (fun w => -B.barrier (ep.symm w)) :=
        hplan_b.mono (Metric.ball_subset_ball hδb') Metric.isOpen_ball
      have ht_plan_local : SubharmonicOnPlanar (Metric.ball z δ)
          (fun w => term (ep.symm w)) := hb_plan_local.const_smul hCpos.le
      have hmax_plan := hconst_local.max ht_plan_local
      have hcongr : ∀ w ∈ Metric.ball z δ,
          max (-1) (term (ep.symm w)) = v (ep.symm w) := by
        intro w hw
        have hwD : ep.symm w ∈ D := hρ2sub (Metric.ball_subset_ball hδ2 hw)
        simp [v, hwD]
      refine ⟨δ, hδ, ?_, hmax_plan.congr hcongr⟩
      intro w hw
      exact hρ1sub (Metric.ball_subset_ball hδ1 hw)
    · by_cases hqcl : q ∈ closure D
      · have hqV : q ∈ V := by
          apply hfront_sub_V
          refine ⟨?_, ?_⟩
          · have hqclN : q ∈ closure B.nhd :=
              closure_mono (fun x hx => hx.1) hqcl
            have hqnotN : q ∉ B.nhd := by
              intro hqN
              exact hqD ⟨hqN, hqU⟩
            rw [B.isOpen_nhd.frontier_eq]
            exact ⟨hqclN, hqnotN⟩
          · exact subset_closure hqΩ
        obtain ⟨ρ2, hρ2, hρ2sub⟩ := Metric.mem_nhds_iff.mp
          (hcont_symm.preimage_mem_nhds (hVopen.mem_nhds hqV))
        let δ : ℝ := min ρ1 ρ2
        have hδ : 0 < δ := lt_min hρ1 hρ2
        have hδ1 : δ ≤ ρ1 := min_le_left _ _
        have hδ2 : δ ≤ ρ2 := min_le_right _ _
        have hconst_local : SubharmonicOnPlanar (Metric.ball z δ)
            (fun _ : ℂ => (-1 : ℝ)) :=
          hconst_plan.mono (fun w hw => hρ1sub (Metric.ball_subset_ball hδ1 hw)) Metric.isOpen_ball
        have hcongr : ∀ w ∈ Metric.ball z δ,
            (-1 : ℝ) = v (ep.symm w) := by
          intro w hw
          have hwV : ep.symm w ∈ V := hρ2sub (Metric.ball_subset_ball hδ2 hw)
          have hwU : ep.symm w ∈ U0 := by
            have hwB : w ∈ Metric.ball (ep p) R :=
              hρ1sub (Metric.ball_subset_ball hδ1 hw)
            exact hsub (extChartAt_symm_mem_perronChartDisk hclosed hwB)
          exact (hVv (ep.symm w) ⟨hwV, hwU⟩).symm
        refine ⟨δ, hδ, ?_, hconst_local.congr hcongr⟩
        intro w hw
        exact hρ1sub (Metric.ball_subset_ball hδ1 hw)
      · obtain ⟨ρ2, hρ2, hρ2sub⟩ := Metric.mem_nhds_iff.mp
          (hcont_symm.preimage_mem_nhds
            (isClosed_closure.isOpen_compl.mem_nhds hqcl))
        let δ : ℝ := min ρ1 ρ2
        have hδ : 0 < δ := lt_min hρ1 hρ2
        have hδ1 : δ ≤ ρ1 := min_le_left _ _
        have hδ2 : δ ≤ ρ2 := min_le_right _ _
        have hconst_local : SubharmonicOnPlanar (Metric.ball z δ)
            (fun _ : ℂ => (-1 : ℝ)) :=
          hconst_plan.mono (fun w hw => hρ1sub (Metric.ball_subset_ball hδ1 hw)) Metric.isOpen_ball
        have hcongr : ∀ w ∈ Metric.ball z δ,
            (-1 : ℝ) = v (ep.symm w) := by
          intro w hw
          have hwnotcl : ep.symm w ∉ closure D := hρ2sub (Metric.ball_subset_ball hδ2 hw)
          have hwnotD : ep.symm w ∉ D := fun hD => hwnotcl (subset_closure hD)
          simp [v, hwnotD]
        refine ⟨δ, hδ, ?_, hconst_local.congr hcongr⟩
        intro w hw
        exact hρ1sub (Metric.ball_subset_ball hδ1 hw)
  have hv_charts : SubharmonicOnCharts U0 v := ⟨hv_usc_U0, hv_planar⟩
  have hv_bounds : ∀ p ∈ U0, -1 ≤ v p ∧ v p ≤ 0 := by
    intro p hp
    constructor
    · by_cases hpD : p ∈ D
      · have hv : v p = max (-1) (term p) := by simp [v, hpD]
        rw [hv]
        exact le_max_left _ _
      · simp [v, hpD]
    · by_cases hpD : p ∈ D
      · have hv : v p = max (-1) (term p) := by simp [v, hpD]
        rw [hv]
        refine max_le (by norm_num) ?_
        have hb_nonneg : 0 ≤ B.barrier p :=
          B.nonneg_on p ⟨subset_closure hpD.1, subset_closure hpD.2.1⟩
        have hterm_nonpos : term p ≤ 0 := by
          dsimp [term]
          nlinarith [mul_nonneg hCpos.le hb_nonneg]
        exact hterm_nonpos
      · simp [v, hpD]
  have hclD1_sub_D2 : closure (perronChartDisk p₀ r₁) ⊆ perronChartDisk p₀ r₂ :=
    closure_chartDisk_subset_chartDisk hr₁ hr₁₂ hclosed₂
  have hv_eq_on_D2 : ∀ z ∈ perronChartDisk p₀ r₂, v z = -1 := by
    intro z hz
    have hznotB : z ∉ B.nhd := hB_disj z hz
    have hznotD : z ∉ D := fun h => hznotB h.1
    simp [v, hznotD]
  have hv_Fval : ∀ q ∈ F, v q = -1 := by
    intro q hq
    exact hv_eq_on_D2 q (hclD1_sub_D2 (frontier_subset_closure hq))
  have hv_limsup : ∀ ζ ∈ F, ∀ ε > 0, ∃ V0 : Set X, IsOpen V0 ∧ ζ ∈ V0 ∧
      ∀ z ∈ V0 ∩ U0, v z ≤ -1 + ε := by
    intro ζ hζ ε hε
    refine ⟨perronChartDisk p₀ r₂, isOpen_perronChartDisk p₀ r₂,
      hclD1_sub_D2 (frontier_subset_closure hζ), ?_⟩
    intro z hz
    rw [hv_eq_on_D2 z hz.1]
    linarith
  have hv_mem : v ∈ perronFamilyWithBound U0 (-1) F :=
    ⟨hv_charts, hv_bounds, hv_Fval, hv_limsup⟩
  -- Find a point inside the barrier neighbourhood where `v > -1`.
  have hqM0 : q ∈ closure B.nhd ∩ closure Ω :=
    ⟨subset_closure B.mem_nhd, frontier_subset_closure hq⟩
  have hbar_lt : ∀ᶠ y in 𝓝[closure B.nhd ∩ closure Ω] q, B.barrier y < 1 / C := by
    have hmem : B.barrier ⁻¹' Set.Iio (1 / C) ∈
        𝓝[closure B.nhd ∩ closure Ω] q :=
      (B.continuousOn.continuousWithinAt hqM0).preimage_mem_nhdsWithin
        (isOpen_Iio.mem_nhds (by
          rw [Set.mem_Iio, B.barrier_self]
          exact one_div_pos.mpr hCpos))
    exact hmem
  obtain ⟨S, hS, hSsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hbar_lt
  obtain ⟨W, hWS, hWopen, hqW⟩ := _root_.mem_nhds_iff.mp hS
  let M : Set X := W ∩ B.nhd
  have hMopen : IsOpen M := hWopen.inter B.isOpen_nhd
  have hqM : q ∈ M := ⟨hqW, B.mem_nhd⟩
  obtain ⟨p, hpM, hpΩ⟩ := mem_closure_iff.mp (frontier_subset_closure hq) M hMopen hqM
  have hp_nhd : p ∈ B.nhd := hpM.2
  have hbar_p : B.barrier p < 1 / C := by
    apply hSsub
    refine ⟨hWS hpM.1, ?_⟩
    exact ⟨subset_closure hp_nhd, subset_closure hpΩ⟩
  have hp_notD2 : p ∉ perronChartDisk p₀ r₂ := fun h => hB_disj p h hp_nhd
  have hp_notclD1 : p ∉ closure (perronChartDisk p₀ r₁) :=
    fun h => hp_notD2 (hclD1_sub_D2 h)
  have hpU0 : p ∈ U0 := ⟨hpΩ, hp_notclD1⟩
  have hpD : p ∈ D := ⟨hp_nhd, hpU0⟩
  have hpole_gt : -1 < v p := by
    have hv : v p = max (-1) (term p) := by simp [v, hpD]
    rw [hv]
    apply lt_of_lt_of_le ?_ (le_max_right _ _)
    have hCb_lt : C * B.barrier p < 1 := by
      have h := mul_lt_mul_of_pos_left hbar_p hCpos
      have hC : C * (1 / C) = 1 := by field_simp [hCpos.ne']
      rwa [hC] at h
    have hterm_eq : term p = -(C * B.barrier p) := by
      dsimp [term]; ring
    rw [hterm_eq]
    linarith
  exact ⟨v, hv_mem, p, hpU0, hpole_gt⟩

/-- If the bounded Perron family contains a member strictly above `-1` at a point of the
connected excision domain, then the Perron function is strictly above `-1` everywhere on
that domain. -/
theorem perronFunction_perronFamilyWithBound_gt_neg_one
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {Ω : Set X} {p₀ : X} {r₁ : ℝ}
    (hΩ : IsOpen Ω)
    (hUconn : IsConnected (Ω \ closure (perronChartDisk p₀ r₁)))
    (hbump : ∃ u ∈ perronFamilyWithBound (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
          (frontier (perronChartDisk p₀ r₁)),
        ∃ p ∈ Ω \ closure (perronChartDisk p₀ r₁), -1 < u p) :
    ∀ p ∈ Ω \ closure (perronChartDisk p₀ r₁),
      -1 < perronFunction (perronFamilyWithBound
        (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
        (frontier (perronChartDisk p₀ r₁))) p := by
  classical
  set U : Set X := Ω \ closure (perronChartDisk p₀ r₁) with hUdef
  set h : X → ℝ := perronFunction (perronFamilyWithBound U (-1)
    (frontier (perronChartDisk p₀ r₁))) with hdef
  have hUopen : IsOpen U := hΩ.sdiff isClosed_closure
  have hF : ∀ q ∈ frontier (perronChartDisk p₀ r₁), q ∉ U := by
    intro q hq hqU
    exact hqU.2 (frontier_subset_closure hq)
  have hℱ : PerronFamily U (perronFamilyWithBound U (-1)
      (frontier (perronChartDisk p₀ r₁))) :=
    perronFamilyWithBound_isPerronFamily hUopen (by norm_num) hF
  obtain ⟨hharm, hbounds, _hFval⟩ := perronFunction_perronFamilyWithBound hUopen
    (by norm_num : (-1 : ℝ) ≤ 0) hF
  have hneg_sub : SubharmonicOn U (fun p => -h p) :=
    hharm.neg.toSubharmonicOnCharts.toSubharmonicOn hUopen
  obtain ⟨u, hu, p0, hp0U, hup0⟩ := hbump
  have hp0_gt : -1 < h p0 := by
    have hle : u p0 ≤ h p0 := by
      have := hℱ.le_perronFunction hp0U hu
      simpa [h, U] using this
    linarith
  have hneg_le_one : ∀ p ∈ U, -h p ≤ 1 := by
    intro p hp
    have : -1 ≤ h p := (hbounds p hp).1
    linarith
  have hneg_gt_neg_one : ∀ p ∈ U, -1 < h p := by
    intro p hp
    by_contra hnot
    have hle : h p ≤ -1 := le_of_not_gt hnot
    have hneg_ge : 1 ≤ -h p := by linarith
    have hneg_eq : -h p = 1 := le_antisymm (hneg_le_one p hp) hneg_ge
    have hmax : IsMaxOn (fun q => -h q) U p := by
      rw [isMaxOn_iff]
      intro q hq
      rw [hneg_eq]
      exact hneg_le_one q hq
    have hconst := SubharmonicOn.eq_const_of_isMaxOn hUopen hUconn.isPreconnected
      hneg_sub hp hmax
    have hp0eq : -h p0 = 1 := by
      rw [hconst p0 hp0U, hneg_eq]
    linarith
  intro p hp
  exact hneg_gt_neg_one p hp

/-- Uniform lower bound `-α ≤ h` on an outer frontier circle with `α < 1`, derived from
transversal strict positivity `h > -1` on the excision domain. -/
theorem perronFunction_perronFamilyWithBound_exists_alpha
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {Ω : Set X} {p₀ : X} {r₁ r₂ r₀ : ℝ}
    (hΩ : IsOpen Ω) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₀ : r₂ < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hD₀ : perronChartDisk p₀ r₀ ⊆ Ω)
    (hclD₀ : closure (perronChartDisk p₀ r₀) ⊆ Ω)
    (hUconn : IsConnected (Ω \ closure (perronChartDisk p₀ r₁)))
    (hbump : ∃ u ∈ perronFamilyWithBound (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
          (frontier (perronChartDisk p₀ r₁)),
        ∃ p ∈ Ω \ closure (perronChartDisk p₀ r₁), -1 < u p) :
    ∃ α < 1, ∀ p ∈ frontier (perronChartDisk p₀ r₂),
      -α ≤ perronFunction (perronFamilyWithBound
        (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
        (frontier (perronChartDisk p₀ r₁))) p := by
  classical
  set U : Set X := Ω \ closure (perronChartDisk p₀ r₁) with hUdef
  set h : X → ℝ := perronFunction (perronFamilyWithBound U (-1)
    (frontier (perronChartDisk p₀ r₁))) with hdef
  have hUopen : IsOpen U := hΩ.sdiff isClosed_closure
  have hF : ∀ q ∈ frontier (perronChartDisk p₀ r₁), q ∉ U := by
    intro q hq hqU
    exact hqU.2 (frontier_subset_closure hq)
  obtain ⟨hharm, _hbounds, _hFval⟩ := perronFunction_perronFamilyWithBound hUopen
    (by norm_num : (-1 : ℝ) ≤ 0) hF
  have hgt : ∀ p ∈ U, -1 < h p := by
    simpa [h, U] using
      perronFunction_perronFamilyWithBound_gt_neg_one hΩ hUconn hbump
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  have hclosed₂ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₂ ⊆
      (extChartAt 𝓘(ℂ) p₀).target :=
    (Metric.closedBall_subset_closedBall hr₂₀.le).trans hclosed₀
  have hclD₁_sub_D₂ : closure (perronChartDisk p₀ r₁) ⊆ perronChartDisk p₀ r₂ :=
    closure_chartDisk_subset_chartDisk hr₁ hr₁₂ hclosed₂
  have hfront_sub_U : frontier (perronChartDisk p₀ r₂) ⊆ U := by
    intro p hp
    have hpcl : p ∈ closure (perronChartDisk p₀ r₂) := frontier_subset_closure hp
    have hpnotD₂ : p ∉ perronChartDisk p₀ r₂ := by
      have hp' := hp
      rw [(isOpen_perronChartDisk p₀ r₂).frontier_eq] at hp'
      exact hp'.2
    refine ⟨?_, ?_⟩
    · -- closure D₂ ⊆ closure D₀ ⊆ Ω
      have hD₂_sub_D₀ : perronChartDisk p₀ r₂ ⊆ perronChartDisk p₀ r₀ :=
        perronChartDisk_mono hr₂₀.le
      exact hclD₀ (closure_mono hD₂_sub_D₀ hpcl)
    · intro hmem
      exact hpnotD₂ (hclD₁_sub_D₂ hmem)
  by_cases hempty : frontier (perronChartDisk p₀ r₂) = ∅
  · refine ⟨0, by norm_num, ?_⟩
    intro p hp
    rw [hempty] at hp
    exact hp.elim
  · have hne : (frontier (perronChartDisk p₀ r₂)).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hempty
    have hcomp : IsCompact (frontier (perronChartDisk p₀ r₂)) := by
      have hclcomp : IsCompact (closure (perronChartDisk p₀ r₂)) :=
        isCompact_closure_perronChartDisk hr₂ hclosed₂
      exact hclcomp.of_isClosed_subset isClosed_frontier frontier_subset_closure
    have hcont : ContinuousOn h (frontier (perronChartDisk p₀ r₂)) :=
      hharm.continuousOn.mono hfront_sub_U
    obtain ⟨pmin, hpmin, hmin⟩ := hcomp.exists_isMinOn hne hcont
    have hpmin_gt : -1 < h pmin := hgt pmin (hfront_sub_U hpmin)
    refine ⟨-h pmin, by linarith, ?_⟩
    intro p hp
    have hle : h pmin ≤ h p := (isMinOn_iff.mp hmin) p hp
    linarith

/-- Packaging of the gluing construction for the bounded Perron function: once the three
quantitative gluing inequalities are supplied for `h = perronFunction (perronFamilyWithBound ...)`,
the Green-family lower pole bound follows. Harmonicity, the bounds `-1 ≤ h ≤ 0` and the
boundary value `h = -1` on `frontier D₁` are discharged automatically. -/
theorem greenFamilyLowerPoleBound_of_perronFunctionWithBound
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {Ω : Set X} (hΩ : IsOpen Ω) {p₀ : X} {r₁ r₂ r₀ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₀ : r₂ < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hD₀ : perronChartDisk p₀ r₀ ⊆ Ω)
    {K C : ℝ} (hK : 0 < K) (hC : Real.log r₀ ≤ C)
    (hinner : ∃ V : Set X, IsOpen V ∧ frontier (perronChartDisk p₀ r₁) ⊆ V ∧
      ∀ p ∈ V ∩ (perronChartDisk p₀ r₂ \ perronChartDisk p₀ r₁),
        K * perronFunction (perronFamilyWithBound
          (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
          (frontier (perronChartDisk p₀ r₁))) p
          ≤ poleHarm p₀ p - C)
    (houter : ∃ W : Set X, IsOpen W ∧ frontier (perronChartDisk p₀ r₂) ⊆ W ∧
      ∀ p ∈ W ∩ (perronChartDisk p₀ r₂ \ closure (perronChartDisk p₀ r₁)),
        poleHarm p₀ p - C ≤ K * perronFunction (perronFamilyWithBound
          (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
          (frontier (perronChartDisk p₀ r₁))) p)
    (hpole_upper : ∀ p ∈ perronChartDisk p₀ r₀ \ closure (perronChartDisk p₀ r₁),
      K * perronFunction (perronFamilyWithBound
        (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
        (frontier (perronChartDisk p₀ r₁))) p ≤ Real.log r₁ - Real.log r₀) :
    GreenFamilyLowerPoleBound Ω p₀ r₀ := by
  classical
  set U : Set X := Ω \ closure (perronChartDisk p₀ r₁) with hUdef
  set h : X → ℝ := perronFunction (perronFamilyWithBound U (-1)
    (frontier (perronChartDisk p₀ r₁))) with hdef
  have hUopen : IsOpen U := hΩ.sdiff isClosed_closure
  have hF : ∀ q ∈ frontier (perronChartDisk p₀ r₁), q ∉ U := by
    intro q hq hqU
    exact hqU.2 (frontier_subset_closure hq)
  obtain ⟨hharm, hbounds, _hFval⟩ := perronFunction_perronFamilyWithBound hUopen
    (by norm_num : (-1 : ℝ) ≤ 0) hF
  have hr₀ : 0 < r₀ := lt_trans hr₁ (lt_trans hr₁₂ hr₂₀)
  have hp₀ : p₀ ∈ Ω := hD₀ (center_mem_perronChartDisk hr₀)
  have hinner' : ∃ V : Set X, IsOpen V ∧ frontier (perronChartDisk p₀ r₁) ⊆ V ∧
      ∀ p ∈ V ∩ (perronChartDisk p₀ r₂ \ perronChartDisk p₀ r₁),
        K * h p ≤ poleHarm p₀ p - C := by
    simpa [h, U] using hinner
  have houter' : ∃ W : Set X, IsOpen W ∧ frontier (perronChartDisk p₀ r₂) ⊆ W ∧
      ∀ p ∈ W ∩ (perronChartDisk p₀ r₂ \ closure (perronChartDisk p₀ r₁)),
        poleHarm p₀ p - C ≤ K * h p := by
    simpa [h, U] using houter
  have hpole' : ∀ p ∈ perronChartDisk p₀ r₀ \ closure (perronChartDisk p₀ r₁),
      K * h p ≤ Real.log r₁ - Real.log r₀ := by
    simpa [h, U] using hpole_upper
  obtain ⟨u, hu, C_low, hpole, _haway⟩ :=
    greenFamilyLowerPoleBound_of_gluingData hΩ hp₀ hr₁ hr₁₂ hr₂₀ hclosed₀ hD₀
      (by simpa [h, U] using hharm)
      (fun p hp => by simpa [h, U] using (hbounds p hp).2)
      (fun p hp => by simpa [h, U] using (hbounds p hp).1)
      hK hC hinner' houter' hpole'
  exact ⟨u, hu, C_low, hpole⟩

/-- Pole-upper bound for the Perron function from a uniform negative gap on the compact
annulus `closure D₀ \ closure D₁`. -/
theorem perronFunction_perronFamilyWithBound_pole_upper
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {Ω : Set X} {p₀ : X} {r₁ r₀ K β : ℝ}
    (hK : 0 < K)
    (hβ_bound : ∀ p ∈ closure (perronChartDisk p₀ r₀) \ closure (perronChartDisk p₀ r₁),
      perronFunction (perronFamilyWithBound
        (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
        (frontier (perronChartDisk p₀ r₁))) p ≤ -β)
    (hpole_alg : Real.log r₀ - Real.log r₁ ≤ K * β) :
    ∀ p ∈ perronChartDisk p₀ r₀ \ closure (perronChartDisk p₀ r₁),
      K * perronFunction (perronFamilyWithBound
        (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
        (frontier (perronChartDisk p₀ r₁))) p ≤ Real.log r₁ - Real.log r₀ := by
  intro p hp
  have hpcl : p ∈ closure (perronChartDisk p₀ r₀) \ closure (perronChartDisk p₀ r₁) :=
    ⟨subset_closure hp.1, hp.2⟩
  have hle : perronFunction (perronFamilyWithBound
      (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
      (frontier (perronChartDisk p₀ r₁))) p ≤ -β := hβ_bound p hpcl
  have hmul : K * perronFunction (perronFamilyWithBound
      (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
      (frontier (perronChartDisk p₀ r₁))) p ≤ K * (-β) :=
    mul_le_mul_of_nonneg_left hle hK.le
  linarith

/-- Conditional gluing instantiation for the bounded Perron function on a general connected
open set `Ω` with an outer frontier barrier.  The numerical parameters `K C α β R` and the
three scalar inequalities `hinner_alg`, `houter_margin`, `hpole_alg` are the only
quantitative inputs; harmonicity, boundary values, the bump, connectedness and the uniform
`α`/`β` bounds are handled separately by the other theorems in this file. -/
theorem greenFamilyLowerPoleBound_of_perronFamilyWithBound_gluing
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    {Ω : Set X} (hΩ : IsOpen Ω) (hΩconn : IsConnected Ω)
    {p₀ : X} {r₁ r₂ r₀ R K C α β : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₀ : r₂ < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hclD₀ : closure (perronChartDisk p₀ r₀) ⊆ Ω)
    (hR : r₁ < R) (hRr₀ : R ≤ r₀)
    {q : X} (hq : q ∈ frontier Ω) (B : FrontierBarrier Ω q)
    (hB_disj : ∀ p ∈ perronChartDisk p₀ r₂, p ∉ B.nhd)
    (hα : α < 1)
    (hα_bound : ∀ p ∈ frontier (perronChartDisk p₀ r₂),
      -α ≤ perronFunction (perronFamilyWithBound
        (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
        (frontier (perronChartDisk p₀ r₁))) p)
    (hβ : 0 < β)
    (hβ_bound : ∀ p ∈ closure (perronChartDisk p₀ r₀) \ closure (perronChartDisk p₀ r₁),
      perronFunction (perronFamilyWithBound
        (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
        (frontier (perronChartDisk p₀ r₁))) p ≤ -β)
    (hK : 0 < K)
    (hC : Real.log r₀ ≤ C)
    (hinner_alg : ∀ s ∈ Set.Icc (0 : ℝ) (Real.log R - Real.log r₁),
        K * (-1 + (-β + 1) * (s / (Real.log R - Real.log r₁)))
          ≤ Real.log r₁ + s - C)
    (houter_margin : Real.log r₂ + K * α < C)
    (hpole_alg : Real.log r₀ - Real.log r₁ ≤ K * β) :
    GreenFamilyLowerPoleBound Ω p₀ r₀ := by
  classical
  set U : Set X := Ω \ closure (perronChartDisk p₀ r₁) with hUdef
  set h : X → ℝ := perronFunction (perronFamilyWithBound U (-1)
    (frontier (perronChartDisk p₀ r₁))) with hdef
  have hD₀ : perronChartDisk p₀ r₀ ⊆ Ω := subset_closure.trans hclD₀
  have hr₁₀ : r₁ < r₀ := lt_trans hr₁₂ hr₂₀
  have hr₀ : 0 < r₀ := lt_trans hr₁ hr₁₀
  have hUconn : IsConnected U :=
    isConnected_sdiff_closure_perronChartDisk hΩ hΩconn hr₁ hr₁₀ hclosed₀ hclD₀
  have hclosed₂ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₂ ⊆
      (extChartAt 𝓘(ℂ) p₀).target :=
    (Metric.closedBall_subset_closedBall hr₂₀.le).trans hclosed₀
  have hbump := exists_perronFamilyWithBound_barrier_bump hΩ hr₁ hr₁₂ hclosed₂ hq B hB_disj
  have hRpos : 0 < R := lt_trans hr₁ hR
  have hclosedR : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) R ⊆
      (extChartAt 𝓘(ℂ) p₀).target :=
    (Metric.closedBall_subset_closedBall hRr₀).trans hclosed₀
  have hM : ∀ p ∈ frontier (perronChartDisk p₀ R), h p ≤ -β := by
    intro p hp
    have hpnotDR : p ∉ perronChartDisk p₀ R := by
      have hp' := hp
      rw [(isOpen_perronChartDisk p₀ R).frontier_eq] at hp'
      exact hp'.2
    have hpclDR : p ∈ closure (perronChartDisk p₀ R) := frontier_subset_closure hp
    have hpclD₀ : p ∈ closure (perronChartDisk p₀ r₀) :=
      closure_mono (perronChartDisk_mono hRr₀) hpclDR
    have hpnotclD₁ : p ∉ closure (perronChartDisk p₀ r₁) := by
      intro hmem
      exact hpnotDR (closure_chartDisk_subset_chartDisk hr₁ hR hclosedR hmem)
    have hle : h p ≤ -β := by
      have := hβ_bound p ⟨hpclD₀, hpnotclD₁⟩
      simpa [h, U] using this
    exact hle
  have hinner := perronFunction_perronFamilyWithBound_inner_ineq_of_bound
    hΩ hr₁ hr₁₂ hr₂₀ hclosed₀ hD₀ hclD₀ hR hRr₀ hM hK hinner_alg
  have houter := perronFunction_perronFamilyWithBound_outer_ineq
    hΩ hr₁ hr₁₂ hr₂₀ hclosed₀ hD₀ hclD₀ hK hα
    (by simpa [h, U] using hα_bound) houter_margin
  have hpole := perronFunction_perronFamilyWithBound_pole_upper hK hβ_bound hpole_alg
  exact greenFamilyLowerPoleBound_of_perronFunctionWithBound hΩ hr₁ hr₁₂ hr₂₀
    hclosed₀ hD₀ hK hC hinner houter hpole

/-- **Existential gluing instantiation.**  On a connected open set `Ω` with an outer
frontier barrier whose chart-disk neighbourhood avoids `perronChartDisk p₀ r₂`, the
bounded Perron construction produces a `GreenFamilyLowerPoleBound Ω p₀ r₀`, provided
`closure (perronChartDisk p₀ r₀) ⊆ Ω`.  All numerical parameters are chosen internally:
the intermediate circle `R` is taken close to `r₁` so that its upper radial bound beats
`α`, and `K` is then taken large. -/
theorem greenFamilyLowerPoleBound_of_perronFamilyWithBound_of_barrier
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    {Ω : Set X} (hΩ : IsOpen Ω) (hΩconn : IsConnected Ω)
    {p₀ : X} {r₁ r₂ r₀ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₀ : r₂ < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hclD₀ : closure (perronChartDisk p₀ r₀) ⊆ Ω)
    {q : X} (hq : q ∈ frontier Ω) (B : FrontierBarrier Ω q)
    (hB_disj : ∀ p ∈ perronChartDisk p₀ r₂, p ∉ B.nhd) :
    GreenFamilyLowerPoleBound Ω p₀ r₀ := by
  classical
  set U : Set X := Ω \ closure (perronChartDisk p₀ r₁) with hUdef
  set h : X → ℝ := perronFunction (perronFamilyWithBound U (-1)
    (frontier (perronChartDisk p₀ r₁))) with hdef
  have hD₀ : perronChartDisk p₀ r₀ ⊆ Ω := subset_closure.trans hclD₀
  have hr₁₀ : r₁ < r₀ := lt_trans hr₁₂ hr₂₀
  have hr₀ : 0 < r₀ := lt_trans hr₁ hr₁₀
  have hUconn : IsConnected U :=
    isConnected_sdiff_closure_perronChartDisk hΩ hΩconn hr₁ hr₁₀ hclosed₀ hclD₀
  have hclosed₂ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₂ ⊆
      (extChartAt 𝓘(ℂ) p₀).target :=
    (Metric.closedBall_subset_closedBall hr₂₀.le).trans hclosed₀
  have hbump := exists_perronFamilyWithBound_barrier_bump hΩ hr₁ hr₁₂ hclosed₂ hq B hB_disj
  obtain ⟨α, hα, hα_bound⟩ :=
    perronFunction_perronFamilyWithBound_exists_alpha hΩ hr₁ hr₁₂ hr₂₀ hclosed₀
      hD₀ hclD₀ hUconn hbump
  obtain ⟨β, hβpos, hβ_bound⟩ :=
    perronFunction_perronFamilyWithBound_exists_beta hΩ hr₁ hr₁₂ hr₂₀ hclosed₀
      hD₀ hclD₀ hUconn
  -- Choose the intermediate radius `R` close to `r₁` so that the radial slope beats `α`.
  set L0 : ℝ := Real.log (r₀ / r₁) with hL0
  have hL0pos : 0 < L0 := by
    rw [hL0]
    exact Real.log_pos (by rw [one_lt_div hr₁]; exact hr₁₀)
  have hL0_eq : L0 = Real.log r₀ - Real.log r₁ := by
    rw [hL0]
    exact Real.log_div hr₀.ne' hr₁.ne'
  have h1α : 0 < 1 - α := by linarith
  have hcpos : 0 < (1 - α) * L0 := mul_pos h1α hL0pos
  let Bnd : ℝ := min r₂ (r₁ * Real.exp ((1 - α) * L0 / 2))
  have hBnd_gt : r₁ < Bnd := by
    have h1 : 1 < Real.exp ((1 - α) * L0 / 2) :=
      Real.one_lt_exp_iff.mpr (by linarith)
    have hr1exp : r₁ < r₁ * Real.exp ((1 - α) * L0 / 2) := by
      have := mul_lt_mul_of_pos_left h1 hr₁
      simpa using this
    exact lt_min hr₁₂ hr1exp
  let R : ℝ := (r₁ + Bnd) / 2
  have hR_gt : r₁ < R := by dsimp [R]; linarith
  have hR_lt_Bnd : R < Bnd := by dsimp [R]; linarith
  have hR_lt_r₂ : R < r₂ := lt_of_lt_of_le hR_lt_Bnd (min_le_left _ _)
  have hR_lt_r₀ : R < r₀ := lt_trans hR_lt_r₂ hr₂₀
  have hR_le_r₀ : R ≤ r₀ := le_of_lt hR_lt_r₀
  have hRpos : 0 < R := lt_trans hr₁ hR_gt
  have hR_lt_exp : R < r₁ * Real.exp ((1 - α) * L0 / 2) :=
    lt_of_lt_of_le hR_lt_Bnd (min_le_right _ _)
  let sR : ℝ := Real.log R - Real.log r₁
  have hsR_eq : sR = Real.log (R / r₁) := by
    dsimp [sR]
    exact (Real.log_div hRpos.ne' hr₁.ne').symm
  have hsR_pos : 0 < sR := by
    rw [hsR_eq]
    exact Real.log_pos (by rw [one_lt_div hr₁]; exact hR_gt)
  have hsR_lt_alpha : sR < (1 - α) * L0 := by
    rw [hsR_eq]
    have hdiv_lt : R / r₁ < Real.exp ((1 - α) * L0 / 2) := by
      rw [div_lt_iff₀ hr₁]
      linarith [hR_lt_exp]
    have hlt := Real.log_lt_log (div_pos hRpos hr₁) hdiv_lt
    rw [Real.log_exp] at hlt
    linarith
  have hsR_lt_L0 : sR < L0 := by
    have hloglt : Real.log R < Real.log r₀ := Real.log_lt_log hRpos hR_lt_r₀
    have hsR_def : sR = Real.log R - Real.log r₁ := rfl
    linarith [hsR_def, hL0_eq, hloglt]
  let ν : ℝ := 1 - sR / L0
  have hν_gt_α : α < ν := by
    dsimp [ν]
    have hdiv : sR / L0 < 1 - α := by
      rw [div_lt_iff₀ hL0pos]
      linarith [hsR_lt_alpha]
    linarith
  have hν_pos : 0 < ν := by
    dsimp [ν]
    have : sR / L0 < 1 := by
      rw [div_lt_one hL0pos]
      exact hsR_lt_L0
    linarith
  have h1ν : 1 - ν = sR / L0 := by
    dsimp [ν]
    ring
  -- Upper bound for `h` on the intermediate frontier `frontier D_R`.
  have hclosedR : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) R ⊆
      (extChartAt 𝓘(ℂ) p₀).target :=
    (Metric.closedBall_subset_closedBall hR_le_r₀).trans hclosed₀
  have hclDR_sub_D₀ : closure (perronChartDisk p₀ R) ⊆ perronChartDisk p₀ r₀ :=
    closure_chartDisk_subset_chartDisk hRpos hR_lt_r₀ hclosed₀
  have hrad := perronFunction_perronFamilyWithBound_le_radial
    hΩ hr₁ hr₁₀ hclosed₀ hD₀ hclD₀
  have hM : ∀ p ∈ frontier (perronChartDisk p₀ R), h p ≤ -ν := by
    intro p hp
    have hpnotDR : p ∉ perronChartDisk p₀ R := by
      have hp' := hp
      rw [(isOpen_perronChartDisk p₀ R).frontier_eq] at hp'
      exact hp'.2
    have hpclDR : p ∈ closure (perronChartDisk p₀ R) := frontier_subset_closure hp
    have hpD₀ : p ∈ perronChartDisk p₀ r₀ := hclDR_sub_D₀ hpclDR
    have hpnotclD₁ : p ∉ closure (perronChartDisk p₀ r₁) := by
      intro hmem
      exact hpnotDR (closure_chartDisk_subset_chartDisk hr₁ hR_gt hclosedR hmem)
    have hpA : p ∈ perronChartDisk p₀ r₀ \ closure (perronChartDisk p₀ r₁) :=
      ⟨hpD₀, hpnotclD₁⟩
    have hle := hrad p hpA
    have hnormR : ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ = R :=
      norm_extChartAt_sub_eq_of_mem_frontier_perronChartDisk hRpos hclosedR hp
    have hle' : h p ≤ -1 + (Real.log ‖extChartAt 𝓘(ℂ) p₀ p -
        extChartAt 𝓘(ℂ) p₀ p₀‖ - Real.log r₁) / Real.log (r₀ / r₁) := by
      simpa [h, U] using hle
    rw [hnormR, ← hL0] at hle'
    have hν_eq : -ν = -1 + (Real.log R - Real.log r₁) / L0 := by
      dsimp [ν, sR]
      ring
    linarith
  -- Choose `K` large enough for the inner, outer and pole inequalities.
  let A1 : ℝ := L0 + 1
  let A2 : ℝ := (Real.log r₂ - Real.log r₁ + 1) / (ν - α) + 1
  let A3 : ℝ := L0 / β + 1
  let A4 : ℝ := (L0 + 1) / ν + 1
  let K : ℝ := max (max A1 A2) (max A3 A4)
  have hA1le : A1 ≤ K := le_trans (le_max_left A1 A2) (le_max_left _ _)
  have hA2le : A2 ≤ K := le_trans (le_max_right A1 A2) (le_max_left _ _)
  have hA3le : A3 ≤ K := le_trans (le_max_left A3 A4) (le_max_right _ _)
  have hA4le : A4 ≤ K := le_trans (le_max_right A3 A4) (le_max_right _ _)
  have hKpos : 0 < K := by
    have : 0 < A1 := by dsimp [A1]; linarith
    exact lt_of_lt_of_le this hA1le
  have hK_gt_L0 : L0 < K := by
    dsimp [A1] at hA1le
    linarith
  have hν_sub_pos : 0 < ν - α := sub_pos.mpr hν_gt_α
  have hK_mul_ν_α : Real.log r₂ - Real.log r₁ + 1 < K * (ν - α) := by
    have hA2' : (Real.log r₂ - Real.log r₁ + 1) / (ν - α) < K := by
      dsimp [A2] at hA2le
      linarith
    have := (div_lt_iff₀ hν_sub_pos).mp hA2'
    linarith
  have hK_mul_ν : L0 + 1 < K * ν := by
    have hA4' : (L0 + 1) / ν < K := by
      dsimp [A4] at hA4le
      linarith
    have := (div_lt_iff₀ hν_pos).mp hA4'
    linarith
  have hK_mul_β : L0 < K * β := by
    have hA3' : L0 / β < K := by
      dsimp [A3] at hA3le
      linarith
    have := (div_lt_iff₀ hβpos).mp hA3'
    linarith
  let C : ℝ := max (Real.log r₀) (Real.log r₂ + K * α) + 1 / 2
  have hC_ge_log0 : Real.log r₀ ≤ C := by
    dsimp [C]
    have : Real.log r₀ ≤ max (Real.log r₀) (Real.log r₂ + K * α) := le_max_left _ _
    linarith
  have houter_margin : Real.log r₂ + K * α < C := by
    dsimp [C]
    have : Real.log r₂ + K * α ≤ max (Real.log r₀) (Real.log r₂ + K * α) :=
      le_max_right _ _
    linarith
  have hC_le_inner : C ≤ Real.log r₁ + K * ν := by
    have h1 : Real.log r₀ + 1 / 2 ≤ Real.log r₁ + K * ν := by
      have hlog0 : Real.log r₀ = Real.log r₁ + L0 := by linarith [hL0_eq]
      linarith
    have h2 : Real.log r₂ + K * α + 1 / 2 ≤ Real.log r₁ + K * ν := by
      have hlog2 : Real.log r₂ - Real.log r₁ ≤ K * (ν - α) := by
        linarith [hK_mul_ν_α]
      linarith
    dsimp [C]
    by_cases hcase : Real.log r₀ ≤ Real.log r₂ + K * α
    · rw [max_eq_right hcase]
      linarith
    · have hle : Real.log r₂ + K * α ≤ Real.log r₀ := le_of_not_ge hcase
      rw [max_eq_left hle]
      linarith
  have hinner_alg : ∀ s ∈ Set.Icc (0 : ℝ) (Real.log R - Real.log r₁),
      K * (-1 + (-ν + 1) * (s / (Real.log R - Real.log r₁)))
        ≤ Real.log r₁ + s - C := by
    intro s hs
    have hS_eq : Real.log R - Real.log r₁ = sR := rfl
    have hleft : -1 + (-ν + 1) * (s / (Real.log R - Real.log r₁)) = -1 + s / L0 := by
      have hone : -ν + 1 = sR / L0 := by
        linarith [h1ν]
      rw [hS_eq, hone]
      field_simp [hsR_pos.ne', hL0pos.ne']
    have hstep : -1 + s / L0 ≤ -ν := by
      have hs_le : s ≤ sR := by
        have := hs.2
        rwa [hS_eq] at this
      have hdiv_le : s / L0 ≤ sR / L0 := div_le_div_of_nonneg_right hs_le hL0pos.le
      have hnu : -1 + sR / L0 = -ν := by
        dsimp [ν]
        ring
      linarith
    have hmul : K * (-1 + (-ν + 1) * (s / (Real.log R - Real.log r₁))) ≤ K * (-ν) := by
      rw [hleft]
      exact mul_le_mul_of_nonneg_left hstep hKpos.le
    have hs_nonneg : 0 ≤ s := hs.1
    have hgoal : K * (-ν) ≤ Real.log r₁ + s - C := by
      linarith [hC_le_inner, hs_nonneg]
    linarith
  have hpole_alg : Real.log r₀ - Real.log r₁ ≤ K * β := by
    linarith [hL0_eq, hK_mul_β]
  have hM' : ∀ p ∈ frontier (perronChartDisk p₀ R),
      perronFunction (perronFamilyWithBound
        (Ω \ closure (perronChartDisk p₀ r₁)) (-1)
        (frontier (perronChartDisk p₀ r₁))) p ≤ -ν := by
    simpa [h, U] using hM
  have hinner := perronFunction_perronFamilyWithBound_inner_ineq_of_bound
    hΩ hr₁ hr₁₂ hr₂₀ hclosed₀ hD₀ hclD₀ hR_gt hR_le_r₀ hM' hKpos hinner_alg
  have houter := perronFunction_perronFamilyWithBound_outer_ineq
    hΩ hr₁ hr₁₂ hr₂₀ hclosed₀ hD₀ hclD₀ hKpos hα hα_bound houter_margin
  have hpole := perronFunction_perronFamilyWithBound_pole_upper hKpos hβ_bound hpole_alg
  exact greenFamilyLowerPoleBound_of_perronFunctionWithBound hΩ hr₁ hr₁₂ hr₂₀
    hclosed₀ hD₀ hKpos hC_ge_log0 hinner houter hpole

/-- Direct `GreenFamilyLowerPoleBound` corollary of the gluing lemma. -/
theorem greenFamilyLowerPoleBound_of_gluingData'
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {Ω : Set X} (hΩ : IsOpen Ω) {p₀ : X} (hp₀ : p₀ ∈ Ω)
    {r₁ r₂ r₀ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₀ : r₂ < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hD₀ : perronChartDisk p₀ r₀ ⊆ Ω)
    {h : X → ℝ}
    (hh_harm : HarmonicOnCharts (Ω \ closure (perronChartDisk p₀ r₁)) h)
    (hh_nonpos : ∀ p ∈ Ω \ closure (perronChartDisk p₀ r₁), h p ≤ 0)
    (hh_ge : ∀ p ∈ Ω \ closure (perronChartDisk p₀ r₁), -1 ≤ h p)
    {K C : ℝ} (hK : 0 < K)
    (hC : Real.log r₀ ≤ C)
    (hinner : ∃ V : Set X, IsOpen V ∧ frontier (perronChartDisk p₀ r₁) ⊆ V ∧
      ∀ p ∈ V ∩ (perronChartDisk p₀ r₂ \ perronChartDisk p₀ r₁),
        K * h p ≤ poleHarm p₀ p - C)
    (houter : ∃ W : Set X, IsOpen W ∧ frontier (perronChartDisk p₀ r₂) ⊆ W ∧
      ∀ p ∈ W ∩ (perronChartDisk p₀ r₂ \ closure (perronChartDisk p₀ r₁)),
        poleHarm p₀ p - C ≤ K * h p)
    (hpole_upper : ∀ p ∈ perronChartDisk p₀ r₀ \ closure (perronChartDisk p₀ r₁),
      K * h p ≤ Real.log r₁ - Real.log r₀) :
    GreenFamilyLowerPoleBound Ω p₀ r₀ := by
  obtain ⟨u, hu, C_low, hpole, _haway⟩ :=
    greenFamilyLowerPoleBound_of_gluingData hΩ hp₀ hr₁ hr₁₂ hr₂₀ hclosed₀ hD₀
      hh_harm hh_nonpos hh_ge hK hC hinner houter hpole_upper
  exact ⟨u, hu, C_low, hpole⟩

end RiemannSurface

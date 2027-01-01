/-
# Frontier barriers on complex surfaces for the non-compact exhaustion
-/
module

public import Reserve.RiemannSurface.GreenFunction
public import Reserve.RiemannSurface.LocalToGlobal
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

set_option autoImplicit false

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

/-! ## Locality and chart-compatibility helpers -/

/-- Planar subharmonicity is local: it suffices to have a subharmonic neighborhood at
every point. -/
lemma SubharmonicOnPlanar.of_local {U : Set ℂ} (_hU : IsOpen U) {u : ℂ → ℝ}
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

/-- A `FrontierBarrier` from a rotated slit-plane (corner) geometry in the canonical
chart at `q`.  In the rotated coordinate `z = α * (e_q p - e_q q)` with `‖α‖ = 1`, the
part of the closure of the chart disk lying in `closure Ω` stays in the slit plane (or at
the origin), and the principal quarter-root of `z` provides the barrier there. -/
noncomputable def frontierBarrier_of_slitRot
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {Ω : Set X} (hΩ : IsOpen Ω) {q : X} {δ : ℝ} {α : ℂ}
    (hα : ‖α‖ = 1)
    (hδ : 0 < δ)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ ⊆
      (extChartAt 𝓘(ℂ) q).target)
    (hqnot : q ∉ Ω)
    (hslit : ∀ p ∈ closure (perronChartDisk q δ) ∩ closure Ω,
      (α * (extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q) ∈ Complex.slitPlane) ∨
        extChartAt 𝓘(ℂ) q p = extChartAt 𝓘(ℂ) q q) :
    FrontierBarrier Ω q := by
  classical
  set e := extChartAt 𝓘(ℂ) q with he
  set c := e q with hc
  let nhd : Set X := perronChartDisk q δ
  let zfun : X → ℂ := fun p => α * (e p - c)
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
      have h1 : ContinuousOn (fun p => e p - c) (closure nhd ∩ closure Ω) :=
        ((continuousOn_extChartAt q).mono (fun p hp => hcl_src p hp.1)).sub
          continuousOn_const
      exact continuousOn_const.mul h1
    intro p hp
    have hzp : zfun p ∈ Complex.slitPlane ∨ zfun p = 0 := by
      rcases hslit p hp with hz | hpc
      · exact Or.inl hz
      · right
        dsimp [zfun]
        rw [hpc, sub_self, mul_zero]
    exact (continuousAt_slitQuarterBarrier hzp).comp_continuousWithinAt (hz_cont p hp)
  have hβ_self : β q = 0 := by
    dsimp [β, zfun]
    rw [sub_self, mul_zero, slitQuarterBarrier_zero]
  have hβ_nonneg : ∀ p ∈ closure nhd ∩ closure Ω, 0 ≤ β p := by
    intro p hp
    rcases hslit p hp with hz | hpc
    · exact slitQuarterBarrier_nonneg hz
    · have hzero : zfun p = 0 := by
        dsimp [zfun]; rw [hpc, sub_self, mul_zero]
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
      have hnorm : ‖zfun p‖ = δ := by
        dsimp [zfun]
        rw [norm_mul, hα, one_mul]
        exact hsphere
      dsimp [β]
      rw [hnorm] at hlow
      exact hlow
  have hneg_harm : HarmonicOnCharts (nhd ∩ Ω) (fun p => -β p) := by
    intro p hp
    have hUopen : IsOpen (nhd ∩ Ω) := hnhdopen.inter hΩ
    obtain ⟨R, hR, hclosedR, hsubR⟩ :=
      exists_perronRadius_disk_subset p (nhd ∩ Ω) hUopen hp
    set ep := extChartAt 𝓘(ℂ) p with hep
    let φ : ℂ → ℂ := fun w => α * (e (ep.symm w) - c)
    let g : ℂ → ℝ := fun v => -slitQuarterBarrier v
    have hφdiff : DifferentiableOn ℂ φ (Metric.ball (ep p) R) := by
      intro w hw
      have hwT : w ∈ ep.target := hclosedR (Metric.ball_subset_closedBall hw)
      have hmem : ep.symm w ∈ nhd ∩ Ω :=
        hsubR (extChartAt_symm_mem_perronChartDisk hclosedR hw)
      have hsrcq : ep.symm w ∈ e.source := hnhd_sub_source hmem.1
      have htrans := differentiableAt_extChartAt_comp_symm q p hwT hsrcq
      exact ((htrans.sub_const c).const_mul α).differentiableWithinAt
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

/-- A slit-plane barrier witness in the canonical chart at `q`, after rotating the
coordinate by a unit complex number `α`. -/
def SlitBarrierWitnessRot {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (Ω : Set X) (q : X) (δ : ℝ) (α : ℂ) : Prop :=
  ‖α‖ = 1 ∧ 0 < δ ∧
    Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ ⊆ (extChartAt 𝓘(ℂ) q).target ∧
    q ∉ Ω ∧
    ∀ p ∈ closure (perronChartDisk q δ) ∩ closure Ω,
      (α * (extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q) ∈ Complex.slitPlane) ∨
        extChartAt 𝓘(ℂ) q p = extChartAt 𝓘(ℂ) q q

/-- A rotated slit-plane barrier witness with some unit rotation. -/
def RotatedSlitBarrierWitness {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (Ω : Set X) (q : X) (δ : ℝ) : Prop :=
  ∃ α : ℂ, SlitBarrierWitnessRot Ω q δ α

/-- A local exterior-disk or slit-plane barrier witness at `q` with prescribed radius. -/
def LocalBarrierWitnessAt {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (Ω : Set X) (q : X) (δ : ℝ) : Prop :=
  ExteriorDiskBarrierWitness Ω q δ ∨ SlitBarrierWitness Ω q δ ∨
    RotatedSlitBarrierWitness Ω q δ

/-- A local exterior-disk or slit-plane barrier witness at `q`, with some radius. -/
def LocalBarrierWitness {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (Ω : Set X) (q : X) : Prop :=
  ∃ δ : ℝ, LocalBarrierWitnessAt Ω q δ

lemma LocalBarrierWitnessAt.pos {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Ω : Set X} {q : X} {δ : ℝ} (h : LocalBarrierWitnessAt Ω q δ) : 0 < δ := by
  rcases h with h | h | h
  · rcases h with ⟨_a, _ρ, _hρ, _hnorm, hδ, _hδlt, _hclosed, _hgeom⟩
    exact hδ
  · exact h.1
  · rcases h with ⟨_α, _hα, hδ, _hclosed, _hqnot, _hslit⟩
    exact hδ

/-- Shrinking the chart-disk radius of a local barrier witness preserves the witness. -/
lemma LocalBarrierWitnessAt.mono {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Ω : Set X} {q : X} {δ δ' : ℝ} (h : LocalBarrierWitnessAt Ω q δ)
    (hδ' : 0 < δ') (hle : δ' ≤ δ) : LocalBarrierWitnessAt Ω q δ' := by
  rcases h with hex | hsl | hrot
  · rcases hex with ⟨a, ρ, hρ, hnorm, _hδ, hδlt, hclosed, hgeom⟩
    refine Or.inl ⟨a, ρ, hρ, hnorm, hδ', lt_of_le_of_lt hle hδlt,
      (Metric.closedBall_subset_closedBall hle).trans hclosed, ?_⟩
    intro p hp
    apply hgeom p
    have hclsub : closure (perronChartDisk q δ') ⊆ closure (perronChartDisk q δ) :=
      closure_mono (perronChartDisk_mono hle)
    exact ⟨hclsub hp.1, hp.2⟩
  · rcases hsl with ⟨_hδ, hclosed, hqnot, hslit⟩
    refine Or.inr (Or.inl ⟨hδ', (Metric.closedBall_subset_closedBall hle).trans hclosed,
      hqnot, ?_⟩)
    intro p hp
    exact hslit p ⟨closure_mono (perronChartDisk_mono hle) hp.1, hp.2⟩
  · rcases hrot with ⟨α, hα, _hδ, hclosed, hqnot, hslit⟩
    refine Or.inr (Or.inr ⟨α, hα, hδ',
      (Metric.closedBall_subset_closedBall hle).trans hclosed, hqnot, ?_⟩)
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
  rcases h with hex | hsl | hrot
  · rcases hex with ⟨a, ρ, hρ, hnorm, hδ, hδlt, hclosed, hgeom⟩
    exact ⟨frontierBarrier_of_exteriorDisk hΩ hρ hnorm hδ hδlt hclosed hgeom,
      frontierBarrier_of_exteriorDisk_nhd hΩ hρ hnorm hδ hδlt hclosed hgeom⟩
  · rcases hsl with ⟨hδ, hclosed, hqnot, hslit⟩
    exact ⟨frontierBarrier_of_slit hΩ hδ hclosed hqnot hslit,
      frontierBarrier_of_slit_nhd hΩ hδ hclosed hqnot hslit⟩
  · rcases hrot with ⟨α, hα, hδ, hclosed, hqnot, hslit⟩
    exact ⟨frontierBarrier_of_slitRot hΩ hα hδ hclosed hqnot hslit, rfl⟩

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
    (hgeo : ∀ q ∈ frontier U, q ∉ holeFilledDomain U p₀ →
      LocalBarrierWitness (holeFilledDomain U p₀) q) :
    ∀ q ∈ frontier (holeFilledDomain U p₀),
      Nonempty (FrontierBarrier (holeFilledDomain U p₀) q) := by
  classical
  have hUopen : IsOpen U := hUfin.isOpen
  have hΩopen : IsOpen (holeFilledDomain U p₀) := isOpen_holeFilledDomain hfin
  intro q hq
  have hqU : q ∈ frontier U :=
    frontier_holeFilledDomain_subset_frontier hUopen hfin hq
  have hqnot : q ∉ holeFilledDomain U p₀ := by
    have hq' := hq
    rw [hΩopen.frontier_eq] at hq'
    exact hq'.2
  exact ⟨frontierBarrier_of_localBarrierWitness hΩopen (hgeo q hqU hqnot)⟩

/-- Variant of `frontier_holeFilledDomain_exists_frontierBarrier` producing a barrier whose
chart-disk neighbourhood avoids a prescribed closed set disjoint from the frontier of the
hole-filled domain (for example the closure of the pole chart disk). -/
theorem frontier_holeFilledDomain_exists_frontierBarrier_disjoint
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [LocallyConnectedSpace X]
    {U : Set X} {p₀ : X}
    (hUfin : IsFiniteUnionChartDisks U)
    (hfin : (unboundedComplementaryComponents U).Finite)
    (hgeo : ∀ q ∈ frontier U, q ∉ holeFilledDomain U p₀ →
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
  have hqnot : q ∉ holeFilledDomain U p₀ := by
    have hq' := hq
    rw [hΩopen.frontier_eq] at hq'
    exact hq'.2
  exact exists_frontierBarrier_disjoint_of_localBarrierWitness hΩopen
    (hgeo q hqU hqnot) hS (hdisj q hq)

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

end RiemannSurface

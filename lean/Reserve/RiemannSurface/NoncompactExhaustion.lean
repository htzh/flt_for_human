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
  continuousOn : ContinuousOn barrier (closure nhd)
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

/-- Local chart-wise harmonicity implies the strong chart-compatible subharmonicity
predicate. -/
lemma HarmonicOnCharts.toSubharmonicOnCharts {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {U : Set X} {u : X → ℝ} (h : HarmonicOnCharts U u) :
    SubharmonicOnCharts U u := by
  have hcont : ContinuousOn u U := by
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
  constructor
  · exact hcont.upperSemicontinuousOn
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

/-! ## Barrier decay for the Green function -/

/-- On a compact barrier frontier, continuity upgrades a pointwise lower bound for the
barrier to a uniform lower bound on an open neighbourhood. -/
lemma exists_open_barrier_lower_bound {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] {Ω : Set X} {q : X} (B : FrontierBarrier Ω q)
    {c : ℝ} (hc : 0 < c)
    (hc_bound : ∀ p ∈ frontier B.nhd ∩ closure Ω, c ≤ B.barrier p) :
    ∃ V : Set X, IsOpen V ∧ frontier B.nhd ∩ closure Ω ⊆ V ∧
      ∀ p ∈ V ∩ closure B.nhd, c / 2 ≤ B.barrier p := by
  classical
  let K : Set X := frontier B.nhd ∩ closure Ω
  have hKcompact : IsCompact K := by
    have hfront_compact : IsCompact (frontier B.nhd) :=
      B.isCompact_closure_nhd.of_isClosed_subset isClosed_frontier frontier_subset_closure
    exact hfront_compact.of_isClosed_subset (isClosed_frontier.inter isClosed_closure)
      (fun x hx => hx.1)
  have hUexists : ∀ x : K, ∃ U : Set X, IsOpen U ∧ (x : X) ∈ U ∧
      ∀ y ∈ U ∩ closure B.nhd, c / 2 < B.barrier y := by
    intro x
    have hxK : (x : X) ∈ K := x.2
    have hxcl : (x : X) ∈ closure B.nhd :=
      frontier_subset_closure hxK.1
    have hb : c ≤ B.barrier (x : X) := hc_bound x hxK
    have hmem : B.barrier ⁻¹' Set.Ioi (c / 2) ∈ 𝓝[closure B.nhd] (x : X) :=
      (B.continuousOn.continuousWithinAt hxcl).preimage_mem_nhdsWithin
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
  have hUbar : ∀ x : K, ∀ y ∈ U x ∩ closure B.nhd, c / 2 < B.barrier y :=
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
    rcases Set.mem_iUnion₂.mp hy.1 with ⟨x, hxt, hyU⟩
    exact le_of_lt (hUbar x y ⟨hyU, hy.2⟩)

/-- **Non-circular boundary decay from a local barrier.**  If `u₀ ∈ GreenFamily Ω p₀ r₀`
is bounded below on `nhd ∩ Ω`, gluing `u₀` with `-C * barrier` gives a Green-family
member `v` with `v ≥ -C * barrier` there.  Since `greenFunction = - sSup GreenFamily`,
this forces `G ≤ C * barrier` and hence `G → 0` at the barrier point.  No a priori
boundary regularity of `G` is required. -/
theorem tendsto_greenFunction_zero_of_frontier_barrier_of_lowerBound
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {Ω : Set X} (hΩ : IsOpen Ω) {p₀ : X} {r₀ : ℝ}
    {q : X} (_hq : q ∈ frontier Ω) (B : FrontierBarrier Ω q)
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
    have hb_ge : c / 2 ≤ B.barrier p := hVbar p ⟨hp.1, hpclN⟩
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
  have hb_nhd : Tendsto B.barrier (𝓝 q) (𝓝 0) := by
    have hwithin : Tendsto B.barrier (𝓝[closure B.nhd] q) (𝓝 (B.barrier q)) :=
      (B.continuousOn.continuousWithinAt (subset_closure B.mem_nhd)).tendsto
    have hmem : closure B.nhd ∈ 𝓝 q :=
      Filter.mem_of_superset (B.isOpen_nhd.mem_nhds B.mem_nhd) subset_closure
    rw [nhdsWithin_eq_nhds.2 hmem] at hwithin
    simpa [B.barrier_self] using hwithin
  have hb_tend : Tendsto B.barrier (𝓝[Ω] q) (𝓝 0) :=
    hb_nhd.mono_left nhdsWithin_le_nhds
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
    continuousOn := hbar_cont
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
`q`.  In the shifted coordinate `z = e_q p - e_q q`, the closure of the chart disk lies
in the slit plane (or at the origin), and the principal quarter-root provides the
barrier. -/
noncomputable def frontierBarrier_of_slit
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {Ω : Set X} (hΩ : IsOpen Ω) {q : X} {δ : ℝ}
    (hδ : 0 < δ)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ ⊆
      (extChartAt 𝓘(ℂ) q).target)
    (hqnot : q ∉ Ω)
    (hslit : ∀ p ∈ closure (perronChartDisk q δ),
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
  have hβ_cont : ContinuousOn β (closure nhd) := by
    have hz_cont : ContinuousOn zfun (closure nhd) := by
      exact ((continuousOn_extChartAt q).mono (hcl_src)) |>.sub continuousOn_const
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
    rcases hslit p hp.1 with hz | hpc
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
        rcases hslit p (frontier_subset_closure hp.1) with hz | hpc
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
      rcases hslit (ep.symm w) hclmem with hz | hpc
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
    ∀ p ∈ closure (perronChartDisk q δ),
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
    exact hslit p (closure_mono (perronChartDisk_mono hle) hp)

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
    (hslit : ∀ p ∈ closure (perronChartDisk q δ),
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
take the prescribed boundary value `m` on a set `F` disjoint from `U`. -/
def perronFamilyWithBound {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (U : Set X) (m : ℝ) (F : Set X) : Set (X → ℝ) :=
  {u | SubharmonicOnCharts U u ∧
    (∀ p ∈ U, m ≤ u p ∧ u p ≤ 0) ∧
    (∀ q ∈ F, u q = m)}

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
    refine ⟨SubharmonicOnCharts.const U m, ?_, ?_⟩
    · intro p _hp
      exact ⟨le_rfl, hm⟩
    · intro q _hq
      rfl
  subharmonic := fun u hu => hu.1.toSubharmonicOn hU
  chart_subharmonic := fun u hu => hu.1
  bddAbove_local := by
    intro p hp
    refine ⟨U, hU.mem_nhds hp, 0, ?_⟩
    intro u hu q hq
    exact (hu.2.1 q hq).2
  max_mem := by
    intro u hu v hv
    refine ⟨SubharmonicOnCharts.max hu.1 hv.1, ?_, ?_⟩
    · intro p hp
      exact ⟨le_max_of_le_left (hu.2.1 p hp).1,
        max_le (hu.2.1 p hp).2 (hv.2.1 p hp).2⟩
    · intro q hq
      change max (u q) (v q) = m
      rw [hu.2.2 q hq, hv.2.2 q hq]
      exact max_self m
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
    refine ⟨hcharts, ?_, ?_⟩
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
      exact hu.2.2 q hq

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
    refine ⟨SubharmonicOnCharts.const U m, ?_, ?_⟩
    · intro p _hp
      exact ⟨le_rfl, hm⟩
    · intro q _hq
      rfl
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
        exact Set.mem_singleton_iff.mpr (hu.2.2 q hq)
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        subst y
        obtain ⟨u, hu⟩ := hℱ.nonempty
        exact ⟨u, hu, hu.2.2 q hq⟩
    rw [himg]
    simp
  exact ⟨hharm, fun p hp => ⟨hlow p hp, hbdd p hp⟩, hFval⟩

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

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

end RiemannSurface

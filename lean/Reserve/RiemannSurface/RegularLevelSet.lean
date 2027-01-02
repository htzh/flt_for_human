/-
# Regular level sets of the Green function

This module begins Step 3 of the exhaustion-splitting plan.  It isolates the
analytic regular-value infrastructure for the Green function on a stage of the
chart-disk exhaustion: local holomorphic primitives, isolated critical points,
finiteness of critical values in a compact band, and existence of regular level
values below a prescribed positive lower bound.  The remaining topological
separation step is not assumed here.
-/
module

public import Reserve.RiemannSurface.NoncompactExhaustion
public import Reserve.RiemannSurface.HoleFilledCore
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section

set_option autoImplicit false

open scoped Topology Manifold ContDiff InnerProductSpace
open Filter Complex Metric Real Set

noncomputable section

namespace RiemannSurface

/-- A real function is locally harmonic on `U` if around every point of `U` it has a
harmonic representative on a canonical chart ball contained in `U`. -/
def IsLocallyHarmonicOn {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (U : Set X) (u : X → ℝ) : Prop :=
  ∀ p ∈ U, ∃ R > 0,
    Metric.closedBall (extChartAt 𝓘(ℂ) p p) R ⊆ (extChartAt 𝓘(ℂ) p).target ∧
    perronChartDisk p R ⊆ U ∧
    InnerProductSpace.HarmonicOnNhd
      (fun w => u ((extChartAt 𝓘(ℂ) p).symm w))
      (Metric.ball (extChartAt 𝓘(ℂ) p p) R)

lemma greenFunction_isLocallyHarmonicOn
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hne : (GreenFamily Ω p₀ r₀).Nonempty) :
    IsLocallyHarmonicOn (Ω \ {p₀}) (fun p => greenFunction Ω p₀ r₀ p) := by
  intro p hp
  obtain ⟨R, hR, hclosed, hsub, hharm⟩ :=
    greenFunction_harmonicOn hΩ hr₀ hclosed₀ hne hp
  exact ⟨R, hR, hclosed, hsub, hharm⟩

/-- Extract a holomorphic local primitive on a canonical chart ball from local
harmonicity. -/
lemma IsLocallyHarmonicOn.exists_local_primitive
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {u : X → ℝ} (hu : IsLocallyHarmonicOn U u)
    {p : X} (hp : p ∈ U) :
    ∃ R > 0, ∃ F : ℂ → ℂ,
      Metric.closedBall (extChartAt 𝓘(ℂ) p p) R ⊆ (extChartAt 𝓘(ℂ) p).target ∧
      perronChartDisk p R ⊆ U ∧
      AnalyticOnNhd ℂ F (Metric.ball (extChartAt 𝓘(ℂ) p p) R) ∧
      (∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p p) R,
        (F w).re = u ((extChartAt 𝓘(ℂ) p).symm w)) := by
  obtain ⟨R, hR, hclosed, hsub, hharm⟩ := hu p hp
  obtain ⟨F, hFanal, hFre⟩ :=
    InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hharm
  exact ⟨R, hR, F, hclosed, hsub, hFanal, fun w hw => hFre hw⟩

/-- A point is a regular point of a locally harmonic function if in some canonical
chart disk containing it, a holomorphic primitive has nonzero derivative at the
coordinate of that point. -/
def IsRegularPointOfGreen {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (G : X → ℝ) (p : X) : Prop :=
  ∃ (q : X) (R : ℝ) (F : ℂ → ℂ),
    0 < R ∧
    Metric.closedBall (extChartAt 𝓘(ℂ) q q) R ⊆ (extChartAt 𝓘(ℂ) q).target ∧
    p ∈ perronChartDisk q R ∧
    AnalyticOnNhd ℂ F (Metric.ball (extChartAt 𝓘(ℂ) q q) R) ∧
    (∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) q q) R,
      (F w).re = G ((extChartAt 𝓘(ℂ) q).symm w)) ∧
    deriv F (extChartAt 𝓘(ℂ) q p) ≠ 0

/-- Identity theorem for locally harmonic functions: a locally harmonic function that is
eventually constant near one point of a preconnected open set is constant on the whole
set. -/
lemma IsLocallyHarmonicOn.eqOn_of_eventuallyEq_const
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} (hUopen : IsOpen U)
    (hUconn : IsPreconnected U) {u : X → ℝ} (hu : IsLocallyHarmonicOn U u)
    {p : X} (hp : p ∈ U) {c : ℝ} (heq : ∀ᶠ y in 𝓝 p, u y = c) :
    ∀ y ∈ U, u y = c := by
  classical
  let C : Set X := {x | x ∈ U ∧ ∃ d : ℝ, ∀ᶠ y in 𝓝 x, u y = d}
  have hCopen : IsOpen C := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    rcases hx with ⟨hxU, d, hevx⟩
    have hmem : {y | u y = d} ∈ 𝓝 x := hevx
    obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp hmem
    refine ⟨V ∩ U, ?_, hVopen.inter hUopen, ⟨hxV, hxU⟩⟩
    intro y hy
    rcases hy with ⟨hyV, hyU⟩
    refine ⟨hyU, d, ?_⟩
    filter_upwards [hVopen.mem_nhds hyV] with z hz
    exact hVsub hz
  have hpC : p ∈ C := ⟨hp, c, heq⟩
  have hCsub : closure C ∩ U ⊆ C := by
    intro x hx
    rcases hx with ⟨hxclC, hxU⟩
    obtain ⟨R, hRpos, _hclosed, hRsubU, hharm⟩ := hu x hxU
    let e := chartAt ℂ x
    have hharm' : InnerProductSpace.HarmonicOnNhd
        (fun w => u (e.symm w)) (Metric.ball (e x) R) := by
      simpa [e, extChartAt_eq_chartAt_toPartialEquiv] using hharm
    obtain ⟨F, hFanal, hFre⟩ :=
      InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hharm'
    let D : Set X := perronChartDisk x R
    have hDopen : IsOpen D := isOpen_perronChartDisk x R
    obtain ⟨y, hyD, hyC⟩ := mem_closure_iff.mp hxclC D hDopen
      (center_mem_perronChartDisk hRpos)
    rcases hyC with ⟨hyU, d, hevy⟩
    obtain ⟨W, hWsub, hWopen, hyW⟩ := mem_nhds_iff.mp hevy
    let W' : Set X := W ∩ D
    have hW'open : IsOpen W' := hWopen.inter hDopen
    have hyW' : y ∈ W' := ⟨hyW, hyD⟩
    have hW'subSource : W' ⊆ e.source := by
      intro z hz
      have hzsrc : z ∈ (extChartAt 𝓘(ℂ) x).source :=
        perronChartDisk_subset_source x R hz.2
      simpa [e, extChartAt_eq_chartAt_toPartialEquiv] using hzsrc
    let V : Set ℂ := e '' W'
    have hVopen : IsOpen V := e.isOpen_image_of_subset_source hW'open hW'subSource
    have hc₀V : e y ∈ V := ⟨y, hyW', rfl⟩
    have hyball : e y ∈ Metric.ball (e x) R := by
      have h := hyD.2
      simpa [e, extChartAt_eq_chartAt_toPartialEquiv] using h
    have hVsubBall : V ⊆ Metric.ball (e x) R := by
      rintro z ⟨w, hw, rfl⟩
      have h := hw.2.2
      simpa [e, extChartAt_eq_chartAt_toPartialEquiv] using h
    have hVre : ∀ z ∈ V, (F z).re = d := by
      rintro z ⟨w, hw, rfl⟩
      have hwball : e w ∈ Metric.ball (e x) R := by
        have h := hw.2.2
        simpa [e, extChartAt_eq_chartAt_toPartialEquiv] using h
      have hleft : e.symm (e w) = w := e.left_inv (hW'subSource hw)
      have hFw : (F (e w)).re = u w := by
        simpa [hleft] using hFre hwball
      have huw : u w = d := hWsub hw.1
      rw [hFw, huw]
    have hderiv_zero_on : ∀ z ∈ V, deriv F z = 0 := by
      intro z hz
      have hzball : z ∈ Metric.ball (e x) R := hVsubBall hz
      have hzFdiff : DifferentiableAt ℂ F z := (hFanal z hzball).differentiableAt
      have hconst_ev : (fun w => (F w).re) =ᶠ[𝓝 z] (fun _ : ℂ => d) := by
        filter_upwards [hVopen.mem_nhds hz] with w hw
        exact hVre w hw
      have hzero : deriv F z = 0 := by
        have hformula := complex_partial_eq_deriv hzFdiff hconst_ev
        simpa using hformula.symm
      exact hzero
    have hderiv_ev : deriv F =ᶠ[𝓝 (e y)] (0 : ℂ → ℂ) := by
      filter_upwards [hVopen.mem_nhds hc₀V] with z hz
      exact hderiv_zero_on z hz
    have hderiv_ball : Set.EqOn (deriv F) 0 (Metric.ball (e x) R) :=
      hFanal.deriv.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        Metric.isPreconnected_ball hyball hderiv_ev
    have hFdiff : DifferentiableOn ℂ F (Metric.ball (e x) R) :=
      fun z hz => (hFanal z hz).differentiableAt.differentiableWithinAt
    have hconstF : ∀ w ∈ Metric.ball (e x) R, F w = F (e y) :=
      fun w hw => Metric.isOpen_ball.is_const_of_deriv_eq_zero
        Metric.isPreconnected_ball hFdiff hderiv_ball hw hyball
    have hDconst : ∀ z ∈ D, u z = d := by
      intro z hz
      have hzsrc : z ∈ e.source := by
        have h := perronChartDisk_subset_source x R hz
        simpa [e, extChartAt_eq_chartAt_toPartialEquiv] using h
      have hzball : e z ∈ Metric.ball (e x) R := by
        have h := hz.2
        simpa [e, extChartAt_eq_chartAt_toPartialEquiv] using h
      have hleft : e.symm (e z) = z := e.left_inv hzsrc
      have hFz : (F (e z)).re = u z := by
        simpa [hleft] using hFre hzball
      have hFeq : F (e z) = F (e y) := hconstF (e z) hzball
      have hFyre : (F (e y)).re = d := hVre (e y) hc₀V
      calc
        u z = (F (e z)).re := hFz.symm
        _ = (F (e y)).re := by rw [hFeq]
        _ = d := hFyre
    refine ⟨hxU, d, ?_⟩
    have hDnhd : D ∈ 𝓝 x := hDopen.mem_nhds (center_mem_perronChartDisk hRpos)
    filter_upwards [hDnhd] with z hz
    exact hDconst z hz
  have hUCnonempty : (U ∩ C).Nonempty := ⟨p, hp, hpC⟩
  have hCU : U ⊆ C := hUconn.subset_of_closure_inter_subset hCopen hUCnonempty hCsub
  have hlc : IsLocallyConstant (fun x : U => u x) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hxC : (x : X) ∈ C := hCU x.2
    rcases hxC with ⟨_, d, hd⟩
    have hdsub : ∀ᶠ y : U in 𝓝 x, u (y : X) = d := by
      exact (eventually_nhds_subtype_iff U x (fun y : X => u y = d)).mpr
        (eventually_nhdsWithin_of_eventually_nhds hd)
    have hxd : u (x : X) = d := hd.self_of_nhds
    filter_upwards [hdsub] with y hy
    simpa [hxd] using hy
  have hup : u p = c := heq.self_of_nhds
  intro y hy
  have hpreU : IsPreconnected (Set.univ : Set U) :=
    (Subtype.preconnectedSpace hUconn).isPreconnected_univ
  have h := hlc.apply_eq_of_isPreconnected (s := Set.univ) hpreU
    (x := (⟨y, hy⟩ : U)) (y := (⟨p, hp⟩ : U)) trivial trivial
  simpa [hup] using h

/-- Removing a point from a connected open subset of a complex manifold leaves a
preconnected set. -/
lemma isPreconnected_sdiff_singleton_of_isConnected
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [LocallyConnectedSpace X] {Ω : Set X} (hΩ : IsOpen Ω) (hΩconn : IsConnected Ω)
    {p₀ : X} (hp₀ : p₀ ∈ Ω) :
    IsPreconnected (Ω \ {p₀}) := by
  classical
  obtain ⟨ρ, hρpos, hρclosed, hρsub⟩ :=
    exists_perronRadius_disk_subset p₀ Ω hΩ hp₀
  let r₀ : ℝ := ρ / 2
  let r₁ : ℝ := ρ / 4
  have hr₀pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hr₁pos : 0 < r₁ := by dsimp [r₁]; positivity
  have hr₁₀ : r₁ < r₀ := by dsimp [r₁, r₀]; linarith [hρpos]
  have hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target :=
    (Metric.closedBall_subset_closedBall (by dsimp [r₀]; linarith [hρpos] : r₀ ≤ ρ)).trans
      hρclosed
  have hclosed₁ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₁ ⊆
      (extChartAt 𝓘(ℂ) p₀).target :=
    (Metric.closedBall_subset_closedBall (by dsimp [r₁, r₀]; linarith [hρpos] : r₁ ≤ r₀)).trans
      hclosed₀
  let D₀ : Set X := perronChartDisk p₀ r₀
  let D₁ : Set X := perronChartDisk p₀ r₁
  have hclD₀ : closure D₀ ⊆ Ω :=
    (closure_chartDisk_subset_chartDisk hr₀pos
      (by dsimp [r₀]; linarith [hρpos]) hρclosed).trans hρsub
  have hclD₁D₀ : closure D₁ ⊆ D₀ :=
    closure_chartDisk_subset_chartDisk hr₁pos hr₁₀ hclosed₀
  obtain ⟨z, hzD₀, hznotclD₁⟩ :=
    exists_mem_perronChartDisk_sdiff_closure (p₀ := p₀) hr₁pos hr₁₀ hclosed₀
  have hApre : IsPreconnected (Ω \ closure D₁) :=
    (isConnected_sdiff_closure_perronChartDisk hΩ hΩconn hr₁pos hr₁₀
      hclosed₀ hclD₀).isPreconnected
  have hBpre : IsPreconnected (D₀ \ {p₀}) :=
    isPreconnected_perronChartDisk_sdiff_countable hr₀pos hclosed₀
      (Set.countable_singleton p₀)
  have hp₀_clD₁ : p₀ ∈ closure D₁ :=
    subset_closure (center_mem_perronChartDisk hr₁pos)
  have hinter : ((Ω \ closure D₁) ∩ (D₀ \ {p₀})).Nonempty := by
    refine ⟨z, ?_, ?_⟩
    · refine ⟨?_, hznotclD₁⟩
      exact hclD₀ (subset_closure hzD₀)
    · refine ⟨hzD₀, ?_⟩
      intro hz_eq
      apply hznotclD₁
      rw [hz_eq]
      exact hp₀_clD₁
  have hunion : IsPreconnected ((Ω \ closure D₁) ∪ (D₀ \ {p₀})) :=
    IsPreconnected.union' hinter hApre hBpre
  have hEq : (Ω \ closure D₁) ∪ (D₀ \ {p₀}) = Ω \ {p₀} := by
    ext x
    constructor
    · intro hx
      rcases hx with hx | hx
      · refine ⟨hx.1, ?_⟩
        intro hxp
        apply hx.2
        rw [hxp]
        exact hp₀_clD₁
      · refine ⟨hclD₀ (subset_closure hx.1), hx.2⟩
    · intro hx
      rcases hx with ⟨hxΩ, hxne⟩
      by_cases hxcl : x ∈ closure D₁
      · exact Or.inr ⟨hclD₁D₀ hxcl, hxne⟩
      · exact Or.inl ⟨hxΩ, hxcl⟩
  rwa [← hEq]

/-- A nonempty Green family forces its canonical chart disk to lie in the domain: an
outside point would have value `0`, contradicting the strict upper pole bound. -/
lemma perronChartDisk_subset_of_GreenFamily_nonempty
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {Ω : Set X} {p₀ : X} {r₀ : ℝ}
    (hne : (GreenFamily Ω p₀ r₀).Nonempty) :
    perronChartDisk p₀ r₀ \ {p₀} ⊆ Ω := by
  classical
  obtain ⟨u, hu⟩ := hne
  intro p hp
  by_contra hpΩ
  have hpchart : p ∈ perronChartDisk p₀ r₀ := hp.1
  have hpne : p ≠ p₀ := fun h => hp.2 (by simp [h])
  have hu0 : u p = 0 := GreenFamily.vanishing hu hpΩ
  have hbound := GreenFamily.pole_bound hu hp
  rw [hu0] at hbound
  have hsrc : p ∈ (extChartAt 𝓘(ℂ) p₀).source := hpchart.1
  have hsrc0 : p₀ ∈ (extChartAt 𝓘(ℂ) p₀).source := mem_extChartAt_source p₀
  have hne_val : extChartAt 𝓘(ℂ) p₀ p ≠ extChartAt 𝓘(ℂ) p₀ p₀ := by
    intro h
    exact hpne ((extChartAt 𝓘(ℂ) p₀).injOn hsrc hsrc0 h)
  have hnorm_pos : 0 < ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne_val)
  have hnorm_lt : ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ < r₀ := by
    have hmem : extChartAt 𝓘(ℂ) p₀ p ∈ Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) r₀ := hpchart.2
    have hd := Metric.mem_ball.mp hmem
    rwa [dist_eq_norm] at hd
  have hlog_lt : Real.log ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ <
      Real.log r₀ := Real.log_lt_log hnorm_pos hnorm_lt
  have : Real.log r₀ ≤
      Real.log ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ := by linarith
  linarith

/-- A locally harmonic function whose local holomorphic primitive has identically zero
derivative on a chart ball is eventually constant at the center. -/
lemma exists_deriv_ne_zero_of_not_eventually_const
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {u : X → ℝ}
    {p : X} {R : ℝ} (hRpos : 0 < R) {F : ℂ → ℂ}
    (hFanal : AnalyticOnNhd ℂ F (Metric.ball (extChartAt 𝓘(ℂ) p p) R))
    (hFre : ∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p p) R,
      (F w).re = u ((extChartAt 𝓘(ℂ) p).symm w))
    (hnotev : ¬ ∃ c : ℝ, ∀ᶠ y in 𝓝 p, u y = c) :
    ∃ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p p) R, deriv F w ≠ 0 := by
  classical
  by_contra hzero
  have hzero' : Set.EqOn (deriv F) 0 (Metric.ball (extChartAt 𝓘(ℂ) p p) R) := by
    intro w hw
    by_contra hne
    exact hzero ⟨w, hw, hne⟩
  have hFdiff : DifferentiableOn ℂ F (Metric.ball (extChartAt 𝓘(ℂ) p p) R) :=
    fun w hw => (hFanal w hw).differentiableAt.differentiableWithinAt
  have hFconst : ∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p p) R,
      F w = F (extChartAt 𝓘(ℂ) p p) :=
    fun w hw => Metric.isOpen_ball.is_const_of_deriv_eq_zero
      Metric.isPreconnected_ball hFdiff hzero' hw (Metric.mem_ball_self hRpos)
  have hVconst : ∀ x ∈ perronChartDisk p R, u x = u p := by
    intro x hx
    have hxball : extChartAt 𝓘(ℂ) p x ∈
        Metric.ball (extChartAt 𝓘(ℂ) p p) R := hx.2
    have hxsrc : x ∈ (extChartAt 𝓘(ℂ) p).source :=
      perronChartDisk_subset_source p R hx
    have hxsrc' : x ∈ (chartAt ℂ p).source := by
      simpa [extChartAt_eq_chartAt_toPartialEquiv] using hxsrc
    have hFx : (F (extChartAt 𝓘(ℂ) p x)).re = u x := by
      have h := hFre (extChartAt 𝓘(ℂ) p x) hxball
      have hleft : (chartAt ℂ p).symm ((chartAt ℂ p) x) = x :=
        (chartAt ℂ p).left_inv hxsrc'
      simpa [extChartAt_eq_chartAt_toPartialEquiv, hleft] using h
    have hFp : (F (extChartAt 𝓘(ℂ) p p)).re = u p := by
      have h := hFre (extChartAt 𝓘(ℂ) p p) (Metric.mem_ball_self hRpos)
      have hleft : (chartAt ℂ p).symm ((chartAt ℂ p) p) = p :=
        (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
      simpa [extChartAt_eq_chartAt_toPartialEquiv, hleft] using h
    calc
      u x = (F (extChartAt 𝓘(ℂ) p x)).re := hFx.symm
      _ = (F (extChartAt 𝓘(ℂ) p p)).re := by
          rw [hFconst (extChartAt 𝓘(ℂ) p x) hxball]
      _ = u p := hFp
  have hev : ∀ᶠ y in 𝓝 p, u y = u p := by
    have hVnhd : perronChartDisk p R ∈ 𝓝 p :=
      (isOpen_perronChartDisk p R).mem_nhds (center_mem_perronChartDisk hRpos)
    filter_upwards [hVnhd] with y hy
    exact hVconst y hy
  exact hnotev ⟨u p, hev⟩

/-- The Green function on a relatively compact open connected set is not eventually
constant near any point of `Ω \ {p₀}`. -/
lemma greenFunction_not_eventually_const
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hne : (GreenFamily Ω p₀ r₀).Nonempty)
    (hconn : IsPreconnected (Ω \ {p₀}))
    (hbound : ∀ q ∈ frontier Ω,
      Tendsto (fun p => greenFunction Ω p₀ r₀ p) (𝓝[Ω] q) (𝓝 0))
    (hp₀Ω : p₀ ∈ Ω) (hfront : (frontier Ω).Nonempty) :
    ∀ p ∈ Ω \ {p₀}, ¬ ∃ c : ℝ, ∀ᶠ y in 𝓝 p,
      greenFunction Ω p₀ r₀ y = c := by
  classical
  intro p hpU hconst
  rcases hconst with ⟨c, hev⟩
  let G : X → ℝ := fun x => greenFunction Ω p₀ r₀ x
  have hu : IsLocallyHarmonicOn (Ω \ {p₀}) G :=
    greenFunction_isLocallyHarmonicOn hΩ hr₀ hclosed₀ hne
  have hGconst : ∀ y ∈ Ω \ {p₀}, G y = c :=
    hu.eqOn_of_eventuallyEq_const (hΩ.sdiff isClosed_singleton) hconn hpU hev
  have hB0 : perronChartDisk p₀ r₀ \ {p₀} ⊆ Ω :=
    perronChartDisk_subset_of_GreenFamily_nonempty hne
  -- a point near the pole where `G` is positive
  have hrhalf : 0 < r₀ / 2 := half_pos hr₀
  have hrhalflt : r₀ / 2 < r₀ := half_lt_self hr₀
  obtain ⟨q, hqD, hqcl⟩ :=
    exists_mem_perronChartDisk_sdiff_closure (p₀ := p₀) hrhalf hrhalflt hclosed₀
  have hq_chart : q ∈ perronChartDisk p₀ r₀ := hqD
  have hq_not_small : q ∉ closure (perronChartDisk p₀ (r₀ / 2)) := hqcl
  have hqne : q ≠ p₀ := by
    intro hqeq
    apply hq_not_small
    rw [hqeq]
    exact subset_closure (center_mem_perronChartDisk hrhalf)
  have hqΩ : q ∈ Ω := hB0 ⟨hq_chart, hqne⟩
  have hqpos : 0 < G q :=
    greenFunction_pos_local hΩ hne q ⟨hq_chart, by simpa using hqne⟩
  have hqc : G q = c := hGconst q ⟨hqΩ, by simpa using hqne⟩
  have hcpos : 0 < c := by linarith
  obtain ⟨ζ, hζ⟩ := hfront
  have hζ_not_Ω : ζ ∉ Ω := by
    have h := hζ
    rw [hΩ.frontier_eq] at h
    exact h.2
  have hζne : ζ ≠ p₀ := fun h => hζ_not_Ω (h ▸ hp₀Ω)
  have hGζ : Tendsto G (𝓝[Ω] ζ) (𝓝 0) := hbound ζ hζ
  have hGζ' : Tendsto G (𝓝[Ω] ζ) (𝓝 c) := by
    have hmem : {p₀}ᶜ ∈ 𝓝 ζ :=
      isOpen_compl_singleton.mem_nhds (by simpa using hζne)
    have hevζ : ∀ᶠ y in 𝓝[Ω] ζ, G y = c := by
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with y hyU hyΩ
      exact hGconst y ⟨hyΩ, hyU⟩
    have heq : G =ᶠ[𝓝[Ω] ζ] (fun _ : X => c) := hevζ
    exact tendsto_const_nhds.congr' heq.symm
  let : NeBot (𝓝[Ω] ζ) :=
    mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hζ)
  have hc0 : c = 0 := tendsto_nhds_unique hGζ' hGζ
  linarith

/-- An analytic function on an open ball which is not identically zero has finitely many
zeros on every closed ball contained in it. -/
lemma finite_analytic_zeros_closedBall {g : ℂ → ℂ} {c : ℂ} {R r : ℝ}
    (hrR : r < R) (hg : AnalyticOnNhd ℂ g (Metric.ball c R))
    (hnotzero : ¬ Set.EqOn g 0 (Metric.ball c R)) :
    {z : ℂ | z ∈ Metric.closedBall c r ∧ g z = 0}.Finite := by
  classical
  let Z : Set ℂ := {z | z ∈ Metric.ball c R ∧ g z = 0}
  have hlocal : ∀ z ∈ Metric.closedBall c r,
      ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ (Z ∩ U).Subsingleton := by
    intro z hzcl
    have hzball : z ∈ Metric.ball c R :=
      Metric.closedBall_subset_ball hrR hzcl
    by_cases hgz : g z = 0
    · have hnot_ev : ¬ ∀ᶠ w in 𝓝 z, g w = 0 := by
        intro hev
        exact hnotzero (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          Metric.isPreconnected_ball hzball hev)
      have hnev : ∀ᶠ w in 𝓝[≠] z, g w ≠ 0 :=
        ((hg z hzball).eventually_eq_zero_or_eventually_ne_zero).resolve_left hnot_ev
      rw [eventually_nhdsWithin_iff] at hnev
      obtain ⟨U, hUsub, hUopen, hzU⟩ := _root_.mem_nhds_iff.mp hnev
      refine ⟨U, hUopen, hzU, ?_⟩
      intro x hx y hy
      have hxz : x = z := by
        by_contra hne
        exact (hUsub hx.2 hne) hx.1.2
      have hyz : y = z := by
        by_contra hne
        exact (hUsub hy.2 hne) hy.1.2
      rw [hxz, hyz]
    · have hcont : ContinuousAt g z := (hg z hzball).continuousAt
      have hmem : {w : ℂ | g w ≠ 0} ∈ 𝓝 z := by
        change g ⁻¹' ({0}ᶜ : Set ℂ) ∈ 𝓝 z
        exact hcont.preimage_mem_nhds
          (isOpen_compl_singleton.mem_nhds (by simpa using hgz))
      obtain ⟨U, hUsub, hUopen, hzU⟩ := _root_.mem_nhds_iff.mp hmem
      refine ⟨U, hUopen, hzU, ?_⟩
      intro x hx
      exact absurd hx.1.2 (hUsub hx.2)
  let U : {z // z ∈ Metric.closedBall c r} → Set ℂ := fun z =>
    Classical.choose (hlocal z.1 z.2)
  have hUopen : ∀ z, IsOpen (U z) := fun z =>
    (Classical.choose_spec (hlocal z.1 z.2)).1
  have hzU : ∀ z, z.1 ∈ U z := fun z =>
    (Classical.choose_spec (hlocal z.1 z.2)).2.1
  have hUsubsing : ∀ z, (Z ∩ U z).Subsingleton := fun z =>
    (Classical.choose_spec (hlocal z.1 z.2)).2.2
  have hcover : Metric.closedBall c r ⊆ ⋃ z, U z := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hzU ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := (isCompact_closedBall c r).elim_finite_subcover U hUopen hcover
  let S : Set ℂ := {z | z ∈ Metric.closedBall c r ∧ g z = 0}
  have hSsub : S ⊆ ⋃ z ∈ t, (Z ∩ U z) := by
    intro x hx
    have hxcover : x ∈ ⋃ z ∈ t, U z := ht hx.1
    rcases Set.mem_iUnion₂.mp hxcover with ⟨z, hzt, hxUz⟩
    have hxZ : x ∈ Z := ⟨Metric.closedBall_subset_ball hrR hx.1, hx.2⟩
    exact Set.mem_iUnion₂.mpr ⟨z, hzt, hxZ, hxUz⟩
  have hfinite : (⋃ z ∈ t, (Z ∩ U z)).Finite :=
    t.finite_toSet.biUnion fun z _ => (hUsubsing z).finite
  exact hfinite.subset hSsub

/-- On a compact subset of the domain of a locally harmonic function, all values at
which local regularity can fail form a finite set, provided the function is not
eventually constant near any point. -/
lemma exists_finite_bad_values_of_compact
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ}
    (hu : IsLocallyHarmonicOn U G)
    (hnotloc : ∀ p ∈ U, ¬ ∃ c : ℝ, ∀ᶠ y in 𝓝 p, G y = c)
    {Kbox : Set X} (hK : IsCompact Kbox) (hKsub : Kbox ⊆ U) :
    ∃ Bad : Set ℝ, Bad.Finite ∧
      ∀ p ∈ Kbox, G p ∉ Bad → IsRegularPointOfGreen G p := by
  classical
  have hdata : ∀ x : ↥Kbox, ∃ R > 0, ∃ F : ℂ → ℂ,
      Metric.closedBall (extChartAt 𝓘(ℂ) x.1 x.1) R ⊆
        (extChartAt 𝓘(ℂ) x.1).target ∧
      perronChartDisk x.1 R ⊆ U ∧
      AnalyticOnNhd ℂ F (Metric.ball (extChartAt 𝓘(ℂ) x.1 x.1) R) ∧
      (∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) x.1 x.1) R,
        (F w).re = G ((extChartAt 𝓘(ℂ) x.1).symm w)) :=
    fun x => hu.exists_local_primitive (hKsub x.2)
  choose R hR F hclosed hsub hFanal hFre using hdata
  have hderiv_ne : ∀ x : ↥Kbox,
      ∃ w ∈ Metric.ball (extChartAt 𝓘(ℂ) x.1 x.1) (R x),
        deriv (F x) w ≠ 0 := by
    intro x
    exact exists_deriv_ne_zero_of_not_eventually_const (hR x) (hFanal x) (hFre x)
      (hnotloc x.1 (hKsub x.2))
  let D : ↥Kbox → Set X := fun x => perronChartDisk x.1 (R x / 2)
  have hDopen : ∀ x, IsOpen (D x) := fun x =>
    isOpen_perronChartDisk x.1 (R x / 2)
  have hDcover : Kbox ⊆ ⋃ x : ↥Kbox, D x := by
    intro p hp
    exact Set.mem_iUnion.mpr
      ⟨⟨p, hp⟩, center_mem_perronChartDisk (half_pos (hR ⟨p, hp⟩))⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover D hDopen hDcover
  let Z : ↥Kbox → Set ℂ := fun x =>
    {z | z ∈ Metric.closedBall (extChartAt 𝓘(ℂ) x.1 x.1) (R x / 2) ∧
      deriv (F x) z = 0}
  have hZfinite : ∀ x, (Z x).Finite := by
    intro x
    have hnotzero : ¬ Set.EqOn (deriv (F x)) 0
        (Metric.ball (extChartAt 𝓘(ℂ) x.1 x.1) (R x)) := by
      intro hzero
      obtain ⟨w, hw, hne⟩ := hderiv_ne x
      exact hne (hzero hw)
    exact finite_analytic_zeros_closedBall (half_lt_self (hR x)) (hFanal x).deriv hnotzero
  let Bad : ↥Kbox → Set ℝ := fun x =>
    (fun z => ((F x) z).re) '' (Z x)
  have hBadFin : ∀ x, (Bad x).Finite := fun x => (hZfinite x).image _
  have hTotFin : (⋃ x ∈ t, Bad x).Finite :=
    t.finite_toSet.biUnion fun x _ => hBadFin x
  refine ⟨⋃ x ∈ t, Bad x, hTotFin, ?_⟩
  intro p hpK hpNotBad
  have hpcover : p ∈ ⋃ x ∈ t, D x := ht hpK
  rcases Set.mem_iUnion₂.mp hpcover with ⟨x, hxt, hpxD⟩
  have hpxR : p ∈ perronChartDisk x.1 (R x) :=
    perronChartDisk_mono (half_lt_self (hR x)).le hpxD
  have hderiv_p : deriv (F x) (extChartAt 𝓘(ℂ) x.1 p) ≠ 0 := by
    intro hzero
    have hclosedmem : extChartAt 𝓘(ℂ) x.1 p ∈ Z x := by
      refine ⟨?_, hzero⟩
      exact Metric.ball_subset_closedBall hpxD.2
    have hpval : ((F x) (extChartAt 𝓘(ℂ) x.1 p)).re = G p := by
      have h := hFre x (extChartAt 𝓘(ℂ) x.1 p) hpxR.2
      have hsrc : p ∈ (chartAt ℂ x.1).source := by
        have h := perronChartDisk_subset_source x.1 (R x) hpxR
        simpa [extChartAt_eq_chartAt_toPartialEquiv] using h
      have hleft : (chartAt ℂ x.1).symm ((chartAt ℂ x.1) p) = p :=
        (chartAt ℂ x.1).left_inv hsrc
      simpa [extChartAt_eq_chartAt_toPartialEquiv, hleft] using h
    have hmemBad : G p ∈ Bad x :=
      ⟨extChartAt 𝓘(ℂ) x.1 p, hclosedmem, hpval⟩
    have hmemTot : G p ∈ ⋃ x ∈ t, Bad x :=
      Set.mem_iUnion₂.mpr ⟨x, hxt, hmemBad⟩
    exact hpNotBad hmemTot
  exact ⟨x.1, R x, F x, hR x, hclosed x, hpxR, hFanal x, hFre x, hderiv_p⟩

/-- **Regular level existence.**  For a locally harmonic function on a relatively compact
open set which is positive off the pole, tends to zero at the frontier, tends to infinity
at the pole, and is not eventually constant near any point, every compact subset avoiding
the pole has a regular positive level above it. -/
theorem exists_regular_level_of_locally_harmonic
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {Ω : Set X}
    (hΩcomp : IsCompact (closure Ω))
    {p₀ : X} {G : X → ℝ}
    (hu : IsLocallyHarmonicOn (Ω \ {p₀}) G)
    (hGcont : ContinuousOn G (Ω \ {p₀}))
    (hGpos : ∀ p ∈ Ω \ {p₀}, 0 < G p)
    (hGbound : ∀ q ∈ frontier Ω, Tendsto G (𝓝[Ω] q) (𝓝 0))
    (hGpole : ∀ b : ℝ, ∃ U : Set X, IsOpen U ∧ p₀ ∈ U ∧ U ⊆ Ω ∧
      ∀ p ∈ U, p ≠ p₀ → b < G p)
    (hnotloc : ∀ p ∈ Ω \ {p₀}, ¬ ∃ c : ℝ, ∀ᶠ y in 𝓝 p, G y = c)
    {K : Set X} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hp₀K : p₀ ∉ K)
    (hKne : K.Nonempty) :
    ∃ ε > 0, (∀ p ∈ K, ε < G p) ∧
      ∀ p ∈ Ω \ {p₀}, G p = ε → IsRegularPointOfGreen G p := by
  classical
  have hKU : K ⊆ Ω \ {p₀} := by
    intro p hpK
    refine ⟨hKΩ hpK, ?_⟩
    intro hpeq
    exact hp₀K (hpeq ▸ hpK)
  have hKcont : ContinuousOn G K := hGcont.mono hKU
  obtain ⟨xmin, hxminK, hmin⟩ := hK.exists_isMinOn hKne hKcont
  let m : ℝ := G xmin
  have hmpos : 0 < m := hGpos xmin (hKU hxminK)
  let a : ℝ := m / 2
  have hapos : 0 < a := half_pos hmpos
  have halt : a < m := half_lt_self hmpos
  -- a neighborhood of the pole on which `G > m`
  obtain ⟨Upole, hUpoleOpen, hp₀Upole, hUpoleSubΩ, hUpoleGt⟩ := hGpole m
  -- a frontier neighborhood on which `G < a`
  have hfrontCompact : IsCompact (frontier Ω) :=
    hΩcomp.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hWdata : ∀ q : ↥(frontier Ω),
      ∃ W : Set X, IsOpen W ∧ q.1 ∈ W ∧ ∀ p ∈ Ω, p ∈ W → G p < a := by
    intro q
    have hev : ∀ᶠ p in 𝓝[Ω] q.1, G p < a :=
      (hGbound q.1 q.2).eventually (isOpen_Iio.mem_nhds (by linarith : (0 : ℝ) < a))
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨W, hWsub, hWopen, hqW⟩ := _root_.mem_nhds_iff.mp hev
    refine ⟨W, hWopen, hqW, ?_⟩
    intro p hpΩ hpW
    exact hWsub hpW hpΩ
  let Wf : ↥(frontier Ω) → Set X := fun q => Classical.choose (hWdata q)
  have hWfopen : ∀ q, IsOpen (Wf q) := fun q =>
    (Classical.choose_spec (hWdata q)).1
  have hqWf : ∀ q, q.1 ∈ Wf q := fun q =>
    (Classical.choose_spec (hWdata q)).2.1
  have hWfprop : ∀ q p, p ∈ Ω → p ∈ Wf q → G p < a := fun q p hpΩ hpW =>
    (Classical.choose_spec (hWdata q)).2.2 p hpΩ hpW
  have hcoverf : frontier Ω ⊆ ⋃ q : ↥(frontier Ω), Wf q := by
    intro q hq
    exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hqWf ⟨q, hq⟩⟩
  obtain ⟨tf, htf⟩ := hfrontCompact.elim_finite_subcover Wf hWfopen hcoverf
  let Wfront : Set X := ⋃ q ∈ tf, Wf q
  have hWfrontOpen : IsOpen Wfront :=
    isOpen_biUnion fun q _ => hWfopen q
  have hfrontSub : frontier Ω ⊆ Wfront := htf
  have hWfrontLt : ∀ p ∈ Ω, p ∈ Wfront → G p < a := by
    intro p hpΩ hpW
    rcases Set.mem_iUnion₂.mp hpW with ⟨q, _hqt, hpWq⟩
    exact hWfprop q p hpΩ hpWq
  let Kbox : Set X := closure Ω \ (Upole ∪ Wfront)
  have hKboxOpen : IsOpen (Upole ∪ Wfront) := hUpoleOpen.union hWfrontOpen
  have hKboxCompact : IsCompact Kbox :=
    hΩcomp.of_isClosed_subset (isClosed_closure.sdiff hKboxOpen)
      (fun x hx => hx.1)
  have hKboxSubU : Kbox ⊆ Ω \ {p₀} := by
    intro x hx
    rcases hx with ⟨hxcl, hxnot⟩
    have hxΩ : x ∈ Ω := by
      have hxunion : x ∈ Ω ∪ frontier Ω := by
        rw [← closure_eq_self_union_frontier]
        exact hxcl
      rcases hxunion with hxΩ | hxf
      · exact hxΩ
      · exact absurd (hfrontSub hxf) (fun h => hxnot (Or.inr h))
    have hxne : x ≠ p₀ := by
      intro hpeq
      apply hxnot
      exact Or.inl (hpeq ▸ hp₀Upole)
    exact ⟨hxΩ, by simpa using hxne⟩
  have hbandSub : ∀ p ∈ Ω \ {p₀}, a ≤ G p → G p ≤ m → p ∈ Kbox := by
    intro p hpU hap hGm
    have hpΩ : p ∈ Ω := hpU.1
    have hpne : p ≠ p₀ := by
      intro hpeq
      exact hpU.2 (by simpa using hpeq)
    have hnotW : p ∉ Wfront := by
      intro hpW
      have hlt := hWfrontLt p hpΩ hpW
      linarith
    have hnotU : p ∉ Upole := by
      intro hpU'
      have hgt := hUpoleGt p hpU' hpne
      linarith
    refine ⟨subset_closure hpΩ, ?_⟩
    intro hmem
    rcases hmem with hmem | hmem
    · exact hnotU hmem
    · exact hnotW hmem
  obtain ⟨Bad, hBadFin, hBadSpec⟩ :=
    exists_finite_bad_values_of_compact hu hnotloc hKboxCompact hKboxSubU
  have hIooInf : (Set.Ioo a m).Infinite := Set.Ioo_infinite halt
  have hdiffInf : ((Set.Ioo a m) \ Bad).Infinite := hIooInf.sdiff hBadFin
  obtain ⟨ε, hεIoo, hεBad⟩ := hdiffInf.nonempty
  have hεpos : 0 < ε := lt_trans hapos hεIoo.1
  have hKlt : ∀ p ∈ K, ε < G p := by
    intro p hpK
    have hmle : m ≤ G p := hmin hpK
    linarith [hεIoo.2]
  refine ⟨ε, hεpos, hKlt, ?_⟩
  intro p hpU hGp
  have hGp_ge : a ≤ G p := by linarith [hεIoo.1]
  have hGp_le : G p ≤ m := by linarith [hεIoo.2]
  have hBand : p ∈ Kbox := hbandSub p hpU hGp_ge hGp_le
  have hpNotBad : G p ∉ Bad := by rw [hGp]; exact hεBad
  exact hBadSpec p hBand hpNotBad

/-- Near the pole the Green function is arbitrarily large on a canonical chart disk. -/
lemma greenFunction_pole_lower_nhd
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {Ω : Set X} {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hne : (GreenFamily Ω p₀ r₀).Nonempty) (hp₀Ω : p₀ ∈ Ω) :
    ∀ b : ℝ, ∃ U : Set X, IsOpen U ∧ p₀ ∈ U ∧ U ⊆ Ω ∧
      ∀ p ∈ U, p ≠ p₀ → b < greenFunction Ω p₀ r₀ p := by
  classical
  intro b
  let B : ℝ := max b 0 + 1
  have hBpos : 0 < B := by
    dsimp [B]
    linarith [le_max_right b 0]
  have hbB : b < B := by
    dsimp [B]
    linarith [le_max_left b 0]
  let δ : ℝ := r₀ / 2 * Real.exp (-B)
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  have hexp_lt_one : Real.exp (-B) < 1 := by
    have : (-B : ℝ) < 0 := by linarith
    calc
      Real.exp (-B) < Real.exp 0 := Real.exp_lt_exp.mpr this
      _ = 1 := Real.exp_zero
  have hδlt : δ < r₀ / 2 := by
    dsimp [δ]
    nlinarith [mul_pos (half_pos hr₀) (Real.exp_pos (-B)),
      mul_lt_mul_of_pos_left hexp_lt_one (half_pos hr₀)]
  have hδle : δ ≤ r₀ := le_of_lt (lt_trans hδlt (half_lt_self hr₀))
  have hlog_ratio : Real.log r₀ - Real.log δ = Real.log 2 + B := by
    have hhalfpos : 0 < r₀ / 2 := half_pos hr₀
    dsimp [δ]
    rw [Real.log_mul (ne_of_gt hhalfpos) (ne_of_gt (Real.exp_pos (-B))),
      Real.log_exp]
    have hlog_half : Real.log (r₀ / 2) = Real.log r₀ - Real.log 2 :=
      Real.log_div (ne_of_gt hr₀) (by norm_num)
    rw [hlog_half]
    ring
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb_lt : b < Real.log r₀ - Real.log δ := by
    rw [hlog_ratio]
    linarith
  refine ⟨perronChartDisk p₀ δ, isOpen_perronChartDisk p₀ δ,
    center_mem_perronChartDisk hδpos, ?_, ?_⟩
  · intro p hpU
    by_cases hpeq : p = p₀
    · simpa [hpeq] using hp₀Ω
    · exact perronChartDisk_subset_of_GreenFamily_nonempty hne
        ⟨perronChartDisk_mono hδle hpU, by simpa using hpeq⟩
  · intro p hpU hpne
    have hpR : p ∈ perronChartDisk p₀ r₀ := perronChartDisk_mono hδle hpU
    have hge := greenFunction_add_poleHarm_ge hne p
      ⟨hpR, by simpa using hpne⟩
    have hsrc : p ∈ (extChartAt 𝓘(ℂ) p₀).source := hpU.1
    have hsrc₀ : p₀ ∈ (extChartAt 𝓘(ℂ) p₀).source := mem_extChartAt_source p₀
    have hval_ne : extChartAt 𝓘(ℂ) p₀ p ≠ extChartAt 𝓘(ℂ) p₀ p₀ := by
      intro h
      exact hpne ((extChartAt 𝓘(ℂ) p₀).injOn hsrc hsrc₀ h)
    have hnorm_pos : 0 < ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hval_ne)
    have hnorm_lt : ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ < δ := by
      have hmem : extChartAt 𝓘(ℂ) p₀ p ∈
          Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) δ := hpU.2
      have hd := Metric.mem_ball.mp hmem
      rwa [dist_eq_norm] at hd
    have hlog_lt : Real.log ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ <
        Real.log δ := Real.log_lt_log hnorm_pos hnorm_lt
    have hpole_eq : poleHarm p₀ p =
        Real.log ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ := rfl
    rw [hpole_eq] at hge
    have hgt : Real.log r₀ - Real.log δ < greenFunction Ω p₀ r₀ p := by linarith
    exact lt_trans hb_lt hgt

/-- A local holomorphic primitive of the Green function has nonzero derivative somewhere
on its chart ball. -/
lemma greenFunction_deriv_ne_zero_exists
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hne : (GreenFamily Ω p₀ r₀).Nonempty)
    (hconn : IsPreconnected (Ω \ {p₀}))
    (hbound : ∀ q ∈ frontier Ω,
      Tendsto (fun p => greenFunction Ω p₀ r₀ p) (𝓝[Ω] q) (𝓝 0))
    (hp₀Ω : p₀ ∈ Ω) (hfront : (frontier Ω).Nonempty)
    {p : X} (hp : p ∈ Ω \ {p₀}) {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ}
    (hFanal : AnalyticOnNhd ℂ F (Metric.ball (extChartAt 𝓘(ℂ) p p) R))
    (hFre : ∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p p) R,
      (F w).re = greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p).symm w)) :
    ∃ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p p) R, deriv F w ≠ 0 := by
  exact exists_deriv_ne_zero_of_not_eventually_const hR hFanal hFre
    (greenFunction_not_eventually_const hΩ hr₀ hclosed₀ hne hconn hbound hp₀Ω hfront p hp)

/-- A positive superlevel set of a function tending to zero at the frontier stays away
from the frontier. -/
lemma frontier_not_mem_closure_of_tendsto_zero
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {Ω : Set X} {G : X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ q ∈ frontier Ω, Tendsto G (𝓝[Ω] q) (𝓝 0)) :
    ∀ q ∈ frontier Ω, q ∉ closure {p ∈ Ω | ε < G p} := by
  classical
  intro q hq hqcl
  have hev : ∀ᶠ p in 𝓝[Ω] q, G p < ε :=
    (hbound q hq).eventually (isOpen_Iio.mem_nhds hε)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨W, hWsub, hWopen, hqW⟩ := _root_.mem_nhds_iff.mp hev
  have hWdisj : ∀ p ∈ W, p ∉ {p ∈ Ω | ε < G p} := by
    intro p hpW hpS
    have hlt := hWsub hpW hpS.1
    linarith [hpS.2]
  have hqWcl : q ∈ W ∩ closure {p ∈ Ω | ε < G p} := ⟨hqW, hqcl⟩
  obtain ⟨z, hzW, hzS⟩ := mem_closure_iff.mp hqcl W hWopen hqW
  exact hWdisj z hzW hzS

/-- Analytic data for the Green function of a stage of the chart-disk exhaustion. -/
theorem ChartDiskExhaustionData.stage_greenFunction_properties
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    [NoncompactSpace X] {p₀ : X} (E : ChartDiskExhaustionData X p₀) (n : ℕ) :
    ∃ r₀ > 0,
      Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
        (extChartAt 𝓘(ℂ) p₀).target ∧
      perronChartDisk p₀ r₀ ⊆ E.Ω n ∧
      (GreenFamily (E.Ω n) p₀ r₀).Nonempty ∧
      IsPreconnected (E.Ω n \ {p₀}) ∧
      (frontier (E.Ω n)).Nonempty ∧
      (∀ p ∈ E.Ω n \ {p₀}, 0 < greenFunction (E.Ω n) p₀ r₀ p) ∧
      ContinuousOn (fun p => greenFunction (E.Ω n) p₀ r₀ p) (E.Ω n \ {p₀}) ∧
      (∀ q ∈ frontier (E.Ω n),
        Tendsto (fun p => greenFunction (E.Ω n) p₀ r₀ p)
          (𝓝[E.Ω n] q) (𝓝 0)) ∧
      (∀ b : ℝ, ∃ U : Set X, IsOpen U ∧ p₀ ∈ U ∧ U ⊆ E.Ω n ∧
        ∀ p ∈ U, p ≠ p₀ → b < greenFunction (E.Ω n) p₀ r₀ p) ∧
      (∀ p ∈ E.Ω n \ {p₀}, ¬ ∃ c : ℝ, ∀ᶠ y in 𝓝 p,
        greenFunction (E.Ω n) p₀ r₀ y = c) := by
  classical
  obtain ⟨r₀, hr₀, r₁, hr₁, r₂, hr₁₂, hr₂₀, hclosed, haway, hbarriers⟩ :=
    E.stage_barriers_and_poleAway n
  rcases haway with ⟨u₀, hu₀, _C, _hpole, K, hK⟩
  have hne : (GreenFamily (E.Ω n) p₀ r₀).Nonempty := ⟨u₀, hu₀⟩
  have hp₀Ω : p₀ ∈ E.Ω n := E.U_subset_Ω n (E.mem_U n)
  have hB0pre : perronChartDisk p₀ r₀ \ {p₀} ⊆ E.Ω n :=
    perronChartDisk_subset_of_GreenFamily_nonempty hne
  have hB0 : perronChartDisk p₀ r₀ ⊆ E.Ω n := by
    intro p hp
    by_cases hpeq : p = p₀
    · simpa [hpeq] using hp₀Ω
    · exact hB0pre ⟨hp, by simpa using hpeq⟩
  have hconn : IsPreconnected (E.Ω n \ {p₀}) :=
    isPreconnected_sdiff_singleton_of_isConnected (E.Ω_open n)
      (E.Ω_connected n) hp₀Ω
  have hfront : (frontier (E.Ω n)).Nonempty :=
    frontier_nonempty_of_isCompact_closure ⟨p₀, hp₀Ω⟩ (E.Ω_compact n)
  have hpos : ∀ p ∈ E.Ω n \ {p₀},
      0 < greenFunction (E.Ω n) p₀ r₀ p :=
    greenFunction_pos (E.Ω_open n) hr₀ hclosed hB0 hne hconn
  have hcont : ContinuousOn (fun p => greenFunction (E.Ω n) p₀ r₀ p)
      (E.Ω n \ {p₀}) := by
    intro p hp
    exact (continuousAt_greenFunction (E.Ω_open n) hr₀ hclosed hne hp).continuousWithinAt
  have hbound : ∀ q ∈ frontier (E.Ω n),
      Tendsto (fun p => greenFunction (E.Ω n) p₀ r₀ p)
        (𝓝[E.Ω n] q) (𝓝 0) := by
    intro q hq
    obtain ⟨B, hBdisj, hp₀not⟩ := hbarriers q hq
    have hKbound : ∃ u ∈ GreenFamily (E.Ω n) p₀ r₀, ∃ K' : ℝ,
        ∀ p ∈ B.nhd ∩ E.Ω n, -K' ≤ u p := by
      refine ⟨u₀, hu₀, K, ?_⟩
      intro p hp
      have hr₁₀ : r₁ < r₀ := lt_trans hr₁₂ hr₂₀
      have hpnot : p ∉ perronChartDisk p₀ r₁ := by
        intro hp₁
        exact hBdisj p (perronChartDisk_mono hr₁₀.le hp₁) hp.1
      exact hK p ⟨hp.2, hpnot⟩
    exact tendsto_greenFunction_zero_of_frontier_barrier_of_lowerBound
      (E.Ω_open n) hq B hp₀not hBdisj hKbound
  have hpole := greenFunction_pole_lower_nhd (Ω := E.Ω n) hr₀ hne hp₀Ω
  have hnotloc := greenFunction_not_eventually_const (E.Ω_open n) hr₀ hclosed hne
    hconn hbound hp₀Ω hfront
  exact ⟨r₀, hr₀, hclosed, hB0, hne, hconn, hfront, hpos, hcont, hbound, hpole, hnotloc⟩

/-- **Regular level existence on a stage of the chart-disk exhaustion.**  Every compact
subset of a stage avoiding the pole has a regular positive Green level above it. -/
theorem ChartDiskExhaustionData.exists_regular_level_greenFunction
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    [NoncompactSpace X] {p₀ : X} (E : ChartDiskExhaustionData X p₀) (n : ℕ)
    {K : Set X} (hK : IsCompact K) (hKΩ : K ⊆ E.Ω n) (hp₀K : p₀ ∉ K)
    (hKne : K.Nonempty) :
    ∃ r₀ > 0, ∃ ε > 0,
      (∀ p ∈ K, ε < greenFunction (E.Ω n) p₀ r₀ p) ∧
      (∀ p ∈ E.Ω n \ {p₀}, greenFunction (E.Ω n) p₀ r₀ p = ε →
        IsRegularPointOfGreen (fun x => greenFunction (E.Ω n) p₀ r₀ x) p) := by
  obtain ⟨r₀, hr₀, hclosed, _hB0, hne, hconn, _hfront, hpos, hcont, hbound,
    hpole, hnotloc⟩ := E.stage_greenFunction_properties n
  have hu : IsLocallyHarmonicOn (E.Ω n \ {p₀})
      (fun x => greenFunction (E.Ω n) p₀ r₀ x) :=
    greenFunction_isLocallyHarmonicOn (E.Ω_open n) hr₀ hclosed hne
  obtain ⟨ε, hεpos, hKlt, hreg⟩ :=
    exists_regular_level_of_locally_harmonic (Ω := E.Ω n) (p₀ := p₀)
      (E.Ω_compact n) hu hcont hpos hbound hpole hnotloc hK hKΩ hp₀K hKne
  exact ⟨r₀, hr₀, ε, hεpos, hKlt, hreg⟩


/-- Superlevel sets of the Green function on a stage have compact closure contained in
the stage. -/
theorem ChartDiskExhaustionData.isCompact_closure_superlevel_greenFunction
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    [NoncompactSpace X] {p₀ : X} (E : ChartDiskExhaustionData X p₀) (n : ℕ) :
    ∃ r₀ > 0, ∀ ε > 0,
      closure {p : X | p ∈ E.Ω n ∧ ε < greenFunction (E.Ω n) p₀ r₀ p} ⊆ E.Ω n ∧
      IsCompact (closure {p : X | p ∈ E.Ω n ∧
        ε < greenFunction (E.Ω n) p₀ r₀ p}) := by
  obtain ⟨r₀, hr₀, _hclosed, _hB0, _hne, _hconn, _hfront, _hpos, _hcont,
    hbound, _hpole, _hnotloc⟩ := E.stage_greenFunction_properties n
  refine ⟨r₀, hr₀, ?_⟩
  intro ε hε
  let S : Set X := {p : X | p ∈ E.Ω n ∧
    ε < greenFunction (E.Ω n) p₀ r₀ p}
  have hsub : closure S ⊆ closure (E.Ω n) :=
    closure_mono (fun p hp => hp.1)
  have hfront : ∀ q ∈ frontier (E.Ω n), q ∉ closure S :=
    frontier_not_mem_closure_of_tendsto_zero hε hbound
  have hclsub : closure S ⊆ E.Ω n := by
    intro x hx
    have hxΩcl := hsub hx
    have hxunion : x ∈ E.Ω n ∪ frontier (E.Ω n) := by
      rw [← closure_eq_self_union_frontier]
      exact hxΩcl
    rcases hxunion with hxΩ | hxf
    · exact hxΩ
    · exact absurd hx (hfront x hxf)
  exact ⟨hclsub, (E.Ω_compact n).of_isClosed_subset isClosed_closure hsub⟩

/-- Positive level sets of the Green function on a stage are compact. -/
theorem ChartDiskExhaustionData.isCompact_levelSet_greenFunction
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    [NoncompactSpace X] {p₀ : X} (E : ChartDiskExhaustionData X p₀) (n : ℕ) :
    ∃ r₀ > 0, ∀ ε > 0,
      IsCompact {p : X | p ∈ E.Ω n \ {p₀} ∧
        greenFunction (E.Ω n) p₀ r₀ p = ε} := by
  obtain ⟨r₀, hr₀, _hclosed, _hB0, _hne, _hconn, _hfront, _hpos,
    hcont, hbound, hpole, _hnotloc⟩ := E.stage_greenFunction_properties n
  refine ⟨r₀, hr₀, ?_⟩
  intro ε hε
  let L : Set X := {p : X | p ∈ E.Ω n \ {p₀} ∧
    greenFunction (E.Ω n) p₀ r₀ p = ε}
  have hLsubΩ : L ⊆ E.Ω n := fun p hp => hp.1.1
  have hLsubClosure : L ⊆ closure (E.Ω n) :=
    fun p hp => subset_closure (hLsubΩ hp)
  have hLclosed : IsClosed L := by
    rw [← isOpen_compl_iff]
    rw [isOpen_iff_forall_mem_open]
    intro x hxnotL
    by_cases hxcl : x ∈ closure (E.Ω n)
    · have hxunion : x ∈ E.Ω n ∪ frontier (E.Ω n) := by
        rw [← closure_eq_self_union_frontier]
        exact hxcl
      rcases hxunion with hxΩ | hxf
      · by_cases hxp : x = p₀
        · obtain ⟨U, hUopen, hxpU, _hUsub, hUGt⟩ := hpole ε
          refine ⟨U, ?_, hUopen, hxp ▸ hxpU⟩
          intro p hpU hpL
          have hpne : p ≠ p₀ := by
            intro hpeq
            exact hpL.1.2 (by simpa using hpeq)
          have hgt := hUGt p hpU hpne
          linarith [hpL.2]
        · have hxU : x ∈ E.Ω n \ {p₀} := ⟨hxΩ, by simpa using hxp⟩
          have hGne : greenFunction (E.Ω n) p₀ r₀ x ≠ ε := by
            intro hGx
            exact hxnotL ⟨hxU, hGx⟩
          have hopenU : IsOpen (E.Ω n \ {p₀}) :=
            (E.Ω_open n).sdiff isClosed_singleton
          have hnhdU : E.Ω n \ {p₀} ∈ 𝓝 x := hopenU.mem_nhds hxU
          have hcontAt : ContinuousAt
              (fun p => greenFunction (E.Ω n) p₀ r₀ p) x :=
            hcont.continuousAt hnhdU
          have hmem : (fun p : X => greenFunction (E.Ω n) p₀ r₀ p) ⁻¹'
              ({ε}ᶜ : Set ℝ) ∈ 𝓝 x :=
            hcontAt.preimage_mem_nhds
              (isOpen_compl_singleton.mem_nhds
                (show greenFunction (E.Ω n) p₀ r₀ x ∈ ({ε}ᶜ : Set ℝ) from hGne))
          obtain ⟨W, hWsub, hWopen, hxW⟩ := _root_.mem_nhds_iff.mp hmem
          refine ⟨W, ?_, hWopen, hxW⟩
          intro p hpW hpL
          exact hWsub hpW hpL.2
      · have hev : ∀ᶠ p in 𝓝[E.Ω n] x,
            greenFunction (E.Ω n) p₀ r₀ p < ε :=
          (hbound x hxf).eventually (isOpen_Iio.mem_nhds hε)
        rw [eventually_nhdsWithin_iff] at hev
        obtain ⟨W, hWsub, hWopen, hxW⟩ := _root_.mem_nhds_iff.mp hev
        refine ⟨W, ?_, hWopen, hxW⟩
        intro p hpW hpL
        have hlt := hWsub hpW hpL.1.1
        linarith [hpL.2]
    · refine ⟨(closure (E.Ω n))ᶜ, ?_, isClosed_closure.isOpen_compl, hxcl⟩
      intro p hpcl hpL
      exact hpcl (hLsubClosure hpL)
  exact (E.Ω_compact n).of_isClosed_subset hLclosed hLsubClosure


end RiemannSurface

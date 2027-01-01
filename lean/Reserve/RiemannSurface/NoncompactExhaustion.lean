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

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false

open scoped Topology Manifold ContDiff
open Filter Complex Metric Real Set

noncomputable section

namespace RiemannSurface

open RiemannSurface.DiskPoisson

/-! ## A local barrier interface -/

/-- A local barrier at a frontier point `q ∈ frontier Ω`.

The sign convention matches the maximum principle used below: `G - C * barrier`
is subharmonic on `nhd ∩ Ω`, so `-barrier` is subharmonic there, i.e. `barrier`
is superharmonic.  The exterior-disk and slit-plane barriers are harmonic away
from the singular set, hence satisfy this condition. -/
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
  neg_subharmonic : SubharmonicOn (nhd ∩ Ω) (fun p => -barrier p)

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

/-- **Boundary decay from a local barrier.**  If `q ∈ frontier Ω` has a local
`FrontierBarrier`, `p₀` is outside its neighbourhood, and `G` is bounded on the
inner frontier part and upper semicontinuous on the closure of `nhd ∩ Ω`, then
`G → 0` at `q`. -/
theorem tendsto_greenFunction_zero_of_frontier_barrier
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X] [NoncompactSpace X]
    {Ω : Set X} (hΩ : IsOpen Ω) {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hne : (GreenFamily Ω p₀ r₀).Nonempty) (hp₀Ω : p₀ ∈ Ω)
    {q : X} (hq : q ∈ frontier Ω)
    (B : FrontierBarrier Ω q)
    (hp₀not : p₀ ∉ closure B.nhd)
    (hGbd : ∃ M : ℝ, ∀ p ∈ frontier B.nhd ∩ Ω,
      greenFunction Ω p₀ r₀ p ≤ M)
    (hGusc : UpperSemicontinuousOn (fun p => greenFunction Ω p₀ r₀ p)
      (closure (B.nhd ∩ Ω))) :
    Tendsto (fun p => greenFunction Ω p₀ r₀ p) (𝓝[Ω] q) (𝓝 0) := by
  classical
  haveI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  let D : Set X := B.nhd ∩ Ω
  obtain ⟨M, hM⟩ := hGbd
  obtain ⟨c, hc, hc_bound⟩ := B.pos_on_frontier
  let C : ℝ := max M 0 / c
  have hCnonneg : 0 ≤ C := div_nonneg (le_max_right _ _) hc.le
  have hMle : M ≤ C * c := by
    have hmax : M ≤ max M 0 := le_max_left _ _
    have hCeq : C * c = max M 0 := by
      dsimp [C]
      rw [div_mul_cancel₀ _ hc.ne']
    linarith
  let w : X → ℝ := fun p => greenFunction Ω p₀ r₀ p - C * B.barrier p
  have hDopen : IsOpen D := B.isOpen_nhd.inter hΩ
  have hDsub : D ⊆ Ω \ {p₀} := by
    intro p hp
    refine ⟨hp.2, ?_⟩
    intro hpeq
    apply hp₀not
    apply subset_closure
    rw [hpeq] at hp
    exact hp.1
  have hGsubD : SubharmonicOn D (fun p => greenFunction Ω p₀ r₀ p) :=
    (subharmonicOn_greenFunction hΩ hr₀ hclosed₀ hne).mono hDsub hDopen
  have hCnegb : SubharmonicOn D (fun p => C * (-B.barrier p)) :=
    B.neg_subharmonic.const_smul hCnonneg
  have hw_sub : SubharmonicOn D w := by
    have hadd := hGsubD.add hCnegb
    convert hadd using 1
    ext p
    dsimp [w]
    ring
  have hw_usc : UpperSemicontinuousOn w (closure D) := by
    have hb_cont : ContinuousOn (fun p => B.barrier p) (closure D) :=
      B.continuousOn.mono (closure_mono (Set.inter_subset_left : D ⊆ B.nhd))
    have hnegb_cont : ContinuousOn (fun p => (-C) * B.barrier p) (closure D) := by
      exact hb_cont.const_mul (-C)
    have hnegb_usc : UpperSemicontinuousOn (fun p => (-C) * B.barrier p) (closure D) :=
      hnegb_cont.upperSemicontinuousOn
    have hadd : UpperSemicontinuousOn
        (fun p => greenFunction Ω p₀ r₀ p + (-C) * B.barrier p) (closure D) :=
      hGusc.add hnegb_usc
    convert hadd using 1
    ext p
    dsimp [w]
    ring
  have hbdD : ∀ x ∈ frontier D, w x ≤ 0 := by
    intro x hx
    have hxclD : x ∈ closure D := frontier_subset_closure hx
    have hxnotD : x ∉ D := by
      have hx' := hx
      rw [hDopen.frontier_eq] at hx'
      exact hx'.2
    have hxclN : x ∈ closure B.nhd :=
      closure_mono (Set.inter_subset_left : D ⊆ B.nhd) hxclD
    have hxclΩ : x ∈ closure Ω :=
      closure_mono (Set.inter_subset_right : D ⊆ Ω) hxclD
    by_cases hxΩ : x ∈ Ω
    · have hxfrontN : x ∈ frontier B.nhd := by
        have hxnotN : x ∉ B.nhd := by
          intro hxN
          exact hxnotD ⟨hxN, hxΩ⟩
        rw [B.isOpen_nhd.frontier_eq]
        exact ⟨hxclN, hxnotN⟩
      have hGx_le : greenFunction Ω p₀ r₀ x ≤ M := hM x ⟨hxfrontN, hxΩ⟩
      have hcx : c ≤ B.barrier x := hc_bound x ⟨hxfrontN, hxclΩ⟩
      have hCb_ge : C * c ≤ C * B.barrier x :=
        mul_le_mul_of_nonneg_left hcx hCnonneg
      have hG_le_Cb : greenFunction Ω p₀ r₀ x ≤ C * B.barrier x :=
        le_trans hGx_le (le_trans hMle hCb_ge)
      dsimp [w]
      linarith
    · have hGx0 : greenFunction Ω p₀ r₀ x = 0 :=
        greenFunction_eq_zero_of_not_mem hne hxΩ
      have hbx : 0 ≤ B.barrier x := B.nonneg_on x ⟨hxclN, hxclΩ⟩
      have hCb_nonneg : 0 ≤ C * B.barrier x := mul_nonneg hCnonneg hbx
      dsimp [w]
      rw [hGx0]
      linarith
  have hDcomp : IsCompact (closure D) :=
    B.isCompact_closure_nhd.of_isClosed_subset isClosed_closure
      (closure_mono (Set.inter_subset_left : D ⊆ B.nhd))
  have hDuniv : D ≠ Set.univ := by
    intro hDuniv
    have hcomp : IsCompact (Set.univ : Set X) := by
      simpa [hDuniv] using hDcomp
    exact (noncompact_univ X) hcomp
  have hGle : ∀ p ∈ D, greenFunction Ω p₀ r₀ p ≤ C * B.barrier p := by
    have hle := SubharmonicOn.le_of_frontier_of_connected_ambient
      (X := X) hDopen hDcomp hDuniv hw_sub hw_usc hbdD
    intro p hp
    have hpw := hle p hp
    dsimp [w] at hpw
    linarith
  -- The barrier tends to zero at `q`.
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
  have hq_not_int : q ∉ interior Ω := by
    have h := hq
    rw [frontier] at h
    exact h.2
  have hqne : q ≠ p₀ := by
    intro h
    apply hq_not_int
    rw [h, hΩ.interior_eq]
    exact hp₀Ω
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
    exact hGle p hpD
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

end RiemannSurface

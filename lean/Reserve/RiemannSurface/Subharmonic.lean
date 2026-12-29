/-
# Finite-valued subharmonic functions

This module develops the finite-valued real subharmonic-function layer needed by the
Perron construction (`Perron.lean`) and the Green-function construction
(`GreenFunction.lean`).

Main contents:

* `SubharmonicOnPlanar` on an open subset of `ℂ`: upper semicontinuity plus the local
  circle-average inequality;
* `SubharmonicOn` on a complex manifold, expressed in the canonical chart
  `extChartAt 𝓘(ℂ) p` and pushed forward to a planar subharmonic function;
* closure of subharmonicity under `max`, addition, and nonnegative scalar multiplication;
* the strong maximum principle on connected open sets;
* the disk Poisson modification of an upper semicontinuous subharmonic function, with the
  Poisson integral of upper semicontinuous boundary data defined via the supremum over
  continuous majorants (equivalently, the decreasing sup-convolution regularization).
-/
module

public import Reserve.RiemannSurface.DiskPoisson
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false

open scoped Topology Manifold
open Filter Complex Metric Real Set
open MeasureTheory

noncomputable section

namespace RiemannSurface

open RiemannSurface.DiskPoisson

/-! ## Definitions -/

/-- Planar subharmonicity on an open set `U ⊆ ℂ`, in finite-valued real form: `u` is upper
semicontinuous on `U`, and at every point it is dominated by its circle averages on a
neighborhood of radii.  Circle integrability is included explicitly because
`Real.circleAverage` is defined to be zero for a non-integrable function. -/
def SubharmonicOnPlanar (U : Set ℂ) (u : ℂ → ℝ) : Prop :=
  UpperSemicontinuousOn u U ∧
    ∀ z ∈ U, ∃ R : ℝ, 0 < R ∧ Metric.closedBall z R ⊆ U ∧
      ∀ r : ℝ, 0 < r → r ≤ R →
        CircleIntegrable u z r ∧ u z ≤ Real.circleAverage u z r

/-- Surface subharmonicity on `U ⊆ X`, expressed in the canonical chart
`e = extChartAt 𝓘(ℂ) p`.  Around every point `p ∈ U`, a chart closed ball centered at
`e p` stays in the chart target, maps into `U`, and the chart push-forward of `u` is
planar subharmonic on the corresponding open chart ball. -/
def SubharmonicOn {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (U : Set X) (u : X → ℝ) : Prop :=
  UpperSemicontinuousOn u U ∧
    ∀ p ∈ U, ∃ R : ℝ, 0 < R ∧
      Metric.closedBall (extChartAt 𝓘(ℂ) p p) R ⊆ (extChartAt 𝓘(ℂ) p).target ∧
      (∀ w ∈ Metric.closedBall (extChartAt 𝓘(ℂ) p p) R,
        (extChartAt 𝓘(ℂ) p).symm w ∈ U) ∧
      SubharmonicOnPlanar (Metric.ball (extChartAt 𝓘(ℂ) p p) R)
        (fun w => u ((extChartAt 𝓘(ℂ) p).symm w))

/-! ## Basic monotonicity and closure properties -/

lemma SubharmonicOnPlanar.mono {U V : Set ℂ} {u : ℂ → ℝ}
    (hu : SubharmonicOnPlanar U u) (hVU : V ⊆ U) (hV : IsOpen V) :
    SubharmonicOnPlanar V u := by
  constructor
  · exact hu.1.mono hVU
  · intro z hz
    obtain ⟨R, hR, hballU, hcond⟩ := hu.2 z (hVU hz)
    rcases Metric.isOpen_iff.mp hV z hz with ⟨ε, hε, hballV⟩
    refine ⟨min R (ε / 2), lt_min hR (half_pos hε), ?_, ?_⟩
    · intro y hy
      apply hballV
      rw [Metric.mem_ball]
      have hy1 : dist y z ≤ min R (ε / 2) := Metric.mem_closedBall.mp hy
      have hle : dist y z ≤ ε / 2 := le_trans hy1 (min_le_right _ _)
      linarith
    · intro r hr hrR
      exact hcond r hr (le_trans hrR (min_le_left _ _))

lemma max_eq_add_abs_sub (a b : ℝ) : max a b = (a + b + |a - b|) / 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

lemma circleIntegrable_max {u v : ℂ → ℝ} {c : ℂ} {r : ℝ}
    (hu : CircleIntegrable u c r) (hv : CircleIntegrable v c r) :
    CircleIntegrable (fun z => max (u z) (v z)) c r := by
  have hfun : (fun z => max (u z) (v z)) =
      fun z => (u z + v z + |u z - v z|) / 2 := by
    funext z
    exact max_eq_add_abs_sub (u z) (v z)
  rw [hfun]
  have hsum : CircleIntegrable (fun z => u z + v z) c r := hu.add hv
  have hdiff : CircleIntegrable (fun z => |u z - v z|) c r := (hu.sub hv).abs
  have htot : CircleIntegrable (fun z => u z + v z + |u z - v z|) c r :=
    hsum.add hdiff
  have hhalf : CircleIntegrable
      (fun z => (1 / 2 : ℝ) * (u z + v z + |u z - v z|)) c r := by
    simpa [Pi.mul_def] using
      htot.continuousOn_mul (g := fun _ : ℂ => (1 / 2 : ℝ)) continuousOn_const
  refine hhalf.congr_codiscreteWithin ?_
  refine Filter.Eventually.of_forall ?_
  intro z
  ring

lemma SubharmonicOnPlanar.max {U : Set ℂ} {u v : ℂ → ℝ}
    (hu : SubharmonicOnPlanar U u) (hv : SubharmonicOnPlanar U v) :
    SubharmonicOnPlanar U (fun z => Max.max (u z) (v z)) := by
  constructor
  · exact hu.1.sup hv.1
  · intro z hz
    obtain ⟨Ru, hRu, hballu, hcu⟩ := hu.2 z hz
    obtain ⟨Rv, hRv, hballv, hcv⟩ := hv.2 z hz
    refine ⟨min Ru Rv, lt_min hRu hRv, ?_, ?_⟩
    · intro y hy
      exact hballu (Metric.closedBall_subset_closedBall (min_le_left _ _) hy)
    · intro r hr hrR
      have hrRu : r ≤ Ru := le_trans hrR (min_le_left _ _)
      have hrRv : r ≤ Rv := le_trans hrR (min_le_right _ _)
      obtain ⟨hIntU, hineqU⟩ := hcu r hr hrRu
      obtain ⟨hIntV, hineqV⟩ := hcv r hr hrRv
      have hIntMax : CircleIntegrable (fun y => Max.max (u y) (v y)) z r :=
        circleIntegrable_max hIntU hIntV
      refine ⟨hIntMax, ?_⟩
      have havgU : Real.circleAverage u z r ≤
          Real.circleAverage (fun y => Max.max (u y) (v y)) z r := by
        apply Real.circleAverage_mono hIntU hIntMax
        intro y hy
        exact le_max_left _ _
      have havgV : Real.circleAverage v z r ≤
          Real.circleAverage (fun y => Max.max (u y) (v y)) z r := by
        apply Real.circleAverage_mono hIntV hIntMax
        intro y hy
        exact le_max_right _ _
      rcases le_total (u z) (v z) with h | h
      · change Max.max (u z) (v z) ≤ Real.circleAverage (fun y => Max.max (u y) (v y)) z r
        rw [max_eq_right h]
        exact le_trans hineqV havgV
      · change Max.max (u z) (v z) ≤ Real.circleAverage (fun y => Max.max (u y) (v y)) z r
        rw [max_eq_left h]
        exact le_trans hineqU havgU

lemma SubharmonicOnPlanar.add {U : Set ℂ} {u v : ℂ → ℝ}
    (hu : SubharmonicOnPlanar U u) (hv : SubharmonicOnPlanar U v) :
    SubharmonicOnPlanar U (fun z => u z + v z) := by
  constructor
  · exact hu.1.add hv.1
  · intro z hz
    obtain ⟨Ru, hRu, hballu, hcu⟩ := hu.2 z hz
    obtain ⟨Rv, hRv, hballv, hcv⟩ := hv.2 z hz
    refine ⟨min Ru Rv, lt_min hRu hRv, ?_, ?_⟩
    · intro y hy
      exact hballu (Metric.closedBall_subset_closedBall (min_le_left _ _) hy)
    · intro r hr hrR
      have hrRu : r ≤ Ru := le_trans hrR (min_le_left _ _)
      have hrRv : r ≤ Rv := le_trans hrR (min_le_right _ _)
      obtain ⟨hIntU, hineqU⟩ := hcu r hr hrRu
      obtain ⟨hIntV, hineqV⟩ := hcv r hr hrRv
      have hIntSum : CircleIntegrable (fun y => u y + v y) z r := hIntU.add hIntV
      refine ⟨hIntSum, ?_⟩
      have havg : Real.circleAverage (fun y => u y + v y) z r =
          Real.circleAverage u z r + Real.circleAverage v z r :=
        Real.circleAverage_fun_add hIntU hIntV
      rw [havg]
      linarith

lemma SubharmonicOnPlanar.const_smul {U : Set ℂ} {u : ℂ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hu : SubharmonicOnPlanar U u) :
    SubharmonicOnPlanar U (fun z => c * u z) := by
  constructor
  · have hcomp : (fun z : ℂ => c * u z) = (fun y : ℝ => c * y) ∘ u := rfl
    rw [hcomp]
    apply Continuous.comp_upperSemicontinuousOn
    · exact continuous_const.mul continuous_id
    · exact hu.1
    · intro x y hxy
      exact mul_le_mul_of_nonneg_left hxy hc
  · intro z hz
    obtain ⟨R, hR, hballU, hcond⟩ := hu.2 z hz
    refine ⟨R, hR, hballU, ?_⟩
    intro r hr hrR
    obtain ⟨hIntU, hineq⟩ := hcond r hr hrR
    have hInt : CircleIntegrable (fun y => c * u y) z r := by
      have := hIntU.continuousOn_mul (g := fun _ : ℂ => c) continuousOn_const
      simpa [Pi.mul_def, mul_comm] using this
    refine ⟨hInt, ?_⟩
    have havg : Real.circleAverage (fun y => c * u y) z r =
        c * Real.circleAverage u z r := by
      have hsm := Real.circleAverage_fun_smul (a := c) (f := u) (c := z) (R := r)
      simpa [smul_eq_mul] using hsm
    rw [havg]
    exact mul_le_mul_of_nonneg_left hineq hc

lemma HarmonicOnNhd.subharmonicOnPlanar {U : Set ℂ} {u : ℂ → ℝ}
    (hU : IsOpen U) (hu : InnerProductSpace.HarmonicOnNhd u U) :
    SubharmonicOnPlanar U u := by
  constructor
  · exact hu.continuousOn.upperSemicontinuousOn
  · intro z hz
    rcases Metric.isOpen_iff.mp hU z hz with ⟨ε, hε, hball⟩
    refine ⟨ε / 2, half_pos hε, ?_, ?_⟩
    · intro y hy
      apply hball
      rw [Metric.mem_ball]
      have hy' : dist y z ≤ ε / 2 := Metric.mem_closedBall.mp hy
      linarith
    · intro r hr hrR
      have hcl_sub : Metric.closedBall z r ⊆ Metric.ball z ε := by
        intro y hy
        rw [Metric.mem_ball]
        have hy' : dist y z ≤ r := Metric.mem_closedBall.mp hy
        linarith
      have hclU : Metric.closedBall z r ⊆ U := hcl_sub.trans hball
      have hsphereU : Metric.sphere z r ⊆ U :=
        (Metric.sphere_subset_closedBall).trans hclU
      have hInt : CircleIntegrable u z r :=
        (hu.continuousOn.mono hsphereU).circleIntegrable hr.le
      refine ⟨hInt, ?_⟩
      have hcirc : Real.circleAverage u z r = u z := by
        have hH : InnerProductSpace.HarmonicOnNhd u (Metric.closedBall z r) := hu.mono hclU
        have hH' : InnerProductSpace.HarmonicOnNhd u (Metric.closedBall z |r|) := by
          simpa [abs_of_pos hr] using hH
        exact InnerProductSpace.HarmonicOnNhd.circleAverage_eq hH'
      exact le_of_eq hcirc.symm

/-! ## Surface closure properties -/

lemma SubharmonicOn.mono {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U V : Set X} {u : X → ℝ} (hu : SubharmonicOn U u) (hVU : V ⊆ U) (hV : IsOpen V) :
    SubharmonicOn V u := by
  constructor
  · exact hu.1.mono hVU
  · intro p hp
    obtain ⟨R, hR, htarget, hmapU, hplan⟩ := hu.2 p (hVU hp)
    set e := extChartAt 𝓘(ℂ) p with he
    have hpre_open : IsOpen (e.target ∩ e.symm ⁻¹' V) :=
      (continuousOn_extChartAt_symm p).isOpen_inter_preimage
        (isOpen_extChartAt_target (I := 𝓘(ℂ)) p) hV
    have hmem : e p ∈ e.target ∩ e.symm ⁻¹' V := by
      refine ⟨mem_extChartAt_target p, ?_⟩
      rw [Set.mem_preimage, extChartAt_to_inv]
      exact hp
    rcases Metric.isOpen_iff.mp hpre_open (e p) hmem with ⟨ε, hε, hball⟩
    refine ⟨min R (ε / 2), lt_min hR (half_pos hε), ?_, ?_, ?_⟩
    · exact (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans htarget
    · intro w hw
      have hwball : w ∈ Metric.ball (e p) ε := by
        rw [Metric.mem_ball]
        have hw' : dist w (e p) ≤ min R (ε / 2) := Metric.mem_closedBall.mp hw
        linarith [le_trans hw' (min_le_right _ _)]
      exact (hball hwball).2
    · have hsub_ball : Metric.ball (e p) (min R (ε / 2)) ⊆ Metric.ball (e p) R :=
        Metric.ball_subset_ball (min_le_left _ _)
      exact hplan.mono hsub_ball Metric.isOpen_ball

lemma SubharmonicOn.max {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : Set X} {u v : X → ℝ} (hu : SubharmonicOn U u) (hv : SubharmonicOn U v) :
    SubharmonicOn U (fun p => Max.max (u p) (v p)) := by
  constructor
  · exact hu.1.sup hv.1
  · intro p hp
    obtain ⟨Ru, hRu, htu, hmu, hpu⟩ := hu.2 p hp
    obtain ⟨Rv, hRv, htv, hmv, hpv⟩ := hv.2 p hp
    set e := extChartAt 𝓘(ℂ) p with he
    refine ⟨min Ru Rv, lt_min hRu hRv, ?_, ?_, ?_⟩
    · exact (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans htu
    · intro w hw
      exact hmu w ((Metric.closedBall_subset_closedBall (min_le_left _ _)) hw)
    · have hballu : Metric.ball (e p) (min Ru Rv) ⊆ Metric.ball (e p) Ru :=
        Metric.ball_subset_ball (min_le_left _ _)
      have hballv : Metric.ball (e p) (min Ru Rv) ⊆ Metric.ball (e p) Rv :=
        Metric.ball_subset_ball (min_le_right _ _)
      have h1 : SubharmonicOnPlanar (Metric.ball (e p) (min Ru Rv))
          (fun w => u (e.symm w)) :=
        hpu.mono hballu Metric.isOpen_ball
      have h2 : SubharmonicOnPlanar (Metric.ball (e p) (min Ru Rv))
          (fun w => v (e.symm w)) :=
        hpv.mono hballv Metric.isOpen_ball
      have h3 := SubharmonicOnPlanar.max h1 h2
      have hfun : (fun w => Max.max (u (e.symm w)) (v (e.symm w))) =
          (fun w => Max.max (u (e.symm w)) (v (e.symm w))) := rfl
      exact h3

lemma SubharmonicOn.add {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : Set X} {u v : X → ℝ} (hu : SubharmonicOn U u) (hv : SubharmonicOn U v) :
    SubharmonicOn U (fun p => u p + v p) := by
  constructor
  · simpa using hu.1.add hv.1
  · intro p hp
    obtain ⟨Ru, hRu, htu, hmu, hpu⟩ := hu.2 p hp
    obtain ⟨Rv, hRv, htv, hmv, hpv⟩ := hv.2 p hp
    set e := extChartAt 𝓘(ℂ) p with he
    refine ⟨min Ru Rv, lt_min hRu hRv, ?_, ?_, ?_⟩
    · exact (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans htu
    · intro w hw
      exact hmu w ((Metric.closedBall_subset_closedBall (min_le_left _ _)) hw)
    · have hballu : Metric.ball (e p) (min Ru Rv) ⊆ Metric.ball (e p) Ru :=
        Metric.ball_subset_ball (min_le_left _ _)
      have hballv : Metric.ball (e p) (min Ru Rv) ⊆ Metric.ball (e p) Rv :=
        Metric.ball_subset_ball (min_le_right _ _)
      have h1 : SubharmonicOnPlanar (Metric.ball (e p) (min Ru Rv))
          (fun w => u (e.symm w)) :=
        hpu.mono hballu Metric.isOpen_ball
      have h2 : SubharmonicOnPlanar (Metric.ball (e p) (min Ru Rv))
          (fun w => v (e.symm w)) :=
        hpv.mono hballv Metric.isOpen_ball
      have h3 := h1.add h2
      have hfun : (fun w => u (e.symm w) + v (e.symm w)) =
          (fun w => (fun p => u p + v p) (e.symm w)) := rfl
      simpa [Pi.add_def, hfun] using h3

lemma SubharmonicOn.const_smul {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : Set X} {u : X → ℝ} {c : ℝ} (hc : 0 ≤ c) (hu : SubharmonicOn U u) :
    SubharmonicOn U (fun p => c * u p) := by
  constructor
  · have hcomp : (fun p : X => c * u p) = (fun y : ℝ => c * y) ∘ u := rfl
    rw [hcomp]
    apply Continuous.comp_upperSemicontinuousOn
    · exact continuous_const.mul continuous_id
    · exact hu.1
    · intro x y hxy
      exact mul_le_mul_of_nonneg_left hxy hc
  · intro p hp
    obtain ⟨R, hR, htarget, hmap, hplan⟩ := hu.2 p hp
    set e := extChartAt 𝓘(ℂ) p with he
    refine ⟨R, hR, htarget, hmap, ?_⟩
    have h3 := hplan.const_smul hc
    have hfun : (fun w => c * u (e.symm w)) =
        (fun w => (fun p => c * u p) (e.symm w)) := rfl
    simpa [hfun] using h3

/-! ## A lower-semicontinuity integration lemma -/

/-- A nonnegative lower-semicontinuous function on a circle whose circle average vanishes is
identically zero on that circle. -/
lemma eq_zero_of_lowerSemicontinuousOn_sphere {v : ℂ → ℝ} {c : ℂ} {r : ℝ} {U : Set ℂ}
    (hr : 0 < r) (hsphereU : Metric.sphere c r ⊆ U)
    (hv_lsc : LowerSemicontinuousOn v U)
    (hv_nonneg : ∀ z ∈ Metric.sphere c r, 0 ≤ v z)
    (hv_int : CircleIntegrable v c r)
    (hv_avg : Real.circleAverage v c r = 0) :
    ∀ z ∈ Metric.sphere c r, v z = 0 := by
  let F : ℝ → ℝ := fun θ => v (circleMap c r θ)
  have hF_lsc : LowerSemicontinuous F := by
    have hcomp : LowerSemicontinuousOn (v ∘ fun θ : ℝ => circleMap c r θ) Set.univ := by
      apply hv_lsc.comp
      · exact (continuous_circleMap c r).continuousOn
      · intro θ _
        exact hsphereU (by simpa [abs_of_pos hr] using circleMap_mem_sphere' c r θ)
    simpa [F, Function.comp_def] using (lowerSemicontinuousOn_univ_iff.mp hcomp)
  have hF_int : IntervalIntegrable F volume 0 (2 * Real.pi) := hv_int
  have hF_nonneg : ∀ θ, 0 ≤ F θ := by
    intro θ
    exact hv_nonneg _ (by
      simpa [abs_of_pos hr] using circleMap_mem_sphere' c r θ)
  have hint0 : ∫ θ in (0 : ℝ)..2 * Real.pi, F θ = 0 := by
    have hdef := hv_avg
    rw [Real.circleAverage_def] at hdef
    simp only [smul_eq_mul] at hdef
    have hne : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    exact (mul_eq_zero.mp hdef).resolve_left hne
  have hae : F =ᵐ[volume.restrict (Set.Ioc 0 (2 * Real.pi))] 0 := by
    have h := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae
      (a := (0 : ℝ)) (b := 2 * Real.pi) (by positivity)
      (Filter.Eventually.of_forall fun θ => hF_nonneg θ) hF_int).mp hint0
    simpa using h
  intro z hz
  by_contra hz0
  have hpos : 0 < v z := lt_of_le_of_ne (hv_nonneg z hz) (Ne.symm hz0)
  obtain ⟨θ0, hθ0⟩ : ∃ θ0 : ℝ, circleMap c r θ0 = z := by
    have hzrange : z ∈ Set.range (circleMap c r) := by
      rw [range_circleMap, abs_of_pos hr]
      exact hz
    exact hzrange
  obtain ⟨θ0', hθ0'mem, hθ0'eq⟩ :=
    (periodic_circleMap c r).exists_mem_Ico₀ (by positivity) θ0
  have hmap : circleMap c r θ0' = z := by
    rw [← hθ0'eq, hθ0]
  have hFθ0' : 0 < F θ0' := by
    change 0 < v (circleMap c r θ0')
    rw [hmap]
    exact hpos
  have hJ_open : IsOpen (F ⁻¹' Set.Ioi 0) := hF_lsc.isOpen_preimage 0
  have hθ0'J : θ0' ∈ F ⁻¹' Set.Ioi 0 := hFθ0'
  rcases Metric.isOpen_iff.mp hJ_open θ0' hθ0'J with ⟨δ, hδ, hballJ⟩
  let a : ℝ := max 0 (θ0' - δ / 2)
  let b : ℝ := min (2 * Real.pi) (θ0' + δ / 2)
  have ha_le : a ≤ θ0' := max_le hθ0'mem.1 (by linarith)
  have hb_gt : θ0' < b := lt_min hθ0'mem.2 (by linarith)
  have hab : a < b := lt_of_le_of_lt ha_le hb_gt
  have hIooJ : Set.Ioo a b ⊆ F ⁻¹' Set.Ioi 0 := by
    intro θ hθ
    have hmem : θ ∈ Metric.ball θ0' δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : θ0' - δ / 2 ≤ a := le_max_right _ _
      have h2 : b ≤ θ0' + δ / 2 := min_le_right _ _
      constructor <;> linarith [hθ.1, hθ.2]
    exact hballJ hmem
  have hIooIoc : Set.Ioo a b ⊆ Set.Ioc 0 (2 * Real.pi) := by
    intro θ hθ
    have h0 : 0 ≤ a := le_max_left _ _
    have h2 : b ≤ 2 * Real.pi := min_le_left _ _
    constructor <;> linarith [hθ.1, hθ.2]
  let N : Set ℝ := {θ | F θ ≠ 0}
  have hN0 : volume.restrict (Set.Ioc 0 (2 * Real.pi)) N = 0 := by
    have h := (MeasureTheory.ae_iff).mp hae
    simpa [N] using h
  have hIooN : Set.Ioo a b ⊆ N := by
    intro θ hθ
    have hposθ : 0 < F θ := (hIooJ hθ)
    exact ne_of_gt hposθ
  have hnull_restrict : volume.restrict (Set.Ioc 0 (2 * Real.pi)) (Set.Ioo a b) = 0 :=
    measure_mono_null hIooN hN0
  have hnull : volume (Set.Ioo a b) = 0 := by
    have hmeas : MeasurableSet (Set.Ioo a b) := measurableSet_Ioo
    have h := hnull_restrict
    rwa [Measure.restrict_apply hmeas, Set.inter_eq_self_of_subset_left hIooIoc] at h
  have hvolpos : 0 < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact (ne_of_gt hvolpos) hnull

/-! ## Strong maximum principle -/

lemma SubharmonicOnPlanar.eq_const_of_isMaxOn {U : Set ℂ} {u : ℂ → ℝ}
    (hU : IsOpen U) (hconn : IsPreconnected U)
    (hu : SubharmonicOnPlanar U u) {p0 : ℂ} (hp0 : p0 ∈ U)
    (hmax : IsMaxOn u U p0) :
    ∀ z ∈ U, u z = u p0 := by
  let M : ℝ := u p0
  have hule : ∀ z ∈ U, u z ≤ M := fun z hz => (isMaxOn_iff.mp hmax) z hz
  let A : Set ℂ := {z | z ∈ U ∧ u z = M}
  have hAopen : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    rcases hz with ⟨hzU, hzu⟩
    obtain ⟨R, hR, hballU, hcond⟩ := hu.2 z hzU
    refine ⟨Metric.ball z R, ?_, Metric.isOpen_ball, Metric.mem_ball_self hR⟩
    intro w hw
    have hwclosed : w ∈ Metric.closedBall z R := Metric.ball_subset_closedBall hw
    have hwU : w ∈ U := hballU hwclosed
    refine ⟨hwU, ?_⟩
    by_cases hwz : w = z
    · simpa [hwz] using hzu
    · let r : ℝ := dist z w
      have hr : 0 < r := dist_pos.mpr (fun h => hwz h.symm)
      have hrR : r ≤ R := by
        have hle : dist w z ≤ R := Metric.mem_closedBall.mp hwclosed
        simpa [r, dist_comm] using hle
      obtain ⟨hIntU, hineq⟩ := hcond r hr hrR
      have hsphereU : Metric.sphere z r ⊆ U :=
        (Metric.sphere_subset_closedBall).trans
          ((Metric.closedBall_subset_closedBall hrR).trans hballU)
      have hM_avg : Real.circleAverage u z r = M := by
        have hle_avg : Real.circleAverage u z r ≤ M := by
          apply Real.circleAverage_mono_on_of_le_circle hIntU
          intro y hy
          exact hule y (hsphereU (by simpa [abs_of_pos hr] using hy))
        have hge : M ≤ Real.circleAverage u z r := by
          simpa [hzu, M] using hineq
        exact le_antisymm hle_avg hge
      let v : ℂ → ℝ := fun y => M - u y
      have hv_nonneg : ∀ y ∈ Metric.sphere z r, 0 ≤ v y := by
        intro y hy
        have hyU : y ∈ U := hsphereU hy
        have hle := hule y hyU
        dsimp [v]
        linarith
      have hv_lsc : LowerSemicontinuousOn v U := by
        have hcomp : LowerSemicontinuousOn ((fun t : ℝ => M - t) ∘ u) U := by
          apply Continuous.comp_upperSemicontinuousOn_antitone
            (g := fun t : ℝ => M - t) (f := u)
          · exact continuous_const.sub continuous_id
          · exact hu.1
          · intro a b hab
            linarith
        simpa [v, Function.comp_def] using hcomp
      have hv_int : CircleIntegrable v z r := by
        have hsub : CircleIntegrable ((fun _ : ℂ => M) - u) z r :=
          (circleIntegrable_const M z r).sub hIntU
        refine hsub.congr_codiscreteWithin ?_
        exact Filter.Eventually.of_forall fun y => rfl
      have hv_avg : Real.circleAverage v z r = 0 := by
        have hsub := Real.circleAverage_fun_sub (c := z) (R := r)
          (f₁ := fun _ : ℂ => M) (f₂ := u) (circleIntegrable_const M z r) hIntU
        have hc : Real.circleAverage (fun _ : ℂ => M) z r = M :=
          Real.circleAverage_const M z r
        have heq : Real.circleAverage v z r =
            M - Real.circleAverage u z r := by
          have hsub' := hsub
          rw [show Real.circleAverage (fun _ : ℂ => M) z r = M from
            Real.circleAverage_const M z r] at hsub'
          simpa [v] using hsub' 
        rw [heq, hM_avg]
        ring
      have hzero := eq_zero_of_lowerSemicontinuousOn_sphere
        (v := v) (c := z) (r := r) (U := U) hr hsphereU hv_lsc hv_nonneg hv_int hv_avg
      have hwsphere : w ∈ Metric.sphere z r := by
        rw [Metric.mem_sphere]
        simp [r, dist_comm]
      have hvw : v w = 0 := hzero w hwsphere
      dsimp [v] at hvw
      linarith
  let B : Set ℂ := U \ A
  obtain ⟨O, hOopen, hOeq⟩ :=
    (upperSemicontinuousOn_iff_preimage_Iio.mp hu.1) M
  have hB_eq : B = U ∩ u ⁻¹' Set.Iio M := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨hxU, hxA⟩
      refine ⟨hxU, ?_⟩
      have hle := hule x hxU
      have hne : u x ≠ M := fun h => hxA ⟨hxU, h⟩
      exact lt_of_le_of_ne hle hne
    · intro hx
      rcases hx with ⟨hxU, hxlt⟩
      have hxlt' : u x < M := hxlt
      refine ⟨hxU, ?_⟩
      intro hxA
      have : u x = M := hxA.2
      linarith
  have hBopen : IsOpen B := by
    rw [hB_eq, hOeq]
    exact hU.inter hOopen
  have hcover : U ⊆ A ∪ B := by
    intro x hx
    by_cases h : u x = M
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, fun hA => h hA.2⟩
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    exact hxB.2 hxA
  have hAsub : U ⊆ A := by
    apply IsPreconnected.subset_left_of_subset_union hAopen hBopen hdisj hcover
    · exact ⟨p0, hp0, hp0, rfl⟩
    · exact hconn
  intro z hz
  exact (hAsub hz).2

lemma SubharmonicOn.eq_const_of_isMaxOn {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : Set X} {u : X → ℝ}
    (hU : IsOpen U) (hconn : IsPreconnected U)
    (hu : SubharmonicOn U u) {p0 : X} (hp0 : p0 ∈ U)
    (hmax : IsMaxOn u U p0) :
    ∀ z ∈ U, u z = u p0 := by
  let M : ℝ := u p0
  have hule : ∀ z ∈ U, u z ≤ M := fun z hz => (isMaxOn_iff.mp hmax) z hz
  let A : Set X := {z | z ∈ U ∧ u z = M}
  have hAopen : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    intro p hpA
    rcases hpA with ⟨hpU, hpu⟩
    obtain ⟨R, hR, htarget, hmap, hplan⟩ := hu.2 p hpU
    set e := extChartAt 𝓘(ℂ) p with he
    let W : Set X := e.source ∩ e ⁻¹' Metric.ball (e p) R
    have hWopen : IsOpen W :=
      (continuousOn_extChartAt (I := 𝓘(ℂ)) p).isOpen_inter_preimage
        (isOpen_extChartAt_source (I := 𝓘(ℂ)) p) Metric.isOpen_ball
    have hpW : p ∈ W := ⟨mem_extChartAt_source p, Metric.mem_ball_self hR⟩
    refine ⟨W, ?_, hWopen, hpW⟩
    intro x hxW
    rcases hxW with ⟨hxsrc, hxball⟩
    have hxU : x ∈ U := by
      have hxclosed : e x ∈ Metric.closedBall (e p) R :=
        Metric.ball_subset_closedBall hxball
      have hmemU : e.symm (e x) ∈ U := hmap (e x) hxclosed
      rwa [e.left_inv hxsrc] at hmemU
    refine ⟨hxU, ?_⟩
    let v : ℂ → ℝ := fun w => u (e.symm w)
    have hvmax : IsMaxOn v (Metric.ball (e p) R) (e p) := by
      rw [isMaxOn_iff]
      intro w hw
      have hwU : e.symm w ∈ U := hmap w (Metric.ball_subset_closedBall hw)
      have hle := hule (e.symm w) hwU
      have hvep : v (e p) = M := by
        change u (e.symm (e p)) = M
        rw [extChartAt_to_inv]
        exact hpu
      simpa [v, hvep] using hle
    have hconst := SubharmonicOnPlanar.eq_const_of_isMaxOn
      Metric.isOpen_ball Metric.isPreconnected_ball hplan (Metric.mem_ball_self hR) hvmax
    have hxeq : v (e x) = v (e p) := hconst (e x) hxball
    have hvx : v (e x) = u x := by
      change u (e.symm (e x)) = u x
      rw [e.left_inv hxsrc]
    have hvep : v (e p) = M := by
      change u (e.symm (e p)) = M
      rw [extChartAt_to_inv]
      exact hpu
    have hxM : u x = M := by
      rw [← hvx, hxeq, hvep]
    exact hxM
  let B : Set X := U \ A
  obtain ⟨O, hOopen, hOeq⟩ :=
    (upperSemicontinuousOn_iff_preimage_Iio.mp hu.1) M
  have hB_eq : B = U ∩ u ⁻¹' Set.Iio M := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨hxU, hxA⟩
      refine ⟨hxU, ?_⟩
      have hle := hule x hxU
      have hne : u x ≠ M := fun h => hxA ⟨hxU, h⟩
      exact lt_of_le_of_ne hle hne
    · intro hx
      rcases hx with ⟨hxU, hxlt⟩
      have hxlt' : u x < M := hxlt
      refine ⟨hxU, ?_⟩
      intro hxA
      have : u x = M := hxA.2
      linarith
  have hBopen : IsOpen B := by
    rw [hB_eq, hOeq]
    exact hU.inter hOopen
  have hcover : U ⊆ A ∪ B := by
    intro x hx
    by_cases h : u x = M
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, fun hA => h hA.2⟩
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    exact hxB.2 hxA
  have hAsub : U ⊆ A := by
    apply IsPreconnected.subset_left_of_subset_union hAopen hBopen hdisj hcover
    · exact ⟨p0, hp0, hp0, rfl⟩
    · exact hconn
  intro z hz
  exact (hAsub hz).2

/-! ## Poisson modification: domination by continuous majorants -/

/-- At a boundary point, the subharmonic function minus the Poisson integral of a continuous
majorant is eventually bounded above by any positive constant from inside the disk. -/
lemma subharmonic_sub_diskPoisson_lt_boundary
    {U : Set ℂ} {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hball : Metric.closedBall c R ⊆ U)
    (hu : SubharmonicOnPlanar U u)
    {f : ℂ → ℝ} (hf_cont : ContinuousOn f (Metric.closedBall c R))
    (hf_major : ∀ z ∈ Metric.sphere c R, u z ≤ f z)
    {ζ : ℂ} (hζ : ζ ∈ Metric.sphere c R) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ z in nhdsWithin ζ (Metric.ball c R),
      u z - diskPoissonIntegral c R f z < η := by
  have hζU : ζ ∈ U := hball (Metric.sphere_subset_closedBall hζ)
  have hballU : Metric.ball c R ⊆ U :=
    (Metric.ball_subset_closedBall).trans hball
  have hu_event : ∀ᶠ z in nhdsWithin ζ (Metric.ball c R),
      u z < u ζ + η / 2 := by
    have hUSC := (upperSemicontinuousWithinAt_iff.mp (hu.1 ζ hζU))
      (u ζ + η / 2) (by linarith)
    exact hUSC.filter_mono (nhdsWithin_mono ζ hballU)
  have hP_event : ∀ᶠ z in nhdsWithin ζ (Metric.ball c R),
      f ζ - η / 2 < diskPoissonIntegral c R f z := by
    have htend := tendsto_diskPoissonIntegral_boundary hR hζ hf_cont
    exact (tendsto_order.1 htend).1 (f ζ - η / 2) (by linarith)
  filter_upwards [hu_event, hP_event] with z huz hPz
  have hle : u ζ ≤ f ζ := hf_major ζ hζ
  linarith

/-- A subharmonic function is dominated on a disk by the Poisson integral of any continuous
majorant of its boundary values. -/
lemma subharmonic_le_diskPoissonIntegral
    {U : Set ℂ} {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hball : Metric.closedBall c R ⊆ U)
    (hu : SubharmonicOnPlanar U u)
    {f : ℂ → ℝ} (hf_cont : ContinuousOn f (Metric.closedBall c R))
    (hf_major : ∀ z ∈ Metric.sphere c R, u z ≤ f z)
    {w : ℂ} (hw : w ∈ Metric.ball c R) :
    u w ≤ diskPoissonIntegral c R f w := by
  classical
  by_contra hnot
  have hpos : 0 < u w - diskPoissonIntegral c R f w := sub_pos.mpr (not_le.mp hnot)
  let P : ℂ → ℝ := fun z => diskPoissonIntegral c R f z
  let v : ℂ → ℝ := fun z => u z - P z
  have hu_ball : SubharmonicOnPlanar (Metric.ball c R) u :=
    hu.mono (Metric.ball_subset_closedBall.trans hball) Metric.isOpen_ball
  have hP_harm : InnerProductSpace.HarmonicOnNhd P (Metric.ball c R) :=
    harmonicOnNhd_diskPoissonIntegral hR
      (hf_cont.mono Metric.sphere_subset_closedBall)
  have hneg : SubharmonicOnPlanar (Metric.ball c R) (fun z => -P z) :=
    HarmonicOnNhd.subharmonicOnPlanar Metric.isOpen_ball hP_harm.neg
  have hvsub : SubharmonicOnPlanar (Metric.ball c R) v := by
    have hsum := hu_ball.add hneg
    have hfun : (fun z => u z + (-P z)) = v := by
      funext z
      simp [v, sub_eq_add_neg]
    rwa [hfun] at hsum
  let vtilde : ℂ → ℝ := fun z => if z ∈ Metric.ball c R then v z else 0
  have hvtilde_usc : UpperSemicontinuousOn vtilde (Metric.closedBall c R) := by
    intro z hz
    change ∀ b, vtilde z < b → ∀ᶠ y in nhdsWithin z (Metric.closedBall c R), vtilde y < b
    intro b hb
    by_cases hzball : z ∈ Metric.ball c R
    · have hzb : vtilde z = v z := if_pos hzball
      have hb' : v z < b := by linarith
      have hev : ∀ᶠ y in nhdsWithin z (Metric.ball c R), v y < b :=
        (upperSemicontinuousWithinAt_iff.mp (hvsub.1 z hzball)) b hb'
      rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev with ⟨s, hs, hsub⟩
      have hs' : s ∩ Metric.ball c R ∈ 𝓝 z :=
        Filter.inter_mem hs (Metric.isOpen_ball.mem_nhds hzball)
      filter_upwards [nhdsWithin_le_nhds hs'] with y hy
      have hyball : y ∈ Metric.ball c R := hy.2
      have hyv : v y < b := hsub hy
      have : vtilde y = v y := if_pos hyball
      linarith
    · have hz0 : vtilde z = 0 := if_neg hzball
      have hb0 : 0 < b := by linarith
      have hzdist : dist z c = R := by
        have hle : dist z c ≤ R := Metric.mem_closedBall.mp hz
        have hlt : ¬ dist z c < R := by
          intro h
          exact hzball (Metric.mem_ball.mpr h)
        linarith
      have hζ : z ∈ Metric.sphere c R := by
        simpa [Metric.mem_sphere, dist_eq_norm] using hzdist
      have hev := subharmonic_sub_diskPoisson_lt_boundary
        (U := U) (u := u) (c := c) (R := R) hR hU hball hu hf_cont hf_major hζ
        (η := b / 2) (half_pos hb0)
      rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev with ⟨s, hs, hsub⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds hs] with y hy
      by_cases hyball : y ∈ Metric.ball c R
      · have hyv : v y < b / 2 := hsub ⟨hy, hyball⟩
        have : vtilde y = v y := if_pos hyball
        linarith
      · have : vtilde y = 0 := if_neg hyball
        linarith
  have hclosed_nonempty : (Metric.closedBall c R).Nonempty :=
    ((NormedSpace.sphere_nonempty (E := ℂ) (x := c) (r := R)).mpr hR.le).mono Metric.sphere_subset_closedBall
  obtain ⟨xstar, hxstar_mem, hxstar_max⟩ :=
    hvtilde_usc.exists_isMaxOn hclosed_nonempty (isCompact_closedBall c R)
  have hvw : vtilde w = v w := if_pos hw
  have hmaxpos : 0 < vtilde xstar := by
    have hle := (isMaxOn_iff.mp hxstar_max) w (Metric.ball_subset_closedBall hw)
    have hvwpos : 0 < v w := by simpa [v, P] using hpos
    rw [hvw] at hle
    linarith
  have hxstar_ball : xstar ∈ Metric.ball c R := by
    by_contra hxb
    have hzero : vtilde xstar = 0 := if_neg hxb
    linarith
  have hvmax : IsMaxOn v (Metric.ball c R) xstar := by
    rw [isMaxOn_iff]
    intro y hy
    have hle := (isMaxOn_iff.mp hxstar_max) y (Metric.ball_subset_closedBall hy)
    have hxy : vtilde y = v y := if_pos hy
    have hx : vtilde xstar = v xstar := if_pos hxstar_ball
    simpa [hxy, hx] using hle
  have hvxstar_pos : 0 < v xstar := by
    have h : vtilde xstar = v xstar := if_pos hxstar_ball
    linarith
  have hconst := SubharmonicOnPlanar.eq_const_of_isMaxOn
    Metric.isOpen_ball Metric.isPreconnected_ball hvsub hxstar_ball hvmax
  let ζ : ℂ := circleMap c R 0
  have hζ : ζ ∈ Metric.sphere c R := by
    simpa [ζ, abs_of_pos hR] using circleMap_mem_sphere' c R 0
  have hev := subharmonic_sub_diskPoisson_lt_boundary
    (U := U) (u := u) (c := c) (R := R) hR hU hball hu hf_cont hf_major hζ
    (η := v xstar / 2) (half_pos hvxstar_pos)
  have hev' : ∀ᶠ z in nhdsWithin ζ (Metric.ball c R), v z < v xstar / 2 := by
    filter_upwards [hev] with z hz
    simpa [v, P] using hz
  have hconst_event : ∀ᶠ z in nhdsWithin ζ (Metric.ball c R), v z = v xstar := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hconst z hz
  have hfalse : ∀ᶠ z in nhdsWithin ζ (Metric.ball c R), False := by
    filter_upwards [hev', hconst_event] with z h1 h2
    linarith
  have hLne : NeBot (nhdsWithin ζ (Metric.ball c R)) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball c hR.ne']
    exact Metric.sphere_subset_closedBall hζ
  haveI : NeBot (nhdsWithin ζ (Metric.ball c R)) := hLne
  exact hfalse.exists.elim (fun _ h => h)

/-! ## Sup-convolution regularization of upper semicontinuous boundary data -/

/-- The sup-convolution (upper envelope) of boundary data `u` on the circle `sphere c R`,
parameterized by `n : ℕ`.  It is a continuous majorant of `u` on the circle and decreases
pointwise to `u`. -/
noncomputable def upperEnvelope (c : ℂ) (R : ℝ) (u : ℂ → ℝ) (n : ℕ) (z : ℂ) : ℝ :=
  sSup ((fun x : ℂ => u x - (n : ℝ) * dist z x) '' Metric.sphere c R)

lemma bddAbove_upperEnvelope_image {c : ℂ} {R : ℝ} {u : ℂ → ℝ}
    (hu_bdd : BddAbove (u '' Metric.sphere c R)) (n : ℕ) (z : ℂ) :
    BddAbove ((fun x : ℂ => u x - (n : ℝ) * dist z x) '' Metric.sphere c R) := by
  rcases hu_bdd with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  have hux : u x ≤ C := hC ⟨x, hx, rfl⟩
  have hterm : 0 ≤ (n : ℝ) * dist z x :=
    mul_nonneg (Nat.cast_nonneg n) dist_nonneg
  linarith

lemma le_upperEnvelope {c : ℂ} {R : ℝ} {u : ℂ → ℝ}
    (hu_bdd : BddAbove (u '' Metric.sphere c R)) {n : ℕ} {z : ℂ}
    (hz : z ∈ Metric.sphere c R) :
    u z ≤ upperEnvelope c R u n z := by
  unfold upperEnvelope
  apply le_csSup (bddAbove_upperEnvelope_image hu_bdd n z)
  refine ⟨z, hz, ?_⟩
  simp

lemma upperEnvelope_antitone {c : ℂ} {R : ℝ} {u : ℂ → ℝ}
    (hR : 0 < R) (hu_bdd : BddAbove (u '' Metric.sphere c R)) :
    Antitone (fun n : ℕ => upperEnvelope c R u n) := by
  intro n m hnm z
  unfold upperEnvelope
  apply csSup_le
  · obtain ⟨x0, hx0⟩ := (NormedSpace.sphere_nonempty (E := ℂ) (x := c) (r := R)).mpr hR.le
    exact ⟨u x0 - (m : ℝ) * dist z x0, x0, hx0, rfl⟩
  · rintro y ⟨x, hx, rfl⟩
    have hle : u x - (m : ℝ) * dist z x ≤ u x - (n : ℝ) * dist z x := by
      have hnm_real : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
      have hnd : 0 ≤ (m : ℝ) * dist z x :=
        mul_nonneg (Nat.cast_nonneg m) dist_nonneg
      have hnd2 : (n : ℝ) * dist z x ≤ (m : ℝ) * dist z x :=
        mul_le_mul_of_nonneg_right hnm_real dist_nonneg
      linarith
    exact le_trans hle (le_csSup (bddAbove_upperEnvelope_image hu_bdd n z) ⟨x, hx, rfl⟩)

lemma upperEnvelope_dist_le {c : ℂ} {R : ℝ} {u : ℂ → ℝ}
    (hR : 0 < R) (hu_bdd : BddAbove (u '' Metric.sphere c R)) (n : ℕ) (z z' : ℂ) :
    dist (upperEnvelope c R u n z) (upperEnvelope c R u n z') ≤
      (n : ℝ) * dist z z' := by
  have hsym : dist z z' = dist z' z := dist_comm z z'
  have h1 : upperEnvelope c R u n z ≤ upperEnvelope c R u n z' + (n : ℝ) * dist z z' := by
    unfold upperEnvelope
    apply csSup_le
    · obtain ⟨x0, hx0⟩ := (NormedSpace.sphere_nonempty (E := ℂ) (x := c) (r := R)).mpr hR.le
      exact ⟨u x0 - (n : ℝ) * dist z x0, x0, hx0, rfl⟩
    · rintro y ⟨x, hx, rfl⟩
      have hmem : u x - (n : ℝ) * dist z' x ≤ upperEnvelope c R u n z' :=
        le_csSup (bddAbove_upperEnvelope_image hu_bdd n z') ⟨x, hx, rfl⟩
      have hmem' : u x - (n : ℝ) * dist z' x ≤
          sSup ((fun x : ℂ => u x - (n : ℝ) * dist z' x) '' Metric.sphere c R) := hmem
      have hdist : dist z' x ≤ dist z x + dist z z' := by
        simpa [dist_comm z' z, add_comm] using dist_triangle z' z x
      have hn := Nat.cast_nonneg (α := ℝ) n
      have hmul : (n : ℝ) * dist z' x ≤ (n : ℝ) * dist z x + (n : ℝ) * dist z z' := by
        nlinarith [mul_le_mul_of_nonneg_left hdist hn]
      linarith [hmem', hmul]
  have h2 : upperEnvelope c R u n z' ≤ upperEnvelope c R u n z + (n : ℝ) * dist z z' := by
    have h := h1
    -- same argument with z and z' exchanged, using symmetry of distance
    unfold upperEnvelope at h ⊢
    apply csSup_le
    · obtain ⟨x0, hx0⟩ := (NormedSpace.sphere_nonempty (E := ℂ) (x := c) (r := R)).mpr hR.le
      exact ⟨u x0 - (n : ℝ) * dist z' x0, x0, hx0, rfl⟩
    · rintro y ⟨x, hx, rfl⟩
      have hmem : u x - (n : ℝ) * dist z x ≤ upperEnvelope c R u n z :=
        le_csSup (bddAbove_upperEnvelope_image hu_bdd n z) ⟨x, hx, rfl⟩
      have hmem' : u x - (n : ℝ) * dist z x ≤
          sSup ((fun x : ℂ => u x - (n : ℝ) * dist z x) '' Metric.sphere c R) := hmem
      have hdist : dist z x ≤ dist z' x + dist z z' := by
        simpa [dist_comm z z', add_comm] using dist_triangle z z' x
      have hn := Nat.cast_nonneg (α := ℝ) n
      have hmul : (n : ℝ) * dist z x ≤ (n : ℝ) * dist z' x + (n : ℝ) * dist z z' := by
        nlinarith [mul_le_mul_of_nonneg_left hdist hn]
      linarith [hmem', hmul]
  rw [Real.dist_eq]
  have hn := Nat.cast_nonneg (α := ℝ) n
  rw [abs_le]
  constructor <;> linarith

lemma upperEnvelope_continuous {c : ℂ} {R : ℝ} {u : ℂ → ℝ}
    (hR : 0 < R) (hu_bdd : BddAbove (u '' Metric.sphere c R)) (n : ℕ) :
    Continuous (upperEnvelope c R u n) := by
  rw [Metric.continuous_iff]
  intro z ε hε
  refine ⟨ε / ((n : ℝ) + 1), div_pos hε (by positivity), ?_⟩
  intro z' hz'
  have hdist := upperEnvelope_dist_le (u := u) hR hu_bdd n z z'
  have hle : (n : ℝ) * dist z z' ≤ ((n : ℝ) + 1) * dist z z' := by
    have hd : 0 ≤ dist z z' := dist_nonneg
    nlinarith
  have hz'' : dist z z' < ε / ((n : ℝ) + 1) := by
    simpa [dist_comm] using hz'
  have hlt : ((n : ℝ) + 1) * dist z z' < ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1)) := by
    apply mul_lt_mul_of_pos_left hz'' (by positivity)
  have heq : ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1)) = ε := by
    field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
  have hfin : dist (upperEnvelope c R u n z) (upperEnvelope c R u n z') < ε := by
    have hle2 := hdist
    calc
      dist (upperEnvelope c R u n z) (upperEnvelope c R u n z')
          ≤ (n : ℝ) * dist z z' := hle2
      _ ≤ ((n : ℝ) + 1) * dist z z' := hle
      _ < ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1)) := hlt
      _ = ε := heq
  simpa [dist_comm] using hfin

lemma upperEnvelope_tendsto {c : ℂ} {R : ℝ} {u : ℂ → ℝ}
    (hR : 0 < R) (hu_usc : UpperSemicontinuousOn u (Metric.sphere c R))
    (hu_bdd : BddAbove (u '' Metric.sphere c R)) {z : ℂ}
    (hz : z ∈ Metric.sphere c R) :
    Tendsto (fun n : ℕ => upperEnvelope c R u n z) atTop (nhds (u z)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards with n
    exact lt_of_lt_of_le ha (le_upperEnvelope hu_bdd hz)
  · intro b hb
    have hη : 0 < (b - u z) / 2 := by linarith
    have hu_event : ∀ᶠ x in nhdsWithin z (Metric.sphere c R),
        u x < u z + (b - u z) / 4 := by
      have h := (upperSemicontinuousWithinAt_iff.mp (hu_usc z hz))
        (u z + (b - u z) / 4) (by linarith)
      exact h
    rcases Metric.mem_nhdsWithin_iff.mp hu_event with ⟨δ, hδ, hball⟩
    rcases hu_bdd with ⟨C, hC⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ((C - u z) / δ)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hNmul : C - u z < (N : ℝ) * δ := by
      exact (div_lt_iff₀ hδ).mp hN
    have hnmul : C - u z < (n : ℝ) * δ := by
      have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have := mul_le_mul_of_nonneg_right hNn hδ.le
      linarith
    have hle : upperEnvelope c R u n z ≤ u z + (b - u z) / 2 := by
      unfold upperEnvelope
      apply csSup_le
      · obtain ⟨x0, hx0⟩ := (NormedSpace.sphere_nonempty (E := ℂ) (x := c) (r := R)).mpr hR.le
        exact ⟨u x0 - (n : ℝ) * dist z x0, x0, hx0, rfl⟩
      · rintro y ⟨x, hx, rfl⟩
        by_cases hnear : dist z x < δ
        · have hux : u x < u z + (b - u z) / 4 := by
            exact hball ⟨by simpa [Metric.mem_ball, dist_comm] using hnear, hx⟩
          have hterm : 0 ≤ (n : ℝ) * dist z x :=
            mul_nonneg (Nat.cast_nonneg n) dist_nonneg
          linarith
        · have hfar : δ ≤ dist z x := le_of_not_gt hnear
          have hCx : u x ≤ C := hC ⟨x, hx, rfl⟩
          have hmul : (n : ℝ) * δ ≤ (n : ℝ) * dist z x :=
            mul_le_mul_of_nonneg_left hfar (Nat.cast_nonneg n)
          linarith
    linarith

lemma exists_upperEnvelope_le_of_continuousOn_majorant {c : ℂ} {R : ℝ} {u g : ℂ → ℝ}
    (hR : 0 < R) (hg : ContinuousOn g (Metric.closedBall c R))
    (hg_major : ∀ z ∈ Metric.sphere c R, u z ≤ g z) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ Metric.sphere c R,
      upperEnvelope c R u n z ≤ g z + ε := by
  have hg_sphere : ContinuousOn g (Metric.sphere c R) :=
    hg.mono Metric.sphere_subset_closedBall
  obtain ⟨Cg, hCg⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn hg_sphere
  have hCg_nonneg : 0 ≤ Cg := by
    obtain ⟨x0, hx0⟩ := (NormedSpace.sphere_nonempty (E := ℂ) (x := c) (r := R)).mpr hR.le
    exact (norm_nonneg (g x0)).trans (hCg x0 hx0)
  have hunif : UniformContinuousOn g (Metric.sphere c R) :=
    (isCompact_sphere c R).uniformContinuousOn_of_continuous hg_sphere
  obtain ⟨δ, hδ, hδunif⟩ := Metric.uniformContinuousOn_iff_le.mp hunif (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * Cg) / δ)
  refine ⟨N, ?_⟩
  intro n hn z hz
  have hNmul : 2 * Cg < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  have hnmul : 2 * Cg ≤ (n : ℝ) * δ := by
    have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have := mul_le_mul_of_nonneg_right hNn hδ.le
    linarith
  have hgz_bound : |g z| ≤ Cg := by
    have := hCg z hz
    simpa [Real.norm_eq_abs] using this
  unfold upperEnvelope
  apply csSup_le
  · obtain ⟨x0, hx0⟩ := (NormedSpace.sphere_nonempty (E := ℂ) (x := c) (r := R)).mpr hR.le
    exact ⟨u x0 - (n : ℝ) * dist z x0, x0, hx0, rfl⟩
  · rintro y ⟨x, hx, rfl⟩
    by_cases hnear : dist z x < δ
    · have hdist_g : dist (g x) (g z) ≤ ε / 2 := by
        apply hδunif x hx z hz
        exact le_of_lt (by simpa [dist_comm] using hnear)
      have hgx : g x ≤ g z + ε / 2 := by
        have habs : |g x - g z| ≤ ε / 2 := by simpa [Real.dist_eq] using hdist_g
        linarith [le_abs_self (g x - g z)]
      have hux : u x ≤ g x := hg_major x hx
      have hterm : 0 ≤ (n : ℝ) * dist z x :=
        mul_nonneg (Nat.cast_nonneg n) dist_nonneg
      linarith
    · have hfar : δ ≤ dist z x := le_of_not_gt hnear
      have hgx_bound : |g x| ≤ Cg := by
        have := hCg x hx
        simpa [Real.norm_eq_abs] using this
      have hux : u x ≤ g x := hg_major x hx
      have hgx_le : g x ≤ Cg := (abs_le.mp hgx_bound).2
      have hgz_ge : -Cg ≤ g z := (abs_le.mp hgz_bound).1
      have hmul : (n : ℝ) * δ ≤ (n : ℝ) * dist z x :=
        mul_le_mul_of_nonneg_left hfar (Nat.cast_nonneg n)
      linarith

/-! ## Poisson integral for upper semicontinuous boundary data -/

private lemma continuousOn_poissonKernel_sphere {c w : ℂ} {R : ℝ} (hR : 0 < R)
    (hw : w ∈ Metric.ball c R) :
    ContinuousOn (fun z : ℂ => poissonKernel c w z) (Metric.sphere c R) := by
  have hw_not : w ∉ Metric.sphere c |R| := by
    rw [abs_of_pos hR]
    intro hmem
    have h1 : dist w c = R := hmem
    have h2 : dist w c < R := Metric.mem_ball.mp hw
    linarith
  have hcont := continuousOn_herglotzRieszKernel_sphere (c := c) (w := w) (R := R) hw_not
  have hcont' : ContinuousOn (fun z : ℂ => herglotzRieszKernel c w z) (Metric.sphere c R) := by
    simpa [abs_of_pos hR] using hcont
  have hcomp : ContinuousOn (fun z : ℂ => (herglotzRieszKernel c w z).re)
      (Metric.sphere c R) :=
    Complex.continuous_re.comp_continuousOn hcont'
  simpa [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_def] using hcomp

lemma diskPoissonIntegral_mono {c : ℂ} {R : ℝ} {f g : ℂ → ℝ}
    (hR : 0 < R) (hf : ContinuousOn f (Metric.sphere c R))
    (hg : ContinuousOn g (Metric.sphere c R))
    (hfg : ∀ z ∈ Metric.sphere c R, f z ≤ g z) {w : ℂ} (hw : w ∈ Metric.ball c R) :
    diskPoissonIntegral c R f w ≤ diskPoissonIntegral c R g w := by
  unfold diskPoissonIntegral
  apply Real.circleAverage_mono
  · exact ((continuousOn_poissonKernel_sphere hR hw).mul hf).circleIntegrable hR.le
  · exact ((continuousOn_poissonKernel_sphere hR hw).mul hg).circleIntegrable hR.le
  · intro z hz
    have hz' : z ∈ Metric.sphere c R := by simpa [abs_of_pos hR] using hz
    exact mul_le_mul_of_nonneg_left (hfg z hz') (poissonKernel_nonneg_on_sphere hR hw hz')

lemma diskPoissonIntegral_add_const {c : ℂ} {R : ℝ} (hR : 0 < R)
    {g : ℂ → ℝ} (hg : ContinuousOn g (Metric.sphere c R)) (a : ℝ)
    {w : ℂ} (hw : w ∈ Metric.ball c R) :
    diskPoissonIntegral c R (fun z => g z + a) w =
      diskPoissonIntegral c R g w + a := by
  unfold diskPoissonIntegral
  have hker : ContinuousOn (fun z : ℂ => poissonKernel c w z) (Metric.sphere c R) :=
    continuousOn_poissonKernel_sphere hR hw
  have hI1 : CircleIntegrable (fun z : ℂ => poissonKernel c w z * g z) c R :=
    (hker.mul hg).circleIntegrable hR.le
  have hI2 : CircleIntegrable (fun z : ℂ => poissonKernel c w z * a) c R :=
    (hker.mul continuousOn_const).circleIntegrable hR.le
  have hfun : (fun z : ℂ => poissonKernel c w z * (g z + a)) =
      fun z : ℂ => poissonKernel c w z * g z + poissonKernel c w z * a := by
    funext z
    simp [mul_add]
  rw [hfun, Real.circleAverage_fun_add hI1 hI2]
  have hconst : Real.circleAverage (fun z : ℂ => poissonKernel c w z * a) c R = a := by
    have hpull : (fun z : ℂ => poissonKernel c w z * a) =
        (fun z : ℂ => a * poissonKernel c w z) := by
      funext z
      ring
    rw [hpull]
    have hsm := Real.circleAverage_fun_smul (a := a)
      (f := fun z : ℂ => poissonKernel c w z) (c := c) (R := R)
    have hker_avg : Real.circleAverage (fun z : ℂ => poissonKernel c w z) c R = 1 := by
      have hc := diskPoissonIntegral_const (c := c) (R := R) hR 1 hw
      simpa [diskPoissonIntegral] using hc
    simpa [smul_eq_mul, hker_avg] using hsm
  rw [hconst]

/-- The Poisson integral of upper semicontinuous boundary data on `sphere c R`, defined as
the infimum of the Poisson integrals of continuous majorants on the closed disk. -/
noncomputable def diskPoissonIntegralUSC (c : ℂ) (R : ℝ) (u : ℂ → ℝ) (w : ℂ) : ℝ :=
  sInf { y : ℝ | ∃ f : ℂ → ℝ, ContinuousOn f (Metric.closedBall c R) ∧
      (∀ z ∈ Metric.sphere c R, u z ≤ f z) ∧ y = diskPoissonIntegral c R f w }

lemma exists_continuousOn_majorant {c : ℂ} {R : ℝ} {u : ℂ → ℝ}
    (hu_bdd : BddAbove (u '' Metric.sphere c R)) :
    ∃ f : ℂ → ℝ, ContinuousOn f (Metric.closedBall c R) ∧
      ∀ z ∈ Metric.sphere c R, u z ≤ f z := by
  rcases hu_bdd with ⟨C, hC⟩
  refine ⟨fun _ => C, continuousOn_const, ?_⟩
  intro z hz
  exact hC ⟨z, hz, rfl⟩

lemma le_diskPoissonIntegralUSC {U : Set ℂ} {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hball : Metric.closedBall c R ⊆ U)
    (hu : SubharmonicOnPlanar U u) {w : ℂ} (hw : w ∈ Metric.ball c R) :
    u w ≤ diskPoissonIntegralUSC c R u w := by
  have hu_usc_sphere : UpperSemicontinuousOn u (Metric.sphere c R) :=
    hu.1.mono (Metric.sphere_subset_closedBall.trans hball)
  have hu_bdd : BddAbove (u '' Metric.sphere c R) :=
    hu_usc_sphere.bddAbove_of_isCompact (isCompact_sphere c R)
  have hne : { y : ℝ | ∃ f : ℂ → ℝ, ContinuousOn f (Metric.closedBall c R) ∧
      (∀ z ∈ Metric.sphere c R, u z ≤ f z) ∧ y = diskPoissonIntegral c R f w }.Nonempty := by
    obtain ⟨f, hfc, hfm⟩ := exists_continuousOn_majorant hu_bdd
    exact ⟨diskPoissonIntegral c R f w, f, hfc, hfm, rfl⟩
  unfold diskPoissonIntegralUSC
  apply le_csInf hne
  rintro y ⟨f, hfc, hfm, rfl⟩
  exact subharmonic_le_diskPoissonIntegral hR hU hball hu hfc hfm hw

lemma diskPoissonIntegralUSC_le_of_continuousOn_majorant
    {U : Set ℂ} {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hball : Metric.closedBall c R ⊆ U)
    (hu : SubharmonicOnPlanar U u)
    {f : ℂ → ℝ} (hfc : ContinuousOn f (Metric.closedBall c R))
    (hfm : ∀ z ∈ Metric.sphere c R, u z ≤ f z) {w : ℂ} (hw : w ∈ Metric.ball c R) :
    diskPoissonIntegralUSC c R u w ≤ diskPoissonIntegral c R f w := by
  let S : Set ℝ := { y : ℝ | ∃ g : ℂ → ℝ, ContinuousOn g (Metric.closedBall c R) ∧
      (∀ z ∈ Metric.sphere c R, u z ≤ g z) ∧ y = diskPoissonIntegral c R g w }
  have hbdd : BddBelow S := by
    refine ⟨u w, ?_⟩
    rintro y ⟨g, hgc, hgm, rfl⟩
    exact subharmonic_le_diskPoissonIntegral hR hU hball hu hgc hgm hw
  unfold diskPoissonIntegralUSC
  exact csInf_le hbdd ⟨f, hfc, hfm, rfl⟩

lemma diskPoissonIntegralUSC_eq_iInf_upperEnvelope
    {U : Set ℂ} {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hball : Metric.closedBall c R ⊆ U)
    (hu : SubharmonicOnPlanar U u) {w : ℂ} (hw : w ∈ Metric.ball c R) :
    diskPoissonIntegralUSC c R u w =
      ⨅ n : ℕ, diskPoissonIntegral c R (upperEnvelope c R u n) w := by
  have hu_usc_sphere : UpperSemicontinuousOn u (Metric.sphere c R) :=
    hu.1.mono (Metric.sphere_subset_closedBall.trans hball)
  have hu_bdd : BddAbove (u '' Metric.sphere c R) :=
    hu_usc_sphere.bddAbove_of_isCompact (isCompact_sphere c R)
  let P : ℝ := diskPoissonIntegralUSC c R u w
  let Pn : ℕ → ℝ := fun n => diskPoissonIntegral c R (upperEnvelope c R u n) w
  have hP_le (n : ℕ) : P ≤ Pn n := by
    exact diskPoissonIntegralUSC_le_of_continuousOn_majorant (c := c) (R := R)
      (u := u) (w := w) hR hU hball hu
      (upperEnvelope_continuous hR hu_bdd n).continuousOn
      (fun z hz => le_upperEnvelope hu_bdd hz) hw
  have hP_le_iInf : P ≤ ⨅ n : ℕ, Pn n := by
    apply le_ciInf
    intro n
    exact hP_le n
  have hbdd_range : BddBelow (Set.range Pn) := by
    refine ⟨P, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hP_le n
  have hiInf_le_P : (⨅ n : ℕ, Pn n) ≤ P := by
    have hne : { y : ℝ | ∃ f : ℂ → ℝ, ContinuousOn f (Metric.closedBall c R) ∧
        (∀ z ∈ Metric.sphere c R, u z ≤ f z) ∧ y = diskPoissonIntegral c R f w }.Nonempty := by
      obtain ⟨f, hfc, hfm⟩ := exists_continuousOn_majorant hu_bdd
      exact ⟨diskPoissonIntegral c R f w, f, hfc, hfm, rfl⟩
    dsimp only [P]
    unfold diskPoissonIntegralUSC
    apply le_csInf hne
    rintro y ⟨g, hgc, hgm, rfl⟩
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨N, hN⟩ := exists_upperEnvelope_le_of_continuousOn_majorant
      (c := c) (R := R) (u := u) (g := g) hR hgc hgm hε
    have hleN : (⨅ n : ℕ, Pn n) ≤ Pn N := ciInf_le hbdd_range N
    have hPN : Pn N ≤ diskPoissonIntegral c R g w + ε := by
      have hg_sphere : ContinuousOn g (Metric.sphere c R) :=
        hgc.mono Metric.sphere_subset_closedBall
      have hfn_cont : ContinuousOn (upperEnvelope c R u N) (Metric.sphere c R) :=
        (upperEnvelope_continuous hR hu_bdd N).continuousOn
      have hle_sphere : ∀ z ∈ Metric.sphere c R,
          upperEnvelope c R u N z ≤ g z + ε := hN N le_rfl
      have hmono := diskPoissonIntegral_mono (c := c) (R := R)
        (f := upperEnvelope c R u N) (g := fun z => g z + ε) hR hfn_cont
        (hg_sphere.add continuousOn_const) hle_sphere hw
      have hadd := diskPoissonIntegral_add_const (c := c) (R := R) hR hg_sphere ε hw
      rw [hadd] at hmono
      exact hmono
    linarith
  exact le_antisymm hP_le_iInf hiInf_le_P

lemma diskPoissonIntegralUSC_eq_of_continuousOn
    {U : Set ℂ} {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hball : Metric.closedBall c R ⊆ U)
    (hu : SubharmonicOnPlanar U u)
    {f : ℂ → ℝ} (hf_cont : ContinuousOn f (Metric.closedBall c R))
    (huf : ∀ z ∈ Metric.sphere c R, u z = f z) {w : ℂ} (hw : w ∈ Metric.ball c R) :
    diskPoissonIntegralUSC c R u w = diskPoissonIntegral c R f w := by
  have hfm : ∀ z ∈ Metric.sphere c R, u z ≤ f z := by
    intro z hz
    exact le_of_eq (huf z hz)
  have hP_le : diskPoissonIntegralUSC c R u w ≤ diskPoissonIntegral c R f w :=
    diskPoissonIntegralUSC_le_of_continuousOn_majorant hR hU hball hu hf_cont hfm hw
  have hf_sphere : ContinuousOn f (Metric.sphere c R) :=
    hf_cont.mono Metric.sphere_subset_closedBall
  have hne : { y : ℝ | ∃ g : ℂ → ℝ, ContinuousOn g (Metric.closedBall c R) ∧
      (∀ z ∈ Metric.sphere c R, u z ≤ g z) ∧ y = diskPoissonIntegral c R g w }.Nonempty := by
    exact ⟨diskPoissonIntegral c R f w, f, hf_cont, hfm, rfl⟩
  have hf_le : diskPoissonIntegral c R f w ≤ diskPoissonIntegralUSC c R u w := by
    unfold diskPoissonIntegralUSC
    apply le_csInf hne
    rintro y ⟨g, hgc, hgm, rfl⟩
    apply diskPoissonIntegral_mono (c := c) (R := R) (w := w) hR hf_sphere
      (hgc.mono Metric.sphere_subset_closedBall)
    · intro z hz
      rw [← huf z hz]
      exact hgm z hz
    · exact hw
  exact le_antisymm hP_le hf_le


lemma harmonicOnNhd_diskPoissonIntegralUSC
    {U : Set ℂ} {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hball : Metric.closedBall c R ⊆ U)
    (hu : SubharmonicOnPlanar U u) :
    InnerProductSpace.HarmonicOnNhd (diskPoissonIntegralUSC c R u) (Metric.ball c R) := by
  have hu_usc_sphere : UpperSemicontinuousOn u (Metric.sphere c R) :=
    hu.1.mono (Metric.sphere_subset_closedBall.trans hball)
  have hu_bdd : BddAbove (u '' Metric.sphere c R) :=
    hu_usc_sphere.bddAbove_of_isCompact (isCompact_sphere c R)
  let fn : ℕ → ℂ → ℝ := fun n => upperEnvelope c R u n
  let Fn : ℕ → ℂ → ℝ := fun n w => diskPoissonIntegral c R (fn n) w
  let P : ℂ → ℝ := fun w => diskPoissonIntegralUSC c R u w
  have hP_eq (w : ℂ) (hw : w ∈ Metric.ball c R) :
      P w = ⨅ n : ℕ, Fn n w :=
    diskPoissonIntegralUSC_eq_iInf_upperEnvelope hR hU hball hu hw
  have hP_le_Fn : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball c R → P w ≤ Fn n w := by
    intro n w hw
    exact diskPoissonIntegralUSC_le_of_continuousOn_majorant (c := c) (R := R)
      (u := u) (w := w) hR hU hball hu
      (upperEnvelope_continuous hR hu_bdd n).continuousOn
      (fun z hz => le_upperEnvelope hu_bdd hz) hw
  have hanti_on : ∀ {n m : ℕ}, n ≤ m → ∀ w ∈ Metric.ball c R, Fn m w ≤ Fn n w := by
    intro n m hnm w hw
    apply diskPoissonIntegral_mono (c := c) (R := R) (w := w) hR
    · exact (upperEnvelope_continuous hR hu_bdd m).continuousOn
    · exact (upperEnvelope_continuous hR hu_bdd n).continuousOn
    · intro z hz
      exact upperEnvelope_antitone hR hu_bdd hnm z
    · exact hw
  have hFn_tendsto : ∀ (w : ℂ), w ∈ Metric.ball c R →
      Tendsto (fun n : ℕ => Fn n w) atTop (nhds (P w)) := by
    intro w hw
    have hanti : Antitone (fun n : ℕ => Fn n w) := by
      intro n m hnm
      exact hanti_on hnm w hw
    have hbdd_range : BddBelow (Set.range (fun n : ℕ => Fn n w)) := by
      refine ⟨P w, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact hP_le_Fn n w hw
    have ht := tendsto_atTop_ciInf hanti hbdd_range
    rw [hP_eq w hw]
    exact ht
  have hFn_harm : ∀ n : ℕ, InnerProductSpace.HarmonicOnNhd (Fn n) (Metric.ball c R) := by
    intro n
    exact harmonicOnNhd_diskPoissonIntegral hR
      (upperEnvelope_continuous hR hu_bdd n).continuousOn
  have hloc : TendstoLocallyUniformlyOn Fn P atTop (Metric.ball c R) := by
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
        let R' : ℝ := (ρ + R) / 2
        have hR'pos : 0 < R' := by dsimp [R']; linarith
        have hR'lt : R' < R := by dsimp [R']; linarith
        have hρR' : ρ < R' := by dsimp [R']; linarith
        let C : ℝ := (R' + ρ) / (R' - ρ)
        have hden : 0 < R' - ρ := by linarith
        have hCpos : 0 < C := by
          have hnum : 0 < R' + ρ := by linarith
          exact div_pos hnum hden
        have hKsubR' : K ⊆ Metric.ball c R' := by
          intro w hwK
          rw [Metric.mem_ball]
          have hle : dist w c ≤ ρ := by
            have h := (isMaxOn_iff.mp hxmax) w hwK
            simpa [ρ] using h
          dsimp [R']
          linarith
        have hKsubR : K ⊆ Metric.ball c R := hKsub
        have hgap_le : ∀ {n m : ℕ}, n ≤ m → ∀ w : ℂ, dist c w ≤ ρ →
            Fn n w - Fn m w ≤ C * (Fn n c - Fn m c) := by
          intro n m hnm w hwrho
          have hw : w ∈ Metric.ball c R' := by
            rw [Metric.mem_ball]
            have hwc : dist w c ≤ ρ := by simpa [dist_comm] using hwrho
            linarith
          have hharm_diff : InnerProductSpace.HarmonicOnNhd
              (fun z => Fn n z - Fn m z) (Metric.ball c R') := by
            have h1 := (hFn_harm n).mono (Metric.ball_subset_ball hR'lt.le)
            have h2 := (hFn_harm m).mono (Metric.ball_subset_ball hR'lt.le)
            simpa [Pi.sub_def] using h1.sub h2
          have hcont_diff : ContinuousOn (fun z => Fn n z - Fn m z)
              (Metric.closedBall c R') := by
            have h1 := (hFn_harm n).continuousOn.mono (Metric.closedBall_subset_ball hR'lt)
            have h2 := (hFn_harm m).continuousOn.mono (Metric.closedBall_subset_ball hR'lt)
            simpa [Pi.sub_def] using h1.sub h2
          have hnonneg : ∀ z ∈ Metric.sphere c R', 0 ≤ Fn n z - Fn m z := by
            intro z hz
            have hzballR : z ∈ Metric.ball c R := by
              rw [Metric.mem_ball]
              have hzd : dist z c = R' := hz
              linarith
            have hle := hanti_on hnm z hzballR
            linarith
          have hh := harnack_inequality (c := c) (w := w) (R := R')
            hR'pos hw hharm_diff hcont_diff hnonneg
          have hdistcw_le : dist c w ≤ ρ := hwrho
          have hcoef_le : (R' + dist c w) / (R' - dist c w) ≤ C := by
            dsimp [C]
            rw [div_le_div_iff₀ (by linarith [hdistcw_le, hρR']) hden]
            nlinarith [hdistcw_le, hρ_nonneg, hR'pos]
          have hgc_nonneg : 0 ≤ Fn n c - Fn m c := by
            have hle := hanti_on hnm c (Metric.mem_ball_self hR)
            linarith
          have hmul := mul_le_mul_of_nonneg_right hcoef_le hgc_nonneg
          linarith [hh.2]
        have hcenter_cauchy : CauchySeq (fun n : ℕ => Fn n c) :=
          (hFn_tendsto c (Metric.mem_ball_self hR)).cauchySeq
        have hcenter_bound : ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
            dist (Fn m c) (Fn n c) < ε / (C + 1) := by
          exact (Metric.cauchySeq_iff.mp hcenter_cauchy) (ε / (C + 1)) (div_pos hε (by linarith))
        obtain ⟨N, hN⟩ := hcenter_bound
        refine ⟨N, ?_⟩
        intro m hm n hn w hwK
        have hwR' : w ∈ Metric.ball c R' := hKsubR' hwK
        have hwrho : dist c w ≤ ρ := by
          have hle : dist w c ≤ ρ := by
            have h := (isMaxOn_iff.mp hxmax) w hwK
            simpa [ρ] using h
          simpa [dist_comm] using hle
        have hcenter_diff_lt : ∀ {a b : ℕ}, a ≤ b → a ≥ N → b ≥ N →
            Fn a c - Fn b c < ε / (C + 1) := by
          intro a b hab ha hb
          have hle : Fn b c ≤ Fn a c := hanti_on hab c (Metric.mem_ball_self hR)
          have hdist_lt := hN a ha b hb
          have habs : dist (Fn a c) (Fn b c) = Fn a c - Fn b c := by
            rw [Real.dist_eq, abs_of_nonneg]
            linarith
          linarith
        have hcalc : C * (ε / (C + 1)) < ε := by
          have hpos : 0 < C + 1 := by linarith
          have hmuldiv : C * (ε / (C + 1)) = (C * ε) / (C + 1) := by ring
          rw [hmuldiv, div_lt_iff₀ hpos]
          nlinarith [hε]
        rcases le_total m n with hmn | hnm
        · have hwR : w ∈ Metric.ball c R := hKsub hwK
          have hle_w : Fn n w ≤ Fn m w := hanti_on hmn w hwR
          have hgap := hgap_le hmn w hwrho
          have hcd := hcenter_diff_lt hmn hm hn
          have hmul := mul_lt_mul_of_pos_left hcd hCpos
          have hdist_eq : dist (Fn m w) (Fn n w) = Fn m w - Fn n w := by
            rw [Real.dist_eq, abs_of_nonneg]
            linarith
          rw [hdist_eq]
          linarith
        · have hwR : w ∈ Metric.ball c R := hKsub hwK
          have hle_w : Fn m w ≤ Fn n w := hanti_on hnm w hwR
          have hgap := hgap_le hnm w hwrho
          have hcd := hcenter_diff_lt hnm hn hm
          have hmul := mul_lt_mul_of_pos_left hcd hCpos
          have hdist_eq : dist (Fn m w) (Fn n w) = Fn n w - Fn m w := by
            rw [Real.dist_eq, abs_of_nonpos]
            · ring
            · linarith
          rw [hdist_eq]
          linarith
      · refine ⟨0, ?_⟩
        intro m hm n hn w hwK
        exact (hKne ⟨w, hwK⟩).elim
    · intro w hw
      exact hFn_tendsto w (hKsub hw)
  have hFn_harm' : ∀ n : ℕ, InnerProductSpace.HarmonicOnNhd (Fn n) (Metric.ball c R) := hFn_harm
  simpa [P, Fn, fn] using
    harmonicOnNhd_of_tendstoLocallyUniformlyOn Metric.isOpen_ball hFn_harm' hloc

lemma diskPoissonIntegralUSC_eventually_lt_boundary
    {U : Set ℂ} {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hball : Metric.closedBall c R ⊆ U)
    (hu : SubharmonicOnPlanar U u) {ζ : ℂ} (hζ : ζ ∈ Metric.sphere c R)
    {b : ℝ} (hζb : u ζ < b) :
    ∀ᶠ w in nhdsWithin ζ (Metric.ball c R), diskPoissonIntegralUSC c R u w < b := by
  have hu_usc_sphere : UpperSemicontinuousOn u (Metric.sphere c R) :=
    hu.1.mono (Metric.sphere_subset_closedBall.trans hball)
  have hu_bdd : BddAbove (u '' Metric.sphere c R) :=
    hu_usc_sphere.bddAbove_of_isCompact (isCompact_sphere c R)
  have htend := upperEnvelope_tendsto (u := u) hR hu_usc_sphere hu_bdd hζ
  have hev_fn : ∀ᶠ n : ℕ in atTop, upperEnvelope c R u n ζ < b :=
    (tendsto_order.1 htend).2 b hζb
  rw [Filter.eventually_atTop] at hev_fn
  obtain ⟨N, hN⟩ := hev_fn
  have hfn_cont : ContinuousOn (upperEnvelope c R u N) (Metric.closedBall c R) :=
    (upperEnvelope_continuous hR hu_bdd N).continuousOn
  have htendP := tendsto_diskPoissonIntegral_boundary hR hζ hfn_cont
  have hev_P : ∀ᶠ w in nhdsWithin ζ (Metric.ball c R),
      diskPoissonIntegral c R (upperEnvelope c R u N) w < b :=
    (tendsto_order.1 htendP).2 b (hN N le_rfl)
  filter_upwards [hev_P, self_mem_nhdsWithin] with w hwP hwball
  have hle := diskPoissonIntegralUSC_le_of_continuousOn_majorant
    (c := c) (R := R) (u := u) (w := w) hR hU hball hu hfn_cont
    (fun z hz => le_upperEnvelope hu_bdd hz) hwball
  linarith

lemma circleIntegrable_of_ge_of_upperSemicontinuousOn {g u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    {U : Set ℂ} (hR : 0 < R)
    (hg_usc : UpperSemicontinuousOn g U)
    (hsphere : Metric.sphere c R ⊆ U)
    (huge : ∀ z, u z ≤ g z)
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
    have hgu : u (circleMap c R θ) ≤ g (circleMap c R θ) := huge _
    have hneg : -|u (circleMap c R θ)| ≤ g (circleMap c R θ) :=
      le_trans (neg_abs_le (u (circleMap c R θ))) hgu
    change ‖g (circleMap c R θ)‖ ≤ Cpos + |u (circleMap c R θ)|
    have habs : ‖g (circleMap c R θ)‖ = |g (circleMap c R θ)| := Real.norm_eq_abs _
    rw [habs, abs_le]
    constructor <;> nlinarith [abs_nonneg (u (circleMap c R θ)), hCpos_nonneg]
  exact hdom.mono_fun' hae hle

/-- The disk Poisson modification: replace `u` by its Poisson integral inside the open disk
`ball c R` and keep `u` outside. -/
noncomputable def poissonModify (c : ℂ) (R : ℝ) (u : ℂ → ℝ) : ℂ → ℝ := by
  classical
  exact fun z => if z ∈ Metric.ball c R then diskPoissonIntegralUSC c R u z else u z

lemma poissonModify_eq_diskPoissonIntegralUSC_of_mem {c : ℂ} {R : ℝ} {u : ℂ → ℝ}
    {z : ℂ} (hz : z ∈ Metric.ball c R) :
    poissonModify c R u z = diskPoissonIntegralUSC c R u z := by
  classical
  simp [poissonModify, hz]

lemma poissonModify_eq_self_of_not_mem_ball {c : ℂ} {R : ℝ} {u : ℂ → ℝ}
    {z : ℂ} (hz : z ∉ Metric.ball c R) :
    poissonModify c R u z = u z := by
  classical
  simp [poissonModify, hz]

lemma poissonModify_eq_self_on_sphere {c : ℂ} {R : ℝ} (hR : 0 < R) {u : ℂ → ℝ}
    {z : ℂ} (hz : z ∈ Metric.sphere c R) :
    poissonModify c R u z = u z := by
  apply poissonModify_eq_self_of_not_mem_ball
  intro hzball
  rw [Metric.mem_sphere] at hz
  rw [Metric.mem_ball] at hzball
  linarith

lemma le_poissonModify {U : Set ℂ} {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hball : Metric.closedBall c R ⊆ U)
    (hu : SubharmonicOnPlanar U u) (z : ℂ) :
    u z ≤ poissonModify c R u z := by
  by_cases hz : z ∈ Metric.ball c R
  · rw [poissonModify_eq_diskPoissonIntegralUSC_of_mem hz]
    exact le_diskPoissonIntegralUSC hR hU hball hu hz
  · rw [poissonModify_eq_self_of_not_mem_ball hz]

lemma poissonModify_upperSemicontinuousOn
    {U : Set ℂ} {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hball : Metric.closedBall c R ⊆ U)
    (hu : SubharmonicOnPlanar U u) :
    UpperSemicontinuousOn (poissonModify c R u) U := by
  intro z hz
  change ∀ b, poissonModify c R u z < b →
    ∀ᶠ y in nhdsWithin z U, poissonModify c R u y < b
  intro b hb
  by_cases hzball : z ∈ Metric.ball c R
  · have hP_harm := harmonicOnNhd_diskPoissonIntegralUSC hR hU hball hu
    have hP_cont : ContinuousOn (fun y => diskPoissonIntegralUSC c R u y) (Metric.ball c R) :=
      hP_harm.continuousOn
    have hP_contAt : ContinuousAt (fun y => diskPoissonIntegralUSC c R u y) z :=
      hP_cont.continuousAt (Metric.isOpen_ball.mem_nhds hzball)
    have hEq : (fun y => diskPoissonIntegralUSC c R u y) =ᶠ[𝓝 z]
        poissonModify c R u := by
      classical
      filter_upwards [Metric.isOpen_ball.mem_nhds hzball] with y hy
      simp [poissonModify, hy]
    have hcontAt : ContinuousAt (poissonModify c R u) z := hP_contAt.congr hEq
    have hcontWithin : ContinuousWithinAt (poissonModify c R u) U z :=
      hcontAt.continuousWithinAt
    exact (upperSemicontinuousWithinAt_iff.mp hcontWithin.upperSemicontinuousWithinAt) b hb
  · have hbz : poissonModify c R u z = u z := poissonModify_eq_self_of_not_mem_ball hzball
    have hb' : u z < b := by linarith
    have hu_event : ∀ᶠ y in nhdsWithin z U, u y < b :=
      (upperSemicontinuousWithinAt_iff.mp (hu.1 z hz)) b hb'
    rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hu_event with ⟨s_u, hs_u, hsub_u⟩
    have hd : R ≤ dist z c := by
      have hge : ¬ dist z c < R := by
        intro h
        exact hzball (Metric.mem_ball.mpr h)
      exact le_of_not_gt hge
    rcases lt_or_eq_of_le hd with hzdist | hzsphere_dist
    · -- z lies strictly outside the closed disk
      let δ : ℝ := (dist z c - R) / 2
      have hδpos : 0 < δ := by dsimp [δ]; linarith
      have hs : s_u ∩ Metric.ball z δ ∈ 𝓝 z :=
        Filter.inter_mem hs_u (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδpos))
      filter_upwards [mem_nhdsWithin_of_mem_nhds hs, self_mem_nhdsWithin] with y hy hyU
      have hyballz : y ∈ Metric.ball z δ := hy.2
      have hynotball : y ∉ Metric.ball c R := by
        intro hyball
        have hdist_yz : dist y z < δ := Metric.mem_ball.mp hyballz
        have hdist_yc : dist y c < R := Metric.mem_ball.mp hyball
        have htri : dist z c ≤ dist z y + dist y c := dist_triangle z y c
        have hdist_zy : dist z y = dist y z := dist_comm z y
        dsimp [δ] at hdist_yz
        linarith
      have hgy : poissonModify c R u y = u y :=
        poissonModify_eq_self_of_not_mem_ball hynotball
      have hlt : u y < b := hsub_u ⟨hy.1, hyU⟩
      linarith
    · -- z lies on the boundary sphere
      have hζ : z ∈ Metric.sphere c R := by
        rw [Metric.mem_sphere]
        have hd' : dist z c = R := hzsphere_dist.symm
        simpa [dist_eq_norm] using hd' 
      have hP_event : ∀ᶠ y in nhdsWithin z (Metric.ball c R),
          diskPoissonIntegralUSC c R u y < b :=
        diskPoissonIntegralUSC_eventually_lt_boundary hR hU hball hu hζ hb'
      rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hP_event with ⟨s_P, hs_P, hsub_P⟩
      have hs : s_u ∩ s_P ∈ 𝓝 z := Filter.inter_mem hs_u hs_P
      filter_upwards [mem_nhdsWithin_of_mem_nhds hs, self_mem_nhdsWithin] with y hy hyU
      by_cases hyball : y ∈ Metric.ball c R
      · have hgy : poissonModify c R u y = diskPoissonIntegralUSC c R u y :=
          poissonModify_eq_diskPoissonIntegralUSC_of_mem hyball
        have hlt : diskPoissonIntegralUSC c R u y < b := hsub_P ⟨hy.2, hyball⟩
        linarith
      · have hgy : poissonModify c R u y = u y :=
          poissonModify_eq_self_of_not_mem_ball hyball
        have hlt : u y < b := hsub_u ⟨hy.1, hyU⟩
        linarith

private lemma circleIntegrable_congr_on_sphere {f g : ℂ → ℝ} {c : ℂ} {r : ℝ}
    (hfg : ∀ z ∈ Metric.sphere c |r|, f z = g z)
    (hf : CircleIntegrable f c r) : CircleIntegrable g c r := by
  apply hf.congr_codiscreteWithin
  have hsphere_mem :
      Metric.sphere c |r| ∈ Filter.codiscreteWithin (Metric.sphere c |r|) := by
    rw [mem_codiscreteWithin]
    intro x _
    simp
  exact Filter.mem_of_superset hsphere_mem hfg

lemma poissonModify_harmonicOnNhd_ball
    {U : Set ℂ} {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hball : Metric.closedBall c R ⊆ U)
    (hu : SubharmonicOnPlanar U u) :
    InnerProductSpace.HarmonicOnNhd (poissonModify c R u) (Metric.ball c R) := by
  intro z hz
  have hP := harmonicOnNhd_diskPoissonIntegralUSC (u := u) hR hU hball hu z hz
  have heq : (poissonModify c R u) =ᶠ[𝓝 z]
      (fun y => diskPoissonIntegralUSC c R u y) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
    exact poissonModify_eq_diskPoissonIntegralUSC_of_mem hy
  exact (InnerProductSpace.harmonicAt_congr_nhds heq).mpr hP

lemma poissonModify_subharmonicOnPlanar {U : Set ℂ} {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hball : Metric.closedBall c R ⊆ U)
    (hu : SubharmonicOnPlanar U u) :
    SubharmonicOnPlanar U (poissonModify c R u) := by
  constructor
  · exact poissonModify_upperSemicontinuousOn hR hU hball hu
  · intro z hz
    have hv_usc := poissonModify_upperSemicontinuousOn hR hU hball hu
    have hv_harm := poissonModify_harmonicOnNhd_ball hR hU hball hu
    have hballU : Metric.ball c R ⊆ U := Metric.ball_subset_closedBall.trans hball
    have hle := le_poissonModify (c := c) (R := R) (U := U) (u := u) hR hU hball hu
    by_cases hzball : z ∈ Metric.ball c R
    · -- inside the open ball: the modification is harmonic
      obtain ⟨Ru, hRu, hballRu, _⟩ := hu.2 z (hballU hzball)
      let δ : ℝ := R - dist z c
      have hδ : 0 < δ := by
        have hlt : dist z c < R := Metric.mem_ball.mp hzball
        dsimp [δ]
        linarith
      refine ⟨min Ru (δ / 2), lt_min hRu (half_pos hδ), ?_, ?_⟩
      · intro y hy
        exact hballRu ((Metric.closedBall_subset_closedBall (min_le_left _ _)) hy)
      · intro r hr hrR
        have hrδ : r ≤ δ / 2 := le_trans hrR (min_le_right _ _)
        have hcl_ball : Metric.closedBall z r ⊆ Metric.ball c R := by
          intro y hy
          rw [Metric.mem_ball]
          have hyz : dist y z ≤ r := Metric.mem_closedBall.mp hy
          have htri : dist y c ≤ dist y z + dist z c := dist_triangle y z c
          have hlt : dist z c < R := Metric.mem_ball.mp hzball
          dsimp [δ] at hrδ
          linarith
        have hH : InnerProductSpace.HarmonicOnNhd (poissonModify c R u)
            (Metric.closedBall z |r|) := by
          have h : Metric.closedBall z |r| ⊆ Metric.ball c R := by
            simpa [abs_of_pos hr] using hcl_ball
          exact hv_harm.mono h
        have hcont_sphere : ContinuousOn (poissonModify c R u) (Metric.sphere z r) :=
          hv_harm.continuousOn.mono (Metric.sphere_subset_closedBall.trans hcl_ball)
        have hInt : CircleIntegrable (poissonModify c R u) z r :=
          hcont_sphere.circleIntegrable hr.le
        refine ⟨hInt, ?_⟩
        have hcirc : Real.circleAverage (poissonModify c R u) z r =
            poissonModify c R u z := by
          have h := InnerProductSpace.HarmonicOnNhd.circleAverage_eq hH
          simpa using h
        exact le_of_eq hcirc.symm
    · by_cases hzclosed : z ∈ Metric.closedBall c R
      · -- on the boundary sphere
        have hzsphere : z ∈ Metric.sphere c R := by
          rw [Metric.mem_sphere]
          have hle : dist z c ≤ R := Metric.mem_closedBall.mp hzclosed
          have hnot : ¬ dist z c < R := by
            intro hlt
            exact hzball (Metric.mem_ball.mpr hlt)
          linarith
        obtain ⟨Ru, hRu, hballRu, hcu⟩ :=
          hu.2 z (hball (Metric.sphere_subset_closedBall hzsphere))
        refine ⟨Ru, hRu, hballRu, ?_⟩
        intro r hr hrR
        obtain ⟨hIntU, hineqU⟩ := hcu r hr hrR
        have hsphereU : Metric.sphere z r ⊆ U :=
          (Metric.sphere_subset_closedBall).trans
            ((Metric.closedBall_subset_closedBall hrR).trans hballRu)
        have hIntV : CircleIntegrable (poissonModify c R u) z r :=
          circleIntegrable_of_ge_of_upperSemicontinuousOn hr hv_usc hsphereU hle hIntU
        refine ⟨hIntV, ?_⟩
        have hzself : poissonModify c R u z = u z :=
          poissonModify_eq_self_on_sphere hR hzsphere
        have havg : Real.circleAverage u z r ≤
            Real.circleAverage (poissonModify c R u) z r :=
          Real.circleAverage_mono hIntU hIntV (fun x _ => hle x)
        rw [hzself]
        exact le_trans hineqU havg
      · -- strictly outside the closed ball
        have hdist : R < dist z c := by
          have hle : ¬ dist z c ≤ R := fun hcl =>
            hzclosed (Metric.mem_closedBall.mpr hcl)
          linarith
        obtain ⟨Ru, hRu, hballRu, hcu⟩ := hu.2 z hz
        let δ : ℝ := (dist z c - R) / 2
        have hδ : 0 < δ := by
          dsimp [δ]
          linarith
        refine ⟨min Ru δ, lt_min hRu hδ, ?_, ?_⟩
        · intro y hy
          exact hballRu ((Metric.closedBall_subset_closedBall (min_le_left _ _)) hy)
        · intro r hr hrR
          have hrRu : r ≤ Ru := le_trans hrR (min_le_left _ _)
          have hrδ : r ≤ δ := le_trans hrR (min_le_right _ _)
          obtain ⟨hIntU, hineqU⟩ := hcu r hr hrRu
          have hdisj : ∀ y ∈ Metric.sphere z r,
              poissonModify c R u y = u y := by
            intro y hy
            apply poissonModify_eq_self_of_not_mem_ball
            intro hyball
            have hyz : dist y z = r := Metric.mem_sphere.mp hy
            have hyc : dist y c < R := Metric.mem_ball.mp hyball
            have htri : dist z c ≤ dist z y + dist y c := dist_triangle z y c
            have hzy : dist z y = r := by simpa [dist_comm] using hyz
            dsimp [δ] at hrδ
            linarith
          have hIntV : CircleIntegrable (poissonModify c R u) z r := by
            apply circleIntegrable_congr_on_sphere (f := u)
              (g := poissonModify c R u) ?_ hIntU
            intro y hy
            have hy' : y ∈ Metric.sphere z r := by
              simpa [abs_of_pos hr] using hy
            exact (hdisj y hy').symm
          refine ⟨hIntV, ?_⟩
          have hzself : poissonModify c R u z = u z :=
            poissonModify_eq_self_of_not_mem_ball hzball
          have havgEq : Real.circleAverage (poissonModify c R u) z r =
              Real.circleAverage u z r := by
            apply Real.circleAverage_congr_sphere
            intro y hy
            have hy' : y ∈ Metric.sphere z r := by
              simpa [abs_of_pos hr] using hy
            exact hdisj y hy'
          rw [hzself, havgEq]
          exact hineqU

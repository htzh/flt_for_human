/-
# Green functions on a complex manifold

This module starts the Green-function layer used by the uniformization programme.  It
follows the sign/support convention of `Uniformization.md` §1.5/§6.1:

* `GreenFamily Ω p₀ r₀` is a family of subharmonic functions `u : X → ℝ` which are
  `≤ 0` on `Ω \ {p₀}`, vanish outside `Ω`, and have a logarithmic pole at `p₀` on the
  canonical coordinate disk of radius `r₀`;
* `greenFunction Ω p₀ r₀ = - sSup {u p | u ∈ GreenFamily Ω p₀ r₀}`.

The fixed radius `r₀` is part of the data because the pole bound is stated on a fixed
canonical chart disk; for comparison with the existential formulation in the notes,
see the shrinking lemmas below.
-/

import Reserve.RiemannSurface.Perron
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.OpenMapping

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false

open scoped Topology Manifold ContDiff
open Filter Complex Metric Real Set
open MeasureTheory

noncomputable section

namespace RiemannSurface

open RiemannSurface.DiskPoisson

/-! ## Chart-compatible subharmonicity under `max` -/

lemma SubharmonicOnCharts.max {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : Set X} {u v : X → ℝ} (hu : SubharmonicOnCharts U u)
    (hv : SubharmonicOnCharts U v) :
    SubharmonicOnCharts U (fun p => Max.max (u p) (v p)) := by
  constructor
  · exact hu.1.sup hv.1
  · intro p hp R hR hclosed hsub
    have h1 : SubharmonicOnPlanar (Metric.ball (extChartAt 𝓘(ℂ) p p) R)
        (fun w => u ((extChartAt 𝓘(ℂ) p).symm w)) :=
      hu.2 p hp R hR hclosed hsub
    have h2 : SubharmonicOnPlanar (Metric.ball (extChartAt 𝓘(ℂ) p p) R)
        (fun w => v ((extChartAt 𝓘(ℂ) p).symm w)) :=
      hv.2 p hp R hR hclosed hsub
    exact SubharmonicOnPlanar.max h1 h2

/-! ## Boundary maximum principle for planar subharmonic functions -/

/-- If a subharmonic function on an open bounded set `D ⊆ ℂ` is upper semicontinuous on
`closure D` and bounded by `C` on the frontier of `D`, then it is bounded by `C` on `D`. -/
lemma SubharmonicOnPlanar.le_of_frontier {D : Set ℂ} (hD : IsOpen D)
    (hDcomp : IsCompact (closure D)) {w : ℂ → ℝ} (hw : SubharmonicOnPlanar D w)
    (hw_usc : UpperSemicontinuousOn w (closure D)) {C : ℝ}
    (hbd : ∀ x ∈ frontier D, w x ≤ C) :
    ∀ x ∈ D, w x ≤ C := by
  intro x0 hx0
  by_contra hcon
  have hx0pos : C < w x0 := lt_of_not_ge hcon
  have hne : (closure D).Nonempty := ⟨x0, subset_closure hx0⟩
  obtain ⟨xstar, hxstarK, hxstarmax⟩ := hw_usc.exists_isMaxOn hne hDcomp
  set M : ℝ := w xstar with hM
  have hx0leM : w x0 ≤ M := (isMaxOn_iff.mp hxstarmax) x0 (subset_closure hx0)
  have hMgt : C < M := lt_of_lt_of_le hx0pos hx0leM
  have hxstarD : xstar ∈ D := by
    have hmem : xstar ∈ D ∪ frontier D := by
      rw [← closure_eq_self_union_frontier]
      exact hxstarK
    rcases hmem with hDstar | hF
    · exact hDstar
    · have := hbd xstar hF
      linarith
  let O : Set ℂ := {x | x ∈ D ∧ w x = M}
  have hxstarO : xstar ∈ O := ⟨hxstarD, rfl⟩
  have hOopen : IsOpen O := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    rcases hx with ⟨hxD, hxw⟩
    obtain ⟨R, hR, hballD, _⟩ := hw.2 x hxD
    refine ⟨Metric.ball x R, ?_, Metric.isOpen_ball, Metric.mem_ball_self hR⟩
    intro y hy
    have hyD : y ∈ D := hballD (Metric.ball_subset_closedBall hy)
    have hmax : IsMaxOn w (Metric.ball x R) x := by
      rw [isMaxOn_iff]
      intro z hz
      have hzD : z ∈ D := hballD (Metric.ball_subset_closedBall hz)
      have hle := (isMaxOn_iff.mp hxstarmax) z (subset_closure hzD)
      simpa [hM, hxw] using hle
    have hsub : SubharmonicOnPlanar (Metric.ball x R) w :=
      hw.mono (Metric.ball_subset_closedBall.trans hballD) Metric.isOpen_ball
    have hconst := SubharmonicOnPlanar.eq_const_of_isMaxOn Metric.isOpen_ball
      Metric.isPreconnected_ball hsub (Metric.mem_ball_self hR) hmax
    refine ⟨hyD, ?_⟩
    have := hconst y hy
    simpa [hxw] using this
  have hcompl_open : IsOpen (D \ O) := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    rcases hy with ⟨hyD, hyO⟩
    have hyM : w y < M := by
      have hle : w y ≤ M := (isMaxOn_iff.mp hxstarmax) y (subset_closure hyD)
      have hne' : w y ≠ M := fun h => hyO ⟨hyD, h⟩
      exact lt_of_le_of_ne hle hne'
    set b : ℝ := (w y + M) / 2 with hb
    have hyb : w y < b := by dsimp [b]; linarith
    have hev := (upperSemicontinuousWithinAt_iff.mp (hw.1 y hyD)) b hyb
    rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev with ⟨S, hS, hSsub⟩
    rcases _root_.mem_nhds_iff.mp hS with ⟨U, hUS, hUopen, hyU⟩
    refine ⟨U ∩ D, ?_, hUopen.inter hD, ⟨hyU, hyD⟩⟩
    intro z hz
    refine ⟨hz.2, ?_⟩
    intro hzO
    have hzb : w z < b := hSsub ⟨hUS hz.1, hz.2⟩
    have hzM : w z = M := hzO.2
    dsimp [b] at hzb
    linarith
  have hOnotuniv : O ≠ univ := by
    intro huniv
    obtain ⟨r, hr⟩ := hDcomp.isBounded.subset_closedBall (0 : ℂ)
    let z : ℂ := ((|r| + 1 : ℝ) : ℂ)
    have hz_norm : ‖z‖ = |r| + 1 := by
      change ‖((|r| + 1 : ℝ) : ℂ)‖ = |r| + 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hz_not : z ∉ Metric.closedBall (0 : ℂ) r := by
      rw [Metric.mem_closedBall, dist_zero_right, hz_norm]
      have : r ≤ |r| := le_abs_self r
      linarith
    have hzO : z ∈ O := by rw [huniv]; exact mem_univ z
    have hzcl : z ∈ closure D := subset_closure hzO.1
    exact hz_not (hr hzcl)
  have hfrontO : (frontier O).Nonempty := by
    rw [nonempty_frontier_iff]
    exact ⟨⟨xstar, hxstarO⟩, hOnotuniv⟩
  obtain ⟨y0, hy0front⟩ := hfrontO
  have hy0_closureO : y0 ∈ closure O := frontier_subset_closure hy0front
  have hy0_notO : y0 ∉ O := by
    have hy0_not_int : y0 ∉ interior O := by
      have h := hy0front
      rw [frontier] at h
      exact h.2
    intro hO
    apply hy0_not_int
    rwa [hOopen.interior_eq]
  have hy0_notD : y0 ∉ D := by
    intro hy0D
    by_cases hO : y0 ∈ O
    · exact hy0_notO hO
    · have hmem : y0 ∈ D \ O := ⟨hy0D, hO⟩
      have hcontra := mem_closure_iff.mp hy0_closureO (D \ O) hcompl_open hmem
      obtain ⟨z, hzU, hzO⟩ := hcontra
      exact hzU.2 hzO
  have hy0_closureD : y0 ∈ closure D := by
    refine closure_mono ?_ hy0_closureO
    intro z hz
    exact hz.1
  have hy0_frontD : y0 ∈ frontier D := by
    rw [frontier, hD.interior_eq]
    exact ⟨hy0_closureD, hy0_notD⟩
  have hy0leC : w y0 ≤ C := hbd y0 hy0_frontD
  have hMle : M ≤ w y0 := by
    by_contra hnot
    have hlt : w y0 < M := lt_of_not_ge hnot
    set b : ℝ := (w y0 + M) / 2 with hb
    have hy0b : w y0 < b := by dsimp [b]; linarith
    have hev := (upperSemicontinuousWithinAt_iff.mp (hw_usc y0 hy0_closureD)) b hy0b
    have hneO : NeBot (𝓝 y0 ⊓ 𝓟 O) := mem_closure_iff_nhdsWithin_neBot.mp hy0_closureO
    let F : Filter ℂ := (𝓝 y0 ⊓ 𝓟 (closure D)) ⊓ 𝓟 O
    have hle1 : 𝓝 y0 ⊓ 𝓟 O ≤ 𝓝 y0 ⊓ 𝓟 (closure D) :=
      inf_le_inf_left (𝓝 y0)
        (Filter.principal_mono.mpr (fun z hz => subset_closure hz.1))
    have hleF : 𝓝 y0 ⊓ 𝓟 O ≤ F := by
      have h := inf_le_inf_right (𝓟 O) hle1
      have h' : (𝓝 y0 ⊓ 𝓟 O) ⊓ 𝓟 O = 𝓝 y0 ⊓ 𝓟 O := by
        rw [inf_assoc, inf_idem]
      rwa [h'] at h
    have hneF : NeBot F := hneO.mono hleF
    have hevF : ∀ᶠ z in F, w z < b := hev.filter_mono inf_le_left
    have hOF : ∀ᶠ z in F, z ∈ O := Filter.mem_inf_of_right (Filter.mem_principal_self O)
    have hfalse : ∀ᶠ z in F, False := by
      filter_upwards [hevF, hOF] with z hzb hzO
      have hzM : w z = M := hzO.2
      dsimp [b] at hzb
      linarith
    haveI : NeBot F := hneF
    exact hfalse.exists.elim (fun _ h => h)
  linarith

/-! ## Boundary maximum principle on the surface -/

lemma isPreconnected_chartDisk {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {p : X} {r : ℝ} (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p p) r ⊆ (extChartAt 𝓘(ℂ) p).target) :
    IsPreconnected (chartDisk p r) := by
  set e := extChartAt 𝓘(ℂ) p with he
  have hball : Metric.ball (e p) r ⊆ e.target :=
    (Metric.ball_subset_closedBall).trans hclosed
  have himg : chartDisk p r = e.symm '' Metric.ball (e p) r := by
    ext x
    constructor
    · rintro ⟨hxsrc, hxball⟩
      refine ⟨e x, hxball, ?_⟩
      exact e.left_inv hxsrc
    · rintro ⟨w, hwball, rfl⟩
      have hwt : w ∈ e.target := hball hwball
      refine ⟨e.map_target hwt, ?_⟩
      change e (e.symm w) ∈ Metric.ball (e p) r
      rw [e.right_inv hwt]
      exact hwball
  rw [himg]
  exact (Metric.isPreconnected_ball (x := e p) (r := r)).image e.symm
    ((continuousOn_extChartAt_symm p).mono hball)

/-- Boundary maximum principle for a subharmonic function on an open set `D` of the surface.
The supplementary hypothesis says that `D` is contained in a preconnected set `C₀` meeting
the complement of `D`; this rules out a positive maximum plateau that is a whole clopen
component without touching the boundary. -/
lemma SubharmonicOn.le_of_frontier {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] {D : Set X} (hD : IsOpen D)
    (hDcomp : IsCompact (closure D))
    (hDconn : ∃ C₀ : Set X, IsPreconnected C₀ ∧ D ⊆ C₀ ∧ ∃ x ∈ C₀, x ∉ D)
    {w : X → ℝ} (hw : SubharmonicOn D w)
    (hw_usc : UpperSemicontinuousOn w (closure D)) {C : ℝ}
    (hbd : ∀ x ∈ frontier D, w x ≤ C) :
    ∀ x ∈ D, w x ≤ C := by
  intro x0 hx0
  by_contra hcon
  have hx0pos : C < w x0 := lt_of_not_ge hcon
  have hne : (closure D).Nonempty := ⟨x0, subset_closure hx0⟩
  obtain ⟨xstar, hxstarK, hxstarmax⟩ := hw_usc.exists_isMaxOn hne hDcomp
  set M : ℝ := w xstar with hM
  have hx0leM : w x0 ≤ M := (isMaxOn_iff.mp hxstarmax) x0 (subset_closure hx0)
  have hMgt : C < M := lt_of_lt_of_le hx0pos hx0leM
  have hxstarD : xstar ∈ D := by
    have hmem : xstar ∈ D ∪ frontier D := by
      rw [← closure_eq_self_union_frontier]
      exact hxstarK
    rcases hmem with hDstar | hF
    · exact hDstar
    · have := hbd xstar hF
      linarith
  let O : Set X := {x | x ∈ D ∧ w x = M}
  have hxstarO : xstar ∈ O := ⟨hxstarD, rfl⟩
  have hOopen : IsOpen O := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    rcases hx with ⟨hxD, hxw⟩
    obtain ⟨R, hR, hclosed, hmap, hplan⟩ := hw.2 x hxD
    set e := extChartAt 𝓘(ℂ) x with he
    refine ⟨chartDisk x R, ?_, isOpen_chartDisk x R, center_mem_chartDisk hR⟩
    intro y hy
    have hyD : y ∈ D := by
      have hmem := hmap (e y) (Metric.ball_subset_closedBall hy.2)
      rwa [e.left_inv hy.1] at hmem
    have hmax : IsMaxOn (fun q => w (e.symm q)) (Metric.ball (e x) R) (e x) := by
      rw [isMaxOn_iff]
      intro q hq
      have hqD : e.symm q ∈ D := hmap q (Metric.ball_subset_closedBall hq)
      have hle := (isMaxOn_iff.mp hxstarmax) (e.symm q) (subset_closure hqD)
      have heq : w (e.symm (e x)) = w x := by rw [extChartAt_to_inv]
      simpa [hM, hxw, heq] using hle
    have hconst := SubharmonicOnPlanar.eq_const_of_isMaxOn Metric.isOpen_ball
      Metric.isPreconnected_ball hplan (Metric.mem_ball_self hR) hmax
    have hval := hconst (e y) hy.2
    refine ⟨hyD, ?_⟩
    calc w y = w (e.symm (e y)) := by rw [e.left_inv hy.1]
      _ = w (e.symm (e x)) := hval
      _ = w x := by rw [extChartAt_to_inv]
      _ = M := hxw
  have hcompl_open : IsOpen (D \ O) := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    rcases hy with ⟨hyD, hyO⟩
    have hyM : w y < M := by
      have hle : w y ≤ M := (isMaxOn_iff.mp hxstarmax) y (subset_closure hyD)
      have hne' : w y ≠ M := fun h => hyO ⟨hyD, h⟩
      exact lt_of_le_of_ne hle hne'
    set b : ℝ := (w y + M) / 2 with hb
    have hyb : w y < b := by dsimp [b]; linarith
    have hev := (upperSemicontinuousWithinAt_iff.mp (hw.1 y hyD)) b hyb
    rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev with ⟨S, hS, hSsub⟩
    rcases _root_.mem_nhds_iff.mp hS with ⟨U, hUS, hUopen, hyU⟩
    refine ⟨U ∩ D, ?_, hUopen.inter hD, ⟨hyU, hyD⟩⟩
    intro z hz
    refine ⟨hz.2, ?_⟩
    intro hzO
    have hzb : w z < b := hSsub ⟨hUS hz.1, hz.2⟩
    have hzM : w z = M := hzO.2
    dsimp [b] at hzb
    linarith
  have hfrontO : (frontier O).Nonempty := by
    by_contra hempty
    have hfront_empty : frontier O = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
    have hOclosed : IsClosed O := by
      rw [← closure_eq_iff_isClosed]
      have hsub : closure O ⊆ O := by
        have h := hfront_empty
        rw [frontier, hOopen.interior_eq] at h
        exact Set.sdiff_eq_empty.mp h
      exact subset_antisymm hsub subset_closure
    rcases hDconn with ⟨C₀, hCpre, hDC₀, x₁, hx₁C, hx₁notD⟩
    have hcover : C₀ ⊆ O ∪ Oᶜ := fun z _ => by
      by_cases hz : z ∈ O
      · exact Or.inl hz
      · exact Or.inr hz
    have hdisj : Disjoint O Oᶜ := disjoint_compl_right
    have hCsub : C₀ ⊆ O := by
      apply IsPreconnected.subset_left_of_subset_union hOopen hOclosed.isOpen_compl
        hdisj hcover
      · exact ⟨xstar, hDC₀ hxstarD, hxstarO⟩
      · exact hCpre
    have hx₁O : x₁ ∈ O := hCsub hx₁C
    exact hx₁notD hx₁O.1
  obtain ⟨y0, hy0front⟩ := hfrontO
  have hy0_closureO : y0 ∈ closure O := frontier_subset_closure hy0front
  have hy0_notO : y0 ∉ O := by
    have hy0_not_int : y0 ∉ interior O := by
      have h := hy0front
      rw [frontier] at h
      exact h.2
    intro hO
    apply hy0_not_int
    rwa [hOopen.interior_eq]
  have hy0_notD : y0 ∉ D := by
    intro hy0D
    by_cases hO : y0 ∈ O
    · exact hy0_notO hO
    · have hmem : y0 ∈ D \ O := ⟨hy0D, hO⟩
      have hcontra := mem_closure_iff.mp hy0_closureO (D \ O) hcompl_open hmem
      obtain ⟨z, hzU, hzO⟩ := hcontra
      exact hzU.2 hzO
  have hy0_closureD : y0 ∈ closure D := closure_mono (fun z hz => hz.1) hy0_closureO
  have hy0_frontD : y0 ∈ frontier D := by
    rw [frontier, hD.interior_eq]
    exact ⟨hy0_closureD, hy0_notD⟩
  have hy0leC : w y0 ≤ C := hbd y0 hy0_frontD
  have hMle : M ≤ w y0 := by
    by_contra hnot
    have hlt : w y0 < M := lt_of_not_ge hnot
    set b : ℝ := (w y0 + M) / 2 with hb
    have hy0b : w y0 < b := by dsimp [b]; linarith
    have hev := (upperSemicontinuousWithinAt_iff.mp (hw_usc y0 hy0_closureD)) b hy0b
    have hneO : NeBot (𝓝 y0 ⊓ 𝓟 O) := mem_closure_iff_nhdsWithin_neBot.mp hy0_closureO
    let F : Filter X := (𝓝 y0 ⊓ 𝓟 (closure D)) ⊓ 𝓟 O
    have hle1 : 𝓝 y0 ⊓ 𝓟 O ≤ 𝓝 y0 ⊓ 𝓟 (closure D) :=
      inf_le_inf_left (𝓝 y0)
        (Filter.principal_mono.mpr (fun z hz => subset_closure hz.1))
    have hleF : 𝓝 y0 ⊓ 𝓟 O ≤ F := by
      have h := inf_le_inf_right (𝓟 O) hle1
      have h' : (𝓝 y0 ⊓ 𝓟 O) ⊓ 𝓟 O = 𝓝 y0 ⊓ 𝓟 O := by
        rw [inf_assoc, inf_idem]
      rwa [h'] at h
    have hneF : NeBot F := hneO.mono hleF
    have hevF : ∀ᶠ z in F, w z < b := hev.filter_mono inf_le_left
    have hOF : ∀ᶠ z in F, z ∈ O := Filter.mem_inf_of_right (Filter.mem_principal_self O)
    have hfalse : ∀ᶠ z in F, False := by
      filter_upwards [hevF, hOF] with z hzb hzO
      have hzM : w z = M := hzO.2
      dsimp [b] at hzb
      linarith
    haveI : NeBot F := hneF
    exact hfalse.exists.elim (fun _ h => h)
  linarith

lemma closure_chartDisk_subset_image_closedBall {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] {p : X} {R : ℝ} (hR : 0 < R)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p p) R ⊆ (extChartAt 𝓘(ℂ) p).target) :
    closure (chartDisk p R) ⊆
      (extChartAt 𝓘(ℂ) p).symm '' Metric.closedBall (extChartAt 𝓘(ℂ) p p) R := by
  set e := extChartAt 𝓘(ℂ) p with he
  set c := e p with hc
  let K : Set X := e.symm '' Metric.closedBall c R
  have hKcomp : IsCompact K := by
    refine (isCompact_closedBall c R).image_of_continuousOn ?_
    exact (continuousOn_extChartAt_symm p).mono hclosed
  have hKclosed : IsClosed K := hKcomp.isClosed
  have hsubK : chartDisk p R ⊆ K := by
    rintro x ⟨hxsrc, hxball⟩
    exact ⟨e x, Metric.ball_subset_closedBall hxball, e.left_inv hxsrc⟩
  exact closure_minimal hsubK hKclosed

lemma closure_chartDisk_subset_chartDisk {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] {p : X} {R R' : ℝ} (hR : 0 < R) (hRR' : R < R')
    (hclosed' : Metric.closedBall (extChartAt 𝓘(ℂ) p p) R' ⊆ (extChartAt 𝓘(ℂ) p).target) :
    closure (chartDisk p R) ⊆ chartDisk p R' := by
  set e := extChartAt 𝓘(ℂ) p with he
  set c := e p with hc
  have hclosedR : Metric.closedBall c R ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hRR'.le).trans hclosed'
  let K : Set X := e.symm '' Metric.closedBall c R
  have hKcomp : IsCompact K := by
    refine (isCompact_closedBall c R).image_of_continuousOn ?_
    exact (continuousOn_extChartAt_symm p).mono hclosedR
  have hKclosed : IsClosed K := hKcomp.isClosed
  have hsubK : chartDisk p R ⊆ K := by
    rintro x ⟨hxsrc, hxball⟩
    exact ⟨e x, Metric.ball_subset_closedBall hxball, e.left_inv hxsrc⟩
  have hKsub : K ⊆ chartDisk p R' := by
    rintro x ⟨w, hwball, rfl⟩
    have hwt : w ∈ e.target := hclosed' (Metric.closedBall_subset_closedBall hRR'.le hwball)
    refine ⟨e.map_target hwt, ?_⟩
    change e (e.symm w) ∈ Metric.ball c R'
    rw [e.right_inv hwt]
    exact Metric.closedBall_subset_ball hRR' hwball
  exact (closure_minimal hsubK hKclosed).trans hKsub

/-- The surface Poisson modification of a nonpositive chart-subharmonic function stays
nonpositive. -/
lemma poissonModifySurface_le_zero {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : Set X} (hU : IsOpen U) {u : X → ℝ} (hu : SubharmonicOnCharts U u)
    (hu0 : ∀ p ∈ U, u p ≤ 0) (p : X) (R R' : ℝ) (hR : 0 < R) (hRR' : R < R')
    (hclosed' : Metric.closedBall (extChartAt 𝓘(ℂ) p p) R' ⊆ (extChartAt 𝓘(ℂ) p).target)
    (hsub : chartDisk p R' ⊆ U) :
    ∀ q ∈ U, poissonModifySurface p R hR
      (fun w hw => hclosed' (Metric.closedBall_subset_closedBall hRR'.le hw)) u q ≤ 0 := by
  classical
  set e := extChartAt 𝓘(ℂ) p with he
  set c := e p with hc
  have hR' : 0 < R' := lt_trans hR hRR'
  have hpmem : p ∈ U := hsub (center_mem_chartDisk hR')
  have hplan : SubharmonicOnPlanar (Metric.ball c R') (fun w => u (e.symm w)) :=
    hu.2 p hpmem R' hR' hclosed' hsub
  intro q hqU
  by_cases hq : q ∈ chartDisk p R
  · have heq : poissonModifySurface p R hR
        (fun w hw => hclosed' (Metric.closedBall_subset_closedBall hRR'.le hw)) u q =
        diskPoissonIntegralUSC c R (fun w => u (e.symm w)) (e q) := by
      rw [poissonModifySurface_of_mem (p₀ := p) (R := R) (hR := hR)
        (hclosed := (fun w hw => hclosed' (Metric.closedBall_subset_closedBall hRR'.le hw)))
        (u := u) hq]
      exact poissonModify_eq_diskPoissonIntegralUSC_of_mem hq.2
    rw [heq]
    have hfm : ∀ z ∈ Metric.sphere c R, u (e.symm z) ≤ 0 := by
      intro z hz
      have hzball : z ∈ Metric.ball c R' := by
        rw [Metric.mem_ball]
        have hzd : dist z c = R := Metric.mem_sphere.mp hz
        linarith
      have hchart : e.symm z ∈ chartDisk p R' :=
        extChartAt_symm_mem_chartDisk hclosed' hzball
      exact hu0 (e.symm z) (hsub hchart)
    have hle := diskPoissonIntegralUSC_le_of_continuousOn_majorant (U := Metric.ball c R')
      (u := fun w => u (e.symm w)) (c := c) (R := R) hR Metric.isOpen_ball
      (Metric.closedBall_subset_ball hRR') hplan continuousOn_const hfm hq.2
    have hzero : diskPoissonIntegral c R (fun _ : ℂ => (0 : ℝ)) (e q) = 0 :=
      diskPoissonIntegral_const hR 0 hq.2
    rwa [hzero] at hle
  · rw [poissonModifySurface_of_not_mem (p₀ := p) (R := R) (hR := hR)
      (hclosed := (fun w hw => hclosed' (Metric.closedBall_subset_closedBall hRR'.le hw)))
      (u := u) hq]
    exact hu0 q hqU

/-- On an open set avoiding `c`, `z ↦ log ‖z - c‖` is harmonic. -/
lemma harmonicOnNhd_log_norm_sub {c : ℂ} {O : Set ℂ} (hO : IsOpen O) (hc : c ∉ O) :
    InnerProductSpace.HarmonicOnNhd (fun z => Real.log ‖z - c‖) O := by
  intro z hz
  have hzc : z - c ≠ 0 := sub_ne_zero.mpr (fun h => hc (h ▸ hz))
  have hana : AnalyticAt ℂ (fun w : ℂ => w - c) z := by fun_prop
  exact hana.harmonicAt_log_norm hzc

/-- The logarithmic distance to the pole in the canonical chart at `p₀`. -/
def poleHarm {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (p₀ : X) (p : X) : ℝ :=
  Real.log ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖

/-- `-poleHarm p₀` is chart-compatible subharmonic on the punctured canonical chart disk. -/
lemma subharmonicOnCharts_neg_poleHarm {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {p₀ : X} {r₀ : ℝ}
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target) :
    SubharmonicOnCharts (chartDisk p₀ r₀ \ {p₀}) (fun p => -poleHarm p₀ p) := by
  classical
  set e₀ := extChartAt 𝓘(ℂ) p₀ with he₀
  set c₀ := e₀ p₀ with hc₀
  have hsrc₀ : chartDisk p₀ r₀ ⊆ e₀.source := chartDisk_subset_source p₀ r₀
  -- continuity of `poleHarm` on the punctured disk
  have hcont : ContinuousOn (fun p => poleHarm p₀ p) (chartDisk p₀ r₀ \ {p₀}) := by
    intro p hp
    have hpB : p ∈ chartDisk p₀ r₀ := hp.1
    have hpne : p ≠ p₀ := fun h => hp.2 (by simp [h])
    have hsrc : p ∈ e₀.source := hsrc₀ hpB
    have hnz : e₀ p - c₀ ≠ 0 := by
      intro hzero
      have heq : e₀ p = e₀ p₀ := sub_eq_zero.mp hzero
      have := congrArg e₀.symm heq
      rw [e₀.left_inv hsrc, extChartAt_to_inv] at this
      exact hpne this
    have hnorm : ContinuousAt (fun q => ‖e₀ q - c₀‖) p := by
      have he_cont : ContinuousAt e₀ p :=
        (continuousOn_extChartAt (I := 𝓘(ℂ)) p₀).continuousAt
          ((isOpen_extChartAt_source (I := 𝓘(ℂ)) p₀).mem_nhds hsrc)
      exact (he_cont.sub continuousAt_const).norm
    have hnormnz : ‖e₀ p - c₀‖ ≠ 0 := norm_ne_zero_iff.mpr hnz
    have hlog : ContinuousAt (fun q => Real.log ‖e₀ q - c₀‖) p :=
      ContinuousAt.comp' (f := fun q => ‖e₀ q - c₀‖)
        (Real.continuousAt_log hnormnz) hnorm
    exact hlog.continuousWithinAt
  have hneg_cont : ContinuousOn (fun p => -poleHarm p₀ p) (chartDisk p₀ r₀ \ {p₀}) :=
    hcont.neg
  constructor
  · exact hneg_cont.upperSemicontinuousOn
  · intro p hp R hR hclosedp hsubp
    set ep := extChartAt 𝓘(ℂ) p with hep
    have hpB : p ∈ chartDisk p₀ r₀ := hp.1
    have hpsrc : p ∈ e₀.source := hsrc₀ hpB
    let φ : ℂ → ℂ := fun q => e₀ (ep.symm q)
    have hφdiff : DifferentiableOn ℂ φ (Metric.ball (ep p) R) := by
      intro q hq
      have hqt : q ∈ ep.target := hclosedp (Metric.ball_subset_closedBall hq)
      have hqs : ep.symm q ∈ chartDisk p R :=
        extChartAt_symm_mem_chartDisk hclosedp hq
      have hqsrc : ep.symm q ∈ e₀.source := hsrc₀ (hsubp hqs).1
      exact (differentiableAt_extChartAt_comp_symm p₀ p hqt hqsrc).differentiableWithinAt
    have hφmaps : MapsTo φ (Metric.ball (ep p) R) ({c₀}ᶜ) := by
      intro q hq
      have hqs : ep.symm q ∈ chartDisk p R :=
        extChartAt_symm_mem_chartDisk hclosedp hq
      have hmemU := hsubp hqs
      have hxsrc : ep.symm q ∈ e₀.source := hsrc₀ hmemU.1
      have hxne : ep.symm q ≠ p₀ := fun h => hmemU.2 (by simp [h])
      intro hzero
      have heq : e₀ (ep.symm q) = e₀ p₀ := hzero
      have := congrArg e₀.symm heq
      rw [e₀.left_inv hxsrc, extChartAt_to_inv] at this
      exact hxne this
    have hlogharm : InnerProductSpace.HarmonicOnNhd
        (fun w : ℂ => Real.log ‖w - c₀‖) ({c₀}ᶜ) :=
      harmonicOnNhd_log_norm_sub isOpen_compl_singleton (by simp)
    have hcomp : InnerProductSpace.HarmonicOnNhd
        (fun q => Real.log ‖φ q - c₀‖) (Metric.ball (ep p) R) :=
      harmonicOnNhd_comp_differentiableOn Metric.isOpen_ball isOpen_compl_singleton
        hlogharm hφdiff hφmaps
    have hneg : InnerProductSpace.HarmonicOnNhd
        (fun q => -Real.log ‖φ q - c₀‖) (Metric.ball (ep p) R) := hcomp.neg
    have hfun : (fun q => -poleHarm p₀ (ep.symm q)) =
        (fun q => -Real.log ‖φ q - c₀‖) := rfl
    rw [hfun]
    exact HarmonicOnNhd.subharmonicOnPlanar Metric.isOpen_ball hneg

lemma subharmonicOn_neg_poleHarm {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {p₀ : X} {r₀ : ℝ}
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target) :
    SubharmonicOn (chartDisk p₀ r₀ \ {p₀}) (fun p => -poleHarm p₀ p) :=
  (subharmonicOnCharts_neg_poleHarm hclosed).toSubharmonicOn
    ((isOpen_chartDisk p₀ r₀).sdiff isClosed_singleton)

lemma continuousOn_poleHarm {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {p₀ : X}
    {S : Set X} (hsrc : S ⊆ (extChartAt 𝓘(ℂ) p₀).source) (hp₀ : p₀ ∉ S) :
    ContinuousOn (fun p => poleHarm p₀ p) S := by
  set e₀ := extChartAt 𝓘(ℂ) p₀ with he₀
  set c₀ := e₀ p₀ with hc₀
  intro p hp
  have hpsrc : p ∈ e₀.source := hsrc hp
  have hpne : p ≠ p₀ := fun h => hp₀ (h ▸ hp)
  have hnz : e₀ p - c₀ ≠ 0 := by
    intro hzero
    have heq : e₀ p = e₀ p₀ := sub_eq_zero.mp hzero
    have := congrArg e₀.symm heq
    rw [e₀.left_inv hpsrc, extChartAt_to_inv] at this
    exact hpne this
  have hnorm : ContinuousAt (fun q => ‖e₀ q - c₀‖) p := by
    have he_cont : ContinuousAt e₀ p :=
      (continuousOn_extChartAt (I := 𝓘(ℂ)) p₀).continuousAt
        ((isOpen_extChartAt_source (I := 𝓘(ℂ)) p₀).mem_nhds hpsrc)
    exact (he_cont.sub continuousAt_const).norm
  have hnormnz : ‖e₀ p - c₀‖ ≠ 0 := norm_ne_zero_iff.mpr hnz
  have hlog : ContinuousAt (fun q => Real.log ‖e₀ q - c₀‖) p :=
    ContinuousAt.comp' (f := fun q => ‖e₀ q - c₀‖)
      (Real.continuousAt_log hnormnz) hnorm
  exact hlog.continuousWithinAt

/-! ## The Green family -/

/-- The Green family at a pole `p₀` on `Ω`, with logarithmic pole bound on the canonical
chart disk of radius `r₀`.

The pole condition is the radius-absorbed form of `|u - log ‖z-p₀‖| ≤ C`: after shrinking
the radius one may always assume `C = -log r₀`, because a smaller chart disk is still
inside `Ω`.  The support condition is `u = 0` outside `Ω`; when `Ω` is relatively compact
this is the compact-support condition in the surface. -/
def GreenFamily {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (Ω : Set X) (p₀ : X) (r₀ : ℝ) : Set (X → ℝ) :=
  {u | SubharmonicOn (Ω \ {p₀}) u ∧
       SubharmonicOnCharts (Ω \ {p₀}) u ∧
       (∀ p ∈ Ω \ {p₀}, u p ≤ 0) ∧
       (∀ p ∉ Ω, u p = 0) ∧
       (∀ p ∈ chartDisk p₀ r₀ \ {p₀},
         |u p - Real.log
             ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖| ≤ -Real.log r₀)}

lemma GreenFamily.subharmonic {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Ω : Set X} {p₀ : X} {r₀ : ℝ} {u : X → ℝ} (hu : u ∈ GreenFamily Ω p₀ r₀) :
    SubharmonicOn (Ω \ {p₀}) u :=
  hu.1

lemma GreenFamily.chart_subharmonic {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Ω : Set X} {p₀ : X} {r₀ : ℝ} {u : X → ℝ} (hu : u ∈ GreenFamily Ω p₀ r₀) :
    SubharmonicOnCharts (Ω \ {p₀}) u :=
  hu.2.1

lemma GreenFamily.le_zero {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Ω : Set X} {p₀ : X} {r₀ : ℝ} {u : X → ℝ} (hu : u ∈ GreenFamily Ω p₀ r₀)
    {p : X} (hp : p ∈ Ω \ {p₀}) : u p ≤ 0 :=
  hu.2.2.1 p hp

lemma GreenFamily.vanishing {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Ω : Set X} {p₀ : X} {r₀ : ℝ} {u : X → ℝ} (hu : u ∈ GreenFamily Ω p₀ r₀)
    {p : X} (hp : p ∉ Ω) : u p = 0 :=
  hu.2.2.2.1 p hp

lemma GreenFamily.pole_bound {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Ω : Set X} {p₀ : X} {r₀ : ℝ} {u : X → ℝ} (hu : u ∈ GreenFamily Ω p₀ r₀)
    {p : X} (hp : p ∈ chartDisk p₀ r₀ \ {p₀}) :
    |u p - Real.log
        ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖| ≤ -Real.log r₀ :=
  hu.2.2.2.2 p hp

lemma GreenFamily.pole_upper_bound {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Ω : Set X} {p₀ : X} {r₀ : ℝ} {u : X → ℝ} (hu : u ∈ GreenFamily Ω p₀ r₀) :
    ∃ C : ℝ, ∀ p ∈ chartDisk p₀ r₀ \ {p₀},
      u p - Real.log
        ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ ≤ C :=
  ⟨-Real.log r₀, fun p hp => (abs_le.mp (GreenFamily.pole_bound hu hp)).2⟩

lemma GreenFamily.pole_lower_bound {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Ω : Set X} {p₀ : X} {r₀ : ℝ} {u : X → ℝ} (hu : u ∈ GreenFamily Ω p₀ r₀) :
    ∃ C : ℝ, ∀ p ∈ chartDisk p₀ r₀ \ {p₀},
      Real.log
        ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ - u p ≤ C :=
  ⟨-Real.log r₀, fun p hp => by
    have h := (abs_le.mp (GreenFamily.pole_bound hu hp)).1
    linarith⟩

/-- For relatively compact `Ω`, the support of a Green family element is compact in the
surface (contained in `closure Ω`). -/
lemma GreenFamily.exists_compact_support_of_isCompact_closure {X : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] {Ω : Set X} {p₀ : X} {r₀ : ℝ} {u : X → ℝ}
    (hu : u ∈ GreenFamily Ω p₀ r₀) (hΩcomp : IsCompact (closure Ω)) :
    ∃ K : Set X, IsCompact K ∧ ∀ p ∉ K, u p = 0 :=
  ⟨closure Ω, hΩcomp, fun p hp =>
    GreenFamily.vanishing hu (fun hΩp => hp (subset_closure hΩp))⟩

/-! ## Closure under pointwise maximum -/

lemma GreenFamily.max_mem {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Ω : Set X} {p₀ : X} {r₀ : ℝ} {u v : X → ℝ}
    (hu : u ∈ GreenFamily Ω p₀ r₀) (hv : v ∈ GreenFamily Ω p₀ r₀) :
    (fun p => Max.max (u p) (v p)) ∈ GreenFamily Ω p₀ r₀ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact GreenFamily.subharmonic hu |> fun h => h.max (GreenFamily.subharmonic hv)
  · exact SubharmonicOnCharts.max (GreenFamily.chart_subharmonic hu) (GreenFamily.chart_subharmonic hv)
  · intro p hp
    exact max_le (GreenFamily.le_zero hu hp) (GreenFamily.le_zero hv hp)
  · intro p hp
    change Max.max (u p) (v p) = 0
    rw [GreenFamily.vanishing hu hp, GreenFamily.vanishing hv hp]
    exact max_self 0
  · intro p hp
    set L : ℝ := Real.log
      ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ with hL
    have hub := abs_le.mp (GreenFamily.pole_bound hu hp)
    have hvb := abs_le.mp (GreenFamily.pole_bound hv hp)
    have hupper : Max.max (u p) (v p) ≤ L + (-Real.log r₀) := by
      apply max_le <;> linarith [hub.2, hvb.2]
    have hlower : L - (-Real.log r₀) ≤ Max.max (u p) (v p) := by
      have h1 : L - (-Real.log r₀) ≤ u p := by linarith [hub.1]
      exact le_trans h1 (le_max_left _ _)
    change |Max.max (u p) (v p) - L| ≤ -Real.log r₀
    rw [abs_le]
    constructor <;> linarith

/-- Closure of the Green family under Poisson modification on a chart disk contained in
`Ω \ {p₀}`. -/
theorem GreenFamily.poissonModify_mem {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    {p₁ : X} {R R' : ℝ} (hR : 0 < R) (hRR' : R < R')
    (hclosed' : Metric.closedBall (extChartAt 𝓘(ℂ) p₁ p₁) R' ⊆
      (extChartAt 𝓘(ℂ) p₁).target)
    (hsub : chartDisk p₁ R' ⊆ Ω \ {p₀})
    {u : X → ℝ} (hu : u ∈ GreenFamily Ω p₀ r₀) :
    poissonModifySurface p₁ R hR
      (fun w hw => hclosed' (Metric.closedBall_subset_closedBall hRR'.le hw)) u
      ∈ GreenFamily Ω p₀ r₀ := by
  classical
  set e₀ := extChartAt 𝓘(ℂ) p₀ with he₀
  set c₀ := e₀ p₀ with hc₀
  set e₁ := extChartAt 𝓘(ℂ) p₁ with he₁
  set c₁ := e₁ p₁ with hc₁
  have hclosedR : Metric.closedBall c₁ R ⊆ e₁.target :=
    fun w hw => hclosed' (Metric.closedBall_subset_closedBall hRR'.le hw)
  let v : X → ℝ := poissonModifySurface p₁ R hR hclosedR u
  have hUopen : IsOpen (Ω \ {p₀}) := hΩ.sdiff isClosed_singleton
  have hR' : 0 < R' := lt_trans hR hRR'
  have hsubR : chartDisk p₁ R ⊆ Ω \ {p₀} := (chartDisk_mono hRR'.le).trans hsub
  have hv_charts : SubharmonicOnCharts (Ω \ {p₀}) v :=
    poissonModifySurface_subharmonicOnCharts hUopen (GreenFamily.chart_subharmonic hu)
      p₁ R R' hR hRR' hclosed' hsub
  have hv_sub : SubharmonicOn (Ω \ {p₀}) v := hv_charts.toSubharmonicOn hUopen
  have hv_le0 : ∀ q ∈ Ω \ {p₀}, v q ≤ 0 :=
    poissonModifySurface_le_zero hUopen (GreenFamily.chart_subharmonic hu)
      (fun q hq => GreenFamily.le_zero hu hq) p₁ R R' hR hRR' hclosed' hsub
  have hle_v : ∀ q ∈ Ω \ {p₀}, u q ≤ v q :=
    le_poissonModifySurface hUopen (GreenFamily.chart_subharmonic hu)
      p₁ R R' hR hRR' hclosed' hsub
  refine ⟨hv_sub, hv_charts, hv_le0, ?_, ?_⟩
  · intro p hp
    have hpnotB : p ∉ chartDisk p₁ R := by
      intro hmem
      exact hp (hsubR hmem).1
    change poissonModifySurface p₁ R hR hclosedR u p = 0
    rw [poissonModifySurface_of_not_mem (p₀ := p₁) (R := R) (hR := hR)
      (hclosed := hclosedR) (u := u) hpnotB]
    exact GreenFamily.vanishing hu hp
  · intro p hp
    by_cases hpB₁ : p ∈ chartDisk p₁ R
    · set D : Set X := chartDisk p₀ r₀ ∩ chartDisk p₁ R
      have hDopen : IsOpen D := (isOpen_chartDisk p₀ r₀).inter (isOpen_chartDisk p₁ R)
      have hDB0 : D ⊆ chartDisk p₀ r₀ := inter_subset_left
      have hD_sub_U : D ⊆ Ω \ {p₀} := fun q hq => hsubR hq.2
      have hDU_cl : closure D ⊆ Ω \ {p₀} := by
        intro q hq
        have hqB1 : q ∈ closure (chartDisk p₁ R) :=
          closure_mono (fun z hz => hz.2) hq
        exact hsub (closure_chartDisk_subset_chartDisk hR hRR' hclosed' hqB1)
      have hK₀comp : IsCompact (e₀.symm '' Metric.closedBall c₀ r₀) := by
        refine (isCompact_closedBall c₀ r₀).image_of_continuousOn ?_
        exact (continuousOn_extChartAt_symm p₀).mono hclosed₀
      have hKD : closure D ⊆ e₀.symm '' Metric.closedBall c₀ r₀ := by
        refine (closure_mono (fun z hz => hz.1)).trans ?_
        exact closure_chartDisk_subset_image_closedBall hr₀ hclosed₀
      have hDcomp : IsCompact (closure D) :=
        hK₀comp.of_isClosed_subset isClosed_closure hKD
      let w : X → ℝ := fun x => v x - poleHarm p₀ x
      have hw_sub : SubharmonicOn D w := by
        have hvD : SubharmonicOn D v := hv_sub.mono hD_sub_U hDopen
        have hneg : SubharmonicOn D (fun x => -poleHarm p₀ x) := by
          refine (subharmonicOn_neg_poleHarm hclosed₀).mono ?_ hDopen
          intro q hq
          exact ⟨hq.1, (hD_sub_U hq).2⟩
        have hadd := hvD.add hneg
        simpa [w, sub_eq_add_neg] using hadd
      have hw_usc : UpperSemicontinuousOn w (closure D) := by
        have hv_usc : UpperSemicontinuousOn v (closure D) := hv_sub.1.mono hDU_cl
        have hsrc_cl : closure D ⊆ e₀.source := by
          intro q hq
          rcases hKD hq with ⟨r, hr, rfl⟩
          exact e₀.map_target (hclosed₀ hr)
        have hp0_cl : p₀ ∉ closure D := by
          intro hq
          exact (hDU_cl hq).2 (by simp)
        have hpole_cont : ContinuousOn (fun q => poleHarm p₀ q) (closure D) :=
          continuousOn_poleHarm hsrc_cl hp0_cl
        have hneg_usc : UpperSemicontinuousOn (fun q => -poleHarm p₀ q) (closure D) :=
          hpole_cont.neg.upperSemicontinuousOn
        have hsum := hv_usc.add hneg_usc
        simpa [w, sub_eq_add_neg] using hsum
      have hbd : ∀ x ∈ frontier D, w x ≤ -Real.log r₀ := by
        intro x hx
        have hxfront := hx
        rw [frontier, hDopen.interior_eq] at hxfront
        have hxclD : x ∈ closure D := hxfront.1
        have hxnotD : x ∉ D := hxfront.2
        have hxclB0 : x ∈ closure (chartDisk p₀ r₀) :=
          closure_mono (fun z hz => hz.1) hxclD
        have hxclB1 : x ∈ closure (chartDisk p₁ R) :=
          closure_mono (fun z hz => hz.2) hxclD
        have hxU : x ∈ Ω \ {p₀} := hDU_cl hxclD
        by_cases hxB0 : x ∈ chartDisk p₀ r₀
        · have hxnotB1 : x ∉ chartDisk p₁ R := fun hmem => hxnotD ⟨hxB0, hmem⟩
          have hxK1 := closure_chartDisk_subset_image_closedBall hR hclosedR hxclB1
          rcases hxK1 with ⟨q, hqclosed, hxq⟩
          have hxB0' : e₁.symm q ∈ chartDisk p₀ r₀ := by rwa [← hxq] at hxB0
          have hxU' : e₁.symm q ∈ Ω \ {p₀} := by rwa [← hxq] at hxU
          have hxnotB1' : e₁.symm q ∉ chartDisk p₁ R := by rwa [← hxq] at hxnotB1
          have hq_target : q ∈ e₁.target := hclosedR hqclosed
          have hqball_not : q ∉ Metric.ball c₁ R := by
            intro hqball
            have hqwt : q ∈ e₁.target := hclosedR (Metric.ball_subset_closedBall hqball)
            apply hxnotB1'
            refine ⟨e₁.map_target hqwt, ?_⟩
            change e₁ (e₁.symm q) ∈ Metric.ball c₁ R
            rwa [e₁.right_inv hqwt]
          have hq_sph : q ∈ Metric.sphere c₁ R := by
            rw [Metric.mem_sphere]
            apply le_antisymm (Metric.mem_closedBall.mp hqclosed)
            by_contra hnot
            exact hqball_not (lt_of_not_ge hnot)
          have hy_src : e₁.symm q ∈ e₁.source := e₁.map_target hq_target
          have hsphere_y : e₁ (e₁.symm q) ∈ Metric.sphere c₁ R := by
            rw [e₁.right_inv hq_target]
            exact hq_sph
          have hv_eq_u : v (e₁.symm q) = u (e₁.symm q) := by
            change poissonModifySurface p₁ R hR hclosedR u (e₁.symm q) = u (e₁.symm q)
            exact poissonModifySurface_eq_self_on_sphere (p₀ := p₁) (R := R)
              (hR := hR) (hclosed := hclosedR) (u := u) hy_src hsphere_y
          have hpole_b := GreenFamily.pole_bound hu (p := e₁.symm q)
            ⟨hxB0', hxU'.2⟩
          have hle := (abs_le.mp hpole_b).2
          rw [← hxq]
          change v (e₁.symm q) - poleHarm p₀ (e₁.symm q) ≤ -Real.log r₀
          rw [hv_eq_u]
          exact hle
        · have hxK0 := closure_chartDisk_subset_image_closedBall hr₀ hclosed₀ hxclB0
          rcases hxK0 with ⟨q, hqclosed, hxq⟩
          have hq_target : q ∈ e₀.target := hclosed₀ hqclosed
          have hx_src : x ∈ e₀.source := by
            rw [← hxq]
            exact e₀.map_target hq_target
          have hq_notball : q ∉ Metric.ball c₀ r₀ := by
            intro hqball
            apply hxB0
            refine ⟨hx_src, ?_⟩
            rw [← hxq]
            change e₀ (e₀.symm q) ∈ Metric.ball c₀ r₀
            rwa [e₀.right_inv hq_target]
          have hq_sph : q ∈ Metric.sphere c₀ r₀ := by
            rw [Metric.mem_sphere]
            apply le_antisymm (Metric.mem_closedBall.mp hqclosed)
            by_contra hnot
            exact hq_notball (lt_of_not_ge hnot)
          have hpole_val : poleHarm p₀ x = Real.log r₀ := by
            unfold poleHarm
            rw [← hxq]
            rw [e₀.right_inv hq_target]
            have hd : dist q c₀ = r₀ := Metric.mem_sphere.mp hq_sph
            rw [dist_eq_norm] at hd
            rw [hd]
          have hvx_le : v x ≤ 0 := hv_le0 x hxU
          change v x - poleHarm p₀ x ≤ -Real.log r₀
          rw [hpole_val]
          linarith
      have hDconn : ∃ C₀ : Set X, IsPreconnected C₀ ∧ D ⊆ C₀ ∧
          ∃ x ∈ C₀, x ∉ D := by
        refine ⟨chartDisk p₀ r₀, isPreconnected_chartDisk hr₀ hclosed₀, hDB0,
          p₀, center_mem_chartDisk hr₀, ?_⟩
        intro hpD
        exact (hsubR hpD.2).2 (by simp)
      have hD_bound : ∀ q ∈ D, w q ≤ -Real.log r₀ :=
        SubharmonicOn.le_of_frontier hDopen hDcomp hDconn hw_sub hw_usc hbd
      have hpD : p ∈ D := ⟨hp.1, hpB₁⟩
      have hw_upper : w p ≤ -Real.log r₀ := hD_bound p hpD
      have hw_lower : -(-Real.log r₀) ≤ w p := by
        have hpU : p ∈ Ω \ {p₀} := hsubR hpB₁
        have hupper : u p ≤ v p := hle_v p hpU
        have hb := (abs_le.mp (GreenFamily.pole_bound hu hp)).1
        change -(-Real.log r₀) ≤ v p - poleHarm p₀ p
        have h1 : u p - poleHarm p₀ p ≤ v p - poleHarm p₀ p := by linarith
        have h2 : -(-Real.log r₀) ≤ u p - poleHarm p₀ p := hb
        linarith
      change |v p - Real.log ‖e₀ p - c₀‖| ≤ -Real.log r₀
      have hwp : w p = v p - Real.log ‖e₀ p - c₀‖ := rfl
      rw [← hwp]
      exact abs_le.mpr ⟨hw_lower, hw_upper⟩
    · have hv_eq : v p = u p := by
        change poissonModifySurface p₁ R hR hclosedR u p = u p
        exact poissonModifySurface_of_not_mem (p₀ := p₁) (R := R) (hR := hR)
          (hclosed := hclosedR) (u := u) hpB₁
      change |v p - Real.log
        ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖| ≤ -Real.log r₀
      rw [hv_eq]
      exact GreenFamily.pole_bound hu hp

/-! ## Local upper boundedness -/

lemma GreenFamily.bddAbove_local {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [T2Space X] {Ω : Set X} (hΩ : IsOpen Ω) {p₀ : X} {r₀ : ℝ}
    {p : X} (hp : p ∈ Ω \ {p₀}) :
    ∃ V ∈ 𝓝 p, ∃ M : ℝ, ∀ u ∈ GreenFamily Ω p₀ r₀, ∀ q ∈ V, u q ≤ M := by
  refine ⟨Ω \ {p₀}, ?_, 0, ?_⟩
  · exact (hΩ.sdiff isClosed_singleton).mem_nhds hp
  · intro u hu q hq
    exact GreenFamily.le_zero hu hq

/-! ## The Green function -/

/-- The Green function `G = - sSup (GreenFamily Ω p₀ r₀)` on the whole surface (its
values off `Ω \ {p₀}` are the junk values of the `sSup`). -/
noncomputable def greenFunction {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (Ω : Set X) (p₀ : X) (r₀ : ℝ) (p : X) : ℝ :=
  - perronFunction (GreenFamily Ω p₀ r₀) p

lemma greenFunction_eq_neg_sSup {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (Ω : Set X) (p₀ : X) (r₀ : ℝ) (p : X) :
    greenFunction Ω p₀ r₀ p =
      - sSup ((fun u : X → ℝ => u p) '' GreenFamily Ω p₀ r₀) := rfl

/-- The Green family, viewed as a Perron family on `Ω \ {p₀}`. -/
noncomputable def greenPerronFamily {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hne : (GreenFamily Ω p₀ r₀).Nonempty) :
    PerronFamily (Ω \ {p₀}) (GreenFamily Ω p₀ r₀) where
  nonempty := hne
  subharmonic := fun _u hu => GreenFamily.subharmonic hu
  chart_subharmonic := fun _u hu => GreenFamily.chart_subharmonic hu
  bddAbove_local := fun p hp => GreenFamily.bddAbove_local hΩ hp
  max_mem := fun _u hu _v hv => GreenFamily.max_mem hu hv
  poissonModify_mem := fun _u hu p₁ R R' hR hRR' hclosed' hsub =>
    GreenFamily.poissonModify_mem hΩ hr₀ hclosed₀ hR hRR' hclosed' hsub hu

/-- Perron's theorem for the Green family: the Green function is harmonic in every
canonical chart on `Ω \ {p₀}`. -/
theorem greenFunction_harmonicOn {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hne : (GreenFamily Ω p₀ r₀).Nonempty)
    {p : X} (hp : p ∈ Ω \ {p₀}) :
    ∃ R > 0,
      Metric.closedBall (extChartAt 𝓘(ℂ) p p) R ⊆ (extChartAt 𝓘(ℂ) p).target ∧
      chartDisk p R ⊆ Ω \ {p₀} ∧
      InnerProductSpace.HarmonicOnNhd
        (fun q => greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p).symm q))
        (Metric.ball (extChartAt 𝓘(ℂ) p p) R) := by
  have hU : IsOpen (Ω \ {p₀}) := hΩ.sdiff isClosed_singleton
  let ℱ := greenPerronFamily hΩ hr₀ hclosed₀ hne
  obtain ⟨R, hR, hclosedR, hsubR, hharm⟩ := perron_harmonicOn hU ℱ hp
  refine ⟨R, hR, hclosedR, hsubR, ?_⟩
  have hneg := hharm.neg
  have hfun : (fun q => greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p).symm q)) =
      (-fun q => perronFunction (GreenFamily Ω p₀ r₀)
        ((extChartAt 𝓘(ℂ) p).symm q)) := by
    funext q
    simp [greenFunction]
  rw [hfun]
  exact hneg

lemma greenFunction_nonneg {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] {Ω : Set X} {p₀ : X} {r₀ : ℝ}
    (hne : (GreenFamily Ω p₀ r₀).Nonempty) {p : X}
    (hp : p ∈ Ω \ {p₀}) :
    0 ≤ greenFunction Ω p₀ r₀ p := by
  have hsup_le : perronFunction (GreenFamily Ω p₀ r₀) p ≤ 0 := by
    unfold perronFunction
    apply csSup_le
    · rcases hne with ⟨u, hu⟩
      exact ⟨u p, u, hu, rfl⟩
    · rintro y ⟨u, hu, rfl⟩
      exact GreenFamily.le_zero hu hp
  unfold greenFunction
  linarith

/-- The pole expansion of the Green function: `G + log ‖z - p₀‖` is bounded on the
canonical chart disk of radius `r₀`. -/
theorem greenFunction_add_poleHarm_bounded {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] {Ω : Set X} {p₀ : X} {r₀ : ℝ}
    (hne : (GreenFamily Ω p₀ r₀).Nonempty) :
    ∀ p ∈ chartDisk p₀ r₀ \ {p₀},
      |greenFunction Ω p₀ r₀ p + poleHarm p₀ p| ≤ -Real.log r₀ := by
  intro p hp
  set C : ℝ := -Real.log r₀ with hC
  have hne_img : ((fun u : X → ℝ => u p) '' GreenFamily Ω p₀ r₀).Nonempty := by
    rcases hne with ⟨u, hu⟩
    exact ⟨u p, u, hu, rfl⟩
  have hsup_le : sSup ((fun u : X → ℝ => u p) '' GreenFamily Ω p₀ r₀) ≤
      poleHarm p₀ p + C := by
    apply csSup_le hne_img
    rintro y ⟨u, hu, rfl⟩
    have hb : u p - poleHarm p₀ p ≤ -Real.log r₀ := by
      simpa [poleHarm] using (abs_le.mp (GreenFamily.pole_bound hu hp)).2
    dsimp [C]
    linarith
  have hbdd : BddAbove ((fun u : X → ℝ => u p) '' GreenFamily Ω p₀ r₀) := by
    refine ⟨poleHarm p₀ p + C, ?_⟩
    rintro y ⟨u, hu, rfl⟩
    have hb : u p - poleHarm p₀ p ≤ -Real.log r₀ := by
      simpa [poleHarm] using (abs_le.mp (GreenFamily.pole_bound hu hp)).2
    dsimp [C]
    linarith
  rcases hne with ⟨u₀, hu₀⟩
  have hu₀_le : u₀ p ≤ sSup ((fun u : X → ℝ => u p) '' GreenFamily Ω p₀ r₀) :=
    le_csSup hbdd ⟨u₀, hu₀, rfl⟩
  have hu₀_low : -(-Real.log r₀) ≤ u₀ p - poleHarm p₀ p := by
    simpa [poleHarm] using (abs_le.mp (GreenFamily.pole_bound hu₀ hp)).1
  have hG_eq : greenFunction Ω p₀ r₀ p =
      -sSup ((fun u : X → ℝ => u p) '' GreenFamily Ω p₀ r₀) := rfl
  rw [hG_eq, abs_le]
  constructor <;> dsimp [C] at * <;> linarith

/-- Strict positivity of the Green function in a punctured neighbourhood of the pole. -/
theorem greenFunction_pos_local {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] {Ω : Set X} (hΩ : IsOpen Ω) {p₀ : X} {r₀ : ℝ}
    (hne : (GreenFamily Ω p₀ r₀).Nonempty) :
    ∀ p ∈ chartDisk p₀ r₀ \ {p₀}, 0 < greenFunction Ω p₀ r₀ p := by
  intro p hp
  have hpB : p ∈ chartDisk p₀ r₀ := hp.1
  have hpne : p ≠ p₀ := fun h => hp.2 (by simp [h])
  set e₀ := extChartAt 𝓘(ℂ) p₀ with he₀
  set c₀ := e₀ p₀ with hc₀
  have hdist_lt : ‖e₀ p - c₀‖ < r₀ := by
    have hmem : e₀ p ∈ Metric.ball c₀ r₀ := hpB.2
    have hd : dist (e₀ p) c₀ < r₀ := Metric.mem_ball.mp hmem
    rwa [dist_eq_norm] at hd
  have hsrc : p ∈ e₀.source := hpB.1
  have hdist_pos : 0 < ‖e₀ p - c₀‖ := by
    apply norm_pos_iff.mpr
    intro hzero
    have heq : e₀ p = c₀ := sub_eq_zero.mp hzero
    have := congrArg e₀.symm heq
    rw [e₀.left_inv hsrc, extChartAt_to_inv] at this
    exact hpne this
  have hlog_lt : Real.log ‖e₀ p - c₀‖ < Real.log r₀ :=
    Real.log_lt_log hdist_pos hdist_lt
  have hb := (abs_le.mp (greenFunction_add_poleHarm_bounded (r₀ := r₀) hne p hp)).1
  have hpole_eq : poleHarm p₀ p = Real.log ‖e₀ p - c₀‖ := rfl
  rw [hpole_eq] at hb
  linarith


lemma continuousAt_greenFunction {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hne : (GreenFamily Ω p₀ r₀).Nonempty) {p : X} (hp : p ∈ Ω \ {p₀}) :
    ContinuousAt (fun x => greenFunction Ω p₀ r₀ x) p := by
  obtain ⟨R, hR, hclosedR, hsubR, hharm⟩ :=
    greenFunction_harmonicOn hΩ hr₀ hclosed₀ hne hp
  set e := extChartAt 𝓘(ℂ) p with he
  have hcont_planar : ContinuousAt (fun q => greenFunction Ω p₀ r₀ (e.symm q)) (e p) :=
    hharm.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
  have hcont_e : ContinuousAt e p :=
    (continuousOn_extChartAt (I := 𝓘(ℂ)) p).continuousAt
      ((isOpen_extChartAt_source (I := 𝓘(ℂ)) p).mem_nhds (mem_extChartAt_source p))
  have hcomp : ContinuousAt (fun x => greenFunction Ω p₀ r₀ (e.symm (e x))) p :=
    hcont_planar.comp hcont_e
  have heq : (fun x => greenFunction Ω p₀ r₀ (e.symm (e x))) =ᶠ[𝓝 p]
      (fun x => greenFunction Ω p₀ r₀ x) := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℂ)) p).mem_nhds
      (mem_extChartAt_source p)] with x hx
    rw [e.left_inv hx]
  exact hcomp.congr heq

lemma subharmonicOn_neg_greenFunction {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hne : (GreenFamily Ω p₀ r₀).Nonempty) :
    SubharmonicOn (Ω \ {p₀}) (fun p => -greenFunction Ω p₀ r₀ p) := by
  have hU : IsOpen (Ω \ {p₀}) := hΩ.sdiff isClosed_singleton
  constructor
  · have hcont : ContinuousOn (fun p => -greenFunction Ω p₀ r₀ p) (Ω \ {p₀}) := by
      intro p hp
      have hca := (continuousAt_greenFunction hΩ hr₀ hclosed₀ hne hp).neg
      change ContinuousAt (fun x => -greenFunction Ω p₀ r₀ x) p at hca
      exact hca.continuousWithinAt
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
        have hle : dist w (e p) ≤ R / 2 := Metric.mem_closedBall.mp hw
        linarith
      exact hsubR (extChartAt_symm_mem_chartDisk hclosedR hwball)
    · have hmono : InnerProductSpace.HarmonicOnNhd
          (fun q => greenFunction Ω p₀ r₀ (e.symm q))
          (Metric.ball (e p) (R / 2)) :=
        hharm.mono (Metric.ball_subset_ball (half_le_self hR.le))
      exact HarmonicOnNhd.subharmonicOnPlanar Metric.isOpen_ball hmono.neg

/-- Global strict positivity of the Green function on a connected domain. -/
theorem greenFunction_pos {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hB₀ : chartDisk p₀ r₀ ⊆ Ω)
    (hne : (GreenFamily Ω p₀ r₀).Nonempty)
    (hconn : IsPreconnected (Ω \ {p₀})) :
    ∀ p ∈ Ω \ {p₀}, 0 < greenFunction Ω p₀ r₀ p := by
  intro p hp
  have hnonneg : 0 ≤ greenFunction Ω p₀ r₀ p := greenFunction_nonneg hne hp
  by_contra hnot
  have hzero : greenFunction Ω p₀ r₀ p = 0 := le_antisymm (le_of_not_gt hnot) hnonneg
  have hneg_sub := subharmonicOn_neg_greenFunction hΩ hr₀ hclosed₀ hne
  have hmax : IsMaxOn (fun x => -greenFunction Ω p₀ r₀ x) (Ω \ {p₀}) p := by
    rw [isMaxOn_iff]
    intro y hy
    have hy_nonneg : 0 ≤ greenFunction Ω p₀ r₀ y := greenFunction_nonneg hne hy
    simp [hzero, hy_nonneg]
  have hconst := SubharmonicOn.eq_const_of_isMaxOn
    (hΩ.sdiff isClosed_singleton) hconn hneg_sub hp hmax
  -- construct a point `q` in `chartDisk p₀ r₀ \ {p₀} ⊆ Ω \ {p₀}`
  set e₀ := extChartAt 𝓘(ℂ) p₀ with he₀
  set c₀ := e₀ p₀ with hc₀
  have hopen_t : IsOpen e₀.target := isOpen_extChartAt_target (I := 𝓘(ℂ)) p₀
  have hmem_t : c₀ ∈ e₀.target := mem_extChartAt_target p₀
  obtain ⟨ε, hε, hball_t⟩ := Metric.isOpen_iff.mp hopen_t c₀ hmem_t
  let δ : ℝ := min (ε / 2) (r₀ / 2)
  have hδpos : 0 < δ := lt_min (half_pos hε) (half_pos hr₀)
  let w : ℂ := c₀ + (δ : ℂ)
  have hwnorm : ‖w - c₀‖ = δ := by
    dsimp [w]
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδpos]
  have hw_ball_t : w ∈ Metric.ball c₀ ε := by
    rw [Metric.mem_ball, dist_eq_norm, hwnorm]
    have hδle : δ ≤ ε / 2 := min_le_left _ _
    linarith
  have hw_t : w ∈ e₀.target := hball_t hw_ball_t
  have hw_ball_r : w ∈ Metric.ball c₀ r₀ := by
    rw [Metric.mem_ball, dist_eq_norm, hwnorm]
    have hδle : δ ≤ r₀ / 2 := min_le_right _ _
    linarith
  have hw_ne : w ≠ c₀ := by
    intro h
    have h0 : ‖w - c₀‖ = 0 := by rw [h, sub_self, norm_zero]
    linarith
  let q : X := e₀.symm w
  have hqB : q ∈ chartDisk p₀ r₀ := by
    have hsrc : q ∈ e₀.source := e₀.map_target hw_t
    refine ⟨hsrc, ?_⟩
    change e₀ (e₀.symm w) ∈ Metric.ball c₀ r₀
    rwa [e₀.right_inv hw_t]
  have hqΩ : q ∈ Ω := hB₀ hqB
  have hqne : q ≠ p₀ := by
    intro hq
    apply hw_ne
    calc w = e₀ q := (e₀.right_inv hw_t).symm
      _ = e₀ p₀ := by rw [hq]
      _ = c₀ := rfl
  have hqU : q ∈ Ω \ {p₀} := ⟨hqΩ, by simpa using hqne⟩
  have hqpos : 0 < greenFunction Ω p₀ r₀ q :=
    greenFunction_pos_local hΩ hne q ⟨hqB, by simpa using hqne⟩
  have hqconst := hconst q hqU
  rw [hzero] at hqconst
  linarith


/-! ## Local holomorphic lifts (Stage 2) -/

/-- On a smaller closed disk inside the domain of harmonicity, a real harmonic function is
the real part of a holomorphic function (via the disk Poisson integral and reproduction). -/
lemma exists_holomorphic_re_eq_on_ball {c : ℂ} {R R' : ℝ} (hR : 0 < R) (hRR' : R < R')
    {h : ℂ → ℝ} (hharm : InnerProductSpace.HarmonicOnNhd h (Metric.ball c R')) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball c R) ∧
      ∀ w ∈ Metric.ball c R, (F w).re = h w := by
  have hcont : ContinuousOn h (Metric.closedBall c R) :=
    hharm.continuousOn.mono (Metric.closedBall_subset_ball hRR')
  have hsphere : ContinuousOn h (Metric.sphere c R) :=
    hcont.mono Metric.sphere_subset_closedBall
  obtain ⟨F, hFdiff, hFre⟩ :=
    exists_holomorphic_re_eq_diskPoissonIntegral (c := c) (R := R) hR hsphere
  refine ⟨F, hFdiff, ?_⟩
  intro w hw
  rw [hFre w hw]
  exact diskPoissonIntegral_eq_self hR
    (hharm.mono (Metric.ball_subset_ball hRR'.le)) hcont hw

/-- Every point of `Ω \ {p₀}` has a holomorphic local lift of the Green function on a
canonical chart disk. -/
theorem exists_local_holomorphic_lift {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hne : (GreenFamily Ω p₀ r₀).Nonempty) {p : X} (hp : p ∈ Ω \ {p₀}) :
    ∃ R > 0,
      Metric.closedBall (extChartAt 𝓘(ℂ) p p) R ⊆ (extChartAt 𝓘(ℂ) p).target ∧
      chartDisk p R ⊆ Ω \ {p₀} ∧
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball (extChartAt 𝓘(ℂ) p p) R) ∧
        ∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p p) R,
          (F w).re = greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p).symm w) := by
  obtain ⟨R₀, hR₀, hclosedR₀, hsubR₀, hharm₀⟩ :=
    greenFunction_harmonicOn hΩ hr₀ hclosed₀ hne hp
  set e := extChartAt 𝓘(ℂ) p with he
  have hR : 0 < R₀ / 2 := half_pos hR₀
  refine ⟨R₀ / 2, hR, ?_, ?_, ?_⟩
  · exact (Metric.closedBall_subset_closedBall (half_le_self hR₀.le)).trans
      hclosedR₀
  · exact (chartDisk_mono (half_le_self hR₀.le)).trans hsubR₀
  · obtain ⟨F, hFdiff, hFre⟩ := exists_holomorphic_re_eq_on_ball (c := e p)
      (R := R₀ / 2) (R' := R₀) hR (half_lt_self hR₀) (h := fun w => greenFunction Ω p₀ r₀ (e.symm w)) hharm₀
    exact ⟨F, hFdiff, hFre⟩

/-- On a disk, two holomorphic lifts of the same real harmonic function differ by a purely
imaginary constant. -/
lemma local_holomorphic_lift_unique {c : ℂ} {R : ℝ} (hR : 0 < R) {F₁ F₂ : ℂ → ℂ}
    (hF₁ : DifferentiableOn ℂ F₁ (Metric.ball c R))
    (hF₂ : DifferentiableOn ℂ F₂ (Metric.ball c R))
    (hre : ∀ z ∈ Metric.ball c R, (F₁ z).re = (F₂ z).re) :
    ∃ a : ℝ, ∀ z ∈ Metric.ball c R, F₁ z = F₂ z + (a : ℂ) * I := by
  have hdiff : DifferentiableOn ℂ (fun z => F₁ z - F₂ z) (Metric.ball c R) :=
    hF₁.sub hF₂
  have hana : AnalyticOnNhd ℂ (fun z => F₁ z - F₂ z) (Metric.ball c R) :=
    hdiff.analyticOnNhd Metric.isOpen_ball
  have hre0 : ∀ z ∈ Metric.ball c R, (F₁ z - F₂ z).re = 0 := by
    intro z hz
    simp [hre z hz]
  obtain ⟨a, ha⟩ := AnalyticOnNhd.eq_re_add_const_mul_I_of_re_eq_const hana hre0
    Metric.isOpen_ball (Metric.isConnected_ball hR)
  refine ⟨a, fun z hz => ?_⟩
  have hz' := ha z hz
  have h0 : F₁ z - F₂ z = (a : ℂ) * I := by
    simpa using hz'
  calc F₁ z = (F₁ z - F₂ z) + F₂ z := by ring
    _ = (a : ℂ) * I + F₂ z := by rw [h0]
    _ = F₂ z + (a : ℂ) * I := by ring


/-- Conditional near-pole holomorphic lift: if the bounded harmonic function
`w ↦ G(e₀.symm w) + log ‖w - e₀ p₀‖` extends harmonically across `e₀ p₀` on a chart
ball of radius `r`, then it is the real part of a holomorphic function on the ball of
radius `r / 2`.  The removable-singularity step (producing the harmonic extension from
the boundedness theorem) is not proved unconditionally here. -/
theorem exists_near_pole_holomorphic_lift_of_extension {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {Ω : Set X} {p₀ : X} {r₀ r : ℝ} (hr : 0 < r)
    (hH : ∃ H : ℂ → ℝ,
      InnerProductSpace.HarmonicOnNhd H
        (Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) r) ∧
      ∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) r,
        w ≠ extChartAt 𝓘(ℂ) p₀ p₀ →
        H w = greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p₀).symm w) +
          Real.log ‖w - extChartAt 𝓘(ℂ) p₀ p₀‖) :
    ∃ h₀ : ℂ → ℂ,
      DifferentiableOn ℂ h₀ (Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) (r / 2)) ∧
      ∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) (r / 2),
        w ≠ extChartAt 𝓘(ℂ) p₀ p₀ →
        (h₀ w).re = greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p₀).symm w) +
          Real.log ‖w - extChartAt 𝓘(ℂ) p₀ p₀‖ := by
  obtain ⟨H, hharm, hEq⟩ := hH
  obtain ⟨h₀, hdiff, hre⟩ := exists_holomorphic_re_eq_on_ball
    (c := extChartAt 𝓘(ℂ) p₀ p₀) (R := r / 2) (R' := r)
    (half_pos hr) (half_lt_self hr) hharm
  refine ⟨h₀, hdiff, ?_⟩
  intro w hw hwne
  rw [hre w hw]
  exact hEq w (Metric.ball_subset_ball (half_le_self hr.le) hw) hwne

/-- The local uniformizer `Φ₀(w) = (w - c₀) exp(-h₀(w))` associated to a holomorphic
primitive `h₀` of `G + log ‖· - c₀‖`. -/
noncomputable def localUniformizer (c₀ : ℂ) (h₀ : ℂ → ℂ) (w : ℂ) : ℂ :=
  (w - c₀) * Complex.exp (-h₀ w)

/-- Conditional modulus identity `‖Φ₀(w)‖ = exp(-G(w))`. -/
lemma norm_localUniformizer {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Ω : Set X} {p₀ : X} {r₀ r : ℝ} {h₀ : ℂ → ℂ}
    (hre : ∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) r,
      w ≠ extChartAt 𝓘(ℂ) p₀ p₀ →
      (h₀ w).re = greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p₀).symm w) +
        Real.log ‖w - extChartAt 𝓘(ℂ) p₀ p₀‖)
    {w : ℂ} (hw : w ∈ Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) r)
    (hwne : w ≠ extChartAt 𝓘(ℂ) p₀ p₀) :
    ‖localUniformizer (extChartAt 𝓘(ℂ) p₀ p₀) h₀ w‖ =
      Real.exp (-greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p₀).symm w)) := by
  set c₀ := extChartAt 𝓘(ℂ) p₀ p₀ with hc₀
  set r' := ‖w - c₀‖ with hr'
  have hrpos : 0 < r' := norm_pos_iff.mpr (sub_ne_zero.mpr hwne)
  rw [localUniformizer, norm_mul, Complex.norm_exp]
  have hre_neg : (-h₀ w).re = -(h₀ w).re := by simp
  rw [hre_neg, hre w hw hwne]
  set G : ℝ := greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p₀).symm w) with hG
  have hexp : Real.exp (-(G + Real.log r')) = Real.exp (-G) / r' := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hrpos]
    field_simp
  rw [hexp, ← hr']
  field_simp [hrpos.ne']

end RiemannSurface

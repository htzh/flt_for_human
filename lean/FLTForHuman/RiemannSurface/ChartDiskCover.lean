/-
# Chart-disk covers of a compact complex manifold

This module ports Tier 1 and Tier 2 of the chart-disk-cover foundation needed by the
Riemann-existence programme.  The cover is our project's `Sheaf.FiniteCover X`, indexed by
`Fin n` (not Kirov's abstract index type), and all chart descriptions use the canonical
`extChartAt 𝓘(ℂ) x` chart of the point `x` rather than arbitrary stored chart maps.

## Geometric convention

For a point `x : X`, write `e_x = extChartAt 𝓘(ℂ) x` and `c_x = e_x x` for the coordinate of
`x` in its canonical chart.  The **coordinate disk** of radius `r` about `x` is

  `chartDisk x r = e_x.source ∩ e_x ⁻¹' Metric.ball c_x r`.

A `ChartDiskCover` packages:

* an outer finite cover `toFiniteCover` (`U i = chartDisk (center i) (outerRadius i)`);
* a concentric inner open cover `innerDisk` (`V i = chartDisk (center i) (innerRadius i)`);
* `0 < innerRadius i < outerRadius i`;
* the closed outer coordinate ball lies in the chart target.

The inner disks are the ones used to cover `X` in compactness arguments; the outer disks give
the extra room for later analytic extension/cutoff arguments.  The outer cover is the
`FiniteCover` consumed by `Sheaves.lean` / `SixTerm.lean` through `𝒟.toFiniteCover` (and the
`𝒟.U i` notation), while `𝒟.innerDisk i` is the shrunk cover.

## Contents

* `exists_radius_disk_subset`: the local shrinking lemma (from Kirov's
  `ChartDiskRefinement.lean`);
* `ChartDiskCover` and its basic access/simplification lemmas;
* `exists_chartDiskCover`: existence on a compact T2 complex manifold;
* multi-point isolation `exists_isolating`, and the neighborhood/refinement variant
  `exists_isolatingWithin`.
-/
module

public import FLTForHuman.RiemannSurface.Sheaves
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open TopologicalSpace

namespace RiemannSurface

open RiemannSurface.Sheaf

/-! ## Canonical coordinate disks -/

section ChartDisk

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The coordinate disk of radius `r` about `x`, described in the canonical chart
`extChartAt 𝓘(ℂ) x`: the chart source intersected with the preimage of the coordinate ball
centred at the chart coordinate of `x`. -/
def chartDisk (x : X) (r : ℝ) : Set X :=
  (extChartAt 𝓘(ℂ) x).source ∩
    (extChartAt 𝓘(ℂ) x) ⁻¹' Metric.ball (extChartAt 𝓘(ℂ) x x) r

/-- A coordinate disk is open: it is the intersection of the (open) chart source with the
preimage of an open ball under the continuous-on-source chart. -/
lemma isOpen_chartDisk (x : X) (r : ℝ) : IsOpen (chartDisk x r) := by
  unfold chartDisk
  exact (continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) Metric.isOpen_ball

/-- A coordinate disk as an open set of `X`. -/
def chartDiskOpen (x : X) (r : ℝ) : Opens X :=
  ⟨chartDisk x r, isOpen_chartDisk x r⟩

@[simp] lemma coe_chartDiskOpen (x : X) (r : ℝ) :
    ((chartDiskOpen x r : Opens X) : Set X) = chartDisk x r := rfl

lemma mem_chartDisk_iff {x y : X} {r : ℝ} :
    y ∈ chartDisk x r ↔
      y ∈ (extChartAt 𝓘(ℂ) x).source ∧
        (extChartAt 𝓘(ℂ) x) y ∈ Metric.ball (extChartAt 𝓘(ℂ) x x) r :=
  Iff.rfl

lemma center_mem_chartDisk {x : X} {r : ℝ} (hr : 0 < r) : x ∈ chartDisk x r :=
  ⟨mem_extChartAt_source x, by
    simp only [Set.mem_preimage]
    exact Metric.mem_ball_self hr⟩

lemma chartDisk_subset_source (x : X) (r : ℝ) :
    chartDisk x r ⊆ (extChartAt 𝓘(ℂ) x).source :=
  Set.inter_subset_left

lemma chartDisk_mono {x : X} {r R : ℝ} (hrR : r ≤ R) :
    chartDisk x r ⊆ chartDisk x R := by
  rintro y ⟨hysrc, hyball⟩
  exact ⟨hysrc, Metric.ball_subset_ball hrR hyball⟩

end ChartDisk

/-! ## The local shrinking lemma -/

section Shrinking

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- **Local shrinking lemma.**  For `x : X` and an open neighborhood `V` of `x`, there is a
positive radius `ρ` such that the closed coordinate ball of radius `ρ` about the chart
coordinate of `x` lies in the canonical chart target, and the coordinate-disk preimage of the
open ball of radius `ρ` lies in `V`.

This is the direct adaptation of Kirov's `exists_radius_disk_subset` to `𝓘(ℂ)`.  The proof
uses continuity of the inverse chart at `c = e_x x` (which maps to `x ∈ V`) together with
openness of the chart target. -/
theorem exists_radius_disk_subset (x : X) (V : Set X) (hVopen : IsOpen V) (hxV : x ∈ V) :
    ∃ ρ > 0,
      Metric.closedBall (extChartAt 𝓘(ℂ) x x) ρ ⊆ (extChartAt 𝓘(ℂ) x).target ∧
      chartDisk x ρ ⊆ V := by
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

/-- A radius strictly larger than `r` whose closed coordinate ball still lies in the chart
target.  This is Kirov's `exists_bumpOuterRadius`: the closed ball of radius `r` is compact
inside the open chart target, so an open `δ`-thickening of it (equivalently a slightly larger
closed ball) still lies in the target. -/
theorem exists_outerRadius_closedBall_subset_target (x : X) {r : ℝ}
    (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) x x) r ⊆ (extChartAt 𝓘(ℂ) x).target) :
    ∃ R, r < R ∧
      Metric.closedBall (extChartAt 𝓘(ℂ) x x) R ⊆ (extChartAt 𝓘(ℂ) x).target := by
  obtain ⟨δ, δpos, hδ⟩ :=
    (isCompact_closedBall (extChartAt 𝓘(ℂ) x x) r).exists_cthickening_subset_open
      (isOpen_extChartAt_target (I := 𝓘(ℂ)) x) hclosed
  refine ⟨δ + r, by linarith, ?_⟩
  rwa [cthickening_closedBall (by linarith) hr.le] at hδ

end Shrinking

/-! ## The `ChartDiskCover` structure -/

/-- A finite chart-disk cover of a complex manifold `X`.

The index type of the underlying `FiniteCover X` is `Fin n`.  Each index `i` carries a centre
`center i : X`, an inner radius and a strictly larger outer radius, both positive.  The outer
cover set `U i` and the inner disk `innerDisk i` are *definitionally* the canonical coordinate
disks `chartDisk (center i) (outerRadius i)` and `chartDisk (center i) (innerRadius i)` via the
equality fields `outerDisk_eq` and `innerDisk_eq`.  We store the sets as `Opens X` so the
existing `FiniteCover`/`SixTerm` API applies through `toFiniteCover` and `U i`.

The structure itself assumes no separation, compactness, or connectedness.  Existence theorems
below require `[T2Space X] [CompactSpace X]` (and the charted/manifold structure). -/
structure ChartDiskCover (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] where
  /-- The underlying outer finite cover. -/
  toFiniteCover : FiniteCover X
  /-- The centre point of each chart disk. -/
  center : Fin toFiniteCover.n → X
  /-- The outer radius of each chart disk. -/
  outerRadius : Fin toFiniteCover.n → ℝ
  /-- The inner (shrunk) radius of each chart disk. -/
  innerRadius : Fin toFiniteCover.n → ℝ
  /-- Inner radii are positive. -/
  innerRadius_pos : ∀ i, 0 < innerRadius i
  /-- The inner radius is strictly smaller than the outer radius. -/
  innerRadius_lt_outerRadius : ∀ i, innerRadius i < outerRadius i
  /-- The outer cover set is the canonical coordinate disk of the outer radius. -/
  outerDisk_eq : ∀ i, toFiniteCover.U i = chartDiskOpen (center i) (outerRadius i)
  /-- The inner open cover sets. -/
  innerDisk : Fin toFiniteCover.n → Opens X
  /-- The inner set is the canonical coordinate disk of the inner radius. -/
  innerDisk_eq : ∀ i, innerDisk i = chartDiskOpen (center i) (innerRadius i)
  /-- The closed outer coordinate ball lies in the canonical chart target. -/
  closedBall_outer_subset_target : ∀ i,
    Metric.closedBall (extChartAt 𝓘(ℂ) (center i) (center i)) (outerRadius i) ⊆
      (extChartAt 𝓘(ℂ) (center i)).target
  /-- The inner disks cover `X`. -/
  inner_covers : (⨆ i, innerDisk i) = ⊤

namespace ChartDiskCover

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-- The number of charts, an abbreviation for the underlying `FiniteCover` index size. -/
abbrev n (𝒟 : ChartDiskCover X) : ℕ := 𝒟.toFiniteCover.n

/-- The outer cover set, an abbreviation for `𝒟.toFiniteCover.U`. -/
abbrev U (𝒟 : ChartDiskCover X) : Fin 𝒟.n → Opens X := 𝒟.toFiniteCover.U

/-- The outer cover sets cover `X`. -/
theorem outer_covers (𝒟 : ChartDiskCover X) : (⨆ i, 𝒟.U i) = ⊤ :=
  𝒟.toFiniteCover.covers

/-- The **inner** disks packaged as a `FiniteCover`.  Per the design convention, this is
the working finite cover for the analytic layers (`AnalyticOD`, `CechMontel`); the stored
`toFiniteCover` of this first-pass structure is the outer cover, and `innerFiniteCover`
exposes the shrunk cover `V_i` for those layers. -/
def innerFiniteCover (𝒟 : ChartDiskCover X) : FiniteCover X where
  n := 𝒟.n
  U := 𝒟.innerDisk
  covers := 𝒟.inner_covers

/-- An explicit name for the outer cover stored in `toFiniteCover`. -/
abbrev outerFiniteCover (𝒟 : ChartDiskCover X) : FiniteCover X := 𝒟.toFiniteCover

@[simp] lemma innerFiniteCover_n (𝒟 : ChartDiskCover X) :
    𝒟.innerFiniteCover.n = 𝒟.n := rfl

@[simp] lemma innerFiniteCover_U (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) :
    𝒟.innerFiniteCover.U i = 𝒟.innerDisk i := rfl

@[simp] lemma coe_U (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) :
    ((𝒟.U i : Opens X) : Set X) = chartDisk (𝒟.center i) (𝒟.outerRadius i) := by
  rw [show 𝒟.U i = 𝒟.toFiniteCover.U i from rfl, 𝒟.outerDisk_eq i]
  rfl

@[simp] lemma coe_innerDisk (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) :
    ((𝒟.innerDisk i : Opens X) : Set X) =
      chartDisk (𝒟.center i) (𝒟.innerRadius i) := by
  rw [𝒟.innerDisk_eq i]
  rfl

lemma outerRadius_pos (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) : 0 < 𝒟.outerRadius i :=
  lt_trans (𝒟.innerRadius_pos i) (𝒟.innerRadius_lt_outerRadius i)

/-- Membership in the outer disk, unfolded to the canonical chart description. -/
lemma mem_U_iff {𝒟 : ChartDiskCover X} {i : Fin 𝒟.n} {y : X} :
    y ∈ (𝒟.U i : Set X) ↔
      y ∈ (extChartAt 𝓘(ℂ) (𝒟.center i)).source ∧
        (extChartAt 𝓘(ℂ) (𝒟.center i)) y ∈
          Metric.ball (extChartAt 𝓘(ℂ) (𝒟.center i) (𝒟.center i)) (𝒟.outerRadius i) := by
  rw [coe_U]
  rfl

/-- Membership in the inner disk, unfolded to the canonical chart description. -/
lemma mem_innerDisk_iff {𝒟 : ChartDiskCover X} {i : Fin 𝒟.n} {y : X} :
    y ∈ (𝒟.innerDisk i : Set X) ↔
      y ∈ (extChartAt 𝓘(ℂ) (𝒟.center i)).source ∧
        (extChartAt 𝓘(ℂ) (𝒟.center i)) y ∈
          Metric.ball (extChartAt 𝓘(ℂ) (𝒟.center i) (𝒟.center i)) (𝒟.innerRadius i) := by
  rw [coe_innerDisk]
  rfl

lemma center_mem_U (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) :
    𝒟.center i ∈ (𝒟.U i : Set X) := by
  rw [coe_U]
  exact center_mem_chartDisk (𝒟.outerRadius_pos i)

lemma center_mem_innerDisk (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) :
    𝒟.center i ∈ (𝒟.innerDisk i : Set X) := by
  rw [coe_innerDisk]
  exact center_mem_chartDisk (𝒟.innerRadius_pos i)

lemma subset_chart_source (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) :
    ((𝒟.U i : Opens X) : Set X) ⊆ (extChartAt 𝓘(ℂ) (𝒟.center i)).source := by
  rw [coe_U]
  exact chartDisk_subset_source _ _

lemma inner_subset_chart_source (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) :
    ((𝒟.innerDisk i : Opens X) : Set X) ⊆ (extChartAt 𝓘(ℂ) (𝒟.center i)).source := by
  rw [coe_innerDisk]
  exact chartDisk_subset_source _ _

/-- Inner disks are contained in the corresponding outer disks. -/
lemma inner_subset_outer (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) :
    ((𝒟.innerDisk i : Opens X) : Set X) ⊆ ((𝒟.U i : Opens X) : Set X) := by
  rw [coe_innerDisk, coe_U]
  exact chartDisk_mono (le_of_lt (𝒟.innerRadius_lt_outerRadius i))

/-- The closed inner ball also lies in the chart target (it is contained in the closed outer
ball). -/
lemma closedBall_inner_subset_target (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) :
    Metric.closedBall (extChartAt 𝓘(ℂ) (𝒟.center i) (𝒟.center i)) (𝒟.innerRadius i) ⊆
      (extChartAt 𝓘(ℂ) (𝒟.center i)).target := by
  refine (Metric.closedBall_subset_closedBall
    (le_of_lt (𝒟.innerRadius_lt_outerRadius i))).trans
    (𝒟.closedBall_outer_subset_target i)

/-- A point of `X` lies in some inner disk. -/
lemma exists_mem_innerDisk (𝒟 : ChartDiskCover X) (x : X) :
    ∃ i : Fin 𝒟.n, x ∈ (𝒟.innerDisk i : Set X) := by
  have hx : x ∈ ((⨆ i, (𝒟.innerDisk i : Opens X) : Opens X) : Set X) := by
    rw [𝒟.inner_covers]
    trivial
  rw [Opens.coe_iSup, Set.mem_iUnion] at hx
  rcases hx with ⟨i, hi⟩
  exact ⟨i, hi⟩

/-- A point of `X` lies in some outer chart (the outer cover is a cover). -/
lemma exists_mem_U (𝒟 : ChartDiskCover X) (x : X) :
    ∃ i : Fin 𝒟.n, x ∈ (𝒟.U i : Set X) := by
  have hx : x ∈ ((⨆ i, (𝒟.U i : Opens X) : Opens X) : Set X) := by
    rw [𝒟.outer_covers]
    trivial
  rw [Opens.coe_iSup, Set.mem_iUnion] at hx
  exact hx

end ChartDiskCover

/-! ## Existence (Tier 1) -/

section Existence

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The per-point local data used in the compactness construction: for every `x` there is a
positive inner radius whose closed coordinate ball lies in the chart target, and a strictly
larger outer radius whose closed coordinate ball also lies in the chart target. -/
theorem exists_local_radii (x : X) :
    ∃ (ri ro : ℝ), 0 < ri ∧ ri < ro ∧
      Metric.closedBall (extChartAt 𝓘(ℂ) x x) ro ⊆ (extChartAt 𝓘(ℂ) x).target ∧
      chartDisk x ri ⊆ chartDisk x ro := by
  obtain ⟨ri, hripos, hclosed, -⟩ :=
    exists_radius_disk_subset x Set.univ isOpen_univ trivial
  obtain ⟨ro, hri_ro, hclosed_ro⟩ :=
    exists_outerRadius_closedBall_subset_target x hripos hclosed
  exact ⟨ri, ro, hripos, hri_ro, hclosed_ro, chartDisk_mono (le_of_lt hri_ro)⟩

/-- **Existence of a `ChartDiskCover`.**  On a compact T2 complex manifold, choose for each
point a small coordinate disk (inner radius) whose closed coordinate ball lies in the chart
target, enlarge slightly to an outer radius still with closed ball in the target, extract a
finite subcover from the inner disks by compactness, and index it by `Fin n` through
`Finset.equivFin`. -/
theorem exists_chartDiskCover :
    ∃ 𝒟 : ChartDiskCover X, (⨆ i, 𝒟.innerDisk i) = ⊤ := by
  -- Per-point radii (inner and outer).
  choose ri ro hripos hri_lt_ro hro_closed _
    using (fun x : X => exists_local_radii (X := X) x)
  -- The inner coordinate disks form an open cover of `X`.
  have hcov : Set.univ ⊆ ⋃ x : X, chartDisk x (ri x) := fun y _ =>
    Set.mem_iUnion.mpr ⟨y, center_mem_chartDisk (hripos y)⟩
  obtain ⟨s, hs⟩ := IsCompact.elim_finite_subcover isCompact_univ
    (fun x : X => chartDisk x (ri x))
    (fun x => by
      unfold chartDisk
      exact (continuousOn_extChartAt x).isOpen_inter_preimage
        (isOpen_extChartAt_source x) Metric.isOpen_ball)
    hcov
  have hscovers : (⋃ x ∈ s, chartDisk x (ri x)) = Set.univ :=
    Set.eq_univ_of_univ_subset hs
  -- Index the finite set `s` of centres by `Fin s.card`.
  let center : Fin s.card → X := fun i => (s.equivFin.symm i : X)
  have hcenter_surj : ∀ x ∈ s, ∃ i : Fin s.card, center i = x := by
    intro x hx
    refine ⟨s.equivFin ⟨x, hx⟩, ?_⟩
    simp [center]
  -- The finite union of inner disks over `s`, reindexed by `Fin s.card`.
  have hunion :
      (⋃ i : Fin s.card, chartDisk (center i) (ri (center i))) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    intro y hy
    have hy' : y ∈ ⋃ x ∈ s, chartDisk x (ri x) := by rw [hscovers]; trivial
    simp only [Set.mem_iUnion, exists_prop] at hy'
    rcases hy' with ⟨x, hx, hyx⟩
    obtain ⟨i, rfl⟩ := hcenter_surj x hx
    rw [Set.mem_iUnion]
    exact ⟨i, hyx⟩
  -- Assemble the cover.
  let 𝒟 : ChartDiskCover X :=
    { toFiniteCover :=
        { n := s.card
          U := fun i => chartDiskOpen (center i) (ro (center i))
          covers := by
            rw [← Opens.coe_inj, Opens.coe_iSup]
            show (⋃ i : Fin s.card, chartDisk (center i) (ro (center i))) = Set.univ
            apply Set.eq_univ_of_univ_subset
            intro y hy
            have hy' : y ∈ ⋃ i : Fin s.card, chartDisk (center i) (ri (center i)) := by
              rw [hunion]; trivial
            rw [Set.mem_iUnion] at hy'
            rcases hy' with ⟨i, hyi⟩
            rw [Set.mem_iUnion]
            exact ⟨i, chartDisk_mono (le_of_lt (hri_lt_ro (center i))) hyi⟩ }
      center := center
      outerRadius := fun i => ro (center i)
      innerRadius := fun i => ri (center i)
      innerRadius_pos := fun i => hripos (center i)
      innerRadius_lt_outerRadius := fun i => hri_lt_ro (center i)
      outerDisk_eq := fun i => rfl
      innerDisk := fun i => chartDiskOpen (center i) (ri (center i))
      innerDisk_eq := fun i => rfl
      closedBall_outer_subset_target := fun i => hro_closed (center i)
      inner_covers := by
        rw [← Opens.coe_inj, Opens.coe_iSup]
        show (⋃ i : Fin s.card, chartDisk (center i) (ri (center i))) = Set.univ
        exact hunion }
  exact ⟨𝒟, 𝒟.inner_covers⟩

/-- Convenient nonempty-existence form. -/
theorem nonempty_chartDiskCover : Nonempty (ChartDiskCover X) :=
  let ⟨𝒟, _⟩ := exists_chartDiskCover (X := X)
  ⟨𝒟⟩

end Existence

/-! ## Multi-point isolation (Tier 2) -/

section Isolation

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- **Isolation from an allowed-neighborhood family.**

Suppose each point `x` of `X` is given an open set `allowed x` containing `x`.  Suppose:
* the allowed sets of distinct points of a finite set `S` are pairwise disjoint;
* for `x ∉ S`, `allowed x` avoids `S`.

Then there is a `ChartDiskCover` with an injection `idx : S → Fin 𝒟.n`, where the chart at
`idx P` is centered at `P`, its outer disk lies in `allowed P`, and the charts at indices
outside the image of `idx` avoid `S`.  All inner disks still cover `X`.

The chart blocks are laid out as `Fin (S.card + t.card)`: the first `S.card` indices are
the isolated points of `S` (through `Finset.equivFin`), and the remaining indices come from
the finite subcover of the compact complement of the isolated inner disks.  For each
isolated point, the shrinking lemma gives a radius `rS P` with the full disk in
`allowed P`; we use `rS P` as the *outer* radius and `rS P / 2` as the *inner* radius.  For
the complement points the same convention is used. -/
theorem exists_isolating_of_allowed
    (S : Finset X) (allowed : X → Set X)
    (hallowed_open : ∀ x : X, IsOpen (allowed x))
    (hmem_allowed : ∀ x : X, x ∈ allowed x)
    (hdisj_allowed : ∀ P Q : S, P ≠ Q →
      Disjoint (allowed (P : X)) (allowed (Q : X)))
    (havoid_allowed : ∀ x : X, x ∉ S → allowed x ⊆ (S : Set X)ᶜ) :
    ∃ (𝒟 : ChartDiskCover X) (idx : S → Fin 𝒟.n),
      Function.Injective idx ∧
      (∀ P : S, 𝒟.center (idx P) = (P : X)) ∧
      (∀ P Q : S, P ≠ Q →
        Disjoint ((𝒟.U (idx P) : Opens X) : Set X)
                 ((𝒟.U (idx Q) : Opens X) : Set X)) ∧
      (∀ P Q : S, P ≠ Q →
        Disjoint ((𝒟.innerDisk (idx P) : Opens X) : Set X)
                 ((𝒟.innerDisk (idx Q) : Opens X) : Set X)) ∧
      (∀ i : Fin 𝒟.n, i ∉ Set.range idx →
        ∀ P : S, (P : X) ∉ ((𝒟.U i : Opens X) : Set X)) ∧
      (∀ i : Fin 𝒟.n,
        ((𝒟.U i : Opens X) : Set X) ⊆ allowed (𝒟.center i)) ∧
      (⨆ i, 𝒟.innerDisk i) = ⊤ := by
  classical
  -- Step 1: shrink a coordinate disk at each point of `S` into its allowed set.
  have hSdata : ∀ P : S, ∃ r > 0,
      Metric.closedBall (extChartAt 𝓘(ℂ) (P : X) (P : X)) r ⊆
        (extChartAt 𝓘(ℂ) (P : X)).target ∧
      chartDisk (P : X) r ⊆ allowed (P : X) :=
    fun P => exists_radius_disk_subset (P : X) (allowed (P : X))
      (hallowed_open (P : X)) (hmem_allowed (P : X))
  choose rS hrSpos hrSclosed hrSsub using hSdata
  -- The isolated inner disks use the half radii; their outer disks use the full radius.
  let isoInnerUnion : Set X :=
    ⋃ P : S, chartDisk (P : X) (rS P / 2)
  have hisoInnerOpen : IsOpen isoInnerUnion := by
    unfold isoInnerUnion
    exact isOpen_iUnion (fun P => isOpen_chartDisk (P : X) (rS P / 2))
  -- The compact complement of the isolated inner disks.
  let K : Set X := isoInnerUnionᶜ
  have hKclosed : IsClosed K := hisoInnerOpen.isClosed_compl
  have hKcompact : IsCompact K := hKclosed.isCompact
  -- Every point of `S` lies in its own isolated inner disk, hence outside `K`.
  have hKS : ∀ P : S, (P : X) ∉ K := by
    intro P hPK
    have hmem : (P : X) ∈ isoInnerUnion := by
      unfold isoInnerUnion
      rw [Set.mem_iUnion]
      exact ⟨P, center_mem_chartDisk (half_pos (hrSpos P))⟩
    exact hPK hmem
  have hKsub : K ⊆ (S : Set X)ᶜ := by
    intro x hx hxS
    exact hKS ⟨x, hxS⟩ hx
  -- Step 2: shrink a coordinate disk at every point of `K` into its allowed set.
  have hKdata : ∀ x : K, ∃ r > 0,
      Metric.closedBall (extChartAt 𝓘(ℂ) (x : X) (x : X)) r ⊆
        (extChartAt 𝓘(ℂ) (x : X)).target ∧
      chartDisk (x : X) r ⊆ allowed (x : X) :=
    fun x => exists_radius_disk_subset (x : X) (allowed (x : X))
      (hallowed_open (x : X)) (hmem_allowed (x : X))
  choose rK hrKpos hrKclosed hrKsub using hKdata
  -- The inner disks of radius `rK x / 2` cover `K`; extract a finite subcover.
  have hKcov : K ⊆ ⋃ x : K, chartDisk (x : X) (rK x / 2) := by
    intro y hyK
    rw [Set.mem_iUnion]
    exact ⟨⟨y, hyK⟩, center_mem_chartDisk (half_pos (hrKpos ⟨y, hyK⟩))⟩
  obtain ⟨tK, htKcover⟩ := hKcompact.elim_finite_subcover
    (fun x : K => chartDisk (x : X) (rK x / 2))
    (fun x => isOpen_chartDisk (x : X) _) hKcov
  -- Indexing data.  First block: the points of `S`.  Second block: the centres from `tK`.
  let n : ℕ := S.card + tK.card
  let idx : S → Fin n := fun P => Fin.castAdd tK.card (S.equivFin P)
  let tPoint : Fin tK.card → K := fun j => (tK.equivFin.symm j).1
  let centerFin : Fin n → X :=
    Fin.addCases
      (fun i : Fin S.card => (S.equivFin.symm i : X))
      (fun j : Fin tK.card => (tPoint j : X))
  let outerRadiusFin : Fin n → ℝ :=
    Fin.addCases
      (fun i : Fin S.card => rS (S.equivFin.symm i))
      (fun j : Fin tK.card => rK (tPoint j))
  let innerRadiusFin : Fin n → ℝ :=
    Fin.addCases
      (fun i : Fin S.card => rS (S.equivFin.symm i) / 2)
      (fun j : Fin tK.card => rK (tPoint j) / 2)
  -- Basic block computations.
  have hcenter_cast (i : Fin S.card) :
      centerFin (Fin.castAdd tK.card i) = (S.equivFin.symm i : X) := by
    simp [centerFin, Fin.addCases_left]
  have hcenter_nat (j : Fin tK.card) :
      centerFin (Fin.natAdd S.card j) = (tPoint j : X) := by
    simp [centerFin, tPoint, Fin.addCases_right]
  have houter_cast (i : Fin S.card) :
      outerRadiusFin (Fin.castAdd tK.card i) = rS (S.equivFin.symm i) := by
    simp [outerRadiusFin, Fin.addCases_left]
  have houter_nat (j : Fin tK.card) :
      outerRadiusFin (Fin.natAdd S.card j) = rK (tPoint j) := by
    simp [outerRadiusFin, tPoint, Fin.addCases_right]
  have hinner_cast (i : Fin S.card) :
      innerRadiusFin (Fin.castAdd tK.card i) = rS (S.equivFin.symm i) / 2 := by
    simp [innerRadiusFin, Fin.addCases_left]
  have hinner_nat (j : Fin tK.card) :
      innerRadiusFin (Fin.natAdd S.card j) = rK (tPoint j) / 2 := by
    simp [innerRadiusFin, tPoint, Fin.addCases_right]
  have hidx_center (P : S) : centerFin (idx P) = (P : X) := by
    have h := hcenter_cast (S.equivFin P)
    change centerFin (Fin.castAdd tK.card (S.equivFin P)) = (P : X)
    rw [h]
    simp
  have hidx_inner (P : S) : innerRadiusFin (idx P) = rS P / 2 := by
    have h := hinner_cast (S.equivFin P)
    change innerRadiusFin (Fin.castAdd tK.card (S.equivFin P)) = rS P / 2
    rw [h]
    simp
  have hidx_outer (P : S) : outerRadiusFin (idx P) = rS P := by
    have h := houter_cast (S.equivFin P)
    change outerRadiusFin (Fin.castAdd tK.card (S.equivFin P)) = rS P
    rw [h]
    simp
  -- Each inner disk is contained in its outer disk.
  have hinner_le_outer : ∀ i : Fin n,
      chartDisk (centerFin i) (innerRadiusFin i) ⊆
        chartDisk (centerFin i) (outerRadiusFin i) := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro a
      rw [hcenter_cast a, hinner_cast a, houter_cast a]
      exact chartDisk_mono
        (le_of_lt (half_lt_self (hrSpos (S.equivFin.symm a))))
    · intro b
      rw [hcenter_nat b, hinner_nat b, houter_nat b]
      exact chartDisk_mono (le_of_lt (half_lt_self (hrKpos (tPoint b))))
  -- Inner radii are positive and strictly smaller than outer radii.
  have hinner_pos : ∀ i : Fin n, 0 < innerRadiusFin i := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro a
      rw [hinner_cast a]
      exact half_pos (hrSpos (S.equivFin.symm a))
    · intro b
      rw [hinner_nat b]
      exact half_pos (hrKpos (tPoint b))
  have hinner_lt_outer : ∀ i : Fin n, innerRadiusFin i < outerRadiusFin i := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro a
      rw [hinner_cast a, houter_cast a]
      exact half_lt_self (hrSpos (S.equivFin.symm a))
    · intro b
      rw [hinner_nat b, houter_nat b]
      exact half_lt_self (hrKpos (tPoint b))
  -- The closed outer coordinate ball lies in the canonical chart target.
  have hclosed_outer : ∀ i : Fin n,
      Metric.closedBall (extChartAt 𝓘(ℂ) (centerFin i) (centerFin i))
        (outerRadiusFin i) ⊆ (extChartAt 𝓘(ℂ) (centerFin i)).target := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro a
      rw [hcenter_cast a, houter_cast a]
      exact hrSclosed (S.equivFin.symm a)
    · intro b
      rw [hcenter_nat b, houter_nat b]
      exact hrKclosed (tPoint b)
  -- The inner disks cover `X`.
  have hinner_cover_set :
      (⋃ i : Fin n, chartDisk (centerFin i) (innerRadiusFin i)) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    intro y hy
    rw [Set.mem_iUnion]
    by_cases hyK : y ∈ K
    · -- `y` is in the compact complement: use the finite subcover `tK`.
      have hycov : y ∈ ⋃ x ∈ tK, chartDisk (x : X) (rK x / 2) := htKcover hyK
      simp only [Set.mem_iUnion, exists_prop] at hycov
      rcases hycov with ⟨x, hxtK, hyx⟩
      let j : Fin tK.card := tK.equivFin ⟨x, hxtK⟩
      refine ⟨Fin.natAdd S.card j, ?_⟩
      have hcenter' : centerFin (Fin.natAdd S.card j) = (x : X) := by
        rw [hcenter_nat j]
        congr 1
        simp [tPoint, j]
      have hinner' : innerRadiusFin (Fin.natAdd S.card j) = rK x / 2 := by
        rw [hinner_nat j]
        congr 1
        simp [tPoint, j]
      rw [hcenter', hinner']
      exact hyx
    · -- `y` lies in some isolated inner disk.
      have hyIso : y ∈ isoInnerUnion := by
        by_contra hnot
        exact hyK hnot
      simp only [isoInnerUnion, Set.mem_iUnion] at hyIso
      rcases hyIso with ⟨P, hyP⟩
      refine ⟨idx P, ?_⟩
      rw [hidx_center P, hidx_inner P]
      exact hyP
  -- The outer disks also cover `X`, since inner disks sit inside outer disks.
  have houter_cover_set :
      (⋃ i : Fin n, chartDisk (centerFin i) (outerRadiusFin i)) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    intro y hy
    have hy' : y ∈ ⋃ i : Fin n, chartDisk (centerFin i) (innerRadiusFin i) := by
      rw [hinner_cover_set]
      trivial
    simp only [Set.mem_iUnion] at hy'
    rcases hy' with ⟨i, hyi⟩
    rw [Set.mem_iUnion]
    exact ⟨i, hinner_le_outer i hyi⟩
  -- Every chart disk lies in the allowed set of its centre.
  have houter_subset_allowed : ∀ i : Fin n,
      chartDisk (centerFin i) (outerRadiusFin i) ⊆ allowed (centerFin i) := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro a
      rw [hcenter_cast a, houter_cast a]
      exact hrSsub (S.equivFin.symm a)
    · intro b
      rw [hcenter_nat b, houter_nat b]
      exact hrKsub (tPoint b)
  -- Assemble the cover.
  let 𝒟 : ChartDiskCover X :=
    { toFiniteCover :=
        { n := n
          U := fun i => chartDiskOpen (centerFin i) (outerRadiusFin i)
          covers := by
            rw [← Opens.coe_inj, Opens.coe_iSup]
            simpa [coe_chartDiskOpen] using houter_cover_set }
      center := centerFin
      outerRadius := outerRadiusFin
      innerRadius := innerRadiusFin
      innerRadius_pos := hinner_pos
      innerRadius_lt_outerRadius := hinner_lt_outer
      outerDisk_eq := fun i => rfl
      innerDisk := fun i => chartDiskOpen (centerFin i) (innerRadiusFin i)
      innerDisk_eq := fun i => rfl
      closedBall_outer_subset_target := hclosed_outer
      inner_covers := by
        rw [← Opens.coe_inj, Opens.coe_iSup]
        simpa [coe_chartDiskOpen] using hinner_cover_set }
  -- Properties of the assembled cover.
  have hcenter_idx : ∀ P : S, 𝒟.center (idx P) = (P : X) := by
    intro P
    exact hidx_center P
  have hU_allowed : ∀ i : Fin 𝒟.n,
      ((𝒟.U i : Opens X) : Set X) ⊆ allowed (𝒟.center i) := by
    intro i
    have h := houter_subset_allowed i
    simpa [𝒟, ChartDiskCover.U, centerFin, outerRadiusFin] using h
  have hU_disj : ∀ P Q : S, P ≠ Q →
      Disjoint ((𝒟.U (idx P) : Opens X) : Set X)
               ((𝒟.U (idx Q) : Opens X) : Set X) := by
    intro P Q hne
    have hsubP : ((𝒟.U (idx P) : Opens X) : Set X) ⊆ allowed (P : X) := by
      have := hU_allowed (idx P)
      rwa [hcenter_idx P] at this
    have hsubQ : ((𝒟.U (idx Q) : Opens X) : Set X) ⊆ allowed (Q : X) := by
      have := hU_allowed (idx Q)
      rwa [hcenter_idx Q] at this
    exact Set.disjoint_of_subset_left hsubP
      (Set.disjoint_of_subset_right hsubQ (hdisj_allowed P Q hne))
  have hV_disj : ∀ P Q : S, P ≠ Q →
      Disjoint ((𝒟.innerDisk (idx P) : Opens X) : Set X)
               ((𝒟.innerDisk (idx Q) : Opens X) : Set X) := by
    intro P Q hne
    exact Set.disjoint_of_subset_left (𝒟.inner_subset_outer (idx P))
      (Set.disjoint_of_subset_right (𝒟.inner_subset_outer (idx Q)) (hU_disj P Q hne))
  have hidx_injective : Function.Injective idx := by
    intro P Q h
    have hval : (S.equivFin P).val = (S.equivFin Q).val := by
      have := congrArg Fin.val h
      simpa [idx] using this
    have hfin : S.equivFin P = S.equivFin Q := Fin.ext hval
    exact S.equivFin.injective hfin
  have hnonimage : ∀ i : Fin 𝒟.n, i ∉ Set.range idx →
      ∀ P : S, (P : X) ∉ ((𝒟.U i : Opens X) : Set X) := by
    -- Prove the statement first for the raw chart disks indexed by `Fin n`.
    have hraw : ∀ i : Fin n, i ∉ Set.range idx →
        ∀ P : S, (P : X) ∉ chartDisk (centerFin i) (outerRadiusFin i) := by
      intro i
      refine Fin.addCases (motive := fun i : Fin n => i ∉ Set.range idx →
          ∀ P : S, (P : X) ∉ chartDisk (centerFin i) (outerRadiusFin i)) ?_ ?_ i
      · intro a hnotmem P hmem
        apply hnotmem
        refine ⟨S.equivFin.symm a, ?_⟩
        simp [idx]
      · intro b _ P hmem
        have hcenterK : (tPoint b : X) ∈ K := (tPoint b).2
        have hcenterNotS : (tPoint b : X) ∉ S := fun hS => hKsub hcenterK hS
        have hsub : chartDisk (centerFin (Fin.natAdd S.card b))
            (outerRadiusFin (Fin.natAdd S.card b)) ⊆ allowed (tPoint b : X) := by
          rw [hcenter_nat b, houter_nat b]
          exact hrKsub (tPoint b)
        have hsubS : allowed (tPoint b : X) ⊆ (S : Set X)ᶜ :=
          havoid_allowed _ hcenterNotS
        exact (hsubS (hsub hmem)) P.2
    intro i hi P hmem
    rw [ChartDiskCover.coe_U] at hmem
    exact hraw i hi P (by simpa using hmem)
  exact ⟨𝒟, idx, hidx_injective, hcenter_idx, hU_disj, hV_disj, hnonimage,
    hU_allowed, 𝒟.inner_covers⟩

/-- **Standalone multi-point isolation.**  For any finite set `S` of a compact T2 complex
manifold, there is a chart-disk cover with an injection `idx : S → Fin 𝒟.n` such that:
* the chart at `idx P` is centred at `P`;
* the isolated outer disks (and hence inner disks) around distinct points of `S` are
  pairwise disjoint;
* every chart whose index is not in the image of `idx` avoids all points of `S`;
* all inner disks cover `X`.

The proof chooses pairwise disjoint open neighborhoods of the points of `S` using
`Set.Finite.t2_separation`, puts the isolated chart disks inside them by the shrinking
lemma, and covers the compact complement of the isolated inner disks by finitely many chart
disks avoiding `S`. -/
theorem exists_isolating (S : Finset X) :
    ∃ (𝒟 : ChartDiskCover X) (idx : S → Fin 𝒟.n),
      Function.Injective idx ∧
      (∀ P : S, 𝒟.center (idx P) = (P : X)) ∧
      (∀ P Q : S, P ≠ Q →
        Disjoint ((𝒟.U (idx P) : Opens X) : Set X)
                 ((𝒟.U (idx Q) : Opens X) : Set X)) ∧
      (∀ P Q : S, P ≠ Q →
        Disjoint ((𝒟.innerDisk (idx P) : Opens X) : Set X)
                 ((𝒟.innerDisk (idx Q) : Opens X) : Set X)) ∧
      (∀ i : Fin 𝒟.n, i ∉ Set.range idx →
        ∀ P : S, (P : X) ∉ ((𝒟.U i : Opens X) : Set X)) ∧
      (⨆ i, 𝒟.innerDisk i) = ⊤ := by
  classical
  -- Pairwise disjoint open neighborhoods of the points of `S`.
  obtain ⟨U, hU, hUdisj⟩ := (Finset.finite_toSet S).t2_separation
  let allowed : X → Set X := fun x =>
    if hx : x ∈ S then U x else (S : Set X)ᶜ
  have hSclosed : IsClosed (S : Set X) := (Finset.finite_toSet S).isClosed
  have hallowed_open : ∀ x : X, IsOpen (allowed x) := by
    intro x
    by_cases hx : x ∈ S
    · have hEq : allowed x = U x := by simp [allowed, hx]
      rw [hEq]
      exact (hU x).2
    · have hEq : allowed x = (S : Set X)ᶜ := by simp [allowed, hx]
      rw [hEq]
      exact hSclosed.isOpen_compl
  have hmem_allowed : ∀ x : X, x ∈ allowed x := by
    intro x
    by_cases hx : x ∈ S
    · have hEq : allowed x = U x := by simp [allowed, hx]
      rw [hEq]
      exact (hU x).1
    · have hEq : allowed x = (S : Set X)ᶜ := by simp [allowed, hx]
      rw [hEq]
      exact hx
  have hdisj_allowed : ∀ P Q : S, P ≠ Q →
      Disjoint (allowed (P : X)) (allowed (Q : X)) := by
    intro P Q hne
    have hP : (P : X) ∈ S := P.2
    have hQ : (Q : X) ∈ S := Q.2
    have hPeq : allowed (P : X) = U (P : X) := by simp [allowed, hP]
    have hQeq : allowed (Q : X) = U (Q : X) := by simp [allowed, hQ]
    rw [hPeq, hQeq]
    exact hUdisj hP hQ (fun h => hne (Subtype.ext h))
  have havoid_allowed : ∀ x : X, x ∉ S →
      allowed x ⊆ (S : Set X)ᶜ := by
    intro x hx
    have hEq : allowed x = (S : Set X)ᶜ := by simp [allowed, hx]
    rw [hEq]
  obtain ⟨𝒟, idx, hidx, hcenter, hUdisj, hVdisj, hnonimage, _, hinner⟩ :=
    exists_isolating_of_allowed S allowed hallowed_open hmem_allowed
      hdisj_allowed havoid_allowed
  exact ⟨𝒟, idx, hidx, hcenter, hUdisj, hVdisj, hnonimage, hinner⟩

/-- An isolated outer chart contains its own point of `S` and no other point of `S`:
for `P, Q : S`, membership `Q ∈ U (idx P)` is equivalent to `Q = P`.  This is the
"at most one point of `S` per isolated chart" property used by the later principal-part
sequence; the same holds for the inner disk by `inner_subset_outer`. -/
theorem ChartDiskCover.isolated_outer_inter_S
    {𝒟 : ChartDiskCover X} {S : Finset X} {idx : S → Fin 𝒟.n}
    (hcenter : ∀ P : S, 𝒟.center (idx P) = (P : X))
    (hdisj : ∀ P Q : S, P ≠ Q →
      Disjoint ((𝒟.U (idx P) : Opens X) : Set X)
               ((𝒟.U (idx Q) : Opens X) : Set X))
    (P Q : S) :
    (Q : X) ∈ ((𝒟.U (idx P) : Opens X) : Set X) ↔ Q = P := by
  constructor
  · intro hQmem
    by_contra hne
    have hPmem : (Q : X) ∈ ((𝒟.U (idx Q) : Opens X) : Set X) := by
      simpa [hcenter Q] using 𝒟.center_mem_U (idx Q)
    exact (Set.disjoint_left.mp (hdisj P Q (fun h => hne h.symm)) hQmem) hPmem
  · intro h
    rw [← h]
    simpa [hcenter Q] using 𝒟.center_mem_U (idx Q)

/-- **Isolation inside prescribed neighborhoods, refining a fixed cover.**

Given a fixed finite cover `𝒰₀`, a finite set `S`, and prescribed open neighborhoods
`W P ∋ P` for `P ∈ S`, there is an isolating chart-disk cover `𝒟` with an injection
`idx : S → Fin 𝒟.n` and a refinement map `ref : Fin 𝒟.n → Fin 𝒰₀.n` such that:
* `𝒟` is an isolating cover for `S` (centers, disjoint isolated outer/inner disks,
  non-isolated charts avoid `S`, inner disks cover `X`);
* every chart of `𝒟` lies inside `𝒰₀.U (ref i)` (so `𝒟` refines `𝒰₀`);
* the isolated outer disk around `P ∈ S` lies inside `W P`.

The construction intersects, for `P ∈ S`, the pairwise disjoint T2 neighborhoods with
`W P` and with a member of `𝒰₀` containing `P`; for points outside `S`, it uses a member of
`𝒰₀` containing the point intersected with the complement of `S`. -/
theorem exists_isolatingWithin
    (𝒰₀ : FiniteCover X) (S : Finset X)
    (W : X → Set X)
    (hWopen : ∀ P : S, IsOpen (W (P : X)))
    (hWP : ∀ P : S, (P : X) ∈ W (P : X)) :
    ∃ (𝒟 : ChartDiskCover X) (idx : S → Fin 𝒟.n) (ref : Fin 𝒟.n → Fin 𝒰₀.n),
      Function.Injective idx ∧
      (∀ P : S, 𝒟.center (idx P) = (P : X)) ∧
      (∀ i : Fin 𝒟.n,
        ((𝒟.U i : Opens X) : Set X) ⊆ ((𝒰₀.U (ref i) : Opens X) : Set X)) ∧
      (∀ P : S,
        ((𝒟.U (idx P) : Opens X) : Set X) ⊆ W (P : X)) ∧
      (∀ P Q : S, P ≠ Q →
        Disjoint ((𝒟.U (idx P) : Opens X) : Set X)
                 ((𝒟.U (idx Q) : Opens X) : Set X)) ∧
      (∀ P Q : S, P ≠ Q →
        Disjoint ((𝒟.innerDisk (idx P) : Opens X) : Set X)
                 ((𝒟.innerDisk (idx Q) : Opens X) : Set X)) ∧
      (∀ i : Fin 𝒟.n, i ∉ Set.range idx →
        ∀ P : S, (P : X) ∉ ((𝒟.U i : Opens X) : Set X)) ∧
      (⨆ i, 𝒟.innerDisk i) = ⊤ := by
  classical
  -- Choose a member of `𝒰₀` containing each point.
  have hcoverIdx : ∀ x : X, ∃ j : Fin 𝒰₀.n, x ∈ (𝒰₀.U j : Set X) := by
    intro x
    have hx : x ∈ ((⨆ j, 𝒰₀.U j : Opens X) : Set X) := by
      rw [𝒰₀.covers]
      trivial
    rw [Opens.coe_iSup, Set.mem_iUnion] at hx
    exact hx
  choose coverIdx hcoverIdxMem using hcoverIdx
  -- Pairwise disjoint T2 neighborhoods of the points of `S`.
  obtain ⟨U, hU, hUdisj⟩ := (Finset.finite_toSet S).t2_separation
  let allowed : X → Set X := fun x =>
    if hx : x ∈ S then
      U x ∩ W x ∩ (𝒰₀.U (coverIdx x) : Set X)
    else
      (𝒰₀.U (coverIdx x) : Set X) ∩ (S : Set X)ᶜ
  have hSclosed : IsClosed (S : Set X) := (Finset.finite_toSet S).isClosed
  have hAllowedSubsetCover : ∀ x : X,
      allowed x ⊆ (𝒰₀.U (coverIdx x) : Set X) := by
    intro x
    by_cases hx : x ∈ S
    · have hEq : allowed x =
          U x ∩ W x ∩ (𝒰₀.U (coverIdx x) : Set X) := by simp [allowed, hx]
      rw [hEq]
      exact fun y hy => hy.2
    · have hEq : allowed x =
          (𝒰₀.U (coverIdx x) : Set X) ∩ (S : Set X)ᶜ := by simp [allowed, hx]
      rw [hEq]
      exact fun y hy => hy.1
  have hAllowedSubsetW : ∀ P : S, allowed (P : X) ⊆ W (P : X) := by
    intro P
    have hP : (P : X) ∈ S := P.2
    have hEq : allowed (P : X) =
        U (P : X) ∩ W (P : X) ∩ (𝒰₀.U (coverIdx (P : X)) : Set X) := by
      simp [allowed, hP]
    rw [hEq]
    exact fun y hy => hy.1.2
  have hallowed_open : ∀ x : X, IsOpen (allowed x) := by
    intro x
    by_cases hx : x ∈ S
    · have hEq : allowed x =
          U x ∩ W x ∩ (𝒰₀.U (coverIdx x) : Set X) := by simp [allowed, hx]
      rw [hEq]
      exact ((hU x).2.inter (hWopen ⟨x, hx⟩)).inter
        (𝒰₀.U (coverIdx x)).isOpen
    · have hEq : allowed x =
          (𝒰₀.U (coverIdx x) : Set X) ∩ (S : Set X)ᶜ := by simp [allowed, hx]
      rw [hEq]
      exact (𝒰₀.U (coverIdx x)).isOpen.inter hSclosed.isOpen_compl
  have hmem_allowed : ∀ x : X, x ∈ allowed x := by
    intro x
    by_cases hx : x ∈ S
    · have hEq : allowed x =
          U x ∩ W x ∩ (𝒰₀.U (coverIdx x) : Set X) := by simp [allowed, hx]
      rw [hEq]
      exact ⟨⟨(hU x).1, hWP ⟨x, hx⟩⟩, hcoverIdxMem x⟩
    · have hEq : allowed x =
          (𝒰₀.U (coverIdx x) : Set X) ∩ (S : Set X)ᶜ := by simp [allowed, hx]
      rw [hEq]
      exact ⟨hcoverIdxMem x, hx⟩
  have hdisj_allowed : ∀ P Q : S, P ≠ Q →
      Disjoint (allowed (P : X)) (allowed (Q : X)) := by
    intro P Q hne
    have hP : (P : X) ∈ S := P.2
    have hQ : (Q : X) ∈ S := Q.2
    have hsubP : allowed (P : X) ⊆ U (P : X) := by
      have hEq : allowed (P : X) =
          U (P : X) ∩ W (P : X) ∩ (𝒰₀.U (coverIdx (P : X)) : Set X) := by
        simp [allowed, hP]
      rw [hEq]
      exact fun y hy => hy.1.1
    have hsubQ : allowed (Q : X) ⊆ U (Q : X) := by
      have hEq : allowed (Q : X) =
          U (Q : X) ∩ W (Q : X) ∩ (𝒰₀.U (coverIdx (Q : X)) : Set X) := by
        simp [allowed, hQ]
      rw [hEq]
      exact fun y hy => hy.1.1
    have hUdisjPQ : Disjoint (U (P : X)) (U (Q : X)) :=
      hUdisj hP hQ (fun h => hne (Subtype.ext h))
    exact Set.disjoint_of_subset_left hsubP
      (Set.disjoint_of_subset_right hsubQ hUdisjPQ)
  have havoid_allowed : ∀ x : X, x ∉ S →
      allowed x ⊆ (S : Set X)ᶜ := by
    intro x hx
    have hEq : allowed x = (𝒰₀.U (coverIdx x) : Set X) ∩ (S : Set X)ᶜ := by
      simp [allowed, hx]
    rw [hEq]
    exact fun y hy => hy.2
  obtain ⟨𝒟, idx, hidx, hcenter, hUdisj, hVdisj, hnonimage, hUallowed, hinner⟩ :=
    exists_isolating_of_allowed S allowed hallowed_open hmem_allowed
      hdisj_allowed havoid_allowed
  -- The refinement map sends a chart to the `𝒰₀`-member chosen for its centre.
  let ref : Fin 𝒟.n → Fin 𝒰₀.n := fun i => coverIdx (𝒟.center i)
  have href : ∀ i : Fin 𝒟.n,
      ((𝒟.U i : Opens X) : Set X) ⊆ ((𝒰₀.U (ref i) : Opens X) : Set X) := by
    intro i
    exact (hUallowed i).trans (hAllowedSubsetCover (𝒟.center i))
  have hwithin : ∀ P : S,
      ((𝒟.U (idx P) : Opens X) : Set X) ⊆ W (P : X) := by
    intro P
    have hsub : ((𝒟.U (idx P) : Opens X) : Set X) ⊆ allowed (𝒟.center (idx P)) :=
      hUallowed (idx P)
    rw [hcenter P] at hsub
    exact hsub.trans (hAllowedSubsetW P)
  exact ⟨𝒟, idx, ref, hidx, hcenter, href, hwithin, hUdisj, hVdisj, hnonimage, hinner⟩

/-- The refinement variant for a fixed `ChartDiskCover`. -/
theorem exists_isolatingWithin_chartDiskCover
    (𝒰₀ : ChartDiskCover X) (S : Finset X)
    (W : X → Set X)
    (hWopen : ∀ P : S, IsOpen (W (P : X)))
    (hWP : ∀ P : S, (P : X) ∈ W (P : X)) :
    ∃ (𝒟 : ChartDiskCover X) (idx : S → Fin 𝒟.n) (ref : Fin 𝒟.n → Fin 𝒰₀.n),
      Function.Injective idx ∧
      (∀ P : S, 𝒟.center (idx P) = (P : X)) ∧
      (∀ i : Fin 𝒟.n,
        ((𝒟.U i : Opens X) : Set X) ⊆ ((𝒰₀.U (ref i) : Opens X) : Set X)) ∧
      (∀ P : S,
        ((𝒟.U (idx P) : Opens X) : Set X) ⊆ W (P : X)) ∧
      (∀ P Q : S, P ≠ Q →
        Disjoint ((𝒟.U (idx P) : Opens X) : Set X)
                 ((𝒟.U (idx Q) : Opens X) : Set X)) ∧
      (∀ P Q : S, P ≠ Q →
        Disjoint ((𝒟.innerDisk (idx P) : Opens X) : Set X)
                 ((𝒟.innerDisk (idx Q) : Opens X) : Set X)) ∧
      (∀ i : Fin 𝒟.n, i ∉ Set.range idx →
        ∀ P : S, (P : X) ∉ ((𝒟.U i : Opens X) : Set X)) ∧
      (⨆ i, 𝒟.innerDisk i) = ⊤ :=
  exists_isolatingWithin 𝒰₀.toFiniteCover S W hWopen hWP

end Isolation


end RiemannSurface

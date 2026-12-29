/-
# The universal cover of a connected complex manifold

This module constructs the universal covering space of a connected Riemann surface
(a connected complex manifold modelled on `ℂ`), following the path-homotopy construction.

The total space is

  `Σ x : X, Path.Homotopic.Quotient x₀ x`

with the standard basis consisting of sets of homotopy classes of paths from `x₀` which
agree with a fixed class up to a path inside a chart disk.  The construction is packaged as
a `RiemannSurface.Covering.UniversalCover X` in `exists_universalCover`.

The file is organized in four layers:

1. the carrier type and the basis-generated topology;
2. the projection is a covering map, and the total space is Hausdorff;
3. the pulled-back complex atlas (`ChartedSpace ℂ` and `IsManifold 𝓘(ℂ) ω`);
4. simple connectivity and the bridge to `Covering.lean`.
-/
module

public import FLTForHuman.RiemannSurface.Covering
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false

open scoped Manifold ContDiff Topology
open TopologicalSpace

universe u

namespace RiemannSurface.UniversalCoverConstruction

noncomputable section

section ChartDisk

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The canonical coordinate disk of radius `r` about `x`. -/
def chartDisk (x : X) (r : ℝ) : Set X :=
  (extChartAt 𝓘(ℂ) x).source ∩
    (extChartAt 𝓘(ℂ) x) ⁻¹' Metric.ball (extChartAt 𝓘(ℂ) x x) r

lemma isOpen_chartDisk (x : X) (r : ℝ) : IsOpen (chartDisk x r) := by
  unfold chartDisk
  exact (continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) Metric.isOpen_ball

lemma center_mem_chartDisk {x : X} {r : ℝ} (hr : 0 < r) : x ∈ chartDisk x r :=
  ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩

lemma chartDisk_subset_source (x : X) (r : ℝ) : chartDisk x r ⊆ (extChartAt 𝓘(ℂ) x).source :=
  Set.inter_subset_left

lemma chartDisk_mono {x : X} {r R : ℝ} (hrR : r ≤ R) :
    chartDisk x r ⊆ chartDisk x R := by
  rintro y ⟨hysrc, hyball⟩
  exact ⟨hysrc, Metric.ball_subset_ball hrR hyball⟩

/-- The local shrinking lemma for canonical coordinate disks. -/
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

end ChartDisk

/-! ## 1. Carrier type and local homotopies in chart disks -/

section ChartPaths

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The carrier type of the universal cover based at `x₀`. -/
abbrev Carrier (X : Type u) [TopologicalSpace X] (x₀ : X) : Type u :=
  Σ x : X, Path.Homotopic.Quotient x₀ x

/-- We endow the path-homotopy quotient fibres with the discrete topology. -/
instance quotientTopologicalSpace {X : Type u} [TopologicalSpace X] (x₀ x : X) :
    TopologicalSpace (Path.Homotopic.Quotient x₀ x) :=
  ⊥

instance quotientDiscreteTopology {X : Type u} [TopologicalSpace X] (x₀ x : X) :
    @DiscreteTopology (Path.Homotopic.Quotient x₀ x) (quotientTopologicalSpace x₀ x) :=
  discreteTopology_bot _

/-- The covering projection. -/
def proj {x₀ : X} (p : Carrier X x₀) : X := p.1

variable {x₀ : X}

/-- A basic open set of the universal cover: points over a set `U` whose path class equals
`γ` followed by a path in `U` from `x` to the endpoint. -/
def basicOpen (U : Set X) (x : X) (hx : x ∈ U)
    (γ : Path.Homotopic.Quotient x₀ x) : Set (Carrier X x₀) :=
  {p | ∃ (_hpU : p.1 ∈ U) (α : Path x p.1),
      Set.range α ⊆ U ∧ p.2 = γ.trans (Path.Homotopic.Quotient.mk α)}

/-- A chart disk in the canonical chart at `x` is path connected by straight-line paths in
the chart ball, provided its closed coordinate ball lies in the chart target. -/
theorem exists_path_in_chartDisk (x : X) (r : ℝ)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) x x) r ⊆ (extChartAt 𝓘(ℂ) x).target)
    {a b : X} (ha : a ∈ chartDisk x r)
    (hb : b ∈ chartDisk x r) :
    ∃ γ : Path a b, Set.range γ ⊆ chartDisk x r := by
  let e := extChartAt 𝓘(ℂ) x
  -- The chart images of `a` and `b` lie in the open ball.
  have ha_ball : e a ∈ Metric.ball (e x) r := ha.2
  have hb_ball : e b ∈ Metric.ball (e x) r := hb.2
  have hline : ∀ t : unitInterval, (1 - (t : ℝ)) • e a + (t : ℝ) • e b ∈ Metric.ball (e x) r := by
    intro t
    refine (convex_ball (e x) r) ha_ball hb_ball ?_ ?_ ?_
    · exact sub_nonneg.mpr t.2.2
    · exact t.2.1
    · ring
  have hmem : ∀ t : unitInterval, (1 - (t : ℝ)) • e a + (t : ℝ) • e b ∈ e.target :=
    fun t => hclosed (Metric.ball_subset_closedBall (hline t))
  have hL : Continuous fun t : unitInterval => (1 - (t : ℝ)) • e a + (t : ℝ) • e b := by fun_prop
  have hF : Continuous fun t : unitInterval => e.symm ((1 - (t : ℝ)) • e a + (t : ℝ) • e b) :=
    (continuousOn_extChartAt_symm x).comp_continuous hL hmem
  let γ : Path a b :=
    { toFun := fun t => e.symm ((1 - (t : ℝ)) • e a + (t : ℝ) • e b)
      continuous_toFun := hF
      source' := by
        change e.symm ((1 - ((0 : unitInterval) : ℝ)) • e a + ((0 : unitInterval) : ℝ) • e b) = a
        simpa using e.left_inv (ha.1)
      target' := by
        change e.symm ((1 - ((1 : unitInterval) : ℝ)) • e a + ((1 : unitInterval) : ℝ) • e b) = b
        simpa using e.left_inv (hb.1) }
  refine ⟨γ, ?_⟩
  rintro _ ⟨t, rfl⟩
  refine ⟨?_, ?_⟩
  · -- `e.symm` of a point in the ball lies in the chart source
    exact e.map_target (hmem t)
  · change e (γ t) ∈ Metric.ball (e x) r
    have hγ : e (γ t) = (1 - (t : ℝ)) • e a + (t : ℝ) • e b := by
      dsimp [γ]
      exact e.right_inv (hmem t)
    rw [hγ]
    exact hline t

/-- Any two paths with the same endpoints inside a chart disk are homotopic relative to their
endpoints.  The proof is the straight-line homotopy in the chart ball. -/
theorem homotopic_of_chartDisk (x : X) (r : ℝ)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) x x) r ⊆ (extChartAt 𝓘(ℂ) x).target)
    {a b : X} (α β : Path a b)
    (hα : Set.range α ⊆ chartDisk x r)
    (hβ : Set.range β ⊆ chartDisk x r) :
    α.Homotopic β := by
  classical
  let e := extChartAt 𝓘(ℂ) x
  let A : unitInterval → ℂ := fun s => e (α s)
  let B : unitInterval → ℂ := fun s => e (β s)
  have hαsrc : ∀ s : unitInterval, α s ∈ e.source := fun s => (hα ⟨s, rfl⟩).1
  have hβsrc : ∀ s : unitInterval, β s ∈ e.source := fun s => (hβ ⟨s, rfl⟩).1
  have hAsrc : ContinuousOn e (Set.range α) :=
    (continuousOn_extChartAt x).mono (by rintro _ ⟨s, rfl⟩; exact hαsrc s)
  have hBsrc : ContinuousOn e (Set.range β) :=
    (continuousOn_extChartAt x).mono (by rintro _ ⟨s, rfl⟩; exact hβsrc s)
  have hAcont : Continuous A := hAsrc.comp_continuous α.continuous (fun s => ⟨s, rfl⟩)
  have hBcont : Continuous B := hBsrc.comp_continuous β.continuous (fun s => ⟨s, rfl⟩)
  have hAball : ∀ s : unitInterval, A s ∈ Metric.ball (e x) r := fun s => (hα ⟨s, rfl⟩).2
  have hBball : ∀ s : unitInterval, B s ∈ Metric.ball (e x) r := fun s => (hβ ⟨s, rfl⟩).2
  let L : unitInterval × unitInterval → ℂ := fun p => (1 - (p.1 : ℝ)) • A p.2 + (p.1 : ℝ) • B p.2
  have hLcont : Continuous L := by fun_prop
  have hLball : ∀ p : unitInterval × unitInterval, L p ∈ Metric.ball (e x) r := by
    rintro ⟨t, s⟩
    refine (convex_ball (e x) r) (hAball s) (hBball s) ?_ ?_ ?_
    · exact sub_nonneg.mpr t.2.2
    · exact t.2.1
    · ring
  have hLtarget : ∀ p : unitInterval × unitInterval, L p ∈ e.target :=
    fun p => hclosed (Metric.ball_subset_closedBall (hLball p))
  let F : unitInterval × unitInterval → X := fun p => e.symm (L p)
  have hFcont : Continuous F :=
    (continuousOn_extChartAt_symm x).comp_continuous hLcont hLtarget
  refine ⟨{
    toContinuousMap := ⟨F, hFcont⟩,
    map_zero_left := ?_,
    map_one_left := ?_,
    prop' := ?_ }⟩
  · intro s
    have hA := hαsrc s
    change e.symm ((1 - ((0 : unitInterval) : ℝ)) • A s + ((0 : unitInterval) : ℝ) • B s) = α s
    have hz : ((0 : unitInterval) : ℝ) = 0 := rfl
    rw [hz]
    simp only [A, sub_zero, one_smul, zero_smul, add_zero]
    exact e.left_inv hA
  · intro s
    have hB := hβsrc s
    change e.symm ((1 - ((1 : unitInterval) : ℝ)) • A s + ((1 : unitInterval) : ℝ) • B s) = β s
    have ho : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [ho]
    simp only [B, sub_self, zero_smul, one_smul, zero_add]
    exact e.left_inv hB
  · intro t z hz
    rcases hz with hz | hz
    · subst hz
      change e.symm ((1 - (t : ℝ)) • A 0 + (t : ℝ) • B 0) = α 0
      have hA0 : A 0 = e a := by simp [A, α.source]
      have hB0 : B 0 = e a := by simp [B, β.source]
      rw [hA0, hB0]
      rw [show (1 - (t : ℝ)) • e a + (t : ℝ) • e a = e a by module]
      simpa [α.source] using e.left_inv (hα ⟨0, rfl⟩).1
    · have hz1 : z = 1 := by simpa using hz
      subst hz1
      change e.symm ((1 - (t : ℝ)) • A 1 + (t : ℝ) • B 1) = α 1
      have hA1 : A 1 = e b := by simp [A, α.target]
      have hB1 : B 1 = e b := by simp [B, β.target]
      rw [hA1, hB1]
      rw [show (1 - (t : ℝ)) • e b + (t : ℝ) • e b = e b by module]
      simpa [α.target] using e.left_inv (hα ⟨1, rfl⟩).1
/-- Paths inside a chart disk between the same endpoints have the same homotopy class. -/
lemma mk_eq_of_chartDisk (x : X) (r : ℝ)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) x x) r ⊆ (extChartAt 𝓘(ℂ) x).target)
    {a b : X} (α β : Path a b)
    (hα : Set.range α ⊆ chartDisk x r)
    (hβ : Set.range β ⊆ chartDisk x r) :
    Path.Homotopic.Quotient.mk α = Path.Homotopic.Quotient.mk β :=
  Path.Homotopic.Quotient.eq.mpr (homotopic_of_chartDisk x r hclosed α β hα hβ)


/-! ### The basis-generated topology -/

section Topology

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] {x₀ : X}

/-- The family of sets used as a basis for the topology of the universal cover. -/
def pathBasis (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X] (x₀ : X) :
    Set (Set (Carrier X x₀)) :=
  {S | ∃ (x : X) (r : ℝ) (_hr : 0 < r)
      (_hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) x x) r ⊆
        (extChartAt 𝓘(ℂ) x).target)
      (γ : Path.Homotopic.Quotient x₀ x),
    S = basicOpen (chartDisk x r) x (center_mem_chartDisk _hr) γ}

/-- The topology on the universal cover, generated by the basic chart-path opens. -/
instance carrierTopologicalSpace (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X]
    (x₀ : X) : TopologicalSpace (Carrier X x₀) :=
  TopologicalSpace.generateFrom (pathBasis X x₀)

lemma isOpen_generateFrom_pathBasis {S : Set (Carrier X x₀)} (hS : S ∈ pathBasis X x₀) :
    IsOpen S :=
  TopologicalSpace.GenerateOpen.basic S hS

lemma mem_basicOpen_self {U : Set X} {x : X} (hx : x ∈ U)
    (γ : Path.Homotopic.Quotient x₀ x) :
    (⟨x, γ⟩ : Carrier X x₀) ∈ basicOpen U x hx γ := by
  refine ⟨hx, Path.refl x, ?_, ?_⟩
  · intro z hz
    rw [Path.refl_range, Set.mem_singleton_iff] at hz
    subst hz
    exact hx
  · rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]

lemma mem_basicOpen_of_path {U : Set X} {x : X} (hx : x ∈ U) {γ : Path.Homotopic.Quotient x₀ x}
    {y : X} (hy : y ∈ U) (α : Path x y) (hα : Set.range α ⊆ U) :
    (⟨y, γ.trans (Path.Homotopic.Quotient.mk α)⟩ : Carrier X x₀) ∈
      basicOpen U x hx γ :=
  ⟨hy, α, hα, rfl⟩

lemma basicOpen_subset_preimage (U : Set X) (x : X) (hx : x ∈ U)
    (γ : Path.Homotopic.Quotient x₀ x) :
    basicOpen U x hx γ ⊆ proj ⁻¹' U := by
  rintro p ⟨hpU, _⟩
  exact hpU

lemma basicOpen_mono {U V : Set X} (hUV : U ⊆ V) {x : X} (hx : x ∈ U)
    (γ : Path.Homotopic.Quotient x₀ x) :
    basicOpen U x hx γ ⊆ basicOpen V x (hUV hx) γ := by
  rintro p ⟨hpU, α, hα, hp⟩
  exact ⟨hUV hpU, α, hα.trans hUV, hp⟩

/-- A point in an intersection of two basic opens has a basic open neighborhood inside the
intersection. -/
lemma exists_basicOpen_subset_inter {B₁ B₂ : Set (Carrier X x₀)}
    (hB₁ : B₁ ∈ pathBasis X x₀) (hB₂ : B₂ ∈ pathBasis X x₀)
    {p : Carrier X x₀} (hp₁ : p ∈ B₁) (hp₂ : p ∈ B₂) :
    ∃ B₃ ∈ pathBasis X x₀, p ∈ B₃ ∧ B₃ ⊆ B₁ ∩ B₂ := by
  rcases hB₁ with ⟨x₁, r₁, hr₁, hc₁, γ₁, rfl⟩
  rcases hB₂ with ⟨x₂, r₂, hr₂, hc₂, γ₂, rfl⟩
  obtain ⟨hpD₁, α₁, hα₁, hp₁class⟩ := hp₁
  obtain ⟨hpD₂, α₂, hα₂, hp₂class⟩ := hp₂
  obtain ⟨r, hr, hclosed, hsub⟩ :=
    exists_radius_disk_subset p.1 (chartDisk x₁ r₁ ∩ chartDisk x₂ r₂)
      ((isOpen_chartDisk _ _).inter (isOpen_chartDisk _ _))
      ⟨hpD₁, hpD₂⟩
  let D := chartDisk p.1 r
  have hpD : p.1 ∈ D := center_mem_chartDisk hr
  have hD₁ : D ⊆ chartDisk x₁ r₁ := fun z hz => (hsub hz).1
  have hD₂ : D ⊆ chartDisk x₂ r₂ := fun z hz => (hsub hz).2
  let B₃ := basicOpen D p.1 hpD p.2
  refine ⟨B₃, ⟨p.1, r, hr, hclosed, p.2, rfl⟩, ?_, ?_⟩
  · exact mem_basicOpen_self hpD p.2
  · intro q hq
    obtain ⟨hqD, β, hβ, hqclass⟩ := hq
    have hqD₁ : q.1 ∈ chartDisk x₁ r₁ := hD₁ hqD
    have hqD₂ : q.1 ∈ chartDisk x₂ r₂ := hD₂ hqD
    constructor
    · refine ⟨hqD₁, α₁.trans β, ?_, ?_⟩
      · rw [Path.trans_range]
        exact Set.union_subset hα₁ (hβ.trans hD₁)
      · calc
          q.2 = p.2.trans (Path.Homotopic.Quotient.mk β) := hqclass
          _ = (γ₁.trans (Path.Homotopic.Quotient.mk α₁)).trans
                (Path.Homotopic.Quotient.mk β) := by rw [hp₁class]
          _ = γ₁.trans ((Path.Homotopic.Quotient.mk α₁).trans
                (Path.Homotopic.Quotient.mk β)) :=
            Path.Homotopic.Quotient.trans_assoc _ _ _
          _ = γ₁.trans (Path.Homotopic.Quotient.mk (α₁.trans β)) := by
            rw [Path.Homotopic.Quotient.mk_trans]
    · refine ⟨hqD₂, α₂.trans β, ?_, ?_⟩
      · rw [Path.trans_range]
        exact Set.union_subset hα₂ (hβ.trans hD₂)
      · calc
          q.2 = p.2.trans (Path.Homotopic.Quotient.mk β) := hqclass
          _ = (γ₂.trans (Path.Homotopic.Quotient.mk α₂)).trans
                (Path.Homotopic.Quotient.mk β) := by rw [hp₂class]
          _ = γ₂.trans ((Path.Homotopic.Quotient.mk α₂).trans
                (Path.Homotopic.Quotient.mk β)) :=
            Path.Homotopic.Quotient.trans_assoc _ _ _
          _ = γ₂.trans (Path.Homotopic.Quotient.mk (α₂.trans β)) := by
            rw [Path.Homotopic.Quotient.mk_trans]


lemma mem_of_mem_basicOpen {U : Set X} {x : X} {hx : x ∈ U}
    {γ : Path.Homotopic.Quotient x₀ x} {p : Carrier X x₀}
    (hp : p ∈ basicOpen U x hx γ) : p.1 ∈ U :=
  hp.choose

lemma pathBasis_isTopologicalBasis :
    TopologicalSpace.IsTopologicalBasis (pathBasis X x₀) := by
  refine ⟨?_, ?_, rfl⟩
  · intro B₁ hB₁ B₂ hB₂ p hp
    exact exists_basicOpen_subset_inter hB₁ hB₂ hp.1 hp.2
  · rw [Set.eq_univ_iff_forall]
    intro p
    obtain ⟨r, hr, hclosed, -⟩ :=
      exists_radius_disk_subset p.1 Set.univ isOpen_univ (Set.mem_univ p.1)
    refine Set.mem_sUnion.mpr ⟨_, ⟨p.1, r, hr, hclosed, p.2, rfl⟩, ?_⟩
    exact mem_basicOpen_self (center_mem_chartDisk hr) p.2


/-- A chosen path inside a chart disk from its centre to a given point. -/
noncomputable def chartPath (x : X) (r : ℝ) (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) x x) r ⊆ (extChartAt 𝓘(ℂ) x).target)
    (y : X) (hy : y ∈ chartDisk x r) : Path x y :=
  (exists_path_in_chartDisk x r hclosed (center_mem_chartDisk hr) hy).choose

lemma chartPath_range (x : X) (r : ℝ) (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) x x) r ⊆ (extChartAt 𝓘(ℂ) x).target)
    (y : X) (hy : y ∈ chartDisk x r) :
    Set.range (chartPath x r hr hclosed y hy) ⊆ chartDisk x r :=
  (exists_path_in_chartDisk x r hclosed (center_mem_chartDisk hr) hy).choose_spec

/-- The fibre coordinate of a point over a chart disk, relative to the chosen chart paths. -/
noncomputable def fiberClass (x : X) (r : ℝ) (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) x x) r ⊆ (extChartAt 𝓘(ℂ) x).target)
    (p : Carrier X x₀) (hp : p.1 ∈ chartDisk x r) : Path.Homotopic.Quotient x₀ x :=
  p.2.trans (Path.Homotopic.Quotient.symm
    (Path.Homotopic.Quotient.mk (chartPath x r hr hclosed p.1 hp)))

lemma mem_basicOpen_fiberClass (x : X) (r : ℝ) (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) x x) r ⊆ (extChartAt 𝓘(ℂ) x).target)
    (p : Carrier X x₀) (hp : p.1 ∈ chartDisk x r) :
    p ∈ basicOpen (chartDisk x r) x (center_mem_chartDisk hr)
      (fiberClass x r hr hclosed p hp) := by
  let P := Path.Homotopic.Quotient.mk (chartPath x r hr hclosed p.1 hp)
  refine ⟨hp, chartPath x r hr hclosed p.1 hp, chartPath_range x r hr hclosed p.1 hp, ?_⟩
  dsimp only [fiberClass, P]
  calc
    p.2 = p.2.trans (Path.Homotopic.Quotient.refl p.1) :=
      (Path.Homotopic.Quotient.trans_refl p.2).symm
    _ = p.2.trans ((Path.Homotopic.Quotient.symm P).trans P) := by
      rw [Path.Homotopic.Quotient.symm_trans]
    _ = (p.2.trans (Path.Homotopic.Quotient.symm P)).trans P :=
      (Path.Homotopic.Quotient.trans_assoc p.2 (Path.Homotopic.Quotient.symm P) P).symm

lemma fiberClass_eq_of_mem (x : X) (r : ℝ) (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) x x) r ⊆ (extChartAt 𝓘(ℂ) x).target)
    {γ : Path.Homotopic.Quotient x₀ x} {p : Carrier X x₀}
    (hp : p ∈ basicOpen (chartDisk x r) x (center_mem_chartDisk hr) γ) :
    fiberClass x r hr hclosed p (mem_of_mem_basicOpen hp) = γ := by
  have hD : p.1 ∈ chartDisk x r := mem_of_mem_basicOpen hp
  obtain ⟨_, α, hα, hpclass⟩ := hp
  let P := Path.Homotopic.Quotient.mk α
  have hmk : Path.Homotopic.Quotient.mk (chartPath x r hr hclosed p.1 hD) = P := by
    dsimp only [P]
    exact mk_eq_of_chartDisk x r hclosed
      (chartPath x r hr hclosed p.1 hD) α (chartPath_range x r hr hclosed p.1 hD) hα
  calc
    fiberClass x r hr hclosed p hD = (γ.trans P).trans (Path.Homotopic.Quotient.symm P) := by
      dsimp only [fiberClass]
      rw [hpclass, hmk]
    _ = γ.trans (P.trans (Path.Homotopic.Quotient.symm P)) :=
      Path.Homotopic.Quotient.trans_assoc γ P (Path.Homotopic.Quotient.symm P)
    _ = γ.trans (Path.Homotopic.Quotient.refl x) := by
      rw [Path.Homotopic.Quotient.trans_symm]
    _ = γ := Path.Homotopic.Quotient.trans_refl γ

/-- The projection is continuous. -/
theorem proj_continuous : Continuous (proj (x₀ := x₀)) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [continuousAt_def, proj]
  -- It suffices to check that the preimage of every neighborhood contains a basis set.
  intro O hO
  obtain ⟨V, hVO, hVopen, hpV⟩ := mem_nhds_iff.mp hO
  obtain ⟨r, hr, hclosed, hsub⟩ :=
    exists_radius_disk_subset p.1 V hVopen hpV
  let B := basicOpen (chartDisk p.1 r) p.1 (center_mem_chartDisk hr) p.2
  have hB : B ∈ pathBasis X x₀ := ⟨p.1, r, hr, hclosed, p.2, rfl⟩
  have hpB : p ∈ B := mem_basicOpen_self (center_mem_chartDisk hr) p.2
  have hBnhd : B ∈ 𝓝 p := (isOpen_generateFrom_pathBasis hB).mem_nhds hpB
  refine Filter.mem_of_superset hBnhd ?_
  intro q hq
  exact hVO (hsub (mem_of_mem_basicOpen hq))

/-- The image of a basic open set over a chart disk is the chart disk itself. -/
lemma proj_image_basicOpen_chartDisk (x : X) (r : ℝ) (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) x x) r ⊆ (extChartAt 𝓘(ℂ) x).target)
    (γ : Path.Homotopic.Quotient x₀ x) :
    proj '' basicOpen (chartDisk x r) x (center_mem_chartDisk hr) γ = chartDisk x r := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact mem_of_mem_basicOpen hp
  · intro hy
    obtain ⟨α, hα⟩ :=
      exists_path_in_chartDisk x r hclosed (center_mem_chartDisk hr) hy
    refine ⟨⟨y, γ.trans (Path.Homotopic.Quotient.mk α)⟩, ?_, rfl⟩
    exact mem_basicOpen_of_path (center_mem_chartDisk hr) hy α hα

/-- The projection is an open map. -/
theorem proj_isOpenMap : IsOpenMap (proj (x₀ := x₀)) := by
  rw [pathBasis_isTopologicalBasis.isOpenMap_iff]
  rintro B ⟨x, r, hr, hclosed, γ, rfl⟩
  rw [proj_image_basicOpen_chartDisk x r hr hclosed γ]
  exact isOpen_chartDisk x r

/-- The projection is injective on each basic open set over a chart disk. -/
lemma eq_of_mem_basicOpen_chartDisk {x : X} {r : ℝ} (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) x x) r ⊆ (extChartAt 𝓘(ℂ) x).target)
    {γ : Path.Homotopic.Quotient x₀ x} {p q : Carrier X x₀}
    (hp : p ∈ basicOpen (chartDisk x r) x (center_mem_chartDisk hr) γ)
    (hq : q ∈ basicOpen (chartDisk x r) x (center_mem_chartDisk hr) γ)
    (hproj : p.1 = q.1) : p = q := by
  obtain ⟨y, δp⟩ := p
  obtain ⟨z, δq⟩ := q
  simp only at hproj
  subst z
  obtain ⟨_, α, hα, hpclass⟩ := hp
  obtain ⟨_, β, hβ, hqclass⟩ := hq
  have hmk : (Path.Homotopic.Quotient.mk α : Path.Homotopic.Quotient x y) =
      Path.Homotopic.Quotient.mk β :=
    mk_eq_of_chartDisk x r hclosed α β hα hβ
  have hδ : δp = δq := by
    calc
      δp = γ.trans (Path.Homotopic.Quotient.mk α) := hpclass
      _ = γ.trans (Path.Homotopic.Quotient.mk β) := by rw [hmk]
      _ = δq := hqclass.symm
  subst hδ
  rfl

/-- The projection restricted to a basic open set over a chart disk is a homeomorphism onto
that disk. -/
noncomputable def basicOpenHomeomorph (x : X) (r : ℝ) (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) x x) r ⊆ (extChartAt 𝓘(ℂ) x).target)
    (γ : Path.Homotopic.Quotient x₀ x) :
    {p : Carrier X x₀ // p ∈ basicOpen (chartDisk x r) x (center_mem_chartDisk hr) γ} ≃ₜ
      chartDisk x r := by
  let B := basicOpen (chartDisk x r) x (center_mem_chartDisk hr) γ
  let pathOf : ∀ y : chartDisk x r, Path x y.1 := fun y =>
    (exists_path_in_chartDisk x r hclosed (center_mem_chartDisk hr) y.2).choose
  have pathOf_spec : ∀ y : chartDisk x r, Set.range (pathOf y) ⊆ chartDisk x r := fun y =>
    (exists_path_in_chartDisk x r hclosed (center_mem_chartDisk hr) y.2).choose_spec
  let e : {p : Carrier X x₀ // p ∈ B} ≃ chartDisk x r :=
    { toFun := fun p => ⟨p.1.1, mem_of_mem_basicOpen p.2⟩
      invFun := fun y =>
        ⟨⟨y.1, γ.trans (Path.Homotopic.Quotient.mk (pathOf y))⟩,
          mem_basicOpen_of_path (center_mem_chartDisk hr) y.2 (pathOf y) (pathOf_spec y)⟩
      left_inv := fun p => by
        apply Subtype.ext
        symm
        refine eq_of_mem_basicOpen_chartDisk hr hclosed p.2 ?_ rfl
        exact mem_basicOpen_of_path (center_mem_chartDisk hr)
          (mem_of_mem_basicOpen p.2) (pathOf ⟨p.1.1, mem_of_mem_basicOpen p.2⟩)
          (pathOf_spec _)
      right_inv := fun y => by
        apply Subtype.ext
        rfl }
  refine e.toHomeomorphOfContinuousOpen ?_ ?_
  · apply Continuous.subtype_mk
    exact proj_continuous.comp continuous_subtype_val
  · apply IsOpenMap.subtype_mk
    exact proj_isOpenMap.comp
      ((isOpen_generateFrom_pathBasis
        (⟨x, r, hr, hclosed, γ, rfl⟩ : B ∈ pathBasis X x₀)).isOpenMap_subtype_val)


/-- The partial homeomorphism given by restricting the projection to a sheet over a chart
disk. -/
noncomputable def basicOpenPartialHomeomorph (x : X) (r : ℝ) (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) x x) r ⊆ (extChartAt 𝓘(ℂ) x).target)
    (γ : Path.Homotopic.Quotient x₀ x) :
    OpenPartialHomeomorph (Carrier X x₀) X := by
  classical
  let B := basicOpen (chartDisk x r) x (center_mem_chartDisk hr) γ
  let D := chartDisk x r
  let eB := basicOpenHomeomorph x r hr hclosed γ
  let inv : X → Carrier X x₀ :=
    fun y => if hy : y ∈ D then (eB.symm ⟨y, hy⟩).1 else ⟨x, γ⟩
  have hBopen : IsOpen B :=
    isOpen_generateFrom_pathBasis (⟨x, r, hr, hclosed, γ, rfl⟩ : B ∈ pathBasis X x₀)
  have hDopen : IsOpen D := isOpen_chartDisk x r
  refine
    { toFun := proj
      invFun := inv
      source := B
      target := D
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      continuousOn_toFun := proj_continuous.continuousOn
      continuousOn_invFun := ?_
      open_source := hBopen
      open_target := hDopen }
  · intro p hp
    exact mem_of_mem_basicOpen hp
  · intro y hy
    simpa [inv, hy] using (eB.symm ⟨y, hy⟩).2
  · intro p hp
    have hpD : proj p ∈ D := mem_of_mem_basicOpen hp
    have hinv : inv (proj p) = (eB.symm ⟨proj p, hpD⟩).1 := by
      simp [inv, hpD]
    rw [hinv]
    have hEq : eB (⟨p, hp⟩ : B) = (⟨proj p, hpD⟩ : D) := rfl
    have hleft := eB.symm_apply_apply (⟨p, hp⟩ : B)
    rw [hEq] at hleft
    exact congrArg Subtype.val hleft
  · intro y hy
    have hinv : inv y = (eB.symm ⟨y, hy⟩).1 := by
      simp [inv, hy]
    rw [hinv]
    have hright := eB.apply_symm_apply (⟨y, hy⟩ : D)
    have hv : proj (eB.symm ⟨y, hy⟩).1 = (eB (eB.symm ⟨y, hy⟩)).1 := rfl
    rw [hv, hright]
  · rw [continuousOn_iff_continuous_domRestrict]
    show Continuous fun y : D => inv y
    refine (continuous_subtype_val.comp eB.symm.continuous).congr ?_
    intro y
    simp [inv, y.2]

/-- The projection of the constructed space is a local homeomorphism. -/
theorem proj_isLocalHomeomorph : IsLocalHomeomorph (proj (x₀ := x₀)) := by
  apply IsLocalHomeomorph.mk
  rintro ⟨y, δ⟩
  obtain ⟨r, hr, hclosed, -⟩ :=
    exists_radius_disk_subset y Set.univ isOpen_univ (Set.mem_univ y)
  let B := basicOpen (chartDisk y r) y (center_mem_chartDisk hr) δ
  let e := basicOpenPartialHomeomorph (x₀ := x₀) y r hr hclosed δ
  have hy : (⟨y, δ⟩ : Carrier X x₀) ∈ e.source := by
    change (⟨y, δ⟩ : Carrier X x₀) ∈ B
    exact mem_basicOpen_self (center_mem_chartDisk hr) δ
  refine ⟨e, hy, ?_⟩
  intro p hp
  rfl


/-- The equivalence between the preimage of a chart disk and `disk × fiber`. -/
noncomputable def chartFiberEquiv (x : X) (r : ℝ) (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) x x) r ⊆ (extChartAt 𝓘(ℂ) x).target) :
    (proj (x₀ := x₀) ⁻¹' chartDisk x r) ≃
      (chartDisk x r × Path.Homotopic.Quotient x₀ x) where
  toFun p :=
    (⟨p.1.1, p.2⟩,
      fiberClass x r hr hclosed p.1 p.2)
  invFun yq :=
    let P := Path.Homotopic.Quotient.mk
      (chartPath x r hr hclosed yq.1.1 yq.1.2)
    ⟨⟨yq.1.1, yq.2.trans P⟩, yq.1.2⟩
  left_inv p := by
    apply Subtype.ext
    -- compare the two points over the same base point
    let P := Path.Homotopic.Quotient.mk
      (chartPath x r hr hclosed p.1.1 p.2)
    have hmem : p.1 ∈ basicOpen (chartDisk x r) x (center_mem_chartDisk hr)
        (fiberClass x r hr hclosed p.1 p.2) :=
      mem_basicOpen_fiberClass x r hr hclosed p.1 p.2
    have hEq : (fiberClass x r hr hclosed p.1 p.2).trans P = p.1.2 := by
      dsimp only [fiberClass, P]
      calc
        (p.1.2.trans (Path.Homotopic.Quotient.symm
            (Path.Homotopic.Quotient.mk (chartPath x r hr hclosed p.1.1
              p.2)))).trans
            (Path.Homotopic.Quotient.mk (chartPath x r hr hclosed p.1.1
              p.2)) =
            p.1.2.trans ((Path.Homotopic.Quotient.symm
              (Path.Homotopic.Quotient.mk (chartPath x r hr hclosed p.1.1
                p.2))).trans
              (Path.Homotopic.Quotient.mk (chartPath x r hr hclosed p.1.1
                p.2))) :=
          Path.Homotopic.Quotient.trans_assoc _ _ _
        _ = p.1.2.trans (Path.Homotopic.Quotient.refl p.1.1) := by
          rw [Path.Homotopic.Quotient.symm_trans]
        _ = p.1.2 := Path.Homotopic.Quotient.trans_refl p.1.2
    change (⟨p.1.1, (fiberClass x r hr hclosed p.1 _).trans P⟩ : Carrier X x₀) = p.1
    rw [hEq]
  right_inv yq := by
    rcases yq with ⟨⟨y, hy⟩, γ⟩
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · -- the fibre coordinate is unchanged
      let P := Path.Homotopic.Quotient.mk (chartPath x r hr hclosed y hy)
      have hmem : (⟨y, γ.trans P⟩ : Carrier X x₀) ∈
          basicOpen (chartDisk x r) x (center_mem_chartDisk hr) γ :=
        mem_basicOpen_of_path (center_mem_chartDisk hr) hy
          (chartPath x r hr hclosed y hy) (chartPath_range x r hr hclosed y hy)
      have hfiber := fiberClass_eq_of_mem x r hr hclosed hmem
      simpa [P] using hfiber

lemma continuous_chartFiberEquiv (x : X) (r : ℝ) (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) x x) r ⊆ (extChartAt 𝓘(ℂ) x).target) :
    Continuous (chartFiberEquiv (x₀ := x₀) x r hr hclosed) := by
  classical
  let D := chartDisk x r
  let e := chartFiberEquiv (x₀ := x₀) x r hr hclosed
  rw [continuous_iff_continuousAt]
  intro p
  let γ := fiberClass x r hr hclosed p.1 p.2
  let Bγ := basicOpen D x (center_mem_chartDisk hr) γ
  have hpB : p.1 ∈ Bγ := mem_basicOpen_fiberClass x r hr hclosed p.1 p.2
  have hBopen : IsOpen Bγ :=
    isOpen_generateFrom_pathBasis (⟨x, r, hr, hclosed, γ, rfl⟩ : Bγ ∈ pathBasis X x₀)
  let O : Set (proj (x₀ := x₀) ⁻¹' D) := {q | q.1 ∈ Bγ}
  have hOopen : IsOpen O := hBopen.preimage continuous_subtype_val
  have hpO : p ∈ O := hpB
  let F : proj (x₀ := x₀) ⁻¹' D → D × Path.Homotopic.Quotient x₀ x :=
    fun q => (⟨q.1.1, q.2⟩, γ)
  have hFcont : Continuous F := by
    refine Continuous.prodMk ?_ continuous_const
    exact Continuous.subtype_mk (proj_continuous.comp continuous_subtype_val) _
  have hEq : e =ᶠ[𝓝 p] F := by
    filter_upwards [hOopen.mem_nhds hpO] with q hq
    change q.1 ∈ Bγ at hq
    show e q = (⟨q.1.1, q.2⟩, γ)
    apply Prod.ext
    · rfl
    · exact fiberClass_eq_of_mem x r hr hclosed hq
  exact hFcont.continuousAt.congr hEq.symm


lemma continuous_chartFiberEquiv_symm (x : X) (r : ℝ) (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) x x) r ⊆ (extChartAt 𝓘(ℂ) x).target) :
    Continuous (chartFiberEquiv (x₀ := x₀) x r hr hclosed).symm := by
  classical
  let D := chartDisk x r
  let e := chartFiberEquiv (x₀ := x₀) x r hr hclosed
  rw [continuous_iff_continuousAt]
  intro yq
  let γ : Path.Homotopic.Quotient x₀ x := yq.2
  let eSlice := basicOpenHomeomorph (x₀ := x₀) x r hr hclosed γ
  let sliceSec : D → proj (x₀ := x₀) ⁻¹' D := fun y =>
    ⟨(eSlice.symm y).1, by
      have hval : (eSlice.symm y).1.1 = y.1 := by
        have h := congrArg (fun t : chartDisk x r => (t : X)) (eSlice.apply_symm_apply y)
        change (eSlice (eSlice.symm y)).1 = y.1 at h
        exact h
      change (eSlice.symm y).1.1 ∈ chartDisk x r
      rw [hval]
      exact y.2⟩
  have hslice : Continuous sliceSec := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp eSlice.symm.continuous
  let Fs : D × Path.Homotopic.Quotient x₀ x → proj (x₀ := x₀) ⁻¹' D :=
    fun z => sliceSec z.1
  have hFs : Continuous Fs := hslice.comp continuous_fst
  let O : Set (D × Path.Homotopic.Quotient x₀ x) := {z | z.2 = γ}
  have hOopen : IsOpen O := (isOpen_discrete {γ}).preimage continuous_snd
  have hyO : yq ∈ O := rfl
  have hEq : e.symm =ᶠ[𝓝 yq] Fs := by
    filter_upwards [hOopen.mem_nhds hyO] with z hz
    change z.2 = γ at hz
    have hzEq : e (Fs z) = z := by
      apply Prod.ext
      · apply Subtype.ext
        have h := congrArg (fun t : chartDisk x r => (t : X))
          (eSlice.apply_symm_apply z.1)
        change (eSlice (eSlice.symm z.1)).1 = z.1.1 at h
        change (eSlice.symm z.1).1.1 = z.1.1
        exact h
      · change fiberClass x r hr hclosed (sliceSec z.1).1 (sliceSec z.1).2 = z.2
        rw [hz]
        exact fiberClass_eq_of_mem x r hr hclosed (eSlice.symm z.1).2
    calc
      e.symm z = e.symm (e (Fs z)) := by rw [hzEq]
      _ = Fs z := e.symm_apply_apply (Fs z)
  exact hFs.continuousAt.congr hEq.symm


/-- The homeomorphism between the preimage of a chart disk and `disk × fiber`. -/
noncomputable def chartFiberHomeomorph (x : X) (r : ℝ) (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) x x) r ⊆ (extChartAt 𝓘(ℂ) x).target) :
    (proj (x₀ := x₀) ⁻¹' chartDisk x r) ≃ₜ
      (chartDisk x r × Path.Homotopic.Quotient x₀ x) where
  toEquiv := chartFiberEquiv (x₀ := x₀) x r hr hclosed
  continuous_toFun := continuous_chartFiberEquiv x r hr hclosed
  continuous_invFun := continuous_chartFiberEquiv_symm x r hr hclosed

/-- Every point of `X` is evenly covered by the projection, with fibre the discrete
path-homotopy quotient. -/
theorem isEvenlyCovered_proj (x : X) :
    IsEvenlyCovered (proj (x₀ := x₀)) x (Path.Homotopic.Quotient x₀ x) := by
  obtain ⟨r, hr, hclosed, -⟩ :=
    exists_radius_disk_subset x Set.univ isOpen_univ (Set.mem_univ x)
  let D := chartDisk x r
  have hDopen : IsOpen D := isOpen_chartDisk x r
  have hpreopen : IsOpen (proj (x₀ := x₀) ⁻¹' D) := hDopen.preimage proj_continuous
  exact ⟨inferInstance, D, center_mem_chartDisk hr, hDopen, hpreopen,
    chartFiberHomeomorph (x₀ := x₀) x r hr hclosed, fun p => rfl⟩

/-- The projection is a covering map. -/
theorem isCoveringMap_proj : IsCoveringMap (proj (x₀ := x₀)) := by
  intro x
  exact (isEvenlyCovered_proj (x₀ := x₀) x).to_isEvenlyCovered_preimage


/-- The total space of the construction is Hausdorff. -/
instance carrierT2Space [T2Space X] : T2Space (Carrier X x₀) := by
  constructor
  intro p q hpq
  by_cases hproj : p.1 = q.1
  · obtain ⟨r, hr, hclosed, -⟩ :=
      exists_radius_disk_subset p.1 Set.univ isOpen_univ (Set.mem_univ p.1)
    let D := chartDisk p.1 r
    have hDopen : IsOpen D := isOpen_chartDisk p.1 r
    have hpreopen : IsOpen (proj (x₀ := x₀) ⁻¹' D) := hDopen.preimage proj_continuous
    let H := chartFiberHomeomorph (x₀ := x₀) p.1 r hr hclosed
    let p' : proj (x₀ := x₀) ⁻¹' D := ⟨p, by
      change p.1 ∈ D
      exact center_mem_chartDisk hr⟩
    let q' : proj (x₀ := x₀) ⁻¹' D := ⟨q, by
      change q.1 ∈ D
      rw [← hproj]
      exact center_mem_chartDisk hr⟩
    let i : Path.Homotopic.Quotient x₀ p.1 := (H p').2
    let j : Path.Homotopic.Quotient x₀ p.1 := (H q').2
    have hij : i ≠ j := by
      intro hij
      apply hpq
      have hfirst : (H p').1 = (H q').1 := by
        apply Subtype.ext
        exact hproj
      have hHeq : H p' = H q' := Prod.ext hfirst hij
      have hp'q' : p' = q' := H.injective hHeq
      exact congrArg Subtype.val hp'q'
    let Ui : Set (proj (x₀ := x₀) ⁻¹' D) :=
      H ⁻¹' (Set.univ ×ˢ ({i} : Set (Path.Homotopic.Quotient x₀ p.1)))
    let Uj : Set (proj (x₀ := x₀) ⁻¹' D) :=
      H ⁻¹' (Set.univ ×ˢ ({j} : Set (Path.Homotopic.Quotient x₀ p.1)))
    have hUiopne : IsOpen Ui :=
      (isOpen_univ.prod (isOpen_discrete _)).preimage H.continuous
    have hUjopne : IsOpen Uj :=
      (isOpen_univ.prod (isOpen_discrete _)).preimage H.continuous
    let U : Set (Carrier X x₀) := Subtype.val '' Ui
    let V : Set (Carrier X x₀) := Subtype.val '' Uj
    have hUopen : IsOpen U := hpreopen.isOpenMap_subtype_val _ hUiopne
    have hVopen : IsOpen V := hpreopen.isOpenMap_subtype_val _ hUjopne
    have hpU : p ∈ U := ⟨p', ⟨Set.mem_univ _, rfl⟩, rfl⟩
    have hqV : q ∈ V := ⟨q', ⟨Set.mem_univ _, rfl⟩, rfl⟩
    have hdisj : Disjoint U V := by
      rw [Set.disjoint_left]
      rintro r ⟨x, hx, rfl⟩ ⟨y, hy, hyval⟩
      have hyx : y = x := Subtype.ext hyval
      subst hyx
      exact hij (hx.2.symm.trans hy.2)
    exact ⟨U, V, hUopen, hVopen, hpU, hqV, hdisj⟩
  · obtain ⟨U, V, hUopen, hVopen, hpU, hqV, hdisj⟩ := t2_separation hproj
    refine ⟨proj (x₀ := x₀) ⁻¹' U, proj (x₀ := x₀) ⁻¹' V,
      hUopen.preimage proj_continuous, hVopen.preimage proj_continuous,
      hpU, hqV, ?_⟩
    rw [Set.disjoint_left]
    intro r hr hr'
    exact Set.disjoint_left.mp hdisj hr hr'

end Topology
end ChartPaths

section Manifold

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {x₀ : X}

/-- A chosen chart disk radius for a point of the universal cover. -/
noncomputable def localChartRadius (p : Carrier X x₀) : ℝ :=
  Classical.choose (exists_radius_disk_subset p.1 Set.univ isOpen_univ (Set.mem_univ p.1))

lemma localChartRadius_pos (p : Carrier X x₀) : 0 < localChartRadius p :=
  (Classical.choose_spec (exists_radius_disk_subset p.1 Set.univ isOpen_univ
    (Set.mem_univ p.1))).1

lemma localChartRadius_closedBall (p : Carrier X x₀) :
    Metric.closedBall (extChartAt 𝓘(ℂ) p.1 p.1) (localChartRadius p) ⊆
      (extChartAt 𝓘(ℂ) p.1).target :=
  (Classical.choose_spec (exists_radius_disk_subset p.1 Set.univ isOpen_univ
    (Set.mem_univ p.1))).2.1

/-- A chosen partial homeomorphism from the universal cover to `X` around `p`. -/
noncomputable def localChartPartial (p : Carrier X x₀) :
    OpenPartialHomeomorph (Carrier X x₀) X :=
  basicOpenPartialHomeomorph (x₀ := x₀) p.1 (localChartRadius p) (localChartRadius_pos p)
    (localChartRadius_closedBall p) p.2

/-- The chosen complex chart at a point of the universal cover. -/
noncomputable def chartAtCarrier (p : Carrier X x₀) :
    OpenPartialHomeomorph (Carrier X x₀) ℂ :=
  (localChartPartial p).trans (chartAt ℂ p.1)

lemma mem_chartAtCarrier_source (p : Carrier X x₀) :
    p ∈ (chartAtCarrier p).source := by
  rw [chartAtCarrier, OpenPartialHomeomorph.trans_source]
  constructor
  · exact mem_basicOpen_self (center_mem_chartDisk (localChartRadius_pos p)) p.2
  · change p.1 ∈ (chartAt ℂ p.1).source
    exact mem_chart_source ℂ p.1

lemma chartAtCarrier_source_subset_local (p : Carrier X x₀) :
    (chartAtCarrier p).source ⊆ (localChartPartial p).source := by
  rw [chartAtCarrier, OpenPartialHomeomorph.trans_source]
  exact Set.inter_subset_left

lemma chartAtCarrier_apply {p : Carrier X x₀} {q : Carrier X x₀}
    (hq : q ∈ (chartAtCarrier p).source) :
    chartAtCarrier p q = chartAt ℂ p.1 (proj q) :=
  rfl

lemma chartAtCarrier_symm_apply {p : Carrier X x₀} {z : ℂ}
    (hz : z ∈ (chartAtCarrier p).target) :
    (chartAtCarrier p).symm z =
      (localChartPartial p).symm ((chartAt ℂ p.1).symm z) := by
  rw [chartAtCarrier, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
  rfl

lemma proj_localChartPartial_symm {p : Carrier X x₀} {y : X}
    (hy : y ∈ (localChartPartial p).target) :
    proj ((localChartPartial p).symm y) = y :=
  (localChartPartial p).right_inv hy

lemma chartAtCarrier_transition_source_subset (p q : Carrier X x₀) :
    ((chartAtCarrier p).symm.trans (chartAtCarrier q)).source ⊆
      ((chartAt ℂ p.1).symm.trans (chartAt ℂ q.1)).source := by
  intro x hx
  rw [OpenPartialHomeomorph.trans_source] at hx ⊢
  obtain ⟨hx1, hx2⟩ := hx
  have hxt : x ∈ (chartAtCarrier p).target := hx1
  have hxt' := hxt
  rw [chartAtCarrier, OpenPartialHomeomorph.trans_target] at hxt'
  obtain ⟨hbaseTarget, hlocalTarget⟩ := hxt'
  have hqsrc : (chartAtCarrier p).symm x ∈ (chartAtCarrier q).source := hx2
  rw [chartAtCarrier, OpenPartialHomeomorph.trans_source] at hqsrc
  obtain ⟨hqLocal, hqBase⟩ := hqsrc
  have hproj : proj ((chartAtCarrier p).symm x) = (chartAt ℂ p.1).symm x := by
    rw [chartAtCarrier_symm_apply hxt]
    exact proj_localChartPartial_symm hlocalTarget
  have hqBase' : (chartAt ℂ p.1).symm x ∈ (chartAt ℂ q.1).source := by
    change proj ((chartAtCarrier p).symm x) ∈ (chartAt ℂ q.1).source at hqBase
    rwa [hproj] at hqBase
  exact ⟨hbaseTarget, hqBase'⟩

lemma chartAtCarrier_transition_eqOn (p q : Carrier X x₀) :
    Set.EqOn ((chartAtCarrier p).symm.trans (chartAtCarrier q))
      ((chartAt ℂ p.1).symm.trans (chartAt ℂ q.1))
      ((chartAtCarrier p).symm.trans (chartAtCarrier q)).source := by
  intro x hx
  rw [OpenPartialHomeomorph.trans_source] at hx
  obtain ⟨hx1, hx2⟩ := hx
  have hxt : x ∈ (chartAtCarrier p).target := hx1
  have hx2q : (chartAtCarrier p).symm x ∈ (chartAtCarrier q).source := hx2
  have hxt' := hxt
  rw [chartAtCarrier, OpenPartialHomeomorph.trans_target] at hxt'
  obtain ⟨_, hlocalTarget⟩ := hxt'
  have hproj : proj ((chartAtCarrier p).symm x) = (chartAt ℂ p.1).symm x := by
    rw [chartAtCarrier_symm_apply hxt]
    exact proj_localChartPartial_symm hlocalTarget
  rw [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.trans_apply]
  rw [chartAtCarrier_apply hx2q]
  change chartAt ℂ q.1 (proj ((chartAtCarrier p).symm x)) =
    chartAt ℂ q.1 ((chartAt ℂ p.1).symm x)
  rw [hproj]

/-- The complex charted-space structure on the universal cover, obtained by pulling back the
charts of `X` along the projection. -/
instance carrierChartedSpace : ChartedSpace ℂ (Carrier X x₀) where
  atlas := Set.range (chartAtCarrier (x₀ := x₀))
  chartAt := chartAtCarrier
  mem_chart_source := mem_chartAtCarrier_source
  chart_mem_atlas p := ⟨p, rfl⟩

/-- The pulled-back atlas makes the universal cover an analytic manifold of the same dimension. -/
instance carrierIsManifold : IsManifold 𝓘(ℂ) ω (Carrier X x₀) := by
  apply isManifold_of_contDiffOn 𝓘(ℂ) ω (Carrier X x₀)
  intro e e' he he'
  rcases he with ⟨p, rfl⟩
  rcases he' with ⟨q, rfl⟩
  let f := (chartAtCarrier p).symm.trans (chartAtCarrier q)
  let g := (chartAt ℂ p.1).symm.trans (chartAt ℂ q.1)
  have hg_mem : g ∈ contDiffGroupoid ω 𝓘(ℂ) :=
    IsManifold.compatible_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas p.1 (I := 𝓘(ℂ)) (n := ω))
      (IsManifold.chart_mem_maximalAtlas q.1 (I := 𝓘(ℂ)) (n := ω))
  have hg_contMDiff : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω g g.source :=
    contMDiffOn_of_mem_contDiffGroupoid hg_mem
  have hg_contDiff : ContDiffOn ℂ ω g g.source :=
    contMDiffOn_iff_contDiffOn.mp hg_contMDiff
  have hf_contDiff : ContDiffOn ℂ ω f f.source :=
    hg_contDiff.congr_mono (chartAtCarrier_transition_eqOn p q)
      (chartAtCarrier_transition_source_subset p q)
  have hfun : (𝓘(ℂ) ∘ (f : ℂ → ℂ) ∘ 𝓘(ℂ).symm) = f := by
    ext z
    simp [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm]
  have hset : (𝓘(ℂ).symm ⁻¹' f.source ∩ Set.range (𝓘(ℂ) : ℂ → ℂ)) = f.source := by
    ext z
    simp [modelWithCornersSelf_coe_symm, ModelWithCorners.range_eq_univ]
  rw [hfun, hset]
  exact hf_contDiff

lemma extChartAt_modelSelf_eq_chartAt {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (p : M) : extChartAt 𝓘(ℂ) p = (chartAt ℂ p).toPartialEquiv := by
  apply PartialEquiv.ext
  · intro x
    rw [extChartAt_coe]
    simp [modelWithCornersSelf_coe]
  · intro z
    rw [extChartAt_coe_symm]
    simp [modelWithCornersSelf_coe_symm]
  · exact extChartAt_source (I := 𝓘(ℂ)) p


set_option backward.isDefEq.respectTransparency false in
/-- The projection from the universal cover to the base is analytic. -/
theorem proj_mdifferentiable :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (proj (x₀ := x₀)) := by
  rw [mdifferentiable_iff]
  constructor
  · exact proj_continuous
  · intro p y
    rw [extChartAt_modelSelf_eq_chartAt p, extChartAt_modelSelf_eq_chartAt y]
    change DifferentiableOn ℂ
      (fun z => chartAt ℂ y (proj ((chartAtCarrier p).symm z)))
      ((chartAtCarrier p).target ∩
        (chartAtCarrier p).symm ⁻¹' proj (x₀ := x₀) ⁻¹' (chartAt ℂ y).source)
    let g := (chartAt ℂ p.1).symm.trans (chartAt ℂ y)
    have hg_mem : g ∈ contDiffGroupoid ω 𝓘(ℂ) :=
      IsManifold.compatible_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas p.1 (I := 𝓘(ℂ)) (n := ω))
        (IsManifold.chart_mem_maximalAtlas y (I := 𝓘(ℂ)) (n := ω))
    have hg_contMDiff : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω g g.source :=
      contMDiffOn_of_mem_contDiffGroupoid hg_mem
    have hg_contDiff : ContDiffOn ℂ ω g g.source :=
      contMDiffOn_iff_contDiffOn.mp hg_contMDiff
    have hg_diff : DifferentiableOn ℂ g g.source :=
      hg_contDiff.differentiableOn (by simp)
    let S := (chartAtCarrier p).target ∩
      (chartAtCarrier p).symm ⁻¹' proj (x₀ := x₀) ⁻¹' (chartAt ℂ y).source
    have hEq : Set.EqOn (fun z => chartAt ℂ y (proj ((chartAtCarrier p).symm z))) g S := by
      intro z hz
      rcases hz with ⟨hzTarget, hzProj⟩
      have htarget' := hzTarget
      rw [chartAtCarrier, OpenPartialHomeomorph.trans_target] at htarget'
      obtain ⟨_, hzLocalTarget⟩ := htarget'
      have hproj : proj (x₀ := x₀) ((chartAtCarrier p).symm z) =
          (chartAt ℂ p.1).symm z := by
        rw [chartAtCarrier_symm_apply hzTarget]
        exact proj_localChartPartial_symm hzLocalTarget
      dsimp only [g]
      rw [OpenPartialHomeomorph.trans_apply, hproj]
    have hSsub : S ⊆ g.source := by
      intro z hz
      rcases hz with ⟨hzTarget, hzProj⟩
      have htarget' := hzTarget
      rw [chartAtCarrier, OpenPartialHomeomorph.trans_target] at htarget'
      obtain ⟨hzBaseTarget, hzLocalTarget⟩ := htarget'
      have hproj : proj (x₀ := x₀) ((chartAtCarrier p).symm z) =
          (chartAt ℂ p.1).symm z := by
        rw [chartAtCarrier_symm_apply hzTarget]
        exact proj_localChartPartial_symm hzLocalTarget
      have hzBaseSource : (chartAt ℂ p.1).symm z ∈ (chartAt ℂ y).source := by
        change proj (x₀ := x₀) ((chartAtCarrier p).symm z) ∈ (chartAt ℂ y).source at hzProj
        rwa [hproj] at hzProj
      change z ∈ ((chartAt ℂ p.1).symm.trans (chartAt ℂ y)).source
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hzBaseTarget, hzBaseSource⟩
    exact hg_diff.congr_mono (fun z hz => hEq hz) hSsub


end Manifold

section SimpleConnectivity

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {x₀ : X}

/-- The prefix of a path from its start to time `t`. -/
noncomputable def prefixPath {x : X} (omega : Path x₀ x) (t : unitInterval) :
    Path x₀ (omega t) :=
  (omega.subpath 0 t).cast omega.source.symm rfl

/-- The homotopy class of the prefix of `omega` up to time `t`. -/
noncomputable def prefixClass {x : X} (omega : Path x₀ x) (t : unitInterval) :
    Path.Homotopic.Quotient x₀ (omega t) :=
  Path.Homotopic.Quotient.mk (prefixPath omega t)

lemma cast_trans_quotient_eq {a b c a' : X} (γ : Path.Homotopic.Quotient a b)
    (β : Path.Homotopic.Quotient b c) (h : a' = a) :
    (γ.cast h rfl).trans β = (γ.trans β).cast h rfl := by
  induction γ using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction β using Path.Homotopic.Quotient.ind with
    | mk q =>
      have hp : (p.cast h rfl).trans q = (p.trans q).cast h rfl := by
        simpa using (Path.cast_trans p q h rfl rfl).symm
      exact congrArg Path.Homotopic.Quotient.mk hp

lemma prefixClass_eq_trans_subpath_le {x : X} (omega : Path x₀ x) {a b : unitInterval}
    (hab : a ≤ b) :
    prefixClass omega b =
      (prefixClass omega a).trans (Path.Homotopic.Quotient.mk (omega.subpath a b)) := by
  rw [prefixClass, prefixClass, prefixPath, prefixPath,
    Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_cast,
    cast_trans_quotient_eq]
  rw [Path.Homotopic.mk_subpath_trans_mk_subpath]

lemma prefixClass_eq_trans_subpath_ge {x : X} (omega : Path x₀ x) {a b : unitInterval}
    (hab : b ≤ a) :
    prefixClass omega b =
      (prefixClass omega a).trans (Path.Homotopic.Quotient.mk (omega.subpath a b)) := by
  have h := prefixClass_eq_trans_subpath_le omega hab
  -- Let `C = mk (omega.subpath b a)`. Then `prefix b = prefix a ⬝ C`.
  let C : Path.Homotopic.Quotient (omega b) (omega a) :=
    Path.Homotopic.Quotient.mk (omega.subpath b a)
  have hCsymm : Path.Homotopic.Quotient.symm C =
      Path.Homotopic.Quotient.mk (omega.subpath a b) := by
    dsimp only [C]
    rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_subpath]
  calc
    prefixClass omega b = (prefixClass omega b).trans (Path.Homotopic.Quotient.refl (omega b)) :=
      (Path.Homotopic.Quotient.trans_refl _).symm
    _ = (prefixClass omega b).trans
          (C.trans (Path.Homotopic.Quotient.symm C)) := by
      rw [Path.Homotopic.Quotient.trans_symm]
    _ = ((prefixClass omega b).trans C).trans (Path.Homotopic.Quotient.symm C) :=
      (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
    _ = (prefixClass omega a).trans (Path.Homotopic.Quotient.symm C) := by rw [h]
    _ = (prefixClass omega a).trans (Path.Homotopic.Quotient.mk (omega.subpath a b)) := by rw [hCsymm]

lemma prefixClass_eq_trans_subpath {x : X} (omega : Path x₀ x) (a b : unitInterval) :
    prefixClass omega b =
      (prefixClass omega a).trans (Path.Homotopic.Quotient.mk (omega.subpath a b)) := by
  by_cases h : a ≤ b
  · exact prefixClass_eq_trans_subpath_le omega h
  · exact prefixClass_eq_trans_subpath_ge omega (le_of_not_ge h)

/-- The canonical lift of a path in `X` to the path-homotopy universal cover. -/
noncomputable def canonicalLift {x : X} (omega : Path x₀ x) (t : unitInterval) :
    Carrier X x₀ :=
  ⟨omega t, prefixClass omega t⟩

lemma prefixPath_one_cast_eq {x : X} (omega : Path x₀ x) :
    (prefixPath omega 1).cast rfl omega.target.symm = omega := by
  rw [prefixPath, Path.subpath_zero_one]
  ext s
  simp [Path.cast_coe]

lemma prefixPath_zero_cast_eq {x : X} (omega : Path x₀ x) :
    (prefixPath omega 0).cast rfl omega.source.symm = Path.refl x₀ := by
  rw [prefixPath, Path.subpath_self]
  ext s
  simp [Path.cast_coe, omega.source]

lemma prefixClass_one_cast {x : X} (omega : Path x₀ x) :
    (prefixClass omega 1).cast rfl omega.target.symm =
      Path.Homotopic.Quotient.mk omega := by
  rw [prefixClass, ← Path.Homotopic.Quotient.mk_cast, prefixPath_one_cast_eq]

lemma prefixClass_zero_cast {x : X} (omega : Path x₀ x) :
    (prefixClass omega 0).cast rfl omega.source.symm =
      Path.Homotopic.Quotient.refl x₀ := by
  rw [prefixClass, ← Path.Homotopic.Quotient.mk_cast, prefixPath_zero_cast_eq]
  rfl

/-- The basepoint of the universal cover. -/
def basePt : Carrier X x₀ :=
  ⟨x₀, Path.Homotopic.Quotient.refl x₀⟩

lemma canonicalLift_zero {x : X} (omega : Path x₀ x) :
    canonicalLift omega 0 = basePt := by
  refine Sigma.ext omega.source ?_
  have hcast := prefixClass_zero_cast omega
  have hheq : (Path.Homotopic.Quotient.refl x₀ : Path.Homotopic.Quotient x₀ x₀) ≍
      prefixClass omega 0 := by
    have h := Path.Homotopic.Quotient.cast_heq (γ := prefixClass omega 0)
      (x' := x₀) (y' := x₀) rfl omega.source.symm
    rwa [hcast] at h
  exact hheq.symm

lemma canonicalLift_one {x : X} (omega : Path x₀ x) :
    canonicalLift omega 1 = ⟨x, Path.Homotopic.Quotient.mk omega⟩ := by
  refine Sigma.ext omega.target ?_
  have hcast := prefixClass_one_cast omega
  have hheq : (Path.Homotopic.Quotient.mk omega : Path.Homotopic.Quotient x₀ x) ≍
      prefixClass omega 1 := by
    have h := Path.Homotopic.Quotient.cast_heq (γ := prefixClass omega 1)
      (x' := x₀) (y' := x) rfl omega.target.symm
    rwa [hcast] at h
  exact hheq.symm


lemma convexComb_dist_le {a b : unitInterval} (s : unitInterval) :
    dist (Set.Icc.convexComb a b s) a ≤ dist b a := by
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  have hq : ((Set.Icc.convexComb a b s : unitInterval) : ℝ) - (a : ℝ) =
      (s : ℝ) * ((b : ℝ) - (a : ℝ)) := by
    rw [Set.Icc.coe_convexComb]
    ring
  rw [hq, abs_mul, abs_of_nonneg s.2.1]
  exact mul_le_of_le_one_left (abs_nonneg _) s.2.2

lemma canonicalLift_continuous {x : X} (omega : Path x₀ x) :
    Continuous (canonicalLift (x₀ := x₀) omega) := by
  classical
  rw [pathBasis_isTopologicalBasis.continuous_iff]
  rintro B ⟨y, r, hr, hclosed, γ, rfl⟩
  rw [isOpen_iff_mem_nhds]
  intro t0 ht0
  let D := chartDisk y r
  have hDopen : IsOpen D := isOpen_chartDisk y r
  have ht0' : ∃ (_ : omega t0 ∈ chartDisk y r) (α : Path y (omega t0)),
      Set.range α ⊆ chartDisk y r ∧
        prefixClass omega t0 = γ.trans (Path.Homotopic.Quotient.mk α) := by
    simpa [canonicalLift, basicOpen] using ht0
  obtain ⟨ht0D, α, hα, hprefix⟩ := ht0'
  have hOopen : IsOpen (omega ⁻¹' D) := hDopen.preimage omega.continuous
  obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp (hOopen.mem_nhds ht0D)
  refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδpos)) ?_
  intro t ht
  have htdist : dist t t0 < δ := Metric.mem_ball.mp ht
  let σ := omega.subpath t0 t
  have hsub_range : Set.range σ ⊆ D := by
    rintro _ ⟨s, rfl⟩
    apply hball
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (convexComb_dist_le s) htdist)
  have hΩD : omega t ∈ D := by
    apply hball
    exact Metric.mem_ball.mpr htdist
  refine ⟨hΩD, α.trans σ, ?_, ?_⟩
  · rw [Path.trans_range]
    exact Set.union_subset hα hsub_range
  · calc
      prefixClass omega t =
          (prefixClass omega t0).trans (Path.Homotopic.Quotient.mk σ) :=
        prefixClass_eq_trans_subpath omega t0 t
      _ = (γ.trans (Path.Homotopic.Quotient.mk α)).trans
            (Path.Homotopic.Quotient.mk σ) := by rw [hprefix]
      _ = γ.trans ((Path.Homotopic.Quotient.mk α).trans
            (Path.Homotopic.Quotient.mk σ)) :=
        Path.Homotopic.Quotient.trans_assoc _ _ _
      _ = γ.trans (Path.Homotopic.Quotient.mk (α.trans σ)) := by
        rw [← Path.Homotopic.Quotient.mk_trans]


lemma exists_path_basePt (p : Carrier X x₀) : Nonempty (Path basePt p) := by
  rcases p with ⟨x, δ⟩
  obtain ⟨omega, homega⟩ := Path.Homotopic.Quotient.mk_surjective δ
  have h1 : canonicalLift (x₀ := x₀) omega 1 = (⟨x, δ⟩ : Carrier X x₀) := by
    rw [canonicalLift_one]
    rw [homega]
  refine ⟨{
    toFun := canonicalLift (x₀ := x₀) omega
    continuous_toFun := canonicalLift_continuous omega
    source' := canonicalLift_zero omega
    target' := h1 }⟩

instance carrierPathConnected : PathConnectedSpace (Carrier X x₀) := by
  haveI : LocallyPathConnectedSpace ℂ := inferInstance
  haveI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  haveI : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  refine ⟨⟨basePt⟩, ?_⟩
  intro p q
  obtain ⟨γp⟩ := exists_path_basePt p
  obtain ⟨γq⟩ := exists_path_basePt q
  exact ⟨(γp.symm).trans γq⟩


lemma loop_eq_canonicalLift (eta : Path basePt basePt) :
    (fun t => eta t) =
      canonicalLift (x₀ := x₀) (eta.map (proj_continuous (x₀ := x₀))) := by
  let omega : Path x₀ x₀ := eta.map (proj_continuous (x₀ := x₀))
  have he : proj (x₀ := x₀) ∘ (fun t => eta t) =
      proj (x₀ := x₀) ∘ canonicalLift (x₀ := x₀) omega := by
    funext t
    rfl
  have h0 : (fun t => eta t) 0 = canonicalLift (x₀ := x₀) omega 0 := by
    change eta 0 = canonicalLift (x₀ := x₀) omega 0
    rw [eta.source, canonicalLift_zero]
  exact ((isCoveringMap_proj (x₀ := x₀)).eq_of_comp_eq eta.continuous
    (canonicalLift_continuous omega) he 0 h0)

lemma loop_nullhomotopic_base
    (eta : Path (basePt (x₀ := x₀)) (basePt (x₀ := x₀))) :
    eta.Homotopic (Path.refl (basePt (x₀ := x₀))) := by
  let omega : Path x₀ x₀ := eta.map (proj_continuous (x₀ := x₀))
  have hfun := loop_eq_canonicalLift eta
  have hbaseEq : basePt = (⟨x₀, Path.Homotopic.Quotient.mk omega⟩ : Carrier X x₀) := by
    calc
      basePt = eta 1 := eta.target.symm
      _ = canonicalLift (x₀ := x₀) omega 1 := congr_fun hfun 1
      _ = (⟨x₀, Path.Homotopic.Quotient.mk omega⟩ : Carrier X x₀) :=
        canonicalLift_one omega
  have hmk : Path.Homotopic.Quotient.mk omega = Path.Homotopic.Quotient.refl x₀ := by
    have h := hbaseEq.symm
    rw [basePt] at h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    exact h.2
  have hω : omega.Homotopic (Path.refl x₀) := by
    apply Path.Homotopic.Quotient.eq.mp
    simpa [Path.Homotopic.Quotient.mk_refl] using hmk
  have hcomp : (ContinuousMap.comp
        (⟨proj (x₀ := x₀), proj_continuous⟩ : C(Carrier X x₀, X)) eta.toContinuousMap).HomotopicRel
      (ContinuousMap.comp
        (⟨proj (x₀ := x₀), proj_continuous⟩ : C(Carrier X x₀, X))
        (Path.refl basePt).toContinuousMap) {0, 1} := by
    refine ⟨?_⟩
    have hrel := hω.some
    convert hrel using 2 <;> ext t <;> rfl
  have hrel : eta.toContinuousMap.HomotopicRel
      (Path.refl basePt).toContinuousMap ({0, 1} : Set unitInterval) := by
    refine ((isCoveringMap_proj (x₀ := x₀)).homotopicRel_iff_comp
      (S := ({0, 1} : Set unitInterval)) ?_).mpr hcomp
    refine ⟨0, by simp, ?_⟩
    exact eta.source
  change eta.toContinuousMap.HomotopicRel (Path.refl basePt).toContinuousMap {0,1}
  exact hrel


lemma loop_nullhomotopic_of_base {Y : Type*} [TopologicalSpace Y] [PathConnectedSpace Y]
    {b : Y} (hb : ∀ eta : Path b b, eta.Homotopic (Path.refl b))
    {y : Y} (gamma : Path y y) : gamma.Homotopic (Path.refl y) := by
  let tau : Path b y := PathConnectedSpace.somePath b y
  let eta : Path b b := tau.trans (gamma.trans tau.symm)
  have hη : eta.Homotopic (Path.refl b) := hb eta
  have hqη : Path.Homotopic.Quotient.mk eta =
      Path.Homotopic.Quotient.refl b :=
    Path.Homotopic.Quotient.eq.mpr hη
  let q : Path.Homotopic.Quotient b y := Path.Homotopic.Quotient.mk tau
  let g : Path.Homotopic.Quotient y y := Path.Homotopic.Quotient.mk gamma
  have hqη' : q.trans (g.trans (Path.Homotopic.Quotient.symm q)) =
      Path.Homotopic.Quotient.refl b := by
    simpa [q, g, eta, Path.Homotopic.Quotient.mk_trans] using hqη
  have h1 := congrArg (fun z : Path.Homotopic.Quotient b b =>
      Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.symm q)
        (Path.Homotopic.Quotient.trans z q)) hqη'
  have hg : g = Path.Homotopic.Quotient.refl y := by
    have hleft : (Path.Homotopic.Quotient.symm q).trans (q.trans g) = g := by
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
    have hright : (Path.Homotopic.Quotient.symm q).trans (q.trans g) =
        Path.Homotopic.Quotient.refl y := by
      simpa only [Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl,
        Path.Homotopic.Quotient.symm_trans] using h1
    exact hleft.symm.trans hright
  apply Path.Homotopic.Quotient.eq.mp
  simpa [g] using hg

instance carrierSimplyConnected : SimplyConnectedSpace (Carrier X x₀) := by
  haveI : LocallyPathConnectedSpace ℂ := inferInstance
  haveI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  haveI : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, ?_⟩
  intro y gamma
  exact loop_nullhomotopic_of_base (b := (basePt (x₀ := x₀)))
    loop_nullhomotopic_base gamma


/-- A chosen chart-disk radius at a point of the base. -/
noncomputable def baseDiskRadius (x : X) : ℝ :=
  Classical.choose (exists_radius_disk_subset x Set.univ isOpen_univ (Set.mem_univ x))

lemma baseDiskRadius_pos (x : X) : 0 < baseDiskRadius x :=
  (Classical.choose_spec (exists_radius_disk_subset x Set.univ isOpen_univ
    (Set.mem_univ x))).1

lemma baseDiskRadius_closedBall (x : X) :
    Metric.closedBall (extChartAt 𝓘(ℂ) x x) (baseDiskRadius x) ⊆
      (extChartAt 𝓘(ℂ) x).target :=
  (Classical.choose_spec (exists_radius_disk_subset x Set.univ isOpen_univ
    (Set.mem_univ x))).2.1


lemma exists_countable_chartDisk_cover [SecondCountableTopology X] :
    ∃ (ι : Type u) (_ : Countable ι) (D : ι → Set X),
      (∀ i, IsOpen (D i)) ∧
      (∀ i, ∃ c r, 0 < r ∧
        Metric.closedBall (extChartAt 𝓘(ℂ) c c) r ⊆ (extChartAt 𝓘(ℂ) c).target ∧
        D i = chartDisk c r) ∧
      (∀ x, ∃ i, x ∈ D i) := by
  classical
  let Uc : X → Set X := fun x => chartDisk x (baseDiskRadius x)
  have hUc_open : ∀ x, IsOpen (Uc x) := fun x => isOpen_chartDisk x (baseDiskRadius x)
  have hUc_mem : ∀ x, x ∈ Uc x := fun x => center_mem_chartDisk (baseDiskRadius_pos x)
  haveI : LindelofSpace X := inferInstance
  obtain ⟨t, htc, hcov⟩ := isLindelof_univ.elim_countable_subcover Uc hUc_open
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hUc_mem x⟩)
  haveI : Countable t := htc.to_subtype
  refine ⟨t, inferInstance, fun i => Uc i.1, ?_, ?_, ?_⟩
  · intro i
    exact hUc_open i.1
  · intro i
    exact ⟨i.1, baseDiskRadius i.1, baseDiskRadius_pos i.1,
      baseDiskRadius_closedBall i.1, rfl⟩
  · intro x
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
    exact ⟨⟨i, hi⟩, hx⟩

lemma exists_countable_dense_with_base [SecondCountableTopology X] (x₀ : X) :
    ∃ V : Set X, V.Countable ∧ Dense V ∧ x₀ ∈ V := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense X
  exact ⟨insert x₀ s, hsc.insert x₀, hsd.mono (Set.subset_insert x₀ s), Set.mem_insert _ _⟩


lemma exists_path_partition
    {ι : Type u} {D : ι → Set X}
    (hDopen : ∀ i, IsOpen (D i)) (hcover : ∀ x, ∃ i, x ∈ D i)
    {x : X} (gamma : Path x₀ x) :
    ∃ (N : ℕ) (t : ℕ → unitInterval) (d : ℕ → ι),
      0 < N ∧ t 0 = 0 ∧ t N = 1 ∧ Monotone t ∧
      ∀ k < N,
        Set.range (gamma.subpath (t k) (t (k + 1))) ⊆ D (d k) := by
  classical
  let c : ι → Set unitInterval := fun i => gamma ⁻¹' D i
  have hc_open : ∀ i, IsOpen (c i) := fun i => (hDopen i).preimage gamma.continuous
  have hc_cover : (Set.univ : Set unitInterval) ⊆ ⋃ i, c i := by
    intro s _
    obtain ⟨i, hi⟩ := hcover (gamma s)
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨t, ht0, htmono, ⟨N, hN⟩, hseg⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hc_open hc_cover
  have hNpos : 0 < N := by
    by_contra hnot
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos hnot
    have htN : t 0 = 1 := by
      have := hN 0 (by omega)
      simpa [hN0] using this
    have h01 : (0 : unitInterval) = 1 := by
      simpa [ht0] using htN
    exact zero_ne_one h01
  have htN : t N = 1 := hN N le_rfl
  choose d hd using hseg
  refine ⟨N, t, d, hNpos, ht0, htN, htmono, ?_⟩
  intro k hk
  rw [Path.range_subpath_of_le gamma (t k) (t (k + 1)) (htmono (Nat.le_succ k))]
  intro y hy
  rcases hy with ⟨s, hs, rfl⟩
  exact hd k hs


/-- Product of a finite sequence of path-homotopy classes indexed by `Fin`. -/
noncomputable def concatQFin {X : Type*} [TopologicalSpace X] :
    (N : ℕ) → (v : Fin (N + 1) → X) →
      (∀ k : Fin N, Path.Homotopic.Quotient (v k.castSucc) (v k.succ)) →
      Path.Homotopic.Quotient (v 0) (v (Fin.last N))
  | 0, v, _ => Path.Homotopic.Quotient.refl (v 0)
  | N + 1, v, F =>
      (concatQFin N (fun j : Fin (N + 1) => v j.castSucc)
        (fun k : Fin N => F k.castSucc)).trans (F (Fin.last N))

set_option backward.isDefEq.respectTransparency false in
lemma concatQFin_conj {X : Type*} [TopologicalSpace X]
    (N : ℕ) (p v : Fin (N + 1) → X)
    (A : ∀ k : Fin (N + 1), Path (p k) (v k))
    (B : ∀ k : Fin N, Path (v k.castSucc) (v k.succ)) :
    concatQFin N p (fun k : Fin N =>
        Path.Homotopic.Quotient.mk
          ((A k.castSucc).trans ((B k).trans (A k.succ).symm))) =
      (Path.Homotopic.Quotient.mk (A 0)).trans
        ((concatQFin N v (fun k : Fin N => Path.Homotopic.Quotient.mk (B k))).trans
          (Path.Homotopic.Quotient.symm
            (Path.Homotopic.Quotient.mk (A (Fin.last N))))) := by
  induction N with
  | zero =>
    simp only [concatQFin, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.refl_trans]
    exact (Path.Homotopic.Quotient.trans_symm
      (Path.Homotopic.Quotient.mk (A (0 : Fin 1)))).symm
  | succ N ih =>
    rw [concatQFin]
    have hprefix := ih
      (p := fun j : Fin (N + 1) => p j.castSucc)
      (v := fun j : Fin (N + 1) => v j.castSucc)
      (A := fun k : Fin (N + 1) => A k.castSucc)
      (B := fun k : Fin N => B k.castSucc)
    have hprefix' : concatQFin N (fun j : Fin (N + 1) => p j.castSucc)
        (fun k : Fin N => Path.Homotopic.Quotient.mk
          ((A k.castSucc.castSucc).trans
            ((B k.castSucc).trans (A k.castSucc.succ).symm))) =
        (Path.Homotopic.Quotient.mk (A 0)).trans
          ((concatQFin N (fun j : Fin (N + 1) => v j.castSucc)
            (fun k : Fin N => Path.Homotopic.Quotient.mk (B k.castSucc))).trans
            (Path.Homotopic.Quotient.symm
              (Path.Homotopic.Quotient.mk (A (Fin.last N).castSucc)))) := by
      simpa only [Fin.succ_castSucc, Fin.castSucc_zero] using hprefix
    rw [hprefix']
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    have hcancel : (Path.Homotopic.Quotient.symm
          (Path.Homotopic.Quotient.mk (A (Fin.last N).castSucc))).trans
        (Path.Homotopic.Quotient.mk (A (Fin.last N).castSucc)) =
          Path.Homotopic.Quotient.refl (v (Fin.last N).castSucc) := by
      simpa using (Path.Homotopic.Quotient.symm_trans
        (Path.Homotopic.Quotient.mk (A (Fin.last N).castSucc)))
    calc
      ((Path.Homotopic.Quotient.mk (A 0)).trans
          ((concatQFin N (fun j : Fin (N + 1) => v j.castSucc)
              (fun k : Fin N => Path.Homotopic.Quotient.mk (B k.castSucc))).trans
            (Path.Homotopic.Quotient.symm
              (Path.Homotopic.Quotient.mk (A (Fin.last N).castSucc))))).trans
        ((Path.Homotopic.Quotient.mk (A (Fin.last N).castSucc)).trans
          ((Path.Homotopic.Quotient.mk (B (Fin.last N))).trans
            (Path.Homotopic.Quotient.symm
              (Path.Homotopic.Quotient.mk (A (Fin.last N).succ))))) =
        (Path.Homotopic.Quotient.mk (A 0)).trans
          ((concatQFin N (fun j : Fin (N + 1) => v j.castSucc)
              (fun k : Fin N => Path.Homotopic.Quotient.mk (B k.castSucc))).trans
            (((Path.Homotopic.Quotient.symm
              (Path.Homotopic.Quotient.mk (A (Fin.last N).castSucc))).trans
              (Path.Homotopic.Quotient.mk (A (Fin.last N).castSucc))).trans
              ((Path.Homotopic.Quotient.mk (B (Fin.last N))).trans
                (Path.Homotopic.Quotient.symm
                  (Path.Homotopic.Quotient.mk (A (Fin.last N).succ)))))) := by
          simp only [Path.Homotopic.Quotient.trans_assoc]
      _ = (Path.Homotopic.Quotient.mk (A 0)).trans
          ((concatQFin N (fun j : Fin (N + 1) => v j.castSucc)
              (fun k : Fin N => Path.Homotopic.Quotient.mk (B k.castSucc))).trans
            ((Path.Homotopic.Quotient.refl (v (Fin.last N).castSucc)).trans
              ((Path.Homotopic.Quotient.mk (B (Fin.last N))).trans
                (Path.Homotopic.Quotient.symm
                  (Path.Homotopic.Quotient.mk (A (Fin.last N).succ)))))) := by
          rw [hcancel]
      _ = (Path.Homotopic.Quotient.mk (A 0)).trans
          (((concatQFin N (fun j : Fin (N + 1) => v j.castSucc)
              (fun k : Fin N => Path.Homotopic.Quotient.mk (B k.castSucc))).trans
            (Path.Homotopic.Quotient.mk (B (Fin.last N)))).trans
            (Path.Homotopic.Quotient.symm
              (Path.Homotopic.Quotient.mk (A (Fin.last N).succ)))) := by
          simp only [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_assoc]
      _ = (Path.Homotopic.Quotient.mk (A 0)).trans
          ((concatQFin (N + 1) v (fun k : Fin (N + 1) =>
              Path.Homotopic.Quotient.mk (B k))).trans
            (Path.Homotopic.Quotient.symm
              (Path.Homotopic.Quotient.mk (A (Fin.last (N + 1)))))) := by
          simp only [concatQFin, Path.Homotopic.Quotient.mk_trans, Fin.succ_last]


set_option backward.isDefEq.respectTransparency false in
lemma concatQFin_subpath {X : Type*} [TopologicalSpace X] {a b : X}
    (N : ℕ) (gamma : Path a b) (t : Fin (N + 1) → unitInterval) :
    concatQFin N (fun j => gamma (t j))
        (fun k => Path.Homotopic.Quotient.mk
          (gamma.subpath (t k.castSucc) (t k.succ))) =
      Path.Homotopic.Quotient.mk (gamma.subpath (t 0) (t (Fin.last N))) := by
  induction N with
  | zero =>
    simp only [concatQFin, Path.Homotopic.Quotient.mk_refl]
    change Path.Homotopic.Quotient.refl (gamma (t 0)) =
      Path.Homotopic.Quotient.mk (gamma.subpath (t 0) (t 0))
    rw [Path.subpath_self]
    rfl
  | succ N ih =>
    rw [concatQFin]
    have hprefix := ih (fun j : Fin (N + 1) => t j.castSucc)
    have hprefix' : concatQFin N (fun j : Fin (N + 1) => gamma (t j.castSucc))
        (fun k : Fin N => Path.Homotopic.Quotient.mk
          (gamma.subpath (t k.castSucc.castSucc) (t k.castSucc.succ))) =
        Path.Homotopic.Quotient.mk (gamma.subpath (t 0) (t (Fin.last N).castSucc)) := by
      simpa only [Fin.succ_castSucc, Fin.castSucc_zero] using hprefix
    rw [hprefix']
    rw [Path.Homotopic.mk_subpath_trans_mk_subpath]
    congr 1


/-- The cast of a constant path, viewed as a path from `x₀` to an equal point. -/
def reflCast {X : Type*} [TopologicalSpace X] {x₀ a : X} (h : a = x₀) : Path x₀ a :=
  (Path.refl x₀).cast rfl h

set_option backward.isDefEq.respectTransparency false in
lemma reflCast_conj {X : Type*} [TopologicalSpace X] {x₀ a b : X}
    (h0 : a = x₀) (h1 : b = x₀) (B : Path.Homotopic.Quotient a b) :
    (Path.Homotopic.Quotient.mk (reflCast h0)).trans
        (B.trans (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk (reflCast h1)))) =
      B.cast h0.symm h1.symm := by
  cases h0
  cases h1
  simp only [reflCast, Path.cast_rfl_rfl, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.cast_rfl_rfl]
  rw [Path.Homotopic.Quotient.refl_trans]
  exact Path.Homotopic.Quotient.trans_refl B

lemma quotient_cast_trans {X : Type*} [TopologicalSpace X] {a b c a' b' c' : X}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c)
    (hx : a' = a) (hy : b' = b) (hz : c' = c) :
    (p.trans q).cast hx hz = (p.cast hx hy).trans (q.cast hy hz) := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk q =>
      rw [← Path.Homotopic.Quotient.mk_trans (P₀ := p) (P₁ := q),
        ← Path.Homotopic.Quotient.mk_cast (P := p.trans q) (hx := hx) (hy := hz),
        ← Path.Homotopic.Quotient.mk_cast (P := p) (hx := hx) (hy := hy),
        ← Path.Homotopic.Quotient.mk_cast (P := q) (hx := hy) (hy := hz),
        ← Path.Homotopic.Quotient.mk_trans (P₀ := p.cast hx hy) (P₁ := q.cast hy hz)]
      exact congrArg Path.Homotopic.Quotient.mk (Path.cast_trans p q hx hy hz)

lemma mk_const_trans_left_path {X : Type*} [TopologicalSpace X] {x a b : X}
    (h : x = a) (q : Path a b) (A : Path x a) (hA : ∀ t, A t = x) :
    Path.Homotopic.Quotient.mk (A.trans q) =
      Path.Homotopic.Quotient.mk (q.cast h rfl) := by
  have hpath : A.trans q = (Path.refl x).trans (q.cast h rfl) := by
    apply Path.ext
    funext t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with ht
    · rw [hA]; rfl
    · rfl
  rw [hpath, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.refl_trans]

lemma mk_const_trans_left {X : Type*} [TopologicalSpace X] {x a b : X}
    (h : x = a) (q : Path.Homotopic.Quotient a b) (A : Path x a) (hA : ∀ t, A t = x) :
    (Path.Homotopic.Quotient.mk A).trans q = q.cast h rfl := by
  induction q using Path.Homotopic.Quotient.ind with
  | mk q =>
    rw [← Path.Homotopic.Quotient.mk_trans]
    exact mk_const_trans_left_path h q A hA

lemma mk_trans_const_right_path {X : Type*} [TopologicalSpace X] {a b y : X}
    (h : y = b) (q : Path a b) (B : Path b y) (hB : ∀ t, B t = y) :
    Path.Homotopic.Quotient.mk (q.trans B) =
      Path.Homotopic.Quotient.mk (q.cast rfl h) := by
  have hpath : q.trans B = (q.cast rfl h).trans (Path.refl y) := by
    apply Path.ext
    funext t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with ht
    · rfl
    · rw [hB]; rfl
  rw [hpath, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_refl]

lemma mk_trans_const_right {X : Type*} [TopologicalSpace X] {a b y : X}
    (h : y = b) (q : Path.Homotopic.Quotient a b) (B : Path b y) (hB : ∀ t, B t = y) :
    q.trans (Path.Homotopic.Quotient.mk B) = q.cast rfl h := by
  induction q using Path.Homotopic.Quotient.ind with
  | mk q =>
    rw [← Path.Homotopic.Quotient.mk_trans]
    exact mk_trans_const_right_path h q B hB

lemma concatQFin_congr {X : Type*} [TopologicalSpace X] (N : ℕ) (v : Fin (N + 1) → X)
    (F G : ∀ k : Fin N, Path.Homotopic.Quotient (v k.castSucc) (v k.succ))
    (h : ∀ k, F k = G k) :
    concatQFin N v F = concatQFin N v G := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [concatQFin, concatQFin]
    rw [ih (fun j : Fin (N + 1) => v j.castSucc)
      (fun k : Fin N => F k.castSucc) (fun k : Fin N => G k.castSucc)
      (fun k => h k.castSucc), h (Fin.last N)]

theorem countable_pathHomotopicQuotient [SecondCountableTopology X] (x : X) :
    Countable (Path.Homotopic.Quotient x₀ x) := by
  classical
  haveI : LocallyPathConnectedSpace ℂ := inferInstance
  haveI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  obtain ⟨ι, hιc, D, hDopen, hDchart, hDcover⟩ :=
    exists_countable_chartDisk_cover (X := X)
  haveI : Countable ι := hιc
  choose c r hr hclosed hDeq using hDchart
  obtain ⟨V, hVc, hVdense, hx₀V⟩ := exists_countable_dense_with_base (X := X) (x₀ := x₀)
  haveI : Countable V := hVc.to_subtype
  let vertex : (M : ℕ) → (Fin M → V) → Fin (M + 2) → X :=
    fun M u => Fin.cons x₀ (Fin.snoc (fun k : Fin M => (u k : X)) x)
  let ChainData := Σ M : ℕ, (Fin M → V) × (Fin (M + 1) → ι)
  haveI : Countable ChainData := inferInstance
  let Good : ChainData → Prop := fun data =>
    ∀ k : Fin (data.1 + 1),
      vertex data.1 data.2.1 k.castSucc ∈ D (data.2.2 k) ∧
      vertex data.1 data.2.1 k.succ ∈ D (data.2.2 k)
  have hD_path : ∀ {i : ι} {a b : X}, a ∈ D i → b ∈ D i →
      ∃ p : Path a b, Set.range p ⊆ D i := by
    intro i a b ha hb
    have ha' : a ∈ chartDisk (c i) (r i) := by rwa [← hDeq i]
    have hb' : b ∈ chartDisk (c i) (r i) := by rwa [← hDeq i]
    obtain ⟨p, hp⟩ := exists_path_in_chartDisk (c i) (r i) (hclosed i) ha' hb'
    refine ⟨p, ?_⟩
    rw [hDeq i]
    exact hp
  let chainClass : {data : ChainData // Good data} → Path.Homotopic.Quotient x₀ x := by
    rintro ⟨⟨M, u, d⟩, hv⟩
    let w := vertex M u
    have hseg : ∀ k : Fin (M + 1), ∃ p : Path (w k.castSucc) (w k.succ),
        Set.range p ⊆ D (d k) := fun k => hD_path (hv k).1 (hv k).2
    let q := concatQFin (M + 1) w (fun k =>
      Path.Homotopic.Quotient.mk (Classical.choose (hseg k)))
    exact q.cast (by simp [w, vertex]) (by simp [w, vertex])
  -- test surjectivity construction
  have hsurj : Function.Surjective chainClass := by
    intro q
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    obtain ⟨N, t, d0, hNpos, ht0, htN, htmono, hsegD⟩ :=
      exists_path_partition hDopen hDcover γ
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := by
      exact ⟨N - 1, by omega⟩
    let tv : Fin (M + 2) → unitInterval := fun k => t (k : ℕ)
    let p : Fin (M + 2) → X := fun k => γ (tv k)
    have hp0 : p 0 = x₀ := by simp [p, tv, ht0, γ.source]
    have hplast : p (Fin.last (M + 1)) = x := by simp [p, tv, htN, γ.target]
    have hmem_of_seg : ∀ (k : ℕ) (hk : k < M + 1) {s : unitInterval},
        s ∈ Set.Icc (t k) (t (k + 1)) → γ s ∈ D (d0 k) := by
      intro k hk s hs
      have h := hsegD k hk
      rw [Path.range_subpath_of_le γ (t k) (t (k + 1))
        (htmono (Nat.le_succ k))] at h
      exact h ⟨s, hs, rfl⟩
    let O : Fin M → Set X := fun j =>
      D (d0 (j : ℕ)) ∩ D (d0 ((j : ℕ) + 1))
    have hpO : ∀ j : Fin M, p (j.castSucc.succ) ∈ O j := by
      intro j
      constructor
      · apply hmem_of_seg (j : ℕ) (by omega) (s := t ((j : ℕ) + 1))
        exact ⟨htmono (Nat.le_succ (j : ℕ)), le_rfl⟩
      · apply hmem_of_seg ((j : ℕ) + 1) (by omega) (s := t ((j : ℕ) + 1))
        exact ⟨le_rfl, htmono (Nat.le_succ ((j : ℕ) + 1))⟩
    have hex : ∀ j : Fin M, ∃ v : V,
        (v : X) ∈ pathComponentIn (O j) (p (j.castSucc.succ)) := by
      intro j
      have hOopen : IsOpen (O j) := (hDopen _).inter (hDopen _)
      have hCne : (pathComponentIn (O j) (p (j.castSucc.succ))).Nonempty :=
        ⟨p (j.castSucc.succ), mem_pathComponentIn_self (hpO j)⟩
      obtain ⟨v, hvV, hvC⟩ := hVdense.exists_mem_open (hOopen.pathComponentIn _) hCne
      exact ⟨⟨v, hvV⟩, hvC⟩
    let u : Fin M → V := fun j => Classical.choose (hex j)
    have huC : ∀ j : Fin M, (u j : X) ∈ pathComponentIn (O j) (p (j.castSucc.succ)) :=
      fun j => Classical.choose_spec (hex j)
    let d : Fin (M + 1) → ι := fun k => d0 (k : ℕ)
    let w : Fin (M + 2) → X := vertex M u
    have hw0 : w 0 = x₀ := by simp [w, vertex]
    have hwlast : w (Fin.last (M + 1)) = x := by simp [w, vertex]
    have hgood : Good ⟨M, u, d⟩ := by
      intro k
      constructor
      · -- left endpoint
        refine Fin.cases ?_ ?_ k
        · have h := hmem_of_seg 0 (by omega) (s := t 0)
            ⟨le_rfl, htmono (Nat.le_succ 0)⟩
          simpa [w, vertex, d, ht0, γ.source] using h
        · intro j
          have hu : (u j : X) ∈ D (d0 ((j : ℕ) + 1)) := (huC j).target_mem.2
          simpa [w, vertex, d] using hu
      · -- right endpoint
        refine Fin.lastCases ?_ ?_ k
        · have h := hmem_of_seg M (by omega) (s := t (M + 1))
            ⟨htmono (Nat.le_succ M), le_rfl⟩
          simpa [w, vertex, d, htN, γ.target] using h
        · intro j
          have hu : (u j : X) ∈ D (d0 (j : ℕ)) := (huC j).target_mem.1
          simpa [w, vertex, d] using hu
    let B : ∀ k : Fin (M + 1), Path (w k.castSucc) (w k.succ) :=
      fun k => Classical.choose (hD_path (hgood k).1 (hgood k).2)
    have hB_range : ∀ k : Fin (M + 1), Set.range (B k) ⊆ D (d k) :=
      fun k => Classical.choose_spec (hD_path (hgood k).1 (hgood k).2)
    let A0 : Path (p 0) (w 0) := (Path.refl x₀).cast hp0 hw0
    let Alast : Path (p (Fin.last (M + 1))) (w (Fin.last (M + 1))) :=
      (Path.refl x).cast hplast hwlast
    let Ainner : ∀ j : Fin M, Path (p (j.castSucc.succ)) (w (j.castSucc.succ)) :=
      fun j => ((huC j).somePath).cast rfl (by simp [w, vertex])
    let A : ∀ k : Fin (M + 2), Path (p k) (w k) :=
      Fin.cases A0 (fun j => Fin.lastCases Alast (fun i => Ainner i) j)
    have hA_inner_range : ∀ j : Fin M,
        Set.range (A (j.castSucc.succ)) ⊆ O j := by
      intro j
      have hAeq : A (j.castSucc.succ) = Ainner j := by simp [A]
      rw [hAeq]
      rintro y ⟨s, rfl⟩
      exact (huC j).somePath_mem s
    have hA0_range : Set.range (A 0) ⊆ D (d 0) := by
      have hAeq : A 0 = A0 := by simp [A]
      rw [hAeq]
      have hx0 : x₀ ∈ D (d 0) := by
        simpa [d, ht0, γ.source] using
          (hmem_of_seg 0 (by omega) (s := t 0) ⟨le_rfl, htmono (Nat.le_succ 0)⟩)
      rintro y ⟨s, rfl⟩
      exact hx0
    have hAlast_range : Set.range (A (Fin.last (M + 1))) ⊆ D (d (Fin.last M)) := by
      have hAeq : A (Fin.last (M + 1)) = Alast := by
        change A ((Fin.last M).succ) = Alast
        simp only [A, Fin.cases_succ, Fin.lastCases_last]
      rw [hAeq]
      have hxM : x ∈ D (d (Fin.last M)) := by
        simpa [d, htN, γ.target] using
          (hmem_of_seg M (by omega) (s := t (M + 1)) ⟨htmono (Nat.le_succ M), le_rfl⟩)
      rintro y ⟨s, rfl⟩
      exact hxM
    have hA_left_range : ∀ k : Fin (M + 1),
        Set.range (A k.castSucc) ⊆ D (d k) := by
      intro k
      refine Fin.cases ?_ ?_ k
      · simpa [d] using hA0_range
      · intro j
        have h := hA_inner_range j
        simpa [d] using h.trans Set.inter_subset_right
    have hA_right_range : ∀ k : Fin (M + 1),
        Set.range (A k.succ) ⊆ D (d k) := by
      intro k
      refine Fin.lastCases ?_ ?_ k
      · simpa [d] using hAlast_range
      · intro j
        have h := hA_inner_range j
        simpa [d] using h.trans Set.inter_subset_left
    let F : ∀ k : Fin (M + 1),
        Path.Homotopic.Quotient (p k.castSucc) (p k.succ) :=
      fun k => Path.Homotopic.Quotient.mk
        ((A k.castSucc).trans ((B k).trans (A k.succ).symm))
    have hF_eq : ∀ k : Fin (M + 1),
        Path.Homotopic.Quotient.mk (γ.subpath (tv k.castSucc) (tv k.succ)) = F k := by
      intro k
      refine mk_eq_of_chartDisk (c (d k)) (r (d k)) (hclosed (d k)) _ _ ?_ ?_
      · rw [← hDeq (d k)]
        simpa [tv, d] using hsegD (k : ℕ) (by omega)
      · rw [← hDeq (d k)]
        have h1 := hA_left_range k
        have h2 := hB_range k
        have h3 := hA_right_range k
        rw [Path.trans_range, Path.trans_range, Path.symm_range]
        exact Set.union_subset h1 (Set.union_subset h2 h3)
    let qP : Path.Homotopic.Quotient (p 0) (p (Fin.last (M + 1))) :=
      concatQFin (M + 1) p (fun k =>
        Path.Homotopic.Quotient.mk (γ.subpath (tv k.castSucc) (tv k.succ)))
    let qB : Path.Homotopic.Quotient (w 0) (w (Fin.last (M + 1))) :=
      concatQFin (M + 1) w (fun k => Path.Homotopic.Quotient.mk (B k))
    have hsub := concatQFin_subpath (M + 1) γ tv
    have hqP : qP = (Path.Homotopic.Quotient.mk γ).cast hp0 hplast := by
      rw [show qP = Path.Homotopic.Quotient.mk (γ.subpath (tv 0) (tv (Fin.last (M + 1)))) from hsub]
      rw [← Path.Homotopic.Quotient.mk_cast]
      congr 1
      apply Path.ext
      funext t
      simp [Path.subpath, tv, ht0, htN, Set.Icc.convexComb_zero_one, Path.cast_coe]
    have hFcongr := concatQFin_congr (M + 1) p
      (fun k => Path.Homotopic.Quotient.mk (γ.subpath (tv k.castSucc) (tv k.succ))) F hF_eq
    have hconj := concatQFin_conj (M + 1) p w A B
    have hqP_conj : qP = (Path.Homotopic.Quotient.mk (A 0)).trans
        (qB.trans (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk (A (Fin.last (M + 1)))))) := by
      rw [show qP = concatQFin (M + 1) p F from by
        rw [← hFcongr]]
      simpa [F, qB] using hconj
    have hA0eq : A 0 = A0 := by simp [A]
    have hAlasteq : A (Fin.last (M + 1)) = Alast := by
      change A ((Fin.last M).succ) = Alast
      simp only [A, Fin.cases_succ, Fin.lastCases_last]
    let R : Path.Homotopic.Quotient (p 0) (p (Fin.last (M + 1))) :=
      (Path.Homotopic.Quotient.mk A0).trans
        (qB.trans (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk Alast)))
    have hqP_conj' : qP = R := by
      simpa [R, hA0eq, hAlasteq] using hqP_conj
    have hrel : (Path.Homotopic.Quotient.mk γ).cast hp0 hplast = R := by
      rw [← hqP]
      exact hqP_conj'
    let A' : Path x₀ (w 0) := A0.cast hp0.symm rfl
    let B' : Path (w (Fin.last (M + 1))) x :=
      (Alast.symm).cast rfl hplast.symm
    have hA'_val : ∀ t, A' t = x₀ := by
      intro t
      change (A0.cast hp0.symm rfl) t = x₀
      rfl
    have hB'_val : ∀ t, B' t = x := by
      intro t
      change ((Alast.symm).cast rfl hplast.symm) t = x
      rfl
    have hRcast : R.cast hp0.symm hplast.symm =
        (Path.Homotopic.Quotient.mk A').trans
          (qB.trans (Path.Homotopic.Quotient.mk B')) := by
      dsimp only [R]
      rw [quotient_cast_trans (Path.Homotopic.Quotient.mk A0)
        (qB.trans (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk Alast)))
        hp0.symm rfl hplast.symm]
      have hAcast : (Path.Homotopic.Quotient.mk A0).cast hp0.symm rfl =
          Path.Homotopic.Quotient.mk A' := by
        change (Path.Homotopic.Quotient.mk A0).cast hp0.symm rfl =
          Path.Homotopic.Quotient.mk (A0.cast hp0.symm rfl)
        exact (Path.Homotopic.Quotient.mk_cast A0 hp0.symm rfl).symm
      have hSecond : (qB.trans
            (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk Alast))).cast
              rfl hplast.symm =
          qB.trans (Path.Homotopic.Quotient.mk B') := by
        rw [quotient_cast_trans qB
          (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk Alast))
          rfl rfl hplast.symm]
        rw [Path.Homotopic.Quotient.cast_rfl_rfl]
        rfl
      rw [hAcast, hSecond]
    have hcancel : (Path.Homotopic.Quotient.mk A').trans
        (qB.trans (Path.Homotopic.Quotient.mk B')) =
        qB.cast hw0.symm hwlast.symm := by
      rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk A') qB
          (Path.Homotopic.Quotient.mk B'),
        mk_const_trans_left hw0.symm qB A' hA'_val,
        mk_trans_const_right hwlast.symm (qB.cast hw0.symm rfl) B' hB'_val,
        Path.Homotopic.Quotient.cast_cast]
    have hleftcast : ((Path.Homotopic.Quotient.mk γ).cast hp0 hplast).cast
        hp0.symm hplast.symm = Path.Homotopic.Quotient.mk γ := by
      rw [Path.Homotopic.Quotient.cast_cast]
      rw [show hp0.symm.trans hp0 = rfl from Subsingleton.elim _ _,
        show hplast.symm.trans hplast = rfl from Subsingleton.elim _ _,
        Path.Homotopic.Quotient.cast_rfl_rfl]
    have hmkγ : Path.Homotopic.Quotient.mk γ = qB.cast hw0.symm hwlast.symm := by
      calc
        Path.Homotopic.Quotient.mk γ =
            ((Path.Homotopic.Quotient.mk γ).cast hp0 hplast).cast
              hp0.symm hplast.symm := hleftcast.symm
        _ = R.cast hp0.symm hplast.symm :=
          congrArg (fun z => z.cast hp0.symm hplast.symm) hrel
        _ = (Path.Homotopic.Quotient.mk A').trans
              (qB.trans (Path.Homotopic.Quotient.mk B')) := hRcast
        _ = qB.cast hw0.symm hwlast.symm := hcancel
    have hchain : chainClass ⟨⟨M, u, d⟩, hgood⟩ =
        qB.cast hw0.symm hwlast.symm := by
      dsimp only [chainClass, qB, B]
    refine ⟨⟨⟨M, u, d⟩, hgood⟩, ?_⟩
    rw [hchain, ← hmkγ]
  exact hsurj.countable

/-- The universal cover of a second-countable manifold is second countable. -/
theorem carrierSecondCountable [SecondCountableTopology X] :
    SecondCountableTopology (Carrier X x₀) := by
  classical
  haveI : ∀ x : X, Countable (Path.Homotopic.Quotient x₀ x) :=
    fun x => countable_pathHomotopicQuotient (x₀ := x₀) x
  let Uc : X → Set X := fun x => chartDisk x (baseDiskRadius x)
  have hUc_open : ∀ x, IsOpen (Uc x) := fun x => isOpen_chartDisk x (baseDiskRadius x)
  have hUc_mem : ∀ x, x ∈ Uc x := fun x =>
    center_mem_chartDisk (baseDiskRadius_pos x)
  haveI : LindelofSpace X := inferInstance
  obtain ⟨t, htc, hcov⟩ := isLindelof_univ.elim_countable_subcover Uc hUc_open
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hUc_mem x⟩)
  haveI : Countable t := htc.to_subtype
  let ι := Σ i : t, Path.Homotopic.Quotient x₀ i.1
  haveI : Countable ι := inferInstance
  let W : ι → Set (Carrier X x₀) := fun idx =>
    basicOpen (chartDisk idx.1.1 (baseDiskRadius idx.1.1)) idx.1.1
      (center_mem_chartDisk (baseDiskRadius_pos idx.1.1)) idx.2
  have hWopen : ∀ idx : ι, IsOpen (W idx) := fun idx =>
    isOpen_generateFrom_pathBasis
      (⟨idx.1.1, baseDiskRadius idx.1.1, baseDiskRadius_pos idx.1.1,
        baseDiskRadius_closedBall idx.1.1, idx.2, rfl⟩ : W idx ∈ pathBasis X x₀)
  haveI hWsecond : ∀ idx : ι, SecondCountableTopology (W idx) := fun idx => by
    let e := basicOpenHomeomorph (x₀ := x₀) idx.1.1 (baseDiskRadius idx.1.1)
      (baseDiskRadius_pos idx.1.1) (baseDiskRadius_closedBall idx.1.1) idx.2
    exact e.secondCountableTopology
  have hcover : ⋃ idx : ι, W idx = Set.univ := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hi, hpD⟩ :=
      Set.mem_iUnion₂.mp (hcov (Set.mem_univ p.1))
    obtain ⟨α, hα⟩ := exists_path_in_chartDisk i (baseDiskRadius i)
      (baseDiskRadius_closedBall i) (center_mem_chartDisk (baseDiskRadius_pos i)) hpD
    let P := Path.Homotopic.Quotient.mk α
    let γ : Path.Homotopic.Quotient x₀ i :=
      p.2.trans (Path.Homotopic.Quotient.symm P)
    refine ⟨⟨⟨i, hi⟩, γ⟩, hpD, α, hα, ?_⟩
    calc
      p.2 = p.2.trans (Path.Homotopic.Quotient.refl p.1) :=
        (Path.Homotopic.Quotient.trans_refl p.2).symm
      _ = p.2.trans ((Path.Homotopic.Quotient.symm P).trans P) := by
        rw [Path.Homotopic.Quotient.symm_trans]
      _ = (p.2.trans (Path.Homotopic.Quotient.symm P)).trans P :=
        (Path.Homotopic.Quotient.trans_assoc p.2 (Path.Homotopic.Quotient.symm P) P).symm
  exact secondCountableTopology_of_countable_cover hWopen hcover


end SimpleConnectivity

section Bridge

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (x₀ : X)

/-- The universal cover of a connected complex manifold, packaged in the vocabulary of
`RiemannSurface.Covering`. -/
noncomputable def pathUniversalCover : RiemannSurface.Covering.UniversalCover X where
  space := Carrier X x₀
  topologicalSpace := carrierTopologicalSpace X x₀
  π := proj
  isCoveringMap := isCoveringMap_proj (x₀ := x₀)
  simplyConnected := carrierSimplyConnected (x₀ := x₀)

/-- Existence of a universal cover of a connected Riemann surface, based at a prescribed
point. -/
theorem exists_universalCoverAt (x₀ : X) : Nonempty (RiemannSurface.Covering.UniversalCover X) :=
  ⟨pathUniversalCover x₀⟩

/-- Existence of a universal cover of a connected Riemann surface. -/
theorem exists_universalCover : Nonempty (RiemannSurface.Covering.UniversalCover X) :=
  exists_universalCoverAt (Classical.arbitrary X)

end Bridge


end
 
end RiemannSurface.UniversalCoverConstruction

/-
# Normal families and diagonal Montel extraction on complex manifolds

This module packages the normal-family/Montel subsequence theorem on a second-countable
complex manifold.  The proof uses the countable canonical chart-disk cover
`exists_countable_chartDisk_cover` and the planar scalar Montel compactness
`CechMontel.isCompact_closure_restrict_bddHolo_of_compact`, assembling the coordinate
extractions by compactness of a countable product of compact metric spaces rather than by
an explicit nested diagonalization.

Main results:

* `LocallyUniformlyBounded` — local uniform boundedness of a family of functions on a
  complex manifold.
* `analyticOn_chartReading_of_mdifferentiable` — chart readings of a holomorphic function
  are planar analytic on the chart target.
* `exists_normal_subsequence` — from a locally uniformly bounded sequence of holomorphic
  functions on a second-countable complex manifold, extract a subsequence converging
  locally uniformly to a holomorphic limit, together with locally uniform convergence of
  all canonical-chart derivatives.
-/
module

public import Reserve.RiemannSurface.UniversalCover
public import FLTForHuman.RiemannSurface.BddHolo
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.PiNat
public import Reserve.RiemannSurface.NoncompactExhaustion

@[expose] public section

set_option autoImplicit false

open scoped Manifold ContDiff Topology
open Filter Metric Complex Set
open TopologicalSpace

noncomputable section

namespace RiemannSurface

universe u

/-! ## Local uniform boundedness -/

/-- A family of functions on a topological space is locally uniformly bounded if every
point has an open neighbourhood on which the family is uniformly bounded. -/
def LocallyUniformlyBounded {X : Type*} [TopologicalSpace X] {ι : Type*}
    (f : ι → X → ℂ) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ C : ℝ, ∀ n y, y ∈ U → ‖f n y‖ ≤ C

/-- A locally uniformly bounded family is uniformly bounded on every compact set. -/
lemma exists_bound_of_isCompact_of_locallyUniformlyBounded
    {X : Type*} [TopologicalSpace X] {ι : Type*} {f : ι → X → ℂ}
    (hb : LocallyUniformlyBounded f) {K : Set X} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n y, y ∈ K → ‖f n y‖ ≤ C := by
  classical
  choose U hU using hb
  by_cases hne : K.Nonempty
  · obtain ⟨t, ht⟩ := hK.elim_finite_subcover U (fun x => (hU x).1)
      (fun x _ => Set.mem_iUnion.mpr ⟨x, (hU x).2.1⟩)
    let C : X → ℝ := fun x => Classical.choose (hU x).2.2
    have hC : ∀ x n y, y ∈ U x → ‖f n y‖ ≤ C x :=
      fun x => Classical.choose_spec (hU x).2.2
    let Ctot : ℝ := ∑ x ∈ t, max 0 (C x)
    have hCtot_nn : 0 ≤ Ctot := Finset.sum_nonneg (fun x _ => le_max_left _ _)
    refine ⟨Ctot, hCtot_nn, fun n y hy => ?_⟩
    obtain ⟨x, hxt, hyU⟩ := Set.mem_iUnion₂.mp (ht hy)
    have hle : C x ≤ Ctot := by
      refine le_trans (le_max_right 0 (C x)) ?_
      exact Finset.single_le_sum (fun z _ => le_max_left 0 (C z)) hxt
    exact le_trans (hC x n y hyU) hle
  · refine ⟨0, le_rfl, fun n y hy => ?_⟩
    exfalso
    exact hne ⟨y, hy⟩

/-! ## Chart readings and analyticity -/

/-- The canonical-chart reading of a function on `X`. -/
def chartReading {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (p : X) (f : X → ℂ) : ℂ → ℂ :=
  fun z => f ((extChartAt 𝓘(ℂ) p).symm z)

/-- Chart readings of a holomorphic function are planar analytic on the chart target. -/
lemma analyticOn_chartReading_of_mdifferentiable
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {f : X → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (p : X) :
    AnalyticOn ℂ (chartReading p f) (extChartAt 𝓘(ℂ) p).target := by
  classical
  let e := extChartAt 𝓘(ℂ) p
  have hdiff : DifferentiableOn ℂ (chartReading p f) e.target := by
    intro z hz
    have hsymmC : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) (ω : ℕ∞ω) e.symm e.target :=
      contMDiffOn_extChartAt_symm (I := 𝓘(ℂ)) p
    have hsymmAt : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) (ω : ℕ∞ω) e.symm z :=
      hsymmC.contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℂ)) p).mem_nhds hz)
    have hsymm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm z :=
      hsymmAt.mdifferentiableAt (by simp)
    have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartReading p f) z := by
      change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w => f (e.symm w)) z
      exact MDifferentiableAt.comp (f := e.symm) (g := f) z (hf (e.symm z)) hsymm
    exact (mdifferentiableAt_iff_differentiableAt.mp hcomp).differentiableWithinAt
  exact hdiff.analyticOn (isOpen_extChartAt_target (I := 𝓘(ℂ)) p)

/-- A uniform bound for a chart reading over an open coordinate ball contained in the
chart target, obtained from local uniform boundedness on the image compact set. -/
lemma exists_chartReading_bound
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type*}
    {f : ι → X → ℂ} (hb : LocallyUniformlyBounded f)
    (p : X) {r R : ℝ} (hRr : R < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p p) r ⊆
      (extChartAt 𝓘(ℂ) p).target) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n z, z ∈ Metric.ball (extChartAt 𝓘(ℂ) p p) R →
      ‖f n ((extChartAt 𝓘(ℂ) p).symm z)‖ ≤ M := by
  classical
  let e := extChartAt 𝓘(ℂ) p
  let KX : Set X := e.symm '' Metric.closedBall (e p) R
  have hclosedR : Metric.closedBall (e p) R ⊆ e.target :=
    (Metric.closedBall_subset_closedBall (le_of_lt hRr)).trans hclosed
  have hKX : IsCompact KX :=
    (isCompact_closedBall (e p) R).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := 𝓘(ℂ)) p).mono hclosedR)
  obtain ⟨M, hMnn, hM⟩ := exists_bound_of_isCompact_of_locallyUniformlyBounded hb hKX
  refine ⟨M, hMnn, fun n z hz => ?_⟩
  exact hM n (e.symm z) ⟨z, Metric.ball_subset_closedBall hz, rfl⟩

/-- Chart criterion for `MDifferentiableAt` on a complex manifold (universe-polymorphic local
copy of `AnalyticOD.mdifferentiableAt_of_analyticAt_chart`). -/
lemma mdifferentiableAt_of_analyticAt_chart
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {f : X → ℂ} {x : X}
    (han : AnalyticAt ℂ (fun z => f ((extChartAt 𝓘(ℂ) x).symm z))
      (extChartAt 𝓘(ℂ) x x)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := by
  rw [mdifferentiableAt_iff]
  constructor
  · have hc : ContinuousAt
        ((fun z => f ((extChartAt 𝓘(ℂ) x).symm z)) ∘ extChartAt 𝓘(ℂ) x) x :=
      han.continuousAt.comp (continuousAt_extChartAt x)
    refine hc.congr ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℂ)) x] with y hy
    simp only [Function.comp_apply]
    rw [(extChartAt 𝓘(ℂ) x).left_inv hy]
  · have hw : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) x f =
        fun z => f ((extChartAt 𝓘(ℂ) x).symm z) := by
      ext z
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        Function.comp_apply, id_eq]
    rw [hw]
    exact han.differentiableAt.differentiableWithinAt

/-! ## Radii for nested chart balls -/

/-- The closed-ball radius used for the compact coordinate tests. -/
def diskTestInner (r : ℝ) (m : ℕ) : ℝ :=
  r * (1 - 1 / ((m : ℝ) + 2))

/-- The open-ball radius containing the compact coordinate test. -/
def diskTestOuter (r : ℝ) (m : ℕ) : ℝ :=
  r * (1 - 1 / (2 * ((m : ℝ) + 2)))

lemma diskTestInner_pos {r : ℝ} (hr : 0 < r) (m : ℕ) : 0 < diskTestInner r m := by
  unfold diskTestInner
  have hden : 0 < (m : ℝ) + 2 := by positivity
  have hfrac : 1 / ((m : ℝ) + 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by
      have hnat : (2 : ℕ) ≤ m + 2 := by omega
      exact_mod_cast hnat
    linarith
  have hpos : 0 < 1 - 1 / ((m : ℝ) + 2) := by linarith
  positivity

lemma diskTestOuter_pos {r : ℝ} (hr : 0 < r) (m : ℕ) : 0 < diskTestOuter r m := by
  unfold diskTestOuter
  have hden : 0 < 2 * ((m : ℝ) + 2) := by positivity
  have hfrac : 1 / (2 * ((m : ℝ) + 2)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
    have hm2 : (4 : ℝ) ≤ 2 * ((m : ℝ) + 2) := by
      have hnat : (2 : ℕ) ≤ m + 2 := by omega
      have : (2 : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast hnat
      linarith
    linarith
  have hpos : 0 < 1 - 1 / (2 * ((m : ℝ) + 2)) := by linarith
  positivity

lemma diskTestInner_lt_outer {r : ℝ} (hr : 0 < r) (m : ℕ) :
    diskTestInner r m < diskTestOuter r m := by
  unfold diskTestInner diskTestOuter
  have hden : 0 < (m : ℝ) + 2 := by positivity
  have hfrac : 1 / (2 * ((m : ℝ) + 2)) < 1 / ((m : ℝ) + 2) := by
    rw [div_lt_div_iff₀ (by positivity) hden]
    nlinarith
  have hlt : 1 - 1 / ((m : ℝ) + 2) < 1 - 1 / (2 * ((m : ℝ) + 2)) := by linarith
  exact mul_lt_mul_of_pos_left hlt hr

lemma diskTestOuter_lt {r : ℝ} (hr : 0 < r) (m : ℕ) :
    diskTestOuter r m < r := by
  unfold diskTestOuter
  have hden : 0 < 2 * ((m : ℝ) + 2) := by positivity
  have hfrac : 0 < 1 / (2 * ((m : ℝ) + 2)) := by positivity
  have hlt : 1 - 1 / (2 * ((m : ℝ) + 2)) < 1 := by linarith
  have := mul_lt_mul_of_pos_left hlt hr
  simpa using this

lemma diskTestInner_lt_outer' {r : ℝ} (hr : 0 < r) (m : ℕ) :
    diskTestInner r m < diskTestOuter r m := diskTestInner_lt_outer hr m

lemma exists_diskTestInner_gt {r : ℝ} (hr : 0 < r) {a : ℝ} (har : a < r) :
    ∃ m : ℕ, a < diskTestInner r m := by
  have hδ : 0 < 1 - a / r := by
    rw [sub_pos, div_lt_one hr]
    exact har
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - a / r))
  refine ⟨m, ?_⟩
  unfold diskTestInner
  have hdenpos : 0 < (m : ℝ) + 2 := by positivity
  have hmpos : (1 / (1 - a / r) : ℝ) < (m : ℝ) + 2 := by linarith
  have hfrac : 1 / ((m : ℝ) + 2) < 1 - a / r := by
    rw [div_lt_iff₀ hdenpos]
    have h1 : 1 < ((m : ℝ) + 2) * (1 - a / r) := by
      have := (div_lt_iff₀ hδ).mp hmpos
      simpa [one_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
    linarith
  have hlt : 1 - 1 / ((m : ℝ) + 2) > a / r := by linarith
  have hmul := mul_lt_mul_of_pos_left hlt hr
  have hra : r * (a / r) = a := by field_simp
  rwa [hra] at hmul

lemma exists_diskTestInner_ge {r : ℝ} (hr : 0 < r) {a : ℝ} (har : a < r) :
    ∃ m : ℕ, a ≤ diskTestInner r m := by
  obtain ⟨m, hm⟩ := exists_diskTestInner_gt hr har
  exact ⟨m, le_of_lt hm⟩

/-! ## Planar Montel extraction over a countable product -/

/-- A sequence in a countable product of compact first-countable spaces has a convergent
subsequence. -/
lemma exists_subsequence_tendsto_of_countable_product
    {J : Type*} [Countable J] {α : J → Type*}
    [∀ j, TopologicalSpace (α j)] [∀ j, FirstCountableTopology (α j)]
    [∀ j, CompactSpace (α j)]
    (x : ℕ → ∀ j, α j) :
    ∃ (a : ∀ j, α j) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ j, Tendsto (fun k => x (φ k) j) atTop (𝓝 (a j)) := by
  obtain ⟨a, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq x
  refine ⟨a, φ, hφ, fun j => ?_⟩
  exact ((continuous_apply j).tendsto a).comp hlim


/-! ## Normal-family extraction -/

/-- **Montel normal-family theorem on a complex manifold.**  A locally uniformly bounded
sequence of holomorphic functions on a second-countable complex manifold has a subsequence
converging locally uniformly to a holomorphic limit.  Moreover, in every canonical chart
the derivatives converge locally uniformly to the derivative of the limit. -/
theorem exists_normal_subsequence
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [SecondCountableTopology X]
    {f : ℕ → X → ℂ}
    (hf_holo : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f n))
    (hf_bdd : LocallyUniformlyBounded f) :
    ∃ (φ : ℕ → ℕ) (g : X → ℂ),
      StrictMono φ ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧
      TendstoLocallyUniformly (fun k => f (φ k)) g atTop ∧
      (∀ p : X, TendstoLocallyUniformlyOn
        (fun k z => deriv (fun w => f (φ k) ((extChartAt 𝓘(ℂ) p).symm w)) z)
        (deriv (fun w => g ((extChartAt 𝓘(ℂ) p).symm w))) atTop
        (extChartAt 𝓘(ℂ) p).target) := by
  classical
  -- countable canonical chart-disk cover (same construction as
  -- `UniversalCoverConstruction.exists_countable_chartDisk_cover`, without a connectedness
  -- hypothesis on `X`)
  have hrad : ∀ x : X, ∃ ρ > 0,
      Metric.closedBall (extChartAt 𝓘(ℂ) x x) ρ ⊆ (extChartAt 𝓘(ℂ) x).target ∧
      UniversalCoverConstruction.chartDisk x ρ ⊆ Set.univ :=
    fun x => UniversalCoverConstruction.exists_radius_disk_subset x Set.univ
      isOpen_univ (Set.mem_univ x)
  choose ρ hρpos hρclosed _ using hrad
  let Uc : X → Set X := fun x => UniversalCoverConstruction.chartDisk x (ρ x)
  have hUc_open : ∀ x, IsOpen (Uc x) := fun x =>
    UniversalCoverConstruction.isOpen_chartDisk x (ρ x)
  have hUc_mem : ∀ x, x ∈ Uc x := fun x =>
    UniversalCoverConstruction.center_mem_chartDisk (hρpos x)
  have : LindelofSpace X := inferInstance
  obtain ⟨t, htc, hcov⟩ := isLindelof_univ.elim_countable_subcover Uc hUc_open
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hUc_mem x⟩)
  have : Countable t := htc.to_subtype
  let ι := t
  have : Countable ι := inferInstance
  let D : ι → Set X := fun i => Uc i.1
  have hDopen : ∀ i, IsOpen (D i) := fun i => hUc_open i.1
  have hDstruct : ∀ i, ∃ c r, 0 < r ∧
      Metric.closedBall (extChartAt 𝓘(ℂ) c c) r ⊆ (extChartAt 𝓘(ℂ) c).target ∧
      D i = UniversalCoverConstruction.chartDisk c r := by
    intro i
    exact ⟨i.1, ρ i.1, hρpos i.1, hρclosed i.1, rfl⟩
  have hDcover : ∀ x, ∃ i, x ∈ D i := by
    intro x
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
    exact ⟨⟨i, hi⟩, hx⟩
  choose c r hr hclosed hDeq using hDstruct
  let J := ι × ℕ
  let radK : J → ℝ := fun j => diskTestInner (r j.1) j.2
  let radU : J → ℝ := fun j => diskTestOuter (r j.1) j.2
  let Kplan : J → Set ℂ := fun j =>
    Metric.closedBall (extChartAt 𝓘(ℂ) (c j.1) (c j.1)) (radK j)
  let Uplan : J → Set ℂ := fun j =>
    Metric.ball (extChartAt 𝓘(ℂ) (c j.1) (c j.1)) (radU j)
  have hradKpos : ∀ j, 0 < radK j := fun j => diskTestInner_pos (hr j.1) j.2
  have hradUpos : ∀ j, 0 < radU j := fun j => diskTestOuter_pos (hr j.1) j.2
  have hradKU : ∀ j, radK j < radU j := fun j => diskTestInner_lt_outer (hr j.1) j.2
  have hradUr : ∀ j, radU j < r j.1 := fun j => diskTestOuter_lt (hr j.1) j.2
  have hKsubU : ∀ j, Kplan j ⊆ Uplan j := fun j =>
    Metric.closedBall_subset_ball (hradKU j)
  have hUsubtarget : ∀ j, Uplan j ⊆ (extChartAt 𝓘(ℂ) (c j.1)).target := by
    intro j z hz
    refine hclosed j.1 ?_
    refine Metric.closedBall_subset_closedBall (le_of_lt (hradUr j)) ?_
    exact Metric.ball_subset_closedBall hz
  have hKsubtarget : ∀ j, Kplan j ⊆ (extChartAt 𝓘(ℂ) (c j.1)).target := by
    intro j z hz
    exact hUsubtarget j (hKsubU j hz)
  have hKcompact : ∀ j, IsCompact (Kplan j) := fun j =>
    isCompact_closedBall _ _
  have : ∀ j, CompactSpace (Kplan j) := fun j =>
    isCompact_iff_compactSpace.mp (hKcompact j)
  -- analyticity of the chart readings on the open coordinate balls
  have hAn : ∀ j n, AnalyticOn ℂ
      (fun z => f n ((extChartAt 𝓘(ℂ) (c j.1)).symm z)) (Uplan j) := by
    intro j n
    exact (analyticOn_chartReading_of_mdifferentiable (hf_holo n) (c j.1)).mono
      (hUsubtarget j)
  -- uniform bounds on the open coordinate balls
  have hBdd : ∀ j, ∃ M : ℝ, 0 ≤ M ∧ ∀ n z, z ∈ Uplan j →
      ‖f n ((extChartAt 𝓘(ℂ) (c j.1)).symm z)‖ ≤ M := by
    intro j
    exact exists_chartReading_bound (X := X) (f := f) hf_bdd (c j.1)
      (hradUr j) (hclosed j.1)
  choose M hMnn hMbd using hBdd
  -- compact sets of restrictions in bounded continuous function spaces
  let C : ∀ j, Set (BoundedContinuousFunction ↥(Kplan j) ℂ) := fun j =>
    closure (Set.range (fun n : ℕ =>
      BoundedContinuousFunction.mkOfCompact
        ⟨(Kplan j).domRestrict
            (fun z => f n ((extChartAt 𝓘(ℂ) (c j.1)).symm z)),
         ((hAn j n).continuousOn.mono (hKsubU j)).domRestrict⟩))
  have hCcompact : ∀ j, IsCompact (C j) := by
    intro j
    have h := CechMontel.isCompact_closure_restrict_bddHolo_of_compact
      (U := Uplan j) (K := Kplan j) (hU := Metric.isOpen_ball)
      (hKcpt := hKcompact j) (hKU := hKsubU j)
      (M := M j) (hMnn := hMnn j) (S := ℕ)
      (g := fun n z => f n ((extChartAt 𝓘(ℂ) (c j.1)).symm z))
      (hg_an := hAn j) (hg_bd := hMbd j)
      (hg_cont := fun n => (hAn j n).continuousOn)
    simpa [C] using h
  have : ∀ j, CompactSpace ↥(C j) := fun j =>
    isCompact_iff_compactSpace.mp (hCcompact j)
  -- the sequence of coordinate restrictions
  let x : ℕ → ∀ j, ↥(C j) := fun n j =>
    ⟨BoundedContinuousFunction.mkOfCompact
        ⟨(Kplan j).domRestrict
            (fun z => f n ((extChartAt 𝓘(ℂ) (c j.1)).symm z)),
         ((hAn j n).continuousOn.mono (hKsubU j)).domRestrict⟩,
      subset_closure ⟨n, rfl⟩⟩
  have : Countable J := by infer_instance
  obtain ⟨a, φ, hφ, hlim⟩ :=
    exists_subsequence_tendsto_of_countable_product (J := J)
      (α := fun j => ↥(C j)) x
  let limitPlanar : ∀ j, ℂ → ℂ := fun j z =>
    if hz : z ∈ Kplan j then (a j).val ⟨z, hz⟩ else 0
  have hconvBCF : ∀ j, Tendsto (fun k => (x (φ k) j).val) atTop (𝓝 (a j).val) := by
    intro j
    exact (continuous_subtype_val.tendsto (a j)).comp (hlim j)
  have hxfun : ∀ j k (z : Kplan j),
      (x (φ k) j).val z =
        f (φ k) ((extChartAt 𝓘(ℂ) (c j.1)).symm z.1) := by
    intro j k z
    simp [x]
  have hafun : ∀ j (z : Kplan j), (a j).val z = limitPlanar j z.1 := by
    intro j z
    have hz : z.1 ∈ Kplan j := z.2
    simp [limitPlanar, hz]
  have hconvK : ∀ j, TendstoUniformlyOn
      (fun k z => f (φ k) ((extChartAt 𝓘(ℂ) (c j.1)).symm z))
      (limitPlanar j) atTop (Kplan j) := by
    intro j
    have hunif := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      (hconvBCF j)
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    rw [Metric.tendstoUniformly_iff] at hunif ⊢
    intro ε hε
    filter_upwards [hunif ε hε] with k hk z
    have h1 := hk z
    change dist (limitPlanar j z.1)
      (f (φ k) ((extChartAt 𝓘(ℂ) (c j.1)).symm z.1)) < ε
    rw [← hafun j z, ← hxfun j k z]
    exact h1
  -- every point of X lies in some coordinate test image (even in its open chart disk)
  have hexOpen : ∀ x : X, ∃ j : J,
      x ∈ UniversalCoverConstruction.chartDisk (c j.1) (radK j) := by
    intro x
    obtain ⟨i, hiD⟩ := hDcover x
    have hxi : x ∈ UniversalCoverConstruction.chartDisk (c i) (r i) := by
      rw [← hDeq i]
      exact hiD
    have hxsrc : x ∈ (extChartAt 𝓘(ℂ) (c i)).source := hxi.1
    have hxball : extChartAt 𝓘(ℂ) (c i) x ∈
        Metric.ball (extChartAt 𝓘(ℂ) (c i) (c i)) (r i) := hxi.2
    have hdist : ‖extChartAt 𝓘(ℂ) (c i) x - extChartAt 𝓘(ℂ) (c i) (c i)‖ < r i := by
      have := hxball
      rwa [Metric.mem_ball, dist_eq_norm] at this
    obtain ⟨m, hm⟩ := exists_diskTestInner_gt (hr i) hdist
    refine ⟨(i, m), ⟨hxsrc, ?_⟩⟩
    rw [Set.mem_preimage]
    rw [Metric.mem_ball, dist_eq_norm]
    exact hm
  have hexK : ∀ x : X, ∃ j : J,
      x ∈ (extChartAt 𝓘(ℂ) (c j.1)).symm '' Kplan j := by
    intro x
    obtain ⟨j, hxj⟩ := hexOpen x
    refine ⟨j, ?_⟩
    have hzmem : extChartAt 𝓘(ℂ) (c j.1) x ∈ Kplan j := by
      refine Metric.ball_subset_closedBall hxj.2
    exact ⟨extChartAt 𝓘(ℂ) (c j.1) x, hzmem,
      (extChartAt 𝓘(ℂ) (c j.1)).left_inv hxj.1⟩
  let pointIndex : X → J := fun x => Classical.choose (hexK x)
  let g : X → ℂ := fun x =>
    limitPlanar (pointIndex x) (extChartAt 𝓘(ℂ) (c (pointIndex x).1) x)
  have hg_point_conv : ∀ x : X,
      Tendsto (fun k => f (φ k) x) atTop (𝓝 (g x)) := by
    intro x
    obtain ⟨z, hzK, hzx⟩ := Classical.choose_spec (hexK x)
    let j0 := pointIndex x
    have hz_target : z ∈ (extChartAt 𝓘(ℂ) (c j0.1)).target :=
      hUsubtarget j0 (hKsubU j0 hzK)
    have hzx' : (extChartAt 𝓘(ℂ) (c j0.1)).symm z = x := hzx
    have he : (extChartAt 𝓘(ℂ) (c j0.1)) x = z := by
      rw [← hzx']
      exact (extChartAt 𝓘(ℂ) (c j0.1)).right_inv hz_target
    have hseq : Tendsto (fun k => f (φ k) x) atTop (𝓝 (limitPlanar j0 z)) := by
      have h := (hconvK j0).tendsto_at hzK
      have hfun : (fun k => f (φ k) ((extChartAt 𝓘(ℂ) (c j0.1)).symm z)) =
          (fun k => f (φ k) x) := by
        funext k
        rw [hzx']
      rw [hfun] at h
      exact h
    have hgval : g x = limitPlanar j0 z := by
      simp only [g, j0, pointIndex, he]
    rw [hgval]
    exact hseq
  have hg_point : ∀ (j : J) (x : X),
      x ∈ (extChartAt 𝓘(ℂ) (c j.1)).symm '' Kplan j →
      g x = limitPlanar j (extChartAt 𝓘(ℂ) (c j.1) x) := by
    intro j x hx
    obtain ⟨z, hzK, hzx⟩ := hx
    have hz_target : z ∈ (extChartAt 𝓘(ℂ) (c j.1)).target := hUsubtarget j (hKsubU j hzK)
    have hxz : (extChartAt 𝓘(ℂ) (c j.1)) x = z := by
      rw [← hzx]
      exact (extChartAt 𝓘(ℂ) (c j.1)).right_inv hz_target
    have hseq1 : Tendsto (fun k => f (φ k) x) atTop (𝓝 (limitPlanar j z)) := by
      have h := (hconvK j).tendsto_at hzK
      have hfun : (fun k => f (φ k) ((extChartAt 𝓘(ℂ) (c j.1)).symm z)) =
          (fun k => f (φ k) x) := by
        funext k
        rw [hzx]
      rw [hfun] at h
      exact h
    have hseq2 : Tendsto (fun k => f (φ k) x) atTop (𝓝 (g x)) := hg_point_conv x
    have heq : limitPlanar j z = g x := tendsto_nhds_unique hseq1 hseq2
    rw [hxz]
    exact heq.symm
  -- uniform convergence on the compact test images
  let KX : J → Set X := fun j =>
    (extChartAt 𝓘(ℂ) (c j.1)).symm '' Kplan j
  have hconvKX : ∀ j, TendstoUniformlyOn (fun k x => f (φ k) x) g atTop (KX j) := by
    intro j
    have hkj := hconvK j
    rw [Metric.tendstoUniformlyOn_iff] at hkj ⊢
    intro ε hε
    filter_upwards [hkj ε hε] with k hk x hx
    obtain ⟨z, hzK, rfl⟩ := hx
    have h1 := hk z hzK
    have hgval := hg_point j ((extChartAt 𝓘(ℂ) (c j.1)).symm z)
      ⟨z, hzK, rfl⟩
    have hz_target : z ∈ (extChartAt 𝓘(ℂ) (c j.1)).target :=
      hUsubtarget j (hKsubU j hzK)
    have hright : (extChartAt 𝓘(ℂ) (c j.1))
        ((extChartAt 𝓘(ℂ) (c j.1)).symm z) = z :=
      (extChartAt 𝓘(ℂ) (c j.1)).right_inv hz_target
    rw [hright] at hgval
    rw [hgval]
    exact h1
  -- local uniform convergence on X
  have hloc : TendstoLocallyUniformly (fun k => f (φ k)) g atTop := by
    refine tendstoLocallyUniformly_of_forall_exists_nhds ?_
    intro x
    obtain ⟨j, hxj⟩ := hexOpen x
    refine ⟨UniversalCoverConstruction.chartDisk (c j.1) (radK j),
      (UniversalCoverConstruction.isOpen_chartDisk _ _).mem_nhds hxj, ?_⟩
    refine (hconvKX j).mono ?_
    intro y hy
    refine ⟨extChartAt 𝓘(ℂ) (c j.1) y, Metric.ball_subset_closedBall hy.2,
      (extChartAt 𝓘(ℂ) (c j.1)).left_inv hy.1⟩
  -- chartwise convergence and analyticity of the limit
  have hchart_tend : ∀ p : X, TendstoLocallyUniformlyOn
      (fun k z => f (φ k) ((extChartAt 𝓘(ℂ) p).symm z))
      (fun z => g ((extChartAt 𝓘(ℂ) p).symm z)) atTop
      (extChartAt 𝓘(ℂ) p).target := by
    intro p
    have hlocOn : TendstoLocallyUniformlyOn (fun k => f (φ k)) g atTop
        (Set.univ : Set X) := tendstoLocallyUniformlyOn_univ.mpr hloc
    exact hlocOn.comp (extChartAt 𝓘(ℂ) p).symm (fun _ _ => Set.mem_univ _)
      (continuousOn_extChartAt_symm (I := 𝓘(ℂ)) p)
  have hgan_chart : ∀ p : X,
      AnalyticOn ℂ (chartReading p g) (extChartAt 𝓘(ℂ) p).target := by
    intro p
    exact CechMontel.analyticOn_of_tendstoLocallyUniformlyOn
      (isOpen_extChartAt_target (I := 𝓘(ℂ)) p) (hchart_tend p)
      (Eventually.of_forall fun k =>
        analyticOn_chartReading_of_mdifferentiable (hf_holo (φ k)) p)
  have hg_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := by
    intro x
    refine mdifferentiableAt_of_analyticAt_chart ?_
    have hmem : extChartAt 𝓘(ℂ) x x ∈ (extChartAt 𝓘(ℂ) x).target :=
      mem_extChartAt_target x
    exact AnalyticOn.analyticAt
      ((isOpen_extChartAt_target (I := 𝓘(ℂ)) x).mem_nhds hmem) (hgan_chart x)
  refine ⟨φ, g, hφ, hg_mdiff, hloc, ?_⟩
  intro p
  have hdiff_n : ∀ᶠ k in atTop, DifferentiableOn ℂ
      (fun z => f (φ k) ((extChartAt 𝓘(ℂ) p).symm z))
      (extChartAt 𝓘(ℂ) p).target :=
    Eventually.of_forall fun k =>
      (analyticOn_chartReading_of_mdifferentiable (hf_holo (φ k)) p).differentiableOn
  exact (hchart_tend p).deriv hdiff_n
    (isOpen_extChartAt_target (I := 𝓘(ℂ)) p)


/-! ## Normal families on a nested exhaustion -/

lemma stage_mono_le {X : Type*} {Ω : ℕ → Set X}
    (hmono : ∀ n, Ω n ⊆ Ω (n + 1)) {a b : ℕ} (hab : a ≤ b) : Ω a ⊆ Ω b := by
  induction b, hab using Nat.le_induction with
  | base => exact subset_rfl
  | succ b hab ih => exact ih.trans (hmono b)

lemma exists_stage_subset_of_isCompact {X : Type*} [TopologicalSpace X]
    {Ω : ℕ → Set X} (hopen : ∀ n, IsOpen (Ω n))
    (hmono : ∀ n, Ω n ⊆ Ω (n + 1))
    (hcover : ∀ x, ∃ n, x ∈ Ω n) {K : Set X} (hK : IsCompact K) :
    ∃ n, K ⊆ Ω n := by
  classical
  have hKU : K ⊆ ⋃ n, Ω n := fun x _ => by
    rcases hcover x with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover Ω hopen hKU
  let N := t.sup (fun n : ℕ => n) + 1
  refine ⟨N, fun x hx => ?_⟩
  rcases Set.mem_iUnion₂.mp (ht hx) with ⟨n, hnt, hxn⟩
  have hnN : n ≤ N := by
    have hle : n ≤ t.sup (fun n : ℕ => n) := Finset.le_sup (f := fun n : ℕ => n) hnt
    omega
  exact stage_mono_le hmono hnN hxn

lemma exists_eventual_bound_of_isCompact {X : Type*} [TopologicalSpace X] [T2Space X]
    {Ω : ℕ → Set X} {f : ℕ → X → ℂ}
    (hb : ∀ m, ∀ x ∈ Ω m, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ Ω m ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ m, ∀ y ∈ U, ‖f n y‖ ≤ C)
    {K : Set X} (hK : IsCompact K) {m : ℕ} (hKΩ : K ⊆ Ω m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n ≥ m, ∀ y ∈ K, ‖f n y‖ ≤ M := by
  classical
  have hKclosed : IsClosed K := hK.isClosed
  let g : ℕ → X → ℂ := fun k y => if y ∈ K then f (m + k) y else 0
  have hloc : LocallyUniformlyBounded g := by
    intro x
    by_cases hxK : x ∈ K
    · have hxΩ : x ∈ Ω m := hKΩ hxK
      obtain ⟨U, hUopen, hxU, _, C, hCnn, hC⟩ := hb m x hxΩ
      refine ⟨U, hUopen, hxU, C, fun k y hy => ?_⟩
      by_cases hyK : y ∈ K
      · simpa [g, hyK] using hC (m + k) (Nat.le_add_right m k) y hy
      · simpa [g, hyK] using hCnn
    · refine ⟨Kᶜ, hKclosed.isOpen_compl, hxK, 0, fun k y hy => ?_⟩
      have hyK : y ∉ K := hy
      simp [g, hyK]
  obtain ⟨M, hMnn, hM⟩ := exists_bound_of_isCompact_of_locallyUniformlyBounded hloc hK
  refine ⟨M, hMnn, fun n hn y hy => ?_⟩
  have h := hM (n - m) y hy
  have hn' : m + (n - m) = n := by omega
  simpa [g, hy, hn'] using h

lemma analyticOn_chartReading_of_mdifferentiableOn
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {f : X → ℂ} {s : Set X}
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f s) (hs : IsOpen s)
    (p : X) {W : Set ℂ} (hWopen : IsOpen W)
    (hWtarget : W ⊆ (extChartAt 𝓘(ℂ) p).target)
    (hWsub : ∀ z ∈ W, (extChartAt 𝓘(ℂ) p).symm z ∈ s) :
    AnalyticOn ℂ (chartReading p f) W := by
  classical
  let e := extChartAt 𝓘(ℂ) p
  have hdiff : DifferentiableOn ℂ (chartReading p f) W := by
    intro z hz
    have hz_target : z ∈ e.target := hWtarget hz
    have hsymmC : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) (ω : ℕ∞ω) e.symm e.target :=
      contMDiffOn_extChartAt_symm (I := 𝓘(ℂ)) p
    have hsymmAt : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) (ω : ℕ∞ω) e.symm z :=
      hsymmC.contMDiffAt ((isOpen_extChartAt_target (I := 𝓘(ℂ)) p).mem_nhds hz_target)
    have hsymm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm z :=
      hsymmAt.mdifferentiableAt (by simp)
    have hfAt : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (e.symm z) :=
      ((hf (e.symm z) (hWsub z hz)).mdifferentiableAt (hs.mem_nhds (hWsub z hz)))
    have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartReading p f) z :=
      MDifferentiableAt.comp z hfAt hsymm
    exact (mdifferentiableAt_iff_differentiableAt.mp hcomp).differentiableWithinAt
  exact hdiff.analyticOn hWopen

theorem exists_normal_subsequence_of_nested_exhaustion
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [SecondCountableTopology X]
    (Ω : ℕ → Set X) (hΩ_open : ∀ n, IsOpen (Ω n))
    (hΩ_mono : ∀ n, Ω n ⊆ Ω (n + 1))
    (hΩ_cover : ∀ x, ∃ n, x ∈ Ω n)
    {f : ℕ → X → ℂ}
    (hf_holo : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f n) (Ω n))
    (hf_bdd : ∀ m, ∀ x ∈ Ω m, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ Ω m ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ m, ∀ y ∈ U, ‖f n y‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : X → ℂ),
      StrictMono φ ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧
      TendstoLocallyUniformly (fun k => f (φ k)) g atTop ∧
      (∀ p : X, ∀ (V : Set ℂ), IsOpen V →
        closure V ⊆ (extChartAt 𝓘(ℂ) p).target →
        (∃ n, (extChartAt 𝓘(ℂ) p).symm '' closure V ⊆ Ω n) →
        TendstoLocallyUniformlyOn
          (fun k z => deriv (fun w => f (φ k) ((extChartAt 𝓘(ℂ) p).symm w)) z)
          (deriv (fun w => g ((extChartAt 𝓘(ℂ) p).symm w))) atTop V):= by
  classical
  -- countable canonical chart-disk cover (same construction as
  -- `UniversalCoverConstruction.exists_countable_chartDisk_cover`, without a connectedness
  -- hypothesis on `X`)
  have hrad : ∀ x : X, ∃ ρ > 0,
      Metric.closedBall (extChartAt 𝓘(ℂ) x x) ρ ⊆ (extChartAt 𝓘(ℂ) x).target ∧
      UniversalCoverConstruction.chartDisk x ρ ⊆ Set.univ :=
    fun x => UniversalCoverConstruction.exists_radius_disk_subset x Set.univ
      isOpen_univ (Set.mem_univ x)
  choose ρ hρpos hρclosed _ using hrad
  let Uc : X → Set X := fun x => UniversalCoverConstruction.chartDisk x (ρ x)
  have hUc_open : ∀ x, IsOpen (Uc x) := fun x =>
    UniversalCoverConstruction.isOpen_chartDisk x (ρ x)
  have hUc_mem : ∀ x, x ∈ Uc x := fun x =>
    UniversalCoverConstruction.center_mem_chartDisk (hρpos x)
  have : LindelofSpace X := inferInstance
  obtain ⟨t, htc, hcov⟩ := isLindelof_univ.elim_countable_subcover Uc hUc_open
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hUc_mem x⟩)
  have : Countable t := htc.to_subtype
  let ι := t
  have : Countable ι := inferInstance
  let D : ι → Set X := fun i => Uc i.1
  have hDopen : ∀ i, IsOpen (D i) := fun i => hUc_open i.1
  have hDstruct : ∀ i, ∃ c r, 0 < r ∧
      Metric.closedBall (extChartAt 𝓘(ℂ) c c) r ⊆ (extChartAt 𝓘(ℂ) c).target ∧
      D i = UniversalCoverConstruction.chartDisk c r := by
    intro i
    exact ⟨i.1, ρ i.1, hρpos i.1, hρclosed i.1, rfl⟩
  have hDcover : ∀ x, ∃ i, x ∈ D i := by
    intro x
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
    exact ⟨⟨i, hi⟩, hx⟩
  choose c r hr hclosed hDeq using hDstruct
  let J := ι × ℕ
  let radK : J → ℝ := fun j => diskTestInner (r j.1) j.2
  let radU : J → ℝ := fun j => diskTestOuter (r j.1) j.2
  let Kplan : J → Set ℂ := fun j =>
    Metric.closedBall (extChartAt 𝓘(ℂ) (c j.1) (c j.1)) (radK j)
  let Uplan : J → Set ℂ := fun j =>
    Metric.ball (extChartAt 𝓘(ℂ) (c j.1) (c j.1)) (radU j)
  have hradKpos : ∀ j, 0 < radK j := fun j => diskTestInner_pos (hr j.1) j.2
  have hradUpos : ∀ j, 0 < radU j := fun j => diskTestOuter_pos (hr j.1) j.2
  have hradKU : ∀ j, radK j < radU j := fun j => diskTestInner_lt_outer (hr j.1) j.2
  have hradUr : ∀ j, radU j < r j.1 := fun j => diskTestOuter_lt (hr j.1) j.2
  have hKsubU : ∀ j, Kplan j ⊆ Uplan j := fun j =>
    Metric.closedBall_subset_ball (hradKU j)
  have hUsubtarget : ∀ j, Uplan j ⊆ (extChartAt 𝓘(ℂ) (c j.1)).target := by
    intro j z hz
    refine hclosed j.1 ?_
    refine Metric.closedBall_subset_closedBall (le_of_lt (hradUr j)) ?_
    exact Metric.ball_subset_closedBall hz
  have hKsubtarget : ∀ j, Kplan j ⊆ (extChartAt 𝓘(ℂ) (c j.1)).target := by
    intro j z hz
    exact hUsubtarget j (hKsubU j hz)
  have hKcompact : ∀ j, IsCompact (Kplan j) := fun j =>
    isCompact_closedBall _ _
  have : ∀ j, CompactSpace (Kplan j) := fun j =>
    isCompact_iff_compactSpace.mp (hKcompact j)
  -- choose an exhaustion stage containing the compact image of each test ball
  have hKsymU_compact : ∀ j : J, IsCompact
      ((extChartAt 𝓘(ℂ) (c j.1)).symm ''
        Metric.closedBall (extChartAt 𝓘(ℂ) (c j.1) (c j.1)) (radU j)) := by
    intro j
    have hclosedU : Metric.closedBall (extChartAt 𝓘(ℂ) (c j.1) (c j.1)) (radU j) ⊆
        (extChartAt 𝓘(ℂ) (c j.1)).target :=
      (Metric.closedBall_subset_closedBall (le_of_lt (hradUr j))).trans (hclosed j.1)
    exact (isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := 𝓘(ℂ)) (c j.1)).mono hclosedU)
  have hstage_exists : ∀ j : J, ∃ n : ℕ,
      (extChartAt 𝓘(ℂ) (c j.1)).symm ''
        Metric.closedBall (extChartAt 𝓘(ℂ) (c j.1) (c j.1)) (radU j) ⊆ Ω n := by
    intro j
    exact exists_stage_subset_of_isCompact hΩ_open hΩ_mono hΩ_cover
      (hKsymU_compact j)
  choose stage hstage using hstage_exists
  -- analyticity of the chart readings on the open coordinate balls (eventually)
  have hAn : ∀ j : J, ∀ n : ℕ, stage j ≤ n → AnalyticOn ℂ
      (fun z => f n ((extChartAt 𝓘(ℂ) (c j.1)).symm z)) (Uplan j) := by
    intro j n hn
    have hsub : ∀ z ∈ Uplan j,
        (extChartAt 𝓘(ℂ) (c j.1)).symm z ∈ Ω n := by
      intro z hz
      have hzclosed : z ∈ Metric.closedBall
          (extChartAt 𝓘(ℂ) (c j.1) (c j.1)) (radU j) :=
        Metric.ball_subset_closedBall hz
      have hmem : (extChartAt 𝓘(ℂ) (c j.1)).symm z ∈ Ω (stage j) :=
        hstage j ⟨z, hzclosed, rfl⟩
      exact stage_mono_le hΩ_mono hn hmem
    exact analyticOn_chartReading_of_mdifferentiableOn (hf_holo n) (hΩ_open n)
      (c j.1) Metric.isOpen_ball (hUsubtarget j) hsub
  -- uniform bounds on the open coordinate balls (eventually)
  have hBdd : ∀ j : J, ∃ M : ℝ, 0 ≤ M ∧ ∀ n ≥ stage j, ∀ z, z ∈ Uplan j →
      ‖f n ((extChartAt 𝓘(ℂ) (c j.1)).symm z)‖ ≤ M := by
    intro j
    have hKcomp := hKsymU_compact j
    obtain ⟨M, hMnn, hM⟩ := exists_eventual_bound_of_isCompact
      (Ω := Ω) (f := f) hf_bdd (K := (extChartAt 𝓘(ℂ) (c j.1)).symm ''
        Metric.closedBall (extChartAt 𝓘(ℂ) (c j.1) (c j.1)) (radU j))
      hKcomp (hstage j)
    refine ⟨M, hMnn, fun n hn z hz => ?_⟩
    exact hM n hn ((extChartAt 𝓘(ℂ) (c j.1)).symm z)
      ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  choose M hMnn hMbd using hBdd
  -- compact sets of restrictions in bounded continuous function spaces (tail ranges)
  let C : ∀ j : J, Set (BoundedContinuousFunction ↥(Kplan j) ℂ) := fun j =>
    closure (Set.range (fun s : {n : ℕ // stage j ≤ n} =>
      BoundedContinuousFunction.mkOfCompact
        ⟨(Kplan j).domRestrict
            (fun z => f s.1 ((extChartAt 𝓘(ℂ) (c j.1)).symm z)),
         ((hAn j s.1 s.2).continuousOn.mono (hKsubU j)).domRestrict⟩))
  have hCcompact : ∀ j : J, IsCompact (C j) := by
    intro j
    have h := CechMontel.isCompact_closure_restrict_bddHolo_of_compact
      (U := Uplan j) (K := Kplan j) (hU := Metric.isOpen_ball)
      (hKcpt := hKcompact j) (hKU := hKsubU j)
      (M := M j) (hMnn := hMnn j) (S := {n : ℕ // stage j ≤ n})
      (g := fun s z => f s.1 ((extChartAt 𝓘(ℂ) (c j.1)).symm z))
      (hg_an := fun s => hAn j s.1 s.2)
      (hg_bd := fun s => hMbd j s.1 s.2)
      (hg_cont := fun s => (hAn j s.1 s.2).continuousOn)
    simpa [C] using h
  have : ∀ j : J, CompactSpace ↥(C j) := fun j =>
    isCompact_iff_compactSpace.mp (hCcompact j)
  -- a base element for the non-actual initial terms
  let base : ∀ j : J, ↥(C j) := fun j =>
    ⟨BoundedContinuousFunction.mkOfCompact
        ⟨(Kplan j).domRestrict
            (fun z => f (stage j) ((extChartAt 𝓘(ℂ) (c j.1)).symm z)),
         ((hAn j (stage j) le_rfl).continuousOn.mono (hKsubU j)).domRestrict⟩,
      subset_closure ⟨⟨stage j, le_rfl⟩, rfl⟩⟩
  -- the sequence of coordinate restrictions
  let x : ℕ → ∀ j : J, ↥(C j) := fun n j =>
    if hn : stage j ≤ n then
      ⟨BoundedContinuousFunction.mkOfCompact
          ⟨(Kplan j).domRestrict
              (fun z => f n ((extChartAt 𝓘(ℂ) (c j.1)).symm z)),
           ((hAn j n hn).continuousOn.mono (hKsubU j)).domRestrict⟩,
        subset_closure ⟨⟨n, hn⟩, rfl⟩⟩
    else base j
  have : Countable J := by infer_instance
  obtain ⟨a, φ, hφ, hlim⟩ :=
    exists_subsequence_tendsto_of_countable_product (J := J)
      (α := fun j => ↥(C j)) x
  let limitPlanar : ∀ j, ℂ → ℂ := fun j z =>
    if hz : z ∈ Kplan j then (a j).val ⟨z, hz⟩ else 0
  have hconvBCF : ∀ j, Tendsto (fun k => (x (φ k) j).val) atTop (𝓝 (a j).val) := by
    intro j
    exact (continuous_subtype_val.tendsto (a j)).comp (hlim j)
  have hφ_ge : ∀ j : J, ∀ᶠ k in atTop, stage j ≤ φ k := fun j =>
    (StrictMono.tendsto_atTop hφ).eventually (eventually_ge_atTop (stage j))
  have hxfun_event : ∀ j : J, ∀ᶠ k in atTop, ∀ z : Kplan j,
      (x (φ k) j).val z =
        f (φ k) ((extChartAt 𝓘(ℂ) (c j.1)).symm z.1) := by
    intro j
    filter_upwards [hφ_ge j] with k hk z
    simp [x, hk]
  have hafun : ∀ j (z : Kplan j), (a j).val z = limitPlanar j z.1 := by
    intro j z
    have hz : z.1 ∈ Kplan j := z.2
    simp [limitPlanar, hz]
  have hconvK : ∀ j, TendstoUniformlyOn
      (fun k z => f (φ k) ((extChartAt 𝓘(ℂ) (c j.1)).symm z))
      (limitPlanar j) atTop (Kplan j) := by
    intro j
    have hunif := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      (hconvBCF j)
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    rw [Metric.tendstoUniformly_iff] at hunif ⊢
    intro ε hε
    filter_upwards [hunif ε hε, hxfun_event j] with k hk hx z
    have h1 := hk z
    change dist (limitPlanar j z.1)
      (f (φ k) ((extChartAt 𝓘(ℂ) (c j.1)).symm z.1)) < ε
    rw [← hafun j z, ← hx z]
    exact h1
  -- every point of X lies in some coordinate test image (even in its open chart disk)
  have hexOpen : ∀ x : X, ∃ j : J,
      x ∈ UniversalCoverConstruction.chartDisk (c j.1) (radK j) := by
    intro x
    obtain ⟨i, hiD⟩ := hDcover x
    have hxi : x ∈ UniversalCoverConstruction.chartDisk (c i) (r i) := by
      rw [← hDeq i]
      exact hiD
    have hxsrc : x ∈ (extChartAt 𝓘(ℂ) (c i)).source := hxi.1
    have hxball : extChartAt 𝓘(ℂ) (c i) x ∈
        Metric.ball (extChartAt 𝓘(ℂ) (c i) (c i)) (r i) := hxi.2
    have hdist : ‖extChartAt 𝓘(ℂ) (c i) x - extChartAt 𝓘(ℂ) (c i) (c i)‖ < r i := by
      have := hxball
      rwa [Metric.mem_ball, dist_eq_norm] at this
    obtain ⟨m, hm⟩ := exists_diskTestInner_gt (hr i) hdist
    refine ⟨(i, m), ⟨hxsrc, ?_⟩⟩
    rw [Set.mem_preimage]
    rw [Metric.mem_ball, dist_eq_norm]
    exact hm
  have hexK : ∀ x : X, ∃ j : J,
      x ∈ (extChartAt 𝓘(ℂ) (c j.1)).symm '' Kplan j := by
    intro x
    obtain ⟨j, hxj⟩ := hexOpen x
    refine ⟨j, ?_⟩
    have hzmem : extChartAt 𝓘(ℂ) (c j.1) x ∈ Kplan j := by
      refine Metric.ball_subset_closedBall hxj.2
    exact ⟨extChartAt 𝓘(ℂ) (c j.1) x, hzmem,
      (extChartAt 𝓘(ℂ) (c j.1)).left_inv hxj.1⟩
  let pointIndex : X → J := fun x => Classical.choose (hexK x)
  let g : X → ℂ := fun x =>
    limitPlanar (pointIndex x) (extChartAt 𝓘(ℂ) (c (pointIndex x).1) x)
  have hg_point_conv : ∀ x : X,
      Tendsto (fun k => f (φ k) x) atTop (𝓝 (g x)) := by
    intro x
    obtain ⟨z, hzK, hzx⟩ := Classical.choose_spec (hexK x)
    let j0 := pointIndex x
    have hz_target : z ∈ (extChartAt 𝓘(ℂ) (c j0.1)).target :=
      hUsubtarget j0 (hKsubU j0 hzK)
    have hzx' : (extChartAt 𝓘(ℂ) (c j0.1)).symm z = x := hzx
    have he : (extChartAt 𝓘(ℂ) (c j0.1)) x = z := by
      rw [← hzx']
      exact (extChartAt 𝓘(ℂ) (c j0.1)).right_inv hz_target
    have hseq : Tendsto (fun k => f (φ k) x) atTop (𝓝 (limitPlanar j0 z)) := by
      have h := (hconvK j0).tendsto_at hzK
      have hfun : (fun k => f (φ k) ((extChartAt 𝓘(ℂ) (c j0.1)).symm z)) =
          (fun k => f (φ k) x) := by
        funext k
        rw [hzx']
      rw [hfun] at h
      exact h
    have hgval : g x = limitPlanar j0 z := by
      simp only [g, j0, pointIndex, he]
    rw [hgval]
    exact hseq
  have hg_point : ∀ (j : J) (x : X),
      x ∈ (extChartAt 𝓘(ℂ) (c j.1)).symm '' Kplan j →
      g x = limitPlanar j (extChartAt 𝓘(ℂ) (c j.1) x) := by
    intro j x hx
    obtain ⟨z, hzK, hzx⟩ := hx
    have hz_target : z ∈ (extChartAt 𝓘(ℂ) (c j.1)).target := hUsubtarget j (hKsubU j hzK)
    have hxz : (extChartAt 𝓘(ℂ) (c j.1)) x = z := by
      rw [← hzx]
      exact (extChartAt 𝓘(ℂ) (c j.1)).right_inv hz_target
    have hseq1 : Tendsto (fun k => f (φ k) x) atTop (𝓝 (limitPlanar j z)) := by
      have h := (hconvK j).tendsto_at hzK
      have hfun : (fun k => f (φ k) ((extChartAt 𝓘(ℂ) (c j.1)).symm z)) =
          (fun k => f (φ k) x) := by
        funext k
        rw [hzx]
      rw [hfun] at h
      exact h
    have hseq2 : Tendsto (fun k => f (φ k) x) atTop (𝓝 (g x)) := hg_point_conv x
    have heq : limitPlanar j z = g x := tendsto_nhds_unique hseq1 hseq2
    rw [hxz]
    exact heq.symm
  -- uniform convergence on the compact test images
  let KX : J → Set X := fun j =>
    (extChartAt 𝓘(ℂ) (c j.1)).symm '' Kplan j
  have hconvKX : ∀ j, TendstoUniformlyOn (fun k x => f (φ k) x) g atTop (KX j) := by
    intro j
    have hkj := hconvK j
    rw [Metric.tendstoUniformlyOn_iff] at hkj ⊢
    intro ε hε
    filter_upwards [hkj ε hε] with k hk x hx
    obtain ⟨z, hzK, rfl⟩ := hx
    have h1 := hk z hzK
    have hgval := hg_point j ((extChartAt 𝓘(ℂ) (c j.1)).symm z)
      ⟨z, hzK, rfl⟩
    have hz_target : z ∈ (extChartAt 𝓘(ℂ) (c j.1)).target :=
      hUsubtarget j (hKsubU j hzK)
    have hright : (extChartAt 𝓘(ℂ) (c j.1))
        ((extChartAt 𝓘(ℂ) (c j.1)).symm z) = z :=
      (extChartAt 𝓘(ℂ) (c j.1)).right_inv hz_target
    rw [hright] at hgval
    rw [hgval]
    exact h1
  -- local uniform convergence on X
  have hloc : TendstoLocallyUniformly (fun k => f (φ k)) g atTop := by
    refine tendstoLocallyUniformly_of_forall_exists_nhds ?_
    intro x
    obtain ⟨j, hxj⟩ := hexOpen x
    refine ⟨UniversalCoverConstruction.chartDisk (c j.1) (radK j),
      (UniversalCoverConstruction.isOpen_chartDisk _ _).mem_nhds hxj, ?_⟩
    refine (hconvKX j).mono ?_
    intro y hy
    refine ⟨extChartAt 𝓘(ℂ) (c j.1) y, Metric.ball_subset_closedBall hy.2,
      (extChartAt 𝓘(ℂ) (c j.1)).left_inv hy.1⟩
  -- chartwise convergence and analyticity of the limit
  have hchart_tend : ∀ p : X, TendstoLocallyUniformlyOn
      (fun k z => f (φ k) ((extChartAt 𝓘(ℂ) p).symm z))
      (fun z => g ((extChartAt 𝓘(ℂ) p).symm z)) atTop
      (extChartAt 𝓘(ℂ) p).target := by
    intro p
    have hlocOn : TendstoLocallyUniformlyOn (fun k => f (φ k)) g atTop
        (Set.univ : Set X) := tendstoLocallyUniformlyOn_univ.mpr hloc
    exact hlocOn.comp (extChartAt 𝓘(ℂ) p).symm (fun _ _ => Set.mem_univ _)
      (continuousOn_extChartAt_symm (I := 𝓘(ℂ)) p)
  have hg_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := by
    intro x
    obtain ⟨n, hxn⟩ := hΩ_cover x
    obtain ⟨ρ, hρpos, hρclosed, hρsub⟩ :=
      UniversalCoverConstruction.exists_radius_disk_subset x (Ω n) (hΩ_open n) hxn
    let r := ρ / 2
    have hrpos : 0 < r := half_pos hρpos
    have hrclosed : Metric.closedBall (extChartAt 𝓘(ℂ) x x) r ⊆
        (extChartAt 𝓘(ℂ) x).target :=
      (Metric.closedBall_subset_closedBall (le_of_lt (half_lt_self hρpos))).trans hρclosed
    have hrball_target : Metric.ball (extChartAt 𝓘(ℂ) x x) r ⊆
        (extChartAt 𝓘(ℂ) x).target :=
      (Metric.ball_subset_closedBall).trans hrclosed
    have hsymm_sub : ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ) x x) r,
        (extChartAt 𝓘(ℂ) x).symm z ∈ Ω n := by
      intro z hz
      have hzball : z ∈ Metric.ball (extChartAt 𝓘(ℂ) x x) ρ :=
        Metric.ball_subset_ball (by dsimp [r]; linarith) hz
      have hz_target : z ∈ (extChartAt 𝓘(ℂ) x).target :=
        hρclosed (Metric.ball_subset_closedBall hzball)
      refine hρsub ?_
      refine ⟨(extChartAt 𝓘(ℂ) x).map_target hz_target, ?_⟩
      change (extChartAt 𝓘(ℂ) x) ((extChartAt 𝓘(ℂ) x).symm z) ∈
        Metric.ball (extChartAt 𝓘(ℂ) x x) ρ
      rw [(extChartAt 𝓘(ℂ) x).right_inv hz_target]
      exact hzball
    have hconv_ball : TendstoLocallyUniformlyOn
        (fun k z => f (φ k) ((extChartAt 𝓘(ℂ) x).symm z))
        (fun z => g ((extChartAt 𝓘(ℂ) x).symm z)) atTop
        (Metric.ball (extChartAt 𝓘(ℂ) x x) r) :=
      (hchart_tend x).mono hrball_target
    have han_ev : ∀ᶠ k in atTop, AnalyticOn ℂ
        (fun z => f (φ k) ((extChartAt 𝓘(ℂ) x).symm z))
        (Metric.ball (extChartAt 𝓘(ℂ) x x) r) := by
      filter_upwards [((StrictMono.tendsto_atTop hφ).eventually (eventually_ge_atTop n))] with k hk
      exact analyticOn_chartReading_of_mdifferentiableOn (hf_holo (φ k)) (hΩ_open (φ k))
        x Metric.isOpen_ball hrball_target (fun z hz => stage_mono_le hΩ_mono hk (hsymm_sub z hz))
    have hgan_ball : AnalyticOn ℂ
        (fun z => g ((extChartAt 𝓘(ℂ) x).symm z))
        (Metric.ball (extChartAt 𝓘(ℂ) x x) r) :=
      CechMontel.analyticOn_of_tendstoLocallyUniformlyOn Metric.isOpen_ball
        hconv_ball han_ev
    refine mdifferentiableAt_of_analyticAt_chart ?_
    exact hgan_ball.analyticAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrpos))
  refine ⟨φ, g, hφ, hg_mdiff, hloc, ?_⟩
  intro p V hVopen hVclosure hVstage
  have hVtarget : V ⊆ (extChartAt 𝓘(ℂ) p).target :=
    subset_closure.trans hVclosure
  have hlocUniv : TendstoLocallyUniformlyOn (fun k => f (φ k)) g atTop
      (Set.univ : Set X) := tendstoLocallyUniformlyOn_univ.mpr hloc
  have hchartV : TendstoLocallyUniformlyOn
      (fun k z => f (φ k) ((extChartAt 𝓘(ℂ) p).symm z))
      (fun z => g ((extChartAt 𝓘(ℂ) p).symm z)) atTop V :=
    hlocUniv.comp (extChartAt 𝓘(ℂ) p).symm (fun _ _ => Set.mem_univ _)
      ((continuousOn_extChartAt_symm (I := 𝓘(ℂ)) p).mono hVtarget)
  obtain ⟨n, hn⟩ := hVstage
  have hdiff_n : ∀ᶠ k in atTop, DifferentiableOn ℂ
      (fun z => f (φ k) ((extChartAt 𝓘(ℂ) p).symm z)) V := by
    filter_upwards [((StrictMono.tendsto_atTop hφ).eventually (eventually_ge_atTop n))] with k hk
    have hsub : ∀ z ∈ V, (extChartAt 𝓘(ℂ) p).symm z ∈ Ω (φ k) := by
      intro z hz
      have hmem : (extChartAt 𝓘(ℂ) p).symm z ∈ Ω n :=
        hn ⟨z, subset_closure hz, rfl⟩
      exact stage_mono_le hΩ_mono hk hmem
    exact (analyticOn_chartReading_of_mdifferentiableOn (hf_holo (φ k)) (hΩ_open (φ k))
      p hVopen hVtarget hsub).differentiableOn
  have hder := hchartV.deriv hdiff_n hVopen
  simpa [Function.comp_def] using hder





/-- Normal-family extraction for a family holomorphic on the stages of a chart-disk
exhaustion: only the tail `n ≥ m` is required on each stage `Ω_m`. -/

theorem exists_normal_subsequence_of_exhaustion
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [SecondCountableTopology X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] [NoncompactSpace X]
    {p₀ : X} (E : ChartDiskExhaustionData X p₀)
    {f : ℕ → X → ℂ}
    (hf_holo : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f n) (E.Ω n))
    (hf_bdd : ∀ m, ∀ x ∈ E.Ω m, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ E.Ω m ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ m, ∀ y ∈ U, ‖f n y‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : X → ℂ),
      StrictMono φ ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧
      TendstoLocallyUniformly (fun k => f (φ k)) g atTop ∧
      (∀ p : X, ∀ (V : Set ℂ), IsOpen V →
        closure V ⊆ (extChartAt 𝓘(ℂ) p).target →
        (∃ n, (extChartAt 𝓘(ℂ) p).symm '' closure V ⊆ E.Ω n) →
        TendstoLocallyUniformlyOn
          (fun k z => deriv (fun w => f (φ k) ((extChartAt 𝓘(ℂ) p).symm w)) z)
          (deriv (fun w => g ((extChartAt 𝓘(ℂ) p).symm w))) atTop V) :=
  exists_normal_subsequence_of_nested_exhaustion (Ω := E.Ω)
    E.Ω_open E.Ω_subset_succ (fun x => by
      have hx : x ∈ ⋃ n, E.Ω n := by
        rw [E.iUnion_Ω_eq]
        trivial
      exact Set.mem_iUnion.mp hx) hf_holo hf_bdd

/-- A globally uniformly bounded family is locally uniformly bounded. -/
lemma locallyUniformlyBounded_of_globallyBounded
    {X : Type*} [TopologicalSpace X] {ι : Type*} {f : ι → X → ℂ}
    (hb : ∃ C : ℝ, ∀ n x, ‖f n x‖ ≤ C) :
    LocallyUniformlyBounded f := by
  obtain ⟨C, hC⟩ := hb
  intro x
  exact ⟨Set.univ, isOpen_univ, Set.mem_univ x, C, fun n y _ => hC n y⟩

/-- Variant of `exists_normal_subsequence` with convergence stated on `Set.univ` and with
an explicit chart-derivative function. -/
theorem exists_normal_subsequence_on_univ
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [SecondCountableTopology X]
    {f : ℕ → X → ℂ}
    (hf_holo : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f n))
    (hf_bdd : LocallyUniformlyBounded f) :
    ∃ (φ : ℕ → ℕ) (g : X → ℂ),
      StrictMono φ ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧
      TendstoLocallyUniformlyOn (fun k => f (φ k)) g atTop (Set.univ : Set X) ∧
      (∀ p : X, TendstoLocallyUniformlyOn
        (fun k z => deriv (fun w => f (φ k) ((extChartAt 𝓘(ℂ) p).symm w)) z)
        (deriv (fun w => g ((extChartAt 𝓘(ℂ) p).symm w))) atTop
        (extChartAt 𝓘(ℂ) p).target) := by
  obtain ⟨φ, g, hφ, hg, hloc, hderiv⟩ :=
    exists_normal_subsequence (X := X) hf_holo hf_bdd
  exact ⟨φ, g, hφ, hg, tendstoLocallyUniformlyOn_univ.mpr hloc, hderiv⟩

/-- Normal-family extraction for globally uniformly bounded holomorphic sequences. -/
theorem exists_normal_subsequence_of_globallyBounded
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [SecondCountableTopology X]
    {f : ℕ → X → ℂ}
    (hf_holo : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f n))
    (hb : ∃ C : ℝ, ∀ n x, ‖f n x‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : X → ℂ),
      StrictMono φ ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧
      TendstoLocallyUniformly (fun k => f (φ k)) g atTop ∧
      (∀ p : X, TendstoLocallyUniformlyOn
        (fun k z => deriv (fun w => f (φ k) ((extChartAt 𝓘(ℂ) p).symm w)) z)
        (deriv (fun w => g ((extChartAt 𝓘(ℂ) p).symm w))) atTop
        (extChartAt 𝓘(ℂ) p).target) :=
  exists_normal_subsequence (X := X) hf_holo
    (locallyUniformlyBounded_of_globallyBounded hb)

end RiemannSurface

/-
# Noncompact exhaustion: assembly facade

This module re-exports the barrier, gluing/Green-witness, and conditional chart-disk
barrier layers used by the non-compact exhaustion construction.
-/
module

public import Reserve.RiemannSurface.FrontierBarrier
public import Reserve.RiemannSurface.ExhaustionGreenWitness
public import Reserve.RiemannSurface.ChartDiskBarriers
public import Reserve.RiemannSurface.GreenFunction
public import Reserve.RiemannSurface.LocalToGlobal
public import Reserve.RiemannSurface.UniversalCover
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

set_option autoImplicit false

open scoped Topology Manifold ContDiff InnerProductSpace
open Filter Complex Metric Real Set

noncomputable section

namespace RiemannSurface

/-- Adding a nonnegative amount to the radius of a closed ball and passing to the
`δ`-thickening. -/
private lemma closedBall_add_subset_cthickening {c : ℂ} {r δ : ℝ}
    (hr : 0 ≤ r) (hδ : 0 ≤ δ) :
    Metric.closedBall c (r + δ) ⊆
      Metric.cthickening δ (Metric.closedBall c r) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  by_cases hxr : ‖x - c‖ ≤ r
  · have hxmem : x ∈ Metric.closedBall c r := by
      rwa [Metric.mem_closedBall, dist_eq_norm]
    exact Metric.closedBall_subset_cthickening hxmem δ
      (by simpa [Metric.mem_closedBall] using hδ)
  · have hgt : r < ‖x - c‖ := lt_of_not_ge hxr
    have hnormpos : 0 < ‖x - c‖ := lt_of_le_of_lt hr hgt
    let lam : ℝ := r / ‖x - c‖
    let y : ℂ := c + (lam : ℂ) * (x - c)
    have hlam_nonneg : 0 ≤ lam := div_nonneg hr hnormpos.le
    have hlam_le : lam ≤ 1 := by
      dsimp [lam]
      exact (div_le_one hnormpos).mpr hgt.le
    have hyE : y ∈ Metric.closedBall c r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hy_sub : y - c = (lam : ℂ) * (x - c) := by dsimp [y]; ring
      rw [hy_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hlam_nonneg]
      dsimp [lam]
      field_simp [hnormpos.ne']
      exact le_rfl
    have hxy : dist x y ≤ δ := by
      rw [dist_eq_norm]
      have hxy_sub : x - y = (1 - (lam : ℂ)) * (x - c) := by dsimp [y]; ring
      have hreal : (1 : ℂ) - (lam : ℂ) = ((1 - lam : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hxy_sub, hreal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ 1 - lam)]
      have hcalc : (1 - lam) * ‖x - c‖ = ‖x - c‖ - r := by
        dsimp [lam]
        field_simp [hnormpos.ne']
      rw [hcalc]
      linarith
    exact Metric.mem_cthickening_of_dist_le x y δ (Metric.closedBall c r) hyE hxy

/-- Every proper finite chart-disk family admits an open collar `V` with compact closure
containing the closure of its union. -/
theorem exists_collar_of_chartDiskFamily
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {s : Finset (X × ℝ)} (hvalid : IsProperChartDiskFamily s) :
    ∃ V : Set X, IsOpen V ∧ closure (chartDiskFamilySet s) ⊆ V ∧
      IsCompact (closure V) := by
  classical
  have hdisk_collar : ∀ i ∈ s, ∃ r' > i.2,
      Metric.closedBall (extChartAt 𝓘(ℂ) i.1 i.1) r' ⊆
        (extChartAt 𝓘(ℂ) i.1).target := by
    intro i hi
    rcases hvalid i hi with ⟨hri, hclosedi⟩
    have hcompact : IsCompact
        (Metric.closedBall (extChartAt 𝓘(ℂ) i.1 i.1) i.2) :=
      isCompact_closedBall _ _
    obtain ⟨δ, hδpos, hδsub⟩ := hcompact.exists_cthickening_subset_open
      (isOpen_extChartAt_target i.1) hclosedi
    refine ⟨i.2 + δ / 2, by linarith, ?_⟩
    refine (closedBall_add_subset_cthickening hri.le (by linarith)).trans ?_
    refine (Metric.cthickening_mono (by linarith) _).trans hδsub
  let rad : (i : X × ℝ) → i ∈ s → ℝ := fun i hi => Classical.choose (hdisk_collar i hi)
  have hrad_gt : ∀ i hi, i.2 < rad i hi := fun i hi =>
    (Classical.choose_spec (hdisk_collar i hi)).1
  have hrad_closed : ∀ i hi,
      Metric.closedBall (extChartAt 𝓘(ℂ) i.1 i.1) (rad i hi) ⊆
        (extChartAt 𝓘(ℂ) i.1).target := fun i hi =>
    (Classical.choose_spec (hdisk_collar i hi)).2
  let s' : Finset (X × ℝ) :=
    s.attach.image (fun i => (i.val.1, rad i.val i.2))
  have hmem_s' : ∀ (i : X × ℝ) (hi : i ∈ s), (i.1, rad i hi) ∈ s' := by
    intro i hi
    exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩
  have hs'_valid : IsProperChartDiskFamily s' := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, _hj, rfl⟩
    exact ⟨lt_trans (hvalid j.val j.2).1 (hrad_gt j.val j.2), hrad_closed j.val j.2⟩
  let V : Set X := chartDiskFamilySet s'
  have hVopen : IsOpen V := isOpen_chartDiskFamilySet s'
  have hUV : closure (chartDiskFamilySet s) ⊆ V := by
    have hclU : closure (chartDiskFamilySet s) =
        ⋃ i ∈ (s : Set (X × ℝ)), closure (perronChartDisk i.1 i.2) := by
      unfold chartDiskFamilySet
      exact Finset.closure_biUnion s (fun i => perronChartDisk i.1 i.2)
    rw [hclU]
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxcl⟩
    have hsub : closure (perronChartDisk i.1 i.2) ⊆
        perronChartDisk i.1 (rad i hi) :=
      closure_chartDisk_subset_chartDisk (hvalid i hi).1 (hrad_gt i hi)
        (hrad_closed i hi)
    refine mem_chartDiskFamilySet.mpr ⟨(i.1, rad i hi), hmem_s' i hi, hsub hxcl⟩
  have hVcompact : IsCompact (closure V) := by
    have hclV : closure V = ⋃ i ∈ (s' : Set (X × ℝ)),
        closure (perronChartDisk i.1 i.2) := by
      unfold V chartDiskFamilySet
      exact Finset.closure_biUnion s' (fun i => perronChartDisk i.1 i.2)
    rw [hclV]
    refine s'.isCompact_biUnion (fun i hi => ?_)
    rcases hs'_valid i hi with ⟨hri, hclosedi⟩
    exact isCompact_closure_perronChartDisk hri hclosedi
  exact ⟨V, hVopen, hUV, hVcompact⟩

/-- A nonempty open set in a preconnected noncompact space cannot have compact closure and
empty frontier. -/
lemma frontier_nonempty_of_isCompact_closure
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [NoncompactSpace X]
    {Ω : Set X} (hne : Ω.Nonempty) (hcomp : IsCompact (closure Ω)) :
    (frontier Ω).Nonempty := by
  by_contra hfront
  have hempty : frontier Ω = ∅ := Set.not_nonempty_iff_eq_empty.mp hfront
  rw [frontier_eq_empty_iff] at hempty
  rcases hempty with hΩempty | hΩuniv
  · exact hne.ne_empty hΩempty
  · have hcompact_univ : IsCompact (Set.univ : Set X) := by
      simpa [hΩuniv] using hcomp
    exact (noncompact_univ X) hcompact_univ

/-- Add one chart disk to a proper tangent-free preconnected finite family, keeping all
properties and meeting the old union at a prescribed chart disk. -/
theorem exists_add_chartDisk
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {s : Finset (X × ℝ)} {p : X} {lo hi : ℝ}
    (hvalid : IsProperChartDiskFamily s)
    (hnotan : ChartDiskFamilyNoTangent s)
    (hconn : IsPreconnected (chartDiskFamilySet s))
    (hlo : 0 ≤ lo) (hlohi : lo < hi)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p p) hi ⊆
      (extChartAt 𝓘(ℂ) p).target)
    (hmeet : ∃ x ∈ chartDiskFamilySet s, x ∈ perronChartDisk p lo) :
    ∃ r, lo < r ∧ r < hi ∧
      ∃ hnotmem : (p, r) ∉ s,
        IsProperChartDiskFamily (s.cons (p, r) hnotmem) ∧
        ChartDiskFamilyNoTangent (s.cons (p, r) hnotmem) ∧
        IsPreconnected (chartDiskFamilySet (s.cons (p, r) hnotmem)) ∧
        chartDiskFamilySet s ⊆ chartDiskFamilySet (s.cons (p, r) hnotmem) ∧
        perronChartDisk p lo ⊆ chartDiskFamilySet (s.cons (p, r) hnotmem) := by
  classical
  obtain ⟨r, hrIoo, hnotmem, hproper, hnotan'⟩ :=
    exists_radius_chartDiskFamily_noTangent hvalid hnotan hlo hlohi hclosed
  have hrlo : lo < r := hrIoo.1
  have hrhi : r < hi := hrIoo.2
  have hrpos : 0 < r := lt_of_le_of_lt hlo hrlo
  have hclosed_r : Metric.closedBall (extChartAt 𝓘(ℂ) p p) r ⊆
      (extChartAt 𝓘(ℂ) p).target :=
    (Metric.closedBall_subset_closedBall hrhi.le).trans hclosed
  have hmem_cons : ∀ i, i ∈ s.cons (p, r) hnotmem ↔ i = (p, r) ∨ i ∈ s :=
    fun i => Finset.mem_cons
  have hUcons : chartDiskFamilySet (s.cons (p, r) hnotmem) =
      chartDiskFamilySet s ∪ perronChartDisk p r := by
    ext x
    simp only [mem_chartDiskFamilySet, Set.mem_union]
    constructor
    · rintro ⟨i, hi, hx⟩
      rcases (hmem_cons i).mp hi with rfl | his
      · exact Or.inr hx
      · exact Or.inl ⟨i, his, hx⟩
    · rintro (⟨i, his, hx⟩ | hx)
      · exact ⟨i, (hmem_cons i).mpr (Or.inr his), hx⟩
      · exact ⟨(p, r), (hmem_cons (p, r)).mpr (Or.inl rfl), hx⟩
  have hsub_old : chartDiskFamilySet s ⊆
      chartDiskFamilySet (s.cons (p, r) hnotmem) := by
    rw [hUcons]
    exact Set.subset_union_left
  have hperron_sub : perronChartDisk p lo ⊆
      chartDiskFamilySet (s.cons (p, r) hnotmem) := by
    intro x hx
    rw [hUcons]
    exact Or.inr (perronChartDisk_mono hrlo.le hx)
  have hmeet_disk : ∃ x ∈ chartDiskFamilySet s, x ∈ perronChartDisk p r := by
    rcases hmeet with ⟨x, hxU, hxlo⟩
    exact ⟨x, hxU, perronChartDisk_mono hrlo.le hxlo⟩
  have hpre_disk : IsPreconnected (perronChartDisk p r) :=
    isPreconnected_chartDisk hrpos hclosed_r
  have hconn_cons : IsPreconnected (chartDiskFamilySet (s.cons (p, r) hnotmem)) := by
    rw [hUcons]
    rcases hmeet_disk with ⟨x, hxU, hxr⟩
    exact hconn.union' ⟨x, hxU, hxr⟩ hpre_disk
  exact ⟨r, hrlo, hrhi, hnotmem, hproper, hnotan', hconn_cons, hsub_old, hperron_sub⟩

universe u


/-- Internal state for a finite proper tangent-free preconnected chart-disk family
containing the basepoint. -/
private structure ChartDiskStage (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    (p₀ : X) where
  s : Finset (X × ℝ)
  valid : IsProperChartDiskFamily s
  noTangent : ChartDiskFamilyNoTangent s
  preconnected : IsPreconnected (chartDiskFamilySet s)
  mem_p₀ : p₀ ∈ chartDiskFamilySet s

private lemma ChartDiskStage.exists_addDisk
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {p₀ : X}
    (E : ChartDiskStage X p₀) {p : X} {lo hi : ℝ}
    (hlo : 0 ≤ lo) (hlohi : lo < hi)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p p) hi ⊆
      (extChartAt 𝓘(ℂ) p).target)
    (hmeet : ∃ x ∈ chartDiskFamilySet E.s, x ∈ perronChartDisk p lo) :
    ∃ E' : ChartDiskStage X p₀,
      chartDiskFamilySet E.s ⊆ chartDiskFamilySet E'.s ∧
      perronChartDisk p lo ⊆ chartDiskFamilySet E'.s := by
  classical
  obtain ⟨r, _hrlo, _hrhi, hnotmem, hproper, hnotan, hconn, hsub, hperron⟩ :=
    exists_add_chartDisk E.valid E.noTangent E.preconnected hlo hlohi hclosed hmeet
  refine ⟨⟨E.s.cons (p, r) hnotmem, hproper, hnotan, hconn, hsub E.mem_p₀⟩,
    hsub, hperron⟩

private lemma ChartDiskStage.exists_extend_along_path
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {p₀ : X} [PathConnectedSpace X]
    (E : ChartDiskStage X p₀)
    {ι : Type u} (c : ι → X) (rad : ι → ℝ)
    (hradclosed : ∀ i, Metric.closedBall (extChartAt 𝓘(ℂ) (c i) (c i)) (rad i) ⊆
      (extChartAt 𝓘(ℂ) (c i)).target)
    (hcover : ∀ x, ∃ i, x ∈ perronChartDisk (c i) (rad i))
    (x : X) :
    ∃ E' : ChartDiskStage X p₀,
      chartDiskFamilySet E.s ⊆ chartDiskFamilySet E'.s ∧
      x ∈ chartDiskFamilySet E'.s := by
  classical
  let γ : Path p₀ x := PathConnectedSpace.somePath p₀ x
  let D : ι → Set X := fun i => perronChartDisk (c i) (rad i)
  have hDopen : ∀ i, IsOpen (D i) := fun i => isOpen_perronChartDisk (c i) (rad i)
  have hDcover : ∀ y, ∃ i, y ∈ D i := hcover
  obtain ⟨N, t, d, hNpos, ht0, htN, htmono, hseg⟩ :=
    RiemannSurface.UniversalCoverConstruction.exists_path_partition hDopen hDcover γ
  have hrec : ∀ k, k ≤ N → ∃ E' : ChartDiskStage X p₀,
      chartDiskFamilySet E.s ⊆ chartDiskFamilySet E'.s ∧
      γ (t k) ∈ chartDiskFamilySet E'.s := by
    intro k
    induction k with
    | zero =>
        intro _hk
        refine ⟨E, subset_rfl, ?_⟩
        rw [ht0]
        simpa [Path.source] using E.mem_p₀
    | succ k ih =>
        intro hk
        have hk_le : k ≤ N := Nat.le_of_succ_le hk
        have hkN : k < N := Nat.lt_of_succ_le hk
        obtain ⟨Ek, hsub, hmem_qk⟩ := ih hk_le
        let i : ι := d k
        let qk : X := γ (t k)
        let qk1 : X := γ (t (k + 1))
        have hqk_memD : qk ∈ D i := by
          apply hseg k hkN
          exact ⟨(0 : unitInterval), Path.source (γ.subpath (t k) (t (k + 1)))⟩
        have hqk1_memD : qk1 ∈ D i := by
          apply hseg k hkN
          exact ⟨(1 : unitInterval), Path.target (γ.subpath (t k) (t (k + 1)))⟩
        have hqk_perron : qk ∈ perronChartDisk (c i) (rad i) := hqk_memD
        have hqk1_perron : qk1 ∈ perronChartDisk (c i) (rad i) := hqk1_memD
        have hqk_src : qk ∈ (extChartAt 𝓘(ℂ) (c i)).source := hqk_perron.1
        have hqk_ball : extChartAt 𝓘(ℂ) (c i) qk ∈
            Metric.ball (extChartAt 𝓘(ℂ) (c i) (c i)) (rad i) := hqk_perron.2
        have hqk_in_ball : extChartAt 𝓘(ℂ) (c i) qk1 ∈
            Metric.ball (extChartAt 𝓘(ℂ) (c i) (c i)) (rad i) := hqk1_perron.2
        have hdist_qk : ‖extChartAt 𝓘(ℂ) (c i) qk -
            extChartAt 𝓘(ℂ) (c i) (c i)‖ < rad i := by
          have := Metric.mem_ball.mp hqk_ball
          rwa [dist_eq_norm] at this
        have hdist_qk1 : ‖extChartAt 𝓘(ℂ) (c i) qk1 -
            extChartAt 𝓘(ℂ) (c i) (c i)‖ < rad i := by
          have := Metric.mem_ball.mp hqk_in_ball
          rwa [dist_eq_norm] at this
        let distmax : ℝ := max
          ‖extChartAt 𝓘(ℂ) (c i) qk - extChartAt 𝓘(ℂ) (c i) (c i)‖
          ‖extChartAt 𝓘(ℂ) (c i) qk1 - extChartAt 𝓘(ℂ) (c i) (c i)‖
        have hdistmax_lt : distmax < rad i :=
          max_lt hdist_qk hdist_qk1
        let lo : ℝ := (distmax + rad i) / 2
        have hdistmax_nonneg :
            0 ≤ distmax := le_trans (norm_nonneg _) (le_max_left _ _)
        have hlo_nonneg : 0 ≤ lo := by dsimp [lo]; linarith
        have hlo_lt : lo < rad i := by dsimp [lo]; linarith
        have hqk_lt_lo : ‖extChartAt 𝓘(ℂ) (c i) qk -
            extChartAt 𝓘(ℂ) (c i) (c i)‖ < lo := by
          have hle : ‖extChartAt 𝓘(ℂ) (c i) qk -
              extChartAt 𝓘(ℂ) (c i) (c i)‖ ≤ distmax := le_max_left _ _
          show ‖extChartAt 𝓘(ℂ) (c i) qk -
            extChartAt 𝓘(ℂ) (c i) (c i)‖ < (distmax + rad i) / 2
          linarith
        have hqk1_lt_lo : ‖extChartAt 𝓘(ℂ) (c i) qk1 -
            extChartAt 𝓘(ℂ) (c i) (c i)‖ < lo := by
          have hle : ‖extChartAt 𝓘(ℂ) (c i) qk1 -
              extChartAt 𝓘(ℂ) (c i) (c i)‖ ≤ distmax := le_max_right _ _
          show ‖extChartAt 𝓘(ℂ) (c i) qk1 -
            extChartAt 𝓘(ℂ) (c i) (c i)‖ < (distmax + rad i) / 2
          linarith
        have hqk_lo : qk ∈ perronChartDisk (c i) lo := by
          refine ⟨hqk_src, ?_⟩
          change extChartAt 𝓘(ℂ) (c i) qk ∈
            Metric.ball (extChartAt 𝓘(ℂ) (c i) (c i)) lo
          rw [Metric.mem_ball, dist_eq_norm]
          exact hqk_lt_lo
        have hmeet : ∃ y ∈ chartDiskFamilySet Ek.s, y ∈ perronChartDisk (c i) lo :=
          ⟨qk, hmem_qk, hqk_lo⟩
        obtain ⟨Ek1, hsub1, hperron⟩ :=
          Ek.exists_addDisk (p := c i) (lo := lo) (hi := rad i)
            hlo_nonneg hlo_lt (hradclosed i) hmeet
        have hqk1_new : qk1 ∈ chartDiskFamilySet Ek1.s := by
          apply hperron
          refine ⟨hqk1_perron.1, ?_⟩
          change extChartAt 𝓘(ℂ) (c i) qk1 ∈
            Metric.ball (extChartAt 𝓘(ℂ) (c i) (c i)) lo
          rw [Metric.mem_ball, dist_eq_norm]
          exact hqk1_lt_lo
        exact ⟨Ek1, hsub.trans hsub1, hqk1_new⟩
  obtain ⟨EN, hsubN, hmemN⟩ := hrec N le_rfl
  refine ⟨EN, hsubN, ?_⟩
  have hγN : γ (t N) = x := by
    rw [htN]
    exact Path.target γ
  simpa [hγN] using hmemN

private lemma ChartDiskStage.exists_addRequest
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {p₀ : X} [PathConnectedSpace X]
    (E : ChartDiskStage X p₀)
    {ι : Type u} (c : ι → X) (rad : ι → ℝ)
    (hradclosed : ∀ i, Metric.closedBall (extChartAt 𝓘(ℂ) (c i) (c i)) (rad i) ⊆
      (extChartAt 𝓘(ℂ) (c i)).target)
    (hcover : ∀ x, ∃ i, x ∈ perronChartDisk (c i) (rad i))
    (i : ι) {lo : ℝ} (hlo0 : 0 ≤ lo) (hlolt : lo < rad i) :
    ∃ E' : ChartDiskStage X p₀,
      chartDiskFamilySet E.s ⊆ chartDiskFamilySet E'.s ∧
      perronChartDisk (c i) lo ⊆ chartDiskFamilySet E'.s := by
  classical
  obtain ⟨E1, hsub1, hcenter⟩ :=
    E.exists_extend_along_path c rad hradclosed hcover (c i)
  let loeff : ℝ := (lo + rad i) / 2
  have hradpos_i : 0 < rad i := lt_of_le_of_lt hlo0 hlolt
  have hloeff_pos : 0 < loeff := by
    dsimp [loeff]
    linarith [hlo0, hradpos_i]
  have hloeff_gt : lo < loeff := by
    dsimp [loeff]
    linarith [hlolt]
  have hloeff_lt : loeff < rad i := by
    dsimp [loeff]
    linarith [hlolt]
  have hmeet : ∃ y ∈ chartDiskFamilySet E1.s,
      y ∈ perronChartDisk (c i) loeff := by
    refine ⟨c i, hcenter, ?_⟩
    exact center_mem_perronChartDisk hloeff_pos
  obtain ⟨E2, hsub2, hperron⟩ :=
    E1.exists_addDisk (p := c i) (lo := loeff) (hi := rad i)
      hloeff_pos.le hloeff_lt (hradclosed i) hmeet
  refine ⟨E2, hsub1.trans hsub2, ?_⟩
  exact (perronChartDisk_mono hloeff_gt.le).trans hperron

private lemma ChartDiskStage.exists_extend_requestList
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {p₀ : X} [PathConnectedSpace X]
    (E : ChartDiskStage X p₀)
    {ι : Type u} (c : ι → X) (rad : ι → ℝ)
    (hradclosed : ∀ i, Metric.closedBall (extChartAt 𝓘(ℂ) (c i) (c i)) (rad i) ⊆
      (extChartAt 𝓘(ℂ) (c i)).target)
    (hcover : ∀ x, ∃ i, x ∈ perronChartDisk (c i) (rad i))
    (reqs : List (ι × ℝ))
    (hreq : ∀ q ∈ reqs, 0 ≤ q.2 ∧ q.2 < rad q.1) :
    ∃ E' : ChartDiskStage X p₀,
      chartDiskFamilySet E.s ⊆ chartDiskFamilySet E'.s ∧
      ∀ q ∈ reqs, perronChartDisk (c q.1) q.2 ⊆ chartDiskFamilySet E'.s := by
  induction reqs generalizing E with
  | nil => exact ⟨E, subset_rfl, by simp⟩
  | cons q rest ih =>
      have hq : 0 ≤ q.2 ∧ q.2 < rad q.1 := hreq q (List.mem_cons_self ..)
      have hrest : ∀ r ∈ rest, 0 ≤ r.2 ∧ r.2 < rad r.1 :=
        fun r hr => hreq r (List.mem_cons_of_mem q hr)
      obtain ⟨E1, hsub1, hperron1⟩ :=
        E.exists_addRequest c rad hradclosed hcover q.1 hq.1 hq.2
      obtain ⟨E2, hsub2, hperron2⟩ := ih E1 hrest
      refine ⟨E2, hsub1.trans hsub2, ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hrestmem
      · exact hperron1.trans hsub2
      · exact hperron2 r hrestmem

private lemma ChartDiskStage.exists_extend_cover_compact
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {p₀ : X} [PathConnectedSpace X]
    (E : ChartDiskStage X p₀)
    {ι : Type u} (c : ι → X) (rad : ι → ℝ)
    (hradpos : ∀ i, 0 < rad i)
    (hradclosed : ∀ i, Metric.closedBall (extChartAt 𝓘(ℂ) (c i) (c i)) (rad i) ⊆
      (extChartAt 𝓘(ℂ) (c i)).target)
    (hcover : ∀ x, ∃ i, x ∈ perronChartDisk (c i) (rad i))
    {K : Set X} (hKcompact : IsCompact K) :
    ∃ E' : ChartDiskStage X p₀,
      chartDiskFamilySet E.s ⊆ chartDiskFamilySet E'.s ∧
      K ⊆ chartDiskFamilySet E'.s := by
  classical
  -- For every point of `K`, choose a cover index and a smaller disk containing it.
  let idx : K → ι := fun x => Classical.choose (hcover x.val)
  have hidx_mem : ∀ x : K, x.val ∈ perronChartDisk (c (idx x)) (rad (idx x)) :=
    fun x => Classical.choose_spec (hcover x.val)
  let lo : K → ℝ := fun x =>
    (‖extChartAt 𝓘(ℂ) (c (idx x)) x.val -
        extChartAt 𝓘(ℂ) (c (idx x)) (c (idx x))‖ + rad (idx x)) / 2
  have hlo_nonneg : ∀ x : K, 0 ≤ lo x := by
    intro x
    have hd : 0 ≤ ‖extChartAt 𝓘(ℂ) (c (idx x)) x.val -
        extChartAt 𝓘(ℂ) (c (idx x)) (c (idx x))‖ := norm_nonneg _
    have hr : 0 < rad (idx x) := hradpos _
    show 0 ≤ (‖extChartAt 𝓘(ℂ) (c (idx x)) x.val -
        extChartAt 𝓘(ℂ) (c (idx x)) (c (idx x))‖ + rad (idx x)) / 2
    linarith
  have hlo_lt : ∀ x : K, lo x < rad (idx x) := by
    intro x
    have hmem := hidx_mem x
    have hball := Metric.mem_ball.mp hmem.2
    rw [dist_eq_norm] at hball
    show (‖extChartAt 𝓘(ℂ) (c (idx x)) x.val -
        extChartAt 𝓘(ℂ) (c (idx x)) (c (idx x))‖ + rad (idx x)) / 2 < rad (idx x)
    linarith
  have hx_mem_lo : ∀ x : K, x.val ∈ perronChartDisk (c (idx x)) (lo x) := by
    intro x
    have hmem := hidx_mem x
    have hball := Metric.mem_ball.mp hmem.2
    rw [dist_eq_norm] at hball
    refine ⟨hmem.1, ?_⟩
    change extChartAt 𝓘(ℂ) (c (idx x)) x.val ∈
      Metric.ball (extChartAt 𝓘(ℂ) (c (idx x)) (c (idx x))) (lo x)
    rw [Metric.mem_ball, dist_eq_norm]
    show ‖extChartAt 𝓘(ℂ) (c (idx x)) x.val -
        extChartAt 𝓘(ℂ) (c (idx x)) (c (idx x))‖ <
      (‖extChartAt 𝓘(ℂ) (c (idx x)) x.val -
        extChartAt 𝓘(ℂ) (c (idx x)) (c (idx x))‖ + rad (idx x)) / 2
    linarith
  let U : K → Set X := fun x => perronChartDisk (c (idx x)) (lo x)
  have hUopen : ∀ x, IsOpen (U x) := fun x => isOpen_perronChartDisk _ _
  have hKcover : K ⊆ ⋃ x : K, U x := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hx_mem_lo ⟨y, hy⟩⟩
  obtain ⟨t, ht⟩ := hKcompact.elim_finite_subcover U hUopen hKcover
  let reqOf : K → (ι × ℝ) := fun x => (idx x, lo x)
  let reqs : List (ι × ℝ) := t.toList.map reqOf
  have hreq_list : ∀ q ∈ reqs, 0 ≤ q.2 ∧ q.2 < rad q.1 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨x, hxlist, rfl⟩
    have hxK : x ∈ t := by
      have := (Finset.mem_toList).mp hxlist
      exact this
    exact ⟨hlo_nonneg x, hlo_lt x⟩
  obtain ⟨E', hsub, hperron⟩ :=
    E.exists_extend_requestList c rad hradclosed hcover reqs hreq_list
  refine ⟨E', hsub, ?_⟩
  intro y hy
  have hyUnion : y ∈ ⋃ x ∈ t, U x := ht hy
  rcases Set.mem_iUnion₂.mp hyUnion with ⟨x, hxt, hxU⟩
  have hxList : reqOf x ∈ reqs := by
    exact List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hxt, rfl⟩
  exact hperron (reqOf x) hxList hxU


private lemma ChartDiskStage.exists_step
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    [NoncompactSpace X] {p₀ : X} [PathConnectedSpace X]
    (E : ChartDiskStage X p₀)
    {ι : Type u} (c : ι → X) (rad : ι → ℝ) (e : ℕ → ι)
    (hradpos : ∀ i, 0 < rad i)
    (hradclosed : ∀ i, Metric.closedBall (extChartAt 𝓘(ℂ) (c i) (c i)) (rad i) ⊆
      (extChartAt 𝓘(ℂ) (c i)).target)
    (hcover : ∀ x, ∃ i, x ∈ perronChartDisk (c i) (rad i))
    (n : ℕ) :
    ∃ E' : ChartDiskStage X p₀,
      chartDiskFamilySet E.s ⊆ chartDiskFamilySet E'.s ∧
      (∀ k ≤ n, perronChartDisk (c (e k))
        (rad (e k) * (1 - 1 / ((n : ℝ) + 2))) ⊆ chartDiskFamilySet E'.s) ∧
      closure (holeFilledDomain (chartDiskFamilySet E.s) p₀) ⊆
        chartDiskFamilySet E'.s := by
  classical
  have hKcompact : IsCompact
      (closure (holeFilledDomain (chartDiskFamilySet E.s) p₀)) := by
    obtain ⟨V, hVopen, hUV, hVcompact⟩ :=
      exists_collar_of_chartDiskFamily E.valid
    have hfin : (unboundedComplementaryComponents (chartDiskFamilySet E.s)).Finite :=
      finite_unboundedComplementaryComponents
        (U := chartDiskFamilySet E.s) (V := V)
        ⟨p₀, E.mem_p₀⟩ hUV hVopen hVcompact
    exact isCompact_closure_holeFilledDomain (p₀ := p₀)
      (isOpen_chartDiskFamilySet E.s) hUV hVopen hVcompact
  obtain ⟨E1, hsub1, hKsub⟩ :=
    E.exists_extend_cover_compact c rad hradpos hradclosed hcover hKcompact
  let f : ℝ := 1 - 1 / ((n : ℝ) + 2)
  have hdenpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hdenge1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by
    have hnnonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith
  have hinvpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
  have hinvle : 1 / ((n : ℝ) + 2) ≤ 1 := by
    rw [div_le_one hdenpos]
    exact hdenge1
  have hf_nonneg : 0 ≤ f := by dsimp [f]; linarith
  have hf_lt_one : f < 1 := by dsimp [f]; linarith
  let reqs : List (ι × ℝ) :=
    (List.range (n + 1)).map (fun k => (e k, rad (e k) * f))
  have hreq : ∀ q ∈ reqs, 0 ≤ q.2 ∧ q.2 < rad q.1 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨k, _hk, rfl⟩
    constructor
    · exact mul_nonneg (hradpos (e k)).le hf_nonneg
    · calc
        rad (e k) * f < rad (e k) * 1 :=
          mul_lt_mul_of_pos_left hf_lt_one (hradpos (e k))
        _ = rad (e k) := mul_one _
  obtain ⟨E2, hsub2, hperron2⟩ :=
    E1.exists_extend_requestList c rad hradclosed hcover reqs hreq
  refine ⟨E2, hsub1.trans hsub2, ?_, hKsub.trans hsub2⟩
  intro k hk
  have hqmem : (e k, rad (e k) * f) ∈ reqs :=
    List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
  exact hperron2 (e k, rad (e k) * f) hqmem


/-- **Barriers and Green-family pole bound on a finite chart-disk stage.**  For a proper
tangent-free preconnected finite chart-disk family `s`, there are radii
`r₁ < r₂ < r₀`, a `GreenFamilyPoleAwayBound` at `p₀` with inner radius `r₁`, and for every
frontier point of `Ω = holeFilledDomain (chartDiskFamilySet s) p₀` a frontier barrier whose
neighbourhood avoids the whole pole chart disk `perronChartDisk p₀ r₀`. -/
theorem chartDiskFamily_barriers_and_poleAway
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    [NoncompactSpace X]
    {s : Finset (X × ℝ)} {p₀ : X}
    (hvalid : IsProperChartDiskFamily s)
    (hnotan : ChartDiskFamilyNoTangent s)
    (hconn : IsPreconnected (chartDiskFamilySet s))
    (hp₀ : p₀ ∈ chartDiskFamilySet s) :
    ∃ r₀ > 0, ∃ r₁ > 0, ∃ r₂, r₁ < r₂ ∧ r₂ < r₀ ∧
      (Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
        (extChartAt 𝓘(ℂ) p₀).target) ∧
      GreenFamilyPoleAwayBound (holeFilledDomain (chartDiskFamilySet s) p₀) p₀ r₀ r₁ ∧
      (∀ q ∈ frontier (holeFilledDomain (chartDiskFamilySet s) p₀),
        ∃ B : FrontierBarrier (holeFilledDomain (chartDiskFamilySet s) p₀) q,
          (∀ p ∈ perronChartDisk p₀ r₀, p ∉ B.nhd) ∧
          p₀ ∉ closure B.nhd) := by
  classical
  set U : Set X := chartDiskFamilySet s with hUdef
  set Ω : Set X := holeFilledDomain U p₀ with hΩdef
  have hUopen : IsOpen U := isOpen_chartDiskFamilySet s
  obtain ⟨V, hVopen, hUV, hVcompact⟩ := exists_collar_of_chartDiskFamily hvalid
  have hfin : (unboundedComplementaryComponents U).Finite :=
    finite_unboundedComplementaryComponents (U := U) (V := V)
      ⟨p₀, hp₀⟩ hUV hVopen hVcompact
  have hΩopen : IsOpen Ω := isOpen_holeFilledDomain hfin
  have hUsubΩ : U ⊆ Ω :=
    chartDiskFamilySet_subset_holeFilledDomain_of_preconnected hconn hp₀
  have hΩconn : IsConnected Ω := isConnected_holeFilledDomain hUopen hp₀
  have hΩcompact : IsCompact (closure Ω) :=
    isCompact_closure_holeFilledDomain (p₀ := p₀) hUopen hUV hVopen hVcompact
  have hfront : (frontier Ω).Nonempty :=
    frontier_nonempty_of_isCompact_closure ⟨p₀, hUsubΩ hp₀⟩ hΩcompact
  -- Pick a chart radius around `p₀` whose closed disk lies in `U`.
  obtain ⟨ρ, hρpos, hρclosed, hρsub⟩ :=
    exists_perronRadius_disk_subset p₀ U hUopen hp₀
  let r₀ : ℝ := ρ / 2
  have hr₀pos : 0 < r₀ := half_pos hρpos
  have hr₀ρ : r₀ < ρ := half_lt_self hρpos
  have hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target :=
    (Metric.closedBall_subset_closedBall hr₀ρ.le).trans hρclosed
  have hclD₀ : closure (perronChartDisk p₀ r₀) ⊆ Ω := by
    refine (closure_chartDisk_subset_chartDisk hr₀pos hr₀ρ hρclosed).trans ?_
    exact hρsub.trans hUsubΩ
  let r₁ : ℝ := r₀ / 3
  let r₂ : ℝ := 2 * r₀ / 3
  have hr₁ : 0 < r₁ := by dsimp [r₁]; positivity
  have hr₁₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith [hr₀pos]
  have hr₂₀ : r₂ < r₀ := by dsimp [r₁, r₂]; linarith [hr₀pos]
  have hr₁₀ : r₁ < r₀ := lt_trans hr₁₂ hr₂₀
  -- Barriers at every frontier point, disjoint from the full pole chart disk.
  let S : Set X := closure (perronChartDisk p₀ r₀)
  have hSclosed : IsClosed S := isClosed_closure
  have hSsubΩ : S ⊆ Ω := hclD₀
  have hdisj : ∀ q ∈ frontier Ω, q ∉ S := by
    intro q' hq' hqS
    have hq'not : q' ∉ Ω := by
      have h := hq'
      rw [hΩopen.frontier_eq] at h
      exact h.2
    exact hq'not (hSsubΩ hqS)
  have hbarriers : ∀ q ∈ frontier Ω,
      ∃ B : FrontierBarrier Ω q,
        (∀ p ∈ perronChartDisk p₀ r₀, p ∉ B.nhd) ∧
        p₀ ∉ closure B.nhd := by
    intro q hq
    obtain ⟨B, hBdisjS⟩ :=
      frontierBarrier_disjoint_of_chartDiskFamily hvalid hnotan hconn hp₀ hfin
        hSclosed hdisj q hq
    have hBdisj : ∀ p ∈ perronChartDisk p₀ r₀, p ∉ B.nhd := by
      intro p hp hpB
      exact hBdisjS p hpB (subset_closure hp)
    have hp₀not : p₀ ∉ closure B.nhd := by
      intro hpcl
      obtain ⟨x, hxB, hxP⟩ :=
        mem_closure_iff.mp hpcl (perronChartDisk p₀ r₀)
          (isOpen_perronChartDisk p₀ r₀) (center_mem_perronChartDisk hr₀pos)
      exact hBdisj x hxB hxP
    exact ⟨B, hBdisj, hp₀not⟩
  -- Gluing at an arbitrary frontier point.
  obtain ⟨q, hq⟩ := hfront
  obtain ⟨B, hBdisj_r₀, _hp₀not⟩ := hbarriers q hq
  have hB_disj_r₂ : ∀ p ∈ perronChartDisk p₀ r₂, p ∉ B.nhd := by
    intro p hp hpB
    exact hBdisj_r₀ p (perronChartDisk_mono hr₂₀.le hp) hpB
  have hD₀ : perronChartDisk p₀ r₀ ⊆ Ω := subset_closure.trans hclD₀
  have haway : GreenFamilyPoleAwayBound Ω p₀ r₀ r₁ :=
    greenFamilyPoleAwayBound_of_perronFamilyWithBound_of_barrier
      hΩopen hΩconn hr₁ hr₁₂ hr₂₀ hclosed₀ hclD₀ hq B hB_disj_r₂
  exact ⟨r₀, hr₀pos, r₁, hr₁, r₂, hr₁₂, hr₂₀, hclosed₀, haway, hbarriers⟩

/-- **Green-family pole bound with uniform away-from-pole estimate on a finite chart-disk
stage.**  Extracts the pole-away part of `chartDiskFamily_barriers_and_poleAway`. -/
theorem greenFamilyPoleAwayBound_of_chartDiskFamily
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    [NoncompactSpace X]
    {s : Finset (X × ℝ)} {p₀ : X}
    (hvalid : IsProperChartDiskFamily s)
    (hnotan : ChartDiskFamilyNoTangent s)
    (hconn : IsPreconnected (chartDiskFamilySet s))
    (hp₀ : p₀ ∈ chartDiskFamilySet s) :
    ∃ r₀ > 0, ∃ r₁ > 0, r₁ < r₀ ∧
      GreenFamilyPoleAwayBound (holeFilledDomain (chartDiskFamilySet s) p₀) p₀ r₀ r₁ := by
  obtain ⟨r₀, hr₀, r₁, hr₁, _r₂, hr₁₂, hr₂₀, _hclosed, haway, _hbarriers⟩ :=
    chartDiskFamily_barriers_and_poleAway hvalid hnotan hconn hp₀
  exact ⟨r₀, hr₀, r₁, hr₁, lt_trans hr₁₂ hr₂₀, haway⟩

/-- **Barrier decay on a single finite chart-disk stage.**  On
`Ω = holeFilledDomain (chartDiskFamilySet s) p₀` the Green function tends to `0` at every
frontier point, for a single chart radius `r₀` at the pole. -/
theorem tendsto_greenFunction_zero_of_chartDiskFamily
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    [NoncompactSpace X]
    {s : Finset (X × ℝ)} {p₀ : X}
    (hvalid : IsProperChartDiskFamily s)
    (hnotan : ChartDiskFamilyNoTangent s)
    (hconn : IsPreconnected (chartDiskFamilySet s))
    (hp₀ : p₀ ∈ chartDiskFamilySet s) :
    ∃ r₀ > 0, ∀ q ∈ frontier (holeFilledDomain (chartDiskFamilySet s) p₀),
      Tendsto (fun p => greenFunction (holeFilledDomain (chartDiskFamilySet s) p₀)
        p₀ r₀ p) (𝓝[holeFilledDomain (chartDiskFamilySet s) p₀] q) (𝓝 0) := by
  classical
  set U : Set X := chartDiskFamilySet s with hUdef
  set Ω : Set X := holeFilledDomain U p₀ with hΩdef
  obtain ⟨r₀, hr₀, r₁, hr₁, r₂, hr₁₂, hr₂₀, _hclosed, haway, hbarriers⟩ :=
    chartDiskFamily_barriers_and_poleAway hvalid hnotan hconn hp₀
  obtain ⟨u₀, hu₀, _C, _hpole, K, hK⟩ := haway
  have hUopen : IsOpen U := isOpen_chartDiskFamilySet s
  obtain ⟨V, hVopen, hUV, hVcompact⟩ := exists_collar_of_chartDiskFamily hvalid
  have hfin : (unboundedComplementaryComponents U).Finite :=
    finite_unboundedComplementaryComponents (U := U) (V := V)
      ⟨p₀, hp₀⟩ hUV hVopen hVcompact
  have hΩopen : IsOpen Ω := isOpen_holeFilledDomain hfin
  have hr₁₀ : r₁ < r₀ := lt_trans hr₁₂ hr₂₀
  refine ⟨r₀, hr₀, ?_⟩
  intro q hq
  obtain ⟨B, hBdisj_r₀, hp₀not⟩ := hbarriers q hq
  have hKbound : ∃ u ∈ GreenFamily Ω p₀ r₀, ∃ K' : ℝ,
      ∀ p ∈ B.nhd ∩ Ω, -K' ≤ u p := by
    refine ⟨u₀, hu₀, K, ?_⟩
    intro p hp
    have hpnotD₁ : p ∉ perronChartDisk p₀ r₁ := by
      intro hpD₁
      exact hBdisj_r₀ p (perronChartDisk_mono hr₁₀.le hpD₁) hp.1
    exact hK p ⟨hp.2, hpnotD₁⟩
  exact tendsto_greenFunction_zero_of_frontier_barrier_of_lowerBound
    hΩopen hq B hp₀not hBdisj_r₀ hKbound

/-- The logarithmic-lower-pole-bound form of
`greenFamilyPoleAwayBound_of_chartDiskFamily`. -/
theorem greenFamilyLowerPoleBound_of_chartDiskFamily
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    [NoncompactSpace X]
    {s : Finset (X × ℝ)} {p₀ : X}
    (hvalid : IsProperChartDiskFamily s)
    (hnotan : ChartDiskFamilyNoTangent s)
    (hconn : IsPreconnected (chartDiskFamilySet s))
    (hp₀ : p₀ ∈ chartDiskFamilySet s) :
    ∃ r₀ > 0,
      GreenFamilyLowerPoleBound (holeFilledDomain (chartDiskFamilySet s) p₀) p₀ r₀ := by
  obtain ⟨r₀, hr₀, _r₁, _hr₁, _hr₁₀, haway⟩ :=
    greenFamilyPoleAwayBound_of_chartDiskFamily hvalid hnotan hconn hp₀
  obtain ⟨u, hu, C, hpole, _haway⟩ := haway
  exact ⟨r₀, hr₀, ⟨u, hu, C, hpole⟩⟩


/-- A nested sequence of finite tangent-free chart-disk stages whose hole-filled
domains form an exhaustion.  Such a sequence is constructed unconditionally from a
countable chart-disk cover in `exists_chartDiskExhaustionData`. -/
structure ChartDiskExhaustionData (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    (p₀ : X) where
  s : ℕ → Finset (X × ℝ)
  valid : ∀ n, IsProperChartDiskFamily (s n)
  noTangent : ∀ n, ChartDiskFamilyNoTangent (s n)
  preconnected : ∀ n, IsPreconnected (chartDiskFamilySet (s n))
  mem_zero : p₀ ∈ chartDiskFamilySet (s 0)
  closure_Ω_subset_succ : ∀ n,
    closure (holeFilledDomain (chartDiskFamilySet (s n)) p₀) ⊆
      chartDiskFamilySet (s (n + 1))
  iUnion_eq : (⋃ n, chartDiskFamilySet (s n)) = Set.univ

namespace ChartDiskExhaustionData

section Basic
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {p₀ : X}

/-- The finite chart-disk union at stage `n`. -/
def U (E : ChartDiskExhaustionData X p₀) (n : ℕ) : Set X :=
  chartDiskFamilySet (E.s n)

/-- The hole-filled domain at stage `n`. -/
def Ω (E : ChartDiskExhaustionData X p₀) (n : ℕ) : Set X :=
  holeFilledDomain (E.U n) p₀

lemma mem_U (E : ChartDiskExhaustionData X p₀) : ∀ n, p₀ ∈ E.U n := by
  intro n
  induction n with
  | zero => exact E.mem_zero
  | succ n ih =>
      have hΩmem : p₀ ∈ holeFilledDomain (E.U n) p₀ :=
        chartDiskFamilySet_subset_holeFilledDomain_of_preconnected
          (E.preconnected n) ih ih
      exact E.closure_Ω_subset_succ n (subset_closure hΩmem)

lemma U_open (E : ChartDiskExhaustionData X p₀) (n : ℕ) : IsOpen (E.U n) :=
  isOpen_chartDiskFamilySet (E.s n)

lemma U_subset_Ω (E : ChartDiskExhaustionData X p₀) (n : ℕ) : E.U n ⊆ E.Ω n :=
  chartDiskFamilySet_subset_holeFilledDomain_of_preconnected
    (E.preconnected n) (E.mem_U n)

lemma Ω_connected (E : ChartDiskExhaustionData X p₀) (n : ℕ) : IsConnected (E.Ω n) :=
  isConnected_holeFilledDomain (E.U_open n) (E.mem_U n)

lemma closure_Ω_subset_Ω_succ (E : ChartDiskExhaustionData X p₀) (n : ℕ) :
    closure (E.Ω n) ⊆ E.Ω (n + 1) :=
  (E.closure_Ω_subset_succ n).trans (E.U_subset_Ω (n + 1))

lemma Ω_subset_succ (E : ChartDiskExhaustionData X p₀) (n : ℕ) :
    E.Ω n ⊆ E.Ω (n + 1) :=
  subset_closure.trans (E.closure_Ω_subset_Ω_succ n)

lemma iUnion_Ω_eq (E : ChartDiskExhaustionData X p₀) :
    (⋃ n, E.Ω n) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  have hxU : x ∈ ⋃ n, E.U n := by
    have hx' : x ∈ ⋃ n, chartDiskFamilySet (E.s n) := by
      rw [E.iUnion_eq]
      trivial
    simpa [U] using hx'
  rcases Set.mem_iUnion.mp hxU with ⟨n, hn⟩
  exact Set.mem_iUnion.mpr ⟨n, E.U_subset_Ω n hn⟩

end Basic

section Collar
variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] {p₀ : X}

lemma exists_collar (E : ChartDiskExhaustionData X p₀) (n : ℕ) :
    ∃ V : Set X, IsOpen V ∧ closure (E.U n) ⊆ V ∧ IsCompact (closure V) :=
  exists_collar_of_chartDiskFamily (E.valid n)

end Collar

section Geometry
variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [PreconnectedSpace X] [LocallyConnectedSpace X] [NoncompactSpace X] {p₀ : X}

lemma finite_unbounded (E : ChartDiskExhaustionData X p₀) (n : ℕ) :
    (unboundedComplementaryComponents (E.U n)).Finite := by
  obtain ⟨V, hVopen, hUV, hVcompact⟩ := E.exists_collar n
  exact finite_unboundedComplementaryComponents (U := E.U n) (V := V)
    ⟨p₀, E.mem_U n⟩ hUV hVopen hVcompact

lemma Ω_open (E : ChartDiskExhaustionData X p₀) (n : ℕ) : IsOpen (E.Ω n) :=
  isOpen_holeFilledDomain (E.finite_unbounded n)

lemma Ω_compact (E : ChartDiskExhaustionData X p₀) (n : ℕ) :
    IsCompact (closure (E.Ω n)) := by
  obtain ⟨V, hVopen, hUV, hVcompact⟩ := E.exists_collar n
  exact isCompact_closure_holeFilledDomain (p₀ := p₀)
    (E.U_open n) hUV hVopen hVcompact

end Geometry

section Analytic
variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X] [LocallyConnectedSpace X]
  [NoncompactSpace X] {p₀ : X}

/-- Stage-level frontier barriers and Green-family pole/away bound. -/
theorem stage_barriers_and_poleAway (E : ChartDiskExhaustionData X p₀) (n : ℕ) :
    ∃ r₀ > 0, ∃ r₁ > 0, ∃ r₂, r₁ < r₂ ∧ r₂ < r₀ ∧
      (Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
        (extChartAt 𝓘(ℂ) p₀).target) ∧
      GreenFamilyPoleAwayBound (E.Ω n) p₀ r₀ r₁ ∧
      (∀ q ∈ frontier (E.Ω n),
        ∃ B : FrontierBarrier (E.Ω n) q,
          (∀ p ∈ perronChartDisk p₀ r₀, p ∉ B.nhd) ∧
          p₀ ∉ closure B.nhd) :=
  chartDiskFamily_barriers_and_poleAway (E.valid n) (E.noTangent n)
    (E.preconnected n) (E.mem_U n)

/-- Stage-level barrier decay of the Green function. -/
theorem stage_tendsto_greenFunction_zero (E : ChartDiskExhaustionData X p₀) (n : ℕ) :
    ∃ r₀ > 0, ∀ q ∈ frontier (E.Ω n),
      Tendsto (fun p => greenFunction (E.Ω n) p₀ r₀ p)
        (𝓝[E.Ω n] q) (𝓝 0) :=
  tendsto_greenFunction_zero_of_chartDiskFamily (E.valid n) (E.noTangent n)
    (E.preconnected n) (E.mem_U n)

end Analytic

end ChartDiskExhaustionData


/-- Existence of a nested finite tangent-free chart-disk exhaustion from a countable
chart-disk cover of a connected noncompact complex curve. -/
theorem exists_chartDiskExhaustionData
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    [NoncompactSpace X] [SecondCountableTopology X] (p₀ : X) :
    Nonempty (ChartDiskExhaustionData X p₀) := by
  classical
  have hLoc : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace ℂ X
  have hConn : ConnectedSpace X :=
    { toPreconnectedSpace := inferInstance, toNonempty := ⟨p₀⟩ }
  have hPath : PathConnectedSpace X :=
    PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨ι, hιcount, D, hDopen, hDdisk, hDcover⟩ :=
    RiemannSurface.UniversalCoverConstruction.exists_countable_chartDisk_cover (X := X)
  have hιcount' : Countable ι := hιcount
  choose c rad hradpos hradclosed hDeq using hDdisk
  have hDperron : ∀ i, D i = perronChartDisk (c i) (rad i) := by
    intro i
    rw [hDeq i]
    rfl
  have hcover : ∀ x, ∃ i, x ∈ perronChartDisk (c i) (rad i) := by
    intro x
    obtain ⟨i, hi⟩ := hDcover x
    refine ⟨i, ?_⟩
    rwa [hDperron i] at hi
  have hnonempty_ι : Nonempty ι := by
    obtain ⟨i, _hi⟩ := hcover p₀
    exact ⟨i⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  -- Base stage: one small disk around `p₀`.
  obtain ⟨ρ, hρpos, hρclosed, _hρsub⟩ :=
    exists_perronRadius_disk_subset p₀ Set.univ isOpen_univ (Set.mem_univ p₀)
  let s0 : Finset (X × ℝ) := (∅ : Finset (X × ℝ)).cons (p₀, ρ) (by simp)
  have hvalid0 : IsProperChartDiskFamily s0 := by
    intro i hi
    rw [Finset.mem_cons] at hi
    rcases hi with rfl | hmem
    · exact ⟨hρpos, hρclosed⟩
    · simp at hmem
  have hs0set : chartDiskFamilySet s0 = perronChartDisk p₀ ρ := by
    ext x
    rw [mem_chartDiskFamilySet]
    constructor
    · rintro ⟨i, hi, hx⟩
      rw [Finset.mem_cons] at hi
      rcases hi with rfl | hmem
      · exact hx
      · simp at hmem
    · intro hx
      exact ⟨(p₀, ρ), Finset.mem_cons.mpr (Or.inl rfl), hx⟩
  have hnotan0 : ChartDiskFamilyNoTangent s0 := by
    intro i hi j hj hij q hq
    rw [Finset.mem_cons] at hi hj
    rcases hi with rfl | hi0
    · rcases hj with rfl | hj0
      · exact (hij rfl).elim
      · simp at hj0
    · simp at hi0
  have hpre0 : IsPreconnected (chartDiskFamilySet s0) := by
    rw [hs0set]
    exact isPreconnected_chartDisk hρpos hρclosed
  have hmem0 : p₀ ∈ chartDiskFamilySet s0 := by
    rw [hs0set]
    exact center_mem_perronChartDisk hρpos
  let E0 : ChartDiskStage X p₀ := ⟨s0, hvalid0, hnotan0, hpre0, hmem0⟩
  let step : ℕ → ChartDiskStage X p₀ → ChartDiskStage X p₀ := fun n E =>
    Classical.choose (E.exists_step c rad e hradpos hradclosed hcover n)
  have step_spec : ∀ (n : ℕ) (E : ChartDiskStage X p₀),
      chartDiskFamilySet E.s ⊆ chartDiskFamilySet (step n E).s ∧
      (∀ k ≤ n, perronChartDisk (c (e k))
        (rad (e k) * (1 - 1 / ((n : ℝ) + 2))) ⊆
          chartDiskFamilySet (step n E).s) ∧
      closure (holeFilledDomain (chartDiskFamilySet E.s) p₀) ⊆
        chartDiskFamilySet (step n E).s :=
    fun n E => Classical.choose_spec (E.exists_step c rad e hradpos hradclosed hcover n)
  let seq : ℕ → ChartDiskStage X p₀ := Nat.rec E0 (fun n Eprev => step n Eprev)
  refine ⟨{
    s := fun n => (seq n).s
    valid := fun n => (seq n).valid
    noTangent := fun n => (seq n).noTangent
    preconnected := fun n => (seq n).preconnected
    mem_zero := (seq 0).mem_p₀
    closure_Ω_subset_succ := by
      intro n
      exact (step_spec n (seq n)).2.2
    iUnion_eq := by
      ext x
      constructor
      · intro _hx
        exact Set.mem_univ x
      · intro _hx
        obtain ⟨i, hxP⟩ := hcover x
        obtain ⟨k, hk⟩ := he i
        have hmem := hxP
        have hball := Metric.mem_ball.mp hmem.2
        rw [dist_eq_norm] at hball
        let d : ℝ := ‖extChartAt 𝓘(ℂ) (c i) x -
          extChartAt 𝓘(ℂ) (c i) (c i)‖
        have hd_lt : d < rad i := hball
        have hradpos_i : 0 < rad i := hradpos i
        have hgap_pos : 0 < (rad i - d) / rad i :=
          div_pos (sub_pos.mpr hd_lt) hradpos_i
        obtain ⟨N, hNgt⟩ := exists_nat_gt (1 / ((rad i - d) / rad i))
        have hNposR : (0 : ℝ) < (N : ℝ) := by
          have hpos : 0 < 1 / ((rad i - d) / rad i) :=
            one_div_pos.mpr hgap_pos
          exact lt_trans hpos hNgt
        have hNpos : 0 < N := by exact_mod_cast hNposR
        have hN_mul : (1 : ℝ) < (N : ℝ) * ((rad i - d) / rad i) := by
          have := (div_lt_iff₀ hgap_pos).mp hNgt
          simpa [mul_comm] using this
        have h1N_lt_gap : 1 / (N : ℝ) < (rad i - d) / rad i := by
          rw [div_lt_iff₀ hNposR]
          linarith [hN_mul]
        let n : ℕ := max N k
        have hk_le : k ≤ n := le_max_right N k
        have hN_le_n : (N : ℝ) ≤ (n : ℝ) + 2 := by
          have hNle : (N : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast le_max_left N k
          linarith
        have h1n2_le : 1 / ((n : ℝ) + 2) ≤ 1 / (N : ℝ) :=
          one_div_le_one_div_of_le hNposR hN_le_n
        have h1n2_lt_gap : 1 / ((n : ℝ) + 2) < (rad i - d) / rad i :=
          lt_of_le_of_lt h1n2_le h1N_lt_gap
        have hmain : d < rad i * (1 - 1 / ((n : ℝ) + 2)) := by
          have hmul := mul_lt_mul_of_pos_left h1n2_lt_gap hradpos_i
          have hcancel : rad i * ((rad i - d) / rad i) = rad i - d := by
            field_simp [hradpos_i.ne']
          rw [hcancel] at hmul
          have hring : rad i * (1 - 1 / ((n : ℝ) + 2)) =
              rad i - rad i * (1 / ((n : ℝ) + 2)) := by ring
          linarith
        have hxPstage : x ∈ perronChartDisk (c i)
            (rad i * (1 - 1 / ((n : ℝ) + 2))) := by
          refine ⟨hmem.1, ?_⟩
          change extChartAt 𝓘(ℂ) (c i) x ∈
            Metric.ball (extChartAt 𝓘(ℂ) (c i) (c i))
              (rad i * (1 - 1 / ((n : ℝ) + 2)))
          rw [Metric.mem_ball, dist_eq_norm]
          exact hmain
        have hprefix := (step_spec n (seq n)).2.1 k hk_le
        rw [hk] at hprefix
        exact Set.mem_iUnion.mpr ⟨n + 1, hprefix hxPstage⟩
  }⟩


/-- A chosen exhaustion data sequence obtained from `exists_chartDiskExhaustionData`. -/
noncomputable def chartDiskExhaustionData
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    [NoncompactSpace X] [SecondCountableTopology X] (p₀ : X) :
    ChartDiskExhaustionData X p₀ :=
  Classical.choice (exists_chartDiskExhaustionData p₀)

/-- Unconditional exhaustion summary: nested open connected relatively compact
hole-filled domains covering the manifold, with stage-wise barrier decay of the Green
function.  Stage-wise barriers and uniform pole-away bounds are available separately as
`ChartDiskExhaustionData.stage_barriers_and_poleAway`. -/
theorem exists_exhaustion_domains_and_stage_decay
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    [NoncompactSpace X] [SecondCountableTopology X] (p₀ : X) :
    ∃ E : ChartDiskExhaustionData X p₀,
      (∀ n, IsOpen (E.Ω n) ∧ IsConnected (E.Ω n) ∧
        IsCompact (closure (E.Ω n))) ∧
      (∀ n, closure (E.Ω n) ⊆ E.Ω (n + 1)) ∧
      (⋃ n, E.Ω n) = Set.univ ∧
      (∀ n, ∃ r₀ > 0, ∀ q ∈ frontier (E.Ω n),
        Tendsto (fun p => greenFunction (E.Ω n) p₀ r₀ p)
          (𝓝[E.Ω n] q) (𝓝 0)) := by
  obtain ⟨E⟩ := exists_chartDiskExhaustionData (X := X) p₀
  refine ⟨E, ?_, E.closure_Ω_subset_Ω_succ, E.iUnion_Ω_eq,
    E.stage_tendsto_greenFunction_zero⟩
  intro n
  exact ⟨E.Ω_open n, E.Ω_connected n, E.Ω_compact n⟩

end RiemannSurface

/-
# Separation by a regular level circle

This module develops the geometric separation step around an embedded regular level
circle of the Green function.  The main input is the good-cell one-crossing
obstruction of `LevelSetParity.lean`.  Here we supply the geometric hypotheses:

* a strengthened grid refinement that additionally makes every cell touching the
  bottom side of the homotopy square good;
* the bottom-edge membership `eastRowEdges n 0 ⊆ badBoundaryEdges`; and
* the top-side avoidance coming from a path which stays away from the middle collar
  band.

The resulting theorem says that in a simply connected ambient surface there is no
path in the complement of the level circle between the two endpoints of a vertical
collar segment.
-/
module

public import Reserve.RiemannSurface.LevelSetParity

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Topology Manifold ContDiff InnerProductSpace

namespace RiemannSurface

/-- Strengthened collar-grid refinement: every cell meeting the middle collar band is
good with small oscillation, and every cell touching the bottom side of the square is
good. -/
theorem exists_grid_fine_collar_hbottom
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {H : UnitSquare → X} (hH : Continuous H)
    (hbottom : ∀ p : UnitSquare, (p.2 : ℝ) = 0 →
      H p ∈ halfArcCollarRange C s0 Pmin Γ hΓmem) :
    ∃ n : ℕ,
      (∀ c : GridCell n,
        (∃ p ∈ cellSet n c, H p ∈ halfArcCollarMid C s0 Pmin Γ hΓmem
            hΓcont hΓinj hΓopen) →
          IsGoodCell H (halfArcCollarRange C s0 Pmin Γ hΓmem) n c ∧
          (∀ p ∈ cellSet n c, ∀ q ∈ cellSet n c,
            ∀ hp hq, |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
                ⟨H p, hp⟩ -
              halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
                ⟨H q, hq⟩| < halfArcCollarEta C s0 / 8)) ∧
      (∀ c : GridCell n,
        (∃ p ∈ cellSet n c, (p.2 : ℝ) = 0) →
          IsGoodCell H (halfArcCollarRange C s0 Pmin Γ hΓmem) n c) := by
  classical
  let η : ℝ := halfArcCollarEta C s0
  have hηpos : 0 < η := halfArcCollarEta_pos C s0
  let U0 : Set X := halfArcCollarRange C s0 Pmin Γ hΓmem
  have hU0open : IsOpen U0 := by
    exact (halfArcCollarMap_isOpenEmbedding C s0 Pmin Γ hΓmem
      hΓcont hΓinj hΓopen).isOpen_range
  let S : ↥U0 → ℝ :=
    halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
  have hScont : Continuous S :=
    continuous_halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
  have hosc : ∀ x : ↥U0, ∃ V : Set X, IsOpen V ∧ V ⊆ U0 ∧ x.1 ∈ V ∧
      ∀ a b : ↥U0, a.1 ∈ V → b.1 ∈ V → |S a - S b| < η / 8 := by
    intro x
    have h16 : 0 < η / 16 := by linarith
    have hev : ∀ᶠ y : ↥U0 in 𝓝 x, |S y - S x| < η / 16 := by
      have hball : Metric.ball (S x) (η / 16) ∈ 𝓝 (S x) :=
        Metric.ball_mem_nhds (S x) h16
      filter_upwards [hScont.continuousAt (x := x).eventually hball] with y hy
      simpa [Metric.mem_ball, Real.dist_eq] using hy
    have hnhds : {y : ↥U0 | |S y - S x| < η / 16} ∈ 𝓝 x := hev
    rcases (mem_nhds_subtype U0 x _).mp hnhds with ⟨W, hWnhds, hWsub⟩
    rcases _root_.mem_nhds_iff.mp hWnhds with ⟨W0, hW0sub, hW0open, hxW0⟩
    refine ⟨W0 ∩ U0, hW0open.inter hU0open, Set.inter_subset_right,
      ⟨hxW0, x.2⟩, ?_⟩
    intro a b ha hb
    have haW : a.1 ∈ W := hW0sub ha.1
    have hbW : b.1 ∈ W := hW0sub hb.1
    have haD : |S a - S x| < η / 16 := hWsub haW
    have hbD : |S b - S x| < η / 16 := hWsub hbW
    have htri : |S a - S b| ≤ |S a - S x| + |S x - S b| := by
      have h1 : S a - S b = (S a - S x) + (S x - S b) := by ring
      rw [h1]
      exact abs_add_le _ _
    have hxb : |S x - S b| = |S b - S x| := abs_sub_comm _ _
    linarith
  let Vbase : ↥U0 → Set X := fun x => Classical.choose (hosc x)
  have hVbase : ∀ x : ↥U0, IsOpen (Vbase x) ∧ Vbase x ⊆ U0 ∧ x.1 ∈ Vbase x ∧
      ∀ a b : ↥U0, a.1 ∈ Vbase x → b.1 ∈ Vbase x → |S a - S b| < η / 8 :=
    fun x => Classical.choose_spec (hosc x)
  let mid : Set X := halfArcCollarMid C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
  have hmidClosed : IsClosed mid :=
    isClosed_halfArcCollarMid C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
  have hmidU : mid ⊆ U0 := by
    intro x hx
    rcases hx with ⟨p, rfl⟩
    refine ⟨(p.1, ⟨p.2.1, by
      have hη := halfArcCollarEta_pos C s0
      have hp := p.2.2
      constructor <;> linarith [hp.1, hp.2]⟩), rfl⟩
  let B0 : Set UnitSquare := {p | (p.2 : ℝ) = 0}
  have hB0closed : IsClosed B0 := by
    have hcont2 : Continuous (fun p : UnitSquare => (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact isClosed_eq hcont2 continuous_const
  have hB0compact : IsCompact B0 :=
    isCompact_univ.of_isClosed_subset hB0closed (Set.subset_univ _)
  let K : Set X := mid ∪ H '' B0
  have hKclosed : IsClosed K :=
    hmidClosed.union (hB0compact.image hH).isClosed
  have hKU : K ⊆ U0 := by
    intro x hx
    rcases hx with hxmid | ⟨p, hpB0, rfl⟩
    · exact hmidU hxmid
    · exact hbottom p hpB0
  have hU0K : U0ᶜ ⊆ Kᶜ := by
    intro x hxU hxK
    exact hxU (hKU hxK)
  have hcover : Set.range H ⊆ (⋃ x : ↥U0, Vbase x) ∪ Kᶜ := by
    intro y hy
    by_cases hyU : y ∈ U0
    · left
      exact Set.mem_iUnion.mpr ⟨⟨y, hyU⟩, (hVbase ⟨y, hyU⟩).2.2.1⟩
    · right
      exact hU0K hyU
  have hdisj : Disjoint K Kᶜ := disjoint_compl_right
  obtain ⟨n, hn⟩ := exists_grid_fine_of_open_cover
    (U := Vbase) (fun x => (hVbase x).1) hKclosed.isOpen_compl hH hcover hdisj
  refine ⟨n, ?_, ?_⟩
  · intro c hmidc
    have hcK : ∃ p ∈ cellSet n c, H p ∈ K := by
      rcases hmidc with ⟨p, hp, hpmid⟩
      exact ⟨p, hp, Or.inl hpmid⟩
    rcases hn c hcK with ⟨x, hxmem⟩
    have hgood : IsGoodCell H U0 n c := by
      intro p hp
      exact (hVbase x).2.1 (hxmem p hp)
    refine ⟨hgood, ?_⟩
    intro p hp q hq hpU hqU
    have hoscx := (hVbase x).2.2.2
      ⟨H p, (hVbase x).2.1 (hxmem p hp)⟩
      ⟨H q, (hVbase x).2.1 (hxmem q hq)⟩ (hxmem p hp) (hxmem q hq)
    have hp_eq : (⟨H p, hpU⟩ : ↥U0) = ⟨H p, (hVbase x).2.1 (hxmem p hp)⟩ :=
      Subtype.ext rfl
    have hq_eq : (⟨H q, hqU⟩ : ↥U0) = ⟨H q, (hVbase x).2.1 (hxmem q hq)⟩ :=
      Subtype.ext rfl
    change |S ⟨H p, hpU⟩ - S ⟨H q, hqU⟩| < η / 8
    rw [hp_eq, hq_eq]
    exact hoscx
  · intro c hbottomc
    rcases hbottomc with ⟨p, hp, hp2⟩
    have hcK : ∃ p ∈ cellSet n c, H p ∈ K :=
      ⟨p, hp, Or.inr ⟨p, hp2, rfl⟩⟩
    rcases hn c hcK with ⟨x, hxmem⟩
    intro q hq
    exact (hVbase x).2.1 (hxmem q hq)

/-- Every bottom grid edge belongs to the boundary of the good cell set, because the
unique bottom-row cell containing it is good. -/
theorem eastRowEdges_subset_badBoundaryEdges_of_bottom_good
    {X : Type*} [TopologicalSpace X] {H : UnitSquare → X} {X0 : Set X} {n : ℕ}
    (hbottom : ∀ c : GridCell n,
      (∃ p ∈ cellSet n c, (p.2 : ℝ) = 0) →
        IsGoodCell H X0 n c) :
    eastRowEdges n 0 ⊆ badBoundaryEdges n (goodCellSet H X0 n) := by
  classical
  intro e he
  simp only [eastRowEdges, Finset.mem_image, Finset.mem_univ, true_and] at he
  rcases he with ⟨i, rfl⟩
  let c : GridCell n := (i, 0)
  have heCell : GridEdge.east i 0 ∈ cellEdges n c := by
    simp [c, cellEdges]
  have hcGood : c ∈ goodCellSet H X0 n := by
    rw [mem_goodCellSet]
    apply hbottom c
    refine ⟨gridEdgePath (GridEdge.east i 0) 0, ?_, ?_⟩
    · exact gridEdgePath_mem_cellSet_of_mem heCell 0
    · rw [gridEdgePath_east_apply]
      simpa using congrArg (fun t : unitInterval => (t : ℝ)) (gridCoord_zero n)
  rw [badBoundaryEdges, Finset.mem_filter]
  constructor
  · rw [badEdges]
    exact Finset.mem_biUnion.mpr ⟨c, hcGood, heCell⟩
  · intro hrev
    rw [badEdges] at hrev
    rcases Finset.mem_biUnion.mp hrev with ⟨c', _hc', hc'mem⟩
    have hmem : GridEdge.west i 0 ∈ cellEdges n c' := by
      simpa [GridEdge.reverse] using hc'mem
    simp [cellEdges] at hmem
    exact Fin.succ_ne_zero c'.2 hmem.2.symm

/-- Top-side avoidance in terms of the target path: if the target path stays strictly
outside the middle collar band whenever it lies in the collar range, then the geometric
hypothesis of the homotopy obstruction holds for every good-cell refinement. -/
lemma hgeoTop_of_target_avoid
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {x₀ x₁ : X}
    {p₀ p₁ : Path x₀ x₁}
    (F : Path.Homotopy p₀ p₁) {n : ℕ}
    (havoid : ∀ (i : Fin (n + 1)) (t : unitInterval)
      (h : p₁ (unitIntervalPath (gridCoord n i.succ) (gridCoord n i.castSucc) t) ∈
        halfArcCollarRange C s0 Pmin Γ hΓmem),
      halfArcCollarEta C s0 / 4 <
        |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          ⟨p₁ (unitIntervalPath (gridCoord n i.succ) (gridCoord n i.castSucc) t), h⟩|) :
    ∀ i : Fin (n + 1),
      GridEdge.west i (Fin.last (n + 1)) ∈ badBoundaryEdges n (goodCellSet
        (pathHomotopySquareMap F)
        (halfArcCollarRange C s0 Pmin Γ hΓmem) n) →
      ∃ (hU : ∀ t : unitInterval,
        p₁ (unitIntervalPath (gridCoord n i.succ) (gridCoord n i.castSucc) t) ∈
          halfArcCollarRange C s0 Pmin Γ hΓmem),
        ∀ t : unitInterval,
          halfArcCollarEta C s0 / 4 <
            |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
              ⟨p₁ (unitIntervalPath (gridCoord n i.succ) (gridCoord n i.castSucc) t),
                hU t⟩| := by
  intro i hi
  let H := pathHomotopySquareMap F
  let B := goodCellSet H (halfArcCollarRange C s0 Pmin Γ hΓmem) n
  let e : GridEdge n := GridEdge.west i (Fin.last (n + 1))
  have heBad : e ∈ badEdges n B := (Finset.mem_filter.mp hi).1
  rw [badEdges] at heBad
  rcases Finset.mem_biUnion.mp heBad with ⟨c, hcGood, heCell⟩
  have hc : IsGoodCell H (halfArcCollarRange C s0 Pmin Γ hΓmem) n c :=
    (mem_goodCellSet H _ n c).mp hcGood
  have hU : ∀ t : unitInterval,
      p₁ (unitIntervalPath (gridCoord n i.succ) (gridCoord n i.castSucc) t) ∈
        halfArcCollarRange C s0 Pmin Γ hΓmem := by
    intro t
    rw [← pathHomotopySquareMap_edgePath_top F i t]
    exact hc _ (gridEdgePath_mem_cellSet_of_mem heCell t)
  refine ⟨hU, ?_⟩
  intro t
  exact havoid i t (hU t)



section CollarClamp

/-- Piecewise-linear normal-coordinate clamp: the sign is unchanged and the magnitude is
at least `θ`; outside `|s| ≤ θ` it is the identity. -/
def collarClamp (θ s : ℝ) : ℝ :=
  if |s| ≤ θ then (if 0 < s then θ else -θ) else s

lemma collarClamp_eq_self_of_lt {θ s : ℝ} (h : θ < |s|) :
    collarClamp θ s = s := by
  unfold collarClamp
  rw [ite_eq_right (not_le.mpr h)]

lemma collarClamp_abs_ge (θ s : ℝ) : θ ≤ |collarClamp θ s| := by
  unfold collarClamp
  by_cases hle : |s| ≤ θ
  · by_cases hpos : 0 < s
    · rw [ite_eq_left hle, ite_eq_left hpos]
      exact le_abs_self θ
    · rw [ite_eq_left hle, ite_eq_right hpos]
      simpa using le_abs_self θ
  · rw [ite_eq_right hle]
    exact le_of_lt (not_le.mp hle)

lemma collarClamp_eq_max_of_pos {θ s : ℝ} (hs : 0 < s) :
    collarClamp θ s = max s θ := by
  unfold collarClamp
  by_cases hle : |s| ≤ θ
  · have hsle : s ≤ θ := le_trans (le_abs_self s) hle
    rw [ite_eq_left hle, ite_eq_left hs, max_eq_right hsle]
  · have hlt : θ < s := by
      have h := not_le.mp hle
      rwa [abs_of_pos hs] at h
    rw [ite_eq_right hle, max_eq_left hlt.le]

lemma collarClamp_eq_min_of_neg {θ s : ℝ} (hs : s < 0) :
    collarClamp θ s = min s (-θ) := by
  unfold collarClamp
  by_cases hle : |s| ≤ θ
  · have hge : -θ ≤ s := (abs_le.mp hle).1
    rw [ite_eq_left hle, ite_eq_right (not_lt.mpr hs.le), min_eq_right hge]
  · have hlt : s < -θ := by
      have h := not_le.mp hle
      rw [abs_of_neg hs] at h
      linarith
    rw [ite_eq_right hle, min_eq_left hlt.le]

lemma abs_collarClamp_lt {θ η s : ℝ} (hθ : 0 < θ) (hθη : θ < η)
    (hs : |s| < η) : |collarClamp θ s| < η := by
  unfold collarClamp
  by_cases hle : |s| ≤ θ
  · by_cases hpos : 0 < s
    · rw [ite_eq_left hle, ite_eq_left hpos]
      rw [abs_of_pos hθ]
      exact hθη
    · rw [ite_eq_left hle, ite_eq_right hpos]
      rw [abs_neg, abs_of_pos hθ]
      exact hθη
  · rw [ite_eq_right hle]
    exact hs

lemma collarClamp_ne_zero {θ s : ℝ} (hθ : 0 < θ) :
    collarClamp θ s ≠ 0 := by
  have h := collarClamp_abs_ge θ s
  intro hz
  rw [hz, abs_zero] at h
  linarith

lemma continuousOn_collarClamp (θ : ℝ) :
    ContinuousOn (collarClamp θ) {s : ℝ | s ≠ 0} := by
  have hpos : ContinuousOn (collarClamp θ) (Set.Ioi 0) := by
    have hcont : ContinuousOn (fun s : ℝ => max s θ) (Set.Ioi 0) :=
      (continuous_id.max continuous_const).continuousOn
    exact hcont.congr (fun s hs => collarClamp_eq_max_of_pos hs)
  have hneg : ContinuousOn (collarClamp θ) (Set.Iio 0) := by
    have hcont : ContinuousOn (fun s : ℝ => min s (-θ)) (Set.Iio 0) :=
      (continuous_id.min continuous_const).continuousOn
    exact hcont.congr (fun s hs => collarClamp_eq_min_of_neg hs)
  have hunion : ContinuousOn (collarClamp θ) (Set.Ioi 0 ∪ Set.Iio 0) :=
    hpos.union_of_isOpen hneg isOpen_Ioi isOpen_Iio
  have hset : {s : ℝ | s ≠ 0} = Set.Ioi 0 ∪ Set.Iio 0 := by
    ext s
    constructor
    · intro hs
      rcases lt_or_gt_of_ne hs with h | h
      · exact Or.inr h
      · exact Or.inl h
    · rintro (h | h)
      · exact ne_of_gt h
      · exact ne_of_lt h
  simpa [hset] using hunion

/-- A point of the closed interval `[-θ,θ]` with `θ < η` has absolute value below `η`. -/
lemma abs_lt_of_mem_Icc_neg {θ η x : ℝ} (hθη : θ < η)
    (hx : x ∈ Set.Icc (-θ) θ) : |x| < η :=
  abs_lt.mpr ⟨lt_of_lt_of_le (neg_lt_neg hθη) hx.1, lt_of_le_of_lt hx.2 hθη⟩

/-- The closed collar band `{|s| ≤ θ}` around a level circle. -/
noncomputable def halfArcCollarClosedBand
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (θ : ℝ) (hθη : θ < halfArcCollarEta C s0) : Set X :=
  Set.range (fun p : AddCircle Pmin × Set.Icc (-θ) θ =>
    halfArcCollarMap C s0 Pmin Γ hΓmem
      (p.1, ⟨p.2.1, abs_lt.mp (abs_lt_of_mem_Icc_neg hθη p.2.2)⟩))

lemma continuous_halfArcCollarClosedBandMap
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (hΓcont : Continuous Γ) (θ : ℝ) (hθη : θ < halfArcCollarEta C s0) :
    Continuous (fun p : AddCircle Pmin × Set.Icc (-θ) θ =>
      halfArcCollarMap C s0 Pmin Γ hΓmem
        (p.1, ⟨p.2.1, abs_lt.mp (abs_lt_of_mem_Icc_neg hθη p.2.2)⟩)) := by
  have hpair : Continuous (fun p : AddCircle Pmin × Set.Icc (-θ) θ =>
      (p.1, (⟨p.2.1, abs_lt.mp (abs_lt_of_mem_Icc_neg hθη p.2.2)⟩ :
          Set.Ioo (-(halfArcCollarEta C s0)) (halfArcCollarEta C s0)))) := by
    apply Continuous.prodMk continuous_fst
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_snd
  exact (continuous_halfArcCollarMap C s0 Pmin Γ hΓmem hΓcont).comp hpair

lemma isClosed_halfArcCollarClosedBand
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (θ : ℝ) (hθη : θ < halfArcCollarEta C s0) :
    IsClosed (halfArcCollarClosedBand C s0 Pmin Γ hΓmem θ hθη) := by
  rw [halfArcCollarClosedBand]
  exact (isCompact_range
    (continuous_halfArcCollarClosedBandMap C s0 Pmin Γ hΓmem hΓcont θ hθη)).isClosed

lemma mem_halfArcCollarClosedBand_iff
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    (θ : ℝ) (hθη : θ < halfArcCollarEta C s0) (x : X) :
    x ∈ halfArcCollarClosedBand C s0 Pmin Γ hΓmem θ hθη ↔
      ∃ hx : x ∈ halfArcCollarRange C s0 Pmin Γ hΓmem,
        |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hx⟩| ≤ θ := by
  constructor
  · rintro ⟨p, hp⟩
    let q : AddCircle Pmin × Set.Ioo (-(halfArcCollarEta C s0)) (halfArcCollarEta C s0) :=
      (p.1, ⟨p.2.1, abs_lt.mp (abs_lt_of_mem_Icc_neg hθη p.2.2)⟩)
    have hmapq : halfArcCollarMap C s0 Pmin Γ hΓmem q = x := by
      simpa [halfArcCollarClosedBand, q] using hp
    have hx : x ∈ halfArcCollarRange C s0 Pmin Γ hΓmem := ⟨q, hmapq⟩
    refine ⟨hx, ?_⟩
    have hEq : (⟨x, hx⟩ : Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem)) =
        ⟨halfArcCollarMap C s0 Pmin Γ hΓmem q, ⟨q, rfl⟩⟩ :=
      Subtype.ext hmapq.symm
    rw [hEq, halfArcCollarS_map C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen q]
    exact abs_le.mpr p.2.2
  · rintro ⟨hx, hle⟩
    let p := halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hx⟩
    have hpS : p.2.1 =
        halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hx⟩ := rfl
    have habs : |p.2.1| ≤ θ := by rw [hpS]; exact hle
    let q : AddCircle Pmin × Set.Icc (-θ) θ := (p.1, ⟨p.2.1, abs_le.mp habs⟩)
    refine ⟨q, ?_⟩
    have hmap : halfArcCollarMap C s0 Pmin Γ hΓmem
        (q.1, ⟨q.2.1, abs_lt.mp (abs_lt_of_mem_Icc_neg hθη q.2.2)⟩) = x := by
      exact halfArcCollarMap_coord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hx⟩
    simpa [halfArcCollarClosedBand, q] using hmap

lemma range_subset_halfArcCollarRange
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε}) :
    Set.range Γ ⊆ halfArcCollarRange C s0 Pmin Γ hΓmem := by
  rintro _ ⟨z, rfl⟩
  have hη := halfArcCollarEta_pos C s0
  refine ⟨(z, ⟨0, abs_lt.mp (by simpa using hη)⟩), ?_⟩
  exact halfArcCollarMap_zero C s0 Pmin Γ hΓmem hη z

/-- The clamp map on the collar range: it clamps the signed collar coordinate away from
zero by `θ` and is the identity outside the collar range. -/
noncomputable def collarClampMap
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    (θ : ℝ) (hθ : 0 < θ) (hθη : θ < halfArcCollarEta C s0) (x : X) : X := by
  classical
  exact if hx : x ∈ halfArcCollarRange C s0 Pmin Γ hΓmem then
    let p := halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hx⟩
    halfArcCollarMap C s0 Pmin Γ hΓmem
      (p.1, ⟨collarClamp θ p.2.1,
        abs_lt.mp (abs_collarClamp_lt hθ hθη (abs_lt.mpr p.2.2))⟩)
  else x

lemma collarClampMap_not_mem_range
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {θ : ℝ} (hθ : 0 < θ) (hθη : θ < halfArcCollarEta C s0)
    {x : X} (hx : x ∉ Set.range Γ) :
    collarClampMap C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen θ hθ hθη x ∉
      Set.range Γ := by
  by_cases hU : x ∈ halfArcCollarRange C s0 Pmin Γ hΓmem
  · intro hfr
    let p := halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hU⟩
    have hfx_eq : collarClampMap C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen θ hθ hθη x =
        halfArcCollarMap C s0 Pmin Γ hΓmem
          (p.1, ⟨collarClamp θ p.2.1,
            abs_lt.mp (abs_collarClamp_lt hθ hθη (abs_lt.mpr p.2.2))⟩) := by
      rw [collarClampMap, dite_eq_left hU]
    have hfrU : collarClampMap C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen θ hθ hθη x ∈
        halfArcCollarRange C s0 Pmin Γ hΓmem := by
      rw [hfx_eq]
      exact ⟨_, rfl⟩
    have hSzero := (halfArcCollarS_eq_zero_iff C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      ⟨collarClampMap C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen θ hθ hθη x, hfrU⟩).mpr hfr
    have hSmap := halfArcCollarS_map C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      (p.1, ⟨collarClamp θ p.2.1,
        abs_lt.mp (abs_collarClamp_lt hθ hθη (abs_lt.mpr p.2.2))⟩)
    have hEq : (⟨collarClampMap C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen θ hθ hθη x, hfrU⟩ :
        Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem)) =
        ⟨halfArcCollarMap C s0 Pmin Γ hΓmem
            (p.1, ⟨collarClamp θ p.2.1,
              abs_lt.mp (abs_collarClamp_lt hθ hθη (abs_lt.mpr p.2.2))⟩), ⟨_, rfl⟩⟩ := by
      apply Subtype.ext
      exact hfx_eq
    have hval : collarClamp θ p.2.1 = 0 := by
      rw [hEq, hSmap] at hSzero
      exact hSzero
    exact collarClamp_ne_zero hθ hval
  · have hfx : collarClampMap C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen θ hθ hθη x = x := by
      rw [collarClampMap, dite_eq_right hU]
    intro hfr
    exact hx (hfx ▸ hfr)

lemma collarClampMap_abs_ge
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {θ : ℝ} (hθ : 0 < θ) (hθη : θ < halfArcCollarEta C s0) (x : X)
    (hx : collarClampMap C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen θ hθ hθη x ∈
      halfArcCollarRange C s0 Pmin Γ hΓmem) :
    θ ≤ |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      ⟨collarClampMap C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen θ hθ hθη x, hx⟩| := by
  by_cases hU : x ∈ halfArcCollarRange C s0 Pmin Γ hΓmem
  · let p := halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hU⟩
    have hfx_eq : collarClampMap C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen θ hθ hθη x =
        halfArcCollarMap C s0 Pmin Γ hΓmem
          (p.1, ⟨collarClamp θ p.2.1,
            abs_lt.mp (abs_collarClamp_lt hθ hθη (abs_lt.mpr p.2.2))⟩) := by
      rw [collarClampMap, dite_eq_left hU]
    let q : AddCircle Pmin × Set.Ioo (-(halfArcCollarEta C s0)) (halfArcCollarEta C s0) :=
      (p.1, ⟨collarClamp θ p.2.1,
        abs_lt.mp (abs_collarClamp_lt hθ hθη (abs_lt.mpr p.2.2))⟩)
    have hEq : (⟨collarClampMap C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen θ hθ hθη x, hx⟩ :
        Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem)) =
        ⟨halfArcCollarMap C s0 Pmin Γ hΓmem q, ⟨q, rfl⟩⟩ := by
      apply Subtype.ext
      exact hfx_eq
    rw [hEq, halfArcCollarS_map C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen q]
    exact collarClamp_abs_ge θ p.2.1
  · exfalso
    have hfx : collarClampMap C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen θ hθ hθη x = x := by
      rw [collarClampMap, dite_eq_right hU]
    exact hU (hfx ▸ hx)

lemma collarClampMap_eq_self_of_abs_gt
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {θ : ℝ} (hθ : 0 < θ) (hθη : θ < halfArcCollarEta C s0)
    {x : X} (hx : x ∈ halfArcCollarRange C s0 Pmin Γ hΓmem)
    (hgt : θ < |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hx⟩|) :
    collarClampMap C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen θ hθ hθη x = x := by
  let p := halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hx⟩
  have hpS : p.2.1 = halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hx⟩ := rfl
  have hclamp : collarClamp θ p.2.1 = p.2.1 := by
    rw [collarClamp_eq_self_of_lt]
    simpa [hpS] using hgt
  have hfx : collarClampMap C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen θ hθ hθη x =
      halfArcCollarMap C s0 Pmin Γ hΓmem
        (p.1, ⟨collarClamp θ p.2.1,
          abs_lt.mp (abs_collarClamp_lt hθ hθη (abs_lt.mpr p.2.2))⟩) := by
    rw [collarClampMap, dite_eq_left hx]
  have hq : (⟨collarClamp θ p.2.1,
      abs_lt.mp (abs_collarClamp_lt hθ hθη (abs_lt.mpr p.2.2))⟩ :
      Set.Ioo (-(halfArcCollarEta C s0)) (halfArcCollarEta C s0)) = p.2 :=
    Subtype.ext hclamp
  rw [hfx, hq]
  exact halfArcCollarMap_coord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hx⟩

lemma collarClampMap_negPoint
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {θ : ℝ} (hθ : 0 < θ) (hθη : θ < halfArcCollarEta C s0)
    (hθhalf : θ < halfArcCollarEta C s0 / 2) (z : AddCircle Pmin) :
    collarClampMap C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen θ hθ hθη
      (halfArcCollarNegPoint C s0 Pmin Γ hΓmem z) =
    halfArcCollarNegPoint C s0 Pmin Γ hΓmem z := by
  refine collarClampMap_eq_self_of_abs_gt C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
    hθ hθη (halfArcCollarNegPoint_mem C s0 Pmin Γ hΓmem z) ?_
  rw [halfArcCollarNegPoint_S C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen z]
  rw [abs_neg, abs_of_pos (by have := halfArcCollarEta_pos C s0; linarith)]
  linarith

lemma collarClampMap_posPoint
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {θ : ℝ} (hθ : 0 < θ) (hθη : θ < halfArcCollarEta C s0)
    (hθhalf : θ < halfArcCollarEta C s0 / 2) (z : AddCircle Pmin) :
    collarClampMap C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen θ hθ hθη
      (halfArcCollarPosPoint C s0 Pmin Γ hΓmem z) =
    halfArcCollarPosPoint C s0 Pmin Γ hΓmem z := by
  refine collarClampMap_eq_self_of_abs_gt C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
    hθ hθη (halfArcCollarPosPoint_mem C s0 Pmin Γ hΓmem z) ?_
  rw [halfArcCollarPosPoint_S C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen z]
  rw [abs_of_pos (by have := halfArcCollarEta_pos C s0; linarith)]
  linarith

end CollarClamp


lemma range_subset_halfArcCollarClosedBand
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    (θ : ℝ) (hθ : 0 < θ) (hθη : θ < halfArcCollarEta C s0) :
    Set.range Γ ⊆ halfArcCollarClosedBand C s0 Pmin Γ hΓmem θ hθη := by
  intro x hxr
  have hxU := range_subset_halfArcCollarRange C s0 Pmin Γ hΓmem hxr
  refine (mem_halfArcCollarClosedBand_iff C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
    θ hθη x).mpr ⟨hxU, ?_⟩
  rw [(halfArcCollarS_eq_zero_iff C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
    ⟨x, hxU⟩).mpr hxr]
  simpa using le_of_lt hθ

lemma collarClampMap_eq_self_of_not_mem_closedBand
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {θ : ℝ} (hθ : 0 < θ) (hθη : θ < halfArcCollarEta C s0) (x : X)
    (hx : x ∉ halfArcCollarClosedBand C s0 Pmin Γ hΓmem θ hθη) :
    collarClampMap C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen θ hθ hθη x = x := by
  by_cases hU : x ∈ halfArcCollarRange C s0 Pmin Γ hΓmem
  · have hgt : θ < |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hU⟩| := by
      have hiff := mem_halfArcCollarClosedBand_iff C s0 Pmin Γ hΓmem
        hΓcont hΓinj hΓopen θ hθη x
      have hn : ¬ |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          ⟨x, hU⟩| ≤ θ := fun hle => hx (hiff.mpr ⟨hU, hle⟩)
      exact lt_of_not_ge hn
    exact collarClampMap_eq_self_of_abs_gt C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      hθ hθη hU hgt
  · rw [collarClampMap, dite_eq_right hU]

lemma continuousOn_collarClampMap_compl_range
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {θ : ℝ} (hθ : 0 < θ) (hθη : θ < halfArcCollarEta C s0) :
    ContinuousOn (collarClampMap C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen θ hθ hθη)
      (Set.range Γ)ᶜ := by
  classical
  let η : ℝ := halfArcCollarEta C s0
  let U0 : Set X := halfArcCollarRange C s0 Pmin Γ hΓmem
  let f : X → X := collarClampMap C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen θ hθ hθη
  let band : Set X := halfArcCollarClosedBand C s0 Pmin Γ hΓmem θ hθη
  have hbandClosed : IsClosed band :=
    isClosed_halfArcCollarClosedBand C s0 Pmin Γ hΓmem hΓcont θ hθη
  have hrangeClosed : IsClosed (Set.range Γ) := (isCompact_range hΓcont).isClosed
  have hU0open : IsOpen U0 :=
    (halfArcCollarMap_isOpenEmbedding C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen).isOpen_range
  let V : Set X := U0 ∩ (Set.range Γ)ᶜ
  have hVopen : IsOpen V := hU0open.inter hrangeClosed.isOpen_compl
  have hWopen : IsOpen bandᶜ := hbandClosed.isOpen_compl
  have hWcont : ContinuousOn f bandᶜ := by
    have hid : ContinuousOn (fun x : X => x) bandᶜ := continuous_id.continuousOn
    refine hid.congr ?_
    intro x hx
    exact collarClampMap_eq_self_of_not_mem_closedBand C s0 Pmin Γ hΓmem
      hΓcont hΓinj hΓopen hθ hθη x hx
  have hVcont : ContinuousOn f V := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun x : V => f x.1)
    have hcoord_cont : Continuous
        (halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen) :=
      (halfArcCollarHomeomorph C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen).symm.continuous
    have htoU : Continuous (fun x : V => (⟨x.1, x.2.1⟩ : ↥U0)) :=
      (continuous_subtype_val).subtype_mk (fun x => x.2.1)
    have hcoordV : Continuous (fun x : V =>
        halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          ⟨x.1, x.2.1⟩) := hcoord_cont.comp htoU
    let Wsub : Type :=
      {p : AddCircle Pmin × Set.Ioo (-η) η // p.2.1 ≠ 0}
    have hnonzero : ∀ x : V,
        (halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          ⟨x.1, x.2.1⟩).2.1 ≠ 0 := by
      intro x h0
      have hS : halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          ⟨x.1, x.2.1⟩ = 0 := h0
      exact x.2.2 ((halfArcCollarS_eq_zero_iff C s0 Pmin Γ hΓmem
        hΓcont hΓinj hΓopen ⟨x.1, x.2.1⟩).mp hS)
    have htoW : Continuous (fun x : V =>
        (⟨halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          ⟨x.1, x.2.1⟩, hnonzero x⟩ : Wsub)) :=
      hcoordV.subtype_mk hnonzero
    have hvalR : Continuous (fun p : Wsub => (p.1.2.1 : ℝ)) := by
      have h1 : Continuous (fun p : Wsub => p.1) := continuous_subtype_val
      have h2 : Continuous (fun p : Wsub => p.1.2) :=
        continuous_snd.comp h1
      exact continuous_subtype_val.comp h2
    have hclampScalar : Continuous (fun p : Wsub => collarClamp θ (p.1.2.1 : ℝ)) :=
      (continuousOn_collarClamp θ).comp_continuous hvalR (fun p => p.2)
    have hsecond : Continuous (fun p : Wsub =>
        (⟨collarClamp θ (p.1.2.1 : ℝ),
          abs_lt.mp (abs_collarClamp_lt hθ hθη (abs_lt.mpr p.1.2.2))⟩ :
          Set.Ioo (-η) η)) :=
      hclampScalar.subtype_mk (fun p =>
        abs_lt.mp (abs_collarClamp_lt hθ hθη (abs_lt.mpr p.1.2.2)))
    have hfst : Continuous (fun p : Wsub => p.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have hclampW : Continuous (fun p : Wsub =>
        (p.1.1, (⟨collarClamp θ (p.1.2.1 : ℝ),
          abs_lt.mp (abs_collarClamp_lt hθ hθη (abs_lt.mpr p.1.2.2))⟩ :
          Set.Ioo (-η) η))) :=
      hfst.prodMk hsecond
    have hMapCont : Continuous (fun p : Wsub =>
        halfArcCollarMap C s0 Pmin Γ hΓmem
          (p.1.1, (⟨collarClamp θ (p.1.2.1 : ℝ),
            abs_lt.mp (abs_collarClamp_lt hθ hθη (abs_lt.mpr p.1.2.2))⟩ :
            Set.Ioo (-η) η))) :=
      (continuous_halfArcCollarMap C s0 Pmin Γ hΓmem hΓcont).comp hclampW
    have hcomp : Continuous ((fun p : Wsub =>
        halfArcCollarMap C s0 Pmin Γ hΓmem
          (p.1.1, (⟨collarClamp θ (p.1.2.1 : ℝ),
            abs_lt.mp (abs_collarClamp_lt hθ hθη (abs_lt.mpr p.1.2.2))⟩ :
            Set.Ioo (-η) η))) ∘
        (fun x : V => (⟨halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          ⟨x.1, x.2.1⟩, hnonzero x⟩ : Wsub))) := hMapCont.comp htoW
    refine hcomp.congr ?_
    intro x
    have hfx : f x.1 = halfArcCollarMap C s0 Pmin Γ hΓmem
        ((halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
            ⟨x.1, x.2.1⟩).1,
          ⟨collarClamp θ (halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
              ⟨x.1, x.2.1⟩).2.1,
            abs_lt.mp (abs_collarClamp_lt hθ hθη
              (abs_lt.mpr (halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
                ⟨x.1, x.2.1⟩).2.2))⟩) := by
      change collarClampMap C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen θ hθ hθη x.1 = _
      rw [collarClampMap, dite_eq_left x.2.1]
    exact hfx.symm
  have hset : V ∪ bandᶜ = (Set.range Γ)ᶜ := by
    ext x
    constructor
    · rintro (⟨_hxV, hxnc⟩ | hxW)
      · exact hxnc
      · intro hxr
        exact hxW (range_subset_halfArcCollarClosedBand C s0 Pmin Γ hΓmem
          hΓcont hΓinj hΓopen θ hθ hθη hxr)
    · intro hxnc
      by_cases hxU : x ∈ U0
      · exact Or.inl ⟨hxU, hxnc⟩
      · right
        intro hxband
        rcases (mem_halfArcCollarClosedBand_iff C s0 Pmin Γ hΓmem
          hΓcont hΓinj hΓopen θ hθη x).mp hxband with ⟨hxU', _⟩
        exact hxU hxU'
  have hunion : ContinuousOn f (V ∪ bandᶜ) :=
    hVcont.union_of_isOpen hWcont hVopen hWopen
  simpa [f, hset] using hunion

/-- Every point of a vertical collar segment lies in the collar range. -/
lemma halfArcCollarVerticalPoint_mem_range
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (z : AddCircle Pmin) (t : unitInterval) :
    halfArcCollarVerticalPoint C s0 Pmin Γ hΓmem z t ∈
      halfArcCollarRange C s0 Pmin Γ hΓmem :=
  ⟨_, rfl⟩

/-- No path homotopic to a vertical collar segment can avoid the middle collar band. -/
theorem false_of_homotopy_to_target_avoiding_mid
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    (z : AddCircle Pmin)
    {p₁ : Path (halfArcCollarNegPoint C s0 Pmin Γ hΓmem z)
      (halfArcCollarPosPoint C s0 Pmin Γ hΓmem z)}
    (F : Path.Homotopy (halfArcCollarVerticalPath C s0 Pmin Γ hΓmem hΓcont z) p₁)
    (havoid : ∀ (t : unitInterval)
      (h : p₁ t ∈ halfArcCollarRange C s0 Pmin Γ hΓmem),
      halfArcCollarEta C s0 / 4 <
        |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          ⟨p₁ t, h⟩|) : False := by
  classical
  have hH : Continuous (pathHomotopySquareMap F) := continuous_pathHomotopySquareMap F
  let H : UnitSquare → X := pathHomotopySquareMap F
  let p₀ : Path (halfArcCollarNegPoint C s0 Pmin Γ hΓmem z)
      (halfArcCollarPosPoint C s0 Pmin Γ hΓmem z) :=
    halfArcCollarVerticalPath C s0 Pmin Γ hΓmem hΓcont z
  have hbottom : ∀ p : UnitSquare, (p.2 : ℝ) = 0 →
      H p ∈ halfArcCollarRange C s0 Pmin Γ hΓmem := by
    intro p hp2
    rcases p with ⟨x, y⟩
    have hy : y = (0 : unitInterval) := Subtype.ext hp2
    subst hy
    change pathHomotopySquareMap F (x, 0) ∈ halfArcCollarRange C s0 Pmin Γ hΓmem
    rw [pathHomotopySquareMap_bottom]
    exact halfArcCollarVerticalPoint_mem_range C s0 Pmin Γ hΓmem z x
  obtain ⟨n, hgrid, hbottomGood⟩ :=
    exists_grid_fine_collar_hbottom C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen hH hbottom
  have hbot : eastRowEdges n 0 ⊆ badBoundaryEdges n (goodCellSet
      (pathHomotopySquareMap F)
      (halfArcCollarRange C s0 Pmin Γ hΓmem) n) :=
    eastRowEdges_subset_badBoundaryEdges_of_bottom_good hbottomGood
  have hgeoTop : ∀ i : Fin (n + 1),
      GridEdge.west i (Fin.last (n + 1)) ∈ badBoundaryEdges n (goodCellSet
        (pathHomotopySquareMap F)
        (halfArcCollarRange C s0 Pmin Γ hΓmem) n) →
      ∃ (hU : ∀ t : unitInterval,
        p₁ (unitIntervalPath (gridCoord n i.succ) (gridCoord n i.castSucc) t) ∈
          halfArcCollarRange C s0 Pmin Γ hΓmem),
        ∀ t : unitInterval,
          halfArcCollarEta C s0 / 4 <
            |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
              ⟨p₁ (unitIntervalPath (gridCoord n i.succ) (gridCoord n i.castSucc) t),
                hU t⟩| :=
    hgeoTop_of_target_avoid C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      (F := F) (n := n) (fun i t h => havoid _ h)
  refine pathHomotopySquareMap_goodCell_obstruction C s0 Pmin Γ hΓmem hΓcont hΓinj
    hΓopen z F (n := n) (fun c hc => (hgrid c hc).1) hbot hgeoTop


/-- In a simply connected surface there is no path in the complement of an embedded
regular level circle joining the two endpoints of a vertical collar segment over a
fixed circle point. -/
theorem false_of_path_avoiding_levelCircle
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [SimplyConnectedSpace X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    (z : AddCircle Pmin)
    (γ : Path (halfArcCollarNegPoint C s0 Pmin Γ hΓmem z)
      (halfArcCollarPosPoint C s0 Pmin Γ hΓmem z))
    (hγ : ∀ t : unitInterval, γ t ∉ Set.range Γ) : False := by
  let η : ℝ := halfArcCollarEta C s0
  have hη : 0 < η := halfArcCollarEta_pos C s0
  let θ : ℝ := η / 3
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθη : θ < η := by dsimp [θ]; linarith
  have hθhalf : θ < η / 2 := by dsimp [θ]; linarith
  let f : X → X := collarClampMap C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen θ hθ hθη
  have hfcont : ContinuousOn f (Set.range Γ)ᶜ :=
    continuousOn_collarClampMap_compl_range C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      hθ hθη
  have hcomp : Continuous (fun t : unitInterval => f (γ t)) :=
    hfcont.comp_continuous γ.continuous (fun t => hγ t)
  have hneg : f (halfArcCollarNegPoint C s0 Pmin Γ hΓmem z) =
      halfArcCollarNegPoint C s0 Pmin Γ hΓmem z := by
    dsimp [f]
    exact collarClampMap_negPoint C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      hθ hθη hθhalf z
  have hpos : f (halfArcCollarPosPoint C s0 Pmin Γ hΓmem z) =
      halfArcCollarPosPoint C s0 Pmin Γ hΓmem z := by
    dsimp [f]
    exact collarClampMap_posPoint C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      hθ hθη hθhalf z
  let γ' : Path (halfArcCollarNegPoint C s0 Pmin Γ hΓmem z)
      (halfArcCollarPosPoint C s0 Pmin Γ hΓmem z) :=
    { toFun := fun t => f (γ t)
      continuous_toFun := hcomp
      source' := by
        rw [γ.source]
        exact hneg
      target' := by
        rw [γ.target]
        exact hpos }
  have havoid : ∀ (t : unitInterval)
      (h : γ' t ∈ halfArcCollarRange C s0 Pmin Γ hΓmem),
      halfArcCollarEta C s0 / 4 <
        |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨γ' t, h⟩| := by
    intro t h
    have hge := collarClampMap_abs_ge C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      hθ hθη (γ t) h
    have hθgt : halfArcCollarEta C s0 / 4 < θ := by dsimp [θ]; linarith
    exact lt_of_lt_of_le hθgt hge
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic
    (halfArcCollarVerticalPath C s0 Pmin Γ hΓmem hΓcont z) γ'
  exact false_of_homotopy_to_target_avoiding_mid C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
    z F havoid

/-- The two endpoints of a vertical collar segment lie in different path components of
the complement of the embedded level circle. -/
theorem not_joinedIn_compl_range_collar_ends
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [SimplyConnectedSpace X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    (z : AddCircle Pmin) :
    ¬ JoinedIn (Set.range Γ)ᶜ
      (halfArcCollarNegPoint C s0 Pmin Γ hΓmem z)
      (halfArcCollarPosPoint C s0 Pmin Γ hΓmem z) := by
  rintro ⟨γ, hγ⟩
  exact false_of_path_avoiding_levelCircle C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
    z γ hγ


end RiemannSurface

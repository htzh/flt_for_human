/-
# Elementary grid parity identities for the regular-level separation layer

This module records the orientation- and concatenation-invariance of the rectilinear
ray-crossing parity from `GridFactorization.lean`.  These are the discrete parity
identities available for the planar separation argument; no general Jordan theorem or
triangulation package is used.
-/
module

public import Reserve.RiemannSurface.GridFactorization
public import Reserve.RiemannSurface.LevelSetTopology

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Topology Manifold ContDiff InnerProductSpace

namespace RiemannSurface

/-- Reversing an oriented grid edge does not change its ray-crossing weight. -/
lemma edgeRayCrossing_reverse {n : ℕ} (c : GridCell n) (e : GridEdge n) :
    edgeRayCrossing c e.reverse = edgeRayCrossing c e := by
  cases e <;> simp [edgeRayCrossing]

/-- Reversing all edges of a walk does not change its ray-crossing parity. -/
lemma rayCrossingZMod_map_reverse {n : ℕ} (l : List (GridEdge n)) (c : GridCell n) :
    rayCrossingZMod (l.map GridEdge.reverse) c = rayCrossingZMod l c := by
  unfold rayCrossingZMod
  rw [List.map_map]
  simp only [Function.comp_def]
  have hfun : (fun e : GridEdge n => edgeRayCrossing c (GridEdge.reverse e)) =
      edgeRayCrossing c := by
    funext e
    exact edgeRayCrossing_reverse c e
  rw [hfun]

/-- Reversing all edges of a walk does not change the ray-crossing interior. -/
lemma rayCrossingInterior_map_reverse {n : ℕ} (l : List (GridEdge n)) :
    rayCrossingInterior (l.map GridEdge.reverse) = rayCrossingInterior l := by
  ext c
  simp [rayCrossingInterior, rayCrossingZMod_map_reverse]

/-- Ray-crossing parity is additive under concatenation of edge lists. -/
lemma rayCrossingZMod_append {n : ℕ} (l₁ l₂ : List (GridEdge n)) (c : GridCell n) :
    rayCrossingZMod (l₁ ++ l₂) c = rayCrossingZMod l₁ c + rayCrossingZMod l₂ c := by
  simp [rayCrossingZMod, List.map_append, List.sum_append]

/-- The optional ray-crossing parity is additive under concatenation. -/
lemma optParity_append {n : ℕ} (l₁ l₂ : List (GridEdge n)) (o : Option (GridCell n)) :
    optParity (l₁ ++ l₂) o = optParity l₁ o + optParity l₂ o := by
  cases o with
  | none => simp [optParity]
  | some c => simp [optParity, rayCrossingZMod_append]

/-- The Boolean ray-crossing parity is the exclusive-or of the parities of the two
summands under concatenation. -/
lemma rayCrossingParity_append {n : ℕ} (l₁ l₂ : List (GridEdge n)) (c : GridCell n) :
    rayCrossingParity (l₁ ++ l₂) c =
      (rayCrossingParity l₁ c != rayCrossingParity l₂ c) := by
  unfold rayCrossingParity
  rw [rayCrossingZMod_append]
  rcases zmod2_eq_zero_or_one (rayCrossingZMod l₁ c) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (rayCrossingZMod l₂ c) with h2 | h2 <;>
    simp [h1, h2]

/-- Mod-2 ray-crossing parity is unchanged by swapping the two summands of a concatenation. -/
lemma rayCrossingZMod_append_comm {n : ℕ} (l₁ l₂ : List (GridEdge n)) (c : GridCell n) :
    rayCrossingZMod (l₁ ++ l₂) c = rayCrossingZMod (l₂ ++ l₁) c := by
  rw [rayCrossingZMod_append, rayCrossingZMod_append, add_comm]

/-- The optional ray-crossing parity is unchanged by swapping concatenation summands. -/
lemma optParity_append_comm {n : ℕ} (l₁ l₂ : List (GridEdge n)) (o : Option (GridCell n)) :
    optParity (l₁ ++ l₂) o = optParity (l₂ ++ l₁) o := by
  cases o with
  | none => simp [optParity]
  | some c => simp [optParity, rayCrossingZMod_append_comm]

/-- The Boolean ray-crossing parity is unchanged by swapping concatenation summands. -/
lemma rayCrossingParity_append_comm {n : ℕ} (l₁ l₂ : List (GridEdge n))
    (c : GridCell n) :
    rayCrossingParity (l₁ ++ l₂) c = rayCrossingParity (l₂ ++ l₁) c := by
  simp [rayCrossingParity, rayCrossingZMod_append_comm]

/-- Membership in the ray-crossing interior is equivalent to parity one. -/
lemma mem_rayCrossingInterior_iff {n : ℕ} (l : List (GridEdge n)) (c : GridCell n) :
    c ∈ rayCrossingInterior l ↔ rayCrossingZMod l c = 1 := by
  simp [rayCrossingInterior]

/-- The Boolean ray-crossing parity is true exactly when the parity is one. -/
lemma rayCrossingParity_eq_true_iff {n : ℕ} (l : List (GridEdge n)) (c : GridCell n) :
    rayCrossingParity l c = true ↔ rayCrossingZMod l c = 1 := by
  simp [rayCrossingParity]

/-- A path followed by its reversal has zero mod-2 ray-crossing parity in every cell. -/
lemma rayCrossingZMod_append_reverse_self {n : ℕ} (l : List (GridEdge n))
    (c : GridCell n) :
    rayCrossingZMod (l ++ l.map GridEdge.reverse) c = 0 := by
  rw [rayCrossingZMod_append, rayCrossingZMod_map_reverse]
  exact zmod2_add_self _

/-- A path followed by its reversal encloses no ray-crossing interior. -/
lemma rayCrossingInterior_append_reverse_self {n : ℕ} (l : List (GridEdge n)) :
    rayCrossingInterior (l ++ l.map GridEdge.reverse) = ∅ := by
  ext c
  simp [rayCrossingInterior, rayCrossingZMod_append_reverse_self]

/-- Mod-2 sign-change indicator of an oriented grid edge for a vertex sign assignment. -/
def edgeSignChange {n : ℕ} (σ : GridVertex n → ZMod 2) (e : GridEdge n) : ZMod 2 :=
  σ e.start + σ e.end

/-- The mod-2 number of sign changes along any closed grid walk is even. -/
lemma sum_map_edgeSignChange_closedWalk_zero {n : ℕ} {σ : GridVertex n → ZMod 2}
    {l : List (GridEdge n)} (h : IsClosedEdgeWalk l) :
    (l.map (edgeSignChange σ)).sum = 0 :=
  closedWalk_sum_endpoints_zero (P := σ) h

/-- Reversing an oriented grid edge does not change its sign-change indicator. -/
lemma edgeSignChange_reverse {n : ℕ} (σ : GridVertex n → ZMod 2) (e : GridEdge n) :
    edgeSignChange σ e.reverse = edgeSignChange σ e := by
  simp only [edgeSignChange, GridEdge.start_reverse, GridEdge.end_reverse]
  exact add_comm _ _

/-- The sum of the sign-change indicator around the four edges of a cell is zero in
`ZMod 2`. -/
lemma sum_cellEdges_edgeSignChange {n : ℕ} (σ : GridVertex n → ZMod 2)
    (c : GridCell n) :
    ∑ e ∈ cellEdges n c, edgeSignChange σ e = 0 := by
  simp [cellEdges, edgeSignChange, GridEdge.start, GridEdge.end]
  ring_nf
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp [h2]

/-- Summing an edge weight over all cell boundaries of a finite set of cells agrees with
summing over the union of their edges. -/
lemma sum_cells_eq_badEdges {n : ℕ} (w : GridEdge n → ZMod 2)
    (S : Finset (GridCell n)) :
    (∑ c ∈ S, ∑ e ∈ cellEdges n c, w e) = ∑ e ∈ badEdges n S, w e := by
  have hpair : Set.PairwiseDisjoint (↑S) (cellEdges n) := by
    intro c _ c' _ hne
    exact cellEdges_disjoint hne
  rw [badEdges]
  exact (Finset.sum_biUnion hpair).symm

/-- For an orientation-independent `ZMod 2` edge weight, the sum over all cell edges of
a finite set of cells equals the sum over its unshared boundary edges. -/
lemma sum_badEdges_eq_badBoundary {n : ℕ} (w : GridEdge n → ZMod 2)
    (hrev : ∀ e : GridEdge n, w e.reverse = w e)
    (S : Finset (GridCell n)) :
    ∑ e ∈ badEdges n S, w e = ∑ e ∈ badBoundaryEdges n S, w e := by
  classical
  let I : Finset (GridEdge n) :=
    (badEdges n S).filter (fun e => e.reverse ∈ badEdges n S)
  have hI : ∑ e ∈ I, w e = 0 := by
    refine Finset.sum_involution (s := I) (g := fun e _ => e.reverse) ?_ ?_ ?_ ?_
    · intro e he
      rw [hrev e]
      exact zmod2_add_self (w e)
    · intro e he _
      exact GridEdge.reverse_ne_self e
    · intro e he
      simp only [I, Finset.mem_filter] at he ⊢
      exact ⟨he.2, by simpa using he.1⟩
    · intro e he
      exact GridEdge.reverse_reverse e
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := badEdges n S)
    (p := fun e => e.reverse ∈ badEdges n S) (f := w)
  have hboundary : badBoundaryEdges n S =
      (badEdges n S).filter (fun e => ¬ e.reverse ∈ badEdges n S) := by
    unfold badBoundaryEdges
    rfl
  have hI' : (∑ e ∈ badEdges n S with e.reverse ∈ badEdges n S, w e) = 0 := by
    simpa [I] using hI
  rw [hboundary, ← hsplit, hI', zero_add]

/-- The total `ZMod 2` sign-change sum over the boundary of any finite cell set is zero. -/
lemma sum_badBoundaryEdges_edgeSignChange_eq_zero {n : ℕ}
    (σ : GridVertex n → ZMod 2) (S : Finset (GridCell n)) :
    ∑ e ∈ badBoundaryEdges n S, edgeSignChange σ e = 0 := by
  have hcell : (∑ c ∈ S, ∑ e ∈ cellEdges n c, edgeSignChange σ e) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro c _
    exact sum_cellEdges_edgeSignChange σ c
  rw [sum_cells_eq_badEdges, sum_badEdges_eq_badBoundary _ (edgeSignChange_reverse σ) S] at hcell
  exact hcell

/-- If all non-outer boundary edges of a finite cell set have zero sign change, then the
sign changes on the outer boundary part are even. -/
lemma even_outer_boundary_edgeSignChange {n : ℕ}
    (σ : GridVertex n → ZMod 2) (S : Finset (GridCell n))
    (hinner : ∀ e ∈ badBoundaryEdges n S, e ∉ outerEdges n →
      edgeSignChange σ e = 0) :
    ∑ e ∈ (badBoundaryEdges n S).filter (fun e => e ∈ outerEdges n),
      edgeSignChange σ e = 0 := by
  classical
  have htotal := sum_badBoundaryEdges_edgeSignChange_eq_zero σ S
  let P : GridEdge n → Prop := fun e => e ∈ outerEdges n
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := badBoundaryEdges n S) (p := P) (f := fun e => edgeSignChange σ e)
  have hnot : (∑ e ∈ badBoundaryEdges n S with ¬ P e, edgeSignChange σ e) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heB, hnotP⟩
    exact hinner e heB hnotP
  rw [hnot, add_zero] at hsplit
  rw [hsplit, htotal]

/-- The open collar range around a level circle. -/
noncomputable def halfArcCollarRange
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε}) : Set X :=
  Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem)

/-- The middle collar band `{|s| ≤ η/4}` inside the collar range. -/
noncomputable def halfArcCollarMid
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (_hΓcont : Continuous Γ) (_hΓinj : Function.Injective Γ)
    (_hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ) : Set X :=
  Set.range (fun p : AddCircle Pmin ×
      Set.Icc (-(halfArcCollarEta C s0 / 4)) (halfArcCollarEta C s0 / 4) =>
    halfArcCollarMap C s0 Pmin Γ hΓmem
      (p.1, ⟨p.2.1, by
        have hη := halfArcCollarEta_pos C s0
        have hp := p.2.2
        constructor <;> linarith [hp.1, hp.2]⟩))

/-- The closed middle-band parametrization over `[-η/4, η/4]`. -/
noncomputable def halfArcCollarMidMap
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε}) :
    AddCircle Pmin ×
      Set.Icc (-(halfArcCollarEta C s0 / 4)) (halfArcCollarEta C s0 / 4) → X :=
  fun p => halfArcCollarMap C s0 Pmin Γ hΓmem
    (p.1, ⟨p.2.1, by
      have hη := halfArcCollarEta_pos C s0
      have hp := p.2.2
      constructor <;> linarith [hp.1, hp.2]⟩)

lemma continuous_halfArcCollarMidMap
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (hΓcont : Continuous Γ) :
    Continuous (halfArcCollarMidMap C s0 Pmin Γ hΓmem) := by
  have hpair : Continuous (fun p : AddCircle Pmin ×
      Set.Icc (-(halfArcCollarEta C s0 / 4)) (halfArcCollarEta C s0 / 4) =>
      (p.1, (⟨p.2.1, by
        have hη := halfArcCollarEta_pos C s0
        have hp := p.2.2
        constructor <;> linarith [hp.1, hp.2]⟩ : Set.Ioo
          (-(halfArcCollarEta C s0)) (halfArcCollarEta C s0)))) := by
    apply Continuous.prodMk continuous_fst
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_snd
  exact (continuous_halfArcCollarMap C s0 Pmin Γ hΓmem hΓcont).comp hpair

lemma halfArcCollarMidMap_range_eq
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ) :
    Set.range (halfArcCollarMidMap C s0 Pmin Γ hΓmem) =
      halfArcCollarMid C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen := by
  rfl

lemma isClosed_halfArcCollarMid
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ) :
    IsClosed (halfArcCollarMid C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen) := by
  rw [← halfArcCollarMidMap_range_eq C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen]
  exact (isCompact_range (continuous_halfArcCollarMidMap C s0 Pmin Γ hΓmem hΓcont)).isClosed

/-- Grid refinement for the collar signed function: there is a square grid such that
every cell whose image meets the middle collar band is a good cell (maps entirely into
the collar range), and every good cell has oscillation at most `η/8` in the signed
collar coordinate. -/
theorem exists_grid_fine_collar
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {H : UnitSquare → X} (hH : Continuous H) :
    ∃ n : ℕ, ∀ c : GridCell n,
      (∃ p ∈ cellSet n c, H p ∈ halfArcCollarMid C s0 Pmin Γ hΓmem
          hΓcont hΓinj hΓopen) →
        IsGoodCell H (halfArcCollarRange C s0 Pmin Γ hΓmem) n c ∧
        (∀ p ∈ cellSet n c, ∀ q ∈ cellSet n c,
          ∀ hp hq, |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
              ⟨H p, hp⟩ -
            halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
              ⟨H q, hq⟩| < halfArcCollarEta C s0 / 8) := by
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
  have hU0mid : U0ᶜ ⊆ midᶜ := by
    intro x hxU hxmid
    exact hxU (hmidU hxmid)
  have hcover : Set.range H ⊆ (⋃ x : ↥U0, Vbase x) ∪ midᶜ := by
    intro y hy
    by_cases hyU : y ∈ U0
    · left
      exact Set.mem_iUnion.mpr ⟨⟨y, hyU⟩, (hVbase ⟨y, hyU⟩).2.2.1⟩
    · right
      exact hU0mid hyU
  have hdisj : Disjoint mid midᶜ := disjoint_compl_right
  obtain ⟨n, hn⟩ := exists_grid_fine_of_open_cover
    (U := Vbase) (fun x => (hVbase x).1) hmidClosed.isOpen_compl hH hcover hdisj
  refine ⟨n, ?_⟩
  intro c hmid
  rcases hn c hmid with ⟨x, hxmem⟩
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

/-- A continuous real function on a preconnected set which stays strictly outside the
closed interval `[-c,c]` has constant sign. -/
lemma isPreconnected_sign_constant_of_abs_gt
    {Z : Type*} [TopologicalSpace Z] {E : Set Z} {g : Z → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hE : IsPreconnected E) (hg : ContinuousOn g E)
    (hgt : ∀ z ∈ E, c < |g z|) :
    (∀ z ∈ E, c < g z) ∨ (∀ z ∈ E, g z < -c) := by
  have hImgPre : IsPreconnected (g '' E) := hE.image g hg
  have hsub : g '' E ⊆ Set.Ioi c ∪ Set.Iio (-c) := by
    rintro _ ⟨z, hz, rfl⟩
    have h := hgt z hz
    rw [lt_abs] at h
    rcases h with hpos | hneg
    · exact Or.inl hpos
    · exact Or.inr (by show g z < -c; linarith [hneg])
  have hdisj : Disjoint (Set.Ioi c) (Set.Iio (-c)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    change c < x at hx1
    change x < -c at hx2
    linarith
  rcases hImgPre.subset_or_subset isOpen_Ioi isOpen_Iio hdisj hsub with h | h
  · left
    intro z hz
    exact h ⟨z, hz, rfl⟩
  · right
    intro z hz
    exact h ⟨z, hz, rfl⟩

/-- Along a grid edge mapped into the collar range and avoiding the middle collar band,
the signed collar coordinate has constant sign. -/
lemma halfArcCollarS_sign_constant_on_edge
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {n : ℕ} (e : GridEdge n) {H : UnitSquare → X} (hH : Continuous H)
    (hU : ∀ t : unitInterval, H (gridEdgePath e t) ∈
      halfArcCollarRange C s0 Pmin Γ hΓmem)
    (havoid : ∀ t : unitInterval,
      halfArcCollarEta C s0 / 4 <
        |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          ⟨H (gridEdgePath e t), hU t⟩|) :
    (∀ t : unitInterval, halfArcCollarEta C s0 / 4 <
        halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          ⟨H (gridEdgePath e t), hU t⟩) ∨
      (∀ t : unitInterval,
        halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          ⟨H (gridEdgePath e t), hU t⟩ < -(halfArcCollarEta C s0 / 4)) := by
  let S : ↥(halfArcCollarRange C s0 Pmin Γ hΓmem) → ℝ :=
    halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
  have hScont : Continuous S :=
    continuous_halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
  let γ : unitInterval → ↥(halfArcCollarRange C s0 Pmin Γ hΓmem) :=
    fun t => ⟨H (gridEdgePath e t), hU t⟩
  have hγcont : Continuous γ := by
    apply Continuous.subtype_mk
    exact hH.comp (gridEdgePath e).continuous
  let g : unitInterval → ℝ := fun t => S (γ t)
  have hgcont : Continuous g := hScont.comp hγcont
  have hηpos : 0 < halfArcCollarEta C s0 := halfArcCollarEta_pos C s0
  have hconst := isPreconnected_sign_constant_of_abs_gt (E := Set.univ)
    (by linarith : (0 : ℝ) ≤ halfArcCollarEta C s0 / 4)
    isPreconnected_univ hgcont.continuousOn (g := g)
    (c := halfArcCollarEta C s0 / 4) (by
      intro t _
      exact havoid t)
  rcases hconst with hpos | hneg
  · left
    intro t
    exact hpos t (Set.mem_univ t)
  · right
    intro t
    exact hneg t (Set.mem_univ t)

end RiemannSurface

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

/-- The `ZMod 2` value of a Boolean vertex sign. -/
def vertexBoolSign {n : ℕ} (b : GridVertex n → Bool) : GridVertex n → ZMod 2 :=
  fun v => if b v then 1 else 0

/-- The sign-change indicator of a Bool vertex assignment on a grid edge. -/
def boolChangeZMod (b₁ b₂ : Bool) : ZMod 2 :=
  if b₁ = b₂ then 0 else 1

lemma edgeSignChange_vertexBoolSign {n : ℕ} (b : GridVertex n → Bool)
    (e : GridEdge n) :
    edgeSignChange (vertexBoolSign b) e = boolChangeZMod (b e.start) (b e.end) := by
  cases h₁ : b e.start <;> cases h₂ : b e.end <;>
    simp [edgeSignChange, vertexBoolSign, boolChangeZMod, h₁, h₂]
  exact zmod2_add_self 1

/-- Along a Boolean sequence, the mod-2 sum of changes telescopes to the change between
the endpoints. -/
lemma sum_boolChangeZMod_range (b : ℕ → Bool) (N : ℕ) :
    (∑ i ∈ Finset.range N, boolChangeZMod (b i) (b (i + 1))) =
      boolChangeZMod (b 0) (b N) := by
  induction N with
  | zero => simp [boolChangeZMod]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      cases b 0 <;> cases b N <;> cases b (N + 1) <;>
        simp [boolChangeZMod]
      all_goals try decide

/-- A list whose entries all have zero weight has zero sum. -/
lemma list_sum_map_eq_zero {α : Type*} {f : α → ZMod 2} {l : List α}
    (h : ∀ a ∈ l, f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]
      simp

/-- The bottom side of the outer boundary path, running east from `(0,0)` to
`(n+1,0)`. -/
def outerBottomPath (n : ℕ) :
    Quiver.Path ((0 : Fin (n + 2)), (0 : Fin (n + 2)))
      (Fin.last (n + 1), (0 : Fin (n + 2))) :=
  eastRowPath n 0 (n + 1) le_rfl

/-- The remaining three sides of the outer boundary path: right, top, and left,
running from `(n+1,0)` back to `(0,0)`. -/
def outerRemainderPath (n : ℕ) :
    Quiver.Path (Fin.last (n + 1), (0 : Fin (n + 2)))
      ((0 : Fin (n + 2)), (0 : Fin (n + 2))) :=
  let last : Fin (n + 2) := Fin.last (n + 1)
  ((northColumnPath n last (n + 1) le_rfl).comp
    (gridPathReverse (eastRowPath n last (n + 1) le_rfl))).comp
    (gridPathReverse (northColumnPath n 0 (n + 1) le_rfl))

/-- The oriented edge list of the bottom side of the square. -/
def outerBottomEdgesList (n : ℕ) : List (GridEdge n) :=
  qPathEdges (outerBottomPath n)

/-- The oriented edge list of the right, top, and left sides of the square. -/
def outerRemainderEdgesList (n : ℕ) : List (GridEdge n) :=
  qPathEdges (outerRemainderPath n)

lemma qPathEdges_outerPath_eq_append (n : ℕ) :
    qPathEdges (outerPath n) =
      outerBottomEdgesList n ++ outerRemainderEdgesList n := by
  simp only [outerPath, outerBottomEdgesList, outerRemainderEdgesList,
    outerBottomPath, outerRemainderPath, qPathEdges_comp, List.append_assoc]

/-- The edge list of a quiver path is an edge walk between its endpoints. -/
lemma edgeWalkFrom_qPathEdges {n : ℕ} {v w : GridVertex n}
    (p : Quiver.Path v w) : EdgeWalkFrom v (qPathEdges p) w := by
  induction p with
  | nil => simp
  | cons p e ih =>
      rw [qPathEdges_cons]
      refine edgeWalkFrom_append ih ?_
      cases e <;> simp [GridEdge.ofArrow, GridEdge.start, GridEdge.end]

lemma edgeWalkFrom_outerBottomEdgesList (n : ℕ) :
    EdgeWalkFrom ((0 : Fin (n + 2)), (0 : Fin (n + 2)))
      (outerBottomEdgesList n) (Fin.last (n + 1), (0 : Fin (n + 2))) :=
  edgeWalkFrom_qPathEdges (outerBottomPath n)

lemma isClosedEdgeWalk_qPathEdges_outerPath (n : ℕ) :
    IsClosedEdgeWalk (qPathEdges (outerPath n)) :=
  isClosedEdgeWalk_of_edgeWalkFrom (edgeWalkFrom_qPathEdges (outerPath n))

/-- Summing the sign change over the whole outer boundary gives zero when the inner
boundary edges have zero sign change and every outer edge belongs to the cell set's
unshared boundary. -/
lemma sum_outerEdges_edgeSignChange_eq_zero_of_goodCells {n : ℕ}
    (σ : GridVertex n → ZMod 2) (S : Finset (GridCell n))
    (houter : outerEdges n ⊆ badBoundaryEdges n S)
    (hinner : ∀ e ∈ badBoundaryEdges n S, e ∉ outerEdges n →
      edgeSignChange σ e = 0) :
    ∑ e ∈ outerEdges n, edgeSignChange σ e = 0 := by
  have h := even_outer_boundary_edgeSignChange σ S hinner
  have hfilter : (badBoundaryEdges n S).filter (fun e => e ∈ outerEdges n) =
      outerEdges n := by
    ext e
    constructor
    · intro he
      exact (Finset.mem_filter.mp he).2
    · intro he
      exact Finset.mem_filter.mpr ⟨houter he, he⟩
  rwa [hfilter] at h

/-- If every outer edge is an edge of a cell in `S`, then all outer edges lie in the
unshared boundary of `S`. -/
lemma outerEdges_subset_badBoundaryEdges_of_outer_cells_mem {n : ℕ}
    {S : Finset (GridCell n)}
    (h : ∀ e ∈ outerEdges n, ∃ c ∈ S, e ∈ cellEdges n c) :
    outerEdges n ⊆ badBoundaryEdges n S := by
  intro e he
  obtain ⟨c, hcS, hce⟩ := h e he
  have hbad : e ∈ badEdges n S :=
    Finset.mem_biUnion.mpr ⟨c, hcS, hce⟩
  have hrevNotAll : e.reverse ∉ allCellEdges n := by
    rw [mem_allCellEdges_iff_not_outer_reverse]
    simpa using he
  have hrevNotBad : e.reverse ∉ badEdges n S := by
    intro hmem
    unfold badEdges at hmem
    rw [Finset.mem_biUnion] at hmem
    rcases hmem with ⟨c', hc', hce'⟩
    apply hrevNotAll
    unfold allCellEdges
    exact Finset.mem_biUnion.mpr ⟨c', Finset.mem_univ c', hce'⟩
  exact Finset.mem_filter.mpr ⟨hbad, hrevNotBad⟩

/-- Closed-grid-walk parity telescoping with a Boolean vertex sign: if a closed walk is
the concatenation of a path whose endpoints have different signs and a remainder with
zero edge sign change, this is impossible. -/
theorem one_boundary_crossing_obstruction {n : ℕ} (b : GridVertex n → Bool)
    {v w : GridVertex n} {l₁ l₂ : List (GridEdge n)}
    (hclosed : IsClosedEdgeWalk (l₁ ++ l₂))
    (hwalk : EdgeWalkFrom v l₁ w)
    (hzero : ∀ e ∈ l₂, edgeSignChange (vertexBoolSign b) e = 0)
    (hdiff : b v ≠ b w) : False := by
  classical
  have htot : (List.map (edgeSignChange (vertexBoolSign b)) (l₁ ++ l₂)).sum = 0 :=
    closedWalk_sum_endpoints_zero (P := vertexBoolSign b) hclosed
  rw [List.map_append, List.sum_append] at htot
  have hsum1 : (List.map (edgeSignChange (vertexBoolSign b)) l₁).sum = 1 := by
    change (List.map (fun e : GridEdge n =>
      vertexBoolSign b e.start + vertexBoolSign b e.end) l₁).sum = 1
    rw [edgeWalkFrom_sum_endpoints (P := vertexBoolSign b) hwalk]
    cases hv : b v <;> cases hw : b w <;> simp_all [vertexBoolSign]
  have hsum2 : (List.map (edgeSignChange (vertexBoolSign b)) l₂).sum = 0 := by
    apply list_sum_map_eq_zero
    intro e he
    exact hzero e he
  rw [hsum1, hsum2, add_zero] at htot
  exact (show (1 : ZMod 2) ≠ 0 by decide) htot

/-- The one-crossing obstruction on the outer boundary of the square, with the crossing
list on the bottom side and the zero-sign-change remainder on the other three sides. -/
theorem one_boundary_crossing_outerPath_obstruction {n : ℕ}
    (b : GridVertex n → Bool)
    (hzero : ∀ e ∈ outerRemainderEdgesList n,
      edgeSignChange (vertexBoolSign b) e = 0)
    (hdiff : b ((0 : Fin (n + 2)), (0 : Fin (n + 2))) ≠
      b (Fin.last (n + 1), (0 : Fin (n + 2)))) : False := by
  have hclosed : IsClosedEdgeWalk
      (outerBottomEdgesList n ++ outerRemainderEdgesList n) := by
    rw [← qPathEdges_outerPath_eq_append]
    exact isClosedEdgeWalk_qPathEdges_outerPath n
  have hwalk : EdgeWalkFrom ((0 : Fin (n + 2)), (0 : Fin (n + 2)))
      (outerBottomEdgesList n) (Fin.last (n + 1), (0 : Fin (n + 2))) :=
    edgeWalkFrom_outerBottomEdgesList n
  exact one_boundary_crossing_obstruction b hclosed hwalk hzero hdiff

/-- The Boolean vertex sign of a map into the collar range, determined by the sign of
the collar coordinate at the grid vertex: `decide (0 ≤ s_m (H v))`. -/
noncomputable def halfArcCollarVertexSign
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {n : ℕ} (H : UnitSquare → X)
    (hHmem : ∀ v : GridVertex n, H (gridPoint n v) ∈
      halfArcCollarRange C s0 Pmin Γ hΓmem)
    (v : GridVertex n) : Bool :=
  decide (0 ≤ halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
    ⟨H (gridPoint n v), hHmem v⟩)

/-- The collar vertex sign extended arbitrarily to vertices whose image lies outside the
collar range: outside the range the sign defaults to `false`.  Only vertices on the
relevant boundary edges use the collar value. -/
noncomputable def halfArcCollarVertexSignGlobal
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {n : ℕ} (H : UnitSquare → X) (v : GridVertex n) : Bool := by
  classical
  exact if h : H (gridPoint n v) ∈ halfArcCollarRange C s0 Pmin Γ hΓmem then
    decide (0 ≤ halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      ⟨H (gridPoint n v), h⟩)
  else false

lemma halfArcCollarVertexSignGlobal_eq_of_mem
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {n : ℕ} {H : UnitSquare → X} {v : GridVertex n}
    (h : H (gridPoint n v) ∈ halfArcCollarRange C s0 Pmin Γ hΓmem) :
    halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H v =
      decide (0 ≤ halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
        ⟨H (gridPoint n v), h⟩) := by
  classical
  simp only [halfArcCollarVertexSignGlobal]
  rw [dite_eq_left h]

lemma halfArcCollarVertexSignGlobal_eq_halfArcCollarVertexSign
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {n : ℕ} {H : UnitSquare → X}
    (hHmem : ∀ v : GridVertex n, H (gridPoint n v) ∈
      halfArcCollarRange C s0 Pmin Γ hΓmem)
    (v : GridVertex n) :
    halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H v =
      halfArcCollarVertexSign C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H hHmem v := by
  rw [halfArcCollarVertexSignGlobal_eq_of_mem C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
    (hHmem v)]
  rfl

/-- Integer signed crossing of an oriented grid edge for a Boolean vertex sign: `+1` on
`false → true`, `-1` on `true → false`, and `0` otherwise. -/
def edgeSignedCrossingEdge {n : ℕ} (b : GridVertex n → Bool) (e : GridEdge n) : ℤ :=
  if (¬ b e.start) ∧ b e.end then 1
  else if b e.start ∧ (¬ b e.end) then -1
  else 0

/-- The integer signed crossing of an oriented grid arrow. -/
def edgeSignedCrossing {n : ℕ} (b : GridVertex n → Bool) {v w : GridVertex n}
    (a : GridArrow n v w) : ℤ :=
  edgeSignedCrossingEdge b (GridEdge.ofArrow a)

lemma edgeSignedCrossingEdge_reverse {n : ℕ} (b : GridVertex n → Bool)
    (e : GridEdge n) :
    edgeSignedCrossingEdge b e.reverse = -edgeSignedCrossingEdge b e := by
  cases h₁ : b e.start <;> cases h₂ : b e.end <;>
    simp [edgeSignedCrossingEdge, GridEdge.start_reverse, GridEdge.end_reverse, h₁, h₂]

lemma edgeSignedCrossing_reverse {n : ℕ} (b : GridVertex n → Bool)
    {v w : GridVertex n} (a : GridArrow n v w) :
    edgeSignedCrossing b a.reverse = -edgeSignedCrossing b a := by
  simpa [edgeSignedCrossing, GridEdge.ofArrow_reverse] using
    edgeSignedCrossingEdge_reverse b (GridEdge.ofArrow a)

/-- The integer value `0/1` of a Boolean sign. -/
def boolInt (b : Bool) : ℤ := if b then 1 else 0

lemma edgeSignedCrossingEdge_eq {n : ℕ} (b : GridVertex n → Bool)
    (e : GridEdge n) :
    edgeSignedCrossingEdge b e = boolInt (b e.end) - boolInt (b e.start) := by
  cases h₁ : b e.start <;> cases h₂ : b e.end <;>
    simp [edgeSignedCrossingEdge, boolInt, h₁, h₂]

lemma sum_cellEdges_edgeSignedCrossingEdge {n : ℕ} (b : GridVertex n → Bool)
    (c : GridCell n) :
    ∑ e ∈ cellEdges n c, edgeSignedCrossingEdge b e = 0 := by
  simp only [edgeSignedCrossingEdge_eq]
  simp [cellEdges, GridEdge.start, GridEdge.end]
  ring

/-- Summing over cell boundaries agrees with summing over the union of cell edges, for
any additive commutative monoid. -/
lemma sum_cells_eq_badEdges_add {n : ℕ} {A : Type*} [AddCommMonoid A]
    (w : GridEdge n → A) (S : Finset (GridCell n)) :
    (∑ c ∈ S, ∑ e ∈ cellEdges n c, w e) = ∑ e ∈ badEdges n S, w e := by
  have hpair : Set.PairwiseDisjoint (↑S) (cellEdges n) := by
    intro c _ c' _ hne
    exact cellEdges_disjoint hne
  rw [badEdges]
  exact (Finset.sum_biUnion hpair).symm

/-- For an additive weight whose reverse is its negative, the sum over all cell edges of a
finite cell set equals the sum over its unshared boundary edges. -/
lemma sum_badEdges_eq_badBoundary_of_neg {n : ℕ} {A : Type*} [AddCommGroup A]
    (w : GridEdge n → A) (hrev : ∀ e : GridEdge n, w e.reverse = -w e)
    (S : Finset (GridCell n)) :
    ∑ e ∈ badEdges n S, w e = ∑ e ∈ badBoundaryEdges n S, w e := by
  classical
  let I : Finset (GridEdge n) :=
    (badEdges n S).filter (fun e => e.reverse ∈ badEdges n S)
  have hI : ∑ e ∈ I, w e = 0 := by
    refine Finset.sum_involution (s := I) (g := fun e _ => e.reverse) ?_ ?_ ?_ ?_
    · intro e he
      rw [hrev e]
      exact add_neg_cancel (w e)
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

/-- The sum of integer signed crossings over the boundary of any finite cell set is zero. -/
lemma sum_badBoundaryEdges_edgeSignedCrossingEdge_eq_zero {n : ℕ}
    (b : GridVertex n → Bool) (S : Finset (GridCell n)) :
    ∑ e ∈ badBoundaryEdges n S, edgeSignedCrossingEdge b e = 0 := by
  have hcell : (∑ c ∈ S, ∑ e ∈ cellEdges n c, edgeSignedCrossingEdge b e) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro c _
    exact sum_cellEdges_edgeSignedCrossingEdge b c
  rw [sum_cells_eq_badEdges_add,
    sum_badEdges_eq_badBoundary_of_neg _ (edgeSignedCrossingEdge_reverse b) S] at hcell
  exact hcell

/-- If the collar signed coordinate is strictly positive along a grid edge, the Boolean
vertex sign `decide (0 ≤ s_m (H v))` is constant on its endpoints. -/
lemma halfArcCollarVertexSign_eq_of_edge_pos
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {n : ℕ} {H : UnitSquare → X}
    (hHmem : ∀ v : GridVertex n, H (gridPoint n v) ∈
      halfArcCollarRange C s0 Pmin Γ hΓmem)
    (e : GridEdge n)
    (hUedge : ∀ t : unitInterval, H (gridEdgePath e t) ∈
      halfArcCollarRange C s0 Pmin Γ hΓmem)
    (hpos : ∀ t : unitInterval,
      0 < halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
        ⟨H (gridEdgePath e t), hUedge t⟩) :
    halfArcCollarVertexSign C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H hHmem e.start =
      halfArcCollarVertexSign C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H hHmem e.end := by
  have hpt0 : gridEdgePath e 0 = gridPoint n e.start := (gridEdgePath e).source
  have hpt1 : gridEdgePath e 1 = gridPoint n e.end := (gridEdgePath e).target
  have hp0 : 0 < halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      ⟨H (gridPoint n e.start), hHmem e.start⟩ := by
    simpa [hpt0] using hpos 0
  have hp1 : 0 < halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      ⟨H (gridPoint n e.end), hHmem e.end⟩ := by
    simpa [hpt1] using hpos 1
  have hs0 : halfArcCollarVertexSign C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H hHmem e.start = true := by
    simp only [halfArcCollarVertexSign, decide_eq_true_iff]
    exact le_of_lt hp0
  have hs1 : halfArcCollarVertexSign C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H hHmem e.end = true := by
    simp only [halfArcCollarVertexSign, decide_eq_true_iff]
    exact le_of_lt hp1
  rw [hs0, hs1]

/-- If the collar signed coordinate is strictly negative along a grid edge, the Boolean
vertex sign `decide (0 ≤ s_m (H v))` is constant on its endpoints. -/
lemma halfArcCollarVertexSign_eq_of_edge_neg
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {n : ℕ} {H : UnitSquare → X}
    (hHmem : ∀ v : GridVertex n, H (gridPoint n v) ∈
      halfArcCollarRange C s0 Pmin Γ hΓmem)
    (e : GridEdge n)
    (hUedge : ∀ t : unitInterval, H (gridEdgePath e t) ∈
      halfArcCollarRange C s0 Pmin Γ hΓmem)
    (hneg : ∀ t : unitInterval,
      halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
        ⟨H (gridEdgePath e t), hUedge t⟩ < 0) :
    halfArcCollarVertexSign C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H hHmem e.start =
      halfArcCollarVertexSign C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H hHmem e.end := by
  have hpt0 : gridEdgePath e 0 = gridPoint n e.start := (gridEdgePath e).source
  have hpt1 : gridEdgePath e 1 = gridPoint n e.end := (gridEdgePath e).target
  have hn0 : halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      ⟨H (gridPoint n e.start), hHmem e.start⟩ < 0 := by
    simpa [hpt0] using hneg 0
  have hn1 : halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      ⟨H (gridPoint n e.end), hHmem e.end⟩ < 0 := by
    simpa [hpt1] using hneg 1
  have hs0 : halfArcCollarVertexSign C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H hHmem e.start = false := by
    simp only [halfArcCollarVertexSign, decide_eq_false_iff_not, not_le]
    exact hn0
  have hs1 : halfArcCollarVertexSign C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H hHmem e.end = false := by
    simp only [halfArcCollarVertexSign, decide_eq_false_iff_not, not_le]
    exact hn1
  rw [hs0, hs1]

/-- On a grid edge mapped into the collar range and avoiding `{|s| ≤ η/4}`, the Boolean
vertex sign has zero edge sign change. -/
lemma edgeSignChange_halfArcCollarVertexSign_eq_zero
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {n : ℕ} {H : UnitSquare → X} (hH : Continuous H)
    (hHmem : ∀ v : GridVertex n, H (gridPoint n v) ∈
      halfArcCollarRange C s0 Pmin Γ hΓmem)
    (e : GridEdge n)
    (hUedge : ∀ t : unitInterval, H (gridEdgePath e t) ∈
      halfArcCollarRange C s0 Pmin Γ hΓmem)
    (havoid : ∀ t : unitInterval,
      halfArcCollarEta C s0 / 4 <
        |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          ⟨H (gridEdgePath e t), hUedge t⟩|) :
    edgeSignChange (vertexBoolSign
      (halfArcCollarVertexSign C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H hHmem)) e = 0 := by
  have hηpos : 0 < halfArcCollarEta C s0 := halfArcCollarEta_pos C s0
  have hconst := halfArcCollarS_sign_constant_on_edge C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
    e hH hUedge havoid
  have hbeq : halfArcCollarVertexSign C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H hHmem e.start =
      halfArcCollarVertexSign C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H hHmem e.end := by
    rcases hconst with hpos | hneg
    · exact halfArcCollarVertexSign_eq_of_edge_pos C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
        hHmem e hUedge (fun t => lt_trans (by linarith) (hpos t))
    · exact halfArcCollarVertexSign_eq_of_edge_neg C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
        hHmem e hUedge (fun t => lt_trans (hneg t) (by linarith))
  rw [edgeSignChange_vertexBoolSign]
  simp [boolChangeZMod, hbeq]

/-- On a grid edge mapped into the collar range and avoiding `{|s| ≤ η/4}`, the global
Boolean vertex sign has zero edge sign change; no hypothesis on vertices outside the
collar range is needed. -/
lemma edgeSignChange_halfArcCollarVertexSignGlobal_eq_zero
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {n : ℕ} {H : UnitSquare → X} (hH : Continuous H)
    (e : GridEdge n)
    (hUedge : ∀ t : unitInterval, H (gridEdgePath e t) ∈
      halfArcCollarRange C s0 Pmin Γ hΓmem)
    (havoid : ∀ t : unitInterval,
      halfArcCollarEta C s0 / 4 <
        |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          ⟨H (gridEdgePath e t), hUedge t⟩|) :
    edgeSignChange (vertexBoolSign
      (halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H)) e = 0 := by
  have hηpos : 0 < halfArcCollarEta C s0 := halfArcCollarEta_pos C s0
  have hconst := halfArcCollarS_sign_constant_on_edge C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
    e hH hUedge havoid
  have hpt0 : gridEdgePath e 0 = gridPoint n e.start := (gridEdgePath e).source
  have hpt1 : gridEdgePath e 1 = gridPoint n e.end := (gridEdgePath e).target
  have hmem0 : H (gridPoint n e.start) ∈ halfArcCollarRange C s0 Pmin Γ hΓmem := by
    have h := hUedge 0
    rwa [hpt0] at h
  have hmem1 : H (gridPoint n e.end) ∈ halfArcCollarRange C s0 Pmin Γ hΓmem := by
    have h := hUedge 1
    rwa [hpt1] at h
  have hbeq : halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H
        e.start =
      halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H e.end := by
    rcases hconst with hpos | hneg
    · have hp0' : halfArcCollarEta C s0 / 4 <
          halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
            ⟨H (gridPoint n e.start), hmem0⟩ := by
        simpa [hpt0] using hpos 0
      have hp0 : 0 < halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          ⟨H (gridPoint n e.start), hmem0⟩ := lt_trans (by linarith) hp0'
      have hp1' : halfArcCollarEta C s0 / 4 <
          halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
            ⟨H (gridPoint n e.end), hmem1⟩ := by
        simpa [hpt1] using hpos 1
      have hp1 : 0 < halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          ⟨H (gridPoint n e.end), hmem1⟩ := lt_trans (by linarith) hp1'
      have hs0 : halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          H e.start = true := by
        rw [halfArcCollarVertexSignGlobal_eq_of_mem C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          hmem0]
        simp only [decide_eq_true_iff]
        exact le_of_lt hp0
      have hs1 : halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          H e.end = true := by
        rw [halfArcCollarVertexSignGlobal_eq_of_mem C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          hmem1]
        simp only [decide_eq_true_iff]
        exact le_of_lt hp1
      rw [hs0, hs1]
    · have hn0' : halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          ⟨H (gridPoint n e.start), hmem0⟩ < -(halfArcCollarEta C s0 / 4) := by
        simpa [hpt0] using hneg 0
      have hn1' : halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          ⟨H (gridPoint n e.end), hmem1⟩ < -(halfArcCollarEta C s0 / 4) := by
        simpa [hpt1] using hneg 1
      have hn0 : halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          ⟨H (gridPoint n e.start), hmem0⟩ < 0 := lt_trans hn0' (by linarith)
      have hn1 : halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          ⟨H (gridPoint n e.end), hmem1⟩ < 0 := lt_trans hn1' (by linarith)
      have hs0 : halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          H e.start = false := by
        rw [halfArcCollarVertexSignGlobal_eq_of_mem C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          hmem0]
        simp only [decide_eq_false_iff_not, not_le]
        exact hn0
      have hs1 : halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          H e.end = false := by
        rw [halfArcCollarVertexSignGlobal_eq_of_mem C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          hmem1]
        simp only [decide_eq_false_iff_not, not_le]
        exact hn1
      rw [hs0, hs1]
  rw [edgeSignChange_vertexBoolSign, hbeq]
  simp [boolChangeZMod]

/-- The finite set of grid cells whose closed square lies wholly in the region `X`. -/
noncomputable def goodCellSet {Y : Type*} [TopologicalSpace Y] (H : UnitSquare → Y)
    (X : Set Y) (n : ℕ) : Finset (GridCell n) := by
  classical
  exact Finset.univ.filter (fun c => IsGoodCell H X n c)

lemma mem_goodCellSet {Y : Type*} [TopologicalSpace Y] (H : UnitSquare → Y) (X : Set Y)
    (n : ℕ) (c : GridCell n) :
    c ∈ goodCellSet H X n ↔ IsGoodCell H X n c := by
  classical
  simp [goodCellSet]

/-- Points along an oriented grid edge lie in every cell whose boundary contains that
edge. -/
lemma gridEdgePath_mem_cellSet_of_mem {n : ℕ} {c : GridCell n} {e : GridEdge n}
    (he : e ∈ cellEdges n c) :
    ∀ t : unitInterval, gridEdgePath e t ∈ cellSet n c := by
  have h := gridArrowPath_mem_cellSet e.toArrow (by simpa using he)
  simpa [gridEdgePath] using h

/-- Reversing an oriented grid edge reverses its parameter. -/
lemma gridEdgePath_reverse_symm {n : ℕ} (e : GridEdge n) (t : unitInterval) :
    gridEdgePath e t = gridEdgePath e.reverse (unitInterval.symm t) := by
  cases e with
  | east i j =>
      have h : gridArrowPath (GridArrow.west i j) =
          (gridArrowPath (GridArrow.east i j)).symm :=
        gridArrowPath_reverse (e := GridArrow.east i j)
      change gridArrowPath (GridArrow.east i j) t =
        gridArrowPath (GridArrow.west i j) (unitInterval.symm t)
      rw [h]
      simp [unitInterval.symm_symm]
  | north i j =>
      have h : gridArrowPath (GridArrow.south i j) =
          (gridArrowPath (GridArrow.north i j)).symm :=
        gridArrowPath_reverse (e := GridArrow.north i j)
      change gridArrowPath (GridArrow.north i j) t =
        gridArrowPath (GridArrow.south i j) (unitInterval.symm t)
      rw [h]
      simp [unitInterval.symm_symm]
  | west i j =>
      have h : gridArrowPath (GridArrow.east i j) =
          (gridArrowPath (GridArrow.west i j)).symm :=
        gridArrowPath_reverse (e := GridArrow.west i j)
      change gridArrowPath (GridArrow.west i j) t =
        gridArrowPath (GridArrow.east i j) (unitInterval.symm t)
      rw [h]
      simp [unitInterval.symm_symm]
  | south i j =>
      have h : gridArrowPath (GridArrow.north i j) =
          (gridArrowPath (GridArrow.south i j)).symm :=
        gridArrowPath_reverse (e := GridArrow.south i j)
      change gridArrowPath (GridArrow.south i j) t =
        gridArrowPath (GridArrow.north i j) (unitInterval.symm t)
      rw [h]
      simp [unitInterval.symm_symm]

/-- If the reverse of an oriented edge is a boundary edge of a cell, the original edge's
parametrization also lies in that cell. -/
lemma gridEdgePath_mem_cellSet_of_reverse_mem {n : ℕ} {c : GridCell n} {e : GridEdge n}
    (he : e.reverse ∈ cellEdges n c) :
    ∀ t : unitInterval, gridEdgePath e t ∈ cellSet n c := by
  intro t
  have hmem : gridEdgePath e.reverse (unitInterval.symm t) ∈ cellSet n c :=
    gridEdgePath_mem_cellSet_of_mem he (unitInterval.symm t)
  rw [gridEdgePath_reverse_symm e t]
  exact hmem

/-- A point in the collar range that is not in the closed middle band has signed collar
coordinate strictly outside `[-η/4, η/4]`. -/
lemma lt_abs_halfArcCollarS_of_not_mem_mid
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {x : X} (hx : x ∈ Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem))
    (hnot : x ∉ halfArcCollarMid C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen) :
    halfArcCollarEta C s0 / 4 <
      |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hx⟩| := by
  classical
  by_contra hle
  have hle0 : |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hx⟩| ≤
      halfArcCollarEta C s0 / 4 := le_of_not_gt hle
  let x' : ↥(Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem)) := ⟨x, hx⟩
  let c := halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen x'
  have hmap : halfArcCollarMap C s0 Pmin Γ hΓmem c = x := by
    have h := halfArcCollarMap_coord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen x'
    simpa [x', c] using h
  have hx'eq : x' = ⟨halfArcCollarMap C s0 Pmin Γ hΓmem c, ⟨c, rfl⟩⟩ := by
    apply Subtype.ext
    exact hmap.symm
  have hS : halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen x' = c.2.1 := by
    rw [hx'eq]
    exact halfArcCollarS_map C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen c
  have hSle : |c.2.1| ≤ halfArcCollarEta C s0 / 4 := by
    have hle' : |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen x'| ≤
        halfArcCollarEta C s0 / 4 := hle0
    rw [hS] at hle'
    exact hle'
  let p : AddCircle Pmin ×
      Set.Icc (-(halfArcCollarEta C s0 / 4)) (halfArcCollarEta C s0 / 4) :=
    (c.1, ⟨c.2.1, abs_le.mp hSle⟩)
  refine hnot ⟨p, ?_⟩
  simpa [halfArcCollarMid, p] using hmap

/-- Good/bad refinement implies that every non-outer edge of the unshared boundary of
the good cell set has zero edge sign change for the global collar vertex sign. -/
theorem goodCell_innerBoundary_edgeSignChange_eq_zero
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {n : ℕ} {H : UnitSquare → X} (hH : Continuous H)
    (hgrid : ∀ c : GridCell n,
      (∃ p ∈ cellSet n c, H p ∈
        halfArcCollarMid C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen) →
      IsGoodCell H (halfArcCollarRange C s0 Pmin Γ hΓmem) n c)
    {e : GridEdge n}
    (hBe : e ∈ badBoundaryEdges n (goodCellSet H
      (halfArcCollarRange C s0 Pmin Γ hΓmem) n))
    (hnotOuter : e ∉ outerEdges n) :
    edgeSignChange (vertexBoolSign
      (halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H)) e = 0 := by
  classical
  have hBe' : e ∈ badEdges n (goodCellSet H
        (halfArcCollarRange C s0 Pmin Γ hΓmem) n) ∧
      e.reverse ∉ badEdges n (goodCellSet H
        (halfArcCollarRange C s0 Pmin Γ hΓmem) n) :=
    Finset.mem_filter.mp hBe
  obtain ⟨c, hcS, hce⟩ : ∃ c, c ∈ goodCellSet H
      (halfArcCollarRange C s0 Pmin Γ hΓmem) n ∧ e ∈ cellEdges n c := by
    have h := hBe'.1
    unfold badEdges at h
    rw [Finset.mem_biUnion] at h
    exact h
  have hrevAll : e.reverse ∈ allCellEdges n := by
    apply (mem_allCellEdges_iff_not_outer_reverse e.reverse).mpr
    simpa using hnotOuter
  have hc'Exists : ∃ c' : GridCell n, e.reverse ∈ cellEdges n c' := by
    unfold allCellEdges at hrevAll
    rw [Finset.mem_biUnion] at hrevAll
    rcases hrevAll with ⟨c', _, hc'e⟩
    exact ⟨c', hc'e⟩
  obtain ⟨c', hc'e⟩ := hc'Exists
  have hc'notS : c' ∉ goodCellSet H (halfArcCollarRange C s0 Pmin Γ hΓmem) n := by
    intro hc'S
    apply hBe'.2
    unfold badEdges
    exact Finset.mem_biUnion.mpr ⟨c', hc'S, hc'e⟩
  have hc'notGood : ¬ IsGoodCell H (halfArcCollarRange C s0 Pmin Γ hΓmem) n c' := by
    intro hgood
    exact hc'notS ((mem_goodCellSet H _ n c').mpr hgood)
  have hnoMid : ∀ p ∈ cellSet n c', H p ∉
      halfArcCollarMid C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen := by
    intro p hp hpmid
    exact hc'notGood (hgrid c' ⟨p, hp, hpmid⟩)
  have hUedge : ∀ t : unitInterval, H (gridEdgePath e t) ∈
      halfArcCollarRange C s0 Pmin Γ hΓmem := by
    intro t
    have hgood : IsGoodCell H (halfArcCollarRange C s0 Pmin Γ hΓmem) n c :=
      (mem_goodCellSet H _ n c).mp hcS
    exact hgood _ (gridEdgePath_mem_cellSet_of_mem hce t)
  have havoid : ∀ t : unitInterval, halfArcCollarEta C s0 / 4 <
      |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
        ⟨H (gridEdgePath e t), hUedge t⟩| := by
    intro t
    have hptC' : gridEdgePath e t ∈ cellSet n c' :=
      gridEdgePath_mem_cellSet_of_reverse_mem hc'e t
    have hnotMid := hnoMid _ hptC'
    have hxrange : H (gridEdgePath e t) ∈
        Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem) := by
      simpa [halfArcCollarRange] using hUedge t
    exact lt_abs_halfArcCollarS_of_not_mem_mid C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      hxrange hnotMid
  exact edgeSignChange_halfArcCollarVertexSignGlobal_eq_zero C s0 Pmin Γ hΓmem
    hΓcont hΓinj hΓopen hH e hUedge havoid

/-- If every outer edge belongs to a good cell, then all outer edges are unshared
boundary edges of the good cell set. -/
lemma outerEdges_subset_badBoundaryEdges_goodCellSet
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    {n : ℕ} {H : UnitSquare → X}
    (houter : ∀ e ∈ outerEdges n, ∃ c : GridCell n,
      IsGoodCell H (halfArcCollarRange C s0 Pmin Γ hΓmem) n c ∧ e ∈ cellEdges n c) :
    outerEdges n ⊆ badBoundaryEdges n (goodCellSet H
      (halfArcCollarRange C s0 Pmin Γ hΓmem) n) := by
  apply outerEdges_subset_badBoundaryEdges_of_outer_cells_mem
  intro e he
  obtain ⟨c, hgood, hce⟩ := houter e he
  exact ⟨c, (mem_goodCellSet H _ n c).mpr hgood, hce⟩

/-- The parity of the global collar vertex sign on the outer boundary is even for a grid
whose cells meeting the middle band are good and whose outer edges belong to good cells. -/
theorem sum_outerEdges_edgeSignChange_goodCellSet_eq_zero
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {n : ℕ} {H : UnitSquare → X} (hH : Continuous H)
    (hgrid : ∀ c : GridCell n,
      (∃ p ∈ cellSet n c, H p ∈
        halfArcCollarMid C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen) →
      IsGoodCell H (halfArcCollarRange C s0 Pmin Γ hΓmem) n c)
    (houter : ∀ e ∈ outerEdges n, ∃ c : GridCell n,
      IsGoodCell H (halfArcCollarRange C s0 Pmin Γ hΓmem) n c ∧ e ∈ cellEdges n c) :
    ∑ e ∈ outerEdges n, edgeSignChange (vertexBoolSign
      (halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H)) e = 0 := by
  refine sum_outerEdges_edgeSignChange_eq_zero_of_goodCells
    (vertexBoolSign
      (halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H))
    (goodCellSet H (halfArcCollarRange C s0 Pmin Γ hΓmem) n) ?_ ?_
  · exact outerEdges_subset_badBoundaryEdges_goodCellSet C s0 Pmin Γ hΓmem houter
  · intro e he hnotOuter
    exact goodCell_innerBoundary_edgeSignChange_eq_zero C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      hH hgrid he hnotOuter

/-- One-crossing obstruction for a continuous square map into the global collar range:
the bottom side contains the crossing, while every edge on the other three sides avoids
the middle collar band.  The Boolean vertex sign is the global collar sign, so no
hypothesis on interior vertices outside the collar range is required. -/
theorem collar_outerPath_one_crossing_obstruction
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {n : ℕ} {H : UnitSquare → X} (hH : Continuous H)
    (hrem : ∀ e ∈ outerRemainderEdgesList n,
      ∃ (hU : ∀ t : unitInterval, H (gridEdgePath e t) ∈
        halfArcCollarRange C s0 Pmin Γ hΓmem),
        ∀ t : unitInterval, halfArcCollarEta C s0 / 4 <
          |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
            ⟨H (gridEdgePath e t), hU t⟩|)
    (hbottom : halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H
        ((0 : Fin (n + 2)), (0 : Fin (n + 2))) ≠
      halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H
        (Fin.last (n + 1), (0 : Fin (n + 2)))) : False := by
  refine one_boundary_crossing_outerPath_obstruction
    (halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H) ?_ hbottom
  intro e he
  rcases hrem e he with ⟨hUedge, havoid⟩
  exact edgeSignChange_halfArcCollarVertexSignGlobal_eq_zero C s0 Pmin Γ hΓmem
    hΓcont hΓinj hΓopen hH e hUedge havoid


section PathHomotopySquare

/-- A path homotopy, viewed as a map on the unit square with the path parameter in the
first coordinate and the homotopy parameter in the second coordinate. -/
def pathHomotopySquareMap {X : Type*} [TopologicalSpace X] {x₀ x₁ : X} {p₀ p₁ : Path x₀ x₁}
    (F : Path.Homotopy p₀ p₁) : UnitSquare → X :=
  fun q => F (q.2, q.1)

lemma continuous_pathHomotopySquareMap {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    {p₀ p₁ : Path x₀ x₁} (F : Path.Homotopy p₀ p₁) :
    Continuous (pathHomotopySquareMap F) := by
  unfold pathHomotopySquareMap
  exact F.continuous.comp (continuous_snd.prodMk continuous_fst)

@[simp] lemma pathHomotopySquareMap_bottom {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    {p₀ p₁ : Path x₀ x₁} (F : Path.Homotopy p₀ p₁) (x : unitInterval) :
    pathHomotopySquareMap F (x, 0) = p₀ x := by
  change F.eval 0 x = p₀ x
  rw [F.eval_zero]

@[simp] lemma pathHomotopySquareMap_top {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    {p₀ p₁ : Path x₀ x₁} (F : Path.Homotopy p₀ p₁) (x : unitInterval) :
    pathHomotopySquareMap F (x, 1) = p₁ x := by
  change F.eval 1 x = p₁ x
  rw [F.eval_one]

@[simp] lemma pathHomotopySquareMap_left {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    {p₀ p₁ : Path x₀ x₁} (F : Path.Homotopy p₀ p₁) (y : unitInterval) :
    pathHomotopySquareMap F (0, y) = x₀ := by
  change F (y, 0) = x₀
  exact F.source y

@[simp] lemma pathHomotopySquareMap_right {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    {p₀ p₁ : Path x₀ x₁} (F : Path.Homotopy p₀ p₁) (y : unitInterval) :
    pathHomotopySquareMap F (1, y) = x₁ := by
  change F (y, 1) = x₁
  exact F.target y

/-- Coordinate formula for the east-oriented grid edge. -/
lemma gridEdgePath_east_apply {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2))
    (t : unitInterval) :
    gridEdgePath (GridEdge.east i j) t =
      (unitIntervalPath (gridCoord n i.castSucc) (gridCoord n i.succ) t,
        gridCoord n j) := by
  change ((unitIntervalPath (gridCoord n i.castSucc) (gridCoord n i.succ)).prod
      (Path.refl (gridCoord n j))) t = _
  rw [Path.prod_coe]
  rfl

/-- Coordinate formula for the west-oriented grid edge. -/
lemma gridEdgePath_west_apply {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2))
    (t : unitInterval) :
    gridEdgePath (GridEdge.west i j) t =
      (unitIntervalPath (gridCoord n i.succ) (gridCoord n i.castSucc) t,
        gridCoord n j) := by
  change ((unitIntervalPath (gridCoord n i.succ) (gridCoord n i.castSucc)).prod
      (Path.refl (gridCoord n j))) t = _
  rw [Path.prod_coe]
  rfl

/-- Coordinate formula for the north-oriented grid edge. -/
lemma gridEdgePath_north_apply {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (t : unitInterval) :
    gridEdgePath (GridEdge.north i j) t =
      (gridCoord n i,
        unitIntervalPath (gridCoord n j.castSucc) (gridCoord n j.succ) t) := by
  change ((Path.refl (gridCoord n i)).prod
      (unitIntervalPath (gridCoord n j.castSucc) (gridCoord n j.succ))) t = _
  rw [Path.prod_coe]
  rfl

/-- Coordinate formula for the south-oriented grid edge. -/
lemma gridEdgePath_south_apply {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (t : unitInterval) :
    gridEdgePath (GridEdge.south i j) t =
      (gridCoord n i,
        unitIntervalPath (gridCoord n j.succ) (gridCoord n j.castSucc) t) := by
  change ((Path.refl (gridCoord n i)).prod
      (unitIntervalPath (gridCoord n j.succ) (gridCoord n j.castSucc))) t = _
  rw [Path.prod_coe]
  rfl

lemma gridCoord_zero (n : ℕ) : gridCoord n (0 : Fin (n + 2)) = 0 := by
  apply Subtype.ext
  simp [gridCoord]

lemma gridCoord_last (n : ℕ) :
    gridCoord n (Fin.last (n + 1)) = 1 := by
  apply Subtype.ext
  simp only [gridCoord, Fin.val_last]
  have h : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [h]
  push_cast
  ring

/-- On a south edge of the left side, the square map is constant at the bottom-left image. -/
lemma pathHomotopySquareMap_edgePath_left {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    {p₀ p₁ : Path x₀ x₁} (F : Path.Homotopy p₀ p₁) {n : ℕ} (j : Fin (n + 1))
    (t : unitInterval) :
    pathHomotopySquareMap F (gridEdgePath (GridEdge.south (0 : Fin (n + 2)) j) t) =
      x₀ := by
  rw [gridEdgePath_south_apply]
  simp [gridCoord_zero]

/-- On a north edge of the right side, the square map is constant at the top-right image. -/
lemma pathHomotopySquareMap_edgePath_right {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    {p₀ p₁ : Path x₀ x₁} (F : Path.Homotopy p₀ p₁) {n : ℕ} (j : Fin (n + 1))
    (t : unitInterval) :
    pathHomotopySquareMap F
      (gridEdgePath (GridEdge.north (Fin.last (n + 1)) j) t) = x₁ := by
  rw [gridEdgePath_north_apply]
  simp [gridCoord_last]

/-- On a west edge of the top side, the square map is the homotopy's target path. -/
lemma pathHomotopySquareMap_edgePath_top {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    {p₀ p₁ : Path x₀ x₁} (F : Path.Homotopy p₀ p₁) {n : ℕ} (i : Fin (n + 1))
    (t : unitInterval) :
    pathHomotopySquareMap F
      (gridEdgePath (GridEdge.west i (Fin.last (n + 1))) t) =
        p₁ (unitIntervalPath (gridCoord n i.succ) (gridCoord n i.castSucc) t) := by
  rw [gridEdgePath_west_apply]
  simp [gridCoord_last]

/-- On an east edge of the bottom side, the square map is the homotopy's source path. -/
lemma pathHomotopySquareMap_edgePath_bottom {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    {p₀ p₁ : Path x₀ x₁} (F : Path.Homotopy p₀ p₁) {n : ℕ} (i : Fin (n + 1))
    (t : unitInterval) :
    pathHomotopySquareMap F
      (gridEdgePath (GridEdge.east i (0 : Fin (n + 2))) t) =
        p₀ (unitIntervalPath (gridCoord n i.castSucc) (gridCoord n i.succ) t) := by
  rw [gridEdgePath_east_apply]
  simp [gridCoord_zero]

/-- Every edge in the three-side remainder list lies on the right, top, or left side. -/
lemma mem_outerRemainderEdgesList_imp {n : ℕ} {e : GridEdge n}
    (he : e ∈ outerRemainderEdgesList n) :
    (∃ j : Fin (n + 1), e = GridEdge.north (Fin.last (n + 1)) j) ∨
    (∃ i : Fin (n + 1), e = GridEdge.west i (Fin.last (n + 1))) ∨
    (∃ j : Fin (n + 1), e = GridEdge.south (0 : Fin (n + 2)) j) := by
  let last : Fin (n + 2) := Fin.last (n + 1)
  unfold outerRemainderEdgesList outerRemainderPath at he
  rw [qPathEdges_comp, qPathEdges_comp, List.mem_append, List.mem_append] at he
  rcases he with (hright | htop) | hleft
  · have hmem := qPathEdges_northColumnPath_subset
      (E := northColumnEdges n last) last
      (fun j => by simp [northColumnEdges]) (n + 1) le_rfl e hright
    simp only [northColumnEdges, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨j, rfl⟩
    exact Or.inl ⟨j, rfl⟩
  · rw [qPathEdges_gridPathReverse, List.mem_map] at htop
    rcases htop with ⟨e₀, he₀, rfl⟩
    have he₀' : e₀ ∈ qPathEdges (eastRowPath n last (n + 1) le_rfl) := by
      simpa using he₀
    have hmem := qPathEdges_eastRowPath_subset
      (E := eastRowEdges n last) last
      (fun i => by simp [eastRowEdges]) (n + 1) le_rfl e₀ he₀'
    simp only [eastRowEdges, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨i, rfl⟩
    exact Or.inr (Or.inl ⟨i, by simp [GridEdge.reverse, last]⟩)
  · rw [qPathEdges_gridPathReverse, List.mem_map] at hleft
    rcases hleft with ⟨e₀, he₀, rfl⟩
    have he₀' : e₀ ∈ qPathEdges (northColumnPath n (0 : Fin (n + 2)) (n + 1) le_rfl) := by
      simpa using he₀
    have hmem := qPathEdges_northColumnPath_subset
      (E := northColumnEdges n (0 : Fin (n + 2))) 0
      (fun j => by simp [northColumnEdges]) (n + 1) le_rfl e₀ he₀'
    simp only [northColumnEdges, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨j, rfl⟩
    exact Or.inr (Or.inr ⟨j, by simp [GridEdge.reverse]⟩)

/-- Summing edge sign changes along an edge walk telescopes to the change of the Boolean
vertex sign between the endpoints. -/
lemma sum_map_edgeSignChange_eq_boolChangeZMod {n : ℕ} (b : GridVertex n → Bool)
    {v w : GridVertex n} {l : List (GridEdge n)} (h : EdgeWalkFrom v l w) :
    (l.map (edgeSignChange (vertexBoolSign b))).sum =
      boolChangeZMod (b v) (b w) := by
  have hsum := edgeWalkFrom_sum_endpoints (P := vertexBoolSign b) h
  rw [show (l.map (edgeSignChange (vertexBoolSign b))).sum =
      (l.map (fun e : GridEdge n => vertexBoolSign b e.start + vertexBoolSign b e.end)).sum
    from rfl]
  rw [hsum]
  cases hv : b v <;> cases hw : b w <;>
    simp [vertexBoolSign, boolChangeZMod, hv, hw]
  all_goals exact zmod2_add_self 1

end PathHomotopySquare


section CollarVerticalPath

/-- The subtype point `-η/2` of the normal interval `(-η, η)`. -/
def collarNegHalf (η : ℝ) (hη : 0 < η) : Set.Ioo (-η) η :=
  ⟨-(η / 2), by constructor <;> linarith⟩

/-- The subtype point `+η/2` of the normal interval `(-η, η)`. -/
def collarPosHalf (η : ℝ) (hη : 0 < η) : Set.Ioo (-η) η :=
  ⟨η / 2, by constructor <;> linarith⟩

/-- The affine normal coordinate along the vertical collar segment, running from `-η/2`
at `t = 0` to `+η/2` at `t = 1`. -/
def collarVerticalCoord (η : ℝ) (t : unitInterval) : ℝ :=
  η * (t : ℝ) - η / 2

lemma abs_collarVerticalCoord_lt {η : ℝ} (hη : 0 < η) (t : unitInterval) :
    |collarVerticalCoord η t| < η := by
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  rw [abs_lt]
  constructor <;> unfold collarVerticalCoord <;> nlinarith

lemma collarVerticalCoord_mem_Ioo {η : ℝ} (hη : 0 < η) (t : unitInterval) :
    collarVerticalCoord η t ∈ Set.Ioo (-η) η :=
  abs_lt.mp (abs_collarVerticalCoord_lt hη t)

@[simp] lemma collarVerticalCoord_zero (η : ℝ) :
    collarVerticalCoord η 0 = -η / 2 := by
  simp [collarVerticalCoord]
  ring

@[simp] lemma collarVerticalCoord_one (η : ℝ) :
    collarVerticalCoord η 1 = η / 2 := by
  norm_num [collarVerticalCoord]
  ring

/-- The negative endpoint of a vertical collar segment over a circle point. -/
noncomputable def halfArcCollarNegPoint
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (z : AddCircle Pmin) : X :=
  halfArcCollarMap C s0 Pmin Γ hΓmem
    (z, collarNegHalf (halfArcCollarEta C s0) (halfArcCollarEta_pos C s0))

/-- The positive endpoint of a vertical collar segment over a circle point. -/
noncomputable def halfArcCollarPosPoint
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (z : AddCircle Pmin) : X :=
  halfArcCollarMap C s0 Pmin Γ hΓmem
    (z, collarPosHalf (halfArcCollarEta C s0) (halfArcCollarEta_pos C s0))

lemma halfArcCollarNegPoint_mem
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (z : AddCircle Pmin) :
    halfArcCollarNegPoint C s0 Pmin Γ hΓmem z ∈
      halfArcCollarRange C s0 Pmin Γ hΓmem := by
  unfold halfArcCollarNegPoint halfArcCollarRange
  exact ⟨_, rfl⟩

lemma halfArcCollarPosPoint_mem
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (z : AddCircle Pmin) :
    halfArcCollarPosPoint C s0 Pmin Γ hΓmem z ∈
      halfArcCollarRange C s0 Pmin Γ hΓmem := by
  unfold halfArcCollarPosPoint halfArcCollarRange
  exact ⟨_, rfl⟩

lemma halfArcCollarNegPoint_S
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    (z : AddCircle Pmin) :
    halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      ⟨halfArcCollarNegPoint C s0 Pmin Γ hΓmem z,
        halfArcCollarNegPoint_mem C s0 Pmin Γ hΓmem z⟩ =
      -(halfArcCollarEta C s0 / 2) := by
  have h := halfArcCollarS_map C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
    (z, collarNegHalf (halfArcCollarEta C s0) (halfArcCollarEta_pos C s0))
  simpa [halfArcCollarNegPoint, collarNegHalf] using h

lemma halfArcCollarPosPoint_S
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    (z : AddCircle Pmin) :
    halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      ⟨halfArcCollarPosPoint C s0 Pmin Γ hΓmem z,
        halfArcCollarPosPoint_mem C s0 Pmin Γ hΓmem z⟩ =
      halfArcCollarEta C s0 / 2 := by
  have h := halfArcCollarS_map C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
    (z, collarPosHalf (halfArcCollarEta C s0) (halfArcCollarEta_pos C s0))
  simpa [halfArcCollarPosPoint, collarPosHalf] using h

/-- The vertical collar point over a fixed circle point, with normal parameter running
affinely from `-η/2` to `+η/2`. -/
noncomputable def halfArcCollarVerticalPoint
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (z : AddCircle Pmin) (t : unitInterval) : X :=
  halfArcCollarMap C s0 Pmin Γ hΓmem
    (z, ⟨collarVerticalCoord (halfArcCollarEta C s0) t,
      collarVerticalCoord_mem_Ioo (halfArcCollarEta_pos C s0) t⟩)

lemma continuous_halfArcCollarVerticalPoint
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (hΓcont : Continuous Γ) (z : AddCircle Pmin) :
    Continuous (fun t : unitInterval =>
      halfArcCollarVerticalPoint C s0 Pmin Γ hΓmem z t) := by
  unfold halfArcCollarVerticalPoint
  have hcoord : Continuous (fun t : unitInterval =>
      (z, (⟨collarVerticalCoord (halfArcCollarEta C s0) t,
        collarVerticalCoord_mem_Ioo (halfArcCollarEta_pos C s0) t⟩ :
          Set.Ioo (-(halfArcCollarEta C s0)) (halfArcCollarEta C s0)))) := by
    apply Continuous.prodMk continuous_const
    apply Continuous.subtype_mk
    unfold collarVerticalCoord
    fun_prop
  exact (continuous_halfArcCollarMap C s0 Pmin Γ hΓmem hΓcont).comp hcoord

/-- The vertical collar segment over a circle point, as a path from the negative endpoint
to the positive endpoint. -/
noncomputable def halfArcCollarVerticalPath
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (hΓcont : Continuous Γ) (z : AddCircle Pmin) :
    Path (halfArcCollarNegPoint C s0 Pmin Γ hΓmem z)
      (halfArcCollarPosPoint C s0 Pmin Γ hΓmem z) where
  toFun := halfArcCollarVerticalPoint C s0 Pmin Γ hΓmem z
  continuous_toFun := continuous_halfArcCollarVerticalPoint C s0 Pmin Γ hΓmem hΓcont z
  source' := by
    have hpair : (z, (⟨collarVerticalCoord (halfArcCollarEta C s0) 0,
        collarVerticalCoord_mem_Ioo (halfArcCollarEta_pos C s0) 0⟩ :
          Set.Ioo (-(halfArcCollarEta C s0)) (halfArcCollarEta C s0))) =
        (z, collarNegHalf (halfArcCollarEta C s0) (halfArcCollarEta_pos C s0)) := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        simp [collarNegHalf, collarVerticalCoord_zero]
        ring
    unfold halfArcCollarVerticalPoint halfArcCollarNegPoint
    rw [hpair]
  target' := by
    have hpair : (z, (⟨collarVerticalCoord (halfArcCollarEta C s0) 1,
        collarVerticalCoord_mem_Ioo (halfArcCollarEta_pos C s0) 1⟩ :
          Set.Ioo (-(halfArcCollarEta C s0)) (halfArcCollarEta C s0))) =
        (z, collarPosHalf (halfArcCollarEta C s0) (halfArcCollarEta_pos C s0)) := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        simp [collarPosHalf, collarVerticalCoord_one]
    unfold halfArcCollarVerticalPoint halfArcCollarPosPoint
    rw [hpair]

/-- The global collar vertex sign is false when the signed collar coordinate is negative. -/
lemma halfArcCollarVertexSignGlobal_eq_false_of_S_neg
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {n : ℕ} {H : UnitSquare → X} {v : GridVertex n}
    (hmem : H (gridPoint n v) ∈ halfArcCollarRange C s0 Pmin Γ hΓmem)
    (hneg : halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      ⟨H (gridPoint n v), hmem⟩ < 0) :
    halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H v = false := by
  rw [halfArcCollarVertexSignGlobal_eq_of_mem C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen hmem]
  simp only [decide_eq_false_iff_not, not_le]
  exact hneg

/-- The global collar vertex sign is true when the signed collar coordinate is nonnegative. -/
lemma halfArcCollarVertexSignGlobal_eq_true_of_S_nonneg
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {n : ℕ} {H : UnitSquare → X} {v : GridVertex n}
    (hmem : H (gridPoint n v) ∈ halfArcCollarRange C s0 Pmin Γ hΓmem)
    (hnonneg : 0 ≤ halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      ⟨H (gridPoint n v), hmem⟩) :
    halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H v = true := by
  rw [halfArcCollarVertexSignGlobal_eq_of_mem C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen hmem]
  simp only [decide_eq_true_iff]
  exact hnonneg

end CollarVerticalPath


section OuterBoundarySideSums

/-- Additive decomposition of a sum over the four oriented sides of the outer boundary. -/
lemma sum_outerEdges_eq_sides {n : ℕ} {A : Type*} [AddCommMonoid A]
    (w : GridEdge n → A) :
    ∑ e ∈ outerEdges n, w e =
      ∑ e ∈ eastRowEdges n 0, w e +
      ∑ e ∈ northColumnEdges n (Fin.last (n + 1)), w e +
      ∑ e ∈ westRowEdges n (Fin.last (n + 1)), w e +
      ∑ e ∈ southColumnEdges n 0, w e := by
  let last : Fin (n + 2) := Fin.last (n + 1)
  have h_e_n : Disjoint (eastRowEdges n 0) (northColumnEdges n last) :=
    disjoint_eastRowEdges_of_north 0 last
  have h_en_w : Disjoint (eastRowEdges n 0 ∪ northColumnEdges n last)
      (westRowEdges n last) := by
    rw [Finset.disjoint_union_left]
    exact ⟨disjoint_eastRowEdges_of_west 0 last,
      disjoint_northColumnEdges_of_west last last⟩
  have h_enw_s : Disjoint ((eastRowEdges n 0 ∪ northColumnEdges n last) ∪
      westRowEdges n last) (southColumnEdges n 0) := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_union_left.mpr
        ⟨disjoint_eastRowEdges_of_south 0 0,
          disjoint_northColumnEdges_of_south last 0⟩,
      disjoint_westRowEdges_of_south last 0⟩
  unfold outerEdges
  dsimp only
  rw [Finset.sum_union h_enw_s, Finset.sum_union h_en_w, Finset.sum_union h_e_n]

/-- The same decomposition for sums restricted to a predicate on outer edges. -/
lemma sum_filter_outerEdges_eq_sides {n : ℕ} {A : Type*} [AddCommMonoid A]
    {P : GridEdge n → Prop} [DecidablePred P] (f : GridEdge n → A) :
    ∑ e ∈ (outerEdges n).filter P, f e =
      ∑ e ∈ (eastRowEdges n 0).filter P, f e +
      ∑ e ∈ (northColumnEdges n (Fin.last (n + 1))).filter P, f e +
      ∑ e ∈ (westRowEdges n (Fin.last (n + 1))).filter P, f e +
      ∑ e ∈ (southColumnEdges n 0).filter P, f e := by
  simp only [Finset.sum_filter]
  exact sum_outerEdges_eq_sides (fun e => if P e then f e else 0)

/-- The total sign change on outer boundary edges of the good cell set is even. -/
theorem sum_outerBoundary_goodCellSet_eq_zero
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {n : ℕ} {H : UnitSquare → X} (hH : Continuous H)
    (hgrid : ∀ c : GridCell n,
      (∃ p ∈ cellSet n c, H p ∈
        halfArcCollarMid C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen) →
      IsGoodCell H (halfArcCollarRange C s0 Pmin Γ hΓmem) n c) :
    ∑ e ∈ (badBoundaryEdges n (goodCellSet H
        (halfArcCollarRange C s0 Pmin Γ hΓmem) n)).filter
          (fun e => e ∈ outerEdges n),
        edgeSignChange (vertexBoolSign
          (halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H)) e =
      0 := by
  refine even_outer_boundary_edgeSignChange _ _ ?_
  intro e he hnotOuter
  exact goodCell_innerBoundary_edgeSignChange_eq_zero C s0 Pmin Γ hΓmem
    hΓcont hΓinj hΓopen hH hgrid he hnotOuter

/-- One-crossing obstruction on the good cell set with an arbitrary pattern of bad top
cells: the bottom side is good and contributes `1`, while the good boundary edges on the
top, right, and left sides contribute `0`. -/
theorem outerBoundary_goodCell_one_crossing_obstruction
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {n : ℕ} {H : UnitSquare → X} (hH : Continuous H)
    (hgrid : ∀ c : GridCell n,
      (∃ p ∈ cellSet n c, H p ∈
        halfArcCollarMid C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen) →
      IsGoodCell H (halfArcCollarRange C s0 Pmin Γ hΓmem) n c)
    (hbot : eastRowEdges n 0 ⊆ badBoundaryEdges n (goodCellSet H
      (halfArcCollarRange C s0 Pmin Γ hΓmem) n))
    (hbotSum : ∑ e ∈ eastRowEdges n 0, edgeSignChange (vertexBoolSign
      (halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H)) e = 1)
    (hright : ∀ e ∈ northColumnEdges n (Fin.last (n + 1)),
      e ∈ badBoundaryEdges n (goodCellSet H
        (halfArcCollarRange C s0 Pmin Γ hΓmem) n) →
      edgeSignChange (vertexBoolSign
        (halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H)) e = 0)
    (htop : ∀ e ∈ westRowEdges n (Fin.last (n + 1)),
      e ∈ badBoundaryEdges n (goodCellSet H
        (halfArcCollarRange C s0 Pmin Γ hΓmem) n) →
      edgeSignChange (vertexBoolSign
        (halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H)) e = 0)
    (hleft : ∀ e ∈ southColumnEdges n 0,
      e ∈ badBoundaryEdges n (goodCellSet H
        (halfArcCollarRange C s0 Pmin Γ hΓmem) n) →
      edgeSignChange (vertexBoolSign
        (halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H)) e = 0) :
    False := by
  classical
  let S : Finset (GridCell n) := goodCellSet H
    (halfArcCollarRange C s0 Pmin Γ hΓmem) n
  let σ : GridVertex n → ZMod 2 := vertexBoolSign
    (halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H)
  let P : GridEdge n → Prop := fun e => e ∈ badBoundaryEdges n S
  have hzero := sum_outerBoundary_goodCellSet_eq_zero C s0 Pmin Γ hΓmem
    hΓcont hΓinj hΓopen hH hgrid
  have hfilter : (outerEdges n).filter P =
      (badBoundaryEdges n S).filter (fun e => e ∈ outerEdges n) := by
    ext e
    simp [P, and_comm]
  rw [← hfilter] at hzero
  change ∑ e ∈ (outerEdges n).filter P, edgeSignChange σ e = 0 at hzero
  rw [sum_filter_outerEdges_eq_sides (P := P) (fun e => edgeSignChange σ e)] at hzero
  have hbotfilter : (eastRowEdges n 0).filter P = eastRowEdges n 0 := by
    ext e
    constructor
    · intro he
      exact (Finset.mem_filter.mp he).1
    · intro he
      exact Finset.mem_filter.mpr ⟨he, hbot he⟩
  have hrightsum : ∑ e ∈ (northColumnEdges n (Fin.last (n + 1))).filter P,
      edgeSignChange σ e = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heSide, heB⟩
    exact hright e heSide heB
  have htopsum : ∑ e ∈ (westRowEdges n (Fin.last (n + 1))).filter P,
      edgeSignChange σ e = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heSide, heB⟩
    exact htop e heSide heB
  have hleftsum : ∑ e ∈ (southColumnEdges n 0).filter P,
      edgeSignChange σ e = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heSide, heB⟩
    exact hleft e heSide heB
  rw [hbotfilter, hrightsum, htopsum, hleftsum, hbotSum] at hzero
  exact (by decide : (1 : ZMod 2) ≠ 0) hzero

end OuterBoundarySideSums


section PathHomotopyCollarEnds

/-- Edge sign change vanishes when the signed collar coordinate along the edge is a
constant strictly outside the middle band. -/
lemma edgeSignChange_halfArcCollarVertexSignGlobal_eq_zero_of_value
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {n : ℕ} {H : UnitSquare → X} (hH : Continuous H)
    (e : GridEdge n)
    (hUedge : ∀ t : unitInterval, H (gridEdgePath e t) ∈
      halfArcCollarRange C s0 Pmin Γ hΓmem)
    {c : ℝ}
    (hS : ∀ t : unitInterval,
      halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
        ⟨H (gridEdgePath e t), hUedge t⟩ = c)
    (hc : halfArcCollarEta C s0 / 4 < |c|) :
    edgeSignChange (vertexBoolSign
      (halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H)) e = 0 := by
  apply edgeSignChange_halfArcCollarVertexSignGlobal_eq_zero C s0 Pmin Γ hΓmem
    hΓcont hΓinj hΓopen hH e hUedge
  intro t
  rw [hS t]
  exact hc

/-- On every grid edge of the left side, the square map from a homotopy starting at the
vertical collar path is constant at the negative collar endpoint, so its sign change is
zero. -/
lemma edgeSignChange_pathHomotopySquareMap_left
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
    {p_rem : Path (halfArcCollarNegPoint C s0 Pmin Γ hΓmem z)
      (halfArcCollarPosPoint C s0 Pmin Γ hΓmem z)}
    (F : Path.Homotopy (halfArcCollarVerticalPath C s0 Pmin Γ hΓmem hΓcont z) p_rem)
    {n : ℕ} (j : Fin (n + 1)) :
    edgeSignChange (vertexBoolSign
      (halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
        (pathHomotopySquareMap F)))
      (GridEdge.south (0 : Fin (n + 2)) j) = 0 := by
  let H := pathHomotopySquareMap F
  have hH : Continuous H := continuous_pathHomotopySquareMap F
  have hnegRange : halfArcCollarNegPoint C s0 Pmin Γ hΓmem z ∈
      Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem) := by
    simpa [halfArcCollarRange] using
      halfArcCollarNegPoint_mem C s0 Pmin Γ hΓmem z
  have hnegS : halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      ⟨halfArcCollarNegPoint C s0 Pmin Γ hΓmem z, hnegRange⟩ =
      -(halfArcCollarEta C s0 / 2) := by
    simpa [halfArcCollarNegPoint, collarNegHalf] using
      halfArcCollarS_map C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
        (z, collarNegHalf (halfArcCollarEta C s0) (halfArcCollarEta_pos C s0))
  have hUedge : ∀ t : unitInterval,
      H (gridEdgePath (GridEdge.south (0 : Fin (n + 2)) j) t) ∈
        halfArcCollarRange C s0 Pmin Γ hΓmem := by
    intro t
    change pathHomotopySquareMap F
      (gridEdgePath (GridEdge.south (0 : Fin (n + 2)) j) t) ∈
        halfArcCollarRange C s0 Pmin Γ hΓmem
    rw [pathHomotopySquareMap_edgePath_left F j t]
    exact halfArcCollarNegPoint_mem C s0 Pmin Γ hΓmem z
  have hS : ∀ t : unitInterval,
      halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
        ⟨H (gridEdgePath (GridEdge.south (0 : Fin (n + 2)) j) t), hUedge t⟩ =
        -(halfArcCollarEta C s0 / 2) := by
    intro t
    have hsub : (⟨H (gridEdgePath (GridEdge.south (0 : Fin (n + 2)) j) t),
        hUedge t⟩ : ↥(Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem))) =
        ⟨halfArcCollarNegPoint C s0 Pmin Γ hΓmem z, hnegRange⟩ := by
      apply Subtype.ext
      change pathHomotopySquareMap F
        (gridEdgePath (GridEdge.south (0 : Fin (n + 2)) j) t) =
          halfArcCollarNegPoint C s0 Pmin Γ hΓmem z
      exact pathHomotopySquareMap_edgePath_left F j t
    rw [hsub, hnegS]
  have hη := halfArcCollarEta_pos C s0
  have hc : halfArcCollarEta C s0 / 4 <
      |-(halfArcCollarEta C s0 / 2)| := by
    rw [abs_neg, abs_of_pos (by linarith)]
    linarith
  exact edgeSignChange_halfArcCollarVertexSignGlobal_eq_zero_of_value C s0 Pmin Γ hΓmem
    hΓcont hΓinj hΓopen hH _ hUedge hS hc

/-- On every grid edge of the right side, the square map from a homotopy starting at the
vertical collar path is constant at the positive collar endpoint, so its sign change is
zero. -/
lemma edgeSignChange_pathHomotopySquareMap_right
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
    {p_rem : Path (halfArcCollarNegPoint C s0 Pmin Γ hΓmem z)
      (halfArcCollarPosPoint C s0 Pmin Γ hΓmem z)}
    (F : Path.Homotopy (halfArcCollarVerticalPath C s0 Pmin Γ hΓmem hΓcont z) p_rem)
    {n : ℕ} (j : Fin (n + 1)) :
    edgeSignChange (vertexBoolSign
      (halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
        (pathHomotopySquareMap F)))
      (GridEdge.north (Fin.last (n + 1)) j) = 0 := by
  let H := pathHomotopySquareMap F
  have hH : Continuous H := continuous_pathHomotopySquareMap F
  have hposRange : halfArcCollarPosPoint C s0 Pmin Γ hΓmem z ∈
      Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem) := by
    simpa [halfArcCollarRange] using
      halfArcCollarPosPoint_mem C s0 Pmin Γ hΓmem z
  have hposS : halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      ⟨halfArcCollarPosPoint C s0 Pmin Γ hΓmem z, hposRange⟩ =
      halfArcCollarEta C s0 / 2 := by
    simpa [halfArcCollarPosPoint, collarPosHalf] using
      halfArcCollarS_map C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
        (z, collarPosHalf (halfArcCollarEta C s0) (halfArcCollarEta_pos C s0))
  have hUedge : ∀ t : unitInterval,
      H (gridEdgePath (GridEdge.north (Fin.last (n + 1)) j) t) ∈
        halfArcCollarRange C s0 Pmin Γ hΓmem := by
    intro t
    change pathHomotopySquareMap F
      (gridEdgePath (GridEdge.north (Fin.last (n + 1)) j) t) ∈
        halfArcCollarRange C s0 Pmin Γ hΓmem
    rw [pathHomotopySquareMap_edgePath_right F j t]
    exact halfArcCollarPosPoint_mem C s0 Pmin Γ hΓmem z
  have hS : ∀ t : unitInterval,
      halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
        ⟨H (gridEdgePath (GridEdge.north (Fin.last (n + 1)) j) t), hUedge t⟩ =
        halfArcCollarEta C s0 / 2 := by
    intro t
    have hsub : (⟨H (gridEdgePath (GridEdge.north (Fin.last (n + 1)) j) t),
        hUedge t⟩ : ↥(Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem))) =
        ⟨halfArcCollarPosPoint C s0 Pmin Γ hΓmem z, hposRange⟩ := by
      apply Subtype.ext
      change pathHomotopySquareMap F
        (gridEdgePath (GridEdge.north (Fin.last (n + 1)) j) t) =
          halfArcCollarPosPoint C s0 Pmin Γ hΓmem z
      exact pathHomotopySquareMap_edgePath_right F j t
    rw [hsub, hposS]
  have hη := halfArcCollarEta_pos C s0
  have hc : halfArcCollarEta C s0 / 4 <
      |halfArcCollarEta C s0 / 2| := by
    rw [abs_of_pos (by linarith)]
    linarith
  exact edgeSignChange_halfArcCollarVertexSignGlobal_eq_zero_of_value C s0 Pmin Γ hΓmem
    hΓcont hΓinj hΓopen hH _ hUedge hS hc

end PathHomotopyCollarEnds


/-- On a top-side grid edge, the square map from a homotopy starting at the vertical
collar path is the target path; if that target path stays in the collar range and avoids
the middle band along the edge, the edge sign change is zero. -/
lemma edgeSignChange_pathHomotopySquareMap_top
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
    {p_rem : Path (halfArcCollarNegPoint C s0 Pmin Γ hΓmem z)
      (halfArcCollarPosPoint C s0 Pmin Γ hΓmem z)}
    (F : Path.Homotopy (halfArcCollarVerticalPath C s0 Pmin Γ hΓmem hΓcont z) p_rem)
    {n : ℕ} (i : Fin (n + 1))
    (hUedge : ∀ t : unitInterval,
      p_rem (unitIntervalPath (gridCoord n i.succ) (gridCoord n i.castSucc) t) ∈
        halfArcCollarRange C s0 Pmin Γ hΓmem)
    (havoid : ∀ t : unitInterval,
      halfArcCollarEta C s0 / 4 <
        |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          ⟨p_rem (unitIntervalPath (gridCoord n i.succ) (gridCoord n i.castSucc) t),
            hUedge t⟩|) :
    edgeSignChange (vertexBoolSign
      (halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
        (pathHomotopySquareMap F)))
      (GridEdge.west i (Fin.last (n + 1))) = 0 := by
  let H := pathHomotopySquareMap F
  have hH : Continuous H := continuous_pathHomotopySquareMap F
  have hU : ∀ t : unitInterval,
      H (gridEdgePath (GridEdge.west i (Fin.last (n + 1))) t) ∈
        halfArcCollarRange C s0 Pmin Γ hΓmem := by
    intro t
    change pathHomotopySquareMap F
      (gridEdgePath (GridEdge.west i (Fin.last (n + 1))) t) ∈
        halfArcCollarRange C s0 Pmin Γ hΓmem
    rw [pathHomotopySquareMap_edgePath_top F i t]
    exact hUedge t
  have havoidH : ∀ t : unitInterval,
      halfArcCollarEta C s0 / 4 <
        |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
          ⟨H (gridEdgePath (GridEdge.west i (Fin.last (n + 1))) t), hU t⟩| := by
    intro t
    have hEq : H (gridEdgePath (GridEdge.west i (Fin.last (n + 1))) t) =
        p_rem (unitIntervalPath (gridCoord n i.succ) (gridCoord n i.castSucc) t) := by
      change pathHomotopySquareMap F
        (gridEdgePath (GridEdge.west i (Fin.last (n + 1))) t) =
          p_rem (unitIntervalPath (gridCoord n i.succ) (gridCoord n i.castSucc) t)
      exact pathHomotopySquareMap_edgePath_top F i t
    have hremRange : p_rem (unitIntervalPath (gridCoord n i.succ)
        (gridCoord n i.castSucc) t) ∈
        Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem) := by
      simpa [halfArcCollarRange] using hUedge t
    have hsub : (⟨H (gridEdgePath (GridEdge.west i (Fin.last (n + 1))) t), hU t⟩ :
        ↥(Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem))) =
        ⟨p_rem (unitIntervalPath (gridCoord n i.succ) (gridCoord n i.castSucc) t),
          hremRange⟩ := by
      apply Subtype.ext
      exact hEq
    rw [hsub]
    simpa using havoid t
  exact edgeSignChange_halfArcCollarVertexSignGlobal_eq_zero C s0 Pmin Γ hΓmem
    hΓcont hΓinj hΓopen hH _ hU havoidH

/-- At the two bottom corners of the square map of a homotopy starting at the vertical
collar path, the global collar vertex signs are different. -/
lemma pathHomotopySquareMap_bottom_corner_signs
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
    {p_rem : Path (halfArcCollarNegPoint C s0 Pmin Γ hΓmem z)
      (halfArcCollarPosPoint C s0 Pmin Γ hΓmem z)}
    (F : Path.Homotopy (halfArcCollarVerticalPath C s0 Pmin Γ hΓmem hΓcont z) p_rem)
    {n : ℕ} :
    halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
        (pathHomotopySquareMap F)
        ((0 : Fin (n + 2)), (0 : Fin (n + 2))) ≠
      halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
        (pathHomotopySquareMap F)
        (Fin.last (n + 1), (0 : Fin (n + 2))) := by
  let H := pathHomotopySquareMap F
  have hpt0 : gridPoint n ((0 : Fin (n + 2)), (0 : Fin (n + 2))) = (0, 0) := by
    change (gridCoord n 0, gridCoord n 0) = (0, 0)
    apply Prod.ext
    · exact gridCoord_zero n
    · exact gridCoord_zero n
  have hpt1 : gridPoint n (Fin.last (n + 1), (0 : Fin (n + 2))) = (1, 0) := by
    change (gridCoord n (Fin.last (n + 1)), gridCoord n 0) = (1, 0)
    apply Prod.ext
    · exact gridCoord_last n
    · exact gridCoord_zero n
  have hH0 : H (gridPoint n ((0 : Fin (n + 2)), (0 : Fin (n + 2)))) =
      halfArcCollarNegPoint C s0 Pmin Γ hΓmem z := by
    change pathHomotopySquareMap F
      (gridPoint n ((0 : Fin (n + 2)), (0 : Fin (n + 2)))) = _
    rw [hpt0]
    rw [pathHomotopySquareMap_bottom]
    exact (halfArcCollarVerticalPath C s0 Pmin Γ hΓmem hΓcont z).source
  have hH1 : H (gridPoint n (Fin.last (n + 1), (0 : Fin (n + 2)))) =
      halfArcCollarPosPoint C s0 Pmin Γ hΓmem z := by
    change pathHomotopySquareMap F
      (gridPoint n (Fin.last (n + 1), (0 : Fin (n + 2)))) = _
    rw [hpt1]
    rw [pathHomotopySquareMap_bottom]
    exact (halfArcCollarVerticalPath C s0 Pmin Γ hΓmem hΓcont z).target
  have hmem0 : H (gridPoint n ((0 : Fin (n + 2)), (0 : Fin (n + 2)))) ∈
      halfArcCollarRange C s0 Pmin Γ hΓmem := by
    rw [hH0]
    exact halfArcCollarNegPoint_mem C s0 Pmin Γ hΓmem z
  have hmem1 : H (gridPoint n (Fin.last (n + 1), (0 : Fin (n + 2)))) ∈
      halfArcCollarRange C s0 Pmin Γ hΓmem := by
    rw [hH1]
    exact halfArcCollarPosPoint_mem C s0 Pmin Γ hΓmem z
  have hnegRange : halfArcCollarNegPoint C s0 Pmin Γ hΓmem z ∈
      Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem) := by
    simpa [halfArcCollarRange] using halfArcCollarNegPoint_mem C s0 Pmin Γ hΓmem z
  have hposRange : halfArcCollarPosPoint C s0 Pmin Γ hΓmem z ∈
      Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem) := by
    simpa [halfArcCollarRange] using halfArcCollarPosPoint_mem C s0 Pmin Γ hΓmem z
  have hS0 : halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      ⟨H (gridPoint n ((0 : Fin (n + 2)), (0 : Fin (n + 2)))), hmem0⟩ =
      -(halfArcCollarEta C s0 / 2) := by
    have hsub : (⟨H (gridPoint n ((0 : Fin (n + 2)), (0 : Fin (n + 2)))), hmem0⟩ :
        ↥(Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem))) =
        ⟨halfArcCollarNegPoint C s0 Pmin Γ hΓmem z, hnegRange⟩ := by
      apply Subtype.ext
      exact hH0
    rw [hsub]
    simpa [halfArcCollarNegPoint, collarNegHalf] using
      halfArcCollarS_map C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
        (z, collarNegHalf (halfArcCollarEta C s0) (halfArcCollarEta_pos C s0))
  have hS1 : halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      ⟨H (gridPoint n (Fin.last (n + 1), (0 : Fin (n + 2)))), hmem1⟩ =
      halfArcCollarEta C s0 / 2 := by
    have hsub : (⟨H (gridPoint n (Fin.last (n + 1), (0 : Fin (n + 2)))), hmem1⟩ :
        ↥(Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem))) =
        ⟨halfArcCollarPosPoint C s0 Pmin Γ hΓmem z, hposRange⟩ := by
      apply Subtype.ext
      exact hH1
    rw [hsub]
    simpa [halfArcCollarPosPoint, collarPosHalf] using
      halfArcCollarS_map C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
        (z, collarPosHalf (halfArcCollarEta C s0) (halfArcCollarEta_pos C s0))
  have hleft : halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H
      ((0 : Fin (n + 2)), (0 : Fin (n + 2))) = false := by
    apply halfArcCollarVertexSignGlobal_eq_false_of_S_neg C s0 Pmin Γ hΓmem
      hΓcont hΓinj hΓopen hmem0
    rw [hS0]
    have hη := halfArcCollarEta_pos C s0
    linarith
  have hright : halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H
      (Fin.last (n + 1), (0 : Fin (n + 2))) = true := by
    apply halfArcCollarVertexSignGlobal_eq_true_of_S_nonneg C s0 Pmin Γ hΓmem
      hΓcont hΓinj hΓopen hmem1
    rw [hS1]
    have hη := halfArcCollarEta_pos C s0
    linarith
  rw [hleft, hright]
  decide


section BottomBoundarySignSum

/-- Additive version of `qPathWeight_eastRowPath`: the sum over the edges traversed by an
east row path is the sum over the corresponding row of east edges. -/
lemma sum_map_qPathEdges_eastRowPath {n : ℕ} {A : Type*} [AddCommMonoid A]
    (f : GridEdge n → A) (j : Fin (n + 2)) :
    ∀ (k : ℕ) (hk : k ≤ n + 1),
      ((qPathEdges (eastRowPath n j k hk)).map f).sum =
        ∑ i : Fin k, f (GridEdge.east (Fin.castLE hk i) j) := by
  intro k
  induction k with
  | zero =>
      intro hk
      simp [eastRowPath]
  | succ k ih =>
      intro hk
      have hk' : k ≤ n := by omega
      have hkle : k ≤ n + 1 := Nat.le_of_succ_le hk
      rw [show eastRowPath n j (k + 1) hk =
          (eastRowPath n j k hkle).cons
            (GridArrow.east (n := n) ⟨k, Nat.lt_succ_of_le hk'⟩ j) from rfl]
      rw [qPathEdges_cons, List.map_append, List.sum_append, ih hkle,
        Fin.sum_univ_castSucc]
      simp only [GridEdge.ofArrow]
      congr 1
      · simp only [List.map_singleton, List.sum_singleton]
        apply congrArg f
        congr 1

lemma sum_outerBottomEdgesList_eq_sum_eastRowEdges {n : ℕ} {A : Type*} [AddCommMonoid A]
    (f : GridEdge n → A) :
    ((outerBottomEdgesList n).map f).sum =
      ∑ e ∈ eastRowEdges n 0, f e := by
  unfold outerBottomEdgesList outerBottomPath
  rw [sum_map_qPathEdges_eastRowPath f 0 (n + 1) le_rfl]
  unfold eastRowEdges
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
  · intro i _ k _ h
    simpa using h

/-- The bottom boundary sign-change sum telescopes to the Boolean sign change between the
two bottom corners. -/
lemma sum_eastRowEdges_edgeSignChange_eq_boolChangeZMod {n : ℕ}
    (b : GridVertex n → Bool) :
    ∑ e ∈ eastRowEdges n 0, edgeSignChange (vertexBoolSign b) e =
      boolChangeZMod (b ((0 : Fin (n + 2)), (0 : Fin (n + 2))))
        (b (Fin.last (n + 1), (0 : Fin (n + 2)))) := by
  rw [← sum_outerBottomEdgesList_eq_sum_eastRowEdges]
  rw [sum_map_edgeSignChange_eq_boolChangeZMod b (edgeWalkFrom_outerBottomEdgesList n)]

/-- For the square map of a homotopy starting at the vertical collar path, the total sign
change on the bottom side is `1`. -/
lemma sum_eastRowEdges_pathHomotopySquareMap_bottom_eq_one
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
    {p_rem : Path (halfArcCollarNegPoint C s0 Pmin Γ hΓmem z)
      (halfArcCollarPosPoint C s0 Pmin Γ hΓmem z)}
    (F : Path.Homotopy (halfArcCollarVerticalPath C s0 Pmin Γ hΓmem hΓcont z) p_rem)
    {n : ℕ} :
    ∑ e ∈ eastRowEdges n 0, edgeSignChange (vertexBoolSign
      (halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
        (pathHomotopySquareMap F))) e = 1 := by
  let b : GridVertex n → Bool :=
    halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      (n := n) (pathHomotopySquareMap F)
  rw [sum_eastRowEdges_edgeSignChange_eq_boolChangeZMod b]
  have hdiff := pathHomotopySquareMap_bottom_corner_signs C s0 Pmin Γ hΓmem
    hΓcont hΓinj hΓopen z F (n := n)
  have hdiff' : b ((0 : Fin (n + 2)), (0 : Fin (n + 2))) ≠
      b (Fin.last (n + 1), (0 : Fin (n + 2))) := by
    simpa [b] using hdiff
  cases hb0 : b ((0 : Fin (n + 2)), (0 : Fin (n + 2))) <;>
    cases hb1 : b (Fin.last (n + 1), (0 : Fin (n + 2))) <;>
    simp_all [boolChangeZMod]

end BottomBoundarySignSum


/-- Top-side sign-change vanishing in terms of actual top-edge membership and a geometric
avoidance hypothesis on the target path. -/
lemma edgeSignChange_pathHomotopySquareMap_top_of_mem_badBoundary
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
    {p_rem : Path (halfArcCollarNegPoint C s0 Pmin Γ hΓmem z)
      (halfArcCollarPosPoint C s0 Pmin Γ hΓmem z)}
    (F : Path.Homotopy (halfArcCollarVerticalPath C s0 Pmin Γ hΓmem hΓcont z) p_rem)
    {n : ℕ}
    (hgeoTop : ∀ i : Fin (n + 1),
      GridEdge.west i (Fin.last (n + 1)) ∈ badBoundaryEdges n (goodCellSet
        (pathHomotopySquareMap F)
        (halfArcCollarRange C s0 Pmin Γ hΓmem) n) →
      ∃ (hU : ∀ t : unitInterval,
        p_rem (unitIntervalPath (gridCoord n i.succ) (gridCoord n i.castSucc) t) ∈
          halfArcCollarRange C s0 Pmin Γ hΓmem),
        ∀ t : unitInterval,
          halfArcCollarEta C s0 / 4 <
            |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
              ⟨p_rem (unitIntervalPath (gridCoord n i.succ) (gridCoord n i.castSucc) t),
                hU t⟩|)
    {e : GridEdge n} (heSide : e ∈ westRowEdges n (Fin.last (n + 1)))
    (heB : e ∈ badBoundaryEdges n (goodCellSet (pathHomotopySquareMap F)
      (halfArcCollarRange C s0 Pmin Γ hΓmem) n)) :
    edgeSignChange (vertexBoolSign
      (halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
        (pathHomotopySquareMap F))) e = 0 := by
  cases e with
  | east i j => simp [westRowEdges] at heSide
  | north i j => simp [westRowEdges] at heSide
  | west i j =>
      simp only [mem_westRowEdges] at heSide
      rw [heSide] at heB ⊢
      rcases hgeoTop i heB with ⟨hUedge, havoid⟩
      exact edgeSignChange_pathHomotopySquareMap_top C s0 Pmin Γ hΓmem
        hΓcont hΓinj hΓopen z F i hUedge havoid
  | south i j => simp [westRowEdges] at heSide

/-- Good-cell one-crossing obstruction for the square map of a homotopy starting at the
vertical collar path: the left, right, and bottom sides are handled automatically, the
bottom sign sum is `1`, and the top side only requires the geometric avoidance hypothesis
on the edges that are actually in the good-cell boundary. -/
theorem pathHomotopySquareMap_goodCell_obstruction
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
    {p_rem : Path (halfArcCollarNegPoint C s0 Pmin Γ hΓmem z)
      (halfArcCollarPosPoint C s0 Pmin Γ hΓmem z)}
    (F : Path.Homotopy (halfArcCollarVerticalPath C s0 Pmin Γ hΓmem hΓcont z) p_rem)
    {n : ℕ}
    (hgrid : ∀ c : GridCell n,
      (∃ p ∈ cellSet n c, pathHomotopySquareMap F p ∈
        halfArcCollarMid C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen) →
      IsGoodCell (pathHomotopySquareMap F)
        (halfArcCollarRange C s0 Pmin Γ hΓmem) n c)
    (hbot : eastRowEdges n 0 ⊆ badBoundaryEdges n (goodCellSet
      (pathHomotopySquareMap F)
      (halfArcCollarRange C s0 Pmin Γ hΓmem) n))
    (hgeoTop : ∀ i : Fin (n + 1),
      GridEdge.west i (Fin.last (n + 1)) ∈ badBoundaryEdges n (goodCellSet
        (pathHomotopySquareMap F)
        (halfArcCollarRange C s0 Pmin Γ hΓmem) n) →
      ∃ (hU : ∀ t : unitInterval,
        p_rem (unitIntervalPath (gridCoord n i.succ) (gridCoord n i.castSucc) t) ∈
          halfArcCollarRange C s0 Pmin Γ hΓmem),
        ∀ t : unitInterval,
          halfArcCollarEta C s0 / 4 <
            |halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
              ⟨p_rem (unitIntervalPath (gridCoord n i.succ) (gridCoord n i.castSucc) t),
                hU t⟩|) :
    False := by
  classical
  let H := pathHomotopySquareMap F
  have hH : Continuous H := continuous_pathHomotopySquareMap F
  have hbotSum : ∑ e ∈ eastRowEdges n 0, edgeSignChange (vertexBoolSign
      (halfArcCollarVertexSignGlobal C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen H)) e = 1 :=
    sum_eastRowEdges_pathHomotopySquareMap_bottom_eq_one C s0 Pmin Γ hΓmem
      hΓcont hΓinj hΓopen z F (n := n)
  apply outerBoundary_goodCell_one_crossing_obstruction C s0 Pmin Γ hΓmem
    hΓcont hΓinj hΓopen hH hgrid hbot hbotSum
  · intro e heSide heB
    cases e with
    | north i j =>
        simp only [mem_northColumnEdges] at heSide
        rw [heSide]
        exact edgeSignChange_pathHomotopySquareMap_right C s0 Pmin Γ hΓmem
          hΓcont hΓinj hΓopen z F j
    | east i j => simp [northColumnEdges] at heSide
    | west i j => simp [northColumnEdges] at heSide
    | south i j => simp [northColumnEdges] at heSide
  · intro e heSide heB
    exact edgeSignChange_pathHomotopySquareMap_top_of_mem_badBoundary C s0 Pmin Γ hΓmem
      hΓcont hΓinj hΓopen z F hgeoTop heSide heB
  · intro e heSide heB
    cases e with
    | south i j =>
        simp only [mem_southColumnEdges] at heSide
        rw [heSide]
        exact edgeSignChange_pathHomotopySquareMap_left C s0 Pmin Γ hΓmem
          hΓcont hΓinj hΓopen z F j
    | east i j => simp [southColumnEdges] at heSide
    | north i j => simp [southColumnEdges] at heSide
    | west i j => simp [southColumnEdges] at heSide

end RiemannSurface

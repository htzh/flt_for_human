/-
# Finite square-grid factorization for loop transport

This module develops the elementary grid layer of Plan A Step 2 for the
exhaustion splitting theorem.  It defines the finite square grid on the unit
square `[0,1]²`, good and bad cells for a continuous map `H` and a region `X`,
the oriented grid edges and cell boundary walks, and the transport
factorization for an abelian locally constant cocycle.

The geometric content is deliberately separated from the cocycle algebra:
`GridFactorization` does not use a general Jordan curve theorem.  The planar
part is a finite grid/cell boundary identity, and the remaining topology is
isolated in the boundary-separation step (Step 3).
-/
module

public import Reserve.RiemannSurface.CocycleTransport
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Tactic.Group
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

@[expose] public section

set_option autoImplicit false

open scoped Topology BigOperators

noncomputable section

namespace RiemannSurface

universe uZ uI uG

/-- The unit square `[0,1] × [0,1]`. -/
abbrev UnitSquare : Type := unitInterval × unitInterval

/-- A vertex of the `(n+1) × (n+1)` square grid, i.e. a point with coordinates
`i/(n+1), j/(n+1)`. -/
abbrev GridVertex (n : ℕ) : Type := Fin (n + 2) × Fin (n + 2)

/-- A grid cell of the `(n+1) × (n+1)` square grid. -/
abbrev GridCell (n : ℕ) : Type := Fin (n + 1) × Fin (n + 1)

/-- The coordinate of a grid point in the unit interval. -/
def gridCoord (n : ℕ) (i : Fin (n + 2)) : unitInterval :=
  ⟨(i.val : ℝ) / (n + 1), by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) (by positivity)
    · rw [div_le_one (by positivity)]
      exact_mod_cast Nat.le_of_lt_succ i.isLt⟩

/-- The point of the unit square corresponding to a grid vertex. -/
abbrev gridPoint (n : ℕ) (v : GridVertex n) : UnitSquare :=
  (gridCoord n v.1, gridCoord n v.2)

/-- The closed square cell with lower-left corner `(i,j)`. -/
def cellSet (n : ℕ) (c : GridCell n) : Set UnitSquare :=
  {p | (gridCoord n c.1.castSucc : ℝ) ≤ (p.1 : ℝ) ∧
      (p.1 : ℝ) ≤ (gridCoord n c.1.succ : ℝ) ∧
      (gridCoord n c.2.castSucc : ℝ) ≤ (p.2 : ℝ) ∧
      (p.2 : ℝ) ≤ (gridCoord n c.2.succ : ℝ)}

/-- A cell is good if its image under `H` lies in `X`. -/
def IsGoodCell {Y : Type*} [TopologicalSpace Y] (H : UnitSquare → Y) (X : Set Y)
    (n : ℕ) (c : GridCell n) : Prop :=
  ∀ p ∈ cellSet n c, H p ∈ X

/-- A cell is bad if it meets `H⁻¹(Y \ X)`. -/
def IsBadCell {Y : Type*} [TopologicalSpace Y] (H : UnitSquare → Y) (X : Set Y)
    (n : ℕ) (c : GridCell n) : Prop :=
  ∃ p ∈ cellSet n c, H p ∉ X

/-- The good/bad alternative for a cell. -/
lemma isGoodCell_iff_not_isBadCell {Y : Type*} [TopologicalSpace Y]
    (H : UnitSquare → Y) (X : Set Y) (n : ℕ) (c : GridCell n) :
    IsGoodCell H X n c ↔ ¬ IsBadCell H X n c := by
  unfold IsGoodCell IsBadCell
  constructor
  · intro hgood ⟨p, hp, hpX⟩
    exact hpX (hgood p hp)
  · intro hbad p hp
    by_contra hpX
    exact hbad ⟨p, hp, hpX⟩

/-- Oriented edges of the square grid.  Endpoints are definitionally the
expected grid vertices (avoiding casts in the path combinators). -/
inductive GridArrow (n : ℕ) : GridVertex n → GridVertex n → Type
  | east (i : Fin (n + 1)) (j : Fin (n + 2)) :
      GridArrow n (i.castSucc, j) (i.succ, j)
  | north (i : Fin (n + 2)) (j : Fin (n + 1)) :
      GridArrow n (i, j.castSucc) (i, j.succ)
  | west (i : Fin (n + 1)) (j : Fin (n + 2)) :
      GridArrow n (i.succ, j) (i.castSucc, j)
  | south (i : Fin (n + 2)) (j : Fin (n + 1)) :
      GridArrow n (i, j.succ) (i, j.castSucc)

/-- The grid graph as a quiver. -/
instance gridQuiver (n : ℕ) : Quiver (GridVertex n) :=
  ⟨GridArrow n⟩

/-- Reversing an oriented grid edge. -/
def GridArrow.reverse {n : ℕ} {v w : GridVertex n} :
    GridArrow n v w → GridArrow n w v
  | .east i j => .west i j
  | .north i j => .south i j
  | .west i j => .east i j
  | .south i j => .north i j

@[simp] lemma GridArrow.reverse_reverse {n : ℕ} {v w : GridVertex n}
    (e : GridArrow n v w) : e.reverse.reverse = e := by
  cases e <;> rfl

/-- The bottom edge of a cell, oriented left to right. -/
def cellBottom (n : ℕ) (c : GridCell n) :
    GridArrow n (c.1.castSucc, c.2.castSucc) (c.1.succ, c.2.castSucc) :=
  GridArrow.east c.1 c.2.castSucc

/-- The right edge of a cell, oriented bottom to top. -/
def cellRight (n : ℕ) (c : GridCell n) :
    GridArrow n (c.1.succ, c.2.castSucc) (c.1.succ, c.2.succ) :=
  GridArrow.north c.1.succ c.2

/-- The top edge of a cell, oriented right to left. -/
def cellTop (n : ℕ) (c : GridCell n) :
    GridArrow n (c.1.succ, c.2.succ) (c.1.castSucc, c.2.succ) :=
  GridArrow.west c.1 c.2.succ

/-- The left edge of a cell, oriented top to bottom. -/
def cellLeft (n : ℕ) (c : GridCell n) :
    GridArrow n (c.1.castSucc, c.2.succ) (c.1.castSucc, c.2.castSucc) :=
  GridArrow.south c.1.castSucc c.2

/-- The counterclockwise boundary walk of a cell. -/
def cellPath (n : ℕ) (c : GridCell n) :
    Quiver.Path (c.1.castSucc, c.2.castSucc) (c.1.castSucc, c.2.castSucc) :=
  (((Quiver.Path.nil.cons (cellBottom n c)).cons (cellRight n c)).cons
    (cellTop n c)).cons (cellLeft n c)

/-- Linear interpolation in the unit interval. -/
def unitIntervalPath (a b : unitInterval) : Path a b where
  toFun t := ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ), by
    constructor
    · have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have ha0 : (0 : ℝ) ≤ (a : ℝ) := a.2.1
      have ha1 : (a : ℝ) ≤ 1 := a.2.2
      have hb0 : (0 : ℝ) ≤ (b : ℝ) := b.2.1
      have hb1 : (b : ℝ) ≤ 1 := b.2.2
      nlinarith
    · have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have ha0 : (0 : ℝ) ≤ (a : ℝ) := a.2.1
      have ha1 : (a : ℝ) ≤ 1 := a.2.2
      have hb0 : (0 : ℝ) ≤ (b : ℝ) := b.2.1
      have hb1 : (b : ℝ) ≤ 1 := b.2.2
      nlinarith⟩
  continuous_toFun := by
    have hcont : Continuous (fun t : unitInterval =>
        (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ)) := by fun_prop
    exact Continuous.subtype_mk hcont _
  source' := by
    ext
    simp
  target' := by
    ext
    simp

@[simp] lemma unitIntervalPath_symm (a b : unitInterval) :
    (unitIntervalPath a b).symm = unitIntervalPath b a := by
  ext t
  simp [unitIntervalPath, Path.symm]
  ring

/-- The path along an oriented grid edge in the unit square. -/
def gridArrowPath {n : ℕ} {v w : GridVertex n} :
    GridArrow n v w → Path (gridPoint n v) (gridPoint n w)
  | .east i j =>
      (unitIntervalPath (gridCoord n i.castSucc) (gridCoord n i.succ)).prod
        (Path.refl (gridCoord n j))
  | .north i j =>
      (Path.refl (gridCoord n i)).prod
        (unitIntervalPath (gridCoord n j.castSucc) (gridCoord n j.succ))
  | .west i j =>
      (unitIntervalPath (gridCoord n i.succ) (gridCoord n i.castSucc)).prod
        (Path.refl (gridCoord n j))
  | .south i j =>
      (Path.refl (gridCoord n i)).prod
        (unitIntervalPath (gridCoord n j.succ) (gridCoord n j.castSucc))

/-- Mapping a quiver path in the grid graph to a path in the unit square. -/
def gridQuiverPathToPath {n : ℕ} {v : GridVertex n} :
    ∀ {w : GridVertex n}, Quiver.Path v w → Path (gridPoint n v) (gridPoint n w)
  | _, .nil => Path.refl _
  | _, .cons p e => (gridQuiverPathToPath p).trans (gridArrowPath e)

@[simp] lemma gridQuiverPathToPath_nil {n : ℕ} (v : GridVertex n) :
    gridQuiverPathToPath (Quiver.Path.nil : Quiver.Path v v) = Path.refl _ := rfl

/-- The counterclockwise boundary loop of a grid cell in the unit square. -/
def cellBoundaryLoop (n : ℕ) (c : GridCell n) :
    Path (gridPoint n (c.1.castSucc, c.2.castSucc))
      (gridPoint n (c.1.castSucc, c.2.castSucc)) :=
  gridQuiverPathToPath (cellPath n c)

/-- Reversal commutes with products of paths. -/
@[simp] lemma path_prod_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {a₁ a₂ : X} {b₁ b₂ : Y} (γ₁ : Path a₁ a₂) (γ₂ : Path b₁ b₂) :
    (γ₁.prod γ₂).symm = γ₁.symm.prod γ₂.symm := by
  apply Path.ext
  funext t
  rfl

@[simp] lemma gridArrowPath_reverse {n : ℕ} {v w : GridVertex n}
    (e : GridArrow n v w) :
    gridArrowPath e.reverse = (gridArrowPath e).symm := by
  cases e <;>
    simp only [gridArrowPath, GridArrow.reverse]
  all_goals rw [path_prod_symm, unitIntervalPath_symm]
  all_goals simp


section GoodLoop

variable {Z : Type*} [TopologicalSpace Z] {ι : Type*} {U : ι → Set Z}
  {G : Type*} [Group G]

/-- A loop contained in a single member of the cover has trivial cocycle transport.
Indeed, over that cover member the cocycle bundle is trivialized, so the lifted path
has constant fibre coordinate. -/
theorem cocycleTransport_eq_one_of_mem_single
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) (i : ι) {x : Z} (γ : Path x x)
    (hγ : ∀ t, γ t ∈ U i) :
    LocallyConstantCocycle.cocycleTransport hUopen hUcover ω γ = 1 := by
  classical
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let Zb := LocallyConstantCocycle.bundleCore hUopen hUcover ω
  let : TopologicalSpace (Bundle.TotalSpace G Zb.Fiber) := Zb.toTopologicalSpace
  have : FiberBundle G Zb.Fiber := Zb.fiberBundle
  have hcov : IsCoveringMap Zb.proj :=
    LocallyConstantCocycle.cocycleBundleCover hUopen hUcover ω
  let e : Zb.TotalSpace := ⟨x, (1 : G)⟩
  have hstart : γ 0 = Zb.proj e := by
    change γ 0 = x
    exact γ.source
  let Γ : C(unitInterval, Zb.TotalSpace) := hcov.liftPath γ e hstart
  have hΓproj : Zb.proj ∘ Γ = γ := hcov.liftPath_lifts γ e hstart
  have hΓ0 : Γ 0 = e := hcov.liftPath_zero γ e hstart
  let T := Zb.localTriv i
  have hΓmem : ∀ t, Γ t ∈ T.source := by
    intro t
    rw [Zb.mem_localTriv_source]
    change (Γ t).1 ∈ U i
    have hproj := congr_fun hΓproj t
    change (Γ t).1 = γ t at hproj
    rw [hproj]
    exact hγ t
  let φ : unitInterval → G := fun t => (T (Γ t)).2
  have hφcont : Continuous φ := by
    have hTcont : ContinuousOn (fun p : Zb.TotalSpace => T p) T.source :=
      T.continuousOn_toFun
    have hcomp : Continuous (fun t : unitInterval => T (Γ t)) :=
      hTcont.comp_continuous Γ.continuous hΓmem
    exact continuous_snd.comp hcomp
  have hφconst : IsLocallyConstant φ := (IsLocallyConstant.iff_continuous φ).mpr hφcont
  have hφeq : φ 0 = φ 1 := hφconst.apply_eq_of_preconnectedSpace 0 1
  have hpair : T (Γ 1) = T e := by
    apply Prod.ext
    · -- first coordinates
      have h1 := congr_fun hΓproj 1
      change (Γ 1).1 = γ 1 at h1
      change (Γ 1).1 = x
      rw [h1, γ.target]
    · -- second coordinates
      have h0 : φ 0 = (T e).2 := by
        change (T (Γ 0)).2 = (T e).2
        rw [hΓ0]
      exact hφeq.symm.trans h0
  have hΓ1 : Γ 1 = e := by
    have hmem1 : Γ 1 ∈ T.source := hΓmem 1
    have hmem0 : e ∈ T.source := by
      rw [← hΓ0]
      exact hΓmem 0
    calc
      Γ 1 = (T.toOpenPartialHomeomorph).symm (T (Γ 1)) :=
        ((T.toOpenPartialHomeomorph).left_inv hmem1).symm
      _ = (T.toOpenPartialHomeomorph).symm (T e) := by rw [hpair]
      _ = e := (T.toOpenPartialHomeomorph).left_inv hmem0
  have hsnd : (show G from (Γ 1).2) =
      LocallyConstantCocycle.transportFromAux hUopen hUcover ω (1 : G) γ :=
    LocallyConstantCocycle.liftPath_endpoint_snd_eq_transport hUopen hUcover ω (1 : G) γ Γ
      hΓ0 hΓproj
  unfold LocallyConstantCocycle.cocycleTransport LocallyConstantCocycle.cocycleTransportFrom
  rw [← hsnd, hΓ1]

end GoodLoop


section FlatEdges

/-- Non-dependent type of oriented grid edges, used for finite products. -/
inductive GridEdge (n : ℕ) : Type
  | east (i : Fin (n + 1)) (j : Fin (n + 2))
  | north (i : Fin (n + 2)) (j : Fin (n + 1))
  | west (i : Fin (n + 1)) (j : Fin (n + 2))
  | south (i : Fin (n + 2)) (j : Fin (n + 1))
  deriving DecidableEq, Fintype

/-- Start vertex of a grid edge. -/
abbrev GridEdge.start {n : ℕ} : GridEdge n → GridVertex n
  | .east i j => (i.castSucc, j)
  | .north i j => (i, j.castSucc)
  | .west i j => (i.succ, j)
  | .south i j => (i, j.succ)

/-- End vertex of a grid edge. -/
abbrev GridEdge.end {n : ℕ} : GridEdge n → GridVertex n
  | .east i j => (i.succ, j)
  | .north i j => (i, j.succ)
  | .west i j => (i.castSucc, j)
  | .south i j => (i, j.castSucc)

/-- Reversal of a grid edge. -/
abbrev GridEdge.reverse {n : ℕ} : GridEdge n → GridEdge n
  | .east i j => .west i j
  | .north i j => .south i j
  | .west i j => .east i j
  | .south i j => .north i j

@[simp] lemma GridEdge.reverse_reverse {n : ℕ} (e : GridEdge n) :
    e.reverse.reverse = e := by
  cases e <;> rfl

@[simp] lemma GridEdge.start_reverse {n : ℕ} (e : GridEdge n) :
    e.reverse.start = e.end := by
  cases e <;> rfl

@[simp] lemma GridEdge.end_reverse {n : ℕ} (e : GridEdge n) :
    e.reverse.end = e.start := by
  cases e <;> rfl

/-- The corresponding dependent arrow. -/
abbrev GridEdge.toArrow {n : ℕ} (e : GridEdge n) :
    GridArrow n e.start e.end := by
  cases e with
  | east i j => exact GridArrow.east i j
  | north i j => exact GridArrow.north i j
  | west i j => exact GridArrow.west i j
  | south i j => exact GridArrow.south i j

/-- Path along a flat grid edge in the unit square. -/
abbrev gridEdgePath {n : ℕ} (e : GridEdge n) :
    Path (gridPoint n e.start) (gridPoint n e.end) :=
  gridArrowPath e.toArrow

/-- Reversing a quiver path in the grid graph. -/
def gridPathReverse {n : ℕ} : {v w : GridVertex n} → Quiver.Path v w → Quiver.Path w v
  | v, _, .nil => .nil
  | v, w, .cons (b := b) p e =>
      (Quiver.Path.nil.cons e.reverse).comp
        (gridPathReverse (v := v) (w := b) p)

/-- Horizontal path along a fixed grid row from `(0,j)` to `(k,j)`. -/
def eastRowPath (n : ℕ) (j : Fin (n + 2)) :
    (k : ℕ) → (hk : k ≤ n + 1) →
      Quiver.Path ((0 : Fin (n + 2)), j) (⟨k, Nat.lt_succ_of_le hk⟩, j)
  | 0, _ => Quiver.Path.nil
  | k + 1, hk =>
      have hk' : k ≤ n := by omega
      (eastRowPath n j k (Nat.le_of_succ_le hk)).cons
        (GridArrow.east (n := n) ⟨k, Nat.lt_succ_of_le hk'⟩ j)

/-- Vertical path along a fixed grid column from `(i,0)` to `(i,k)`. -/
def northColumnPath (n : ℕ) (i : Fin (n + 2)) :
    (k : ℕ) → (hk : k ≤ n + 1) →
      Quiver.Path (i, (0 : Fin (n + 2))) (i, ⟨k, Nat.lt_succ_of_le hk⟩)
  | 0, _ => Quiver.Path.nil
  | k + 1, hk =>
      have hk' : k ≤ n := by omega
      (northColumnPath n i k (Nat.le_of_succ_le hk)).cons
        (GridArrow.north i ⟨k, Nat.lt_succ_of_le hk'⟩)

/-- The counterclockwise boundary walk of the whole square grid. -/
def outerPath (n : ℕ) :
    Quiver.Path ((0 : Fin (n + 2)), (0 : Fin (n + 2)))
      ((0 : Fin (n + 2)), (0 : Fin (n + 2))) :=
  let last : Fin (n + 2) := Fin.last (n + 1)
  let bot : Quiver.Path ((0 : Fin (n + 2)), (0 : Fin (n + 2)))
      (last, (0 : Fin (n + 2))) := eastRowPath n 0 (n + 1) le_rfl
  let right : Quiver.Path (last, (0 : Fin (n + 2))) (last, last) :=
    northColumnPath n last (n + 1) le_rfl
  let top : Quiver.Path (last, last) ((0 : Fin (n + 2)), last) :=
    gridPathReverse (eastRowPath n last (n + 1) le_rfl)
  let left : Quiver.Path ((0 : Fin (n + 2)), last)
      ((0 : Fin (n + 2)), (0 : Fin (n + 2))) :=
    gridPathReverse (northColumnPath n 0 (n + 1) le_rfl)
  ((bot.comp right).comp top).comp left

/-- The outer boundary loop in the unit square. -/
def outerBoundaryLoop (n : ℕ) :
    Path (gridPoint n (0, 0)) (gridPoint n (0, 0)) :=
  gridQuiverPathToPath (outerPath n)

end FlatEdges


section GridPathWeights

/-- Forget the dependent endpoints of a grid arrow to get a flat grid edge. -/
abbrev GridEdge.ofArrow {n : ℕ} {v w : GridVertex n} : GridArrow n v w → GridEdge n
  | .east i j => .east i j
  | .north i j => .north i j
  | .west i j => .west i j
  | .south i j => .south i j

/-- The list of oriented edges traversed by a quiver path. -/
def qPathEdges {n : ℕ} {v : GridVertex n} :
    ∀ {w : GridVertex n}, Quiver.Path v w → List (GridEdge n)
  | _, .nil => []
  | _, .cons p e => qPathEdges p ++ [GridEdge.ofArrow e]

/-- Product of edge weights along a quiver path. -/
def qPathWeight {n : ℕ} {G : Type*} [Monoid G] (w : GridEdge n → G) {v : GridVertex n} :
    ∀ {w : GridVertex n}, Quiver.Path v w → G
  | _, .nil => 1
  | _, .cons p e => qPathWeight w p * w (GridEdge.ofArrow e)

@[simp] lemma qPathWeight_nil {n : ℕ} {G : Type*} [Monoid G]
    (w : GridEdge n → G) (v : GridVertex n) :
    qPathWeight w (Quiver.Path.nil : Quiver.Path v v) = 1 := rfl

@[simp] lemma qPathWeight_cons {n : ℕ} {G : Type*} [Monoid G]
    (w : GridEdge n → G) {a b c : GridVertex n} (p : Quiver.Path a b)
    (e : GridArrow n b c) :
    qPathWeight w (p.cons e) = qPathWeight w p * w (GridEdge.ofArrow e) := rfl

end GridPathWeights


section CellChains

/-- The four oriented edges on the boundary of a grid cell. -/
def cellEdges (n : ℕ) (c : GridCell n) : Finset (GridEdge n) :=
  {GridEdge.east c.1 c.2.castSucc, GridEdge.north c.1.succ c.2,
    GridEdge.west c.1 c.2.succ, GridEdge.south c.1.castSucc c.2}

/-- The edge product around a cell equals the product over its four oriented edges. -/
lemma qPathWeight_cellPath {n : ℕ} {G : Type*} [CommMonoid G] (w : GridEdge n → G)
    (c : GridCell n) :
    qPathWeight w (cellPath n c) = ∏ e ∈ cellEdges n c, w e := by
  simp [cellPath, cellEdges, qPathWeight, cellBottom, cellRight, cellTop, cellLeft,
    GridEdge.ofArrow, mul_assoc]

@[simp] lemma east_mem_cellEdges {n : ℕ} {i : Fin (n + 1)} {j : Fin (n + 2)}
    {c : GridCell n} :
    GridEdge.east i j ∈ cellEdges n c ↔ i = c.1 ∧ j = c.2.castSucc := by
  simp [cellEdges]

@[simp] lemma north_mem_cellEdges {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    {c : GridCell n} :
    GridEdge.north i j ∈ cellEdges n c ↔ i = c.1.succ ∧ j = c.2 := by
  simp [cellEdges]

@[simp] lemma west_mem_cellEdges {n : ℕ} {i : Fin (n + 1)} {j : Fin (n + 2)}
    {c : GridCell n} :
    GridEdge.west i j ∈ cellEdges n c ↔ i = c.1 ∧ j = c.2.succ := by
  simp [cellEdges]

@[simp] lemma south_mem_cellEdges {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    {c : GridCell n} :
    GridEdge.south i j ∈ cellEdges n c ↔ i = c.1.castSucc ∧ j = c.2 := by
  simp [cellEdges]

/-- A grid edge belongs to the boundary of at most one cell. -/
lemma cellEdges_mem_unique {n : ℕ} {c c' : GridCell n} {e : GridEdge n}
    (h : e ∈ cellEdges n c) (h' : e ∈ cellEdges n c') : c = c' := by
  cases e <;> simp [cellEdges] at h h'
  all_goals
    rcases h with ⟨h1, h2⟩
    rcases h' with ⟨h1', h2'⟩
    ext <;> simp_all

/-- Boundary edge sets of distinct cells are disjoint. -/
lemma cellEdges_disjoint {n : ℕ} {c c' : GridCell n} (h : c ≠ c') :
    Disjoint (cellEdges n c) (cellEdges n c') := by
  rw [Finset.disjoint_left]
  intro e he he'
  exact h (cellEdges_mem_unique he he')

end CellChains


section PathProducts

@[simp] lemma GridEdge.ofArrow_reverse {n : ℕ} {v w : GridVertex n}
    (e : GridArrow n v w) :
    GridEdge.ofArrow e.reverse = (GridEdge.ofArrow e).reverse := by
  cases e <;> rfl

@[simp] lemma GridEdge.ofArrow_toArrow {n : ℕ} (e : GridEdge n) :
    GridEdge.ofArrow e.toArrow = e := by
  cases e <;> rfl

lemma qPathWeight_comp {n : ℕ} {G : Type*} [Monoid G] (w : GridEdge n → G)
    {a b c : GridVertex n} (p : Quiver.Path a b) (q : Quiver.Path b c) :
    qPathWeight w (p.comp q) = qPathWeight w p * qPathWeight w q := by
  induction q with
  | nil => simp
  | cons q e ih =>
      simp [qPathWeight_cons, ih, mul_assoc]

lemma qPathWeight_gridPathReverse {n : ℕ} {G : Type*} [CommGroup G]
    (w : GridEdge n → G) (hrev : ∀ e, w e.reverse = (w e)⁻¹)
    {v w' : GridVertex n} (p : Quiver.Path v w') :
    qPathWeight w (gridPathReverse p) = (qPathWeight w p)⁻¹ := by
  induction p with
  | nil => simp [gridPathReverse]
  | cons p e ih =>
      simp [gridPathReverse, qPathWeight_comp, qPathWeight_cons, ih, hrev,
        mul_inv_rev]

@[simp] lemma GridEdge.reverse_ne_self {n : ℕ} (e : GridEdge n) :
    e.reverse ≠ e := by
  cases e <;> simp [GridEdge.reverse]

lemma prod_univ_edges_eq_one {n : ℕ} {G : Type*} [CommGroup G]
    (w : GridEdge n → G) (hrev : ∀ e, w e.reverse = (w e)⁻¹) :
    ∏ e : GridEdge n, w e = 1 := by
  refine Finset.prod_ninvolution (fun e => e.reverse) ?_ ?_ ?_ ?_
  · intro e
    rw [hrev]
    exact mul_inv_cancel (w e)
  · intro e _ 
    exact GridEdge.reverse_ne_self e
  · intro e
    simp
  · intro e
    exact GridEdge.reverse_reverse e

end PathProducts


lemma qPathWeight_eastRowPath {n : ℕ} {G : Type*} [CommMonoid G]
    (w : GridEdge n → G) (j : Fin (n + 2)) :
    ∀ (k : ℕ) (hk : k ≤ n + 1),
      qPathWeight w (eastRowPath n j k hk) =
        ∏ i : Fin k, w (GridEdge.east (Fin.castLE hk i) j) := by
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
      rw [qPathWeight_cons, ih hkle, Fin.prod_univ_castSucc]
      congr 1

lemma qPathWeight_northColumnPath {n : ℕ} {G : Type*} [CommMonoid G]
    (w : GridEdge n → G) (i : Fin (n + 2)) :
    ∀ (k : ℕ) (hk : k ≤ n + 1),
      qPathWeight w (northColumnPath n i k hk) =
        ∏ j : Fin k, w (GridEdge.north i (Fin.castLE hk j)) := by
  intro k
  induction k with
  | zero =>
      intro hk
      simp [northColumnPath]
  | succ k ih =>
      intro hk
      have hk' : k ≤ n := by omega
      have hkle : k ≤ n + 1 := Nat.le_of_succ_le hk
      rw [show northColumnPath n i (k + 1) hk =
          (northColumnPath n i k hkle).cons
            (GridArrow.north i ⟨k, Nat.lt_succ_of_le hk'⟩) from rfl]
      rw [qPathWeight_cons, ih hkle, Fin.prod_univ_castSucc]
      congr 1


section OuterEdges

/-- Horizontal grid edges in row `j`, oriented east. -/
def eastRowEdges (n : ℕ) (j : Fin (n + 2)) : Finset (GridEdge n) :=
  Finset.univ.image (fun i : Fin (n + 1) => GridEdge.east i j)

/-- Horizontal grid edges in row `j`, oriented west. -/
def westRowEdges (n : ℕ) (j : Fin (n + 2)) : Finset (GridEdge n) :=
  Finset.univ.image (fun i : Fin (n + 1) => GridEdge.west i j)

/-- Vertical grid edges in column `i`, oriented north. -/
def northColumnEdges (n : ℕ) (i : Fin (n + 2)) : Finset (GridEdge n) :=
  Finset.univ.image (fun j : Fin (n + 1) => GridEdge.north i j)

/-- Vertical grid edges in column `i`, oriented south. -/
def southColumnEdges (n : ℕ) (i : Fin (n + 2)) : Finset (GridEdge n) :=
  Finset.univ.image (fun j : Fin (n + 1) => GridEdge.south i j)

/-- The oriented outer boundary edges of the square grid. -/
def outerEdges (n : ℕ) : Finset (GridEdge n) :=
  let last : Fin (n + 2) := Fin.last (n + 1)
  ((eastRowEdges n 0 ∪ northColumnEdges n last) ∪ westRowEdges n last) ∪
    southColumnEdges n 0

lemma prod_eastRowEdges {n : ℕ} {G : Type*} [CommMonoid G]
    (w : GridEdge n → G) (j : Fin (n + 2)) :
    ∏ e ∈ eastRowEdges n j, w e =
      ∏ i : Fin (n + 1), w (GridEdge.east i j) := by
  unfold eastRowEdges
  rw [Finset.prod_image]
  intro i _ k _ h
  simpa using h

lemma prod_westRowEdges {n : ℕ} {G : Type*} [CommMonoid G]
    (w : GridEdge n → G) (j : Fin (n + 2)) :
    ∏ e ∈ westRowEdges n j, w e =
      ∏ i : Fin (n + 1), w (GridEdge.west i j) := by
  unfold westRowEdges
  rw [Finset.prod_image]
  intro i _ k _ h
  simpa using h

lemma prod_northColumnEdges {n : ℕ} {G : Type*} [CommMonoid G]
    (w : GridEdge n → G) (i : Fin (n + 2)) :
    ∏ e ∈ northColumnEdges n i, w e =
      ∏ j : Fin (n + 1), w (GridEdge.north i j) := by
  unfold northColumnEdges
  rw [Finset.prod_image]
  intro j _ k _ h
  simpa using h

lemma prod_southColumnEdges {n : ℕ} {G : Type*} [CommMonoid G]
    (w : GridEdge n → G) (i : Fin (n + 2)) :
    ∏ e ∈ southColumnEdges n i, w e =
      ∏ j : Fin (n + 1), w (GridEdge.south i j) := by
  unfold southColumnEdges
  rw [Finset.prod_image]
  intro j _ k _ h
  simpa using h

@[simp] lemma mem_eastRowEdges {n : ℕ} {i : Fin (n + 1)} {j j' : Fin (n + 2)} :
    GridEdge.east i j ∈ eastRowEdges n j' ↔ j = j' := by
  unfold eastRowEdges
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, h⟩
    injection h with _ hj
    exact hj.symm
  · intro h
    exact ⟨i, by simp [h]⟩

@[simp] lemma mem_westRowEdges {n : ℕ} {i : Fin (n + 1)} {j j' : Fin (n + 2)} :
    GridEdge.west i j ∈ westRowEdges n j' ↔ j = j' := by
  unfold westRowEdges
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, h⟩
    injection h with _ hj
    exact hj.symm
  · intro h
    exact ⟨i, by simp [h]⟩

@[simp] lemma mem_northColumnEdges {n : ℕ} {i i' : Fin (n + 2)} {j : Fin (n + 1)} :
    GridEdge.north i j ∈ northColumnEdges n i' ↔ i = i' := by
  unfold northColumnEdges
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, h⟩
    injection h with hi _
    exact hi.symm
  · intro h
    exact ⟨j, by simp [h]⟩

@[simp] lemma mem_southColumnEdges {n : ℕ} {i i' : Fin (n + 2)} {j : Fin (n + 1)} :
    GridEdge.south i j ∈ southColumnEdges n i' ↔ i = i' := by
  unfold southColumnEdges
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, h⟩
    injection h with hi _
    exact hi.symm
  · intro h
    exact ⟨j, by simp [h]⟩

@[simp] lemma east_not_mem_northColumnEdges {n : ℕ} {i : Fin (n + 1)} {j : Fin (n + 2)}
    {i' : Fin (n + 2)} : GridEdge.east i j ∉ northColumnEdges n i' := by
  simp [northColumnEdges]
@[simp] lemma east_not_mem_westRowEdges {n : ℕ} {i : Fin (n + 1)} {j : Fin (n + 2)}
    {j' : Fin (n + 2)} : GridEdge.east i j ∉ westRowEdges n j' := by
  simp [westRowEdges]
@[simp] lemma east_not_mem_southColumnEdges {n : ℕ} {i : Fin (n + 1)} {j : Fin (n + 2)}
    {i' : Fin (n + 2)} : GridEdge.east i j ∉ southColumnEdges n i' := by
  simp [southColumnEdges]

@[simp] lemma west_not_mem_eastRowEdges {n : ℕ} {i : Fin (n + 1)} {j : Fin (n + 2)}
    {j' : Fin (n + 2)} : GridEdge.west i j ∉ eastRowEdges n j' := by
  simp [eastRowEdges]
@[simp] lemma west_not_mem_northColumnEdges {n : ℕ} {i : Fin (n + 1)} {j : Fin (n + 2)}
    {i' : Fin (n + 2)} : GridEdge.west i j ∉ northColumnEdges n i' := by
  simp [northColumnEdges]
@[simp] lemma west_not_mem_southColumnEdges {n : ℕ} {i : Fin (n + 1)} {j : Fin (n + 2)}
    {i' : Fin (n + 2)} : GridEdge.west i j ∉ southColumnEdges n i' := by
  simp [southColumnEdges]

@[simp] lemma north_not_mem_eastRowEdges {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    {j' : Fin (n + 2)} : GridEdge.north i j ∉ eastRowEdges n j' := by
  simp [eastRowEdges]
@[simp] lemma north_not_mem_westRowEdges {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    {j' : Fin (n + 2)} : GridEdge.north i j ∉ westRowEdges n j' := by
  simp [westRowEdges]
@[simp] lemma north_not_mem_southColumnEdges {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    {i' : Fin (n + 2)} : GridEdge.north i j ∉ southColumnEdges n i' := by
  simp [southColumnEdges]

@[simp] lemma south_not_mem_eastRowEdges {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    {j' : Fin (n + 2)} : GridEdge.south i j ∉ eastRowEdges n j' := by
  simp [eastRowEdges]
@[simp] lemma south_not_mem_northColumnEdges {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    {i' : Fin (n + 2)} : GridEdge.south i j ∉ northColumnEdges n i' := by
  simp [northColumnEdges]
@[simp] lemma south_not_mem_westRowEdges {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    {j' : Fin (n + 2)} : GridEdge.south i j ∉ westRowEdges n j' := by
  simp [westRowEdges]

@[simp] lemma mem_outerEdges_east {n : ℕ} {i : Fin (n + 1)} {j : Fin (n + 2)} :
    GridEdge.east i j ∈ outerEdges n ↔ j = 0 := by
  simp [outerEdges]

@[simp] lemma mem_outerEdges_north {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} :
    GridEdge.north i j ∈ outerEdges n ↔ i = Fin.last (n + 1) := by
  simp [outerEdges]

@[simp] lemma mem_outerEdges_west {n : ℕ} {i : Fin (n + 1)} {j : Fin (n + 2)} :
    GridEdge.west i j ∈ outerEdges n ↔ j = Fin.last (n + 1) := by
  simp [outerEdges]

@[simp] lemma mem_outerEdges_south {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} :
    GridEdge.south i j ∈ outerEdges n ↔ i = 0 := by
  simp [outerEdges]

lemma disjoint_eastRowEdges_of_north {n : ℕ} (j : Fin (n + 2)) (i : Fin (n + 2)) :
    Disjoint (eastRowEdges n j) (northColumnEdges n i) := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [eastRowEdges, northColumnEdges, Finset.mem_image, Finset.mem_univ,
    true_and] at he he'
  rcases he with ⟨a, rfl⟩
  rcases he' with ⟨b, hb⟩
  simp at hb

lemma disjoint_eastRowEdges_of_west {n : ℕ} (j : Fin (n + 2)) (j' : Fin (n + 2)) :
    Disjoint (eastRowEdges n j) (westRowEdges n j') := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [eastRowEdges, westRowEdges, Finset.mem_image, Finset.mem_univ,
    true_and] at he he'
  rcases he with ⟨a, rfl⟩
  rcases he' with ⟨b, hb⟩
  simp at hb

lemma disjoint_eastRowEdges_of_south {n : ℕ} (j : Fin (n + 2)) (i : Fin (n + 2)) :
    Disjoint (eastRowEdges n j) (southColumnEdges n i) := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [eastRowEdges, southColumnEdges, Finset.mem_image, Finset.mem_univ,
    true_and] at he he'
  rcases he with ⟨a, rfl⟩
  rcases he' with ⟨b, hb⟩
  simp at hb

lemma disjoint_northColumnEdges_of_west {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 2)) :
    Disjoint (northColumnEdges n i) (westRowEdges n j) := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [northColumnEdges, westRowEdges, Finset.mem_image, Finset.mem_univ,
    true_and] at he he'
  rcases he with ⟨a, rfl⟩
  rcases he' with ⟨b, hb⟩
  simp at hb

lemma disjoint_northColumnEdges_of_south {n : ℕ} (i i' : Fin (n + 2)) :
    Disjoint (northColumnEdges n i) (southColumnEdges n i') := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [northColumnEdges, southColumnEdges, Finset.mem_image, Finset.mem_univ,
    true_and] at he he'
  rcases he with ⟨a, rfl⟩
  rcases he' with ⟨b, hb⟩
  simp at hb

lemma disjoint_westRowEdges_of_south {n : ℕ} (j : Fin (n + 2)) (i : Fin (n + 2)) :
    Disjoint (westRowEdges n j) (southColumnEdges n i) := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [westRowEdges, southColumnEdges, Finset.mem_image, Finset.mem_univ,
    true_and] at he he'
  rcases he with ⟨a, rfl⟩
  rcases he' with ⟨b, hb⟩
  simp at hb

/-- The union of the oriented boundaries of all grid cells. -/
def allCellEdges (n : ℕ) : Finset (GridEdge n) :=
  Finset.univ.biUnion (cellEdges n)

/-- An oriented edge belongs to the union of all cell boundaries exactly when its
reverse is not an outer boundary edge. -/
lemma mem_allCellEdges_iff_not_outer_reverse {n : ℕ} (e : GridEdge n) :
    e ∈ allCellEdges n ↔ e.reverse ∉ outerEdges n := by
  cases e with
  | east i j =>
      simp only [allCellEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
        east_mem_cellEdges, GridEdge.reverse, mem_outerEdges_west]
      constructor
      · rintro ⟨c, -, h2⟩ hlast
        exact Fin.castSucc_ne_last c.2 (by rw [← h2, hlast])
      · intro hj
        obtain ⟨c2, hc2⟩ := Fin.eq_castSucc_of_ne_last hj
        subst hc2
        exact ⟨(i, c2), rfl, rfl⟩
  | west i j =>
      simp only [allCellEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
        west_mem_cellEdges, GridEdge.reverse, mem_outerEdges_east]
      constructor
      · rintro ⟨c, -, h2⟩ hzero
        exact Fin.succ_ne_zero c.2 (by rw [← h2, hzero])
      · intro hj
        obtain ⟨c2, hc2⟩ := Fin.exists_succ_eq_of_ne_zero hj
        subst hc2
        exact ⟨(i, c2), rfl, rfl⟩
  | north i j =>
      simp only [allCellEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
        north_mem_cellEdges, GridEdge.reverse, mem_outerEdges_south]
      constructor
      · rintro ⟨c, h1, -⟩ hzero
        exact Fin.succ_ne_zero c.1 (by rw [← h1, hzero])
      · intro hi
        obtain ⟨c1, hc1⟩ := Fin.exists_succ_eq_of_ne_zero hi
        subst hc1
        exact ⟨(c1, j), rfl, rfl⟩
  | south i j =>
      simp only [allCellEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
        south_mem_cellEdges, GridEdge.reverse, mem_outerEdges_north]
      constructor
      · rintro ⟨c, h1, -⟩ hlast
        exact Fin.castSucc_ne_last c.1 (by rw [← h1, hlast])
      · intro hi
        obtain ⟨c1, hc1⟩ := Fin.eq_castSucc_of_ne_last hi
        subst hc1
        exact ⟨(c1, j), rfl, rfl⟩

end OuterEdges


lemma prod_outerEdges_eq {n : ℕ} {G : Type*} [CommMonoid G] (w : GridEdge n → G) :
    ∏ e ∈ outerEdges n, w e =
      (∏ i : Fin (n + 1), w (GridEdge.east i 0)) *
      (∏ j : Fin (n + 1), w (GridEdge.north (Fin.last (n + 1)) j)) *
      (∏ i : Fin (n + 1), w (GridEdge.west i (Fin.last (n + 1)))) *
      (∏ j : Fin (n + 1), w (GridEdge.south 0 j)) := by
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
  rw [Finset.prod_union h_enw_s, Finset.prod_union h_en_w, Finset.prod_union h_e_n]
  rw [prod_eastRowEdges, prod_northColumnEdges, prod_westRowEdges,
    prod_southColumnEdges]

lemma qPathWeight_outerPath {n : ℕ} {G : Type*} [CommGroup G]
    (w : GridEdge n → G) (hrev : ∀ e, w e.reverse = (w e)⁻¹) :
    qPathWeight w (outerPath n) = ∏ e ∈ outerEdges n, w e := by
  let last : Fin (n + 2) := Fin.last (n + 1)
  have hrow0 : qPathWeight w (eastRowPath n 0 (n + 1) le_rfl) =
      ∏ i : Fin (n + 1), w (GridEdge.east i 0) := by
    simpa using qPathWeight_eastRowPath w 0 (n + 1) le_rfl
  have hcollast : qPathWeight w (northColumnPath n last (n + 1) le_rfl) =
      ∏ j : Fin (n + 1), w (GridEdge.north last j) := by
    simpa using qPathWeight_northColumnPath w last (n + 1) le_rfl
  have hrowlast : qPathWeight w (eastRowPath n last (n + 1) le_rfl) =
      ∏ i : Fin (n + 1), w (GridEdge.east i last) := by
    simpa using qPathWeight_eastRowPath w last (n + 1) le_rfl
  have hcol0 : qPathWeight w (northColumnPath n 0 (n + 1) le_rfl) =
      ∏ j : Fin (n + 1), w (GridEdge.north 0 j) := by
    simpa using qPathWeight_northColumnPath w 0 (n + 1) le_rfl
  have htop : qPathWeight w (gridPathReverse (eastRowPath n last (n + 1) le_rfl)) =
      ∏ i : Fin (n + 1), w (GridEdge.west i last) := by
    rw [qPathWeight_gridPathReverse w hrev, hrowlast]
    calc
      (∏ i : Fin (n + 1), w (GridEdge.east i last))⁻¹
          = ∏ i : Fin (n + 1), (w (GridEdge.east i last))⁻¹ :=
            (Finset.prod_inv_distrib _).symm
      _ = ∏ i : Fin (n + 1), w (GridEdge.west i last) := by
            apply Finset.prod_congr rfl
            intro i _
            have h := hrev (GridEdge.west i last)
            simp [GridEdge.reverse] at h
            have h' := congrArg (fun x : G => x⁻¹) h
            simpa using h'
  have hleft : qPathWeight w (gridPathReverse (northColumnPath n 0 (n + 1) le_rfl)) =
      ∏ j : Fin (n + 1), w (GridEdge.south 0 j) := by
    rw [qPathWeight_gridPathReverse w hrev, hcol0]
    calc
      (∏ j : Fin (n + 1), w (GridEdge.north 0 j))⁻¹
          = ∏ j : Fin (n + 1), (w (GridEdge.north 0 j))⁻¹ :=
            (Finset.prod_inv_distrib _).symm
      _ = ∏ j : Fin (n + 1), w (GridEdge.south 0 j) := by
            apply Finset.prod_congr rfl
            intro j _
            have h := hrev (GridEdge.south 0 j)
            simp [GridEdge.reverse] at h
            have h' := congrArg (fun x : G => x⁻¹) h
            simpa using h'
  dsimp only [outerPath]
  simp only [qPathWeight_comp]
  rw [hrow0, hcollast, htop, hleft]
  rw [prod_outerEdges_eq]


section TotalCellProduct

lemma pairwiseDisjoint_cellEdges (n : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (GridCell n))) (cellEdges n) := by
  intro c _ c' _ hne
  exact cellEdges_disjoint hne

lemma prod_cells_eq_allCellEdges {n : ℕ} {G : Type*} [CommMonoid G]
    (w : GridEdge n → G) :
    (∏ c : GridCell n, ∏ e ∈ cellEdges n c, w e) =
      ∏ e ∈ allCellEdges n, w e := by
  rw [allCellEdges, Finset.prod_biUnion (pairwiseDisjoint_cellEdges n)]

lemma prod_allCellEdges_eq_outerEdges {n : ℕ} {G : Type*} [CommGroup G]
    (w : GridEdge n → G) (hrev : ∀ e, w e.reverse = (w e)⁻¹) :
    ∏ e ∈ allCellEdges n, w e = ∏ e ∈ outerEdges n, w e := by
  let M : Finset (GridEdge n) := (outerEdges n).image GridEdge.reverse
  have hM : ∀ e : GridEdge n, e ∈ M ↔ e.reverse ∈ outerEdges n := by
    intro e
    simp only [M, Finset.mem_image]
    constructor
    · rintro ⟨o, ho, rfl⟩
      simpa using ho
    · intro he
      exact ⟨e.reverse, he, by simp⟩
  have h_eq : allCellEdges n = Finset.univ \ M := by
    ext e
    simp [hM, mem_allCellEdges_iff_not_outer_reverse]
  have hMprod : ∏ e ∈ M, w e = (∏ e ∈ outerEdges n, w e)⁻¹ := by
    have h1 : ∏ e ∈ M, w e = ∏ o ∈ outerEdges n, w o.reverse := by
      dsimp only [M]
      rw [Finset.prod_image]
      intro a _ b _ h
      simpa using congrArg GridEdge.reverse h
    rw [h1]
    calc
      (∏ o ∈ outerEdges n, w o.reverse)
          = ∏ o ∈ outerEdges n, (w o)⁻¹ := by
            apply Finset.prod_congr rfl
            intro o _
            exact hrev o
      _ = (∏ o ∈ outerEdges n, w o)⁻¹ := Finset.prod_inv_distrib _
  have hsd := Finset.prod_sdiff (s₁ := M) (s₂ := Finset.univ) (f := w)
    (Finset.subset_univ M)
  have hX : ∏ e ∈ Finset.univ \ M, w e = (∏ e ∈ M, w e)⁻¹ := by
    have hprod_univ : ∏ e : GridEdge n, w e = 1 := prod_univ_edges_eq_one w hrev
    rw [hprod_univ] at hsd
    calc
      (∏ e ∈ Finset.univ \ M, w e)
          = (∏ e ∈ Finset.univ \ M, w e) * 1 := (mul_one _).symm
      _ = (∏ e ∈ Finset.univ \ M, w e) *
            ((∏ e ∈ M, w e) * (∏ e ∈ M, w e)⁻¹) := by rw [mul_inv_cancel]
      _ = ((∏ e ∈ Finset.univ \ M, w e) * (∏ e ∈ M, w e)) *
            (∏ e ∈ M, w e)⁻¹ := by rw [mul_assoc]
      _ = 1 * (∏ e ∈ M, w e)⁻¹ := by rw [hsd]
      _ = (∏ e ∈ M, w e)⁻¹ := one_mul _
  rw [h_eq, hX, hMprod, inv_inv]

lemma prod_cells_eq_outerEdges {n : ℕ} {G : Type*} [CommGroup G]
    (w : GridEdge n → G) (hrev : ∀ e, w e.reverse = (w e)⁻¹) :
    (∏ c : GridCell n, ∏ e ∈ cellEdges n c, w e) =
      ∏ e ∈ outerEdges n, w e := by
  rw [prod_cells_eq_allCellEdges, prod_allCellEdges_eq_outerEdges w hrev]

end TotalCellProduct


section GridTransport

variable {Z : Type uZ} [TopologicalSpace Z] {ι : Type uI} {U : ι → Set Z}
  {G : Type uG} [CommGroup G]

/-- Path and basepoint data over a finite grid: every grid vertex is mapped to a point
of the base space, with a chosen path from a basepoint, and every oriented grid edge is
mapped to a path between its endpoint images. -/
structure GridTransportData (n : ℕ) (Z : Type uZ) [TopologicalSpace Z] where
  base : Z
  pt : GridVertex n → Z
  vertexPath : (v : GridVertex n) → Path base (pt v)
  edgePath : (e : GridEdge n) → Path (pt e.start) (pt e.end)

/-- Path along a dependent grid arrow in the base space. -/
def GridTransportData.arrowPath {n : ℕ}
    (D : GridTransportData n Z) {v w : GridVertex n} :
    GridArrow n v w → Path (D.pt v) (D.pt w)
  | .east i j => D.edgePath (.east i j)
  | .north i j => D.edgePath (.north i j)
  | .west i j => D.edgePath (.west i j)
  | .south i j => D.edgePath (.south i j)

/-- Image of a quiver path in the base space. -/
def GridTransportData.pathInZ {n : ℕ}
    (D : GridTransportData n Z) {v : GridVertex n} :
    ∀ {w : GridVertex n}, Quiver.Path v w → Path (D.pt v) (D.pt w)
  | _, .nil => Path.refl _
  | _, .cons p e => (D.pathInZ p).trans (D.arrowPath e)

/-- Edge weight induced by a basepoint path at each vertex and a path along each edge. -/
noncomputable def edgeWeight
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ}
    (D : GridTransportData n Z) (e : GridEdge n) : G :=
  LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.vertexPath e.start) *
    LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e) *
    (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
      (D.vertexPath e.end))⁻¹

lemma edgeWeight_ofArrow
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ}
    (D : GridTransportData n Z) {v w : GridVertex n} (a : GridArrow n v w) :
    edgeWeight hUopen hUcover ω D (GridEdge.ofArrow a) =
      LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.vertexPath v) *
        LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.arrowPath a) *
        (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
          (D.vertexPath w))⁻¹ := by
  cases a <;> rfl

/-- Transport along the image of a quiver path is given by the product of edge weights,
up to conjugation by the endpoint basepoint paths. -/
lemma cocycleTransport_pathInZ
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ}
    (D : GridTransportData n Z) {v w : GridVertex n} (p : Quiver.Path v w) :
    LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.pathInZ p) =
      (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.vertexPath v))⁻¹ *
        qPathWeight (edgeWeight hUopen hUcover ω D) p *
        LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.vertexPath w) := by
  induction p with
  | nil =>
      simp only [GridTransportData.pathInZ, qPathWeight_nil]
      rw [LocallyConstantCocycle.cocycleTransport_refl]
      simp
  | cons p a ih =>
      simp only [GridTransportData.pathInZ, qPathWeight_cons]
      rw [LocallyConstantCocycle.cocycleTransport_trans, ih, edgeWeight_ofArrow]
      group

/-- For a closed grid walk the conjugating basepoint paths cancel in the abelian group. -/
lemma cocycleTransport_pathInZ_closed
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ}
    (D : GridTransportData n Z) {v : GridVertex n} (p : Quiver.Path v v) :
    LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.pathInZ p) =
      qPathWeight (edgeWeight hUopen hUcover ω D) p := by
  rw [cocycleTransport_pathInZ]
  rw [mul_assoc]
  rw [mul_comm (qPathWeight (edgeWeight hUopen hUcover ω D) p)
    (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.vertexPath v))]
  rw [← mul_assoc, inv_mul_cancel, one_mul]

lemma edgeWeight_reverse
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ}
    (D : GridTransportData n Z)
    (hrev : ∀ e : GridEdge n,
      LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e.reverse) =
        (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e))⁻¹)
    (e : GridEdge n) :
    edgeWeight hUopen hUcover ω D e.reverse =
      (edgeWeight hUopen hUcover ω D e)⁻¹ := by
  cases e with
  | east i j =>
      simp only [GridEdge.reverse, edgeWeight]
      have h := hrev (GridEdge.east i j)
      simp only [GridEdge.reverse] at h
      rw [h]
      simp only [GridEdge.start, GridEdge.end]
      group
  | north i j =>
      simp only [GridEdge.reverse, edgeWeight]
      have h := hrev (GridEdge.north i j)
      simp only [GridEdge.reverse] at h
      rw [h]
      simp only [GridEdge.start, GridEdge.end]
      group
  | west i j =>
      simp only [GridEdge.reverse, edgeWeight]
      have h := hrev (GridEdge.west i j)
      simp only [GridEdge.reverse] at h
      rw [h]
      simp only [GridEdge.start, GridEdge.end]
      group
  | south i j =>
      simp only [GridEdge.reverse, edgeWeight]
      have h := hrev (GridEdge.south i j)
      simp only [GridEdge.reverse] at h
      rw [h]
      simp only [GridEdge.start, GridEdge.end]
      group

end GridTransport


section GridFactorization

/-- Oriented boundary edges of a finite collection of cells. -/
def badEdges (n : ℕ) (B : Finset (GridCell n)) : Finset (GridEdge n) :=
  B.biUnion (cellEdges n)

/-- Boundary edges of `B` that are not shared with another cell of `B`. -/
def badBoundaryEdges (n : ℕ) (B : Finset (GridCell n)) : Finset (GridEdge n) :=
  (badEdges n B).filter (fun e => e.reverse ∉ badEdges n B)

lemma prod_cells_eq_badEdges {n : ℕ} {G : Type*} [CommMonoid G]
    (w : GridEdge n → G) (B : Finset (GridCell n)) :
    (∏ c ∈ B, ∏ e ∈ cellEdges n c, w e) =
      ∏ e ∈ badEdges n B, w e := by
  have hpair : Set.PairwiseDisjoint (↑B) (cellEdges n) := by
    intro c _ c' _ hne
    exact cellEdges_disjoint hne
  rw [badEdges]
  exact (Finset.prod_biUnion hpair).symm

lemma prod_badEdges_eq_badBoundary {n : ℕ} {G : Type*} [CommGroup G]
    (w : GridEdge n → G) (hrev : ∀ e, w e.reverse = (w e)⁻¹)
    (B : Finset (GridCell n)) :
    ∏ e ∈ badEdges n B, w e = ∏ e ∈ badBoundaryEdges n B, w e := by
  let I : Finset (GridEdge n) :=
    (badEdges n B).filter (fun e => e.reverse ∈ badEdges n B)
  have hI : ∏ e ∈ I, w e = 1 := by
    refine Finset.prod_involution (s := I) (g := fun e _ => e.reverse) ?_ ?_ ?_ ?_
    · intro e he
      rw [hrev e, mul_inv_cancel]
    · intro e he _
      exact GridEdge.reverse_ne_self e
    · intro e he
      simp only [I, Finset.mem_filter] at he ⊢
      exact ⟨he.2, by simpa using he.1⟩
    · intro e he
      exact GridEdge.reverse_reverse e
  have hsplit := Finset.prod_filter_mul_prod_filter_not (s := badEdges n B)
    (p := fun e => e.reverse ∈ badEdges n B) (f := w)
  have hboundary : badBoundaryEdges n B =
      (badEdges n B).filter (fun e => ¬ e.reverse ∈ badEdges n B) := by
    unfold badBoundaryEdges
    rfl
  have hI' : (∏ e ∈ badEdges n B with e.reverse ∈ badEdges n B, w e) = 1 := by
    simpa [I] using hI
  rw [hboundary, ← hsplit, hI', one_mul]

/-- Grid factorization in the finite square grid: if every cell outside `B` has its
boundary loop contained in a single cover member, then the transport around the outer
boundary of the square factors as the product of edge weights on the unshared boundary
edges of `B`. -/
theorem cocycleTransport_outer_eq_prod_badBoundary
    {Z : Type uZ} [TopologicalSpace Z] {ι : Type uI} {U : ι → Set Z}
    {G : Type uG} [CommGroup G]
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ}
    (D : GridTransportData n Z)
    (hrev : ∀ e : GridEdge n,
      LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e.reverse) =
        (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e))⁻¹)
    (B : Finset (GridCell n))
    (hgood : ∀ c, c ∉ B → ∃ i,
      ∀ t, D.pathInZ (cellPath n c) t ∈ U i) :
    LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.pathInZ (outerPath n)) =
      ∏ e ∈ badBoundaryEdges n B, edgeWeight hUopen hUcover ω D e := by
  classical
  let w : GridEdge n → G := edgeWeight hUopen hUcover ω D
  have hrevw : ∀ e, w e.reverse = (w e)⁻¹ :=
    edgeWeight_reverse hUopen hUcover ω D hrev
  -- transport around the outer boundary equals the product over the outer boundary edges
  have houter : LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
      (D.pathInZ (outerPath n)) = ∏ e ∈ outerEdges n, w e := by
    rw [cocycleTransport_pathInZ_closed]
    exact qPathWeight_outerPath w hrevw
  -- the product over the outer boundary equals the product over all cell products
  have hall : ∏ e ∈ outerEdges n, w e =
      ∏ c : GridCell n, ∏ e ∈ cellEdges n c, w e :=
    (prod_cells_eq_outerEdges w hrevw).symm
  -- good cells have weight one
  have hgoodone : ∀ c : GridCell n, c ∉ B → ∏ e ∈ cellEdges n c, w e = 1 := by
    intro c hc
    obtain ⟨i, hi⟩ := hgood c hc
    have htr : LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
        (D.pathInZ (cellPath n c)) = 1 :=
      cocycleTransport_eq_one_of_mem_single hUopen hUcover ω i
        (D.pathInZ (cellPath n c)) hi
    have hprod : LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
        (D.pathInZ (cellPath n c)) =
        ∏ e ∈ cellEdges n c, w e := by
      rw [cocycleTransport_pathInZ_closed]
      exact qPathWeight_cellPath w c
    rw [← hprod]
    exact htr
  -- split all cells into bad and good
  have hsplit : (∏ c : GridCell n, ∏ e ∈ cellEdges n c, w e) =
      (∏ c ∈ Finset.univ \ B, ∏ e ∈ cellEdges n c, w e) *
        ∏ c ∈ B, ∏ e ∈ cellEdges n c, w e :=
    (Finset.prod_sdiff (s₁ := B) (s₂ := Finset.univ) (f := fun c =>
      ∏ e ∈ cellEdges n c, w e) (Finset.subset_univ B)).symm
  have hgoodprod : (∏ c ∈ Finset.univ \ B, ∏ e ∈ cellEdges n c, w e) = 1 := by
    apply Finset.prod_eq_one
    intro c hc
    rw [Finset.mem_sdiff] at hc
    exact hgoodone c hc.2
  have hbadprod : (∏ c ∈ B, ∏ e ∈ cellEdges n c, w e) =
      ∏ e ∈ badEdges n B, w e := prod_cells_eq_badEdges w B
  rw [houter, hall, hsplit, hgoodprod, one_mul, hbadprod,
    prod_badEdges_eq_badBoundary w hrevw B]

/-- Good-square telescoping: if every cell boundary loop is contained in a single cover
member, the transport around the outer boundary of the square is trivial. -/
theorem cocycleTransport_outer_eq_one_of_good_cells
    {Z : Type uZ} [TopologicalSpace Z] {ι : Type uI} {U : ι → Set Z}
    {G : Type uG} [CommGroup G]
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ}
    (D : GridTransportData n Z)
    (hrev : ∀ e : GridEdge n,
      LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e.reverse) =
        (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e))⁻¹)
    (hgood : ∀ c : GridCell n, ∃ i,
      ∀ t, D.pathInZ (cellPath n c) t ∈ U i) :
    LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.pathInZ (outerPath n)) = 1 := by
  have h := cocycleTransport_outer_eq_prod_badBoundary hUopen hUcover ω D hrev
    (B := ∅) (by
      intro c _
      exact hgood c)
  simpa [badBoundaryEdges, badEdges] using h

/-- If the transport around each unshared boundary edge of the bad cell set is trivial,
then the outer boundary loop has trivial transport. -/
theorem cocycleTransport_outer_eq_one_of_badBoundary_trivial
    {Z : Type uZ} [TopologicalSpace Z] {ι : Type uI} {U : ι → Set Z}
    {G : Type uG} [CommGroup G]
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ}
    (D : GridTransportData n Z)
    (hrev : ∀ e : GridEdge n,
      LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e.reverse) =
        (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e))⁻¹)
    (B : Finset (GridCell n))
    (hgood : ∀ c, c ∉ B → ∃ i,
      ∀ t, D.pathInZ (cellPath n c) t ∈ U i)
    (htriv : ∀ e ∈ badBoundaryEdges n B, edgeWeight hUopen hUcover ω D e = 1) :
    LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.pathInZ (outerPath n)) = 1 := by
  rw [cocycleTransport_outer_eq_prod_badBoundary hUopen hUcover ω D hrev B hgood]
  exact Finset.prod_eq_one (fun e he => htriv e he)

end GridFactorization


section GridRefinement

lemma gridCoord_succ_sub (n : ℕ) (i : Fin (n + 1)) :
    (gridCoord n i.succ : ℝ) - (gridCoord n i.castSucc : ℝ) = 1 / (n + 1) := by
  have hden : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [gridCoord, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

lemma gridCoord_castSucc_le_succ (n : ℕ) (i : Fin (n + 1)) :
    (gridCoord n i.castSucc : ℝ) ≤ (gridCoord n i.succ : ℝ) := by
  have h := gridCoord_succ_sub n i
  have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
  linarith

lemma cellSet_subset_ball_of_mesh_lt {n : ℕ} (c : GridCell n) {δ : ℝ}
    (hδ : 1 / (n + 1) < δ) :
    cellSet n c ⊆ Metric.ball (gridPoint n (c.1.castSucc, c.2.castSucc)) δ := by
  intro p hp
  rw [Metric.mem_ball, Prod.dist_eq]
  change max (dist p.1 (gridCoord n c.1.castSucc))
      (dist p.2 (gridCoord n c.2.castSucc)) < δ
  have hx0 : (gridCoord n c.1.castSucc : ℝ) ≤ (p.1 : ℝ) := hp.1
  have hx1 : (p.1 : ℝ) ≤ (gridCoord n c.1.succ : ℝ) := hp.2.1
  have hy0 : (gridCoord n c.2.castSucc : ℝ) ≤ (p.2 : ℝ) := hp.2.2.1
  have hy1 : (p.2 : ℝ) ≤ (gridCoord n c.2.succ : ℝ) := hp.2.2.2
  have hxs : (gridCoord n c.1.succ : ℝ) - (gridCoord n c.1.castSucc : ℝ) =
      1 / (n + 1) := by
    have := gridCoord_succ_sub n c.1
    simpa using this
  have hys : (gridCoord n c.2.succ : ℝ) - (gridCoord n c.2.castSucc : ℝ) =
      1 / (n + 1) := by
    have := gridCoord_succ_sub n c.2
    simpa using this
  rw [max_lt_iff]
  constructor
  · rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  · rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith

/-- Lebesgue-number refinement of the square grid: any continuous map into a space with
an open cover of its range admits a finite square grid all of whose closed cells map
into single cover members. -/
theorem exists_grid_fine_cover {Z : Type uZ} [TopologicalSpace Z] {ι : Type uI}
    {U : ι → Set Z} (hUopen : ∀ i, IsOpen (U i))
    {H : UnitSquare → Z} (hH : Continuous H)
    (hcover : Set.range H ⊆ ⋃ i, U i) :
    ∃ n : ℕ, ∀ c : GridCell n, ∃ i, ∀ p ∈ cellSet n c, H p ∈ U i := by
  classical
  let c : ι → Set UnitSquare := fun i => H ⁻¹' U i
  have hcopen : ∀ i, IsOpen (c i) := fun i => (hUopen i).preimage hH
  have hccover : (Set.univ : Set UnitSquare) ⊆ ⋃ i, c i := by
    intro p _
    have hp : H p ∈ ⋃ i, U i := hcover ⟨p, rfl⟩
    simpa [c] using hp
  obtain ⟨δ, hδpos, hδ⟩ := lebesgue_number_lemma_of_metric
    (s := (Set.univ : Set UnitSquare)) isCompact_univ hcopen hccover
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hprod : (1 / δ) < (N : ℝ) + 1 :=
    lt_trans hN (by linarith)
  have hmul : (1 / δ) * δ < ((N : ℝ) + 1) * δ :=
    mul_lt_mul_of_pos_right hprod hδpos
  have hδinv : (1 / δ) * δ = 1 := by
    field_simp
  rw [hδinv] at hmul
  have hmesh : (1 : ℝ) / (N + 1) < δ := by
    rw [div_lt_iff₀ hNpos]
    simpa [mul_comm] using hmul
  refine ⟨N, ?_⟩
  intro cell
  let x : UnitSquare := gridPoint N (cell.1.castSucc, cell.2.castSucc)
  obtain ⟨i, hi⟩ := hδ x (Set.mem_univ x)
  refine ⟨i, ?_⟩
  intro p hp
  have hpball : p ∈ Metric.ball x δ :=
    cellSet_subset_ball_of_mesh_lt cell hmesh hp
  exact hi hpball


/-- Grid refinement with a compactly supported bad set: if the range of `H` is covered by
open sets `U i` together with an open set `Uout` disjoint from `K`, then any grid cell
meeting `H⁻¹ K` maps into a single `U i`. -/
theorem exists_grid_fine_of_open_cover {Z : Type uZ} [TopologicalSpace Z] {ι : Type uI}
    {U : ι → Set Z} (hUopen : ∀ i, IsOpen (U i))
    {Uout : Set Z} (hUoutopen : IsOpen Uout)
    {H : UnitSquare → Z} (hH : Continuous H)
    (hcover : Set.range H ⊆ (⋃ i, U i) ∪ Uout)
    {K : Set Z} (hdisj : Disjoint K Uout) :
    ∃ n : ℕ, ∀ c : GridCell n,
      (∃ p ∈ cellSet n c, H p ∈ K) → ∃ i, ∀ p ∈ cellSet n c, H p ∈ U i := by
  classical
  let V : Option ι → Set Z := fun o => o.elim Uout U
  have hVopen : ∀ o : Option ι, IsOpen (V o) := by
    intro o
    cases o with
    | none => exact hUoutopen
    | some i => exact hUopen i
  have hVcover : Set.range H ⊆ ⋃ o : Option ι, V o := by
    intro x hx
    rcases hcover hx with hxU | hxout
    · rcases Set.mem_iUnion.mp hxU with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨some i, hi⟩
    · exact Set.mem_iUnion.mpr ⟨none, hxout⟩
  obtain ⟨n, hn⟩ := exists_grid_fine_cover (U := V) hVopen hH hVcover
  refine ⟨n, ?_⟩
  intro c hc
  obtain ⟨o, ho⟩ := hn c
  cases o with
  | none =>
      exfalso
      rcases hc with ⟨p, hp, hpK⟩
      exact Set.disjoint_left.mp hdisj hpK (ho p hp)
  | some i => exact ⟨i, ho⟩

end GridRefinement


section MapGridTransport

/-- Lift a continuous map from the unit square into the base space to grid transport
data, using path-connectedness only to choose basepoint paths. -/
noncomputable def gridTransportDataOfMap {n : ℕ} {Z : Type uZ} [TopologicalSpace Z]
    [Nonempty Z] [PathConnectedSpace Z] (H : UnitSquare → Z) (hH : Continuous H) :
    GridTransportData n Z :=
  let z0 : Z := Classical.choice (inferInstance : Nonempty Z)
  { base := z0
    pt := fun v => H (gridPoint n v)
    vertexPath := fun v => PathConnectedSpace.somePath z0 (H (gridPoint n v))
    edgePath := fun e => (gridEdgePath e).map hH }

@[simp] lemma gridTransportDataOfMap_arrowPath {n : ℕ} {Z : Type uZ}
    [TopologicalSpace Z] [Nonempty Z] [PathConnectedSpace Z]
    (H : UnitSquare → Z) (hH : Continuous H) {v w : GridVertex n}
    (e : GridArrow n v w) :
    (gridTransportDataOfMap (n := n) H hH).arrowPath e =
      (gridArrowPath e).map hH := by
  cases e <;> rfl

lemma gridTransportDataOfMap_pathInZ {n : ℕ} {Z : Type uZ}
    [TopologicalSpace Z] [Nonempty Z] [PathConnectedSpace Z]
    (H : UnitSquare → Z) (hH : Continuous H) {v w : GridVertex n}
    (p : Quiver.Path v w) :
    (gridTransportDataOfMap (n := n) H hH).pathInZ p =
      (gridQuiverPathToPath p).map hH := by
  induction p with
  | nil =>
      apply Path.ext
      funext t
      rfl
  | cons p e ih =>
      simp only [GridTransportData.pathInZ, gridQuiverPathToPath,
        Path.map_trans, ih, gridTransportDataOfMap_arrowPath]
      rfl

lemma gridTransportDataOfMap_edgePath_reverse_transport
    {Z : Type uZ} [TopologicalSpace Z] [Nonempty Z] [PathConnectedSpace Z]
    {ι : Type uI} {U : ι → Set Z} {G : Type uG} [CommGroup G]
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ}
    (H : UnitSquare → Z) (hH : Continuous H) (e : GridEdge n) :
    LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
        ((gridTransportDataOfMap (n := n) H hH).edgePath e.reverse) =
      (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
        ((gridTransportDataOfMap (n := n) H hH).edgePath e))⁻¹ := by
  cases e with
  | east i j =>
      change LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
          ((gridEdgePath (.west i j)).map hH) =
        (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
          ((gridEdgePath (.east i j)).map hH))⁻¹
      have h : gridEdgePath (.west i j) = (gridEdgePath (.east i j)).symm := by
        simpa [gridEdgePath, GridEdge.toArrow, GridArrow.reverse] using
          gridArrowPath_reverse (e := GridArrow.east i j)
      rw [h, ← Path.map_symm, LocallyConstantCocycle.cocycleTransport_symm]
  | north i j =>
      change LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
          ((gridEdgePath (.south i j)).map hH) =
        (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
          ((gridEdgePath (.north i j)).map hH))⁻¹
      have h : gridEdgePath (.south i j) = (gridEdgePath (.north i j)).symm := by
        simpa [gridEdgePath, GridEdge.toArrow, GridArrow.reverse] using
          gridArrowPath_reverse (e := GridArrow.north i j)
      rw [h, ← Path.map_symm, LocallyConstantCocycle.cocycleTransport_symm]
  | west i j =>
      change LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
          ((gridEdgePath (.east i j)).map hH) =
        (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
          ((gridEdgePath (.west i j)).map hH))⁻¹
      have h : gridEdgePath (.east i j) = (gridEdgePath (.west i j)).symm := by
        simpa [gridEdgePath, GridEdge.toArrow, GridArrow.reverse] using
          gridArrowPath_reverse (e := GridArrow.west i j)
      rw [h, ← Path.map_symm, LocallyConstantCocycle.cocycleTransport_symm]
  | south i j =>
      change LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
          ((gridEdgePath (.north i j)).map hH) =
        (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
          ((gridEdgePath (.south i j)).map hH))⁻¹
      have h : gridEdgePath (.north i j) = (gridEdgePath (.south i j)).symm := by
        simpa [gridEdgePath, GridEdge.toArrow, GridArrow.reverse] using
          gridArrowPath_reverse (e := GridArrow.south i j)
      rw [h, ← Path.map_symm, LocallyConstantCocycle.cocycleTransport_symm]

end MapGridTransport


section CellBoundaryGeometry

lemma unitIntervalPath_mem_of_le {a b : unitInterval} (hab : (a : ℝ) ≤ (b : ℝ))
    (t : unitInterval) :
    (a : ℝ) ≤ (unitIntervalPath a b t : ℝ) ∧
      (unitIntervalPath a b t : ℝ) ≤ (b : ℝ) := by
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  change (a : ℝ) ≤ (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ) ∧
    (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ) ≤ (b : ℝ)
  constructor <;> nlinarith

lemma unitIntervalPath_mem_of_ge {a b : unitInterval} (hab : (b : ℝ) ≤ (a : ℝ))
    (t : unitInterval) :
    (b : ℝ) ≤ (unitIntervalPath a b t : ℝ) ∧
      (unitIntervalPath a b t : ℝ) ≤ (a : ℝ) := by
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  change (b : ℝ) ≤ (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ) ∧
    (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ) ≤ (a : ℝ)
  constructor <;> nlinarith

lemma gridArrowPath_mem_cellSet {n : ℕ} {c : GridCell n} {v w : GridVertex n}
    (e : GridArrow n v w) (he : GridEdge.ofArrow e ∈ cellEdges n c) :
    ∀ t, gridArrowPath e t ∈ cellSet n c := by
  cases e with
  | east i j =>
      simp only [GridEdge.ofArrow, east_mem_cellEdges] at he
      rcases he with ⟨rfl, rfl⟩
      intro t
      rw [show gridArrowPath (GridArrow.east c.1 c.2.castSucc) =
          (unitIntervalPath (gridCoord n c.1.castSucc) (gridCoord n c.1.succ)).prod
            (Path.refl (gridCoord n c.2.castSucc)) from rfl]
      rw [Path.prod_coe]
      have hx := unitIntervalPath_mem_of_le (gridCoord_castSucc_le_succ n c.1) t
      change (gridCoord n c.1.castSucc : ℝ) ≤
          (unitIntervalPath (gridCoord n c.1.castSucc) (gridCoord n c.1.succ) t : ℝ) ∧
        (unitIntervalPath (gridCoord n c.1.castSucc) (gridCoord n c.1.succ) t : ℝ) ≤
          (gridCoord n c.1.succ : ℝ) ∧
        (gridCoord n c.2.castSucc : ℝ) ≤ (gridCoord n c.2.castSucc : ℝ) ∧
        (gridCoord n c.2.castSucc : ℝ) ≤ (gridCoord n c.2.succ : ℝ)
      exact ⟨hx.1, hx.2, le_rfl, gridCoord_castSucc_le_succ n c.2⟩
  | north i j =>
      simp only [GridEdge.ofArrow, north_mem_cellEdges] at he
      rcases he with ⟨rfl, rfl⟩
      intro t
      rw [show gridArrowPath (GridArrow.north c.1.succ c.2) =
          (Path.refl (gridCoord n c.1.succ)).prod
            (unitIntervalPath (gridCoord n c.2.castSucc) (gridCoord n c.2.succ)) from rfl]
      rw [Path.prod_coe]
      have hy := unitIntervalPath_mem_of_le (gridCoord_castSucc_le_succ n c.2) t
      change (gridCoord n c.1.castSucc : ℝ) ≤ (gridCoord n c.1.succ : ℝ) ∧
        (gridCoord n c.1.succ : ℝ) ≤ (gridCoord n c.1.succ : ℝ) ∧
        (gridCoord n c.2.castSucc : ℝ) ≤
          (unitIntervalPath (gridCoord n c.2.castSucc) (gridCoord n c.2.succ) t : ℝ) ∧
        (unitIntervalPath (gridCoord n c.2.castSucc) (gridCoord n c.2.succ) t : ℝ) ≤
          (gridCoord n c.2.succ : ℝ)
      exact ⟨gridCoord_castSucc_le_succ n c.1, le_rfl, hy.1, hy.2⟩
  | west i j =>
      simp only [GridEdge.ofArrow, west_mem_cellEdges] at he
      rcases he with ⟨rfl, rfl⟩
      intro t
      rw [show gridArrowPath (GridArrow.west c.1 c.2.succ) =
          (unitIntervalPath (gridCoord n c.1.succ) (gridCoord n c.1.castSucc)).prod
            (Path.refl (gridCoord n c.2.succ)) from rfl]
      rw [Path.prod_coe]
      have hx := unitIntervalPath_mem_of_ge (gridCoord_castSucc_le_succ n c.1) t
      change (gridCoord n c.1.castSucc : ℝ) ≤
          (unitIntervalPath (gridCoord n c.1.succ) (gridCoord n c.1.castSucc) t : ℝ) ∧
        (unitIntervalPath (gridCoord n c.1.succ) (gridCoord n c.1.castSucc) t : ℝ) ≤
          (gridCoord n c.1.succ : ℝ) ∧
        (gridCoord n c.2.castSucc : ℝ) ≤ (gridCoord n c.2.succ : ℝ) ∧
        (gridCoord n c.2.succ : ℝ) ≤ (gridCoord n c.2.succ : ℝ)
      exact ⟨hx.1, hx.2, gridCoord_castSucc_le_succ n c.2, le_rfl⟩
  | south i j =>
      simp only [GridEdge.ofArrow, south_mem_cellEdges] at he
      rcases he with ⟨rfl, rfl⟩
      intro t
      rw [show gridArrowPath (GridArrow.south c.1.castSucc c.2) =
          (Path.refl (gridCoord n c.1.castSucc)).prod
            (unitIntervalPath (gridCoord n c.2.succ) (gridCoord n c.2.castSucc)) from rfl]
      rw [Path.prod_coe]
      have hy := unitIntervalPath_mem_of_ge (gridCoord_castSucc_le_succ n c.2) t
      change (gridCoord n c.1.castSucc : ℝ) ≤ (gridCoord n c.1.castSucc : ℝ) ∧
        (gridCoord n c.1.castSucc : ℝ) ≤ (gridCoord n c.1.succ : ℝ) ∧
        (gridCoord n c.2.castSucc : ℝ) ≤
          (unitIntervalPath (gridCoord n c.2.succ) (gridCoord n c.2.castSucc) t : ℝ) ∧
        (unitIntervalPath (gridCoord n c.2.succ) (gridCoord n c.2.castSucc) t : ℝ) ≤
          (gridCoord n c.2.succ : ℝ)
      exact ⟨le_rfl, gridCoord_castSucc_le_succ n c.1, hy.1, hy.2⟩

lemma path_trans_mem_of_mem {X : Type*} [TopologicalSpace X] {S : Set X}
    {x y z : X} (γ : Path x y) (δ : Path y z)
    (hγ : ∀ t, γ t ∈ S) (hδ : ∀ t, δ t ∈ S) :
    ∀ t, (γ.trans δ) t ∈ S := by
  intro t
  rw [Path.trans_apply]
  split_ifs with h
  · exact hγ _
  · exact hδ _

lemma lowerLeft_mem_cellSet {n : ℕ} (c : GridCell n) :
    gridPoint n (c.1.castSucc, c.2.castSucc) ∈ cellSet n c := by
  change (gridCoord n c.1.castSucc : ℝ) ≤ (gridCoord n c.1.castSucc : ℝ) ∧
    (gridCoord n c.1.castSucc : ℝ) ≤ (gridCoord n c.1.succ : ℝ) ∧
    (gridCoord n c.2.castSucc : ℝ) ≤ (gridCoord n c.2.castSucc : ℝ) ∧
    (gridCoord n c.2.castSucc : ℝ) ≤ (gridCoord n c.2.succ : ℝ)
  exact ⟨le_rfl, gridCoord_castSucc_le_succ n c.1, le_rfl,
    gridCoord_castSucc_le_succ n c.2⟩

lemma cellBoundaryLoop_mem_cellSet {n : ℕ} (c : GridCell n) :
    ∀ t, cellBoundaryLoop n c t ∈ cellSet n c := by
  let S := cellSet n c
  have h0 : ∀ t, (Path.refl (gridPoint n (c.1.castSucc, c.2.castSucc)) :
      Path (gridPoint n (c.1.castSucc, c.2.castSucc))
        (gridPoint n (c.1.castSucc, c.2.castSucc))) t ∈ S := by
    intro t
    change gridPoint n (c.1.castSucc, c.2.castSucc) ∈ S
    exact lowerLeft_mem_cellSet c
  have hb : ∀ t, gridArrowPath (cellBottom n c) t ∈ S :=
    gridArrowPath_mem_cellSet (cellBottom n c) (by simp [cellBottom, GridEdge.ofArrow])
  have hr : ∀ t, gridArrowPath (cellRight n c) t ∈ S :=
    gridArrowPath_mem_cellSet (cellRight n c) (by simp [cellRight, GridEdge.ofArrow])
  have ht : ∀ t, gridArrowPath (cellTop n c) t ∈ S :=
    gridArrowPath_mem_cellSet (cellTop n c) (by simp [cellTop, GridEdge.ofArrow])
  have hl : ∀ t, gridArrowPath (cellLeft n c) t ∈ S :=
    gridArrowPath_mem_cellSet (cellLeft n c) (by simp [cellLeft, GridEdge.ofArrow])
  have h1 : ∀ t, ((Path.refl (gridPoint n (c.1.castSucc, c.2.castSucc))).trans
      (gridArrowPath (cellBottom n c))) t ∈ S :=
    path_trans_mem_of_mem _ _ h0 hb
  have h2 : ∀ t, (((Path.refl (gridPoint n (c.1.castSucc, c.2.castSucc))).trans
      (gridArrowPath (cellBottom n c))).trans (gridArrowPath (cellRight n c))) t ∈ S :=
    path_trans_mem_of_mem _ _ h1 hr
  have h3 : ∀ t, ((((Path.refl (gridPoint n (c.1.castSucc, c.2.castSucc))).trans
      (gridArrowPath (cellBottom n c))).trans (gridArrowPath (cellRight n c))).trans
        (gridArrowPath (cellTop n c))) t ∈ S :=
    path_trans_mem_of_mem _ _ h2 ht
  change ∀ t, (((((Path.refl (gridPoint n (c.1.castSucc, c.2.castSucc))).trans
      (gridArrowPath (cellBottom n c))).trans (gridArrowPath (cellRight n c))).trans
        (gridArrowPath (cellTop n c))).trans (gridArrowPath (cellLeft n c))) t ∈ S
  exact path_trans_mem_of_mem _ _ h3 hl

end CellBoundaryGeometry


/-- Concrete grid factorization for a continuous map into the base space: if every cell
maps into a single cover member, the transport around the outer boundary loop is trivial. -/
theorem cocycleTransport_outerBoundaryLoop_eq_one_of_map
    {Z : Type uZ} [TopologicalSpace Z] [Nonempty Z] [PathConnectedSpace Z]
    {ι : Type uI} {U : ι → Set Z} {G : Type uG} [CommGroup G]
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ}
    (H : UnitSquare → Z) (hH : Continuous H)
    (hgood : ∀ c : GridCell n, ∃ i, ∀ p ∈ cellSet n c, H p ∈ U i) :
    LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
      ((outerBoundaryLoop n).map hH) = 1 := by
  let D : GridTransportData n Z := gridTransportDataOfMap H hH
  have hrev : ∀ e : GridEdge n,
      LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e.reverse) =
        (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e))⁻¹ :=
    gridTransportDataOfMap_edgePath_reverse_transport hUopen hUcover ω H hH
  have hgoodD : ∀ c : GridCell n, ∃ i,
      ∀ t, D.pathInZ (cellPath n c) t ∈ U i := by
    intro c
    obtain ⟨i, hi⟩ := hgood c
    refine ⟨i, ?_⟩
    intro t
    rw [gridTransportDataOfMap_pathInZ]
    change ((cellBoundaryLoop n c).map hH) t ∈ U i
    rw [Path.map_coe]
    exact hi _ (cellBoundaryLoop_mem_cellSet c t)
  have h := cocycleTransport_outer_eq_one_of_good_cells hUopen hUcover ω D hrev hgoodD
  rwa [gridTransportDataOfMap_pathInZ] at h

/-- Lebesgue refinement combined with the grid factorization: for a continuous map into
the base space and an open cover of that space, some finite square grid makes the outer
boundary loop have trivial transport. -/
theorem exists_fine_grid_outer_cocycleTransport_eq_one
    {Z : Type uZ} [TopologicalSpace Z] [Nonempty Z] [PathConnectedSpace Z]
    {ι : Type uI} {U : ι → Set Z} {G : Type uG} [CommGroup G]
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G)
    (H : UnitSquare → Z) (hH : Continuous H) :
    ∃ n : ℕ, LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
      ((outerBoundaryLoop n).map hH) = 1 := by
  have hcover : Set.range H ⊆ ⋃ i, U i := by
    rw [hUcover]
    exact Set.subset_univ _
  obtain ⟨n, hn⟩ := exists_grid_fine_cover hUopen hH hcover
  exact ⟨n, cocycleTransport_outerBoundaryLoop_eq_one_of_map hUopen hUcover ω H hH hn⟩


section GoodCellFactorization

variable {Z : Type uZ} [TopologicalSpace Z] {ι : Type uI} {U : ι → Set Z}
  {G : Type uG} [CommGroup G]

/-- Oriented boundary edges of the good cells (cells outside `B`). -/
def goodEdges (n : ℕ) (B : Finset (GridCell n)) : Finset (GridEdge n) :=
  (Finset.univ \ B).biUnion (cellEdges n)

/-- A quiver path is within a finite set of flat edges if all its arrows belong to that
set. -/
def PathWithin {n : ℕ} (E : Finset (GridEdge n)) {v : GridVertex n} :
    ∀ {w : GridVertex n}, Quiver.Path v w → Prop
  | _, .nil => True
  | _, .cons p a => PathWithin E p ∧ GridEdge.ofArrow a ∈ E

@[simp] lemma pathWithin_nil {n : ℕ} {E : Finset (GridEdge n)} (v : GridVertex n) :
    PathWithin E (Quiver.Path.nil : Quiver.Path v v) := by
  simp [PathWithin]

@[simp] lemma pathWithin_cons {n : ℕ} {E : Finset (GridEdge n)} {a b c : GridVertex n}
    (p : Quiver.Path a b) (e : GridArrow n b c) :
    PathWithin E (p.cons e) ↔ PathWithin E p ∧ GridEdge.ofArrow e ∈ E := by
  simp [PathWithin]

lemma PathWithin.mono {n : ℕ} {E F : Finset (GridEdge n)} (hEF : E ⊆ F)
    {v w : GridVertex n} {p : Quiver.Path v w} (hp : PathWithin E p) :
    PathWithin F p := by
  induction p with
  | nil => simp
  | cons p a ih =>
      rw [pathWithin_cons] at hp ⊢
      exact ⟨ih hp.1, hEF hp.2⟩

@[simp] lemma qPathEdges_nil {n : ℕ} {v : GridVertex n} :
    qPathEdges (Quiver.Path.nil : Quiver.Path v v) = [] := rfl

@[simp] lemma qPathEdges_cons {n : ℕ} {a b c : GridVertex n}
    (p : Quiver.Path a b) (e : GridArrow n b c) :
    qPathEdges (p.cons e) = qPathEdges p ++ [GridEdge.ofArrow e] := rfl

lemma qPathEdges_comp {n : ℕ} {a b c : GridVertex n}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    qPathEdges (p.comp q) = qPathEdges p ++ qPathEdges q := by
  induction q with
  | nil => simp
  | cons q e ih =>
      simp [Quiver.Path.comp_cons, qPathEdges_cons, ih, List.append_assoc]

lemma qPathEdges_gridPathReverse {n : ℕ} {v w : GridVertex n}
    (p : Quiver.Path v w) :
    qPathEdges (gridPathReverse p) =
      (qPathEdges p).reverse.map GridEdge.reverse := by
  induction p with
  | nil => simp [gridPathReverse]
  | cons p a ih =>
      simp [gridPathReverse, qPathEdges_comp, qPathEdges_cons, ih,
        GridEdge.ofArrow_reverse]

lemma pathWithin_iff_qPathEdges_subset {n : ℕ} {E : Finset (GridEdge n)}
    {v w : GridVertex n} (p : Quiver.Path v w) :
    PathWithin E p ↔ ∀ e ∈ qPathEdges p, e ∈ E := by
  induction p with
  | nil => simp
  | cons p a ih =>
      rw [pathWithin_cons, qPathEdges_cons]
      constructor
      · rintro ⟨hp, ha⟩ e he
        rw [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact (ih.mp hp) e he
        · exact ha
      · intro h
        refine ⟨ih.mpr ?_, h _ (by simp)⟩
        intro e he
        exact h e (by simp [he])

lemma pathWithin_comp {n : ℕ} {E : Finset (GridEdge n)}
    {a b c : GridVertex n} (p : Quiver.Path a b) (q : Quiver.Path b c) :
    PathWithin E (p.comp q) ↔ PathWithin E p ∧ PathWithin E q := by
  induction q with
  | nil => simp [Quiver.Path.comp_nil]
  | cons q e ih =>
      rw [Quiver.Path.comp_cons, pathWithin_cons, pathWithin_cons, ih, and_assoc]

/-- A path whose reversed edge list lies in `E` has its reversed path within `E`. -/
lemma pathWithin_gridPathReverse {n : ℕ} {E : Finset (GridEdge n)}
    {v w : GridVertex n} {p : Quiver.Path v w}
    (h : ∀ e ∈ qPathEdges p, e.reverse ∈ E) :
    PathWithin E (gridPathReverse p) := by
  rw [pathWithin_iff_qPathEdges_subset]
  intro e he
  rw [qPathEdges_gridPathReverse, List.mem_map] at he
  rcases he with ⟨e₀, he₀, rfl⟩
  exact h e₀ (List.mem_reverse.mp he₀)

/-- A quiver path within `E` has a composite path in the base space. -/
structure GoodGridTransportData (n : ℕ) (Z : Type uZ) [TopologicalSpace Z]
    (B : Finset (GridCell n)) where
  base : Z
  pt : GridVertex n → Z
  vertexPath : (v : GridVertex n) → Path base (pt v)
  edgePath : (e : GridEdge n) → e ∈ goodEdges n B → Path (pt e.start) (pt e.end)

/-- Path along a grid arrow using a good-edge transport datum. -/
def GoodGridTransportData.arrowPath {n : ℕ} 
    {B : Finset (GridCell n)} (D : GoodGridTransportData n Z B)
    {v w : GridVertex n} (a : GridArrow n v w)
    (ha : GridEdge.ofArrow a ∈ goodEdges n B) :
    Path (D.pt v) (D.pt w) := by
  cases a with
  | east i j => exact D.edgePath (.east i j) (by simpa [GridEdge.ofArrow] using ha)
  | north i j => exact D.edgePath (.north i j) (by simpa [GridEdge.ofArrow] using ha)
  | west i j => exact D.edgePath (.west i j) (by simpa [GridEdge.ofArrow] using ha)
  | south i j => exact D.edgePath (.south i j) (by simpa [GridEdge.ofArrow] using ha)

/-- Composite path in the base space along a quiver path within the good edge set. -/
def GoodGridTransportData.pathInZ {n : ℕ} 
    {B : Finset (GridCell n)} (D : GoodGridTransportData n Z B)
    {v : GridVertex n} : ∀ {w : GridVertex n} (p : Quiver.Path v w),
      PathWithin (goodEdges n B) p → Path (D.pt v) (D.pt w)
  | _, .nil, _ => Path.refl _
  | _, .cons p a, h => (D.pathInZ p h.1).trans (D.arrowPath a h.2)

/-- Weight of a good edge using its transport in the base space. -/
noncomputable def edgeWeightOn
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ} 
    {B : Finset (GridCell n)} (D : GoodGridTransportData n Z B)
    (e : GridEdge n) (he : e ∈ goodEdges n B) : G :=
  LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.vertexPath e.start) *
    LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e he) *
    (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
      (D.vertexPath e.end))⁻¹

/-- Global edge weight extended from the good edge datum: a good edge has its actual
transport weight, the reverse of a good edge has the inverse weight, and all other edges
have weight `1`. -/
noncomputable def fullEdgeWeight
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ} 
    {B : Finset (GridCell n)} (D : GoodGridTransportData n Z B)
    (e : GridEdge n) : G :=
  if h : e ∈ goodEdges n B then
    edgeWeightOn hUopen hUcover ω D e h
  else if h' : e.reverse ∈ goodEdges n B then
    (edgeWeightOn hUopen hUcover ω D e.reverse h')⁻¹
  else 1

lemma fullEdgeWeight_of_mem
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ}
    {B : Finset (GridCell n)} (D : GoodGridTransportData n Z B)
    (e : GridEdge n) (he : e ∈ goodEdges n B) :
    fullEdgeWeight hUopen hUcover ω D e = edgeWeightOn hUopen hUcover ω D e he := by
  unfold fullEdgeWeight
  rw [dite_eq_left he]

lemma fullEdgeWeight_of_not_mem_of_reverse
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ}
    {B : Finset (GridCell n)} (D : GoodGridTransportData n Z B)
    (e : GridEdge n) (he : e ∉ goodEdges n B) (her : e.reverse ∈ goodEdges n B) :
    fullEdgeWeight hUopen hUcover ω D e =
      (edgeWeightOn hUopen hUcover ω D e.reverse her)⁻¹ := by
  unfold fullEdgeWeight
  rw [dite_eq_right he, dite_eq_left her]

lemma fullEdgeWeight_of_not_mem_of_reverse_not_mem
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ}
    {B : Finset (GridCell n)} (D : GoodGridTransportData n Z B)
    (e : GridEdge n) (he : e ∉ goodEdges n B) (her : e.reverse ∉ goodEdges n B) :
    fullEdgeWeight hUopen hUcover ω D e = 1 := by
  unfold fullEdgeWeight
  rw [dite_eq_right he, dite_eq_right her]

lemma edgeWeightOn_reverse_reverse
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ}
    {B : Finset (GridCell n)} (D : GoodGridTransportData n Z B)
    (e : GridEdge n) (he : e.reverse.reverse ∈ goodEdges n B)
    (he0 : e ∈ goodEdges n B) :
    edgeWeightOn hUopen hUcover ω D e.reverse.reverse he =
      edgeWeightOn hUopen hUcover ω D e he0 := by
  cases e <;> rfl

lemma edgeWeightOn_reverse
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ}
    {B : Finset (GridCell n)} (D : GoodGridTransportData n Z B)
    (hrevE : ∀ e : GridEdge n, (he : e ∈ goodEdges n B) →
      (he' : e.reverse ∈ goodEdges n B) →
      LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e.reverse he') =
        (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e he))⁻¹)
    (e : GridEdge n) (he : e ∈ goodEdges n B)
    (he' : e.reverse ∈ goodEdges n B) :
    edgeWeightOn hUopen hUcover ω D e.reverse he' =
      (edgeWeightOn hUopen hUcover ω D e he)⁻¹ := by
  cases e with
  | east i j =>
      simp only [edgeWeightOn]
      rw [hrevE (GridEdge.east i j) he he']
      group
  | north i j =>
      simp only [edgeWeightOn]
      rw [hrevE (GridEdge.north i j) he he']
      group
  | west i j =>
      simp only [edgeWeightOn]
      rw [hrevE (GridEdge.west i j) he he']
      group
  | south i j =>
      simp only [edgeWeightOn]
      rw [hrevE (GridEdge.south i j) he he']
      group

lemma fullEdgeWeight_reverse
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ}
    {B : Finset (GridCell n)} (D : GoodGridTransportData n Z B)
    (hrevE : ∀ e : GridEdge n, (he : e ∈ goodEdges n B) →
      (he' : e.reverse ∈ goodEdges n B) →
      LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e.reverse he') =
        (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e he))⁻¹)
    (e : GridEdge n) :
    fullEdgeWeight hUopen hUcover ω D e.reverse =
      (fullEdgeWeight hUopen hUcover ω D e)⁻¹ := by
  by_cases he : e ∈ goodEdges n B
  · by_cases her : e.reverse ∈ goodEdges n B
    · rw [fullEdgeWeight_of_mem hUopen hUcover ω D e.reverse her,
        fullEdgeWeight_of_mem hUopen hUcover ω D e he,
        edgeWeightOn_reverse hUopen hUcover ω D hrevE e he her]
    · have hrr : (e.reverse).reverse ∈ goodEdges n B := by
        simpa using he
      rw [fullEdgeWeight_of_mem hUopen hUcover ω D e he,
        fullEdgeWeight_of_not_mem_of_reverse hUopen hUcover ω D e.reverse her hrr,
        edgeWeightOn_reverse_reverse hUopen hUcover ω D e hrr he]
  · by_cases her : e.reverse ∈ goodEdges n B
    · rw [fullEdgeWeight_of_not_mem_of_reverse hUopen hUcover ω D e he her,
        fullEdgeWeight_of_mem hUopen hUcover ω D e.reverse her]
      rw [inv_inv]
    · have hrr : (e.reverse).reverse ∉ goodEdges n B := by
        simpa using he
      rw [fullEdgeWeight_of_not_mem_of_reverse_not_mem hUopen hUcover ω D e he her,
        fullEdgeWeight_of_not_mem_of_reverse_not_mem hUopen hUcover ω D e.reverse her hrr]
      simp

lemma fullEdgeWeight_ofArrow
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ} 
    {B : Finset (GridCell n)} (D : GoodGridTransportData n Z B)
    {v w : GridVertex n} (a : GridArrow n v w)
    (ha : GridEdge.ofArrow a ∈ goodEdges n B) :
    fullEdgeWeight hUopen hUcover ω D (GridEdge.ofArrow a) =
      LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.vertexPath v) *
        LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.arrowPath a ha) *
        (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
          (D.vertexPath w))⁻¹ := by
  cases a with
  | east i j =>
      simp [fullEdgeWeight_of_mem hUopen hUcover ω D (GridEdge.ofArrow (.east i j)) ha,
        edgeWeightOn, GoodGridTransportData.arrowPath, GridEdge.ofArrow]
  | north i j =>
      simp [fullEdgeWeight_of_mem hUopen hUcover ω D (GridEdge.ofArrow (.north i j)) ha,
        edgeWeightOn, GoodGridTransportData.arrowPath, GridEdge.ofArrow]
  | west i j =>
      simp [fullEdgeWeight_of_mem hUopen hUcover ω D (GridEdge.ofArrow (.west i j)) ha,
        edgeWeightOn, GoodGridTransportData.arrowPath, GridEdge.ofArrow]
  | south i j =>
      simp [fullEdgeWeight_of_mem hUopen hUcover ω D (GridEdge.ofArrow (.south i j)) ha,
        edgeWeightOn, GoodGridTransportData.arrowPath, GridEdge.ofArrow]

lemma cocycleTransport_pathInZOn
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ} 
    {B : Finset (GridCell n)} (D : GoodGridTransportData n Z B)
    {v w : GridVertex n} (p : Quiver.Path v w)
    (hp : PathWithin (goodEdges n B) p) :
    LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.pathInZ p hp) =
      (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.vertexPath v))⁻¹ *
        qPathWeight (fullEdgeWeight hUopen hUcover ω D) p *
        LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.vertexPath w) := by
  induction p with
  | nil =>
      simp only [GoodGridTransportData.pathInZ, qPathWeight_nil]
      rw [LocallyConstantCocycle.cocycleTransport_refl]
      simp
  | cons p a ih =>
      rw [pathWithin_cons] at hp
      simp only [GoodGridTransportData.pathInZ, qPathWeight_cons]
      rw [LocallyConstantCocycle.cocycleTransport_trans, ih hp.1,
        fullEdgeWeight_ofArrow hUopen hUcover ω D a hp.2]
      group

lemma cocycleTransport_pathInZOn_closed
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ} 
    {B : Finset (GridCell n)} (D : GoodGridTransportData n Z B)
    {v : GridVertex n} (p : Quiver.Path v v)
    (hp : PathWithin (goodEdges n B) p) :
    LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.pathInZ p hp) =
      qPathWeight (fullEdgeWeight hUopen hUcover ω D) p := by
  rw [cocycleTransport_pathInZOn]
  rw [mul_assoc]
  rw [mul_comm (qPathWeight (fullEdgeWeight hUopen hUcover ω D) p)
    (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.vertexPath v))]
  rw [← mul_assoc, inv_mul_cancel, one_mul]

lemma cellEdges_subset_goodEdges {n : ℕ} {B : Finset (GridCell n)}
    {c : GridCell n} (hc : c ∉ B) :
    cellEdges n c ⊆ goodEdges n B := by
  intro e he
  exact Finset.mem_biUnion.mpr
    ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩, he⟩

lemma pathWithin_cellPath {n : ℕ} {B : Finset (GridCell n)}
    {c : GridCell n} (hc : c ∉ B) :
    PathWithin (goodEdges n B) (cellPath n c) := by
  have hmem : ∀ e ∈ cellEdges n c, e ∈ goodEdges n B :=
    cellEdges_subset_goodEdges hc
  apply (pathWithin_iff_qPathEdges_subset (cellPath n c)).mpr
  intro e he
  have hlist : qPathEdges (cellPath n c) =
      [GridEdge.east c.1 c.2.castSucc, GridEdge.north c.1.succ c.2,
        GridEdge.west c.1 c.2.succ, GridEdge.south c.1.castSucc c.2] := by
    simp [cellPath, qPathEdges, cellBottom, cellRight, cellTop, cellLeft,
      GridEdge.ofArrow]
  rw [hlist] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact hmem _ (by simp [cellEdges])
  · exact hmem _ (by simp [cellEdges])
  · exact hmem _ (by simp [cellEdges])
  · exact hmem _ (by simp [cellEdges])

lemma pathWithin_eastRowPath {n : ℕ} {E : Finset (GridEdge n)}
    (j : Fin (n + 2)) (h : ∀ i : Fin (n + 1), GridEdge.east i j ∈ E) :
    ∀ (k : ℕ) (hk : k ≤ n + 1), PathWithin E (eastRowPath n j k hk) := by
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
      exact ⟨ih hkle, by simpa [GridEdge.ofArrow] using h ⟨k, Nat.lt_succ_of_le hk'⟩⟩

lemma pathWithin_northColumnPath {n : ℕ} {E : Finset (GridEdge n)}
    (i : Fin (n + 2)) (h : ∀ j : Fin (n + 1), GridEdge.north i j ∈ E) :
    ∀ (k : ℕ) (hk : k ≤ n + 1), PathWithin E (northColumnPath n i k hk) := by
  intro k
  induction k with
  | zero =>
      intro hk
      simp [northColumnPath]
  | succ k ih =>
      intro hk
      have hk' : k ≤ n := by omega
      have hkle : k ≤ n + 1 := Nat.le_of_succ_le hk
      rw [show northColumnPath n i (k + 1) hk =
          (northColumnPath n i k hkle).cons
            (GridArrow.north i ⟨k, Nat.lt_succ_of_le hk'⟩) from rfl]
      exact ⟨ih hkle, by simpa [GridEdge.ofArrow] using h ⟨k, Nat.lt_succ_of_le hk'⟩⟩

lemma qPathEdges_eastRowPath_subset {n : ℕ} {E : Finset (GridEdge n)}
    (j : Fin (n + 2)) (h : ∀ i : Fin (n + 1), GridEdge.east i j ∈ E) :
    ∀ (k : ℕ) (hk : k ≤ n + 1), ∀ e ∈ qPathEdges (eastRowPath n j k hk), e ∈ E := by
  intro k
  induction k with
  | zero =>
      intro hk e he
      simp [eastRowPath] at he
  | succ k ih =>
      intro hk e he
      have hk' : k ≤ n := by omega
      have hkle : k ≤ n + 1 := Nat.le_of_succ_le hk
      rw [show eastRowPath n j (k + 1) hk =
          (eastRowPath n j k hkle).cons
            (GridArrow.east (n := n) ⟨k, Nat.lt_succ_of_le hk'⟩ j) from rfl] at he
      rw [qPathEdges_cons, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact ih hkle e he
      · simpa [GridEdge.ofArrow] using h ⟨k, Nat.lt_succ_of_le hk'⟩

lemma qPathEdges_northColumnPath_subset {n : ℕ} {E : Finset (GridEdge n)}
    (i : Fin (n + 2)) (h : ∀ j : Fin (n + 1), GridEdge.north i j ∈ E) :
    ∀ (k : ℕ) (hk : k ≤ n + 1),
      ∀ e ∈ qPathEdges (northColumnPath n i k hk), e ∈ E := by
  intro k
  induction k with
  | zero =>
      intro hk e he
      simp [northColumnPath] at he
  | succ k ih =>
      intro hk e he
      have hk' : k ≤ n := by omega
      have hkle : k ≤ n + 1 := Nat.le_of_succ_le hk
      rw [show northColumnPath n i (k + 1) hk =
          (northColumnPath n i k hkle).cons
            (GridArrow.north i ⟨k, Nat.lt_succ_of_le hk'⟩) from rfl] at he
      rw [qPathEdges_cons, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact ih hkle e he
      · simpa [GridEdge.ofArrow] using h ⟨k, Nat.lt_succ_of_le hk'⟩

lemma pathWithin_outerPath {n : ℕ} {B : Finset (GridCell n)}
    (houter : outerEdges n ⊆ goodEdges n B) :
    PathWithin (goodEdges n B) (outerPath n) := by
  have hbot : ∀ i : Fin (n + 1), GridEdge.east i (0 : Fin (n + 2)) ∈ goodEdges n B := by
    intro i
    apply houter
    simp [outerEdges]
  have hright : ∀ j : Fin (n + 1),
      GridEdge.north (Fin.last (n + 1)) j ∈ goodEdges n B := by
    intro j
    apply houter
    simp [outerEdges]
  have htop : ∀ i : Fin (n + 1),
      GridEdge.west i (Fin.last (n + 1)) ∈ goodEdges n B := by
    intro i
    apply houter
    simp [outerEdges]
  have hleft : ∀ j : Fin (n + 1),
      GridEdge.south (0 : Fin (n + 2)) j ∈ goodEdges n B := by
    intro j
    apply houter
    simp [outerEdges]
  let last : Fin (n + 2) := Fin.last (n + 1)
  have hbotP : PathWithin (goodEdges n B) (eastRowPath n 0 (n + 1) le_rfl) := by
    apply (pathWithin_iff_qPathEdges_subset _).mpr
    exact qPathEdges_eastRowPath_subset (0 : Fin (n + 2)) hbot (n + 1) le_rfl
  have hrightP : PathWithin (goodEdges n B) (northColumnPath n last (n + 1) le_rfl) := by
    apply (pathWithin_iff_qPathEdges_subset _).mpr
    exact qPathEdges_northColumnPath_subset last hright (n + 1) le_rfl
  have htopP : PathWithin (goodEdges n B)
      (gridPathReverse (eastRowPath n last (n + 1) le_rfl)) := by
    apply pathWithin_gridPathReverse
    intro e he
    have hx := qPathEdges_eastRowPath_subset (E := eastRowEdges n last) last
      (fun i => by simp [eastRowEdges]) (n + 1) le_rfl e he
    simp only [eastRowEdges, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, rfl⟩
    simpa [GridEdge.reverse] using htop i
  have hleftP : PathWithin (goodEdges n B)
      (gridPathReverse (northColumnPath n 0 (n + 1) le_rfl)) := by
    apply pathWithin_gridPathReverse
    intro e he
    have hx := qPathEdges_northColumnPath_subset (E := northColumnEdges n 0) 0
      (fun j => by simp [northColumnEdges]) (n + 1) le_rfl e he
    simp only [northColumnEdges, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨j, rfl⟩
    simpa [GridEdge.reverse] using hleft j
  rw [outerPath]
  exact (pathWithin_comp _ _).mpr
    ⟨(pathWithin_comp _ _).mpr ⟨(pathWithin_comp _ _).mpr ⟨hbotP, hrightP⟩, htopP⟩, hleftP⟩

lemma goodCell_product_eq_one
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ}
    {B : Finset (GridCell n)} (D : GoodGridTransportData n Z B)
    {c : GridCell n} (hc : c ∉ B)
    (hloop : ∃ i, ∀ t,
      D.pathInZ (cellPath n c) (pathWithin_cellPath hc) t ∈ U i) :
    ∏ e ∈ cellEdges n c, fullEdgeWeight hUopen hUcover ω D e = 1 := by
  obtain ⟨i, hi⟩ := hloop
  have h1 : LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
      (D.pathInZ (cellPath n c) (pathWithin_cellPath hc)) = 1 :=
    cocycleTransport_eq_one_of_mem_single hUopen hUcover ω i _ hi
  have h2 : LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
      (D.pathInZ (cellPath n c) (pathWithin_cellPath hc)) =
      qPathWeight (fullEdgeWeight hUopen hUcover ω D) (cellPath n c) :=
    cocycleTransport_pathInZOn_closed hUopen hUcover ω D (cellPath n c)
      (pathWithin_cellPath hc)
  rw [h2] at h1
  rw [← qPathWeight_cellPath (fullEdgeWeight hUopen hUcover ω D) c]
  exact h1

lemma outerEdges_subset_goodEdges_of_outer_cell_good {n : ℕ}
    {B : Finset (GridCell n)}
    (h : ∀ e ∈ outerEdges n, ∃ c, c ∉ B ∧ e ∈ cellEdges n c) :
    outerEdges n ⊆ goodEdges n B := by
  intro e he
  obtain ⟨c, hc, hce⟩ := h e he
  exact Finset.mem_biUnion.mpr
    ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩, hce⟩

/-- Good-cell-only grid factorization: transport is required only on edges of good cells.
The outer-boundary transport of the square factors as the product of the weights on the
unshared boundary edges of the bad cells; for a bad-boundary edge the weight is the
inverse of the weight of the reverse good edge, so no transport datum on bad edges is
needed. -/
theorem cocycleTransport_outer_eq_prod_badBoundary_goodCells
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ} {B : Finset (GridCell n)}
    (D : GoodGridTransportData n Z B)
    (hrevE : ∀ e : GridEdge n, (he : e ∈ goodEdges n B) →
      (he' : e.reverse ∈ goodEdges n B) →
      LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e.reverse he') =
        (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e he))⁻¹)
    (houter : outerEdges n ⊆ goodEdges n B)
    (hgood : ∀ (c : GridCell n) (hc : c ∉ B), ∃ i, ∀ t,
      D.pathInZ (cellPath n c) (pathWithin_cellPath hc) t ∈ U i) :
    LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
        (D.pathInZ (outerPath n) (pathWithin_outerPath houter)) =
      ∏ e ∈ badBoundaryEdges n B, fullEdgeWeight hUopen hUcover ω D e := by
  classical
  let w : GridEdge n → G := fullEdgeWeight hUopen hUcover ω D
  have hrevw : ∀ e, w e.reverse = (w e)⁻¹ :=
    fullEdgeWeight_reverse hUopen hUcover ω D hrevE
  have houterW : LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
      (D.pathInZ (outerPath n) (pathWithin_outerPath houter)) =
      ∏ e ∈ outerEdges n, w e := by
    rw [cocycleTransport_pathInZOn_closed]
    exact qPathWeight_outerPath w hrevw
  have hall : ∏ e ∈ outerEdges n, w e =
      ∏ c : GridCell n, ∏ e ∈ cellEdges n c, w e :=
    (prod_cells_eq_outerEdges w hrevw).symm
  have hgoodone : ∀ c : GridCell n, c ∉ B → ∏ e ∈ cellEdges n c, w e = 1 := by
    intro c hc
    exact goodCell_product_eq_one hUopen hUcover ω D hc (hgood c hc)
  have hsplit : (∏ c : GridCell n, ∏ e ∈ cellEdges n c, w e) =
      (∏ c ∈ Finset.univ \ B, ∏ e ∈ cellEdges n c, w e) *
        ∏ c ∈ B, ∏ e ∈ cellEdges n c, w e :=
    (Finset.prod_sdiff (s₁ := B) (s₂ := Finset.univ) (f := fun c =>
      ∏ e ∈ cellEdges n c, w e) (Finset.subset_univ B)).symm
  have hgoodprod : (∏ c ∈ Finset.univ \ B, ∏ e ∈ cellEdges n c, w e) = 1 := by
    apply Finset.prod_eq_one
    intro c hc
    rw [Finset.mem_sdiff] at hc
    exact hgoodone c hc.2
  have hbadprod : (∏ c ∈ B, ∏ e ∈ cellEdges n c, w e) =
      ∏ e ∈ badEdges n B, w e := prod_cells_eq_badEdges w B
  rw [houterW, hall, hsplit, hgoodprod, one_mul, hbadprod,
    prod_badEdges_eq_badBoundary w hrevw B]

/-- Good-cell-only version of the trivial-boundary corollary. -/
theorem cocycleTransport_outer_eq_one_of_badBoundary_trivial_goodCells
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ} {B : Finset (GridCell n)}
    (D : GoodGridTransportData n Z B)
    (hrevE : ∀ e : GridEdge n, (he : e ∈ goodEdges n B) →
      (he' : e.reverse ∈ goodEdges n B) →
      LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e.reverse he') =
        (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e he))⁻¹)
    (houter : outerEdges n ⊆ goodEdges n B)
    (hgood : ∀ (c : GridCell n) (hc : c ∉ B), ∃ i, ∀ t,
      D.pathInZ (cellPath n c) (pathWithin_cellPath hc) t ∈ U i)
    (htriv : ∀ e ∈ badBoundaryEdges n B, fullEdgeWeight hUopen hUcover ω D e = 1) :
    LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
        (D.pathInZ (outerPath n) (pathWithin_outerPath houter)) = 1 := by
  rw [cocycleTransport_outer_eq_prod_badBoundary_goodCells hUopen hUcover ω D
    hrevE houter hgood]
  exact Finset.prod_eq_one (fun e he => htriv e he)

end GoodCellFactorization


section BadBoundarySuccessor

/-- The four grid directions. -/
inductive GridDir
  | east | north | west | south
  deriving DecidableEq

/-- Rotate a grid direction by a left turn. -/
def GridDir.left : GridDir → GridDir
  | .east => .north
  | .north => .west
  | .west => .south
  | .south => .east

/-- Rotate a grid direction by a right turn. -/
def GridDir.right : GridDir → GridDir
  | .east => .south
  | .south => .west
  | .west => .north
  | .north => .east

/-- Direction of a grid edge. -/
def GridEdge.dir {n : ℕ} : GridEdge n → GridDir
  | .east _ _ => .east
  | .north _ _ => .north
  | .west _ _ => .west
  | .south _ _ => .south

/-- First edge leaving a grid vertex in a given direction, if it exists. -/
def edgeFromVertexDir (n : ℕ) (v : GridVertex n) : GridDir → Option (GridEdge n)
  | .east =>
      if h : v.1.val < n + 1 then
        some (GridEdge.east (⟨v.1.val, h⟩ : Fin (n + 1)) v.2)
      else none
  | .north =>
      if h : v.2.val < n + 1 then
        some (GridEdge.north v.1 (⟨v.2.val, h⟩ : Fin (n + 1)))
      else none
  | .west =>
      if h : 0 < v.1.val then
        some (GridEdge.west (⟨v.1.val - 1, by omega⟩ : Fin (n + 1)) v.2)
      else none
  | .south =>
      if h : 0 < v.2.val then
        some (GridEdge.south v.1 (⟨v.2.val - 1, by omega⟩ : Fin (n + 1)))
      else none

/-- Candidate successor edges at the head of an oriented grid edge, ordered
left turn, straight, right turn. -/
def nextBadCandidates (n : ℕ) (e : GridEdge n) : List (GridEdge n) :=
  let d := e.dir
  ((edgeFromVertexDir n e.end d.left).toList ++
    (edgeFromVertexDir n e.end d).toList) ++
    (edgeFromVertexDir n e.end d.right).toList

/-- First edge in a list that belongs to a finite set, if any. -/
def firstInSet {n : ℕ} (S : Finset (GridEdge n)) : List (GridEdge n) → Option (GridEdge n)
  | [] => none
  | e :: es => if e ∈ S then some e else firstInSet S es

/-- Successor of a bad-boundary edge: at its head, choose the leftmost among
left-turn, straight, right-turn edges which is again a bad-boundary edge.  Outside the
bad boundary we return the input edge, so the self-map property on `badBoundaryEdges`
is the substantive statement below. -/
def nextBadArrow (n : ℕ) (B : Finset (GridCell n)) (e : GridEdge n) : GridEdge n :=
  match firstInSet (badBoundaryEdges n B) (nextBadCandidates n e) with
  | some e' => e'
  | none => e

end BadBoundarySuccessor

section PermutationCycleProduct

open Equiv Equiv.Perm

lemma prod_support_eq_prod_cycleFactors {α : Type*} [Fintype α] [DecidableEq α]
    {G : Type*} [CommMonoid G] (σ : Equiv.Perm α) (w : α → G) :
    ∏ x ∈ σ.support, w x =
      ∏ c ∈ σ.cycleFactorsFinset, ∏ x ∈ c.support, w x := by
  classical
  have hpair : Set.PairwiseDisjoint (↑σ.cycleFactorsFinset)
      (fun c : Equiv.Perm α => c.support) := by
    intro c hc c' hc' hne
    exact (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hc hc' hne).disjoint_support
  have hbi : σ.cycleFactorsFinset.biUnion (fun c : Equiv.Perm α => c.support) =
      σ.support := by
    ext x
    rw [Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset]
    simp [Finset.mem_biUnion]
  rw [← hbi, Finset.prod_biUnion hpair]

/-- Extend an injective self-map of a finite set to a permutation of the subtype of
elements of that set. -/
noncomputable def permOfInjOn {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    (f : α → α) (hmem : ∀ x ∈ S, f x ∈ S) (hinj : Set.InjOn f S) :
    Equiv.Perm {x : α // x ∈ S} :=
  Equiv.ofBijective (fun x : {x : α // x ∈ S} => ⟨f x.1, hmem x.1 x.2⟩) (by
    rw [← Finite.injective_iff_bijective]
    intro x y hxy
    exact Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy)))

/-- Product factorization over the cycles of an injective self-map of a finite set which
has no fixed points on that set. -/
lemma prod_eq_cycleFactors_of_injOn {α : Type*} [Fintype α] [DecidableEq α]
    {G : Type*} [CommMonoid G] {S : Finset α} {f : α → α}
    (hmem : ∀ x ∈ S, f x ∈ S) (hinj : Set.InjOn f S)
    (hfix : ∀ x ∈ S, f x ≠ x) (w : α → G) :
    ∏ x ∈ S, w x =
      ∏ c ∈ (permOfInjOn S f hmem hinj).cycleFactorsFinset,
        ∏ x ∈ c.support, w x.1 := by
  classical
  let σ := permOfInjOn S f hmem hinj
  have hsub : (∏ x ∈ S, w x) = ∏ x : {x : α // x ∈ S}, w x.1 :=
    Finset.prod_subtype S (fun x => Iff.rfl) w
  have hsupp : σ.support = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    rw [Equiv.Perm.mem_support]
    intro hxe
    apply hfix x.1 x.2
    exact congrArg Subtype.val hxe
  rw [hsub, ← hsupp]
  exact prod_support_eq_prod_cycleFactors σ (fun x : {x : α // x ∈ S} => w x.1)

end PermutationCycleProduct


section FirstInSetLemmas

lemma firstInSet_eq_some_mem {n : ℕ} {S : Finset (GridEdge n)} {l : List (GridEdge n)}
    {x : GridEdge n} (h : firstInSet S l = some x) : x ∈ S := by
  induction l with
  | nil => simp [firstInSet] at h
  | cons e es ih =>
      by_cases he : e ∈ S
      · simp [firstInSet, he] at h
        exact h ▸ he
      · simp [firstInSet, he] at h
        exact ih h

lemma firstInSet_eq_some_mem_list {n : ℕ} {S : Finset (GridEdge n)}
    {l : List (GridEdge n)} {x : GridEdge n}
    (h : firstInSet S l = some x) : x ∈ l := by
  induction l with
  | nil => simp [firstInSet] at h
  | cons e es ih =>
      by_cases he : e ∈ S
      · simp [firstInSet, he] at h
        exact List.mem_cons.mpr (Or.inl h.symm)
      · simp [firstInSet, he] at h
        exact List.mem_cons.mpr (Or.inr (ih h))

lemma firstInSet_eq_some_of_exists {n : ℕ} {S : Finset (GridEdge n)}
    {l : List (GridEdge n)} (h : ∃ x ∈ l, x ∈ S) :
    ∃ y, firstInSet S l = some y := by
  induction l with
  | nil => simp at h
  | cons e es ih =>
      by_cases he : e ∈ S
      · exact ⟨e, by simp [firstInSet, he]⟩
      · have h' : ∃ x ∈ es, x ∈ S := by
          rcases h with ⟨x, hx, hxS⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact absurd hxS he
          · exact ⟨x, hx', hxS⟩
        obtain ⟨y, hy⟩ := ih h'
        exact ⟨y, by simp [firstInSet, he, hy]⟩

lemma firstInSet_eq_none_iff_forall_not_mem {n : ℕ} {S : Finset (GridEdge n)}
    {l : List (GridEdge n)} :
    firstInSet S l = none ↔ ∀ x ∈ l, x ∉ S := by
  induction l with
  | nil => simp [firstInSet]
  | cons e es ih =>
      by_cases he : e ∈ S
      · simp [firstInSet, he]
      · simp [firstInSet, he, ih]

lemma nextBadArrow_mem_of_exists_candidate {n : ℕ} {B : Finset (GridCell n)}
    {e : GridEdge n}
    (h : ∃ x ∈ nextBadCandidates n e, x ∈ badBoundaryEdges n B) :
    nextBadArrow n B e ∈ badBoundaryEdges n B := by
  obtain ⟨y, hy⟩ := firstInSet_eq_some_of_exists h
  unfold nextBadArrow
  rw [hy]
  exact firstInSet_eq_some_mem hy

end FirstInSetLemmas

section BadBoundaryLocalGeometry

variable {n : ℕ}

lemma mem_badEdges_iff_exists_cell {n : ℕ} {B : Finset (GridCell n)} {e : GridEdge n} :
    e ∈ badEdges n B ↔ ∃ c ∈ B, e ∈ cellEdges n c := by
  simp [badEdges]

lemma east_mem_badEdges_iff {n : ℕ} {B : Finset (GridCell n)}
    (i : Fin (n + 1)) (j : Fin (n + 2)) :
    GridEdge.east i j ∈ badEdges n B ↔
      ∃ hj : j ≠ Fin.last (n + 1), (i, j.castPred hj) ∈ B := by
  rw [mem_badEdges_iff_exists_cell]
  constructor
  · rintro ⟨c, hcB, he⟩
    rw [east_mem_cellEdges] at he
    rcases he with ⟨h1, h2⟩
    have hne : j ≠ Fin.last (n + 1) := by
      rw [h2]; exact Fin.castSucc_ne_last c.2
    refine ⟨hne, ?_⟩
    have hc : (i, j.castPred hne) = c := by
      apply Prod.ext
      · exact h1
      · apply Fin.ext
        rw [Fin.coe_castPred]
        exact congrArg Fin.val h2
    rw [hc]; exact hcB
  · rintro ⟨hj, hmem⟩
    refine ⟨(i, j.castPred hj), hmem, ?_⟩
    rw [east_mem_cellEdges]
    exact ⟨rfl, (Fin.castSucc_castPred j hj).symm⟩

lemma west_mem_badEdges_iff {n : ℕ} {B : Finset (GridCell n)}
    (i : Fin (n + 1)) (j : Fin (n + 2)) :
    GridEdge.west i j ∈ badEdges n B ↔
      ∃ hj : j ≠ 0, (i, j.pred hj) ∈ B := by
  rw [mem_badEdges_iff_exists_cell]
  constructor
  · rintro ⟨c, hcB, he⟩
    rw [west_mem_cellEdges] at he
    rcases he with ⟨h1, h2⟩
    have hne : j ≠ 0 := by rw [h2]; exact Fin.succ_ne_zero c.2
    refine ⟨hne, ?_⟩
    have hc : (i, j.pred hne) = c := by
      apply Prod.ext
      · exact h1
      · apply Fin.ext
        rw [Fin.val_pred]
        have := congrArg Fin.val h2
        simp only [Fin.val_succ] at this
        omega
    rw [hc]; exact hcB
  · rintro ⟨hj, hmem⟩
    refine ⟨(i, j.pred hj), hmem, ?_⟩
    rw [west_mem_cellEdges]
    exact ⟨rfl, (Fin.succ_pred j hj).symm⟩

lemma north_mem_badEdges_iff {n : ℕ} {B : Finset (GridCell n)}
    (i : Fin (n + 2)) (j : Fin (n + 1)) :
    GridEdge.north i j ∈ badEdges n B ↔
      ∃ hi : i ≠ 0, (i.pred hi, j) ∈ B := by
  rw [mem_badEdges_iff_exists_cell]
  constructor
  · rintro ⟨c, hcB, he⟩
    rw [north_mem_cellEdges] at he
    rcases he with ⟨h1, h2⟩
    have hne : i ≠ 0 := by rw [h1]; exact Fin.succ_ne_zero c.1
    refine ⟨hne, ?_⟩
    have hc : (i.pred hne, j) = c := by
      apply Prod.ext
      · apply Fin.ext
        rw [Fin.val_pred]
        have := congrArg Fin.val h1
        simp only [Fin.val_succ] at this
        omega
      · exact h2
    rw [hc]; exact hcB
  · rintro ⟨hi, hmem⟩
    refine ⟨(i.pred hi, j), hmem, ?_⟩
    rw [north_mem_cellEdges]
    exact ⟨(Fin.succ_pred i hi).symm, rfl⟩

lemma south_mem_badEdges_iff {n : ℕ} {B : Finset (GridCell n)}
    (i : Fin (n + 2)) (j : Fin (n + 1)) :
    GridEdge.south i j ∈ badEdges n B ↔
      ∃ hi : i ≠ Fin.last (n + 1), (i.castPred hi, j) ∈ B := by
  rw [mem_badEdges_iff_exists_cell]
  constructor
  · rintro ⟨c, hcB, he⟩
    rw [south_mem_cellEdges] at he
    rcases he with ⟨h1, h2⟩
    have hne : i ≠ Fin.last (n + 1) := by
      rw [h1]; exact Fin.castSucc_ne_last c.1
    refine ⟨hne, ?_⟩
    have hc : (i.castPred hne, j) = c := by
      apply Prod.ext
      · apply Fin.ext
        rw [Fin.coe_castPred]
        exact congrArg Fin.val h1
      · exact h2
    rw [hc]; exact hcB
  · rintro ⟨hi, hmem⟩
    refine ⟨(i.castPred hi, j), hmem, ?_⟩
    rw [south_mem_cellEdges]
    exact ⟨(Fin.castSucc_castPred i hi).symm, rfl⟩

lemma east_cand_north {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2))
    (h : j ≠ Fin.last (n + 1)) :
    GridEdge.north i.succ (j.castPred h) ∈ nextBadCandidates n (GridEdge.east i j) := by
  have hval : j.val < n + 1 := by
    have hjlt := j.isLt
    by_contra hc
    apply h
    apply Fin.ext
    simp only [Fin.val_last]
    omega
  have hcast : j.castPred h = ⟨j.val, hval⟩ := by
    apply Fin.ext
    rw [Fin.coe_castPred]
  simp [nextBadCandidates, edgeFromVertexDir, GridEdge.dir, GridDir.left,
    hval, hcast]

lemma east_cand_straight {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2))
    (h : i.val < n) :
    GridEdge.east (i.succ.castPred (by
      intro hh
      have := congrArg Fin.val hh
      simp only [Fin.val_succ, Fin.val_last] at this
      omega)) j ∈ nextBadCandidates n (GridEdge.east i j) := by
  have hne : i.succ ≠ Fin.last (n + 1) := by
    intro hh
    have := congrArg Fin.val hh
    simp only [Fin.val_succ, Fin.val_last] at this
    omega
  have hval : i.succ.val < n + 1 := by simp; omega
  have hcast : i.succ.castPred hne = ⟨i.succ.val, hval⟩ := by
    apply Fin.ext
    rw [Fin.coe_castPred]
  simp [nextBadCandidates, edgeFromVertexDir, GridEdge.dir, GridDir.left, GridDir.right,
    hcast, h]

lemma east_cand_south {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2))
    (h : j ≠ 0) :
    GridEdge.south i.succ (j.pred h) ∈ nextBadCandidates n (GridEdge.east i j) := by
  have hval : 0 < j.val := by
    have := j.isLt
    by_contra hc
    apply h
    apply Fin.ext
    simp only [Fin.val_zero]
    omega
  have hpred : j.pred h = ⟨j.val - 1, by omega⟩ := by
    apply Fin.ext
    rw [Fin.val_pred]
  simp [nextBadCandidates, edgeFromVertexDir, GridEdge.dir, GridDir.right,
    hval, hpred]

lemma north_boundary_of_cell {n : ℕ} {B : Finset (GridCell n)}
    {i : Fin (n + 2)} {j : Fin (n + 1)} {cL : GridCell n}
    (hpos : i ≠ 0) (heqL : ∀ (hi : i ≠ 0), (i.pred hi, j) = cL) (hL : cL ∈ B)
    (hR : ∀ (hi : i ≠ Fin.last (n + 1)), (i.castPred hi, j) ∉ B) :
    GridEdge.north i j ∈ badBoundaryEdges n B := by
  rw [badBoundaryEdges, Finset.mem_filter, GridEdge.reverse,
    north_mem_badEdges_iff, south_mem_badEdges_iff]
  constructor
  · refine ⟨hpos, ?_⟩
    rw [heqL hpos]; exact hL
  · rintro ⟨hlast, hmem⟩
    exact hR hlast hmem

lemma south_boundary_of_cell {n : ℕ} {B : Finset (GridCell n)}
    {i : Fin (n + 2)} {j : Fin (n + 1)} {cL : GridCell n}
    (hlast : i ≠ Fin.last (n + 1))
    (heqL : ∀ (hi : i ≠ Fin.last (n + 1)), (i.castPred hi, j) = cL) (hL : cL ∈ B)
    (hR : ∀ (hi : i ≠ 0), (i.pred hi, j) ∉ B) :
    GridEdge.south i j ∈ badBoundaryEdges n B := by
  rw [badBoundaryEdges, Finset.mem_filter, GridEdge.reverse,
    south_mem_badEdges_iff, north_mem_badEdges_iff]
  constructor
  · refine ⟨hlast, ?_⟩
    rw [heqL hlast]; exact hL
  · rintro ⟨h0, hmem⟩
    exact hR h0 hmem

lemma east_boundary_of_cell {n : ℕ} {B : Finset (GridCell n)}
    {i : Fin (n + 1)} {j : Fin (n + 2)} {cL : GridCell n}
    (hlast : j ≠ Fin.last (n + 1))
    (heqL : ∀ (hj : j ≠ Fin.last (n + 1)), (i, j.castPred hj) = cL) (hL : cL ∈ B)
    (hR : ∀ (hj : j ≠ 0), (i, j.pred hj) ∉ B) :
    GridEdge.east i j ∈ badBoundaryEdges n B := by
  rw [badBoundaryEdges, Finset.mem_filter, GridEdge.reverse,
    east_mem_badEdges_iff, west_mem_badEdges_iff]
  constructor
  · refine ⟨hlast, ?_⟩
    rw [heqL hlast]; exact hL
  · rintro ⟨hj, hmem⟩
    exact hR hj hmem

lemma west_boundary_of_cell {n : ℕ} {B : Finset (GridCell n)}
    {i : Fin (n + 1)} {j : Fin (n + 2)} {cL : GridCell n}
    (h0 : j ≠ 0)
    (heqL : ∀ (hj : j ≠ 0), (i, j.pred hj) = cL) (hL : cL ∈ B)
    (hR : ∀ (hj : j ≠ Fin.last (n + 1)), (i, j.castPred hj) ∉ B) :
    GridEdge.west i j ∈ badBoundaryEdges n B := by
  rw [badBoundaryEdges, Finset.mem_filter, GridEdge.reverse,
    west_mem_badEdges_iff, east_mem_badEdges_iff]
  constructor
  · refine ⟨h0, ?_⟩
    rw [heqL h0]; exact hL
  · rintro ⟨hj, hmem⟩
    exact hR hj hmem

lemma east_exists_candidate {n : ℕ} {B : Finset (GridCell n)}
    {i : Fin (n + 1)} {j : Fin (n + 2)}
    (h : GridEdge.east i j ∈ badBoundaryEdges n B) :
    ∃ x ∈ nextBadCandidates n (GridEdge.east i j), x ∈ badBoundaryEdges n B := by
  simp only [badBoundaryEdges, Finset.mem_filter, GridEdge.reverse,
    east_mem_badEdges_iff, west_mem_badEdges_iff] at h
  rcases h with ⟨⟨hlast, habove⟩, hbelow⟩
  let jr : Fin (n + 1) := j.castPred hlast
  have hjreq : ∀ (hk : j ≠ Fin.last (n + 1)), j.castPred hk = jr := by
    intro hk
    apply Fin.ext
    dsimp [jr]
  have hpred_eq : ∀ (hk hk' : j ≠ 0), j.pred hk = j.pred hk' := by
    intro hk hk'
    apply Fin.ext
    simp [Fin.val_pred]
  by_cases hi : i.val < n
  · have hne : i.succ ≠ Fin.last (n + 1) := by
      intro hh
      have hv := congrArg Fin.val hh
      simp only [Fin.val_succ, Fin.val_last] at hv
      omega
    let i' : Fin (n + 1) := i.succ.castPred hne
    have hi'eq : ∀ (hk : i.succ ≠ Fin.last (n + 1)), i.succ.castPred hk = i' := by
      intro hk
      apply Fin.ext
      dsimp [i']
    by_cases hNE : (i', jr) ∈ B
    · by_cases h0 : j ≠ 0
      · have hbelow0 : (i, j.pred h0) ∉ B := by
          intro hm
          exact hbelow ⟨h0, hm⟩
        by_cases hSE : (i', j.pred h0) ∈ B
        · refine ⟨GridEdge.south i.succ (j.pred h0), ?_, ?_⟩
          · exact east_cand_south i j h0
          · apply south_boundary_of_cell (cL := (i', j.pred h0)) hne
            · intro hk
              apply Prod.ext
              · exact hi'eq hk
              · rfl
            · exact hSE
            · intro hk
              have hpred : (i.succ).pred hk = i := Fin.pred_succ i
              rw [hpred]
              exact hbelow0
        · refine ⟨GridEdge.east i' j, ?_, ?_⟩
          · have hc := east_cand_straight i j hi
            have hk : i.succ.castPred (by
                intro hh
                have hv := congrArg Fin.val hh
                simp only [Fin.val_succ, Fin.val_last] at hv
                omega) = i' := hi'eq _
            simpa [hk] using hc
          · apply east_boundary_of_cell (cL := (i', jr)) hlast
            · intro hk
              apply Prod.ext
              · rfl
              · exact hjreq hk
            · exact hNE
            · intro hk
              have : j.pred hk = j.pred h0 := hpred_eq hk h0
              rw [this]
              exact hSE
      · have hjzero : j = 0 := not_not.mp h0
        refine ⟨GridEdge.east i' j, ?_, ?_⟩
        · have hc := east_cand_straight i j hi
          have hk : i.succ.castPred (by
              intro hh
              have hv := congrArg Fin.val hh
              simp only [Fin.val_succ, Fin.val_last] at hv
              omega) = i' := hi'eq _
          simpa [hk] using hc
        · apply east_boundary_of_cell (cL := (i', jr)) hlast
          · intro hk
            apply Prod.ext
            · rfl
            · exact hjreq hk
          · exact hNE
          · intro hk
            exact absurd hk h0
    · refine ⟨GridEdge.north i.succ jr, ?_, ?_⟩
      · exact east_cand_north i j hlast
      · apply north_boundary_of_cell (cL := (i, jr))
          (i := i.succ) (j := jr) (Fin.succ_ne_zero i)
        · intro hk
          apply Prod.ext
          · exact Fin.pred_succ i (h := hk)
          · rfl
        · exact habove
        · intro hk
          have hck : (i.succ.castPred hk, jr) = (i', jr) := by
            apply Prod.ext
            · exact hi'eq hk
            · rfl
          rw [hck]
          exact hNE
  · have hisucc_last : i.succ = Fin.last (n + 1) := by
      apply Fin.ext
      simp only [Fin.val_succ, Fin.val_last]
      have hi_lt := i.isLt
      omega
    refine ⟨GridEdge.north i.succ jr, ?_, ?_⟩
    · exact east_cand_north i j hlast
    · apply north_boundary_of_cell (cL := (i, jr))
        (i := i.succ) (j := jr) (Fin.succ_ne_zero i)
      · intro hk
        apply Prod.ext
        · exact Fin.pred_succ i (h := hk)
        · rfl
      · exact habove
      · intro hk
        exact absurd hisucc_last hk

lemma north_cand_west {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) (h : i ≠ 0) :
    GridEdge.west (i.pred h) j.succ ∈ nextBadCandidates n (GridEdge.north i j) := by
  have hval : 0 < i.val := by
    have hi := i.isLt
    by_contra hc
    apply h
    apply Fin.ext
    simp only [Fin.val_zero]
    omega
  have hpred : i.pred h = ⟨i.val - 1, by omega⟩ := by
    apply Fin.ext
    rw [Fin.val_pred]
  simp [nextBadCandidates, edgeFromVertexDir, GridEdge.dir, GridDir.left,
    GridDir.right, hval, hpred]

lemma north_cand_straight {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (h : j.val < n) :
    GridEdge.north i (j.succ.castPred (by
      intro hh
      have hv := congrArg Fin.val hh
      simp only [Fin.val_succ, Fin.val_last] at hv
      omega)) ∈ nextBadCandidates n (GridEdge.north i j) := by
  have hne : j.succ ≠ Fin.last (n + 1) := by
    intro hh
    have hv := congrArg Fin.val hh
    simp only [Fin.val_succ, Fin.val_last] at hv
    omega
  have hval : j.succ.val < n + 1 := by simp; omega
  have hcast : j.succ.castPred hne = ⟨j.succ.val, hval⟩ := by
    apply Fin.ext
    rw [Fin.coe_castPred]
  simp [nextBadCandidates, edgeFromVertexDir, GridEdge.dir, GridDir.left, GridDir.right,
    hcast, h]

lemma north_cand_east {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (h : i.val < n + 1) :
    GridEdge.east (i.castPred (by
      intro hh
      have hv := congrArg Fin.val hh
      simp only [Fin.val_last] at hv
      omega)) j.succ ∈ nextBadCandidates n (GridEdge.north i j) := by
  have hne : i ≠ Fin.last (n + 1) := by
    intro hh
    have hv := congrArg Fin.val hh
    simp only [Fin.val_last] at hv
    omega
  have hle : i.val ≤ n := by omega
  have hcast : i.castPred hne = ⟨i.val, by omega⟩ := by
    apply Fin.ext
    rw [Fin.coe_castPred]
  simp [nextBadCandidates, edgeFromVertexDir, GridEdge.dir, GridDir.left, GridDir.right,
    hle, hcast]

lemma north_exists_candidate {n : ℕ} {B : Finset (GridCell n)}
    {i : Fin (n + 2)} {j : Fin (n + 1)}
    (h : GridEdge.north i j ∈ badBoundaryEdges n B) :
    ∃ x ∈ nextBadCandidates n (GridEdge.north i j), x ∈ badBoundaryEdges n B := by
  simp only [badBoundaryEdges, Finset.mem_filter, GridEdge.reverse,
    north_mem_badEdges_iff, south_mem_badEdges_iff] at h
  rcases h with ⟨⟨hi0, hleft⟩, hright⟩
  let iL : Fin (n + 1) := i.pred hi0
  have hipred_eq : ∀ (hk : i ≠ 0), i.pred hk = iL := by
    intro hk
    apply Fin.ext
    dsimp [iL]
  have hleft' : (iL, j) ∈ B := hleft
  have hright' : ∀ (hk : i ≠ Fin.last (n + 1)), (i.castPred hk, j) ∉ B := by
    intro hk hmem
    exact hright ⟨hk, hmem⟩
  have hsucc_pred : ∀ (hk : j.succ ≠ 0), j.succ.pred hk = j := by
    intro hk
    apply Fin.ext
    rw [Fin.val_pred]
    simp
  by_cases hjtop : j.val < n
  · have hup : j.succ ≠ Fin.last (n + 1) := by
      intro hh
      have hv := congrArg Fin.val hh
      simp only [Fin.val_succ, Fin.val_last] at hv
      omega
    let jup : Fin (n + 1) := j.succ.castPred hup
    have hjup_eq : ∀ (hk : j.succ ≠ Fin.last (n + 1)),
        j.succ.castPred hk = jup := by
      intro hk
      apply Fin.ext
      dsimp [jup]
    by_cases hNW : (iL, jup) ∈ B
    · by_cases hi : i ≠ Fin.last (n + 1)
      · let iR : Fin (n + 1) := i.castPred hi
        have hireq : ∀ (hk : i ≠ Fin.last (n + 1)), i.castPred hk = iR := by
          intro hk
          apply Fin.ext
          dsimp [iR]
        by_cases hNE : (iR, jup) ∈ B
        · refine ⟨GridEdge.east iR j.succ, ?_, ?_⟩
          · have hi_lt : i.val < n + 1 := by
              have := i.isLt
              by_contra hc
              apply hi
              apply Fin.ext
              simp only [Fin.val_last]
              omega
            have hcand := north_cand_east i j hi_lt
            have hk : i.castPred (by
                intro hh
                have hv := congrArg Fin.val hh
                simp only [Fin.val_last] at hv
                omega) = iR := hireq _
            simpa [hk] using hcand
          · apply east_boundary_of_cell (cL := (iR, jup)) hup
            · intro hk
              apply Prod.ext
              · rfl
              · exact hjup_eq hk
            · exact hNE
            · intro hk
              have hcell : (iR, j.succ.pred hk) = (iR, j) := by
                apply Prod.ext
                · rfl
                · exact hsucc_pred hk
              rw [hcell]
              exact hright' hi
        · refine ⟨GridEdge.north i jup, ?_, ?_⟩
          · have hcand := north_cand_straight i j hjtop
            have hk : j.succ.castPred (by
                intro hh
                have hv := congrArg Fin.val hh
                simp only [Fin.val_succ, Fin.val_last] at hv
                omega) = jup := hjup_eq _
            simpa [hk] using hcand
          · apply north_boundary_of_cell (cL := (iL, jup))
              (i := i) (j := jup) hi0
            · intro hk
              apply Prod.ext
              · exact hipred_eq hk
              · rfl
            · exact hNW
            · intro hk
              have hcell : (i.castPred hk, jup) = (iR, jup) := by
                apply Prod.ext
                · exact hireq hk
                · rfl
              rw [hcell]
              exact hNE
      · refine ⟨GridEdge.north i jup, ?_, ?_⟩
        · have hcand := north_cand_straight i j hjtop
          have hk : j.succ.castPred (by
              intro hh
              have hv := congrArg Fin.val hh
              simp only [Fin.val_succ, Fin.val_last] at hv
              omega) = jup := hjup_eq _
          simpa [hk] using hcand
        · apply north_boundary_of_cell (cL := (iL, jup))
            (i := i) (j := jup) hi0
          · intro hk
            apply Prod.ext
            · exact hipred_eq hk
            · rfl
          · exact hNW
          · intro hk
            exact absurd hk hi
    · refine ⟨GridEdge.west iL j.succ, ?_, ?_⟩
      · have hcand := north_cand_west i j hi0
        simpa [iL] using hcand
      · apply west_boundary_of_cell (cL := (iL, j)) (Fin.succ_ne_zero j)
        · intro hk
          apply Prod.ext
          · rfl
          · exact hsucc_pred hk
        · exact hleft'
        · intro hk
          have hcell : (iL, j.succ.castPred hk) = (iL, jup) := by
            apply Prod.ext
            · rfl
            · exact hjup_eq hk
          rw [hcell]
          exact hNW
  · have hsucc_last : j.succ = Fin.last (n + 1) := by
      apply Fin.ext
      simp only [Fin.val_succ, Fin.val_last]
      have hjlt := j.isLt
      omega
    refine ⟨GridEdge.west iL j.succ, ?_, ?_⟩
    · have hcand := north_cand_west i j hi0
      simpa [iL] using hcand
    · apply west_boundary_of_cell (cL := (iL, j)) (Fin.succ_ne_zero j)
      · intro hk
        apply Prod.ext
        · rfl
        · exact hsucc_pred hk
      · exact hleft'
      · intro hk
        exact absurd hsucc_last hk

lemma west_cand_south {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) (h : j ≠ 0) :
    GridEdge.south i.castSucc (j.pred h) ∈ nextBadCandidates n (GridEdge.west i j) := by
  have hval : 0 < j.val := by
    have hjlt := j.isLt
    by_contra hc
    apply h
    apply Fin.ext
    simp only [Fin.val_zero]
    omega
  have hpred : j.pred h = ⟨j.val - 1, by omega⟩ := by
    apply Fin.ext
    rw [Fin.val_pred]
  simp [nextBadCandidates, edgeFromVertexDir, GridEdge.dir, GridDir.left, GridDir.right,
    hval, hpred]

lemma west_cand_straight {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) (h : i ≠ 0) :
    GridEdge.west (i.pred h).castSucc j ∈ nextBadCandidates n (GridEdge.west i j) := by
  have hval : 0 < i.val := by
    have hi := i.isLt
    by_contra hc
    apply h
    apply Fin.ext
    simp only [Fin.val_zero]
    omega
  have hpred : (i.pred h).castSucc = ⟨i.val - 1, by omega⟩ := by
    apply Fin.ext
    rw [Fin.val_castSucc, Fin.val_pred]
  simp [nextBadCandidates, edgeFromVertexDir, GridEdge.dir, GridDir.left, GridDir.right,
    hval, hpred]

lemma west_cand_north {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2))
    (h : j ≠ Fin.last (n + 1)) :
    GridEdge.north i.castSucc (j.castPred h) ∈ nextBadCandidates n (GridEdge.west i j) := by
  have hval : j.val < n + 1 := by
    have hjlt := j.isLt
    by_contra hc
    apply h
    apply Fin.ext
    simp only [Fin.val_last]
    omega
  have hcast : j.castPred h = ⟨j.val, hval⟩ := by
    apply Fin.ext
    rw [Fin.coe_castPred]
  simp [nextBadCandidates, edgeFromVertexDir, GridEdge.dir, GridDir.left, GridDir.right,
    hval, hcast]

lemma west_exists_candidate {n : ℕ} {B : Finset (GridCell n)}
    {i : Fin (n + 1)} {j : Fin (n + 2)}
    (h : GridEdge.west i j ∈ badBoundaryEdges n B) :
    ∃ x ∈ nextBadCandidates n (GridEdge.west i j), x ∈ badBoundaryEdges n B := by
  simp only [badBoundaryEdges, Finset.mem_filter, GridEdge.reverse,
    west_mem_badEdges_iff, east_mem_badEdges_iff] at h
  rcases h with ⟨⟨hj0, hleft⟩, hright⟩
  let jd : Fin (n + 1) := j.pred hj0
  have hjpred_eq : ∀ (hk : j ≠ 0), j.pred hk = jd := by
    intro hk
    apply Fin.ext
    dsimp [jd]
  have hleft' : (i, jd) ∈ B := hleft
  have hright' : ∀ (hk : j ≠ Fin.last (n + 1)), (i, j.castPred hk) ∉ B := by
    intro hk hmem
    exact hright ⟨hk, hmem⟩
  have hcastpred_succ_cast : ∀ (hk : i.castSucc ≠ Fin.last (n + 1)),
      i.castSucc.castPred hk = i := by
    intro hk
    apply Fin.ext
    rw [Fin.coe_castPred, Fin.val_castSucc]
  by_cases hi : i ≠ 0
  · let i' : Fin (n + 1) := (i.pred hi).castSucc
    have hpred_eq : ∀ (hk : i.castSucc ≠ 0), i.castSucc.pred hk = i' := by
      intro hk
      apply Fin.ext
      rw [Fin.val_pred, Fin.val_castSucc]
      dsimp [i']
    by_cases hSW : (i', jd) ∈ B
    · by_cases hlast : j ≠ Fin.last (n + 1)
      · let jup : Fin (n + 1) := j.castPred hlast
        have hjup_eq : ∀ (hk : j ≠ Fin.last (n + 1)), j.castPred hk = jup := by
          intro hk
          apply Fin.ext
          dsimp [jup]
        by_cases hNW : (i', jup) ∈ B
        · refine ⟨GridEdge.north i.castSucc jup, ?_, ?_⟩
          · have hcand := west_cand_north i j hlast
            simpa [jup] using hcand
          · have hipos : i.castSucc ≠ 0 := by
              intro hh
              apply hi
              apply Fin.ext
              have hv := congrArg Fin.val hh
              simp only [Fin.val_castSucc, Fin.val_zero] at hv
              exact hv
            apply north_boundary_of_cell (cL := (i', jup))
              (i := i.castSucc) (j := jup) hipos
            · intro hk
              apply Prod.ext
              · exact hpred_eq hk
              · rfl
            · exact hNW
            · intro hk
              have hcell : (i.castSucc.castPred hk, jup) = (i, jup) := by
                apply Prod.ext
                · exact hcastpred_succ_cast hk
                · rfl
              rw [hcell]
              exact hright' hlast
        · refine ⟨GridEdge.west i' j, ?_, ?_⟩
          · have hcand := west_cand_straight i j hi
            simpa [i'] using hcand
          · apply west_boundary_of_cell (cL := (i', jd)) hj0
            · intro hk
              apply Prod.ext
              · rfl
              · exact hjpred_eq hk
            · exact hSW
            · intro hk
              have hcell : (i', j.castPred hk) = (i', jup) := by
                apply Prod.ext
                · rfl
                · exact hjup_eq hk
              rw [hcell]
              exact hNW
      · refine ⟨GridEdge.west i' j, ?_, ?_⟩
        · have hcand := west_cand_straight i j hi
          simpa [i'] using hcand
        · apply west_boundary_of_cell (cL := (i', jd)) hj0
          · intro hk
            apply Prod.ext
            · rfl
            · exact hjpred_eq hk
          · exact hSW
          · intro hk
            exact absurd hk hlast
    · refine ⟨GridEdge.south i.castSucc jd, ?_, ?_⟩
      · have hcand := west_cand_south i j hj0
        simpa [jd] using hcand
      · apply south_boundary_of_cell (cL := (i, jd))
          (i := i.castSucc) (j := jd) (Fin.castSucc_ne_last i)
        · intro hk
          apply Prod.ext
          · exact hcastpred_succ_cast hk
          · rfl
        · exact hleft'
        · intro hk
          have hcell : (i.castSucc.pred hk, jd) = (i', jd) := by
            apply Prod.ext
            · exact hpred_eq hk
            · rfl
          rw [hcell]
          exact hSW
  · have hi_eq : i = 0 := not_not.mp hi
    have hicast_zero : i.castSucc = 0 := by rw [hi_eq]; rfl
    refine ⟨GridEdge.south i.castSucc jd, ?_, ?_⟩
    · have hcand := west_cand_south i j hj0
      simpa [jd] using hcand
    · apply south_boundary_of_cell (cL := (i, jd))
        (i := i.castSucc) (j := jd) (Fin.castSucc_ne_last i)
      · intro hk
        apply Prod.ext
        · exact hcastpred_succ_cast hk
        · rfl
      · exact hleft'
      · intro hk
        exact absurd hicast_zero hk

lemma south_cand_east {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (h : i ≠ Fin.last (n + 1)) :
    GridEdge.east (i.castPred h) j.castSucc ∈ nextBadCandidates n (GridEdge.south i j) := by
  have hval : i.val < n + 1 := by
    have hi := i.isLt
    by_contra hc
    apply h
    apply Fin.ext
    simp only [Fin.val_last]
    omega
  have hcast : i.castPred h = ⟨i.val, hval⟩ := by
    apply Fin.ext
    rw [Fin.coe_castPred]
  simp [nextBadCandidates, edgeFromVertexDir, GridEdge.dir, GridDir.left, GridDir.right,
    hval, hcast]

lemma south_cand_straight {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (h : j ≠ 0) :
    GridEdge.south i (j.pred h).castSucc ∈ nextBadCandidates n (GridEdge.south i j) := by
  have hval : 0 < j.val := by
    have hj := j.isLt
    by_contra hc
    apply h
    apply Fin.ext
    simp only [Fin.val_zero]
    omega
  have hpred : (j.pred h).castSucc = ⟨j.val - 1, by omega⟩ := by
    apply Fin.ext
    rw [Fin.val_castSucc, Fin.val_pred]
  simp [nextBadCandidates, edgeFromVertexDir, GridEdge.dir, GridDir.left, GridDir.right,
    hval, hpred]

lemma south_cand_west {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (h : i ≠ 0) :
    GridEdge.west (i.pred h) j.castSucc ∈ nextBadCandidates n (GridEdge.south i j) := by
  have hval : 0 < i.val := by
    have hi := i.isLt
    by_contra hc
    apply h
    apply Fin.ext
    simp only [Fin.val_zero]
    omega
  have hpred : i.pred h = ⟨i.val - 1, by omega⟩ := by
    apply Fin.ext
    rw [Fin.val_pred]
  simp [nextBadCandidates, edgeFromVertexDir, GridEdge.dir, GridDir.left, GridDir.right,
    hval, hpred]

lemma south_exists_candidate {n : ℕ} {B : Finset (GridCell n)}
    {i : Fin (n + 2)} {j : Fin (n + 1)}
    (h : GridEdge.south i j ∈ badBoundaryEdges n B) :
    ∃ x ∈ nextBadCandidates n (GridEdge.south i j), x ∈ badBoundaryEdges n B := by
  simp only [badBoundaryEdges, Finset.mem_filter, GridEdge.reverse,
    south_mem_badEdges_iff, north_mem_badEdges_iff] at h
  rcases h with ⟨⟨hlast, hleft⟩, hright⟩
  let ic : Fin (n + 1) := i.castPred hlast
  have hic_eq : ∀ (hk : i ≠ Fin.last (n + 1)), i.castPred hk = ic := by
    intro hk
    apply Fin.ext
    dsimp [ic]
  have hleft' : (ic, j) ∈ B := hleft
  have hright' : ∀ (hk : i ≠ 0), (i.pred hk, j) ∉ B := by
    intro hk hmem
    exact hright ⟨hk, hmem⟩
  have hcastpred_succ : ∀ (hk : j.castSucc ≠ Fin.last (n + 1)),
      j.castSucc.castPred hk = j := by
    intro hk
    apply Fin.ext
    rw [Fin.coe_castPred, Fin.val_castSucc]
  by_cases hj0 : j ≠ 0
  · let jdown : Fin (n + 1) := (j.pred hj0).castSucc
    have hjdown_eq : ∀ (hk : j.castSucc ≠ 0), j.castSucc.pred hk = jdown := by
      intro hk
      apply Fin.ext
      rw [Fin.val_pred, Fin.val_castSucc]
      dsimp [jdown]
    by_cases hSE : (ic, jdown) ∈ B
    · by_cases hi0 : i ≠ 0
      · let iup : Fin (n + 1) := i.pred hi0
        have hiup_eq : ∀ (hk : i ≠ 0), i.pred hk = iup := by
          intro hk
          apply Fin.ext
          dsimp [iup]
        by_cases hSW : (iup, jdown) ∈ B
        · refine ⟨GridEdge.west iup j.castSucc, ?_, ?_⟩
          · have hcand := south_cand_west i j hi0
            simpa [iup] using hcand
          · have h0cast : j.castSucc ≠ 0 := by
              intro hh
              apply hj0
              apply Fin.ext
              have hv := congrArg Fin.val hh
              simp only [Fin.val_castSucc, Fin.val_zero] at hv
              exact hv
            apply west_boundary_of_cell (cL := (iup, jdown)) h0cast
            · intro hk
              apply Prod.ext
              · rfl
              · exact hjdown_eq hk
            · exact hSW
            · intro hk
              have hcell : (iup, j.castSucc.castPred hk) = (iup, j) := by
                apply Prod.ext
                · rfl
                · exact hcastpred_succ hk
              rw [hcell]
              exact hright' hi0
        · refine ⟨GridEdge.south i jdown, ?_, ?_⟩
          · have hcand := south_cand_straight i j hj0
            simpa [jdown] using hcand
          · apply south_boundary_of_cell (cL := (ic, jdown))
              (i := i) (j := jdown) hlast
            · intro hk
              apply Prod.ext
              · exact hic_eq hk
              · rfl
            · exact hSE
            · intro hk
              have hcell : (i.pred hk, jdown) = (iup, jdown) := by
                apply Prod.ext
                · exact hiup_eq hk
                · rfl
              rw [hcell]
              exact hSW
      · refine ⟨GridEdge.south i jdown, ?_, ?_⟩
        · have hcand := south_cand_straight i j hj0
          simpa [jdown] using hcand
        · apply south_boundary_of_cell (cL := (ic, jdown))
            (i := i) (j := jdown) hlast
          · intro hk
            apply Prod.ext
            · exact hic_eq hk
            · rfl
          · exact hSE
          · intro hk
            exact absurd hk hi0
    · refine ⟨GridEdge.east ic j.castSucc, ?_, ?_⟩
      · have hcand := south_cand_east i j hlast
        simpa [ic] using hcand
      · apply east_boundary_of_cell (cL := (ic, j))
          (i := ic) (j := j.castSucc) (Fin.castSucc_ne_last j)
        · intro hk
          apply Prod.ext
          · rfl
          · exact hcastpred_succ hk
        · exact hleft'
        · intro hk
          have hcell : (ic, j.castSucc.pred hk) = (ic, jdown) := by
            apply Prod.ext
            · rfl
            · exact hjdown_eq hk
          rw [hcell]
          exact hSE
  · have hjzero : j = 0 := not_not.mp hj0
    have hjcast_zero : j.castSucc = 0 := by rw [hjzero]; rfl
    refine ⟨GridEdge.east ic j.castSucc, ?_, ?_⟩
    · have hcand := south_cand_east i j hlast
      simpa [ic] using hcand
    · apply east_boundary_of_cell (cL := (ic, j))
        (i := ic) (j := j.castSucc) (Fin.castSucc_ne_last j)
      · intro hk
        apply Prod.ext
        · rfl
        · exact hcastpred_succ hk
      · exact hleft'
      · intro hk
        exact absurd hjcast_zero hk

lemma GridEdge.start_ne_end {n : ℕ} (e : GridEdge n) : e.start ≠ e.end := by
  cases e with
  | east i j =>
      intro h
      have hv := congrArg (fun v : GridVertex n => v.1.val) h
      simp only [Fin.val_castSucc, Fin.val_succ] at hv
      omega
  | north i j =>
      intro h
      have hv := congrArg (fun v : GridVertex n => v.2.val) h
      simp only [Fin.val_castSucc, Fin.val_succ] at hv
      omega
  | west i j =>
      intro h
      have hv := congrArg (fun v : GridVertex n => v.1.val) h
      simp only [Fin.val_castSucc, Fin.val_succ] at hv
      omega
  | south i j =>
      intro h
      have hv := congrArg (fun v : GridVertex n => v.2.val) h
      simp only [Fin.val_castSucc, Fin.val_succ] at hv
      omega

lemma edgeFromVertexDir_start {n : ℕ} {v : GridVertex n} {d : GridDir} {e : GridEdge n}
    (h : edgeFromVertexDir n v d = some e) : e.start = v := by
  cases d <;> simp only [edgeFromVertexDir] at h
  all_goals split at h
  all_goals try simp at h
  all_goals subst e
  all_goals simp only [GridEdge.start]
  all_goals
    apply Prod.ext
    all_goals
      apply Fin.ext
      simp
      try omega

lemma mem_nextBadCandidates_start {n : ℕ} {e x : GridEdge n}
    (hx : x ∈ nextBadCandidates n e) : x.start = e.end := by
  simp only [nextBadCandidates, List.mem_append, Option.mem_toList] at hx
  rcases hx with (h | h) | h
  · exact edgeFromVertexDir_start h
  · exact edgeFromVertexDir_start h
  · exact edgeFromVertexDir_start h

lemma exists_candidate_of_mem_badBoundary {n : ℕ} {B : Finset (GridCell n)}
    {e : GridEdge n} (he : e ∈ badBoundaryEdges n B) :
    ∃ x ∈ nextBadCandidates n e, x ∈ badBoundaryEdges n B := by
  cases e with
  | east i j => exact east_exists_candidate he
  | north i j => exact north_exists_candidate he
  | west i j => exact west_exists_candidate he
  | south i j => exact south_exists_candidate he

lemma nextBadArrow_mem_badBoundary {n : ℕ} {B : Finset (GridCell n)}
    {e : GridEdge n} (he : e ∈ badBoundaryEdges n B) :
    nextBadArrow n B e ∈ badBoundaryEdges n B := by
  exact nextBadArrow_mem_of_exists_candidate (exists_candidate_of_mem_badBoundary he)

lemma nextBadArrow_mem_candidates {n : ℕ} {B : Finset (GridCell n)}
    {e : GridEdge n} (he : e ∈ badBoundaryEdges n B) :
    nextBadArrow n B e ∈ nextBadCandidates n e := by
  obtain ⟨x, hxmem, hxS⟩ := exists_candidate_of_mem_badBoundary he
  obtain ⟨y, hy⟩ := firstInSet_eq_some_of_exists ⟨x, hxmem, hxS⟩
  unfold nextBadArrow
  rw [hy]
  exact firstInSet_eq_some_mem_list hy

lemma nextBadArrow_ne_self {n : ℕ} {B : Finset (GridCell n)}
    {e : GridEdge n} (he : e ∈ badBoundaryEdges n B) :
    nextBadArrow n B e ≠ e := by
  intro hfix
  have hcand := nextBadArrow_mem_candidates he
  rw [hfix] at hcand
  exact GridEdge.start_ne_end e (mem_nextBadCandidates_start hcand)

def neCell (v : GridVertex n) : Option (GridCell n) :=
  if h : v.1.val < n + 1 ∧ v.2.val < n + 1 then
    some (⟨v.1.val, h.1⟩, ⟨v.2.val, h.2⟩)
  else none

def nwCell (v : GridVertex n) : Option (GridCell n) :=
  if h : 0 < v.1.val ∧ v.2.val < n + 1 then
    some (⟨v.1.val - 1, by omega⟩, ⟨v.2.val, h.2⟩)
  else none

def swCell (v : GridVertex n) : Option (GridCell n) :=
  if h : 0 < v.1.val ∧ 0 < v.2.val then
    some (⟨v.1.val - 1, by omega⟩, ⟨v.2.val - 1, by omega⟩)
  else none

def seCell (v : GridVertex n) : Option (GridCell n) :=
  if h : v.1.val < n + 1 ∧ 0 < v.2.val then
    some (⟨v.1.val, h.1⟩, ⟨v.2.val - 1, by omega⟩)
  else none

def badOpt (B : Finset (GridCell n)) : Option (GridCell n) → Bool
  | none => false
  | some c => decide (c ∈ B)

def outDirB (B : Finset (GridCell n)) (v : GridVertex n) : GridDir → Bool
  | .east => badOpt B (neCell v) && !badOpt B (seCell v)
  | .north => badOpt B (nwCell v) && !badOpt B (neCell v)
  | .west => badOpt B (swCell v) && !badOpt B (nwCell v)
  | .south => badOpt B (seCell v) && !badOpt B (swCell v)

def inDirB (B : Finset (GridCell n)) (v : GridVertex n) : GridDir → Bool
  | .east => badOpt B (nwCell v) && !badOpt B (swCell v)
  | .north => badOpt B (swCell v) && !badOpt B (seCell v)
  | .west => badOpt B (seCell v) && !badOpt B (neCell v)
  | .south => badOpt B (neCell v) && !badOpt B (nwCell v)

def succDir (B : Finset (GridCell n)) (v : GridVertex n) (d : GridDir) :
    Option GridDir :=
  if outDirB B v d.left then some d.left
  else if outDirB B v d then some d
  else if outDirB B v d.right then some d.right
  else none

def outPure (ne nw sw se : Bool) : GridDir → Bool
  | .east => ne && !se
  | .north => nw && !ne
  | .west => sw && !nw
  | .south => se && !sw

def inPure (ne nw sw se : Bool) : GridDir → Bool
  | .east => nw && !sw
  | .north => sw && !se
  | .west => se && !ne
  | .south => ne && !nw

def succPure (ne nw sw se : Bool) (d : GridDir) : Option GridDir :=
  if outPure ne nw sw se d.left then some d.left
  else if outPure ne nw sw se d then some d
  else if outPure ne nw sw se d.right then some d.right
  else none

lemma outDirB_eq (B : Finset (GridCell n)) (v : GridVertex n) (d : GridDir) :
    outDirB B v d = outPure (badOpt B (neCell v)) (badOpt B (nwCell v))
      (badOpt B (swCell v)) (badOpt B (seCell v)) d := by
  cases d <;> rfl

lemma inDirB_eq (B : Finset (GridCell n)) (v : GridVertex n) (d : GridDir) :
    inDirB B v d = inPure (badOpt B (neCell v)) (badOpt B (nwCell v))
      (badOpt B (swCell v)) (badOpt B (seCell v)) d := by
  cases d <;> rfl

lemma succDir_eq (B : Finset (GridCell n)) (v : GridVertex n) (d : GridDir) :
    succDir B v d = succPure (badOpt B (neCell v)) (badOpt B (nwCell v))
      (badOpt B (swCell v)) (badOpt B (seCell v)) d := by
  simp only [succDir, succPure, outDirB_eq]

lemma succPure_inj (ne nw sw se : Bool) {d1 d2 : GridDir}
    (h1 : inPure ne nw sw se d1 = true)
    (h2 : inPure ne nw sw se d2 = true)
    (heq : succPure ne nw sw se d1 = succPure ne nw sw se d2) : d1 = d2 := by
  cases ne <;> cases nw <;> cases sw <;> cases se <;>
    cases d1 <;> cases d2 <;>
    simp_all [inPure, outPure, succPure, GridDir.left, GridDir.right]

lemma succPure_exists (ne nw sw se : Bool) {d : GridDir}
    (h : inPure ne nw sw se d = true) :
    ∃ d', succPure ne nw sw se d = some d' := by
  cases ne <;> cases nw <;> cases sw <;> cases se <;> cases d <;>
    simp_all [inPure, outPure, succPure, GridDir.left, GridDir.right]

lemma badOpt_eq_true_iff {n : ℕ} (B : Finset (GridCell n))
    (o : Option (GridCell n)) :
    badOpt B o = true ↔ ∃ c, o = some c ∧ c ∈ B := by
  cases o <;> simp [badOpt]

lemma exists_castPred_iff {n : ℕ} {j : Fin (n + 2)}
    {P : Fin (n + 1) → Prop} [DecidablePred P] :
    (∃ hj : j ≠ Fin.last (n + 1), P (j.castPred hj)) ↔
      (if h : j.val < n + 1 then P ⟨j.val, h⟩ else False) := by
  by_cases h : j.val < n + 1
  · rw [dite_eq_left h]
    constructor
    · rintro ⟨hj, hP⟩
      have heq : j.castPred hj = ⟨j.val, h⟩ := by
        apply Fin.ext
        rw [Fin.coe_castPred]
      rwa [heq] at hP
    · intro hP
      have hj : j ≠ Fin.last (n + 1) := by
        intro hh
        have hv := congrArg Fin.val hh
        simp only [Fin.val_last] at hv
        omega
      refine ⟨hj, ?_⟩
      have heq : j.castPred hj = ⟨j.val, h⟩ := by
        apply Fin.ext
        rw [Fin.coe_castPred]
      rwa [heq]
  · rw [dite_eq_right h]
    constructor
    · rintro ⟨hj, hP⟩
      apply h
      have hv := Fin.coe_castPred j hj
      have hlt := (j.castPred hj).isLt
      omega
    · intro hP
      exact absurd hP id

lemma exists_pred_iff {n : ℕ} {j : Fin (n + 2)}
    {P : Fin (n + 1) → Prop} [DecidablePred P] :
    (∃ h0 : j ≠ 0, P (j.pred h0)) ↔
      (if h : 0 < j.val then P ⟨j.val - 1, by omega⟩ else False) := by
  by_cases h : 0 < j.val
  · rw [dite_eq_left h]
    constructor
    · rintro ⟨hj, hP⟩
      have heq : j.pred hj = ⟨j.val - 1, by omega⟩ := by
        apply Fin.ext
        rw [Fin.val_pred]
      rwa [heq] at hP
    · intro hP
      have hj : j ≠ 0 := by
        intro hh
        have hv := congrArg Fin.val hh
        simp only [Fin.val_zero] at hv
        omega
      refine ⟨hj, ?_⟩
      have heq : j.pred hj = ⟨j.val - 1, by omega⟩ := by
        apply Fin.ext
        rw [Fin.val_pred]
      rwa [heq]
  · rw [dite_eq_right h]
    constructor
    · rintro ⟨hj, hP⟩
      have hv0 : j.val = 0 := by omega
      exact hj (by apply Fin.ext; simpa using hv0)
    · intro hP
      exact absurd hP id

lemma east_boundary_iff_outDirB {n : ℕ} {B : Finset (GridCell n)}
    {v : GridVertex n} (hx : v.1.val < n + 1) :
    GridEdge.east ⟨v.1.val, hx⟩ v.2 ∈ badBoundaryEdges n B ↔
      outDirB B v .east = true := by
  have hcol : ∀ h : v.1.val < n + 1, (⟨v.1.val, hx⟩ : Fin (n + 1)) = ⟨v.1.val, h⟩ := by
    intro h; rfl
  have hNE : badOpt B (neCell v) = true ↔
      ∃ hj : v.2 ≠ Fin.last (n + 1),
        (⟨v.1.val, hx⟩, v.2.castPred hj) ∈ B := by
    rw [badOpt_eq_true_iff,
      exists_castPred_iff (P := fun r => (⟨v.1.val, hx⟩, r) ∈ B)]
    by_cases hv : v.2.val < n + 1
    · have hcell : neCell v = some (⟨v.1.val, hx⟩, ⟨v.2.val, hv⟩) := by
        simp [neCell, hx, hv]
      rw [dite_eq_left hv]
      constructor
      · rintro ⟨c, hc, hmem⟩
        rw [hcell] at hc
        cases hc
        exact hmem
      · intro hmem
        exact ⟨_, hcell, hmem⟩
    · have hcell : neCell v = none := by simp [neCell, hx, hv]
      rw [dite_eq_right hv]
      constructor
      · rintro ⟨c, hc, _⟩
        rw [hcell] at hc
        cases hc
      · intro hf
        cases hf
  have hSE : badOpt B (seCell v) = true ↔
      ∃ h0 : v.2 ≠ 0,
        (⟨v.1.val, hx⟩, v.2.pred h0) ∈ B := by
    rw [badOpt_eq_true_iff,
      exists_pred_iff (P := fun r => (⟨v.1.val, hx⟩, r) ∈ B)]
    by_cases hv : 0 < v.2.val
    · have hcell : seCell v = some (⟨v.1.val, hx⟩, ⟨v.2.val - 1, by omega⟩) := by
        simp [seCell, hx, hv]
      rw [dite_eq_left hv]
      constructor
      · rintro ⟨c, hc, hmem⟩
        rw [hcell] at hc
        cases hc
        exact hmem
      · intro hmem
        exact ⟨_, hcell, hmem⟩
    · have hcell : seCell v = none := by simp [seCell, hx, hv]
      rw [dite_eq_right hv]
      constructor
      · rintro ⟨c, hc, _⟩
        rw [hcell] at hc
        cases hc
      · intro hf
        cases hf
  rw [badBoundaryEdges, Finset.mem_filter, GridEdge.reverse,
    east_mem_badEdges_iff, west_mem_badEdges_iff]
  rw [outDirB, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hj, hmem⟩, hright⟩
    constructor
    · exact hNE.mpr ⟨hj, hmem⟩
    · cases hb : badOpt B (seCell v)
      · rfl
      · exfalso
        obtain ⟨h0, hmem0⟩ := hSE.mp hb
        exact hright ⟨h0, hmem0⟩
  · rintro ⟨hNEbad, hSEnot⟩
    obtain ⟨hj, hmem⟩ := hNE.mp hNEbad
    constructor
    · exact ⟨hj, hmem⟩
    · intro hbad
      obtain ⟨h0, hmem0⟩ := hbad
      have htrue : badOpt B (seCell v) = true := hSE.mpr ⟨h0, hmem0⟩
      rw [hSEnot] at htrue
      cases htrue

lemma north_boundary_iff_outDirB {n : ℕ} {B : Finset (GridCell n)}
    {v : GridVertex n} (hy : v.2.val < n + 1) :
    GridEdge.north v.1 ⟨v.2.val, hy⟩ ∈ badBoundaryEdges n B ↔
      outDirB B v .north = true := by
  have hNW : badOpt B (nwCell v) = true ↔
      ∃ h0 : v.1 ≠ 0,
        (v.1.pred h0, ⟨v.2.val, hy⟩) ∈ B := by
    rw [badOpt_eq_true_iff,
      exists_pred_iff (P := fun r => (r, ⟨v.2.val, hy⟩) ∈ B)]
    by_cases hv : 0 < v.1.val
    · have hcell : nwCell v =
          some (⟨v.1.val - 1, by omega⟩, ⟨v.2.val, hy⟩) := by
        simp [nwCell, hv, hy]
      rw [dite_eq_left hv]
      constructor
      · rintro ⟨c, hc, hmem⟩
        rw [hcell] at hc
        cases hc
        exact hmem
      · intro hmem
        exact ⟨_, hcell, hmem⟩
    · have hcell : nwCell v = none := by simp [nwCell, hv, hy]
      rw [dite_eq_right hv]
      constructor
      · rintro ⟨c, hc, _⟩
        rw [hcell] at hc
        cases hc
      · intro hf
        cases hf
  have hNE : badOpt B (neCell v) = true ↔
      ∃ hlast : v.1 ≠ Fin.last (n + 1),
        (v.1.castPred hlast, ⟨v.2.val, hy⟩) ∈ B := by
    rw [badOpt_eq_true_iff,
      exists_castPred_iff (P := fun r => (r, ⟨v.2.val, hy⟩) ∈ B)]
    by_cases hv : v.1.val < n + 1
    · have hcell : neCell v =
          some (⟨v.1.val, hv⟩, ⟨v.2.val, hy⟩) := by
        simp [neCell, hv, hy]
      rw [dite_eq_left hv]
      constructor
      · rintro ⟨c, hc, hmem⟩
        rw [hcell] at hc
        cases hc
        exact hmem
      · intro hmem
        exact ⟨_, hcell, hmem⟩
    · have hcell : neCell v = none := by simp [neCell, hv, hy]
      rw [dite_eq_right hv]
      constructor
      · rintro ⟨c, hc, _⟩
        rw [hcell] at hc
        cases hc
      · intro hf
        cases hf
  rw [badBoundaryEdges, Finset.mem_filter, GridEdge.reverse,
    north_mem_badEdges_iff, south_mem_badEdges_iff]
  rw [outDirB, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨h0, hmem⟩, hright⟩
    constructor
    · exact hNW.mpr ⟨h0, hmem⟩
    · cases hb : badOpt B (neCell v)
      · rfl
      · exfalso
        obtain ⟨hlast, hmem0⟩ := hNE.mp hb
        exact hright ⟨hlast, hmem0⟩
  · rintro ⟨hNWbad, hNEnot⟩
    obtain ⟨h0, hmem⟩ := hNW.mp hNWbad
    constructor
    · exact ⟨h0, hmem⟩
    · intro hbad
      obtain ⟨hlast, hmem0⟩ := hbad
      have htrue : badOpt B (neCell v) = true := hNE.mpr ⟨hlast, hmem0⟩
      rw [hNEnot] at htrue
      cases htrue

lemma west_boundary_iff_outDirB {n : ℕ} {B : Finset (GridCell n)}
    {v : GridVertex n} (hx : 0 < v.1.val) :
    GridEdge.west ⟨v.1.val - 1, by omega⟩ v.2 ∈ badBoundaryEdges n B ↔
      outDirB B v .west = true := by
  let i : Fin (n + 1) := ⟨v.1.val - 1, by omega⟩
  have hSW : badOpt B (swCell v) = true ↔
      ∃ h0 : v.2 ≠ 0, (i, v.2.pred h0) ∈ B := by
    rw [badOpt_eq_true_iff,
      exists_pred_iff (P := fun r => (i, r) ∈ B)]
    by_cases hv : 0 < v.2.val
    · have hcell : swCell v = some (i, ⟨v.2.val - 1, by omega⟩) := by
        simp [swCell, hx, hv, i]
      rw [dite_eq_left hv]
      constructor
      · rintro ⟨c, hc, hmem⟩
        rw [hcell] at hc
        cases hc
        exact hmem
      · intro hmem
        exact ⟨_, hcell, hmem⟩
    · have hcell : swCell v = none := by simp [swCell, hx, hv]
      rw [dite_eq_right hv]
      constructor
      · rintro ⟨c, hc, _⟩
        rw [hcell] at hc
        cases hc
      · intro hf
        cases hf
  have hNW : badOpt B (nwCell v) = true ↔
      ∃ hlast : v.2 ≠ Fin.last (n + 1), (i, v.2.castPred hlast) ∈ B := by
    rw [badOpt_eq_true_iff,
      exists_castPred_iff (P := fun r => (i, r) ∈ B)]
    by_cases hv : v.2.val < n + 1
    · have hcell : nwCell v = some (i, ⟨v.2.val, hv⟩) := by
        simp [nwCell, hx, hv, i]
      rw [dite_eq_left hv]
      constructor
      · rintro ⟨c, hc, hmem⟩
        rw [hcell] at hc
        cases hc
        exact hmem
      · intro hmem
        exact ⟨_, hcell, hmem⟩
    · have hcell : nwCell v = none := by simp [nwCell, hx, hv]
      rw [dite_eq_right hv]
      constructor
      · rintro ⟨c, hc, _⟩
        rw [hcell] at hc
        cases hc
      · intro hf
        cases hf
  rw [badBoundaryEdges, Finset.mem_filter, GridEdge.reverse,
    west_mem_badEdges_iff, east_mem_badEdges_iff]
  rw [outDirB, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨h0, hmem⟩, hright⟩
    constructor
    · exact hSW.mpr ⟨h0, hmem⟩
    · cases hb : badOpt B (nwCell v)
      · rfl
      · exfalso
        obtain ⟨hlast, hmem0⟩ := hNW.mp hb
        exact hright ⟨hlast, hmem0⟩
  · rintro ⟨hSWbad, hNWnot⟩
    obtain ⟨h0, hmem⟩ := hSW.mp hSWbad
    constructor
    · exact ⟨h0, hmem⟩
    · intro hbad
      obtain ⟨hlast, hmem0⟩ := hbad
      have htrue : badOpt B (nwCell v) = true := hNW.mpr ⟨hlast, hmem0⟩
      rw [hNWnot] at htrue
      cases htrue

lemma south_boundary_iff_outDirB {n : ℕ} {B : Finset (GridCell n)}
    {v : GridVertex n} (hy : 0 < v.2.val) :
    GridEdge.south v.1 ⟨v.2.val - 1, by omega⟩ ∈ badBoundaryEdges n B ↔
      outDirB B v .south = true := by
  let j : Fin (n + 1) := ⟨v.2.val - 1, by omega⟩
  have hSE : badOpt B (seCell v) = true ↔
      ∃ hlast : v.1 ≠ Fin.last (n + 1), (v.1.castPred hlast, j) ∈ B := by
    rw [badOpt_eq_true_iff,
      exists_castPred_iff (P := fun r => (r, j) ∈ B)]
    by_cases hv : v.1.val < n + 1
    · have hcell : seCell v = some (⟨v.1.val, hv⟩, j) := by
        simp [seCell, hv, hy, j]
      rw [dite_eq_left hv]
      constructor
      · rintro ⟨c, hc, hmem⟩
        rw [hcell] at hc
        cases hc
        exact hmem
      · intro hmem
        exact ⟨_, hcell, hmem⟩
    · have hcell : seCell v = none := by simp [seCell, hv, hy]
      rw [dite_eq_right hv]
      constructor
      · rintro ⟨c, hc, _⟩
        rw [hcell] at hc
        cases hc
      · intro hf
        cases hf
  have hSW : badOpt B (swCell v) = true ↔
      ∃ h0 : v.1 ≠ 0, (v.1.pred h0, j) ∈ B := by
    rw [badOpt_eq_true_iff,
      exists_pred_iff (P := fun r => (r, j) ∈ B)]
    by_cases hv : 0 < v.1.val
    · have hcell : swCell v = some (⟨v.1.val - 1, by omega⟩, j) := by
        simp [swCell, hv, hy, j]
      rw [dite_eq_left hv]
      constructor
      · rintro ⟨c, hc, hmem⟩
        rw [hcell] at hc
        cases hc
        exact hmem
      · intro hmem
        exact ⟨_, hcell, hmem⟩
    · have hcell : swCell v = none := by simp [swCell, hv, hy]
      rw [dite_eq_right hv]
      constructor
      · rintro ⟨c, hc, _⟩
        rw [hcell] at hc
        cases hc
      · intro hf
        cases hf
  rw [badBoundaryEdges, Finset.mem_filter, GridEdge.reverse,
    south_mem_badEdges_iff, north_mem_badEdges_iff]
  rw [outDirB, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hlast, hmem⟩, hright⟩
    constructor
    · exact hSE.mpr ⟨hlast, hmem⟩
    · cases hb : badOpt B (swCell v)
      · rfl
      · exfalso
        obtain ⟨h0, hmem0⟩ := hSW.mp hb
        exact hright ⟨h0, hmem0⟩
  · rintro ⟨hSEbad, hSWnot⟩
    obtain ⟨hlast, hmem⟩ := hSE.mp hSEbad
    constructor
    · exact ⟨hlast, hmem⟩
    · intro hbad
      obtain ⟨h0, hmem0⟩ := hbad
      have htrue : badOpt B (swCell v) = true := hSW.mpr ⟨h0, hmem0⟩
      rw [hSWnot] at htrue
      cases htrue

lemma east_boundary_iff_inDirB {n : ℕ} {B : Finset (GridCell n)}
    {i : Fin (n + 1)} {j : Fin (n + 2)} :
    GridEdge.east i j ∈ badBoundaryEdges n B ↔
      inDirB B (GridEdge.east i j).end .east = true := by
  have hNW : badOpt B (nwCell (i.succ, j)) = true ↔
      ∃ hj : j ≠ Fin.last (n + 1), (i, j.castPred hj) ∈ B := by
    rw [badOpt_eq_true_iff,
      exists_castPred_iff (P := fun r => (i, r) ∈ B)]
    by_cases hv : j.val < n + 1
    · have hcell : nwCell (i.succ, j) = some (i, ⟨j.val, hv⟩) := by
        simp [nwCell, hv, Fin.val_succ]
      rw [dite_eq_left hv]
      constructor
      · rintro ⟨c, hc, hmem⟩
        rw [hcell] at hc
        cases hc
        exact hmem
      · intro hmem
        exact ⟨_, hcell, hmem⟩
    · have hcell : nwCell (i.succ, j) = none := by
        simp [nwCell, hv, Fin.val_succ]
      rw [dite_eq_right hv]
      constructor
      · rintro ⟨c, hc, _⟩
        rw [hcell] at hc
        cases hc
      · intro hf
        cases hf
  have hSW : badOpt B (swCell (i.succ, j)) = true ↔
      ∃ h0 : j ≠ 0, (i, j.pred h0) ∈ B := by
    rw [badOpt_eq_true_iff,
      exists_pred_iff (P := fun r => (i, r) ∈ B)]
    by_cases hv : 0 < j.val
    · have hcell : swCell (i.succ, j) = some (i, ⟨j.val - 1, by omega⟩) := by
        simp [swCell, hv, Fin.val_succ]
      rw [dite_eq_left hv]
      constructor
      · rintro ⟨c, hc, hmem⟩
        rw [hcell] at hc
        cases hc
        exact hmem
      · intro hmem
        exact ⟨_, hcell, hmem⟩
    · have hcell : swCell (i.succ, j) = none := by
        simp [swCell, hv, Fin.val_succ]
      rw [dite_eq_right hv]
      constructor
      · rintro ⟨c, hc, _⟩
        rw [hcell] at hc
        cases hc
      · intro hf
        cases hf
  rw [badBoundaryEdges, Finset.mem_filter, GridEdge.reverse,
    east_mem_badEdges_iff, west_mem_badEdges_iff]
  rw [GridEdge.end, inDirB, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hj, hmem⟩, hright⟩
    constructor
    · exact hNW.mpr ⟨hj, hmem⟩
    · cases hb : badOpt B (swCell (i.succ, j))
      · rfl
      · exfalso
        obtain ⟨h0, hmem0⟩ := hSW.mp hb
        exact hright ⟨h0, hmem0⟩
  · rintro ⟨hNWbad, hSWnot⟩
    obtain ⟨hj, hmem⟩ := hNW.mp hNWbad
    constructor
    · exact ⟨hj, hmem⟩
    · intro hbad
      obtain ⟨h0, hmem0⟩ := hbad
      have htrue : badOpt B (swCell (i.succ, j)) = true := hSW.mpr ⟨h0, hmem0⟩
      rw [hSWnot] at htrue
      cases htrue

lemma north_boundary_iff_inDirB {n : ℕ} {B : Finset (GridCell n)}
    {i : Fin (n + 2)} {j : Fin (n + 1)} :
    GridEdge.north i j ∈ badBoundaryEdges n B ↔
      inDirB B (GridEdge.north i j).end .north = true := by
  have hSW : badOpt B (swCell (i, j.succ)) = true ↔
      ∃ h0 : i ≠ 0, (i.pred h0, j) ∈ B := by
    rw [badOpt_eq_true_iff,
      exists_pred_iff (P := fun r => (r, j) ∈ B)]
    by_cases hv : 0 < i.val
    · have hcell : swCell (i, j.succ) = some (⟨i.val - 1, by omega⟩, j) := by
        simp [swCell, hv, Fin.val_succ]
      rw [dite_eq_left hv]
      constructor
      · rintro ⟨c, hc, hmem⟩
        rw [hcell] at hc
        cases hc
        exact hmem
      · intro hmem
        exact ⟨_, hcell, hmem⟩
    · have hcell : swCell (i, j.succ) = none := by
        simp [swCell, hv, Fin.val_succ]
      rw [dite_eq_right hv]
      constructor
      · rintro ⟨c, hc, _⟩
        rw [hcell] at hc
        cases hc
      · intro hf
        cases hf
  have hSE : badOpt B (seCell (i, j.succ)) = true ↔
      ∃ hlast : i ≠ Fin.last (n + 1), (i.castPred hlast, j) ∈ B := by
    rw [badOpt_eq_true_iff,
      exists_castPred_iff (P := fun r => (r, j) ∈ B)]
    by_cases hv : i.val < n + 1
    · have hcell : seCell (i, j.succ) = some (⟨i.val, hv⟩, j) := by
        simp [seCell, hv, Fin.val_succ]
      rw [dite_eq_left hv]
      constructor
      · rintro ⟨c, hc, hmem⟩
        rw [hcell] at hc
        cases hc
        exact hmem
      · intro hmem
        exact ⟨_, hcell, hmem⟩
    · have hcell : seCell (i, j.succ) = none := by
        simp [seCell, hv, Fin.val_succ]
      rw [dite_eq_right hv]
      constructor
      · rintro ⟨c, hc, _⟩
        rw [hcell] at hc
        cases hc
      · intro hf
        cases hf
  rw [badBoundaryEdges, Finset.mem_filter, GridEdge.reverse,
    north_mem_badEdges_iff, south_mem_badEdges_iff]
  rw [GridEdge.end, inDirB, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨h0, hmem⟩, hright⟩
    constructor
    · exact hSW.mpr ⟨h0, hmem⟩
    · cases hb : badOpt B (seCell (i, j.succ))
      · rfl
      · exfalso
        obtain ⟨hlast, hmem0⟩ := hSE.mp hb
        exact hright ⟨hlast, hmem0⟩
  · rintro ⟨hSWbad, hSEnot⟩
    obtain ⟨h0, hmem⟩ := hSW.mp hSWbad
    constructor
    · exact ⟨h0, hmem⟩
    · intro hbad
      obtain ⟨hlast, hmem0⟩ := hbad
      have htrue : badOpt B (seCell (i, j.succ)) = true := hSE.mpr ⟨hlast, hmem0⟩
      rw [hSEnot] at htrue
      cases htrue

lemma west_boundary_iff_inDirB {n : ℕ} {B : Finset (GridCell n)}
    {i : Fin (n + 1)} {j : Fin (n + 2)} :
    GridEdge.west i j ∈ badBoundaryEdges n B ↔
      inDirB B (GridEdge.west i j).end .west = true := by
  have hSE : badOpt B (seCell (i.castSucc, j)) = true ↔
      ∃ h0 : j ≠ 0, (i, j.pred h0) ∈ B := by
    rw [badOpt_eq_true_iff,
      exists_pred_iff (P := fun r => (i, r) ∈ B)]
    have hile : i.val ≤ n := by have := i.isLt; omega
    by_cases hv : 0 < j.val
    · have hcell : seCell (i.castSucc, j) = some (i, ⟨j.val - 1, by omega⟩) := by
        simp [seCell, hv, Fin.val_castSucc, hile]
      rw [dite_eq_left hv]
      constructor
      · rintro ⟨c, hc, hmem⟩
        rw [hcell] at hc
        cases hc
        exact hmem
      · intro hmem
        exact ⟨_, hcell, hmem⟩
    · have hcell : seCell (i.castSucc, j) = none := by
        simp [seCell, hv, Fin.val_castSucc]
      rw [dite_eq_right hv]
      constructor
      · rintro ⟨c, hc, _⟩
        rw [hcell] at hc
        cases hc
      · intro hf
        cases hf
  have hNE : badOpt B (neCell (i.castSucc, j)) = true ↔
      ∃ hlast : j ≠ Fin.last (n + 1), (i, j.castPred hlast) ∈ B := by
    rw [badOpt_eq_true_iff,
      exists_castPred_iff (P := fun r => (i, r) ∈ B)]
    have hile : i.val ≤ n := by have := i.isLt; omega
    by_cases hv : j.val < n + 1
    · have hcell : neCell (i.castSucc, j) = some (i, ⟨j.val, hv⟩) := by
        simp [neCell, hv, Fin.val_castSucc, hile]
      rw [dite_eq_left hv]
      constructor
      · rintro ⟨c, hc, hmem⟩
        rw [hcell] at hc
        cases hc
        exact hmem
      · intro hmem
        exact ⟨_, hcell, hmem⟩
    · have hcell : neCell (i.castSucc, j) = none := by
        simp [neCell, hv, Fin.val_castSucc]
      rw [dite_eq_right hv]
      constructor
      · rintro ⟨c, hc, _⟩
        rw [hcell] at hc
        cases hc
      · intro hf
        cases hf
  rw [badBoundaryEdges, Finset.mem_filter, GridEdge.reverse,
    west_mem_badEdges_iff, east_mem_badEdges_iff]
  rw [GridEdge.end, inDirB, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨h0, hmem⟩, hright⟩
    constructor
    · exact hSE.mpr ⟨h0, hmem⟩
    · cases hb : badOpt B (neCell (i.castSucc, j))
      · rfl
      · exfalso
        obtain ⟨hlast, hmem0⟩ := hNE.mp hb
        exact hright ⟨hlast, hmem0⟩
  · rintro ⟨hSEbad, hNEnot⟩
    obtain ⟨h0, hmem⟩ := hSE.mp hSEbad
    constructor
    · exact ⟨h0, hmem⟩
    · intro hbad
      obtain ⟨hlast, hmem0⟩ := hbad
      have htrue : badOpt B (neCell (i.castSucc, j)) = true := hNE.mpr ⟨hlast, hmem0⟩
      rw [hNEnot] at htrue
      cases htrue

lemma south_boundary_iff_inDirB {n : ℕ} {B : Finset (GridCell n)}
    {i : Fin (n + 2)} {j : Fin (n + 1)} :
    GridEdge.south i j ∈ badBoundaryEdges n B ↔
      inDirB B (GridEdge.south i j).end .south = true := by
  have hNE : badOpt B (neCell (i, j.castSucc)) = true ↔
      ∃ hlast : i ≠ Fin.last (n + 1), (i.castPred hlast, j) ∈ B := by
    rw [badOpt_eq_true_iff,
      exists_castPred_iff (P := fun r => (r, j) ∈ B)]
    have hjle : j.val < n + 1 := j.isLt
    by_cases hv : i.val < n + 1
    · have hcell : neCell (i, j.castSucc) = some (⟨i.val, hv⟩, j) := by
        simp [neCell, hv, Fin.val_castSucc, hjle]
      rw [dite_eq_left hv]
      constructor
      · rintro ⟨c, hc, hmem⟩
        rw [hcell] at hc
        cases hc
        exact hmem
      · intro hmem
        exact ⟨_, hcell, hmem⟩
    · have hcell : neCell (i, j.castSucc) = none := by
        simp [neCell, hv, Fin.val_castSucc, hjle]
      rw [dite_eq_right hv]
      constructor
      · rintro ⟨c, hc, _⟩
        rw [hcell] at hc
        cases hc
      · intro hf
        cases hf
  have hNW : badOpt B (nwCell (i, j.castSucc)) = true ↔
      ∃ h0 : i ≠ 0, (i.pred h0, j) ∈ B := by
    rw [badOpt_eq_true_iff,
      exists_pred_iff (P := fun r => (r, j) ∈ B)]
    have hjle : j.val < n + 1 := j.isLt
    by_cases hv : 0 < i.val
    · have hcell : nwCell (i, j.castSucc) = some (⟨i.val - 1, by omega⟩, j) := by
        simp [nwCell, hv, Fin.val_castSucc, hjle]
      rw [dite_eq_left hv]
      constructor
      · rintro ⟨c, hc, hmem⟩
        rw [hcell] at hc
        cases hc
        exact hmem
      · intro hmem
        exact ⟨_, hcell, hmem⟩
    · have hcell : nwCell (i, j.castSucc) = none := by
        simp [nwCell, hv, Fin.val_castSucc, hjle]
      rw [dite_eq_right hv]
      constructor
      · rintro ⟨c, hc, _⟩
        rw [hcell] at hc
        cases hc
      · intro hf
        cases hf
  rw [badBoundaryEdges, Finset.mem_filter, GridEdge.reverse,
    south_mem_badEdges_iff, north_mem_badEdges_iff]
  rw [GridEdge.end, inDirB, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hlast, hmem⟩, hright⟩
    constructor
    · exact hNE.mpr ⟨hlast, hmem⟩
    · cases hb : badOpt B (nwCell (i, j.castSucc))
      · rfl
      · exfalso
        obtain ⟨h0, hmem0⟩ := hNW.mp hb
        exact hright ⟨h0, hmem0⟩
  · rintro ⟨hNEbad, hNWnot⟩
    obtain ⟨hlast, hmem⟩ := hNE.mp hNEbad
    constructor
    · exact ⟨hlast, hmem⟩
    · intro hbad
      obtain ⟨h0, hmem0⟩ := hbad
      have htrue : badOpt B (nwCell (i, j.castSucc)) = true := hNW.mpr ⟨h0, hmem0⟩
      rw [hNWnot] at htrue
      cases htrue

lemma edgeFromVertexDir_boundary_iff {n : ℕ} {B : Finset (GridCell n)}
    {v : GridVertex n} {d : GridDir} {f : GridEdge n}
    (hf : edgeFromVertexDir n v d = some f) :
    f ∈ badBoundaryEdges n B ↔ outDirB B v d = true := by
  cases d with
  | east =>
      simp only [edgeFromVertexDir] at hf
      split at hf
      · rename_i h
        simp only [Option.some.injEq] at hf
        subst hf
        exact east_boundary_iff_outDirB h
      · simp at hf
  | north =>
      simp only [edgeFromVertexDir] at hf
      split at hf
      · rename_i h
        simp only [Option.some.injEq] at hf
        subst hf
        exact north_boundary_iff_outDirB h
      · simp at hf
  | west =>
      simp only [edgeFromVertexDir] at hf
      split at hf
      · rename_i h
        simp only [Option.some.injEq] at hf
        subst hf
        exact west_boundary_iff_outDirB h
      · simp at hf
  | south =>
      simp only [edgeFromVertexDir] at hf
      split at hf
      · rename_i h
        simp only [Option.some.injEq] at hf
        subst hf
        exact south_boundary_iff_outDirB h
      · simp at hf

lemma edgeFromVertexDir_none_outDirB_false {n : ℕ} {B : Finset (GridCell n)}
    {v : GridVertex n} {d : GridDir}
    (h : edgeFromVertexDir n v d = none) : outDirB B v d = false := by
  cases d with
  | east =>
      simp only [edgeFromVertexDir] at h
      split at h
      · simp at h
      · rename_i hv
        simp [outDirB, badOpt, neCell, seCell, hv]
  | north =>
      simp only [edgeFromVertexDir] at h
      split at h
      · simp at h
      · rename_i hv
        simp [outDirB, badOpt, neCell, nwCell, hv]
  | west =>
      simp only [edgeFromVertexDir] at h
      split at h
      · simp at h
      · rename_i hv
        simp [outDirB, badOpt, nwCell, swCell, hv]
  | south =>
      simp only [edgeFromVertexDir] at h
      split at h
      · simp at h
      · rename_i hv
        simp [outDirB, badOpt, swCell, seCell, hv]

lemma edgeFromVertexDir_outDirB_exists {n : ℕ} {B : Finset (GridCell n)}
    {v : GridVertex n} {d : GridDir}
    (h : outDirB B v d = true) :
    ∃ f, edgeFromVertexDir n v d = some f ∧ f ∈ badBoundaryEdges n B := by
  cases hopt : edgeFromVertexDir n v d with
  | none => exact absurd h (by rw [edgeFromVertexDir_none_outDirB_false hopt]; simp)
  | some f =>
      refine ⟨f, rfl, ?_⟩
      rw [edgeFromVertexDir_boundary_iff hopt]
      exact h

lemma boundary_inDirB {n : ℕ} {B : Finset (GridCell n)} {e : GridEdge n}
    (he : e ∈ badBoundaryEdges n B) :
    inDirB B e.end e.dir = true := by
  cases e with
  | east i j =>
      simpa [GridEdge.dir] using (east_boundary_iff_inDirB (B := B) (i := i) (j := j)).mp he
  | north i j =>
      simpa [GridEdge.dir] using (north_boundary_iff_inDirB (B := B) (i := i) (j := j)).mp he
  | west i j =>
      simpa [GridEdge.dir] using (west_boundary_iff_inDirB (B := B) (i := i) (j := j)).mp he
  | south i j =>
      simpa [GridEdge.dir] using (south_boundary_iff_inDirB (B := B) (i := i) (j := j)).mp he

lemma succDir_some_of_inDirB {n : ℕ} {B : Finset (GridCell n)} {v : GridVertex n}
    {d : GridDir} (h : inDirB B v d = true) :
    ∃ d', succDir B v d = some d' := by
  have hP : inPure (badOpt B (neCell v)) (badOpt B (nwCell v))
      (badOpt B (swCell v)) (badOpt B (seCell v)) d = true := by
    rw [← inDirB_eq]
    exact h
  obtain ⟨d', hd'⟩ := succPure_exists _ _ _ _ hP
  refine ⟨d', ?_⟩
  rw [succDir_eq]
  exact hd'

lemma firstInSet_skip_option {n : ℕ} {S : Finset (GridEdge n)}
    {o : Option (GridEdge n)} {rest : List (GridEdge n)}
    (h : ∀ x, o = some x → x ∉ S) :
    firstInSet S (o.toList ++ rest) = firstInSet S rest := by
  cases o with
  | none => simp
  | some y =>
      have hy := h y rfl
      simp [firstInSet, hy]

lemma nextBadArrow_eq_edgeFromVertexDir_of_mem {n : ℕ} {B : Finset (GridCell n)}
    {e : GridEdge n} (he : e ∈ badBoundaryEdges n B) :
    ∃ d, succDir B e.end e.dir = some d ∧
      edgeFromVertexDir n e.end d = some (nextBadArrow n B e) := by
  let v : GridVertex n := e.end
  let d0 : GridDir := e.dir
  have hin : inDirB B v d0 = true := by
    simpa [v, d0] using boundary_inDirB he
  obtain ⟨d, hd⟩ := succDir_some_of_inDirB hin
  refine ⟨d, hd, ?_⟩
  let oL : Option (GridEdge n) := edgeFromVertexDir n v d0.left
  let oM : Option (GridEdge n) := edgeFromVertexDir n v d0
  let oR : Option (GridEdge n) := edgeFromVertexDir n v d0.right
  have hlist : nextBadCandidates n e = oL.toList ++ (oM.toList ++ oR.toList) := by
    simp [nextBadCandidates, oL, oM, oR, v, d0, List.append_assoc]
  by_cases hL : outDirB B v d0.left = true
  · have hd_eq : d = d0.left := by
      simpa [succDir, hL] using hd.symm
    subst d
    obtain ⟨x, hxopt, hxS⟩ := edgeFromVertexDir_outDirB_exists (B := B) hL
    have hnext : nextBadArrow n B e = x := by
      unfold nextBadArrow
      rw [hlist]
      simp [oL, hxopt, firstInSet, hxS]
    rw [hnext]
    exact hxopt
  · have hLb : outDirB B v d0.left = false := by
      cases hb : outDirB B v d0.left <;> simp_all
    have hleft_not : ∀ y, oL = some y → y ∉ badBoundaryEdges n B := by
      intro y hy hyS
      have hb : outDirB B v d0.left = true :=
        (edgeFromVertexDir_boundary_iff (B := B) hy).mp hyS
      rw [hLb] at hb
      cases hb
    by_cases hM : outDirB B v d0 = true
    · have hd_eq : d = d0 := by
        simpa [succDir, hLb, hM] using hd.symm
      subst d
      obtain ⟨x, hxopt, hxS⟩ := edgeFromVertexDir_outDirB_exists (B := B) hM
      have hnext : nextBadArrow n B e = x := by
        unfold nextBadArrow
        rw [hlist]
        rw [firstInSet_skip_option (S := badBoundaryEdges n B) (o := oL)
          (rest := oM.toList ++ oR.toList) hleft_not]
        simp [oM, hxopt, firstInSet, hxS]
      rw [hnext]
      exact hxopt
    · have hMb : outDirB B v d0 = false := by
        cases hb : outDirB B v d0 <;> simp_all
      have hR : outDirB B v d0.right = true := by
        by_contra hnot
        have hRb : outDirB B v d0.right = false := by
          cases hb : outDirB B v d0.right <;> simp_all
        simp [succDir, hLb, hMb, hRb] at hd
      have hd_eq : d = d0.right := by
        simpa [succDir, hLb, hMb, hR] using hd.symm
      subst d
      obtain ⟨x, hxopt, hxS⟩ := edgeFromVertexDir_outDirB_exists (B := B) hR
      have hmid_not : ∀ y, oM = some y → y ∉ badBoundaryEdges n B := by
        intro y hy hyS
        have hb : outDirB B v d0 = true :=
          (edgeFromVertexDir_boundary_iff (B := B) hy).mp hyS
        rw [hMb] at hb
        cases hb
      have hnext : nextBadArrow n B e = x := by
        unfold nextBadArrow
        rw [hlist]
        rw [firstInSet_skip_option (S := badBoundaryEdges n B) (o := oL)
          (rest := oM.toList ++ oR.toList) hleft_not]
        rw [firstInSet_skip_option (S := badBoundaryEdges n B) (o := oM)
          (rest := oR.toList) hmid_not]
        simp [oR, hxopt, firstInSet, hxS]
      rw [hnext]
      exact hxopt

lemma succDir_injOn {n : ℕ} {B : Finset (GridCell n)} {v : GridVertex n}
    {d1 d2 : GridDir}
    (h1 : inDirB B v d1 = true) (h2 : inDirB B v d2 = true)
    (heq : succDir B v d1 = succDir B v d2) : d1 = d2 := by
  have hP1 : inPure (badOpt B (neCell v)) (badOpt B (nwCell v))
      (badOpt B (swCell v)) (badOpt B (seCell v)) d1 = true := by
    rw [← inDirB_eq]
    exact h1
  have hP2 : inPure (badOpt B (neCell v)) (badOpt B (nwCell v))
      (badOpt B (swCell v)) (badOpt B (seCell v)) d2 = true := by
    rw [← inDirB_eq]
    exact h2
  have heqP : succPure (badOpt B (neCell v)) (badOpt B (nwCell v))
      (badOpt B (swCell v)) (badOpt B (seCell v)) d1 =
      succPure (badOpt B (neCell v)) (badOpt B (nwCell v))
        (badOpt B (swCell v)) (badOpt B (seCell v)) d2 := by
    rw [← succDir_eq, ← succDir_eq]
    exact heq
  exact succPure_inj _ _ _ _ hP1 hP2 heqP

lemma edgeFromVertexDir_dir {n : ℕ} {v : GridVertex n} {d : GridDir}
    {f : GridEdge n} (h : edgeFromVertexDir n v d = some f) :
    f.dir = d := by
  cases d with
  | east =>
      simp only [edgeFromVertexDir] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        rfl
      · simp at h
  | north =>
      simp only [edgeFromVertexDir] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        rfl
      · simp at h
  | west =>
      simp only [edgeFromVertexDir] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        rfl
      · simp at h
  | south =>
      simp only [edgeFromVertexDir] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        rfl
      · simp at h

lemma GridEdge.eq_of_end_eq_of_dir_eq {n : ℕ} {e1 e2 : GridEdge n}
    (hend : e1.end = e2.end) (hdir : e1.dir = e2.dir) : e1 = e2 := by
  cases e1 <;> cases e2 <;> simp [GridEdge.dir] at hdir
  all_goals
    simp only [GridEdge.end, Prod.mk.injEq] at hend
    rcases hend with ⟨h1, h2⟩
    all_goals
      try rw [Fin.succ_inj.mp h1]
      try rw [Fin.castSucc_inj.mp h1]
      try rw [Fin.succ_inj.mp h2]
      try rw [Fin.castSucc_inj.mp h2]
      try rw [h1]
      try rw [h2]

lemma nextBadArrow_injOn {n : ℕ} {B : Finset (GridCell n)} :
    Set.InjOn (nextBadArrow n B) (badBoundaryEdges n B) := by
  intro e1 he1 e2 he2 heq
  obtain ⟨d1, hs1, hedge1⟩ := nextBadArrow_eq_edgeFromVertexDir_of_mem he1
  obtain ⟨d2, hs2, hedge2⟩ := nextBadArrow_eq_edgeFromVertexDir_of_mem he2
  have hnext : nextBadArrow n B e2 = nextBadArrow n B e1 := heq.symm
  rw [hnext] at hedge2
  have hstart1 := edgeFromVertexDir_start hedge1
  have hstart2 := edgeFromVertexDir_start hedge2
  have hend : e1.end = e2.end := by
    rw [← hstart1, hstart2]
  have hdir1 : d1 = (nextBadArrow n B e1).dir := by
    have := edgeFromVertexDir_dir hedge1
    exact this.symm
  have hdir2 : d2 = (nextBadArrow n B e1).dir := by
    have := edgeFromVertexDir_dir hedge2
    exact this.symm
  have hd12 : d1 = d2 := by rw [hdir1, hdir2]
  have hin1 : inDirB B e1.end e1.dir = true := boundary_inDirB he1
  have hin2 : inDirB B e2.end e2.dir = true := boundary_inDirB he2
  have hsucc2' : succDir B e1.end e2.dir = some d2 := by
    have hs2' := hs2
    rwa [← hend] at hs2'
  have hsucc_eq : succDir B e1.end e1.dir = succDir B e1.end e2.dir := by
    rw [hs1, hsucc2', hd12]
  have hin2' : inDirB B e1.end e2.dir = true := by
    have hin2'' := hin2
    rwa [← hend] at hin2''
  have hdir_eq : e1.dir = e2.dir := succDir_injOn hin1 hin2' hsucc_eq
  exact GridEdge.eq_of_end_eq_of_dir_eq hend hdir_eq


end BadBoundaryLocalGeometry

section BadBoundaryCycles

/-- The permutation of the bad-boundary edges induced by the local successor map. -/
noncomputable def badBoundaryPermutation (n : ℕ) (B : Finset (GridCell n)) :
    Equiv.Perm {e : GridEdge n // e ∈ badBoundaryEdges n B} :=
  permOfInjOn (badBoundaryEdges n B) (nextBadArrow n B)
    (fun _ he => nextBadArrow_mem_badBoundary he) nextBadArrow_injOn

/-- Cycle factorization of the bad-boundary edge product over the cycles of the
bad-boundary permutation. -/
theorem badBoundaryEdges_cycleFactorization {n : ℕ} {B : Finset (GridCell n)}
    {G : Type*} [CommMonoid G] (w : GridEdge n → G) :
    ∏ e ∈ badBoundaryEdges n B, w e =
      ∏ c ∈ (badBoundaryPermutation n B).cycleFactorsFinset,
        ∏ e ∈ c.support, w e.1 :=
  prod_eq_cycleFactors_of_injOn (fun _ he => nextBadArrow_mem_badBoundary he)
    nextBadArrow_injOn (fun _ he => nextBadArrow_ne_self he) w

/-- Transport factorization over the cycles of the bad boundary, in the good-cell-only
setting. -/
theorem cocycleTransport_outer_eq_prod_cycles_goodCells
    {Z : Type uZ} [TopologicalSpace Z] {ι : Type uI} {U : ι → Set Z}
    {G : Type uG} [CommGroup G]
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ} {B : Finset (GridCell n)}
    (D : GoodGridTransportData n Z B)
    (hrevE : ∀ e : GridEdge n, (he : e ∈ goodEdges n B) →
      (he' : e.reverse ∈ goodEdges n B) →
      LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e.reverse he') =
        (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e he))⁻¹)
    (houter : outerEdges n ⊆ goodEdges n B)
    (hgood : ∀ (c : GridCell n) (hc : c ∉ B), ∃ i, ∀ t,
      D.pathInZ (cellPath n c) (pathWithin_cellPath hc) t ∈ U i) :
    LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
        (D.pathInZ (outerPath n) (pathWithin_outerPath houter)) =
      ∏ c ∈ (badBoundaryPermutation n B).cycleFactorsFinset,
        ∏ e ∈ c.support, fullEdgeWeight hUopen hUcover ω D e.1 := by
  rw [cocycleTransport_outer_eq_prod_badBoundary_goodCells hUopen hUcover ω D
    hrevE houter hgood]
  exact badBoundaryEdges_cycleFactorization
    (fun e : GridEdge n => fullEdgeWeight hUopen hUcover ω D e)

end BadBoundaryCycles



section CycleFactorLists

open Equiv Equiv.Perm

lemma isCycle_toList_toFinset {α : Type*} [Fintype α] [DecidableEq α]
    {c : Equiv.Perm α} (hc : c.IsCycle) (x : α) (hx : x ∈ c.support) :
    (c.toList x).toFinset = c.support := by
  ext y
  rw [List.mem_toFinset, Equiv.Perm.mem_toList_iff]
  constructor
  · rintro ⟨hs, _⟩
    have hxne : c x ≠ x := Equiv.Perm.mem_support.mp hx
    rw [Equiv.Perm.mem_support]
    exact ((Equiv.Perm.isCycle_iff_sameCycle hxne).mp hc).mp hs
  · intro hy
    exact ⟨hc.sameCycle (Equiv.Perm.mem_support.mp hx)
      (Equiv.Perm.mem_support.mp hy), hx⟩

lemma prod_toList_eq_prod_support {α : Type*} [Fintype α] [DecidableEq α]
    {G : Type*} [CommMonoid G] {c : Equiv.Perm α} (hc : c.IsCycle)
    (x : α) (hx : x ∈ c.support) (w : α → G) :
    ∏ y ∈ c.support, w y = ((c.toList x).map w).prod := by
  rw [← isCycle_toList_toFinset hc x hx]
  exact List.prod_toFinset w (Equiv.Perm.nodup_toList c x)

/-- A concrete list of the edges in a cyclic permutation factor. -/
noncomputable def cycleFactorList {α : Type*} [Fintype α] [DecidableEq α]
    (c : Equiv.Perm α) (hc : c.IsCycle) : List α :=
  c.toList (Classical.choose hc.nonempty_support)

/-- Version of `cycleFactorList` that returns the empty list for non-cycles. -/
noncomputable def cycleFactorListOfPerm {α : Type*} [Fintype α] [DecidableEq α]
    (c : Equiv.Perm α) : List α := by
  classical
  exact if hc : c.IsCycle then cycleFactorList c hc else []

lemma prod_cycleFactorList {α : Type*} [Fintype α] [DecidableEq α]
    {G : Type*} [CommMonoid G] {c : Equiv.Perm α} (hc : c.IsCycle) (w : α → G) :
    ∏ x ∈ c.support, w x = ((cycleFactorList c hc).map w).prod :=
  prod_toList_eq_prod_support hc (Classical.choose hc.nonempty_support)
    (Classical.choose_spec hc.nonempty_support) w

lemma mem_cycleFactorsFinset_isCycle {α : Type*} [Fintype α] [DecidableEq α]
    {σ c : Equiv.Perm α} (hc : c ∈ σ.cycleFactorsFinset) : c.IsCycle :=
  (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1

end CycleFactorLists


section BadBoundaryCycleLists

/-- List-of-cycles form of the bad-boundary product factorization: each cycle is the
concrete `cycleFactorList` of a cycle factor of the bad-boundary permutation. -/
theorem badBoundaryEdges_prod_cycleFactorLists {n : ℕ} {B : Finset (GridCell n)}
    {G : Type*} [CommMonoid G] (w : GridEdge n → G) :
    ∏ e ∈ badBoundaryEdges n B, w e =
      ∏ c ∈ (badBoundaryPermutation n B).cycleFactorsFinset,
        ((cycleFactorListOfPerm c).map
          (fun x : {e : GridEdge n // e ∈ badBoundaryEdges n B} => w x.1)).prod := by
  rw [badBoundaryEdges_cycleFactorization w]
  apply Finset.prod_congr rfl
  intro c hc
  have hcyc : c.IsCycle := mem_cycleFactorsFinset_isCycle hc
  unfold cycleFactorListOfPerm
  rw [dite_eq_left hcyc]
  exact prod_cycleFactorList hcyc
    (fun x : {e : GridEdge n // e ∈ badBoundaryEdges n B} => w x.1)

end BadBoundaryCycleLists


section VertexSimpleCycles

/-- Oriented edge walk from a vertex `v` to a vertex `w` along a list of grid edges. -/
def EdgeWalkFrom {n : ℕ} : GridVertex n → List (GridEdge n) → GridVertex n → Prop
  | v, [], w => v = w
  | v, e :: es, w => e.start = v ∧ EdgeWalkFrom e.end es w

@[simp] lemma edgeWalkFrom_nil {n : ℕ} (v w : GridVertex n) :
    EdgeWalkFrom v [] w ↔ v = w := Iff.rfl

@[simp] lemma edgeWalkFrom_cons {n : ℕ} (v w : GridVertex n)
    (e : GridEdge n) (es : List (GridEdge n)) :
    EdgeWalkFrom v (e :: es) w ↔ e.start = v ∧ EdgeWalkFrom e.end es w := Iff.rfl

lemma edgeWalkFrom_append {n : ℕ} {v mid w : GridVertex n}
    {l₁ l₂ : List (GridEdge n)} (h₁ : EdgeWalkFrom v l₁ mid)
    (h₂ : EdgeWalkFrom mid l₂ w) : EdgeWalkFrom v (l₁ ++ l₂) w := by
  induction l₁ generalizing v with
  | nil =>
      simp only [edgeWalkFrom_nil] at h₁
      subst h₁
      simpa using h₂
  | cons e es ih =>
      simp only [edgeWalkFrom_cons] at h₁ ⊢
      exact ⟨h₁.1, ih h₁.2⟩

/-- A nonempty list of oriented grid edges forming a closed walk. -/
def IsClosedEdgeWalk {n : ℕ} (l : List (GridEdge n)) : Prop :=
  ∃ v : GridVertex n, EdgeWalkFrom v l v

/-- A vertex-simple rectilinear cycle: a nonempty closed edge walk whose successive
edge starts are pairwise distinct (hence all its vertices are distinct, including the
closing vertex). -/
def IsVertexSimpleClosedEdgeWalk {n : ℕ} (l : List (GridEdge n)) : Prop :=
  l ≠ [] ∧ IsClosedEdgeWalk l ∧ (l.map GridEdge.start).Nodup

lemma isClosedEdgeWalk_of_edgeWalkFrom {n : ℕ} {v : GridVertex n}
    {l : List (GridEdge n)} (h : EdgeWalkFrom v l v) : IsClosedEdgeWalk l :=
  ⟨v, h⟩

end VertexSimpleCycles


section RayCrossingParity

lemma edgeWalkFrom_take_drop {n : ℕ} {a b : GridVertex n} {es : List (GridEdge n)}
    (h : EdgeWalkFrom a es b) (k : ℕ) :
    ∃ u : GridVertex n, EdgeWalkFrom a (es.take k) u ∧ EdgeWalkFrom u (es.drop k) b := by
  induction es generalizing a k with
  | nil =>
      refine ⟨a, ?_, ?_⟩
      · simp
      · simpa using h
  | cons e es ih =>
      rcases h with ⟨hv, htail⟩
      cases k with
      | zero =>
          refine ⟨a, ?_, ?_⟩
          · simp
          · simpa using ⟨hv, htail⟩
      | succ k =>
          obtain ⟨u, h1, h2⟩ := ih htail k
          refine ⟨u, ?_, h2⟩
          simp only [List.take_succ_cons]
          exact ⟨hv, h1⟩

lemma edgeWalkFrom_take_getElem_start {n : ℕ} {a b : GridVertex n}
    {l : List (GridEdge n)} (h : EdgeWalkFrom a l b) {i : ℕ} (hi : i < l.length) :
    EdgeWalkFrom a (l.take i) (l[i]).start := by
  obtain ⟨u, htake, hdrop⟩ := edgeWalkFrom_take_drop h i
  rw [List.drop_eq_getElem_cons hi] at hdrop
  rcases hdrop with ⟨hstart, _⟩
  rw [hstart]
  exact htake

lemma edgeWalkFrom_drop_getElem_start {n : ℕ} {a b : GridVertex n}
    {l : List (GridEdge n)} (h : EdgeWalkFrom a l b) {i : ℕ} (hi : i < l.length) :
    EdgeWalkFrom (l[i]).start (l.drop i) b := by
  obtain ⟨u, htake, hdrop⟩ := edgeWalkFrom_take_drop h i
  rw [List.drop_eq_getElem_cons hi] at hdrop
  rcases hdrop with ⟨_, hrest⟩
  rw [List.drop_eq_getElem_cons hi]
  exact ⟨rfl, hrest⟩

lemma perm_take_drop_split {α : Type*} {l : List α} {i j : ℕ}
    (hij : i < j) (_hj : j < l.length) :
    l.Perm ((l.drop i).take (j - i) ++ (l.take i ++ l.drop j)) := by
  let A := (l.drop i).take (j - i)
  let P := l.take i
  let Q := l.drop j
  have hdrop : List.drop (j - i) (l.drop i) = l.drop j := by
    rw [List.drop_drop]
    congr 1
    omega
  have hdi : l.drop i = A ++ Q := by
    have htad := List.take_append_drop (j - i) (l.drop i)
    rw [hdrop] at htad
    exact htad.symm
  have hsplit : l = P ++ (A ++ Q) := by
    calc
      l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
      _ = P ++ (A ++ Q) := congrArg (fun t => l.take i ++ t) hdi
  have hperm : l.Perm (P ++ (A ++ Q)) := List.Perm.of_eq hsplit
  have hpa : (P ++ A).Perm (A ++ P) := List.perm_append_comm
  have hrot : (P ++ (A ++ Q)).Perm (A ++ (P ++ Q)) := by
    simpa [List.append_assoc] using hpa.append_right Q
  exact hperm.trans hrot

lemma exists_repeated_start_of_not_nodup {n : ℕ} {l : List (GridEdge n)}
    (h : ¬ (l.map GridEdge.start).Nodup) :
    ∃ i j : ℕ, i < j ∧ j < l.length ∧
      (l[i]?).map GridEdge.start = (l[j]?).map GridEdge.start := by
  classical
  have hnot : ¬ (∀ i j : ℕ, i < j → j < (l.map GridEdge.start).length →
      (l.map GridEdge.start)[i]? ≠ (l.map GridEdge.start)[j]?) := by
    intro hh
    exact h ((List.nodup_iff_getElem?_ne_getElem?).mpr hh)
  push Not at hnot
  obtain ⟨i, j, hij, hjlt, heq⟩ := hnot
  have hjlen : j < l.length := by
    simpa using hjlt
  have hilen : i < l.length := lt_trans hij hjlen
  have hi : (l.map GridEdge.start)[i]? = (l[i]?).map GridEdge.start := by
    rw [List.getElem?_map]
  have hj : (l.map GridEdge.start)[j]? = (l[j]?).map GridEdge.start := by
    rw [List.getElem?_map]
  rw [hi, hj] at heq
  exact ⟨i, j, hij, hjlen, heq⟩

theorem exists_vertexSimpleClosedEdgeWalk_decomposition
    {n : ℕ} {l : List (GridEdge n)}
    (hclosed : IsClosedEdgeWalk l) (hnodup : l.Nodup) :
    ∃ L : List (List (GridEdge n)),
      (∀ α ∈ L, IsVertexSimpleClosedEdgeWalk α) ∧ l.Perm L.flatten := by
  classical
  let P : ℕ → Prop := fun m =>
    ∀ (l : List (GridEdge n)), l.length = m → IsClosedEdgeWalk l → l.Nodup →
      ∃ L : List (List (GridEdge n)),
        (∀ α ∈ L, IsVertexSimpleClosedEdgeWalk α) ∧ l.Perm L.flatten
  have hmain : ∀ m, P m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro l hlen hclosed hnodup
      by_cases hl0 : l = []
      · subst l
        exact ⟨[], by simp, by simp⟩
      · by_cases hsimple : (l.map GridEdge.start).Nodup
        · refine ⟨[l], ?_, ?_⟩
          · intro α hα
            simp only [List.mem_singleton] at hα
            subst α
            exact ⟨hl0, hclosed, hsimple⟩
          · simp
        · obtain ⟨i, j, hij, hjlen, hseq⟩ := exists_repeated_start_of_not_nodup hsimple
          let l1 : List (GridEdge n) := (l.drop i).take (j - i)
          let l2 : List (GridEdge n) := l.take i ++ l.drop j
          have hi_len : i < l.length := lt_trans hij hjlen
          have hstarteq : (l[i]'(lt_trans hij hjlen)).start = (l[j]'hjlen).start := by
            have hi : l[i]? = some (l[i]'(lt_trans hij hjlen)) :=
              List.getElem?_eq_getElem (lt_trans hij hjlen)
            have hj : l[j]? = some (l[j]'hjlen) := List.getElem?_eq_getElem hjlen
            rw [hi, hj] at hseq
            exact Option.some.inj hseq
          have hl1len : l1.length = j - i := by
            have hle : j - i ≤ l.length - i := by omega
            simp [l1, List.length_take, List.length_drop, Nat.min_eq_left hle]
          have hl2len : l2.length = i + (l.length - j) := by
            have hilt : i ≤ l.length := le_of_lt hi_len
            simp [l2, List.length_take, List.length_drop, Nat.min_eq_left hilt]
          have hl1_lt : l1.length < l.length := by rw [hl1len]; omega
          have hl2_lt : l2.length < l.length := by rw [hl2len]; omega
          have hcl1 : IsClosedEdgeWalk l1 := by
            obtain ⟨v, hv⟩ := hclosed
            have hdrop := edgeWalkFrom_drop_getElem_start hv hi_len
            have hjdrop : j - i < (l.drop i).length := by
              rw [List.length_drop]
              omega
            have htake := edgeWalkFrom_take_getElem_start hdrop hjdrop
            have hentry : (l.drop i)[j - i] = l[j] := by
              rw [List.getElem_drop]
              congr 1
              omega
            have hstart : ((l.drop i)[j - i]).start = (l[i]).start := by
              rw [hentry, hstarteq]
            refine ⟨(l[i]).start, ?_⟩
            have htake' := htake
            rw [hstart] at htake'
            simpa [l1] using htake'
          have hcl2 : IsClosedEdgeWalk l2 := by
            obtain ⟨v, hv⟩ := hclosed
            have htake := edgeWalkFrom_take_getElem_start hv hi_len
            have hdrop := edgeWalkFrom_drop_getElem_start hv hjlen
            have hdrop' : EdgeWalkFrom (l[j]).start (l.drop j) v := by
              simpa [hstarteq] using hdrop
            have htake' : EdgeWalkFrom v (l.take i) (l[j]).start := by
              simpa [hstarteq] using htake
            have happ := edgeWalkFrom_append htake' hdrop'
            exact ⟨v, by simpa [l2] using happ⟩
          have hperm12 : l.Perm (l1 ++ l2) := perm_take_drop_split hij hjlen
          have hnodup12 : (l1 ++ l2).Nodup := hperm12.nodup hnodup
          have hnodup1 : l1.Nodup :=
            List.Nodup.sublist (List.sublist_append_left l1 l2) hnodup12
          have hnodup2 : l2.Nodup :=
            List.Nodup.sublist (List.sublist_append_right l1 l2) hnodup12
          obtain ⟨L1, hprop1, hperm1⟩ :=
            ih l1.length (by omega) l1 rfl hcl1 hnodup1
          obtain ⟨L2, hprop2, hperm2⟩ :=
            ih l2.length (by omega) l2 rfl hcl2 hnodup2
          refine ⟨L1 ++ L2, ?_, ?_⟩
          · intro α hα
            rcases List.mem_append.mp hα with h | h
            · exact hprop1 α h
            · exact hprop2 α h
          · have hperm_flat : (l1 ++ l2).Perm (L1.flatten ++ L2.flatten) :=
              hperm1.append hperm2
            have hperm_all : l.Perm (L1.flatten ++ L2.flatten) :=
              hperm12.trans hperm_flat
            simpa [List.flatten_append] using hperm_all
  exact hmain l.length l rfl hclosed hnodup

lemma prod_map_flatten {n : ℕ} {G : Type*} [CommMonoid G]
    (w : GridEdge n → G) (L : List (List (GridEdge n))) :
    ((L.flatten).map w).prod = (L.map (fun α => (α.map w).prod)).prod := by
  induction L with
  | nil => simp
  | cons α L ih =>
      simp [List.flatten_cons, List.map_append, List.prod_append, Function.comp_def]

theorem exists_vertexSimpleClosedEdgeWalk_decomposition_prod
    {n : ℕ} {G : Type*} [CommMonoid G] {l : List (GridEdge n)}
    (w : GridEdge n → G) (hclosed : IsClosedEdgeWalk l) (hnodup : l.Nodup) :
    ∃ L : List (List (GridEdge n)),
      (∀ α ∈ L, IsVertexSimpleClosedEdgeWalk α) ∧
      l.Perm L.flatten ∧
      (l.map w).prod = (L.map (fun α => (α.map w).prod)).prod := by
  obtain ⟨L, hprop, hperm⟩ :=
    exists_vertexSimpleClosedEdgeWalk_decomposition (n := n) hclosed hnodup
  refine ⟨L, hprop, hperm, ?_⟩
  calc
    (l.map w).prod = (L.flatten.map w).prod :=
      (List.Perm.prod_eq (hperm.map w))
    _ = (L.map (fun α => (α.map w).prod)).prod := prod_map_flatten w L

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt := ZMod.val_lt a
  have hval : ZMod.val a = 0 ∨ ZMod.val a = 1 := by omega
  rcases hval with h0 | h1
  · left
    exact (ZMod.val_eq_zero a).mp h0
  · right
    exact (ZMod.val_eq_one (by omega) a).mp h1

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_eq_zero_or_one a with h | h <;> rw [h] <;> decide

lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  calc
    a = a + 0 := (add_zero a).symm
    _ = a + (b + b) := by rw [zmod2_add_self b]
    _ = (a + b) + b := by rw [← add_assoc]
    _ = 0 + b := by rw [h]
    _ = b := zero_add b

/-- Indicator contribution to ray-crossing parity of cell `c`. -/

def edgeRayCrossing {n : ℕ} (c : GridCell n) : GridEdge n → ZMod 2
  | GridEdge.north k r => if r = c.2 ∧ c.1.val < k.val then 1 else 0
  | GridEdge.south k r => if r = c.2 ∧ c.1.val < k.val then 1 else 0
  | _ => 0

/-- ZMod-2 ray-crossing weight of a cell with respect to an edge list. -/

def rayCrossingZMod {n : ℕ} (l : List (GridEdge n)) (c : GridCell n) : ZMod 2 :=
  (l.map (edgeRayCrossing c)).sum

/-- Indicator for an undirected vertical segment on row `r` at column `k`. -/

def verticalSegmentIndicator {n : ℕ} (k : Fin (n + 2)) (r : Fin (n + 1)) :
    GridEdge n → ZMod 2
  | GridEdge.north k' r' => if k' = k ∧ r' = r then 1 else 0
  | GridEdge.south k' r' => if k' = k ∧ r' = r then 1 else 0
  | _ => 0

/-- Indicator for an undirected horizontal segment on row `r` at column `i`. -/

def horizontalSegmentIndicator {n : ℕ} (i : Fin (n + 1)) (r : Fin (n + 2)) :
    GridEdge n → ZMod 2
  | GridEdge.east i' r' => if i' = i ∧ r' = r then 1 else 0
  | GridEdge.west i' r' => if i' = i ∧ r' = r then 1 else 0
  | _ => 0

lemma edgeRayCrossing_add_horizontal {n : ℕ} {i i' j : Fin (n + 1)}
    (hi' : i'.val = i.val + 1) (e : GridEdge n) :
    edgeRayCrossing (i, j) e + edgeRayCrossing (i', j) e =
      verticalSegmentIndicator i'.castSucc j e := by
  cases e with
  | east k r => simp [edgeRayCrossing, verticalSegmentIndicator]
  | north k r =>
      simp only [edgeRayCrossing, verticalSegmentIndicator]
      by_cases hr : r = j
      · subst hr
        simp only [true_and]
        by_cases hk : k = i'.castSucc
        · subst hk
          simp only [Fin.val_castSucc]
          have h1 : i.val < i'.val := by omega
          have h2 : ¬ i'.val < i'.val := by omega
          simp [h1]
        · have hkval : k.val ≠ i'.val := by
            intro h
            apply hk
            apply Fin.ext
            simpa [Fin.val_castSucc] using h
          have hsame : (i.val < k.val) = (i'.val < k.val) := by
            apply propext
            constructor <;> intro h <;> omega
          by_cases hlt : i'.val < k.val
          · have hlti : i.val < k.val := by omega
            simp [hlt, hlti, hk, zmod2_add_self]
          · have hlti : ¬ i.val < k.val := by omega
            simp [hlt, hlti, hk]
      · have hr' : ¬ r = j := hr
        simp [hr]
  | west k r => simp [edgeRayCrossing, verticalSegmentIndicator]
  | south k r =>
      simp only [edgeRayCrossing, verticalSegmentIndicator]
      by_cases hr : r = j
      · subst hr
        simp only [true_and]
        by_cases hk : k = i'.castSucc
        · subst hk
          simp only [Fin.val_castSucc]
          have h1 : i.val < i'.val := by omega
          have h2 : ¬ i'.val < i'.val := by omega
          simp [h1]
        · have hkval : k.val ≠ i'.val := by
            intro h
            apply hk
            apply Fin.ext
            simpa [Fin.val_castSucc] using h
          have hsame : (i.val < k.val) = (i'.val < k.val) := by
            apply propext
            constructor <;> intro h <;> omega
          by_cases hlt : i'.val < k.val
          · have hlti : i.val < k.val := by omega
            simp [hlt, hlti, hk, zmod2_add_self]
          · have hlti : ¬ i.val < k.val := by omega
            simp [hlt, hlti, hk]
      · simp [hr]

lemma sum_map_add {α : Type*} (l : List α) (f g : α → ZMod 2) :
    (l.map f).sum + (l.map g).sum = (l.map (fun a => f a + g a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      calc
        (f a + (l.map f).sum) + (g a + (l.map g).sum)
            = (f a + g a) + ((l.map f).sum + (l.map g).sum) := by
              abel
        _ = (f a + g a) + (l.map (fun a => f a + g a)).sum := by rw [ih]
        _ = ((f a + g a) + (l.map (fun a => f a + g a)).sum) := rfl

lemma rayCrossingZMod_add_horizontal {n : ℕ} {i i' j : Fin (n + 1)}
    (hi' : i'.val = i.val + 1) (l : List (GridEdge n)) :
    rayCrossingZMod l (i, j) + rayCrossingZMod l (i', j) =
      (l.map (verticalSegmentIndicator (i'.castSucc) j)).sum := by
  unfold rayCrossingZMod
  rw [sum_map_add]
  congr 1
  apply List.map_congr_left
  intro e _
  exact edgeRayCrossing_add_horizontal hi' e

def vertexLinePotential {n : ℕ} (i j' : Fin (n + 1)) (v : GridVertex n) : ZMod 2 :=
  if i.val < v.1.val ∧ v.2.val = j'.val then 1 else 0

lemma edgeRayCrossing_add_vertical {n : ℕ} {i j j' : Fin (n + 1)}
    (hj' : j'.val = j.val + 1) (e : GridEdge n) :
    edgeRayCrossing (i, j) e + edgeRayCrossing (i, j') e +
        horizontalSegmentIndicator i (j'.castSucc) e =
      vertexLinePotential i j' e.start + vertexLinePotential i j' e.end := by
  cases e with
  | east k r =>
      simp only [edgeRayCrossing, horizontalSegmentIndicator, vertexLinePotential,
        Fin.val_castSucc, Fin.val_succ]
      by_cases hr : r.val = j'.val
      · have hr' : r = j'.castSucc := by apply Fin.ext; simpa using hr
        subst hr'
        by_cases hk : k.val = i.val
        · have hki : k = i := by apply Fin.ext; omega
          subst hki
          simp []
        · have hki : k ≠ i := by intro h; apply hk; exact congrArg Fin.val h
          by_cases hlt : i.val < k.val
          · have hlt2 : i.val < k.val + 1 := by omega
            simp [hki, hlt, hlt2, zmod2_add_self]
          · have hlt2 : ¬ i.val < k.val + 1 := by omega
            simp [hki, hlt, hlt2]
      · have hr' : r ≠ j'.castSucc := by
          intro h; apply hr; simpa using congrArg Fin.val h
        simp [hr, hr']
  | west k r =>
      simp only [edgeRayCrossing, horizontalSegmentIndicator, vertexLinePotential,
        Fin.val_castSucc, Fin.val_succ]
      by_cases hr : r.val = j'.val
      · have hr' : r = j'.castSucc := by apply Fin.ext; simpa using hr
        subst hr'
        by_cases hk : k.val = i.val
        · have hki : k = i := by apply Fin.ext; omega
          subst hki
          simp []
        · have hki : k ≠ i := by intro h; apply hk; exact congrArg Fin.val h
          by_cases hlt : i.val < k.val
          · have hlt2 : i.val < k.val + 1 := by omega
            simp [hki, hlt, hlt2, zmod2_add_self]
          · have hlt2 : ¬ i.val < k.val + 1 := by omega
            simp [hki, hlt, hlt2]
      · have hr' : r ≠ j'.castSucc := by
          intro h; apply hr; simpa using congrArg Fin.val h
        simp [hr, hr']
  | north k r =>
      simp only [edgeRayCrossing, horizontalSegmentIndicator, vertexLinePotential,
        Fin.val_castSucc, Fin.val_succ]
      by_cases hk : i.val < k.val
      · by_cases hr0 : r.val = j.val
        · have hne : j.val ≠ j'.val := by omega
          have hne' : j'.val ≠ j.val := by omega
          have h1 : j.val + 1 = j'.val := by omega
          have hrj' : r.val + 1 = j'.val := by omega
          simp [hk, hr0, hne, h1, Fin.ext_iff]
        · by_cases hr1 : r.val = j'.val
          · have hne : ¬ j'.val = j.val := by omega
            have hne2 : ¬ j.val = j'.val := by omega
            simp [hk, hr1, hne, Fin.ext_iff]
          · have hnot : r.val + 1 ≠ j'.val := by omega
            have hne : ¬ j.val = j'.val := by omega
            have hne2 : ¬ j'.val = j.val := by omega
            simp [hk, hr0, hr1, hnot, Fin.ext_iff]
      · simp [hk]
  | south k r =>
      simp only [edgeRayCrossing, horizontalSegmentIndicator, vertexLinePotential,
        Fin.val_castSucc, Fin.val_succ]
      by_cases hk : i.val < k.val
      · by_cases hr0 : r.val = j.val
        · have hne : j.val ≠ j'.val := by omega
          have hne' : j'.val ≠ j.val := by omega
          have h1 : j.val + 1 = j'.val := by omega
          have hrj' : r.val + 1 = j'.val := by omega
          simp [hk, hr0, hne, h1, Fin.ext_iff]
        · by_cases hr1 : r.val = j'.val
          · have hne : ¬ j'.val = j.val := by omega
            have hne2 : ¬ j.val = j'.val := by omega
            simp [hk, hr1, hne, Fin.ext_iff]
          · have hnot : r.val + 1 ≠ j'.val := by omega
            have hne : ¬ j.val = j'.val := by omega
            have hne2 : ¬ j'.val = j.val := by omega
            simp [hk, hr0, hr1, hnot, Fin.ext_iff]
      · simp [hk]

lemma edgeWalkFrom_sum_endpoints {n : ℕ} {P : GridVertex n → ZMod 2}
    {v w : GridVertex n} {l : List (GridEdge n)} (h : EdgeWalkFrom v l w) :
    (l.map (fun e => P e.start + P e.end)).sum = P v + P w := by
  induction l generalizing v with
  | nil =>
      simp only [edgeWalkFrom_nil] at h
      subst h
      simp [zmod2_add_self]
  | cons e es ih =>
      rcases h with ⟨hv, htail⟩
      simp only [List.map_cons, List.sum_cons]
      have htail' := ih htail
      rw [htail', hv]
      calc
        (P v + P e.end) + (P e.end + P w)
            = P v + (P e.end + P e.end) + P w := by abel
        _ = P v + 0 + P w := by rw [zmod2_add_self]
        _ = P v + P w := by rw [add_zero]

lemma closedWalk_sum_endpoints_zero {n : ℕ} {P : GridVertex n → ZMod 2}
    {l : List (GridEdge n)} (h : IsClosedEdgeWalk l) :
    (l.map (fun e => P e.start + P e.end)).sum = 0 := by
  obtain ⟨v, hv⟩ := h
  rw [edgeWalkFrom_sum_endpoints hv]
  exact zmod2_add_self (P v)

lemma rayCrossingZMod_add_vertical {n : ℕ} {i j j' : Fin (n + 1)}
    (hj' : j'.val = j.val + 1) (l : List (GridEdge n))
    (hclosed : IsClosedEdgeWalk l) :
    rayCrossingZMod l (i, j) + rayCrossingZMod l (i, j') =
      (l.map (horizontalSegmentIndicator i (j'.castSucc))).sum := by
  let P : GridVertex n → ZMod 2 := vertexLinePotential i j'
  have hsum_identity :
      rayCrossingZMod l (i, j) + rayCrossingZMod l (i, j') +
          (l.map (horizontalSegmentIndicator i j'.castSucc)).sum = 0 := by
    unfold rayCrossingZMod
    have h12 : (l.map (edgeRayCrossing (i, j))).sum +
          (l.map (edgeRayCrossing (i, j'))).sum
        = (l.map (fun e => edgeRayCrossing (i, j) e +
            edgeRayCrossing (i, j') e)).sum := by
      rw [sum_map_add]
    have h12h : (l.map (fun e => edgeRayCrossing (i, j) e +
            edgeRayCrossing (i, j') e)).sum +
          (l.map (horizontalSegmentIndicator i j'.castSucc)).sum
        = (l.map (fun e => edgeRayCrossing (i, j) e + edgeRayCrossing (i, j') e +
              horizontalSegmentIndicator i j'.castSucc e)).sum := by
      rw [sum_map_add]
    have hP := closedWalk_sum_endpoints_zero (P := P) hclosed
    have hmap : l.map (fun e => edgeRayCrossing (i, j) e +
            edgeRayCrossing (i, j') e +
          horizontalSegmentIndicator i j'.castSucc e)
        = l.map (fun e => P e.start + P e.end) := by
      apply List.map_congr_left
      intro e _
      simpa [P] using edgeRayCrossing_add_vertical (i := i) (j := j) (j' := j') hj' e
    calc
      (l.map (edgeRayCrossing (i, j))).sum + (l.map (edgeRayCrossing (i, j'))).sum +
          (l.map (horizontalSegmentIndicator i j'.castSucc)).sum
          = (l.map (fun e => edgeRayCrossing (i, j) e +
              edgeRayCrossing (i, j') e)).sum +
              (l.map (horizontalSegmentIndicator i j'.castSucc)).sum := by rw [h12]
      _ = (l.map (fun e => edgeRayCrossing (i, j) e + edgeRayCrossing (i, j') e +
              horizontalSegmentIndicator i j'.castSucc e)).sum := by rw [h12h]
      _ = (l.map (fun e => P e.start + P e.end)).sum := by rw [hmap]
      _ = 0 := hP
  exact zmod2_eq_of_add_eq_zero hsum_identity

def verticalRowIndicator {n : ℕ} (j : Fin (n + 1)) : GridEdge n → ZMod 2
  | GridEdge.north _ r => if r = j then 1 else 0
  | GridEdge.south _ r => if r = j then 1 else 0
  | _ => 0

/-- Vertex potential detecting the row line of a vertical edge. -/

def rowLinePotential {n : ℕ} (j : Fin (n + 1)) (v : GridVertex n) : ZMod 2 :=
  if j.val < v.2.val then 1 else 0

lemma verticalRowIndicator_eq_potential {n : ℕ} {j : Fin (n + 1)}
    (e : GridEdge n) :
    verticalRowIndicator j e =
      rowLinePotential j e.start + rowLinePotential j e.end := by
  cases e with
  | east k r =>
      simp only [verticalRowIndicator, rowLinePotential]
      by_cases hr : j.val < r.val
      · simp [hr, zmod2_add_self]
      · have hr' : ¬ j.val < r.val := hr
        simp [hr']
  | west k r =>
      simp only [verticalRowIndicator, rowLinePotential]
      by_cases hr : j.val < r.val
      · simp [hr, zmod2_add_self]
      · have hr' : ¬ j.val < r.val := hr
        simp [hr']
  | north k r =>
      simp only [verticalRowIndicator, rowLinePotential, 
        Fin.val_castSucc, Fin.val_succ]
      by_cases hr : r = j
      · subst r
        have h1 : j.val < j.val + 1 := by omega
        have h2 : ¬ j.val < j.val := by omega
        simp [h1]
      · have hne : r.val ≠ j.val := fun h => hr (Fin.ext h)
        by_cases hlt : j.val < r.val
        · have hlt2 : j.val < r.val + 1 := by omega
          simp [hr, hlt, hlt2, zmod2_add_self]
        · have hlt2 : ¬ j.val < r.val + 1 := by omega
          simp [hr, hlt, hlt2]
  | south k r =>
      simp only [verticalRowIndicator, rowLinePotential, 
        Fin.val_castSucc, Fin.val_succ]
      by_cases hr : r = j
      · subst r
        have h1 : j.val < j.val + 1 := by omega
        have h2 : ¬ j.val < j.val := by omega
        simp [h1]
      · have hne : r.val ≠ j.val := fun h => hr (Fin.ext h)
        by_cases hlt : j.val < r.val
        · have hlt2 : j.val < r.val + 1 := by omega
          simp [hr, hlt, hlt2, zmod2_add_self]
        · have hlt2 : ¬ j.val < r.val + 1 := by omega
          simp [hr, hlt, hlt2]

lemma totalVerticalRowWeight_zero {n : ℕ} (l : List (GridEdge n))
    (hclosed : IsClosedEdgeWalk l) (j : Fin (n + 1)) :
    (l.map (verticalRowIndicator j)).sum = 0 := by
  have hP := closedWalk_sum_endpoints_zero (P := rowLinePotential j) hclosed
  have hmap : l.map (verticalRowIndicator j) =
      l.map (fun e => rowLinePotential j e.start + rowLinePotential j e.end) := by
    apply List.map_congr_left
    intro e _
    exact verticalRowIndicator_eq_potential e
  rw [hmap, hP]

def linePotential {n : ℕ} (i : Fin (n + 1)) (r : Fin (n + 2)) (v : GridVertex n) : ZMod 2 :=
  if i.val < v.1.val ∧ v.2.val = r.val then 1 else 0

lemma edgeRayCrossing_add_bottom {n : ℕ} (i : Fin (n + 1)) (e : GridEdge n) :
    edgeRayCrossing (i, (0 : Fin (n + 1))) e +
        horizontalSegmentIndicator i (0 : Fin (n + 2)) e =
      linePotential i 0 e.start + linePotential i 0 e.end := by
  cases e with
  | east k r =>
      simp only [edgeRayCrossing, horizontalSegmentIndicator, linePotential,
        Fin.val_castSucc, Fin.val_succ]
      by_cases hr : r.val = 0
      · have hr0 : r = 0 := Fin.ext hr
        subst r
        by_cases hk : k.val = i.val
        · have hki : k = i := Fin.ext hk
          subst k
          have hlt : i.val < i.val + 1 := by omega
          have hnlt : ¬ i.val < i.val := by omega
          simp [hlt]
        · have hki : k ≠ i := fun h => hk (congrArg Fin.val h)
          by_cases hlt : i.val < k.val
          · have hlt2 : i.val < k.val + 1 := by omega
            simp [hki, hlt, hlt2, zmod2_add_self]
          · have hlt2 : ¬ i.val < k.val + 1 := by omega
            simp [hki, hlt, hlt2]
      · have hr0 : r ≠ 0 := fun h => hr (congrArg Fin.val h)
        simp [hr, hr0]
  | west k r =>
      simp only [edgeRayCrossing, horizontalSegmentIndicator, linePotential,
        Fin.val_castSucc, Fin.val_succ]
      by_cases hr : r.val = 0
      · have hr0 : r = 0 := Fin.ext hr
        subst r
        by_cases hk : k.val = i.val
        · have hki : k = i := Fin.ext hk
          subst k
          have hlt : i.val < i.val + 1 := by omega
          have hnlt : ¬ i.val < i.val := by omega
          simp [hlt]
        · have hki : k ≠ i := fun h => hk (congrArg Fin.val h)
          by_cases hlt : i.val < k.val
          · have hlt2 : i.val < k.val + 1 := by omega
            simp [hki, hlt, hlt2, zmod2_add_self]
          · have hlt2 : ¬ i.val < k.val + 1 := by omega
            simp [hki, hlt, hlt2]
      · have hr0 : r ≠ 0 := fun h => hr (congrArg Fin.val h)
        simp [hr, hr0]
  | north k r =>
      simp only [edgeRayCrossing, horizontalSegmentIndicator, linePotential,
        Fin.val_castSucc, Fin.val_succ]
      by_cases hk : i.val < k.val
      · by_cases hr : r.val = 0
        · have hr0 : r = 0 := Fin.ext hr
          subst r
          simp [hk]
        · have hr0 : r ≠ 0 := fun h => hr (congrArg Fin.val h)
          have h1 : r.val + 1 ≠ 0 := by omega
          simp [hk, hr, hr0]
      · simp [hk]
  | south k r =>
      simp only [edgeRayCrossing, horizontalSegmentIndicator, linePotential,
        Fin.val_castSucc, Fin.val_succ]
      by_cases hk : i.val < k.val
      · by_cases hr : r.val = 0
        · have hr0 : r = 0 := Fin.ext hr
          subst r
          simp [hk]
        · have hr0 : r ≠ 0 := fun h => hr (congrArg Fin.val h)
          have h1 : r.val + 1 ≠ 0 := by omega
          simp [hk, hr, hr0]
      · simp [hk]

lemma edgeRayCrossing_add_top {n : ℕ} (i : Fin (n + 1)) (e : GridEdge n) :
    edgeRayCrossing (i, Fin.last n) e +
        horizontalSegmentIndicator i (Fin.last (n + 1)) e =
      linePotential i (Fin.last (n + 1)) e.start +
        linePotential i (Fin.last (n + 1)) e.end := by
  cases e with
  | east k r =>
      simp only [edgeRayCrossing, horizontalSegmentIndicator, linePotential,
        Fin.val_castSucc, Fin.val_succ,
        Fin.val_last]
      by_cases hr : r = Fin.last (n + 1)
      · subst r
        by_cases hk : k.val = i.val
        · have hki : k = i := Fin.ext hk
          subst k
          have hlt : i.val < i.val + 1 := by omega
          have hnlt : ¬ i.val < i.val := by omega
          simp [hlt]
        · have hki : k ≠ i := fun h => hk (congrArg Fin.val h)
          by_cases hlt : i.val < k.val
          · have hlt2 : i.val < k.val + 1 := by omega
            simp [hki, hlt, hlt2, zmod2_add_self]
          · have hlt2 : ¬ i.val < k.val + 1 := by omega
            simp [hki, hlt, hlt2]
      · have hrne : ¬ r.val = n + 1 := fun h => hr (Fin.ext h)
        simp [hr, hrne]
  | west k r =>
      simp only [edgeRayCrossing, horizontalSegmentIndicator, linePotential,
        Fin.val_castSucc, Fin.val_succ,
        Fin.val_last]
      by_cases hr : r = Fin.last (n + 1)
      · subst r
        by_cases hk : k.val = i.val
        · have hki : k = i := Fin.ext hk
          subst k
          have hlt : i.val < i.val + 1 := by omega
          have hnlt : ¬ i.val < i.val := by omega
          simp [hlt]
        · have hki : k ≠ i := fun h => hk (congrArg Fin.val h)
          by_cases hlt : i.val < k.val
          · have hlt2 : i.val < k.val + 1 := by omega
            simp [hki, hlt, hlt2, zmod2_add_self]
          · have hlt2 : ¬ i.val < k.val + 1 := by omega
            simp [hki, hlt, hlt2]
      · have hrne : ¬ r.val = n + 1 := fun h => hr (Fin.ext h)
        simp [hr, hrne]
  | north k r =>
      simp only [edgeRayCrossing, horizontalSegmentIndicator, linePotential,
        Fin.val_castSucc, Fin.val_succ,
        Fin.val_last]
      by_cases hk : i.val < k.val
      · by_cases hr : r = Fin.last n
        · subst r
          have h1 : n + 1 = n + 1 := rfl
          simp [hk]
        · have hrne : ¬ r.val = n := fun h => hr (Fin.ext h)
          have h2 : r.val + 1 ≠ n + 1 := by omega
          have h3 : r.val ≠ n + 1 := by have := r.isLt; omega
          simp [hk, hr, hrne, h3]
      · simp [hk]
  | south k r =>
      simp only [edgeRayCrossing, horizontalSegmentIndicator, linePotential,
        Fin.val_castSucc, Fin.val_succ,
        Fin.val_last]
      by_cases hk : i.val < k.val
      · by_cases hr : r = Fin.last n
        · subst r
          simp [hk]
        · have hrne : ¬ r.val = n := fun h => hr (Fin.ext h)
          have h2 : r.val + 1 ≠ n + 1 := by omega
          have h3 : r.val ≠ n + 1 := by have := r.isLt; omega
          simp [hk, hr, hrne, h3]
      · simp [hk]

lemma rayCrossingZMod_add_segment_eq_zero {n : ℕ} {l : List (GridEdge n)}
    (hclosed : IsClosedEdgeWalk l) (c : GridCell n)
    (fseg : GridEdge n → ZMod 2) (P : GridVertex n → ZMod 2)
    (hpt : ∀ e : GridEdge n, edgeRayCrossing c e + fseg e = P e.start + P e.end) :
    rayCrossingZMod l c + (l.map fseg).sum = 0 := by
  unfold rayCrossingZMod
  have hsum : (l.map (edgeRayCrossing c)).sum + (l.map fseg).sum =
      (l.map (fun e => P e.start + P e.end)).sum := by
    calc
      (l.map (edgeRayCrossing c)).sum + (l.map fseg).sum
          = (l.map (fun e => edgeRayCrossing c e + fseg e)).sum := by
            rw [sum_map_add]
      _ = (l.map (fun e => P e.start + P e.end)).sum := by
            congr 1
            apply List.map_congr_left
            intro e _
            exact hpt e
  rw [hsum, closedWalk_sum_endpoints_zero (P := P) hclosed]

lemma rayCrossingZMod_bottom {n : ℕ} (l : List (GridEdge n))
    (hclosed : IsClosedEdgeWalk l) (i : Fin (n + 1)) :
    rayCrossingZMod l (i, 0) =
      (l.map (horizontalSegmentIndicator i (0 : Fin (n + 2)))).sum := by
  have h := rayCrossingZMod_add_segment_eq_zero hclosed (i, 0)
    (horizontalSegmentIndicator i (0 : Fin (n + 2))) (linePotential i 0)
    (fun e => edgeRayCrossing_add_bottom i e)
  exact zmod2_eq_of_add_eq_zero h

lemma rayCrossingZMod_top {n : ℕ} (l : List (GridEdge n))
    (hclosed : IsClosedEdgeWalk l) (i : Fin (n + 1)) :
    rayCrossingZMod l (i, Fin.last n) =
      (l.map (horizontalSegmentIndicator i (Fin.last (n + 1)))).sum := by
  have h := rayCrossingZMod_add_segment_eq_zero hclosed (i, Fin.last n)
    (horizontalSegmentIndicator i (Fin.last (n + 1))) (linePotential i (Fin.last (n + 1)))
    (fun e => edgeRayCrossing_add_top i e)
  exact zmod2_eq_of_add_eq_zero h

lemma edgeRayCrossing_add_left {n : ℕ} {j : Fin (n + 1)} (e : GridEdge n) :
    edgeRayCrossing (0, j) e + verticalSegmentIndicator (0 : Fin (n + 2)) j e =
      verticalRowIndicator j e := by
  cases e with
  | east k r => simp [edgeRayCrossing, verticalSegmentIndicator, verticalRowIndicator]
  | west k r => simp [edgeRayCrossing, verticalSegmentIndicator, verticalRowIndicator]
  | north k r =>
      simp only [edgeRayCrossing, verticalSegmentIndicator, verticalRowIndicator,
        Fin.val_zero]
      by_cases hr : r = j
      · subst r
        by_cases hk : k = 0
        · subst hk
          simp []
        · have hkval : 0 < k.val := by
            have := k.isLt
            by_contra hc
            apply hk
            apply Fin.ext
            simp only [Fin.val_zero]
            omega
          simp [hk, hkval]
      · simp [hr]
  | south k r =>
      simp only [edgeRayCrossing, verticalSegmentIndicator, verticalRowIndicator,
        Fin.val_zero]
      by_cases hr : r = j
      · subst r
        by_cases hk : k = 0
        · subst hk
          simp []
        · have hkval : 0 < k.val := by
            have := k.isLt
            by_contra hc
            apply hk
            apply Fin.ext
            simp only [Fin.val_zero]
            omega
          simp [hk, hkval]
      · simp [hr]

lemma rayCrossingZMod_left {n : ℕ} (l : List (GridEdge n))
    (hclosed : IsClosedEdgeWalk l) (j : Fin (n + 1)) :
    rayCrossingZMod l (0, j) =
      (l.map (verticalSegmentIndicator (0 : Fin (n + 2)) j)).sum := by
  unfold rayCrossingZMod
  have hsum : (l.map (edgeRayCrossing (0, j))).sum +
        (l.map (verticalSegmentIndicator (0 : Fin (n + 2)) j)).sum =
      (l.map (verticalRowIndicator j)).sum := by
    calc
      (l.map (edgeRayCrossing (0, j))).sum +
          (l.map (verticalSegmentIndicator (0 : Fin (n + 2)) j)).sum
          = (l.map (fun e => edgeRayCrossing (0, j) e +
              verticalSegmentIndicator (0 : Fin (n + 2)) j e)).sum := by
            rw [sum_map_add]
      _ = (l.map (verticalRowIndicator j)).sum := by
            congr 1
            apply List.map_congr_left
            intro e _
            exact edgeRayCrossing_add_left e
  have hzero := totalVerticalRowWeight_zero l hclosed j
  rw [hzero] at hsum
  exact zmod2_eq_of_add_eq_zero hsum

lemma edgeRayCrossing_right {n : ℕ} {j : Fin (n + 1)} (e : GridEdge n) :
    edgeRayCrossing (Fin.last n, j) e =
      verticalSegmentIndicator (Fin.last (n + 1)) j e := by
  cases e with
  | east k r => simp [edgeRayCrossing, verticalSegmentIndicator]
  | west k r => simp [edgeRayCrossing, verticalSegmentIndicator]
  | north k r =>
      simp only [edgeRayCrossing, verticalSegmentIndicator, Fin.val_last]
      by_cases hr : r = j
      · subst r
        by_cases hk : k = Fin.last (n + 1)
        · subst hk
          simp [Fin.val_last]
        · have hklt : ¬ n < k.val := by
            intro hgt
            apply hk
            apply Fin.ext
            have := k.isLt
            simp only [Fin.val_last]
            omega
          simp [hk, hklt]
      · simp [hr]
  | south k r =>
      simp only [edgeRayCrossing, verticalSegmentIndicator, Fin.val_last]
      by_cases hr : r = j
      · subst r
        by_cases hk : k = Fin.last (n + 1)
        · subst hk
          simp [Fin.val_last]
        · have hklt : ¬ n < k.val := by
            intro hgt
            apply hk
            apply Fin.ext
            have := k.isLt
            simp only [Fin.val_last]
            omega
          simp [hk, hklt]
      · simp [hr]

lemma rayCrossingZMod_right {n : ℕ} (l : List (GridEdge n))
    (j : Fin (n + 1)) :
    rayCrossingZMod l (Fin.last n, j) =
      (l.map (verticalSegmentIndicator (Fin.last (n + 1)) j)).sum := by
  unfold rayCrossingZMod
  congr 1
  apply List.map_congr_left
  intro e _
  exact edgeRayCrossing_right e

def leftCell {n : ℕ} : GridEdge n → Option (GridCell n)
  | GridEdge.east i j =>
      if h : j.val < n + 1 then some (i, ⟨j.val, h⟩) else none
  | GridEdge.north i j =>
      if h : 0 < i.val then some (⟨i.val - 1, by omega⟩, j) else none
  | GridEdge.west i j =>
      if h : 0 < j.val then some (i, ⟨j.val - 1, by omega⟩) else none
  | GridEdge.south i j =>
      if h : i.val < n + 1 then some (⟨i.val, h⟩, j) else none

/-- The cell on the right of an oriented grid edge. -/

def rightCell {n : ℕ} (e : GridEdge n) : Option (GridCell n) :=
  leftCell e.reverse

lemma mem_badEdges_iff_leftCell_mem {n : ℕ} {B : Finset (GridCell n)}
    (e : GridEdge n) :
    e ∈ badEdges n B ↔ ∃ c, leftCell e = some c ∧ c ∈ B := by
  cases e with
  | east i j =>
      rw [east_mem_badEdges_iff, exists_castPred_iff (P := fun r => (i, r) ∈ B)]
      by_cases h : j.val < n + 1
      · rw [dite_eq_left h]
        have hcell : leftCell (GridEdge.east i j) = some (i, ⟨j.val, h⟩) := by
          simp [leftCell, h]
        simp [hcell]
      · rw [dite_eq_right h]
        have hcell : leftCell (GridEdge.east i j) = none := by simp [leftCell, h]
        simp [hcell]
  | north i j =>
      rw [north_mem_badEdges_iff, exists_pred_iff (P := fun r => (r, j) ∈ B)]
      by_cases h : 0 < i.val
      · rw [dite_eq_left h]
        have hcell : leftCell (GridEdge.north i j) =
            some (⟨i.val - 1, by omega⟩, j) := by simp [leftCell, h]
        simp [hcell]
      · rw [dite_eq_right h]
        have hcell : leftCell (GridEdge.north i j) = none := by simp [leftCell, h]
        simp [hcell]
  | west i j =>
      rw [west_mem_badEdges_iff, exists_pred_iff (P := fun r => (i, r) ∈ B)]
      by_cases h : 0 < j.val
      · rw [dite_eq_left h]
        have hcell : leftCell (GridEdge.west i j) =
            some (i, ⟨j.val - 1, by omega⟩) := by simp [leftCell, h]
        simp [hcell]
      · rw [dite_eq_right h]
        have hcell : leftCell (GridEdge.west i j) = none := by simp [leftCell, h]
        simp [hcell]
  | south i j =>
      rw [south_mem_badEdges_iff, exists_castPred_iff (P := fun r => (r, j) ∈ B)]
      by_cases h : i.val < n + 1
      · rw [dite_eq_left h]
        have hcell : leftCell (GridEdge.south i j) = some (⟨i.val, h⟩, j) := by
          simp [leftCell, h]
        simp [hcell]
      · rw [dite_eq_right h]
        have hcell : leftCell (GridEdge.south i j) = none := by simp [leftCell, h]
        simp [hcell]

/-- The ray-crossing parity of the optional left/right cell of an edge. -/

def optParity {n : ℕ} (l : List (GridEdge n)) : Option (GridCell n) → ZMod 2
  | none => 0
  | some c => rayCrossingZMod l c

/-- The ray-crossing parity of a cell with respect to a list of oriented edges. -/
def rayCrossingParity {n : ℕ} (l : List (GridEdge n)) (c : GridCell n) : Bool :=
  decide (rayCrossingZMod l c = 1)

def rayCrossingInterior {n : ℕ} (l : List (GridEdge n)) : Finset (GridCell n) :=
  Finset.univ.filter (fun c : GridCell n => rayCrossingZMod l c = 1)

lemma exists_mem_rayCrossingInterior_iff {n : ℕ} (l : List (GridEdge n))
    (o : Option (GridCell n)) :
    (∃ c, o = some c ∧ c ∈ rayCrossingInterior l) ↔ optParity l o = 1 := by
  cases o with
  | none => simp [optParity]
  | some c => simp [optParity, rayCrossingInterior]

lemma not_exists_mem_rayCrossingInterior_iff {n : ℕ} (l : List (GridEdge n))
    (o : Option (GridCell n)) :
    (¬ ∃ c, o = some c ∧ c ∈ rayCrossingInterior l) ↔ optParity l o = 0 := by
  have hiff := exists_mem_rayCrossingInterior_iff l o
  by_cases h : ∃ c, o = some c ∧ c ∈ rayCrossingInterior l
  · have h1 : optParity l o = 1 := hiff.mp h
    constructor
    · intro hn; exact absurd h hn
    · intro h0; rw [h1] at h0; exact absurd h0 (by decide)
  · have hzero : optParity l o = 0 := by
      rcases zmod2_eq_zero_or_one (optParity l o) with h0 | h1
      · exact h0
      · exact absurd (hiff.mpr h1) h
    constructor
    · intro _; exact hzero
    · intro _; exact h

lemma mem_badBoundaryEdges_rayCrossingInterior_iff {n : ℕ} (l : List (GridEdge n))
    (e : GridEdge n) :
    e ∈ badBoundaryEdges n (rayCrossingInterior l) ↔
      optParity l (leftCell e) = 1 ∧ optParity l (rightCell e) = 0 := by
  rw [badBoundaryEdges, Finset.mem_filter]
  have hL := mem_badEdges_iff_leftCell_mem (B := rayCrossingInterior l) e
  have hR : e.reverse ∈ badEdges n (rayCrossingInterior l) ↔
      ∃ c, rightCell e = some c ∧ c ∈ rayCrossingInterior l :=
    mem_badEdges_iff_leftCell_mem (B := rayCrossingInterior l) e.reverse
  rw [hL, hR]
  exact and_congr (exists_mem_rayCrossingInterior_iff l (leftCell e))
    (not_exists_mem_rayCrossingInterior_iff l (rightCell e))

def segmentWeight {n : ℕ} (l : List (GridEdge n)) : GridEdge n → ZMod 2
  | GridEdge.east i j => (l.map (horizontalSegmentIndicator i j)).sum
  | GridEdge.north k r => (l.map (verticalSegmentIndicator k r)).sum
  | GridEdge.west i j => (l.map (horizontalSegmentIndicator i j)).sum
  | GridEdge.south k r => (l.map (verticalSegmentIndicator k r)).sum

lemma optParity_east_sum {n : ℕ} (l : List (GridEdge n))
    (hclosed : IsClosedEdgeWalk l) {i : Fin (n + 1)} {j : Fin (n + 2)} :
    optParity l (leftCell (GridEdge.east i j)) +
        optParity l (rightCell (GridEdge.east i j)) =
      (l.map (horizontalSegmentIndicator i j)).sum := by
  by_cases hj0 : j.val = 0
  · have hj : j = 0 := Fin.ext hj0
    subst j
    have hcellL : leftCell (GridEdge.east i 0) =
        some (i, (0 : Fin (n + 1))) := by
      apply congrArg (fun r => some (i, r))
      apply Fin.ext
      rfl
    have hcellR : rightCell (GridEdge.east i 0) = none := by
      simp [rightCell, leftCell]
    rw [hcellL, hcellR]
    simpa [optParity] using rayCrossingZMod_bottom l hclosed i
  · by_cases htop : j = Fin.last (n + 1)
    · subst j
      have hcellL : leftCell (GridEdge.east i (Fin.last (n + 1))) = none := by
        simp [leftCell]
      have hcellR : rightCell (GridEdge.east i (Fin.last (n + 1))) =
          some (i, Fin.last n) := by
        simp [rightCell, leftCell, Fin.val_last, Fin.ext_iff]
      rw [hcellL, hcellR]
      simpa [optParity] using rayCrossingZMod_top l hclosed i
    · have hjnlast : j.val < n + 1 := by
        have hjlt := j.isLt
        by_contra hc
        apply htop
        apply Fin.ext
        simp only [Fin.val_last]
        omega
      have hjpos : 0 < j.val := by
        omega
      let lower : Fin (n + 1) := ⟨j.val - 1, by omega⟩
      let upper : Fin (n + 1) := ⟨j.val, hjnlast⟩
      have hcellL : leftCell (GridEdge.east i j) = some (i, upper) := by
        simp [leftCell, upper, hjnlast]
      have hcellR : rightCell (GridEdge.east i j) = some (i, lower) := by
        simp [rightCell, leftCell, lower, hjpos]
      rw [hcellL, hcellR]
      simp only [optParity]
      have hup : upper.val = lower.val + 1 := by
        dsimp [upper, lower]
        omega
      have htoggle := rayCrossingZMod_add_vertical (i := i) (j := lower) (j' := upper) hup l hclosed
      have hcomm : rayCrossingZMod l (i, upper) + rayCrossingZMod l (i, lower) =
          rayCrossingZMod l (i, lower) + rayCrossingZMod l (i, upper) := add_comm _ _
      rw [hcomm, htoggle]
      have hcast : upper.castSucc = j := by
        apply Fin.ext
        simp [upper]
      rw [hcast]

lemma optParity_west_sum {n : ℕ} (l : List (GridEdge n))
    (hclosed : IsClosedEdgeWalk l) {i : Fin (n + 1)} {j : Fin (n + 2)} :
    optParity l (leftCell (GridEdge.west i j)) +
        optParity l (rightCell (GridEdge.west i j)) =
      (l.map (horizontalSegmentIndicator i j)).sum := by
  by_cases hj0 : j.val = 0
  · have hj : j = 0 := Fin.ext hj0
    subst j
    have hcellL : leftCell (GridEdge.west i 0) = none := by
      simp [leftCell]
    have hcellR : rightCell (GridEdge.west i 0) = some (i, (0 : Fin (n + 1))) := by
      apply congrArg (fun r => some (i, r))
      apply Fin.ext
      rfl
    rw [hcellL, hcellR]
    simpa [optParity] using rayCrossingZMod_bottom l hclosed i
  · by_cases htop : j = Fin.last (n + 1)
    · subst j
      have hcellL : leftCell (GridEdge.west i (Fin.last (n + 1))) =
          some (i, Fin.last n) := by
        simp [leftCell, Fin.val_last, Fin.ext_iff]
      have hcellR : rightCell (GridEdge.west i (Fin.last (n + 1))) = none := by
        simp [rightCell, leftCell]
      rw [hcellL, hcellR]
      simpa [optParity] using rayCrossingZMod_top l hclosed i
    · have hjnlast : j.val < n + 1 := by
        have hjlt := j.isLt
        by_contra hc
        apply htop
        apply Fin.ext
        simp only [Fin.val_last]
        omega
      have hjpos : 0 < j.val := by omega
      let lower : Fin (n + 1) := ⟨j.val - 1, by omega⟩
      let upper : Fin (n + 1) := ⟨j.val, hjnlast⟩
      have hcellL : leftCell (GridEdge.west i j) = some (i, lower) := by
        simp [leftCell, lower, hjpos]
      have hcellR : rightCell (GridEdge.west i j) = some (i, upper) := by
        simp [rightCell, leftCell, upper, hjnlast]
      rw [hcellL, hcellR]
      simp only [optParity]
      have hup : upper.val = lower.val + 1 := by
        dsimp [upper, lower]
        omega
      have htoggle := rayCrossingZMod_add_vertical (i := i) (j := lower) (j' := upper) hup l hclosed
      rw [htoggle]
      have hcast : upper.castSucc = j := by
        apply Fin.ext
        simp [upper]

      rw [hcast]

lemma optParity_north_sum {n : ℕ} (l : List (GridEdge n))
    (hclosed : IsClosedEdgeWalk l) {k : Fin (n + 2)} {r : Fin (n + 1)} :
    optParity l (leftCell (GridEdge.north k r)) +
        optParity l (rightCell (GridEdge.north k r)) =
      (l.map (verticalSegmentIndicator k r)).sum := by
  by_cases hk0 : k.val = 0
  · have hk : k = 0 := Fin.ext hk0
    subst k
    have hcellL : leftCell (GridEdge.north 0 r) = none := by
      simp [leftCell]
    have hcellR : rightCell (GridEdge.north 0 r) = some ((0 : Fin (n + 1)), r) := by
      apply congrArg (fun c => some (c, r))
      apply Fin.ext
      rfl
    rw [hcellL, hcellR]
    simpa [optParity] using rayCrossingZMod_left l hclosed r
  · by_cases htop : k = Fin.last (n + 1)
    · subst k
      have hcellL : leftCell (GridEdge.north (Fin.last (n + 1)) r) =
          some (Fin.last n, r) := by
        simp [leftCell, Fin.val_last, Fin.ext_iff]
      have hcellR : rightCell (GridEdge.north (Fin.last (n + 1)) r) = none := by
        simp [rightCell, leftCell]
      rw [hcellL, hcellR]
      simpa [optParity] using rayCrossingZMod_right l r
    · have hknlast : k.val < n + 1 := by
        have hklt := k.isLt
        by_contra hc
        apply htop
        apply Fin.ext
        simp only [Fin.val_last]
        omega
      have hkpos : 0 < k.val := by omega
      let lower : Fin (n + 1) := ⟨k.val - 1, by omega⟩
      let upper : Fin (n + 1) := ⟨k.val, hknlast⟩
      have hcellL : leftCell (GridEdge.north k r) = some (lower, r) := by
        simp [leftCell, lower, hkpos]
      have hcellR : rightCell (GridEdge.north k r) = some (upper, r) := by
        simp [rightCell, leftCell, upper, hknlast]
      rw [hcellL, hcellR]
      simp only [optParity]
      have hup : upper.val = lower.val + 1 := by
        dsimp [upper, lower]
        omega
      have htoggle := rayCrossingZMod_add_horizontal (i := lower) (i' := upper)
        (j := r) hup l
      rw [htoggle]
      have hcast : upper.castSucc = k := by
        apply Fin.ext
        simp [upper]

      rw [hcast]

lemma optParity_south_sum {n : ℕ} (l : List (GridEdge n))
    (hclosed : IsClosedEdgeWalk l) {k : Fin (n + 2)} {r : Fin (n + 1)} :
    optParity l (leftCell (GridEdge.south k r)) +
        optParity l (rightCell (GridEdge.south k r)) =
      (l.map (verticalSegmentIndicator k r)).sum := by
  by_cases hk0 : k.val = 0
  · have hk : k = 0 := Fin.ext hk0
    subst k
    have hcellL : leftCell (GridEdge.south 0 r) = some ((0 : Fin (n + 1)), r) := by
      apply congrArg (fun c => some (c, r))
      apply Fin.ext
      rfl
    have hcellR : rightCell (GridEdge.south 0 r) = none := by
      simp [rightCell, leftCell]
    rw [hcellL, hcellR]
    simpa [optParity] using rayCrossingZMod_left l hclosed r
  · by_cases htop : k = Fin.last (n + 1)
    · subst k
      have hcellL : leftCell (GridEdge.south (Fin.last (n + 1)) r) = none := by
        simp [leftCell]
      have hcellR : rightCell (GridEdge.south (Fin.last (n + 1)) r) =
          some (Fin.last n, r) := by
        simp [rightCell, leftCell, Fin.val_last, Fin.ext_iff]
      rw [hcellL, hcellR]
      simpa [optParity] using rayCrossingZMod_right l r
    · have hknlast : k.val < n + 1 := by
        have hklt := k.isLt
        by_contra hc
        apply htop
        apply Fin.ext
        simp only [Fin.val_last]
        omega
      have hkpos : 0 < k.val := by omega
      let lower : Fin (n + 1) := ⟨k.val - 1, by omega⟩
      let upper : Fin (n + 1) := ⟨k.val, hknlast⟩
      have hcellL : leftCell (GridEdge.south k r) = some (upper, r) := by
        simp [leftCell, upper, hknlast]
      have hcellR : rightCell (GridEdge.south k r) = some (lower, r) := by
        simp [rightCell, leftCell, lower, hkpos]
      rw [hcellL, hcellR]
      simp only [optParity]
      have hup : upper.val = lower.val + 1 := by
        dsimp [upper, lower]
        omega
      have htoggle := rayCrossingZMod_add_horizontal (i := lower) (i' := upper)
        (j := r) hup l
      have hcomm : rayCrossingZMod l (upper, r) + rayCrossingZMod l (lower, r) =
          rayCrossingZMod l (lower, r) + rayCrossingZMod l (upper, r) := add_comm _ _
      rw [hcomm, htoggle]
      have hcast : upper.castSucc = k := by
        apply Fin.ext
        simp [upper]

      rw [hcast]

lemma sum_pair_indicator {n : ℕ} {l : List (GridEdge n)}
    {f : GridEdge n → ZMod 2} {a b : GridEdge n}
    (hf : ∀ x : GridEdge n, f x = if x = a ∨ x = b then (1 : ZMod 2) else 0)
    (hab : b = a.reverse)
    (hnodup : l.Nodup) (hrev : ∀ x ∈ l, x.reverse ∉ l) :
    (l.map f).sum =
      (if a ∈ l then (1 : ZMod 2) else 0) +
        (if b ∈ l then (1 : ZMod 2) else 0) := by
  have hne_ab : a ≠ b := by
    intro h
    have h' : a = a.reverse := h.trans hab
    exact (GridEdge.reverse_ne_self a) h'.symm
  have hne_ba : b ≠ a := hne_ab.symm
  induction l with
  | nil => simp
  | cons e es ih =>
      rcases List.nodup_cons.mp hnodup with ⟨he_not_es, hes_nodup⟩
      have hrev_es : ∀ x ∈ es, x.reverse ∉ es := by
        intro x hx hxr
        exact hrev x (by simp [hx]) (by simp [hxr])
      have ih' := ih hes_nodup hrev_es
      have hrev_e : e.reverse ∉ e :: es := hrev e (by simp)
      by_cases hea : e = a
      · subst e
        have hbes : b ∉ es := by
          intro hb
          have hmem : a.reverse ∈ a :: es := by
            rw [← hab]
            exact by simp [hb]
          exact hrev_e hmem
        have hnotmem : b ∉ a :: es := by
          intro hb
          rcases List.mem_cons.mp hb with h | h
          · exact hne_ba h
          · exact hbes h
        have hfa : f a = 1 := by simp [hf]
        have hrest : (es.map f).sum = 0 := by
          rw [ih']
          simp [he_not_es, hbes]
        simp only [List.map_cons, List.sum_cons, hfa, hrest]
        simp [hnotmem]
      · by_cases heb : e = b
        · subst e
          have hbarev : b.reverse = a := by
            rw [hab]
            simp
          have haes : a ∉ es := by
            intro ha
            have hmem : b.reverse ∈ b :: es := by
              rw [hbarev]
              exact by simp [ha]
            exact hrev_e hmem
          have hnotmem : a ∉ b :: es := by
            intro ha
            rcases List.mem_cons.mp ha with h | h
            · exact hne_ab h
            · exact haes h
          have hfb : f b = 1 := by simp [hf]
          have hrest : (es.map f).sum = 0 := by
            rw [ih']
            simp [haes, he_not_es]
          simp only [List.map_cons, List.sum_cons, hfb, hrest]
          simp [hnotmem]
        · have hfe : f e = 0 := by simp [hf, hea, heb]
          have hea' : a ≠ e := fun h => hea h.symm
          have heb' : b ≠ e := fun h => heb h.symm
          have ha_mem : a ∈ e :: es ↔ a ∈ es := by simp [hea']
          have hb_mem : b ∈ e :: es ↔ b ∈ es := by simp [heb']
          simp only [List.map_cons, List.sum_cons, hfe, zero_add, ih']
          simp [ha_mem, hb_mem]

lemma segmentWeight_eq_pair_sum {n : ℕ} {l : List (GridEdge n)}
    (hnodup : l.Nodup) (hrev : ∀ x ∈ l, x.reverse ∉ l) (e : GridEdge n) :
    segmentWeight l e =
      (if e ∈ l then (1 : ZMod 2) else 0) +
        (if e.reverse ∈ l then (1 : ZMod 2) else 0) := by
  cases e with
  | east i j =>
      have hf : ∀ x : GridEdge n, horizontalSegmentIndicator i j x =
          if x = GridEdge.east i j ∨ x = GridEdge.west i j then (1 : ZMod 2) else 0 := by
        intro x
        cases x <;> simp [horizontalSegmentIndicator]
      have h := sum_pair_indicator (l := l) (f := horizontalSegmentIndicator i j)
        (a := GridEdge.east i j) (b := GridEdge.west i j) hf rfl hnodup hrev
      simpa [segmentWeight] using h
  | north k r =>
      have hf : ∀ x : GridEdge n, verticalSegmentIndicator k r x =
          if x = GridEdge.north k r ∨ x = GridEdge.south k r then (1 : ZMod 2) else 0 := by
        intro x
        cases x <;> simp [verticalSegmentIndicator]
      have h := sum_pair_indicator (l := l) (f := verticalSegmentIndicator k r)
        (a := GridEdge.north k r) (b := GridEdge.south k r) hf rfl hnodup hrev
      simpa [segmentWeight] using h
  | west i j =>
      have hf : ∀ x : GridEdge n, horizontalSegmentIndicator i j x =
          if x = GridEdge.west i j ∨ x = GridEdge.east i j then (1 : ZMod 2) else 0 := by
        intro x
        cases x <;> simp [horizontalSegmentIndicator]
      have h := sum_pair_indicator (l := l) (f := horizontalSegmentIndicator i j)
        (a := GridEdge.west i j) (b := GridEdge.east i j) hf rfl hnodup hrev
      simpa [segmentWeight] using h
  | south k r =>
      have hf : ∀ x : GridEdge n, verticalSegmentIndicator k r x =
          if x = GridEdge.south k r ∨ x = GridEdge.north k r then (1 : ZMod 2) else 0 := by
        intro x
        cases x <;> simp [verticalSegmentIndicator]
      have h := sum_pair_indicator (l := l) (f := verticalSegmentIndicator k r)
        (a := GridEdge.south k r) (b := GridEdge.north k r) hf rfl hnodup hrev
      simpa [segmentWeight] using h

lemma segmentWeight_of_mem {n : ℕ} {l : List (GridEdge n)}
    (hnodup : l.Nodup) (hrev : ∀ x ∈ l, x.reverse ∉ l)
    {e : GridEdge n} (he : e ∈ l) : segmentWeight l e = 1 := by
  rw [segmentWeight_eq_pair_sum hnodup hrev e, ite_eq_left he]
  have hnot : e.reverse ∉ l := hrev e he
  rw [ite_eq_right hnot, add_zero]

lemma segmentWeight_eq_zero_of_not_mem {n : ℕ} {l : List (GridEdge n)}
    (hnodup : l.Nodup) (hrev : ∀ x ∈ l, x.reverse ∉ l)
    {e : GridEdge n} (he : e ∉ l) (her : e.reverse ∉ l) :
    segmentWeight l e = 0 := by
  rw [segmentWeight_eq_pair_sum hnodup hrev e, ite_eq_right he, ite_eq_right her, add_zero]

lemma segmentWeight_reverse {n : ℕ} (l : List (GridEdge n)) (e : GridEdge n) :
    segmentWeight l e.reverse = segmentWeight l e := by
  cases e <;> rfl

lemma edgeWalkFrom_vertices {n : ℕ} {a b : GridVertex n} {l : List (GridEdge n)}
    (h : EdgeWalkFrom a l b) :
    a :: l.map GridEdge.end = l.map GridEdge.start ++ [b] := by
  induction l generalizing a with
  | nil =>
      simp only [edgeWalkFrom_nil] at h
      subst h
      simp
  | cons e es ih =>
      rcases h with ⟨hstart, htail⟩
      have htail' := ih htail
      have hstart' : e.start = a := hstart
      calc
        a :: (e :: es).map GridEdge.end
            = e.start :: (e.end :: es.map GridEdge.end) := by simp [hstart']
        _ = e.start :: (es.map GridEdge.start ++ [b]) := by rw [htail']
        _ = (e :: es).map GridEdge.start ++ [b] := by simp []

lemma closedWalk_end_perm_start {n : ℕ} {l : List (GridEdge n)}
    (hclosed : IsClosedEdgeWalk l) :
    (l.map GridEdge.end).Perm (l.map GridEdge.start) := by
  rcases hclosed with ⟨v, hv⟩
  cases l with
  | nil => simp
  | cons e rest =>
      have hstart : e.start = v := hv.1
      have htail : EdgeWalkFrom e.end rest v := hv.2
      have hverts := edgeWalkFrom_vertices (a := v) (b := v) hv
      have hlist2 : v :: (e.end :: rest.map GridEdge.end) =
          v :: (rest.map GridEdge.start ++ [v]) := by
        simpa [hstart, List.append_assoc] using hverts
      have htail_eq : e.end :: rest.map GridEdge.end =
          rest.map GridEdge.start ++ [v] := by
        simpa using congrArg List.tail hlist2
      have hrot : (rest.map GridEdge.start ++ [v]).Perm
          (v :: rest.map GridEdge.start) :=
        List.perm_append_comm
      have hperm2 : (rest.map GridEdge.start ++ [v]).Perm
          (e.start :: rest.map GridEdge.start) := by
        rw [hstart]
        exact hrot
      rw [show (e :: rest).map GridEdge.end =
        e.end :: rest.map GridEdge.end from rfl]
      exact (List.Perm.of_eq htail_eq).trans hperm2

lemma nodup_end_of_closedWalk {n : ℕ} {l : List (GridEdge n)}
    (hclosed : IsClosedEdgeWalk l) (hstart : (l.map GridEdge.start).Nodup) :
    (l.map GridEdge.end).Nodup :=
  (closedWalk_end_perm_start hclosed).symm.nodup hstart

lemma eq_of_mem_of_start_eq {n : ℕ} {l : List (GridEdge n)}
    (hstart : (l.map GridEdge.start).Nodup) {f g : GridEdge n}
    (hf : f ∈ l) (hg : g ∈ l) (h : f.start = g.start) : f = g := by
  have hnodup_l : l.Nodup := List.Nodup.of_map GridEdge.start hstart
  exact (List.nodup_map_iff_inj_on hnodup_l).mp hstart f hf g hg h

lemma eq_of_mem_of_end_eq {n : ℕ} {l : List (GridEdge n)}
    (hend : (l.map GridEdge.end).Nodup) {f g : GridEdge n}
    (hf : f ∈ l) (hg : g ∈ l) (h : f.end = g.end) : f = g := by
  have hnodup_l : l.Nodup := List.Nodup.of_map GridEdge.end hend
  exact (List.nodup_map_iff_inj_on hnodup_l).mp hend f hf g hg h

lemma zmod2_sum_eq_one_cases {a b : ZMod 2} (h : a + b = 1) :
    (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  rcases zmod2_eq_zero_or_one a with ha | ha <;>
    rcases zmod2_eq_zero_or_one b with hb | hb <;> simp_all

lemma optParity_left_add_right {n : ℕ} (l : List (GridEdge n))
    (hclosed : IsClosedEdgeWalk l) (e : GridEdge n) :
    optParity l (leftCell e) + optParity l (rightCell e) = segmentWeight l e := by
  cases e with
  | east i j => exact optParity_east_sum l hclosed
  | north k r => exact optParity_north_sum l hclosed
  | west i j => exact optParity_west_sum l hclosed
  | south k r => exact optParity_south_sum l hclosed

lemma segmentWeight_eq_one_of_mem_badBoundary {n : ℕ} {l : List (GridEdge n)}
    (hclosed : IsClosedEdgeWalk l) {e : GridEdge n}
    (he : e ∈ badBoundaryEdges n (rayCrossingInterior l)) : segmentWeight l e = 1 := by
  have h := optParity_left_add_right l hclosed e
  have hb := (mem_badBoundaryEdges_rayCrossingInterior_iff l e).mp he
  rw [hb.1, hb.2, add_zero] at h
  exact h.symm

lemma mem_or_reverse_mem_of_mem_badBoundary {n : ℕ} {l : List (GridEdge n)}
    (hclosed : IsClosedEdgeWalk l) (hnodup : l.Nodup)
    (hrev : ∀ x ∈ l, x.reverse ∉ l) {e : GridEdge n}
    (he : e ∈ badBoundaryEdges n (rayCrossingInterior l)) :
    e ∈ l ∨ e.reverse ∈ l := by
  have hw := segmentWeight_eq_one_of_mem_badBoundary hclosed he
  rw [segmentWeight_eq_pair_sum hnodup hrev e] at hw
  by_cases h1 : e ∈ l
  · exact Or.inl h1
  · by_cases h2 : e.reverse ∈ l
    · exact Or.inr h2
    · rw [ite_eq_right h1, ite_eq_right h2, add_zero] at hw
      exact absurd hw (by decide)

lemma mem_badBoundary_or_reverse_of_mem {n : ℕ} {l : List (GridEdge n)}
    (hclosed : IsClosedEdgeWalk l) (hnodup : l.Nodup)
    (hrev : ∀ x ∈ l, x.reverse ∉ l) {e : GridEdge n} (he : e ∈ l) :
    (e ∈ badBoundaryEdges n (rayCrossingInterior l) ∧
        e.reverse ∉ badBoundaryEdges n (rayCrossingInterior l)) ∨
      (e.reverse ∈ badBoundaryEdges n (rayCrossingInterior l) ∧
        e ∉ badBoundaryEdges n (rayCrossingInterior l)) := by
  have hsw := optParity_left_add_right l hclosed e
  have hw := segmentWeight_of_mem hnodup hrev he
  have hsum : optParity l (leftCell e) + optParity l (rightCell e) = 1 := by
    rw [hsw, hw]
  rcases zmod2_sum_eq_one_cases hsum with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · left
    constructor
    · exact (mem_badBoundaryEdges_rayCrossingInterior_iff l e).mpr ⟨hL, hR⟩
    · intro hrevb
      have hb := (mem_badBoundaryEdges_rayCrossingInterior_iff l e.reverse).mp hrevb
      have h1 : optParity l (rightCell e) = 1 := by
        simpa [rightCell] using hb.1
      rw [hR] at h1
      exact absurd h1 (by decide)
  · right
    constructor
    · refine (mem_badBoundaryEdges_rayCrossingInterior_iff l e.reverse).mpr ?_
      constructor
      · simpa [rightCell] using hR
      · simpa [rightCell] using hL
    · intro heB
      have hb := (mem_badBoundaryEdges_rayCrossingInterior_iff l e).mp heB
      rw [hL] at hb
      exact absurd hb.1 (by decide)

lemma not_mem_badBoundary_of_reverse_mem {n : ℕ} {B : Finset (GridCell n)}
    {e : GridEdge n} (h : e.reverse ∈ badBoundaryEdges n B) :
    e ∉ badBoundaryEdges n B := by
  intro he
  rw [badBoundaryEdges, Finset.mem_filter] at he h
  exact h.2 (by simpa using he.1)

lemma reverse_not_mem_of_mem_badBoundary {n : ℕ} {B : Finset (GridCell n)}
    {e : GridEdge n} (h : e ∈ badBoundaryEdges n B) :
    e.reverse ∉ badBoundaryEdges n B := by
  intro hr
  exact not_mem_badBoundary_of_reverse_mem hr h

lemma exists_nextBadArrow_eq_of_mem_badBoundary {n : ℕ} {B : Finset (GridCell n)}
    {f : GridEdge n} (hf : f ∈ badBoundaryEdges n B) :
    ∃ d ∈ badBoundaryEdges n B, nextBadArrow n B d = f := by
  classical
  let σ := badBoundaryPermutation n B
  let eSub : {e : GridEdge n // e ∈ badBoundaryEdges n B} :=
    σ.symm ⟨f, hf⟩
  refine ⟨eSub.1, eSub.2, ?_⟩
  have hσ : σ eSub = ⟨f, hf⟩ := σ.apply_symm_apply ⟨f, hf⟩
  have hval : nextBadArrow n B eSub.1 = (σ eSub).1 := rfl
  rw [hval, hσ]

lemma nextBadArrow_mem_badBoundary_and_start {n : ℕ} {B : Finset (GridCell n)}
    {e : GridEdge n} (he : e ∈ badBoundaryEdges n B) :
    nextBadArrow n B e ∈ badBoundaryEdges n B ∧
      (nextBadArrow n B e).start = e.end := by
  constructor
  · exact nextBadArrow_mem_badBoundary he
  · have hcand := nextBadArrow_mem_candidates he
    exact mem_nextBadCandidates_start hcand

lemma edgeWalkFrom_consecutive {n : ℕ} {a b : GridVertex n}
    {l : List (GridEdge n)} (h : EdgeWalkFrom a l b) {i : ℕ}
    (hi : i + 1 < l.length) : (l[i]).end = (l[i + 1]).start := by
  have hdrop := edgeWalkFrom_drop_getElem_start h (lt_trans (Nat.lt_succ_self i) hi)
  rw [List.drop_eq_getElem_cons (lt_trans (Nat.lt_succ_self i) hi)] at hdrop
  rcases hdrop with ⟨_, htail⟩
  rw [List.drop_eq_getElem_cons hi] at htail
  exact htail.1.symm

lemma boundary_choice_eq_of_adjacent {n : ℕ} {l : List (GridEdge n)}
    (hsimple : IsVertexSimpleClosedEdgeWalk l)
    (hrev : ∀ x ∈ l, x.reverse ∉ l)
    {e f : GridEdge n} (he : e ∈ l) (hf : f ∈ l) (hadj : e.end = f.start) :
    (e ∈ badBoundaryEdges n (rayCrossingInterior l)) ↔
      (f ∈ badBoundaryEdges n (rayCrossingInterior l)) := by
  have hclosed : IsClosedEdgeWalk l := hsimple.2.1
  have hstartN : (l.map GridEdge.start).Nodup := hsimple.2.2
  have hendN : (l.map GridEdge.end).Nodup :=
    nodup_end_of_closedWalk hclosed hstartN
  have hnodup : l.Nodup := List.Nodup.of_map GridEdge.start hstartN
  rcases mem_badBoundary_or_reverse_of_mem hclosed hnodup hrev he with
    ⟨heB, heRnot⟩ | ⟨heR, heBnot⟩
  · rcases mem_badBoundary_or_reverse_of_mem hclosed hnodup hrev hf with
      ⟨hfB, hfRnot⟩ | ⟨hfR, hfBnot⟩
    · simp [heB, hfB]
    · exfalso
      let g := nextBadArrow n (rayCrossingInterior l) e
      have hgB : g ∈ badBoundaryEdges n (rayCrossingInterior l) :=
        (nextBadArrow_mem_badBoundary_and_start heB).1
      have hgstart : g.start = e.end :=
        (nextBadArrow_mem_badBoundary_and_start heB).2
      have hgstart' : g.start = f.start := by rw [hgstart, hadj]
      rcases mem_or_reverse_mem_of_mem_badBoundary hclosed hnodup hrev hgB with
        hgmem | hgrevmem
      · have hgf : g = f := eq_of_mem_of_start_eq hstartN hgmem hf hgstart'
        rw [hgf] at hgB
        exact hfBnot hgB
      · have hgrev_end : g.reverse.end = e.end := by
          rw [GridEdge.end_reverse, hgstart, hadj]
        have hgreveq : g.reverse = e :=
          eq_of_mem_of_end_eq hendN hgrevmem he hgrev_end
        have hge : g = e.reverse := by
          rw [← hgreveq]
          simp
        rw [hge] at hgB
        exact heRnot hgB
  · rcases mem_badBoundary_or_reverse_of_mem hclosed hnodup hrev hf with
      ⟨hfB, hfRnot⟩ | ⟨hfR, hfBnot⟩
    · exfalso
      obtain ⟨d, hdB, hdnext⟩ := exists_nextBadArrow_eq_of_mem_badBoundary hfB
      have hdstart := (nextBadArrow_mem_badBoundary_and_start hdB).2
      have hdend : d.end = f.start := by
        rw [← hdstart, hdnext]
      rcases mem_or_reverse_mem_of_mem_badBoundary hclosed hnodup hrev hdB with
        hdmem | hdrevmem
      · have hde : d = e := eq_of_mem_of_end_eq hendN hdmem he (by rw [hdend, hadj])
        rw [hde] at hdB
        exact heBnot hdB
      · have hdrev_start : d.reverse.start = f.start := by
          rw [GridEdge.start_reverse]
          exact hdend
        have hdrev_eq_f : d.reverse = f :=
          eq_of_mem_of_start_eq hstartN hdrevmem hf hdrev_start
        have hd_eq : d = f.reverse := by
          rw [← hdrev_eq_f]
          simp
        rw [hd_eq] at hdB
        exact hfRnot hdB
    · simp [heBnot, hfBnot]

lemma boundary_mem_iff_first_getElem {n : ℕ} {l : List (GridEdge n)}
    (hsimple : IsVertexSimpleClosedEdgeWalk l)
    (hrev : ∀ x ∈ l, x.reverse ∉ l)
    {i : ℕ} (hi : i < l.length) (h0 : 0 < l.length) :
    ((l[i]'hi) ∈ badBoundaryEdges n (rayCrossingInterior l)) ↔
      ((l[0]'h0) ∈ badBoundaryEdges n (rayCrossingInterior l)) := by
  have hclosed : IsClosedEdgeWalk l := hsimple.2.1
  obtain ⟨v, hv⟩ := hclosed
  induction i with
  | zero =>
      rfl
  | succ i ih =>
      have hi' : i + 1 < l.length := by omega
      have hiprev : i < l.length := by omega
      have hadj : (l[i]'hiprev).end = (l[i + 1]'hi').start :=
        edgeWalkFrom_consecutive hv hi'
      have hstep := boundary_choice_eq_of_adjacent hsimple hrev
        (List.getElem_mem hiprev) (List.getElem_mem hi') hadj
      exact hstep.symm.trans (ih hiprev)

theorem badBoundaryEdges_rayCrossingInterior_eq_or_reverse {n : ℕ} {l : List (GridEdge n)}
    (hsimple : IsVertexSimpleClosedEdgeWalk l)
    (hrev : ∀ x ∈ l, x.reverse ∉ l) :
    badBoundaryEdges n (rayCrossingInterior l) = l.toFinset ∨
      badBoundaryEdges n (rayCrossingInterior l) =
        (l.map GridEdge.reverse).toFinset := by
  have hne : l ≠ [] := hsimple.1
  have hclosed : IsClosedEdgeWalk l := hsimple.2.1
  have hstartN : (l.map GridEdge.start).Nodup := hsimple.2.2
  have hnodup : l.Nodup := List.Nodup.of_map GridEdge.start hstartN
  have h0 : 0 < l.length := by
    cases l with
    | nil => exact absurd rfl hne
    | cons a as => simp
  let e0 := l[0]'h0
  have he0mem : e0 ∈ l := List.getElem_mem h0
  by_cases h0B : e0 ∈ badBoundaryEdges n (rayCrossingInterior l)
  · left
    have hall : ∀ e ∈ l, e ∈ badBoundaryEdges n (rayCrossingInterior l) := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      exact (boundary_mem_iff_first_getElem hsimple hrev hi h0).mpr h0B
    ext f
    constructor
    · intro hfB
      rcases mem_or_reverse_mem_of_mem_badBoundary hclosed hnodup hrev hfB with
        hfl | hfrl
      · exact List.mem_toFinset.mpr hfl
      · exfalso
        exact (reverse_not_mem_of_mem_badBoundary hfB) (hall f.reverse hfrl)
    · intro hfl
      exact hall f (List.mem_toFinset.mp hfl)
  · right
    have hrevall : ∀ e ∈ l, e.reverse ∈ badBoundaryEdges n (rayCrossingInterior l) := by
      intro e he
      have hnot : e ∉ badBoundaryEdges n (rayCrossingInterior l) := by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
        intro hmem
        exact h0B ((boundary_mem_iff_first_getElem hsimple hrev hi h0).mp hmem)
      rcases mem_badBoundary_or_reverse_of_mem hclosed hnodup hrev he with
        ⟨heB, _⟩ | ⟨heR, _⟩
      · exact absurd heB hnot
      · exact heR
    ext f
    constructor
    · intro hfB
      rcases mem_or_reverse_mem_of_mem_badBoundary hclosed hnodup hrev hfB with
        hfl | hfrl
      · exfalso
        exact (reverse_not_mem_of_mem_badBoundary hfB) (hrevall f hfl)
      · apply List.mem_toFinset.mpr
        exact List.mem_map.mpr ⟨f.reverse, hfrl, by simp⟩
    · intro hfl
      rcases List.mem_toFinset.mp hfl with hmem
      rcases List.mem_map.mp hmem with ⟨e, he, rfl⟩
      exact hrevall e he

lemma GridEdge.reverse_injective {n : ℕ} :
    Function.Injective (GridEdge.reverse : GridEdge n → GridEdge n) := by
  intro a b h
  have h' := congrArg GridEdge.reverse h
  simpa using h'

theorem prod_cycle_eq_one_of_interior_good
    {Z : Type uZ} [TopologicalSpace Z] {ι : Type uI} {U : ι → Set Z}
    {G : Type uG} [CommGroup G]
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ} {B : Finset (GridCell n)}
    (D : GoodGridTransportData n Z B)
    (hrevE : ∀ e : GridEdge n, (he : e ∈ goodEdges n B) →
      (he' : e.reverse ∈ goodEdges n B) →
      LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e.reverse he') =
        (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e he))⁻¹)
    {l : List (GridEdge n)}
    (hsimple : IsVertexSimpleClosedEdgeWalk l)
    (hrev : ∀ e ∈ l, e.reverse ∉ l)
    (hSnotB : ∀ c, c ∈ rayCrossingInterior l → c ∉ B)
    (hSloop : ∀ c (hc : c ∈ rayCrossingInterior l), ∃ i, ∀ t,
      D.pathInZ (cellPath n c)
        (pathWithin_cellPath (fun hcB => hSnotB c hc hcB)) t ∈ U i) :
    (l.map (fullEdgeWeight hUopen hUcover ω D)).prod = 1 := by
  classical
  let w : GridEdge n → G := fullEdgeWeight hUopen hUcover ω D
  let S : Finset (GridCell n) := rayCrossingInterior l
  have hnodup : l.Nodup := List.Nodup.of_map GridEdge.start hsimple.2.2
  have hwrev : ∀ e : GridEdge n, w e.reverse = (w e)⁻¹ := fun e =>
    fullEdgeWeight_reverse hUopen hUcover ω D hrevE e
  have hprodS : ∏ e ∈ badBoundaryEdges n S, w e = 1 := by
    rw [← prod_badEdges_eq_badBoundary w hwrev S]
    rw [← prod_cells_eq_badEdges w S]
    refine Finset.prod_eq_one ?_
    intro c hcS
    have hnotB : c ∉ B := hSnotB c hcS
    exact goodCell_product_eq_one hUopen hUcover ω D hnotB
      (hSloop c hcS)
  have hboundary := badBoundaryEdges_rayCrossingInterior_eq_or_reverse hsimple hrev
  rcases hboundary with heq | heq
  · have hfinset : l.toFinset.prod w = 1 := by
      rw [← heq]
      exact hprodS
    have hlist := List.prod_toFinset w hnodup
    rw [hfinset] at hlist
    exact hlist.symm
  · have hnodup_rev : (l.map GridEdge.reverse).Nodup :=
      hnodup.map GridEdge.reverse_injective
    have hfinset : (l.map GridEdge.reverse).toFinset.prod w = 1 := by
      rw [← heq]
      exact hprodS
    have hlist := List.prod_toFinset w hnodup_rev
    rw [hfinset] at hlist
    have hrevprod : ((l.map GridEdge.reverse).map w).prod = 1 := hlist.symm
    have hmap : (l.map GridEdge.reverse).map w =
        l.map (fun e => w e.reverse) := by
      rw [List.map_map]
      rfl
    rw [hmap] at hrevprod
    have hinv : (l.map (fun e => w e.reverse)).prod =
        (l.map w).prod⁻¹ := by
      have hfun : (fun e : GridEdge n => w e.reverse) = fun e => (w e)⁻¹ := by
        funext e
        exact hwrev e
      rw [hfun]
      calc
        (l.map (fun e => (w e)⁻¹)).prod
            = (l.map ((fun x : G => x⁻¹) ∘ w)).prod := rfl
        _ = ((l.map w).map (fun x : G => x⁻¹)).prod := by rw [List.map_map]
        _ = (l.map w).prod⁻¹ := (List.prod_inv (l.map w)).symm
    rw [hinv] at hrevprod
    have := congrArg Inv.inv hrevprod
    simpa using this

@[simp] lemma rayCrossingParity_nil {n : ℕ} (c : GridCell n) :
    rayCrossingParity ([] : List (GridEdge n)) c = false := by
  simp [rayCrossingParity, rayCrossingZMod]

@[simp] lemma rayCrossingInterior_nil {n : ℕ} :
    rayCrossingInterior ([] : List (GridEdge n)) = ∅ := by
  ext c
  simp [rayCrossingInterior, rayCrossingZMod]



section VertexSimpleCyclePackaging

lemma mem_support_of_mem_toList_of_isCycle {α : Type*} [Fintype α] [DecidableEq α]
    {c : Equiv.Perm α} {x y : α}
    (hx : x ∈ c.support) (hy : y ∈ c.toList x) : y ∈ c.support := by
  have hsc : c.SameCycle x y := (Equiv.Perm.mem_toList_iff.mp hy).1
  by_contra hys
  have hfix : c y = y := by
    by_contra hne
    exact hys (Equiv.Perm.mem_support.mpr hne)
  have hcx : c x = x := (hsc.apply_eq_self_iff).mpr hfix
  exact (Equiv.Perm.mem_support.mp hx) hcx

lemma head_map_of_map_ne_nil {α β : Type*} (f : α → β) (L : List α)
    (h : L.map f ≠ []) :
    (L.map f).head h = f (L.head (by
      intro hL; apply h; simp [hL])) := by
  cases L with
  | nil => simp at h
  | cons a as => rfl

lemma getLast_map_of_map_ne_nil {α β : Type*} (f : α → β) (L : List α)
    (h : L.map f ≠ []) :
    (L.map f).getLast h = f (L.getLast (by
      intro hL; apply h; simp [hL])) := by
  cases L with
  | nil => simp at h
  | cons a as =>
      induction as generalizing a with
      | nil => simp
      | cons b bs ih =>
          simp only [List.map_cons]
          exact ih b (List.cons_ne_nil _ _)

lemma edgeWalkFrom_cons_of_consecutive {n : ℕ} (e : GridEdge n)
    (es : List (GridEdge n)) :
    ∀ (v w : GridVertex n),
      e.start = v →
      (∀ (i : ℕ) (hi : i + 1 < (e :: es).length),
        ((e :: es)[i]'(Nat.lt_of_succ_lt hi)).end =
          ((e :: es)[i + 1]'hi).start) →
      (∀ last : GridEdge n, (e :: es).getLast? = some last → last.end = w) →
      EdgeWalkFrom v (e :: es) w := by
  induction es generalizing e with
  | nil =>
      intro v w hv _ hlast
      have hlast' : e.end = w := hlast e (by simp)
      exact ⟨hv, by simpa using hlast'⟩
  | cons f fs ih =>
      intro v w hv hcons hlast
      have hcons0 : e.end = f.start := by
        have h0 := hcons 0 (by simp)
        simpa using h0
      have hv' : f.start = e.end := hcons0.symm
      have hcons_tail : ∀ (i : ℕ) (hi : i + 1 < (f :: fs).length),
          ((f :: fs)[i]'(Nat.lt_of_succ_lt hi)).end =
            ((f :: fs)[i + 1]'hi).start := by
        intro i hi
        have hi' : (i + 1) + 1 < (e :: f :: fs).length := by
          simpa using Nat.succ_lt_succ hi
        have h := hcons (i + 1) hi'
        simpa using h
      have hlast_tail : ∀ last : GridEdge n,
          (f :: fs).getLast? = some last → last.end = w := by
        intro last hl
        exact hlast last (by simpa using hl)
      exact ⟨hv, ih f e.end w hv' hcons_tail hlast_tail⟩

lemma isClosedEdgeWalk_of_consecutive {n : ℕ} {l : List (GridEdge n)}
    (hne : l ≠ [])
    (hcons : ∀ (i : ℕ) (hi : i + 1 < l.length),
      (l[i]'(Nat.lt_of_succ_lt hi)).end = (l[i + 1]'hi).start)
    (hlast : (l.getLast hne).end = (l.head hne).start) :
    IsClosedEdgeWalk l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons e es =>
      have hne' : (e :: es) ≠ [] := by simp
      have hlast_all : ∀ last : GridEdge n,
          (e :: es).getLast? = some last → last.end = e.start := by
        intro last hl
        have hget := List.getLast?_eq_getLast_of_ne_nil (l := e :: es) hne'
        rw [hget] at hl
        have hEq : (e :: es).getLast hne' = last := Option.some.inj hl
        rw [← hEq]
        simpa using hlast
      exact ⟨e.start, edgeWalkFrom_cons_of_consecutive e es e.start e.start rfl
        (by
          intro i hi
          exact hcons i hi)
        hlast_all⟩

lemma cycleFactorListOfPerm_eq_toList {α : Type*} [Fintype α] [DecidableEq α]
    {c : Equiv.Perm α} (hc : c.IsCycle) :
    cycleFactorListOfPerm c =
      c.toList (Classical.choose hc.nonempty_support) := by
  unfold cycleFactorListOfPerm
  rw [dite_eq_left hc]
  rfl

lemma cycleFactorListOfPerm_nodup {α : Type*} [Fintype α] [DecidableEq α]
    (c : Equiv.Perm α) : (cycleFactorListOfPerm c).Nodup := by
  unfold cycleFactorListOfPerm
  split_ifs with hc
  · exact Equiv.Perm.nodup_toList c (Classical.choose hc.nonempty_support)
  · simp

lemma cycleFactorList_map_val_nodup {n : ℕ} {B : Finset (GridCell n)}
    (c : Equiv.Perm {e : GridEdge n // e ∈ badBoundaryEdges n B}) :
    ((cycleFactorListOfPerm c).map Subtype.val).Nodup :=
  (cycleFactorListOfPerm_nodup c).map Subtype.val_injective

lemma cycleFactorList_isClosedEdgeWalk {n : ℕ} {B : Finset (GridCell n)}
    {c : Equiv.Perm {e : GridEdge n // e ∈ badBoundaryEdges n B}}
    (hc : c ∈ (badBoundaryPermutation n B).cycleFactorsFinset) :
    IsClosedEdgeWalk ((cycleFactorListOfPerm c).map Subtype.val) := by
  classical
  have hcyc : c.IsCycle := mem_cycleFactorsFinset_isCycle hc
  have hcapply : ∀ a ∈ c.support, c a = badBoundaryPermutation n B a :=
    (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2
  let x : {e : GridEdge n // e ∈ badBoundaryEdges n B} :=
    Classical.choose hcyc.nonempty_support
  have hx : x ∈ c.support := Classical.choose_spec hcyc.nonempty_support
  let L : List {e : GridEdge n // e ∈ badBoundaryEdges n B} := c.toList x
  have hLmap : cycleFactorListOfPerm c = L := by
    unfold cycleFactorListOfPerm
    rw [dite_eq_left hcyc]
    rfl
  rw [hLmap]
  let l : List (GridEdge n) := L.map Subtype.val
  change IsClosedEdgeWalk l
  have hLnodup : L.Nodup := Equiv.Perm.nodup_toList c x
  have hLpos : 0 < L.length := Equiv.Perm.length_toList_pos_of_mem_support c x hx
  have hLne : L ≠ [] := by
    intro h
    rw [h] at hLpos
    simp at hLpos
  have hlne : l ≠ [] := by
    intro h
    have hlen : l.length = L.length := List.length_map ..
    rw [h] at hlen
    simp at hlen
    omega
  have hcons : ∀ (i : ℕ) (hi : i + 1 < l.length),
      (l[i]'(Nat.lt_of_succ_lt hi)).end = (l[i + 1]'hi).start := by
    intro i hi
    have hlen : l.length = L.length := List.length_map ..
    have hLi : i < L.length := by omega
    have hLi1 : i + 1 < L.length := by omega
    have hstep : L[i + 1]'hLi1 = c (L[i]'hLi) := by
      rw [Equiv.Perm.getElem_toList c x (i + 1) hLi1,
        Equiv.Perm.getElem_toList c x i hLi]
      rw [pow_succ', Equiv.Perm.mul_apply]
    have hmemL : L[i]'hLi ∈ c.toList x := List.getElem_mem hLi
    have hsupp : L[i]'hLi ∈ c.support :=
      mem_support_of_mem_toList_of_isCycle hx hmemL
    have hstepval : (L[i + 1]'hLi1).1 =
        nextBadArrow n B (L[i]'hLi).1 := by
      rw [hstep, hcapply _ hsupp]
      rfl
    calc
      (l[i]'(Nat.lt_of_succ_lt hi)).end = (L[i]'hLi).1.end := by simp [l]
      _ = (nextBadArrow n B (L[i]'hLi).1).start :=
          (nextBadArrow_mem_badBoundary_and_start (L[i]'hLi).2).2.symm
      _ = (L[i + 1]'hLi1).1.start := by rw [hstepval]
      _ = (l[i + 1]'hi).start := by simp [l]
  have hlast : (l.getLast hlne).end = (l.head hlne).start := by
    let y := L.getLast hLne
    have hy_mem : y ∈ L := List.getLast_mem hLne
    have hy_supp : y ∈ c.support :=
      mem_support_of_mem_toList_of_isCycle hx hy_mem
    have hnextlast : List.next L y (List.getLast_mem hLne) = L.head hLne :=
      List.next_getLast_eq_head L hLne hLnodup
    have happly : List.next L y (List.getLast_mem hLne) = c y :=
      Equiv.Perm.next_toList_eq_apply c x y hy_mem
    have hcy : c y = badBoundaryPermutation n B y := hcapply y hy_supp
    have hhead_val : (L.head hLne).1 = nextBadArrow n B y.1 := by
      rw [← hnextlast, happly, hcy]
      rfl
    have hlastL : y.1.end = (L.head hLne).1.start := by
      rw [hhead_val]
      exact (nextBadArrow_mem_badBoundary_and_start y.2).2.symm
    have hl_last : l.getLast hlne = y.1 := by
      change (L.map Subtype.val).getLast hlne = y.1
      rw [getLast_map_of_map_ne_nil Subtype.val L hlne]
    have hl_head : l.head hlne = (L.head hLne).1 := by
      change (L.map Subtype.val).head hlne = (L.head hLne).1
      rw [head_map_of_map_ne_nil Subtype.val L hlne]
    rw [hl_last, hl_head]
    exact hlastL
  exact isClosedEdgeWalk_of_consecutive hlne hcons hlast

lemma exists_vertexSimpleClosedEdgeWalk_decomposition_cycleFactorList
    {n : ℕ} {B : Finset (GridCell n)} {G : Type*} [CommMonoid G]
    (w : GridEdge n → G)
    {c : Equiv.Perm {e : GridEdge n // e ∈ badBoundaryEdges n B}}
    (hc : c ∈ (badBoundaryPermutation n B).cycleFactorsFinset) :
    ∃ L : List (List (GridEdge n)),
      (∀ α ∈ L, IsVertexSimpleClosedEdgeWalk α) ∧
      (∀ α ∈ L, ∀ e ∈ α, e ∈ badBoundaryEdges n B) ∧
      ((cycleFactorListOfPerm c).map (fun x => w x.1)).prod =
        (L.map (fun α => (α.map w).prod)).prod := by
  classical
  let l : List (GridEdge n) := (cycleFactorListOfPerm c).map Subtype.val
  have hclosed : IsClosedEdgeWalk l := cycleFactorList_isClosedEdgeWalk hc
  have hnodup : l.Nodup := cycleFactorList_map_val_nodup c
  obtain ⟨L, hsimple, hperm, hprod⟩ :=
    exists_vertexSimpleClosedEdgeWalk_decomposition_prod w hclosed hnodup
  refine ⟨L, hsimple, ?_, ?_⟩
  · intro α hα e he
    have he_l : e ∈ l :=
      hperm.mem_iff.mpr (List.mem_flatten.mpr ⟨α, hα, he⟩)
    rcases List.mem_map.mp he_l with ⟨x, _hx, rfl⟩
    exact x.2
  · have hprod' : (l.map w).prod =
        (L.map (fun α => (α.map w).prod)).prod := hprod
    have hlhs : ((cycleFactorListOfPerm c).map (fun x => w x.1)).prod =
        (l.map w).prod := by
      simp [l]
    rw [hlhs, hprod']

lemma list_prod_map_eq_filter {α β : Type*} [CommMonoid β]
    {p : α → Prop} [DecidablePred p] (f : α → β) (l : List α)
    (h : ∀ a ∈ l, ¬ p a → f a = 1) :
    (l.map f).prod = ((l.filter p).map f).prod := by
  induction l with
  | nil => simp
  | cons a as ih =>
      have ih' : (as.map f).prod = ((as.filter p).map f).prod :=
        ih (fun b hb => h b (List.mem_cons_of_mem a hb))
      by_cases hp : p a
      · simp [hp, ih']
      · have hfa : f a = 1 := h a List.mem_cons_self hp
        simp [hp, hfa, ih']

lemma prod_map_flatten_generic {α G : Type*} [CommMonoid G] (w : α → G)
    (L : List (List α)) :
    ((L.flatten).map w).prod = (L.map (fun α => (α.map w).prod)).prod := by
  induction L with
  | nil => simp
  | cons α L ih =>
      rw [List.flatten_cons, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons, ih]

/-- Packaging of the Step 2 grid factorization: the outer-boundary transport factors
as a finite product of weights of vertex-simple closed grid walks, each of whose
ray-crossing interior contains at least one bad cell. -/
theorem cocycleTransport_outer_eq_prod_vertexSimpleCycles_goodCells
    {Z : Type uZ} [TopologicalSpace Z] {ι : Type uI} {U : ι → Set Z}
    {G : Type uG} [CommGroup G]
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {n : ℕ} {B : Finset (GridCell n)}
    (D : GoodGridTransportData n Z B)
    (hrevE : ∀ e : GridEdge n, (he : e ∈ goodEdges n B) →
      (he' : e.reverse ∈ goodEdges n B) →
      LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e.reverse he') =
        (LocallyConstantCocycle.cocycleTransport hUopen hUcover ω (D.edgePath e he))⁻¹)
    (houter : outerEdges n ⊆ goodEdges n B)
    (hgood : ∀ (c : GridCell n) (hc : c ∉ B), ∃ i, ∀ t,
      D.pathInZ (cellPath n c) (pathWithin_cellPath hc) t ∈ U i) :
    ∃ L : List (List (GridEdge n)),
      (∀ α ∈ L, IsVertexSimpleClosedEdgeWalk α) ∧
      (∀ α ∈ L, ∀ e ∈ α, e ∈ badBoundaryEdges n B) ∧
      (∀ α ∈ L, ∃ c, c ∈ rayCrossingInterior α ∧ c ∈ B) ∧
      LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
          (D.pathInZ (outerPath n) (pathWithin_outerPath houter)) =
        (L.map (fun α => (α.map (fullEdgeWeight hUopen hUcover ω D)).prod)).prod := by
  classical
  let w : GridEdge n → G := fullEdgeWeight hUopen hUcover ω D
  let σ := badBoundaryPermutation n B
  let Lc : Equiv.Perm {e : GridEdge n // e ∈ badBoundaryEdges n B} →
      List (List (GridEdge n)) := fun c =>
    if hc : c ∈ σ.cycleFactorsFinset then
      Classical.choose
        (exists_vertexSimpleClosedEdgeWalk_decomposition_cycleFactorList (G := G) w hc)
    else []
  let L0 : List (List (GridEdge n)) :=
    (σ.cycleFactorsFinset.toList.map Lc).flatten
  have hLc_spec : ∀ c (hc : c ∈ σ.cycleFactorsFinset),
      (∀ α ∈ Lc c, IsVertexSimpleClosedEdgeWalk α) ∧
      (∀ α ∈ Lc c, ∀ e ∈ α, e ∈ badBoundaryEdges n B) ∧
      ((cycleFactorListOfPerm c).map (fun x => w x.1)).prod =
        ((Lc c).map (fun α => (α.map w).prod)).prod := by
    intro c hc
    have hchoose := Classical.choose_spec
      (exists_vertexSimpleClosedEdgeWalk_decomposition_cycleFactorList (G := G) w hc)
    simpa [Lc, hc] using hchoose
  have hL0_simple : ∀ α ∈ L0, IsVertexSimpleClosedEdgeWalk α := by
    intro α hα
    dsimp only [L0] at hα
    rcases List.mem_flatten.mp hα with ⟨Lcval, hmem, hαmem⟩
    rcases List.mem_map.mp hmem with ⟨c, hc_toList, rfl⟩
    have hc_mem : c ∈ σ.cycleFactorsFinset := Finset.mem_toList.mp hc_toList
    exact (hLc_spec c hc_mem).1 α hαmem
  have hL0_edges : ∀ α ∈ L0, ∀ e ∈ α, e ∈ badBoundaryEdges n B := by
    intro α hα
    dsimp only [L0] at hα
    rcases List.mem_flatten.mp hα with ⟨Lcval, hmem, hαmem⟩
    rcases List.mem_map.mp hmem with ⟨c, hc_toList, rfl⟩
    have hc_mem : c ∈ σ.cycleFactorsFinset := Finset.mem_toList.mp hc_toList
    exact (hLc_spec c hc_mem).2.1 α hαmem
  have hprod0 :
      (∏ c ∈ σ.cycleFactorsFinset,
        ((cycleFactorListOfPerm c).map (fun x => w x.1)).prod) =
      (L0.map (fun α => (α.map w).prod)).prod := by
    rw [← Finset.prod_map_toList]
    have hstep :
        (σ.cycleFactorsFinset.toList.map (fun c =>
            ((cycleFactorListOfPerm c).map (fun x => w x.1)).prod)).prod =
        (σ.cycleFactorsFinset.toList.map (fun c =>
            ((Lc c).map (fun α => (α.map w).prod)).prod)).prod := by
      congr 1
      exact List.map_congr_left (fun c hc =>
        (hLc_spec c (Finset.mem_toList.mp hc)).2.2)
    rw [hstep]
    have hflatten := prod_map_flatten_generic
      (fun α : List (GridEdge n) => (α.map w).prod)
      (σ.cycleFactorsFinset.toList.map Lc)
    rw [hflatten]
    simp [List.map_map]
  have houter_eq : LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
      (D.pathInZ (outerPath n) (pathWithin_outerPath houter)) =
      (L0.map (fun α => (α.map w).prod)).prod := by
    calc
      LocallyConstantCocycle.cocycleTransport hUopen hUcover ω
          (D.pathInZ (outerPath n) (pathWithin_outerPath houter))
          = ∏ e ∈ badBoundaryEdges n B, w e := by
              simpa [w] using
                (cocycleTransport_outer_eq_prod_badBoundary_goodCells hUopen hUcover ω D
                  hrevE houter hgood)
      _ = ∏ c ∈ σ.cycleFactorsFinset,
            ((cycleFactorListOfPerm c).map (fun x => w x.1)).prod := by
              simpa [σ] using badBoundaryEdges_prod_cycleFactorLists (n := n) (B := B) w
      _ = (L0.map (fun α => (α.map w).prod)).prod := hprod0
  let P : List (GridEdge n) → Prop := fun α =>
    ∃ c, c ∈ rayCrossingInterior α ∧ c ∈ B
  let L : List (List (GridEdge n)) := L0.filter P
  have hL_simple : ∀ α ∈ L, IsVertexSimpleClosedEdgeWalk α := by
    intro α hα
    exact hL0_simple α (List.mem_of_mem_filter hα)
  have hL_edges : ∀ α ∈ L, ∀ e ∈ α, e ∈ badBoundaryEdges n B := by
    intro α hα
    exact hL0_edges α (List.mem_of_mem_filter hα)
  have hL_bad : ∀ α ∈ L, ∃ c, c ∈ rayCrossingInterior α ∧ c ∈ B := by
    intro α hα
    have hP : P α := by
      simpa using (List.mem_filter.mp hα).2
    rcases hP with ⟨c, hc⟩
    exact ⟨c, hc⟩
  have hfiltered_one : ∀ α ∈ L0, ¬ P α → (α.map w).prod = 1 := by
    intro α hα hnot
    have hsimple := hL0_simple α hα
    have hedges := hL0_edges α hα
    have hrevα : ∀ e ∈ α, e.reverse ∉ α := by
      intro e he her
      exact reverse_not_mem_of_mem_badBoundary (hedges e he) (hedges e.reverse her)
    have hSnotB : ∀ c, c ∈ rayCrossingInterior α → c ∉ B := by
      intro c hc hcB
      exact hnot ⟨c, hc, hcB⟩
    have hSloop : ∀ c (hc : c ∈ rayCrossingInterior α), ∃ i, ∀ t,
        D.pathInZ (cellPath n c)
          (pathWithin_cellPath (fun hcB => hSnotB c hc hcB)) t ∈ U i := by
      intro c hc
      simpa using hgood c (hSnotB c hc)
    have h := prod_cycle_eq_one_of_interior_good hUopen hUcover ω
      (B := B) D hrevE hsimple hrevα hSnotB hSloop
    simpa [w] using h
  have hLprod : (L0.map (fun α => (α.map w).prod)).prod =
      (L.map (fun α => (α.map w).prod)).prod := by
    simpa [L] using
      (list_prod_map_eq_filter (p := P) (fun α => (α.map w).prod) L0 hfiltered_one)
  refine ⟨L, hL_simple, hL_edges, hL_bad, ?_⟩
  rw [houter_eq, hLprod]

end VertexSimpleCyclePackaging

end RayCrossingParity


section ConcreteGoodCellTransport

/-- Concrete good-edge transport data from a continuous map `H : [0,1]² → Y` and a
region `X ⊆ Y`: good cells map into `X`, so every edge of a good cell carries the native
transport path in the subtype `X`. Bad vertices are sent to an arbitrary basepoint of
`X`; no transport path is stored on any bad edge. -/
noncomputable def goodGridTransportDataOfMap
    {Y : Type*} [TopologicalSpace Y] {X : Set Y}
    (H : UnitSquare → Y) (hH : Continuous H) {n : ℕ} {B : Finset (GridCell n)}
    (hcellGood : ∀ c, c ∉ B → IsGoodCell H X n c)
    [Nonempty ↥X] [PathConnectedSpace ↥X] :
    GoodGridTransportData n ↥X B := by
  classical
  let x0 : ↥X := Classical.choice (inferInstance : Nonempty ↥X)
  let pt : GridVertex n → ↥X := fun v =>
    if h : H (gridPoint n v) ∈ X then ⟨H (gridPoint n v), h⟩ else x0
  refine
    { base := x0
      pt := pt
      vertexPath := fun v => PathConnectedSpace.somePath x0 (pt v)
      edgePath := ?_ }
  intro e he
  let hex := Finset.mem_biUnion.mp he
  let c : GridCell n := Classical.choose hex
  have hc : c ∈ Finset.univ \ B := (Classical.choose_spec hex).1
  have hce : e ∈ cellEdges n c := (Classical.choose_spec hex).2
  have hcB : c ∉ B := (Finset.mem_sdiff.mp hc).2
  have hgood : IsGoodCell H X n c := hcellGood c hcB
  have hmem : ∀ t : unitInterval, H (gridEdgePath e t) ∈ X := by
    intro t
    apply hgood
    have harg : GridEdge.ofArrow e.toArrow ∈ cellEdges n c := by
      simpa using hce
    have hgrid := gridArrowPath_mem_cellSet e.toArrow harg t
    simpa [gridEdgePath] using hgrid
  let f : unitInterval → ↥X := fun t => ⟨H (gridEdgePath e t), hmem t⟩
  have hfcont : Continuous f := by
    have h1 : Continuous (fun t : unitInterval => H (gridEdgePath e t)) :=
      hH.comp (gridEdgePath e).continuous
    exact Continuous.subtype_mk h1 (fun t => hmem t)
  refine
    { toFun := f
      continuous_toFun := hfcont
      source' := ?_
      target' := ?_ }
  · apply Subtype.ext
    have hsrc : gridEdgePath e 0 = gridPoint n e.start := (gridEdgePath e).source
    have hstart : H (gridPoint n e.start) ∈ X := by simpa [hsrc] using hmem 0
    simp [f, pt, hsrc, hstart]
  · apply Subtype.ext
    have htgt : gridEdgePath e 1 = gridPoint n e.end := (gridEdgePath e).target
    have hend : H (gridPoint n e.end) ∈ X := by simpa [htgt] using hmem 1
    simp [f, pt, htgt, hend]

end ConcreteGoodCellTransport

end RiemannSurface

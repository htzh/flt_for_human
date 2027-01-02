/-
# Monodromy formula along grid boundaries

This module packages the algebraic telescoping behind the `g₁ = 1` step.  If an edge
weight has the form

`w(e) = g ^ (edgeSignedCrossingEdge b e) * b(e.end) * b(e.start)⁻¹`

on the edges of a closed grid walk, then the product of the weights telescopes the
`b`-factors and leaves only the power of `g` with exponent the total signed crossing.
Over the full bad boundary of a finite cell set the total signed crossing is zero, so the
product is `1`.
-/
module

public import Reserve.RiemannSurface.LevelSetParity
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Topology BigOperators

namespace RiemannSurface

universe uG

section Monodromy

variable {n : ℕ} {G : Type uG} [CommGroup G]

/-- Product of powers of a fixed element is the power of the sum of the exponents. -/
lemma prod_zpow_list (g : G) (L : List ℤ) :
    (L.map (fun z : ℤ => g ^ z)).prod = g ^ L.sum := by
  induction L with
  | nil => simp
  | cons z zs ih =>
      rw [List.map_cons, List.prod_cons, List.sum_cons, ih, zpow_add]

/-- Product of edge `b`-ratios telescopes along a grid walk. -/
lemma prod_b_ratio_eq_of_edgeWalkFrom (b : GridVertex n → G) {v w : GridVertex n}
    {l : List (GridEdge n)} (h : EdgeWalkFrom v l w) :
    (l.map (fun e : GridEdge n => b e.end * (b e.start)⁻¹)).prod =
      b w * (b v)⁻¹ := by
  induction l generalizing v with
  | nil =>
      simp only [EdgeWalkFrom, List.map_nil, List.prod_nil] at h ⊢
      subst h
      simp
  | cons e es ih =>
      simp only [EdgeWalkFrom, List.map_cons, List.prod_cons] at h ⊢
      rcases h with ⟨rfl, htail⟩
      rw [ih htail]
      calc
        b e.end * (b e.start)⁻¹ * (b w * (b e.end)⁻¹)
            = (b e.end * (b w * (b e.end)⁻¹)) * (b e.start)⁻¹ := by
              rw [mul_assoc, mul_comm (b e.start)⁻¹ (b w * (b e.end)⁻¹), ← mul_assoc]
        _ = b w * (b e.start)⁻¹ := by
              have h : b e.end * (b w * (b e.end)⁻¹) = b w := by
                rw [← mul_assoc, mul_comm (b e.end) (b w), mul_assoc, mul_inv_cancel, mul_one]
              rw [h]

/-- Product of edge `b`-ratios along a closed grid walk is `1`. -/
lemma prod_b_ratio_eq_one_of_closedEdgeWalk (b : GridVertex n → G)
    {l : List (GridEdge n)} (h : IsClosedEdgeWalk l) :
    (l.map (fun e : GridEdge n => b e.end * (b e.start)⁻¹)).prod = 1 := by
  rcases h with ⟨v, hv⟩
  rw [prod_b_ratio_eq_of_edgeWalkFrom b hv]
  simp

/-- The weight formula telescopes along a closed grid walk. -/
theorem prod_weight_eq_of_closedEdgeWalk (g : G) (b : GridVertex n → G)
    (bsign : GridVertex n → Bool) {l : List (GridEdge n)} {w : GridEdge n → G}
    (hw : ∀ e ∈ l, w e = g ^ edgeSignedCrossingEdge bsign e * b e.end * (b e.start)⁻¹)
    (hclosed : IsClosedEdgeWalk l) :
    (l.map w).prod = g ^ (l.map (edgeSignedCrossingEdge bsign)).sum := by
  have hmap : l.map w = l.map (fun e : GridEdge n =>
      g ^ edgeSignedCrossingEdge bsign e * (b e.end * (b e.start)⁻¹)) := by
    apply List.map_congr_left
    intro e he
    rw [hw e he, mul_assoc]
  rw [hmap, List.prod_map_mul]
  have hpow : (l.map (fun e : GridEdge n =>
      g ^ edgeSignedCrossingEdge bsign e)).prod =
      g ^ (l.map (edgeSignedCrossingEdge bsign)).sum := by
    simpa [List.map_map, Function.comp_def] using
      prod_zpow_list g (l.map (edgeSignedCrossingEdge bsign))
  have hb : (l.map (fun e : GridEdge n =>
      b e.end * (b e.start)⁻¹)).prod = 1 :=
    prod_b_ratio_eq_one_of_closedEdgeWalk b hclosed
  rw [hpow, hb, mul_one]

/-- Summing an integer edge weight over the bad boundary equals summing it over the
cycles of the bad-boundary permutation. -/
lemma sum_badBoundaryEdges_eq_sum_cycleFactorLists (B : Finset (GridCell n))
    (f : GridEdge n → ℤ) :
    (∑ e ∈ badBoundaryEdges n B, f e) =
      ∑ perm ∈ (badBoundaryPermutation n B).cycleFactorsFinset,
        ((cycleFactorListOfPerm perm).map
          (fun x : {e : GridEdge n // e ∈ badBoundaryEdges n B} => f x.1)).sum := by
  classical
  let w : GridEdge n → Multiplicative ℤ := fun e => Multiplicative.ofAdd (f e)
  have h := badBoundaryEdges_prod_cycleFactorLists (n := n) (B := B) w
  have hL : (∏ e ∈ badBoundaryEdges n B, w e) =
      Multiplicative.ofAdd (∑ e ∈ badBoundaryEdges n B, f e) := by
    rw [ofAdd_sum]
  have hR : (∏ perm ∈ (badBoundaryPermutation n B).cycleFactorsFinset,
        ((cycleFactorListOfPerm perm).map
          (fun x : {e : GridEdge n // e ∈ badBoundaryEdges n B} => w x.1)).prod) =
      Multiplicative.ofAdd (∑ perm ∈ (badBoundaryPermutation n B).cycleFactorsFinset,
        ((cycleFactorListOfPerm perm).map
          (fun x : {e : GridEdge n // e ∈ badBoundaryEdges n B} => f x.1)).sum) := by
    rw [ofAdd_sum]
    apply Finset.prod_congr rfl
    intro perm _hperm
    have hlist : ((cycleFactorListOfPerm perm).map
        (fun x : {e : GridEdge n // e ∈ badBoundaryEdges n B} => w x.1)) =
        (((cycleFactorListOfPerm perm).map
          (fun x : {e : GridEdge n // e ∈ badBoundaryEdges n B} => f x.1)).map
            Multiplicative.ofAdd) := by
      rw [List.map_map]
      rfl
    rw [hlist, ofAdd_list_prod]
  rw [hL, hR] at h
  exact Multiplicative.ofAdd.injective h

/-- A finite product of powers of a fixed group element. -/
lemma prod_zpow_finset {α : Type*} (g : G) (s : Finset α) (e : α → ℤ) :
    (∏ a ∈ s, g ^ e a) = g ^ (∑ a ∈ s, e a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]

/-- The weight formula over the whole bad boundary telescopes to the power of `g` with
exponent the total signed crossing over that boundary. -/
theorem prod_badBoundaryEdges_eq_of_weight_formula (g : G) (b : GridVertex n → G)
    (bsign : GridVertex n → Bool) (B : Finset (GridCell n)) (w : GridEdge n → G)
    (hw : ∀ e ∈ badBoundaryEdges n B,
      w e = g ^ edgeSignedCrossingEdge bsign e * b e.end * (b e.start)⁻¹) :
    (∏ e ∈ badBoundaryEdges n B, w e) =
      g ^ (∑ e ∈ badBoundaryEdges n B, edgeSignedCrossingEdge bsign e) := by
  classical
  rw [badBoundaryEdges_prod_cycleFactorLists (n := n) (B := B) w]
  have hfactor : ∀ perm ∈ (badBoundaryPermutation n B).cycleFactorsFinset,
      ((cycleFactorListOfPerm perm).map
        (fun x : {e : GridEdge n // e ∈ badBoundaryEdges n B} => w x.1)).prod =
        g ^ ((cycleFactorListOfPerm perm).map
          (fun x : {e : GridEdge n // e ∈ badBoundaryEdges n B} =>
            edgeSignedCrossingEdge bsign x.1)).sum := by
    intro perm hperm
    have hclosed : IsClosedEdgeWalk
        ((cycleFactorListOfPerm perm).map Subtype.val) :=
      cycleFactorList_isClosedEdgeWalk hperm
    have hlist : ((cycleFactorListOfPerm perm).map
        (fun x : {e : GridEdge n // e ∈ badBoundaryEdges n B} => w x.1)) =
        (((cycleFactorListOfPerm perm).map Subtype.val).map w) := by
      rw [List.map_map]
      rfl
    have hw' : ∀ e ∈ ((cycleFactorListOfPerm perm).map Subtype.val),
        w e = g ^ edgeSignedCrossingEdge bsign e * b e.end * (b e.start)⁻¹ := by
      intro e he
      rcases List.mem_map.mp he with ⟨x, _hx, rfl⟩
      exact hw x.1 x.2
    rw [hlist, prod_weight_eq_of_closedEdgeWalk g b bsign hw' hclosed]
    congr 1
    rw [List.map_map]
    rfl
  rw [Finset.prod_congr rfl hfactor]
  rw [prod_zpow_finset]
  congr 1
  exact (sum_badBoundaryEdges_eq_sum_cycleFactorLists B
    (edgeSignedCrossingEdge bsign)).symm

/-- If the weight formula holds on the bad boundary, its total product is trivial because
the total signed crossing over the boundary of a finite cell set is zero. -/
theorem prod_badBoundaryEdges_eq_one_of_weight_formula (g : G) (b : GridVertex n → G)
    (bsign : GridVertex n → Bool) (B : Finset (GridCell n)) (w : GridEdge n → G)
    (hw : ∀ e ∈ badBoundaryEdges n B,
      w e = g ^ edgeSignedCrossingEdge bsign e * b e.end * (b e.start)⁻¹) :
    (∏ e ∈ badBoundaryEdges n B, w e) = 1 := by
  rw [prod_badBoundaryEdges_eq_of_weight_formula g b bsign B w hw,
    sum_badBoundaryEdges_edgeSignedCrossingEdge_eq_zero bsign B]
  simp

end Monodromy

end RiemannSurface

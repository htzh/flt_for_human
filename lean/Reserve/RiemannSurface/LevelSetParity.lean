/-
# Elementary grid parity identities for the regular-level separation layer

This module records the orientation- and concatenation-invariance of the rectilinear
ray-crossing parity from `GridFactorization.lean`.  These are the discrete parity
identities available for the planar separation argument; no general Jordan theorem or
triangulation package is used.
-/
module

public import Reserve.RiemannSurface.GridFactorization

@[expose] public section

set_option autoImplicit false

noncomputable section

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

end RiemannSurface

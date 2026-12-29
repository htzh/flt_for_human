/-
# Universal covers and deck transformations

This module provides the definition-level covering-space vocabulary used by the
Riemann-surface development: a bundled `UniversalCover X` and the deck-transformation
group attached to its projection.

The structure is purely a packaging of data from Mathlib:

* the total space `space` (written `X̃` in the docstrings);
* its `TopologicalSpace` instance;
* the covering projection `π : space → X`;
* the proof that `π` is a covering map (`IsCoveringMap π`);
* a `SimplyConnectedSpace space` instance.

Mathlib's `SimplyConnectedSpace` takes only `[TopologicalSpace X]` as an argument and
its class implies `PathConnectedSpace` (hence nonemptiness), so `PathConnectedSpace` and
`Nonempty` are not separate structure fields; they are derived below from simple
connectedness. No existence theorem for `UniversalCover X` is asserted here: that is a
separate topological project.

The deck transformation group is Mathlib's `deck U.π`, a subgroup of
`U.space ≃ₜ U.space`, equipped with its inherited group structure and its canonical
action on `U.space`.
-/
module

public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Covering.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section

set_option autoImplicit false

universe u

namespace RiemannSurface.Covering

/-- A universal cover of a topological space `X`.

The field `space` is the total space `X̃`, `π` is the covering projection, and
`simplyConnected` records that `X̃` is simply connected. Existence of such a cover is
not asserted here. -/
structure UniversalCover (X : Type u) [TopologicalSpace X] where
  /-- The total space `X̃` of the universal cover. -/
  space : Type u
  /-- The topology on the total space. -/
  [topologicalSpace : TopologicalSpace space]
  /-- The covering projection `π : X̃ → X`. -/
  π : space → X
  /-- The projection is a covering map. -/
  isCoveringMap : IsCoveringMap π
  /-- The total space `X̃` is simply connected. -/
  [simplyConnected : SimplyConnectedSpace space]

attribute [instance] UniversalCover.topologicalSpace UniversalCover.simplyConnected

/-- The total space of a universal cover is path connected, inherited from
`SimplyConnectedSpace`. -/
instance {X : Type u} [TopologicalSpace X] (U : UniversalCover X) :
    PathConnectedSpace U.space :=
  inferInstance

/-- The total space of a universal cover is nonempty, inherited from path
connectedness. -/
instance {X : Type u} [TopologicalSpace X] (U : UniversalCover X) :
    Nonempty U.space :=
  (inferInstance : PathConnectedSpace U.space).nonempty

/-- The deck transformation group of a universal cover: the group of
homeomorphisms of the total space `X̃` commuting with the projection `π`. -/
abbrev DeckTransformationGroup {X : Type u} [TopologicalSpace X]
    (U : UniversalCover X) : Type u :=
  deck U.π

/-- Deck transformations preserve the projection: `π (g • x̃) = π x̃`. -/
@[simp]
lemma UniversalCover.proj_smul {X : Type u} [TopologicalSpace X]
    (U : UniversalCover X) (g : DeckTransformationGroup U) (e : U.space) :
    U.π (g • e) = U.π e :=
  deck.proj_smul g e

end RiemannSurface.Covering

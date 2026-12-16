/-
# Weierstrass semigroups and gaps on a function field

This module defines the Weierstrass semigroup `H(p)` of pole orders at a place
`p : Place ℂ F`, its gap set, the Weierstrass-point predicate, and the hyperelliptic
predicate for a one-variable function field `F` over `ℂ`.

## Instantiation route

We use the concrete `Place ℂ F` route, on top of `Surface.lean`:

* `F` has the same function-field datum `[Field F] [Algebra ℂ F] [IsFunctionField ℂ F]`
  used to build the complex manifold `Place ℂ F` in
  `FLTForHuman/AlgebraicCurve/AbelJacobi/Surface.lean`;
* the order function is the existing `Place.ord` from
  `FLTForHuman/AlgebraicCurve/Defs/Place.lean`;
* the genus is the existing `AlgebraicCurve.genus ℂ F` from
  `FLTForHuman/AlgebraicCurve/Defs/CanonicalDivisor.lean`, using the
  `HasCanonicalDivisor` instance derived from `IsFunctionField` in `Surface.lean`.

The definitions are independent of any choice of manifold structure on `Place ℂ F`;
only the order function and the genus enter. For a fixed place `p` and `n : ℕ`, we say
that `n` is a pole order at `p` if there is a nonzero `f : F` which is regular away
from `p` and has a pole of exact order `n` at `p`:
`∀ q ≠ p, 0 ≤ q.ord f` and `p.ord f = -(n : ℤ)`. This is the standard Weierstrass
semigroup `H(p)`.

The gap set is truncated to `Finset.Icc 1 (2 * genus ℂ F)`; this is a finite
definition that does not require the Riemann–Roch gap theorem, and for a curve of
genus `g` the genuine gaps are contained in `{1, ..., 2g - 1}`. The
`IsHyperelliptic` predicate includes the standard restriction `2 ≤ genus ℂ F`, so it
does not misclassify genus `0` or `1` curves.
-/

import FLTForHuman.AlgebraicCurve.AbelJacobi.Surface

set_option autoImplicit false

noncomputable section

open AlgebraicCurve

namespace RiemannSurface.Weierstrass

/-- `n` is a pole order at `p` if some nonzero function `f : F` is regular away from
`p` and has a pole of exact order `n` at `p`. In order notation:
`∀ q ≠ p, 0 ≤ q.ord f` and `p.ord f = -(n : ℤ)`. -/
def IsPoleOrder (F : Type*) [Field F] [Algebra ℂ F]
    (p : Place ℂ F) (n : ℕ) : Prop :=
  ∃ f : F, f ≠ 0 ∧ (∀ q : Place ℂ F, q ≠ p → 0 ≤ q.ord f) ∧
    p.ord f = -(n : ℤ)

/-- The Weierstrass semigroup `H(p)` of pole orders at `p`, as an additive
submonoid of `ℕ`.

`0` is realized by the constant function `1`, and addition comes from multiplication
of functions: if `f` and `g` have pole orders `a` and `b` at `p` and are regular away
from `p`, then `f * g` has pole order `a + b` at `p` and is regular away from `p`,
using `Place.ord_mul`. -/
def weierstrassSemigroup (F : Type*) [Field F] [Algebra ℂ F]
    (p : Place ℂ F) : AddSubmonoid ℕ where
  carrier := { n | IsPoleOrder F p n }
  zero_mem' := by
    refine ⟨1, one_ne_zero, ?_, ?_⟩
    · intro q _
      simp [q.ord_one]
    · simp [p.ord_one]
  add_mem' := by
    rintro a b ⟨f, hf0, hfreg, hfp⟩ ⟨g, hg0, hgreg, hgp⟩
    refine ⟨f * g, mul_ne_zero hf0 hg0, ?_, ?_⟩
    · intro q hq
      rw [q.ord_mul hf0 hg0]
      exact add_nonneg (hfreg q hq) (hgreg q hq)
    · rw [p.ord_mul hf0 hg0, hfp, hgp]
      push_cast
      ring

@[simp]
lemma mem_weierstrassSemigroup_iff (F : Type*) [Field F] [Algebra ℂ F]
    (p : Place ℂ F) (n : ℕ) :
    n ∈ weierstrassSemigroup F p ↔ IsPoleOrder F p n := Iff.rfl

/-- The Weierstrass gap set of `p`: the integers in `{1, ..., 2 * genus ℂ F}` that
are not pole orders at `p`. This is the finite set of non-semigroup integers in the
truncation range; the true gap set of a genus-`g` curve is contained in
`{1, ..., 2g - 1}`, and its finiteness follows from Riemann–Roch. -/
noncomputable def weierstrassGaps (F : Type*) [Field F] [Algebra ℂ F]
    [IsFunctionField ℂ F] (p : Place ℂ F) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (2 * genus ℂ F)).filter fun n => n ∉ weierstrassSemigroup F p

/-- A place `p` is a Weierstrass point if its gap set differs from the generic gap
set `{1, ..., genus ℂ F}`. -/
def IsWeierstrassPoint (F : Type*) [Field F] [Algebra ℂ F]
    [IsFunctionField ℂ F] (p : Place ℂ F) : Prop :=
  weierstrassGaps F p ≠ Finset.Icc 1 (genus ℂ F)

/-- A function field is hyperelliptic if its genus is at least `2` and some place has
`2` as a pole order. The genus restriction `2 ≤ genus ℂ F` is included because the
naive condition on `2 ∈ H(p)` is not the standard hyperelliptic condition in genus
`0` or `1`. -/
def IsHyperelliptic (F : Type*) [Field F] [Algebra ℂ F]
    [IsFunctionField ℂ F] : Prop :=
  2 ≤ genus ℂ F ∧ ∃ p : Place ℂ F, (2 : ℕ) ∈ weierstrassSemigroup F p

end RiemannSurface.Weierstrass

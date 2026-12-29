/-
  The ramification index of a rational map at a place over `placeOfPoint a`.

  The pin node
  `AlgebraicCurve.Place.ramificationIndexAlong_eq_ord_sub_of_restrictAlong_eq_placeOfPoint`
  (`P2M/Sol/S_AlgebraicCurve_Place_ramificationIndexAlong_eq_ord_sub_of_restrictAlong_eq_placeOfPoint.lean`,
  41 lines, two declarations) is the valuation-theoretic core of the ℙ¹ dictionary:
  if `w` is a place of `F` over the point `a` of ℙ¹(K) (i.e.
  `w.restrictAlong φ hφ = placeOfPoint K a`), then the ramification index of a
  rational map `φ` at `w` is the valuation at `w` of `φ(X) - a`.  The proof is one
  application of `Place.ord_restrictAlong` to `X - a` and the pin's
  `RationalFunctionField.ord_placeOfPoint_algebraMap` at `Polynomial.X - C a`.

  Everything used is ported: `Place.restrictAlong`/`Place.ramificationIndexAlong`/
  `Place.ord_restrictAlong` are in `AlgebraicCurve/Defs/Correspondence.lean`,
  `RationalFunctionField.placeOfPoint` and
  `RationalFunctionField.ord_placeOfPoint_algebraMap` are in
  `AlgebraicCurve/P1/Dictionary.lean`.  The pin's `attribute [-instance]` /
  `attribute [-simp]` walls are `p2m` plumbing and are not transcribed (work order §5).

  The headline's statement is taken verbatim from the wrapper
  `Theorems/Thm_AlgebraicCurve_Place_ramificationIndexAlong_eq_ord_sub_of_restrictAlong_eq_placeOfPoint.lean`
  (https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AlgebraicCurve_Place_ramificationIndexAlong_eq_ord_sub_of_restrictAlong_eq_placeOfPoint.lean),
  which is the `S_` file's `solution` at the pin's name; the pin's private
  `solution_impl` helper stays `private`, as at the pin.

  **Wiring.**

  spec-pin: Theorems/Thm_AlgebraicCurve_Place_ramificationIndexAlong_eq_ord_sub_of_restrictAlong_eq_placeOfPoint.lean
  spec-pin: P2M/Sol/S_AlgebraicCurve_Place_ramificationIndexAlong_eq_ord_sub_of_restrictAlong_eq_placeOfPoint.lean
-/
module

public import FLTForHuman.AlgebraicCurve.Defs.Correspondence
public import FLTForHuman.AlgebraicCurve.Defs.RatFuncPlaces
public import FLTForHuman.AlgebraicCurve.P1.Dictionary
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

noncomputable section

namespace AlgebraicCurve

namespace Place

open AlgebraicCurve.RationalFunctionField

/-- The pin's private proof body: `ord_restrictAlong` at `X - a`, rewritten through
`ord_placeOfPoint_algebraMap` at `Polynomial.X - C a`. -/
private theorem solution_impl
    {K F : Type*} [Field K] [Field F] [Algebra K F] [DecidableEq (RatFunc K)]
    (φ : RatFunc K →ₐ[K] F) (hφ : φ.toRingHom.IsIntegral)
    (w : AlgebraicCurve.Place K F) (a : K)
    (hwa : w.restrictAlong φ hφ = AlgebraicCurve.RationalFunctionField.placeOfPoint K a) :
    (AlgebraicCurve.Place.ramificationIndexAlong φ w : ℤ) =
      w.ord (φ (RatFunc.X : RatFunc K) - algebraMap K F a) := by

  have key := AlgebraicCurve.Place.ord_restrictAlong φ hφ w
    ((RatFunc.X : RatFunc K) - algebraMap K (RatFunc K) a)

  rw [map_sub, AlgHom.commutes] at key

  rw [hwa] at key

  have hpoly : (RatFunc.X : RatFunc K) - algebraMap K (RatFunc K) a =
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C a) := by
    simp [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [hpoly, ord_placeOfPoint_algebraMap a (Polynomial.X_sub_C_ne_zero a)] at key

  simp only [Polynomial.rootMultiplicity_X_sub_C_self, Nat.cast_one, mul_one] at key
  exact key.symm

/-- At a place of `F` lying over `placeOfPoint a`, the ramification index of a rational
map is the valuation of `X - a`.  Statement verbatim from
`Theorems/Thm_AlgebraicCurve_Place_ramificationIndexAlong_eq_ord_sub_of_restrictAlong_eq_placeOfPoint.lean`. -/
theorem ramificationIndexAlong_eq_ord_sub_of_restrictAlong_eq_placeOfPoint
    {K F : Type*} [Field K] [Field F] [Algebra K F] [DecidableEq (RatFunc K)]
    (φ : RatFunc K →ₐ[K] F) (hφ : φ.toRingHom.IsIntegral)
    (w : AlgebraicCurve.Place K F) (a : K)
    (hwa : w.restrictAlong φ hφ = AlgebraicCurve.RationalFunctionField.placeOfPoint K a) :
    (AlgebraicCurve.Place.ramificationIndexAlong φ w : ℤ) =
      w.ord (φ (RatFunc.X : RatFunc K) - algebraMap K F a) :=
  solution_impl φ hφ w a hwa

end Place

end AlgebraicCurve

end

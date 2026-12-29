/-
  Compatibility module for the Hermite reduction of integral 2x2 matrices.

  The mathematics moved to `FLTForHuman/Modular/Algebra/SpecialLinearGroupHermite.lean`
  so the Hermite-normal-form machinery lives in the pure algebraic layer.  The
  declarations keep their root `Matrix`/`Matrix.S06W2` names.
-/
module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD

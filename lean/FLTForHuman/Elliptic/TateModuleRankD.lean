/-
# The Tate module of a divisible group of rank `d`

Let `M` be an abelian group whose `pⁿ`-torsion has `(pⁿ)^d` elements and on which multiplication by
`p` is onto.  Then the Tate module `lim M[pⁿ]` is a finite free `ℤ_[p]`-module of rank `d`.

The block lives in `FLTForHuman/Elliptic/TateModule.lean`, namespace `TateModule.RankD`, next to
the construction it is stated about: that module is upstream of this one, so the rank-two tail
there cites the block at `d := 2`, and the block cannot be stated behind the import it is cited
across.  This module keeps `FLTForHuman.Elliptic.TateModuleRankD` importable for its consumers;
the declarations, and their `spec-pin:` wire to the two
`S_ModularCurve_moduleFinite…_tateModule_j{One,H}.lean` files, are in that module.
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Positivity

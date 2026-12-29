/-
The pin source of the 86-line leaf `ModularCurve.periodAlongOf_apply_eq_sub_of_hasDerivAt`, recorded
here and nowhere else: no module of the port is statement-checked against it, and the leaf counts as
ported.

Why there is no module of its own. The row — "the integral of a cusp form along a segment is the
difference of a primitive's values" — is ported as `ModularCurve.periodAlongOf_eq_sub`, together with
its helpers `hasDerivAt_affine` and `segmentPoint_eq_of_mem`, where the period vocabulary lives. It is
statement-checked there, against the pin source that carries the same prelude verbatim. The leaf's own
wrapper restates that prelude with the coercion written `(τ : ℂ)` where the prelude writes `↑τ`, so it
holds no statement the port does not already carry; a second declaration under its name would
duplicate the mathematics to satisfy a file, which is what this record is for.

  spec-pin: Theorems/Thm_ModularCurve_periodAlongOf_apply_eq_sub_of_hasDerivAt.lean
  spec-pin: P2M/Sol/S_ModularCurve_periodAlongOf_apply_eq_sub_of_hasDerivAt.lean
-/
module


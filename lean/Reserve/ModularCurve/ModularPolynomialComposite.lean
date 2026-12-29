/-
  Pins for the composite-level statements the FFG Phi refactor took out of
  `ModularPolynomialUniquenessIrreducible`.

  Two classes. **Live elsewhere**: `ModularPolynomialData.eq_all` is declared in
  `ModularPolynomialHasseDescent`, and `evalSymm_of_prime`/`natDegree_coeff_le` in
  `ModularEquation.Split`; they are claimed here only because those modules carry no wire
  of their own for them. **Retired**: `phiIrreducible_all` is the corollary
  `data.toAdjoin = minpoly ℚ⟮jq⟯ (jqN N)` of `toAdjoin_eq_minpoly_all` followed by
  `minpoly.irreducible`, so the pin's hypothesis is redundant and no declaration is
  expected; `phiIrreducible_of_prime` is its prime-level form, and `exists_phiIrreducible`
  is superseded by the canonical datum `dataMinpoly N` with its wrapper
  `nonempty_modularPolynomialData`. The empty body is what keeps `frontier.py` from
  bringing the retirements back as porting work.

  spec-pin: Theorems/Thm_ModularCurve_ModularPolynomialData_eq_all.lean   -- live: ModularPolynomialHasseDescent
  spec-pin: Theorems/Thm_ModularCurve_ModularPolynomialData_evalSymm_of_prime.lean   -- live: ModularEquation.Split
  spec-pin: Theorems/Thm_ModularCurve_ModularPolynomialData_natDegree_coeff_le.lean   -- live: ModularEquation.Split
  spec-pin: P2M/Sol/S_ModularCurve_ModularPolynomialData_natDegree_coeff_le.lean   -- live: ModularEquation.Split
  spec-pin: Theorems/Thm_ModularCurve_phiIrreducible_all.lean   -- retired
  spec-pin: P2M/Sol/S_ModularCurve_phiIrreducible_all.lean   -- retired, comparable copy
  spec-pin: Theorems/Thm_ModularCurve_phiIrreducible_of_prime.lean   -- retired
  spec-pin: Theorems/Thm_ModularCurve_exists_phiIrreducible.lean   -- retired
-/
module


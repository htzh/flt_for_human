/-
  The Eisenstein comparison `G_ofTau_eq` and the resulting `g₂`/`g₃` of `ofTau τ`.

  The pin node `PeriodPair.g2_ofTau_and_g3_ofTau`
  (`P2M/Sol/S_PeriodPair_g2_ofTau_and_g3_ofTau.lean`, 47 lines, four declarations)
  expresses the Weierstrass invariants of the pair `(τ, 1)` through the Riemann zeta
  values `ζ(4)`, `ζ(6)` and the mathlib Eisenstein series `E₄`, `E₆`.  The engine row
  is `G_ofTau_eq`: `(ofTau τ).G k = 2 * ζ(k) * E hk τ` for `k ≥ 3`, i.e. the pin's
  `riemannZeta` normalisation of the lattice Eisenstein sum, proved by reindexing
  `ℤ × ℤ` through `finTwoArrowEquiv` and applying
  `EisensteinSeries.tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries`.

  `G_ofTau_eq` itself is **not** restated here: the statement is already public as
  `PeriodPair.G_ofTau_eq` in `FLTForHuman/Elliptic/PeriodPair/Discriminant.lean`, and
  the pin's four-row file is one subject with it.  This module imports that row and
  keeps only the two consequences and the headline, which is why it declares three of
  the pin's four rows.

  **Wiring.**

  spec-pin: Theorems/Thm_PeriodPair_g2_ofTau_and_g3_ofTau.lean
  spec-pin: P2M/Sol/S_PeriodPair_g2_ofTau_and_g3_ofTau.lean
-/
module

public import FLTForHuman.Elliptic.PeriodPair.Basic
public import FLTForHuman.Elliptic.PeriodPair.Discriminant
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

@[expose] public section

noncomputable section

open UpperHalfPlane ModularForm EisensteinSeries Complex
open scoped MatrixGroups PeriodPair Real Topology

namespace PeriodPair

namespace EisensteinBridge

open Complex UpperHalfPlane

theorem g₂_ofTau (τ : ℍ) : (ofTau τ).g₂ = (120 * riemannZeta 4) * E₄ τ := by
  rw [PeriodPair.g₂, G_ofTau_eq (by norm_num : 3 ≤ 4)]; push_cast; ring

theorem g₃_ofTau (τ : ℍ) : (ofTau τ).g₃ = (280 * riemannZeta 6) * E₆ τ := by
  rw [PeriodPair.g₃, G_ofTau_eq (by norm_num : 3 ≤ 6)]; push_cast; ring

end EisensteinBridge

/-- `g₂` and `g₃` of the period pair `(τ, 1)` in terms of `ζ(4)`, `ζ(6)` and the
Eisenstein series `E₄`, `E₆`.  Statement verbatim from
`Theorems/Thm_PeriodPair_g2_ofTau_and_g3_ofTau.lean`. -/
theorem g2_ofTau_and_g3_ofTau (τ : UpperHalfPlane) :
    (PeriodPair.ofTau τ).g₂ = 120 * riemannZeta 4 * ModularForm.E₄ τ ∧
      (PeriodPair.ofTau τ).g₃ = 280 * riemannZeta 6 * ModularForm.E₆ τ :=
  ⟨EisensteinBridge.g₂_ofTau τ, EisensteinBridge.g₃_ofTau τ⟩

end PeriodPair

end

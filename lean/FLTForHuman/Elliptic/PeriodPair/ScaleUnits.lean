/-
  The two `PeriodPair.scale` laws that the elliptic-point counting consumes:
  `℘` is homogeneous of degree `-2` under `L ↦ L.scale α`, and the scale map is
  injective on lattices unless the curve has `j = 0` or `j = 1728`
  (`α ^ 4 = 1 ∨ g₂ = 0` and `α ^ 6 = 1 ∨ g₃ = 0`).

  Two pin nodes share this subject and are one module:

  * `PeriodPair.weierstrassP_scale`
    (`P2M/Sol/S_PeriodPair_weierstrassP_scale.lean`, 22 lines, one declaration) —
    the tsum-level computation from `latticeEquiv_symm_apply` and `scale_ω₁`/`scale_ω₂`;
  * `PeriodPair.scale_lattice_eq_of_pow_four_eq_one_or_g2_eq_zero`
    (`P2M/Sol/S_PeriodPair_scale_lattice_eq_of_pow_four_eq_one_or_g2_eq_zero.lean`,
    47 lines, four declarations) — `G_scale`, `g₂_scale`, `g₃_scale` and the
    `g₂`/`g₃`-equality criterion `lattice_eq_of_g2_eq_of_g3_eq`.

  **Reuse.**  The pin's `G_scale`/`g₂_scale`/`g₃_scale` rows are not transcribed: their
  statements are already public, verbatim, in `FLTForHuman/Elliptic/PeriodPair/Lattice.lean`
  (`PeriodPair.G_scale`, `PeriodPair.g₂_scale`, `PeriodPair.g₃_scale`, same proof
  text, imported here), and the pin's three copies exist only so that `S_`'s own
  proof of `solution` can name them — no statement of the two headlines below mentions
  them.  Likewise `PeriodPair.lattice_eq_of_g2_eq_of_g3_eq` is imported from
  `FLTForHuman/Elliptic/PeriodPair/InvariantsTorsion.lean` rather than re-proved.

  **Wiring.**

  spec-pin: Theorems/Thm_PeriodPair_weierstrassP_scale.lean
  spec-pin: P2M/Sol/S_PeriodPair_weierstrassP_scale.lean
  spec-pin: Theorems/Thm_PeriodPair_scale_lattice_eq_of_pow_four_eq_one_or_g2_eq_zero.lean
  spec-pin: P2M/Sol/S_PeriodPair_scale_lattice_eq_of_pow_four_eq_one_or_g2_eq_zero.lean
-/
module

public import FLTForHuman.Elliptic.PeriodPair.InvariantsTorsion
public import FLTForHuman.Elliptic.PeriodPair.Lattice

@[expose] public section

noncomputable section

open scoped PeriodPair UpperHalfPlane

namespace PeriodPair

/-- `℘` is homogeneous of degree `-2` under the rescaling `L ↦ L.scale α`.
Statement verbatim from `Theorems/Thm_PeriodPair_weierstrassP_scale.lean`. -/
theorem weierstrassP_scale (L : PeriodPair) (α : ℂˣ) (z : ℂ) :
    (L.scale α).weierstrassP ((α : ℂ) * z) = ((α : ℂ) ^ 2)⁻¹ * L.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP,
    ← (L.scale α).latticeEquivProd.symm.toEquiv.tsum_eq,
    ← L.latticeEquivProd.symm.toEquiv.tsum_eq, ← tsum_mul_left]
  congr 1 with p
  simp only [LinearEquiv.coe_toEquiv, latticeEquiv_symm_apply, scale_ω₁, scale_ω₂]
  rw [show (α : ℂ) * z - ((p.1 : ℂ) * (α * L.ω₁) + p.2 * (α * L.ω₂)) =
      α * (z - (p.1 * L.ω₁ + p.2 * L.ω₂)) by ring,
    show ((p.1 : ℂ) * (α * L.ω₁) + p.2 * (α * L.ω₂)) = α * (p.1 * L.ω₁ + p.2 * L.ω₂) by ring,
    mul_pow, mul_pow, one_div, one_div, one_div, one_div, mul_inv, mul_inv, mul_sub]

/-- If `α ^ 4 = 1` or `g₂ = 0`, and `α ^ 6 = 1` or `g₃ = 0`, then rescaling the period
pair by `α` does not change the lattice.  Statement verbatim from
`Theorems/Thm_PeriodPair_scale_lattice_eq_of_pow_four_eq_one_or_g2_eq_zero.lean`. -/
theorem scale_lattice_eq_of_pow_four_eq_one_or_g2_eq_zero (L : PeriodPair) (α : ℂˣ)
    (h₂ : (α : ℂ) ^ 4 = 1 ∨ L.g₂ = 0) (h₃ : (α : ℂ) ^ 6 = 1 ∨ L.g₃ = 0) :
    (L.scale α).lattice = L.lattice := by
  apply PeriodPair.lattice_eq_of_g2_eq_of_g3_eq
  · rw [g₂_scale]
    rcases h₂ with h | h
    · rw [h, inv_one, one_mul]
    · rw [h, mul_zero]
  · rw [g₃_scale]
    rcases h₃ with h | h
    · rw [h, inv_one, one_mul]
    · rw [h, mul_zero]

end PeriodPair

end

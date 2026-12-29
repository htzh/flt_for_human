/-
  The Tate point lies on its Weierstrass curve.

    The Tate parametrization's point `(pointX q u, pointY q u)` satisfies the Tate curve's equation
    `y² + xy = x³ + a₄ x + a₆` for `|q| < 1` and `u` outside the lattice — the identity that makes the
    Tate curve the canonical model of a `q`-parametrized elliptic curve.

  FLT provenance, pinned `aa2d8b3`:
  `Theorems/Thm_TateCurve_equation_pointX_pointY.lean` and `P2M/Sol/S_TateCurve_equation_pointX_pointY.lean`.

  ## Port deltas

  None.  The pin's `solution` is a two-line application of
  `TateCurve.equation_pointX_pointY_of_defectCoeff_eq_zero` (`TateCurve/SeriesIdentities.lean`) at
  `TateCurve.defectCoeff_eq_zero` (`TateCurve/QShift.lean`), both already in the port with the pin's
  statements; the transcription is verbatim.

  spec-pin: Theorems/Thm_TateCurve_equation_pointX_pointY.lean
  spec-pin: P2M/Sol/S_TateCurve_equation_pointX_pointY.lean
-/
module

public import FLTForHuman.TateCurve.QShift
public import FLTForHuman.TateCurve.SeriesIdentities

@[expose] public section

set_option autoImplicit false



noncomputable section

namespace TateCurveEquation

end TateCurveEquation

theorem TateCurve.equation_pointX_pointY {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] {q u : K} (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) (hu0 : u ≠ 0) (hu : ∀ n : ℤ, q ^ n * u ≠ 1) : pointY q u ^ 2 + pointX q u * pointY q u = pointX q u ^ 3 + a₄ q * pointX q u + a₆ q :=
  TateCurve.equation_pointX_pointY_of_defectCoeff_eq_zero
    (fun _v hv0 hv1 _N hN => TateCurve.defectCoeff_eq_zero hv0 hv1 hN) hq0 hq hu0 hu

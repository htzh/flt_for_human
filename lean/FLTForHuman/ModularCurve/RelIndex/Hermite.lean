/-
  Compatibility module for the Hermite normal form of `Γ₀(N)`-cosets.

  The mathematics moved to `FLTForHuman/Modular/Algebra/Hermite.lean`; this file
  re-exports the declarations under the historical `ModularCurve.RelIndex` names.
-/
module

public import FLTForHuman.Modular.Algebra.Hermite -- shake: keep

@[expose] public section

set_option autoImplicit false

namespace ModularCurve

namespace RelIndex

export Modular.Algebra (
  dMul det_dMul dMul_eq exists_hermite hδ hA hB hD hermite_spec
  hA_pos hB_nonneg hB_lt hD_pos hA_mul_hD dMul_eq_hermite
  nA nB nD nA_cast nB_cast nD_cast nA_ne_zero nD_ne_zero nB_lt_nD nA_mul_nD
  mul_inv_mem_Gamma0_of_hermite_eq
)

end RelIndex

end ModularCurve

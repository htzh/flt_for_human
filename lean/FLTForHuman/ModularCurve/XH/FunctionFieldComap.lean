/-
The level dictionary for the `X_H` function field.

`XH/FunctionField.lean` builds the `q`-expansion field `xHFunctionFieldC K M H` as
`qExpFunctionFieldC K (CohCarrier.GammaH M H)`, and its "top at level `t`" variant
`xHTopFunctionFieldC K M H t` as `qExpFunctionFieldC K (Γ_H(M) ∩ Γ₀(t))`.  This module lands the
one comparison the dictionary needs between the two levels `M` and `Mℓ`:

* `ModularCurve.xHTopFunctionFieldC_mul_eq_xHFunctionField_comap_unitsMap`:
  `xHTopFunctionFieldC ℚ M H (M * ℓ) = xHFunctionField (M * ℓ) (H.comap unitsMap)`.

The proof is the `Γ_H` level dictionary `CohCarrier.gammaH_inf_gamma0_mul_eq_gammaH_comap_unitsMap`
(`ModularForms/CohCarrier/GammaHAlgebra.lean`) read through the defining equation of
`xHTopFunctionFieldC`: no field theory is involved, and no statement about `qExpFunctionFieldC`
itself is used beyond its definition.

**Why this is a sibling module, not a row of `XH/FunctionField.lean`.**  The identification with the
`unitsMap`-comap quotient is a statement about the *level dictionary* — about which subgroup of
`SL(2, ℤ)` the `q`-expansion field is attached to — not about the field's construction; its whole
content is the subgroup equality, and it belongs next to the group-theoretic rows that prove it.
`XH/FunctionField.lean` is imported by 54 modules and holds only the pin's `Definitions/` block;
keeping the level comparison out of it keeps that block a definitional vocabulary and this one the
place where levels are compared.

Port notes (order HDH2).

* **Transcription.** The pin's `S_` file is 17 lines: the `solution` row and nothing else, so this
  module makes exactly one declaration and it is the wrapper's published name.  The pin's namespace
  label `P2MW.S_…` comes off and `ModularCurve` is the subject namespace; `p2m_exact_reverting` is
  `p2m` plumbing and is not transcribed.
* **`check_port`.** 1 declaration, matched to `Theorems/…:10-13`.
* **Reuse.** The pin's three-line proof is transcribed verbatim; the only imported row is the
  `Γ_H` dictionary itself (`CohCarrier.gammaH_inf_gamma0_mul_eq_gammaH_comap_unitsMap`, order
  HDH2's append to `ModularForms/CohCarrier/GammaHAlgebra.lean`), which is the same file the pin
  imports its `Thm_CohCarrier_gammaH_inf_…` from.

References (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_xHTopFunctionFieldC_mul_eq_xHFunctionField_comap_unitsMap.lean>

spec-pin: Theorems/Thm_ModularCurve_xHTopFunctionFieldC_mul_eq_xHFunctionField_comap_unitsMap.lean
spec-pin: P2M/Sol/S_ModularCurve_xHTopFunctionFieldC_mul_eq_xHFunctionField_comap_unitsMap.lean
-/
module

public import FLTForHuman.ModularCurve.XH.FunctionField
public import FLTForHuman.ModularForms.CohCarrier.GammaHAlgebra

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped MatrixGroups

namespace ModularCurve

theorem xHTopFunctionFieldC_mul_eq_xHFunctionField_comap_unitsMap (M ℓ : ℕ) [NeZero M] [NeZero ℓ]
    (H : Subgroup (ZMod M)ˣ) :
    ModularCurve.xHTopFunctionFieldC ℚ M H (M * ℓ) =
      ModularCurve.xHFunctionField (M * ℓ) (H.comap (ZMod.unitsMap (dvd_mul_right M ℓ))) := by
  show ModularCurve.qExpFunctionFieldC ℚ (CohCarrier.GammaH M H ⊓ CongruenceSubgroup.Gamma0 (M * ℓ)) =
    ModularCurve.qExpFunctionFieldC ℚ (CohCarrier.GammaH (M * ℓ) (H.comap (ZMod.unitsMap (dvd_mul_right M ℓ))))
  rw [CohCarrier.gammaH_inf_gamma0_mul_eq_gammaH_comap_unitsMap]

end ModularCurve

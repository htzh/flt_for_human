/-
The constant case of `intSeriesC`, shared by `X1/CoeffMap.lean`.

`intSeriesC_C` was previously defined in `X1/DiamondCorrespondence.lean`, forcing
`X1/CoeffMap.lean` to import the whole diamond/Hecke correspondence chain just to use it.
It now lives in this small Hecke-free module.  This is a move, not a copy.
-/
module

public import FLTForHuman.ModularCurve.X1.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open HahnSeries

namespace ModularCurve

/-- A constant power series maps to the corresponding constant Laurent series. -/
theorem intSeriesC_C (K : Type*) [Field K] (z : ℤ) :
    intSeriesC K (PowerSeries.C z) = HahnSeries.C (z : K) := by
  rw [intSeriesC, PowerSeries.map_C, ofPowerSeries_C]
  simp

end ModularCurve

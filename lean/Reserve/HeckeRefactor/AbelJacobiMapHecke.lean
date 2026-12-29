/-
# The `ℓ`-Hecke row on divisors of `X_H(M)`

`exists_mapDomain_heckeDivHBar`: for a degree-zero exponent `c` there is an exponent
`c'` with `mapDomain pt c' = heckeDivHBar α β (mapDomain pt c)`, whose period sum differs
from the transposed `T_ℓ` of that of `c` by a period.

This row was previously the last section of `Period/AbelJacobiMap.lean`.  It is split out
because it is a genuine Hecke input: `AbelJacobiMap` itself is the Hecke-free Abel–Jacobi
assembly, while this row imports `Period.HeckeAbelJacobi`.

The tracking note is `lean/topics/hecke/TOPIC-period-comparison-decoupling.md`.
-/
module

public import FLTForHuman.ModularCurve.Period.AbelJacobiMap
public import Reserve.HeckeRefactor.HeckeAbelJacobi

@[expose] public section

set_option autoImplicit false

set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicCurve Filter
open scoped Manifold ContDiff MatrixGroups ModularForm Topology TensorProduct

namespace ModularCurve
namespace AbelJacobiMap

open PeriodSum

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
variable (D : placeDictionary M H)

/-- **The `ℓ`-Hecke row on divisors.** For a degree-zero exponent `c` there is an exponent `c'`
with `mapDomain pt c' = heckeDivHBar α β (mapDomain pt c)`, whose period sum differs from the
transposed `T_ℓ` of that of `c` by a period.

This is the pin's `ComplexPlaceDictionaryOf.exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf`
at `ℓ ∤ M` (its `U_ℓ` clause is not needed here), read through the three abbreviations this module
works in: `periodSum` is the pin's `aj` (`periodSum_apply` is `rfl`), `segAt τ` is
`periodAlongOf Γ I τ`, and `ΛH` is `periodLatticeOf Γ_H(M)`. -/
theorem exists_mapDomain_heckeDivHBar (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime)
    (h0 : ModularCurve.HeckeBetaHDefined M H ℓ)
    (hα : ModularCurve.HeckeAlphaHBarIntegral ℂ M H ℓ)
    (hβ : ModularCurve.HeckeBetaHBarIntegral ℂ M H ℓ)
    [AlgebraicCurve.HasPrincipalDivisors ℂ
      (ModularCurve.laurentBaseChange ℂ (ModularCurve.xHTopFunctionFieldC ℚ M H (M * ℓ)))]
    (c : UpperHalfPlane →₀ ℤ)
    (hdeg : Divisor.degree (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) = 0) :
    ∃ c' : UpperHalfPlane →₀ ℤ,
      Finsupp.mapDomain D.pt c' =
          ModularCurve.heckeDivHBar (L := ℂ) hα hβ
            (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) ∧
        ∀ (hℓM : ¬ ℓ ∣ M),
          periodSum c' -
              (CuspForm.heckeTLinH 2 hℓ hℓM).dualMap (periodSum c) ∈ ΛH M H := by
  obtain ⟨c', hc', hT, -⟩ :=
    ModularCurve.ComplexPlaceDictionaryOf.exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf
      M H D ℓ hℓ h0 hα hβ c hdeg
  exact ⟨c', hc', fun hℓM => hT hℓM⟩

end AbelJacobiMap
end ModularCurve

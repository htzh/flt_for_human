/-
# The modular curve `X_H(M)`

The three abbreviations the modular Abel–Jacobi interface works in, and the curve facts they carry:

* `XH M H` — the complex function field of `X_H(M)`, i.e. the base change `ℂ ⊗_ℚ qExpFunctionFieldC`
  of the `q`-expansion field of `Γ_H(M)`;
* `SH M H` — the weight-two cusp forms on `Γ_H(M)`, the dual of the space of holomorphic
  differentials of `X_H(M)`;
* `ΛH M H` — the period lattice, the `ℤ`-span of the segment periods `∫_I^{γ I}` of the deck group.

`X_H(M)` is a curve over `ℂ` because `j = E₄³/Δ` is a transcendental generator of finite degree
(`HeckeAbelJacobiH.exists_transcendental_xH`), which is also why every one of its places has degree
one — the fact that makes `degree (mapDomain pt c) = Σ c` hold, and with it the whole divisor/period
dictionary of the modular curve.

These are the pin's three abbreviations of the modular instance of the uniformization interface,
stated over the port's own data rather than in the interface's vocabulary, so that a consumer of the
modular curve does not import the general curve's period theory.
-/
import FLTForHuman.AlgebraicCurve.AbelJacobi.Surface
import FLTForHuman.ModularCurve.Period.HeckeAbelJacobi
import FLTForHuman.ModularForms.EichlerShimura.PeriodOf

set_option autoImplicit false

noncomputable section

open AlgebraicCurve UpperHalfPlane

open scoped MatrixGroups

namespace ModularCurve

/-- The complex function field of `X_H(M)`. -/
abbrev XH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) : Type :=
  ↥(laurentBaseChange ℂ (xHFunctionField M H))

/-- The weight-two cusp forms on `Γ_H(M)`. -/
abbrev SH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) : Type :=
  CuspForm (CohCarrier.GammaH M H) 2

/-- The period lattice of `X_H(M)`: the `ℤ`-span of the segment periods of the deck group. -/
abbrev ΛH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) : Submodule ℤ (Module.Dual ℂ (SH M H)) :=
  periodLatticeOf (CohCarrier.GammaH M H)

/-- `X_H(M)` is a one-variable function field over `ℂ`: `j` is a transcendental generator of finite
degree. This is the instance the whole curve dictionary of `X_H(M)` rests on. -/
instance isFunctionField_XH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) : IsFunctionField ℂ (XH M H) :=
  ⟨HeckeAbelJacobiH.exists_transcendental_xH M H⟩

/-- `X_H(M)` is a curve over `ℂ`. -/
theorem isCurveOver_XH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) : IsCurveOver ℂ (XH M H) :=
  HeckeAbelJacobiH.isCurveOver_xH M H

/-- Hence `X_H(M)` has principal divisors of degree zero. -/
theorem hasPrincipalDivisors_XH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    HasPrincipalDivisors ℂ (XH M H) := by
  have hcov : IsCurveOver ℂ (XH M H) := isCurveOver_XH M H
  exact hcov.hasPrincipalDivisors

/-- Every place of `X_H(M)` has degree one. -/
theorem deg_eq_one_XH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (v : Place ℂ (XH M H)) : v.deg = 1 :=
  HeckeAbelJacobiH.deg_pt_eq_one M H v

/-- **The degree of a `mapDomain` along `ℍ` is the sum of its coefficients.** At `X_H(M)` this is
the statement that every place has degree one. -/
theorem degree_mapDomain_pt (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H))
    (c : ℍ →₀ ℤ) : Divisor.degree (Finsupp.mapDomain D.pt c) = c.sum fun _ n => n :=
  HeckeAbelJacobiH.degree_mapDomain_pt D c

end ModularCurve

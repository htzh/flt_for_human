/-
# The modular curve `X_H(M)`

The three abbreviations the modular Abel–Jacobi interface works in, and the curve facts they carry:

* `XH M H` — the complex function field of `X_H(M)`, i.e. the base change `ℂ ⊗_ℚ qExpFunctionFieldC`
  of the `q`-expansion field of `Γ_H(M)`;
* `SH M H` — the weight-two cusp forms on `Γ_H(M)`, the dual of the space of holomorphic
  differentials of `X_H(M)`;
* `ΛH M H` — the period lattice, the `ℤ`-span of the segment periods `∫_I^{γ I}` of the deck group.

`X_H(M)` is a curve over `ℂ` because `j = E₄³/Δ` is a transcendental generator of finite degree
(`exists_transcendental_xH`), which is also why every one of its places has degree one — the fact
that makes `degree (mapDomain pt c) = Σ c` hold, and with it the whole divisor/period dictionary of
the modular curve.

These are the pin's three abbreviations of the modular instance of the uniformization interface,
stated over the port's own data rather than in the interface's vocabulary, so that a consumer of the
modular curve does not import the general curve's period theory.

This module is Hecke-free: the curve/field facts that had been parked in
`Period/HeckeAbelJacobi.lean` (`exists_transcendental_xH`, `isCurveOver_xH`,
`deg_pt_eq_one`, `degree_mapDomain_pt`) are now defined here, directly from the Hecke-free
`Γ_H` base, the `q`-expansion function-field base change, and the place dictionary.
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.Surface
public import FLTForHuman.AlgebraicCurve.Defs.IsCurveOver
public import FLTForHuman.AlgebraicCurve.IsCurveOver.Transcendental
public import FLTForHuman.ModularCurve.ComplexPlaceDictionaryOf
public import FLTForHuman.ModularCurve.X1.FunctionFieldBaseChange
public import FLTForHuman.ModularCurve.XH.FunctionField
public import FLTForHuman.Modular.Algebra.GammaH
public import FLTForHuman.ModularForms.EichlerShimura.PeriodOf

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups

namespace ModularCurve

/-- The complex function field of `X_H(M)`. -/
abbrev XH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) : Type :=
  ↥(laurentBaseChange ℂ (xHFunctionField M H))

/-- The complex function field of the top curve `X_H(M) ∩ X_0(t)`. -/
abbrev XHTop (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (t : ℕ) : Type :=
  ↥(laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H t))

/-- The weight-two cusp forms on `Γ_H(M)`. -/
abbrev SH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) : Type :=
  CuspForm (CohCarrier.GammaH M H) 2

/-- The period lattice of `X_H(M)`: the `ℤ`-span of the segment periods of the deck group. -/
abbrev ΛH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) : Submodule ℤ (Module.Dual ℂ (SH M H)) :=
  periodLatticeOf (CohCarrier.GammaH M H)

/-- `X_H(M)` has a transcendental generator of finite degree over `ℂ`, namely `j`. -/
theorem exists_transcendental_xH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    ∃ x : laurentBaseChange ℂ (xHFunctionField M H), Transcendental ℂ x ∧
      FiniteDimensional
        (IntermediateField.adjoin ℂ
          ({x} : Set (laurentBaseChange ℂ (xHFunctionField M H))))
        (laurentBaseChange ℂ (xHFunctionField M H)) :=
  ModularCurve.JOneES.exists_transcendental_finiteDimensional_laurentBaseChange ℂ
    (CohCarrier.GammaH M H) (CohCarrier.translation_mem_GammaH M H)

/-- `X_H(M)` is a curve over `ℂ`. -/
theorem isCurveOver_xH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    IsCurveOver ℂ (laurentBaseChange ℂ (xHFunctionField M H)) := by
  obtain ⟨x, hx, hfin⟩ := exists_transcendental_xH M H
  have := hfin
  have halg : Algebra.IsAlgebraic
      (IntermediateField.adjoin ℂ
        ({x} : Set (laurentBaseChange ℂ (xHFunctionField M H))))
      (laurentBaseChange ℂ (xHFunctionField M H)) := Algebra.IsAlgebraic.of_finite _ _
  have := halg
  have hsep : Algebra.IsSeparable
      (IntermediateField.adjoin ℂ
        ({x} : Set (laurentBaseChange ℂ (xHFunctionField M H))))
      (laurentBaseChange ℂ (xHFunctionField M H)) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact AlgebraicCurve.isCurveOver_of_transcendental hx hfin hsep

/-- Every place of `X_H(M)` has degree one. -/
theorem deg_pt_eq_one (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (v : Place ℂ (laurentBaseChange ℂ (xHFunctionField M H))) : v.deg = 1 :=
  haveI := isCurveOver_xH M H
  IsCurveOver.deg_eq_one_of_isAlgClosed v

/-- `X_H(M)` is a one-variable function field over `ℂ`: `j` is a transcendental generator of finite
degree. This is the instance the whole curve dictionary of `X_H(M)` rests on. -/
instance isFunctionField_XH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) : IsFunctionField ℂ (XH M H) :=
  ⟨exists_transcendental_xH M H⟩

/-- `X_H(M)` is a curve over `ℂ`. -/
theorem isCurveOver_XH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) : IsCurveOver ℂ (XH M H) :=
  isCurveOver_xH M H

/-- Hence `X_H(M)` has principal divisors of degree zero. -/
theorem hasPrincipalDivisors_XH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    HasPrincipalDivisors ℂ (XH M H) := by
  have hcov : IsCurveOver ℂ (XH M H) := isCurveOver_XH M H
  exact hcov.hasPrincipalDivisors

/-- `X_H(M) ∩ X_0(Mℓ)` has a transcendental generator of finite degree over `ℂ`. -/
theorem exists_transcendental_XHTop (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (ℓ : ℕ) [NeZero ℓ] :
    ∃ x : XHTop M H (M * ℓ), Transcendental ℂ x ∧
      FiniteDimensional
        (IntermediateField.adjoin ℂ ({x} : Set (XHTop M H (M * ℓ))))
        (XHTop M H (M * ℓ)) := by
  have : NeZero (M * ℓ) := ⟨mul_ne_zero (NeZero.ne M) (NeZero.ne ℓ)⟩
  have hT : ModularGroup.T ∈ CohCarrier.GammaH M H ⊓ Gamma0 (M * ℓ) := by
    refine Subgroup.mem_inf.mpr ⟨CohCarrier.translation_mem_GammaH M H, ?_⟩
    rw [CongruenceSubgroup.Gamma0_mem]
    simp [ModularGroup.T]
  have : (CohCarrier.GammaH M H ⊓ Gamma0 (M * ℓ)).FiniteIndex := by
    refine Subgroup.finiteIndex_of_le (H := Gamma1 (M * ℓ)) (le_inf ?_ (Gamma1_in_Gamma0 _))
    exact (Gamma1_le_of_dvd (dvd_mul_right M ℓ)).trans (CohCarrier.Gamma1_le_GammaH M H)
  exact ModularCurve.JOneES.exists_transcendental_finiteDimensional_laurentBaseChange ℂ
    (CohCarrier.GammaH M H ⊓ Gamma0 (M * ℓ)) hT

/-- `X_H(M) ∩ X_0(Mℓ)` is a curve over `ℂ`. -/
instance isCurveOver_XHTop (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (ℓ : ℕ) [NeZero ℓ] : IsCurveOver ℂ (XHTop M H (M * ℓ)) := by
  obtain ⟨x, hx, hfin⟩ := exists_transcendental_XHTop M H ℓ
  have := hfin
  have halg : Algebra.IsAlgebraic
      (IntermediateField.adjoin ℂ ({x} : Set (XHTop M H (M * ℓ))))
      (XHTop M H (M * ℓ)) :=
    Algebra.IsAlgebraic.of_finite _ _
  have := halg
  have hsep : Algebra.IsSeparable
      (IntermediateField.adjoin ℂ ({x} : Set (XHTop M H (M * ℓ))))
      (XHTop M H (M * ℓ)) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact AlgebraicCurve.isCurveOver_of_transcendental hx hfin hsep

/-- `X_H(M) ∩ X_0(Mℓ)` has principal divisors of degree zero. -/
theorem hasPrincipalDivisors_XHTop (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (ℓ : ℕ) [NeZero ℓ] : HasPrincipalDivisors ℂ (XHTop M H (M * ℓ)) := by
  have hcov : IsCurveOver ℂ (XHTop M H (M * ℓ)) := isCurveOver_XHTop M H ℓ
  exact hcov.hasPrincipalDivisors

/-- Every place of `X_H(M)` has degree one. -/
theorem deg_eq_one_XH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (v : Place ℂ (XH M H)) : v.deg = 1 :=
  deg_pt_eq_one M H v

/-- **The degree of a `mapDomain` along `ℍ` is the sum of its coefficients.** At `X_H(M)` this is
the statement that every place has degree one. -/
theorem degree_mapDomain_pt (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H))
    (c : ℍ →₀ ℤ) : Divisor.degree (Finsupp.mapDomain D.pt c) = c.sum fun _ n => n := by
  classical
  induction c using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [Finsupp.mapDomain_add, map_add, Finsupp.mapDomain_single, ih,
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Divisor.degree_single, deg_pt_eq_one]
    simp

end ModularCurve

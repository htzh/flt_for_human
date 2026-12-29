/-
  The multiplier is determined by the period-plus-Petersson membership.

  Let `Γ ≤ SL(2, ℤ)` be a finite-index congruence subgroup containing `-1`, `c : ℍ →₀ ℤ`
  a finitely supported integer divisor, `F : ℍ → ℂ` meromorphic with a unitary multiplier
  `χ : Γ → ℂ` and nonzero cusp limits, and suppose the orders of `F` match `c` and for a
  weight-two cusp form `f` the functional
  `g ↦ ∑ τ, c τ · periodAlongOf Γ I τ g + I · ∫ petersson 2 f g`
  lies in `periodLatticeOf Γ`.  Then `χ γ = exp (2πi Re (periodOf Γ γ f))` for every
  `γ ∈ Γ`.

  The proof is the pin's: `CuspFormMultiplier` produces a cusp form `k` with multiplier
  `exp (2πi Re (periodOf Γ γ k))`, `PeriodPeterssonLattice` (row `256`) places the
  `k`-period-plus-Petersson functional in `periodLatticeOf Γ`, and subtracting the two
  functionals puts `I · ∫ petersson 2 (f - k) g` in `periodLatticeOf Γ` for all `g`.
  Riemann bilinear integrality (`RiemannBilinearPairing`, row `391`) then gives an integer
  `m` with `Re (periodOf Γ γ (f - k)) = m`, so the two multipliers differ by the `2πi`
  period `exp (2πi m) = 1` of an integral real period.

  The helpers are the pin's small Petersson integrability and linearity lemmas; the
  integrability comes from the public `SmoothedReciprocityOf.integrableOn_petersson`
  (`MultiplierPeriod.lean`) rather than being re-proved.  The remaining helpers are
  private, so the checker diffs only the headline.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_multiplier_eq_exp_of_periodAlongOf_add_petersson_mem_periodLatticeOf.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_multiplier_eq_exp_of_periodAlongOf_add_petersson_mem_periodLatticeOf.lean

  **Wiring.**

  spec-pin: Theorems/Thm_ModularCurve_multiplier_eq_exp_of_periodAlongOf_add_petersson_mem_periodLatticeOf.lean
  spec-pin: P2M/Sol/S_ModularCurve_multiplier_eq_exp_of_periodAlongOf_add_petersson_mem_periodLatticeOf.lean
-/
module

public import Reserve.ModularConverseAbel.ModularCurve.Period.PeriodPeterssonLattice
public import Reserve.ModularConverseAbel.ModularCurve.Period.CuspFormMultiplier
public import Reserve.ModularConverseAbel.ModularForms.EichlerShimura.RiemannBilinearPairing
public import Reserve.HeckeRefactor.PeterssonPeriodPairing
public import Mathlib.NumberTheory.ModularForms.Bounds
public import Mathlib.NumberTheory.ModularForms.Petersson

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open UpperHalfPlane MeasureTheory
open scoped MatrixGroups Topology

namespace ModularCurve
namespace ReciprocityThirdFirstAssemblyOf

abbrev FS (Γ : Subgroup SL(2, ℤ)) : Set ℍ :=
  FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]

private theorem integrable_petersson (f g : CuspForm Γ 2) :
    Integrable (petersson 2 f g) (volume.restrict (FS Γ)) :=
  ModularCurve.SmoothedReciprocityOf.integrableOn_petersson f g

omit [Γ.FiniteIndex] in

private theorem petersson_sub_left_apply (f k g : CuspForm Γ 2) (τ : ℍ) :
    petersson 2 (⇑(f - k)) g τ = petersson 2 f g τ - petersson 2 k g τ := by
  simp only [petersson, FunLike.coe_sub, Pi.sub_apply, map_sub]
  ring

private theorem integral_petersson_sub_left (f k g : CuspForm Γ 2) :
    (∫ τ in FS Γ, petersson 2 (⇑(f - k)) g τ) =
      (∫ τ in FS Γ, petersson 2 f g τ) - ∫ τ in FS Γ, petersson 2 k g τ := by
  rw [← integral_sub (integrable_petersson f g) (integrable_petersson k g)]
  congr 1
  funext τ
  exact petersson_sub_left_apply f k g τ

omit [Γ.FiniteIndex] in

private theorem cexp_two_pi_I_intCast (m : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
  rw [show (2 * Real.pi * Complex.I * (m : ℂ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

end ReciprocityThirdFirstAssemblyOf
end ModularCurve

open ModularCurve.ReciprocityThirdFirstAssemblyOf in
open Classical in
theorem ModularCurve.multiplier_eq_exp_of_periodAlongOf_add_petersson_mem_periodLatticeOf
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hneg : (-1 : SL(2, ℤ)) ∈ Γ)
    (hΓ : CongruenceSubgroup.IsCongruenceSubgroup Γ) (c : UpperHalfPlane →₀ ℤ)
    (F : ℍ → ℂ) (χ : Γ → ℂ) (f : CuspForm Γ 2)
    (hF : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ))
    (hχ : ∀ (γ : Γ) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) = χ γ * F τ)
    (hunit : ∀ γ : Γ, ‖χ γ‖ = 1)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L))
    (hord : ∀ τ : ℍ, ∃ n : ℤ,
      meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) = (n : WithTop ℤ) ∧
        2 * n = (Nat.card (MulAction.stabilizer Γ τ) : ℤ) *
          c.sum (fun τ' m =>
            if ∃ γ : Γ, (γ : SL(2, ℤ)) • τ' = τ then m else 0))
    (hf : ∃ Λ ∈ ModularCurve.periodLatticeOf Γ, ∀ g : CuspForm Γ 2,
      (c.sum fun τ n => n • ModularCurve.periodAlongOf Γ UpperHalfPlane.I τ) g +
        Complex.I * (∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ,
          UpperHalfPlane.petersson 2 ⇑f ⇑g τ) = Λ g) :
    ∀ γ : Γ,
      χ γ = Complex.exp (2 * Real.pi * Complex.I * ((ModularCurve.periodOf Γ γ f).re : ℂ)) := by
  obtain ⟨k, hk⟩ :=
    ModularCurve.exists_cuspForm_multiplier_eq_exp_periodOf_of_norm_eq_one Γ hneg hΓ c F χ hF hχ hunit hcusp hord
  have hχ' : ∀ (γ : Γ) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) =
      Complex.exp (2 * Real.pi * Complex.I * ((ModularCurve.periodOf Γ γ k).re : ℂ)) * F τ := by
    intro γ τ
    rw [hχ γ τ, hk γ]
  obtain ⟨Λ₁, hΛ₁, h₁⟩ :=
    ModularCurve.periodAlongOf_add_petersson_mem_periodLatticeOf_of_multiplier_eq_exp
      Γ hneg c F k hF hχ' hcusp hord
  obtain ⟨Λ, hΛ, h⟩ := hf
  have hmem : ∃ Λ' ∈ ModularCurve.periodLatticeOf Γ, ∀ g : CuspForm Γ 2,
      Complex.I * (∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ,
        UpperHalfPlane.petersson 2 (⇑(f - k)) ⇑g τ) = Λ' g := by
    refine ⟨Λ - Λ₁, sub_mem hΛ hΛ₁, fun g => ?_⟩
    have e1 := h g
    have e2 := h₁ g
    rw [LinearMap.sub_apply, ← e1, ← e2]
    change Complex.I * (∫ τ in FS Γ, petersson 2 (⇑(f - k)) g τ) = _
    rw [integral_petersson_sub_left f k g]
    change Complex.I * ((∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ, petersson 2 f g τ) -
        ∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ, petersson 2 k g τ) = _
    ring
  intro γ
  obtain ⟨m, hm⟩ :=
    (ModularCurve.petersson_mem_periodLatticeOf_iff_re_periodOf_int Γ hΓ hneg (f - k)).mp hmem γ
  have hre : (ModularCurve.periodOf Γ γ f).re = (ModularCurve.periodOf Γ γ k).re + (m : ℝ) := by
    rw [map_sub, Complex.sub_re] at hm
    linarith
  rw [hk γ, hre]
  push_cast
  rw [mul_add, Complex.exp_add, cexp_two_pi_I_intCast m, mul_one]

end

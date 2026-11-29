/-
  The Dirichlet coefficients of a narrow ray class L-function and the completed L-function.

  For an ideal `𝔣` of `𝓞 K`, a ray class `C` and `n : ℕ`, `rayZetaCoeff 𝔣 C n` counts the integral
  ideals of norm `n` that are coprime to `𝔣` and lie in `C`; `rayZeta 𝔣 C` is its Dirichlet series,
  `rayClassLSeries 𝔣 χ` the finite sum `∑_C χ(C) · rayZeta 𝔣 C` over the ray classes, and
  `completedRayL 𝔣 χ S` the completed L-function

    `(|disc_K| · N𝔣)^{s/2} · Γ_ℝ(s)^{r₁ − |S|} · Γ_ℝ(s+1)^{|S|} · Γ_ℂ(s)^{r₂} · rayClassLSeries 𝔣 χ`.

  The Γ-factor splits at the real places according to the parity set `S`, so the functional equation
  is stated with no shift: `s ↦ 1 − s` exchanges the `Γ_ℝ(s)` and `Γ_ℝ(s+1)` groups up to `S`.

  Source (pinned `aa2d8b3`), transcribed whole:
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Definitions/Def_NumberField_CompletedRayL.lean>

  spec-pin: Definitions/Def_NumberField_CompletedRayL.lean
-/
import FLTForHuman.NumberTheory.NumberField.RayClass.NarrowRayClassGroup
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

set_option autoImplicit false

open NumberField NumberField.InfinitePlace Complex NumberField.RayClass nonZeroDivisors

namespace NumberField.RayClassLSeries

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

def rayZetaCoeff (𝔣 : Ideal (𝓞 K)) (C : NarrowRayClassGroup K 𝔣) (n : ℕ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n ∧
    ∃ hc : FractionalIdeal.mk0 K I ∈ coprimeToModulus K 𝔣,
      NarrowRayClassGroup.mk K 𝔣 ⟨FractionalIdeal.mk0 K I, hc⟩ = C}

def rayZeta (𝔣 : Ideal (𝓞 K)) (C : NarrowRayClassGroup K 𝔣) (s : ℂ) : ℂ :=
  LSeries (fun n ↦ rayZetaCoeff K 𝔣 C n) s

def rayClassLSeries (𝔣 : Ideal (𝓞 K)) (χ : NarrowRayClassGroup K 𝔣 →* ℂ) (s : ℂ) : ℂ :=
  ∑' C : NarrowRayClassGroup K 𝔣, χ C * rayZeta K 𝔣 C s

def completedRayL (𝔣 : Ideal (𝓞 K)) (χ : NarrowRayClassGroup K 𝔣 →* ℂ)
    (S : Finset {w : InfinitePlace K // IsReal w}) (s : ℂ) : ℂ :=
  ((|(discr K : ℝ)| * (Ideal.absNorm 𝔣 : ℝ) : ℝ) : ℂ) ^ (s / 2) *
    Gammaℝ s ^ (nrRealPlaces K - S.card) * Gammaℝ (s + 1) ^ S.card *
    Gammaℂ s ^ nrComplexPlaces K * rayClassLSeries K 𝔣 χ s

end

end NumberField.RayClassLSeries

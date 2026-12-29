/-
  The character data of a narrow ray class character: parity, primitivity, Gauss sums.

  `χ` is a character of `NarrowRayClassGroup K 𝔣`. This module fixes the three predicates the
  analytic theory of `χ`'s L-function is stated with, and the Gauss sum its functional equation
  carries.

  * `chiIdeal`, `chiFin`, `signAt`, `addChar` — `χ` read on a fractional ideal; its finite part on
    `𝓞 K ⧸ 𝔣`; the sign of a real embedding; and the additive character of `𝓞 K ⧸ 𝔣` attached to an
    element of `K` (the trace pairing).
  * `IsParity S` — for every integer `α ≠ 0` of `K` with `α ≡ 1 mod 𝔣`, the value of `χ` on the
    class of `(α)` is the product of the signs of `α` over the real places in `S`. This is the
    condition under which the functional equation carries `Γ_ℝ(s+1)` at exactly the places of `S`.
  * `IsPrimitiveMod` — for every strictly larger `𝔣'` there is `α ≠ 0` with `α ≡ 1 mod 𝔣'`, totally
    positive at every real embedding, whose class has `χ ≠ 1`: `χ` does not factor through a smaller
    modulus.
  * `gaussSumAt h𝔣 S y` — the Gauss sum `∑ χ(a) · addChar(a y)` over `𝓞 K ⧸ 𝔣`, in the normalisation
    that pairs with the discriminant; `IsGaussDatum y` is the trace condition
    (`Tr(α y) ∈ ℤ` for `α ∈ 𝔣`) plus the non-vanishing of `χ` on `(y)`, under which the completed
    L-function's functional equation has root constant `(-i)^|S| · gaussSumAt / √(N𝔣)`.
  * `isParity_one_empty`, `isPrimitiveMod_top` — the trivial character is of parity `∅`, and the unit
    modulus is primitive.

  Source (pinned `aa2d8b3`), transcribed whole:
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Definitions/Def_NumberField_RayCharacterData.lean>

-/
module

public import FLTForHuman.NumberTheory.NumberField.RayClass.CharacterData
public import FLTForHuman.NumberTheory.NumberField.RayClass.NarrowRayClassGroup
public import Mathlib.RingTheory.DedekindDomain.Different

@[expose] public section
open NumberField.RayClass
open scoped Classical nonZeroDivisors

set_option autoImplicit false

noncomputable section

/- SHELF COPY -- imported by nothing.

Unused by the row and by every identified consumer of the row (the two cyclotomic density nodes consume
the headline only; the out-of-cone Artin-L consumer in `spec/` consumes the definitions only). These
declarations were reachable from no live declaration in the silo, so they were moved here to keep
`CompletedRayL` to what the row uses. -/

noncomputable section

namespace NumberField.RayClassCharacter

variable (K : Type) [Field K] [NumberField K]
variable (𝔣 : Ideal (𝓞 K)) (χ : NarrowRayClassGroup K 𝔣 →* ℂ)
def IsPrimitiveMod : Prop :=
  ∀ 𝔣' : Ideal (𝓞 K), 𝔣 ≤ 𝔣' → 𝔣' ≠ 𝔣 →
    ∃ α : 𝓞 K, α ≠ 0 ∧ α - 1 ∈ 𝔣' ∧ (∀ τ : K →+* ℝ, 0 < τ (α : K)) ∧
      chiIdeal K 𝔣 χ ((Ideal.span {α} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 ∧
      chiIdeal K 𝔣 χ ((Ideal.span {α} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 1

end NumberField.RayClassCharacter

namespace NumberField.RayClassCharacter

variable (K : Type) [Field K] [NumberField K]
variable (𝔣 : Ideal (𝓞 K)) (χ : NarrowRayClassGroup K 𝔣 →* ℂ)
theorem isParity_one_empty : IsParity K 𝔣 (1 : NarrowRayClassGroup K 𝔣 →* ℂ) ∅ := by
  intro α hα h1
  have hne : ((Ideal.span {α} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero, Ideal.span_singleton_eq_bot]
    exact hα
  have hcop : Units.mk0 _ hne ∈ coprimeToModulus K 𝔣 := by
    have h := principalUnit_mem_coprimeToModulus K hα h1
    rw [mem_coprimeToModulus_iff] at h ⊢
    intro v hv
    have := h v hv
    rwa [principalUnit_val] at this
  rw [chiIdeal, dite_eq_left hne, dite_eq_left hcop, MonoidHom.one_apply, signAt,
    Finset.prod_empty]

end NumberField.RayClassCharacter

namespace NumberField.RayClassCharacter

variable (K : Type) [Field K] [NumberField K]
variable (𝔣 : Ideal (𝓞 K)) (χ : NarrowRayClassGroup K 𝔣 →* ℂ)
theorem isPrimitiveMod_top (χ' : NarrowRayClassGroup K ⊤ →* ℂ) : IsPrimitiveMod K ⊤ χ' := by
  intro 𝔣' hle hne
  exact absurd (top_le_iff.mp hle) hne

end NumberField.RayClassCharacter

/-
  Consumer zone: the **out-of-cone** ray class statements.

  Two statements of the ray class L-function were *stated* — not proved, not delivered — on
  2026-11-28, and have been moved here, out of the `FLTForHuman` library, on the decision that the
  second consumer is **not deliverable at this time and is not on the D–S critical path**:

  * `exists_completedRayL_functionalEquation_of_primitive` — Hecke's functional equation for a
    primitive narrow ray class character, with a nonzero root number
    `W = (-i)^|S| · gaussSumAt / √(N𝔣)`. This is the abelian Artin-L column's row (283 pin lines); it
    is not needed by anything in the D–S cone.
  * `exists_isGaussDatum` — the trace-conditioned Gauss datum, a premise of the statement above
    (one pin row). It is also a premise of nothing in the D–S cone.

  Both are kept as **statements with `sorry` bodies**: they fix the interfaces and are verbatim at
  their pin's names, but they are *not* delivery, carry no `spec-pin` wire, and nothing may be priced
  off them. Nothing in the library imports this file.

  Source (pinned `aa2d8b3`):
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_NumberField_exists_completedRayL_functionalEquation_of_primitive.lean>,
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_NumberField_exists_isGaussDatum.lean>.

-/
import FLTForHuman.NumberTheory.NumberField.RayClass.CharacterData
import FLTForHuman.NumberTheory.NumberField.CompletedRayL.Defs

set_option autoImplicit false

open NumberField NumberField.InfinitePlace NumberField.RayClass
  NumberField.RayClassCharacter NumberField.RayClassLSeries

open scoped Classical

noncomputable section

namespace NumberField

universe u

/-- Hecke's functional equation for primitive narrow ray class characters, with root number `W`.
Its content is the Gauss sum (`gaussSumAt`, nonvanishing) and the archimedean bookkeeping between
`rayClassLSeries` and `completedRayL`, including the `s (s - 1)` removal of the pole in the
trivial-character case. **Statement only; the proof is out of the D–S cone and is not owed here.** -/
theorem exists_completedRayL_functionalEquation_of_primitive (K : Type u) [Field K]
    [NumberField K] (𝔣 : Ideal (𝓞 K)) (h𝔣 : 𝔣 ≠ ⊥)
    (χ : NarrowRayClassGroup K 𝔣 →* ℂ) (S : Finset {w : InfinitePlace K // w.IsReal})
    (hpar : ∀ (α : 𝓞 K) (hα : α ≠ 0) (hc : principalUnit K α hα ∈ coprimeToModulus K 𝔣),
      α - 1 ∈ 𝔣 →
        χ (NarrowRayClassGroup.mk K 𝔣 ⟨principalUnit K α hα, hc⟩) =
          ∏ w ∈ S, ((SignType.sign (embedding_of_isReal w.2 (α : K)) : ℤ) : ℂ))
    (hprim : ∀ 𝔣' : Ideal (𝓞 K), 𝔣 ≤ 𝔣' → 𝔣' ≠ 𝔣 →
      ∃ (α : 𝓞 K) (hα : α ≠ 0) (hc : principalUnit K α hα ∈ coprimeToModulus K 𝔣),
        α - 1 ∈ 𝔣' ∧ (∀ τ : K →+* ℝ, 0 < τ (α : K)) ∧
          χ (NarrowRayClassGroup.mk K 𝔣 ⟨principalUnit K α hα, hc⟩) ≠ 1) :
    ∃ (W : ℂ) (Λ Λ' : ℂ → ℂ), W ≠ 0 ∧ Differentiable ℂ Λ ∧ Differentiable ℂ Λ' ∧
      (∀ s : ℂ, 1 < s.re →
        Λ s = (if χ = 1 then s * (s - 1) else 1) * completedRayL K 𝔣 χ S s ∧
        Λ' s = (if χ = 1 then s * (s - 1) else 1) *
          completedRayL K 𝔣 ((starRingEnd ℂ).toMonoidHom.comp χ) S s) ∧
      (∀ s : ℂ, Λ (1 - s) = W * Λ' s) := by
  sorry

/-- A Gauss datum exists for every character and modulus. **Statement only; out of the D–S cone.** -/
theorem exists_isGaussDatum (K : Type) [Field K] [NumberField K] (𝔣 : Ideal (𝓞 K))
    (h𝔣 : 𝔣 ≠ ⊥) (χ : NarrowRayClassGroup K 𝔣 →* ℂ) :
    ∃ y : K, IsGaussDatum K 𝔣 χ y := by
  sorry

end NumberField

end

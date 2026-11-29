/-
  The L-function obligations of a narrow ray class character, for the two consumers.

  `χ` is a character of `NarrowRayClassGroup K 𝔣` with parity set `S`, and `rayClassLSeries 𝔣 χ` its
  Dirichlet series (`CompletedRayL/Defs.lean`). Two statements are owed, and they are the only ones
  consumers use.

  * `exists_differentiable_eq_rayClassLSeries_of_ne_one` — entireness of the Dirichlet series for
    `χ ≠ 1`. This is the analytic input to the prime-sum estimates over ideals of a cyclotomic field.
  * `exists_completedRayL_functionalEquation_of_primitive` — Hecke's functional equation for the
    completed L-function of a primitive `χ`, with a nonzero root number `W`. This is the input to the
    functional equation of the abelian Artin L-functions.

  The module also carries the obligation the first one reduces to, and the proof of that reduction.

  * `HasCommonPole 𝔣` — every per-class Dirichlet series `rayZeta 𝔣 C` is an entire function plus one
    and the same pole function. This is exactly the shape of the Dedekind zeta's per-class theory: a
    completed partial zeta has no poles beyond those given by the two constant terms of its functional
    equation, and the two are independent of the class, so they assemble into a single `pole`.
  * `exists_differentiable_of_commonPole` — the reduction, with no `sorry`: given the decomposition
    and `χ ≠ 1`, the class sum is entire, because the pole term factors out and the character sums to
    zero over the ray class group. This is where the whole analytic content of entireness sits.

  So the first consumer needs `HasCommonPole` and nothing else; the second needs, in addition, the
  Gauss-sum non-vanishing `exists_isGaussDatum`-adjacent arithmetic and the archimedean bookkeeping
  that passes from `rayClassLSeries` to `completedRayL`.

  Source (pinned `aa2d8b3`):
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_NumberField_exists_differentiable_eq_rayClassLSeries_of_ne_one.lean>,
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_NumberField_exists_completedRayL_functionalEquation_of_primitive.lean>,
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_NumberField_exists_isGaussDatum.lean>.

  spec-pin: Theorems/Thm_NumberField_exists_differentiable_eq_rayClassLSeries_of_ne_one.lean
  spec-pin: P2M/Sol/S_NumberField_exists_differentiable_eq_rayClassLSeries_of_ne_one.lean
  spec-pin: Theorems/Thm_NumberField_exists_completedRayL_functionalEquation_of_primitive.lean
  spec-pin: P2M/Sol/S_NumberField_exists_completedRayL_functionalEquation_of_primitive.lean
  spec-pin: Theorems/Thm_NumberField_exists_isGaussDatum.lean
  spec-pin: P2M/Sol/S_NumberField_exists_isGaussDatum.lean
-/
import FLTForHuman.NumberTheory.NumberField.RayClass.CharacterData
import FLTForHuman.NumberTheory.NumberField.CompletedRayL.Defs

set_option autoImplicit false

open NumberField NumberField.InfinitePlace NumberField.RayClass
  NumberField.RayClassCharacter NumberField.RayClassLSeries

open scoped Classical

noncomputable section

namespace NumberField

/-- The obligation behind entireness of a narrow ray class L-series: every per-class Dirichlet series
`rayZeta 𝔣 C` is an entire function `g C` plus **one and the same** pole function, off `s = 0, 1`.
The two exceptional points are those of the completed functional equation, `s ↦ 1 - s`. -/
def HasCommonPole (K : Type) [Field K] [NumberField K] (𝔣 : Ideal (𝓞 K)) : Prop :=
  ∃ (g : NarrowRayClassGroup K 𝔣 → ℂ → ℂ) (pole : ℂ → ℂ),
    (∀ C, Differentiable ℂ (g C)) ∧
      ∀ (C : NarrowRayClassGroup K 𝔣) (s : ℂ), s ≠ 0 → s ≠ 1 → rayZeta K 𝔣 C s = g C s + pole s

/-- The reduction: from `HasCommonPole` and `χ ≠ 1`, the L-series is entire. The pole term is
`(∑_C χ C) · pole`, and `∑_C χ C = 0` over a finite group for a nontrivial character.

`rayClassLSeries` is a finite sum over the ray class group — finiteness is the definition layer's
`finite` — so the sum is a `Finset.sum` and the argument is termwise. -/
theorem exists_differentiable_of_commonPole (K : Type) [Field K] [NumberField K]
    (𝔣 : Ideal (𝓞 K)) (h𝔣 : 𝔣 ≠ ⊥)
    (χ : NarrowRayClassGroup K 𝔣 →* ℂ) (hχ : χ ≠ 1)
    (g : NarrowRayClassGroup K 𝔣 → ℂ → ℂ) (hg : ∀ C, Differentiable ℂ (g C))
    (pole : ℂ → ℂ)
    (hdec : ∀ (C : NarrowRayClassGroup K 𝔣) (s : ℂ), s ≠ 0 → s ≠ 1 →
      rayZeta K 𝔣 C s = g C s + pole s) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      ∀ s : ℂ, 1 < s.re → G s = rayClassLSeries K 𝔣 χ s := by
  classical
  have : Fintype (NarrowRayClassGroup K 𝔣) :=
    @Fintype.ofFinite _ (RayClass.finite K h𝔣)
  have hsum : ∑ C, χ C = 0 := by
    have hex : ∃ g₀, χ g₀ ≠ 1 := by
      by_contra h
      push Not at h
      exact hχ (MonoidHom.ext h)
    obtain ⟨g₀, hg₀⟩ := hex
    have hbij : ∑ C, χ (g₀ * C) = ∑ C, χ C :=
      Fintype.sum_equiv (Equiv.mulLeft g₀) _ _ (fun _ => rfl)
    simp only [map_mul] at hbij
    rw [← Finset.mul_sum] at hbij
    exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hbij, sub_self] :
      (χ g₀ - 1) * ∑ C, χ C = 0)).resolve_left (sub_ne_zero.mpr hg₀)
  refine ⟨fun s => ∑ C, χ C * g C s, ?_, ?_⟩
  · simpa using Differentiable.fun_sum (u := (Finset.univ : Finset (NarrowRayClassGroup K 𝔣)))
      (fun C _ => (hg C).const_mul (χ C))
  · intro s hs
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
    have hstep : rayClassLSeries K 𝔣 χ s = ∑ C, χ C * g C s := by
      rw [rayClassLSeries, tsum_fintype]
      calc ∑ C, χ C * rayZeta K 𝔣 C s
          = ∑ C, χ C * (g C s + pole s) :=
              Finset.sum_congr rfl fun C _ => by rw [hdec C s hs0 hs1]
        _ = ∑ C, (χ C * g C s + χ C * pole s) :=
              Finset.sum_congr rfl fun C _ => by rw [mul_add]
        _ = ∑ C, χ C * g C s + ∑ C, χ C * pole s := by rw [Finset.sum_add_distrib]
        _ = ∑ C, χ C * g C s + (∑ C, χ C) * pole s := by rw [← Finset.sum_mul]
        _ = ∑ C, χ C * g C s := by rw [hsum, zero_mul, add_zero]
    exact hstep.symm

/-- Entireness of the non-trivial narrow ray class L-series. The proof is the reduction above; the
one missing input is `HasCommonPole`, which is the per-class functional equation in the normalisation
that makes the two constant terms class-independent. -/
theorem exists_differentiable_eq_rayClassLSeries_of_ne_one (K : Type) [Field K] [NumberField K]
    (𝔣 : Ideal (𝓞 K)) (h𝔣 : 𝔣 ≠ ⊥)
    (χ : NarrowRayClassGroup K 𝔣 →* ℂ) (hχ : χ ≠ 1)
    (S : Finset {w : InfinitePlace K // w.IsReal}) (hpar : IsParity K 𝔣 χ S) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s = rayClassLSeries K 𝔣 χ s := by
  obtain ⟨g, pole, hg, hdec⟩ := (show HasCommonPole K 𝔣 from sorry)
  exact exists_differentiable_of_commonPole K 𝔣 h𝔣 χ hχ g hg pole hdec

universe u

/-- Hecke's functional equation for primitive narrow ray class characters, with root number `W`.
Its content beyond `HasCommonPole` is the Gauss sum (`gaussSumAt`, nonvanishing) and the archimedean
bookkeeping between `rayClassLSeries` and `completedRayL`, including the `s (s - 1)` removal of the
pole in the trivial-character case. -/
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

/-- A Gauss datum exists for every character and modulus. -/
theorem exists_isGaussDatum (K : Type) [Field K] [NumberField K] (𝔣 : Ideal (𝓞 K))
    (h𝔣 : 𝔣 ≠ ⊥) (χ : NarrowRayClassGroup K 𝔣 →* ℂ) :
    ∃ y : K, IsGaussDatum K 𝔣 χ y := by
  sorry

end NumberField

end

#print axioms NumberField.exists_differentiable_of_commonPole
#print axioms NumberField.exists_differentiable_eq_rayClassLSeries_of_ne_one
#print axioms NumberField.exists_completedRayL_functionalEquation_of_primitive
#print axioms NumberField.exists_isGaussDatum

/-
  The L-function obligation of a narrow ray class character, for the **D–S consumer**.

  `χ` is a character of `NarrowRayClassGroup K 𝔣` with parity set `S`, and `rayClassLSeries 𝔣 χ` its
  Dirichlet series (`CompletedRayL/Defs.lean`). One statement is owed here, and it is the only one
  the D–S cone consumes:

  * `exists_differentiable_eq_rayClassLSeries_of_ne_one` — entireness of the Dirichlet series for
    `χ ≠ 1`. This is the analytic input to the prime-sum estimates over ideals of a cyclotomic field.

  The module also carries the obligation the consumer reduces to, and the proof of that reduction.

  * `HasCommonPole 𝔣` — every per-class Dirichlet series `rayZeta 𝔣 C` is an entire function plus one
    and the same pole function, **on the half-plane `1 < s.re`**. This is the shape of the Dedekind
    zeta's per-class theory: a completed partial zeta has no poles beyond those given by the two
    constant terms of its functional equation, and the two are independent of the class, so they
    assemble into a single `pole`.

    The half-plane restriction is not cosmetic. `rayZeta` is an `LSeries`, i.e. a `tsum`, and a `tsum`
    is `0` where the coefficient family is not summable — in particular on `s.re < 0`, since the
    coefficients are not eventually zero. An identity required on all of `s ≠ 0, 1` would therefore
    put `g C + pole` and `g C' + pole` both equal to `0` on the open set `s.re < 0`, force `g C = g C'`
    for every pair of classes by the identity theorem, and hence force `rayZeta C = rayZeta C'` off
    `{0, 1}`, which is false. Stated over the convergence half-plane it is the true obligation, and it
    is the only range the consumer and the reduction use.
  * `exists_differentiable_of_commonPole` — the reduction, with no `sorry`: given the decomposition
    and `χ ≠ 1`, the class sum is entire, because the pole term factors out and the character sums to
    zero over the ray class group. This is where the whole analytic content of entireness sits.

  So the D–S consumer needs `HasCommonPole` and nothing else.

  **Not this module.** The second consumer of the ray class L-function — Hecke's functional equation
  for a primitive `χ` with a nonzero root number, and the Gauss-datum statement it consumes — is out
  of the D–S cone and is not deliverable at this time. It is not carried here.

  Source (pinned `aa2d8b3`):
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_NumberField_exists_differentiable_eq_rayClassLSeries_of_ne_one.lean>.

  spec-pin: Theorems/Thm_NumberField_exists_differentiable_eq_rayClassLSeries_of_ne_one.lean
  spec-pin: P2M/Sol/S_NumberField_exists_differentiable_eq_rayClassLSeries_of_ne_one.lean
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
`rayZeta 𝔣 C` is an entire function `g C` plus **one and the same** pole function, on the half-plane
`1 < s.re` where the Dirichlet series converges absolutely.

The half-plane is forced by the definition of `rayZeta` as an `LSeries` (`tsum`): where the family is
not summable the series is `0`, so a decomposition demanded on the whole punctured plane would make
all per-class series coincide off `{0, 1}` (see the module docstring). The two exceptional points
`s = 0`, `s = 1` of the completed functional equation `s ↦ 1 - s` are outside this half-plane, so no
separate exclusion is needed. -/
def HasCommonPole (K : Type) [Field K] [NumberField K] (𝔣 : Ideal (𝓞 K)) : Prop :=
  ∃ (g : NarrowRayClassGroup K 𝔣 → ℂ → ℂ) (pole : ℂ → ℂ),
    (∀ C, Differentiable ℂ (g C)) ∧
      ∀ (C : NarrowRayClassGroup K 𝔣) (s : ℂ), 1 < s.re → rayZeta K 𝔣 C s = g C s + pole s

/-- The reduction: from `HasCommonPole` and `χ ≠ 1`, the L-series is entire. The pole term is
`(∑_C χ C) · pole`, and `∑_C χ C = 0` over a finite group for a nontrivial character.

`rayClassLSeries` is a finite sum over the ray class group — finiteness is the definition layer's
`finite` — so the sum is a `Finset.sum` and the argument is termwise. -/
theorem exists_differentiable_of_commonPole (K : Type) [Field K] [NumberField K]
    (𝔣 : Ideal (𝓞 K)) (h𝔣 : 𝔣 ≠ ⊥)
    (χ : NarrowRayClassGroup K 𝔣 →* ℂ) (hχ : χ ≠ 1)
    (g : NarrowRayClassGroup K 𝔣 → ℂ → ℂ) (hg : ∀ C, Differentiable ℂ (g C))
    (pole : ℂ → ℂ)
    (hdec : ∀ (C : NarrowRayClassGroup K 𝔣) (s : ℂ), 1 < s.re →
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
    have hstep : rayClassLSeries K 𝔣 χ s = ∑ C, χ C * g C s := by
      rw [rayClassLSeries, tsum_fintype]
      calc ∑ C, χ C * rayZeta K 𝔣 C s
          = ∑ C, χ C * (g C s + pole s) :=
              Finset.sum_congr rfl fun C _ => by rw [hdec C s hs]
        _ = ∑ C, (χ C * g C s + χ C * pole s) :=
              Finset.sum_congr rfl fun C _ => by rw [mul_add]
        _ = ∑ C, χ C * g C s + ∑ C, χ C * pole s := by rw [Finset.sum_add_distrib]
        _ = ∑ C, χ C * g C s + (∑ C, χ C) * pole s := by rw [← Finset.sum_mul]
        _ = ∑ C, χ C * g C s := by rw [hsum, zero_mul, add_zero]
    exact hstep.symm

/-- Entireness of the non-trivial narrow ray class L-series. The proof is the reduction above; the
one missing input is `HasCommonPole` — the per-class functional equation, on the convergence
half-plane `1 < s.re`, in the normalisation that makes the two constant terms class-independent. -/
theorem exists_differentiable_eq_rayClassLSeries_of_ne_one (K : Type) [Field K] [NumberField K]
    (𝔣 : Ideal (𝓞 K)) (h𝔣 : 𝔣 ≠ ⊥)
    (χ : NarrowRayClassGroup K 𝔣 →* ℂ) (hχ : χ ≠ 1)
    (S : Finset {w : InfinitePlace K // w.IsReal}) (hpar : IsParity K 𝔣 χ S) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s = rayClassLSeries K 𝔣 χ s := by
  obtain ⟨g, pole, hg, hdec⟩ := (show HasCommonPole K 𝔣 from sorry)
  exact exists_differentiable_of_commonPole K 𝔣 h𝔣 χ hχ g hg pole hdec

end NumberField

end

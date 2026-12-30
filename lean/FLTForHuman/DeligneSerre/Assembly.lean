/-
  The complex-trace assembly (Deligne–Serre S8), the capstone of the weight-one
  unconditional slice.

  A compatible family of residual representations `ρbar` (one for every prime `ℓ`
  and every ring homomorphism `R →+* ZMod ℓ`, the hypothesis `hfam`) is glued into
  a single complex representation `ρ : G_ℚ →* GL₂(ℂ)` whose Frobenius traces and
  determinants are the prescribed `t p` and `d p`.

  The algebraic core is `DeligneSerre.exists_pair_complex_trace_frobenius_eq_of_forall_residual`
  in `AbstractTraceAssembly.lean`. It returns the two good lifts together with their
  residual factorizations. This wrapper chooses one Frobenius per good prime, upgrades
  the pointwise data to all places with the public Frobenius-conjugacy lemma, conjugates
  the two lifts, and patches the single missing prime `p = ℓ₀`.
-/
module

public import FLTForHuman.GaloisRep.Defs.FrobeniusTrace
public import FLTForHuman.GaloisRep.Defs.Ramification
public import FLTForHuman.GaloisRep.Defs.Residual
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Valuation.ValuationSubring

import FLTForHuman.DeligneSerre.AbstractTraceAssembly
import FLTForHuman.GaloisRep.ConjFromFrobenius
import FLTForHuman.GaloisRep.Prelude
import FLTForHuman.NumberTheory.FrobeniusAtPlace
import Mathlib.Tactic.ReduceModChar
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic

section

set_option autoImplicit false

set_option linter.style.haveILetI false

noncomputable section

open Polynomial
open scoped MatrixGroups

namespace DeligneSerre

private theorem factorsThroughFiniteLevel_of_comp {M N : Type} [Group M] [Group N]
    (q : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* M)
    (hq : GaloisFactorsThroughFiniteLevel q) (f : M →* N) :
    GaloisFactorsThroughFiniteLevel (f.comp q) := by
  obtain ⟨L, hL, hker⟩ := hq
  refine ⟨L, hL, fun σ hσ => ?_⟩
  rw [MonoidHom.comp_apply, hker σ hσ, map_one]

private theorem factorsThroughFiniteLevel_rangeRestrict {M : Type} [Group M]
    (q : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* M)
    (hq : GaloisFactorsThroughFiniteLevel q) :
    GaloisFactorsThroughFiniteLevel q.rangeRestrict := by
  obtain ⟨L, hL, hker⟩ := hq
  refine ⟨L, hL, fun σ hσ => ?_⟩
  exact Subtype.ext (hker σ hσ)

/-- **The complex-trace assembly (Deligne–Serre S8).** A compatible family of
residual representations `hfam` — one for every prime `ℓ` and every ring
homomorphism `R →+* ZMod ℓ`, with image of order dividing `m` and characteristic
polynomial of Frobenius given by `t p`, `d p` modulo `ℓ` — glues into a single
complex `GL₂` representation factoring through a finite level whose Frobenius
traces and determinants are `t p` and `d p`. -/
public theorem exists_galoisRep_complex_trace_frobenius_eq_of_forall_residual
    (N : ℕ) (R : Subalgebra ℤ ℂ) [Module.Finite ℤ R]
    (m : ℕ) (hm : 0 < m) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ m) (hζR : ζ ∈ R)
    (t d : ℕ → ℂ) (ht : ∀ p : ℕ, p.Prime → ¬ p ∣ N → t p ∈ R)
    (hd : ∀ p : ℕ, p.Prime → ¬ p ∣ N → d p ∈ R)
    (hfam : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (φ : R →+* ZMod ℓ),
      ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (ZMod ℓ),
        GaloisFactorsThroughFiniteLevel ρ ∧
        Nat.card (MonoidHom.range ρ) ∣ m ∧
        ∀ (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N), p ≠ ℓ →
          ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime p →
            (∀ σ ∈ A.inertiaSubgroupIn ℚ, ρ σ = 1) ∧
            ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, A.IsFrobeniusAt σ p →
              ((ρ σ : GL (Fin 2) (ZMod ℓ)) : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpoly =
                X ^ 2 - C (φ ⟨t p, ht p hp hpN⟩) * X + C (φ ⟨d p, hd p hp hpN⟩)) :
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) ℂ,
      GaloisFactorsThroughFiniteLevel ρ ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ N →
        ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime p →
          (∀ σ ∈ A.inertiaSubgroupIn ℚ, ρ σ = 1) ∧
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, A.IsFrobeniusAt σ p →
            ((ρ σ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace = t p ∧
            ((ρ σ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = d p := by
  classical

  by_cases hN : N = 0
  · subst hN
    refine ⟨1, ⟨⊥, inferInstance, fun σ _ => rfl⟩, fun p hp hpN => absurd (dvd_zero p) hpN⟩

  let ι := {p : ℕ // p.Prime ∧ ¬ p ∣ N}
  let pOf : ι → ℕ := fun i => i.1
  have hpOf : ∀ i, (pOf i).Prime := fun i => i.2.1
  have hpNOf : ∀ i, ¬ pOf i ∣ N := fun i => i.2.2
  let AOf : ι → ValuationSubring (AlgebraicClosure ℚ) := fun i =>
    Classical.choose
      (ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure
        ⟨pOf i, hpOf i⟩)
  have hAOf_ex : ∀ i, ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (AOf i).LiesOverPrime (pOf i) ∧ (AOf i).IsFrobeniusAt σ (pOf i) := fun i =>
    Classical.choose_spec
      (ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure
        ⟨pOf i, hpOf i⟩)
  let σOf : ι → AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := fun i =>
    Classical.choose (hAOf_ex i)
  have hAOf : ∀ i, (AOf i).LiesOverPrime (pOf i) := fun i =>
    (Classical.choose_spec (hAOf_ex i)).1
  have hσOf : ∀ i, (AOf i).IsFrobeniusAt (σOf i) (pOf i) := fun i =>
    (Classical.choose_spec (hAOf_ex i)).2
  let g : ι → AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σOf
  let I : ι → Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) := fun i =>
    {x | ∃ A : ValuationSubring (AlgebraicClosure ℚ),
      A.LiesOverPrime (pOf i) ∧ x ∈ A.inertiaSubgroupIn ℚ}
  let bad : ℕ → Set ι := fun ℓ => {i | pOf i = ℓ}
  let ρbar : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (φ : R →+* ZMod ℓ),
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (ZMod ℓ) :=
    fun ℓ hℓ φ => by
      haveI : Fact ℓ.Prime := ⟨hℓ⟩
      exact Classical.choose (hfam ℓ φ)
  have hρbar_spec : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (φ : R →+* ZMod ℓ),
      GaloisFactorsThroughFiniteLevel (ρbar ℓ hℓ φ) ∧
        Nat.card (MonoidHom.range (ρbar ℓ hℓ φ)) ∣ m ∧
        ∀ (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N), p ≠ ℓ →
          ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime p →
            (∀ σ ∈ A.inertiaSubgroupIn ℚ, ρbar ℓ hℓ φ σ = 1) ∧
            ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, A.IsFrobeniusAt σ p →
              ((ρbar ℓ hℓ φ σ : GL (Fin 2) (ZMod ℓ)) :
                  Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpoly =
                X ^ 2 - C (φ ⟨t p, ht p hp hpN⟩) * X + C (φ ⟨d p, hd p hp hpN⟩) := by
    intro ℓ hℓ φ
    haveI : Fact ℓ.Prime := ⟨hℓ⟩
    exact Classical.choose_spec (hfam ℓ φ)

  let fam : TraceAssemblyData (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) N R m ι pOf g I bad :=
    { t := t
      d := d
      ht := ht
      hd := hd
      hp := hpOf
      hpN := hpNOf
      hbad := fun ℓ i => Iff.rfl
      ρbar := ρbar
      hfin := fun ℓ hℓ φ =>
        GaloisRep.finite_range_of_factorsThroughFiniteLevel (ρbar ℓ hℓ φ)
          (hρbar_spec ℓ hℓ φ).1
      hcard := fun ℓ hℓ φ => (hρbar_spec ℓ hℓ φ).2.1
      hinertia := by
        intro ℓ hℓ φ i hi x hx
        have hne : pOf i ≠ ℓ := fun h => hi (show i ∈ bad ℓ from h)
        obtain ⟨A, hA, hxA⟩ := hx
        exact ((hρbar_spec ℓ hℓ φ).2.2 (pOf i) (hpOf i) (hpNOf i) hne A hA).1 x hxA
      hchar := by
        intro ℓ hℓ φ i hi
        have hne : pOf i ≠ ℓ := fun h => hi (show i ∈ bad ℓ from h)
        exact ((hρbar_spec ℓ hℓ φ).2.2 (pOf i) (hpOf i) (hpNOf i) hne (AOf i) (hAOf i)).2
          (σOf i) (hσOf i) }

  obtain ⟨ℓ₀, ℓ₁, hℓ₀, hℓ₁, hℓ₀₁, φ₀, φ₁, ρ₀, ρ₁, ρG₀, ρG₁,
    hρ₀fac, hρ₁fac, hρ₀I, hρ₁I, hρ₀tr, hρ₁tr⟩ :=
    exists_pair_complex_trace_frobenius_eq_of_forall_residual hm hζ hζR fam

  have hρ₀fl : GaloisFactorsThroughFiniteLevel ρ₀ := by
    rw [hρ₀fac]
    exact factorsThroughFiniteLevel_of_comp (ρbar ℓ₀ hℓ₀ φ₀).rangeRestrict
      (factorsThroughFiniteLevel_rangeRestrict (ρbar ℓ₀ hℓ₀ φ₀)
        (hρbar_spec ℓ₀ hℓ₀ φ₀).1) ρG₀
  have hρ₁fl : GaloisFactorsThroughFiniteLevel ρ₁ := by
    rw [hρ₁fac]
    exact factorsThroughFiniteLevel_of_comp (ρbar ℓ₁ hℓ₁ φ₁).rangeRestrict
      (factorsThroughFiniteLevel_rangeRestrict (ρbar ℓ₁ hℓ₁ φ₁)
        (hρbar_spec ℓ₁ hℓ₁ φ₁).1) ρG₁

  have hpoint : ∀ (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) ℂ)
      (ℓ : ℕ) (hℓ : ℓ.Prime)
      (hIρ : ∀ i, i ∉ bad ℓ → ∀ x ∈ I i, ρ x = 1)
      (htrρ : ∀ i, i ∉ bad ℓ →
        ((ρ (g i) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace = fam.t (pOf i) ∧
        ((ρ (g i) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = fam.d (pOf i))
      (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N) (hpℓ : p ≠ ℓ),
      ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime p →
        (∀ σ ∈ A.inertiaSubgroupIn ℚ, ρ σ = 1) ∧
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, A.IsFrobeniusAt σ p →
          ((ρ σ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace = t p ∧
          ((ρ σ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = d p := by
    intro ρ ℓ hℓ hIρ htrρ p hp hpN hpℓ A hA
    let i : ι := ⟨p, hp, hpN⟩
    have hi : i ∉ bad ℓ := fun h => hpℓ (show p = ℓ from h)
    have hI : ∀ B : ValuationSubring (AlgebraicClosure ℚ), B.LiesOverPrime p →
        ∀ y ∈ B.inertiaSubgroupIn ℚ, ρ y = 1 := by
      intro B hB y hy
      exact hIρ i hi y ⟨B, hB, hy⟩
    refine ⟨fun σ hσ => hI A hA σ hσ, fun σ hσ => ?_⟩
    obtain ⟨h, hh⟩ :=
      (hσOf i).exists_conj_eq ρ hp hI (hAOf i) hA hσ
    have hmat : ((ρ σ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        (h : Matrix (Fin 2) (Fin 2) ℂ) *
          ((ρ (g i) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
          ((h⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hh]
      simp only [Units.val_mul, g]
    have htr : ((ρ σ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace =
        ((ρ (g i) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace := by
      rw [hmat, Matrix.trace_units_conj]
    have hdet : ((ρ σ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det =
        ((ρ (g i) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det := by
      rw [hmat, Matrix.det_units_conj]
    exact ⟨htr.trans (htrρ i hi).1, hdet.trans (htrρ i hi).2⟩

  have hconj : ∀ p : ℕ, p.Prime → p ∉ insert ℓ₀ (insert ℓ₁ N.primeFactors) →
      ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime p →
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, A.IsFrobeniusAt σ p →
          ((ρ₀ σ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
            ((ρ₁ σ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly := by
    intro p hp hpS A hA σ hσ
    simp only [Finset.mem_insert, Nat.mem_primeFactors, not_or] at hpS
    have hpN : ¬ p ∣ N := fun h => hpS.2.2 ⟨hp, h, hN⟩
    let i : ι := ⟨p, hp, hpN⟩
    have hi₀ : i ∉ bad ℓ₀ := fun h => hpS.1 (show p = ℓ₀ from h)
    have hi₁ : i ∉ bad ℓ₁ := fun h => hpS.2.1 (show p = ℓ₁ from h)
    have hI₀ : ∀ B : ValuationSubring (AlgebraicClosure ℚ), B.LiesOverPrime p →
        ∀ y ∈ B.inertiaSubgroupIn ℚ, ρ₀ y = 1 := by
      intro B hB y hy
      exact hρ₀I i hi₀ y ⟨B, hB, hy⟩
    have hI₁ : ∀ B : ValuationSubring (AlgebraicClosure ℚ), B.LiesOverPrime p →
        ∀ y ∈ B.inertiaSubgroupIn ℚ, ρ₁ y = 1 := by
      intro B hB y hy
      exact hρ₁I i hi₁ y ⟨B, hB, hy⟩
    obtain ⟨h₀, hh₀⟩ :=
      (hσOf i).exists_conj_eq ρ₀ hp hI₀ (hAOf i) hA hσ
    obtain ⟨h₁, hh₁⟩ :=
      (hσOf i).exists_conj_eq ρ₁ hp hI₁ (hAOf i) hA hσ
    have hc₀ : ((ρ₀ σ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
        ((ρ₀ (g i) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly := by
      have hmat : ((ρ₀ σ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          (h₀ : Matrix (Fin 2) (Fin 2) ℂ) *
            ((ρ₀ (g i) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
            (h₀ : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := by
        rw [hh₀]
        simp [Units.val_mul, Matrix.coe_units_inv, g]
      rw [hmat, Matrix.charpoly_units_conj]
    have hc₁ : ((ρ₁ σ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
        ((ρ₁ (g i) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly := by
      have hmat : ((ρ₁ σ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          (h₁ : Matrix (Fin 2) (Fin 2) ℂ) *
            ((ρ₁ (g i) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
            (h₁ : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := by
        rw [hh₁]
        simp [Units.val_mul, Matrix.coe_units_inv, g]
      rw [hmat, Matrix.charpoly_units_conj]
    have hgi : ((ρ₀ (g i) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
        ((ρ₁ (g i) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly := by
      rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two,
        (hρ₀tr i hi₀).1, (hρ₀tr i hi₀).2, (hρ₁tr i hi₁).1, (hρ₁tr i hi₁).2]
    exact hc₀.trans (hgi.trans hc₁.symm)

  obtain ⟨P, hP⟩ :=
    GaloisRep.exists_conj_eq_of_charpoly_frobenius_eq_of_galoisFactorsThroughFiniteLevel
      ρ₀ ρ₁ hρ₀fl hρ₁fl (insert ℓ₀ (insert ℓ₁ N.primeFactors)) hconj

  refine ⟨ρ₀, hρ₀fl, fun p hp hpN A hA => ?_⟩
  by_cases hp0 : p = ℓ₀
  · have hp1 : p ≠ ℓ₁ := fun h => hℓ₀₁ (hp0.symm.trans h)
    have hρ₁all := hpoint ρ₁ ℓ₁ hℓ₁ hρ₁I hρ₁tr p hp hpN hp1 A hA
    have hconjP : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        ρ₀ σ = P⁻¹ * ρ₁ σ * P := fun σ => by rw [hP σ]; group
    refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩
    · rw [hconjP σ, hρ₁all.1 σ hσ, mul_one, inv_mul_cancel]
    · obtain ⟨t1, d1⟩ := hρ₁all.2 σ hσ
      have htr : ((ρ₀ σ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace =
          ((ρ₁ σ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace := by
        rw [hconjP σ]
        have hmat : ((P⁻¹ * ρ₁ σ * P : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
            ((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
              ((ρ₁ σ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
              (P : Matrix (Fin 2) (Fin 2) ℂ) := by
          simp only [Units.val_mul]
        rw [hmat, Matrix.trace_units_conj']
      have hdet : ((ρ₀ σ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det =
          ((ρ₁ σ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det := by
        rw [hconjP σ]
        have hmat : ((P⁻¹ * ρ₁ σ * P : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
            ((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
              ((ρ₁ σ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
              (P : Matrix (Fin 2) (Fin 2) ℂ) := by
          simp only [Units.val_mul]
        rw [hmat, Matrix.det_units_conj']
      exact ⟨htr.trans t1, hdet.trans d1⟩
  · exact hpoint ρ₀ ℓ₀ hℓ₀ hρ₀I hρ₀tr p hp hpN hp0 A hA

end DeligneSerre
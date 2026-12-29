/-
# `n`-divisibility of the divisor class of a difference of places

Over the complex numbers, a degree-zero divisor of a function field is `n` times a divisor modulo
principal divisors.  The row below is that statement for the divisor `P - Q` of two places, spelled
as the divisibility of the order of a single function: there is a nonzero function whose order at
every place differs from `(P - Q) v` by a multiple of `n`.

The proof is divisor arithmetic over the two rows of the Abel–Jacobi criterion and nothing else.
The base point of the Abel–Jacobi map is taken to be `P`, so no independence of the base point is
needed.  Jacobi inversion supplies a degree-zero divisor `E` whose Abel–Jacobi value is `u` up to a
period, where `n • u = abelJacobi P (P - Q)`; then `P - Q - n • E` has degree zero and its
Abel–Jacobi value is minus `n` times a lattice element, hence a period, so it is principal.

spec-pin: Theorems/Thm_AlgebraicCurve_Place_exists_natCast_dvd_ord_sub_single_sub_single_complex.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Place_exists_natCast_dvd_ord_sub_single_sub_single_complex.lean
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.ConverseAbel
public import FLTForHuman.AlgebraicCurve.AbelJacobi.JacobiInversion

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve

namespace AlgebraicCurve.Place

/-- `n` divides the divisor `P - Q` modulo principal divisors: a nonzero function has order
congruent to `(P - Q) v` modulo `n` at every place `v`. -/
theorem exists_natCast_dvd_ord_sub_single_sub_single_complex
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F] (n : ℕ) (hn : n ≠ 0) (P Q : Place ℂ F) :
    ∃ f : F, f ≠ 0 ∧ ∀ v : Place ℂ F,
      (n : ℤ) ∣ v.ord f - (Finsupp.single P 1 - Finsupp.single Q 1 : Divisor ℂ F) v := by
  have hff : IsFunctionField ℂ F := ⟨hfg⟩
  set D : Divisor ℂ F := Finsupp.single P 1 - Finsupp.single Q 1 with hD
  have hdeg : Divisor.degree D = 0 := by
    rw [hD, map_sub, Divisor.degree_single, Divisor.degree_single,
      IsCurveOver.deg_eq_one_of_isAlgClosed P, IsCurveOver.deg_eq_one_of_isAlgClosed Q]
    norm_num
  set u : Module.Dual ℂ (FirstKind F) := (n : ℂ)⁻¹ • abelJacobi P D with hu
  have hnu : n • u = abelJacobi P D := by
    rw [hu, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn),
      one_smul]
  obtain ⟨E, hEdeg, hE⟩ := exists_degree_eq_zero_and_abelJacobi_sub_mem_periodLattice P u
  have hsubdeg : Divisor.degree (D - n • E) = 0 := by
    rw [map_sub, map_nsmul, hdeg, hEdeg, smul_zero, sub_zero]
  have hsubmem : abelJacobi P (D - n • E) ∈ periodLattice F := by
    have h1 : n • (abelJacobi P E - u) ∈ periodLattice F := nsmul_mem hE n
    have h2 : abelJacobi P (D - n • E) = -(n • (abelJacobi P E - u)) := by
      rw [map_sub, map_nsmul, ← hnu, nsmul_sub, neg_sub]
    rw [h2]
    exact neg_mem h1
  obtain ⟨f, hf, hfD⟩ := isPrincipal_of_mem_periodLattice P (D - n • E) hsubdeg hsubmem
  have hfE : ∀ v : Place ℂ F, v.ord f = D v - (n : ℤ) * E v := by
    intro v
    have h := hfD v
    rw [Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul] at h
    exact h.symm
  refine ⟨f, hf, fun v => ?_⟩
  rw [hfE v]
  exact ⟨-(E v), by ring⟩

end AlgebraicCurve.Place

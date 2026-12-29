/-
  # A place's order vanishes where a monic relation pins both `x` and `x⁻¹`

  If `j` is a non-unit at a place `v`, and `x` is integral with respect to `v` whenever
  `x` and `x⁻¹` each satisfy a monic polynomial over `F` whose coefficients are quotients
  of polynomial expressions in `j⁻¹` with nonzero constant term, then `v.ord x = 0`.

  The engine is the valuation of `v`: at a non-unit `j` the element `j⁻¹` is integral with
  valuation `< 1` (`inv_mem_and_valuation_lt_one_of_not_mem`), a polynomial with a nonzero
  constant term evaluated at a valuation-`< 1` element keeps valuation `1`
  (`valuation_aeval_eq_one`), so the coefficients of the two monic relations land in the
  valuation subring and `Place.mem_of_eval_monic_eq_zero` puts `x` and `x⁻¹` there.

  The statement is the pin's
  `AlgebraicCurve.Place.ord_eq_zero_of_not_mem_of_eval_monic_eq_zero_of_coeff_eq_aeval_inv_div`,
  the last `Place`-level premise of `ModularCurve.ord_eq_zero_of_not_mem_of_realizeOf_tendsto`.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_AlgebraicCurve_Place_ord_eq_zero_of_not_mem_of_eval_monic_eq_zero_of_coeff_eq_aeval_inv_div.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AlgebraicCurve_Place_ord_eq_zero_of_not_mem_of_eval_monic_eq_zero_of_coeff_eq_aeval_inv_div.lean

  **Wiring.**

  spec-pin: Theorems/Thm_AlgebraicCurve_Place_ord_eq_zero_of_not_mem_of_eval_monic_eq_zero_of_coeff_eq_aeval_inv_div.lean
  spec-pin: P2M/Sol/S_AlgebraicCurve_Place_ord_eq_zero_of_not_mem_of_eval_monic_eq_zero_of_coeff_eq_aeval_inv_div.lean
-/
module

public import FLTForHuman.AlgebraicCurve.Defs.PlacesOverDVR
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RingTheory.Henselian

@[expose] public section

set_option autoImplicit false

noncomputable section

open Polynomial

namespace AlgebraicCurve
namespace Ws49N3

open AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem ord_eq_zero_of_mem_of_inv_mem (v : Place K F) {x : F}
    (hx : x ∈ v.toValuationSubring) (hx' : x⁻¹ ∈ v.toValuationSubring) : v.ord x = 0 := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact v.ord_zero
  · have h1 : 0 ≤ v.ord x := (v.mem_iff_ord_nonneg h0).mp hx
    have h2 : 0 ≤ v.ord x⁻¹ := (v.mem_iff_ord_nonneg (inv_ne_zero h0)).mp hx'
    rw [v.ord_inv] at h2
    omega

private theorem inv_mem_and_valuation_lt_one_of_not_mem (v : Place K F) {j : F}
    (hj : j ∉ v.toValuationSubring) :
    j⁻¹ ∈ v.toValuationSubring ∧ v.toValuationSubring.valuation j⁻¹ < 1 := by
  have hmem : j⁻¹ ∈ v.toValuationSubring := by
    rcases v.toValuationSubring.mem_or_inv_mem j with h | h
    · exact absurd h hj
    · exact h
  refine ⟨hmem, ?_⟩
  have hle : v.toValuationSubring.valuation j⁻¹ ≤ 1 :=
    (v.toValuationSubring.valuation_le_one_iff _).mpr hmem
  rcases hle.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    apply hj
    have hj0 : j ≠ 0 := by
      rintro rfl
      exact hj (zero_mem _)
    rw [← v.toValuationSubring.valuation_le_one_iff]
    have : v.toValuationSubring.valuation j = 1 := by
      have h := map_inv₀ v.toValuationSubring.valuation j
      rw [heq] at h
      exact inv_eq_one.mp h.symm
    exact this.le

private theorem valuation_algebraMap_eq_one (v : Place K F) {c : K} (hc : c ≠ 0) :
    v.toValuationSubring.valuation (algebraMap K F c) = 1 := by
  have h1 : v.toValuationSubring.valuation (algebraMap K F c) ≤ 1 :=
    (v.toValuationSubring.valuation_le_one_iff _).mpr (v.algebraMap_mem' c)
  have h2 : v.toValuationSubring.valuation (algebraMap K F c⁻¹) ≤ 1 :=
    (v.toValuationSubring.valuation_le_one_iff _).mpr (v.algebraMap_mem' c⁻¹)
  have hc0 : algebraMap K F c ≠ 0 := (map_ne_zero_iff _ (algebraMap K F).injective).mpr hc
  have hprod : v.toValuationSubring.valuation (algebraMap K F c) *
      v.toValuationSubring.valuation (algebraMap K F c⁻¹) = 1 := by
    rw [← map_mul, map_inv₀ (algebraMap K F), mul_inv_cancel₀ hc0, map_one]
  by_contra hne
  have hlt : v.toValuationSubring.valuation (algebraMap K F c) < 1 := lt_of_le_of_ne h1 hne
  have hsmall : v.toValuationSubring.valuation (algebraMap K F c) *
      v.toValuationSubring.valuation (algebraMap K F c⁻¹) < 1 :=
    calc v.toValuationSubring.valuation (algebraMap K F c) *
          v.toValuationSubring.valuation (algebraMap K F c⁻¹)
        ≤ v.toValuationSubring.valuation (algebraMap K F c) * 1 := by gcongr
      _ = v.toValuationSubring.valuation (algebraMap K F c) := mul_one _
      _ < 1 := hlt
  rw [hprod] at hsmall
  exact lt_irrefl _ hsmall

private theorem aeval_mem (v : Place K F) {u : F} (hu : u ∈ v.toValuationSubring) (r : K[X]) :
    aeval u r ∈ v.toValuationSubring := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial]
    exact mul_mem (v.algebraMap_mem' a) (pow_mem hu n)

private theorem valuation_aeval_eq_one (v : Place K F) {u : F} (hu : u ∈ v.toValuationSubring)
    (hu1 : v.toValuationSubring.valuation u < 1) (q : K[X]) (hq : q.coeff 0 ≠ 0) :
    v.toValuationSubring.valuation (aeval u q) = 1 := by
  obtain ⟨r, hr⟩ : ∃ r : K[X], q = C (q.coeff 0) + X * r := ⟨q.divX, by
    conv_lhs => rw [← q.divX_mul_X_add]
    ring⟩
  have hval_r : v.toValuationSubring.valuation (aeval u r) ≤ 1 :=
    (v.toValuationSubring.valuation_le_one_iff _).mpr (aeval_mem v hu r)
  have hsmall : v.toValuationSubring.valuation (u * aeval u r) < 1 := by
    rw [map_mul]
    calc v.toValuationSubring.valuation u * v.toValuationSubring.valuation (aeval u r)
        ≤ v.toValuationSubring.valuation u * 1 := by gcongr
      _ = v.toValuationSubring.valuation u := mul_one _
      _ < 1 := hu1
  have hconst : v.toValuationSubring.valuation (algebraMap K F (q.coeff 0)) = 1 :=
    valuation_algebraMap_eq_one v hq
  have hq' : aeval u q = algebraMap K F (q.coeff 0) + u * aeval u r := by
    conv_lhs => rw [hr]
    simp [map_add, map_mul, aeval_C, aeval_X]
  rw [hq']
  rw [Valuation.map_add_eq_of_lt_left]
  · exact hconst
  · rw [hconst]; exact hsmall

private theorem aeval_div_aeval_mem (v : Place K F) {u : F} (hu : u ∈ v.toValuationSubring)
    (hu1 : v.toValuationSubring.valuation u < 1) (p q : K[X]) (hq : q.coeff 0 ≠ 0) :
    aeval u p / aeval u q ∈ v.toValuationSubring := by
  rw [← v.toValuationSubring.valuation_le_one_iff, map_div₀,
    valuation_aeval_eq_one v hu hu1 q hq, div_one,
    v.toValuationSubring.valuation_le_one_iff]
  exact aeval_mem v hu p

private theorem mem_of_monic_of_coeff_eq_aeval_div (v : Place K F) {u : F}
    (hu : u ∈ v.toValuationSubring) (hu1 : v.toValuationSubring.valuation u < 1) {P : F[X]}
    (hP : P.Monic) (hcoeff : ∀ i, ∃ p q : K[X], q.coeff 0 ≠ 0 ∧ P.coeff i = aeval u p / aeval u q)
    {x : F} (hx : P.eval x = 0) : x ∈ v.toValuationSubring := by
  refine v.mem_of_eval_monic_eq_zero hP (fun i => ?_) hx
  obtain ⟨p, q, hq, hi⟩ := hcoeff i
  rw [hi]
  exact aeval_div_aeval_mem v hu hu1 p q hq

end Ws49N3

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- **The place-level vanishing of the order.** -/
theorem Place.ord_eq_zero_of_not_mem_of_eval_monic_eq_zero_of_coeff_eq_aeval_inv_div
    (v : Place K F)
    {j : F} (hj : j ∉ v.toValuationSubring)
    {P Q : F[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hPc : ∀ i, ∃ p q : K[X], q.coeff 0 ≠ 0 ∧ P.coeff i = aeval j⁻¹ p / aeval j⁻¹ q)
    (hQc : ∀ i, ∃ p q : K[X], q.coeff 0 ≠ 0 ∧ Q.coeff i = aeval j⁻¹ p / aeval j⁻¹ q)
    {x : F} (hx : P.eval x = 0) (hx' : Q.eval x⁻¹ = 0) : v.ord x = 0 := by
  obtain ⟨hu, hu1⟩ := Ws49N3.inv_mem_and_valuation_lt_one_of_not_mem v hj
  exact Ws49N3.ord_eq_zero_of_mem_of_inv_mem v
    (Ws49N3.mem_of_monic_of_coeff_eq_aeval_div v hu hu1 hP hPc hx)
    (Ws49N3.mem_of_monic_of_coeff_eq_aeval_div v hu hu1 hQ hQc hx')

end AlgebraicCurve

/-
  Universal formal `q`-series coefficients for the Route-2 Tate-curve addition law.

  The coefficient ring is the localization of the two-variable Laurent polynomial
  ring `ℤ[C^±, D^±]` at the finite set of denominators
  `C, D, 1-C, 1-D, 1-CD, D-C, 1-C², 1-D²`.  Over this ring we define the
  universal point-coordinate power series `XSeries`/`YSeries` and the universal
  Eisenstein series `a4Series`/`a6Series`.  Evaluation homomorphisms into fields
  and the (purely algebraic) vanishing test on infinite sets of units are provided
  for the transfer from complex analytic identities.
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import FLTForHuman.ModularCurve.Defs.TateFormal

@[expose] public section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open LaurentPolynomial AddMonoidAlgebra
open scoped BigOperators

namespace ModularCurve.TateX

/-- Two-variable Laurent polynomials over `ℤ`. -/
abbrev LPoly2 : Type := LaurentPolynomial (LaurentPolynomial ℤ)

/-- First variable `C`. -/
def varC : LPoly2 := LaurentPolynomial.C (LaurentPolynomial.T (1 : ℤ))

/-- Second variable `D`. -/
def varD : LPoly2 := LaurentPolynomial.T (1 : ℤ)

/-- The finite denominator product inverted in the universal coefficient ring. -/
def denom : LPoly2 :=
  varC * varD * (1 - varC) * (1 - varD) * (1 - varC * varD) * (varD - varC) *
    (1 - varC ^ 2) * (1 - varD ^ 2)

/-- The universal coefficient ring. -/
abbrev URing : Type := Localization.Away denom

variable {R : Type*}

/-- Nested Laurent-polynomial evaluation at `(c,d)`. -/
def evalR (F : Type*) [Field F] (c d : F) (hc : c ≠ 0) (hd : d ≠ 0) : LPoly2 →+* F :=
  LaurentPolynomial.eval₂
    (LaurentPolynomial.eval₂ (Int.castRingHom F) (Units.mk0 c hc))
    (Units.mk0 d hd)

@[simp] lemma evalR_varC (F : Type*) [Field F] (c d : F) (hc : c ≠ 0) (hd : d ≠ 0) :
    evalR F c d hc hd varC = c := by
  simp [evalR, varC]

@[simp] lemma evalR_varD (F : Type*) [Field F] (c d : F) (hc : c ≠ 0) (hd : d ≠ 0) :
    evalR F c d hc hd varD = d := by
  simp [evalR, varD]

lemma evalR_denom_ne_zero (F : Type*) [Field F] (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1)
    (hcd : c * d ≠ 1) (hdc : d - c ≠ 0) (hc2 : 1 - c ^ 2 ≠ 0) (hd2 : 1 - d ^ 2 ≠ 0) :
    evalR F c d hc0 hd0 denom ≠ 0 := by
  have h1c : (1 : F) - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
  have h1d : (1 : F) - d ≠ 0 := sub_ne_zero.mpr (Ne.symm hd1)
  have h1cd : (1 : F) - c * d ≠ 0 := sub_ne_zero.mpr (Ne.symm hcd)
  simp only [denom, map_mul, evalR_varC, evalR_varD, map_sub, map_one, map_pow]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero hc0 hd0) h1c) h1d) h1cd) hdc) hc2) hd2

/-- Evaluation of the universal coefficient ring at a non-degenerate pair. -/
def evalL (F : Type*) [Field F] (c d : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc1 : c ≠ 1) (hd1 : d ≠ 1)
    (hcd : c * d ≠ 1) (hdc : d - c ≠ 0) (hc2 : 1 - c ^ 2 ≠ 0) (hd2 : 1 - d ^ 2 ≠ 0) :
    URing →+* F :=
  IsLocalization.Away.lift denom
    (isUnit_iff_ne_zero.mpr
      (evalR_denom_ne_zero F c d hc0 hd0 hc1 hd1 hcd hdc hc2 hd2))

@[simp] lemma evalL_varC (F : Type*) [Field F] (c d : F) (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (hc1 : c ≠ 1) (hd1 : d ≠ 1) (hcd : c * d ≠ 1) (hdc : d - c ≠ 0)
    (hc2 : 1 - c ^ 2 ≠ 0) (hd2 : 1 - d ^ 2 ≠ 0) :
    evalL F c d hc0 hd0 hc1 hd1 hcd hdc hc2 hd2
      (algebraMap LPoly2 URing varC) = c := by
  rw [evalL, IsLocalization.Away.lift_eq]
  simp

@[simp] lemma evalL_varD (F : Type*) [Field F] (c d : F) (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (hc1 : c ≠ 1) (hd1 : d ≠ 1) (hcd : c * d ≠ 1) (hdc : d - c ≠ 0)
    (hc2 : 1 - c ^ 2 ≠ 0) (hd2 : 1 - d ^ 2 ≠ 0) :
    evalL F c d hc0 hd0 hc1 hd1 hcd hdc hc2 hd2
      (algebraMap LPoly2 URing varD) = d := by
  rw [evalL, IsLocalization.Away.lift_eq]
  simp

end ModularCurve.TateX

namespace ModularCurve.TateX

-- The universal series are defined over an arbitrary commutative ring, with
-- `Ring.inverse` handling the rational factors; over the fields where the
-- localization evaluation lands these are ordinary inverses.

/-- Algebraic version of `w ↦ w/(1-w)^2`. -/
noncomputable def xfunU {A : Type*} [CommRing A] (w : A) : A :=
  w * (Ring.inverse (1 - w)) ^ 2

/-- Algebraic version of `w ↦ w^2/(1-w)^3`. -/
noncomputable def yfunU {A : Type*} [CommRing A] (w : A) : A :=
  w ^ 2 * (Ring.inverse (1 - w)) ^ 3

/-- Algebraic version of the `xDivTerm`/`xCoeff` coefficient. -/
noncomputable def xCoeffU {A : Type*} [CommRing A] (u : A) (n : ℕ) : A :=
  ∑ d ∈ n.divisors, (d : A) * (u ^ d + (Ring.inverse u) ^ d - 2)

/-- Algebraic version of the `yDivTerm`/`yCoeff` coefficient. -/
noncomputable def yCoeffU {A : Type*} [CommRing A] (u : A) (n : ℕ) : A :=
  ∑ d ∈ n.divisors,
    (((d.choose 2 : ℕ) : A) * (u ^ d - (Ring.inverse u) ^ d)
      - (d : A) * (Ring.inverse u) ^ d + (d : A))

/-- Coefficients of the universal `x`-coordinate series in `q`. -/
noncomputable def xSeriesCoeff {A : Type*} [CommRing A] (u : A) (n : ℕ) : A :=
  if n = 0 then xfunU u else xCoeffU u n

/-- Coefficients of the universal `y`-coordinate series in `q`. -/
noncomputable def ySeriesCoeff {A : Type*} [CommRing A] (u : A) (n : ℕ) : A :=
  if n = 0 then yfunU u else yCoeffU u n

/-- Universal `x`-coordinate as a power series in the Tate parameter `q`. -/
def XSeries (A : Type*) [CommRing A] (u : A) : PowerSeries A :=
  PowerSeries.mk (xSeriesCoeff u)

/-- Universal `y`-coordinate as a power series in the Tate parameter `q`. -/
def YSeries (A : Type*) [CommRing A] (u : A) : PowerSeries A :=
  PowerSeries.mk (ySeriesCoeff u)

/-- Universal `a₄` series, the `q`-variable image of the integral `tateA4`. -/
def a4Series (A : Type*) [CommRing A] : PowerSeries A :=
  ModularCurve.tateA4.map (Int.castRingHom A)

/-- Universal `a₆` series, the `q`-variable image of the integral `tateA6`. -/
def a6Series (A : Type*) [CommRing A] : PowerSeries A :=
  ModularCurve.tateA6.map (Int.castRingHom A)

@[simp] lemma coeff_XSeries_zero (A : Type*) [CommRing A] (u : A) :
    PowerSeries.coeff 0 (XSeries A u) = xfunU u := by
  simp [XSeries, xSeriesCoeff]

@[simp] lemma coeff_XSeries_succ (A : Type*) [CommRing A] (u : A) (n : ℕ) :
    PowerSeries.coeff (n + 1) (XSeries A u) = xCoeffU u (n + 1) := by
  simp [XSeries, xSeriesCoeff]

@[simp] lemma coeff_YSeries_zero (A : Type*) [CommRing A] (u : A) :
    PowerSeries.coeff 0 (YSeries A u) = yfunU u := by
  simp [YSeries, ySeriesCoeff]

@[simp] lemma coeff_YSeries_succ (A : Type*) [CommRing A] (u : A) (n : ℕ) :
    PowerSeries.coeff (n + 1) (YSeries A u) = yCoeffU u (n + 1) := by
  simp [YSeries, ySeriesCoeff]

end ModularCurve.TateX


namespace ModularCurve.TateX

variable {R S : Type*} [CommRing R] [Field S]

lemma sum_C_mul_T (p : R[T;T⁻¹]) :
    p = ∑ i ∈ p.coeff.support, C (p.coeff i) * T i := by
  classical
  ext a
  simp_rw [← single_eq_C_mul_T]
  simp only [AddMonoidAlgebra.coeff_sum, coeff_single]
  rw [Finset.sum_apply', Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Finsupp.single_eq_of_ne (Ne.symm hb)]
  · intro ha
    simpa using (Finsupp.notMem_support_iff.mp ha)

lemma eval₂_sum_support (f : R →+* S) (x : Sˣ) (p : R[T;T⁻¹]) :
    eval₂ f x p = ∑ i ∈ p.coeff.support, f (p.coeff i) * (x ^ i).val := by
  conv_lhs => rw [sum_C_mul_T p]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, eval₂_C, eval₂_T]

/-- Shift a Laurent polynomial up so that all exponents are nonnegative. -/
def shiftPoly (p : R[T;T⁻¹]) : Polynomial R :=
  ∑ i ∈ p.coeff.support, Polynomial.monomial (i + (∑ j ∈ p.coeff.support, j.natAbs)).toNat
    (p.coeff i)

lemma neg_sum_natAbs_le {i : ℤ} {s : Finset ℤ} (hi : i ∈ s) :
    -((∑ j ∈ s, j.natAbs : ℕ) : ℤ) ≤ i := by
  have hle : i.natAbs ≤ ∑ j ∈ s, j.natAbs :=
    Finset.single_le_sum (fun j _ => Nat.zero_le _) hi
  have h1 : -(i.natAbs : ℤ) ≤ i := by
    cases i with
    | ofNat n => simp
    | negSucc n =>
      show -((n + 1 : ℕ) : ℤ) ≤ -((n + 1 : ℕ) : ℤ)
      exact le_rfl
  have h2 : -((∑ j ∈ s, j.natAbs : ℕ) : ℤ) ≤ -(i.natAbs : ℤ) := by
    have hcast : (i.natAbs : ℤ) ≤ ((∑ j ∈ s, j.natAbs : ℕ) : ℤ) := by exact_mod_cast hle
    omega
  exact le_trans h2 h1

lemma eval₂_shiftPoly (f : R →+* S) (x : Sˣ) (p : R[T;T⁻¹]) :
    Polynomial.eval₂ f (x : S) (shiftPoly p) = (x : S) ^ (∑ j ∈ p.coeff.support, j.natAbs) * eval₂ f x p := by
  classical
  unfold shiftPoly
  rw [Polynomial.eval₂_finsetSum]
  rw [eval₂_sum_support f x p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Polynomial.eval₂_monomial]
  have hN := neg_sum_natAbs_le hi
  have hnonneg : 0 ≤ i + ((∑ j ∈ p.coeff.support, j.natAbs : ℕ) : ℤ) := by omega
  have htoNat : (((i + ((∑ j ∈ p.coeff.support, j.natAbs : ℕ) : ℤ)).toNat : ℤ) =
      i + ((∑ j ∈ p.coeff.support, j.natAbs : ℕ) : ℤ)) := Int.toNat_of_nonneg hnonneg
  have hpow : (x : S) ^ (i + ((∑ j ∈ p.coeff.support, j.natAbs : ℕ) : ℤ)).toNat =
      (x : S) ^ (∑ j ∈ p.coeff.support, j.natAbs) * (x ^ i).val := by
    rw [← zpow_natCast ((x : S)), htoNat, zpow_add₀ x.ne_zero, zpow_natCast]
    rw [show (x ^ i).val = (x : S) ^ i from Units.val_zpow_eq_zpow_val x i]
    ring
  rw [hpow]
  ring

lemma laurent_eval_eq_zero_of_infinite {f : R →+* S} (hf : Function.Injective f)
    (p : R[T;T⁻¹]) {s : Set S} (hs : s.Infinite) (hx0 : ∀ x ∈ s, x ≠ 0)
    (h : ∀ x (hx : x ∈ s), eval₂ f (Units.mk0 x (hx0 x hx)) p = 0) : p = 0 := by
  classical
  let N : ℕ := ∑ j ∈ p.coeff.support, j.natAbs
  have hroot : ∀ x ∈ s, (Polynomial.map f (shiftPoly p)).eval x = 0 := by
    intro x hx
    have hxh : x ≠ 0 := hx0 x hx
    have hh := h x hx
    have hsp := eval₂_shiftPoly f (Units.mk0 x hxh) p
    have hmap : Polynomial.eval₂ f x (shiftPoly p) = (Polynomial.map f (shiftPoly p)).eval x :=
      Polynomial.eval₂_eq_eval_map (f := f) (x := x)
    have hsp' : Polynomial.eval₂ f x (shiftPoly p) =
        x ^ N * eval₂ f (Units.mk0 x hxh) p := by
      simpa [N] using hsp
    rw [← hmap, hsp', hh, mul_zero]
  have hqmap : Polynomial.map f (shiftPoly p) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ (hs.mono fun x hx => by
      simpa [Polynomial.IsRoot] using hroot x hx)
  have hq : shiftPoly p = 0 := by
    ext n
    exact hf (by simpa using congrArg (fun q : Polynomial S => q.coeff n) hqmap)
  ext i
  by_cases hi : i ∈ p.coeff.support
  · have hcoeff := congrArg (fun q : Polynomial R => q.coeff
        (i + ((∑ j ∈ p.coeff.support, j.natAbs : ℕ) : ℤ)).toNat) hq
    have hcoeff0 : (shiftPoly p).coeff
        (i + ((∑ j ∈ p.coeff.support, j.natAbs : ℕ) : ℤ)).toNat = 0 := by
      simpa using hcoeff
    change p.coeff i = (0 : R)
    rw [← hcoeff0]
    unfold shiftPoly
    rw [Polynomial.finsetSum_coeff]
    symm
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      have hne : (j + ((∑ k ∈ p.coeff.support, k.natAbs : ℕ) : ℤ)).toNat ≠
          (i + ((∑ k ∈ p.coeff.support, k.natAbs : ℕ) : ℤ)).toNat := by
        intro hEq
        have hEq' : ((j + ((∑ k ∈ p.coeff.support, k.natAbs : ℕ) : ℤ)).toNat : ℤ) =
            ((i + ((∑ k ∈ p.coeff.support, k.natAbs : ℕ) : ℤ)).toNat : ℤ) := by exact_mod_cast hEq
        have hj0 : 0 ≤ j + ((∑ k ∈ p.coeff.support, k.natAbs : ℕ) : ℤ) := by
          have := neg_sum_natAbs_le hj; omega
        have hi0 : 0 ≤ i + ((∑ k ∈ p.coeff.support, k.natAbs : ℕ) : ℤ) := by
          have := neg_sum_natAbs_le hi; omega
        have hj' : (((j + ((∑ k ∈ p.coeff.support, k.natAbs : ℕ) : ℤ)).toNat : ℤ)) =
            j + ((∑ k ∈ p.coeff.support, k.natAbs : ℕ) : ℤ) := Int.toNat_of_nonneg hj0
        have hi' : (((i + ((∑ k ∈ p.coeff.support, k.natAbs : ℕ) : ℤ)).toNat : ℤ)) =
            i + ((∑ k ∈ p.coeff.support, k.natAbs : ℕ) : ℤ) := Int.toNat_of_nonneg hi0
        have : j = i := by omega
        exact hji this
      exact Polynomial.coeff_monomial_of_ne _ (Ne.symm hne)
    · intro h; exact absurd hi h
  · have h0 : p.coeff i = 0 := by
      simpa using Finsupp.notMem_support_iff.mp hi
    exact h0


end ModularCurve.TateX


end

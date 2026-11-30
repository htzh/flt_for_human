/-
  The Tate curve's canonical model: `tateUniv` is an equation, and its points satisfy it.

    The universal Tate curve over the `q`-line is given by a Weierstrass equation: `tateUniv` is
    non-singular and its `a₄`, `a₆` are the `q`-expansions of the classical ones; every non-toric point
    (the Tate point of a `q`-parameter `u` off the lattice) satisfies the equation, and the base change
    of the equation at a non-toric point is the same statement over the extended field.

  FLT provenance, pinned `aa2d8b3`:
  `Theorems/Thm_ModularCurve_tateUniv_equation.lean` and `P2M/Sol/S_ModularCurve_tateUniv_equation.lean`.
  `Theorems/Thm_ModularCurve_nonToricPoint_equation.lean` and `P2M/Sol/S_ModularCurve_nonToricPoint_equation.lean`.
  `Theorems/Thm_ModularCurve_equation_tateBase_nonToricPoint.lean` and `P2M/Sol/S_ModularCurve_equation_tateBase_nonToricPoint.lean`.

  ## Port deltas

  The three rows are proved at the pin's statements, unchanged; the engine is transcribed at the pin's
  names and in the pin's namespaces.  Five adaptations, all proof- or namespace-side:

  1. **`W4B` / `W4B.B2` / `W4Bdev` are `ModularCurve.*` sub-namespaces in the port.**  The pin's
     re-export shims (`W4B.B2.natCast_b_eq_tateB`, `:545`; the private `W4B.B2.tsum_lambertTerm_eq`
     wrappers) sit at the pin's own namespace, which the port nests under `ModularCurve` as
     `TateSlots/Convergence.lean` and `TateSlots/SlotCoeff.lean` do.  So `natCast_b_eq_tateB` is
     `ModularCurve.W4B.B2.natCast_b_eq_tateB`, and the pin's `W4B.B2.ofPowerSeries_coeff_int`,
     `W4Bdev.coeff_slotSubst_tateUniv{X,Y}`, `W4B.B2.lambertTerm` and `W4B.B2.tsum_lambertTerm_eq` are
     reached as `W4B.B2.*`, `TateSlots.*`, `W4B.B2.*` and `TateSlots.*`.  No statement changes.
  2. **The pin's private `toricPoint_equation` (`:1044`) is not transcribed**: it is unreachable in the
     pin as well (its only occurrence is a `#check` at `:1096`), so a port copy would be a dead private
     declaration (`move_dead.py --select dead` reads 0 now).
  3. **The pin's private `nonToricPoint_equation` (`:1052`) is inlined** as the `have hnt` of the row
     `ModularCurve.tateUniv_equation`.  Its statement is *exactly* the row
     `ModularCurve.nonToricPoint_equation`'s, and the pin keeps the two in different files (the private
     copy in the dependency, the row above it); one module cannot carry both without a second copy of
     the row.  The proof content is the pin's, verbatim.
  4. **`CuspTransfer`'s coefficient formula.**  The pin's `W4B.B2.ofPowerSeries_coeff_int` is stated for
     `[Field K]`, but `coeffMap_ofPowerSeries` (`:24`) runs over a `CommRing`; the pin's proof closes
     that step with `PowerSeries.coeff_coe`, which `v4.34.0` states for *polynomials*.  A private
     `coeff_ofPowerSeries_int` over `CommRing` re-derives the same coefficient formula (the pin's own
     `ofPowerSeries_coeff_int` argument, `:436`–`:451`), and `coeffMap_ofPowerSeries` uses it.  The
     pin's `X` / `ℤ[X]` spellings are kept (`open Polynomial`), so its statement still diffs `ok`.
  5. **`haveI` at the row.**  The pin's `haveI : CharZero (LaurentSeries K) := charZero_laurentSeries`
     at `K = LaurentSeries ℚ` is an instance (it feeds `TateCurve.equation_pointX_pointY` at the
     *double* Laurent series), so it cannot be rephrased as a `have`; the port needs it twice
     (`CharZero (LaurentSeries ℚ)` to build `CharZero (LaurentSeries (LaurentSeries ℚ))`) and silences
     `linter.style.haveILetI` — default-on only in `v4.34` — at that one declaration.

  Proof-side drift only (no statement touched): `if_neg`/`if_pos`/`if_true` →
  `ite_eq_right`/`ite_eq_left`/`ite_true`; the ported `coeffMap_injective` takes `f` implicit, so the
  pin's `coeffMap_injective ι ι_injective` is written `coeffMap_injective (f := ι) ι_injective`; and the
  pin's `push_cast [nsmul_eq_mul]; ring` sites are `ring_nf`, because `v4.34`'s `ring` *succeeds* there
  but logs a `Try this: ring_nf` suggestion, which is not silent.

  spec-pin: Theorems/Thm_ModularCurve_tateUniv_equation.lean
  spec-pin: P2M/Sol/S_ModularCurve_tateUniv_equation.lean
  spec-pin: Theorems/Thm_ModularCurve_nonToricPoint_equation.lean
  spec-pin: P2M/Sol/S_ModularCurve_nonToricPoint_equation.lean
  spec-pin: Theorems/Thm_ModularCurve_equation_tateBase_nonToricPoint.lean
  spec-pin: P2M/Sol/S_ModularCurve_equation_tateBase_nonToricPoint.lean
-/
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import FLTForHuman.AutomorphicForm.Adelic.RightConvolution
import FLTForHuman.NumberTheory.AdelicLevel.Level
import FLTForHuman.NumberTheory.AdelicLevel.HeckeGen
import FLTForHuman.NumberTheory.AdelicBox
import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
import FLTForHuman.TateCurve.Equation
import FLTForHuman.ModularCurve.TateSlots.CoefficientFormulas
import FLTForHuman.ModularCurve.TateSlots.SlotCoeff
import FLTForHuman.ModularCurve.TateSlots.Convergence
import FLTForHuman.TateCurve.SeriesIdentities
import FLTForHuman.TateCurve.QShift

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace TateCanonicalModel

end TateCanonicalModel

open HahnSeries Polynomial

namespace ModularCurve

-- pin: `W4B.B2.natCast_b_eq_tateB` (`S_ModularCurve_tateUniv_equation.lean:545`).  The port's
-- `W4B.B2` namespace is the pin's, nested under `ModularCurve` as in
-- `TateSlots/Convergence.lean`; the statement is the pin's.
namespace W4B

namespace B2

theorem natCast_b_eq_tateB (n : ℕ) : ((TateCurve.b n : ℕ) : ℤ) = tateB n := by
  have h12 : (12 : ℤ) ≠ 0 := by norm_num
  have hL : ((TateCurve.b n : ℕ) : ℤ) * 12 = 5 * (n : ℤ) ^ 3 + 7 * (n : ℤ) ^ 5 := by
    exact_mod_cast TateCurve.b_mul_twelve n
  have hR : tateB n * 12 = 5 * (n : ℤ) ^ 3 + 7 * (n : ℤ) ^ 5 := by
    linarith [twelve_mul_tateB n]
  exact mul_right_cancel₀ h12 (hL.trans hR.symm)

end B2

end W4B

section TieToric

attribute [local instance] rankOneLaurent w4bNormed

variable (K : Type*) [Field K]

theorem single_zero_eq_C (c : K) : HahnSeries.single (0 : ℤ) c = HahnSeries.C c := rfl

theorem xfun_single_zero (c : K) :
    TateCurve.xfun (HahnSeries.single (0 : ℤ) c) = HahnSeries.single (0 : ℤ) (c / (1 - c) ^ 2) := by
  have h1 : (1 : LaurentSeries K) - HahnSeries.C c = HahnSeries.C (1 - c) := by
    rw [map_sub, map_one]
  rw [single_zero_eq_C, single_zero_eq_C, TateCurve.xfun, h1, ← map_pow, ← map_div₀]

theorem yfun_single_zero (c : K) :
    TateCurve.yfun (HahnSeries.single (0 : ℤ) c)
      = HahnSeries.single (0 : ℤ) (c ^ 2 / (1 - c) ^ 3) := by
  have h1 : (1 : LaurentSeries K) - HahnSeries.C c = HahnSeries.C (1 - c) := by
    rw [map_sub, map_one]
  rw [single_zero_eq_C, single_zero_eq_C, TateCurve.yfun, h1, ← map_pow, ← map_pow, ← map_div₀]

theorem xDivTerm_single_zero (c : K) (e : ℕ) :
    TateCurve.xDivTerm (HahnSeries.single (0 : ℤ) c) e
      = HahnSeries.single (0 : ℤ) ((e : K) * (c ^ e + c⁻¹ ^ e - 2)) := by
  simp only [single_zero_eq_C, TateCurve.xDivTerm, map_mul, map_add, map_sub, map_pow,
    map_inv₀, map_natCast, map_ofNat]

theorem yDivTerm_single_zero (c : K) (e : ℕ) :
    TateCurve.yDivTerm (HahnSeries.single (0 : ℤ) c) e
      = HahnSeries.single (0 : ℤ)
          (((e.choose 2 : ℕ) : K) * (c ^ e - c⁻¹ ^ e) - (e : K) * c⁻¹ ^ e + (e : K)) := by
  simp only [single_zero_eq_C, TateCurve.yDivTerm, map_mul, map_add, map_sub, map_pow,
    map_inv₀, map_natCast]

theorem xCoeff_single_zero (c : K) (M : ℕ) :
    TateCurve.xCoeff (HahnSeries.single (0 : ℤ) c) M
      = HahnSeries.single (0 : ℤ) (∑ e ∈ M.divisors, (e : K) * (c ^ e + c⁻¹ ^ e - 2)) := by
  rw [TateCurve.xCoeff]
  simp only [single_zero_eq_C]
  rw [map_sum (HahnSeries.C : K →+* HahnSeries ℤ K) _ M.divisors]
  exact Finset.sum_congr rfl fun e _ => xDivTerm_single_zero K c e

theorem yCoeff_single_zero (c : K) (M : ℕ) :
    TateCurve.yCoeff (HahnSeries.single (0 : ℤ) c) M
      = HahnSeries.single (0 : ℤ) (∑ e ∈ M.divisors,
          (((e.choose 2 : ℕ) : K) * (c ^ e - c⁻¹ ^ e) - (e : K) * c⁻¹ ^ e + (e : K))) := by
  rw [TateCurve.yCoeff]
  simp only [single_zero_eq_C]
  rw [map_sum (HahnSeries.C : K →+* HahnSeries ℤ K) _ M.divisors]
  exact Finset.sum_congr rfl fun e _ => yDivTerm_single_zero K c e

theorem single_zero_mul_tateQ_pow_coeff (x : K) (p M' : ℕ) (m : ℤ) :
    (HahnSeries.single (0 : ℤ) x * (tateQ K p) ^ M').coeff m
      = if m = ((p * M' : ℕ) : ℤ) then x else 0 := by
  rw [tateQ, HahnSeries.single_pow, one_pow, HahnSeries.single_mul_single, zero_add, mul_one,
    show M' • ((p : ℕ) : ℤ) = ((p * M' : ℕ) : ℤ) from by push_cast [nsmul_eq_mul]; ring_nf,
    HahnSeries.coeff_single]
  split_ifs <;> rfl

theorem toric_tail_hf (p : ℕ) [NeZero p] (x : ℕ → K) :
    ∀ N : ℕ, ∀ m : ℤ, m < (N : ℤ) * (p : ℤ) →
      (HahnSeries.single (0 : ℤ) (x (N + 1)) * (tateQ K p) ^ (N + 1)).coeff m = 0 := by
  intro N m hm
  rw [single_zero_mul_tateQ_pow_coeff, ite_eq_right]
  intro hcon
  have h1 : N * p ≤ p * (N + 1) := by
    rw [Nat.mul_succ, Nat.mul_comm N p]
    exact Nat.le_add_right _ _
  have h2 : ((N * p : ℕ) : ℤ) ≤ ((p * (N + 1) : ℕ) : ℤ) := Int.ofNat_le.mpr h1
  push_cast at h2
  omega

theorem toric_tail_hg (p : ℕ) [NeZero p] (x : ℕ → K) (x0 : K) (A : LaurentSeries K)
    (hA0 : A.coeff 0 = x0)
    (hAneg : ∀ m : ℕ, A.coeff (Int.negSucc m) = 0)
    (hAmul : ∀ {M : ℕ}, M ≠ 0 → A.coeff ((p * M : ℕ) : ℤ) = x M)
    (hAnd : ∀ {m : ℕ}, ¬ p ∣ m → A.coeff (m : ℤ) = 0) :
    ∀ m : ℤ, (A - HahnSeries.single (0 : ℤ) x0).coeff m
      = ∑ N ∈ Finset.range (m.toNat / p + 1),
          (HahnSeries.single (0 : ℤ) (x (N + 1)) * (tateQ K p) ^ (N + 1)).coeff m := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  intro m
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_single,
    Finset.sum_congr rfl fun N _ => single_zero_mul_tateQ_pow_coeff K (x (N + 1)) p (N + 1) m]
  rcases m with m | m
  · simp only [Int.ofNat_eq_natCast]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.cast_zero, ite_true]
      rw [hA0, sub_self]
      rw [show (0 : ℤ).toNat = 0 from rfl, Nat.zero_div, Finset.sum_range_one,
        ite_eq_right (fun h : (0 : ℤ) = ((p * (0 + 1) : ℕ) : ℤ) => NeZero.ne p (by omega))]
    · by_cases hpm : p ∣ m
      · obtain ⟨M, rfl⟩ := hpm
        have hM0 : M ≠ 0 := fun h => hm0 (by rw [h, Nat.mul_zero])
        have hpM : p * M ≠ 0 := Nat.mul_ne_zero hp.ne' hM0
        rw [hAmul hM0, ite_eq_right (fun h => hpM (by exact_mod_cast h)), sub_zero,
          Int.toNat_natCast, Nat.mul_div_cancel_left M hp]
        have hM1 : M - 1 + 1 = M := by omega
        rw [Finset.sum_eq_single (M - 1)]
        · rw [hM1, ite_eq_left rfl]
        · intro N hN hne
          rw [ite_eq_right]
          intro hcon
          have hMe : p * M = p * (N + 1) := by exact_mod_cast hcon
          have := Nat.eq_of_mul_eq_mul_left hp hMe
          omega
        · intro hM1m
          exact absurd (Finset.mem_range.mpr (by omega)) hM1m
      · rw [hAnd hpm, ite_eq_right (fun h : (m : ℤ) = 0 => hm0 (by exact_mod_cast h)), sub_zero]
        symm
        apply Finset.sum_eq_zero
        intro N _
        rw [ite_eq_right]
        intro hcon
        exact hpm ⟨N + 1, by exact_mod_cast hcon⟩
  · rw [hAneg m, ite_eq_right (by omega : ¬ Int.negSucc m = 0), sub_zero]
    symm
    apply Finset.sum_eq_zero
    intro N _
    rw [ite_eq_right]
    omega

theorem tie_toricPoint_fst (p : ℕ) [NeZero p] (c : K) (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    TateCurve.pointX (tateQ K p) (HahnSeries.single (0 : ℤ) c) = (toricPoint K p c).1 := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hts : (∑' N : ℕ, TateCurve.xCoeff (HahnSeries.single (0 : ℤ) c) (N + 1)
        * (tateQ K p) ^ (N + 1))
      = (toricPoint K p c).1 - TateCurve.xfun (HahnSeries.single (0 : ℤ) c) := by
    refine tsum_of_coeff_lt_eq_zero hp _ (fun N m hm => ?_) _ (fun m => ?_)
    · rw [xCoeff_single_zero]
      exact toric_tail_hf K p (fun M => ∑ e ∈ M.divisors, (e : K) * (c ^ e + c⁻¹ ^ e - 2)) N m hm
    · rw [(Finset.sum_congr rfl fun N _ => by rw [xCoeff_single_zero] :
          ∑ N ∈ Finset.range (m.toNat / p + 1),
            (TateCurve.xCoeff (HahnSeries.single (0 : ℤ) c) (N + 1) * (tateQ K p) ^ (N + 1)).coeff m
          = ∑ N ∈ Finset.range (m.toNat / p + 1),
            (HahnSeries.single (0 : ℤ) (∑ e ∈ (N + 1).divisors, (e : K) * (c ^ e + c⁻¹ ^ e - 2))
              * (tateQ K p) ^ (N + 1)).coeff m),
        xfun_single_zero]
      exact toric_tail_hg K p _ _ _ (toricPoint_fst_coeff_zero K p c)
        (fun m => by rw [toricPoint_fst, W4B.B2.ofPowerSeries_coeff_int,
          ite_eq_right (show ¬ (0 : ℤ) ≤ Int.negSucc m by omega)])
        (fun {M} hM0 => toricPoint_fst_coeff_mul K p hp c hM0)
        (fun {m} hpm => toricPoint_fst_coeff_of_not_dvd K p c hpm) m
  have hqX := TateCurve.pointX_qExpansion (tateQ_ne_zero p) (nnnorm_tateQ_lt_one p)
    (HahnSeries.single_ne_zero hc0) (tateQ_zpow_mul_single_zero_ne_one hc0 hc1)
    (nnnorm_tateQ_mul_single_lt_one p 0 hc0) (nnnorm_tateQ_mul_single_inv_lt_one p hp hc0)
  rw [hqX, hts, add_comm, sub_add_cancel]

theorem tie_toricPoint_snd (p : ℕ) [NeZero p] (c : K) (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    TateCurve.pointY (tateQ K p) (HahnSeries.single (0 : ℤ) c) = (toricPoint K p c).2 := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hts : (∑' N : ℕ, TateCurve.yCoeff (HahnSeries.single (0 : ℤ) c) (N + 1)
        * (tateQ K p) ^ (N + 1))
      = (toricPoint K p c).2 - TateCurve.yfun (HahnSeries.single (0 : ℤ) c) := by
    refine tsum_of_coeff_lt_eq_zero hp _ (fun N m hm => ?_) _ (fun m => ?_)
    · rw [yCoeff_single_zero]
      exact toric_tail_hf K p (fun M => ∑ e ∈ M.divisors,
        (((e.choose 2 : ℕ) : K) * (c ^ e - c⁻¹ ^ e) - (e : K) * c⁻¹ ^ e + (e : K))) N m hm
    · rw [(Finset.sum_congr rfl fun N _ => by rw [yCoeff_single_zero] :
          ∑ N ∈ Finset.range (m.toNat / p + 1),
            (TateCurve.yCoeff (HahnSeries.single (0 : ℤ) c) (N + 1) * (tateQ K p) ^ (N + 1)).coeff m
          = ∑ N ∈ Finset.range (m.toNat / p + 1),
            (HahnSeries.single (0 : ℤ) (∑ e ∈ (N + 1).divisors,
                (((e.choose 2 : ℕ) : K) * (c ^ e - c⁻¹ ^ e) - (e : K) * c⁻¹ ^ e + (e : K)))
              * (tateQ K p) ^ (N + 1)).coeff m),
        yfun_single_zero]
      exact toric_tail_hg K p _ _ _ (toricPoint_snd_coeff_zero K p c)
        (fun m => by rw [toricPoint_snd, W4B.B2.ofPowerSeries_coeff_int,
          ite_eq_right (show ¬ (0 : ℤ) ≤ Int.negSucc m by omega)])
        (fun {M} hM0 => toricPoint_snd_coeff_mul_eq_sum_divisors K p hp c hM0)
        (fun {m} hpm => toricPoint_snd_coeff_of_not_dvd K p c hpm) m
  have hqY := TateCurve.pointY_qExpansion (tateQ_ne_zero p) (nnnorm_tateQ_lt_one p)
    (HahnSeries.single_ne_zero hc0) (tateQ_zpow_mul_single_zero_ne_one hc0 hc1)
    (nnnorm_tateQ_mul_single_lt_one p 0 hc0) (nnnorm_tateQ_mul_single_inv_lt_one p hp hc0)
  rw [hqY, hts, add_comm, sub_add_cancel]

end TieToric

section TieNonToric

attribute [local instance] rankOneLaurent w4bNormed

variable (K : Type*) [Field K]

theorem xfun_single_eq (j : ℕ) (hj : 0 < j) (c : K) :
    TateCurve.xfun (HahnSeries.single (j : ℤ) c)
      = HahnSeries.ofPowerSeries ℤ K (headX K j c) := by
  rw [TateCurve.xfun]; exact single_div_one_sub_sq K j hj c

theorem yfun_single_eq (j : ℕ) (hj : 0 < j) (c : K) :
    TateCurve.yfun (HahnSeries.single (j : ℤ) c)
      = HahnSeries.ofPowerSeries ℤ K (headY K j c) := by
  rw [TateCurve.yfun]; exact single_sq_div_one_sub_cube K j hj c

theorem single_pow' (j : ℕ) (c : K) (e : ℕ) :
    (HahnSeries.single (j : ℤ) c) ^ e = HahnSeries.single ((j * e : ℕ) : ℤ) (c ^ e) := by
  rw [HahnSeries.single_pow]; congr 1; push_cast [nsmul_eq_mul]; ring_nf

theorem single_inv_pow' (j : ℕ) (c : Kˣ) (e : ℕ) :
    (HahnSeries.single (j : ℤ) (c : K))⁻¹ ^ e
      = HahnSeries.single (-((j * e : ℕ) : ℤ)) (((c⁻¹ : Kˣ) : K) ^ e) := by
  rw [HahnSeries.inv_single, HahnSeries.single_pow]
  congr 1
  · push_cast [nsmul_eq_mul]; ring_nf
  · rw [Units.val_inv_eq_inv_val, inv_pow]

theorem tateQ_pow_eq_single (p M : ℕ) :
    (tateQ K p) ^ M = HahnSeries.single ((p * M : ℕ) : ℤ) (1 : K) := by
  rw [tateQ, HahnSeries.single_pow, one_pow]; congr 1; push_cast [nsmul_eq_mul]; ring_nf

theorem two_eq_single_zero_two : (2 : LaurentSeries K) = HahnSeries.single (0 : ℤ) (2 : K) := by
  rw [show (2 : LaurentSeries K) = ((2 : ℕ) : LaurentSeries K) from by norm_num,
    ← HahnSeries.single_zero_natCast]
  norm_num

theorem coeff_xCoeff_single_mul_tateQ_pow (p : ℕ) (c : Kˣ) (j : ℕ) (M' : ℕ) (m : ℤ) :
    (TateCurve.xCoeff (HahnSeries.single (j : ℤ) (c : K)) M' * (tateQ K p) ^ M').coeff m
      = ∑ e ∈ M'.divisors, (e : K) *
          ((if m = ((p * M' + j * e : ℕ) : ℤ) then (c : K) ^ e else 0)
            + (if m + ((j * e : ℕ) : ℤ) = ((p * M' : ℕ) : ℤ) then ((c⁻¹ : Kˣ) : K) ^ e else 0)
            - (if m = ((p * M' : ℕ) : ℤ) then 2 else 0)) := by
  rw [TateCurve.xCoeff, Finset.sum_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [TateCurve.xDivTerm, single_pow' K j (c : K) e, single_inv_pow' K j c e, tateQ_pow_eq_single,
    two_eq_single_zero_two, ← HahnSeries.single_zero_natCast, mul_assoc,
    HahnSeries.coeff_single_zero_mul, sub_mul, add_mul,
    HahnSeries.single_mul_single, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
    HahnSeries.coeff_sub, HahnSeries.coeff_add,
    HahnSeries.coeff_single, HahnSeries.coeff_single, HahnSeries.coeff_single]
  simp only [mul_one, zero_add, Nat.cast_add, Nat.cast_mul]
  split_ifs with h1 h2 h3 h4 h5 h6 <;>
    (try rfl) <;> exfalso <;> omega

theorem coeff_yCoeff_single_mul_tateQ_pow (p : ℕ) (c : Kˣ) (j : ℕ) (M' : ℕ) (m : ℤ) :
    (TateCurve.yCoeff (HahnSeries.single (j : ℤ) (c : K)) M' * (tateQ K p) ^ M').coeff m
      = ∑ e ∈ M'.divisors,
          ((if m = ((p * M' + j * e : ℕ) : ℤ) then ((e.choose 2 : ℕ) : K) * (c : K) ^ e else 0)
            - (if m + ((j * e : ℕ) : ℤ) = ((p * M' : ℕ) : ℤ)
                then (((e + 1).choose 2 : ℕ) : K) * ((c⁻¹ : Kˣ) : K) ^ e else 0)
            + (if m = ((p * M' : ℕ) : ℤ) then (e : K) else 0)) := by
  rw [TateCurve.yCoeff, Finset.sum_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have pascal : (((e + 1).choose 2 : ℕ) : K) = ((e.choose 2 : ℕ) : K) + (e : K) := by
    have h : (e + 1).choose 2 = e + e.choose 2 := by
      simpa [Nat.choose_one_right] using Nat.choose_succ_succ' e 1
    rw [h]; push_cast; ring
  rw [TateCurve.yDivTerm, single_pow' K j (c : K) e, single_inv_pow' K j c e, tateQ_pow_eq_single,
    ← HahnSeries.single_zero_natCast, ← HahnSeries.single_zero_natCast]
  simp only [mul_sub, add_mul, sub_mul, HahnSeries.single_mul_single,
    HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_single,
    mul_one, zero_add, Nat.cast_add, Nat.cast_mul, pascal]
  split_ifs <;> (try ((exfalso); omega)) <;> ring_nf

theorem nonToric_x_tail_hf (p : ℕ) [NeZero p] (c : Kˣ) (j : ℕ) (hj : 0 < j) (hjp : j < p) :
    ∀ N : ℕ, ∀ m : ℤ, m < (N : ℤ) * ((1 : ℕ) : ℤ) →
      (TateCurve.xCoeff (HahnSeries.single (j : ℤ) (c : K)) (N + 1)
        * (tateQ K p) ^ (N + 1)).coeff m = 0 := by
  intro N m hm
  simp only [Nat.cast_one, mul_one] at hm
  rw [coeff_xCoeff_single_mul_tateQ_pow]
  refine Finset.sum_eq_zero fun e he => ?_
  have heN : e ≤ N + 1 := Nat.le_of_dvd (Nat.succ_pos N) (Nat.mem_divisors.mp he).1
  have hpN : ((p * (N + 1) : ℕ) : ℤ) = (p : ℤ) * ((N : ℤ) + 1) := by push_cast; ring
  have hjpe : ((j * e : ℕ) : ℤ) = (j : ℤ) * (e : ℤ) := by push_cast; ring
  have hpNje : ((p * (N + 1) + j * e : ℕ) : ℤ) = (p : ℤ) * ((N : ℤ) + 1) + (j : ℤ) * (e : ℤ) := by
    push_cast; ring
  have hb1 : (N : ℤ) < (p : ℤ) * ((N : ℤ) + 1) := by
    nlinarith [(Nat.cast_lt (α := ℤ)).mpr (hj.trans hjp)]
  have hb2 : (N : ℤ) < (p : ℤ) * ((N : ℤ) + 1) - (j : ℤ) * (e : ℤ) := by
    have h1 : (j : ℤ) * (e : ℤ) ≤ (j : ℤ) * ((N : ℤ) + 1) := by
      have h := (Nat.cast_le (α := ℤ)).mpr heN
      nlinarith [(Nat.cast_nonneg (α := ℤ) j)]
    have h2 : (p : ℤ) * ((N : ℤ) + 1) - (j : ℤ) * ((N : ℤ) + 1) ≥ (N : ℤ) + 1 := by
      have hpj : (p : ℤ) - (j : ℤ) ≥ 1 := by
        have := (Nat.cast_lt (α := ℤ)).mpr hjp; omega
      nlinarith [(Nat.cast_nonneg (α := ℤ) N)]
    linarith
  rw [ite_eq_right, ite_eq_right, ite_eq_right]
  · ring
  · rw [hpN]; exact fun h => absurd h (by linarith)
  · rw [hjpe, hpN]; exact fun h => absurd h (by linarith)
  · rw [hpNje]; exact fun h => absurd h (by linarith)

theorem nonToric_y_tail_hf (p : ℕ) [NeZero p] (c : Kˣ) (j : ℕ) (hj : 0 < j) (hjp : j < p) :
    ∀ N : ℕ, ∀ m : ℤ, m < (N : ℤ) * ((1 : ℕ) : ℤ) →
      (TateCurve.yCoeff (HahnSeries.single (j : ℤ) (c : K)) (N + 1)
        * (tateQ K p) ^ (N + 1)).coeff m = 0 := by
  intro N m hm
  simp only [Nat.cast_one, mul_one] at hm
  rw [coeff_yCoeff_single_mul_tateQ_pow]
  refine Finset.sum_eq_zero fun e he => ?_
  have heN : e ≤ N + 1 := Nat.le_of_dvd (Nat.succ_pos N) (Nat.mem_divisors.mp he).1
  have hpN : ((p * (N + 1) : ℕ) : ℤ) = (p : ℤ) * ((N : ℤ) + 1) := by push_cast; ring
  have hjpe : ((j * e : ℕ) : ℤ) = (j : ℤ) * (e : ℤ) := by push_cast; ring
  have hpNje : ((p * (N + 1) + j * e : ℕ) : ℤ) = (p : ℤ) * ((N : ℤ) + 1) + (j : ℤ) * (e : ℤ) := by
    push_cast; ring
  have hb1 : (N : ℤ) < (p : ℤ) * ((N : ℤ) + 1) := by
    nlinarith [(Nat.cast_lt (α := ℤ)).mpr (hj.trans hjp)]
  have hb2 : (N : ℤ) < (p : ℤ) * ((N : ℤ) + 1) - (j : ℤ) * (e : ℤ) := by
    have h1 : (j : ℤ) * (e : ℤ) ≤ (j : ℤ) * ((N : ℤ) + 1) := by
      have h := (Nat.cast_le (α := ℤ)).mpr heN
      nlinarith [(Nat.cast_nonneg (α := ℤ) j)]
    have h2 : (p : ℤ) * ((N : ℤ) + 1) - (j : ℤ) * ((N : ℤ) + 1) ≥ (N : ℤ) + 1 := by
      have hpj : (p : ℤ) - (j : ℤ) ≥ 1 := by
        have := (Nat.cast_lt (α := ℤ)).mpr hjp; omega
      nlinarith [(Nat.cast_nonneg (α := ℤ) N)]
    linarith
  rw [ite_eq_right, ite_eq_right, ite_eq_right]
  · ring
  · rw [hpN]; exact fun h => absurd h (by linarith)
  · rw [hjpe, hpN]; exact fun h => absurd h (by linarith)
  · rw [hpNje]; exact fun h => absurd h (by linarith)

theorem sum_range_shift_of_ends (F : ℕ → K) (n : ℕ) (h0 : F 0 = 0) (htop : F (n + 1) = 0) :
    ∑ M ∈ Finset.range (n + 1), F M = ∑ N ∈ Finset.range (n + 1), F (N + 1) := by
  have h2 : ∑ M ∈ Finset.range (n + 2), F M = ∑ M ∈ Finset.range (n + 1), F M := by
    rw [Finset.sum_range_succ, htop, add_zero]
  rw [← h2, Finset.sum_range_succ', h0, add_zero]

theorem nonToric_x_tail_hg (p : ℕ) [NeZero p] (c : Kˣ) (j : ℕ) (hj : 0 < j) (hjp : j < p) :
    ∀ m : ℤ,
      ((nonToricPoint K p c j).1 - TateCurve.xfun (HahnSeries.single (j : ℤ) (c : K))).coeff m
        = ∑ N ∈ Finset.range (m.toNat / 1 + 1),
            (TateCurve.xCoeff (HahnSeries.single (j : ℤ) (c : K)) (N + 1)
              * (tateQ K p) ^ (N + 1)).coeff m := by
  intro m
  rcases m with n | n
  · simp only [Int.ofNat_eq_natCast]
    rw [HahnSeries.coeff_sub, nonToricPoint_fst, xfun_single_eq K j hj (c : K),
      W4B.B2.ofPowerSeries_coeff_int, W4B.B2.ofPowerSeries_coeff_int,
      ite_eq_left (Int.natCast_nonneg n),
      ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast,
      TateSlots.coeff_slotSubst_tateUnivX p c j hj hjp n, coeff_headX, add_sub_cancel_left,
      Nat.div_one,
      Finset.sum_congr rfl fun N _ =>
        coeff_xCoeff_single_mul_tateQ_pow K p c j (N + 1) ((n : ℕ) : ℤ)]
    have hp1 : 1 ≤ p := Nat.pos_of_ne_zero (NeZero.ne p)
    have htop : ∑ e ∈ (n + 1).divisors, (e : K) *
        ((if n = p * (n + 1) + j * e then (c : K) ^ e else 0)
          + (if n + j * e = p * (n + 1) then ((c⁻¹ : Kˣ) : K) ^ e else 0)
          - (if n = p * (n + 1) then 2 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro e hd
      have he' : e ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) (Nat.mem_divisors.mp hd).1
      have h3 : j * e ≤ j * (n + 1) := Nat.mul_le_mul_left j he'
      have h4 : (j + 1) * (n + 1) ≤ p * (n + 1) :=
        Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt hjp)
      have h5 : (j + 1) * (n + 1) = j * (n + 1) + (n + 1) := by ring
      have h6 : 1 * (n + 1) ≤ p * (n + 1) := Nat.mul_le_mul_right (n + 1) hp1
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      ring
    have h0 : ∑ e ∈ (0 : ℕ).divisors, (e : K) *
        ((if n = p * 0 + j * e then (c : K) ^ e else 0)
          + (if n + j * e = p * 0 then ((c⁻¹ : Kˣ) : K) ^ e else 0)
          - (if n = p * 0 then 2 else 0)) = 0 := by
      simp [Nat.divisors_zero]
    refine Eq.trans (sum_range_shift_of_ends K
      (fun M => ∑ e ∈ M.divisors, (e : K) *
        ((if n = p * M + j * e then (c : K) ^ e else 0)
          + (if n + j * e = p * M then ((c⁻¹ : Kˣ) : K) ^ e else 0)
          - (if n = p * M then 2 else 0))) n h0 htop) ?_
    refine Finset.sum_congr rfl fun N _ => Finset.sum_congr rfl fun e he => ?_
    simp only [← Nat.cast_add, Nat.cast_inj]
  · rw [HahnSeries.coeff_sub, nonToricPoint_fst, xfun_single_eq K j hj (c : K),
      W4B.B2.ofPowerSeries_coeff_int, W4B.B2.ofPowerSeries_coeff_int,
      ite_eq_right (by omega : ¬ (0 : ℤ) ≤ Int.negSucc n),
      ite_eq_right (by omega : ¬ (0 : ℤ) ≤ Int.negSucc n), sub_zero,
      show (Int.negSucc n).toNat = 0 from rfl, Nat.zero_div, Finset.sum_range_one,
      coeff_xCoeff_single_mul_tateQ_pow K p c j 1 (Int.negSucc n)]
    symm
    apply Finset.sum_eq_zero
    intro e he
    have he1 : e = 1 := by simpa [Nat.divisors_one] using he
    subst he1
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    ring

theorem nonToric_y_tail_hg (p : ℕ) [NeZero p] (c : Kˣ) (j : ℕ) (hj : 0 < j) (hjp : j < p) :
    ∀ m : ℤ,
      ((nonToricPoint K p c j).2 - TateCurve.yfun (HahnSeries.single (j : ℤ) (c : K))).coeff m
        = ∑ N ∈ Finset.range (m.toNat / 1 + 1),
            (TateCurve.yCoeff (HahnSeries.single (j : ℤ) (c : K)) (N + 1)
              * (tateQ K p) ^ (N + 1)).coeff m := by
  intro m
  rcases m with n | n
  · simp only [Int.ofNat_eq_natCast]
    rw [HahnSeries.coeff_sub, nonToricPoint_snd, yfun_single_eq K j hj (c : K),
      W4B.B2.ofPowerSeries_coeff_int, W4B.B2.ofPowerSeries_coeff_int,
      ite_eq_left (Int.natCast_nonneg n),
      ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast,
      TateSlots.coeff_slotSubst_tateUnivY p c j hj hjp n, coeff_headY, add_sub_cancel_left,
      Nat.div_one,
      Finset.sum_congr rfl fun N _ =>
        coeff_yCoeff_single_mul_tateQ_pow K p c j (N + 1) ((n : ℕ) : ℤ)]
    have hp1 : 1 ≤ p := Nat.pos_of_ne_zero (NeZero.ne p)
    have htop : ∑ e ∈ (n + 1).divisors,
        ((if n = p * (n + 1) + j * e then ((e.choose 2 : ℕ) : K) * (c : K) ^ e else 0)
          - (if n + j * e = p * (n + 1)
              then (((e + 1).choose 2 : ℕ) : K) * ((c⁻¹ : Kˣ) : K) ^ e else 0)
          + (if n = p * (n + 1) then (e : K) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro e hd
      have he' : e ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) (Nat.mem_divisors.mp hd).1
      have h3 : j * e ≤ j * (n + 1) := Nat.mul_le_mul_left j he'
      have h4 : (j + 1) * (n + 1) ≤ p * (n + 1) :=
        Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt hjp)
      have h5 : (j + 1) * (n + 1) = j * (n + 1) + (n + 1) := by ring
      have h6 : 1 * (n + 1) ≤ p * (n + 1) := Nat.mul_le_mul_right (n + 1) hp1
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      ring
    have h0 : ∑ e ∈ (0 : ℕ).divisors,
        ((if n = p * 0 + j * e then ((e.choose 2 : ℕ) : K) * (c : K) ^ e else 0)
          - (if n + j * e = p * 0
              then (((e + 1).choose 2 : ℕ) : K) * ((c⁻¹ : Kˣ) : K) ^ e else 0)
          + (if n = p * 0 then (e : K) else 0)) = 0 := by
      simp [Nat.divisors_zero]
    refine Eq.trans (sum_range_shift_of_ends K
      (fun M => ∑ e ∈ M.divisors,
        ((if n = p * M + j * e then ((e.choose 2 : ℕ) : K) * (c : K) ^ e else 0)
          - (if n + j * e = p * M
              then (((e + 1).choose 2 : ℕ) : K) * ((c⁻¹ : Kˣ) : K) ^ e else 0)
          + (if n = p * M then (e : K) else 0))) n h0 htop) ?_
    refine Finset.sum_congr rfl fun N _ => Finset.sum_congr rfl fun e he => ?_
    simp only [← Nat.cast_add, Nat.cast_inj]
  · rw [HahnSeries.coeff_sub, nonToricPoint_snd, yfun_single_eq K j hj (c : K),
      W4B.B2.ofPowerSeries_coeff_int, W4B.B2.ofPowerSeries_coeff_int,
      ite_eq_right (by omega : ¬ (0 : ℤ) ≤ Int.negSucc n),
      ite_eq_right (by omega : ¬ (0 : ℤ) ≤ Int.negSucc n), sub_zero,
      show (Int.negSucc n).toNat = 0 from rfl, Nat.zero_div, Finset.sum_range_one,
      coeff_yCoeff_single_mul_tateQ_pow K p c j 1 (Int.negSucc n)]
    symm
    apply Finset.sum_eq_zero
    intro e he
    have he1 : e = 1 := by simpa [Nat.divisors_one] using he
    subst he1
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    ring

theorem tie_nonToricPoint_fst (p : ℕ) [NeZero p] (c : Kˣ) (j : ℕ) (hj : 0 < j) (hjp : j < p) :
    TateCurve.pointX (tateQ K p) (HahnSeries.single (j : ℤ) (c : K)) = (nonToricPoint K p c j).1 := by
  have hc0 : (c : K) ≠ 0 := c.ne_zero
  have hts :=
    tsum_of_coeff_lt_eq_zero Nat.one_pos _ (nonToric_x_tail_hf K p c j hj hjp) _
      (nonToric_x_tail_hg K p c j hj hjp)
  have hqX := TateCurve.pointX_qExpansion (tateQ_ne_zero p) (nnnorm_tateQ_lt_one p)
    (HahnSeries.single_ne_zero hc0) (tateQ_zpow_mul_single_ne_one_of_pos hj hjp hc0)
    (nnnorm_tateQ_mul_single_lt_one p j hc0) (nnnorm_tateQ_mul_single_inv_lt_one p hjp hc0)
  rw [hqX, hts, add_comm, sub_add_cancel]

theorem tie_nonToricPoint_snd (p : ℕ) [NeZero p] (c : Kˣ) (j : ℕ) (hj : 0 < j) (hjp : j < p) :
    TateCurve.pointY (tateQ K p) (HahnSeries.single (j : ℤ) (c : K)) = (nonToricPoint K p c j).2 := by
  have hc0 : (c : K) ≠ 0 := c.ne_zero
  have hts :=
    tsum_of_coeff_lt_eq_zero Nat.one_pos _ (nonToric_y_tail_hf K p c j hj hjp) _
      (nonToric_y_tail_hg K p c j hj hjp)
  have hqY := TateCurve.pointY_qExpansion (tateQ_ne_zero p) (nnnorm_tateQ_lt_one p)
    (HahnSeries.single_ne_zero hc0) (tateQ_zpow_mul_single_ne_one_of_pos hj hjp hc0)
    (nnnorm_tateQ_mul_single_lt_one p j hc0) (nnnorm_tateQ_mul_single_inv_lt_one p hjp hc0)
  rw [hqY, hts, add_comm, sub_add_cancel]

end TieNonToric

section Dock

attribute [local instance] rankOneLaurent w4bNormed

variable (K : Type*) [Field K]

theorem coeffSum_tateQ_eq_tsum_lambertTerm (p : ℕ) (c : ℕ → ℕ) :
    TateCurve.coeffSum c (tateQ K p) = ∑' n, W4B.B2.lambertTerm K p c n := rfl

theorem tie_a₄ (p : ℕ) [NeZero p] :
    TateCurve.a₄ (tateQ K p) = qExpand K p (laurentOfInt K tateA4) := by
  show -(TateCurve.coeffSum (fun n => 5 * n ^ 3) (tateQ K p)) = _
  rw [coeffSum_tateQ_eq_tsum_lambertTerm]
  simp only [W4B.B2.lambertTerm]
  rw [TateSlots.tsum_lambertTerm_eq, tateA4, ← map_neg, ← map_neg]
  congr 2

theorem tie_a₆ (p : ℕ) [NeZero p] :
    TateCurve.a₆ (tateQ K p) = qExpand K p (laurentOfInt K tateA6) := by
  show -(TateCurve.coeffSum TateCurve.b (tateQ K p)) = _
  rw [coeffSum_tateQ_eq_tsum_lambertTerm]
  simp only [W4B.B2.lambertTerm]
  rw [TateSlots.tsum_lambertTerm_eq, tateA6, ← map_neg, ← map_neg]
  simp only [W4B.B2.natCast_b_eq_tateB]
  congr 2

end Dock

section UnivGlue

theorem tateBase_eq_map_slotHom (K : Type*) [CommRing K] (p : ℕ) [NeZero p] (c : Kˣ) (j : ℕ)
    (hj : 0 < j) (hjp : j < p) :
    tateBase K p = tateUnivCurve.map (slotHom K p c j hj hjp) :=
  (tateUnivCurve_map_slotHom K p c j hj hjp).symm

def genericUnit : (LaurentSeries ℚ)ˣ :=
  Units.mk0 (HahnSeries.single (1 : ℤ) (1 : ℚ)) (HahnSeries.single_ne_zero one_ne_zero)

theorem slotHom_generic_injective :
    Function.Injective (slotHom (LaurentSeries ℚ) 2 genericUnit 1 one_pos one_lt_two) := by
  intro f g h
  rw [slotHom_apply, slotHom_apply] at h
  exact slotSubst_gen_injective (HahnSeries.ofPowerSeries_injective h)

end UnivGlue

end ModularCurve

attribute [local instance] ModularCurve.rankOneLaurent ModularCurve.w4bNormed

-- The pin's own `haveI : CharZero (LaurentSeries K) := charZero_laurentSeries` at `K = LaurentSeries ℚ`
-- is an instance, so it cannot be rephrased as a `have`: the `haveI`-style linter is silenced here
-- (and only here) for that reason.
set_option linter.style.haveILetI false in
theorem ModularCurve.tateUniv_equation : tateUnivCurve.toAffine.Equation tateUnivX tateUnivY := by
  haveI : CharZero (LaurentSeries ℚ) := charZero_laurentSeries
  haveI : CharZero (LaurentSeries (LaurentSeries ℚ)) := charZero_laurentSeries
  -- the pin's `private theorem nonToricPoint_equation` (`S_ModularCurve_tateUniv_equation.lean:1052`)
  -- at `K = LaurentSeries ℚ`, `c = genericUnit`, `j = 1`; inlined here so that the module carries
  -- no second copy of the row `ModularCurve.nonToricPoint_equation` below.
  have hnt : (tateBase (LaurentSeries ℚ) 2).toAffine.Equation
      (nonToricPoint (LaurentSeries ℚ) 2 genericUnit 1).1
      (nonToricPoint (LaurentSeries ℚ) 2 genericUnit 1).2 := by
    rw [equation_tateBase_iff, ← tie_a₄ (LaurentSeries ℚ) 2, ← tie_a₆ (LaurentSeries ℚ) 2,
      ← tie_nonToricPoint_fst (LaurentSeries ℚ) 2 genericUnit 1 one_pos one_lt_two,
      ← tie_nonToricPoint_snd (LaurentSeries ℚ) 2 genericUnit 1 one_pos one_lt_two]
    exact TateCurve.equation_pointX_pointY (tateQ_ne_zero 2) (nnnorm_tateQ_lt_one 2)
      (HahnSeries.single_ne_zero genericUnit.ne_zero)
      (tateQ_zpow_mul_single_ne_one_of_pos one_pos one_lt_two genericUnit.ne_zero)
  have h := hnt
  rw [tateBase_eq_map_slotHom (LaurentSeries ℚ) 2 genericUnit 1 one_pos one_lt_two,
    nonToricPoint_fst, nonToricPoint_snd,
    ← slotHom_apply (LaurentSeries ℚ) 2 genericUnit 1 one_pos one_lt_two,
    ← slotHom_apply (LaurentSeries ℚ) 2 genericUnit 1 one_pos one_lt_two] at h
  exact (WeierstrassCurve.Affine.map_equation _ slotHom_generic_injective _ _).mp h

theorem ModularCurve.nonToricPoint_equation (K : Type*) [Field K] [CharZero K] (p : ℕ) [NeZero p] (c : Kˣ) (j : ℕ) (hj : 0 < j) (hjp : j < p) :
    (tateBase K p).toAffine.Equation (nonToricPoint K p c j).1 (nonToricPoint K p c j).2 := by
  rw [nonToricPoint_fst, nonToricPoint_snd, ← slotHom_apply K p c j hj hjp,
    ← slotHom_apply K p c j hj hjp, ← tateUnivCurve_map_slotHom K p c j hj hjp]
  exact (tateUniv_equation).map (slotHom K p c j hj hjp)

namespace ModularCurve

namespace CuspTransfer

section CoeffFormulas

variable {A : Type*} [CommRing A]

/-- The pin's `W4B.B2.ofPowerSeries_coeff_int` is stated for a `Field`; the `CuspTransfer` layer of
the pin works over a `CommRing`, so the same coefficient formula is re-derived here. -/
private theorem coeff_ofPowerSeries_int (g : PowerSeries A) (m : ℤ) :
    (HahnSeries.ofPowerSeries ℤ A g).coeff m
      = if 0 ≤ m then PowerSeries.coeff m.toNat g else 0 := by
  split_ifs with h
  · conv_lhs => rw [show m = ((m.toNat : ℕ) : ℤ) from (Int.toNat_of_nonneg h).symm]
    exact HahnSeries.ofPowerSeries_apply_coeff g m.toNat
  · rw [HahnSeries.ofPowerSeries_apply]
    refine HahnSeries.embDomain_of_notMem_range ?_
    rintro ⟨k, hk⟩
    have hk' : (k : ℤ) = m := hk
    omega

end CoeffFormulas

section Naturality

variable {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)

theorem coeffMap_ofPowerSeries (g : PowerSeries A) :
    coeffMap f (ofPowerSeries ℤ A g) = ofPowerSeries ℤ B (PowerSeries.map f g) := by
  ext n
  rw [coeffMap_coeff, coeff_ofPowerSeries_int, coeff_ofPowerSeries_int]
  split_ifs with h
  · rw [PowerSeries.coeff_map]
  · rw [map_zero]

theorem coeffMap_laurentOfInt (g : PowerSeries ℤ) :
    coeffMap f (laurentOfInt A g) = laurentOfInt B g := by
  rw [laurentOfInt_apply, laurentOfInt_apply, coeffMap_ofPowerSeries]
  congr 1
  ext n
  simp only [PowerSeries.coeff_map, eq_intCast, map_intCast]

theorem tateBase_map_coeffMap (p : ℕ) [NeZero p] :
    (tateBase A p).map (coeffMap f) = tateBase B p := by
  simp only [tateBase, tateLaurent, WeierstrassCurve.map, coeffMap_qExpand, coeffMap_laurentOfInt]

theorem equation_of_map {W : WeierstrassCurve A} {x y : A} (hf : Function.Injective f)
    (h : (W.map f).toAffine.Equation (f x) (f y)) : W.toAffine.Equation x y := by
  rw [WeierstrassCurve.Affine.equation_iff] at h ⊢
  apply hf
  simpa only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_add, map_mul, map_pow] using h

variable (p : ℕ) (c : Aˣ) (j : ℕ)

theorem map_slotSubst_tateUnivX (hj : 0 < j) (hjp : j < p) :
    PowerSeries.map f (slotSubst A p c j tateUnivX) =
      slotSubst B p (Units.map (f : A →* B) c) j tateUnivX := by
  ext n
  rw [PowerSeries.coeff_map, coeff_slotSubst_tateUnivX p c j hj hjp n,
    coeff_slotSubst_tateUnivX p (Units.map (f : A →* B) c) j hj hjp n]
  simp only [map_add, map_sub, map_sum, map_mul, map_pow, map_natCast, map_ofNat, map_zero,
    apply_ite f, Units.coe_map, Units.coe_map_inv, MonoidHom.coe_coe]

theorem map_slotSubst_tateUnivY (hj : 0 < j) (hjp : j < p) :
    PowerSeries.map f (slotSubst A p c j tateUnivY) =
      slotSubst B p (Units.map (f : A →* B) c) j tateUnivY := by
  ext n
  rw [PowerSeries.coeff_map, coeff_slotSubst_tateUnivY p c j hj hjp n,
    coeff_slotSubst_tateUnivY p (Units.map (f : A →* B) c) j hj hjp n]
  simp only [map_add, map_sub, map_sum, map_mul, map_pow, map_natCast, map_zero,
    apply_ite f, Units.coe_map, Units.coe_map_inv, MonoidHom.coe_coe]

theorem coeffMap_nonToricPoint_fst (hj : 0 < j) (hjp : j < p) :
    coeffMap f (nonToricPoint A p c j).1 = (nonToricPoint B p (Units.map (f : A →* B) c) j).1 := by
  rw [nonToricPoint_fst, nonToricPoint_fst, coeffMap_ofPowerSeries,
    map_slotSubst_tateUnivX f p c j hj hjp]

theorem coeffMap_nonToricPoint_snd (hj : 0 < j) (hjp : j < p) :
    coeffMap f (nonToricPoint A p c j).2 = (nonToricPoint B p (Units.map (f : A →* B) c) j).2 := by
  rw [nonToricPoint_snd, nonToricPoint_snd, coeffMap_ofPowerSeries,
    map_slotSubst_tateUnivY f p c j hj hjp]

end Naturality

section Universal

abbrev U : Type := Localization.Away (Polynomial.X : Polynomial ℤ)

theorem isUnit_algebraMap_X : IsUnit (algebraMap ℤ[X] U X) :=
  IsLocalization.Away.algebraMap_isUnit Polynomial.X

noncomputable def cU : Uˣ := isUnit_algebraMap_X.unit

@[scoped simp] theorem val_cU : (cU : U) = algebraMap ℤ[X] U X := rfl

noncomputable def g₀ : ℤ[X] →+* RatFunc ℚ :=
  (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

theorem g₀_X : g₀ X = RatFunc.X := by
  simp [g₀, RatFunc.algebraMap_X]

theorem g₀_injective : Function.Injective g₀ :=
  (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)).comp
    (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)

theorem isUnit_g₀_X : IsUnit (g₀ X) := by
  rw [g₀_X]; exact isUnit_iff_ne_zero.mpr RatFunc.X_ne_zero

noncomputable def ι : U →+* RatFunc ℚ :=
  IsLocalization.Away.lift Polynomial.X isUnit_g₀_X

theorem ι_algebraMap (a : ℤ[X]) : ι (algebraMap ℤ[X] U a) = g₀ a :=
  IsLocalization.Away.lift_eq Polynomial.X isUnit_g₀_X a

theorem ι_injective : Function.Injective ι := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Polynomial.X : Polynomial ℤ)) z
  dsimp only at e
  subst e
  have hs : IsUnit (ι (algebraMap (Polynomial ℤ) U s)) := by
    obtain ⟨n, hn⟩ := s.2
    rw [ι_algebraMap, ← hn, map_pow]
    exact isUnit_g₀_X.pow n
  have h1 : ι (IsLocalization.mk' U a s) * ι (algebraMap (Polynomial ℤ) U s) = g₀ a := by
    rw [← map_mul, IsLocalization.mk'_spec, ι_algebraMap]
  rw [hz, zero_mul] at h1
  have ha : a = 0 := g₀_injective (by rw [← h1, map_zero])
  rw [ha, IsLocalization.mk'_zero]

variable (K : Type*) [CommRing K] (c : Kˣ)

noncomputable def toK : U →+* K :=
  IsLocalization.Away.lift Polynomial.X
    (g := Polynomial.eval₂RingHom (Int.castRingHom K) (c : K))
    (by rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]; exact c.isUnit)

theorem toK_cU : Units.map (toK K c : U →* K) cU = c := by
  ext
  rw [Units.coe_map, MonoidHom.coe_coe, val_cU, toK, IsLocalization.Away.lift_eq,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

end Universal

theorem equation_universal (p : ℕ) [NeZero p] (j : ℕ) (hj : 0 < j) (hjp : j < p) :
    (tateBase U p).toAffine.Equation (nonToricPoint U p cU j).1 (nonToricPoint U p cU j).2 := by
  have hF := nonToricPoint_equation (RatFunc ℚ) p (Units.map (ι : U →* RatFunc ℚ) cU) j hj hjp
  rw [← tateBase_map_coeffMap ι p, ← coeffMap_nonToricPoint_fst ι p cU j hj hjp,
    ← coeffMap_nonToricPoint_snd ι p cU j hj hjp] at hF
  exact equation_of_map (coeffMap ι) (coeffMap_injective (f := ι) ι_injective) hF

end CuspTransfer

end ModularCurve

theorem ModularCurve.equation_tateBase_nonToricPoint (K : Type*) [CommRing K] (p : ℕ)
    [NeZero p] (c : Kˣ) (j : ℕ) (hj : 0 < j) (hjp : j < p) :
    (tateBase K p).toAffine.Equation (nonToricPoint K p c j).1 (nonToricPoint K p c j).2 := by
  have h : ((tateBase CuspTransfer.U p).map (coeffMap (CuspTransfer.toK K c))).toAffine.Equation
      (coeffMap (CuspTransfer.toK K c) (nonToricPoint CuspTransfer.U p CuspTransfer.cU j).1)
      (coeffMap (CuspTransfer.toK K c) (nonToricPoint CuspTransfer.U p CuspTransfer.cU j).2) :=
    (CuspTransfer.equation_universal p j hj hjp).map (coeffMap (CuspTransfer.toK K c))
  rwa [CuspTransfer.tateBase_map_coeffMap, CuspTransfer.coeffMap_nonToricPoint_fst _ p CuspTransfer.cU j hj hjp,
    CuspTransfer.coeffMap_nonToricPoint_snd _ p CuspTransfer.cU j hj hjp, CuspTransfer.toK_cU] at h

/-
  `q`-expansion certificate for the analytic Tate `x`-coordinate at real
  non-integer parameters, used by the Route-2 transfer to formal `SymAddHyps`.
-/
module

public import FLTForHuman.ModularCurve.TateXAnalytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import FLTForHuman.ModularCurve.TateXAlgebra
public import FLTForHuman.ModularForms.WeightOne.LevelOneHauptmodul

@[expose] public section

set_option autoImplicit false
noncomputable section

open Complex Real Filter Finset Function
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm BigOperators NNReal
open UpperHalfPlane hiding I
open ModularForm CuspForm ModularForm.CuspForm Polynomial Real.Polynomial
open PeriodPair WLight WLight.WeierstrassPPkg

namespace ModularCurve.TateX

private lemma norm_xDivTerm_le_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) {m : ℕ} (hm : 0 < m) :
    ‖TateCurve.xDivTerm u m‖ ≤ 4 * (m : ℝ) := by
  rw [TateCurve.xDivTerm, norm_mul, Complex.norm_natCast]
  have h1 : ‖u ^ m‖ = 1 := by rw [norm_pow, hu, one_pow]
  have h2 : ‖u⁻¹ ^ m‖ = 1 := by rw [norm_pow, norm_inv, hu, inv_one, one_pow]
  have h3 : ‖(m : ℂ)‖ = (m : ℝ) := Complex.norm_natCast m
  have hinner : ‖u ^ m + u⁻¹ ^ m - 2‖ ≤ 4 := by
    have hA : ‖u ^ m + u⁻¹ ^ m‖ ≤ 2 := by
      have h := norm_add_le (u ^ m) (u⁻¹ ^ m)
      rw [h1, h2] at h
      norm_num at h ⊢
      exact h
    have hB : ‖u ^ m + u⁻¹ ^ m - 2‖ ≤ ‖u ^ m + u⁻¹ ^ m‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
    have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  nlinarith

private lemma nat_le_pow_div {C : ℝ} (hC : 1 < C) (m : ℕ) :
    (m : ℝ) ≤ C ^ m / (C - 1) := by
  have hd : 0 < C - 1 := by linarith
  have hbern : 1 + (m : ℝ) * (C - 1) ≤ C ^ m := by
    have := one_add_mul_le_pow (a := C - 1) (by linarith : (-2 : ℝ) ≤ C - 1) m
    simpa [add_sub_cancel] using this
  rw [le_div_iff₀ hd]
  nlinarith

/-- Grouping of a `ℕ × ℕ` double sum with a polynomial/exponential majorant. -/
private lemma tsum_succ_prod_eq_tsum_divisors_of_bound
    {h : ℕ → ℂ} {C K0 : ℝ} (hC1 : 1 ≤ C) (hK0 : 0 ≤ K0)
    (hh : ∀ m : ℕ, 0 < m → ‖h m‖ ≤ K0 * C ^ m) {r : ℂ} (hrC : ‖r‖ * C < 1) :
    ∑' p : ℕ × ℕ, h (p.2 + 1) * r ^ ((p.1 + 1) * (p.2 + 1)) =
      ∑' N : ℕ, (∑ d ∈ (N + 1).divisors, h d) * r ^ (N + 1) := by
  classical
  rcases eq_or_lt_of_le hK0 with hK0eq | hK0pos
  · -- K0 = 0, all coefficients vanish
    have hz : ∀ m : ℕ, 0 < m → h m = 0 := by
      intro m hm
      have hle := hh m hm
      have : ‖h m‖ ≤ 0 := by simpa [← hK0eq] using hle
      exact norm_le_zero_iff.mp this
    have hleft : (fun p : ℕ × ℕ => h (p.2 + 1) * r ^ ((p.1 + 1) * (p.2 + 1))) = 0 := by
      funext p; simp [hz (p.2 + 1) (by omega)]
    have hright : (fun N : ℕ => (∑ d ∈ (N + 1).divisors, h d) * r ^ (N + 1)) = 0 := by
      funext N
      have : (∑ d ∈ (N + 1).divisors, h d) = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        have hpos : 0 < d := Nat.pos_of_mem_divisors hd
        exact hz d hpos
      simp [this]
    rw [hleft, hright]
    change (∑' _ : ℕ × ℕ, (0 : ℂ)) = (∑' _ : ℕ, (0 : ℂ))
    rw [tsum_zero, tsum_zero]
  · let h' : ℕ → ℂ := fun m => ((K0 : ℂ)⁻¹) * h m
    have hh' : ∀ m : ℕ, 0 < m → ‖h' m‖ ≤ C ^ m := by
      intro m hm
      dsimp [h']
      have hnormK : ‖((K0 : ℂ)⁻¹)‖ = K0⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hK0pos.le]
      rw [norm_mul, hnormK]
      have hle := hh m hm
      calc K0⁻¹ * ‖h m‖ ≤ K0⁻¹ * (K0 * C ^ m) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = C ^ m := by field_simp [hK0pos.ne']
    have hEq := TateCurve.tsum_succ_prod_eq_tsum_divisors (h := h') hC1 hh' hrC
    have hL : (∑' p : ℕ × ℕ, h (p.2 + 1) * r ^ ((p.1 + 1) * (p.2 + 1))) =
        (K0 : ℂ) * ∑' p : ℕ × ℕ, h' (p.2 + 1) * r ^ ((p.1 + 1) * (p.2 + 1)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun p => ?_
      dsimp [h']
      have hK0ne : (K0 : ℂ) ≠ 0 := by exact_mod_cast hK0pos.ne'
      field_simp
    have hR : (∑' N : ℕ, (∑ d ∈ (N + 1).divisors, h d) * r ^ (N + 1)) =
        (K0 : ℂ) * ∑' N : ℕ, (∑ d ∈ (N + 1).divisors, h' d) * r ^ (N + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun N => ?_
      have hsum : (∑ d ∈ (N + 1).divisors, h d) =
          (K0 : ℂ) * ∑ d ∈ (N + 1).divisors, h' d := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        dsimp [h']
        have hK0ne : (K0 : ℂ) ≠ 0 := by exact_mod_cast hK0pos.ne'
        field_simp
      rw [hsum]
      ring
    rw [hL, hR, hEq]

private def succEquivPNat : ℕ ≃ ℕ+ where
  toFun n := n.succPNat
  invFun n := n.natPred
  left_inv n := Nat.natPred_succPNat n
  right_inv n := PNat.succPNat_natPred n

private lemma summable_succ_prod_of_bound
    {h : ℕ → ℂ} {C K0 : ℝ} (hC1 : 1 ≤ C) (hK0 : 0 ≤ K0)
    (hh : ∀ m : ℕ, 0 < m → ‖h m‖ ≤ K0 * C ^ m) {r : ℂ} (hrC : ‖r‖ * C < 1) :
    Summable fun p : ℕ × ℕ => h (p.2 + 1) * r ^ ((p.1 + 1) * (p.2 + 1)) := by
  classical
  let pairTerm : ℕ+ × ℕ+ → ℂ := fun p => h (p.2 : ℕ) * r ^ ((p.1 : ℕ) * (p.2 : ℕ))
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hr0 : 0 ≤ ‖r‖ := norm_nonneg r
  have hs0 : 0 ≤ C * ‖r‖ := mul_nonneg hC0 hr0
  have hs1 : C * ‖r‖ < 1 := by rwa [mul_comm] at hrC
  have hgeom : Summable fun n : ℕ => (n : ℝ) * (C * ‖r‖) ^ n := by
    have habs : ‖(C * ‖r‖ : ℝ)‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hs0]
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 habs)
  have hgeomP : Summable fun n : ℕ+ => ((n : ℕ) : ℝ) * (C * ‖r‖) ^ (n : ℕ) :=
    hgeom.comp_injective PNat.coe_injective
  have hgeomK : Summable fun n : ℕ+ => K0 * (((n : ℕ) : ℝ) * (C * ‖r‖) ^ (n : ℕ)) :=
    hgeomP.mul_left K0
  let f : (n : ℕ+) × {p // p ∈ (n : ℕ).divisorsAntidiagonal} → ℝ := fun x =>
    ‖h x.2.1.2 * r ^ (x.2.1.1 * x.2.1.2)‖
  have hf_norm : Summable f := by
    have hf0 : ∀ x, 0 ≤ f x := fun x => norm_nonneg _
    rw [summable_sigma_of_nonneg hf0]
    refine ⟨fun n => ?_, ?_⟩
    · exact (hasSum_fintype (fun x : {p // p ∈ (n : ℕ).divisorsAntidiagonal} =>
        f ⟨n, x⟩)).summable
    · refine Summable.of_nonneg_of_le
        (fun n => tsum_nonneg fun x => hf0 ⟨n, x⟩) (fun n => ?_) hgeomK
      have hnn : (0 : ℝ) ≤ (n : ℕ) := by positivity
      calc (∑' x : {p // p ∈ (n : ℕ).divisorsAntidiagonal}, f ⟨n, x⟩)
          = ∑ x : {p // p ∈ (n : ℕ).divisorsAntidiagonal}, f ⟨n, x⟩ := by
              rw [tsum_fintype]
        _ = ∑ p ∈ (n : ℕ).divisorsAntidiagonal, ‖h p.2 * r ^ (p.1 * p.2)‖ := by
              rw [Finset.univ_eq_attach]
              exact Finset.sum_attach ((n : ℕ).divisorsAntidiagonal)
                (fun p : ℕ × ℕ => ‖h p.2 * r ^ (p.1 * p.2)‖)
        _ ≤ ∑ _p ∈ (n : ℕ).divisorsAntidiagonal,
              K0 * C ^ (n : ℕ) * ‖r‖ ^ (n : ℕ) := by
              refine Finset.sum_le_sum fun p hp => ?_
              obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp
              have hp2mem : p.2 ∈ (n : ℕ).divisors :=
                Nat.snd_mem_divisors_of_mem_antidiagonal hp
              have hp2pos : 0 < p.2 := Nat.pos_of_mem_divisors hp2mem
              have hp2le : p.2 ≤ (n : ℕ) :=
                Nat.le_of_dvd n.pos (Nat.dvd_of_mem_divisors hp2mem)
              rw [norm_mul, norm_pow, hmul]
              have hCpow : C ^ p.2 ≤ C ^ (n : ℕ) := pow_le_pow_right₀ hC1 hp2le
              have hhle : ‖h p.2‖ ≤ K0 * C ^ (n : ℕ) := (hh p.2 hp2pos).trans
                (mul_le_mul_of_nonneg_left hCpow hK0)
              exact mul_le_mul_of_nonneg_right hhle (pow_nonneg hr0 _)
        _ = ∑ _p ∈ (n : ℕ).divisors, K0 * C ^ (n : ℕ) * ‖r‖ ^ (n : ℕ) := by
              rw [Nat.sum_divisorsAntidiagonal'
                (f := fun _ _ => K0 * C ^ (n : ℕ) * ‖r‖ ^ (n : ℕ))]
        _ = (((n : ℕ).divisors.card : ℝ) *
              (K0 * C ^ (n : ℕ) * ‖r‖ ^ (n : ℕ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n : ℕ) : ℝ) * (K0 * C ^ (n : ℕ) * ‖r‖ ^ (n : ℕ)) := by
              gcongr
              exact_mod_cast Nat.card_divisors_le_self (n : ℕ)
        _ = K0 * (((n : ℕ) : ℝ) * (C * ‖r‖) ^ (n : ℕ)) := by rw [mul_pow]; ring
  have hcomp : Summable (fun x : (n : ℕ+) × {p // p ∈ (n : ℕ).divisorsAntidiagonal} =>
      ‖pairTerm (sigmaAntidiagonalEquivProd x)‖) := by
    have hfun : (fun x : (n : ℕ+) × {p // p ∈ (n : ℕ).divisorsAntidiagonal} =>
        ‖pairTerm (sigmaAntidiagonalEquivProd x)‖) = f := by
      funext x
      obtain ⟨n, ⟨⟨a, b⟩, hab⟩⟩ := x
      rfl
    rw [hfun]
    exact hf_norm
  have hpnorm : Summable fun p : ℕ+ × ℕ+ => ‖pairTerm p‖ :=
    (Equiv.summable_iff sigmaAntidiagonalEquivProd).mp hcomp
  have hp : Summable pairTerm := Summable.of_norm hpnorm
  have hcomp2 : Summable (pairTerm ∘ ⇑(Equiv.prodCongr succEquivPNat succEquivPNat)) :=
    (Equiv.summable_iff (Equiv.prodCongr succEquivPNat succEquivPNat)).mpr hp
  refine hcomp2.congr fun p => ?_
  obtain ⟨a, b⟩ := p
  rfl


private lemma summable_one_div_add_int_sq (w : ℂ) :
    Summable fun n : ℤ => 1 / (w + (n : ℂ)) ^ 2 := by
  simpa [one_div] using EisensteinSeries.linear_right_summable w 1 (k := 2) le_rfl

private lemma tsum_one_div_sub_int_sq' (w : ℂ) :
    ∑' n : ℤ, 1 / (w - (n : ℂ)) ^ 2 = ∑' n : ℤ, 1 / (w + (n : ℂ)) ^ 2 := by
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n => ?_
  simp [sub_eq_add_neg]

/-- The lattice sum for `periodPairOfTau` as an iterated sum over `ℤ × ℤ`. -/
private lemma weierstrassP_periodPairOfTau_eq_double (τ : ℍ) (z : ℂ) :
    PeriodPair.weierstrassP (periodPairOfTau τ) z =
      ∑' c : ℤ, ((∑' d : ℤ, 1 / (z - (c : ℂ) * (τ : ℂ) + (d : ℂ)) ^ 2)
        - (∑' d : ℤ, 1 / ((c : ℂ) * (τ : ℂ) + (d : ℂ)) ^ 2)) := by
  let L : PeriodPair := periodPairOfTau τ
  have hsumL : HasSum (fun l : L.lattice =>
      1 / (z - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2) (PeriodPair.weierstrassP L z) :=
    L.hasSum_weierstrassP z
  let e : (ℤ × ℤ) ≃ L.lattice := L.latticeEquivProd.symm.toEquiv
  have hsumBase : HasSum (fun p : ℤ × ℤ =>
      1 / (z - (e p : ℂ)) ^ 2 - 1 / (e p : ℂ) ^ 2) (PeriodPair.weierstrassP L z) :=
    (e.hasSum_iff).mpr hsumL
  have hfun : (fun p : ℤ × ℤ =>
      1 / (z - (e p : ℂ)) ^ 2 - 1 / (e p : ℂ) ^ 2) =
      (fun p : ℤ × ℤ =>
        1 / (z - ((p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ))) ^ 2 -
          1 / ((p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ)) ^ 2) := by
    funext p
    have hep : (e p : ℂ) = (p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ) := by
      change (L.latticeEquivProd.symm p).1 = _
      rw [L.latticeEquiv_symm_apply]
      dsimp [L]
      ring
    rw [hep]
  have hsum2 : HasSum (fun p : ℤ × ℤ =>
      1 / (z - ((p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ))) ^ 2 -
        1 / ((p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ)) ^ 2) (PeriodPair.weierstrassP L z) := by
    rw [← hfun]
    exact hsumBase
  have htsum := hsum2.summable.tsum_prod
  rw [← hsum2.tsum_eq, htsum]
  refine tsum_congr fun c => ?_
  have h1base := summable_one_div_add_int_sq (z - (c : ℂ) * (τ : ℂ))
  have h1 : Summable fun d : ℤ => 1 / (z - (c : ℂ) * (τ : ℂ) - (d : ℂ)) ^ 2 := by
    have h := h1base.comp_injective (Equiv.neg ℤ).injective
    refine h.congr fun d => ?_
    simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg]
    ring_nf
  have h2 : Summable fun d : ℤ => 1 / ((c : ℂ) * (τ : ℂ) + (d : ℂ)) ^ 2 :=
    summable_one_div_add_int_sq ((c : ℂ) * (τ : ℂ))
  have hfun : (fun d : ℤ => (1 / (z - ((c : ℂ) * (τ : ℂ) + (d : ℂ))) ^ 2 -
      1 / ((c : ℂ) * (τ : ℂ) + (d : ℂ)) ^ 2)) =
      (fun d : ℤ => 1 / (z - (c : ℂ) * (τ : ℂ) - (d : ℂ)) ^ 2 -
        1 / ((c : ℂ) * (τ : ℂ) + (d : ℂ)) ^ 2) := by
    funext d
    ring_nf
  rw [hfun, (h1.hasSum.sub h2.hasSum).tsum_eq]
  rw [tsum_one_div_sub_int_sq' (z - (c : ℂ) * (τ : ℂ))]


private lemma cexp_two_pi_I_mul_ne_one {x : ℂ} (hx : x ∈ Complex.integerComplement) :
    Complex.exp (2 * Real.pi * Complex.I * x) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
  have : x = n := by
    have := congrArg (fun w : ℂ => w / (2 * Real.pi * Complex.I)) hn
    simpa [mul_div_assoc, div_self h2, mul_comm] using this
  exact hx ⟨n, this.symm⟩

private lemma summable_xDivTerm_mul_pow {u q : ℂ} (hu : ‖u‖ = 1) (hq : ‖q‖ < 1)
    (c : ℕ+) :
    Summable fun m : ℕ => TateCurve.xDivTerm u m * q ^ ((c : ℕ) * m) := by
  have hr : ‖q ^ (c : ℕ)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq c.pos.ne'
  have hrR : ‖‖q ^ (c : ℕ)‖‖ < 1 := by
    rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hgeom : Summable fun m : ℕ => 4 * ((m : ℝ) * ‖q ^ (c : ℕ)‖ ^ m) := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hrR).mul_left 4
  refine Summable.of_norm_bounded hgeom ?_
  intro m
  by_cases hm : m = 0
  · subst hm
    simp [TateCurve.xDivTerm]
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    rw [norm_mul, norm_pow]
    have hb := norm_xDivTerm_le_of_norm_eq_one hu hmpos
    have hpow : ‖q‖ ^ ((c : ℕ) * m) = ‖q ^ (c : ℕ)‖ ^ m := by
      rw [norm_pow, pow_mul]
    rw [hpow]
    calc ‖TateCurve.xDivTerm u m‖ * ‖q ^ (c : ℕ)‖ ^ m
        ≤ (4 * (m : ℝ)) * ‖q ^ (c : ℕ)‖ ^ m := by
          exact mul_le_mul_of_nonneg_right hb (pow_nonneg (norm_nonneg _) _)
      _ = 4 * ((m : ℝ) * ‖q ^ (c : ℕ)‖ ^ m) := by ring

private lemma summable_xCoeff_mul_pow {u q : ℂ} (hu : ‖u‖ = 1) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ =>
      (∑ d ∈ n.divisors,
        (d : ℂ) * (u ^ d + (Ring.inverse u) ^ d - 2)) * q ^ n := by
  have hcoeff_bound : ∀ n : ℕ, 0 < n →
      ‖∑ d ∈ n.divisors,
        (d : ℂ) * (u ^ d + (Ring.inverse u) ^ d - 2)‖ ≤ 4 * (n : ℝ) ^ 2 := by
    intro n hn
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
    have hinv : u⁻¹ = Ring.inverse u := by
      symm
      rw [Ring.inverse_eq_inv']
    have hsum : (∑ d ∈ n.divisors,
        (d : ℂ) * (u ^ d + (Ring.inverse u) ^ d - 2)) =
        ∑ d ∈ n.divisors, TateCurve.xDivTerm u d := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [TateCurve.xDivTerm, hinv]
    rw [hsum]
    calc ‖∑ d ∈ n.divisors, TateCurve.xDivTerm u d‖
        ≤ ∑ d ∈ n.divisors, ‖TateCurve.xDivTerm u d‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ n.divisors, 4 * (d : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
            exact norm_xDivTerm_le_of_norm_eq_one hu hdpos
      _ ≤ ∑ _d ∈ n.divisors, 4 * (n : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hdle : d ≤ n := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)
            gcongr
      _ = (n.divisors.card : ℝ) * (4 * (n : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (4 * (n : ℝ)) := by
            gcongr
            exact_mod_cast Nat.card_divisors_le_self n
      _ = 4 * (n : ℝ) ^ 2 := by ring
  have hqR : ‖‖q‖‖ < 1 := by
    rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)]
  have hgeom : Summable fun n : ℕ => 4 * ((n : ℝ) ^ 2 * ‖q‖ ^ n) :=
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 hqR).mul_left 4
  refine Summable.of_norm_bounded hgeom ?_
  intro n
  by_cases hn : n = 0
  · subst hn
    simp
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    rw [norm_mul, norm_pow]
    have hb := hcoeff_bound n hnpos
    calc ‖∑ d ∈ n.divisors,
          (d : ℂ) * (u ^ d + (Ring.inverse u) ^ d - 2)‖ * ‖q‖ ^ n
        ≤ (4 * (n : ℝ) ^ 2) * ‖q‖ ^ n := by
          exact mul_le_mul_of_nonneg_right hb (pow_nonneg (norm_nonneg _) _)
      _ = 4 * ((n : ℝ) ^ 2 * ‖q‖ ^ n) := by ring

/-- `q`-expansion certificate for `xAt` at any real point off the integers. -/
theorem hasSum_xSeriesCoeff_xAt {z : ℂ} (hzim : z.im = 0)
    (hz : z ∈ Complex.integerComplement) (τ : ℍ) :
    HasSum (fun n : ℕ =>
      xSeriesCoeff (Complex.exp (2 * Real.pi * Complex.I * z)) n *
        (Function.Periodic.qParam 1 (τ : ℂ)) ^ n)
      (ModularCurve.TateXBridge.xAt (periodPairOfTau τ) z) := by
  set u : ℂ := Complex.exp (2 * Real.pi * Complex.I * z) with hu
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) with hq
  have hu_norm : ‖u‖ = 1 := by
    rw [hu, Complex.norm_exp]
    have : (2 * Real.pi * Complex.I * z).re = 0 := by
      simp [Complex.mul_re, hzim]
    simp [this]
  have hu_ne1 : u ≠ 1 := by
    rw [hu]
    exact cexp_two_pi_I_mul_ne_one hz
  have hq_norm : ‖q‖ < 1 := by
    rw [hq]
    have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))‖ =
        ‖Function.Periodic.qParam 1 (τ : ℂ)‖ := by
      simp [Function.Periodic.qParam, Complex.ofReal_one, div_one]
    rw [h1]
    exact Function.Periodic.norm_qParam_lt_one (h := 1) one_pos τ.im_pos
  have hqp : Function.Periodic.qParam 1 (τ : ℂ) = q := by
    rw [hq]
    simp [Function.Periodic.qParam, Complex.ofReal_one, div_one]
  have hwp : PeriodPair.weierstrassP (periodPairOfTau τ) z =
      (2 * Real.pi * Complex.I) ^ 2 *
        (u / (1 - u) ^ 2 + 1 / 12 +
          ∑' c : ℕ+, ∑' m : ℕ,
            (m : ℂ) * (u ^ m + u⁻¹ ^ m - 2) * q ^ ((c : ℕ) * m)) := by
    rw [weierstrassP_periodPairOfTau_eq_double]
    have hp := (WLight.weierstrassP_qExpansion_package).2.2.1 z (τ : ℂ)
      (by simp [hzim, τ.im_pos])
      (by simp [hzim]; exact τ.im_pos)
      hz
    simpa [hu, hq, mul_assoc] using hp
  -- grouping the double sum
  let C : ℝ := (1 + ‖q‖⁻¹) / 2
  have hCdef : C = (1 + ‖q‖⁻¹) / 2 := rfl
  have hC : 1 < C := by
    rw [hCdef]
    have hpos : 0 < ‖q‖ := norm_pos_iff.mpr (by rw [hq]; exact Complex.exp_ne_zero _)
    have hlt : ‖q‖ < 1 := hq_norm
    rw [lt_div_iff₀ (by norm_num)]
    have hinv : 1 < ‖q‖⁻¹ := one_lt_inv₀ hpos |>.mpr hlt
    nlinarith
  let K0 : ℝ := 4 / (C - 1)
  have hC1 : 1 ≤ C := le_of_lt hC
  have hd : 0 < C - 1 := by linarith
  have hK0 : 0 ≤ K0 := by
    dsimp [K0]
    positivity
  have hrC : ‖q‖ * C < 1 := by
    have hlt : ‖q‖ < 1 := hq_norm
    have hpos : 0 < ‖q‖ := norm_pos_iff.mpr (by rw [hq]; exact Complex.exp_ne_zero _)
    rw [hCdef]
    have hmul : ‖q‖ * ((1 + ‖q‖⁻¹) / 2) = (‖q‖ + 1) / 2 := by
      field_simp
    rw [hmul]
    nlinarith
  have hbound : ∀ m : ℕ, 0 < m → ‖TateCurve.xDivTerm u m‖ ≤ K0 * C ^ m := by
    intro m hm
    have h1 := norm_xDivTerm_le_of_norm_eq_one hu_norm hm
    have h2 : (m : ℝ) ≤ C ^ m / (C - 1) := nat_le_pow_div hC m
    have h3 : 4 * (m : ℝ) ≤ K0 * C ^ m := by
      have hmle : (m : ℝ) * (C - 1) ≤ C ^ m := (le_div_iff₀ hd).mp h2
      dsimp [K0]
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      nlinarith
    exact h1.trans h3
  have hgroup := tsum_succ_prod_eq_tsum_divisors_of_bound (h := fun m => TateCurve.xDivTerm u m)
    hC1 hK0 hbound hrC
  have hsumm_pair := summable_succ_prod_of_bound (h := fun m => TateCurve.xDivTerm u m)
    hC1 hK0 hbound hrC
  -- convert the package double sum to the pair sum
  have hinner : ∀ c : ℕ+,
      (∑' m : ℕ, (m : ℂ) * (u ^ m + u⁻¹ ^ m - 2) * q ^ ((c : ℕ) * m)) =
        ∑' k : ℕ, TateCurve.xDivTerm u (k + 1) * q ^ ((c : ℕ) * (k + 1)) := by
    intro c
    have hs : Summable fun m : ℕ =>
        (m : ℂ) * (u ^ m + u⁻¹ ^ m - 2) * q ^ ((c : ℕ) * m) := by
      -- same as summable_xDivTerm_mul_pow, with the package's spelling
      simpa [TateCurve.xDivTerm] using summable_xDivTerm_mul_pow (u := u) (q := q) hu_norm hq_norm c
    rw [hs.tsum_eq_zero_add]
    simp [TateCurve.xDivTerm]
  have houter : (∑' c : ℕ+, ∑' m : ℕ,
        (m : ℂ) * (u ^ m + u⁻¹ ^ m - 2) * q ^ ((c : ℕ) * m)) =
      ∑' n : ℕ, ∑' k : ℕ,
        TateCurve.xDivTerm u (k + 1) * q ^ ((n + 1) * (k + 1)) := by
    trans ∑' c : ℕ+, ∑' k : ℕ,
        TateCurve.xDivTerm u (k + 1) * q ^ ((c : ℕ) * (k + 1))
    · exact tsum_congr fun c => hinner c
    · rw [← Equiv.tsum_eq succEquivPNat
        (f := fun c : ℕ+ => ∑' k : ℕ,
          TateCurve.xDivTerm u (k + 1) * q ^ ((c : ℕ) * (k + 1)))]
      refine tsum_congr fun n => ?_
      simp [succEquivPNat]
  have hpair_sum : (∑' c : ℕ+, ∑' m : ℕ,
        (m : ℂ) * (u ^ m + u⁻¹ ^ m - 2) * q ^ ((c : ℕ) * m)) =
      ∑' N : ℕ, (∑ d ∈ (N + 1).divisors, TateCurve.xDivTerm u d) * q ^ (N + 1) := by
    rw [houter]
    rw [← hsumm_pair.tsum_prod]
    exact hgroup
  -- identify the divisor sum with xCoeffU
  have hcoeff_eq : ∀ n : ℕ,
      (∑ d ∈ n.divisors, TateCurve.xDivTerm u d) =
        xCoeffU u n := by
    intro n
    unfold xCoeffU
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [TateCurve.xDivTerm]
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; norm_num)
    have hinv : Ring.inverse u = u⁻¹ := by
      rw [Ring.inverse_eq_inv']
    rw [hinv]
  -- final xAt expression
  have hxAt : ModularCurve.TateXBridge.xAt (periodPairOfTau τ) z =
      xfunU u + ∑' N : ℕ, xCoeffU u (N + 1) * q ^ (N + 1) := by
    have htwo : ((2 * Real.pi * Complex.I : ℂ) ^ 2) ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero)
    have hxat_def : ModularCurve.TateXBridge.xAt (periodPairOfTau τ) z =
        ((2 * Real.pi * Complex.I : ℂ) ^ 2)⁻¹ *
            PeriodPair.weierstrassP (periodPairOfTau τ) z - 1 / 12 := rfl
    rw [hxat_def, hwp]
    have hxfun : xfunU u = u / (1 - u) ^ 2 := by
      unfold xfunU
      rw [Ring.inverse_eq_inv']
      field_simp
    have hshift : (∑' N : ℕ, xCoeffU u (N + 1) * q ^ (N + 1)) =
        ∑' N : ℕ, (∑ d ∈ (N + 1).divisors, TateCurve.xDivTerm u d) * q ^ (N + 1) := by
      refine tsum_congr fun N => ?_
      rw [hcoeff_eq (N + 1)]
    rw [hxfun, hshift, ← hpair_sum]
    field_simp [htwo]
    ring
  -- summability of the single series
  have hsumm_shift : Summable fun N : ℕ => xCoeffU u (N + 1) * q ^ (N + 1) := by
    have hshift_sum : (fun N : ℕ => xCoeffU u (N + 1) * q ^ (N + 1)) =
        (fun n : ℕ => (∑ d ∈ n.divisors,
          (d : ℂ) * (u ^ d + (Ring.inverse u) ^ d - 2)) * q ^ n) ∘ (fun N => N + 1) := by
      funext N
      unfold xCoeffU
      rfl
    rw [hshift_sum]
    exact (summable_xCoeff_mul_pow (u := u) (q := q) hu_norm hq_norm).comp_injective
      (Nat.succ_injective)
  have hsumm_if : Summable fun n : ℕ =>
      (if n = 0 then xfunU u else xCoeffU u n * q ^ n) := by
    have htail : Summable fun n : ℕ =>
        (fun n => if n = 0 then xfunU u else xCoeffU u n * q ^ n) (n + 1) := by
      simpa [Nat.succ_eq_add_one] using hsumm_shift
    exact (summable_nat_add_iff 1).mp htail
  have hsumm_full : Summable fun n : ℕ => xSeriesCoeff u n * q ^ n := by
    have hsplit : (fun n : ℕ => xSeriesCoeff u n * q ^ n) =
        fun n => if n = 0 then xfunU u else xCoeffU u n * q ^ n := by
      funext n
      cases n with
      | zero => simp [xSeriesCoeff]
      | succ k => simp [xSeriesCoeff]
    rwa [hsplit]
  have htsum_eq : (∑' n : ℕ, xSeriesCoeff u n * q ^ n) =
      ModularCurve.TateXBridge.xAt (periodPairOfTau τ) z := by
    have h1 : (∑' n : ℕ, xSeriesCoeff u n * q ^ n) =
        ∑' n : ℕ, (if n = 0 then xfunU u else xCoeffU u n * q ^ n) := by
      refine tsum_congr fun n => ?_
      cases n <;> simp [xSeriesCoeff]
    have h2 : (∑' n : ℕ, (if n = 0 then xfunU u else xCoeffU u n * q ^ n)) =
        xfunU u + ∑' N : ℕ, xCoeffU u (N + 1) * q ^ (N + 1) := by
      rw [hsumm_if.tsum_eq_zero_add]
      simp
    rw [h1, h2, ← hxAt]
  -- HasSum
  have hhas : HasSum (fun n : ℕ => xSeriesCoeff u n * q ^ n)
      (ModularCurve.TateXBridge.xAt (periodPairOfTau τ) z) :=
    hsumm_full.hasSum_iff.mpr htsum_eq
  -- change q to qParam
  rw [hqp]
  exact hhas

end ModularCurve.TateX

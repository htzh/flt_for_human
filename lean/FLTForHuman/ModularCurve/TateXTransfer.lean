/-
  Route-2 transfer from the universal formal identities to the Tate-curve
  point coordinates over an arbitrary complete ultrametric field.
-/
module

public import FLTForHuman.ModularCurve.TateXUniversal
public import FLTForHuman.TateCurve.AdditionAlgebra

@[expose] public section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Complex Real Filter
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm BigOperators NNReal
open UpperHalfPlane hiding I
open ModularForm CuspForm ModularForm.CuspForm Polynomial Real.Polynomial
open PeriodPair WLight
open LaurentPolynomial AddMonoidAlgebra

namespace ModularCurve.TateX

section KSeries

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K]

/-- A `q`-series presentation over `K`, with absolute summability. -/
abbrev KQ (q : K) (c : ℕ → K) (x : K) : Prop :=
  HasSum (fun n : ℕ => c n * q ^ n) x ∧ Summable fun n : ℕ => ‖c n * q ^ n‖

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
lemma KQ.add {q : K} {c d : ℕ → K} {x y : K} (hx : KQ q c x) (hy : KQ q d y) :
    KQ q (c + d) (x + y) := by
  refine ⟨?_, ?_⟩
  · simpa [Pi.add_apply, add_mul] using hx.1.add hy.1
  · refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (hx.2.add hy.2)
    rw [Pi.add_apply, add_mul]
    exact norm_add_le _ _

omit [CompleteSpace K] [CharZero K] in
lemma KQ.sub {q : K} {c d : ℕ → K} {x y : K} (hx : KQ q c x) (hy : KQ q d y) :
    KQ q (c - d) (x - y) := by
  refine ⟨?_, ?_⟩
  · simpa [Pi.sub_apply, sub_mul] using hx.1.sub hy.1
  · refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (hx.2.add hy.2)
    rw [Pi.sub_apply, sub_mul]
    exact norm_sub_le _ _

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
lemma KQ.const_mul {q : K} {c : ℕ → K} {x : K} (a : K) (hx : KQ q c x) :
    KQ q (fun n => a * c n) (a * x) := by
  refine ⟨?_, ?_⟩
  · have h := hx.1.mul_left a
    convert h using 1
    funext n; ring
  · have h : Summable fun n : ℕ => ‖a‖ * ‖c n * q ^ n‖ := hx.2.mul_left ‖a‖
    have h' : Summable fun n : ℕ => ‖a * (c n * q ^ n)‖ := by
      simpa [norm_mul, mul_assoc] using h
    simpa [mul_assoc] using h'

omit [IsUltrametricDist K] [CharZero K] in
lemma KQ.mul {q : K} {c d : ℕ → K} {x y : K} (hx : KQ q c x) (hy : KQ q d y) :
    KQ q (TateCurve.cauchyMul c d) (x * y) := by
  refine ⟨?_, ?_⟩
  · have hsumm : Summable fun n : ℕ => TateCurve.cauchyMul c d n * q ^ n := by
      exact (TateCurve.summable_norm_cauchyMul (q := q) hx.2 hy.2).of_norm
    have heq : (∑' n : ℕ, TateCurve.cauchyMul c d n * q ^ n) = x * y := by
      rw [← hx.1.tsum_eq, ← hy.1.tsum_eq]
      exact (TateCurve.qSeries_mul (q := q) hx.2 hy.2).symm
    exact hsumm.hasSum_iff.mpr heq
  · exact TateCurve.summable_norm_cauchyMul (q := q) hx.2 hy.2

/-- A power-series presentation over `K`. -/
abbrev KPower (q : K) (p : PowerSeries K) (x : K) : Prop :=
  KQ q (fun n => p.coeff n) x

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
lemma cauchyMul_coeff_mul_K (p q : PowerSeries K) (n : ℕ) :
    TateCurve.cauchyMul (fun k => p.coeff k) (fun k => q.coeff k) n = (p * q).coeff n :=
  cauchyMul_coeff_mul_gen K p q n

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
lemma KPower.add {q : K} {p r : PowerSeries K} {x y : K}
    (hx : KPower q p x) (hy : KPower q r y) : KPower q (p + r) (x + y) := by
  change KQ q (fun n => (p + r).coeff n) (x + y)
  rw [show (fun n => (p + r).coeff n) = (fun n => p.coeff n + r.coeff n) by
    funext n; simp]
  have h := KQ.add hx hy
  have hfun : ((fun n => p.coeff n) + (fun n => r.coeff n)) =
      (fun n => p.coeff n + r.coeff n) := by funext n; rfl
  rwa [hfun] at h

omit [CompleteSpace K] [CharZero K] in
lemma KPower.sub {q : K} {p r : PowerSeries K} {x y : K}
    (hx : KPower q p x) (hy : KPower q r y) : KPower q (p - r) (x - y) := by
  change KQ q (fun n => (p - r).coeff n) (x - y)
  rw [show (fun n => (p - r).coeff n) = (fun n => p.coeff n - r.coeff n) by
    funext n; simp]
  have h := KQ.sub hx hy
  have hfun : ((fun n => p.coeff n) - (fun n => r.coeff n)) =
      (fun n => p.coeff n - r.coeff n) := by funext n; rfl
  rwa [hfun] at h

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
lemma KPower.const_mul {q : K} {p : PowerSeries K} {x : K} (a : K)
    (hx : KPower q p x) : KPower q (PowerSeries.C a * p) (a * x) := by
  change KQ q (fun n => (PowerSeries.C a * p).coeff n) (a * x)
  rw [show (fun n => (PowerSeries.C a * p).coeff n) = (fun n => a * p.coeff n) by
    funext n; simp]
  exact KQ.const_mul a hx

omit [IsUltrametricDist K] [CharZero K] in
lemma KPower.mul {q : K} {p r : PowerSeries K} {x y : K}
    (hx : KPower q p x) (hy : KPower q r y) : KPower q (p * r) (x * y) := by
  change KQ q (fun n => (p * r).coeff n) (x * y)
  rw [show (fun n => (p * r).coeff n) =
      TateCurve.cauchyMul (fun n => p.coeff n) (fun n => r.coeff n) by
    funext n; rw [cauchyMul_coeff_mul_K]]
  exact KQ.mul hx hy

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
lemma KPower.eq_of_same {q : K} {p : PowerSeries K} {x y : K}
    (hx : KPower q p x) (hy : KPower q p y) : x = y :=
  hx.1.unique hy.1

omit [CharZero K] in
lemma KQ_pointX {q u : K} (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) (hu0 : u ≠ 0)
    (hu : ∀ n : ℤ, q ^ n * u ≠ 1)
    (hqu : ‖q * u‖₊ < 1) (hqu' : ‖q * u⁻¹‖₊ < 1) :
    KQ q (TateCurve.xCoeffFull u) (TateCurve.pointX q u) := by
  have hnorm := TateCurve.summable_norm_xSeries (K := K) (q := q) (u := u) hq hqu hqu'
  have hsum : Summable fun N : ℕ => TateCurve.xCoeffFull u N * q ^ N := hnorm.of_norm
  have htsum : (∑' N : ℕ, TateCurve.xCoeffFull u N * q ^ N) = TateCurve.pointX q u := by
    rw [hsum.tsum_eq_zero_add]
    simp only [TateCurve.xCoeffFull_zero, TateCurve.xCoeffFull_succ, pow_zero, mul_one]
    exact (TateCurve.pointX_qExpansion hq0 hq hu0 hu hqu hqu').symm
  exact ⟨hsum.hasSum_iff.mpr htsum, hnorm⟩

omit [CharZero K] in
lemma KQ_pointY {q u : K} (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) (hu0 : u ≠ 0)
    (hu : ∀ n : ℤ, q ^ n * u ≠ 1)
    (hqu : ‖q * u‖₊ < 1) (hqu' : ‖q * u⁻¹‖₊ < 1) :
    KQ q (TateCurve.yCoeffFull u) (TateCurve.pointY q u) := by
  have hnorm := TateCurve.summable_norm_ySeries (K := K) (q := q) (u := u) hq hqu hqu'
  have hsum : Summable fun N : ℕ => TateCurve.yCoeffFull u N * q ^ N := hnorm.of_norm
  have htsum : (∑' N : ℕ, TateCurve.yCoeffFull u N * q ^ N) = TateCurve.pointY q u := by
    rw [hsum.tsum_eq_zero_add]
    simp only [TateCurve.yCoeffFull_zero, TateCurve.yCoeffFull_succ, pow_zero, mul_one]
    exact (TateCurve.pointY_qExpansion hq0 hq hu0 hu hqu hqu').symm
  exact ⟨hsum.hasSum_iff.mpr htsum, hnorm⟩


section CoeffSumExpansionK

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]

private def succEquivPNat : ℕ ≃ ℕ+ where
  toFun n := n.succPNat
  invFun n := n.natPred
  left_inv n := Nat.natPred_succPNat n
  right_inv n := PNat.succPNat_natPred n

omit [IsUltrametricDist K] in
private lemma summable_succ_prod_bound {h : ℕ → K} {C K0 : ℝ} (hC1 : 1 ≤ C) (hK0 : 0 ≤ K0)
    (hh : ∀ m : ℕ, 0 < m → ‖h m‖ ≤ K0 * C ^ m) {r : K} (hrC : ‖r‖ * C < 1) :
    Summable fun p : ℕ × ℕ => h (p.2 + 1) * r ^ ((p.1 + 1) * (p.2 + 1)) := by
  classical
  let pairTerm : ℕ+ × ℕ+ → K := fun p => h (p.2 : ℕ) * r ^ ((p.1 : ℕ) * (p.2 : ℕ))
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
    rw [hfun]; exact hf_norm
  have hpnorm : Summable fun p : ℕ+ × ℕ+ => ‖pairTerm p‖ :=
    (Equiv.summable_iff sigmaAntidiagonalEquivProd).mp hcomp
  have hp : Summable pairTerm := Summable.of_norm hpnorm
  have hcomp2 : Summable (pairTerm ∘ ⇑(Equiv.prodCongr succEquivPNat succEquivPNat)) :=
    (Equiv.summable_iff (Equiv.prodCongr succEquivPNat succEquivPNat)).mpr hp
  refine hcomp2.congr fun p => ?_
  obtain ⟨a, b⟩ := p
  simp [pairTerm, succEquivPNat]

omit [CompleteSpace K] [IsUltrametricDist K] in
private theorem hasSum_term_succ_K {q : K} (c : ℕ → ℕ) (hq : ‖q‖₊ < 1) (n : ℕ) :
    HasSum (fun m : ℕ => ((c (n + 1) : K)) * q ^ ((m + 1) * (n + 1)))
      (TateCurve.term c q (n + 1)) := by
  have hqn : ‖q ^ (n + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) (show ‖q‖ < 1 from hq) (Nat.succ_ne_zero n)
  have h2 := (hasSum_geometric_of_norm_lt_one hqn).mul_left ((c (n + 1) : K) * q ^ (n + 1))
  have hfun : (fun m : ℕ => (c (n + 1) : K) * q ^ (n + 1) * (q ^ (n + 1)) ^ m)
      = fun m : ℕ => ((c (n + 1) : K)) * q ^ ((m + 1) * (n + 1)) := by
    funext m
    rw [Nat.mul_comm (m + 1) (n + 1), pow_mul, pow_succ]
    ring
  rw [hfun] at h2
  have hval : (c (n + 1) : K) * q ^ (n + 1) * (1 - q ^ (n + 1))⁻¹ = TateCurve.term c q (n + 1) := by
    rw [TateCurve.term, div_eq_mul_inv]
    ring
  rwa [hval] at h2

private theorem coeffSum_qExpansion_K {q : K} (c : ℕ → ℕ) (hq : ‖q‖₊ < 1) :
    TateCurve.coeffSum c q =
      ∑' N : ℕ, (∑ d ∈ (N + 1).divisors, (c d : K)) * q ^ (N + 1) := by
  have hC1 : (1 : ℝ) ≤ 1 := le_refl 1
  have hh' : ∀ m : ℕ, 0 < m → ‖((c m : ℕ) : K)‖ ≤ (1 : ℝ) ^ m := fun m _ => by
    rw [one_pow]; exact IsUltrametricDist.norm_natCast_le_one K (c m)
  have hh : ∀ m : ℕ, 0 < m → ‖((c m : ℕ) : K)‖ ≤ 1 * (1 : ℝ) ^ m :=
    fun m hm => by simpa using hh' m hm
  have hrC : ‖q‖ * 1 < 1 := by rw [mul_one]; exact_mod_cast hq
  have hdouble : Summable fun p : ℕ × ℕ =>
      ((c (p.2 + 1) : ℕ) : K) * q ^ ((p.1 + 1) * (p.2 + 1)) :=
    summable_succ_prod_bound (h := fun d => ((c d : ℕ) : K)) (C := 1) (K0 := 1) (r := q)
      hC1 zero_le_one hh hrC
  have hGsum : Summable fun p : ℕ × ℕ =>
      ((c (p.1 + 1) : ℕ) : K) * q ^ ((p.2 + 1) * (p.1 + 1)) :=
    ((Equiv.summable_iff (Equiv.prodComm ℕ ℕ)).mpr hdouble).congr fun p => rfl
  have hA : TateCurve.coeffSum c q = ∑' n : ℕ, TateCurve.term c q (n + 1) := by
    rw [TateCurve.coeffSum, (TateCurve.summable_term c hq).tsum_eq_zero_add,
      TateCurve.term_zero, zero_add]
  have hB : ∑' n : ℕ, TateCurve.term c q (n + 1)
      = ∑' n : ℕ, ∑' m : ℕ, ((c (n + 1) : ℕ) : K) * q ^ ((m + 1) * (n + 1)) :=
    tsum_congr fun n => ((hasSum_term_succ_K (q := q) c hq n).tsum_eq).symm
  have hC : ∑' n : ℕ, ∑' m : ℕ, ((c (n + 1) : ℕ) : K) * q ^ ((m + 1) * (n + 1))
      = ∑' p : ℕ × ℕ, ((c (p.1 + 1) : ℕ) : K) * q ^ ((p.2 + 1) * (p.1 + 1)) :=
    (hGsum.tsum_prod).symm
  have hD : ∑' p : ℕ × ℕ, ((c (p.1 + 1) : ℕ) : K) * q ^ ((p.2 + 1) * (p.1 + 1))
      = ∑' p : ℕ × ℕ, ((c (p.2 + 1) : ℕ) : K) * q ^ ((p.1 + 1) * (p.2 + 1)) :=
    Equiv.tsum_eq (Equiv.prodComm ℕ ℕ)
      (fun p : ℕ × ℕ => ((c (p.2 + 1) : ℕ) : K) * q ^ ((p.1 + 1) * (p.2 + 1)))
  calc TateCurve.coeffSum c q = ∑' n : ℕ, TateCurve.term c q (n + 1) := hA
    _ = ∑' n : ℕ, ∑' m : ℕ, ((c (n + 1) : ℕ) : K) * q ^ ((m + 1) * (n + 1)) := hB
    _ = ∑' p : ℕ × ℕ, ((c (p.1 + 1) : ℕ) : K) * q ^ ((p.2 + 1) * (p.1 + 1)) := hC
    _ = ∑' p : ℕ × ℕ, ((c (p.2 + 1) : ℕ) : K) * q ^ ((p.1 + 1) * (p.2 + 1)) := hD
    _ = ∑' N : ℕ, (∑ d ∈ (N + 1).divisors, (c d : K)) * q ^ (N + 1) :=
        TateCurve.tsum_succ_prod_eq_tsum_divisors (h := fun d => ((c d : ℕ) : K)) hC1 hh' hrC

theorem a4_eq_tsum_K {q : K} (hq : ‖q‖₊ < 1) :
    TateCurve.a₄ q = ∑' N : ℕ, TateCurve.a₄Coeff (K := K) N * q ^ N := by
  have hsum : Summable fun N : ℕ => TateCurve.a₄Coeff (K := K) N * q ^ N :=
    (TateCurve.summable_norm_a₄Series hq).of_norm
  rw [hsum.tsum_eq_zero_add]
  simp only [TateCurve.a₄Coeff_zero, TateCurve.a₄Coeff_succ, zero_mul, zero_add]
  have hexp : ∑' N : ℕ, (-(∑ d ∈ (N + 1).divisors, ((5 * d ^ 3 : ℕ) : K))) * q ^ (N + 1)
      = -(∑' N : ℕ, (∑ d ∈ (N + 1).divisors, ((5 * d ^ 3 : ℕ) : K)) * q ^ (N + 1)) := by
    rw [← tsum_neg]
    exact tsum_congr fun N => by rw [neg_mul]
  rw [hexp, ← coeffSum_qExpansion_K (q := q) (fun n => 5 * n ^ 3) hq, TateCurve.a₄]

theorem a6_eq_tsum_K {q : K} (hq : ‖q‖₊ < 1) :
    TateCurve.a₆ q = ∑' N : ℕ, TateCurve.a₆Coeff (K := K) N * q ^ N := by
  have hsum : Summable fun N : ℕ => TateCurve.a₆Coeff (K := K) N * q ^ N :=
    (TateCurve.summable_norm_a₆Series hq).of_norm
  rw [hsum.tsum_eq_zero_add]
  simp only [TateCurve.a₆Coeff_zero, TateCurve.a₆Coeff_succ, zero_mul, zero_add]
  have hexp : ∑' N : ℕ, (-(∑ d ∈ (N + 1).divisors, ((TateCurve.b d : ℕ) : K))) * q ^ (N + 1)
      = -(∑' N : ℕ, (∑ d ∈ (N + 1).divisors, ((TateCurve.b d : ℕ) : K)) * q ^ (N + 1)) := by
    rw [← tsum_neg]
    exact tsum_congr fun N => by rw [neg_mul]
  rw [hexp, ← coeffSum_qExpansion_K (q := q) TateCurve.b hq, TateCurve.a₆]

lemma KQ_a4 {q : K} (hq : ‖q‖₊ < 1) :
    KQ q (TateCurve.a₄Coeff (K := K)) (TateCurve.a₄ q) := by
  have hnorm := TateCurve.summable_norm_a₄Series (K := K) (q := q) hq
  have hsum : Summable fun N : ℕ => TateCurve.a₄Coeff (K := K) N * q ^ N := hnorm.of_norm
  exact ⟨hsum.hasSum_iff.mpr (a4_eq_tsum_K (q := q) hq).symm, hnorm⟩

lemma KQ_a6 {q : K} (hq : ‖q‖₊ < 1) :
    KQ q (TateCurve.a₆Coeff (K := K)) (TateCurve.a₆ q) := by
  have hnorm := TateCurve.summable_norm_a₆Series (K := K) (q := q) hq
  have hsum : Summable fun N : ℕ => TateCurve.a₆Coeff (K := K) N * q ^ N := hnorm.of_norm
  exact ⟨hsum.hasSum_iff.mpr (a6_eq_tsum_K (q := q) hq).symm, hnorm⟩

end CoeffSumExpansionK


end KSeries

end ModularCurve.TateX

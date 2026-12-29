/-
  Chebotarev's density theorem in the cyclotomic case, in lower Dirichlet-density form.

  `L / K` is a Galois cyclotomic extension, `σ` a `K`-automorphism of `L`. Write `N_σ (p)` for the number
  of maximal ideals `P` of `𝓞 L` with `p ∈ P` at which `σ` is the arithmetic Frobenius over `ℤ`. Then

    `(1 / ord σ - δ) · log (1 / (s - 1)) ≤ ∑_p N_σ (p) · p^{-s}`   for `s > 1` close to `1`,

  i.e. the rational primes realised by `σ` have lower Dirichlet density `1 / ord σ`. This is the
  quantitative Chebotarev bound the analytic tail of the D–S head consumes; it is stated over rational
  primes rather than prime ideals because that is the form the Galois-side consumer wants.

  The proof splits the primes of `L` into the two cases of the decomposition law: those of absolute
  degree one over a rational prime — counted by Hecke's theorem
  `exists_forall_abs_tsum_absNorm_rpow_neg_sub_inv_finrank_mul_log_le_of_isCyclotomicExtension`, applied
  to the residue class of `σ`, and divided by `ord σ` because the class of `σ` accounts for `ord σ`-th of
  the automorphisms — and those of degree `≥ 2`, whose total contribution is bounded by
  `FrobeniusDensity.tailSum_le`. The identification of the arithmetic Frobenius at a prime of `L` with a
  power of `σ` is `IsArithFrobAt` applied to `hζ.autToPow`.

  ## Port deltas

  The pin's `S_` file is one namespace (`P2mCycloDensity`) in five sections.  The shared counting engine
  — the pin's `OverPrime` and `Pack` sections and the `frobSet`/`overSet`/`frobCount` counting of its
  `Count` section — is **not** transcribed here: it is `NumberField.FrobCount`
  (`FrobeniusDensity/ArithFrobCount.lean`, order G1-4), whose general-binder form rows 5 and 6 also
  import.  What the pin calls `tail_le` (`:265`) is `NumberField.HeckeDensity.tail_le`, landed with row 3
  and reused here.  Everything else — `tsum_primes_eq_tsum_indicator`, `rpow_neg_nonneg`,
  `summable_rpow_neg`, `summable_indicator_mul_rpow`, `le_mul_log_of_lt`, `density_over_base` — is
  transcribed `private` (they are this row's analytic assembly, not API), so the module's public surface
  is the row alone.  The `ncard_frobSet_le` and `card_le_ncard_frobSet` of the pin's `Count` section are
  `frobCount_le` (engine, general) and a `private` `card_le_ncard_frobSet` here, spelled against the
  engine's general `frobSet L τ p`.

  spec-pin: Theorems/Thm_NumberField_sub_mul_log_le_tsum_ncard_isArithFrobAt_of_isCyclotomicExtension.lean
  spec-pin: P2M/Sol/S_NumberField_sub_mul_log_le_tsum_ncard_isArithFrobAt_of_isCyclotomicExtension.lean
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.Frobenius
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import FLTForHuman.NumberTheory.FrobeniusDensity.ArithFrobCount
public import FLTForHuman.NumberTheory.FrobeniusDensity.HeckeDensity
public import FLTForHuman.NumberTheory.FrobeniusDensity.DegOneSumAsymptotic

@[expose] public section

set_option autoImplicit false

open NumberField

noncomputable section

namespace NumberField

open IsDedekindDomain NumberField.PrimeNormSum Filter Topology
open scoped Classical Topology

-- The `𝓞 L`-action of `Gal(L/K)` sits below the generic `Subring` action, so the priority bump is
-- needed for `IsArithFrobAt` at a prime of `𝓞 L`.
attribute [local instance 1001] NumberField.RingOfIntegers.instMulSemiringAction

/-! ## The analytic assembly -/

private theorem tsum_primes_eq_tsum_indicator (G : ℕ → ℝ) :
    ∑' p : Nat.Primes, G p = ∑' n : ℕ, {n : ℕ | n.Prime}.indicator G n :=
  tsum_subtype {n : ℕ | n.Prime} G

private theorem rpow_neg_nonneg (s : ℝ) (n : ℕ) : 0 ≤ (n : ℝ) ^ (-s) :=
  Real.rpow_nonneg (Nat.cast_nonneg n) _

private theorem summable_rpow_neg {s : ℝ} (hs : 1 < s) : Summable fun n : ℕ => (n : ℝ) ^ (-s) :=
  Real.summable_nat_rpow.mpr (by linarith)

private theorem summable_indicator_mul_rpow {s : ℝ} (hs : 1 < s) {a : ℕ → ℝ} {B : ℝ}
    (ha0 : ∀ n, 0 ≤ a n) (haB : ∀ n : ℕ, n.Prime → a n ≤ B) :
    Summable fun n : ℕ => {n : ℕ | n.Prime}.indicator (fun n => a n * (n : ℝ) ^ (-s)) n := by
  have hB : 0 ≤ B := (ha0 2).trans (haB 2 Nat.prime_two)
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) ((summable_rpow_neg hs).mul_left B)
  · exact Set.indicator_nonneg (fun m _ => mul_nonneg (ha0 m) (rpow_neg_nonneg s m)) _
  · by_cases hn : n ∈ {n : ℕ | n.Prime}
    · rw [Set.indicator_of_mem hn]
      exact mul_le_mul_of_nonneg_right (haB n hn) (rpow_neg_nonneg s n)
    · rw [Set.indicator_of_notMem hn]
      exact mul_nonneg hB (rpow_neg_nonneg s n)

private theorem le_mul_log_of_lt {K δ s : ℝ} (_hK : 0 ≤ K) (hδ : 0 < δ) (hs : 1 < s)
    (hs' : s < 1 + Real.exp (-(K / δ))) : K ≤ δ * Real.log (1 / (s - 1)) := by
  have hpos : 0 < s - 1 := by linarith
  have h1 : s - 1 < Real.exp (-(K / δ)) := by linarith
  have h2 : Real.log (s - 1) < -(K / δ) := by
    have := Real.log_lt_log hpos h1
    rwa [Real.log_exp] at this
  have h3 : K / δ < Real.log (1 / (s - 1)) := by
    rw [one_div, Real.log_inv]
    linarith
  have h4 : K < δ * Real.log (1 / (s - 1)) := by
    have := (div_lt_iff₀ hδ).mp h3
    linarith [this]
  exact h4.le

/-- The packing count: every prime of `𝓞 E` of norm `p` on which `τ` acts as `x ↦ x ^ p` lifts to a
distinct element of `frobSet τ p`. -/
private theorem card_le_ncard_frobSet {E L : Type} [Field E] [NumberField E] [Field L]
    [NumberField L] [Algebra E L] [IsGalois E L] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} E L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ m) (τ : L ≃ₐ[E] L) {p : ℕ}
    (hp : p.Prime) (hpa : (p : ZMod m) = ((hζ.autToPow E τ : (ZMod m)ˣ) : ZMod m))
    (S : Finset (HeightOneSpectrum (𝓞 E))) (hS : ∀ v ∈ S, Ideal.absNorm v.asIdeal = p) :
    S.card ≤ (FrobCount.frobSet L τ p).ncard := by
  have hτ : τ ζ = ζ ^ p := FrobCount.apply_eq_pow_of_cast_eq m hζ τ hpa
  have hex : ∀ v ∈ S, ∃ Q : Ideal (𝓞 L), Q ∈ FrobCount.frobSet L τ p ∧ Q.under (𝓞 E) = v.asIdeal := by
    intro v hv
    have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
    obtain ⟨Q, hQ, hpQ, hQv, hfr⟩ :=
      FrobCount.exists_isArithFrobAt_int m hζ τ hp v.asIdeal (hS v hv) hτ
    exact ⟨Q, ⟨hQ, hpQ, hfr⟩, hQv⟩
  choose! f hf hf' using hex
  rw [Set.ncard_eq_toFinset_card _ (FrobCount.frobSet_finite L τ hp)]
  refine Finset.card_le_card_of_injOn f (fun v hv => ?_) (fun v hv w hw h => ?_)
  · rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact hf v hv
  · apply HeightOneSpectrum.ext
    rw [← hf' v hv, ← hf' w hw, h]

/-- **The density statement for `L / E`, `L / E` cyclotomic**: the primes of `L` of degree one over
their rational prime whose Frobenius is `τ` already give the lower density `1 / [L : E]`. -/
private theorem density_over_base (E L : Type) [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra E L] [IsGalois E L] (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} E L]
    (τ : L ≃ₐ[E] L) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s : ℝ, 1 < s → s < s₀ →
      (1 / (Module.finrank E L : ℝ) - δ) * Real.log (1 / (s - 1)) ≤
        ∑' p : Nat.Primes, (((FrobCount.frobSet L τ (p : ℕ)).ncard : ℕ) : ℝ) *
          ((p : ℕ) : ℝ) ^ (-s) := by
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot E L (Set.mem_singleton m)
    (NeZero.ne m)
  set a : (ZMod m)ˣ := hζ.autToPow E τ with hadef
  set n : ℕ := Module.finrank E L with hndef
  obtain ⟨C, δH, hδH, hH⟩ :=
    NumberField.exists_forall_abs_tsum_absNorm_rpow_neg_sub_inv_finrank_mul_log_le_of_isCyclotomicExtension
      E L m hζ τ

  set Kc : ℝ := max 0 (C + Ctail (F := E)) with hKc
  have hKc0 : 0 ≤ Kc := le_max_left _ _
  refine ⟨min (1 + δH) (1 + Real.exp (-(Kc / δ))), lt_min (by linarith) (by
    linarith [Real.exp_pos (-(Kc / δ))]), fun s hs hs₀ => ?_⟩
  have hsH : s < 1 + δH := lt_of_lt_of_le hs₀ (min_le_left _ _)
  have hsK : s < 1 + Real.exp (-(Kc / δ)) := lt_of_lt_of_le hs₀ (min_le_right _ _)

  have hT : (n : ℝ)⁻¹ * Real.log (1 / (s - 1)) - C ≤ T (F := E) (m := m) (a : ZMod m) s := by
    have h := hH s hs hsH
    have h' : |T (F := E) (m := m) (a : ZMod m) s -
        (n : ℝ)⁻¹ * Real.log (1 / (s - 1))| ≤ C := h
    have := neg_abs_le (T (F := E) (m := m) (a : ZMod m) s -
      (n : ℝ)⁻¹ * Real.log (1 / (s - 1)))
    linarith

  set g : HeightOneSpectrum (𝓞 E) → ℝ := fun v =>
    if (Ideal.absNorm v.asIdeal).Prime ∧ (Ideal.absNorm v.asIdeal : ZMod m) = (a : ZMod m)
      then pw (F := E) s v else 0 with hgdef
  have hg0 : ∀ v, 0 ≤ g v := fun v => by
    simp only [hgdef]; split_ifs; exacts [pw_nonneg s v, le_rfl]
  have hgle : ∀ v, g v ≤ pw (F := E) s v := fun v => by
    simp only [hgdef]; split_ifs; exacts [le_rfl, pw_nonneg s v]
  have hgsum : Summable g := (summable_pw (F := E) hs).of_nonneg_of_le hg0 hgle
  set tl : HeightOneSpectrum (𝓞 E) → ℝ := fun v =>
    if (Ideal.absNorm v.asIdeal).Prime then 0 else pw (F := E) s v with htldef
  have htlsum : Summable tl := summable_tail (F := E) hs
  have hT_le : T (F := E) (m := m) (a : ZMod m) s ≤ (∑' v, g v) + Ctail (F := E) := by
    have hterm : ∀ v : HeightOneSpectrum (𝓞 E),
        (if (Ideal.absNorm v.asIdeal : ZMod m) = (a : ZMod m) then pw (F := E) s v else 0) ≤
          g v + tl v := by
      intro v
      simp only [hgdef, htldef]
      by_cases hp : (Ideal.absNorm v.asIdeal).Prime <;>
        by_cases ha : (Ideal.absNorm v.asIdeal : ZMod m) = (a : ZMod m) <;>
        simp [hp, ha, pw_nonneg s v]
    have h1 : T (F := E) (m := m) (a : ZMod m) s ≤ ∑' v, (g v + tl v) :=
      (summable_T (F := E) (m := m) (a : ZMod m) hs).tsum_le_tsum hterm (hgsum.add htlsum)
    rw [hgsum.tsum_add htlsum] at h1
    linarith [HeckeDensity.tail_le (F := E) hs.le]

  set G : ℕ → ℝ := fun p => (((FrobCount.frobSet L τ p).ncard : ℕ) : ℝ) * (p : ℝ) ^ (-s) with hGdef
  have hG0 : ∀ p, 0 ≤ G p := fun p => mul_nonneg (Nat.cast_nonneg _) (rpow_neg_nonneg s p)
  have hGsum : Summable fun p : ℕ => {p : ℕ | p.Prime}.indicator G p :=
    summable_indicator_mul_rpow hs (a := fun p => (((FrobCount.frobSet L τ p).ncard : ℕ) : ℝ))
      (B := Module.finrank ℚ L) (fun p => Nat.cast_nonneg _)
      (fun p hp => by
        show (((FrobCount.frobSet L τ p).ncard : ℕ) : ℝ) ≤ ((Module.finrank ℚ L : ℕ) : ℝ)
        exact_mod_cast FrobCount.frobCount_le L τ hp)
  have hGtsum : ∑' p : Nat.Primes, G p = ∑' p : ℕ, {p : ℕ | p.Prime}.indicator G p :=
    tsum_primes_eq_tsum_indicator G

  have hg_le : (∑' v, g v) ≤ ∑' p : Nat.Primes, G p := by
    rw [hGtsum]
    refine Real.tsum_le_of_sum_le hg0 fun U => ?_
    set U' := U.filter fun v =>
      (Ideal.absNorm v.asIdeal).Prime ∧ (Ideal.absNorm v.asIdeal : ZMod m) = (a : ZMod m) with hU'
    have hsumU : ∑ v ∈ U, g v = ∑ v ∈ U', pw (F := E) s v := by
      rw [hU', Finset.sum_filter]
    rw [hsumU]
    set u : HeightOneSpectrum (𝓞 E) → ℕ := fun v => Ideal.absNorm v.asIdeal with hu
    have hmaps : ∀ v ∈ U', u v ∈ U'.image u := fun v hv => Finset.mem_image_of_mem _ hv
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hstep : ∀ q ∈ U'.image u, ∑ v ∈ U' with u v = q, pw (F := E) s v ≤
        {p : ℕ | p.Prime}.indicator G q := by
      intro q hq
      obtain ⟨w, hwU', hwq⟩ := Finset.mem_image.mp hq
      have hw := (Finset.mem_filter.mp hwU').2
      have hqprime : q.Prime := by rw [← hwq]; exact hw.1
      have hqa : (q : ZMod m) = (a : ZMod m) := by rw [← hwq]; exact hw.2
      rw [Set.indicator_of_mem (show q ∈ {p : ℕ | p.Prime} from hqprime), hGdef]
      have hterm : ∀ v ∈ U'.filter (fun v => u v = q), pw (F := E) s v = (q : ℝ) ^ (-s) := by
        intro v hv
        rw [pw, ← (Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (rpow_neg_nonneg s q)
      exact_mod_cast card_le_ncard_frobSet m hζ τ hqprime hqa _
        (fun v hv => (Finset.mem_filter.mp hv).2)
    calc ∑ q ∈ U'.image u, ∑ v ∈ U' with u v = q, pw (F := E) s v
        ≤ ∑ q ∈ U'.image u, {p : ℕ | p.Prime}.indicator G q := Finset.sum_le_sum hstep
      _ ≤ ∑' q : ℕ, {p : ℕ | p.Prime}.indicator G q :=
          hGsum.sum_le_tsum _ (fun q _ => Set.indicator_nonneg (fun p _ => hG0 p) _)

  have hKle : Kc ≤ δ * Real.log (1 / (s - 1)) := le_mul_log_of_lt hKc0 hδ hs hsK
  have hCK : C + Ctail (F := E) ≤ Kc := le_max_right _ _
  have h1 : (n : ℝ)⁻¹ * Real.log (1 / (s - 1)) - C - Ctail (F := E) ≤
      ∑' p : Nat.Primes, G p := by
    linarith
  rw [one_div (n : ℝ)]
  linarith

/-- **Chebotarev for `L / K` cyclotomic, lower Dirichlet form.** -/
theorem sub_mul_log_le_tsum_ncard_isArithFrobAt_of_isCyclotomicExtension
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    (σ : L ≃ₐ[K] L) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s : ℝ, 1 < s → s < s₀ →
      (1 / (orderOf σ : ℝ) - δ) * Real.log (1 / (s - 1)) ≤
        ∑' p : Nat.Primes, (({P : Ideal (𝓞 L) | P.IsMaximal ∧ ((p : ℕ) : 𝓞 L) ∈ P ∧
            IsArithFrobAt ℤ σ P}.ncard : ℕ) : ℝ) * ((p : ℕ) : ℝ) ^ (-s) := by
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot K L (Set.mem_singleton m)
    (NeZero.ne m)
  set H : Subgroup (L ≃ₐ[K] L) := Subgroup.zpowers σ with hHdef
  set E : IntermediateField K L := IntermediateField.fixedField H with hEdef
  let eE : H ≃* (L ≃ₐ[E] L) := IntermediateField.subgroupEquivAlgEquiv H
  set τ : L ≃ₐ[E] L := eE ⟨σ, Subgroup.mem_zpowers σ⟩ with hτdef

  have : IsCyclotomicExtension {m} E L := by
    have hT : ∀ x : L, x ∈ Algebra.adjoin E {b : L | ∃ n : ℕ, n ∈ ({m} : Set ℕ) ∧ n ≠ 0 ∧ b ^ n = 1} := by
      intro x
      have hx := IsCyclotomicExtension.adjoin_roots (S := ({m} : Set ℕ)) (A := K) (B := L) x
      have hle : Algebra.adjoin K {b : L | ∃ n : ℕ, n ∈ ({m} : Set ℕ) ∧ n ≠ 0 ∧ b ^ n = 1} ≤
          (Algebra.adjoin E {b : L | ∃ n : ℕ, n ∈ ({m} : Set ℕ) ∧ n ≠ 0 ∧ b ^ n = 1}).restrictScalars K := by
        apply Algebra.adjoin_le
        intro b hb
        rw [Subalgebra.coe_restrictScalars]
        exact Algebra.subset_adjoin hb
      exact (Subalgebra.mem_restrictScalars K).mp (hle hx)
    exact ⟨fun {k} hk _ => by
      rw [Set.mem_singleton_iff] at hk
      subst hk
      exact ⟨ζ, hζ⟩, hT⟩

  have hfin : Module.finrank E L = orderOf σ := by
    rw [hEdef, IntermediateField.finrank_fixedField_eq_card, hHdef, Nat.card_zpowers]
  obtain ⟨s₀, hs₀, h⟩ := density_over_base E L m τ δ hδ
  refine ⟨s₀, hs₀, fun s hs hs' => ?_⟩
  have := h s hs hs'
  rw [hfin] at this
  exact this

end NumberField

/-
  The logarithm of the Euler product of a narrow ray class `L`-series.

  For a nonzero modulus `𝔣` and a character `χ` of the narrow ray class group `NarrowRayClassGroup K 𝔣`,
  the Dirichlet series `rayClassLSeries 𝔣 χ` is an Euler product over the height-one primes of `𝓞 K`,
  so on `s > 1` it has a logarithm which is the prime sum

    `∑_v chiIdeal 𝔣 χ v · (N v)^{-s}`

  up to a *bounded* error. The statement below produces that logarithm as a continuous function `Λ` on
  `(1, ∞)`, with `exp (Λ s)` the `L`-series and `‖Λ s - ∑_v …‖ ≤ C` for a constant independent of `s`.

  The proof is Euler's, in three layers: group the ideals by norm fibre and rewrite the series as a sum
  over all ideals (`rayClassLSeries_eq_tsum_chiIdeal`, from `CompletedRayL/RayCoefficients.lean`); take
  the logarithm prime by prime, where `‖chiIdeal · (N v)^{-s}‖ ≤ (N v)^{-s} ≤ 1/2` makes
  `log (1 - z) = -∑_k z^k / k` absolutely convergent (`lam`, `Lam`, `tsum_Fac_eq_prod`); and compare
  `log (1 - z)` with `z` on the same range, which is where the bounded error comes from
  (`Complex.norm_log_one_add_sub_self_le`). The bound itself is `∑'_v (N v)^{-2}`.

  spec-pin: Theorems/Thm_NumberField_exists_continuousOn_exp_eq_rayClassLSeries.lean
  spec-pin: P2M/Sol/S_NumberField_exists_continuousOn_exp_eq_rayClassLSeries.lean
-/
import FLTForHuman.NumberTheory.NumberField.CompletedRayL.RayCoefficients
import FLTForHuman.NumberTheory.NumberField.RayClass.CharacterData
import FLTForHuman.NumberTheory.FrobeniusDensity.PrimeSums
import FLTForHuman.NumberTheory.FrobeniusDensity.PrimeSumAsymptotic
import FLTForHuman.NumberTheory.PrimeNormSums

set_option autoImplicit false

open NumberField NumberField.RayClass NumberField.RayClassCharacter NumberField.RayClassLSeries
open NumberField.PrimeNormSum
open IsDedekindDomain Filter
open scoped nonZeroDivisors Classical Topology

noncomputable section

namespace NumberField

/-!
## Port notes (row G1-1)

The pin's file is one engine namespace (`P2mRayEuler`) under a `solution` wrapper.  The engine is
ported here in `NumberField.RayEuler` (the pin's pipeline label `P2m` dropped, as the playbook's
namespace rule has it), with the pin's last names; the row keeps its own name in `NumberField` and is
proved by the ported `main`, exactly as the pin's `solution` is.

Two blocks of the pin are **not** transcribed, because the port already carries them:

* the `Bridge` section's `LSeries` route (`idealUnit`, `IsClassOf`, `classSum`, `rayZetaEquiv`,
  `rayZetaCoeff_eq_card`, `sum_mul_rayZetaCoeff_eq`, `coeff`, `rayZetaCoeff_le`,
  `summable_rayZetaCoeff`, `rayClassLSeries_eq_LSeries`, `term_LSeries_eq`).  The port's
  `NumberField.RayClassLSeries.rayClassLSeries_eq_tsum_chiIdeal`
  (`CompletedRayL/RayCoefficients.lean`) is that whole route, stated at complex `s` over
  `(Ideal (𝓞 K))⁰`; `rayClassLSeries_eq_tsum` below is only the remaining passage — `tsum_subtype`
  plus `term_bot`, and the real/complex power identity;
* the `Fac`-factorization (`consFactored`, `consFactored_injective`, `consFactored_surjective`,
  `consFactoredEquiv`, and the two membership lemmas).  The port has them in
  `FrobeniusDensity.PrimeSumAsymptotic` at the same statements (`Fac T` is `Set.Elem` of
  `IsFactoredBy T`, so the subtype spellings agree definitionally); `tsum_Fac_cons` consumes them
  through `FrobeniusDensity.consFactoredEquiv`.

The pin's global `linter.unusedSectionVars` silencer is replaced by putting every `K`-only
declaration in a section that does not carry `χ` (statement text unchanged), and its
`linter.style.haveILetI` sites are silenced at the two declarations that need the `Finite` instance.
-/

namespace RayEuler

/-! ### The weight `wt`, the norm fibres, and the truncations (statements depend on `K` only) -/

variable {K : Type} [Field K] [NumberField K]

section Basic

/-- The weight `|I|^{-s}` of an integral ideal, as a real number. -/
def wt (s : ℝ) (I : Ideal (𝓞 K)) : ℝ := (Ideal.absNorm I : ℝ) ^ (-s)

theorem wt_nonneg (s : ℝ) (I : Ideal (𝓞 K)) : 0 ≤ wt s I := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem wt_mul (s : ℝ) (I J : Ideal (𝓞 K)) : wt s (I * J) = wt s I * wt s J := by
  rw [wt, wt, wt, map_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

theorem wt_prime (s : ℝ) (v : HeightOneSpectrum (𝓞 K)) : wt s v.asIdeal = pw K s v := rfl

/-- A nonzero integral ideal is a nonzero fractional ideal. -/
theorem coe_ne_zero {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : (I : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
  rwa [Ne, FractionalIdeal.coeIdeal_eq_zero]

set_option linter.style.haveILetI false in
/-- `wt s` is summable over all integral ideals: group by norm and compare with the Dedekind terms. -/
theorem summable_wt {s : ℝ} (hs : 1 < s) : Summable (wt (K := K) s) := by
  set e : ℕ → ℝ := fun n => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-s)
    with he
  have h5 : Summable e := summable_dedekind_terms hs
  have henn : ∀ n, 0 ≤ e n := fun n =>
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine summable_of_sum_le (fun I => wt_nonneg s I) (c := ∑' n, e n) fun T => ?_
  have hmaps : ∀ I ∈ T, Ideal.absNorm I ∈ T.image Ideal.absNorm := fun I hI =>
    Finset.mem_image_of_mem _ hI
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hstep : ∀ n : ℕ, ∀ S : Finset (Ideal (𝓞 K)),
      (∀ I ∈ S, Ideal.absNorm I = n) → ∑ I ∈ S, wt s I ≤ e n := by
    intro n S hS
    have hterm : ∀ I ∈ S, wt s I = (n : ℝ) ^ (-s) := fun I hI => by rw [wt, hS I hI]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, he]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    haveI : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).to_subtype
    have hle := Nat.card_le_card_of_injective
      (fun I : S => (⟨I.1, hS I.1 I.2⟩ : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}))
      (fun a b h => by
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext h)
    rw [Nat.card_eq_finsetCard] at hle
    exact_mod_cast hle
  calc ∑ n ∈ T.image Ideal.absNorm, ∑ I ∈ T with Ideal.absNorm I = n, wt s I
      ≤ ∑ n ∈ T.image Ideal.absNorm, e n :=
        Finset.sum_le_sum fun n _ => hstep n _ (fun I hI => (Finset.mem_filter.mp hI).2)
    _ ≤ ∑' n, e n := h5.sum_le_tsum _ (fun n _ => henn n)

/-- The ideals factored by a finite set of primes: the finite products of primes from `T`. -/
def Fac (T : Finset (HeightOneSpectrum (𝓞 K))) : Set (Ideal (𝓞 K)) :=
  {I | FrobeniusDensity.IsFactoredBy T I}

omit [NumberField K] in
theorem mem_Fac {T : Finset (HeightOneSpectrum (𝓞 K))} {I : Ideal (𝓞 K)} :
    I ∈ Fac T ↔ I ≠ ⊥ ∧ ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ I → v ∈ T := Iff.rfl

omit [NumberField K] in
theorem top_mem_Fac (T : Finset (HeightOneSpectrum (𝓞 K))) : (⊤ : Ideal (𝓞 K)) ∈ Fac T :=
  FrobeniusDensity.isFactoredBy_top T

theorem eq_top_of_mem_Fac_empty {I : Ideal (𝓞 K)}
    (hI : I ∈ Fac (∅ : Finset (HeightOneSpectrum (𝓞 K)))) : I = ⊤ :=
  FrobeniusDensity.eq_top_of_isFactoredBy_empty hI

/-- The height-one primes of norm at most `N` form a finite set. -/
theorem finite_absNorm_le (N : ℕ) : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ N}.Finite := by
  have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal)
      {v | Ideal.absNorm v.asIdeal ≤ N} := fun _ _ _ _ h => HeightOneSpectrum.ext h
  refine Set.Finite.of_finite_image ?_ hinj
  refine (Set.Finite.biUnion (Set.finite_Iic N) fun n _ =>
    Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).subset ?_
  rintro _ ⟨v, hv, rfl⟩
  simp only [Set.mem_ofPred_eq] at hv
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Iic]
  exact ⟨_, hv, rfl⟩

/-- The integral ideals of norm at most `N` form a finite set. -/
theorem finite_ideal_absNorm_le (N : ℕ) : {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ N}.Finite := by
  refine (Set.Finite.biUnion (Set.finite_Iic N) fun n _ =>
    Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Iic]
  exact ⟨_, hI, rfl⟩

/-- The truncation of the height-one primes to norm at most `N`. -/
def TN (N : ℕ) : Finset (HeightOneSpectrum (𝓞 K)) := (finite_absNorm_le (K := K) N).toFinset

/-- The truncation of the integral ideals to norm at most `N`. -/
def SN (N : ℕ) : Finset (Ideal (𝓞 K)) := (finite_ideal_absNorm_le (K := K) N).toFinset

theorem tendsto_TN : Tendsto (TN (K := K)) atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun M N h v hv => ?_) (fun v => ⟨Ideal.absNorm v.asIdeal, ?_⟩)
  · rw [TN, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv ⊢
    exact hv.trans h
  · rw [TN, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

theorem tendsto_SN : Tendsto (SN (K := K)) atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun M N h I hI => ?_) (fun I => ⟨Ideal.absNorm I, ?_⟩)
  · rw [SN, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hI ⊢
    exact hI.trans h
  · rw [SN, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

theorem not_mem_SN_of_not_mem_Fac {N : ℕ} {I : Ideal (𝓞 K)} (hI : I ∉ Fac (TN N)) (hI0 : I ≠ ⊥) :
    I ∉ (SN (K := K) N : Set (Ideal (𝓞 K))) := by
  intro hIS
  apply hI
  refine ⟨hI0, fun v hv => ?_⟩
  rw [TN, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  rw [Finset.mem_coe, SN, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hIS
  refine le_trans ?_ hIS
  refine Nat.le_of_dvd (Nat.pos_of_ne_zero ?_) (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hv))
  rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI0

theorem wt_bot {s : ℝ} (hs : 0 < s) : wt (K := K) s ⊥ = 0 := by
  rw [wt, Ideal.absNorm_bot, Nat.cast_zero, Real.zero_rpow (by linarith)]

theorem continuous_pw (v : HeightOneSpectrum (𝓞 K)) : Continuous fun s : ℝ => pw K s v := by
  unfold pw
  exact (Real.continuous_const_rpow (by have := one_lt_absNorm_real v; positivity)).comp continuous_neg

end Basic

/-! ### The ideal character and the term algebra -/

variable {𝔣 : Ideal (𝓞 K)} (χ : NarrowRayClassGroup K 𝔣 →* ℂ)

/-- The ideal character of `χ`, read through `chiIdeal`. -/
def chiI (I : Ideal (𝓞 K)) : ℂ := chiIdeal K 𝔣 χ (I : FractionalIdeal (𝓞 K)⁰ K)

theorem chiI_bot : chiI χ ⊥ = 0 := by
  rw [chiI, chiIdeal, dite_eq_right]
  rw [not_not, FractionalIdeal.coeIdeal_eq_zero]

theorem chiI_of_ne_bot {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    chiI χ I = if hc : Units.mk0 _ (coe_ne_zero hI) ∈ coprimeToModulus K 𝔣 then
      χ (NarrowRayClassGroup.mk K 𝔣 ⟨Units.mk0 _ (coe_ne_zero hI), hc⟩) else 0 := by
  rw [chiI, chiIdeal, dite_eq_left (coe_ne_zero hI)]

theorem norm_apply_eq_one (g : NarrowRayClassGroup K 𝔣) [Finite (NarrowRayClassGroup K 𝔣)] :
    ‖χ g‖ = 1 :=
  (χ.isOfFinOrder (isOfFinOrder_of_finite g)).norm_eq_one

set_option linter.style.haveILetI false in
theorem norm_chiI_le_one (h𝔣 : 𝔣 ≠ ⊥) (I : Ideal (𝓞 K)) : ‖chiI χ I‖ ≤ 1 := by
  haveI : Finite (NarrowRayClassGroup K 𝔣) := RayClass.finite K h𝔣
  by_cases hI : I = ⊥
  · rw [hI, chiI_bot, norm_zero]; exact zero_le_one
  · rw [chiI_of_ne_bot χ hI]
    split_ifs
    · rw [norm_apply_eq_one]
    · rw [norm_zero]; exact zero_le_one

theorem chiI_top : chiI χ ⊤ = 1 := by
  rw [chiI_of_ne_bot χ (by simp)]
  have h1 : Units.mk0 ((⊤ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) (coe_ne_zero (by simp)) = 1 :=
    Units.ext (by rw [Units.val_mk0, FractionalIdeal.coeIdeal_top, Units.val_one])
  have hc : Units.mk0 ((⊤ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) (coe_ne_zero (by simp)) ∈
      coprimeToModulus K 𝔣 := by rw [h1]; exact one_mem _
  rw [dite_eq_left hc]
  have : (⟨Units.mk0 _ (coe_ne_zero (by simp)), hc⟩ : ↥(coprimeToModulus K 𝔣)) = 1 := Subtype.ext h1
  rw [this, map_one, map_one]

omit χ in
theorem mem_coprime_mul_iff {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    Units.mk0 _ (coe_ne_zero (mul_ne_zero hI hJ : I * J ≠ ⊥)) ∈ coprimeToModulus K 𝔣 ↔
      Units.mk0 _ (coe_ne_zero hI) ∈ coprimeToModulus K 𝔣 ∧ Units.mk0 _ (coe_ne_zero hJ) ∈ coprimeToModulus K 𝔣 := by
  simp only [mem_coprimeToModulus_iff, Units.val_mk0]
  have hcount : ∀ v : HeightOneSpectrum (𝓞 K),
      FractionalIdeal.count K v ((I * J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) +
          FractionalIdeal.count K v (J : FractionalIdeal (𝓞 K)⁰ K) := by
    intro v
    rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.count_mul K v (coe_ne_zero hI) (coe_ne_zero hJ)]
  constructor
  · intro h
    constructor
    · intro v hv
      have h1 := h v hv
      rw [hcount] at h1
      have := FractionalIdeal.count_coe_nonneg K v I
      have := FractionalIdeal.count_coe_nonneg K v J
      omega
    · intro v hv
      have h1 := h v hv
      rw [hcount] at h1
      have := FractionalIdeal.count_coe_nonneg K v I
      have := FractionalIdeal.count_coe_nonneg K v J
      omega
  · rintro ⟨h1, h2⟩ v hv
    rw [hcount, h1 v hv, h2 v hv, add_zero]

theorem chiI_mul {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : chiI χ (I * J) = chiI χ I * chiI χ J := by
  have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
  rw [chiI_of_ne_bot χ hIJ, chiI_of_ne_bot χ hI, chiI_of_ne_bot χ hJ]
  by_cases hc : Units.mk0 _ (coe_ne_zero hIJ) ∈ coprimeToModulus K 𝔣
  · obtain ⟨hcI, hcJ⟩ := (mem_coprime_mul_iff hI hJ).mp hc
    rw [dite_eq_left hc, dite_eq_left hcI, dite_eq_left hcJ, ← map_mul, ← map_mul]
    refine congrArg χ (congrArg (NarrowRayClassGroup.mk K 𝔣) (Subtype.ext (Units.ext ?_)))
    show ((I * J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) = (I : FractionalIdeal (𝓞 K)⁰ K) * J
    exact FractionalIdeal.coeIdeal_mul I J
  · rw [dite_eq_right hc]
    rw [mem_coprime_mul_iff hI hJ, not_and_or] at hc
    rcases hc with h | h
    · rw [dite_eq_right h, zero_mul]
    · rw [dite_eq_right h, mul_zero]

private def term (s : ℝ) (I : Ideal (𝓞 K)) : ℂ := chiI χ I * (wt s I : ℂ)

theorem term_bot (s : ℝ) : term χ s ⊥ = 0 := by rw [term, chiI_bot, zero_mul]

theorem term_top (s : ℝ) : term χ s ⊤ = 1 := by
  rw [term, chiI_top, wt, Ideal.absNorm_top, Nat.cast_one, Real.one_rpow, Complex.ofReal_one, mul_one]

theorem term_mul (s : ℝ) {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    term χ s (I * J) = term χ s I * term χ s J := by
  rw [term, term, term, chiI_mul χ hI hJ, wt_mul, Complex.ofReal_mul]; ring

theorem term_pow (s : ℝ) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (k : ℕ) : term χ s (I ^ k) = term χ s I ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, term_top]
  | succ k ih => rw [pow_succ, term_mul χ s (pow_ne_zero _ hI) hI, ih, pow_succ]

private theorem norm_term_le (h𝔣 : 𝔣 ≠ ⊥) (s : ℝ) (I : Ideal (𝓞 K)) : ‖term χ s I‖ ≤ wt s I := by
  rw [term, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg s I)]
  calc ‖chiI χ I‖ * wt s I ≤ 1 * wt s I :=
        mul_le_mul_of_nonneg_right (norm_chiI_le_one χ h𝔣 I) (wt_nonneg s I)
    _ = wt s I := one_mul _

theorem norm_term_prime_le_half (h𝔣 : 𝔣 ≠ ⊥) {s : ℝ} (hs : 1 ≤ s) (v : HeightOneSpectrum (𝓞 K)) :
    ‖term χ s v.asIdeal‖ ≤ 1 / 2 := by
  refine (norm_term_le χ h𝔣 s _).trans ?_
  rw [wt_prime]
  calc pw K s v ≤ pw K 1 v := pw_antitone hs v
    _ ≤ 1 / 2 := by
      rw [pw, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_one]
      have := two_le_absNorm v
      have h2 : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast this
      rw [inv_le_comm₀ (by linarith) (by norm_num), one_div, inv_inv]
      exact h2

theorem summable_term (h𝔣 : 𝔣 ≠ ⊥) {s : ℝ} (hs : 1 < s) : Summable (term χ s) :=
  Summable.of_norm_bounded (summable_wt hs) (norm_term_le χ h𝔣 s)

theorem summable_norm_term (h𝔣 : 𝔣 ≠ ⊥) {s : ℝ} (hs : 1 < s) : Summable fun I => ‖term χ s I‖ :=
  (summable_wt hs).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le χ h𝔣 s)

/-! ### The bridge to `rayClassLSeries` -/

private theorem chiIdeal_mul_cpow_eq_term (s : ℝ) (I : Ideal (𝓞 K)) :
    chiIdeal K 𝔣 χ (I : FractionalIdeal (𝓞 K)⁰ K) * (Ideal.absNorm I : ℂ) ^ (-(s : ℂ)) =
      term χ s I := by
  rw [term, chiI, wt, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast,
    Complex.ofReal_neg]

/-- The ray class `L`-series is the sum of `term χ s` over *all* integral ideals (the `⊥` term
vanishes), for real `s > 1`. -/
theorem rayClassLSeries_eq_tsum (h𝔣 : 𝔣 ≠ ⊥) {s : ℝ} (hs : 1 < s) :
    rayClassLSeries K 𝔣 χ s = ∑' I : Ideal (𝓞 K), term χ s I := by
  have hvan : ∀ I : Ideal (𝓞 K), I ∉ nonZeroDivisors (Ideal (𝓞 K)) → term χ s I = 0 := by
    intro I hI
    have hbot : I = ⊥ := by
      by_contra h
      exact hI (mem_nonZeroDivisors_of_ne_zero (by rwa [Ne, Ideal.zero_eq_bot]))
    rw [hbot]; exact term_bot χ s
  have hsupp : Function.support (term χ s) ⊆ nonZeroDivisors (Ideal (𝓞 K)) := by
    intro I hI
    by_contra h
    exact hI (hvan I h)
  have h1 : rayClassLSeries K 𝔣 χ s
      = ∑' J : (Ideal (𝓞 K))⁰,
          chiIdeal K 𝔣 χ ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
            ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ)) ^ (-(s : ℂ)) :=
    rayClassLSeries_eq_tsum_chiIdeal K 𝔣 χ h𝔣 (by simpa using hs)
  rw [h1]
  trans ∑' J : (Ideal (𝓞 K))⁰, term χ s (J : Ideal (𝓞 K))
  · exact tsum_congr fun J => chiIdeal_mul_cpow_eq_term (𝔣 := 𝔣) χ s (J : Ideal (𝓞 K))
  · exact tsum_subtype_eq_of_support_subset hsupp

/-! ### Euler's product, prime by prime -/

theorem norm_term_prime_lt_one (h𝔣 : 𝔣 ≠ ⊥) {s : ℝ} (hs : 1 ≤ s) (v : HeightOneSpectrum (𝓞 K)) :
    ‖term χ s v.asIdeal‖ < 1 :=
  lt_of_le_of_lt (norm_term_prime_le_half χ h𝔣 hs v) (by norm_num)

theorem summable_norm_pow (h𝔣 : 𝔣 ≠ ⊥) {s : ℝ} (hs : 1 ≤ s) (v : HeightOneSpectrum (𝓞 K)) :
    Summable fun k : ℕ => ‖term χ s v.asIdeal ^ k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_pow_le _ k) ?_
  exact summable_geometric_of_lt_one (norm_nonneg _) (norm_term_prime_lt_one χ h𝔣 hs v)

theorem tsum_Fac_empty (s : ℝ) : ∑' I : Fac (∅ : Finset (HeightOneSpectrum (𝓞 K))), term χ s I = 1 := by
  have huniq : ∀ I : Fac (∅ : Finset (HeightOneSpectrum (𝓞 K))), I = ⟨⊤, top_mem_Fac ∅⟩ :=
    fun I => Subtype.ext (eq_top_of_mem_Fac_empty I.2)
  rw [tsum_eq_single (⟨⊤, top_mem_Fac ∅⟩ : Fac (∅ : Finset (HeightOneSpectrum (𝓞 K))))
    (fun b hb => absurd (huniq b) hb)]
  exact term_top χ s

theorem tsum_Fac_cons (h𝔣 : 𝔣 ≠ ⊥) {s : ℝ} (hs : 1 < s) (v : HeightOneSpectrum (𝓞 K))
    {T : Finset (HeightOneSpectrum (𝓞 K))} (hv : v ∉ T) :
    ∑' I : Fac (T.cons v hv), term χ s I =
      (∑' k : ℕ, term χ s v.asIdeal ^ k) * ∑' I : Fac T, term χ s I := by
  have hsumT : Summable fun I : Fac T => ‖term χ s (I : Ideal (𝓞 K))‖ :=
    (summable_norm_term χ h𝔣 hs).subtype _
  rw [tsum_mul_tsum_of_summable_norm (summable_norm_pow χ h𝔣 hs.le v) hsumT]
  change (∑' I : {I : Ideal (𝓞 K) // FrobeniusDensity.IsFactoredBy (T.cons v hv) I}, term χ s I) =
    ∑' p : ℕ × {I : Ideal (𝓞 K) // FrobeniusDensity.IsFactoredBy T I},
      term χ s v.asIdeal ^ p.1 * term χ s p.2.1
  rw [← (FrobeniusDensity.consFactoredEquiv v hv).tsum_eq]
  refine tsum_congr fun p => ?_
  show term χ s (v.asIdeal ^ p.1 * p.2.1) = _
  rw [term_mul χ s (pow_ne_zero _ v.ne_bot) p.2.2.1, term_pow χ s v.ne_bot]

theorem tsum_Fac_eq_prod (h𝔣 : 𝔣 ≠ ⊥) {s : ℝ} (hs : 1 < s) (T : Finset (HeightOneSpectrum (𝓞 K))) :
    ∑' I : Fac T, term χ s I = ∏ v ∈ T, ∑' k : ℕ, term χ s v.asIdeal ^ k := by
  induction T using Finset.cons_induction_on with
  | empty => rw [Finset.prod_empty]; exact tsum_Fac_empty χ s
  | cons v T hv ih => rw [tsum_Fac_cons χ h𝔣 hs v hv, ih, Finset.prod_cons]

/-! ### The logarithm -/

def lam (s : ℝ) (v : HeightOneSpectrum (𝓞 K)) : ℂ := -Complex.log (1 - term χ s v.asIdeal)

theorem one_sub_term_ne_zero (h𝔣 : 𝔣 ≠ ⊥) {s : ℝ} (hs : 1 ≤ s) (v : HeightOneSpectrum (𝓞 K)) :
    1 - term χ s v.asIdeal ≠ 0 := by
  intro h
  have := norm_term_prime_lt_one χ h𝔣 hs v
  rw [sub_eq_zero] at h
  rw [← h, norm_one] at this
  exact lt_irrefl _ this

theorem exp_lam (h𝔣 : 𝔣 ≠ ⊥) {s : ℝ} (hs : 1 ≤ s) (v : HeightOneSpectrum (𝓞 K)) :
    Complex.exp (lam χ s v) = ∑' k : ℕ, term χ s v.asIdeal ^ k := by
  rw [lam, Complex.exp_neg, Complex.exp_log (one_sub_term_ne_zero χ h𝔣 hs v),
    (hasSum_geometric_of_norm_lt_one (norm_term_prime_lt_one χ h𝔣 hs v)).tsum_eq]

theorem exp_sum_lam (h𝔣 : 𝔣 ≠ ⊥) {s : ℝ} (hs : 1 < s) (T : Finset (HeightOneSpectrum (𝓞 K))) :
    Complex.exp (∑ v ∈ T, lam χ s v) = ∑' I : Fac T, term χ s I := by
  rw [Complex.exp_sum, tsum_Fac_eq_prod χ h𝔣 hs T]
  exact Finset.prod_congr rfl fun v _ => exp_lam χ h𝔣 hs.le v

theorem norm_lam_le (h𝔣 : 𝔣 ≠ ⊥) {s : ℝ} (hs : 1 ≤ s) (v : HeightOneSpectrum (𝓞 K)) :
    ‖lam χ s v‖ ≤ 3 / 2 * ‖term χ s v.asIdeal‖ := by
  rw [lam, norm_neg, sub_eq_add_neg]
  have h := Complex.norm_log_one_add_half_le_self (z := -term χ s v.asIdeal)
    (by rw [norm_neg]; exact norm_term_prime_le_half χ h𝔣 hs v)
  rwa [norm_neg] at h

theorem summable_lam (h𝔣 : 𝔣 ≠ ⊥) {s : ℝ} (hs : 1 < s) : Summable (lam χ s) := by
  refine Summable.of_norm_bounded (g := fun v => 3 / 2 * pw K s v) ((summable_pw hs).mul_left _) fun v => ?_
  refine (norm_lam_le χ h𝔣 hs.le v).trans ?_
  exact mul_le_mul_of_nonneg_left (norm_term_le χ h𝔣 s _) (by norm_num)

/-- The logarithm of the Euler product, as a sum over the height-one primes. -/
def Lam (s : ℝ) : ℂ := ∑' v, lam χ s v

theorem tendsto_exp_sum_lam (h𝔣 : 𝔣 ≠ ⊥) {s : ℝ} (hs : 1 < s) :
    Tendsto (fun N => Complex.exp (∑ v ∈ TN N, lam χ s v)) atTop (𝓝 (Complex.exp (Lam χ s))) := by
  have h : HasSum (lam χ s) (Lam χ s) := (summable_lam χ h𝔣 hs).hasSum
  have h' : Tendsto (fun T : Finset (HeightOneSpectrum (𝓞 K)) => ∑ v ∈ T, lam χ s v) atTop
    (𝓝 (Lam χ s)) := h
  exact (h'.comp tendsto_TN).cexp

theorem tendsto_tsum_Fac (h𝔣 : 𝔣 ≠ ⊥) {s : ℝ} (hs : 1 < s) :
    Tendsto (fun N => ∑' I : Fac (TN (K := K) N), term χ s I) atTop (𝓝 (∑' I, term χ s I)) := by
  have hst := summable_term χ h𝔣 hs
  have hwt := summable_wt (K := K) hs

  have htail : Tendsto (fun N => ∑' I : {I : Ideal (𝓞 K) // I ∉ SN N}, wt s (I : Ideal (𝓞 K)))
      atTop (𝓝 0) :=
    (tendsto_tsum_compl_atTop_zero (wt (K := K) s)).comp tendsto_SN
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) htail

  have hsplit := Summable.tsum_add_tsum_compl (s := Fac (TN N)) (f := term χ s)
    (hst.subtype _) (hst.subtype _)
  have heq : (∑' I : Fac (TN (K := K) N), term χ s I) - ∑' I, term χ s I =
      -∑' I : ↥(Fac (TN (K := K) N))ᶜ, term χ s (I : Ideal (𝓞 K)) := by
    rw [← hsplit]; ring
  rw [heq, norm_neg]
  have h1 : ‖∑' I : ↥(Fac (TN (K := K) N))ᶜ, term χ s (I : Ideal (𝓞 K))‖ ≤
      ∑' I : ↥(Fac (TN (K := K) N))ᶜ, wt s (I : Ideal (𝓞 K)) :=
    tsum_of_norm_bounded ((hwt.subtype _).hasSum) fun I => norm_term_le χ h𝔣 s _
  refine h1.trans ?_
  set B : Set (Ideal (𝓞 K)) := {I | I ∉ SN (K := K) N} with hB
  have hR : (∑' I : {I // I ∉ SN (K := K) N}, wt s (I : Ideal (𝓞 K))) =
      ∑' I, B.indicator (wt s) I := by
    exact tsum_subtype B (wt s)
  rw [tsum_subtype ((Fac (TN N))ᶜ) (wt s), hR]
  refine Summable.tsum_le_tsum (fun I => ?_) (hwt.indicator _) (hwt.indicator _)
  by_cases hI0 : I = ⊥
  · rw [hI0]
    simp only [Set.indicator, wt_bot (by linarith : (0 : ℝ) < s)]
    split_ifs <;> exact le_rfl
  · by_cases hI : I ∈ (Fac (TN N))ᶜ
    · rw [Set.indicator_of_mem hI, Set.indicator_of_mem]
      rw [hB, Set.mem_ofPred_eq]
      have := not_mem_SN_of_not_mem_Fac hI hI0
      rwa [Finset.mem_coe] at this
    · rw [Set.indicator_of_notMem hI]
      exact Set.indicator_nonneg (fun _ _ => wt_nonneg s _) _

theorem exp_Lam (h𝔣 : 𝔣 ≠ ⊥) {s : ℝ} (hs : 1 < s) :
    Complex.exp (Lam χ s) = rayClassLSeries K 𝔣 χ s := by
  rw [rayClassLSeries_eq_tsum χ h𝔣 hs]
  refine tendsto_nhds_unique ?_ (tendsto_tsum_Fac χ h𝔣 hs)
  have := tendsto_exp_sum_lam χ h𝔣 hs
  refine this.congr fun N => ?_
  exact exp_sum_lam χ h𝔣 hs (TN N)

/-! ### Continuity and the bounded error -/

theorem continuousOn_lam (h𝔣 : 𝔣 ≠ ⊥) (v : HeightOneSpectrum (𝓞 K)) :
    ContinuousOn (fun s : ℝ => lam χ s v) (Set.Ici 1) := by
  have hterm : Continuous fun s : ℝ => term χ s v.asIdeal := by
    unfold term
    refine continuous_const.mul ?_
    rw [show (fun s : ℝ => ((wt s v.asIdeal : ℝ) : ℂ)) = fun s => ((pw K s v : ℝ) : ℂ) from rfl]
    exact Complex.continuous_ofReal.comp (continuous_pw v)
  intro s hs
  have h1 : ContinuousAt (fun s : ℝ => 1 - term χ s v.asIdeal) s :=
    (continuous_const.sub hterm).continuousAt
  have hmem : (1 - term χ s v.asIdeal) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    have h2 : (term χ s v.asIdeal).re ≤ 1 / 2 :=
      (Complex.re_le_norm _).trans (norm_term_prime_le_half χ h𝔣 hs v)
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have h3 : ContinuousAt (fun s : ℝ => Complex.log (1 - term χ s v.asIdeal)) s :=
    ContinuousAt.comp (f := fun s : ℝ => 1 - term χ s v.asIdeal) (continuousAt_clog hmem) h1
  exact h3.neg.continuousWithinAt

theorem continuousOn_Lam_Ici (h𝔣 : 𝔣 ≠ ⊥) {s₀ : ℝ} (hs₀ : 1 < s₀) : ContinuousOn (Lam χ) (Set.Ici s₀) := by
  unfold Lam
  refine continuousOn_tsum (u := fun v => 3 / 2 * pw K s₀ v) (fun v =>
    (continuousOn_lam χ h𝔣 v).mono (fun s hs => le_trans hs₀.le hs)) ((summable_pw hs₀).mul_left _)
    fun v s hs => ?_
  have hs1 : 1 ≤ s := le_trans hs₀.le hs
  refine (norm_lam_le χ h𝔣 hs1 v).trans ?_
  refine mul_le_mul_of_nonneg_left ((norm_term_le χ h𝔣 s _).trans ?_) (by norm_num)
  rw [wt_prime]
  exact pw_antitone hs v

theorem continuousOn_Lam (h𝔣 : 𝔣 ≠ ⊥) : ContinuousOn (Lam χ) (Set.Ioi 1) := by
  intro s hs
  rw [Set.mem_Ioi] at hs
  have h := continuousOn_Lam_Ici χ h𝔣 (s₀ := (1 + s) / 2) (by linarith)
  have hat : ContinuousAt (Lam χ) s := h.continuousAt (Ici_mem_nhds (by linarith))
  exact hat.continuousWithinAt

theorem norm_Lam_sub_le (h𝔣 : 𝔣 ≠ ⊥) {s : ℝ} (hs : 1 < s) :
    ‖Lam χ s - ∑' v : HeightOneSpectrum (𝓞 K), term χ s v.asIdeal‖ ≤ ∑' v, pw K 2 v := by
  have hsl := summable_lam χ h𝔣 hs
  have hsterm : Summable fun v : HeightOneSpectrum (𝓞 K) => term χ s v.asIdeal :=
    Summable.of_norm_bounded (summable_pw hs) fun v => norm_term_le χ h𝔣 s _
  rw [Lam, ← hsl.tsum_sub hsterm]
  refine tsum_of_norm_bounded (summable_pw (by norm_num : (1:ℝ) < 2)).hasSum fun v => ?_
  have hz : ‖-term χ s v.asIdeal‖ ≤ 1 / 2 := by
    rw [norm_neg]; exact norm_term_prime_le_half χ h𝔣 hs.le v
  have h1 : lam χ s v - term χ s v.asIdeal = -(Complex.log (1 + -term χ s v.asIdeal) - -term χ s v.asIdeal) := by
    rw [lam, ← sub_eq_add_neg]; ring
  rw [h1, norm_neg]
  have h2 := Complex.norm_log_one_add_sub_self_le (z := -term χ s v.asIdeal) (by linarith)
  refine h2.trans ?_
  have hn : ‖-term χ s v.asIdeal‖ ≤ pw K s v := by
    rw [norm_neg]; exact norm_term_le χ h𝔣 s _
  have hn0 : 0 ≤ ‖-term χ s v.asIdeal‖ := norm_nonneg _
  have hinv : (1 - ‖-term χ s v.asIdeal‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc ‖-term χ s v.asIdeal‖ ^ 2 * (1 - ‖-term χ s v.asIdeal‖)⁻¹ / 2
      ≤ ‖-term χ s v.asIdeal‖ ^ 2 * 2 / 2 := by gcongr
    _ = ‖-term χ s v.asIdeal‖ ^ 2 := by ring
    _ ≤ pw K s v ^ 2 := by gcongr
    _ ≤ pw K 1 v ^ 2 := by gcongr; exacts [pw_nonneg s v, pw_antitone hs.le v]
    _ = pw K 2 v := by
        rw [pw, pw, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num

theorem term_prime_eq (s : ℝ) (v : HeightOneSpectrum (𝓞 K)) :
    chiIdeal K 𝔣 χ (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(s : ℂ)) =
      term χ s v.asIdeal :=
  chiIdeal_mul_cpow_eq_term (𝔣 := 𝔣) χ s v.asIdeal

/-! ### The headline -/

theorem main (h𝔣 : 𝔣 ≠ ⊥) :
    ∃ Λ : ℝ → ℂ, ContinuousOn Λ (Set.Ioi 1) ∧
      (∀ s : ℝ, 1 < s → Complex.exp (Λ s) = rayClassLSeries K 𝔣 χ s) ∧
      (∀ s : ℝ, 1 < s → Summable fun v : HeightOneSpectrum (𝓞 K) =>
          chiIdeal K 𝔣 χ (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-(s : ℂ))) ∧
      ∃ C : ℝ, ∀ s : ℝ, 1 < s →
        ‖Λ s - ∑' v : HeightOneSpectrum (𝓞 K),
            chiIdeal K 𝔣 χ (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
              (Ideal.absNorm v.asIdeal : ℂ) ^ (-(s : ℂ))‖ ≤ C := by
  refine ⟨Lam χ, continuousOn_Lam χ h𝔣, fun s hs => exp_Lam χ h𝔣 hs, fun s hs => ?_, ∑' v, pw K 2 v,
    fun s hs => ?_⟩
  · simp_rw [term_prime_eq]
    exact Summable.of_norm_bounded (summable_pw hs) fun v => norm_term_le χ h𝔣 s _
  · simp_rw [term_prime_eq]
    exact norm_Lam_sub_le χ h𝔣 hs

end RayEuler

/-- **The logarithm of the ray class Euler product.** There is a function `Λ`, continuous on `(1, ∞)`,
whose exponential is the narrow ray class `L`-series on its half-plane of convergence, which sees the
prime sum `∑_v chiIdeal 𝔣 χ v · (N v)^{-s}` summable for every `s > 1`, and whose distance to that sum
is bounded uniformly in `s`. -/
theorem exists_continuousOn_exp_eq_rayClassLSeries
    (K : Type) [Field K] [NumberField K] (𝔣 : Ideal (𝓞 K)) (h𝔣 : 𝔣 ≠ ⊥)
    (χ : NarrowRayClassGroup K 𝔣 →* ℂ) :
    ∃ Λ : ℝ → ℂ, ContinuousOn Λ (Set.Ioi 1) ∧
      (∀ s : ℝ, 1 < s → Complex.exp (Λ s) = rayClassLSeries K 𝔣 χ s) ∧
      (∀ s : ℝ, 1 < s → Summable fun v : HeightOneSpectrum (𝓞 K) =>
          chiIdeal K 𝔣 χ (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-(s : ℂ))) ∧
      ∃ C : ℝ, ∀ s : ℝ, 1 < s →
        ‖Λ s - ∑' v : HeightOneSpectrum (𝓞 K),
            chiIdeal K 𝔣 χ (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
              (Ideal.absNorm v.asIdeal : ℂ) ^ (-(s : ℂ))‖ ≤ C :=
  RayEuler.main χ h𝔣

end NumberField

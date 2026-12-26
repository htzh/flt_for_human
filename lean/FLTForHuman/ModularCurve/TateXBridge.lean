import FLTForHuman.ModularForms.WeightOne.WeierstrassPTorsion
import FLTForHuman.ModularCurve.TateSlots.CoefficientFormulas
import FLTForHuman.ModularCurve.TateSlots.Invariants

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Complex Real
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open UpperHalfPlane hiding I
open ModularForm CuspForm ModularForm.CuspForm Polynomial Real.Polynomial Filter
open PeriodPair WLight WLight.WeierstrassPPkg

namespace ModularCurve.TateXBridge

lemma wpNorm_eq {N a₁ a₂ : ℕ} (ha₁ : a₁ < N) (ha₂ : a₂ < N) (h0 : a₁ ≠ 0 ∨ a₂ ≠ 0) (τ : ℍ) :
    wpNorm N a₁ a₂ τ = wpNormSeries N a₁ a₂ τ := by
  rw [wpNorm, wpTorsion_eq_wpTorsionSeries ha₁ ha₂ h0, wpTorsionSeries_eq,
    inv_mul_cancel_left₀ (pow_ne_zero 2 Complex.two_pi_I_ne_zero)]

lemma qN_add_natCast (N : ℕ) (hN : N ≠ 0) (τ : ℂ) : qN N (τ + N) = qN N τ := by
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [qN, qN, mul_add, add_div, Complex.exp_add, mul_div_cancel_right₀ _ this,
    Complex.exp_two_pi_mul_I, mul_one]

lemma wpTail_add_natCast {N : ℕ} (hN : N ≠ 0) (a₁ a₂ : ℕ) (p : ℕ+ × ℕ+) (τ : ℂ) :
    wpTail N a₁ a₂ p (τ + N) = wpTail N a₁ a₂ p τ := by
  simp only [wpTail, qN_add_natCast N hN]

lemma wpNormSeries_add_natCast {N : ℕ} (hN : N ≠ 0) (a₁ a₂ : ℕ) (τ : ℂ) :
    wpNormSeries N a₁ a₂ (τ + N) = wpNormSeries N a₁ a₂ τ := by
  simp only [wpNormSeries, qN_add_natCast N hN, wpTail_add_natCast hN]

theorem periodic_wpNorm {N a₁ a₂ : ℕ} (ha₁ : a₁ < N) (ha₂ : a₂ < N) (h0 : a₁ ≠ 0 ∨ a₂ ≠ 0) :
    Function.Periodic (wpNorm N a₁ a₂ ∘ ofComplex) N := by
  have hN : N ≠ 0 := by omega
  intro τ
  simp only [Function.comp_apply]
  rcases le_or_gt τ.im 0 with hτ | hτ
  · rw [ofComplex_apply_eq_of_im_nonpos (by simpa using hτ) hτ]
  · have hτ' : 0 < (τ + N).im := by simpa using hτ
    rw [ofComplex_apply_of_im_pos hτ', ofComplex_apply_of_im_pos hτ, wpNorm_eq ha₁ ha₂ h0,
      wpNorm_eq ha₁ ha₂ h0]
    push_cast
    exact wpNormSeries_add_natCast hN a₁ a₂ τ

theorem mdifferentiable_wpNorm {N a₁ a₂ : ℕ} (ha₁ : a₁ < N) (ha₂ : a₂ < N)
    (h0 : a₁ ≠ 0 ∨ a₂ ≠ 0) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (wpNorm N a₁ a₂) :=
  (mdifferentiable_wpTorsion ha₁ ha₂ h0).const_smul ((2 * π * I) ^ 2)⁻¹

lemma norm_wpNormSeries_le {N a₁ : ℕ} (ha₁ : a₁ < N) (a₂ : ℕ) :
    ∃ M : ℝ, ∀ τ : ℂ, 1 ≤ τ.im → ‖wpNormSeries N a₁ a₂ τ‖ ≤ M := by
  have hN : 0 < N := by omega
  set ρ : ℝ := Real.exp (-(2 * π * 1 / N)) with hρ
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := by
    rw [hρ, Real.exp_lt_one_iff, neg_lt_zero]
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  obtain ⟨T, hT⟩ := summable_wpTail_majorant hρ0 hρ1
  set K : ℂ := zetaN N ^ a₂ / (1 - zetaN N ^ a₂) ^ 2 with hK
  refine ⟨‖K‖ + 1 / (1 - ρ) ^ 2 + ‖(1 / 12 : ℂ)‖ + T, fun τ hτ ↦ ?_⟩
  have hq : ‖qN N τ‖ ≤ ρ := norm_qN_le_of_le_im N hτ
  have hqa : ‖zetaN N ^ a₂ * qN N τ ^ a₁‖ ≤ ρ ^ a₁ := by
    rw [norm_mul, norm_pow, norm_zetaN, one_pow, one_mul, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hq a₁
  have hhead : ‖zetaN N ^ a₂ * qN N τ ^ a₁ / (1 - zetaN N ^ a₂ * qN N τ ^ a₁) ^ 2‖ ≤
      ‖K‖ + 1 / (1 - ρ) ^ 2 := by
    have hKn : 0 ≤ ‖K‖ := norm_nonneg _
    have hρn : (0 : ℝ) ≤ 1 / (1 - ρ) ^ 2 := by positivity
    rcases Nat.eq_zero_or_pos a₁ with ha | ha
    · subst ha
      simp only [pow_zero, mul_one, ← hK]
      linarith
    · set r := zetaN N ^ a₂ * qN N τ ^ a₁ with hr
      have hr1 : ‖r‖ ≤ ρ := hqa.trans (pow_le_of_le_one hρ0 hρ1.le ha.ne')
      have h1r : 1 - ρ ≤ ‖1 - r‖ := by
        have := norm_sub_norm_le (1 : ℂ) r
        rw [norm_one] at this
        linarith
      have hpos : 0 < 1 - ρ := by linarith
      have : ‖r / (1 - r) ^ 2‖ ≤ 1 / (1 - ρ) ^ 2 := by
        rw [norm_div, norm_pow]
        have hr' : ‖r‖ ≤ 1 := hr1.trans hρ1.le
        have hden : (1 - ρ) ^ 2 ≤ ‖1 - r‖ ^ 2 := pow_le_pow_left₀ hpos.le h1r 2
        have hden0 : 0 < ‖1 - r‖ ^ 2 := lt_of_lt_of_le (by positivity) hden
        rw [div_le_div_iff₀ hden0 (by positivity), one_mul]
        nlinarith [norm_nonneg r]
      linarith
  have htail : ‖∑' p : ℕ+ × ℕ+, wpTail N a₁ a₂ p τ‖ ≤ T :=
    tsum_of_norm_bounded hT fun p ↦ (norm_wpTail_le ha₁ a₂ p (by linarith)).trans (by gcongr)
  unfold wpNormSeries
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  linarith

theorem isBoundedAtImInfty_wpNorm {N a₁ a₂ : ℕ} (ha₁ : a₁ < N) (ha₂ : a₂ < N)
    (h0 : a₁ ≠ 0 ∨ a₂ ≠ 0) : IsBoundedAtImInfty (wpNorm N a₁ a₂) := by
  obtain ⟨M, hM⟩ := norm_wpNormSeries_le ha₁ a₂
  rw [isBoundedAtImInfty_iff]
  exact ⟨M, 1, fun τ hτ ↦ by rw [wpNorm_eq ha₁ ha₂ h0]; exact hM τ hτ⟩

lemma le_mul_sub_of_lt {N a₁ : ℕ} (ha₁ : a₁ < N) (c : ℕ+) : (c : ℕ) ≤ (c : ℕ) * N - a₁ := by
  have h1 : (c : ℕ) * (a₁ + 1) ≤ (c : ℕ) * N := Nat.mul_le_mul_left _ ha₁
  have h2 : a₁ ≤ (c : ℕ) * a₁ := Nat.le_mul_of_pos_left _ c.pos
  rw [mul_add, mul_one] at h1
  omega

lemma le_wpMonExp_tail {N a₁ : ℕ} (ha₁ : a₁ < N) (p : ℕ+ × ℕ+) (i : Fin 3) :
    (p.1 : ℕ) ≤ wpMonExp N a₁ (Sum.inr (Sum.inr (p, i))) ∧
      (p.2 : ℕ) ≤ wpMonExp N a₁ (Sum.inr (Sum.inr (p, i))) := by
  have hc := le_mul_sub_of_lt ha₁ p.1
  have hm : 1 ≤ (p.2 : ℕ) := p.2.pos
  have hc1 : 1 ≤ (p.1 : ℕ) := p.1.pos
  have key : ∀ A : ℕ, (p.1 : ℕ) ≤ A → (p.1 : ℕ) ≤ A * (p.2 : ℕ) ∧ (p.2 : ℕ) ≤ A * (p.2 : ℕ) :=
    fun A hA ↦ ⟨hA.trans (Nat.le_mul_of_pos_right _ p.2.pos),
      Nat.le_mul_of_pos_left _ (lt_of_lt_of_le p.1.pos hA)⟩
  have hN : 0 < N := by omega
  fin_cases i
  · exact key _ (le_add_right (Nat.le_mul_of_pos_right _ hN))
  · exact key _ hc
  · exact key _ (Nat.le_mul_of_pos_right _ hN)

lemma finite_wpMonExp_fiber {N a₁ : ℕ} (ha₁ : a₁ < N) (n : ℕ) :
    (wpMonExp N a₁ ⁻¹' {n}).Finite := by
  classical
  let φ : Unit ⊕ Fin (n + 1) ⊕ ((Fin (n + 1) × Fin (n + 1)) × Fin 3) → WpIdx :=
    Sum.map id (Sum.map (fun k ↦ Nat.toPNat' k)
      (Prod.map (Prod.map (fun k ↦ Nat.toPNat' k) (fun k ↦ Nat.toPNat' k)) id))
  refine (Set.finite_range φ).subset ?_
  rintro (u | m | ⟨⟨c, m⟩, i⟩) hi <;>
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hi
  · exact ⟨Sum.inl u, rfl⟩
  · have hm : (m : ℕ) ≤ n := by
      simp only [wpMonExp] at hi
      split_ifs at hi with h
      · omega
      · have : 1 ≤ a₁ := Nat.pos_of_ne_zero h
        nlinarith
    refine ⟨Sum.inr (Sum.inl ⟨m, by omega⟩), ?_⟩
    simp [φ, PNat.coe_toPNat']
  · obtain ⟨hc, hm⟩ := le_wpMonExp_tail ha₁ (c, m) i
    dsimp only at hc hm
    rw [hi] at hc hm
    refine ⟨Sum.inr (Sum.inr ((⟨c, Nat.lt_succ_of_le hc⟩, ⟨m, Nat.lt_succ_of_le hm⟩), i)), ?_⟩
    simp [φ, PNat.coe_toPNat']

theorem wpQCoeff_mem_kN {N a₁ : ℕ} (ha₁ : a₁ < N) (a₂ n : ℕ) : wpQCoeff N a₁ a₂ n ∈ kN N := by
  have := (finite_wpMonExp_fiber ha₁ n).to_subtype
  haveI := Fintype.ofFinite (wpMonExp N a₁ ⁻¹' {n})
  rw [wpQCoeff, tsum_fintype]
  exact sum_mem fun i _ ↦ wpMonCoeff_mem_kN N a₁ a₂ i

lemma summable_comp_fst_fin {β : Type*} {g : β → ℝ} (hg0 : ∀ b, 0 ≤ g b) (hg : Summable g)
    (k : ℕ) : Summable fun x : β × Fin k ↦ g x.1 := by
  classical
  refine summable_of_sum_le (fun x ↦ hg0 x.1) (c := k * ∑' b, g b) fun u ↦ ?_
  calc ∑ x ∈ u, g x.1 ≤ ∑ x ∈ (u.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin k)), g x.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx ↦ Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_univ _⟩)
          (fun _ _ _ ↦ hg0 _)
    _ = ∑ b ∈ u.image Prod.fst, (k : ℝ) * g b := by
        rw [Finset.sum_product]
        simp
    _ = k * ∑ b ∈ u.image Prod.fst, g b := (Finset.mul_sum _ _ _).symm
    _ ≤ k * ∑' b, g b := by
        gcongr
        exact hg.sum_le_tsum _ fun b _ ↦ hg0 b

theorem hasSum_wpMon {N a₁ a₂ : ℕ} (ha₁ : a₁ < N) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun i : WpIdx ↦ wpMonCoeff N a₁ a₂ i * qN N τ ^ wpMonExp N a₁ i)
      (wpNormSeries N a₁ a₂ τ) := by
  have hN : 0 < N := by omega
  set q : ℂ := qN N τ with hqdef
  have hq : ‖q‖ < 1 := norm_qN_lt_one hN hτ
  set G : WpIdx → ℂ := fun i ↦ wpMonCoeff N a₁ a₂ i * q ^ wpMonExp N a₁ i with hG
  set r : ℂ := zetaN N ^ a₂ * q ^ a₁ with hr

  have h1 : HasSum (G ∘ Sum.inl)
      (1 / 12 + if a₁ = 0 then zetaN N ^ a₂ / (1 - zetaN N ^ a₂) ^ 2 else 0) := by
    have := hasSum_fintype (G ∘ Sum.inl)
    simpa [hG, wpMonCoeff, wpMonExp] using this

  have h2 : HasSum (G ∘ Sum.inr ∘ Sum.inl) (if a₁ = 0 then 0 else r / (1 - r) ^ 2) := by
    by_cases ha : a₁ = 0
    · simp only [ha, ite_true]
      convert hasSum_zero with m
      simp [hG, wpMonCoeff, ha]
    · simp only [ha, ite_false]
      have hr1 : ‖r‖ < 1 := by
        rw [hr, norm_mul, norm_pow, norm_zetaN, one_pow, one_mul, norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hq ha
      have hgeo := hasSum_coe_mul_geometric_of_norm_lt_one hr1
      have hs : Summable fun m : ℕ+ ↦ ((m : ℕ) : ℂ) * r ^ (m : ℕ) :=
        summable_pnat_iff_summable_nat.mpr hgeo.summable
      have h2' : HasSum (fun m : ℕ+ ↦ ((m : ℕ) : ℂ) * r ^ (m : ℕ)) (r / (1 - r) ^ 2) := by
        rw [hs.hasSum_iff, ← hgeo.tsum_eq, ← tsum_zero_pnat_eq_tsum_nat hgeo.summable]
        simp
      refine h2'.congr_fun fun m ↦ ?_
      simp only [hG, Function.comp_apply, wpMonCoeff, wpMonExp, ha, ite_false, hr]
      rw [mul_pow, ← pow_mul, ← pow_mul]
      ring

  have hmaj := summable_comp_fst_fin (fun p ↦ by positivity)
    (summable_wpTail_majorant (norm_nonneg q) hq) 3
  have hq1 : ‖q‖ ≤ 1 := hq.le
  have hbound : ∀ x : (ℕ+ × ℕ+) × Fin 3, ‖(G ∘ Sum.inr ∘ Sum.inr) x‖ ≤
      4 * ((x.1.2 : ℕ) * ‖q‖ ^ ((x.1.1 : ℕ) * (x.1.2 : ℕ))) := by
    rintro ⟨⟨c, m⟩, i⟩
    obtain ⟨hc, hm⟩ := le_wpMonExp_tail ha₁ (c, m) i
    have hcm : (c : ℕ) * (m : ℕ) ≤ wpMonExp N a₁ (Sum.inr (Sum.inr ((c, m), i))) := by
      fin_cases i
      · exact Nat.mul_le_mul_right _ (le_add_right (Nat.le_mul_of_pos_right _ hN))
      · exact Nat.mul_le_mul_right _ (le_mul_sub_of_lt ha₁ c)
      · exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hN)
    have hpow : ‖q‖ ^ wpMonExp N a₁ (Sum.inr (Sum.inr ((c, m), i))) ≤ ‖q‖ ^ ((c : ℕ) * (m : ℕ)) :=
      pow_le_pow_of_le_one (norm_nonneg _) hq1 hcm
    have hz : ‖zetaN N‖ = 1 := norm_zetaN N
    have hcoef : ‖wpMonCoeff N a₁ a₂ (Sum.inr (Sum.inr ((c, m), i)))‖ ≤ 2 * (m : ℕ) := by
      fin_cases i <;> simp [wpMonCoeff, hz]
    simp only [Function.comp_apply, hG, norm_mul, norm_pow]
    have hm0 : (0 : ℝ) ≤ (m : ℕ) := by positivity
    calc ‖wpMonCoeff N a₁ a₂ (Sum.inr (Sum.inr ((c, m), i)))‖ *
          ‖q‖ ^ wpMonExp N a₁ (Sum.inr (Sum.inr ((c, m), i)))
        ≤ (2 * (m : ℕ)) * ‖q‖ ^ ((c : ℕ) * (m : ℕ)) := by gcongr
      _ ≤ 4 * ((m : ℕ) * ‖q‖ ^ ((c : ℕ) * (m : ℕ))) := by nlinarith [pow_nonneg (norm_nonneg q) ((c : ℕ) * (m : ℕ))]
  have hs3 : Summable (G ∘ Sum.inr ∘ Sum.inr) := Summable.of_norm_bounded hmaj hbound
  have h3 : HasSum (G ∘ Sum.inr ∘ Sum.inr) (∑' p : ℕ+ × ℕ+, wpTail N a₁ a₂ p τ) := by
    rw [hs3.hasSum_iff, hs3.tsum_prod]
    refine tsum_congr fun p ↦ ?_
    rw [tsum_fintype, Fin.sum_univ_three]
    simp only [Function.comp_apply, hG, wpMonCoeff, wpMonExp, wpTail, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hqdef]
    ring
  have hall := h1.sum (h2.sum h3)
  have heq : (1 / 12 + if a₁ = 0 then zetaN N ^ a₂ / (1 - zetaN N ^ a₂) ^ 2 else 0) +
      ((if a₁ = 0 then 0 else r / (1 - r) ^ 2) + ∑' p : ℕ+ × ℕ+, wpTail N a₁ a₂ p τ) =
      wpNormSeries N a₁ a₂ τ := by
    by_cases ha : a₁ = 0
    · subst ha
      rw [ite_eq_left rfl, ite_eq_left rfl]
      unfold wpNormSeries
      rw [← hqdef, pow_zero, mul_one]
      ring
    · rw [ite_eq_right ha, ite_eq_right ha]
      unfold wpNormSeries
      rw [← hqdef, ← hr]
      ring
  rw [← heq]
  exact hall

theorem hasSum_wpQCoeff {N a₁ a₂ : ℕ} (ha₁ : a₁ < N) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n ↦ wpQCoeff N a₁ a₂ n * qN N τ ^ n) (wpNormSeries N a₁ a₂ τ) := by
  refine ((hasSum_wpMon (a₂ := a₂) ha₁ hτ).tsum_fiberwise (wpMonExp N a₁)).congr_fun fun n ↦ ?_
  rw [wpQCoeff, ← tsum_mul_right]
  exact tsum_congr fun i ↦ by rw [show wpMonExp N a₁ i = n from i.2]

theorem qExpansion_wpNorm_coeff {N a₁ a₂ : ℕ} (ha₁ : a₁ < N) (ha₂ : a₂ < N)
    (h0 : a₁ ≠ 0 ∨ a₂ ≠ 0) (n : ℕ) :
    (qExpansion N (wpNorm N a₁ a₂)).coeff n = wpQCoeff N a₁ a₂ n := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let f' : C(ℍ, ℂ) := ⟨wpNorm N a₁ a₂, (mdifferentiable_wpNorm ha₁ ha₂ h0).continuous⟩
  have hfan : AnalyticAt ℂ (cuspFunction N f') 0 :=
    analyticAt_cuspFunction_zero hN (periodic_wpNorm ha₁ ha₂ h0)
      (mdifferentiable_wpNorm ha₁ ha₂ h0) (isBoundedAtImInfty_wpNorm ha₁ ha₂ h0)
  have hf : ∀ τ : ℍ, HasSum (fun m ↦ wpQCoeff N a₁ a₂ m • Function.Periodic.qParam N τ ^ m)
      (f' τ) := by
    intro τ
    have h := hasSum_wpQCoeff (a₂ := a₂) ha₁ (τ := (τ : ℂ)) τ.im_pos
    rw [← wpNorm_eq ha₁ ha₂ h0] at h
    refine h.congr_fun fun m ↦ ?_
    simp only [smul_eq_mul, Function.Periodic.qParam, qN, Complex.ofReal_natCast]
  exact (qExpansion_coeff_unique f' hN hfan hf n).symm

theorem qExpansion_wpNorm_coeff_mem_kN {N a₁ a₂ : ℕ} (ha₁ : a₁ < N) (ha₂ : a₂ < N)
    (h0 : a₁ ≠ 0 ∨ a₂ ≠ 0) (n : ℕ) :
    (qExpansion N (wpNorm N a₁ a₂)).coeff n ∈ kN N := by
  rw [qExpansion_wpNorm_coeff ha₁ ha₂ h0]
  exact wpQCoeff_mem_kN ha₁ a₂ n

theorem hasSum_qExpansion_wpNorm {N a₁ a₂ : ℕ} (ha₁ : a₁ < N) (ha₂ : a₂ < N)
    (h0 : a₁ ≠ 0 ∨ a₂ ≠ 0) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (qExpansion N (wpNorm N a₁ a₂)).coeff m •
      Function.Periodic.qParam N τ ^ m) (wpNorm N a₁ a₂ τ) :=
  hasSum_qExpansion (by exact_mod_cast (show 0 < N by omega)) (periodic_wpNorm ha₁ ha₂ h0)
    (mdifferentiable_wpNorm ha₁ ha₂ h0) (isBoundedAtImInfty_wpNorm ha₁ ha₂ h0) τ

end ModularCurve.TateXBridge

namespace ModularCurve.TateXBridge

section PairReindex

/-- The positive naturals `≤ n`, as a Finset of `ℕ+`. -/
def pnatLE (n : ℕ) : Finset ℕ+ :=
  (Finset.univ : Finset (Fin n)).image
    (fun k => (⟨k.1 + 1, Nat.succ_pos k.1⟩ : ℕ+))

lemma mem_pnatLE {n : ℕ} {m : ℕ+} : m ∈ pnatLE n ↔ (m : ℕ) ≤ n := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨k, -, hk⟩
    have hk' : (k.1 : ℕ) + 1 = (m : ℕ) := by
      simpa using congrArg (fun x : ℕ+ => (x : ℕ)) hk
    have hkn : (k.1 : ℕ) < n := k.2
    omega
  · intro h
    have hm : 0 < (m : ℕ) := m.2
    refine Finset.mem_image.mpr ⟨⟨(m : ℕ) - 1, ?_⟩, Finset.mem_univ _, ?_⟩
    · omega
    · apply PNat.coe_injective
      simp only [PNat.mk_coe]
      omega

lemma tsum_pnat_eq_sum_le (n : ℕ) (f : ℕ+ → ℂ) (hf : ∀ m : ℕ+, n < (m : ℕ) → f m = 0) :
    (∑' m : ℕ+, f m) = ∑ m ∈ pnatLE n, f m := by
  rw [tsum_eq_sum (s := pnatLE n)]
  intro m hm
  exact hf m (by
    by_contra hle
    exact hm (mem_pnatLE.mpr (le_of_not_gt hle)))

lemma tsum_pnat_pnat_eq_sum_le (n : ℕ) (f : ℕ+ × ℕ+ → ℂ)
    (hf : ∀ c m : ℕ+, n < (c : ℕ) ∨ n < (m : ℕ) → f (c, m) = 0) :
    (∑' c : ℕ+, ∑' m : ℕ+, f (c, m)) =
      ∑ c ∈ pnatLE n, ∑ m ∈ pnatLE n, f (c, m) := by
  rw [tsum_pnat_eq_sum_le n (fun c => ∑' m : ℕ+, f (c, m)) ?_]
  · refine Finset.sum_congr rfl fun c hc => ?_
    rw [tsum_pnat_eq_sum_le n (fun m => f (c, m)) ?_]
    intro m hm
    exact hf c m (Or.inr hm)
  · intro c hc
    rw [tsum_eq_sum (s := ∅)]
    · simp
    · intro m hm
      exact hf c m (Or.inl hc)

/-- Reindex a double sum over `ℕ+ × ℕ+` by the product `c * m` to a sum over
divisors. -/
lemma sum_pairs_eq_sum_divisors (n : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (f : ℕ → ℂ) (hP : ∀ N e, P N e → e ≤ N → N ≤ n) :
    (∑ c ∈ pnatLE n, ∑ m ∈ pnatLE n, if P ((c : ℕ) * (m : ℕ)) (m : ℕ) then f (m : ℕ) else 0)
      = ∑ N ∈ Finset.range (n + 1), ∑ e ∈ N.divisors, if P N e then f e else 0 := by
  classical
  let S : Finset ℕ+ := pnatLE n
  let Str : Finset (ℕ+ × ℕ+) :=
    (S.product S).filter (fun p => P ((p.1 : ℕ) * (p.2 : ℕ)) (p.2 : ℕ))
  let Ttr : Finset (Σ N : ℕ, ℕ) :=
    ((Finset.range (n + 1)).sigma (fun N => N.divisors)).filter (fun y => P y.1 y.2)
  let g : ℕ+ × ℕ+ → ℂ := fun p =>
    if P ((p.1 : ℕ) * (p.2 : ℕ)) (p.2 : ℕ) then f (p.2 : ℕ) else 0
  have h1 : (∑ c ∈ pnatLE n, ∑ m ∈ pnatLE n,
      if P ((c : ℕ) * (m : ℕ)) (m : ℕ) then f (m : ℕ) else 0)
      = ∑ p ∈ Str, f (p.2 : ℕ) := by
    change (∑ c ∈ pnatLE n, ∑ m ∈ pnatLE n, g (c, m)) = ∑ p ∈ Str, f p.2
    rw [← Finset.sum_product]
    dsimp only [Str, S, g]
    rw [Finset.sum_filter]
    rfl
  have h2 : (∑ N ∈ Finset.range (n + 1), ∑ e ∈ N.divisors, if P N e then f e else 0)
      = ∑ y ∈ Ttr, f y.2 := by
    let h : (Σ N : ℕ, ℕ) → ℂ := fun y =>
      if P y.1 y.2 then f y.2 else 0
    have hsym : (∑ y ∈ (Finset.range (n + 1)).sigma (fun N => N.divisors), h y)
        = ∑ N ∈ Finset.range (n + 1), ∑ e ∈ N.divisors,
            (if P N e then f e else 0) := by
      rw [Finset.sum_sigma]
    rw [← hsym]
    dsimp only [Ttr, h]
    rw [Finset.sum_filter]
  rw [h1, h2]
  refine Finset.sum_bij'
    (fun p _ => (⟨(p.1 : ℕ) * (p.2 : ℕ), (p.2 : ℕ)⟩ : Σ N : ℕ, ℕ))
    (fun y _ => (Nat.toPNat' (y.1 / y.2), Nat.toPNat' y.2))
    ?_ ?_ ?_ ?_ ?_
  · -- source -> target membership
    intro p hp
    obtain ⟨c, m⟩ := p
    rw [Finset.mem_filter] at hp
    obtain ⟨hprod, hPcm⟩ := hp
    change (c, m) ∈ S ×ˢ S at hprod
    rw [Finset.mem_product] at hprod
    obtain ⟨hc, hm⟩ := hprod
    have hc' := mem_pnatLE.mp hc
    have hm' := mem_pnatLE.mp hm
    have hNpos : 0 < (c : ℕ) * (m : ℕ) := Nat.mul_pos c.2 m.2
    have hmleN : (m : ℕ) ≤ (c : ℕ) * (m : ℕ) := Nat.le_mul_of_pos_left (m : ℕ) c.2
    have hNle : (c : ℕ) * (m : ℕ) ≤ n := hP _ _ hPcm hmleN
    have hdiv : (m : ℕ) ∈ ((c : ℕ) * (m : ℕ)).divisors :=
      Nat.mem_divisors.mpr ⟨⟨(c : ℕ), mul_comm _ _⟩, hNpos.ne'⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hNle), hdiv⟩, hPcm⟩
  · -- target -> source membership
    intro y hy
    obtain ⟨N, e⟩ := y
    rw [Finset.mem_filter] at hy
    obtain ⟨hT, hPNe⟩ := hy
    rw [Finset.mem_sigma] at hT
    obtain ⟨hNmem, hediv⟩ := hT
    have hNn : N ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hNmem)
    have hN1 : 0 < N := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hediv)
    have hepos : 0 < e := Nat.pos_of_mem_divisors hediv
    have hedvd : e ∣ N := Nat.dvd_of_mem_divisors hediv
    have hcpos : 0 < N / e := Nat.div_pos (Nat.le_of_dvd hN1 hedvd) hepos
    have hcle : N / e ≤ n := le_trans (Nat.div_le_self N e) hNn
    have hele : e ≤ n := le_trans (Nat.le_of_dvd hN1 hedvd) hNn
    have hmul : N / e * e = N := Nat.div_mul_cancel hedvd
    have h1' : (Nat.toPNat' (N / e) : ℕ+) = ⟨N / e, hcpos⟩ := by
      apply PNat.coe_injective
      change (Nat.toPNat' (N / e) : ℕ) = N / e
      rw [Nat.toPNat'_coe]
      exact ite_eq_left hcpos
    have h2' : (Nat.toPNat' e : ℕ+) = ⟨e, hepos⟩ := by
      apply PNat.coe_injective
      change (Nat.toPNat' e : ℕ) = e
      rw [Nat.toPNat'_coe]
      exact ite_eq_left hepos
    have hPcm : P ((Nat.toPNat' (N / e) : ℕ+) * (Nat.toPNat' e : ℕ+)) (Nat.toPNat' e) := by
      rw [h1', h2']
      simpa [hmul] using hPNe
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨mem_pnatLE.mpr (by simpa [h1'] using hcle),
        mem_pnatLE.mpr (by simpa [h2'] using hele)⟩, hPcm⟩
  · -- left inverse
    intro p hp
    obtain ⟨c, m⟩ := p
    have hmul : (c : ℕ) * (m : ℕ) / (m : ℕ) = (c : ℕ) := Nat.mul_div_cancel _ m.2
    have h1 : Nat.toPNat' ((c : ℕ) * (m : ℕ) / (m : ℕ)) = c := by
      apply PNat.coe_injective
      rw [Nat.toPNat'_coe, hmul]
      exact ite_eq_left c.2
    have h2 : Nat.toPNat' (m : ℕ) = m := by
      apply PNat.coe_injective
      rw [Nat.toPNat'_coe]
      exact ite_eq_left m.2
    exact Prod.ext h1 h2
  · -- right inverse
    intro y hy
    obtain ⟨N, e⟩ := y
    rw [Finset.mem_filter] at hy
    obtain ⟨hT, hPNe⟩ := hy
    rw [Finset.mem_sigma] at hT
    obtain ⟨hNmem, hediv⟩ := hT
    have hNn : N ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hNmem)
    have hN1 : 0 < N := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hediv)
    have hepos : 0 < e := Nat.pos_of_mem_divisors hediv
    have hedvd : e ∣ N := Nat.dvd_of_mem_divisors hediv
    have h1 : ((Nat.toPNat' (N / e) : ℕ+) : ℕ) = N / e := by
      rw [Nat.toPNat'_coe]; exact ite_eq_left (Nat.div_pos (Nat.le_of_dvd hN1 hedvd) hepos)
    have h2 : ((Nat.toPNat' e : ℕ+) : ℕ) = e := by
      rw [Nat.toPNat'_coe]; exact ite_eq_left hepos
    have hprod : ((Nat.toPNat' (N / e) : ℕ+) : ℕ) * ((Nat.toPNat' e : ℕ+) : ℕ) = N := by
      rw [h1, h2]; exact Nat.div_mul_cancel hedvd
    exact Sigma.ext (by simpa using hprod) (by simpa using h2)
  · -- summand equality
    intro p hp
    obtain ⟨c, m⟩ := p
    rfl



def zetaUnit (M : ℕ) : ℂˣ := Units.mk0 (zetaN M) (zetaN_ne_zero M)

@[simp] lemma zetaUnit_val (M : ℕ) : (zetaUnit M : ℂ) = zetaN M := rfl

lemma norm_zetaUnit (M : ℕ) : ‖(zetaUnit M : ℂ)‖ = 1 := norm_zetaN M

@[simp] lemma zetaUnit_pow_val (M a : ℕ) : ((zetaUnit M ^ a : ℂˣ) : ℂ) = zetaN M ^ a := by
  rw [Units.val_pow_eq_pow_val]
  rfl

/-- The geometric head `r/(1-r)^2` of `wpNormSeries`, expanded in powers of `qN`. -/
lemma hasSum_head (M j a : ℕ) [NeZero M] (hj : 0 < j) (τ : ℍ) :
    HasSum (fun n : ℕ =>
        if j ∣ n then ((n / j : ℕ) : ℂ) * (zetaN M ^ a) ^ (n / j) * (qN M τ) ^ n
        else 0)
      (((zetaN M ^ a) * (qN M τ) ^ j) /
        (1 - (zetaN M ^ a) * (qN M τ) ^ j) ^ 2) := by
  set Q : ℂ := qN M τ with hQ
  set c : ℂ := zetaN M ^ a with hc
  set r : ℂ := c * Q ^ j with hr
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hQnorm : ‖Q‖ < 1 := by
    rw [hQ]; exact norm_qN_lt_one hM τ.im_pos
  have hcnorm : ‖c‖ = 1 := by
    rw [hc, norm_pow, norm_zetaN, one_pow]
  have hr1 : ‖r‖ < 1 := by
    rw [hr, norm_mul, hcnorm, one_mul, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hQnorm hj.ne'
  have hgeo := hasSum_coe_mul_geometric_of_norm_lt_one hr1
  -- convert `hgeo` to a series over `ℕ` supported on multiples of `j`
  have hfib := hgeo.tsum_fiberwise (fun k : ℕ => j * k)
  have hsum_eq : (fun n : ℕ => ∑' k : (fun k : ℕ => j * k) ⁻¹' {n},
      ((k : ℕ) : ℂ) * r ^ (k : ℕ))
      = (fun n : ℕ => (if j ∣ n then
          ((n / j : ℕ) : ℂ) * c ^ (n / j) * Q ^ n else 0)) := by
    funext n
    by_cases hn : j ∣ n
    · obtain ⟨k, rfl⟩ := hn
      have hdiv : j * k / j = k := Nat.mul_div_cancel_left k hj
      -- the fiber is the singleton
      have hsub : (∑' k' : (fun k : ℕ => j * k) ⁻¹' {j * k},
          ((k' : ℕ) : ℂ) * r ^ (k' : ℕ)) = ((k : ℂ) * r ^ k) := by
        let k0 : (fun k : ℕ => j * k) ⁻¹' {j * k} := ⟨k, rfl⟩
        have huniq : ∀ k' : (fun k : ℕ => j * k) ⁻¹' {j * k}, k' = k0 := by
          intro k'
          apply Subtype.ext
          have hk' : j * (k' : ℕ) = j * k := k'.2
          exact Nat.eq_of_mul_eq_mul_left hj hk'
        rw [tsum_eq_single k0 (fun k' hk' => absurd (huniq k') hk')]
      rw [hsub, ite_eq_left ⟨k, rfl⟩, hdiv]
      rw [hr, mul_pow, pow_mul]
      ring
    · have hzero : ∀ k : (fun k : ℕ => j * k) ⁻¹' {n}, False := by
        intro k
        apply hn
        exact ⟨(k : ℕ), k.2.symm⟩
      have : (∑' k : (fun k : ℕ => j * k) ⁻¹' {n}, ((k : ℕ) : ℂ) * r ^ (k : ℕ)) = 0 := by
        rw [tsum_eq_sum (s := ∅)]
        · simp
        · intro k hk
          exact (hzero k).elim
      rw [this, ite_eq_right hn]
  have hfib' : HasSum (fun n : ℕ => if j ∣ n then
      ((n / j : ℕ) : ℂ) * (zetaN M ^ a) ^ (n / j) * (qN M τ) ^ n else 0)
      (r / (1 - r) ^ 2) := by
    simpa only [hsum_eq] using hfib
  simpa only [hr, hc, hQ] using hfib'



lemma coe_ToricFourier_W_eq (M : ℕ) [NeZero M] (t : ZMod M) (τ : ℍ) :
    (ModularCurve.ToricFourier.W M t : ℍ → ℂ) τ = 12 * wpNorm M 0 t.val τ := by
  have h := (PeriodPair.exists_gamma1_two_eq_weierstrassP_and_slash_and_qExpansion_coeff M).choose_spec.1
  have hh := h PeriodPair.periodPairOfTau (fun _ => ⟨rfl, rfl⟩) t τ
  simpa [ModularCurve.ToricFourier.W, wpNorm, wpTorsion, PeriodPair.periodPairOfTau,
    mul_assoc] using hh

lemma zetaN_pow_self_eq_one (M : ℕ) [NeZero M] : zetaN M ^ M = 1 :=
  (Complex.isPrimitiveRoot_exp M (NeZero.ne M)).pow_eq_one

lemma qN_add_one (M : ℕ) [NeZero M] (τ : ℂ) :
    qN M (τ + 1) = qN M τ * zetaN M := by
  rw [qN, qN, zetaN, mul_add, add_div, Complex.exp_add]
  congr 1
  ring_nf

lemma wpTail_add_one (M a : ℕ) [NeZero M] (p : ℕ+ × ℕ+) (τ : ℂ) :
    wpTail M 0 a p (τ + 1) = wpTail M 0 a p τ := by
  have hq := qN_add_one M τ
  have hζ := zetaN_pow_self_eq_one M
  simp only [wpTail, hq, add_zero, Nat.sub_zero]
  rw [mul_pow]
  have h1 : (zetaN M) ^ ((p.1 : ℕ) * M * (p.2 : ℕ)) = 1 := by
    rw [show (p.1 : ℕ) * M * (p.2 : ℕ) = M * ((p.1 : ℕ) * (p.2 : ℕ)) by ring,
      pow_mul, hζ, one_pow]
  rw [h1]
  ring

lemma wpNormSeries_add_one (M a : ℕ) [NeZero M] (τ : ℂ) :
    wpNormSeries M 0 a (τ + 1) = wpNormSeries M 0 a τ := by
  have hsum : (∑' p : ℕ+ × ℕ+, wpTail M 0 a p (τ + 1)) =
      ∑' p : ℕ+ × ℕ+, wpTail M 0 a p τ :=
    tsum_congr fun p => wpTail_add_one M a p τ
  unfold wpNormSeries
  rw [qN_add_one]
  simp only [pow_zero, mul_one]
  rw [hsum]

lemma periodic_wpNorm_zero_one (M a : ℕ) [NeZero M] (haM : a < M) (ha0 : a ≠ 0) :
    Function.Periodic (wpNorm M 0 a ∘ ofComplex) 1 := by
  intro τ
  have hh0 : (0 : ℕ) ≠ 0 ∨ a ≠ 0 := Or.inr ha0
  simp only [Function.comp_apply]
  rcases le_or_gt τ.im 0 with hτ | hτ
  · rw [ofComplex_apply_eq_of_im_nonpos (by simpa using hτ) hτ]
  · have hτ' : 0 < (τ + 1).im := by simpa using hτ
    have h1 : wpNorm M 0 a ⟨τ + 1, hτ'⟩ = wpNormSeries M 0 a (τ + 1) :=
      wpNorm_eq (by omega) haM hh0 ⟨τ + 1, hτ'⟩
    have h2 : wpNorm M 0 a ⟨τ, hτ⟩ = wpNormSeries M 0 a τ :=
      wpNorm_eq (by omega) haM hh0 ⟨τ, hτ⟩
    rw [ofComplex_apply_of_im_pos hτ', ofComplex_apply_of_im_pos hτ, h1, h2]
    exact wpNormSeries_add_one M a τ


lemma ToricFourier_psi_eq (M a : ℕ) [NeZero M] (haM : a < M) :
    ModularCurve.ToricFourier.ψ (ModularCurve.ToricFourier.hμ M) (a : ZMod M) =
      zetaN M ^ a := by
  rw [ModularCurve.ToricFourier.ψ_apply]
  simp [ModularCurve.ToricFourier.μ, zetaN, ZMod.val_natCast, Nat.mod_eq_of_lt haM]

/-- The level-one toric `x`-bridge: the `q`-expansion of `wpNorm M 0 a` at width `1`
is `1/12` plus the power series `xS (ζ^a)` of the toric point `toricPoint ℂ 1 (ζ^a)`. -/
theorem qExpansion_one_wpNorm_zero
    (M a : ℕ) [NeZero M] (haM : a < M) (ha0 : a ≠ 0) :
    qExpansion (1 : ℝ) (wpNorm M 0 a) =
      PowerSeries.C (1 / 12 : ℂ) +
        ModularCurve.ToricFourier.xS (zetaN M ^ a) := by
  classical
  let t : ZMod M := (a : ZMod M)
  have htval : t.val = a := by
    simp [t, ZMod.val_natCast, Nat.mod_eq_of_lt haM]
  have ht : t ≠ 0 := by
    intro h
    apply ha0
    have := congrArg ZMod.val h
    simpa [t, ZMod.val_natCast, Nat.mod_eq_of_lt haM] using this
  have hpos : (0 : ℝ) < 1 := one_pos
  have hh0 : (0 : ℕ) ≠ 0 ∨ a ≠ 0 := Or.inr ha0
  let f' : C(ℍ, ℂ) := ⟨wpNorm M 0 a, (mdifferentiable_wpNorm (by omega) haM hh0).continuous⟩
  have hfan : AnalyticAt ℂ (cuspFunction (1 : ℝ) f') 0 :=
    analyticAt_cuspFunction_zero hpos (periodic_wpNorm_zero_one M a haM ha0)
      (mdifferentiable_wpNorm (by omega) haM hh0) (isBoundedAtImInfty_wpNorm (by omega) haM hh0)
  have hcoeff : ∀ n : ℕ,
      (qExpansion 1 (ModularCurve.ToricFourier.W M t)).coeff n / 12 =
        (qExpansion (1 : ℝ) (wpNorm M 0 a)).coeff n := by
    intro n
    let c : ℕ → ℂ := fun n =>
      (qExpansion 1 (ModularCurve.ToricFourier.W M t)).coeff n / 12
    have hf : ∀ τ : ℍ, HasSum
        (fun m : ℕ => c m • Function.Periodic.qParam (1 : ℝ) τ ^ m) (f' τ) := by
      intro τ
      have hW := ModularForm.hasSum_qExpansion
        (ModularCurve.ToricFourier.W M t) one_pos (WPGamma1.one_mem_strictPeriods M) τ
      -- divide by 12 and rewrite the value W τ = 12 * wpNorm τ
      have hdiv := hW.div_const (12 : ℂ)
      have hWval : (ModularCurve.ToricFourier.W M t : ℍ → ℂ) τ =
          12 * wpNorm M 0 a τ := by
        rw [coe_ToricFourier_W_eq M t τ, htval]
      have htarget : (ModularCurve.ToricFourier.W M t : ℍ → ℂ) τ / 12 =
          f' τ := by
        change (ModularCurve.ToricFourier.W M t : ℍ → ℂ) τ / 12 = wpNorm M 0 a τ
        rw [hWval, mul_div_cancel_left₀ _ (by norm_num : (12 : ℂ) ≠ 0)]
      rw [htarget] at hdiv
      refine hdiv.congr_fun fun m => ?_
      simp only [c, smul_eq_mul, div_eq_mul_inv]
      ring
    have h := UpperHalfPlane.qExpansion_coeff_unique f' hpos hfan hf n
    simpa [c, f'] using h
  have hWq := ModularCurve.ToricFourier.qExpansion_W M t ht
  have hψ := ToricFourier_psi_eq M a haM
  ext n
  rw [← hcoeff n]
  have hWcoeff : (qExpansion 1 (ModularCurve.ToricFourier.W M t)).coeff n =
      (ModularCurve.ToricFourier.wS (zetaN M ^ a)).coeff n := by
    rw [hWq, hψ]
  rw [hWcoeff, ModularCurve.ToricFourier.wS_eq]
  by_cases hn : n = 0
  · subst hn
    simp [ModularCurve.ToricFourier.xS]
    field_simp
  · simp [hn, PowerSeries.coeff_C_of_ne_zero hn, ModularCurve.ToricFourier.xS,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]

/-- Level-`M` toric `x`-bridge: `qExpansion M (wpNorm M 0 a)` is `1/12` plus the
scaled toric series (supported at multiples of `M`). -/
theorem qExpansion_wpNorm_eq_toric_series
    (M a : ℕ) [NeZero M] (haM : a < M) (ha0 : a ≠ 0) :
    qExpansion (M : ℝ) (wpNorm M 0 a) =
      PowerSeries.C (1 / 12 : ℂ) +
        PowerSeries.mk (fun n => if M ∣ n then
          ModularCurve.ToricFourier.xcoef (zetaN M ^ a) (n / M) else 0) := by
  have hh0 : (0 : ℕ) ≠ 0 ∨ a ≠ 0 := Or.inr ha0
  have hwidth := UpperHalfPlaneAux.qExpansion_coeff_width_fn (wpNorm M 0 a)
    (NeZero.ne M) (periodic_wpNorm_zero_one M a haM ha0)
    (mdifferentiable_wpNorm (by omega) haM hh0) (isBoundedAtImInfty_wpNorm (by omega) haM hh0)
  have h1 := qExpansion_one_wpNorm_zero M a haM ha0
  ext n
  rw [hwidth n]
  by_cases hdvd : M ∣ n
  · obtain ⟨q, rfl⟩ := hdvd
    rw [ite_eq_left ⟨q, rfl⟩, Nat.mul_div_cancel_left q (NeZero.pos M)]
    have hn := congrArg (fun P : PowerSeries ℂ => PowerSeries.coeff q P) h1
    rw [hn]
    by_cases hq : q = 0
    · subst hq
      simp [ModularCurve.ToricFourier.xS]
    · have hMq : M * q ≠ 0 := by
        exact mul_ne_zero (NeZero.ne M) hq
      simp [PowerSeries.coeff_C_of_ne_zero hq,
        PowerSeries.coeff_C_of_ne_zero hMq, ModularCurve.ToricFourier.xS,
        PowerSeries.coeff_mk, Nat.mul_div_cancel_left q (NeZero.pos M)]
  · rw [ite_eq_right hdvd]
    have hn0 : n ≠ 0 := by
      intro h
      exact hdvd (by rw [h]; exact dvd_zero M)
    simp [hdvd, PowerSeries.coeff_C_of_ne_zero hn0,
      PowerSeries.coeff_mk]

/-- Fiberwise sum of a branch of the Tate-curve `q`-expansion, rewritten as a
divisor sum times `Q^n`. -/
lemma fiber_sum_eq_divisor_coeff (n : ℕ) (Q : ℂ) (g : ℕ → ℂ)
    (E : ℕ+ × ℕ+ → ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (hE : ∀ p : ℕ+ × ℕ+, E p = n ↔ P ((p.1 : ℕ) * (p.2 : ℕ)) (p.2 : ℕ))
    (hP : ∀ N e, P N e → e ≤ N → N ≤ n) :
    (∑' p : E ⁻¹' {n}, g (p.1.2 : ℕ) * Q ^ (E p.1))
      = (∑ N ∈ Finset.range (n + 1), ∑ e ∈ N.divisors, if P N e then g e else 0) * Q ^ n := by
  have hfib : ∀ p : E ⁻¹' {n}, E p.1 = n := fun p => p.2
  have hQ : (∑' p : E ⁻¹' {n}, g (p.1.2 : ℕ) * Q ^ (E p.1))
      = (∑' p : E ⁻¹' {n}, g (p.1.2 : ℕ)) * Q ^ n := by
    rw [← tsum_mul_right]
    exact tsum_congr fun p => by rw [hfib p]
  rw [hQ]
  congr 1
  have hind : (∑' p : E ⁻¹' {n}, g (p.1.2 : ℕ))
      = ∑' p : ℕ+ × ℕ+, (if E p = n then g (p.2 : ℕ) else 0) := by
    rw [tsum_subtype (E ⁻¹' {n}) (fun p : ℕ+ × ℕ+ => g (p.2 : ℕ))]
    refine tsum_congr fun p => ?_
    by_cases h : E p = n <;> simp [Set.indicator, h]
  rw [hind]
  have hzero : ∀ p : ℕ+ × ℕ+, p ∉ pnatLE n ×ˢ pnatLE n →
      (if E p = n then g (p.2 : ℕ) else 0) = 0 := by
    intro p hp
    by_cases h : E p = n
    · exfalso; apply hp
      rw [Finset.mem_product]
      have hP' : P ((p.1 : ℕ) * (p.2 : ℕ)) (p.2 : ℕ) := (hE p).mp h
      have hmle : (p.2 : ℕ) ≤ (p.1 : ℕ) * (p.2 : ℕ) :=
        Nat.le_mul_of_pos_left (p.2 : ℕ) p.1.2
      have hle := hP _ _ hP' hmle
      have hc : (p.1 : ℕ) ≤ n := le_trans (Nat.le_mul_of_pos_right _ p.2.2) hle
      have hm : (p.2 : ℕ) ≤ n := le_trans (Nat.le_mul_of_pos_left _ p.1.2) hle
      exact ⟨mem_pnatLE.mpr hc, mem_pnatLE.mpr hm⟩
    · simp [h]
  rw [tsum_eq_sum (s := pnatLE n ×ˢ pnatLE n) hzero]
  rw [Finset.sum_product]
  have hpair : (∑ c ∈ pnatLE n, ∑ m ∈ pnatLE n,
      if E (c, m) = n then g (m : ℕ) else 0)
      = ∑ c ∈ pnatLE n, ∑ m ∈ pnatLE n,
          if P ((c : ℕ) * (m : ℕ)) (m : ℕ) then g (m : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun m hm => ?_
    have hiff := hE (c, m)
    by_cases h : E (c, m) = n
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hP => h (hiff.mpr hP))]
  rw [hpair, sum_pairs_eq_sum_divisors n P g hP]

end PairReindex


lemma zetaUnit_inv_pow_val (M a e : ℕ) :
    ((((zetaUnit M) ^ a)⁻¹ : ℂˣ) : ℂ) ^ e = (zetaN M)⁻¹ ^ (a * e) := by
  rw [Units.val_inv_eq_inv_val, zetaUnit_pow_val, ← inv_pow, ← pow_mul, inv_pow]

noncomputable def slotCoeff (M j a n : ℕ) : ℂ :=
  (if n = 0 then (1 / 12 : ℂ) else 0) +
    PowerSeries.coeff n
      (ModularCurve.slotSubst ℂ M (zetaUnit M ^ a) j ModularCurve.tateUnivX)

/-- The full `HasSum` expansion of `wpNorm M j a` with coefficients given by the
slot substitution `slotSubst ... tateUnivX` (plus `1/12`). -/
lemma wpNorm_hasSum_slotCoeff (M j a : ℕ) [NeZero M] (hj : 0 < j) (hjM : j < M) (haM : a < M) (τ : ℍ) :
    HasSum (fun n : ℕ => slotCoeff M j a n * (qN M τ) ^ n)
      (wpNorm M j a τ) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  set Q : ℂ := qN M τ with hQ
  set c : ℂ := zetaN M ^ a with hc
  have hcunit : c = (zetaUnit M ^ a : ℂ) := by
    rw [hc]
    exact (zetaUnit_pow_val M a).symm
  have hnorm : wpNorm M j a τ = wpNormSeries M j a τ :=
    wpNorm_eq hjM haM (Or.inl hj.ne') τ
  let g0 : ℕ → ℂ := fun e => ((e : ℕ) : ℂ) * c ^ e
  let g1 : ℕ → ℂ := fun e => ((e : ℕ) : ℂ) * (zetaN M)⁻¹ ^ (a * e)
  let g2 : ℕ → ℂ := fun e => -2 * ((e : ℕ) : ℂ)
  let E0 : ℕ+ × ℕ+ → ℕ := fun p => ((p.1 : ℕ) * M + j) * (p.2 : ℕ)
  let E1 : ℕ+ × ℕ+ → ℕ := fun p => ((p.1 : ℕ) * M - j) * (p.2 : ℕ)
  let E2 : ℕ+ × ℕ+ → ℕ := fun p => ((p.1 : ℕ) * M) * (p.2 : ℕ)
  let T0 : ℕ+ × ℕ+ → ℂ := fun p => g0 (p.2 : ℕ) * Q ^ E0 p
  let T1 : ℕ+ × ℕ+ → ℂ := fun p => g1 (p.2 : ℕ) * Q ^ E1 p
  let T2 : ℕ+ × ℕ+ → ℂ := fun p => g2 (p.2 : ℕ) * Q ^ E2 p
  have hwp : HasSum (fun i : WpIdx => wpMonCoeff M j a i * Q ^ wpMonExp M j i)
      (wpNormSeries M j a τ) := by
    simpa [Q] using hasSum_wpMon (N := M) (a₁ := j) (a₂ := a) hjM τ.im_pos
  have hsumm_all := hwp.summable
  have hsumm0 : Summable T0 := by
    have hinj : Function.Injective
        (fun p : ℕ+ × ℕ+ => (Sum.inr (Sum.inr (p, (0 : Fin 3))) : WpIdx)) := by
      intro p q h
      simpa using h
    have hcomp := hsumm_all.comp_injective hinj
    refine hcomp.congr fun p => ?_
    simp only [Function.comp_def, T0, g0, E0, wpMonCoeff, wpMonExp, Matrix.cons_val_zero, c]
    rw [pow_mul]
  have hsumm1 : Summable T1 := by
    have hinj : Function.Injective
        (fun p : ℕ+ × ℕ+ => (Sum.inr (Sum.inr (p, (1 : Fin 3))) : WpIdx)) := by
      intro p q h
      simpa using h
    have hcomp := hsumm_all.comp_injective hinj
    refine hcomp.congr fun p => ?_
    simp [T1, g1, E1, wpMonCoeff, wpMonExp]
  have hsumm2 : Summable T2 := by
    have hinj : Function.Injective
        (fun p : ℕ+ × ℕ+ => (Sum.inr (Sum.inr (p, (2 : Fin 3))) : WpIdx)) := by
      intro p q h
      simpa using h
    have hcomp := hsumm_all.comp_injective hinj
    refine hcomp.congr fun p => ?_
    simp only [Function.comp_def, T2, g2, E2, wpMonCoeff, wpMonExp, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  let C0 : ℕ → ℂ := fun n => ∑ N ∈ Finset.range (n + 1), ∑ e ∈ N.divisors,
    if n = M * N + j * e then g0 e else 0
  let C1 : ℕ → ℂ := fun n => ∑ N ∈ Finset.range (n + 1), ∑ e ∈ N.divisors,
    if n + j * e = M * N then g1 e else 0
  let C2 : ℕ → ℂ := fun n => ∑ N ∈ Finset.range (n + 1), ∑ e ∈ N.divisors,
    if n = M * N then g2 e else 0
  have h0C : HasSum (fun n : ℕ => C0 n * Q ^ n) (∑' p, T0 p) := by
    have hfib := hsumm0.hasSum.tsum_fiberwise E0
    refine hfib.congr_fun fun n => ?_
    have hE : ∀ p : ℕ+ × ℕ+, E0 p = n ↔
        (fun N e => n = M * N + j * e) ((p.1 : ℕ) * (p.2 : ℕ)) (p.2 : ℕ) := by
      intro p
      dsimp only [E0]
      constructor <;> intro h
      · rw [← h]; ring
      · rw [h]; ring
    have hP : ∀ N e, (n = M * N + j * e) → e ≤ N → N ≤ n := by
      intro N e hP he
      rw [hP]
      exact le_trans (Nat.le_mul_of_pos_left N hM) (Nat.le_add_right _ _)
    have h := fiber_sum_eq_divisor_coeff n Q g0 E0
      (fun N e => n = M * N + j * e) hE hP
    simpa only [T0, C0] using h.symm
  have h1C : HasSum (fun n : ℕ => C1 n * Q ^ n) (∑' p, T1 p) := by
    have hfib := hsumm1.hasSum.tsum_fiberwise E1
    refine hfib.congr_fun fun n => ?_
    have hE : ∀ p : ℕ+ × ℕ+, E1 p = n ↔
        (fun N e => n + j * e = M * N) ((p.1 : ℕ) * (p.2 : ℕ)) (p.2 : ℕ) := by
      intro p
      dsimp only [E1]
      have hjc : j ≤ (p.1 : ℕ) * M := by
        have h1 : j ≤ M := le_of_lt hjM
        have h2 : M ≤ (p.1 : ℕ) * M := by
          have := Nat.le_mul_of_pos_right M (show 0 < (p.1 : ℕ) from p.1.2)
          simpa [mul_comm] using this
        exact le_trans h1 h2
      have hjm : j * (p.2 : ℕ) ≤ (p.1 : ℕ) * M * (p.2 : ℕ) :=
        Nat.mul_le_mul_right _ hjc
      rw [Nat.sub_mul]
      have hN : M * ((p.1 : ℕ) * (p.2 : ℕ)) = (p.1 : ℕ) * M * (p.2 : ℕ) := by ring
      rw [hN]
      constructor
      · intro h
        rw [← h, Nat.sub_add_cancel hjm]
      · intro h
        rw [← h, Nat.add_sub_cancel_right]
    have hP : ∀ N e, (n + j * e = M * N) → e ≤ N → N ≤ n := by
      intro N e hP he
      have hje : j * e ≤ j * N := Nat.mul_le_mul_left j he
      have hsucc : (j + 1) * N ≤ M * N :=
        Nat.mul_le_mul_right N (Nat.succ_le_of_lt hjM)
      have hkey : N + j * e ≤ n + j * e := by
        calc N + j * e ≤ N + j * N := Nat.add_le_add_left hje N
          _ = (j + 1) * N := by ring
          _ ≤ M * N := hsucc
          _ = n + j * e := hP.symm
      exact Nat.le_of_add_le_add_right hkey
    have h := fiber_sum_eq_divisor_coeff n Q g1 E1
      (fun N e => n + j * e = M * N) hE hP
    simpa only [T1, C1] using h.symm
  have h2C : HasSum (fun n : ℕ => C2 n * Q ^ n) (∑' p, T2 p) := by
    have hfib := hsumm2.hasSum.tsum_fiberwise E2
    refine hfib.congr_fun fun n => ?_
    have hE : ∀ p : ℕ+ × ℕ+, E2 p = n ↔
        (fun N e => n = M * N) ((p.1 : ℕ) * (p.2 : ℕ)) (p.2 : ℕ) := by
      intro p
      dsimp only [E2]
      constructor <;> intro h
      · rw [← h]; ring
      · rw [h]; ring
    have hP : ∀ N e, (n = M * N) → e ≤ N → N ≤ n := by
      intro N e hP he
      rw [hP]
      exact Nat.le_mul_of_pos_left N hM
    have h := fiber_sum_eq_divisor_coeff n Q g2 E2
      (fun N e => n = M * N) hE hP
    simpa only [T2, C2] using h.symm
  -- head as a HasSum of `H n * Q^n`
  let H : ℕ → ℂ := fun n => if j ∣ n then ((n / j : ℕ) : ℂ) * c ^ (n / j) else 0
  have hhead : HasSum (fun n : ℕ => H n * Q ^ n)
      ((c * Q ^ j) / (1 - c * Q ^ j) ^ 2) := by
    have hh := hasSum_head M j a hj τ
    have hfun : (fun n : ℕ => H n * Q ^ n) =
        (fun n : ℕ => if j ∣ n then
          ((n / j : ℕ) : ℂ) * (zetaN M ^ a) ^ (n / j) * (qN M τ) ^ n else 0) := by
      funext n
      dsimp only [H]
      split_ifs <;> ring
    rw [hfun, ← hQ, ← hc]
    simpa only [hc, hQ] using hh
  let K : ℕ → ℂ := fun n => if n = 0 then (1 / 12 : ℂ) else 0
  have hconst : HasSum (fun n : ℕ => K n * Q ^ n) (1 / 12 : ℂ) := by
    have hsingle : HasSum (fun n : ℕ => if n = 0 then (1 / 12 : ℂ) else 0) (1 / 12 : ℂ) := by
      simpa using hasSum_single (0 : ℕ) (f := fun n : ℕ => if n = 0 then (1 / 12 : ℂ) else 0)
        (by intro b hb; simp [hb])
    have hfun : (fun n : ℕ => K n * Q ^ n) =
        (fun n : ℕ => if n = 0 then (1 / 12 : ℂ) else 0) := by
      funext n
      dsimp only [K]
      split_ifs with hn <;> simp [hn, Q]
    rwa [hfun]
  have htail : (∑' p : ℕ+ × ℕ+, wpTail M j a p τ) =
      (∑' p, T0 p) + (∑' p, T1 p) + (∑' p, T2 p) := by
    rw [← Summable.tsum_add hsumm0 hsumm1,
      ← Summable.tsum_add (hsumm0.add hsumm1) hsumm2]
    congr 1
    funext p
    simp only [wpTail, T0, T1, T2, g0, g1, g2, E0, E1, E2, c, Q]
    rw [pow_mul]
    ring
  have hcomb := ((hhead.add hconst).add h0C).add (h1C.add h2C)
  have hslot : ∀ n : ℕ,
      H n + C0 n + C1 n + C2 n =
        PowerSeries.coeff n
          (ModularCurve.slotSubst ℂ M (zetaUnit M ^ a) j ModularCurve.tateUnivX) := by
    intro n
    rw [show PowerSeries.coeff n
        (ModularCurve.slotSubst ℂ M (zetaUnit M ^ a) j ModularCurve.tateUnivX) =
        (if j ∣ n then ((n / j : ℕ) : ℂ) * ((zetaUnit M ^ a : ℂ)) ^ (n / j) else 0) +
          ∑ N ∈ Finset.range (n + 1), ∑ e ∈ N.divisors, (e : ℂ) *
            ((if n = M * N + j * e then ((zetaUnit M ^ a : ℂ)) ^ e else 0)
              + (if n + j * e = M * N then (((zetaUnit M ^ a)⁻¹ : ℂˣ) : ℂ) ^ e else 0)
              - (if n = M * N then 2 else 0)) from
        ModularCurve.coeff_slotSubst_tateUnivX (K := ℂ) M (zetaUnit M ^ a) j hj hjM n]
    simp only [H, C0, C1, C2, g0, g1, g2]
    rw [hcunit]
    have hinv : ∀ e : ℕ,
        ((((zetaUnit M ^ a)⁻¹ : ℂˣ) : ℂ) ^ e) = (zetaN M)⁻¹ ^ (a * e) := by
      intro e; exact zetaUnit_inv_pow_val M a e
    simp only [hinv]
    have hsum : (∑ N ∈ Finset.range (n + 1), ∑ e ∈ N.divisors,
          if n = M * N + j * e then (e : ℂ) * ((zetaUnit M ^ a : ℂ)) ^ e else 0) +
        (∑ N ∈ Finset.range (n + 1), ∑ e ∈ N.divisors,
          if n + j * e = M * N then (e : ℂ) * (zetaN M)⁻¹ ^ (a * e) else 0) +
        (∑ N ∈ Finset.range (n + 1), ∑ e ∈ N.divisors,
          if n = M * N then -2 * (e : ℂ) else 0) =
        ∑ N ∈ Finset.range (n + 1), ∑ e ∈ N.divisors, (e : ℂ) *
          ((if n = M * N + j * e then ((zetaUnit M ^ a : ℂ)) ^ e else 0)
            + (if n + j * e = M * N then (zetaN M)⁻¹ ^ (a * e) else 0)
            - (if n = M * N then 2 else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun N hN => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e he => ?_
      split_ifs <;> ring
    rw [← hsum]
    ring
  have hcomb_fun : (fun n : ℕ =>
      (((H n * Q ^ n + K n * Q ^ n) + C0 n * Q ^ n) +
        (C1 n * Q ^ n + C2 n * Q ^ n))) =
      (fun n : ℕ => slotCoeff M j a n * Q ^ n) := by
    funext n
    rw [show slotCoeff M j a n = K n + PowerSeries.coeff n
        (ModularCurve.slotSubst ℂ M (zetaUnit M ^ a) j ModularCurve.tateUnivX) by
      simp [slotCoeff, K]]
    rw [← hslot n]
    ring
  have htarget : (∑' p : ℕ+ × ℕ+, wpTail M j a p τ) + (1 / 12 : ℂ) +
      (c * Q ^ j) / (1 - c * Q ^ j) ^ 2 = wpNormSeries M j a τ := by
    simp only [wpNormSeries, hc, hQ]
    rw [htail]
    ring
  have hsum_eq : (c * Q ^ j / (1 - c * Q ^ j) ^ 2 + 1 / 12 +
      ∑' (p : ℕ+ × ℕ+), T0 p + ((∑' p, T1 p) + ∑' p, T2 p)) = wpNorm M j a τ := by
    rw [hnorm, ← htarget, htail]
    ring
  rw [← hsum_eq]
  have hcomb' := hcomb
  rw [hcomb_fun] at hcomb'
  simpa only [hQ] using hcomb'


/-- **Non-toric `x`-bridge.**  For `0 < j < M` and `a < M`, the `q`-expansion of
`wpNorm M j a` at level `M` is `1/12` plus the `tateUnivX` slot series of the
non-toric point `nonToricPoint ℂ M (ζ^a) j`. -/
theorem qExpansion_wpNorm_eq_nonToricPoint
    (M j a : ℕ) [NeZero M] (hj : 0 < j) (hjM : j < M) (haM : a < M) :
    qExpansion (M : ℝ) (wpNorm M j a) =
      PowerSeries.C (1 / 12 : ℂ) +
        ModularCurve.slotSubst ℂ M (zetaUnit M ^ a) j ModularCurve.tateUnivX := by
  classical
  have hpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hh0 : j ≠ 0 ∨ a ≠ 0 := Or.inl hj.ne'
  let f' : C(ℍ, ℂ) := ⟨wpNorm M j a, (mdifferentiable_wpNorm hjM haM hh0).continuous⟩
  have hfan : AnalyticAt ℂ (cuspFunction (M : ℝ) f') 0 :=
    analyticAt_cuspFunction_zero hpos (periodic_wpNorm hjM haM hh0)
      (mdifferentiable_wpNorm hjM haM hh0) (isBoundedAtImInfty_wpNorm hjM haM hh0)
  have hf : ∀ τ : ℍ, HasSum
      (fun n : ℕ => slotCoeff M j a n • Function.Periodic.qParam (M : ℝ) τ ^ n)
      (f' τ) := by
    intro τ
    have h := wpNorm_hasSum_slotCoeff M j a hj hjM haM τ
    refine h.congr_fun fun n => ?_
    simp only [smul_eq_mul, Function.Periodic.qParam, qN, Complex.ofReal_natCast]
  have hcoeff : ∀ n : ℕ,
      slotCoeff M j a n = (qExpansion (M : ℝ) (wpNorm M j a)).coeff n := fun n =>
    UpperHalfPlane.qExpansion_coeff_unique f' hpos hfan hf n
  ext n
  rw [← hcoeff n]
  by_cases hn : n = 0
  · simp [slotCoeff, hn]
  · simp [slotCoeff, hn, PowerSeries.coeff_C_of_ne_zero hn]

end ModularCurve.TateXBridge

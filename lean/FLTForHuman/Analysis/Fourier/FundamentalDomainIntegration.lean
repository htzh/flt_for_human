/-
  Integration by parts on a lattice fundamental domain, and its consequence for the
  decay of Fourier coefficients:

      `‖∫_FD exp (2πi ℓ x) * Hs 0 x‖ ≤ (2π |ℓ v|)⁻¹ ^ M * ∫_FD ‖Hs M x‖`

  for a family `Hs` periodic up to the character `exp (2πi ℓ ·)` along a `ℤ`-basis
  and satisfying `d/dt Hs j (x + t • v) = Hs (j+1) x` at `0`.

  The port of the pin leaf
  `ZSpan.norm_setIntegral_fundamentalDomain_cexp_mul_le_inv_pow_mul_setIntegral_norm_of_hasDerivAt`
  (223 pin lines), together with the statement of its `Theorems/` wrapper.

  The mathematics: for a periodic `G` with a parameter derivative `G'`, the
  fundamental-domain integral of `G'` vanishes — because `t ↦ ∫_FD G (x + t • v)`
  is constant (the translated domain is again a fundamental domain and `G` is
  invariant) while its derivative at `0` is `∫_FD G'` by dominated convergence
  (the derivative is bounded on `closure FD × ball 0 1`). Applying this to
  `G = chr ℓ * H` with the product rule gives
  `2πi ℓ v * ∫ chr ℓ H + ∫ chr ℓ H' = 0`, i.e. a geometric decay for the iterated
  relation.

  Assumes: mathlib `v4.34.0` only — nothing from earlier modules of the port.

  Mathlib-first check (2026-10-20): mathlib has the ingredients but no such
  statement — `rg -n "cexp_mul_le_inv_pow"` and `rg -n "norm_setIntegral_fundamentalDomain"`
  over `Mathlib/` find nothing; `hasDerivAt_integral_of_dominated_loc_of_deriv_le`,
  `IsAddFundamentalDomain.setIntegral_eq`, `MeasurePreserving.setIntegral_preimage_emb`,
  `Complex.norm_exp_ofReal_mul_I`, `ZSpan.isAddFundamentalDomain` are imported, not
  restated.

  Drift: the pin's `set_option linter.unusedSectionVars false` (namespace
  `IBPLattice`, renamed `ZSpan` here to sit under the object of its headline) is replaced by
  the `omit`/declaration-scoped repairs below; the
  pin's bare `import Mathlib` became the modules named here.

  spec-pin: Theorems/Thm_ZSpan_norm_setIntegral_fundamentalDomain_cexp_mul_le_inv_pow_mul_setIntegral_norm_of_hasDerivAt.lean
  spec-pin: P2M/Sol/S_ZSpan_norm_setIntegral_fundamentalDomain_cexp_mul_le_inv_pow_mul_setIntegral_norm_of_hasDerivAt.lean
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace ZSpan

open Set Filter Topology

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem periodic_of_generators (b : Module.Basis ι ℝ E) {F : E → ℂ} (hper : ∀ (x : E) (i : ι), F (x + b i) = F x) :
    ∀ (l : Submodule.span ℤ (Set.range b)) (x : E), F (l +ᵥ x) = F x := by
  have key : ∀ y ∈ Submodule.span ℤ (Set.range ⇑b), ∀ x : E, F (y + x) = F x := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i, rfl⟩ x
      rw [add_comm]; exact hper x i
    · intro x; rw [zero_add]
    · intro y z _ _ hy hz x
      rw [add_assoc, hy, hz]
    · intro n y _ hy x
      have hup : ∀ (k : ℕ) (x : E), F ((k : ℤ) • y + x) = F x := by
        intro k
        induction k with
        | zero => intro x; simp
        | succ k ih =>
          intro x
          have : (((k + 1 : ℕ) : ℤ)) • y + x = y + ((k : ℤ) • y + x) := by
            push_cast; rw [add_smul, one_smul]; abel
          rw [this, hy, ih]
      have hdown : ∀ (k : ℕ) (x : E), F (-((k : ℤ) • y) + x) = F x := by
        intro k x
        have := hup k (-((k : ℤ) • y) + x)
        rw [← add_assoc, add_neg_cancel, zero_add] at this
        exact this.symm
      rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
      · exact hup k x
      · rw [neg_smul]; exact hdown k x
  intro l x
  rw [Submodule.vadd_def, vadd_eq_add]
  exact key l l.2 x

theorem integrableOn_fundamentalDomain (b : Module.Basis ι ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure]
    {F : E → ℂ} (hF : Continuous F) : IntegrableOn F (ZSpan.fundamentalDomain b) μ :=
  (hF.continuousOn.integrableOn_compact (ZSpan.fundamentalDomain_isBounded b).isCompact_closure).mono_set
    subset_closure

set_option linter.unusedSectionVars false in
theorem setIntegral_deriv_eq_zero (b : Module.Basis ι ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure] (v : E)
    {G G' : E → ℂ} (hG : Continuous G) (hG' : Continuous G')
    (hper : ∀ (l : Submodule.span ℤ (Set.range b)) (x : E), G (l +ᵥ x) = G x)
    (hderiv : ∀ x : E, HasDerivAt (fun t : ℝ => G (x + t • v)) (G' x) 0) :
    ∫ x in ZSpan.fundamentalDomain b, G' x ∂μ = 0 := by
  set FD := ZSpan.fundamentalDomain b with hFD
  have : VAddInvariantMeasure (Submodule.span ℤ (Set.range ⇑b)) E μ :=
    inferInstanceAs <| VAddInvariantMeasure (Submodule.span ℤ (Set.range ⇑b)).toAddSubgroup E μ
  have hFDdom : IsAddFundamentalDomain (Submodule.span ℤ (Set.range b)) FD μ := ZSpan.isAddFundamentalDomain b μ

  have hderiv' : ∀ (x : E) (t : ℝ), HasDerivAt (fun s : ℝ => G (x + s • v)) (G' (x + t • v)) t := by
    intro x t
    have h0 : HasDerivAt (fun s' : ℝ => G (x + t • v + s' • v)) (G' (x + t • v)) (t + -t) := by
      rw [add_neg_cancel]; exact hderiv (x + t • v)
    have h1 := HasDerivAt.comp_add_const t (-t) h0
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    show G (x + s • v) = G (x + t • v + (s + -t) • v)
    congr 1
    rw [add_smul, neg_smul]; abel

  set I : ℝ → ℂ := fun t => ∫ x in FD, G (x + t • v) ∂μ with hI
  have hconst : ∀ t : ℝ, I t = I 0 := by
    intro t
    have hT : MeasurePreserving (fun x : E => t • v + x) μ μ := measurePreserving_add_left μ (t • v)
    have hTe : MeasurableEmbedding (fun x : E => t • v + x) := measurableEmbedding_addLeft (t • v)
    have h1 : I t = ∫ y in (fun x : E => t • v + x) '' FD, G y ∂μ := by
      have := hT.setIntegral_preimage_emb hTe G ((fun x : E => t • v + x) '' FD)
      rw [Set.preimage_image_eq _ (add_right_injective (t • v))] at this
      rw [← this]
      simp only [hI, add_comm _ (t • v)]
    have hdom' : IsAddFundamentalDomain (Submodule.span ℤ (Set.range b)) ((fun x : E => t • v + x) '' FD) μ := by
      have := hFDdom.image_of_equiv (Equiv.addLeft (t • v)) (by
          rw [Equiv.addLeft_symm]
          exact (measurePreserving_add_left μ (-(t • v))).quasiMeasurePreserving) (Equiv.refl _) (fun g x => by
          show t • v + (g +ᵥ x) = g +ᵥ (t • v + x)
          rw [Submodule.vadd_def, Submodule.vadd_def, vadd_eq_add, vadd_eq_add]
          abel)
      exact this
    have h2 : ∫ y in (fun x : E => t • v + x) '' FD, G y ∂μ = ∫ y in FD, G y ∂μ :=
      hdom'.setIntegral_eq hFDdom fun g x => hper g x
    have h0 : I 0 = ∫ y in FD, G y ∂μ := by simp [hI]
    rw [h1, h2, h0]

  have hFDfin : μ FD < ⊤ := (ZSpan.fundamentalDomain_isBounded b).measure_lt_top
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ p ∈ closure FD ×ˢ Metric.closedBall (0 : ℝ) 1, ‖G' (p.1 + p.2 • v)‖ ≤ B := by
    have hcpt : IsCompact (closure FD ×ˢ Metric.closedBall (0 : ℝ) 1) :=
      (ZSpan.fundamentalDomain_isBounded b).isCompact_closure.prod (isCompact_closedBall 0 1)
    exact hcpt.exists_bound_of_continuousOn
      ((hG'.comp (continuous_fst.add (continuous_snd.smul continuous_const))).continuousOn)
  have hderivI : HasDerivAt I (∫ x in FD, G' x ∂μ) 0 := by
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict FD) (x₀ := (0 : ℝ))
      (F := fun (t : ℝ) (x : E) => G (x + t • v)) (F' := fun (t : ℝ) (x : E) => G' (x + t • v))
      (bound := fun _ => B) (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [hI] using key.2
    · exact Eventually.of_forall fun t =>
        (hG.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    · have h__af := integrableOn_fundamentalDomain b μ hG
      simp at h__af ⊢
      exact h__af
    · exact (hG'.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    · refine (ae_restrict_mem (ZSpan.fundamentalDomain_measurableSet b)).mono fun x hx t ht => ?_
      exact hB (x, t) ⟨subset_closure hx, Metric.ball_subset_closedBall ht⟩
    · exact integrableOn_const hFDfin.ne
    · exact Eventually.of_forall fun x t _ => hderiv' x t

  have hI' : I = fun _ => I 0 := funext hconst
  have hzero : HasDerivAt I 0 0 := by rw [hI']; exact hasDerivAt_const 0 _
  exact hderivI.unique hzero

def chr (ℓ : E →L[ℝ] ℝ) (x : E) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ℓ x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_chr (ℓ : E →L[ℝ] ℝ) (x : E) : ‖chr ℓ x‖ = 1 := by
  rw [chr, show (2 * Real.pi * Complex.I * ℓ x : ℂ) = ((2 * Real.pi * ℓ x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_chr (ℓ : E →L[ℝ] ℝ) : Continuous (chr ℓ) := by
  unfold chr; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasDerivAt_chr (ℓ : E →L[ℝ] ℝ) (v x : E) :
    HasDerivAt (fun t : ℝ => chr ℓ (x + t • v)) (chr ℓ x * (2 * Real.pi * Complex.I * ℓ v)) 0 := by
  have hlin : ∀ t : ℝ, chr ℓ (x + t • v) = Complex.exp (2 * Real.pi * Complex.I * ℓ x + t * (2 * Real.pi * Complex.I * ℓ v)) := by
    intro t
    rw [chr, map_add, map_smul, smul_eq_mul]
    push_cast
    ring_nf
  simp_rw [hlin]
  have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I * ℓ x + t * (2 * Real.pi * Complex.I * ℓ v) : ℂ))
      (2 * Real.pi * Complex.I * ℓ v) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (2 * Real.pi * Complex.I * ℓ v)).const_add
      (2 * Real.pi * Complex.I * ℓ x)
    simpa using this
  have h2 := h1.cexp
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
  rw [chr]
  exact h2

theorem step (b : Module.Basis ι ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure] (ℓ : E →L[ℝ] ℝ) (v : E)
    {H H' : E → ℂ} (hH : Continuous H) (hH' : Continuous H')
    (hderiv : ∀ x : E, HasDerivAt (fun t : ℝ => H (x + t • v)) (H' x) 0)
    (hper : ∀ (x : E) (i : ι), chr ℓ (x + b i) * H (x + b i) = chr ℓ x * H x) :
    (2 * Real.pi * Complex.I * ℓ v) * ∫ x in ZSpan.fundamentalDomain b, chr ℓ x * H x ∂μ +
      ∫ x in ZSpan.fundamentalDomain b, chr ℓ x * H' x ∂μ = 0 := by
  set c : ℂ := 2 * Real.pi * Complex.I * ℓ v with hc
  have hG : Continuous fun x => chr ℓ x * H x := (continuous_chr ℓ).mul hH
  have hG' : Continuous fun x => chr ℓ x * c * H x + chr ℓ x * H' x :=
    (((continuous_chr ℓ).mul continuous_const).mul hH).add ((continuous_chr ℓ).mul hH')
  have hzero := setIntegral_deriv_eq_zero b μ v hG hG' (periodic_of_generators b (F := fun x => chr ℓ x * H x) hper) fun x => by
    have := (hasDerivAt_chr ℓ v x).mul (hderiv x)
    simp only [zero_smul, add_zero] at this
    exact this
  rw [integral_add] at hzero
  · rw [← hzero]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet b) fun x _ => ?_
    ring
  · exact integrableOn_fundamentalDomain b μ (((continuous_chr ℓ).mul continuous_const).mul hH)
  · exact integrableOn_fundamentalDomain b μ ((continuous_chr ℓ).mul hH')

end ZSpan

open ZSpan in
theorem ZSpan.norm_setIntegral_fundamentalDomain_cexp_mul_le_inv_pow_mul_setIntegral_norm_of_hasDerivAt
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Module.Basis ι ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure]
    (ℓ : E →L[ℝ] ℝ) (v : E) (hv : ℓ v ≠ 0)
    (Hs : ℕ → E → ℂ) (hcont : ∀ j, Continuous (Hs j))
    (hderiv : ∀ (j : ℕ) (x : E), HasDerivAt (fun t : ℝ => Hs j (x + t • v)) (Hs (j + 1) x) 0)
    (hper : ∀ (j : ℕ) (x : E) (i : ι),
      Complex.exp (2 * Real.pi * Complex.I * ℓ (x + b i)) * Hs j (x + b i) =
        Complex.exp (2 * Real.pi * Complex.I * ℓ x) * Hs j x)
    (M : ℕ) :
    ‖∫ x in ZSpan.fundamentalDomain b, Complex.exp (2 * Real.pi * Complex.I * ℓ x) * Hs 0 x ∂μ‖ ≤
      ((2 * Real.pi * |ℓ v|)⁻¹) ^ M * ∫ x in ZSpan.fundamentalDomain b, ‖Hs M x‖ ∂μ := by
  set c : ℂ := 2 * Real.pi * Complex.I * ℓ v with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
    · exact_mod_cast Real.pi_pos.ne'
    · exact_mod_cast hv
  have hnormc : ‖c‖ = 2 * Real.pi * |ℓ v| := by
    rw [hc]
    simp [abs_of_pos Real.pi_pos]

  set A : ℕ → ℂ := fun j => ∫ x in ZSpan.fundamentalDomain b, chr ℓ x * Hs j x ∂μ with hA
  have hstep : ∀ j : ℕ, A j = -c⁻¹ * A (j + 1) := by
    intro j
    have h := step b μ ℓ v (hcont j) (hcont (j + 1)) (hderiv j) (hper j)

    have h' : c * A j = -A (j + 1) := eq_neg_of_add_eq_zero_left h
    field_simp
    linear_combination h'
  have hiter : ∀ M : ℕ, A 0 = (-c⁻¹) ^ M * A M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [ih, hstep M, pow_succ, mul_assoc]

  have hA0 : (∫ x in ZSpan.fundamentalDomain b, Complex.exp (2 * Real.pi * Complex.I * ℓ x) * Hs 0 x ∂μ) = A 0 := rfl
  rw [hA0, hiter M, norm_mul, norm_pow, norm_neg, norm_inv, hnormc]
  gcongr
  calc ‖A M‖ ≤ ∫ x in ZSpan.fundamentalDomain b, ‖chr ℓ x * Hs M x‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x in ZSpan.fundamentalDomain b, ‖Hs M x‖ ∂μ := by
        refine setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet b) fun x _ => ?_
        rw [norm_mul, norm_chr, one_mul]

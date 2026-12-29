/-
  Analytic `q`-expansion coefficients of the Tate curve's `a₄`/`a₆`.

  Route-2 (complex `℘`) auxiliary module, no pin source: the level-`M`
  q-expansions of the analytic Tate coefficients
  `a4_t = (1 - E₄)/48` and `a6_t = (1 - 3 E₄ + 2 E₆)/1728`
  (matching `tateLaurent`'s integral `a₄`/`a₆` series under
  `PowerSeries.map (Int.castRingHom ℂ)`), plus the level-1 `E₆` series
  identity `eisenstein6 = 1 - 72 tateA4 + 864 tateA6`.

  Assumes `ModularForm.E₄`/`E₆` q-expansions and the level-one
  `eisenstein4`/`eisenstein6` identities from
  `FLTForHuman.ModularCurve.X1.IntegralityJqNModC` and
  `FLTForHuman.ModularCurve.TateSlots.Invariants`.
-/
module

public import FLTForHuman.ModularCurve.X1.IntegralityJqNModC
public import FLTForHuman.ModularForms.QExpansionCoeff
public import FLTForHuman.ModularCurve.TateSlots.Invariants

@[expose] public section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Complex Real Filter
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open UpperHalfPlane hiding I
open ModularForm CuspForm ModularForm.CuspForm Polynomial Real.Polynomial
open PeriodPair WLight WLight.WeierstrassPPkg

namespace ModularCurve.TateXAdd

lemma eisenstein6_eq_tateA :
    ModularCurve.eisenstein6 =
      (1 : PowerSeries ℤ) - 72 * ModularCurve.tateA4 + 864 * ModularCurve.tateA6 := by
  ext n
  by_cases hn : n = 0
  · subst hn
    simp [ModularCurve.eisenstein6, ModularCurve.tateA4, ModularCurve.tateA6]
  · have hE6 : PowerSeries.coeff n ModularCurve.eisenstein6 =
        -504 * ∑ d ∈ n.divisors, (d : ℤ) ^ 5 := by
      rw [ModularCurve.eisenstein6, PowerSeries.coeff_mk]
      exact ite_eq_right hn
    have h1 : PowerSeries.coeff n (1 : PowerSeries ℤ) = 0 := by
      rw [show (1 : PowerSeries ℤ) = PowerSeries.C (1 : ℤ) from rfl,
        PowerSeries.coeff_C_of_ne_zero hn]
    have hA4 : PowerSeries.coeff n (72 * ModularCurve.tateA4) =
        -360 * ∑ d ∈ n.divisors, (d : ℤ) ^ 3 := by
      rw [show (72 : PowerSeries ℤ) = PowerSeries.C (72 : ℤ) from rfl,
        PowerSeries.coeff_C_mul, ModularCurve.tateA4, PowerSeries.coeff_mk]
      rw [show (∑ d ∈ n.divisors, 5 * (d : ℤ) ^ 3) =
          5 * ∑ d ∈ n.divisors, (d : ℤ) ^ 3 by rw [Finset.mul_sum]]
      ring
    have hA6 : PowerSeries.coeff n (864 * ModularCurve.tateA6) =
        -∑ d ∈ n.divisors, 864 * ModularCurve.tateB d := by
      rw [show (864 : PowerSeries ℤ) = PowerSeries.C (864 : ℤ) from rfl,
        PowerSeries.coeff_C_mul, ModularCurve.tateA6, PowerSeries.coeff_mk]
      rw [mul_neg, Finset.mul_sum]
    rw [hE6, map_add, map_sub, h1, hA4, hA6]
    have hsum : ∑ d ∈ n.divisors, 864 * ModularCurve.tateB d =
        ∑ d ∈ n.divisors, (360 * (d : ℤ) ^ 3 + 504 * (d : ℤ) ^ 5) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have h12 := ModularCurve.twelve_mul_tateB d
      linarith
    rw [hsum, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring

private lemma map_eisenstein6_eq :
    PowerSeries.map (Int.castRingHom ℂ) ModularCurve.eisenstein6 =
      (1 : PowerSeries ℂ) - 72 * PowerSeries.map (Int.castRingHom ℂ) ModularCurve.tateA4 +
        864 * PowerSeries.map (Int.castRingHom ℂ) ModularCurve.tateA6 := by
  rw [eisenstein6_eq_tateA]
  simp only [map_sub, map_add, map_mul, map_one, map_ofNat]

private lemma qExpansion_1_E6_eq_map_eisenstein6 :
    qExpansion 1 (ModularForm.E₆ : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ) ModularCurve.eisenstein6 := by
  simpa [ModularCurve.eisenstein6] using ModularCurve.qExpansion_E6_eq_map_mk

private lemma cuspFunction_const (h : ℝ) (c : ℂ) :
    cuspFunction h (fun _ : ℍ => c) = fun _ => c := by
  ext q
  rcases eq_or_ne q 0 with rfl | hq
  · simpa [cuspFunction, Function.Periodic.cuspFunction] using!
      (tendsto_const_nhds (x := c)).limUnder_eq
  · have hq' := Function.Periodic.cuspFunction_eq_of_nonzero (h := h) (f := fun _ : ℂ => c) hq
    simpa [cuspFunction, Function.comp_def] using hq'

private lemma analyticAt_cuspFunction_const (h : ℝ) (c : ℂ) :
    AnalyticAt ℂ (cuspFunction h (fun _ : ℍ => c)) 0 := by
  rw [cuspFunction_const]
  exact analyticAt_const

private lemma analyticAt_cuspFunction_smul (h : ℝ) (a : ℂ) {f : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) :
    AnalyticAt ℂ (cuspFunction h (a • f)) 0 := by
  have hcf : cuspFunction h (a • f) = a • cuspFunction h f := by
    have hh := Function.Periodic.cuspFunction_smul (h := h) (f := f ∘ ofComplex)
      hf.continuousAt a
    have hsm : (a • f) ∘ ofComplex = a • (f ∘ ofComplex) := rfl
    rw [cuspFunction, hsm]
    simpa [cuspFunction] using hh
  rw [hcf]
  exact hf.const_smul (c := a)

private lemma analyticAt_cuspFunction_sub (h : ℝ) {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) (hg : AnalyticAt ℂ (cuspFunction h g) 0) :
    AnalyticAt ℂ (cuspFunction h (f - g)) 0 := by
  have hcf : cuspFunction h (f - g) = cuspFunction h f - cuspFunction h g := by
    have hh := Function.Periodic.cuspFunction_sub (h := h) (f := f ∘ ofComplex)
      (g := g ∘ ofComplex) hf.continuousAt hg.continuousAt
    have hsub : (f - g) ∘ ofComplex = (f ∘ ofComplex) - (g ∘ ofComplex) := rfl
    rw [cuspFunction, hsub]
    simpa [cuspFunction] using hh
  rw [hcf]
  exact hf.sub hg

private lemma analyticAt_cuspFunction_add (h : ℝ) {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) (hg : AnalyticAt ℂ (cuspFunction h g) 0) :
    AnalyticAt ℂ (cuspFunction h (f + g)) 0 := by
  have hcf : cuspFunction h (f + g) = cuspFunction h f + cuspFunction h g := by
    have hh := Function.Periodic.cuspFunction_add (h := h) (f := f ∘ ofComplex)
      (g := g ∘ ofComplex) hf.continuousAt hg.continuousAt
    have hadd : (f + g) ∘ ofComplex = (f ∘ ofComplex) + (g ∘ ofComplex) := rfl
    rw [cuspFunction, hadd]
    simpa [cuspFunction] using hh
  rw [hcf]
  exact hf.add hg

private lemma periodic_const_sub_of_periodic {f : ℍ → ℂ} (c : ℂ)
    (hf : Function.Periodic (f ∘ ofComplex) 1) :
    Function.Periodic ((fun τ : ℍ => c - f τ) ∘ ofComplex) 1 := by
  intro τ
  simpa [Function.comp_apply] using congrArg (fun x => c - x) (hf τ)

private lemma mdiff_const_sub {f : ℍ → ℂ} (c : ℂ)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => c - f τ) := by
  have h : (fun τ : ℍ => c - f τ) = (fun _ : ℍ => c) - f := by
    funext τ; rfl
  rw [h]
  exact mdifferentiable_const.sub hf

private lemma bdd_const_sub {f : ℍ → ℂ} (c : ℂ)
    (hf : IsBoundedAtImInfty f) :
    IsBoundedAtImInfty (fun τ : ℍ => c - f τ) := by
  have h : (fun τ : ℍ => c - f τ) = (fun _ : ℍ => c) + (-f) := by
    funext τ; simp [sub_eq_add_neg]
  rw [h]
  exact (Filter.const_boundedAtFilter atImInfty c).add hf.neg

private lemma qExpansion_one_const (h : ℝ) :
    qExpansion h (fun _ : ℍ => (1 : ℂ)) = 1 := qExpansion_one h

private lemma qExpansion_1_a4 :
    qExpansion 1 (fun τ : ℍ => (1 - (ModularForm.E₄ : ℍ → ℂ) τ) / 48) =
      PowerSeries.map (Int.castRingHom ℂ) ModularCurve.tateA4 := by
  have hfun : (fun τ : ℍ => (1 - (ModularForm.E₄ : ℍ → ℂ) τ) / 48) =
      (48⁻¹ : ℂ) • ((fun _ : ℍ => (1 : ℂ)) - (ModularForm.E₄ : ℍ → ℂ)) := by
    funext τ
    simp [div_eq_mul_inv, smul_eq_mul]
    ring
  rw [hfun]
  have hc : AnalyticAt ℂ (cuspFunction 1 ((fun _ : ℍ => (1 : ℂ)))) 0 :=
    analyticAt_cuspFunction_const 1 1
  have hE : AnalyticAt ℂ (cuspFunction 1 (ModularForm.E₄ : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ one_pos one_mem_strictPeriods_SL
  rw [UpperHalfPlane.qExpansion_smul (analyticAt_cuspFunction_sub 1 hc hE),
    UpperHalfPlane.qExpansion_sub hc hE,
    qExpansion_one_const 1,
    ModularCurve.qExpansion_E4_eq_map_eisenstein4]
  rw [PowerSeries.smul_eq_C_mul, ModularCurve.ToricFourier.eisenstein4_map_eq]
  have h48 : PowerSeries.C (48⁻¹ : ℂ) * (48 : PowerSeries ℂ) = 1 := by
    rw [show (48 : PowerSeries ℂ) = PowerSeries.C (48 : ℂ) from (map_ofNat _ 48).symm,
      ← map_mul, inv_mul_cancel₀ (by norm_num : (48 : ℂ) ≠ 0), map_one]
  rw [show (1 : PowerSeries ℂ) - (1 - 48 * PowerSeries.map (Int.castRingHom ℂ) ModularCurve.tateA4)
      = 48 * PowerSeries.map (Int.castRingHom ℂ) ModularCurve.tateA4 by ring,
    ← mul_assoc, h48, one_mul]

private lemma qExpansion_1_a6 :
    qExpansion 1 (fun τ : ℍ =>
        (1 - 3 * (ModularForm.E₄ : ℍ → ℂ) τ + 2 * (ModularForm.E₆ : ℍ → ℂ) τ) / 1728) =
      PowerSeries.map (Int.castRingHom ℂ) ModularCurve.tateA6 := by
  have hfun : (fun τ : ℍ =>
        (1 - 3 * (ModularForm.E₄ : ℍ → ℂ) τ + 2 * (ModularForm.E₆ : ℍ → ℂ) τ) / 1728) =
      (1728⁻¹ : ℂ) • (((fun _ : ℍ => (1 : ℂ)) - (3 : ℂ) • (ModularForm.E₄ : ℍ → ℂ)) +
        (2 : ℂ) • (ModularForm.E₆ : ℍ → ℂ)) := by
    funext τ
    simp [div_eq_mul_inv, smul_eq_mul]
    ring
  rw [hfun]
  have hc : AnalyticAt ℂ (cuspFunction 1 ((fun _ : ℍ => (1 : ℂ)))) 0 :=
    analyticAt_cuspFunction_const 1 1
  have hE4 : AnalyticAt ℂ (cuspFunction 1 (ModularForm.E₄ : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ one_pos one_mem_strictPeriods_SL
  have hE6 : AnalyticAt ℂ (cuspFunction 1 (ModularForm.E₆ : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₆ one_pos one_mem_strictPeriods_SL
  have h3E4 : AnalyticAt ℂ (cuspFunction 1 ((3 : ℂ) • (ModularForm.E₄ : ℍ → ℂ))) 0 :=
    analyticAt_cuspFunction_smul 1 3 hE4
  have h2E6 : AnalyticAt ℂ (cuspFunction 1 ((2 : ℂ) • (ModularForm.E₆ : ℍ → ℂ))) 0 :=
    analyticAt_cuspFunction_smul 1 2 hE6
  have hsub : AnalyticAt ℂ
      (cuspFunction 1 ((fun _ : ℍ => (1 : ℂ)) - (3 : ℂ) • (ModularForm.E₄ : ℍ → ℂ))) 0 :=
    analyticAt_cuspFunction_sub 1 hc h3E4
  rw [UpperHalfPlane.qExpansion_smul (analyticAt_cuspFunction_add 1 hsub h2E6),
    UpperHalfPlane.qExpansion_add hsub h2E6,
    UpperHalfPlane.qExpansion_sub hc h3E4,
    UpperHalfPlane.qExpansion_smul hE4 3,
    UpperHalfPlane.qExpansion_smul hE6 2,
    qExpansion_one_const 1,
    ModularCurve.qExpansion_E4_eq_map_eisenstein4,
    qExpansion_1_E6_eq_map_eisenstein6]
  simp only [PowerSeries.smul_eq_C_mul]
  rw [show PowerSeries.C (3 : ℂ) = (3 : PowerSeries ℂ) from map_ofNat _ 3,
    show PowerSeries.C (2 : ℂ) = (2 : PowerSeries ℂ) from map_ofNat _ 2,
    ModularCurve.ToricFourier.eisenstein4_map_eq, map_eisenstein6_eq]
  have h1728 : PowerSeries.C (1728⁻¹ : ℂ) * (1728 : PowerSeries ℂ) = 1 := by
    rw [show (1728 : PowerSeries ℂ) = PowerSeries.C (1728 : ℂ) from (map_ofNat _ 1728).symm,
      ← map_mul, inv_mul_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0), map_one]
  rw [show (1 : PowerSeries ℂ) - 3 * (1 - 48 * PowerSeries.map (Int.castRingHom ℂ) ModularCurve.tateA4) +
        2 * (1 - 72 * PowerSeries.map (Int.castRingHom ℂ) ModularCurve.tateA4 +
          864 * PowerSeries.map (Int.castRingHom ℂ) ModularCurve.tateA6) =
        1728 * PowerSeries.map (Int.castRingHom ℂ) ModularCurve.tateA6 by ring,
    ← mul_assoc, h1728, one_mul]

private lemma periodic_a4 :
    Function.Periodic ((fun τ : ℍ => (1 - (ModularForm.E₄ : ℍ → ℂ) τ) / 48) ∘ ofComplex) 1 := by
  have hE : Function.Periodic ((ModularForm.E₄ : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex (f := ModularForm.E₄) one_mem_strictPeriods_SL
  intro τ
  have h := hE τ
  simp only [Function.comp_apply] at h ⊢
  rw [h]

private lemma mdifferentiable_a4 :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => (1 - (ModularForm.E₄ : ℍ → ℂ) τ) / 48) := by
  have hfun : (fun τ : ℍ => (1 - (ModularForm.E₄ : ℍ → ℂ) τ) / 48) =
      (48⁻¹ : ℂ) • ((fun _ : ℍ => (1 : ℂ)) - (ModularForm.E₄ : ℍ → ℂ)) := by
    funext τ
    simp [div_eq_mul_inv, smul_eq_mul]
    ring
  rw [hfun]
  exact MDifferentiable.const_smul (48⁻¹)
    (mdifferentiable_const.sub (ModularFormClass.holo ModularForm.E₄))

private lemma bdd_a4 :
    IsBoundedAtImInfty (fun τ : ℍ => (1 - (ModularForm.E₄ : ℍ → ℂ) τ) / 48) := by
  have hfun : (fun τ : ℍ => (1 - (ModularForm.E₄ : ℍ → ℂ) τ) / 48) =
      (48⁻¹ : ℂ) • ((fun _ : ℍ => (1 : ℂ)) - (ModularForm.E₄ : ℍ → ℂ)) := by
    funext τ
    simp [div_eq_mul_inv, smul_eq_mul]
    ring
  rw [hfun]
  refine Filter.BoundedAtFilter.smul (48⁻¹ : ℂ) ?_
  refine Filter.BoundedAtFilter.add ?_ (Filter.BoundedAtFilter.neg ?_)
  · exact Filter.const_boundedAtFilter atImInfty (1 : ℂ)
  · exact ModularFormClass.bdd_at_infty ModularForm.E₄

private lemma periodic_a6 :
    Function.Periodic ((fun τ : ℍ =>
      (1 - 3 * (ModularForm.E₄ : ℍ → ℂ) τ + 2 * (ModularForm.E₆ : ℍ → ℂ) τ) / 1728) ∘
        ofComplex) 1 := by
  have hE4 : Function.Periodic ((ModularForm.E₄ : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex (f := ModularForm.E₄) one_mem_strictPeriods_SL
  have hE6 : Function.Periodic ((ModularForm.E₆ : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex (f := ModularForm.E₆) one_mem_strictPeriods_SL
  intro τ
  have h4 := hE4 τ
  have h6 := hE6 τ
  simp only [Function.comp_apply] at h4 h6 ⊢
  rw [h4, h6]

private lemma mdifferentiable_a6 :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ =>
      (1 - 3 * (ModularForm.E₄ : ℍ → ℂ) τ + 2 * (ModularForm.E₆ : ℍ → ℂ) τ) / 1728) := by
  have hfun : (fun τ : ℍ =>
      (1 - 3 * (ModularForm.E₄ : ℍ → ℂ) τ + 2 * (ModularForm.E₆ : ℍ → ℂ) τ) / 1728) =
      (1728⁻¹ : ℂ) • (((fun _ : ℍ => (1 : ℂ)) - (3 : ℂ) • (ModularForm.E₄ : ℍ → ℂ)) +
        (2 : ℂ) • (ModularForm.E₆ : ℍ → ℂ)) := by
    funext τ
    simp [div_eq_mul_inv, smul_eq_mul]
    ring
  rw [hfun]
  refine MDifferentiable.const_smul (1728⁻¹) ?_
  refine MDifferentiable.add ?_ ?_
  · refine MDifferentiable.sub ?_ ?_
    · exact mdifferentiable_const
    · exact (ModularFormClass.holo ModularForm.E₄).const_smul (3 : ℂ)
  · exact (ModularFormClass.holo ModularForm.E₆).const_smul (2 : ℂ)

private lemma bdd_a6 :
    IsBoundedAtImInfty (fun τ : ℍ =>
      (1 - 3 * (ModularForm.E₄ : ℍ → ℂ) τ + 2 * (ModularForm.E₆ : ℍ → ℂ) τ) / 1728) := by
  have hfun : (fun τ : ℍ =>
      (1 - 3 * (ModularForm.E₄ : ℍ → ℂ) τ + 2 * (ModularForm.E₆ : ℍ → ℂ) τ) / 1728) =
      (1728⁻¹ : ℂ) • (((fun _ : ℍ => (1 : ℂ)) - (3 : ℂ) • (ModularForm.E₄ : ℍ → ℂ)) +
        (2 : ℂ) • (ModularForm.E₆ : ℍ → ℂ)) := by
    funext τ
    simp [div_eq_mul_inv, smul_eq_mul]
    ring
  rw [hfun]
  have h1 : IsBoundedAtImInfty (fun _ : ℍ => (1 : ℂ)) :=
    Filter.const_boundedAtFilter atImInfty (1 : ℂ)
  have h3 : IsBoundedAtImInfty ((3 : ℂ) • (ModularForm.E₄ : ℍ → ℂ)) :=
    Filter.BoundedAtFilter.smul (3 : ℂ) (ModularFormClass.bdd_at_infty ModularForm.E₄)
  have h2 : IsBoundedAtImInfty ((2 : ℂ) • (ModularForm.E₆ : ℍ → ℂ)) :=
    Filter.BoundedAtFilter.smul (2 : ℂ) (ModularFormClass.bdd_at_infty ModularForm.E₆)
  have hsub : IsBoundedAtImInfty
      ((fun _ : ℍ => (1 : ℂ)) - (3 : ℂ) • (ModularForm.E₄ : ℍ → ℂ)) := h1.add h3.neg
  have hadd : IsBoundedAtImInfty
      (((fun _ : ℍ => (1 : ℂ)) - (3 : ℂ) • (ModularForm.E₄ : ℍ → ℂ)) +
        (2 : ℂ) • (ModularForm.E₆ : ℍ → ℂ)) := hsub.add h2
  exact Filter.BoundedAtFilter.smul (1728⁻¹ : ℂ) hadd

theorem qExpansion_a4 (M : ℕ) [NeZero M] :
    qExpansion (M : ℝ) (fun τ : ℍ => (1 - (ModularForm.E₄ : ℍ → ℂ) τ) / 48) =
      PowerSeries.mk (fun n => if M ∣ n then
        (PowerSeries.map (Int.castRingHom ℂ) ModularCurve.tateA4).coeff (n / M) else 0) := by
  ext n
  rw [PowerSeries.coeff_mk]
  have hwidth := UpperHalfPlaneAux.qExpansion_coeff_width_fn
    (fun τ : ℍ => (1 - (ModularForm.E₄ : ℍ → ℂ) τ) / 48) (NeZero.ne M)
    periodic_a4 mdifferentiable_a4 bdd_a4 n
  rw [hwidth, qExpansion_1_a4]

theorem qExpansion_a6 (M : ℕ) [NeZero M] :
    qExpansion (M : ℝ) (fun τ : ℍ =>
        (1 - 3 * (ModularForm.E₄ : ℍ → ℂ) τ + 2 * (ModularForm.E₆ : ℍ → ℂ) τ) / 1728) =
      PowerSeries.mk (fun n => if M ∣ n then
        (PowerSeries.map (Int.castRingHom ℂ) ModularCurve.tateA6).coeff (n / M) else 0) := by
  ext n
  rw [PowerSeries.coeff_mk]
  have hwidth := UpperHalfPlaneAux.qExpansion_coeff_width_fn
    (fun τ : ℍ => (1 - 3 * (ModularForm.E₄ : ℍ → ℂ) τ + 2 * (ModularForm.E₆ : ℍ → ℂ) τ) / 1728)
    (NeZero.ne M) periodic_a6 mdifferentiable_a6 bdd_a6 n
  rw [hwidth, qExpansion_1_a6]

end ModularCurve.TateXAdd

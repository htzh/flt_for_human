/-
  The class-group `L`-series is entire for a nontrivial class character.

  For `χ₀ : ClassGroup (𝓞 K) →* ℂ` with `χ₀ ≠ 1`, the finite sum

    `∑ C, χ₀ C · partialDedekindZeta K C s`

  extends to an entire function. This is the *class-group* statement, not a ray-class one: it needs no
  modulus and no `IsParity`, only the per-class Hecke pairs of `CompletedDedekindZeta`. The route is the
  one the completed Dedekind zeta already uses, with the character weight added: on `1 < s.re` the
  weighted sum of the per-class `Λ`s equals `constK · |disc|^{s/2} Γ(s)` times the class sum
  (`heckeLambda_eq_completedPartialZeta` + `mk_classRepr`), that weighted sum is meromorphic with exactly
  the two poles `s = 0, 1` whose residues are proportional to `∑ C, χ₀ C = 0`, and a pole-free
  representative is built with `dslope`. Dividing by the archimedean factor is free because
  `(Γ_ℝ s)⁻¹` and `(Γ_ℂ s)⁻¹` are entire and so is the inverse of a `cpow` with non-zero base.

  This is the entire analytic content of the row's `¬hpol` (class-group) branch.

-/
module

public import FLTForHuman.NumberTheory.NumberField.CompletedDedekindZeta.CompletedZeta
public import FLTForHuman.NumberTheory.NumberField.CompletedRayL.Defs -- shake: keep
public import FLTForHuman.NumberTheory.NumberField.RayClass.CharacterData -- shake: keep
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq

@[expose] public section

set_option autoImplicit false

open NumberField NumberField.InfinitePlace NumberField.RayClass
  NumberField.RayClassCharacter NumberField.RayClassLSeries
  NumberField.CompletedDedekindZeta Complex NumberField.Units

open scoped Classical
open scoped nonZeroDivisors

noncomputable section

namespace NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem sum_classCharacter_eq_zero (χ : ClassGroup (𝓞 K) →* ℂ) (hχ : χ ≠ 1) :
    ∑ C : ClassGroup (𝓞 K), χ C = 0 := by
  obtain ⟨g, hg⟩ : ∃ g : ClassGroup (𝓞 K), χ g ≠ 1 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hχ (MonoidHom.ext h)
  have h1 : (∑ C : ClassGroup (𝓞 K), χ C) * χ g = ∑ C : ClassGroup (𝓞 K), χ C := by
    rw [Finset.sum_mul, ← Equiv.sum_comp (Equiv.mulRight g) (fun C => χ C)]
    exact Finset.sum_congr rfl fun C _ => by simp [map_mul]
  refine (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hg)
  rw [mul_sub, h1, mul_one, sub_self]

/-! ### The covolume of a class representative and its regularised power -/

/-- The covolume of the representative of an ideal class, as a complex number. -/
def covolComplex (C : ClassGroup (𝓞 K)) : ℂ := ((covolRepr K C : ℝ) : ℂ)

/-- The defining equation of `covolComplex`. -/
private theorem covolC_def (C : ClassGroup (𝓞 K)) :
    covolComplex C = ((covolRepr K C : ℝ) : ℂ) := rfl

/-- The covolume of a class representative is nonzero. -/
private theorem covolC_ne_zero (C : ClassGroup (𝓞 K)) : covolComplex C ≠ 0 := by
  rw [covolC_def]
  exact Complex.ofReal_ne_zero.mpr (covolRepr_pos K C).ne'

/-- The complex power of a covolume, as a function of the exponent. -/
def covolPower (C : ClassGroup (𝓞 K)) : ℂ → ℂ := fun z => covolComplex C ^ z

/-- The regularised covolume power `(covol^s - 1) / s`, entire in the exponent. -/
def covolRegularizedPower (C : ClassGroup (𝓞 K)) : ℂ → ℂ := dslope (covolPower C) 0

/-- The defining equation of `covolPower`. -/
private theorem covolPow_def (C : ClassGroup (𝓞 K)) (z : ℂ) : covolPower C z = covolComplex C ^ z := rfl

/-- The defining equation of `covolRegularizedPower`. -/
private theorem covolSlope_def (C : ClassGroup (𝓞 K)) : covolRegularizedPower C = dslope (covolPower C) 0 := rfl

/-- The covolume power is entire in the exponent. -/
private theorem differentiable_covolPow (C : ClassGroup (𝓞 K)) : Differentiable ℂ (covolPower C) := by
  rw [show covolPower C = fun z : ℂ => covolComplex C ^ z from funext (covolPow_def C)]
  exact (differentiable_id (𝕜 := ℂ)).const_cpow (c := covolComplex C) (Or.inl (covolC_ne_zero C))

/-- The regularised covolume power is entire in the exponent. -/
private theorem differentiable_covolSlope (C : ClassGroup (𝓞 K)) :
    Differentiable ℂ (covolRegularizedPower C) := by
  have h : Differentiable ℂ (covolPower C) := differentiable_covolPow C
  rw [show covolRegularizedPower C = dslope (covolPower C) 0 from rfl, ← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope (f := covolPower C) (c := 0)
    (s := Set.univ) (Filter.univ_mem)).mpr h.differentiableOn

/-- The regularised expansion of a covolume power at `1`. -/
private theorem covolPow_eq_one_add_mul_covolSlope (C : ClassGroup (𝓞 K)) (t : ℂ) :
    covolComplex C ^ t = 1 + t * covolRegularizedPower C t := by
  have h := sub_smul_dslope (covolPower C) (0 : ℂ) t
  rw [covolPow_def, covolPow_def, smul_eq_mul, sub_zero, Complex.cpow_zero] at h
  rw [show covolRegularizedPower C t = dslope (covolPower C) 0 t from rfl]
  linear_combination -h

/-- Dividing the weighted covolume power sum by the exponent gives the weighted slope sum. -/
private theorem sum_mul_covolPow_div (χ₀ : ClassGroup (𝓞 K) →* ℂ) (hχ₀ : χ₀ ≠ 1) {t : ℂ}
    (ht : t ≠ 0) :
    ∑ C : ClassGroup (𝓞 K), χ₀ C * (covolComplex C ^ t / t) =
      ∑ C : ClassGroup (𝓞 K), χ₀ C * covolRegularizedPower C t := by
  have hzero := sum_classCharacter_eq_zero χ₀ hχ₀
  have hsplit : ∑ C : ClassGroup (𝓞 K), χ₀ C * covolComplex C ^ t
      = t * ∑ C : ClassGroup (𝓞 K), χ₀ C * covolRegularizedPower C t := by
    calc ∑ C : ClassGroup (𝓞 K), χ₀ C * covolComplex C ^ t
        = ∑ C : ClassGroup (𝓞 K), χ₀ C * (1 + t * covolRegularizedPower C t) :=
          Finset.sum_congr rfl fun C _ => by rw [covolPow_eq_one_add_mul_covolSlope]
      _ = ∑ C : ClassGroup (𝓞 K), (χ₀ C + t * (χ₀ C * covolRegularizedPower C t)) :=
          Finset.sum_congr rfl fun C _ => by ring
      _ = t * ∑ C : ClassGroup (𝓞 K), χ₀ C * covolRegularizedPower C t := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, hzero, zero_add]
  have hform : ∑ C : ClassGroup (𝓞 K), χ₀ C * (covolComplex C ^ t / t)
      = (∑ C : ClassGroup (𝓞 K), χ₀ C * covolComplex C ^ t) / t := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun C _ => by ring
  rw [hform, hsplit]
  exact mul_div_cancel_left₀ _ ht

attribute [local fun_prop] WeakFEPair.differentiable_Λ₀ differentiable_covolSlope

/-! ### The pole-free completed class-group series -/

/-- The completed class-group `L`-series with the poles of `Λ` removed by `dslope`. -/
def completedClassL (χ₀ : ClassGroup (𝓞 K) →* ℂ) (s : ℂ) : ℂ :=
  (∑ C : ClassGroup (𝓞 K), χ₀ C * covolComplex C ^ s *
      (heckeWeakFEPair K (classRepr K C)).Λ₀ ((nK K : ℂ) * s / 2))
    - (2 / (nK K : ℂ)) * ∑ C : ClassGroup (𝓞 K), χ₀ C * covolRegularizedPower C s
    + (2 / (nK K : ℂ)) * ∑ C : ClassGroup (𝓞 K), χ₀ C * covolRegularizedPower C (s - 1)

/-- The defining equation of `completedClassL`. -/
theorem completedClassL_def (χ₀ : ClassGroup (𝓞 K) →* ℂ) (s : ℂ) :
    completedClassL χ₀ s
      = (∑ C : ClassGroup (𝓞 K), χ₀ C * covolComplex C ^ s *
          (heckeWeakFEPair K (classRepr K C)).Λ₀ ((nK K : ℂ) * s / 2))
        - (2 / (nK K : ℂ)) * ∑ C : ClassGroup (𝓞 K), χ₀ C * covolRegularizedPower C s
        + (2 / (nK K : ℂ)) * ∑ C : ClassGroup (𝓞 K), χ₀ C * covolRegularizedPower C (s - 1) := rfl

/-- The pole-free completed class-group series is entire. -/
theorem differentiable_completedClassL (χ₀ : ClassGroup (𝓞 K) →* ℂ) :
    Differentiable ℂ (completedClassL χ₀) := by
  have hc : ∀ C : ClassGroup (𝓞 K), covolComplex C ≠ 0 := covolC_ne_zero
  rw [show completedClassL χ₀ = fun s : ℂ =>
      (∑ C : ClassGroup (𝓞 K), χ₀ C * covolComplex C ^ s *
        (heckeWeakFEPair K (classRepr K C)).Λ₀ ((nK K : ℂ) * s / 2))
      - (2 / (nK K : ℂ)) * ∑ C : ClassGroup (𝓞 K), χ₀ C * covolRegularizedPower C s
      + (2 / (nK K : ℂ)) * ∑ C : ClassGroup (𝓞 K), χ₀ C * covolRegularizedPower C (s - 1) from rfl]
  fun_prop (disch := exact Or.inl (hc _))

/-! ### The archimedean completing factor -/

/-- The completing archimedean factor of the class-group `L`-series. -/
def archFactor (s : ℂ) : ℂ :=
  (((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2))
    * (Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K)

/-- The defining equation of `archFactor`. -/
theorem archFactor_def (s : ℂ) :
    archFactor (K := K) s = (((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2))
      * (Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) := rfl

/-- The archimedean base is nonzero. -/
private theorem discrFactor_ne_zero : (((|(discr K : ℝ)| : ℝ) : ℂ)) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))

/-- The inverse of the archimedean factor, written through the entire inverses of `Γ_ℝ`, `Γ_ℂ`. -/
private theorem archFactor_inv_eq (s : ℂ) :
    (archFactor (K := K) s)⁻¹
      = (Gammaℂ s)⁻¹ ^ nrComplexPlaces K * (Gammaℝ s)⁻¹ ^ nrRealPlaces K
        * ((((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)))) := by
  rw [archFactor_def, mul_inv, mul_inv, ← inv_pow, ← inv_pow, ← Complex.cpow_neg]
  ring

/-- The inverse of the archimedean factor is entire. -/
theorem differentiable_archFactor_inv : Differentiable ℂ fun s => (archFactor (K := K) s)⁻¹ := by
  have hb := discrFactor_ne_zero (K := K)
  rw [show (fun s : ℂ => (archFactor (K := K) s)⁻¹) = fun s : ℂ =>
      (Gammaℂ s)⁻¹ ^ nrComplexPlaces K * (Gammaℝ s)⁻¹ ^ nrRealPlaces K
        * ((((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)))) from funext archFactor_inv_eq]
  fun_prop (disch := exact Or.inl hb)

/-- The archimedean factor does not vanish on the convergence half-plane. -/
theorem archFactor_ne_zero {s : ℂ} (hs : 1 < s.re) : archFactor (K := K) s ≠ 0 := by
  have hre : 0 < s.re := lt_trans one_pos hs
  have h2pi : ((2 : ℂ) * ((Real.pi : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [archFactor_def]
  refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (discrFactor_ne_zero (K := K))))
    (mul_ne_zero ?_ ?_)
  · exact pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos hre)
  · rw [Complex.Gammaℂ_def]
    exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi))) (Complex.Gamma_ne_zero_of_re_pos hre))

/-! ### The per-class identity -/

/-- On the convergence half-plane the weighted `Λ` value of a class is the archimedean factor
times `constK` times the partial zeta value. -/
private theorem perClass_completedLambda_eq (C : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    covolComplex C ^ s * (heckeWeakFEPair K (classRepr K C)).Λ ((nK K : ℂ) * s / 2)
      = (((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2))
          * (Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K)
          * (constK K) * partialDedekindZeta K C s := by
  have hcov : ((ZLattice.covolume (mixedEmbedding.idealLattice K (classRepr K C)) : ℝ) : ℂ)
      = covolComplex C := by rw [covolC_def]
  rw [heckeLambda_eq_completedPartialZeta K (classRepr K C) hs, mk_classRepr, inv_inv,
    ← constK_def, hcov]
  have h1 : covolComplex C ^ s * covolComplex C ^ (-s) = 1 := by
    rw [← Complex.cpow_add _ _ (covolC_ne_zero C), add_neg_cancel, Complex.cpow_zero]
  rw [show ∀ p q r t u v w : ℂ, p * (q * r * t * u * v * w)
      = (p * r) * q * (t * (u * v)) * w from fun _ _ _ _ _ _ _ => by ring]
  rw [h1, one_mul]
  ring

/-! ### The weighted `Λ` sum equals the pole-free series -/

/-- On the convergence half-plane the weighted sum of the `Λ` values is the pole-free series. -/
private theorem sum_lambda_eq_completedClassL (χ₀ : ClassGroup (𝓞 K) →* ℂ) (hχ₀ : χ₀ ≠ 1) {s : ℂ}
    (hs : 1 < s.re) :
    ∑ C : ClassGroup (𝓞 K), χ₀ C * covolComplex C ^ s *
        (heckeWeakFEPair K (classRepr K C)).Λ ((nK K : ℂ) * s / 2)
      = completedClassL χ₀ s := by
  have hnk : (nK K : ℂ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hhalf : (((nK K : ℝ) / 2 : ℝ) : ℂ) = (nK K : ℂ) / 2 := by push_cast; ring
  have hterm : ∀ C : ClassGroup (𝓞 K),
      χ₀ C * covolComplex C ^ s * (heckeWeakFEPair K (classRepr K C)).Λ ((nK K : ℂ) * s / 2)
        = χ₀ C * covolComplex C ^ s *
            (heckeWeakFEPair K (classRepr K C)).Λ₀ ((nK K : ℂ) * s / 2)
          - (2 / (nK K : ℂ)) * (χ₀ C * (covolComplex C ^ s / s))
          - (2 / (nK K : ℂ)) * (χ₀ C * (covolComplex C ^ (s - 1) / (1 - s))) := by
    intro C
    have hc : covolComplex C ≠ 0 := covolC_ne_zero C
    have hpow : covolComplex C ^ s * (covolComplex C)⁻¹ = covolComplex C ^ (s - 1) := by
      rw [← Complex.cpow_neg_one (covolComplex C), ← Complex.cpow_add _ _ hc,
        show s + (-1) = s - 1 from by ring]
    have hΛ : (heckeWeakFEPair K (classRepr K C)).Λ ((nK K : ℂ) * s / 2)
        = (heckeWeakFEPair K (classRepr K C)).Λ₀ ((nK K : ℂ) * s / 2)
          - 1 / ((nK K : ℂ) * s / 2)
          - (covolComplex C)⁻¹ / ((nK K : ℂ) / 2 - (nK K : ℂ) * s / 2) := by
      simp only [WeakFEPair.Λ,
        show (heckeWeakFEPair K (classRepr K C)).k = (nK K : ℝ) / 2 from rfl,
        show (heckeWeakFEPair K (classRepr K C)).ε = (covolComplex C)⁻¹ from rfl,
        show (heckeWeakFEPair K (classRepr K C)).f₀ = 1 from rfl,
        show (heckeWeakFEPair K (classRepr K C)).g₀ = 1 from rfl,
        hhalf, smul_eq_mul, mul_one]
    have hA : covolComplex C ^ s * (1 / ((nK K : ℂ) * s / 2))
        = (2 / (nK K : ℂ)) * (covolComplex C ^ s / s) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
      field_simp
    have hB : covolComplex C ^ s * ((covolComplex C)⁻¹ / ((nK K : ℂ) / 2 - (nK K : ℂ) * s / 2))
        = (2 / (nK K : ℂ)) * (covolComplex C ^ (s - 1) / (1 - s)) := by
      rw [← hpow]
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      field_simp
    rw [hΛ]
    linear_combination (-(χ₀ C)) * hA + (-(χ₀ C)) * hB
  rw [Finset.sum_congr rfl fun C _ => hterm C]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hSA := sum_mul_covolPow_div χ₀ hχ₀ (t := s) hs0
  have hSB := sum_mul_covolPow_div χ₀ hχ₀ (t := s - 1) (sub_ne_zero.mpr hs1)
  have hneg : ∑ C : ClassGroup (𝓞 K), χ₀ C * (covolComplex C ^ (s - 1) / (1 - s))
      = - ∑ C : ClassGroup (𝓞 K), χ₀ C * (covolComplex C ^ (s - 1) / (s - 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [show (1 : ℂ) - s = -(s - 1) from by ring, div_neg]
    ring
  rw [hneg, hSA, hSB, completedClassL_def]
  ring

/-! ### The completed class-group series on the half-plane -/

/-- On the convergence half-plane the pole-free series is the archimedean factor times `constK`
times the class-character weighted sum of partial zeta values. -/
theorem completedClassL_eq (χ₀ : ClassGroup (𝓞 K) →* ℂ) (hχ₀ : χ₀ ≠ 1) {s : ℂ}
    (hs : 1 < s.re) :
    completedClassL χ₀ s
      = archFactor (K := K) s * (constK K)
          * ∑ C : ClassGroup (𝓞 K), χ₀ C * partialDedekindZeta K C s := by
  rw [← sum_lambda_eq_completedClassL χ₀ hχ₀ hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [archFactor_def]
  linear_combination (χ₀ C) * perClass_completedLambda_eq C hs


theorem exists_differentiable_eq_sum_partialDedekindZeta (K : Type) [Field K] [NumberField K]
    (χ₀ : ClassGroup (𝓞 K) →* ℂ) (hχ₀ : χ₀ ≠ 1) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s = ∑ C : ClassGroup (𝓞 K), χ₀ C * partialDedekindZeta K C s := by
  refine ⟨fun s => (archFactor (K := K) s)⁻¹ * (constK K)⁻¹ * completedClassL χ₀ s, ?_, ?_⟩
  · exact (differentiable_archFactor_inv.mul (differentiable_const _)).mul
      (differentiable_completedClassL χ₀)
  · intro s hs
    dsimp only
    rw [completedClassL_eq χ₀ hχ₀ hs]
    have h1 : (archFactor (K := K) s)⁻¹ * archFactor (K := K) s = 1 :=
      inv_mul_cancel₀ (archFactor_ne_zero hs)
    have h2 : (constK K)⁻¹ * constK K = 1 := inv_mul_cancel₀ (constK_ne_zero K)
    calc (archFactor (K := K) s)⁻¹ * (constK K)⁻¹
          * (archFactor (K := K) s * (constK K) * ∑ C : ClassGroup (𝓞 K),
              χ₀ C * partialDedekindZeta K C s)
        = ((archFactor (K := K) s)⁻¹ * archFactor (K := K) s) * ((constK K)⁻¹ * constK K)
            * ∑ C : ClassGroup (𝓞 K), χ₀ C * partialDedekindZeta K C s := by ring
      _ = ∑ C : ClassGroup (𝓞 K), χ₀ C * partialDedekindZeta K C s := by
          rw [h1, h2, one_mul, one_mul]

end NumberField

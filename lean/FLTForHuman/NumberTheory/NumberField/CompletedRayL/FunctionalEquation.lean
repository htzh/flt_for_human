/-
  The L-series of a narrow ray class character: entireness for `χ ≠ 1`.

  `χ` is a character of `NarrowRayClassGroup K 𝔣` with parity set `S`, and `rayClassLSeries 𝔣 χ` its
  Dirichlet series (`CompletedRayL/Defs.lean`). The statement owed here is
  `exists_differentiable_eq_rayClassLSeries_of_ne_one`: an entire function agreeing with the series on
  its convergence half-plane. It is the analytic input to the prime-sum estimates over ideals of a
  cyclotomic field.

  The proof is the θ-pair of `CompletedRayL/RayKernel.lean` and nothing else. The completed series is a
  finite sum, over the ideal classes, of the Mellin transforms of the χ-weighted θ-kernels
  (`completedRayL_eq_sum_mellin`); each kernel is half of a strong pair of the functional equation
  (`exists_rayPair`), so each Mellin transform is entire; and the archimedean factor relating the two
  is invertible everywhere (`differentiable_inv_rayGammaFactor`). No per-class decomposition, no common
  pole and no root number enter.

  Not here: Hecke's functional equation for a primitive `χ` with a nonzero root number, and the
  Gauss-datum statement it consumes. That is out of the D–S cone; the pair below is what it would be
  assembled from, but its statements are not carried.

  spec-pin: Theorems/Thm_NumberField_exists_differentiable_eq_rayClassLSeries_of_ne_one.lean
  spec-pin: P2M/Sol/S_NumberField_exists_differentiable_eq_rayClassLSeries_of_ne_one.lean
-/
module

public import FLTForHuman.NumberTheory.NumberField.RayClass.CharacterData
public import FLTForHuman.NumberTheory.NumberField.CompletedRayL.Defs
public import FLTForHuman.NumberTheory.NumberField.CompletedRayL.RayKernel
public import FLTForHuman.NumberTheory.NumberField.CompletedRayL.ClassGroupLSeries
public import FLTForHuman.NumberTheory.NumberField.CompletedRayL.ClassGroupBranch
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section

set_option autoImplicit false
set_option linter.style.haveILetI false

open NumberField NumberField.InfinitePlace NumberField.RayClass
  NumberField.RayClassCharacter NumberField.RayClassLSeries
  NumberField.CompletedDedekindZeta Complex NumberField.Units NumberField.Units.dirichletUnitTheorem

open scoped Classical

noncomputable section

namespace NumberField


/-- The wide case of the row, stated without the kernel pair: it is the case in which the inversion's
polar term does not vanish, so `S = ∅` and `χ` is trivial on the finite quotient `(𝓞 K ⧸ 𝔣)ˣ`, hence
`χ` is trivial on every principal ideal coprime to `𝔣` and reads through the ideal class group. Its
`L`-series is then a finite Euler factor times a class-group `L`-series, which is entire by
`exists_differentiable_eq_sum_partialDedekindZeta`. -/
theorem exists_differentiable_eq_rayClassLSeries_of_polarTerm_ne_zero (K : Type) [Field K] [NumberField K]
    (𝔣 : Ideal (𝓞 K)) (h𝔣 : 𝔣 ≠ ⊥) (χ : NarrowRayClassGroup K 𝔣 →* ℂ) (hχ : χ ≠ 1)
    (S : Finset {w : InfinitePlace K // w.IsReal}) (hpar : IsParity K 𝔣 χ S)
    (hpol : rayPolyWeight K S (0 : K) * gaussSummand K 𝔣 χ S h𝔣 (0 : K) ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s = rayClassLSeries K 𝔣 χ s := by
  refine exists_differentiable_eq_rayClassLSeries_of_polarTerm_ne_zero_of_euler K 𝔣 h𝔣 χ hχ S hpar
    hpol (fun s hs => ?_)
  exact rayClassLSeries_eq_eulerFactor_mul_classSum χ
    (classChar χ h𝔣 (chiIdeal_prinFI_eq_one_of_polarTerm hpol hpar))
    (fun y hy => chiIdeal_eq_classChar h𝔣 (chiIdeal_prinFI_eq_one_of_polarTerm hpol hpar) hy) h𝔣 hs

/-- The unit-modulus branch with a nonempty parity set: this is the Hecke-sign case, where the
inversion's coset factorisation is unavailable at `𝔣 = ⊤` and the dual series must be taken with the
constant Gauss layer `1` instead of `gaussSummand` (whose value at `𝔣 = ⊤` depends on a
`Classical.choose` representative).

The proof is the `hpol` branch's shape with the layer-`1` pair of `RayKernel`: `IsParity` at `⊤` makes
the weight `uWeight` constant (`rayTheta_top_eq`), the unshifted Poisson law with the constant layer
inverts the primal θ (`rayTopPointwise`), and because `S ≠ ∅` the `z = 0` term of the layer-`1` dual
vanishes (`rayPolyWeight S 0 = 0`), so the two kernels form a **strong** pair (`exists_rayPair_top`). -/
theorem exists_differentiable_eq_rayClassLSeries_of_modulus_top_of_ne_empty (K : Type) [Field K]
    [NumberField K] (χ : NarrowRayClassGroup K ⊤ →* ℂ) (hχ : χ ≠ 1)
    (S : Finset {w : InfinitePlace K // w.IsReal}) (hpar : IsParity K ⊤ χ S) (hS : S ≠ ∅) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s = rayClassLSeries K ⊤ χ s := by
  have _ := hχ
  classical
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
  have hT : (⊤ : Ideal (𝓞 K)) ≠ ⊥ := by simp
  choose P hstrong hk hf hg using fun C : ClassGroup (𝓞 K) =>
    exists_rayPair_top (K := K) (χ := χ) (S := S) (𝔞 := classRepr K C) hpar hSne
  refine ⟨fun s => (rayGammaFactor K (⊤ : Ideal (𝓞 K)) S s)⁻¹ *
      ∑ C : ClassGroup (𝓞 K),
        rayGammaConst K (⊤ : Ideal (𝓞 K)) S (classRepr K C) hT
          * (P C).Λ ((nK K : ℂ) * s / 2), ?_, ?_⟩
  · refine Differentiable.mul (differentiable_inv_rayGammaFactor K ⊤ S hT) ?_
    exact Differentiable.fun_sum (u := Finset.univ) fun C _ =>
      Differentiable.const_mul ((hstrong C).differentiable_Λ.comp
        (by fun_prop : Differentiable ℂ fun s : ℂ => (nK K : ℂ) * s / 2))
        (rayGammaConst K (⊤ : Ideal (𝓞 K)) S (classRepr K C) hT)
  · intro s hs
    have hne : rayGammaFactor K (⊤ : Ideal (𝓞 K)) S s ≠ 0 := by
      have h1 : Gammaℝ s ^ (nrRealPlaces K - S.card) ≠ 0 :=
        pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos (lt_trans one_pos hs))
      have h2 : Gammaℝ (s + 1) ^ S.card ≠ 0 :=
        pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith))
      have h3 : Gammaℂ s ^ nrComplexPlaces K ≠ 0 := by
        refine pow_ne_zero _ ?_
        rw [← Gammaℝ_mul_Gammaℝ_add_one s]
        exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos (lt_trans one_pos hs))
          (Gammaℝ_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith))
      have h4 : (((|(discr K : ℝ)| * (Ideal.absNorm (⊤ : Ideal (𝓞 K)) : ℝ)) : ℂ)) ^ (s / 2) ≠ 0 := by
        refine Complex.cpow_ne_zero_iff.mpr (Or.inl ?_)
        have h1 : (0:ℝ) < |(discr K : ℝ)| :=
          abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero K)
        have h2 : (0:ℝ) < (Ideal.absNorm (⊤ : Ideal (𝓞 K)) : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hT))
        simpa using (mul_pos h1 h2).ne'
      simpa only [rayGammaFactor] using mul_ne_zero (mul_ne_zero (mul_ne_zero h4 h1) h2) h3
    have hcompl : completedRayL K (⊤ : Ideal (𝓞 K)) χ S s
        = rayGammaFactor K (⊤ : Ideal (𝓞 K)) S s * rayClassLSeries K (⊤ : Ideal (𝓞 K)) χ s := by
      rw [completedRayL, rayGammaFactor, Complex.ofReal_mul]
    rw [show rayClassLSeries K (⊤ : Ideal (𝓞 K)) χ s
        = (rayGammaFactor K (⊤ : Ideal (𝓞 K)) S s)⁻¹
            * completedRayL K (⊤ : Ideal (𝓞 K)) χ S s from by
      rw [hcompl, inv_mul_cancel_left₀ hne]]
    rw [completedRayL_eq_sum_mellin K (⊤ : Ideal (𝓞 K)) χ S hT hs]
    refine congr_arg₂ (· * ·) rfl (Finset.sum_congr rfl fun C _ => ?_)
    rw [(hstrong C).Λ_eq, hf C]

/-- The unit-modulus branch of the row: at `𝔣 = ⊤` the inversion's coset factorisation degenerates
(the weight is the Hecke weight, not a character twist), so the kernel pair does not apply; this is the
pin's `hole_top`/`wallConj_top` case. `IsParity` is then vacuous at `𝔣 = ⊤` (`α - 1 ∈ ⊤` always), so the
statement is the entireness of a narrow class character's `L`-series. -/
theorem exists_differentiable_eq_rayClassLSeries_of_modulus_top (K : Type) [Field K] [NumberField K]
    (χ : NarrowRayClassGroup K ⊤ →* ℂ) (hχ : χ ≠ 1)
    (S : Finset {w : InfinitePlace K // w.IsReal}) (hpar : IsParity K ⊤ χ S) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s = rayClassLSeries K ⊤ χ s := by
  by_cases hS : S = ∅
  · subst hS
    have htriv : ∀ (α : 𝓞 K) (hα : α ≠ 0),
        Units.mk0 (prinFI K α) (prinFI_ne_zero K hα) ∈ coprimeToModulus K (⊤ : Ideal (𝓞 K)) →
          chiIdeal K (⊤ : Ideal (𝓞 K)) χ (prinFI K α) = 1 := by
      intro α hα _
      have h := hpar α hα (by simp)
      rw [h, signAt_empty]
    obtain ⟨χ₀, hχ₀, hfac⟩ :=
      exists_classCharacter_of_trivial_on_principal (𝔣 := (⊤ : Ideal (𝓞 K))) (by simp) hχ htriv
    refine exists_differentiable_eq_rayClassLSeries_of_mul_classSum
      (wideEulerFactor χ₀ (K := K) (𝔣 := (⊤ : Ideal (𝓞 K))) (by simp))
      (differentiable_wideEulerFactor χ₀ (by simp)) χ₀ hχ₀ (fun s hs => ?_)
    exact rayClassLSeries_eq_eulerFactor_mul_classSum χ χ₀ hfac (by simp) hs
  · exact exists_differentiable_eq_rayClassLSeries_of_modulus_top_of_ne_empty K χ hχ S hpar hS

/-- Entireness of the non-trivial narrow ray class L-series.
`completedRayL` is a finite sum of the Mellin transforms of the θ-kernels of the ideal classes
(`completedRayL_eq_sum_mellin`), and each kernel is half of a strong pair of the functional equation
(`exists_rayPair`), so each Mellin transform is entire. Dividing by the archimedean factor, which is
invertible everywhere (`differentiable_inv_rayGammaFactor`), gives an entire function agreeing with
the Dirichlet series on its convergence half-plane. -/
theorem exists_differentiable_eq_rayClassLSeries_of_ne_one (K : Type) [Field K] [NumberField K]
    (𝔣 : Ideal (𝓞 K)) (h𝔣 : 𝔣 ≠ ⊥)
    (χ : NarrowRayClassGroup K 𝔣 →* ℂ) (hχ : χ ≠ 1)
    (S : Finset {w : InfinitePlace K // w.IsReal}) (hpar : IsParity K 𝔣 χ S) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s = rayClassLSeries K 𝔣 χ s := by
  classical
  by_cases htop : 𝔣 = ⊤
  · subst htop
    exact exists_differentiable_eq_rayClassLSeries_of_modulus_top K χ hχ S hpar
  have hfin : Fintype (𝓞 K ⧸ 𝔣) := by
    haveI := Ideal.finiteQuotientOfFreeOfNeBot 𝔣 h𝔣
    exact Fintype.ofFinite _
  letI := hfin
  by_cases hpol : rayPolyWeight K S (0 : K) * gaussSummand K 𝔣 χ S h𝔣 (0 : K) = 0
  swap
  · exact exists_differentiable_eq_rayClassLSeries_of_polarTerm_ne_zero K 𝔣 h𝔣 χ hχ S hpar hpol
  let x₀ : ClassGroup (𝓞 K) → K := fun C =>
    Classical.choose (exists_isCoprimeGenerator K 𝔣 χ (classRepr K C) h𝔣)
  have hx₀ : ∀ C, IsCoprimeGenerator K 𝔣 χ (classRepr K C) (x₀ C) := fun C =>
    Classical.choose_spec (exists_isCoprimeGenerator K 𝔣 χ (classRepr K C) h𝔣)
  choose P hstrong hk hf hg using fun C : ClassGroup (𝓞 K) =>
    exists_rayPair K 𝔣 χ S (classRepr K C) h𝔣 htop hpar hχ (hx₀ C) hpol
  have hz : (((|(discr K : ℝ)| * (Ideal.absNorm 𝔣 : ℝ)) : ℂ)) ≠ 0 := by
    have h1 : (0:ℝ) < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero K)
    have h2 : (0:ℝ) < (Ideal.absNorm 𝔣 : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h𝔣)
    simpa using (mul_pos h1 h2).ne'
  refine ⟨fun s => (rayGammaFactor K 𝔣 S s)⁻¹ *
      ∑ C : ClassGroup (𝓞 K),
        rayGammaConst K 𝔣 S (classRepr K C) h𝔣 * (P C).Λ ((nK K : ℂ) * s / 2), ?_, ?_⟩
  · refine Differentiable.mul (differentiable_inv_rayGammaFactor K 𝔣 S h𝔣) ?_
    exact Differentiable.fun_sum (u := Finset.univ) fun C _ =>
      Differentiable.const_mul ((hstrong C).differentiable_Λ.comp
        (by fun_prop : Differentiable ℂ fun s : ℂ => (nK K : ℂ) * s / 2))
        (rayGammaConst K 𝔣 S (classRepr K C) h𝔣)
  · intro s hs
    have hne : rayGammaFactor K 𝔣 S s ≠ 0 := by
      have h1 : Gammaℝ s ^ (nrRealPlaces K - S.card) ≠ 0 :=
        pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos (lt_trans one_pos hs))
      have h2 : Gammaℝ (s + 1) ^ S.card ≠ 0 :=
        pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith))
      have h3 : Gammaℂ s ^ nrComplexPlaces K ≠ 0 := by
        refine pow_ne_zero _ ?_
        rw [← Gammaℝ_mul_Gammaℝ_add_one s]
        exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos (lt_trans one_pos hs))
          (Gammaℝ_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith))
      have h4 : (((|(discr K : ℝ)| * (Ideal.absNorm 𝔣 : ℝ)) : ℂ)) ^ (s / 2) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl hz)
      simpa only [rayGammaFactor] using mul_ne_zero (mul_ne_zero (mul_ne_zero h4 h1) h2) h3
    have hcompl : completedRayL K 𝔣 χ S s
        = rayGammaFactor K 𝔣 S s * rayClassLSeries K 𝔣 χ s := by
      rw [completedRayL, rayGammaFactor, Complex.ofReal_mul]
    rw [show rayClassLSeries K 𝔣 χ s
        = (rayGammaFactor K 𝔣 S s)⁻¹ * completedRayL K 𝔣 χ S s from by
      rw [hcompl, inv_mul_cancel_left₀ hne]]
    rw [completedRayL_eq_sum_mellin K 𝔣 χ S h𝔣 hs]
    refine congr_arg₂ (· * ·) rfl (Finset.sum_congr rfl fun C _ => ?_)
    rw [(hstrong C).Λ_eq, hf C]
end NumberField

end

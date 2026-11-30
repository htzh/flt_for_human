/-
  The archimedean Mellin atom of a narrow ray class character.

  For `a : K` and a scale `c > 0`, the Mellin integral of the Gaussian times the parity weight

    `∫ p in (0,∞) × logSpace, rayMellinWeight K S s p · exp (-π c ∑_w placeParam p w · (w a)²)`

  is `c ^ (-(nK s + |S|)/2)` times the archimedean block
  `Γ_ℝ(s+1)^{|S|} Γ_ℝ(s)^{r₁-|S|} Γ_ℂ(s)^{r₂}` times `|N a|^{-s}` times the parity leftover
  `∏_{v∈S} |v a|^{-1}`, all over the fundamental-box constant `(2^{r₁-1} · nK · reg)⁻¹`.

  That computation is the analytic heart of the unfolding: the parity weight shifts the per-place
  exponent `mult·s/2` by `1/2` exactly at the places of `S`, which is what turns the `Γ_ℝ(s)^{r₁}`
  block into `Γ_ℝ(s+1)^{|S|} Γ_ℝ(s)^{r₁-|S|}`, and the `∏_{v∈S} |v a|^{-1}` it leaves behind is
  cancelled by `signAt · rayPolyWeight`. Nothing here mentions a kernel or an ideal class.

-/
import FLTForHuman.NumberTheory.NumberField.CompletedDedekindZeta.Mellin
import FLTForHuman.NumberTheory.NumberField.CompletedRayL.Defs
import FLTForHuman.NumberTheory.NumberField.CompletedRayL.RayTheta

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix Module WithLp MeasureTheory Real NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open NumberField.Units NumberField.Units.dirichletUnitTheorem
open NumberField.CompletedDedekindZeta
open NumberField.RayClass NumberField.RayClassCharacter NumberField.RayClassLSeries
open _root_.Complex hiding exp
open Asymptotics Filter Set
open scoped Classical RealInnerProductSpace nonZeroDivisors Topology

noncomputable section

namespace NumberField.RayClassLSeries

variable (K : Type) [Field K] [NumberField K]
variable (S : Finset {w : InfinitePlace K // w.IsReal})

/-! ## The per-place Mellin exponent -/
/-! ### The per-place Mellin exponent -/

/-- The Mellin exponent at the place `w`: `mult w * s / 2`, plus `1/2` at the real places of `S`.
The extra `1/2` is the `√(placeParam)` of `rayMellinWeight`, paired with the polynomial weight
`∏_{v∈S} x_v` in the summand. -/
def rayExp (s : ℂ) (w : InfinitePlace K) : ℂ :=
  (mult w : ℂ) * (s / 2) +
    if h : IsReal w then
      (if (⟨w, h⟩ : {w : InfinitePlace K // IsReal w}) ∈ S then (1 : ℂ) / 2 else 0)
    else 0

private theorem mult_eq_one_of_isReal {w : InfinitePlace K} (h : IsReal w) : mult w = 1 :=
  mult_isReal ⟨w, h⟩

private theorem mult_eq_two_of_not_isReal {w : InfinitePlace K} (h : ¬ IsReal w) : mult w = 2 := by
  simp only [InfinitePlace.mult, h, ite_false]

private theorem rayExp_of_mem {s : ℂ} {w : InfinitePlace K} (h : IsReal w)
    (hm : (⟨w, h⟩ : {w : InfinitePlace K // IsReal w}) ∈ S) :
    rayExp K S s w = (mult w : ℂ) * (s / 2) + 1 / 2 := by
  unfold rayExp
  rw [dite_eq_left h, ite_eq_left hm]

private theorem rayExp_of_not_mem {s : ℂ} {w : InfinitePlace K} (h : IsReal w)
    (hm : (⟨w, h⟩ : {w : InfinitePlace K // IsReal w}) ∉ S) :
    rayExp K S s w = (mult w : ℂ) * (s / 2) := by
  unfold rayExp
  rw [dite_eq_left h, ite_eq_right hm, add_zero]

private theorem rayExp_of_isComplex {s : ℂ} {w : InfinitePlace K} (h : ¬ IsReal w) :
    rayExp K S s w = (mult w : ℂ) * (s / 2) := by
  unfold rayExp
  rw [dite_eq_right h, add_zero]

private theorem re_mul_half (m : ℕ) (s : ℂ) :
    (((m : ℂ) * (s / 2))).re = (m : ℝ) * s.re / 2 := by
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.div_ofNat_re]
  ring

private theorem rayExp_re_pos {s : ℂ} (hs : 1 < s.re) (w : InfinitePlace K) :
    0 < (rayExp K S s w).re := by
  have hs0 : 0 < s.re := lt_trans one_pos hs
  have hm : (0:ℝ) < (mult w : ℝ) := by exact_mod_cast mult_pos (w := w)
  by_cases h : IsReal w
  · by_cases hmem : (⟨w, h⟩ : {w : InfinitePlace K // IsReal w}) ∈ S
    · rw [rayExp_of_mem K S h hmem]
      have hre : (((mult w : ℂ) * (s / 2) + (1:ℂ)/2)).re = (mult w : ℝ) * s.re / 2 + 1/2 := by
        rw [Complex.add_re, re_mul_half]
        norm_num
      rw [hre]
      nlinarith
    · rw [rayExp_of_not_mem K S h hmem, re_mul_half]
      positivity
  · rw [rayExp_of_isComplex K S h, re_mul_half]
    positivity

/-! ### The exponent sum and the scale (c) bookkeeping -/

/-- `∏ w, c ^ (f w) = c ^ (∑ w, f w)` for `c ≠ 0`. -/
private theorem prod_cpow_const {c : ℂ} (hc : c ≠ 0) (f : InfinitePlace K → ℂ) :
    (∏ w : InfinitePlace K, c ^ (f w)) = c ^ (∑ w, f w) := by
  classical
  induction (Finset.univ : Finset (InfinitePlace K)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Complex.cpow_add _ _ hc]

/-- `∑_w rayExp = (nK·s + |S|)/2`: the exponent the scale `c = rayScale` is raised to. -/
theorem sum_rayExp (s : ℂ) :
    (∑ w : InfinitePlace K, rayExp K S s w) = (nK K : ℂ) * (s / 2) + (S.card : ℂ) / 2 := by
  have h1 : (∑ w : InfinitePlace K, (mult w : ℂ) * (s / 2)) = (nK K : ℂ) * (s / 2) := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, sum_mult_eq]
  have h2 : (∑ w : InfinitePlace K,
      (if h : IsReal w then
        (if (⟨w, h⟩ : {w : InfinitePlace K // IsReal w}) ∈ S then (1:ℂ)/2 else 0) else 0))
      = (S.card : ℂ) / 2 := by
    classical
    have hsub : (∑ w : InfinitePlace K,
        (if h : IsReal w then
          (if (⟨w, h⟩ : {w : InfinitePlace K // IsReal w}) ∈ S then (1:ℂ)/2 else 0) else 0))
        = ∑ v : {w : InfinitePlace K // IsReal w}, (if v ∈ S then (1:ℂ)/2 else 0) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (p := IsReal)
        (f := fun w => if h : IsReal w then
          (if (⟨w, h⟩ : {w : InfinitePlace K // IsReal w}) ∈ S then (1:ℂ)/2 else 0) else 0)]
      have hzero : (∑ v : {w : InfinitePlace K // ¬ IsReal w},
          (if h : IsReal v.1 then
            (if (⟨v.1, h⟩ : {w : InfinitePlace K // IsReal w}) ∈ S then (1:ℂ)/2 else 0)
            else 0)) = 0 :=
        Finset.sum_eq_zero fun v _ => by rw [dite_eq_right v.2]
      rw [hzero, add_zero]
      exact Finset.sum_congr rfl fun v _ => by rw [dite_eq_left v.2]
    rw [hsub, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    ring
  simp only [rayExp, Finset.sum_add_distrib]
  rw [h1, h2]

/-! ### The archimedean block with the parity shift -/

theorem prod_gammaFactor_eq_S {s : ℂ} (hs : 1 < s.re) {x : mixedSpace K}
    (hx : ∀ w, normAtPlace w x ≠ 0) :
    (∏ w : InfinitePlace K,
        (((π * normAtPlace w x ^ 2 : ℝ) : ℂ) ^ (-(rayExp K S s w))
          * Complex.Gamma (rayExp K S s w)))
      = Gammaℝ (s + 1) ^ S.card * Gammaℝ s ^ (nrRealPlaces K - S.card)
        * (Gammaℂ s * (2:ℂ) ^ (s - 1)) ^ nrComplexPlaces K
        * (∏ w : InfinitePlace K, ((normAtPlace w x : ℝ) : ℂ) ^ (-((w.mult : ℂ) * s)))
        * (∏ v ∈ S, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(1 : ℂ))) := by
  classical
  have hpos : ∀ w, 0 < normAtPlace w x := fun w =>
    lt_of_le_of_ne (normAtPlace_nonneg w x) (Ne.symm (hx w))
  -- per real place
  have _hs := hs
  have hrealS : ∀ v ∈ S,
      (((π * normAtPlace v.1 x ^ 2 : ℝ) : ℂ) ^ (-(rayExp K S s v.1))
          * Complex.Gamma (rayExp K S s v.1))
        = Gammaℝ (s + 1) * ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s + 1)) := by
    intro v hv
    rw [rayExp_of_mem K S v.2 hv,
      show ((mult v.1 : ℂ) * (s / 2) + (1:ℂ)/2) = ((s + 1) / 2) from by
        rw [mult_eq_one_of_isReal K v.2]; push_cast; ring]
    have h := gammaFactor_isReal (a := normAtPlace v.1 x ^ 2)
      (pow_pos (hpos v.1) 2) (s + 1)
    rw [h, Complex.ofReal_pow,
      ofReal_pow_cpow (hpos v.1).le 2 (-((s + 1) / 2)),
      show ((2:ℕ):ℂ) * (-((s+1)/2)) = -(s+1) from by push_cast; ring]
  have hrealN : ∀ v : {w : InfinitePlace K // IsReal w}, v ∉ S →
      (((π * normAtPlace v.1 x ^ 2 : ℝ) : ℂ) ^ (-(rayExp K S s v.1))
          * Complex.Gamma (rayExp K S s v.1))
        = Gammaℝ s * ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s)) := by
    intro v hv
    rw [rayExp_of_not_mem K S v.2 hv, mult_eq_one_of_isReal K v.2, Nat.cast_one, one_mul]
    have h := gammaFactor_isReal (a := normAtPlace v.1 x ^ 2)
      (pow_pos (hpos v.1) 2) s
    rw [h, Complex.ofReal_pow,
      ofReal_pow_cpow (hpos v.1).le 2 (-(s / 2)),
      show ((2:ℕ):ℂ) * (-(s/2)) = -s from by push_cast; ring]
  have hcplx : ∀ v : {w : InfinitePlace K // IsComplex w},
      (((π * normAtPlace v.1 x ^ 2 : ℝ) : ℂ) ^ (-(rayExp K S s v.1))
          * Complex.Gamma (rayExp K S s v.1))
        = Gammaℂ s * (2:ℂ) ^ (s - 1) * ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(2*s)) := by
    intro v
    rw [rayExp_of_isComplex K S (not_isReal_iff_isComplex.mpr v.2), mult_eq_two_of_not_isReal K
      (not_isReal_iff_isComplex.mpr v.2)]
    simp only [Nat.cast_ofNat]
    rw [show ((2:ℂ) * (s / 2)) = s from by ring]
    have h := gammaFactor_isComplex (a := normAtPlace v.1 x ^ 2)
      (pow_pos (hpos v.1) 2) s
    rw [h, Complex.ofReal_pow,
      ofReal_pow_cpow (hpos v.1).le 2 (-s),
      show ((2:ℕ):ℂ) * (-s) = -(2*s) from by push_cast; ring]
  classical
  -- the per-place form, abbreviated
  set F : InfinitePlace K → ℂ := fun w =>
    (((π * normAtPlace w x ^ 2 : ℝ) : ℂ) ^ (-(rayExp K S s w))
      * Complex.Gamma (rayExp K S s w)) with hFdef
  have hS : ∀ v ∈ S,
      F v.1 = Gammaℝ (s + 1) * ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s + 1)) := hrealS
  have hSc : ∀ v ∈ Sᶜ,
      F v.1 = Gammaℝ s * ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s)) :=
    fun v hv => hrealN v (by simpa using hv)
  have hC : ∀ v : {w : InfinitePlace K // IsComplex w},
      F v.1 = Gammaℂ s * (2:ℂ) ^ (s - 1) * ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(2*s)) := hcplx
  have hcard : (Sᶜ).card = nrRealPlaces K - S.card := by
    rw [Finset.card_compl]
  have hnorm : (∏ v ∈ S, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s + 1)))
        * (∏ v ∈ Sᶜ, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s)))
        * (∏ w : {w : InfinitePlace K // IsComplex w},
            ((normAtPlace w.1 x : ℝ) : ℂ) ^ (-(2*s)))
      = (∏ w : InfinitePlace K, ((normAtPlace w x : ℝ) : ℂ) ^ (-((w.mult : ℂ) * s)))
        * (∏ v ∈ S, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(1 : ℂ))) := by
    have hA : (∏ v ∈ S, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s + 1)))
        = (∏ v ∈ S, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s)))
          * (∏ v ∈ S, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(1 : ℂ))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [show (-(s + 1) : ℂ) = -(s) + -(1 : ℂ) from by ring,
        Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hpos v.1).ne')]
    have hB : (∏ v ∈ S, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s)))
          * (∏ v ∈ Sᶜ, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s)))
        = ∏ v : {w : InfinitePlace K // IsReal w},
            ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s)) :=
      Finset.prod_mul_prod_compl S _
    have hC : (∏ v : {w : InfinitePlace K // IsReal w},
            ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s)))
        = ∏ v : {w : InfinitePlace K // IsReal w},
            ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-((v.1.mult : ℂ) * s)) := by
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [mult_eq_one_of_isReal K v.2, Nat.cast_one, one_mul]
    have hD : (∏ v : {w : InfinitePlace K // IsComplex w},
            ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(2*s)))
        = ∏ v : {w : InfinitePlace K // IsComplex w},
            ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-((v.1.mult : ℂ) * s)) := by
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [mult_eq_two_of_not_isReal K (not_isReal_iff_isComplex.mpr v.2), Nat.cast_ofNat]
    have hE : (∏ v : {w : InfinitePlace K // IsReal w},
            ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-((v.1.mult : ℂ) * s)))
          * (∏ v : {w : InfinitePlace K // IsComplex w},
            ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-((v.1.mult : ℂ) * s)))
        = ∏ w : InfinitePlace K,
            ((normAtPlace w x : ℝ) : ℂ) ^ (-((w.mult : ℂ) * s)) :=
      (InfinitePlace.prod_eq_prod_mul_prod (K := K)
        (f := fun w => ((normAtPlace w x : ℝ) : ℂ) ^ (-((w.mult : ℂ) * s)))).symm
    calc ((∏ v ∈ S, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s + 1)))
          * (∏ v ∈ Sᶜ, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s))))
          * (∏ w : {w : InfinitePlace K // IsComplex w},
              ((normAtPlace w.1 x : ℝ) : ℂ) ^ (-(2*s)))
        = (((∏ v ∈ S, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s)))
            * (∏ v ∈ S, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(1 : ℂ))))
          * (∏ v ∈ Sᶜ, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s))))
          * (∏ w : {w : InfinitePlace K // IsComplex w},
              ((normAtPlace w.1 x : ℝ) : ℂ) ^ (-(2*s))) := by rw [hA]
      _ = (((∏ v ∈ S, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s)))
            * (∏ v ∈ Sᶜ, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s))))
          * (∏ w : {w : InfinitePlace K // IsComplex w},
              ((normAtPlace w.1 x : ℝ) : ℂ) ^ (-(2*s))))
          * (∏ v ∈ S, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(1 : ℂ))) := by ring
      _ = (((∏ v : {w : InfinitePlace K // IsReal w},
              ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s))))
          * (∏ w : {w : InfinitePlace K // IsComplex w},
              ((normAtPlace w.1 x : ℝ) : ℂ) ^ (-(2*s))))
          * (∏ v ∈ S, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(1 : ℂ))) := by rw [hB]
      _ = (((∏ v : {w : InfinitePlace K // IsReal w},
              ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-((v.1.mult : ℂ) * s))))
          * (∏ w : {w : InfinitePlace K // IsComplex w},
              ((normAtPlace w.1 x : ℝ) : ℂ) ^ (-((w.1.mult : ℂ) * s))))
          * (∏ v ∈ S, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(1 : ℂ))) := by rw [hC, hD]
      _ = (∏ w : InfinitePlace K, ((normAtPlace w x : ℝ) : ℂ) ^ (-((w.mult : ℂ) * s)))
          * (∏ v ∈ S, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(1 : ℂ))) := by rw [hE]
  have hreal : (∏ v : {w : InfinitePlace K // IsReal w}, F v.1)
      = Gammaℝ (s + 1) ^ S.card * Gammaℝ s ^ (Sᶜ).card
        * ((∏ v ∈ S, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s + 1)))
          * (∏ v ∈ Sᶜ, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s)))) := by
    rw [← Finset.prod_mul_prod_compl S (f := fun v : {w : InfinitePlace K // IsReal w} => F v.1),
      Finset.prod_congr rfl hS, Finset.prod_congr rfl hSc, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
    ring
  have hcplx' : (∏ v : {w : InfinitePlace K // IsComplex w}, F v.1)
      = (Gammaℂ s * (2:ℂ) ^ (s - 1)) ^ nrComplexPlaces K
        * (∏ v : {w : InfinitePlace K // IsComplex w},
            ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(2*s))) := by
    rw [Finset.prod_congr rfl (fun v _ => hC v), Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ,
      nrComplexPlaces]
    ring
  calc (∏ w : InfinitePlace K, F w)
      = (∏ v : {w : InfinitePlace K // IsReal w}, F v.1)
          * (∏ v : {w : InfinitePlace K // IsComplex w}, F v.1) :=
        InfinitePlace.prod_eq_prod_mul_prod (K := K) (f := F)
    _ = (Gammaℝ (s + 1) ^ S.card * Gammaℝ s ^ (Sᶜ).card * (Gammaℝ (s + 1) ^ 0
            * ((∏ v ∈ S, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s + 1)))
              * (∏ v ∈ Sᶜ, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s))))) + 0) * 0
          + (Gammaℝ (s + 1) ^ S.card * Gammaℝ s ^ (Sᶜ).card
            * ((∏ v ∈ S, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s + 1)))
              * (∏ v ∈ Sᶜ, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s)))))
          * ((Gammaℂ s * (2:ℂ) ^ (s - 1)) ^ nrComplexPlaces K
            * (∏ v : {w : InfinitePlace K // IsComplex w},
                ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(2*s)))) := by
        rw [hreal, hcplx']; ring
    _ = (Gammaℝ (s + 1) ^ S.card * Gammaℝ s ^ (nrRealPlaces K - S.card)
          * (Gammaℂ s * (2:ℂ) ^ (s - 1)) ^ nrComplexPlaces K)
          * ((∏ v ∈ S, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s + 1)))
            * (∏ v ∈ Sᶜ, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(s)))
            * (∏ v : {w : InfinitePlace K // IsComplex w},
                ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(2*s)))) := by
        rw [hcard]; ring
    _ = (Gammaℝ (s + 1) ^ S.card * Gammaℝ s ^ (nrRealPlaces K - S.card)
          * (Gammaℂ s * (2:ℂ) ^ (s - 1)) ^ nrComplexPlaces K)
          * ((∏ w : InfinitePlace K, ((normAtPlace w x : ℝ) : ℂ) ^ (-((w.mult : ℂ) * s)))
            * (∏ v ∈ S, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(1 : ℂ)))) := by
        rw [hnorm]
    _ = Gammaℝ (s + 1) ^ S.card * Gammaℝ s ^ (nrRealPlaces K - S.card)
          * (Gammaℂ s * (2:ℂ) ^ (s - 1)) ^ nrComplexPlaces K
          * (∏ w : InfinitePlace K, ((normAtPlace w x : ℝ) : ℂ) ^ (-((w.mult : ℂ) * s)))
          * (∏ v ∈ S, ((normAtPlace v.1 x : ℝ) : ℂ) ^ (-(1 : ℂ))) := by
        ring

/-! ### The sign / polynomial collapse -/

/-- `sign(t) · t = |t|` read in `ℂ` through the `ℤ` cast of `SignType.sign`. -/
theorem intSign_mul_eq_abs (t : ℝ) :
    (((SignType.sign t : ℤ)) : ℂ) * ((t : ℝ) : ℂ) = ((|t| : ℝ) : ℂ) := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · rw [sign_neg ht, abs_of_neg ht]
    simp
  · subst ht
    simp
  · rw [sign_pos ht, abs_of_pos ht]
    simp

/-- **The collapse**: the sign character times the polynomial weight is the product of the absolute
place values — exactly what cancels the `∏_{v∈S} |v a|^{-1}` left by `prod_gammaFactor_eq_S`. -/
theorem signAt_mul_rayPolyWeight (a : K) :
    signAt K S a * rayPolyWeight K S a
      = ∏ v ∈ S, ((normAtPlace v.1 (mixedEmbedding K a) : ℝ) : ℂ) := by
  rw [signAt, rayPolyWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [intSign_mul_eq_abs, normAtPlace_apply,
    ← InfinitePlace.norm_embedding_of_isReal v.2 a, Real.norm_eq_abs]

/-! ### The χ-weighted Mellin atom -/

/-- **The χ-side Mellin atom.** The Mellin integral of the Gaussian at a nonzero `a : K`, with the
parity weight `∏_{v∈S} √(placeParam)` of `rayMellinWeight` and a scale `c` on the quadratic form.
It is `c^{-(nK·s+|S|)/2}` times the archimedean block
`Γ_ℝ(s+1)^{|S|} Γ_ℝ(s)^{r₁-|S|} Γ_ℂ(s)^{r₂}`, times `|N a|^{-s}`, times the parity leftover
`∏_{v∈S} |v a|^{-1}` that `signAt_mul_rayPolyWeight` cancels. -/
theorem perElement_integral_eq_S (a : K) (ha_ne : a ≠ 0) {c : ℝ} (hc : 0 < c) {s : ℂ}
    (hs : 1 < s.re) :
    ∫ p in (Set.Ioi (0:ℝ)) ×ˢ (Set.univ : Set (logSpace K)),
        rayMellinWeight K S s p
          * cexp ((-(π * c * ∑ w : InfinitePlace K, placeParam K p w * (w a) ^ 2) : ℝ) : ℂ)
      = ((((2:ℝ) ^ ((nrRealPlaces K : ℤ) - 1) * nK K * regulator K : ℝ)⁻¹ : ℂ))
        * (((c : ℝ) : ℂ) ^ (-(((nK K : ℂ) * s + (S.card : ℂ)) / 2)))
        * (Gammaℝ (s + 1) ^ S.card * Gammaℝ s ^ (nrRealPlaces K - S.card)
            * (Gammaℂ s * (2:ℂ) ^ (s - 1)) ^ nrComplexPlaces K)
        * (((|(Algebra.norm ℚ a : ℚ)| : ℝ) : ℂ) ^ (-s))
        * (∏ v ∈ S, ((normAtPlace v.1 (mixedEmbedding K a) : ℝ) : ℂ) ^ (-(1 : ℂ))) := by
    classical
    have ha_pos : ∀ w : InfinitePlace K, (0:ℝ) < w a := fun w => pos_iff.mpr ha_ne
    have hnK : 1 ≤ nK K := Module.finrank_pos
    have hBset : {τ : realSpace K | ∀ w, 0 < τ w} = Set.univ.pi fun _ => Set.Ioi (0:ℝ) :=
      Set.ext fun τ => by simp
    have hBmeas : MeasurableSet {τ : realSpace K | ∀ w, 0 < τ w} :=
      hBset ▸ MeasurableSet.univ_pi fun _ => measurableSet_Ioi
    -- the Gaussian times the scale-free part of the Mellin weight, as a function of `placeParam`
    set G : realSpace K → ℂ := fun τ =>
      cexp ((-(π * c * ∑ w, τ w * (w a) ^ 2) : ℝ) : ℂ)
        * ((∏ w : InfinitePlace K, τ w ^ w.mult : ℝ) : ℂ) ^ ((s - 2) / 2)
        * (∏ v ∈ S, ((Real.sqrt (τ v.1) : ℝ) : ℂ)) with hG_def
    have hfactor : ∀ p ∈ (Set.Ioi (0:ℝ)) ×ˢ (Set.univ : Set (logSpace K)),
        rayMellinWeight K S s p
            * cexp ((-(π * c * ∑ w : InfinitePlace K, placeParam K p w * (w a) ^ 2) : ℝ) : ℂ)
          = ((p.1 ^ (nK K - 1) : ℝ) : ℂ) * G (placeParam K p) := fun p hp => by
      have ht : (0:ℝ) < p.1 := hp.1
      have htne : ((p.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hkey : ((p.1 : ℝ) : ℂ) ^ ((nK K : ℂ) * s / 2 - 1)
          = ((p.1 : ℝ) : ℂ) ^ (nK K - 1)
            * (((p.1 : ℝ) : ℂ) ^ (nK K)) ^ ((s - 2) / 2) := by
        rw [ofReal_pow_cpow ht.le (nK K) ((s - 2) / 2),
          ← Complex.cpow_natCast ((p.1 : ℝ) : ℂ) (nK K - 1), ← Complex.cpow_add _ _ htne]
        congr 1
        push_cast [Nat.cast_sub hnK]
        ring
      simp only [NumberField.RayClassLSeries.rayMellinWeight, hG_def,
        prod_placeParam_pow_mult K ht p.2, Complex.ofReal_pow]
      rw [hkey]
      ring
    have hG_sm : AEStronglyMeasurable G (volume.restrict {τ : realSpace K | ∀ w, 0 < τ w}) := by
      refine ContinuousOn.aestronglyMeasurable ?_ hBmeas
      refine (((Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_finsetSum _ fun w _ =>
            (continuous_apply w).mul continuous_const)).neg)).continuousOn).mul ?_).mul ?_
      · intro τ hτ
        exact (((Complex.continuous_ofReal.comp (continuous_finsetProd _ fun w _ =>
            (continuous_apply w).pow _)).continuousAt).cpow continuousAt_const
          (Or.inl (by
            simp only [Function.comp_apply, Complex.ofReal_re]
            exact Finset.prod_pos fun w _ => pow_pos (hτ w) _))).continuousWithinAt
      · exact (continuous_finsetProd _ fun v _ =>
          (Complex.continuous_ofReal.comp Real.continuous_sqrt).comp
            (continuous_apply v.1)).continuousOn
    -- the integral over the unit box, with the measure normalisation factored out
    have htarget : ∫ τ in {τ : realSpace K | ∀ w, 0 < τ w},
          ((∏ w : {w : InfinitePlace K // IsComplex w}, τ w.1 : ℝ) : ℂ) * G τ
        = (((c : ℝ) : ℂ) ^ (-(((nK K : ℂ) * s + (S.card : ℂ)) / 2)))
          * (Gammaℝ (s + 1) ^ S.card * Gammaℝ s ^ (nrRealPlaces K - S.card)
              * (Gammaℂ s * (2:ℂ) ^ (s - 1)) ^ nrComplexPlaces K)
          * (((|(Algebra.norm ℚ a : ℚ)| : ℝ) : ℂ) ^ (-s))
          * (∏ v ∈ S, ((normAtPlace v.1 (mixedEmbedding K a) : ℝ) : ℂ) ^ (-(1 : ℂ))) := by
      -- the per-place integrand after the unfold: exponent `rayExp - 1` and the Gaussian at `w a`
      set fw : InfinitePlace K → ℝ → ℂ := fun w r =>
        (r : ℂ) ^ (rayExp K S s w - 1) * cexp ((-(π * c * (w a) ^ 2 * r) : ℝ) : ℂ) with hfw_def
      have hreorg : ∀ τ ∈ {τ : realSpace K | ∀ w, 0 < τ w},
          ((∏ w : {w : InfinitePlace K // IsComplex w}, τ w.1 : ℝ) : ℂ) * G τ
            = ∏ w : InfinitePlace K, fw w (τ w) := fun τ hτ => by
        have hτpos : ∀ w, (0:ℝ) < τ w := hτ
        have hτne : ∀ w, ((τ w : ℝ) : ℂ) ≠ 0 := fun w =>
          Complex.ofReal_ne_zero.mpr (hτpos w).ne'
        have hexp : cexp ((-(π * c * ∑ w, τ w * (w a) ^ 2) : ℝ) : ℂ)
            = ∏ w : InfinitePlace K, cexp ((-(π * c * (w a) ^ 2 * τ w) : ℝ) : ℂ) := by
          rw [show (-(π * c * ∑ w, τ w * (w a) ^ 2) : ℝ)
              = ∑ w : InfinitePlace K, -(π * c * (w a) ^ 2 * τ w) from by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun w _ => by ring,
            Complex.ofReal_sum, Complex.exp_sum]
        have hprod : ((∏ w : InfinitePlace K, τ w ^ w.mult : ℝ) : ℂ) ^ ((s - 2) / 2)
            = ∏ w : InfinitePlace K, ((τ w : ℝ) : ℂ) ^ ((w.mult : ℂ) * ((s - 2) / 2)) := by
          rw [prod_ofReal_cpow Finset.univ (fun w _ => pow_nonneg (hτpos w).le _) ((s - 2) / 2)]
          refine Finset.prod_congr rfl fun w _ => ?_
          rw [Complex.ofReal_pow, ofReal_pow_cpow (hτpos w).le w.mult ((s - 2) / 2)]
        have hsqrt : (∏ v ∈ S, ((Real.sqrt (τ v.1) : ℝ) : ℂ))
            = ∏ v ∈ S, ((τ v.1 : ℝ) : ℂ) ^ ((1:ℂ) / 2) := by
          refine Finset.prod_congr rfl fun v _ => ?_
          refine Eq.trans (show ((Real.sqrt (τ v.1) : ℝ) : ℂ)
              = (((Real.sqrt (τ v.1) : ℝ) : ℂ) ^ (1:ℂ)) from (Complex.cpow_one _).symm) ?_
          rw [ofReal_sqrt_cpow (hτpos v.1).le (1:ℂ)]
        -- the Jacobian `∏_{w complex} τ w` as an all-places product: `∏ w, τ w ^ (mult w - 1)`
        have e1 : (∏ w : InfinitePlace K, ((τ w : ℝ) : ℂ) ^ ((w.mult : ℂ) - 1))
            = ∏ w : {w : InfinitePlace K // IsComplex w}, ((τ w.1 : ℝ) : ℂ) := by
          rw [InfinitePlace.prod_eq_prod_mul_prod (K := K)
            (f := fun w => ((τ w : ℝ) : ℂ) ^ ((w.mult : ℂ) - 1))]
          have hr : (∏ v : {w : InfinitePlace K // IsReal w},
              ((τ v.1 : ℝ) : ℂ) ^ ((v.1.mult : ℂ) - 1)) = 1 := by
            refine Finset.prod_eq_one fun v _ => ?_
            rw [mult_eq_one_of_isReal K v.2, Nat.cast_one, sub_self, Complex.cpow_zero]
          have hc : (∏ v : {w : InfinitePlace K // IsComplex w},
              ((τ v.1 : ℝ) : ℂ) ^ ((v.1.mult : ℂ) - 1))
              = ∏ v : {w : InfinitePlace K // IsComplex w}, ((τ v.1 : ℝ) : ℂ) := by
            refine Finset.prod_congr rfl fun v _ => ?_
            rw [mult_eq_two_of_not_isReal K (not_isReal_iff_isComplex.mpr v.2), Nat.cast_ofNat,
              show ((2:ℂ) - 1) = 1 from by norm_num, Complex.cpow_one]
          rw [hr, hc, one_mul]
        -- the parity weight `∏_{v∈S} √` as an all-places product
        have e2 : (∏ w : InfinitePlace K, ((τ w : ℝ) : ℂ) ^
              (if h : IsReal w then
                (if (⟨w, h⟩ : {w : InfinitePlace K // IsReal w}) ∈ S then (1:ℂ)/2 else 0)
                else 0))
            = ∏ v ∈ S, ((τ v.1 : ℝ) : ℂ) ^ ((1:ℂ) / 2) := by
          rw [InfinitePlace.prod_eq_prod_mul_prod (K := K)
            (f := fun w => ((τ w : ℝ) : ℂ) ^
              (if h : IsReal w then
                (if (⟨w, h⟩ : {w : InfinitePlace K // IsReal w}) ∈ S then (1:ℂ)/2 else 0)
                else 0))]
          have hc : (∏ v : {w : InfinitePlace K // IsComplex w},
              ((τ v.1 : ℝ) : ℂ) ^
                (if h : IsReal v.1 then
                  (if (⟨v.1, h⟩ : {w : InfinitePlace K // IsReal w}) ∈ S then (1:ℂ)/2 else 0)
                  else 0)) = 1 := by
            refine Finset.prod_eq_one fun v _ => ?_
            rw [dite_eq_right (not_isReal_iff_isComplex.mpr v.2), Complex.cpow_zero]
          have hr : (∏ v : {w : InfinitePlace K // IsReal w},
              ((τ v.1 : ℝ) : ℂ) ^
                (if h : IsReal v.1 then
                  (if (⟨v.1, h⟩ : {w : InfinitePlace K // IsReal w}) ∈ S then (1:ℂ)/2 else 0)
                  else 0))
              = ∏ v ∈ S, ((τ v.1 : ℝ) : ℂ) ^ ((1:ℂ) / 2) := by
            rw [← Finset.prod_mul_prod_compl S
              (f := fun v : {w : InfinitePlace K // IsReal w} =>
                ((τ v.1 : ℝ) : ℂ) ^
                  (if h : IsReal v.1 then
                    (if (⟨v.1, h⟩ : {w : InfinitePlace K // IsReal w}) ∈ S then (1:ℂ)/2 else 0)
                    else 0))]
            rw [show (∏ v ∈ S, ((τ v.1 : ℝ) : ℂ) ^
                  (if h : IsReal v.1 then
                    (if (⟨v.1, h⟩ : {w : InfinitePlace K // IsReal w}) ∈ S then (1:ℂ)/2 else 0)
                    else 0))
                = ∏ v ∈ S, ((τ v.1 : ℝ) : ℂ) ^ ((1:ℂ) / 2) from by
              refine Finset.prod_congr rfl fun v hv => ?_
              rw [dite_eq_left v.2, ite_eq_left hv],
              show (∏ v ∈ Sᶜ, ((τ v.1 : ℝ) : ℂ) ^
                  (if h : IsReal v.1 then
                    (if (⟨v.1, h⟩ : {w : InfinitePlace K // IsReal w}) ∈ S then (1:ℂ)/2 else 0)
                    else 0)) = 1 from by
              refine Finset.prod_eq_one fun v hv => ?_
              rw [dite_eq_left v.2, ite_eq_right (by simpa using hv), Complex.cpow_zero],
              mul_one]
          rw [hr, hc, mul_one]
        -- the monomial identity: the three extra factors recombine into `∏ w, τ w ^ (rayExp - 1)`
        have hmono : (∏ w : InfinitePlace K, ((τ w : ℝ) : ℂ) ^ ((w.mult : ℂ) * ((s - 2) / 2)))
              * (∏ v ∈ S, ((τ v.1 : ℝ) : ℂ) ^ ((1:ℂ) / 2))
              * (∏ w : {w : InfinitePlace K // IsComplex w}, ((τ w.1 : ℝ) : ℂ))
            = ∏ w : InfinitePlace K, ((τ w : ℝ) : ℂ) ^ (rayExp K S s w - 1) := by
          rw [← e1, ← e2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun w _ => ?_
          rw [← Complex.cpow_add _ _ (hτne w), ← Complex.cpow_add _ _ (hτne w)]
          congr 1
          simp only [rayExp]
          ring
        simp only [hG_def]
        rw [Complex.ofReal_prod, hexp, hprod, hsqrt, Finset.prod_mul_distrib,
          show (∏ w : {w : InfinitePlace K // IsComplex w}, ((τ w.1 : ℝ) : ℂ))
                * ((∏ w : InfinitePlace K, cexp ((-(π * c * (w a) ^ 2 * τ w) : ℝ) : ℂ))
                  * (∏ w : InfinitePlace K, ((τ w : ℝ) : ℂ) ^ ((w.mult : ℂ) * ((s - 2) / 2)))
                  * (∏ v ∈ S, ((τ v.1 : ℝ) : ℂ) ^ ((1:ℂ) / 2)))
              = (∏ w : InfinitePlace K, cexp ((-(π * c * (w a) ^ 2 * τ w) : ℝ) : ℂ))
                * ((∏ w : InfinitePlace K, ((τ w : ℝ) : ℂ) ^ ((w.mult : ℂ) * ((s - 2) / 2)))
                  * (∏ v ∈ S, ((τ v.1 : ℝ) : ℂ) ^ ((1:ℂ) / 2))
                  * (∏ w : {w : InfinitePlace K // IsComplex w}, ((τ w.1 : ℝ) : ℂ))) from by ring,
          hmono]
        ring
      have hmeas_eq : (volume : Measure (realSpace K)).restrict {τ | ∀ w, 0 < τ w}
          = Measure.pi (fun _ : InfinitePlace K => (volume : Measure ℝ).restrict (Set.Ioi 0)) := by
        rw [hBset, volume_pi, Measure.restrict_pi_pi]
      have hfub : (∫ τ, ∏ w : InfinitePlace K, fw w (τ w)
            ∂Measure.pi (fun _ : InfinitePlace K => (volume : Measure ℝ).restrict (Set.Ioi 0)))
          = ∏ w : InfinitePlace K, ∫ r in Set.Ioi (0:ℝ), fw w r :=
        integral_fintype_prod_eq_prod fw
      rw [setIntegral_congr_fun hBmeas hreorg,
        show (∫ τ in {τ : realSpace K | ∀ w, 0 < τ w}, ∏ w : InfinitePlace K, fw w (τ w))
            = ∫ τ, ∏ w : InfinitePlace K, fw w (τ w)
              ∂Measure.pi (fun _ : InfinitePlace K => (volume : Measure ℝ).restrict (Set.Ioi 0))
          from by rw [← hmeas_eq],
        hfub]
      -- the per-place Mellin integrals
      have hperplace : (∏ w : InfinitePlace K, ∫ r in Set.Ioi (0:ℝ), fw w r)
          = ∏ w : InfinitePlace K,
              (((π * c * (w a) ^ 2 : ℝ) : ℂ) ^ (-(rayExp K S s w))
                * Complex.Gamma (rayExp K S s w)) := by
        refine Finset.prod_congr rfl fun w _ => ?_
        simp only [hfw_def, Complex.ofReal_neg]
        exact mellin_expNeg_eq_Gamma
          (mul_pos (mul_pos Real.pi_pos hc) (pow_pos (ha_pos w) 2)) (rayExp_re_pos K S hs w)
      rw [hperplace]
      -- pull the scale `c` out of the per-place exponents
      have hcsplit : (∏ w : InfinitePlace K,
            (((π * c * (w a) ^ 2 : ℝ) : ℂ) ^ (-(rayExp K S s w))
              * Complex.Gamma (rayExp K S s w)))
          = (((c : ℝ) : ℂ) ^ (-(∑ w : InfinitePlace K, rayExp K S s w)))
            * (∏ w : InfinitePlace K,
                (((π * (w a) ^ 2 : ℝ) : ℂ) ^ (-(rayExp K S s w))
                  * Complex.Gamma (rayExp K S s w))) := by
        have hstep : ∀ w : InfinitePlace K,
            ((π * c * (w a) ^ 2 : ℝ) : ℂ) ^ (-(rayExp K S s w))
                * Complex.Gamma (rayExp K S s w)
              = ((c : ℂ) ^ (-(rayExp K S s w)))
                * (((π * (w a) ^ 2 : ℝ) : ℂ) ^ (-(rayExp K S s w))
                  * Complex.Gamma (rayExp K S s w)) := by
          intro w
          rw [show (π * c * (w a) ^ 2 : ℝ) = c * (π * (w a) ^ 2) from by ring,
            Complex.ofReal_mul,
            Complex.mul_cpow_ofReal_nonneg hc.le (by positivity), mul_assoc]
        rw [Finset.prod_congr rfl (fun w _ => hstep w), Finset.prod_mul_distrib,
          prod_cpow_const K (Complex.ofReal_ne_zero.mpr hc.ne') (fun w => -(rayExp K S s w)),
          Finset.sum_neg_distrib]
      rw [hcsplit, sum_rayExp,
        show -((nK K : ℂ) * (s / 2) + (S.card : ℂ) / 2)
            = -(((nK K : ℂ) * s + (S.card : ℂ)) / 2) from by ring]
      have hx_nz : ∀ w, normAtPlace w (mixedEmbedding K a) ≠ 0 := fun w => by
        rw [normAtPlace_apply]; exact (ha_pos w).ne'
      rw [show (∏ w : InfinitePlace K,
            (((π * (w a) ^ 2 : ℝ) : ℂ) ^ (-(rayExp K S s w))
              * Complex.Gamma (rayExp K S s w)))
          = (∏ w : InfinitePlace K,
              (((π * normAtPlace w (mixedEmbedding K a) ^ 2 : ℝ) : ℂ) ^ (-(rayExp K S s w))
                * Complex.Gamma (rayExp K S s w))) from
        Finset.prod_congr rfl fun w _ => by rw [normAtPlace_apply],
        prod_gammaFactor_eq_S K S hs hx_nz, prod_normAtPlace_cpow K hx_nz s,
        mixedEmbedding.norm_eq_norm, Rat.cast_abs]
      ring
    rw [setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) hfactor,
      setIntegral_placeParam K hG_sm, htarget]
    ring

end NumberField.RayClassLSeries

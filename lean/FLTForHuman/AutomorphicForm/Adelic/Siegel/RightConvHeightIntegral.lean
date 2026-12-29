/-
The height-weighted `L²` integrability of a right convolution on a Siegel window.

One row: for a cuspidal automorphic function `φ`, a factorizable test function `f`, a fundamental
domain `𝓕` of the determinant-norm slab `[e₁, e₂]`, and a centre-cut Siegel window, the function

`g ↦ ‖rightConv φ f g‖ ^ 2 * (1 + archHeight (glArch (g * t⁻¹))) ^ N * ‖det g‖ ^ (-w)`

is integrable on `𝓕 ∩ (· * t) '' centreCutSiegelSet K c' u' d₁' d₂'`, for every `N : ℕ` and real `w`.
The archimedean height factor is what the compact-operator argument needs to dominate the
`K`-finite directions, and the window restricts to a finite Haar measure set.

## The row

* `AutomorphicForm.integrableOn_norm_rightConv_sq_mul_archHeight_pow_mul_ideleNorm_rpow_inter_centreCutSiegelSet` — 220 pin `S_` lines.

## The engine

`AutomorphicForm.WindowedHeightBound` carries the row's proof engine. It abbreviates the
determinant-norm `dn g = ideleNorm K (det g)` and records the two elementary facts the estimate needs:
about `dn`, that its powers are bounded on a determinant-norm slab by the larger endpoint value
`dn ^ s ≤ max (a ^ s) (b ^ s)`; about `archHeight`, continuity along `glArch`, nonnegativity, the lower
bound forced by membership in a centre-cut Siegel set with `0 ≤ c`, and the upper bound
`(max Ccap 1) ^ deg` forced by a uniform bound on the local heights. Then `main` proves the headline's
statement with the number field universally quantified, by splitting at the local-height cap `Ccap`
supplied by the cuspidal decay of the right convolution: above the cap the decay `archHeight ^ (-N)`
dominates the height factor `(1 + archHeight) ^ N`, below it the convolution is bounded and
`archHeight ≤ (max Ccap 1) ^ deg`. Bounding the weight on the window and integrating over its finite
Haar measure then gives the conclusion.

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_integrableOn_norm_rightConv_sq_mul_archHeight_pow_mul_ideleNorm_rpow_inter_centreCutSiegelSet.lean>

spec-pin: Theorems/Thm_AutomorphicForm_integrableOn_norm_rightConv_sq_mul_archHeight_pow_mul_ideleNorm_rpow_inter_centreCutSiegelSet.lean
spec-pin: P2M/Sol/S_AutomorphicForm_integrableOn_norm_rightConv_sq_mul_archHeight_pow_mul_ideleNorm_rpow_inter_centreCutSiegelSet.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CompactOperatorAPI
public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.RightConvCuspDecay
public import FLTForHuman.AutomorphicForm.Adelic.RightConvRegularity
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.SlabVolume
public import FLTForHuman.AutomorphicForm.Adelic.WindowedSiegel.CentreCutSiegelSetAmple
public import FLTForHuman.NumberTheory.NumberField.TateGlobalContinuousIdeleNorm

@[expose] public section

set_option autoImplicit false
-- the row's statement binds `letI`/instances for the adelic measures
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory Matrix AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open NumberField.AdelicHaar NumberField.SiegelVolume NumberField.TateGlobal
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace

attribute [local instance] NumberField.AdelicHaar.glBorel NumberField.AdelicHaar.borelSpace_glBorel

noncomputable section

namespace AutomorphicForm

/-! ### The engine

`dn` is the determinant-norm, and the helpers are the elementary bounds on `dn` and on `archHeight`
that the windowed estimate consumes. -/

namespace WindowedHeightBound

variable {F : Type} [Field F] [NumberField F]

/-- The idele norm of the determinant, i.e. the norm of `det g`. -/
abbrev dn (g : AdelicGL2 (𝓞 F) F) : ℝ := ideleNorm F (Matrix.GeneralLinearGroup.det g)

/-- On a determinant-norm slab `[a, b]` the power `dn ^ s` is bounded by the larger of its endpoint
values, for every real exponent `s` (including the negative ones, where the endpoint roles swap). -/
theorem rpow_le_of_mem_slab {a b : ℝ} (ha : 0 < a) (s : ℝ) {g : AdelicGL2 (𝓞 F) F}
    (hg : dn g ∈ Set.Icc a b) : dn g ^ s ≤ max (a ^ s) (b ^ s) := by
  have h : a ≤ dn g ∧ dn g ≤ b := hg
  rcases le_or_gt 0 s with hs | hs
  · exact (Real.rpow_le_rpow (ideleNorm_pos (Matrix.GeneralLinearGroup.det g)).le h.2 hs).trans (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    rw [← neg_neg s, Real.rpow_neg (ideleNorm_pos (Matrix.GeneralLinearGroup.det g)).le, Real.rpow_neg ha.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_le_rpow ha.le h.1 (neg_nonneg.mpr hs.le))

/-- The archimedean height is continuous in the archimedean component. -/
theorem continuous_archHeight_glArch :
    Continuous (fun g : AdelicGL2 (𝓞 F) F => archHeight F (glArch (𝓞 F) F g)) :=
  (WindowedSiegel.continuous_archHeight F).comp (continuous_glArch (𝓞 F) F)

/-- Membership in a centre-cut Siegel set with `0 ≤ c` forces `archHeight ≥ c ^ deg`. -/
theorem archHeight_ge_of_mem_centreCutSiegelSet {c u d₁ d₂ : ℝ} (hc : 0 ≤ c) {s : AdelicGL2 (𝓞 F) F}
    (hs : s ∈ centreCutSiegelSet F c u d₁ d₂) :
    c ^ (∑ w : InfinitePlace F, w.mult) ≤ archHeight F (glArch (𝓞 F) F s) :=
  (centreCutSiegelSet_subset_integralWindowedSiegelSet hc hs).2.1

/-- The archimedean height is nonnegative. -/
theorem archHeight_nonneg (g : GL (Fin 2) (InfiniteAdeleRing F)) : 0 ≤ archHeight F g := by
  unfold archHeight
  exact Finset.prod_nonneg fun w _ => pow_nonneg (localHeight_pos _).le _

/-- A uniform bound on the local heights bounds the archimedean height by `(max Ccap 1) ^ deg`. -/
theorem archHeight_le_of_forall_localHeight_le {Ccap : ℝ} {s : AdelicGL2 (𝓞 F) F}
    (h : ∀ w : InfinitePlace F, localHeight (archComponent F w (glArch (𝓞 F) F s)) ≤ Ccap) :
    archHeight F (glArch (𝓞 F) F s) ≤ (max Ccap 1) ^ (∑ w : InfinitePlace F, w.mult) := by
  unfold archHeight
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (localHeight_pos _).le _) fun w _ => ?_
  exact pow_le_pow_left₀ (localHeight_pos _).le ((h w).trans (le_max_left _ _)) _

/-- **The height-weighted windowed bound.** With the determinant norm inside the slab `[e₁, e₂]` and
the point inside the translate `(· * t)` of a centre-cut Siegel set, the weighted square of the right
convolution is bounded by an explicit constant, whence integrable on the window. -/
theorem main
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (χ : (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).Z →* ℂˣ)
    (φ : AdelicGL2 (𝓞 F) F → ℂ)
    (hφ : IsCuspAutomorphicFnAt F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) χ φ)
    (hcont : Continuous φ)
    (f : AdelicGL2 (𝓞 F) F → ℂ) (hf : IsFactorizableTestFn F f)
    (w e₁ e₂ : ℝ) (he₁ : 0 < e₁) (he : e₁ < e₂)
    (𝓕 : Set (AdelicGL2 (𝓞 F) F)) (h𝓕m : MeasurableSet 𝓕)
    (h𝓕s : 𝓕 ⊆ {g | ideleNorm F (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc e₁ e₂})
    (h𝓕 : IsFundamentalDomain (globalPoints (𝓞 F) F).range 𝓕
      ((adelicGLHaar (Fin 2) (𝓞 F) F).restrict
        {g | ideleNorm F (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc e₁ e₂}))
    (c' u' d₁' d₂' : ℝ) (hc' : 0 < c') (hd₁' : 0 < d₁') (t : AdelicGL2 (𝓞 F) F) (N : ℕ) :
    IntegrableOn
      (fun g => ‖rightConv F φ f g‖ ^ 2 *
        (1 + archHeight F (glArch (𝓞 F) F (g * t⁻¹))) ^ N *
        ideleNorm F (Matrix.GeneralLinearGroup.det g) ^ (-w))
      (𝓕 ∩ (· * t) '' centreCutSiegelSet F c' u' d₁' d₂') (adelicGLHaar (Fin 2) (𝓞 F) F) := by
  set piece := 𝓕 ∩ (· * t) '' centreCutSiegelSet F c' u' d₁' d₂' with hpiece
  set Φ : AdelicGL2 (𝓞 F) F → ℝ := fun g => ‖rightConv F φ f g‖ ^ 2 *
        (1 + archHeight F (glArch (𝓞 F) F (g * t⁻¹))) ^ N * dn g ^ (-w) with hΦ

  have hpm : MeasurableSet piece := by
    refine h𝓕m.inter ?_
    rw [Set.image_mul_right]
    exact (measurable_mul_const _) (measurableSet_centreCutSiegelSet c' u' d₁' d₂')
  have hfin : adelicGLHaar (Fin 2) (𝓞 F) F piece < ⊤ := by
    have h := AutomorphicForm.adelicGLHaar_inter_setOf_ideleNorm_det_mem_Icc_lt_top_of_isFundamentalDomain F
      e₁ e₂ he₁ he 𝓕 h𝓕
    rw [Set.inter_eq_self_of_subset_left h𝓕s] at h
    exact lt_of_le_of_lt (measure_mono Set.inter_subset_left) h

  have hcontRC : Continuous (rightConv F φ f) :=
    (AutomorphicForm.continuous_rightConv_and_contDiff_of_isFactorizableTestFn F φ hcont f hf).1
  have hcontΦ : Continuous Φ := by
    refine ((hcontRC.norm.pow 2).mul ((continuous_const.add
      (continuous_archHeight_glArch.comp (continuous_id.mul continuous_const))).pow N)).mul ?_
    exact (PeterssonSlabPairing.continuous_dn (F := F)).rpow_const fun g => Or.inl (ideleNorm_pos (Matrix.GeneralLinearGroup.det g)).ne'

  obtain ⟨M, hM⟩ := AutomorphicForm.exists_forall_norm_rightConv_le_of_ideleNorm_det_mem_Icc F c u d₁ d₂ T hd hcov
    χ φ hφ hcont f hf e₁ e₂ he₁
  obtain ⟨Ccap, C, hdec⟩ :=
    AutomorphicForm.exists_norm_rightConv_mul_le_mul_inv_archHeight_pow_of_lt_localHeight_of_isCuspAutomorphicFnAt_of_coversModCentre
      F c u d₁ d₂ T hd hcov χ φ hφ hcont f hf c' u' d₁' d₂' t hc' hd₁' N

  set deg : ℕ := ∑ w' : InfinitePlace F, w'.mult with hdeg
  set h₀ : ℝ := c' ^ deg with hh₀
  have hh₀pos : 0 < h₀ := pow_pos hc' _
  set Hcap : ℝ := (max Ccap 1) ^ deg with hHcap
  set B₁ : ℝ := C ^ 2 * (h₀⁻¹ ^ 2 + h₀⁻¹) ^ N with hB₁
  set B₂ : ℝ := M ^ 2 * (1 + Hcap) ^ N with hB₂
  set B₃ : ℝ := max (e₁ ^ (-w)) (e₂ ^ (-w)) with hB₃
  have hbound : ∀ g ∈ piece, ‖Φ g‖ ≤ max B₁ B₂ * B₃ := by
    rintro g ⟨hg𝓕, hgimg⟩
    obtain ⟨s, hs, rfl⟩ := hgimg
    have hslab : dn (s * t) ∈ Set.Icc e₁ e₂ := h𝓕s hg𝓕
    have hst : s * t * t⁻¹ = s := mul_inv_cancel_right s t
    have hH₀ : h₀ ≤ archHeight F (glArch (𝓞 F) F s) := archHeight_ge_of_mem_centreCutSiegelSet hc'.le hs
    have hHpos : 0 < archHeight F (glArch (𝓞 F) F s) := lt_of_lt_of_le hh₀pos hH₀
    have h1H : ∀ g : AdelicGL2 (𝓞 F) F, 0 ≤ 1 + archHeight F (glArch (𝓞 F) F g) :=
      fun g => add_nonneg zero_le_one (archHeight_nonneg _)
    have hΦnn : 0 ≤ Φ (s * t) := by
      simp only [hΦ]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (h1H _) _))
        (Real.rpow_nonneg (ideleNorm_pos _).le _)
    rw [Real.norm_of_nonneg hΦnn]
    simp only [hΦ, hst]
    have hdet : dn (s * t) ^ (-w) ≤ B₃ := rpow_le_of_mem_slab he₁ (-w) hslab
    have hfirst : ‖rightConv F φ f (s * t)‖ ^ 2 * (1 + archHeight F (glArch (𝓞 F) F s)) ^ N ≤ max B₁ B₂ := by
      by_cases hcase : ∃ w' : InfinitePlace F, Ccap < localHeight (archComponent F w' (glArch (𝓞 F) F s))
      ·
        have hd := hdec s hs hcase
        refine le_trans ?_ (le_max_left _ _)
        have hnn : 0 ≤ C * (archHeight F (glArch (𝓞 F) F s))⁻¹ ^ N := le_trans (norm_nonneg _) hd
        have hsq : ‖rightConv F φ f (s * t)‖ ^ 2 ≤ (C * (archHeight F (glArch (𝓞 F) F s))⁻¹ ^ N) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hd 2
        have hne : archHeight F (glArch (𝓞 F) F s) ≠ 0 := hHpos.ne'
        have hinv : (archHeight F (glArch (𝓞 F) F s))⁻¹ ≤ h₀⁻¹ := (inv_le_inv₀ hHpos hh₀pos).mpr hH₀
        have hinv0 : 0 ≤ (archHeight F (glArch (𝓞 F) F s))⁻¹ := inv_nonneg.mpr hHpos.le
        have hkey : (archHeight F (glArch (𝓞 F) F s))⁻¹ ^ 2 * (1 + archHeight F (glArch (𝓞 F) F s))
            ≤ h₀⁻¹ ^ 2 + h₀⁻¹ := by
          have : (archHeight F (glArch (𝓞 F) F s))⁻¹ ^ 2 * (1 + archHeight F (glArch (𝓞 F) F s)) =
              (archHeight F (glArch (𝓞 F) F s))⁻¹ ^ 2 + (archHeight F (glArch (𝓞 F) F s))⁻¹ := by
            field_simp
          rw [this]
          nlinarith [hinv, hinv0]
        have hkey0 : 0 ≤ (archHeight F (glArch (𝓞 F) F s))⁻¹ ^ 2 * (1 + archHeight F (glArch (𝓞 F) F s)) :=
          mul_nonneg (sq_nonneg _) (h1H s)
        calc ‖rightConv F φ f (s * t)‖ ^ 2 * (1 + archHeight F (glArch (𝓞 F) F s)) ^ N
            ≤ (C * (archHeight F (glArch (𝓞 F) F s))⁻¹ ^ N) ^ 2 * (1 + archHeight F (glArch (𝓞 F) F s)) ^ N :=
              mul_le_mul_of_nonneg_right hsq (pow_nonneg (h1H s) _)
          _ = C ^ 2 * ((archHeight F (glArch (𝓞 F) F s))⁻¹ ^ 2 * (1 + archHeight F (glArch (𝓞 F) F s))) ^ N := by
              rw [mul_pow, ← pow_mul, mul_comm N 2, pow_mul, mul_assoc, ← mul_pow]
          _ ≤ C ^ 2 * (h₀⁻¹ ^ 2 + h₀⁻¹) ^ N :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hkey0 hkey _) (sq_nonneg _)
      ·
        push Not at hcase
        refine le_trans ?_ (le_max_right _ _)
        have hHle : archHeight F (glArch (𝓞 F) F s) ≤ Hcap := archHeight_le_of_forall_localHeight_le hcase
        have hM' : ‖rightConv F φ f (s * t)‖ ≤ M := hM _ hslab
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hM' 2)
          (pow_le_pow_left₀ (h1H s) (by linarith) _) (pow_nonneg (h1H s) _) (sq_nonneg _)
    exact mul_le_mul hfirst hdet (Real.rpow_nonneg (ideleNorm_pos _).le _)
      (le_trans (mul_nonneg (sq_nonneg _) (pow_nonneg (h1H s) _)) hfirst)

  exact Measure.integrableOn_of_bounded (M := max B₁ B₂ * B₃) hfin.ne hcontΦ.aestronglyMeasurable
    ((ae_restrict_iff' hpm).mpr (Filter.Eventually.of_forall hbound))

end WindowedHeightBound

end AutomorphicForm

end

-- integrableOn_norm_rightConv_sq_mul_archHeight_pow_mul_ideleNorm_rpow_inter_centreCutSiegelSet
theorem AutomorphicForm.integrableOn_norm_rightConv_sq_mul_archHeight_pow_mul_ideleNorm_rpow_inter_centreCutSiegelSet
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (χ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (φ : AdelicGL2 (𝓞 K) K → ℂ)
    (hφ : IsCuspAutomorphicFnAt K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) χ φ)
    (hcont : Continuous φ)
    (f : AdelicGL2 (𝓞 K) K → ℂ) (hf : IsFactorizableTestFn K f)
    (w e₁ e₂ : ℝ) (he₁ : 0 < e₁) (he : e₁ < e₂)
    (𝓕 : Set (AdelicGL2 (𝓞 K) K)) (h𝓕m : MeasurableSet 𝓕)
    (h𝓕s : 𝓕 ⊆ {g | ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc e₁ e₂})
    (h𝓕 : IsFundamentalDomain (globalPoints (𝓞 K) K).range 𝓕
      ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict
        {g | ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc e₁ e₂}))
    (c' u' d₁' d₂' : ℝ) (hc' : 0 < c') (hd₁' : 0 < d₁') (t : AdelicGL2 (𝓞 K) K) (N : ℕ) :
    IntegrableOn
      (fun g => ‖rightConv K φ f g‖ ^ 2 *
        (1 + archHeight K (glArch (𝓞 K) K (g * t⁻¹))) ^ N *
        ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (-w))
      (𝓕 ∩ (· * t) '' centreCutSiegelSet K c' u' d₁' d₂') (adelicGLHaar (Fin 2) (𝓞 K) K)
  := by
  exact WindowedHeightBound.main c u d₁ d₂ T hd hcov χ φ hφ hcont f hf w e₁ e₂ he₁ he 𝓕 h𝓕m h𝓕s h𝓕
    c' u' d₁' d₂' hc' hd₁' t N

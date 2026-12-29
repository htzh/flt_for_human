/-
  The Rankin–Selberg test data and the Euler product of the `S`-part integral.

    The companion of `RankinSelbergTestData`: the same test-data package, now with the `L`-function
    `Λ` written as the product over the places outside `S` of the inverse local Euler factors
    `rsEulerPoly (a_v / b_v) (b_v)⁻¹ (a_v) (b_v) 0` evaluated at `Nv^{-s}`, and with
    `A s = (s - 1/2) · peterssonIntegral …` analytic on the half-plane and `C ≠ 0`.

  FLT provenance, pinned `aa2d8b3`:
  `Theorems/Thm_AutomorphicForm_RankinSelberg_exists_testData_analyticOnNhd_sub_one_half_mul_peterssonIntegral_and_hasProd_rsEulerPoly_self.lean` and `P2M/Sol/S_AutomorphicForm_RankinSelberg_exists_testData_analyticOnNhd_sub_one_half_mul_peterssonIntegral_and_hasProd_rsEulerPoly_self.lean`.

  ## Port deltas

  The pin's engine is imported, not restated: `eval_rsEulerPoly_scale` (pin `:69`) is the port's
  `AutomorphicForm.RankinSelberg.EulerUnfold.LocalFactor.eval_rsEulerPoly_scale`
  (`RankinSelbergEulerProduct.lean:826`), statement-identical, and is used at its port name here.
  The three remaining pin-public helpers are declared publicly in
  `namespace RankinSelbergTestDataProduct` (the pin's `RS10K`): `rsEulerPoly_swap` (`:61`),
  `cpow_sq` (`:76`), `local_factor_eq` (`:79`), all three transcribed verbatim.

  * The pin's `variable {K : Type} [Field K] [NumberField K]` block is not carried: none of the three
    helpers uses it (v4.34's `linter.unusedSectionVars` fires on an unused section variable), so each
    helper declares its own binders.  The row's own binders are untouched.
  * The pin's `set_option maxHeartbeats 1600000` (pin `:43`) and its `p2m_open` /
    `attribute [-instance]` / `attribute [-simp]` blocks are build hygiene and are not transcribed.

  spec-pin: Theorems/Thm_AutomorphicForm_RankinSelberg_exists_testData_analyticOnNhd_sub_one_half_mul_peterssonIntegral_and_hasProd_rsEulerPoly_self.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_RankinSelberg_exists_testData_analyticOnNhd_sub_one_half_mul_peterssonIntegral_and_hasProd_rsEulerPoly_self.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.CarrierPins
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.Constituent
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SmoothRealization
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.GenuineRealization
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.Covering
public import FLTForHuman.AutomorphicForm.Adelic.WindowedSiegel.CentreCutSet
public import FLTForHuman.AutomorphicForm.Adelic.WindowedSiegel.Set
public import FLTForHuman.AutomorphicForm.Adelic.WindowedSiegel.RowIsometry
public import FLTForHuman.AutomorphicForm.Adelic.PeterssonIntegral
public import FLTForHuman.AutomorphicForm.Adelic.RankinSelbergQuotientIntegral
public import FLTForHuman.AutomorphicForm.Adelic.ConstantTerm
public import FLTForHuman.AutomorphicForm.Adelic.WeylIntertwining
public import FLTForHuman.AutomorphicForm.Adelic.RightConvolution
public import FLTForHuman.AutomorphicForm.Adelic.FactorizableTestFn
public import FLTForHuman.AutomorphicForm.Adelic.InducedSection
public import FLTForHuman.AutomorphicForm.Adelic.SmoothAutomorphicFn
public import FLTForHuman.AutomorphicForm.Adelic.ArchKFinite
public import FLTForHuman.NumberTheory.AdelicLevel.Level
public import FLTForHuman.NumberTheory.AdelicLevel.HeckeGen
public import FLTForHuman.NumberTheory.AdelicBox
public import FLTForHuman.NumberTheory.AdelicHaar.GeneralLinear
public import FLTForHuman.NumberTheory.AdelicHaar.Adele
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.Defs
public import FLTForHuman.NumberTheory.StandardAddChar.GlobalAndInfinite
public import FLTForHuman.LanglandsTunnell.RankinSelberg.Euler
public import FLTForHuman.RepTheory.LocalLanglands.UnramifiedWhittaker
public import FLTForHuman.AutomorphicForm.Adelic.RankinSelbergEulerProduct
public import FLTForHuman.LanglandsTunnell.RankinSelberg.EulerPolyProduct
public import FLTForHuman.AutomorphicForm.Adelic.RankinSelbergAnalytic
public import FLTForHuman.AutomorphicForm.Adelic.BruhatEisensteinHalfContinuation
public import FLTForHuman.AutomorphicForm.Adelic.BruhatEisensteinContinuation
public import FLTForHuman.AutomorphicForm.Adelic.PeterssonUnfolding
public import FLTForHuman.NumberTheory.LSeries.DedekindZetaEulerProduct
public import FLTForHuman.AutomorphicForm.Adelic.DetNormSlabFundamentalDomain
public import FLTForHuman.AutomorphicForm.Adelic.PeterssonSlabPairing
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.NormExponent
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SatakeParameters
public import FLTForHuman.AutomorphicForm.Adelic.EtaFamily
public import FLTForHuman.AutomorphicForm.Adelic.RankinSelbergTestData

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open NumberField NumberField.AdelicHaar NumberField.AdelicLevel NumberField.AdelicBox
open AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering IsDedekindDomain
open AutomorphicForm.CuspidalConstituent AutomorphicForm.SmoothCusp
-- The pin's own opens (`:47`); `hhalf`/`hG12` below spell `𝓝[…]` and `Tendsto` unqualified.
open Filter Topology
open scoped NNReal

attribute [local instance] NumberField.AdelicHaar.glBorel

noncomputable section


-- ---------------------------------------------------------------------------------------------------
-- The pin's engine, transcribed.  Pinned `aa2d8b3`:
-- `P2M/Sol/S_AutomorphicForm_RankinSelberg_exists_testData_analyticOnNhd_sub_one_half_mul_peterssonIntegral_and_hasProd_rsEulerPoly_self.lean`.
-- ---------------------------------------------------------------------------------------------------

namespace RankinSelbergTestDataProduct

open Polynomial

theorem rsEulerPoly_swap (A B e₁ e₂ : ℂ) :
    LanglandsTunnell.RankinSelberg.rsEulerPoly A B e₁ e₂ 0 =
      LanglandsTunnell.RankinSelberg.rsEulerPoly e₁ e₂ A B 0 := by
  simp only [LanglandsTunnell.RankinSelberg.rsEulerPoly]
  ring_nf

theorem cpow_sq (N p : ℂ) : (N ^ p) ^ 2 = N ^ (2 * p) := by
  rw [show (2 : ℂ) * p = ((2 : ℕ) : ℂ) * p by norm_num, Complex.cpow_nat_mul]

theorem local_factor_eq (n : ℕ) (hn : 1 < n) (a b : ℂ) (w : ℝ) (s : ℂ) (hb : b ≠ 0)
    (hconjb : (starRingEnd ℂ) b = ((((n : ℝ)) ^ (1 - w) : ℝ) : ℂ) ^ 2 / b)
    (hconja : (starRingEnd ℂ) a = ((((n : ℝ)) ^ (1 - w) : ℝ) : ℂ) * (a / b)) :
    (1 - (b / (n : ℂ)) * (starRingEnd ℂ) (b / (n : ℂ)) *
        (((((1 : (ℂ)ˣ) : ℂ) * (n : ℂ) ^ ((1 / 2 + w : ℂ) - s)) / (n : ℂ)) ^ 2)) /
      (LanglandsTunnell.RankinSelberg.rsEulerPoly a ((n : ℂ) * (b / (n : ℂ))) ((starRingEnd ℂ) a)
          ((n : ℂ) * (starRingEnd ℂ) (b / (n : ℂ))) 0).eval
        ((((1 : (ℂ)ˣ) : ℂ) * (n : ℂ) ^ ((1 / 2 + w : ℂ) - s)) / (n : ℂ) ^ 2) =
    (1 - (n : ℂ) ^ (-(2 * s + 1))) *
      ((LanglandsTunnell.RankinSelberg.rsEulerPoly (a / b) b⁻¹ a b 0).eval ((n : ℂ) ^ (-(s + 1 / 2))))⁻¹ := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnr : (0 : ℝ) ≤ (n : ℝ) := by positivity
  set N : ℂ := (n : ℂ) with hN
  set χ : ℂ := ((((n : ℝ)) ^ (1 - w) : ℝ) : ℂ) with hχdef
  have hχ : χ = N ^ (((1 - w : ℝ)) : ℂ) := by
    rw [hχdef, Complex.ofReal_cpow hnr]; push_cast; rfl
  have hconjN : (starRingEnd ℂ) N = N := by rw [hN]; exact Complex.conj_natCast n
  have hconjbN : (starRingEnd ℂ) (b / N) = (starRingEnd ℂ) b / N := by rw [map_div₀, hconjN]
  have hbb : b * (starRingEnd ℂ) b = χ ^ 2 := by rw [hconjb]; field_simp
  simp only [Units.val_one, one_mul]
  rw [hconjbN, mul_div_cancel₀ _ hn0, mul_div_cancel₀ _ hn0, hconja, hconjb, div_eq_mul_inv (χ ^ 2) b,
    RankinSelbergTestDataProduct.rsEulerPoly_swap,
    AutomorphicForm.RankinSelberg.EulerUnfold.eval_rsEulerPoly_scale]

  have hy2 : χ ^ 2 * (N ^ ((1 / 2 + w : ℂ) - s)) ^ 2 / N ^ 4 = N ^ (-(2 * s + 1)) := by
    rw [hχ, cpow_sq, cpow_sq, show (N ^ 4 : ℂ) = N ^ ((4 : ℕ) : ℂ) by rw [Complex.cpow_natCast],
      div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hn0, ← Complex.cpow_add _ _ hn0]
    congr 1; push_cast; (try ring)
  have hy1 : χ * (N ^ ((1 / 2 + w : ℂ) - s) / N ^ 2) = N ^ (-(s + 1 / 2)) := by
    rw [hχ, show (N ^ 2 : ℂ) = N ^ ((2 : ℕ) : ℂ) by rw [Complex.cpow_natCast],
      div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hn0, ← Complex.cpow_add _ _ hn0]
    congr 1; push_cast; (try ring)
  rw [hy1]
  have hnum : 1 - b / N * (χ ^ 2 * b⁻¹ / N) * (N ^ ((1 / 2 + w : ℂ) - s) / N) ^ 2 =
      1 - N ^ (-(2 * s + 1)) := by
    rw [← hy2]; field_simp
  rw [hnum, div_eq_mul_inv]

end RankinSelbergTestDataProduct
theorem AutomorphicForm.RankinSelberg.exists_testData_analyticOnNhd_sub_one_half_mul_peterssonIntegral_and_hasProd_rsEulerPoly_self
    (K : Type) [Field K] [NumberField K] :
    let α : (AdeleRing (𝓞 K) K)ˣ →* ℝˣ :=
      ((NNReal.toRealHom : ℝ≥0 →+* ℝ).toMonoidHom.comp
        (distribHaarChar (AdeleRing (𝓞 K) K))).toHomUnits
    ∀ (hα : ∀ t, 0 < ((α t : ℝˣ) : ℝ))
      (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
      (_hc : 0 < c) (_hd₁ : 0 < d₁) (_hd : d₁ < d₂)
      (_hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
      (Θ : HeckeEigensystem K ℂ)
      (R : SmoothCuspRealizationAt K
        (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) Θ.toRawCentral)
      (_hR : IsGenuineCuspRealizationAt K
        (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) Θ.toRawCentral R)
      (tys : AutomorphicForm.ArchTypeFamily K)
      (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
      (_hV : IsCuspConstituent K
        (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) R.centralChar V)
      (_hRV : R.toFun ∈ V ⊓ levelInvariantSubmodule K
        (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) Θ.level ⊓ archCutSubmodule K tys),
    ∃ (S : Finset (HeightOneSpectrum (𝓞 K))) (f : AdelicGL2 (𝓞 K) K → ℂ) (φ : ℂ → AdelicGL2 (𝓞 K) K → ℂ)
      (w e₁ e₂ a σ₀ : ℝ) (C : ℂ) (𝓕 : Set (AdelicGL2 (𝓞 K) K)) (A L ζi : ℂ → ℂ),
      (∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → ¬ v.asIdeal ∣ Θ.level ∧ v ∉ R.exceptionalSet) ∧
      IsFactorizableTestFn K f ∧
      (∀ s, IsInducedSection (𝓞 K) K (etaFst 1 α hα s) (etaSnd 1 α hα s) (φ s)) ∧
      (∀ s, IsArchKFinite K (φ s)) ∧ (∀ s, IsKfSmooth K (φ s)) ∧
      Continuous (fun p : ℂ × AdelicGL2 (𝓞 K) K => φ p.1 p.2) ∧
      (∀ g, Differentiable ℂ (fun s => φ s g)) ∧
      0 < e₁ ∧ e₁ < e₂ ∧
      IsFundamentalDomain (globalPoints (𝓞 K) K).range 𝓕
        ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict
          {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc e₁ e₂}) ∧
      a < 1 / 2 ∧ 1 / 2 < σ₀ ∧ C ≠ 0 ∧
      AnalyticOnNhd ℂ A {s : ℂ | a < s.re} ∧
      (∀ s : ℂ, 1 / 2 < s.re →
        A s = (s - 1 / 2) * peterssonIntegral K w 𝓕
          (fun g => rightConv K R.toFun f g * (φ s g + ∑' ξ : K, φ s (adelicWeyl (𝓞 K) K *
            unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) ξ) * g))) (rightConv K R.toFun f)) ∧
      A (1 / 2) ≠ 0 ∧

      AnalyticOnNhd ℂ (fun s : ℂ => RankinSelberg.sPartIntegral K S
          (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K))
          (NumberField.StandardAddChar.stdAddChar K) (rightConv K R.toFun f) (rightConv K R.toFun f) (φ s) w e₁ e₂)
        {s : ℂ | a < s.re} ∧
      (∀ σ : ℝ, a < σ →
        (RankinSelberg.sPartIntegral K S
          (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K))
          (NumberField.StandardAddChar.stdAddChar K) (rightConv K R.toFun f) (rightConv K R.toFun f) (φ σ) w e₁ e₂).im = 0 ∧
        0 < (RankinSelberg.sPartIntegral K S
          (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K))
          (NumberField.StandardAddChar.stdAddChar K) (rightConv K R.toFun f) (rightConv K R.toFun f) (φ σ) w e₁ e₂).re) ∧

      AnalyticOnNhd ℂ ζi {s : ℂ | a < s.re} ∧
      (∀ s : ℂ, a < s.re → ζi s ≠ 0 ∧
        HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} =>
          (1 - ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-(2 * s + 1)))) (ζi s)) ∧
      (∀ σ : ℝ, a < σ → (ζi σ).im = 0 ∧ 0 < (ζi σ).re) ∧

      AnalyticOnNhd ℂ L {s : ℂ | σ₀ < s.re} ∧
      (∀ s : ℂ, σ₀ < s.re →
        HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} =>
          ((LanglandsTunnell.RankinSelberg.rsEulerPoly (Θ.a v.1 / Θ.b v.1) (Θ.b v.1)⁻¹
              (Θ.a v.1) (Θ.b v.1) 0).eval (((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-(s + 1 / 2))))⁻¹) (L s) ∧
        peterssonIntegral K w 𝓕
          (fun g => rightConv K R.toFun f g * (φ s g + ∑' ξ : K, φ s (adelicWeyl (𝓞 K) K *
            unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) ξ) * g))) (rightConv K R.toFun f) =
        C * RankinSelberg.sPartIntegral K S
          (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K))
          (NumberField.StandardAddChar.stdAddChar K) (rightConv K R.toFun f) (rightConv K R.toFun f) (φ s) w e₁ e₂ *
          ζi s * L s) := by
  intro α hα c u d₁ d₂ T hc hd₁ hd hcov Θ R hR tys V hV hRV

  obtain ⟨S, f, φ, w, e₁, e₂, d₁', d₂', aT, 𝓕, tset, hS, hf, hφ, hφK, hφf, hφjc, hφhol, hφsum, hφsph, hpos, hex,
    he₁, he, h𝓕m, h𝓕s, h𝓕, hd₁', h𝓕cov, hxc, hxKf, hxcusp, hxG, hxZ, hω, hx0, hxW, hxK, hxHecke, ⟨κ, hκ⟩, hP, hPneg,
    hdecay, hmaj, hPne, haT, hJan, hJpos⟩ :=
    AutomorphicForm.RankinSelberg.exists_testData_sPartIntegral_self_analyticOnNhd_re_pos K hα c u d₁ d₂ T hc hd₁ hd hcov Θ R hR tys V hV hRV
  set ψ := NumberField.StandardAddChar.stdAddChar K with hψdef
  set x : AdelicGL2 (𝓞 K) K → ℂ := rightConv K R.toFun f with hxdef

  have hψ : IsGlobalAddChar K ψ := NumberField.StandardAddChar.isGlobalAddChar_stdAddChar K
  have hφc : ∀ s, Continuous (φ s) := fun s =>
    hφjc.comp (Continuous.prodMk continuous_const continuous_id)

  have hN : ∀ v : HeightOneSpectrum (𝓞 K), (1 : ℝ) < ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) := by
    intro v
    have h1 : 1 < Ideal.absNorm v.asIdeal := by
      rw [Nat.one_lt_iff_ne_zero_and_ne_one]
      exact ⟨by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot,
        by rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top⟩
    exact_mod_cast h1
  have hN0 : ∀ v : HeightOneSpectrum (𝓞 K), (0 : ℝ) < ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) := fun v =>
    lt_trans zero_lt_one (hN v)
  have hNC : ∀ v : HeightOneSpectrum (𝓞 K), (((Ideal.absNorm v.asIdeal : ℕ) : ℂ)) ≠ 0 := fun v => by
    exact_mod_cast (hN0 v).ne'

  obtain ⟨hICC, -, hcontImp⟩ := AutomorphicForm.SmoothCuspRealizationAt.isIdeleClassChar_and_admitsModulus_level_and_continuous_of_genuine K
    (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂) (fun v => heckeGen (𝓞 K) K v) (adelicBox K)
    Θ.toRawCentral R
  obtain ⟨Sfd, hSs, hSfd⟩ := AutomorphicForm.exists_isFundamentalDomain_globalPoints_range_restrict_ideleNorm_det_Icc K 1 2
  obtain ⟨-, hne, hcross⟩ := AutomorphicForm.exists_sesqForm_eq_peterssonIntegral_of_isGenuineCuspRealizationAt_of_isFundamentalDomain K c u d₁ d₂ T hd hcov Θ Θ R R hR w hω 1 2 one_pos one_lt_two Sfd hSs hSfd
  obtain ⟨-, P, hPcov, -, hPagree⟩ := hcross rfl
  have hRmem : R.toFun ∈ Submodule.span ℂ (Set.range fun h : AdelicGL2 (𝓞 K) K => fun z => R.toFun (z * h)) :=
    Submodule.subset_span ⟨1, funext fun z => by simp⟩
  have hPcov' : ∀ g : AdelicGL2 (𝓞 K) K, ∀ x y : AdelicGL2 (𝓞 K) K → ℂ,
      x ∈ Submodule.span ℂ (Set.range fun h : AdelicGL2 (𝓞 K) K => fun z => R.toFun (z * h)) →
      y ∈ Submodule.span ℂ (Set.range fun h : AdelicGL2 (𝓞 K) K => fun z => R.toFun (z * h)) →
      P (fun z => x (z * g)) (fun z => y (z * g)) =
        ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ w : ℝ) : ℂ) * P x y :=
    fun g x y hx hy => hPcov g x y (Submodule.mem_sup_left hx) hy
  have hPself : P R.toFun R.toFun ≠ 0 := by
    rw [hPagree R.toFun R.toFun (Submodule.mem_sup_left hRmem) hRmem]; exact hne
  have hbridge := AutomorphicForm.a_mul_conj_b_eq_and_norm_b_eq_of_sesqForm_covariant_of_ne_zero K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂) Θ R P w hPcov' hPself

  have hgood : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
      Θ.b v ≠ 0 ∧ ‖Θ.b v‖ = ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (1 - w) ∧
      (starRingEnd ℂ) (Θ.b v) = ((((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (1 - w) : ℝ) : ℂ) ^ 2 / Θ.b v ∧
      (starRingEnd ℂ) (Θ.a v) = ((((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (1 - w) : ℝ) : ℂ) * (Θ.a v / Θ.b v) := by
    intro v hv
    obtain ⟨hlv, hev⟩ := hS v hv
    obtain ⟨hab, hbn⟩ := hbridge v hev hlv
    have hbpos : 0 < ‖Θ.b v‖ := by rw [hbn]; exact Real.rpow_pos_of_pos (hN0 v) _
    have hb0 : Θ.b v ≠ 0 := norm_pos_iff.mp hbpos
    set χ : ℂ := ((((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (1 - w) : ℝ) : ℂ) with hχ
    have hconjb : (starRingEnd ℂ) (Θ.b v) = χ ^ 2 / Θ.b v := by
      rw [eq_div_iff hb0, Complex.conj_mul', hbn]
    refine ⟨hb0, hbn, hconjb, ?_⟩

    have hχ0 : χ ≠ 0 := by
      rw [hχ]; exact_mod_cast (Real.rpow_pos_of_pos (hN0 v) _).ne'
    have h1 : Θ.a v * (χ ^ 2 / Θ.b v) = χ * (starRingEnd ℂ) (Θ.a v) := by rw [← hconjb]; exact hab
    field_simp at h1
    field_simp
    linear_combination (-1 : ℂ) * h1

  obtain ⟨hZM, hZD, hZne⟩ :=
    NumberField.ZetaEuler.multipliable_differentiableOn_tprod_ne_zero_eulerProduct_of_norm_le_one K S (fun _ => (1 : ℂ))
      (fun _ => by simp)
  set Tz : ℂ → ℂ := fun w' => ∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
      (1 - (1 : ℂ) * ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-w'))⁻¹ with hTz
  set ζi : ℂ → ℂ := fun s => (Tz (2 * s + 1))⁻¹ with hζi
  have h2s1 : ∀ s : ℂ, 0 < s.re → 1 < (2 * s + 1).re := by
    intro s hs; simp; linarith
  have hζne : ∀ s : ℂ, 0 < s.re → ζi s ≠ 0 := fun s hs =>
    inv_ne_zero (hZne (2 * s + 1) (h2s1 s hs))
  have hζprod : ∀ s : ℂ, 0 < s.re →
      HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} =>
        (1 - ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-(2 * s + 1)))) (ζi s) := by
    intro s hs
    have hT : HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} =>
        (1 - (1 : ℂ) * ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-(2 * s + 1)))⁻¹) (Tz (2 * s + 1)) :=
      (hZM (2 * s + 1) (h2s1 s hs)).hasProd

    rw [HasProd] at hT ⊢
    refine (hT.inv₀ (hZne _ (h2s1 s hs))).congr' (Filter.Eventually.of_forall fun F => ?_)
    simp only [Finset.prod_inv_distrib, inv_inv, one_mul]
  have hζdiff : DifferentiableOn ℂ ζi {s : ℂ | 0 < s.re} := by
    have hmaps : Set.MapsTo (fun s : ℂ => 2 * s + 1) {s : ℂ | 0 < s.re} {s : ℂ | 1 < s.re} :=
      fun s hs => h2s1 s hs
    have hcomp : DifferentiableOn ℂ (fun s : ℂ => Tz (2 * s + 1)) {s : ℂ | 0 < s.re} :=
      hZD.comp ((differentiable_id.const_mul (2 : ℂ)).add_const 1).differentiableOn hmaps
    exact hcomp.inv fun s hs => hZne _ (h2s1 s hs)
  have hζan0 : AnalyticOnNhd ℂ ζi {s : ℂ | 0 < s.re} :=
    hζdiff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)

  have hζreal : ∀ σ : ℝ, 0 < σ → (ζi σ).im = 0 ∧ 0 < (ζi σ).re := by
    intro σ hσ
    have hs : 0 < (σ : ℂ).re := by simpa using hσ
    have hpr := hζprod σ hs

    have hfac : ∀ v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
        (1 - ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-(2 * (σ : ℂ) + 1))) =
          ((1 - ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ) ^ (-(2 * σ + 1)) : ℝ) : ℂ) := by
      intro v
      have : (-(2 * (σ : ℂ) + 1)) = ((-(2 * σ + 1) : ℝ) : ℂ) := by push_cast; ring
      rw [this, show (((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ)) = ((((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ)) : ℂ) by
        push_cast; rfl, ← Complex.ofReal_cpow (hN0 v.1).le]
      push_cast; ring
    have hfac_nn : ∀ v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
        0 ≤ 1 - ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ) ^ (-(2 * σ + 1)) := by
      intro v
      have : ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ) ^ (-(2 * σ + 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (hN v.1).le (by linarith)
      linarith
    have hmem : ∀ F : Finset {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
        (∏ v ∈ F, (1 - ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-(2 * (σ : ℂ) + 1)))) ∈
          {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} := by
      intro F
      rw [Finset.prod_congr rfl fun v _ => hfac v, ← Complex.ofReal_prod]
      exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact Finset.prod_nonneg fun v _ => hfac_nn v⟩
    have hclosed : IsClosed {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} :=
      (isClosed_eq Complex.continuous_im continuous_const).inter (isClosed_le continuous_const Complex.continuous_re)
    have hlim := hclosed.mem_of_tendsto hpr (Filter.Eventually.of_forall hmem)
    refine ⟨hlim.1, lt_of_le_of_ne hlim.2 ?_⟩
    intro h0
    apply hζne σ hs
    exact Complex.ext (by simpa using h0.symm) (by simpa using hlim.1)

  set κ' : ℝ := |κ| + |w| + 1 with hκ'
  have hκ'bd : ∀ v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
      ‖Θ.a v.1 / Θ.b v.1‖ ≤ ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ) ^ κ' ∧
      ‖(Θ.b v.1)⁻¹‖ ≤ ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ) ^ κ' ∧
      ‖Θ.a v.1‖ ≤ ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ) ^ κ' ∧
      ‖Θ.b v.1‖ ≤ ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ) ^ κ' := by
    intro v
    obtain ⟨hb0, hbn, -, -⟩ := hgood v.1 v.2
    obtain ⟨ha, -⟩ := hκ v.1 v.2
    have hN1 := (hN v.1).le
    have mono : ∀ p q : ℝ, p ≤ q → ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ) ^ p ≤ ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ) ^ q :=
      fun p q hpq => Real.rpow_le_rpow_of_exponent_le hN1 hpq
    have hκabs : κ ≤ κ' := by rw [hκ']; linarith [le_abs_self κ, abs_nonneg w]
    have h1w : 1 - w ≤ κ' := by rw [hκ']; linarith [abs_nonneg κ, neg_abs_le w]
    have hw1 : w - 1 ≤ κ' := by rw [hκ']; linarith [abs_nonneg κ, le_abs_self w]
    refine ⟨?_, ?_, ha.trans (mono _ _ hκabs), by rw [hbn]; exact mono _ _ h1w⟩
    · rw [norm_div, hbn, div_eq_mul_inv, ← Real.rpow_neg (hN0 v.1).le]
      calc ‖Θ.a v.1‖ * ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ) ^ (-(1 - w))
          ≤ ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ) ^ κ * ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ) ^ (-(1 - w)) :=
            mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg (hN0 v.1).le _)
        _ = ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ) ^ (κ + -(1 - w)) := by rw [Real.rpow_add (hN0 v.1)]
        _ ≤ ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ) ^ κ' := mono _ _ (by rw [hκ']; linarith [le_abs_self κ, le_abs_self w])
    · rw [norm_inv, hbn, ← Real.rpow_neg (hN0 v.1).le]
      exact mono _ _ (by linarith)
  obtain ⟨σA, hLM, hLD, hLne⟩ := LanglandsTunnell.RankinSelberg.exists_multipliable_differentiableOn_tprod_inv_eval_rsEulerPoly_of_norm_le_rpow K S
    (fun v => Θ.a v.1 / Θ.b v.1) (fun v => (Θ.b v.1)⁻¹) (fun v => Θ.a v.1) (fun v => Θ.b v.1) κ' hκ'bd
  set L : ℂ → ℂ := fun s => ∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
      ((LanglandsTunnell.RankinSelberg.rsEulerPoly (Θ.a v.1 / Θ.b v.1) (Θ.b v.1)⁻¹ (Θ.a v.1) (Θ.b v.1) 0).eval
        (((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-(s + 1 / 2))))⁻¹ with hL
  have hLprod : ∀ s : ℂ, σA < (s + 1 / 2).re →
      HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} =>
        ((LanglandsTunnell.RankinSelberg.rsEulerPoly (Θ.a v.1 / Θ.b v.1) (Θ.b v.1)⁻¹ (Θ.a v.1) (Θ.b v.1) 0).eval
          (((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-(s + 1 / 2))))⁻¹) (L s) :=
    fun s hs => (hLM (s + 1 / 2) hs).hasProd
  have hLdiff : DifferentiableOn ℂ L {s : ℂ | σA - 1 / 2 < s.re} := by
    have hmaps : Set.MapsTo (fun s : ℂ => s + 1 / 2) {s : ℂ | σA - 1 / 2 < s.re} {s : ℂ | σA < s.re} := by
      intro s hs; show σA < (s + 1 / 2).re; simp at hs ⊢; linarith
    exact hLD.comp (differentiable_id.add_const _).differentiableOn hmaps
  have hLan : AnalyticOnNhd ℂ L {s : ℂ | σA - 1 / 2 < s.re} :=
    hLdiff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)

  have hU1 : IsUnitaryChar (𝓞 K) K (1 : (AdeleRing (𝓞 K) K)ˣ →* ℂˣ) := fun t => by simp
  have hI1 : IsIdeleClassChar (𝓞 K) K (1 : (AdeleRing (𝓞 K) K)ˣ →* ℂˣ) := fun t => by simp
  set ωR : (AdeleRing (𝓞 K) K)ˣ →* ℂˣ := R.centralChar.comp Subgroup.topEquiv.symm.toMonoidHom with hωR
  have hωR_apply : ∀ z : (AdeleRing (𝓞 K) K)ˣ, ωR z = R.centralChar ⟨z, Subgroup.mem_top z⟩ := fun z => rfl
  have hxZ' : ∀ (z : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K),
      x (centralScalar (𝓞 K) K z * g) = ((ωR z : ℂˣ) : ℂ) * x g := fun z g => by rw [hωR_apply]; exact hxZ z g
  have hZtot : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ((ωR z : ℂˣ) : ℂ) * (starRingEnd ℂ) ((ωR z : ℂˣ) : ℂ) * (((1 : (AdeleRing (𝓞 K) K)ˣ →* ℂˣ) z : ℂˣ) : ℂ) *
        (((1 : (AdeleRing (𝓞 K) K)ˣ →* ℂˣ) z : ℂˣ) : ℂ) =
        ((NumberField.TateGlobal.ideleNorm K z ^ (2 * w) : ℝ) : ℂ) := by
    intro z
    simp only [MonoidHom.one_apply, Units.val_one, mul_one]
    rw [Complex.mul_conj', hωR_apply, hω z]
    have h0 : 0 ≤ NumberField.TateGlobal.ideleNorm K z := (NumberField.TateGlobal.ideleNorm_pos z).le
    -- The pin's `push_cast` here (`:386`) is a no-op at v4.34: the goal arrives already pushed.
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num [mul_comm]

  have hbd4 : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
      ‖Θ.a v‖ ≤ ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ κ ∧
      ‖Θ.b v / ((Ideal.absNorm v.asIdeal : ℕ) : ℂ)‖ ≤ ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ κ ∧
      ‖(starRingEnd ℂ) (Θ.a v)‖ ≤ ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ κ ∧
      ‖(starRingEnd ℂ) (Θ.b v / ((Ideal.absNorm v.asIdeal : ℕ) : ℂ))‖ ≤ ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ κ := by
    intro v hv
    obtain ⟨h1, h2⟩ := hκ v hv
    exact ⟨h1, h2, by rwa [Complex.norm_conj], by rwa [Complex.norm_conj]⟩
  have hPneg' : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → ∀ g : AdelicGL2 (𝓞 K) K,
      Valued.v ((((Matrix.GeneralLinearGroup.det g : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).2 v) =
        (max (Valued.v (((g : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) 1 0).2 v))
             (Valued.v (((g : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) 1 1).2 v))) ^ 2 →
      ∀ m : ℕ, 0 < m →
        whittakerCoefficient K
            (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ψ x 1 ((heckeGen (𝓞 K) K v)⁻¹ ^ m * g) *
          (starRingEnd ℂ) (whittakerCoefficient K
            (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ψ x 1
            ((heckeGen (𝓞 K) K v)⁻¹ ^ m * g)) = 0 := by
    intro v hv g hg m hm
    rw [hPneg v hv g hg m hm, zero_mul]
  obtain ⟨σE, hEuler⟩ := AutomorphicForm.RankinSelberg.exists_hasProd_quotientIntegral_eq_sPartIntegral_mul_of_shell_recursion K hα
    (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂) (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
    (fun v => heckeGen (𝓞 K) K v) ψ hψ 1 1 ωR ωR w hU1 hU1 hZtot hI1 hI1 x x hxG hxG hxc hxc hxZ' hxZ' S hxK hxK
    (fun v => Θ.a v) (fun v => Θ.b v / ((Ideal.absNorm v.asIdeal : ℕ) : ℂ))
    (fun v => (starRingEnd ℂ) (Θ.a v)) (fun v => (starRingEnd ℂ) (Θ.b v / ((Ideal.absNorm v.asIdeal : ℕ) : ℂ)))
    κ hbd4 hP hPneg'

  set σ₀ : ℝ := max (max σA σE) 1 with hσ₀
  have hmain : ∀ s : ℂ, σ₀ < s.re →
      HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} =>
        ((LanglandsTunnell.RankinSelberg.rsEulerPoly (Θ.a v.1 / Θ.b v.1) (Θ.b v.1)⁻¹ (Θ.a v.1) (Θ.b v.1) 0).eval
          (((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-(s + 1 / 2))))⁻¹) (L s) ∧
      peterssonIntegral K w 𝓕
          (fun g => x g * (φ s g + ∑' ξ : K, φ s (adelicWeyl (𝓞 K) K *
            unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) ξ) * g))) x =
        (1 : ℂ) * RankinSelberg.sPartIntegral K S
          (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ψ x x (φ s) w e₁ e₂ * ζi s * L s := by
    intro s hs
    have hsA : σA < (s + 1 / 2).re := by
      have : (s + 1 / 2 : ℂ).re = s.re + 1 / 2 := by simp
      rw [this]; linarith [le_max_left (max σA σE) 1, le_max_left σA σE]
    have hsE : σE < s.re := by linarith [le_max_left (max σA σE) 1, le_max_right σA σE]
    have hs1 : 1 / 2 < s.re := by linarith [le_max_right (max σA σE) 1]
    have hs0 : 0 < s.re := by linarith

    obtain ⟨hInt, hIeq⟩ := AutomorphicForm.peterssonIntegral_mul_bruhatEisenstein_eq_integral_whittakerCoefficient_mul_conj_rationalCentreUnipotentQuotient K hα
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂) (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
      (fun v => heckeGen (𝓞 K) K v) ψ hψ 1 1 hU1 hU1 hI1 hI1 s (φ s) (hφ s) (hφc s) (fun g => hφsum s g hs1)
      x x hxG hxG hxc hxc hx0 hxW w e₁ e₂ he₁ he 𝓕 h𝓕s h𝓕 (hmaj s hs1) (hmaj s hs1)
    have hInt' : Integrable (fun q : RationalCentreUnipotentQuotient K =>
        RankinSelberg.quotientIntegrand K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ψ x x (φ s) w e₁ e₂ q.out)
        (rationalCentreUnipotentQuotientMeasure K) := hInt
    obtain ⟨Prod, hPf, hQ⟩ := hEuler s hsE (φ s) (hφ s) (hφc s) (fun v hv kv g => hφsph s v hv kv g) e₁ e₂ hInt'

    have hfac : ∀ v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
        (1 - (Θ.b v.1 / ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ)) *
              (starRingEnd ℂ) (Θ.b v.1 / ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ)) *
            (((((1 : (AdeleRing (𝓞 K) K)ˣ →* ℂˣ) (uniformizerIdele K v.1) : ℂˣ) : ℂ) *
                ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ ((1 / 2 + w : ℂ) - s)) /
              ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ)) ^ 2) /
          (LanglandsTunnell.RankinSelberg.rsEulerPoly (Θ.a v.1) (((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) * (Θ.b v.1 / ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ)))
              ((starRingEnd ℂ) (Θ.a v.1)) (((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) * (starRingEnd ℂ) (Θ.b v.1 / ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ))) 0).eval
            ((((((1 : (AdeleRing (𝓞 K) K)ˣ →* ℂˣ) (uniformizerIdele K v.1) : ℂˣ) : ℂ) *
                ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ ((1 / 2 + w : ℂ) - s)) /
              ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ 2)) =
        (1 - ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-(2 * s + 1))) *
          ((LanglandsTunnell.RankinSelberg.rsEulerPoly (Θ.a v.1 / Θ.b v.1) (Θ.b v.1)⁻¹ (Θ.a v.1) (Θ.b v.1) 0).eval
            (((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-(s + 1 / 2))))⁻¹ := by
      intro v
      obtain ⟨hb0, -, hcb, hca⟩ := hgood v.1 v.2
      have hn1 : 1 < Ideal.absNorm v.1.asIdeal := by exact_mod_cast hN v.1
      rw [MonoidHom.one_apply]
      exact RankinSelbergTestDataProduct.local_factor_eq _ hn1 (Θ.a v.1) (Θ.b v.1) w s hb0 hcb hca
    have hPf' : HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} =>
        (1 - ((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-(2 * s + 1))) *
          ((LanglandsTunnell.RankinSelberg.rsEulerPoly (Θ.a v.1 / Θ.b v.1) (Θ.b v.1)⁻¹ (Θ.a v.1) (Θ.b v.1) 0).eval
            (((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-(s + 1 / 2))))⁻¹) Prod := by
      convert hPf using 1
      funext v
      exact (hfac v).symm
    have hboth := (hζprod s hs0).mul (hLprod s hsA)
    have hProd : Prod = ζi s * L s := hPf'.unique hboth
    refine ⟨hLprod s hsA, ?_⟩
    rw [hIeq]
    show RankinSelberg.quotientIntegral K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ψ x x (φ s) w e₁ e₂ = _
    rw [hQ, hProd]
    ring

  obtain ⟨aB, G, haB, hGan, hGeq, hGc, hGbd⟩ := AutomorphicForm.exists_analyticOnNhd_sub_one_half_mul_bruhatEisenstein_norm_le_archHeight_pow_of_isArchKFinite_family K hα φ hφ hφK hφf hφjc hφhol
  obtain ⟨r, aM, haM, hM2, hcrit⟩ := AutomorphicForm.exists_tendsto_sub_one_half_mul_bruhatEisenstein_continuation_of_isArchKFinite_family K hα φ hφ hφK hφf hφjc hφhol
  have hr : r ≠ 0 := hcrit hpos hex
  set a : ℝ := max (max aT (max aB aM)) (1 / 4) with ha_def
  have ha : a < 1 / 2 := by
    rw [ha_def]
    exact max_lt (max_lt haT (max_lt haB haM)) (by norm_num)
  have haT' : aT ≤ a := le_trans (le_max_left _ _) (le_max_left _ _)
  have haB' : aB ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have ha0 : (0 : ℝ) < a := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hsubB : {s : ℂ | a < s.re} ⊆ {s : ℂ | aB < s.re} := fun s hs => lt_of_le_of_lt haB' hs
  have hsubT : {s : ℂ | a < s.re} ⊆ {s : ℂ | aT < s.re} := fun s hs => lt_of_le_of_lt haT' hs
  have hsub0 : {s : ℂ | a < s.re} ⊆ {s : ℂ | 0 < s.re} := fun s hs => lt_trans ha0 hs

  have h𝓕cov' : 𝓕 ⊆ ⋃ i : ↥tset, (· * (i : AdelicGL2 (𝓞 K) K)) '' centreCutSiegelSet K c u d₁' d₂' := by
    intro g hg
    have := h𝓕cov hg
    simp only [Set.mem_iUnion] at this ⊢
    obtain ⟨t, ht, hgt⟩ := this
    exact ⟨⟨t, ht⟩, hgt⟩
  obtain ⟨hAan, hAeq⟩ := AutomorphicForm.exists_analyticOnNhd_eq_sub_mul_peterssonIntegral_of_norm_le_archHeight_pow_centreCutSiegelSet K w a c u d₁' d₂' hc (↥tset) (fun i => (i : AdelicGL2 (𝓞 K) K))
    𝓕 h𝓕m h𝓕cov' G (fun g => (hGan g).mono hsubB) (hGc.mono (Set.prod_mono hsubB subset_rfl))
    (fun C hC hCsub i => by
      obtain ⟨M, N, hMN⟩ := hGbd (c ^ (∑ w' : InfinitePlace K, w'.mult)) u (i : AdelicGL2 (𝓞 K) K) C
        (pow_pos hc _) hC (hCsub.trans hsubB)
      exact ⟨M, N, fun s hs g hg => hMN s hs g (centreCutSiegelSet_subset_integralWindowedSiegelSet hc.le hg)⟩)
    x x hxc hxc (fun i N => hdecay i.1 i.2 N)
  set A : ℂ → ℂ := fun s : ℂ => ∫ g in 𝓕, x g * G s g * (starRingEnd ℂ) (x g) *
      ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (-w) : ℝ) : ℂ)
      ∂(adelicGLHaar (Fin 2) (𝓞 K) K) with hA_def
  have hA2 : ∀ s : ℂ, 1 / 2 < s.re →
      A s = (s - 1 / 2) * peterssonIntegral K w 𝓕
        (fun g => x g * (φ s g + ∑' ξ : K, φ s (adelicWeyl (𝓞 K) K *
          unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) ξ) * g))) x := by
    intro s hs
    exact hAeq (1 / 2) (1 / 2) (fun s g => φ s g + ∑' ξ : K, φ s (adelicWeyl (𝓞 K) K *
      unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) ξ) * g)) (fun s g hs' => hGeq s g hs') s hs (lt_trans ha hs)

  have hhalf : (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2 : ℂ)).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [Complex.closure_setOfPred_lt_re]
    show (1 / 2 : ℝ) ≤ (1 / 2 : ℂ).re
    norm_num
  have hG12 : ∀ g : AdelicGL2 (𝓞 K) K, G (1 / 2) g = r := by
    intro g
    have h12B : (1 / 2 : ℂ) ∈ {s : ℂ | aB < s.re} := by show aB < (1 / 2 : ℂ).re; norm_num; linarith
    have hT1 : Tendsto (fun s => G s g) (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2)) (𝓝 (G (1 / 2) g)) :=
      ((hGan g (1 / 2) h12B).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    obtain ⟨E', -, -, hE'eq, hE't⟩ := hM2 g
    have hsub : {s : ℂ | 1 / 2 < s.re} ⊆ {(1 / 2 : ℂ)}ᶜ := by
      intro s hs h
      rw [Set.mem_singleton_iff] at h
      rw [h] at hs
      norm_num at hs
    have hT2' : Tendsto (fun s : ℂ => (s - 1 / 2) * E' s) (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2)) (𝓝 r) :=
      hE't.mono_left (nhdsWithin_mono _ hsub)
    have hT2 : Tendsto (fun s => G s g) (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2)) (𝓝 r) := by
      refine hT2'.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hE'eq s hs, hGeq s g hs]
    exact tendsto_nhds_unique hT1 hT2
  have hA3 : A (1 / 2) ≠ 0 := by
    have : A (1 / 2) = r * peterssonIntegral K w 𝓕 x x := by
      simp only [hA_def, hG12, peterssonIntegral]
      rw [← integral_const_mul]
      congr 1
      funext g
      ring
    rw [this]
    exact mul_ne_zero hr hPne

  refine ⟨S, f, φ, w, e₁, e₂, a, σ₀, 1, 𝓕, A, L, ζi, hS, hf, hφ, hφK, hφf, hφjc, hφhol, he₁, he, h𝓕, ha,
    ?_, one_ne_zero, hAan, hA2, hA3, hJan.mono hsubT, fun σ hσ => hJpos σ (lt_of_le_of_lt haT' hσ),
    hζan0.mono hsub0, fun s hs => ⟨hζne s (hsub0 hs), hζprod s (hsub0 hs)⟩,
    fun σ hσ => hζreal σ (lt_trans ha0 hσ), hLan.mono ?_, hmain⟩
  · show 1 / 2 < σ₀
    linarith [le_max_right (max σA σE) 1]
  · intro s hs
    show σA - 1 / 2 < s.re
    have : σ₀ < s.re := hs
    linarith [le_max_left (max σA σE) 1, le_max_left σA σE]

end

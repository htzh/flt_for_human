/-
  Rankin–Selberg test data from a cuspidal constituent, and the analyticity of the `S`-part
    integral on it.

    From a genuine cusp realization `R` of a Hecke eigensystem `Θ` and a constituent `V` containing it,
    this produces the whole Rankin–Selberg test package: a finite exceptional set `S` away from which `Θ`
    is unramified, a factorizable test function `f`, an induced-section family `φ` of half-integral
    weight with the growth and support properties the unfolding needs, a fundamental domain `𝓕` inside a
    determinant slab and a centre-cut Siegel cover of it, and the `rightConv` translate of `f` with its
    cuspidality, character, Whittaker vanishing/summability and Hecke-recursion data.  The conclusion
    also records that `s ↦ sPartIntegral … φ s` is analytic and positive-real on `{a < s.re}` for some
    `a < 1/2`, and that the Petersson self-pairing does not vanish — the input of the Rankin–Selberg
    Euler product.

  FLT provenance, pinned `aa2d8b3`:
  `Theorems/Thm_AutomorphicForm_RankinSelberg_exists_testData_sPartIntegral_self_analyticOnNhd_re_pos.lean` and `P2M/Sol/S_AutomorphicForm_RankinSelberg_exists_testData_sPartIntegral_self_analyticOnNhd_re_pos.lean`.

  ## Port deltas

  **Engine.** The pin's `S_` file carries 32 public declarations; `scaffold_audit` reads 28 of them
  already satisfied by this module's import closure (`RS12L`/`RS12W`/`RS12L_e13`/`RS12H` from
  `Cusp/UnramifiedPackage.lean`, `RS12T`/`RS27` from `Cusp/WhittakerMaximalCompact.lean`,
  `RankinSelberg.ShellSurgery`'s prelude rows, `AutomorphicForm.under_self`) and the 32nd (`solution`)
  folded into the row's name.  The three the closure does not carry are declared here, publicly, at
  the pin's last names in the pin's `RS12T` inner namespace (the port's
  `AutomorphicForm.SmoothCuspRealizationAt` prefix, as in `Cusp/WhittakerMaximalCompact.lean`):
  `isFactorizableTestFn_sum_left_translate` (pin `:341`), `measurable_majorant` (pin `:379`),
  `isIsotypicCuspFormAt_mono` (pin `:414`).  `check_port --force` reads 4 ok / 0 / 0.

  * The pin's `private adele_ext` (pin `:228`) is **not re-derived**: its only consumer is
    `RS12L_e13.placeEmbed_scalarPi` (pin `:231`), imported here from `Cusp/UnramifiedPackage.lean`,
    where the same two-line `Prod.ext` already sits `private` (`:240`).  Nothing here needs it, so no
    `Units.ext` route was needed either.
  * `measurable_majorant`: `continuous_mul_left` → `continuous_const_mul` (v4.34 rename, the same
    substitution `Cusp/WhittakerMaximalCompact.lean` records for `rightConv_sum_left_translate`), and
    `haveI : Countable K` → `have` (the v4.34 `linter.style.haveILetI`).  `Measurable.nnreal_tsum`
    warns as `@[deprecated (since := "2026-04-30")] "Use `Measurable.tsum` from
    `Mathlib.MeasureTheory.Constructions.Polish.Basic`"`, but that lemma does not exist in this
    checkout (`Polish/Basic.lean` has no `tsum` at all) and no other tsum-measurability lemma
    survives, so `linter.deprecated` is silenced at that one declaration (not module-wide).
  * `isIsotypicCuspFormAt_mono`: the port's copy at `Cusp/CutDerivBounds.lean:563` is a *different*
    statement (window monotonicity in `D`/`D'`) and is `private` in any case, so the pin's `S ⊆ S'`
    row is re-proved here, its body verbatim.
  * The three pin shape devices are the scaffold's, unchanged: `open scoped NNReal`, the module-level
    `attribute [local instance] NumberField.AdelicHaar.glBorel`, `open AutomorphicForm.SmoothCusp`.
    Four additions the pin also makes at module level, needed by the *proof* (not by any statement):
    `attribute [local instance] NumberField.AdelicHaar.borelSpace_glBorel`
    (`Measurable`/`MeasurableSet` at the explicit `glBorel` space) and
    `NumberField.Idele.ideleBorel`/`borelSpace_ideleBorel` (`diagOne`, `IsFundamentalDomain …
    idelicHaar`), plus `open AutomorphicForm.SmoothCuspRealizationAt` (so the transcribed proof keeps
    the pin's `RS12T.`/`RS12W.`/`RS12H.`/`RS27.` spellings), `open HeckeIntegralSeam
    NumberField.AdelicHeight` (the pin's `:95` opens) and `open scoped nonZeroDivisors` (the pin's
    `FractionalIdeal (𝓞 K)⁰`).
  * Proof-level drift in the row: `push_neg` → `push Not`; `if_neg`/`if_pos` →
    `ite_eq_right`/`ite_eq_left`; `haveI`/`letI` → `have`/`let` (six sites, `linter.style.haveILetI`);
    a `classical` at the head of the proof, which is what supplies the `DecidableEq
    (HeightOneSpectrum (𝓞 K))` the pin's environment had (`Finset` unions).  The pin's `RS12T`/`RS27`
    names the port homes elsewhere are cited at their port names:
    `RankinSelberg.ShellSurgery.{T2_unipotentGL2_algebraMap_eq_globalPoints, glArch_unipotentGL2_eq_one,
    mul_comm_of_glArch_eq_one_of_glFin_eq_one}`, `RankinSelberg.SPart.det_centralScalar`,
    `DCFN.glFin_diagOne_of_snd_eq_one`, and `under_self` for `RS12T.under_self`.
  * **Heartbeats.** The pin carries `set_option maxHeartbeats 6400000 in`, which is *not* carried.
    Transcribed literally with `productionPinsOf K (⋃ x ∈ T, …) …` written out at each of its 28
    sites, the row needs between 200 000 and 250 000 heartbeats (it elaborates at 250 000, dies at
    200 000 at an `isDefEq`).  Naming the bundle once — the `private abbrev testPins` above — brings it
    under 200 000 with nothing raised and nothing weakened; the whole file then elaborates at the cap
    in ≈ 30 s.

  spec-pin: Theorems/Thm_AutomorphicForm_RankinSelberg_exists_testData_sPartIntegral_self_analyticOnNhd_re_pos.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_RankinSelberg_exists_testData_sPartIntegral_self_analyticOnNhd_re_pos.lean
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
public import FLTForHuman.AutomorphicForm.Adelic.UnitFactorizableTheorems
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConvOpIsotypicCut
public import FLTForHuman.AutomorphicForm.Adelic.InducedSectionBorelIndicator
public import FLTForHuman.AutomorphicForm.Adelic.BruhatEisenstein
public import FLTForHuman.AutomorphicForm.Adelic.InducedSectionKRegular
public import FLTForHuman.AutomorphicForm.Adelic.MeasurableFundamentalDomainCover
public import FLTForHuman.AutomorphicForm.Adelic.PeterssonSelfPairing
public import FLTForHuman.RepTheory.LocalLanglands.WhittakerShell
public import FLTForHuman.AutomorphicForm.Adelic.RightConvCosetSum
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.RightConvHeightIntegral
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.NormExponent
public import FLTForHuman.AutomorphicForm.Adelic.HeckeCosetSeam
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerCoefficient
public import FLTForHuman.LanglandsTunnell.TateLocal.AddCharLevel
public import FLTForHuman.LanglandsTunnell.TateLocal.AddCharLevelDifferent
public import FLTForHuman.AutomorphicForm.Adelic.RankinSelbergShellIndicator
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerSmoothSummability
public import FLTForHuman.NumberTheory.NumberField.TateGlobalContinuousIdeleNorm
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.FundamentalDomain
public import FLTForHuman.AutomorphicForm.Adelic.ArchPeterssonPairing
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.IdeleNormValues
public import FLTForHuman.AutomorphicForm.Adelic.PeterssonSlabPairing
public import FLTForHuman.AutomorphicForm.Adelic.DetNormSlabFundamentalDomain
public import FLTForHuman.AutomorphicForm.Adelic.RightConvRegularity
public import FLTForHuman.AutomorphicForm.Adelic.WeylIntegrable
public import FLTForHuman.AutomorphicForm.Adelic.WeylIntegrable.Caps
public import FLTForHuman.AutomorphicForm.Adelic.TestFnTop
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentRightConv
public import FLTForHuman.AutomorphicForm.Adelic.IwasawaQuotientIntegral
public import FLTForHuman.AutomorphicForm.Adelic.AdelicTraceTail
public import FLTForHuman.AutomorphicForm.Adelic.MaximalCompactReductions
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerDiagOneExpansion
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerDiagOne
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.UnramifiedPackage
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.WhittakerMaximalCompact
public import FLTForHuman.AutomorphicForm.Adelic.RankinSelbergAnalyticity
public import FLTForHuman.AutomorphicForm.Adelic.KfSmoothReduction
public import FLTForHuman.AutomorphicForm.Adelic.RightTranslateSpan
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutWhittakerTorusDecay
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerRightConvBound
public import FLTForHuman.AutomorphicForm.Adelic.EtaFamily

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open NumberField NumberField.AdelicHaar NumberField.AdelicLevel NumberField.AdelicBox
open AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering IsDedekindDomain
open AutomorphicForm.CuspidalConstituent AutomorphicForm.SmoothCusp
-- The pin's engine block lives in `AutomorphicForm.SmoothCuspRealizationAt` in the port; opening it
-- lets the transcribed proof keep the pin's `RS12T.`/`RS12W.`/`RS12H.`/`RS27.` spellings.
open AutomorphicForm.SmoothCuspRealizationAt
open HeckeIntegralSeam NumberField.AdelicHeight
open scoped NNReal
open scoped nonZeroDivisors

attribute [local instance] NumberField.AdelicHaar.glBorel
-- The pin carries `borelSpace_glBorel` alongside it module-wide; `Measurable`/`MeasurableSet` for
-- `AdelicGL2` at the explicit `glBorel` space needs it (a theorem, hence an explicit attribute).
attribute [local instance] NumberField.AdelicHaar.borelSpace_glBorel
-- The pin's remaining two module-level instances (pin `:91`): the idèle space of `(AdeleRing)ˣ` is
-- `ideleBorel`, needed by `diagOne`/`IsFundamentalDomain … idelicHaar` in the body.
attribute [local instance] NumberField.Idele.ideleBorel NumberField.Idele.borelSpace_ideleBorel

noncomputable section

namespace RankinSelbergTestData

end RankinSelbergTestData

namespace AutomorphicForm

namespace SmoothCuspRealizationAt

/-! ## The pin's engine rows that the import closure does not carry

Pinned `aa2d8b3`: `P2M/Sol/S_AutomorphicForm_RankinSelberg_exists_testData_sPartIntegral_self_analyticOnNhd_re_pos.lean`
`:341`, `:379`, `:414`, transcribed verbatim in the pin's `RS12T` namespace. -/

namespace RS12T

theorem isFactorizableTestFn_sum_left_translate (K : Type) [Field K] [NumberField K]
    (f : AdelicGL2 (𝓞 K) K → ℂ) (hfT : IsFactorizableTestFn K f)
    {n : ℕ} (h : Fin n → AdelicGL2 (𝓞 K) K) (hharch : ∀ i, glArch (𝓞 K) K (h i) = 1) (cs : Fin n → ℂ) :
    IsFactorizableTestFn K (fun z => ∑ i, cs i * f ((h i)⁻¹ * z)) := by
  obtain ⟨fa, ff, hfa, ⟨hffl, hffc⟩, hfeq⟩ := hfT
  refine ⟨fa, fun y => ∑ i, cs i * ff ((glFin (𝓞 K) K (h i))⁻¹ * y), hfa, ⟨?_, ?_⟩, ?_⟩
  · have hterm : ∀ i, IsLocallyConstant fun y : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K) =>
        cs i * ff ((glFin (𝓞 K) K (h i))⁻¹ * y) := fun i =>
      (IsLocallyConstant.const (cs i)).mul (hffl.comp_continuous (continuous_const_mul _))
    have : (fun y : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K) => ∑ i, cs i * ff ((glFin (𝓞 K) K (h i))⁻¹ * y)) =
        ∑ i, fun y => cs i * ff ((glFin (𝓞 K) K (h i))⁻¹ * y) := by
      funext y; simp only [Finset.sum_apply]
    rw [this]
    exact Finset.sum_induction _ IsLocallyConstant (fun a b ha hb => ha.add hb)
      (IsLocallyConstant.const 0) (fun i _ => hterm i)
  · have hterm : ∀ i, HasCompactSupport fun y : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K) =>
        cs i * ff ((glFin (𝓞 K) K (h i))⁻¹ * y) := fun i =>
      (hffc.comp_homeomorph (Homeomorph.mulLeft (glFin (𝓞 K) K (h i))⁻¹)).mul_left
    have : (fun y : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K) => ∑ i, cs i * ff ((glFin (𝓞 K) K (h i))⁻¹ * y)) =
        ∑ i, fun y => cs i * ff ((glFin (𝓞 K) K (h i))⁻¹ * y) := by
      funext y; simp only [Finset.sum_apply]
    rw [this]
    exact Finset.sum_induction _ HasCompactSupport (fun a b ha hb => ha.add hb)
      HasCompactSupport.zero (fun i _ => hterm i)
  · intro g
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hfeq ((h i)⁻¹ * g), map_mul, map_mul, map_inv, map_inv, hharch i, inv_one, one_mul]
    ring

-- `Measurable.nnreal_tsum` is the only tsum-measurability lemma in v4.34.0's mathlib: the
-- deprecation message points at `Measurable.tsum` (`Constructions/Polish/Basic.lean`), which this
-- checkout does not define.  Suppressed at this one declaration, not module-wide.
set_option linter.deprecated false in
theorem measurable_majorant (K : Type) [Field K] [NumberField K]
    (φ : AdelicGL2 (𝓞 K) K → ℂ) (hφ : Continuous φ) :
    Measurable (fun g : AdelicGL2 (𝓞 K) K => ‖φ g‖ +
      ∑' ξ : K, ‖φ (adelicWeyl (𝓞 K) K * unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) ξ) * g)‖) := by
  refine hφ.norm.measurable.add ?_
  have : Countable K :=
    Countable.of_equiv (Fin (Module.finrank ℚ K) → ℚ) (Module.finBasis ℚ K).equivFun.symm.toEquiv
  have hterm : ∀ ξ : K, Measurable fun g : AdelicGL2 (𝓞 K) K =>
      ‖φ (adelicWeyl (𝓞 K) K * unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) ξ) * g)‖₊ :=
    fun ξ => (hφ.comp (continuous_const_mul _)).nnnorm.measurable
  have h := (Measurable.nnreal_tsum hterm).coe_nnreal_real
  have hfun : (fun g : AdelicGL2 (𝓞 K) K =>
      ∑' ξ : K, ‖φ (adelicWeyl (𝓞 K) K * unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) ξ) * g)‖) =
      fun g => ((∑' ξ : K, ‖φ (adelicWeyl (𝓞 K) K * unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) ξ) * g)‖₊ : ℝ≥0) : ℝ) := by
    funext g
    rw [NNReal.coe_tsum]
    simp only [coe_nnnorm]
  rw [hfun]
  exact h

theorem isIsotypicCuspFormAt_mono (K : Type) [Field K] [NumberField K]
    (pins : CarrierPins K) (ξ : pins.Z →* ℂˣ) (N : Ideal (𝓞 K)) {S S' : Finset (HeightOneSpectrum (𝓞 K))}
    (hSS' : S ⊆ S') (Φ : HeckeEigensystem K ℂ) (φ : AdelicGL2 (𝓞 K) K → ℂ)
    (h : IsIsotypicCuspFormAt K pins ξ N S Φ φ) : IsIsotypicCuspFormAt K pins ξ N S' Φ φ where
  smoothCusp := h.smoothCusp
  continuous := h.continuous
  level_invariant := h.level_invariant
  hecke_eigen := fun v hv => h.hecke_eigen v (fun hvS => hv (hSS' hvS))
  central_eigen := fun v hv => h.central_eigen v (fun hvS => hv (hSS' hvS))

end RS12T

end SmoothCuspRealizationAt

end AutomorphicForm


/-- The row's production-pins bundle, named once: the proof cites the same four-argument bundle 28
times, and re-elaborating it at each site is a large part of the declaration's heartbeat cost. -/
private abbrev testPins (K : Type) [Field K] [NumberField K] (c u d₁ d₂ : ℝ)
    (T : Finset (AdelicGL2 (𝓞 K) K)) : CarrierPins K :=
  productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
    (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
    (adelicBox K)

theorem AutomorphicForm.RankinSelberg.exists_testData_sPartIntegral_self_analyticOnNhd_re_pos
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
      (w e₁ e₂ d₁' d₂' a : ℝ) (𝓕 : Set (AdelicGL2 (𝓞 K) K)) (tset : Finset (AdelicGL2 (𝓞 K) K)),

      (∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → ¬ v.asIdeal ∣ Θ.level ∧ v ∉ R.exceptionalSet) ∧

      IsFactorizableTestFn K f ∧
      (∀ s, IsInducedSection (𝓞 K) K (etaFst 1 α hα s) (etaSnd 1 α hα s) (φ s)) ∧
      (∀ s, IsArchKFinite K (φ s)) ∧ (∀ s, IsKfSmooth K (φ s)) ∧
      Continuous (fun p : ℂ × AdelicGL2 (𝓞 K) K => φ p.1 p.2) ∧
      (∀ g, Differentiable ℂ (fun s => φ s g)) ∧
      (∀ (s : ℂ) (g : AdelicGL2 (𝓞 K) K), 1 / 2 < s.re →
        Summable fun ξ : K => ‖φ s (adelicWeyl (𝓞 K) K * unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) ξ) * g)‖) ∧
      (∀ (s : ℂ) (v : HeightOneSpectrum (𝓞 K)), v ∉ S →
        ∀ (kv : GL (Fin 2) (v.adicCompletionIntegers K)) (g : AdelicGL2 (𝓞 K) K),
          φ s (g * UnramifiedWhittaker.placeEmbed K v
            (Matrix.GeneralLinearGroup.map
              (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) kv)) = φ s g) ∧

      (∀ k : AdelicGL2 (𝓞 K) K, glFin (𝓞 K) K k ∈ finiteIntegralGL2 (𝓞 K) K →
          (∀ pl : InfinitePlace K, IsRowIsometry (archComponent K pl (glArch (𝓞 K) K k))) →
          0 ≤ (φ (1 / 2) k).re ∧ (φ (1 / 2) k).im = 0) ∧
      (∃ k : AdelicGL2 (𝓞 K) K, glFin (𝓞 K) K k ∈ finiteIntegralGL2 (𝓞 K) K ∧
          (∀ pl : InfinitePlace K, IsRowIsometry (archComponent K pl (glArch (𝓞 K) K k))) ∧
          φ (1 / 2) k ≠ 0) ∧

      0 < e₁ ∧ e₁ < e₂ ∧ MeasurableSet 𝓕 ∧
      𝓕 ⊆ {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc e₁ e₂} ∧
      IsFundamentalDomain (globalPoints (𝓞 K) K).range 𝓕
        ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict
          {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc e₁ e₂}) ∧
      0 < d₁' ∧ 𝓕 ⊆ (⋃ t ∈ tset, (· * t) '' centreCutSiegelSet K c u d₁' d₂') ∧

      Continuous (rightConv K R.toFun f) ∧ IsKfSmooth K (rightConv K R.toFun f) ∧
      @IsCuspidalFn _ (adeleBorel (𝓞 K) K) _ _
        (@ProbabilityTheory.cond _ (adeleBorel (𝓞 K) K) (adelicAddHaar (𝓞 K) K) (adelicBox K))
        unipotentGL2 (rightConv K R.toFun f) ∧
      (∀ (γ : Matrix.GeneralLinearGroup (Fin 2) K) (g : AdelicGL2 (𝓞 K) K),
        rightConv K R.toFun f (globalPoints (𝓞 K) K γ * g) = rightConv K R.toFun f g) ∧
      (∀ (z : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K),
        rightConv K R.toFun f (centralScalar (𝓞 K) K z * g) =
          ((R.centralChar ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ) * rightConv K R.toFun f g) ∧
      (∀ z : (AdeleRing (𝓞 K) K)ˣ,
        ‖((R.centralChar ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w) ∧
      (∀ g, whittakerCoefficient K
          (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
            (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
            (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (rightConv K R.toFun f) 0 g = 0) ∧
      (∀ g, Summable fun b : K => ‖whittakerCoefficient K
          (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
            (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
            (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (rightConv K R.toFun f) b g‖) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
        ∀ (kv : GL (Fin 2) (v.adicCompletionIntegers K)) (g : AdelicGL2 (𝓞 K) K),
          rightConv K R.toFun f (g * UnramifiedWhittaker.placeEmbed K v
            (Matrix.GeneralLinearGroup.map
              (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) kv)) = rightConv K R.toFun f g) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
        IsHeckeCosetEigenfunctionAt K (levelOne (𝓞 K) K Θ.level ⊓ finiteAdelicGL2Subgroup K)
          (heckeGen (𝓞 K) K v) v (rightConv K R.toFun f) (Θ.toRawCentral.a v)) ∧

      (∃ κ : ℝ, ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
        ‖Θ.a v‖ ≤ ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ κ ∧
        ‖Θ.b v / ((Ideal.absNorm v.asIdeal : ℕ) : ℂ)‖ ≤ ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ κ) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → ∀ g : AdelicGL2 (𝓞 K) K,
        Valued.v ((((Matrix.GeneralLinearGroup.det g : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).2 v) =
          (max (Valued.v (((g : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) 1 0).2 v))
               (Valued.v (((g : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) 1 1).2 v))) ^ 2 →
        ∀ m : ℕ,
          whittakerCoefficient K
              (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
                (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
                (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (rightConv K R.toFun f) 1
              ((heckeGen (𝓞 K) K v) ^ m * g) *
            (starRingEnd ℂ) (whittakerCoefficient K
              (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
                (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
                (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (rightConv K R.toFun f) 1
              ((heckeGen (𝓞 K) K v) ^ m * g)) =
          UnramifiedWhittaker.heckeRecursionSeq ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) (Θ.a v)
              (Θ.b v / ((Ideal.absNorm v.asIdeal : ℕ) : ℂ)) m *
            UnramifiedWhittaker.heckeRecursionSeq ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ((starRingEnd ℂ) (Θ.a v))
              ((starRingEnd ℂ) (Θ.b v / ((Ideal.absNorm v.asIdeal : ℕ) : ℂ))) m *
            (whittakerCoefficient K
                (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
                  (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
                  (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (rightConv K R.toFun f) 1 g *
              (starRingEnd ℂ) (whittakerCoefficient K
                (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
                  (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
                  (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (rightConv K R.toFun f) 1 g))) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → ∀ g : AdelicGL2 (𝓞 K) K,
        Valued.v ((((Matrix.GeneralLinearGroup.det g : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).2 v) =
          (max (Valued.v (((g : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) 1 0).2 v))
               (Valued.v (((g : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) 1 1).2 v))) ^ 2 →
        ∀ m : ℕ, 0 < m →
          whittakerCoefficient K
              (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
                (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
                (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (rightConv K R.toFun f) 1
              ((heckeGen (𝓞 K) K v)⁻¹ ^ m * g) = 0) ∧

      (∀ t ∈ tset, ∀ N : ℕ, IntegrableOn
        (fun g => ‖rightConv K R.toFun f g‖ * ‖rightConv K R.toFun f g‖ *
          (1 + archHeight K (glArch (𝓞 K) K (g * t⁻¹))) ^ N *
          NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (-w))
        (𝓕 ∩ (· * t) '' centreCutSiegelSet K c u d₁' d₂') (adelicGLHaar (Fin 2) (𝓞 K) K)) ∧

      (∀ s : ℂ, 1 / 2 < s.re → IntegrableOn (fun g => ‖rightConv K R.toFun f g‖ ^ 2 *
          (‖φ s g‖ + ∑' ξ : K, ‖φ s (adelicWeyl (𝓞 K) K *
            unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) ξ) * g)‖) *
          NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (-w)) 𝓕
          (adelicGLHaar (Fin 2) (𝓞 K) K)) ∧

      peterssonIntegral K w 𝓕 (rightConv K R.toFun f) (rightConv K R.toFun f) ≠ 0 ∧

      a < 1 / 2 ∧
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
          (NumberField.StandardAddChar.stdAddChar K) (rightConv K R.toFun f) (rightConv K R.toFun f) (φ σ) w e₁ e₂).re) := by
  classical
  intro α hα c u d₁ d₂ T hc hd₁ hd hcov Θ R hR tys V hV hRV
  have hN : Θ.level ≠ ⊥ := Θ.level_ne_bot
  obtain ⟨⟨hRV', hRlev⟩, hRt⟩ := hRV
  have hRne : ∃ g, R.toFun g ≠ 0 := R.exists_ne_zero
  obtain ⟨f, hfT, hfBF, hfbi, ⟨Sf, hNSf, hftier, hfsupp⟩, g₀, hx₀ne⟩ :=
    AutomorphicForm.exists_isUnitFactorizableAboveOfType_biInvariant_rightConv_ne_zero_of_mem_archCutSubmodule
      K Θ.level hN tys R.toFun hR hRne (fun g k hk => hRlev g k hk) hRt
  have hx₀V : rightConv K R.toFun f ∈ V := hV.1.rightConv_mem f tys hfT hfBF R.toFun hRV'
  obtain ⟨hICC, hmod, hcontImp⟩ := AutomorphicForm.SmoothCuspRealizationAt.isIdeleClassChar_and_admitsModulus_level_and_continuous_of_genuine K
    (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂) (fun v => heckeGen (𝓞 K) K v) (adelicBox K)
    Θ.toRawCentral R
  set ωR : (AdeleRing (𝓞 K) K)ˣ →* ℂˣ := R.centralChar.comp Subgroup.topEquiv.symm.toMonoidHom with hωRdef
  have hωR_apply : ∀ z : (AdeleRing (𝓞 K) K)ˣ, ωR z = R.centralChar ⟨z, Subgroup.mem_top z⟩ := fun z => rfl
  obtain ⟨w, hω⟩ := NumberField.TateGlobal.exists_norm_apply_eq_ideleNorm_rpow K ωR hICC (hcontImp hR)
  have hω' : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((R.centralChar ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w :=
    fun z => by rw [← hωR_apply]; exact hω z
  obtain ⟨d₁', d₂', tset, 𝓕, hd₁', h𝓕m, h𝓕s, h𝓕, h𝓕covC⟩ :=
    AutomorphicForm.exists_measurableSet_isFundamentalDomain_subset_iUnion_centreCutSiegelSet_of_coversModCentre
      K c u d₁ d₂ T hc hd₁ hd hcov 1 2 one_pos one_lt_two
  have hSψ : ∃ Sψ : Finset (HeightOneSpectrum (𝓞 K)), ∀ v ∉ Sψ,
      LanglandsTunnell.TateLocal.addCharLevel (NumberField.StandardAddChar.psiLocal K v) = 0 := by
    have hfin := FractionalIdeal.finite_factors (K := K)
      ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
    rw [Filter.eventually_cofinite] at hfin
    refine ⟨hfin.toFinset, fun v hv => ?_⟩
    by_contra hne
    refine hv (hfin.mem_toFinset.mpr ?_)
    rwa [LanglandsTunnell.TateLocal.addCharLevel_psiLocal_eq_count_differentIdeal] at hne
  obtain ⟨Sψ, hSψ0⟩ := hSψ
  set S : Finset (HeightOneSpectrum (𝓞 K)) := Sf ∪ R.exceptionalSet ∪ Sψ with hSdef
  have hSf_sub : Sf ⊆ S := fun v hv => by simp [hSdef, hv]
  have hS_good : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → ¬ v.asIdeal ∣ Θ.level ∧ v ∉ R.exceptionalSet := by
    intro v hv
    refine ⟨fun hdvd => hv ?_, fun hex => hv ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hNSf v hdvd))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hex)
  obtain ⟨hx₀c, hx₀smooth⟩ :=
    AutomorphicForm.CuspidalConstituent.continuous_and_isSmoothCuspAutomorphicFnAt_rightTranslate_of_mem_cuspKFiniteSubmodule K
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂) (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
      (fun v => heckeGen (𝓞 K) K v) R.centralChar (rightConv K R.toFun f) (hV.1.le hx₀V)
  have hx₀1 : IsSmoothCuspAutomorphicFnAt K (testPins K c u d₁ d₂ T) R.centralChar (rightConv K R.toFun f) := by
    have h1 := hx₀smooth 1
    have : rightTranslate K (1 : AdelicGL2 (𝓞 K) K) (rightConv K R.toFun f) = rightConv K R.toFun f :=
      funext fun y => by simp [rightTranslate_apply]
    rwa [this] at h1
  have hx₀G : ∀ (γ : Matrix.GeneralLinearGroup (Fin 2) K) (g : AdelicGL2 (𝓞 K) K),
      rightConv K R.toFun f (globalPoints (𝓞 K) K γ * g) = rightConv K R.toFun f g := by
    let : MeasurableSpace (AdelicGL2 (𝓞 K) K) := (testPins K c u d₁ d₂ T).mS
    let : MeasureSpace (AdelicGL2 (𝓞 K) K) := ⟨(testPins K c u d₁ d₂ T).μ⟩
    exact hx₀1.1.1.left_invariant
  have hx₀per : ∀ (β : K) (uu : AdeleRing (𝓞 K) K) (hh : AdelicGL2 (𝓞 K) K),
      rightConv K R.toFun f (unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) β + uu) * hh) =
        rightConv K R.toFun f (unipotentGL2 uu * hh) := by
    intro β uu hh
    rw [unipotentGL2_add, mul_assoc, RankinSelberg.ShellSurgery.T2_unipotentGL2_algebraMap_eq_globalPoints, hx₀G]
  have hx₀leftN : ∀ (β : K) (g : AdelicGL2 (𝓞 K) K),
      rightConv K R.toFun f (unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) β) * g) = rightConv K R.toFun f g := by
    intro β g
    rw [RankinSelberg.ShellSurgery.T2_unipotentGL2_algebraMap_eq_globalPoints]
    exact hx₀G _ g
  have hx₀int : ∀ (α' : K) (g : AdelicGL2 (𝓞 K) K), WhittakerCoefficientIntegrable K (testPins K c u d₁ d₂ T)
      (NumberField.StandardAddChar.stdAddChar K) (rightConv K R.toFun f) α' g :=
    (AutomorphicForm.whittakerCoefficientIntegrable_and_summable_of_isKfSmooth_of_contDiff_mixedSpace K
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂) (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
      (fun v => heckeGen (𝓞 K) K v) _ (NumberField.StandardAddChar.isGlobalAddChar_stdAddChar K) _ hx₀leftN hx₀1.2
      (AutomorphicForm.continuous_rightConv_and_contDiff_of_isFactorizableTestFn K R.toFun hR f hfT).2).1
  have hUv : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → ∀ kv : GL (Fin 2) (v.adicCompletionIntegers K),
      UnramifiedWhittaker.placeEmbed K v (Matrix.GeneralLinearGroup.map
        (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) kv) ∈
        levelOne (𝓞 K) K Θ.level ⊓ finiteAdelicGL2Subgroup K := by
    intro v hv kv
    obtain ⟨hlv, -⟩ := hS_good v hv
    set k : GL (Fin 2) (v.adicCompletion K) := Matrix.GeneralLinearGroup.map
        (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) kv with hkdef
    have hk : ∀ i j, (k : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) i j ∈ v.adicCompletionIntegers K := by
      intro i j
      show (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) ((kv : Matrix (Fin 2) (Fin 2) _) i j) ∈ _
      exact SetLike.coe_mem _
    have hk' : ∀ i j, ((k⁻¹ : GL (Fin 2) (v.adicCompletion K)) : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) i j
        ∈ v.adicCompletionIntegers K := by
      intro i j
      have : k⁻¹ = Matrix.GeneralLinearGroup.map
          (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) kv⁻¹ := by rw [hkdef, map_inv]
      rw [this]
      show (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) (((kv⁻¹ : GL (Fin 2) _) : Matrix (Fin 2) (Fin 2) _) i j) ∈ _
      exact SetLike.coe_mem _
    have hb : idealBound (𝓞 K) Θ.level v = 1 := idealBound_eq_one_of_not_dvd hN hlv
    show AdelicDock.finEmbed (𝓞 K) K (AdelicDock.localEmbed (𝓞 K) K v k) ∈ _
    rw [Subgroup.mem_inf]
    refine ⟨?_, ?_⟩
    · rw [AdelicDock.finEmbed_mem_levelOne_iff, AdelicDock.localEmbed_mem_finiteLevelOne_iff,
        AdelicDock.mem_localLevelOne_iff]
      refine ⟨⟨hk, ?_, ?_⟩, ⟨hk', ?_, ?_⟩⟩ <;> rw [hb]
      · simpa [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] using hk 1 0
      · simpa [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] using sub_mem (hk 1 1) (one_mem _)
      · simpa [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] using hk' 1 0
      · simpa [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] using sub_mem (hk' 1 1) (one_mem _)
    · rw [mem_finiteAdelicGL2Subgroup_iff, AdelicDock.glArch_finEmbed]
  have hpure : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
      ∃ reps : Fin (Ideal.absNorm v.asIdeal + 1) → AdelicGL2 (𝓞 K) K,
        IsHeckeCosetSystem (levelOne (𝓞 K) K Θ.level ⊓ finiteAdelicGL2Subgroup K) (heckeGen (𝓞 K) K v) reps ∧
        ∀ j, ∃ m : GL (Fin 2) (v.adicCompletion K), reps j = UnramifiedWhittaker.placeEmbed K v m := by
    intro v hv
    obtain ⟨hlv, -⟩ := hS_good v hv
    obtain ⟨ϖ, hϖ0, -, -, sec, -, hsysAll⟩ := HeckeIntegralSeam.exists_isHeckeCosetSystem_localRep_heckeGen K v
    have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
    let : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
    have hcard : Fintype.card (𝓞 K ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
      rw [← Nat.card_eq_fintype_card, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have hcardO : Fintype.card (Option (𝓞 K ⧸ v.asIdeal)) = Ideal.absNorm v.asIdeal + 1 := by
      rw [Fintype.card_option, hcard]
    set eO : Option (𝓞 K ⧸ v.asIdeal) ≃ Fin (Ideal.absNorm v.asIdeal + 1) := Fintype.equivFinOfCardEq hcardO with heO
    set repsL : Option (𝓞 K ⧸ v.asIdeal) → AdelicGL2 (𝓞 K) K := fun o => AdelicDock.finEmbed (𝓞 K) K
      (AdelicDock.localEmbed (𝓞 K) K v (o.elim (LocalGL2.localRepInf ϖ hϖ0) (fun c' => LocalGL2.localRepSome ϖ hϖ0
        (algebraMap (𝓞 K) (v.adicCompletionIntegers K) (sec c'))))) with hrepsL
    refine ⟨repsL ∘ eO.symm, RS12H.isHeckeCosetSystem_comp_equiv repsL eO.symm (hsysAll Θ.level hlv), fun j => ?_⟩
    simp only [hrepsL, Function.comp]
    exact ⟨_, rfl⟩
  have hx₀lev : ∀ g : AdelicGL2 (𝓞 K) K, ∀ k ∈ levelOne (𝓞 K) K Θ.level ⊓ finiteAdelicGL2Subgroup K,
      rightConv K R.toFun f (g * k) = rightConv K R.toFun f g := by
    intro g k hk
    obtain ⟨hfc, hfcs⟩ := AutomorphicForm.continuous_and_hasCompactSupport_of_isFactorizableTestFn K f hfT
    have key := RS12T.rightConv_sum_left_translate K R.toFun f hR hfc hfcs (fun _ : Fin 1 => k) (fun _ => 1) g
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul] at key
    rw [← key]
    congr 1
    funext z
    exact ((hfbi k⁻¹ (inv_mem hk) z).1)
  have hx₀arch : rightConv K R.toFun f ∈ archCutSubmodule K tys := by
    have hmapI : ∀ (φr : 𝓞 K →+* 𝓞 K), (∀ x, φr x = x) → Ideal.map φr Θ.level = Θ.level := by
      intro φr hφr
      have h : φr = RingHom.id (𝓞 K) := RingHom.ext hφr
      rw [h, Ideal.map_id]
    set SL : Finset (HeightOneSpectrum (𝓞 K)) := Sf ∪ R.exceptionalSet with hSL
    have hiso0 : R.toFun ∈ isotypicCuspSubmodule K (testPins K c u d₁ d₂ T) R.centralChar Θ.level SL Θ := by
      refine IsIsotypicCuspFormAt.mem_isotypicCuspSubmodule ?_
      exact RS12T.isIsotypicCuspFormAt_mono K _ R.centralChar Θ.level Finset.subset_union_right Θ R.toFun
        (R.isIsotypicCuspFormAt hR)
    have hunder : ∀ w : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.under (𝓞 K) w ∈ Sf → w ∈ SL := by
      intro w hw
      rw [under_self] at hw
      exact Finset.mem_union_left _ hw
    have h6 := AutomorphicForm.convOp_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_isUnitFactorizableAboveOfType K K
      c u d₁ d₂ T hd hc hd₁ hcov R.centralChar Θ.level Sf SL hunder hNSf Θ tys f
      (by rw [hmapI _ (fun x => rfl)]; exact hftier) R.toFun
      ⟨by rw [hmapI _ (fun x => rfl)]; exact hiso0, hRt⟩
    exact h6.2
  have hx₀cut : rightConv K R.toFun f ∈ V ⊓ levelInvariantSubmodule K (testPins K c u d₁ d₂ T) Θ.level ⊓ archCutSubmodule K tys :=
    ⟨⟨hx₀V, fun g k hk => hx₀lev g k hk⟩, hx₀arch⟩
  have hSψ_sub : Sψ ⊆ S := fun v hv => by simp [hSdef, hv]
  obtain ⟨t₀, k₀, hk₀, ht₀, hWpt⟩ :=
    AutomorphicForm.SmoothCuspRealizationAt.exists_mem_maximalCompactAt_whittakerCoefficient_rightConv_diagOne_mul_ne_zero
      K c u d₁ d₂ T Θ R hR (fun g k hk => hRlev g k hk) f hfT S Sf Sψ hSf_sub hSψ_sub hfsupp hS_good hSψ0 hfbi hx₀1 ⟨g₀, hx₀ne⟩
  set κ : AdelicGL2 (𝓞 K) K := AdelicDock.finEmbed (𝓞 K) K (glFin (𝓞 K) K k₀) with hκdef
  have hκarch : glArch (𝓞 K) K κ = 1 := AdelicDock.glArch_finEmbed _ _ _
  have hκfin : glFin (𝓞 K) K κ = glFin (𝓞 K) K k₀ := AdelicDock.glFin_finEmbed _ _ _
  have hκv : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → finComponent (𝓞 K) K v (glFin (𝓞 K) K κ) = 1 := fun v hv => by
    rw [hκfin]; exact (mem_maximalCompactAt_iff.mp hk₀).2 v hv
  have hκcomm : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → ∀ xv : GL (Fin 2) (v.adicCompletion K),
      κ * UnramifiedWhittaker.placeEmbed K v xv = UnramifiedWhittaker.placeEmbed K v xv * κ :=
    fun v hv xv => RS27.commute_placeEmbed_of_finComponent_eq_one K hκarch (hκv v hv) xv
  have ht₀ne : ∀ v : HeightOneSpectrum (𝓞 K), Valued.v ((((t₀ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).2 v) ≠ 0 := by
    intro v
    rw [Valuation.ne_zero_iff, RS27.evalAt_eq]
    exact (Units.map (RS27.evalAt K v : AdeleRing (𝓞 K) K →* v.adicCompletion K) t₀).ne_zero
  set aexp : HeightOneSpectrum (𝓞 K) → ℤ := fun v => Multiplicative.toAdd (WithZero.unzero (ht₀ne v)) with haexp
  have haexp_spec : ∀ v, Valued.v ((((t₀ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).2 v) =
      ((Multiplicative.ofAdd (aexp v) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := fun v => by
    simp only [haexp, ofAdd_toAdd, WithZero.coe_unzero]
  obtain ⟨mK, ys, MK, hys, hKU⟩ :=
    AutomorphicForm.CuspidalConstituent.exists_forall_whittakerCoefficient_mul_eq_sum_mul_whittakerCoefficient_mul_diagOne_of_isCuspConstituent
      K c u d₁ d₂ T hc hd₁ hd hcov R.centralChar Θ.level hN tys V hV (rightConv K R.toFun f) hx₀cut w hω'
  have hysκ : ∀ i : Fin mK, ∃ cB : HeightOneSpectrum (𝓞 K) → ℤ, ∀ bb : (AdeleRing (𝓞 K) K)ˣ,
      (∃ v : HeightOneSpectrum (𝓞 K), WithZero.exp (cB v) < Valued.v ((((bb : AdeleRing (𝓞 K) K)).2) v)) →
      whittakerCoefficient K (testPins K c u d₁ d₂ T) (NumberField.StandardAddChar.stdAddChar K) (rightTranslate K κ (ys i)) 1 (diagOne bb) = 0 := by
    intro i
    obtain ⟨-, hsm⟩ :=
      AutomorphicForm.CuspidalConstituent.continuous_and_isSmoothCuspAutomorphicFnAt_rightTranslate_of_mem_cuspKFiniteSubmodule K
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂) (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
        (fun v => heckeGen (𝓞 K) K v) R.centralChar (ys i) (hV.1.le (hys i).1.1)
    have hleft : ∀ (β : K) (g : AdelicGL2 (𝓞 K) K),
        rightTranslate K κ (ys i) (unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) β) * g) = rightTranslate K κ (ys i) g := by
      intro β g
      let : MeasurableSpace (AdelicGL2 (𝓞 K) K) := (testPins K c u d₁ d₂ T).mS
      let : MeasureSpace (AdelicGL2 (𝓞 K) K) := ⟨(testPins K c u d₁ d₂ T).μ⟩
      rw [RankinSelberg.ShellSurgery.T2_unipotentGL2_algebraMap_eq_globalPoints]
      exact (hsm κ).1.1.left_invariant _ g
    obtain ⟨cB, -, hcB⟩ := AutomorphicForm.exists_whittakerCoefficient_one_diagOne_eq_zero_of_exp_lt_valuation K
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂) (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
      (fun v => heckeGen (𝓞 K) K v) (NumberField.StandardAddChar.stdAddChar K)
      (NumberField.StandardAddChar.isGlobalAddChar_stdAddChar K) (rightTranslate K κ (ys i)) hleft (hsm κ).2
    exact ⟨cB, hcB⟩
  choose cB hcB using hysκ
  set m : ℕ := (Finset.univ.sup fun i : Fin mK => S.sup fun v => (cB i v).toNat) with hmdef
  have hm_ge : ∀ (i : Fin mK) (v : HeightOneSpectrum (𝓞 K)), v ∈ S → cB i v ≤ (m : ℤ) := by
    intro i v hv
    have h1 : (cB i v).toNat ≤ m := by
      rw [hmdef]
      exact (Finset.le_sup (f := fun v => (cB i v).toNat) hv).trans
        (Finset.le_sup (f := fun i : Fin mK => S.sup fun v => (cB i v).toNat) (Finset.mem_univ i))
    calc cB i v ≤ ((cB i v).toNat : ℤ) := Int.self_le_toNat _
      _ ≤ (m : ℤ) := by exact_mod_cast h1
  have hboxvan : ∀ k : AdelicGL2 (𝓞 K) K, glFin (𝓞 K) K k = 1 →
      (∀ pl : InfinitePlace K, IsRowIsometry (archComponent K pl (glArch (𝓞 K) K k))) →
      ∀ t : (AdeleRing (𝓞 K) K)ˣ,
        (∃ v ∈ S, ((Multiplicative.ofAdd (m : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) <
          Valued.v ((((t : AdeleRing (𝓞 K) K)).2) v)) →
        whittakerCoefficient K (testPins K c u d₁ d₂ T) (NumberField.StandardAddChar.stdAddChar K) (rightConv K R.toFun f) 1
          (diagOne t * k * κ) = 0 := by
    intro k hkf hka t ht
    obtain ⟨cs', ε, hε2, -, -, hexp⟩ := hKU k hkf hka
    have hkκ : k * κ = κ * k := (RankinSelberg.ShellSurgery.mul_comm_of_glArch_eq_one_of_glFin_eq_one K hκarch hkf).symm
    have hκε : κ * diagOne ε = diagOne ε * κ :=
      RankinSelberg.ShellSurgery.mul_comm_of_glArch_eq_one_of_glFin_eq_one K hκarch (DCFN.glFin_diagOne_of_snd_eq_one K ε hε2)
    rw [mul_assoc, hkκ, ← mul_assoc, hexp (diagOne t * κ)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_assoc, hκε, ← mul_assoc, ← map_mul,
      RS12W.whittakerCoefficient_mul_right K _ _ (ys i) 1 (diagOne (t * ε)) κ]
    have hfun : (fun y => ys i (y * κ)) = rightTranslate K κ (ys i) := funext fun y => by simp [rightTranslate_apply]
    rw [hfun, hcB i (t * ε) ?_, mul_zero]
    obtain ⟨v, hv, hlt⟩ := ht
    refine ⟨v, lt_of_le_of_lt (b := ((Multiplicative.ofAdd (m : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))) ?_ ?_⟩
    · exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (hm_ge i v hv))
    · have hεv : ((ε : AdeleRing (𝓞 K) K)).2 v = 1 := by rw [hε2]; rfl
      rwa [Units.val_mul, RS27.evalAt_eq, map_mul, ← RS27.evalAt_eq, ← RS27.evalAt_eq, hεv, mul_one]
  set x₀κ : AdelicGL2 (𝓞 K) K → ℂ := fun g => rightConv K R.toFun f (g * κ) with hx₀κdef
  have hx₀κper : ∀ (β : K) (uu : AdeleRing (𝓞 K) K) (hh : AdelicGL2 (𝓞 K) K),
      x₀κ (unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) β + uu) * hh) = x₀κ (unipotentGL2 uu * hh) := by
    intro β uu hh
    have hh' := hx₀per β uu (hh * κ)
    simp only [hx₀κdef, mul_assoc] at hh' ⊢
    exact hh'
  have hx₀κint : ∀ (α' : K) (g : AdelicGL2 (𝓞 K) K), WhittakerCoefficientIntegrable K (testPins K c u d₁ d₂ T)
      (NumberField.StandardAddChar.stdAddChar K) x₀κ α' g := by
    intro α' g
    simpa [WhittakerCoefficientIntegrable, hx₀κdef, mul_assoc] using hx₀int α' (g * κ)
  obtain ⟨r, y, cs, hysupp, hycomm, hWmult, hμbox⟩ :=
    AutomorphicForm.exists_unipotent_surgery_whittakerCoefficient_diagOne_mul_eq_sum_mul_shell K
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂) x₀κ hx₀κper hx₀κint S m aexp
  set h : Fin r → AdelicGL2 (𝓞 K) K := fun i => unipotentGL2 (y i) * κ with hhdef
  have hharch : ∀ i, glArch (𝓞 K) K (h i) = 1 := fun i => by
    simp only [hhdef, map_mul, RankinSelberg.ShellSurgery.glArch_unipotentGL2_eq_one K (y i) (hysupp i).1, hκarch, one_mul]
  have hhcomm : ∀ i, ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → ∀ xv : GL (Fin 2) (v.adicCompletion K),
      h i * UnramifiedWhittaker.placeEmbed K v xv = UnramifiedWhittaker.placeEmbed K v xv * h i := by
    intro i v hv xv
    simp only [hhdef]
    rw [mul_assoc, hκcomm v hv xv, ← mul_assoc, hycomm i v hv xv, mul_assoc]
  set f' : AdelicGL2 (𝓞 K) K → ℂ := fun z => ∑ i, cs i * f ((h i)⁻¹ * z) with hf'def
  set x : AdelicGL2 (𝓞 K) K → ℂ := rightConv K R.toFun f' with hxdef
  have hxsum : ∀ g, x g = ∑ i, cs i * rightConv K R.toFun f (g * h i) := by
    intro g
    obtain ⟨hfc, hfcs⟩ := AutomorphicForm.continuous_and_hasCompactSupport_of_isFactorizableTestFn K f hfT
    exact RS12T.rightConv_sum_left_translate K R.toFun f hR hfc hfcs h cs g
  obtain ⟨nS, hnS0, hxlow⟩ :=
    AutomorphicForm.exists_depth_forall_apply_mul_lowerUnipotentGL2_eq_of_sum_translate K Θ.level hN S
      (rightConv K R.toFun f) hx₀lev r h cs x hxsum
  have hsect : ∃ φ₀ : AdelicGL2 (𝓞 K) K → ℂ,
      IsInducedSection (𝓞 K) K (etaFst 1 α hα (1 / 2)) (etaSnd 1 α hα (1 / 2)) φ₀ ∧
      Continuous φ₀ ∧ IsArchKFinite K φ₀ ∧ IsKfSmooth K φ₀ ∧
      (∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
        ∀ (kv : GL (Fin 2) (v.adicCompletionIntegers K)) (g : AdelicGL2 (𝓞 K) K),
          φ₀ (g * UnramifiedWhittaker.placeEmbed K v
            (Matrix.GeneralLinearGroup.map
              (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) kv)) = φ₀ g) ∧
      (∀ k : AdelicGL2 (𝓞 K) K, glFin (𝓞 K) K k ∈ finiteIntegralGL2 (𝓞 K) K →
        (∀ w : InfinitePlace K, IsRowIsometry (archComponent K w (glArch (𝓞 K) K k))) →
        φ₀ k = 0 ∨ φ₀ k = 1) ∧
      φ₀ 1 = 1 ∧
      (∀ (g k : AdelicGL2 (𝓞 K) K), glFin (𝓞 K) K k = 1 →
        (∀ w : InfinitePlace K, IsRowIsometry (archComponent K w (glArch (𝓞 K) K k))) →
        φ₀ (g * k) = φ₀ g) ∧
      (∀ k : AdelicGL2 (𝓞 K) K,
        (∃ v ∈ S, ¬ Valued.v (((k : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) 1 0).2 v) ≤
            Valued.v (((k : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) 1 1).2 v) *
              ((Multiplicative.ofAdd (-(nS : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))) →
        φ₀ k = 0) := by
    obtain ⟨hφ₀ind, hφ₀c, hφ₀K, hφ₀f, -, hφ₀sph, hφ₀arch, hφ₀val, hφ₀one⟩ :=
      AutomorphicForm.isInducedSection_indicator_bottomRow_mul_adelicHeight_cpow K hα (1 / 2) S (fun _ => nS)
        (fun _ _ => hnS0)
    refine ⟨_, hφ₀ind, hφ₀c, hφ₀K, hφ₀f, hφ₀sph, hφ₀val, hφ₀one, hφ₀arch, fun k hk => ?_⟩
    obtain ⟨v, hv, hnot⟩ := hk
    exact ite_eq_right fun hall => hnot (hall v hv)
  obtain ⟨φ₀, hφ₀ind, hφ₀c, hφ₀K, hφ₀f, hφ₀sph, hφ₀val, hφ₀one, hφ₀arch, hφ₀supp⟩ := hsect
  obtain ⟨φ, hφhalf, hφ, hφK, hφf, hφjc, hφhol, hφflat⟩ :=
    AutomorphicForm.exists_flat_isInducedSection_family_eq_of_isInducedSection K hα 1 1 (1 / 2) _ hφ₀ind hφ₀K hφ₀f hφ₀c
  have hU1 : IsUnitaryChar (𝓞 K) K (1 : (AdeleRing (𝓞 K) K)ˣ →* ℂˣ) := fun t => by simp
  have hφc : ∀ s, Continuous (φ s) := fun s => hφjc.comp (Continuous.prodMk continuous_const continuous_id)
  have hφsum : ∀ (s : ℂ) (g : AdelicGL2 (𝓞 K) K), 1 / 2 < s.re →
      Summable (fun ξ : K => ‖φ s (adelicWeyl (𝓞 K) K * unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) ξ) * g)‖) :=
    fun s g hs => AutomorphicForm.bruhatTransversal_summand_norm_summable_of_re_gt_half K hα 1 1 hU1 hU1 s hs (φ s) (hφ s) (hφc s) g
  have hφsph : ∀ (s : ℂ) (v : HeightOneSpectrum (𝓞 K)), v ∉ S →
      ∀ (kv : GL (Fin 2) (v.adicCompletionIntegers K)) (g : AdelicGL2 (𝓞 K) K),
        φ s (g * UnramifiedWhittaker.placeEmbed K v
          (Matrix.GeneralLinearGroup.map
            (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) kv)) = φ s g := by
    intro s v hv kv g
    set kk := UnramifiedWhittaker.placeEmbed K v (Matrix.GeneralLinearGroup.map
            (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) kv) with hkk
    have hind' : IsInducedSection (𝓞 K) K (etaFst 1 α hα s) (etaSnd 1 α hα s) (fun g => φ s (g * kk)) :=
      (hφ s).rightTranslate kk
    have key := AutomorphicForm.IsInducedSection.eq_of_eqOn_maximalCompact K (etaFst 1 α hα s) (etaSnd 1 α hα s)
      (fun g => φ s (g * kk)) (φ s) hind' (hφ s) ?_
    · exact congrFun key g
    · intro k hkf hka
      set kloc : GL (Fin 2) (v.adicCompletion K) := Matrix.GeneralLinearGroup.map
            (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) kv with hkloc
      have hkk_eq : kk = AdelicDock.finEmbed (𝓞 K) K (AdelicDock.localEmbed (𝓞 K) K v kloc) := rfl
      have hint_k : ∀ i j, (kloc : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) i j ∈ v.adicCompletionIntegers K := by
        intro i j
        show (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) ((kv : Matrix (Fin 2) (Fin 2) _) i j) ∈ _
        exact SetLike.coe_mem _
      have hint_k' : ∀ i j, ((kloc⁻¹ : GL (Fin 2) (v.adicCompletion K)) : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) i j
          ∈ v.adicCompletionIntegers K := by
        intro i j
        have : kloc⁻¹ = Matrix.GeneralLinearGroup.map
            (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) kv⁻¹ := by rw [hkloc, map_inv]
        rw [this]
        show (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) (((kv⁻¹ : GL (Fin 2) _) : Matrix (Fin 2) (Fin 2) _) i j) ∈ _
        exact SetLike.coe_mem _
      have hkkfin : glFin (𝓞 K) K kk ∈ finiteIntegralGL2 (𝓞 K) K := by
        rw [hkk_eq, AdelicDock.glFin_finEmbed]
        refine finiteLevelOne_le_finiteLevelZero (𝓞 K) K ⊤ ?_
        rw [AdelicDock.localEmbed_mem_finiteLevelOne_iff, AdelicDock.mem_localLevelOne_iff]
        refine ⟨⟨hint_k, ?_, ?_⟩, ⟨hint_k', ?_, ?_⟩⟩ <;> rw [idealBound_top]
        · simpa [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] using hint_k 1 0
        · simpa [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] using sub_mem (hint_k 1 1) (one_mem _)
        · simpa [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] using hint_k' 1 0
        · simpa [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] using sub_mem (hint_k' 1 1) (one_mem _)
      have hkkarch : glArch (𝓞 K) K kk = 1 := by rw [hkk_eq, AdelicDock.glArch_finEmbed]
      have hprod_fin : glFin (𝓞 K) K (k * kk) ∈ finiteIntegralGL2 (𝓞 K) K := by
        rw [map_mul]; exact mul_mem hkf hkkfin
      have hprod_arch : ∀ w : InfinitePlace K, IsRowIsometry (archComponent K w (glArch (𝓞 K) K (k * kk))) := by
        intro w'; rw [map_mul, hkkarch, mul_one]; exact hka w'
      show φ s (k * kk) = φ s k
      rw [hφflat s (1 / 2) (k * kk) hprod_fin hprod_arch, hφflat s (1 / 2) k hkf hka, hφhalf]
      exact hφ₀sph v hv kv k
  have hxV : x ∈ V := by
    have hfun : x = ∑ i, cs i • rightTranslate K (h i) (rightConv K R.toFun f) := by
      funext g
      rw [hxsum g, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [rightTranslate_apply, smul_eq_mul]
    rw [hfun]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact hV.1.rightTranslate_fin_mem (h i) ((mem_finiteAdelicGL2Subgroup_iff K (h i)).mpr (hharch i)) _ hx₀V
  have hf'T : IsFactorizableTestFn K f' := RS12T.isFactorizableTestFn_sum_left_translate K f hfT h hharch cs
  have hdecay : ∀ t ∈ tset, ∀ N : ℕ, IntegrableOn
      (fun g => ‖x g‖ * ‖x g‖ * (1 + archHeight K (glArch (𝓞 K) K (g * t⁻¹))) ^ N *
        NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (-w))
      (𝓕 ∩ (· * t) '' centreCutSiegelSet K c u d₁' d₂') (adelicGLHaar (Fin 2) (𝓞 K) K) := by
    intro t ht N
    have key := AutomorphicForm.integrableOn_norm_rightConv_sq_mul_archHeight_pow_mul_ideleNorm_rpow_inter_centreCutSiegelSet K
      c u d₁ d₂ T hd hcov R.centralChar R.toFun R.smoothCusp.1 hR f' hf'T w 1 2 one_pos one_lt_two 𝓕 h𝓕m h𝓕s h𝓕 c u d₁' d₂' hc hd₁' t N
    have hfun : (fun g => ‖x g‖ * ‖x g‖ * (1 + archHeight K (glArch (𝓞 K) K (g * t⁻¹))) ^ N *
        NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (-w)) =
        (fun g => ‖rightConv K R.toFun f' g‖ ^ 2 * (1 + archHeight K (glArch (𝓞 K) K (g * t⁻¹))) ^ N *
        NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (-w)) := by
      funext g; simp only [hxdef, sq]
    rw [hfun]; exact key
  obtain ⟨hxc, hxsmooth⟩ :=
    AutomorphicForm.CuspidalConstituent.continuous_and_isSmoothCuspAutomorphicFnAt_rightTranslate_of_mem_cuspKFiniteSubmodule K
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂) (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
      (fun v => heckeGen (𝓞 K) K v) R.centralChar x (hV.1.le hxV)
  have hx1 : IsSmoothCuspAutomorphicFnAt K _ R.centralChar x := by
    have h1 := hxsmooth 1
    have : rightTranslate K (1 : AdelicGL2 (𝓞 K) K) x = x := funext fun y => by simp [rightTranslate_apply]
    rwa [this] at h1
  have hxG : ∀ (γ : Matrix.GeneralLinearGroup (Fin 2) K) (g : AdelicGL2 (𝓞 K) K),
      x (globalPoints (𝓞 K) K γ * g) = x g := by
    let : MeasurableSpace (AdelicGL2 (𝓞 K) K) := (testPins K c u d₁ d₂ T).mS
    let : MeasureSpace (AdelicGL2 (𝓞 K) K) := ⟨(testPins K c u d₁ d₂ T).μ⟩
    exact hx1.1.1.left_invariant
  have hxZ : ∀ (z : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K),
      x (centralScalar (𝓞 K) K z * g) = ((R.centralChar ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ) * x g := by
    let : MeasurableSpace (AdelicGL2 (𝓞 K) K) := (testPins K c u d₁ d₂ T).mS
    let : MeasureSpace (AdelicGL2 (𝓞 K) K) := ⟨(testPins K c u d₁ d₂ T).μ⟩
    intro z g
    exact hx1.1.1.central_transform ⟨z, Subgroup.mem_top z⟩ g
  have hPne : peterssonIntegral K w 𝓕 x x ≠ 0 := by
    refine AutomorphicForm.peterssonIntegral_self_ne_zero_of_isFundamentalDomain_of_continuous K w 1 2 one_pos one_lt_two
      𝓕 h𝓕m h𝓕s h𝓕 x ?_ ?_ ?_ ?_
    · exact hxc
    · exact hxG
    ·
      have hk₀f : glFin (𝓞 K) K (k₀ * κ⁻¹) = 1 := by rw [map_mul, map_inv, hκfin, mul_inv_cancel]
      have hk₀a : ∀ pl : InfinitePlace K, IsRowIsometry (archComponent K pl (glArch (𝓞 K) K (k₀ * κ⁻¹))) := by
        intro pl
        rw [map_mul, map_inv, hκarch, inv_one, mul_one]
        exact (mem_adelicMaximalCompact_iff.mp (maximalCompactAt_le K S hk₀)).2 pl
      have hk₀κ : k₀ * κ⁻¹ * κ = k₀ := inv_mul_cancel_right _ _
      have ht₀box : ∀ v ∈ S, Valued.v ((((t₀ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).2 v) ≤
          ((Multiplicative.ofAdd (m : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
        intro v hv
        by_contra hlt
        rw [not_le] at hlt
        have h0 := hboxvan (k₀ * κ⁻¹) hk₀f hk₀a t₀ ⟨v, hv, hlt⟩
        rw [mul_assoc, hk₀κ] at h0
        exact hWpt h0
      have hxfun : x = fun g => ∑ i, cs i * x₀κ (g * unipotentGL2 (y i)) := by
        funext g
        rw [hxsum g]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hhdef, hx₀κdef, mul_assoc]
      have hcommk : ∀ i, (k₀ * κ⁻¹) * unipotentGL2 (y i) = unipotentGL2 (y i) * (k₀ * κ⁻¹) := fun i =>
        (RankinSelberg.ShellSurgery.mul_comm_of_glArch_eq_one_of_glFin_eq_one K (RankinSelberg.ShellSurgery.glArch_unipotentGL2_eq_one K (y i) (hysupp i).1) hk₀f).symm
      have hmul := hWmult t₀ (k₀ * κ⁻¹) hcommk
      have hμ1 := hμbox t₀ ht₀box
      rw [ite_eq_left (fun v _ => haexp_spec v)] at hμ1
      rw [← hxfun, hμ1, one_mul] at hmul
      have hW₁x₀κ : whittakerCoefficient K (testPins K c u d₁ d₂ T) (NumberField.StandardAddChar.stdAddChar K) x₀κ 1 (diagOne t₀ * (k₀ * κ⁻¹)) =
          whittakerCoefficient K (testPins K c u d₁ d₂ T) (NumberField.StandardAddChar.stdAddChar K) (rightConv K R.toFun f) 1 (diagOne t₀ * k₀) := by
        rw [hx₀κdef, ← RS12W.whittakerCoefficient_mul_right K _ _ (rightConv K R.toFun f) 1 (diagOne t₀ * (k₀ * κ⁻¹)) κ,
          mul_assoc, hk₀κ]
      have hxne : ∃ g₁, x g₁ ≠ 0 := by
        by_contra hall
        push Not at hall
        have hx0 : x = fun _ => 0 := funext hall
        have hW0 : whittakerCoefficient K (testPins K c u d₁ d₂ T) (NumberField.StandardAddChar.stdAddChar K) x 1 (diagOne t₀ * (k₀ * κ⁻¹)) = 0 := by
          rw [hx0]; simp only [whittakerCoefficient, zero_mul, MeasureTheory.integral_zero]
        rw [hW0] at hmul
        have hz : whittakerCoefficient K (testPins K c u d₁ d₂ T) (NumberField.StandardAddChar.stdAddChar K)
            (rightConv K R.toFun f) 1 (diagOne t₀ * k₀) = 0 := by rw [← hW₁x₀κ]; exact hmul.symm
        exact hWpt hz
      obtain ⟨g₁, hg₁⟩ := hxne
      have h32 : (0 : ℝ) < 3 / 2 / NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g₁) :=
        div_pos (by norm_num) (NumberField.TateGlobal.ideleNorm_pos _)
      obtain ⟨z, -, hzn⟩ := NumberField.TateGlobal.exists_ideleNorm_eq_and_snd_eq_one K _ (Real.sqrt_pos.mpr h32)
      refine ⟨centralScalar (𝓞 K) K z * g₁, ?_, ?_⟩
      · have hdet : Matrix.GeneralLinearGroup.det (centralScalar (𝓞 K) K z * g₁) =
            z * z * Matrix.GeneralLinearGroup.det g₁ := by
          rw [map_mul, RankinSelberg.SPart.det_centralScalar]
        rw [hdet, NumberField.TateGlobal.ideleNorm_mul, NumberField.TateGlobal.ideleNorm_mul, hzn,
          Real.mul_self_sqrt h32.le, div_mul_cancel₀ _ (NumberField.TateGlobal.ideleNorm_pos _).ne']
        constructor <;> norm_num
      · rw [hxZ z g₁]
        exact mul_ne_zero (Units.ne_zero _) hg₁
    ·
      have hcov𝓕 : 𝓕 = ⋃ t ∈ tset, (𝓕 ∩ (· * t) '' centreCutSiegelSet K c u d₁' d₂') := by
        apply Set.Subset.antisymm
        · intro g hg
          have := h𝓕covC hg
          simp only [Set.mem_iUnion] at this ⊢
          obtain ⟨t, ht, hgt⟩ := this
          exact ⟨t, ht, hg, hgt⟩
        · intro g hg
          simp only [Set.mem_iUnion] at hg
          obtain ⟨t, -, hg, -⟩ := hg
          exact hg
      rw [hcov𝓕]
      refine (integrableOn_finset_iUnion).mpr fun t ht => ?_
      have h0 := hdecay t ht 0
      refine h0.congr_fun (fun g _ => ?_) (h𝓕m.inter
        ((Homeomorph.mulRight t).measurableEmbedding.measurableSet_image.mpr (measurableSet_centreCutSiegelSet c u d₁' d₂')))
      simp only [pow_zero, mul_one, sq]
  have hmaj : ∀ s : ℂ, 1 / 2 < s.re → IntegrableOn
      (fun g => ‖x g‖ ^ 2 * (‖φ s g‖ + ∑' ξ : K, ‖φ s (adelicWeyl (𝓞 K) K *
          unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) ξ) * g)‖) *
        NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (-w)) 𝓕 (adelicGLHaar (Fin 2) (𝓞 K) K) := by
    intro s hs
    have hcov𝓕 : 𝓕 = ⋃ t ∈ tset, (𝓕 ∩ (· * t) '' centreCutSiegelSet K c u d₁' d₂') := by
      apply Set.Subset.antisymm
      · intro g hg
        have := h𝓕covC hg
        simp only [Set.mem_iUnion] at this ⊢
        obtain ⟨t, ht, hgt⟩ := this
        exact ⟨t, ht, hg, hgt⟩
      · intro g hg
        simp only [Set.mem_iUnion] at hg
        obtain ⟨t, -, hg, -⟩ := hg
        exact hg
    rw [hcov𝓕]
    refine integrableOn_finset_iUnion.mpr fun t ht => ?_
    obtain ⟨Cφ, hCφ⟩ := AutomorphicForm.exists_norm_le_mul_adelicHeight_rpow_of_isInducedSection K hα 1 1 hU1 hU1 s (φ s) (hφ s) (hφc s)
    obtain ⟨CE, hCE⟩ := AutomorphicForm.exists_flatEisenstein_mul_le_mul_archHeight_rpow_of_mem_centreCutSiegelSet K
      c u d₁' d₂' hc t s.re hs
    set p : ℝ := s.re + 1 / 2 with hp
    have hp0 : 0 ≤ p := by rw [hp]; linarith
    set N : ℕ := ⌈p⌉₊ with hN
    have hpN : p ≤ (N : ℝ) := Nat.le_ceil p
    set C₀ : ℝ := max Cφ 0 * max CE 0 with hC₀
    have hC₀nn : 0 ≤ C₀ := mul_nonneg (le_max_right _ _) (le_max_right _ _)
    have hdom : ∀ g ∈ 𝓕 ∩ (· * t) '' centreCutSiegelSet K c u d₁' d₂',
        ‖‖x g‖ ^ 2 * (‖φ s g‖ + ∑' ξ : K, ‖φ s (adelicWeyl (𝓞 K) K *
            unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) ξ) * g)‖) *
          NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (-w)‖ ≤
        C₀ * (‖x g‖ * ‖x g‖ * (1 + archHeight K (glArch (𝓞 K) K (g * t⁻¹))) ^ N *
          NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (-w)) := by
      rintro g ⟨-, s₀, hs₀, rfl⟩
      obtain ⟨hsumE, hEle⟩ := hCE s₀ hs₀
      have hwt : 0 ≤ NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det (s₀ * t)) ^ (-w) :=
        Real.rpow_nonneg (NumberField.TateGlobal.ideleNorm_pos _).le _
      have hCφ' : ∀ g, ‖φ s g‖ ≤ max Cφ 0 * adelicHeight K g ^ p := fun g =>
        (hCφ g).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (adelicHeight_pos g).le _))
      have hmajle : ‖φ s (s₀ * t)‖ + ∑' ξ : K, ‖φ s (adelicWeyl (𝓞 K) K *
            unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) ξ) * (s₀ * t))‖ ≤
          max Cφ 0 * (adelicHeight K (s₀ * t) ^ p + ∑' ξ : K, adelicHeight K (adelicWeyl (𝓞 K) K *
            unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) ξ) * (s₀ * t)) ^ p) := by
        rw [mul_add, ← tsum_mul_left]
        refine add_le_add (hCφ' _) ?_
        refine Summable.tsum_le_tsum (fun ξ => hCφ' _) (hφsum s _ hs) (hsumE.mul_left _)
      have hEle' : adelicHeight K (s₀ * t) ^ p + ∑' ξ : K, adelicHeight K (adelicWeyl (𝓞 K) K *
            unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) ξ) * (s₀ * t)) ^ p ≤
          max CE 0 * (1 + archHeight K (glArch (𝓞 K) K s₀)) ^ N := by
        refine hEle.trans ?_
        have hH0 : 0 ≤ archHeight K (glArch (𝓞 K) K s₀) := (archHeight_pos K _).le
        have h1 : archHeight K (glArch (𝓞 K) K s₀) ^ p ≤ (1 + archHeight K (glArch (𝓞 K) K s₀)) ^ (N : ℝ) :=
          (Real.rpow_le_rpow hH0 (by linarith) hp0).trans
            (Real.rpow_le_rpow_of_exponent_le (by linarith) hpN)
        rw [Real.rpow_natCast] at h1
        calc CE * archHeight K (glArch (𝓞 K) K s₀) ^ p
            ≤ max CE 0 * archHeight K (glArch (𝓞 K) K s₀) ^ p :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hH0 _)
          _ ≤ max CE 0 * (1 + archHeight K (glArch (𝓞 K) K s₀)) ^ N :=
              mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
      have hmaj0 : 0 ≤ ‖φ s (s₀ * t)‖ + ∑' ξ : K, ‖φ s (adelicWeyl (𝓞 K) K *
            unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) ξ) * (s₀ * t))‖ :=
        add_nonneg (norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)
      rw [mul_inv_cancel_right, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hmaj0) hwt), sq]
      have hxx : 0 ≤ ‖x (s₀ * t)‖ * ‖x (s₀ * t)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      calc ‖x (s₀ * t)‖ * ‖x (s₀ * t)‖ * (‖φ s (s₀ * t)‖ + ∑' ξ : K, ‖φ s (adelicWeyl (𝓞 K) K *
              unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) ξ) * (s₀ * t))‖) *
            NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det (s₀ * t)) ^ (-w)
          ≤ ‖x (s₀ * t)‖ * ‖x (s₀ * t)‖ * (max Cφ 0 * (max CE 0 * (1 + archHeight K (glArch (𝓞 K) K s₀)) ^ N)) *
            NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det (s₀ * t)) ^ (-w) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hxx) hwt
              exact hmajle.trans (mul_le_mul_of_nonneg_left hEle' (le_max_right _ _))
        _ = C₀ * (‖x (s₀ * t)‖ * ‖x (s₀ * t)‖ * (1 + archHeight K (glArch (𝓞 K) K s₀)) ^ N *
            NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det (s₀ * t)) ^ (-w)) := by
              rw [hC₀]; ring
    have hbd := (hdecay t ht N).const_mul C₀
    have hmeasPiece : MeasurableSet (𝓕 ∩ (· * t) '' centreCutSiegelSet K c u d₁' d₂') :=
      h𝓕m.inter ((Homeomorph.mulRight t).measurableEmbedding.measurableSet_image.mpr
        (measurableSet_centreCutSiegelSet c u d₁' d₂'))
    refine Integrable.mono' hbd ?_ ?_
    ·
      have hwtc : Continuous fun g : AdelicGL2 (𝓞 K) K =>
          NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (-w) :=
        (NumberField.TateGlobal.continuous_ideleNorm_det K).rpow_const fun g =>
          Or.inl (NumberField.TateGlobal.ideleNorm_pos _).ne'
      exact (((hxc.norm.pow 2).measurable.mul (RS12T.measurable_majorant K (φ s) (hφc s))).mul
        hwtc.measurable).aestronglyMeasurable
    · exact (ae_restrict_iff' hmeasPiece).mpr (Filter.Eventually.of_forall hdom)
  obtain ⟨cIW, hcIW0, hcIWtop, hIW⟩ :=
    AutomorphicForm.exists_lintegral_rationalCentreUnipotentQuotientMeasure_eq_mul_setLIntegral_iwasawa K
  have hDexists : ∃ D : Set (AdeleRing (𝓞 K) K)ˣ, MeasurableSet D ∧
      IsFundamentalDomain (M4aHerbrand.principalIdeles (𝓞 K) K) D (NumberField.Idele.idelicHaar K) := by
    have := NumberField.Idele.isHaarMeasure_idelicHaar K
    obtain ⟨D, hD, hDF, -⟩ :=
      NumberField.TateGlobal.exists_isFundamentalDomain_principalIdeles_forall_exists_integrableOn_min_ideleNorm_pow K
        (NumberField.Idele.idelicHaar K)
    exact ⟨D, hD, hDF⟩
  obtain ⟨D, hD, hDF⟩ := hDexists
  obtain ⟨Cctr, hCctr0, hCctrtop, hCctr⟩ :=
    NumberField.Idele.exists_setLIntegral_indicator_ideleNorm_sq_mul_mem_Icc_eq_const K D hD hDF 1 2 one_pos one_lt_two
  have hsmall := fun (g : AdelicGL2 (𝓞 K) K) (hg : glArch (𝓞 K) K g = 1) =>
    AutomorphicForm.CuspidalConstituent.exists_norm_whittakerCoefficient_diagOne_mul_le_ideleNorm_rpow_mul_prod_min_of_isCuspConstituent_mul_of_glArch_eq_one
      K c u d₁ d₂ T hc hd₁ hd hcov R.centralChar Θ.level hN tys V hV (rightConv K R.toFun f) hx₀cut w hω' g hg
  have harchT : ∀ g : AdelicGL2 (𝓞 K) K, glArch (𝓞 K) K g = 1 → ∀ F : AdelicGL2 (𝓞 K) K → ℂ,
      F ∈ archCutSubmodule K tys → (fun y => F (y * g)) ∈ archCutSubmodule K tys := by
    intro g hg F hF
    rw [mem_archCutSubmodule_iff] at hF ⊢
    intro pl
    let L : (AdelicGL2 (𝓞 K) K → ℂ) →ₗ[ℂ] (AdelicGL2 (𝓞 K) K → ℂ) :=
      { toFun := fun F y => F (y * g), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hle : (⨆ i : Fin (tys.card pl), archTypeSubmoduleAt K pl (tys.rep pl i)) ≤
        (⨆ i : Fin (tys.card pl), archTypeSubmoduleAt K pl (tys.rep pl i)).comap L := by
      refine iSup_le fun i => ?_
      intro G hG
      refine Submodule.mem_comap.mpr (Submodule.mem_iSup_of_mem i ?_)
      exact comp_mul_mem_typeSubmodule_of_commute hG g fun k =>
        RankinSelberg.ShellSurgery.mul_comm_of_glArch_eq_one_of_glFin_eq_one K hg (glFin_rowIsometryInclAt₀ K pl k)
    exact hle (hF pl)
  have hlarge : ∀ g : AdelicGL2 (𝓞 K) K, glArch (𝓞 K) K g = 1 → ∀ M : ℕ,
      ∃ Cg : ℝ, ∀ k : AdelicGL2 (𝓞 K) K, glFin (𝓞 K) K k = 1 →
        (∀ pl : InfinitePlace K, IsRowIsometry (archComponent K pl (glArch (𝓞 K) K k))) →
        ∀ a : (AdeleRing (𝓞 K) K)ˣ, ((a : AdeleRing (𝓞 K) K)).2 = 1 → ∀ pl : InfinitePlace K,
          ‖whittakerCoefficient K (testPins K c u d₁ d₂ T) (NumberField.StandardAddChar.stdAddChar K) (rightConv K R.toFun f) 1
            (diagOne a * k * g)‖ ≤
            Cg * NumberField.TateGlobal.ideleNorm K a ^ (w / 2) * ‖((a : AdeleRing (𝓞 K) K)).1 pl‖ ^ (-(M : ℝ)) := by
    intro g hg M
    set fg : AdelicGL2 (𝓞 K) K → ℂ := fun z => ∑ i : Fin 1, (1 : ℂ) * f ((g)⁻¹ * z) with hfg
    have hfgT : IsFactorizableTestFn K fg :=
      RS12T.isFactorizableTestFn_sum_left_translate K f hfT (fun _ : Fin 1 => g) (fun _ => hg) (fun _ => 1)
    obtain ⟨hfc, hfcs⟩ := AutomorphicForm.continuous_and_hasCompactSupport_of_isFactorizableTestFn K f hfT
    have hconvg : rightConv K R.toFun fg = fun y => rightConv K R.toFun f (y * g) := by
      funext y
      rw [hfg, RS12T.rightConv_sum_left_translate K R.toFun f hR hfc hfcs (fun _ : Fin 1 => g) (fun _ => 1) y]
      simp
    have hxtg : rightConv K R.toFun fg ∈ archCutSubmodule K tys := by
      rw [hconvg]; exact harchT g hg _ hx₀arch
    obtain ⟨Cg, hCg⟩ :=
      AutomorphicForm.exists_norm_whittakerCoefficient_rightConv_diagOne_mul_le_ideleNorm_rpow_mul_norm_infinitePlace_rpow_neg K
        c u d₁ d₂ T hd hcov R.centralChar R.toFun R.smoothCusp.1 hR fg hfgT tys hxtg w hω' M
    refine ⟨Cg, fun k hk hka a ha pl => ?_⟩
    have := hCg k hk hka a ha pl
    rwa [hconvg, ← RS12W.whittakerCoefficient_mul_right] at this
  have hx0 : ∀ g, whittakerCoefficient K (testPins K c u d₁ d₂ T) (NumberField.StandardAddChar.stdAddChar K) x 0 g = 0 := by
    intro g
    rw [whittakerCoefficient_zero_eq_constantTerm]
    exact hx1.1.2 g
  have hxleftN : ∀ (β : K) (g : AdelicGL2 (𝓞 K) K),
      x (unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) β) * g) = x g := by
    intro β g
    rw [RankinSelberg.ShellSurgery.T2_unipotentGL2_algebraMap_eq_globalPoints]
    exact hxG _ g
  have hxsmoothArch := (AutomorphicForm.continuous_rightConv_and_contDiff_of_isFactorizableTestFn K R.toFun hR f' hf'T).2
  have hxint : ∀ (α' : K) (g : AdelicGL2 (𝓞 K) K), WhittakerCoefficientIntegrable K (testPins K c u d₁ d₂ T)
      (NumberField.StandardAddChar.stdAddChar K) x α' g :=
    (AutomorphicForm.whittakerCoefficientIntegrable_and_summable_of_isKfSmooth_of_contDiff_mixedSpace K
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂) (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
      (fun v => heckeGen (𝓞 K) K v) _ (NumberField.StandardAddChar.isGlobalAddChar_stdAddChar K) x hxleftN hx1.2
      hxsmoothArch).1
  have hxper : ∀ (β : K) (uu : AdeleRing (𝓞 K) K) (hh : AdelicGL2 (𝓞 K) K),
      x (unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) β + uu) * hh) = x (unipotentGL2 uu * hh) := by
    intro β uu hh
    rw [unipotentGL2_add, mul_assoc, RankinSelberg.ShellSurgery.T2_unipotentGL2_algebraMap_eq_globalPoints, hxG]
  have hxW : ∀ g, Summable (fun b : K =>
      ‖whittakerCoefficient K (testPins K c u d₁ d₂ T) (NumberField.StandardAddChar.stdAddChar K) x b g‖) := by
    have hsmooth := (AutomorphicForm.continuous_rightConv_and_contDiff_of_isFactorizableTestFn K R.toFun hR f' hf'T).2
    exact AutomorphicForm.summable_norm_whittakerCoefficient_of_isKfSmooth_of_contDiff_mixedSpace K
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂) (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
      (fun v => heckeGen (𝓞 K) K v) _ (NumberField.StandardAddChar.isGlobalAddChar_stdAddChar K) x hxleftN hx1.2 hsmooth
  have PKGx := fun (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) =>
    AutomorphicForm.SmoothCuspRealizationAt.unramified_package_rightConv_sum_translate
      K c u d₁ d₂ T Θ R hR (fun g k hk => hRlev g k hk) f hfT S Sf Sψ hSf_sub hSψ_sub hfsupp hS_good hSψ0
      r h cs hharch hhcomm x hxsum hxint hxper hxZ v hv
  have hconv := fun (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) => (PKGx v hv).1
  have hκex : ∃ κ : ℝ, ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
      ‖Θ.a v‖ ≤ ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ κ ∧
      ‖Θ.b v / ((Ideal.absNorm v.asIdeal : ℕ) : ℂ)‖ ≤ ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ κ := by
    obtain ⟨Sfd, hSs, hSfd⟩ := AutomorphicForm.exists_isFundamentalDomain_globalPoints_range_restrict_ideleNorm_det_Icc K 1 2
    have hpair := AutomorphicForm.exists_sesqForm_eq_peterssonIntegral_of_isGenuineCuspRealizationAt_of_isFundamentalDomain K
      c u d₁ d₂ T hd hcov Θ Θ R R hR w hω' 1 2 one_pos one_lt_two Sfd hSs hSfd
    obtain ⟨κ, hκ0, hκ⟩ :=
      AutomorphicForm.exists_norm_a_le_absNorm_rpow_and_norm_b_le_of_smoothCuspRealizationAt_of_peterssonPairing K
        c u d₁ d₂ T Θ R w Sfd hpair (NumberField.TateGlobal.ideleNorm_uniformizerIdele K)
    refine ⟨κ, fun v _ => ⟨(hκ v).1, ?_⟩⟩
    have hN1 : (1 : ℝ) ≤ ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) := by
      have h1 : 1 ≤ Ideal.absNorm v.asIdeal := Nat.one_le_iff_ne_zero.mpr (by
        rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
      exact_mod_cast h1
    rw [norm_div, Complex.norm_natCast]
    calc ‖Θ.b v‖ / ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≤ ‖Θ.b v‖ := div_le_self (norm_nonneg _) hN1
      _ ≤ ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ κ := (hκ v).2
  have hUW : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → ∀ g : AdelicGL2 (𝓞 K) K,
      Valued.v ((((Matrix.GeneralLinearGroup.det g : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).2 v) =
        (max (Valued.v (((g : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) 1 0).2 v))
             (Valued.v (((g : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) 1 1).2 v))) ^ 2 →
      (∀ m : ℕ,
        whittakerCoefficient K
            (testPins K c u d₁ d₂ T) (NumberField.StandardAddChar.stdAddChar K) x 1 ((heckeGen (𝓞 K) K v) ^ m * g) * (starRingEnd ℂ) (whittakerCoefficient K
            (testPins K c u d₁ d₂ T) (NumberField.StandardAddChar.stdAddChar K) x 1 ((heckeGen (𝓞 K) K v) ^ m * g)) =
          UnramifiedWhittaker.heckeRecursionSeq ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) (Θ.toRawCentral.a v) (Θ.toRawCentral.b v) m *
            UnramifiedWhittaker.heckeRecursionSeq ((Ideal.absNorm v.asIdeal : ℕ) : ℂ)
              ((starRingEnd ℂ) (Θ.toRawCentral.a v)) ((starRingEnd ℂ) (Θ.toRawCentral.b v)) m *
            (whittakerCoefficient K
            (testPins K c u d₁ d₂ T) (NumberField.StandardAddChar.stdAddChar K) x 1 (g) * (starRingEnd ℂ) (whittakerCoefficient K
            (testPins K c u d₁ d₂ T) (NumberField.StandardAddChar.stdAddChar K) x 1 (g)))) ∧
      (∀ m : ℕ, 0 < m → whittakerCoefficient K
            (testPins K c u d₁ d₂ T) (NumberField.StandardAddChar.stdAddChar K) x 1 ((heckeGen (𝓞 K) K v)⁻¹ ^ m * g) = 0) := by
    intro v hv g hg
    obtain ⟨ψv, ϖ, hπ, b, hgen, -, hψ0, hψ1, hNw, hKw, hTw, hZw⟩ := (PKGx v hv).2
    have : Nonempty (Fin (Ideal.absNorm v.asIdeal)) := by
      refine ⟨⟨0, ?_⟩⟩
      rw [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    have hI : Fintype.card (Fin (Ideal.absNorm v.asIdeal)) = Ideal.absNorm v.asIdeal := Fintype.card_fin _
    exact UnramifiedWhittaker.mul_conj_apply_heckeGen_pow_mul_eq_of_shell_zero K v ψv ϖ hπ hgen b hI hψ0 hψ1
      _ _ (Θ.toRawCentral.a v) (Θ.toRawCentral.b v) (Θ.toRawCentral.a v) (Θ.toRawCentral.b v)
      hNw hNw hKw hKw hTw hTw hZw hZw g hg
  have hrawb : ∀ v : HeightOneSpectrum (𝓞 K), Θ.toRawCentral.b v = Θ.b v / ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) := by
    intro v
    rw [HeckeEigensystem.toRawCentral_b, div_eq_inv_mul]
    rfl
  have hrawa : ∀ v : HeightOneSpectrum (𝓞 K), Θ.toRawCentral.a v = Θ.a v := fun v => rfl
  have hPexp := fun (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) (g : AdelicGL2 (𝓞 K) K)
      (hg : Valued.v ((((Matrix.GeneralLinearGroup.det g : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).2 v) =
        (max (Valued.v (((g : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) 1 0).2 v))
             (Valued.v (((g : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) 1 1).2 v))) ^ 2) (m : ℕ) => by
    have h := (hUW v hv g hg).1 m
    rw [hrawa, hrawb] at h
    exact h
  have hPnegexp := fun (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) (g : AdelicGL2 (𝓞 K) K)
      (hg : Valued.v ((((Matrix.GeneralLinearGroup.det g : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).2 v) =
        (max (Valued.v (((g : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) 1 0).2 v))
             (Valued.v (((g : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) 1 1).2 v))) ^ 2) => (hUW v hv g hg).2
  have hposK : ∀ k : AdelicGL2 (𝓞 K) K, glFin (𝓞 K) K k ∈ finiteIntegralGL2 (𝓞 K) K →
      (∀ pl : InfinitePlace K, IsRowIsometry (archComponent K pl (glArch (𝓞 K) K k))) →
      0 ≤ (φ (1 / 2) k).re ∧ (φ (1 / 2) k).im = 0 := by
    intro k hk hka
    rw [hφhalf]
    rcases hφ₀val k hk hka with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  have hexK : ∃ k : AdelicGL2 (𝓞 K) K, glFin (𝓞 K) K k ∈ finiteIntegralGL2 (𝓞 K) K ∧
      (∀ pl : InfinitePlace K, IsRowIsometry (archComponent K pl (glArch (𝓞 K) K k))) ∧ φ (1 / 2) k ≠ 0 := by
    refine ⟨1, by rw [map_one]; exact Subgroup.one_mem _, fun pl => ?_, by rw [hφhalf, hφ₀one]; exact one_ne_zero⟩
    rw [map_one, map_one]
    exact isRowIsometry_one
  have hxKS : ∀ k ∈ maximalCompactAway K S, ∀ g : AdelicGL2 (𝓞 K) K, x (g * k) = x g :=
    AutomorphicForm.apply_mul_eq_of_isKfSmooth_of_forall_placeEmbed_of_mem_maximalCompactAway K S x hx1.2
      (fun v hv => (hconv v hv).1)
  have hφKS : ∀ s, ∀ k ∈ maximalCompactAway K S, ∀ g : AdelicGL2 (𝓞 K) K, φ s (g * k) = φ s g := fun s =>
    AutomorphicForm.apply_mul_eq_of_isKfSmooth_of_forall_placeEmbed_of_mem_maximalCompactAway K S (φ s) (hφf s)
      (fun v hv => hφsph s v hv)
  have hfin1 : ∀ k : AdelicGL2 (𝓞 K) K, glFin (𝓞 K) K k = 1 → glFin (𝓞 K) K k ∈ finiteIntegralGL2 (𝓞 K) K :=
    fun k hk => by rw [hk]; exact Subgroup.one_mem _
  have hφval : ∀ (s : ℂ) (k : AdelicGL2 (𝓞 K) K), glFin (𝓞 K) K k ∈ finiteIntegralGL2 (𝓞 K) K →
      (∀ pl : InfinitePlace K, IsRowIsometry (archComponent K pl (glArch (𝓞 K) K k))) → φ s k = 0 ∨ φ s k = 1 := by
    intro s k hk hka
    rw [hφflat s (1 / 2) k hk hka, hφhalf]
    exact hφ₀val k hk hka
  have hφone : ∀ (s : ℂ) (k : AdelicGL2 (𝓞 K) K), glFin (𝓞 K) K k = 1 →
      (∀ pl : InfinitePlace K, IsRowIsometry (archComponent K pl (glArch (𝓞 K) K k))) → φ s k = 1 := by
    intro s k hk hka
    rw [hφflat s (1 / 2) k (hfin1 k hk) hka, hφhalf, ← one_mul k, hφ₀arch 1 k hk hka, hφ₀one]
  have hφsupp : ∀ (s : ℂ) (k : AdelicGL2 (𝓞 K) K), glFin (𝓞 K) K k ∈ finiteIntegralGL2 (𝓞 K) K →
      (∀ pl : InfinitePlace K, IsRowIsometry (archComponent K pl (glArch (𝓞 K) K k))) →
      (∃ v ∈ S, ¬ Valued.v (((k : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) 1 0).2 v) ≤
          Valued.v (((k : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) 1 1).2 v) *
            ((Multiplicative.ofAdd (-(nS : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))) →
        φ s k = 0 := by
    intro s k hk hka hex
    rw [hφflat s (1 / 2) k hk hka, hφhalf]
    exact hφ₀supp k hex
  obtain ⟨aS, haS, -, hJan, hJpos⟩ :=
    AutomorphicForm.RankinSelberg.analyticOnNhd_sPartIntegral_and_pos_of_shell_surgery K hα
      cIW hcIW0 hcIWtop hIW S D hD hDF 1 2 one_pos one_lt_two Cctr hCctr0 hCctrtop hCctr
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂) ωR w hω
      (rightConv K R.toFun f) Θ.level hN hx₀lev hsmall hlarge t₀ ht₀ k₀ hk₀ hWpt κ hκdef aexp haexp_spec
      r y cs m hysupp (fun t g' hg' => by simpa only [hx₀κdef] using hWmult t g' hg') hμbox hboxvan
      x (fun g => by rw [hxsum g]) hxc hxG (fun z g => by rw [hωR_apply]; exact hxZ z g) hxKS
      nS hnS0 hxlow φ hφ hφjc hφhol hφKS hφval hφone hφsupp
  refine ⟨S, f', φ, w, 1, 2, d₁', d₂', aS, 𝓕, tset, hS_good, hf'T, hφ, hφK, hφf, hφjc, hφhol, hφsum, hφsph, hposK, hexK,
    one_pos, one_lt_two, h𝓕m, h𝓕s, h𝓕, hd₁', h𝓕covC, hxc, hx1.2, hx1.1.2, hxG, hxZ, hω', hx0, hxW,
    fun v hv => (hconv v hv).1, fun v hv => (hconv v hv).2, hκex, hPexp, hPnegexp, hdecay, hmaj, hPne, haS, hJan, hJpos⟩

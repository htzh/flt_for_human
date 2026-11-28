/-
The D2 zeta integral: meromorphic continuation and the functional equation.

For a Haar measure `ν` on the idèles, the additive Haar measure `μ` on the adèles normalized on the
box, a global additive character `ψ` whose archimedean component is the standard character, a
Schwartz–Bruhat function `f` and a continuous unitary idèle-class character `χ`, there is a function
`Z` meromorphic on `ℂ` such that

  `Z s = zetaIntegral ν f χ s` for `Re s > 1`,  and  `Z (1 - s) = zetaIntegral ν (𝓕 f) χ⁻¹ s` for `Re s > 1`

— the meromorphic continuation and functional equation of the D2 zeta integral, the analytic input of
the Weil explicit formula.

The pin's development is its `M4aD2Glue`/`M4aD2GlueC`/`M4aD2Skeleton` block: the exponential/log
dictionary on the positive reals (`expUnit`, `expHomeo`, `tauLog`), the theta sum
(`ThetaSum`, `thetaSum_eq_tsum_neZero`, `theta_inversion`), its inversion under `s ↦ 1 - s`, the
measure-theoretic skeleton (`nu1_*`, the fundamental domain, the split rectangle, `window_value_exp`),
the edge integration (`differentiable_edge_integral`), and the assembled body `skeleton_D2_body`.

Transcribed from the pin below (pinned `aa2d8b3`, 7,689 `S_` lines — of which the prelude lives in
`TateGlobal/ZetaIntegralPrelude.lean`; this module carries the skeleton and the headline).

## The rows

* `NumberField.TateGlobal.zetaIntegral_meromorphic_continuation_fe` — 7,689 pin `S_` lines.

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_NumberField_TateGlobal_zetaIntegral_meromorphic_continuation_fe.lean>

## Port deltas

The pin's `Fold_E6v20self` section is a generated-file fragment; its `p2m_open` / `p2m_reactivate`
scaffolding is dropped and its `open`s are the module's `open`s. The pin's namespaces are kept
verbatim (`M4aD2GlueC` for `theta_inversion_flip`, `M4aD2Skeleton` for the skeleton, `NumberField`
for the headline), so every pin proof line that names a declaration of the port resolves through
`open` rather than a rename.

* `:7078` `M4aD2Glue.measure_fd_lt_top_of_smul_cover` — the pin's `M4aD2Glue` copy of the
  fundamental-domain measure bound is the port's
  `NumberField.TateGlobal.FundamentalDomain.measure_fd_lt_top_of_smul_cover`
  (`TateGlobal/FundamentalDomain.lean:82`, same statement); reached by
  `open NumberField.TateGlobal.FundamentalDomain` and used **bare** (`measure_fd_lt_top_of_smul_cover`),
  not restated.
* `:5912` `ideleNorm_inv` — the pin's `M4aD2GlueC` copy is the port's
  `AutomorphicForm.SiegelCovering.ideleNorm_inv` (`SlabCovering.lean:346`, same statement); reached by
  `open AutomorphicForm.SiegelCovering`, not restated (order C1 declined to restate it, same reason).
* `:5204`/`:5213`/`:5236` `expUnit`, `coe_val_expUnit`, `continuous_expUnit` — the port's three
  declarations at `NumberField.TateGlobal.FundamentalDomain`; order C1 imported them without restating
  them, so they reach the skeleton through the same `open`. (There is no `M4aD2Glue` copy in the port,
  hence no ambiguous name.)
* `:6029`, `:6068`, `:6563`, `:6717` — `Set.mem_setOf_eq` → `Set.mem_ofPred_eq` in four `simp only` sets (the
  former is deprecated in this mathlib; a warning would break the module-silent gate). Proof-level.
* `:6547` `window_value_exp_upper` — two `push_cast; ring` pairs (`hpt` and the closing step) are
  written `ring_nf`: the pin's `ring` already falls back to its `ring_nf` branch there (it prints a
  `Try this` info in the pin itself), so this is the pin's own tactic, spelled directly. Proof-level.
  No `set_option maxHeartbeats` anywhere: the pin's skeleton carries none, and the whole file is silent
  at the 200 000 edit-loop cap.

spec-pin: Theorems/Thm_NumberField_TateGlobal_zetaIntegral_meromorphic_continuation_fe.lean
spec-pin: P2M/Sol/S_NumberField_TateGlobal_zetaIntegral_meromorphic_continuation_fe.lean
-/
import FLTForHuman.AutomorphicForm.Adelic.ArchKFinite
import FLTForHuman.AutomorphicForm.Adelic.Basic
import FLTForHuman.AutomorphicForm.Adelic.EtaFamily
import FLTForHuman.AutomorphicForm.Adelic.InducedSection
import FLTForHuman.AutomorphicForm.Adelic.LocalIntertwiningFinprod
import FLTForHuman.AutomorphicForm.Adelic.PolyDecay
import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
import FLTForHuman.AutomorphicForm.Adelic.Siegel.SlabCovering
import FLTForHuman.AutomorphicForm.Adelic.SmoothAutomorphicFn
import FLTForHuman.AutomorphicForm.Adelic.WeylIntertwining
import FLTForHuman.AutomorphicForm.Adelic.WhittakerCoefficient
import FLTForHuman.EisensteinGeneral.Factorization.ProductMeasure
import FLTForHuman.NumberTheory.AdelicBox
import FLTForHuman.NumberTheory.AdelicFourier.PoissonNormalized
import FLTForHuman.NumberTheory.AdelicFourier.SchwartzClosure
import FLTForHuman.NumberTheory.AdelicFourier.Space
import FLTForHuman.NumberTheory.AdelicFourier.Transform
import FLTForHuman.NumberTheory.AdelicLevel.Level
import FLTForHuman.NumberTheory.AdelicModulus
import FLTForHuman.NumberTheory.NumberField.MixedEmbedding
import FLTForHuman.NumberTheory.NumberField.TateGlobal
import FLTForHuman.NumberTheory.NumberField.TateGlobal.ArchNorm
import FLTForHuman.NumberTheory.NumberField.TateGlobal.Coordinates
import FLTForHuman.NumberTheory.NumberField.TateGlobal.Defs
import FLTForHuman.NumberTheory.NumberField.TateGlobal.FujisakiCompact
import FLTForHuman.NumberTheory.NumberField.TateGlobal.FundamentalDomain
import FLTForHuman.NumberTheory.NumberField.TateGlobal.Ideles
import FLTForHuman.NumberTheory.NumberField.TateGlobal.ZetaIntegralPrelude
import FLTForHuman.NumberTheory.RatIdele.ClassCharNorm
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.MeasureTheory.Integral.Pi

set_option autoImplicit false
-- The rows' statements bind `letI`/instances for the adelic measures; the allowance is the
-- same the port's Tate-global modules take.
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory AutomorphicForm AutomorphicForm.WindowedSiegel
open NumberField.InfinitePlace NumberField.AdelicHaar NumberField.AdelicFourier Filter Topology
-- The pin's `Fold_E6v20self` opens: `NumberField`/`TateGlobal` for the idèle norm and the zeta
-- integral, `M4aLocalCFT` for the `FujisakiC3`/`WeilDomain` sub-namespaces the skeleton prefixes.
open NumberField.TateGlobal
open M4aLocalCFT
open M4aLocalCFT.FujisakiC3
open M4aLocalCFT.WeilDomain
open AutomorphicForm.SiegelCovering
-- `expUnit`/`coe_val_expUnit`/`continuous_expUnit` and the fundamental-domain measure bound are the
-- port's (`NumberField.TateGlobal.FundamentalDomain`, same declarations); order C1 did not restate
-- them, so they come in through the open.
open NumberField.TateGlobal.FundamentalDomain
open scoped Classical NNReal ENNReal Pointwise nonZeroDivisors
open scoped NumberField.AdelicCountability

noncomputable section

namespace M4aD2GlueC

variable (F : Type) [Field F] [NumberField F]

section TI

variable [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
  (μ : Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure]

theorem theta_inversion_flip (hμ1 : μ (adelicBox F) = 1)
    {ψ : AddChar (AdeleRing (𝓞 F) F) ℂ} (hψ : IsGlobalAddChar F ψ)
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ schwartzBruhat F)
    (x : (AdeleRing (𝓞 F) F)ˣ)
    (hsum : Summable fun ξ : F => f (↑x⁻¹ * algebraMap F (AdeleRing (𝓞 F) F) ξ)) :
    ThetaSum F (fourierIntegral ψ μ f) x + fourierIntegral ψ μ f 0
      = ((ideleNorm F x : ℝ) : ℂ)⁻¹ * (ThetaSum F f x⁻¹ + f 0) := by
  have h1 := theta_inversion F μ hμ1 hψ hf x⁻¹ hsum
  rw [inv_inv] at h1
  have hinv : ((ideleNorm F x⁻¹ : ℝ) : ℂ) = ((ideleNorm F x : ℝ) : ℂ)⁻¹ := by
    rw [ideleNorm_inv]
    push_cast
    rfl
  rw [hinv, inv_inv] at h1
  have hnz2 : ((ideleNorm F x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ideleNorm_ne_zero F x
  rw [h1, ← mul_assoc, inv_mul_cancel₀ hnz2, one_mul]

end TI

end M4aD2GlueC

namespace M4aD2Skeleton

open M4aD2Glue M4aD2GlueC

noncomputable def symmHom (F : Type) [Field F] [NumberField F] :
    ↥(normOneIdeles F) × ℝ≥0ˣ →* (AdeleRing (𝓞 F) F)ˣ :=
  ((FujisakiC3.idelesSplit F).symm :
    ↥(normOneIdeles F) × ℝ≥0ˣ ≃* (AdeleRing (𝓞 F) F)ˣ).toMonoidHom

noncomputable def chiN (F : Type) [Field F] [NumberField F]
    (χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ) : ↥(normOneIdeles F) →* ℂˣ :=
  χ.comp ((symmHom F).comp (MonoidHom.inl _ _))

noncomputable def etaHom (F : Type) [Field F] [NumberField F]
    (χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ) : ℝ≥0ˣ →* ℂˣ :=
  χ.comp ((symmHom F).comp (MonoidHom.inr _ _))

theorem idelesSplit_symm_pair_one (F : Type) [Field F] [NumberField F]
    (m : ↥(normOneIdeles F)) :
    (FujisakiC3.idelesSplit F).symm (m, 1) = (↑m : (AdeleRing (𝓞 F) F)ˣ) := by
  show (FujisakiC3.idelesSplitAt _).symm (m, 1) = ↑m
  rw [FujisakiC3.idelesSplitAt_symm_apply, map_one, mul_one]

theorem chiN_apply (F : Type) [Field F] [NumberField F]
    (χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ) (m : ↥(normOneIdeles F)) :
    chiN F χ m = χ ↑m := by
  show χ ((FujisakiC3.idelesSplit F).symm (m, 1)) = χ ↑m
  rw [idelesSplit_symm_pair_one]

theorem chi_split_apply (F : Type) [Field F] [NumberField F]
    (χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ) (x : (AdeleRing (𝓞 F) F)ˣ) :
    ((χ x : ℂˣ) : ℂ)
      = ((chiN F χ ((FujisakiC3.idelesSplit F x).1) : ℂˣ) : ℂ)
        * ((etaHom F χ ((FujisakiC3.idelesSplit F x).2) : ℂˣ) : ℂ) := by
  have h1 : (FujisakiC3.idelesSplit F).symm ((FujisakiC3.idelesSplit F x).1, 1)
      * (FujisakiC3.idelesSplit F).symm (1, (FujisakiC3.idelesSplit F x).2) = x := by
    rw [← map_mul]
    have h2 : (((FujisakiC3.idelesSplit F x).1, (1 : ℝ≥0ˣ))
        * ((1 : ↥(normOneIdeles F)), (FujisakiC3.idelesSplit F x).2))
        = FujisakiC3.idelesSplit F x := by
      ext
      · exact mul_one _
      · exact one_mul _
    rw [h2]
    exact (FujisakiC3.idelesSplit F).symm_apply_apply x
  show ((χ x : ℂˣ) : ℂ)
      = ((χ ((FujisakiC3.idelesSplit F).symm ((FujisakiC3.idelesSplit F x).1, 1)) : ℂˣ) : ℂ)
        * ((χ ((FujisakiC3.idelesSplit F).symm (1, (FujisakiC3.idelesSplit F x).2)) : ℂˣ) : ℂ)
  rw [← Units.val_mul, ← map_mul, h1]

theorem snd_eq_ideleNormU (F : Type) [Field F] [NumberField F]
    (x : (AdeleRing (𝓞 F) F)ˣ) :
    (FujisakiC3.idelesSplit F x).2 = FujisakiC3.ideleNormU F x := by
  exact FujisakiC3.idelesSplit_apply_snd x

theorem continuous_etaHom_val (F : Type) [Field F] [NumberField F]
    {χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ} (hχc : Continuous ⇑χ) :
    Continuous fun t : ℝ≥0ˣ => ((etaHom F χ t : ℂˣ) : ℂ) := by
  have h1 : Continuous fun t : ℝ≥0ˣ => (FujisakiC3.idelesSplit F).symm (1, t) :=
    (FujisakiC3.idelesSplit F).symm.toHomeomorph.continuous.comp
      (continuous_const.prodMk continuous_id)
  have h2 : (fun t : ℝ≥0ˣ => ((etaHom F χ t : ℂˣ) : ℂ))
      = fun t : ℝ≥0ˣ => ((χ ((FujisakiC3.idelesSplit F).symm (1, t)) : ℂˣ) : ℂ) := rfl
  rw [h2]
  exact Units.continuous_val.comp (hχc.comp h1)

theorem etaHom_unitary (F : Type) [Field F] [NumberField F]
    {χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ} (hχu : IsUnitaryChar (𝓞 F) F χ) (t : ℝ≥0ˣ) :
    ‖((etaHom F χ t : ℂˣ) : ℂ)‖ = 1 := by
  show ‖((χ ((FujisakiC3.idelesSplit F).symm (1, t)) : ℂˣ) : ℂ)‖ = 1
  exact hχu _

theorem chi_mul_principal (F : Type) [Field F] [NumberField F]
    {χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ} (hχF : IsIdeleClassChar (𝓞 F) F χ)
    (a : ↥(M4aHerbrand.principalIdeles (𝓞 F) F)) (x : (AdeleRing (𝓞 F) F)ˣ) :
    χ (↑a * x) = χ x := by
  obtain ⟨u, hu⟩ := a.2
  rw [map_mul, ← hu]
  rw [hχF u, one_mul]

theorem ideleNorm_mul_principal (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    (a : ↥(M4aHerbrand.principalIdeles (𝓞 F) F)) (x : (AdeleRing (𝓞 F) F)ˣ) :
    ideleNorm F (↑a * x) = ideleNorm F x := by
  obtain ⟨u, hu⟩ := a.2
  have h1 : ideleNorm F (↑a : (AdeleRing (𝓞 F) F)ˣ) = 1 := by
    rw [← hu]
    unfold NumberField.TateGlobal.ideleNorm
    exact_mod_cast NumberField.AdeleRing.distribHaarChar_algebraMap F u
  rw [ideleNorm_mul, h1, one_mul]

noncomputable def domPlus (F : Type) [Field F] [NumberField F]
    (D1 : Set ↥(normOneIdeles F)) : Set (AdeleRing (𝓞 F) F)ˣ :=
  ⇑(FujisakiC3.idelesSplit F) ⁻¹' (D1 ×ˢ {t : ℝ≥0ˣ | 1 ≤ ((t : ℝ≥0) : ℝ)})

noncomputable def domMinus (F : Type) [Field F] [NumberField F]
    (D1 : Set ↥(normOneIdeles F)) : Set (AdeleRing (𝓞 F) F)ˣ :=
  ⇑(FujisakiC3.idelesSplit F) ⁻¹' (D1 ×ˢ {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) < 1})

theorem preimage_eq_domPlus_union_domMinus (F : Type) [Field F] [NumberField F]
    (D1 : Set ↥(normOneIdeles F)) :
    (fun x => (FujisakiC3.idelesSplit F x).1) ⁻¹' D1 = domPlus F D1 ∪ domMinus F D1 := by
  ext x
  simp only [domPlus, domMinus, Set.mem_preimage, Set.mem_union, Set.mem_prod,
    Set.mem_ofPred_eq]
  constructor
  · intro hx
    by_cases h : (1 : ℝ) ≤ (((FujisakiC3.idelesSplit F x).2 : ℝ≥0) : ℝ)
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, not_le.mp h⟩
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1

theorem measurableSet_slabGe : MeasurableSet {t : ℝ≥0ˣ | 1 ≤ ((t : ℝ≥0) : ℝ)} := by
  have hcoe : Continuous fun t : ℝ≥0ˣ => ((t : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp Units.isEmbedding_val₀.continuous
  exact measurableSet_le measurable_const hcoe.measurable

theorem measurableSet_slabLt : MeasurableSet {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) < 1} := by
  have hcoe : Continuous fun t : ℝ≥0ˣ => ((t : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp Units.isEmbedding_val₀.continuous
  exact measurableSet_lt hcoe.measurable measurable_const

theorem measurableSet_domPlus (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)ˣ] [BorelSpace (AdeleRing (𝓞 F) F)ˣ]
    {D1 : Set ↥(normOneIdeles F)} (hD1m : MeasurableSet D1) :
    MeasurableSet (domPlus F D1) := by
  have hsplitm : Measurable ⇑(FujisakiC3.idelesSplit F) :=
    (FujisakiC3.idelesSplit F).toHomeomorph.continuous.measurable
  exact hsplitm (hD1m.prod measurableSet_slabGe)

theorem measurableSet_domMinus (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)ˣ] [BorelSpace (AdeleRing (𝓞 F) F)ˣ]
    {D1 : Set ↥(normOneIdeles F)} (hD1m : MeasurableSet D1) :
    MeasurableSet (domMinus F D1) := by
  have hsplitm : Measurable ⇑(FujisakiC3.idelesSplit F) :=
    (FujisakiC3.idelesSplit F).toHomeomorph.continuous.measurable
  exact hsplitm (hD1m.prod measurableSet_slabLt)

theorem disjoint_domPlus_domMinus (F : Type) [Field F] [NumberField F]
    (D1 : Set ↥(normOneIdeles F)) :
    Disjoint (domPlus F D1) (domMinus F D1) := by
  rw [Set.disjoint_left]
  intro x hxp hxm
  simp only [domPlus, domMinus, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq] at hxp hxm
  exact absurd hxm.2 (not_lt.mpr hxp.2)

theorem exists_weilData (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)ˣ] [BorelSpace (AdeleRing (𝓞 F) F)ˣ]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    (ν : Measure (AdeleRing (𝓞 F) F)ˣ) [ν.IsHaarMeasure] :
    ∃ (ν1 : Measure ↥(normOneIdeles F)) (D1 : Set ↥(normOneIdeles F)),
      SigmaFinite ν1
      ∧ Measure.map (⇑(FujisakiC3.idelesSplit F)) ν = ν1.prod tauLog
      ∧ MeasurableSet D1
      ∧ IsFundamentalDomain
          ((M4aHerbrand.principalIdeles (𝓞 F) F).subgroupOf (normOneIdeles F)) D1 ν1
      ∧ IsFundamentalDomain (M4aHerbrand.principalIdeles (𝓞 F) F)
          ((fun x => (FujisakiC3.idelesSplit F x).1) ⁻¹' D1) ν := by
  obtain ⟨ν1, hσ1, hmap⟩ := WeilDomain.exists_map_idelesSplit_eq_prod F ν tauLog
  obtain ⟨D1, hD1m, hD1⟩ := WeilDomain.exists_isFundamentalDomain_normOne F ν1
  have hsplitm : Measurable ⇑(FujisakiC3.idelesSplit F) :=
    (FujisakiC3.idelesSplit F).toHomeomorph.continuous.measurable
  have hmapπ : ν.map (fun x => (FujisakiC3.idelesSplit F x).1) = (tauLog Set.univ) • ν1 := by
    have h1 : ν.map (fun x => (FujisakiC3.idelesSplit F x).1)
        = (ν.map (FujisakiC3.idelesSplit F)).map Prod.fst :=
      (Measure.map_map measurable_fst hsplitm).symm
    rw [h1, hmap, Measure.map_fst_prod]
  have hacπ : ν.map (fun x => (FujisakiC3.idelesSplit F x).1) ≪ ν1 := by
    rw [hmapπ]
    exact Measure.AbsolutelyContinuous.mk fun A _ hA => by simp [hA]
  refine ⟨ν1, D1, hσ1, hmap, hD1m, hD1, ?_⟩
  exact WeilDomain.isFundamentalDomain_preimage_fst_idelesSplit F ν (hD1.mono hacπ)

theorem zetaIntegral_eq_setIntegral_theta (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)ˣ] [BorelSpace (AdeleRing (𝓞 F) F)ˣ]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    (ν : Measure (AdeleRing (𝓞 F) F)ˣ) [ν.IsHaarMeasure]
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ schwartzBruhat F)
    {χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ} (hχc : Continuous ⇑χ)
    (hχu : IsUnitaryChar (𝓞 F) F χ) (hχF : IsIdeleClassChar (𝓞 F) F χ)
    {D1 : Set ↥(normOneIdeles F)} (hD1m : MeasurableSet D1)
    (hD : IsFundamentalDomain (M4aHerbrand.principalIdeles (𝓞 F) F)
      ((fun x => (FujisakiC3.idelesSplit F x).1) ⁻¹' D1) ν)
    (s : ℂ) (hs : 1 < s.re) :
    TateGlobal.zetaIntegral ν f χ s
      = ∫ x in (fun x => (FujisakiC3.idelesSplit F x).1) ⁻¹' D1,
          M4aD2GlueC.ThetaSum F f x
            * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) ∂ν := by
  have hFsInt : Integrable (fun x : (AdeleRing (𝓞 F) F)ˣ =>
      f ↑x * ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) ν :=
    NumberField.TateGlobal.integrable_zetaIntegrand F ν hf hχc hχu hs
  have hDm : MeasurableSet ((fun x => (FujisakiC3.idelesSplit F x).1) ⁻¹' D1) := by
    rw [preimage_eq_domPlus_union_domMinus F D1]
    exact (measurableSet_domPlus F hD1m).union (measurableSet_domMinus F hD1m)
  have h0 : TateGlobal.zetaIntegral ν f χ s
      = ∫ x, (f ↑x * ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) ∂ν := by
    rfl
  rw [h0, M4aD2Glue.integral_eq_setIntegral_tsum_smul hD hFsInt]
  refine MeasureTheory.setIntegral_congr_fun hDm fun x _ => ?_
  have hterm : ∀ a : ↥(M4aHerbrand.principalIdeles (𝓞 F) F),
      f ↑(a • x) * ((χ (a • x) : ℂˣ) : ℂ) * ((ideleNorm F (a • x) : ℝ) : ℂ) ^ s
        = f ↑(x * ↑a) * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) := by
    intro a
    rw [show a • x = ↑a * x from rfl, chi_mul_principal F hχF a x,
      ideleNorm_mul_principal F a x,
      show (↑a : (AdeleRing (𝓞 F) F)ˣ) * x = x * ↑a from mul_comm _ _, mul_assoc]
  rw [tsum_congr hterm, tsum_mul_right]
  rfl

theorem tsum_translate_eq_theta_mul (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    {χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ} (hχF : IsIdeleClassChar (𝓞 F) F χ)
    (f : AdeleRing (𝓞 F) F → ℂ) (s : ℂ) (x : (AdeleRing (𝓞 F) F)ˣ) :
    (∑' a : ↥(M4aHerbrand.principalIdeles (𝓞 F) F),
        f ↑(a • x) * ((χ (a • x) : ℂˣ) : ℂ) * ((ideleNorm F (a • x) : ℝ) : ℂ) ^ s)
      = M4aD2GlueC.ThetaSum F f x
          * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) := by
  have hterm : ∀ a : ↥(M4aHerbrand.principalIdeles (𝓞 F) F),
      f ↑(a • x) * ((χ (a • x) : ℂˣ) : ℂ) * ((ideleNorm F (a • x) : ℝ) : ℂ) ^ s
        = f ↑(x * ↑a) * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) := by
    intro a
    rw [show a • x = ↑a * x from rfl, chi_mul_principal F hχF a x,
      ideleNorm_mul_principal F a x,
      show (↑a : (AdeleRing (𝓞 F) F)ˣ) * x = x * ↑a from mul_comm _ _, mul_assoc]
  rw [tsum_congr hterm, tsum_mul_right]
  rfl

theorem integrableOn_tsum_translate (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)ˣ] [BorelSpace (AdeleRing (𝓞 F) F)ˣ]
    (ν : Measure (AdeleRing (𝓞 F) F)ˣ) [ν.IsHaarMeasure]
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ schwartzBruhat F)
    {χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ} (hχc : Continuous ⇑χ)
    (hχu : IsUnitaryChar (𝓞 F) F χ)
    {D : Set (AdeleRing (𝓞 F) F)ˣ}
    (hD : IsFundamentalDomain (M4aHerbrand.principalIdeles (𝓞 F) F) D ν)
    (s : ℂ) (hs : 1 < s.re) :
    IntegrableOn
      (fun x : (AdeleRing (𝓞 F) F)ˣ => ∑' a : ↥(M4aHerbrand.principalIdeles (𝓞 F) F),
        (f ↑(a • x) * ((χ (a • x) : ℂˣ) : ℂ) * ((ideleNorm F (a • x) : ℝ) : ℂ) ^ s))
      D ν := by
  have hFsInt : Integrable (fun x : (AdeleRing (𝓞 F) F)ˣ =>
      f ↑x * ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) ν :=
    NumberField.TateGlobal.integrable_zetaIntegrand F ν hf hχc hχu hs
  constructor
  · exact MeasureTheory.AEStronglyMeasurable.tsum fun a =>
      hFsInt.aestronglyMeasurable.comp_quasiMeasurePreserving (qmp_smul_restrict a D)
  · have hb : (∫⁻ x in D, ‖∑' a : ↥(M4aHerbrand.principalIdeles (𝓞 F) F),
          (f ↑(a • x) * ((χ (a • x) : ℂˣ) : ℂ)
            * ((ideleNorm F (a • x) : ℝ) : ℂ) ^ s)‖ₑ ∂ν)
        ≤ ∫⁻ x in D, ∑' a : ↥(M4aHerbrand.principalIdeles (𝓞 F) F),
            ‖f ↑(a • x) * ((χ (a • x) : ℂˣ) : ℂ)
              * ((ideleNorm F (a • x) : ℝ) : ℂ) ^ s‖ₑ ∂ν :=
      MeasureTheory.lintegral_mono fun x => enorm_tsum_le_tsum_enorm
    have heq : (∫⁻ x in D, ∑' a : ↥(M4aHerbrand.principalIdeles (𝓞 F) F),
          ‖f ↑(a • x) * ((χ (a • x) : ℂˣ) : ℂ)
            * ((ideleNorm F (a • x) : ℝ) : ℂ) ^ s‖ₑ ∂ν)
        = ∫⁻ x, ‖f ↑x * ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s‖ₑ ∂ν :=
      M4aD2Glue.lintegral_restrict_tsum_smul hD hFsInt.aestronglyMeasurable.enorm
    exact lt_of_le_of_lt (hb.trans_eq heq) hFsInt.2

theorem exists_isCompact_smul_cover' (F : Type) [Field F] [NumberField F] :
    ∃ K : Set ↥(normOneIdeles F), IsCompact K ∧
      ∀ x : ↥(normOneIdeles F),
        ∃ p : ↥((M4aHerbrand.principalIdeles (𝓞 F) F).subgroupOf (normOneIdeles F)),
          x ∈ p • K := by
  obtain ⟨K, hKc, hKcov⟩ := M4aLocalCFT.WeilDomain.exists_isCompact_smul_cover (F := F)
  refine ⟨K, hKc, fun x => ?_⟩
  obtain ⟨p, hp, hpx⟩ := hKcov x
  refine ⟨(⟨p, hp⟩ : ↥((M4aHerbrand.principalIdeles (𝓞 F) F).subgroupOf (normOneIdeles F)))⁻¹, ?_⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  simpa using hpx

theorem nu1_isMulLeftInvariant (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)ˣ] [BorelSpace (AdeleRing (𝓞 F) F)ˣ]
    (ν : Measure (AdeleRing (𝓞 F) F)ˣ) [ν.IsHaarMeasure]
    (ν1 : Measure ↥(normOneIdeles F)) [SigmaFinite ν1]
    (hmap : Measure.map (⇑(FujisakiC3.idelesSplit F)) ν = ν1.prod tauLog) :
    ν1.IsMulLeftInvariant := by
  constructor
  intro g
  have htau : tauLog ≠ 0 := by
    intro h0
    have h1 : (0 : ℝ≥0∞) < tauLog Set.univ :=
      IsOpen.measure_pos tauLog isOpen_univ ⟨1, trivial⟩
    rw [h0] at h1
    simp at h1
  refine M4aD2Glue.map_mul_left_of_prod_translate ν1 tauLog htau g ?_
  have hsplitm : Measurable ⇑(FujisakiC3.idelesSplit F) :=
    (FujisakiC3.idelesSplit F).toHomeomorph.continuous.measurable
  have hmeasg : Measurable fun p : ↥(normOneIdeles F) × ℝ≥0ˣ => (g * p.1, p.2) :=
    ((measurable_const_mul g).comp measurable_fst).prodMk measurable_snd
  have hmul : Measurable fun x : (AdeleRing (𝓞 F) F)ˣ =>
      (FujisakiC3.idelesSplit F).symm (g, 1) * x := measurable_const_mul _
  have hcomp : (fun p : ↥(normOneIdeles F) × ℝ≥0ˣ => (g * p.1, p.2))
        ∘ ⇑(FujisakiC3.idelesSplit F)
      = ⇑(FujisakiC3.idelesSplit F)
        ∘ fun x => (FujisakiC3.idelesSplit F).symm (g, 1) * x := by
    funext x
    show (g * (FujisakiC3.idelesSplit F x).1, (FujisakiC3.idelesSplit F x).2)
      = FujisakiC3.idelesSplit F ((FujisakiC3.idelesSplit F).symm (g, 1) * x)
    rw [map_mul]
    have h2 : FujisakiC3.idelesSplit F ((FujisakiC3.idelesSplit F).symm (g, 1))
        = ((g, 1) : ↥(normOneIdeles F) × ℝ≥0ˣ) := by
      exact (FujisakiC3.idelesSplit F).apply_symm_apply (g, 1)
    rw [h2]
    exact Prod.ext rfl (one_mul _).symm
  calc Measure.map (fun p : ↥(normOneIdeles F) × ℝ≥0ˣ => (g * p.1, p.2)) (ν1.prod tauLog)
      = Measure.map (fun p : ↥(normOneIdeles F) × ℝ≥0ˣ => (g * p.1, p.2))
          (Measure.map (⇑(FujisakiC3.idelesSplit F)) ν) := by rw [hmap]
    _ = Measure.map ((fun p : ↥(normOneIdeles F) × ℝ≥0ˣ => (g * p.1, p.2))
          ∘ ⇑(FujisakiC3.idelesSplit F)) ν := Measure.map_map hmeasg hsplitm
    _ = Measure.map (⇑(FujisakiC3.idelesSplit F)
          ∘ fun x => (FujisakiC3.idelesSplit F).symm (g, 1) * x) ν := by rw [hcomp]
    _ = Measure.map (⇑(FujisakiC3.idelesSplit F))
          (Measure.map (fun x => (FujisakiC3.idelesSplit F).symm (g, 1) * x) ν) :=
        (Measure.map_map hsplitm hmul).symm
    _ = Measure.map (⇑(FujisakiC3.idelesSplit F)) ν := by
        rw [MeasureTheory.map_mul_left_eq_self]
    _ = ν1.prod tauLog := hmap

theorem nu1_isFiniteMeasureOnCompacts (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)ˣ] [BorelSpace (AdeleRing (𝓞 F) F)ˣ]
    (ν : Measure (AdeleRing (𝓞 F) F)ˣ) [ν.IsHaarMeasure]
    (ν1 : Measure ↥(normOneIdeles F)) [SigmaFinite ν1]
    (hmap : Measure.map (⇑(FujisakiC3.idelesSplit F)) ν = ν1.prod tauLog) :
    MeasureTheory.IsFiniteMeasureOnCompacts ν1 := by
  constructor
  intro K hK
  have hsplitm : Measurable ⇑(FujisakiC3.idelesSplit F) :=
    (FujisakiC3.idelesSplit F).toHomeomorph.continuous.measurable
  have hIc : IsCompact (expUnit '' Set.Icc (0 : ℝ) 1) := isCompact_Icc.image continuous_expUnit
  have hIm : MeasurableSet (expUnit '' Set.Icc (0 : ℝ) 1) := hIc.isClosed.measurableSet
  have hτ1 : tauLog (expUnit '' Set.Icc (0 : ℝ) 1) = 1 := by
    rw [tauLog_apply hIm, Set.preimage_image_eq _ injective_expUnit]
    simp [Real.volume_Icc]
  have h1 : (ν1.prod tauLog) (K ×ˢ (expUnit '' Set.Icc (0 : ℝ) 1))
      = ν1 K * tauLog (expUnit '' Set.Icc (0 : ℝ) 1) := MeasureTheory.Measure.prod_prod _ _
  have h2 : (ν1.prod tauLog) (K ×ˢ (expUnit '' Set.Icc (0 : ℝ) 1))
      = ν (⇑(FujisakiC3.idelesSplit F) ⁻¹' (K ×ˢ (expUnit '' Set.Icc (0 : ℝ) 1))) := by
    rw [← hmap, MeasureTheory.Measure.map_apply hsplitm (hK.measurableSet.prod hIm)]
  have h3 : IsCompact (⇑(FujisakiC3.idelesSplit F) ⁻¹' (K ×ˢ (expUnit '' Set.Icc (0 : ℝ) 1))) :=
    (FujisakiC3.idelesSplit F).toHomeomorph.isCompact_preimage.mpr (hK.prod hIc)
  have h4 : ν (⇑(FujisakiC3.idelesSplit F) ⁻¹' (K ×ˢ (expUnit '' Set.Icc (0 : ℝ) 1))) < ⊤ :=
    h3.measure_lt_top
  calc ν1 K = ν1 K * tauLog (expUnit '' Set.Icc (0 : ℝ) 1) := by rw [hτ1, mul_one]
    _ = (ν1.prod tauLog) (K ×ˢ (expUnit '' Set.Icc (0 : ℝ) 1)) := h1.symm
    _ = ν (⇑(FujisakiC3.idelesSplit F) ⁻¹' (K ×ˢ (expUnit '' Set.Icc (0 : ℝ) 1))) := h2
    _ < ⊤ := h4

theorem setIntegral_domMinus_eq_mul (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)ˣ] [BorelSpace (AdeleRing (𝓞 F) F)ˣ]
    (ν : Measure (AdeleRing (𝓞 F) F)ˣ)
    (ν1 : Measure ↥(normOneIdeles F)) [SigmaFinite ν1]
    (hmap : Measure.map (⇑(FujisakiC3.idelesSplit F)) ν = ν1.prod tauLog)
    {χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ} (hχc : Continuous ⇑χ)
    {D1 : Set ↥(normOneIdeles F)} (hD1m : MeasurableSet D1)
    (w : ℂ) :
    ∫ x in domMinus F D1, ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ w ∂ν
      = (∫ m in D1, ((chiN F χ m : ℂˣ) : ℂ) ∂ν1)
        * ∫ t in {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) < 1},
            ((etaHom F χ t : ℂˣ) : ℂ) * ((((t : ℝ≥0) : ℝ) : ℂ)) ^ w ∂tauLog := by
  have hsplitm : Measurable ⇑(FujisakiC3.idelesSplit F) :=
    (FujisakiC3.idelesSplit F).toHomeomorph.continuous.measurable
  set G : ↥(normOneIdeles F) × ℝ≥0ˣ → ℂ := fun p =>
    ((chiN F χ p.1 : ℂˣ) : ℂ) * (((etaHom F χ p.2 : ℂˣ) : ℂ) * ((((p.2 : ℝ≥0) : ℝ) : ℂ)) ^ w)
    with hGdef
  have hGc : Continuous G := by
    have hc1 : Continuous fun p : ↥(normOneIdeles F) × ℝ≥0ˣ => ((chiN F χ p.1 : ℂˣ) : ℂ) := by
      have : Continuous fun m : ↥(normOneIdeles F) => ((chiN F χ m : ℂˣ) : ℂ) := by
        have h1 : Continuous fun m : ↥(normOneIdeles F) =>
            (FujisakiC3.idelesSplit F).symm (m, 1) :=
          (FujisakiC3.idelesSplit F).symm.toHomeomorph.continuous.comp
            (continuous_id.prodMk continuous_const)
        exact Units.continuous_val.comp (hχc.comp h1)
      exact this.comp continuous_fst
    have hc2 : Continuous fun p : ↥(normOneIdeles F) × ℝ≥0ˣ => ((etaHom F χ p.2 : ℂˣ) : ℂ) :=
      (continuous_etaHom_val F hχc).comp continuous_snd
    have hc3 : Continuous fun p : ↥(normOneIdeles F) × ℝ≥0ˣ => ((((p.2 : ℝ≥0) : ℝ) : ℂ)) ^ w := by
      have hbase : Continuous fun p : ↥(normOneIdeles F) × ℝ≥0ˣ => ((((p.2 : ℝ≥0) : ℝ)) : ℂ) :=
        Complex.continuous_ofReal.comp
          ((NNReal.continuous_coe.comp Units.isEmbedding_val₀.continuous).comp continuous_snd)
      refine hbase.cpow continuous_const fun p => ?_
      left
      show (0 : ℝ) < _
      exact_mod_cast pos_val_units p.2
    exact hc1.mul (hc2.mul hc3)
  have hfactor : ∀ x : (AdeleRing (𝓞 F) F)ˣ,
      ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ w = G (FujisakiC3.idelesSplit F x) := by
    intro x
    have hn : ideleNorm F x = (((FujisakiC3.idelesSplit F x).2 : ℝ≥0) : ℝ) := by
      rw [snd_eq_ideleNormU F x]
      exact (FujisakiC3.coe_val_ideleNormU x).symm
    rw [hGdef]
    show ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ w
      = ((chiN F χ ((FujisakiC3.idelesSplit F x).1) : ℂˣ) : ℂ)
        * (((etaHom F χ ((FujisakiC3.idelesSplit F x).2) : ℂˣ) : ℂ)
          * (((((FujisakiC3.idelesSplit F x).2 : ℝ≥0) : ℝ) : ℂ)) ^ w)
    rw [chi_split_apply F χ x, hn]
    ring
  have hstep1 : ∫ x in domMinus F D1, ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ w ∂ν
      = ∫ x in domMinus F D1, G (FujisakiC3.idelesSplit F x) ∂ν :=
    MeasureTheory.setIntegral_congr_fun (measurableSet_domMinus F hD1m)
      fun x _ => hfactor x
  have hstep2 : ∫ x in domMinus F D1, G (FujisakiC3.idelesSplit F x) ∂ν
      = ∫ p in D1 ×ˢ {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) < 1}, G p ∂(ν1.prod tauLog) := by
    rw [← hmap]
    exact (MeasureTheory.setIntegral_map (hD1m.prod measurableSet_slabLt)
      (hGc.aestronglyMeasurable) hsplitm.aemeasurable).symm
  have hstep3 : ∫ p in D1 ×ˢ {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) < 1}, G p ∂(ν1.prod tauLog)
      = (∫ m in D1, ((chiN F χ m : ℂˣ) : ℂ) ∂ν1)
        * ∫ t in {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) < 1},
            ((etaHom F χ t : ℂˣ) : ℂ) * ((((t : ℝ≥0) : ℝ) : ℂ)) ^ w ∂tauLog := by
    rw [hGdef]
    rw [show ((ν1.prod tauLog).restrict (D1 ×ˢ {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) < 1}))
        = (ν1.restrict D1).prod (tauLog.restrict {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) < 1}) from
      (MeasureTheory.Measure.prod_restrict D1 {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) < 1}).symm]
    exact MeasureTheory.integral_prod_mul (f := fun m => ((chiN F χ m : ℂˣ) : ℂ))
      (g := fun t => ((etaHom F χ t : ℂˣ) : ℂ) * ((((t : ℝ≥0) : ℝ) : ℂ)) ^ w)
  rw [hstep1, hstep2, hstep3]

theorem window_value_exp (θ : ℝ) {w : ℂ} (hw : 0 < w.re) :
    ∫ t in {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) < 1},
        Complex.exp ((θ : ℂ) * Complex.I * Real.log ((t : ℝ≥0) : ℝ))
          * ((((t : ℝ≥0) : ℝ) : ℂ)) ^ w ∂tauLog
      = 1 / (w + (θ : ℂ) * Complex.I) := by
  have hmerge : ∀ t : ℝ≥0ˣ,
      Complex.exp ((θ : ℂ) * Complex.I * Real.log ((t : ℝ≥0) : ℝ))
          * ((((t : ℝ≥0) : ℝ) : ℂ)) ^ w
        = Complex.exp ((w + (θ : ℂ) * Complex.I) * Real.log ((t : ℝ≥0) : ℝ)) := by
    intro t
    rw [ofReal_cpow_eq_exp (pos_val_units t) w, ← Complex.exp_add]
    congr 1
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_slabLt fun t _ => hmerge t]
  have hre : 0 < (w + (θ : ℂ) * Complex.I).re := by
    simpa using hw
  exact tauLog_window_integral hre

theorem zetaIntegral_eq_setIntegral_theta' (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)ˣ] [BorelSpace (AdeleRing (𝓞 F) F)ˣ]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    (ν : Measure (AdeleRing (𝓞 F) F)ˣ) [ν.IsHaarMeasure]
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ schwartzBruhat F)
    {χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ} (hχc : Continuous ⇑χ)
    (hχu : IsUnitaryChar (𝓞 F) F χ) (hχF : IsIdeleClassChar (𝓞 F) F χ)
    {D' : Set (AdeleRing (𝓞 F) F)ˣ} (hD'm : MeasurableSet D')
    (hD' : IsFundamentalDomain (M4aHerbrand.principalIdeles (𝓞 F) F) D' ν)
    (s : ℂ) (hs : 1 < s.re) :
    TateGlobal.zetaIntegral ν f χ s
      = ∫ x in D', M4aD2GlueC.ThetaSum F f x
          * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) ∂ν := by
  have hFsInt : Integrable (fun x : (AdeleRing (𝓞 F) F)ˣ =>
      f ↑x * ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) ν :=
    NumberField.TateGlobal.integrable_zetaIntegrand F ν hf hχc hχu hs
  have h0 : TateGlobal.zetaIntegral ν f χ s
      = ∫ x, (f ↑x * ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) ∂ν := by
    rfl
  rw [h0, M4aD2Glue.integral_eq_setIntegral_tsum_smul hD' hFsInt]
  refine MeasureTheory.setIntegral_congr_fun hD'm fun x _ => ?_
  have hterm : ∀ a : ↥(M4aHerbrand.principalIdeles (𝓞 F) F),
      f ↑(a • x) * ((χ (a • x) : ℂˣ) : ℂ) * ((ideleNorm F (a • x) : ℝ) : ℂ) ^ s
        = f ↑(x * ↑a) * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) := by
    intro a
    rw [show a • x = ↑a * x from rfl, chi_mul_principal F hχF a x,
      ideleNorm_mul_principal F a x,
      show (↑a : (AdeleRing (𝓞 F) F)ˣ) * x = x * ↑a from mul_comm _ _, mul_assoc]
  rw [tsum_congr hterm, tsum_mul_right]
  rfl

theorem setIntegral_split_rect_eq_mul (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)ˣ] [BorelSpace (AdeleRing (𝓞 F) F)ˣ]
    (ν : Measure (AdeleRing (𝓞 F) F)ˣ) [ν.IsHaarMeasure]
    (ν1 : Measure ↥(normOneIdeles F)) [SigmaFinite ν1]
    (hmap : Measure.map (⇑(FujisakiC3.idelesSplit F)) ν = ν1.prod tauLog)
    {χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ} (hχc : Continuous ⇑χ)
    {D' : Set ↥(normOneIdeles F)} (hD'm : MeasurableSet D')
    {T' : Set ℝ≥0ˣ} (hT'm : MeasurableSet T') (w : ℂ) :
    ∫ x in ⇑(FujisakiC3.idelesSplit F) ⁻¹' (D' ×ˢ T'),
        ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ w ∂ν
      = (∫ m in D', ((chiN F χ m : ℂˣ) : ℂ) ∂ν1)
        * ∫ t in T', ((etaHom F χ t : ℂˣ) : ℂ) * ((((t : ℝ≥0) : ℝ) : ℂ)) ^ w ∂tauLog := by
  have hsplitm : Measurable ⇑(FujisakiC3.idelesSplit F) :=
    (FujisakiC3.idelesSplit F).toHomeomorph.continuous.measurable
  set G : ↥(normOneIdeles F) × ℝ≥0ˣ → ℂ := fun p =>
    ((chiN F χ p.1 : ℂˣ) : ℂ) * (((etaHom F χ p.2 : ℂˣ) : ℂ) * ((((p.2 : ℝ≥0) : ℝ) : ℂ)) ^ w)
    with hGdef
  have hGc : Continuous G := by
    have hc1 : Continuous fun p : ↥(normOneIdeles F) × ℝ≥0ˣ => ((chiN F χ p.1 : ℂˣ) : ℂ) := by
      have h1 : Continuous fun m : ↥(normOneIdeles F) =>
          (FujisakiC3.idelesSplit F).symm (m, 1) :=
        (FujisakiC3.idelesSplit F).symm.toHomeomorph.continuous.comp
          (continuous_id.prodMk continuous_const)
      exact (Units.continuous_val.comp (hχc.comp h1)).comp continuous_fst
    have hc2 : Continuous fun p : ↥(normOneIdeles F) × ℝ≥0ˣ => ((etaHom F χ p.2 : ℂˣ) : ℂ) :=
      (continuous_etaHom_val F hχc).comp continuous_snd
    have hc3 : Continuous fun p : ↥(normOneIdeles F) × ℝ≥0ˣ =>
        ((((p.2 : ℝ≥0) : ℝ) : ℂ)) ^ w := by
      have hbase : Continuous fun p : ↥(normOneIdeles F) × ℝ≥0ˣ => ((((p.2 : ℝ≥0) : ℝ)) : ℂ) :=
        Complex.continuous_ofReal.comp
          ((NNReal.continuous_coe.comp Units.isEmbedding_val₀.continuous).comp continuous_snd)
      refine hbase.cpow continuous_const fun p => ?_
      left
      show (0 : ℝ) < _
      exact_mod_cast pos_val_units p.2
    exact hc1.mul (hc2.mul hc3)
  have hfactor : ∀ x : (AdeleRing (𝓞 F) F)ˣ,
      ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ w = G (FujisakiC3.idelesSplit F x) := by
    intro x
    have hn : ideleNorm F x = (((FujisakiC3.idelesSplit F x).2 : ℝ≥0) : ℝ) := by
      rw [snd_eq_ideleNormU F x]
      exact (FujisakiC3.coe_val_ideleNormU x).symm
    rw [hGdef]
    show ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ w
      = ((chiN F χ ((FujisakiC3.idelesSplit F x).1) : ℂˣ) : ℂ)
        * (((etaHom F χ ((FujisakiC3.idelesSplit F x).2) : ℂˣ) : ℂ)
          * (((((FujisakiC3.idelesSplit F x).2 : ℝ≥0) : ℝ) : ℂ)) ^ w)
    rw [chi_split_apply F χ x, hn]
    ring
  have hstep1 : ∫ x in ⇑(FujisakiC3.idelesSplit F) ⁻¹' (D' ×ˢ T'),
      ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ w ∂ν
      = ∫ x in ⇑(FujisakiC3.idelesSplit F) ⁻¹' (D' ×ˢ T'),
          G (FujisakiC3.idelesSplit F x) ∂ν :=
    MeasureTheory.setIntegral_congr_fun (hsplitm (hD'm.prod hT'm)) fun x _ => hfactor x
  have hstep2 : ∫ x in ⇑(FujisakiC3.idelesSplit F) ⁻¹' (D' ×ˢ T'),
      G (FujisakiC3.idelesSplit F x) ∂ν
      = ∫ p in D' ×ˢ T', G p ∂(ν1.prod tauLog) := by
    rw [← hmap]
    exact (MeasureTheory.setIntegral_map (hD'm.prod hT'm)
      (hGc.aestronglyMeasurable) hsplitm.aemeasurable).symm
  have hstep3 : ∫ p in D' ×ˢ T', G p ∂(ν1.prod tauLog)
      = (∫ m in D', ((chiN F χ m : ℂˣ) : ℂ) ∂ν1)
        * ∫ t in T', ((etaHom F χ t : ℂˣ) : ℂ) * ((((t : ℝ≥0) : ℝ) : ℂ)) ^ w ∂tauLog := by
    rw [hGdef]
    rw [show ((ν1.prod tauLog).restrict (D' ×ˢ T'))
        = (ν1.restrict D').prod (tauLog.restrict T') from
      (MeasureTheory.Measure.prod_restrict D' T').symm]
    exact MeasureTheory.integral_prod_mul (f := fun m => ((chiN F χ m : ℂˣ) : ℂ))
      (g := fun t => ((etaHom F χ t : ℂˣ) : ℂ) * ((((t : ℝ≥0) : ℝ) : ℂ)) ^ w)
  rw [hstep1, hstep2, hstep3]

theorem integrableOn_split_rect_char_cpow (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)ˣ] [BorelSpace (AdeleRing (𝓞 F) F)ˣ]
    (ν : Measure (AdeleRing (𝓞 F) F)ˣ) [ν.IsHaarMeasure]
    (ν1 : Measure ↥(normOneIdeles F)) [SigmaFinite ν1]
    (hmap : Measure.map (⇑(FujisakiC3.idelesSplit F)) ν = ν1.prod tauLog)
    {χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ} (hχc : Continuous ⇑χ)
    (hχu : IsUnitaryChar (𝓞 F) F χ)
    {D' : Set ↥(normOneIdeles F)} (hD'm : MeasurableSet D') (hD'fin : ν1 D' < ⊤)
    {T' : Set ℝ≥0ˣ} (hT'm : MeasurableSet T') (w : ℂ)
    (hwin : Integrable (fun t : ℝ≥0ˣ =>
      ((etaHom F χ t : ℂˣ) : ℂ) * ((((t : ℝ≥0) : ℝ) : ℂ)) ^ w) (tauLog.restrict T')) :
    IntegrableOn (fun x => ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ w)
      (⇑(FujisakiC3.idelesSplit F) ⁻¹' (D' ×ˢ T')) ν := by
  have hsplitm : Measurable ⇑(FujisakiC3.idelesSplit F) :=
    (FujisakiC3.idelesSplit F).toHomeomorph.continuous.measurable
  set G : ↥(normOneIdeles F) × ℝ≥0ˣ → ℂ := fun p =>
    ((chiN F χ p.1 : ℂˣ) : ℂ) * (((etaHom F χ p.2 : ℂˣ) : ℂ) * ((((p.2 : ℝ≥0) : ℝ) : ℂ)) ^ w)
    with hGdef
  haveI hfinD' : MeasureTheory.IsFiniteMeasure (ν1.restrict D') :=
    ⟨by rwa [MeasureTheory.Measure.restrict_apply_univ]⟩
  have hG1 : Integrable (fun m : ↥(normOneIdeles F) => ((chiN F χ m : ℂˣ) : ℂ))
      (ν1.restrict D') := by
    have hc : Continuous fun m : ↥(normOneIdeles F) => ((chiN F χ m : ℂˣ) : ℂ) := by
      have h1 : Continuous fun m : ↥(normOneIdeles F) =>
          (FujisakiC3.idelesSplit F).symm (m, 1) :=
        (FujisakiC3.idelesSplit F).symm.toHomeomorph.continuous.comp
          (continuous_id.prodMk continuous_const)
      exact Units.continuous_val.comp (hχc.comp h1)
    refine MeasureTheory.Integrable.mono' (g := fun _ => (1 : ℝ))
      (MeasureTheory.integrable_const (1 : ℝ)) hc.aestronglyMeasurable ?_
    filter_upwards with m
    show ‖((chiN F χ m : ℂˣ) : ℂ)‖ ≤ 1
    exact le_of_eq (hχu _)
  have hGrect : Integrable G ((ν1.restrict D').prod (tauLog.restrict T')) := by
    rw [hGdef]
    exact MeasureTheory.Integrable.mul_prod hG1 hwin
  have hGrect2 : Integrable G
      ((ν1.prod tauLog).restrict (D' ×ˢ T')) := by
    rwa [MeasureTheory.Measure.prod_restrict] at hGrect
  have hGc2 : AEStronglyMeasurable G
      ((ν1.prod tauLog).restrict (D' ×ˢ T')) :=
    hGrect2.aestronglyMeasurable
  have hrm : (ν1.prod tauLog).restrict (D' ×ˢ T')
      = Measure.map (⇑(FujisakiC3.idelesSplit F))
          (ν.restrict (⇑(FujisakiC3.idelesSplit F) ⁻¹' (D' ×ˢ T'))) := by
    rw [← hmap]
    exact MeasureTheory.Measure.restrict_map hsplitm (hD'm.prod hT'm)
  have hcomp : Integrable (G ∘ ⇑(FujisakiC3.idelesSplit F))
      (ν.restrict (⇑(FujisakiC3.idelesSplit F) ⁻¹' (D' ×ˢ T'))) := by
    rw [hrm] at hGrect2 hGc2
    exact (MeasureTheory.integrable_map_measure hGc2 hsplitm.aemeasurable).mp hGrect2
  refine hcomp.congr (Filter.Eventually.of_forall fun x => ?_)
  show G (FujisakiC3.idelesSplit F x) = ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ w
  have hn : ideleNorm F x = (((FujisakiC3.idelesSplit F x).2 : ℝ≥0) : ℝ) := by
    rw [snd_eq_ideleNormU F x]
    exact (FujisakiC3.coe_val_ideleNormU x).symm
  rw [hGdef]
  show ((chiN F χ ((FujisakiC3.idelesSplit F x).1) : ℂˣ) : ℂ)
      * (((etaHom F χ ((FujisakiC3.idelesSplit F x).2) : ℂˣ) : ℂ)
        * (((((FujisakiC3.idelesSplit F x).2 : ℝ≥0) : ℝ) : ℂ)) ^ w)
    = ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ w
  rw [chi_split_apply F χ x, hn]
  ring

theorem tauLog_map_inv_eq_self :
    Measure.map (fun t : ℝ≥0ˣ => t⁻¹) tauLog = tauLog := by
  have hexpm : Measurable expUnit := measurable_expUnit
  have hinvm : Measurable fun t : ℝ≥0ˣ => t⁻¹ :=
    (Homeomorph.inv ℝ≥0ˣ).continuous.measurable
  have htau : (tauLog : Measure ℝ≥0ˣ) = Measure.map expUnit MeasureTheory.volume := rfl
  rw [htau, Measure.map_map hinvm hexpm]
  have hcomp : (fun t : ℝ≥0ˣ => t⁻¹) ∘ expUnit = expUnit ∘ (fun x : ℝ => -x) := by
    funext x
    show (expUnit x)⁻¹ = expUnit (-x)
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [← expUnit_add]
    norm_num
    exact expUnit_zero
  rw [hcomp, ← Measure.map_map hexpm measurable_neg]
  congr 1
  exact MeasureTheory.Measure.map_neg_eq_self MeasureTheory.volume

theorem window_value_exp_upper (θ : ℝ) {w : ℂ} (hw : 0 < w.re) :
    ∫ t in {t : ℝ≥0ˣ | 1 ≤ ((t : ℝ≥0) : ℝ)},
        Complex.exp ((θ : ℂ) * Complex.I * Real.log ((t : ℝ≥0) : ℝ))
          * ((((t : ℝ≥0) : ℝ) : ℂ)) ^ (-w) ∂tauLog
      = 1 / (w - (θ : ℂ) * Complex.I) := by
  have hmpτ : MeasurePreserving (fun t : ℝ≥0ˣ => t⁻¹) tauLog tauLog :=
    ⟨(Homeomorph.inv ℝ≥0ˣ).continuous.measurable, tauLog_map_inv_eq_self⟩
  have hembτ : MeasurableEmbedding (fun t : ℝ≥0ˣ => t⁻¹) :=
    (Homeomorph.inv ℝ≥0ˣ).measurableEmbedding
  set g : ℝ≥0ˣ → ℂ := fun t =>
    Complex.exp ((((-θ : ℝ)) : ℂ) * Complex.I * Real.log ((t : ℝ≥0) : ℝ))
      * ((((t : ℝ≥0) : ℝ) : ℂ)) ^ w with hgdef
  have hkey := hmpτ.setIntegral_preimage_emb hembτ g {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) ≤ 1}
  have hpre : (fun t : ℝ≥0ˣ => t⁻¹) ⁻¹' {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) ≤ 1}
      = {t : ℝ≥0ˣ | 1 ≤ ((t : ℝ≥0) : ℝ)} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Units.val_inv_eq_inv_val, NNReal.coe_inv]
    have hpos : (0 : ℝ) < ((t : ℝ≥0) : ℝ) := pos_val_units t
    constructor
    · intro h
      have h2 := mul_le_mul_of_nonneg_left h hpos.le
      rwa [mul_inv_cancel₀ hpos.ne', mul_one] at h2
    · intro h
      have hipos : (0 : ℝ) < (((t : ℝ≥0) : ℝ))⁻¹ := inv_pos.mpr hpos
      have h2 := mul_le_mul_of_nonneg_left h hipos.le
      rwa [inv_mul_cancel₀ hpos.ne', mul_one] at h2
  rw [hpre] at hkey
  have hpt : ∀ t : ℝ≥0ˣ,
      Complex.exp ((θ : ℂ) * Complex.I * Real.log ((t : ℝ≥0) : ℝ))
          * ((((t : ℝ≥0) : ℝ) : ℂ)) ^ (-w)
        = g t⁻¹ := by
    intro t
    have hpos : (0 : ℝ) < ((t : ℝ≥0) : ℝ) := pos_val_units t
    rw [hgdef]
    show Complex.exp ((θ : ℂ) * Complex.I * Real.log ((t : ℝ≥0) : ℝ))
        * ((((t : ℝ≥0) : ℝ) : ℂ)) ^ (-w)
      = Complex.exp ((((-θ : ℝ)) : ℂ) * Complex.I * Real.log (((t⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ))
        * ((((t⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) : ℂ) ^ w
    have hvinv : ((((t⁻¹ : ℝ≥0ˣ) : ℝ≥0)) : ℝ) = (((t : ℝ≥0) : ℝ))⁻¹ := by
      rw [Units.val_inv_eq_inv_val, NNReal.coe_inv]
    rw [hvinv, Real.log_inv]
    have harg : (((((t : ℝ≥0) : ℝ))⁻¹ : ℝ) : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg (inv_pos.mpr hpos).le]
      exact Real.pi_ne_zero.symm
    have hcast : (((((t : ℝ≥0) : ℝ))⁻¹ : ℝ) : ℂ) = ((((t : ℝ≥0) : ℝ) : ℂ))⁻¹ := by
      push_cast
      ring
    rw [hcast]
    have hic : ((((t : ℝ≥0) : ℝ) : ℂ))⁻¹ ^ w = ((((t : ℝ≥0) : ℝ) : ℂ)) ^ (-w) := by
      have harg2 : ((((t : ℝ≥0) : ℝ)) : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg hpos.le]
        exact Real.pi_ne_zero.symm
      rw [Complex.inv_cpow _ _ harg2, ← Complex.cpow_neg]
    rw [hic]
    congr 1
    push_cast
    ring_nf
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_slabGe fun t _ => hpt t, hkey]
  have hsetae : ({t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) ≤ 1} : Set ℝ≥0ˣ)
      =ᵐ[tauLog] {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) < 1} := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · refine MeasureTheory.measure_mono_null ?_ (tauLog_singleton 1)
      intro t ht
      have h1 : ((t : ℝ≥0) : ℝ) = 1 := le_antisymm ht.1 (not_lt.mp ht.2)
      have h2 : (t : ℝ≥0) = 1 := by exact_mod_cast h1
      have h3 : t = 1 := Units.ext h2
      simp [h3]
    · refine MeasureTheory.measure_mono_null ?_ (MeasureTheory.measure_empty (μ := tauLog))
      intro t ht
      have h1 : ((t : ℝ≥0) : ℝ) < 1 := ht.1
      have h2 : ¬ ((t : ℝ≥0) : ℝ) ≤ 1 := ht.2
      exact (h2 h1.le).elim
  rw [MeasureTheory.setIntegral_congr_set hsetae]
  have hval := window_value_exp (-θ) hw
  rw [hval]
  congr 1
  push_cast
  -- The pin's `ring` here falls back to its `ring_nf` branch (a `Try this` info in the pin too);
  -- written `ring_nf` so the module is silent. Proof-level only.
  ring_nf

theorem inv_mul_cpow_eq_cpow_sub_one {r : ℝ} (hr : r ≠ 0) (s : ℂ) :
    ((r : ℂ))⁻¹ * ((r : ℂ)) ^ s = ((r : ℂ)) ^ (s - 1) := by
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [Complex.cpow_sub _ _ hc, Complex.cpow_one, div_eq_mul_inv, mul_comm]

theorem cpow_ne_zero_of_re_base_ne_zero {r : ℝ} (hr : r ≠ 0) (s : ℂ) :
    ((r : ℂ)) ^ s ≠ 0 := by
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [Complex.cpow_def_of_ne_zero hc]
  exact Complex.exp_ne_zero _

theorem continuous_inv_char (F : Type) [Field F] [NumberField F]
    {χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ} (hχc : Continuous ⇑χ) :
    Continuous ⇑(χ⁻¹) := by
  show Continuous fun x => (χ x)⁻¹
  exact continuous_inv.comp hχc

theorem isUnitaryChar_inv_char (F : Type) [Field F] [NumberField F]
    {χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ} (hχu : IsUnitaryChar (𝓞 F) F χ) :
    IsUnitaryChar (𝓞 F) F (χ⁻¹) := by
  intro x
  have h1 : (((χ⁻¹) x : ℂˣ) : ℂ) = ((χ x : ℂˣ) : ℂ)⁻¹ := by
    show (((χ x)⁻¹ : ℂˣ) : ℂ) = ((χ x : ℂˣ) : ℂ)⁻¹
    exact Units.val_inv_eq_inv_val _
  rw [h1, norm_inv, hχu x, inv_one]

theorem isIdeleClassChar_inv_char (F : Type) [Field F] [NumberField F]
    {χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ} (hχF : IsIdeleClassChar (𝓞 F) F χ) :
    IsIdeleClassChar (𝓞 F) F (χ⁻¹) := by
  intro u
  show (χ (Units.map (algebraMap F (AdeleRing (𝓞 F) F)) u))⁻¹ = 1
  rw [hχF u, inv_one]

theorem chiN_principal (F : Type) [Field F] [NumberField F]
    {χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ} (hχF : IsIdeleClassChar (𝓞 F) F χ)
    (p : ↥((M4aHerbrand.principalIdeles (𝓞 F) F).subgroupOf (normOneIdeles F))) :
    chiN F χ ↑p = 1 := by
  rw [chiN_apply]
  have hmem : ((↑p : ↥(normOneIdeles F)) : (AdeleRing (𝓞 F) F)ˣ)
      ∈ M4aHerbrand.principalIdeles (𝓞 F) F := p.2
  obtain ⟨u, hu⟩ := hmem
  rw [← hu]
  exact hχF u

theorem summable_translates_of_summable_integrand (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    {χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ} (hχF : IsIdeleClassChar (𝓞 F) F χ)
    (f : AdeleRing (𝓞 F) F → ℂ) (s : ℂ) (x : (AdeleRing (𝓞 F) F)ˣ)
    (h : Summable fun a : ↥(M4aHerbrand.principalIdeles (𝓞 F) F) =>
      f ↑(a • x) * ((χ (a • x) : ℂˣ) : ℂ) * ((ideleNorm F (a • x) : ℝ) : ℂ) ^ s) :
    Summable fun a : ↥(M4aHerbrand.principalIdeles (𝓞 F) F) => f ↑(x * ↑a) := by
  have hC : (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) ≠ 0 :=
    mul_ne_zero (Units.ne_zero _)
      (cpow_ne_zero_of_re_base_ne_zero (ideleNorm_ne_zero F x) s)
  have h2 : Summable fun a : ↥(M4aHerbrand.principalIdeles (𝓞 F) F) =>
      f ↑(x * ↑a) * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) := by
    refine h.congr fun a => ?_
    rw [show a • x = ↑a * x from rfl, chi_mul_principal F hχF a x,
      ideleNorm_mul_principal F a x,
      show (↑a : (AdeleRing (𝓞 F) F)ˣ) * x = x * ↑a from mul_comm _ _, mul_assoc]
  exact (summable_mul_right_iff hC).mp h2

theorem summable_dilates_of_summable_translates (F : Type) [Field F] [NumberField F]
    {f : AdeleRing (𝓞 F) F → ℂ} (x : (AdeleRing (𝓞 F) F)ˣ)
    (h : Summable fun a : ↥(M4aHerbrand.principalIdeles (𝓞 F) F) => f ↑(x * ↑a)) :
    Summable fun ξ : F => f (↑x * algebraMap F (AdeleRing (𝓞 F) F) ξ) := by
  have h2 : Summable fun ξ : {ξ : F // ξ ≠ 0} =>
      f (↑x * algebraMap F (AdeleRing (𝓞 F) F) ↑ξ) := by
    have hm : ∀ ξ : {ξ : F // ξ ≠ 0},
        Units.map (algebraMap F (AdeleRing (𝓞 F) F) : F →* AdeleRing (𝓞 F) F)
            (Units.mk0 (ξ : F) ξ.2)
          ∈ M4aHerbrand.principalIdeles (𝓞 F) F :=
      fun ξ => ⟨Units.mk0 (ξ : F) ξ.2, rfl⟩
    have hinj : Function.Injective (fun ξ : {ξ : F // ξ ≠ 0} =>
        (⟨Units.map (algebraMap F (AdeleRing (𝓞 F) F) : F →* AdeleRing (𝓞 F) F)
            (Units.mk0 (ξ : F) ξ.2), hm ξ⟩
          : ↥(M4aHerbrand.principalIdeles (𝓞 F) F))) := by
      intro a b hab
      have h1 : (algebraMap F (AdeleRing (𝓞 F) F)) (a : F)
          = (algebraMap F (AdeleRing (𝓞 F) F)) (b : F) :=
        congrArg (fun u : (AdeleRing (𝓞 F) F)ˣ => (u : AdeleRing (𝓞 F) F))
          (congrArg Subtype.val hab)
      exact Subtype.ext ((algebraMap F (AdeleRing (𝓞 F) F)).injective h1)
    have h0 := h.comp_injective hinj
    exact h0.congr fun ξ => rfl
  have hcompl : Summable fun ξ : ↥({ξ : F | ξ ≠ 0}ᶜ) =>
      f (↑x * algebraMap F (AdeleRing (𝓞 F) F) ↑ξ) := by
    haveI : Finite ↥({ξ : F | ξ ≠ 0}ᶜ) := by
      apply Set.Finite.to_subtype
      refine Set.Finite.subset (Set.finite_singleton 0) fun ξ hξ => ?_
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hξ
      simp [hξ]
    exact Summable.of_finite
  exact summable_subtype_and_compl.mp ⟨h2, hcompl⟩

theorem isFundamentalDomain_inv_preimage (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)ˣ] [BorelSpace (AdeleRing (𝓞 F) F)ˣ]
    (ν : Measure (AdeleRing (𝓞 F) F)ˣ) [ν.IsHaarMeasure]
    {D : Set (AdeleRing (𝓞 F) F)ˣ}
    (hD : IsFundamentalDomain (M4aHerbrand.principalIdeles (𝓞 F) F) D ν) :
    IsFundamentalDomain (M4aHerbrand.principalIdeles (𝓞 F) F)
      ((fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹) ⁻¹' D) ν := by
  have hmp : MeasurePreserving (fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹) ν ν :=
    ⟨measurable_inv, MeasureTheory.Measure.map_inv_eq_self ν⟩
  have hsmul_pre : ∀ (g : ↥(M4aHerbrand.principalIdeles (𝓞 F) F))
      (S : Set (AdeleRing (𝓞 F) F)ˣ),
      g • ((fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹) ⁻¹' S)
        = (fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹) ⁻¹' (g⁻¹ • S) := by
    intro g S
    ext y
    simp only [Set.mem_smul_set, Set.mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z⁻¹, hz, ?_⟩
      show (↑g⁻¹ : (AdeleRing (𝓞 F) F)ˣ) * z⁻¹ = ((↑g : (AdeleRing (𝓞 F) F)ˣ) * z)⁻¹
      rw [mul_inv_rev, mul_comm]
      rfl
    · rintro ⟨z, hz, hzy⟩
      refine ⟨z⁻¹, by simpa using hz, ?_⟩
      show (↑g : (AdeleRing (𝓞 F) F)ˣ) * z⁻¹ = y
      have h1 : y⁻¹ = (↑g⁻¹ : (AdeleRing (𝓞 F) F)ˣ) * z := hzy.symm
      have h2 : y = ((↑g⁻¹ : (AdeleRing (𝓞 F) F)ˣ) * z)⁻¹ := by
        rw [← h1, inv_inv]
      rw [h2, mul_inv_rev, mul_comm]
      rfl
  refine ⟨?_, ?_, ?_⟩
  · exact hD.nullMeasurableSet.preimage hmp.quasiMeasurePreserving
  · have hae := hD.ae_covers
    have htrans := hmp.quasiMeasurePreserving.ae hae
    filter_upwards [htrans] with y hy
    obtain ⟨g, hg⟩ := hy
    refine ⟨g⁻¹, ?_⟩
    show (((↑g : (AdeleRing (𝓞 F) F)ˣ))⁻¹ * y)⁻¹ ∈ D
    rw [mul_inv_rev, inv_inv, mul_comm]
    exact hg
  · intro g h hgh
    have hne : g⁻¹ ≠ h⁻¹ := fun hc => hgh (by rw [← inv_inv g, hc, inv_inv])
    have hdis : ν ((g⁻¹ • D) ∩ (h⁻¹ • D)) = 0 := hD.aedisjoint hne
    show ν ((g • ((fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹) ⁻¹' D))
        ∩ (h • ((fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹) ⁻¹' D))) = 0
    rw [hsmul_pre g D, hsmul_pre h D, ← Set.preimage_inter]
    have hpre : ν ((fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹) ⁻¹' (g⁻¹ • D ∩ h⁻¹ • D))
        = ν (g⁻¹ • D ∩ h⁻¹ • D) :=
      hmp.measure_preimage (MeasureTheory.NullMeasurableSet.of_null hdis)
    rw [hpre]
    exact hdis

theorem integrableOn_domMinus_char_cpow (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)ˣ] [BorelSpace (AdeleRing (𝓞 F) F)ˣ]
    (ν : Measure (AdeleRing (𝓞 F) F)ˣ)
    (ν1 : Measure ↥(normOneIdeles F)) [SigmaFinite ν1]
    (hmap : Measure.map (⇑(FujisakiC3.idelesSplit F)) ν = ν1.prod tauLog)
    {χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ} (hχc : Continuous ⇑χ)
    (hχu : IsUnitaryChar (𝓞 F) F χ)
    {D1 : Set ↥(normOneIdeles F)} (hD1m : MeasurableSet D1) (hD1fin : ν1 D1 < ⊤)
    {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun x => ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ w)
      (domMinus F D1) ν := by
  have hsplitm : Measurable ⇑(FujisakiC3.idelesSplit F) :=
    (FujisakiC3.idelesSplit F).toHomeomorph.continuous.measurable
  set G : ↥(normOneIdeles F) × ℝ≥0ˣ → ℂ := fun p =>
    ((chiN F χ p.1 : ℂˣ) : ℂ) * (((etaHom F χ p.2 : ℂˣ) : ℂ) * ((((p.2 : ℝ≥0) : ℝ) : ℂ)) ^ w)
    with hGdef
  have hG1 : Integrable (fun m => ((chiN F χ m : ℂˣ) : ℂ)) (ν1.restrict D1) := by
    haveI : MeasureTheory.IsFiniteMeasure (ν1.restrict D1) := by
      constructor
      rw [MeasureTheory.Measure.restrict_apply_univ]
      exact hD1fin
    have hc : Continuous fun m : ↥(normOneIdeles F) => ((chiN F χ m : ℂˣ) : ℂ) := by
      have h1 : Continuous fun m : ↥(normOneIdeles F) =>
          (FujisakiC3.idelesSplit F).symm (m, 1) :=
        (FujisakiC3.idelesSplit F).symm.toHomeomorph.continuous.comp
          (continuous_id.prodMk continuous_const)
      exact Units.continuous_val.comp (hχc.comp h1)
    refine MeasureTheory.Integrable.mono' (MeasureTheory.integrable_const 1)
      hc.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun m => ?_
    have : ‖((chiN F χ m : ℂˣ) : ℂ)‖ = 1 := by
      rw [chiN_apply]
      exact hχu _
    rw [this]
  have hG2 : Integrable
      (fun t => ((etaHom F χ t : ℂˣ) : ℂ) * ((((t : ℝ≥0) : ℝ) : ℂ)) ^ w)
      (tauLog.restrict {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) < 1}) := by
    have hreInt : IntegrableOn
        (fun t : ℝ≥0ˣ => Complex.exp (((w.re : ℂ)) * Real.log ((t : ℝ≥0) : ℝ)))
        {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) < 1} tauLog := by
      by_contra hnot
      have hval := tauLog_window_integral (c := (w.re : ℂ)) (by simpa using hw)
      rw [MeasureTheory.integral_undef hnot] at hval
      have : (1 : ℂ) / ((w.re : ℂ)) ≠ 0 :=
        one_div_ne_zero (by exact_mod_cast hw.ne')
      exact this hval.symm
    have hcont : Continuous
        (fun t : ℝ≥0ˣ => ((etaHom F χ t : ℂˣ) : ℂ) * ((((t : ℝ≥0) : ℝ) : ℂ)) ^ w) := by
      have hbase : Continuous fun t : ℝ≥0ˣ => ((((t : ℝ≥0) : ℝ)) : ℂ) :=
        Complex.continuous_ofReal.comp
          (NNReal.continuous_coe.comp Units.isEmbedding_val₀.continuous)
      refine (continuous_etaHom_val F hχc).mul (hbase.cpow continuous_const fun t => ?_)
      left
      show (0 : ℝ) < _
      exact pos_val_units t
    refine MeasureTheory.Integrable.mono' hreInt.norm hcont.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun t => ?_
    rw [norm_mul]
    have h1 : ‖((etaHom F χ t : ℂˣ) : ℂ)‖ = 1 := etaHom_unitary F hχu t
    have h2 : ‖((((t : ℝ≥0) : ℝ) : ℂ)) ^ w‖
        = ‖Complex.exp (((w.re : ℂ)) * Real.log ((t : ℝ≥0) : ℝ))‖ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (pos_val_units t), Complex.norm_exp]
      rw [Real.rpow_def_of_pos (pos_val_units t)]
      congr 1
      simp [Complex.mul_re, mul_comm]
    rw [h1, one_mul, h2]
  have hGrect : Integrable G
      ((ν1.restrict D1).prod
        (tauLog.restrict {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) < 1})) := by
    rw [hGdef]
    exact MeasureTheory.Integrable.mul_prod hG1 hG2
  have hGrect2 : Integrable G
      ((ν1.prod tauLog).restrict (D1 ×ˢ {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) < 1})) := by
    rwa [MeasureTheory.Measure.prod_restrict] at hGrect
  have hGc : AEStronglyMeasurable G
      ((ν1.prod tauLog).restrict (D1 ×ˢ {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) < 1})) :=
    hGrect2.aestronglyMeasurable
  have hrm : (ν1.prod tauLog).restrict (D1 ×ˢ {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) < 1})
      = Measure.map (⇑(FujisakiC3.idelesSplit F))
          (ν.restrict (domMinus F D1)) := by
    rw [← hmap]
    exact MeasureTheory.Measure.restrict_map hsplitm
      (hD1m.prod measurableSet_slabLt)
  have hcomp : Integrable (G ∘ ⇑(FujisakiC3.idelesSplit F))
      (ν.restrict (domMinus F D1)) := by
    rw [hrm] at hGrect2 hGc
    exact (MeasureTheory.integrable_map_measure hGc hsplitm.aemeasurable).mp hGrect2
  refine hcomp.congr (Filter.Eventually.of_forall fun x => ?_)
  show G (FujisakiC3.idelesSplit F x) = ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ w
  have hn : ideleNorm F x = (((FujisakiC3.idelesSplit F x).2 : ℝ≥0) : ℝ) := by
    rw [snd_eq_ideleNormU F x]
    exact (FujisakiC3.coe_val_ideleNormU x).symm
  rw [hGdef]
  show ((chiN F χ ((FujisakiC3.idelesSplit F x).1) : ℂˣ) : ℂ)
      * (((etaHom F χ ((FujisakiC3.idelesSplit F x).2) : ℂˣ) : ℂ)
        * (((((FujisakiC3.idelesSplit F x).2 : ℝ≥0) : ℝ) : ℂ)) ^ w)
    = ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ w
  rw [chi_split_apply F χ x, hn]
  ring

theorem differentiable_edge_integral (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)ˣ] [BorelSpace (AdeleRing (𝓞 F) F)ˣ]
    (ν : Measure (AdeleRing (𝓞 F) F)ˣ)
    (g : AdeleRing (𝓞 F) F → ℂ) {ω : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ}
    (_hωc : Continuous ⇑ω) (hωu : IsUnitaryChar (𝓞 F) F ω)
    {S : Set (AdeleRing (𝓞 F) F)ˣ} (hSm : MeasurableSet S)
    (hS1 : ∀ x ∈ S, 1 ≤ ideleNorm F x)
    (hInt : ∀ σ : ℝ, 1 < σ → IntegrableOn
      (fun x => M4aD2GlueC.ThetaSum F g x
        * (((ω x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (σ : ℂ))) S ν) :
    Differentiable ℂ fun s : ℂ => ∫ x in S, M4aD2GlueC.ThetaSum F g x
      * (((ω x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) ∂ν := by
  set W : (AdeleRing (𝓞 F) F)ˣ → ℂ := fun x =>
    M4aD2GlueC.ThetaSum F g x * ((ω x : ℂˣ) : ℂ) with hWdef
  set L : (AdeleRing (𝓞 F) F)ˣ → ℝ := fun x => Real.log (ideleNorm F x) with hLdef
  have hL_cont : Continuous L := by
    rw [hLdef]
    refine Real.continuousOn_log.comp_continuous
      (FujisakiC3.continuous_ideleNorm (F := F)) fun x => ?_
    simpa using (ideleNorm_pos (F := F) x).ne'
  have hexp_eq : ∀ (s : ℂ) (x : (AdeleRing (𝓞 F) F)ˣ),
      ((ideleNorm F x : ℝ) : ℂ) ^ s = Complex.exp (s * L x) := by
    intro s x
    rw [hLdef]
    exact ofReal_cpow_eq_exp (ideleNorm_pos (F := F) x) s
  have hpt : ∀ (s : ℂ) (x : (AdeleRing (𝓞 F) F)ˣ),
      M4aD2GlueC.ThetaSum F g x * (((ω x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s)
        = W x * Complex.exp (s * L x) := by
    intro s x
    rw [hWdef]
    show M4aD2GlueC.ThetaSum F g x * (((ω x : ℂˣ) : ℂ) * _)
      = M4aD2GlueC.ThetaSum F g x * ((ω x : ℂˣ) : ℂ) * _
    rw [hexp_eq s x, mul_assoc]
  have hfun : (fun s : ℂ => ∫ x in S, M4aD2GlueC.ThetaSum F g x
      * (((ω x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) ∂ν)
      = fun s : ℂ => ∫ x in S, W x * Complex.exp (s * L x) ∂ν := by
    funext s
    exact MeasureTheory.setIntegral_congr_fun hSm fun x _ => hpt s x
  rw [hfun]
  have hWm : AEStronglyMeasurable W (ν.restrict S) := by
    have h2 := (hInt 2 (by norm_num)).aestronglyMeasurable
    have hbase : Continuous fun x : (AdeleRing (𝓞 F) F)ˣ => ((ideleNorm F x : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (FujisakiC3.continuous_ideleNorm (F := F))
    have hdivinv : Continuous fun x : (AdeleRing (𝓞 F) F)ˣ =>
        ((ideleNorm F x : ℝ) : ℂ) ^ ((-2 : ℝ) : ℂ) := by
      refine hbase.cpow continuous_const fun x => ?_
      left
      show (0 : ℝ) < _
      exact ideleNorm_pos (F := F) x
    have hne : ∀ x : (AdeleRing (𝓞 F) F)ˣ,
        ((ideleNorm F x : ℝ) : ℂ) ^ ((2 : ℝ) : ℂ) ≠ 0 := fun x =>
      cpow_ne_zero_of_re_base_ne_zero (ideleNorm_ne_zero F x) _
    have hstep := h2.mul hdivinv.aestronglyMeasurable
    refine hstep.congr (Filter.Eventually.of_forall fun x => ?_)
    show M4aD2GlueC.ThetaSum F g x * (((ω x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ ((2:ℝ):ℂ))
        * ((ideleNorm F x : ℝ) : ℂ) ^ ((-2 : ℝ) : ℂ)
      = W x
    have hninv : ((ideleNorm F x : ℝ) : ℂ) ^ ((-2 : ℝ) : ℂ)
        = (((ideleNorm F x : ℝ) : ℂ) ^ ((2 : ℝ) : ℂ))⁻¹ := by
      rw [← Complex.cpow_neg]
      norm_num
    rw [hWdef, hninv, mul_assoc, mul_assoc, mul_inv_cancel₀ (hne x), mul_one]
  refine M4aD2Glue.differentiable_integral_mul_exp ?_ ?_ ?_
  ·
    intro s
    have hexp_c : Continuous fun x : (AdeleRing (𝓞 F) F)ˣ => Complex.exp (s * L x) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp hL_cont))
    exact hWm.mul hexp_c.aestronglyMeasurable
  ·
    intro s
    have hexp_c : Continuous fun x : (AdeleRing (𝓞 F) F)ˣ => Complex.exp (s * L x) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp hL_cont))
    have hLc : Continuous fun x : (AdeleRing (𝓞 F) F)ˣ => ((L x : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp hL_cont
    exact (hWm.mul hLc.aestronglyMeasurable).mul hexp_c.aestronglyMeasurable
  ·
    intro s₀
    set σ₁ : ℝ := max (s₀.re + 1) 2 with hσ₁def
    set σ₂ : ℝ := σ₁ + 1 with hσ₂def
    have hσ₁2 : (2 : ℝ) ≤ σ₁ := le_max_right _ _
    have hσ₂1 : (1 : ℝ) < σ₂ := by
      rw [hσ₂def]
      linarith
    refine ⟨fun x => ‖M4aD2GlueC.ThetaSum F g x‖ * (ideleNorm F x) ^ σ₂, ?_, ?_⟩
    ·
      have hI := (hInt σ₂ hσ₂1).norm
      refine hI.congr (Filter.Eventually.of_forall fun x => ?_)
      show ‖M4aD2GlueC.ThetaSum F g x
          * (((ω x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ ((σ₂ : ℝ) : ℂ))‖
        = ‖M4aD2GlueC.ThetaSum F g x‖ * (ideleNorm F x) ^ σ₂
      rw [norm_mul, norm_mul]
      rw [hωu x, one_mul]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (ideleNorm_pos (F := F) x)]
      norm_num
    ·
      filter_upwards [MeasureTheory.ae_restrict_mem hSm] with x hx
      intro s hs
      have hx1 : (1 : ℝ) ≤ ideleNorm F x := hS1 x hx
      have hx0 : (0 : ℝ) < ideleNorm F x := ideleNorm_pos (F := F) x
      have hL0 : 0 ≤ L x := by
        rw [hLdef]
        exact Real.log_nonneg hx1
      have habs : |L x| = L x := abs_of_nonneg hL0
      have hre : s.re ≤ σ₁ := by
        have hd : dist s s₀ < 1 := Metric.mem_ball.mp hs
        have h1 : |(s - s₀).re| ≤ dist s s₀ := by
          rw [Complex.dist_eq]
          exact Complex.abs_re_le_norm _
        have h2 : s.re - s₀.re ≤ |(s - s₀).re| := by
          rw [Complex.sub_re]
          exact le_abs_self _
        have : s.re < s₀.re + 1 := by linarith
        calc s.re ≤ s₀.re + 1 := this.le
          _ ≤ σ₁ := le_max_left _ _
      have hexp_le : Real.exp (s.re * L x) ≤ Real.exp (σ₁ * L x) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hre hL0)
      have hlog_le : 1 + |L x| ≤ ideleNorm F x := by
        rw [habs, hLdef]
        have := Real.log_le_sub_one_of_pos hx0
        linarith
      have hWnorm : ‖W x‖ = ‖M4aD2GlueC.ThetaSum F g x‖ := by
        rw [hWdef]
        show ‖M4aD2GlueC.ThetaSum F g x * ((ω x : ℂˣ) : ℂ)‖ = _
        rw [norm_mul, hωu x, mul_one]
      have hrpow : Real.exp (σ₁ * L x) * ideleNorm F x = (ideleNorm F x) ^ σ₂ := by
        have hL : L x = Real.log (ideleNorm F x) := rfl
        rw [hL, hσ₂def, Real.rpow_def_of_pos hx0,
          mul_comm (Real.log (ideleNorm F x)) (σ₁ + 1),
          show (σ₁ + 1) * Real.log (ideleNorm F x)
            = σ₁ * Real.log (ideleNorm F x) + Real.log (ideleNorm F x) by ring,
          Real.exp_add, Real.exp_log hx0]
      calc (1 + |L x|) * (‖W x‖ * Real.exp (s.re * L x))
          ≤ ideleNorm F x * (‖W x‖ * Real.exp (σ₁ * L x)) := by
            refine mul_le_mul hlog_le ?_
              (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
              (le_trans zero_le_one hx1)
            exact mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
        _ = ‖W x‖ * (Real.exp (σ₁ * L x) * ideleNorm F x) := by ring
        _ = ‖M4aD2GlueC.ThetaSum F g x‖ * (ideleNorm F x) ^ σ₂ := by
            rw [hWnorm, hrpow]

theorem skeleton_D2_body
    (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)ˣ] [BorelSpace (AdeleRing (𝓞 F) F)ˣ]
    (ν : Measure (AdeleRing (𝓞 F) F)ˣ) [ν.IsHaarMeasure]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    (μ : Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure]
    (hμ1 : μ (adelicBox F) = 1)
    (ψ : AddChar (AdeleRing (𝓞 F) F) ℂ) (hψ : IsGlobalAddChar F ψ)
    (hψinf : ∀ x : InfiniteAdeleRing F,
        ψ (x, 0) = (Real.fourierChar (Algebra.trace ℝ (mixedEmbedding.mixedSpace F)
          (InfiniteAdeleRing.ringEquiv_mixedSpace F x)) : ℂ))
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ schwartzBruhat F)
    {χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ} (hχc : Continuous χ)
    (hχu : IsUnitaryChar (𝓞 F) F χ) (hχF : IsIdeleClassChar (𝓞 F) F χ) :
    ∃ Z : ℂ → ℂ, MeromorphicOn Z Set.univ
      ∧ (∀ s : ℂ, 1 < s.re → Z s = TateGlobal.zetaIntegral ν f χ s)
      ∧ (∀ s : ℂ, 1 < s.re →
          Z (1 - s) = TateGlobal.zetaIntegral ν (fourierIntegral ψ μ f) χ⁻¹ s) := by
  classical
  obtain ⟨ν1, D1, hσ1, hmap, hD1m, hD1, hD⟩ := exists_weilData F ν
  haveI := hσ1
  have hDm : MeasurableSet ((fun x => (FujisakiC3.idelesSplit F x).1) ⁻¹' D1) := by
    rw [preimage_eq_domPlus_union_domMinus F D1]
    exact (measurableSet_domPlus F hD1m).union (measurableSet_domMinus F hD1m)
  have hunfold : ∀ s : ℂ, 1 < s.re →
      TateGlobal.zetaIntegral ν f χ s
        = ∫ x in (fun x => (FujisakiC3.idelesSplit F x).1) ⁻¹' D1,
            M4aD2GlueC.ThetaSum F f x
              * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) ∂ν :=
    fun s hs => zetaIntegral_eq_setIntegral_theta F ν hf hχc hχu hχF hD1m hD s hs
  have hThetaInt : ∀ s : ℂ, 1 < s.re → IntegrableOn
      (fun x => M4aD2GlueC.ThetaSum F f x
        * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s))
      ((fun x => (FujisakiC3.idelesSplit F x).1) ⁻¹' D1) ν := by
    intro s hs
    have hG := integrableOn_tsum_translate F ν hf hχc hχu hD s hs
    exact hG.congr (Filter.Eventually.of_forall fun x =>
      tsum_translate_eq_theta_mul F hχF f s x)
  have hFsInt2 : ∀ s : ℂ, 1 < s.re → Integrable
      (fun x : (AdeleRing (𝓞 F) F)ˣ =>
        f ↑x * ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) ν :=
    fun s hs => NumberField.TateGlobal.integrable_zetaIntegrand F ν hf hχc hχu hs
  haveI hν1li : ν1.IsMulLeftInvariant := nu1_isMulLeftInvariant F ν ν1 hmap
  haveI hν1foc : MeasureTheory.IsFiniteMeasureOnCompacts ν1 :=
    nu1_isFiniteMeasureOnCompacts F ν ν1 hmap
  haveI hcntP' : Countable
      ↥((M4aHerbrand.principalIdeles (𝓞 F) F).subgroupOf (normOneIdeles F)) :=
    Function.Injective.countable
      (f := fun p : ↥((M4aHerbrand.principalIdeles (𝓞 F) F).subgroupOf (normOneIdeles F)) =>
        (⟨↑(↑p : ↥(normOneIdeles F)), p.2⟩ : ↥(M4aHerbrand.principalIdeles (𝓞 F) F)))
      (fun a b hab => by
        have h1 : (⟨↑(↑a : ↥(normOneIdeles F)), a.2⟩
              : ↥(M4aHerbrand.principalIdeles (𝓞 F) F))
            = ⟨↑(↑b : ↥(normOneIdeles F)), b.2⟩ := hab
        have h2 : (↑(↑a : ↥(normOneIdeles F)) : (AdeleRing (𝓞 F) F)ˣ)
            = ↑(↑b : ↥(normOneIdeles F)) :=
          congrArg (fun q : ↥(M4aHerbrand.principalIdeles (𝓞 F) F) =>
            (q : (AdeleRing (𝓞 F) F)ˣ)) h1
        exact Subtype.ext (Subtype.ext h2))
  obtain ⟨K, hKc, hKcov⟩ := exists_isCompact_smul_cover' F
  have hD1fin : ν1 D1 < ⊤ :=
    measure_fd_lt_top_of_smul_cover hD1 hKc.measurableSet
      hKc.measure_lt_top hKcov
  have hsubm : domMinus F D1 ⊆ (fun x => (FujisakiC3.idelesSplit F x).1) ⁻¹' D1 := by
    rw [preimage_eq_domPlus_union_domMinus F D1]
    exact Set.subset_union_right
  have hsubp : domPlus F D1 ⊆ (fun x => (FujisakiC3.idelesSplit F x).1) ⁻¹' D1 := by
    rw [preimage_eq_domPlus_union_domMinus F D1]
    exact Set.subset_union_left
  have hDpm : MeasurableSet (domPlus F D1) := measurableSet_domPlus F hD1m
  have hDmm2 : MeasurableSet (domMinus F D1) := measurableSet_domMinus F hD1m
  have hdisj : Disjoint (domPlus F D1) (domMinus F D1) := disjoint_domPlus_domMinus F D1
  have hnormx : ∀ x : (AdeleRing (𝓞 F) F)ˣ,
      ideleNorm F x = (((FujisakiC3.idelesSplit F x).2 : ℝ≥0) : ℝ) := by
    intro x
    rw [snd_eq_ideleNormU F x]
    exact (FujisakiC3.coe_val_ideleNormU x).symm
  have hDp1 : ∀ x ∈ domPlus F D1, 1 ≤ ideleNorm F x := by
    intro x hx
    have h2 := (Set.mem_prod.mp (Set.mem_preimage.mp hx)).2
    rw [hnormx x]
    exact h2
  set fhat : AdeleRing (𝓞 F) F → ℂ := fourierIntegral ψ μ f with hfhatdef
  have hfhat : fhat ∈ schwartzBruhat F :=
    NumberField.AdelicFourier.fourierIntegral_mem_schwartzBruhat_of_apply_eq_fourierChar_trace
      F μ hψ hψinf hf
  have hχinvc : Continuous ⇑(χ⁻¹) := continuous_inv_char F hχc
  have hχinvu : IsUnitaryChar (𝓞 F) F (χ⁻¹) := isUnitaryChar_inv_char F hχu
  have hχinvF : IsIdeleClassChar (𝓞 F) F (χ⁻¹) := isIdeleClassChar_inv_char F hχF
  have hDFD : IsFundamentalDomain (M4aHerbrand.principalIdeles (𝓞 F) F)
      ((fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹) ⁻¹'
        ((fun x => (FujisakiC3.idelesSplit F x).1) ⁻¹' D1)) ν :=
    isFundamentalDomain_inv_preimage F ν hD
  set Dmi : Set (AdeleRing (𝓞 F) F)ˣ :=
    (fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹) ⁻¹' (domMinus F D1) with hDmidef
  have hDmim : MeasurableSet Dmi := hDmm2.preimage measurable_inv
  have hDmisub : Dmi ⊆ (fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹) ⁻¹'
      ((fun x => (FujisakiC3.idelesSplit F x).1) ⁻¹' D1) :=
    fun y hy => Set.mem_preimage.mpr (hsubm hy)
  have hDmi1 : ∀ y ∈ Dmi, 1 ≤ ideleNorm F y := by
    intro y hy
    have h2 := (Set.mem_prod.mp (Set.mem_preimage.mp (Set.mem_preimage.mp hy))).2
    have h3 : ideleNorm F y⁻¹ < 1 := by
      rw [hnormx y⁻¹]
      exact h2
    rw [ideleNorm_inv] at h3
    by_contra hcon
    push Not at hcon
    have h4 : (0 : ℝ) < ideleNorm F y := ideleNorm_pos (F := F) y
    have h6 : ideleNorm F y * (ideleNorm F y)⁻¹ = 1 := mul_inv_cancel₀ h4.ne'
    have h7 := mul_lt_mul_of_pos_left h3 h4
    rw [h6, mul_one] at h7
    linarith
  have hIntP : ∀ σ : ℝ, 1 < σ → IntegrableOn
      (fun x => M4aD2GlueC.ThetaSum F f x
        * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ ((σ : ℝ) : ℂ))) (domPlus F D1) ν :=
    fun σ hσ => (hThetaInt ((σ : ℝ) : ℂ) (by simpa using hσ)).mono_set hsubp
  have hEp : Differentiable ℂ fun s : ℂ => ∫ x in domPlus F D1,
      M4aD2GlueC.ThetaSum F f x
        * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) ∂ν :=
    differentiable_edge_integral F ν f hχc hχu hDpm hDp1 hIntP
  have hThetaIntInv : ∀ s : ℂ, 1 < s.re → IntegrableOn
      (fun x => M4aD2GlueC.ThetaSum F fhat x
        * (((χ⁻¹ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s))
      ((fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹) ⁻¹'
        ((fun x => (FujisakiC3.idelesSplit F x).1) ⁻¹' D1)) ν := by
    intro s hs
    have hG := integrableOn_tsum_translate F ν hfhat hχinvc hχinvu hDFD s hs
    exact hG.congr (Filter.Eventually.of_forall fun x =>
      tsum_translate_eq_theta_mul F hχinvF fhat s x)
  have hIntMi : ∀ σ : ℝ, 1 < σ → IntegrableOn
      (fun x => M4aD2GlueC.ThetaSum F fhat x
        * (((χ⁻¹ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ ((σ : ℝ) : ℂ))) Dmi ν :=
    fun σ hσ => (hThetaIntInv ((σ : ℝ) : ℂ) (by simpa using hσ)).mono_set hDmisub
  have hEi : Differentiable ℂ fun w : ℂ => ∫ y in Dmi,
      M4aD2GlueC.ThetaSum F fhat y
        * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ w) ∂ν :=
    differentiable_edge_integral F ν fhat hχinvc hχinvu hDmim hDmi1 hIntMi
  have hae : ∀ s : ℂ, 1 < s.re → (∀ᵐ x ∂(ν.restrict (domMinus F D1)),
      M4aD2GlueC.ThetaSum F f x * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s)
        = M4aD2GlueC.ThetaSum F fhat x⁻¹
            * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (s - 1))
          + fhat 0 * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (s - 1))
          - f 0 * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s)) := by
    intro s hs
    have hsumm := M4aD2Glue.ae_summable_smul_of_integrable hD (hFsInt2 s hs)
    have hsumm2 := MeasureTheory.ae_restrict_of_ae_restrict_of_subset hsubm hsumm
    filter_upwards [hsumm2] with x hx
    have hbare := summable_translates_of_summable_integrand F hχF f s x hx
    have hdil := summable_dilates_of_summable_translates F x hbare
    have hTI := M4aD2GlueC.theta_inversion F μ hμ1 hψ hf x hdil
    have hθx : M4aD2GlueC.ThetaSum F f x
        = ((ideleNorm F x : ℝ) : ℂ)⁻¹
            * (M4aD2GlueC.ThetaSum F fhat x⁻¹ + fhat 0) - f 0 :=
      eq_sub_of_add_eq hTI
    rw [hθx, ← inv_mul_cpow_eq_cpow_sub_one (ideleNorm_ne_zero F x) s]
    ring
  have hDm_piece : ∀ s : ℂ, 1 < s.re →
      (∫ x in domMinus F D1, M4aD2GlueC.ThetaSum F f x
          * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) ∂ν)
        = (∫ x in domMinus F D1, M4aD2GlueC.ThetaSum F fhat x⁻¹
            * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (s - 1)) ∂ν)
          + fhat 0 * (∫ x in domMinus F D1,
              ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (s - 1) ∂ν)
          - f 0 * (∫ x in domMinus F D1,
              ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s ∂ν) := by
    intro s hs
    have hres1 : (0 : ℝ) < (s - 1).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have hress : (0 : ℝ) < s.re := by linarith
    have hB : IntegrableOn
        (fun x => ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (s - 1))
        (domMinus F D1) ν :=
      integrableOn_domMinus_char_cpow F ν ν1 hmap hχc hχu hD1m hD1fin hres1
    have hC : IntegrableOn
        (fun x => ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s)
        (domMinus F D1) ν :=
      integrableOn_domMinus_char_cpow F ν ν1 hmap hχc hχu hD1m hD1fin hress
    have htot : IntegrableOn (fun x => M4aD2GlueC.ThetaSum F f x
        * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s)) (domMinus F D1) ν :=
      (hThetaInt s hs).mono_set hsubm
    have hA : IntegrableOn (fun x => M4aD2GlueC.ThetaSum F fhat x⁻¹
        * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (s - 1))) (domMinus F D1) ν := by
      have h1 : IntegrableOn (fun x =>
          M4aD2GlueC.ThetaSum F f x * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s)
            - fhat 0 * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (s - 1))
            + f 0 * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s))
          (domMinus F D1) ν :=
        (htot.sub (hB.const_mul _)).add (hC.const_mul _)
      refine h1.congr ?_
      filter_upwards [hae s hs] with x hx
      rw [hx]
      ring
    rw [MeasureTheory.setIntegral_congr_ae hDmm2
      ((MeasureTheory.ae_restrict_iff' hDmm2).mp (hae s hs))]
    have hsplit1 : (∫ x in domMinus F D1,
        (M4aD2GlueC.ThetaSum F fhat x⁻¹
            * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (s - 1))
          + fhat 0 * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (s - 1))
          - f 0 * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s)) ∂ν)
        = (∫ x in domMinus F D1,
            (M4aD2GlueC.ThetaSum F fhat x⁻¹
                * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (s - 1))
              + fhat 0 * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (s - 1))) ∂ν)
          - ∫ x in domMinus F D1,
              f 0 * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) ∂ν :=
      MeasureTheory.integral_sub (hA.add (hB.const_mul (fhat 0))) (hC.const_mul (f 0))
    have hsplit2 : (∫ x in domMinus F D1,
        (M4aD2GlueC.ThetaSum F fhat x⁻¹
            * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (s - 1))
          + fhat 0 * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (s - 1))) ∂ν)
        = (∫ x in domMinus F D1, M4aD2GlueC.ThetaSum F fhat x⁻¹
            * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (s - 1)) ∂ν)
          + ∫ x in domMinus F D1,
              fhat 0 * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (s - 1)) ∂ν :=
      MeasureTheory.integral_add hA (hB.const_mul (fhat 0))
    rw [hsplit1, hsplit2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hmp : MeasurePreserving (fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹) ν ν :=
    ⟨measurable_inv, MeasureTheory.Measure.map_inv_eq_self ν⟩
  have hemb : MeasurableEmbedding (fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹) :=
    (Homeomorph.inv (AdeleRing (𝓞 F) F)ˣ).measurableEmbedding
  have hsubstit : ∀ s : ℂ,
      (∫ x in domMinus F D1, M4aD2GlueC.ThetaSum F fhat x⁻¹
          * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (s - 1)) ∂ν)
        = ∫ y in Dmi, M4aD2GlueC.ThetaSum F fhat y
            * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ (1 - s)) ∂ν := by
    intro s
    have hpt : ∀ x : (AdeleRing (𝓞 F) F)ˣ,
        M4aD2GlueC.ThetaSum F fhat x⁻¹
            * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (s - 1))
          = M4aD2GlueC.ThetaSum F fhat x⁻¹
              * (((χ⁻¹ x⁻¹ : ℂˣ) : ℂ) * ((ideleNorm F x⁻¹ : ℝ) : ℂ) ^ (1 - s)) := by
      intro x
      have hchi : ((χ⁻¹) x⁻¹ : ℂˣ) = χ x := by
        show (χ x⁻¹)⁻¹ = χ x
        rw [map_inv, inv_inv]
      have harg : (((ideleNorm F x : ℝ) : ℂ)).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg (ideleNorm_pos (F := F) x).le]
        exact Real.pi_ne_zero.symm
      have hnorm : ((ideleNorm F x⁻¹ : ℝ) : ℂ) ^ (1 - s)
          = ((ideleNorm F x : ℝ) : ℂ) ^ (s - 1) := by
        rw [ideleNorm_inv]
        push_cast
        rw [Complex.inv_cpow _ _ harg, ← Complex.cpow_neg, neg_sub]
      rw [hchi, hnorm]
    have hkey := hmp.setIntegral_preimage_emb hemb
      (fun y => M4aD2GlueC.ThetaSum F fhat y
        * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ (1 - s))) Dmi
    have hpre : (fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹) ⁻¹' Dmi = domMinus F D1 := by
      rw [hDmidef]
      ext x
      simp [inv_inv]
    rw [hpre] at hkey
    rw [← hkey]
    exact MeasureTheory.setIntegral_congr_fun hDmm2 fun x _ => hpt x
  set Dpi : Set (AdeleRing (𝓞 F) F)ˣ :=
    (fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹) ⁻¹' (domPlus F D1) with hDpidef
  have hDpim : MeasurableSet Dpi := hDpm.preimage measurable_inv
  have hDpisub : Dpi ⊆ (fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹) ⁻¹'
      ((fun x => (FujisakiC3.idelesSplit F x).1) ⁻¹' D1) :=
    fun y hy => Set.mem_preimage.mpr (hsubp hy)
  have hDinvm : MeasurableSet ((fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹) ⁻¹'
      ((fun x => (FujisakiC3.idelesSplit F x).1) ⁻¹' D1)) := by
    refine MeasurableSet.preimage ?_ measurable_inv
    rw [preimage_eq_domPlus_union_domMinus F D1]
    exact hDpm.union hDmm2
  have hDinvsplit : (fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹) ⁻¹'
      ((fun x => (FujisakiC3.idelesSplit F x).1) ⁻¹' D1) = Dpi ∪ Dmi := by
    rw [preimage_eq_domPlus_union_domMinus F D1, Set.preimage_union]
  have hdisj2 : Disjoint Dpi Dmi :=
    Disjoint.preimage _ hdisj
  have hflipae : ∀ s : ℂ, 1 < s.re → (∀ᵐ y ∂(ν.restrict Dpi),
      M4aD2GlueC.ThetaSum F fhat y
          * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ s)
        = M4aD2GlueC.ThetaSum F f y⁻¹
            * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ (s - 1))
          + f 0 * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ (s - 1))
          - fhat 0 * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ s)) := by
    intro s hs
    have hsumm := M4aD2Glue.ae_summable_smul_of_integrable hD (hFsInt2 s hs)
    have hglob := (MeasureTheory.ae_restrict_iff' hDm).mp hsumm
    have hglob2 := hmp.quasiMeasurePreserving.ae hglob
    have hres := MeasureTheory.ae_restrict_of_ae (s := Dpi) hglob2
    filter_upwards [hres, MeasureTheory.ae_restrict_mem hDpim] with y hy hymem
    have hx := hy (hsubp hymem)
    have hbare := summable_translates_of_summable_integrand F hχF f s y⁻¹ hx
    have hdil := summable_dilates_of_summable_translates F y⁻¹ hbare
    have hTIf := M4aD2GlueC.theta_inversion_flip F μ hμ1 hψ hf y hdil
    have hθy : M4aD2GlueC.ThetaSum F fhat y
        = ((ideleNorm F y : ℝ) : ℂ)⁻¹
            * (M4aD2GlueC.ThetaSum F f y⁻¹ + f 0) - fhat 0 :=
      eq_sub_of_add_eq hTIf
    rw [hθy, ← inv_mul_cpow_eq_cpow_sub_one (ideleNorm_ne_zero F y) s]
    ring
  have hWup : ∀ w : ℂ, 0 < w.re → IntegrableOn
      (fun x => ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (-w)) (domPlus F D1) ν := by
    intro w hw
    have hwinR : Integrable (fun t : ℝ≥0ˣ =>
        Complex.exp ((((0 : ℝ)) : ℂ) * Complex.I * Real.log ((t : ℝ≥0) : ℝ))
          * ((((t : ℝ≥0) : ℝ) : ℂ)) ^ (-w))
        (tauLog.restrict {t : ℝ≥0ˣ | 1 ≤ ((t : ℝ≥0) : ℝ)}) := by
      by_contra hcon
      have h0 := MeasureTheory.integral_undef hcon
      rw [window_value_exp_upper 0 hw] at h0
      have hwne : w ≠ 0 := fun hc => by
        rw [hc] at hw
        exact lt_irrefl 0 (by simp at hw)
      have hdne : w - ((0 : ℝ) : ℂ) * Complex.I ≠ 0 := by
        simpa using hwne
      exact one_div_ne_zero hdne h0
    have hwinC : Integrable (fun t : ℝ≥0ˣ =>
        ((etaHom F χ t : ℂˣ) : ℂ) * ((((t : ℝ≥0) : ℝ) : ℂ)) ^ (-w))
        (tauLog.restrict {t : ℝ≥0ˣ | 1 ≤ ((t : ℝ≥0) : ℝ)}) := by
      have hcont : Continuous fun t : ℝ≥0ˣ =>
          ((etaHom F χ t : ℂˣ) : ℂ) * ((((t : ℝ≥0) : ℝ) : ℂ)) ^ (-w) := by
        refine (continuous_etaHom_val F hχc).mul ?_
        have hbase : Continuous fun t : ℝ≥0ˣ => ((((t : ℝ≥0) : ℝ)) : ℂ) :=
          Complex.continuous_ofReal.comp
            (NNReal.continuous_coe.comp Units.isEmbedding_val₀.continuous)
        refine hbase.cpow continuous_const fun t => ?_
        left
        show (0 : ℝ) < _
        exact_mod_cast pos_val_units t
      refine MeasureTheory.Integrable.mono' hwinR.norm hcont.aestronglyMeasurable ?_
      filter_upwards with t
      have h1 : ‖Complex.exp ((((0 : ℝ)) : ℂ) * Complex.I * Real.log ((t : ℝ≥0) : ℝ))‖
          = 1 := by
        norm_num
      rw [norm_mul, etaHom_unitary F hχu t, one_mul, norm_mul, h1, one_mul]
    exact integrableOn_split_rect_char_cpow F ν ν1 hmap hχc hχu hD1m hD1fin
      measurableSet_slabGe (-w) hwinC
  have hrmDpi : ν.restrict (domPlus F D1)
      = Measure.map (fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹) (ν.restrict Dpi) := by
    have hinvm : Measurable fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹ := measurable_inv
    have h1 : (Measure.map (fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹) ν).restrict (domPlus F D1)
        = Measure.map (fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹) (ν.restrict Dpi) :=
      MeasureTheory.Measure.restrict_map hinvm hDpm
    rwa [MeasureTheory.Measure.map_inv_eq_self ν] at h1
  have hWpi : ∀ w : ℂ, 0 < w.re → IntegrableOn
      (fun y => ((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ w) Dpi ν := by
    intro w hw
    have hint := hWup w hw
    have hint2 : Integrable
        (fun x => ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (-w))
        (Measure.map (fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹) (ν.restrict Dpi)) := by
      rwa [← hrmDpi]
    have hcomp := (MeasureTheory.integrable_map_measure
      hint2.aestronglyMeasurable measurable_inv.aemeasurable).mp hint2
    refine hcomp.congr (Filter.Eventually.of_forall fun y => ?_)
    show ((χ y⁻¹ : ℂˣ) : ℂ) * ((ideleNorm F y⁻¹ : ℝ) : ℂ) ^ (-w)
      = ((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ w
    have hchi2 : (χ y⁻¹ : ℂˣ) = (χ⁻¹) y := by
      show χ y⁻¹ = (χ y)⁻¹
      rw [map_inv]
    have hpos : (0 : ℝ) < ideleNorm F y := ideleNorm_pos (F := F) y
    have hnorm2 : ((ideleNorm F y⁻¹ : ℝ) : ℂ) ^ (-w)
        = ((ideleNorm F y : ℝ) : ℂ) ^ w := by
      rw [ideleNorm_inv]
      push_cast
      have harg2 : ((((ideleNorm F y : ℝ))) : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg hpos.le]
        exact Real.pi_ne_zero.symm
      rw [Complex.inv_cpow _ _ harg2, ← Complex.cpow_neg, neg_neg]
    rw [hchi2, hnorm2]
  have hDpi_piece : ∀ s : ℂ, 1 < s.re →
      (∫ y in Dpi, M4aD2GlueC.ThetaSum F fhat y
          * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ s) ∂ν)
        = (∫ y in Dpi, M4aD2GlueC.ThetaSum F f y⁻¹
            * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ (s - 1)) ∂ν)
          + f 0 * (∫ y in Dpi,
              ((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ (s - 1) ∂ν)
          - fhat 0 * (∫ y in Dpi,
              ((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ s ∂ν) := by
    intro s hs
    have hres1 : (0 : ℝ) < (s - 1).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have hress : (0 : ℝ) < s.re := by linarith
    have hB := hWpi (s - 1) hres1
    have hC := hWpi s hress
    have htot : IntegrableOn (fun y => M4aD2GlueC.ThetaSum F fhat y
        * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ s)) Dpi ν :=
      (hThetaIntInv s hs).mono_set hDpisub
    have hA : IntegrableOn (fun y => M4aD2GlueC.ThetaSum F f y⁻¹
        * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ (s - 1))) Dpi ν := by
      have h1 : IntegrableOn (fun y =>
          M4aD2GlueC.ThetaSum F fhat y
              * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ s)
            - f 0 * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ (s - 1))
            + fhat 0 * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ s)) Dpi ν :=
        (htot.sub (hB.const_mul _)).add (hC.const_mul _)
      refine h1.congr ?_
      filter_upwards [hflipae s hs] with y hy
      rw [hy]
      ring
    rw [MeasureTheory.setIntegral_congr_ae hDpim
      ((MeasureTheory.ae_restrict_iff' hDpim).mp (hflipae s hs))]
    have hsplit1 : (∫ y in Dpi,
        (M4aD2GlueC.ThetaSum F f y⁻¹
            * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ (s - 1))
          + f 0 * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ (s - 1))
          - fhat 0 * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ s)) ∂ν)
        = (∫ y in Dpi,
            (M4aD2GlueC.ThetaSum F f y⁻¹
                * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ (s - 1))
              + f 0 * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ (s - 1))) ∂ν)
          - ∫ y in Dpi,
              fhat 0 * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ s) ∂ν :=
      MeasureTheory.integral_sub (hA.add (hB.const_mul (f 0))) (hC.const_mul (fhat 0))
    have hsplit2 : (∫ y in Dpi,
        (M4aD2GlueC.ThetaSum F f y⁻¹
            * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ (s - 1))
          + f 0 * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ (s - 1))) ∂ν)
        = (∫ y in Dpi, M4aD2GlueC.ThetaSum F f y⁻¹
            * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ (s - 1)) ∂ν)
          + ∫ y in Dpi,
              f 0 * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ (s - 1)) ∂ν :=
      MeasureTheory.integral_add hA (hB.const_mul (f 0))
    rw [hsplit1, hsplit2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hpreDpi : (fun y : (AdeleRing (𝓞 F) F)ˣ => y⁻¹) ⁻¹' Dpi = domPlus F D1 := by
    rw [hDpidef]
    ext x
    simp [inv_inv]
  have hsubstit' : ∀ s : ℂ,
      (∫ y in Dpi, M4aD2GlueC.ThetaSum F f y⁻¹
          * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ (s - 1)) ∂ν)
        = ∫ x in domPlus F D1, M4aD2GlueC.ThetaSum F f x
            * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (1 - s)) ∂ν := by
    intro s
    have hkey := hmp.setIntegral_preimage_emb hemb
      (fun y => M4aD2GlueC.ThetaSum F f y⁻¹
        * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ (s - 1))) Dpi
    rw [hpreDpi] at hkey
    rw [← hkey]
    refine MeasureTheory.setIntegral_congr_fun hDpm fun x _ => ?_
    show M4aD2GlueC.ThetaSum F f x⁻¹⁻¹
        * (((χ⁻¹ x⁻¹ : ℂˣ) : ℂ) * ((ideleNorm F x⁻¹ : ℝ) : ℂ) ^ (s - 1))
      = M4aD2GlueC.ThetaSum F f x
        * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (1 - s))
    have hchi : ((χ⁻¹) x⁻¹ : ℂˣ) = χ x := by
      show (χ x⁻¹)⁻¹ = χ x
      rw [map_inv, inv_inv]
    have hpos : (0 : ℝ) < ideleNorm F x := ideleNorm_pos (F := F) x
    have hnorm : ((ideleNorm F x⁻¹ : ℝ) : ℂ) ^ (s - 1)
        = ((ideleNorm F x : ℝ) : ℂ) ^ (1 - s) := by
      rw [ideleNorm_inv]
      push_cast
      have harg2 : ((((ideleNorm F x : ℝ))) : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg hpos.le]
        exact Real.pi_ne_zero.symm
      rw [Complex.inv_cpow _ _ harg2, ← Complex.cpow_neg, neg_sub]
    rw [inv_inv, hchi, hnorm]
  have hwinsubst : ∀ w : ℂ,
      (∫ y in Dpi, ((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ w ∂ν)
        = ∫ x in domPlus F D1, ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (-w) ∂ν := by
    intro w
    have hkey := hmp.setIntegral_preimage_emb hemb
      (fun y => ((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ w) Dpi
    rw [hpreDpi] at hkey
    rw [← hkey]
    refine MeasureTheory.setIntegral_congr_fun hDpm fun x _ => ?_
    show ((χ⁻¹ x⁻¹ : ℂˣ) : ℂ) * ((ideleNorm F x⁻¹ : ℝ) : ℂ) ^ w
      = ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (-w)
    have hchi : ((χ⁻¹) x⁻¹ : ℂˣ) = χ x := by
      show (χ x⁻¹)⁻¹ = χ x
      rw [map_inv, inv_inv]
    have hpos : (0 : ℝ) < ideleNorm F x := ideleNorm_pos (F := F) x
    have hnorm : ((ideleNorm F x⁻¹ : ℝ) : ℂ) ^ w
        = ((ideleNorm F x : ℝ) : ℂ) ^ (-w) := by
      rw [ideleNorm_inv]
      push_cast
      have harg2 : ((((ideleNorm F x : ℝ))) : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg hpos.le]
        exact Real.pi_ne_zero.symm
      rw [Complex.inv_cpow _ _ harg2, ← Complex.cpow_neg]
    rw [hchi, hnorm]
  have hconj3 : ∀ s : ℂ, 1 < s.re →
      TateGlobal.zetaIntegral ν fhat (χ⁻¹) s
        = (∫ y in Dmi, M4aD2GlueC.ThetaSum F fhat y
            * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ s) ∂ν)
          + ((∫ x in domPlus F D1, M4aD2GlueC.ThetaSum F f x
              * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (1 - s)) ∂ν)
            + f 0 * (∫ x in domPlus F D1,
                ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (-(s - 1)) ∂ν)
            - fhat 0 * (∫ x in domPlus F D1,
                ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (-s) ∂ν)) := by
    intro s hs
    rw [zetaIntegral_eq_setIntegral_theta' F ν hfhat hχinvc hχinvu hχinvF hDinvm hDFD s hs]
    rw [hDinvsplit, Set.union_comm,
      MeasureTheory.setIntegral_union hdisj2.symm hDpim
        ((hThetaIntInv s hs).mono_set hDmisub) ((hThetaIntInv s hs).mono_set hDpisub),
      hDpi_piece s hs, hsubstit' s, hwinsubst (s - 1), hwinsubst s]
  rcases Classical.em (∀ m : ↥(normOneIdeles F), chiN F χ m = 1) with htriv | hnontriv
  ·
    obtain ⟨θ, hθeta⟩ := M4aD2Glue.unitary_char_eq_exp (etaHom F χ)
      (continuous_etaHom_val F hχc) (etaHom_unitary F hχu)
    have hχNconst : (∫ m in D1, ((chiN F χ m : ℂˣ) : ℂ) ∂ν1)
        = (((ν1 D1).toReal : ℝ) : ℂ) := by
      have h1 : ∀ m ∈ D1, ((chiN F χ m : ℂˣ) : ℂ) = (1 : ℂ) := fun m _ => by
        simp [htriv m]
      rw [MeasureTheory.setIntegral_congr_fun hD1m h1,
        MeasureTheory.setIntegral_const]
      rw [Complex.real_smul, mul_one]
      rfl
    have hwin : ∀ w : ℂ, 0 < w.re →
        (∫ x in domMinus F D1, ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ w ∂ν)
          = (((ν1 D1).toReal : ℝ) : ℂ) * (1 / (w + (θ : ℂ) * Complex.I)) := by
      intro w hw
      rw [setIntegral_domMinus_eq_mul F ν ν1 hmap hχc hD1m w, hχNconst]
      congr 1
      rw [← window_value_exp θ hw]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_slabLt
        fun t _ => by rw [hθeta t]
    refine ⟨fun s => (∫ x in domPlus F D1, M4aD2GlueC.ThetaSum F f x
          * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) ∂ν)
        + (∫ y in Dmi, M4aD2GlueC.ThetaSum F fhat y
            * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ (1 - s)) ∂ν)
        + fhat 0 * ((((ν1 D1).toReal : ℝ) : ℂ)) / ((s - 1) + (θ : ℂ) * Complex.I)
        - f 0 * ((((ν1 D1).toReal : ℝ) : ℂ)) / (s + (θ : ℂ) * Complex.I), ?_, ?_, ?_⟩
    ·
      have hm1 : MeromorphicOn (fun s : ℂ => ∫ x in domPlus F D1,
          M4aD2GlueC.ThetaSum F f x
            * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) ∂ν) Set.univ :=
        M4aD2Glue.meromorphicOn_univ_of_differentiable hEp
      have hm2 : MeromorphicOn (fun s : ℂ => ∫ y in Dmi,
          M4aD2GlueC.ThetaSum F fhat y
            * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ (1 - s)) ∂ν) Set.univ :=
        M4aD2Glue.meromorphicOn_univ_of_differentiable
          (hEi.comp ((differentiable_const (1 : ℂ)).sub differentiable_id))
      have hlin1 : MeromorphicOn (fun s : ℂ => (s - 1) + (θ : ℂ) * Complex.I) Set.univ :=
        (((analyticOnNhd_id.sub analyticOnNhd_const).add analyticOnNhd_const)).meromorphicOn
      have hlin2 : MeromorphicOn (fun s : ℂ => s + (θ : ℂ) * Complex.I) Set.univ :=
        ((analyticOnNhd_id.add analyticOnNhd_const)).meromorphicOn
      have hp1 : MeromorphicOn (fun s : ℂ =>
          fhat 0 * ((((ν1 D1).toReal : ℝ) : ℂ)) / ((s - 1) + (θ : ℂ) * Complex.I))
          Set.univ :=
        (analyticOnNhd_const.meromorphicOn).div hlin1
      have hp2 : MeromorphicOn (fun s : ℂ =>
          f 0 * ((((ν1 D1).toReal : ℝ) : ℂ)) / (s + (θ : ℂ) * Complex.I)) Set.univ :=
        (analyticOnNhd_const.meromorphicOn).div hlin2
      exact ((hm1.add hm2).add hp1).sub hp2
    ·
      intro s hs
      have hres1 : (0 : ℝ) < (s - 1).re := by
        rw [Complex.sub_re, Complex.one_re]
        linarith
      have hress : (0 : ℝ) < s.re := by linarith
      rw [hunfold s hs, preimage_eq_domPlus_union_domMinus F D1,
        MeasureTheory.setIntegral_union hdisj hDmm2
          ((hThetaInt s hs).mono_set hsubp) ((hThetaInt s hs).mono_set hsubm),
        hDm_piece s hs, hsubstit s, hwin (s - 1) hres1, hwin s hress]
      ring
    ·
      intro s hs
      have hres1 : (0 : ℝ) < (s - 1).re := by
        rw [Complex.sub_re, Complex.one_re]
        linarith
      have hress : (0 : ℝ) < s.re := by linarith
      have hDpwin : ∀ w : ℂ, 0 < w.re →
          (∫ x in domPlus F D1,
            ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (-w) ∂ν)
            = (((ν1 D1).toReal : ℝ) : ℂ) * (1 / (w - (θ : ℂ) * Complex.I)) := by
        intro w hw
        rw [show domPlus F D1 = ⇑(FujisakiC3.idelesSplit F) ⁻¹'
            (D1 ×ˢ {t : ℝ≥0ˣ | 1 ≤ ((t : ℝ≥0) : ℝ)}) from rfl,
          setIntegral_split_rect_eq_mul F ν ν1 hmap hχc hD1m measurableSet_slabGe (-w),
          hχNconst]
        congr 1
        rw [← window_value_exp_upper θ hw]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_slabGe
          fun t _ => by rw [hθeta t]
      simp only [show ∀ z : ℂ, (1 : ℂ) - (1 - z) = z from fun z => by ring]
      have hd1 : ((1 : ℂ) - s) - 1 + (θ : ℂ) * Complex.I
          = -(s - (θ : ℂ) * Complex.I) := by ring
      have hd2 : ((1 : ℂ) - s) + (θ : ℂ) * Complex.I
          = -((s - 1) - (θ : ℂ) * Complex.I) := by ring
      rw [hconj3 s hs, hDpwin (s - 1) hres1, hDpwin s hress, hd1, hd2, div_neg, div_neg]
      ring
  ·
    push Not at hnontriv
    obtain ⟨u₀, hu₀⟩ := hnontriv
    have hfm : AEStronglyMeasurable
        (fun m : ↥(normOneIdeles F) => ((chiN F χ m : ℂˣ) : ℂ)) ν1 := by
      have h1 : Continuous fun m : ↥(normOneIdeles F) =>
          (FujisakiC3.idelesSplit F).symm (m, 1) :=
        (FujisakiC3.idelesSplit F).symm.toHomeomorph.continuous.comp
          (continuous_id.prodMk continuous_const)
      exact (Units.continuous_val.comp (hχc.comp h1)).aestronglyMeasurable
    have hinvf : ∀ (p : ↥((M4aHerbrand.principalIdeles (𝓞 F) F).subgroupOf
        (normOneIdeles F))) (m : ↥(normOneIdeles F)),
        ((chiN F χ (p • m) : ℂˣ) : ℂ) = ((chiN F χ m : ℂˣ) : ℂ) := by
      intro p m
      show ((chiN F χ (↑p * m) : ℂˣ) : ℂ) = ((chiN F χ m : ℂˣ) : ℂ)
      rw [map_mul, Units.val_mul, chiN_principal F hχF p, Units.val_one, one_mul]
    have hmulf : ∀ m : ↥(normOneIdeles F),
        ((chiN F χ (u₀ * m) : ℂˣ) : ℂ)
          = ((chiN F χ u₀ : ℂˣ) : ℂ) * ((chiN F χ m : ℂˣ) : ℂ) := by
      intro m
      rw [map_mul, Units.val_mul]
    have hcne : ((chiN F χ u₀ : ℂˣ) : ℂ) ≠ 1 := by
      intro hcon
      exact hu₀ (Units.ext (by rw [hcon, Units.val_one]))
    have horth : (∫ m in D1, ((chiN F χ m : ℂˣ) : ℂ) ∂ν1) = 0 :=
      M4aD2Glue.setIntegral_eq_zero_of_smul_eq_mul hD1 hD1m hfm hinvf u₀
        ((chiN F χ u₀ : ℂˣ) : ℂ) hmulf hcne
    have hwin0 : ∀ w : ℂ,
        (∫ x in domMinus F D1,
          ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ w ∂ν) = 0 := by
      intro w
      rw [setIntegral_domMinus_eq_mul F ν ν1 hmap hχc hD1m w, horth, zero_mul]
    refine ⟨fun s => (∫ x in domPlus F D1, M4aD2GlueC.ThetaSum F f x
          * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) ∂ν)
        + (∫ y in Dmi, M4aD2GlueC.ThetaSum F fhat y
            * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ (1 - s)) ∂ν), ?_, ?_, ?_⟩
    · have hm1 : MeromorphicOn (fun s : ℂ => ∫ x in domPlus F D1,
          M4aD2GlueC.ThetaSum F f x
            * (((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ s) ∂ν) Set.univ :=
        M4aD2Glue.meromorphicOn_univ_of_differentiable hEp
      have hm2 : MeromorphicOn (fun s : ℂ => ∫ y in Dmi,
          M4aD2GlueC.ThetaSum F fhat y
            * (((χ⁻¹ y : ℂˣ) : ℂ) * ((ideleNorm F y : ℝ) : ℂ) ^ (1 - s)) ∂ν) Set.univ :=
        M4aD2Glue.meromorphicOn_univ_of_differentiable
          (hEi.comp ((differentiable_const (1 : ℂ)).sub differentiable_id))
      exact hm1.add hm2
    · intro s hs
      rw [hunfold s hs, preimage_eq_domPlus_union_domMinus F D1,
        MeasureTheory.setIntegral_union hdisj hDmm2
          ((hThetaInt s hs).mono_set hsubp) ((hThetaInt s hs).mono_set hsubm),
        hDm_piece s hs, hsubstit s, hwin0 (s - 1), hwin0 s]
      ring
    ·
      intro s hs
      have hDpwin0 : ∀ w : ℂ,
          (∫ x in domPlus F D1,
            ((χ x : ℂˣ) : ℂ) * ((ideleNorm F x : ℝ) : ℂ) ^ (-w) ∂ν) = 0 := by
        intro w
        rw [show domPlus F D1 = ⇑(FujisakiC3.idelesSplit F) ⁻¹'
            (D1 ×ˢ {t : ℝ≥0ˣ | 1 ≤ ((t : ℝ≥0) : ℝ)}) from rfl,
          setIntegral_split_rect_eq_mul F ν ν1 hmap hχc hD1m measurableSet_slabGe (-w),
          horth, zero_mul]
      simp only [show ∀ z : ℂ, (1 : ℂ) - (1 - z) = z from fun z => by ring]
      rw [hconj3 s hs, hDpwin0 (s - 1), hDpwin0 s]
      ring

end M4aD2Skeleton

namespace NumberField

theorem TateGlobal.zetaIntegral_meromorphic_continuation_fe
    (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)ˣ] [BorelSpace (AdeleRing (𝓞 F) F)ˣ]
    (ν : Measure (AdeleRing (𝓞 F) F)ˣ) [ν.IsHaarMeasure]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    (μ : Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure]
    (_hμ1 : μ (adelicBox F) = 1)
    (ψ : AddChar (AdeleRing (𝓞 F) F) ℂ) (_hψ : IsGlobalAddChar F ψ)
    (_hψinf : ∀ x : InfiniteAdeleRing F,
        ψ (x, 0) = (Real.fourierChar (Algebra.trace ℝ (mixedEmbedding.mixedSpace F)
          (InfiniteAdeleRing.ringEquiv_mixedSpace F x)) : ℂ))
    {f : AdeleRing (𝓞 F) F → ℂ} (_hf : f ∈ schwartzBruhat F)
    {χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ} (_hχc : Continuous χ)
    (_hχu : IsUnitaryChar (𝓞 F) F χ) (_hχF : IsIdeleClassChar (𝓞 F) F χ) :
    ∃ Z : ℂ → ℂ, MeromorphicOn Z Set.univ
      ∧ (∀ s : ℂ, 1 < s.re → Z s = zetaIntegral ν f χ s)
      ∧ (∀ s : ℂ, 1 < s.re → Z (1 - s) = zetaIntegral ν (fourierIntegral ψ μ f) χ⁻¹ s) :=
  M4aD2Skeleton.skeleton_D2_body F ν μ _hμ1 ψ _hψ _hψinf _hf _hχc _hχu _hχF

end NumberField

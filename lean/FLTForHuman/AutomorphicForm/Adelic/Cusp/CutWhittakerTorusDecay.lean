/-
  The diagonal-torus decay of a cut vector's Whittaker coefficient, over the idele norm.

    For a vector of the cut carrying a pure weight at every real place (or an archimedean character at
    every real place), the Whittaker coefficient at the parameter 1 along `diagOne a * g` is bounded by
    `C · ‖a‖ ^ (w₀/2) · ∏_w (min 1 ‖a_w‖) ^ δ` — the product over the infinite places of the local
    decay factors, with the global normalisation by the idele norm.  The unconditional statement is the
    case split over the two variants, and it is the hypothesis the Rankin–Selberg unfolding consumes.

  FLT provenance, pinned `aa2d8b3`:
  `Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_norm_whittakerCoefficient_diagOne_mul_le_ideleNorm_rpow_mul_prod_min_of_isCuspConstituent_mul_of_glArch_eq_one_of_forall_isReal.lean` and `P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_norm_whittakerCoefficient_diagOne_mul_le_ideleNorm_rpow_mul_prod_min_of_isCuspConstituent_mul_of_glArch_eq_one_of_forall_isReal.lean`.
  `Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_norm_whittakerCoefficient_diagOne_mul_le_ideleNorm_rpow_mul_prod_min_of_isCuspConstituent_mul_of_glArch_eq_one_of_isComplex.lean` and `P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_norm_whittakerCoefficient_diagOne_mul_le_ideleNorm_rpow_mul_prod_min_of_isCuspConstituent_mul_of_glArch_eq_one_of_isComplex.lean`.
  `Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_norm_whittakerCoefficient_diagOne_mul_le_ideleNorm_rpow_mul_prod_min_of_isCuspConstituent_mul_of_glArch_eq_one.lean` and `P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_norm_whittakerCoefficient_diagOne_mul_le_ideleNorm_rpow_mul_prod_min_of_isCuspConstituent_mul_of_glArch_eq_one.lean`.

  ## Port deltas

  The three rows are the pin's `solution` bodies.  The pin writes the twin pair's engine **twice**
  (once in each `S_…_of_forall_isReal` / `S_…_of_isComplex` file, `pure_translate` + `cut_translate`
  ~200 lines each).  Both copies are pin-public with different statements, so they are declared here
  **publicly, at the pin's statements, one sub-namespace per variant** (a same-name pair is split by
  namespace, never renamed — cf. `CutWhittakerComplex.Translate`, order B); the pin's pipeline
  namespace labels are rectified (`TranslateTR34` / `TranslateCX38` → `TranslateIsReal` /
  `TranslateIsComplex`).  Their shared work is factored into `private` helpers, so neither copy of the
  engine is written twice:

  * `private pure_translate_engine` — the assembly of the trichotomy input of
    `AutomorphicForm.exists_norm_whittakerCoefficient_diagOne_le_ideleNorm_rpow_of_pure_of_casimir_trichotomy`
    (pin `…_of_forall_isReal.lean:133–178`), taking the `CutCoreHypotheses` package (`hcore`, the
    variant's own call) and the complex-place input (`hcx`, the last argument of the trichotomy lemma)
    as hypotheses;
  * `TranslateIsReal.pure_translate` (pin `…_of_forall_isReal.lean:102–178`) and
    `TranslateIsComplex.pure_translate` (pin `…_of_isComplex.lean:104–184`) — the pin's public
    statements, bodies reduced to the two variant calls;
  * `private cut_translate_engine` — the weight decomposition and the `inf'`/`∑ max C 0` assembly (pin
    `…_of_forall_isReal.lean:180–295`), taking the decomposition (`hdec`) and the per-component bound
    (`hpure_bound`) as hypotheses;
  * `TranslateIsReal.cut_translate` / `TranslateIsComplex.cut_translate` — the pin's public statements,
    bodies reduced to the two variant calls;
  * `private solution_of_component_bounds` — the `diagOne ε`-twist and the `∑ |M| · max C 0` assembly
    of the pin's `solution` (`…_of_forall_isReal.lean:303–427`), shared by rows 1 and 2.

  The eight-declaration translate engine is **not** restated: it is
  `CutWhittakerComplex.Translate.*` (order B's module) plus the port's public
  `AutomorphicForm.DCFN.glFin_diagOne_of_snd_eq_one` (`Adelic/WhittakerDiagOne.lean`), whose statement
  is the pin's (`glFin (diagOne ε) = 1` from `(ε).2 = 1`; the `DCFN` namespace is a pipeline artefact).

  Proof-side deltas for mathlib `v4.34.0` (the pin is `v4.33.1`), nothing else touched:

  * `Finset.prod_le_prod (nonneg) (bound)` → `Finset.prod_le_prod₀` at three sites
    (`cut_translate_engine`'s `hPle`, and the `hPle`/`hPε` of `solution_of_component_bounds`): v4.34's
    `prod_le_prod` requires `[MulLeftMono N]`, which is false for `ℝ` (drift table).
  * `dif_pos h` → `dite_eq_left h` in the `hδle` step of both `cut_translate_engine` and
    `solution_of_component_bounds` (v4.34 deprecation; the pin's `δ` is a `dite`).
  * `push_neg at h` in row 3 is the pin's own `push Not` spelling at v4.33, which v4.34 accepts
    unchanged.

  Two private helpers drop binders the pin's copies carry: `cut_translate_engine` does not take the
  `hc`/`hd₁`/`hd`/`hcov`/`hN`/`hξ` group (the decomposition call moved to the variant) nor `hg`;
  `solution_of_component_bounds` takes only what its body reads (the `hξ` twist of the pin's
  `solution` is not needed here, the character enters through `hK`).  Nothing public is affected —
  the four public declarations are at the pin's own statements, `check_port` diffs them `ok`.

  Not transcribed: the pin's `attribute [-instance]` / `attribute [-simp]` preludes, the `p2m_open` /
  `p2m_export` scaffolding, the pipeline namespace labels `TranslateTR34` / `TranslateCX38`
  (rectified to `TranslateIsReal` / `TranslateIsComplex`) and its `set_option`s.

  spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_norm_whittakerCoefficient_diagOne_mul_le_ideleNorm_rpow_mul_prod_min_of_isCuspConstituent_mul_of_glArch_eq_one_of_forall_isReal.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_norm_whittakerCoefficient_diagOne_mul_le_ideleNorm_rpow_mul_prod_min_of_isCuspConstituent_mul_of_glArch_eq_one_of_forall_isReal.lean
  spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_norm_whittakerCoefficient_diagOne_mul_le_ideleNorm_rpow_mul_prod_min_of_isCuspConstituent_mul_of_glArch_eq_one_of_isComplex.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_norm_whittakerCoefficient_diagOne_mul_le_ideleNorm_rpow_mul_prod_min_of_isCuspConstituent_mul_of_glArch_eq_one_of_isComplex.lean
  spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_norm_whittakerCoefficient_diagOne_mul_le_ideleNorm_rpow_mul_prod_min_of_isCuspConstituent_mul_of_glArch_eq_one.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_norm_whittakerCoefficient_diagOne_mul_le_ideleNorm_rpow_mul_prod_min_of_isCuspConstituent_mul_of_glArch_eq_one.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.Covering
public import FLTForHuman.AutomorphicForm.Adelic.WindowedSiegel.CentreCutSet
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.Constituent
public import FLTForHuman.NumberTheory.AdelicLevel.Level
public import FLTForHuman.NumberTheory.AdelicLevel.HeckeGen
public import FLTForHuman.NumberTheory.AdelicBox
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutWeightDecomposition
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutCoreHypotheses
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutWhittakerComplex
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerCoefficient
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerDiagOne
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerTorusDecay

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open NumberField NumberField.AdelicLevel NumberField.AdelicBox
open AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering IsDedekindDomain
open AutomorphicForm.CuspidalConstituent

noncomputable section

namespace CutWhittakerTorusDecay

/-- The assembly of the trichotomy input for a pure weight vector: the pin's `pure_translate` without
the two variant-specific inputs, which enter as `hcore` (from `CutCoreHypotheses`) and `hcx` (the
complex-place bound, the trichotomy lemma's last argument). -/
private theorem pure_translate_engine
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (h1 : ∀ v v' : InfinitePlace K, v.IsComplex → v'.IsComplex → v = v')
    (y : AdelicGL2 (𝓞 K) K → ℂ)
    (w₀ : ℝ)
    (hξ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀)
    (nw : ∀ v : InfinitePlace K, v.IsReal → ℤ)
    (hnw : ∀ (v : InfinitePlace K) (hv : v.IsReal), HasArchCharacterAt₀ K v (archWeightCharAt hv (nw v hv)) y)
    (hcore : Continuous y ∧
      (∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), y (globalPoints (𝓞 K) K γ * g) = y g) ∧
      (∀ (z : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K),
        y (centralScalar (𝓞 K) K z * g) = ((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ) * y g) ∧
      (∀ (v : InfinitePlace K) (hv : v.IsReal) (l : List ArchDir),
        IsArchSmoothAt hv (l.foldr (archDerivAt hv) y) ∧ Continuous (l.foldr (archDerivAt hv) y)) ∧
      (∃ C₀ : ℝ, ∀ g : AdelicGL2 (𝓞 K) K,
        ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) y 1
              g‖ ≤
        C₀ * NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (w₀ / 2)) ∧
      ∃ lam : ∀ v : InfinitePlace K, v.IsReal → ℝ,
        (∀ (v : InfinitePlace K) (hv : v.IsReal), archCasimirAt hv y = ((lam v hv : ℝ) : ℂ) • y) ∧
        ∀ (v : InfinitePlace K) (hv : v.IsReal),
          0 < lam v hv ∨
          (∃ (ε : ℝ) (k₀ M : ℕ), (ε = 1 ∨ ε = -1) ∧ 2 ≤ k₀ ∧ lam v hv = ((k₀ : ℝ) / 2) * (1 - (k₀ : ℝ) / 2) ∧
            ((nw v hv : ℤ) : ℝ) = ε * (k₀ + 2 * M) ∧ (fun z : AdelicGL2 (𝓞 K) K → ℂ =>
            archDerivAt hv .H z - ((ε : ℂ) * Complex.I) • (archDerivAt hv .E z + archDerivAt hv .Fm z))^[M + 1] y = 0 ∧
            ∃ Mgr : ℝ, ∀ g : AdelicGL2 (𝓞 K) K,
              ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) ((fun z : AdelicGL2 (𝓞 K) K → ℂ =>
          archDerivAt hv .H z - ((ε : ℂ) * Complex.I) • (archDerivAt hv .E z + archDerivAt hv .Fm z))^[M] y) 1
              g‖ ≤
              Mgr * NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (w₀ / 2)) ∨
          (lam v hv = 0 ∧ ∀ (g : AdelicGL2 (𝓞 K) K) (h : GL (Fin 2) ℝ),
            Matrix.GeneralLinearGroup.det h = 1 → y (g * archRealGLAt hv h) = y g))
    (g : AdelicGL2 (𝓞 K) K)
    (hcx : ∀ (v : InfinitePlace K), v.IsComplex → ∀ b : (AdeleRing (𝓞 K) K)ˣ, ((b : AdeleRing (𝓞 K) K)).2 = 1 →
      ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ,
        ∀ a : (AdeleRing (𝓞 K) K)ˣ, ((a : AdeleRing (𝓞 K) K)).2 = 1 →
          (∀ w' : InfinitePlace K, w' ≠ v → ((a : AdeleRing (𝓞 K) K)).1 w' = ((b : AdeleRing (𝓞 K) K)).1 w') →
          ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (fun h => y (h * g)) 1
              (diagOne a)‖ ≤
            C * ‖((a : AdeleRing (𝓞 K) K)).1 v‖ ^ ((v.mult : ℝ) * w₀ / 2) *
              (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 v‖) ^ δ)
    (hg : glArch (𝓞 K) K g = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ,
      ∀ a : (AdeleRing (𝓞 K) K)ˣ, ((a : AdeleRing (𝓞 K) K)).2 = 1 →
        ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) y 1
              (diagOne a * g)‖ ≤ C * ∏ w : InfinitePlace K, (‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
                (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δ) := by
  classical
  obtain ⟨hyc, hyG, hyZ, hreg, ⟨C₀, hC₀⟩, lam, hcas, harch⟩ := hcore
  have hdet : ∀ h : AdelicGL2 (𝓞 K) K,
      NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det (h * g)) ^ (w₀ / 2) =
        NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (w₀ / 2) *
          NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det h) ^ (w₀ / 2) := fun h => by
    rw [map_mul, NumberField.TateGlobal.ideleNorm_mul,
      Real.mul_rpow (NumberField.TateGlobal.ideleNorm_pos _).le (NumberField.TateGlobal.ideleNorm_pos _).le, mul_comm]
  obtain ⟨δ, hδ, C, hC⟩ :=
    AutomorphicForm.exists_norm_whittakerCoefficient_diagOne_le_ideleNorm_rpow_of_pure_of_casimir_trichotomy
      K h1 (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂) ξ w₀ hξ (fun h => y (h * g))
      (continuous_rightTranslate K hyc g)
      (fun γ h => by show y (globalPoints (𝓞 K) K γ * h * g) = y (h * g); rw [mul_assoc, hyG])
      (fun z h => by
        show y (centralScalar (𝓞 K) K z * h * g) = ((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ) * y (h * g)
        rw [mul_assoc, hyZ])
      nw lam
      (fun v hv => CutWhittakerComplex.Translate.hasArchCharacterAt₀_comp_mul_right v _ (hnw v hv) hg)
      (fun v hv l => by
        rw [CutWhittakerComplex.Translate.foldr_archDerivAt_comp_mul_right hv l y hg]
        exact ⟨(hreg v hv l).1.comp_mul_right hg, continuous_rightTranslate K (hreg v hv l).2 g⟩)
      ⟨C₀ * NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (w₀ / 2), fun h => by
        rw [CutWhittakerComplex.Translate.whittakerCoefficient_comp_mul_right]
        exact (hC₀ (h * g)).trans_eq (by rw [hdet h]; ring)⟩
      (fun v hv => by rw [archCasimirAt_comp_mul_right hv y hg, hcas v hv]; rfl)
      (fun v hv => by
        rcases harch v hv with hA | ⟨ε, k₀, M, hε, hk₀, hlam, hn, hvan, Mgr, hMgr⟩ | ⟨hlam0, hinv⟩
        · exact Or.inl hA
        · refine Or.inr (Or.inl ⟨ε, k₀, M, hε, hk₀, hlam, hn, ?_,
            Mgr * NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (w₀ / 2), fun h => ?_⟩)
          · rw [CutWhittakerComplex.Translate.iterate_lop_comp_mul_right hv _ (M + 1) y hg, hvan]; rfl
          · rw [CutWhittakerComplex.Translate.iterate_lop_comp_mul_right hv _ M y hg,
              CutWhittakerComplex.Translate.whittakerCoefficient_comp_mul_right]
            exact (hMgr (h * g)).trans_eq (by rw [hdet h]; ring)
        · refine Or.inr (Or.inr ⟨hlam0, fun h r hr => ?_⟩)
          show y (h * archRealGLAt hv r * g) = y (h * g)
          rw [mul_assoc, archRealGLAt_mul_comm_of_glArch_eq_one hv r hg, ← mul_assoc]
          exact hinv (h * g) r hr)
      (fun v hv => hcx v hv)
  refine ⟨δ, hδ, C, fun a ha => ?_⟩
  have h := hC a ha
  rwa [CutWhittakerComplex.Translate.whittakerCoefficient_comp_mul_right] at h

/-! ### The real-place variant

The pin's `S_…_of_forall_isReal` carries `pure_translate` and `cut_translate` publicly; its twin
`S_…_of_isComplex` carries the same two names with different statements.  The port's rule for such a
same-name pair is a namespace split, so the pair lives in `TranslateIsReal` and `TranslateIsComplex`
(cf. `CutWhittakerComplex.Translate`, order B). -/

namespace TranslateIsReal

/-- The real-place variant: every infinite place is real, so the trichotomy's last argument is the
empty case and `CutCoreHypotheses`' real-place package applies. -/
theorem pure_translate
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥)
    (tys : AutomorphicForm.ArchTypeFamily K)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V)
    (hreal : ∀ v : InfinitePlace K, v.IsReal)
    (y : AdelicGL2 (𝓞 K) K → ℂ)
    (hy : y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys)
    (w₀ : ℝ)
    (hξ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀)
    (hyn : ∀ (v : InfinitePlace K) (hv : v.IsReal), ∃ n : ℤ, HasArchCharacterAt₀ K v (archWeightCharAt hv n) y)
    (g : AdelicGL2 (𝓞 K) K) (hg : glArch (𝓞 K) K g = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ,
      ∀ a : (AdeleRing (𝓞 K) K)ˣ, ((a : AdeleRing (𝓞 K) K)).2 = 1 →
        ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) y 1
              (diagOne a * g)‖ ≤ C * ∏ w : InfinitePlace K, (‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
                (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δ) := by
  classical
  choose nw hnw using hyn
  exact pure_translate_engine K c u d₁ d₂ T ξ
    (fun v _ hv _ => absurd hv (InfinitePlace.not_isComplex_iff_isReal.mpr (hreal v)))
    y w₀ hξ nw hnw
    (AutomorphicForm.CuspidalConstituent.coreHypotheses_of_mem_cut_of_forall_hasArchCharacterAt_of_forall_isReal
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV hreal N hN tys y hy w₀ hξ nw hnw)
    g
    (fun v hv => absurd hv (InfinitePlace.not_isComplex_iff_isReal.mpr (hreal v)))
    hg

end TranslateIsReal

/-! ### The complex-place variant -/

namespace TranslateIsComplex

/-- The complex variant: at most one place is complex, and the complex bound is
`CutWhittakerComplex`'s local row. -/
theorem pure_translate
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥)
    (tys : AutomorphicForm.ArchTypeFamily K)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V)
    (h1 : ∀ v v' : InfinitePlace K, v.IsComplex → v'.IsComplex → v = v')
    (y : AdelicGL2 (𝓞 K) K → ℂ)
    (hy : y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys)
    (w₀ : ℝ)
    (hξ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀)
    (hyn : ∀ (v : InfinitePlace K) (hv : v.IsReal), ∃ n : ℤ, HasArchCharacterAt₀ K v (archWeightCharAt hv n) y)
    (g : AdelicGL2 (𝓞 K) K) (hg : glArch (𝓞 K) K g = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ,
      ∀ a : (AdeleRing (𝓞 K) K)ˣ, ((a : AdeleRing (𝓞 K) K)).2 = 1 →
        ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) y 1
              (diagOne a * g)‖ ≤ C * ∏ w : InfinitePlace K, (‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
                (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δ) := by
  classical
  choose nw hnw using hyn
  exact pure_translate_engine K c u d₁ d₂ T ξ h1 y w₀ hξ nw hnw
    (AutomorphicForm.CuspidalConstituent.coreHypotheses_of_mem_cut_of_forall_hasArchCharacterAt
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys y hy w₀ hξ nw hnw)
    g
    (fun v hv b hb => by
      obtain ⟨δ, hδ, C, hC⟩ :=
        AutomorphicForm.CuspidalConstituent.exists_norm_whittakerCoefficient_diagOne_mul_le_min_norm_infinitePlace_rpow_of_isComplex_of_glArch_eq_one
          K c u d₁ d₂ T hc hd₁ hd hcov ξ N hN tys V hV y hy w₀ hξ v hv b hb g hg
      refine ⟨δ, hδ, C, fun a ha hab => ?_⟩
      rw [CutWhittakerComplex.Translate.whittakerCoefficient_comp_mul_right]
      exact hC a ha hab)
    hg

end TranslateIsComplex

/-- The cut-vector translate of the pin's `cut_translate`, without the per-component bound: the weight
decomposition (`hdec`) and the component bound (`hpure_bound`) enter as hypotheses. -/
private theorem cut_translate_engine
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (N : Ideal (𝓞 K))
    (tys : AutomorphicForm.ArchTypeFamily K)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V)
    (y : AdelicGL2 (𝓞 K) K → ℂ)
    (w₀ : ℝ)
    (g : AdelicGL2 (𝓞 K) K)
    (hdec : ∃ (m : ℕ) (ys : Fin m → (AdelicGL2 (𝓞 K) K → ℂ)),
      (∀ j, ys j ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys) ∧
      (∀ j, ∀ (w : InfinitePlace K) (hw : w.IsReal), ∃ n : ℤ, HasArchCharacterAt₀ K w (archWeightCharAt hw n) (ys j)) ∧
      y = ∑ j, ys j)
    (hpure_bound : ∀ (m : ℕ) (ys : Fin m → (AdelicGL2 (𝓞 K) K → ℂ)),
      (∀ j, ys j ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys) →
      (∀ j, ∀ (w : InfinitePlace K) (hw : w.IsReal), ∃ n : ℤ, HasArchCharacterAt₀ K w (archWeightCharAt hw n) (ys j)) →
      ∀ j : Fin m, ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ,
        ∀ a : (AdeleRing (𝓞 K) K)ˣ, ((a : AdeleRing (𝓞 K) K)).2 = 1 →
          ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (ys j) 1
              (diagOne a * g)‖ ≤ C * ∏ w : InfinitePlace K, (‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
                (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ,
      ∀ a : (AdeleRing (𝓞 K) K)ˣ, ((a : AdeleRing (𝓞 K) K)).2 = 1 →
        ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) y 1
              (diagOne a * g)‖ ≤ C * ∏ w : InfinitePlace K, (‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
                (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δ) := by
  classical
  obtain ⟨m, ys, hys, hpure, hsum⟩ := hdec
  have hJ := hpure_bound m ys hys hpure
  choose δs hδs Cs hCs using hJ
  let δ : ℝ := if h : (Finset.univ : Finset (Fin m)).Nonempty then Finset.univ.inf' h δs else 1
  have hδpos : 0 < δ := by
    simp only [δ]
    split_ifs with h
    · exact (Finset.lt_inf'_iff h).2 fun i _ => hδs i
    · exact one_pos
  have hδle : ∀ i : Fin m, δ ≤ δs i := by
    intro i
    have h : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ i⟩
    simp only [δ, dite_eq_left h]
    exact Finset.inf'_le _ (Finset.mem_univ i)
  refine ⟨δ, hδpos, ∑ j, max (Cs j) 0, ?_⟩
  intro a ha2

  have hcont : ∀ j : Fin m, Continuous (ys j) := by
    intro j
    have hjV : ys j ∈ cuspKFiniteSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ := hV.1.le (hys j).1.1
    refine Submodule.span_induction (p := fun φ _ => Continuous φ) ?_ ?_ ?_ ?_ hjV
    · rintro φ ⟨-, hφc, -⟩; exact hφc
    · exact continuous_zero
    · intro u w _ _ hu hw; exact hu.add hw
    · intro r u _ hu; exact hu.const_smul r

  have hlin : whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) y 1 (diagOne a * g) = ∑ j, whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (ys j) 1 (diagOne a * g) := by
    have h := AutomorphicForm.whittakerCoefficient_sum_smul_of_continuous K
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
      (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
      (NumberField.StandardAddChar.stdAddChar K) (NumberField.StandardAddChar.adelicTraceData K).continuous_psiK
      m ys hcont (fun _ => 1) 1 (diagOne a * g)
    have hy' : y = fun x => ∑ j, (1 : ℂ) * ys j x := by
      rw [hsum]; funext x; simp [Finset.sum_apply]
    rw [hy', h]; simp
  rw [hlin]
  have hu : ∀ w : InfinitePlace K, 0 < ‖((a : AdeleRing (𝓞 K) K)).1 w‖ := fun w => by
    have h : ((a : AdeleRing (𝓞 K) K)).1 w * (((a⁻¹ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).1 w = 1 :=
      congrArg (fun x : AdeleRing (𝓞 K) K => x.1 w) a.mul_inv
    exact norm_pos_iff.2 (left_ne_zero_of_mul_eq_one h)
  have hmpos : ∀ w : InfinitePlace K, 0 < min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖ := fun w => lt_min one_pos (hu w)
  have hmle : ∀ w : InfinitePlace K, min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖ ≤ 1 := fun w => min_le_left _ _
  have hfac_nonneg : ∀ (w : InfinitePlace K) (e : ℝ), 0 ≤ ‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
      (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ e := fun w e =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (hmpos w).le _)
  set P : ℝ := ∏ w : InfinitePlace K, (‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
                (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δ) with hP
  have hPnonneg : 0 ≤ P := Finset.prod_nonneg fun w _ => hfac_nonneg w _
  have hPle : ∀ j : Fin m, ∏ w : InfinitePlace K, (‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
                (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δs j) ≤ P := by
    intro j
    refine Finset.prod_le_prod₀ (fun w _ => hfac_nonneg w _) fun w _ => ?_
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (norm_nonneg _) _)
    exact Real.rpow_le_rpow_of_exponent_ge (hmpos w) (hmle w) (hδle j)
  have hterm : ∀ j : Fin m, ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (ys j) 1 (diagOne a * g)‖ ≤
      max (Cs j) 0 * P := by
    intro j
    refine (hCs j a ha2).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_max_left (Cs j) 0) (Finset.prod_nonneg fun w _ => hfac_nonneg w _)).trans ?_
    exact mul_le_mul_of_nonneg_left (hPle j) (le_max_right _ _)
  calc ‖∑ j, whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (ys j) 1 (diagOne a * g)‖
      ≤ ∑ j, ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (ys j) 1 (diagOne a * g)‖ := norm_sum_le _ _
    _ ≤ ∑ j, max (Cs j) 0 * P := Finset.sum_le_sum fun j _ => hterm j
    _ = (∑ j, max (Cs j) 0) * P := by rw [Finset.sum_mul]

namespace TranslateIsReal

/-- The real-place cut translate: the pin's `cut_translate`, `_of_forall_isReal`. -/
theorem cut_translate
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥)
    (tys : AutomorphicForm.ArchTypeFamily K)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V)
    (hreal : ∀ v : InfinitePlace K, v.IsReal)
    (y : AdelicGL2 (𝓞 K) K → ℂ)
    (hy : y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys)
    (w₀ : ℝ)
    (hξ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀)
    (g : AdelicGL2 (𝓞 K) K) (hg : glArch (𝓞 K) K g = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ,
      ∀ a : (AdeleRing (𝓞 K) K)ˣ, ((a : AdeleRing (𝓞 K) K)).2 = 1 →
        ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) y 1
              (diagOne a * g)‖ ≤ C * ∏ w : InfinitePlace K, (‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
                (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δ) :=
  cut_translate_engine K c u d₁ d₂ T ξ N tys V hV y w₀ g
    (AutomorphicForm.CuspidalConstituent.exists_eq_sum_hasArchCharacterAt_archWeightCharAt_of_isCuspConstituent
      K c u d₁ d₂ T hc hd₁ hd hcov ξ N hN tys V hV y hy)
    (fun _m ys hys hpure j =>
      pure_translate K c u d₁ d₂ T hc hd₁ hd hcov ξ N hN tys V hV hreal (ys j) (hys j) w₀ hξ (hpure j) g hg)

end TranslateIsReal

/-! ### The complex-place variant's cut translate -/

namespace TranslateIsComplex

/-- The complex cut translate: the pin's `cut_translate`, `_of_isComplex`; the component bound is the
`by_cases` over "at most one complex place" that the pin's `hJ` carries. -/
theorem cut_translate
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥)
    (tys : AutomorphicForm.ArchTypeFamily K)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V)
    (y : AdelicGL2 (𝓞 K) K → ℂ)
    (hy : y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys)
    (w₀ : ℝ)
    (hξ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀)
    (g : AdelicGL2 (𝓞 K) K) (hg : glArch (𝓞 K) K g = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ,
      ∀ a : (AdeleRing (𝓞 K) K)ˣ, ((a : AdeleRing (𝓞 K) K)).2 = 1 →
        ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) y 1
              (diagOne a * g)‖ ≤ C * ∏ w : InfinitePlace K, (‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
                (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δ) :=
  cut_translate_engine K c u d₁ d₂ T ξ N tys V hV y w₀ g
    (AutomorphicForm.CuspidalConstituent.exists_eq_sum_hasArchCharacterAt_archWeightCharAt_of_isCuspConstituent
      K c u d₁ d₂ T hc hd₁ hd hcov ξ N hN tys V hV y hy)
    (fun _m ys hys hpure j => by
      by_cases h1 : ∀ v v' : InfinitePlace K, v.IsComplex → v'.IsComplex → v = v'
      · exact pure_translate K c u d₁ d₂ T hc hd₁ hd hcov ξ N hN tys V hV h1 (ys j) (hys j) w₀ hξ (hpure j) g hg
      · have h2 : ∃ w w' : InfinitePlace K, w ≠ w' ∧ w.IsComplex ∧ w'.IsComplex := by
          push Not at h1
          obtain ⟨v, v', hv, hv', hne⟩ := h1
          exact ⟨v, v', hne, hv, hv'⟩
        exact AutomorphicForm.CuspidalConstituent.exists_norm_whittakerCoefficient_diagOne_mul_le_prod_norm_infinitePlace_rpow_mul_min_rpow_of_forall_hasArchCharacterAt_of_two_le_card_isComplex_of_glArch_eq_one
          K c u d₁ d₂ T hc hd₁ hd hcov ξ N hN tys V hV (ys j) (hys j) (hpure j) h2 w₀ hξ g hg)

end TranslateIsComplex

/-- The `diagOne ε`-twist and the `∑ |M| · max C 0` assembly of the pin's `solution`, shared by the
two variants: `hK` is the coefficient decomposition at the parameter `1`, `hbound` the per-component
torus decay. -/
private theorem solution_of_component_bounds
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (N : Ideal (𝓞 K))
    (tys : AutomorphicForm.ArchTypeFamily K)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (x : AdelicGL2 (𝓞 K) K → ℂ)
    (g : AdelicGL2 (𝓞 K) K)
    (w₀ : ℝ)
    (hK : ∃ (m : ℕ) (ys : Fin m → (AdelicGL2 (𝓞 K) K → ℂ)) (M : ℝ),
      (∀ i, ys i ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys) ∧
      ∀ k : AdelicGL2 (𝓞 K) K, glFin (𝓞 K) K k = 1 →
        (∀ w : InfinitePlace K, IsRowIsometry (archComponent K w (glArch (𝓞 K) K k))) →
        ∃ (cs : Fin m → ℂ) (ε : (AdeleRing (𝓞 K) K)ˣ),
          ((ε : AdeleRing (𝓞 K) K)).2 = 1 ∧ (∀ w : InfinitePlace K, ‖((ε : AdeleRing (𝓞 K) K)).1 w‖ = 1) ∧
          NumberField.TateGlobal.ideleNorm K ε = 1 ∧
          (∀ i, ‖cs i‖ ≤ M) ∧
          ∀ g : AdelicGL2 (𝓞 K) K,
            whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) x 1
              (g * k) =
              ∑ i, cs i * whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (ys i) 1
              (g * diagOne ε))
    (hbound : ∀ (m : ℕ) (ys : Fin m → (AdelicGL2 (𝓞 K) K → ℂ)),
      (∀ i, ys i ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys) →
      ∀ i : Fin m, ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ,
        ∀ a : (AdeleRing (𝓞 K) K)ˣ, ((a : AdeleRing (𝓞 K) K)).2 = 1 →
          ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (ys i) 1
              (diagOne a * g)‖ ≤ C * ∏ w : InfinitePlace K, (‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
                (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δ))
    (hg : glArch (𝓞 K) K g = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ,
      ∀ k : AdelicGL2 (𝓞 K) K, glFin (𝓞 K) K k = 1 →
        (∀ w : InfinitePlace K, IsRowIsometry (archComponent K w (glArch (𝓞 K) K k))) →
        ∀ a : (AdeleRing (𝓞 K) K)ˣ, ((a : AdeleRing (𝓞 K) K)).2 = 1 →
          ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) x 1
              (diagOne a * k * g)‖ ≤ C * ∏ w : InfinitePlace K, (‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
                (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δ) := by
  classical
  obtain ⟨m, ys, M, hys, hK⟩ := hK
  have hJ := hbound m ys hys
  choose δs hδs Cs hCs using hJ
  let δ : ℝ := if h : (Finset.univ : Finset (Fin m)).Nonempty then Finset.univ.inf' h δs else 1
  have hδpos : 0 < δ := by
    simp only [δ]
    split_ifs with h
    · exact (Finset.lt_inf'_iff h).2 fun i _ => hδs i
    · exact one_pos
  have hδle : ∀ i : Fin m, δ ≤ δs i := by
    intro i
    have h : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ i⟩
    simp only [δ, dite_eq_left h]
    exact Finset.inf'_le _ (Finset.mem_univ i)
  refine ⟨δ, hδpos, ∑ i, |M| * max (Cs i) 0, ?_⟩
  intro k hk1 hk2 a ha2
  obtain ⟨cs, ε, hε2, hεw, hεN, hcs, hW⟩ := hK k hk1 hk2
  have haε2 : (((a * ε : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).2 = 1 := by
    rw [Units.val_mul]
    change ((a : AdeleRing (𝓞 K) K)).2 * ((ε : AdeleRing (𝓞 K) K)).2 = 1
    rw [ha2, hε2, one_mul]
  have hcomp : ∀ w : InfinitePlace K, ‖(((a * ε : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).1 w‖ =
      ‖((a : AdeleRing (𝓞 K) K)).1 w‖ := fun w => by
    have h : (((a * ε : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).1 w =
        ((a : AdeleRing (𝓞 K) K)).1 w * ((ε : AdeleRing (𝓞 K) K)).1 w := rfl
    rw [h, norm_mul, hεw w, mul_one]
  have hu : ∀ w : InfinitePlace K, 0 < ‖((a : AdeleRing (𝓞 K) K)).1 w‖ := fun w => by
    have h : ((a : AdeleRing (𝓞 K) K)).1 w * (((a⁻¹ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).1 w = 1 :=
      congrArg (fun x : AdeleRing (𝓞 K) K => x.1 w) a.mul_inv
    exact norm_pos_iff.2 (left_ne_zero_of_mul_eq_one h)
  have hmpos : ∀ w : InfinitePlace K, 0 < min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖ := fun w => lt_min one_pos (hu w)
  have hmle : ∀ w : InfinitePlace K, min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖ ≤ 1 := fun w => min_le_left _ _
  have hfac_nonneg : ∀ (w : InfinitePlace K) (e : ℝ), 0 ≤ ‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
      (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ e := fun w e =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (hmpos w).le _)
  set P : ℝ := ∏ w : InfinitePlace K, (‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
                (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δ) with hP
  have hPnonneg : 0 ≤ P := Finset.prod_nonneg fun w _ => hfac_nonneg w _
  have hPε : ∀ i : Fin m, ∏ w : InfinitePlace K, (‖(((a * ε : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
                (min 1 ‖(((a * ε : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).1 w‖) ^ δs i) ≤ P := by
    intro i
    simp_rw [hcomp]
    refine Finset.prod_le_prod₀ (fun w _ => hfac_nonneg w _) fun w _ => ?_
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (norm_nonneg _) _)
    exact Real.rpow_le_rpow_of_exponent_ge (hmpos w) (hmle w) (hδle i)
  have hkg : diagOne a * k * g = diagOne a * g * k := by
    rw [mul_assoc, mul_assoc,
      CutWhittakerComplex.Translate.mul_comm_of_glArch_eq_one_of_glFin_eq_one hg hk1]
  have hεg : diagOne a * g * diagOne ε = diagOne (a * ε) * g := by
    rw [map_mul, mul_assoc, mul_assoc,
      CutWhittakerComplex.Translate.mul_comm_of_glArch_eq_one_of_glFin_eq_one hg
        (AutomorphicForm.DCFN.glFin_diagOne_of_snd_eq_one K ε hε2)]
  rw [hkg, hW (diagOne a * g), hεg]
  have hterm : ∀ i : Fin m,
      ‖cs i * whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (ys i) 1
              (diagOne (a * ε) * g)‖ ≤
        |M| * max (Cs i) 0 * P := by
    intro i
    rw [norm_mul]
    have h1 : ‖cs i‖ ≤ |M| := (hcs i).trans (le_abs_self M)
    have h2 := hCs i (a * ε) haε2
    have h3 : Cs i * ∏ w : InfinitePlace K, (‖(((a * ε : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
                (min 1 ‖(((a * ε : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).1 w‖) ^ δs i) ≤
        max (Cs i) 0 * P :=
      (mul_le_mul_of_nonneg_right (le_max_left (Cs i) 0)
        (Finset.prod_nonneg fun w _ => by rw [hcomp]; exact hfac_nonneg w _)).trans
        (mul_le_mul_of_nonneg_left (hPε i) (le_max_right _ _))
    calc ‖cs i‖ * ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (ys i) 1
              (diagOne (a * ε) * g)‖
        ≤ |M| * (max (Cs i) 0 * P) := mul_le_mul h1 (h2.trans h3) (norm_nonneg _) (abs_nonneg M)
      _ = |M| * max (Cs i) 0 * P := by ring
  calc ‖∑ i, cs i * whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (ys i) 1
              (diagOne (a * ε) * g)‖
      ≤ ∑ i, ‖cs i * whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (ys i) 1
              (diagOne (a * ε) * g)‖ := norm_sum_le _ _
    _ ≤ ∑ i, |M| * max (Cs i) 0 * P := Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i, |M| * max (Cs i) 0) * P := by rw [Finset.sum_mul]

end CutWhittakerTorusDecay

open CutWhittakerTorusDecay

theorem AutomorphicForm.CuspidalConstituent.exists_norm_whittakerCoefficient_diagOne_mul_le_ideleNorm_rpow_mul_prod_min_of_isCuspConstituent_mul_of_glArch_eq_one_of_forall_isReal
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥)
    (tys : AutomorphicForm.ArchTypeFamily K)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V)
    (hreal : ∀ v : InfinitePlace K, v.IsReal)
    (x : AdelicGL2 (𝓞 K) K → ℂ)
    (hx : x ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys)
    (w₀ : ℝ)
    (hξ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀)
    (g : AdelicGL2 (𝓞 K) K) (hg : glArch (𝓞 K) K g = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ,
      ∀ k : AdelicGL2 (𝓞 K) K, glFin (𝓞 K) K k = 1 →
        (∀ w : InfinitePlace K, IsRowIsometry (archComponent K w (glArch (𝓞 K) K k))) →
        ∀ a : (AdeleRing (𝓞 K) K)ˣ, ((a : AdeleRing (𝓞 K) K)).2 = 1 →
          ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) x 1
              (diagOne a * k * g)‖ ≤ C * ∏ w : InfinitePlace K, (‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
                (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δ) := by
  classical
  exact solution_of_component_bounds K c u d₁ d₂ T N tys V x g w₀
    (AutomorphicForm.CuspidalConstituent.exists_forall_whittakerCoefficient_mul_eq_sum_mul_whittakerCoefficient_mul_diagOne_norm_infinitePlace_eq_one_of_isCuspConstituent
      K c u d₁ d₂ T hc hd₁ hd hcov ξ N hN tys V hV x hx w₀ hξ)
    (fun _m ys hys i =>
      TranslateIsReal.cut_translate K c u d₁ d₂ T hc hd₁ hd hcov ξ N hN tys V hV hreal (ys i) (hys i) w₀ hξ g hg)
    hg

theorem AutomorphicForm.CuspidalConstituent.exists_norm_whittakerCoefficient_diagOne_mul_le_ideleNorm_rpow_mul_prod_min_of_isCuspConstituent_mul_of_glArch_eq_one_of_isComplex
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥)
    (tys : AutomorphicForm.ArchTypeFamily K)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V)
    (v₀ : InfinitePlace K) (hv₀ : v₀.IsComplex)
    (x : AdelicGL2 (𝓞 K) K → ℂ)
    (hx : x ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys)
    (w₀ : ℝ)
    (hξ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀)
    (g : AdelicGL2 (𝓞 K) K) (hg : glArch (𝓞 K) K g = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ,
      ∀ k : AdelicGL2 (𝓞 K) K, glFin (𝓞 K) K k = 1 →
        (∀ w : InfinitePlace K, IsRowIsometry (archComponent K w (glArch (𝓞 K) K k))) →
        ∀ a : (AdeleRing (𝓞 K) K)ˣ, ((a : AdeleRing (𝓞 K) K)).2 = 1 →
          ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) x 1
              (diagOne a * k * g)‖ ≤ C * ∏ w : InfinitePlace K, (‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
                (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δ) := by
  classical
  have _ := v₀
  have _ := hv₀
  exact solution_of_component_bounds K c u d₁ d₂ T N tys V x g w₀
    (AutomorphicForm.CuspidalConstituent.exists_forall_whittakerCoefficient_mul_eq_sum_mul_whittakerCoefficient_mul_diagOne_norm_infinitePlace_eq_one_of_isCuspConstituent
      K c u d₁ d₂ T hc hd₁ hd hcov ξ N hN tys V hV x hx w₀ hξ)
    (fun _m ys hys i =>
      TranslateIsComplex.cut_translate K c u d₁ d₂ T hc hd₁ hd hcov ξ N hN tys V hV (ys i) (hys i) w₀ hξ g hg)
    hg

theorem AutomorphicForm.CuspidalConstituent.exists_norm_whittakerCoefficient_diagOne_mul_le_ideleNorm_rpow_mul_prod_min_of_isCuspConstituent_mul_of_glArch_eq_one
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥)
    (tys : AutomorphicForm.ArchTypeFamily K)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V)
    (x : AdelicGL2 (𝓞 K) K → ℂ)
    (hx : x ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys)
    (w₀ : ℝ)
    (hξ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀)
    (g : AdelicGL2 (𝓞 K) K) (hg : glArch (𝓞 K) K g = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ,
      ∀ k : AdelicGL2 (𝓞 K) K, glFin (𝓞 K) K k = 1 →
        (∀ w : InfinitePlace K, IsRowIsometry (archComponent K w (glArch (𝓞 K) K k))) →
        ∀ a : (AdeleRing (𝓞 K) K)ˣ, ((a : AdeleRing (𝓞 K) K)).2 = 1 →
          ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) x 1
              (diagOne a * k * g)‖ ≤ C * ∏ w : InfinitePlace K, (‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
                (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δ) := by
  by_cases hreal : ∀ v : InfinitePlace K, v.IsReal
  · exact AutomorphicForm.CuspidalConstituent.exists_norm_whittakerCoefficient_diagOne_mul_le_ideleNorm_rpow_mul_prod_min_of_isCuspConstituent_mul_of_glArch_eq_one_of_forall_isReal
      K c u d₁ d₂ T hc hd₁ hd hcov ξ N hN tys V hV hreal x hx w₀ hξ g hg
  · push Not at hreal
    obtain ⟨v₀, hv₀⟩ := hreal
    exact AutomorphicForm.CuspidalConstituent.exists_norm_whittakerCoefficient_diagOne_mul_le_ideleNorm_rpow_mul_prod_min_of_isCuspConstituent_mul_of_glArch_eq_one_of_isComplex
      K c u d₁ d₂ T hc hd₁ hd hcov ξ N hN tys V hV v₀ (InfinitePlace.not_isReal_iff_isComplex.mp hv₀)
      x hx w₀ hξ g hg

end

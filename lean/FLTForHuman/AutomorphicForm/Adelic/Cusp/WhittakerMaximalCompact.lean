/-
A nonzero `diagOne` Whittaker coefficient at a maximal-compact point.

For a genuine cusp realisation `R` of a Hecke eigensystem `Θ` and a factorizable test function `f`
whose right convolution with `R` is not identically zero, there are an idèle `t₀` that is trivial
outside a finite set `S` of places and a point `k₀` of the maximal compact subgroup at `S` such that

  `w(rightConv R f, 1, diagOne t₀ * k₀) ≠ 0`

for the standard additive character. It is the "some coefficient is nonzero" step of the cuspidal
Fourier expansion: the unramified Hecke package moves the nonzero value to a translate
`diagOne t₀ * k₀` with `k₀` in the compact-at-`S` group, so the nonvanishing is visible at a
controlled point.

The proof is the pin's: the unramified package's translate decomposition
(`unramified_package_rightConv_sum_translate`) reduces to the `diagOne` coefficient at the place
embedding, `hasSum_whittakerCoefficient_one_diagOne_principalIdeles_mul` expands it along the
principal idèles, and `exists_mem_maximalCompactAt_apply_diagOne_mul_ne_zero_of_apply_ne_zero`
places the nonvanishing point in the maximal compact at `S`.

Transcribed from the pin below (pinned `aa2d8b3`, 635 `S_` lines).

## The rows

* `AutomorphicForm.SmoothCuspRealizationAt.exists_mem_maximalCompactAt_whittakerCoefficient_rightConv_diagOne_mul_ne_zero` — 635 pin `S_` lines.

**Build record (AF114D).** The pin's 28 public declarations split by home: **19 are imported** from
modules already public in the port and **10 are written here** (`check_port`: 10 `ok`, 0 mismatch,
0 missing). Imported, not rewritten: the whole `RS12L`/`RS12W`/`RS12L_e13`/`RS12H` block of
`Cusp/UnramifiedPackage.lean` (17 declarations; `RS12L_e13.adele_ext` already sits `private` there),
`RS12T.unipotentGL2_algebraMap_eq_globalPoints` as
`AutomorphicForm.RankinSelberg.ShellSurgery.T2_unipotentGL2_algebraMap_eq_globalPoints`
(`RankinSelbergShellIndicator.lean:237`) and `RS27.gl_ext` as
`AutomorphicForm.RankinSelberg.UnipotentSurgery.gl_ext` (`RankinSelbergShellIndicator.lean:1677`,
promoted before this dispatch — not re-proved and not restated). Written here, at the pin's names in
the pin's `RS12T`/`RS27` inner namespaces: `RS12T.rightConv_sum_left_translate` (`:261`),
`RS27.W1` (`:304`, an `abbrev` over the same `productionPinsOf` bundle),
`RS27.commute_placeEmbed_of_finComponent_eq_one` (`:322`), `RS27.evalAt` (`:335`),
`RS27.evalAt_eq` (`:338`), `RS27.snd_one_apply` (`:340`),
`RS27.snd_apply_diagOne_of_snd_eq_one` (`:347`), `RS27.snd_apply_mul_of_trivial` (`:355`),
`RS27.mem_levelOne_of_trivial_at` (`:366`) and the headline `solution` (`:445`). No `sorry`;
`#print axioms` on the headline gives `[propext, Classical.choice, Quot.sound]`.

## Port deltas

Proof-level only: every signature is the pin's, verbatim, binders and hypotheses included.

* **Imports.** The scaffold's 25, unchanged — nothing was added. Consequently `RS27.evalAt` /
  `RS27.evalAt_eq` are the pin's own two declarations transcribed here rather than a re-export: the
  port's `AutomorphicForm.BorelIndicator.πv` states the same function but lives in
  `InducedSectionBorelIndicator.lean`, outside this import closure, and the port's
  `RankinSelberg.ShellSurgery.evalAt`/`evalAt_eq` is a *different* declaration (field variable `F`,
  different namespace). The `def` body is the one both places write,
  `(finAdeleEval (𝓞 K) K v).comp (adeleFin (𝓞 K) K)`, so `evalAt_eq` stays the pin's `rfl`.
* **`RS12L_e13.adele_ext` is not restated.** The pin's only consumer of that `private` two-line
  `Prod.ext` is `RS12L_e13.placeEmbed_scalarPi` (pin `:191`), which is imported here from
  `Cusp/UnramifiedPackage.lean`, where the same helper already sits `private` (`:240`). Restating it
  would add a `private` declaration that no proof in this module uses.
* `RS12T.rightConv_sum_left_translate`: two mathlib-v4.34 body renames, both statement-neutral —
  `continuous_mul_left` → `continuous_const_mul` (`Mathlib/Topology/Algebra/Monoid/Defs.lean:124`) and
  `integral_finset_sum` → `integral_finsetSum` (old spelling deprecated). The pin's module-level
  `attribute [local instance] NumberField.AdelicHaar.glBorel borelSpace_glBorel` is carried, but
  **scoped to that one `section`** instead of the pin's whole file: `Integrable … (adelicGLHaar …)`
  needs it (the measurable space there is the explicit `glBorel`, and `borelSpace_glBorel` is a
  theorem, not an instance) and no other statement in this module does.
* The pin's prelude is **not** carried: its 100-line `attribute [-instance]` / `attribute [-simp]`
  walls and its two `attribute [-ext]` lines (`adicCompletion.ext`, `Completion.ext`) are absent. The
  one `ext i j` that they protect — in `mem_levelOne_of_trivial_at`'s `hk1m` — is written
  `Matrix.ext` explicitly. Installing the pin's `attribute [-ext]` at module level instead would leak
  a global ext-set edit to every importer of this module.
* `mem_levelOne_of_trivial_at`: `zero_le'` → `zero_le` (deprecated). Headline: `push_neg` →
  `push Not` (the deprecated tactic spelling; the port's convention).
* The headline: the pin's `set_option maxHeartbeats 6400000 in` is **not** carried and no
  module-level `set_option` is installed; the module is silent at the 200 000 edit-loop cap (measured:
  the whole file, headline included, elaborates in ≈ 11 s under `lake env lean`). The pin's
  `haveI`/`letI` walls in the body become `have`/`let` (FR-0255's cure) — including the Π-type
  instance `∀ v, Nonempty (Fin (Ideal.absNorm v.asIdeal))` that
  `exists_apply_diagOne_mul_ne_zero_of_apply_ne_zero`'s `[∀ v, Nonempty (I v)]` needs — so there is
  no linter option installed anywhere in this module.

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_SmoothCuspRealizationAt_exists_mem_maximalCompactAt_whittakerCoefficient_rightConv_diagOne_mul_ne_zero.lean>

spec-pin: Theorems/Thm_AutomorphicForm_SmoothCuspRealizationAt_exists_mem_maximalCompactAt_whittakerCoefficient_rightConv_diagOne_mul_ne_zero.lean
spec-pin: P2M/Sol/S_AutomorphicForm_SmoothCuspRealizationAt_exists_mem_maximalCompactAt_whittakerCoefficient_rightConv_diagOne_mul_ne_zero.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.Basic
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.UnramifiedPackage
public import FLTForHuman.AutomorphicForm.Adelic.EtaFamily
public import FLTForHuman.AutomorphicForm.Adelic.HeckeCosetSeam
public import FLTForHuman.AutomorphicForm.Adelic.InducedSection
public import FLTForHuman.AutomorphicForm.Adelic.MaximalCompactReductions
public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.RankinSelbergShellIndicator
public import FLTForHuman.AutomorphicForm.Adelic.RightConvRegularity
public import FLTForHuman.AutomorphicForm.Adelic.SmoothAutomorphicFn
public import FLTForHuman.AutomorphicForm.Adelic.TestFnTop
public import FLTForHuman.AutomorphicForm.Adelic.WeylIntertwining
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerCoefficient
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerDiagOneExpansion
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerSmoothSummability
public import FLTForHuman.AutomorphicForm.Adelic.WindowedSiegel.RowIsometry
public import FLTForHuman.NumberTheory.AdelicBox
public import FLTForHuman.NumberTheory.AdelicLevel.Level
public import FLTForHuman.NumberTheory.AdelicModulus
public import FLTForHuman.NumberTheory.NumberField.MixedEmbedding
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.Defs
public import FLTForHuman.NumberTheory.StandardAddChar.GlobalAndInfinite
public import FLTForHuman.RepTheory.LocalLanglands.WhittakerShell

@[expose] public section

set_option autoImplicit false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory AutomorphicForm AutomorphicForm.WindowedSiegel
open NumberField.InfinitePlace NumberField.AdelicHaar Filter Topology
open scoped Classical NNReal nonZeroDivisors

namespace AutomorphicForm

namespace SmoothCuspRealizationAt

/-! ## The pin's `RS12T` block: a right convolution by a finite sum of left translates

The pin's `RS12T` carries two declarations; `unipotentGL2_algebraMap_eq_globalPoints` is imported as
`AutomorphicForm.RankinSelberg.ShellSurgery.T2_unipotentGL2_algebraMap_eq_globalPoints`, and the
translate decomposition is transcribed here. -/

namespace RS12T

section

-- The pin's module-level `attribute [local instance]`: `IsHaarMeasure` for `adelicGLHaar` is stated
-- against the explicit measurable space `glBorel`.  Scoped to this section so that it cannot move
-- the elaboration of any statement below.
attribute [local instance] NumberField.AdelicHaar.glBorel NumberField.AdelicHaar.borelSpace_glBorel

theorem rightConv_sum_left_translate (K : Type) [Field K] [NumberField K]
    (φ f : AdelicGL2 (𝓞 K) K → ℂ) (hφ : Continuous φ) (hf : Continuous f) (hfs : HasCompactSupport f)
    {n : ℕ} (h : Fin n → AdelicGL2 (𝓞 K) K) (cs : Fin n → ℂ) (g : AdelicGL2 (𝓞 K) K) :
    rightConv K φ (fun z => ∑ i, cs i * f ((h i)⁻¹ * z)) g = ∑ i, cs i * rightConv K φ f (g * h i) := by
  have := NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar (Fin 2) (𝓞 K) K
  have hterm : ∀ i, Integrable (fun z => φ (g * z) * (cs i * f ((h i)⁻¹ * z))) (adelicGLHaar (Fin 2) (𝓞 K) K) := by
    intro i
    have hc2 : Continuous fun z : AdelicGL2 (𝓞 K) K => cs i * f ((h i)⁻¹ * z) :=
      continuous_const.mul (hf.comp (continuous_const_mul _))
    have hcs : HasCompactSupport fun z : AdelicGL2 (𝓞 K) K => cs i * f ((h i)⁻¹ * z) := by
      refine HasCompactSupport.mul_left ?_
      exact hfs.comp_homeomorph (Homeomorph.mulLeft (h i)⁻¹)
    exact ((hφ.comp (continuous_const_mul g)).mul hc2).integrable_of_hasCompactSupport hcs.mul_left
  simp only [rightConv]
  rw [show (fun z => φ (g * z) * ∑ i, cs i * f ((h i)⁻¹ * z)) =
      fun z => ∑ i, φ (g * z) * (cs i * f ((h i)⁻¹ * z)) from funext fun z => Finset.mul_sum _ _ _]
  rw [integral_finsetSum _ fun i _ => hterm i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  have key := integral_mul_left_eq_self (μ := adelicGLHaar (Fin 2) (𝓞 K) K)
    (fun z => cs i * (φ (g * z) * f ((h i)⁻¹ * z))) (h i)
  simp only [inv_mul_cancel_left] at key
  calc ∫ a, φ (g * a) * (cs i * f ((h i)⁻¹ * a)) ∂(adelicGLHaar (Fin 2) (𝓞 K) K)
      = ∫ a, cs i * (φ (g * a) * f ((h i)⁻¹ * a)) ∂(adelicGLHaar (Fin 2) (𝓞 K) K) := by
        congr 1; funext a; ring
    _ = ∫ a, cs i * (φ (g * (h i * a)) * f a) ∂(adelicGLHaar (Fin 2) (𝓞 K) K) := key.symm
    _ = ∫ a, cs i * (φ (g * h i * a) * f a) ∂(adelicGLHaar (Fin 2) (𝓞 K) K) := by
        congr 1; funext a; rw [mul_assoc g]

end

end RS12T

/-! ## The pin's `RS27` block

The `diagOne`-twisted coordinate algebra: the coefficient functional `W1` at the production pins, the
`placeEmbed` commutation with an element that is trivial at `v` and archimedean-trivial, the finite
evaluation `evalAt`, the `v`-component bookkeeping for `diagOne` and for products, and the level
dictionary that turns `S`-triviality into membership in `levelOne Θ.level`. -/

namespace RS27

variable (K : Type) [Field K] [NumberField K]

noncomputable abbrev W1 (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K)) (φ : AdelicGL2 (𝓞 K) K → ℂ)
    (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) : ℂ :=
  whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
    (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
    (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) φ 1 g

theorem commute_placeEmbed_of_finComponent_eq_one {κ : AdelicGL2 (𝓞 K) K} (hκa : glArch (𝓞 K) K κ = 1)
    {v : HeightOneSpectrum (𝓞 K)} (hκv : finComponent (𝓞 K) K v (glFin (𝓞 K) K κ) = 1)
    (xv : GL (Fin 2) (v.adicCompletion K)) :
    κ * UnramifiedWhittaker.placeEmbed K v xv = UnramifiedWhittaker.placeEmbed K v xv * κ := by
  have hP : UnramifiedWhittaker.placeEmbed K v xv = AdelicDock.finEmbed (𝓞 K) K (AdelicDock.localEmbed (𝓞 K) K v xv) := rfl
  refine RankinSelberg.UnipotentSurgery.gl_ext K ?_ fun u => ?_
  · rw [map_mul, map_mul, hP, AdelicDock.glArch_finEmbed, hκa]
  · rw [map_mul, map_mul, map_mul, map_mul]
    by_cases hu : u = v
    · subst hu
      rw [hκv, one_mul, mul_one]
    · rw [hP, AdelicDock.glFin_finEmbed, AdelicDock.finComponent_localEmbed_of_ne _ _ _ _ hu, mul_one, one_mul]

noncomputable def evalAt (v : HeightOneSpectrum (𝓞 K)) : AdeleRing (𝓞 K) K →+* v.adicCompletion K :=
  (finAdeleEval (𝓞 K) K v).comp (adeleFin (𝓞 K) K)

theorem evalAt_eq (v : HeightOneSpectrum (𝓞 K)) (x : AdeleRing (𝓞 K) K) : x.2 v = evalAt K v x := rfl

theorem snd_one_apply (v : HeightOneSpectrum (𝓞 K)) (i j : Fin 2) :
    evalAt K v ((1 : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) i j) = (1 : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) i j := by
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · exact map_one _
  · exact map_zero _

theorem snd_apply_diagOne_of_snd_eq_one (a : (AdeleRing (𝓞 K) K)ˣ) (v : HeightOneSpectrum (𝓞 K))
    (ha : ((a : AdeleRing (𝓞 K) K)).2 v = 1) (i j : Fin 2) :
    (((diagOne a : AdelicGL2 (𝓞 K) K) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) i j).2 v =
      ((1 : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) i j).2 v := by
  rw [evalAt_eq] at ha
  rw [diagOne_coe_apply, evalAt_eq, evalAt_eq, snd_one_apply]
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, ha]

theorem snd_apply_mul_of_trivial (g g' : AdelicGL2 (𝓞 K) K) (v : HeightOneSpectrum (𝓞 K))
    (hg : ∀ i j : Fin 2, ((g : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) i j).2 v =
      ((1 : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) i j).2 v)
    (hg' : ∀ i j : Fin 2, ((g' : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) i j).2 v =
      ((1 : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) i j).2 v) (i j : Fin 2) :
    (((g * g' : AdelicGL2 (𝓞 K) K) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) i j).2 v =
      ((1 : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) i j).2 v := by
  simp only [evalAt_eq, snd_one_apply] at hg hg' ⊢
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, map_mul, hg, hg, hg', hg']
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

theorem mem_levelOne_of_trivial_at (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ N → v ∈ S)
    (k : AdelicGL2 (𝓞 K) K) (hk : k ∈ levelOne (𝓞 K) K ⊤ ⊓ finiteAdelicGL2Subgroup K)
    (hkS : ∀ v ∈ S, ∀ i j : Fin 2, ((k : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) i j).2 v =
      ((1 : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) i j).2 v) :
    k ∈ levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K := by
  rw [Subgroup.mem_inf] at hk ⊢
  refine ⟨?_, hk.2⟩
  have hk1 := hk.1
  rw [mem_levelOne_iff, mem_finiteLevelOne_iff] at hk1 ⊢

  have hkS1 : ∀ v ∈ S, ∀ i j : Fin 2, evalAt K v ((k : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) i j) =
      (1 : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) i j := by
    intro v hv i j; rw [← evalAt_eq, hkS v hv i j, evalAt_eq, snd_one_apply]

  have hkS' : ∀ v ∈ S, ∀ i j : Fin 2, evalAt K v (((k⁻¹ : AdelicGL2 (𝓞 K) K) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) i j) =
      (1 : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) i j := by
    intro v hv

    have hmap : ∀ (m : AdelicGL2 (𝓞 K) K),
        ((evalAt K v).mapMatrix ((m : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)))) *
          ((evalAt K v).mapMatrix (((m⁻¹ : AdelicGL2 (𝓞 K) K) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)))) = 1 := by
      intro m
      rw [← RingHom.map_mul]
      change (evalAt K v).mapMatrix (((m * m⁻¹ : AdelicGL2 (𝓞 K) K)) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) = 1
      rw [mul_inv_cancel, Units.val_one, map_one]
    have hk1m : (evalAt K v).mapMatrix ((k : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K))) = 1 := by
      -- the pin's `ext i j`: `Matrix.ext` is chosen explicitly because the pin disables the
      -- `adicCompletion.ext` / `Completion.ext` ext lemmas at module level (see `## Port deltas`).
      refine Matrix.ext fun i j => ?_
      rw [RingHom.mapMatrix_apply]
      exact hkS1 v hv i j
    have hinv := hmap k
    rw [hk1m, one_mul] at hinv
    intro i j
    have := congrFun (congrFun hinv i) j
    rwa [RingHom.mapMatrix_apply, Matrix.map_apply] at this
  have aux : ∀ m : AdelicGL2 (𝓞 K) K, IsLevelOneMatrix (𝓞 K) K ⊤ (glFin (𝓞 K) K m : Matrix _ _ _) →
      (∀ v ∈ S, ∀ i j : Fin 2, evalAt K v ((m : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) i j) =
        (1 : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) i j) →
      IsLevelOneMatrix (𝓞 K) K N (glFin (𝓞 K) K m : Matrix _ _ _) := by
    intro m hm hmS
    have hball : ∀ x : FiniteAdeleRing (𝓞 K) K, (∀ v, Valued.v (x v) ≤ 1) → (∀ v ∈ S, x v = 0) →
        x ∈ idealBall (𝓞 K) K N := by
      intro x hx hx0 v
      by_cases hvN : v.asIdeal ∣ N
      · rw [hx0 v (hS v hvN), map_zero]; exact zero_le
      · rw [idealBound_eq_one_of_not_dvd hN hvN]; exact hx v
    have hint : ∀ (i j : Fin 2) (v : HeightOneSpectrum (𝓞 K)),
        Valued.v (((glFin (𝓞 K) K m : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)) i j) v) ≤
          (1 : WithZero (Multiplicative ℤ)) := fun i j v =>
      (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mp (hm.integral i j v)
    refine ⟨⟨hm.integral, hball _ (hint 1 0) fun v hv => ?_⟩, hball _ ?_ fun v hv => ?_⟩
    · have := hmS v hv 1 0
      rw [glFin_apply, evalAt_eq]; simpa [Matrix.one_apply] using this
    · intro v
      have e2 : ((glFin (𝓞 K) K m : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)) 1 1 - 1) v =
          ((glFin (𝓞 K) K m : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)) 1 1) v - 1 := by
        show finAdeleEval (𝓞 K) K v (((glFin (𝓞 K) K m : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)) 1 1) - 1) =
          finAdeleEval (𝓞 K) K v ((glFin (𝓞 K) K m : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)) 1 1) - 1
        rw [map_sub, map_one]
      rw [e2]
      have h1 := hint 1 1 v

      calc Valued.v (((glFin (𝓞 K) K m : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)) 1 1) v - 1)
          ≤ max (Valued.v (((glFin (𝓞 K) K m : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)) 1 1) v))
              (Valued.v (1 : v.adicCompletion K)) :=
            Valuation.map_sub _ _ _
        _ ≤ 1 := max_le h1 (by rw [map_one])
    · have := hmS v hv 1 1
      show finAdeleEval (𝓞 K) K v (((glFin (𝓞 K) K m : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)) 1 1) - 1) = 0
      rw [map_sub, map_one, sub_eq_zero]
      rw [Matrix.one_apply_eq] at this
      exact this
  refine ⟨aux k hk1.1 hkS1, ?_⟩
  have := aux k⁻¹ (by rw [map_inv]; exact hk1.2) hkS'
  rwa [map_inv] at this

end RS27

theorem exists_mem_maximalCompactAt_whittakerCoefficient_rightConv_diagOne_mul_ne_zero
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (Θ : HeckeEigensystem K ℂ)
    (R : SmoothCuspRealizationAt K
      (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) Θ.toRawCentral)
    (hR : IsGenuineCuspRealizationAt K
      (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) Θ.toRawCentral R)
    (hRlev : ∀ g : AdelicGL2 (𝓞 K) K, ∀ k ∈ levelOne (𝓞 K) K Θ.level ⊓ finiteAdelicGL2Subgroup K,
      R.toFun (g * k) = R.toFun g)
    (f : AdelicGL2 (𝓞 K) K → ℂ) (hfT : IsFactorizableTestFn K f)
    (S Sf Sψ : Finset (HeightOneSpectrum (𝓞 K))) (hSf : Sf ⊆ S) (hSψ : Sψ ⊆ S)
    (hfsupp : ∀ z : AdelicGL2 (𝓞 K) K, f z ≠ 0 →
      (∀ v : HeightOneSpectrum (𝓞 K), v ∉ Sf →
        finComponent (𝓞 K) K v (glFin (𝓞 K) K z) ∈ localIntegralSet K v) ∧
      ∃ z₁ z₂ : AdelicGL2 (𝓞 K) K, z = z₁ * z₂ ∧
        z₂ ∈ levelOne (𝓞 K) K Θ.level ⊓ finiteAdelicGL2Subgroup K ∧
        ∀ v : HeightOneSpectrum (𝓞 K), v ∉ Sf → ∀ xv : GL (Fin 2) (v.adicCompletion K),
          z₁ * UnramifiedWhittaker.placeEmbed K v xv = UnramifiedWhittaker.placeEmbed K v xv * z₁)
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → ¬ v.asIdeal ∣ Θ.level ∧ v ∉ R.exceptionalSet)
    (hSψ0 : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ Sψ →
      LanglandsTunnell.TateLocal.addCharLevel (NumberField.StandardAddChar.psiLocal K v) = 0)
    (hfbi : ∀ k ∈ levelOne (𝓞 K) K Θ.level ⊓ finiteAdelicGL2Subgroup K, ∀ z : AdelicGL2 (𝓞 K) K,
      f (k * z) = f z ∧ f (z * k) = f z)
    (hx₀ : IsSmoothCuspAutomorphicFnAt K
      (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) R.centralChar (rightConv K R.toFun f))
    (hne : ∃ g : AdelicGL2 (𝓞 K) K, rightConv K R.toFun f g ≠ 0) :
    ∃ (t₀ : (AdeleRing (𝓞 K) K)ˣ) (k₀ : AdelicGL2 (𝓞 K) K),
      k₀ ∈ maximalCompactAt K S ∧
      (∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → ((t₀ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K).2 v = 1) ∧
      whittakerCoefficient K
            (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (rightConv K R.toFun f) 1 (diagOne t₀ * k₀) ≠ 0 := by
  have hN : Θ.level ≠ ⊥ := Θ.level_ne_bot
  have hRne : ∃ g, R.toFun g ≠ 0 := R.exists_ne_zero
  have hS_good := hS
  obtain ⟨g₀, hx₀ne⟩ := hne
  set ωR : (AdeleRing (𝓞 K) K)ˣ →* ℂˣ := R.centralChar.comp Subgroup.topEquiv.symm.toMonoidHom with hωRdef
  have hωR_apply : ∀ z : (AdeleRing (𝓞 K) K)ˣ, ωR z = R.centralChar ⟨z, Subgroup.mem_top z⟩ := fun z => rfl
  have hx₀1 := hx₀
  have hx₀c : Continuous (rightConv K R.toFun f) :=
    (continuous_rightConv_and_contDiff_of_isFactorizableTestFn K R.toFun hR f hfT).1
  have hx₀G : ∀ (γ : Matrix.GeneralLinearGroup (Fin 2) K) (g : AdelicGL2 (𝓞 K) K),
      rightConv K R.toFun f (globalPoints (𝓞 K) K γ * g) = rightConv K R.toFun f g := by
    let := (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).mS
    let : MeasureSpace (AdelicGL2 (𝓞 K) K) := ⟨(productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).μ⟩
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
  have hx₀int : ∀ (α' : K) (g : AdelicGL2 (𝓞 K) K), WhittakerCoefficientIntegrable K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K))
      (NumberField.StandardAddChar.stdAddChar K) (rightConv K R.toFun f) α' g :=
    (whittakerCoefficientIntegrable_and_summable_of_isKfSmooth_of_contDiff_mixedSpace K
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂) (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
      (fun v => heckeGen (𝓞 K) K v) _ (NumberField.StandardAddChar.isGlobalAddChar_stdAddChar K) _ hx₀leftN hx₀1.2
      (continuous_rightConv_and_contDiff_of_isFactorizableTestFn K R.toFun hR f hfT).2).1

  have hx₀lev : ∀ g : AdelicGL2 (𝓞 K) K, ∀ k ∈ levelOne (𝓞 K) K Θ.level ⊓ finiteAdelicGL2Subgroup K,
      rightConv K R.toFun f (g * k) = rightConv K R.toFun f g := by
    intro g k hk
    obtain ⟨hfc, hfcs⟩ := continuous_and_hasCompactSupport_of_isFactorizableTestFn K f hfT
    have key := RS12T.rightConv_sum_left_translate K R.toFun f hR hfc hfcs (fun _ : Fin 1 => k) (fun _ => 1) g
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul] at key
    rw [← key]
    congr 1
    funext z
    exact ((hfbi k⁻¹ (inv_mem hk) z).1)

  have hx₀Z : ∀ (z : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K),
      rightConv K R.toFun f (centralScalar (𝓞 K) K z * g) =
        ((R.centralChar ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ) * rightConv K R.toFun f g := by
    let := (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).mS
    let : MeasureSpace (AdelicGL2 (𝓞 K) K) := ⟨(productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).μ⟩
    intro z g
    exact hx₀1.1.1.central_transform ⟨z, Subgroup.mem_top z⟩ g
  have PKG₀ := fun (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) =>
    unramified_package_rightConv_sum_translate
      K c u d₁ d₂ T Θ R hR hRlev f hfT S Sf Sψ hSf hSψ hfsupp hS hSψ0 1 (fun _ => 1) (fun _ => 1) (fun _ => map_one _)
      (fun _ v _ xv => by rw [one_mul, mul_one]) (rightConv K R.toFun f) (fun g => by simp) hx₀int hx₀per hx₀Z v hv
  set Wx₀ : GL (Fin 2) (AdeleRing (𝓞 K) K) → ℂ := RS27.W1 K c u d₁ d₂ T (rightConv K R.toFun f) with hWx₀
  have locAll : ∀ v : HeightOneSpectrum (𝓞 K), ∃ (ψv : AddChar (v.adicCompletion K) ℂ) (ϖ : v.adicCompletionIntegers K)
      (hπ : algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) ϖ ≠ 0)
      (b : Fin (Ideal.absNorm v.asIdeal) → v.adicCompletionIntegers K), v ∉ S →
        UnramifiedWhittaker.placeEmbed K v (UnramifiedWhittaker.diagZ
          (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) ϖ) hπ 1) = heckeGen (𝓞 K) K v ∧
        Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) ϖ) = WithZero.exp (-1 : ℤ) ∧
        (∀ r : v.adicCompletionIntegers K, ψv (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) r) = 1) ∧
        (∃ r : v.adicCompletionIntegers K, ψv (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) r /
          algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) ϖ) ≠ 1) ∧
        (∀ (xv : v.adicCompletion K) (g : GL (Fin 2) (AdeleRing (𝓞 K) K)),
          Wx₀ (UnramifiedWhittaker.placeEmbed K v (UnramifiedWhittaker.unipotent xv) * g) = ψv xv * Wx₀ g) ∧
        (∀ (kv : GL (Fin 2) (v.adicCompletionIntegers K)) (g : GL (Fin 2) (AdeleRing (𝓞 K) K)),
          Wx₀ (g * UnramifiedWhittaker.placeEmbed K v (Matrix.GeneralLinearGroup.map
            (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) kv)) = Wx₀ g) ∧
        (∀ g : GL (Fin 2) (AdeleRing (𝓞 K) K),
          (∑ i, Wx₀ (g * UnramifiedWhittaker.placeEmbed K v (UnramifiedWhittaker.repSome
              (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) ϖ) hπ
              (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) (b i))))) +
            Wx₀ (g * UnramifiedWhittaker.placeEmbed K v (UnramifiedWhittaker.repInf
              (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) ϖ) hπ)) = Θ.toRawCentral.a v * Wx₀ g) ∧
        (∀ g : GL (Fin 2) (AdeleRing (𝓞 K) K),
          Wx₀ (g * UnramifiedWhittaker.placeEmbed K v (UnramifiedWhittaker.scalarPi
            (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) ϖ) hπ)) = Θ.toRawCentral.b v * Wx₀ g) := by
    intro v
    by_cases hv : v ∈ S
    · exact ⟨1, 1, by simp, fun _ => 0, fun h => (h hv).elim⟩
    · obtain ⟨ψv, ϖ, hπ, b, hrest⟩ := (PKG₀ v hv).2
      exact ⟨ψv, ϖ, hπ, b, fun _ => hrest⟩
  choose ψloc ϖloc hπloc bloc hloc using locAll

  have hW₀ne : ∃ g, Wx₀ g ≠ 0 := by
    have hcusp0 : ∀ g, whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (rightConv K R.toFun f) 0 g = 0 := by
      intro g
      rw [whittakerCoefficient_zero_eq_constantTerm]
      exact hx₀1.1.2 g
    have hsum := hasSum_whittakerCoefficient_one_diagOne_principalIdeles_mul K
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂) (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
      (fun v => heckeGen (𝓞 K) K v) (NumberField.StandardAddChar.stdAddChar K)
      (NumberField.StandardAddChar.isGlobalAddChar_stdAddChar K) (rightConv K R.toFun f) hx₀c hx₀G hx₀1.2
      (continuous_rightConv_and_contDiff_of_isFactorizableTestFn K R.toFun hR f hfT).2 hcusp0 g₀
    by_contra hall
    push Not at hall
    have h0 : (fun γ : ↥(M4aHerbrand.principalIdeles (𝓞 K) K) =>
        whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (rightConv K R.toFun f) 1
          (diagOne (γ : (AdeleRing (𝓞 K) K)ˣ) * g₀)) = fun _ => 0 := funext fun γ => hall _
    rw [h0] at hsum
    exact hx₀ne (hsum.unique hasSum_zero)

  have : ∀ v : HeightOneSpectrum (𝓞 K), Nonempty (Fin (Ideal.absNorm v.asIdeal)) := fun v =>
    ⟨⟨0, Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)⟩⟩
  have hSN : ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ Θ.level → v ∈ S := fun v hvN => by
    by_contra hv; exact (hS_good v hv).1 hvN
  have hK₀ : ∀ k : GL (Fin 2) (AdeleRing (𝓞 K) K), k ∈ levelOne (𝓞 K) K ⊤ ⊓ finiteAdelicGL2Subgroup K →
      (∀ v ∈ S, ∀ i j : Fin 2, ((k : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) i j).2 v =
        ((1 : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) i j).2 v) →
      ∀ g, Wx₀ (g * k) = Wx₀ g := by
    intro k hk hkS g
    have hkN := RS27.mem_levelOne_of_trivial_at K Θ.level hN S hSN k hk hkS
    exact RS12W.whittakerCoefficient_mul_right_eq_of_forall K _ _ _ 1 g k (fun y => hx₀lev y k hkN)
  obtain ⟨g₁, a₁, hg₁, ha₁, hW₁⟩ :=
    UnramifiedWhittaker.exists_apply_diagOne_mul_ne_zero_of_apply_ne_zero K S Wx₀ ψloc ϖloc hπloc
      (fun v hv => (hloc v hv).2.1) bloc (fun v => Θ.toRawCentral.a v) (fun v => Θ.toRawCentral.b v)
      (fun v hv => (hloc v hv).2.2.1) (fun v hv => (hloc v hv).2.2.2.1) (fun v hv => (hloc v hv).2.2.2.2.1)
      (fun v hv => (hloc v hv).2.2.2.2.2.2.1) (fun v hv => (hloc v hv).2.2.2.2.2.2.2) hK₀ hW₀ne

  obtain ⟨t₀, k₀, hk₀, ht₀, hWpt⟩ :=
    exists_mem_maximalCompactAt_apply_diagOne_mul_ne_zero_of_apply_ne_zero K S Wx₀
      (NumberField.StandardAddChar.stdAddChar K) ωR
      (fun uu g => by
        have hh := whittakerCoefficient_unipotentGL2_mul K
          (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂) (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
          (fun v => heckeGen (𝓞 K) K v) (NumberField.StandardAddChar.stdAddChar K)
          (NumberField.StandardAddChar.isGlobalAddChar_stdAddChar K).principalInvariant (rightConv K R.toFun f) g
          (fun β u' => hx₀per β u' g) 1 uu
        simpa only [map_one, one_mul] using hh)
      (fun z g => by
        rw [← RS12L_e13.centralScalar_comm K z g]
        exact RS12W.whittakerCoefficient_mul_central K _ _ (rightConv K R.toFun f) 1 g _ _
          (RS12L_e13.centralScalar_comm K z) (fun hh => by rw [hx₀Z z hh, hωR_apply]))
      (diagOne a₁ * g₁)
      (fun v hv => RS27.snd_apply_mul_of_trivial K _ _ v (RS27.snd_apply_diagOne_of_snd_eq_one K a₁ v (ha₁ v hv)) (hg₁ v hv))
      hW₁
  exact ⟨t₀, k₀, hk₀, ht₀, hWpt⟩

end SmoothCuspRealizationAt
end AutomorphicForm

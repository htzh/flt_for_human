/-
  The Whittaker coefficient of a cut vector at a complex archimedean place.

    Two faces of one fact, for `w` a complex place: the coefficient `W(y)(diagOne a * g)`, as a
    function of the local coordinate `a`, is a finite sum of characters with coefficients (so it is a
    finite combination of the `su(2)`-string highest weights of `CutSu2StringDecomposition`), and it is
    bounded by a constant times `min 1 ‖a_w‖ ^ δ`.  The global form multiplies the local bounds over
    all infinite places, assuming at least two of them are complex.

  FLT provenance, pinned `aa2d8b3`:
  `Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_forall_whittakerCoefficient_diagOne_mul_eq_sum_mul_of_isComplex_of_glArch_eq_one.lean` and `P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_forall_whittakerCoefficient_diagOne_mul_eq_sum_mul_of_isComplex_of_glArch_eq_one.lean`.
  `Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_norm_whittakerCoefficient_diagOne_mul_le_min_norm_infinitePlace_rpow_of_isComplex_of_glArch_eq_one.lean` and `P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_norm_whittakerCoefficient_diagOne_mul_le_min_norm_infinitePlace_rpow_of_isComplex_of_glArch_eq_one.lean`.
  `Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_norm_whittakerCoefficient_diagOne_mul_le_prod_norm_infinitePlace_rpow_mul_min_rpow_of_forall_hasArchCharacterAt_of_two_le_card_isComplex_of_glArch_eq_one.lean` and `P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_norm_whittakerCoefficient_diagOne_mul_le_prod_norm_infinitePlace_rpow_mul_min_rpow_of_forall_hasArchCharacterAt_of_two_le_card_isComplex_of_glArch_eq_one.lean`.

  ## Port deltas

  Proof-side only; no binder, hypothesis, conclusion, name or namespace is changed.

  * `Finset.prod_le_one (nonneg) (le_one)` (`S_…le_min_norm…` :55) is `Finset.prod_le_one₀`: v4.34
    splits the `≤ 1` product lemma on `MulLeftMono`, which fails for `ℝ`.
  * Four sites — `S_…eq_sum_mul…` :135, :142 and `S_…le_min_norm…` :164, :171 — rewrite
    `archComplexLiftAt_mul_comm_of_glArch_eq_one hw _ hg` with the matrix argument still a
    metavariable.  v4.34's `rw` will not instantiate it from the goal ("Did not find an occurrence of
    the pattern"), so the lemma is bound in a `have` whose type gives the matrix, and the resulting
    equation is rewritten; the proof content is the pin's.
  * `simp only [hx']` in the five `x'`-transportation steps (`hxG'`, `hxZ'`, `hK₁'`, `hK₂'`, `hZ'`) is
    `simp only [hx', mul_assoc]`: the transport goal is `x s p ((γ * g') * g)` against the
    hypothesis's `x s p (γ * (g' * g))`.
  * `continuous_rightTranslate K hyc g` (`S_…prod_norm…` :145, :154) is written fully qualified: a
    second `continuous_rightTranslate` lives under `AutomorphicForm.ArchCxGL`, which the pin's
    `p2m_open` does not surface but this module's `open AutomorphicForm` does.
  * `pure_translate` is placed after rows 1–2 (the pin has it in a separate file): its `hcu`/`hcx`
    premises are this module's rows 1–2.  Row 3 is the pin's `solution`, plus `have _ := h2` — the
    pin's `two_le_card_isComplex` hypothesis is not used by `pure_translate`, and the row keeps it.
  * `whittakerCoefficient_mul_right` is not restated: the port's public
    `AutomorphicForm.Su2KType.whittakerCoefficient_mul_right` (`Adelic/WhittakerDiagOneBound.lean`) is
    the same theorem at the same statement, and the translation steps use the
    `Translate.whittakerCoefficient_comp_mul_right` direction (`Eq.symm` of it).

  spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_forall_whittakerCoefficient_diagOne_mul_eq_sum_mul_of_isComplex_of_glArch_eq_one.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_forall_whittakerCoefficient_diagOne_mul_eq_sum_mul_of_isComplex_of_glArch_eq_one.lean
  spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_norm_whittakerCoefficient_diagOne_mul_le_min_norm_infinitePlace_rpow_of_isComplex_of_glArch_eq_one.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_norm_whittakerCoefficient_diagOne_mul_le_min_norm_infinitePlace_rpow_of_isComplex_of_glArch_eq_one.lean
  spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_norm_whittakerCoefficient_diagOne_mul_le_prod_norm_infinitePlace_rpow_mul_min_rpow_of_forall_hasArchCharacterAt_of_two_le_card_isComplex_of_glArch_eq_one.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_norm_whittakerCoefficient_diagOne_mul_le_prod_norm_infinitePlace_rpow_mul_min_rpow_of_forall_hasArchCharacterAt_of_two_le_card_isComplex_of_glArch_eq_one.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.Covering
public import FLTForHuman.AutomorphicForm.Adelic.WindowedSiegel.CentreCutSet
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.Constituent
public import FLTForHuman.NumberTheory.AdelicLevel.Level
public import FLTForHuman.NumberTheory.AdelicLevel.HeckeGen
public import FLTForHuman.NumberTheory.AdelicBox
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CasimirEigenvalue
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutSu2StringDecomposition
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CasimirBounds
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CasimirTrichotomy
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutCoreHypotheses
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerCoefficient
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerDiagOneBound
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerDiagOneSu2
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerTorusDecay
public import FLTForHuman.NumberTheory.StandardAddChar.GlobalAndInfinite

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open NumberField NumberField.AdelicLevel NumberField.AdelicBox
open AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering IsDedekindDomain
open AutomorphicForm.CuspidalConstituent

noncomputable section

namespace CutWhittakerComplex

/- Translation by an element whose archimedean and finite components are both trivial: it commutes
with the Whittaker coefficient, with the archimedean flow derivatives and their iterates, and it
preserves a pure-weight character.  This is the engine the pin's three torus-decay `S_` files carry
byte-for-byte; it is written once here and the torus-decay module imports it. -/
namespace Translate

variable {K : Type} [Field K] [NumberField K]

theorem mul_comm_of_glArch_eq_one_of_glFin_eq_one {a b : AdelicGL2 (𝓞 K) K} (ha : glArch (𝓞 K) K a = 1)
    (hb : glFin (𝓞 K) K b = 1) : a * b = b * a :=
  eq_of_glArch_eq_of_glFin_eq (F := K) (by rw [map_mul, map_mul, ha, one_mul, mul_one])
    (by rw [map_mul, map_mul, hb, mul_one, one_mul])

theorem adelicArchGLInclAt_mul_comm_of_glArch_eq_one (w : InfinitePlace K) (r : GL (Fin 2) w.Completion)
    {k : AdelicGL2 (𝓞 K) K} (hk : glArch (𝓞 K) K k = 1) :
    adelicArchGLInclAt K w r * k = k * adelicArchGLInclAt K w r := by
  refine eq_of_glArch_eq_of_glFin_eq (F := K) ?_ ?_
  · rw [map_mul, map_mul, hk, mul_one, one_mul]
  · rw [map_mul, map_mul, adelicArchGLInclAt, MonoidHom.comp_apply, glFin_adelicArchGLIncl,
      mul_one, one_mul]

theorem whittakerCoefficient_comp_mul_right (pins : CarrierPins K) (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ)
    (φ : AdelicGL2 (𝓞 K) K → ℂ) (α : K) (k h : AdelicGL2 (𝓞 K) K) :
    whittakerCoefficient K pins ψ (fun x => φ (x * k)) α h
      = whittakerCoefficient K pins ψ φ α (h * k) := by
  simp only [whittakerCoefficient, mul_assoc]

theorem foldr_archDerivAt_comp_mul_right {w : InfinitePlace K} (hw : w.IsReal) (l : List ArchDir)
    (φ : AdelicGL2 (𝓞 K) K → ℂ) {k : AdelicGL2 (𝓞 K) K} (hk : glArch (𝓞 K) K k = 1) :
    l.foldr (archDerivAt hw) (fun x => φ (x * k)) = fun x => l.foldr (archDerivAt hw) φ (x * k) := by
  induction l with
  | nil => rfl
  | cons d l ih => rw [List.foldr_cons, List.foldr_cons, ih, archDerivAt_comp_mul_right hw d _ hk]

theorem lop_comp_mul_right {w : InfinitePlace K} (hw : w.IsReal) (cc : ℂ)
    (φ : AdelicGL2 (𝓞 K) K → ℂ) {k : AdelicGL2 (𝓞 K) K} (hk : glArch (𝓞 K) K k = 1) :
    (fun z : AdelicGL2 (𝓞 K) K → ℂ =>
          archDerivAt hw .H z - cc • (archDerivAt hw .E z + archDerivAt hw .Fm z))
        (fun x => φ (x * k)) =
      fun x => (fun z : AdelicGL2 (𝓞 K) K → ℂ =>
          archDerivAt hw .H z - cc • (archDerivAt hw .E z + archDerivAt hw .Fm z)) φ (x * k) := by
  simp only [archDerivAt_comp_mul_right hw _ φ hk]
  funext x
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]

theorem iterate_lop_comp_mul_right {w : InfinitePlace K} (hw : w.IsReal) (cc : ℂ) (n : ℕ)
    (φ : AdelicGL2 (𝓞 K) K → ℂ) {k : AdelicGL2 (𝓞 K) K} (hk : glArch (𝓞 K) K k = 1) :
    (fun z : AdelicGL2 (𝓞 K) K → ℂ =>
          archDerivAt hw .H z - cc • (archDerivAt hw .E z + archDerivAt hw .Fm z))^[n]
        (fun x => φ (x * k)) =
      fun x => ((fun z : AdelicGL2 (𝓞 K) K → ℂ =>
          archDerivAt hw .H z - cc • (archDerivAt hw .E z + archDerivAt hw .Fm z))^[n] φ) (x * k) := by
  have h : Function.Semiconj (fun ψ : AdelicGL2 (𝓞 K) K → ℂ => fun x => ψ (x * k))
      (fun z : AdelicGL2 (𝓞 K) K → ℂ =>
          archDerivAt hw .H z - cc • (archDerivAt hw .E z + archDerivAt hw .Fm z))
      (fun z : AdelicGL2 (𝓞 K) K → ℂ =>
          archDerivAt hw .H z - cc • (archDerivAt hw .E z + archDerivAt hw .Fm z)) := by
    intro ψ
    exact (lop_comp_mul_right hw cc ψ hk).symm
  exact ((h.iterate_right n) φ).symm

theorem hasArchCharacterAt₀_comp_mul_right (w : InfinitePlace K)
    (χ : rowIsometrySubgroup₀ w.Completion →* ℂˣ)
    {φ : AdelicGL2 (𝓞 K) K → ℂ} (hφ : HasArchCharacterAt₀ K w χ φ)
    {k : AdelicGL2 (𝓞 K) K} (hk : glArch (𝓞 K) K k = 1) :
    HasArchCharacterAt₀ K w χ (fun x => φ (x * k)) := by
  intro r g
  show φ (g * adelicArchGLInclAt K w (r : GL (Fin 2) w.Completion) * k) = (χ r : ℂ) * φ (g * k)
  rw [mul_assoc, adelicArchGLInclAt_mul_comm_of_glArch_eq_one w _ hk, ← mul_assoc]
  exact hφ r (g * k)

end Translate

end CutWhittakerComplex

/- ## The complex-place engine (rows 1 and 2)

  The two complex-place `S_` files carry these two helpers byte-for-byte; they are written once
  here.  Both are `private`: no module outside this one consumes them (order C's torus-decay module
  imports the `CutWhittakerComplex.Translate` block only), so they add nothing to the public
  statement surface.

  The pin's third helper `whittakerCoefficient_mul_right` is **not** restated: the port's public
  `AutomorphicForm.Su2KType.whittakerCoefficient_mul_right` (`Adelic/WhittakerDiagOneBound.lean:336`)
  is the same theorem at the same statement, so it is imported by use; the translation steps below
  use the `CutWhittakerComplex.Translate.whittakerCoefficient_comp_mul_right` direction (the two are
  `Eq.symm` of each other). -/

private theorem foldr_archDerivAtComplex_comp_mul_right {K : Type} [Field K] [NumberField K]
    {w : InfinitePlace K} (hw : w.IsComplex) (l : List ArchDirComplex)
    (φ : AdelicGL2 (𝓞 K) K → ℂ) {k : AdelicGL2 (𝓞 K) K} (hk : glArch (𝓞 K) K k = 1) :
    l.foldr (archDerivAtComplex hw) (fun h => φ (h * k)) =
      fun h => (l.foldr (archDerivAtComplex hw) φ) (h * k) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    simp only [List.foldr_cons]
    rw [ih, archDerivAtComplex_comp_mul_right hw d _ hk]

private theorem prod_min_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (hf : ∀ i, 0 < f i) (i : ι) : ∏ j, min (f j) 1 ≤ f i := by
  calc ∏ j, min (f j) 1 = min (f i) 1 * ∏ j ∈ Finset.univ.erase i, min (f j) 1 :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    _ ≤ min (f i) 1 * 1 := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun j _ => ?_) fun j _ => min_le_right _ _) ?_
        · exact le_min (hf j).le zero_le_one
        · exact le_min (hf i).le zero_le_one
    _ ≤ f i := by rw [mul_one]; exact min_le_left _ _

theorem AutomorphicForm.CuspidalConstituent.exists_forall_whittakerCoefficient_diagOne_mul_eq_sum_mul_of_isComplex_of_glArch_eq_one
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
    (w : InfinitePlace K) (hw : w.IsComplex)
    (g : AdelicGL2 (𝓞 K) K) (hg : glArch (𝓞 K) K g = 1) :
    ∃ (d : ℕ) (φ : Fin d → w.Completion → ℂ),
      ∀ b : (AdeleRing (𝓞 K) K)ˣ, ((b : AdeleRing (𝓞 K) K)).2 = 1 → ∃ cb : Fin d → ℂ,
        ∀ a : (AdeleRing (𝓞 K) K)ˣ, ((a : AdeleRing (𝓞 K) K)).2 = 1 →
          (∀ w' : InfinitePlace K, w' ≠ w → ((a : AdeleRing (𝓞 K) K)).1 w' = ((b : AdeleRing (𝓞 K) K)).1 w') →
          whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) y 1
              (diagOne a * g) = ∑ k, cb k * φ k (((a : AdeleRing (𝓞 K) K)).1 w) := by
  classical
  have hψc : Continuous (NumberField.StandardAddChar.stdAddChar K) :=
    (NumberField.StandardAddChar.isGlobalAddChar_stdAddChar K).continuous
  by_cases hy0 : y = 0
  · refine ⟨0, fun k => Fin.elim0 k, fun b _ => ⟨fun k => Fin.elim0 k, fun a _ _ => ?_⟩⟩
    subst hy0
    have h := AutomorphicForm.whittakerCoefficient_sum_smul_of_continuous K
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
      (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
      (NumberField.StandardAddChar.stdAddChar K) hψc 0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
      (fun j => Fin.elim0 j) 1 (diagOne a * g)
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact h
  have hX : V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys ≠ ⊥ := by
    intro h
    exact hy0 ((Submodule.eq_bot_iff _).mp h y hy)
  obtain ⟨lam, lam', hlam⟩ :=
    AutomorphicForm.CuspidalConstituent.exists_forall_isArchSmoothAtComplex_and_archCasimirAtComplex_eq_smul_of_isCuspConstituent
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys hX w hw
  obtain ⟨m, n, x, coef, E₁, E₂, hsum, hS⟩ :=
    AutomorphicForm.CuspidalConstituent.exists_eq_sum_su2String_highestWeight_of_mem_cut_of_isComplex
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys hX w hw y hy w₀ hξ lam lam' hlam
  have hstr : ∀ s : Fin m, ∃ φ : Fin (n s + 1) → w.Completion → ℂ,
      ∀ b : (AdeleRing (𝓞 K) K)ˣ, ((b : AdeleRing (𝓞 K) K)).2 = 1 → ∃ cb : ℂ, ∀ p : Fin (n s + 1),
        ∀ a : (AdeleRing (𝓞 K) K)ˣ, ((a : AdeleRing (𝓞 K) K)).2 = 1 →
          (∀ w' : InfinitePlace K, w' ≠ w → ((a : AdeleRing (𝓞 K) K)).1 w' = ((b : AdeleRing (𝓞 K) K)).1 w') →
          whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (x s p) 1 (diagOne a * g) = cb * φ p (((a : AdeleRing (𝓞 K) K)).1 w) := by
    intro s
    obtain ⟨hmem, hne, hchar, hHW, hJ, hxc, hxG, hxZ, hreg, hwt, hE₁0, hE₂0, hE₁', hE₂', hK₁, hK₂, hcas, hgr⟩ :=
      hS s
    set x' : Fin (n s + 1) → (AdelicGL2 (𝓞 K) K → ℂ) := fun p h => x s p (h * g) with hx'
    have hxc' : ∀ p, Continuous (x' p) := fun p => (hxc p).comp (continuous_mul_const g)
    have hxG' : ∀ p (γ : GL (Fin 2) K) (g' : AdelicGL2 (𝓞 K) K), x' p (globalPoints (𝓞 K) K γ * g') = x' p g' := by
      intro p γ g'; simp only [hx', mul_assoc]; exact hxG p γ (g' * g)
    have hxZ' : ∀ p (z : (AdeleRing (𝓞 K) K)ˣ) (g' : AdelicGL2 (𝓞 K) K),
        x' p (centralScalar (𝓞 K) K z * g') = ((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ) * x' p g' := by
      intro p z g'; simp only [hx', mul_assoc]; exact hxZ p z (g' * g)
    have hreg' : ∀ p (l : List ArchDirComplex),
        IsArchSmoothAtComplex hw (l.foldr (archDerivAtComplex hw) (x' p)) ∧
          Continuous (l.foldr (archDerivAtComplex hw) (x' p)) := by
      intro p l
      have hf : l.foldr (archDerivAtComplex hw) (x' p) =
          fun h => (l.foldr (archDerivAtComplex hw) (x s p)) (h * g) :=
        foldr_archDerivAtComplex_comp_mul_right hw l (x s p) hg
      rw [hf]
      exact ⟨(hreg p l).1.comp_mul_right hg, (hreg p l).2.comp (continuous_mul_const g)⟩
    have hwt' : ∀ p : Fin (n s + 1), HasCircleWeightAt hw ((n s : ℤ) - 2 * (p : ℕ)) (x' p) := fun p =>
      (hwt p).comp_mul_right hg
    have hK₁' : ∀ (p : Fin (n s + 1)) (r : ℝ) (g' : AdelicGL2 (𝓞 K) K),
        x' p (g' * archComplexLiftAt hw !![(Real.cos r : ℂ), -(Real.sin r : ℂ); (Real.sin r : ℂ), (Real.cos r : ℂ)]) =
          ∑ p' : Fin (n s + 1), E₁ s r p' p * x' p' g' := by
      intro p r g'
      simp only [hx']
      have hM : archComplexLiftAt hw !![(Real.cos r : ℂ), -(Real.sin r : ℂ); (Real.sin r : ℂ), (Real.cos r : ℂ)] * g =
          g * archComplexLiftAt hw !![(Real.cos r : ℂ), -(Real.sin r : ℂ); (Real.sin r : ℂ), (Real.cos r : ℂ)] :=
        archComplexLiftAt_mul_comm_of_glArch_eq_one hw _ hg
      rw [mul_assoc, hM, ← mul_assoc]
      exact hK₁ p r (g' * g)
    have hK₂' : ∀ (p : Fin (n s + 1)) (r : ℝ) (g' : AdelicGL2 (𝓞 K) K),
        x' p (g' * archComplexLiftAt hw !![(Real.cos r : ℂ), (Real.sin r : ℂ) * Complex.I; (Real.sin r : ℂ) * Complex.I, (Real.cos r : ℂ)]) =
          ∑ p' : Fin (n s + 1), E₂ s r p' p * x' p' g' := by
      intro p r g'
      simp only [hx']
      have hM : archComplexLiftAt hw !![(Real.cos r : ℂ), (Real.sin r : ℂ) * Complex.I; (Real.sin r : ℂ) * Complex.I, (Real.cos r : ℂ)] * g =
          g * archComplexLiftAt hw !![(Real.cos r : ℂ), (Real.sin r : ℂ) * Complex.I; (Real.sin r : ℂ) * Complex.I, (Real.cos r : ℂ)] :=
        archComplexLiftAt_mul_comm_of_glArch_eq_one hw _ hg
      rw [mul_assoc, hM, ← mul_assoc]
      exact hK₂ p r (g' * g)
    have hcas' : ∀ p, archCasimirAtComplex hw (x' p) = lam • x' p ∧
        archCasimirBarAtComplex hw (x' p) = lam' • x' p := by
      intro p
      refine ⟨?_, ?_⟩
      · rw [show x' p = fun h => x s p (h * g) from rfl, archCasimirAtComplex_comp_mul_right hw _ hg,
          (hcas p).1]; rfl
      · rw [show x' p = fun h => x s p (h * g) from rfl, archCasimirBarAtComplex_comp_mul_right hw _ hg,
          (hcas p).2]; rfl
    have hgr' : ∀ p, ∃ C₀ : ℝ, ∀ g' : AdelicGL2 (𝓞 K) K,
        ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (x' p) 1 (g')‖ ≤
          C₀ * NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g') ^ (w₀ / 2) := by
      intro p
      obtain ⟨C₀, hC₀⟩ := hgr p
      refine ⟨C₀ * NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (w₀ / 2),
        fun g' => ?_⟩
      rw [show x' p = fun h => x s p (h * g) from rfl,
        CutWhittakerComplex.Translate.whittakerCoefficient_comp_mul_right]
      refine (hC₀ (g' * g)).trans (le_of_eq ?_)
      rw [map_mul, NumberField.TateGlobal.ideleNorm_mul,
        Real.mul_rpow (NumberField.TateGlobal.ideleNorm_pos _).le (NumberField.TateGlobal.ideleNorm_pos _).le]
      ring
    obtain ⟨φ, hφ⟩ :=
      AutomorphicForm.exists_forall_whittakerCoefficient_diagOne_eq_mul_of_isComplex_of_su2String K
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        ξ w₀ hξ w hw (n s) x' hxc' hxG' hxZ' hreg' hwt' (E₁ s) (E₂ s) hE₁0 hE₂0 hE₁' hE₂' hK₁' hK₂'
        lam lam' hcas' hgr'
    refine ⟨φ, fun b hb => ?_⟩
    obtain ⟨cb, hcb⟩ := hφ b hb
    refine ⟨cb, fun p a ha hab => ?_⟩
    have h := hcb p a ha hab
    rwa [show x' p = fun h => x s p (h * g) from rfl,
      CutWhittakerComplex.Translate.whittakerCoefficient_comp_mul_right] at h
  choose φs hφs using hstr

  set σ : Fin (∑ s : Fin m, (n s + 1)) ≃ (Σ s : Fin m, Fin (n s + 1)) := finSigmaFinEquiv.symm with hσ
  refine ⟨∑ s : Fin m, (n s + 1), fun k t => φs (σ k).1 (σ k).2 t, fun b hb => ?_⟩
  choose cbs hcbs using fun s => hφs s b hb
  refine ⟨fun k => coef (σ k).1 (σ k).2 * cbs (σ k).1, fun a ha hab => ?_⟩

  have hlin : whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) y 1 (diagOne a * g) =
      ∑ s : Fin m, ∑ p : Fin (n s + 1), coef s p * whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (x s p) 1 (diagOne a * g) := by
    have hin : ∀ s : Fin m, whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (fun h => ∑ p : Fin (n s + 1), coef s p * x s p h) 1 (diagOne a * g) =
        ∑ p : Fin (n s + 1), coef s p * whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (x s p) 1 (diagOne a * g) := fun s =>
      AutomorphicForm.whittakerCoefficient_sum_smul_of_continuous K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (NumberField.StandardAddChar.stdAddChar K) hψc (n s + 1) (x s) (fun p => (hS s).2.2.2.2.2.1 p) (coef s) 1 (diagOne a * g)
    have hy' : y = fun h => ∑ s : Fin m, (1 : ℂ) * (fun h => ∑ p : Fin (n s + 1), coef s p * x s p h) h := by
      funext h
      rw [hsum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    have hout := AutomorphicForm.whittakerCoefficient_sum_smul_of_continuous K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (NumberField.StandardAddChar.stdAddChar K) hψc m (fun s => fun h => ∑ p : Fin (n s + 1), coef s p * x s p h)
        (fun s => continuous_finsetSum _ fun p _ => continuous_const.mul ((hS s).2.2.2.2.2.1 p)) (fun _ => 1) 1 (diagOne a * g)
    rw [hy', hout]
    simp only [one_mul, hin]
  rw [hlin]

  have hterm : ∀ (s : Fin m) (p : Fin (n s + 1)),
      coef s p * whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (x s p) 1 (diagOne a * g) =
        coef s p * cbs s * φs s p (((a : AdeleRing (𝓞 K) K)).1 w) := by
    intro s p
    rw [hcbs s p a ha hab, mul_assoc]
  simp_rw [hterm]
  calc ∑ s : Fin m, ∑ p : Fin (n s + 1), coef s p * cbs s * φs s p (((a : AdeleRing (𝓞 K) K)).1 w)
      = ∑ q : (Σ s : Fin m, Fin (n s + 1)), coef q.1 q.2 * cbs q.1 * φs q.1 q.2 (((a : AdeleRing (𝓞 K) K)).1 w) :=
        (Fintype.sum_sigma (fun q : (Σ s : Fin m, Fin (n s + 1)) =>
          coef q.1 q.2 * cbs q.1 * φs q.1 q.2 (((a : AdeleRing (𝓞 K) K)).1 w))).symm
    _ = ∑ k : Fin (∑ s : Fin m, (n s + 1)), coef (σ k).1 (σ k).2 * cbs (σ k).1 * φs (σ k).1 (σ k).2 (((a : AdeleRing (𝓞 K) K)).1 w) :=
        (Equiv.sum_comp σ (fun q : (Σ s : Fin m, Fin (n s + 1)) =>
          coef q.1 q.2 * cbs q.1 * φs q.1 q.2 (((a : AdeleRing (𝓞 K) K)).1 w))).symm

theorem AutomorphicForm.CuspidalConstituent.exists_norm_whittakerCoefficient_diagOne_mul_le_min_norm_infinitePlace_rpow_of_isComplex_of_glArch_eq_one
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
    (w : InfinitePlace K) (hw : w.IsComplex)
    (b : (AdeleRing (𝓞 K) K)ˣ) (hb : ((b : AdeleRing (𝓞 K) K)).2 = 1)
    (g : AdelicGL2 (𝓞 K) K) (hg : glArch (𝓞 K) K g = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ,
      ∀ a : (AdeleRing (𝓞 K) K)ˣ, ((a : AdeleRing (𝓞 K) K)).2 = 1 →
        (∀ w' : InfinitePlace K, w' ≠ w → ((a : AdeleRing (𝓞 K) K)).1 w' = ((b : AdeleRing (𝓞 K) K)).1 w') →
        ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) y 1
              (diagOne a * g)‖ ≤ C * ‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
            (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δ := by
  classical
  have hψc : Continuous (NumberField.StandardAddChar.stdAddChar K) :=
    (NumberField.StandardAddChar.isGlobalAddChar_stdAddChar K).continuous
  by_cases hy0 : y = 0
  · refine ⟨1, one_pos, 0, fun a _ _ => ?_⟩
    subst hy0
    have h0 : whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (0 : AdelicGL2 (𝓞 K) K → ℂ) 1 (diagOne a * g) = 0 := by
      have h := AutomorphicForm.whittakerCoefficient_sum_smul_of_continuous K
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (NumberField.StandardAddChar.stdAddChar K) hψc 0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
        (fun j => Fin.elim0 j) 1 (diagOne a * g)
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h
      exact h
    rw [h0, norm_zero]; positivity
  have hX : V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys ≠ ⊥ := by
    intro h
    exact hy0 ((Submodule.eq_bot_iff _).mp h y hy)
  obtain ⟨lam, lam', hlam⟩ :=
    AutomorphicForm.CuspidalConstituent.exists_forall_isArchSmoothAtComplex_and_archCasimirAtComplex_eq_smul_of_isCuspConstituent
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys hX w hw
  obtain ⟨hU, hZ0⟩ :=
    AutomorphicForm.CuspidalConstituent.casimirBar_eq_conj_and_sl2Invariant_of_casimir_eq_zero_of_isCuspConstituent_of_isComplex
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys hX w hw w₀ hξ lam lam' hlam
  obtain ⟨m, n, x, coef, E₁, E₂, hsum, hS⟩ :=
    AutomorphicForm.CuspidalConstituent.exists_eq_sum_su2String_highestWeight_of_mem_cut_of_isComplex
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys hX w hw y hy w₀ hξ lam lam' hlam
  have hUNIT : ∀ s : Fin m, lam' = lam → lam.im = 0 →
      n s = 0 ∨ -(((n s : ℝ) ^ 2 + 4 * (n s : ℝ)) / 16) < lam.re := by
    intro s _ _
    by_cases hns : n s = 0
    · exact Or.inl hns
    · right
      obtain ⟨hmem, hne, -, hHW, hJ, -⟩ := hS s
      have h5 :=
        AutomorphicForm.CuspidalConstituent.neg_le_casimir_re_of_highestWeight_of_isCuspConstituent_of_isComplex
          K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys hX w hw w₀ hξ lam lam' hlam
          (n s) N hN tys (x s 0) (hmem 0) hne hHW hJ
      have hn1 : (1 : ℝ) ≤ (n s : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hns
      nlinarith [h5, hn1]
  have hstr : ∀ s : Fin m, ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ p : Fin (n s + 1),
      ∀ a : (AdeleRing (𝓞 K) K)ˣ, ((a : AdeleRing (𝓞 K) K)).2 = 1 →
        (∀ w' : InfinitePlace K, w' ≠ w → ((a : AdeleRing (𝓞 K) K)).1 w' = ((b : AdeleRing (𝓞 K) K)).1 w') →
        ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (x s p) 1 (diagOne a * g)‖ ≤
          C * ‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
            (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δ := by
    intro s
    obtain ⟨hmem, hne, hchar, hHW, hJ, hxc, hxG, hxZ, hreg, hwt, hE₁0, hE₂0, hE₁', hE₂', hK₁, hK₂, hcas, hgr⟩ :=
      hS s
    set x' : Fin (n s + 1) → (AdelicGL2 (𝓞 K) K → ℂ) := fun p h => x s p (h * g) with hx'
    have hxc' : ∀ p, Continuous (x' p) := fun p => (hxc p).comp (continuous_mul_const g)
    have hxG' : ∀ p (γ : GL (Fin 2) K) (g' : AdelicGL2 (𝓞 K) K), x' p (globalPoints (𝓞 K) K γ * g') = x' p g' := by
      intro p γ g'; simp only [hx', mul_assoc]; exact hxG p γ (g' * g)
    have hxZ' : ∀ p (z : (AdeleRing (𝓞 K) K)ˣ) (g' : AdelicGL2 (𝓞 K) K),
        x' p (centralScalar (𝓞 K) K z * g') = ((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ) * x' p g' := by
      intro p z g'; simp only [hx', mul_assoc]; exact hxZ p z (g' * g)
    have hreg' : ∀ p (l : List ArchDirComplex),
        IsArchSmoothAtComplex hw (l.foldr (archDerivAtComplex hw) (x' p)) ∧
          Continuous (l.foldr (archDerivAtComplex hw) (x' p)) := by
      intro p l
      have hf : l.foldr (archDerivAtComplex hw) (x' p) =
          fun h => (l.foldr (archDerivAtComplex hw) (x s p)) (h * g) :=
        foldr_archDerivAtComplex_comp_mul_right hw l (x s p) hg
      rw [hf]
      exact ⟨(hreg p l).1.comp_mul_right hg, (hreg p l).2.comp (continuous_mul_const g)⟩
    have hwt' : ∀ p : Fin (n s + 1), HasCircleWeightAt hw ((n s : ℤ) - 2 * (p : ℕ)) (x' p) := fun p =>
      (hwt p).comp_mul_right hg
    have hK₁' : ∀ (p : Fin (n s + 1)) (r : ℝ) (g' : AdelicGL2 (𝓞 K) K),
        x' p (g' * archComplexLiftAt hw !![(Real.cos r : ℂ), -(Real.sin r : ℂ); (Real.sin r : ℂ), (Real.cos r : ℂ)]) =
          ∑ p' : Fin (n s + 1), E₁ s r p' p * x' p' g' := by
      intro p r g'
      simp only [hx']
      have hM : archComplexLiftAt hw !![(Real.cos r : ℂ), -(Real.sin r : ℂ); (Real.sin r : ℂ), (Real.cos r : ℂ)] * g =
          g * archComplexLiftAt hw !![(Real.cos r : ℂ), -(Real.sin r : ℂ); (Real.sin r : ℂ), (Real.cos r : ℂ)] :=
        archComplexLiftAt_mul_comm_of_glArch_eq_one hw _ hg
      rw [mul_assoc, hM, ← mul_assoc]
      exact hK₁ p r (g' * g)
    have hK₂' : ∀ (p : Fin (n s + 1)) (r : ℝ) (g' : AdelicGL2 (𝓞 K) K),
        x' p (g' * archComplexLiftAt hw !![(Real.cos r : ℂ), (Real.sin r : ℂ) * Complex.I; (Real.sin r : ℂ) * Complex.I, (Real.cos r : ℂ)]) =
          ∑ p' : Fin (n s + 1), E₂ s r p' p * x' p' g' := by
      intro p r g'
      simp only [hx']
      have hM : archComplexLiftAt hw !![(Real.cos r : ℂ), (Real.sin r : ℂ) * Complex.I; (Real.sin r : ℂ) * Complex.I, (Real.cos r : ℂ)] * g =
          g * archComplexLiftAt hw !![(Real.cos r : ℂ), (Real.sin r : ℂ) * Complex.I; (Real.sin r : ℂ) * Complex.I, (Real.cos r : ℂ)] :=
        archComplexLiftAt_mul_comm_of_glArch_eq_one hw _ hg
      rw [mul_assoc, hM, ← mul_assoc]
      exact hK₂ p r (g' * g)
    have hcas' : ∀ p, archCasimirAtComplex hw (x' p) = lam • x' p ∧
        archCasimirBarAtComplex hw (x' p) = lam' • x' p := by
      intro p
      refine ⟨?_, ?_⟩
      · rw [show x' p = fun h => x s p (h * g) from rfl, archCasimirAtComplex_comp_mul_right hw _ hg,
          (hcas p).1]; rfl
      · rw [show x' p = fun h => x s p (h * g) from rfl, archCasimirBarAtComplex_comp_mul_right hw _ hg,
          (hcas p).2]; rfl
    have hgr' : ∀ p, ∃ C₀ : ℝ, ∀ g' : AdelicGL2 (𝓞 K) K,
        ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (x' p) 1 (g')‖ ≤
          C₀ * NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g') ^ (w₀ / 2) := by
      intro p
      obtain ⟨C₀, hC₀⟩ := hgr p
      refine ⟨C₀ * NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (w₀ / 2),
        fun g' => ?_⟩
      rw [show x' p = fun h => x s p (h * g) from rfl,
        CutWhittakerComplex.Translate.whittakerCoefficient_comp_mul_right]
      refine (hC₀ (g' * g)).trans (le_of_eq ?_)
      rw [map_mul, NumberField.TateGlobal.ideleNorm_mul,
        Real.mul_rpow (NumberField.TateGlobal.ideleNorm_pos _).le (NumberField.TateGlobal.ideleNorm_pos _).le]
      ring
    have hZ' : lam = 0 → n s = 0 → ∀ (g'' : AdelicGL2 (𝓞 K) K) (h : GL (Fin 2) ℂ),
        Matrix.GeneralLinearGroup.det h = 1 → x' 0 (g'' * archComplexGLAt hw h) = x' 0 g'' := by
      intro hl hn g'' h hh
      simp only [hx']
      rw [mul_assoc, archComplexGLAt_mul_comm_of_glArch_eq_one hw h hg, ← mul_assoc]
      exact hZ0 hl N hN tys (x s 0) (hmem 0) (hchar hn) (g'' * g) h hh
    obtain ⟨δ, hδ, C, hC⟩ :=
      AutomorphicForm.exists_norm_whittakerCoefficient_diagOne_le_min_norm_rpow_of_isComplex_of_su2String K
        (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        ξ w₀ hξ w hw (n s) x' hxc' hxG' hxZ' hreg' hwt' (E₁ s) (E₂ s) hE₁0 hE₂0 hE₁' hE₂' hK₁' hK₂'
        lam lam' hcas' hgr' (by rw [hU]) (hUNIT s) hZ' b hb
    refine ⟨δ, hδ, C, fun p a ha hab => ?_⟩
    have h := hC p a ha hab
    rwa [show x' p = fun h => x s p (h * g) from rfl,
      CutWhittakerComplex.Translate.whittakerCoefficient_comp_mul_right] at h

  choose δs hδs Cs hCs using hstr
  refine ⟨∏ s, min (δs s) 1, Finset.prod_pos fun s _ => lt_min (hδs s) one_pos,
    ∑ s : Fin m, ∑ p : Fin (n s + 1), ‖coef s p‖ * max (Cs s) 0, fun a ha hab => ?_⟩
  have hapos : 0 < ‖((a : AdeleRing (𝓞 K) K)).1 w‖ := by
    refine norm_pos_iff.mpr fun h0 => ?_
    have h1 : (((a * a⁻¹ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).1 w = 1 := by
      rw [mul_inv_cancel]; rfl
    have h2 : (((a * a⁻¹ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).1 w =
        ((a : AdeleRing (𝓞 K) K)).1 w * (((a⁻¹ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K)).1 w := rfl
    rw [h2, h0, zero_mul] at h1
    exact zero_ne_one h1

  have hlin : whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) y 1 (diagOne a * g) =
      ∑ s : Fin m, ∑ p : Fin (n s + 1), coef s p * whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (x s p) 1 (diagOne a * g) := by
    have hin : ∀ s : Fin m, whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (fun h => ∑ p : Fin (n s + 1), coef s p * x s p h) 1 (diagOne a * g) =
        ∑ p : Fin (n s + 1), coef s p * whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (x s p) 1 (diagOne a * g) := fun s =>
      AutomorphicForm.whittakerCoefficient_sum_smul_of_continuous K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (NumberField.StandardAddChar.stdAddChar K) hψc (n s + 1) (x s) (fun p => (hS s).2.2.2.2.2.1 p) (coef s) 1 (diagOne a * g)
    have hy' : y = fun h => ∑ s : Fin m, (1 : ℂ) * (fun h => ∑ p : Fin (n s + 1), coef s p * x s p h) h := by
      funext h
      rw [hsum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    have hout := AutomorphicForm.whittakerCoefficient_sum_smul_of_continuous K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (NumberField.StandardAddChar.stdAddChar K) hψc m (fun s => fun h => ∑ p : Fin (n s + 1), coef s p * x s p h)
        (fun s => continuous_finsetSum _ fun p _ => continuous_const.mul ((hS s).2.2.2.2.2.1 p)) (fun _ => 1) 1 (diagOne a * g)
    rw [hy', hout]
    simp only [one_mul, hin]
  rw [hlin]

  have hterm : ∀ (s : Fin m) (p : Fin (n s + 1)),
      ‖coef s p * whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (x s p) 1 (diagOne a * g)‖ ≤
        ‖coef s p‖ * max (Cs s) 0 * (‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
          (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ (∏ s, min (δs s) 1)) := by
    intro s p
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (hCs s p a ha hab).trans ?_
    have hmin0 : 0 < min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖ := lt_min one_pos hapos
    have hmin1 : min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖ ≤ 1 := min_le_left _ _
    have hpow : (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δs s ≤
        (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ (∏ s, min (δs s) 1) :=
      Real.rpow_le_rpow_of_exponent_ge hmin0 hmin1 (prod_min_one_le δs hδs s)
    have hX : 0 ≤ ‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
        (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δs s :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hmin0.le _)
    calc Cs s * ‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
            (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δs s =
          Cs s * (‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
            (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δs s) := by ring
      _ ≤ max (Cs s) 0 * (‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
            (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δs s) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hX
      _ ≤ max (Cs s) 0 * (‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
            (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ (∏ s, min (δs s) 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (norm_nonneg _) _))
            (le_max_right _ _)
  calc ‖∑ s : Fin m, ∑ p : Fin (n s + 1), coef s p * whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (x s p) 1 (diagOne a * g)‖
      ≤ ∑ s : Fin m, ∑ p : Fin (n s + 1), ‖coef s p * whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) (x s p) 1 (diagOne a * g)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => norm_sum_le _ _)
    _ ≤ ∑ s : Fin m, ∑ p : Fin (n s + 1), ‖coef s p‖ * max (Cs s) 0 * (‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
          (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ (∏ s, min (δs s) 1)) :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun p _ => hterm s p
    _ = (∑ s : Fin m, ∑ p : Fin (n s + 1), ‖coef s p‖ * max (Cs s) 0) * ‖((a : AdeleRing (𝓞 K) K)).1 w‖ ^ ((w.mult : ℝ) * w₀ / 2) *
            (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ (∏ s, min (δs s) 1) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring


namespace CutWhittakerComplex

namespace Translate

variable {K : Type} [Field K] [NumberField K]

/-- The pin's `pure_translate`: the global `∏_w` bound for a pure-weight vector of the cut, obtained
from `WhittakerTorusDecay`'s single-vector bound applied after translating by an element whose
archimedean and finite components are both trivial.  It is the body of row 3 below, and it is the
engine the pin's `W5` file carries next to the eight translation helpers. -/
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
  obtain ⟨hyc, hyG, hyZ, hreg, ⟨C₀, hC₀⟩, lam, hcas, harch⟩ :=
    AutomorphicForm.CuspidalConstituent.coreHypotheses_of_mem_cut_of_forall_hasArchCharacterAt
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys y hy w₀ hξ nw hnw
  have hdet : ∀ h : AdelicGL2 (𝓞 K) K,
      NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det (h * g)) ^ (w₀ / 2) =
        NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (w₀ / 2) *
          NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det h) ^ (w₀ / 2) := fun h => by
    rw [map_mul, NumberField.TateGlobal.ideleNorm_mul,
      Real.mul_rpow (NumberField.TateGlobal.ideleNorm_pos _).le (NumberField.TateGlobal.ideleNorm_pos _).le,
      mul_comm]
  obtain ⟨δ, hδ, C, hC⟩ :=
    AutomorphicForm.exists_norm_whittakerCoefficient_diagOne_le_ideleNorm_rpow_of_pure_of_casimir_trichotomy_of_finite_span
      K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂) ξ w₀ hξ (fun h => y (h * g))
      (AutomorphicForm.CuspidalConstituent.continuous_rightTranslate K hyc g)
      (fun γ h => by show y (globalPoints (𝓞 K) K γ * h * g) = y (h * g); rw [mul_assoc, hyG])
      (fun z h => by
        show y (centralScalar (𝓞 K) K z * h * g) = ((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ) * y (h * g)
        rw [mul_assoc, hyZ])
      nw lam
      (fun v hv => CutWhittakerComplex.Translate.hasArchCharacterAt₀_comp_mul_right v _ (hnw v hv) hg)
      (fun v hv l => by
        rw [CutWhittakerComplex.Translate.foldr_archDerivAt_comp_mul_right hv l y hg]
        exact ⟨(hreg v hv l).1.comp_mul_right hg,
          AutomorphicForm.CuspidalConstituent.continuous_rightTranslate K (hreg v hv l).2 g⟩)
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
      (fun v hv b hb => by
        obtain ⟨δ, hδ, C, hC⟩ :=
          AutomorphicForm.CuspidalConstituent.exists_norm_whittakerCoefficient_diagOne_mul_le_min_norm_infinitePlace_rpow_of_isComplex_of_glArch_eq_one
            K c u d₁ d₂ T hc hd₁ hd hcov ξ N hN tys V hV y hy w₀ hξ v hv b hb g hg
        refine ⟨δ, hδ, C, fun a ha hab => ?_⟩
        rw [CutWhittakerComplex.Translate.whittakerCoefficient_comp_mul_right]
        exact hC a ha hab)
      (fun v hv => by
        obtain ⟨d, φ, hφ⟩ :=
          AutomorphicForm.CuspidalConstituent.exists_forall_whittakerCoefficient_diagOne_mul_eq_sum_mul_of_isComplex_of_glArch_eq_one
            K c u d₁ d₂ T hc hd₁ hd hcov ξ N hN tys V hV y hy w₀ hξ v hv g hg
        refine ⟨d, φ, fun b hb => ?_⟩
        obtain ⟨cb, hcb⟩ := hφ b hb
        exact ⟨cb, fun a ha hab => by
          rw [CutWhittakerComplex.Translate.whittakerCoefficient_comp_mul_right]; exact hcb a ha hab⟩)
  refine ⟨δ, hδ, C, fun a ha => ?_⟩
  have h := hC a ha
  rwa [CutWhittakerComplex.Translate.whittakerCoefficient_comp_mul_right] at h

end Translate

end CutWhittakerComplex

theorem AutomorphicForm.CuspidalConstituent.exists_norm_whittakerCoefficient_diagOne_mul_le_prod_norm_infinitePlace_rpow_mul_min_rpow_of_forall_hasArchCharacterAt_of_two_le_card_isComplex_of_glArch_eq_one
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
    (hpure : ∀ (w : InfinitePlace K) (hw : w.IsReal), ∃ n : ℤ, HasArchCharacterAt₀ K w (archWeightCharAt hw n) y)
    (h2 : ∃ w w' : InfinitePlace K, w ≠ w' ∧ w.IsComplex ∧ w'.IsComplex)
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
                (min 1 ‖((a : AdeleRing (𝓞 K) K)).1 w‖) ^ δ) := by
  -- the pin's `two_le_card_isComplex` hypothesis is not used by `pure_translate` (the pin's own
  -- `solution` passes only the pure-weight hypothesis); it is kept — the statement is the pin's —
  -- and mentioned here so the unused-variable linter stays quiet.
  have _ := h2
  exact CutWhittakerComplex.Translate.pure_translate K c u d₁ d₂ T hc hd₁ hd hcov ξ N hN tys V hV
    y hy w₀ hξ hpure g hg

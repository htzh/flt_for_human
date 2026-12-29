/-
  The Casimir eigenvalue's reality and non-negativity on a cuspidal constituent's cut.

  Two variants of one statement: for a vector of the cut (`archCutSubmodule`) of a cusp
  constituent, the archimedean Casimir eigenvalue `archCasimirAt` is real
  (`im = 0`), non-negative, and its constant part is non-zero — the spectral fact that makes the
  cut's Casimir block semibounded.  The `_of_forall_isReal` variant assumes every vector of the cut
  is real at the archimedean places; the `_of_forall_hasArchCharacterAt` variant assumes a
  character instead.  Both rest on the same engine (the two `S_` files share 104 lines), which is
  the reason they are homed together.

  FLT provenance, pinned `aa2d8b3`:
  `Theorems/Thm_AutomorphicForm_CuspidalConstituent_casimir_im_eq_zero_and_nonneg_and_lower_ne_zero_of_mem_cut_ofChar_of_forall_isReal.lean`
  and `…_of_forall_hasArchCharacterAt.lean` (each 1 declaration), with their `S_` sources
  `P2M/Sol/S_…` (454 lines each).

  ## Port deltas

  * The two pin `S_` files share 104 lines of Petersson engine byte-for-byte
    (`rightTranslate_one`, `left_invariant_and_continuous_of_mem_cuspKFiniteSubmodule`,
    `setIntegral_mul_conj_self_eq`, `setIntegral_norm_sq_nonneg`, `setIntegral_mul_conj_smul`,
    `setIntegral_smul_mul_conj`, `setIntegral_zero_fun`, `peterssonIntegral_zero_eq`,
    `setIntegral_norm_sq_ne_zero`), and the pin's `slab_around`.  Every one of them is **already a
    public declaration of the port** at `AutomorphicForm/Adelic/Cusp/CasimirBounds.lean` (the
    complex-place twin of this engine, byte-identical where the two places agree); the module
    imports them instead of transcribing a `private` copy (WO-PREAMBLE: a public port copy wins).
    The engine therefore occurs once in the tree, not twice — the point of the order is kept, the
    duplication is not re-created.
  * The pin's two `cut_package`s (`S_…isReal:104`, `S_…hasArchCharacterAt:104`) differ only in how
    the vector's archimedean character at `w` is obtained, so the port states the package once as
    `private CutData` (`cutData_mk`) with two entry points — `cutData_ofChar` (pin `:104`) and
    `cutData_ofHasArchCharacterAt` (pin twin `:104`) — and reads the character separately
    (`hasArchCharacterAt_of_mem_ofChar` for pin `:141`).
  * Consequently the pin's two `core`s (`:173`) and two `main`s (`:333`) are one `core_engine` and
    one `main_engine` here: their bodies differ *only* in the three package constructions and in the
    two membership facts of `lower y`/`raise y`, which are the arguments.
  * The pin's `attribute [-instance]` / `attribute [-simp]` prelude and its `P2M/Util` import are
    not transcribed (they are the pin's own build hygiene, not needed at `v4.34.0`), and neither is
    the pin's `open scoped ComplexConjugate` (this module states no `conj`).

  spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_casimir_im_eq_zero_and_nonneg_and_lower_ne_zero_of_mem_cut_ofChar_of_forall_isReal.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_casimir_im_eq_zero_and_nonneg_and_lower_ne_zero_of_mem_cut_ofChar_of_forall_isReal.lean
  spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_casimir_im_eq_zero_and_nonneg_and_lower_ne_zero_of_mem_cut_of_forall_hasArchCharacterAt.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_casimir_im_eq_zero_and_nonneg_and_lower_ne_zero_of_mem_cut_of_forall_hasArchCharacterAt.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.Covering
public import FLTForHuman.AutomorphicForm.Adelic.WindowedSiegel.CentreCutSet
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.Constituent
public import FLTForHuman.NumberTheory.AdelicLevel.Level
public import FLTForHuman.NumberTheory.AdelicLevel.HeckeGen
public import FLTForHuman.NumberTheory.AdelicBox
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutDerivBounds
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutWeightIterate
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutArchDerivatives
public import FLTForHuman.AutomorphicForm.Adelic.ArchCasimir
public import FLTForHuman.AutomorphicForm.Adelic.MeasurableFundamentalDomainCover
public import FLTForHuman.AutomorphicForm.Adelic.PeterssonSelfPairing
public import FLTForHuman.AutomorphicForm.Adelic.PeterssonSkewAdjunction
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.SlabVolume
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CasimirBounds

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open NumberField NumberField.AdelicLevel NumberField.AdelicBox NumberField.AdelicHaar
open NumberField.TateGlobal
open AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering IsDedekindDomain
open AutomorphicForm.CuspidalConstituent
open AutomorphicForm.CuspidalConstituent.CasimirBounds

noncomputable section

namespace CasimirReality

/-- The pin's production pins at the covering set of the cut. -/
private abbrev pinsOf (K : Type) [Field K] [NumberField K] (D : Set (AdelicGL2 (𝓞 K) K)) :=
  productionPinsOf K D (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
    (fun v => heckeGen (𝓞 K) K v) (adelicBox K)

/-- The pin's finite union of right translates of a centre-cut Siegel set. -/
private abbrev coverSet (K : Type) [Field K] [NumberField K] (c u d₁ d₂ : ℝ)
    (T : Finset (AdelicGL2 (𝓞 K) K)) : Set (AdelicGL2 (𝓞 K) K) :=
  ⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂

/-- The cut of the constituent: the level-invariant vectors of `V` carrying the archimedean type
`tys`. -/
private abbrev cutOf (K : Type) [Field K] [NumberField K] (D : Set (AdelicGL2 (𝓞 K) K))
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ)) (N : Ideal (𝓞 K)) (tys : ArchTypeFamily K) :
    Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ) :=
  V ⊓ levelInvariantSubmodule K (pinsOf K D) N ⊓ archCutSubmodule K tys

/-- What the pin's `cut_package` reads off a cut vector: left invariance, continuity, archimedean
smoothness, the continuity of its first and second archimedean derivatives, and a uniform bound on
all of them over every determinant-norm slab.  Only the archimedean character is left out, because
the two variants of the row obtain it in different ways. -/
private structure CutData (K : Type) [Field K] [NumberField K] {w : InfinitePlace K}
    (hw : w.IsReal) (x : AdelicGL2 (𝓞 K) K → ℂ) : Prop where
  left_inv : ∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), x (globalPoints (𝓞 K) K γ * g) = x g
  cont : Continuous x
  smooth : IsArchSmoothAt hw x
  cont_D1 : ∀ d : ArchDir, Continuous (archDerivAt hw d x)
  cont_D2 : ∀ d d' : ArchDir, Continuous (archDerivAt hw d (archDerivAt hw d' x))
  bdd : ∀ e₁ e₂ : ℝ, 0 < e₁ → e₁ < e₂ → ∃ B : ℝ, ∀ g : AdelicGL2 (𝓞 K) K,
    ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc e₁ e₂ →
    ‖x g‖ ≤ B ∧ (∀ d : ArchDir, ‖archDerivAt hw d x g‖ ≤ B) ∧
      (∀ d d' : ArchDir, ‖archDerivAt hw d (archDerivAt hw d' x) g‖ ≤ B)

/-- The package of a cut vector: everything of `CutData` except the archimedean character, which the
two variants supply separately (pin `S_…isReal:104`, twin `:104`). -/
private theorem cutData_mk
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (coverSet K c u d₁ d₂ T))
    (ξ : (pinsOf K (coverSet K c u d₁ d₂ T)).Z →* ℂˣ)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (pinsOf K (coverSet K c u d₁ d₂ T)) ξ V)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (tys : ArchTypeFamily K)
    (x : AdelicGL2 (𝓞 K) K → ℂ) (hx : x ∈ cutOf K (coverSet K c u d₁ d₂ T) V N tys)
    (w : InfinitePlace K) (hw : w.IsReal)
    (hbdd : ∀ e₁ e₂ : ℝ, 0 < e₁ → e₁ < e₂ → ∃ B : ℝ, ∀ g : AdelicGL2 (𝓞 K) K,
      ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc e₁ e₂ →
      ‖x g‖ ≤ B ∧ (∀ d : ArchDir, ‖archDerivAt hw d x g‖ ≤ B) ∧
        (∀ d d' : ArchDir, ‖archDerivAt hw d (archDerivAt hw d' x) g‖ ≤ B)) :
    CutData K hw x := by
  have hxV : x ∈ V := hx.1.1
  obtain ⟨hleft, hcont⟩ :=
    left_invariant_and_continuous_of_mem_cuspKFiniteSubmodule K _ ξ (hV.1.le hxV)
  have hS := fun l : List ArchDir =>
    AutomorphicForm.CuspidalConstituent.isArchSmoothAt_and_continuous_foldr_archDerivAt_of_mem_cut
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys x hx w hw l
  exact ⟨hleft, hcont, (hS []).1, fun d => (hS [d]).2, fun d d' => (hS [d, d']).2, hbdd⟩

/-- `cutData_mk` for the `_of_forall_isReal` variant: the bound is the pin's
`exists_forall_norm_archDerivAt_le_of_mem_cut_ofChar_of_forall_isReal`. -/
private theorem cutData_ofChar
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (coverSet K c u d₁ d₂ T))
    (ξ : (pinsOf K (coverSet K c u d₁ d₂ T)).Z →* ℂˣ)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (pinsOf K (coverSet K c u d₁ d₂ T)) ξ V)
    (w₀ : ℝ)
    (hξ : ∀ z : (AdeleRing (𝓞 K) K)ˣ, ‖((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ =
      ideleNorm K z ^ w₀)
    (hreal : ∀ v : InfinitePlace K, v.IsReal)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥)
    (χ : ∀ v : InfinitePlace K, rowIsometrySubgroup₀ v.Completion →* ℂˣ)
    (w : InfinitePlace K) (hw : w.IsReal) (n : ℤ) (hχ : χ w = archWeightCharAt hw n)
    (x : AdelicGL2 (𝓞 K) K → ℂ)
    (hx : x ∈ cutOf K (coverSet K c u d₁ d₂ T) V N (ArchTypeFamily.ofChar K χ)) :
    CutData K hw x :=
  cutData_mk K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN _ x hx w hw fun e₁ e₂ he₁ he =>
    AutomorphicForm.CuspidalConstituent.exists_forall_norm_archDerivAt_le_of_mem_cut_ofChar_of_forall_isReal
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV w₀ hξ hreal N hN χ w hw n hχ x hx e₁ e₂ he₁ he

/-- `cutData_mk` for the `_of_forall_hasArchCharacterAt` variant: the bound is the pin's
`exists_forall_norm_archDerivAt_le_of_mem_cut_of_forall_hasArchCharacterAt`. -/
private theorem cutData_ofHasArchCharacterAt
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (coverSet K c u d₁ d₂ T))
    (ξ : (pinsOf K (coverSet K c u d₁ d₂ T)).Z →* ℂˣ)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (pinsOf K (coverSet K c u d₁ d₂ T)) ξ V)
    (w₀ : ℝ)
    (hξ : ∀ z : (AdeleRing (𝓞 K) K)ˣ, ‖((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ =
      ideleNorm K z ^ w₀)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (tys : ArchTypeFamily K)
    (w : InfinitePlace K) (hw : w.IsReal)
    (x : AdelicGL2 (𝓞 K) K → ℂ) (hx : x ∈ cutOf K (coverSet K c u d₁ d₂ T) V N tys)
    (hpure : ∀ (v : InfinitePlace K) (hv : v.IsReal), ∃ m : ℤ, HasArchCharacterAt₀ K v (archWeightCharAt hv m) x)
    (n : ℤ) (hxn : HasArchCharacterAt₀ K w (archWeightCharAt hw n) x) :
    CutData K hw x :=
  cutData_mk K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys x hx w hw fun e₁ e₂ he₁ he =>
    AutomorphicForm.CuspidalConstituent.exists_forall_norm_archDerivAt_le_of_mem_cut_of_forall_hasArchCharacterAt
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV w₀ hξ N hN tys w hw x hx hpure n hxn e₁ e₂ he₁ he

/-- The archimedean character of a vector of the cut cut out by a character family (pin `:141`). -/
private theorem hasArchCharacterAt_of_mem_ofChar
    (K : Type) [Field K] [NumberField K]
    {χ : ∀ v : InfinitePlace K, rowIsometrySubgroup₀ v.Completion →* ℂˣ}
    {w : InfinitePlace K} {hw : w.IsReal} {n : ℤ} (hχ : χ w = archWeightCharAt hw n)
    {x : AdelicGL2 (𝓞 K) K → ℂ}
    (hx : x ∈ archCutSubmodule K (ArchTypeFamily.ofChar K χ)) :
    HasArchCharacterAt₀ K w (archWeightCharAt hw n) x := by
  have h := (AutomorphicForm.mem_archCutSubmodule_ofChar_iff K χ x).mp hx w
  rwa [hχ] at h

/-- A uniform bound for two vectors is a uniform bound for the pair, at the larger constant
(pin `:260` `bnd2`). -/
private theorem bnd_pair
    (K : Type) [Field K] [NumberField K]
    {w : InfinitePlace K} {hw : w.IsReal} {e₁ e₂ : ℝ}
    {x₁ x₂ : AdelicGL2 (𝓞 K) K → ℂ} {B₁ B₂ : ℝ}
    (h₁ : ∀ g : AdelicGL2 (𝓞 K) K, ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc e₁ e₂ →
      ‖x₁ g‖ ≤ B₁ ∧ (∀ d : ArchDir, ‖archDerivAt hw d x₁ g‖ ≤ B₁) ∧
        (∀ d d' : ArchDir, ‖archDerivAt hw d (archDerivAt hw d' x₁) g‖ ≤ B₁))
    (h₂ : ∀ g : AdelicGL2 (𝓞 K) K, ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc e₁ e₂ →
      ‖x₂ g‖ ≤ B₂ ∧ (∀ d : ArchDir, ‖archDerivAt hw d x₂ g‖ ≤ B₂) ∧
        (∀ d d' : ArchDir, ‖archDerivAt hw d (archDerivAt hw d' x₂) g‖ ≤ B₂)) :
    ∀ g : AdelicGL2 (𝓞 K) K, ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc e₁ e₂ →
      ‖x₁ g‖ ≤ max B₁ B₂ ∧ ‖x₂ g‖ ≤ max B₁ B₂ ∧
      (∀ d : ArchDir, ‖archDerivAt hw d x₁ g‖ ≤ max B₁ B₂ ∧ ‖archDerivAt hw d x₂ g‖ ≤ max B₁ B₂) ∧
      (∀ d d' : ArchDir, ‖archDerivAt hw d (archDerivAt hw d' x₁) g‖ ≤ max B₁ B₂ ∧
        ‖archDerivAt hw d (archDerivAt hw d' x₂) g‖ ≤ max B₁ B₂) := by
  intro g hg
  obtain ⟨a0, a1, a2⟩ := h₁ g hg
  obtain ⟨b0, b1, b2⟩ := h₂ g hg
  exact ⟨a0.trans (le_max_left _ _), b0.trans (le_max_right _ _),
    fun d => ⟨(a1 d).trans (le_max_left _ _), (b1 d).trans (le_max_right _ _)⟩,
    fun d d' => ⟨(a2 d d').trans (le_max_left _ _), (b2 d d').trans (le_max_right _ _)⟩⟩

/-- **The Casimir's reality on the cut.**  Against the Petersson pairing over a fundamental domain of
a determinant-norm slab, the archimedean Casimir is self-adjoint and the `lower`/`raise` combinations
are adjoint to each other with a sign; read on the cut vector `y` these adjunctions give
`lam.im = 0`, the two integrals `‖lower y‖²` and `‖raise y‖²` as `(4 * lam.re + n * (n ∓ 2))` times
`‖y‖²`, and the non-vanishing of each integral (pin `core`, `:173`). -/
private theorem core_engine
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (coverSet K c u d₁ d₂ T))
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (w : InfinitePlace K) (hw : w.IsReal) (n : ℤ)
    (lam : ℂ) (hlam : ∀ x ∈ V, IsArchSmoothAt hw x ∧ archCasimirAt hw x = lam • x)
    (y : AdelicGL2 (𝓞 K) K → ℂ) (hyV : y ∈ V)
    (dy : CutData K hw y)
    (dA : CutData K hw
      (archDerivAt hw .H y - Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)))
    (dB : CutData K hw
      (archDerivAt hw .H y + Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)))
    (hyn : HasArchCharacterAt₀ K w (archWeightCharAt hw n) y)
    (e₁ e₂ : ℝ) (he₁ : 0 < e₁) (he : e₁ < e₂) :
    ∃ 𝓕 : Set (AdelicGL2 (𝓞 K) K),
      lam.im * (∫ g in 𝓕, ‖y g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) = 0 ∧
      (∫ g in 𝓕, ‖(archDerivAt hw .H y - Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) g‖ ^ 2
          ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) =
        (4 * lam.re + n * (n - 2)) * (∫ g in 𝓕, ‖y g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) ∧
      (∫ g in 𝓕, ‖(archDerivAt hw .H y + Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) g‖ ^ 2
          ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) =
        (4 * lam.re + n * (n + 2)) * (∫ g in 𝓕, ‖y g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) ∧
      ((∃ g : AdelicGL2 (𝓞 K) K, ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Ioo e₁ e₂ ∧ y g ≠ 0) →
        (∫ g in 𝓕, ‖y g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) ≠ 0) ∧
      ((∃ g : AdelicGL2 (𝓞 K) K, ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Ioo e₁ e₂ ∧
          (archDerivAt hw .H y - Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) g ≠ 0) →
        (∫ g in 𝓕, ‖(archDerivAt hw .H y - Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) g‖ ^ 2
          ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) ≠ 0) ∧
      ((∃ g : AdelicGL2 (𝓞 K) K, ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Ioo e₁ e₂ ∧
          (archDerivAt hw .H y + Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) g ≠ 0) →
        (∫ g in 𝓕, ‖(archDerivAt hw .H y + Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) g‖ ^ 2
          ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) ≠ 0) := by
  obtain ⟨d₁', d₂', tset, 𝓕, -, h𝓕m, h𝓕s, h𝓕, -⟩ :=
    AutomorphicForm.exists_measurableSet_isFundamentalDomain_subset_iUnion_centreCutSiegelSet_of_coversModCentre
      K c u d₁ d₂ T hc hd₁ hd hcov e₁ e₂ he₁ he
  refine ⟨𝓕, ?_⟩
  have hfin : (adelicGLHaar (Fin 2) (𝓞 K) K) 𝓕 < ⊤ := by
    have h := AutomorphicForm.adelicGLHaar_inter_setOf_ideleNorm_det_mem_Icc_lt_top_of_isFundamentalDomain
      K e₁ e₂ he₁ he 𝓕 h𝓕
    rwa [Set.inter_eq_left.mpr h𝓕s] at h

  obtain ⟨By, hBy⟩ := dy.bdd e₁ e₂ he₁ he
  obtain ⟨BA, hBA⟩ := dA.bdd e₁ e₂ he₁ he
  obtain ⟨BB, hBB⟩ := dB.bdd e₁ e₂ he₁ he

  have hΩ : archCasimirAt hw y = lam • y := (hlam y hyV).2
  have hm : archDerivAt hw .E y - archDerivAt hw .Fm y = (Complex.I * n) • y :=
    AutomorphicForm.archDerivAt_E_sub_archDerivAt_Fm_eq_smul_of_hasArchCharacterAt K w hw n y
      dy.smooth hyn
  have hOS := AutomorphicForm.iterate_raise_iterate_lower_eq_smul_of_archCasimirAt_eq_smul
    K w hw y dy.smooth (Complex.I * n) lam hm hΩ
  have hRL : archDerivAt hw .H (archDerivAt hw .H y - Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) + Complex.I • (archDerivAt hw .E (archDerivAt hw .H y - Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) + archDerivAt hw .Fm (archDerivAt hw .H y - Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)))
      = (-4 * lam + (Complex.I * n) ^ 2 - 2 * Complex.I * (Complex.I * n)) • y := by
    have h := hOS.2.2.1 1
    simp only [Function.iterate_one, Finset.prod_range_one, Nat.cast_zero, mul_zero, sub_zero] at h
    exact h
  have hLR : archDerivAt hw .H (archDerivAt hw .H y + Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) - Complex.I • (archDerivAt hw .E (archDerivAt hw .H y + Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) + archDerivAt hw .Fm (archDerivAt hw .H y + Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)))
      = (-4 * lam + (Complex.I * n) ^ 2 + 2 * Complex.I * (Complex.I * n)) • y := by
    have h := hOS.2.2.2 1
    simp only [Function.iterate_one, Finset.prod_range_one, Nat.cast_zero, mul_zero, add_zero] at h
    exact h

  have hALGyy := AutomorphicForm.setIntegral_archCasimirAt_mul_conj_eq_and_lower_adjoint_of_isFundamentalDomain
    K w hw e₁ e₂ he₁ he 𝓕 h𝓕m h𝓕s h𝓕 y y dy.left_inv dy.left_inv dy.cont dy.cont dy.smooth dy.smooth
      dy.cont_D1 dy.cont_D1 dy.cont_D2 dy.cont_D2 (max By By) (bnd_pair K hBy hBy)
  have hALGyA := AutomorphicForm.setIntegral_archCasimirAt_mul_conj_eq_and_lower_adjoint_of_isFundamentalDomain
    K w hw e₁ e₂ he₁ he 𝓕 h𝓕m h𝓕s h𝓕 y
      (archDerivAt hw .H y - Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y))
      dy.left_inv dA.left_inv dy.cont dA.cont dy.smooth dA.smooth dy.cont_D1 dA.cont_D1 dy.cont_D2 dA.cont_D2
      (max By BA) (bnd_pair K hBy hBA)
  have hALGyB := AutomorphicForm.setIntegral_archCasimirAt_mul_conj_eq_and_lower_adjoint_of_isFundamentalDomain
    K w hw e₁ e₂ he₁ he 𝓕 h𝓕m h𝓕s h𝓕 y
      (archDerivAt hw .H y + Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y))
      dy.left_inv dB.left_inv dy.cont dB.cont dy.smooth dB.smooth dy.cont_D1 dB.cont_D1 dy.cont_D2 dB.cont_D2
      (max By BB) (bnd_pair K hBy hBB)

  have h1 : lam.im * (∫ g in 𝓕, ‖y g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) = 0 := by
    have h := hALGyy.1
    rw [hΩ, setIntegral_smul_mul_conj, setIntegral_mul_conj_smul, setIntegral_mul_conj_self_eq] at h
    have h' := congrArg Complex.im h
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.conj_re, Complex.conj_im] at h'
    linarith

  have h2 : (∫ g in 𝓕, ‖(archDerivAt hw .H y - Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) = (4 * lam.re + n * (n - 2)) * (∫ g in 𝓕, ‖y g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) := by
    have h := hALGyA.2.1
    beta_reduce at h
    rw [hRL, setIntegral_mul_conj_smul, setIntegral_mul_conj_self_eq, setIntegral_mul_conj_self_eq] at h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.conj_re, Complex.conj_im] at h'
    rw [h']
    have : (-4 * lam + (Complex.I * n) ^ 2 - 2 * Complex.I * (Complex.I * n)).re = -(4 * lam.re + n * (n - 2)) := by
      simp [sq, Complex.mul_re, Complex.mul_im]
      ring
    rw [this]
    ring

  have h3 : (∫ g in 𝓕, ‖(archDerivAt hw .H y + Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) = (4 * lam.re + n * (n + 2)) * (∫ g in 𝓕, ‖y g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) := by
    have h := hALGyB.2.2
    beta_reduce at h
    rw [hLR, setIntegral_mul_conj_smul, setIntegral_mul_conj_self_eq, setIntegral_mul_conj_self_eq] at h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.conj_re, Complex.conj_im] at h'
    rw [h']
    have : (-4 * lam + (Complex.I * n) ^ 2 + 2 * Complex.I * (Complex.I * n)).re = -(4 * lam.re + n * (n + 2)) := by
      simp [sq, Complex.mul_re, Complex.mul_im]
      ring
    rw [this]
    ring
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · exact setIntegral_norm_sq_ne_zero K e₁ e₂ he₁ he 𝓕 h𝓕m h𝓕s h𝓕 hfin y dy.cont dy.left_inv
      (fun g hg => (hBy g hg).1)
  · exact setIntegral_norm_sq_ne_zero K e₁ e₂ he₁ he 𝓕 h𝓕m h𝓕s h𝓕 hfin _ dA.cont dA.left_inv
      (fun g hg => (hBA g hg).1)
  · exact setIntegral_norm_sq_ne_zero K e₁ e₂ he₁ he 𝓕 h𝓕m h𝓕s h𝓕 hfin _ dB.cont dB.left_inv
      (fun g hg => (hBB g hg).1)

/-- **The Casimir's reality and non-negativity on the cut**, from the integral identities of
`core_engine`: reality and non-negativity are read off the signs of the two integrals, and the
non-vanishing of `lower y`/`raise y` is the strict positivity of the corresponding coefficient
(pin `main`, `:333`). -/
private theorem main_engine
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (coverSet K c u d₁ d₂ T))
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (w : InfinitePlace K) (hw : w.IsReal) (n : ℤ)
    (lam : ℂ) (hlam : ∀ x ∈ V, IsArchSmoothAt hw x ∧ archCasimirAt hw x = lam • x)
    (y : AdelicGL2 (𝓞 K) K → ℂ) (hyV : y ∈ V)
    (dy : CutData K hw y)
    (dA : CutData K hw
      (archDerivAt hw .H y - Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)))
    (dB : CutData K hw
      (archDerivAt hw .H y + Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)))
    (hyn : HasArchCharacterAt₀ K w (archWeightCharAt hw n) y)
    (hy0 : y ≠ 0) :
    lam.im = 0 ∧ 0 ≤ 4 * lam.re + n * (n - 2) ∧ 0 ≤ 4 * lam.re + n * (n + 2) ∧
      ((archDerivAt hw .H y - Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) ≠ 0 ↔
        0 < 4 * lam.re + n * (n - 2)) ∧
      ((archDerivAt hw .H y + Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) ≠ 0 ↔
        0 < 4 * lam.re + n * (n + 2)) := by
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.mp hy0
  obtain ⟨he₁, he, hmem⟩ := slab_around K g₀
  obtain ⟨𝓕, h1, h2, h3, h4, -, -⟩ :=
    core_engine K c u d₁ d₂ T hc hd₁ hd hcov V w hw n lam hlam y hyV dy dA dB hyn _ _ he₁ he
  have hry0 : (∫ g in 𝓕, ‖y g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) ≠ 0 := h4 ⟨g₀, hmem, hg₀⟩
  have hry : 0 < (∫ g in 𝓕, ‖y g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) :=
    lt_of_le_of_ne (setIntegral_norm_sq_nonneg K 𝓕 y) (Ne.symm hry0)
  have hrA : 0 ≤ (∫ g in 𝓕, ‖(archDerivAt hw .H y - Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) := setIntegral_norm_sq_nonneg K 𝓕 _
  have hrB : 0 ≤ (∫ g in 𝓕, ‖(archDerivAt hw .H y + Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) := setIntegral_norm_sq_nonneg K 𝓕 _
  have him : lam.im = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd h hry0
  have hnnA : 0 ≤ 4 * lam.re + n * (n - 2) := by
    by_contra hneg
    have hneg' : 4 * lam.re + n * (n - 2) < 0 := lt_of_not_ge hneg
    have : (∫ g in 𝓕, ‖(archDerivAt hw .H y - Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) < 0 := by rw [h2]; exact mul_neg_of_neg_of_pos hneg' hry
    linarith
  have hnnB : 0 ≤ 4 * lam.re + n * (n + 2) := by
    by_contra hneg
    have hneg' : 4 * lam.re + n * (n + 2) < 0 := lt_of_not_ge hneg
    have : (∫ g in 𝓕, ‖(archDerivAt hw .H y + Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) < 0 := by rw [h3]; exact mul_neg_of_neg_of_pos hneg' hry
    linarith
  refine ⟨him, hnnA, hnnB, ⟨fun hA => ?_, fun hpos hA0 => ?_⟩, ⟨fun hB => ?_, fun hpos hB0 => ?_⟩⟩
  ·
    obtain ⟨g₁, hg₁⟩ := Function.ne_iff.mp hA
    obtain ⟨he₁', he', hmem'⟩ := slab_around K g₁
    obtain ⟨𝓕₁, -, h2', -, -, h5', -⟩ :=
      core_engine K c u d₁ d₂ T hc hd₁ hd hcov V w hw n lam hlam y hyV dy dA dB hyn _ _ he₁' he'
    have hne := h5' ⟨g₁, hmem', hg₁⟩
    have hpos : 0 < ∫ g in 𝓕₁, ‖(archDerivAt hw .H y - Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K) :=
      lt_of_le_of_ne (setIntegral_norm_sq_nonneg K 𝓕₁ _) (Ne.symm hne)
    have hy1 : 0 ≤ ∫ g in 𝓕₁, ‖y g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K) := setIntegral_norm_sq_nonneg K 𝓕₁ y
    rw [h2'] at hpos
    by_contra hle
    have hle' : 4 * lam.re + n * (n - 2) ≤ 0 := le_of_not_gt hle
    have : (4 * lam.re + n * (n - 2)) * ∫ g in 𝓕₁, ‖y g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle' hy1
    linarith
  ·
    have hzero : (∫ g in 𝓕, ‖(archDerivAt hw .H y - Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) = 0 := by rw [hA0]; simp
    rw [h2] at hzero
    have : 0 < (4 * lam.re + n * (n - 2)) * (∫ g in 𝓕, ‖y g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) := mul_pos hpos hry
    linarith
  ·
    obtain ⟨g₁, hg₁⟩ := Function.ne_iff.mp hB
    obtain ⟨he₁', he', hmem'⟩ := slab_around K g₁
    obtain ⟨𝓕₁, -, -, h3', -, -, h6'⟩ :=
      core_engine K c u d₁ d₂ T hc hd₁ hd hcov V w hw n lam hlam y hyV dy dA dB hyn _ _ he₁' he'
    have hne := h6' ⟨g₁, hmem', hg₁⟩
    have hpos : 0 < ∫ g in 𝓕₁, ‖(archDerivAt hw .H y + Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K) :=
      lt_of_le_of_ne (setIntegral_norm_sq_nonneg K 𝓕₁ _) (Ne.symm hne)
    have hy1 : 0 ≤ ∫ g in 𝓕₁, ‖y g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K) := setIntegral_norm_sq_nonneg K 𝓕₁ y
    rw [h3'] at hpos
    by_contra hle
    have hle' : 4 * lam.re + n * (n + 2) ≤ 0 := le_of_not_gt hle
    have : (4 * lam.re + n * (n + 2)) * ∫ g in 𝓕₁, ‖y g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle' hy1
    linarith
  ·
    have hzero : (∫ g in 𝓕, ‖(archDerivAt hw .H y + Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) = 0 := by rw [hB0]; simp
    rw [h3] at hzero
    have : 0 < (4 * lam.re + n * (n + 2)) * (∫ g in 𝓕, ‖y g‖ ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) := mul_pos hpos hry
    linarith

end CasimirReality

theorem AutomorphicForm.CuspidalConstituent.casimir_im_eq_zero_and_nonneg_and_lower_ne_zero_of_mem_cut_ofChar_of_forall_isReal
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V)
    (w₀ : ℝ)
    (hξ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀)
    (hreal : ∀ v : InfinitePlace K, v.IsReal)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (χ : ∀ v : InfinitePlace K, rowIsometrySubgroup₀ v.Completion →* ℂˣ)
    (w : InfinitePlace K) (hw : w.IsReal) (n : ℤ) (hχ : χ w = archWeightCharAt hw n)
    (lam : ℂ) (hlam : ∀ x ∈ V, IsArchSmoothAt hw x ∧ archCasimirAt hw x = lam • x)
    (y : AdelicGL2 (𝓞 K) K → ℂ)
    (hy : y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K (ArchTypeFamily.ofChar K χ))
    (hy0 : y ≠ 0) :
    let lower : (AdelicGL2 (𝓞 K) K → ℂ) → (AdelicGL2 (𝓞 K) K → ℂ) :=
      fun x => archDerivAt hw .H x - Complex.I • (archDerivAt hw .E x + archDerivAt hw .Fm x)
    let raise : (AdelicGL2 (𝓞 K) K → ℂ) → (AdelicGL2 (𝓞 K) K → ℂ) :=
      fun x => archDerivAt hw .H x + Complex.I • (archDerivAt hw .E x + archDerivAt hw .Fm x)
    lam.im = 0 ∧ 0 ≤ 4 * lam.re + n * (n - 2) ∧ 0 ≤ 4 * lam.re + n * (n + 2) ∧
      (lower y ≠ 0 ↔ 0 < 4 * lam.re + n * (n - 2)) ∧ (raise y ≠ 0 ↔ 0 < 4 * lam.re + n * (n + 2)) := by
  intro lower raise
  let χ' : ℤ → ∀ v : InfinitePlace K, rowIsometrySubgroup₀ v.Completion →* ℂˣ :=
    fun m => @Function.update _ _ (Classical.decEq _) χ w (archWeightCharAt hw m)
  have hχ'w : ∀ m : ℤ, χ' m w = archWeightCharAt hw m := fun m =>
    @Function.update_self _ _ (Classical.decEq _) w (archWeightCharAt hw m) χ
  have hχ' : ∀ (m : ℤ) (v : InfinitePlace K), v ≠ w → χ' m v = χ v := fun m v hv =>
    @Function.update_of_ne _ _ (Classical.decEq _) v w hv (archWeightCharAt hw m) χ
  have hG := AutomorphicForm.CuspidalConstituent.iterate_lower_mem_cut_ofChar_and_iterate_raise_mem_cut_ofChar
    K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV hreal N hN χ w hw n hχ χ' hχ' hχ'w y hy
  have hAmem : (archDerivAt hw .H y - Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K (ArchTypeFamily.ofChar K (χ' (n - 2 * ((1 : ℕ) : ℤ)))) := by
    have h := hG.1 1
    simpa only [Function.iterate_one] using h
  have hBmem : (archDerivAt hw .H y + Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K (ArchTypeFamily.ofChar K (χ' (n + 2 * ((1 : ℕ) : ℤ)))) := by
    have h := hG.2 1
    simpa only [Function.iterate_one] using h
  exact CasimirReality.main_engine K c u d₁ d₂ T hc hd₁ hd hcov V w hw n lam hlam y hy.1.1
    (CasimirReality.cutData_ofChar K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV w₀ hξ hreal N hN χ w hw n hχ y hy)
    (CasimirReality.cutData_ofChar K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV w₀ hξ hreal N hN
      (χ' (n - 2 * ((1 : ℕ) : ℤ))) w hw (n - 2 * ((1 : ℕ) : ℤ)) (hχ'w _) _ hAmem)
    (CasimirReality.cutData_ofChar K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV w₀ hξ hreal N hN
      (χ' (n + 2 * ((1 : ℕ) : ℤ))) w hw (n + 2 * ((1 : ℕ) : ℤ)) (hχ'w _) _ hBmem)
    (CasimirReality.hasArchCharacterAt_of_mem_ofChar K hχ hy.2) hy0

theorem AutomorphicForm.CuspidalConstituent.casimir_im_eq_zero_and_nonneg_and_lower_ne_zero_of_mem_cut_of_forall_hasArchCharacterAt
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V)
    (w₀ : ℝ)
    (hξ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (tys : AutomorphicForm.ArchTypeFamily K)
    (w : InfinitePlace K) (hw : w.IsReal)
    (lam : ℂ) (hlam : ∀ x ∈ V, IsArchSmoothAt hw x ∧ archCasimirAt hw x = lam • x)
    (y : AdelicGL2 (𝓞 K) K → ℂ)
    (hy : y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys)
    (hpure : ∀ (v : InfinitePlace K) (hv : v.IsReal), ∃ m : ℤ, HasArchCharacterAt₀ K v (archWeightCharAt hv m) y)
    (n : ℤ) (hyn : HasArchCharacterAt₀ K w (archWeightCharAt hw n) y)
    (hy0 : y ≠ 0) :
    let lower : (AdelicGL2 (𝓞 K) K → ℂ) → (AdelicGL2 (𝓞 K) K → ℂ) :=
      fun x => archDerivAt hw .H x - Complex.I • (archDerivAt hw .E x + archDerivAt hw .Fm x)
    let raise : (AdelicGL2 (𝓞 K) K → ℂ) → (AdelicGL2 (𝓞 K) K → ℂ) :=
      fun x => archDerivAt hw .H x + Complex.I • (archDerivAt hw .E x + archDerivAt hw .Fm x)
    lam.im = 0 ∧ 0 ≤ 4 * lam.re + n * (n - 2) ∧ 0 ≤ 4 * lam.re + n * (n + 2) ∧
      (lower y ≠ 0 ↔ 0 < 4 * lam.re + n * (n - 2)) ∧ (raise y ≠ 0 ↔ 0 < 4 * lam.re + n * (n + 2)) := by
  intro lower raise
  have hG := AutomorphicForm.CuspidalConstituent.exists_iterate_lower_mem_cut_and_iterate_raise_mem_cut_of_hasArchCharacterAt
    K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys w hw y hy hpure n hyn
  have hA := hG.1 1
  have hB := hG.2 1
  simp only [Function.iterate_one] at hA hB
  obtain ⟨⟨tysA, hAmem⟩, hAoth, hAn⟩ := hA
  obtain ⟨⟨tysB, hBmem⟩, hBoth, hBn⟩ := hB
  have hApure : ∀ (v : InfinitePlace K) (hv : v.IsReal), ∃ m : ℤ, HasArchCharacterAt₀ K v (archWeightCharAt hv m)
      (archDerivAt hw .H y - Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) := by
    intro v hv
    by_cases hvw : v = w
    · subst hvw; exact ⟨_, hAn⟩
    · obtain ⟨m, hm⟩ := hpure v hv; exact ⟨m, hAoth v hv m hvw hm⟩
  have hBpure : ∀ (v : InfinitePlace K) (hv : v.IsReal), ∃ m : ℤ, HasArchCharacterAt₀ K v (archWeightCharAt hv m)
      (archDerivAt hw .H y + Complex.I • (archDerivAt hw .E y + archDerivAt hw .Fm y)) := by
    intro v hv
    by_cases hvw : v = w
    · subst hvw; exact ⟨_, hBn⟩
    · obtain ⟨m, hm⟩ := hpure v hv; exact ⟨m, hBoth v hv m hvw hm⟩
  exact CasimirReality.main_engine K c u d₁ d₂ T hc hd₁ hd hcov V w hw n lam hlam y hy.1.1
    (CasimirReality.cutData_ofHasArchCharacterAt K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV w₀ hξ N hN tys
      w hw y hy hpure n hyn)
    (CasimirReality.cutData_ofHasArchCharacterAt K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV w₀ hξ N hN tysA
      w hw _ hAmem hApure (n - 2 * ((1 : ℕ) : ℤ)) hAn)
    (CasimirReality.cutData_ofHasArchCharacterAt K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV w₀ hξ N hN tysB
      w hw _ hBmem hBpure (n + 2 * ((1 : ℕ) : ℤ)) hBn)
    hyn hy0

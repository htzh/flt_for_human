/-
SET-AF123's consumer zone: two compositions built from the set's rows, SET-AF121's and SET-AF122's.

**Zone 1 — the cut of a constituent is Casimir-stable with a single eigenvalue.** Order I produces one
scalar `lam` such that the Casimir acts on the whole constituent `V` as `lam • ·` (and every member is
archimedean-smooth with continuous derivatives); SET-AF122's order E proves that the Casimir image of a
cut vector stays in the cut. Composed, on the cut itself: the Casimir acts by the *same* `lam`, and its
image stays in the cut — the cut is a Casimir-eigenspace, not merely a Casimir-stable space.

**Zone 2 — the weight-lowering iterates stay bounded with their derivatives on any determinant slab.**
SET-AF122's order F proves that every iterate of the archimedean lowering operator lies in the cut with
the archimedean characters it tracks (the weight at `w` shifted by `2` per step, the others unchanged);
order J proves the derivative bound for a cut vector with fixed characters: on a determinant slab
`[e₁, e₂]`, the vector and all its first and second archimedean derivatives are bounded by one constant.
Composed: every iterate of a cut vector is bounded together with its first and second archimedean
derivatives on any determinant slab, with a bound that does not depend on the point.

No `#check`s: each zone states something no single module states.
-/
import FLTForHuman.AutomorphicForm.Adelic.Cusp.CasimirBounds
import FLTForHuman.AutomorphicForm.Adelic.Cusp.CasimirEigenvalue
import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutDerivBounds
import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutWeightIterate
import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutArchDerivatives

set_option autoImplicit false

-- the rows' statements bind `letI`/instances for the adelic measures; the same allowance the port's
-- modules take.
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory Matrix AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open AutomorphicForm.CuspidalConstituent AutomorphicForm.CuspidalSpectrum
open NumberField.AdelicHaar NumberField.TateGlobal
open scoped Classical ENNReal NNReal BigOperators ComplexConjugate InnerProductSpace

namespace SetAF123Consumer

/-- The archimedean weight-lowering operator at a real infinite place `w` (the same operator the frozen
statements of `Cusp/CutWeightIterate.lean` bind with a `let`). -/
noncomputable def lowerOp {K : Type} [Field K] [NumberField K] {w : InfinitePlace K} (hw : w.IsReal) :
    (AdelicGL2 (𝓞 K) K → ℂ) → (AdelicGL2 (𝓞 K) K → ℂ) :=
  fun x => archDerivAt hw .H x - Complex.I • (archDerivAt hw .E x + archDerivAt hw .Fm x)

/-! ## Zone 1 — the cut is a Casimir-eigenspace -/

theorem exists_casimir_eq_smul_and_mem_cut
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
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (tys : AutomorphicForm.ArchTypeFamily K)
    (hX : V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys ≠ ⊥)
    (hreal : ∀ v : InfinitePlace K, v.IsReal)
    (w : InfinitePlace K) (hw : w.IsReal) :
    ∃ lam : ℂ,
      ∀ x ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
          (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
          (adelicBox K)) N ⊓ archCutSubmodule K tys,
        IsArchSmoothAt hw x ∧ archCasimirAt hw x = lam • x ∧
          archCasimirAt hw x ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
            (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
            (adelicBox K)) N ⊓ archCutSubmodule K tys := by
  obtain ⟨lam, hlam⟩ :=
    exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent_of_forall_isReal
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys hX hreal w hw
  refine ⟨lam, fun x hx => ?_⟩
  obtain ⟨hsm, _⟩ := isArchSmoothAt_and_continuous_archDerivAt_and_archCasimirAt_mem_of_mem_cut
    K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys w hw x hx
  have hxV : x ∈ V := hx.1.1
  have := (hlam x hxV).2.2.2
  exact ⟨hsm, this, (isArchSmoothAt_and_continuous_archDerivAt_and_archCasimirAt_mem_of_mem_cut
    K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys w hw x hx).2.2.2⟩

/-! ## Zone 2 — the weight-lowering iterates are bounded with their derivatives on any slab -/

theorem exists_bound_iterate_lower_archDerivAt_le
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
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (tys : AutomorphicForm.ArchTypeFamily K)
    (w : InfinitePlace K) (hw : w.IsReal)
    (y : AdelicGL2 (𝓞 K) K → ℂ)
    (hy : y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys)
    (hpure : ∀ (v : InfinitePlace K) (hv : v.IsReal), ∃ m : ℤ, HasArchCharacterAt₀ K v (archWeightCharAt hv m) y)
    (n : ℤ) (hyn : HasArchCharacterAt₀ K w (archWeightCharAt hw n) y)
    (w₀ : ℝ) (hξ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀)
    (e₁ e₂ : ℝ) (he₁ : 0 < e₁) (he : e₁ < e₂) (j : ℕ) :
    ∃ tys' : AutomorphicForm.ArchTypeFamily K, ∃ B : ℝ,
      (lowerOp hw)^[j] y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
          (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
          (adelicBox K)) N ⊓ archCutSubmodule K tys' ∧
      ∀ g : AdelicGL2 (𝓞 K) K,
        NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc e₁ e₂ →
        ‖(lowerOp hw)^[j] y g‖ ≤ B ∧
          (∀ d : ArchDir, ‖archDerivAt hw d ((lowerOp hw)^[j] y) g‖ ≤ B) ∧
          (∀ d d' : ArchDir, ‖archDerivAt hw d (archDerivAt hw d' ((lowerOp hw)^[j] y)) g‖ ≤ B) := by
  obtain ⟨⟨tys', hmem⟩, hchars⟩ :=
    (exists_iterate_lower_mem_cut_and_iterate_raise_mem_cut_of_hasArchCharacterAt
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys w hw y hy hpure n hyn).1 j
  have hpure' : ∀ (v : InfinitePlace K) (hv : v.IsReal), ∃ m : ℤ,
      HasArchCharacterAt₀ K v (archWeightCharAt hv m) ((lowerOp hw)^[j] y) := by
    intro v hv
    obtain ⟨m, hm⟩ := hpure v hv
    by_cases hvw : v = w
    · subst hvw
      exact ⟨n - 2 * (j : ℤ), hchars.2⟩
    · exact ⟨m, hchars.1 v hv m hvw hm⟩
  have hyn' : HasArchCharacterAt₀ K w (archWeightCharAt hw (n - 2 * (j : ℤ))) ((lowerOp hw)^[j] y) :=
    hchars.2
  obtain ⟨B, hB⟩ :=
    exists_forall_norm_archDerivAt_le_of_mem_cut_of_forall_hasArchCharacterAt
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV w₀ hξ N hN tys' w hw _ hmem hpure' (n - 2 * (j : ℤ)) hyn' e₁ e₂ he₁ he
  exact ⟨tys', B, hmem, hB⟩

end SetAF123Consumer

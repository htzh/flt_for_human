/-
SET-AF122's consumer zone: two compositions built from the set's rows and SET-AF121's.

**Zone 1 — a cut vector's weight-lowering iterates are archimedean-smooth.** Order F proves that every
iterate of the weight-lowering operator at a real place stays in the constituent and in the
level-invariant part, with the archimedean cut family re-chosen per step; order E proves that a cut member
is archimedean-smooth, that its archimedean derivatives are continuous, and that its Casimir image stays
in the cut. Composed: at every iterate `lower^[j] y` there is a type family in which the iterate lies in
the cut, *and* the iterate is archimedean-smooth with continuous derivatives and a Casimir image in that
cut.

**Zone 2 — the constituent realizing an irreducible subrepresentation carries a nonzero vector.**
Order G proves that every irreducible cuspidal subrepresentation `M` has a cusp constituent `V` whose
`K`-finite part is exactly the inverse image of `M`; SET-AF121's order B proves that a nonzero closed
cuspidal subrepresentation owns a nonzero `K`-finite cusp vector whose subcarrier class lies in it.
Composed: the realizing constituent is nonempty — it contains a nonzero vector, and that vector's class
lies in `M`.

No `#check`s: each zone states something no single module states.
-/
import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutArchDerivatives
import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutWeightIterate
import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentDetermination
import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumEigenspaceDecomposition

set_option autoImplicit false

-- the rows' statements bind `letI`/instances for the adelic measures; the same allowance the port's
-- modules take.
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory Matrix AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open AutomorphicForm.CuspidalConstituent AutomorphicForm.CuspidalSpectrum
open NumberField.AdelicHaar NumberField.TateGlobal
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace

namespace SetAF122Consumer

/-! ## Zone 1 — the weight-lowering iterates of a cut vector are archimedean-smooth -/

/-- The archimedean weight-lowering operator at a real infinite place `w`. -/
noncomputable def lowerOp {K : Type} [Field K] [NumberField K] {w : InfinitePlace K} (hw : w.IsReal) :
    (AdelicGL2 (𝓞 K) K → ℂ) → (AdelicGL2 (𝓞 K) K → ℂ) :=
  fun x => archDerivAt hw .H x - Complex.I • (archDerivAt hw .E x + archDerivAt hw .Fm x)

theorem iterate_lower_mem_cut_and_isArchSmoothAt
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
    (n : ℤ) (hyn : HasArchCharacterAt₀ K w (archWeightCharAt hw n) y) (j : ℕ) :
    ∃ tys' : AutomorphicForm.ArchTypeFamily K,
      (lowerOp hw)^[j] y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
          (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
          (adelicBox K)) N ⊓ archCutSubmodule K tys' ∧
      IsArchSmoothAt hw ((lowerOp hw)^[j] y) ∧
      (∀ d : ArchDir, Continuous (archDerivAt hw d ((lowerOp hw)^[j] y))) ∧
      archCasimirAt hw ((lowerOp hw)^[j] y) ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
          (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
          (adelicBox K)) N ⊓ archCutSubmodule K tys' := by
  obtain ⟨⟨tys', hmem⟩, -⟩ :=
    (exists_iterate_lower_mem_cut_and_iterate_raise_mem_cut_of_hasArchCharacterAt
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys w hw y hy hpure n hyn).1 j
  obtain ⟨hsm, hcont, hcont2, hcas⟩ :=
    isArchSmoothAt_and_continuous_archDerivAt_and_archCasimirAt_mem_of_mem_cut
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys' w hw _ hmem
  exact ⟨tys', hmem, hsm, hcont, hcas⟩

/-! ## Zone 2 — the constituent realizing an irreducible subrepresentation carries a nonzero vector -/

theorem exists_constituent_and_nonzero_mem_of_isIrreducibleCuspSubrep
    (F : Type) [Field F] [NumberField F] (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 F) F)ˣ) →* ℂˣ) (σ : ℝ) (hσ : HasModulus F ξ σ)
    {α β : ℝ} {Φ₀ : Set (AdelicGL2 (𝓞 F) F)} (hΦ₀ : IsSlabFundamentalDomain F α β Φ₀)
    (M : Submodule ℂ ↥(cuspSubcarrier F hΦ₀ σ ξ)) (hM : IsIrreducibleCuspSubrep F hΦ₀ σ ξ M) :
    ∃ V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ),
      IsCuspConstituent F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ V ∧
      (∀ ψ : AdelicGL2 (𝓞 F) F → ℂ, ψ ∈ V ↔
        ψ ∈ cuspKFiniteSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
          (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
          (adelicBox F)) ξ ∧
          ∃ h : ψ ∈ cuspMemberSubmodule F Φ₀ ξ, toCuspSubcarrier F hΦ₀ σ ξ ⟨ψ, h⟩ ∈ M) ∧
      ∃ ψ : AdelicGL2 (𝓞 F) F → ℂ, ψ ≠ 0 ∧ ψ ∈ V ∧
        ∃ h : ψ ∈ cuspMemberSubmodule F Φ₀ ξ, toCuspSubcarrier F hΦ₀ σ ξ ⟨ψ, h⟩ ∈ M := by
  obtain ⟨V, hV, hiff⟩ :=
    exists_isCuspConstituent_forall_mem_iff_toCuspSubcarrier_mem_of_isIrreducibleCuspSubrep
      F c u d₁ d₂ T hc hd₁ hd hcov ξ σ hσ hΦ₀ M hM
  obtain ⟨ψ, hψ0, hψK, h, hψM⟩ :=
    exists_ne_zero_mem_cuspKFiniteSubmodule_toCuspSubcarrier_mem_of_isClosedCuspSubrep_of_ne_bot
      F c u d₁ d₂ T hc hd₁ hd hcov ξ σ hσ hΦ₀ M hM.1 hM.2.1
  exact ⟨V, hV, hiff, ψ, hψ0, (hiff ψ).mpr ⟨hψK, h, hψM⟩, h, hψM⟩

end SetAF122Consumer

/-
SET-AF118's consumer zone: two compositions built from the set's ten rows and SET-AF117's engine.

**Zone 1 — the isotypic, arch-cut, cusp-member intersection is non-trivial.** Order A proves that the
isotypic cusp submodule meets *some* arch-type family's cut non-trivially; the port's carrier API
(`CuspidalSpectrum.isotypicCuspSubmodule_le_cuspMemberSubmodule`) says the isotypic submodule lies in the
cusp member submodule. Composed: there is an arch-type family whose isotypic-and-arch-cut part is a
non-zero **cusp member**. This is the three-way intersection the constituent analysis reads.

**Zone 2 — that intersection is stable under right convolution.** Order B's
`rightConv_mem_cuspKFiniteSubmodule_of_mem_cuspMemberSubmodule_of_isArchBiFinite` sends any cusp member's
right convolution by an arch-bi-finite test function into the `K`-finite cusp submodule. Composed with
zone 1: every vector of A's intersection, convolved with such an `f`, is `K`-finite — the statement that
turns "isotypic + arch-cut" into "isotypic + arch-cut + K-finite", which is the regularity the cuspidal
decomposition needs.

No `#check`s: both zones state something no single module of the set states.
-/
import FLTForHuman.AutomorphicForm.Adelic.Cusp.ArchTypeCutIsotypic
import FLTForHuman.AutomorphicForm.Adelic.Cusp.RightConvSubmoduleStability
import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumCarrier

set_option autoImplicit false

-- the rows' statements bind `letI`/instances for the adelic measures; the same allowance the port's
-- modules take.
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory Matrix AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open AutomorphicForm.CuspidalConstituent AutomorphicForm.CuspidalSpectrum
open NumberField.AdelicHaar Filter Topology
open scoped Classical ENNReal NNReal ProbabilityTheory

namespace SetAF118Consumer

/-! ## Zone 1 — a non-zero vector that is isotypic, arch-cut and a cusp member -/

/-- A nonzero vector that is isotypic, arch-cut and a cusp member. -/
theorem exists_isotypicCuspSubmodule_inf_archCutSubmodule_inf_cuspMemberSubmodule_ne_bot
    (F : Type) [Field F] [NumberField F] (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).Z →* ℂˣ)
    (N : Ideal (𝓞 F)) (hN : N ≠ ⊥) (S : Finset (HeightOneSpectrum (𝓞 F))) (Ψ : HeckeEigensystem F ℂ)
    (hne : isotypicCuspSubmodule F
        (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
          (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
          (adelicBox F)) ξ N S Ψ ≠ ⊥)
    {α β : ℝ} {Φ₀ : Set (AdelicGL2 (𝓞 F) F)} (hΦ₀ : IsSlabFundamentalDomain F α β Φ₀) :
    ∃ tys : AutomorphicForm.ArchTypeFamily F,
      isotypicCuspSubmodule F
          (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
            (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
            (adelicBox F)) ξ N S Ψ ⊓
        archCutSubmodule F tys ⊓ cuspMemberSubmodule F Φ₀ ξ ≠ ⊥ := by
  obtain ⟨tys, htys⟩ :=
    exists_archTypeFamily_isotypicCuspSubmodule_inf_archCutSubmodule_ne_bot F c u d₁ d₂ T hc hd₁ hcov
      ξ N hN S Ψ hne
  refine ⟨tys, ?_⟩
  have hle : isotypicCuspSubmodule F
      (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ ≤ cuspMemberSubmodule F Φ₀ ξ :=
    CuspidalSpectrum.isotypicCuspSubmodule_le_cuspMemberSubmodule F c u d₁ d₂ T hd hcov ξ N S Ψ hΦ₀
  rwa [inf_eq_left.mpr (le_trans inf_le_left hle)]
/-! ## Zone 2 — that intersection is stable under right convolution by an arch-bi-finite test function -/

theorem exists_archTypeFamily_forall_rightConv_mem_cuspKFiniteSubmodule
    (F : Type) [Field F] [NumberField F] (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).Z →* ℂˣ)
    (N : Ideal (𝓞 F)) (hN : N ≠ ⊥) (S : Finset (HeightOneSpectrum (𝓞 F))) (Ψ : HeckeEigensystem F ℂ)
    (hne : isotypicCuspSubmodule F
        (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
          (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
          (adelicBox F)) ξ N S Ψ ≠ ⊥)
    {α β : ℝ} {Φ₀ : Set (AdelicGL2 (𝓞 F) F)} (hΦ₀ : IsSlabFundamentalDomain F α β Φ₀) :
    ∃ tys : AutomorphicForm.ArchTypeFamily F,
      (isotypicCuspSubmodule F
          (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
            (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
            (adelicBox F)) ξ N S Ψ ⊓ archCutSubmodule F tys) ≠ ⊥ ∧
      ∀ (f : AdelicGL2 (𝓞 F) F → ℂ), IsFactorizableTestFn F f → IsArchBiFinite F tys f →
        ∀ ⦃φ : AdelicGL2 (𝓞 F) F → ℂ⦄,
          φ ∈ isotypicCuspSubmodule F
              (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
                (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
                (adelicBox F)) ξ N S Ψ ⊓ archCutSubmodule F tys →
            rightConv F φ f ∈ cuspKFiniteSubmodule F
              (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
                (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
                (adelicBox F)) ξ := by
  obtain ⟨tys, htys⟩ :=
    exists_archTypeFamily_isotypicCuspSubmodule_inf_archCutSubmodule_ne_bot F c u d₁ d₂ T hc hd₁ hcov
      ξ N hN S Ψ hne
  refine ⟨tys, htys, ?_⟩
  intro f hf hft φ hφ
  have hle : isotypicCuspSubmodule F
      (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ ≤ cuspMemberSubmodule F Φ₀ ξ :=
    isotypicCuspSubmodule_le_cuspMemberSubmodule F c u d₁ d₂ T hd hcov ξ N S Ψ hΦ₀
  exact rightConv_mem_cuspKFiniteSubmodule_of_mem_cuspMemberSubmodule_of_isArchBiFinite F c u d₁ d₂ T hc
    hd₁ ξ hΦ₀ tys f hf hft φ (le_trans inf_le_left hle hφ)

end SetAF118Consumer

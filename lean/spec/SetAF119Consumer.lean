/-
SET-AF119's consumer zone: two compositions built from the set's seven rows and the two engines of
SET-AF117/118.

**Zone 1 — the convolution operator's output is isotypic, arch-cut *and* a cusp member.** SET-AF119's
order A proves that `convOp L φ` maps the isotypic-and-arch-cut intersection of a type family into itself,
and the port's carrier API says the isotypic cusp submodule lies in the cusp member submodule. Composed:
every vector of that intersection has a convolution whose image lies in all three pieces at once — the
regularity the constituent analysis reads off the operator.

**Zone 2 — right convolution is bounded in *both* norms on a centre-cut Siegel window.** Order B proves the
`MemLp 2` membership over the window's restriction; SET-AF118's `Siegel/RightConvWindowBound.lean` proves
the uniform supremum bound on the same window. Together they are the two halves of the compactness input:
a function bounded uniformly and square-integrable on the window, which is what the Rellich step of the
cuspidal decomposition consumes.

No `#check`s: each zone states something no single module states.
-/
import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConvOpIsotypicCut
import FLTForHuman.AutomorphicForm.Adelic.Siegel.RightConvLpTwoBound
import FLTForHuman.AutomorphicForm.Adelic.Siegel.RightConvWindowBound
import FLTForHuman.AutomorphicForm.Adelic.Cusp.CompactOperatorAPI

set_option autoImplicit false

-- the rows' statements bind `letI`/instances for the adelic measures; the same allowance the port's
-- modules take.
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory Matrix AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open AutomorphicForm.CuspidalConstituent AutomorphicForm.CuspidalSpectrum
open NumberField.AdelicHaar NumberField.TateGlobal Filter Topology
open scoped Classical ENNReal NNReal ProbabilityTheory

namespace SetAF119Consumer

/-! ## Zone 1 — the convolution of an isotypic arch-cut vector is isotypic, arch-cut and a cusp member -/

theorem convOp_mem_isotypicCuspSubmodule_inf_archCutSubmodule_inf_cuspMemberSubmodule
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (cL uL d₁L d₂L : ℝ) (TL : Finset (AdelicGL2 (𝓞 L) L))
    (hdL : d₁L < d₂L) (hcL : 0 < cL) (hd₁L : 0 < d₁L)
    (hcovL : CoversModCentre L (⋃ x ∈ TL, (· * x) '' centreCutSiegelSet L cL uL d₁L d₂L))
    (ξL : (productionPinsOf L (⋃ x ∈ TL, (· * x) '' centreCutSiegelSet L cL uL d₁L d₂L)
        (fun N => levelOne (𝓞 L) L N ⊓ finiteAdelicGL2Subgroup L) (fun v => heckeGen (𝓞 L) L v)
        (adelicBox L)).Z →* ℂˣ)
    (NK : Ideal (𝓞 K)) (SK : Finset (HeightOneSpectrum (𝓞 K)))
    (SL : Finset (HeightOneSpectrum (𝓞 L)))
    (hSL : ∀ w : HeightOneSpectrum (𝓞 L), HeightOneSpectrum.under (𝓞 K) w ∈ SK → w ∈ SL)
    (hNS : ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ NK → p ∈ SK)
    (Ψ : HeckeEigensystem L ℂ)
    (tysL : ArchTypeFamily L) (φ : AdelicGL2 (𝓞 L) L → ℂ)
    (hφ : IsUnitFactorizableAboveOfType K L tysL
      (levelOne (𝓞 L) L (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) NK) ⊓ finiteAdelicGL2Subgroup L) SK φ)
    {α β : ℝ} {Φ₀ : Set (AdelicGL2 (𝓞 L) L)} (hΦ₀ : IsSlabFundamentalDomain L α β Φ₀) :
    ∀ u ∈ isotypicCuspSubmodule L
          (productionPinsOf L (⋃ x ∈ TL, (· * x) '' centreCutSiegelSet L cL uL d₁L d₂L)
            (fun N => levelOne (𝓞 L) L N ⊓ finiteAdelicGL2Subgroup L) (fun v => heckeGen (𝓞 L) L v)
            (adelicBox L)) ξL (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) NK) SL Ψ
        ⊓ archCutSubmodule L tysL,
      convOp L φ u ∈ isotypicCuspSubmodule L
          (productionPinsOf L (⋃ x ∈ TL, (· * x) '' centreCutSiegelSet L cL uL d₁L d₂L)
            (fun N => levelOne (𝓞 L) L N ⊓ finiteAdelicGL2Subgroup L) (fun v => heckeGen (𝓞 L) L v)
            (adelicBox L)) ξL (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) NK) SL Ψ ∧
        convOp L φ u ∈ cuspMemberSubmodule L Φ₀ ξL := by
  intro u hu
  have hpres := convOp_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_isUnitFactorizableAboveOfType
    K L cL uL d₁L d₂L TL hdL hcL hd₁L hcovL ξL NK SK SL hSL hNS Ψ tysL φ hφ u hu
  refine ⟨hpres.1, ?_⟩
  have hle : isotypicCuspSubmodule L
      (productionPinsOf L (⋃ x ∈ TL, (· * x) '' centreCutSiegelSet L cL uL d₁L d₂L)
        (fun N => levelOne (𝓞 L) L N ⊓ finiteAdelicGL2Subgroup L) (fun v => heckeGen (𝓞 L) L v)
        (adelicBox L)) ξL (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) NK) SL Ψ ≤ cuspMemberSubmodule L Φ₀ ξL :=
    isotypicCuspSubmodule_le_cuspMemberSubmodule L cL uL d₁L d₂L TL hdL hcovL ξL
      (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) NK) SL Ψ hΦ₀
  exact hle hpres.1

/-! ## Zone 2 — right convolution is bounded in both norms on the same centre-cut Siegel window -/

theorem rightConv_bounded_and_memLp_two_on_window
    (F : Type) [Field F] [NumberField F]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hc : 0 < c) (hd : d₁ < d₂)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).Z →* ℂˣ)
    (φ : AdelicGL2 (𝓞 F) F → ℂ)
    (hφ : IsCuspAutomorphicFnAt F
      (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ φ)
    (hcont : Continuous φ)
    (f : AdelicGL2 (𝓞 F) F → ℂ) (hf : IsFactorizableTestFn F f) :
    IsBoundedOnSiegelWindows F (rightConv F φ f) ∧
      MemLp (rightConv F φ f) 2
        ((adelicGLHaar (Fin 2) (𝓞 F) F).restrict
          (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)) :=
  ⟨isBoundedOnSiegelWindows_rightConv_of_isCuspAutomorphicFnAt_of_coversModCentre F c u d₁ d₂ T hd hcov
      ξ φ hφ hcont f hf,
    memLp_two_rightConv_restrict_of_isCuspAutomorphicFnAt_of_coversModCentre_of_pos F c u d₁ d₂ T hc hd
      hcov ξ φ hφ hcont f hf⟩

end SetAF119Consumer

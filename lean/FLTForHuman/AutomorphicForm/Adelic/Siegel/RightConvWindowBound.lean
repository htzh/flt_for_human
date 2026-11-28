/-
Right convolution is bounded on Siegel windows.

For a cusp form `φ` at level whose window covers the centre and a factorizable test function `f`, the
function `rightConv K φ f` satisfies the *predicate* `IsBoundedOnSiegelWindows`: it is continuous and
bounded on every translate of a centre-cut Siegel set. This is the predicate form of SET-AF117's row 3
(`exists_norm_rightConv_mul_le_of_lt_localHeight_…`, the estimate itself) — the form the compactness
argument of the cuspidal decomposition consumes.

## The rows

* `AutomorphicForm.isBoundedOnSiegelWindows_rightConv_of_isCuspAutomorphicFnAt_of_coversModCentre` — 60 pin `S_` lines.

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_isBoundedOnSiegelWindows_rightConv_of_isCuspAutomorphicFnAt_of_coversModCentre.lean>

spec-pin: Theorems/Thm_AutomorphicForm_isBoundedOnSiegelWindows_rightConv_of_isCuspAutomorphicFnAt_of_coversModCentre.lean
spec-pin: P2M/Sol/S_AutomorphicForm_isBoundedOnSiegelWindows_rightConv_of_isCuspAutomorphicFnAt_of_coversModCentre.lean
-/
import FLTForHuman.AutomorphicForm.Adelic.ArchApproximation
import FLTForHuman.AutomorphicForm.Adelic.Basic
import FLTForHuman.AutomorphicForm.Adelic.Cusp.ArchTypeSubmodule
import FLTForHuman.AutomorphicForm.Adelic.Cusp.Constituent
import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentModulus
import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentRightConv
import FLTForHuman.AutomorphicForm.Adelic.Cusp.IsotypicVanishing
import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumCarrierAPI
import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumConvAction
import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumTranslation
import FLTForHuman.AutomorphicForm.Adelic.IsotypicCuspSpace
import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
import FLTForHuman.AutomorphicForm.Adelic.RightConvRegularity
import FLTForHuman.AutomorphicForm.Adelic.RightConvSupBound
import FLTForHuman.AutomorphicForm.Adelic.Siegel.WindowCriterion
import FLTForHuman.NumberTheory.AdelicHaar.MulRightInvariant

set_option autoImplicit false
-- the rows' statements bind `letI`/instances for the adelic measures
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory Matrix AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open NumberField.AdelicHaar Filter Topology
open AutomorphicForm.CuspidalConstituent
open scoped Classical ENNReal NNReal ProbabilityTheory nonZeroDivisors

namespace AutomorphicForm

theorem isBoundedOnSiegelWindows_rightConv_of_isCuspAutomorphicFnAt_of_coversModCentre
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (χ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (φ : AdelicGL2 (𝓞 K) K → ℂ)
    (hφ : IsCuspAutomorphicFnAt K
      (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) χ φ)
    (hcont : Continuous φ)
    (f : AdelicGL2 (𝓞 K) K → ℂ)
    (hf : IsFactorizableTestFn K f) :
    IsBoundedOnSiegelWindows K (rightConv K φ f) := by
  intro c' u' d₁' d₂' T' hc' hd₁'
  have key : ∀ t : AdelicGL2 (𝓞 K) K, ∃ C : ℝ,
      ∀ s ∈ centreCutSiegelSet K c' u' d₁' d₂', ‖rightConv K φ f (s * t)‖ ≤ C := by
    intro t
    obtain ⟨Ccap, C₁, hhigh⟩ :=
      exists_norm_rightConv_mul_le_of_lt_localHeight_of_isCuspAutomorphicFnAt_of_coversModCentre K c u
        d₁ d₂ T hd hcov χ φ hφ hcont f hf c' u' d₁' d₂' t hc' hd₁'
    have hcpt : IsCompact (centreCutSiegelSet K c' u' d₁' d₂' ∩
        {g | ∀ w : InfinitePlace K,
          localHeight (archComponent K w (glArch (𝓞 K) K g)) ≤ Ccap}) :=
      isCompact_centreCutSiegelSet_inter_heightCap K hc' hd₁'
    have hcont' : Continuous (rightConv K φ f) :=
      (continuous_rightConv_and_contDiff_of_isFactorizableTestFn K φ hcont f hf).1
    have hmul : Continuous fun a : AdelicGL2 (𝓞 K) K => a * t := continuous_id.mul continuous_const
    obtain ⟨C₂, hC₂⟩ := (hcpt.image hmul).exists_bound_of_continuousOn hcont'.continuousOn
    refine ⟨max C₁ C₂, fun s hs => ?_⟩
    by_cases hcap : ∀ w : InfinitePlace K,
        localHeight (archComponent K w (glArch (𝓞 K) K s)) ≤ Ccap
    · exact (hC₂ (s * t) ⟨s, ⟨hs, hcap⟩, rfl⟩).trans (le_max_right _ _)
    · simp only [not_forall, not_le] at hcap
      exact (hhigh s hs hcap).trans (le_max_left _ _)
  choose Cof hCof using key
  refine ⟨∑ t ∈ T', max (Cof t) 0, fun g hg => ?_⟩
  obtain ⟨t, ht, hg'⟩ := Set.mem_iUnion₂.mp hg
  obtain ⟨s, hs, rfl⟩ := hg'
  calc ‖rightConv K φ f (s * t)‖ ≤ Cof t := hCof t s hs
    _ ≤ max (Cof t) 0 := le_max_left _ _
    _ ≤ ∑ t ∈ T', max (Cof t) 0 :=
        Finset.single_le_sum (f := fun t => max (Cof t) 0) (fun i _ => le_max_right _ _) ht

end AutomorphicForm

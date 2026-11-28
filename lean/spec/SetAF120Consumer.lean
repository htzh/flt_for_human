/-
SET-AF120's consumer zone: the ample-window comparison read as an approximation by the reference
realisation's translate span.

The row's headline gives, for every `ε`, a finite sum of right translates of `R.toFun` that is
within `ε` of `R'.toFun` in the window's squared `L²` integral. A finite sum of translates is by
construction an element of `translateSpan K R.toFun` — the submodule the pairing modules are written
against (`mem_translateSpan_iff`) — so the headline is exactly the statement that the window
restriction of `R'.toFun` is approximated by that submodule. Stating it that way is what the
pretrace formula consumes: the approximation lives in the space the pairing is defined on, not in a
sum written out by hand.

No `#check`s: the zone states something no single module of the row states.
-/
import FLTForHuman.AutomorphicForm.Adelic.Siegel.AmpleWindowComparison
import FLTForHuman.AutomorphicForm.Adelic.Siegel.CompactSlabComparison

set_option autoImplicit false
-- the row's statements bind `letI`/instances for the adelic measures
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory Filter Topology
open NumberField.AdelicHaar
open AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open CompactSlabComparison
open scoped Classical ENNReal NNReal ProbabilityTheory nonZeroDivisors

namespace SetAF120Consumer

/-- The window approximation can be taken **inside the translate span** of the reference
realisation: the headline's finite sum of translates is an element of
`translateSpan K R.toFun`, so the comparison reads as an approximation by that submodule rather
than by an ad-hoc linear combination. -/
theorem exists_mem_translateSpan_window_lintegral_sub_lt
    (K : Type) [Field K] [NumberField K] (c u d₁ d₂ κ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hd : d₁ < d₂)
    (hκ : 1 ≤ κ)
    (hc : 0 < c)
    (hd₁ : 0 < d₁)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple K c u d₁ d₂ κ))
    (Θ Θ' : HeckeEigensystem K ℂ)
    (hΘ : Θ.AgreesAwayFromFinite Θ')
    (R : SmoothCuspRealizationAt K
      (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple K c u d₁ d₂ κ)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ.toRawCentral)
    (hR : IsGenuineCuspRealizationAt K
      (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple K c u d₁ d₂ κ)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ.toRawCentral R)
    (R' : SmoothCuspRealizationAt K
      (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple K c u d₁ d₂ κ)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ'.toRawCentral)
    (hR' : IsGenuineCuspRealizationAt K
      (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple K c u d₁ d₂ κ)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ'.toRawCentral R') :
    ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ ψ ∈ translateSpan K R.toFun,
        ∫⁻ y in ⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple K c u d₁ d₂ κ,
            (‖R'.toFun y - ψ y‖₊ : ℝ≥0∞) ^ 2
              ∂(adelicGLHaar (Fin 2) (𝓞 K) K) < ε := by
  intro ε hε
  obtain ⟨s, l, hs⟩ :=
    exists_setLIntegral_sub_sum_translate_sq_lt_of_agreesAwayFromFinite_of_coversModCentre_ample
      K c u d₁ d₂ κ T hd hκ hc hd₁ hcov Θ Θ' hΘ R hR R' hR' ε hε
  refine ⟨∑ h ∈ s, l h • (fun z : AdelicGL2 (𝓞 K) K => R.toFun (z * h)), ?_, ?_⟩
  · rw [mem_translateSpan_iff]
    have hmem : ∀ h ∈ s,
        (fun z : AdelicGL2 (𝓞 K) K => R.toFun (z * h)) ∈
          Submodule.span ℂ
            (Set.range fun h : AdelicGL2 (𝓞 K) K => fun z : AdelicGL2 (𝓞 K) K => R.toFun (z * h)) :=
      fun h _ => Submodule.subset_span ⟨h, rfl⟩
    have hsum := Submodule.sum_mem
      (Submodule.span ℂ
        (Set.range fun h : AdelicGL2 (𝓞 K) K => fun z : AdelicGL2 (𝓞 K) K => R.toFun (z * h)))
      (fun h hh => Submodule.smul_mem _ (l h) (hmem h hh))
    exact hsum
  · simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hs

end SetAF120Consumer

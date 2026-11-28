/-
SET-AF117's consumer zone: two cross-module compositions built from the set's six rows.

**Zone 1 — the two right-convolution estimates hold simultaneously.** SET-AF117's orders A and B prove
two estimates of the same operator `R(f) = (· * f)` for the same cuspidal data on the same centre-cut
Siegel window: a uniform constant (A, row 3) and an `archHeight^{-k}` decay (B). This zone composes them
into one statement — the `min` of the two bounds — under a single local-height cap, which is the form the
class-sum growth estimates read.

**Zone 2 — the partial Euler product at the trivial character is a meromorphic continuation of `ζ_K`.**
SET-AF117's order D gives, for a finite `S`, chosen uniformisers and a continuous unitary idèle-class
character `χ`, an `L` meromorphic on `ℂ` with `L s = (∏' v ∉ S, (1 - χ_v(ϖ_v) N(v)^{-s}))⁻¹` for
`Re s > 1`. At `χ = 1` and `S = ∅` the product is the Dedekind zeta's own Euler product, so `L` agrees
with `ζ_K` on `Re s > 1` and therefore *is* a meromorphic continuation of `ζ_K` to all of `ℂ` — the D–S
column's D-series step read on the zeta function itself, and the statement the pin's Dedekind-zeta rows
(e.g. `dedekindZeta_ne_zero_of_one_lt_re`) are proved against. The composition uses the port's
`NumberField.ZetaEuler` Euler product, and it is the first place where the D row's `L` is identified.

No `#check`s: each zone proves a statement that no single module of the set states.
-/
import FLTForHuman.AutomorphicForm.Adelic.RightConvSupBound
import FLTForHuman.AutomorphicForm.Adelic.RightConvCuspDecay
import FLTForHuman.NumberTheory.NumberField.TateGlobal.PartialEulerProduct
import FLTForHuman.NumberTheory.LSeries.DedekindZetaEuler

set_option autoImplicit false

-- The rows' statements bind `letI`/instances for the adelic measures; the same allowance the port's
-- modules take.
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory Matrix AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open NumberField.AdelicHaar Filter Topology
open scoped Classical ENNReal NNReal ProbabilityTheory

namespace SetAF117Consumer

/-! ## Zone 1 — the uniform bound and the `archHeight` decay, at once

Orders A and B prove their two estimates from the same hypotheses and on the same window
(`centreCutSiegelSet K c' u' d₁' d₂'`, right translate by `t`, under a local-height cap at some
archimedean place). Their constants differ, so the honest combined statement takes one cap — the maximum
of the two — and concludes the minimum of the two bounds. -/

/-- Zone 1 draft: the two right-convolution estimates of the same row, simultaneously. -/
theorem exists_norm_rightConv_le_min_of_lt_localHeight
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
    (hf : IsFactorizableTestFn K f)
    (c' u' d₁' d₂' : ℝ) (t : AdelicGL2 (𝓞 K) K) (hc' : 0 < c') (hd₁' : 0 < d₁') (k : ℕ) :
    ∃ Ccap C₁ C₂ : ℝ, ∀ s ∈ centreCutSiegelSet K c' u' d₁' d₂',
      (∃ w : InfinitePlace K, Ccap < localHeight (archComponent K w (glArch (𝓞 K) K s))) →
        ‖rightConv K φ f (s * t)‖ ≤ min C₁ (C₂ * (archHeight K (glArch (𝓞 K) K s))⁻¹ ^ k) := by
  obtain ⟨Ccap₁, C₁, h₁⟩ :=
    AutomorphicForm.exists_norm_rightConv_mul_le_of_lt_localHeight_of_isCuspAutomorphicFnAt_of_coversModCentre
      K c u d₁ d₂ T hd hcov χ φ hφ hcont f hf c' u' d₁' d₂' t hc' hd₁'
  obtain ⟨Ccap₂, C₂, h₂⟩ :=
    AutomorphicForm.exists_norm_rightConv_mul_le_mul_inv_archHeight_pow_of_lt_localHeight_of_isCuspAutomorphicFnAt_of_coversModCentre
      K c u d₁ d₂ T hd hcov χ φ hφ hcont f hf c' u' d₁' d₂' t hc' hd₁' k
  refine ⟨max Ccap₁ Ccap₂, C₁, C₂, fun s hs hcap => ?_⟩
  obtain ⟨w, hw⟩ := hcap
  refine le_min (h₁ s hs ⟨w, lt_of_le_of_lt (le_max_left _ _) hw⟩)
    (h₂ s hs ⟨w, lt_of_le_of_lt (le_max_right _ _) hw⟩)

/-! ## Zone 2 — the partial Euler product at the trivial character is a continuation of `ζ_K`

Order D's `L` is meromorphic on `ℂ` and, for the trivial character and `S = ∅`, agrees with
`dedekindZeta K` on `Re s > 1`; hence it continues `ζ_K` to the whole plane. The bridge is the port's own
Euler product `NumberField.ZetaEuler.hasProd_inv_one_sub_absNorm_cpow_neg_dedekindZeta`, inverted once
(the product is nonzero because `ζ_K` is), together with the empty-set removal on the `tprod`'s subtype.

The uniformizer hypothesis is the row's (`Valued.v (ϖ v) = ofAdd (-1)`); `S = ∅` still quantifies over
all finite places, so the consumer spells the existence out (the port holds the same six lines privately
in `AutomorphicForm/Adelic/EulerProductEntire.lean`). -/

/-- A uniformizer at every finite place, in the `Valued.v` spelling the D row takes (the port's
`EulerProductEntire.lean` holds this privately; the consumer zone spells it for itself). -/
theorem exists_uniformizer_valued_eq (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ ϖ : (v.adicCompletion K)ˣ, Valued.v (ϖ : v.adicCompletion K) = Multiplicative.ofAdd (-1 : ℤ) := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have hval : Valued.v (π : v.adicCompletion K) = Multiplicative.ofAdd (-1 : ℤ) := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hπ,
      WithZero.exp_eq_coe_ofAdd]
  have hne : (π : v.adicCompletion K) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hval
    exact WithZero.coe_ne_zero hval.symm
  exact ⟨Units.mk0 _ hne, hval⟩

/-- Zone 2 draft: D instantiated at the trivial character and `S = ∅` is a meromorphic
continuation of the Dedekind zeta function. -/
theorem exists_meromorphicOn_eq_dedekindZeta (K : Type) [Field K] [NumberField K] :
    ∃ L : ℂ → ℂ, MeromorphicOn L Set.univ ∧
      ∀ s : ℂ, 1 < s.re → L s = NumberField.dedekindZeta K s := by
  classical
  choose ϖ hϖ using fun v : HeightOneSpectrum (𝓞 K) => exists_uniformizer_valued_eq K v
  obtain ⟨L, hLmer, hL⟩ :=
    NumberField.TateGlobal.exists_meromorphicOn_eq_partialEulerProduct K (∅ : Finset (HeightOneSpectrum (𝓞 K)))
      ϖ hϖ (1 : (AdeleRing (𝓞 K) K)ˣ →* ℂˣ) continuous_const
      (fun x => by simp) (fun u => by simp)
  refine ⟨L, hLmer, fun s hs => ?_⟩
  have hζ : NumberField.dedekindZeta K s ≠ 0 := NumberField.ZetaEuler.dedekindZeta_ne_zero K hs
  have hp : HasProd (fun v : HeightOneSpectrum (𝓞 K) =>
      (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹) (NumberField.dedekindZeta K s) :=
    NumberField.ZetaEuler.hasProd_inv_one_sub_absNorm_cpow_neg_dedekindZeta K s hs
  have hp' : HasProd (fun v : HeightOneSpectrum (𝓞 K) =>
      1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) (NumberField.dedekindZeta K s)⁻¹ := by
    have := hp.inv₀ hζ
    simpa [inv_inv] using this
  set F : HeightOneSpectrum (𝓞 K) → ℂ := fun v =>
    1 - ((NumberField.TateGlobal.localChar (1 : (AdeleRing (𝓞 K) K)ˣ →* ℂˣ) v (ϖ v) : ℂˣ) : ℂ)
      * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) with hF
  set G : HeightOneSpectrum (𝓞 K) → ℂ :=
    fun v => 1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) with hG
  have h1 : (∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ (∅ : Finset (HeightOneSpectrum (𝓞 K)))}, F v)
      = (∏' v, F v) :=
    tprod_subtype_eq_of_mulSupport_subset (f := F)
      (s := {v | v ∉ (∅ : Finset (HeightOneSpectrum (𝓞 K)))}) (by simp)
  have h2 : (∏' v, F v) = (∏' v, G v) := by
    refine tprod_congr fun v => ?_
    simp [F, G, NumberField.TateGlobal.localChar]
  have h3 : (∏' v, G v) = (NumberField.dedekindZeta K s)⁻¹ := hp'.tprod_eq
  rw [hL s hs, h1, h2, h3, inv_inv]

end SetAF117Consumer

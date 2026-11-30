/-
SET-AF127's consumer zone: the set's rows composed with each other.  Not wired (no statement wire);
it is elaborated by hand:

  cd lean && lake env lean spec/SetAF127Consumer.lean     -- exit 0, no output

Zone 1 — order C's two rows at one eigensystem: the first row gives the `L`-function with its simple
pole at `1`, its analyticity on `(1, ∞)`, its `S₀`-cut Euler product and the non-vanishing of every
local factor outside `S₀`; the second row gives one finite `S₁` that works for *every* larger `S`.
Taking `S := S₁ ∪ S₀` composes them: for that single `S` there is one `Λ` with the pole, the
analyticity and the `S`-cut Euler product **and** all its local factors outside `S` non-zero.  Neither
row states the bundle: row 1 has the non-vanishing only at its own `S₀`, row 2 has the product at every
`S ⊇ S₁` but no non-vanishing.

Zone 2 — order B's growth row, specialised to a fixed `σ ∈ (1, 2)`: the summability half of the
coefficient bound, which is what an `L`-series convergence proof consumes.  (The zone is a projection by
design: the row's content is the `log (1/(σ-1)) + C` bound, and the consumer's job is to show the module
composes with the import chain.)

The three modules are touched transitively by the imports: `RankinSelbergMeromorphic` imports
`RankinSelbergTestDataProduct`, which imports `RankinSelbergTestData`, so deleting any of the three
breaks zone 1; `RankinSelbergCoefficientGrowth` is zone 2's.
-/
import FLTForHuman.AutomorphicForm.Adelic.RankinSelbergTestDataProduct
import FLTForHuman.AutomorphicForm.Adelic.RankinSelbergMeromorphic
import FLTForHuman.AutomorphicForm.Adelic.RankinSelbergCoefficientGrowth

set_option autoImplicit false

open MeasureTheory NumberField NumberField.AdelicHaar NumberField.AdelicLevel NumberField.AdelicBox
open AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering IsDedekindDomain
open AutomorphicForm.CuspidalConstituent AutomorphicForm.SmoothCusp
open scoped NNReal

attribute [local instance] NumberField.AdelicHaar.glBorel

noncomputable section

namespace SetAF127Consumer

/-- Zone 1: the `L`-function at one set `S` — pole at `1`, analyticity on `(1, ∞)`, the `S`-cut Euler
product on a right half-plane, and every local factor outside `S` non-zero. -/
example (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (Θ : HeckeEigensystem K ℂ)
    (hΘ : IsArithGenuineCuspRealizable K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) Θ) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∃ σ₀ : ℝ, ∃ Λ : ℂ → ℂ,
      meromorphicOrderAt Λ 1 = -1 ∧
      (∀ σ : ℝ, 1 < σ → AnalyticAt ℂ Λ (σ : ℂ)) ∧
      (∀ s : ℂ, σ₀ < s.re →
        HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} =>
          ((LanglandsTunnell.RankinSelberg.rsEulerPoly (Θ.a v.1 / Θ.b v.1) (Θ.b v.1)⁻¹ (Θ.a v.1)
            (Θ.b v.1) 0).eval (((Ideal.absNorm v.1.asIdeal : ℕ) : ℂ) ^ (-s)))⁻¹) (Λ s)) ∧
      ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
        (LanglandsTunnell.RankinSelberg.rsEulerPoly (Θ.a v / Θ.b v) (Θ.b v)⁻¹ (Θ.a v) (Θ.b v) 0).eval
          ((((Ideal.absNorm v.asIdeal : ℕ) : ℂ))⁻¹) ≠ 0 := by
  classical
  obtain ⟨S₀, σ₀₀, Λ₀, -, hord₀, hreal₀, hprod₀, hne₀⟩ :=
    AutomorphicForm.exists_finset_lt_one_meromorphicOn_meromorphicOrderAt_one_eq_neg_one_analyticAt_hasProd_rsEulerPoly_self
      K c u d₁ d₂ T hc hd₁ hd hcov Θ hΘ
  obtain ⟨S₁, hS₁⟩ :=
    AutomorphicForm.exists_finset_forall_lt_one_meromorphicOn_meromorphicOrderAt_one_eq_neg_one_analyticAt_hasProd_rsEulerPoly_self
      K c u d₁ d₂ T hc hd₁ hd hcov Θ hΘ
  obtain ⟨σ₀, Λ, -, hord, hreal, hprod⟩ := hS₁ (S₁ ∪ S₀) Finset.subset_union_left
  exact ⟨S₁ ∪ S₀, σ₀, Λ, hord, hreal, hprod,
    fun v hv => hne₀ v fun h => hv (Finset.mem_union_right S₁ h)⟩

/-- Zone 2: the summability of `∑_p ‖a_p‖² p^{-σ}` for `1 < σ < 2`, from order B's growth row. -/
example (Φ : AutomorphicForm.HeckeEigensystem ℚ ℂ)
    (hΦ : AutomorphicForm.IsArithGenuineCuspRealizable ℚ (AutomorphicForm.productionPinsGeneral ℚ) Φ)
    (SQ₀ : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (hb : ∀ p : HeightOneSpectrum (𝓞 ℚ), p ∉ SQ₀ → ‖Φ.b p‖ = 1)
    (σ : ℝ) (hσ₁ : 1 < σ) (hσ₂ : σ < 2) :
    Summable (fun p : HeightOneSpectrum (𝓞 ℚ) => ‖Φ.a p‖ ^ 2 * (Ideal.absNorm p.asIdeal : ℝ) ^ (-σ)) :=
  ((AutomorphicForm.exists_tsum_norm_a_sq_mul_rpow_absNorm_le_log_of_isArithGenuineCuspRealizable
    Φ hΦ SQ₀ hb).choose_spec σ hσ₁ hσ₂).1

end SetAF127Consumer

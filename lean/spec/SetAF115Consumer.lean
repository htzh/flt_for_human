import FLTForHuman.AutomorphicForm.Adelic.WeylIntertwiningTendstoMaximalCompact
import FLTForHuman.AutomorphicForm.Adelic.WeylIntertwiningContinuation
import FLTForHuman.NumberTheory.AdelicFourier.PoissonNormalized
import FLTForHuman.NumberTheory.AdelicFourier.SchwartzClosure

set_option autoImplicit false

noncomputable section

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open NumberField.InfinitePlace NumberField.AdelicHaar NumberField.AdelicFourier
open MeasureTheory AutomorphicForm AutomorphicForm.WindowedSiegel Filter Topology
open scoped Classical NNReal nonZeroDivisors

-- The rows' statements bind `letI := adeleBorel`, and the proof's own measurable structure is
-- load-bearing for `adelicAddHaar`; the same allowance the port's modules take.
set_option linter.style.haveILetI false

namespace SetAF115Consumer

/-! ## Zone 1 — the regularised Weyl difference vanishes for a maximal-compact element

SET-AF114's `Mreg` row regularises `(s - 1/2) * covolume⁻¹ * W(φ s, ·)` on `Re s > a`; this set's
order B proves `(s - 1/2) * (W(φ s, k) - W(φ s, 1)) → 0` for *every* `k` in the finite-integral part of
`GL₂` whose archimedean components are row isometries — the general form of the previous set's
single-place and local-Weyl rows. Composed, the regularised difference `Mreg s k - Mreg s 1` vanishes at
`s = 1/2` along `Re s > 1/2` for such a `k`. -/

theorem tendsto_regularisedWeyl_sub_nhds_zero_of_mem_maximalCompact (F : Type) [Field F] [NumberField F] :
    let α : (AdeleRing (𝓞 F) F)ˣ →* ℝˣ :=
      ((NNReal.toRealHom : ℝ≥0 →+* ℝ).toMonoidHom.comp
        (distribHaarChar (AdeleRing (𝓞 F) F))).toHomUnits
    ∀ (hα : ∀ t, 0 < ((α t : ℝˣ) : ℝ))
      (φ : ℂ → AdelicGL2 (𝓞 F) F → ℂ)
      (_hφ : ∀ s, IsInducedSection (𝓞 F) F (etaFst 1 α hα s) (etaSnd 1 α hα s) (φ s))
      (_hφK : ∀ s, IsArchKFinite F (φ s))
      (_hφf : ∀ s, IsKfSmooth F (φ s))
      (_hφjc : Continuous (fun p : ℂ × AdelicGL2 (𝓞 F) F => φ p.1 p.2))
      (_hφhol : ∀ g, Differentiable ℂ (fun s => φ s g))
      (k : AdelicGL2 (𝓞 F) F)
      (_hkf : glFin (𝓞 F) F k ∈ finiteIntegralGL2 (𝓞 F) F)
      (_hka : ∀ w : InfinitePlace F, IsRowIsometry (archComponent F w (glArch (𝓞 F) F k))),
    letI := NumberField.AdelicHaar.adeleBorel (𝓞 F) F
    ∃ (a : ℝ) (Mreg : ℂ → AdelicGL2 (𝓞 F) F → ℂ), a < 1 / 2 ∧
      (∀ h : AdelicGL2 (𝓞 F) F, AnalyticOnNhd ℂ (fun s => Mreg s h) {s : ℂ | a < s.re}) ∧
      ContinuousOn (fun p : ℂ × AdelicGL2 (𝓞 F) F => Mreg p.1 p.2)
        ({s : ℂ | a < s.re} ×ˢ Set.univ) ∧
      (∀ s : ℂ, a < s.re →
        IsInducedSection (𝓞 F) F (etaFst 1 α hα (-s)) (etaSnd 1 α hα (-s)) (Mreg s)) ∧
      Tendsto (fun s : ℂ => Mreg s k - Mreg s 1)
        (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2 : ℂ)) (𝓝 0) := by
  intro α hα φ hφ hφK hφf hφjc hφhol k hkf hka
  letI : MeasurableSpace (AdeleRing (𝓞 F) F) := NumberField.AdelicHaar.adeleBorel (𝓞 F) F
  obtain ⟨a, Mreg, ha, hana, hagree, hcont, hind⟩ :=
    exists_analyticOnNhd_sub_one_half_mul_weylIntertwiningIntegral_isInducedSection_of_isArchKFinite_family
      F hα φ hφ hφK hφf hφjc hφhol
  refine ⟨a, Mreg, ha, hana, hcont, hind, ?_⟩
  have hB : Tendsto (fun s : ℂ => (s - 1 / 2) *
      (weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) k
        - weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) 1))
      (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2 : ℂ)) (𝓝 0) :=
    tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_apply_one_nhds_zero_of_mem_maximalCompact
      F hα φ hφ hφK hφf hφjc hφhol k hkf hka
  have hc : Tendsto (fun s : ℂ => (((adelicAddHaar (𝓞 F) F) (adelicBox F)).toReal : ℂ)⁻¹ *
      ((s - 1 / 2) *
        (weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) k
          - weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) 1)))
      (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2 : ℂ)) (𝓝 0) := by
    simpa using hB.const_mul (((adelicAddHaar (𝓞 F) F) (adelicBox F)).toReal : ℂ)⁻¹
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have has : a < s.re := lt_trans ha hs
  rw [hagree s k hs, hagree s 1 hs]
  ring

/-! ## Zone 2 — Poisson summation applied to a Fourier transform

Order C proves the normalized Poisson summation for every `f ∈ schwartzBruhat F`; SET-AF114's
unrestricted closure row says `fourierIntegral ψ μ` maps that space into itself. Applied to the
transform, the identity closes on itself: the sum of the Fourier transform over the rational lattice
is the inverse covolume times the sum of the *twice*-transformed function — the step the
functional-equation argument iterates. -/

theorem tsum_fourierIntegral_eq_inv_measure_mul_tsum_fourierIntegral_fourierIntegral
    (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    (μ : MeasureTheory.Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure]
    {ψ : AddChar (AdeleRing (𝓞 F) F) ℂ} (hψ : IsGlobalAddChar F ψ)
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ schwartzBruhat F) :
    ∑' ξ : F, fourierIntegral ψ μ f (algebraMap F (AdeleRing (𝓞 F) F) ξ)
      = ((μ (AdelicBox.adelicBox F)).toReal : ℂ)⁻¹ *
          ∑' ξ : F,
            fourierIntegral ψ μ (fourierIntegral ψ μ f) (algebraMap F (AdeleRing (𝓞 F) F) ξ) :=
  tsum_eq_inv_measure_mul_tsum_fourierIntegral F μ hψ
    (fourierIntegral_mem_schwartzBruhat F μ hψ hf)

end SetAF115Consumer

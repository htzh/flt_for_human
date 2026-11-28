import FLTForHuman.AutomorphicForm.Adelic.WeylIntertwiningTendsto
import FLTForHuman.AutomorphicForm.Adelic.WeylIntertwiningContinuation
import FLTForHuman.AutomorphicForm.Adelic.Cusp.WhittakerMaximalCompact
import FLTForHuman.AutomorphicForm.Adelic.WhittakerDiagOneContinuation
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

namespace SetAF114Consumer

/-! ## Zone 1 — the unrestricted Schwartz–Bruhat closure composes with integrability and iteration

The unrestricted closure (AF114C) says the Fourier transform of a Schwartz–Bruhat function is again
one, for an *arbitrary* global additive character. Composed with `integrable_of_mem_schwartzBruhat`
the transform is integrable, and applied twice the space is closed under the iterated transform: the
three facts the functional-equation argument consumes, at one arbitrary character. -/

theorem fourierIntegral_mem_and_integrable_and_iterate
    (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    (μ : MeasureTheory.Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure]
    {ψ : AddChar (AdeleRing (𝓞 F) F) ℂ} (hψ : IsGlobalAddChar F ψ)
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ schwartzBruhat F) :
    fourierIntegral ψ μ f ∈ schwartzBruhat F ∧ Integrable (fourierIntegral ψ μ f) μ ∧
      fourierIntegral ψ μ (fourierIntegral ψ μ f) ∈ schwartzBruhat F := by
  have h1 : fourierIntegral ψ μ f ∈ schwartzBruhat F :=
    fourierIntegral_mem_schwartzBruhat F μ hψ hf
  exact ⟨h1, integrable_of_mem_schwartzBruhat F μ h1,
    fourierIntegral_mem_schwartzBruhat F μ hψ h1⟩

/-! ## Zone 2 — the regularised Weyl integral's boundary difference vanishes at `s = 1/2`

AF114C's row produces, for a `K`-finite smooth family of induced sections, a regularisation
parameter `a < 1/2` and a holomorphic `Mreg` that agrees with
`(s - 1/2) * covolume⁻¹ * W(φ s, ·)` on `Re s > 1/2`; AF114B's first row proves the corresponding
`(s - 1/2) * (W(φ s, k) - W(φ s, 1)) → 0` for a flat family and an archimedean-supported `k`.
Composed, the *regularised* difference `Mreg s k - Mreg s 1` has limit `0` at `1/2` along `Re s > 1/2`
— the two orders' statements, with no new analysis. -/

theorem tendsto_regularisedWeyl_sub_nhds_zero_of_flat_family (F : Type) [Field F] [NumberField F] :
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
      (_hφflat : ∀ (s s' : ℂ) (k : AdelicGL2 (𝓞 F) F),
          glFin (𝓞 F) F k ∈ finiteIntegralGL2 (𝓞 F) F →
          (∀ w : InfinitePlace F, IsRowIsometry (archComponent F w (glArch (𝓞 F) F k))) →
          φ s k = φ s' k)
      (w : InfinitePlace F) (k : AdelicGL2 (𝓞 F) F)
      (_hkf : glFin (𝓞 F) F k = 1)
      (_hka : ∀ w' : InfinitePlace F, w' ≠ w → archComponent F w' (glArch (𝓞 F) F k) = 1)
      (_hkw : IsRowIsometry (archComponent F w (glArch (𝓞 F) F k))),
    letI := NumberField.AdelicHaar.adeleBorel (𝓞 F) F
    ∃ (a : ℝ) (Mreg : ℂ → AdelicGL2 (𝓞 F) F → ℂ), a < 1 / 2 ∧
      (∀ h : AdelicGL2 (𝓞 F) F, AnalyticOnNhd ℂ (fun s => Mreg s h) {s : ℂ | a < s.re}) ∧
      ContinuousOn (fun p : ℂ × AdelicGL2 (𝓞 F) F => Mreg p.1 p.2)
        ({s : ℂ | a < s.re} ×ˢ Set.univ) ∧
      (∀ s : ℂ, a < s.re →
        IsInducedSection (𝓞 F) F (etaFst 1 α hα (-s)) (etaSnd 1 α hα (-s)) (Mreg s)) ∧
      Tendsto (fun s : ℂ => Mreg s k - Mreg s 1)
        (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2 : ℂ)) (𝓝 0) := by
  intro α hα φ hφ hφK hφf hφjc hφhol hφflat w k hkf hka hkw
  letI : MeasurableSpace (AdeleRing (𝓞 F) F) := NumberField.AdelicHaar.adeleBorel (𝓞 F) F
  obtain ⟨a, Mreg, ha, hana, hagree, hcont, hind⟩ :=
    exists_analyticOnNhd_sub_one_half_mul_weylIntertwiningIntegral_isInducedSection_of_isArchKFinite_family
      F hα φ hφ hφK hφf hφjc hφhol
  refine ⟨a, Mreg, ha, hana, hcont, hind, ?_⟩
  have hB : Tendsto (fun s : ℂ => (s - 1 / 2) *
      (weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) k
        - weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) 1))
      (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2 : ℂ)) (𝓝 0) :=
    tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_nhds_zero_of_flat_family_of_archSupportedAt
      F hα φ hφ hφK hφf hφjc hφhol hφflat w k hkf hka hkw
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

end SetAF114Consumer

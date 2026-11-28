import FLTForHuman.AutomorphicForm.Adelic.WeylIntertwiningTendstoMaximalCompact
import FLTForHuman.AutomorphicForm.Adelic.WeylIntertwiningContinuation
import FLTForHuman.NumberTheory.NumberField.TateGlobal.ZetaIntegralContinuation
import FLTForHuman.NumberTheory.AdelicFourier.SchwartzClosure

set_option autoImplicit false

noncomputable section

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open NumberField.InfinitePlace NumberField.AdelicHaar NumberField.AdelicFourier NumberField.TateGlobal
open MeasureTheory AutomorphicForm AutomorphicForm.WindowedSiegel Filter Topology
open scoped Classical NNReal nonZeroDivisors

-- The rows' statements bind `letI := adeleBorel`, and the proof's own measurable structure is
-- load-bearing for `adelicAddHaar`; the same allowance the port's modules take.
set_option linter.style.haveILetI false

namespace SetAF116Consumer

/-! ## Zone 1 — the regularised Weyl difference vanishes for a non-flat family and every `g`

SET-AF116's order B drops the flat-family hypothesis and the `k`-support hypotheses of the previous
set's Weyl-limit rows: for a family that is only `IsArchKFinite`, `(s - 1/2) * (W(φ s, g) - W(φ s, 1)) → 0`
for **every** `g : AdelicGL2`. Composed with SET-AF114's `Mreg` (which needs only
`IsArchKFinite`/`IsKfSmooth`/holomorphy, and regularises the integral on `Re s > a`), the regularised
difference vanishes at `s = 1/2` in the same generality — no flatness, no support hypothesis. This is
the previous set's zone-1 composition with its two hypotheses removed. -/

theorem tendsto_regularisedWeyl_sub_nhds_zero_of_isArchKFinite_family (F : Type) [Field F] [NumberField F] :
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
      (g : AdelicGL2 (𝓞 F) F),
    letI := NumberField.AdelicHaar.adeleBorel (𝓞 F) F
    ∃ (a : ℝ) (Mreg : ℂ → AdelicGL2 (𝓞 F) F → ℂ), a < 1 / 2 ∧
      (∀ h : AdelicGL2 (𝓞 F) F, AnalyticOnNhd ℂ (fun s => Mreg s h) {s : ℂ | a < s.re}) ∧
      ContinuousOn (fun p : ℂ × AdelicGL2 (𝓞 F) F => Mreg p.1 p.2)
        ({s : ℂ | a < s.re} ×ˢ Set.univ) ∧
      (∀ s : ℂ, a < s.re →
        IsInducedSection (𝓞 F) F (etaFst 1 α hα (-s)) (etaSnd 1 α hα (-s)) (Mreg s)) ∧
      Tendsto (fun s : ℂ => Mreg s g - Mreg s 1)
        (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2 : ℂ)) (𝓝 0) := by
  intro α hα φ hφ hφK hφf hφjc hφhol g
  letI : MeasurableSpace (AdeleRing (𝓞 F) F) := NumberField.AdelicHaar.adeleBorel (𝓞 F) F
  obtain ⟨a, Mreg, ha, hana, hagree, hcont, hind⟩ :=
    exists_analyticOnNhd_sub_one_half_mul_weylIntertwiningIntegral_isInducedSection_of_isArchKFinite_family
      F hα φ hφ hφK hφf hφjc hφhol
  refine ⟨a, Mreg, ha, hana, hcont, hind, ?_⟩
  have hB : Tendsto (fun s : ℂ => (s - 1 / 2) *
      (weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) g
        - weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) 1))
      (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2 : ℂ)) (𝓝 0) :=
    tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_apply_one_nhds_zero_of_isArchKFinite_family
      F hα φ hφ hφK hφf hφjc hφhol g
  have hc : Tendsto (fun s : ℂ => (((adelicAddHaar (𝓞 F) F) (adelicBox F)).toReal : ℂ)⁻¹ *
      ((s - 1 / 2) *
        (weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) g
          - weylIntertwiningIntegral (𝓞 F) F (adelicAddHaar (𝓞 F) F) (φ s) 1)))
      (𝓝[{s : ℂ | 1 / 2 < s.re}] (1 / 2 : ℂ)) (𝓝 0) := by
    simpa using hB.const_mul (((adelicAddHaar (𝓞 F) F) (adelicBox F)).toReal : ℂ)⁻¹
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have has : a < s.re := lt_trans ha hs
  rw [hagree s g hs, hagree s 1 hs]
  ring

/-! ## Zone 2 — the D2 zeta integral's involution, and the dual functional equation

Order C2 proves, for `f ∈ schwartzBruhat` and a continuous unitary idèle-class `χ`, that the D2 zeta
integral has a meromorphic continuation `Z` with `Z (1 - s) = zetaIntegral ν (𝓕 f) χ⁻¹ s` for
`Re s > 1`. Applied **twice** — once to `(f, χ)`, once to the dual pair `(𝓕 f, χ⁻¹)`, whose first
member is in `schwartzBruhat` by SET-AF114's unrestricted closure row — the two continuations are
interchanged by `s ↦ 1 - s`:

  `Z (1 - s) = Z' s` for `Re s > 1`,

the `Z ↔ Z'` involution the functional-equation argument iterates. The three ingredients are three
different sets' rows: AF114's closure (to make `𝓕 f` admissible), and C2's row twice. -/

theorem exists_meromorphicOn_zetaIntegral_dual_eq
    (F : Type) [Field F] [NumberField F]
    [MeasurableSpace (AdeleRing (𝓞 F) F)ˣ] [BorelSpace (AdeleRing (𝓞 F) F)ˣ]
    (ν : MeasureTheory.Measure (AdeleRing (𝓞 F) F)ˣ) [ν.IsHaarMeasure]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    (μ : MeasureTheory.Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure]
    (hμ1 : μ (AdelicBox.adelicBox F) = 1)
    (ψ : AddChar (AdeleRing (𝓞 F) F) ℂ) (hψ : IsGlobalAddChar F ψ)
    (hψinf : ∀ x : InfiniteAdeleRing F,
        ψ (x, 0) = (Real.fourierChar (Algebra.trace ℝ (mixedEmbedding.mixedSpace F)
          (InfiniteAdeleRing.ringEquiv_mixedSpace F x)) : ℂ))
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ schwartzBruhat F)
    {χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ} (hχc : Continuous ⇑χ)
    (hχu : IsUnitaryChar (𝓞 F) F χ) (hχF : IsIdeleClassChar (𝓞 F) F χ) :
    ∃ Z Z' : ℂ → ℂ, MeromorphicOn Z Set.univ ∧ MeromorphicOn Z' Set.univ ∧
      (∀ s : ℂ, 1 < s.re → Z s = zetaIntegral ν f χ s) ∧
      (∀ s : ℂ, 1 < s.re → Z' s = zetaIntegral ν (fourierIntegral ψ μ f) χ⁻¹ s) ∧
      (∀ s : ℂ, 1 < s.re → Z (1 - s) = Z' s) := by
  have hf' : fourierIntegral ψ μ f ∈ schwartzBruhat F :=
    fourierIntegral_mem_schwartzBruhat F μ hψ hf
  have hχc' : Continuous ⇑(χ⁻¹) := M4aD2Skeleton.continuous_inv_char F hχc
  have hχu' : IsUnitaryChar (𝓞 F) F (χ⁻¹) := M4aD2Skeleton.isUnitaryChar_inv_char F hχu
  have hχF' : IsIdeleClassChar (𝓞 F) F (χ⁻¹) := M4aD2Skeleton.isIdeleClassChar_inv_char F hχF
  obtain ⟨Z, hZm, hZa, hZf⟩ :=
    NumberField.TateGlobal.zetaIntegral_meromorphic_continuation_fe
      F ν μ hμ1 ψ hψ hψinf hf hχc hχu hχF
  obtain ⟨Z', hZ'm, hZ'a, hZ'f⟩ :=
    NumberField.TateGlobal.zetaIntegral_meromorphic_continuation_fe
      F ν μ hμ1 ψ hψ hψinf hf' hχc' hχu' hχF'
  exact ⟨Z, Z', hZm, hZ'm, hZa,
    fun s hs => by rw [hZ'a s hs], fun s hs => by rw [hZf s hs, ← hZ'a s hs]⟩

end SetAF116Consumer

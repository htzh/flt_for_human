/-
  # The cuspidal limit of the ratio along a translate

  If `x` is realised by the pair `(g, h)` of level-`Γ` modular forms (`x * qExp h = qExp g`,
  `h ≠ 0`) and `F` agrees with `realizeOf Γ x` in a punctured neighbourhood of every point, and
  every conjugate of `F` has a nonzero limit at the cusp, then the ratio
  `τ ↦ g (σ • τ) / h (σ • τ)` also has a nonzero limit at the cusp.

  The two inputs are the local identity `F (σ • w) = g (σ • w) / h (σ • w)`
  (`realizeOf_eq_div`, transported along `σ` by `tendsto_coe_smul_punctured`) and the
  `atImInfty` limit of `F ∘ σ`; the ratio is metrically squeezed against it
  (`Metric.tendsto_nhds`), with `h ∘ σ` eventually nonvanishing
  (`eventually_apply_smul_ne_zero`, from the `q`-expansion of `Γ`-translates of `h`).

  The statement is the pin's
  `ModularCurve.exists_tendsto_div_smul_of_eventuallyEq_realizeOf_of_tendsto`, the third missing
  premise of `ModularCurve.ord_eq_zero_of_not_mem_of_realizeOf_tendsto`.  Its `S_` file
  re-transcribes the cuspidal-limit block (`wd`, `exists_chart`, …) that the tree already carries
  publicly in `ModularCurve/Period/RealizeTendsto.lean`; those rows are imported, not copied.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_tendsto_div_smul_of_eventuallyEq_realizeOf_of_tendsto.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_exists_tendsto_div_smul_of_eventuallyEq_realizeOf_of_tendsto.lean

  **Wiring.**

  spec-pin: Theorems/Thm_ModularCurve_exists_tendsto_div_smul_of_eventuallyEq_realizeOf_of_tendsto.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_tendsto_div_smul_of_eventuallyEq_realizeOf_of_tendsto.lean
-/
module

public import FLTForHuman.ModularCurve.Period.RealizeTendsto
public import FLTForHuman.ModularCurve.ComplexPlaceDictionaryOf

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open UpperHalfPlane Filter
open scoped MatrixGroups Topology

namespace ModularCurve
namespace RealizeTendsto
namespace DivSmulGlue

open RealizeTendsto.CuspLimit

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (σ : SL(2, ℤ))

/-- The `Γ`-translate of a nonzero modular form is eventually nonzero at the cusp. -/
private theorem eventually_apply_smul_ne_zero {k : ℤ}
    (h : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) (hh : h ≠ 0) :
    ∀ᶠ τ in atImInfty, (h : ℍ → ℂ) (σ • τ) ≠ 0 := by
  have key := eventually_ne_zero_atImInfty (slash_periodic h σ) (slash_mdiff h σ)
    (slash_bddAtImInfty h σ) (qExpansion_slash_ne_zero h σ hh)
  filter_upwards [key] with τ hτ hc
  apply hτ
  rw [ModularForm.SL_slash_apply, hc, zero_mul]

/-- The Möbius action of `σ` on `ℍ` is continuous. -/
private theorem continuous_sl_smul : Continuous fun τ : ℍ => σ • τ := by
  show Continuous fun τ : ℍ => ((σ : GL (Fin 2) ℝ) • τ)
  exact continuous_const_smul _

/-- The punctured neighbourhood filter at a point of `ℍ` is nontrivial. -/
private theorem punctured_nhds_neBot (τ : ℍ) : (𝓝[≠] τ).NeBot := by
  rw [← not_not (a := (𝓝[≠] τ).NeBot), Filter.not_neBot, ← isOpen_singleton_iff_punctured_nhds]
  intro hopen
  have h1 : IsOpen ({(τ : ℂ)} : Set ℂ) := by
    have := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hopen
    simpa using this
  rw [isOpen_singleton_iff_punctured_nhds] at h1
  exact (inferInstance : (𝓝[≠] (τ : ℂ)).NeBot).ne h1

/-- The Möbius action of `σ` carries the punctured neighbourhood filter to the punctured
neighbourhood filter at the image point. -/
private theorem tendsto_coe_smul_punctured (τ : ℍ) :
    Tendsto (fun w : ℍ => ((σ • w : ℍ) : ℂ)) (𝓝[≠] τ) (𝓝[≠] ((σ • τ : ℍ) : ℂ)) := by
  have hc : Continuous fun w : ℍ => ((σ • w : ℍ) : ℂ) :=
    UpperHalfPlane.continuous_coe.comp (continuous_sl_smul σ)
  refine tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  intro hw'
  apply hw
  have h1 : σ • w = σ • τ := UpperHalfPlane.ext (Set.mem_singleton_iff.mp hw')
  simpa using congrArg (fun z => σ⁻¹ • z) h1

end DivSmulGlue
end RealizeTendsto

open Filter in
/-- **The cuspidal limit of the ratio along a `Γ`-translate.** -/
theorem exists_tendsto_div_smul_of_eventuallyEq_realizeOf_of_tendsto
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ) {k : ℤ}
    (g h : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) (hh : h ≠ 0) (x : LaurentSeries ℂ)
    (hx : x * ((UpperHalfPlane.qExpansion 1 (h : UpperHalfPlane → ℂ) : PowerSeries ℂ) :
      LaurentSeries ℂ) =
      ((UpperHalfPlane.qExpansion 1 (g : UpperHalfPlane → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ))
    (F : UpperHalfPlane → ℂ)
    (hFx : ∀ τ : UpperHalfPlane, (fun z : ℂ => F (ofComplex z)) =ᶠ[𝓝[≠] (τ : ℂ)]
      fun z : ℂ => ModularCurve.realizeOf Γ x (ofComplex z))
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun τ : UpperHalfPlane => F (σ • τ)) atImInfty (𝓝 L))
    (σ : SL(2, ℤ)) :
    ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto
        (fun τ : UpperHalfPlane =>
          (g : UpperHalfPlane → ℂ) (σ • τ) / (h : UpperHalfPlane → ℂ) (σ • τ))
        atImInfty (𝓝 L) := by
  obtain ⟨L, hL, hF⟩ := hcusp σ
  refine ⟨L, hL, ?_⟩
  set G : UpperHalfPlane → ℂ := fun τ => (g : ℍ → ℂ) (σ • τ) / (h : ℍ → ℂ) (σ • τ) with hGdef
  have hne : ∀ᶠ τ in atImInfty, (h : ℍ → ℂ) (σ • τ) ≠ 0 :=
    RealizeTendsto.DivSmulGlue.eventually_apply_smul_ne_zero Γ σ h hh
  have hloc : ∀ τ : ℍ, ∀ᶠ w in 𝓝[≠] τ, F (σ • w) = ModularCurve.realizeOf Γ x (σ • w) := by
    intro τ
    have h1 := (RealizeTendsto.DivSmulGlue.tendsto_coe_smul_punctured σ τ).eventually (hFx (σ • τ))
    filter_upwards [h1] with w hw
    simpa only [ofComplex_apply] using hw
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hFε : ∀ᶠ τ in atImInfty, dist (F (σ • τ)) L < ε / 2 :=
    Metric.tendsto_nhds.mp hF (ε / 2) (half_pos hε)
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp (hFε.and hne)
  have hmem : {τ : ℍ | dist (G τ) L < ε} ∈ atImInfty := by
    rw [atImInfty_mem]
    refine ⟨A + 1, fun τ hτ => ?_⟩
    have hτA : A < τ.im := by linarith
    have hU : {w : ℍ | A < w.im} ∈ 𝓝 τ :=
      (isOpen_lt continuous_const UpperHalfPlane.continuous_im).mem_nhds hτA
    have hhτ : (h : ℍ → ℂ) (σ • τ) ≠ 0 := (hA τ hτA.le).2
    have hcg : Continuous fun w : ℍ => (g : ℍ → ℂ) (σ • w) :=
      (ModularFormClass.holo g).continuous.comp (RealizeTendsto.DivSmulGlue.continuous_sl_smul σ)
    have hch : Continuous fun w : ℍ => (h : ℍ → ℂ) (σ • w) :=
      (ModularFormClass.holo h).continuous.comp (RealizeTendsto.DivSmulGlue.continuous_sl_smul σ)
    have hGcont : ContinuousAt G τ := (hcg.continuousAt).div (hch.continuousAt) hhτ
    have hFG : ∀ᶠ w in 𝓝[≠] τ, F (σ • w) = G w := by
      filter_upwards [hloc τ, mem_nhdsWithin_of_mem_nhds hU] with w h1 h2
      rw [h1, hGdef]
      exact ModularCurve.realizeOf_eq_div Γ hT g h x hx (σ • w) (hA w (le_of_lt h2)).2
    have ht : Tendsto (fun w : ℍ => F (σ • w)) (𝓝[≠] τ) (𝓝 (G τ)) :=
      (hGcont.tendsto.mono_left nhdsWithin_le_nhds).congr' (hFG.mono fun w hw => hw.symm)
    have hev : ∀ᶠ w in 𝓝[≠] τ, dist (F (σ • w)) L ≤ ε / 2 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hU] with w hw
      exact (hA w (le_of_lt hw)).1.le
    have hnb := RealizeTendsto.DivSmulGlue.punctured_nhds_neBot τ
    have hle : dist (G τ) L ≤ ε / 2 := le_of_tendsto (ht.dist tendsto_const_nhds) hev
    show dist (G τ) L < ε
    linarith
  exact hmem

end ModularCurve

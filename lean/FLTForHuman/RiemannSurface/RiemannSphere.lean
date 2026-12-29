module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Complex-manifold atlas on `OnePoint ℂ`

Endows `OnePoint ℂ` (the Riemann sphere `ℂ ∪ {∞}`) with its standard two-chart
`ChartedSpace ℂ (OnePoint ℂ)` and `IsManifold 𝓘(ℂ) ω (OnePoint ℂ)` instances.
-/

@[expose] public section

noncomputable section

namespace RiemannSurface.RiemannSphere

open scoped Topology Manifold ContDiff
open Filter Topology Bornology Set

/-- Inversion involution on `OnePoint ℂ`: swaps `∞ ↔ (0 : ℂ)` and sends `z ↦ z⁻¹` for `z ≠ 0`. -/
def invFun (x : OnePoint ℂ) : OnePoint ℂ :=
  OnePoint.elim x ((0 : ℂ) : OnePoint ℂ)
    (fun z => if z = 0 then OnePoint.infty else ((z⁻¹ : ℂ) : OnePoint ℂ))

@[simp] theorem invFun_infty : invFun OnePoint.infty = ((0 : ℂ) : OnePoint ℂ) := rfl

@[simp] theorem invFun_coe (z : ℂ) :
    invFun (z : OnePoint ℂ) = if z = 0 then OnePoint.infty else ((z⁻¹ : ℂ) : OnePoint ℂ) := rfl

@[simp] theorem invFun_zero : invFun ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty := by
  simp

@[simp] theorem invFun_coe_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    invFun (z : OnePoint ℂ) = ((z⁻¹ : ℂ) : OnePoint ℂ) := by
  simp [hz]

theorem invFun_involutive : Function.Involutive invFun := by
  intro x
  cases x using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases hz : z = 0
    · subst hz; simp
    · simp [hz, inv_ne_zero hz]

/-- On `ℂ`, the coclosed-compact filter is the cobounded filter. -/
private theorem coclosedCompact_complex_eq_cobounded :
    Filter.coclosedCompact ℂ = Bornology.cobounded ℂ := by
  rw [Filter.coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact]

theorem continuous_invFun : Continuous invFun := by
  rw [OnePoint.continuous_iff]
  constructor
  · -- At `∞`, inversion tends to `0`; along `coclosedCompact` this is `z ↦ z⁻¹ → 0`.
    have hne : ∀ᶠ z : ℂ in Filter.coclosedCompact ℂ, z ≠ 0 :=
      (isCompact_singleton (x := (0 : ℂ))).compl_mem_coclosedCompact_of_isClosed
        isClosed_singleton
    have h0 : Tendsto (fun z : ℂ => z⁻¹) (Filter.coclosedCompact ℂ) (𝓝 (0 : ℂ)) := by
      rw [coclosedCompact_complex_eq_cobounded]
      exact Filter.tendsto_inv₀_cobounded
    have hinv : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ))
        (Filter.coclosedCompact ℂ) (𝓝 ((0 : ℂ) : OnePoint ℂ)) :=
      (OnePoint.continuous_coe.continuousAt (x := (0 : ℂ))).tendsto.comp h0
    have hcomp : Tendsto (fun z : ℂ => invFun (z : OnePoint ℂ))
        (Filter.coclosedCompact ℂ) (𝓝 ((0 : ℂ) : OnePoint ℂ)) :=
      hinv.congr' (hne.mono fun z hz => by simp [invFun_coe, hz])
    simpa [invFun_infty] using hcomp
  · -- Continuity on the finite part `ℂ`.
    rw [continuous_iff_continuousAt]
    intro z₀
    by_cases hz₀ : z₀ = 0
    · subst z₀
      rw [ContinuousAt, show invFun ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty by simp,
        ← nhdsNE_sup_pure (0 : ℂ), Filter.tendsto_sup]
      constructor
      · -- On the punctured neighbourhood, `z ↦ z⁻¹` goes to `∞`.
        have hcob : Tendsto ((↑) : ℂ → OnePoint ℂ) (Bornology.cobounded ℂ) (𝓝 OnePoint.infty) := by
          rw [← coclosedCompact_complex_eq_cobounded]
          exact OnePoint.tendsto_coe_infty
        have hcomp : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ))
            (𝓝[≠] (0 : ℂ)) (𝓝 OnePoint.infty) :=
          hcob.comp Filter.tendsto_inv₀_nhdsNE_zero
        refine hcomp.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hz' : z ≠ 0 := by simpa using hz
        simp [invFun_coe, hz']
      · -- At the point `0` itself, `invFun 0 = ∞`.
        rw [tendsto_pure_left]
        rw [show invFun ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty by simp]
        intro s hs
        exact mem_of_mem_nhds hs
    · -- Away from `0`, locally `invFun (z) = (z⁻¹ : ℂ)`.
      have hcont : ContinuousAt (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) z₀ :=
        (OnePoint.continuous_coe.continuousAt (x := z₀⁻¹)).comp (continuousAt_inv₀ hz₀)
      refine hcont.congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds hz₀] with z hz
      simp [invFun_coe, hz]

/-- Inversion homeomorphism `OnePoint ℂ ≃ₜ OnePoint ℂ`. -/
def invHomeo : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toEquiv := invFun_involutive.toPerm
  continuous_toFun := continuous_invFun
  continuous_invFun := by
    simpa [Function.Involutive.toPerm_symm] using continuous_invFun

@[simp] theorem invHomeo_apply (x : OnePoint ℂ) : invHomeo x = invFun x := rfl

@[simp] theorem invHomeo_symm_apply (x : OnePoint ℂ) : invHomeo.symm x = invFun x := by
  change invFun_involutive.toPerm.symm x = invFun x
  rw [Function.Involutive.toPerm_symm]
  rfl

/-- Standard finite chart on `OnePoint ℂ \ {∞}`. -/
def finiteChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ where
  toFun x := OnePoint.elim x 0 id
  invFun := OnePoint.some
  source := Set.range (OnePoint.some : ℂ → OnePoint ℂ)
  target := Set.univ
  map_source' := fun _ _ => Set.mem_univ _
  map_target' := fun z _ => ⟨z, rfl⟩
  left_inv' := by rintro _ ⟨z, rfl⟩; rfl
  right_inv' := fun _ _ => rfl
  open_source := OnePoint.isOpen_range_coe
  open_target := isOpen_univ
  continuousOn_toFun := by
    rintro _ ⟨z, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_id
  continuousOn_invFun := OnePoint.continuous_coe.continuousOn

/-- Standard chart around `∞`: `∞ ↦ 0` and `z ↦ z⁻¹` for `z ≠ 0`. -/
def inftyChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ where
  toFun x := OnePoint.elim x 0 (fun z => z⁻¹)
  invFun z := if z = 0 then OnePoint.infty else ((z⁻¹ : ℂ) : OnePoint ℂ)
  source := {x | x ≠ ((0 : ℂ) : OnePoint ℂ)}
  target := Set.univ
  map_source' := fun _ _ => Set.mem_univ _
  map_target' := by
    intro z _
    by_cases hz : z = 0
    · simp [hz]
    · simp [hz, inv_ne_zero hz]
  left_inv' := by
    intro x hx
    cases x using OnePoint.rec with
    | infty => simp
    | coe z =>
      have hz : z ≠ 0 := by
        intro h
        exact hx (by simp [h])
      simp [hz]
  right_inv' := by
    intro z _
    by_cases hz : z = 0
    · simp [hz]
    · simp [hz]
  open_source := by
    show IsOpen {x : OnePoint ℂ | x ≠ ((0 : ℂ) : OnePoint ℂ)}
    rw [show {x : OnePoint ℂ | x ≠ ((0 : ℂ) : OnePoint ℂ)}
        = {((0 : ℂ) : OnePoint ℂ)}ᶜ by ext x; simp]
    exact isOpen_compl_singleton
  open_target := isOpen_univ
  continuousOn_toFun := by
    intro x hx
    cases x using OnePoint.rec with
    | infty =>
      refine ContinuousAt.continuousWithinAt ?_
      rw [OnePoint.continuousAt_infty']
      have h0 : Tendsto (fun z : ℂ => z⁻¹) (Filter.coclosedCompact ℂ) (𝓝 (0 : ℂ)) := by
        rw [coclosedCompact_complex_eq_cobounded]
        exact Filter.tendsto_inv₀_cobounded
      simpa [Function.comp_def] using h0
    | coe z =>
      have hz : z ≠ 0 := by
        intro h
        exact hx (by simp [h])
      refine ContinuousAt.continuousWithinAt ?_
      rw [OnePoint.continuousAt_coe]
      exact continuousAt_inv₀ hz
  continuousOn_invFun := by
    have hcont : Continuous (fun z : ℂ => invFun (z : OnePoint ℂ)) :=
      continuous_invFun.comp OnePoint.continuous_coe
    exact hcont.continuousOn

@[simp] theorem finiteChart_coe (z : ℂ) : finiteChart (z : OnePoint ℂ) = z := rfl

@[simp] theorem finiteChart_infty : finiteChart OnePoint.infty = 0 := rfl

@[simp] theorem finiteChart_symm (z : ℂ) : finiteChart.symm z = (z : OnePoint ℂ) := rfl

@[simp] theorem finiteChart_source :
    finiteChart.source = Set.range (OnePoint.some : ℂ → OnePoint ℂ) := rfl

@[simp] theorem finiteChart_target : finiteChart.target = Set.univ := rfl

@[simp] theorem inftyChart_infty : inftyChart OnePoint.infty = 0 := rfl

@[simp] theorem inftyChart_coe (z : ℂ) : inftyChart (z : OnePoint ℂ) = z⁻¹ := rfl

@[simp] theorem inftyChart_symm (z : ℂ) :
    inftyChart.symm z =
      if z = 0 then OnePoint.infty else ((z⁻¹ : ℂ) : OnePoint ℂ) := rfl

@[simp] theorem inftyChart_coe_of_ne_zero {z : ℂ} (_hz : z ≠ 0) :
    inftyChart (z : OnePoint ℂ) = z⁻¹ := by
  simp

@[simp] theorem inftyChart_source :
    inftyChart.source = {x : OnePoint ℂ | x ≠ ((0 : ℂ) : OnePoint ℂ)} := rfl

@[simp] theorem inftyChart_target : inftyChart.target = Set.univ := rfl

theorem mem_inftyChart_source_iff (x : OnePoint ℂ) :
    x ∈ inftyChart.source ↔ x ≠ ((0 : ℂ) : OnePoint ℂ) := by
  simp

/-- The chosen chart at a point of `OnePoint ℂ`. -/
def onePointChartAt (x : OnePoint ℂ) : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  OnePoint.elim x inftyChart (fun _ => finiteChart)

instance instChartedSpaceOnePointComplex : ChartedSpace ℂ (OnePoint ℂ) where
  atlas := {finiteChart, inftyChart}
  chartAt := onePointChartAt
  mem_chart_source := by
    intro x
    cases x using OnePoint.rec with
    | infty => simp [onePointChartAt]
    | coe z => simp [onePointChartAt]
  chart_mem_atlas := by
    intro x
    cases x using OnePoint.rec with
    | infty => simp [onePointChartAt]
    | coe z => simp [onePointChartAt]

@[simp] theorem chartAt_coe (z : ℂ) : chartAt ℂ (z : OnePoint ℂ) = finiteChart := by
  change onePointChartAt (z : OnePoint ℂ) = finiteChart
  simp [onePointChartAt]

@[simp] theorem chartAt_infty :
    chartAt ℂ (OnePoint.infty : OnePoint ℂ) = inftyChart := by
  change onePointChartAt (OnePoint.infty : OnePoint ℂ) = inftyChart
  simp [onePointChartAt]

@[simp] theorem extChartAt_coe (z : ℂ) :
    extChartAt 𝓘(ℂ) (z : OnePoint ℂ) = finiteChart.extend 𝓘(ℂ) := by
  rw [extChartAt, chartAt_coe]

@[simp] theorem extChartAt_infty :
    extChartAt 𝓘(ℂ) (OnePoint.infty : OnePoint ℂ) = inftyChart.extend 𝓘(ℂ) := by
  rw [extChartAt, chartAt_infty]

private theorem contDiffOn_inv_compl_zero :
    ContDiffOn ℂ ω (fun z : ℂ => z⁻¹) ({(0 : ℂ)}ᶜ) :=
  contDiffOn_inv ℂ

private theorem trans_source_finite_infty :
    (finiteChart.symm ≫ₕ inftyChart).source = {(0 : ℂ)}ᶜ := by
  ext z
  simp [finiteChart_symm]

private theorem trans_source_infty_finite :
    (inftyChart.symm ≫ₕ finiteChart).source = {(0 : ℂ)}ᶜ := by
  ext z
  by_cases hz : z = 0
  · subst hz
    simp [inftyChart_symm, finiteChart_source]
  · simp [inftyChart_symm, finiteChart_source, hz]

private theorem contDiffOn_transition_finite_infty :
    ContDiffOn ℂ ω (finiteChart.symm ≫ₕ inftyChart)
      (finiteChart.symm ≫ₕ inftyChart).source := by
  rw [trans_source_finite_infty]
  refine contDiffOn_inv_compl_zero.congr ?_
  intro z _
  simp [OpenPartialHomeomorph.trans_apply, finiteChart_symm, inftyChart_coe]

private theorem contDiffOn_transition_infty_finite :
    ContDiffOn ℂ ω (inftyChart.symm ≫ₕ finiteChart)
      (inftyChart.symm ≫ₕ finiteChart).source := by
  rw [trans_source_infty_finite]
  refine contDiffOn_inv_compl_zero.congr ?_
  intro z hz
  have hz0 : z ≠ 0 := by simpa using hz
  simp [OpenPartialHomeomorph.trans_apply, inftyChart_symm, finiteChart_coe, hz0]

private theorem contDiffOn_I_comp {f : ℂ → ℂ} {s : Set ℂ}
    (hf : ContDiffOn ℂ ω f s) :
    ContDiffOn ℂ ω (𝓘(ℂ) ∘ f ∘ 𝓘(ℂ).symm)
      (𝓘(ℂ).symm ⁻¹' s ∩ range 𝓘(ℂ)) := by
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ] using hf

instance instIsManifoldOnePointComplex : IsManifold 𝓘(ℂ) ω (OnePoint ℂ) := by
  refine isManifold_of_contDiffOn 𝓘(ℂ) ω (OnePoint ℂ) ?_
  intro e e' he he'
  change e ∈ ({finiteChart, inftyChart} : Set (OpenPartialHomeomorph (OnePoint ℂ) ℂ)) at he
  change e' ∈ ({finiteChart, inftyChart} : Set (OpenPartialHomeomorph (OnePoint ℂ) ℂ)) at he'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he he'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · refine contDiffOn_I_comp ?_
    refine contDiffOn_id.congr ?_
    intro z _
    simp [OpenPartialHomeomorph.trans_apply, finiteChart_symm, finiteChart_coe]
  · refine contDiffOn_I_comp ?_
    exact contDiffOn_transition_finite_infty
  · refine contDiffOn_I_comp ?_
    exact contDiffOn_transition_infty_finite
  · refine contDiffOn_I_comp ?_
    refine contDiffOn_id.congr ?_
    intro z _
    by_cases hz : z = 0
    · simp [hz]
    · simp [hz, OpenPartialHomeomorph.trans_apply, inftyChart_symm, inftyChart_coe]

end RiemannSurface.RiemannSphere

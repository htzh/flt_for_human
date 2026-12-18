/-
# Green functions on a complex manifold (Stages 2 and 3)

This module builds the analytic layers on top of the Stage 1 potential theory in
`GreenPotential.lean`:

* the planar removable-singularity theorem for bounded harmonic functions on a punctured
  disk, the resulting near-pole holomorphic lifts and local uniformizers, and the
  conditional global uniformizer from a global holomorphic lift;
* the global uniformizer obtained by gluing local uniformizers with the locally constant
  `S¹`-valued Čech cocycle splitting theorem from `LocallyConstantCech.lean`;
* properness, open mapping, surjectivity, and the conditional homeomorphism onto the unit
  disk.

The remaining degree-one/injectivity gap is documented in `Uniformization.md`.
-/

import Reserve.RiemannSurface.GreenPotential
import Reserve.RiemannSurface.LocallyConstantCech
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Geometry.Manifold.Complex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false

open scoped Topology Manifold ContDiff
open Filter Complex Metric Real Set
open MeasureTheory

noncomputable section

namespace RiemannSurface

open RiemannSurface.DiskPoisson

/-! ## Local holomorphic lifts (Stage 2) -/

/-- On a smaller closed disk inside the domain of harmonicity, a real harmonic function is
the real part of a holomorphic function (via the disk Poisson integral and reproduction). -/
lemma exists_holomorphic_re_eq_on_ball {c : ℂ} {R R' : ℝ} (hR : 0 < R) (hRR' : R < R')
    {h : ℂ → ℝ} (hharm : InnerProductSpace.HarmonicOnNhd h (Metric.ball c R')) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball c R) ∧
      ∀ w ∈ Metric.ball c R, (F w).re = h w := by
  have hcont : ContinuousOn h (Metric.closedBall c R) :=
    hharm.continuousOn.mono (Metric.closedBall_subset_ball hRR')
  have hsphere : ContinuousOn h (Metric.sphere c R) :=
    hcont.mono Metric.sphere_subset_closedBall
  obtain ⟨F, hFdiff, hFre⟩ :=
    exists_holomorphic_re_eq_diskPoissonIntegral (c := c) (R := R) hR hsphere
  refine ⟨F, hFdiff, ?_⟩
  intro w hw
  rw [hFre w hw]
  exact diskPoissonIntegral_eq_self hR
    (hharm.mono (Metric.ball_subset_ball hRR'.le)) hcont hw

/-- Every point of `Ω \ {p₀}` has a holomorphic local lift of the Green function on a
canonical chart disk. -/
theorem exists_local_holomorphic_lift {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hne : (GreenFamily Ω p₀ r₀).Nonempty) {p : X} (hp : p ∈ Ω \ {p₀}) :
    ∃ R > 0,
      Metric.closedBall (extChartAt 𝓘(ℂ) p p) R ⊆ (extChartAt 𝓘(ℂ) p).target ∧
      chartDisk p R ⊆ Ω \ {p₀} ∧
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball (extChartAt 𝓘(ℂ) p p) R) ∧
        ∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p p) R,
          (F w).re = greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p).symm w) := by
  obtain ⟨R₀, hR₀, hclosedR₀, hsubR₀, hharm₀⟩ :=
    greenFunction_harmonicOn hΩ hr₀ hclosed₀ hne hp
  set e := extChartAt 𝓘(ℂ) p with he
  have hR : 0 < R₀ / 2 := half_pos hR₀
  refine ⟨R₀ / 2, hR, ?_, ?_, ?_⟩
  · exact (Metric.closedBall_subset_closedBall (half_le_self hR₀.le)).trans
      hclosedR₀
  · exact (chartDisk_mono (half_le_self hR₀.le)).trans hsubR₀
  · obtain ⟨F, hFdiff, hFre⟩ := exists_holomorphic_re_eq_on_ball (c := e p)
      (R := R₀ / 2) (R' := R₀) hR (half_lt_self hR₀) (h := fun w => greenFunction Ω p₀ r₀ (e.symm w)) hharm₀
    exact ⟨F, hFdiff, hFre⟩

/-- On a disk, two holomorphic lifts of the same real harmonic function differ by a purely
imaginary constant. -/
lemma local_holomorphic_lift_unique {c : ℂ} {R : ℝ} (hR : 0 < R) {F₁ F₂ : ℂ → ℂ}
    (hF₁ : DifferentiableOn ℂ F₁ (Metric.ball c R))
    (hF₂ : DifferentiableOn ℂ F₂ (Metric.ball c R))
    (hre : ∀ z ∈ Metric.ball c R, (F₁ z).re = (F₂ z).re) :
    ∃ a : ℝ, ∀ z ∈ Metric.ball c R, F₁ z = F₂ z + (a : ℂ) * I := by
  have hdiff : DifferentiableOn ℂ (fun z => F₁ z - F₂ z) (Metric.ball c R) :=
    hF₁.sub hF₂
  have hana : AnalyticOnNhd ℂ (fun z => F₁ z - F₂ z) (Metric.ball c R) :=
    hdiff.analyticOnNhd Metric.isOpen_ball
  have hre0 : ∀ z ∈ Metric.ball c R, (F₁ z - F₂ z).re = 0 := by
    intro z hz
    simp [hre z hz]
  obtain ⟨a, ha⟩ := AnalyticOnNhd.eq_re_add_const_mul_I_of_re_eq_const hana hre0
    Metric.isOpen_ball (Metric.isConnected_ball hR)
  refine ⟨a, fun z hz => ?_⟩
  have hz' := ha z hz
  have h0 : F₁ z - F₂ z = (a : ℂ) * I := by
    simpa using hz'
  calc F₁ z = (F₁ z - F₂ z) + F₂ z := by ring
    _ = (a : ℂ) * I + F₂ z := by rw [h0]
    _ = F₂ z + (a : ℂ) * I := by ring


/-- Conditional near-pole holomorphic lift: if the bounded harmonic function
`w ↦ G(e₀.symm w) + log ‖w - e₀ p₀‖` extends harmonically across `e₀ p₀` on a chart
ball of radius `r`, then it is the real part of a holomorphic function on the ball of
radius `r / 2`.  The removable-singularity step (producing the harmonic extension from
the boundedness theorem) is not proved unconditionally here. -/
theorem exists_near_pole_holomorphic_lift_of_extension {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {Ω : Set X} {p₀ : X} {r₀ r : ℝ} (hr : 0 < r)
    (hH : ∃ H : ℂ → ℝ,
      InnerProductSpace.HarmonicOnNhd H
        (Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) r) ∧
      ∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) r,
        w ≠ extChartAt 𝓘(ℂ) p₀ p₀ →
        H w = greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p₀).symm w) +
          Real.log ‖w - extChartAt 𝓘(ℂ) p₀ p₀‖) :
    ∃ h₀ : ℂ → ℂ,
      DifferentiableOn ℂ h₀ (Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) (r / 2)) ∧
      ∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) (r / 2),
        w ≠ extChartAt 𝓘(ℂ) p₀ p₀ →
        (h₀ w).re = greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p₀).symm w) +
          Real.log ‖w - extChartAt 𝓘(ℂ) p₀ p₀‖ := by
  obtain ⟨H, hharm, hEq⟩ := hH
  obtain ⟨h₀, hdiff, hre⟩ := exists_holomorphic_re_eq_on_ball
    (c := extChartAt 𝓘(ℂ) p₀ p₀) (R := r / 2) (R' := r)
    (half_pos hr) (half_lt_self hr) hharm
  refine ⟨h₀, hdiff, ?_⟩
  intro w hw hwne
  rw [hre w hw]
  exact hEq w (Metric.ball_subset_ball (half_le_self hr.le) hw) hwne

/-- The local uniformizer `Φ₀(w) = (w - c₀) exp(-h₀(w))` associated to a holomorphic
primitive `h₀` of `G + log ‖· - c₀‖`. -/
noncomputable def localUniformizer (c₀ : ℂ) (h₀ : ℂ → ℂ) (w : ℂ) : ℂ :=
  (w - c₀) * Complex.exp (-h₀ w)

/-- Conditional modulus identity `‖Φ₀(w)‖ = exp(-G(w))`. -/
lemma norm_localUniformizer {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Ω : Set X} {p₀ : X} {r₀ r : ℝ} {h₀ : ℂ → ℂ}
    (hre : ∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) r,
      w ≠ extChartAt 𝓘(ℂ) p₀ p₀ →
      (h₀ w).re = greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p₀).symm w) +
        Real.log ‖w - extChartAt 𝓘(ℂ) p₀ p₀‖)
    {w : ℂ} (hw : w ∈ Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) r)
    (hwne : w ≠ extChartAt 𝓘(ℂ) p₀ p₀) :
    ‖localUniformizer (extChartAt 𝓘(ℂ) p₀ p₀) h₀ w‖ =
      Real.exp (-greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p₀).symm w)) := by
  set c₀ := extChartAt 𝓘(ℂ) p₀ p₀ with hc₀
  set r' := ‖w - c₀‖ with hr'
  have hrpos : 0 < r' := norm_pos_iff.mpr (sub_ne_zero.mpr hwne)
  rw [localUniformizer, norm_mul, Complex.norm_exp]
  have hre_neg : (-h₀ w).re = -(h₀ w).re := by simp
  rw [hre_neg, hre w hw hwne]
  set G : ℝ := greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p₀).symm w) with hG
  have hexp : Real.exp (-(G + Real.log r')) = Real.exp (-G) / r' := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hrpos]
    field_simp
  rw [hexp, ← hr']
  field_simp [hrpos.ne']


/-! ## Unconditional removable extension at the pole (Stage 2, completed) -/

/-- The Green function is harmonic in the fixed chart at the pole, away from the pole:
`w ↦ G(e₀⁻¹ w)` is harmonic on the punctured canonical chart ball. -/
lemma harmonicOnNhd_greenFunction_poleChart {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hB₀ : chartDisk p₀ r₀ ⊆ Ω)
    (hne : (GreenFamily Ω p₀ r₀).Nonempty) :
    InnerProductSpace.HarmonicOnNhd
      (fun w => greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p₀).symm w))
      (Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) r₀ \ {extChartAt 𝓘(ℂ) p₀ p₀}) := by
  intro w hw
  rcases hw with ⟨hwball, hwne⟩
  set e₀ := extChartAt 𝓘(ℂ) p₀ with he₀
  set c₀ := e₀ p₀ with hc₀
  have hwt : w ∈ e₀.target :=
    hclosed₀ (Metric.ball_subset_closedBall hwball)
  set p : X := e₀.symm w with hpdef
  have hpne : p ≠ p₀ := by
    intro hpeq
    apply hwne
    calc w = e₀ p := (e₀.right_inv hwt).symm
      _ = e₀ p₀ := by rw [hpeq]
      _ = c₀ := rfl
  have hpB : p ∈ chartDisk p₀ r₀ := by
    have hsrc : p ∈ e₀.source := e₀.map_target hwt
    refine ⟨hsrc, ?_⟩
    rw [Set.mem_preimage]
    change e₀ (e₀.symm w) ∈ Metric.ball c₀ r₀
    rwa [e₀.right_inv hwt]
  have hpU : p ∈ Ω \ {p₀} := ⟨hB₀ hpB, by simpa using hpne⟩
  obtain ⟨R, hR, hclosedR, hsubR, hharm⟩ :=
    greenFunction_harmonicOn hΩ hr₀ hclosed₀ hne hpU
  set e := extChartAt 𝓘(ℂ) p with he
  let φ : ℂ → ℂ := fun z => e (e₀.symm z)
  let S : Set ℂ := e₀.target ∩ e₀.symm ⁻¹' e.source
  have hSopen : IsOpen S :=
    (continuousOn_extChartAt_symm (I := 𝓘(ℂ)) p₀).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓘(ℂ)) p₀)
      (isOpen_extChartAt_source (I := 𝓘(ℂ)) p)
  have hφcont : ContinuousOn φ S := by
    refine (continuousOn_extChartAt (I := 𝓘(ℂ)) p).comp ?_ ?_
    · exact (continuousOn_extChartAt_symm (I := 𝓘(ℂ)) p₀).mono Set.inter_subset_left
    · intro z hz
      exact hz.2
  let W : Set ℂ := S ∩ φ ⁻¹' Metric.ball (e p) R
  have hWopen : IsOpen W := hφcont.isOpen_inter_preimage hSopen Metric.isOpen_ball
  have hwS : w ∈ S := by
    refine ⟨hwt, ?_⟩
    rw [Set.mem_preimage]
    change e₀.symm w ∈ e.source
    rw [← hpdef]
    exact mem_extChartAt_source p
  have hwφ : φ w = e p := by
    simp [φ, hpdef]
  have hwW : w ∈ W := by
    refine ⟨hwS, ?_⟩
    rw [Set.mem_preimage, hwφ]
    exact Metric.mem_ball_self hR
  have hφdiff : DifferentiableOn ℂ φ W := by
    intro z hz
    have hzS : z ∈ S := hz.1
    exact (differentiableAt_extChartAt_comp_symm p p₀ hzS.1 hzS.2).differentiableWithinAt
  have hmap : MapsTo φ W (Metric.ball (e p) R) := fun z hz => hz.2
  have hcomp : InnerProductSpace.HarmonicOnNhd
      (fun z => greenFunction Ω p₀ r₀ (e.symm (φ z))) W :=
    harmonicOnNhd_comp_differentiableOn hWopen Metric.isOpen_ball hharm hφdiff hmap
  have hEq : (fun z => greenFunction Ω p₀ r₀ (e.symm (φ z))) =ᶠ[𝓝 w]
      (fun z => greenFunction Ω p₀ r₀ (e₀.symm z)) := by
    filter_upwards [hWopen.mem_nhds hwW] with z hz
    have hzsrc : e₀.symm z ∈ e.source := hz.1.2
    simp only [φ]
    rw [e.left_inv hzsrc]
  exact (InnerProductSpace.harmonicAt_congr_nhds hEq).mp (hcomp w hwW)

/-- The logarithmic pole harmonic function `H(w) = G(e₀⁻¹ w) + log ‖w - c₀‖` is harmonic
on the punctured canonical chart ball. -/
lemma harmonicOnNhd_greenFunction_add_poleHarm {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hB₀ : chartDisk p₀ r₀ ⊆ Ω)
    (hne : (GreenFamily Ω p₀ r₀).Nonempty) :
    InnerProductSpace.HarmonicOnNhd
      (fun w => greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p₀).symm w) +
        Real.log ‖w - extChartAt 𝓘(ℂ) p₀ p₀‖)
      (Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) r₀ \ {extChartAt 𝓘(ℂ) p₀ p₀}) := by
  set e₀ := extChartAt 𝓘(ℂ) p₀ with he₀
  set c₀ := e₀ p₀ with hc₀
  have hO : IsOpen (Metric.ball c₀ r₀ \ {c₀}) :=
    Metric.isOpen_ball.sdiff isClosed_singleton
  have hG := harmonicOnNhd_greenFunction_poleChart hΩ hr₀ hclosed₀ hB₀ hne
  have hlog : InnerProductSpace.HarmonicOnNhd (fun w : ℂ => Real.log ‖w - c₀‖)
      (Metric.ball c₀ r₀ \ {c₀}) :=
    harmonicOnNhd_log_norm_sub hO (by simp)
  have hsum := hG.add hlog
  have hfun : ((fun w => greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p₀).symm w)) +
      (fun w : ℂ => Real.log ‖w - c₀‖)) =
      (fun w => greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p₀).symm w) +
        Real.log ‖w - c₀‖) := by
    ext w
    rfl
  rw [hfun] at hsum
  simpa [e₀, c₀] using hsum

lemma complex_partial_eq_deriv {F : ℂ → ℂ} {h : ℂ → ℝ} {c : ℂ}
    (hF : DifferentiableAt ℂ F c)
    (hre : (fun z => (F z).re) =ᶠ[𝓝 c] h) :
    fderiv ℝ h c 1 - I * fderiv ℝ h c I = deriv F c := by
  have hd : HasDerivAt F (deriv F c) c := hF.hasDerivAt
  have hreal : HasFDerivAt F (deriv F c • (1 : ℂ →L[ℝ] ℂ)) c := hd.complexToReal_fderiv
  have hcomp : HasFDerivAt (fun z => (F z).re)
      (Complex.reCLM.comp (deriv F c • (1 : ℂ →L[ℝ] ℂ))) c :=
    Complex.reCLM.hasFDerivAt.comp c hreal
  have hh : HasFDerivAt h (Complex.reCLM.comp (deriv F c • (1 : ℂ →L[ℝ] ℂ))) c :=
    hcomp.congr_of_eventuallyEq hre.symm
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  have h1 : (deriv F c • (1 : ℂ →L[ℝ] ℂ)) (1 : ℂ) = deriv F c := by simp
  have h2 : (deriv F c • (1 : ℂ →L[ℝ] ℂ)) (I : ℂ) = deriv F c * I := by simp
  rw [h1, h2]
  simp only [Complex.reCLM_apply]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

lemma norm_complex_partial_le {h : ℂ → ℝ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hh : InnerProductSpace.HarmonicOnNhd h (Metric.ball c R))
    (hM : ∀ z ∈ Metric.ball c R, |h z| ≤ M) :
    ‖fderiv ℝ h c 1 - I * fderiv ℝ h c I‖ ≤ 2 * Real.exp (2 * M) / R := by
  obtain ⟨F, hFanal, hFre⟩ :=
    InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hh
  have hFdiff : DifferentiableOn ℂ F (Metric.ball c R) :=
    fun z hz => (hFanal z hz).differentiableAt.differentiableWithinAt
  have hR2 : 0 < R / 2 := half_pos hR
  have hsub : Metric.ball c (R / 2) ⊆ Metric.ball c R :=
    Metric.ball_subset_ball (half_le_self hR.le)
  have hclosedsub : Metric.closedBall c (R / 2) ⊆ Metric.ball c R :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans (subset_refl _)
  let g : ℂ → ℂ := fun z => Complex.exp (F z)
  have hgcont : ContinuousOn g (closure (Metric.ball c (R / 2))) := by
    rw [closure_ball (x := c) (r := R / 2) hR2.ne']
    exact (Complex.continuous_exp.comp_continuousOn
      (hFdiff.continuousOn.mono hclosedsub))
  have hgdiff : DifferentiableOn ℂ g (Metric.ball c (R / 2)) :=
    (hFdiff.mono hsub).cexp
  have hgDC : DiffContOnCl ℂ g (Metric.ball c (R / 2)) := ⟨hgdiff, hgcont⟩
  have hsphere : ∀ z ∈ Metric.sphere c (R / 2), ‖g z‖ ≤ Real.exp M := by
    intro z hz
    have hzcl : z ∈ Metric.closedBall c (R / 2) := Metric.sphere_subset_closedBall hz
    have hzball : z ∈ Metric.ball c R := hclosedsub hzcl
    have hre : (F z).re = h z := hFre hzball
    have hzM : |h z| ≤ M := hM z hzball
    rw [show g z = Complex.exp (F z) from rfl, Complex.norm_exp, hre]
    exact Real.exp_le_exp.mpr (le_of_abs_le hzM)
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c := c) (R := R / 2) (C := Real.exp M) (f := g) hR2 hgDC hsphere
  have hgc_diff : DifferentiableAt ℂ F c :=
    hFdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
  have hhas : HasDerivAt g (Complex.exp (F c) * deriv F c) c :=
    hgc_diff.hasDerivAt.cexp
  have hderivg : deriv g c = Complex.exp (F c) * deriv F c := hhas.deriv
  have hFc_ball : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  have hFc_re : (F c).re = h c := hFre hFc_ball
  have hFc_abs : |h c| ≤ M := hM c hFc_ball
  have hexp_lower : Real.exp (-M) ≤ ‖Complex.exp (F c)‖ := by
    rw [Complex.norm_exp, hFc_re]
    exact Real.exp_le_exp.mpr (neg_le_of_abs_le hFc_abs)
  have hderiv_bound : Real.exp (-M) * ‖deriv F c‖ ≤ 2 * Real.exp M / R := by
    calc
      Real.exp (-M) * ‖deriv F c‖
          ≤ ‖Complex.exp (F c)‖ * ‖deriv F c‖ := by gcongr
      _ = ‖Complex.exp (F c) * deriv F c‖ := (norm_mul _ _).symm
      _ = ‖deriv g c‖ := by rw [hderivg]
      _ ≤ Real.exp M / (R / 2) := hcauchy
      _ = 2 * Real.exp M / R := by field_simp [hR.ne']
  have hpos : 0 < Real.exp (-M) := Real.exp_pos _
  have hbound : ‖deriv F c‖ ≤ 2 * Real.exp (2 * M) / R := by
    have h1 : ‖deriv F c‖ ≤ (2 * Real.exp M / R) / Real.exp (-M) := by
      rw [le_div_iff₀ hpos]
      simpa [mul_comm] using hderiv_bound
    have heq : (2 * Real.exp M / R) / Real.exp (-M) = 2 * Real.exp (2 * M) / R := by
      rw [Real.exp_neg, div_inv_eq_mul]
      field_simp [hR.ne']
      rw [show 2 * M = M + M by ring, Real.exp_add]
      ring
    rwa [heq] at h1
  have hre_ev : (fun z => (F z).re) =ᶠ[𝓝 c] h := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hFc_ball] with z hz
    exact hFre hz
  rw [complex_partial_eq_deriv hgc_diff hre_ev]
  exact hbound

lemma fderiv_re_eq_fderiv_of_deriv_eq_complex_partial {F : ℂ → ℂ} {H : ℂ → ℝ} {z : ℂ}
    (hF : DifferentiableAt ℂ F z)
    (hf : deriv F z = fderiv ℝ H z 1 - I * fderiv ℝ H z I) :
    fderiv ℝ (fun w => (F w).re) z = fderiv ℝ H z := by
  have hd : HasDerivAt F (deriv F z) z := hF.hasDerivAt
  have hreal : HasFDerivAt F (deriv F z • (1 : ℂ →L[ℝ] ℂ)) z := hd.complexToReal_fderiv
  have hcomp : HasFDerivAt (fun w => (F w).re)
      (Complex.reCLM.comp (deriv F z • (1 : ℂ →L[ℝ] ℂ))) z :=
    Complex.reCLM.hasFDerivAt.comp z hreal
  rw [hcomp.fderiv]
  apply ContinuousLinearMap.ext
  intro w
  have hw : w = w.re • (1 : ℂ) + w.im • (I : ℂ) := by
    apply Complex.ext <;> simp
  rw [hw]
  simp only [map_add, map_smul]
  congr 1
  · simp only [ContinuousLinearMap.comp_apply]
    have h1 : (deriv F z • (1 : ℂ →L[ℝ] ℂ)) (1 : ℂ) = deriv F z := by simp
    rw [h1, hf]
    simp [Complex.mul_re]
  · simp only [ContinuousLinearMap.comp_apply]
    have hI : (deriv F z • (1 : ℂ →L[ℝ] ℂ)) (I : ℂ) = deriv F z * I := by simp
    rw [hI, hf]
    simp [Complex.mul_re, Complex.mul_im]

lemma starConvex_ball_slitPlane (c : ℂ) {r : ℝ} (hr : 0 < r) :
    StarConvex ℝ (c + ((r / 4 : ℝ) : ℂ))
      (Metric.ball c r ∩ {w : ℂ | w - c ∈ Complex.slitPlane}) := by
  intro z hz a b ha hb hab
  have hbase_ball : c + ((r / 4 : ℝ) : ℂ) ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hpos : (0:ℝ) < r / 4 := by linarith
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    linarith
  have hz_ball : z ∈ Metric.ball c r := hz.1
  have hz_slit : z - c ∈ Complex.slitPlane := hz.2
  refine ⟨?_, ?_⟩
  · have hconv := (convex_ball c r) hbase_ball hz_ball ha hb hab
    simpa [Pi.smul_apply, smul_eq_mul] using hconv
  · change (a • (c + ((r / 4 : ℝ) : ℂ)) + b • z) - c ∈ Complex.slitPlane
    set p : ℂ := ((r / 4 : ℝ) : ℂ) with hp
    have hsub : (a • (c + p) + b • z) - c = a • p + b • (z - c) := by
      have hc : a • c + b • c = c := by
        rw [← add_smul, hab, one_smul]
      have h1 : a • (c + p) = a • c + a • p := smul_add a c p
      have h2 : b • (z - c) = b • z - b • c := smul_sub b z c
      rw [h1, h2]
      calc
        (a • c + a • p + b • z) - c
            = (a • c + b • c) + a • p + b • z - c - b • c := by abel
        _ = c + a • p + b • z - c - b • c := by rw [hc]
        _ = a • p + (b • z - b • c) := by abel
    rw [hsub, Complex.mem_slitPlane_iff]
    have hp_re : (a • p).re = a * (r / 4) := by
      simp [p, Complex.real_smul]
    have hp_im : (a • p).im = 0 := by
      simp [p, Complex.real_smul]
    have hz_re : (b • (z - c)).re = b * (z - c).re := by
      simp [Complex.real_smul]
    have hz_im : (b • (z - c)).im = b * (z - c).im := by
      simp [Complex.real_smul]
    rcases Complex.mem_slitPlane_iff.mp hz_slit with hre | him
    · left
      rw [Complex.add_re, hp_re, hz_re]
      have hr4 : 0 < (r / 4) := by linarith
      rcases eq_or_lt_of_le ha with rfl | hapos
      · have hb1 : b = 1 := by linarith
        rw [hb1]
        simpa using hre
      · have ha_term : 0 < a * (r / 4) := mul_pos hapos hr4
        have hb_term : 0 ≤ b * (z - c).re := mul_nonneg hb hre.le
        linarith
    · by_cases hb0 : b = 0
      · left
        have ha1 : a = 1 := by linarith
        rw [hb0, zero_smul, add_zero, ha1, one_smul]
        simp [p, hr]
      · right
        rw [Complex.add_im, hp_im, hz_im, zero_add]
        exact mul_ne_zero hb0 him

theorem exists_holomorphic_on_ball_of_bounded_harmonic_punctured
    {H : ℂ → ℝ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hH : InnerProductSpace.HarmonicOnNhd H (Metric.ball c R \ {c}))
    (hM : ∀ w ∈ Metric.ball c R \ {c}, |H w| ≤ M) :
    ∃ h₀ : ℂ → ℂ,
      DifferentiableOn ℂ h₀ (Metric.ball c (R / 2)) ∧
      ∀ w ∈ Metric.ball c (R / 2), w ≠ c → (h₀ w).re = H w := by
  set ρ : ℝ := R / 2 with hρdef
  have hρ : 0 < ρ := half_pos hR
  let s : Set ℂ := Metric.ball c ρ
  let D0 : Set ℂ := Metric.ball c R \ {c}
  let f : ℂ → ℂ := fun w => fderiv ℝ H w 1 - I * fderiv ℝ H w I
  have hf_diff : DifferentiableOn ℂ f D0 := by
    intro w hw
    exact (HarmonicAt.differentiableAt_complex_partial (hH w hw)).differentiableWithinAt
  have hsub_s_D0 : s \ {c} ⊆ D0 := by
    intro w hw
    exact ⟨Metric.ball_subset_ball (by linarith [hρdef]) hw.1, hw.2⟩
  have hF0_bound : ∀ w ∈ s \ {c}, ‖(w - c) * f w‖ ≤ 4 * Real.exp (2 * M) := by
    intro w hw
    have hwball : w ∈ Metric.ball c ρ := hw.1
    have hwne : w ≠ c := by simpa using hw.2
    have hd_pos : 0 < ‖w - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwne)
    let r : ℝ := ‖w - c‖ / 2
    have hrdef : r = ‖w - c‖ / 2 := rfl
    have hr : 0 < r := half_pos hd_pos
    have hball_sub : Metric.ball w r ⊆ D0 := by
      intro z hz
      have hzdist : dist z w < r := Metric.mem_ball.mp hz
      have hw_dist : dist w c < ρ := Metric.mem_ball.mp hwball
      have hdw : dist w c = ‖w - c‖ := by rw [dist_eq_norm]
      have hzc_pos : 0 < dist z c := by
        have htri : dist w c ≤ dist w z + dist z c := dist_triangle w z c
        have h1 : dist w z = dist z w := dist_comm w z
        linarith [hzdist, hw_dist, hdw, hr, hrdef]
      have hzc_ltR : dist z c < R := by
        have htri : dist z c ≤ dist z w + dist w c := dist_triangle z w c
        linarith [hρdef, hdw, hzdist, hw_dist, hrdef]
      refine ⟨Metric.mem_ball.mpr hzc_ltR, ?_⟩
      simp only [Set.mem_singleton_iff]
      intro hzc
      subst hzc
      simp at hzc_pos
    have hbound := norm_complex_partial_le (h := H) (c := w) (R := r) (M := M) hr
      (hH.mono hball_sub) (fun z hz => hM z (hball_sub hz))
    calc
      ‖(w - c) * f w‖ = ‖w - c‖ * ‖f w‖ := norm_mul _ _
      _ = ‖w - c‖ * ‖fderiv ℝ H w 1 - I * fderiv ℝ H w I‖ := rfl
      _ ≤ ‖w - c‖ * (2 * Real.exp (2 * M) / r) := by gcongr
      _ = 4 * Real.exp (2 * M) := by
          dsimp [r]
          field_simp [hd_pos.ne']
          ring
  let F0 : ℂ → ℂ := fun w => (w - c) * f w
  have hF0_diff : DifferentiableOn ℂ F0 (s \ {c}) :=
    (differentiableOn_id.sub_const c).mul (hf_diff.mono hsub_s_D0)
  have hF0_bdd : BddAbove (norm ∘ F0 '' (s \ {c})) := by
    refine ⟨4 * Real.exp (2 * M), ?_⟩
    rintro y ⟨w, hw, rfl⟩
    exact hF0_bound w hw
  have hs_nhds : s ∈ 𝓝 c := Metric.ball_mem_nhds c hρ
  let G : ℂ → ℂ := Function.update F0 c (limUnder (𝓝[≠] c) F0)
  have hG_diff : DifferentiableOn ℂ G s := by
    simpa [G, s] using
      Complex.differentiableOn_update_limUnder_of_bddAbove hs_nhds hF0_diff hF0_bdd
  have hq_diff : DifferentiableOn ℂ (dslope G c) s :=
    (Complex.differentiableOn_dslope hs_nhds).mpr hG_diff
  obtain ⟨Q, hQc, hQder⟩ :=
    (hq_diff.isExactOn_ball).with_val_at c 0
  let D : Set ℂ := s ∩ {w : ℂ | w - c ∈ Complex.slitPlane}
  have hDopen : IsOpen D := by
    refine Metric.isOpen_ball.inter ?_
    exact Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const)
  have hDpre : IsPreconnected D := by
    have hsc := starConvex_ball_slitPlane c hρ
    have hbase_mem : c + ((ρ / 4 : ℝ) : ℂ) ∈ D := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        have hpos : (0:ℝ) < ρ / 4 := by linarith
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
        linarith
      · change (c + ((ρ / 4 : ℝ) : ℂ)) - c ∈ Complex.slitPlane
        rw [add_sub_cancel_left, Complex.mem_slitPlane_iff]
        left
        simp [hρ]
    exact (hsc.isPathConnected hbase_mem).isConnected.isPreconnected
  have hD_sub_D0 : D ⊆ D0 := by
    intro w hw
    refine ⟨Metric.ball_subset_ball (by linarith [hρdef]) hw.1, ?_⟩
    intro hwc
    exact Complex.slitPlane_ne_zero hw.2 (by rw [hwc, sub_self])
  let a : ℂ := G c
  let Fp : ℂ → ℂ := fun w => a * Complex.log (w - c) + Q w
  have hFp_deriv : ∀ w ∈ D, HasDerivAt Fp (f w) w := by
    intro w hw
    have hwS : w ∈ s := hw.1
    have hw_ne : w ≠ c := by
      intro hwc
      exact Complex.slitPlane_ne_zero hw.2 (by rw [hwc, sub_self])
    have hlog : HasDerivAt (fun z : ℂ => Complex.log (z - c)) ((w - c)⁻¹) w := by
      have h1 : HasDerivAt (fun z : ℂ => z - c) (1 : ℂ) w :=
        (hasDerivAt_id w).sub_const c
      have h2 : HasDerivAt (fun z : ℂ => Complex.log (z - c)) ((w - c)⁻¹ * 1) w := by
        have hcomp := (Complex.hasDerivAt_log hw.2).comp w h1
        simpa [Function.comp_def] using hcomp
      simpa using h2
    have hQ := hQder w hwS
    have hsum : HasDerivAt Fp (a * (w - c)⁻¹ + dslope G c w) w := by
      have h0 := (hlog.const_mul a).add hQ
      convert h0 using 1
    have hGw : G w = (w - c) * f w := by
      simp [G, F0, Function.update_of_ne hw_ne]
    have hds : dslope G c w = (G w - G c) / (w - c) := by
      rw [dslope_of_ne G hw_ne, slope_def_field]
    have heq : a * (w - c)⁻¹ + dslope G c w = f w := by
      rw [hds, hGw]
      dsimp [a]
      field_simp [sub_ne_zero.mpr hw_ne]
      ring
    rwa [heq] at hsum
  have hfderiv_eq : D.EqOn (fderiv ℝ (fun z => (Fp z).re)) (fderiv ℝ H) := by
    intro w hw
    have hFp_at : DifferentiableAt ℂ Fp w := (hFp_deriv w hw).differentiableAt
    have hderiv : deriv Fp w = fderiv ℝ H w 1 - I * fderiv ℝ H w I := by
      simpa [f] using (hFp_deriv w hw).deriv
    exact fderiv_re_eq_fderiv_of_deriv_eq_complex_partial hFp_at hderiv
  have hReFp_diff : DifferentiableOn ℝ (fun z => (Fp z).re) D := by
    intro w hw
    have hFp_at : DifferentiableAt ℂ Fp w := (hFp_deriv w hw).differentiableAt
    exact (Complex.reCLM.differentiableAt.comp w (hFp_at.real_of_complex)).differentiableWithinAt
  have hH_D_diff : DifferentiableOn ℝ H D :=
    (hH.mono hD_sub_D0).contDiffOn.differentiableOn (by norm_num)
  obtain ⟨C, hC⟩ := hDopen.exists_eq_add_of_fderiv_eq hDpre hReFp_diff hH_D_diff hfderiv_eq
  have hQcont : ContinuousAt Q c := (hQder c (Metric.mem_ball_self hρ)).differentiableAt.continuousAt
  -- prove a = 0
  have ha_re : a.re = 0 := by
    by_contra hne
    let rseq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hrseq_pos : ∀ n, 0 < rseq n := fun n => by positivity
    have hrseq_tend0 : Tendsto rseq atTop (𝓝 (0:ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hrseq_within : Tendsto rseq atTop (𝓝[>] (0:ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within rseq hrseq_tend0
        (Filter.Eventually.of_forall hrseq_pos)
    have hlog_tend : Tendsto (fun n => Real.log (rseq n)) atTop atBot :=
      Real.tendsto_log_nhdsGT_zero.comp hrseq_within
    let wn : ℕ → ℂ := fun n => c + (rseq n : ℂ)
    have hwn_tend : Tendsto wn atTop (𝓝 c) := by
      have hof : Tendsto (fun n : ℕ => (rseq n : ℂ)) atTop (𝓝 (0:ℂ)) := by
        have := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp hrseq_tend0
        simpa [Function.comp_def] using this
      have h := tendsto_const_nhds (x := c).add hof
      simpa [wn] using h
    have hwn_D_ev : ∀ᶠ n in atTop, wn n ∈ D := by
      have hlt : ∀ᶠ n in atTop, rseq n < ρ := by
        have hball : Metric.ball (0:ℝ) ρ ∈ 𝓝 (0:ℝ) := Metric.ball_mem_nhds 0 hρ
        filter_upwards [hrseq_tend0.eventually hball] with n hn
        rw [Real.dist_eq, sub_zero, abs_of_pos (hrseq_pos n)] at hn
        exact hn
      filter_upwards [hlt] with n hn
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have hwn_sub : wn n - c = (rseq n : ℂ) := by simp [wn]
        rw [hwn_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrseq_pos n)]
        exact hn
      · change wn n - c ∈ Complex.slitPlane
        have hwn_sub : wn n - c = (rseq n : ℂ) := by simp [wn]
        rw [hwn_sub, Complex.mem_slitPlane_iff]
        left
        simp [hrseq_pos n]
    have hu_eq_ev : ∀ᶠ n in atTop,
        (Fp (wn n)).re = a.re * Real.log (rseq n) + (Q (wn n)).re := by
      filter_upwards [hwn_D_ev] with n hn
      have hsub : wn n - c = (rseq n : ℂ) := by simp [wn]
      have hlogeq : Complex.log ((rseq n : ℝ) : ℂ) = ((Real.log (rseq n) : ℝ) : ℂ) :=
        (Complex.ofReal_log (hrseq_pos n).le).symm
      simp [Fp, hsub, hlogeq, Complex.mul_re]
    have hu_bdd : ∀ᶠ n in atTop, |(Fp (wn n)).re| ≤ M + |C| := by
      filter_upwards [hwn_D_ev] with n hn
      have hCD := hC hn
      change (Fp (wn n)).re = H (wn n) + C at hCD
      have hHM := hM (wn n) (hD_sub_D0 hn)
      rw [hCD]
      calc |H (wn n) + C| ≤ |H (wn n)| + |C| := abs_add_le _ _
        _ ≤ M + |C| := by linarith
    have hQ_seq : Tendsto (fun n => (Q (wn n)).re) atTop (𝓝 ((Q c).re)) :=
      (Complex.continuous_re.tendsto (Q c)).comp (hQcont.tendsto.comp hwn_tend)
    rcases lt_or_gt_of_ne (Ne.symm hne) with hpos | hneg
    · have h1 : Tendsto (fun n => a.re * Real.log (rseq n) + (Q (wn n)).re)
          atTop atBot :=
        (Filter.Tendsto.const_mul_atBot hpos hlog_tend).atBot_add hQ_seq
      have hlim : Tendsto (fun n => (Fp (wn n)).re) atTop atBot :=
        h1.congr' (hu_eq_ev.mono fun n hn => hn.symm)
      have hlt := hlim.eventually (eventually_lt_atBot (-(M + |C|) - 1))
      have hge : ∀ᶠ n in atTop, -(M + |C|) ≤ (Fp (wn n)).re := by
        filter_upwards [hu_bdd] with n hn
        exact (abs_le.mp hn).1
      obtain ⟨n, hn1, hn2⟩ := (hlt.and hge).exists
      linarith
    · have h1 : Tendsto (fun n => Real.log (rseq n) * a.re) atTop atTop :=
        hlog_tend.atBot_mul_const_of_neg hneg
      have h1' : Tendsto (fun n => a.re * Real.log (rseq n)) atTop atTop :=
        h1.congr' (Filter.Eventually.of_forall fun n => by ring)
      have hlim : Tendsto (fun n => (Fp (wn n)).re) atTop atTop :=
        (h1'.atTop_add hQ_seq).congr' (hu_eq_ev.mono fun n hn => hn.symm)
      have hgt := hlim.eventually (eventually_gt_atTop (M + |C| + 1))
      have hle : ∀ᶠ n in atTop, (Fp (wn n)).re ≤ M + |C| := by
        filter_upwards [hu_bdd] with n hn
        exact (abs_le.mp hn).2
      obtain ⟨n, hn1, hn2⟩ := (hgt.and hle).exists
      linarith
  have ha_im : a.im = 0 := by
    let r : ℝ := ρ / 4
    have hrdef : r = ρ / 4 := rfl
    have hr : 0 < r := by dsimp [r]; positivity
    have hrρ : r < ρ := by dsimp [r]; linarith
    let eps : ℕ → ℝ := fun n => r / ((n : ℝ) + 1)
    have heps_pos : ∀ n, 0 < eps n := fun n => by positivity
    have heps_le : ∀ n, eps n ≤ r := by
      intro n
      dsimp [eps]
      rw [div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have heps_tend : Tendsto eps atTop (𝓝 (0:ℝ)) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
      simpa [eps, div_eq_mul_inv, mul_comm] using h
    have hof_eps : Tendsto (fun n => (eps n : ℂ)) atTop (𝓝 (0:ℂ)) := by
      have := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp heps_tend
      simpa [Function.comp_def] using this
    let zm : ℕ → ℂ := fun n => (-(r : ℂ)) - I * (eps n : ℂ)
    let zp : ℕ → ℂ := fun n => (-(r : ℂ)) + I * (eps n : ℂ)
    have hzm_tend : Tendsto zm atTop (𝓝 (-(r : ℂ))) := by
      have hI : Tendsto (fun n => I * (eps n : ℂ)) atTop (𝓝 (0:ℂ)) := by
        have := (tendsto_const_nhds (x := I)).mul hof_eps
        simpa using this
      have h := (tendsto_const_nhds (x := (-(r : ℂ)))).sub hI
      simpa [zm] using h
    have hzp_tend : Tendsto zp atTop (𝓝 (-(r : ℂ))) := by
      have hI : Tendsto (fun n => I * (eps n : ℂ)) atTop (𝓝 (0:ℂ)) := by
        have := (tendsto_const_nhds (x := I)).mul hof_eps
        simpa using this
      have h := (tendsto_const_nhds (x := (-(r : ℂ)))).add hI
      simpa [zp] using h
    have hzm_norm : ∀ n, ‖zm n‖ < ρ := by
      intro n
      have hnorm : ‖zm n‖ ≤ r + eps n := by
        dsimp [zm]
        calc ‖(-(r : ℂ)) - I * (eps n : ℂ)‖ ≤ ‖(-(r : ℂ))‖ + ‖I * (eps n : ℂ)‖ :=
              norm_sub_le _ _
          _ = r + eps n := by
              rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
              rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (heps_pos n)]
      linarith [heps_le n, hrdef, hρ]
    have hzp_norm : ∀ n, ‖zp n‖ < ρ := by
      intro n
      have hnorm : ‖zp n‖ ≤ r + eps n := by
        dsimp [zp]
        calc ‖(-(r : ℂ)) + I * (eps n : ℂ)‖ ≤ ‖(-(r : ℂ))‖ + ‖I * (eps n : ℂ)‖ :=
              norm_add_le _ _
          _ = r + eps n := by
              rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
              rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (heps_pos n)]
      linarith [heps_le n, hrdef, hρ]
    have hzm_D_ev : ∀ᶠ n in atTop, c + zm n ∈ D := by
      filter_upwards with n
      refine ⟨?_, ?_⟩
      · have hsub : c + zm n - c = zm n := by simp
        rw [Metric.mem_ball, dist_eq_norm, hsub]
        exact hzm_norm n
      · change (c + zm n) - c ∈ Complex.slitPlane
        have hsub : c + zm n - c = zm n := by simp
        rw [hsub, Complex.mem_slitPlane_iff]
        right
        simp [zm, Complex.mul_im]
        exact (heps_pos n).ne'
    have hzp_D_ev : ∀ᶠ n in atTop, c + zp n ∈ D := by
      filter_upwards with n
      refine ⟨?_, ?_⟩
      · have hsub : c + zp n - c = zp n := by simp
        rw [Metric.mem_ball, dist_eq_norm, hsub]
        exact hzp_norm n
      · change (c + zp n) - c ∈ Complex.slitPlane
        have hsub : c + zp n - c = zp n := by simp
        rw [hsub, Complex.mem_slitPlane_iff]
        right
        simp [zp, Complex.mul_im]
        exact (heps_pos n).ne'
    -- continuity at w0 = c - r
    have hw0D0 : c - (r : ℂ) ∈ D0 := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have hsub : c - (r : ℂ) - c = -(r : ℂ) := by ring
        rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
        linarith [hρdef]
      · simp [sub_eq_zero, hr.ne']
    have hD0open : IsOpen D0 := Metric.isOpen_ball.sdiff isClosed_singleton
    have hHcont_w0 : ContinuousAt H (c - (r : ℂ)) :=
      hH.continuousOn.continuousAt (hD0open.mem_nhds hw0D0)
    have hw0s : c - (r : ℂ) ∈ s := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : c - (r : ℂ) - c = -(r : ℂ) := by ring
      rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact hrρ
    have hQcont_w0 : ContinuousAt Q (c - (r : ℂ)) :=
      (hQder (c - (r : ℂ)) hw0s).differentiableAt.continuousAt
    have hlog_m : Tendsto (fun n => Complex.log (zm n)) atTop
        (𝓝 ((Real.log r : ℂ) - (π : ℂ) * I)) := by
      have hwithin : Tendsto zm atTop (𝓝[{z : ℂ | z.im < 0}] (-(r : ℂ))) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within zm hzm_tend ?_
        filter_upwards with n
        simp [zm, Complex.mul_im, heps_pos n]
      have hlim := Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
        (z := (-(r : ℂ))) (by simp [hr]) (by simp)
      have hcomp := hlim.comp hwithin
      have hnorm : ‖(-(r : ℂ))‖ = r := by
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      simpa [Function.comp_def, hnorm] using hcomp
    have hlog_p : Tendsto (fun n => Complex.log (zp n)) atTop
        (𝓝 ((Real.log r : ℂ) + (π : ℂ) * I)) := by
      have hwithin : Tendsto zp atTop (𝓝[{z : ℂ | 0 ≤ z.im}] (-(r : ℂ))) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within zp hzp_tend ?_
        filter_upwards with n
        have him : 0 < (zp n).im := by
          simp [zp, Complex.mul_im, heps_pos n]
        exact le_of_lt him
      have hlim := Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
        (z := (-(r : ℂ))) (by simp [hr]) (by simp)
      have hcomp := hlim.comp hwithin
      have hnorm : ‖(-(r : ℂ))‖ = r := by
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      simpa [Function.comp_def, hnorm] using hcomp
    have hw_tend_m : Tendsto (fun n => c + zm n) atTop (𝓝 (c - (r : ℂ))) := by
      have h := hzm_tend.const_add c
      simpa [sub_eq_add_neg] using h
    have hw_tend_p : Tendsto (fun n => c + zp n) atTop (𝓝 (c - (r : ℂ))) := by
      have h := hzp_tend.const_add c
      simpa [sub_eq_add_neg] using h
    have hHseq_m : Tendsto (fun n => H (c + zm n)) atTop (𝓝 (H (c - (r : ℂ)))) :=
      hHcont_w0.tendsto.comp hw_tend_m
    have hHseq_p : Tendsto (fun n => H (c + zp n)) atTop (𝓝 (H (c - (r : ℂ)))) :=
      hHcont_w0.tendsto.comp hw_tend_p
    have hQseq_m : Tendsto (fun n => Q (c + zm n)) atTop (𝓝 (Q (c - (r : ℂ)))) :=
      hQcont_w0.tendsto.comp hw_tend_m
    have hQseq_p : Tendsto (fun n => Q (c + zp n)) atTop (𝓝 (Q (c - (r : ℂ)))) :=
      hQcont_w0.tendsto.comp hw_tend_p
    have hu_tend1_m : Tendsto (fun n => (Fp (c + zm n)).re) atTop
        (𝓝 (H (c - (r : ℂ)) + C)) := by
      have h : Tendsto (fun n => H (c + zm n) + C) atTop
          (𝓝 (H (c - (r : ℂ)) + C)) := by
        simpa using hHseq_m.add tendsto_const_nhds
      refine h.congr' ?_
      filter_upwards [hzm_D_ev] with n hn
      have hCD := hC hn
      change (Fp (c + zm n)).re = H (c + zm n) + C at hCD
      exact hCD.symm
    have hu_tend2_m : Tendsto (fun n => (Fp (c + zm n)).re) atTop
        (𝓝 ((a * ((Real.log r : ℂ) - (π : ℂ) * I) + Q (c - (r : ℂ))).re)) := by
      have h1 : Tendsto (fun n => a * Complex.log (zm n)) atTop
          (𝓝 (a * ((Real.log r : ℂ) - (π : ℂ) * I))) := by
        have := (tendsto_const_nhds (x := a)).mul hlog_m
        simpa using this
      have hcomp : Tendsto (fun n => a * Complex.log (zm n) + Q (c + zm n)) atTop
          (𝓝 (a * ((Real.log r : ℂ) - (π : ℂ) * I) + Q (c - (r : ℂ)))) :=
        h1.add hQseq_m
      have h2 : Tendsto (fun n => (a * Complex.log (zm n) + Q (c + zm n)).re) atTop
          (𝓝 ((a * ((Real.log r : ℂ) - (π : ℂ) * I) + Q (c - (r : ℂ))).re)) := by
        have := (Complex.continuous_re.tendsto
          (a * ((Real.log r : ℂ) - (π : ℂ) * I) + Q (c - (r : ℂ)))).comp hcomp
        simpa [Function.comp_def] using this
      refine h2.congr' ?_
      filter_upwards with n
      simp [Fp]
    have hu_tend1_p : Tendsto (fun n => (Fp (c + zp n)).re) atTop
        (𝓝 (H (c - (r : ℂ)) + C)) := by
      have h : Tendsto (fun n => H (c + zp n) + C) atTop
          (𝓝 (H (c - (r : ℂ)) + C)) := by
        simpa using hHseq_p.add tendsto_const_nhds
      refine h.congr' ?_
      filter_upwards [hzp_D_ev] with n hn
      have hCD := hC hn
      change (Fp (c + zp n)).re = H (c + zp n) + C at hCD
      exact hCD.symm
    have hu_tend2_p : Tendsto (fun n => (Fp (c + zp n)).re) atTop
        (𝓝 ((a * ((Real.log r : ℂ) + (π : ℂ) * I) + Q (c - (r : ℂ))).re)) := by
      have h1 : Tendsto (fun n => a * Complex.log (zp n)) atTop
          (𝓝 (a * ((Real.log r : ℂ) + (π : ℂ) * I))) := by
        have := (tendsto_const_nhds (x := a)).mul hlog_p
        simpa using this
      have hcomp : Tendsto (fun n => a * Complex.log (zp n) + Q (c + zp n)) atTop
          (𝓝 (a * ((Real.log r : ℂ) + (π : ℂ) * I) + Q (c - (r : ℂ)))) :=
        h1.add hQseq_p
      have h2 : Tendsto (fun n => (a * Complex.log (zp n) + Q (c + zp n)).re) atTop
          (𝓝 ((a * ((Real.log r : ℂ) + (π : ℂ) * I) + Q (c - (r : ℂ))).re)) := by
        have := (Complex.continuous_re.tendsto
          (a * ((Real.log r : ℂ) + (π : ℂ) * I) + Q (c - (r : ℂ)))).comp hcomp
        simpa [Function.comp_def] using this
      refine h2.congr' ?_
      filter_upwards with n
      simp [Fp]
    have hlow_eq : H (c - (r : ℂ)) + C =
        (a * ((Real.log r : ℂ) - (π : ℂ) * I) + Q (c - (r : ℂ))).re :=
      tendsto_nhds_unique hu_tend1_m hu_tend2_m
    have hup_eq : H (c - (r : ℂ)) + C =
        (a * ((Real.log r : ℂ) + (π : ℂ) * I) + Q (c - (r : ℂ))).re :=
      tendsto_nhds_unique hu_tend1_p hu_tend2_p
    have hEq : (a * ((Real.log r : ℂ) - (π : ℂ) * I) + Q (c - (r : ℂ))).re =
        (a * ((Real.log r : ℂ) + (π : ℂ) * I) + Q (c - (r : ℂ))).re := by
      rw [← hlow_eq, hup_eq]
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im] at hEq
    rw [ha_re] at hEq
    nlinarith [Real.pi_pos]
  have ha_zero : a = 0 := Complex.ext ha_re ha_im
  have hQ_diff_s : DifferentiableOn ℂ Q s :=
    fun w hw => (hQder w hw).differentiableAt.differentiableWithinAt
  let h₀ : ℂ → ℂ := fun w => Q w - (C : ℂ)
  have hD_sub_t : D ⊆ s \ {c} := by
    intro w hw
    refine ⟨hw.1, ?_⟩
    intro hwc
    exact Complex.slitPlane_ne_zero hw.2 (by rw [hwc, sub_self])
  have hEq_D : D.EqOn (fun w => (h₀ w).re) H := by
    intro w hw
    have hCD := hC hw
    change (Fp w).re = H w + C at hCD
    have hFp_Q : Fp w = Q w := by
      dsimp [Fp]
      rw [ha_zero]
      simp
    rw [hFp_Q] at hCD
    have hre : (h₀ w).re = (Q w).re - C := by
      simp [h₀, Complex.sub_re]
    change (h₀ w).re = H w
    rw [hre]
    linarith
  have hcont_h0 : ContinuousOn (fun w => (h₀ w).re) (s \ {c}) := by
    have hQon : ContinuousOn Q (s \ {c}) :=
      (hQ_diff_s.mono (fun w hw => hw.1)).continuousOn
    have hRe : ContinuousOn (fun w => (Q w).re) (s \ {c}) :=
      Complex.continuous_re.comp_continuousOn hQon
    have hsubC : ContinuousOn (fun _ : ℂ => C) (s \ {c}) := continuousOn_const
    have hsubeq : ContinuousOn (fun w => (Q w).re - C) (s \ {c}) := hRe.sub hsubC
    convert hsubeq using 1
  have hD_dense : s \ {c} ⊆ closure D := by
    intro w hw
    have hwball : w ∈ Metric.ball c ρ := hw.1
    have hwne : w ≠ c := by simpa using hw.2
    by_cases hwD : w ∈ D
    · exact subset_closure hwD
    · rw [Metric.mem_closure_iff]
      intro ε hε
      have hdist : 0 < ρ - dist w c := by
        have := Metric.mem_ball.mp hwball
        linarith
      let δ : ℝ := min (ε / 2) ((ρ - dist w c) / 2)
      have hδpos : 0 < δ := lt_min (half_pos hε) (half_pos hdist)
      let b : ℂ := w + I * (δ : ℂ)
      refine ⟨b, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · have hnorm : ‖b - c‖ < ρ := by
            have hsub : b - c = (w - c) + I * (δ : ℂ) := by
              dsimp [b]
              ring
            rw [hsub]
            have htri := norm_add_le (w - c) (I * (δ : ℂ))
            have hI : ‖I * (δ : ℂ)‖ = δ := by
              rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos hδpos]
            have hδle2 : δ ≤ (ρ - dist w c) / 2 := min_le_right _ _
            have hwdist : dist w c = ‖w - c‖ := dist_eq_norm w c
            have hwlt : dist w c < ρ := Metric.mem_ball.mp hwball
            linarith [htri, hI, hδle2, hwdist, hwlt]
          rw [Metric.mem_ball]
          simpa [dist_eq_norm] using hnorm
        · have him : (b - c).im = (w - c).im + δ := by
            have hsub : b - c = (w - c) + I * (δ : ℂ) := by
              dsimp [b]
              ring
            rw [hsub]
            simp [Complex.mul_im]
          change b - c ∈ Complex.slitPlane
          rw [Complex.mem_slitPlane_iff]
          have hwim0 : (w - c).im = 0 := by
            by_contra h
            apply hwD
            refine ⟨hwball, ?_⟩
            change w - c ∈ Complex.slitPlane
            rw [Complex.mem_slitPlane_iff]
            right
            exact h
          right
          rw [him, hwim0, zero_add]
          exact hδpos.ne'
      · rw [dist_eq_norm]
        have hwb : w - b = -(I * (δ : ℂ)) := by
          dsimp [b]
          ring
        rw [hwb, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hδpos]
        have hδle : δ ≤ ε / 2 := min_le_left _ _
        linarith
  have heq_all : (s \ {c}).EqOn (fun w => (h₀ w).re) H :=
    Set.EqOn.of_subset_closure hEq_D hcont_h0
      (hH.continuousOn.mono hsub_s_D0) hD_sub_t hD_dense
  refine ⟨h₀, ?_, ?_⟩
  · exact hQ_diff_s.sub_const (C : ℂ)
  · intro w hw hwne
    exact heq_all ⟨hw, by simpa using hwne⟩

/-! ## Unconditional near-pole lifts and harmonic extension -/

/-- Unconditional near-pole holomorphic lift of the Green function: on the half-radius
canonical chart ball about the pole, `G(e₀⁻¹ w) + log ‖w - c₀‖` is the real part of a
holomorphic function. -/
theorem exists_near_pole_holomorphic_lift {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hB₀ : chartDisk p₀ r₀ ⊆ Ω)
    (hne : (GreenFamily Ω p₀ r₀).Nonempty) :
    ∃ h₀ : ℂ → ℂ,
      DifferentiableOn ℂ h₀ (Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) (r₀ / 2)) ∧
      ∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) (r₀ / 2),
        w ≠ extChartAt 𝓘(ℂ) p₀ p₀ →
        (h₀ w).re = greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p₀).symm w) +
          Real.log ‖w - extChartAt 𝓘(ℂ) p₀ p₀‖ := by
  set e₀ := extChartAt 𝓘(ℂ) p₀ with he₀
  set c₀ := e₀ p₀ with hc₀
  let H : ℂ → ℝ := fun w =>
    greenFunction Ω p₀ r₀ (e₀.symm w) + Real.log ‖w - c₀‖
  have hHharm : InnerProductSpace.HarmonicOnNhd H (Metric.ball c₀ r₀ \ {c₀}) :=
    harmonicOnNhd_greenFunction_add_poleHarm hΩ hr₀ hclosed₀ hB₀ hne
  have hHbound : ∀ w ∈ Metric.ball c₀ r₀ \ {c₀}, |H w| ≤ -Real.log r₀ := by
    intro w hw
    rcases hw with ⟨hwball, hwne⟩
    have hwt : w ∈ e₀.target :=
      hclosed₀ (Metric.ball_subset_closedBall hwball)
    set p : X := e₀.symm w with hpdef
    have hpB : p ∈ chartDisk p₀ r₀ := by
      refine ⟨e₀.map_target hwt, ?_⟩
      rw [Set.mem_preimage]
      change e₀ (e₀.symm w) ∈ Metric.ball c₀ r₀
      rwa [e₀.right_inv hwt]
    have hpne : p ≠ p₀ := by
      intro hpe
      apply hwne
      calc w = e₀ p := (e₀.right_inv hwt).symm
        _ = e₀ p₀ := by rw [hpe]
        _ = c₀ := rfl
    have hpole := greenFunction_add_poleHarm_bounded (r₀ := r₀) hne p
      ⟨hpB, by simpa using hpne⟩
    have hlog : poleHarm p₀ p = Real.log ‖w - c₀‖ := by
      simp only [poleHarm, hpdef]
      change Real.log ‖e₀ (e₀.symm w) - c₀‖ = Real.log ‖w - c₀‖
      rw [e₀.right_inv hwt]
    have hGH : H w = greenFunction Ω p₀ r₀ p + Real.log ‖w - c₀‖ := rfl
    rw [hGH, ← hlog]
    exact hpole
  obtain ⟨h₀, hdiff, hre⟩ :=
    exists_holomorphic_on_ball_of_bounded_harmonic_punctured
      (H := H) (c := c₀) (R := r₀) (M := -Real.log r₀) hr₀ hHharm hHbound
  exact ⟨h₀, hdiff, fun w hw hwne => hre w hw hwne⟩

/-- Unconditional near-pole harmonic extension of `G(e₀⁻¹ w) + log ‖w - c₀‖` across the
pole. -/
theorem exists_near_pole_harmonic_extension {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hB₀ : chartDisk p₀ r₀ ⊆ Ω)
    (hne : (GreenFamily Ω p₀ r₀).Nonempty) :
    ∃ H : ℂ → ℝ,
      InnerProductSpace.HarmonicOnNhd H
        (Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) (r₀ / 2)) ∧
      ∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) (r₀ / 2),
        w ≠ extChartAt 𝓘(ℂ) p₀ p₀ →
        H w = greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p₀).symm w) +
          Real.log ‖w - extChartAt 𝓘(ℂ) p₀ p₀‖ := by
  obtain ⟨h₀, hdiff, hre⟩ :=
    exists_near_pole_holomorphic_lift hΩ hr₀ hclosed₀ hB₀ hne
  refine ⟨fun w => (h₀ w).re, ?_, hre⟩
  intro w hw
  exact (hdiff.analyticAt (Metric.isOpen_ball.mem_nhds hw)).harmonicAt_re

/-- The near-pole local uniformizer is holomorphic and satisfies the unconditional modulus
identity `‖Φ₀(w)‖ = exp(-G(e₀⁻¹ w))` on the punctured half-radius chart ball. -/
theorem exists_near_pole_localUniformizer {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hB₀ : chartDisk p₀ r₀ ⊆ Ω)
    (hne : (GreenFamily Ω p₀ r₀).Nonempty) :
    ∃ h₀ : ℂ → ℂ,
      DifferentiableOn ℂ h₀ (Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) (r₀ / 2)) ∧
      (∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) (r₀ / 2),
        w ≠ extChartAt 𝓘(ℂ) p₀ p₀ →
        (h₀ w).re = greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p₀).symm w) +
          Real.log ‖w - extChartAt 𝓘(ℂ) p₀ p₀‖) ∧
      (∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) (r₀ / 2),
        w ≠ extChartAt 𝓘(ℂ) p₀ p₀ →
        ‖localUniformizer (extChartAt 𝓘(ℂ) p₀ p₀) h₀ w‖ =
          Real.exp (-greenFunction Ω p₀ r₀
            ((extChartAt 𝓘(ℂ) p₀).symm w))) := by
  obtain ⟨h₀, hdiff, hre⟩ :=
    exists_near_pole_holomorphic_lift hΩ hr₀ hclosed₀ hB₀ hne
  refine ⟨h₀, hdiff, hre, ?_⟩
  intro w hw hwne
  exact norm_localUniformizer (r := r₀ / 2) (hre := hre) hw hwne


/-- Chart criterion for `MDifferentiableAt` on a complex manifold (local copy for this
module). -/
lemma mdifferentiableAt_of_analyticAt_chart_local {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {f : X → ℂ} {x : X}
    (han : AnalyticAt ℂ (fun z => f ((extChartAt 𝓘(ℂ) x).symm z))
      (extChartAt 𝓘(ℂ) x x)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := by
  rw [mdifferentiableAt_iff]
  constructor
  · have hc : ContinuousAt
        ((fun z => f ((extChartAt 𝓘(ℂ) x).symm z)) ∘ extChartAt 𝓘(ℂ) x) x :=
      han.continuousAt.comp (continuousAt_extChartAt x)
    refine hc.congr ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℂ)) x] with y hy
    simp only [Function.comp_apply]
    rw [(extChartAt 𝓘(ℂ) x).left_inv hy]
  · have hw : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) x f =
        fun z => f ((extChartAt 𝓘(ℂ) x).symm z) := by
      ext z
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        Function.comp_apply, id_eq]
    rw [hw]
    exact han.differentiableAt.differentiableWithinAt

/-- Absolute bound for `G(e₀⁻¹ w) + log ‖w - c₀‖` on the punctured canonical chart ball. -/
lemma abs_greenFunction_add_poleHarm_le {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X}
    {p₀ : X} {r₀ : ℝ} (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hB₀ : chartDisk p₀ r₀ ⊆ Ω)
    (hne : (GreenFamily Ω p₀ r₀).Nonempty) :
    ∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) r₀ \
        {extChartAt 𝓘(ℂ) p₀ p₀},
      |greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p₀).symm w) +
          Real.log ‖w - extChartAt 𝓘(ℂ) p₀ p₀‖| ≤ -Real.log r₀ := by
  set e₀ := extChartAt 𝓘(ℂ) p₀ with he₀
  set c₀ := e₀ p₀ with hc₀
  intro w hw
  rcases hw with ⟨hwball, hwne⟩
  have hwt : w ∈ e₀.target :=
    hclosed₀ (Metric.ball_subset_closedBall hwball)
  set p : X := e₀.symm w with hpdef
  have hpB : p ∈ chartDisk p₀ r₀ := by
    refine ⟨e₀.map_target hwt, ?_⟩
    rw [Set.mem_preimage]
    change e₀ (e₀.symm w) ∈ Metric.ball c₀ r₀
    rwa [e₀.right_inv hwt]
  have hpne : p ≠ p₀ := by
    intro hpe
    apply hwne
    calc w = e₀ p := (e₀.right_inv hwt).symm
      _ = e₀ p₀ := by rw [hpe]
      _ = c₀ := rfl
  have hpole := greenFunction_add_poleHarm_bounded (r₀ := r₀) hne p
    ⟨hpB, by simpa using hpne⟩
  have hlog : poleHarm p₀ p = Real.log ‖w - c₀‖ := by
    simp only [poleHarm, hpdef]
    change Real.log ‖e₀ (e₀.symm w) - c₀‖ = Real.log ‖w - c₀‖
    rw [e₀.right_inv hwt]
  have hG : greenFunction Ω p₀ r₀ (e₀.symm w) =
      greenFunction Ω p₀ r₀ p := rfl
  rw [hG, ← hlog]
  exact hpole

/-- **Conditional global uniformizer (Stage 2).**  Assuming a global holomorphic lift
`f` of the Green function on `Ω \ {p₀}` (the cocycle trivialization on simply connected
`Ω`), the function `exp(-f)` extends across `p₀` to a global holomorphic `Φ` with
`Φ(p₀)=0` and `‖Φ(p)‖ = exp(-G(p))` on `Ω \ {p₀}`. -/
theorem exists_global_uniformizer_of_global_lift {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hB₀ : chartDisk p₀ r₀ ⊆ Ω)
    (hne : (GreenFamily Ω p₀ r₀).Nonempty)
    (f : X → ℂ)
    (hf_holo : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (Ω \ {p₀}))
    (hf_re : ∀ p ∈ Ω \ {p₀}, (f p).re = greenFunction Ω p₀ r₀ p) :
    ∃ Φ : X → ℂ,
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ Ω ∧
      Φ p₀ = 0 ∧
      (∀ p ∈ Ω, p ≠ p₀ → ‖Φ p‖ = Real.exp (-greenFunction Ω p₀ r₀ p)) ∧
      (∀ p ∈ Ω \ {p₀}, Φ p = Complex.exp (-f p)) := by
  classical
  set e₀ := extChartAt 𝓘(ℂ) p₀ with he₀
  set c₀ := e₀ p₀ with hc₀
  let M : ℝ := -Real.log r₀
  let expf : X → ℂ := fun p => Complex.exp (-f p)
  let Φ : X → ℂ := Function.update expf p₀ 0
  have hΦ_ne : ∀ p, p ≠ p₀ → Φ p = expf p := fun p hp =>
    Function.update_of_ne hp 0 expf
  have hΦ_p0 : Φ p₀ = 0 := by simp [Φ]
  have hΦ_re : ∀ p ∈ Ω \ {p₀}, Φ p = Complex.exp (-f p) := by
    intro p hp
    exact hΦ_ne p (by simpa using hp.2)
  have hΦ_norm : ∀ p ∈ Ω, p ≠ p₀ → ‖Φ p‖ = Real.exp (-greenFunction Ω p₀ r₀ p) := by
    intro p hp hpne
    rw [hΦ_ne p hpne]
    rw [show expf p = Complex.exp (-f p) from rfl, Complex.norm_exp]
    rw [show (-f p).re = -(f p).re by simp]
    rw [hf_re p ⟨hp, by simpa using hpne⟩]
  -- Holomorphy away from the pole
  have hΦ_holo_off : ∀ p ∈ Ω \ {p₀}, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Φ p := by
    intro p hp
    have hΦ_eq_expf : Φ =ᶠ[𝓝 p] expf := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hp.2)] with q hq
      exact hΦ_ne q (by simpa using hq)
    have hfMD : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p :=
      (hf_holo p hp).mdifferentiableAt ((hΩ.sdiff isClosed_singleton).mem_nhds hp)
    have hneg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun q => -f q) p := hfMD.neg
    have hexp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ => Complex.exp z) (-f p) :=
      mdifferentiableAt_iff_differentiableAt.mpr Complex.differentiableAt_exp
    have hexpf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) expf p := hexp.comp p hneg
    exact hexpf.congr_of_eventuallyEq hΦ_eq_expf
  -- Holomorphy at the pole via removable singularity in the pole chart
  let Ψ : ℂ → ℂ := fun w => if w = c₀ then 0 else Complex.exp (-f (e₀.symm w))
  have hΨ_diff : ∀ᶠ z in 𝓝[≠] c₀, DifferentiableAt ℂ Ψ z := by
    have hball : Metric.ball c₀ r₀ ∈ 𝓝 c₀ := Metric.ball_mem_nhds c₀ hr₀
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds hball] with z hzne hzball
    have hzne' : z ≠ c₀ := by simpa using hzne
    have hzt : z ∈ e₀.target :=
      hclosed₀ (Metric.ball_subset_closedBall hzball)
    set p : X := e₀.symm z with hpdef
    have hpB : p ∈ chartDisk p₀ r₀ := by
      refine ⟨e₀.map_target hzt, ?_⟩
      rw [Set.mem_preimage]
      change e₀ (e₀.symm z) ∈ Metric.ball c₀ r₀
      rwa [e₀.right_inv hzt]
    have hpne : p ≠ p₀ := by
      intro hpe
      apply hzne'
      calc z = e₀ p := (e₀.right_inv hzt).symm
        _ = e₀ p₀ := by rw [hpe]
        _ = c₀ := rfl
    have hpU : p ∈ Ω \ {p₀} := ⟨hB₀ hpB, by simpa using hpne⟩
    have hfMD : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p :=
      (hf_holo p hpU).mdifferentiableAt ((hΩ.sdiff isClosed_singleton).mem_nhds hpU)
    have hsymmMD : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e₀.symm z :=
      (mdifferentiableOn_extChartAt_symm (I := 𝓘(ℂ)) (x := p₀)).mdifferentiableAt
        ((isOpen_extChartAt_target (I := 𝓘(ℂ)) p₀).mem_nhds hzt)
    have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ => f (e₀.symm w)) z :=
      MDifferentiableAt.comp (f := e₀.symm) z (g := f) hfMD hsymmMD
    have hdiff : DifferentiableAt ℂ (fun w : ℂ => f (e₀.symm w)) z :=
      mdifferentiableAt_iff_differentiableAt.mp hcomp
    have hExp' : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (-f (e₀.symm w))) z :=
      hdiff.neg.cexp
    have heq : (fun w : ℂ => Complex.exp (-f (e₀.symm w))) =ᶠ[𝓝 z] Ψ := by
      filter_upwards [isOpen_ne.mem_nhds hzne'] with w hw
      simp [Ψ, hw]
    exact hExp'.congr_of_eventuallyEq heq.symm
  have hΨ_cont : ContinuousAt Ψ c₀ := by
    rw [ContinuousAt, show Ψ c₀ = 0 by simp [Ψ]]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hball : Metric.ball c₀ r₀ ∈ 𝓝 c₀ := Metric.ball_mem_nhds c₀ hr₀
    have hbound : ∀ᶠ w in 𝓝 c₀,
        ‖Ψ w‖ ≤ Real.exp M * ‖w - c₀‖ := by
      filter_upwards [hball] with w hwball
      by_cases hwc : w = c₀
      · subst hwc
        simp [Ψ]
      · have hwne' : w ≠ c₀ := hwc
        have hnorm : ‖Ψ w‖ =
            Real.exp (-greenFunction Ω p₀ r₀ (e₀.symm w)) := by
          simp only [Ψ, if_neg hwne', Complex.norm_exp]
          rw [show (-f (e₀.symm w)).re = -(f (e₀.symm w)).re by simp]
          have hwt : w ∈ e₀.target := hclosed₀ (Metric.ball_subset_closedBall hwball)
          have hpB : e₀.symm w ∈ chartDisk p₀ r₀ := by
            refine ⟨e₀.map_target hwt, ?_⟩
            rw [Set.mem_preimage]
            change e₀ (e₀.symm w) ∈ Metric.ball c₀ r₀
            rwa [e₀.right_inv hwt]
          have hpne : e₀.symm w ≠ p₀ := by
            intro hpe
            apply hwne'
            calc w = e₀ (e₀.symm w) := (e₀.right_inv hwt).symm
              _ = e₀ p₀ := by rw [hpe]
              _ = c₀ := rfl
          rw [hf_re (e₀.symm w) ⟨hB₀ hpB, by simpa using hpne⟩]
        rw [hnorm]
        have hpol := abs_greenFunction_add_poleHarm_le (r₀ := r₀) hclosed₀ hB₀ hne w
          ⟨hwball, by simpa [e₀, c₀] using hwne'⟩
        have hG : greenFunction Ω p₀ r₀ (e₀.symm w) +
            Real.log ‖w - c₀‖ ≥ -M := by
          have h := (abs_le.mp hpol).1
          dsimp [M]
          linarith
        have hG' : -greenFunction Ω p₀ r₀ (e₀.symm w) ≤
            Real.log ‖w - c₀‖ + M := by
          dsimp [M]
          linarith
        calc Real.exp (-greenFunction Ω p₀ r₀ (e₀.symm w))
            ≤ Real.exp (Real.log ‖w - c₀‖ + M) := Real.exp_le_exp.mpr hG'
          _ = Real.exp M * ‖w - c₀‖ := by
              rw [Real.exp_add, Real.exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr hwne'))]
              ring
    have hup : Tendsto (fun w : ℂ => Real.exp M * ‖w - c₀‖) (𝓝 c₀) (𝓝 0) := by
      have hnorm : Tendsto (fun w : ℂ => ‖w - c₀‖) (𝓝 c₀) (𝓝 0) := by
        have hcont_sub : Continuous (fun w : ℂ => w - c₀) :=
          continuous_id.sub continuous_const
        have h0 : Tendsto (fun w : ℂ => w - c₀) (𝓝 c₀) (𝓝 0) := by
          simpa using hcont_sub.tendsto c₀
        simpa [Function.comp_def] using (continuous_norm.tendsto (0 : ℂ)).comp h0
      simpa using hnorm.const_mul (Real.exp M)
    have hzero : Tendsto (fun w : ℂ => (0 : ℝ)) (𝓝 c₀) (𝓝 0) := tendsto_const_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hup
      (Filter.Eventually.of_forall fun w => norm_nonneg (Ψ w)) hbound
  have hΨ_analytic : AnalyticAt ℂ Ψ c₀ :=
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hΨ_diff hΨ_cont
  have hchart_eq : (fun w : ℂ => Φ (e₀.symm w)) =ᶠ[𝓝 c₀] Ψ := by
    have hball : Metric.ball c₀ r₀ ∈ 𝓝 c₀ := Metric.ball_mem_nhds c₀ hr₀
    filter_upwards [hball] with w hwball
    by_cases hwc : w = c₀
    · subst hwc
      have hsymm : e₀.symm c₀ = p₀ := by
        change e₀.symm (e₀ p₀) = p₀
        exact e₀.left_inv (mem_extChartAt_source p₀)
      simp [Ψ, hΦ_p0, hsymm]
    · have hwc' : w ≠ c₀ := hwc
      have hwt : w ∈ e₀.target := hclosed₀ (Metric.ball_subset_closedBall hwball)
      have hpne : e₀.symm w ≠ p₀ := by
        intro hpe
        apply hwc'
        calc w = e₀ (e₀.symm w) := (e₀.right_inv hwt).symm
          _ = e₀ p₀ := by rw [hpe]
          _ = c₀ := rfl
      simp [Ψ, hwc', hΦ_ne _ hpne, expf]
  have hchart_analytic : AnalyticAt ℂ (fun w : ℂ => Φ (e₀.symm w)) c₀ :=
    (analyticAt_congr hchart_eq).mpr hΨ_analytic
  have hΦ_holo_p0 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Φ p₀ := by
    apply mdifferentiableAt_of_analyticAt_chart_local
    simpa [e₀, c₀] using hchart_analytic
  have hΦ_holo : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ Ω := by
    intro p hp
    by_cases hpp : p = p₀
    · subst hpp
      exact hΦ_holo_p0.mdifferentiableWithinAt
    · have hpU : p ∈ Ω \ {p₀} := ⟨hp, by simpa using hpp⟩
      exact (hΦ_holo_off p hpU).mdifferentiableWithinAt
  exact ⟨Φ, hΦ_holo, hΦ_p0, hΦ_norm, hΦ_re⟩


/-! ## Boundary decay and the disk map (Stage 3 ingredients) -/

/-- Every member of the Green family is dominated by `-G` on the punctured domain. -/
lemma greenFunction_le_neg_of_mem {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] {Ω : Set X} (hΩ : IsOpen Ω) {p₀ : X} {r₀ : ℝ}
    {u : X → ℝ} (hu : u ∈ GreenFamily Ω p₀ r₀) {p : X} (hp : p ∈ Ω \ {p₀}) :
    greenFunction Ω p₀ r₀ p ≤ -u p := by
  have hbdd : BddAbove ((fun u : X → ℝ => u p) '' GreenFamily Ω p₀ r₀) := by
    obtain ⟨V, hV, M, hM⟩ := GreenFamily.bddAbove_local hΩ (p := p) hp
    refine ⟨M, ?_⟩
    rintro y ⟨v, hv, rfl⟩
    exact hM v hv p (mem_of_mem_nhds hV)
  have hle : u p ≤ sSup ((fun u : X → ℝ => u p) '' GreenFamily Ω p₀ r₀) :=
    le_csSup hbdd ⟨u, hu, rfl⟩
  rw [greenFunction_eq_neg_sSup]
  linarith

/-- **Boundary decay from barriers.**  If `c * b` belongs to the Green family and `b` is a
continuous boundary barrier with `b(ζ)=0` and `b ≤ 0`, then `G → 0` at `ζ`. -/
theorem tendsto_greenFunction_zero_of_barrier {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p₀ : X} {r₀ : ℝ} (hne : (GreenFamily Ω p₀ r₀).Nonempty) (hp₀Ω : p₀ ∈ Ω)
    {ζ : X} (hζΩ : ζ ∈ frontier Ω)
    (b : X → ℝ) (hb_cont : ContinuousOn b (closure Ω))
    (hb_zero : b ζ = 0)
    (hb_nonpos : ∀ p ∈ closure Ω, b p ≤ 0)
    (c : ℝ) (hc : 0 < c) (hb_mem : (fun p => c * b p) ∈ GreenFamily Ω p₀ r₀) :
    Tendsto (fun p => greenFunction Ω p₀ r₀ p) (𝓝[Ω] ζ) (𝓝 0) := by
  have hζ_not_int : ζ ∉ interior Ω := by
    have h := hζΩ
    rw [frontier] at h
    exact h.2
  have hζne : ζ ≠ p₀ := by
    intro h
    apply hζ_not_int
    rw [h, hΩ.interior_eq]
    exact hp₀Ω
  have hev_ne : ∀ᶠ p in 𝓝[Ω] ζ, p ≠ p₀ := by
    have hmem : ({p₀}ᶜ : Set X) ∈ 𝓝 ζ :=
      isOpen_compl_singleton.mem_nhds (by simpa using hζne)
    exact eventually_nhdsWithin_of_eventually_nhds hmem
  have hζclosure : ζ ∈ closure Ω := frontier_subset_closure hζΩ
  have hb_tend : Tendsto (fun p => b p) (𝓝[Ω] ζ) (𝓝 0) := by
    have h1 : Tendsto b (𝓝[closure Ω] ζ) (𝓝 (b ζ)) :=
      (hb_cont.continuousWithinAt hζclosure).tendsto
    have h2 : Tendsto b (𝓝[closure Ω] ζ) (𝓝 0) := by simpa [hb_zero] using h1
    exact h2.mono_left (nhdsWithin_mono ζ subset_closure)
  have hright : Tendsto (fun p => -c * b p) (𝓝[Ω] ζ) (𝓝 0) := by
    have h := hb_tend.const_mul (-c)
    simpa [mul_comm] using h
  have hge : ∀ᶠ p in 𝓝[Ω] ζ, 0 ≤ greenFunction Ω p₀ r₀ p := by
    filter_upwards [self_mem_nhdsWithin, hev_ne] with p hpΩ hpne
    exact greenFunction_nonneg hne ⟨hpΩ, by simpa using hpne⟩
  have hle : ∀ᶠ p in 𝓝[Ω] ζ, greenFunction Ω p₀ r₀ p ≤ -c * b p := by
    filter_upwards [self_mem_nhdsWithin, hev_ne] with p hpΩ hpne
    have h := greenFunction_le_neg_of_mem hΩ hb_mem (p := p) ⟨hpΩ, by simpa using hpne⟩
    have h' : -(c * b p) = -c * b p := by ring
    linarith
  have hzero : Tendsto (fun _ : X => (0 : ℝ)) (𝓝[Ω] ζ) (𝓝 0) := tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hright hge hle

/-- A uniformizer with `‖Φ‖ = exp(-G)` and `G > 0` maps the domain into the open unit disk. -/
theorem uniformizer_maps_ball {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Ω : Set X} {p₀ : X} {r₀ : ℝ} (Φ : X → ℂ)
    (hΦ_zero : Φ p₀ = 0)
    (hΦ_norm : ∀ p ∈ Ω, p ≠ p₀ →
      ‖Φ p‖ = Real.exp (-greenFunction Ω p₀ r₀ p))
    (hpos : ∀ p ∈ Ω \ {p₀}, 0 < greenFunction Ω p₀ r₀ p) :
    ∀ p ∈ Ω, Φ p ∈ Metric.ball (0:ℂ) 1 := by
  intro p hp
  rw [Metric.mem_ball, dist_zero_right]
  by_cases hpp : p = p₀
  · subst hpp
    rw [hΦ_zero]
    norm_num
  · rw [hΦ_norm p hp hpp]
    have hGpos : 0 < greenFunction Ω p₀ r₀ p := hpos p ⟨hp, by simpa using hpp⟩
    have hlt : -greenFunction Ω p₀ r₀ p < (0:ℝ) := by linarith
    have hExp := Real.exp_lt_exp.mpr hlt
    simpa using hExp

/-- Boundary modulus decay: under barrier decay, `‖Φ‖ → 1` at a frontier point. -/
theorem tendsto_norm_uniformizer_one_of_barrier {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p₀ : X} {r₀ : ℝ} (hne : (GreenFamily Ω p₀ r₀).Nonempty) (hp₀Ω : p₀ ∈ Ω)
    {ζ : X} (hζΩ : ζ ∈ frontier Ω)
    (b : X → ℝ) (hb_cont : ContinuousOn b (closure Ω))
    (hb_zero : b ζ = 0)
    (hb_nonpos : ∀ p ∈ closure Ω, b p ≤ 0)
    (c : ℝ) (hc : 0 < c) (hb_mem : (fun p => c * b p) ∈ GreenFamily Ω p₀ r₀)
    (Φ : X → ℂ)
    (hΦ_norm : ∀ p ∈ Ω, p ≠ p₀ →
      ‖Φ p‖ = Real.exp (-greenFunction Ω p₀ r₀ p)) :
    Tendsto (fun p => ‖Φ p‖) (𝓝[Ω] ζ) (𝓝 1) := by
  have hG := tendsto_greenFunction_zero_of_barrier hΩ hne hp₀Ω hζΩ b hb_cont hb_zero
    hb_nonpos c hc hb_mem
  have hζ_not_int : ζ ∉ interior Ω := by
    have h := hζΩ
    rw [frontier] at h
    exact h.2
  have hζne : ζ ≠ p₀ := by
    intro h
    apply hζ_not_int
    rw [h, hΩ.interior_eq]
    exact hp₀Ω
  have hev_ne : ∀ᶠ p in 𝓝[Ω] ζ, p ≠ p₀ := by
    have hmem : ({p₀}ᶜ : Set X) ∈ 𝓝 ζ :=
      isOpen_compl_singleton.mem_nhds (by simpa using hζne)
    exact eventually_nhdsWithin_of_eventually_nhds hmem
  have hExp : Tendsto (fun p => Real.exp (-greenFunction Ω p₀ r₀ p))
      (𝓝[Ω] ζ) (𝓝 1) := by
    have hneg : Tendsto (fun p => -greenFunction Ω p₀ r₀ p) (𝓝[Ω] ζ) (𝓝 0) := by
      simpa using hG.neg
    have h := (Real.continuous_exp.tendsto (0 : ℝ)).comp hneg
    simpa [Function.comp_def] using h
  refine hExp.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hev_ne] with p hpΩ hpne
  exact (hΦ_norm p hpΩ hpne).symm


/-- **Conditional Stage 3 homeomorphism.**  If a uniformizer `Φ` maps `Ω` into the unit disk,
is proper, surjective and injective, then it induces a homeomorphism from `Ω` onto the
unit disk.  Properness, surjectivity (open mapping) and injectivity (degree one) are the
remaining Stage 3 hypotheses; this theorem isolates the topological conclusion. -/
theorem exists_uniformizer_homeomorph {X : Type*} [TopologicalSpace X]
    {Ω : Set X} (Φ : X → ℂ)
    (hballs : ∀ p ∈ Ω, Φ p ∈ Metric.ball (0:ℂ) 1)
    (hproper : IsProperMap
      (fun p : Ω => (⟨Φ p, hballs p.1 p.2⟩ : Metric.ball (0:ℂ) 1)))
    (hsurj : Function.Surjective
      (fun p : Ω => (⟨Φ p, hballs p.1 p.2⟩ : Metric.ball (0:ℂ) 1)))
    (hinj : Function.Injective
      (fun p : Ω => (⟨Φ p, hballs p.1 p.2⟩ : Metric.ball (0:ℂ) 1))) :
    ∃ e : Ω ≃ₜ Metric.ball (0:ℂ) 1, ∀ p : Ω, (e p : ℂ) = Φ p.1 := by
  classical
  let F : Ω → Metric.ball (0:ℂ) 1 := fun p => ⟨Φ p.1, hballs p.1 p.2⟩
  have hFcont : Continuous F := hproper.continuous
  have hFclosed : IsClosedMap F := hproper.isClosedMap
  have hbi : Function.Bijective F := ⟨hinj, hsurj⟩
  have hiso : IsHomeomorph F :=
    isHomeomorph_iff_continuous_isClosedMap_bijective.mpr ⟨hFcont, hFclosed, hbi⟩
  obtain ⟨e, he⟩ := isHomeomorph_iff_exists_homeomorph.mp hiso
  refine ⟨e, fun p => ?_⟩
  have hp : e p = F p := by
    have := congrFun he p
    simpa [he] using this
  have hval : (e p : Metric.ball (0:ℂ) 1) = F p := hp
  exact congrArg Subtype.val hval


/-! ## Global uniformizer by analytic continuation (Stage 3, gap 1) -/

section GlobalUniformizerConstruction

/-- Holomorphy on a canonical chart disk transported from a holomorphic function on the
coordinate ball. -/
lemma green_mdifferentiableOn_comp_chart {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {x : X} {R : ℝ} {Ψ : ℂ → ℂ}
    (hΨ : DifferentiableOn ℂ Ψ (Metric.ball (extChartAt 𝓘(ℂ) x x) R)) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun p => Ψ (extChartAt 𝓘(ℂ) x p)) (chartDisk x R) := by
  rw [mdifferentiableOn_iff_of_subset_source' (y := (0 : ℂ)) (chartDisk_subset_source x R)]
  · have hball : (extChartAt 𝓘(ℂ) x '' chartDisk x R) ⊆
        Metric.ball (extChartAt 𝓘(ℂ) x x) R := by
      rintro w ⟨p, hp, rfl⟩
      exact hp.2
    refine (hΨ.mono hball).congr ?_
    intro w hw
    rcases hw with ⟨p, hp, rfl⟩
    have hp' : p ∈ (extChartAt 𝓘(ℂ) x).source := hp.1
    rw [extChartAt_model_space_eq_id]
    simp only [Function.comp_apply, PartialEquiv.refl_coe, id_eq]
    rw [(extChartAt 𝓘(ℂ) x).left_inv hp']
  · intro p _hp
    simp [chartAt_self_eq]

/-- A holomorphic local uniformizer on an open set `U ⊆ Ω`: it has the prescribed modulus
off the pole and vanishes at the pole if the pole lies in `U`. -/
structure GreenSolutionOn {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (Ω : Set X) (p₀ : X) (G : X → ℝ) (φ : X → ℂ) (U : Set X) : Prop where
  subset : U ⊆ Ω
  holo : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ U
  norm : ∀ x ∈ U, x ≠ p₀ → ‖φ x‖ = Real.exp (-G x)
  zero : p₀ ∈ U → φ p₀ = 0

lemma GreenSolutionOn.mono {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} {p₀ : X} {G : X → ℝ} {φ : X → ℂ} {U V : Set X}
    (h : GreenSolutionOn Ω p₀ G φ U) (hVU : V ⊆ U) :
    GreenSolutionOn Ω p₀ G φ V where
  subset := hVU.trans h.subset
  holo := h.holo.mono hVU
  norm := fun x hx hxne => h.norm x (hVU hx) hxne
  zero := fun hp => h.zero (hVU hp)

/-- Two holomorphic local uniformizers on a connected open set avoiding the pole differ by a
constant of modulus one. -/
lemma green_ratio_eq_const {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} {p₀ : X} {G : X → ℝ} {U : Set X}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hp0U : p₀ ∉ U)
    {φ ψ : X → ℂ} (hφ : GreenSolutionOn Ω p₀ G φ U) (hψ : GreenSolutionOn Ω p₀ G ψ U)
    {z : X} (hz : z ∈ U) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ x ∈ U, φ x = u * ψ x := by
  have hψne : ∀ x ∈ U, ψ x ≠ 0 := by
    intro x hx hzero
    have hnorm := hψ.norm x hx (by intro h; exact hp0U (h ▸ hx))
    rw [hzero, norm_zero] at hnorm
    have : 0 < Real.exp (-G x) := Real.exp_pos _
    linarith
  let r : X → ℂ := fun x => φ x / ψ x
  have hrholo : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) r U :=
    hφ.holo.div hψ.holo hψne
  have hrn : ∀ x ∈ U, ‖r x‖ = 1 := by
    intro x hx
    have hxne : x ≠ p₀ := by intro h; exact hp0U (h ▸ hx)
    have hψn := hψ.norm x hx hxne
    have hφn := hφ.norm x hx hxne
    dsimp only [r]
    rw [norm_div, hφn, hψn, div_self (Real.exp_ne_zero _)]
  have hmax : IsMaxOn (norm ∘ r) U z := by
    intro x hx
    change ‖r x‖ ≤ ‖r z‖
    rw [hrn x hx, hrn z hz]
  have hconst := hrholo.eqOn_of_isPreconnected_of_isMaxOn_norm hUc hUo hz hmax
  refine ⟨r z, hrn z hz, fun x hx => ?_⟩
  have hxr : r x = r z := hconst hx
  have hψx := hψne x hx
  dsimp only [r] at hxr ⊢
  rw [div_eq_iff hψx] at hxr
  rw [hxr]


/-- The holomorphic local uniformizer obtained from a holomorphic lift of `G` on a chart
ball. -/
lemma greenSolutionOn_exp_neg_chartLift {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} {p₀ x : X} {G : X → ℝ} {R : ℝ}
    {F : ℂ → ℂ}
    (hsub : chartDisk x R ⊆ Ω) (hp0not : p₀ ∉ chartDisk x R)
    (hF : DifferentiableOn ℂ F (Metric.ball (extChartAt 𝓘(ℂ) x x) R))
    (hRe : ∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) x x) R,
      (F w).re = G ((extChartAt 𝓘(ℂ) x).symm w)) :
    GreenSolutionOn Ω p₀ G (fun p => Complex.exp (-F (extChartAt 𝓘(ℂ) x p)))
      (chartDisk x R) where
  subset := hsub
  holo := by
    refine green_mdifferentiableOn_comp_chart (x := x) (R := R)
      (Ψ := fun w => Complex.exp (-F w)) ?_
    exact hF.neg.cexp
  norm := by
    intro p hp hpne
    have hsrc : p ∈ (extChartAt 𝓘(ℂ) x).source := hp.1
    have hpball : extChartAt 𝓘(ℂ) x p ∈ Metric.ball (extChartAt 𝓘(ℂ) x x) R := hp.2
    rw [Complex.norm_exp]
    have hRe' := hRe (extChartAt 𝓘(ℂ) x p) hpball
    have hsymm : (extChartAt 𝓘(ℂ) x).symm (extChartAt 𝓘(ℂ) x p) = p :=
      (extChartAt 𝓘(ℂ) x).left_inv hsrc
    rw [hsymm] at hRe'
    have hre_neg : (-F (extChartAt 𝓘(ℂ) x p)).re = -G p := by
      change -(F (extChartAt 𝓘(ℂ) x p)).re = -G p
      rw [hRe']
    rw [hre_neg]
  zero := by
    intro hp0
    exact (hp0not hp0).elim

/-- The near-pole local uniformizer from `exists_near_pole_localUniformizer` as a
`GreenSolutionOn` section. -/
lemma greenSolutionOn_nearPole {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hB₀ : chartDisk p₀ r₀ ⊆ Ω)
    (hne : (GreenFamily Ω p₀ r₀).Nonempty)
    {h₀ : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ h₀ (Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) (r₀ / 2)))
    (hre : ∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) (r₀ / 2),
      w ≠ extChartAt 𝓘(ℂ) p₀ p₀ →
      (h₀ w).re = greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p₀).symm w) +
        Real.log ‖w - extChartAt 𝓘(ℂ) p₀ p₀‖) :
    GreenSolutionOn Ω p₀ (greenFunction Ω p₀ r₀)
      (fun p => localUniformizer (extChartAt 𝓘(ℂ) p₀ p₀) h₀ (extChartAt 𝓘(ℂ) p₀ p))
      (chartDisk p₀ (r₀ / 2)) where
  subset := (chartDisk_mono (by linarith : r₀ / 2 ≤ r₀)).trans hB₀
  holo := by
    refine green_mdifferentiableOn_comp_chart (x := p₀) (R := r₀ / 2) ?_
    show DifferentiableOn ℂ
      (fun w => (w - extChartAt 𝓘(ℂ) p₀ p₀) *
        Complex.exp (-h₀ w))
      (Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) (r₀ / 2))
    refine (differentiableOn_id.sub_const (extChartAt 𝓘(ℂ) p₀ p₀)).mul ?_
    simpa [Function.comp_def] using hdiff.neg.cexp
  norm := by
    intro p hp hpne
    set e₀ := extChartAt 𝓘(ℂ) p₀ with he₀
    have hsrc : p ∈ e₀.source := hp.1
    have hpball : e₀ p ∈ Metric.ball (e₀ p₀) (r₀ / 2) := hp.2
    have hpne' : e₀ p ≠ e₀ p₀ := by
      intro h
      apply hpne
      calc p = e₀.symm (e₀ p) := (e₀.left_inv hsrc).symm
        _ = e₀.symm (e₀ p₀) := by rw [h]
        _ = p₀ := e₀.left_inv (mem_extChartAt_source (I := 𝓘(ℂ)) p₀)
    have hnorm := norm_localUniformizer (Ω := Ω) (p₀ := p₀) (r₀ := r₀) (r := r₀ / 2)
      (hre := hre) hpball hpne'
    have hsymm : e₀.symm (e₀ p) = p := e₀.left_inv hsrc
    rw [hsymm] at hnorm
    exact hnorm
  zero := by
    intro _hp0
    simp [localUniformizer]


/-- Multiplication on the unit circle. -/
def greenSpinMul (u v : Metric.sphere (0 : ℂ) 1) : Metric.sphere (0 : ℂ) 1 := by
  refine ⟨u.1 * v.1, ?_⟩
  have hu : ‖u.1‖ = 1 := by simpa [Metric.mem_sphere] using u.2
  have hv : ‖v.1‖ = 1 := by simpa [Metric.mem_sphere] using v.2
  rw [Metric.mem_sphere, dist_zero_right, norm_mul, hu, hv, mul_one]

/-- The point `1` of the unit circle. -/
def greenSpinOne : Metric.sphere (0 : ℂ) 1 := by
  refine ⟨1, ?_⟩
  simp [Metric.mem_sphere]

@[simp] lemma greenSpinMul_one (u : Metric.sphere (0 : ℂ) 1) :
    greenSpinMul u greenSpinOne = u := by
  apply Subtype.ext
  simp [greenSpinMul, greenSpinOne]

/-- A family of holomorphic local uniformizers on a cover of `Ω` by canonical chart disks,
normalized near the pole. -/
structure GreenUniformizerAtlas {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (Ω : Set X) (p₀ : X) (hp₀ : p₀ ∈ Ω) (G : X → ℝ) (r₀ : ℝ) where
  h0 : ℂ → ℂ
  h0_diff : DifferentiableOn ℂ h0 (Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) (r₀ / 2))
  h0_re : ∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) (r₀ / 2),
    w ≠ extChartAt 𝓘(ℂ) p₀ p₀ →
    (h0 w).re = G ((extChartAt 𝓘(ℂ) p₀).symm w) +
      Real.log ‖w - extChartAt 𝓘(ℂ) p₀ p₀‖
  R : Ω → ℝ
  Rpos : ∀ i, 0 < R i
  closedBall : ∀ i, Metric.closedBall (extChartAt 𝓘(ℂ) i.1 i.1) (R i) ⊆
    (extChartAt 𝓘(ℂ) i.1).target
  disk_subset : ∀ i, chartDisk i.1 (R i) ⊆ Ω
  no_pole : ∀ i, i ≠ ⟨p₀, hp₀⟩ → p₀ ∉ chartDisk i.1 (R i)
  phi : Ω → X → ℂ
  sol : ∀ i, GreenSolutionOn Ω p₀ G (phi i) (chartDisk i.1 (R i))
  p0_phi : ∀ p, phi ⟨p₀, hp₀⟩ p =
    localUniformizer (extChartAt 𝓘(ℂ) p₀ p₀) h0 (extChartAt 𝓘(ℂ) p₀ p)
  R_p0 : R ⟨p₀, hp₀⟩ = r₀ / 2

namespace GreenUniformizerAtlas

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {Ω : Set X} {p₀ : X} {hp₀ : p₀ ∈ Ω} {G : X → ℝ} {r₀ : ℝ}

/-- The chart-disk cover in `Ω`. -/
def diskSet (A : GreenUniformizerAtlas Ω p₀ hp₀ G r₀) (i : Ω) : Set X :=
  chartDisk i.1 (A.R i)

lemma mem_diskSet_center (A : GreenUniformizerAtlas Ω p₀ hp₀ G r₀) (i : Ω) :
    i.1 ∈ A.diskSet i :=
  center_mem_chartDisk (A.Rpos i)

lemma diskSet_open (A : GreenUniformizerAtlas Ω p₀ hp₀ G r₀) (i : Ω) :
    IsOpen (A.diskSet i) :=
  isOpen_chartDisk i.1 (A.R i)

lemma diskSet_preconnected (A : GreenUniformizerAtlas Ω p₀ hp₀ G r₀) (i : Ω) :
    IsPreconnected (A.diskSet i) :=
  isPreconnected_chartDisk (A.Rpos i) (A.closedBall i)

lemma phi_ne_zero (A : GreenUniformizerAtlas Ω p₀ hp₀ G r₀) {i : Ω} {x : X}
    (hx : x ∈ A.diskSet i) (hp0 : x ≠ p₀) : A.phi i x ≠ 0 := by
  have hnorm := (A.sol i).norm x hx hp0
  intro hzero
  rw [hzero, norm_zero] at hnorm
  have : 0 < Real.exp (-G x) := Real.exp_pos _
  linarith

lemma p0_mem_diskSet_imp (A : GreenUniformizerAtlas Ω p₀ hp₀ G r₀) {i : Ω}
    (hi : p₀ ∈ A.diskSet i) : i = ⟨p₀, hp₀⟩ := by
  by_contra hne
  exact (A.no_pole i hne) hi

/-- The unit-circle transition factor between the local uniformizers at `i` and `j` at a
point `p : Ω`. -/
noncomputable def ratioSpin (A : GreenUniformizerAtlas Ω p₀ hp₀ G r₀) (i j : Ω) (p : Ω) :
    Metric.sphere (0 : ℂ) 1 := by
  classical
  by_cases hp0 : p.1 = p₀
  · exact greenSpinOne
  · by_cases hmem : p.1 ∈ A.diskSet i ∧ p.1 ∈ A.diskSet j
    · refine ⟨A.phi i p.1 / A.phi j p.1, ?_⟩
      have hni := (A.sol i).norm p.1 hmem.1 hp0
      have hnj := (A.sol j).norm p.1 hmem.2 hp0
      have : ‖A.phi i p.1 / A.phi j p.1‖ = 1 := by
        rw [norm_div, hni, hnj, div_self (Real.exp_ne_zero _)]
      simpa [Metric.mem_sphere] using this
    · exact greenSpinOne

lemma ratioSpin_self (A : GreenUniformizerAtlas Ω p₀ hp₀ G r₀) (i : Ω) (p : Ω) :
    A.ratioSpin i i p = greenSpinOne := by
  unfold ratioSpin
  split_ifs with hp0 hmem
  · rfl
  · apply Subtype.ext
    have hne : A.phi i p.1 ≠ 0 := by
      have hnorm := (A.sol i).norm p.1 hmem.1 hp0
      intro hzero
      rw [hzero, norm_zero] at hnorm
      have : 0 < Real.exp (-G p.1) := Real.exp_pos _
      linarith
    simp [greenSpinOne, div_self hne]
  · rfl

lemma ratioSpin_mul_self (A : GreenUniformizerAtlas Ω p₀ hp₀ G r₀) (u : Metric.sphere (0 : ℂ) 1) :
    greenSpinMul u greenSpinOne = u := by
  apply Subtype.ext
  simp [greenSpinMul, greenSpinOne]


lemma ratioSpin_apply_of_p0 (A : GreenUniformizerAtlas Ω p₀ hp₀ G r₀) (i j : Ω) {p : Ω}
    (hp0 : p.1 = p₀) : A.ratioSpin i j p = greenSpinOne := by
  unfold ratioSpin
  simp [hp0]

lemma ratioSpin_apply_of_ne_p0 (A : GreenUniformizerAtlas Ω p₀ hp₀ G r₀) (i j : Ω) {p : Ω}
    (hp0 : p.1 ≠ p₀)
    (hmem : p.1 ∈ A.diskSet i ∧ p.1 ∈ A.diskSet j) :
    (A.ratioSpin i j p).1 = A.phi i p.1 / A.phi j p.1 := by
  unfold ratioSpin
  simp [hp0, hmem]

lemma ratioSpin_eventually_const [T2Space X] (A : GreenUniformizerAtlas Ω p₀ hp₀ G r₀)
    (i j : Ω) {p : Ω}
    (hp : p.1 ∈ A.diskSet i ∧ p.1 ∈ A.diskSet j) :
    ∃ U : Set Ω, IsOpen U ∧ p ∈ U ∧
      (∀ q ∈ U, q.1 ∈ A.diskSet i ∧ q.1 ∈ A.diskSet j) ∧
      ∀ q ∈ U, A.ratioSpin i j q = A.ratioSpin i j p := by
  classical
  by_cases hp0 : p.1 = p₀
  · have hi : i = ⟨p₀, hp₀⟩ := A.p0_mem_diskSet_imp (by simpa [hp0] using hp.1)
    have hj : j = ⟨p₀, hp₀⟩ := A.p0_mem_diskSet_imp (by simpa [hp0] using hp.2)
    subst hi
    subst hj
    let U : Set Ω := {q : Ω | q.1 ∈ A.diskSet ⟨p₀, hp₀⟩}
    have hUopen : IsOpen U := (A.diskSet_open ⟨p₀, hp₀⟩).preimage continuous_subtype_val
    have hpU : p ∈ U := by
      have : p.1 ∈ A.diskSet ⟨p₀, hp₀⟩ := by
        simpa [hp0] using A.mem_diskSet_center ⟨p₀, hp₀⟩
      exact this
    refine ⟨U, hUopen, hpU, ?_, ?_⟩
    · intro q hq
      exact ⟨hq, hq⟩
    · intro q _
      rw [A.ratioSpin_self _ q, A.ratioSpin_self _ p]
  · let V : Set X := A.diskSet i ∩ A.diskSet j ∩ {p₀}ᶜ
    have hVopen : IsOpen V :=
      ((A.diskSet_open i).inter (A.diskSet_open j)).inter isOpen_compl_singleton
    have hpV : p.1 ∈ V := ⟨⟨hp.1, hp.2⟩, hp0⟩
    obtain ⟨ρ, hρpos, hclosedρ, hρsub⟩ :=
      exists_radius_disk_subset p.1 V hVopen hpV
    let W : Set X := chartDisk p.1 ρ
    let U : Set Ω := {q : Ω | q.1 ∈ W}
    have hUopen : IsOpen U := (isOpen_chartDisk p.1 ρ).preimage continuous_subtype_val
    have hpU : p ∈ U := center_mem_chartDisk hρpos
    have hWsub : W ⊆ A.diskSet i ∩ A.diskSet j :=
      hρsub.trans (fun x hx => ⟨hx.1.1, hx.1.2⟩)
    have hWp0 : p₀ ∉ W := fun h => (hρsub h).2 rfl
    have hWsol_i : GreenSolutionOn Ω p₀ G (A.phi i) W :=
      (A.sol i).mono (fun x hx => (hWsub hx).1)
    have hWsol_j : GreenSolutionOn Ω p₀ G (A.phi j) W :=
      (A.sol j).mono (fun x hx => (hWsub hx).2)
    obtain ⟨u, hu_norm, hu_eq⟩ :=
      green_ratio_eq_const (isOpen_chartDisk p.1 ρ)
        (isPreconnected_chartDisk hρpos hclosedρ) hWp0
        hWsol_i hWsol_j (z := p.1) (center_mem_chartDisk hρpos)
    have hratio_at : ∀ q ∈ U, A.ratioSpin i j q = A.ratioSpin i j p := by
      intro q hq
      have hqW : q.1 ∈ W := hq
      have hqmem : q.1 ∈ A.diskSet i ∧ q.1 ∈ A.diskSet j := hWsub hqW
      have hqpmem : p.1 ∈ A.diskSet i ∧ p.1 ∈ A.diskSet j := hWsub (center_mem_chartDisk hρpos)
      have hqne : q.1 ≠ p₀ := fun h => hWp0 (h ▸ hqW)
      have hqj : A.phi j q.1 ≠ 0 := by
        have hnorm := (A.sol j).norm q.1 hqmem.2 hqne
        intro hzero
        rw [hzero, norm_zero] at hnorm
        have : 0 < Real.exp (-G q.1) := Real.exp_pos _
        linarith
      have hpj : A.phi j p.1 ≠ 0 := by
        have hnorm := (A.sol j).norm p.1 hqpmem.2 hp0
        intro hzero
        rw [hzero, norm_zero] at hnorm
        have : 0 < Real.exp (-G p.1) := Real.exp_pos _
        linarith
      apply Subtype.ext
      rw [A.ratioSpin_apply_of_ne_p0 i j hqne hqmem,
        A.ratioSpin_apply_of_ne_p0 i j hp0 hqpmem]
      rw [hu_eq q.1 hqW, hu_eq p.1 (center_mem_chartDisk hρpos)]
      field_simp [hqj, hpj]
    refine ⟨U, hUopen, hpU, ?_, hratio_at⟩
    intro q hq
    exact hWsub hq


/-- The base open set of the chart-disk cover in `Ω`. -/
def baseSet (A : GreenUniformizerAtlas Ω p₀ hp₀ G r₀) (i : Ω) : Set Ω :=
  {p : Ω | p.1 ∈ A.diskSet i}

lemma baseSet_open (A : GreenUniformizerAtlas Ω p₀ hp₀ G r₀) (i : Ω) :
    IsOpen (A.baseSet i) :=
  (A.diskSet_open i).preimage continuous_subtype_val

lemma mem_baseSet_iff (A : GreenUniformizerAtlas Ω p₀ hp₀ G r₀) {i : Ω} {p : Ω} :
    p ∈ A.baseSet i ↔ p.1 ∈ A.diskSet i := Iff.rfl

/-- The `S¹`-valued transition map of the chart-disk cover. -/
def coordChange (A : GreenUniformizerAtlas Ω p₀ hp₀ G r₀) (i j : Ω) (p : Ω)
    (u : Metric.sphere (0 : ℂ) 1) : Metric.sphere (0 : ℂ) 1 :=
  greenSpinMul u (A.ratioSpin i j p)

lemma coordChange_self (A : GreenUniformizerAtlas Ω p₀ hp₀ G r₀) (i : Ω) (p : Ω)
    (u : Metric.sphere (0 : ℂ) 1) :
    A.coordChange i i p u = u := by
  simp [coordChange, A.ratioSpin_self i p]

lemma coordChange_comp [T2Space X] (A : GreenUniformizerAtlas Ω p₀ hp₀ G r₀)
    (i j k : Ω) {p : Ω} (hpi : p ∈ A.baseSet i) (hpj : p ∈ A.baseSet j)
    (hpk : p ∈ A.baseSet k) (u : Metric.sphere (0 : ℂ) 1) :
    A.coordChange j k p (A.coordChange i j p u) = A.coordChange i k p u := by
  by_cases hp0 : p.1 = p₀
  · simp [coordChange, A.ratioSpin_apply_of_p0 i j hp0,
      A.ratioSpin_apply_of_p0 j k hp0, A.ratioSpin_apply_of_p0 i k hp0]
  · have hmem_ij : p.1 ∈ A.diskSet i ∧ p.1 ∈ A.diskSet j := ⟨hpi, hpj⟩
    have hmem_jk : p.1 ∈ A.diskSet j ∧ p.1 ∈ A.diskSet k := ⟨hpj, hpk⟩
    have hmem_ik : p.1 ∈ A.diskSet i ∧ p.1 ∈ A.diskSet k := ⟨hpi, hpk⟩
    have hne_j : A.phi j p.1 ≠ 0 := by
      have hnorm := (A.sol j).norm p.1 hpj hp0
      intro hzero
      rw [hzero, norm_zero] at hnorm
      have : 0 < Real.exp (-G p.1) := Real.exp_pos _
      linarith
    apply Subtype.ext
    change (u.1 * (A.ratioSpin i j p).1) * (A.ratioSpin j k p).1 =
      u.1 * (A.ratioSpin i k p).1
    rw [A.ratioSpin_apply_of_ne_p0 i j hp0 hmem_ij,
      A.ratioSpin_apply_of_ne_p0 j k hp0 hmem_jk,
      A.ratioSpin_apply_of_ne_p0 i k hp0 hmem_ik]
    field_simp [hne_j]

lemma continuousOn_coordChange [T2Space X]
    [TopologicalSpace (Metric.sphere (0 : ℂ) 1)]
    [DiscreteTopology (Metric.sphere (0 : ℂ) 1)]
    (A : GreenUniformizerAtlas Ω p₀ hp₀ G r₀) (i j : Ω) :
    ContinuousOn (fun x : Ω × Metric.sphere (0 : ℂ) 1 =>
      A.coordChange i j x.1 x.2) ((A.baseSet i ∩ A.baseSet j) ×ˢ Set.univ) := by
  classical
  let S : Set (Ω × Metric.sphere (0 : ℂ) 1) := (A.baseSet i ∩ A.baseSet j) ×ˢ Set.univ
  let f : Ω × Metric.sphere (0 : ℂ) 1 → Metric.sphere (0 : ℂ) 1 :=
    fun x => A.coordChange i j x.1 x.2
  rw [continuousOn_iff_continuous_domRestrict]
  have hloc : IsLocallyConstant (S.domRestrict f) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    have hxmem : x.1.1 ∈ A.baseSet i ∩ A.baseSet j := x.2.1
    have hp : x.1.1.1 ∈ A.diskSet i ∧ x.1.1.1 ∈ A.diskSet j :=
      ⟨hxmem.1, hxmem.2⟩
    obtain ⟨U, hUopen, hpxU, hUsub, hUconst⟩ :=
      A.ratioSpin_eventually_const i j (p := x.1.1) hp
    let W : Set (Ω × Metric.sphere (0 : ℂ) 1) :=
      U ×ˢ ({x.1.2} : Set (Metric.sphere (0 : ℂ) 1))
    let V : Set (S : Type _) := Subtype.val ⁻¹' W
    have hWopen : IsOpen W := hUopen.prod (isOpen_discrete _)
    have hVopen : IsOpen V := hWopen.preimage continuous_subtype_val
    have hxV : x ∈ V := ⟨hpxU, rfl⟩
    refine ⟨V, hVopen, hxV, ?_⟩
    intro y hy
    have hyU : y.1.1 ∈ U := hy.1
    have hyu : y.1.2 = x.1.2 := hy.2
    have hconst := hUconst y.1.1 hyU
    have hfy : (S.domRestrict f) y = A.coordChange i j y.1.1 y.1.2 := rfl
    have hfx : (S.domRestrict f) x = A.coordChange i j x.1.1 x.1.2 := rfl
    rw [hfy, hfx]
    unfold coordChange
    rw [hyu, hconst]
  exact hloc.continuous

end GreenUniformizerAtlas


/-- Build the atlas of local uniformizers from the near-pole local uniformizer and the local
holomorphic lifts at every point away from the pole. -/
lemma exists_greenUniformizerAtlas {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hB₀ : chartDisk p₀ r₀ ⊆ Ω)
    (hne : (GreenFamily Ω p₀ r₀).Nonempty) (hp₀ : p₀ ∈ Ω) :
    Nonempty (GreenUniformizerAtlas Ω p₀ hp₀ (greenFunction Ω p₀ r₀) r₀) := by
  classical
  obtain ⟨h₀, hdiff₀, hre₀, _hnorm₀⟩ :=
    exists_near_pole_localUniformizer (Ω := Ω) hΩ hr₀ hclosed₀ hB₀ hne
  let i0 : Ω := ⟨p₀, hp₀⟩
  have hEx : ∀ i : Ω, i.1 ≠ p₀ →
      ∃ P : ℝ × (ℂ → ℂ),
        0 < P.1 ∧
        Metric.closedBall (extChartAt 𝓘(ℂ) i.1 i.1) P.1 ⊆ (extChartAt 𝓘(ℂ) i.1).target ∧
        chartDisk i.1 P.1 ⊆ Ω ∧
        p₀ ∉ chartDisk i.1 P.1 ∧
        DifferentiableOn ℂ P.2 (Metric.ball (extChartAt 𝓘(ℂ) i.1 i.1) P.1) ∧
        (∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) i.1 i.1) P.1,
          (P.2 w).re = greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) i.1).symm w)) := by
    intro i hi
    obtain ⟨R, hR, hclosed, hsub, F, hF, hRe⟩ :=
      exists_local_holomorphic_lift (Ω := Ω) (p₀ := p₀) (r₀ := r₀)
        hΩ hr₀ hclosed₀ hne (p := i.1) ⟨i.2, by simpa using hi⟩
    exact ⟨(R, F), hR, hclosed, (fun x hx => (hsub hx).1),
      (fun hx => (hsub hx).2 rfl), hF, hRe⟩
  let R : Ω → ℝ := fun i =>
    if h : i.1 = p₀ then r₀ / 2 else (Classical.choose (hEx i h)).1
  let L : Ω → ℂ → ℂ := fun i =>
    if h : i.1 = p₀ then
      (fun w => localUniformizer (extChartAt 𝓘(ℂ) p₀ p₀) h₀ w)
    else (Classical.choose (hEx i h)).2
  let φ : Ω → X → ℂ := fun i p =>
    if h : i.1 = p₀ then L i (extChartAt 𝓘(ℂ) p₀ p)
    else Complex.exp (-(L i (extChartAt 𝓘(ℂ) i.1 p)))
  refine ⟨h₀, hdiff₀, hre₀, R, ?_, ?_, ?_, ?_, φ, ?_, ?_, ?_⟩
  · intro i
    dsimp only [R]
    split_ifs with h
    · linarith
    · exact (Classical.choose_spec (hEx i h)).1
  · intro i
    dsimp only [R]
    split_ifs with h
    · rw [h]
      exact (Metric.closedBall_subset_closedBall (by linarith : r₀ / 2 ≤ r₀)).trans hclosed₀
    · exact (Classical.choose_spec (hEx i h)).2.1
  · intro i
    dsimp only [R]
    split_ifs with h
    · rw [h]
      exact (chartDisk_mono (by linarith : r₀ / 2 ≤ r₀)).trans hB₀
    · exact (Classical.choose_spec (hEx i h)).2.2.1
  · intro i hi hmem
    dsimp only [R] at hmem
    split_ifs at hmem with h
    · exact hi (Subtype.ext h)
    · exact (Classical.choose_spec (hEx i h)).2.2.2.1 hmem
  · intro i
    by_cases h : i.1 = p₀
    · have hi : i = i0 := Subtype.ext h
      subst i
      have hphi0 : φ i0 = fun p =>
          localUniformizer (extChartAt 𝓘(ℂ) p₀ p₀) h₀ (extChartAt 𝓘(ℂ) p₀ p) := by
        funext p
        simp [φ, L, i0]
      have hR0 : R i0 = r₀ / 2 := by simp [R, i0]
      rw [hphi0, hR0]
      exact greenSolutionOn_nearPole (Ω := Ω) (p₀ := p₀) (r₀ := r₀)
        hΩ hr₀ hclosed₀ hB₀ hne hdiff₀ hre₀
    · let P := Classical.choose (hEx i h)
      have hspec := Classical.choose_spec (hEx i h)
      have hR : R i = P.1 := by
        dsimp only [R, P]
        rw [dif_neg h]
      have hL : L i = P.2 := by
        dsimp only [L, P]
        rw [dif_neg h]
      have hphi : φ i = fun p => Complex.exp (-P.2 (extChartAt 𝓘(ℂ) i.1 p)) := by
        funext p
        simp only [φ, dif_neg h]
        rw [hL]
      rw [hphi, hR]
      exact greenSolutionOn_exp_neg_chartLift (Ω := Ω) (p₀ := p₀) (x := i.1)
        (G := greenFunction Ω p₀ r₀) (R := P.1) (F := P.2)
        (hsub := hspec.2.2.1) (hp0not := hspec.2.2.2.1)
        (hF := hspec.2.2.2.2.1) (hRe := hspec.2.2.2.2.2)
  · intro p
    simp [φ, L, i0]
  · simp [R, i0]


/-- A continuous global choice of local uniformizers gives a global uniformizer, using the
locally constant `S¹`-valued Čech cocycle splitting theorem on the simply connected domain
`Ω` and the lifting theorem for covering spaces. -/
lemma GreenUniformizerAtlas.exists_globalPhi {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} {p₀ : X} {hp₀ : p₀ ∈ Ω}
    {G : X → ℝ} {r₀ : ℝ} [SimplyConnectedSpace Ω]
    (hΩ : IsOpen Ω) (A : GreenUniformizerAtlas Ω p₀ hp₀ G r₀) :
    ∃ Φ : X → ℂ,
      GreenSolutionOn Ω p₀ G Φ Ω ∧
      (∀ i : Ω, ∃ u : Metric.sphere (0 : ℂ) 1,
        ∀ p ∈ A.diskSet i, Φ p = u.1 * A.phi i p) ∧
      (∀ p ∈ A.diskSet ⟨p₀, hp₀⟩,
        Φ p = localUniformizer (extChartAt 𝓘(ℂ) p₀ p₀) A.h0 (extChartAt 𝓘(ℂ) p₀ p)) := by
  classical
  let S1 := Metric.sphere (0 : ℂ) 1
  haveI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  haveI : LocallyPathConnectedSpace Ω := hΩ.locallyPathConnectedSpace
  let a0 : Ω := ⟨p₀, hp₀⟩
  -- The chart disks cover `Ω`.
  have hbase_cover : (⋃ i : Ω, A.baseSet i) = Set.univ := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨p, A.mem_diskSet_center p⟩
  -- The unit-circle transition ratios form a locally constant Čech 1-cocycle.
  let cocycle : LocallyConstantCocycle (fun i : Ω => A.baseSet i) S1 :=
  { c := fun i j p => A.ratioSpin i j p
    isLocallyConstant := by
      intro i j
      rw [IsLocallyConstant.iff_exists_open]
      intro p
      have hp : p.1.1 ∈ A.diskSet i ∧ p.1.1 ∈ A.diskSet j := by
        have hp' : p.1 ∈ A.baseSet i ∩ A.baseSet j := p.2
        exact ⟨hp'.1, hp'.2⟩
      obtain ⟨U, hUopen, hpU, _hUsub, hUconst⟩ :=
        A.ratioSpin_eventually_const i j (p := p.1) hp
      refine ⟨{q | q.1 ∈ U}, hUopen.preimage continuous_subtype_val, hpU, ?_⟩
      intro q hq
      exact hUconst q.1 hq
    cocycle := by
      intro i j k p hi hj hk
      by_cases hp0 : p.1 = p₀
      · have hgreen : greenSpinOne = (1 : S1) := by
          apply Subtype.ext
          rfl
        rw [A.ratioSpin_apply_of_p0 i j hp0, A.ratioSpin_apply_of_p0 j k hp0,
          A.ratioSpin_apply_of_p0 i k hp0, hgreen]
        rw [one_mul]
      · have hmem_ij : p.1 ∈ A.diskSet i ∧ p.1 ∈ A.diskSet j := ⟨hi, hj⟩
        have hmem_jk : p.1 ∈ A.diskSet j ∧ p.1 ∈ A.diskSet k := ⟨hj, hk⟩
        have hmem_ik : p.1 ∈ A.diskSet i ∧ p.1 ∈ A.diskSet k := ⟨hi, hk⟩
        have hne_j : A.phi j p.1 ≠ 0 := by
          have hnorm := (A.sol j).norm p.1 hj hp0
          intro hzero
          rw [hzero, norm_zero] at hnorm
          have : 0 < Real.exp (-G p.1) := Real.exp_pos _
          linarith
        have hne_k : A.phi k p.1 ≠ 0 := by
          have hnorm := (A.sol k).norm p.1 hk hp0
          intro hzero
          rw [hzero, norm_zero] at hnorm
          have : 0 < Real.exp (-G p.1) := Real.exp_pos _
          linarith
        apply Subtype.ext
        change (A.ratioSpin i j p).1 * (A.ratioSpin j k p).1 = (A.ratioSpin i k p).1
        rw [A.ratioSpin_apply_of_ne_p0 i j hp0 hmem_ij,
          A.ratioSpin_apply_of_ne_p0 j k hp0 hmem_jk,
          A.ratioSpin_apply_of_ne_p0 i k hp0 hmem_ik]
        field_simp [hne_j, hne_k] }
  obtain ⟨a, ha_lc, hsplit⟩ :=
    LocallyConstantCocycle.exists_splitting A.baseSet_open hbase_cover cocycle
  -- Normalize the splitting so that its value at the pole index is `1`.
  let K : S1 := (a a0 ⟨a0, A.mem_diskSet_center a0⟩)⁻¹
  let aa : ∀ i, ↥(A.baseSet i) → S1 := fun i x => K * a i x
  have haa_lc : ∀ i, IsLocallyConstant (aa i) := by
    intro i
    exact (ha_lc i).comp (fun y : S1 => K * y)
  have haa_split : ∀ i j (x : Ω) (hi : x ∈ A.baseSet i) (hj : x ∈ A.baseSet j),
      A.ratioSpin i j x = (aa i ⟨x, hi⟩)⁻¹ * aa j ⟨x, hj⟩ := by
    intro i j x hi hj
    calc A.ratioSpin i j x = (a i ⟨x, hi⟩)⁻¹ * a j ⟨x, hj⟩ := hsplit i j x hi hj
      _ = (aa i ⟨x, hi⟩)⁻¹ * aa j ⟨x, hj⟩ := by
            simp only [aa, mul_inv_rev]
            rw [mul_assoc, inv_mul_cancel_left]
  have haa_a0_center : aa a0 ⟨a0, A.mem_diskSet_center a0⟩ = 1 := by
    change K * a a0 ⟨a0, A.mem_diskSet_center a0⟩ = 1
    dsimp only [K]
    exact inv_mul_cancel _
  have hbase_preconn : ∀ i : Ω, IsPreconnected (A.baseSet i) := by
    intro i
    exact (A.diskSet_preconnected i).preimage_of_isOpenMap Subtype.val_injective
      hΩ.isOpenMap_subtype_val (fun x hx => ⟨⟨x, A.disk_subset i hx⟩, rfl⟩)
  -- The normalized splitting is constant on each chart disk, since it is locally constant
  -- there and the chart disk is preconnected.
  let ci : Ω → S1 := fun i => aa i ⟨i, A.mem_diskSet_center i⟩
  have haa_const : ∀ i (x : ↥(A.baseSet i)), aa i x = ci i := by
    intro i x
    haveI : PreconnectedSpace ↥(A.baseSet i) :=
      isPreconnected_iff_preconnectedSpace.mp (hbase_preconn i)
    exact (haa_lc i).apply_eq_of_preconnectedSpace x ⟨i, A.mem_diskSet_center i⟩
  -- The constant coefficients glue the local uniformizers on overlaps.
  have hglue : ∀ (i j : Ω) (x : X), x ∈ A.diskSet i → x ∈ A.diskSet j →
      (ci i).1 * A.phi i x = (ci j).1 * A.phi j x := by
    intro i j x hxi hxj
    have hxΩ : x ∈ Ω := A.disk_subset i hxi
    let q : Ω := ⟨x, hxΩ⟩
    have hq_i : q ∈ A.baseSet i := hxi
    have hq_j : q ∈ A.baseSet j := hxj
    have hratio : A.ratioSpin i j q = (ci i)⁻¹ * ci j := by
      rw [haa_split i j q hq_i hq_j]
      rw [haa_const i ⟨q, hq_i⟩, haa_const j ⟨q, hq_j⟩]
    by_cases hx0 : x = p₀
    · subst x
      have hi : i = a0 := A.p0_mem_diskSet_imp hxi
      have hj : j = a0 := A.p0_mem_diskSet_imp hxj
      subst i
      subst j
      rfl
    · have hmem : x ∈ A.diskSet i ∧ x ∈ A.diskSet j := ⟨hxi, hxj⟩
      have hval : (A.ratioSpin i j q).1 = A.phi i x / A.phi j x :=
        A.ratioSpin_apply_of_ne_p0 i j (p := q) hx0 hmem
      have hneq : A.phi j x ≠ 0 := A.phi_ne_zero hxj hx0
      have hci_ne : (ci i).1 ≠ 0 := by
        have hn : ‖(ci i).1‖ = 1 := by
          simpa [Metric.mem_sphere, dist_zero_right] using (ci i).2
        intro h
        rw [h, norm_zero] at hn
        norm_num at hn
      have h1 : (ci i).1⁻¹ * (ci j).1 = A.phi i x / A.phi j x := by
        have h0 : ((ci i)⁻¹ * ci j).1 = A.phi i x / A.phi j x := by
          rw [← congrArg Subtype.val hratio]
          exact hval
        exact h0
      have hphi : A.phi i x = (ci i).1⁻¹ * (ci j).1 * A.phi j x := by
        rw [h1]
        field_simp [hneq]
      calc (ci i).1 * A.phi i x
          = (ci i).1 * ((ci i).1⁻¹ * (ci j).1 * A.phi j x) := by rw [hphi]
        _ = (ci j).1 * A.phi j x := by field_simp [hci_ne]
  let Φ : X → ℂ := fun x =>
    if hx : x ∈ Ω then (ci ⟨x, hx⟩).1 * A.phi ⟨x, hx⟩ x else 0
  have hloc_rep : ∀ (i : Ω) (p : X), p ∈ A.diskSet i →
      Φ p = (ci i).1 * A.phi i p := by
    intro i p hp
    have hpΩ : p ∈ Ω := A.disk_subset i hp
    unfold Φ
    rw [dif_pos hpΩ]
    exact (hglue i ⟨p, hpΩ⟩ p hp (A.mem_diskSet_center ⟨p, hpΩ⟩)).symm
  have hnear : ∀ p ∈ A.diskSet a0,
      Φ p = localUniformizer (extChartAt 𝓘(ℂ) p₀ p₀) A.h0 (extChartAt 𝓘(ℂ) p₀ p) := by
    intro p hp
    have h := hloc_rep a0 p hp
    have hci0 : ci a0 = 1 := haa_a0_center
    rw [h, hci0]
    simpa [a0] using A.p0_phi p
  refine ⟨Φ, ?_, ?_, hnear⟩
  · refine ⟨(fun _ hx => hx), ?_, ?_, ?_⟩
    · refine mdifferentiableOn_of_locally_mdifferentiableOn ?_
      intro x hx
      let i : Ω := ⟨x, hx⟩
      refine ⟨A.diskSet i, A.diskSet_open i, A.mem_diskSet_center i, ?_⟩
      have hsol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ)
          (fun y => (ci i).1 * A.phi i y) (Ω ∩ A.diskSet i) := by
        have hmono : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (A.phi i) (Ω ∩ A.diskSet i) :=
          (A.sol i).holo.mono (fun y hy => hy.2)
        have hc := hmono.const_smul ((ci i).1)
        refine hc.congr ?_
        intro y _hy
        simp [Pi.smul_apply, smul_eq_mul]
      refine hsol.congr ?_
      intro y hy
      exact hloc_rep i y hy.2
    · intro x hxΩ hxne
      let i : Ω := ⟨x, hxΩ⟩
      have h := hloc_rep i x (A.mem_diskSet_center i)
      rw [h]
      have hc : ‖(ci i).1‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using (ci i).2
      have hphi := (A.sol i).norm x (A.mem_diskSet_center i) hxne
      rw [norm_mul, hc, one_mul, hphi]
    · intro _hp0
      have hmem : p₀ ∈ A.diskSet a0 := by simpa [a0] using A.mem_diskSet_center a0
      rw [hnear p₀ hmem]
      simp [localUniformizer]
  · intro i
    exact ⟨ci i, fun p hp => hloc_rep i p hp⟩

/-- Derivative of the local uniformizer `w ↦ (w - c) exp(-h w)` at `c`. -/
lemma localUniformizer_hasDerivAt {h : ℂ → ℂ} {c : ℂ} (hh : DifferentiableAt ℂ h c) :
    HasDerivAt (fun w => localUniformizer c h w) (Complex.exp (-h c)) c := by
  have h1 : HasDerivAt (fun w : ℂ => w - c) 1 c := by
    simpa using (hasDerivAt_id c).sub_const c
  have h2 : HasDerivAt (fun w : ℂ => Complex.exp (-h w))
      (Complex.exp (-h c) * (-deriv h c)) c := by
    have hh' : HasDerivAt h (deriv h c) c := hh.hasDerivAt
    have hneg : HasDerivAt (fun w : ℂ => -h w) (-deriv h c) c := hh'.neg
    have hexp := (Complex.hasDerivAt_exp (-h c)).comp c hneg
    simpa [Function.comp_def] using hexp
  have hmul := h1.mul h2
  change HasDerivAt (fun w : ℂ => (w - c) * Complex.exp (-h w))
    (Complex.exp (-h c)) c
  convert hmul using 1
  ring

/-- **Unconditional global uniformizer from simple connectivity.** -/
theorem exists_global_uniformizer {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    {p₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hB₀ : chartDisk p₀ r₀ ⊆ Ω)
    (hne : (GreenFamily Ω p₀ r₀).Nonempty) [SimplyConnectedSpace Ω] :
    ∃ Φ : X → ℂ,
      GreenSolutionOn Ω p₀ (greenFunction Ω p₀ r₀) Φ Ω ∧
      (∃ h₀ : ℂ → ℂ,
        DifferentiableOn ℂ h₀ (Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) (r₀ / 2)) ∧
        (∀ w ∈ Metric.ball (extChartAt 𝓘(ℂ) p₀ p₀) (r₀ / 2),
          w ≠ extChartAt 𝓘(ℂ) p₀ p₀ →
          (h₀ w).re = greenFunction Ω p₀ r₀ ((extChartAt 𝓘(ℂ) p₀).symm w) +
            Real.log ‖w - extChartAt 𝓘(ℂ) p₀ p₀‖) ∧
        (∀ p ∈ chartDisk p₀ (r₀ / 2),
          Φ p = localUniformizer (extChartAt 𝓘(ℂ) p₀ p₀) h₀ (extChartAt 𝓘(ℂ) p₀ p)) ∧
        deriv (fun w => Φ ((extChartAt 𝓘(ℂ) p₀).symm w))
          (extChartAt 𝓘(ℂ) p₀ p₀) = Complex.exp (-h₀ (extChartAt 𝓘(ℂ) p₀ p₀))) := by
  classical
  have hp₀ : p₀ ∈ Ω := hB₀ (center_mem_chartDisk hr₀)
  obtain ⟨A⟩ := exists_greenUniformizerAtlas (Ω := Ω) hΩ hr₀ hclosed₀ hB₀ hne hp₀
  obtain ⟨Φ, hsol, _hloc, hnear⟩ := A.exists_globalPhi hΩ
  refine ⟨Φ, hsol, A.h0, A.h0_diff, A.h0_re, ?_, ?_⟩
  · intro p hp
    have hp' : p ∈ A.diskSet ⟨p₀, hp₀⟩ := by
      simpa [GreenUniformizerAtlas.diskSet, A.R_p0] using hp
    exact hnear p hp'
  · set e0 := extChartAt 𝓘(ℂ) p₀ with he0
    set c0 := e0 p₀ with hc0
    have hRpos : 0 < A.R ⟨p₀, hp₀⟩ := A.Rpos _
    have hclosed : Metric.closedBall c0 (A.R ⟨p₀, hp₀⟩) ⊆ e0.target := by
      simpa [e0, c0] using A.closedBall ⟨p₀, hp₀⟩
    have hev : (fun w => Φ (e0.symm w)) =ᶠ[𝓝 c0]
        (fun w => localUniformizer c0 A.h0 w) := by
      filter_upwards [Metric.ball_mem_nhds c0 hRpos] with w hw
      have hwball : w ∈ Metric.ball c0 (A.R ⟨p₀, hp₀⟩) := hw
      have hmem : e0.symm w ∈ A.diskSet ⟨p₀, hp₀⟩ :=
        extChartAt_symm_mem_chartDisk hclosed hwball
      have h1 := hnear (e0.symm w) hmem
      rw [h1]
      have hleft : e0 (e0.symm w) = w :=
        e0.right_inv (hclosed (Metric.ball_subset_closedBall hwball))
      rw [hleft]
    have hdiffAt : DifferentiableAt ℂ A.h0 c0 := by
      have hball_c : c0 ∈ Metric.ball c0 (r₀ / 2) := by
        rw [Metric.mem_ball, dist_self]
        linarith
      exact A.h0_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hball_c)
    have hderiv : HasDerivAt (fun w => localUniformizer c0 A.h0 w)
        (Complex.exp (-A.h0 c0)) c0 :=
      localUniformizer_hasDerivAt hdiffAt
    have hd : HasDerivAt (fun w => Φ (e0.symm w)) (Complex.exp (-A.h0 c0)) c0 :=
      hderiv.congr_of_eventuallyEq hev
    simpa [e0, c0] using hd.deriv


/-- **Properness from boundary modulus.**  A holomorphic map `Φ` on a relatively compact
domain `Ω`, mapping into the unit disk and satisfying `‖Φ p‖ → 1` at every frontier point, is
proper as a map `Ω → 𝔻`. -/
theorem isProperMap_uniformizer_of_boundary {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    (hΩcompact : IsCompact (closure Ω))
    (Φ : X → ℂ) (hΦ_holo : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ Ω)
    (hΦ_ball : ∀ p ∈ Ω, Φ p ∈ Metric.ball (0 : ℂ) 1)
    (hbd : ∀ ζ ∈ frontier Ω, Tendsto (fun p => ‖Φ p‖) (𝓝[Ω] ζ) (𝓝 1)) :
    IsProperMap (fun p : Ω =>
      (⟨Φ p.1, hΦ_ball p.1 p.2⟩ : Metric.ball (0 : ℂ) 1)) := by
  classical
  let β := Metric.ball (0 : ℂ) 1
  let F : Ω → β := fun p => ⟨Φ p.1, hΦ_ball p.1 p.2⟩
  have hFcont : Continuous F := by
    have hcont : Continuous (fun p : Ω => Φ p.1) :=
      hΦ_holo.continuousOn.comp_continuous continuous_subtype_val (fun x => x.2)
    exact hcont.subtype_mk (fun p => hΦ_ball p.1 p.2)
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hFcont, ?_⟩
  intro K hK
  obtain ⟨ρ, hρ1, hKρ⟩ : ∃ ρ : ℝ, ρ < 1 ∧ ∀ k ∈ K, ‖(k : ℂ)‖ ≤ ρ := by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · refine ⟨0, by norm_num, ?_⟩
      intro k hk
      simp [hKe] at hk
    · obtain ⟨k0, hk0K, hmax⟩ :=
        hK.exists_isMaxOn hKne (continuous_norm.comp continuous_subtype_val).continuousOn
      refine ⟨‖(k0 : ℂ)‖, ?_, fun k hk => hmax hk⟩
      have hk0 : ‖(k0 : ℂ)‖ < 1 := by
        have hmem : (k0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := k0.2
        rw [Metric.mem_ball, dist_zero_right] at hmem
        exact hmem
      exact hk0
  have hUexists : ∀ ζ : frontier Ω, ∃ U : Set X, IsOpen U ∧ ζ.1 ∈ U ∧
      ∀ p ∈ U ∩ Ω, ρ < ‖Φ p‖ := by
    intro ζ
    have ht := hbd ζ.1 ζ.2
    have hε : 0 < 1 - ρ := by linarith
    have hev : ∀ᶠ p in 𝓝[Ω] ζ.1, ρ < ‖Φ p‖ := by
      have hball := ht.eventually (Metric.ball_mem_nhds (1 : ℝ) hε)
      filter_upwards [hball] with p hp
      have hp' : |‖Φ p‖ - 1| < 1 - ρ := by
        simpa [Metric.mem_ball, Real.dist_eq] using hp
      have hlow : -(1 - ρ) < ‖Φ p‖ - 1 := (abs_lt.mp hp').1
      linarith
    rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev with ⟨W, hW, hWsub⟩
    rcases mem_nhds_iff.mp hW with ⟨U, hUW, hUopen, hζU⟩
    refine ⟨U, hUopen, hζU, ?_⟩
    intro p hp
    exact hWsub ⟨hUW hp.1, hp.2⟩
  let Ufun : frontier Ω → Set X := fun ζ => Classical.choose (hUexists ζ)
  have hUprop : ∀ ζ : frontier Ω, IsOpen (Ufun ζ) ∧ ζ.1 ∈ Ufun ζ ∧
      ∀ p ∈ Ufun ζ ∩ Ω, ρ < ‖Φ p‖ := fun ζ => Classical.choose_spec (hUexists ζ)
  have hfront_compact : IsCompact (frontier Ω) :=
    hΩcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hcover : frontier Ω ⊆ ⋃ ζ : frontier Ω, Ufun ζ := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (hUprop ⟨x, hx⟩).2.1⟩
  obtain ⟨t, ht⟩ := hfront_compact.elim_finite_subcover Ufun
    (fun ζ => (hUprop ζ).1) hcover
  let V : Set X := ⋃ ζ ∈ t, Ufun ζ
  have hVopen : IsOpen V := isOpen_biUnion fun ζ _ => (hUprop ζ).1
  have hfrontV : frontier Ω ⊆ V := by
    intro x hx
    have := ht hx
    simpa [V] using this
  have hVρ : ∀ p ∈ V ∩ Ω, ρ < ‖Φ p‖ := by
    intro p hp
    rcases Set.mem_iUnion₂.mp hp.1 with ⟨ζ, _hζt, hpU⟩
    exact (hUprop ζ).2.2 p ⟨hpU, hp.2⟩
  let C : Set Ω := {p : Ω | p.1 ∈ closure Ω \ V}
  have hCcompact : IsCompact C := by
    rw [Subtype.isCompact_iff]
    have himg : Subtype.val '' C = closure Ω \ V := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact hp
      · intro hx
        have hxcl : x ∈ closure Ω := hx.1
        have hxV : x ∉ V := hx.2
        have hxΩ : x ∈ Ω := by
          have hmem : x ∈ Ω ∪ frontier Ω := by
            rwa [closure_eq_self_union_frontier] at hxcl
          rcases hmem with hxΩ | hxf
          · exact hxΩ
          · exact (hxV (hfrontV hxf)).elim
        exact ⟨⟨x, hxΩ⟩, hx, rfl⟩
    rw [himg]
    exact hΩcompact.of_isClosed_subset (isClosed_closure.sdiff hVopen)
      (fun x hx => hx.1)
  have hSclosed : IsClosed (F ⁻¹' K) := hK.isClosed.preimage hFcont
  have hSC : F ⁻¹' K ⊆ C := by
    intro p hpF
    have hpK : F p ∈ K := hpF
    have hnorm : ‖Φ p.1‖ ≤ ρ := hKρ (F p) hpK
    refine ⟨subset_closure p.2, ?_⟩
    intro hpV
    have : ρ < ‖Φ p.1‖ := hVρ p.1 ⟨hpV, p.2⟩
    linarith
  exact hCcompact.of_isClosed_subset hSclosed hSC


/-- For the self-model on `ℂ`, extended charts agree with charts as partial equivalences. -/
lemma extChartAt_eq_chartAt_toPartialEquiv {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (x : X) : extChartAt 𝓘(ℂ) x = (chartAt ℂ x).toPartialEquiv := by
  apply PartialEquiv.ext
  · intro y
    rw [extChartAt_coe]
    simp [modelWithCornersSelf_coe]
  · intro z
    rw [extChartAt_coe_symm]
    simp [modelWithCornersSelf_coe_symm]
  · exact extChartAt_source (I := 𝓘(ℂ)) x

/-- The chart image of a canonical disk is the corresponding ball. -/
lemma image_extChartAt_chartDisk_eq {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {x : X} {R : ℝ}
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) x x) R ⊆ (extChartAt 𝓘(ℂ) x).target) :
    extChartAt 𝓘(ℂ) x '' chartDisk x R = Metric.ball (extChartAt 𝓘(ℂ) x x) R := by
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp.2
  · intro hw
    refine ⟨(extChartAt 𝓘(ℂ) x).symm w, ?_, ?_⟩
    · exact extChartAt_symm_mem_chartDisk hclosed hw
    · exact (extChartAt 𝓘(ℂ) x).right_inv
        (hclosed (Metric.ball_subset_closedBall hw))

/-- A holomorphic function on a canonical chart disk is differentiable in the chart
coordinates on the corresponding ball. -/
lemma differentiableOn_chart_of_mdifferentiableOn {X : Type*} [TopologicalSpace X]
    [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {x : X} {R : ℝ}
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) x x) R ⊆ (extChartAt 𝓘(ℂ) x).target)
    {f : X → ℂ} (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (chartDisk x R)) :
    DifferentiableOn ℂ (fun w => f ((extChartAt 𝓘(ℂ) x).symm w))
      (Metric.ball (extChartAt 𝓘(ℂ) x x) R) := by
  have h := (mdifferentiableOn_iff_of_subset_source' (y := (0 : ℂ))
    (chartDisk_subset_source x R) (fun p _ => by simp [chartAt_self_eq])).mp hf
  have himg := image_extChartAt_chartDisk_eq hclosed
  rw [himg] at h
  refine h.congr ?_
  intro w _hw
  rw [Function.comp_apply, Function.comp_apply, extChartAt_model_space_eq_id]
  rfl


/-- Identity theorem for holomorphic functions on a preconnected open subset of a Riemann
surface: a holomorphic function constant on a nonempty open subset is constant on the whole
domain. -/
lemma holo_eqOn_of_preconnected_of_nonempty_open_eq {X : Type*} [TopologicalSpace X]
    [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩopen : IsOpen Ω)
    (hΩconn : IsPreconnected Ω) {Φ : X → ℂ}
    (hΦ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ Ω)
    {V : Set X} (hVopen : IsOpen V) (hVnonempty : V.Nonempty) (hVsub : V ⊆ Ω) {c : ℂ}
    (hVc : ∀ x ∈ V, Φ x = c) : ∀ x ∈ Ω, Φ x = c := by
  classical
  let C : Set X := {x ∈ Ω | Φ x = c}
  have hVsubC : V ⊆ C := fun x hx => ⟨hVsub hx, hVc x hx⟩
  let U : Set X := interior C
  have hUopen : IsOpen U := isOpen_interior
  have hUsubC : U ⊆ C := interior_subset
  have hUne : (Ω ∩ U).Nonempty :=
    hVnonempty.mono (fun x hx => ⟨hVsub hx, interior_maximal hVsubC hVopen hx⟩)
  have hUclosedΩ : closure U ∩ Ω ⊆ U := by
    intro x hxcl
    have hxΩ : x ∈ Ω := hxcl.2
    have hxclU : x ∈ closure U := hxcl.1
    obtain ⟨R, hRpos, hclosed, hRsub⟩ :=
      exists_radius_disk_subset x Ω hΩopen hxΩ
    let D : Set X := chartDisk x R
    have hDopen : IsOpen D := isOpen_chartDisk x R
    have hDconn : IsPreconnected D := isPreconnected_chartDisk hRpos hclosed
    obtain ⟨z, hzD, hzU⟩ :=
      mem_closure_iff.mp hxclU D hDopen (center_mem_chartDisk hRpos)
    have hDsubΩ : D ⊆ Ω := hRsub
    have hdiff := differentiableOn_chart_of_mdifferentiableOn hclosed
      (hΦ.mono hDsubΩ)
    have hana : AnalyticOnNhd ℂ
        (fun w => Φ ((extChartAt 𝓘(ℂ) x).symm w))
        (Metric.ball (extChartAt 𝓘(ℂ) x x) R) :=
      hdiff.analyticOnNhd Metric.isOpen_ball
    have hsrc_sub : U ∩ D ⊆ (chartAt ℂ x).source := by
      intro y hy
      have hyD : y ∈ D := hy.2
      have : y ∈ (extChartAt 𝓘(ℂ) x).source := hyD.1
      rwa [extChartAt_eq_chartAt_toPartialEquiv] at this
    have hImgOpen : IsOpen (extChartAt 𝓘(ℂ) x '' (U ∩ D)) := by
      have hchartopen : IsOpen ((chartAt ℂ x) '' (U ∩ D)) :=
        (chartAt ℂ x).isOpen_image_of_subset_source (hUopen.inter hDopen) hsrc_sub
      convert hchartopen using 2
      rw [extChartAt_eq_chartAt_toPartialEquiv]
      rfl
    have hzmem : extChartAt 𝓘(ℂ) x z ∈ (extChartAt 𝓘(ℂ) x '' (U ∩ D)) :=
      ⟨z, ⟨hzU, hzD⟩, rfl⟩
    have hEqOn : Set.EqOn
        (fun w => Φ ((extChartAt 𝓘(ℂ) x).symm w)) (fun _ => c)
        (extChartAt 𝓘(ℂ) x '' (U ∩ D)) := by
      rintro w ⟨y, hy, rfl⟩
      have hyC : y ∈ C := hUsubC hy.1
      have hyD : y ∈ D := hy.2
      have hsrc : y ∈ (chartAt ℂ x).source := by
        have := hyD.1
        rwa [extChartAt_eq_chartAt_toPartialEquiv] at this
      have hsymm : (chartAt ℂ x).symm ((chartAt ℂ x) y) = y :=
        (chartAt ℂ x).left_inv hsrc
      have hval : (extChartAt 𝓘(ℂ) x).symm (extChartAt 𝓘(ℂ) x y) = y := by
        rw [extChartAt_eq_chartAt_toPartialEquiv]
        exact hsymm
      change Φ ((extChartAt 𝓘(ℂ) x).symm ((extChartAt 𝓘(ℂ) x) y)) = c
      rw [hval]
      exact hyC.2
    have hev : (fun w => Φ ((extChartAt 𝓘(ℂ) x).symm w)) =ᶠ[𝓝 (extChartAt 𝓘(ℂ) x z)]
        (fun _ => c) :=
      Filter.eventuallyEq_of_mem (hImgOpen.mem_nhds hzmem) hEqOn
    have hzball : extChartAt 𝓘(ℂ) x z ∈ Metric.ball (extChartAt 𝓘(ℂ) x x) R := hzD.2
    have hconst := hana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      Metric.isPreconnected_ball hzball hev
    have hDsubC : D ⊆ C := by
      intro y hy
      refine ⟨hDsubΩ hy, ?_⟩
      have hyball : extChartAt 𝓘(ℂ) x y ∈ Metric.ball (extChartAt 𝓘(ℂ) x x) R := hy.2
      have hval := hconst hyball
      have hsrc : y ∈ (chartAt ℂ x).source := by
        have := hy.1
        rwa [extChartAt_eq_chartAt_toPartialEquiv] at this
      have hsymm : (chartAt ℂ x).symm ((chartAt ℂ x) y) = y :=
        (chartAt ℂ x).left_inv hsrc
      have hval' : Φ ((chartAt ℂ x).symm ((chartAt ℂ x) y)) = c := by
        simpa [extChartAt_eq_chartAt_toPartialEquiv] using hval
      rwa [hsymm] at hval' 
    exact interior_maximal hDsubC hDopen (center_mem_chartDisk hRpos)
  have hΩsubU : Ω ⊆ U :=
    hΩconn.subset_of_closure_inter_subset hUopen hUne hUclosedΩ
  intro x hx
  exact (hUsubC (hΩsubU hx)).2


/-- A canonical chart disk with positive radius contains a point different from its center. -/
lemma exists_chartDisk_ne_center {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {p : X} {r : ℝ} (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p p) r ⊆ (extChartAt 𝓘(ℂ) p).target) :
    ∃ q ∈ chartDisk p r, q ≠ p := by
  classical
  set e := extChartAt 𝓘(ℂ) p with he
  set c := e p with hc
  let w : ℂ := c + (r / 2 : ℂ)
  have hwball : w ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : w - c = (r : ℂ) / 2 := by simp [w]
    rw [hsub, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    norm_num
    linarith
  refine ⟨e.symm w, extChartAt_symm_mem_chartDisk hclosed hwball, ?_⟩
  intro hq
  have hwt : w ∈ e.target := hclosed (Metric.ball_subset_closedBall hwball)
  have hw_eq : w = c := by
    calc w = e (e.symm w) := (e.right_inv hwt).symm
      _ = e p := by rw [hq]
      _ = c := rfl
  have hzero : w - c = 0 := by rw [hw_eq]; ring
  have hsub : w - c = (r : ℂ) / 2 := by simp [w]
  have hzero' : (r : ℂ) / 2 = 0 := by rw [← hsub]; exact hzero
  have hzero'' : (r : ℂ) = 0 := by
    have := congrArg (fun z : ℂ => z * 2) hzero'
    simpa using this
  have hr0 : r = 0 := by exact_mod_cast hzero''
  linarith

/-- A global uniformizer with a zero at the pole and positive modulus off the pole cannot be
constant on `Ω`. -/
lemma GreenSolutionOn.not_constant {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} {p₀ : X} {G : X → ℝ} {Φ : X → ℂ} {r₀ : ℝ}
    (hΦ : GreenSolutionOn Ω p₀ G Φ Ω) (hr₀ : 0 < r₀)
    (hclosed₀ : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r₀ ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hB₀ : chartDisk p₀ r₀ ⊆ Ω) :
    ¬ ∃ c : ℂ, ∀ x ∈ Ω, Φ x = c := by
  rintro ⟨c, hc⟩
  have hp₀ : p₀ ∈ Ω := hB₀ (center_mem_chartDisk hr₀)
  obtain ⟨q, hqD, hqne⟩ := exists_chartDisk_ne_center hr₀ hclosed₀
  have hqΩ : q ∈ Ω := hB₀ hqD
  have hqnorm := hΦ.norm q hqΩ hqne
  have hqpos : 0 < ‖Φ q‖ := by rw [hqnorm]; exact Real.exp_pos _
  have hq0 : Φ p₀ = 0 := hΦ.zero hp₀
  have hq0' : Φ q = 0 := by
    calc Φ q = c := hc q hqΩ
      _ = Φ p₀ := (hc p₀ hp₀).symm
      _ = 0 := hq0
  rw [hq0', norm_zero] at hqpos
  exact lt_irrefl 0 hqpos

/-- **Open mapping theorem for the global uniformizer.**  A nonconstant holomorphic function
on `Ω` is open as a map `Ω → ℂ`. -/
theorem uniformizer_isOpenMap {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    (hΩconn : IsPreconnected Ω)
    {Φ : X → ℂ} (hΦ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ Ω)
    (hnotconst : ¬ ∃ c : ℂ, ∀ x ∈ Ω, Φ x = c) :
    IsOpenMap (fun p : Ω => Φ p.1) := by
  classical
  rw [isOpenMap_iff_nhds_le]
  intro x
  obtain ⟨R, hRpos, hclosed, hRsub⟩ :=
    exists_radius_disk_subset x.1 Ω hΩ x.2
  set e := extChartAt 𝓘(ℂ) x.1 with he
  set c := e x.1 with hc
  let g : ℂ → ℂ := fun w => Φ (e.symm w)
  have hdiff : DifferentiableOn ℂ g (Metric.ball c R) :=
    differentiableOn_chart_of_mdifferentiableOn hclosed (hΦ.mono hRsub)
  have hana : AnalyticOnNhd ℂ g (Metric.ball c R) :=
    hdiff.analyticOnNhd Metric.isOpen_ball
  have hgana : AnalyticAt ℂ g c := by
    have hcmem : c ∈ Metric.ball c R := by
      rw [Metric.mem_ball, dist_self]
      exact hRpos
    exact hana c hcmem
  have hg_not : ¬ ∀ᶠ w in 𝓝 c, g w = g c := by
    intro hev
    obtain ⟨ε, hεpos, hεsub⟩ :=
      Metric.mem_nhds_iff.mp (Filter.inter_mem (Metric.ball_mem_nhds c hRpos) hev)
    let δ : ℝ := min ε R
    have hδpos : 0 < δ := lt_min hεpos hRpos
    have hδR : δ ≤ R := min_le_right _ _
    have hδε : δ ≤ ε := min_le_left _ _
    have hDsubΩ : chartDisk x.1 δ ⊆ Ω :=
      (chartDisk_mono hδR).trans hRsub
    have hconstV : ∀ p ∈ chartDisk x.1 δ, Φ p = Φ x.1 := by
      intro p hp
      have hwballδ : e p ∈ Metric.ball c δ := hp.2
      have hwballε : e p ∈ Metric.ball c ε :=
        Metric.ball_subset_ball hδε hwballδ
      have hgval : g (e p) = Φ x.1 := by
        have := hεsub hwballε
        exact this.2.trans (by simp [g, c, e])
      have hsrc : p ∈ e.source := hp.1
      have hsymm : e.symm (e p) = p := e.left_inv hsrc
      simpa [g, hsymm] using hgval
    have hVopen : IsOpen (chartDisk x.1 δ) := isOpen_chartDisk x.1 δ
    have hVnonempty : (chartDisk x.1 δ).Nonempty :=
      ⟨x.1, center_mem_chartDisk hδpos⟩
    have hall := holo_eqOn_of_preconnected_of_nonempty_open_eq hΩ hΩconn hΦ
      hVopen hVnonempty hDsubΩ (c := Φ x.1) hconstV
    exact hnotconst ⟨Φ x.1, hall⟩
  have hle_g : 𝓝 (g c) ≤ map g (𝓝 c) :=
    (hgana.eventually_constant_or_nhds_le_map_nhds).resolve_left hg_not
  have hmap_e : map (fun p : Ω => e p.1) (𝓝 x) = 𝓝 c := by
    have hmap_ext : map e (𝓝 x.1) = 𝓝 c := by
      simpa [e, c] using map_extChartAt_nhds_of_boundaryless (I := 𝓘(ℂ)) x.1
    calc map (fun p : Ω => e p.1) (𝓝 x)
        = map (e ∘ (Subtype.val : Ω → X)) (𝓝 x) := rfl
      _ = map e (map (Subtype.val : Ω → X) (𝓝 x)) := by rw [map_map]
      _ = map e (𝓝[Ω] x.1) := by rw [map_nhds_subtype_val]
      _ = map e (𝓝 x.1) := by rw [nhdsWithin_eq_nhds.2 (hΩ.mem_nhds x.2)]
      _ = 𝓝 c := hmap_ext
  have hmap_Φ : map (fun p : Ω => Φ p.1) (𝓝 x) = map g (𝓝 c) := by
    rw [← hmap_e, map_map]
    refine (Filter.map_congr ?_).symm
    -- compare on a small chart disk around x
    let D : Set X := chartDisk x.1 R
    have hDopen : IsOpen D := isOpen_chartDisk x.1 R
    have hDmem : (Subtype.val ⁻¹' D : Set Ω) ∈ 𝓝 x :=
      (hDopen.preimage continuous_subtype_val).mem_nhds
        (by simpa [D] using center_mem_chartDisk (p := x.1) hRpos)
    filter_upwards [hDmem] with p hp
    have hsrc : p.1 ∈ e.source := by
      have hp' : p.1 ∈ chartDisk x.1 R := hp
      change p.1 ∈ (extChartAt 𝓘(ℂ) x.1).source
      exact hp'.1
    simp [g, e.left_inv hsrc]
  have hΦc : g c = Φ x.1 := by
    have hsrc : x.1 ∈ e.source := by
      change x.1 ∈ (extChartAt 𝓘(ℂ) x.1).source
      exact mem_extChartAt_source (I := 𝓘(ℂ)) x.1
    change Φ (e.symm (e x.1)) = Φ x.1
    rw [e.left_inv hsrc]
  have hle : 𝓝 (Φ x.1) ≤ map (fun p : Ω => Φ p.1) (𝓝 x) := by
    rw [← hΦc, hmap_Φ]
    exact hle_g
  exact hle


/-- **Surjectivity from properness and open mapping.**  A proper, nonconstant holomorphic map
from `Ω` into the unit disk is surjective. -/
theorem uniformizer_surjective {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {Ω : Set X} (hΩ : IsOpen Ω)
    (hΩconn : IsPreconnected Ω) {Φ : X → ℂ}
    (hΦ_holo : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ Ω)
    (hnotconst : ¬ ∃ c : ℂ, ∀ x ∈ Ω, Φ x = c)
    (hΦ_ball : ∀ p ∈ Ω, Φ p ∈ Metric.ball (0 : ℂ) 1)
    (hproper : IsProperMap (fun p : Ω =>
      (⟨Φ p.1, hΦ_ball p.1 p.2⟩ : Metric.ball (0 : ℂ) 1)))
    (hzero : ∃ p : Ω, Φ p.1 = 0) :
    Function.Surjective (fun p : Ω =>
      (⟨Φ p.1, hΦ_ball p.1 p.2⟩ : Metric.ball (0 : ℂ) 1)) := by
  classical
  let β := Metric.ball (0 : ℂ) 1
  let F : Ω → β := fun p => ⟨Φ p.1, hΦ_ball p.1 p.2⟩
  have hopenΦ : IsOpenMap (fun p : Ω => Φ p.1) :=
    uniformizer_isOpenMap hΩ hΩconn hΦ_holo hnotconst
  have hopenF : IsOpenMap F := by
    intro U hU
    have hEq : F '' U = (Subtype.val : β → ℂ) ⁻¹' ((fun p : Ω => Φ p.1) '' U) := by
      ext y
      constructor
      · rintro ⟨p, hpU, rfl⟩
        exact ⟨p, hpU, rfl⟩
      · rintro ⟨p, hpU, hpy⟩
        refine ⟨p, hpU, ?_⟩
        apply Subtype.ext
        exact hpy
    rw [hEq]
    exact (hopenΦ U hU).preimage continuous_subtype_val
  have hRangeOpen : IsOpen (Set.range F) := by
    simpa [Set.image_univ] using hopenF Set.univ isOpen_univ
  have hRangeClosed : IsClosed (Set.range F) := hproper.isClosed_range
  have hRangeNe : (Set.univ ∩ Set.range F : Set β).Nonempty := by
    obtain ⟨p, hp⟩ := hzero
    refine ⟨F p, trivial, ?_⟩
    exact ⟨p, rfl⟩
  have hpreβ : IsPreconnected (Set.univ : Set β) := by
    have h := (Metric.isPreconnected_ball (x := (0 : ℂ)) (r := 1)).preimage_of_isOpenMap
      (f := (Subtype.val : β → ℂ)) Subtype.val_injective
      (Metric.isOpen_ball.isOpenMap_subtype_val)
      (fun x hx => ⟨⟨x, hx⟩, rfl⟩)
    have hpre : (Subtype.val : β → ℂ) ⁻¹' Metric.ball (0 : ℂ) 1 = (Set.univ : Set β) := by
      ext y
      simp
    rwa [hpre] at h
  have hclopen : IsClopen (Set.range F) := ⟨hRangeClosed, hRangeOpen⟩
  have hsub : (Set.univ : Set β) ⊆ Set.range F :=
    hpreβ.subset_isClopen hclopen hRangeNe
  intro y
  exact hsub (Set.mem_univ y)

end GlobalUniformizerConstruction

end RiemannSurface

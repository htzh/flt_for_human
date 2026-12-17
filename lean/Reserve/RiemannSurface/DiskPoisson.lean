/-
# The disk Poisson integral and its first properties

This module starts the planar Dirichlet-solver layer needed by `Subharmonic.lean` and
`Perron.lean`.  For a boundary function `f` on the circle `sphere c R`, we define the Poisson
integral on the open disk `ball c R` using Mathlib's root-namespace `poissonKernel` and
`Real.circleAverage`.

The main facts established here are:

* the Poisson integral reproduces functions that are harmonic on the open disk and continuous
  on the closed disk (`diskPoissonIntegral_eq_self`);
* constants are reproduced and nonnegative boundary data give nonnegative values;
* the Poisson integral is harmonic on the open disk (`harmonicOnNhd_diskPoissonIntegral`);
* the complex Herglotz–Riesz integral is an explicit holomorphic lift of the Poisson integral
  (`exists_holomorphic_re_eq_diskPoissonIntegral`), which will also be useful for local
  harmonic conjugates in `GreenFunction.lean`.
-/

import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false

open scoped Topology
open Complex Metric Real Set

noncomputable section

namespace RiemannSurface.DiskPoisson

/-- The Poisson integral of a boundary function `f` on the circle `sphere c R`, evaluated at `w`. -/
noncomputable def diskPoissonIntegral (c : ℂ) (R : ℝ) (f : ℂ → ℝ) (w : ℂ) : ℝ :=
  Real.circleAverage (fun z => poissonKernel c w z * f z) c R

lemma diskPoissonIntegral_eq_self {c : ℂ} {R : ℝ} (hR : 0 < R) {h : ℂ → ℝ}
    (hh_harm : InnerProductSpace.HarmonicOnNhd h (Metric.ball c R))
    (hh_cont : ContinuousOn h (Metric.closedBall c R))
    {w : ℂ} (hw : w ∈ Metric.ball c R) :
    diskPoissonIntegral c R h w = h w := by
  have hh : InnerProductSpace.HarmonicContOnCl h (Metric.ball c R) :=
    InnerProductSpace.HarmonicContOnCl.mk_ball hh_harm hh_cont
  have hfun : (fun z : ℂ => poissonKernel c w z * h z) = poissonKernel c w • h := by
    funext z
    simp [smul_eq_mul]
  rw [diskPoissonIntegral, hfun]
  exact hh.circleAverage_poissonKernel_smul hw

lemma diskPoissonIntegral_const {c : ℂ} {R : ℝ} (hR : 0 < R) (a : ℝ)
    {w : ℂ} (hw : w ∈ Metric.ball c R) :
    diskPoissonIntegral c R (fun _ => a) w = a := by
  have hh_harm : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => a) (Metric.ball c R) :=
    InnerProductSpace.harmonicOnNhd_const a
  have hh_cont : ContinuousOn (fun _ : ℂ => a) (Metric.closedBall c R) := continuousOn_const
  simpa using diskPoissonIntegral_eq_self (c := c) (R := R) hR hh_harm hh_cont hw

lemma poissonKernel_nonneg_on_sphere {c w : ℂ} {R : ℝ} (hR : 0 < R)
    (hw : w ∈ Metric.ball c R) {z : ℂ} (hz : z ∈ Metric.sphere c R) :
    0 ≤ poissonKernel c w z := by
  rw [poissonKernel_def]
  have hz_norm : ‖z - c‖ = R := by
    simpa [dist_eq_norm, abs_of_pos hR] using hz
  have hw_norm : ‖w - c‖ < R := by
    simpa [dist_eq_norm, abs_of_pos hR] using hw
  have hnum : 0 ≤ ‖z - c‖ ^ 2 - ‖w - c‖ ^ 2 := by
    rw [hz_norm]
    nlinarith [norm_nonneg (w - c)]
  have hden : 0 ≤ ‖(z - c) - (w - c)‖ ^ 2 := sq_nonneg _
  exact div_nonneg hnum hden

lemma diskPoissonIntegral_nonneg {c : ℂ} {R : ℝ} (hR : 0 < R) {f : ℂ → ℝ}
    (hf_cont : ContinuousOn f (Metric.sphere c R))
    (hf_nonneg : ∀ z ∈ Metric.sphere c R, 0 ≤ f z)
    {w : ℂ} (hw : w ∈ Metric.ball c R) :
    0 ≤ diskPoissonIntegral c R f w := by
  unfold diskPoissonIntegral
  apply Real.circleAverage_nonneg_of_nonneg
  intro z hz
  have hz' : z ∈ Metric.sphere c R := by simpa [abs_of_pos hR] using hz
  exact mul_nonneg (poissonKernel_nonneg_on_sphere hR hw hz') (hf_nonneg z hz')

/-- The complex Herglotz–Riesz integral whose real part is the disk Poisson integral. -/
noncomputable def diskHerglotzIntegral (c : ℂ) (R : ℝ) (f : ℂ → ℝ) (w : ℂ) : ℂ :=
  Real.circleAverage
    (fun z : ℂ => herglotzRieszKernel c w z • (f z : ℂ)) c R

lemma diskHerglotzIntegral_eq_center_zero (c : ℂ) (R : ℝ) (f : ℂ → ℝ) (w : ℂ) :
    diskHerglotzIntegral c R f w =
      Real.circleAverage
        (fun ζ : ℂ => herglotzRieszKernel 0 (w - c) ζ • (f (ζ + c) : ℂ)) 0 R := by
  unfold diskHerglotzIntegral
  rw [← Real.circleAverage_map_add_const
    (f := fun z : ℂ => herglotzRieszKernel c w z • (f z : ℂ))]
  apply Real.circleAverage_congr_sphere
  intro z _
  simp only [herglotzRieszKernel_add_const]

lemma analyticOnNhd_diskHerglotzIntegral {c : ℂ} {R : ℝ} (hR : 0 < R)
    {f : ℂ → ℝ} (hf : ContinuousOn f (Metric.sphere c R)) :
    AnalyticOnNhd ℂ (diskHerglotzIntegral c R f) (Metric.ball c R) := by
  let g : ℂ → ℂ := fun ζ => (f (ζ + c) : ℂ)
  have hg_cont : ContinuousOn g (Metric.sphere 0 R) := by
    have hshift : ContinuousOn (fun ζ : ℂ => ζ + c) (Metric.sphere 0 R) :=
      (continuous_id.add continuous_const).continuousOn
    have hfshift : ContinuousOn (fun ζ : ℂ => f (ζ + c)) (Metric.sphere 0 R) :=
      hf.comp hshift (by
        intro ζ hζ
        simpa [dist_eq_norm] using hζ)
    exact Complex.continuous_ofReal.comp_continuousOn hfshift
  have hg_int : CircleIntegrable g 0 R := hg_cont.circleIntegrable hR.le
  let H : ℂ → ℂ := fun W =>
    Real.circleAverage (fun ζ : ℂ => herglotzRieszKernel 0 W ζ • g ζ) 0 R
  have hH : AnalyticOnNhd ℂ H ((Metric.sphere (0 : ℂ) |R|)ᶜ) :=
    analyticOnNhd_circleAverage_herglotzRieszKernel_smul hg_int
  have hEq : diskHerglotzIntegral c R f = fun w : ℂ => H (w - c) := by
    funext w
    exact diskHerglotzIntegral_eq_center_zero c R f w
  rw [hEq]
  intro w hw
  have hw_ball : dist (w - c) 0 < R := by
    simpa [dist_eq_norm, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      Metric.mem_ball.mp hw
  have hw' : w - c ∉ Metric.sphere (0 : ℂ) |R| := by
    intro hmem
    have hnorm : ‖w - c‖ = |R| := by simpa [dist_eq_norm] using hmem
    have hlt : ‖w - c‖ < R := by simpa [dist_eq_norm] using hw_ball
    rw [hnorm, abs_of_pos hR] at hlt
    exact lt_irrefl R hlt
  have hAnal := (hH (w - c) hw').comp_sub c
  have hpoint : w - c + c = w := sub_add_cancel w c
  simpa [H, hpoint] using hAnal

lemma re_diskHerglotzIntegral_eq_diskPoissonIntegral {c : ℂ} {R : ℝ} (hR : 0 < R)
    {f : ℂ → ℝ} (hf : ContinuousOn f (Metric.sphere c R))
    {w : ℂ} (hw : w ∈ Metric.ball c R) :
    (diskHerglotzIntegral c R f w).re = diskPoissonIntegral c R f w := by
  let gR : ℂ → ℝ := fun ζ => f (ζ + c)
  let gC : ℂ → ℂ := fun ζ => (gR ζ : ℂ)
  have hshift : ContinuousOn (fun ζ : ℂ => ζ + c) (Metric.sphere 0 R) :=
    (continuous_id.add continuous_const).continuousOn
  have hgR_cont : ContinuousOn gR (Metric.sphere 0 R) :=
    hf.comp hshift (by
      intro ζ hζ
      simpa [gR, dist_eq_norm] using hζ)
  have hgR_int : CircleIntegrable gR 0 R := hgR_cont.circleIntegrable hR.le
  have hgC_cont : ContinuousOn gC (Metric.sphere 0 R) :=
    Complex.continuous_ofReal.comp_continuousOn hgR_cont
  have hgC_int : CircleIntegrable gC 0 R := hgC_cont.circleIntegrable hR.le
  have hw' : w - c ∉ Metric.sphere (0 : ℂ) |R| := by
    intro hmem
    have hnorm : ‖w - c‖ = |R| := by simpa [dist_eq_norm] using hmem
    have hlt : ‖w - c‖ < R := by
      have := Metric.mem_ball.mp hw
      simpa [dist_eq_norm] using this
    rw [hnorm, abs_of_pos hR] at hlt
    exact lt_irrefl R hlt
  have hre := re_circleAverage_herglotzRieszKernel_smul (g := gR) hgR_int hw'
  rw [diskHerglotzIntegral_eq_center_zero]
  -- hre gives the real part of the center-zero Herglotz integral
  rw [show Real.circleAverage
      (fun ζ : ℂ => herglotzRieszKernel 0 (w - c) ζ • (f (ζ + c) : ℂ)) 0 R =
      Real.circleAverage (fun ζ : ℂ => herglotzRieszKernel 0 (w - c) ζ • (gR ζ : ℂ)) 0 R by
    rfl]
  rw [hre]
  -- compare the real-kernel average with diskPoissonIntegral
  rw [diskPoissonIntegral]
  -- rewrite RHS (center c) to center zero using map_add_const
  rw [← Real.circleAverage_map_add_const
    (f := fun z : ℂ => poissonKernel c w z * f z)]
  apply Real.circleAverage_congr_sphere
  intro ζ hζ
  have hkernel : poissonKernel c w (ζ + c) = (herglotzRieszKernel 0 (w - c) ζ).re := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    simp only [Function.comp_apply]
    rw [herglotzRieszKernel_add_const]
  change (herglotzRieszKernel 0 (w - c) ζ).re * gR ζ =
    poissonKernel c w (ζ + c) * f (ζ + c)
  rw [hkernel]

theorem harmonicOnNhd_diskPoissonIntegral {c : ℂ} {R : ℝ} (hR : 0 < R)
    {f : ℂ → ℝ} (hf : ContinuousOn f (Metric.sphere c R)) :
    InnerProductSpace.HarmonicOnNhd (diskPoissonIntegral c R f) (Metric.ball c R) := by
  intro w hw
  have hAna : AnalyticAt ℂ (diskHerglotzIntegral c R f) w :=
    analyticOnNhd_diskHerglotzIntegral hR hf w hw
  have hHarm : InnerProductSpace.HarmonicAt (fun z => (diskHerglotzIntegral c R f z).re) w :=
    hAna.harmonicAt_re
  have hEq : (fun z => (diskHerglotzIntegral c R f z).re) =ᶠ[𝓝 w]
      diskPoissonIntegral c R f := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
    exact re_diskHerglotzIntegral_eq_diskPoissonIntegral hR hf hz
  exact (InnerProductSpace.harmonicAt_congr_nhds hEq).mp hHarm

lemma exists_holomorphic_re_eq_diskPoissonIntegral {c : ℂ} {R : ℝ} (hR : 0 < R)
    {f : ℂ → ℝ} (hf : ContinuousOn f (Metric.sphere c R)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball c R) ∧
      ∀ w ∈ Metric.ball c R, (F w).re = diskPoissonIntegral c R f w := by
  refine ⟨diskHerglotzIntegral c R f, ?_, ?_⟩
  · intro w hw
    exact (analyticOnNhd_diskHerglotzIntegral hR hf w hw).differentiableAt.differentiableWithinAt
  · intro w hw
    exact re_diskHerglotzIntegral_eq_diskPoissonIntegral hR hf hw

end RiemannSurface.DiskPoisson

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
module

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false

open scoped Topology
open Filter Complex Metric Real Set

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

private lemma continuousOn_poissonKernel_sphere {c w : ℂ} {R : ℝ} (hR : 0 < R)
    (hw : w ∈ Metric.ball c R) :
    ContinuousOn (fun z : ℂ => poissonKernel c w z) (Metric.sphere c R) := by
  have hw_not : w ∉ Metric.sphere c |R| := by
    rw [abs_of_pos hR]
    intro hmem
    have h1 : dist w c = R := hmem
    have h2 : dist w c < R := Metric.mem_ball.mp hw
    linarith
  have hcont := continuousOn_herglotzRieszKernel_sphere (c := c) (w := w) (R := R) hw_not
  have hcont' : ContinuousOn (fun z : ℂ => herglotzRieszKernel c w z) (Metric.sphere c R) := by
    simpa [abs_of_pos hR] using hcont
  have hcomp : ContinuousOn (fun z : ℂ => (herglotzRieszKernel c w z).re)
      (Metric.sphere c R) :=
    Complex.continuous_re.comp_continuousOn hcont'
  simpa [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_def] using hcomp

lemma poissonKernel_le_of_dist_ge {c w ζ : ℂ} {R δ : ℝ}
    (hw : w ∈ Metric.ball c R) (hζ : ζ ∈ Metric.sphere c R)
    (hδ : 0 < δ) (hfar : δ ≤ dist ζ w) :
    poissonKernel c w ζ ≤ (R ^ 2 - dist c w ^ 2) / δ ^ 2 := by
  have hR : 0 < R := by
    have h1 : dist w c < R := Metric.mem_ball.mp hw
    have h2 : 0 ≤ dist w c := dist_nonneg
    linarith
  have hζ_dist : dist ζ c = R := hζ
  have hw_dist_lt : dist w c < R := Metric.mem_ball.mp hw
  have hnormζ : ‖ζ - c‖ = R := by simpa [dist_eq_norm] using hζ_dist
  have hnormw : ‖w - c‖ = dist c w := by
    rw [dist_comm, dist_eq_norm]
  have hden_eq : ‖(ζ - c) - (w - c)‖ = dist ζ w := by
    rw [show (ζ - c) - (w - c) = ζ - w by ring, dist_eq_norm]
  have hden_ge : δ ≤ ‖(ζ - c) - (w - c)‖ := by
    rw [hden_eq]
    exact hfar
  have hden_sq : δ ^ 2 ≤ ‖(ζ - c) - (w - c)‖ ^ 2 := by
    exact pow_le_pow_left₀ hδ.le hden_ge 2
  have hnum_nonneg : 0 ≤ R ^ 2 - dist c w ^ 2 := by
    have hd_lt : dist c w < R := by simpa [dist_comm] using hw_dist_lt
    have hd_nonneg : 0 ≤ dist c w := dist_nonneg
    have hprod : 0 ≤ (R - dist c w) * (R + dist c w) :=
      mul_nonneg (sub_nonneg.mpr hd_lt.le) (add_nonneg hR.le hd_nonneg)
    nlinarith
  rw [poissonKernel_def]
  calc
    (‖ζ - c‖ ^ 2 - ‖w - c‖ ^ 2) / ‖(ζ - c) - (w - c)‖ ^ 2
        = (R ^ 2 - dist c w ^ 2) / ‖(ζ - c) - (w - c)‖ ^ 2 := by
          rw [hnormζ, hnormw]
    _ ≤ (R ^ 2 - dist c w ^ 2) / δ ^ 2 := by
          exact div_le_div_of_nonneg_left hnum_nonneg (by positivity) hden_sq

lemma poissonKernel_bounds {c w z : ℂ} {R : ℝ}
    (hw : w ∈ Metric.ball c R) (hz : z ∈ Metric.sphere c R) :
    (R - dist c w) / (R + dist c w) ≤ poissonKernel c w z ∧
    poissonKernel c w z ≤ (R + dist c w) / (R - dist c w) := by
  have hpoin : poissonKernel c w z = (herglotzRieszKernel c w z).re := by
    simpa using congrFun poissonKernel_eq_re_herglotzRieszKernel z
  have hnorm : ‖w - c‖ = dist c w := by
    rw [dist_comm, dist_eq_norm]
  constructor
  · have hlow := le_re_herglotzRieszKernel (c := c) (w := w) (z := z) hz hw
    simpa [hpoin, hnorm, herglotzRieszKernel_def] using hlow
  · have hup := re_herglotzRieszKernel_le (c := c) (w := w) (z := z) hz hw
    simpa [hpoin, hnorm, herglotzRieszKernel_def] using hup

theorem tendsto_diskPoissonIntegral_boundary {c ζ : ℂ} {R : ℝ} (hR : 0 < R)
    (hζ : ζ ∈ Metric.sphere c R) {f : ℂ → ℝ}
    (hf : ContinuousOn f (Metric.closedBall c R)) :
    Tendsto (diskPoissonIntegral c R f)
      (nhdsWithin ζ (Metric.ball c R)) (nhds (f ζ)) := by
  have hζ_closed : ζ ∈ Metric.closedBall c R := Metric.sphere_subset_closedBall hζ
  have hζ_dist : dist ζ c = R := hζ
  have hdist_cζ : dist c ζ = R := by rw [dist_comm]; exact hζ_dist
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hf
  let M : ℝ := max M0 0
  have hM_nonneg : 0 ≤ M := le_max_right M0 0
  have hbound_f : ∀ z ∈ Metric.closedBall c R, |f z| ≤ M := by
    intro z hz
    have hnorm : ‖f z‖ ≤ M0 := hM0 z hz
    have hnorm' : ‖f z‖ ≤ M := hnorm.trans (le_max_left M0 0)
    simpa [Real.norm_eq_abs] using hnorm'
  have hf_sphere : ContinuousOn f (Metric.sphere c R) :=
    hf.mono Metric.sphere_subset_closedBall
  have hcont_dist : Continuous (fun w : ℂ => dist c w) :=
    continuous_const.dist continuous_id
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos : 0 < ε / 2 := half_pos hε
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp (hf ζ hζ_closed) (ε / 2) hpos
  have hB_cont : Continuous (fun w : ℂ =>
      ((R ^ 2 - dist c w ^ 2) / (δ / 2) ^ 2) * (2 * M)) := by
    apply Continuous.mul
    · exact continuous_const.sub (hcont_dist.pow 2) |>.div_const ((δ / 2) ^ 2)
    · exact continuous_const
  have hB_tend : Tendsto (fun w : ℂ =>
      ((R ^ 2 - dist c w ^ 2) / (δ / 2) ^ 2) * (2 * M)) (nhds ζ) (nhds 0) := by
    have := hB_cont.tendsto ζ
    simpa [hdist_cζ] using this
  have hB_small : ∀ᶠ w : ℂ in nhds ζ,
      ((R ^ 2 - dist c w ^ 2) / (δ / 2) ^ 2) * (2 * M) < ε / 2 :=
    (tendsto_order.1 hB_tend).2 (ε / 2) hpos
  have hnear : ∀ᶠ w : ℂ in nhdsWithin ζ (Metric.ball c R), dist w ζ < δ / 2 := by
    have hball_nhds : Metric.ball ζ (δ / 2) ∈
        nhdsWithin ζ (Metric.ball c R) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds ζ (half_pos hδpos))
    filter_upwards [hball_nhds] with w hw
    exact Metric.mem_ball.mp hw
  filter_upwards [self_mem_nhdsWithin, hnear,
    hB_small.filter_mono nhdsWithin_le_nhds] with w hw hwnear hBsmall
  have hker_cont : ContinuousOn (fun z : ℂ => poissonKernel c w z) (Metric.sphere c R) :=
    continuousOn_poissonKernel_sphere hR hw
  have hint_f : CircleIntegrable (fun z : ℂ => poissonKernel c w z * f z) c R := by
    apply ContinuousOn.circleIntegrable hR.le
    exact hker_cont.mul hf_sphere
  have hint_c : CircleIntegrable (fun z : ℂ => poissonKernel c w z * f ζ) c R := by
    apply ContinuousOn.circleIntegrable hR.le
    exact hker_cont.mul continuousOn_const
  have hdiff_eq : diskPoissonIntegral c R f w - f ζ =
      Real.circleAverage (fun z : ℂ => poissonKernel c w z * (f z - f ζ)) c R := by
    have hconst := diskPoissonIntegral_const (c := c) (R := R) hR (f ζ) hw
    have hsub : diskPoissonIntegral c R f w -
        diskPoissonIntegral c R (fun _ : ℂ => f ζ) w =
        Real.circleAverage (fun z : ℂ => poissonKernel c w z * (f z - f ζ)) c R := by
      unfold diskPoissonIntegral
      rw [← Real.circleAverage_sub hint_f hint_c]
      apply Real.circleAverage_congr_sphere
      intro z _
      simp only [Pi.sub_apply]
      ring
    calc
      diskPoissonIntegral c R f w - f ζ
          = diskPoissonIntegral c R f w -
              diskPoissonIntegral c R (fun _ : ℂ => f ζ) w := by rw [hconst]
      _ = Real.circleAverage (fun z : ℂ => poissonKernel c w z * (f z - f ζ)) c R :=
            hsub
  have hdiff_abs : |diskPoissonIntegral c R f w - f ζ| ≤
      Real.circleAverage (fun z : ℂ => |poissonKernel c w z * (f z - f ζ)|) c R := by
    rw [hdiff_eq]
    calc
      |Real.circleAverage (fun z : ℂ => poissonKernel c w z * (f z - f ζ)) c R|
          ≤ Real.circleAverage
              |(fun z : ℂ => poissonKernel c w z * (f z - f ζ))| c R :=
            Real.abs_circleAverage_le_circleAverage_abs
      _ = Real.circleAverage
          (fun z : ℂ => |poissonKernel c w z * (f z - f ζ)|) c R := by
            apply Real.circleAverage_congr_sphere
            intro z _
            rfl
  have hd_lt : dist c w < R := by
    simpa [dist_comm] using Metric.mem_ball.mp hw
  have hnum_nonneg : 0 ≤ R ^ 2 - dist c w ^ 2 := by
    have hd_nonneg : 0 ≤ dist c w := dist_nonneg
    have hprod : 0 ≤ (R - dist c w) * (R + dist c w) :=
      mul_nonneg (sub_nonneg.mpr hd_lt.le) (add_nonneg hR.le hd_nonneg)
    nlinarith
  let B0 : ℝ := (R ^ 2 - dist c w ^ 2) / (δ / 2) ^ 2
  let B : ℝ := B0 * (2 * M)
  have hB_lt : B < ε / 2 := by
    dsimp [B, B0]
    exact hBsmall
  have hB0_nonneg : 0 ≤ B0 := by
    dsimp [B0]
    exact div_nonneg hnum_nonneg (by positivity)
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg hB0_nonneg (by positivity)
  have hpoint : ∀ z ∈ Metric.sphere c R,
      |poissonKernel c w z * (f z - f ζ)| ≤
        (ε / 2) * poissonKernel c w z + B := by
    intro z hz
    have hz_closed : z ∈ Metric.closedBall c R :=
      Metric.sphere_subset_closedBall hz
    have hk_nonneg : 0 ≤ poissonKernel c w z :=
      poissonKernel_nonneg_on_sphere hR hw hz
    have hdiff_bound : |f z - f ζ| ≤ 2 * M := by
      have hfz : |f z| ≤ M := hbound_f z hz_closed
      have hfζ : |f ζ| ≤ M := hbound_f ζ hζ_closed
      have htri : |f z - f ζ| ≤ |f z| + |f ζ| := abs_sub (f z) (f ζ)
      linarith
    by_cases hfar : δ ≤ dist z ζ
    · have hdist_ge : δ / 2 ≤ dist z w := by
        have htri : dist z ζ ≤ dist z w + dist w ζ := dist_triangle z w ζ
        linarith
      have hk_le : poissonKernel c w z ≤ B0 := by
        dsimp [B0]
        exact poissonKernel_le_of_dist_ge (c := c) (w := w) (ζ := z) (R := R)
          (δ := δ / 2) hw hz (half_pos hδpos) hdist_ge
      have hleft : |poissonKernel c w z * (f z - f ζ)| =
          poissonKernel c w z * |f z - f ζ| := by
        rw [abs_mul, abs_of_nonneg hk_nonneg]
      rw [hleft]
      have hmul : poissonKernel c w z * |f z - f ζ| ≤ B0 * (2 * M) :=
        mul_le_mul hk_le hdiff_bound (abs_nonneg _) hB0_nonneg
      have hterm_nonneg : 0 ≤ (ε / 2) * poissonKernel c w z :=
        mul_nonneg hpos.le hk_nonneg
      have hB_eq : B = B0 * (2 * M) := rfl
      linarith
    · have hnear_dist : dist z ζ < δ := lt_of_not_ge hfar
      have hcont_z : dist (f z) (f ζ) < ε / 2 := hδ hz_closed hnear_dist
      have hdiff_lt : |f z - f ζ| < ε / 2 := by
        simpa [Real.dist_eq] using hcont_z
      have hleft : |poissonKernel c w z * (f z - f ζ)| =
          poissonKernel c w z * |f z - f ζ| := by
        rw [abs_mul, abs_of_nonneg hk_nonneg]
      rw [hleft]
      have hmul : poissonKernel c w z * |f z - f ζ| ≤
          poissonKernel c w z * (ε / 2) :=
        mul_le_mul_of_nonneg_left hdiff_lt.le hk_nonneg
      have hcomm : (ε / 2) * poissonKernel c w z =
          poissonKernel c w z * (ε / 2) := by ring
      linarith
  have hfun_abs : ContinuousOn
      (fun z : ℂ => |poissonKernel c w z * (f z - f ζ)|) (Metric.sphere c R) :=
    continuous_abs.comp_continuousOn
      (hker_cont.mul (hf_sphere.sub continuousOn_const))
  have hint_abs : CircleIntegrable
      (fun z : ℂ => |poissonKernel c w z * (f z - f ζ)|) c R :=
    hfun_abs.circleIntegrable hR.le
  have hbound_cont : ContinuousOn
      (fun z : ℂ => (ε / 2) * poissonKernel c w z + B) (Metric.sphere c R) :=
    (continuousOn_const.mul hker_cont).add continuousOn_const
  have hint_bound : CircleIntegrable
      (fun z : ℂ => (ε / 2) * poissonKernel c w z + B) c R :=
    hbound_cont.circleIntegrable hR.le
  have hmono_abs : Real.circleAverage
        (fun z : ℂ => |poissonKernel c w z * (f z - f ζ)|) c R ≤
      Real.circleAverage (fun z : ℂ => (ε / 2) * poissonKernel c w z + B) c R := by
    apply Real.circleAverage_mono (f₁ := fun z : ℂ => |poissonKernel c w z * (f z - f ζ)|)
      (f₂ := fun z : ℂ => (ε / 2) * poissonKernel c w z + B)
    · exact hint_abs
    · exact hint_bound
    · intro z hz
      exact hpoint z (by simpa [abs_of_pos hR] using hz)
  have hint_k_e : CircleIntegrable
      (fun z : ℂ => (ε / 2) * poissonKernel c w z) c R := by
    apply ContinuousOn.circleIntegrable hR.le
    exact continuousOn_const.mul hker_cont
  have hint_const_B : CircleIntegrable (fun _ : ℂ => B) c R :=
    circleIntegrable_const B c R
  have havg_bound : Real.circleAverage
        (fun z : ℂ => (ε / 2) * poissonKernel c w z + B) c R = ε / 2 + B := by
    have hsplit : (fun z : ℂ => (ε / 2) * poissonKernel c w z + B) =
        (fun z : ℂ => (ε / 2) * poissonKernel c w z) + (fun _ : ℂ => B) := by
      funext z
      rfl
    rw [hsplit, Real.circleAverage_add hint_k_e hint_const_B]
    have hscalar : Real.circleAverage
        (fun z : ℂ => (ε / 2) * poissonKernel c w z) c R = ε / 2 := by
      have hsm := Real.circleAverage_fun_smul (a := ε / 2)
        (f := fun z : ℂ => poissonKernel c w z) (c := c) (R := R)
      have hker_avg : Real.circleAverage (fun z : ℂ => poissonKernel c w z) c R = 1 := by
        have hc := diskPoissonIntegral_const (c := c) (R := R) hR 1 hw
        simpa [diskPoissonIntegral] using hc
      simpa [smul_eq_mul, hker_avg] using hsm
    rw [hscalar, Real.circleAverage_const]
  have hdiff_le : |diskPoissonIntegral c R f w - f ζ| ≤ ε / 2 + B := by
    calc
      |diskPoissonIntegral c R f w - f ζ| ≤
          Real.circleAverage (fun z : ℂ => |poissonKernel c w z * (f z - f ζ)|) c R :=
        hdiff_abs
      _ ≤ Real.circleAverage (fun z : ℂ => (ε / 2) * poissonKernel c w z + B) c R :=
        hmono_abs
      _ = ε / 2 + B := havg_bound
  have hdiff_lt : |diskPoissonIntegral c R f w - f ζ| < ε := by
    linarith
  simpa [Real.dist_eq] using hdiff_lt

theorem harnack_inequality {c w : ℂ} {R : ℝ} (hR : 0 < R)
    (hw : w ∈ Metric.ball c R) {u : ℂ → ℝ}
    (hu_harm : InnerProductSpace.HarmonicOnNhd u (Metric.ball c R))
    (hu_cont : ContinuousOn u (Metric.closedBall c R))
    (hu_nonneg : ∀ z ∈ Metric.sphere c R, 0 ≤ u z) :
    ((R - dist c w) / (R + dist c w)) * u c ≤ u w ∧
    u w ≤ ((R + dist c w) / (R - dist c w)) * u c := by
  have hwc : InnerProductSpace.HarmonicContOnCl u (Metric.ball c R) :=
    InnerProductSpace.HarmonicContOnCl.mk_ball hu_harm hu_cont
  have hmean : Real.circleAverage u c R = u c := by
    have hwc' : InnerProductSpace.HarmonicContOnCl u (Metric.ball c |R|) := by
      simpa [abs_of_pos hR] using hwc
    exact hwc'.circleAverage_eq
  have hu_sphere : ContinuousOn u (Metric.sphere c R) :=
    hu_cont.mono Metric.sphere_subset_closedBall
  have hker_cont : ContinuousOn (fun z : ℂ => poissonKernel c w z) (Metric.sphere c R) :=
    continuousOn_poissonKernel_sphere hR hw
  have hint_u : CircleIntegrable u c R := hu_sphere.circleIntegrable hR.le
  have hint_ku : CircleIntegrable (fun z : ℂ => poissonKernel c w z * u z) c R := by
    apply ContinuousOn.circleIntegrable hR.le
    exact hker_cont.mul hu_sphere
  let L : ℝ := (R - dist c w) / (R + dist c w)
  let U : ℝ := (R + dist c w) / (R - dist c w)
  have hint_Lu : CircleIntegrable (fun z : ℂ => L * u z) c R := by
    apply ContinuousOn.circleIntegrable hR.le
    exact continuousOn_const.mul hu_sphere
  have hint_Uu : CircleIntegrable (fun z : ℂ => U * u z) c R := by
    apply ContinuousOn.circleIntegrable hR.le
    exact continuousOn_const.mul hu_sphere
  have hmono_low : Real.circleAverage (fun z : ℂ => L * u z) c R ≤
      Real.circleAverage (fun z : ℂ => poissonKernel c w z * u z) c R := by
    apply Real.circleAverage_mono (f₁ := fun z : ℂ => L * u z)
      (f₂ := fun z : ℂ => poissonKernel c w z * u z)
    · exact hint_Lu
    · exact hint_ku
    · intro z hz
      have hz' : z ∈ Metric.sphere c R := by simpa [abs_of_pos hR] using hz
      exact mul_le_mul_of_nonneg_right (poissonKernel_bounds (c := c) (w := w) (R := R) hw hz').1
        (hu_nonneg z hz')
  have hmono_up : Real.circleAverage (fun z : ℂ => poissonKernel c w z * u z) c R ≤
      Real.circleAverage (fun z : ℂ => U * u z) c R := by
    apply Real.circleAverage_mono (f₁ := fun z : ℂ => poissonKernel c w z * u z)
      (f₂ := fun z : ℂ => U * u z)
    · exact hint_ku
    · exact hint_Uu
    · intro z hz
      have hz' : z ∈ Metric.sphere c R := by simpa [abs_of_pos hR] using hz
      exact mul_le_mul_of_nonneg_right (poissonKernel_bounds (c := c) (w := w) (R := R) hw hz').2
        (hu_nonneg z hz')
  have havg_Lu : Real.circleAverage (fun z : ℂ => L * u z) c R = L * u c := by
    have hsm := Real.circleAverage_fun_smul (a := L) (f := u) (c := c) (R := R)
    simpa [smul_eq_mul, hmean] using hsm
  have havg_Uu : Real.circleAverage (fun z : ℂ => U * u z) c R = U * u c := by
    have hsm := Real.circleAverage_fun_smul (a := U) (f := u) (c := c) (R := R)
    simpa [smul_eq_mul, hmean] using hsm
  have havg_ku : Real.circleAverage (fun z : ℂ => poissonKernel c w z * u z) c R = u w := by
    have hself := diskPoissonIntegral_eq_self (c := c) (R := R) hR hu_harm hu_cont hw
    simpa [diskPoissonIntegral] using hself
  constructor
  · calc
      L * u c = Real.circleAverage (fun z : ℂ => L * u z) c R := havg_Lu.symm
      _ ≤ Real.circleAverage (fun z : ℂ => poissonKernel c w z * u z) c R := hmono_low
      _ = u w := havg_ku
  · calc
      u w = Real.circleAverage (fun z : ℂ => poissonKernel c w z * u z) c R := havg_ku.symm
      _ ≤ Real.circleAverage (fun z : ℂ => U * u z) c R := hmono_up
      _ = U * u c := havg_Uu

private lemma tendsto_diskPoissonIntegral_of_tendstoUniformlyOn
    {c : ℂ} {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : w ∈ Metric.ball c R)
    {F : ℕ → ℂ → ℝ} {f : ℂ → ℝ}
    (hF_cont : ∀ n, ContinuousOn (F n) (Metric.sphere c R))
    (hf_cont : ContinuousOn f (Metric.sphere c R))
    (htend : TendstoUniformlyOn F f atTop (Metric.sphere c R)) :
    Tendsto (fun n => diskPoissonIntegral c R (F n) w) atTop
      (nhds (diskPoissonIntegral c R f w)) := by
  have hker_cont : ContinuousOn (fun z : ℂ => poissonKernel c w z) (Metric.sphere c R) :=
    continuousOn_poissonKernel_sphere hR hw
  obtain ⟨K0, hK0⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn hker_cont
  let K : ℝ := max K0 0
  have hK_nonneg : 0 ≤ K := le_max_right K0 0
  have hK_bound : ∀ z ∈ Metric.sphere c R, |poissonKernel c w z| ≤ K := by
    intro z hz
    have h1 : ‖poissonKernel c w z‖ ≤ K0 := hK0 z hz
    have h2 : |poissonKernel c w z| ≤ K0 := by simpa [Real.norm_eq_abs] using h1
    exact h2.trans (le_max_left K0 0)
  have hKpos : 0 < K + 1 := by linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall := (Metric.tendstoUniformlyOn_iff.mp htend) (ε / (K + 1)) (div_pos hε hKpos)
  filter_upwards [hsmall] with n hn
  have hint_Fn : CircleIntegrable (fun z : ℂ => poissonKernel c w z * F n z) c R := by
    apply ContinuousOn.circleIntegrable hR.le
    exact hker_cont.mul (hF_cont n)
  have hint_f : CircleIntegrable (fun z : ℂ => poissonKernel c w z * f z) c R := by
    apply ContinuousOn.circleIntegrable hR.le
    exact hker_cont.mul hf_cont
  have hdiff_eq : diskPoissonIntegral c R (F n) w - diskPoissonIntegral c R f w =
      Real.circleAverage (fun z : ℂ => poissonKernel c w z * (F n z - f z)) c R := by
    unfold diskPoissonIntegral
    rw [← Real.circleAverage_sub hint_Fn hint_f]
    apply Real.circleAverage_congr_sphere
    intro z _
    simp only [Pi.sub_apply]
    ring
  have hdiff_abs : |diskPoissonIntegral c R (F n) w - diskPoissonIntegral c R f w| ≤
      Real.circleAverage (fun z : ℂ => |poissonKernel c w z * (F n z - f z)|) c R := by
    rw [hdiff_eq]
    calc
      |Real.circleAverage (fun z : ℂ => poissonKernel c w z * (F n z - f z)) c R|
          ≤ Real.circleAverage
              |(fun z : ℂ => poissonKernel c w z * (F n z - f z))| c R :=
            Real.abs_circleAverage_le_circleAverage_abs
      _ = Real.circleAverage
          (fun z : ℂ => |poissonKernel c w z * (F n z - f z)|) c R := by
            apply Real.circleAverage_congr_sphere
            intro z _
            rfl
  have hpoint : ∀ z ∈ Metric.sphere c R,
      |poissonKernel c w z * (F n z - f z)| ≤ K * (ε / (K + 1)) := by
    intro z hz
    have hdist : dist (f z) (F n z) < ε / (K + 1) := hn z hz
    have hdiff_lt : |F n z - f z| < ε / (K + 1) := by
      rw [abs_sub_comm]
      simpa [Real.dist_eq] using hdist
    rw [abs_mul]
    exact mul_le_mul (hK_bound z hz) hdiff_lt.le (abs_nonneg _) hK_nonneg
  have hfun_abs : ContinuousOn
      (fun z : ℂ => |poissonKernel c w z * (F n z - f z)|) (Metric.sphere c R) :=
    continuous_abs.comp_continuousOn
      (hker_cont.mul ((hF_cont n).sub hf_cont))
  have hint_abs : CircleIntegrable
      (fun z : ℂ => |poissonKernel c w z * (F n z - f z)|) c R :=
    hfun_abs.circleIntegrable hR.le
  have havg_le : Real.circleAverage
      (fun z : ℂ => |poissonKernel c w z * (F n z - f z)|) c R ≤
      K * (ε / (K + 1)) := by
    apply Real.circleAverage_mono_on_of_le_circle
      (f := fun z : ℂ => |poissonKernel c w z * (F n z - f z)|)
      (a := K * (ε / (K + 1)))
      (c := c) (R := R)
    · exact hint_abs
    · intro z hz
      exact hpoint z (by simpa [abs_of_pos hR] using hz)
  have hKmul_lt : K * (ε / (K + 1)) < ε := by
    have hKlt : K < K + 1 := lt_add_one K
    have hmul := mul_lt_mul_of_pos_right hKlt (div_pos hε hKpos)
    have hsimp : (K + 1) * (ε / (K + 1)) = ε := by
      field_simp [ne_of_gt hKpos]
    linarith
  have hdiff_lt : |diskPoissonIntegral c R (F n) w - diskPoissonIntegral c R f w| < ε :=
    lt_of_le_of_lt (le_trans hdiff_abs havg_le) hKmul_lt
  simpa [Real.dist_eq] using hdiff_lt

theorem harmonicOnNhd_of_tendstoLocallyUniformlyOn {U : Set ℂ} (hU : IsOpen U)
    {F : ℕ → ℂ → ℝ} {u : ℂ → ℝ}
    (hF : ∀ n, InnerProductSpace.HarmonicOnNhd (F n) U)
    (htend : TendstoLocallyUniformlyOn F u atTop U) :
    InnerProductSpace.HarmonicOnNhd u U := by
  intro x hx
  rcases Metric.isOpen_iff.mp hU x hx with ⟨ε, hεpos, hball⟩
  let R : ℝ := ε / 2
  have hR : 0 < R := half_pos hεpos
  have hclosed_sub : Metric.closedBall x R ⊆ U := by
    intro y hy
    apply hball
    rw [Metric.mem_ball]
    have hy' : dist y x ≤ R := Metric.mem_closedBall.mp hy
    dsimp [R] at hy' ⊢
    linarith
  have hsphere_sub : Metric.sphere x R ⊆ U :=
    (Metric.sphere_subset_closedBall).trans hclosed_sub
  have hloc_sphere : TendstoLocallyUniformlyOn F u atTop (Metric.sphere x R) :=
    htend.mono hsphere_sub
  have hunif_sphere : TendstoUniformlyOn F u atTop (Metric.sphere x R) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_sphere x R)).mp hloc_sphere
  have hF_cont_sphere : ∀ n, ContinuousOn (F n) (Metric.sphere x R) := by
    intro n
    exact ((hF n).continuousOn).mono hsphere_sub
  have hu_cont_sphere : ContinuousOn u (Metric.sphere x R) :=
    hunif_sphere.continuousOn (Filter.Frequently.of_forall hF_cont_sphere)
  have hFn_repro : ∀ n, ∀ w ∈ Metric.ball x R,
      diskPoissonIntegral x R (F n) w = F n w := by
    intro n w hw
    exact diskPoissonIntegral_eq_self (c := x) (R := R) hR
      ((hF n).mono (Metric.ball_subset_closedBall.trans hclosed_sub))
      (((hF n).continuousOn).mono hclosed_sub) hw
  have hu_eq_pi : ∀ w ∈ Metric.ball x R,
      u w = diskPoissonIntegral x R u w := by
    intro w hw
    have hwU : w ∈ U := hclosed_sub (Metric.ball_subset_closedBall hw)
    have hpt_tend : Tendsto (fun n => F n w) atTop (nhds (u w)) :=
      htend.tendsto_at hwU
    have hpi_tend : Tendsto (fun n => diskPoissonIntegral x R (F n) w) atTop
        (nhds (diskPoissonIntegral x R u w)) :=
      tendsto_diskPoissonIntegral_of_tendstoUniformlyOn (c := x) (R := R) hR hw
        hF_cont_sphere hu_cont_sphere hunif_sphere
    have hseq : (fun n => diskPoissonIntegral x R (F n) w) = fun n => F n w := by
      funext n
      exact hFn_repro n w hw
    rw [hseq] at hpi_tend
    exact tendsto_nhds_unique hpt_tend hpi_tend
  have hEq_nhds : u =ᶠ[nhds x] diskPoissonIntegral x R u := by
    filter_upwards [Metric.ball_mem_nhds x hR] with w hw
    exact hu_eq_pi w hw
  have hHarmPi : InnerProductSpace.HarmonicAt (diskPoissonIntegral x R u) x :=
    harmonicOnNhd_diskPoissonIntegral (c := x) (R := R) hR hu_cont_sphere
      x (Metric.mem_ball_self hR)
  exact (InnerProductSpace.harmonicAt_congr_nhds hEq_nhds).mpr hHarmPi

end RiemannSurface.DiskPoisson

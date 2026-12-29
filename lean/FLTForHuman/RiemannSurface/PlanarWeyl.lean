/-
  PlanarWeyl.lean

  The planar Weyl lemma for the `∂̄`-operator on an arbitrary open set `D ⊆ ℂ`.

  Main results: `PlanarWeyl.planar_weyl` and `PlanarWeyl.planar_weyl_unique`.
-/
module

public import FLTForHuman.RiemannSurface.PlanarDbarDisk
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

open Complex MeasureTheory Metric Filter Topology
open scoped BoundedContinuousFunction ENNReal NNReal Convolution Real Pointwise

set_option backward.isDefEq.respectTransparency false

namespace PlanarWeyl

/-! ### Sup norm and bounded continuous functions -/

/-- The uniform (sup) norm of a complex-valued function on `ℂ`. -/
noncomputable def supNorm (g : ℂ → ℂ) : ℝ := ⨆ z, ‖g z‖

lemma bddAbove_range_norm_of_hasCompactSupport {g : ℂ → ℂ} (hcont : Continuous g)
    (hcomp : HasCompactSupport g) : BddAbove (Set.range fun z => ‖g z‖) := by
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcomp
  exact ⟨C, by rintro _ ⟨z, rfl⟩; exact hC z⟩

lemma le_supNorm_of_bddAbove {g : ℂ → ℂ}
    (hb : BddAbove (Set.range fun z => ‖g z‖)) (z : ℂ) : ‖g z‖ ≤ supNorm g :=
  le_ciSup hb z

lemma norm_le_supNorm {g : ℂ → ℂ} (hcont : Continuous g) (hcomp : HasCompactSupport g)
    (z : ℂ) : ‖g z‖ ≤ supNorm g :=
  le_supNorm_of_bddAbove (bddAbove_range_norm_of_hasCompactSupport hcont hcomp) z

lemma supNorm_nonneg {g : ℂ → ℂ} (hb : BddAbove (Set.range fun z => ‖g z‖)) :
    0 ≤ supNorm g :=
  le_trans (norm_nonneg (g 0)) (le_supNorm_of_bddAbove hb 0)

/-- A smooth compactly-supported function, viewed as a bounded continuous function. -/
noncomputable def toBCF (g : ℂ → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hs : HasCompactSupport g) : ℂ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup g hg.continuous (supNorm g)
    (fun z => norm_le_supNorm hg.continuous hs z)

@[simp] lemma toBCF_coe (g : ℂ → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hs : HasCompactSupport g) (z : ℂ) :
    (toBCF g hg hs : ℂ → ℂ) z = g z := rfl

lemma norm_toBCF (g : ℂ → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hs : HasCompactSupport g) :
    ‖toBCF g hg hs‖ = supNorm g := by
  rw [BoundedContinuousFunction.norm_eq_iSup_norm]
  rfl

lemma toBCF_congr (g : ℂ → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hs₁ hs₂ : HasCompactSupport g) :
    toBCF g hg hs₁ = toBCF g hg hs₂ :=
  BoundedContinuousFunction.ext fun _ => rfl

/-! ### A fixed radial tent function and its rescalings -/

/-- The unnormalised radial tent function `x ↦ max 0 (2 - ‖x‖)` on `ℂ`. -/
noncomputable def tentR (x : ℂ) : ℝ := max 0 (2 - ‖x‖)

lemma continuous_tentR : Continuous tentR := by
  unfold tentR
  fun_prop

lemma tentR_nonneg (x : ℂ) : 0 ≤ tentR x := le_max_left _ _

lemma tentR_eq_zero_of_ge {x : ℂ} (hx : 2 ≤ ‖x‖) : tentR x = 0 := by
  unfold tentR
  exact max_eq_left (by linarith)

lemma tentR_ge_one_of_mem_closedBall {x : ℂ} (hx : x ∈ Metric.closedBall (0 : ℂ) 1) :
    1 ≤ tentR x := by
  unfold tentR
  have hx' : ‖x‖ ≤ 1 := by simpa using hx
  have h : 1 ≤ 2 - ‖x‖ := by linarith
  exact le_trans h (le_max_right _ _)

lemma hasCompactSupport_tentR : HasCompactSupport tentR := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2)
  intro x hx
  apply tentR_eq_zero_of_ge
  by_contra h
  push Not at h
  exact hx (Metric.mem_closedBall.mpr (by simpa using h.le))

noncomputable def tentNorm : ℝ := ∫ x : ℂ, tentR x ∂volume

lemma tentNorm_pos : 0 < tentNorm := by
  have hint : Integrable tentR volume :=
    continuous_tentR.integrable_of_hasCompactSupport hasCompactSupport_tentR
  let ind : ℂ → ℝ := (Metric.closedBall (0 : ℂ) 1).indicator (fun _ => (1 : ℝ))
  have hIndInt : Integrable ind volume := by
    have hfin : volume (Metric.closedBall (0 : ℂ) 1) < ∞ :=
      measure_closedBall_lt_top (μ := volume) (x := (0 : ℂ)) (r := (1 : ℝ))
    have hball : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (Metric.closedBall (0 : ℂ) 1) volume :=
      integrableOn_const hfin.ne
    exact hball.integrable_indicator measurableSet_closedBall
  have hmono : ind ≤ tentR := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : ℂ) 1
    · have h1 : ind x = 1 := by simp [ind, hx]
      rw [h1]
      exact tentR_ge_one_of_mem_closedBall hx
    · have h0 : ind x = 0 := by simp [ind, hx]
      rw [h0]
      exact tentR_nonneg x
  have hle : ∫ x : ℂ, ind x ∂volume ≤ tentNorm := by
    exact integral_mono_ae hIndInt hint (Filter.Eventually.of_forall hmono)
  have hval : ∫ x : ℂ, ind x ∂volume = volume.real (Metric.closedBall (0 : ℂ) 1) := by
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def]
  have hpos : 0 < volume.real (Metric.closedBall (0 : ℂ) 1) := by
    rw [measureReal_def]
    refine ENNReal.toReal_pos ?_ ?_
    · exact (Metric.measure_closedBall_pos volume (0 : ℂ) zero_lt_one).ne'
    · exact ne_of_lt (measure_closedBall_lt_top (μ := volume) (x := (0 : ℂ)) (r := (1 : ℝ)))
  rw [hval] at hle
  exact lt_of_lt_of_le hpos hle

/-- The normalised radial tent bump on `ℂ`, with integral `1` and support in `ball 0 2`. -/
noncomputable def psi (x : ℂ) : ℂ := ((tentR x / tentNorm : ℝ) : ℂ)

lemma psi_continuous : Continuous psi :=
  Complex.ofRealCLM.continuous.comp (continuous_tentR.div_const tentNorm)

lemma psi_support_subset : Function.support psi ⊆ Metric.ball (0 : ℂ) 2 := by
  intro x hx
  rw [Function.mem_support] at hx
  by_contra h
  have hnorm : 2 ≤ ‖x‖ := by
    rw [Metric.mem_ball, dist_zero_right] at h; exact le_of_not_gt h
  have hzero : tentR x = 0 := tentR_eq_zero_of_ge hnorm
  apply hx
  simp [psi, hzero]

lemma psi_tsupport_subset : tsupport psi ⊆ Metric.closedBall (0 : ℂ) 2 := by
  apply closure_minimal (psi_support_subset.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall

lemma psi_hasCompactSupport : HasCompactSupport psi := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2) ?_
  intro x hx
  by_contra h
  exact hx (psi_tsupport_subset (subset_closure (Function.mem_support.mpr h)))

lemma integral_psi : ∫ x : ℂ, psi x ∂volume = 1 := by
  have hR : ∫ x : ℂ, (tentR x : ℂ) ∂volume = (tentNorm : ℂ) := by
    rw [tentNorm, integral_complex_ofReal]
  calc
    ∫ x : ℂ, psi x ∂volume
        = ∫ x : ℂ, (tentNorm : ℂ)⁻¹ * (tentR x : ℂ) ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          simp only [psi, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
          ring
    _ = (tentNorm : ℂ)⁻¹ * ∫ x : ℂ, (tentR x : ℂ) ∂volume := by
          rw [integral_const_mul]
    _ = (tentNorm : ℂ)⁻¹ * (tentNorm : ℂ) := by rw [hR]
    _ = 1 := by
          have hne : (tentNorm : ℂ) ≠ 0 := by exact_mod_cast tentNorm_pos.ne'
          field_simp

/-- The radial profile of `ψ`, as a function of the radius. -/
noncomputable def psiProfile (r : ℝ) : ℂ := ((max 0 (2 - r) / tentNorm : ℝ) : ℂ)

lemma psi_eq_profile_polar (p : ℝ × ℝ) (hp : 0 < p.1) :
    psi (Complex.polarCoord.symm p) = psiProfile p.1 := by
  simp [psi, psiProfile, tentR, Complex.norm_polarCoord_symm, abs_of_pos hp]

lemma psiProfile_eq_zero_of_two_le {r : ℝ} (hr : 2 ≤ r) : psiProfile r = 0 := by
  unfold psiProfile
  have h : 2 - r ≤ 0 := by linarith
  rw [max_eq_left h]
  simp

/-- The rescaled radial bump `ψ_r(x) = r⁻² ψ(x/r)`; it has integral `1` and support in
`closedBall 0 (2r)`. -/
noncomputable def psiR (r : ℝ) (x : ℂ) : ℂ := ((r ^ 2)⁻¹ : ℝ) • psi (r⁻¹ • x)

lemma psiR_continuous (r : ℝ) : Continuous (psiR r) := by
  unfold psiR
  exact (continuous_const (y := ((r ^ 2)⁻¹ : ℝ))).smul
    (psi_continuous.comp ((continuous_const (y := (r⁻¹ : ℝ))).smul continuous_id))

lemma psiR_support_subset {r : ℝ} (hr : 0 < r) :
    Function.support (psiR r) ⊆ Metric.ball (0 : ℂ) (2 * r) := by
  intro x hx
  rw [Function.mem_support] at hx
  have hxpsi : psi (r⁻¹ • x) ≠ 0 := by
    intro h
    exact hx (by unfold psiR; rw [h, smul_zero])
  have hmem := psi_support_subset hxpsi
  rw [Metric.mem_ball, dist_zero_right] at hmem ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)] at hmem
  have h : r⁻¹ * ‖x‖ < 2 := by simpa [div_eq_inv_mul] using hmem
  have h2 := mul_lt_mul_of_pos_left h hr
  have e1 : r * (r⁻¹ * ‖x‖) = ‖x‖ := by field_simp [hr.ne']
  have e2 : r * 2 = 2 * r := by ring
  rwa [e1, e2] at h2

lemma psiR_support_subset_abs (r : ℝ) :
    Function.support (psiR r) ⊆ Metric.ball (0 : ℂ) (2 * |r|) := by
  intro x hx
  rw [Function.mem_support] at hx
  have hr : r ≠ 0 := by
    intro h; apply hx; simp [psiR, h]
  have hxpsi : psi (r⁻¹ • x) ≠ 0 := by
    intro h
    exact hx (by unfold psiR; rw [h, smul_zero])
  have hmem := psi_support_subset hxpsi
  rw [Metric.mem_ball, dist_zero_right] at hmem ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_inv] at hmem
  have habs : 0 < |r| := abs_pos.mpr hr
  have h1 : |r|⁻¹ * ‖x‖ < 2 := hmem
  have h2 := mul_lt_mul_of_pos_left h1 habs
  have e1 : |r| * (|r|⁻¹ * ‖x‖) = ‖x‖ := by field_simp [habs.ne']
  have e2 : |r| * 2 = 2 * |r| := by ring
  rwa [e1, e2] at h2

lemma psiR_tsupport_subset_abs (r : ℝ) :
    tsupport (psiR r) ⊆ Metric.closedBall (0 : ℂ) (2 * |r|) := by
  apply closure_minimal ((psiR_support_subset_abs r).trans Metric.ball_subset_closedBall)
    Metric.isClosed_closedBall

lemma psiR_tsupport_subset {r : ℝ} (hr : 0 < r) :
    tsupport (psiR r) ⊆ Metric.closedBall (0 : ℂ) (2 * r) := by
  simpa [abs_of_pos hr] using psiR_tsupport_subset_abs r

lemma psiR_hasCompactSupport (r : ℝ) : HasCompactSupport (psiR r) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (2 * |r|)) ?_
  intro x hx
  by_contra h
  exact hx (psiR_tsupport_subset_abs r (subset_closure (Function.mem_support.mpr h)))

lemma integral_psiR {r : ℝ} (hr : 0 < r) : ∫ x : ℂ, psiR r x ∂volume = 1 := by
  have hscale' : ∫ x : ℂ, psi (r⁻¹ • x) ∂volume = (r ^ 2) • ∫ x : ℂ, psi x ∂volume := by
    have h := MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg volume (psi : ℂ → ℂ)
      (le_of_lt hr)
    simpa [Complex.finrank_real_complex] using h
  calc
    ∫ x : ℂ, psiR r x ∂volume
        = ∫ x : ℂ, ((r ^ 2)⁻¹ : ℝ) • psi (r⁻¹ • x) ∂volume := rfl
    _ = ((r ^ 2)⁻¹ : ℝ) • ∫ x : ℂ, psi (r⁻¹ • x) ∂volume := by
          rw [integral_smul]
    _ = ((r ^ 2)⁻¹ : ℝ) • ((r ^ 2) • ∫ x : ℂ, psi x ∂volume) := by rw [hscale']
    _ = ((r ^ 2)⁻¹ * r ^ 2) • (∫ x : ℂ, psi x ∂volume) := by rw [smul_smul]
    _ = 1 := by
          rw [integral_psi]
          have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
          simp [hr2]

/-- The family of normalised smooth bumps concentrating at `0`: `rIn = ε_n`, `rOut = 2 ε_n`. -/
noncomputable def eps (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹

lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

lemma eps_le_one (n : ℕ) : eps n ≤ 1 := by
  unfold eps
  exact inv_le_one_of_one_le₀ (by norm_num)

lemma eps_tendsto_zero : Tendsto eps atTop (𝓝 (0 : ℝ)) := by
  unfold eps
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

lemma two_eps_tendsto_zero : Tendsto (fun n => 2 * eps n) atTop (𝓝 (0 : ℝ)) := by
  simpa using (eps_tendsto_zero.const_mul (2 : ℝ))

noncomputable def chiBump (n : ℕ) : ContDiffBump (0 : ℂ) where
  rIn := eps n
  rOut := 2 * eps n
  rIn_pos := eps_pos n
  rIn_lt_rOut := by linarith [eps_pos n]

noncomputable def rho (n : ℕ) : ℂ → ℝ := (chiBump n).normed volume

/-- The smooth real bump `ρ_n`, coerced to `ℂ`-valued functions. -/
noncomputable def chi (n : ℕ) : ℂ → ℂ := fun x => ((rho n x : ℝ) : ℂ)

lemma chi_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (chi n) :=
  Complex.ofRealCLM.contDiff.comp (chiBump n).contDiff_normed

lemma chi_hasCompactSupport (n : ℕ) : HasCompactSupport (chi n) := by
  refine (show chi n = (fun t : ℝ => (t : ℂ)) ∘ rho n from rfl) ▸ ?_
  exact (chiBump n).hasCompactSupport_normed.comp_left (by simp)

lemma chi_support (n : ℕ) : Function.support (chi n) = Metric.ball (0 : ℂ) (2 * eps n) := by
  have hsupp := (chiBump n).support_normed_eq (μ := volume)
  ext x
  have hx := Set.ext_iff.mp hsupp x
  have hout : (chiBump n).rOut = 2 * eps n := rfl
  simpa [Function.mem_support, chi, rho, hout] using hx

lemma chi_tsupport (n : ℕ) : tsupport (chi n) = Metric.closedBall (0 : ℂ) (2 * eps n) := by
  rw [tsupport, chi_support n, closure_ball _ (mul_ne_zero (by norm_num) (eps_pos n).ne')]

lemma chi_integral (n : ℕ) : ∫ x : ℂ, chi n x ∂volume = 1 := by
  have hreal : ∫ x : ℂ, rho n x ∂volume = 1 := (chiBump n).integral_normed (μ := volume)
  calc
    ∫ x : ℂ, chi n x ∂volume
        = ∫ x : ℂ, (rho n x : ℂ) ∂volume := rfl
    _ = ((∫ x : ℂ, rho n x ∂volume : ℝ) : ℂ) := by rw [integral_complex_ofReal]
    _ = 1 := by rw [hreal]; simp


/-! ### The mean-value property against a radial bump -/

lemma circleMap_eq_polar (z : ℂ) (r θ : ℝ) :
    circleMap z r θ = z + (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I) := by
  rw [circleMap, Complex.exp_ofReal_mul_I]

/-- **Circle mean value (interval-integral form).** For a holomorphic function on `ball z R`
and `0 < r < R`, the integral over `θ ∈ (-π, π)` of `f` on the circle of radius `r` around
`z` equals `2π f z`. -/
lemma integral_circle_Ioo {f : ℂ → ℂ} {z : ℂ} {r R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball z R)) (hr0 : 0 < r) (hrR : r < R) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        f (z + (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) ∂volume
      = (2 * (Real.pi : ℂ)) * f z := by
  -- `f` is continuous on the closed disk and holomorphic on its interior.
  have hf_cl : ContinuousOn f (Metric.closedBall z r) :=
    hf.continuousOn.mono (Metric.closedBall_subset_ball hrR)
  have hf_ball : DifferentiableOn ℂ f (Metric.ball z r) :=
    hf.mono (Metric.ball_subset_ball hrR.le)
  have hDiff : DiffContOnCl ℂ f (Metric.ball z r) := by
    refine ⟨hf_ball, ?_⟩
    simpa [closure_ball z hr0.ne'] using hf_cl
  have hDiff' : DiffContOnCl ℂ f (Metric.ball z |r|) := by
    simpa [abs_of_pos hr0] using hDiff
  have hcircle : Real.circleAverage f z r = f z := DiffContOnCl.circleAverage hDiff' 
  -- The circle integral over `(0, 2π)` equals `2π f z`.
  have hInt0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      f (circleMap z r θ) ∂volume = (2 * Real.pi : ℝ) • f z := by
    have hdef := Real.circleAverage_def (f := f) (c := z) (R := r)
    rw [hcircle] at hdef
    -- hdef : f z = (2π)⁻¹ • ∫_0^{2π} f(circleMap z r θ)
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    calc
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap z r θ) ∂volume
          = (2 * Real.pi : ℝ) • ((2 * Real.pi : ℝ)⁻¹ •
              ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap z r θ) ∂volume) := by
            rw [smul_smul, mul_inv_cancel₀ h2pi, one_smul]
      _ = (2 * Real.pi : ℝ) • f z := by rw [← hdef]
  -- Shift the integration interval from `(-π, π)` to `(0, 2π)` by periodicity.
  have hper : Function.Periodic (fun θ : ℝ => f (circleMap z r θ)) (2 * Real.pi) := by
    intro θ
    show f (circleMap z r (θ + 2 * Real.pi)) = f (circleMap z r θ)
    rw [periodic_circleMap z r θ]
  have hshift : ∫ θ in (-Real.pi)..Real.pi, f (circleMap z r θ) ∂volume
      = ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap z r θ) ∂volume := by
    have h := hper.intervalIntegral_add_eq (0 : ℝ) (-Real.pi)
    rw [show (0 : ℝ) + 2 * Real.pi = 2 * Real.pi by ring,
      show (-Real.pi) + 2 * Real.pi = Real.pi by ring] at h
    exact h.symm
  -- Convert `Ioo (-π) π` to the interval integral.
  have hIoo : ∫ θ in Set.Ioo (-Real.pi) Real.pi, f (circleMap z r θ) ∂volume
      = ∫ θ in (-Real.pi)..Real.pi, f (circleMap z r θ) ∂volume := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  -- Replace the circle parametrisation by the polar expression.
  have hcongr : ∀ θ : ℝ, f (z + (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I))
      = f (circleMap z r θ) := by
    intro θ; rw [circleMap_eq_polar]
  calc
    ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        f (z + (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) ∂volume
        = ∫ θ in Set.Ioo (-Real.pi) Real.pi, f (circleMap z r θ) ∂volume := by
          apply integral_congr_ae
          filter_upwards with θ
          exact hcongr θ
    _ = ∫ θ in (-Real.pi)..Real.pi, f (circleMap z r θ) ∂volume := hIoo
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap z r θ) ∂volume := hshift
    _ = (2 * Real.pi : ℝ) • f z := hInt0
    _ = (2 * (Real.pi : ℂ)) * f z := by rw [Complex.real_smul]; push_cast; ring


/-- **Polar/Fubini computation for a radial profile.**  For a continuous profile `φ` with
compact support in the radius (`φ r = 0` for `r ≥ 2`), the polar-coordinate integral of
`p ↦ (p.1 : ℂ) * φ p.1` over the polar target equals the iterated radial integral. -/
lemma integral_polar_radial {φ : ℝ → ℂ} (hcont : Continuous φ)
    (hsupp : ∀ r, 2 ≤ r → φ r = 0) :
    ∫ p in Complex.polarCoord.target, (p.1 : ℂ) * φ p.1 ∂volume
      = ∫ r in Set.Ioi (0 : ℝ), (2 * (Real.pi : ℂ)) * ((r : ℂ) * φ r) ∂volume := by
  let H : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * φ p.1
  have hHcont : Continuous H := by
    dsimp [H]
    fun_prop
  let Kbox : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (-Real.pi) Real.pi
  have hKbox : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
  have hH_int_K : IntegrableOn H Kbox volume :=
    hHcont.continuousOn.integrableOn_compact hKbox
  have hsub : Complex.polarCoord.target ∩ Function.support H ⊆ Kbox := by
    intro p hp
    rcases hp with ⟨hpT, hpS⟩
    simp only [Complex.polarCoord_target, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo] at hpT
    obtain ⟨hp1, hp2⟩ := hpT
    have hpH : H p ≠ 0 := Function.mem_support.mp hpS
    have hφ : φ p.1 ≠ 0 := by
      intro h; apply hpH; simp [H, h]
    have hp1_lt : p.1 < 2 := by
      by_contra h
      push Not at h
      exact hφ (hsupp p.1 h)
    exact ⟨⟨le_of_lt hp1, le_of_lt hp1_lt⟩, ⟨le_of_lt hp2.1, le_of_lt hp2.2⟩⟩
  have hH_int_target : IntegrableOn H Complex.polarCoord.target volume :=
    IntegrableOn.of_inter_support (Complex.polarCoord.open_target.measurableSet)
      (hH_int_K.mono_set hsub)
  have hH_int_prod : IntegrableOn H
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
    simpa [Complex.polarCoord_target] using hH_int_target
  have hInner : ∀ r ∈ Set.Ioi (0 : ℝ),
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, H (r, θ) ∂volume
        = (2 * (Real.pi : ℂ)) * ((r : ℂ) * φ r) := by
    intro r hr
    have hconst : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
        H (r, θ) = (r : ℂ) * φ r := by
      intro θ hθ; simp [H]
    rw [setIntegral_congr_fun (μ := volume) measurableSet_Ioo hconst]
    rw [setIntegral_const]
    have hvol : volume.real (Set.Ioo (-Real.pi) Real.pi) = 2 * Real.pi := by
      rw [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
      ring
    rw [hvol, Complex.real_smul]
    push_cast
    ring
  calc
    ∫ p in Complex.polarCoord.target, (p.1 : ℂ) * φ p.1 ∂volume
        = ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, H p
            ∂(volume.prod volume) := by
          rw [← MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
          change ∫ p in Complex.polarCoord.target, H p ∂volume = _
          rw [Complex.polarCoord_target]
    _ = ∫ r in Set.Ioi (0 : ℝ),
          ∫ θ in Set.Ioo (-Real.pi) Real.pi, H (r, θ) ∂volume ∂volume := by
          exact setIntegral_prod H hH_int_prod
    _ = ∫ r in Set.Ioi (0 : ℝ),
          (2 * (Real.pi : ℂ)) * ((r : ℂ) * φ r) ∂volume := by
          exact setIntegral_congr_fun (μ := volume) measurableSet_Ioi hInner

lemma integral_psiProfile_polar :
    ∫ r in Set.Ioi (0 : ℝ), (2 * (Real.pi : ℂ)) * ((r : ℂ) * psiProfile r) ∂volume = 1 := by
  have hcont : Continuous psiProfile := by
    unfold psiProfile
    fun_prop
  have hsupp : ∀ r, 2 ≤ r → psiProfile r = 0 := fun r hr => psiProfile_eq_zero_of_two_le hr
  have hrad := integral_polar_radial hcont hsupp
  have hpolar : ∫ p in Complex.polarCoord.target,
      (p.1 : ℂ) * psiProfile p.1 ∂volume = 1 := by
    have hpolar' : ∫ p in Complex.polarCoord.target,
        p.1 • psi (Complex.polarCoord.symm p) ∂volume = 1 := by
      have h := Complex.integral_comp_polarCoord_symm (psi : ℂ → ℂ)
      have h' : ∫ p in Complex.polarCoord.target,
          p.1 • psi (Complex.polarCoord.symm p) ∂volume
            = ∫ y : ℂ, psi y ∂volume := by
        simpa [Complex.polarCoord_target] using h
      rw [h', integral_psi]
    calc
      ∫ p in Complex.polarCoord.target, (p.1 : ℂ) * psiProfile p.1 ∂volume
          = ∫ p in Complex.polarCoord.target,
              p.1 • psi (Complex.polarCoord.symm p) ∂volume := by
            apply setIntegral_congr_fun (μ := volume)
              Complex.polarCoord.open_target.measurableSet
            intro p hp
            have hp0 : 0 < p.1 := by
              have := hp; rw [Complex.polarCoord_target] at this; exact this.1
            change (p.1 : ℂ) * psiProfile p.1
              = p.1 • psi (Complex.polarCoord.symm p)
            rw [Complex.real_smul, psi_eq_profile_polar p hp0]
      _ = 1 := hpolar'
  rw [← hrad]
  exact hpolar

/-- **Mean value with the fixed radial tent bump.**  If `f` is holomorphic on `ball z R`
with `R > 2`, then `∫ f(z+y) ψ(y) dy = f z`. -/
lemma integral_mul_psi_eq {f : ℂ → ℂ} {z : ℂ} {R : ℝ}
    (hR : 2 < R) (hf : DifferentiableOn ℂ f (Metric.ball z R)) :
    ∫ y : ℂ, f (z + y) * psi y ∂volume = f z := by
  let F : ℂ → ℂ := fun y => f (z + y) * psi y
  obtain ⟨R', h2R', hR'R⟩ := exists_between hR
  -- Integrability of `F` on all of `ℂ` via a compact support argument.
  have hmap : Set.MapsTo (fun y : ℂ => z + y) (Metric.closedBall (0 : ℂ) R')
      (Metric.ball z R) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    rw [Metric.mem_ball, dist_eq_norm]
    have : ‖y‖ < R := lt_of_le_of_lt hy hR'R
    simpa using this
  have hcomp : ContinuousOn (fun y : ℂ => f (z + y)) (Metric.closedBall (0 : ℂ) R') :=
    hf.continuousOn.comp (by fun_prop) hmap
  have hFcontOn : ContinuousOn F (Metric.closedBall (0 : ℂ) R') :=
    hcomp.mul psi_continuous.continuousOn
  have hFintOn : IntegrableOn F (Metric.closedBall (0 : ℂ) R') volume :=
    hFcontOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R')
  have hF_zero_out : ∀ y, y ∉ Metric.closedBall (0 : ℂ) R' → F y = 0 := by
    intro y hy
    have hgt : R' < ‖y‖ := by
      by_contra h
      push Not at h
      exact hy (Metric.mem_closedBall.mpr (by simpa using h))
    have hpsi0 : psi y = 0 := by
      have ht : tentR y = 0 :=
        tentR_eq_zero_of_ge (le_trans (le_of_lt h2R') (le_of_lt hgt))
      simp [psi, ht]
    simp [F, hpsi0]
  have hFint : Integrable F volume :=
    hFintOn.integrable_of_forall_notMem_eq_zero hF_zero_out
  -- Polar coordinates and Fubini.
  have hpolarF : ∫ p in Complex.polarCoord.target,
      p.1 • F (Complex.polarCoord.symm p) ∂volume = ∫ y : ℂ, F y ∂volume := by
    simpa [Complex.polarCoord_target] using Complex.integral_comp_polarCoord_symm F
  rw [← hpolarF]
  let G : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * F (Complex.polarCoord.symm p)
  have hG_eq : ∀ p : ℝ × ℝ, p.1 • F (Complex.polarCoord.symm p) = G p := by
    intro p; rw [Complex.real_smul]
  have hcongrG : ∫ p in Complex.polarCoord.target,
      p.1 • F (Complex.polarCoord.symm p) ∂volume
        = ∫ p in Complex.polarCoord.target, G p ∂volume := by
    apply setIntegral_congr_fun (μ := volume) Complex.polarCoord.open_target.measurableSet
    intro p hp; exact hG_eq p
  rw [hcongrG]
  -- Integrability of `G` on the polar target.
  have hsymm_cont : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    have hform : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) =
        fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) := by
      funext p; exact Complex.polarCoord_symm_apply p
    rw [hform]; fun_prop
  have hFcontBall2 : ContinuousOn F (Metric.closedBall (0 : ℂ) 2) :=
    hFcontOn.mono (Metric.closedBall_subset_closedBall (le_of_lt h2R'))
  let Kbox : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (-Real.pi) Real.pi
  have hKbox : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
  have hGcontOnK : ContinuousOn G Kbox := by
    have hmapK : Set.MapsTo (fun p : ℝ × ℝ => Complex.polarCoord.symm p) Kbox
        (Metric.closedBall (0 : ℂ) 2) := by
      intro p hp
      simp only [Kbox, Set.mem_prod, Set.mem_Icc] at hp
      change dist (Complex.polarCoord.symm p) 0 ≤ 2
      rw [dist_zero_right, Complex.norm_polarCoord_symm]
      exact abs_le.mpr ⟨by linarith [hp.1.1], hp.1.2⟩
    have hcompK : ContinuousOn (fun p : ℝ × ℝ => F (Complex.polarCoord.symm p)) Kbox :=
      hFcontBall2.comp hsymm_cont.continuousOn hmapK
    have hfirst : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ)) Kbox := by
      fun_prop
    exact hfirst.mul hcompK
  have hGintK : IntegrableOn G Kbox volume :=
    hGcontOnK.integrableOn_compact hKbox
  have hsubK : Complex.polarCoord.target ∩ Function.support G ⊆ Kbox := by
    intro p hp
    rcases hp with ⟨hpT, hpS⟩
    simp only [Complex.polarCoord_target, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo] at hpT
    obtain ⟨hp1, hp2⟩ := hpT
    have hGp : G p ≠ 0 := Function.mem_support.mp hpS
    have hψ : psi (Complex.polarCoord.symm p) ≠ 0 := by
      intro h
      apply hGp
      change (p.1 : ℂ) * (f (z + Complex.polarCoord.symm p) * psi (Complex.polarCoord.symm p)) = 0
      rw [h, mul_zero, mul_zero]
    have hnorm : ‖Complex.polarCoord.symm p‖ < 2 := by
      have hmem := psi_support_subset hψ
      simpa using hmem
    rw [Complex.norm_polarCoord_symm, abs_of_pos hp1] at hnorm
    exact ⟨⟨le_of_lt hp1, le_of_lt hnorm⟩, ⟨le_of_lt hp2.1, le_of_lt hp2.2⟩⟩
  have hGintTarget : IntegrableOn G Complex.polarCoord.target volume :=
    IntegrableOn.of_inter_support (Complex.polarCoord.open_target.measurableSet)
      (hGintK.mono_set hsubK)
  have hGintProd : IntegrableOn G
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
    simpa [Complex.polarCoord_target] using hGintTarget
  -- Rewrite the outer integral using Fubini.
  have hFubini : ∫ p in Complex.polarCoord.target, G p ∂volume
      = ∫ r in Set.Ioi (0 : ℝ),
          ∫ θ in Set.Ioo (-Real.pi) Real.pi, G (r, θ) ∂volume ∂volume := by
    rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
    rw [Complex.polarCoord_target]
    exact setIntegral_prod G hGintProd
  rw [hFubini]
  -- Compute the inner angular integrals.
  have hInner : ∀ r ∈ Set.Ioi (0 : ℝ),
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, G (r, θ) ∂volume
        = ((r : ℂ) * psiProfile r) * ((2 * (Real.pi : ℂ)) * f z) := by
    intro r hr
    have hrpos : 0 < r := hr
    have hθcongr : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
        G (r, θ) = ((r : ℂ) * psiProfile r) *
          f (z + (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) := by
      intro θ hθ
      have hpsi : psi ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) = psiProfile r := by
        have h1 := psi_eq_profile_polar (r, θ) hrpos
        simpa [Complex.polarCoord_symm_apply] using h1
      dsimp [G, F]
      rw [Complex.polarCoord_symm_apply (r, θ), hpsi]
      ring
    rw [setIntegral_congr_fun (μ := volume) measurableSet_Ioo hθcongr]
    rw [integral_const_mul]
    by_cases hrR : r < R
    · have hcirc := integral_circle_Ioo hf hrpos hrR
      rw [hcirc]
    · have hr2 : 2 ≤ r := le_of_not_gt hrR |> fun h => le_trans (le_of_lt hR) h
      have hφ0 : psiProfile r = 0 := psiProfile_eq_zero_of_two_le hr2
      rw [hφ0]
      simp
  rw [setIntegral_congr_fun (μ := volume) measurableSet_Ioi hInner]
  have hrewrite : ∀ r ∈ Set.Ioi (0 : ℝ),
      ((r : ℂ) * psiProfile r) * ((2 * (Real.pi : ℂ)) * f z)
        = f z * ((2 * (Real.pi : ℂ)) * ((r : ℂ) * psiProfile r)) := by
    intro r hr; ring
  rw [setIntegral_congr_fun (μ := volume) measurableSet_Ioi hrewrite]
  rw [integral_const_mul, integral_psiProfile_polar, mul_one]


/-- **Mean value with the rescaled bump `ψ_r`.**  If `f` is holomorphic on `ball z R` and
`0 < r`, `2r < R`, then `∫ f(z+y) ψ_r(y) dy = f z`. -/
lemma integral_mul_psiR_eq {f : ℂ → ℂ} {z : ℂ} {R r : ℝ}
    (hr : 0 < r) (hR : 2 * r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z R)) :
    ∫ y : ℂ, f (z + y) * psiR r y ∂volume = f z := by
  -- Rescale to the base mean value lemma for `u ↦ f (z + r • u)`.
  have hmap_mem : Set.MapsTo (fun u : ℂ => z + (r : ℂ) * u)
      (Metric.ball (0 : ℂ) (R / r)) (Metric.ball z R) := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z + (r : ℂ) * u - z = (r : ℂ) * u := by ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have h := mul_lt_mul_of_pos_left hu hr
    rwa [mul_div_cancel₀ _ hr.ne'] at h
  have hmap_diff : DifferentiableOn ℂ (fun u : ℂ => z + (r : ℂ) * u)
      (Metric.ball (0 : ℂ) (R / r)) := by fun_prop
  have hg : DifferentiableOn ℂ (fun u : ℂ => f (z + (r : ℂ) * u))
      (Metric.ball (0 : ℂ) (R / r)) := hf.comp hmap_diff hmap_mem
  have h2R : 2 < R / r := by
    rw [lt_div_iff₀ hr]
    nlinarith
  have hbase : ∫ u : ℂ, f (z + (r : ℂ) * u) * psi u ∂volume = f z := by
    have h := integral_mul_psi_eq (f := fun u : ℂ => f (z + (r : ℂ) * u)) (z := 0)
      (R := R / r) h2R hg
    have hzero : z + (r : ℂ) * (0 : ℂ) = z := by ring
    simpa [hzero] using h
  -- Scaling formula for `F(y) = f(z+y) ψ_r(y)`.
  let F : ℂ → ℂ := fun y => f (z + y) * psiR r y
  have hscale : ∫ u : ℂ, F (r • u) ∂volume
      = ((r ^ 2)⁻¹ : ℝ) • ∫ y : ℂ, F y ∂volume := by
    have h := MeasureTheory.Measure.integral_comp_smul_of_nonneg volume F (R := r)
      (hR := le_of_lt hr)
    simpa [Complex.finrank_real_complex] using h
  have hFscaled : (fun u : ℂ => F (r • u))
      = fun u => ((r ^ 2)⁻¹ : ℝ) • (f (z + (r : ℂ) * u) * psi u) := by
    funext u
    have hinner : r⁻¹ • ((r : ℂ) * u) = u := by
      rw [Complex.real_smul]
      push_cast
      rw [← mul_assoc]
      have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      rw [inv_mul_cancel₀ hrne, one_mul]
    have hpsi : psiR r ((r : ℂ) * u) = ((r ^ 2)⁻¹ : ℝ) • psi u := by
      unfold psiR
      rw [hinner]
    dsimp [F]
    rw [hpsi]
    simp only [Complex.real_smul]
    ring
  have hscaledInt : ∫ u : ℂ, F (r • u) ∂volume
      = ((r ^ 2)⁻¹ : ℝ) • ∫ u : ℂ, f (z + (r : ℂ) * u) * psi u ∂volume := by
    rw [hFscaled, integral_smul]
  have hEq : ((r ^ 2)⁻¹ : ℝ) • ∫ y : ℂ, F y ∂volume
      = ((r ^ 2)⁻¹ : ℝ) • ∫ u : ℂ, f (z + (r : ℂ) * u) * psi u ∂volume := by
    rw [← hscale, hscaledInt]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have hcancel : ∫ y : ℂ, F y ∂volume
      = ∫ u : ℂ, f (z + (r : ℂ) * u) * psi u ∂volume := by
    have h := congrArg (fun w : ℂ => (r ^ 2 : ℝ) • w) hEq
    have hL : (r ^ 2 : ℝ) • (((r ^ 2)⁻¹ : ℝ) • ∫ y : ℂ, F y ∂volume)
        = ∫ y : ℂ, F y ∂volume := by
      rw [smul_smul, mul_inv_cancel₀ hr2, one_smul]
    have hR : (r ^ 2 : ℝ) •
        (((r ^ 2)⁻¹ : ℝ) • ∫ u : ℂ, f (z + (r : ℂ) * u) * psi u ∂volume)
        = ∫ u : ℂ, f (z + (r : ℂ) * u) * psi u ∂volume := by
      rw [smul_smul, mul_inv_cancel₀ hr2, one_smul]
    calc
      ∫ y : ℂ, F y ∂volume
          = (r ^ 2 : ℝ) • (((r ^ 2)⁻¹ : ℝ) • ∫ y : ℂ, F y ∂volume) := hL.symm
      _ = (r ^ 2 : ℝ) • (((r ^ 2)⁻¹ : ℝ) •
            ∫ u : ℂ, f (z + (r : ℂ) * u) * psi u ∂volume) := h
      _ = ∫ u : ℂ, f (z + (r : ℂ) * u) * psi u ∂volume := hR
  change ∫ y : ℂ, F y ∂volume = f z
  rw [hcancel, hbase]


/-! ### Extension of `T` to a bounded continuous functional, locally -/

/-- If `T` is bounded in sup norm on smooth functions with support in a compact set `K`, then
the induced functional on smooth functions supported in `K` extends (via Hahn–Banach) to a
continuous linear functional on all bounded continuous functions. -/
lemma exists_local_extension (T : (ℂ → ℂ) →ₗ[ℂ] ℂ) {K : Set ℂ} (hK : IsCompact K) {C : ℝ}
    (hT : ∀ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g → tsupport g ⊆ K →
      ‖T g‖ ≤ C * supNorm g) :
    ∃ T' : (ℂ →ᵇ ℂ) →L[ℂ] ℂ,
      ∀ (g : ℂ → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hs : tsupport g ⊆ K),
        T' (toBCF g hg (HasCompactSupport.intro hK
          (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))))) = T g := by
  classical
  -- The subspace of bounded continuous functions which arise from smooth functions supported
  -- in `K`.
  let S : Submodule ℂ (ℂ →ᵇ ℂ) :=
  { carrier := {F | ∃ g : ℂ → ℂ, ∃ (hg : ContDiff ℝ (⊤ : ℕ∞) g),
        ∃ (hs : HasCompactSupport g), tsupport g ⊆ K ∧ F = toBCF g hg hs}
    zero_mem' := by
      refine ⟨0, contDiff_zero_fun, HasCompactSupport.zero, ?_, ?_⟩
      · simp
      · ext z; simp [toBCF_coe]
    add_mem' := by
      rintro F₁ F₂ ⟨g₁, hg₁, hs₁, hK₁, rfl⟩ ⟨g₂, hg₂, hs₂, hK₂, rfl⟩
      refine ⟨fun x => g₁ x + g₂ x, hg₁.add hg₂, hs₁.add hs₂, ?_, ?_⟩
      · exact (tsupport_add g₁ g₂).trans (Set.union_subset hK₁ hK₂)
      · ext z; simp [toBCF_coe]
    smul_mem' := by
      rintro c F ⟨g, hg, hs, hKsub, rfl⟩
      refine ⟨fun x => c • g x, hg.const_smul c, hs.smul_left (f := fun _ : ℂ => c), ?_, ?_⟩
      · exact (tsupport_smul_subset_right (f := fun _ : ℂ => c) g).trans hKsub
      · ext z; simp [toBCF_coe] }
  let rep : S → (ℂ → ℂ) := fun F => Classical.choose F.2
  have hrep : ∀ F : S, ∃ (hg : ContDiff ℝ (⊤ : ℕ∞) (rep F)),
      ∃ (hs : HasCompactSupport (rep F)), tsupport (rep F) ⊆ K ∧
        (F : ℂ →ᵇ ℂ) = toBCF (rep F) hg hs :=
    fun F => Classical.choose_spec F.2
  let TK : S →ₗ[ℂ] ℂ :=
  { toFun := fun F => T (rep F)
    map_add' := by
      intro F₁ F₂
      obtain ⟨hg₁, hs₁, hK₁, hF₁⟩ := hrep F₁
      obtain ⟨hg₂, hs₂, hK₂, hF₂⟩ := hrep F₂
      obtain ⟨hgs, hss, hKs, hFs⟩ := hrep (F₁ + F₂)
      have hfun : rep (F₁ + F₂) = rep F₁ + rep F₂ := by
        ext z
        have hbc : toBCF (rep (F₁ + F₂)) hgs hss
            = toBCF (rep F₁) hg₁ hs₁ + toBCF (rep F₂) hg₂ hs₂ := by
          rw [← hFs, ← hF₁, ← hF₂]
          ext w; simp
        have hz := congrArg (fun H : ℂ →ᵇ ℂ => (H : ℂ → ℂ) z) hbc
        simpa [toBCF_coe] using hz
      rw [hfun, map_add]
    map_smul' := by
      intro c F
      obtain ⟨hg, hs, hKsub, hF⟩ := hrep F
      obtain ⟨hgs, hss, hKs, hFs⟩ := hrep (c • F)
      have hfun : rep (c • F) = c • rep F := by
        ext z
        have hbc : toBCF (rep (c • F)) hgs hss
            = c • toBCF (rep F) hg hs := by
          rw [← hFs, ← hF]
          ext w; simp
        have hz := congrArg (fun H : ℂ →ᵇ ℂ => (H : ℂ → ℂ) z) hbc
        simpa [toBCF_coe] using hz
      rw [hfun, map_smul]
      simp }
  -- Bound for `TK` in the sup norm.
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right C 0
  have hTKbound : ∀ F : S, ‖TK F‖ ≤ C' * ‖F‖ := by
    intro F
    obtain ⟨hg, hs, hKsub, hF⟩ := hrep F
    have hbdd : BddAbove (Set.range fun z => ‖rep F z‖) :=
      bddAbove_range_norm_of_hasCompactSupport hg.continuous hs
    have hTb := hT (rep F) hg hKsub
    have hnonneg : 0 ≤ supNorm (rep F) := supNorm_nonneg hbdd
    calc
      ‖TK F‖ = ‖T (rep F)‖ := rfl
      _ ≤ C * supNorm (rep F) := hTb
      _ ≤ C' * supNorm (rep F) := by
            exact mul_le_mul_of_nonneg_right (le_max_left C 0) hnonneg
      _ ≤ C' * ‖F‖ := by
            have hnormF : ‖F‖ = supNorm (rep F) := by
              change ‖(F : ℂ →ᵇ ℂ)‖ = supNorm (rep F)
              rw [hF, norm_toBCF]
            rw [hnormF]
  let TKCLM : S →L[ℂ] ℂ := TK.mkContinuous C' hTKbound
  obtain ⟨T', hT'ext, _⟩ := exists_extension_norm_eq S TKCLM
  refine ⟨T', ?_⟩
  intro g hg hs
  have hcomp : HasCompactSupport g := HasCompactSupport.intro hK
    (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)))
  let F : S := ⟨toBCF g hg hcomp, ⟨g, hg, hcomp, hs, rfl⟩⟩
  have hext : T' (F : ℂ →ᵇ ℂ) = TK F := hT'ext F
  have hrepF := hrep F
  have hbc : toBCF (rep F) hrepF.1 hrepF.2.1 = toBCF g hg hcomp := by
    calc toBCF (rep F) hrepF.1 hrepF.2.1 = (F : ℂ →ᵇ ℂ) := hrepF.2.2.2.symm
      _ = toBCF g hg hcomp := rfl
  have hfun : rep F = g := by
    ext z
    have hz := congrArg (fun H : ℂ →ᵇ ℂ => (H : ℂ → ℂ) z) hbc
    simpa [toBCF_coe] using hz
  change T' (toBCF g hg hcomp) = T g
  rw [show (F : ℂ →ᵇ ℂ) = toBCF g hg hcomp from rfl] at hext
  rw [hext]
  change T (rep F) = T g
  rw [hfun]


/-! ### Uniform second-order Taylor bound and differentiability of `h_n` -/

/-- A `C²` compactly-supported function has a uniform quadratic Taylor remainder bound. -/
lemma taylor_bound_of_hasCompactSupport {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u v : ℂ,
      ‖f (u + v) - f u - (fderiv ℝ f u) v‖ ≤ B * ‖v‖ ^ 2 := by
  have hDf_smooth : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) :=
    hf.fderiv_right (by simp)
  have hDf_supp : HasCompactSupport (fderiv ℝ f) := hs.fderiv ℝ
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hDf_supp hDf_smooth
    (by simp)
  refine ⟨(L : ℝ), L.coe_nonneg, ?_⟩
  intro u v
  have hbound : ∀ x ∈ Metric.closedBall u ‖v‖,
      ‖fderiv ℝ f x - fderiv ℝ f u‖ ≤ (L : ℝ) * ‖v‖ := by
    intro x hx
    have hdist : dist x u ≤ ‖v‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hLx := hL.dist_le_mul x u
    rw [dist_eq_norm] at hLx
    exact hLx.trans (mul_le_mul_of_nonneg_left hdist L.coe_nonneg)
  have hconv := Convex.norm_image_sub_le_of_norm_fderiv_le'
      (f := f) (s := Metric.closedBall u ‖v‖) (φ := fderiv ℝ f u)
      (C := (L : ℝ) * ‖v‖)
      (fun x _ => hf.differentiable (by norm_num) x)
      hbound (convex_closedBall u ‖v‖) (Metric.mem_closedBall_self (norm_nonneg v))
      (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left])
  have hEq : ((L : ℝ) * ‖v‖) * ‖v‖ = (L : ℝ) * ‖v‖ ^ 2 := by ring
  simpa [add_sub_cancel_left, hEq] using hconv

/-- The local domain where `h_n(z) = T(χ_n(· - z))` is defined with room inside `D`. -/
def localDomain (D : Set ℂ) (n : ℕ) : Set ℂ :=
  {z | ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall z (2 * eps n + δ) ⊆ D}

lemma isOpen_localDomain (D : Set ℂ) (n : ℕ) : IsOpen (localDomain D n) := by
  rw [Metric.isOpen_iff]
  rintro z ⟨δ, hδ, hsub⟩
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro z' hz'
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro w hw
  apply hsub
  rw [Metric.mem_closedBall] at hw ⊢
  have hdist : dist z' z < δ / 2 := by
    simpa [Metric.mem_ball] using hz'
  calc dist w z ≤ dist w z' + dist z' z := dist_triangle _ _ _
    _ ≤ (2 * eps n + δ / 2) + δ / 2 := add_le_add hw (le_of_lt hdist)
    _ = 2 * eps n + δ := by ring

lemma localDomain_subset (D : Set ℂ) (n : ℕ) : localDomain D n ⊆ D := by
  intro z hz
  rcases hz with ⟨δ, hδ, hsub⟩
  apply hsub
  rw [Metric.mem_closedBall]
  have hnonneg : 0 ≤ 2 * eps n + δ := by linarith [eps_pos n, hδ]
  simpa using hnonneg

lemma eventually_mem_localDomain {D : Set ℂ} (hD : IsOpen D) {z : ℂ} (hz : z ∈ D) :
    ∀ᶠ n in atTop, z ∈ localDomain D n := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hD z hz
  have hsmall : ∀ᶠ n in atTop, 2 * eps n < ρ / 2 := by
    exact two_eps_tendsto_zero.eventually (Iio_mem_nhds (half_pos hρ))
  filter_upwards [hsmall] with n hn
  refine ⟨ρ / 2, half_pos hρ, ?_⟩
  intro w hw
  apply hball
  rw [Metric.mem_ball]
  rw [Metric.mem_closedBall] at hw
  linarith

noncomputable def hN (T : (ℂ → ℂ) →ₗ[ℂ] ℂ) (n : ℕ) : ℂ → ℂ :=
  fun z => T (fun w => chi n (w - z))

/-- The candidate real derivative of `h_n` at `z`. -/
noncomputable def derivLM (T : (ℂ → ℂ) →ₗ[ℂ] ℂ) (n : ℕ) (z : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun v := - T (fun w => (fderiv ℝ (chi n) (w - z)) v)
  map_add' v₁ v₂ := by
    have hfun : (fun w => (fderiv ℝ (chi n) (w - z)) (v₁ + v₂))
        = (fun w => (fderiv ℝ (chi n) (w - z)) v₁)
          + (fun w => (fderiv ℝ (chi n) (w - z)) v₂) := by
      funext w; simp
    rw [hfun, map_add]
    ring
  map_smul' c v := by
    have hfun : (fun w => (fderiv ℝ (chi n) (w - z)) (c • v))
        = (c : ℂ) • (fun w => (fderiv ℝ (chi n) (w - z)) v) := by
      funext w
      rw [Pi.smul_apply]
      simpa [Complex.real_smul] using
        (map_smul (fderiv ℝ (chi n) (w - z)) c v)
    rw [hfun, map_smul]
    simp [Complex.real_smul, smul_eq_mul]

/-- **Differentiability of `h_n`.**  On `localDomain D n`, the function
`h_n(z) = T(χ_n(· - z))` has a real derivative given by `derivLM T n z`. -/
lemma hN_hasFDerivAt (T : (ℂ → ℂ) →ₗ[ℂ] ℂ) {D : Set ℂ}
    (hT : ∀ K ⊆ D, IsCompact K → ∃ C, ∀ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g →
      tsupport g ⊆ K → ‖T g‖ ≤ C * supNorm g)
    (n : ℕ) {z : ℂ} (hz : z ∈ localDomain D n) :
    ∃ L : ℂ →L[ℝ] ℂ, (∀ v, L v = derivLM T n z v) ∧
      HasFDerivAt (hN T n) L z := by
  obtain ⟨δ, hδ, hsub⟩ := hz
  let K : Set ℂ := Metric.closedBall z (2 * eps n + δ)
  have hKcomp : IsCompact K := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hT K hsub hKcomp
  let C' : ℝ := max C 0
  have hCnonneg : 0 ≤ C' := le_max_right C 0
  obtain ⟨B, hBnonneg, hB⟩ :=
    taylor_bound_of_hasCompactSupport (chi_contDiff n) (chi_hasCompactSupport n)
  -- Bound for the derivative of `χ_n`.
  have hfd_supp : HasCompactSupport (fderiv ℝ (chi n)) := (chi_hasCompactSupport n).fderiv ℝ
  have hfd_cont : Continuous (fderiv ℝ (chi n)) :=
    (chi_contDiff n).continuous_fderiv (by norm_num)
  obtain ⟨M, hM⟩ := hfd_supp.exists_bound_of_continuous hfd_cont
  have hMnonneg : 0 ≤ M := le_trans (norm_nonneg (fderiv ℝ (chi n) 0)) (hM 0)
  have hfd_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ => fderiv ℝ (chi n) (w - z)) :=
    ((chi_contDiff n).fderiv_right (by simp)).comp (by fun_prop)
  -- The derivative linear map is bounded in the sup norm on `K`.
  have hLMBound : ∀ v : ℂ, ‖derivLM T n z v‖ ≤ (C' * M) * ‖v‖ := by
    intro v
    let f_v : ℂ → ℂ := fun w => (fderiv ℝ (chi n) (w - z)) v
    have hf_v_smooth : ContDiff ℝ (⊤ : ℕ∞) f_v := by
      dsimp [f_v]
      exact hfd_smooth.clm_apply contDiff_const
    have hf_v_zero : ∀ w, w ∉ K → f_v w = 0 := by
      intro w hw
      have hdist : 2 * eps n + δ < dist w z := by
        by_contra h
        push Not at h
        exact hw (Metric.mem_closedBall.mpr (by simpa [K] using h))
      have hwz : w - z ∉ tsupport (chi n) := by
        intro hmem
        rw [chi_tsupport n, Metric.mem_closedBall, dist_zero_right] at hmem
        have h1 : ‖w - z‖ = dist w z := by rw [dist_eq_norm]
        rw [h1] at hmem
        linarith
      have hzero : fderiv ℝ (chi n) (w - z) = 0 :=
        fderiv_of_notMem_tsupport ℝ hwz
      simp [f_v, hzero]
    have hf_v_tsupport : tsupport f_v ⊆ K :=
      closure_minimal (fun w hw => by
        by_contra hwK
        exact hw (hf_v_zero w hwK)) Metric.isClosed_closedBall
    have hbdd_fv : BddAbove (Set.range fun w => ‖f_v w‖) :=
      bddAbove_range_norm_of_hasCompactSupport hf_v_smooth.continuous
        (HasCompactSupport.intro hKcomp (fun w hw => by
          by_contra hwK
          exact hw (hf_v_tsupport (subset_closure (Function.mem_support.mpr hwK)))))
    have hfv_sup : supNorm f_v ≤ M * ‖v‖ := by
      refine ciSup_le (fun w => ?_)
      dsimp [f_v]
      calc ‖(fderiv ℝ (chi n) (w - z)) v‖
          ≤ ‖fderiv ℝ (chi n) (w - z)‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right (hM (w - z)) (norm_nonneg v)
    have hTb := hC f_v hf_v_smooth hf_v_tsupport
    have hdv : derivLM T n z v = - T f_v := rfl
    calc
      ‖derivLM T n z v‖ = ‖T f_v‖ := by rw [hdv, norm_neg]
      _ ≤ C * supNorm f_v := hTb
      _ ≤ C' * supNorm f_v :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) (supNorm_nonneg hbdd_fv)
      _ ≤ C' * (M * ‖v‖) := mul_le_mul_of_nonneg_left hfv_sup hCnonneg
      _ = (C' * M) * ‖v‖ := by ring
  let L0 : ℂ →L[ℝ] ℂ := (derivLM T n z).mkContinuous (C' * M) hLMBound
  -- Quadratic remainder estimate near `z`.
  let R : ℂ → ℂ := fun h => hN T n (z + h) - hN T n z - L0 h
  have hRbound : ∀ h : ℂ, ‖h‖ < δ →
      ‖R h‖ ≤ (C' * B) * ‖h‖ ^ 2 := by
    intro h hh
    let Fh : ℂ → ℂ := fun w =>
      chi n (w - z - h) - chi n (w - z) + (fderiv ℝ (chi n) (w - z)) h
    have hFh_smooth : ContDiff ℝ (⊤ : ℕ∞) Fh := by
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ => chi n (w - z - h)) :=
        (chi_contDiff n).comp (by fun_prop)
      have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ => chi n (w - z)) :=
        (chi_contDiff n).comp (by fun_prop)
      have hterm : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ => (fderiv ℝ (chi n) (w - z)) h) :=
        hfd_smooth.clm_apply contDiff_const
      exact (h1.sub h0).add hterm
    have hFh_zero : ∀ w, w ∉ K → Fh w = 0 := by
      intro w hw
      have hdist : 2 * eps n + δ < dist w z := by
        by_contra hle
        push Not at hle
        exact hw (Metric.mem_closedBall.mpr (by simpa [K] using hle))
      have hwz : w - z ∉ tsupport (chi n) := by
        intro hmem
        rw [chi_tsupport n, Metric.mem_closedBall, dist_zero_right] at hmem
        have h1 : ‖w - z‖ = dist w z := by rw [dist_eq_norm]
        rw [h1] at hmem
        linarith
      have hwzh : w - z - h ∉ tsupport (chi n) := by
        intro hmem
        rw [chi_tsupport n, Metric.mem_closedBall, dist_zero_right] at hmem
        have htri : dist w z ≤ ‖w - z - h‖ + ‖h‖ := by
          have : w - z = (w - z - h) + h := by ring
          calc dist w z = ‖w - z‖ := by rw [dist_eq_norm]
            _ = ‖(w - z - h) + h‖ := congrArg norm this
            _ ≤ ‖w - z - h‖ + ‖h‖ := norm_add_le _ _
        linarith
      have hzero : fderiv ℝ (chi n) (w - z) = 0 :=
        fderiv_of_notMem_tsupport ℝ hwz
      have hzero1 : chi n (w - z) = 0 := image_eq_zero_of_notMem_tsupport hwz
      have hzero2 : chi n (w - z - h) = 0 := image_eq_zero_of_notMem_tsupport hwzh
      simp [Fh, hzero, hzero1, hzero2]
    have hFh_tsupport : tsupport Fh ⊆ K :=
      closure_minimal (fun w hw => by
        by_contra hwK
        exact hw (hFh_zero w hwK)) Metric.isClosed_closedBall
    have hbdd_Fh : BddAbove (Set.range fun w => ‖Fh w‖) :=
      bddAbove_range_norm_of_hasCompactSupport hFh_smooth.continuous
        (HasCompactSupport.intro hKcomp (fun w hw => by
          by_contra hwK
          exact hw (hFh_tsupport (subset_closure (Function.mem_support.mpr hwK)))))
    have hFh_sup : supNorm Fh ≤ B * ‖h‖ ^ 2 := by
      refine ciSup_le (fun w => ?_)
      have htb := hB (w - z) (-h)
      have hneg : w - z + -h = w - z - h := by ring
      have hfdh : (fderiv ℝ (chi n) (w - z)) (-h) = - (fderiv ℝ (chi n) (w - z)) h := by
        rw [map_neg]
      have hval : Fh w = chi n (w - z - h) - chi n (w - z)
          - (fderiv ℝ (chi n) (w - z)) (-h) := by
        simp [Fh, hfdh]
      rw [hval, ← hneg]
      simpa using htb
    have hTb := hC Fh hFh_smooth hFh_tsupport
    have hTeq : R h = T Fh := by
      dsimp [R, hN, Fh]
      rw [show L0 h = derivLM T n z h from LinearMap.mkContinuous_apply _ _ _ _]
      rw [show derivLM T n z h = - T (fun w => (fderiv ℝ (chi n) (w - z)) h) from rfl]
      rw [sub_neg_eq_add, ← map_sub, ← map_add]
      congr 1
      funext w
      have harg : w - (z + h) = w - z - h := by ring
      simp only [Pi.add_apply, Pi.sub_apply]
      rw [harg]
    rw [hTeq]
    calc
      ‖T Fh‖ ≤ C * supNorm Fh := hTb
      _ ≤ C' * supNorm Fh :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) (supNorm_nonneg hbdd_Fh)
      _ ≤ C' * (B * ‖h‖ ^ 2) := mul_le_mul_of_nonneg_left hFh_sup hCnonneg
      _ = (C' * B) * ‖h‖ ^ 2 := by ring
  -- Turn the quadratic bound into a little-o estimate.
  have hR_little : R =o[𝓝 (0 : ℂ)] fun h : ℂ => h := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    by_cases hCB : C' * B = 0
    · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with h hh
      have hhδ : ‖h‖ < δ := by
        simpa [Metric.mem_ball, dist_zero_right] using hh
      have hb := hRbound h hhδ
      have hb0 : ‖R h‖ ≤ 0 := by simpa [hCB] using hb
      calc ‖R h‖ ≤ 0 := hb0
        _ ≤ c * ‖h‖ := by positivity
    · have hCBpos : 0 < C' * B :=
        lt_of_le_of_ne (mul_nonneg hCnonneg hBnonneg) (Ne.symm hCB)
      have hrad : 0 < min δ (c / (C' * B)) :=
        lt_min hδ (div_pos hc hCBpos)
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hrad] with h hh
      have hhδ : ‖h‖ < δ := by
        have h1 : dist h 0 < min δ (c / (C' * B)) := by simpa [Metric.mem_ball] using hh
        have h2 : dist h 0 < δ := lt_of_lt_of_le h1 (min_le_left _ _)
        simpa [dist_zero_right] using h2
      have hhc : ‖h‖ < c / (C' * B) := by
        have h1 : dist h 0 < min δ (c / (C' * B)) := by simpa [Metric.mem_ball] using hh
        have h2 : dist h 0 < c / (C' * B) := lt_of_lt_of_le h1 (min_le_right _ _)
        simpa [dist_zero_right] using h2
      have hb := hRbound h hhδ
      calc ‖R h‖ ≤ (C' * B) * ‖h‖ ^ 2 := hb
        _ = ((C' * B) * ‖h‖) * ‖h‖ := by ring
        _ ≤ c * ‖h‖ := by
            have hmul : (C' * B) * ‖h‖ < c := by
              have := (lt_div_iff₀ hCBpos).mp hhc
              nlinarith
            exact mul_le_mul_of_nonneg_right (le_of_lt hmul) (norm_nonneg h)
  have hR_at_z : (fun x : ℂ => hN T n x - hN T n z - L0 (x - z))
      =o[𝓝 z] fun x : ℂ => x - z := by
    have hsub : Tendsto (fun x : ℂ => x - z) (𝓝 z) (𝓝 (0 : ℂ)) := by
      have h : Tendsto (fun x : ℂ => x - z) (𝓝 z) (𝓝 (z - z)) :=
        (continuous_id.tendsto z).sub_const z
      simpa using h
    have hcomp := hR_little.comp_tendsto hsub
    have hcomp' : (fun x : ℂ => R (x - z)) =o[𝓝 z] (fun x : ℂ => x - z) :=
      hcomp.congr (fun x => by rfl) (fun x => by rfl)
    have heq : (fun x : ℂ => hN T n x - hN T n z - L0 (x - z))
        = fun x : ℂ => R (x - z) := by
      funext x
      dsimp [R]
      rw [show z + (x - z) = x by ring]
    rw [heq]
    exact hcomp' 
  refine ⟨L0, ?_, HasFDerivAt.of_isLittleO hR_at_z⟩
  intro v
  exact LinearMap.mkContinuous_apply _ _ _ _


lemma tsupport_shift_chi_subset (n : ℕ) (z : ℂ) :
    tsupport (fun w : ℂ => chi n (w - z)) ⊆ Metric.closedBall z (2 * eps n) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro w hw
  rw [Function.mem_support] at hw
  apply Metric.mem_closedBall.mpr
  by_contra hle
  push Not at hle
  have hnot : w - z ∉ tsupport (chi n) := by
    intro hmem
    rw [chi_tsupport n, Metric.mem_closedBall, dist_zero_right] at hmem
    have h1 : ‖w - z‖ = dist w z := by rw [dist_eq_norm]
    rw [h1] at hmem
    linarith
  exact hw (image_eq_zero_of_notMem_tsupport hnot)

/-- `∂̄` commutes with translation. -/
lemma dbar_comp_sub {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z w : ℂ) :
    PlanarDbarDisk.dbar (fun x : ℂ => f (x - z)) w
      = PlanarDbarDisk.dbar f (w - z) := by
  have hf_diff : DifferentiableAt ℝ f (w - z) :=
    hf.differentiable (by norm_num) (w - z)
  have hsub : HasFDerivAt (fun x : ℂ => x - z) (ContinuousLinearMap.id ℝ ℂ) w := by
    simpa using (hasFDerivAt_id w).sub_const z
  have hcomp : HasFDerivAt (fun x : ℂ => f (x - z)) (fderiv ℝ f (w - z)) w := by
    have h := hf_diff.hasFDerivAt.comp w hsub
    change HasFDerivAt (fun x : ℂ => f (x - z)) (fderiv ℝ f (w - z)) w at h
    exact h
  rw [PlanarDbarDisk.dbar, PlanarDbarDisk.dbar, hcomp.fderiv]

/-- The real derivative `derivLM` from `hN_hasFDerivAt` has `∂̄ = -T(∂̄χ)` at `z`. -/
lemma dbar_derivLM (T : (ℂ → ℂ) →ₗ[ℂ] ℂ) (n : ℕ) (z : ℂ) :
    (2 : ℂ)⁻¹ * ((derivLM T n z) 1 + Complex.I * (derivLM T n z) Complex.I)
      = - T (fun w : ℂ => PlanarDbarDisk.dbar (chi n) (w - z)) := by
  let f1 : ℂ → ℂ := fun w => (fderiv ℝ (chi n) (w - z)) 1
  let fI : ℂ → ℂ := fun w => (fderiv ℝ (chi n) (w - z)) Complex.I
  have hL1 : derivLM T n z 1 = - T f1 := rfl
  have hLI : derivLM T n z Complex.I = - T fI := rfl
  have hI : Complex.I * T fI = T (fun w : ℂ => Complex.I * fI w) := by
    have hsm := T.map_smul Complex.I fI
    have hfun : (Complex.I • fI) = fun w : ℂ => Complex.I * fI w := by
      funext w; simp [smul_eq_mul]
    rw [hfun, smul_eq_mul] at hsm
    exact hsm.symm
  have hsum : T f1 + T (fun w : ℂ => Complex.I * fI w)
      = T (fun w : ℂ => f1 w + Complex.I * fI w) :=
    (map_add T f1 (fun w : ℂ => Complex.I * fI w)).symm
  calc
    (2 : ℂ)⁻¹ * ((derivLM T n z) 1 + Complex.I * (derivLM T n z) Complex.I)
        = (2 : ℂ)⁻¹ * (- T f1 + Complex.I * (- T fI)) := by rw [hL1, hLI]
    _ = - ((2 : ℂ)⁻¹ * (T f1 + Complex.I * T fI)) := by ring
    _ = - ((2 : ℂ)⁻¹ * (T f1 + T (fun w : ℂ => Complex.I * fI w))) := by rw [hI]
    _ = - ((2 : ℂ)⁻¹ * T (fun w : ℂ => f1 w + Complex.I * fI w)) := by rw [hsum]
    _ = - T ((2 : ℂ)⁻¹ • (fun w : ℂ => f1 w + Complex.I * fI w)) := by
          rw [← smul_eq_mul, T.map_smul]
    _ = - T (fun w : ℂ => PlanarDbarDisk.dbar (chi n) (w - z)) := by
          congr 2

/-- **Holomorphy of `h_n`.**  `h_n(z) = T(χ_n(· - z))` is complex differentiable on
`localDomain D n`. -/
lemma hN_differentiableAt (T : (ℂ → ℂ) →ₗ[ℂ] ℂ) {D : Set ℂ}
    (hT : ∀ K ⊆ D, IsCompact K → ∃ C, ∀ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g →
      tsupport g ⊆ K → ‖T g‖ ≤ C * supNorm g)
    (hann : ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ D →
      T (PlanarDbarDisk.dbar φ) = 0)
    (n : ℕ) {z : ℂ} (hz : z ∈ localDomain D n) :
    DifferentiableAt ℂ (hN T n) z := by
  have hzloc : z ∈ localDomain D n := hz
  obtain ⟨δ, hδ, hsub⟩ := hz
  obtain ⟨L, hLformula, hLderiv⟩ := hN_hasFDerivAt T hT n hzloc
  have hfderiv_eq : fderiv ℝ (hN T n) z = L := hLderiv.fderiv
  have hdbar : PlanarDbarDisk.dbar (hN T n) z = 0 := by
    let φ : ℂ → ℂ := fun w => chi n (w - z)
    have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ :=
      (chi_contDiff n).comp (by fun_prop)
    have hφ_tsupp : tsupport φ ⊆ D := by
      refine (tsupport_shift_chi_subset n z).trans ?_
      refine (Metric.closedBall_subset_closedBall ?_).trans hsub
      linarith [hδ]
    have hannφ : T (PlanarDbarDisk.dbar φ) = 0 := hann φ hφ_smooth hφ_tsupp
    have hdbar_shift : PlanarDbarDisk.dbar φ
        = fun w : ℂ => PlanarDbarDisk.dbar (chi n) (w - z) := by
      funext w
      exact dbar_comp_sub (chi_contDiff n) z w
    rw [PlanarDbarDisk.dbar, hfderiv_eq]
    have hL_eval : ∀ v : ℂ, L v = derivLM T n z v := hLformula
    calc
      (2 : ℂ)⁻¹ * (L 1 + Complex.I * L Complex.I)
          = (2 : ℂ)⁻¹ * ((derivLM T n z) 1
              + Complex.I * (derivLM T n z) Complex.I) := by rw [hL_eval 1, hL_eval Complex.I]
      _ = - T (fun w : ℂ => PlanarDbarDisk.dbar (chi n) (w - z)) := dbar_derivLM T n z
      _ = - T (PlanarDbarDisk.dbar φ) := by rw [hdbar_shift]
      _ = 0 := by rw [hannφ, neg_zero]
  have hreal : DifferentiableAt ℝ (hN T n) z := hLderiv.differentiableAt
  rw [differentiableAt_complex_iff_differentiableAt_real]
  refine ⟨hreal, ?_⟩
  have h2 : (fderiv ℝ (hN T n) z) 1
      + Complex.I * (fderiv ℝ (hN T n) z) Complex.I = 0 := by
    have h := hdbar
    rw [PlanarDbarDisk.dbar] at h
    field_simp at h
    linear_combination h
  have hD1 : (fderiv ℝ (hN T n) z) 1
      = -(Complex.I * (fderiv ℝ (hN T n) z) Complex.I) := by
    linear_combination h2
  rw [hD1, smul_eq_mul, mul_neg, ← mul_assoc, Complex.I_mul_I]
  ring


/-! ### The approximating convolutions `χ_n ⋆ ψ_r` and their convergence -/

/-- The bounded continuous function associated with the translate `w ↦ χ_n(w - u)`. -/
noncomputable def shiftBCF (n : ℕ) (u : ℂ) : ℂ →ᵇ ℂ :=
  toBCF (fun w : ℂ => chi n (w - u)) ((chi_contDiff n).comp (by fun_prop))
    (HasCompactSupport.intro (isCompact_closedBall u (2 * eps n))
      (fun w hw => by
        have hnot : w - u ∉ tsupport (chi n) := by
          intro h
          rw [chi_tsupport n, Metric.mem_closedBall, dist_zero_right] at h
          exact hw (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact h))
        exact image_eq_zero_of_notMem_tsupport hnot))

@[simp] lemma shiftBCF_coe (n : ℕ) (u w : ℂ) :
    (shiftBCF n u : ℂ → ℂ) w = chi n (w - u) := rfl

lemma continuous_shiftBCF (n : ℕ) : Continuous (fun u : ℂ => shiftBCF n u) := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (chi_hasCompactSupport n)
    (chi_contDiff n) (by simp)
  have hlip : LipschitzWith C (fun u : ℂ => shiftBCF n u) := by
    refine LipschitzWith.of_dist_le_mul (fun u v => ?_)
    refine (BoundedContinuousFunction.dist_le
      (mul_nonneg C.coe_nonneg dist_nonneg)).2 fun w => ?_
    have hd : dist (w - u) (w - v) = dist u v := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : (w - u) - (w - v) = v - u := by ring
      rw [hsub, norm_sub_rev]
    have h := hC.dist_le_mul (w - u) (w - v)
    rw [hd] at h
    simpa [shiftBCF, toBCF_coe] using h
  exact hlip.continuous

/-- The smooth approximate identity `convR r n = ρ_n ⋆ ψ_r`. -/
noncomputable def convR (r : ℝ) (n : ℕ) : ℂ → ℂ :=
  rho n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] psiR r

lemma convR_contDiff (r : ℝ) (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (convR r n) := by
  have hloc : LocallyIntegrable (psiR r) volume := (psiR_continuous r).locallyIntegrable
  exact ((chiBump n).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) ((chiBump n).contDiff_normed (n := (⊤ : ℕ∞))) hloc

lemma convR_support_subset {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Function.support (convR r n) ⊆
      Metric.ball (0 : ℂ) (2 * r + 2 * eps n) := by
  intro u hu
  rw [Function.mem_support] at hu
  have hmem : u ∈ Function.support (rho n) + Function.support (psiR r) := by
    have h := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
      (f := rho n) (g := psiR r)
    exact h hu
  rw [Set.mem_add] at hmem
  rcases hmem with ⟨a, ha, b, hb, rfl⟩
  have ha' : a ∈ Metric.ball (0 : ℂ) (2 * eps n) := by
    have ha_supp : a ∈ Function.support (rho n) := ha
    change a ∈ Function.support ((chiBump n).normed volume) at ha_supp
    have hout : (chiBump n).rOut = 2 * eps n := rfl
    rw [(chiBump n).support_normed_eq (μ := volume), hout] at ha_supp
    exact ha_supp
  have hb' := psiR_support_subset hr hb
  rw [Metric.mem_ball, dist_zero_right] at ha' hb' ⊢
  calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
    _ < 2 * eps n + 2 * r := add_lt_add ha' hb'
    _ = 2 * r + 2 * eps n := by ring

lemma convR_tsupport_subset {r : ℝ} (hr : 0 < r) (n : ℕ) :
    tsupport (convR r n) ⊆ Metric.closedBall (0 : ℂ) (2 * r + 2 * eps n) :=
  closure_minimal ((convR_support_subset hr n).trans Metric.ball_subset_closedBall)
    Metric.isClosed_closedBall

lemma convR_tendstoUniformly (r : ℝ) :
    TendstoUniformly (fun n : ℕ => convR r n) (psiR r) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have huc : UniformContinuous (psiR r) :=
    (psiR_continuous r).uniformContinuous_of_tendsto_cocompact
      (psiR_hasCompactSupport r).is_zero_at_infty
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  have hsmall : ∀ᶠ n in atTop, 2 * eps n < δ :=
    two_eps_tendsto_zero.eventually (Iio_mem_nhds hδpos)
  filter_upwards [hsmall] with n hn
  intro u
  have hnear : ∀ x ∈ Metric.ball u (chiBump n).rOut,
      dist (psiR r x) (psiR r u) ≤ ε / 2 := by
    intro x hx
    have hx' : dist x u < (chiBump n).rOut := by simpa [Metric.mem_ball] using hx
    have hrout : (chiBump n).rOut = 2 * eps n := rfl
    have hdist : dist x u < δ := by linarith
    exact (hδ hdist).le
  have h := (chiBump n).dist_normed_convolution_le (μ := volume)
    (g := psiR r) (x₀ := u) (ε := ε / 2) (psiR_continuous r).aestronglyMeasurable hnear
  have h' : dist (psiR r u) (convR r n u) ≤ ε / 2 := by
    simpa [convR, rho, dist_comm] using h
  exact lt_of_le_of_lt h' (half_lt_self hε)


/-- Commutation of a continuous linear functional (on bounded continuous functions) with a
Bochner integral of bounded continuous functions. -/
lemma T'_integral_apply (T' : (ℂ →ᵇ ℂ) →L[ℂ] ℂ)
    {F : ℂ → (ℂ →ᵇ ℂ)} (hF : Integrable F volume)
    {G : ℂ →ᵇ ℂ} (hG : ∀ w : ℂ, G w = ∫ y : ℂ, (F y) w ∂volume) :
    T' G = ∫ y : ℂ, T' (F y) ∂volume := by
  have hGint : G = ∫ y : ℂ, F y ∂volume := by
    ext w
    rw [hG w]
    have h := (BoundedContinuousFunction.evalCLM ℂ w).integral_comp_comm hF
    simpa using h
  rw [hGint, ContinuousLinearMap.integral_comp_comm T' hF]


lemma convR_apply (r : ℝ) (n : ℕ) (u : ℂ) :
    convR r n u = ∫ t : ℂ, psiR r t * chi n (u - t) ∂volume := by
  have h1 := convolution_lsmul_swap (μ := volume) (f := rho n) (g := psiR r) (x := u)
  change (rho n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] psiR r) u = _
  rw [h1]
  apply integral_congr_ae
  filter_upwards with t
  rw [Complex.real_smul]
  simp [chi, mul_comm]

/-- The convolution `g ⋆ χ_n`, which is the pointwise integral
`w ↦ ∫ z, g z * χ_n(w - z) dz`. -/
noncomputable def convG (g : ℂ → ℂ) (n : ℕ) : ℂ → ℂ :=
  g ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] chi n

lemma convG_apply (g : ℂ → ℂ) (n : ℕ) (w : ℂ) :
    convG g n w = ∫ z : ℂ, g z * chi n (w - z) ∂volume := by
  rw [convG, convolution_def]
  apply integral_congr_ae
  filter_upwards with z
  simp [ContinuousLinearMap.mul_apply']

lemma convG_contDiff {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (convG g n) := by
  have hloc : LocallyIntegrable g volume := hg.continuous.locallyIntegrable
  exact (chi_hasCompactSupport n).contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℂ) hloc (chi_contDiff n)

lemma convG_eq_normed (g : ℂ → ℂ) (n : ℕ) :
    convG g n = rho n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
  ext u
  rw [convG, convolution_symm (ContinuousLinearMap.mul ℝ ℂ) (by simp)]
  rw [convolution_def, convolution_def]
  apply integral_congr_ae
  filter_upwards with t
  simp [chi, ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.mul_apply',
    Complex.real_smul, mul_comm]

lemma convG_tendstoUniformly {g : ℂ → ℂ} (hg : Continuous g) (hgs : HasCompactSupport g) :
    TendstoUniformly (fun n : ℕ => convG g n) g atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have huc : UniformContinuous g :=
    hg.uniformContinuous_of_tendsto_cocompact hgs.is_zero_at_infty
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  have hsmall : ∀ᶠ n in atTop, 2 * eps n < δ :=
    two_eps_tendsto_zero.eventually (Iio_mem_nhds hδpos)
  filter_upwards [hsmall] with n hn
  intro u
  have hnear : ∀ x ∈ Metric.ball u (chiBump n).rOut,
      dist (g x) (g u) ≤ ε / 2 := by
    intro x hx
    have hx' : dist x u < (chiBump n).rOut := by simpa [Metric.mem_ball] using hx
    have hrout : (chiBump n).rOut = 2 * eps n := rfl
    have hdist : dist x u < δ := by linarith
    exact (hδ hdist).le
  have h := (chiBump n).dist_normed_convolution_le (μ := volume)
    (g := g) (x₀ := u) (ε := ε / 2) hg.aestronglyMeasurable hnear
  have h' : dist (convG g n u) (g u) ≤ ε / 2 := by
    rw [convG_eq_normed]
    simpa [rho] using h
  exact lt_of_le_of_lt (by simpa [dist_comm] using h') (half_lt_self hε)


/-- **Mean-value representation on a compact set.**  For every compact `K ⊆ D`, there are
`r > 0` and `N` such that for all `n ≥ N` and `z ∈ K`,
`h_n(z) = T(convR r n (· - z))`. -/
lemma hN_mean_value_on_compact (T : (ℂ → ℂ) →ₗ[ℂ] ℂ) {D : Set ℂ} (hD : IsOpen D)
    (hT : ∀ K ⊆ D, IsCompact K → ∃ C, ∀ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g →
      tsupport g ⊆ K → ‖T g‖ ≤ C * supNorm g)
    (hann : ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ D →
      T (PlanarDbarDisk.dbar φ) = 0)
    {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∃ K' : Set ℂ, IsCompact K' ∧ K' ⊆ D ∧
      ∀ n ≥ N, ∀ z ∈ K,
        hN T n z = T (fun w : ℂ => convR r n (w - z)) ∧
        tsupport (fun w : ℂ => convR r n (w - z)) ⊆ K' := by
  obtain ⟨δ, hδpos, hthick⟩ := hK.exists_thickening_subset_open hD hKD
  let r : ℝ := δ / 64
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hsmall : ∀ᶠ n in atTop, 2 * eps n < δ / 64 :=
    two_eps_tendsto_zero.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨N, hNbound⟩ := eventually_atTop.mp hsmall
  let K' : Set ℂ := Metric.cthickening (δ / 16) K
  have hK'comp : IsCompact K' := hK.cthickening
  have hK'D : K' ⊆ D := by
    have hsub : K' ⊆ Metric.thickening δ K :=
      Metric.cthickening_subset_thickening' hδpos (by linarith [hδpos]) K
    exact hsub.trans hthick
  obtain ⟨C, hC⟩ := hT K' hK'D hK'comp
  obtain ⟨T', hT'⟩ := exists_local_extension T hK'comp hC
  refine ⟨r, hrpos, N, K', hK'comp, hK'D, ?_⟩
  intro n hn z hzK
  have hn_small : 2 * eps n < δ / 64 := hNbound n hn
  -- Holomorphy of `h_n` on a small ball around `z`.
  have hlocal : ∀ y ∈ Metric.ball z (δ / 16), y ∈ localDomain D n := by
    intro y hy
    refine ⟨δ / 32, by positivity, ?_⟩
    intro w hw
    apply hthick
    rw [Metric.mem_thickening_iff]
    refine ⟨z, hzK, ?_⟩
    rw [Metric.mem_closedBall] at hw
    have hy' : dist y z < δ / 16 := by simpa [Metric.mem_ball] using hy
    have hle : dist w z ≤ (2 * eps n + δ / 32) + δ / 16 :=
      (dist_triangle w y z).trans (add_le_add hw hy'.le)
    linarith [hle, hn_small, hδpos]
  have hdiffOn : DifferentiableOn ℂ (hN T n) (Metric.ball z (δ / 16)) := by
    intro y hy
    exact (hN_differentiableAt T hT hann n (hlocal y hy)).differentiableWithinAt
  have hmean : hN T n z = ∫ y : ℂ, hN T n (z + y) * psiR r y ∂volume := by
    have h := integral_mul_psiR_eq (f := hN T n) (z := z) (R := δ / 16) (r := r) hrpos
      (by dsimp [r]; linarith [hδpos]) hdiffOn
    exact h.symm
  -- Support of the shifted bump lies in `K'`.
  have hshift_supp : ∀ y : ℂ, y ∈ Function.support (psiR r) →
      tsupport (fun w : ℂ => chi n (w - (z + y))) ⊆ K' := by
    intro y hy
    have hyc : dist y 0 < 2 * r := by
      have hmem := psiR_support_subset hrpos hy
      rw [Metric.mem_ball, dist_zero_right] at hmem
      simpa using hmem
    have h1 : Metric.closedBall (z + y) (2 * eps n) ⊆ Metric.closedBall z (δ / 16) := by
      intro w hw
      rw [Metric.mem_closedBall] at hw ⊢
      have hzdist : dist (z + y) z = dist y 0 := by
        rw [dist_eq_norm, dist_zero_right]
        have : z + y - z = y := by ring
        rw [this]
      have hle : dist w z ≤ (2 * eps n + dist y 0) :=
        (dist_triangle w (z + y) z).trans (add_le_add hw hzdist.le)
      have hrδ : 2 * r = δ / 32 := by dsimp [r]; ring
      linarith [hle, hn_small, hyc, hrδ, hδpos]
    exact (tsupport_shift_chi_subset n (z + y)).trans
      (h1.trans (Metric.closedBall_subset_cthickening hzK (δ / 16)))
  -- Support of the shifted convolution lies in `K'`.
  let gfun : ℂ → ℂ := fun w => convR r n (w - z)
  have hconv_smooth : ContDiff ℝ (⊤ : ℕ∞) gfun := by
    dsimp [gfun]
    exact (convR_contDiff r n).comp (by fun_prop)
  have hconv_tsupp : tsupport gfun ⊆ K' := by
    have h1 : tsupport gfun ⊆ Metric.closedBall z (2 * r + 2 * eps n) := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro w hw
      rw [Function.mem_support] at hw
      have hmem := convR_support_subset hrpos n hw
      rw [Metric.mem_ball, dist_zero_right] at hmem
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hmem.le
    refine h1.trans ?_
    refine (Metric.closedBall_subset_closedBall ?_).trans
      (Metric.closedBall_subset_cthickening hzK (δ / 16))
    dsimp [r]
    linarith [hn_small, hδpos]
  have hcomp : HasCompactSupport gfun :=
    HasCompactSupport.intro hK'comp (fun w hw => by
      by_contra hval
      exact hw (hconv_tsupp (subset_closure (Function.mem_support.mpr hval))))
  let G : ℂ →ᵇ ℂ := toBCF gfun hconv_smooth hcomp
  -- The Bochner integral family.
  let H : ℂ → (ℂ →ᵇ ℂ) := fun y => psiR r y • shiftBCF n (z + y)
  have hH_cont : Continuous H := by
    have hb : Continuous (fun y : ℂ => shiftBCF n (z + y)) :=
      (continuous_shiftBCF n).comp (continuous_const.add continuous_id)
    dsimp [H]
    exact (psiR_continuous r).smul hb
  have hH_supp : HasCompactSupport H := by
    have h := (psiR_hasCompactSupport r).smul_right
      (f' := fun y : ℂ => shiftBCF n (z + y))
    convert h using 1
  have hH_int : Integrable H volume :=
    hH_cont.integrable_of_hasCompactSupport hH_supp
  have hG_apply : ∀ w : ℂ, G w = ∫ y : ℂ, (H y) w ∂volume := by
    intro w
    change gfun w = ∫ y : ℂ, (H y) w ∂volume
    rw [show gfun w = convR r n (w - z) from rfl, convR_apply]
    apply integral_congr_ae
    filter_upwards with y
    have hHw : (H y) w = psiR r y * chi n (w - (z + y)) := by
      dsimp [H]
    rw [hHw, show w - z - y = w - (z + y) by ring]
  have hcomm := T'_integral_apply T' hH_int hG_apply
  -- Identify `T' G` with `T gfun`.
  have hTG : T' G = T gfun := by
    have hcanon := hT' gfun hconv_smooth hconv_tsupp
    have hG_eq : G = toBCF gfun hconv_smooth
        (HasCompactSupport.intro hK'comp (fun x hx =>
          image_eq_zero_of_notMem_tsupport (fun h => hx (hconv_tsupp h)))) :=
      toBCF_congr gfun hconv_smooth hcomp _
    rw [hG_eq]
    exact hcanon
  -- Identify each `T' (H y)` with `ψ_r(y) h_n(z + y)`.
  have hTF : ∀ y : ℂ, T' (H y) = psiR r y * hN T n (z + y) := by
    intro y
    by_cases hy0 : psiR r y = 0
    · have hzero : H y = 0 := by dsimp [H]; rw [hy0, zero_smul]
      rw [hzero, map_zero, hy0, zero_mul]
    · have hy_supp : y ∈ Function.support (psiR r) := by
        rw [Function.mem_support]; exact hy0
      have hH_decomp : T' (H y) = psiR r y * T' (shiftBCF n (z + y)) := by
        dsimp [H]
        rw [map_smul]
        exact smul_eq_mul _ _
      have hshift_val : T' (shiftBCF n (z + y)) = hN T n (z + y) := by
        let gy : ℂ → ℂ := fun w => chi n (w - (z + y))
        have hgy_smooth : ContDiff ℝ (⊤ : ℕ∞) gy :=
          (chi_contDiff n).comp (by fun_prop)
        have hgy_tsupp : tsupport gy ⊆ K' := hshift_supp y hy_supp
        have hcanon := hT' gy hgy_smooth hgy_tsupp
        have hshift_can : shiftBCF n (z + y) = toBCF gy hgy_smooth
            (HasCompactSupport.intro hK'comp (fun x hx =>
              image_eq_zero_of_notMem_tsupport (fun h => hx (hgy_tsupp h)))) := by
          apply toBCF_congr gy hgy_smooth
        rw [hshift_can, hcanon]
        rfl
      rw [hH_decomp, hshift_val]
  have hInt : ∫ y : ℂ, T' (H y) ∂volume = hN T n z := by
    rw [show (fun y : ℂ => T' (H y))
        = fun y : ℂ => psiR r y * hN T n (z + y) from funext hTF]
    have hcommut : ∫ y : ℂ, psiR r y * hN T n (z + y) ∂volume
        = ∫ y : ℂ, hN T n (z + y) * psiR r y ∂volume := by
      apply integral_congr_ae
      filter_upwards with y
      ring
    rw [hcommut]
    exact hmean.symm
  have hEqT : T gfun = hN T n z := by
    rw [← hTG, hcomm, hInt]
  exact ⟨hEqT.symm, hconv_tsupp⟩


/-- **Uniform Cauchy property of `h_n` on compact subsets.** -/
lemma hN_uniformCauchyOn_compact (T : (ℂ → ℂ) →ₗ[ℂ] ℂ) {D : Set ℂ} (hD : IsOpen D)
    (hT : ∀ K ⊆ D, IsCompact K → ∃ C, ∀ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g →
      tsupport g ⊆ K → ‖T g‖ ≤ C * supNorm g)
    (hann : ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ D →
      T (PlanarDbarDisk.dbar φ) = 0)
    {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ D) :
    UniformCauchySeqOn (fun n : ℕ => hN T n) atTop K := by
  obtain ⟨r, hrpos, N, K', hK'comp, hK'D, hval⟩ :=
    hN_mean_value_on_compact T hD hT hann hK hKD
  obtain ⟨C, hC⟩ := hT K' hK'D hK'comp
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right C 0
  have hconv_unif := convR_tendstoUniformly r
  have hconv_cauchy : ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ M, ∀ u : ℂ,
      ‖convR r m u - convR r n u‖ < ε := by
    intro ε hε
    rw [Metric.tendstoUniformly_iff] at hconv_unif
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hconv_unif (ε / 2) (half_pos hε))
    refine ⟨M, fun m hm n hn u => ?_⟩
    have h1 := hM m hm u
    have h2 := hM n hn u
    have hr1 : dist (convR r m u) (psiR r u) < ε / 2 := by
      simpa [dist_comm] using h1
    have htri := dist_triangle (convR r m u) (psiR r u) (convR r n u)
    have hsum : dist (convR r m u) (convR r n u) < ε := by linarith
    simpa [dist_eq_norm] using hsum
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have hdenpos : 0 < C' + 1 := by positivity
  have hε' : 0 < ε / (C' + 1) := div_pos hε hdenpos
  obtain ⟨M, hM⟩ := hconv_cauchy (ε / (C' + 1)) hε'
  refine ⟨max N M, fun m hm n hn z hz => ?_⟩
  have hmN : m ≥ N := le_trans (le_max_left _ _) hm
  have hnN : n ≥ N := le_trans (le_max_left _ _) hn
  have hmM : m ≥ M := le_trans (le_max_right _ _) hm
  have hnM : n ≥ M := le_trans (le_max_right _ _) hn
  obtain ⟨hmeq, hmts⟩ := hval m hmN z hz
  obtain ⟨hneq, hnts⟩ := hval n hnN z hz
  let d : ℂ → ℂ := fun w => convR r m (w - z) - convR r n (w - z)
  have hd_smooth : ContDiff ℝ (⊤ : ℕ∞) d := by
    dsimp [d]
    exact ((convR_contDiff r m).comp (by fun_prop)).sub
      ((convR_contDiff r n).comp (by fun_prop))
  have hd_zero : ∀ w : ℂ, w ∉ K' → d w = 0 := by
    intro w hw
    have hm0 : convR r m (w - z) = 0 := by
      by_contra hval
      exact hw (hmts (subset_closure (Function.mem_support.mpr hval)))
    have hn0 : convR r n (w - z) = 0 := by
      by_contra hval
      exact hw (hnts (subset_closure (Function.mem_support.mpr hval)))
    simp [d, hm0, hn0]
  have hd_tsupp : tsupport d ⊆ K' :=
    closure_minimal (fun w hw => by
      by_contra hwK
      exact hw (hd_zero w hwK)) hK'comp.isClosed
  have hbdd_d : BddAbove (Set.range fun w => ‖d w‖) :=
    bddAbove_range_norm_of_hasCompactSupport hd_smooth.continuous
      (HasCompactSupport.intro hK'comp (fun w hw => by
        by_contra hwval
        exact hw (hd_tsupp (subset_closure (Function.mem_support.mpr hwval)))))
  have hdiff : hN T m z - hN T n z = T d := by
    rw [hmeq, hneq]
    dsimp [d]
    rw [← map_sub]
    congr 1
  have hsupd : supNorm d ≤ ε / (C' + 1) := by
    refine ciSup_le (fun w => ?_)
    have hw := hM m hmM n hnM (w - z)
    simpa [d] using hw.le
  have hCb := hC d hd_smooth hd_tsupp
  have hbound : ‖T d‖ ≤ C' * (ε / (C' + 1)) := by
    calc
      ‖T d‖ ≤ C * supNorm d := hCb
      _ ≤ C' * supNorm d :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) (supNorm_nonneg hbdd_d)
      _ ≤ C' * (ε / (C' + 1)) := mul_le_mul_of_nonneg_left hsupd hC'
  have hCε : C' * (ε / (C' + 1)) < ε := by
    have hratio : C' / (C' + 1) < 1 := by
      rw [div_lt_one hdenpos]
      linarith
    have : C' * (ε / (C' + 1)) = (C' / (C' + 1)) * ε := by ring
    rw [this]
    nlinarith
  have hdist : dist (hN T m z) (hN T n z) < ε := by
    rw [dist_eq_norm, hdiff]
    exact lt_of_le_of_lt hbound hCε
  exact hdist


/-! ### The limiting holomorphic function -/

/-- The pointwise limit of `h_n = T(χ_n(· - z))`. -/
noncomputable def hLimit (T : (ℂ → ℂ) →ₗ[ℂ] ℂ) : ℂ → ℂ :=
  fun z => atTop.limUnder (fun n : ℕ => hN T n z)

lemma hN_tendsto_hLimit (T : (ℂ → ℂ) →ₗ[ℂ] ℂ) {D : Set ℂ} (hD : IsOpen D)
    (hT : ∀ K ⊆ D, IsCompact K → ∃ C, ∀ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g →
      tsupport g ⊆ K → ‖T g‖ ≤ C * supNorm g)
    (hann : ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ D →
      T (PlanarDbarDisk.dbar φ) = 0)
    {z : ℂ} (hz : z ∈ D) :
    Tendsto (fun n : ℕ => hN T n z) atTop (𝓝 (hLimit T z)) := by
  have hK : IsCompact ({z} : Set ℂ) := isCompact_singleton
  have hKD : ({z} : Set ℂ) ⊆ D := by simpa using hz
  have hUC := hN_uniformCauchyOn_compact T hD hT hann hK hKD
  have hc : CauchySeq (fun n : ℕ => hN T n z) := hUC.cauchySeq (by simp)
  exact hc.tendsto_limUnder

lemma hN_tendstoUniformlyOn_compact (T : (ℂ → ℂ) →ₗ[ℂ] ℂ) {D : Set ℂ} (hD : IsOpen D)
    (hT : ∀ K ⊆ D, IsCompact K → ∃ C, ∀ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g →
      tsupport g ⊆ K → ‖T g‖ ≤ C * supNorm g)
    (hann : ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ D →
      T (PlanarDbarDisk.dbar φ) = 0)
    {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ D) :
    TendstoUniformlyOn (fun n : ℕ => hN T n) (hLimit T) atTop K := by
  have hUC := hN_uniformCauchyOn_compact T hD hT hann hK hKD
  refine hUC.tendstoUniformlyOn_of_tendsto ?_
  intro z hz
  exact hN_tendsto_hLimit T hD hT hann (hKD hz)

lemma hN_tendstoLocallyUniformlyOn (T : (ℂ → ℂ) →ₗ[ℂ] ℂ) {D : Set ℂ} (hD : IsOpen D)
    (hT : ∀ K ⊆ D, IsCompact K → ∃ C, ∀ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g →
      tsupport g ⊆ K → ‖T g‖ ≤ C * supNorm g)
    (hann : ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ D →
      T (PlanarDbarDisk.dbar φ) = 0) :
    TendstoLocallyUniformlyOn (fun n : ℕ => hN T n) (hLimit T) atTop D := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hD]
  intro K hKD hK
  exact hN_tendstoUniformlyOn_compact T hD hT hann hK hKD

/-- Locally around each point of `D`, the sequence `h_n` is eventually holomorphic on a fixed
open neighborhood. -/
lemma hN_eventually_differentiableOn_nhd (T : (ℂ → ℂ) →ₗ[ℂ] ℂ) {D : Set ℂ} (hD : IsOpen D)
    (hT : ∀ K ⊆ D, IsCompact K → ∃ C, ∀ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g →
      tsupport g ⊆ K → ‖T g‖ ≤ C * supNorm g)
    (hann : ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ D →
      T (PlanarDbarDisk.dbar φ) = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) :
    ∃ U : Set ℂ, IsOpen U ∧ z₀ ∈ U ∧ U ⊆ D ∧
      ∀ᶠ n in atTop, DifferentiableOn ℂ (hN T n) U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD z₀ hz₀
  let U : Set ℂ := Metric.ball z₀ (ε / 4)
  have hε4 : 0 < ε / 4 := by positivity
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hz₀U : z₀ ∈ U := Metric.mem_ball_self hε4
  have hUD : U ⊆ D := by
    intro z hz
    apply hball
    rw [Metric.mem_ball] at hz ⊢
    linarith
  have hsmall : ∀ᶠ n in atTop, 2 * eps n < ε / 4 :=
    two_eps_tendsto_zero.eventually (Iio_mem_nhds hε4)
  have hev : ∀ᶠ n in atTop, ∀ z ∈ U, z ∈ localDomain D n := by
    filter_upwards [hsmall] with n hn z hz
    refine ⟨ε / 4, hε4, ?_⟩
    intro w hw
    apply hball
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hw
    have hz' : dist z z₀ < ε / 4 := by simpa [U, Metric.mem_ball] using hz
    have hle : dist w z₀ ≤ (2 * eps n + ε / 4) + ε / 4 :=
      (dist_triangle w z z₀).trans (add_le_add hw hz'.le)
    linarith
  refine ⟨U, hUopen, hz₀U, hUD, ?_⟩
  filter_upwards [hev] with n hn
  intro z hz
  exact (hN_differentiableAt T hT hann n (hn z hz)).differentiableWithinAt

/-- **Holomorphy of the limit `h`.** -/
lemma hLimit_differentiableOn (T : (ℂ → ℂ) →ₗ[ℂ] ℂ) {D : Set ℂ} (hD : IsOpen D)
    (hT : ∀ K ⊆ D, IsCompact K → ∃ C, ∀ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g →
      tsupport g ⊆ K → ‖T g‖ ≤ C * supNorm g)
    (hann : ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ D →
      T (PlanarDbarDisk.dbar φ) = 0) :
    DifferentiableOn ℂ (hLimit T) D := by
  apply differentiableOn_of_locally_differentiableOn
  intro z₀ hz₀
  obtain ⟨U, hUopen, hz₀U, hUD, hev⟩ := hN_eventually_differentiableOn_nhd T hD hT hann hz₀
  refine ⟨U, hUopen, hz₀U, ?_⟩
  have hloc : TendstoLocallyUniformlyOn (fun n : ℕ => hN T n) (hLimit T) atTop U :=
    (hN_tendstoLocallyUniformlyOn T hD hT hann).mono hUD
  have hdiffU : DifferentiableOn ℂ (hLimit T) U :=
    hloc.differentiableOn hev hUopen
  exact hdiffU.mono Set.inter_subset_right


/-- **Finite-stage distribution identity.**  For a compactly supported smooth test function `g`
supported in `D`, for all sufficiently large `n`,
`T(χ_n ⋆ g) = ∫_D h_n(z) g(z) dz`. -/
lemma hN_integral_repr (T : (ℂ → ℂ) →ₗ[ℂ] ℂ) {D : Set ℂ} (hD : IsOpen D)
    (hT : ∀ K ⊆ D, IsCompact K → ∃ C, ∀ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g →
      tsupport g ⊆ K → ‖T g‖ ≤ C * supNorm g)
    (hann : ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ D →
      T (PlanarDbarDisk.dbar φ) = 0)
    {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgs : HasCompactSupport g)
    (hgD : tsupport g ⊆ D) :
    ∃ N : ℕ, ∀ n ≥ N,
      T (convG g n) = ∫ z in D, hN T n z * g z ∂volume := by
  let K : Set ℂ := tsupport g
  have hK : IsCompact K := hgs
  have hKD : K ⊆ D := hgD
  obtain ⟨δ, hδpos, hthick⟩ := hK.exists_thickening_subset_open hD hKD
  have hsmall : ∀ᶠ n in atTop, 2 * eps n < δ / 2 :=
    two_eps_tendsto_zero.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨N, hNbound⟩ := eventually_atTop.mp hsmall
  let K' : Set ℂ := Metric.cthickening (δ / 2) K
  have hK'comp : IsCompact K' := hK.cthickening
  have hK'D : K' ⊆ D := by
    have hsub : K' ⊆ Metric.thickening δ K :=
      Metric.cthickening_subset_thickening' hδpos (by linarith [hδpos]) K
    exact hsub.trans hthick
  obtain ⟨C, hC⟩ := hT K' hK'D hK'comp
  obtain ⟨T', hT'⟩ := exists_local_extension T hK'comp hC
  refine ⟨N, fun n hn => ?_⟩
  have hn_small : 2 * eps n < δ / 2 := hNbound n hn
  -- Support of `convG g n` is inside `K'`.
  have hconv_tsupp : tsupport (convG g n) ⊆ K' := by
    apply closure_minimal _ hK'comp.isClosed
    intro u hu
    rw [Function.mem_support] at hu
    have hmem : u ∈ Function.support g + Function.support (chi n) := by
      have h := support_convolution_subset (ContinuousLinearMap.mul ℝ ℂ) (μ := volume)
        (f := g) (g := chi n)
      exact h hu
    rw [Set.mem_add] at hmem
    rcases hmem with ⟨a, ha, b, hb, rfl⟩
    have haK : a ∈ K := subset_closure ha
    have hb' : ‖b‖ < 2 * eps n := by
      have hsupp : b ∈ Metric.ball (0 : ℂ) (2 * eps n) := by
        rw [← chi_support n]
        exact hb
      rw [Metric.mem_ball, dist_zero_right] at hsupp
      exact hsupp
    have hmem_thick : a + b ∈ Metric.thickening (δ / 2) K := by
      rw [Metric.mem_thickening_iff]
      refine ⟨a, haK, ?_⟩
      have hdist : dist (a + b) a = ‖b‖ := by
        rw [dist_eq_norm]
        have : a + b - a = b := by ring
        rw [this]
      rw [hdist]
      linarith
    exact (Metric.thickening_subset_cthickening (δ / 2) K) hmem_thick
  have hconv_smooth : ContDiff ℝ (⊤ : ℕ∞) (convG g n) := convG_contDiff hg n
  have hconv_compact : HasCompactSupport (convG g n) :=
    HasCompactSupport.intro hK'comp (fun x hx => by
      by_contra hval
      exact hx (hconv_tsupp (subset_closure (Function.mem_support.mpr hval))))
  let G : ℂ →ᵇ ℂ := toBCF (convG g n) hconv_smooth
    (HasCompactSupport.intro hK'comp (fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (hconv_tsupp h))))
  -- The integrand family.
  let F : ℂ → (ℂ →ᵇ ℂ) := fun z => g z • shiftBCF n z
  have hF_cont : Continuous F := by
    dsimp [F]
    exact hg.continuous.smul (continuous_shiftBCF n)
  have hF_supp : HasCompactSupport F :=
    HasCompactSupport.intro hK (fun z hz => by
      dsimp [F]
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul])
  have hF_int : Integrable F volume :=
    hF_cont.integrable_of_hasCompactSupport hF_supp
  have hG_apply : ∀ w : ℂ, G w = ∫ z : ℂ, (F z) w ∂volume := by
    intro w
    change convG g n w = ∫ z : ℂ, (F z) w ∂volume
    rw [convG_apply]
    apply integral_congr_ae
    filter_upwards with z
    have hFw : (F z) w = g z * chi n (w - z) := by
      dsimp [F]
    rw [hFw]
  have hcomm := T'_integral_apply T' hF_int hG_apply
  have hTG : T' G = T (convG g n) := hT' (convG g n) hconv_smooth hconv_tsupp
  have hTF : ∀ z : ℂ, T' (F z) = g z * hN T n z := by
    intro z
    by_cases hz0 : g z = 0
    · have hzero : F z = 0 := by dsimp [F]; rw [hz0, zero_smul]
      rw [hzero, map_zero, hz0, zero_mul]
    · have hzK : z ∈ K := subset_closure (Function.mem_support.mpr hz0)
      have hshift_tsupp : tsupport (fun w : ℂ => chi n (w - z)) ⊆ K' := by
        refine (tsupport_shift_chi_subset n z).trans ?_
        refine (Metric.closedBall_subset_closedBall ?_).trans
          (Metric.closedBall_subset_cthickening hzK (δ / 2))
        linarith [hn_small]
      have hF_decomp : T' (F z) = g z * T' (shiftBCF n z) := by
        dsimp [F]
        rw [map_smul]
        exact smul_eq_mul _ _
      have hshift_val : T' (shiftBCF n z) = hN T n z := by
        let gz : ℂ → ℂ := fun w => chi n (w - z)
        have hgz_smooth : ContDiff ℝ (⊤ : ℕ∞) gz :=
          (chi_contDiff n).comp (by fun_prop)
        have hcanon := hT' gz hgz_smooth hshift_tsupp
        have hshift_can : shiftBCF n z = toBCF gz hgz_smooth
            (HasCompactSupport.intro hK'comp (fun x hx =>
              image_eq_zero_of_notMem_tsupport (fun h => hx (hshift_tsupp h)))) := by
          apply toBCF_congr gz hgz_smooth
        rw [hshift_can, hcanon]
        rfl
      rw [hF_decomp, hshift_val]
  have hTF_int : ∫ z : ℂ, T' (F z) ∂volume = ∫ z : ℂ, hN T n z * g z ∂volume := by
    rw [show (fun z : ℂ => T' (F z)) = fun z : ℂ => g z * hN T n z from funext hTF]
    apply integral_congr_ae
    filter_upwards with z
    ring
  have hSet : ∫ z : ℂ, hN T n z * g z ∂volume
      = ∫ z in D, hN T n z * g z ∂volume := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hnot : z ∉ tsupport g := fun h => hz (hgD h)
    rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
  rw [← hTG, hcomm, hTF_int, hSet]


/-- Support estimate for `convG g n = g ⋆ χ_n`. -/
lemma tsupport_convG_subset (g : ℂ → ℂ) (n : ℕ) {K : Set ℂ} (hgK : tsupport g ⊆ K)
    {δ : ℝ} (hn : 2 * eps n < δ / 2) :
    tsupport (convG g n) ⊆ Metric.cthickening (δ / 2) K := by
  apply closure_minimal _ Metric.isClosed_cthickening
  intro u hu
  rw [Function.mem_support] at hu
  have hmem : u ∈ Function.support g + Function.support (chi n) := by
    have h := support_convolution_subset (ContinuousLinearMap.mul ℝ ℂ) (μ := volume)
      (f := g) (g := chi n)
    exact h hu
  rw [Set.mem_add] at hmem
  rcases hmem with ⟨a, ha, b, hb, rfl⟩
  have haK : a ∈ K := hgK (subset_closure ha)
  have hb' : ‖b‖ < 2 * eps n := by
    have hsupp : b ∈ Metric.ball (0 : ℂ) (2 * eps n) := by
      rw [← chi_support n]
      exact hb
    rw [Metric.mem_ball, dist_zero_right] at hsupp
    exact hsupp
  have hmem_thick : a + b ∈ Metric.thickening (δ / 2) K := by
    rw [Metric.mem_thickening_iff]
    refine ⟨a, haK, ?_⟩
    have hdist : dist (a + b) a = ‖b‖ := by
      rw [dist_eq_norm]
      have : a + b - a = b := by ring
      rw [this]
    rw [hdist]
    linarith
  exact (Metric.thickening_subset_cthickening (δ / 2) K) hmem_thick

/-- **Convergence of `T(convG g n)` to `T g`.** -/
lemma T_convG_tendsto (T : (ℂ → ℂ) →ₗ[ℂ] ℂ) {D : Set ℂ} (hD : IsOpen D)
    (hT : ∀ K ⊆ D, IsCompact K → ∃ C, ∀ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g →
      tsupport g ⊆ K → ‖T g‖ ≤ C * supNorm g)
    {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgs : HasCompactSupport g)
    (hgD : tsupport g ⊆ D) :
    Tendsto (fun n : ℕ => T (convG g n)) atTop (𝓝 (T g)) := by
  let K : Set ℂ := tsupport g
  have hK : IsCompact K := hgs
  obtain ⟨δ, hδpos, hthick⟩ := hK.exists_thickening_subset_open hD hgD
  have hsmall : ∀ᶠ n in atTop, 2 * eps n < δ / 2 :=
    two_eps_tendsto_zero.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨N, hNbound⟩ := eventually_atTop.mp hsmall
  let K' : Set ℂ := Metric.cthickening (δ / 2) K
  have hK'comp : IsCompact K' := hK.cthickening
  have hK'D : K' ⊆ D := by
    have hsub : K' ⊆ Metric.thickening δ K :=
      Metric.cthickening_subset_thickening' hδpos (by linarith [hδpos]) K
    exact hsub.trans hthick
  obtain ⟨C, hC⟩ := hT K' hK'D hK'comp
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right C 0
  -- Uniform convergence of `convG g n` to `g`.
  have hunif := convG_tendstoUniformly hg.continuous hgs
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdenpos : 0 < C' + 1 := by positivity
  have hε' : 0 < ε / (C' + 1) := div_pos hε hdenpos
  rw [Metric.tendstoUniformly_iff] at hunif
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hunif (ε / (C' + 1)) hε')
  refine ⟨max N M, fun n hn => ?_⟩
  have hnN : n ≥ N := le_trans (le_max_left _ _) hn
  have hnM : n ≥ M := le_trans (le_max_right _ _) hn
  have hn_small : 2 * eps n < δ / 2 := hNbound n hnN
  have hconv_tsupp : tsupport (convG g n) ⊆ K' := by
    have h := tsupport_convG_subset g n (K := K) (subset_refl K) hn_small
    exact h
  have hg_tsupp : tsupport g ⊆ K' := (Metric.self_subset_cthickening K).trans
    (Metric.cthickening_mono (by positivity) K)
  have hdiff_tsupp : tsupport (convG g n - g) ⊆ K' := by
    apply closure_minimal _ hK'comp.isClosed
    intro z hz
    rw [Function.mem_support] at hz
    by_contra hzK
    have h1 : convG g n z = 0 := by
      by_contra hval
      exact hzK (hconv_tsupp (subset_closure (Function.mem_support.mpr hval)))
    have h2 : g z = 0 := by
      by_contra hval
      exact hzK (hg_tsupp (subset_closure (Function.mem_support.mpr hval)))
    exact hz (by simp [h1, h2])
  have hdiff_smooth : ContDiff ℝ (⊤ : ℕ∞) (convG g n - g) :=
    (convG_contDiff hg n).sub hg
  have hbdd_diff : BddAbove (Set.range fun z => ‖(convG g n - g) z‖) :=
    bddAbove_range_norm_of_hasCompactSupport hdiff_smooth.continuous
      (HasCompactSupport.intro hK'comp (fun z hz => by
        by_contra hval
        exact hz (hdiff_tsupp (subset_closure (Function.mem_support.mpr hval)))))
  have hsupdiff : supNorm (convG g n - g) ≤ ε / (C' + 1) := by
    refine ciSup_le (fun z => ?_)
    have hz := hM n hnM z
    rw [dist_eq_norm] at hz
    simpa [Pi.sub_apply, norm_sub_rev] using hz.le
  have hCb := hC (convG g n - g) hdiff_smooth hdiff_tsupp
  have hbound : ‖T (convG g n - g)‖ ≤ C' * (ε / (C' + 1)) := by
    calc
      ‖T (convG g n - g)‖ ≤ C * supNorm (convG g n - g) := hCb
      _ ≤ C' * supNorm (convG g n - g) :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) (supNorm_nonneg hbdd_diff)
      _ ≤ C' * (ε / (C' + 1)) := mul_le_mul_of_nonneg_left hsupdiff hC'
  have hCε : C' * (ε / (C' + 1)) < ε := by
    have hratio : C' / (C' + 1) < 1 := by
      rw [div_lt_one hdenpos]
      linarith
    have : C' * (ε / (C' + 1)) = (C' / (C' + 1)) * ε := by ring
    rw [this]
    nlinarith
  have hTeq : T (convG g n) - T g = T (convG g n - g) := by
    rw [← map_sub]
  have hdist : dist (T (convG g n)) (T g) < ε := by
    rw [dist_eq_norm, hTeq]
    exact lt_of_le_of_lt hbound hCε
  exact hdist


/-- **Pointwise-in-`n` convergence of the integral representation**:
`∫_D h_n g → ∫_D h g` for compactly supported smooth `g`. -/
lemma hN_integral_tendsto (T : (ℂ → ℂ) →ₗ[ℂ] ℂ) {D : Set ℂ} (hD : IsOpen D)
    (hT : ∀ K ⊆ D, IsCompact K → ∃ C, ∀ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g →
      tsupport g ⊆ K → ‖T g‖ ≤ C * supNorm g)
    (hann : ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ D →
      T (PlanarDbarDisk.dbar φ) = 0)
    {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgs : HasCompactSupport g)
    (hgD : tsupport g ⊆ D) :
    Tendsto (fun n : ℕ => ∫ z in D, hN T n z * g z ∂volume) atTop
      (𝓝 (∫ z in D, hLimit T z * g z ∂volume)) := by
  let K : Set ℂ := tsupport g
  have hK : IsCompact K := hgs
  obtain ⟨δ, hδpos, hthick⟩ := hK.exists_thickening_subset_open hD hgD
  have hsmall : ∀ᶠ n in atTop, 2 * eps n < δ / 2 :=
    two_eps_tendsto_zero.eventually (Iio_mem_nhds (by positivity))
  have hKloc : ∀ᶠ n in atTop, K ⊆ localDomain D n := by
    filter_upwards [hsmall] with n hn z hz
    refine ⟨δ / 2, by positivity, ?_⟩
    intro w hw
    apply hthick
    rw [Metric.mem_thickening_iff]
    refine ⟨z, hz, ?_⟩
    rw [Metric.mem_closedBall] at hw
    linarith
  have hcontOn : ∀ᶠ n in atTop, ContinuousOn (fun z : ℂ => hN T n z * g z) K := by
    filter_upwards [hKloc] with n hn z hz
    have hcont : ContinuousAt (hN T n) z :=
      (hN_differentiableAt T hT hann n (hn hz)).continuousAt
    exact (hcont.mul hg.continuous.continuousAt).continuousWithinAt
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (fun z : ℂ => hN T n z * g z) volume := by
    filter_upwards [hcontOn] with n hn
    have hmeasK : AEStronglyMeasurable (fun z : ℂ => hN T n z * g z) (volume.restrict K) :=
      hn.aestronglyMeasurable hK.isClosed.measurableSet
    have heq : (fun z : ℂ => hN T n z * g z)
        = K.indicator (fun z : ℂ => hN T n z * g z) := by
      funext z
      by_cases hz : z ∈ K
      · simp [hz]
      · have hz0 : g z = 0 := by
          by_contra hval
          exact hz (subset_closure (Function.mem_support.mpr hval))
        simp [hz, hz0]
    rw [heq]
    exact (aestronglyMeasurable_indicator_iff hK.isClosed.measurableSet).mpr hmeasK
  -- Uniform bound on `h_n` on `K` eventually.
  have hlim_contOn : ContinuousOn (hLimit T) K :=
    (hLimit_differentiableOn T hD hT hann).continuousOn.mono hgD
  obtain ⟨Bh, hBh⟩ := hK.exists_bound_of_continuousOn hlim_contOn
  let B : ℝ := max (Bh + 1) 1
  have hB1 : 1 ≤ B := le_max_right _ _
  have hunif := hN_tendstoUniformlyOn_compact T hD hT hann hK hgD
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  have hevB : ∀ᶠ n in atTop, ∀ z ∈ K, ‖hN T n z‖ ≤ B := by
    filter_upwards [hunif 1 zero_lt_one] with n hn z hz
    have hd : dist (hLimit T z) (hN T n z) < 1 := hn z hz
    rw [dist_eq_norm] at hd
    calc
      ‖hN T n z‖ = ‖hLimit T z - (hLimit T z - hN T n z)‖ := by
        congr 1; ring
      _ ≤ ‖hLimit T z‖ + ‖hLimit T z - hN T n z‖ := norm_sub_le _ _
      _ ≤ B := by
        have h1 : ‖hLimit T z‖ ≤ Bh := hBh z hz
        have h2 : ‖hLimit T z - hN T n z‖ ≤ 1 := le_of_lt hd
        have h3 : Bh + 1 ≤ B := le_max_left _ _
        linarith
  have hbound : ∀ᶠ n in atTop, ∀ᵐ z : ℂ ∂volume,
      ‖hN T n z * g z‖ ≤ B * ‖g z‖ := by
    filter_upwards [hevB] with n hn
    apply Filter.Eventually.of_forall
    intro z
    by_cases hz : z ∈ K
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hn z hz) (norm_nonneg (g z))
    · have hz0 : g z = 0 := by
        by_contra hval
        exact hz (subset_closure (Function.mem_support.mpr hval))
      simp [hz0]
  have hgint : Integrable g volume := hg.continuous.integrable_of_hasCompactSupport hgs
  have hbound_int : Integrable (fun z : ℂ => B * ‖g z‖) volume :=
    hgint.norm.const_mul B
  have hlim : ∀ᵐ z : ℂ ∂volume,
      Tendsto (fun n : ℕ => hN T n z * g z) atTop (𝓝 (hLimit T z * g z)) := by
    apply Filter.Eventually.of_forall
    intro z
    by_cases hz : z ∈ D
    · exact (hN_tendsto_hLimit T hD hT hann hz).mul_const (g z)
    · have hgz : g z = 0 := by
        have hnot : z ∉ tsupport g := fun h => hz (hgD h)
        exact image_eq_zero_of_notMem_tsupport hnot
      simp [hgz]
  have hconv := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := atTop)
    (F := fun n : ℕ => fun z : ℂ => hN T n z * g z)
    (f := fun z : ℂ => hLimit T z * g z)
    (bound := fun z : ℂ => B * ‖g z‖)
    hmeas hbound hbound_int hlim
  have hset_n : ∀ n : ℕ, ∫ z in D, hN T n z * g z ∂volume
      = ∫ z : ℂ, hN T n z * g z ∂volume := by
    intro n
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hgz : g z = 0 := by
      have hnot : z ∉ tsupport g := fun h => hz (hgD h)
      exact image_eq_zero_of_notMem_tsupport hnot
    simp [hgz]
  have hset_lim : ∫ z in D, hLimit T z * g z ∂volume
      = ∫ z : ℂ, hLimit T z * g z ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hgz : g z = 0 := by
      have hnot : z ∉ tsupport g := fun h => hz (hgD h)
      exact image_eq_zero_of_notMem_tsupport hnot
    simp [hgz]
  have hfun : (fun n : ℕ => ∫ z in D, hN T n z * g z ∂volume)
      = fun n : ℕ => ∫ z : ℂ, hN T n z * g z ∂volume := funext hset_n
  rw [hfun, hset_lim]
  exact hconv


lemma convR_tendsto_pointwise (r : ℝ) (u : ℂ) :
    Tendsto (fun n : ℕ => convR r n u) atTop (𝓝 (psiR r u)) := by
  have h := convR_tendstoUniformly r
  rw [Metric.tendstoUniformly_iff] at h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h ε hε)
  refine ⟨N, fun n hn => ?_⟩
  have hnu := hN n hn u
  simpa [dist_comm] using hnu

/-- Convergence of `∫ f(w) convR r n (w - z₀) dw` to `∫ f(w) ψ_r(w - z₀) dw`
for a function continuous on a closed ball around `z₀`. -/
lemma tendsto_integral_mul_convR {f : ℂ → ℂ} {z0 : ℂ} {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hR : 2 * r < δ / 4)
    (hf : ContinuousOn f (Metric.closedBall z0 (δ / 2))) :
    Tendsto (fun n : ℕ => ∫ w : ℂ, f w * convR r n (w - z0) ∂volume) atTop
      (𝓝 (∫ w : ℂ, f w * psiR r (w - z0) ∂volume)) := by
  let K : Set ℂ := Metric.closedBall z0 (δ / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  let Bf : ℝ := max C 0
  have hBf : 0 ≤ Bf := le_max_right C 0
  have hsmall : ∀ᶠ n in atTop, 2 * eps n < δ / 4 :=
    two_eps_tendsto_zero.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hsmall
  have hconv_unif := convR_tendstoUniformly r
  rw [Metric.tendstoUniformly_iff] at hconv_unif
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hconv_unif 1 zero_lt_one)
  let N : ℕ := max N0 N1
  -- Support containment for `n ≥ N`.
  have hsupp : ∀ n ≥ N, tsupport (fun w : ℂ => convR r n (w - z0)) ⊆ K := by
    intro n hn
    have hn0 : n ≥ N0 := le_trans (le_max_left _ _) hn
    have hn_small : 2 * eps n < δ / 4 := hN0 n hn0
    have hsub : tsupport (fun w : ℂ => convR r n (w - z0)) ⊆
        Metric.closedBall z0 (2 * r + 2 * eps n) := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro w hw
      rw [Function.mem_support] at hw
      have hmem := convR_support_subset hr n hw
      rw [Metric.mem_ball, dist_zero_right] at hmem
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hmem.le
    refine hsub.trans ?_
    apply Metric.closedBall_subset_closedBall
    linarith
  -- Measurability eventually.
  have hcontOn : ∀ᶠ n in atTop, ContinuousOn (fun w : ℂ => f w * convR r n (w - z0)) K := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hconv_smooth : Continuous (fun w : ℂ => convR r n (w - z0)) :=
      ((convR_contDiff r n).comp (by fun_prop)).continuous
    exact hf.mul hconv_smooth.continuousOn
  have hmeas : ∀ᶠ n in atTop,
      AEStronglyMeasurable (fun w : ℂ => f w * convR r n (w - z0)) volume := by
    filter_upwards [hcontOn, eventually_ge_atTop N] with n hn hnN
    have hmeasK : AEStronglyMeasurable (fun w : ℂ => f w * convR r n (w - z0))
        (volume.restrict K) :=
      hn.aestronglyMeasurable hK.isClosed.measurableSet
    have hzero_out : ∀ w, w ∉ K → f w * convR r n (w - z0) = 0 := by
      intro w hw
      have h0 : convR r n (w - z0) = 0 := by
        by_contra hval
        exact hw (hsupp n hnN (subset_closure (Function.mem_support.mpr hval)))
      rw [h0, mul_zero]
    have heq : (fun w : ℂ => f w * convR r n (w - z0))
        = K.indicator (fun w : ℂ => f w * convR r n (w - z0)) := by
      funext w
      by_cases hw : w ∈ K
      · simp [hw]
      · rw [Set.indicator_of_notMem hw, hzero_out w hw]
    rw [heq]
    exact (aestronglyMeasurable_indicator_iff hK.isClosed.measurableSet).mpr hmeasK
  -- Dominating function.
  let bound : ℂ → ℝ := K.indicator (fun w : ℂ => Bf * (‖psiR r (w - z0)‖ + 1))
  have hbound_cont : Continuous (fun w : ℂ => Bf * (‖psiR r (w - z0)‖ + 1)) := by
    have hcont : Continuous (fun w : ℂ => psiR r (w - z0)) :=
      (psiR_continuous r).comp (by fun_prop)
    exact continuous_const.mul (hcont.norm.add continuous_const)
  have hbound_int : Integrable bound volume := by
    have hOn : IntegrableOn (fun w : ℂ => Bf * (‖psiR r (w - z0)‖ + 1)) K volume :=
      hbound_cont.continuousOn.integrableOn_compact hK
    exact hOn.integrable_indicator hK.isClosed.measurableSet
  have h_bound : ∀ᶠ n in atTop, ∀ᵐ w : ℂ ∂volume,
      ‖f w * convR r n (w - z0)‖ ≤ bound w := by
    filter_upwards [eventually_ge_atTop N] with n hn
    apply Filter.Eventually.of_forall
    intro w
    by_cases hw : w ∈ K
    · have hf_bound : ‖f w‖ ≤ Bf := by
        have h := hC w hw
        have hle : C ≤ Bf := le_max_left C 0
        linarith
      have hconv_bound : ‖convR r n (w - z0)‖ ≤ ‖psiR r (w - z0)‖ + 1 := by
        have hn1 : n ≥ N1 := le_trans (le_max_right _ _) hn
        have h := hN1 n hn1 (w - z0)
        rw [dist_eq_norm] at h
        have h' : ‖convR r n (w - z0) - psiR r (w - z0)‖ < 1 := by
          simpa [norm_sub_rev] using h
        have htri := norm_add_le (convR r n (w - z0) - psiR r (w - z0)) (psiR r (w - z0))
        have hdecomp : convR r n (w - z0)
            = (convR r n (w - z0) - psiR r (w - z0)) + psiR r (w - z0) := by ring
        rw [hdecomp]
        linarith
      calc
        ‖f w * convR r n (w - z0)‖ = ‖f w‖ * ‖convR r n (w - z0)‖ := norm_mul _ _
        _ ≤ Bf * (‖psiR r (w - z0)‖ + 1) :=
              mul_le_mul hf_bound hconv_bound (norm_nonneg _) hBf
        _ = bound w := by simp [bound, hw]
    · have h0 : convR r n (w - z0) = 0 := by
        by_contra hval
        exact hw (hsupp n hn (subset_closure (Function.mem_support.mpr hval)))
      have hz : ‖f w * convR r n (w - z0)‖ = 0 := by simp [h0]
      rw [hz]
      exact Set.indicator_nonneg (fun _ _ => by positivity) w
  -- Pointwise convergence.
  have hlim : ∀ᵐ w : ℂ ∂volume,
      Tendsto (fun n : ℕ => f w * convR r n (w - z0)) atTop
        (𝓝 (f w * psiR r (w - z0))) := by
    apply Filter.Eventually.of_forall
    intro w
    exact (convR_tendsto_pointwise r (w - z0)).const_mul (f w)
  have hconv := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := atTop)
    (F := fun n : ℕ => fun w : ℂ => f w * convR r n (w - z0))
    (f := fun w : ℂ => f w * psiR r (w - z0))
    (bound := bound) hmeas h_bound hbound_int hlim
  exact hconv


/-- Mean value in the shifted variable form. -/
lemma integral_mul_psiR_sub_eq {f : ℂ → ℂ} {z : ℂ} {R r : ℝ}
    (hr : 0 < r) (hR : 2 * r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z R)) :
    ∫ w : ℂ, f w * psiR r (w - z) ∂volume = f z := by
  have h := integral_mul_psiR_eq (f := f) (z := z) (R := R) (r := r) hr hR hf
  have htrans : ∫ w : ℂ, f w * psiR r (w - z) ∂volume
      = ∫ y : ℂ, f (z + y) * psiR r y ∂volume := by
    rw [← MeasureTheory.integral_add_left_eq_self
      (fun w : ℂ => f w * psiR r (w - z)) z]
    apply integral_congr_ae
    filter_upwards with y
    have hy : z + y - z = y := by ring
    rw [hy]
  rw [htrans, h]

/-- **Uniqueness/equality of holomorphic functions from their action on test functions.** -/
theorem holo_eq_of_integral_eq {D : Set ℂ} (hD : IsOpen D)
    {h₁ h₂ : ℂ → ℂ} (h₁holo : DifferentiableOn ℂ h₁ D) (h₂holo : DifferentiableOn ℂ h₂ D)
    (hint : ∀ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ D →
      ∫ z in D, h₁ z * g z ∂volume = ∫ z in D, h₂ z * g z ∂volume) :
    Set.EqOn h₁ h₂ D := by
  intro z0 hz0
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hD z0 hz0
  let r : ℝ := δ / 16
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hR : 2 * r < δ / 4 := by dsimp [r]; linarith
  have hR2 : 2 * r < δ / 2 := by linarith
  -- Eventual support containment for the test functions `convR r n (· - z₀)`.
  have hsmall : ∀ᶠ n in atTop, 2 * eps n < δ / 8 :=
    two_eps_tendsto_zero.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨N, hNbound⟩ := eventually_atTop.mp hsmall
  have hcont₁ : ContinuousOn h₁ (Metric.closedBall z0 (δ / 2)) :=
    h₁holo.continuousOn.mono
      ((Metric.closedBall_subset_ball (by linarith [hδpos] : δ / 2 < δ)).trans hball)
  have hcont₂ : ContinuousOn h₂ (Metric.closedBall z0 (δ / 2)) :=
    h₂holo.continuousOn.mono
      ((Metric.closedBall_subset_ball (by linarith [hδpos] : δ / 2 < δ)).trans hball)
  let gd : ℕ → ℂ → ℂ := fun n w => convR r n (w - z0)
  have hgd_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (gd n) := fun n => by
    dsimp [gd]
    exact (convR_contDiff r n).comp (by fun_prop)
  have hgd_tsupp : ∀ n, tsupport (gd n) ⊆ Metric.closedBall z0 (2 * r + 2 * eps n) := by
    intro n
    apply closure_minimal _ Metric.isClosed_closedBall
    intro w hw
    rw [Function.mem_support] at hw
    have hmem := convR_support_subset hrpos n hw
    rw [Metric.mem_ball, dist_zero_right] at hmem
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hmem.le
  have hgd_compact : ∀ n, HasCompactSupport (gd n) := by
    intro n
    refine HasCompactSupport.intro (isCompact_closedBall z0 (2 * r + 2 * eps n)) ?_
    intro w hw
    by_contra hval
    exact hw (hgd_tsupp n (subset_closure (Function.mem_support.mpr hval)))
  have hgd_D : ∀ᶠ n in atTop, tsupport (gd n) ⊆ D := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn_small : 2 * eps n < δ / 8 := hNbound n hn
    have hrδ : 2 * r = δ / 8 := by dsimp [r]; ring
    refine (hgd_tsupp n).trans ?_
    refine (Metric.closedBall_subset_ball ?_).trans hball
    linarith [hn_small, hrδ, hδpos]
  -- Eventual equality of the full-line integrals.
  have heq_ev : ∀ᶠ n in atTop,
      ∫ w : ℂ, h₁ w * gd n w ∂volume = ∫ w : ℂ, h₂ w * gd n w ∂volume := by
    filter_upwards [hgd_D, eventually_ge_atTop N] with n hnD hnN
    have hn_small : 2 * eps n < δ / 8 := hNbound n hnN
    have hgd_tsupp_D : tsupport (gd n) ⊆ D := hnD
    have hint_n := hint (gd n) (hgd_smooth n) (hgd_compact n) hgd_tsupp_D
    have hset₁ : ∫ w in D, h₁ w * gd n w ∂volume
        = ∫ w : ℂ, h₁ w * gd n w ∂volume := by
      apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      intro w hw
      have h0 : gd n w = 0 := by
        by_contra hval
        exact hw (hgd_tsupp_D (subset_closure (Function.mem_support.mpr hval)))
      simp [h0]
    have hset₂ : ∫ w in D, h₂ w * gd n w ∂volume
        = ∫ w : ℂ, h₂ w * gd n w ∂volume := by
      apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      intro w hw
      have h0 : gd n w = 0 := by
        by_contra hval
        exact hw (hgd_tsupp_D (subset_closure (Function.mem_support.mpr hval)))
      simp [h0]
    rw [← hset₁, ← hset₂]
    exact hint_n
  -- Convergence of the integrals for `h₁` and `h₂`.
  have hlim₁ := tendsto_integral_mul_convR (f := h₁) hrpos hδpos hR hcont₁
  have hlim₂ := tendsto_integral_mul_convR (f := h₂) hrpos hδpos hR hcont₂
  have heq_ev' : (fun n : ℕ => ∫ w : ℂ, h₁ w * convR r n (w - z0) ∂volume)
      =ᶠ[atTop] fun n : ℕ => ∫ w : ℂ, h₂ w * convR r n (w - z0) ∂volume := by
    filter_upwards [heq_ev] with n hn
    simpa [gd] using hn
  have hlim₂' : Tendsto (fun n : ℕ => ∫ w : ℂ, h₂ w * convR r n (w - z0) ∂volume)
      atTop (𝓝 (∫ w : ℂ, h₁ w * psiR r (w - z0) ∂volume)) :=
    hlim₁.congr' heq_ev' 
  have hLimEq : ∫ w : ℂ, h₁ w * psiR r (w - z0) ∂volume
      = ∫ w : ℂ, h₂ w * psiR r (w - z0) ∂volume :=
    tendsto_nhds_unique hlim₂' hlim₂
  -- Mean value identifies both limits with the values at `z₀`.
  have hballD : Metric.ball z0 (δ / 2) ⊆ D :=
    (Metric.ball_subset_ball (by linarith [hδpos] : δ / 2 ≤ δ)).trans hball
  have hm₁ := integral_mul_psiR_sub_eq (f := h₁) (z := z0) (R := δ / 2) (r := r)
    hrpos hR2 (h₁holo.mono hballD)
  have hm₂ := integral_mul_psiR_sub_eq (f := h₂) (z := z0) (R := δ / 2) (r := r)
    hrpos hR2 (h₂holo.mono hballD)
  rw [← hm₁, hLimEq, hm₂]


/-- **Planar Weyl lemma for `∂̄`.**  Let `D ⊆ ℂ` be open and let
`T : (ℂ → ℂ) →ₗ[ℂ] ℂ` be complex-linear, bounded in sup norm on smooth functions
supported in compact subsets of `D`, and satisfy `T(∂̄ φ) = 0` for all smooth `φ` supported
in `D`.  Then `T` is represented by a holomorphic function `h` on `D` against Lebesgue
measure. -/
theorem planar_weyl {D : Set ℂ} (hD : IsOpen D) (T : (ℂ → ℂ) →ₗ[ℂ] ℂ)
    (hT : ∀ K ⊆ D, IsCompact K → ∃ C, ∀ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g →
      tsupport g ⊆ K → ‖T g‖ ≤ C * supNorm g)
    (hann : ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ D →
      T (PlanarDbarDisk.dbar φ) = 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h D ∧
      ∀ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
        tsupport g ⊆ D → T g = ∫ z in D, h z * g z ∂volume := by
  refine ⟨hLimit T, hLimit_differentiableOn T hD hT hann, ?_⟩
  intro g hg hgs hgD
  obtain ⟨N, hN_eq⟩ := hN_integral_repr T hD hT hann hg hgs hgD
  have hlim_T := T_convG_tendsto T hD hT hg hgs hgD
  have hlim_int := hN_integral_tendsto T hD hT hann hg hgs hgD
  have heq_ev : ∀ᶠ n in atTop, T (convG g n)
      = ∫ z in D, hN T n z * g z ∂volume :=
    eventually_atTop.mpr ⟨N, hN_eq⟩
  have hlim_int_to_Tg : Tendsto (fun n : ℕ => ∫ z in D, hN T n z * g z ∂volume)
      atTop (𝓝 (T g)) := hlim_T.congr' heq_ev
  exact tendsto_nhds_unique hlim_int_to_Tg hlim_int

/-- **Uniqueness of the representing holomorphic function.** -/
theorem planar_weyl_unique {D : Set ℂ} (hD : IsOpen D) (T : (ℂ → ℂ) →ₗ[ℂ] ℂ)
    (hT : ∀ K ⊆ D, IsCompact K → ∃ C, ∀ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g →
      tsupport g ⊆ K → ‖T g‖ ≤ C * supNorm g)
    (hann : ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ D →
      T (PlanarDbarDisk.dbar φ) = 0)
    {h₁ h₂ : ℂ → ℂ} (h₁holo : DifferentiableOn ℂ h₁ D) (h₂holo : DifferentiableOn ℂ h₂ D)
    (h₁rep : ∀ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ D → T g = ∫ z in D, h₁ z * g z ∂volume)
    (h₂rep : ∀ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ D → T g = ∫ z in D, h₂ z * g z ∂volume) :
    Set.EqOn h₁ h₂ D := by
  apply holo_eq_of_integral_eq hD h₁holo h₂holo
  intro g hg hgs hgD
  rw [← h₁rep g hg hgs hgD, h₂rep g hg hgs hgD]


/-- **Bounded-domain form** matching the exact interface of `SerreDuality.md` §6.5.
For bounded open `D`, every smooth function with support in `D` automatically has compact
support, so the `HasCompactSupport` hypothesis can be dropped from the conclusion. -/
theorem planar_weyl_of_bounded {D : Set ℂ} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (T : (ℂ → ℂ) →ₗ[ℂ] ℂ)
    (hT : ∀ K ⊆ D, IsCompact K → ∃ C, ∀ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g →
      tsupport g ⊆ K → ‖T g‖ ≤ C * supNorm g)
    (hann : ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ D →
      T (PlanarDbarDisk.dbar φ) = 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h D ∧
      ∀ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g → tsupport g ⊆ D →
        T g = ∫ z in D, h z * g z ∂volume := by
  obtain ⟨h, hholo, hrep⟩ := planar_weyl hD T hT hann
  refine ⟨h, hholo, fun g hg hgD => ?_⟩
  exact hrep g hg (isCompact_of_isClosed_isBounded (isClosed_tsupport g) (hDb.subset hgD)) hgD


end PlanarWeyl


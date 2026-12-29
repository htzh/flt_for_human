/-
SHELF COPY -- imported by nothing, and superseded as mathematics: the polynomial-weighted shifted
Poisson law it develops one dimension at a time is `CompletedDedekindZeta/Poisson.lean`'s
`poissonLaw_poly`/`poissonLaw_poly_shift`, which is the route the ray-class inversion takes. It is kept
here rather than in the library so the live cost of `CompletedRayL` counts only what the row consumes;
it carries no `spec-pin:` wire (the pin it was ported from is counted once, by
Reserve/NumberTheory/CompletedRayL/PinRecord.lean). See Reserve/README.md.

  The one-dimensional polynomial × Gaussian transform, and its Poisson summation.

  The unfolding's inversion needs two facts that mathlib does not have: the Fourier transform of
  `x ↦ x · exp (-π a x² + 2π b x)`, and the resulting **odd** Poisson summation

    `∑' n : ℤ, n · exp (-π a n² + 2π b n) = a^{-1/2} ∑' n, (-i (n + ib)/a) · exp (-(π/a) (n + ib)²)`.

  The first is the moment `∫ x · exp (-π a x² + c x) dx = a^{-1/2} (c/(2πa)) exp (c²/(4πa))`, which is
  not in mathlib and is proved here from the total derivative `(-2bx + c) exp (-b x² + c x)` integrating
  to `0` over `ℝ` (the even integral being mathlib's `integral_cexp_quadratic`); the second is
  `Real.tsum_eq_tsum_fourier_of_rpow_decay` fed with the two decay estimates for a Gaussian and for a
  linear × Gaussian. Nothing here mentions a number field: this is the analytic core of the pin's
  `oddGaussian`/`gaussFT`/`fourier_oddGaussian` (`P2M/Sol/S_M4aTorus_completedRayL_fe.lean:3375-3560`),
  ported to mathlib's Fourier API.

-/
module

public import FLTForHuman.Analysis.Fourier.PoissonSummationPi
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import FLTForHuman.NumberTheory.NumberField.CompletedDedekindZeta.Poisson
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

set_option autoImplicit false

open Real Set MeasureTheory Filter Asymptotics intervalIntegral
open scoped Real Topology FourierTransform RealInnerProductSpace
open Complex hiding exp continuous_exp

noncomputable section

namespace NumberField.RayClassLSeries

namespace RayGauss


/-- The Gaussian `x ↦ exp (-b x² + c x)` is integrable for `b > 0`. -/
theorem integrable_cexp_neg_mul_sq_add_mul {b : ℝ} (hb : 0 < b) (c : ℂ) :
    Integrable fun x : ℝ => cexp (-(b : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ)) := by
  have h := integrable_cexp_quadratic (b := (b : ℂ)) (by simpa using hb) c 0
  simpa only [add_zero] using h

/-- The first moment of a Gaussian with a real quadratic coefficient:
`∫ x · exp (-b x² + c x) dx = (c / 2b) · (π / b)^{1/2} · exp (c² / 4b)`. -/
theorem integral_mul_cexp_neg_mul_sq_add_mul {b : ℝ} (hb : 0 < b) (c : ℂ) :
    ∫ x : ℝ, ((x : ℂ) * cexp (-(b : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ)))
      = c / (2 * (b : ℂ)) * ((π : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) * cexp (c ^ 2 / (4 * (b : ℂ))) := by
  have hbC : ((b : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hre : (-(b : ℂ)).re < 0 := by
    rw [Complex.neg_re, Complex.ofReal_re]
    linarith
  set g : ℝ → ℂ := fun x => cexp (-(b : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ)) with hg
  have hgint : Integrable g := integrable_cexp_neg_mul_sq_add_mul hb c
  have hxgint : Integrable fun x : ℝ => (x : ℂ) * g x := by
    have hbase : Integrable fun x : ℝ => |x| * rexp (-(b / 2) * x ^ 2) := by
      have h := (integrable_mul_exp_neg_mul_sq (b := b / 2) (by positivity)).norm
      simpa [Real.norm_eq_abs, abs_mul] using h
    have hmeas : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) * g x) volume := by
      rw [hg]; fun_prop
    refine (hbase.mul_const (rexp (c.re ^ 2 / (2 * b)))).mono' hmeas
      (Eventually.of_forall fun x => ?_)
    have hexp : rexp (-b * x ^ 2 + c.re * x)
        ≤ rexp (-(b / 2) * x ^ 2 + c.re ^ 2 / (2 * b)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [← sub_nonneg]
      have key : -(b / 2) * x ^ 2 + c.re ^ 2 / (2 * b) - (-b * x ^ 2 + c.re * x)
          = (b * x - c.re) ^ 2 / (2 * b) := by
        field_simp
        ring
      rw [key]
      exact div_nonneg (sq_nonneg _) (by positivity)
    have hsqre : ((x : ℂ) ^ 2).re = x ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hsqim : ((x : ℂ) ^ 2).im = 0 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_im]
    have hre' : ((-(b : ℂ)) * (x : ℂ) ^ 2 + c * (x : ℂ)).re = -b * x ^ 2 + c.re * x := by
      rw [Complex.add_re, Complex.mul_re, Complex.mul_re, hsqre, hsqim, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im]
      ring
    calc ‖(x : ℂ) * g x‖
        = |x| * rexp (-b * x ^ 2 + c.re * x) := by
          rw [hg]
          rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, hre']
      _ ≤ |x| * rexp (-(b / 2) * x ^ 2 + c.re ^ 2 / (2 * b)) :=
          mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
      _ = |x| * rexp (-(b / 2) * x ^ 2) * rexp (c.re ^ 2 / (2 * b)) := by
          rw [Real.exp_add]; ring
  have h1int : Integrable fun x : ℝ => ((-(b : ℂ)) * 2) * ((x : ℂ) * g x) :=
    hxgint.const_mul _
  have h2int : Integrable fun x : ℝ => c * g x := hgint.const_mul c
  have hfin : Integrable fun x : ℝ => ((-(b : ℂ)) * (2 * (x : ℂ)) + c) * g x := by
    refine (h1int.add h2int).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    ring
  have hderiv : ∀ x : ℝ,
      HasDerivAt g (((-(b : ℂ)) * (2 * (x : ℂ)) + c) * g x) x := by
    intro x
    have hof : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hsq : HasDerivAt (fun y : ℝ => (y : ℂ) ^ 2) (2 * (x : ℂ)) x := by
      have h := hof.pow 2
      have hfun : ((fun y : ℝ => (y : ℂ)) ^ 2) = fun y : ℝ => (y : ℂ) ^ 2 := by
        funext y
        simp [Pi.pow_apply]
      rw [hfun] at h
      simpa using h
    have hlin : HasDerivAt
        (fun y : ℝ => (-(b : ℂ) * (y : ℂ) ^ 2 + c * (y : ℂ)))
        ((-(b : ℂ)) * (2 * (x : ℂ)) + c * 1) x :=
      (hsq.const_mul (-(b : ℂ))).add (hof.const_mul c)
    have h := hlin.cexp
    have hval : cexp (-(b : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ))
          * ((-(b : ℂ)) * (2 * (x : ℂ)) + c * 1)
        = ((-(b : ℂ)) * (2 * (x : ℂ)) + c) * g x := by
      rw [hg]
      ring
    rw [hval] at h
    exact h
  have hlittle : g =o[cocompact ℝ] fun x : ℝ => |x| ^ (-1 : ℝ) := by
    have h := cexp_neg_quadratic_isLittleO_abs_rpow_cocompact (a := -(b : ℂ)) hre c (-1)
    simpa only [hg] using h
  have hinvTop : Tendsto (fun x : ℝ => |x| ^ (-1 : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => (|x|)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_abs_atTop_atTop
    simpa [Real.rpow_neg_one] using h
  have hinvBot : Tendsto (fun x : ℝ => |x| ^ (-1 : ℝ)) atBot (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => (|x|)⁻¹) atBot (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_abs_atBot_atTop
    simpa [Real.rpow_neg_one] using h
  have htop : Tendsto g atTop (𝓝 0) :=
    (hlittle.mono atTop_le_cocompact).tendsto_zero_of_tendsto hinvTop
  have hbot : Tendsto g atBot (𝓝 0) :=
    (hlittle.mono atBot_le_cocompact).tendsto_zero_of_tendsto hinvBot
  have hIoi := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (f := g)
    (f' := fun x => ((-(b : ℂ)) * (2 * (x : ℂ)) + c) * g x) (m := 0)
    (fun x _ => hderiv x) hfin.integrableOn htop
  have hIic := integral_Iic_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (f := g)
    (f' := fun x => ((-(b : ℂ)) * (2 * (x : ℂ)) + c) * g x) (m := 0)
    (fun x _ => hderiv x) hfin.integrableOn hbot
  have hsplit := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hfin
  have hcompl : (Ioi (0 : ℝ))ᶜ = Iic 0 := by
    ext x; simp
  rw [hcompl] at hsplit
  have hzero : (∫ x : ℝ, ((-(b : ℂ)) * (2 * (x : ℂ)) + c) * g x) = 0 := by
    rw [← hsplit, hIoi, hIic]
    ring
  have hY : (∫ x : ℝ, g x)
      = ((π : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) * cexp (c ^ 2 / (4 * (b : ℂ))) := by
    have h := integral_cexp_quadratic (b := -(b : ℂ)) hre c 0
    rw [hg]
    simpa only [add_zero, mul_neg, neg_neg, div_neg, sub_neg_eq_add, zero_add] using h
  have hsplit2 : (∫ x : ℝ, ((-(b : ℂ)) * (2 * (x : ℂ)) + c) * g x)
      = ((-(b : ℂ)) * 2) * (∫ x : ℝ, (x : ℂ) * g x) + c * (∫ x : ℝ, g x) := by
    rw [show (fun x : ℝ => ((-(b : ℂ)) * (2 * (x : ℂ)) + c) * g x)
        = fun x : ℝ => ((-(b : ℂ)) * 2) * ((x : ℂ) * g x) + c * g x from by
      funext x; ring]
    rw [integral_add h1int h2int, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
  rw [hsplit2, hY] at hzero
  have hX : (∫ x : ℝ, (x : ℂ) * g x)
      = c * (((π : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) * cexp (c ^ 2 / (4 * (b : ℂ))))
          / (2 * (b : ℂ)) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hbC)]
    linear_combination -hzero
  rw [hX]
  ring

/-- The prefactor `(π / (π a))^{1/2}` of the moment at `b = π a` is `1 / a^{1/2}`. -/
theorem cpow_div_pi_mul {a : ℝ} (ha : 0 < a) :
    ((π : ℂ) / (π * (a : ℂ))) ^ (1 / 2 : ℂ) = 1 / ((a : ℂ) ^ (1 / 2 : ℂ)) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h1 : (π : ℂ) / (π * (a : ℂ)) = ((a : ℂ))⁻¹ := by
    field_simp
  have harg : ((a : ℂ)).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg ha.le]
    exact (Real.pi_pos.ne').symm
  rw [h1, Complex.inv_cpow _ _ harg, inv_eq_one_div]

/-- `I · z · I = -z`, the one complex-arithmetic identity the odd transform needs. -/
theorem I_mul_mul_I (z : ℂ) : Complex.I * z * Complex.I = -z := by
  calc Complex.I * z * Complex.I = Complex.I * Complex.I * z := by ring
    _ = -z := by rw [Complex.I_mul_I]; ring

/-- The eventuality `1 ≤ |x|` at `±∞`, for the `cocompact` filter of `ℝ`. -/
theorem eventually_one_le_abs_cocompact : ∀ᶠ x : ℝ in cocompact ℝ, (1 : ℝ) ≤ |x| := by
  rw [cocompact_eq_atBot_atTop, eventually_sup]
  constructor
  · filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
    rw [abs_of_neg (by linarith)]
    linarith
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [abs_of_pos (by linarith)]
    exact hx

/-- The Gaussian `exp (-π b x² + c x)` with `b > 0` is `o (|x|^{-3})`. -/
theorem isLittleO_cexp_neg_pi_mul_sq {a : ℝ} (ha : 0 < a) (c : ℂ) :
    (fun x : ℝ => cexp (-(π : ℂ) * (a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ)))
      =o[cocompact ℝ] fun x : ℝ => |x| ^ (-3 : ℝ) := by
  have hpa : (0 : ℝ) < π * a := by positivity
  have hcast : (-(π : ℂ) * (a : ℂ)) = ((-(π * a) : ℝ) : ℂ) := by push_cast; ring
  have hneg : ((-(π * a) : ℝ) : ℂ).re < 0 := by
    rw [Complex.ofReal_re]
    linarith
  have h2 := cexp_neg_quadratic_isLittleO_abs_rpow_cocompact
    (a := ((-(π * a) : ℝ) : ℂ)) hneg c (-3)
  simpa only [hcast] using h2

/-- A Gaussian times a linear factor is `O (|x|^{-2})`. -/
theorem isBigO_linear_mul_cexp_neg_pi_mul_sq {a : ℝ} (ha : 0 < a) (c d : ℂ) :
    (fun x : ℝ => ((x : ℂ) + d) * cexp (-(π : ℂ) * (a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ)))
      =O[cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := by
  have hg := isLittleO_cexp_neg_pi_mul_sq ha c
  have hx : (fun x : ℝ => ((x : ℂ) + d)) =O[cocompact ℝ] fun x : ℝ => |x| ^ (1 : ℝ) := by
    have h1 : (fun x : ℝ => (x : ℂ)) =O[cocompact ℝ] fun x : ℝ => |x| ^ (1 : ℝ) := by
      refine Filter.Eventually.isBigO (Eventually.of_forall fun x => ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, Real.rpow_one]
    have h2 : (fun _ : ℝ => d) =O[cocompact ℝ] fun x : ℝ => |x| ^ (1 : ℝ) := by
      have hone : (fun _ : ℝ => (1 : ℂ)) =O[cocompact ℝ] fun x : ℝ => |x| ^ (1 : ℝ) := by
        refine Filter.Eventually.isBigO ?_
        filter_upwards [eventually_one_le_abs_cocompact] with x hx1
        rw [Real.rpow_one, norm_one]
        exact hx1
      have hc := hone.const_mul_left d
      simpa only [mul_one] using hc
    exact h1.add h2
  have hprod := hg.isBigO.mul hx
  have hrpow : ∀ x : ℝ, |x| ^ (-3 : ℝ) * |x| ^ (1 : ℝ) = |x| ^ (-2 : ℝ) := by
    intro x
    rcases eq_or_lt_of_le (abs_nonneg x) with h | h
    · rw [← h]
      norm_num
    · rw [← Real.rpow_add h]
      norm_num
  have hcomm : ∀ x : ℝ,
      cexp (-(π : ℂ) * (a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ)) * ((x : ℂ) + d)
        = ((x : ℂ) + d) * cexp (-(π : ℂ) * (a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ)) :=
    fun x => mul_comm _ _
  exact hprod.congr hcomm hrpow

/-- Item 1: the first moment of the Gaussian in the normalization `exp (-π a x² + c x)` of the
θ-series: one line from `integral_mul_cexp_neg_mul_sq_add_mul` at `b = π a` and `cpow_div_pi_mul`. -/
theorem integral_mul_cexp_neg_pi_mul_sq {a : ℝ} (ha : 0 < a) (c : ℂ) :
    ∫ x : ℝ, ((x : ℂ) * cexp (-((π : ℂ) * (a : ℂ)) * (x : ℂ) ^ 2 + c * (x : ℂ)))
      = 1 / ((a : ℂ) ^ (1 / 2 : ℂ)) * (c / (2 * (π : ℂ) * (a : ℂ)))
        * cexp (c ^ 2 / (4 * (π : ℂ) * (a : ℂ))) := by
  have hpa : (0 : ℝ) < π * a := by positivity
  have hcast : ((π * a : ℝ) : ℂ) = (π : ℂ) * (a : ℂ) := by push_cast; ring
  have h := integral_mul_cexp_neg_mul_sq_add_mul (b := π * a) hpa c
  have hgoal : (∫ x : ℝ, ((x : ℂ) * cexp (-((π * a : ℝ) : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ))))
      = ∫ x : ℝ, ((x : ℂ) * cexp (-((π : ℂ) * (a : ℂ)) * (x : ℂ) ^ 2 + c * (x : ℂ))) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    rw [hcast]
  rw [← hgoal, h]
  simp only [hcast]
  rw [cpow_div_pi_mul ha]
  ring

/-- Item 2: the Fourier transform of `x ↦ x · exp (-π a x² + 2π b x)`. -/
theorem fourier_mul_gaussian_pi {a : ℝ} (ha : 0 < a) (b : ℂ) :
    (𝓕 fun x : ℝ =>
        (x : ℂ) * cexp (-(π : ℂ) * (a : ℂ) * (x : ℂ) ^ 2 + 2 * (π : ℂ) * b * (x : ℂ)))
      = fun t : ℝ => 1 / ((a : ℂ) ^ (1 / 2 : ℂ))
          * (-(Complex.I) * (((t : ℂ) + Complex.I * b) / (a : ℂ)))
          * cexp (-(π : ℂ) / (a : ℂ) * ((t : ℂ) + Complex.I * b) ^ 2) := by
  have haC : ((a : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hpiC : ((π : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  funext t
  rw [Real.fourier_eq]
  set c : ℂ := 2 * (π : ℂ) * b - 2 * (π : ℂ) * Complex.I * (t : ℂ) with hc
  have hpt : ∀ v : ℝ,
      𝐞 (-⟪v, t⟫) • ((v : ℂ) * cexp (-(π : ℂ) * (a : ℂ) * (v : ℂ) ^ 2
          + 2 * (π : ℂ) * b * (v : ℂ)))
        = (v : ℂ) * cexp (-((π : ℂ) * (a : ℂ)) * (v : ℂ) ^ 2 + c * (v : ℂ)) := by
    intro v
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    have hinner : ⟪v, t⟫ = v * t := by
      rw [show ⟪v, t⟫ = t * v from by simp]
      ring
    rw [hinner]
    have harg : (↑(2 * π * -(v * t)) * Complex.I)
        = -(2 * (π : ℂ) * Complex.I * ((v : ℂ) * (t : ℂ))) := by
      push_cast
      ring
    rw [harg]
    rw [show cexp (-(2 * (π : ℂ) * Complex.I * ((v : ℂ) * (t : ℂ))))
          * ((v : ℂ) * cexp (-(π : ℂ) * (a : ℂ) * (v : ℂ) ^ 2 + 2 * (π : ℂ) * b * (v : ℂ)))
        = (v : ℂ) * (cexp (-(2 * (π : ℂ) * Complex.I * ((v : ℂ) * (t : ℂ))))
            * cexp (-(π : ℂ) * (a : ℂ) * (v : ℂ) ^ 2 + 2 * (π : ℂ) * b * (v : ℂ))) from by ring]
    rw [← Complex.exp_add]
    have hsum : -(2 * (π : ℂ) * Complex.I * ((v : ℂ) * (t : ℂ)))
        + (-(π : ℂ) * (a : ℂ) * (v : ℂ) ^ 2 + 2 * (π : ℂ) * b * (v : ℂ))
        = -(π : ℂ) * (a : ℂ) * (v : ℂ) ^ 2 + c * (v : ℂ) := by
      rw [hc]
      ring
    rw [hsum]
    rw [show -(π : ℂ) * (a : ℂ) * (v : ℂ) ^ 2 = -((π : ℂ) * (a : ℂ)) * (v : ℂ) ^ 2 from by ring]
  rw [integral_congr_ae (Eventually.of_forall hpt)]
  rw [integral_mul_cexp_neg_pi_mul_sq ha c]
  have hc' : c = (-(2 * (π : ℂ) * Complex.I)) * ((t : ℂ) + Complex.I * b) := by
    rw [hc]
    rw [show (-(2 * (π : ℂ) * Complex.I)) * ((t : ℂ) + Complex.I * b)
        = -(2 * (π : ℂ) * Complex.I) * (t : ℂ)
          + (-(2 * (π : ℂ) * Complex.I)) * (Complex.I * b) by ring]
    rw [show (-(2 * (π : ℂ) * Complex.I)) * (Complex.I * b) = 2 * (π : ℂ) * b by
      rw [show (-(2 * (π : ℂ) * Complex.I)) * (Complex.I * b)
          = -(2 * (π : ℂ)) * (Complex.I * b * Complex.I) by ring]
      rw [I_mul_mul_I]
      ring]
    ring
  have hlin : c / (2 * (π : ℂ) * (a : ℂ))
      = -(Complex.I) * (((t : ℂ) + Complex.I * b) / (a : ℂ)) := by
    rw [hc']
    field_simp
  have hexp : c ^ 2 / (4 * (π : ℂ) * (a : ℂ))
      = -(π : ℂ) / (a : ℂ) * ((t : ℂ) + Complex.I * b) ^ 2 := by
    rw [hc']
    have hI2 : (-(2 * (π : ℂ) * Complex.I)) ^ 2 = -(4 * (π : ℂ) ^ 2) := by
      rw [show (-(2 * (π : ℂ) * Complex.I)) ^ 2 = 4 * (π : ℂ) ^ 2 * Complex.I ^ 2 by ring,
        Complex.I_sq]
      ring
    rw [mul_pow, hI2]
    field_simp
  rw [hlin, hexp]

/-- Item 3: **the odd one-dimensional Poisson summation.** The first moment of the Gaussian over `ℤ`
is the dual linear factor times the dual Gaussian. -/
theorem tsum_odd_exp_neg_pi_mul_sq {a : ℝ} (ha : 0 < a) (b : ℂ) :
    (∑' n : ℤ, (n : ℂ) * cexp (-(π : ℂ) * (a : ℂ) * (n : ℂ) ^ 2 + 2 * (π : ℂ) * b * (n : ℂ)))
      = 1 / ((a : ℂ) ^ (1 / 2 : ℂ)) * ∑' n : ℤ,
          (-(Complex.I) * (((n : ℂ) + Complex.I * b) / (a : ℂ)))
            * cexp (-(π : ℂ) / (a : ℂ) * ((n : ℂ) + Complex.I * b) ^ 2) := by
  have hf : (fun x : ℝ =>
      (x : ℂ) * cexp (-(π : ℂ) * (a : ℂ) * (x : ℂ) ^ 2 + 2 * (π : ℂ) * b * (x : ℂ)))
      =O[cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := by
    have h := isBigO_linear_mul_cexp_neg_pi_mul_sq (a := a) ha (2 * (π : ℂ) * b) 0
    refine h.congr (fun x => ?_) (fun x => rfl)
    ring
  have hFf : (𝓕 fun x : ℝ =>
      (x : ℂ) * cexp (-(π : ℂ) * (a : ℂ) * (x : ℂ) ^ 2 + 2 * (π : ℂ) * b * (x : ℂ)))
      =O[cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := by
    rw [fourier_mul_gaussian_pi ha b]
    have ha1 : (0 : ℝ) < 1 / a := by positivity
    have h := isBigO_linear_mul_cexp_neg_pi_mul_sq (a := 1 / a) ha1
      (-(2 * (π : ℂ) * Complex.I * b) * ((a : ℂ))⁻¹) (Complex.I * b)
    have hsq : ∀ x : ℝ, ((x : ℂ) + Complex.I * b) ^ 2
        = (x : ℂ) ^ 2 + 2 * Complex.I * b * (x : ℂ) - b ^ 2 := by
      intro x
      rw [show ((x : ℂ) + Complex.I * b) ^ 2
          = (x : ℂ) ^ 2 + 2 * (x : ℂ) * (Complex.I * b) + (Complex.I * b) ^ 2 by ring]
      rw [show (Complex.I * b) ^ 2 = -(b ^ 2) by rw [mul_pow, Complex.I_sq]; ring]
      ring
    have hsplit : ∀ x : ℝ, -(π : ℂ) / (a : ℂ) * ((x : ℂ) + Complex.I * b) ^ 2
        = ((π : ℂ) * b ^ 2 * ((a : ℂ))⁻¹)
          + (-(π : ℂ) * ((1 / a : ℝ) : ℂ) * (x : ℂ) ^ 2
            + (-(2 * (π : ℂ) * Complex.I * b) * ((a : ℂ))⁻¹) * (x : ℂ)) := by
      intro x
      rw [hsq x]
      have hcast : (((1 / a : ℝ)) : ℂ) = ((a : ℂ))⁻¹ := by push_cast; ring
      rw [hcast]
      field_simp
      ring
    set K : ℂ := 1 / ((a : ℂ) ^ (1 / 2 : ℂ)) * (-(Complex.I) * ((a : ℂ))⁻¹)
      * cexp ((π : ℂ) * b ^ 2 * ((a : ℂ))⁻¹) with hK
    refine (h.const_mul_left K).congr (fun x => ?_) (fun x => rfl)
    show K * (((x : ℂ) + Complex.I * b)
            * cexp (-(π : ℂ) * ((1 / a : ℝ) : ℂ) * (x : ℂ) ^ 2
              + (-(2 * (π : ℂ) * Complex.I * b) * ((a : ℂ))⁻¹) * (x : ℂ)))
        = 1 / ((a : ℂ) ^ (1 / 2 : ℂ)) * (-(Complex.I) * (((x : ℂ) + Complex.I * b) / (a : ℂ)))
          * cexp (-(π : ℂ) / (a : ℂ) * ((x : ℂ) + Complex.I * b) ^ 2)
    have h1 : cexp (-(π : ℂ) / (a : ℂ) * ((x : ℂ) + Complex.I * b) ^ 2)
        = cexp ((π : ℂ) * b ^ 2 * ((a : ℂ))⁻¹)
          * cexp (-(π : ℂ) * ((1 / a : ℝ) : ℂ) * (x : ℂ) ^ 2
            + (-(2 * (π : ℂ) * Complex.I * b) * ((a : ℂ))⁻¹) * (x : ℂ)) := by
      rw [hsplit x, Complex.exp_add]
    rw [hK, h1]
    rw [show ((x : ℂ) + Complex.I * b) / (a : ℂ)
        = ((x : ℂ) + Complex.I * b) * ((a : ℂ))⁻¹ from div_eq_mul_inv _ _]
    ring
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay (f := fun x : ℝ =>
      (x : ℂ) * cexp (-(π : ℂ) * (a : ℂ) * (x : ℂ) ^ 2 + 2 * (π : ℂ) * b * (x : ℂ)))
    (by fun_prop) (b := 2) one_lt_two hf hFf 0
  have hL : (∑' n : ℤ, (fun x : ℝ =>
        (x : ℂ) * cexp (-(π : ℂ) * (a : ℂ) * (x : ℂ) ^ 2 + 2 * (π : ℂ) * b * (x : ℂ)))
          ((0 : ℝ) + n))
      = ∑' n : ℤ,
          (n : ℂ) * cexp (-(π : ℂ) * (a : ℂ) * (n : ℂ) ^ 2 + 2 * (π : ℂ) * b * (n : ℂ)) := by
    refine tsum_congr fun n => ?_
    simp only [zero_add]
    push_cast
    ring
  rw [hL] at hpois
  have hzero : ∀ n : ℤ, fourier n ((0 : ℝ) : UnitAddCircle) = 1 := by
    intro n
    rw [fourier_coe_apply]
    simp
  have hF : ∀ n : ℤ,
      𝓕 (fun x : ℝ => (x : ℂ) * cexp (-(π : ℂ) * (a : ℂ) * (x : ℂ) ^ 2
        + 2 * (π : ℂ) * b * (x : ℂ))) (n : ℝ)
        = 1 / ((a : ℂ) ^ (1 / 2 : ℂ)) * (-(Complex.I) * (((n : ℂ) + Complex.I * b) / (a : ℂ)))
          * cexp (-(π : ℂ) / (a : ℂ) * ((n : ℂ) + Complex.I * b) ^ 2) :=
    fun n => congrFun (fourier_mul_gaussian_pi ha b) (n : ℝ)
  rw [show (∑' n : ℤ, 𝓕 (fun x : ℝ => (x : ℂ) * cexp (-(π : ℂ) * (a : ℂ) * (x : ℂ) ^ 2
          + 2 * (π : ℂ) * b * (x : ℂ))) (n : ℝ) * fourier n ((0 : ℝ) : UnitAddCircle))
      = ∑' n : ℤ, 𝓕 (fun x : ℝ => (x : ℂ) * cexp (-(π : ℂ) * (a : ℂ) * (x : ℂ) ^ 2
          + 2 * (π : ℂ) * b * (x : ℂ))) (n : ℝ) from by
    refine tsum_congr fun n => ?_
    rw [hzero n, mul_one]] at hpois
  rw [show (∑' n : ℤ, 𝓕 (fun x : ℝ => (x : ℂ) * cexp (-(π : ℂ) * (a : ℂ) * (x : ℂ) ^ 2
          + 2 * (π : ℂ) * b * (x : ℂ))) (n : ℝ))
      = ∑' n : ℤ, 1 / ((a : ℂ) ^ (1 / 2 : ℂ))
          * (-(Complex.I) * (((n : ℂ) + Complex.I * b) / (a : ℂ)))
          * cexp (-(π : ℂ) / (a : ℂ) * ((n : ℂ) + Complex.I * b) ^ 2) from
    tsum_congr fun n => hF n] at hpois
  rw [show (∑' n : ℤ, 1 / ((a : ℂ) ^ (1 / 2 : ℂ))
        * (-(Complex.I) * (((n : ℂ) + Complex.I * b) / (a : ℂ)))
        * cexp (-(π : ℂ) / (a : ℂ) * ((n : ℂ) + Complex.I * b) ^ 2))
      = 1 / ((a : ℂ) ^ (1 / 2 : ℂ)) * ∑' n : ℤ,
          (-(Complex.I) * (((n : ℂ) + Complex.I * b) / (a : ℂ)))
            * cexp (-(π : ℂ) / (a : ℂ) * ((n : ℂ) + Complex.I * b) ^ 2) from by
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by ring] at hpois
  exact hpois


/-- `|y| ≤ e^y + e^{-y}`. -/
theorem abs_le_exp_add_exp_neg (y : ℝ) : |y| ≤ rexp y + rexp (-y) := by
  have hy : y ≤ rexp y := by
    have h := Real.add_one_le_exp y
    have := Real.exp_pos y
    linarith
  have hy' : -y ≤ rexp (-y) := by
    have h := Real.add_one_le_exp (-y)
    have := Real.exp_pos (-y)
    linarith
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]
    have := Real.exp_pos (-y)
    linarith
  · rw [abs_of_nonpos h]
    have := Real.exp_pos y
    linarith

/-- `|n|` times a Gaussian is summable over `ℤ`, by domination with `e^{±n}`. -/
theorem summable_abs_mul_rexp_quadratic_int {a : ℝ} (ha : 0 < a) (r : ℝ) :
    Summable fun n : ℤ => |(n : ℝ)| * rexp (-(a * (n : ℝ) ^ 2) + r * (n : ℝ)) := by
  have h1 : Summable fun n : ℤ => rexp (-(a * (n : ℝ) ^ 2) + (r + 1) * (n : ℝ)) :=
    NumberField.CompletedDedekindZeta.summable_real_exp_quadratic_int ha (r + 1)
  have h2 : Summable fun n : ℤ => rexp (-(a * (n : ℝ) ^ 2) + (r - 1) * (n : ℝ)) :=
    NumberField.CompletedDedekindZeta.summable_real_exp_quadratic_int ha (r - 1)
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (h1.add h2)
  · positivity
  · have hpos : 0 < rexp (-(a * (n : ℝ) ^ 2) + r * (n : ℝ)) := Real.exp_pos _
    calc |(n : ℝ)| * rexp (-(a * (n : ℝ) ^ 2) + r * (n : ℝ))
        ≤ (rexp (n : ℝ) + rexp (-(n : ℝ))) * rexp (-(a * (n : ℝ) ^ 2) + r * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (abs_le_exp_add_exp_neg _) hpos.le
      _ = rexp (-(a * (n : ℝ) ^ 2) + (r + 1) * (n : ℝ))
            + rexp (-(a * (n : ℝ) ^ 2) + (r - 1) * (n : ℝ)) := by
          rw [add_mul, ← Real.exp_add, ← Real.exp_add]
          congr 2 <;> ring

/-- The Gaussian with a complex linear term is summable over `ℤ`. -/
theorem summable_cexp_quadratic_int {a : ℝ} (ha : 0 < a) (b : ℂ) :
    Summable fun n : ℤ => cexp (-(π : ℂ) * (a : ℂ) * (n : ℂ) ^ 2 + 2 * (π : ℂ) * b * (n : ℂ)) := by
  have hnorm : ∀ n : ℤ,
      ‖cexp (-(π : ℂ) * (a : ℂ) * (n : ℂ) ^ 2 + 2 * (π : ℂ) * b * (n : ℂ))‖
        = rexp (-(π * a * (n : ℝ) ^ 2) + (2 * π * b.re) * (n : ℝ)) := by
    intro n
    have hn : (n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; ring
    have hsq : ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by rw [hn]; push_cast; ring
    have e1 : -(π : ℂ) * (a : ℂ) * (n : ℂ) ^ 2 = ((-(π * a * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
      rw [hsq]; push_cast; ring
    have e2 : 2 * (π : ℂ) * b * (n : ℂ) = ((2 * π * (n : ℝ) : ℝ) : ℂ) * b := by
      rw [hn]; push_cast; ring
    rw [Complex.norm_exp]
    congr 1
    rw [e1, e2, Complex.add_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  refine Summable.of_norm ?_
  refine (NumberField.CompletedDedekindZeta.summable_real_exp_quadratic_int
    (a := π * a) (by positivity) (2 * π * b.re)).congr (fun n => ?_)
  rw [hnorm]

/-- `n` times the Gaussian is summable over `ℤ`. -/
theorem summable_mul_cexp_quadratic_int {a : ℝ} (ha : 0 < a) (b : ℂ) :
    Summable fun n : ℤ => (n : ℂ) * cexp (-(π : ℂ) * (a : ℂ) * (n : ℂ) ^ 2 + 2 * (π : ℂ) * b * (n : ℂ)) := by
  have hnorm : ∀ n : ℤ,
      ‖(n : ℂ) * cexp (-(π : ℂ) * (a : ℂ) * (n : ℂ) ^ 2 + 2 * (π : ℂ) * b * (n : ℂ))‖
        = |(n : ℝ)| * rexp (-(π * a * (n : ℝ) ^ 2) + (2 * π * b.re) * (n : ℝ)) := by
    intro n
    have hn : (n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; ring
    have hsq : ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by rw [hn]; push_cast; ring
    have harg : ‖cexp (-(π : ℂ) * (a : ℂ) * (n : ℂ) ^ 2 + 2 * (π : ℂ) * b * (n : ℂ))‖
        = rexp (-(π * a * (n : ℝ) ^ 2) + (2 * π * b.re) * (n : ℝ)) := by
      have e1 : -(π : ℂ) * (a : ℂ) * (n : ℂ) ^ 2 = ((-(π * a * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
        rw [hsq]; push_cast; ring
      have e2 : 2 * (π : ℂ) * b * (n : ℂ) = ((2 * π * (n : ℝ) : ℝ) : ℂ) * b := by
        rw [hn]; push_cast; ring
      rw [Complex.norm_exp]
      congr 1
      rw [e1, e2, Complex.add_re, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    rw [norm_mul, harg, hn, Complex.norm_real, Real.norm_eq_abs]
  have hmaj : Summable fun n : ℤ =>
      |(n : ℝ)| * rexp (-(π * a * (n : ℝ) ^ 2) + (2 * π * b.re) * (n : ℝ)) := by
    refine (summable_abs_mul_rexp_quadratic_int (a := π * a) (by positivity)
      (2 * π * b.re)).congr (fun n => ?_)
    have hassoc : -((π * a) * (n : ℝ) ^ 2) + (2 * π * b.re) * (n : ℝ)
        = -(π * a * (n : ℝ) ^ 2) + (2 * π * b.re) * (n : ℝ) := by ring
    rw [hassoc]
  refine Summable.of_norm_bounded hmaj (fun n => ?_)
  rw [hnorm]

/-- **The affine one-dimensional atom** of the polynomial × Gaussian Poisson summation: a linear
weight `α + γ·n` on the θ-side becomes `α - iγ(n+ib)/a` on the dual side.  Assembled from the even
identity (`Complex.tsum_exp_neg_quadratic`) and the odd one (`tsum_odd_exp_neg_pi_mul_sq`). -/
theorem tsum_affine_exp_neg_pi_mul_sq {a : ℝ} (ha : 0 < a) (b α γ : ℂ) :
    (∑' n : ℤ,
        (α + γ * (n : ℂ)) * cexp (-(π : ℂ) * (a : ℂ) * (n : ℂ) ^ 2 + 2 * (π : ℂ) * b * (n : ℂ)))
      = 1 / ((a : ℂ) ^ (1 / 2 : ℂ)) * ∑' n : ℤ,
          (α - Complex.I * γ * (((n : ℂ) + Complex.I * b) / (a : ℂ)))
            * cexp (-(π : ℂ) / (a : ℂ) * ((n : ℂ) + Complex.I * b) ^ 2) := by
  have ha1 : (0 : ℝ) < 1 / a := by positivity
  have hcast : (((1 / a : ℝ)) : ℂ) = ((a : ℂ))⁻¹ := by push_cast; ring
  set F : ℤ → ℂ := fun n =>
    cexp (-(π : ℂ) * (a : ℂ) * (n : ℂ) ^ 2 + 2 * (π : ℂ) * b * (n : ℂ)) with hF
  set D : ℤ → ℂ := fun n =>
    cexp (-(π : ℂ) / (a : ℂ) * ((n : ℂ) + Complex.I * b) ^ 2) with hDdef
  set P : ℤ → ℂ := fun n =>
    cexp (-(π : ℂ) * (((1 / a : ℝ)) : ℂ) * (n : ℂ) ^ 2
      + 2 * (π : ℂ) * (-(Complex.I) * b * ((a : ℂ))⁻¹) * (n : ℂ)) with hPdef
  have hFsum : Summable F := summable_cexp_quadratic_int ha b
  have hGsum : Summable fun n : ℤ => (n : ℂ) * F n := summable_mul_cexp_quadratic_int ha b
  have hPsum : Summable P := summable_cexp_quadratic_int ha1 _
  have hPnsum : Summable fun n : ℤ => (n : ℂ) * P n := summable_mul_cexp_quadratic_int ha1 _
  have hDshift : ∀ n : ℤ,
      D n = cexp ((π : ℂ) * b ^ 2 * ((a : ℂ))⁻¹) * P n := by
    intro n
    have hsq : ((n : ℂ) + Complex.I * b) ^ 2
        = (n : ℂ) ^ 2 + 2 * Complex.I * b * (n : ℂ) - b ^ 2 := by
      rw [show ((n : ℂ) + Complex.I * b) ^ 2
          = (n : ℂ) ^ 2 + 2 * (n : ℂ) * (Complex.I * b) + (Complex.I * b) ^ 2 by ring]
      rw [show (Complex.I * b) ^ 2 = -(b ^ 2) by rw [mul_pow, Complex.I_sq]; ring]
      ring
    simp only [hDdef, hPdef]
    rw [hsq, hcast, ← Complex.exp_add]
    congr 1
    field_simp
    ring
  have hDsum : Summable D := by
    have h := hPsum.mul_left (cexp ((π : ℂ) * b ^ 2 * ((a : ℂ))⁻¹))
    exact h.congr fun n => (hDshift n).symm
  have hEsum : Summable fun n : ℤ =>
      (-(Complex.I) * (((n : ℂ) + Complex.I * b) / (a : ℂ))) * D n := by
    have hcomb : Summable fun n : ℤ => cexp ((π : ℂ) * b ^ 2 * ((a : ℂ))⁻¹)
        * ((-(Complex.I) * ((a : ℂ))⁻¹)
          * ((n : ℂ) * P n + (Complex.I * b) * P n)) :=
      (((hPnsum.add (hPsum.mul_left (Complex.I * b))).mul_left
        (-(Complex.I) * ((a : ℂ))⁻¹)).mul_left _)
    refine hcomb.congr (fun n => ?_)
    rw [hDshift n]
    rw [show ((n : ℂ) + Complex.I * b) / (a : ℂ)
        = ((n : ℂ) + Complex.I * b) * ((a : ℂ))⁻¹ from div_eq_mul_inv _ _]
    ring
  have heven : (∑' n : ℤ, F n) = 1 / ((a : ℂ) ^ (1 / 2 : ℂ)) * ∑' n : ℤ, D n := by
    have h := Complex.tsum_exp_neg_quadratic (a := (a : ℂ)) (by simpa using ha) b
    simpa only [hF, hDdef] using h
  have hodd : (∑' n : ℤ, (n : ℂ) * F n)
      = 1 / ((a : ℂ) ^ (1 / 2 : ℂ))
        * ∑' n : ℤ, (-(Complex.I) * (((n : ℂ) + Complex.I * b) / (a : ℂ))) * D n := by
    simpa only [hF, hDdef] using tsum_odd_exp_neg_pi_mul_sq ha b
  have hLHS : (∑' n : ℤ, (α + γ * (n : ℂ)) * F n)
      = α * (∑' n : ℤ, F n) + γ * (∑' n : ℤ, (n : ℂ) * F n) := by
    rw [show (∑' n : ℤ, (α + γ * (n : ℂ)) * F n)
        = ∑' n : ℤ, (α * F n + γ * ((n : ℂ) * F n)) from
      tsum_congr fun n => by ring]
    rw [Summable.tsum_add (hFsum.mul_left α) (hGsum.mul_left γ), tsum_mul_left, tsum_mul_left]
  have hRHS : (∑' n : ℤ,
        (α - Complex.I * γ * (((n : ℂ) + Complex.I * b) / (a : ℂ))) * D n)
      = α * (∑' n : ℤ, D n)
        + γ * (∑' n : ℤ, (-(Complex.I) * (((n : ℂ) + Complex.I * b) / (a : ℂ))) * D n) := by
    rw [show (∑' n : ℤ, (α - Complex.I * γ * (((n : ℂ) + Complex.I * b) / (a : ℂ))) * D n)
        = ∑' n : ℤ, (α * D n
            + γ * ((-(Complex.I) * (((n : ℂ) + Complex.I * b) / (a : ℂ))) * D n)) from
      tsum_congr fun n => by ring]
    rw [Summable.tsum_add (hDsum.mul_left α) (hEsum.mul_left γ), tsum_mul_left, tsum_mul_left]
  rw [hLHS, hRHS, heven, hodd]
  ring


/-! ### The continuous ℤ^ι Poisson summation -/

open scoped PiPoissonSummation

namespace RayGaussLattice

namespace RayGaussLattice

open PiPoissonSummation

variable {ι : Type*} [Fintype ι]

/-- The `m`-th Fourier character of the torus at the origin is `1`. -/
theorem mFourier_apply_zero (m : ι → ℤ) :
    UnitAddTorus.mFourier m (toUnitAddTorus (0 : ι → ℝ)) = 1 := by
  have h := mFourier_toUnitAddTorus m (0 : ι → ℝ)
  simpa using h

/-- The periodisation at the origin is the translate sum: `periodize f 0 = ∑' v, f v`. -/
theorem periodize_zero_eq_tsum (f : C((ι → ℝ), ℂ)) :
    periodize (⇑f) (0 : ι → ℝ) = ∑' v : ι → ℤ, f (intVec v) := by
  unfold periodize
  refine tsum_congr fun n => ?_
  simp only [zero_add]

/-- **Stage 1: the continuous `ℤ^ι` Poisson summation.**

`f : ι → ℝ → ℂ` continuous, with the pin's two summability hypotheses:
`LocSum f` (every lattice translate family is summable in sup-norm on every compact — this is what
makes the translate sum converge) and `Summable (fun m => piFourierIntegral f (intVec m))` (the
Fourier coefficients of the periodisation are summable — this is what makes the Fourier series
converge), plus integrability of `f` (used for the coefficient identity).  Then the sum over `ℤ^ι`
equals the sum of the Fourier transform over the dual lattice `ℤ^ι`.

This is the pin's `Deep.Analytic.tsum_intVec_eq_tsum_piFourier` in the coordinate form; the general
lattice version is obtained from it by the change of variables `x ↦ A x` (`A` the basis map), which
conjugates the covolume into the normalisation of the Fourier transform. -/
theorem tsum_intVec_eq_tsum_piFourierIntegral (f : C((ι → ℝ), ℂ)) (hf : LocSum f)
    (hf_int : Integrable (⇑f) (volume : Measure (ι → ℝ)))
    (hFf : Summable fun m : ι → ℤ => piFourierIntegral f (intVec m)) :
    (∑' v : ι → ℤ, f (intVec v)) = ∑' m : ι → ℤ, piFourierIntegral f (intVec m) := by
  rw [← periodize_zero_eq_tsum f,
    periodize_eq_tsum_piFourierIntegral f hf hf_int hFf 0]
  exact tsum_congr fun m => by rw [mFourier_apply_zero m, mul_one]

end RayGaussLattice

#print axioms RayGaussLattice.mFourier_apply_zero
#print axioms RayGaussLattice.periodize_zero_eq_tsum
#print axioms RayGaussLattice.tsum_intVec_eq_tsum_piFourierIntegral

end RayGaussLattice


/-! ### The polynomial × Gaussian test function: continuity and the pointwise bound -/

namespace RayGaussLatticeTwo

open PiPoissonSummation

variable {ι : Type*} [Fintype ι] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The anisotropic Gaussian of the θ-series, in coordinates. -/
def anisoGauss (lam : ι → ℝ) (x : ι → ℝ) : ℂ :=
  cexp (-(π : ℂ) * ∑ i, (lam i : ℂ) * ((x i : ℝ) : ℂ) ^ 2)

/-- The pin's polynomial weight `polyS e S x = ∏_{u∈S} ⟪e u, x⟫`, in coordinates. -/
def polyS (e : σ → ι → ℝ) (S : Finset σ) (x : ι → ℝ) : ℂ :=
  ∏ u ∈ S, ((∑ i, e u i * x i : ℝ) : ℂ)

/-- `Orthonormal ℝ e` in the coordinates of `ι → ℝ`. -/
def OrthonormalCoord (e : σ → ι → ℝ) : Prop :=
  ∀ u v : σ, ∑ i, e u i * e v i = if u = v then 1 else 0

/-- The test function of the ambient route. -/
def polyGauss (e : σ → ι → ℝ) (lam : ι → ℝ) (S : Finset σ) (x : ι → ℝ) : ℂ :=
  polyS e S x * anisoGauss lam x

/-- Stage 2, hypothesis 1a: the polynomial weight is continuous. -/
theorem continuous_polyS (e : σ → ι → ℝ) (S : Finset σ) :
    Continuous (polyS e S) := by
  refine continuous_finsetProd _ fun u _ => ?_
  exact Complex.continuous_ofReal.comp
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))

/-- Stage 2, hypothesis 1b: the anisotropic Gaussian is continuous. -/
theorem continuous_anisoGauss (lam : ι → ℝ) : Continuous (anisoGauss lam) := by
  have h : Continuous fun x : ι → ℝ => ∑ i, (lam i : ℂ) * ((x i : ℝ) : ℂ) ^ 2 := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_apply i)).pow 2)
  refine Complex.continuous_exp.comp ?_
  have hc : Continuous fun _ : ι → ℝ => (-(π : ℂ)) := continuous_const
  exact hc.mul h

/-- Stage 2, hypothesis 1: the test function is continuous. -/
theorem continuous_polyGauss (e : σ → ι → ℝ) (lam : ι → ℝ) (S : Finset σ) :
    Continuous (polyGauss e lam S) :=
  (continuous_polyS e S).mul (continuous_anisoGauss lam)

/-- The bound on the polynomial weight that `LocSum` and `Integrable` consume: for an orthonormal
family, `‖polyS e S x‖` is at most the `|S|`-th power of the Euclidean norm (Cauchy–Schwarz in
coordinates, no `InnerProductSpace` instance needed). -/
theorem norm_polyS_le (e : σ → ι → ℝ) (S : Finset σ)
    (hS : ∀ u ∈ S, ∑ i, e u i * e u i = 1) (x : ι → ℝ) :
    ‖polyS e S x‖ ≤ (Real.sqrt (∑ i, x i ^ 2)) ^ S.card := by
  have hterm : ∀ u ∈ S, ‖((∑ i, e u i * x i : ℝ) : ℂ)‖ ≤ Real.sqrt (∑ i, x i ^ 2) := by
    intro u hu
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hCS : (∑ i, e u i * x i) ^ 2 ≤ (∑ i, e u i ^ 2) * (∑ i, x i ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => e u i) (fun i => x i)
    have hsq : (∑ i, e u i ^ 2) = 1 := by
      rw [← hS u hu]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsq, one_mul] at hCS
    calc |∑ i, e u i * x i| = Real.sqrt ((∑ i, e u i * x i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (∑ i, x i ^ 2) := Real.sqrt_le_sqrt hCS
  calc ‖polyS e S x‖ = ∏ u ∈ S, ‖((∑ i, e u i * x i : ℝ) : ℂ)‖ := by
        rw [polyS, Complex.norm_prod]
    _ ≤ ∏ u ∈ S, Real.sqrt (∑ i, x i ^ 2) := by
        gcongr with u hu
        exact hterm u hu
    _ = (Real.sqrt (∑ i, x i ^ 2)) ^ S.card := by rw [Finset.prod_const]

/-- Stage 2, hypothesis 2 — the exact remaining goal: `LocSum` for the test function. -/
def PolyGaussLocSum (e : σ → ι → ℝ) (lam : ι → ℝ) (S : Finset σ) : Prop :=
  (∀ u ∈ S, ∑ i, e u i * e u i = 1) → (∀ i, 0 < lam i) →
    LocSum ⟨polyGauss e lam S, continuous_polyGauss e lam S⟩

/-- Stage 2, hypothesis 3 — the exact remaining goal: integrability of the test function. -/
def PolyGaussIntegrable (e : σ → ι → ℝ) (lam : ι → ℝ) (S : Finset σ) : Prop :=
  (∀ u ∈ S, ∑ i, e u i * e u i = 1) → (∀ i, 0 < lam i) →
    Integrable (polyGauss e lam S) (volume : Measure (ι → ℝ))

end RayGaussLatticeTwo

end RayGauss
end NumberField.RayClassLSeries

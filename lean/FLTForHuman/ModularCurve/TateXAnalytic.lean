/-
  Analytic x-only chord identities for the period-pair Weierstrass curve,
  expressed in the normalized Tate coordinates `xAt`, `a4an`, `a6an`.

  Route-2 (complex `℘`) auxiliary module, no pin source: from the complex
  x-only identities in `TateXComplex.lean` and the normalization
  `℘ = (2πi)^2 (xAt + 1/12)`, `g₂`, `g₃`, derive `analytic_x_sum`,
  `analytic_x_prod` and `analytic_x_dbl` in the Tate coordinate `xAt`.
  These are the analytic inputs for the formal `SymAddHyps` identities.

  Assumes `FLTForHuman.ModularCurve.TateXBridge`,
  `FLTForHuman.ModularCurve.TateXComplex` and the period-pair lattice layer.
-/
import FLTForHuman.ModularCurve.TateXAdd
import FLTForHuman.ModularCurve.TateXComplex
import FLTForHuman.ModularCurve.TateXBridge
import FLTForHuman.Elliptic.PeriodPair.Discriminant
import FLTForHuman.Elliptic.PeriodPair.Lattice
import FLTForHuman.ModularCurve.TateCanonicalModel

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Complex Real Filter
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open UpperHalfPlane hiding I
open ModularForm CuspForm ModularForm.CuspForm Polynomial Real.Polynomial
open PeriodPair WLight

namespace ModularCurve.TateXBridge

lemma cuspFunction_const (h : ℝ) (c : ℂ) :
    cuspFunction h (fun _ : ℍ => c) = fun _ => c := by
  ext q
  rcases eq_or_ne q 0 with rfl | hq
  · simpa [cuspFunction, Function.Periodic.cuspFunction] using!
      (tendsto_const_nhds (x := c)).limUnder_eq
  · have hq' := Function.Periodic.cuspFunction_eq_of_nonzero (h := h) (f := fun _ : ℂ => c) hq
    simpa [cuspFunction, Function.comp_def] using hq'

lemma analyticAt_cuspFunction_const (h : ℝ) (c : ℂ) :
    AnalyticAt ℂ (cuspFunction h (fun _ : ℍ => c)) 0 := by
  rw [cuspFunction_const]
  exact analyticAt_const

lemma analyticAt_cuspFunction_smul (h : ℝ) (a : ℂ) {f : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) :
    AnalyticAt ℂ (cuspFunction h (a • f)) 0 := by
  have hcf : cuspFunction h (a • f) = a • cuspFunction h f := by
    have hh := Function.Periodic.cuspFunction_smul (h := h) (f := f ∘ ofComplex)
      hf.continuousAt a
    have hsm : (a • f) ∘ ofComplex = a • (f ∘ ofComplex) := rfl
    rw [cuspFunction, hsm]
    simpa [cuspFunction] using hh
  rw [hcf]
  exact hf.const_smul (c := a)

lemma analyticAt_cuspFunction_sub (h : ℝ) {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) (hg : AnalyticAt ℂ (cuspFunction h g) 0) :
    AnalyticAt ℂ (cuspFunction h (f - g)) 0 := by
  have hcf : cuspFunction h (f - g) = cuspFunction h f - cuspFunction h g := by
    have hh := Function.Periodic.cuspFunction_sub (h := h) (f := f ∘ ofComplex)
      (g := g ∘ ofComplex) hf.continuousAt hg.continuousAt
    have hsub : (f - g) ∘ ofComplex = (f ∘ ofComplex) - (g ∘ ofComplex) := rfl
    rw [cuspFunction, hsub]
    simpa [cuspFunction] using hh
  rw [hcf]
  exact hf.sub hg

lemma analyticAt_cuspFunction_add (h : ℝ) {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) (hg : AnalyticAt ℂ (cuspFunction h g) 0) :
    AnalyticAt ℂ (cuspFunction h (f + g)) 0 := by
  have hcf : cuspFunction h (f + g) = cuspFunction h f + cuspFunction h g := by
    have hh := Function.Periodic.cuspFunction_add (h := h) (f := f ∘ ofComplex)
      (g := g ∘ ofComplex) hf.continuousAt hg.continuousAt
    have hadd : (f + g) ∘ ofComplex = (f ∘ ofComplex) + (g ∘ ofComplex) := rfl
    rw [cuspFunction, hadd]
    simpa [cuspFunction] using hh
  rw [hcf]
  exact hf.add hg

lemma analyticAt_cuspFunction_mul (h : ℝ) {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) (hg : AnalyticAt ℂ (cuspFunction h g) 0) :
    AnalyticAt ℂ (cuspFunction h (f * g)) 0 := by
  have hcf : cuspFunction h (f * g) = cuspFunction h f * cuspFunction h g := by
    have hh := UpperHalfPlane.cuspFunction_mul (h := h) (f := f) (g := g)
      hf.continuousAt hg.continuousAt
    rw [cuspFunction, cuspFunction]
    simpa [cuspFunction, Function.comp_def] using hh
  rw [hcf]
  exact hf.mul hg

lemma qExpansion_const (h : ℝ) (c : ℂ) :
    qExpansion h (fun _ : ℍ => c) = PowerSeries.C c := by
  have hfun : (fun _ : ℍ => c) = c • (1 : ℍ → ℂ) := by
    funext τ; simp
  have hfun1 : (fun _ : ℍ => (1 : ℂ)) = (1 : ℍ → ℂ) := by funext; simp
  have hc : AnalyticAt ℂ (cuspFunction h ((1 : ℍ → ℂ))) 0 := by
    rw [← hfun1]
    exact analyticAt_cuspFunction_const h 1
  rw [hfun, UpperHalfPlane.qExpansion_smul hc, UpperHalfPlane.qExpansion_one,
    PowerSeries.smul_eq_C_mul, mul_one]

end ModularCurve.TateXBridge

namespace ModularCurve.TateXBridge

/-- Normalized `℘`: `wpAt L z = (2πi)^{-2} ℘_L z`. -/
noncomputable def wpAt (L : PeriodPair) (z : ℂ) : ℂ :=
  ((2 * π * I) ^ 2)⁻¹ * L.weierstrassP z

noncomputable def xAt (L : PeriodPair) (z : ℂ) : ℂ := wpAt L z - 1 / 12

noncomputable def a4an (τ : ℍ) : ℂ := (1 - ModularForm.E₄ τ) / 48

noncomputable def a6an (τ : ℍ) : ℂ :=
  (1 - 3 * ModularForm.E₄ τ + 2 * ModularForm.E₆ τ) / 1728

lemma wpNorm_eq_wpAt {N j a : ℕ} (τ : ℍ) :
    wpNorm N j a τ = wpAt (periodPairOfTau τ) (((j : ℂ) * τ + a) / N) := by
  unfold wpNorm wpTorsion wpAt
  rfl

lemma g2_cov (τ : ℍ) :
    -((periodPairOfTau τ).g₂) / 4 =
      (2 * π * I) ^ 4 * (a4an τ - 1 / 48) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  change -((PeriodPair.ofTau τ).g₂) / 4 = _
  rw [PeriodPair.g₂_ofTau, a4an]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by norm_num [Complex.I_sq]
  field_simp
  ring_nf
  rw [show I ^ 4 = 1 by norm_num [Complex.I_sq]]
  ring

lemma g3_cov (τ : ℍ) :
    -((periodPairOfTau τ).g₃) / 4 =
      (2 * π * I) ^ 6 * (a6an τ - a4an τ / 12 + 1 / 864) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  change -((PeriodPair.ofTau τ).g₃) / 4 = _
  rw [PeriodPair.g₃_ofTau, a4an, a6an]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by norm_num [Complex.I_sq]
  have hI6 : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add, hI4, hI, one_mul]
  field_simp
  ring_nf
  rw [hI6]
  ring

end ModularCurve.TateXBridge

namespace ModularCurve.TateXBridge

lemma two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  exact mul_ne_zero (mul_ne_zero h2 hpi) Complex.I_ne_zero

lemma weierstrassP_eq_u2_wpAt (L : PeriodPair) (z : ℂ) :
    L.weierstrassP z = (2 * π * I) ^ 2 * wpAt L z := by
  unfold wpAt
  have hu := two_pi_I_ne_zero
  field_simp [hu]

lemma x_sum_of_w_sum {w1 w2 w3 w4 a4 a6 g2 g3 u : ℂ} (hu : u ≠ 0)
    (h4 : -g2 / 4 = u ^ 4 * (a4 - 1 / 48))
    (h6 : -g3 / 4 = u ^ 6 * (a6 - a4 / 12 + 1 / 864))
    (h : (u^2*w3 + u^2*w4)*(u^2*w1 - u^2*w2)^2 =
       2*((u^2*w1)*(u^2*w2))*(u^2*w1+u^2*w2) + (-g2/2)*(u^2*w1+u^2*w2) + (-g3)) :
    ((w3 - 1/12) + (w4 - 1/12)) * ((w1 - 1/12) - (w2 - 1/12))^2 =
     2*(w1-1/12)*(w2-1/12)*((w1-1/12)+(w2-1/12)) + (w1-1/12)*(w2-1/12) +
       2*a4*((w1-1/12)+(w2-1/12)) + 4*a6 := by
  have hg2 : g2 = -4 * (u ^ 4 * (a4 - 1 / 48)) := by linear_combination (-4) * h4
  have hg3 : g3 = -4 * (u ^ 6 * (a6 - a4 / 12 + 1 / 864)) := by linear_combination (-4) * h6
  have h' : u^6 * ((((w3 - 1/12) + (w4 - 1/12)) * ((w1 - 1/12) - (w2 - 1/12))^2) -
      (2*(w1-1/12)*(w2-1/12)*((w1-1/12)+(w2-1/12)) + (w1-1/12)*(w2-1/12) +
       2*a4*((w1-1/12)+(w2-1/12)) + 4*a6)) = 0 := by
    have hstep : u^6 * ((((w3 - 1/12) + (w4 - 1/12)) * ((w1 - 1/12) - (w2 - 1/12))^2) -
      (2*(w1-1/12)*(w2-1/12)*((w1-1/12)+(w2-1/12)) + (w1-1/12)*(w2-1/12) +
       2*a4*((w1-1/12)+(w2-1/12)) + 4*a6)) =
        (u^2*w3 + u^2*w4)*(u^2*w1 - u^2*w2)^2 -
          (2*((u^2*w1)*(u^2*w2))*(u^2*w1+u^2*w2) + (-g2/2)*(u^2*w1+u^2*w2) + (-g3)) := by
      rw [hg2, hg3]; ring
    rw [hstep, h]
    ring
  have hu6 : u^6 ≠ 0 := pow_ne_zero 6 hu
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hu6)

lemma x_prod_of_w_prod {w1 w2 w3 w4 a4 a6 g2 g3 u : ℂ} (hu : u ≠ 0)
    (h4 : -g2 / 4 = u ^ 4 * (a4 - 1 / 48))
    (h6 : -g3 / 4 = u ^ 6 * (a6 - a4 / 12 + 1 / 864))
    (hsum : ((w3 - 1/12) + (w4 - 1/12)) * ((w1 - 1/12) - (w2 - 1/12))^2 =
     2*(w1-1/12)*(w2-1/12)*((w1-1/12)+(w2-1/12)) + (w1-1/12)*(w2-1/12) +
       2*a4*((w1-1/12)+(w2-1/12)) + 4*a6)
    (h : (u^2*w3)*(u^2*w4)*(u^2*w1 - u^2*w2)^2 =
       (u^2*w1 * (u^2*w2))^2 + (g2/2)*((u^2*w1)*(u^2*w2)) + g3*(u^2*w1+u^2*w2) + g2^2/16) :
    (w3-1/12)*(w4-1/12)*((w1-1/12)-(w2-1/12))^2 =
     ((w1-1/12)*(w2-1/12))^2 - 2*a4*((w1-1/12)*(w2-1/12)) -
       4*a6*((w1-1/12)+(w2-1/12)) - a6 + a4^2 := by
  have hg2 : g2 = -4 * (u ^ 4 * (a4 - 1 / 48)) := by linear_combination (-4) * h4
  have hg3 : g3 = -4 * (u ^ 6 * (a6 - a4 / 12 + 1 / 864)) := by linear_combination (-4) * h6
  have hsumzero : ((((w3 - 1/12) + (w4 - 1/12)) * ((w1 - 1/12) - (w2 - 1/12))^2) -
      (2*(w1-1/12)*(w2-1/12)*((w1-1/12)+(w2-1/12)) + (w1-1/12)*(w2-1/12) +
       2*a4*((w1-1/12)+(w2-1/12)) + 4*a6)) = 0 := sub_eq_zero.mpr hsum
  let D : ℂ := ((w3-1/12)*(w4-1/12)*((w1-1/12)-(w2-1/12))^2) -
     (((w1-1/12)*(w2-1/12))^2 - 2*a4*((w1-1/12)*(w2-1/12)) -
       4*a6*((w1-1/12)+(w2-1/12)) - a6 + a4^2)
  let S : ℂ := (((w3 - 1/12) + (w4 - 1/12)) * ((w1 - 1/12) - (w2 - 1/12))^2) -
      (2*(w1-1/12)*(w2-1/12)*((w1-1/12)+(w2-1/12)) + (w1-1/12)*(w2-1/12) +
       2*a4*((w1-1/12)+(w2-1/12)) + 4*a6)
  have hS : S = 0 := hsumzero
  have hmain : u^8 * (12 * D + S) = 0 := by
    have hstep : u^8 * (12 * D + S) =
        12 * ((u^2*w3)*(u^2*w4)*(u^2*w1 - u^2*w2)^2 -
          ((u^2*w1 * (u^2*w2))^2 + (g2/2)*((u^2*w1)*(u^2*w2)) + g3*(u^2*w1+u^2*w2) + g2^2/16)) := by
      rw [hg2, hg3]; dsimp [D, S]; ring
    rw [hstep, h]
    ring
  rw [hS, add_zero] at hmain
  have hu8 : u^8 ≠ 0 := pow_ne_zero 8 hu
  have h12 : (12 : ℂ) ≠ 0 := by norm_num
  have h12D : 12 * D = 0 := (mul_eq_zero.mp hmain).resolve_left hu8
  have hD : D = 0 := (mul_eq_zero.mp h12D).resolve_left h12
  unfold D at hD
  exact sub_eq_zero.mp hD

lemma x_dbl_of_w_dbl {w1 w3 a4 a6 a4c a6c u : ℂ} (hu : u ≠ 0)
    (h4 : a4c = u ^ 4 * (a4 - 1 / 48))
    (h6 : a6c = u ^ 6 * (a6 - a4 / 12 + 1 / 864))
    (h : u^2*w3 * (4*(u^2*w1)^3 + 4*a4c*(u^2*w1) + 4*a6c) =
      (u^2*w1)^4 - 2*a4c*((u^2*w1)^2) - 8*a6c*(u^2*w1) + a4c^2) :
    (w3-1/12) * (4*(w1-1/12)^3 + (w1-1/12)^2 + 4*a4*(w1-1/12) + 4*a6) =
      (w1-1/12)^4 - 2*a4*((w1-1/12)^2) - 8*a6*(w1-1/12) - (a6 - a4^2) := by
  let D : ℂ := ((w3-1/12) * (4*(w1-1/12)^3 + (w1-1/12)^2 + 4*a4*(w1-1/12) + 4*a6)) -
      ((w1-1/12)^4 - 2*a4*((w1-1/12)^2) - 8*a6*(w1-1/12) - (a6 - a4^2))
  have hzero : u^8 * D = 0 := by
    have hstep : u^8 * D =
        u^2*w3 * (4*(u^2*w1)^3 + 4*a4c*(u^2*w1) + 4*a6c) -
          ((u^2*w1)^4 - 2*a4c*((u^2*w1)^2) - 8*a6c*(u^2*w1) + a4c^2) := by
      rw [h4, h6]; dsimp [D]; ring
    rw [hstep, h]
    ring
  have hu8 : u^8 ≠ 0 := pow_ne_zero 8 hu
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hu8)

theorem analytic_x_sum (τ : ℍ) {z w : ℂ}
    (hz : z ∉ (periodPairOfTau τ).lattice) (hw : w ∉ (periodPairOfTau τ).lattice)
    (hzw : z + w ∉ (periodPairOfTau τ).lattice) (hzmw : z - w ∉ (periodPairOfTau τ).lattice)
    (hne : (periodPairOfTau τ).weierstrassP z ≠ (periodPairOfTau τ).weierstrassP w) :
    (xAt (periodPairOfTau τ) (z + w) + xAt (periodPairOfTau τ) (z - w)) *
        (xAt (periodPairOfTau τ) z - xAt (periodPairOfTau τ) w) ^ 2 =
      2 * xAt (periodPairOfTau τ) z * xAt (periodPairOfTau τ) w *
          (xAt (periodPairOfTau τ) z + xAt (periodPairOfTau τ) w) +
        xAt (periodPairOfTau τ) z * xAt (periodPairOfTau τ) w +
        2 * a4an τ * (xAt (periodPairOfTau τ) z + xAt (periodPairOfTau τ) w) +
        4 * a6an τ := by
  have hc := ModularCurve.TateXComplex.complex_x_sum (L := periodPairOfTau τ)
    hz hw hzw hzmw hne
  have h := hc
  simp only [weierstrassP_eq_u2_wpAt] at h
  exact x_sum_of_w_sum (u := 2 * π * I) two_pi_I_ne_zero (g2_cov τ) (g3_cov τ) h

theorem analytic_x_prod (τ : ℍ) {z w : ℂ}
    (hz : z ∉ (periodPairOfTau τ).lattice) (hw : w ∉ (periodPairOfTau τ).lattice)
    (hzw : z + w ∉ (periodPairOfTau τ).lattice) (hzmw : z - w ∉ (periodPairOfTau τ).lattice)
    (hne : (periodPairOfTau τ).weierstrassP z ≠ (periodPairOfTau τ).weierstrassP w) :
    xAt (periodPairOfTau τ) (z + w) * xAt (periodPairOfTau τ) (z - w) *
        (xAt (periodPairOfTau τ) z - xAt (periodPairOfTau τ) w) ^ 2 =
      (xAt (periodPairOfTau τ) z * xAt (periodPairOfTau τ) w) ^ 2 -
        2 * a4an τ * (xAt (periodPairOfTau τ) z * xAt (periodPairOfTau τ) w) -
        4 * a6an τ * (xAt (periodPairOfTau τ) z + xAt (periodPairOfTau τ) w) -
        a6an τ + (a4an τ) ^ 2 := by
  have hc := ModularCurve.TateXComplex.complex_x_prod (L := periodPairOfTau τ)
    hz hw hzw hzmw hne
  have h := hc
  simp only [weierstrassP_eq_u2_wpAt] at h
  exact x_prod_of_w_prod (u := 2 * π * I) two_pi_I_ne_zero (g2_cov τ) (g3_cov τ)
    (analytic_x_sum τ hz hw hzw hzmw hne) h

theorem analytic_x_dbl (τ : ℍ) {z : ℂ}
    (hz : z ∉ (periodPairOfTau τ).lattice)
    (h2z : 2 * z ∉ (periodPairOfTau τ).lattice) :
    xAt (periodPairOfTau τ) (2 * z) *
        (4 * (xAt (periodPairOfTau τ) z) ^ 3 + (xAt (periodPairOfTau τ) z) ^ 2 +
          4 * a4an τ * xAt (periodPairOfTau τ) z + 4 * a6an τ) =
      (xAt (periodPairOfTau τ) z) ^ 4 -
        2 * a4an τ * (xAt (periodPairOfTau τ) z) ^ 2 -
        8 * a6an τ * xAt (periodPairOfTau τ) z -
        (a6an τ - (a4an τ) ^ 2) := by
  have hc := ModularCurve.TateXComplex.complex_x_dbl (L := periodPairOfTau τ) hz h2z
  have hpoly : (periodPairOfTau τ).weierstrassP (2 * z) *
        (4 * ((periodPairOfTau τ).weierstrassP z) ^ 3 +
          4 * (-((periodPairOfTau τ).g₂) / 4) * (periodPairOfTau τ).weierstrassP z +
          4 * (-((periodPairOfTau τ).g₃) / 4)) =
      ((periodPairOfTau τ).weierstrassP z) ^ 4 -
        2 * (-((periodPairOfTau τ).g₂) / 4) * (((periodPairOfTau τ).weierstrassP z) ^ 2) -
        8 * (-((periodPairOfTau τ).g₃) / 4) * (periodPairOfTau τ).weierstrassP z +
        (-((periodPairOfTau τ).g₂) / 4) ^ 2 := by
    have h := hc
    simp only [WeierstrassCurve.Affine.eval_Ψ₂Sq, WeierstrassCurve.Affine.eval_Φ_two,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
      (periodPairOfTau τ).weierstrassCurve_a₁, (periodPairOfTau τ).weierstrassCurve_a₂,
      (periodPairOfTau τ).weierstrassCurve_a₃, (periodPairOfTau τ).weierstrassCurve_a₄,
      (periodPairOfTau τ).weierstrassCurve_a₆] at h
    convert h using 2 <;> ring
  have h := hpoly
  simp only [weierstrassP_eq_u2_wpAt] at h
  have h4 : -((periodPairOfTau τ).g₂) / 4 =
      (2 * π * I) ^ 4 * (a4an τ - 1 / 48) := g2_cov τ
  have h6 : -((periodPairOfTau τ).g₃) / 4 =
      (2 * π * I) ^ 6 * (a6an τ - a4an τ / 12 + 1 / 864) := g3_cov τ
  exact x_dbl_of_w_dbl (u := 2 * π * I) two_pi_I_ne_zero h4 h6 h

end ModularCurve.TateXBridge

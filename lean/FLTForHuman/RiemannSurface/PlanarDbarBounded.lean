/-
# The compactly-supported planar `∂̄`-solution operator

This module implements step 1 of `SerreDuality.md` (§3, §6.3, §7): the boundedness and
complex-linearity properties of the compactly-supported Cauchy transform
`PlanarDbarDisk.cauchyTransform`, and the resulting chosen compact-support solution operator.

Main results:

* `cauchyTransform_csmul` — complex homogeneity `cauchyTransform (c • g) = c • cauchyTransform g`;
* `exists_bound_cauchyTransform` — for every compact `K ⊆ ℂ` there is `C ≥ 0` with
  `‖cauchyTransform g z‖ ≤ C * supNorm g` for every smooth `g` with `tsupport g ⊆ K` and all `z`;
* `dbar_cauchyTransform_eq` — the explicit solution `∂̄ (cauchyTransform g) = g`;
* `CcSmooth` / `compactSupportSolution` — the chosen complex-linear solution operator on smooth
  compactly-supported functions, together with its `∂̄`-equation and sup-norm estimate.

The sup norm here (`PlanarDbarBounded.supNorm g = ⨆ z, ‖g z‖`) is definitionally the same as
`PlanarWeyl.supNorm`.
-/
module

public import FLTForHuman.RiemannSurface.PlanarDbarDisk
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

open Complex MeasureTheory
open scoped Topology ENNReal

namespace PlanarDbarBounded

/-! ### The sup norm on functions on `ℂ` -/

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

/-! ### Complex-linearity of the Cauchy transform -/

/-- `cauchyTransform` is complex-homogeneous.  No integrability hypothesis is needed:
multiplication by a complex scalar commutes with the Bochner integral by
`integral_const_mul`. -/
theorem cauchyTransform_csmul (c : ℂ) (g : ℂ → ℂ) :
    PlanarDbarDisk.cauchyTransform (c • g) = c • PlanarDbarDisk.cauchyTransform g := by
  funext z
  rw [PlanarDbarDisk.cauchyTransform, PlanarDbarDisk.cauchyTransform]
  simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
  change (∫ t : ℂ, (c * g t) * PlanarDbarDisk.cauchyKernel (z - t) ∂volume) =
    c * (∫ t : ℂ, g t * PlanarDbarDisk.cauchyKernel (z - t) ∂volume)
  rw [← MeasureTheory.integral_const_mul c
    (fun t : ℂ => g t * PlanarDbarDisk.cauchyKernel (z - t))]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  ring

/-- Complex additivity of `cauchyTransform` on compactly-supported continuous functions. -/
theorem cauchyTransform_add_c {f g : ℂ → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (hg : Continuous g) (hgs : HasCompactSupport g) :
    PlanarDbarDisk.cauchyTransform (f + g) =
      PlanarDbarDisk.cauchyTransform f + PlanarDbarDisk.cauchyTransform g :=
  PlanarDbarDisk.cauchyTransform_add hf hfs hg hgs

/-! ### Kernel bounds -/

lemma norm_cauchyKernel (w : ℂ) :
    ‖PlanarDbarDisk.cauchyKernel w‖ = (1 / Real.pi) * ‖w⁻¹‖ := by
  rw [PlanarDbarDisk.cauchyKernel, norm_div, norm_one, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_inv]
  rw [one_div, mul_inv]
  field_simp

/-- The translated kernel norm is integrable on every ball centred away from the singularity. -/
lemma integrableOn_norm_cauchyKernel_sub_closedBall_center (z : ℂ) :
    IntegrableOn (fun t : ℂ => ‖PlanarDbarDisk.cauchyKernel (z - t)‖)
      (Metric.closedBall z 1) volume := by
  have hbase : IntegrableOn (fun w : ℂ => ‖PlanarDbarDisk.cauchyKernel w‖)
      (Metric.closedBall (0 : ℂ) 1) volume := by
    have h : IntegrableOn (fun w : ℂ => ‖w⁻¹‖) (Metric.closedBall (0 : ℂ) 1) volume :=
      (PlanarDbarDisk.integrableOn_inv_closedBall 1).norm
    have h' : IntegrableOn (fun w : ℂ => (1 / Real.pi) * ‖w⁻¹‖)
        (Metric.closedBall (0 : ℂ) 1) volume := by
      simpa [IntegrableOn] using h.const_mul (1 / Real.pi)
    refine IntegrableOn.congr_fun h' (fun w _ => (norm_cauchyKernel w).symm)
      measurableSet_closedBall
  -- translate by `z - t`
  have hmp : MeasurePreserving (fun t : ℂ => z - t) volume volume :=
    Measure.measurePreserving_sub_left volume z
  have hemb : MeasurableEmbedding (fun t : ℂ => z - t) := measurableEmbedding_subLeft z
  have hpre : (fun t : ℂ => z - t) ⁻¹' Metric.closedBall (0 : ℂ) 1 = Metric.closedBall z 1 := by
    ext t
    simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  have h := (hmp.integrableOn_comp_preimage hemb
    (f := fun w : ℂ => ‖PlanarDbarDisk.cauchyKernel w‖) (s := Metric.closedBall (0:ℂ) 1)).mpr hbase
  rwa [hpre] at h

/-- The translated kernel norm has the same integral on the centred ball `closedBall z 1` as on
`closedBall 0 1`. -/
lemma setIntegral_norm_cauchyKernel_sub_closedBall_center (z : ℂ) :
    ∫ t in Metric.closedBall z 1, ‖PlanarDbarDisk.cauchyKernel (z - t)‖ ∂volume =
      ∫ w in Metric.closedBall (0 : ℂ) 1, ‖PlanarDbarDisk.cauchyKernel w‖ ∂volume := by
  have hmp : MeasurePreserving (fun t : ℂ => z - t) volume volume :=
    Measure.measurePreserving_sub_left volume z
  have hemb : MeasurableEmbedding (fun t : ℂ => z - t) := measurableEmbedding_subLeft z
  have hpre : (fun t : ℂ => z - t) ⁻¹' Metric.closedBall (0 : ℂ) 1 = Metric.closedBall z 1 := by
    ext t
    simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  have h := hmp.setIntegral_preimage_emb hemb
    (fun w : ℂ => ‖PlanarDbarDisk.cauchyKernel w‖) (Metric.closedBall (0:ℂ) 1)
  rwa [hpre] at h

/-- The polar-coordinate bound for the kernel norm on the unit ball. -/
lemma setIntegral_norm_cauchyKernel_closedBall_zero_one :
    ∫ w in Metric.closedBall (0 : ℂ) 1, ‖PlanarDbarDisk.cauchyKernel w‖ ∂volume = 2 := by
  have hfun : ∀ w : ℂ, ‖PlanarDbarDisk.cauchyKernel w‖ =
      (1 / Real.pi) * ‖w⁻¹‖ := fun w => norm_cauchyKernel w
  simp_rw [hfun]
  rw [integral_const_mul]
  -- compute `∫ ‖w⁻¹‖` over `closedBall 0 1`
  have hind : ∫ w in Metric.closedBall (0 : ℂ) 1, ‖w⁻¹‖ ∂volume =
      ∫ w, (Metric.closedBall (0 : ℂ) 1).indicator (fun w : ℂ => ‖w⁻¹‖) w ∂volume := by
    rw [MeasureTheory.integral_indicator measurableSet_closedBall]
  rw [hind]
  rw [← Complex.integral_comp_polarCoord_symm
    (fun w : ℂ => (Metric.closedBall (0 : ℂ) 1).indicator (fun w : ℂ => ‖w⁻¹‖) w)]
  -- On the polar target the Jacobian `r` cancels `1/r`, leaving the indicator of the unit box.
  set B : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi with hB
  have hcongr : ∀ p ∈ polarCoord.target,
      p.1 • (Metric.closedBall (0 : ℂ) 1).indicator (fun w : ℂ => ‖w⁻¹‖)
          (Complex.polarCoord.symm p)
        = B.indicator (fun _ => (1 : ℝ)) p := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    simp only [Set.mem_Ioi] at hr
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    by_cases hr1 : r ≤ 1
    · have hmem : Complex.polarCoord.symm (r, θ) ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, hnorm]; exact hr1
      have hpB : (r, θ) ∈ B := ⟨⟨hr, hr1⟩, hθ⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hpB, norm_inv, hnorm]
      simp only [smul_eq_mul]
      field_simp [hr.ne']
    · have hnmem : Complex.polarCoord.symm (r, θ) ∉ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, hnorm]
        exact hr1
      have hpB : (r, θ) ∉ B := fun h => hr1 h.1.2
      rw [Set.indicator_of_notMem hnmem (fun w : ℂ => ‖w⁻¹‖),
        Set.indicator_of_notMem hpB (fun _ : ℝ × ℝ => (1 : ℝ)), smul_zero]
  rw [MeasureTheory.setIntegral_congr_fun (μ := volume)
    polarCoord.open_target.measurableSet hcongr]
  rw [MeasureTheory.setIntegral_indicator (by exact (measurableSet_Ioc.prod measurableSet_Ioo)),
    show polarCoord.target ∩ B = B by
      ext p; simp only [hB, Set.mem_inter_iff, Set.mem_prod]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨⟨h.1.1, h.2.1, h.2.2⟩, h⟩]
  rw [setIntegral_const]
  have hvol : volume B = ENNReal.ofReal (2 * Real.pi) := by
    rw [hB, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
    rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
    simp
  have hreal : volume.real B = 2 * Real.pi := by
    rw [Measure.real, hvol, ENNReal.toReal_ofReal (by positivity)]
  rw [hreal]
  simp only [smul_eq_mul, mul_one]
  field_simp [Real.pi_ne_zero]

lemma measurable_norm_cauchyKernel_sub (z : ℂ) :
    Measurable (fun t : ℂ => ‖PlanarDbarDisk.cauchyKernel (z - t)‖) := by
  have heq : (fun t : ℂ => PlanarDbarDisk.cauchyKernel (z - t)) =
      fun t : ℂ => (↑Real.pi * (z - t))⁻¹ := by
    funext t
    rw [PlanarDbarDisk.cauchyKernel, one_div]
  have hker : Measurable (fun t : ℂ => PlanarDbarDisk.cauchyKernel (z - t)) := by
    rw [heq]
    exact (measurable_const.mul (measurable_const.sub measurable_id)).inv
  exact hker.norm

/-- The translated kernel norm is integrable on every closed ball in the `t`-variable. -/
lemma integrableOn_norm_cauchyKernel_sub_closedBall (z : ℂ) (R : ℝ) :
    IntegrableOn (fun t : ℂ => ‖PlanarDbarDisk.cauchyKernel (z - t)‖)
      (Metric.closedBall (0 : ℂ) R) volume := by
  let S : Set ℂ := Metric.closedBall (0 : ℂ) R
  let A : Set ℂ := S ∩ Metric.closedBall z 1
  let B : Set ℂ := S \ Metric.closedBall z 1
  have hS : S = A ∪ B := by
    ext t
    simp [A, B]
  have hA : IntegrableOn (fun t : ℂ => ‖PlanarDbarDisk.cauchyKernel (z - t)‖) A volume :=
    (integrableOn_norm_cauchyKernel_sub_closedBall_center z).mono_set Set.inter_subset_right
  have hB : IntegrableOn (fun t : ℂ => ‖PlanarDbarDisk.cauchyKernel (z - t)‖) B volume := by
    have hBmeas : MeasurableSet B :=
      measurableSet_closedBall.diff measurableSet_closedBall
    refine MeasureTheory.IntegrableOn.of_bound ?_ ?_ (1 / Real.pi : ℝ) ?_
    · exact lt_of_le_of_lt (measure_mono (Set.sdiff_subset : B ⊆ S))
        (measure_closedBall_lt_top (x := (0 : ℂ)) (r := R))
    · exact (measurable_norm_cauchyKernel_sub z).aestronglyMeasurable.restrict
    · refine MeasureTheory.ae_restrict_of_forall_mem hBmeas fun t ht => ?_
      have htnot : t ∉ Metric.closedBall z 1 := ht.2
      have hdist : 1 < dist t z := by
        rw [Metric.mem_closedBall] at htnot
        exact not_le.mp htnot
      have hnorm : 1 < ‖z - t‖ := by
        have h2 := hdist
        rw [dist_comm] at h2
        rwa [dist_eq_norm] at h2
      have hk : ‖PlanarDbarDisk.cauchyKernel (z - t)‖ ≤ (1 / Real.pi : ℝ) := by
        rw [norm_cauchyKernel]
        have hinv : ‖(z - t)⁻¹‖ ≤ 1 := by
          rw [norm_inv]
          exact inv_le_one_of_one_le₀ hnorm.le
        calc (1 / Real.pi : ℝ) * ‖(z - t)⁻¹‖ ≤ (1 / Real.pi) * 1 :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = (1 / Real.pi : ℝ) := mul_one _
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hk
  have hS' : Metric.closedBall (0 : ℂ) R = A ∪ B := hS
  rw [hS']
  exact hA.union hB

/-- The area of a closed ball in the complex plane, as a real number. -/
lemma volume_real_closedBall_complex (R : ℝ) (hR : 0 ≤ R) :
    volume.real (Metric.closedBall (0 : ℂ) R) = R ^ 2 * Real.pi := by
  rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR, ENNReal.coe_nnreal_eq, NNReal.coe_real_pi,
    ENNReal.toReal_ofReal Real.pi_pos.le]

/-- Uniform local estimate: on a closed ball of radius `R` (not centred at the singularity), the
translated Cauchy-kernel norm has integral at most `2 + R^2`, uniformly in the centre `z`. -/
lemma setIntegral_norm_cauchyKernel_sub_closedBall_le (z : ℂ) (R : ℝ) (hR : 0 ≤ R) :
    ∫ t in Metric.closedBall (0 : ℂ) R, ‖PlanarDbarDisk.cauchyKernel (z - t)‖ ∂volume
      ≤ 2 + R ^ 2 := by
  let S : Set ℂ := Metric.closedBall (0 : ℂ) R
  let B : Set ℂ := Metric.closedBall z 1
  let f : ℂ → ℝ := fun t => ‖PlanarDbarDisk.cauchyKernel (z - t)‖
  have hS_meas : MeasurableSet S := measurableSet_closedBall
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hintS : IntegrableOn f S volume := integrableOn_norm_cauchyKernel_sub_closedBall z R
  have hintB : IntegrableOn f B volume :=
    integrableOn_norm_cauchyKernel_sub_closedBall_center z
  have hint_indS : Integrable (S.indicator f) volume :=
    hintS.integrable_indicator hS_meas
  have hint_indB : Integrable (B.indicator f) volume :=
    hintB.integrable_indicator hB_meas
  have hint_indConst : Integrable (S.indicator (fun _ : ℂ => (1 / Real.pi : ℝ))) volume := by
    refine (MeasureTheory.integrableOn_const
      (hs := (measure_closedBall_lt_top (x := (0 : ℂ)) (r := R)).ne)).integrable_indicator hS_meas
  have hint_sum : Integrable (B.indicator f + S.indicator (fun _ : ℂ => (1 / Real.pi : ℝ))) volume :=
    hint_indB.add hint_indConst
  have hpoint : ∀ t : ℂ, S.indicator f t ≤
      B.indicator f t + S.indicator (fun _ : ℂ => (1 / Real.pi : ℝ)) t := by
    intro t
    by_cases htS : t ∈ S
    · rw [Set.indicator_of_mem htS (f := f)]
      by_cases htB : t ∈ B
      · rw [Set.indicator_of_mem htB (f := f), Set.indicator_of_mem htS]
        have hnonneg : 0 ≤ (1 / Real.pi : ℝ) := by positivity
        linarith
      · rw [Set.indicator_of_notMem htB (f := f), Set.indicator_of_mem htS]
        have htnot : t ∉ Metric.closedBall z 1 := htB
        have hdist : 1 < dist t z := by
          rw [Metric.mem_closedBall] at htnot
          exact not_le.mp htnot
        have hnorm : 1 < ‖z - t‖ := by
          have h2 := hdist
          rw [dist_comm] at h2
          rwa [dist_eq_norm] at h2
        have hk : f t ≤ (1 / Real.pi : ℝ) := by
          have hinv : ‖(z - t)⁻¹‖ ≤ 1 := by
            rw [norm_inv]
            exact inv_le_one_of_one_le₀ hnorm.le
          change ‖PlanarDbarDisk.cauchyKernel (z - t)‖ ≤ (1 / Real.pi : ℝ)
          rw [norm_cauchyKernel]
          calc (1 / Real.pi : ℝ) * ‖(z - t)⁻¹‖ ≤ (1 / Real.pi) * 1 :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = (1 / Real.pi : ℝ) := mul_one _
        linarith
    · rw [Set.indicator_of_notMem htS (f := f)]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => norm_nonneg _) t)
        (Set.indicator_nonneg (fun _ _ => by positivity) t)
  have hmono : ∫ t, S.indicator f t ∂volume ≤
      ∫ t, (B.indicator f t + S.indicator (fun _ : ℂ => (1 / Real.pi : ℝ)) t) ∂volume :=
    MeasureTheory.integral_mono hint_indS hint_sum hpoint
  have hBint : ∫ t, B.indicator f t ∂volume = 2 := by
    rw [MeasureTheory.integral_indicator hB_meas,
      setIntegral_norm_cauchyKernel_sub_closedBall_center z,
      setIntegral_norm_cauchyKernel_closedBall_zero_one]
  have hConst : ∫ t, S.indicator (fun _ : ℂ => (1 / Real.pi : ℝ)) t ∂volume = R ^ 2 := by
    rw [MeasureTheory.integral_indicator hS_meas]
    change ∫ _ in S, (1 / Real.pi : ℝ) ∂volume = R ^ 2
    rw [MeasureTheory.setIntegral_const]
    simp only [smul_eq_mul]
    rw [volume_real_closedBall_complex R hR]
    field_simp [Real.pi_ne_zero]
  have hsumeq : ∫ t, (B.indicator f t + S.indicator (fun _ : ℂ => (1 / Real.pi : ℝ)) t) ∂volume
      = 2 + R ^ 2 := by
    rw [MeasureTheory.integral_add hint_indB hint_indConst, hBint, hConst]
  change ∫ t in S, f t ∂volume ≤ 2 + R ^ 2
  rw [← MeasureTheory.integral_indicator (μ := volume) hS_meas (f := f)]
  exact hmono.trans hsumeq.le

/-! ### The uniform sup-norm estimate -/

/-- **Uniform local sup-norm estimate for the Cauchy transform.** For every compact `K ⊆ ℂ`
there is `C ≥ 0` with `‖cauchyTransform g z‖ ≤ C * supNorm g` for all smooth `g` supported in `K`
and all `z : ℂ`. -/
theorem exists_bound_cauchyTransform {K : Set ℂ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℂ → ℂ), ContDiff ℝ (⊤ : ℕ∞) g → tsupport g ⊆ K →
      ∀ z : ℂ, ‖PlanarDbarDisk.cauchyTransform g z‖ ≤ C * supNorm g := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set R : ℝ := max R₀ 0
  have hRnonneg : 0 ≤ R := le_max_right _ _
  have hKsub : K ⊆ Metric.closedBall (0 : ℂ) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  refine ⟨2 + R ^ 2, by positivity, fun g hg hsub z => ?_⟩
  have hcont : Continuous g := hg.continuous
  have hsupp : HasCompactSupport g := by
    refine HasCompactSupport.intro hK fun x hx => ?_
    exact image_eq_zero_of_notMem_tsupport fun hmem => hx (hsub hmem)
  have hsup_bdd : BddAbove (Set.range fun z => ‖g z‖) :=
    bddAbove_range_norm_of_hasCompactSupport hcont hsupp
  have hsup_nonneg : 0 ≤ supNorm g := supNorm_nonneg hsup_bdd
  have hsubS : tsupport g ⊆ Metric.closedBall (0 : ℂ) R := hsub.trans hKsub
  let S : Set ℂ := Metric.closedBall (0 : ℂ) R
  let f : ℂ → ℝ := fun t => ‖PlanarDbarDisk.cauchyKernel (z - t)‖
  have hconv : PlanarDbarDisk.cauchyTransform g z =
      ∫ t : ℂ, g t * PlanarDbarDisk.cauchyKernel (z - t) ∂volume := by
    rw [PlanarDbarDisk.cauchyTransform]
    simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
  have hintg : Integrable (fun t : ℂ => g t * PlanarDbarDisk.cauchyKernel (z - t)) volume := by
    have h := hsupp.convolutionExists_left (ContinuousLinearMap.mul ℝ ℂ) hcont
      PlanarDbarDisk.locallyIntegrable_cauchyKernel
    simpa [ContinuousLinearMap.mul_apply'] using (h z).integrable
  have hintgn : Integrable (fun t : ℂ => ‖g t * PlanarDbarDisk.cauchyKernel (z - t)‖) volume :=
    hintg.norm
  have hintS : IntegrableOn f S volume := integrableOn_norm_cauchyKernel_sub_closedBall z R
  have hint_indS : Integrable (S.indicator f) volume :=
    hintS.integrable_indicator measurableSet_closedBall
  have hint_rhs : Integrable (fun t : ℂ => supNorm g * S.indicator f t) volume :=
    hint_indS.const_mul (supNorm g)
  have hpoint : ∀ t : ℂ, ‖g t * PlanarDbarDisk.cauchyKernel (z - t)‖ ≤
      supNorm g * S.indicator f t := by
    intro t
    by_cases htS : t ∈ S
    · rw [Set.indicator_of_mem htS]
      calc ‖g t * PlanarDbarDisk.cauchyKernel (z - t)‖
          = ‖g t‖ * ‖PlanarDbarDisk.cauchyKernel (z - t)‖ := norm_mul _ _
        _ ≤ supNorm g * ‖PlanarDbarDisk.cauchyKernel (z - t)‖ :=
            mul_le_mul_of_nonneg_right (norm_le_supNorm hcont hsupp t) (norm_nonneg _)
    · rw [Set.indicator_of_notMem htS (f := f)]
      have hgt : g t = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem => htS (hsubS hmem)
      simp [hgt]
  have hmono : ∫ t : ℂ, ‖g t * PlanarDbarDisk.cauchyKernel (z - t)‖ ∂volume ≤
      ∫ t : ℂ, supNorm g * S.indicator f t ∂volume :=
    MeasureTheory.integral_mono hintgn hint_rhs hpoint
  have hrhs : ∫ t : ℂ, supNorm g * S.indicator f t ∂volume
      = supNorm g * ∫ t in S, f t ∂volume := by
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator measurableSet_closedBall]
  have hbound : ∫ t in S, f t ∂volume ≤ 2 + R ^ 2 :=
    setIntegral_norm_cauchyKernel_sub_closedBall_le z R hRnonneg
  calc ‖PlanarDbarDisk.cauchyTransform g z‖
      = ‖∫ t : ℂ, g t * PlanarDbarDisk.cauchyKernel (z - t) ∂volume‖ := by rw [hconv]
    _ ≤ ∫ t : ℂ, ‖g t * PlanarDbarDisk.cauchyKernel (z - t)‖ ∂volume :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℂ, supNorm g * S.indicator f t ∂volume := hmono
    _ = supNorm g * ∫ t in S, f t ∂volume := hrhs
    _ ≤ supNorm g * (2 + R ^ 2) := mul_le_mul_of_nonneg_left hbound hsup_nonneg
    _ = (2 + R ^ 2) * supNorm g := by ring

/-! ### The chosen compact-support solution operator -/

/-- The explicit solution property of the Cauchy transform:
`∂̄ (cauchyTransform g) = g` for every smooth compactly-supported `g`. -/
theorem dbar_cauchyTransform_eq {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgsupp : HasCompactSupport g) :
    PlanarDbarDisk.dbar (PlanarDbarDisk.cauchyTransform g) = g := by
  funext z
  rw [PlanarDbarDisk.dbar_cauchyTransform hg hgsupp z, PlanarDbarDisk.cauchyPompeiu hg hgsupp z]

/-- The complex vector space of smooth, compactly-supported functions on `ℂ`. -/
noncomputable def CcSmooth : Submodule ℂ (ℂ → ℂ) where
  carrier := {g : ℂ → ℂ | ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g}
  zero_mem' := by
    refine ⟨contDiff_const, ?_⟩
    refine HasCompactSupport.intro isCompact_empty fun x hx => ?_
    rfl
  add_mem' := by
    rintro f g ⟨hf, hfs⟩ ⟨hg, hgs⟩
    exact ⟨hf.add hg, hfs.add hgs⟩
  smul_mem' := by
    rintro c f ⟨hf, hfs⟩
    refine ⟨ContDiff.const_smul c hf, ?_⟩
    have h := HasCompactSupport.smul_left (f := fun _ : ℂ => c) (f' := f) hfs
    convert h using 1

/-- The chosen compactly-supported `∂̄`-solution operator `g ↦ cauchyTransform g`, as a
complex-linear map. -/
noncomputable def compactSupportSolution : CcSmooth →ₗ[ℂ] (ℂ → ℂ) where
  toFun g := PlanarDbarDisk.cauchyTransform (g : ℂ → ℂ)
  map_add' := by
    intro f g
    exact PlanarDbarDisk.cauchyTransform_add f.2.1.continuous f.2.2
      g.2.1.continuous g.2.2
  map_smul' := by
    intro c g
    exact cauchyTransform_csmul c (g : ℂ → ℂ)

@[simp] theorem compactSupportSolution_apply (g : CcSmooth) :
    compactSupportSolution g = PlanarDbarDisk.cauchyTransform (g : ℂ → ℂ) := rfl

theorem compactSupportSolution_contDiff (g : CcSmooth) :
    ContDiff ℝ (⊤ : ℕ∞) (compactSupportSolution g) :=
  PlanarDbarDisk.contDiff_cauchyTransform g.2.1 g.2.2

theorem compactSupportSolution_dbar (g : CcSmooth) (z : ℂ) :
    PlanarDbarDisk.dbar (compactSupportSolution g) z = (g : ℂ → ℂ) z := by
  rw [compactSupportSolution_apply]
  exact congrFun (dbar_cauchyTransform_eq g.2.1 g.2.2) z

theorem compactSupportSolution_dbar_eq (g : CcSmooth) :
    PlanarDbarDisk.dbar (compactSupportSolution g) = (g : ℂ → ℂ) :=
  dbar_cauchyTransform_eq g.2.1 g.2.2

/-- The sup-norm estimate specialized to the chosen compact-support solution operator. -/
theorem exists_bound_compactSupportSolution {K : Set ℂ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : CcSmooth), tsupport (g : ℂ → ℂ) ⊆ K →
      ∀ z : ℂ, ‖compactSupportSolution g z‖ ≤
        C * supNorm (g : ℂ → ℂ) := by
  obtain ⟨C, hCnonneg, hC⟩ := exists_bound_cauchyTransform hK
  refine ⟨C, hCnonneg, fun g hsub z => ?_⟩
  exact hC (g : ℂ → ℂ) g.2.1 hsub z

end PlanarDbarBounded

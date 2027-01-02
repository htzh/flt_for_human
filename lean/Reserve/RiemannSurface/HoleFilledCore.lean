/-
# The hole-filled core of a tangency-free finite chart-disk union

This module proves the point-set and elementary-geometric lemmas needed to identify the
hole-filled core of a finite union of proper canonical chart disks with the hole-filled
connected component.  The final assembly (under the countable pairwise-frontier
intersection hypothesis, or its tangency-free sufficient condition) is developed below.
-/
module

public import Reserve.RiemannSurface.ChartDiskBarriers
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Connected.PathConnected

@[expose] public section

set_option autoImplicit false

open scoped Topology Manifold ContDiff InnerProductSpace
open Filter Complex Metric Real Set
open TopologicalSpace

noncomputable section

namespace RiemannSurface

universe u

/-! ## A planar crescent is path-connected -/

/-- Squared norm of a point on a circle of radius `ρ` centered at `0` minus the real point
`r`, in terms of the angle. -/
lemma norm_sq_mul_exp_sub (ρ r x : ℝ) :
    ‖(ρ : ℂ) * Complex.exp (((x : ℝ) : ℂ) * Complex.I) - (r : ℂ)‖ ^ 2
      = ρ ^ 2 + r ^ 2 - 2 * ρ * r * Real.cos x := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.cos_sq_add_sin_sq x]

/-- The planar crescent `ball q δ \ closedBall c r`, where `q` lies on the circle of radius
`r` about `c` and `δ > 0`, is path-connected. -/
lemma isPathConnected_planar_ball_sdiff_closedBall
    {q c : ℂ} {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hqc : dist q c = r) :
    IsPathConnected (Metric.ball q δ \ Metric.closedBall c r) := by
  classical
  -- a point on the outward normal ray is in the crescent
  let u : ℂ := (q - c) / (r : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    have hnorm : ‖q - c‖ = r := by simpa [dist_eq_norm] using hqc
    dsimp [u]
    rw [norm_div, hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    field_simp [hr.ne']
  have hq_eq : q = c + (r : ℂ) * u := by
    dsimp [u]
    field_simp [hr.ne']
    ring
  have hnonempty : (Metric.ball q δ \ Metric.closedBall c r).Nonempty := by
    let ρ : ℝ := r + δ / 2
    let z : ℂ := c + (ρ : ℂ) * u
    have hz_mem : z ∈ Metric.ball q δ \ Metric.closedBall c r := by
      constructor
      · rw [Metric.mem_ball, dist_eq_norm]
        have hsub : z - q = ((δ / 2 : ℝ) : ℂ) * u := by
          dsimp [z, ρ]
          rw [hq_eq]
          push_cast
          ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ),
          hu_norm, mul_one]
        linarith
      · intro hcl
        have hd : dist z c ≤ r := Metric.mem_closedBall.mp hcl
        have hdist : dist z c = ρ := by
          rw [dist_eq_norm]
          have hsub : z - c = (ρ : ℂ) * u := by dsimp [z]; ring
          rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by
            dsimp [ρ]; positivity), hu_norm, mul_one]
        rw [hdist] at hd
        dsimp [ρ] at hd
        linarith
    exact ⟨z, hz_mem⟩
  rw [isPathConnected_iff]
  refine ⟨hnonempty, ?_⟩
  intro z hz w hw
  -- radial point with the same distance to `c` as `z`
  let ρ : ℝ := ‖z - c‖
  let pz : ℂ := c + (ρ : ℂ) * u
  rw [Set.mem_sdiff] at hz hw
  have hz' : z ∈ Metric.ball q δ := hz.1
  have hw' : w ∈ Metric.ball q δ := hw.1
  rw [Metric.mem_ball, dist_eq_norm] at hz' hw'
  have hz_notcl : ¬ ‖z - c‖ ≤ r := by
    intro hle
    exact hz.2 (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
  have hw_notcl : ¬ ‖w - c‖ ≤ r := by
    intro hle
    exact hw.2 (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
  have hρ_gt : r < ρ := by
    exact lt_of_not_ge hz_notcl
  have hρpos : 0 < ρ := lt_trans hr hρ_gt
  have hρ_lt : ρ < r + δ := by
    have htri : ‖z - c‖ ≤ ‖z - q‖ + ‖q - c‖ := by
      rw [show z - c = (z - q) + (q - c) by ring]
      exact norm_add_le _ _
    have hqnorm : ‖q - c‖ = r := by simpa [dist_eq_norm] using hqc
    rw [hqnorm] at htri
    linarith [hz']
  have hz_notmem : z ∉ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact not_le.mpr hρ_gt
  -- the arc from `pz` to `z` on the circle of radius `ρ` about `c`
  let v : ℂ := (z - c) / (ρ : ℂ)
  have hv_norm : ‖v‖ = 1 := by
    dsimp [v]
    have hρeq : ρ = ‖z - c‖ := rfl
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos, hρeq]
    exact div_self (ne_of_gt (by linarith : 0 < ‖z - c‖))
  let wunit : ℂ := v / u
  have hwunit_norm : ‖wunit‖ = 1 := by
    dsimp [wunit]
    rw [norm_div, hv_norm, hu_norm, div_one]
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu_norm
    norm_num at hu_norm
  have hwunit_ne : wunit ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hwunit_norm
    norm_num at hwunit_norm
  let θ : ℝ := Complex.arg wunit
  have harg_exp : Complex.exp (((θ : ℝ) : ℂ) * Complex.I) = wunit := by
    have := Complex.norm_mul_exp_arg_mul_I wunit
    rw [hwunit_norm] at this
    simpa using this
  let f : ℝ → ℂ := fun t =>
    c + (ρ : ℂ) * u * Complex.exp ((((t * θ : ℝ) : ℂ) * Complex.I))
  have hfcont : Continuous f := by
    dsimp [f]
    fun_prop
  have hf0 : f 0 = pz := by
    dsimp [f, pz]
    simp
  have hf1 : f 1 = z := by
    dsimp [f]
    have hexp : Complex.exp ((((1 : ℝ) * θ : ℝ) : ℂ) * Complex.I) = wunit := by
      simpa using harg_exp
    rw [hexp]
    dsimp [wunit, v]
    have hρc : ((ρ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρpos.ne'
    field_simp [hu_ne, hρc]
    ring
  have hmem : f '' Set.Icc (0 : ℝ) 1 ⊆ Metric.ball q δ \ Metric.closedBall c r := by
    rintro y ⟨t, ht, rfl⟩
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    let e : ℂ := Complex.exp ((((t * θ : ℝ) : ℂ) * Complex.I))
    have he_norm : ‖e‖ = 1 := by
      dsimp [e]
      have := Complex.norm_exp_ofReal_mul_I (t * θ)
      simpa using this
    have he_re : e.re = Real.cos (t * θ) := by
      dsimp [e]
      simpa using Complex.exp_ofReal_mul_I_re (t * θ)
    have hnorm_radial : ‖f t - c‖ = ρ := by
      have hsub : f t - c = ((ρ : ℂ) * u) * e := by
        dsimp [f, e]
        ring
      rw [hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos,
        hu_norm, he_norm]
      ring
    constructor
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub : f t - q = u * ((ρ : ℂ) * e - (r : ℂ)) := by
        dsimp [f, e]
        rw [hq_eq]
        ring
      have hnorm_arc : ‖f t - q‖ = ‖(ρ : ℂ) * e - (r : ℂ)‖ := by
        rw [hsub, norm_mul, hu_norm, one_mul]
      have hsq : ‖(ρ : ℂ) * e - (r : ℂ)‖ ^ 2
          = ρ ^ 2 + r ^ 2 - 2 * ρ * r * Real.cos (t * θ) := by
        have hee : e = Complex.exp (((((t * θ : ℝ) : ℂ))) * Complex.I) := rfl
        rw [hee, norm_sq_mul_exp_sub ρ r (t * θ)]
      have hsq1 : ‖(ρ : ℂ) * Complex.exp (((θ : ℝ) : ℂ) * Complex.I) - (r : ℂ)‖ ^ 2
          < δ ^ 2 := by
        have h1 : ‖(ρ : ℂ) * Complex.exp (((θ : ℝ) : ℂ) * Complex.I) - (r : ℂ)‖ = ‖z - q‖ := by
          have hexpw : Complex.exp (((θ : ℝ) : ℂ) * Complex.I) = wunit := harg_exp
          rw [hexpw]
          have hsubz : z - q = u * ((ρ : ℂ) * wunit - (r : ℂ)) := by
            dsimp [wunit, v]
            have hρc : ((ρ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρpos.ne'
            rw [hq_eq]
            field_simp [hu_ne, hρc]
            ring
          rw [hsubz, norm_mul, hu_norm, one_mul]
        rw [h1]
        have hzn : ‖z - q‖ < δ := hz'
        exact sq_lt_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hδ]
          exact hzn)
      have hcos : Real.cos θ ≤ Real.cos (t * θ) := by
        have hθπ : |θ| ≤ π := by
          dsimp [θ]
          exact Complex.abs_arg_le_pi wunit
        have htabs : |t| ≤ 1 := by
          rw [abs_of_nonneg ht0]
          exact ht1
        have hle : |t * θ| ≤ |θ| := by
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg θ) htabs
        have hmono := Real.cos_le_cos_of_nonneg_of_le_pi (x := |t * θ|) (y := |θ|)
          (abs_nonneg (t * θ)) hθπ hle
        -- hmono : cos |tθ| ≤ cos |θ|, i.e. cos(tθ) ≤ cosθ
        rw [Real.cos_abs, Real.cos_abs] at hmono
        exact hmono
      have hsqθ : ‖(ρ : ℂ) * Complex.exp (((θ : ℝ) : ℂ) * Complex.I) - (r : ℂ)‖ ^ 2
          = ρ ^ 2 + r ^ 2 - 2 * ρ * r * Real.cos θ := by
        rw [norm_sq_mul_exp_sub ρ r θ]
      have hsq_lt : ‖(ρ : ℂ) * e - (r : ℂ)‖ ^ 2 < δ ^ 2 := by
        have hsq1' : ρ ^ 2 + r ^ 2 - 2 * ρ * r * Real.cos θ < δ ^ 2 := by
          rw [← hsqθ]
          exact hsq1
        have hmul := mul_le_mul_of_nonneg_left hcos (le_of_lt (mul_pos hρpos hr))
        rw [hsq]
        nlinarith
      have hnonneg : 0 ≤ ‖(ρ : ℂ) * e - (r : ℂ)‖ := norm_nonneg _
      have hlt : ‖(ρ : ℂ) * e - (r : ℂ)‖ < δ := by
        nlinarith [sq_nonneg (‖(ρ : ℂ) * e - (r : ℂ)‖ - δ), hnonneg, hδ]
      rwa [hnorm_arc]
    · rw [Metric.mem_closedBall, dist_eq_norm]
      rw [hnorm_radial]
      exact not_le.mpr hρ_gt
  have hjoined_arc : JoinedIn (Metric.ball q δ \ Metric.closedBall c r) pz z :=
    JoinedIn.ofLine hfcont.continuousOn hf0 hf1 hmem
  -- the radial segment from `pz` to `pw`
  let ρw : ℝ := ‖w - c‖
  let pw : ℂ := c + (ρw : ℂ) * u
  have hw_gt : r < ρw := lt_of_not_ge hw_notcl
  have hw_lt : ρw < r + δ := by
    have htri : ‖w - c‖ ≤ ‖w - q‖ + ‖q - c‖ := by
      rw [show w - c = (w - q) + (q - c) by ring]
      exact norm_add_le _ _
    have hqnorm : ‖q - c‖ = r := by simpa [dist_eq_norm] using hqc
    rw [hqnorm] at htri
    linarith [hw']
  have hseg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      c + (((1 - t) * ρ + t * ρw : ℝ) : ℂ) * u ∈
        Metric.ball q δ \ Metric.closedBall c r := by
    intro t ht
    let ρt : ℝ := (1 - t) * ρ + t * ρw
    have hρt_gt : r < ρt := by
      dsimp [ρt]
      by_cases ht1 : t = 1
      · subst t
        simpa using hw_gt
      · have h1pos : 0 < 1 - t := by
          have h1nn : 0 ≤ 1 - t := by linarith [ht.2]
          exact lt_of_le_of_ne h1nn (by intro h0; apply ht1; linarith)
        have h2nn : 0 ≤ t := ht.1
        have hpos : 0 < (1 - t) * (ρ - r) + t * (ρw - r) :=
          add_pos_of_pos_of_nonneg (mul_pos h1pos (by linarith))
            (mul_nonneg h2nn (by linarith))
        have heq : ρt - r = (1 - t) * (ρ - r) + t * (ρw - r) := by
          dsimp [ρt]; ring
        linarith
    have hρt_lt : ρt < r + δ := by
      dsimp [ρt]
      by_cases ht1 : t = 1
      · subst t
        simpa using hw_lt
      · have h1pos : 0 < 1 - t := by
          have h1nn : 0 ≤ 1 - t := by linarith [ht.2]
          exact lt_of_le_of_ne h1nn (by intro h0; apply ht1; linarith)
        have h2nn : 0 ≤ t := ht.1
        have hpos : 0 < (1 - t) * (r + δ - ρ) + t * (r + δ - ρw) :=
          add_pos_of_pos_of_nonneg (mul_pos h1pos (by linarith))
            (mul_nonneg h2nn (by linarith))
        have heq : (r + δ) - ρt = (1 - t) * (r + δ - ρ) + t * (r + δ - ρw) := by
          dsimp [ρt]; ring
        linarith
    constructor
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub : c + (ρt : ℂ) * u - q = ((ρt - r : ℝ) : ℂ) * u := by
        rw [hq_eq]
        push_cast
        ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), hu_norm,
        mul_one]
      linarith
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : c + (ρt : ℂ) * u - c = (ρt : ℂ) * u := by ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (lt_trans hr hρt_gt), hu_norm, mul_one]
      exact not_le.mpr hρt_gt
  let gline : ℝ → ℂ := fun t => c + (((1 - t) * ρ + t * ρw : ℝ) : ℂ) * u
  have hgcont : Continuous gline := by dsimp [gline]; fun_prop
  have hg0 : gline 0 = pz := by dsimp [gline, pz]; ring_nf
  have hg1 : gline 1 = pw := by dsimp [gline, pw]; ring_nf
  have hjoined_seg : JoinedIn (Metric.ball q δ \ Metric.closedBall c r) pz pw :=
    JoinedIn.ofLine hgcont.continuousOn hg0 hg1 (by
      rintro y ⟨t, ht, rfl⟩
      exact hseg_mem t ht)
  -- arc from `w` to `pw`, reversed
  let ρw' : ℝ := ‖w - c‖
  have hw_arc : JoinedIn (Metric.ball q δ \ Metric.closedBall c r) w pw := by
    -- same construction as for `z`, with `ρw` in place of `ρ`
    let vw : ℂ := (w - c) / (ρw : ℂ)
    have hvw_norm : ‖vw‖ = 1 := by
      dsimp [vw]
      have hρeq : ρw = ‖w - c‖ := rfl
      have hρwpos : 0 < ρw := lt_trans hr hw_gt
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hρwpos, hρeq]
      exact div_self (ne_of_gt (by linarith : 0 < ‖w - c‖))
    let ww : ℂ := vw / u
    have hww_norm : ‖ww‖ = 1 := by
      dsimp [ww]
      rw [norm_div, hvw_norm, hu_norm, div_one]
    have hww_ne : ww ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hww_norm
      norm_num at hww_norm
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hu_norm
      norm_num at hu_norm
    let θw : ℝ := Complex.arg ww
    have hargw_exp : Complex.exp (((θw : ℝ) : ℂ) * Complex.I) = ww := by
      have := Complex.norm_mul_exp_arg_mul_I ww
      rw [hww_norm] at this
      simpa using this
    let fw : ℝ → ℂ := fun t =>
      c + (ρw : ℂ) * u * Complex.exp ((((t * θw : ℝ) : ℂ) * Complex.I))
    have hfwcont : Continuous fw := by dsimp [fw]; fun_prop
    have hfw0 : fw 0 = pw := by dsimp [fw, pw]; simp
    have hfw1 : fw 1 = w := by
      dsimp [fw]
      have hexp : Complex.exp ((((1 : ℝ) * θw : ℝ) : ℂ) * Complex.I) = ww := by
        simpa using hargw_exp
      rw [hexp]
      dsimp [ww, vw]
      have hρc : ((ρw : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (lt_trans hr hw_gt).ne'
      field_simp [hu_ne, hρc]
      ring
    have hfmem : fw '' Set.Icc (0 : ℝ) 1 ⊆ Metric.ball q δ \ Metric.closedBall c r := by
      rintro y ⟨t, ht, rfl⟩
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      let e : ℂ := Complex.exp ((((t * θw : ℝ) : ℂ) * Complex.I))
      have he_norm : ‖e‖ = 1 := by
        dsimp [e]
        simpa using Complex.norm_exp_ofReal_mul_I (t * θw)
      have hnorm_radial : ‖fw t - c‖ = ρw := by
        have hsub : fw t - c = ((ρw : ℂ) * u) * e := by dsimp [fw, e]; ring
        rw [hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (lt_trans hr hw_gt), hu_norm, he_norm]
        ring
      constructor
      · rw [Metric.mem_ball, dist_eq_norm]
        have hsub : fw t - q = u * ((ρw : ℂ) * e - (r : ℂ)) := by
          dsimp [fw, e]
          rw [hq_eq]
          ring
        have hnorm_arc : ‖fw t - q‖ = ‖(ρw : ℂ) * e - (r : ℂ)‖ := by
          rw [hsub, norm_mul, hu_norm, one_mul]
        have hsq : ‖(ρw : ℂ) * e - (r : ℂ)‖ ^ 2
            = ρw ^ 2 + r ^ 2 - 2 * ρw * r * Real.cos (t * θw) := by
          dsimp [e]
          rw [norm_sq_mul_exp_sub ρw r (t * θw)]
        have hsqθ : ‖(ρw : ℂ) * Complex.exp (((θw : ℝ) : ℂ) * Complex.I) - (r : ℂ)‖ ^ 2
            = ρw ^ 2 + r ^ 2 - 2 * ρw * r * Real.cos θw := by
          rw [norm_sq_mul_exp_sub ρw r θw]
        have hsq1 : ‖(ρw : ℂ) * Complex.exp (((θw : ℝ) : ℂ) * Complex.I) - (r : ℂ)‖ ^ 2
            < δ ^ 2 := by
          have h1 : ‖(ρw : ℂ) * Complex.exp (((θw : ℝ) : ℂ) * Complex.I) - (r : ℂ)‖ =
              ‖w - q‖ := by
            rw [hargw_exp]
            have hsubw : w - q = u * ((ρw : ℂ) * ww - (r : ℂ)) := by
              dsimp [ww, vw]
              have hρc : ((ρw : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (lt_trans hr hw_gt).ne'
              rw [hq_eq]
              field_simp [hu_ne, hρc]
              ring
            rw [hsubw, norm_mul, hu_norm, one_mul]
          rw [h1]
          have hwn : ‖w - q‖ < δ := hw'
          exact sq_lt_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hδ]
            exact hwn)
        have hcos : Real.cos θw ≤ Real.cos (t * θw) := by
          have hθπ : |θw| ≤ π := by dsimp [θw]; exact Complex.abs_arg_le_pi ww
          have htabs : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; exact ht1
          have hle : |t * θw| ≤ |θw| := by
            rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg θw) htabs
          have hmono := Real.cos_le_cos_of_nonneg_of_le_pi (x := |t * θw|) (y := |θw|)
            (abs_nonneg (t * θw)) hθπ hle
          rw [Real.cos_abs, Real.cos_abs] at hmono
          exact hmono
        have hsq_lt : ‖(ρw : ℂ) * e - (r : ℂ)‖ ^ 2 < δ ^ 2 := by
          have hsq1' : ρw ^ 2 + r ^ 2 - 2 * ρw * r * Real.cos θw < δ ^ 2 := by
            rw [← hsqθ]
            exact hsq1
          have hmul := mul_le_mul_of_nonneg_left hcos
            (le_of_lt (mul_pos (lt_trans hr hw_gt) hr))
          rw [hsq]
          nlinarith
        have hnonneg : 0 ≤ ‖(ρw : ℂ) * e - (r : ℂ)‖ := norm_nonneg _
        have hlt : ‖(ρw : ℂ) * e - (r : ℂ)‖ < δ := by
          nlinarith [sq_nonneg (‖(ρw : ℂ) * e - (r : ℂ)‖ - δ), hnonneg, hδ]
        rwa [hnorm_arc]
      · rw [Metric.mem_closedBall, dist_eq_norm]
        rw [hnorm_radial]
        exact not_le.mpr hw_gt
    have hjoined_w : JoinedIn (Metric.ball q δ \ Metric.closedBall c r) pw w :=
      JoinedIn.ofLine hfwcont.continuousOn hfw0 hfw1 hfmem
    exact hjoined_w.symm
  -- concatenate `z → pz → pw → w`
  exact hjoined_arc.symm.trans (hjoined_seg.trans hw_arc.symm)

/-- Two unit complex numbers orthogonal to the same rotated unit vector are equal up to
sign. -/
lemma eq_or_eq_neg_of_unit_of_inner_mul_I_eq_zero {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ⟪u * Complex.I, v⟫_ℝ = 0) :
    v = u ∨ v = -u := by
  classical
  let z : ℂ := v * (starRingEnd ℂ) u
  have hz_norm : ‖z‖ = 1 := by
    simp [z, hv, hu]
  have hz_im : z.im = 0 := by
    have hh := h
    rw [Complex.inner] at hh
    have heq : v * (starRingEnd ℂ) (u * Complex.I) = z * (-Complex.I) := by
      dsimp [z]
      rw [map_mul, Complex.conj_I]
      ring
    rw [heq] at hh
    simpa using hh
  have hz_normSq : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz_norm]
    norm_num
  rw [Complex.normSq_apply, hz_im] at hz_normSq
  have hz_re_sq : z.re ^ 2 = 1 := by nlinarith
  have hconju : (starRingEnd ℂ) u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  have hzu : z * u = v := by
    dsimp [z]
    calc v * (starRingEnd ℂ) u * u = v * ((starRingEnd ℂ) u * u) := by ring
      _ = v := by rw [hconju, mul_one]
  rcases sq_eq_one_iff.mp hz_re_sq with hre | hre
  · left
    have hz1 : z = 1 := by
      apply Complex.ext <;> simp [hre, hz_im]
    rw [← hzu, hz1]
    ring
  · right
    have hzm1 : z = -1 := by
      apply Complex.ext <;> simp [hre, hz_im]
    rw [← hzu, hzm1]
    ring

/-- A planar open ball minus a countable set is preconnected. -/
lemma isPreconnected_ball_sdiff_countable {c : ℂ} {R : ℝ} (hR : 0 < R)
    {S : Set ℂ} (hS : S.Countable) :
    IsPreconnected (Metric.ball c R \ S) := by
  classical
  -- a homeomorphism from the ball to `ℂ`
  let h : Metric.ball c R ≃ₜ ℂ :=
    ((OpenPartialHomeomorph.unitBallBall (E := ℂ) c R hR).symm.toHomeomorphSourceTarget).trans
      (Homeomorph.unitBall (E := ℂ)).symm
  let T : Set ℂ := h '' (Subtype.val ⁻¹' S)
  have hT : T.Countable :=
    (hS.preimage (Subtype.val_injective : Function.Injective (Subtype.val : Metric.ball c R → ℂ))).image h
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hcomp : IsPathConnected (Tᶜ) :=
    hT.isPathConnected_compl_of_one_lt_rank hrank
  have hpre : IsPreconnected (h ⁻¹' Tᶜ) :=
    h.isPreconnected_preimage.2 hcomp.isConnected.isPreconnected
  -- the image in `ℂ` of the subtype set `h ⁻¹' Tᶜ` is `ball c R \ S`
  have himage : Subtype.val '' (h ⁻¹' Tᶜ) = Metric.ball c R \ S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.2, ?_⟩
      intro hxS
      exact hy ⟨⟨y.1, y.2⟩, hxS, rfl⟩
    · rintro ⟨hxball, hxnotS⟩
      refine ⟨⟨x, hxball⟩, ?_, rfl⟩
      intro hxT
      rcases hxT with ⟨z, hzS, hzx⟩
      have hz : z = ⟨x, hxball⟩ := h.injective hzx
      change z.1 ∈ S at hzS
      have hzx' : z.1 = x := by rw [hz]
      exact hxnotS (hzx' ▸ hzS)
  have hpre' : IsPreconnected (Subtype.val '' (h ⁻¹' Tᶜ)) :=
    hpre.image Subtype.val continuous_subtype_val.continuousOn
  rwa [himage] at hpre'

/-- A canonical chart disk minus a countable set is preconnected. -/
lemma isPreconnected_perronChartDisk_sdiff_countable
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {q : X} {δ : ℝ} (hδ : 0 < δ)
    (hclosedδ : Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ ⊆
      (extChartAt 𝓘(ℂ) q).target)
    {S : Set X} (hS : S.Countable) :
    IsPreconnected (perronChartDisk q δ \ S) := by
  classical
  set e := extChartAt 𝓘(ℂ) q with he
  let T : Set ℂ := e '' (S ∩ perronChartDisk q δ)
  have hT : T.Countable :=
    (hS.mono Set.inter_subset_left).image e
  have hpre : IsPreconnected (Metric.ball (e q) δ \ T) :=
    isPreconnected_ball_sdiff_countable hδ hT
  have hcont : ContinuousOn e.symm (Metric.ball (e q) δ) :=
    (continuousOn_extChartAt_symm (I := 𝓘(ℂ)) q).mono
      (fun z hz => hclosedδ (Metric.ball_subset_closedBall hz))
  have himage := hpre.image e.symm (hcont.mono Set.sdiff_subset)
  have hball : e.symm '' Metric.ball (e q) δ = perronChartDisk q δ :=
    image_ball_extChartAt_symm hδ hclosedδ
  have hEq : e.symm '' (Metric.ball (e q) δ \ T) =
      perronChartDisk q δ \ S := by
    ext x
    constructor
    · rintro ⟨w, ⟨hwball, hwT⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← hball]
        exact ⟨w, hwball, rfl⟩
      · intro hxS
        apply hwT
        refine ⟨e.symm w, ⟨hxS, ?_⟩, ?_⟩
        · rw [← hball]
          exact ⟨w, hwball, rfl⟩
        · have hwt : w ∈ e.target :=
            hclosedδ (Metric.ball_subset_closedBall hwball)
          exact e.right_inv hwt
    · rintro ⟨hxB, hxnotS⟩
      rw [← hball] at hxB
      rcases hxB with ⟨w, hwball, rfl⟩
      refine ⟨w, ⟨hwball, ?_⟩, rfl⟩
      intro hwT
      rcases hwT with ⟨y, ⟨hyS, hyB⟩, hyw⟩
      have hyt : y ∈ e.source := perronChartDisk_subset_source q δ hyB
      have hywt : w ∈ e.target :=
        hclosedδ (Metric.ball_subset_closedBall hwball)
      have hy : y = e.symm w := by
        rw [← hyw]
        exact (e.left_inv hyt).symm
      apply hxnotS
      rw [← hy]
      exact hyS
  rw [← hEq]
  exact himage

/-- The frontier of a nonempty proper open set which is separated from another open set
and lies in its closure cannot be countable.  This is the elementary chart-ball
argument: a small chart ball minus a countable boundary set would be connected, but it
meets both the open set and the complement of its closure. -/
lemma not_countable_frontier_of_open_component
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {D U : Set X} (hDopen : IsOpen D) (hUopen : IsOpen U)
    (hDU : Disjoint D U) (hfrontDne : (frontier D).Nonempty)
    (hfrontD_sub_clU : frontier D ⊆ closure U) :
    ¬ (frontier D).Countable := by
  classical
  intro hcount
  obtain ⟨q, hqfront⟩ := hfrontDne
  obtain ⟨δ, hδpos, hclosedδ, _hsub⟩ :=
    exists_perronRadius_disk_subset q Set.univ isOpen_univ (Set.mem_univ q)
  let B : Set X := perronChartDisk q δ
  have hBopen : IsOpen B := isOpen_perronChartDisk q δ
  have hqB : q ∈ B := center_mem_perronChartDisk hδpos
  have hpre : IsPreconnected (B \ frontier D) :=
    isPreconnected_perronChartDisk_sdiff_countable hδpos hclosedδ hcount
  have hU_disj_clD : Disjoint U (closure D) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    apply Set.eq_empty_of_subset_empty
    intro x hx
    obtain ⟨y, hyU, hyD⟩ := mem_closure_iff.mp hx.2 U hUopen hx.1
    exact Set.disjoint_left.mp hDU hyD hyU
  -- the two open pieces
  let A : Set X := B ∩ D
  let C : Set X := B \ closure D
  have hAopen : IsOpen A := hBopen.inter hDopen
  have hCopen : IsOpen C := hBopen.sdiff isClosed_closure
  have hAdisjC : Disjoint A C := by
    rw [Set.disjoint_iff_inter_eq_empty]
    apply Set.eq_empty_of_subset_empty
    intro x hx
    exact hx.2.2 (subset_closure hx.1.2)
  have hApart : B \ frontier D ⊆ A ∪ C := by
    intro x hx
    rcases hx with ⟨hxB, hxnotS⟩
    by_cases hxD : x ∈ D
    · exact Or.inl ⟨hxB, hxD⟩
    · refine Or.inr ⟨hxB, ?_⟩
      by_contra hxcl
      apply hxnotS
      rw [hDopen.frontier_eq]
      exact ⟨hxcl, hxD⟩
  have hAnonempty : A.Nonempty := by
    have hqclD : q ∈ closure D := frontier_subset_closure hqfront
    obtain ⟨y, hyB, hyD⟩ := mem_closure_iff.mp hqclD B hBopen hqB
    exact ⟨y, hyB, hyD⟩
  have hCnonempty : C.Nonempty := by
    have hqclU : q ∈ closure U := hfrontD_sub_clU hqfront
    obtain ⟨u, huB, huU⟩ := mem_closure_iff.mp hqclU B hBopen hqB
    exact ⟨u, huB, fun hucl => Set.disjoint_left.mp hU_disj_clD huU hucl⟩
  have hA_sub : A ⊆ B \ frontier D := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    intro hxS
    have := hxS.1
    rw [hDopen.frontier_eq] at hxS
    exact hxS.2 hx.2
  have hC_sub : C ⊆ B \ frontier D := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    intro hxS
    exact hx.2 (frontier_subset_closure hxS)
  rcases hpre.subset_or_subset hAopen hCopen hAdisjC hApart with hsubA | hsubC
  · obtain ⟨c, hcC⟩ := hCnonempty
    have hcA : c ∈ A := hsubA (hC_sub hcC)
    exact hcC.2 (subset_closure hcA.2)
  · obtain ⟨a, hA⟩ := hAnonempty
    have haC : a ∈ C := hsubC (hA_sub hA)
    exact haC.2 (subset_closure hA.2)

/-- The set of points lying on the frontiers of two distinct disks of a finite family. -/
def pairwiseFrontierIntersections {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (s : Finset (X × ℝ)) : Set X :=
  {q | ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧
    q ∈ frontier (perronChartDisk i.1 i.2) ∩ frontier (perronChartDisk j.1 j.2)}

/-- **Hole-filled core equality, conditional form.**  If the pairwise frontier intersections of a proper
finite chart-disk family are countable, then the hole-filled core of the union is the
single connected component containing any point of the union. -/
theorem holeFilledCore_eq_holeFilledDomain_of_pairwiseFrontier_countable
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    [NoncompactSpace X]
    {s : Finset (X × ℝ)} {p₀ : X}
    (hvalid : IsProperChartDiskFamily s)
    (hconn : IsPreconnected (chartDiskFamilySet s))
    (hp₀ : p₀ ∈ chartDiskFamilySet s)
    (hfin : (unboundedComplementaryComponents (chartDiskFamilySet s)).Finite)
    (hpairCount : (pairwiseFrontierIntersections s).Countable) :
    holeFilledCore (chartDiskFamilySet s) = holeFilledDomain (chartDiskFamilySet s) p₀ := by
  classical
  set U : Set X := chartDiskFamilySet s with hU
  set H : Set X := holeFilledCore U with hH
  set Ω : Set X := holeFilledDomain U p₀ with hΩ
  set F : Set X := (closure U)ᶜ with hF
  have hUopen : IsOpen U := isOpen_chartDiskFamilySet s
  have hUsubH : U ⊆ H := subset_holeFilledCore hUopen
  have hUsubΩ : U ⊆ Ω := subset_holeFilledDomain_of_preconnected hUopen hconn hp₀
  have hHopen : IsOpen H := isOpen_holeFilledCore hfin
  have hΩopen : IsOpen Ω := isOpen_holeFilledDomain hfin
  have hΩsubH : Ω ⊆ H := connectedComponentIn_subset _ _
  have hclU : closure U =
      ⋃ j ∈ (s : Set (X × ℝ)), closure (perronChartDisk j.1 j.2) := by
    dsimp [U, chartDiskFamilySet]
    exact Finset.closure_biUnion s (fun j => perronChartDisk j.1 j.2)
  -- components of the core are open, hence the complement of `Ω` inside `H` is open
  have hHminusOpen : IsOpen (H \ Ω) := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    let K : Set X := connectedComponentIn H y
    have hKopen : IsOpen K := by
      have := isOpen_holeFilledDomain (U := U) (p₀ := y) hfin
      exact this
    have hyK : y ∈ K := mem_connectedComponentIn hy.1
    refine ⟨K, ?_, hKopen, hyK⟩
    intro z hzK
    refine ⟨connectedComponentIn_subset H y hzK, ?_⟩
    intro hzΩ
    have hK_eq : K = connectedComponentIn H z := connectedComponentIn_eq hzK
    have hzΩ' : z ∈ connectedComponentIn H p₀ := by
      simpa [Ω, H, holeFilledDomain] using hzΩ
    have hΩ_eq : Ω = connectedComponentIn H z :=
      connectedComponentIn_eq hzΩ' 
    have hyΩ : y ∈ Ω := by
      rw [hΩ_eq]
      have : y ∈ K := hyK
      rw [hK_eq] at this
      exact this
    exact hy.2 hyΩ
  have hsub : H ⊆ Ω := by
    intro x hxH
    by_contra hxΩ
    have hxminus : x ∈ H \ Ω := ⟨hxH, hxΩ⟩
    have hxnotClΩ : x ∉ closure Ω := by
      intro hxcl
      obtain ⟨y, hyHminus, hyΩ⟩ :=
        mem_closure_iff.mp hxcl (H \ Ω) hHminusOpen hxminus
      exact hyHminus.2 hyΩ
    have hxnotClU : x ∉ closure U := by
      intro hxcl
      exact hxnotClΩ (closure_mono hUsubΩ hxcl)
    have hxF : x ∈ F := by
      simpa [F] using hxnotClU
    let D : Set X := connectedComponentIn F x
    have hxD : x ∈ D := mem_connectedComponentIn hxF
    have hx_notUnion : x ∉ ⋃ C ∈ unboundedComplementaryComponents U, closure C := by
      have hxH' := hxH
      dsimp [H, holeFilledCore] at hxH'
      simpa only [Set.mem_sdiff, Set.mem_univ, true_and] using hxH' 
    have hDopen : IsOpen D := by
      dsimp [D, F]
      exact (isClosed_closure.isOpen_compl).connectedComponentIn
    have hDsubF : D ⊆ F := connectedComponentIn_subset F x
    -- `D` lies in the core
    have hDsubH : D ⊆ H := by
      intro y hyD
      by_contra hyH
      have hyUnion : y ∈ ⋃ C ∈ unboundedComplementaryComponents U, closure C := by
        by_contra hnot
        apply hyH
        dsimp [H, holeFilledCore]
        simp only [Set.mem_sdiff, Set.mem_univ, true_and]
        exact hnot
      rcases Set.mem_iUnion₂.mp hyUnion with ⟨C, hCmem, hyClC⟩
      rcases hCmem with ⟨⟨z, hzF, hCeq⟩, hCunb⟩
      have hCcomp : C = connectedComponentIn F z := hCeq
      by_cases hCD : C = D
      · -- `C = D` is unbounded, contradicting `x ∈ H`
        have hxUnion : x ∈ ⋃ C ∈ unboundedComplementaryComponents U, closure C := by
          refine Set.mem_iUnion₂.mpr ⟨C, ⟨⟨z, hzF, hCeq⟩, hCunb⟩, ?_⟩
          rw [hCD]
          exact subset_closure hxD
        exact hx_notUnion hxUnion
      · have hCopen : IsOpen C := by
          rw [hCcomp]
          dsimp [F]
          exact (isClosed_closure.isOpen_compl).connectedComponentIn
        have hDdisjC : Disjoint D C := by
          rw [Set.disjoint_iff_inter_eq_empty]
          apply Set.eq_empty_of_subset_empty
          intro w hw
          have hD_eq : D = connectedComponentIn F w := by
            have := connectedComponentIn_eq (x := x) (F := F) (y := w) hw.1
            exact this
          have hC_eq : C = connectedComponentIn F w := by
            have hyC : w ∈ connectedComponentIn F z := by
              rw [← hCcomp]
              exact hw.2
            have := connectedComponentIn_eq (x := z) (F := F) (y := w) hyC
            rw [hCcomp]
            exact this
          exact hCD (hD_eq.trans hC_eq.symm).symm
        have hyNotClC : y ∉ closure C := by
          intro hycl
          obtain ⟨w, hwD, hwC⟩ := mem_closure_iff.mp hycl D hDopen hyD
          exact Set.disjoint_left.mp hDdisjC hwD hwC
        exact hyNotClC hyClC
    have hDcompact : IsCompact (closure D) := by
      by_contra hnc
      have hDunb : D ∈ unboundedComplementaryComponents U := by
        refine ⟨⟨x, hxF, rfl⟩, ?_⟩
        simpa [D] using hnc
      have hxUnion : x ∈ ⋃ C ∈ unboundedComplementaryComponents U, closure C :=
        Set.mem_iUnion₂.mpr ⟨D, hDunb, subset_closure hxD⟩
      exact hx_notUnion hxUnion
    have hDproper : D ≠ Set.univ := by
      intro hDuniv
      have hcomp : IsCompact (Set.univ : Set X) := by
        simpa [hDuniv] using hDcompact
      exact (noncompact_univ X) hcomp
    have hfrontDne : (frontier D).Nonempty :=
      (nonempty_frontier_iff).mpr ⟨⟨x, hxD⟩, hDproper⟩
    have hfrontD_sub_clU : frontier D ⊆ closure U := by
      have := frontier_complementComponent_subset_closure (U := U) (y := x) hxF
      simpa [D, F] using this
    have hDU : Disjoint D U := by
      rw [Set.disjoint_left]
      intro d hdD hdU
      exact hDsubF hdD (subset_closure hdU)
    have hfrontDnotCount : ¬ (frontier D).Countable :=
      not_countable_frontier_of_open_component hDopen hUopen hDU hfrontDne
        hfrontD_sub_clU
    have hnotSubsetP : ¬ frontier D ⊆ pairwiseFrontierIntersections s := by
      intro hsub
      exact hfrontDnotCount (hpairCount.mono hsub)
    obtain ⟨q, hqfrontD, hqnotP⟩ := Set.not_subset.mp hnotSubsetP
    have hqclU : q ∈ closure U := hfrontD_sub_clU hqfrontD
    have hqnotU : q ∉ U := by
      intro hqU
      obtain ⟨d, hdU, hdD⟩ :=
        mem_closure_iff.mp (frontier_subset_closure hqfrontD) U hUopen hqU
      exact Set.disjoint_left.mp hDU hdD hdU
    have hqfrontU : q ∈ frontier U := by
      rw [hUopen.frontier_eq]
      exact ⟨hqclU, hqnotU⟩
    -- the unique disk whose frontier contains `q`
    obtain ⟨i, hi, hqfronti⟩ :=
      frontier_chartDiskFamilySet_subset_iUnion (s := s) hqfrontU
    have hnotclj : ∀ j ∈ s, j ≠ i → q ∉ closure (perronChartDisk j.1 j.2) := by
      intro j hj hji hqclj
      have hqnotDj : q ∉ perronChartDisk j.1 j.2 := by
        intro hqDj
        exact hqnotU (mem_chartDiskFamilySet.mpr ⟨j, hj, hqDj⟩)
      have hqfrontj : q ∈ frontier (perronChartDisk j.1 j.2) := by
        rw [(isOpen_perronChartDisk j.1 j.2).frontier_eq]
        exact ⟨hqclj, hqnotDj⟩
      exact hqnotP ⟨j, hj, i, hi, hji, ⟨hqfrontj, hqfronti⟩⟩
    obtain ⟨hri, hclosedi⟩ := hvalid i hi
    set e : PartialEquiv X ℂ := extChartAt 𝓘(ℂ) i.1 with he
    set z0 : ℂ := e q with hz0
    set c0 : ℂ := e i.1 with hc0
    have hqsrc : q ∈ e.source := by
      have hqcl : q ∈ closure (perronChartDisk i.1 i.2) := frontier_subset_closure hqfronti
      rcases closure_chartDisk_subset_image_closedBall hri hclosedi hqcl with ⟨w, hw, hpw⟩
      have hwt : w ∈ e.target := hclosedi hw
      rw [← hpw]
      exact e.symm.map_source hwt
    have hz0_tgt : z0 ∈ e.target := e.map_source hqsrc
    have hdist0 : dist z0 c0 = i.2 := by
      rw [dist_eq_norm]
      simpa [z0, c0, e, hz0, hc0] using
        norm_extChartAt_sub_eq_of_mem_frontier_perronChartDisk hri hclosedi hqfronti
    have hqsrc_symm : e.symm z0 = q := by
      dsimp [z0]
      exact e.left_inv hqsrc
    -- an open set around `q` avoiding the closures of all other disks
    let Bad : Set X :=
      ⋃ j ∈ ((s.erase i : Finset (X × ℝ)) : Set (X × ℝ)),
        closure (perronChartDisk j.1 j.2)
    have hBadClosed : IsClosed Bad := by
      dsimp [Bad]
      exact isClosed_biUnion_finset (fun j _ => isClosed_closure)
    have hqBad : q ∉ Bad := by
      intro hqBad
      rcases Set.mem_iUnion₂.mp hqBad with ⟨j, hjmem, hqclj⟩
      have hjne : j ≠ i := (Finset.mem_erase.mp hjmem).1
      have hjs : j ∈ s := (Finset.mem_erase.mp hjmem).2
      exact hnotclj j hjs hjne hqclj
    let O : Set X := Badᶜ
    have hOopen : IsOpen O := hBadClosed.isOpen_compl
    have hqO : q ∈ O := hqBad
    have hOpre : e.symm ⁻¹' O ∈ 𝓝 (e q) := by
      have hcont : ContinuousAt e.symm (e q) :=
        continuousAt_extChartAt_symm'' hz0_tgt
      have hmem : O ∈ 𝓝 (e.symm (e q)) := by
        rw [e.left_inv hqsrc]
        exact hOopen.mem_nhds hqO
      exact hcont.preimage_mem_nhds hmem
    have hTgtNhds : e.target ∈ 𝓝 (e q) :=
      (isOpen_extChartAt_target (I := 𝓘(ℂ)) i.1).mem_nhds hz0_tgt
    obtain ⟨δ, hδpos, hδsub⟩ :=
      Metric.mem_nhds_iff.mp (Filter.inter_mem hTgtNhds hOpre)
    have hδTgt : Metric.ball z0 δ ⊆ e.target := fun w hw => (hδsub hw).1
    have hδO : ∀ w ∈ Metric.ball z0 δ, e.symm w ∈ O := by
      intro w hw
      have hwO : w ∈ e.symm ⁻¹' O := (hδsub hw).2
      exact hwO
    -- the chart ball around `q` and the local exterior crescent
    let Bx : Set X := e.source ∩ e ⁻¹' Metric.ball z0 δ
    have hBxopen : IsOpen Bx := by
      dsimp [Bx]
      exact (continuousOn_extChartAt (I := 𝓘(ℂ)) i.1).isOpen_inter_preimage
        (isOpen_extChartAt_source (I := 𝓘(ℂ)) i.1) Metric.isOpen_ball
    have hqBx : q ∈ Bx := by
      refine ⟨hqsrc, ?_⟩
      rw [Set.mem_preimage, hz0]
      exact Metric.mem_ball_self hδpos
    have hBxsubO : Bx ⊆ O := by
      intro x hx
      have hx' : x = e.symm (e x) := (e.left_inv hx.1).symm
      rw [hx']
      exact hδO (e x) hx.2
    let W : Set X := Bx \ closure (perronChartDisk i.1 i.2)
    have hWBxInter : W = Bx ∩ F := by
      ext x
      constructor
      · rintro ⟨hxB, hxnotDi⟩
        refine ⟨hxB, ?_⟩
        simp only [F, Set.mem_compl_iff]
        intro hxclU
        rw [hclU] at hxclU
        rcases Set.mem_iUnion₂.mp hxclU with ⟨j, hjs, hxclj⟩
        by_cases hji : j = i
        · subst j
          exact hxnotDi hxclj
        · have hxO : x ∈ O := hBxsubO hxB
          have hxBad : x ∈ Bad := by
            refine Set.mem_iUnion₂.mpr ⟨j, ?_, hxclj⟩
            exact Finset.mem_erase.mpr ⟨hji, hjs⟩
          exact hxO hxBad
      · rintro ⟨hxB, hxF⟩
        have hxnotClU : x ∉ closure U := by simpa [F] using hxF
        refine ⟨hxB, ?_⟩
        intro hxclDi
        apply hxnotClU
        rw [hclU]
        exact Set.mem_iUnion₂.mpr ⟨i, hi, hxclDi⟩
    -- the planar crescent is preconnected and maps onto `W`
    have hplanarPre : IsPreconnected
        (Metric.ball z0 δ \ Metric.closedBall c0 i.2) :=
      (isPathConnected_planar_ball_sdiff_closedBall hδpos hri hdist0).isConnected.isPreconnected
    have himgBall : e.symm '' Metric.ball z0 δ = Bx := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hwT : w ∈ e.target := hδTgt hw
        refine ⟨?_, ?_⟩
        · simpa using e.symm.map_source hwT
        · rw [Set.mem_preimage, e.right_inv hwT]
          exact hw
      · rintro ⟨hxsrc, hxball⟩
        refine ⟨e x, hxball, ?_⟩
        exact e.left_inv hxsrc
    have himgCl : e.symm '' Metric.closedBall c0 i.2 =
        closure (perronChartDisk i.1 i.2) := by
      have h := closure_perronChartDisk_eq_image_closedBall (p := i.1) (r := i.2)
        hri hclosedi
      simpa [c0, e, hc0] using h.symm
    have himgW : e.symm '' (Metric.ball z0 δ \ Metric.closedBall c0 i.2) = W := by
      have hdiff : e.symm '' (Metric.ball z0 δ \ Metric.closedBall c0 i.2) =
          e.symm '' Metric.ball z0 δ \ e.symm '' Metric.closedBall c0 i.2 := by
        ext x
        constructor
        · rintro ⟨w, ⟨hwA, hwC⟩, rfl⟩
          refine ⟨⟨w, hwA, rfl⟩, ?_⟩
          rintro ⟨w', hw'C, hwx⟩
          have hw'T : w' ∈ e.target := hclosedi hw'C
          have hwT : w ∈ e.target := hδTgt hwA
          have hww' : w' = w := by
            apply e.symm.injOn hw'T hwT
            simpa using hwx
          exact hwC (hww' ▸ hw'C)
        · rintro ⟨⟨w, hwA, rfl⟩, hxnotC⟩
          refine ⟨w, ⟨hwA, ?_⟩, rfl⟩
          intro hwC
          exact hxnotC ⟨w, hwC, rfl⟩
      rw [hdiff, himgBall, himgCl]
    have hWpre : IsPreconnected W := by
      have hcont : ContinuousOn e.symm
          (Metric.ball z0 δ \ Metric.closedBall c0 i.2) :=
        (continuousOn_extChartAt_symm (I := 𝓘(ℂ)) i.1).mono
          (fun w hw => hδTgt hw.1)
      have hpre := hplanarPre.image e.symm hcont
      rw [himgW] at hpre
      exact hpre
    have hWsubF : W ⊆ F := by
      intro x hx
      have hx' := hWBxInter ▸ hx
      exact hx'.2
    -- `W` meets the complementary component `D`
    have hWmeetsD : (W ∩ D).Nonempty := by
      have hqclD : q ∈ closure D := frontier_subset_closure hqfrontD
      obtain ⟨d, hdBx, hdD⟩ := mem_closure_iff.mp hqclD Bx hBxopen hqBx
      have hdF : d ∈ F := hDsubF hdD
      have hdW : d ∈ W := by
        rw [hWBxInter]
        exact ⟨hdBx, hdF⟩
      exact ⟨d, hdW, hdD⟩
    have hWsubD : W ⊆ D := by
      obtain ⟨d, hdW, hdD⟩ := hWmeetsD
      have hsub := hWpre.subset_connectedComponentIn hdW hWsubF
      -- `connectedComponentIn F d = D`
      have hdD' : d ∈ connectedComponentIn F x := hdD
      have hcomp : connectedComponentIn F d = D := by
        have := connectedComponentIn_eq hdD'
        exact this.symm
      rwa [hcomp] at hsub
    -- consequently `q` lies in the hole-filled core
    have hqH : q ∈ H := by
      simp only [H, holeFilledCore, Set.mem_sdiff, Set.mem_univ, true_and]
      intro hqUnion
      rcases Set.mem_iUnion₂.mp hqUnion with ⟨C, hCmem, hqclC⟩
      rcases hCmem with ⟨⟨z, hzF, hCeq⟩, hCunb⟩
      have hCcomp : C = connectedComponentIn F z := hCeq
      have hCopen : IsOpen C := by
        rw [hCcomp]
        dsimp [F]
        exact (isClosed_closure.isOpen_compl).connectedComponentIn
      obtain ⟨c, hcBx, hcC⟩ := mem_closure_iff.mp hqclC Bx hBxopen hqBx
      have hcF : c ∈ F := by
        have hcC' : c ∈ connectedComponentIn F z := by rwa [← hCcomp]
        exact connectedComponentIn_subset F z hcC'
      have hcW : c ∈ W := by
        rw [hWBxInter]
        exact ⟨hcBx, hcF⟩
      have hcD : c ∈ D := hWsubD hcW
      have hCD : C = D := by
        have h1 : C = connectedComponentIn F c := by
          rw [hCcomp]
          exact connectedComponentIn_eq (by rwa [← hCcomp])
        have h2 : D = connectedComponentIn F c := by
          dsimp [D]
          exact connectedComponentIn_eq hcD
        exact h1.trans h2.symm
      rw [hCD] at hCunb
      exact hCunb hDcompact
    -- `q` is in `Ω`
    have hqΩ : q ∈ Ω := by
      by_contra hqnotΩ
      have hqminus : q ∈ H \ Ω := ⟨hqH, hqnotΩ⟩
      have hqnotClΩ : q ∉ closure Ω := by
        intro hqclΩ
        obtain ⟨y, hyHminus, hyΩ⟩ :=
          mem_closure_iff.mp hqclΩ (H \ Ω) hHminusOpen hqminus
        exact hyHminus.2 hyΩ
      exact hqnotClΩ (closure_mono hUsubΩ hqclU)
    -- `D` meets `Ω`, hence is contained in `Ω`
    have hDΩinter : (D ∩ Ω).Nonempty := by
      have hqclD : q ∈ closure D := frontier_subset_closure hqfrontD
      obtain ⟨d, hdΩ, hdD⟩ := mem_closure_iff.mp hqclD Ω hΩopen hqΩ
      exact ⟨d, hdD, hdΩ⟩
    have hDsubΩ : D ⊆ Ω := by
      have hDpre : IsPreconnected D := isPreconnected_connectedComponentIn
      have hΩpre : IsPreconnected Ω := isPreconnected_connectedComponentIn
      have hΩeq : Ω = connectedComponentIn H p₀ := rfl
      have hp0H : p₀ ∈ H := hUsubH hp₀
      have hp0Ω : p₀ ∈ Ω := by
        rw [hΩeq]
        exact mem_connectedComponentIn hp0H
      have hUnionpre : IsPreconnected (D ∪ Ω) :=
        hDpre.union' hDΩinter hΩpre
      have hUnionSubH : D ∪ Ω ⊆ H := by
        intro y hy
        rcases hy with hyD | hyΩ
        · exact hDsubH hyD
        · exact hΩsubH hyΩ
      have := hUnionpre.subset_connectedComponentIn (x := p₀)
        (Or.inr hp0Ω) hUnionSubH
      intro d hdD
      exact this (Or.inl hdD)
    exact hxΩ (hDsubΩ hxD)
  apply Set.Subset.antisymm hsub hΩsubH

/-- Non-tangency implies that a common frontier point of two disks is a regular point of
the squared-distance function of the second disk restricted to the boundary circle of the
first. -/
lemma diskTangencyFunction_deriv_ne_zero_of_noTangent
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {j : X × ℝ} {p : X} {r : ℝ} {q : X} {t0 : ℝ}
    (hj : 0 < j.2) (hr : 0 < r)
    (hclosedj : Metric.closedBall (extChartAt 𝓘(ℂ) j.1 j.1) j.2 ⊆
      (extChartAt 𝓘(ℂ) j.1).target)
    (hclosedp : Metric.closedBall (extChartAt 𝓘(ℂ) p p) r ⊆
      (extChartAt 𝓘(ℂ) p).target)
    (hqj : q ∈ frontier (perronChartDisk j.1 j.2))
    (hqp : q ∈ frontier (perronChartDisk p r))
    (hno : chartDiskOutwardNormal j.1 q ≠ chartDiskOutwardNormal p q ∧
      chartDiskOutwardNormal j.1 q ≠ - chartDiskOutwardNormal p q)
    (ht0dom : t0 ∈ diskTangencyDomain j p)
    (ht0c : circleMap (extChartAt 𝓘(ℂ) j.1 j.1) j.2 t0 = extChartAt 𝓘(ℂ) j.1 q) :
    deriv (diskTangencyFunction j p) t0 ≠ 0 := by
  classical
  intro hderiv_zero
  set ej := extChartAt 𝓘(ℂ) j.1 with hej
  set ep := extChartAt 𝓘(ℂ) p with hep
  set eq := extChartAt 𝓘(ℂ) q with heq
  set c := ej j.1 with hc
  set cp := ep p with hcp
  set z0 := ej q with hz0
  set w0 := eq q with hw0def
  set wj : ℂ := z0 - c with hwjdef
  set wp : ℂ := ep q - cp with hwpdef
  set vj : ℂ := deriv (fun w => ej (eq.symm w)) w0 with hvjdef
  set vp : ℂ := deriv (fun w => ep (eq.symm w)) w0 with hvpdef
  set vT : ℂ := deriv (fun z => ep (ej.symm z)) z0 with hvTdef
  have hqsrcj : q ∈ ej.source := by
    have hqcl : q ∈ closure (perronChartDisk j.1 j.2) := frontier_subset_closure hqj
    rcases closure_chartDisk_subset_image_closedBall hj hclosedj hqcl with ⟨w, hw, hpw⟩
    have hwt : w ∈ ej.target := hclosedj hw
    rw [← hpw]
    exact ej.map_target hwt
  have hqsrcp : q ∈ ep.source := by
    have hqcl : q ∈ closure (perronChartDisk p r) := frontier_subset_closure hqp
    rcases closure_chartDisk_subset_image_closedBall hr hclosedp hqcl with ⟨w, hw, hpw⟩
    have hwt : w ∈ ep.target := hclosedp hw
    rw [← hpw]
    exact ep.map_target hwt
  have hz0_tgt : z0 ∈ ej.target := ej.map_source hqsrcj
  have hz0_symm : ej.symm z0 = q := ej.left_inv hqsrcj
  have hnorm_wp : ‖wp‖ = r := by
    simpa [wp, ep, cp] using
      norm_extChartAt_sub_eq_of_mem_frontier_perronChartDisk hr hclosedp hqp
  have hnorm_wj : ‖wj‖ = j.2 := by
    simpa [wj, ej, c, z0] using
      norm_extChartAt_sub_eq_of_mem_frontier_perronChartDisk hj hclosedj hqj
  have hwp_ne : wp ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hnorm_wp
    linarith
  have hwj_ne : wj ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hnorm_wj
    linarith
  have hvj_ne : vj ≠ 0 := by
    have := deriv_chart_transition_ne_zero (p := j.1) (q := q) hqsrcj
    simpa [vj, ej, eq, w0] using this
  have hvp_ne : vp ≠ 0 := by
    have := deriv_chart_transition_ne_zero (p := p) (q := q) hqsrcp
    simpa [vp, ep, eq, w0] using this
  have hvrel : vp = vT * vj := by
    have h := deriv_transition_comp_eq j.1 p q hqsrcj hqsrcp
    simpa [vp, vT, vj, ej, ep, eq, z0, w0] using h
  have hvT_ne : vT ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hvrel
    exact hvp_ne hvrel
  -- factorization of the outward normals
  let Aj : ℂ := (starRingEnd ℂ) vj / ((‖vj‖ : ℝ) : ℂ)
  let BT : ℂ := (starRingEnd ℂ) vT / ((‖vT‖ : ℝ) : ℂ)
  have hu_j : chartDiskOutwardNormal j.1 q = Aj * (wj / (j.2 : ℂ)) := by
    have hdef : chartDiskOutwardNormal j.1 q =
        ((starRingEnd ℂ) vj * wj) / ((‖vj‖ * j.2 : ℝ) : ℂ) := by
      simp only [chartDiskOutwardNormal, vj, wj, z0, c, ej, eq, w0]
      rw [hnorm_wj]
    rw [hdef]
    dsimp [Aj]
    rw [Complex.ofReal_mul]
    have hnormpos : 0 < ‖vj‖ := norm_pos_iff.mpr hvj_ne
    field_simp [hnormpos.ne', hj.ne']
  have hu_p : chartDiskOutwardNormal p q = BT * Aj * (wp / (r : ℂ)) := by
    have hdef : chartDiskOutwardNormal p q =
        ((starRingEnd ℂ) vp * wp) / ((‖vp‖ * r : ℝ) : ℂ) := by
      simp only [chartDiskOutwardNormal, vp, wp, cp, ep, eq, w0]
      rw [hnorm_wp]
    rw [hdef]
    dsimp [BT, Aj]
    have hnormvj : 0 < ‖vj‖ := norm_pos_iff.mpr hvj_ne
    have hnormvT : 0 < ‖vT‖ := norm_pos_iff.mpr hvT_ne
    rw [hvrel, norm_mul]
    simp only [map_mul]
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    field_simp [hnormvj.ne', hnormvT.ne', hr.ne']
  -- if the derivative vanished, the inner product of the two radial data vanishes
  have hderiv_inner : (2 : ℝ) * ⟪wp, vT * (wj * Complex.I)⟫_ℝ = 0 := by
    have hhas := diskTangencyFunction_hasDerivAt j p ht0dom
    rw [hhas.deriv] at hderiv_zero
    have h1 : ep (ej.symm (circleMap c j.2 t0)) - cp = wp := by
      rw [ht0c, hz0_symm]
    have h3 : (j.2 : ℂ) * (Complex.exp (((t0 : ℝ) : ℂ) * Complex.I) * Complex.I) =
        wj * Complex.I := by
      have hc_eq : (j.2 : ℂ) * Complex.exp (((t0 : ℝ) : ℂ) * Complex.I) = wj := by
        have hfrom := ht0c
        dsimp [circleMap] at hfrom
        have hz : z0 - c = (j.2 : ℂ) * Complex.exp (((t0 : ℝ) : ℂ) * Complex.I) := by
          rw [← hfrom]
          ring
        simpa [wj] using hz.symm
      calc
        (j.2 : ℂ) * (Complex.exp (((t0 : ℝ) : ℂ) * Complex.I) * Complex.I) =
            ((j.2 : ℂ) * Complex.exp (((t0 : ℝ) : ℂ) * Complex.I)) * Complex.I := by ring
        _ = wj * Complex.I := by rw [hc_eq]
    have h4 : deriv (fun z => ep (ej.symm z)) (circleMap c j.2 t0) = vT := by
      rw [ht0c]
    rw [h1, h3, h4] at hderiv_zero
    exact hderiv_zero
  -- express the inner product via `BT * (wp / r) =: u0`
  let u0 : ℂ := BT * (wp / (r : ℂ))
  have hu0_eq : ((starRingEnd ℂ) vT * wp) / ((‖vT‖ * ‖wp‖ : ℝ) : ℂ) = u0 := by
    dsimp [u0, BT]
    rw [hnorm_wp]
    have hvn : ((‖vT‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (norm_pos_iff.mpr hvT_ne).ne'
    have hrn : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp [hvn, hrn]
    push_cast
    ring
  have hinner_formula : ⟪wp, vT * (wj * Complex.I)⟫_ℝ =
      ‖wp‖ * ‖vT‖ * ((wj * Complex.I).re * u0.re +
        (wj * Complex.I).im * u0.im) := by
    have h := inner_mul_outwardNormal (w := wp) (v := vT) (h := wj * Complex.I)
      hwp_ne hvT_ne
    dsimp only at h
    rw [hu0_eq] at h
    exact h
  have hdot : (wj * Complex.I).re * u0.re + (wj * Complex.I).im * u0.im = 0 := by
    have hinner_zero : ⟪wp, vT * (wj * Complex.I)⟫_ℝ = 0 := by
      have h := hderiv_inner
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    rw [hinner_formula] at hinner_zero
    have hwp_norm_pos : 0 < ‖wp‖ := norm_pos_iff.mpr hwp_ne
    have hvT_norm_pos : 0 < ‖vT‖ := norm_pos_iff.mpr hvT_ne
    have hscale_ne : ‖wp‖ * ‖vT‖ ≠ 0 := (mul_pos hwp_norm_pos hvT_norm_pos).ne'
    exact (mul_eq_zero.mp hinner_zero).resolve_left hscale_ne
  -- convert to the inner product with `wj * I`
  have hinner_wj : ⟪wj * Complex.I, u0⟫_ℝ = 0 := by
    rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [hdot]
  have hwj_scaled : wj = ((j.2 : ℝ) : ℂ) * (wj / (j.2 : ℂ)) := by
    field_simp [hj.ne']
  have hinner_a : ⟪(wj / (j.2 : ℂ)) * Complex.I, u0⟫_ℝ = 0 := by
    have hscale : wj * Complex.I = ((j.2 : ℝ) : ℂ) * ((wj / (j.2 : ℂ)) * Complex.I) := by
      calc wj * Complex.I = (((j.2 : ℝ) : ℂ) * (wj / (j.2 : ℂ))) * Complex.I := by
            exact congrArg (fun x : ℂ => x * Complex.I) hwj_scaled
        _ = ((j.2 : ℝ) : ℂ) * ((wj / (j.2 : ℂ)) * Complex.I) := by rw [mul_assoc]
    have h := hinner_wj
    rw [Complex.inner] at h ⊢
    have hconj : (starRingEnd ℂ) (wj * Complex.I) =
        ((j.2 : ℝ) : ℂ) * (starRingEnd ℂ) ((wj / (j.2 : ℂ)) * Complex.I) := by
      have hc := congrArg (starRingEnd ℂ) hscale
      simpa [map_mul] using hc
    have hfactor : u0 * (starRingEnd ℂ) (wj * Complex.I) =
        ((j.2 : ℝ) : ℂ) * (u0 * (starRingEnd ℂ) ((wj / (j.2 : ℂ)) * Complex.I)) := by
      rw [hconj]
      ring
    rw [hfactor] at h
    -- use the injectivity of multiplication by the nonzero real `j.2`
    have hh : ((u0 * (starRingEnd ℂ) ((wj / (j.2 : ℂ)) * Complex.I)).re) = 0 := by
      have hmul : (j.2 : ℝ) *
          ((u0 * (starRingEnd ℂ) ((wj / (j.2 : ℂ)) * Complex.I)).re) = 0 := by
        simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero] using h
      exact (mul_eq_zero.mp hmul).resolve_left hj.ne'
    exact hh
  -- unit vectors
  have hBT_norm : ‖BT‖ = 1 := by
    dsimp [BT]
    have hvT_norm_pos : 0 < ‖vT‖ := norm_pos_iff.mpr hvT_ne
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hvT_norm_pos]
    exact div_self hvT_norm_pos.ne'
  have hu0_norm : ‖u0‖ = 1 := by
    dsimp [u0]
    rw [norm_mul, hBT_norm, one_mul, norm_div, hnorm_wp, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    exact div_self hr.ne'
  have ha_norm : ‖wj / (j.2 : ℂ)‖ = 1 := by
    rw [norm_div, hnorm_wj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hj]
    exact div_self hj.ne'
  have hsign : u0 = wj / (j.2 : ℂ) ∨ u0 = - (wj / (j.2 : ℂ)) :=
    eq_or_eq_neg_of_unit_of_inner_mul_I_eq_zero ha_norm hu0_norm hinner_a
  -- finish by comparing the outward normals
  have hu_normals : u0 = BT * (wp / (r : ℂ)) := rfl
  have hnorms : chartDiskOutwardNormal j.1 q = chartDiskOutwardNormal p q ∨
      chartDiskOutwardNormal j.1 q = - chartDiskOutwardNormal p q := by
    rcases hsign with hpos | hneg
    · left
      calc
        chartDiskOutwardNormal j.1 q = Aj * (wj / (j.2 : ℂ)) := hu_j
        _ = Aj * u0 := by rw [hpos]
        _ = Aj * (BT * (wp / (r : ℂ))) := by rw [hu_normals]
        _ = BT * Aj * (wp / (r : ℂ)) := by ring
        _ = chartDiskOutwardNormal p q := hu_p.symm
    · right
      have ha_neg : wj / (j.2 : ℂ) = -u0 := by
        rw [hneg]
        ring
      calc
        chartDiskOutwardNormal j.1 q = Aj * (wj / (j.2 : ℂ)) := hu_j
        _ = Aj * (-u0) := by rw [ha_neg]
        _ = Aj * (-(BT * (wp / (r : ℂ)))) := by rw [hu_normals]
        _ = - (BT * Aj * (wp / (r : ℂ))) := by ring
        _ = - chartDiskOutwardNormal p q := by rw [hu_p]
  rcases hnorms with heq | hneg
  · exact hno.1 heq
  · exact hno.2 hneg

/-- The zero set of an analytic function of one real variable whose derivative is
nonzero at every zero is countable. -/
lemma countable_zero_set_of_analyticOn_of_deriv_ne_zero
    {U : Set ℝ} {F : ℝ → ℝ}
    (hF : AnalyticOnNhd ℝ F U)
    (hreg : ∀ t ∈ U, F t = 0 → deriv F t ≠ 0) :
    {t ∈ U | F t = 0}.Countable := by
  classical
  let Z : Set ℝ := {t ∈ U | F t = 0}
  have hdisc : IsDiscrete Z := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro t ht
    have htU : t ∈ U := ht.1
    have hFt : F t = 0 := ht.2
    have hderiv_ne : deriv F t ≠ 0 := hreg t htU hFt
    have hanalytic : AnalyticAt ℝ F t := hF t htU
    rcases hanalytic.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · exfalso
      have hev : F =ᶠ[𝓝 t] (fun _ : ℝ => (0 : ℝ)) := by
        filter_upwards [hzero] with z hz
        exact hz
      have hderiv0 : deriv F t = deriv (fun _ : ℝ => (0 : ℝ)) t := hev.deriv_eq
      have h0 : deriv F t = 0 := by simpa using hderiv0
      exact hderiv_ne h0
    · rw [eventually_nhdsWithin_iff] at hne
      rw [_root_.eventually_nhds_iff] at hne
      obtain ⟨W, hWsub, hWopen, htW⟩ := hne
      refine ⟨W, hWopen, ?_⟩
      ext y
      constructor
      · rintro ⟨hyW, hyZ⟩
        have hyEq : y = t := by
          by_contra hne_y
          exact (hWsub y hyW hne_y) hyZ.2
        rw [mem_singleton_iff]
        exact hyEq
      · intro hy
        rw [mem_singleton_iff] at hy
        subst hy
        exact ⟨htW, ht⟩
  exact (HereditarilyLindelofSpace.isLindelof Z).countable_of_isDiscrete hdisc

/-- The intersection of the frontiers of two non-tangent disks is countable. -/
lemma frontier_inter_countable_of_noTangent
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {j i : X × ℝ}
    (hj : 0 < j.2) (hi : 0 < i.2)
    (hclosedj : Metric.closedBall (extChartAt 𝓘(ℂ) j.1 j.1) j.2 ⊆
      (extChartAt 𝓘(ℂ) j.1).target)
    (hclosedi : Metric.closedBall (extChartAt 𝓘(ℂ) i.1 i.1) i.2 ⊆
      (extChartAt 𝓘(ℂ) i.1).target)
    (hno : ∀ q ∈ frontier (perronChartDisk j.1 j.2) ∩
        frontier (perronChartDisk i.1 i.2),
      chartDiskOutwardNormal j.1 q ≠ chartDiskOutwardNormal i.1 q ∧
        chartDiskOutwardNormal j.1 q ≠ - chartDiskOutwardNormal i.1 q) :
    (frontier (perronChartDisk j.1 j.2) ∩
      frontier (perronChartDisk i.1 i.2)).Countable := by
  classical
  let e_j := extChartAt 𝓘(ℂ) j.1
  let e_i := extChartAt 𝓘(ℂ) i.1
  let U : Set ℝ := diskTangencyDomain j i.1
  let F : ℝ → ℝ := fun t => diskTangencyFunction j i.1 t - i.2 ^ 2
  have hUopen : IsOpen U := diskTangencyDomain_open j i.1
  have hFana : AnalyticOnNhd ℝ F U := by
    dsimp [F]
    exact (diskTangencyFunction_analyticOn j i.1).sub analyticOnNhd_const
  have hFreg : ∀ t ∈ U, F t = 0 → deriv F t ≠ 0 := by
    intro t ht hzero
    have hzero2 : diskTangencyFunction j i.1 t = i.2 ^ 2 := by
      dsimp [F] at hzero
      linarith
    let q : X := e_j.symm (circleMap (e_j j.1) j.2 t)
    have hqsrcj : q ∈ e_j.source := e_j.symm.map_source ht.1
    have hqsrc_i : q ∈ e_i.source := ht.2
    have hcircle_eq : circleMap (e_j j.1) j.2 t = e_j q := by
      have hright : e_j (e_j.symm (circleMap (e_j j.1) j.2 t)) =
          circleMap (e_j j.1) j.2 t := e_j.right_inv ht.1
      exact hright.symm
    have hnormj : ‖e_j q - e_j j.1‖ = j.2 := by
      have h1 : ‖circleMap (e_j j.1) j.2 t - e_j j.1‖ = j.2 := by
        rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hj]
      rwa [hcircle_eq] at h1
    have hqnormi : ‖e_i q - e_i i.1‖ = i.2 := by
      have hval : ‖e_i q - e_i i.1‖ ^ 2 = i.2 ^ 2 := by
        have h := hzero2
        dsimp [diskTangencyFunction, q, e_i, e_j] at h
        exact h
      have hnn : 0 ≤ ‖e_i q - e_i i.1‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖e_i q - e_i i.1‖ - i.2)]
    have hqfrontj : q ∈ frontier (perronChartDisk j.1 j.2) := by
      have hqcl : q ∈ closure (perronChartDisk j.1 j.2) := by
        have hmem : e_j q ∈ Metric.closedBall (e_j j.1) j.2 := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact le_of_eq hnormj
        rw [closure_perronChartDisk_eq_image_closedBall (p := j.1) (r := j.2) hj hclosedj]
        exact ⟨e_j q, hmem, e_j.left_inv hqsrcj⟩
      have hqnot : q ∉ perronChartDisk j.1 j.2 := by
        intro hqD
        have hlt : ‖e_j q - e_j j.1‖ < j.2 := by
          have hb : e_j q ∈ Metric.ball (e_j j.1) j.2 := by
            simpa [e_j] using perronChartDisk_subset_ball (p := j.1) (R := j.2) hqD
          rw [Metric.mem_ball, dist_eq_norm] at hb
          exact hb
        linarith
      rw [(isOpen_perronChartDisk j.1 j.2).frontier_eq]
      exact ⟨hqcl, hqnot⟩
    have hqfronti : q ∈ frontier (perronChartDisk i.1 i.2) := by
      have hqcl : q ∈ closure (perronChartDisk i.1 i.2) := by
        have hmem : e_i q ∈ Metric.closedBall (e_i i.1) i.2 := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact le_of_eq hqnormi
        rw [closure_perronChartDisk_eq_image_closedBall (p := i.1) (r := i.2) hi hclosedi]
        exact ⟨e_i q, hmem, e_i.left_inv hqsrc_i⟩
      have hqnot : q ∉ perronChartDisk i.1 i.2 := by
        intro hqD
        have hlt : ‖e_i q - e_i i.1‖ < i.2 := by
          have hb : e_i q ∈ Metric.ball (e_i i.1) i.2 := by
            simpa [e_i] using perronChartDisk_subset_ball (p := i.1) (R := i.2) hqD
          rw [Metric.mem_ball, dist_eq_norm] at hb
          exact hb
        linarith
      rw [(isOpen_perronChartDisk i.1 i.2).frontier_eq]
      exact ⟨hqcl, hqnot⟩
    have hno_q := hno q ⟨hqfrontj, hqfronti⟩
    have hderiv_ne := diskTangencyFunction_deriv_ne_zero_of_noTangent
      (j := j) (p := i.1) (r := i.2) (q := q) (t0 := t)
      hj hi hclosedj hclosedi hqfrontj hqfronti hno_q ht hcircle_eq
    have hderivF : deriv F t = deriv (diskTangencyFunction j i.1) t := by
      dsimp [F]
      exact deriv_sub_const (i.2 ^ 2)
    rw [hderivF]
    exact hderiv_ne
  have hZcount : {t ∈ U | F t = 0}.Countable :=
    countable_zero_set_of_analyticOn_of_deriv_ne_zero hFana hFreg
  let m : ℝ → X := fun t => e_j.symm (circleMap (e_j j.1) j.2 t)
  refine (hZcount.image m).mono ?_
  rintro q ⟨hqj, hqi⟩
  have hqsrcj : q ∈ e_j.source := by
    have hqcl : q ∈ closure (perronChartDisk j.1 j.2) := frontier_subset_closure hqj
    rcases closure_chartDisk_subset_image_closedBall hj hclosedj hqcl with ⟨w, hw, hpw⟩
    have hwt : w ∈ e_j.target := hclosedj hw
    rw [← hpw]
    exact e_j.symm.map_source hwt
  have hqsrc_i : q ∈ e_i.source := by
    have hqcl : q ∈ closure (perronChartDisk i.1 i.2) := frontier_subset_closure hqi
    rcases closure_chartDisk_subset_image_closedBall hi hclosedi hqcl with ⟨w, hw, hpw⟩
    have hwt : w ∈ e_i.target := hclosedi hw
    rw [← hpw]
    exact e_i.symm.map_source hwt
  have hnormj : ‖e_j q - e_j j.1‖ = j.2 := by
    simpa [e_j] using
      norm_extChartAt_sub_eq_of_mem_frontier_perronChartDisk hj hclosedj hqj
  obtain ⟨t, ht⟩ := exists_circleMap_eq_of_norm_sub hj hnormj
  have hq_eq : e_j.symm (circleMap (e_j j.1) j.2 t) = q := by
    rw [ht]
    exact e_j.left_inv hqsrcj
  refine ⟨t, ?_, ?_⟩
  · constructor
    · constructor
      · change circleMap (e_j j.1) j.2 t ∈ e_j.target
        rw [ht]
        exact e_j.map_source hqsrcj
      · change e_j.symm (circleMap (e_j j.1) j.2 t) ∈ e_i.source
        rw [hq_eq]
        exact hqsrc_i
    · have hval : diskTangencyFunction j i.1 t = i.2 ^ 2 := by
        have hnormi : ‖e_i q - e_i i.1‖ = i.2 := by
          simpa [e_i] using
            norm_extChartAt_sub_eq_of_mem_frontier_perronChartDisk hi hclosedi hqi
        calc diskTangencyFunction j i.1 t =
              ‖e_i (e_j.symm (circleMap (e_j j.1) j.2 t)) - e_i i.1‖ ^ 2 := rfl
          _ = ‖e_i q - e_i i.1‖ ^ 2 := by rw [hq_eq]
          _ = i.2 ^ 2 := by rw [hnormi]
      dsimp [F]
      rw [hval]
      ring
  · dsimp [m]
    exact hq_eq

/-- For a proper tangency-free finite chart-disk family, the union of all pairwise
frontier intersections is countable. -/
lemma pairwiseFrontierIntersections_countable_of_noTangent
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {s : Finset (X × ℝ)} (hvalid : IsProperChartDiskFamily s)
    (hnotan : ChartDiskFamilyNoTangent s) :
    (pairwiseFrontierIntersections s).Countable := by
  classical
  let Q : (X × ℝ) → (X × ℝ) → Set X := fun j i =>
    if j = i then ∅ else
      frontier (perronChartDisk j.1 j.2) ∩ frontier (perronChartDisk i.1 i.2)
  have hQcount : ∀ j ∈ s, ∀ i ∈ s, (Q j i).Countable := by
    intro j hj i hi
    dsimp [Q]
    by_cases hji : j = i
    · simp [hji]
    · simp [hji]
      exact frontier_inter_countable_of_noTangent (hvalid j hj).1 (hvalid i hi).1
        (hvalid j hj).2 (hvalid i hi).2
        (fun q hq => hnotan j hj i hi hji q hq)
  have hUnion : (⋃ j ∈ (s : Set (X × ℝ)), ⋃ i ∈ (s : Set (X × ℝ)), Q j i).Countable := by
    refine Countable.biUnion (Finset.countable_toSet s) ?_
    intro j hj
    refine Countable.biUnion (Finset.countable_toSet s) ?_
    intro i hi
    exact hQcount j hj i hi
  refine hUnion.mono ?_
  intro q hq
  rcases hq with ⟨i, hi, j, hj, hij, hqij⟩
  refine Set.mem_iUnion₂.mpr ⟨j, hj, Set.mem_iUnion₂.mpr ⟨i, hi, ?_⟩⟩
  dsimp [Q]
  have hne : ¬ (j = i) := fun hji => hij hji.symm
  simp only [hne, ite_false]
  exact ⟨hqij.2, hqij.1⟩

/-- **Hole-filled core equality.**  For a proper, tangency-free finite union of canonical chart disks,
the hole-filled core is exactly the hole-filled connected component through any point of
the union. -/
theorem holeFilledCore_eq_holeFilledDomain_of_chartDiskFamily
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    [NoncompactSpace X]
    {s : Finset (X × ℝ)} {p₀ : X}
    (hvalid : IsProperChartDiskFamily s)
    (hnotan : ChartDiskFamilyNoTangent s)
    (hconn : IsPreconnected (chartDiskFamilySet s))
    (hp₀ : p₀ ∈ chartDiskFamilySet s)
    (hfin : (unboundedComplementaryComponents (chartDiskFamilySet s)).Finite) :
    holeFilledCore (chartDiskFamilySet s) = holeFilledDomain (chartDiskFamilySet s) p₀ :=
  holeFilledCore_eq_holeFilledDomain_of_pairwiseFrontier_countable
    hvalid hconn hp₀ hfin
    (pairwiseFrontierIntersections_countable_of_noTangent hvalid hnotan)


/-- Complement description matching `holeFilledCore = holeFilledDomain`. -/
theorem compl_holeFilledDomain_eq_iUnion_closure_of_chartDiskFamily
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    [NoncompactSpace X]
    {s : Finset (X × ℝ)} {p₀ : X}
    (hvalid : IsProperChartDiskFamily s)
    (hnotan : ChartDiskFamilyNoTangent s)
    (hconn : IsPreconnected (chartDiskFamilySet s))
    (hp₀ : p₀ ∈ chartDiskFamilySet s)
    (hfin : (unboundedComplementaryComponents (chartDiskFamilySet s)).Finite) :
    (holeFilledDomain (chartDiskFamilySet s) p₀)ᶜ =
      ⋃ C ∈ unboundedComplementaryComponents (chartDiskFamilySet s), closure C := by
  have h := holeFilledCore_eq_holeFilledDomain_of_chartDiskFamily
    hvalid hnotan hconn hp₀ hfin
  rw [← h]
  ext x
  simp [holeFilledCore]

end RiemannSurface

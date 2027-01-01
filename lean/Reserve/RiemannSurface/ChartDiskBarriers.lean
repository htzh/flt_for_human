/-
# Conditional chart-disk barrier witnesses
-/
module

public import Reserve.RiemannSurface.FrontierBarrier
public import Reserve.RiemannSurface.ExhaustionGreenWitness
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

set_option autoImplicit false

open scoped Topology Manifold ContDiff InnerProductSpace
open Filter Complex Metric Real Set

noncomputable section

namespace RiemannSurface

open RiemannSurface.DiskPoisson


/-- A local squared-norm comparison in a canonical chart ball produces an exterior-disk
barrier witness.  The hypothesis says that on `closure (perronChartDisk q δ) ∩ closure Ω`
the squared distance to the disk center dominates the first-order term with a quadratic
error `C ‖z‖²`, while the disk side condition `‖·‖ ≤ r` holds. -/
theorem exteriorDiskBarrierWitness_of_local_norm_sq
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {Ω : Set X} {q c : X} {r δ vnorm C : ℝ} {u : ℂ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hr : 0 < r) (hvn : 0 < vnorm) (hu : ‖u‖ = 1)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ ⊆
      (extChartAt 𝓘(ℂ) q).target)
    (hside : ∀ p ∈ closure (perronChartDisk q δ) ∩ closure Ω,
      ‖extChartAt 𝓘(ℂ) c p - extChartAt 𝓘(ℂ) c c‖ ≤ r)
    (hgeom : ∀ p ∈ closure (perronChartDisk q δ) ∩ closure Ω,
      ‖extChartAt 𝓘(ℂ) c p - extChartAt 𝓘(ℂ) c c‖ ^ 2 - r ^ 2 ≥
        2 * r * vnorm *
          ((extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q).re * u.re +
            (extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q).im * u.im) -
        C * ‖extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q‖ ^ 2) :
    ∃ δ' : ℝ, ExteriorDiskBarrierWitness Ω q δ' := by
  classical
  by_cases hCzero : C = 0
  · -- With `C = 0`, the geometry is immediate for any small radius.
    let δ' : ℝ := δ / 4
    let ρ : ℝ := δ
    have hδ'pos : 0 < δ' := by dsimp [δ']; linarith
    have hδρ : δ' < ρ / 2 := by dsimp [δ', ρ]; linarith
    have hδ'le : δ' ≤ δ := by dsimp [δ']; linarith
    have hρpos : 0 < ρ := by dsimp [ρ]; linarith
    let a : ℂ := (ρ : ℂ) * u
    have hnorm_a : ‖a‖ = ρ := by
      dsimp [a]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos, hu, mul_one]
    have hclosed' : Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ' ⊆
        (extChartAt 𝓘(ℂ) q).target :=
      (Metric.closedBall_subset_closedBall hδ'le).trans hclosed
    refine ⟨δ', ?_⟩
    refine ⟨a, ρ, hρpos, hnorm_a, hδ'pos, hδρ, hclosed', ?_⟩
    intro p hp
    have hpδ : p ∈ closure (perronChartDisk q δ) ∩ closure Ω :=
      ⟨closure_mono (perronChartDisk_mono hδ'le) hp.1, hp.2⟩
    have hsidep := hside p hpδ
    have hgeomp := hgeom p hpδ
    rw [hCzero, zero_mul, sub_zero] at hgeomp
    have hsqside : ‖extChartAt 𝓘(ℂ) c p - extChartAt 𝓘(ℂ) c c‖ ^ 2 ≤ r ^ 2 := by
      have hnonneg : 0 ≤ ‖extChartAt 𝓘(ℂ) c p - extChartAt 𝓘(ℂ) c c‖ := norm_nonneg _
      exact sq_le_sq' (by linarith [hnonneg, hr]) hsidep
    let z : ℂ := extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q
    have hS : z.re * u.re + z.im * u.im ≤ 0 := by
      have hpos : 0 < 2 * r * vnorm := by positivity
      have hlin : 2 * r * vnorm * (z.re * u.re + z.im * u.im) ≤ 0 := by
        have := hgeomp
        dsimp [z] at this
        linarith [hsqside, this]
      by_contra hnot
      have hposS : 0 < z.re * u.re + z.im * u.im := lt_of_not_ge hnot
      nlinarith
    have hinner_eq : ⟪z, a⟫_ℝ = ρ * (z.re * u.re + z.im * u.im) := by
      dsimp [a]
      simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hSρ : (2 * (z.re * u.re + z.im * u.im)) * ρ ≤ ‖z‖ ^ 2 := by
      have hs : ρ * (z.re * u.re + z.im * u.im) ≤ 0 := by
        have := mul_le_mul_of_nonneg_left hS hρpos.le
        simpa using this
      have hnorm_nonneg : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
      nlinarith
    have hsq : ‖z - a‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, a⟫_ℝ + ‖a‖ ^ 2 :=
      norm_sub_sq_real z a
    have hsquare : ρ ^ 2 ≤ ‖z - a‖ ^ 2 := by
      rw [hsq, hinner_eq, hnorm_a]
      nlinarith [hSρ]
    have hnorm_ge : ρ ≤ ‖z - a‖ := by
      have hnonneg : 0 ≤ ‖z - a‖ := norm_nonneg _
      nlinarith [hsquare, hρpos, hnonneg]
    simpa [z, a] using hnorm_ge
  · -- With `C > 0`, choose `ρ = r * vnorm / (2 * C)`.
    have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hCzero)
    let ρ : ℝ := r * vnorm / (2 * C)
    have hρpos : 0 < ρ := by
      dsimp [ρ]
      positivity
    let δ' : ℝ := min (δ / 2) (ρ / 4)
    have hδ'pos : 0 < δ' := lt_min (by linarith) (by linarith)
    have hδ'le : δ' ≤ δ := by
      dsimp [δ']
      exact (min_le_left _ _).trans (by linarith)
    have hδρ : δ' < ρ / 2 := by
      dsimp [δ']
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    let a : ℂ := (ρ : ℂ) * u
    have hnorm_a : ‖a‖ = ρ := by
      dsimp [a]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos, hu, mul_one]
    have hclosed' : Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ' ⊆
        (extChartAt 𝓘(ℂ) q).target :=
      (Metric.closedBall_subset_closedBall hδ'le).trans hclosed
    refine ⟨δ', ?_⟩
    refine ⟨a, ρ, hρpos, hnorm_a, hδ'pos, hδρ, hclosed', ?_⟩
    intro p hp
    have hpδ : p ∈ closure (perronChartDisk q δ) ∩ closure Ω :=
      ⟨closure_mono (perronChartDisk_mono hδ'le) hp.1, hp.2⟩
    have hsidep := hside p hpδ
    have hgeomp := hgeom p hpδ
    have hsqside : ‖extChartAt 𝓘(ℂ) c p - extChartAt 𝓘(ℂ) c c‖ ^ 2 ≤ r ^ 2 := by
      have hnonneg : 0 ≤ ‖extChartAt 𝓘(ℂ) c p - extChartAt 𝓘(ℂ) c c‖ := norm_nonneg _
      exact sq_le_sq' (by linarith [hnonneg, hr]) hsidep
    let z : ℂ := extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q
    have hlin_raw : 2 * r * vnorm * (z.re * u.re + z.im * u.im) ≤ C * ‖z‖ ^ 2 := by
      have := hgeomp
      dsimp [z] at this
      linarith [hsqside, this]
    have hCρ : C * ρ = r * vnorm / 2 := by
      dsimp [ρ]
      field_simp [hCpos.ne']
    have hSρ : (2 * (z.re * u.re + z.im * u.im)) * ρ ≤ ‖z‖ ^ 2 := by
      have h1 : (2 * r * vnorm * (z.re * u.re + z.im * u.im)) * ρ ≤
          (C * ‖z‖ ^ 2) * ρ := mul_le_mul_of_nonneg_right hlin_raw hρpos.le
      have h2 : (C * ‖z‖ ^ 2) * ρ = (r * vnorm / 2) * ‖z‖ ^ 2 := by
        calc
          (C * ‖z‖ ^ 2) * ρ = (C * ρ) * ‖z‖ ^ 2 := by ring
          _ = (r * vnorm / 2) * ‖z‖ ^ 2 := by rw [hCρ]
      have hrv : 0 < r * vnorm := mul_pos hr hvn
      have h3 : (r * vnorm) * ((2 * (z.re * u.re + z.im * u.im)) * ρ) ≤
          (r * vnorm / 2) * ‖z‖ ^ 2 := by
        have h1' : (r * vnorm) * ((2 * (z.re * u.re + z.im * u.im)) * ρ) =
            (2 * r * vnorm * (z.re * u.re + z.im * u.im)) * ρ := by ring
        rw [← h1', h2] at h1
        exact h1
      nlinarith [h3, hrv]
    have hinner_eq : ⟪z, a⟫_ℝ = ρ * (z.re * u.re + z.im * u.im) := by
      dsimp [a]
      simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hsq : ‖z - a‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, a⟫_ℝ + ‖a‖ ^ 2 :=
      norm_sub_sq_real z a
    have hsquare : ρ ^ 2 ≤ ‖z - a‖ ^ 2 := by
      rw [hsq, hinner_eq, hnorm_a]
      nlinarith [hSρ]
    have hnorm_ge : ρ ≤ ‖z - a‖ := by
      have hnonneg : 0 ≤ ‖z - a‖ := norm_nonneg _
      nlinarith [hsquare, hρpos, hnonneg]
    simpa [z, a] using hnorm_ge

/-- Conditional local barrier witness from a local squared-norm comparison. -/
theorem localBarrierWitness_of_local_norm_sq
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {Ω : Set X} {q c : X} {r δ vnorm C : ℝ} {u : ℂ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hr : 0 < r) (hvn : 0 < vnorm) (hu : ‖u‖ = 1)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ ⊆
      (extChartAt 𝓘(ℂ) q).target)
    (hside : ∀ p ∈ closure (perronChartDisk q δ) ∩ closure Ω,
      ‖extChartAt 𝓘(ℂ) c p - extChartAt 𝓘(ℂ) c c‖ ≤ r)
    (hgeom : ∀ p ∈ closure (perronChartDisk q δ) ∩ closure Ω,
      ‖extChartAt 𝓘(ℂ) c p - extChartAt 𝓘(ℂ) c c‖ ^ 2 - r ^ 2 ≥
        2 * r * vnorm *
          ((extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q).re * u.re +
            (extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q).im * u.im) -
        C * ‖extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q‖ ^ 2) :
    LocalBarrierWitness Ω q := by
  obtain ⟨δ', hw⟩ :=
    exteriorDiskBarrierWitness_of_local_norm_sq hδ hC hr hvn hu hclosed hside hgeom
  exact ⟨δ', Or.inl hw⟩


lemma taylor_bound_of_analyticAt
    {g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀) :
    ∃ δ > 0, ∃ L ≥ 0, ∀ z ∈ Metric.closedBall z₀ δ,
      ‖g z - g z₀ - deriv g z₀ * (z - z₀)‖ ≤ L * ‖z - z₀‖ ^ 2 := by
  classical
  have hg' : AnalyticAt ℂ (deriv g) z₀ := hg.deriv
  have hg'' : AnalyticAt ℂ (deriv (deriv g)) z₀ := hg'.deriv
  have hg'_diff : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (deriv g) z := by
    filter_upwards [hg'.eventually_analyticAt] with z hz
    exact hz.differentiableAt
  have hg''_diff : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (deriv (deriv g)) z := by
    filter_upwards [hg''.eventually_analyticAt] with z hz
    exact hz.differentiableAt
  have hg_diff : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ g z := by
    filter_upwards [hg.eventually_analyticAt] with z hz
    exact hz.differentiableAt
  obtain ⟨ε₁, hε₁, hε₁'⟩ := eventually_nhds_iff_ball.mp hg'_diff
  obtain ⟨ε₂, hε₂, hε₂'⟩ := eventually_nhds_iff_ball.mp hg''_diff
  obtain ⟨ε₃, hε₃, hε₃'⟩ := eventually_nhds_iff_ball.mp hg_diff
  let ε : ℝ := min (min ε₁ ε₂) ε₃
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) hε₃
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hδ_lt : δ < ε := half_lt_self hε
  have hballsub : Metric.closedBall z₀ δ ⊆ Metric.ball z₀ ε :=
    Metric.closedBall_subset_ball hδ_lt
  have hd1 : ∀ z ∈ Metric.closedBall z₀ δ, DifferentiableAt ℂ (deriv g) z := by
    intro z hz
    have hb : z ∈ Metric.ball z₀ ε := hballsub hz
    exact hε₁' z (Metric.ball_subset_ball
      (le_trans (min_le_left _ _) (min_le_left _ _)) hb)
  have hd2 : ∀ z ∈ Metric.closedBall z₀ δ, DifferentiableAt ℂ (deriv (deriv g)) z := by
    intro z hz
    have hb : z ∈ Metric.ball z₀ ε := hballsub hz
    exact hε₂' z (Metric.ball_subset_ball
      (le_trans (min_le_left _ _) (min_le_right _ _)) hb)
  have hdg : ∀ z ∈ Metric.closedBall z₀ δ, DifferentiableAt ℂ g z := by
    intro z hz
    have hb : z ∈ Metric.ball z₀ ε := hballsub hz
    exact hε₃' z (Metric.ball_subset_ball (min_le_right _ _) hb)
  have hdiff2 : DifferentiableOn ℂ (fun z => deriv (deriv g) z)
      (Metric.closedBall z₀ δ) :=
    fun z hz => (hd2 z hz).differentiableWithinAt
  have hcont2 : ContinuousOn (fun z => deriv (deriv g) z)
      (Metric.closedBall z₀ δ) := hdiff2.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_closedBall z₀ δ).exists_bound_of_continuousOn hcont2
  let L : ℝ := max C 0
  have hL : 0 ≤ L := le_max_right _ _
  have hLbound : ∀ z ∈ Metric.closedBall z₀ δ, ‖deriv (deriv g) z‖ ≤ L := by
    intro z hz
    exact le_trans (hC z hz) (le_max_left _ _)
  have hLip : ∀ z ∈ Metric.closedBall z₀ δ, ∀ w ∈ Metric.closedBall z₀ δ,
      ‖deriv g z - deriv g w‖ ≤ L * ‖z - w‖ := by
    intro z hz w hw
    exact Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv g) hd1 hLbound
      (convex_closedBall z₀ δ) hw hz
  refine ⟨δ, hδ, L, hL, ?_⟩
  intro z hz
  let h : ℂ := z - z₀
  have hhle : ‖h‖ ≤ δ := by
    have := Metric.mem_closedBall.mp hz
    rwa [dist_eq_norm] at this
  let s : Set ℂ := Metric.closedBall z₀ ‖h‖
  have hs_sub : s ⊆ Metric.closedBall z₀ δ :=
    Metric.closedBall_subset_closedBall hhle
  have hzs : z ∈ s := by
    rw [Metric.mem_closedBall, dist_eq_norm]
  have hz0s : z₀ ∈ s := Metric.mem_closedBall_self (norm_nonneg h)
  let F : ℂ → ℂ := fun w => g w - deriv g z₀ * w
  have hFderiv : ∀ w ∈ s, HasDerivWithinAt F (deriv g w - deriv g z₀) s w := by
    intro w hw
    have hgd : DifferentiableAt ℂ g w := hdg w (hs_sub hw)
    have hlin : HasDerivAt (fun w : ℂ => deriv g z₀ * w) (deriv g z₀) w := by
      have := (hasDerivAt_id w).const_mul (deriv g z₀)
      simpa using this
    exact (hgd.hasDerivAt.sub hlin).hasDerivWithinAt
  have hFbound : ∀ w ∈ s, ‖deriv g w - deriv g z₀‖ ≤ L * ‖h‖ := by
    intro w hw
    have hwδ : w ∈ Metric.closedBall z₀ δ := hs_sub hw
    have h1 := hLip w hwδ z₀ (Metric.mem_closedBall_self hδ.le)
    have hwdist : ‖w - z₀‖ ≤ ‖h‖ := by
      have := Metric.mem_closedBall.mp hw
      rwa [dist_eq_norm] at this
    calc
      ‖deriv g w - deriv g z₀‖ ≤ L * ‖w - z₀‖ := h1
      _ ≤ L * ‖h‖ := mul_le_mul_of_nonneg_left hwdist hL
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hFderiv hFbound
    (convex_closedBall z₀ ‖h‖) hz0s hzs
  have hFeq : F z - F z₀ = g z - g z₀ - deriv g z₀ * (z - z₀) := by
    dsimp [F, h]
    ring
  rw [hFeq] at hmvt
  have hmvt' : ‖g z - g z₀ - deriv g z₀ * (z - z₀)‖ ≤ L * ‖h‖ * ‖h‖ := by
    simpa [h] using hmvt
  calc
    ‖g z - g z₀ - deriv g z₀ * (z - z₀)‖ ≤ L * ‖h‖ * ‖h‖ := hmvt'
    _ = L * ‖z - z₀‖ ^ 2 := by dsimp [h]; ring

lemma deriv_chart_transition_ne_zero
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {p q : X} (hpq : q ∈ (extChartAt 𝓘(ℂ) p).source) :
    deriv (fun z => extChartAt 𝓘(ℂ) p ((extChartAt 𝓘(ℂ) q).symm z))
      (extChartAt 𝓘(ℂ) q q) ≠ 0 := by
  classical
  set e := extChartAt 𝓘(ℂ) p with he
  set eq := extChartAt 𝓘(ℂ) q with heq
  set z0 := eq q with hz0
  set g : ℂ → ℂ := fun z => e (eq.symm z) with hgdef
  set h : ℂ → ℂ := fun w => eq (e.symm w) with hhdef
  have hmem_q : q ∈ eq.source := mem_extChartAt_source q
  have hz0T : z0 ∈ eq.target := mem_extChartAt_target q
  have hz0_src : eq.symm z0 = q := eq.left_inv hmem_q
  have hgdiff : DifferentiableAt ℂ g z0 :=
    differentiableAt_extChartAt_comp_symm p q hz0T (by rw [hz0_src]; exact hpq)
  have hgz0 : g z0 = e q := by
    dsimp [g, z0]
    rw [eq.left_inv hmem_q]
  have hgz0T : g z0 ∈ e.target := by
    rw [hgz0]
    exact e.map_source hpq
  have hgz0src : e.symm (g z0) ∈ eq.source := by
    rw [hgz0, e.left_inv hpq]
    exact hmem_q
  have hhdiff : DifferentiableAt ℂ h (g z0) :=
    differentiableAt_extChartAt_comp_symm q p hgz0T hgz0src
  have heqev : (fun z => h (g z)) =ᶠ[𝓝 z0] id := by
    have hT : eq.target ∈ 𝓝 z0 :=
      (isOpen_extChartAt_target q).mem_nhds hz0T
    have hS : eq.symm ⁻¹' e.source ∈ 𝓝 z0 := by
      have hcont : ContinuousAt (eq.symm) (eq q) := continuousAt_extChartAt_symm q
      have hmem : e.source ∈ 𝓝 (eq.symm (eq q)) := by
        rw [eq.left_inv hmem_q]
        exact (isOpen_extChartAt_source p).mem_nhds hpq
      exact hcont.preimage_mem_nhds hmem
    filter_upwards [hT, hS] with z hzT hzS
    calc h (g z) = eq (e.symm (e (eq.symm z))) := rfl
      _ = eq (eq.symm z) := by rw [e.left_inv hzS]
      _ = z := eq.right_inv hzT
  have hcomp : HasDerivAt (fun z => h (g z))
      (deriv h (g z0) * deriv g z0) z0 := by
    have hc := hhdiff.hasDerivAt.comp z0 hgdiff.hasDerivAt
    simpa [Function.comp_def] using hc
  have hid : HasDerivAt (fun z : ℂ => z) 1 z0 := hasDerivAt_id z0
  have hcomp1 : HasDerivAt (fun z => h (g z)) 1 z0 :=
    hid.congr_of_eventuallyEq heqev
  have huniq : deriv h (g z0) * deriv g z0 = 1 := hcomp.unique hcomp1
  intro hv
  rw [hv, mul_zero] at huniq
  norm_num at huniq

/-- The derivative of a complex-analytic function is Lipschitz near the base point. -/
lemma deriv_lipschitz_of_analyticAt
    {g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀) :
    ∃ δ > 0, ∃ Ld ≥ 0, ∀ z ∈ Metric.closedBall z₀ δ,
      ‖deriv g z - deriv g z₀‖ ≤ Ld * ‖z - z₀‖ := by
  obtain ⟨δ, hδ, L, hL, hT⟩ := taylor_bound_of_analyticAt hg.deriv
  let B : ℝ := ‖deriv (deriv g) z₀‖ + L * δ
  have hB : 0 ≤ B := by
    have : 0 ≤ L * δ := mul_nonneg hL hδ.le
    have := norm_nonneg (deriv (deriv g) z₀)
    linarith
  refine ⟨δ, hδ, B, hB, ?_⟩
  intro z hz
  have hzδ : ‖z - z₀‖ ≤ δ := by
    have := Metric.mem_closedBall.mp hz
    rwa [dist_eq_norm] at this
  have h := hT z hz
  have htriangle : ‖deriv g z - deriv g z₀‖ ≤
      ‖deriv (deriv g) z₀‖ * ‖z - z₀‖ + L * ‖z - z₀‖ ^ 2 := by
    calc
      ‖deriv g z - deriv g z₀‖ =
          ‖(deriv g z - deriv g z₀ - deriv (deriv g) z₀ * (z - z₀)) +
            deriv (deriv g) z₀ * (z - z₀)‖ := by ring_nf
      _ ≤ ‖deriv g z - deriv g z₀ - deriv (deriv g) z₀ * (z - z₀)‖ +
            ‖deriv (deriv g) z₀ * (z - z₀)‖ := norm_add_le _ _
      _ ≤ L * ‖z - z₀‖ ^ 2 + ‖deriv (deriv g) z₀‖ * ‖z - z₀‖ := by
        rw [norm_mul]
        linarith
      _ = ‖deriv (deriv g) z₀‖ * ‖z - z₀‖ + L * ‖z - z₀‖ ^ 2 := by ring
  have hmul : L * ‖z - z₀‖ ^ 2 ≤ (L * δ) * ‖z - z₀‖ := by
    have h1 : ‖z - z₀‖ * ‖z - z₀‖ ≤ δ * ‖z - z₀‖ :=
      mul_le_mul_of_nonneg_right hzδ (norm_nonneg _)
    calc
      L * ‖z - z₀‖ ^ 2 = L * (‖z - z₀‖ * ‖z - z₀‖) := by ring
      _ ≤ L * (δ * ‖z - z₀‖) := mul_le_mul_of_nonneg_left h1 hL
      _ = (L * δ) * ‖z - z₀‖ := by ring
  calc
    ‖deriv g z - deriv g z₀‖
        ≤ ‖deriv (deriv g) z₀‖ * ‖z - z₀‖ + L * ‖z - z₀‖ ^ 2 := htriangle
    _ ≤ ‖deriv (deriv g) z₀‖ * ‖z - z₀‖ + (L * δ) * ‖z - z₀‖ := by linarith
    _ = B * ‖z - z₀‖ := by dsimp [B]; ring

/-- The outward unit normal to a canonical chart disk at a boundary point `q`, expressed
in the canonical chart at `q` via the chart transition. -/
noncomputable def chartDiskOutwardNormal
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (p q : X) : ℂ :=
  let e0 := extChartAt 𝓘(ℂ) p
  let eq := extChartAt 𝓘(ℂ) q
  let g : ℂ → ℂ := fun z => e0 (eq.symm z)
  let v : ℂ := deriv g (eq q)
  let w0 : ℂ := e0 q - e0 p
  ((starRingEnd ℂ) v * w0) / ((‖v‖ * ‖w0‖ : ℝ) : ℂ)

theorem local_norm_sq_abs_of_chart_transition
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {p₀ q : X} {r : ℝ} (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hqfront : q ∈ frontier (perronChartDisk p₀ r)) :
    ∃ δ > 0, ∃ vnorm > 0, ∃ C ≥ 0, ∃ Ld ≥ 0,
      ‖chartDiskOutwardNormal p₀ q‖ = 1 ∧
      vnorm = ‖deriv (fun w => extChartAt 𝓘(ℂ) p₀ ((extChartAt 𝓘(ℂ) q).symm w))
        (extChartAt 𝓘(ℂ) q q)‖ ∧
      Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ ⊆
        (extChartAt 𝓘(ℂ) q).target ∧
      (∀ z ∈ Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ,
        ‖deriv (fun w => extChartAt 𝓘(ℂ) p₀ ((extChartAt 𝓘(ℂ) q).symm w)) z -
            deriv (fun w => extChartAt 𝓘(ℂ) p₀ ((extChartAt 𝓘(ℂ) q).symm w))
              (extChartAt 𝓘(ℂ) q q)‖ ≤ Ld * ‖z - extChartAt 𝓘(ℂ) q q‖) ∧
      ∀ p ∈ closure (perronChartDisk q δ),
        |‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ ^ 2 - r ^ 2 -
          2 * r * vnorm *
            ((extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q).re *
                (chartDiskOutwardNormal p₀ q).re +
             (extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q).im *
                (chartDiskOutwardNormal p₀ q).im)| ≤
          C * ‖extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q‖ ^ 2 := by
  classical
  set e0 := extChartAt 𝓘(ℂ) p₀ with he0
  set eq := extChartAt 𝓘(ℂ) q with heq
  set z0 := eq q with hz0
  set c0 := e0 p₀ with hc0
  set g : ℂ → ℂ := fun z => e0 (eq.symm z) with hgdef
  set v : ℂ := deriv g z0 with hvdef
  set vnorm : ℝ := ‖v‖ with hvnorm
  have hqcl : q ∈ closure (perronChartDisk p₀ r) := frontier_subset_closure hqfront
  have hq_src : q ∈ e0.source := by
    rcases closure_chartDisk_subset_image_closedBall hr hclosed hqcl with ⟨w, hw, hpw⟩
    have hwT : w ∈ e0.target := hclosed hw
    rw [← hpw]
    exact e0.map_target hwT
  have hmem_q : q ∈ eq.source := mem_extChartAt_source q
  have hz0T : z0 ∈ eq.target := mem_extChartAt_target q
  have hz0_src : eq.symm z0 = q := eq.left_inv hmem_q
  obtain ⟨R, hRpos, hclosedR, hRsub⟩ :=
    exists_perronRadius_disk_subset q e0.source (isOpen_extChartAt_source p₀) hq_src
  have hdiffg : DifferentiableOn ℂ g (Metric.ball z0 R) := by
    intro z hz
    have hzt : z ∈ eq.target := hclosedR (Metric.ball_subset_closedBall hz)
    have hzsrc : eq.symm z ∈ e0.source :=
      hRsub (extChartAt_symm_mem_perronChartDisk hclosedR hz)
    exact (differentiableAt_extChartAt_comp_symm p₀ q hzt hzsrc).differentiableWithinAt
  have hgana : AnalyticAt ℂ g z0 :=
    hdiffg.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hRpos))
  obtain ⟨δT, hδT, L, hL, hTaylor⟩ := taylor_bound_of_analyticAt hgana
  obtain ⟨δD, hδD, Ld0, hLd0, hderivLip0⟩ := deriv_lipschitz_of_analyticAt hgana
  let δ : ℝ := min (R / 2) (min δT δD)
  have hδ : 0 < δ := lt_min (half_pos hRpos) (lt_min hδT hδD)
  have hδR : δ ≤ R := le_trans (min_le_left _ _) (half_le_self hRpos.le)
  have hδTle : δ ≤ δT := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδDle : δ ≤ δD := le_trans (min_le_right _ _) (min_le_right _ _)
  have hδRlt : δ < R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hRpos)
  let Ld : ℝ := Ld0
  have hLd : 0 ≤ Ld := hLd0
  have hderivLip : ∀ z ∈ Metric.closedBall z0 δ,
      ‖deriv g z - deriv g z0‖ ≤ Ld * ‖z - z0‖ := by
    intro z hz
    have hzD : z ∈ Metric.closedBall z0 δD :=
      Metric.closedBall_subset_closedBall hδDle hz
    exact hderivLip0 z hzD
  have hclosedδ : Metric.closedBall z0 δ ⊆ eq.target :=
    (Metric.closedBall_subset_closedBall hδR).trans hclosedR
  have hgz0 : g z0 = e0 q := by
    dsimp [g, z0]
    rw [eq.left_inv hmem_q]
  have hw0norm : ‖g z0 - c0‖ = r := by
    rw [hgz0]
    exact norm_extChartAt_sub_eq_of_mem_frontier_perronChartDisk hr hclosed hqfront
  have hw0ne : g z0 - c0 ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hw0norm
    linarith
  have hvne : v ≠ 0 := by
    have h := deriv_chart_transition_ne_zero (p := p₀) (q := q) hq_src
    simpa [v, g, z0, he0, heq] using h
  have hvpos : 0 < vnorm := by
    dsimp [vnorm]
    exact norm_pos_iff.mpr hvne
  let q0 : ℂ := (starRingEnd ℂ) v * (g z0 - c0)
  let u : ℂ := q0 / ((vnorm * r : ℝ) : ℂ)
  have hw0norm' : ‖e0 q - e0 p₀‖ = r := by
    have h := hw0norm
    dsimp [c0] at h
    rwa [hgz0] at h
  have hu_normal : chartDiskOutwardNormal p₀ q = u := by
    simp only [chartDiskOutwardNormal, u, q0, v, g, z0, vnorm, he0, heq]
    rw [eq.left_inv hmem_q, hw0norm']
  have hprodpos : 0 < vnorm * r := mul_pos hvpos hr
  have hq0norm : ‖q0‖ = vnorm * r := by
    dsimp [q0, vnorm]
    rw [norm_mul, Complex.norm_conj, hw0norm]
  have hunorm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, hq0norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hprodpos]
    field_simp [hprodpos.ne']
  have hinner_main : ∀ h : ℂ,
      ⟪g z0 - c0, v * h⟫_ℝ = r * vnorm * (h.re * u.re + h.im * u.im) := by
    intro h
    dsimp [u]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.div_ofReal, Complex.sub_re, Complex.sub_im]
    field_simp [hprodpos.ne']
    dsimp [q0]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im]
    ring
  let C : ℝ := 2 * r * L + (vnorm + L * δ) ^ 2
  have hC : 0 ≤ C := by
    have h1 : 0 ≤ L * δ := mul_nonneg hL hδ.le
    have h2 : 0 ≤ vnorm + L * δ := by linarith
    dsimp [C]
    positivity
  refine ⟨δ, hδ, vnorm, hvpos, C, hC, Ld, hLd, ?_, ?_, hclosedδ, ?_, ?_⟩
  · rw [hu_normal]
    exact hunorm
  · dsimp [vnorm, v, g, z0, he0, heq]
  · intro z hz
    simpa [v, g, z0, he0, heq] using hderivLip z hz
  rw [hu_normal]
  intro p hpcl
  set z := eq p with hzdef
  set h : ℂ := z - z0 with hhdef
  have hhle : ‖h‖ ≤ δ := by
    have h := norm_extChartAt_sub_le_of_mem_closure_perronChartDisk hδ hclosedδ hpcl
    simpa [h, z, z0, eq, hhdef] using h
  have hzmem : z ∈ Metric.closedBall z0 δ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hhle
  have hp_src : p ∈ eq.source := by
    rcases closure_chartDisk_subset_image_closedBall hδ hclosedδ hpcl with ⟨w, hw, hpw⟩
    have hwT : w ∈ eq.target := hclosedδ hw
    rw [← hpw]
    exact eq.map_target hwT
  have hp_symm : eq.symm z = p := by
    dsimp [z]
    exact eq.left_inv hp_src
  have hgz : g z = e0 p := by
    dsimp [g, z]
    rw [hp_symm]
  set Δ : ℂ := g z - g z0 - v * h with hΔdef
  have hΔ : ‖Δ‖ ≤ L * ‖h‖ ^ 2 :=
    hTaylor z (Metric.closedBall_subset_closedBall hδTle hzmem)
  let X : ℂ := v * h + Δ
  have hdecomp : g z - c0 = (g z0 - c0) + X := by
    dsimp [X, Δ, v, g, z0, h, z, c0, e0, eq]
    ring
  have hnormdecomp : ‖g z - c0‖ ^ 2 =
      r ^ 2 + 2 * ⟪g z0 - c0, X⟫_ℝ + ‖X‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real, hw0norm]
  have hXinner : ⟪g z0 - c0, X⟫_ℝ =
      r * vnorm * (h.re * u.re + h.im * u.im) + ⟪g z0 - c0, Δ⟫_ℝ := by
    rw [show X = v * h + Δ by rfl, inner_add_right, hinner_main h]
  have hΔle : ‖Δ‖ ≤ L * δ * ‖h‖ := by
    have hsq : L * ‖h‖ ^ 2 ≤ L * δ * ‖h‖ := by
      have h1 : ‖h‖ * ‖h‖ ≤ δ * ‖h‖ := mul_le_mul_of_nonneg_right hhle (norm_nonneg h)
      calc
        L * ‖h‖ ^ 2 = L * (‖h‖ * ‖h‖) := by ring
        _ ≤ L * (δ * ‖h‖) := mul_le_mul_of_nonneg_left h1 hL
        _ = L * δ * ‖h‖ := by ring
    exact le_trans hΔ hsq
  have hXle : ‖X‖ ≤ (vnorm + L * δ) * ‖h‖ := by
    dsimp [X]
    have h1 : ‖v * h‖ = vnorm * ‖h‖ := by
      rw [norm_mul]
    calc
      ‖v * h + Δ‖ ≤ ‖v * h‖ + ‖Δ‖ := norm_add_le _ _
      _ = vnorm * ‖h‖ + ‖Δ‖ := by rw [h1]
      _ ≤ vnorm * ‖h‖ + L * δ * ‖h‖ := by linarith
      _ = (vnorm + L * δ) * ‖h‖ := by ring
  have hXsq : ‖X‖ ^ 2 ≤ (vnorm + L * δ) ^ 2 * ‖h‖ ^ 2 := by
    have hXnon : 0 ≤ ‖X‖ := norm_nonneg X
    have hKnon : 0 ≤ vnorm + L * δ := by
      have : 0 ≤ L * δ := mul_nonneg hL hδ.le
      linarith
    have hmulnon : 0 ≤ (vnorm + L * δ) * ‖h‖ := mul_nonneg hKnon (norm_nonneg h)
    have hsq : ‖X‖ ^ 2 ≤ ((vnorm + L * δ) * ‖h‖) ^ 2 :=
      pow_le_pow_left₀ hXnon hXle 2
    calc
      ‖X‖ ^ 2 ≤ ((vnorm + L * δ) * ‖h‖) ^ 2 := hsq
      _ = (vnorm + L * δ) ^ 2 * ‖h‖ ^ 2 := by ring
  have hinnerΔ : |⟪g z0 - c0, Δ⟫_ℝ| ≤ r * ‖Δ‖ := by
    have := abs_real_inner_le_norm (g z0 - c0) Δ
    simpa [hw0norm] using this
  have hE : |2 * ⟪g z0 - c0, Δ⟫_ℝ + ‖X‖ ^ 2| ≤ C * ‖h‖ ^ 2 := by
    have h1 : |2 * ⟪g z0 - c0, Δ⟫_ℝ| ≤ 2 * (r * L) * ‖h‖ ^ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hA : |⟪g z0 - c0, Δ⟫_ℝ| ≤ r * (L * ‖h‖ ^ 2) :=
        le_trans hinnerΔ (mul_le_mul_of_nonneg_left hΔ hr.le)
      calc
        2 * |⟪g z0 - c0, Δ⟫_ℝ| ≤ 2 * (r * (L * ‖h‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hA (by norm_num)
        _ = 2 * (r * L) * ‖h‖ ^ 2 := by ring
    have hXsqabs : |‖X‖ ^ 2| = ‖X‖ ^ 2 := abs_of_nonneg (sq_nonneg ‖X‖)
    calc
      |2 * ⟪g z0 - c0, Δ⟫_ℝ + ‖X‖ ^ 2|
          ≤ |2 * ⟪g z0 - c0, Δ⟫_ℝ| + |‖X‖ ^ 2| := abs_add_le _ _
      _ = |2 * ⟪g z0 - c0, Δ⟫_ℝ| + ‖X‖ ^ 2 := by rw [hXsqabs]
      _ ≤ 2 * (r * L) * ‖h‖ ^ 2 + (vnorm + L * δ) ^ 2 * ‖h‖ ^ 2 := by
        linarith [h1, hXsq]
      _ = C * ‖h‖ ^ 2 := by dsimp [C]; ring
  have hreal : ‖g z - c0‖ ^ 2 - r ^ 2 =
      2 * r * vnorm * (h.re * u.re + h.im * u.im) +
        (2 * ⟪g z0 - c0, Δ⟫_ℝ + ‖X‖ ^ 2) := by
    rw [hnormdecomp, hXinner]
    ring
  have hLHS : ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ ^ 2 - r ^ 2 =
      ‖g z - c0‖ ^ 2 - r ^ 2 := by
    rw [← he0, ← hc0, ← hgz]
  rw [hLHS, hreal]
  have hsub : 2 * r * vnorm * (h.re * u.re + h.im * u.im) +
      (2 * ⟪g z0 - c0, Δ⟫_ℝ + ‖X‖ ^ 2) -
      2 * r * vnorm * (h.re * u.re + h.im * u.im) =
      2 * ⟪g z0 - c0, Δ⟫_ℝ + ‖X‖ ^ 2 := by ring
  rw [hsub]
  have hq_eq : extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q = h := by
    dsimp [h, z, z0, eq]
  simpa [hq_eq] using hE

/-- The lower-bound form of the local squared-norm comparison in a canonical chart ball. -/
theorem local_norm_sq_of_chart_transition
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {p₀ q : X} {r : ℝ} (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hqfront : q ∈ frontier (perronChartDisk p₀ r)) :
    ∃ δ > 0, ∃ vnorm > 0, ∃ C ≥ 0,
      ‖chartDiskOutwardNormal p₀ q‖ = 1 ∧
      Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ ⊆
        (extChartAt 𝓘(ℂ) q).target ∧
      ∀ p ∈ closure (perronChartDisk q δ),
        ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ ^ 2 - r ^ 2 ≥
          2 * r * vnorm *
            ((extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q).re *
                (chartDiskOutwardNormal p₀ q).re +
             (extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q).im *
                (chartDiskOutwardNormal p₀ q).im) -
          C * ‖extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q‖ ^ 2 := by
  obtain ⟨δ, hδ, vnorm, hvn, C, hC, _Ld, _hLd, hu, _hvn_eq, hclosedδ, _hderiv, habs⟩ :=
    local_norm_sq_abs_of_chart_transition hr hclosed hqfront
  refine ⟨δ, hδ, vnorm, hvn, C, hC, hu, hclosedδ, ?_⟩
  intro p hp
  have h := (abs_le.mp (habs p hp)).1
  linarith

/-- The upper-bound form of the local squared-norm comparison in a canonical chart ball. -/
theorem local_norm_sq_upper_of_chart_transition
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {p₀ q : X} {r : ℝ} (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hqfront : q ∈ frontier (perronChartDisk p₀ r)) :
    ∃ δ > 0, ∃ vnorm > 0, ∃ C ≥ 0,
      ‖chartDiskOutwardNormal p₀ q‖ = 1 ∧
      Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ ⊆
        (extChartAt 𝓘(ℂ) q).target ∧
      ∀ p ∈ closure (perronChartDisk q δ),
        ‖extChartAt 𝓘(ℂ) p₀ p - extChartAt 𝓘(ℂ) p₀ p₀‖ ^ 2 - r ^ 2 ≤
          2 * r * vnorm *
            ((extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q).re *
                (chartDiskOutwardNormal p₀ q).re +
             (extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q).im *
                (chartDiskOutwardNormal p₀ q).im) +
          C * ‖extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q‖ ^ 2 := by
  obtain ⟨δ, hδ, vnorm, hvn, C, hC, _Ld, _hLd, hu, _hvn_eq, hclosedδ, _hderiv, habs⟩ :=
    local_norm_sq_abs_of_chart_transition hr hclosed hqfront
  refine ⟨δ, hδ, vnorm, hvn, C, hC, hu, hclosedδ, ?_⟩
  intro p hp
  have h := (abs_le.mp (habs p hp)).2
  linarith



/-- In `ℝ² ≅ ℂ`, a unit vector orthogonal to a unit vector `v` is `± i * v`. -/
lemma eq_or_eq_neg_I_mul_of_norm_eq_one_of_inner_eq_zero
    {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hinner : ⟪v, u⟫_ℝ = 0) :
    u = Complex.I * v ∨ u = -(Complex.I * v) := by
  let w : ℂ := u * (starRingEnd ℂ) v
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_mul, hu, Complex.norm_conj, hv, mul_one]
  have hw_re : w.re = 0 := by
    dsimp [w]
    simpa [Complex.inner] using hinner
  have hns : Complex.normSq w = 1 := by
    rw [Complex.normSq_eq_norm_sq, hw_norm, one_pow]
  have hw_im_sq : w.im ^ 2 = 1 := by
    rw [Complex.normSq_apply, hw_re] at hns
    nlinarith
  have hvv : (starRingEnd ℂ) v * v = 1 := by
    have hnsv : Complex.normSq v = 1 := by
      rw [Complex.normSq_eq_norm_sq, hv, one_pow]
    have h := Complex.mul_conj v
    rw [hnsv, Complex.ofReal_one] at h
    rw [mul_comm]
    exact h
  have hu_eq : w * v = u := by
    dsimp [w]
    rw [mul_assoc, hvv, mul_one]
  have hw_im : w.im = 1 ∨ w.im = -1 := by
    have := sq_eq_one_iff.mp hw_im_sq
    exact this
  rcases hw_im with h1 | h1
  · left
    have hwI : w = Complex.I := Complex.ext (by simp [hw_re]) (by simp [h1])
    rw [← hu_eq, hwI]
  · right
    have hwI : w = -Complex.I := Complex.ext (by simp [hw_re]) (by simp [h1])
    rw [← hu_eq, hwI]
    ring

/-- The `S¹` min-max dichotomy for a finite nonempty family of unit vectors: either two
vectors are antipodal, or they lie in a common open half-plane, or they avoid every open
half-plane with a uniform negative margin. -/
lemma sphere_dichotomy
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    (∃ i j, u i = - u j) ∨
    (∃ v : ℂ, ‖v‖ = 1 ∧ ∀ i, 0 < ⟪u i, v⟫_ℝ) ∨
    (∃ η > 0, ∀ v : ℂ, ‖v‖ = 1 → ∃ i, ⟪u i, v⟫_ℝ ≤ -η) := by
  classical
  by_cases hanti : ∃ i j, u i = - u j
  · exact Or.inl hanti
  · push Not at hanti
    by_cases hcommon : ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ i, 0 < ⟪u i, v⟫_ℝ
    · exact Or.inr (Or.inl hcommon)
    · right; right
      push Not at hcommon
      -- Show uniform negative bound by contradiction.
      by_contra hnoη
      push Not at hnoη
      -- sequence of near-orthogonal unit vectors
      have hv_exists : ∀ n : ℕ, ∃ v : ℂ, ‖v‖ = 1 ∧
          ∀ i, -(1 / ((n : ℝ) + 1)) < ⟪u i, v⟫_ℝ := by
        intro n
        have hηpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        obtain ⟨v, hvnorm, hvpos⟩ := hnoη (1 / ((n : ℝ) + 1)) hηpos
        refine ⟨v, hvnorm, ?_⟩
        intro i
        have := hvpos i
        linarith
      choose v hvnorm hvpos using hv_exists
      obtain ⟨a, ha_sphere, φ, hφmono, hφtend⟩ :=
        (isCompact_sphere (0 : ℂ) 1).tendsto_subseq
          (x := v) (fun n => by rw [Metric.mem_sphere, dist_zero_right]; exact hvnorm n)
      have hanorm : ‖a‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using ha_sphere
      have hinner_ge : ∀ i, 0 ≤ ⟪u i, a⟫_ℝ := by
        intro i
        have hcont : Tendsto (fun n => ⟪u i, v (φ n)⟫_ℝ) atTop
            (nhds ⟪u i, a⟫_ℝ) := by
          have hc : Continuous (fun z : ℂ => ⟪u i, z⟫_ℝ) :=
            continuous_const.inner continuous_id
          exact (hc.tendsto a).comp hφtend
        have hlow : Tendsto (fun n => -(1 / (((φ n : ℕ) : ℝ) + 1))) atTop (nhds (0 : ℝ)) := by
          have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds (0 : ℝ)) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have h2 : Tendsto (fun n => 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
            h1.comp hφmono.tendsto_atTop
          simpa using h2.neg
        have hev : (fun n => -(1 / (((φ n : ℕ) : ℝ) + 1))) ≤ᶠ[atTop]
            (fun n => ⟪u i, v (φ n)⟫_ℝ) :=
          Filter.Eventually.of_forall fun n => le_of_lt (hvpos (φ n) i)
        have hle := le_of_tendsto_of_tendsto hlow hcont hev
        linarith
      -- some inner product is zero
      have hzero_exists : ∃ i, ⟪u i, a⟫_ℝ = 0 := by
        by_contra hnone
        push Not at hnone
        have hallpos : ∀ i, 0 < ⟪u i, a⟫_ℝ := by
          intro i
          have hge := hinner_ge i
          have hne := hnone i
          exact lt_of_le_of_ne hge (Ne.symm hne)
        obtain ⟨i, hile⟩ := hcommon a hanorm
        have := hallpos i
        linarith
      obtain ⟨i0, hi0zero⟩ := hzero_exists
      -- all zero-normal indices have the same normal
      have hzero_same : ∀ i, ⟪u i, a⟫_ℝ = 0 → u i = u i0 := by
        intro i hi
        have hi_cases := eq_or_eq_neg_I_mul_of_norm_eq_one_of_inner_eq_zero
          (u := u i) (v := a) (hu i) hanorm (by simpa [real_inner_comm] using hi)
        have hi0_cases := eq_or_eq_neg_I_mul_of_norm_eq_one_of_inner_eq_zero
          (u := u i0) (v := a) (hu i0) hanorm (by simpa [real_inner_comm] using hi0zero)
        rcases hi_cases with hiI | hiI <;> rcases hi0_cases with hi0I | hi0I
        · rw [hiI, hi0I]
        · exfalso
          have : u i = - u i0 := by rw [hiI, hi0I]; ring
          exact hanti i i0 this
        · exfalso
          have : u i = - u i0 := by rw [hiI, hi0I]
          exact hanti i i0 this
        · rw [hiI, hi0I]
      -- perturb `a` toward `w = u i0`
      let w : ℂ := u i0
      have hw_norm : ‖w‖ = 1 := hu i0
      have hpos_event : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i,
          0 < ⟪u i, a + ε • w⟫_ℝ := by
        rw [Filter.eventually_all]
        intro i
        by_cases hi : ⟪u i, a⟫_ℝ = 0
        · have hui : u i = w := hzero_same i hi
          have hval : ∀ ε : ℝ, ⟪u i, a + ε • w⟫_ℝ = ε := by
            intro ε
            rw [inner_add_right, real_inner_smul_right, hi, zero_add, hui]
            have hself : ⟪w, w⟫_ℝ = 1 := by
              rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
            rw [hself, mul_one]
          filter_upwards [self_mem_nhdsWithin] with ε hε
          rw [hval ε]
          exact hε
        · have hipos : 0 < ⟪u i, a⟫_ℝ := by
            have hge := hinner_ge i
            exact lt_of_le_of_ne hge (Ne.symm hi)
          have hcont : Continuous (fun ε : ℝ => ⟪u i, a + ε • w⟫_ℝ) := by
            have : Continuous (fun ε : ℝ => a + ε • w) := by fun_prop
            exact continuous_const.inner this
          have hpos0 : 0 < ⟪u i, a⟫_ℝ := hipos
          have hcont' : Tendsto (fun ε : ℝ => ⟪u i, a + ε • w⟫_ℝ) (𝓝 0)
              (𝓝 ⟪u i, a⟫_ℝ) := by
            simpa using hcont.tendsto 0
          exact (hcont'.eventually (Ioi_mem_nhds hipos)).filter_mono nhdsWithin_le_nhds
      obtain ⟨ε, hεevent, hεpos⟩ :=
        (hpos_event.and self_mem_nhdsWithin).exists
      let z : ℂ := a + ε • w
      have hzpos_inner : ∀ i, 0 < ⟪u i, z⟫_ℝ := hεevent
      have hznorm_pos : 0 < ‖z‖ := by
        let i : ι := Classical.arbitrary ι
        have hpos := hzpos_inner i
        have hcs : ⟪u i, z⟫_ℝ ≤ ‖u i‖ * ‖z‖ := real_inner_le_norm (u i) z
        rw [hu i, one_mul] at hcs
        exact lt_of_lt_of_le hpos hcs
      let v' : ℂ := ((‖z‖)⁻¹) • z
      have hv'_norm : ‖v'‖ = 1 := by
        dsimp only [v']
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hznorm_pos)]
        field_simp [hznorm_pos.ne']
      have hv'_pos : ∀ i, 0 < ⟪u i, v'⟫_ℝ := by
        intro i
        have hinner_eq : ⟪u i, v'⟫_ℝ = (‖z‖)⁻¹ * ⟪u i, z⟫_ℝ := by
          dsimp only [v']
          rw [real_inner_smul_right]
        rw [hinner_eq]
        exact mul_pos (inv_pos.mpr hznorm_pos) (hzpos_inner i)
      obtain ⟨i, hi⟩ := hcommon v' hv'_norm
      have hpos := hv'_pos i
      linarith



lemma inner_mul_outwardNormal (w v h : ℂ) (hw : w ≠ 0) (hv : v ≠ 0) :
    let u : ℂ := ((starRingEnd ℂ) v * w) / ((‖v‖ * ‖w‖ : ℝ) : ℂ)
    ⟪w, v * h⟫_ℝ = ‖w‖ * ‖v‖ * (h.re * u.re + h.im * u.im) := by
  intro u
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hprodpos : 0 < ‖v‖ * ‖w‖ := mul_pos hvn hwn
  dsimp [u]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.div_ofReal]
  field_simp [hprodpos.ne']
  ring

lemma inner_chartDiskOutwardNormal
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {p q : X} {h : ℂ}
    (hw : extChartAt 𝓘(ℂ) p q - extChartAt 𝓘(ℂ) p p ≠ 0)
    (hv : deriv (fun z => extChartAt 𝓘(ℂ) p ((extChartAt 𝓘(ℂ) q).symm z))
      (extChartAt 𝓘(ℂ) q q) ≠ 0) :
    ⟪extChartAt 𝓘(ℂ) p q - extChartAt 𝓘(ℂ) p p,
       deriv (fun z => extChartAt 𝓘(ℂ) p ((extChartAt 𝓘(ℂ) q).symm z))
         (extChartAt 𝓘(ℂ) q q) * h⟫_ℝ =
      ‖extChartAt 𝓘(ℂ) p q - extChartAt 𝓘(ℂ) p p‖ *
        ‖deriv (fun z => extChartAt 𝓘(ℂ) p ((extChartAt 𝓘(ℂ) q).symm z))
          (extChartAt 𝓘(ℂ) q q)‖ *
        (h.re * (chartDiskOutwardNormal p q).re +
         h.im * (chartDiskOutwardNormal p q).im) := by
  have h := inner_mul_outwardNormal
    (extChartAt 𝓘(ℂ) p q - extChartAt 𝓘(ℂ) p p)
    (deriv (fun z => extChartAt 𝓘(ℂ) p ((extChartAt 𝓘(ℂ) q).symm z))
      (extChartAt 𝓘(ℂ) q q)) h hw hv
  simpa [chartDiskOutwardNormal] using h



lemma generic_mono_along_v
    {g : ℂ → ℂ} {z0 c0 v u : ℂ} {r vnorm Ld ρ : ℝ}
    (hr : 0 < r) (hvn : 0 < vnorm) (hLd : 0 ≤ Ld) (hρ : 0 < ρ)
    (hv : ‖v‖ = 1)
    (hw0norm : ‖g z0 - c0‖ = r)
    (hv0norm : ‖deriv g z0‖ = vnorm)
    (hinner_pos : 0 < ⟪u, v⟫_ℝ)
    (hinner0 : ⟪g z0 - c0, deriv g z0 * v⟫_ℝ = r * vnorm * ⟪u, v⟫_ℝ)
    (hgdiff : ∀ z ∈ Metric.closedBall z0 ρ, DifferentiableAt ℂ g z)
    (hderiv : ∀ z ∈ Metric.closedBall z0 ρ,
      ‖deriv g z - deriv g z0‖ ≤ Ld * ‖z - z0‖) :
    ∃ ρ' > 0, ρ' ≤ ρ ∧
      ∀ z ∈ Metric.closedBall z0 ρ', ∀ (s : ℝ), 0 < s →
        z + s • v ∈ Metric.closedBall z0 ρ' →
          0 < (‖g (z + s • v) - c0‖ ^ 2 - r ^ 2) -
              (‖g z - c0‖ ^ 2 - r ^ 2) := by
  classical
  let H : ℂ → ℝ := fun z => ⟪g z - c0, deriv g z * v⟫_ℝ
  have hH0 : 0 < H z0 := by
    change 0 < ⟪g z0 - c0, deriv g z0 * v⟫_ℝ
    rw [hinner0]
    exact mul_pos (mul_pos hr hvn) hinner_pos
  have hderiv_bound : ∀ w ∈ Metric.closedBall z0 ρ, ‖deriv g w‖ ≤ vnorm + Ld * ρ := by
    intro w hw
    have hwd : ‖w - z0‖ ≤ ρ := by
      have := Metric.mem_closedBall.mp hw
      rwa [dist_eq_norm] at this
    calc
      ‖deriv g w‖ = ‖(deriv g w - deriv g z0) + deriv g z0‖ := by ring_nf
      _ ≤ ‖deriv g w - deriv g z0‖ + ‖deriv g z0‖ := norm_add_le _ _
      _ ≤ Ld * ‖w - z0‖ + vnorm := by
        rw [hv0norm]
        linarith [hderiv w hw]
      _ ≤ Ld * ρ + vnorm := by
        have := mul_le_mul_of_nonneg_left hwd hLd
        linarith
      _ = vnorm + Ld * ρ := by ring
  have hg_lip : ∀ w ∈ Metric.closedBall z0 ρ,
      ‖g w - g z0‖ ≤ (vnorm + Ld * ρ) * ‖w - z0‖ := by
    intro w hw
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := g)
      hgdiff hderiv_bound (convex_closedBall z0 ρ) (Metric.mem_closedBall_self hρ.le) hw
    simpa using h
  let A : ℝ := (vnorm + Ld * ρ) ^ 2 + r * Ld
  have hA_nonneg : 0 ≤ A := by
    have h1 : 0 ≤ vnorm + Ld * ρ := by
      have := mul_nonneg hLd hρ.le
      linarith
    have h2 : 0 ≤ r * Ld := mul_nonneg hr.le hLd
    dsimp [A]
    positivity
  let ρ' : ℝ := min ρ (min 1 (H z0 / (2 * (A + 1))))
  have hH0divpos : 0 < H z0 / (2 * (A + 1)) := by
    apply div_pos hH0
    have : 0 < A + 1 := by linarith
    positivity
  have hρ'pos : 0 < ρ' := lt_min hρ (lt_min one_pos hH0divpos)
  have hρ'ρ : ρ' ≤ ρ := min_le_left _ _
  have hρ'one : ρ' ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hρ'div : ρ' ≤ H z0 / (2 * (A + 1)) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hHpos_ball : ∀ z ∈ Metric.closedBall z0 ρ', 0 < H z := by
    intro z hz
    have hzρ : z ∈ Metric.closedBall z0 ρ :=
      Metric.closedBall_subset_closedBall hρ'ρ hz
    have hzδ : ‖z - z0‖ ≤ ρ' := by
      have := Metric.mem_closedBall.mp hz
      rwa [dist_eq_norm] at this
    have hdiff : H z - H z0 =
        ⟪g z - g z0, deriv g z * v⟫_ℝ +
          ⟪g z0 - c0, (deriv g z - deriv g z0) * v⟫_ℝ := by
      change ⟪g z - c0, deriv g z * v⟫_ℝ - ⟪g z0 - c0, deriv g z0 * v⟫_ℝ = _
      have h1 : g z - c0 = (g z - g z0) + (g z0 - c0) := by ring
      have h2 : deriv g z * v = deriv g z0 * v + (deriv g z - deriv g z0) * v := by ring
      rw [h1, h2]
      rw [inner_add_left, inner_add_right, inner_add_right]
      ring
    have hterm1 : |⟪g z - g z0, deriv g z * v⟫_ℝ| ≤
        (vnorm + Ld * ρ) ^ 2 * ‖z - z0‖ := by
      have hcs := abs_real_inner_le_norm (g z - g z0) (deriv g z * v)
      have hg := hg_lip z hzρ
      have hd : ‖deriv g z * v‖ ≤ vnorm + Ld * ρ := by
        rw [norm_mul, hv, mul_one]
        exact hderiv_bound z hzρ
      calc
        |⟪g z - g z0, deriv g z * v⟫_ℝ|
            ≤ ‖g z - g z0‖ * ‖deriv g z * v‖ := hcs
        _ ≤ ((vnorm + Ld * ρ) * ‖z - z0‖) * (vnorm + Ld * ρ) := by
          gcongr
        _ = (vnorm + Ld * ρ) ^ 2 * ‖z - z0‖ := by ring
    have hterm2 : |⟪g z0 - c0, (deriv g z - deriv g z0) * v⟫_ℝ| ≤
        r * Ld * ‖z - z0‖ := by
      have hcs := abs_real_inner_le_norm (g z0 - c0) ((deriv g z - deriv g z0) * v)
      have hd : ‖(deriv g z - deriv g z0) * v‖ ≤ Ld * ‖z - z0‖ := by
        rw [norm_mul, hv, mul_one]
        exact hderiv z hzρ
      calc
        |⟪g z0 - c0, (deriv g z - deriv g z0) * v⟫_ℝ|
            ≤ ‖g z0 - c0‖ * ‖(deriv g z - deriv g z0) * v‖ := hcs
        _ ≤ r * (Ld * ‖z - z0‖) := by
          rw [hw0norm]
          gcongr
        _ = r * Ld * ‖z - z0‖ := by ring
    have hdiff_abs : |H z - H z0| ≤ A * ‖z - z0‖ := by
      rw [hdiff]
      calc
        |⟪g z - g z0, deriv g z * v⟫_ℝ +
            ⟪g z0 - c0, (deriv g z - deriv g z0) * v⟫_ℝ|
            ≤ |⟪g z - g z0, deriv g z * v⟫_ℝ| +
                |⟪g z0 - c0, (deriv g z - deriv g z0) * v⟫_ℝ| := abs_add_le _ _
        _ ≤ (vnorm + Ld * ρ) ^ 2 * ‖z - z0‖ + r * Ld * ‖z - z0‖ :=
          add_le_add hterm1 hterm2
        _ = A * ‖z - z0‖ := by dsimp [A]; ring
    have hA_small : A * ‖z - z0‖ ≤ A * ρ' :=
      mul_le_mul_of_nonneg_left hzδ hA_nonneg
    have hAρ' : A * ρ' ≤ H z0 / 2 := by
      have hA1pos : 0 < A + 1 := by linarith
      have h1 : A * ρ' ≤ (A + 1) * ρ' := by
        have : 0 ≤ ρ' := hρ'pos.le
        nlinarith
      have h2 : (A + 1) * ρ' ≤ (A + 1) * (H z0 / (2 * (A + 1))) :=
        mul_le_mul_of_nonneg_left hρ'div hA1pos.le
      have h3 : (A + 1) * (H z0 / (2 * (A + 1))) = H z0 / 2 := by
        field_simp [hA1pos.ne']
      linarith
    have habs := (abs_le.mp (le_trans hdiff_abs (le_trans hA_small hAρ'))).1
    linarith
  have hline_deriv : ∀ z ∈ Metric.closedBall z0 ρ', ∀ (s : ℝ), 0 < s →
      z + s • v ∈ Metric.closedBall z0 ρ' →
    0 < (‖g (z + s • v) - c0‖ ^ 2 - r ^ 2) -
        (‖g z - c0‖ ^ 2 - r ^ 2) := by
    intro z hz s hs hzs
    let F : ℝ → ℝ := fun t => ‖g (z + t • v) - c0‖ ^ 2 - r ^ 2
    have hconv : Convex ℝ (Metric.closedBall z0 ρ') := convex_closedBall z0 ρ'
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) s, z + t • v ∈ Metric.closedBall z0 ρ' := by
      intro t ht
      have hts : t / s ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg ht.1 hs.le
        · rw [div_le_one hs]
          exact ht.2
      have hmem : (AffineMap.lineMap z (z + s • v)) (t / s) ∈
          segment ℝ z (z + s • v) := lineMap_mem_segment ℝ z (z + s • v) hts
      have hsubset := hconv.segment_subset hz hzs hmem
      have heq : (AffineMap.lineMap z (z + s • v)) (t / s) = z + t • v := by
        rw [AffineMap.lineMap_apply_module]
        have hsne : s ≠ 0 := hs.ne'
        simp only [Complex.real_smul]
        push_cast
        field_simp [hsne]
        ring
      rwa [heq] at hsubset
    have hFderiv : ∀ t ∈ Set.Icc (0 : ℝ) s,
        HasDerivAt F (2 * H (z + t • v)) t := by
      intro t ht
      have hwball : z + t • v ∈ Metric.closedBall z0 ρ' := hseg t ht
      have hgd : DifferentiableAt ℂ g (z + t • v) :=
        hgdiff (z + t • v) (Metric.closedBall_subset_closedBall hρ'ρ hwball)
      have hline : HasDerivAt (fun u : ℝ => z + u • v) v t := by
        have h1 : HasDerivAt (fun u : ℝ => u • v) v t := by
          have := (hasDerivAt_id t).smul_const v
          simpa using this
        simpa using h1.const_add z
      have hcomp : HasDerivAt (fun u : ℝ => g (z + u • v))
          (deriv g (z + t • v) * v) t := by
        have hc := hgd.hasDerivAt.comp t hline
        simpa [Function.comp_def] using hc
      have hsub : HasDerivAt (fun u : ℝ => g (z + u • v) - c0)
          (deriv g (z + t • v) * v) t := hcomp.sub_const c0
      have hnsq := hsub.norm_sq
      have hsubr := hnsq.sub_const (r ^ 2)
      simpa [F, H] using hsubr
    have hcont : ContinuousOn F (Set.Icc (0 : ℝ) s) := by
      intro t ht
      exact (hFderiv t ht).continuousAt.continuousWithinAt
    have hderiv_pos : ∀ t ∈ interior (Set.Icc (0 : ℝ) s), 0 < deriv F t := by
      intro t ht
      rw [interior_Icc] at ht
      have htI : t ∈ Set.Icc (0 : ℝ) s := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hderiv_eq : deriv F t = 2 * H (z + t • v) := (hFderiv t htI).deriv
      rw [hderiv_eq]
      have hwball : z + t • v ∈ Metric.closedBall z0 ρ' := hseg t htI
      have hpos := hHpos_ball (z + t • v) hwball
      linarith
    have hmono := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) s) hcont hderiv_pos
    have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) s := ⟨le_rfl, hs.le⟩
    have hsI : s ∈ Set.Icc (0 : ℝ) s := ⟨hs.le, le_rfl⟩
    have hlt : F 0 < F s := hmono h0I hsI hs
    have hgoal : 0 < F s - F 0 := sub_pos.mpr hlt
    simpa [F, zero_smul, add_zero] using hgoal
  exact ⟨ρ', hρ'pos, hρ'ρ, hline_deriv⟩

lemma local_mono_of_chart_transition
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {p₀ q : X} {r δ vnorm Ld : ℝ}
    (hr : 0 < r)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p₀ p₀) r ⊆
      (extChartAt 𝓘(ℂ) p₀).target)
    (hqfront : q ∈ frontier (perronChartDisk p₀ r))
    (hδ : 0 < δ) (hvn : 0 < vnorm) (hLd : 0 ≤ Ld)
    (hvn_eq : vnorm = ‖deriv (fun w => extChartAt 𝓘(ℂ) p₀
      ((extChartAt 𝓘(ℂ) q).symm w)) (extChartAt 𝓘(ℂ) q q)‖)
    (hclosedδ : Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ ⊆
      (extChartAt 𝓘(ℂ) q).target)
    (hderiv : ∀ z ∈ Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ,
      ‖deriv (fun w => extChartAt 𝓘(ℂ) p₀ ((extChartAt 𝓘(ℂ) q).symm w)) z -
          deriv (fun w => extChartAt 𝓘(ℂ) p₀ ((extChartAt 𝓘(ℂ) q).symm w))
            (extChartAt 𝓘(ℂ) q q)‖ ≤ Ld * ‖z - extChartAt 𝓘(ℂ) q q‖)
    {dir : ℂ} (hdir : ‖dir‖ = 1)
    (hη : 0 < ⟪chartDiskOutwardNormal p₀ q, dir⟫_ℝ) :
    ∃ ρ > 0, ρ ≤ δ ∧
      ∀ z ∈ Metric.closedBall (extChartAt 𝓘(ℂ) q q) ρ, ∀ (s : ℝ), 0 < s →
        z + s • dir ∈ Metric.closedBall (extChartAt 𝓘(ℂ) q q) ρ →
          0 < (‖extChartAt 𝓘(ℂ) p₀ ((extChartAt 𝓘(ℂ) q).symm (z + s • dir)) -
                extChartAt 𝓘(ℂ) p₀ p₀‖ ^ 2 - r ^ 2) -
              (‖extChartAt 𝓘(ℂ) p₀ ((extChartAt 𝓘(ℂ) q).symm z) -
                extChartAt 𝓘(ℂ) p₀ p₀‖ ^ 2 - r ^ 2) := by
  classical
  let e0 := extChartAt 𝓘(ℂ) p₀
  let eq := extChartAt 𝓘(ℂ) q
  let z0 := eq q
  let c0 := e0 p₀
  let g : ℂ → ℂ := fun z => e0 (eq.symm z)
  have hqcl : q ∈ closure (perronChartDisk p₀ r) := frontier_subset_closure hqfront
  have hq_src : q ∈ e0.source := by
    rcases closure_chartDisk_subset_image_closedBall hr hclosed hqcl with ⟨w, hw, hpw⟩
    have hwT : w ∈ e0.target := hclosed hw
    rw [← hpw]
    exact e0.map_target hwT
  have hmem_q : q ∈ eq.source := mem_extChartAt_source q
  have hz0 : eq.symm z0 = q := eq.left_inv hmem_q
  have hgz0 : g z0 = e0 q := by
    dsimp [g, z0]
    rw [hz0]
  obtain ⟨R, hRpos, hclosedR, hRsub⟩ :=
    exists_perronRadius_disk_subset q e0.source (isOpen_extChartAt_source p₀) hq_src
  let ρ0 : ℝ := min δ (R / 2)
  have hρ0 : 0 < ρ0 := lt_min hδ (half_pos hRpos)
  have hρ0δ : ρ0 ≤ δ := min_le_left _ _
  have hρ0R : ρ0 ≤ R / 2 := min_le_right _ _
  have hclosedρ0 : Metric.closedBall z0 ρ0 ⊆ eq.target :=
    (Metric.closedBall_subset_closedBall hρ0δ).trans hclosedδ
  have hgdiff : ∀ z ∈ Metric.closedBall z0 ρ0, DifferentiableAt ℂ g z := by
    intro z hz
    have hzT : z ∈ eq.target := hclosedρ0 hz
    have hzball : z ∈ Metric.ball z0 R := by
      have hnorm : ‖z - z0‖ ≤ ρ0 := by
        have := Metric.mem_closedBall.mp hz
        rwa [dist_eq_norm] at this
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [lt_of_le_of_lt hρ0R (half_lt_self hRpos), hnorm]
    have hzsrc : eq.symm z ∈ e0.source :=
      hRsub (extChartAt_symm_mem_perronChartDisk hclosedR hzball)
    exact differentiableAt_extChartAt_comp_symm p₀ q hzT hzsrc
  have hw0norm : ‖g z0 - c0‖ = r := by
    rw [hgz0]
    exact norm_extChartAt_sub_eq_of_mem_frontier_perronChartDisk hr hclosed hqfront
  have hw_ne : e0 q - e0 p₀ ≠ 0 := by
    intro hzero
    have hzero2 : g z0 - c0 = 0 := by
      dsimp [c0]
      rw [hgz0]
      exact hzero
    rw [hzero2, norm_zero] at hw0norm
    linarith
  have hv_ne : deriv (fun w => extChartAt 𝓘(ℂ) p₀
      ((extChartAt 𝓘(ℂ) q).symm w)) (extChartAt 𝓘(ℂ) q q) ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hvn_eq
    linarith
  have hinner0 : ⟪g z0 - c0, deriv g z0 * dir⟫_ℝ =
      r * vnorm * ⟪chartDiskOutwardNormal p₀ q, dir⟫_ℝ := by
    have hinner := inner_chartDiskOutwardNormal (p := p₀) (q := q)
      (h := dir) hw_ne hv_ne
    have hg0 : g z0 - c0 = e0 q - e0 p₀ := by
      dsimp [c0]
      rw [hgz0]
    have hv0 : deriv g z0 = deriv (fun w => extChartAt 𝓘(ℂ) p₀
        ((extChartAt 𝓘(ℂ) q).symm w)) (extChartAt 𝓘(ℂ) q q) := rfl
    rw [hg0, hv0]
    rw [hinner]
    have hwnorm : ‖e0 q - e0 p₀‖ = r := by
      have := hw0norm
      rw [hg0] at this
      exact this
    rw [hwnorm]
    have hvnorm : ‖deriv (fun w => extChartAt 𝓘(ℂ) p₀
        ((extChartAt 𝓘(ℂ) q).symm w)) (extChartAt 𝓘(ℂ) q q)‖ = vnorm := hvn_eq.symm
    rw [hvnorm]
    rw [Complex.inner, Complex.mul_re]
    simp only [Complex.conj_re, Complex.conj_im]
    field_simp
    ring
  have hinner0' : ⟪g z0 - c0, deriv g z0 * dir⟫_ℝ =
      r * vnorm * ⟪chartDiskOutwardNormal p₀ q, dir⟫_ℝ := by
    simpa [Complex.inner, real_inner_comm] using hinner0
  have hderivρ0 : ∀ z ∈ Metric.closedBall z0 ρ0,
      ‖deriv g z - deriv g z0‖ ≤ Ld * ‖z - z0‖ := by
    intro z hz
    exact hderiv z (Metric.closedBall_subset_closedBall hρ0δ hz)
  obtain ⟨ρ', hρ'pos, hρ'le, hmono⟩ :=
    generic_mono_along_v (g := g) (z0 := z0) (c0 := c0) (v := dir)
      (u := chartDiskOutwardNormal p₀ q) (r := r) (vnorm := vnorm)
      (Ld := Ld) (ρ := ρ0) hr hvn hLd hρ0 hdir hw0norm
      (by simpa [g, z0, eq, e0] using hvn_eq.symm) hη
      hinner0' hgdiff hderivρ0
  refine ⟨ρ', hρ'pos, le_trans hρ'le hρ0δ, ?_⟩
  intro z hz s hs hzs
  have h := hmono z hz s hs hzs
  simpa [g, c0, e0, eq, z0] using h



/-- The finite union of canonical chart disks in a finite family. -/
def chartDiskFamilySet {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (s : Finset (X × ℝ)) : Set X :=
  ⋃ i ∈ (s : Set (X × ℝ)), perronChartDisk i.1 i.2

/-- A finite family of proper canonical chart disks (positive radius, closed coordinate ball
inside the chart target). -/
def IsProperChartDiskFamily {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (s : Finset (X × ℝ)) : Prop :=
  ∀ i ∈ s, 0 < i.2 ∧
    Metric.closedBall (extChartAt 𝓘(ℂ) i.1 i.1) i.2 ⊆
      (extChartAt 𝓘(ℂ) i.1).target

/-- No two distinct disks of the family have antipodal outward normals at a common boundary
point. -/
def ChartDiskFamilyNoAntipodal {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (s : Finset (X × ℝ)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
    ∀ q ∈ frontier (perronChartDisk i.1 i.2) ∩
      frontier (perronChartDisk j.1 j.2),
      chartDiskOutwardNormal i.1 q ≠ - chartDiskOutwardNormal j.1 q

lemma isOpen_chartDiskFamilySet {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (s : Finset (X × ℝ)) : IsOpen (chartDiskFamilySet s) := by
  unfold chartDiskFamilySet
  exact isOpen_biUnion (fun i _ => isOpen_perronChartDisk i.1 i.2)

lemma mem_chartDiskFamilySet {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {s : Finset (X × ℝ)} {x : X} :
    x ∈ chartDiskFamilySet s ↔ ∃ i ∈ s, x ∈ perronChartDisk i.1 i.2 := by
  simp [chartDiskFamilySet]

lemma frontier_chartDiskFamilySet_subset_iUnion {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {s : Finset (X × ℝ)} {q : X}
    (hq : q ∈ frontier (chartDiskFamilySet s)) :
    ∃ i ∈ s, q ∈ frontier (perronChartDisk i.1 i.2) := by
  classical
  have hUopen : IsOpen (chartDiskFamilySet s) := isOpen_chartDiskFamilySet s
  have hqclU : q ∈ closure (chartDiskFamilySet s) := frontier_subset_closure hq
  have hqnotU : q ∉ chartDiskFamilySet s := by
    have h := hq
    rw [hUopen.frontier_eq] at h
    exact h.2
  have hqcl : q ∈ ⋃ i ∈ (s : Set (X × ℝ)),
      closure (perronChartDisk i.1 i.2) := by
    have hc : closure (chartDiskFamilySet s) =
        ⋃ i ∈ (s : Set (X × ℝ)), closure (perronChartDisk i.1 i.2) := by
      unfold chartDiskFamilySet
      exact Finset.closure_biUnion s (fun i => perronChartDisk i.1 i.2)
    rwa [hc] at hqclU
  rcases Set.mem_iUnion₂.mp hqcl with ⟨i, hi, hqcli⟩
  have hqnotDi : q ∉ perronChartDisk i.1 i.2 := by
    intro hmem
    exact hqnotU (mem_chartDiskFamilySet.mpr ⟨i, hi, hmem⟩)
  refine ⟨i, hi, ?_⟩
  rw [(isOpen_perronChartDisk i.1 i.2).frontier_eq]
  exact ⟨hqcli, hqnotDi⟩

lemma frontier_chartDiskFamilySet_not_mem {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {s : Finset (X × ℝ)} {q : X}
    (hq : q ∈ frontier (chartDiskFamilySet s)) : q ∉ chartDiskFamilySet s := by
  have h := hq
  rw [isOpen_chartDiskFamilySet s |>.frontier_eq] at h
  exact h.2

lemma frontier_chartDiskFamilySet_closure {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {s : Finset (X × ℝ)} {q : X}
    (hq : q ∈ frontier (chartDiskFamilySet s)) :
    q ∈ closure (chartDiskFamilySet s) :=
  frontier_subset_closure hq

lemma mem_holeFilledDomain_of_frontier_punctured_ball
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {U : Set X} {p0 q : X} (hUopen : IsOpen U) (hq : q ∈ frontier U)
    (hconn : IsPreconnected U) (hp0 : p0 ∈ U)
    {R : ℝ} (hR : 0 < R)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) q q) R ⊆
      (extChartAt 𝓘(ℂ) q).target)
    (hballsub : perronChartDisk q R \ {q} ⊆ U) :
    q ∈ holeFilledDomain U p0 := by
  classical
  set eq := extChartAt 𝓘(ℂ) q with heq
  set z0 := eq q with hz0
  let P : Set X := perronChartDisk q R
  have hPopen : IsOpen P := isOpen_perronChartDisk q R
  have hPpre : IsPreconnected P := isPreconnected_chartDisk hR hclosed
  have hqcl : q ∈ closure U := frontier_subset_closure hq
  have hPsubClosureU : P ⊆ closure U := by
    intro x hx
    by_cases hxq : x = q
    · simpa [hxq] using hqcl
    · exact subset_closure (hballsub ⟨hx, hxq⟩)
  have hPcore : P ⊆ holeFilledCore U := by
    intro x hx
    simp only [holeFilledCore, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion,
      exists_prop, not_exists, not_and]
    intro C hC hxclC
    rcases hC with ⟨⟨y, hy, rfl⟩, _⟩
    have hCsub : connectedComponentIn (closure U)ᶜ y ⊆ (closure U)ᶜ :=
      connectedComponentIn_subset _ _
    have hdisj : Disjoint P (connectedComponentIn (closure U)ᶜ y) := by
      rw [Set.disjoint_left]
      intro z hzP hzC
      exact (hCsub hzC) (hPsubClosureU hzP)
    obtain ⟨z, hzP, hzC⟩ := mem_closure_iff.mp hxclC P hPopen hx
    exact Set.disjoint_left.mp hdisj hzP hzC
  -- choose a point `y` in `P` different from `q`
  let z1 : ℂ := z0 + (((R / 2 : ℝ)) : ℂ)
  have hz1ball : z1 ∈ Metric.ball z0 R := by
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp [z1]
    rw [add_sub_cancel_left, norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hR)]
    linarith
  have hz1cl : z1 ∈ Metric.closedBall z0 R := Metric.ball_subset_closedBall hz1ball
  have hz1T : z1 ∈ eq.target := hclosed hz1cl
  let y : X := eq.symm z1
  have hyP : y ∈ P := extChartAt_symm_mem_perronChartDisk hclosed hz1ball
  have hyneq : y ≠ q := by
    intro hyq
    have hz1eq : z1 = z0 := by
      calc z1 = eq (eq.symm z1) := (eq.right_inv hz1T).symm
        _ = eq y := by rw [show y = eq.symm z1 from rfl]
        _ = eq q := by rw [hyq]
        _ = z0 := rfl
    have hpos : 0 < R / 2 := half_pos hR
    have : z1 - z0 = ((R / 2 : ℝ) : ℂ) := by dsimp [z1]; ring
    rw [hz1eq, sub_self] at this
    have : ((R / 2 : ℝ) : ℂ) = 0 := this.symm
    have hreal : (R / 2 : ℝ) = 0 := by exact_mod_cast this
    linarith
  have hyU : y ∈ U := hballsub ⟨hyP, hyneq⟩
  have hUsubΩ : U ⊆ holeFilledDomain U p0 :=
    subset_holeFilledDomain_of_preconnected hUopen hconn hp0
  have hyΩ : y ∈ holeFilledDomain U p0 := hUsubΩ hyU
  have hqP : q ∈ P := center_mem_perronChartDisk hR
  have hqcomp : q ∈ connectedComponentIn (holeFilledCore U) y :=
    hPpre.subset_connectedComponentIn hyP hPcore hqP
  have hEq : connectedComponentIn (holeFilledCore U) p0 =
      connectedComponentIn (holeFilledCore U) y :=
    connectedComponentIn_eq hyΩ
  rw [holeFilledDomain, hEq]
  exact hqcomp



lemma punctured_chartDisk_subset_of_uniform_negative
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {s : Finset (X × ℝ)} (hvalid : IsProperChartDiskFamily s)
    {q : X}
    {A : Finset (X × ℝ)}
    (hAsub : ∀ i ∈ A, i ∈ s ∧ q ∈ frontier (perronChartDisk i.1 i.2))
    (hAne : A.Nonempty)
    {η : ℝ} (hη : 0 < η)
    (hneg : ∀ dir : ℂ, ‖dir‖ = 1 →
      ∃ i ∈ A, ⟪chartDiskOutwardNormal i.1 q, dir⟫_ℝ ≤ -η)
    (δ : ∀ i, i ∈ A → ℝ) (hδ : ∀ i hi, 0 < δ i hi)
    (vnorm : ∀ i, i ∈ A → ℝ) (hvn : ∀ i hi, 0 < vnorm i hi)
    (C : ∀ i, i ∈ A → ℝ) (hC : ∀ i hi, 0 ≤ C i hi)
    (habs : ∀ i (hi : i ∈ A) p, p ∈ closure (perronChartDisk q (δ i hi)) →
      |‖extChartAt 𝓘(ℂ) i.1 p - extChartAt 𝓘(ℂ) i.1 i.1‖ ^ 2 - i.2 ^ 2 -
        2 * i.2 * vnorm i hi *
          ((extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q).re *
              (chartDiskOutwardNormal i.1 q).re +
           (extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q).im *
              (chartDiskOutwardNormal i.1 q).im)| ≤
        C i hi * ‖extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q‖ ^ 2) :
    ∃ R > 0,
      Metric.closedBall (extChartAt 𝓘(ℂ) q q) R ⊆ (extChartAt 𝓘(ℂ) q).target ∧
      perronChartDisk q R \ {q} ⊆ chartDiskFamilySet s := by
  classical
  set eq := extChartAt 𝓘(ℂ) q with heq
  set z0 := eq q with hz0
  let ι := { i : X × ℝ // i ∈ A }
  have hιne : Nonempty ι := by
    rcases hAne with ⟨i, hi⟩
    exact ⟨⟨i, hi⟩⟩
  -- source radii for active disks
  have hsource : ∀ i : ι, ∃ R > 0,
      Metric.closedBall z0 R ⊆ eq.target ∧
      perronChartDisk q R ⊆ (extChartAt 𝓘(ℂ) i.val.1).source := by
    intro i
    have hi := i.2
    rcases hAsub i.val hi with ⟨his, hqfr⟩
    rcases hvalid i.val his with ⟨hr, hclosed⟩
    have hqcl : q ∈ closure (perronChartDisk i.val.1 i.val.2) :=
      frontier_subset_closure hqfr
    have hqsrc : q ∈ (extChartAt 𝓘(ℂ) i.val.1).source := by
      rcases closure_chartDisk_subset_image_closedBall hr hclosed hqcl with ⟨w, hw, hpw⟩
      have hwT : w ∈ (extChartAt 𝓘(ℂ) i.val.1).target := hclosed hw
      rw [← hpw]
      exact (extChartAt 𝓘(ℂ) i.val.1).map_target hwT
    exact exists_perronRadius_disk_subset q (extChartAt 𝓘(ℂ) i.val.1).source
      (isOpen_extChartAt_source i.val.1) hqsrc
  choose rsrc hrsrcpos hrsrcclosed hrsrcsub using hsource
  let κ : ι → ℝ := fun i =>
    2 * i.val.2 * vnorm i.val i.2 * η / (C i.val i.2 + 1)
  have hκpos : ∀ i, 0 < κ i := by
    intro i
    dsimp [κ]
    have hr : 0 < i.val.2 := (hvalid i.val (hAsub i.val i.2).1).1
    have hvnpos := hvn i.val i.2
    have hCnon := hC i.val i.2
    have hnum : 0 < 2 * i.val.2 * vnorm i.val i.2 * η := by positivity
    have hden : 0 < C i.val i.2 + 1 := by linarith
    positivity
  let bound : ι → ℝ := fun i =>
    min (rsrc i) (min (δ i.val i.2) (κ i))
  have hboundpos : ∀ i, 0 < bound i := by
    intro i
    exact lt_min (hrsrcpos i) (lt_min (hδ i.val i.2) (hκpos i))
  let R : ℝ := Finset.univ.inf' Finset.univ_nonempty bound
  have hRpos : 0 < R := by
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact hboundpos i
  have hRle : ∀ i, R ≤ bound i := fun i => Finset.inf'_le bound (Finset.mem_univ i)
  refine ⟨R, hRpos, ?_, ?_⟩
  · -- closed ball in the chart target
    rcases hιne with ⟨i0⟩
    exact (Metric.closedBall_subset_closedBall
      (le_trans (hRle i0) (le_trans (min_le_left _ _) (le_refl _)))).trans
      (hrsrcclosed i0)
  · intro p hp
    rcases hp with ⟨hpD, hpne⟩
    have hp_ball : eq p ∈ Metric.ball z0 R := hpD.2
    have hp_src_q : p ∈ eq.source := hpD.1
    set z := eq p with hzdef
    set h : ℂ := z - z0 with hhdef
    have hdist : ‖h‖ < R := by
      have := Metric.mem_ball.mp hp_ball
      rwa [dist_eq_norm] at this
    have htpos : 0 < ‖h‖ := by
      have hne : h ≠ 0 := by
        intro hzero
        have hz : z = z0 := sub_eq_zero.mp hzero
        have hp_eq_eq : eq.symm z = p := eq.left_inv hp_src_q
        have hpq : p = q := by
          calc p = eq.symm z := hp_eq_eq.symm
            _ = eq.symm z0 := by rw [hz]
            _ = q := by
              dsimp [z0]; rw [eq.left_inv (mem_extChartAt_source q)]
        exact hpne hpq
      exact norm_pos_iff.mpr hne
    let dir : ℂ := ((‖h‖)⁻¹ : ℝ) • h
    have hdirnorm : ‖dir‖ = 1 := by
      dsimp [dir]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr htpos)]
      field_simp [htpos.ne']
    have hh_dir : h = ‖h‖ • dir := by
      dsimp [dir]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ htpos.ne',
        Complex.ofReal_one, one_mul]
    obtain ⟨i, hiA, hiη⟩ := hneg dir hdirnorm
    have hi_s : i ∈ s := (hAsub i hiA).1
    have hi_r : 0 < i.2 := (hvalid i hi_s).1
    have hRδ : R ≤ δ i hiA :=
      le_trans (hRle ⟨i, hiA⟩) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hRrsrc : R ≤ rsrc ⟨i, hiA⟩ :=
      le_trans (hRle ⟨i, hiA⟩) (min_le_left _ _)
    have hRκ : R ≤ κ ⟨i, hiA⟩ :=
      le_trans (hRle ⟨i, hiA⟩)
        (le_trans (min_le_right _ _) (min_le_right _ _))
    have hpcl : p ∈ closure (perronChartDisk q (δ i hiA)) := by
      apply subset_closure
      refine ⟨hpD.1, ?_⟩
      exact Metric.ball_subset_ball hRδ hpD.2
    have habs_i := habs i hiA p hpcl
    have hinner_le : h.re * (chartDiskOutwardNormal i.1 q).re +
        h.im * (chartDiskOutwardNormal i.1 q).im ≤ -‖h‖ * η := by
      have hinner_eq : ⟪chartDiskOutwardNormal i.1 q, h⟫_ℝ =
          h.re * (chartDiskOutwardNormal i.1 q).re +
            h.im * (chartDiskOutwardNormal i.1 q).im := by
        rw [Complex.inner]
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      have hscaled : ⟪chartDiskOutwardNormal i.1 q, h⟫_ℝ =
          ‖h‖ * ⟪chartDiskOutwardNormal i.1 q, dir⟫_ℝ := by
        conv_lhs => rw [hh_dir]
        rw [real_inner_smul_right]
      have hle := mul_le_mul_of_nonneg_left hiη htpos.le
      have hle' : ‖h‖ * ⟪chartDiskOutwardNormal i.1 q, dir⟫_ℝ ≤ -‖h‖ * η := by
        convert hle using 1
        ring
      rw [← hinner_eq, hscaled]
      exact hle' 
    have hupper : ‖extChartAt 𝓘(ℂ) i.1 p - extChartAt 𝓘(ℂ) i.1 i.1‖ ^ 2 -
        i.2 ^ 2 ≤
        2 * i.2 * vnorm i hiA *
          (h.re * (chartDiskOutwardNormal i.1 q).re +
           h.im * (chartDiskOutwardNormal i.1 q).im) +
        C i hiA * ‖h‖ ^ 2 := by
      have habs_le := (abs_le.mp habs_i).2
      have hhrepr : extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q = h := by
        change eq p - eq q = h
        dsimp [h, z, z0]
      have hhrepr2 : ‖extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q‖ = ‖h‖ := by
        rw [hhrepr]
      rw [hhrepr, hhrepr2] at habs_le
      linarith
    have hCt : C i hiA * ‖h‖ < 2 * i.2 * vnorm i hiA * η := by
      have hden : 0 < C i hiA + 1 := by linarith [hC i hiA]
      have hκeq : C i hiA * κ ⟨i, hiA⟩ =
          (C i hiA / (C i hiA + 1)) * (2 * i.2 * vnorm i hiA * η) := by
        dsimp [κ]; field_simp [hden.ne']
      have hratio : C i hiA / (C i hiA + 1) < 1 := by
        rw [div_lt_one hden]
        linarith
      have hnumpos : 0 < 2 * i.2 * vnorm i hiA * η := by
        have := hvn i hiA; positivity
      have hlt : C i hiA * κ ⟨i, hiA⟩ < 2 * i.2 * vnorm i hiA * η := by
        rw [hκeq]
        exact mul_lt_of_lt_one_left hnumpos hratio
      have hRκ' := mul_le_mul_of_nonneg_left hRκ (hC i hiA)
      have htκ : ‖h‖ ≤ κ ⟨i, hiA⟩ := le_trans (le_of_lt hdist) hRκ
      have hCnon := hC i hiA
      -- note hdist : ‖h‖ < R, so strict after multiplying
      nlinarith [hCnon, hdist, hκpos ⟨i, hiA⟩, hRκ, hlt]
    have hFneg : ‖extChartAt 𝓘(ℂ) i.1 p - extChartAt 𝓘(ℂ) i.1 i.1‖ ^ 2 -
        i.2 ^ 2 < 0 := by
      have hlin : 2 * i.2 * vnorm i hiA *
          (h.re * (chartDiskOutwardNormal i.1 q).re +
           h.im * (chartDiskOutwardNormal i.1 q).im) ≤
          -(2 * i.2 * vnorm i hiA * η) * ‖h‖ := by
        have hcoef_nonneg : 0 ≤ 2 * i.2 * vnorm i hiA :=
          mul_nonneg (mul_nonneg (by norm_num) hi_r.le) (hvn i hiA).le
        have := mul_le_mul_of_nonneg_left hinner_le hcoef_nonneg
        nlinarith
      have hquad : C i hiA * ‖h‖ ^ 2 = ‖h‖ * (C i hiA * ‖h‖) := by ring
      have hlt2 : ‖h‖ * (C i hiA * ‖h‖) <
          ‖h‖ * (2 * i.2 * vnorm i hiA * η) :=
        mul_lt_mul_of_pos_left hCt htpos
      nlinarith
    -- now show p belongs to the active disk
    have hp_source_i : p ∈ (extChartAt 𝓘(ℂ) i.1).source := by
      have hmemR : p ∈ perronChartDisk q (rsrc ⟨i, hiA⟩) := by
        refine ⟨hpD.1, Metric.ball_subset_ball hRrsrc hpD.2⟩
      exact hrsrcsub ⟨i, hiA⟩ hmemR
    have hp_norm_lt : ‖extChartAt 𝓘(ℂ) i.1 p -
        extChartAt 𝓘(ℂ) i.1 i.1‖ < i.2 := by
      have hsq : ‖extChartAt 𝓘(ℂ) i.1 p -
          extChartAt 𝓘(ℂ) i.1 i.1‖ ^ 2 < i.2 ^ 2 := by linarith
      have hn := norm_nonneg (extChartAt 𝓘(ℂ) i.1 p - extChartAt 𝓘(ℂ) i.1 i.1)
      nlinarith [hi_r]
    have hp_disk_i : p ∈ perronChartDisk i.1 i.2 := by
      refine ⟨hp_source_i, ?_⟩
      change extChartAt 𝓘(ℂ) i.1 p ∈ Metric.ball (extChartAt 𝓘(ℂ) i.1 i.1) i.2
      rw [Metric.mem_ball, dist_eq_norm]
      exact hp_norm_lt
    exact mem_chartDiskFamilySet.mpr ⟨i, hi_s, hp_disk_i⟩



lemma exists_unboundedComponent_closure_of_not_mem_holeFilledDomain
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {U : Set X} {p0 q : X}
    (hfin : (unboundedComplementaryComponents U).Finite)
    (hqclΩ : q ∈ closure (holeFilledDomain U p0))
    (hqnotΩ : q ∉ holeFilledDomain U p0) :
    ∃ C ∈ unboundedComplementaryComponents U, q ∈ closure C := by
  classical
  by_contra hno
  have hqnotUnion : q ∉ ⋃ C ∈ unboundedComplementaryComponents U, closure C := by
    intro hqU
    rcases Set.mem_iUnion₂.mp hqU with ⟨C, hC, hqC⟩
    exact hno ⟨C, hC, hqC⟩
  have hqcore : q ∈ holeFilledCore U := by
    unfold holeFilledCore
    simp only [Set.mem_sdiff, Set.mem_univ, true_and]
    exact hqnotUnion
  let Dq : Set X := connectedComponentIn (holeFilledCore U) q
  have hcoreopen : IsOpen (holeFilledCore U) := isOpen_holeFilledCore hfin
  have hDqopen : IsOpen Dq := hcoreopen.connectedComponentIn
  have hqDq : q ∈ Dq := mem_connectedComponentIn hqcore
  obtain ⟨y, hyDq, hyΩ⟩ := mem_closure_iff.mp hqclΩ Dq hDqopen hqDq
  have hEq : Dq = holeFilledDomain U p0 := by
    have h1 : Dq = connectedComponentIn (holeFilledCore U) y :=
      connectedComponentIn_eq hyDq
    have h2 : connectedComponentIn (holeFilledCore U) p0 =
        connectedComponentIn (holeFilledCore U) y := connectedComponentIn_eq hyΩ
    exact h1.trans h2.symm
  have hqΩ : q ∈ holeFilledDomain U p0 := by
    rw [← hEq]
    exact hqDq
  exact hqnotΩ hqΩ



lemma mem_closure_chartDiskFamilySet_iff
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {s : Finset (X × ℝ)} {x : X} :
    x ∈ closure (chartDiskFamilySet s) ↔
      ∃ i ∈ s, x ∈ closure (perronChartDisk i.1 i.2) := by
  classical
  have hc : closure (chartDiskFamilySet s) =
      ⋃ i ∈ (s : Set (X × ℝ)), closure (perronChartDisk i.1 i.2) := by
    unfold chartDiskFamilySet
    exact Finset.closure_biUnion s (fun i => perronChartDisk i.1 i.2)
  rw [hc]
  simp

lemma chartDiskFamilySet_subset_holeFilledDomain_of_preconnected
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {s : Finset (X × ℝ)} {p₀ : X}
    (hconn : IsPreconnected (chartDiskFamilySet s))
    (hp₀ : p₀ ∈ chartDiskFamilySet s) :
    chartDiskFamilySet s ⊆ holeFilledDomain (chartDiskFamilySet s) p₀ :=
  subset_holeFilledDomain_of_preconnected (isOpen_chartDiskFamilySet s) hconn hp₀



lemma exists_real_smul_of_neg_conj_mul_not_slitPlane
    {dir h : ℂ} (hdir : ‖dir‖ = 1)
    (hnot : -(starRingEnd ℂ) dir * h ∉ Complex.slitPlane) :
    ∃ t : ℝ, 0 ≤ t ∧ h = t • dir := by
  let z : ℂ := -(starRingEnd ℂ) dir * h
  have hznot : z ∉ Complex.slitPlane := by simpa [z] using hnot
  have hzre : z.re ≤ 0 := by
    by_contra h
    have hpos : 0 < z.re := lt_of_not_ge h
    exact hznot (Complex.mem_slitPlane_iff.mpr (Or.inl hpos))
  have hzim : z.im = 0 := by
    by_contra h
    exact hznot (Complex.mem_slitPlane_iff.mpr (Or.inr h))
  refine ⟨-z.re, by linarith, ?_⟩
  have hnormSq : Complex.normSq dir = 1 := by
    rw [Complex.normSq_eq_norm_sq, hdir, one_pow]
  have hdirconj : dir * (starRingEnd ℂ) dir = 1 := by
    have h := Complex.mul_conj dir
    rw [hnormSq, Complex.ofReal_one] at h
    exact h
  have hz_eq : z = ((z.re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hzim]
  have hrecover : h = -(dir * z) := by
    dsimp [z]
    rw [show dir * (-(starRingEnd ℂ) dir * h) =
      -(dir * (starRingEnd ℂ) dir) * h by ring]
    rw [hdirconj]
    ring
  rw [hrecover, hz_eq]
  rw [Complex.real_smul]
  simp
  ring

lemma rotatedSlitBarrierWitness_of_ray_not_closure
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {Ω : Set X} {q : X} {R : ℝ} {dir : ℂ}
    (hdir : ‖dir‖ = 1) (hR : 0 < R)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) q q) R ⊆
      (extChartAt 𝓘(ℂ) q).target)
    (hqnot : q ∉ Ω)
    (hray : ∀ t : ℝ, 0 < t → t ≤ R →
      (extChartAt 𝓘(ℂ) q).symm (extChartAt 𝓘(ℂ) q q + t • dir) ∉ closure Ω) :
    ∃ δ > 0, RotatedSlitBarrierWitness Ω q δ := by
  classical
  set eq := extChartAt 𝓘(ℂ) q with heq
  set z0 := eq q with hz0
  let α : ℂ := -(starRingEnd ℂ) dir
  have hαnorm : ‖α‖ = 1 := by
    dsimp [α]
    rw [norm_neg, Complex.norm_conj, hdir]
  refine ⟨R, hR, α, ⟨hαnorm, hR, ?_, hqnot, ?_⟩⟩
  · simpa [eq, z0] using hclosed
  · intro p hp
    by_contra hgoal
    have hnotslit : α * (eq p - eq q) ∉ Complex.slitPlane := by
      intro hs
      exact hgoal (Or.inl hs)
    have hpne : eq p ≠ eq q := by
      intro heqpq
      exact hgoal (Or.inr heqpq)
    have hp_src : p ∈ eq.source := by
      rcases closure_chartDisk_subset_image_closedBall hR hclosed hp.1 with ⟨w, hw, hpw⟩
      have hwT : w ∈ eq.target := hclosed hw
      rw [← hpw]
      exact eq.map_target hwT
    have hp_symm : eq.symm (eq p) = p := eq.left_inv hp_src
    set h : ℂ := eq p - eq q with hhdef
    have hnotslit' : -(starRingEnd ℂ) dir * h ∉ Complex.slitPlane := by
      simpa [α, h] using hnotslit
    obtain ⟨t, ht_nonneg, ht_eq⟩ :=
      exists_real_smul_of_neg_conj_mul_not_slitPlane hdir hnotslit'
    have htpos : 0 < t := by
      rcases lt_or_eq_of_le ht_nonneg with hlt | heq0
      · exact hlt
      · exfalso
        have hzero : h = 0 := by rw [ht_eq, ← heq0, zero_smul]
        exact hpne (sub_eq_zero.mp hzero)
    have hnorm_le : ‖h‖ ≤ R := by
      have h := norm_extChartAt_sub_le_of_mem_closure_perronChartDisk hR hclosed hp.1
      simpa [hhdef, eq, z0] using h
    have htnorm : ‖h‖ = t := by
      rw [ht_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg, hdir, mul_one]
    have htle : t ≤ R := by
      rw [← htnorm]
      exact hnorm_le
    have heq_p : eq p = eq q + t • dir := by
      have hh : eq p - eq q = t • dir := ht_eq
      rw [← hh]
      ring
    have hp_ray : p = eq.symm (eq q + t • dir) := by
      rw [← hp_symm, heq_p]
    exact hray t htpos htle (hp_ray ▸ hp.2)



lemma orthogonal_decomposition_of_unit
    {dir h : ℂ} (hdir : ‖dir‖ = 1) :
    let s : ℝ := ⟪dir, h⟫_ℝ
    let x : ℂ := h - s • dir
    ⟪x, dir⟫_ℝ = 0 ∧ h = x + s • dir ∧ ‖x‖ ≤ ‖h‖ := by
  intro s x
  have hself : ⟪dir, dir⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hdir, one_pow]
  have hinner0 : ⟪x, dir⟫_ℝ = 0 := by
    change ⟪h - s • dir, dir⟫_ℝ = 0
    rw [inner_sub_left, real_inner_smul_left, hself]
    have hsymm : ⟪h, dir⟫_ℝ = s := real_inner_comm dir h
    rw [hsymm]
    ring
  have hdecomp : h = x + s • dir := by
    dsimp [x]
    abel
  have hnorm_sq : ‖h‖ ^ 2 = ‖x‖ ^ 2 + ‖s • dir‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real]
    have hinner_smul : ⟪x, s • dir⟫_ℝ = 0 := by
      rw [real_inner_smul_right, hinner0, mul_zero]
    rw [hinner_smul]
    ring
  have hsy_norm : ‖s • dir‖ ^ 2 = s ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, hdir, mul_one, sq_abs]
  have hxnon : 0 ≤ ‖x‖ := norm_nonneg x
  have hle : ‖x‖ ≤ ‖h‖ := by
    by_contra hnot
    have hlt : ‖h‖ < ‖x‖ := lt_of_not_ge hnot
    have hsqlt : ‖h‖ ^ 2 < ‖x‖ ^ 2 := by
      nlinarith [hlt, norm_nonneg h, hxnon]
    have hsq_nonneg : 0 ≤ s ^ 2 := sq_nonneg s
    nlinarith [hnorm_sq, hsy_norm, hsq_nonneg, hsqlt]
  exact ⟨hinner0, hdecomp, hle⟩


lemma ray_not_mem_closure_holeFilledDomain_of_commonPositive
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [LocallyConnectedSpace X]
    {s : Finset (X × ℝ)} (hvalid : IsProperChartDiskFamily s)
    {p₀ q : X}
    (hconn : IsPreconnected (chartDiskFamilySet s))
    (hp₀ : p₀ ∈ chartDiskFamilySet s)
    (hfin : (unboundedComplementaryComponents (chartDiskFamilySet s)).Finite)
    (hq : q ∈ frontier (chartDiskFamilySet s))
    (hqnot : q ∉ holeFilledDomain (chartDiskFamilySet s) p₀)
    {A : Finset (X × ℝ)}
    (hAsub : ∀ i ∈ A, i ∈ s ∧ q ∈ frontier (perronChartDisk i.1 i.2))
    (hAne : A.Nonempty)
    (hAcover : ∀ i ∈ s, q ∈ frontier (perronChartDisk i.1 i.2) → i ∈ A)
    (δ : ∀ i, i ∈ A → ℝ) (hδ : ∀ i hi, 0 < δ i hi)
    (vnorm : ∀ i, i ∈ A → ℝ) (hvn : ∀ i hi, 0 < vnorm i hi)
    (C : ∀ i, i ∈ A → ℝ) (hC : ∀ i hi, 0 ≤ C i hi)
    (Ld : ∀ i, i ∈ A → ℝ) (hLd : ∀ i hi, 0 ≤ Ld i hi)
    (hunit : ∀ (i : X × ℝ) (_hi : i ∈ A), ‖chartDiskOutwardNormal i.1 q‖ = 1)
    (hvn_eq : ∀ i hi, vnorm i hi =
      ‖deriv (fun w => extChartAt 𝓘(ℂ) i.1
        ((extChartAt 𝓘(ℂ) q).symm w)) (extChartAt 𝓘(ℂ) q q)‖)
    (hclosedδ : ∀ i hi, Metric.closedBall (extChartAt 𝓘(ℂ) q q) (δ i hi) ⊆
      (extChartAt 𝓘(ℂ) q).target)
    (hderiv : ∀ i hi z, z ∈ Metric.closedBall (extChartAt 𝓘(ℂ) q q) (δ i hi) →
      ‖deriv (fun w => extChartAt 𝓘(ℂ) i.1
          ((extChartAt 𝓘(ℂ) q).symm w)) z -
        deriv (fun w => extChartAt 𝓘(ℂ) i.1
          ((extChartAt 𝓘(ℂ) q).symm w)) (extChartAt 𝓘(ℂ) q q)‖ ≤
        Ld i hi * ‖z - extChartAt 𝓘(ℂ) q q‖)
    (habs : ∀ i (hi : i ∈ A) p, p ∈ closure (perronChartDisk q (δ i hi)) →
      |‖extChartAt 𝓘(ℂ) i.1 p - extChartAt 𝓘(ℂ) i.1 i.1‖ ^ 2 - i.2 ^ 2 -
        2 * i.2 * vnorm i hi *
          ((extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q).re *
              (chartDiskOutwardNormal i.1 q).re +
           (extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q).im *
              (chartDiskOutwardNormal i.1 q).im)| ≤
        C i hi * ‖extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q‖ ^ 2)
    {dir : ℂ} (hdir : ‖dir‖ = 1)
    (hdirpos : ∀ (i : X × ℝ) (_hi : i ∈ A), 0 < ⟪chartDiskOutwardNormal i.1 q, dir⟫_ℝ) :
    ∃ R > 0,
      Metric.closedBall (extChartAt 𝓘(ℂ) q q) R ⊆ (extChartAt 𝓘(ℂ) q).target ∧
      ∀ t : ℝ, 0 < t → t ≤ R / 4 →
        (extChartAt 𝓘(ℂ) q).symm (extChartAt 𝓘(ℂ) q q + t • dir) ∉
          closure (holeFilledDomain (chartDiskFamilySet s) p₀) := by
  classical
  set eq := extChartAt 𝓘(ℂ) q with heq
  set z0 := eq q with hz0
  let Ω : Set X := holeFilledDomain (chartDiskFamilySet s) p₀
  let H : ℂ → X := fun h => eq.symm (z0 + h)
  let phi : (X × ℝ) → ℂ → ℝ := fun i h =>
    ‖extChartAt 𝓘(ℂ) i.1 (H h) - extChartAt 𝓘(ℂ) i.1 i.1‖ ^ 2 - i.2 ^ 2
  let U : Set X := chartDiskFamilySet s
  have hUopen : IsOpen U := isOpen_chartDiskFamilySet s
  have hUsubΩ : U ⊆ Ω :=
    chartDiskFamilySet_subset_holeFilledDomain_of_preconnected hconn hp₀
  have hqclU : q ∈ closure U := frontier_subset_closure hq
  have hqclΩ : q ∈ closure Ω := closure_mono hUsubΩ hqclU
  -- source / chart radii for active disks
  let ι := { i : X × ℝ // i ∈ A }
  have hιne : Nonempty ι := by
    rcases hAne with ⟨i, hi⟩
    exact ⟨⟨i, hi⟩⟩
  have hsource : ∀ i : ι, ∃ R > 0,
      Metric.closedBall z0 R ⊆ eq.target ∧
      perronChartDisk q R ⊆ (extChartAt 𝓘(ℂ) i.val.1).source := by
    intro i
    have hi := i.2
    rcases hAsub i.val hi with ⟨his, hqfr⟩
    rcases hvalid i.val his with ⟨hr, hclosed⟩
    have hqcl : q ∈ closure (perronChartDisk i.val.1 i.val.2) :=
      frontier_subset_closure hqfr
    have hqsrc : q ∈ (extChartAt 𝓘(ℂ) i.val.1).source := by
      rcases closure_chartDisk_subset_image_closedBall hr hclosed hqcl with ⟨w, hw, hpw⟩
      have hwT : w ∈ (extChartAt 𝓘(ℂ) i.val.1).target := hclosed hw
      rw [← hpw]
      exact (extChartAt 𝓘(ℂ) i.val.1).map_target hwT
    exact exists_perronRadius_disk_subset q (extChartAt 𝓘(ℂ) i.val.1).source
      (isOpen_extChartAt_source i.val.1) hqsrc
  choose rsrc hrsrcpos hrsrcclosed hrsrcsub using hsource
  -- monotonicity radii
  have hmonoex : ∀ i : ι, ∃ ρ > 0, ρ ≤ δ i.val i.2 ∧
      Metric.closedBall z0 ρ ⊆ eq.target ∧
      ∀ z ∈ Metric.closedBall z0 ρ, ∀ (t : ℝ), 0 < t →
        z + t • dir ∈ Metric.closedBall z0 ρ →
          0 < (‖extChartAt 𝓘(ℂ) i.val.1 (eq.symm (z + t • dir)) -
                extChartAt 𝓘(ℂ) i.val.1 i.val.1‖ ^ 2 - i.val.2 ^ 2) -
              (‖extChartAt 𝓘(ℂ) i.val.1 (eq.symm z) -
                extChartAt 𝓘(ℂ) i.val.1 i.val.1‖ ^ 2 - i.val.2 ^ 2) := by
    intro i
    have hi := i.2
    rcases hAsub i.val hi with ⟨his, hqfr⟩
    rcases hvalid i.val his with ⟨hr, hclosed⟩
    obtain ⟨ρ, hρpos, hρle, hmono⟩ :=
      local_mono_of_chart_transition (p₀ := i.val.1) (q := q) (r := i.val.2)
        (δ := δ i.val hi) (vnorm := vnorm i.val hi) (Ld := Ld i.val hi)
        hr hclosed hqfr (hδ i.val hi) (hvn i.val hi) (hLd i.val hi)
        (hvn_eq i.val hi) (hclosedδ i.val hi)
        (hderiv i.val hi) hdir (hdirpos i.val hi)
    refine ⟨ρ, hρpos, hρle, ?_, ?_⟩
    · exact (Metric.closedBall_subset_closedBall hρle).trans (hclosedδ i.val hi)
    · intro z hz t ht hzt
      simpa [eq] using hmono z hz t ht hzt
  choose ρmono hρmonopos hρmonole hρmonoclosed hρmono using hmonoex
  -- avoid radii for non-active disks
  have hsne : s.Nonempty := by
    rcases hAne with ⟨i, hi⟩
    exact ⟨i, (hAsub i hi).1⟩
  have havoid_ex : ∀ j ∈ s, ∃ R > 0,
      Metric.closedBall z0 R ⊆ eq.target ∧
      (j ∈ A ∨ perronChartDisk q R ⊆ (closure (perronChartDisk j.1 j.2))ᶜ) := by
    intro j hj
    by_cases hjA : j ∈ A
    · refine ⟨(ρmono ⟨j, hjA⟩), hρmonopos ⟨j, hjA⟩,
        hρmonoclosed ⟨j, hjA⟩, Or.inl hjA⟩
    · have hqnotU : q ∉ U := frontier_chartDiskFamilySet_not_mem hq
      have hqnotD : q ∉ perronChartDisk j.1 j.2 := fun hmem =>
        hqnotU ((mem_chartDiskFamilySet).mpr ⟨j, hj, hmem⟩)
      have hqnotclD : q ∉ closure (perronChartDisk j.1 j.2) := by
        intro hcl
        rcases hvalid j hj with ⟨hr, hclosed⟩
        have hqfr : q ∈ frontier (perronChartDisk j.1 j.2) := by
          rw [(isOpen_perronChartDisk j.1 j.2).frontier_eq]
          exact ⟨hcl, hqnotD⟩
        exact hjA (hAcover j hj hqfr)
      have hopen : IsOpen (closure (perronChartDisk j.1 j.2))ᶜ :=
        isClosed_closure.isOpen_compl
      obtain ⟨R, hR, hclosedR, hsubR⟩ :=
        exists_perronRadius_disk_subset q (closure (perronChartDisk j.1 j.2))ᶜ
          hopen hqnotclD
      exact ⟨R, hR, hclosedR, Or.inr hsubR⟩
  let rav : (j : X × ℝ) → j ∈ s → ℝ := fun j hj =>
    Classical.choose (havoid_ex j hj)
  have hravpos : ∀ j hj, 0 < rav j hj := fun j hj =>
    (Classical.choose_spec (havoid_ex j hj)).1
  have hravclosed : ∀ j hj, Metric.closedBall z0 (rav j hj) ⊆ eq.target :=
    fun j hj => (Classical.choose_spec (havoid_ex j hj)).2.1
  have hravsub : ∀ j hj, j ∈ A ∨ perronChartDisk q (rav j hj) ⊆
      (closure (perronChartDisk j.1 j.2))ᶜ :=
    fun j hj => (Classical.choose_spec (havoid_ex j hj)).2.2
  let avoidInf : ℝ := s.inf' hsne (fun j =>
    if hj : j ∈ s then rav j hj else 1)
  have havoidInfpos : 0 < avoidInf := by
    rw [Finset.lt_inf'_iff]
    intro j hj
    by_cases hjs : j ∈ s
    · rw [dite_eq_left hjs]
      exact hravpos j hjs
    · simp [hjs]
  have havoidInfle : ∀ j hj, avoidInf ≤ rav j hj := by
    intro j hj
    have hle := Finset.inf'_le (s := s) (f := fun j =>
      if h : j ∈ s then rav j h else 1) (b := j) hj
    have hval : (if h : j ∈ s then rav j h else 1) = rav j hj := by
      rw [dite_eq_left hj]
    change s.inf' hsne (fun j => if h : j ∈ s then rav j h else 1) ≤ rav j hj
    rw [← hval]
    exact hle
  -- η minimum over active disks
  let ηfun : ι → ℝ := fun i => ⟪chartDiskOutwardNormal i.val.1 q, dir⟫_ℝ
  let η0 : ℝ := Finset.univ.inf' Finset.univ_nonempty ηfun
  have hη0pos : 0 < η0 := by
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact hdirpos i.val i.2
  have hηge : ∀ i : ι, η0 ≤ ηfun i := fun i =>
    Finset.inf'_le ηfun (Finset.mem_univ i)
  -- uniform radius for the horizontal corridor
  let κ : ι → ℝ := fun i =>
    i.val.2 * vnorm i.val i.2 * η0 / (2 * (C i.val i.2 + 1))
  have hκpos : ∀ i : ι, 0 < κ i := by
    intro i
    have hi_r : 0 < i.val.2 := (hvalid i.val (hAsub i.val i.2).1).1
    have hvnpos := hvn i.val i.2
    have hCnon := hC i.val i.2
    have hnum : 0 < i.val.2 * vnorm i.val i.2 * η0 := by positivity
    have hden : 0 < C i.val i.2 + 1 := by linarith
    positivity
  let Ractive : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun i : ι => min (ρmono i) (min (rsrc i) (κ i)))
  have hRactivepos : 0 < Ractive := by
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact lt_min (hρmonopos i) (lt_min (hrsrcpos i) (hκpos i))
  let R : ℝ := min Ractive avoidInf
  have hRpos : 0 < R := lt_min hRactivepos havoidInfpos
  have hR_Ractive : R ≤ Ractive := min_le_left _ _
  have hR_avoid : R ≤ avoidInf := min_le_right _ _
  have hRle_ρ : ∀ i : ι, R ≤ ρmono i := by
    intro i
    exact le_trans hR_Ractive (le_trans (Finset.inf'_le _ (Finset.mem_univ i))
      (min_le_left _ _))
  have hRle_rsrc : ∀ i : ι, R ≤ rsrc i := by
    intro i
    exact le_trans hR_Ractive (le_trans (Finset.inf'_le _ (Finset.mem_univ i))
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hRle_κ : ∀ i : ι, R ≤ κ i := by
    intro i
    exact le_trans hR_Ractive (le_trans (Finset.inf'_le _ (Finset.mem_univ i))
      (le_trans (min_le_right _ _) (min_le_right _ _)))
  let i0 : ι := Classical.arbitrary ι
  have hclosedR : Metric.closedBall z0 R ⊆ eq.target :=
    (Metric.closedBall_subset_closedBall (hRle_rsrc i0)).trans
      (hrsrcclosed i0)
  have hRle_δ : ∀ i : ι, R ≤ δ i.val i.2 := fun i =>
    le_trans (hRle_ρ i) (hρmonole i)
  have hRle_rav : ∀ j (hj : j ∈ s), R ≤ rav j hj := fun j hj =>
    le_trans hR_avoid (havoidInfle j hj)
  -- component containing q in its closure
  obtain ⟨Ccomp, hCmem, hqclC⟩ :=
    exists_unboundedComponent_closure_of_not_mem_holeFilledDomain hfin hqclΩ hqnot
  rcases hCmem with ⟨⟨y0, hy0F, hCdef⟩, hCunb⟩
  let Cset : Set X := connectedComponentIn (closure U)ᶜ y0
  have hCeq : Ccomp = Cset := hCdef
  have hCopen : IsOpen Ccomp := by
    rw [hCeq]
    exact isOpen_complementComponent U y0
  have hqnotC : q ∉ Ccomp := by
    intro hqC
    have hCsub : Ccomp ⊆ (closure U)ᶜ := by
      rw [hCeq]; exact connectedComponentIn_subset _ _
    exact hCsub hqC (frontier_subset_closure hq)
  -- small scale constants for the staircase
  let Mray : ℝ := 2 / η0
  have hMraypos : 0 < Mray := by
    dsimp [Mray]
    positivity
  let Kscale : ℝ := max 1 Mray
  have hKscale_ge_one : 1 ≤ Kscale := le_max_left _ _
  have hKscale_ge_Mray : Mray ≤ Kscale := le_max_right _ _
  have hKscalepos : 0 < Kscale := lt_of_lt_of_le zero_lt_one hKscale_ge_one
  let ε : ℝ := 1 / (4 * Kscale)
  have hεpos : 0 < ε := by
    dsimp [ε]
    positivity
  have hεle : ε ≤ 1 / 4 := by
    dsimp [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hKscale_ge_one]
  let S : ℝ := R / 2
  have hSpos : 0 < S := half_pos hRpos
  have hεR_lt : ε * R < R / 2 := by
    have : ε * R ≤ (1 / 4) * R := mul_le_mul_of_nonneg_right hεle hRpos.le
    nlinarith [hRpos]
  -- choose a point of the unbounded component near `q`
  have hqclC' : q ∈ closure Cset := by simpa [hCeq] using hqclC
  let εR : ℝ := ε * R
  have hεRpos : 0 < εR := mul_pos hεpos hRpos
  obtain ⟨y, hyD, hyCset⟩ := mem_closure_iff.mp hqclC'
    (perronChartDisk q εR) (isOpen_perronChartDisk q εR)
    (center_mem_perronChartDisk hεRpos)
  have hyC' : y ∈ Ccomp := by simpa [hCeq] using hyCset
  have hyF : y ∈ (closure U)ᶜ := by
    have hCsub : Ccomp ⊆ (closure U)ᶜ := by
      rw [hCeq]; exact connectedComponentIn_subset _ _
    exact hCsub hyC'
  have hy_src : y ∈ eq.source := hyD.1
  set hyh : ℂ := eq y - z0 with hhyh
  have hynorm : ‖hyh‖ < εR := by
    have h := Metric.mem_ball.mp hyD.2
    rwa [dist_eq_norm] at h
  have hy_not_cl : y ∉ closure U := hyF
  -- decomposition of `hyh` along `dir`
  let sy : ℝ := ⟪dir, hyh⟫_ℝ
  let xy : ℂ := hyh - sy • dir
  have hsy_abs : |sy| ≤ ‖hyh‖ := by
    have hcs := abs_real_inner_le_norm dir hyh
    simpa [sy, hdir] using hcs
  have hsy_lt : sy < S := by
    have h1 : sy ≤ |sy| := le_abs_self sy
    have h2 : |sy| ≤ ‖hyh‖ := hsy_abs
    have h3 : ‖hyh‖ < S := lt_of_lt_of_le hynorm (le_of_lt (by
      -- εR < R/2 = S
      exact hεR_lt))
    linarith
  have hxy_norm : ‖xy‖ ≤ ‖hyh‖ := by
    -- Pythagorean decomposition
    have hinner0 : ⟪xy, dir⟫_ℝ = 0 := by
      change ⟪hyh - sy • dir, dir⟫_ℝ = 0
      rw [inner_sub_left, real_inner_smul_left]
      have hself : ⟪dir, dir⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hdir, one_pow]
      have hsymm : ⟪hyh, dir⟫_ℝ = sy := by
        rw [real_inner_comm]
      rw [hsymm, hself]
      ring
    have hdecomp : hyh = xy + sy • dir := by
      dsimp [xy]; abel
    have hnorm_sq : ‖hyh‖ ^ 2 = ‖xy‖ ^ 2 + ‖sy • dir‖ ^ 2 := by
      rw [hdecomp, norm_add_sq_real]
      have hinner_smul : ⟪xy, sy • dir⟫_ℝ = 0 := by
        rw [real_inner_smul_right, hinner0, mul_zero]
      rw [hinner_smul]
      ring
    have hsy_norm : ‖sy • dir‖ ^ 2 = sy ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, hdir, mul_one, sq_abs]
    have hxy_nonneg : 0 ≤ ‖xy‖ := norm_nonneg xy
    have hsq_nonneg : 0 ≤ sy ^ 2 := sq_nonneg sy
    by_contra hnot
    have hlt : ‖hyh‖ < ‖xy‖ := lt_of_not_ge hnot
    have hsqlt : ‖hyh‖ ^ 2 < ‖xy‖ ^ 2 := by
      nlinarith [hlt, norm_nonneg hyh, hxy_nonneg]
    nlinarith [hnorm_sq, hsy_norm, hsq_nonneg, hsqlt]
  have hxy_lt : ‖xy‖ < R / 4 := by
    have h1 : ‖xy‖ ≤ ‖hyh‖ := hxy_norm
    have h2 : ‖hyh‖ < εR := hynorm
    have h3 : εR = ε * R := rfl
    have hεle' : ε ≤ 1 / 4 := hεle
    have : ε * R ≤ (1 / 4) * R := mul_le_mul_of_nonneg_right hεle' hRpos.le
    linarith
  have hsy_mem : ‖hyh‖ < R := hynorm.trans (hεR_lt.trans_le (half_le_self hRpos.le))
  have hy_in_ball0 : hyh ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hHcont : ContinuousOn H (Metric.closedBall (0 : ℂ) R) := by
    have h1 : ContinuousOn (fun h : ℂ => z0 + h) (Metric.closedBall (0 : ℂ) R) := by
      fun_prop
    have h2 : ContinuousOn eq.symm (Metric.closedBall z0 R) :=
      (continuousOn_extChartAt_symm q).mono hclosedR
    exact h2.comp h1 (fun h hh => by
      have hnorm : ‖h‖ ≤ R := by
        have := Metric.mem_closedBall.mp hh
        rwa [dist_zero_right] at this
      have : dist (z0 + h) z0 ≤ R := by
        rw [dist_eq_norm, add_sub_cancel_left]
        exact hnorm
      exact Metric.mem_closedBall.mpr this)
  -- Basic inner-product algebra in the `q`-chart.
  have inner_lin : ∀ (i : X × ℝ) (h : ℂ),
      ⟪chartDiskOutwardNormal i.1 q, h⟫_ℝ =
        h.re * (chartDiskOutwardNormal i.1 q).re +
          h.im * (chartDiskOutwardNormal i.1 q).im := by
    intro i h
    rw [Complex.inner]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  -- Membership in the closure of the `q`-chart disk from a coordinate ball bound.
  have mem_cl_q : ∀ {ρ : ℝ} (hρ : 0 < ρ),
      Metric.closedBall z0 ρ ⊆ eq.target →
      ∀ {h : ℂ}, ‖h‖ ≤ ρ → H h ∈ closure (perronChartDisk q ρ) := by
    intro ρ hρ hcl h hh
    rw [closure_perronChartDisk_eq_image_closedBall hρ hcl]
    refine ⟨z0 + h, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hh
  -- Taylor lower bound for active disks.
  have taylor_lower : ∀ (i : X × ℝ) (hi : i ∈ A) (h : ℂ), ‖h‖ ≤ R →
      2 * i.2 * vnorm i hi * ⟪chartDiskOutwardNormal i.1 q, h⟫_ℝ -
        C i hi * ‖h‖ ^ 2 ≤ phi i h := by
    intro i hi h hh
    have hhδ : ‖h‖ ≤ δ i hi := le_trans hh (hRle_δ ⟨i, hi⟩)
    have hmemcl : H h ∈ closure (perronChartDisk q (δ i hi)) :=
      mem_cl_q (hδ i hi) (hclosedδ i hi) hhδ
    have habs_i := habs i hi (H h) hmemcl
    have hzt : z0 + h ∈ eq.target := by
      exact hclosedδ i hi (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact hhδ)
    have heqp : eq (H h) = z0 + h := eq.right_inv hzt
    have hdiff : eq (H h) - eq q = h := by
      rw [heqp]
      dsimp [z0]
      abel
    have hlin : (eq (H h) - eq q).re * (chartDiskOutwardNormal i.1 q).re +
        (eq (H h) - eq q).im * (chartDiskOutwardNormal i.1 q).im =
        ⟪chartDiskOutwardNormal i.1 q, h⟫_ℝ := by
      rw [inner_lin, hdiff]
    have hdiff0 : eq (H h) - z0 = h := by simpa [hdiff]
    have habs_i' : |phi i h -
        2 * i.2 * vnorm i hi *
          (h.re * (chartDiskOutwardNormal i.1 q).re +
            h.im * (chartDiskOutwardNormal i.1 q).im)| ≤
        C i hi * ‖h‖ ^ 2 := by
      have htmp := habs_i
      rw [hdiff0] at htmp
      simpa [phi] using htmp
    have hle := (abs_le.mp habs_i').1
    rw [inner_lin i h]
    linarith
  -- The nearby point `y` is strictly outside every active disk.
  have hy_phi_pos : ∀ (i : X × ℝ) (hi : i ∈ A), 0 < phi i hyh := by
    intro i hi
    have hy_src_i : y ∈ (extChartAt 𝓘(ℂ) i.1).source := by
      have hyP : y ∈ perronChartDisk q R := by
        refine ⟨hy_src, ?_⟩
        have hnormR : ‖hyh‖ < R := hynorm.trans (by
          rw [show εR = ε * R from rfl]
          nlinarith [hRpos, mul_le_mul_of_nonneg_right hεle hRpos.le])
        change eq y ∈ Metric.ball (eq q) R
        rw [Metric.mem_ball, dist_eq_norm]
        have : eq y - eq q = hyh := by dsimp [hyh, z0]
        rw [this]
        exact hnormR
      exact hrsrcsub ⟨i, hi⟩ (perronChartDisk_mono (hRle_rsrc ⟨i, hi⟩) hyP)
    have hyH : H hyh = y := by
      dsimp [H]
      rw [show z0 + hyh = eq y by dsimp [hyh]; abel, eq.left_inv hy_src]
    by_contra hnot
    have hnonpos : phi i hyh ≤ 0 := le_of_not_gt hnot
    have hphi : phi i hyh =
        ‖extChartAt 𝓘(ℂ) i.1 y - extChartAt 𝓘(ℂ) i.1 i.1‖ ^ 2 - i.2 ^ 2 := by
      simp only [phi, hyH]
    rw [hphi] at hnonpos
    rcases hvalid i (hAsub i hi).1 with ⟨hr_i, hclosed_i⟩
    have hmemcl : y ∈ closure (perronChartDisk i.1 i.2) := by
      rw [closure_perronChartDisk_eq_image_closedBall hr_i hclosed_i]
      refine ⟨extChartAt 𝓘(ℂ) i.1 y, ?_, (extChartAt 𝓘(ℂ) i.1).left_inv hy_src_i⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hnn : 0 ≤ ‖extChartAt 𝓘(ℂ) i.1 y - extChartAt 𝓘(ℂ) i.1 i.1‖ := norm_nonneg _
      have hsq : ‖extChartAt 𝓘(ℂ) i.1 y - extChartAt 𝓘(ℂ) i.1 i.1‖ ^ 2 ≤ i.2 ^ 2 := by
        linarith
      nlinarith [hnn, hr_i]
    have hyclU : y ∈ closure U :=
      mem_closure_chartDiskFamilySet_iff.mpr ⟨i, (hAsub i hi).1, hmemcl⟩
    exact hy_not_cl hyclU
  -- Any point on the chart ball with positive active values is outside `closure U`.
  have hnotcl : ∀ h : ℂ, ‖h‖ < R →
      (∀ (i : X × ℝ) (hi : i ∈ A), 0 < phi i h) → H h ∉ closure U := by
    intro h hh hpos hmem
    rw [mem_closure_chartDiskFamilySet_iff] at hmem
    rcases hmem with ⟨j, hj, hjcl⟩
    by_cases hjA : j ∈ A
    · have hposj := hpos j hjA
      rcases hvalid j hj with ⟨hr_j, hclosed_j⟩
      have hle := norm_extChartAt_sub_le_of_mem_closure_perronChartDisk hr_j hclosed_j hjcl
      have hsq : ‖extChartAt 𝓘(ℂ) j.1 (H h) - extChartAt 𝓘(ℂ) j.1 j.1‖ ^ 2 ≤ j.2 ^ 2 := by
        have hnn : 0 ≤ ‖extChartAt 𝓘(ℂ) j.1 (H h) - extChartAt 𝓘(ℂ) j.1 j.1‖ := norm_nonneg _
        nlinarith [hle, hnn, hr_j]
      have hnonpos : phi j h ≤ 0 := by
        have hphi_eq : phi j h =
            ‖extChartAt 𝓘(ℂ) j.1 (H h) - extChartAt 𝓘(ℂ) j.1 j.1‖ ^ 2 - j.2 ^ 2 := rfl
        linarith
      linarith
    · rcases hravsub j hj with hjA' | hsub
      · exact hjA hjA'
      · have hRrav : R ≤ rav j hj := hRle_rav j hj
        have hmemP : H h ∈ perronChartDisk q (rav j hj) := by
          have hzt : z0 + h ∈ eq.target := by
            apply hclosedR
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
            exact le_of_lt hh
          refine ⟨eq.map_target hzt, ?_⟩
          change eq (H h) ∈ Metric.ball (eq q) (rav j hj)
          rw [eq.right_inv hzt, Metric.mem_ball, dist_eq_norm]
          have hdist : ‖h‖ < rav j hj := lt_of_lt_of_le hh hRrav
          simpa [z0] using hdist
        exact hsub hmemP hjcl
  -- Decomposition of `hyh` along `dir`.
  have hdecomp : hyh = xy + sy • dir := by dsimp [xy]; abel
  have hy_eq_H : y = H (xy + sy • dir) := by
    rw [← hdecomp]
    dsimp [H, hyh]
    rw [show z0 + (eq y - z0) = eq y by abel, eq.left_inv hy_src]
  have hyh_ne : hyh ≠ 0 := by
    intro hzero
    have heqy : eq y = eq q := by
      dsimp [hyh, z0] at hzero
      exact sub_eq_zero.mp hzero
    have hyeq : y = q := by
      calc y = eq.symm (eq y) := (eq.left_inv hy_src).symm
        _ = eq.symm (eq q) := by rw [heqy]
        _ = q := eq.left_inv (mem_extChartAt_source q)
    rw [hyeq] at hyC'
    exact hqnotC hyC'
  let hs1 : ℝ := max ‖hyh‖ (Kscale * ‖xy‖)
  have hs1_ge_hyh : ‖hyh‖ ≤ hs1 := le_max_left _ _
  have hs1_ge_Kxy : Kscale * ‖xy‖ ≤ hs1 := le_max_right _ _
  have hs1_ge_Mxy : Mray * ‖xy‖ ≤ hs1 :=
    le_trans (mul_le_mul_of_nonneg_right hKscale_ge_Mray (norm_nonneg xy)) hs1_ge_Kxy
  have hs1_ge_xy : ‖xy‖ ≤ hs1 := by
    have h1 : ‖xy‖ ≤ Kscale * ‖xy‖ := by
      have := mul_le_mul_of_nonneg_right hKscale_ge_one (norm_nonneg xy)
      simpa using this
    exact le_trans h1 hs1_ge_Kxy
  have hs1_le : hs1 ≤ Kscale * ‖hyh‖ := by
    have h1 : ‖hyh‖ ≤ Kscale * ‖hyh‖ := by
      have := mul_le_mul_of_nonneg_right hKscale_ge_one (norm_nonneg hyh)
      simpa using this
    have h2 : Kscale * ‖xy‖ ≤ Kscale * ‖hyh‖ :=
      mul_le_mul_of_nonneg_left hxy_norm hKscalepos.le
    exact max_le h1 h2
  have hs1_pos : 0 < hs1 := lt_of_lt_of_le (norm_pos_iff.mpr hyh_ne) hs1_ge_hyh
  have hs1_lt_R4 : hs1 < R / 4 := by
    have hlt : hs1 < Kscale * (ε * R) := lt_of_le_of_lt hs1_le
      (mul_lt_mul_of_pos_left hynorm hKscalepos)
    have hEq : Kscale * (ε * R) = R / 4 := by
      dsimp [ε]
      field_simp [hKscalepos.ne', hRpos.ne']
    linarith
  have hsy_le_s1 : sy ≤ hs1 := by
    have h1 : sy ≤ |sy| := le_abs_self sy
    have h2 : |sy| ≤ ‖hyh‖ := hsy_abs
    linarith
  have hCκ_lt : ∀ (i : X × ℝ) (hi : i ∈ A),
      C i hi * κ ⟨i, hi⟩ < i.2 * vnorm i hi * η0 / 2 := by
    intro i hi
    by_cases hC0 : C i hi = 0
    · have hzero : C i hi * κ ⟨i, hi⟩ = 0 := by rw [hC0]; ring
      rw [hzero]
      have hr_i : 0 < i.2 := (hvalid i (hAsub i hi).1).1
      have hvn_i : 0 < vnorm i hi := hvn i hi
      positivity
    · have hCpos : 0 < C i hi := lt_of_le_of_ne (hC i hi) (Ne.symm hC0)
      have hden : 0 < C i hi + 1 := by linarith only [hCpos]
      have hκeq : C i hi * κ ⟨i, hi⟩ =
          (C i hi / (C i hi + 1)) * (i.2 * vnorm i hi * η0 / 2) := by
        dsimp [κ]
        field_simp [hden.ne']
      have hratio : C i hi / (C i hi + 1) < 1 := by
        rw [div_lt_one hden]
        linarith only [hCpos]
      have hnumpos : 0 < i.2 * vnorm i hi * η0 / 2 := by
        have hr_i : 0 < i.2 := (hvalid i (hAsub i hi).1).1
        have hvn_i : 0 < vnorm i hi := hvn i hi
        positivity
      rw [hκeq]
      exact mul_lt_of_lt_one_left hnumpos hratio
  -- Uniform quadratic domination for the horizontal corridor.
  have hCs : ∀ (i : X × ℝ) (hi : i ∈ A),
      4 * C i hi * hs1 < i.2 * vnorm i hi * η0 := by
    intro i hi
    by_cases hC0 : C i hi = 0
    · have hzero : 4 * C i hi * hs1 = 0 := by rw [hC0]; ring
      rw [hzero]
      have hr_i : 0 < i.2 := (hvalid i (hAsub i hi).1).1
      have hvn_i : 0 < vnorm i hi := hvn i hi
      positivity
    · have hCpos : 0 < C i hi := lt_of_le_of_ne (hC i hi) (Ne.symm hC0)
      have h1 : 4 * hs1 < R := by linarith only [hs1_lt_R4, hRpos]
      have h2 : C i hi * (4 * hs1) < C i hi * R :=
        mul_lt_mul_of_pos_left h1 hCpos
      have h3 : C i hi * R ≤ C i hi * κ ⟨i, hi⟩ :=
        mul_le_mul_of_nonneg_left (hRle_κ ⟨i, hi⟩) (hC i hi)
      have h4 := hCκ_lt i hi
      have h5 : i.2 * vnorm i hi * η0 / 2 < i.2 * vnorm i hi * η0 := by
        have hr_i : 0 < i.2 := (hvalid i (hAsub i hi).1).1
        have hvn_i : 0 < vnorm i hi := hvn i hi
        have hapos : 0 < i.2 * vnorm i hi * η0 := by positivity
        linarith only [hapos]
      calc
        4 * C i hi * hs1 = C i hi * (4 * hs1) := by ring
        _ < C i hi * R := h2
        _ ≤ C i hi * κ ⟨i, hi⟩ := h3
        _ < i.2 * vnorm i hi * η0 / 2 := h4
        _ < i.2 * vnorm i hi * η0 := h5
  have h2hs1_lt_R : 2 * hs1 < R := by linarith [hs1_lt_R4, hRpos]
  -- Segment 1: norms and strict monotonicity of every active disk value.
  have hseg1_norm_le : ∀ u ∈ Icc sy hs1, ‖xy + u • dir‖ ≤ 2 * hs1 := by
    intro u hu
    have hneg_sy : -hs1 ≤ sy := by
      have h1 := (abs_le.mp hsy_abs).1
      linarith
    have hulow : -hs1 ≤ u := le_trans hneg_sy hu.1
    have huabs : |u| ≤ hs1 := abs_le.mpr ⟨hulow, hu.2⟩
    calc
      ‖xy + u • dir‖ ≤ ‖xy‖ + ‖u • dir‖ := norm_add_le _ _
      _ = ‖xy‖ + |u| := by
        rw [norm_smul, Real.norm_eq_abs, hdir, mul_one]
      _ ≤ hs1 + hs1 := by linarith [hs1_ge_xy]
      _ = 2 * hs1 := by ring
  have hseg1_norm_lt : ∀ u ∈ Icc sy hs1, ‖xy + u • dir‖ < R := by
    intro u hu
    exact lt_of_le_of_lt (hseg1_norm_le u hu) h2hs1_lt_R
  have hseg1_phi : ∀ (i : X × ℝ) (hi : i ∈ A), ∀ u ∈ Icc sy hs1,
      0 < phi i (xy + u • dir) := by
    intro i hi u hu
    rcases eq_or_lt_of_le hu.1 with hueq | hult
    · have hval : xy + u • dir = hyh := by rw [← hueq]; exact hdecomp.symm
      rw [hval]
      exact hy_phi_pos i hi
    · have htpos : 0 < u - sy := sub_pos.mpr hult
      let z : ℂ := z0 + hyh
      have hzmem : z ∈ Metric.closedBall z0 (ρmono ⟨i, hi⟩) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hzdiff : z - z0 = hyh := by dsimp [z]; abel
        rw [hzdiff]
        exact le_of_lt (lt_of_lt_of_le hsy_mem (hRle_ρ ⟨i, hi⟩))
      have hzt_eq : z + (u - sy) • dir = z0 + (xy + u • dir) := by
        dsimp [z]
        calc
          z0 + hyh + (u - sy) • dir
              = z0 + (xy + (sy • dir + (u - sy) • dir)) := by
                rw [hdecomp]; abel
          _ = z0 + (xy + (sy + (u - sy)) • dir) := by
                rw [← add_smul]
          _ = z0 + (xy + u • dir) := by
                rw [show sy + (u - sy) = u by ring]
      have hztmem : z + (u - sy) • dir ∈ Metric.closedBall z0 (ρmono ⟨i, hi⟩) := by
        rw [Metric.mem_closedBall, dist_eq_norm, hzt_eq, add_sub_cancel_left]
        exact le_of_lt (lt_of_le_of_lt (hseg1_norm_le u hu)
          (lt_of_lt_of_le h2hs1_lt_R (hRle_ρ ⟨i, hi⟩)))
      have hmono := hρmono ⟨i, hi⟩ z hzmem (u - sy) htpos hztmem
      have hzt_eq' : z + ((u - sy : ℝ) : ℂ) * dir = z0 + (xy + (u : ℂ) * dir) := by
        have h := hzt_eq
        simpa [Complex.real_smul] using h
      have hdiff_eq :
          (‖extChartAt 𝓘(ℂ) i.1 (eq.symm (z + (u - sy) • dir)) -
                extChartAt 𝓘(ℂ) i.1 i.1‖ ^ 2 - i.2 ^ 2) -
              (‖extChartAt 𝓘(ℂ) i.1 (eq.symm z) -
                extChartAt 𝓘(ℂ) i.1 i.1‖ ^ 2 - i.2 ^ 2) =
            phi i (xy + u • dir) - phi i hyh := by
        have hz0eq : z = z0 + hyh := rfl
        dsimp [phi, H]
        rw [hzt_eq', hz0eq]
      linarith [hmono, hdiff_eq, hy_phi_pos i hi]
  -- Segment 2: norms and positivity from the Taylor inequality.
  have hseg2_norm_le : ∀ tau ∈ Icc (0 : ℝ) 1,
      ‖tau • xy + hs1 • dir‖ ≤ 2 * hs1 := by
    intro tau htau
    have htau_abs : |tau| ≤ 1 := by
      rw [abs_of_nonneg htau.1]
      exact htau.2
    have htau_norm : ‖tau • xy‖ ≤ ‖xy‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg xy) htau_abs
    have hhs1_norm : ‖hs1 • dir‖ = hs1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs1_pos, hdir, mul_one]
    calc
      ‖tau • xy + hs1 • dir‖ ≤ ‖tau • xy‖ + ‖hs1 • dir‖ := norm_add_le _ _
      _ ≤ ‖xy‖ + hs1 := by
        rw [hhs1_norm]
        exact add_le_add htau_norm le_rfl
      _ ≤ hs1 + hs1 := add_le_add hs1_ge_xy le_rfl
      _ = 2 * hs1 := by ring
  have hseg2_norm_lt : ∀ tau ∈ Icc (0 : ℝ) 1,
      ‖tau • xy + hs1 • dir‖ < R := by
    intro tau htau
    exact lt_of_le_of_lt (hseg2_norm_le tau htau) h2hs1_lt_R
  have hseg2_phi : ∀ (i : X × ℝ) (hi : i ∈ A), ∀ tau ∈ Icc (0 : ℝ) 1,
      0 < phi i (tau • xy + hs1 • dir) := by
    intro i hi tau htau
    let h : ℂ := tau • xy + hs1 • dir
    have hnormR : ‖h‖ ≤ R := le_of_lt (hseg2_norm_lt tau htau)
    have hlow := taylor_lower i hi h hnormR
    have hinner_ge : hs1 * η0 / 2 ≤
        ⟪chartDiskOutwardNormal i.1 q, h⟫_ℝ := by
      have hinner_xy : -‖xy‖ ≤ ⟪chartDiskOutwardNormal i.1 q, xy⟫_ℝ := by
        have hcs := abs_real_inner_le_norm (chartDiskOutwardNormal i.1 q) xy
        rw [hunit i hi, one_mul] at hcs
        linarith [(abs_le.mp hcs).1]
      have hη := hηge ⟨i, hi⟩
      have h1 : -‖xy‖ ≤ tau * ⟪chartDiskOutwardNormal i.1 q, xy⟫_ℝ := by
        have hxy_nonneg := norm_nonneg xy
        have hneg : -‖xy‖ ≤ tau * (-‖xy‖) := by
          rw [mul_neg]
          exact neg_le_neg (mul_le_of_le_one_left hxy_nonneg htau.2)
        exact le_trans hneg (mul_le_mul_of_nonneg_left hinner_xy htau.1)
      have h2 : hs1 * η0 ≤ hs1 * ⟪chartDiskOutwardNormal i.1 q, dir⟫_ℝ :=
        mul_le_mul_of_nonneg_left hη hs1_pos.le
      have hxy_le : ‖xy‖ ≤ hs1 * η0 / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hs1_ge_Mxy (half_pos hη0pos).le
        have hleft : Mray * ‖xy‖ * (η0 / 2) = ‖xy‖ := by
          dsimp [Mray]
          field_simp [hη0pos.ne']
        rw [hleft] at hmul
        calc ‖xy‖ ≤ hs1 * (η0 / 2) := hmul
          _ = hs1 * η0 / 2 := by ring
      change hs1 * η0 / 2 ≤
        ⟪chartDiskOutwardNormal i.1 q, tau • xy + hs1 • dir⟫_ℝ
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linarith only [h1, h2, hxy_le]
    have hnorm_sq : ‖h‖ ^ 2 ≤ 4 * hs1 ^ 2 := by
      have hle := hseg2_norm_le tau htau
      have hsq := pow_le_pow_left₀ (norm_nonneg h) hle 2
      have hrhs : (2 * hs1) ^ 2 = 4 * hs1 ^ 2 := by ring
      rw [hrhs] at hsq
      exact hsq
    have hquad : C i hi * ‖h‖ ^ 2 ≤ C i hi * (4 * hs1 ^ 2) :=
      mul_le_mul_of_nonneg_left hnorm_sq (hC i hi)
    have hlin_lower : i.2 * vnorm i hi * η0 * hs1 ≤
        2 * i.2 * vnorm i hi * ⟪chartDiskOutwardNormal i.1 q, h⟫_ℝ := by
      have hcoef : 0 ≤ 2 * i.2 * vnorm i hi := by
        have hr_i : 0 < i.2 := (hvalid i (hAsub i hi).1).1
        have hvn_i : 0 < vnorm i hi := hvn i hi
        positivity
      have hthis := mul_le_mul_of_nonneg_left hinner_ge hcoef
      have heq : i.2 * vnorm i hi * η0 * hs1 =
          (2 * i.2 * vnorm i hi) * (hs1 * η0 / 2) := by ring
      rw [heq]
      exact hthis
    have hbase : 0 < i.2 * vnorm i hi * η0 * hs1 -
        4 * C i hi * hs1 ^ 2 := by
      have hsub : 0 < i.2 * vnorm i hi * η0 - 4 * C i hi * hs1 := by
        linarith only [hCs i hi]
      have hpos := mul_pos hs1_pos hsub
      have heq : hs1 * (i.2 * vnorm i hi * η0 - 4 * C i hi * hs1) =
          i.2 * vnorm i hi * η0 * hs1 - 4 * C i hi * hs1 ^ 2 := by ring
      rw [heq] at hpos
      exact hpos
    linarith only [hlow, hquad, hlin_lower, hbase]
  refine ⟨R, hRpos, hclosedR, ?_⟩
  intro t ht0 htle
  let m : ℝ := min hs1 t
  let M : ℝ := max hs1 t
  have hmpos : 0 < m := lt_min hs1_pos ht0
  have hMle : M ≤ R / 4 := max_le (le_of_lt hs1_lt_R4) htle
  have hray_norm : ∀ r ∈ Icc m M, ‖r • dir‖ < R := by
    intro r hr
    have hrpos : 0 < r := lt_of_lt_of_le hmpos hr.1
    have hrle : r ≤ R / 4 := le_trans hr.2 hMle
    have hnorm : ‖r • dir‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, hdir, mul_one]
    rw [hnorm]
    linarith only [hrle, hRpos]
  have hray_phi : ∀ (i : X × ℝ) (hi : i ∈ A), ∀ r ∈ Icc m M,
      0 < phi i (r • dir) := by
    intro i hi r hr
    have hrpos : 0 < r := lt_of_lt_of_le hmpos hr.1
    have hrleR4 : r ≤ R / 4 := le_trans hr.2 hMle
    have hrleR : r ≤ R := by linarith only [hrleR4, hRpos]
    have hnorm_eq : ‖r • dir‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, hdir, mul_one]
    have hlow := taylor_lower i hi (r • dir) (by rw [hnorm_eq]; exact hrleR)
    have hinner_ge : r * η0 ≤
        ⟪chartDiskOutwardNormal i.1 q, r • dir⟫_ℝ := by
      rw [real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (hηge ⟨i, hi⟩) hrpos.le
    have hCsr : C i hi * r < 2 * i.2 * vnorm i hi * η0 := by
      by_cases hC0 : C i hi = 0
      · have hzero : C i hi * r = 0 := by rw [hC0]; ring
        rw [hzero]
        have hr_i : 0 < i.2 := (hvalid i (hAsub i hi).1).1
        have hvn_i : 0 < vnorm i hi := hvn i hi
        positivity
      · have hCpos : 0 < C i hi := lt_of_le_of_ne (hC i hi) (Ne.symm hC0)
        have hrκ : r ≤ κ ⟨i, hi⟩ :=
          le_trans hrleR4 (le_trans (by linarith only [hRpos]) (hRle_κ ⟨i, hi⟩))
        have h3 : C i hi * r ≤ C i hi * κ ⟨i, hi⟩ :=
          mul_le_mul_of_nonneg_left hrκ (hC i hi)
        have h4 := hCκ_lt i hi
        have h5 : i.2 * vnorm i hi * η0 / 2 < 2 * i.2 * vnorm i hi * η0 := by
          have hr_i : 0 < i.2 := (hvalid i (hAsub i hi).1).1
          have hvn_i : 0 < vnorm i hi := hvn i hi
          have hapos : 0 < i.2 * vnorm i hi * η0 := by positivity
          linarith only [hapos]
        linarith only [h3, h4, h5]
    have hnorm_sq : ‖r • dir‖ ^ 2 = r ^ 2 := by rw [hnorm_eq]
    rw [hnorm_sq] at hlow
    have hcoef : 0 ≤ 2 * i.2 * vnorm i hi := by
      have hr_i : 0 < i.2 := (hvalid i (hAsub i hi).1).1
      have hvn_i : 0 < vnorm i hi := hvn i hi
      positivity
    have hlin_lower : 2 * i.2 * vnorm i hi * (r * η0) ≤
        2 * i.2 * vnorm i hi * ⟪chartDiskOutwardNormal i.1 q, r • dir⟫_ℝ :=
      mul_le_mul_of_nonneg_left hinner_ge hcoef
    have hsub : 0 < 2 * i.2 * vnorm i hi * η0 - C i hi * r := by
      linarith only [hCsr]
    have hbase := mul_pos hrpos hsub
    have hbase' : 0 < 2 * i.2 * vnorm i hi * (r * η0) - C i hi * r ^ 2 := by
      have heq : r * (2 * i.2 * vnorm i hi * η0 - C i hi * r) =
          2 * i.2 * vnorm i hi * (r * η0) - C i hi * r ^ 2 := by ring
      rw [heq] at hbase
      exact hbase
    linarith only [hlow, hlin_lower, hbase']
  let S1 : Set X := (fun u : ℝ => H (xy + u • dir)) '' Icc sy hs1
  let S2 : Set X := (fun tau : ℝ => H (tau • xy + hs1 • dir)) '' Icc (0 : ℝ) 1
  let S3 : Set X := (fun r : ℝ => H (r • dir)) '' Icc m M
  let S : Set X := (S1 ∪ S2) ∪ S3
  have h1cont : ContinuousOn (fun u : ℝ => H (xy + u • dir)) (Icc sy hs1) := by
    refine hHcont.comp ?_ ?_
    · fun_prop
    · intro u hu
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt (hseg1_norm_lt u hu)
  have h2cont : ContinuousOn (fun tau : ℝ => H (tau • xy + hs1 • dir))
      (Icc (0 : ℝ) 1) := by
    refine hHcont.comp ?_ ?_
    · fun_prop
    · intro tau htau
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt (hseg2_norm_lt tau htau)
  have h3cont : ContinuousOn (fun r : ℝ => H (r • dir)) (Icc m M) := by
    refine hHcont.comp ?_ ?_
    · fun_prop
    · intro r hr
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt (hray_norm r hr)
  have hS1pre : IsPreconnected S1 := isPreconnected_Icc.image _ h1cont
  have hS2pre : IsPreconnected S2 := isPreconnected_Icc.image _ h2cont
  have hS3pre : IsPreconnected S3 := isPreconnected_Icc.image _ h3cont
  have h12 : (S1 ∩ S2).Nonempty := by
    refine ⟨H (xy + hs1 • dir), ?_, ?_⟩
    · exact ⟨hs1, ⟨hsy_le_s1, le_rfl⟩, rfl⟩
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      simp
  have h23 : (S2 ∩ S3).Nonempty := by
    refine ⟨H (hs1 • dir), ?_, ?_⟩
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp
    · refine ⟨hs1, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩
  have hSpre : IsPreconnected S :=
    (hS1pre.union' h12 hS2pre).union' (by
      rcases h23 with ⟨p, hp2, hp3⟩
      exact ⟨p, Or.inr hp2, hp3⟩) hS3pre
  have hSsub : S ⊆ (closure U)ᶜ := by
    rintro p ((hp1 | hp2) | hp3)
    · rcases hp1 with ⟨u, hu, rfl⟩
      exact hnotcl (xy + u • dir) (hseg1_norm_lt u hu)
        (fun i hi => hseg1_phi i hi u hu)
    · rcases hp2 with ⟨tau, htau, rfl⟩
      exact hnotcl (tau • xy + hs1 • dir) (hseg2_norm_lt tau htau)
        (fun i hi => hseg2_phi i hi tau htau)
    · rcases hp3 with ⟨r, hr, rfl⟩
      exact hnotcl (r • dir) (hray_norm r hr)
        (fun i hi => hray_phi i hi r hr)
  have hyS : y ∈ S := by
    refine Or.inl (Or.inl ⟨sy, ⟨le_rfl, hsy_le_s1⟩, ?_⟩)
    exact hy_eq_H.symm
  have htS : H (t • dir) ∈ S := by
    refine Or.inr ⟨t, ⟨?_, ?_⟩, rfl⟩
    · exact min_le_right _ _
    · exact le_max_right _ _
  have hSsubC : S ⊆ connectedComponentIn (closure U)ᶜ y :=
    hSpre.subset_connectedComponentIn hyS hSsub
  have htC : H (t • dir) ∈ connectedComponentIn (closure U)ᶜ y := hSsubC htS
  have hcomp_eq : connectedComponentIn (closure U)ᶜ y =
      connectedComponentIn (closure U)ᶜ y0 :=
    (connectedComponentIn_eq hyCset).symm
  have htCset : H (t • dir) ∈ Cset := by
    dsimp [Cset]
    rw [← hcomp_eq]
    exact htC
  have hCset_unb : Cset ∈ unboundedComplementaryComponents U := by
    refine ⟨⟨y0, hy0F, ?_⟩, ?_⟩
    · rfl
    · rw [← hCeq]
      exact hCunb
  have hCset_sub_core_compl : Cset ⊆ (holeFilledCore U)ᶜ := by
    intro p hp hcore
    rw [holeFilledCore] at hcore
    exact hcore.2 (Set.mem_iUnion₂.mpr ⟨Cset, hCset_unb, subset_closure hp⟩)
  have hΩ_sub_core : Ω ⊆ holeFilledCore U := by
    dsimp [Ω, holeFilledDomain]
    exact connectedComponentIn_subset _ _
  have hCset_sub_Ω_compl : Cset ⊆ Ωᶜ := by
    intro p hp hΩp
    exact hCset_sub_core_compl hp (hΩ_sub_core hΩp)
  have hCsetopen : IsOpen Cset := by
    rw [← hCeq]
    exact hCopen
  intro hclΩ
  obtain ⟨z, hzC, hzΩ⟩ := mem_closure_iff.mp hclΩ Cset hCsetopen htCset
  exact hCset_sub_Ω_compl hzC hzΩ



/-- A proper finite chart-disk family with no antipodal outward normals has a local barrier
witness at every frontier point that is not in the hole-filled domain. -/
theorem localBarrierWitness_of_chartDiskFamily
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [LocallyConnectedSpace X]
    {s : Finset (X × ℝ)} {p₀ q : X}
    (hvalid : IsProperChartDiskFamily s)
    (hnoanti : ChartDiskFamilyNoAntipodal s)
    (hconn : IsPreconnected (chartDiskFamilySet s))
    (hp₀ : p₀ ∈ chartDiskFamilySet s)
    (hfin : (unboundedComplementaryComponents (chartDiskFamilySet s)).Finite)
    (hq : q ∈ frontier (chartDiskFamilySet s))
    (hqnot : q ∉ holeFilledDomain (chartDiskFamilySet s) p₀) :
    LocalBarrierWitness (holeFilledDomain (chartDiskFamilySet s) p₀) q := by
  classical
  let A : Finset (X × ℝ) :=
    s.filter (fun i => q ∈ frontier (perronChartDisk i.1 i.2))
  have hAsub : ∀ i ∈ A, i ∈ s ∧ q ∈ frontier (perronChartDisk i.1 i.2) := by
    intro i hi
    exact Finset.mem_filter.mp hi
  have hAcover : ∀ i ∈ s, q ∈ frontier (perronChartDisk i.1 i.2) → i ∈ A := by
    intro i hi hqfr
    exact Finset.mem_filter.mpr ⟨hi, hqfr⟩
  have hAne : A.Nonempty := by
    rcases frontier_chartDiskFamilySet_subset_iUnion hq with ⟨i, hi, hqfr⟩
    exact ⟨i, hAcover i hi hqfr⟩
  have hdata : ∀ (i : X × ℝ) (hi : i ∈ A),
      ∃ δ vnorm C Ld : ℝ,
        0 < δ ∧ 0 < vnorm ∧ 0 ≤ C ∧ 0 ≤ Ld ∧
        ‖chartDiskOutwardNormal i.1 q‖ = 1 ∧
        vnorm = ‖deriv (fun w => extChartAt 𝓘(ℂ) i.1
          ((extChartAt 𝓘(ℂ) q).symm w)) (extChartAt 𝓘(ℂ) q q)‖ ∧
        Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ ⊆ (extChartAt 𝓘(ℂ) q).target ∧
        (∀ z ∈ Metric.closedBall (extChartAt 𝓘(ℂ) q q) δ,
          ‖deriv (fun w => extChartAt 𝓘(ℂ) i.1
              ((extChartAt 𝓘(ℂ) q).symm w)) z -
            deriv (fun w => extChartAt 𝓘(ℂ) i.1
              ((extChartAt 𝓘(ℂ) q).symm w)) (extChartAt 𝓘(ℂ) q q)‖ ≤
            Ld * ‖z - extChartAt 𝓘(ℂ) q q‖) ∧
        (∀ p ∈ closure (perronChartDisk q δ),
          |‖extChartAt 𝓘(ℂ) i.1 p - extChartAt 𝓘(ℂ) i.1 i.1‖ ^ 2 - i.2 ^ 2 -
            2 * i.2 * vnorm *
              ((extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q).re *
                  (chartDiskOutwardNormal i.1 q).re +
               (extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q).im *
                  (chartDiskOutwardNormal i.1 q).im)| ≤
            C * ‖extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q‖ ^ 2) := by
    intro i hi
    rcases hAsub i hi with ⟨his, hqfr⟩
    rcases hvalid i his with ⟨hr, hclosed⟩
    obtain ⟨δ, hδ, vnorm, hvn, C, hC, Ld, hLd, hunit, hvn_eq, hclosedδ, hderiv, habs⟩ :=
      local_norm_sq_abs_of_chart_transition hr hclosed hqfr
    exact ⟨δ, vnorm, C, Ld, hδ, hvn, hC, hLd, hunit, hvn_eq, hclosedδ, hderiv, habs⟩
  choose δ vnorm C Ld hprops using hdata
  have hδ : ∀ (i : X × ℝ) (hi : i ∈ A), 0 < δ i hi := fun i hi => (hprops i hi).1
  have hvn : ∀ (i : X × ℝ) (hi : i ∈ A), 0 < vnorm i hi := fun i hi => (hprops i hi).2.1
  have hC : ∀ (i : X × ℝ) (hi : i ∈ A), 0 ≤ C i hi := fun i hi => (hprops i hi).2.2.1
  have hLd : ∀ (i : X × ℝ) (hi : i ∈ A), 0 ≤ Ld i hi := fun i hi => (hprops i hi).2.2.2.1
  have hunit : ∀ (i : X × ℝ) (hi : i ∈ A), ‖chartDiskOutwardNormal i.1 q‖ = 1 :=
    fun i hi => (hprops i hi).2.2.2.2.1
  have hvn_eq : ∀ (i : X × ℝ) (hi : i ∈ A), vnorm i hi =
      ‖deriv (fun w => extChartAt 𝓘(ℂ) i.1
        ((extChartAt 𝓘(ℂ) q).symm w)) (extChartAt 𝓘(ℂ) q q)‖ :=
    fun i hi => (hprops i hi).2.2.2.2.2.1
  have hclosedδ : ∀ (i : X × ℝ) (hi : i ∈ A),
      Metric.closedBall (extChartAt 𝓘(ℂ) q q) (δ i hi) ⊆
      (extChartAt 𝓘(ℂ) q).target :=
    fun i hi => (hprops i hi).2.2.2.2.2.2.1
  have hderiv : ∀ (i : X × ℝ) (hi : i ∈ A) z,
      z ∈ Metric.closedBall (extChartAt 𝓘(ℂ) q q) (δ i hi) →
      ‖deriv (fun w => extChartAt 𝓘(ℂ) i.1
          ((extChartAt 𝓘(ℂ) q).symm w)) z -
        deriv (fun w => extChartAt 𝓘(ℂ) i.1
          ((extChartAt 𝓘(ℂ) q).symm w)) (extChartAt 𝓘(ℂ) q q)‖ ≤
        Ld i hi * ‖z - extChartAt 𝓘(ℂ) q q‖ :=
    fun i hi => (hprops i hi).2.2.2.2.2.2.2.1
  have habs : ∀ i (hi : i ∈ A) p, p ∈ closure (perronChartDisk q (δ i hi)) →
      |‖extChartAt 𝓘(ℂ) i.1 p - extChartAt 𝓘(ℂ) i.1 i.1‖ ^ 2 - i.2 ^ 2 -
        2 * i.2 * vnorm i hi *
          ((extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q).re *
              (chartDiskOutwardNormal i.1 q).re +
           (extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q).im *
              (chartDiskOutwardNormal i.1 q).im)| ≤
        C i hi * ‖extChartAt 𝓘(ℂ) q p - extChartAt 𝓘(ℂ) q q‖ ^ 2 :=
    fun i hi => (hprops i hi).2.2.2.2.2.2.2.2
  let ι := { i : X × ℝ // i ∈ A }
  have hιne : Nonempty ι := by
    rcases hAne with ⟨i, hi⟩
    exact ⟨⟨i, hi⟩⟩
  let u : ι → ℂ := fun i => chartDiskOutwardNormal i.val.1 q
  have hu : ∀ i : ι, ‖u i‖ = 1 := fun i => hunit i.val i.2
  rcases sphere_dichotomy u hu with hanti | ⟨dir, hdir, hdirpos⟩ | ⟨η, hη, hneg⟩
  · exfalso
    rcases hanti with ⟨i, j, hij⟩
    by_cases hsame : i = j
    · subst j
      have hneg_eq : u i = - u i := by simpa using hij
      have hsum : u i + u i = 0 := by
        calc u i + u i = u i + (- u i) := by rw [← hneg_eq]
          _ = 0 := by ring
      have h2 : (2 : ℂ) * u i = 0 := by
        rw [two_mul]
        exact hsum
      have h0 : u i = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
      have hnorm := hu i
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    · have hne_val : i.val ≠ j.val := fun h => hsame (Subtype.ext h)
      exact (hnoanti i.val (hAsub i.val i.2).1 j.val (hAsub j.val j.2).1 hne_val q
        ⟨(hAsub i.val i.2).2, (hAsub j.val j.2).2⟩) hij
  · have hdirpos' : ∀ (i : X × ℝ) (hi : i ∈ A),
        0 < ⟪chartDiskOutwardNormal i.1 q, dir⟫_ℝ :=
      fun i hi => hdirpos ⟨i, hi⟩
    obtain ⟨R, hRpos, hclosedR, hray⟩ :=
      ray_not_mem_closure_holeFilledDomain_of_commonPositive
        hvalid hconn hp₀ hfin hq hqnot hAsub hAne hAcover
        δ hδ vnorm hvn C hC Ld hLd hunit hvn_eq hclosedδ hderiv habs
        hdir hdirpos'
    have hR4pos : 0 < R / 4 := by positivity
    have hclosedR4 : Metric.closedBall (extChartAt 𝓘(ℂ) q q) (R / 4) ⊆
        (extChartAt 𝓘(ℂ) q).target :=
      (Metric.closedBall_subset_closedBall (by linarith only [hRpos])).trans hclosedR
    have hray' : ∀ t : ℝ, 0 < t → t ≤ R / 4 →
        (extChartAt 𝓘(ℂ) q).symm (extChartAt 𝓘(ℂ) q q + t • dir) ∉
          closure (holeFilledDomain (chartDiskFamilySet s) p₀) :=
      fun t ht htle => hray t ht htle
    obtain ⟨δ', _hδ'pos, hrot⟩ :=
      rotatedSlitBarrierWitness_of_ray_not_closure hdir hR4pos hclosedR4 hqnot hray'
    exact ⟨δ', Or.inr (Or.inr hrot)⟩
  · exfalso
    have hneg' : ∀ dir : ℂ, ‖dir‖ = 1 →
        ∃ i ∈ A, ⟪chartDiskOutwardNormal i.1 q, dir⟫_ℝ ≤ -η := by
      intro dir hdirnorm
      obtain ⟨i, hi⟩ := hneg dir hdirnorm
      exact ⟨i.val, i.2, hi⟩
    obtain ⟨R, hRpos, hclosedR, hballsub⟩ :=
      punctured_chartDisk_subset_of_uniform_negative hvalid hAsub hAne hη hneg'
        δ hδ vnorm hvn C hC habs
    have hqΩ : q ∈ holeFilledDomain (chartDiskFamilySet s) p₀ :=
      mem_holeFilledDomain_of_frontier_punctured_ball
        (isOpen_chartDiskFamilySet s) hq hconn hp₀ hRpos hclosedR hballsub
    exact hqnot hqΩ


lemma circleMap_analyticAt (c : ℂ) (r t0 : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => circleMap c r t) t0 := by
  have hlin : AnalyticAt ℝ (fun t : ℝ => (t : ℂ) * Complex.I) t0 := by
    have h1 : AnalyticAt ℝ (fun t : ℝ => (t : ℂ)) t0 :=
      Complex.ofRealCLM.analyticAt t0
    exact h1.mul analyticAt_const
  have hexp : AnalyticAt ℝ (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) t0 := by
    refine (analyticAt_cexp (z := ((t0 : ℂ) * Complex.I))).restrictScalars (𝕜 := ℝ) |>.comp
      (f := fun t : ℝ => (t : ℂ) * Complex.I) hlin
  unfold circleMap
  exact analyticAt_const.add (analyticAt_const.mul hexp)

lemma circleMap_hasDerivAt (c : ℂ) (r t0 : ℝ) :
    HasDerivAt (fun t : ℝ => circleMap c r t)
      (r * (Complex.exp ((t0 : ℂ) * Complex.I) * Complex.I)) t0 := by
  have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t0)).mul_const Complex.I
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      (Complex.exp ((t0 : ℂ) * Complex.I) * Complex.I) t0 :=
    (Complex.hasDerivAt_exp _).comp t0 hlin
  unfold circleMap
  have := (hexp.const_mul (r:ℂ)).const_add c
  simpa [mul_assoc] using this

def diskTangencyFunction {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (j : X × ℝ) (p : X) : ℝ → ℝ :=
  fun t => ‖extChartAt 𝓘(ℂ) p
      ((extChartAt 𝓘(ℂ) j.1).symm
        (circleMap (extChartAt 𝓘(ℂ) j.1 j.1) j.2 t)) -
      extChartAt 𝓘(ℂ) p p‖ ^ 2

def diskTangencyDomain {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (j : X × ℝ) (p : X) : Set ℝ :=
  {t : ℝ | circleMap (extChartAt 𝓘(ℂ) j.1 j.1) j.2 t ∈
      (extChartAt 𝓘(ℂ) j.1).target ∧
    (extChartAt 𝓘(ℂ) j.1).symm
      (circleMap (extChartAt 𝓘(ℂ) j.1 j.1) j.2 t) ∈
      (extChartAt 𝓘(ℂ) p).source}

lemma diskTangencyDomain_open {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (j : X × ℝ) (p : X) :
    IsOpen (diskTangencyDomain j p) := by
  classical
  set ej := extChartAt 𝓘(ℂ) j.1 with hej
  set ep := extChartAt 𝓘(ℂ) p with hep
  have hset : IsOpen (ej.target ∩ ej.symm ⁻¹' ep.source) := by
    exact (continuousOn_extChartAt_symm j.1).isOpen_inter_preimage
      (isOpen_extChartAt_target j.1) (isOpen_extChartAt_source p)
  have hcont : Continuous (fun t : ℝ => circleMap (ej j.1) j.2 t) := by
    unfold circleMap
    have h1 : Continuous (fun t : ℝ => (t : ℂ) * Complex.I) := by fun_prop
    have h2 : Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp h1
    fun_prop
  have hpre : diskTangencyDomain j p =
      (fun t : ℝ => circleMap (ej j.1) j.2 t) ⁻¹' (ej.target ∩ ej.symm ⁻¹' ep.source) := by
    ext t
    simp [diskTangencyDomain, ej, ep]
  rw [hpre]
  exact hset.preimage hcont

lemma diskTangencyFunction_analyticOn {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (j : X × ℝ) (p : X) :
    AnalyticOnNhd ℝ (diskTangencyFunction j p) (diskTangencyDomain j p) := by
  classical
  intro t0 ht0
  set ej := extChartAt 𝓘(ℂ) j.1 with hej
  set ep := extChartAt 𝓘(ℂ) p with hep
  set c := ej j.1 with hc
  set cp := ep p with hcp
  set z : ℝ → ℂ := fun t => circleMap c j.2 t with hz
  have hzana : AnalyticAt ℝ z t0 := by
    rw [hz]
    exact circleMap_analyticAt c j.2 t0
  have hz0_tgt : z t0 ∈ ej.target := ht0.1
  have hz0_src : ej.symm (z t0) ∈ ep.source := ht0.2
  let T : ℂ → ℂ := fun w => ep (ej.symm w)
  have hWopen : IsOpen (ej.target ∩ ej.symm ⁻¹' ep.source) :=
    (continuousOn_extChartAt_symm j.1).isOpen_inter_preimage
      (isOpen_extChartAt_target j.1) (isOpen_extChartAt_source p)
  have hTdiff : DifferentiableOn ℂ T (ej.target ∩ ej.symm ⁻¹' ep.source) := by
    intro w hw
    exact (differentiableAt_extChartAt_comp_symm p j.1 hw.1 hw.2).differentiableWithinAt
  have hTana : AnalyticAt ℂ T (z t0) :=
    hTdiff.analyticAt (hWopen.mem_nhds ⟨hz0_tgt, hz0_src⟩)
  have hT_comp : AnalyticAt ℝ (fun t => T (z t)) t0 := by
    have hTa : AnalyticAt ℝ T (z t0) := hTana.restrictScalars (𝕜 := ℝ)
    exact hTa.comp hzana
  have hg : AnalyticAt ℝ (fun t => T (z t) - cp) t0 :=
    hT_comp.sub analyticAt_const
  have hre : AnalyticAt ℝ (fun t => (T (z t) - cp).re) t0 := by
    have := (Complex.reCLM.analyticAt (T (z t0) - cp)).comp
      (f := fun t => T (z t) - cp) hg
    simpa [Function.comp_def, Complex.reCLM_apply] using this
  have him : AnalyticAt ℝ (fun t => (T (z t) - cp).im) t0 := by
    have := (Complex.imCLM.analyticAt (T (z t0) - cp)).comp
      (f := fun t => T (z t) - cp) hg
    simpa [Function.comp_def, Complex.imCLM_apply] using this
  have hsum : AnalyticAt ℝ (fun t => (T (z t) - cp).re ^ 2 +
      (T (z t) - cp).im ^ 2) t0 := hre.pow 2 |>.add (him.pow 2)
  have hfun_eq : (fun t => ‖T (z t) - cp‖ ^ 2) =
      fun t => (T (z t) - cp).re ^ 2 + (T (z t) - cp).im ^ 2 := by
    funext t
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hfinal : AnalyticAt ℝ (fun t => ‖T (z t) - cp‖ ^ 2) t0 := by
    rw [hfun_eq]
    exact hsum
  change AnalyticAt ℝ (fun t => ‖T (z t) - cp‖ ^ 2) t0
  exact hfinal

lemma complex_smul_one_apply (a b : ℂ) :
    ((a • (1 : ℂ →L[ℝ] ℂ)) b) = a * b := by
  simp

lemma diskTangencyFunction_hasDerivAt
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (j : X × ℝ) (p : X) {t0 : ℝ}
    (ht0 : t0 ∈ diskTangencyDomain j p) :
    HasDerivAt (diskTangencyFunction j p)
      (2 * ⟪extChartAt 𝓘(ℂ) p ((extChartAt 𝓘(ℂ) j.1).symm
          (circleMap (extChartAt 𝓘(ℂ) j.1 j.1) j.2 t0)) - extChartAt 𝓘(ℂ) p p,
        deriv (fun w => extChartAt 𝓘(ℂ) p ((extChartAt 𝓘(ℂ) j.1).symm w))
          (circleMap (extChartAt 𝓘(ℂ) j.1 j.1) j.2 t0) *
        (j.2 * (Complex.exp (((t0 : ℝ) : ℂ) * Complex.I) * Complex.I))⟫_ℝ) t0 := by
  classical
  set ej := extChartAt 𝓘(ℂ) j.1 with hej
  set ep := extChartAt 𝓘(ℂ) p with hep
  set c := ej j.1 with hc
  set cp := ep p with hcp
  set z : ℝ → ℂ := fun t => circleMap c j.2 t with hz
  let T : ℂ → ℂ := fun w => ep (ej.symm w)
  have hzderiv : HasDerivAt z
      (j.2 * (Complex.exp (((t0 : ℝ) : ℂ) * Complex.I) * Complex.I)) t0 := by
    rw [hz]
    simpa using circleMap_hasDerivAt c j.2 t0
  have hTdiff : DifferentiableAt ℂ T (z t0) := by
    exact differentiableAt_extChartAt_comp_symm p j.1 ht0.1 ht0.2
  have hTderivC : HasDerivAt T (deriv T (z t0)) (z t0) :=
    hTdiff.hasDerivAt
  have hTfderiv : HasFDerivAt T (deriv T (z t0) • (1 : ℂ →L[ℝ] ℂ)) (z t0) :=
    hTderivC.complexToReal_fderiv
  have hcomp := hTfderiv.comp_hasDerivAt t0 hzderiv
  have hcomp' : HasDerivAt (fun t => T (z t))
      (deriv T (z t0) *
        (j.2 * (Complex.exp (((t0 : ℝ) : ℂ) * Complex.I) * Complex.I))) t0 := by
    simpa [Function.comp_def, complex_smul_one_apply] using hcomp
  have hg := hcomp'.sub_const cp
  have hnorm := hg.norm_sq
  change HasDerivAt (fun t => ‖T (z t) - cp‖ ^ 2)
    (2 * ⟪T (z t0) - cp,
      deriv T (z t0) *
        (j.2 * (Complex.exp (((t0 : ℝ) : ℂ) * Complex.I) * Complex.I))⟫_ℝ) t0 at hnorm
  change HasDerivAt (fun t => ‖T (z t) - cp‖ ^ 2)
    (2 * ⟪T (z t0) - cp,
      deriv T (z t0) *
        (j.2 * (Complex.exp (((t0 : ℝ) : ℂ) * Complex.I) * Complex.I))⟫_ℝ) t0
  exact hnorm

lemma exists_circleMap_eq_of_norm_sub {c z : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : ‖z - c‖ = r) : ∃ t : ℝ, circleMap c r t = z := by
  classical
  let u : ℂ := (r : ℂ)⁻¹ * (z - c)
  have hunorm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, hz]
    field_simp [hr.ne']
  let uc : Circle := ⟨u, by simpa [Submonoid.unitSphere] using hunorm⟩
  obtain ⟨t, ht⟩ := Circle.exp_surjective uc
  refine ⟨t, ?_⟩
  have htval : Complex.exp ((t : ℝ) * Complex.I) = u := by
    have h1 : ((Circle.exp t : Circle) : ℂ) = u :=
      congrArg (fun x : Circle => (x : ℂ)) ht
    rw [← h1]
    rfl
  unfold circleMap
  rw [htval]
  dsimp [u]
  field_simp [hr.ne']
  ring

lemma deriv_transition_comp_eq
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    (j p q : X) (hqj : q ∈ (extChartAt 𝓘(ℂ) j).source)
    (hqp : q ∈ (extChartAt 𝓘(ℂ) p).source) :
    let ej := extChartAt 𝓘(ℂ) j
    let ep := extChartAt 𝓘(ℂ) p
    let eq := extChartAt 𝓘(ℂ) q
    deriv (fun w => ep (eq.symm w)) (eq q) =
      deriv (fun z => ep (ej.symm z)) (ej q) *
        deriv (fun w => ej (eq.symm w)) (eq q) := by
  classical
  intro ej ep eq
  let w0 : ℂ := eq q
  let S : ℂ → ℂ := fun w => ej (eq.symm w)
  let T : ℂ → ℂ := fun z => ep (ej.symm z)
  let V : ℂ → ℂ := fun w => ep (eq.symm w)
  have hqeq_src : q ∈ eq.source := mem_extChartAt_source q
  have hw0_tgt : w0 ∈ eq.target := mem_extChartAt_target q
  have hw0_symm : eq.symm w0 = q := eq.left_inv hqeq_src
  have hz0_tgt : ej q ∈ ej.target := ej.map_source hqj
  have hsrcj : eq.symm w0 ∈ ej.source := by
    rw [hw0_symm]
    exact hqj
  have hsrcp : eq.symm w0 ∈ ep.source := by
    rw [hw0_symm]
    exact hqp
  have hSw0 : S w0 = ej q := by
    dsimp [S]
    rw [hw0_symm]
  have hS : DifferentiableAt ℂ S w0 :=
    differentiableAt_extChartAt_comp_symm j q hw0_tgt hsrcj
  have hT : DifferentiableAt ℂ T (S w0) := by
    have hzt : S w0 ∈ ej.target := by
      rw [hSw0]
      exact hz0_tgt
    have hsymm : ej.symm (S w0) = q := by
      rw [hSw0]
      exact ej.left_inv hqj
    have hsrc : ej.symm (S w0) ∈ ep.source := by
      rw [hsymm]
      exact hqp
    exact differentiableAt_extChartAt_comp_symm p j hzt hsrc
  have hV : DifferentiableAt ℂ V w0 :=
    differentiableAt_extChartAt_comp_symm p q hw0_tgt hsrcp
  have hWopen : IsOpen (eq.target ∩ eq.symm ⁻¹' (ej.source ∩ ep.source)) :=
    (continuousOn_extChartAt_symm q).isOpen_inter_preimage
      (isOpen_extChartAt_target q)
      ((isOpen_extChartAt_source j).inter (isOpen_extChartAt_source p))
  have hw0W : w0 ∈ eq.target ∩ eq.symm ⁻¹' (ej.source ∩ ep.source) := by
    refine ⟨hw0_tgt, ?_⟩
    simpa [hw0_symm] using ⟨hqj, hqp⟩
  have hcomp_eq : V =ᶠ[𝓝 w0] T ∘ S := by
    filter_upwards [hWopen.mem_nhds hw0W] with w hw
    have hwT : w ∈ eq.target := hw.1
    have hwsrc : eq.symm w ∈ ej.source := hw.2.1
    have hwsrcp : eq.symm w ∈ ep.source := hw.2.2
    dsimp [V, T, S]
    rw [ej.left_inv hwsrc]
  have h1 : deriv V w0 = deriv (T ∘ S) w0 := hcomp_eq.deriv_eq
  have h2 : deriv (T ∘ S) w0 = deriv T (S w0) * deriv S w0 :=
    deriv_comp (h := S) (x := w0) hT hS
  calc
    deriv V w0 = deriv (T ∘ S) w0 := h1
    _ = deriv T (S w0) * deriv S w0 := h2
    _ = deriv T (ej q) * deriv S w0 := by rw [hSw0]

lemma inner_mul_ofReal_right (w z : ℂ) (a : ℝ) :
    ⟪w, (a : ℂ) * z⟫_ℝ = a * ⟪w, z⟫_ℝ := by
  rw [Complex.inner, Complex.inner]
  simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

lemma inner_self_mul_I (w : ℂ) : ⟪w, w * Complex.I⟫_ℝ = 0 := by
  rw [Complex.inner]
  simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

lemma exists_critical_of_parallel_normals
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {j : X × ℝ} {p : X} {r : ℝ} {q : X}
    (hj : 0 < j.2) (hr : 0 < r)
    (hclosedj : Metric.closedBall (extChartAt 𝓘(ℂ) j.1 j.1) j.2 ⊆
      (extChartAt 𝓘(ℂ) j.1).target)
    (hclosedp : Metric.closedBall (extChartAt 𝓘(ℂ) p p) r ⊆
      (extChartAt 𝓘(ℂ) p).target)
    (hqj : q ∈ frontier (perronChartDisk j.1 j.2))
    (hqp : q ∈ frontier (perronChartDisk p r))
    (hpar : chartDiskOutwardNormal j.1 q = chartDiskOutwardNormal p q ∨
      chartDiskOutwardNormal j.1 q = - chartDiskOutwardNormal p q) :
    ∃ t0 : ℝ, t0 ∈ diskTangencyDomain j p ∧
      circleMap (extChartAt 𝓘(ℂ) j.1 j.1) j.2 t0 = extChartAt 𝓘(ℂ) j.1 q ∧
      diskTangencyFunction j p t0 = r ^ 2 ∧
      deriv (diskTangencyFunction j p) t0 = 0 := by
  classical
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
  have hz0_eq_circle : ∃ t0 : ℝ, circleMap c j.2 t0 = z0 := by
    apply exists_circleMap_eq_of_norm_sub hj
    simpa [z0, c, ej] using
      norm_extChartAt_sub_eq_of_mem_frontier_perronChartDisk hj hclosedj hqj
  obtain ⟨t0, ht0c⟩ := hz0_eq_circle
  have hz0_tgt : z0 ∈ ej.target := ej.map_source hqsrcj
  have hz0_symm : ej.symm z0 = q := ej.left_inv hqsrcj
  have ht0dom : t0 ∈ diskTangencyDomain j p := by
    refine ⟨?_, ?_⟩
    · change circleMap c j.2 t0 ∈ ej.target
      rw [ht0c]
      exact hz0_tgt
    · change ej.symm (circleMap c j.2 t0) ∈ ep.source
      rw [ht0c, hz0_symm]
      exact hqsrcp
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
  have hAj_ne : Aj ≠ 0 := by
    dsimp [Aj]
    have hnormpos : 0 < ‖vj‖ := norm_pos_iff.mpr hvj_ne
    have hconj_ne : (starRingEnd ℂ) vj ≠ 0 := by
      intro hzero
      apply hvj_ne
      have h2 := congrArg (starRingEnd ℂ) hzero
      simpa using h2
    exact div_ne_zero hconj_ne (by exact_mod_cast hnormpos.ne')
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
  -- sign relation between the outward normals gives wj = ± BT * (j.2 / r) * wp
  have hsign_w : (wj = BT * ((j.2 : ℂ) / (r : ℂ)) * wp) ∨
      (wj = - (BT * ((j.2 : ℂ) / (r : ℂ)) * wp)) := by
    have hrel : wj / (j.2 : ℂ) = BT * (wp / (r : ℂ)) ∨
        wj / (j.2 : ℂ) = - (BT * (wp / (r : ℂ))) := by
      rcases hpar with heqpar | hnegpar
      · have h := hu_j.symm.trans heqpar
        rw [hu_p] at h
        have h' : Aj * (wj / (j.2 : ℂ)) = Aj * (BT * (wp / (r : ℂ))) := by
          calc
            Aj * (wj / (j.2 : ℂ)) = chartDiskOutwardNormal j.1 q := hu_j.symm
            _ = chartDiskOutwardNormal p q := heqpar
            _ = BT * Aj * (wp / (r : ℂ)) := hu_p
            _ = Aj * (BT * (wp / (r : ℂ))) := by ring
        exact Or.inl (mul_left_cancel₀ hAj_ne h')
      · have h := hu_j.symm.trans hnegpar
        rw [hu_p] at h
        have h' : Aj * (wj / (j.2 : ℂ)) = Aj * (- (BT * (wp / (r : ℂ)))) := by
          calc
            Aj * (wj / (j.2 : ℂ)) = chartDiskOutwardNormal j.1 q := hu_j.symm
            _ = - chartDiskOutwardNormal p q := hnegpar
            _ = - (BT * Aj * (wp / (r : ℂ))) := by rw [hu_p]
            _ = Aj * (- (BT * (wp / (r : ℂ)))) := by ring
        exact Or.inr (mul_left_cancel₀ hAj_ne h')
    rcases hrel with hpos | hneg
    · left
      have hthis := congrArg (fun x : ℂ => (j.2 : ℂ) * x) hpos
      field_simp [hj.ne', hr.ne'] at hthis ⊢
      linear_combination hthis
    · right
      have hthis := congrArg (fun x : ℂ => (j.2 : ℂ) * x) hneg
      field_simp [hj.ne', hr.ne'] at hthis ⊢
      linear_combination hthis
  -- the derivative of `diskTangencyFunction` is zero
  have hhas := diskTangencyFunction_hasDerivAt j p ht0dom
  have hBTvT : vT * BT = ((‖vT‖ : ℝ) : ℂ) := by
    dsimp [BT]
    have hnormpos : 0 < ‖vT‖ := norm_pos_iff.mpr hvT_ne
    have hnormne : ((‖vT‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnormpos.ne'
    have hmul : vT * (starRingEnd ℂ) vT = (((‖vT‖ : ℝ) : ℂ)) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    calc
      vT * ((starRingEnd ℂ) vT / ((‖vT‖ : ℝ) : ℂ)) =
          (vT * (starRingEnd ℂ) vT) / ((‖vT‖ : ℝ) : ℂ) := by ring
      _ = (((‖vT‖ : ℝ) : ℂ)) ^ 2 / ((‖vT‖ : ℝ) : ℂ) := by rw [hmul]
      _ = ((‖vT‖ : ℝ) : ℂ) := by field_simp [hnormne]
  have hsinner : ⟪wp, vT * (wj * Complex.I)⟫_ℝ = 0 := by
    have hwj_rel : ∃ eps : ℝ, (eps = 1 ∨ eps = -1) ∧
        wj = (eps : ℂ) * (BT * ((j.2 : ℂ) / (r : ℂ)) * wp) := by
      rcases hsign_w with hpos | hneg
      · exact ⟨1, Or.inl rfl, by simpa using hpos⟩
      · refine ⟨-1, Or.inr rfl, ?_⟩
        simpa using hneg
    rcases hwj_rel with ⟨eps, heps, hwrel⟩
    have hvec_eq : vT * (wj * Complex.I) =
        ((eps * (j.2 / r) * ‖vT‖ : ℝ) : ℂ) * (wp * Complex.I) := by
      rw [hwrel]
      have hre : ((j.2 / r : ℝ) : ℂ) = (j.2 : ℂ) / (r : ℂ) := by push_cast; rfl
      rw [← hre]
      have hBTvT' := hBTvT
      -- rearrange and use vT * BT = ‖vT‖
      calc
        vT * (((eps : ℂ) * (BT * ((j.2 / r : ℝ) : ℂ) * wp)) * Complex.I) =
            (eps : ℂ) * ((j.2 / r : ℝ) : ℂ) * (vT * BT) * (wp * Complex.I) := by ring
        _ = (eps : ℂ) * ((j.2 / r : ℝ) : ℂ) * ((‖vT‖ : ℝ) : ℂ) *
              (wp * Complex.I) := by rw [hBTvT']
        _ = ((eps * (j.2 / r) * ‖vT‖ : ℝ) : ℂ) * (wp * Complex.I) := by
              push_cast
              ring
    rw [hvec_eq, inner_mul_ofReal_right, inner_self_mul_I wp, mul_zero]
  have hval : diskTangencyFunction j p t0 = r ^ 2 := by
    change ‖ep (ej.symm (circleMap c j.2 t0)) - ep p‖ ^ 2 = r ^ 2
    rw [ht0c, hz0_symm]
    have htmp : ‖ep q - ep p‖ = r := by
      simpa [wp, cp] using hnorm_wp
    rw [htmp]
  have hderiv_value : (2 * ⟪ep (ej.symm (circleMap c j.2 t0)) - cp,
        deriv (fun z => ep (ej.symm z)) (circleMap c j.2 t0) *
          (j.2 * (Complex.exp (((t0 : ℝ) : ℂ) * Complex.I) * Complex.I))⟫_ℝ) = 0 := by
    have h1 : ep (ej.symm (circleMap c j.2 t0)) - cp = wp := by
      rw [ht0c, hz0_symm]
    have hcircle_t : circleMap c j.2 t0 = z0 := ht0c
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
      rw [hcircle_t]
    rw [h1, h3, h4]
    change (2 : ℝ) * ⟪wp, vT * (wj * Complex.I)⟫_ℝ = 0
    rw [hsinner]
    ring
  have hhas0 : HasDerivAt (diskTangencyFunction j p) 0 t0 := by
    have htmp := hhas
    convert htmp using 1
    exact hderiv_value.symm
  exact ⟨t0, ht0dom, ht0c, hval, hhas0.deriv⟩

lemma countable_criticalValues_of_analyticOn
    {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f U) :
    (f '' {x ∈ U | deriv f x = 0}).Countable := by
  classical
  let Z : Set ℝ := {x ∈ U | deriv f x = 0}
  have hf' : AnalyticOnNhd ℝ (deriv f) U := hf.deriv_of_isOpen hU
  let L : Set ℝ := interior Z
  let D : Set ℝ := Z \ L
  have hLopen : IsOpen L := isOpen_interior
  have hLsubZ : L ⊆ Z := interior_subset
  have hLsubU : L ⊆ U := fun x hx => (hLsubZ hx).1
  have hDsubZ : D ⊆ Z := Set.sdiff_subset
  have hZL : Z = L ∪ D := by
    ext x
    constructor
    · intro hx
      by_cases hxL : x ∈ L
      · exact Or.inl hxL
      · exact Or.inr ⟨hx, hxL⟩
    · rintro (hx | hx)
      · exact hLsubZ hx
      · exact hDsubZ hx
  -- local constancy on L
  have hloc : ∀ x ∈ L, ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V ∩ L, f y = f x := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hLopen x hx
    have hballL : Metric.ball x ε ⊆ L := hball
    have hballU : Metric.ball x ε ⊆ U := hballL.trans hLsubU
    have hdiff : DifferentiableOn ℝ f (Metric.ball x ε) :=
      (hf.mono hballU).differentiableOn
    have hderiv0 : (Metric.ball x ε).EqOn (deriv f) 0 := by
      intro y hy
      exact (hLsubZ (hballL hy)).2
    obtain ⟨a, ha⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
      (convex_ball x ε).isPreconnected hdiff hderiv0
    refine ⟨Metric.ball x ε, Metric.isOpen_ball, Metric.mem_ball_self hε, ?_⟩
    intro y hy
    rw [ha y hy.1, ha x (Metric.mem_ball_self hε)]
  let V : ℝ → Set ℝ := fun x =>
    if hx : x ∈ L then Classical.choose (hloc x hx) else Set.univ
  have hVopen : ∀ x, IsOpen (V x) := by
    intro x
    by_cases hx : x ∈ L
    · simp only [V, dite_eq_left hx]
      exact (Classical.choose_spec (hloc x hx)).1
    · simp only [V, dite_eq_right hx]
      exact isOpen_univ
  have hVmem : ∀ x ∈ L, x ∈ V x := by
    intro x hx
    simp only [V, dite_eq_left hx]
    exact (Classical.choose_spec (hloc x hx)).2.1
  have hVconst : ∀ x ∈ L, ∀ y ∈ V x ∩ L, f y = f x := by
    intro x hx
    simp only [V, dite_eq_left hx]
    exact (Classical.choose_spec (hloc x hx)).2.2
  have hLimage : (f '' L).Countable := by
    have hLind : IsLindelof L := HereditarilyLindelofSpace.isLindelof L
    obtain ⟨T, hTcount, hTsub, hcover⟩ :=
      hLind.elim_nhds_subcover V (fun x hx => (hVopen x).mem_nhds (hVmem x hx))
    have hsub : f '' L ⊆ f '' T := by
      rintro v ⟨y, hyL, rfl⟩
      have hycov : y ∈ ⋃ x ∈ T, V x := hcover hyL
      rcases Set.mem_iUnion.mp hycov with ⟨x, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨hxT, hyV⟩
      refine ⟨x, hxT, ?_⟩
      exact (hVconst x (hTsub x hxT) y ⟨hyV, hyL⟩).symm
    exact (hTcount.image f).mono hsub
  -- discreteness of `Z \ interior Z`
  have hDdisc : IsDiscrete D := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro x hx
    have hxZ : x ∈ Z := hx.1
    have hxnotL : x ∉ L := hx.2
    rcases (hf' x hxZ.1).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · exfalso
      apply hxnotL
      rw [show L = interior Z from rfl, mem_interior]
      -- hzero : ∀ᶠ y in 𝓝 x, deriv f y = 0
      rw [_root_.eventually_nhds_iff] at hzero
      obtain ⟨W, hWsub, hWopen, hxW⟩ := hzero
      refine ⟨W ∩ U, ?_, hWopen.inter hU, ⟨hxW, hxZ.1⟩⟩
      intro y hy
      exact ⟨hy.2, hWsub y hy.1⟩
    · rw [eventually_nhdsWithin_iff] at hne
      rw [_root_.eventually_nhds_iff] at hne
      obtain ⟨W, hWsub, hWopen, hxW⟩ := hne
      refine ⟨W, hWopen, ?_⟩
      ext y
      constructor
      · intro hy
        have hyD : y ∈ D := hy.2
        have hyx : y = x := by
          by_contra hne_y
          exact (hWsub y hy.1 hne_y) hyD.1.2
        rw [mem_singleton_iff]
        exact hyx
      · intro hy
        rw [mem_singleton_iff] at hy
        subst hy
        exact ⟨hxW, hx⟩
  have hDcount : D.Countable :=
    (HereditarilyLindelofSpace.isLindelof D).countable_of_isDiscrete hDdisc
  have hZcount : (f '' Z).Countable := by
    rw [hZL, Set.image_union]
    exact hLimage.union (hDcount.image f)
  simpa [Z] using hZcount


def ChartDiskFamilyNoTangent {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (s : Finset (X × ℝ)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
    ∀ q ∈ frontier (perronChartDisk i.1 i.2) ∩
      frontier (perronChartDisk j.1 j.2),
      chartDiskOutwardNormal i.1 q ≠ chartDiskOutwardNormal j.1 q ∧
      chartDiskOutwardNormal i.1 q ≠ - chartDiskOutwardNormal j.1 q

lemma ChartDiskFamilyNoTangent.noAntipodal {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {s : Finset (X × ℝ)}
    (h : ChartDiskFamilyNoTangent s) : ChartDiskFamilyNoAntipodal s :=
  fun i hi j hj hij q hq => (h i hi j hj hij q hq).2

theorem exists_radius_chartDiskFamily_noTangent
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {s : Finset (X × ℝ)} {p : X} {r0 r1 : ℝ}
    (hvalid : IsProperChartDiskFamily s)
    (hnotan : ChartDiskFamilyNoTangent s)
    (hr0 : 0 ≤ r0) (hr01 : r0 < r1)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p p) r1 ⊆
      (extChartAt 𝓘(ℂ) p).target) :
    ∃ r, r ∈ Ioo r0 r1 ∧ ∃ hnotmem : (p, r) ∉ s,
      IsProperChartDiskFamily (s.cons (p, r) hnotmem) ∧
      ChartDiskFamilyNoTangent (s.cons (p, r) hnotmem) := by
  classical
  let CV : (X × ℝ) → Set ℝ := fun j =>
    diskTangencyFunction j p '' {t ∈ diskTangencyDomain j p |
      deriv (diskTangencyFunction j p) t = 0}
  have hCV : ∀ j, (CV j).Countable := by
    intro j
    exact countable_criticalValues_of_analyticOn (diskTangencyDomain_open j p)
      (diskTangencyFunction_analyticOn j p)
  let bad : (X × ℝ) → Set ℝ := fun j => {r : ℝ | 0 < r ∧ r ^ 2 ∈ CV j}
  have hbad_j : ∀ j, (bad j).Countable := by
    intro j
    have himg : (Real.sqrt '' CV j).Countable := (hCV j).image Real.sqrt
    refine himg.mono ?_
    rintro r ⟨hrpos, hcrit⟩
    exact ⟨r ^ 2, hcrit, Real.sqrt_sq hrpos.le⟩
  let Bad : Set ℝ := (⋃ j ∈ (s : Set (X × ℝ)), bad j) ∪
    ((fun r : ℝ => (p, r)) ⁻¹' (s : Set (X × ℝ)))
  have hBad_pre : ((fun r : ℝ => (p, r)) ⁻¹' (s : Set (X × ℝ))).Countable := by
    have hinj : Function.Injective (fun r : ℝ => (p, r)) := by
      intro a b h
      simpa using h
    exact (Finset.countable_toSet s).preimage hinj
  have hBad : Bad.Countable :=
    ((Finset.countable_toSet s).biUnion (fun j _ => hbad_j j)).union hBad_pre
  have hnotsub : ¬ (Ioo r0 r1 ⊆ Bad) := by
    intro hsub
    have hcount : (Ioo r0 r1).Countable := hBad.mono hsub
    have hle : Cardinal.mk ↥(Ioo r0 r1) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr hcount
    rw [Cardinal.mk_Ioo_real hr01] at hle
    exact (not_le.mpr Cardinal.aleph0_lt_continuum) hle
  obtain ⟨r, hrIoo, hrnotBad⟩ := Set.not_subset.mp hnotsub
  have hrpos : 0 < r := lt_of_le_of_lt hr0 hrIoo.1
  have hrle_r1 : r ≤ r1 := le_of_lt hrIoo.2
  have hclosedp_r : Metric.closedBall (extChartAt 𝓘(ℂ) p p) r ⊆
      (extChartAt 𝓘(ℂ) p).target :=
    (Metric.closedBall_subset_closedBall hrle_r1).trans hclosed
  have hnotmem : (p, r) ∉ s := by
    intro hmem
    exact hrnotBad (Or.inr hmem)
  have hproper_insert : IsProperChartDiskFamily (s.cons (p, r) hnotmem) := by
    intro i hi
    rw [Finset.mem_cons] at hi
    rcases hi with rfl | his
    · exact ⟨hrpos, hclosedp_r⟩
    · exact hvalid i his
  have hnew_old : ∀ j ∈ s,
      ∀ q ∈ frontier (perronChartDisk p r) ∩
        frontier (perronChartDisk j.1 j.2),
      chartDiskOutwardNormal j.1 q ≠ chartDiskOutwardNormal p q ∧
      chartDiskOutwardNormal j.1 q ≠ - chartDiskOutwardNormal p q := by
    intro j hj q hq
    have hqnew : q ∈ frontier (perronChartDisk p r) := hq.1
    have hqold : q ∈ frontier (perronChartDisk j.1 j.2) := hq.2
    constructor
    · intro heq
      have hcrit : r ^ 2 ∈ CV j := by
        rcases hvalid j hj with ⟨hrj, hclosedj⟩
        obtain ⟨t0, ht0dom, _ht0c, hval, hderiv⟩ :=
          exists_critical_of_parallel_normals (j := j) (p := p) (r := r) (q := q)
            hrj hrpos hclosedj hclosedp_r hqold hqnew (Or.inl heq)
        exact ⟨t0, ⟨ht0dom, hderiv⟩, hval⟩
      exact hrnotBad (Or.inl (Set.mem_iUnion₂.mpr ⟨j, hj, hrpos, hcrit⟩))
    · intro hneg
      have hcrit : r ^ 2 ∈ CV j := by
        rcases hvalid j hj with ⟨hrj, hclosedj⟩
        obtain ⟨t0, ht0dom, _ht0c, hval, hderiv⟩ :=
          exists_critical_of_parallel_normals (j := j) (p := p) (r := r) (q := q)
            hrj hrpos hclosedj hclosedp_r hqold hqnew (Or.inr hneg)
        exact ⟨t0, ⟨ht0dom, hderiv⟩, hval⟩
      exact hrnotBad (Or.inl (Set.mem_iUnion₂.mpr ⟨j, hj, hrpos, hcrit⟩))
  have hnotan_insert : ChartDiskFamilyNoTangent (s.cons (p, r) hnotmem) := by
    intro i hi j hj hij q hq
    rw [Finset.mem_cons] at hi hj
    rcases hi with rfl | his
    · rcases hj with hjp | hjs
      · subst j
        exact (hij rfl).elim
      · have h := hnew_old j hjs q hq
        constructor
        · intro heq
          exact h.1 heq.symm
        · intro hneg
          exact h.2 (by rw [hneg]; ring)
    · rcases hj with hjp | hjs
      · subst j
        have hq' : q ∈ frontier (perronChartDisk p r) ∩
            frontier (perronChartDisk i.1 i.2) := ⟨hq.2, hq.1⟩
        have h := hnew_old i his q hq'
        constructor
        · exact h.1
        · exact h.2
      · exact hnotan i his j hjs hij q hq
  exact ⟨r, hrIoo, hnotmem, hproper_insert, hnotan_insert⟩


/-- Frontier barriers on the hole-filled domain of a proper tangent-free finite chart-disk
family. -/
theorem frontierBarrier_of_chartDiskFamily
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [LocallyConnectedSpace X]
    {s : Finset (X × ℝ)} {p₀ : X}
    (hvalid : IsProperChartDiskFamily s)
    (hnotan : ChartDiskFamilyNoTangent s)
    (hconn : IsPreconnected (chartDiskFamilySet s))
    (hp₀ : p₀ ∈ chartDiskFamilySet s)
    (hfin : (unboundedComplementaryComponents (chartDiskFamilySet s)).Finite) :
    ∀ q ∈ frontier (holeFilledDomain (chartDiskFamilySet s) p₀),
      Nonempty (FrontierBarrier (holeFilledDomain (chartDiskFamilySet s) p₀) q) := by
  have hUfin : IsFiniteUnionChartDisks (chartDiskFamilySet s) := ⟨s, rfl⟩
  refine frontier_holeFilledDomain_exists_frontierBarrier hUfin hfin ?_
  intro q hq hqnot
  exact localBarrierWitness_of_chartDiskFamily hvalid hnotan.noAntipodal hconn hp₀ hfin hq hqnot

/-- Disjoint-neighbourhood variant of `frontierBarrier_of_chartDiskFamily`. -/
theorem frontierBarrier_disjoint_of_chartDiskFamily
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [LocallyConnectedSpace X]
    {s : Finset (X × ℝ)} {p₀ : X}
    (hvalid : IsProperChartDiskFamily s)
    (hnotan : ChartDiskFamilyNoTangent s)
    (hconn : IsPreconnected (chartDiskFamilySet s))
    (hp₀ : p₀ ∈ chartDiskFamilySet s)
    (hfin : (unboundedComplementaryComponents (chartDiskFamilySet s)).Finite)
    {S : Set X} (hS : IsClosed S)
    (hdisj : ∀ q ∈ frontier (holeFilledDomain (chartDiskFamilySet s) p₀), q ∉ S) :
    ∀ q ∈ frontier (holeFilledDomain (chartDiskFamilySet s) p₀),
      ∃ B : FrontierBarrier (holeFilledDomain (chartDiskFamilySet s) p₀) q,
        ∀ p ∈ B.nhd, p ∉ S := by
  have hUfin : IsFiniteUnionChartDisks (chartDiskFamilySet s) := ⟨s, rfl⟩
  refine frontier_holeFilledDomain_exists_frontierBarrier_disjoint hUfin hfin ?_ hS hdisj
  intro q hq hqnot
  exact localBarrierWitness_of_chartDiskFamily hvalid hnotan.noAntipodal hconn hp₀ hfin hq hqnot


end RiemannSurface

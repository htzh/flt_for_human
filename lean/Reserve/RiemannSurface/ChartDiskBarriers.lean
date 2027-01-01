/-
# Conditional chart-disk barrier witnesses
-/
module

public import Reserve.RiemannSurface.FrontierBarrier
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false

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

end RiemannSurface

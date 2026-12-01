/-
The period vocabulary of the Abel–Jacobi normalization, and the path integral's behaviour under
reversal.

The B-side supplier of the normalization (`RiemannFrameData`, stated in
`Reserve/AbelJacobi/Normalization.lean`) is phrased in loops and their periods. This module homes
that vocabulary — loops, the period of a form along a loop, the residue coefficient of a form at a
place, the "at worst simple poles, regular off a finite set" predicate, and the symplectic pairing
of two forms through a frame's periods — together with the one path-integral identity that needs no
existence input: reversing a path negates its integral.

`pathIntegral` is the endpoint difference of a primitive along the path (and `0` when no primitive
exists). Reversal preserves primitives (the reverse of a primitive is a primitive), and primitives
are unique up to a constant, since two functions with the same derivative are locally equal and the
parameter interval is connected; that is what makes the identity unconditional.

The module is plan-side: it is not a pin node and carries no `spec-pin` wire.
-/
import FLTForHuman.AlgebraicCurve.Defs.ComplexLineIntegral
import FLTForHuman.AlgebraicCurve.Defs.CanonicalDivisor
import FLTForHuman.AlgebraicCurve.Defs.Divisor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Path

set_option autoImplicit false

noncomputable section

open AlgebraicCurve KaehlerDifferential
open Filter
open scoped Manifold Topology

namespace AlgebraicCurve

variable {F : Type*} [Field F] [Algebra ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

/-- A loop: a closed path on the surface. -/
abbrev Loop (F : Type*) [Field F] [Algebra ℂ F] [TopologicalSpace (Place ℂ F)] :=
  Σ P : Place ℂ F, Path P P

/-- The period of a meromorphic form along a loop. -/
def loopPeriod (η : Ω[F⁄ℂ]) (γ : Loop F) : ℂ := pathIntegral η γ.2

/-- The residue coefficient at a place, in the chart normalization of the third-kind predicate. -/
def residue (v : Place ℂ F) (η : Ω[F⁄ℂ]) : ℂ :=
  Place.evalAt v (v.dCoordFn * v.differentialCoeff η)

/-- At worst simple poles everywhere, and regular off `S`. -/
def IsThirdKindOff (S : Finset (Place ℂ F)) (η : Ω[F⁄ℂ]) : Prop :=
  (∀ v : Place ℂ F, -1 ≤ v.ordDifferential η) ∧
    ∀ v : Place ℂ F, v ∉ S → 0 ≤ v.ordDifferential η

/-- The symplectic pairing of two forms through the periods of a frame: `A·B' − B·A'`. -/
def symplecticPair {g : ℕ} (A B : Fin g → Loop F) (η η' : Ω[F⁄ℂ]) : ℂ :=
  ∑ j, (loopPeriod η (A j) * loopPeriod η' (B j) -
    loopPeriod η (B j) * loopPeriod η' (A j))

section PrimitiveCalculus

/-- Two primitives along the same path differ by a constant: their difference has zero
derivative in every chart along the path and the parameter interval is preconnected. -/
private theorem sub_eq_sub_of_isPrimitiveAlong {η : Ω[F⁄ℂ]} {P Q : Place ℂ F} {γ : Path P Q}
    {g g' : unitInterval → ℂ} (hg : IsPrimitiveAlong η γ g) (hg' : IsPrimitiveAlong η γ g')
    (t : unitInterval) : g t - g' t = g 0 - g' 0 := by
  have hloc : IsLocallyConstant (fun s : unitInterval => g s - g' s) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
    obtain ⟨Φ, hΦ, hgΦ⟩ := hg t₀
    obtain ⟨Φ', hΦ', hgΦ'⟩ := hg' t₀
    set z₀ : ℂ := extChartAt 𝓘(ℂ, ℂ) (γ t₀) (γ t₀) with hz₀
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΦ.and hΦ')
    have hconst : ∀ z ∈ Metric.ball z₀ r, Φ z - Φ' z = Φ z₀ - Φ' z₀ := by
      intro z hz
      have hd : ∀ w ∈ Metric.ball z₀ r, HasDerivAt (fun u => Φ u - Φ' u) 0 w := by
        intro w hw
        have h := (hball w hw).1.sub (hball w hw).2
        rw [sub_self] at h
        exact h
      exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected
        (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => (hd w hw).deriv) hz (Metric.mem_ball_self hr)
    have hcont : ContinuousAt (fun s : unitInterval => extChartAt 𝓘(ℂ, ℂ) (γ t₀) (γ s)) t₀ :=
      (continuousAt_extChartAt (I := 𝓘(ℂ, ℂ)) (γ t₀)).comp γ.continuous.continuousAt
    have hin : ∀ᶠ s in 𝓝 t₀, extChartAt 𝓘(ℂ, ℂ) (γ t₀) (γ s) ∈ Metric.ball z₀ r :=
      hcont (Metric.ball_mem_nhds z₀ hr)
    filter_upwards [hin, hgΦ, hgΦ'] with s hs hs1 hs2
    have h0 : g t₀ - g' t₀ = Φ z₀ - Φ' z₀ := by
      rw [hgΦ.self_of_nhds, hgΦ'.self_of_nhds]
    rw [hs1, hs2, hconst _ hs, h0]
  exact hloc.apply_eq_of_preconnectedSpace (x := t) (y := 0)

/-- The path integral is the endpoint difference of any primitive along the path. -/
private theorem pathIntegral_eq_of_isPrimitiveAlong {η : Ω[F⁄ℂ]} {P Q : Place ℂ F}
    {γ : Path P Q} {g : unitInterval → ℂ} (hg : IsPrimitiveAlong η γ g) :
    pathIntegral η γ = g 1 - g 0 := by
  classical
  have h : ∃ g, IsPrimitiveAlong η γ g := ⟨g, hg⟩
  rw [pathIntegral_def, dite_eq_left h]
  have := sub_eq_sub_of_isPrimitiveAlong h.choose_spec hg 1
  linear_combination this

/-- The reverse of a primitive is a primitive of the reversed path. -/
private theorem isPrimitiveAlong_symm {η : Ω[F⁄ℂ]} {P Q : Place ℂ F} {γ : Path P Q}
    {g : unitInterval → ℂ} (hg : IsPrimitiveAlong η γ g) :
    IsPrimitiveAlong η γ.symm (g ∘ unitInterval.symm) := by
  intro t₀
  obtain ⟨Φ, hΦ, hgΦ⟩ := hg (unitInterval.symm t₀)
  refine ⟨Φ, ?_, ?_⟩
  · simpa only [Path.symm_apply, Function.comp_apply] using hΦ
  · have hσ : ContinuousAt unitInterval.symm t₀ := unitInterval.continuous_symm.continuousAt
    have := hσ.eventually hgΦ
    filter_upwards [this] with t ht
    simpa only [Path.symm_apply, Function.comp_apply] using ht

end PrimitiveCalculus

/-- Reversing a path negates the integral of a form along it. -/
theorem pathIntegral_symm {P Q : Place ℂ F} (γ : Path P Q) (η : Ω[F⁄ℂ]) :
    pathIntegral η γ.symm = -pathIntegral η γ := by
  classical
  by_cases h : ∃ g, IsPrimitiveAlong η γ g
  · obtain ⟨g, hg⟩ := h
    rw [pathIntegral_eq_of_isPrimitiveAlong (isPrimitiveAlong_symm hg),
      pathIntegral_eq_of_isPrimitiveAlong hg]
    simp only [Function.comp_apply, unitInterval.symm_one, unitInterval.symm_zero]
    ring
  · have h' : ¬ ∃ g, IsPrimitiveAlong η γ.symm g := fun ⟨g, hg⟩ =>
      h ⟨g ∘ unitInterval.symm, by simpa using isPrimitiveAlong_symm hg⟩
    rw [pathIntegral_def, pathIntegral_def, dite_eq_right h, dite_eq_right h']
    ring

end AlgebraicCurve

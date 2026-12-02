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

The two calculus rows this module needs are imported, not re-proved: the endpoint law is the pin's
`CellPeriods.pathIntegral_eq_endpoint_of_isPrimitiveAlong` (`AbelJacobi/PathIntegralCalculus.lean`,
the pin's own signature) and the reversion of a primitive is `SpanRealProof.IsPrimitiveAlong.symm`
(`AbelJacobi/PeriodLatticeSpan.lean`).  `dedup` read this module's private copies of both as
duplicates; they are gone.
-/
import FLTForHuman.AlgebraicCurve.AbelJacobi.PathIntegralCalculus
import FLTForHuman.AlgebraicCurve.AbelJacobi.PeriodLatticeSpan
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


/-- Reversing a path negates the integral of a form along it. -/
theorem pathIntegral_symm {P Q : Place ℂ F} (γ : Path P Q) (η : Ω[F⁄ℂ]) :
    pathIntegral η γ.symm = -pathIntegral η γ := by
  classical
  by_cases h : ∃ g, IsPrimitiveAlong η γ g
  · obtain ⟨g, hg⟩ := h
    have hs : IsPrimitiveAlong η γ.symm (g ∘ unitInterval.symm) :=
      SpanRealProof.IsPrimitiveAlong.symm hg
    have h1 : pathIntegral η γ.symm =
        (g ∘ unitInterval.symm) 1 - (g ∘ unitInterval.symm) 0 :=
      CellPeriods.pathIntegral_eq_endpoint_of_isPrimitiveAlong (θ := η) (γ := γ.symm) hs
    have h2 : pathIntegral η γ = g 1 - g 0 :=
      CellPeriods.pathIntegral_eq_endpoint_of_isPrimitiveAlong (θ := η) (γ := γ) hg
    rw [h1, h2, Function.comp_apply, Function.comp_apply, unitInterval.symm_one,
      unitInterval.symm_zero]
    ring
  · have h' : ¬ ∃ g, IsPrimitiveAlong η γ.symm g := fun ⟨g, hg⟩ =>
      h ⟨g ∘ unitInterval.symm, by simpa using SpanRealProof.IsPrimitiveAlong.symm hg⟩
    rw [pathIntegral_def, pathIntegral_def, dite_eq_right h, dite_eq_right h']
    ring

end AlgebraicCurve

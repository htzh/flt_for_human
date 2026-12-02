/-
The period vocabulary of the Abel–Jacobi normalization.

The B-side supplier of the normalization (`RiemannFrameData`, stated in
`Reserve/AbelJacobi/Normalization.lean`) is phrased in loops and their periods. This module homes
that vocabulary — loops, the period of a form along a loop, the residue coefficient of a form at a
place, the "at worst simple poles, regular off a finite set" predicate, and the symplectic pairing
of two forms through a frame's periods.

The module is plan-side: it is not a pin node and carries no `spec-pin` wire.
-/
import FLTForHuman.AlgebraicCurve.AbelJacobi.PathIntegralCalculus
import FLTForHuman.AlgebraicCurve.AbelJacobi.PathPrimitive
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

end AlgebraicCurve

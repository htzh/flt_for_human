/-
The order of a chart reading and the order of a function at a place.

The statement is transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof body is the port's. Pin sources
wired below.

When the chart at every place is compatible with the valuation order, the reading of `f - t` in
the chart at `v` has finite order of vanishing at the image of `w`, and that order is the order of
`f - t` at `w`. The proof reads `f - t` in the chart at `w`, transports its order along the
analytic coordinate change to the chart at `v` (whose derivative does not vanish), and turns an
extended natural number with integral image back into a natural number.

Reused, not re-proved: the whole chart-reading dictionary is public in
`AlgebraicCurve/AbelJacobi/ChartReading.lean`, whose `ord_eq_analyticOrderNatAt` is this statement
against `AlgebraicCurve.PrimitiveAlongProof.ChartCompatible`, the one home of the chart hypothesis
(`AlgebraicCurve/AbelJacobi/PrimitiveAlong.lean`). The rows `analyticOrderAt_chartRead_sub`,
`eventually_chartRead_eq`, `deriv_coordChange_ne_zero`, `enat_map_eq_coe` and
`Place.analyticAt_coordChange` (`Place/AnalyticCoord.lean`) are the pin's prelude and live there.

spec-pin: Theorems/Thm_AlgebraicCurve_Place_ord_sub_algebraMap_eq_analyticOrderNatAt_chartRead.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Place_ord_sub_algebraMap_eq_analyticOrderNatAt_chartRead.lean
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.ChartReading

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff Topology

namespace AlgebraicCurve.Place

/-- With the chart hypothesis in force, the order of vanishing of the chart reading of `f - t` at
the image of `w` is finite, and the order of `f - t` at `w` is that natural order. -/
theorem ord_sub_algebraMap_eq_analyticOrderNatAt_chartRead
    (F : Type*) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (v w : Place ℂ F) (hw : w ∈ (extChartAt 𝓘(ℂ, ℂ) v).source) {f : F}
    (hf : f ∈ w.toValuationSubring) (t : ℂ) (hne : f - algebraMap ℂ F t ≠ 0) :
    analyticOrderAt (fun z => v.chartRead f z - t) (extChartAt 𝓘(ℂ, ℂ) v w) ≠ ⊤ ∧
      w.ord (f - algebraMap ℂ F t) =
        (analyticOrderNatAt (fun z => v.chartRead f z - t) (extChartAt 𝓘(ℂ, ℂ) v w) : ℤ) :=
  FibreSumProof.ord_eq_analyticOrderNatAt hF v w hw hf t hne

end AlgebraicCurve.Place

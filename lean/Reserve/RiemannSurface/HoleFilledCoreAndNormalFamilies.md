# Hole-filled core equality and normal families — status note

## Files added (no commit)

* `Reserve/RiemannSurface/HoleFilledCore.lean`
* `Reserve/RiemannSurface/NormalFamilies.lean`

`GridFactorization.lean` and `UniformizationPart3.md` were not edited.

## Hole-filled core equality (`HoleFilledCore.lean`)

Main theorem:

```lean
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
    holeFilledCore (chartDiskFamilySet s) =
      holeFilledDomain (chartDiskFamilySet s) p₀
```

Complement corollary:

```lean
theorem compl_holeFilledDomain_eq_iUnion_closure_of_chartDiskFamily ... :
    (holeFilledDomain (chartDiskFamilySet s) p₀)ᶜ =
      ⋃ C ∈ unboundedComplementaryComponents (chartDiskFamilySet s), closure C
```

Supporting results:

* `isPathConnected_planar_ball_sdiff_closedBall`: the planar crescent
  `ball q δ \ closedBall c r` is path-connected.
* `isPreconnected_perronChartDisk_sdiff_countable`,
  `isPreconnected_ball_sdiff_countable`: chart balls minus countable sets are
  preconnected.
* `not_countable_frontier_of_open_component`: bounded-component frontiers are
  uncountable.
* `countable_zero_set_of_analyticOn_of_deriv_ne_zero`: analytic zero sets are
  countable when the derivative does not vanish at zeros.
* `diskTangencyFunction_deriv_ne_zero_of_noTangent`: tangency-free common
  frontier points are regular points of the squared-distance function.
* `frontier_inter_countable_of_noTangent`,
  `pairwiseFrontierIntersections_countable_of_noTangent`.
* `holeFilledCore_eq_holeFilledDomain_of_pairwiseFrontier_countable`: the
  conditional form with countability of pairwise frontier intersections.

## Normal families (`NormalFamilies.lean`)

Main theorem:

```lean
theorem exists_normal_subsequence
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [SecondCountableTopology X]
    {f : ℕ → X → ℂ}
    (hf_holo : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f n))
    (hf_bdd : LocallyUniformlyBounded f) :
    ∃ (φ : ℕ → ℕ) (g : X → ℂ),
      StrictMono φ ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧
      TendstoLocallyUniformly (fun k => f (φ k)) g atTop ∧
      ∀ p : X, TendstoLocallyUniformlyOn
        (fun k z => deriv (fun w => f (φ k) ((extChartAt 𝓘(ℂ) p).symm w)) z)
        (deriv (fun w => g ((extChartAt 𝓘(ℂ) p).symm w))) atTop
        (extChartAt 𝓘(ℂ) p).target
```

Additional exports:

* `LocallyUniformlyBounded`,
  `exists_bound_of_isCompact_of_locallyUniformlyBounded`,
  `locallyUniformlyBounded_of_globallyBounded`.
* `chartReading`, `analyticOn_chartReading_of_mdifferentiable`.
* `exists_normal_subsequence_on_univ`,
  `exists_normal_subsequence_of_globallyBounded`.
* `exists_subsequence_tendsto_of_countable_product` (countable-product
  diagonal extraction used instead of nested diagonalization).

## Build and axioms

`LEAN_NUM_THREADS=5 timeout 115 lake build
Reserve.RiemannSurface.HoleFilledCore Reserve.RiemannSurface.NormalFamilies`
succeeds with no warnings in the two new modules.

`#print axioms` on the main theorems reports only `propext`,
`Classical.choice`, `Quot.sound`. No `sorry`, `admit`, new axioms, `opaque`,
`unsafe`, `native_decide`, or linter suppressions in the new files.

## Remaining gaps / notes

* `NormalFamilies.lean` currently provides the manifold package. A separate
  planar bounded-domain packaging was not added; the manifold theorem can be
  applied to an open planar subtype, but the chart-transfer wrapper remains
  future work.
* The hole-filled core equality theorem is unconditional for the finite tangency-free proper
  chart-disk families as stated; the countable pairwise-frontier form is also
  exported for reuse.

# Part 3: exhaustion splitting (L3) — Plan A/Plan B feasibility

> **Status: Step 1 landed; Step 2 is complete and now packaged into the final
> vertex-simple-cycle adapter in `GridFactorization.lean`; the exhaustion-family
> normal-subsequence wrapper has landed in `NormalFamilies.lean`.  Step 3 now has its
> analytic regular-level foundation in the new module
> `Reserve/RiemannSurface/RegularLevelSet.lean`, and the exact overlap-translation,
> finite-arc-cover, and periodic-circle packaging in
> `Reserve/RiemannSurface/LevelSetTopology.lean`, including the half-box stepping flow,
> clopen periodicity/minimal-period argument, and an embedded level circle from every
> half-box state: local Green primitives, identity
> theorem, isolated critical zero finiteness, regular-level existence below a compact
> subset, connectedness of superlevel sets, unboundedness of sublevel components,
> local regular-level coordinates and finite local-coordinate covers, and compactness
> of positive level sets and superlevel closures.  The
> remaining Step 3 work is the planar/surface separation and collar-transport argument
> (no Jordan/Schoenflies/invariance-of-domain theorem is assumed or available in
> Mathlib).**  Gaps 1–3 are closed in the workspace (commit `4fe0f98`).  The
> arbitrary-group path/cocycle transport API and the loop-monodromy characterization
> have landed in `Reserve/RiemannSurface/CocycleTransport.lean`, together with the
> parallel `HasLocallyConstantCommSplitting` predicate and the omitted-point compactness
> lemma.  The finite square-grid/polyomino layer and the abelian grid factorization have
> landed in `Reserve/RiemannSurface/GridFactorization.lean` (see §0.2 and §0.3).
> Existing arbitrary-group interfaces were not replaced or changed.  This note records
> the local assets, the state of the Plan A (loop-transport + grid factorization +
> boundary-separation) and Plan B (abelian interface + finite 2-chain/triangulation)
> proposals, and a staged work plan.

## 0. Scope and current L3 target

The exhaustion package is already unconditional:

* `Reserve/RiemannSurface/NoncompactExhaustion.lean` defines
  `ChartDiskExhaustionData X p₀` (nested finite tangent-free chart-disk stages
  `E.U n = chartDiskFamilySet (E.s n)`, hole-filled domains
  `E.Ω n = holeFilledDomain (E.U n) p₀`) and proves
  `exists_chartDiskExhaustionData` for every connected, locally connected,
  non-compact, second-countable complex manifold.
* `Reserve/RiemannSurface/LocalToGlobal.lean` defines
  `ExhaustionSplittingData` with fields `Ω`, `isOpen`, `isConnected`,
  `isCompact_closure`, `mem_zero`, `closure_subset_succ`, `iUnion_eq`, and the missing
  field `splitting : ∀ n, HasLocallyConstantSplitting ↥(Ω n)`.
* `Reserve/RiemannSurface/GreenFunction.lean` consumes splitting only through
  `GreenUniformizerAtlas.exists_globalPhi` and its corollary
  `exists_global_uniformizer_of_splitting`; all concrete calls use the abelian group
  `S1 := Metric.sphere (0 : ℂ) 1` (or `rootsOfUnity n ℂ` in the root-gluing theorem).

The smallest exact L3 target, stated against the already-landed data without
reconstructing the exhaustion, is:

```lean
theorem hasLocallyConstantSplitting_holeFilledDomain
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y] [PreconnectedSpace Y] [LocallyConnectedSpace Y]
    [NoncompactSpace Y] [SecondCountableTopology Y] [SimplyConnectedSpace Y]
    (p₀ : Y) (E : ChartDiskExhaustionData Y p₀) (n : ℕ) :
    HasLocallyConstantSplitting ↥(E.Ω n)
```

and its bundled corollary:

```lean
theorem exists_exhaustion_splitting ... :
    ∃ E : ChartDiskExhaustionData Y p₀,
      ∀ n, HasLocallyConstantSplitting ↥(E.Ω n)
```

A `ChartDiskExhaustionData` does not itself assume `SimplyConnectedSpace Y`; only the
splitting theorem does.  Once the theorem above is proved, filling the fields of
`ExhaustionSplittingData` from `E` is a short corollary of the existing lemmas
`E.Ω_open`, `E.Ω_connected`, `E.Ω_compact`, `E.closure_Ω_subset_Ω_succ`, and
`E.iUnion_Ω_eq`.

`NormalFamilies.lean` is a completely separate gap: it needs diagonal Montel extraction
over `exists_countable_chartDisk_cover`, not L3, and can proceed in parallel.

## 0.1 Implementation update (this round)

**Landed in `Reserve/RiemannSurface/CocycleTransport.lean`** (new file; no existing
Lean interface changed; no commit):

* `LocallyConstantCocycle.bundleCore` (discrete `G`-bundle), `cocycleBundleCover`
  (covering-map proof), `cocyclePathStart`, `cocycleTransportFrom`,
  `cocycleTransport`, `transportFromAux`.
* Transport laws: `cocycleTransportFrom_congr`, `cocycleTransportFrom_eq_mul`
  (transport from `a` is `a * transport from 1`), `cocycleTransportFrom_trans`,
  `cocycleTransport_refl`, `cocycleTransport_congr`, `cocycleTransport_trans`,
  `cocycleTransport_symm`, and `cocycleTransport_eq_of_loop_trivial`.
* Splitting/section bridge and lift helpers: `continuous_leftMul_total`,
  `continuous_section_of_splitting`, `splitting_of_continuous_section`,
  `liftPath_congr_start`, `transportFromAux_eq_liftPath_endpoint`,
  `liftPath_endpoint_snd_eq_transport`.
* Loop criterion:
  `hasLocallyConstantSplitting_of_loop_transport_trivial`,
  `loop_transport_eq_one_of_hasLocallyConstantSplitting`, and
  `hasLocallyConstantSplitting_iff_loop_transport` (the exact replacement for the
  previously proposed name `hasLocallyConstantSplitting_iff_loop_transport_eq_one`).
* Parallel commutative interface: `HasLocallyConstantCommSplitting`,
  `hasLocallyConstantCommSplitting_of_hasLocallyConstantSplitting`,
  `hasLocallyConstantCommSplitting_of_simplyConnected`,
  `exists_splitting_of_hasLocallyConstantCommSplitting`.  The existing
  `HasLocallyConstantSplitting`, `HasLocallyConstantAddSplitting`,
  `ExhaustionSplittingData`, and `GreenFunction` declarations are untouched.
* Topology helper: `exists_mem_unbounded_not_mem_image` (a compact image misses a point
  of any set with non-compact closure).

**Build status.**  `LEAN_NUM_THREADS=5 timeout 115 lake build
Reserve.RiemannSurface.CocycleTransport Reserve.RiemannSurface.NoncompactExhaustion`
passes cleanly; no `sorry`, `admit`, new axioms, or linter suppression.  `#print axioms`
on the loop criterion, the commutative transfer, and the omitted-point lemma reports
only `propext`, `Classical.choice`, `Quot.sound`.

**Remaining gaps.**  Step 2 (abstract grid factorization and rectilinear
grid/Jordan layer), Step 3 (boundary separation / `hasLocallyConstantSplitting_holeFilledDomain`),
the complement equality `holeFilledCore U = holeFilledDomain U p₀` for the stage unions
(the hole-filled core equality), moving the concrete `GreenFunction` / root-gluing / `ExhaustionSplittingData`
consumers to the new commutative predicate if desired, and `NormalFamilies.lean`.



## 0.2 Step 2 implementation update (this round)

**Landed in `Reserve/RiemannSurface/GridFactorization.lean`** (new file; no existing
Lean interface changed; no commit; no `GreenFunction`/`LocalToGlobal` change):

* Finite square-grid geometry in `[0,1]²`:
  `UnitSquare`, `GridVertex`, `GridCell`, `gridCoord`, `gridPoint`, `cellSet`,
  `IsGoodCell`, `IsBadCell`, `isGoodCell_iff_not_isBadCell`.
  Cells are indexed by `Fin (n+1) × Fin (n+1)`, vertices by `Fin (n+2) × Fin (n+2)`;
  bad means that the closed cell meets `H⁻¹' (Y \\ X)`.
* Oriented cell/grid combinatorics:
  `GridArrow` (quiver on `GridVertex`), `gridQuiver`, `GridArrow.reverse`,
  `cellBottom`, `cellRight`, `cellTop`, `cellLeft`, `cellPath`, `GridEdge`,
  `GridEdge.start`, `GridEdge.end`, `GridEdge.reverse`, `cellEdges`,
  `cellEdges_mem_unique`, `cellEdges_disjoint`, `eastRowPath`, `northColumnPath`,
  `gridPathReverse`, `outerPath`, `outerEdges`, `allCellEdges`, `badEdges`,
  `badBoundaryEdges`, `goodEdges`.
* Geometric paths in the square:
  `unitIntervalPath`, `gridArrowPath`, `gridQuiverPathToPath`, `gridEdgePath`,
  `cellBoundaryLoop`, `outerBoundaryLoop`, `cellBoundaryLoop_mem_cellSet`.
* Global transport on grid paths:
  `cocycleTransport_eq_one_of_mem_single` (a loop inside one cover member has trivial
  transport), `GridTransportData`, `edgeWeight`, `cocycleTransport_pathInZ`,
  `cocycleTransport_pathInZ_closed`, `edgeWeight_reverse`.
* Good-cell-only transport (Blocker #1):
  `PathWithin` (quiver paths whose flat edges lie in a finite edge set),
  `pathWithin_iff_qPathEdges_subset`, `pathWithin_comp`,
  `pathWithin_gridPathReverse`, `pathWithin_cellPath`, `pathWithin_outerPath`;
  `GoodGridTransportData` stores paths only for edges in `goodEdges n B`;
  `GoodGridTransportData.pathInZ`, `edgeWeightOn`, `fullEdgeWeight`,
  `fullEdgeWeight_of_mem`, `fullEdgeWeight_of_not_mem_of_reverse`,
  `fullEdgeWeight_of_not_mem_of_reverse_not_mem`, `fullEdgeWeight_reverse`,
  `goodCell_product_eq_one`, `outerEdges_subset_goodEdges_of_outer_cell_good`,
  `cocycleTransport_outer_eq_prod_badBoundary_goodCells`,
  `cocycleTransport_outer_eq_one_of_badBoundary_trivial_goodCells`.
  The good-cell-only factorization has RHS
  `∏ e ∈ badBoundaryEdges n B, fullEdgeWeight ... D e`; a bad-boundary direction is
  represented by the inverse weight of its reverse good edge, so no path or weight is
  required on bad-bad edges or bad cells.
  Concrete instantiation from a map: `goodGridTransportDataOfMap` builds
  `GoodGridTransportData n ↥X B` from `H : [0,1]² → Y` and good cells
  `IsGoodCell H X n c` (using `classical` choice and a basepoint in `↥X`), with
  `GridEdge.ofArrow_toArrow` and `cellBoundaryLoop_mem_cellSet` supplying the native
  paths of good edges.
* Path-product bookkeeping:
  `qPathEdges`, `qPathWeight`, `qPathWeight_cellPath`, `qPathWeight_comp`,
  `qPathWeight_gridPathReverse`, `qPathWeight_eastRowPath`,
  `qPathWeight_northColumnPath`, `qPathWeight_outerPath`,
  `prod_cells_eq_outerEdges`, `prod_badEdges_eq_badBoundary`, plus the side-product
  and disjointness lemmas.
* **Factorization theorem (global form)**:
  `cocycleTransport_outer_eq_prod_badBoundary` and its good-square corollaries remain
  available for compatibility.
* **Lebesgue subdivision**:
  `gridCoord_succ_sub`, `gridCoord_castSucc_le_succ`,
  `cellSet_subset_ball_of_mesh_lt`, `exists_grid_fine_cover` (every continuous map into
  a space with an open cover of its range admits a finite square grid whose closed
  cells each map into one cover member),
  `exists_fine_grid_outer_cocycleTransport_eq_one`.
* **Successor and cycle decomposition layer (Blocker #2)**:
  `GridDir`, `GridDir.left`, `GridDir.right`, `GridEdge.dir`,
  `edgeFromVertexDir`, `nextBadCandidates`, `firstInSet`, `nextBadArrow` (turn order
  left/straight/right, with the current edge as fallback outside the bad boundary);
  `firstInSet_eq_some_mem`, `firstInSet_eq_some_mem_list`,
  `firstInSet_eq_some_of_exists`, `firstInSet_eq_none_iff_forall_not_mem`,
  `nextBadArrow_mem_of_exists_candidate`.
  Generic finite-orbit product factorization:
  `prod_support_eq_prod_cycleFactors`, `permOfInjOn`,
  `prod_eq_cycleFactors_of_injOn`, `mem_cycleFactorsFinset_isCycle`;
  cycle list API: `isCycle_toList_toFinset`, `prod_toList_eq_prod_support`,
  `cycleFactorList`, `cycleFactorListOfPerm`, `prod_cycleFactorList`.
  Bad-boundary specializations:
  `badBoundaryPermutation`, `badBoundaryEdges_cycleFactorization`,
  `badBoundaryEdges_prod_cycleFactorLists`,
  `cocycleTransport_outer_eq_prod_cycles_goodCells`.
  The last theorem factors the outer transport as the product over cycle factors of
  the bad-boundary permutation of the cycle support products.

**Design notes.**  The finite boundary of a union of cells is handled by oriented flat
edges and the product identity
`∏_{cells} ∏_{e ∈ cellEdges c} w(e) = ∏_{e ∈ outerEdges} w(e)`, with internal edges
cancelling in pairs using `w(e.reverse) = w(e)⁻¹`; this avoids a degree-4 vertex
deselection procedure and any planar Jordan theorem.  The good-cell-only theorem does
not require any transport datum on bad edges: every edge of a good cell maps into the
base region, and bad-boundary weights are the inverses of reverse good-edge weights.
The successor cycle factorization is reduced to finite permutation cycle factors via
`Equiv.Perm.cycleFactorsFinset`; the product factorization is by disjoint supports of
cycle factors, and each factor also has a concrete list form via `cycleFactorList`.

**Build status.**  `LEAN_NUM_THREADS=5 timeout 115 lake build
Reserve.RiemannSurface.CocycleTransport Reserve.RiemannSurface.GridFactorization`
passes cleanly (no warnings in `GridFactorization.lean`).  No `sorry`, `admit`, new
axioms, `opaque`, `unsafe`, `native_decide`, or linter suppression options were added.

**Step 2 local geometry: landed unconditionally (this round).**  All three local
successor facts for `nextBadArrow n B` on `badBoundaryEdges n B` are now theorems,
with no hypotheses on `B`:

* `nextBadArrow_mem_badBoundary : e ∈ badBoundaryEdges n B → nextBadArrow n B e ∈ badBoundaryEdges n B`,
  obtained from the four explicit candidate-existence lemmas
  `east_exists_candidate`, `north_exists_candidate`, `west_exists_candidate`,
  `south_exists_candidate` (supported by the candidate-membership lemmas
  `east_cand_*`, `north_cand_*`, `west_cand_*`, `south_cand_*` and the boundary
  constructors `east_boundary_of_cell`, `north_boundary_of_cell`,
  `west_boundary_of_cell`, `south_boundary_of_cell`);
* `nextBadArrow_injOn : Set.InjOn (nextBadArrow n B) (badBoundaryEdges n B)`,
  proved via the finite local quadrant model `neCell`, `nwCell`, `swCell`, `seCell`,
  `outDirB`, `inDirB`, `succDir`, the pure Boolean successor `succPure`, the
  injectivity lemma `succPure_inj`/`succDir_injOn`, and the bridge lemmas
  `east_boundary_iff_outDirB`, `north_boundary_iff_outDirB`,
  `west_boundary_iff_outDirB`, `south_boundary_iff_outDirB` and the incoming
  versions `*_boundary_iff_inDirB`; the bridge from the grid successor to this
  local model is `nextBadArrow_eq_edgeFromVertexDir_of_mem`;
* `nextBadArrow_ne_self : e ∈ badBoundaryEdges n B → nextBadArrow n B e ≠ e`,
  via `nextBadArrow_mem_candidates`, `mem_nextBadCandidates_start`, and
  `GridEdge.start_ne_end`.

The conditional wrappers are gone.  `badBoundaryPermutation n B` now takes only
`n` and `B`; `badBoundaryEdges_cycleFactorization`, its list form
`badBoundaryEdges_prod_cycleFactorLists`, and the transport factorization
`cocycleTransport_outer_eq_prod_cycles_goodCells` no longer carry `hmem`, `hinj`,
or `hfix`.  Supporting edge-membership characterizations added in the same section:
`mem_badEdges_iff_exists_cell`, `east_mem_badEdges_iff`, `west_mem_badEdges_iff`,
`north_mem_badEdges_iff`, `south_mem_badEdges_iff`, plus the abstract list helper
`firstInSet_skip_option`.

**Vertex-simple cycle decomposition: landed.**  The closed-walk layer now has the
finite list-splitting theorem and its product form:

* `exists_vertexSimpleClosedEdgeWalk_decomposition`:
  a closed edge walk `l` with `l.Nodup` decomposes into a list `L` of
  vertex-simple closed walks (`IsVertexSimpleClosedEdgeWalk`) with `l.Perm L.flatten`;
  proved by strong induction on `l.length` after splitting at a repeated edge start
  (`exists_repeated_start_of_not_nodup`) into the two shorter closed walks
  `l₁ = (l.drop i).take (j - i)` and `l₂ = l.take i ++ l.drop j`.  Supporting list
  lemmas: `edgeWalkFrom_take_drop`, `edgeWalkFrom_take_getElem_start`,
  `edgeWalkFrom_drop_getElem_start`, `perm_take_drop_split`,
  `edgeWalkFrom_consecutive`, `edgeWalkFrom_vertices`,
  `closedWalk_end_perm_start`, `nodup_end_of_closedWalk`,
  `eq_of_mem_of_start_eq`, `eq_of_mem_of_end_eq`.
* `exists_vertexSimpleClosedEdgeWalk_decomposition_prod`: for any commutative monoid
  weight `w`, `(l.map w).prod` factors as the product over the vertex-simple cycles
  `α` of `(α.map w).prod`; supporting `prod_map_flatten`.  This is the finite
  transport-factorization interface over vertex-simple rectilinear cycles.

**Ray-crossing interior: boundary identity and good-interior cancellation landed.**
The ray-crossing parity is now computed in `ZMod 2` via `rayCrossingZMod`,
`rayCrossingParity`, and `rayCrossingInterior` (with empty-list computations
`rayCrossingParity_nil`, `rayCrossingInterior_nil`).  The horizontal/vertical toggle
lemmas are `rayCrossingZMod_add_horizontal`, `rayCrossingZMod_add_vertical`, the four
outer-boundary cases `rayCrossingZMod_bottom`, `rayCrossingZMod_top`,
`rayCrossingZMod_left`, `rayCrossingZMod_right`, and the endpoint-coboundary lemmas
`edgeWalkFrom_sum_endpoints`, `closedWalk_sum_endpoints_zero`.  The oriented edge
boundary/parity bridge is `mem_badBoundaryEdges_rayCrossingInterior_iff`; the exact
oriented boundary identity for a vertex-simple, reverse-free closed walk is
`badBoundaryEdges_rayCrossingInterior_eq_or_reverse`:
`badBoundaryEdges n (rayCrossingInterior l) = l.toFinset` or its reverse-oriented
version `(l.map GridEdge.reverse).toFinset`.  Its orientation-consistency proof uses
`mem_or_reverse_mem_of_mem_badBoundary`, `mem_badBoundary_or_reverse_of_mem`,
`boundary_choice_eq_of_adjacent`, and `boundary_mem_iff_first_getElem`.
The good-interior cancellation is `prod_cycle_eq_one_of_interior_good`: if every cell
of `rayCrossingInterior l` lies outside `B` and its cell loop is contained in a single
cover member, then the product of `fullEdgeWeight` over `l` is `1` (the two orientation
cases are handled by `List.prod_toFinset` and `List.prod_inv`).  No Jordan or
Schoenflies theorem is used.

**Normal-family exhaustion wrapper: landed in `NormalFamilies.lean`.**  The module now
imports `NoncompactExhaustion` and exposes:
* `exists_normal_subsequence_of_nested_exhaustion` for a family `f` holomorphic on
  nested open stages `Ω n` (`MDifferentiableOn ... (f n) (Ω n)`), eventually locally
  uniformly bounded on each stage, yielding a strictly monotone subsequence, a global
  holomorphic limit, local uniform convergence on all of `X`, and derivative
  convergence on every open `V` in a chart target whose closure is relatively compact
  in some stage;
* `exists_normal_subsequence_of_exhaustion` specialized to
  `ChartDiskExhaustionData X p₀` (using `E.Ω n`).
Supporting lemmas: `analyticOn_chartReading_of_mdifferentiableOn` (local chart
analyticity from `MDifferentiableOn`), `stage_mono_le`,
`exists_stage_subset_of_isCompact`, and `exists_eventual_bound_of_isCompact`.
The existing global `exists_normal_subsequence` is unchanged.

**Build status.**  `LEAN_NUM_THREADS=5 timeout 115 lake build
Reserve.RiemannSurface.CocycleTransport Reserve.RiemannSurface.GridFactorization
Reserve.RiemannSurface.NormalFamilies` passes.  `GridFactorization.lean` and
`NormalFamilies.lean` have no warnings of their own.  No `sorry`, `admit`, new axioms,
`opaque`, `unsafe`, `native_decide`, or linter suppression options were added.

**Remaining gaps.**

1. *Step 3 (boundary separation / omitted points).*  `hasLocallyConstantSplitting_holeFilledDomain`
   and the final boundary-transport-triviality theorem remain open.  The omitted-point
   lemma `exists_mem_unbounded_not_mem_image`, the Step 2 vertex-simple-cycle adapter,
   and the analytic regular-level foundation in `RegularLevelSet.lean` are ready; the
   remaining work is the planar/surface separation/no-holes argument (including the
   connectedness of `{G > ε}` and the component/collar description) and the final
   assembly.
2. *Finite-cycle bridge.*  Closed by
   `cocycleTransport_outer_eq_prod_vertexSimpleCycles_goodCells` in
   `GridFactorization.lean`: the outer transport is now packaged directly as a product
   over vertex-simple closed grid walks with a bad ray-crossing interior cell.
3. *Downstream assembly.*  `NoncompactUniformization.lean` and the final
   `noncompact_uniformization` theorem remain to be built on the now-available Step 2
   and normal-family interfaces.  The hole-filled core equality is in
   `HoleFilledCore.lean` (`holeFilledCore_eq_holeFilledDomain_of_chartDiskFamily`).

## 0.3 Step 2 packaging adapter and Step 3 regular-level foundation (this round)

**Landed in `Reserve/RiemannSurface/GridFactorization.lean`** (same file, no interface
changes elsewhere, no commit):

* `cocycleTransport_outer_eq_prod_vertexSimpleCycles_goodCells`: under the same
  good-cell-only hypotheses as `cocycleTransport_outer_eq_prod_cycles_goodCells`, the
  outer-boundary transport factors as a finite product over a list `L` of
  vertex-simple closed grid walks `α` (`IsVertexSimpleClosedEdgeWalk α`), each with
  all edges in `badBoundaryEdges n B` and with `rayCrossingInterior α` genuinely
  containing a bad cell:
  `∀ α ∈ L, ∃ c, c ∈ rayCrossingInterior α ∧ c ∈ B`.
  The product is `(L.map (fun α => (α.map (fullEdgeWeight hUopen hUcover ω D)).prod)).prod`.
  This packages `badBoundaryEdges_prod_cycleFactorLists`,
  `exists_vertexSimpleClosedEdgeWalk_decomposition_prod`, and
  `prod_cycle_eq_one_of_interior_good`; the cycles whose interior is wholly good are
  removed by the good-interior cancellation.
* Supporting declarations for the adapter:
  `mem_support_of_mem_toList_of_isCycle`, `head_map_of_map_ne_nil`,
  `getLast_map_of_map_ne_nil`, `edgeWalkFrom_cons_of_consecutive`,
  `isClosedEdgeWalk_of_consecutive`, `cycleFactorListOfPerm_eq_toList`,
  `cycleFactorListOfPerm_nodup`, `cycleFactorList_map_val_nodup`,
  `cycleFactorList_isClosedEdgeWalk`,
  `exists_vertexSimpleClosedEdgeWalk_decomposition_cycleFactorList`,
  `list_prod_map_eq_filter`, `prod_map_flatten_generic`.
  They show that each concrete `cycleFactorListOfPerm` of a bad-boundary permutation
  cycle is a closed edge walk, decompose its edge list into vertex-simple closed
  walks, and filter out the all-good interiors.  No placeholders; no new assumptions.

**Landed in `Reserve/RiemannSurface/RegularLevelSet.lean`** (new file; imports
`NoncompactExhaustion`, `HoleFilledCore`, and
`Mathlib.Analysis.Analytic.IsolatedZeros`, `Mathlib.Order.Interval.Set.Infinite`):

* Local harmonic analysis and identity theorem:
  `IsLocallyHarmonicOn`, `greenFunction_isLocallyHarmonicOn`,
  `IsLocallyHarmonicOn.exists_local_primitive`,
  `IsLocallyHarmonicOn.eqOn_of_eventuallyEq_const` (a locally harmonic function
  eventually constant near one point of a preconnected open set is constant on the
  set), and `isPreconnected_sdiff_singleton_of_isConnected` (removing a point from a
  connected open subset of a complex manifold leaves a preconnected set).
* Green-function positivity/pole and critical-point infrastructure:
  `perronChartDisk_subset_of_GreenFamily_nonempty`,
  `greenFunction_pole_lower_nhd`,
  `exists_deriv_ne_zero_of_not_eventually_const`,
  `greenFunction_not_eventually_const`,
  `greenFunction_deriv_ne_zero_exists`.
  The last three show that local holomorphic primitives of the Green function do not
  have identically zero derivative on their chart balls, using the harmonic identity
  theorem and boundary decay/positivity.
* Finite critical values in a compact region:
  `IsRegularPointOfGreen` (a point where some canonical chart disk carries a
  holomorphic primitive of `G` with nonzero derivative at the point),
  `finite_analytic_zeros_closedBall` (finitely many zeros on a closed ball for a
  non-identically-zero analytic function), and
  `exists_finite_bad_values_of_compact`: on a compact subset of the domain of a
  locally harmonic function, all values where local regularity can fail form a finite
  set.
* Regular-level existence:
  `exists_regular_level_of_locally_harmonic`: for a locally harmonic `G` on a
  relatively compact open set, positive off the pole, tending to `0` at the frontier,
  tending to infinity at the pole, and not eventually constant near any
  `Ω \ {p₀}`, every compact `K ⊆ Ω` with `p₀ ∉ K` admits `ε > 0` with
  `K ⊆ {G > ε}` and every point of `{G = ε}` in `Ω \ {p₀}` a regular point
  (`IsRegularPointOfGreen G`).
  `ChartDiskExhaustionData.stage_greenFunction_properties` collects the needed
  properties for every stage `E.Ω n`, and
  `ChartDiskExhaustionData.exists_regular_level_greenFunction` is the stage
  specialization.
* Compactness of positive level sets and superlevel closures:
  `frontier_not_mem_closure_of_tendsto_zero`,
  `ChartDiskExhaustionData.isCompact_closure_superlevel_greenFunction`, and
  `ChartDiskExhaustionData.isCompact_levelSet_greenFunction`.

**Further Step 3 infrastructure (this round).**  Also in `RegularLevelSet.lean`:

* Component and compactness helpers: `isOpen_sdiff_connectedComponentIn`,
  `isCompact_closure_superlevel_of_boundary_decay`, and
  `isCompact_levelSet_of_boundary_decay`.
* Connectedness of superlevels:
  `isPreconnected_superlevel_of_locally_harmonic` proves that
  `{p ∈ Ω | p = p₀ ∨ ε < G p}` is preconnected for a positive level, using harmonic
  maximum/minimum principle on components of the superlevel set; the stage version is
  `ChartDiskExhaustionData.isConnected_superlevel_greenFunction` (with `p₀` included so
  the default value of `greenFunction` at the pole is harmless).
* Unboundedness of sublevel/exterior components:
  `ChartDiskExhaustionData.isUnbounded_componentOf_sublevel_greenFunction`: every
  connected component of
  `T_ε = {p | p ≠ p₀ ∧ (p ∉ Ω ∨ G p < ε)}` has non-compact closure.  The proof uses
  `compl_holeFilledDomain_eq_iUnion_closure_of_chartDiskFamily` to show a bounded
  component cannot meet any unbounded complementary component, then applies the
  minimum principle on its frontier where `G = ε`.
* Local regular-level coordinates:
  `IsRegularLevelLocalCoordinate`, `regularPoint_local_level_coordinate`, and
  `regularPoint_local_level_coordinate'`: at a regular point `p` of `G = ε`, there are
  a local holomorphic coordinate `φ : OpenPartialHomeomorph X ℂ` and `δ > 0` with
  `G x = (φ x).re` on `φ.source`, `(φ p).re = ε`,
  `Metric.ball (φ p) δ ⊆ φ.target`, and the positive level set locally equal to
  `φ.symm '' {w | w.re = ε}`.  Thus `G - ε` is a normal coordinate and the level set
  is locally a vertical line.
* Finite local-coordinate covers:
  `exists_finite_local_regular_level_cover` gives a finite cover of a compact regular
  level set by such local coordinates;
  `ChartDiskExhaustionData.exists_finite_regular_level_cover` combines regular-level
  existence, compactness, and the finite local-coordinate cover on an exhaustion stage.

**Build status.**  `LEAN_NUM_THREADS=5 timeout 115 lake build
Reserve.RiemannSurface.GridFactorization Reserve.RiemannSurface.RegularLevelSet`
passes cleanly.  Both files have no warnings of their own, no `sorry`, `admit`, new
axioms, `opaque`, `unsafe`, `native_decide`, or linter suppression options.
`#print axioms` on
`ChartDiskExhaustionData.exists_regular_level_greenFunction`,
`ChartDiskExhaustionData.isCompact_levelSet_greenFunction`,
`ChartDiskExhaustionData.isConnected_superlevel_greenFunction`,
`ChartDiskExhaustionData.isUnbounded_componentOf_sublevel_greenFunction`,
`ChartDiskExhaustionData.exists_finite_regular_level_cover`,
`regularPoint_local_level_coordinate`,
`exists_finite_local_regular_level_cover`, and
`cocycleTransport_outer_eq_prod_vertexSimpleCycles_goodCells` reports only `propext`,
`Classical.choice`, `Quot.sound`.

**Remaining gaps (exact blocker).**  Step 3's global topological separation is still
open.  The module now supplies the regular value `ε`, compactness of the level set
`{G = ε}`, connectedness of `{p ∈ Ω | p = p₀ ∨ ε < G p}`, non-compactness of every
component of `T_ε`, local holomorphic regular-level coordinates, and a finite
local-coordinate cover of the compact level set.  What is **not** yet proved:
* (c) global gluing of the local regular-level arcs into a finite disjoint union of
  embedded circles / a 1-manifold (the local coordinate theorem is pointwise and the
  finite cover is not yet glued into global circles);
* (d) Jordan separation of each regular level circle, the fact that every bounded
  complementary component of the regular superlevel/sublevel decomposition contains a
  bad point / omitted point in the required sense, and the cocycle collar/triviality
  argument around each regular level circle;
* the final assembly of the vertex-simple cycle adapter (`GridFactorization.lean`) with
  the Green-function separation theorem to conclude
  `hasLocallyConstantSplitting_holeFilledDomain`.
Mathlib has no Jordan curve theorem, Schoenflies theorem, invariance of domain, or
planar separation theorem, and the existing chart-disk tangency-free geometry does not
supply a formal PL/smooth transversality or global curve-decomposition theorem.  The
remaining work is the planar/surface circle-gluing and separation package plus the final
cocycle collar argument.


## 0.4 Regular-level overlap translations and level-arc topology (this round)

**Landed in `Reserve/RiemannSurface/RegularLevelSet.lean`** (same file; no other
existing interface changed):

* `mdifferentiableOn_of_chart_primitive`: a local coordinate agreeing with a
  holomorphic primitive in a chart is complex-differentiable on its source.
* `IsRegularLevelLocalCoordinate` now records the complex-differentiability of the
  coordinate on its source as its final conjunct; `regularPoint_local_level_coordinate`
  and `regularPoint_local_level_coordinate'` carry this strengthened data.

**Landed in the new module `Reserve/RiemannSurface/LevelSetTopology.lean`** (imports
`RegularLevelSet`, `Mathlib.Analysis.Complex.OpenMapping`,
`Mathlib.Topology.Instances.AddCircle.Defs`, and `CocycleTransport`; no import cycle):

* Exact translation on overlaps:
  * `mdiff_sub_eq_const_of_re_eq_on_connectedComponentIn`: on a connected component of
    the common open domain of two `MDifferentiableOn` functions with equal real part,
    their difference is a purely imaginary constant.
  * `regularLevel_localCoordinate_translation`: two regular-level local coordinates
    satisfy `φ₂ x = φ₁ x + c * I` on every connected component of their overlap.
  * `regularLevel_localCoordinate_translation_image`: the coordinate transition on the
    image of an overlap component is the exact real translation `w ↦ w + c * I`.
  * `regularLevel_localCoordinate_translation_im`: the imaginary level coordinate
    transforms as `t ↦ t + c`.
  * `regularLevel_localCoordinate_translation_im_order`: hence the orientation is `+1`
    (the strict and weak orders of the level coordinate are preserved).
  * `regularLevel_localCoordinate_translation_shift_eq` and
    `regularLevel_localCoordinate_translation_shift_unique`: the transition shift is
    explicitly `(φ₂ p).im - (φ₁ p).im` and is unique on a component.
* Level arcs and local boxes:
  * `regularLevelArc`, `regularLevelInterval`, `mem_ball_level_line`.
  * `regularLevelLocalCollar`, `regularLevelLocalCollar_coord`, and
    `regularLevelLocalCollar_zero`: the local normal collar of a box, with level
    coordinate `s` and normal coordinate `u = G - ε`.
  * `regularLevelArc_mem_ball`, `regularLevelArc_coord`, `regularLevelArc_mem_source`,
    `regularLevelArc_G`, `regularLevelArc_injective`, and
    `regularLevelArc_eq_of_mem_source`.
  * `IsFiniteRegularLevelArcCover`: a Finset-indexed finite cover of a regular level set
    by local holomorphic level arcs.
  * `exists_finite_regular_level_arc_cover`: every compact regular level set
    `L ⊆ {G = ε}` with all points regular admits such a finite arc cover.
  * `ChartDiskExhaustionData.exists_finite_regular_level_arc_cover`: stage
    specialization giving `r₀ > 0`, `ε > 0`, the superlevel bound on `K`, and a finite
    arc cover of `{p ∈ E.Ω n \ {p₀} | G p = ε}`.
* Finite stepping and periodic circles:
  * `exists_repeat_of_finite_orbit`: every orbit of a self-map of a finite type repeats
    after finitely many forward steps.
  * `exists_eventually_periodic_of_finite_orbit`: every such orbit is eventually periodic
    with a positive period.
  * `orbitShift`, `orbitShift_zero`, `orbitShift_succ`, and `orbitShift_add`: additive
    bookkeeping for the sum of exact translation shifts along a finite orbit.
  * `isEmbedding_circle_of_periodic_levelArc`: a continuous periodic parametrization
    `γ : ℝ → {G = ε}` of period `P > 0` which is injective modulo integer periods
    factors through an injective continuous map `AddCircle P → X` with the same range
    and still landing in `{G = ε}`.
* Cocycle transport toward the regular-level separation step:
  * `cocycleTransport_eq_one_of_homotopic_refl`: a loop homotopic to a constant loop
    inside the cocycle domain has trivial cocycle transport.

**Landed in the new module `Reserve/RiemannSurface/LevelSetParity.lean`** (imports
`GridFactorization`; no existing module imports it, so no cycle):

* `edgeRayCrossing_reverse` and `rayCrossingZMod_map_reverse`: reversing oriented grid
  edges leaves the rectilinear ray-crossing parity unchanged.
* `rayCrossingInterior_map_reverse`: the ray-crossing interior is orientation-independent.
* `rayCrossingZMod_append`, `optParity_append`, and `rayCrossingParity_append`:
  additivity (mod 2, or exclusive-or in the Boolean version) of the grid ray-crossing
  parity under concatenation of edge lists.  These are the elementary PL parity
  identities available for the separation layer; no Jordan theorem, Schoenflies theorem,
  or triangulation package is assumed.

**Build status.**  `LEAN_NUM_THREADS=5 timeout 115 lake build
Reserve.RiemannSurface.RegularLevelSet Reserve.RiemannSurface.LevelSetTopology
Reserve.RiemannSurface.GridFactorization` passes cleanly.  The changed files contain no
`sorry`, `admit`, new axioms, `opaque`, `unsafe`, `native_decide`, or linter
suppression options.  The new module has no warnings.  `#print axioms` on
`regularLevel_localCoordinate_translation`, `exists_finite_regular_level_arc_cover`,
`ChartDiskExhaustionData.exists_finite_regular_level_arc_cover`,
`isEmbedding_circle_of_periodic_levelArc`,
`cocycleTransport_eq_one_of_homotopic_refl`, and
`exists_eventually_periodic_of_finite_orbit` reports only `propext`,
`Classical.choice`, `Quot.sound`.

**Remaining gaps after this round.**  The exact overlap-translation and finite-arc-cover
layers are now formal, but the finite cover is **not yet turned into global embedded
circles**: there is no construction from `IsFiniteRegularLevelArcCover` of a finite
stepping map (choice of exit points and successor boxes) or of a periodic parametrization
of a component of the level set.  Consequently there is no global normal collar
`S¹ × (-η, η) → Ω_n` yet; only the pointwise local collar given by
`IsRegularLevelLocalCoordinate` is available.  The isolation statement
`isEmbedding_circle_of_periodic_levelArc` is conditional on a periodic parametrization and
does not produce one.

Blockers #2/#3 remain open: no Jordan separation or Schoenflies theorem is used or
proved, no elementary PL zero-locus parity theorem beyond the existing rectilinear
ray-crossing parity in `GridFactorization.lean` has been added, no regular-level circle
is shown to have trivial cocycle transport from the level-set structure, and
`hasLocallyConstantSplitting_holeFilledDomain` is not yet concluded from
`cocycleTransport_outer_eq_prod_vertexSimpleCycles_goodCells`.  Mathlib still supplies
no Jordan curve theorem, planar separation, invariance of domain, or triangulation
package; the remaining work is exactly the finite-cover stepping/circle-gluing and
collar plus the planar/surface separation and final cocycle collar argument.


## 0.5 Half-box stepping, clopen periodicity, and embedded level circles (this round)

**Strengthened in `Reserve/RiemannSurface/RegularLevelSet.lean`:**

* `IsRegularPointOfGreenIn` records a regular point of a locally harmonic function on a
  fixed open set `U`, with the canonical chart disk contained in `U`;
  `IsRegularPointOfGreenIn.toRegularPoint` and `IsRegularPointOfGreen.toIn_univ` relate
  it to `IsRegularPointOfGreen`.
* `IsRegularLevelLocalCoordinateIn` adds `φ.source ⊆ U` to the local-coordinate data.
* `regularPoint_local_level_coordinate` now takes `IsRegularPointOfGreenIn U` and returns
  `φ.source ⊆ U`; `regularPoint_local_level_coordinate_in'` packages the strengthened
  coordinate, while `regularPoint_local_level_coordinate'` keeps its previous interface.
* `exists_finite_bad_values_of_compact`, `exists_regular_level_of_locally_harmonic`, and
  `ChartDiskExhaustionData.exists_regular_level_greenFunction` now return
  `IsRegularPointOfGreenIn` on their stated domain.

**Landed in `Reserve/RiemannSurface/LevelSetTopology.lean`:**

* Half-box local arcs and local collar:
  * `regularLevelInterval_half_subset`, `add_half_mem_full`,
    `add_mem_full_of_nonneg_le_half`, `isOpen_regularLevelInterval`, and
    `regularLevelArc_continuousOn`.
  * `IsFiniteRegularLevelHalfArcCover`: a finite half-arc cover of `{p ∈ U | G p = ε}`
    whose centres have coordinates with source in `U`, whose half-box arcs cover the level
    set, and whose full arcs all stay in the level set.
  * `exists_finite_regular_level_halfArc_cover` (abstract compact level set) and
    `ChartDiskExhaustionData.exists_finite_regular_level_halfArc_cover` (stage version).
* Half-box stepping flow:
  * `HalfArcState` with `HalfArcState.local`, `source_subset`, `param_mem_full`, `point`,
    `point_mem`, `point_coord`, `stepTime`, `stepTime_pos`, `exit_param_mem_full`,
    `exitPoint`, `exitPoint_mem`, `exists_nextState`, `nextState`, `nextState_point`.
  * `HalfArcState.exists_local_translation`: near the exit point, the successor arc is the
    forward continuation of the current arc (the exact translation law on the connected
    overlap component).
  * `stepState`, `stepTimeAt`, `stepT`, `stepT_succ`, `stepT_strictMono`, `minStep`,
    `minStep_pos`, `stepT_ge_mul`, `stepT_unbounded`; `stepIndex`, `stepN`,
    `stepT_stepN_lt`, `stepT_stepN_le`, `stepN_of_mem_Ico`.
  * `halfArcStepArc`, `halfArcFlow`, `halfArcStepArc_boundary`,
    `halfArcStepArc_param_mem_full`, `halfArcFlow_mem`,
    `halfArcFlow_eq_stepArc_of_mem_Icc`, `flowSeg`, `flowSeg_continuousAt`,
    `halfArcFlow_eq_flowSeg_of_mem_Icc/Ico`, `flowSeg_eq_of_boundary`,
    `halfArcFlow_eq_flowSeg_of_boundary`, `halfArcStepArc_continuousOn_Icc`,
    `halfArcFlow_continuousAt`, `halfArcFlow_continuousWithinAt_zero`, and
    `halfArcFlow_continuousOn_Ici`.
  * `regularLevelArc_eq_near_of_eq`: two covered level arcs meeting at a point agree in a
    neighborhood of the point.
* Clopen periodicity and minimal periods:
  * `stepCenter`, `stepParam`, `stepRelParam`, `stepRelParam_mem_half`, `maxDelta`,
    `maxDelta_pos`, `delta_le_maxDelta`, and `exists_repeated_center_large_gap`.
  * `halfArcFlow_eventuallyEq_arc`, `halfArcFlow_eventuallyEq_arc_at_step`,
    `levelArcParamSet`, `clopenPeriodSet`, `isOpen_clopenPeriodSet`,
    `isClosed_clopenPeriodSet`, `stepRelParam_add_center`, `stepRelParam_mem_paramSet`,
    `mem_clopenPeriodSet_of_eventuallyEq`, `mem_clopenPeriodSet_of_step`, and
    `clopenPeriodSet_eq_univ`.
  * `exists_local_period_of_repeated_step` (exact repetition of a box yields a local
    positive period), `halfArcFlow_periodic_eventually` (periodicity persists on an open
    neighborhood), and `halfArcFlow_periodic_of_local_period` (clopen continuation from
    `T0` to all `T ≥ T0`).
  * `halfArcFlow_local_injective`, `periodSet`, `periodSet_lower_bound`,
    `isClosed_periodSet`, `exists_minimal_period`, `halfArcFlow_add_nmul_period`, and
    `halfArcFlow_injOn_Ico` (injectivity on a fundamental half-open period interval).
* Embedded level circle:
  * `exists_embedded_level_circle_of_halfArcCover`: from every `HalfArcState` there are
    `T0 > 0`, `Pmin > 0`, and a continuous injective map `Γ : AddCircle Pmin → X` with
    `G (Γ z) = ε` for all `z`.
  * `exists_embedded_level_circle_via_periodicParametrization`: the same statement
    repackaged by feeding the periodic parametrization into
    `isEmbedding_circle_of_periodic_levelArc`.

**Build status.**  `LEAN_NUM_THREADS=5 timeout 115 lake build
Reserve.RiemannSurface.RegularLevelSet Reserve.RiemannSurface.LevelSetTopology
Reserve.RiemannSurface.LevelSetParity Reserve.RiemannSurface.GridFactorization` passes
cleanly.  The new module has no warnings; the changed files contain no `sorry`, `admit`,
new axioms, `opaque`, `unsafe`, `native_decide`, or linter suppression options.
`#print axioms` on `exists_embedded_level_circle_of_halfArcCover`,
`exists_finite_regular_level_halfArc_cover`,
`ChartDiskExhaustionData.exists_finite_regular_level_halfArc_cover`,
`halfArcFlow_periodic_of_local_period`, `halfArcFlow_injOn_Ico`,
`exists_minimal_period`, `HalfArcState.exists_local_translation`, and
`halfArcFlow_continuousOn_Ici` reports only `propext`, `Classical.choice`, `Quot.sound`.

**Remaining isolated statement after this round.**  The half-box stepping gives an
embedded circle from any half-box state, but the following two pieces of Blocker #1 are
still not proved:
* range/covering: the constructed circle is not yet shown to contain the starting point
  or the entire connected component of the level set; equivalently, for every half-box
  centre `q` one still needs a circle whose range contains the full arc around `q`, and
  then the finite family over `C.centers` must be assembled to cover
  `{p ∈ U | G p = ε}`.
* global normal collar: there is no global map
  `AddCircle Pmin × (-η, η) → Ω_n` yet.  Only the pointwise local collar
  `regularLevelLocalCollar` and the local translation law on overlaps are available.
Blockers #2/#3 remain open as before; the final assembly with
`cocycleTransport_outer_eq_prod_vertexSimpleCycles_goodCells` and
`hasLocallyConstantSplitting_holeFilledDomain` is not concluded.

## 0.6 Circle range/cover and local normal collar (this round)

**Strengthened in `Reserve/RiemannSurface/LevelSetTopology.lean`:**

* `halfArcFlow_periodic_global`: a period valid for all large times is valid for every
  nonnegative time.  The proof uses the clopenness of the set of positive periodic times
  and continuity at `0`.
* `halfArcFlow_mem_range_liftIco`: every value of the flow at a nonnegative time is
  attained by the periodic circle parametrization on the fundamental interval
  `[T0, T0 + Pmin)`.
* `range_circle_open_in_level`: the range of the circle is open in the regular level set:
  at every point the flow is locally a regular-level arc of one of the finitely many
  boxes.
* `regularLevelArc_mem_of_clopen_level_range`: a full local level arc which meets a clopen
  subset of the regular level set is contained in that subset (connectedness of the
  parameter interval).
* `exists_embedded_level_circle_of_halfArcCover` is strengthened.  Besides `T0`, `Pmin`,
  the injective continuous circle map `Γ`, and `G (Γ z) = ε`, it now returns:
  * `∀ z, Γ z ∈ {y | y ∈ U ∧ G y = ε}`;
  * `∀ T ≥ 0, halfArcFlow s0 T ∈ Set.range Γ`;
  * `∀ a t ∈ regularLevelInterval (C.φ (stepCenter s0 a) (stepCenter s0 a)) (C.δ (stepCenter s0 a)), regularLevelArc (C.φ (stepCenter s0 a)) ε t ∈ Set.range Γ`;
  * `s0.point ∈ Set.range Γ`.
  Thus the constructed circle contains the starting point and the full local arc around
  every box centre visited by the half-box stepping flow.
* `centerHalfArcState`: the half-box state at a box centre with parameter equal to the
  centre coordinate.
* `exists_finite_embedded_level_circles_cover`: for a finite half-arc cover `C` there are
  periods `Pmin : ↥C.centers → ℝ` and circles `Γ q : AddCircle (Pmin q) → X` such that
  every `Pmin q` is positive, every `Γ q` is continuous injective and lies in
  `{y | y ∈ U ∧ G y = ε}`, `q ∈ Set.range (Γ q)`, the full arc around `q` is contained in
  `Set.range (Γ q)`, and the finite family `{Set.range (Γ q)}` covers
  `{y | y ∈ U ∧ G y = ε}`.

**Landed in `Reserve/RiemannSurface/LevelSetTopology.lean` for the global collar layer:**

* `HalfArcState.exists_local_normal_translation`: the local normal collars of a state and
  its successor agree near the exit point with the same normal parameter `u = G - ε` and
  the same parameter shift.
* `regularLevelLocalCollar_eq_near_of_eq`: the same gluing statement for arbitrary
  regular-level boxes meeting at a common level point.
* `continuousAt_regularLevelLocalCollar`: a local normal collar is continuous in
  `(s,u)` wherever its coordinate point lies in the coordinate target.
* `regularLevelLocalCollar_injective`: within one coordinate ball, the local collar is
  injective in `(s,u)`.

**Landed in `Reserve/RiemannSurface/LevelSetParity.lean`:**

* `rayCrossingZMod_append_comm`, `optParity_append_comm`,
  `rayCrossingParity_append_comm`: swapping the two summands of a concatenation leaves
  the rectilinear ray-crossing parity unchanged.
* `mem_rayCrossingInterior_iff`, `rayCrossingParity_eq_true_iff`: membership in the
  ray-crossing interior and Boolean parity are equivalent to parity one.
* `rayCrossingZMod_append_reverse_self`,
  `rayCrossingInterior_append_reverse_self`: a path followed by its reversal has zero
  ray-crossing parity and empty ray-crossing interior.

**Build status.**  `LEAN_NUM_THREADS=5 timeout 115 lake build
Reserve.RiemannSurface.RegularLevelSet Reserve.RiemannSurface.LevelSetTopology
Reserve.RiemannSurface.LevelSetParity Reserve.RiemannSurface.GridFactorization` passes
cleanly.  The changed files contain no `sorry`, `admit`, new axioms, `opaque`, `unsafe`,
`native_decide`, or linter suppression options; the new declarations produce no warnings.

**Remaining gaps after this round.**  The range/covering part of Blocker #1 is closed:
every half-box centre has an embedded circle containing its full local arc, and finitely
many such circles cover the compact regular level set.  The global normal collar is not
yet glued.  The exact remaining isolated collar statement is:

> For every half-box state `s0`, with `T0`, `Pmin`, `Γ` as in
> `exists_embedded_level_circle_of_halfArcCover`, there are `η > 0` and a continuous map
> `Φ : AddCircle Pmin × Set.Ioo (-η) η → X` such that
> `Φ(z,0) = Γ z`, `G (Φ(z,u)) = ε + u`, locally near every lift `T` of `z` the map `Φ`
> is given by the local collar `regularLevelLocalCollar` of the active step box, and `Φ`
> is injective on `AddCircle Pmin × Set.Ioo (-η) η` (or at least on a fundamental
> interval times `(-η,η)`, using `G` to separate the `u`-slices and injectivity of `Γ`
> for the circle coordinate).

All local ingredients for this statement are now formal (`exists_local_normal_translation`,
`regularLevelLocalCollar_eq_near_of_eq`, `continuousAt_regularLevelLocalCollar`, and
`regularLevelLocalCollar_injective`); what remains is the finite gluing along a compact
fundamental interval, descent of the periodic piecewise formula to `AddCircle`, and the
seam identification at the endpoints.

Blockers #2/#3 remain open as before.  No Jordan separation theorem (or its PL
zero-locus parity core), no trivial cocycle transport around a regular level circle, and
no proof of `hasLocallyConstantSplitting_holeFilledDomain` have been added.  The parity
lemmas added here are only elementary identities for the existing rectilinear
ray-crossing setup; the signed-level-function separation on the global collar and the
subsequent assembly with
`cocycleTransport_outer_eq_prod_vertexSimpleCycles_goodCells` are still missing.

## 0.7 Global normal collar and signed collar function (this round)

**Landed in `Reserve/RiemannSurface/LevelSetTopology.lean`:**

* Circle range openness exposed by
  `exists_embedded_level_circle_of_halfArcCover`: the theorem now also returns
  `∀ y ∈ Set.range Γ, ∃ O, IsOpen O ∧ y ∈ O ∧ O ∩ {x | x ∈ U ∧ G x = ε} ⊆ Set.range Γ`.
* Slice constancy and collar data:
  * `regularLevelLocalCollar_slice_eq`: if two local normal collars agree at one normal
    value `s₀`, they agree on the whole connected interval `(-η,η)` on which both are
    defined.  The agreement set is clopen: closed by continuity and Hausdorffness, open
    by the purely imaginary overlap translation law and local collar injectivity.
  * `halfArcCollarEta`, `halfArcCollarEta_pos`, `halfArcCollarEta_le`: the uniform
    normal radius `min_i δ_i / 4` for the finite half-arc cover.
  * `collar_coord_mem_ball`: half-interval parameters together with normal parameter
    below `halfArcCollarEta` stay in the coordinate ball of the box.
  * `HalfArcRep`, `halfArcRep`: a chosen half-box representation of a regular-level
    point.
* Global collar function:
  * `halfArcCollarFun`: the global collar function on the circle, defined by a chosen
    half-box representation.
  * `halfArcCollarFun_eq_of_rep`: independence of the chosen half-box representation
    (from the slice lemma).
  * `halfArcCollarFun_zero`: zero normal slice equals the circle point;
    `halfArcCollarFun_G`: `G (collarFun z s) = ε + s`.
  * `halfArcCollarMap`: the global collar map
    `AddCircle Pmin × Set.Ioo (-η) η → X`.
  * `continuous_halfArcCollarMap` and `halfArcCollarMap_injective`: continuity and
    injectivity of the global collar map.
  * `halfArcCollarMap_zero`: the zero slice is the circle parametrization.
  * `halfArcCollarReal`, `halfArcCollarReal_add_period`,
    `halfArcCollarReal_eq_map`, `halfArcCollarReal_zero`: real-parameter form,
    periodicity, descent and zero slice.
  * `exists_global_normal_collar`: packaged existence of the collar map with uniform
    `η = halfArcCollarEta C s0`, continuity, injectivity, zero slice `Γ`, and
    `G (Φ p) = ε + p.2.1`.
* Open embedding:
  * `regularLevelLocalCollar_image_eq` and `regularLevelLocalCollar_image_open`: on an
    open parameter rectangle mapping into the coordinate target, the local collar image
    is explicitly described by the coordinate and `G` inequalities and is open.
  * `halfArcCollarMap_isOpenMap` and `halfArcCollarMap_isOpenEmbedding`: the global
    collar map is an open embedding.
* Signed collar function for Blocker #2:
  * `halfArcCollarHomeomorph`: homeomorphism from `AddCircle Pmin × (-η,η)` onto the
    open collar range.
  * `halfArcCollarCoord`, `halfArcCollarCoord_map`, `halfArcCollarMap_coord`: collar
    coordinates of points in the collar range.
  * `halfArcCollarS`, `halfArcCollarS_map`, `continuous_halfArcCollarS`,
    `halfArcCollarS_G`, `halfArcCollarS_eq_zero_iff`,
    `halfArcCollarS_eq_iff`: the locally defined continuous signed function `s` on the
    collar range, with `G x = ε + s x`, zero set exactly `Set.range Γ`, and every level
    set `s = c` equal to the corresponding collar slice over the circle.

**Landed in `Reserve/RiemannSurface/LevelSetParity.lean`:**

* `edgeSignChange`, `sum_map_edgeSignChange_closedWalk_zero`,
  `edgeSignChange_reverse`: the mod-2 sign-change indicator of grid edges; the number of
  sign changes along every closed grid walk is even, and the indicator is
  orientation-independent.

**Build status.**  `LEAN_NUM_THREADS=5 timeout 115 lake build
Reserve.RiemannSurface.RegularLevelSet Reserve.RiemannSurface.LevelSetTopology
Reserve.RiemannSurface.LevelSetParity Reserve.RiemannSurface.GridFactorization` passes
cleanly.  The changed files contain no `sorry`, `admit`, new axioms, `opaque`, `unsafe`,
`native_decide`, or linter suppression options; the new declarations produce no warnings.

**Remaining gaps after this round.**  Blocker #1 is closed: the regular level set has a
finite cover by embedded circles and every such circle has a global normal collar
`AddCircle Pmin × (-η,η) → X` which is a continuous open embedding, periodic, injective,
with zero slice the circle and with `G = ε + s` along the normal coordinate.

Blockers #2/#3 remain open.  The signed function `halfArcCollarS` is defined only on the
collar range (not on all of `Y`).  Still missing:
* the square/grid choice for a nullhomotopy `Hτ : [0,1]² → Y`: uniform-continuity
  subdivision so that every cell meeting `Hτ⁻¹ (collar_m(·,[-η/2,η/2]))` lies in
  `W_m = Hτ⁻¹ (U_m)` and has `|s_m(Hτ x) - s_m(Hτ y)| < η/4`, and the resulting statement
  that the PL zero locus of `s_m ∘ Hτ` stays strictly inside `W_m`;
* the elementary PL zero-locus parity theorem for the grid square beyond the algebraic
  parity identities listed above;
* the separation decomposition `Y \ Γ_m = A_m ⊔ B_m` with `S_ε ⊆ A_m` and `B_m`
  unbounded, trivial cocycle transport around every regular level circle, and the final
  assembly with `cocycleTransport_outer_eq_prod_vertexSimpleCycles_goodCells` to
  `hasLocallyConstantSplitting_holeFilledDomain`.

## 0.8 Grid refinement and cell-boundary ZMod 2 parity (this round)

**Landed in `Reserve/RiemannSurface/GridFactorization.lean`:**

* `exists_grid_fine_of_open_cover`: if `H : [0,1]² → Z` is continuous, `U : ι → Set Z`
  are open, `Uout` is open and disjoint from `K`, and `range H ⊆ (⋃ i, U i) ∪ Uout`,
  then some square grid has the property that every cell meeting `H⁻¹ K` maps into a
  single `U i`.  This is the compact-supported version of `exists_grid_fine_cover`.

**Landed in `Reserve/RiemannSurface/LevelSetParity.lean`:**

* Additive cell-boundary parity layer (no global signed function on `Y` is used):
  * `sum_cellEdges_edgeSignChange`: the sum of the sign-change indicator around the four
    edges of a cell is zero in `ZMod 2`.
  * `sum_cells_eq_badEdges`, `sum_badEdges_eq_badBoundary`: summing an edge-valued
    `ZMod 2` weight over cell boundaries of a finite cell set collapses to the unshared
    boundary edges (`badBoundaryEdges`).
  * `sum_badBoundaryEdges_edgeSignChange_eq_zero`: the total sign-change sum over the
    boundary of any finite cell set is zero.
  * `even_outer_boundary_edgeSignChange`: if every non-outer boundary edge of a cell set
    has zero sign change, then the sign-change sum on the outer-boundary part is even.
* Collar grid setup:
  * `halfArcCollarRange`: the open collar range `Set.range (halfArcCollarMap ...)`.
  * `halfArcCollarMid`: the compact middle band `{|s| ≤ η/4}` represented as the range
    of the closed-band parametrization.
  * `halfArcCollarMidMap`, `continuous_halfArcCollarMidMap`,
    `halfArcCollarMidMap_range_eq`, `isClosed_halfArcCollarMid`: the middle band is
    compact/closed and its parametrization is continuous.
  * `exists_grid_fine_collar`: for a continuous `H : [0,1]² → X`, there is a square grid
    such that every cell meeting `H⁻¹ (halfArcCollarMid ...)` maps entirely into the
    collar range and has signed-coordinate oscillation `< η/8`.  The proof refines the
    open cover of `range H` by local collar-variation neighborhoods together with the
    open complement of the compact middle band; it does not extend `halfArcCollarS`
    outside the collar range and does not classify components of `W_m`.
* `isPreconnected_sign_constant_of_abs_gt`: a continuous real function on a preconnected
  set which stays strictly outside `[-c,c]` has constant sign.
* `halfArcCollarS_sign_constant_on_edge`: along a grid edge mapped into the collar range
  and avoiding the middle band `{|s| ≤ η/4}`, the signed collar coordinate
  `halfArcCollarS` has constant sign.

**Build status.**  `LEAN_NUM_THREADS=5 timeout 115 lake build
Reserve.RiemannSurface.RegularLevelSet Reserve.RiemannSurface.LevelSetTopology
Reserve.RiemannSurface.LevelSetParity Reserve.RiemannSurface.GridFactorization` passes
cleanly.  The changed files contain no `sorry`, `admit`, new axioms, `opaque`, `unsafe`,
`native_decide`, or linter suppression options; the new declarations produce no warnings.

**Remaining gaps after this round.**  The grid refinement now supplies the good-cell and
oscillation package for cells meeting the middle collar band.  Still isolated/open:

* Oscillation `< η/8` is proved for cells meeting `halfArcCollarMid`, not yet for every
  good cell `c` with `cellSet c ⊆ W_m` that misses the middle band.  The continuous-edge
  sign lemma `halfArcCollarS_sign_constant_on_edge` is now formalized; combining it with
  the grid refinement to identify internal boundary edges with zero edge sign change is
  still to be done.
* No vertex sign assignment `σ : GridVertex n → ZMod 2` is constructed from `s_m ∘ Hτ`
  (including the `η/100` nudging of vertices where the value is zero), and the discrete
  vertex-sign parity has not yet been connected to the continuous edge sign of
  `s_m ∘ Hτ`.
* The diagonal triangulation / triangle parity theorem for cells of `G_m`, the resulting
  even-boundary-crossings theorem on `∂[0,1]² ∩ G_m`, and the contradiction from a
  nullhomotopy with one transverse boundary crossing are still missing.
* Consequently the Jordan decomposition `Y \ Γ_m = A_m ⊔ B_m` with `S_ε ⊆ A_m` and
  `B_m` unbounded, the `k=1` argument, trivial monodromy `g_1=1`, the `τ_m` arc parity
  check, and the final assembly with
  `cocycleTransport_outer_eq_prod_vertexSimpleCycles_goodCells` to
  `hasLocallyConstantSplitting_holeFilledDomain` remain open.

## 0.9 Zero-perturbation vertex sign, one-crossing obstruction, and integer crossings (this round)

**Landed in `Reserve/RiemannSurface/LevelSetParity.lean`:**

* Boolean vertex sign and telescoping:
  * `vertexBoolSign`, `boolChangeZMod`, and `edgeSignChange_vertexBoolSign`: the
    `ZMod 2` sign change of a Boolean vertex sign on a grid edge is the Boolean difference
    of its endpoint signs.
  * `sum_boolChangeZMod_range`: for any Boolean sequence `b : ℕ → Bool`,
    `∑_{i<N} b_i ⊕ b_{i+1} = b_0 ⊕ b_N` in `ZMod 2`; zero vertices on the boundary do
    not matter.
  * `list_sum_map_eq_zero`.
  * `one_boundary_crossing_obstruction`: for any Boolean vertex sign on a square grid,
    a closed edge walk split as `l₁ ++ l₂`, where `l₁` has endpoints with different signs
    and `l₂` has zero edge sign change, gives `False`.  This is the isolated one-crossing
    obstruction theorem.
  * `halfArcCollarVertexSign`: the zero-perturbation vertex sign
    `decide (0 ≤ s_m (H (gridPoint n v)))` for maps into the collar range.
  * `halfArcCollarVertexSign_eq_of_edge_pos` and
    `halfArcCollarVertexSign_eq_of_edge_neg`: along an edge where the signed collar
    coordinate is strictly positive/negative, the Boolean vertex sign agrees at the two
    endpoints.
  * `edgeSignChange_halfArcCollarVertexSign_eq_zero`: combining the edge sign-constancy
    lemma with the endpoint-sign equality, any grid edge mapped into the collar range and
    avoiding `{|s| ≤ η/4}` has zero edge sign change for the zero-perturbation vertex sign.
* Integer signed crossing layer:
  * `edgeSignedCrossingEdge`, `edgeSignedCrossing`, `boolInt`,
    `edgeSignedCrossingEdge_eq`: the integer `+1/-1/0` crossing is
    `boolInt b.end - boolInt b.start`.
  * `edgeSignedCrossingEdge_reverse`, `edgeSignedCrossing_reverse`.
  * `sum_cellEdges_edgeSignedCrossingEdge`: the four edge crossings around a cell sum to
    zero in `ℤ`.
  * `sum_cells_eq_badEdges_add`, `sum_badEdges_eq_badBoundary_of_neg`, and
    `sum_badBoundaryEdges_edgeSignedCrossingEdge_eq_zero`: additive cell-boundary
    telescoping and zero total signed crossing around the boundary of any finite cell set.

**Build status.**  `LEAN_NUM_THREADS=5 timeout 115 lake build
Reserve.RiemannSurface.RegularLevelSet Reserve.RiemannSurface.LevelSetTopology
Reserve.RiemannSurface.LevelSetParity Reserve.RiemannSurface.GridFactorization` passes
cleanly.  The changed files contain no `sorry`, `admit`, new axioms, `opaque`, `unsafe`,
`native_decide`, or linter suppression options; the new declarations produce no warnings.

**Remaining gaps after this round.**  Item 1's core parity and obstruction layer is now
formal for abstract grid walks and vertex signs, and the zero-perturbation vertex sign is
connected to the collar signed-coordinate edge sign.  Still to be packaged/landed:

* The outer boundary of the square has not yet been written as an explicit list
  `l₁ ++ l₂` (crossing side plus remaining three sides) to instantiate
  `one_boundary_crossing_obstruction` directly; the abstract obstruction theorem and
  telescoping lemma are proved.
* The good/bad cell refinement (`exists_grid_fine_collar`) and the edge sign-change zero
  lemma still need to be combined into the full grid-cell parity theorem with diagonal
  triangulation and the identification of internal good/bad boundary edges.
* Jordan separation `Y \ Γ_m = A_m ⊔ B_m` with `S_ε ⊆ A_m` and `B_m` unbounded, the
  collared simple arc helper `exists_simple_arc_with_collar`, the `k=1` argument, trivial
  monodromy `g₁=1` via the integer crossing sum, the `τ_m` arc parity check, and the final
  assembly with `cocycleTransport_outer_eq_prod_vertexSimpleCycles_goodCells` to
  `hasLocallyConstantSplitting_holeFilledDomain` remain open.  The integer crossing
  cell-boundary identities needed for the monodromy step are landed.

## 0.10 Outer-boundary decomposition, good-cell parity, and planar corner/collar geometry (this round)

**Landed in `Reserve/RiemannSurface/LevelSetParity.lean`** (no existing declaration changed;
no commit):

* Explicit outer-boundary decomposition into the bottom crossing side and the other three
  sides:
  `outerBottomPath`, `outerRemainderPath`, `outerBottomEdgesList`,
  `outerRemainderEdgesList`, `qPathEdges_outerPath_eq_append`, `edgeWalkFrom_qPathEdges`,
  `edgeWalkFrom_outerBottomEdgesList`, `isClosedEdgeWalk_qPathEdges_outerPath`, and
  `one_boundary_crossing_outerPath_obstruction`.  The last theorem instantiates
  `one_boundary_crossing_obstruction` directly with the bottom list as `l₁` and the
  right/top/left list as `l₂`.
* Boundary-sum packaging:
  `sum_outerEdges_edgeSignChange_eq_zero_of_goodCells` (uses
  `even_outer_boundary_edgeSignChange`) and
  `outerEdges_subset_badBoundaryEdges_of_outer_cells_mem`.
* Global collar vertex sign (no all-vertices-inside-collar hypothesis):
  `halfArcCollarVertexSignGlobal`, `halfArcCollarVertexSignGlobal_eq_of_mem`,
  `halfArcCollarVertexSignGlobal_eq_halfArcCollarVertexSign`,
  `edgeSignChange_halfArcCollarVertexSignGlobal_eq_zero`, and
  `collar_outerPath_one_crossing_obstruction`.  The last theorem is the packaged
  collar/grid one-crossing obstruction: every edge on the three non-bottom sides maps into
  the collar range and avoids `{|s| ≤ η/4}`, and the two bottom corners have different
  global vertex signs, giving `False`.
* Good-cell boundary geometry:
  `goodCellSet`, `mem_goodCellSet`, `gridEdgePath_mem_cellSet_of_mem`,
  `gridEdgePath_reverse_symm`, `gridEdgePath_mem_cellSet_of_reverse_mem`,
  `lt_abs_halfArcCollarS_of_not_mem_mid`,
  `goodCell_innerBoundary_edgeSignChange_eq_zero`,
  `outerEdges_subset_badBoundaryEdges_goodCellSet`, and
  `sum_outerEdges_edgeSignChange_goodCellSet_eq_zero`.  Thus, for any grid satisfying the
  good-cell refinement conclusion of `exists_grid_fine_collar` (cells meeting the middle
  band are good), every non-outer unshared boundary edge of the good cell set has zero
  edge sign change, and the total outer-boundary sign change is even.

**Landed in the new module `Reserve/RiemannSurface/PlanarArcs.lean`** (imports only
Mathlib; import-cycle-safe; no commit):

* Elementary planar vector geometry: `det2`, `dot2`, `sqNorm2`, `IsUnitVec`, their
  additivity/scaling lemmas, `det2_self_mul_I`, `det2_mul_I_right`,
  `cornerBisectorNormal`, `det2_cornerBisectorNormal_left`,
  `det2_cornerBisectorNormal_right`,
  `det2_cornerBisectorNormal_left_pos`, `det2_cornerBisectorNormal_right_pos`, and
  `cornerBisectorNormal_strict`: for unit directions `u₁, u₂` with `u₂ ≠ -u₁`, the normal
  `w = i u₁ + i u₂` satisfies `det2 u₁ w > 0` and `det2 u₂ w > 0`.
* Straight chart-segment tubular collars:
  `segmentCollarMap`, `continuous_segmentCollarMap`, `segmentCollarMap_injective`,
  `det2_cramer_identity`, `segmentCollarInv`, `segmentCollarMap_inv_of_det_ne_zero`,
  `segmentCollarInv_map_of_det_ne_zero`, `continuous_segmentCollarInv`,
  `segmentCollarHomeomorph`, and `segmentCollarMap_isOpenEmbedding`.  A straight segment
  `z₀ + t (z₁ - z₀) + s w` with `det2 (z₁ - z₀) w ≠ 0` is therefore a homeomorphism from
  `ℝ × ℝ` onto `ℂ` (hence an open embedding), with explicit Cramer inverse.
* PL-corner disjointness:
  `cornerCollar_halves_disjoint`: if a common normal `w` lies strictly on the same side
  of two consecutive segment directions, then the two half-strips
  `B - a (B - A) + s w` and `B + b (C - B) + s' w` with `a, b ≥ 0` meet only on the
  corner line `a = b = 0` with `s = s'`.

**Build status.**  `LEAN_NUM_THREADS=5 timeout 115 lake build
Reserve.RiemannSurface.LevelSetParity Reserve.RiemannSurface.PlanarArcs` passes cleanly.
`#print axioms` on `one_boundary_crossing_outerPath_obstruction`,
`sum_outerEdges_edgeSignChange_goodCellSet_eq_zero`,
`collar_outerPath_one_crossing_obstruction`, `cornerBisectorNormal_strict`,
`segmentCollarMap_isOpenEmbedding`, and `cornerCollar_halves_disjoint` reports only
`propext`, `Classical.choice`, `Quot.sound`.  No `sorry`, `admit`, new axioms, `opaque`,
`unsafe`, `native_decide`, or linter suppression options were added; the changed and new
files produce no warnings.

**Remaining gaps after this round.**

* *Abstract-to-geometric one-crossing bridge.*  `collar_outerPath_one_crossing_obstruction`
  is now stated solely in terms of explicit grid/collar hypotheses (`hrem`, `hbottom`), and
  the good-cell parity theorem consumes the refinement conclusion of
  `exists_grid_fine_collar`.  Still missing is the actual construction of the square map
  `Hτ : [0,1]² → Y` from a loop built from a path in `Y \ Γ_m` plus the collar segment
  `s ↦ collar_m(0,s)`, and the proof that its boundary edges satisfy `hrem` and `hbottom`.
  The separation statement `Y \ Γ_m = A_m ⊔ B_m` with `S_ε ⊆ A_m` and `B_m` unbounded is
  still open; it now has a directly applicable outer-parity obstruction layer but no
  construction of the decomposition from `one_boundary_crossing_outerPath_obstruction`.
* *PL chain to arbitrary surface.*  The straight-segment collar, its explicit inverse/open
  embedding, the corner bisector inequalities, and the two half-strip disjointness lemma
  are formal.  The isolated remaining statement is the global
  `exists_simple_arc_with_collar` for a finite PL chain in a surface: assemble finitely many
  straight chart segments and a piecewise-linear normal field (using the corner bisector
  near each non-opposite corner), choose a uniform `δ > 0` so the strip is globally
  injective (the segment and corner local pieces are proved), and transport the chart
  segments to a general complex manifold `Y`.
* *`k=1`, `g₁=1`, and final assembly.*  None of these are closed.  Still missing: the
  collared arc joining the two balls through `S_ε` and crossing `Γ₁` once, the `k=1`
  application of `one_boundary_crossing_obstruction`, the `τ₁` arc and integer crossing
  monodromy computation forcing `g₁ = 1` via
  `sum_badBoundaryEdges_edgeSignedCrossingEdge_eq_zero`, and the final assembly with
  `cocycleTransport_outer_eq_prod_vertexSimpleCycles_goodCells` to
  `hasLocallyConstantSplitting_holeFilledDomain` / its commutative predicate.  The
  arbitrary-group route remains separate from the commutative predicate.

## 0.11 Path-homotopy square map, side-sum obstruction, and collar-strip separation (this round)

**Landed in `Reserve/RiemannSurface/LevelSetParity.lean`** (no existing declaration changed;
no commit):

* Direct `Path.Homotopy` square-map layer:
  `pathHomotopySquareMap` (the homotopy coordinates are swapped so the bottom edge is the
  source path and the top edge is the target path), `continuous_pathHomotopySquareMap`,
  and the boundary evaluations `pathHomotopySquareMap_bottom/top/left/right`.
* Grid-edge coordinate formulas and homotopy boundary values:
  `gridEdgePath_east_apply`, `gridEdgePath_west_apply`, `gridEdgePath_north_apply`,
  `gridEdgePath_south_apply`, `gridCoord_zero`, `gridCoord_last`,
  `pathHomotopySquareMap_edgePath_left/right/top/bottom`, and
  `mem_outerRemainderEdgesList_imp`.
* Additive side decomposition of the outer boundary:
  `sum_outerEdges_eq_sides`, `sum_filter_outerEdges_eq_sides`,
  `sum_map_edgeSignChange_eq_boolChangeZMod`,
  `sum_outerBoundary_goodCellSet_eq_zero` (the total good-boundary outer sign change is
  even, now without requiring all outer cells to be good), and
  `outerBoundary_goodCell_one_crossing_obstruction` (bottom side contributes `1`, top/right/
  left good-boundary parts contribute `0`).
* Vertical collar path and endpoints:
  `collarNegHalf`, `collarPosHalf`, `collarVerticalCoord`,
  `abs_collarVerticalCoord_lt`, `collarVerticalCoord_mem_Ioo`,
  `collarVerticalCoord_zero/one`, `halfArcCollarNegPoint`, `halfArcCollarPosPoint`,
  their membership and signed-coordinate lemmas `halfArcCollarNegPoint_mem/S` and
  `halfArcCollarPosPoint_mem/S`, `halfArcCollarVerticalPoint`,
  `continuous_halfArcCollarVerticalPoint`, and `halfArcCollarVerticalPath`.
* Global vertex-sign conveniences:
  `halfArcCollarVertexSignGlobal_eq_false_of_S_neg`,
  `halfArcCollarVertexSignGlobal_eq_true_of_S_nonneg`, and
  `edgeSignChange_halfArcCollarVertexSignGlobal_eq_zero_of_value`.
* Path-homotopy side computations:
  `edgeSignChange_pathHomotopySquareMap_left` (left side constant at the negative endpoint),
  `edgeSignChange_pathHomotopySquareMap_right` (right side constant at the positive
  endpoint), `edgeSignChange_pathHomotopySquareMap_top` (top side under a local avoidance
  hypothesis), `edgeSignChange_pathHomotopySquareMap_top_of_mem_badBoundary`,
  `pathHomotopySquareMap_bottom_corner_signs` (the bottom corner signs differ), and
  `sum_eastRowEdges_pathHomotopySquareMap_bottom_eq_one` (the bottom side sign-change sum is
  `1`).  Supporting additive-row lemmas:
  `sum_map_qPathEdges_eastRowPath`,
  `sum_outerBottomEdgesList_eq_sum_eastRowEdges`, and
  `sum_eastRowEdges_edgeSignChange_eq_boolChangeZMod`.
* Packaged homotopy obstruction:
  `pathHomotopySquareMap_goodCell_obstruction`.  It takes a homotopy from
  `halfArcCollarVerticalPath` to `p_rem`, the good-cell refinement `hgrid`, the
  bottom-cell-good inclusion `hbot`, and the top-edge geometric avoidance hypothesis
  `hgeoTop`; the left/right sides, bottom corner signs, and bottom sum `1` are supplied
  automatically.

**Landed in `Reserve/RiemannSurface/PlanarArcs.lean`:**

* `segmentCore`, `isCompact_segmentCore`, `segmentCollarStrip`, and
  `exists_pos_segmentCollarStrip_disjoint`: disjoint compact straight segment cores have
  disjoint closed straight collar strips for all sufficiently small uniform widths.  This
  is the compact-separation step needed for shrinking the collar radius around
  non-adjacent pieces of a PL chain.
* `twoSegmentCollarMap_eq_of_mem_Icc`: two consecutive straight collar strips with the same
  normal direction can meet only on the corner line (`t₁ = 1`, `t₂ = 0`, `s₁ = s₂`).

**Build status.**  `LEAN_NUM_THREADS=5 timeout 115 lake build
Reserve.RiemannSurface.LevelSetParity Reserve.RiemannSurface.PlanarArcs` passes cleanly.
`#print axioms` on `pathHomotopySquareMap_goodCell_obstruction`,
`pathHomotopySquareMap_bottom_corner_signs`,
`edgeSignChange_pathHomotopySquareMap_left/right`,
`sum_eastRowEdges_pathHomotopySquareMap_bottom_eq_one`,
`exists_pos_segmentCollarStrip_disjoint`, and
`twoSegmentCollarMap_eq_of_mem_Icc` reports only `propext`, `Classical.choice`,
`Quot.sound`.  No `sorry`, `admit`, new axioms, `opaque`, `unsafe`, `native_decide`, or
linter suppression options were added; the changed files produce no warnings.

**Remaining gaps after this round.**

* *Geometric hypotheses of the homotopy obstruction.*
  `pathHomotopySquareMap_goodCell_obstruction` still takes `hbot` (all bottom outer edges
  are good-cell boundary edges) and `hgeoTop` (top edges that are in the good-cell
  boundary avoid the middle collar band).  These are not yet derived automatically from a
  grid refinement of `exists_grid_fine_collar`; the needed additional refinement statement
  is that cells touching the bottom side map into the collar range, together with the
  top-edge avoidance coming from `|s_m| ≥ δ₀ > 0` on the target path.  Once those are
  supplied for one grid, the packed obstruction gives `False`, hence the separation
  `Y \ Γ_m = A_m ⊔ B_m` with `S_ε ⊆ A_m` and `B_m` unbounded still needs the outer
  separation construction from this contradiction.
* *Global PL arc collar.*  The straight-segment homeomorphism, corner half-strip
  disjointness, pairwise collar-strip separation, and two-segment corner collision
  classification are now formal.  Still open is the finite-chain assembly of
  `exists_simple_arc_with_collar`: construct a globally injective PL arc by the clopen
  truncation step, insert a one-point side detour at opposite-direction joins, shrink `δ`
  over the finite family of non-adjacent pieces, and compose the chart-segment collars with
  chart coordinates on a general surface.
* *`k=1`, `g₁=1`, and final assembly.*  Still open.  In particular there is no formal
  winding/lift layer for the annulus `U₁⁺ ≅ AddCircle P₁ × (0, η)`: the bridge
  `∑ edgeSignedCrossing = winding number` is not formalized, the `τ₁` arc and `g₁ = 1`
  monodromy computation are not proved, and the final assembly to
  `hasLocallyConstantSplitting_holeFilledDomain` / `HasLocallyConstantCommSplitting`
  remains open.  The arbitrary-group route remains separate from the commutative
  predicate.

## 0.12 Level-circle separation, local winding layer, and monodromy algebra (this round)

**Landed in the new module `Reserve/RiemannSurface/LevelSetSeparation.lean`:**

* Strengthened collar-grid refinement:
  * `exists_grid_fine_collar_hbottom`: besides the oscillation/good-cell conclusion of
    `exists_grid_fine_collar`, every cell meeting the bottom side `{(p,q) | q = 0}` of
    the square maps into the collar range.
  * `eastRowEdges_subset_badBoundaryEdges_of_bottom_good`: the bottom rows are contained
    in `badBoundaryEdges` of the good-cell set.
  * `hgeoTop_of_target_avoid`: for the square map of a path homotopy, the top-side
    geometric hypothesis follows from the pointwise avoidance of the middle collar band
    on the target path.
* Collar clamp and avoidance:
  * `collarClamp`: a continuous-on-the-punctured-line normal-coordinate clamp with
    `θ ≤ |collarClamp θ s|`, the identity outside `|s| ≤ θ`, and `complex` exponential
    of its logarithm ratio normalized; supporting lemmas
    `collarClamp_abs_ge`, `collarClamp_eq_self_of_lt`, `collarClamp_neg/pos`,
    `continuousOn_collarClamp`.
  * `halfArcCollarClosedBand`, `continuous_halfArcCollarClosedBandMap`,
    `isClosed_halfArcCollarClosedBand`, `mem_halfArcCollarClosedBand_iff`,
    `range_subset_halfArcCollarRange`, `range_subset_halfArcCollarClosedBand`.
  * `collarClampMap`: the clamp map on the collar range, the identity outside the
    inner band; `collarClampMap_not_mem_range`, `collarClampMap_abs_ge`,
    `collarClampMap_eq_self_of_abs_gt`, `collarClampMap_negPoint`,
    `collarClampMap_posPoint`.
  * `continuousOn_collarClampMap_compl_range`: the clamp map is continuous on the
    complement of the level circle.
* Separation consequence of the one-crossing obstruction:
  * `false_of_homotopy_to_target_avoiding_mid`: no target path avoiding the middle band
    is homotopic to a vertical collar segment.  The strengthened grid refinement
    supplies `hbot`, `hgeoTop_of_target_avoid` supplies the top side, and
    `pathHomotopySquareMap_goodCell_obstruction` gives the contradiction.
  * `false_of_path_avoiding_levelCircle`: in a simply connected surface there is no
    path in the complement of an embedded regular level circle joining the two
    endpoints of a vertical collar segment.  The proof clamps the given path away from
    the middle band and uses `SimplyConnectedSpace.paths_homotopic`.
  * `not_joinedIn_compl_range_collar_ends`: the two collar endpoints lie in different
    path components of the complement of the embedded level circle.

**Landed in the new module `Reserve/RiemannSurface/LevelSetSeparationAssembly.lean`:**

* Positive and negative collar halves:
  `halfArcCollarPosHalf`, `halfArcCollarNegHalf`,
  `continuous_halfArcCollarPosHalfMap`, `continuous_halfArcCollarNegHalfMap`,
  `mem_halfArcCollarPosHalf_iff`, `mem_halfArcCollarNegHalf_iff`,
  `isPreconnected_halfArcCollarPosHalf`, `isPreconnected_halfArcCollarNegHalf`,
  `halfArcCollarRange_diff_range_subset_halves`,
  `halfArcCollarPosHalf_subset_compl_range`,
  `halfArcCollarNegHalf_subset_compl_range`,
  `halfArcCollarPosPoint_mem_posHalf`, `halfArcCollarNegPoint_mem_negHalf`.
* Components and explicit separation:
  `collarPosComponent`, `collarNegComponent`, `isOpen_compl_range_of_levelCircle`,
  `joinedIn_iff_mem_connectedComponentIn`,
  `collar_component_separation`: the complement of the embedded circle is the disjoint
  union of the positive and negative collar components (using connectedness of the
  ambient surface, local path-connectedness to identify connected and path components,
  and `not_joinedIn_compl_range_collar_ends`).
  `preconnected_subset_collarPosComponent` and
  `not_isCompact_closure_collarNegComponent` transfer a preconnected set in the positive
  side into `A` and unboundedness of a negative-side component into `¬ IsCompact
  (closure B)`.
  `collar_separation_with_sets` bundles all four conclusions
  `(Set.range Γ)ᶜ = A ∪ B`, `Disjoint A B`, `S ⊆ A`, and `¬ IsCompact (closure B)`
  for any preconnected positive-side `S` and unbounded negative-side `T`.

**Landed in the new module `Reserve/RiemannSurface/LocalDegree.lean`:**

* Principal angle increments in a chart:
  * `angleDelta c w₁ w₂ = (Complex.log ((w₂ - c)/(w₁ - c))).im`,
    `edgeAngleDelta`, `edgeRatio`, `circleExp`.
  * `exp_I_mul_angleDelta`: `exp (I * angleDelta)` is the normalized ratio.
  * `exp_I_mul_list_sum_angleDelta`, `prod_edgeRatio_eq_of_edgeWalkFrom`,
    `prod_edgeRatio_eq_one_of_closedEdgeWalk`,
    `norm_prod_edgeRatio_eq_one_of_closedEdgeWalk`.
  * `exists_int_mul_two_pi_of_closedEdgeWalk`: the sum of angle increments along any
    closed grid walk is an integer multiple of `2π`.
  * `closedWalkWinding`, `closedWalkWinding_spec`: the integer winding number and its
    sum formula.
* Local constancy in the chart:
  * `exists_between_not_mul_two_pi` and `eq_of_continuousOn_mem_two_pi_int`: a
    continuous real function on a preconnected set taking values in `2πℤ` is constant.
  * `continuousOn_angleDelta_ball`: on `B(c, r/2)`, with all vertices at distance at
    least `r` and edges of length below `r/4`, each angle increment is continuous in the
    centre.
  * `closedWalkWinding_eq_of_mem_ball`: the winding number of a closed walk is locally
    constant on `B(c, r/2)` under the annulus/step bounds.
  * `closedWalkWinding_affine` and `angleDelta_affine`: affine chart changes with
    nonzero linear part preserve angle increments and winding numbers.
  * `badBoundaryWinding`, `badBoundaryWinding_eq_of_mem_ball`,
    `badBoundaryWinding_affine`, and `sum_badBoundaryEdges_edgeAngleDelta_eq`: the
    winding number of the whole bad boundary is locally constant on the same ball and
    equals its total angle sum divided by `2π`.
  * `angleDelta_swap_of_arg_ne_pi`: reversing an edge negates its angle increment when
    the ratio avoids the branch cut.
  * `badBoundaryWinding_eq_of_homotopy`: homotopy invariance of the bad-boundary winding
    number along a continuous family of chart vertex maps avoiding the centre with all
    edge ratios in the slit plane.

**Landed in the new module `Reserve/RiemannSurface/LevelSetMonodromy.lean`:**

* `prod_zpow_list`, `prod_b_ratio_eq_of_edgeWalkFrom`,
  `prod_b_ratio_eq_one_of_closedEdgeWalk`.
* `prod_weight_eq_of_closedEdgeWalk`: if `w(e) = g^(edgeSignedCrossingEdge b e) *
  b(e.end) * b(e.start)⁻¹` on a closed grid walk, the product of weights telescopes the
  `b`-factors.
* `sum_badBoundaryEdges_eq_sum_cycleFactorLists`: integer edge sums agree over the bad
  boundary and over its cycle-factor lists.
* `prod_zpow_finset`, `prod_badBoundaryEdges_eq_of_weight_formula`, and
  `prod_badBoundaryEdges_eq_one_of_weight_formula`: over the whole bad boundary the
  product is `g` raised to the total signed crossing, hence trivial by
  `sum_badBoundaryEdges_edgeSignedCrossingEdge_eq_zero`.

**Build status.**  `LEAN_NUM_THREADS=5 timeout 115 lake build
Reserve.RiemannSurface.LevelSetSeparation
Reserve.RiemannSurface.LevelSetSeparationAssembly Reserve.RiemannSurface.LocalDegree
Reserve.RiemannSurface.LevelSetMonodromy` passes cleanly.  The new modules contain no
`sorry`, `admit`, new axioms, `opaque`, `unsafe`, `native_decide`, or linter suppression
options.  `#print axioms` on `exists_grid_fine_collar_hbottom`,
`false_of_path_avoiding_levelCircle`, `not_joinedIn_compl_range_collar_ends`,
`collar_component_separation`, `collar_separation_with_sets`,
`exists_int_mul_two_pi_of_closedEdgeWalk`, `closedWalkWinding_eq_of_mem_ball`,
`badBoundaryWinding_eq_of_mem_ball`, `badBoundaryWinding_affine`,
`badBoundaryWinding_eq_of_homotopy`, `sum_badBoundaryEdges_edgeAngleDelta_eq`, and
`prod_badBoundaryEdges_eq_one_of_weight_formula` reports only `propext`,
`Classical.choice`, `Quot.sound`.

**Remaining gaps after this round.**

* *Instantiation of the separation package with the Green stage.*  The explicit
  decomposition `(Set.range Γ)ᶜ = A ∪ B`, disjointness, `S ⊆ A` for preconnected
  positive-side `S`, and `¬ IsCompact (closure B)` from a negative-side component with
  non-compact closure are landed in `collar_component_separation` and
  `collar_separation_with_sets`.  Still to instantiate with a fixed Green stage data
  `E`, stage radius `r₀`, and level `ε`: supply `S` as the stage superlevel
  `{p ∈ E.Ω n | p = p₀ ∨ ε < G p}`, `T` as
  `{p | p ≠ p₀ ∧ (p ∉ E.Ω n ∨ G p < ε)}`, and connect the `r₀`-witnesses of
  `isConnected_superlevel_greenFunction` and
  `isUnbounded_componentOf_sublevel_greenFunction` to the `r₀` of the chosen level
  cover.
* *Local degree assembly.*  The one-chart winding layer, its local constancy on a ball,
  and affine chart-change invariance are landed.  Still missing: the actual choice of
  the chart disk `D_p` around `p ∉ F(∂C)`, the cell set `C_p = {c ∈ C | F(cellSet c) ⊆
  D_p}`, the fine grid putting `∂C_p` in the punctured annulus `r/2 < ‖e_p(·)-c_p‖ < r`,
  the explicit homotopy `g_t` between two charts (affine endpoint invariance and
  abstract homotopy invariance of the winding number are formalized, but the Taylor-bound
  verification for `g_t` is not), and the definition of the locally constant
  integer-valued `deg_ℤ(F|_C, p)` assembling these pieces.
* *One-chart jump law and consequences.*  Not yet formalized: the jump by `±1` across
  one flow-box collar, the `k = 1` argument with disjoint unbounded components, and the
  `g₁ = 1` argument using the `τ₁`-type arc.  The algebraic telescoping step
  (`prod_badBoundaryEdges_eq_one_of_weight_formula`) is ready for the weight formula
  once the cocycle pullback along the annulus and the canonical representative
  `t_v ∈ [0,P₁)` are constructed.
* *Final assembly.*  `hasLocallyConstantCommSplitting_holeFilledDomain` for
  `[CommGroup G]` and the commutative adapter for `GreenFunction`'s `S¹` splitting hook
  remain open; the arbitrary-group `HasLocallyConstantSplitting` route is untouched.


## 1. The proposal and mathematical sanity checks

### 1.1 Why pure Čech/collar-extension shortcuts fail

`LocalToGlobal.lean` contains only the following gluing tools:

* refinement L1 (`exists_splitting_of_refines`);
* two-set gluing `hasLocallyConstantSplitting_union`, which requires **both** pieces to
  have splitting and the **whole** overlap `U ∩ V` to be connected;
* the ambient-subset and chain versions;
* the hole-filled-domain point-set core, but no splitting theorem on the filled domain.

The Mayer–Vietoris/collar picture discussed in `UniformizationPart2.md` §1.6 is not
formalized.  The concrete obstruction is the extension statement: a locally constant
cocycle on a boundary collar `Ω_n ∩ F_m` must be the restriction of a cocycle on the end
neighborhood `F_m` (or at least must agree with one there).  Simply connectedness of `Y`
does not by itself make an end neighborhood `F_m` simply connected.  For example, the
exterior of a closed disk in `ℂ` is an annulus with nontrivial `H¹`; an arbitrary
`S¹`-valued cocycle on such an end need not split there.  The disk example works because
restriction from the exterior to a collar happens to be surjective, but that is a fact
about the chosen collar/end pair, not a consequence of `SimplyConnectedSpace Y` or of
the existing splitting predicates.  For an arbitrary group there is no additive `H¹`
to even state the restriction map; for multiple boundary components of an end the
extension can also fail for an arbitrary collar class.

**Formal counterexample assets: none were found.**  Searching the Lean tree for
`¬ HasLocallyConstantSplitting`, `Not HasLocallyConstantSplitting`,
`not_hasLocallyConstantSplitting`, annulus cocycles, and monodromy examples found no
declaration.  The only related statement is the prose discussion in
`UniformizationPart2.md` §1.6 (the exterior-of-a-disk discussion).  Thus the failure is
a missing collar-extension theorem, not the existence of a formalized negative example.

### 1.2 Plan A in the proposal

1. Prove a loop-monodromy criterion on a connected locally path-connected space `Z`:
   `HasLocallyConstantSplitting Z` iff every loop has trivial cocycle transport.
2. Given a nullhomotopy `H : [0,1]^2 → Y` with boundary in `Ω_n`, subdivide the square
   into a finite grid and factor the boundary transport into conjugates of transports
   around finitely many simple grid cycles surrounding the components of
   `H⁻¹(Y \ Ω_n)`.
3. Prove the core 2-manifold/boundary-separation lemma: if `H : B → Y` is a disk with
   `H(∂B) ⊆ Ω_n` and, for every unbounded complementary component `C_j` of the finite
   chart-disk union, a point `y_j ∈ C_j` is omitted by `H(B)`, then the boundary
   transport is trivial.

### 1.3 Sanity checks

* **Step 1 is landed** in `CocycleTransport.lean`: the arbitrary-group transport API and
  the loop criterion are now available.  See §2.1 and §3.1.
* **Step 2 is mathematically sound**, but it is not merely path algebra.  It needs a
  finite cubical grid regularization of the compact bad set
  `K = H⁻¹(Y \ Ω_n)`, a finite decomposition of the boundary of the bad region into
  simple rectilinear cycles, and the statement that a simple rectilinear cycle bounds a
  disk in the square.  Mathlib has no grid or Jordan-curve theory; the rectilinear
  special case must be built.
* **Step 3 is the substantive topological bottleneck.**  In the planar exhaustion
  setting it is the statement that removing the unbounded complementary components
  leaves no holes; in particular it is at least as hard as the planar
  separation/simple-connectivity fact for the filled domains, and it cannot be obtained
  from the existing point-set lemmas.  Plan A therefore does **not** make L3 a local
  cocycle computation: it reduces L3 to a genuine planar-topology theorem.
* **The omitted-point hypothesis is automatic** for a compact image `H(B)` and a
  component `C_j` with `¬ IsCompact (closure C_j)`; see §3.3.  It is not an extra
  restriction on the loop, and it does not make Step 3 formalization cheap.  It also
  does not let one choose `H` in advance: the proof must work for an arbitrary
  nullhomotopy and its actual omitted points.
* **Step 3 as stated is strong enough to prove the splitting target for all groups**
  (if one also has Step 1 and Step 2), so it is not a weak lemma hidden behind the
  choice of exhaustion.  Expect to prove something equivalent to the topological
  no-holes property of `Ω_n`, not just a cocycle identity.
* **Plan B's interface change is feasible**, but its topological/homological engine is
  not present; see §3.4.

## 2. Asset inventory

### 2.1 Workspace Lean assets

#### `Reserve/RiemannSurface/LocallyConstantCech.lean`

Exact exposed declarations:

* `LocallyConstantAddCocycle` and `LocallyConstantCocycle` (`structure`, fields `c`,
  `isLocallyConstant`, `cocycle`; multiplicative cocycle values in an arbitrary
  `[Group A]`).
* `LocallyConstantCocycle.exists_splitting` (`theorem`), hypotheses
  `[PathConnectedSpace Ω] [LocallyPathConnectedSpace Ω] [SimplyConnectedSpace Ω]`,
  open cover `hU_open`, `hU_cover`, and cocycle `ω`; conclusion
  `∃ a : ∀ i, ↥(U i) → A`, locally constant `a i`, and
  `ω.c i j x = (a i ⟨x, hi⟩)⁻¹ * a j ⟨x, hj⟩`.
* `HasLocallyConstantSplitting (Ω : Type*) [TopologicalSpace Ω] : Prop` — the
  **universe-polymorphic** predicate quantifying over all covers, all groups `G`, and
  all locally constant cocycles.
* `hasLocallyConstantSplitting_of_simplyConnected` — simply-connected constructor.
* `exists_splitting_of_hasLocallyConstantSplitting` — elimination lemma.
* `HasLocallyConstantAddSplitting`, `LocallyConstantAddCocycle.toMultiplicative`,
  `hasLocallyConstantAddSplitting_of_hasLocallyConstantSplitting`,
  `hasLocallyConstantAddSplitting_of_simplyConnected`.

**Transport API location.**  This file itself still contains no loop/transport lemma.
The exposed arbitrary-group transport API now lives in
`Reserve/RiemannSurface/CocycleTransport.lean` (below); the internal bundle used by
`exists_splitting` was extracted there as `bundleCore` / `cocycleBundleCover`.

#### `Reserve/RiemannSurface/CocycleTransport.lean`

New module added this round.  It provides the arbitrary-group (`[Group G]`) API without
changing any existing declarations:

* Bundle/transport core: `LocallyConstantCocycle.bundleCore`, `cocycleBundleCover`,
  `cocyclePathStart`, `cocycleTransportFrom`, `cocycleTransport`.
* Path laws: `cocycleTransportFrom_congr` (homotopy invariance),
  `cocycleTransportFrom_eq_mul`, `cocycleTransportFrom_trans`,
  `cocycleTransport_refl`, `cocycleTransport_congr`, `cocycleTransport_trans`,
  `cocycleTransport_symm`, `cocycleTransport_eq_of_loop_trivial`.
* Section/transport bridge: `continuous_section_of_splitting`,
  `splitting_of_continuous_section`, `liftPath_congr_start`,
  `transportFromAux_eq_liftPath_endpoint`, `liftPath_endpoint_snd_eq_transport`.
* Loop characterization: `hasLocallyConstantSplitting_of_loop_transport_trivial`,
  `loop_transport_eq_one_of_hasLocallyConstantSplitting`,
  `hasLocallyConstantSplitting_iff_loop_transport`.
* Parallel commutative interface: `HasLocallyConstantCommSplitting`,
  `hasLocallyConstantCommSplitting_of_hasLocallyConstantSplitting`,
  `hasLocallyConstantCommSplitting_of_simplyConnected`,
  `exists_splitting_of_hasLocallyConstantCommSplitting`.
* Topology helper: `exists_mem_unbounded_not_mem_image`.

#### `Reserve/RiemannSurface/LocalToGlobal.lean`

* L1: `exists_splitting_of_refines` (refinement of open covers; arbitrary group `G`).
* L2: `exists_global_root_of_splitting` (local continuous `n`-th roots plus splitting
  of the `rootsOfUnity n ℂ`-valued cocycle); `exists_global_mdifferentiable_root_of_splitting`
  (holomorphic-root packaging).
* Two-set gluing: `hasLocallyConstantSplitting_union` — requires open `U`, `V`,
  `U ∪ V = univ`, `IsConnected (U ∩ V)`, and splitting on both `↥U` and `↥V`.
* `hasLocallyConstantSplitting_union_sets`, `hasLocallyConstantSplitting_of_homeomorph`,
  `hasLocallyConstantSplitting_perronChartDisk`.
* `chainPrefix` and `hasLocallyConstantSplitting_chainPrefix` — successive intersections
  with the whole prefix must be connected.
* Hole-filled-domain core:
  * `unboundedComplementaryComponents U` — non-relatively-compact connected components
    of `(closure U)ᶜ`; formally `¬ IsCompact (closure C)`.
  * `holeFilledCore U`, `holeFilledDomain U p₀` (a single connected component of the
    core).
  * `subset_holeFilledCore`, `subset_holeFilledDomain_of_preconnected`,
    `isOpen_holeFilledCore`, `isOpen_holeFilledDomain`,
    `isConnected_holeFilledDomain`,
    `frontier_complementComponent_subset_closure`.
  * `finite_unboundedComplementaryComponents` (requires a relatively compact open
    collar `V` with `closure U ⊆ V` and `closure V` compact).
  * `isCompact_closure_holeFilledDomain` (same collar hypothesis).
* `ExhaustionSplittingData` (`structure`), with the field
  `splitting : ∀ n, HasLocallyConstantSplitting.{uY, uι, uG} ↥(Ω n)` still requiring
  L3.

No declaration in this file proves `HasLocallyConstantSplitting` of a filled domain, and
no declaration proves `holeFilledCore U = holeFilledDomain U p₀` even for the finite
chart-disk/preconnected stages.

#### `Reserve/RiemannSurface/NoncompactExhaustion.lean`

* `exists_chartDiskExhaustionData (p₀ : X) : Nonempty (ChartDiskExhaustionData X p₀)`
  and `chartDiskExhaustionData` (unconditional, from
  `exists_countable_chartDisk_cover`).
* `ChartDiskExhaustionData` fields: `s : ℕ → Finset (X × ℝ)`, `valid`,
  `noTangent`, `preconnected`, `mem_zero`, `closure_Ω_subset_succ`, `iUnion_eq`.
* Stage API: `E.U n`, `E.Ω n`, `E.U_open`, `E.U_subset_Ω`, `E.Ω_connected`,
  `E.Ω_open`, `E.Ω_compact`, `E.closure_Ω_subset_Ω_succ`, `E.iUnion_Ω_eq`,
  `E.finite_unbounded`.
* Analytic stage API (not needed for pure L3 topology):
  `E.stage_barriers_and_poleAway`, `E.stage_tendsto_greenFunction_zero`,
  `greenFamilyLowerPoleBound_of_chartDiskFamily`.
* `exists_exhaustion_domains_and_stage_decay` packages the nested domains and stage
  Green-function decay.

#### `Reserve/RiemannSurface/ChartDiskBarriers.lean` and `FrontierBarrier.lean`

* `chartDiskFamilySet s = ⋃ i ∈ s, perronChartDisk i.1 i.2`.
* `IsProperChartDiskFamily`, `ChartDiskFamilyNoAntipodal`.
* `ChartDiskFamilyNoTangent s` — at every common frontier point of two distinct disks,
  the outward normals exist and are neither equal nor opposite; via
  `chartDiskOutwardNormal` and `ChartDiskFamilyNoTangent.noAntipodal`.
* `exists_radius_chartDiskFamily_noTangent` — generic tangency-free radius insertion.
* `frontier_chartDiskFamilySet_subset_iUnion` — frontier of the finite union is
  contained in the union of individual disk frontiers.
* `frontier_holeFilledDomain_subset_frontier` (`FrontierBarrier.lean`) — under
  `IsOpen U` and finiteness of the unbounded components,
  `frontier (holeFilledDomain U p₀) ⊆ frontier U`.
* Single-disk geometry: `closure_perronChartDisk_eq_image_closedBall`,
  `norm_extChartAt_sub_eq_of_mem_frontier_perronChartDisk`,
  `isCompact_closure_perronChartDisk`, `image_ball_extChartAt_symm`,
  `closure_chartDisk_subset_image_closedBall`.
* `ChartDiskFamilyNoTangent` is a normal/tangency condition only.  There is **no**
  lemma saying the frontier of `Ω_n` is a finite union of smooth arcs, a finite planar
  graph, a 1-manifold, or a union of regular circle arcs with transverse crossings.

**What Lean actually knows about the boundary shape.**  It knows the chain

```text
frontier (Ω_n) ⊆ frontier (U_n) ⊆ ⋃_{i ∈ s n} frontier (perronChartDisk c_i r_i),
```

and for each individual disk `frontier (perronChartDisk c r)` is the inverse-chart image
of the coordinate circle (from `closure_perronChartDisk_eq_image_closedBall` and the
norm equality on the frontier).  Thus `frontier Ω_n` is a subset of a finite union of
charts' circle images.  The tangency-free condition gives analytic non-tangency of the
circle images at common frontier points in the sense of the normal comparison, but it
does **not** package a piecewise-smooth boundary or a finite arc decomposition.  Any
Plan A route (a) or (b) that needs "finite smooth piecewise circles" or a finite planar
graph must build that lemma; it cannot be quoted from the current tree.

#### `Reserve/RiemannSurface/GreenFunction.lean` and call sites

* `GreenUniformizerAtlas.exists_globalPhi` has
  `(hsplit : HasLocallyConstantSplitting.{u, u, 0} Ω)` and constructs a cocycle
  `LocallyConstantCocycle (fun i : Ω => A.baseSet i) S1` with
  `S1 := Metric.sphere (0 : ℂ) 1`; it calls
  `exists_splitting_of_hasLocallyConstantSplitting ... hsplit cocycle`.
* `exists_global_uniformizer_of_splitting` takes the same full splitting hypothesis;
  `exists_global_uniformizer` is its `[SimplyConnectedSpace Ω]` corollary.
* `Metric.sphere (0 : ℂ) 1` is a `CommGroup` in Mathlib
  (`Mathlib/Analysis/Normed/Field/UnitBall.lean`, instance
  `Metric.sphere.instCommGroup`).  The cocycle values are therefore abelian.
* `LocalToGlobal.exists_global_root_of_splitting` uses
  `LocallyConstantCocycle U (rootsOfUnity n ℂ)`, also a commutative group.
* No consumer of `HasLocallyConstantSplitting` in the tree needs a non-commutative
  group.

#### `Reserve/RiemannSurface/UniversalCover.lean`

* `RiemannSurface.UniversalCoverConstruction.exists_countable_chartDisk_cover` supplies
  the countable chart-disk cover used by `exists_chartDiskExhaustionData`.  It is the
  right cover for the non-compact exhaustion.

#### Missing file

* `Reserve/RiemannSurface/NormalFamilies.lean` does not exist.  Related assets
  (`exists_countable_chartDisk_cover`, `CechMontel.isCompact_closure_restrict_bddHolo_of_compact`,
  `BddHolo`, locally uniform derivative convergence) are present, but the diagonal
  extraction theorem is not packaged.  This is independent of L3.

### 2.2 Mathlib assets and gaps

**Available and directly useful.**

* Path algebra and homotopy: `Mathlib/Topology/Path.lean` (`Path`, `Path.trans`,
  `Path.symm`, `Path.map`, `Path.Homotopic`), and
  `Mathlib/AlgebraicTopology/FundamentalGroupoid/Basic.lean` /
  `SimplyConnected.lean` (`Path.Homotopic.Quotient`, `SimplyConnectedSpace`,
  `simply_connected_iff_loops_nullhomotopic`, `simply_connected_iff_paths_homotopic`).
* Connected/locally path-connected glue: `PathConnectedSpace.of_locallyPathConnectedSpace`
  in `Mathlib/Topology/Connected/LocallyPathConnected.lean`.
* Covering/homotopy lifting: `Mathlib/Topology/Homotopy/Lifting.lean`:
  `IsCoveringMap.liftPath`, `liftPath_trans`,
  `liftPath_apply_one_eq_of_homotopicRel`, `monodromy`,
  `monodromy_trans_apply`, `monodromy_eq_id_iff`, `monodromy_ext_iff`,
  `existsUnique_continuousMap_lifts`,
  `IsCoveringMapOn.existsUnique_continuousMap_lifts`.
* Compactness/Lebesgue numbers: `lebesgue_number_lemma`,
  `lebesgue_number_lemma_nhds`, `lebesgue_number_of_compact_open` in
  `Mathlib/Topology/UniformSpace/Compact.lean`, and the metric versions in
  `Mathlib/Topology/MetricSpace/Pseudo/Lemmas.lean`; finite subcover and compact image
  lemmas are standard.
* Unit-sphere group: `Metric.sphere.instCommGroup` in
  `Mathlib/Analysis/Normed/Field/UnitBall.lean`.
* Complex open mapping (analytic only): `Mathlib/Analysis/Complex/OpenMapping.lean`.
  This is not topological invariance of domain and does not apply to arbitrary
  continuous `H`.
* Abstract simplicial complexes and singular homology exist as algebraic objects:
  `Mathlib/AlgebraicTopology/SimplicialComplex/Basic.lean` and
  `Mathlib/AlgebraicTopology/SingularHomology/Basic.lean`.

**Missing or materially underdeveloped.**

* No Jordan curve theorem, Schoenflies theorem, or planar separation theorem.
* No topological invariance of domain.
* No van Kampen theorem, no Alexander duality, no computation of the fundamental group
  of an open subset of `ℂ` or of a filled planar domain.
* No triangulation theorem for compact surfaces, compact manifolds with boundary, or
  finite unions of chart disks.
* No relative singular homology, no simplicial/singular-to-Čech comparison, no Čech
  cohomology for locally constant cocycles, and no bridge from singular `H₁` to
  `SimplyConnectedSpace` or to `LocallyConstantCocycle`.
* The only Mayer–Vietoris asset is sheaf-theoretic
  (`Mathlib/Topology/Sheaves/MayerVietoris.lean`); it is not a cocycle or homology
  Mayer–Vietoris theorem for this setting.
* No finite square-grid/cubical-complex API, no piecewise-linear topology, no
  regular-value/transversality theorem for maps of 2-manifolds, and no general
  winding-number API for arbitrary loops.

## 3. Detailed feasibility

### 3.1 Step 1: loop-monodromy equivalence (landed)

**Landed in `CocycleTransport.lean`.**  For a connected locally path-connected `Z`,
`LocallyConstantCocycle.hasLocallyConstantSplitting_iff_loop_transport` states:

```lean
theorem hasLocallyConstantSplitting_iff_loop_transport
    {Z : Type uΩ} [TopologicalSpace Z] [ConnectedSpace Z]
    [LocallyPathConnectedSpace Z] :
    HasLocallyConstantSplitting.{uΩ, uι, uG} Z ↔
      ∀ {ι : Type uι} (U : ι → Set Z) (hUopen : ∀ i, IsOpen (U i))
        (hUcover : (⋃ i, U i) = Set.univ),
        ∀ (G : Type uG) [Group G] (ω : LocallyConstantCocycle U G)
          (x : Z) (γ : Path x x),
          cocycleTransport hUopen hUcover ω γ = 1
```

The implementation is complete for arbitrary groups:

* `bundleCore` is the discrete `G`-bundle with right-multiplication transition maps;
  `cocycleBundleCover` proves it is a covering map.
* `cocycleTransportFrom` is the second component of the endpoint of
  `IsCoveringMap.liftPath`; `cocycleTransport` is the case of starting value `1`.
  Homotopy invariance uses `liftPath_apply_one_eq_of_homotopicRel`.
* `cocycleTransportFrom_eq_mul` is proved using continuity of the left-multiplication
  self-map of the total space (`continuous_leftMul_total`) and
  `liftPath_congr_start`.  The concatenation/reversal identities are
  `cocycleTransport_trans` / `cocycleTransport_symm`; `cocycleTransport_refl` is the
  constant-path case.
* The forward direction uses `continuous_section_of_splitting` and
  `splitting_of_continuous_section`; the converse constructs a continuous section with
  `IsLocalHomeomorph.existsUnique_continuousMap_lifts`, using
  `cocycleTransport_eq_of_loop_trivial` and `liftPath_endpoint_snd_eq_transport` to prove
  the uniqueness condition, then extracts a splitting with
  `splitting_of_continuous_section`.

`cocycleTransport_eq_of_loop_trivial` is also the reusable path-comparison lemma needed
by the Step 2 factorization.  No Step 1 work remains for the arbitrary-group interface.

### 3.2 Step 2: finite grid factorization

**Mathematical route.**  Let `H : [0,1]^2 → Y` be a nullhomotopy of a loop `γ` with
boundary in `Ω_n`.  Since `A = H⁻¹(Ω_n)` is open and contains the boundary of the
square, `K = [0,1]^2 \ A` is compact and lies in the open square.  Choose a finite
square grid fine enough that the union `N` of all closed grid cells meeting `K`:
* contains `K`;
* avoids the boundary of the square;
* is disjoint from the outer boundary.

Then the complement `[0,1]^2 \ N` maps into `Ω_n`, and `γ` is homotopic inside
`Ω_n` to the product of the boundary loops of the components of `N` (with the usual
orientation/conjugation bookkeeping).  Decompose each component boundary into simple
rectilinear grid cycles `δ_k`; each such cycle bounds a closed disk `B_k` in the square
(rectilinear Jordan).  The image `H(B_k)` is compact (and may meet the exterior
components), while `H(∂B_k) ⊆ Ω_n`.  Thus the factorization theorem is:

```lean
theorem loopTransport_eq_prod_of_gridFactorization
    -- γ a loop in Z; δ_k the simple grid loops; each δ_k homotopic to a
    -- conjugate/product as supplied by the grid data
    :
    cocycleTransport U c γ =
      (some product of conjugates of cocycleTransport U c δ_k)
```

Together with homotopy invariance of transport (Step 1), this reduces the transport of
`γ` to the individual grid cycles.

**Available assets.**  `Path`/`Path.Homotopic` and the covering lifting transport from
Step 1; compactness, finite subcover, `lebesgue_number_lemma_of_metric`,
`IsCompact.elim_finite_subcover`; convexity/connectedness of coordinate balls and
squares.

**Missing assets.**

* A formal finite square grid/cubical cell complex on `[0,1]^2` (or on a rectangle),
  with boundary paths of cells.
* A combinatorial proof that the boundary of a finite union of grid squares (a
  polyomino) decomposes into simple rectilinear cycles, handling vertices where
  components touch or where cells are only diagonally adjacent.  The generic position
  of `K` is not assumed and cannot be achieved by a simple perturbation of `H`; the
  combinatorics must handle pinches or the grid must be refined/regularized.
* A rectilinear Jordan lemma: a simple closed axis-aligned polygon divides the square
  into an inside compact region homeomorphic to a closed disk and an outside; in
  particular its boundary is nullhomotopic in the inside region in a controlled way.
  Mathlib has no Jordan theorem; even the rectilinear special case is new.
* A homotopy-in-`Ω_n` factorization lemma that turns the good-region map
  `H|_{[0,1]^2 \ N}` into an explicit path homotopy between `γ` and the product of
  component boundary loops.  This is pure finite 2D topology but still needs a careful
  construction (for example a rectangular-cell induction).

**Assessment.**  The algebraic factorization is relatively low cost once Step 1 is
available; the geometric grid/Jordan/combinatorial part is a substantial new module.
It is still elementary compared with Step 3 and should be separated behind an explicit
`GridFactorization` hypothesis so that the transport algebra can be developed and
tested before the planar combinatorics is complete.  A useful first milestone is the
abstract factorization theorem with the grid data as an assumption, followed by the
rectilinear Jordan lemma, followed by the construction of the grid data from `H`.

### 3.3 Step 3: the core boundary-separation lemma

**Intended statement.**  Let `U` be the finite chart-disk union whose hole-filled domain
is `Ω_n`, let `H : B → Y` be a continuous map from a compact 2-disk (or the closed
coordinate ball) with `H(∂B) ⊆ Ω_n`, and suppose that for every
`C ∈ unboundedComplementaryComponents U` there exists `y_C ∈ C` with
`y_C ∉ H(B)`.  Then the transport around `H(∂B)` is `1`.  In a Lean-friendly form one
first proves the omitted-point lemma and then states the transport theorem with
`∃ y_C ∈ C, y_C ∉ Set.range H`.

**Why the hypothesis is available.**  `H(B)` is compact.  If `C ⊆ H(B)`, then
`closure C ⊆ H(B)` because `H(B)` is closed in `T2Space Y`, so `closure C` would be
compact, contradicting `¬ IsCompact (closure C)` in the definition of
`unboundedComplementaryComponents`.  Thus

```lean
lemma exists_mem_unbounded_not_mem_image
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {C : Set Y} {B : Type*} [TopologicalSpace B] [CompactSpace B]
    {f : B → Y} (hf : Continuous f)
    (hC : ¬ IsCompact (closure C)) :
    ∃ y ∈ C, y ∉ Set.range f
```

is a short compactness lemma (using `IsCompact.image`, `IsCompact.isClosed`, and
`closure_minimal`).  It is true for any compact image, not only for the particular
grid disks.

**Formal routes.**

**(a) Milnor regular-value/mod-2 intersection route.**  One would pick arcs from the
omitted points `y_C` to infinity and count intersections of the disk image with them
after a small perturbation, or use a regular value and the preimage structure in the
disk.  This requires a regular-value/transversality theorem for maps between
2-manifolds, finite transverse arc structure, and a degree/winding argument.  None of
this is in Mathlib, and the tangency-free normal lemmas in `ChartDiskBarriers.lean` do
not supply it: they only control normal directions at intersections of chart-disk
frontiers, not the image of an arbitrary nullhomotopy `H` or a finite arc decomposition
of `∂Ω_n`.  In addition, `H` is only continuous, not smooth, so one would need a
piecewise-linear or topological approximation step before regular values can be used.
This route is high-cost.

**(b) Finite chart-disk boundary/finite planar graph route.**  The existing
point-set facts give

```text
∂Ω_n ⊆ ∂U_n ⊆ ⋃_{i ∈ s n} ∂(perronChartDisk c_i r_i),
```

with each individual frontier an inverse-chart image of a circle and with tangency-free
normals at intersections.  To use this to push a nullhomotopy off the unbounded
components one would need to prove that `∂Ω_n` (or the relevant frontier) is a finite
1-dimensional graph with finitely many embedded arcs and transverse vertices, and then
build a topological push-off/deformation statement.  Tangency-free does not itself
imply a formal graph structure; the chart-disk frontier is only exposed via norm
equalities and analytic chart transitions.  This route is more compatible with the
existing chart-disk lemmas than route (a), but it still needs a new local curve/arc
theory, finite graph decomposition, and a planar separation argument.  It is not a
small add-on.

**(c) Existing Mathlib topology.**  Mathlib has covering lifting and the fundamental
groupoid, which are useful for Steps 1–2, but:
* no Jordan curve theorem or planar separation;
* no invariance of domain;
* no van Kampen theorem;
* no theorem that an open subset of `ℂ` (or a filled planar domain) with connected
  complement is simply connected;
* no criterion for `SimplyConnectedSpace` of an open subset of a surface;
* no homology/Čech comparison.

`SimplyConnectedSpace` is defined through the fundamental groupoid and has instances
for contractible spaces and homeomorphism invariance, but no open-subset or planar
criterion.  `Mathlib/Analysis/Complex/OpenMapping.lean` gives the analytic open mapping
theorem, not topological invariance of domain, and `H` is only continuous.  Thus no
existing Mathlib theorem materially reduces Step 3.

**Assessment.**  Step 3 is the true hard core.  In the planar setting it encodes the
no-holes/simple-connectivity theorem for the filled domains.  A proof will require a
dedicated planar-topology or surface-topology development (rectilinear Jordan and
planar separation for route (b), or 2D transversality/arcs for route (a)).  It should
not be scheduled as a small lemma after Step 2; it is a separate high-risk work
package.  The omitted-point lemma is easy and should be factored out early, but it
does not lower the cost of the separation theorem.

### 3.4 Plan B: abelian interface plus finite 2-chain multiplicity

**Call-site audit.**

* `GreenUniformizerAtlas.exists_globalPhi` (`GreenFunction.lean`, around line 2017)
  uses `S1 := Metric.sphere (0 : ℂ) 1`; `S1` has `CommGroup`.
* `exists_global_uniformizer_of_splitting` (same file, around line 2219) passes the
  splitting hypothesis through to `exists_globalPhi`.
* `LocalToGlobal.exists_global_root_of_splitting` uses `rootsOfUnity n ℂ`, a
  commutative subgroup of `ℂˣ`.
* `LocalToGlobal.hasLocallyConstantSplitting_union`, `hasLocallyConstantSplitting_union_sets`,
  `hasLocallyConstantSplitting_of_homeomorph`, `hasLocallyConstantSplitting_chainPrefix`,
  and `exists_splitting_of_refines` are stated for arbitrary `G`, but their proofs only
  use group algebra and can be restricted to `[CommGroup G]` (with
  `[AddCommGroup A]` for the additive twin).
* `ExhaustionSplittingData.splitting` is stated with arbitrary `G`, but no downstream
  consumer in the tree requires a non-abelian group.

Thus the interface can be weakened without changing any concrete analytic use.
The cleanest options are:

1. **Change the predicate globally** from `[Group G]` to `[CommGroup G]` in
   `HasLocallyConstantSplitting` (and `[AddCommGroup A]` for
   `HasLocallyConstantAddSplitting`), updating the statements in `LocalToGlobal`,
   `GreenFunction`, and `ExhaustionSplittingData`.  Existing proofs should remain
   valid because `CommGroup` extends `Group`; the generic
   `LocallyConstantCocycle.exists_splitting` theorem can stay arbitrary-group.
2. **Keep the general predicate and add a parallel**
   `HasLocallyConstantCommSplitting` (or `HasLocallyConstantAbelianSplitting`),
   change only the consumers to it, and prove the abelian versions of the refinement,
   union, homeomorphism, chain, and chart-disk lemmas.  This avoids touching the
   existing general theorems but duplicates their statements.

Option 2's predicate and basic API have now landed in `CocycleTransport.lean`:
`HasLocallyConstantCommSplitting`,
`hasLocallyConstantCommSplitting_of_hasLocallyConstantSplitting`,
`hasLocallyConstantCommSplitting_of_simplyConnected`, and
`exists_splitting_of_hasLocallyConstantCommSplitting`.  The concrete consumers
(`GreenUniformizerAtlas.exists_globalPhi`, `exists_global_uniformizer_of_splitting`,
`exists_global_root_of_splitting`, `ExhaustionSplittingData`) have **not** yet been
moved to it; that is a later signature-only change, and the abelian L1/union/chain
lemmas still need to be added for the Step 2 path.

Either way the interface change is small-to-moderate, not the risk.  The risk is the
proof engine Plan B wants to use.

**Cost of the finite 2-chain/triangulation engine.**  To follow Forster §27-style
finite 2-chain multiplicity one needs at least:

* a finite triangulation (or a finite CW/cubical decomposition) of the compact
  exhaustion domain `Ω_n`, or of an appropriate compact piece of `Y`;
* relative/singular homology or a direct 2-chain boundary calculus in that
  triangulation;
* a proof that a locally constant cocycle splits iff its loop transport is trivial
  (Step 1), or an equivalent `H¹`-with-coefficients statement;
* a bridge from boundary loops in `Ω_n` to 2-chains in `Y`, including the fact that
  a boundary loop of a disk image is null-homologous in `Ω_n` when the disk image
  omits a point in every unbounded complementary component;
* comparison between the combinatorial chain calculus and the locally constant
  cocycle/transport formalism.

Mathlib has abstract simplicial complexes and singular chain complexes, but no
geometric realization/triangulation theorem, no relative homology or suitable
Mayer–Vietoris theorem for this problem, and no Čech-to-singular comparison.  Building
the finite triangulation alone (especially for a finite union of chart disks with
tangency-free curved boundaries) is a large project.  Even after that, the
homological argument still has to establish the same planar separation/no-holes input;
it does not bypass the topology, it replaces a direct fundamental-group argument with a
homology computation.  The cost is therefore likely **higher** than Plan A Step 3,
not lower.  Plan B is not recommended as the first route.

## 4. Comparison and recommendation

| Criterion | Plan A (arbitrary group) | Plan A with abelian restriction | Plan B (abelian + 2-chain) |
|---|---|---|---|
| Interface change | none | small/moderate refactor | small/moderate refactor |
| Step 1 loop transport | new, self-contained | new, self-contained (slightly simpler) | still needed or equivalent |
| Step 2 grid factorization | new cubical/Jordan layer | same, simpler product (no conjugates) | not needed if using global triangulation |
| Step 3 topological core | planar separation/no-holes | same, possibly via abelian winding/homology | finite triangulation + homology/separation |
| Existing Mathlib support | lifting, paths, compactness | same | abstract simplicial complexes/singular chains only |
| Main risk | Step 3 is a new planar topology library | same | triangulation + relative homology + comparison |
| Downstream fit | direct | all concrete consumers are abelian | all concrete consumers are abelian |

**Recommendation.**  Do **not** start with Plan B's finite 2-chain engine, and do not
treat Step 3 as a small corollary of the existing Čech lemmas.  The recommended route
is a hybrid:

1. **Reduce the splitting interface to commutative groups** (or add a parallel
   commutative predicate and move the concrete consumers to it).  Keep the
   arbitrary-group `LocallyConstantCocycle.exists_splitting` theorem as a reusable
   simply-connected result.  This is compatible with every concrete use in
   `GreenFunction.lean` and `LocalToGlobal.lean`.
2. **Land Step 1's loop-transport API** independently.  This is the lowest-risk
   deliverable and makes the topological obstruction explicit.
3. **Land the abstract Step 2 factorization theorem** with the geometric grid data as
   a separate hypothesis, then build the rectilinear grid/Jordan layer only if the
   factorization is to be used.
4. **Isolate Step 3 as one exact lemma** (the disk/omitted points boundary-separation
   lemma, or directly the `hasLocallyConstantSplitting_holeFilledDomain` theorem) and
   make a deliberate go/no-go decision before investing in a new planar-topology
   library.  If the team wants the least new algebra, pursue route (b) using the
   existing chart-disk boundary facts; if it wants a more global topological argument,
   route (a) requires substantially more (transversality/arc theory).  Neither is a
   quick win.
5. **In parallel, continue `NormalFamilies.lean`** because it is independent of L3 and
   is still required for the final noncompact uniformization.

A useful fallback, if Step 3 proves too costly in the current formal library, is to
keep the exact L3 target as an explicit isolated theorem with a clear interface
(`hasLocallyConstantSplitting_holeFilledDomain`) and proceed with all other Part 2
packages that consume the interface.  This is already how the tree is layered
(`GreenFunction` and `NoncompactExhaustion` do not import the proof of L3), but the
final `noncompact_uniformization` cannot be completed without eventually closing it.

## 5. Ordered work plan and acceptance criteria

### 5.1 First deliverables (smallest and most isolating)

1. **Transport API and loop-monodromy equivalence** — **landed** in
   `Reserve/RiemannSurface/CocycleTransport.lean`.
   * Exposed `LocallyConstantCocycle.bundleCore`/`cocycleBundleCover` and the covering
     statement, plus `cocycleTransportFrom`/`cocycleTransport`.
   * Proved refl/trans/symm/homotopy invariance, splitting implies trivial loop
     transport, and trivial loop transport implies splitting.
   * Acceptance met: `hasLocallyConstantSplitting_iff_loop_transport`; no `sorry`;
     targeted build passes within the two-minute limit; `#print axioms` clean.
2. **Omitted-point lemma** — **landed** in the same module as
   `exists_mem_unbounded_not_mem_image`.
   * `exists_mem_unbounded_not_mem_image` for a compact image and a component with
     non-compact closure; no continuity of `f` is needed beyond compact image.
   * Acceptance: applies to any compact `B_k` and
     `C ∈ unboundedComplementaryComponents U`; no extra assumptions.
3. **Abstract grid factorization** — new module or section of `CocycleTransport.lean`.
   * Define a `GridFactorization`/`SquareGridData` structure carrying the finite grid,
     the bad region, its components and boundary cycles, and the homotopy in `Ω_n`
     between the outer loop and the product of conjugates (or product in the abelian
     case).
   * Prove `loopTransport_eq_prod_of_gridFactorization` from Step 1.
   * Acceptance: the theorem is proved purely from the grid data and path homotopy;
     the geometric construction of the grid data is still a separate obligation.
4. **Rectilinear grid/Jordan layer** — only if Step 2 is pursued.
   * Proving the finite square-grid regularization and the simple-rectilinear-cycle
     bounds-a-disk lemma.  This is a substantial new module; it should have its own
     acceptance tests (no `sorry`, no new axioms, clean targeted build).
5. **Boundary-separation core** — the single hard target.
   * State and prove `boundaryTransport_trivial_of_disk_misses_unbounded` (or the
     directly stated `hasLocallyConstantSplitting_holeFilledDomain`).
   * Acceptance: for a compact disk `B` with `H(∂B) ⊆ Ω_n` and omitted points in every
     `C ∈ unboundedComplementaryComponents U`, `cocycleTransport` around the boundary
     is trivial; then derive `hasLocallyConstantSplitting_holeFilledDomain` and the
     bundled `exists_exhaustion_splitting` / `ExhaustionSplittingData`.

### 5.2 Acceptance criteria for the complete L3 closure

* A theorem `hasLocallyConstantSplitting_holeFilledDomain` (or the bundled
  `exists_exhaustion_splitting`) with the hypotheses of the target in §0 and with
  `HasLocallyConstantSplitting ↥(E.Ω n)` for every `n`.
* If the abelian refactor is taken: the same statement with the commutative predicate,
  and all concrete consumers (`GreenFunction`'s `exists_global_uniformizer_of_splitting`,
  `exists_global_root_of_splitting`, `ExhaustionSplittingData.splitting`) updated
  consistently.
* No `sorry`, `admit`, new axioms, `opaque`, `unsafe`, `implemented_by`, or
  `native_decide`; targeted module builds within the two-minute limit; `#print axioms`
  on the splitting theorems reports only `propext`, `Classical.choice`, `Quot.sound`.
* The existing `LocalToGlobal` L1/L2/two-set gluing theorems remain available; no
  downstream module imports a proof of L3 to define its interface.

## 6. Risks and open subtleties

1. **Exact complement description of `E.Ω n` is not yet proved.**  `holeFilledDomain U p₀`
   is a single component `connectedComponentIn (holeFilledCore U) p₀` of the
   hole-filled core, not definitionally all of `holeFilledCore U`.  The current tree
   proves `isConnected_holeFilledDomain`, `frontier_holeFilledDomain_subset_frontier`,
   and `exists_unboundedComponent_closure_of_not_mem_holeFilledDomain` for points in
   `closure Ω`, but it does **not** prove
   `holeFilledCore U = holeFilledDomain U p₀` (or even that every point of
   `Y \ Ω` lies in the closure of an unbounded component) for the stage sets.  The
   intended Step 3 uses the description `Y \ Ω_n = ⋃_j closure C_j`; before relying on
   it, prove the missing equality/containment for the concrete preconnected finite
   chart-disk stages (likely using the finite chart-disk/tangency-free geometry and the
   fact that every bounded complementary component is attached to `U` through the
   filled core).  If this fails, the Step 3 hypothesis must be restated in terms of the
   actual complement components of `Ω_n`, and the omitted-point lemma may need a
   different argument for any bounded leftover components.
2. **`H(B)` compactly omits points at the right stage.**  The omitted-point lemma is
   now landed as `exists_mem_unbounded_not_mem_image`; it can be applied only when
   `H(B)` is compact and `¬ IsCompact (closure C_j)`.  For a grid disk `B_k` this means
   using the **closed** disk/compact polyomino and ensuring `H(∂B_k) ⊆ Ω_n`; an open or
   half-open cell is not enough.  Also, the points `y_j` depend on `H`; there is no
   single finite set chosen before `H`.
3. **`H` is only continuous.**  The tangency-free normal lemmas in
   `ChartDiskBarriers.lean` are analytic facts about chart transitions and
   chart-disk frontiers.  They do not imply any smoothness/transversality of a general
   nullhomotopy `H`; route (a) would need an approximation/PL step or a purely
   topological argument.
4. **Boundary shape gap.**  `frontier Ω_n ⊆ ⋃_i frontier D_i` is known, and each
   individual `frontier D_i` is a circle image in its chart.  It is **not** known in
   Lean that `frontier Ω_n` is a finite union of arcs, a finite graph, or a
   1-manifold, nor that its intersections are transverse in a formal sense.  The
   tangency-free condition gives normal non-tangency at common frontier points, which
   is suggestive but not a formal boundary-regularity theorem.
5. **Step 2 grid wildness.**  `K = H⁻¹(Y \ Ω_n)` is an arbitrary compact subset of the
   square.  It can have infinitely many components or touch grid vertices/edges.  The
   grid regularization and the decomposition into simple rectilinear cycles must
   handle pinches/diagonal contacts; one cannot assume a generic perturbation of `H`.
6. **Non-abelian vs abelian.**  Plan A's arbitrary-group factorization needs ordered
   conjugates; the abelian reduction removes conjugates and is cheaper, but changes
   the interface statements in several files.  The existing arbitrary-group
   `LocallyConstantCocycle.exists_splitting` remains useful and should be retained.
   If the interface is left arbitrary, Plan B's homology approach is unavailable
   without further work.
7. **`NormalFamilies.lean` is a separate risk.**  It has no file and no diagonal
   extraction theorem; it is independent of L3 and should be pursued in parallel, but
   the final noncompact uniformization still needs both.
8. **No shortcut from `SimplyConnectedSpace Y` to `HasLocallyConstantSplitting Ω_n`.**
   The whole point of L3 is that the exhaustion domains are not `Y` and the existing
   hole-filled-domain point-set lemmas do not prove their splitting.  Any new attempt
   should be evaluated by whether it reduces to a genuinely proved planar/separation
   lemma, not by whether it merely restates Mayer–Vietoris for a chosen cover.

# Existing Riemann-surface material

A catalogue of the main definitions and results already formalized in the repositories
available to the project, organized by topic. It is intentionally selective: it lists the
main objects and theorem statements, not every helper lemma. The emphasis is on the
analytic/geometric side of a Riemann-surface theory, while recording the algebraic
function-field and cohomological material that carries the same objects.

## Sources and conventions

- `Mathlib` — Mathlib at commit `5ed2965256430c3649e86755f9576b54eca72435`
  (Lean `v4.34.0`); paths are relative to `Mathlib/`.
- `FLTForHuman` — the ported tree in `lean/FLTForHuman/`; paths are relative to
  `FLTForHuman/`.
- `FLT@aa2d8b3` — the pin `anthropics/fermats-last-theorem` at commit `aa2d8b34`;
  paths are relative to the repository root.
- `jacobian-challenge` — `mrdouglasny/jacobian-challenge`; paths are relative to the
  repository root. Entries under `Jacobians/Vendor/` and `vendor/` are vendored material
  inside that repository.
- `Reserve` — the workspace reserve tree in `lean/Reserve/`; cited only for retired bridge
  records and status notes, not as a source for the `FLTForHuman` port.
- `X` is a compact connected complex 1-manifold, i.e. a type with the appropriate
  `TopologicalSpace`, `ChartedSpace ℂ X`, `IsManifold 𝓘(ℂ) ω X`, `T2Space`,
  `CompactSpace`, and `ConnectedSpace` instances. There is no single bundled
  `RiemannSurface` structure.
- Entries marked `[sorry]` or `[axiom]` are not proved in the indicated source;
  historical `AX_` names are marked as they currently stand.
- Pure category-theory foundations (categories, functors, natural transformations,
  universes) are excluded. In particular, Mathlib's site-level sheaf-cohomology API and
  its category-theoretic long exact sequence/Mayer–Vietoris material are not listed;
  analytic/algebraic sheaf and Čech content is listed where it exists.
- In jacobian-challenge, `Jacobians/Vendor/Kirov/` is a selected copy of Kirov's
  forms/genus/line-integral code, while the full Kirov–Dolbeault port used by Layer 3 is
  `vendor/kirov-dolbeault-port/KirovDolbeault/` (imported as `KirovDolbeault`).
  `vendor/kirov-jacobian-claude-dolbeault/` is a near-duplicate of that port; citations
  use the canonical port where possible.  Where the two vendored trees disagree (for
  example on the status of the period-lattice/Hodge obligations), the canonical port's
  current statement is quoted unless a historical `sorry` is explicitly being recorded.

## Riemann-surface foundations and function-field objects

### jacobian-challenge

- **`HolomorphicOneForm`** (`abbrev`): the ℂ-vector space of holomorphic 1-forms on `X`, realized as chart-local coefficient families satisfying analyticity on each chart target and the cotangent cocycle `coeff_x(z) = coeff_y(φ_y(φ_x⁻¹ z)) · D(φ_y∘φ_x⁻¹)(z)(1)`. Source: `Jacobians/RiemannSurface/OneForm.lean:146-178`; predicates at `:97`, `:116`, `:135`.
- **`instFiniteDimOneForms`** (`instance`/theorem): `FiniteDimensional ℂ (HolomorphicOneForm X)` for every compact Riemann surface; formerly the axiom `AX_FiniteDimOneForms`, now derived from Kirov’s Montel compactness via the injective cotangent-section bridge. Source: `Jacobians/Axioms/FiniteDimOneForms.lean:43`.
- **`genus`** (`def`): `g(X) := dim_ℂ H⁰(X, Ω¹_X) = dim_ℂ HolomorphicOneForm X`. Source: `Jacobians/RiemannSurface/Genus.lean:39`.
- **`genus_eq_of_biholo`** (`theorem`): genus is invariant under a biholomorphism `X ≃ Y`. Source: `Jacobians/RiemannSurface/GenusInvariance.lean:56`.
- **`AX_genus_eq_zero_iff_homeo`** (`theorem`): `g(X)=0 ↔ X` is homeomorphic to the 2-sphere. Formerly uniformization axiom; current theorem. Source: `Jacobians/Axioms/Uniformization0.lean:54`.
- **`MeromorphicFunctionField`** (`def`): the multiplicative group of nonzero global meromorphic functions on `X`, represented by functions modulo equality on every punctured neighborhood. Source: `Jacobians/RiemannSurface/MeromorphicFunctionField.lean:364`; representative structure `MeromorphicFunctionField.Rep` at `:47`.
- **`MeromorphicFunctionField.divisor`** (`def`): `div(f) = Σ_p ord_p(f)·p`, a finite-support integer divisor. Source: `Jacobians/RiemannSurface/MeromorphicFunctionField.lean:436`; `divHom : MeromorphicFunctionField X →* Multiplicative (Divisor X)` at `:453`.
- **`PrincipalDivisors`** (`def`): the subgroup of divisors of nonzero global meromorphic functions, i.e. the image of `divHom`. Source: `Jacobians/RiemannSurface/MeromorphicFunctionField.lean:474`.
- **`MeroField`** (`abbrev`): global meromorphic functions modulo germ-zero representatives, so `ord_p` descends to a well-defined `WithTop ℤ`-valued order. Source: `Jacobians/RiemannSurface/Cohomology/RiemannRochSpace.lean:155`; quotient construction at `:117-155`, `orderAtField` at `:175`.
- **`IsMeromorphic` / `MeromorphicFunction`** (`def`/`structure`, Kirov port): manifold-level meromorphic functions and the bundled type used by the Dolbeault port. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Abel.lean:51-65`.
- **`MeromorphicOneForm`** (`structure`): global meromorphic 1-forms as cotangent-bundle sections with meromorphic chart coefficient; `formOrderW` gives the order at a point. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/MeromorphicOneFormSystem.lean:73`, `:200`.
- **`toP1`** (`def`): a meromorphic function as a holomorphic map `X → ℙ¹` sending poles to `∞`; `toP1_contMDiff` proves holomorphicity. Source: `Jacobians/RiemannSurface/MeromorphicToP1.lean:626`, `:634`.
- **`MeromorphicFunction.deg_div`** (`theorem`, Kirov port): every principal divisor has degree zero, `deg(div f)=0`. Source: `vendor/kirov-jacobian-claude-dolbeault/Jacobians/RiemannRoch.lean:76`; main-project counterpart `deg_divisor_eq_zero` at `Jacobians/RiemannSurface/Cohomology/DegreeTheorem.lean:337`.
- **`AX_BranchLocus`** (`theorem`): for nonconstant holomorphic `f : X → Y` between compact Riemann surfaces there is a common degree `d>0` with `Σ_{p∈f⁻¹(q)} localOrder f p q = d` for all `q`, and the branch locus is finite. Source: `Jacobians/Axioms/BranchLocus.lean:202`; `localOrder` at `:72`.
- **`degreeImpl`** (`def`): degree of a holomorphic map, `0` for constant maps and the weighted fibre count otherwise. Source: `Jacobians/Axioms/AbelJacobiMap.lean:1999`; agreement with the Dolbeault fibre degree `degreeImpl_eq_degreeFiber` at `:2011`.
- **`degreeFiber`** (`abbrev`): Kirov-port fibre-cardinality degree at a regular value; well-definedness from any regular-value witness. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Degree.lean:37`; `degreeFiber_eq_card_of_regularWitness` at `:57`.
- **`exists_properMapDegree_proven`** (`theorem`): for a meromorphic function `f`, `zerosCount f = polesCount f = d` for some `d`. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/ProperMapDegreeSheets.lean:953`.

### Mathlib / FLTForHuman / FLT pin

- **ParamData** (`structure`): chart data on the place space over `ℂ`: a radius `ρ v`, a branch
  `γ v : ℂ → Place ℂ F` of the local-parameter correspondence with `γ v 0 = v`, a local parameter
  `t v` of order one, and the meromorphic-order dictionary for readings along `γ v`.
  Source: `FLTForHuman/AlgebraicCurve/Place/ChartedSpace.lean:85-102`.
- **nonempty_paramData** (`theorem`): such chart data exist for a one-variable function field over
  `ℂ`. Source: `FLTForHuman/AlgebraicCurve/Place/ChartedSpace.lean:104-117`.
- **ParamData.chart** (`def`): at each place, the chart `Place ℂ F ⇀ ℂ` given by the local branch.
  Source: `FLTForHuman/AlgebraicCurve/Place/ChartedSpace.lean:150-165`.
- **ParamData.core** (`def`): the `ChartedSpaceCore ℂ (Place ℂ F)` whose atlas consists of the
  charts `P.chart v` with analytic transition maps. Source:
  `FLTForHuman/AlgebraicCurve/Place/ChartedSpace.lean:224-238`.
- **ParamData.isManifold** (`theorem`): `Place ℂ F` is a complex `ω`-manifold for the charted-space
  structure generated by `ParamData`. Source:
  `FLTForHuman/AlgebraicCurve/Place/ChartedSpace.lean:258-267`.
- **ParamData.orderClause** (`theorem`): every nonzero `f : F` reads in every chart as a meromorphic
  function whose meromorphic order at the place is `v.ord f`. Source:
  `FLTForHuman/AlgebraicCurve/Place/ChartedSpace.lean:285-299`.
- **ParamData.t2Space** (`theorem`): the chart topology is Hausdorff. Source:
  `FLTForHuman/AlgebraicCurve/Place/ChartedSpace.lean:350-383`.
- **ParamData.compactSpace** (`theorem`): the place space is compact, by the finite-disc cover.
  Source: `FLTForHuman/AlgebraicCurve/Place/ChartedSpace.lean:386-402`.
- **ParamData.connectedSpace** (`theorem`): the place space is connected, by the maximum-modulus
  argument. Source: `FLTForHuman/AlgebraicCurve/Place/ChartedSpace.lean:404-420`.
- **exists_chartedSpace_meromorphicOrderAt_evalAt_eq_ord_complex** (`theorem`): the place space
  `Place ℂ F` carries a topology and complex charted-space structure making it a connected compact
  Hausdorff complex manifold, with the meromorphic-order dictionary for every nonzero function.
  Source: `FLTForHuman/AlgebraicCurve/Place/ChartedSpace.lean:425-443`.
- **IsFunctionField.surface** (`def`): a chosen `ParamData F` for a one-variable function field,
  installing the complex-manifold instances on `Place ℂ F`. Source:
  `FLTForHuman/AlgebraicCurve/AbelJacobi/Surface.lean:75-79`.
- **Place.pathConnectedSpace** (`theorem`): the place space of a connected complex curve is path
  connected. Source: `FLTForHuman/AlgebraicCurve/Place/PathConnected.lean:28-32`.
- **Place.nonempty_path** (`theorem`): any two places are joined by a path. Source:
  `FLTForHuman/AlgebraicCurve/Place/PathConnected.lean:34-37`.
- **Place.isPathConnected_compl_finset** (`theorem`): the complement of a finite set of places is
  path connected. Source: `FLTForHuman/AlgebraicCurve/Place/PathConnected.lean:304-347`.
- **connectedSpace_of_chartedSpace_of_meromorphicOrderAt_eq_ord_complex** (`theorem`): the
  connectedness criterion from the meromorphic-order dictionary alone. Source:
  `FLTForHuman/AlgebraicCurve/Place/ComplexDictionary.lean:297-310`.
- **ChartsReadOrd** (`class`): the chart reading property for every nonzero function.
  Source: `FLTForHuman/AlgebraicCurve/AbelJacobi/Surface.lean:103-110`.
- **chartsRead** (`theorem`): the chart reading property holds for `IsFunctionField ℂ F`. Source:
  `FLTForHuman/AlgebraicCurve/AbelJacobi/Surface.lean:115-119`.

## Complex-manifold and analytic infrastructure

### Mathlib / FLTForHuman / FLT pin

- **ChartedSpace** (`class`, Mathlib): a topological space covered by charts to a model space.
  Source: `Mathlib/Geometry/Manifold/ChartedSpace.lean:141-149`.
- **IsManifold** (`class`, Mathlib): smoothness of chart transitions on a charted space.
  Source: `Mathlib/Geometry/Manifold/IsManifold/Basic.lean:779-785`.
- **MDifferentiable** (`def`, Mathlib): complex differentiability of a map between complex
  manifolds, expressed in charts. Source: `Mathlib/Geometry/Manifold/MFDeriv/Defs.lean:278-282`.
- **AnalyticAt** (`def`, Mathlib): existence of a convergent power-series expansion at a point.
  Source: `Mathlib/Analysis/Analytic/Basic.lean:110-111`.
- **AnalyticOnNhd** (`def`, Mathlib): analyticity in a neighbourhood of every point of a set.
  Source: `Mathlib/Analysis/Analytic/Basic.lean:120-122`.
- **MeromorphicAt** (`def`, Mathlib): `f` is meromorphic at `x` iff some `(z-x)^n f` is analytic at
  `x`. Source: `Mathlib/Analysis/Meromorphic/Basic.lean:38-39`.
- **MeromorphicOn** (`def`, Mathlib): meromorphic at each point of a set. Source:
  `Mathlib/Analysis/Meromorphic/Basic.lean:496-496`.
- **Meromorphic** (`def`, Mathlib): meromorphic at every point of the field. Source:
  `Mathlib/Analysis/Meromorphic/Basic.lean:762-762`.
- **meromorphicOrderAt** (`def`, Mathlib): order of a meromorphic function at a point, valued in
  `WithTop ℤ`. Source: `Mathlib/Analysis/Meromorphic/Order.lean:50-55`.
- **MeromorphicOn.divisor** (`def`, Mathlib): divisor of a meromorphic function on a subset of a
  field, mapping `z` to its meromorphic order (zero if infinite). Source:
  `Mathlib/Analysis/Meromorphic/Divisor.lean:41-44`.
- **AnalyticAt.meromorphicOrderAt_nonneg** (`theorem`, Mathlib): an analytic function has
  nonnegative meromorphic order. Source:
  `Mathlib/Analysis/Meromorphic/Order.lean:315-316`.
- **MeromorphicAt.eventually_eq_zero_or_eventually_ne_zero** (`theorem`, Mathlib): isolated-zero
  alternative for meromorphic functions. Source:
  `Mathlib/Analysis/Meromorphic/Basic.lean:49-53`.
- **norm_eventually_eq_of_isLocalMax** (`theorem`, Mathlib): maximum-modulus principle in local
  form for complex-differentiable functions on `ℂ`. Source:
  `Mathlib/Analysis/Complex/AbsMax.lean:211-214`.
- **liouville_theorem_aux** (`theorem`, Mathlib): bounded entire functions are constant (analytic
  Liouville theorem). Source: `Mathlib/Analysis/Complex/Liouville.lean:92-96`.
- **AnalyticOnNhd.is_constant_or_isOpen** (`theorem`, Mathlib): a nonconstant analytic map on a
  preconnected open set is open. Source:
  `Mathlib/Analysis/Complex/OpenMapping.lean:166-175`.
- **analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt** (`theorem`, Mathlib):
  removable-singularity criterion. Source:
  `Mathlib/Analysis/Complex/RemovableSingularity.lean:36-38`.
- **eqOn_of_preconnected_of_eventuallyEq** (`theorem`, Mathlib): identity theorem for analytic
  functions on a preconnected set. Source:
  `Mathlib/Analysis/Analytic/Uniqueness.lean:223-232`.
- **Complex.norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax** (`theorem`, Mathlib):
  maximum-modulus principle on a complex manifold. Source:
  `Mathlib/Geometry/Manifold/Complex.lean:57-60`.
- **MDifferentiable.isLocallyConstant / MDifferentiable.exists_eq_const_of_compactSpace**
  (`theorem`, Mathlib): a complex-differentiable function on a compact connected complex manifold
  is constant. Source: `Mathlib/Geometry/Manifold/Complex.lean:156-173`.
- **exists_forall_eventuallyEq_const_of_meromorphicOrderAt_nonneg** (`theorem`, FLTForHuman): a
  meromorphic function of nonnegative order on a compact connected complex manifold is eventually
  constant in every chart. Source:
  `FLTForHuman/Analysis/Complex/MeromorphicConstancy.lean:203-213`.

## Covering spaces, finite covers, and branched covers

### jacobian-challenge

- **`FiniteFamily` / `FiniteCover` / `IsLeray`** (`structure`/`def`, Kirov): finite open families, finite covers, and simply-connected (thus `O`-acyclic) cover condition. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/CechComplex.lean:35`, `:44`, `:63`.
- **`monodromy_mk` / `monodromy_injective` / `monodromy_surjective`** (`theorem`, main): monodromy action of a covering map on fibres; path classes in the base identify with fibre points when the total space is simply connected/path connected. Source: `Jacobians/Topology/CoveringPi1.lean:38`, `:52`, `:84`.
- **`pathClassEquivFiber` / `pi1EquivFiber`** (`def`, main): `π₁(X, x₀)` is the fibre of a universal/simply-connected covering. Source: `Jacobians/Topology/CoveringPi1.lean:96`, `:101`.
- **`deckMulEquivPi1`** (`def`, main): for a quotient covering by a free properly discontinuous group action, the deck group is isomorphic to the fundamental group; `deckHom` at `:173`. Source: `Jacobians/Topology/CoveringPi1.lean:209`.
- **`SimpleConnectedGoodCover`** (`structure`, main): finite simply connected good cover; `fundamentalGroup_fg_of_goodCover` proves finite generation of `π₁`. Source: `Jacobians/Topology/FiniteGoodCover.lean:272`, `:369`.
- **`pi1EquivLattice` / `h1EquivLattice`** (`def`, main): for `V ⧸ Λ` with `V` simply connected and `Λ` discrete, `π₁(V/Λ,0) ≅ Λ` and `H₁(V/Λ,ℤ) ≅ Λ`; `isCoveringMap_quotientAddGroup_mk'` at `:52`. Source: `Jacobians/RiemannSurface/QuotientCoveringPi1.lean:286`, `:340`.
- **`BranchedCoverData`** (`structure`, Wallace): packaged branched-cover data for `f:X→Y` with local ramification indices, finite fibres, constant weighted fibre count, finite ramified locus and local bijectivity at unramified points. Source: `Jacobians/Vendor/Wallace/HolomorphicForms/BranchedCover.lean:75`.
- **`BranchedCoverData.weightedFiberCard` / `branchedDegree`** (`def`, Wallace): weighted fibre cardinality and the branched degree; `branchedDegree_eq_weightedFiberCard` and `branchedDegree_pos` are proved. Source: `Jacobians/Vendor/Wallace/HolomorphicForms/BranchedCover.lean:171`, `:182`, `:192`, `:216`.
- **`BranchedCoverData.localInverseAt`** (`def`, Wallace): local inverse at an unramified point, with inverse property on a neighborhood. Source: `Jacobians/Vendor/Wallace/HolomorphicForms/BranchedCover.lean:134`, `:146`.
- **`localOrder` / `localOrder_pow` / `AX_BranchLocus`** (`def`/`theorem`, main): local ramification multiplicity and the common weighted-degree/finite-branch-locus theorem for nonconstant holomorphic maps. Source: `Jacobians/Axioms/BranchLocus.lean:72`, `:89`, `:202`.
- **`isProperMap_of_contMDiff` / `isOpenMap_of_nonconstant` / `surjective_of_nonconstant`** (`theorem`, Kirov): a holomorphic map from a compact Riemann surface is proper; a nonconstant one is open and surjective. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/PeriodLattice.lean:1321`, `:1295`, `:1307`.
- **`isCoveringMapOn_compl_branchLocus`** (`theorem`, Kirov): a nonconstant holomorphic map between compact Riemann surfaces restricts to a covering map over the complement of its finite branch locus; `isCoveringMap_restrictPreimage_compl_branchLocus` gives the corestricted form. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/PeriodLattice.lean:1526`, `:1560`.
- **`LocalSheetSystem`** (`structure`, Kirov): local sheet system of a branched cover over a base neighborhood, used to sum pullbacks over sheets and prove off-branch holomorphicity of the trace. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/TraceForm.lean:267`; `traceFun_eq_sum_sheetPullback` at `:326`.

### Mathlib / FLTForHuman / FLT pin

- **IsEvenlyCovered** (`def`): a point `x` has an evenly covered neighbourhood, i.e. a trivialization
  of the inverse image over `x` with discrete fibre `I`. Source: `Mathlib/Topology/Covering/Basic.lean:40-42`.
- **IsCoveringMapOn** (`def`): `f` is a covering map over a subset `s` of the base. Source:
  `Mathlib/Topology/Covering/Basic.lean:198-199`.
- **IsCoveringMap** (`def`): `f` is a covering map over the whole base. Source:
  `Mathlib/Topology/Covering/Basic.lean:288-289`.
- **IsClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn** (`theorem`): a closed map with finite
  fibres that is a local homeomorphism over `s` is a covering map on `s`. Source:
  `Mathlib/Topology/Covering/Basic.lean:559-563`.
- **Complex.isCoveringMap_exp** (`theorem`): `exp : ℂ → ℂˣ` is a covering map. Source:
  `Mathlib/Analysis/Complex/CoveringMap.lean:42-43`.
- **Complex.isCoveringMapOn_exp** (`theorem`): `exp : ℂ → ℂ` is a covering map on `ℂ \ {0}`.
  Source: `Mathlib/Analysis/Complex/CoveringMap.lean:45-46`.
- **Polynomial.isCoveringMapOn_eval** (`theorem`): polynomial evaluation is a covering map away
  from the image of the critical locus; this is the basic finite branched-covering statement.
  Source: `Mathlib/Analysis/Complex/CoveringMap.lean:56-57`.
- **isCoveringMap_npow** (`theorem`): `z ↦ z^n` is a covering map on `𝕜 \ {0}` when `n ≠ 0` in `𝕜`.
  Source: `Mathlib/Analysis/Complex/CoveringMap.lean:73-74`.
- **Place.card_fiber_eq_finrank_adjoin_of_ord_eq_one** (`theorem`): for a transcendental
  `f : F` over `ℂ`, an unramified fibre of `Place ℂ F → ℂ`, `w ↦ evalAt w f`, has cardinality
  `finrank (adjoin ℂ {f}) F`, the degree of the map. Source:
  `FLTForHuman/AlgebraicCurve/Place/FiberDegree.lean:891-903`.
- **AlgebraicCurve.isCoveringMapOn_evalAt** (`theorem`): for a transcendental `f : F`, evaluation at
  `f` on places where `f` is integral is a covering map away from a finite branch set `B`, and every
  fibre over `t ∉ B` has cardinality `[F : ℂ(f)]`. Source:
  `FLTForHuman/AlgebraicCurve/Place/CoveringMap.lean:1102-1125`.
- **AlgebraicCurve.isCoveringMapOn_evalAt** (`theorem`, pin): the pin statement of the same finite
  covering/fibre-degree theorem. Source:
  `FLT@aa2d8b3:Theorems/Thm_AlgebraicCurve_isCoveringMapOn_evalAt.lean:15-35`.
- **Place.exists_finset_forall_exists_localParam_eq_complex** (`theorem`): the chart branches
  `γ v` with radii `ρ v` around the places admit a finite subcover by closed discs, giving
  compactness and the finite-cover engine. Source:
  `FLTForHuman/AlgebraicCurve/Place/FiniteCover.lean:636-647`.
- **Place.exists_localParam_meromorphicOrderAt_evalAt_eq_ord_complex** (`theorem`): at every place
  `v` there are a local parameter `t` of order `1` and a disc/branch `γ` along which every nonzero
  function has meromorphic order equal to `ord_v`. Source:
  `FLTForHuman/AlgebraicCurve/Place/LocalParamDatum.lean:445-479`.
- **Place.sum_ramification_evalAt_eq** (`theorem`): the ramification/decomposition sum formula
  relating fibre orders, the number of poles, `2 · dim regularDifferentials - 2`, and the degree
  `[F : ℂ(f)]`. Source:
  `FLTForHuman/AlgebraicCurve/Place/RamificationFinsum.lean:372-393`.

## Divisors, linear systems, and Riemann–Roch spaces

### jacobian-challenge

- **`Divisor`** (`abbrev`): `Divisor X := FreeAbelianGroup X`, the group of formal integer combinations of points. Source: `Jacobians/RiemannSurface/Divisor.lean:30`.
- **`Divisor.deg`** (`def`): `deg(Σ n_P·P) := Σ n_P`, as an additive homomorphism `Divisor X →+ ℤ`. Source: `Jacobians/RiemannSurface/Divisor.lean:43`.
- **`Effective`** (`def`): `D` is effective iff every coefficient of `D` is nonnegative. Source: `Jacobians/RiemannSurface/Cohomology/RiemannRochSpace.lean:40`.
- **`riemannRochSpace`** (`def`): `L(D) := { F ∈ MeroField X | ∀p, -coeff_p(D) ≤ ord_p(F) }`, the germ-quotient model of `H⁰(X, O(D))`. Source: `Jacobians/RiemannSurface/Cohomology/RiemannRochSpace.lean:294`.
- **`h0`** (`abbrev`): `h⁰(D) := dim_ℂ L(D)`. Source: `Jacobians/RiemannSurface/Cohomology/RiemannRochBase.lean:98`.
- **`riemannRochSpace_mono`** (`theorem`): if `D ≤ D'` coefficientwise then `L(D) ⊆ L(D')`. Source: `Jacobians/RiemannSurface/Cohomology/RiemannRochFinite.lean:29`.
- **`riemannRochSpace_finiteDimensional`** (`theorem`): `L(D)` is finite-dimensional for every divisor; discharged via the elementary bound `ℓ(D) ≤ 1 + deg D⁺`. Source: `Jacobians/RiemannSurface/Cohomology/RiemannRochBase.lean:465`.
- **`h0_zero`** (`theorem`): `L(0)=ℂ`, so `h⁰(0)=1` (global holomorphic functions on a compact Riemann surface are constant). Source: `Jacobians/RiemannSurface/Cohomology/RiemannRochBase.lean:471`.
- **`riemannRochSpace_eq_bot_of_deg_neg'`** (`theorem`): if `deg D < 0` then `L(D)=0` (negative-degree vanishing). Source: `Jacobians/RiemannSurface/Cohomology/DegreeTheorem.lean:428`.
- **`linearSystem`** (`def`, Kirov port): the complete linear system `L(D) = { f | div f ≥ -D }` as a ℂ-submodule of `MeromorphicFunction X`. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/LinearSystem.lean:232`.
- **`germZeroSubmodule`** (`def`, Kirov port): the removable-singularity "junk" subspace; quotienting it out is needed for the genuine finite `l(D)`. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/LinearSystem.lean:252`.
- **`lDim`** (`def`, Kirov port): `l(D) := dim_ℂ (L(D)/germZero)`; `lDim_zero_eq_one : l(0)=1`. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/LinearSystem.lean:269`, `:302`.
- **`lSysModule`** (`abbrev`, Kirov port): the junk-free linear-system module `L(D)/germZero`, used by the Serre/RR ladder. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/CanonicalFormIso.lean:63`.
- **`lDim_eq_zero_of_deg_neg`** (`theorem`, Kirov port): `deg D < 0 ⇒ l(D)=0`. Source: `vendor/kirov-jacobian-claude-dolbeault/Jacobians/RiemannRoch.lean:90`.
- **`exists_riemannRoch_divisor`** (`theorem`, Kirov port): there exists a canonical divisor `K` with `l(D)-l(K-D)=deg D+1-g` for all `D`; proved via the Dolbeault ladder. Source: `vendor/kirov-jacobian-claude-dolbeault/Jacobians/RiemannRoch.lean:60`.
- **`lDim_canonical_eq_genus` / `deg_canonical`** (`theorem`, Kirov port): from Riemann–Roch, `l(K)=g` and `deg K = 2g-2`. Source: `vendor/kirov-jacobian-claude-dolbeault/Jacobians/RiemannRoch.lean:129`, `:137`.
- **`lDim_canonical_eq_genus` / `deg_canonical` main-project forms**: `h0_canonical : h⁰(K)=g` and `canonicalDivisor_deg : deg K = 2g-2`. Source: `Jacobians/RiemannSurface/Cohomology/RiemannRochAPI.lean:86`, `:95`.

### Mathlib / FLTForHuman / FLT pin

- **Divisor** (`abbrev`): divisors as finitely supported `ℤ`-valued functions on places.
  Source: `FLTForHuman/AlgebraicCurve/Defs/Divisor.lean:33-33`.
- **Divisor.degree** (`def`): `deg D = ∑_v D(v) · deg(v)`. Source:
  `FLTForHuman/AlgebraicCurve/Defs/Divisor.lean:39-40`.
- **Divisor.IsPrincipal** (`def`): `D` is principal if `D = div(f)` for some nonzero `f : F`.
  Source: `FLTForHuman/AlgebraicCurve/Defs/Divisor.lean:59-59`.
- **Divisor.principal** (`def`): the subgroup of principal divisors. Source:
  `FLTForHuman/AlgebraicCurve/Defs/Divisor.lean:61-71`.
- **HasPrincipalDivisors** (`class`): every nonzero function has a divisor, and every such divisor
  has degree zero. Source: `FLTForHuman/AlgebraicCurve/Defs/Divisor.lean:78-80`.
- **Divisor.degZero** (`def`): the subgroup of degree-zero divisors. Source:
  `FLTForHuman/AlgebraicCurve/Defs/Divisor.lean:54-54`.
- **riemannRochSpace** (`def`): `L(D) = {f ∈ F | ∀ v, f = 0 ∨ -D(v) ≤ ord_v(f)}`. Source:
  `FLTForHuman/AlgebraicCurve/Defs/Repartitions.lean:113-125`.
- **mem_riemannRochSpace_iff** (`theorem`): the pointwise order characterization of `L(D)`.
  Source: `FLTForHuman/AlgebraicCurve/Defs/Repartitions.lean:127-130`.
- **PoleDivisorPackage** (`structure`): data controlling the pole divisor of a transcendental tower;
  used for the pole-divisor filtration of `L(mD)`. Source:
  `FLTForHuman/AlgebraicCurve/Defs/PoleDivisorPackage.lean:20-43`.
- **Divisor** (`abbrev`, pin): pin divisors. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_DivisorClassGroup.lean:179-179`.
- **Divisor.degree** (`def`, pin): pin degree homomorphism. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_DivisorClassGroup.lean:185-186`.
- **Divisor.IsPrincipal** (`def`, pin): pin principal-divisor predicate. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_DivisorClassGroup.lean:198-198`.
- **repartitions** (`def`, pin): the `F`-subalgebra of adeles/repartitions on places. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_Repartitions.lean:51-55`.
- **riemannRochSpace** (`def`, pin): pin `L(D)`. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_Repartitions.lean:105-117`.
- **lSpaceOn** (`def`, pin): sections of `L(D)` over a subset `S` of places, used for the two-chart
  Čech complex. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_CechSectionsOfDivisor.lean:14-21`.
- **Place** (`structure`, pin): a place of a function field as a discrete valuation ring inside `F`
  containing the constants. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_DivisorClassGroup.lean:22-30`.
- **Place** (`structure`): the ported place structure with the same valuation-subring interface.
  Source: `FLTForHuman/AlgebraicCurve/Defs/Place.lean:37-45`.
- **Place.ord** (`def`): the normalized discrete valuation `ord_v : F → ℤ`.
  Source: `FLTForHuman/AlgebraicCurve/Defs/Place.lean:137-137`.
- **Place.evalAt** (`def`): evaluation of an integral element at the residue field of a place.
  Source: `FLTForHuman/AlgebraicCurve/Defs/PlaceEvaluation.lean:69-73`.

## Differential forms, residues, and Kähler differentials

### jacobian-challenge

- **`IsHolomorphicOneFormCoeff` / `SatisfiesCotangentCocycle`** (`def`): chart-local analyticity and the 1-form transition law. Source: `Jacobians/RiemannSurface/OneForm.lean:97`, `:116`.
- **`HolomorphicOneForms`** (`def`, Kirov): global holomorphic 1-forms as analytic sections of the cotangent bundle, the “honest” bundle-section model. Source: `Jacobians/Vendor/Kirov/Genus.lean:48`; `genus` defined from its finrank at `:78`.
- **`finrank_HolomorphicOneForms_eq_genus`** (`theorem`, Kirov): the cotangent-section space has dimension `genus`. Source: `Jacobians/Vendor/Kirov/HolomorphicForms.lean:84`.
- **`pullbackForm`** (`def`, Kirov): pullback of holomorphic 1-forms along a holomorphic map; functoriality `pullbackForm_id`, `pullbackForm_comp`. Source: `Jacobians/Vendor/Kirov/HolomorphicForms.lean:110`, `:193`, `:204`.
- **`pullbackOneForm`** (`def`, main): ℂ-linear pullback `H⁰(Y,Ω¹)→H⁰(X,Ω¹)`, transported from Kirov's `pullbackForm`. Source: `Jacobians/Axioms/AbelJacobiMap.lean:270`; identity/composition at `:313`, `:324`.
- **`pushforwardOneForm`** (`def`, main): fibre-sum/trace pushforward `H⁰(X,Ω¹)→H⁰(Y,Ω¹)` of holomorphic 1-forms along a holomorphic map, using the Kirov–Dolbeault trace. Source: `Jacobians/Axioms/AbelJacobiMap.lean:293`.
- **`traceFun`** (`def`, Kirov): fibre-sum trace of a holomorphic 1-form over a point of the target, with local-sheet representation `traceFun_eq_sum_sheetPullback`. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/TraceForm.lean:258`, `:326`.
- **`traceForm` / `traceFormTotal`** (`def`, Kirov): the trace of holomorphic 1-forms as a map of form spaces, extended across the branch locus; `traceFormTotal` is the total version with constant-map branch zero. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/TraceForm.lean:2019`, `:2422`.
- **`omegaD`** (`def`, Kirov): the meromorphic-1-form linear system `Ω_D` of forms with `ord_p(α) ≥ -D(p)`; `omegaDim` is its junk-free dimension. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/MeromorphicOneFormSystem.lean:237`, `:268`.
- **`resAt`** (`def`, Kirov): complex residue `Res_c f = (2πi)⁻¹ ∮_{|z-c|=r} f` in the limit `r→0`. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/Residue.lean:33`.
- **`residueSum_eq_zero_of_holomorphic`** (`theorem`, Kirov): residue theorem for a meromorphic 1-form `ω₀·g` that is globally holomorphic on `X`; more general trace-form versions are in the same file. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/FormResidueTheorem.lean:294`; trace-based statement at `:222`.
- **`ResidueChangeOfVariables` / `residueChangeOfVariables`** (`def`/`theorem`, Kirov): change-of-variables/residue-trace compatibility for local biholomorphisms, with the proved instance. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/MeromorphicTrace.lean:297`, `vendor/kirov-dolbeault-port/KirovDolbeault/ResidueChangeOfVariables.lean:434`.

### Mathlib / FLTForHuman / FLT pin

- **KaehlerDifferential** (`def`): `Ω[S/R]`, the module of Kähler differentials, as the conormal
  module of the multiplication ideal. Source: `Mathlib/RingTheory/Kaehler/Basic.lean:150-152`.
- **KaehlerDifferential.D** (`def`): the universal derivation `D : S → Ω[S/R]`. Source:
  `Mathlib/RingTheory/Kaehler/Basic.lean:195-214`.
- **KaehlerDifferential.map** (`def`): functorial map `Ω[A/R] → Ω[B/S]` for a commutative square of
  algebras. Source: `Mathlib/RingTheory/Kaehler/Basic.lean:655-657`.
- **extDeriv** (`def`): exterior derivative `dω` of a differential `n`-form on a normed space.
  Source: `Mathlib/Analysis/Calculus/DifferentialForm/Basic.lean:73-75`.
- **extDeriv_pullback** (`theorem`): exterior derivative commutes with pullback. Source:
  `Mathlib/Analysis/Calculus/DifferentialForm/Basic.lean:260-264`.
- **Place.dCoord** (`def`): the local coordinate differential `D t_v` at a place, where `t_v` is a
  uniformizer of order `1`. Source: `FLTForHuman/AlgebraicCurve/Defs/CanonicalDivisor.lean:69-69`.
- **Place.differentialCoeff** (`def`): the coefficient `f` in `ω = f · D t_v`; defined using a
  chosen uniformizer and `DCoordGenerates`. Source:
  `FLTForHuman/AlgebraicCurve/Defs/CanonicalDivisor.lean:82-84`.
- **Place.ordDifferential** (`def`): `ord_v(ω) = ord_v(differentialCoeff ω)`; the divisor of a
  differential is its coefficient's order at each place. Source:
  `FLTForHuman/AlgebraicCurve/Defs/CanonicalDivisor.lean:121-121`.
- **regularDifferentials** (`def`): the space `H⁰(Ω¹)` of regular (first-kind) differentials:
  `ω` is regular at every place iff locally `ω = f · D t_v` with `f` integral. Source:
  `FLTForHuman/AlgebraicCurve/Defs/RegularDifferentials.lean:34-45`.
- **Place.IsRegularAt** (`def`): regularity of a Kähler differential at a place. Source:
  `FLTForHuman/AlgebraicCurve/Defs/PolarDifferentials.lean:58-59`.
- **Place.HasSimplePoleAt** (`def`): at most a simple pole at a place. Source:
  `FLTForHuman/AlgebraicCurve/Defs/PolarDifferentials.lean:62-63`.
- **polarDifferentials** (`def`): differentials with at most simple poles along a set `S` of places.
  Source: `FLTForHuman/AlgebraicCurve/Defs/PolarDifferentials.lean:149-157`.
- **pullbackAlong** (`def`): pullback of Kähler differentials along an algebra homomorphism
  `φ : F →ₐ[K] F'`. Source: `FLTForHuman/AlgebraicCurve/Differential/PushPull.lean:47-50`.
- **traceAlong** (`def`): trace (pushforward) of differentials along a finite/separable algebra map.
  Source: `FLTForHuman/AlgebraicCurve/Differential/PushPull.lean:68-77`.
- **correspondence** (`def`): the operator `ω ↦ traceAlong ψ (pullbackAlong φ ω)` on differentials
  attached to a pair of maps `φ, ψ : F →ₐ[K] F'`. Source:
  `FLTForHuman/AlgebraicCurve/Differential/PushPull.lean:100-101`.
- **Place.pushforward** (`def`): pushforward of divisors along a finite place extension, using the
  ramification index. Source: `FLTForHuman/AlgebraicCurve/Defs/PushPull.lean:498-501`.
- **Divisor.pullback** (`def`): pullback of divisors under a finite extension of function fields.
  Source: `FLTForHuman/AlgebraicCurve/Defs/PushPull.lean:599-600`.
- **regularDifferentials** (`def`, pin): the pin version of `Ω¹` regular on all places. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_RegularDifferentials.lean:26-37`.
- **polarDifferentials** (`def`, pin): pin version of polar differentials with simple poles. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_PolarDifferentials.lean:100-107`.
- **weilOfKaehler** (`def`): the adelic functional associated with a nonzero Kähler differential,
  used in the function-field residue theorem. Source:
  `FLTForHuman/AlgebraicCurve/Defs/WeilOfKaehler.lean:86-101`.
- **ResidueTheorem** (`def`): the statement that the sum of residues of a global differential-like
  adele pairing vanishes. Source: `FLTForHuman/AlgebraicCurve/Defs/WeilOfKaehler.lean:115-121`.
- **residueTheorem_of_isFunctionField** (`theorem`): the residue theorem holds over a one-variable
  complex function field. Source:
  `FLTForHuman/AlgebraicCurve/ResidueTheorem/FromFunctionField.lean:40-43`.
- **ResidueTheorem** (`def`, pin): pin version of the residue theorem predicate. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_WeilOfKaehler.lean:107-113`.
- **logForms** (`def`, pin): differentials that are regular off `S` and have at most simple poles on
  `S`, i.e. the sheaf `Ω¹(log S)` piece for the de Rham complex. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_LogDeRhamH1.lean:100-107`.
- **HasLogResidue** (`def`, pin): local condition that a differential has a specified logarithmic
  residue. Source: `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_LogDeRhamH1.lean:33-36`.

## Sheaves, line bundles, Picard groups, and Čech cohomology

### jacobian-challenge

- **`OmegaD`** (`def`, Kirov): the analytic sheaf of sections `O_D(U)` of the divisor line bundle, i.e. functions meromorphic on an open `U⊂X` with `ord≥-D`; restriction maps `OmegaD.restrict`. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/CechSection.lean:78`, `:169`.
- **`MGerm`** (`abbrev`, Kirov): germ classes of functions on an open `U` modulo codiscrete equality, the junk-free section carrier. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/CechSection.lean:189`; restriction `rawRestrictG` at `:216`.
- **`OmegaDGerm`** (`def`, Kirov): the sheaf sections realized as a submodule of germ classes, so no junk quotient remains. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/CechSection.lean:240`.
- **`FiniteFamily` / `FiniteCover`** (`structure`, Kirov): a finite family of opens and a finite open cover of `X`. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/CechComplex.lean:35`, `:44`.
- **`IsLeray`** (`def`, Kirov): a cover is Leray for `O` if all its member opens are simply connected (hence acyclic for `O`). Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/CechComplex.lean:63`.
- **`Cochain0/1/2`**, **`cechDelta0/1`** (`abbrev`/`def`, Kirov): the Čech cochain spaces of germ classes and the alternating restriction differentials `δ⁰,δ¹` with `δ¹∘δ⁰=0`. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/CechComplex.lean:104-131`; `cechDelta1_comp_cechDelta0` at `:133`.
- **`cechH1`** (`abbrev`, Kirov): `H¹(U,O_D) = Z¹/B¹`, where `Z¹ = ker δ¹ ∩ sections` and `B¹ = im δ⁰`; the analytic Čech `H¹` with `O_D` coefficient. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/CechComplex.lean:159-173`.
- **`globalSections` / `h0Dim` / `h1Dim`** (`def`, Kirov): `H⁰(U,O_D)=ker δ⁰ ∩ sections`, `h⁰(D)=finrank` of it, and `h¹(D)=finrank H¹(U,O_D)`. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/CechComplex.lean:174-181`.
- **`H1coh`** (`def`, main Layer 3): `H¹(X,O(D))` as the Čech `H¹` of the canonical chart-disk cover, with `Divisor` translated to the port's `Finsupp` divisor. Source: `Jacobians/Layer3/CechH1Bridge.lean:64`; vector-space/finiteness instances at `:70`, `:78`, `:87`.
- **`finiteDimensional_cechH1_wired`** (`theorem`, Kirov): finiteness of `H¹(U,O_D)`, via the sup-norm Čech model, Montel compactness and Leray disk acyclicity. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/CechFinitenessWiring.lean:85`.
- **`adeleH1`** (`def`, main): the alternative Weil-repartition quotient model `A_X/(A_X(D)+K_X)` of `H¹(X,O(D))`. Source: `Jacobians/RiemannSurface/Cohomology/H1.lean:53`; `repartitionsBounded` at `:103`, `diagonalRepartition` at `:138`.
- **`LineBundle`** (`structure`): the divisor-indexed line-bundle tag type `LineBundle D` (de-opaqued from an axiom; carries no transition data itself). Source: `Jacobians/RiemannSurface/Cohomology/LineBundleBasic.lean:29`.
- **`H0`** (`def`): `H⁰(X,O(D)):=riemannRochSpace D`, with the line-bundle argument intentionally ignored and an equivalence proved in `H0_equiv_riemannRochSpace`. Source: `Jacobians/RiemannSurface/Cohomology/LineBundleBasic.lean:36`, `:113`.
- **`H1`** (`def`): `H¹(X,O(D)):=H1coh D` for the divisor line bundle; group, module and finite-dimensional instances are inherited. Source: `Jacobians/RiemannSurface/Cohomology/LineBundle.lean:23-47`.

### Mathlib / FLTForHuman / FLT pin

#### Cohomology groups, Čech H¹, H¹, adelic H¹, de Rham H¹

- **LSpace** (`abbrev`): the Riemann–Roch space `L(D)`. Source:
  `FLTForHuman/AlgebraicCurve/Defs/AdelicIndex.lean:26-26`.
- **ell** (`abbrev`): `ℓ(D) = dim L(D)`. Source:
  `FLTForHuman/AlgebraicCurve/Defs/AdelicIndex.lean:28-28`.
- **indexOfSpecialty** (`def`): the index of specialty `i(D)` computed from the adelic quotient.
  Source: `FLTForHuman/AlgebraicCurve/Defs/AdelicIndex.lean:148-152`.
- **omegaSpace** (`def`): the space of adelic functionals vanishing on `L(D)`; its dimension models
  `H¹(D)`. Source: `FLTForHuman/AlgebraicCurve/Defs/AdelicIndex.lean:172-173`.
- **H1** (`abbrev`): adelic `H¹(D) = repartitions / (AdeleBdd(D) + principal repartitions)`.
  Source: `FLTForHuman/AlgebraicCurve/Defs/Repartitions.lean:148-149`.
- **genusFF** (`def`): the function-field genus `dim H¹(0)`. Source:
  `FLTForHuman/AlgebraicCurve/Defs/Repartitions.lean:153-153`.
- **H1** (`abbrev`, pin): pin adelic `H¹` used in Riemann–Roch/Čech comparison. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_Repartitions.lean:140-142`.
- **genusFF** (`def`, pin): pin function-field genus `dim H¹(0)`. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_Repartitions.lean:145-145`.
- **cechH1** (`abbrev`, pin): two-chart Čech `H¹(D) = L_{S₀∩S₁}(D) / im(cechDiff)`.
  Source: `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_CechSectionsOfDivisor.lean:102-103`.
- **cechH1ToH1** (`def`, pin): comparison map from the two-chart Čech H¹ to the adelic H¹.
  Source: `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_CechSectionsOfDivisor.lean:253-256`.
- **cechH1ToH1_bijective** (`theorem`, pin): under curve/function-field hypotheses, the two-chart
  Čech H¹ → adelic H¹ comparison is bijective for every divisor. Source:
  `FLT@aa2d8b3:Theorems/Thm_AlgebraicCurve_cechH1ToH1_bijective.lean:12-17`.
- **cechH1.pullbackAlong** (`def`, pin): functorial pullback of Čech H¹ along a finite field
  extension. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_CechH1PushPull.lean:52-56`.
- **cechH1.traceAlong** (`def`, pin): trace/pushforward map on Čech H¹ along a finite field
  extension. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_CechH1PushPull.lean:142-147`.
- **logForms / H1** (`def`/`abbrev`, pin): the logarithmic de Rham complex is formed from pairs
  `(ω, f)` modulo exact and local coboundaries; `H1` is its degree-one cohomology. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_LogDeRhamH1.lean:186-187`.
- **H1O** (`abbrev`, pin): the `O`-part of log de Rham cohomology, `F / (regularOff + regularOn)`.
  Source: `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_LogDeRhamH1.lean:201-202`.
- **HasResidueAt / IsSecondKind** (`def`, pin): residue and second-kind predicates on classes in
  logarithmic de Rham `H¹`. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_LogDeRhamH1.lean:242-247`.

#### Line bundles, O(D), Picard group

- **Module.Invertible** (`class`): an `R`-module is invertible if its dual tensor itself is `R`.
  Source: `Mathlib/RingTheory/PicardGroup.lean:77-79`.
- **CommRing.Pic** (`def`): the Picard group of a commutative ring, invertible modules modulo
  isomorphism, with tensor product. Source: `Mathlib/RingTheory/PicardGroup.lean:429-433`.
- **Pic.mk_eq_one_iff** (`theorem`): an invertible module is trivial in `Pic R` iff it is
  isomorphic to `R`. Source: `Mathlib/RingTheory/PicardGroup.lean:491-492`.
- **Pic** (`abbrev`): the divisor class group `Divisor / principal`. Source:
  `FLTForHuman/AlgebraicCurve/Defs/Divisor.lean:119-119`.
- **Pic0** (`abbrev`): degree-zero divisor classes modulo principal divisors. Source:
  `FLTForHuman/AlgebraicCurve/Defs/Divisor.lean:82-84`.
- **Pic0.torsion** (`def`): the `n`-torsion subgroup of `Pic0`. Source:
  `FLTForHuman/AlgebraicCurve/Defs/Divisor.lean:105-106`.
- **AbelJacobiCard** (`def`): the torsion-order condition
  `#Pic0[n] = n^(2g)` for prime powers. Source:
  `FLTForHuman/AlgebraicCurve/Defs/Divisor.lean:116-117`.
- **Pic** (`abbrev`, pin): pin divisor class group. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_DivisorClassGroup.lean:221-221`.
- **Pic0** (`abbrev`, pin): pin degree-zero Picard group. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_DivisorClassGroup.lean:223-225`.
- **RelEffDivisor** (`structure`, pin): relative effective Cartier divisor of degree `r` on a
  scheme over a base, the family version of `O(D)`/universal divisors. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_UniversalDivisor.lean:19-27`.
- **UnivDivisorPack** (`structure`, pin): a universal effective divisor representing the functor of
  relative effective divisors, i.e. a universal `O(D)`-type object. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_UniversalDivisor.lean:156-169`.
- **RelPicard.RigidifiedLineBundle.ofInvertible** (`def`, pin): constructs a rigidified line bundle
  from an invertible module on a pulled-back scheme. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicGeometry_RigidifiedLineBundleOfInvertible.lean:64-73`.

## Dolbeault complex, ∂̄, and Čech–Dolbeault comparison

### jacobian-challenge

- **`SmoothCFunctions` / `SmoothCOneForms`** (`abbrev`, Kirov): real-`C^∞` ℂ-valued functions `A⁰` and smooth ℂ-valued real 1-forms `A¹` on `X` (sections of the real cotangent bundle). Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/RealForms.lean:34`, `:49`.
- **`differential`** (`def`, Kirov): de Rham differential `d : A⁰→A¹`, `du = mfderiv u`. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/RealForms.lean:62`.
- **`proj01`** (`def`, Kirov): projection onto the `(0,1)`-part `P(α)=½(α+i·α(i·−))`; **`dbar`** (`def`) is `∂̄u = proj01(du)`. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/RealForms.lean:82`, `:131`.
- **`dbarL`** (`def`, Kirov): intrinsic `∂̄` as a real-linear map `A⁰→A¹`, with `dbar_add`, `dbar_smul`. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/DolbeaultH01.lean:58`; linearity lemmas at `:38`, `:48`.
- **`OneFormsZeroOne`** (`def`, Kirov): the `(0,1)`-forms `A^{0,1} = im(proj01L) ⊆ A¹`; `range_dbarL_le_zeroOne` shows `im ∂̄ ⊆ A^{0,1}`. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/DolbeaultComparison.lean:139`, `:160`.
- **`DolbeaultH01`** (`abbrev`, Kirov): Dolbeault cohomology `H^{0,1}(X) = A^{0,1}/im ∂̄` on a compact Riemann surface. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/DolbeaultComparison.lean:179`; `dbarImageInZeroOne` at `:169`.
- **`dbar_solvable_locally`** (`theorem`, Kirov): local `∂̄`-solvability on the plane; disk versions `dbar_solvable_ball`, `dbar_solvable_open_disk`, compact-support version `dbar_solvable_of_compactSupport`. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/DbarLocal.lean:47`, `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/DbarDiskCohomology.lean:41`, `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/DbarOpenDisk.lean:184`, `vendor/kirov-dolbeault-port/KirovDolbeault/DbarDisk.lean:671`.
- **`DolbeaultH01`–`cechH1` comparison** (`comparison_linearEquiv'`): `H^{0,1}(X) ≃ₗ[ℝ] H¹(X,O)` for the chart-disk cover; `cechH1_dolbeault_comparison'` gives `dim_ℝ H^{0,1} = 2 dim_ℂ H¹(O)`. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/GoodCover.lean:131`, `:163`.
- **`SerreDualityData`** (`structure`, Kirov): the Forster §17 Serre-duality datum: canonical divisor `K`, `l(K)=g`, and a bijective residue pairing `L(K-D) ≃ (H¹(O_D))*` for every `D`; `serre_eq` gives `h¹(D)=l(K-D)`. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/SerreDualityPairing.lean:67`, `:88`.
- **`exists_serreDualityData_cover`** (`theorem`, Kirov): existence of a Leray, locally realizable cover carrying `SerreDualityData` on every compact connected Riemann surface. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/KeystonePackaging.lean:242`.
- **`finiteDimensional_quotient_range_add_compact`** (`theorem`, Kirov; Schwartz finiteness): a compact perturbation of a surjective bounded operator between Banach spaces has finite-codimensional range; this is the functional-analysis core of `H¹` finiteness, using Mathlib's compact-operator spectral/resolvent theory. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/SchwartzFiniteness.lean:113`.

### Mathlib / FLTForHuman / FLT pin

- **Complex.dbar** (`def`): the anti-holomorphic derivative
  `∂̄ h = (∂ₓ h + I ∂ᵧ h) / 2`, written using the real Fréchet derivative.
  Source: `FLTForHuman/Analysis/Complex/Dbar.lean:56-56`.
- **Complex.dbar_continuous** (`theorem`): `∂̄` preserves `C¹` functions. Source:
  `FLTForHuman/Analysis/Complex/Dbar.lean:81-84`.
- **Complex.dbar_hasCompactSupport** (`theorem`): compact support of `h` gives compact support of
  `∂̄ h`. Source: `FLTForHuman/Analysis/Complex/Dbar.lean:96-98`.
- **Complex.integral_inv_sub_mul_dbar_eq_neg_pi_mul** (`theorem`): the Cauchy kernel is a
  fundamental solution of `∂̄`: for `C¹` compactly supported `h`,
  `∫ (z-a)⁻¹ ∂̄h z dz = -π h(a)`. Source:
  `FLTForHuman/Analysis/Complex/Pompeiu.lean:602-606`.
- **Complex.integral_mul_dbar_eq_zero_of_differentiableOn** (`theorem`): Pompeiu's identity in the
  holomorphic case: `∫ G ∂̄h = 0` when `G` is holomorphic on a neighbourhood of `supp h`. Source:
  `FLTForHuman/Analysis/Complex/Pompeiu.lean:128-131`.
- **Complex.integral_mul_dbar_eq_neg_pi_mul_finsum_residue** (`theorem`): residue form of Pompeiu's
  identity: for `F` with simple poles of residues `c a` and compactly supported `C¹` `h`,
  `∫ F ∂̄h = -π ∑ a, c a · h a`. Source:
  `FLTForHuman/Analysis/Complex/Pompeiu.lean:840-846`.
- **Complex.logDeriv_simplePole** (`theorem`): at a finite-order point `n`, `E · F'/F` has a simple
  pole `n · E(a)/(z-a)` plus an analytic term. Source:
  `FLTForHuman/Analysis/Complex/MeromorphicResidue.lean:101-105`.
- **Complex.integral_mul_logDeriv_mul_dbar_eq_neg_pi_mul_finsum** (`theorem`): order-weighted
  Pompeiu identity for logarithmic derivatives, `∫ E (F'/F) ∂̄h = -π ∑ ord_a(F) E(a) h(a)`.
  Source: `FLTForHuman/Analysis/Complex/MeromorphicResidue.lean:129-138`.
- **circleIntegral_eq_sum_residue_of_simplePole** (`theorem`): the circle-integral residue formula
  `∮ h = 2πi ∑ c a` for meromorphic functions with simple poles. Source:
  `FLTForHuman/Analysis/Complex/CircleIntegralResidue.lean:107-113`.
- **Complex.integral_inv_sub_mul_dbar_eq_neg_pi_mul** (`theorem`, pin): the pin fundamental-solution
  statement for `∂̄`, ported as the Pompeiu/Cauchy-kernel theorem above. Source:
  `FLT@aa2d8b3:Theorems/Thm_Complex_integral_inv_sub_mul_dbar_eq_neg_pi_mul.lean:8-10`
  (main statement file; see the ported theorem for the full type).

## Exact cohomology sequences and Euler characteristic

### jacobian-challenge

- **`CohomologyLESData`** (`structure`, main Layer 3): the data of the six-term exact sequence `0 → L(D) → L(D+P) → ℂ_P → H¹(O(D)) → H¹(O(D+P)) → 0`, packaging the principal-part map, connecting map, `H¹` map and exactness. Source: `Jacobians/Layer3/CohomologyLESBridge.lean:77`.
- **`cohomologyLES`** (`def`, main Layer 3): constructs that six-term sequence from the port's skyscraper LES at the chart-disk cover; formerly the Layer-3 axiom. Source: `Jacobians/Layer3/CohomologyLESBridge.lean:143`.
- **`SkyscraperLES`** (`structure`, Kirov): the same six-term sequence for a finite cover, including the coefficient arrow `H⁰(O(D+P))→ℂ_P`, connecting map, exactness, surjectivity of `H¹(O(D))→H¹(O(D+P))`, and finiteness. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/SkyscraperLESBase.lean:168`.
- **`exists_skyscraperLES`** (`theorem`, Kirov): existence of `SkyscraperLES` for a locally realizable cover. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/CohomologicalRR.lean:156`.
- **`chi` / `chi_jump` / `chi_add_single`** (`def`/`theorem`, Kirov): Euler characteristic `χ(D)=h⁰(D)-h¹(D)`, with `χ(D+P)=χ(D)+1` and `χ(D+nP)=χ(D)+n`. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/CohomologicalRR.lean:98`, `:165`, `:173`.
- **`cohomological_riemannRoch`** (`theorem`, Kirov): `h⁰(D)-h¹(D)=deg D+1-h¹(0)` on a locally realizable finite cover. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/CohomologicalRR.lean:216`.
- **`eulerCharL3` / `eulerCharL3_add_point`** (`def`/`theorem`, main Layer 3): `χ(D)=h⁰(D)-h¹(D)` and `χ(D+(P))=χ(D)+1`, proved from the six-term LES. Source: `Jacobians/Layer3/Cohomology.lean:79`, `:99`.
- **`eulerChar_additive_of_exact_six`** (`theorem`, main Layer 3): alternating-sum additivity of Euler characteristic for a six-term exact sequence. Source: `Jacobians/Layer3/EulerChar.lean:36`; skyscraper specialization at `:89`.
- **`riemannRoch_equality_of_data`** (`theorem`, Kirov): given `SerreDualityData` on a locally realizable cover, there is `K` with `l(D)-l(K-D)=deg D+1-g` for all `D`. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/DolbeaultLadder.lean:70`.

### Mathlib / FLTForHuman / FLT pin

- **cechDiff** (`abbrev`, pin): the two-chart Čech differential; its image is the coboundary
  subspace defining `cechH1`. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_CechSectionsOfDivisor.lean:78-80`.

- **cechH0Equiv** (`def`, pin): for a two-set cover, `H⁰` of the two-chart complex identifies with
  global sections. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_CechSectionsOfDivisor.lean:137-160`.

- **mem_range_cechDiff_iff** (`theorem`, pin): membership in the image of the two-chart Čech
  differential, the exactness condition at the middle term. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_CechSectionsOfDivisor.lean:128-135`.

## Riemann–Roch and Serre duality

### jacobian-challenge

- **`riemannRoch`** (`theorem`, main): in `L(D)` form, `h⁰(D)-h⁰(K-D)=deg D+1-g` for every divisor `D`. Source: `Jacobians/RiemannSurface/Cohomology/RiemannRochAPI.lean:71`.
- **`h0_canonical` / `canonicalDivisor_deg`** (`theorem`, main): `h⁰(K)=g` and `deg K=2g-2`. Source: `Jacobians/RiemannSurface/Cohomology/RiemannRochAPI.lean:86`, `:95`.
- **`h0_of_deg_gt`** (`theorem`, main): if `deg D > 2g-2` then `h⁰(D)=deg D+1-g` (the high-degree Riemann–Roch corollary). Source: `Jacobians/RiemannSurface/Cohomology/RiemannRochAPI.lean:139`.
- **`AX_RiemannRoch`** (`theorem`, main; historical name): `h⁰(D)-h¹(D)=deg D+1-g`, now proved from the Layer-3 RR theorem. Source: `Jacobians/Axioms/RiemannRoch.lean:57`.
- **`Layer3.riemannRochL3`** (`theorem`, main): the Layer-3 Riemann–Roch identity in terms of `H1coh`; `h0_canonical_L3`, `canonicalDivisor_deg_L3` are its stated consequences. Source: `Jacobians/Layer3/Cohomology.lean:181`, `:211`, `:221`.
- **`serreDuality_equiv_exists`** (`theorem`, main): there exists a canonical divisor `K` with `dim L(K)=g` and, for every `D`, a ℂ-linear equivalence `H¹(O(D)) ≃ (L(K-D))*`. Source: `Jacobians/RiemannSurface/Cohomology/LineBundleBasic.lean:59`.
- **`canonicalDivisor`** (`def`, main): the chosen Serre-duality divisor `K`; `canonicalDivisor_spec` records its defining properties. Source: `Jacobians/RiemannSurface/Cohomology/LineBundleBasic.lean:73`, `:81`.
- **`AX_SerreDuality`** (`theorem`, main; historical name): `H¹(O(D)) ≃ (H⁰(O(K-D)))*` as a nonempty linear equivalence. Source: `Jacobians/Axioms/SerreDuality.lean:52`.
- **`h1` / `h1_eq_h0_canonical_sub` / `h1_eq_zero_of_deg_gt`** (`abbrev`/`theorem`, main): the numerical Serre duality `h¹(D)=h⁰(K-D)` and Serre vanishing `deg D>2g-2 ⇒ h¹(D)=0`. Source: `Jacobians/RiemannSurface/Cohomology/SerreDualityAPI.lean:64`, `:73`, `:88`.
- **`serreDuality_equiv` / `serreDualityL3`** (`theorem`, main Layer 3): the Layer-3-linear-equivalence and dimension forms of Serre duality. Source: `Jacobians/Layer3/Cohomology.lean:72`, `:195`.
- **`riemannRoch_anchor`, `adeleH1_finiteDim`, `serre_anchor`** (`theorem`, main, **uses `sorry`**): Riemann–Roch, finiteness and Serre duality stated for the adelic `adeleH1` model; all three proofs are currently `sorry`. Source: `Jacobians/RiemannSurface/Cohomology/RiemannRochAnchor.lean:35-56`.

### Mathlib / FLTForHuman / FLT pin

#### Riemann–Roch (algebraic and analytic forms)

- **RiemannInequality** (`def`): the weak Riemann–Roch/Riemann inequality
  `deg D + 1 - g ≤ ℓ(D)`. Source:
  `FLTForHuman/AlgebraicCurve/Defs/RiemannRochRows.lean:23-25`.
- **RiemannIndexFormula** (`def`): `i(D) = ℓ(D) - (deg D + 1 - g)`. Source:
  `FLTForHuman/AlgebraicCurve/Defs/RiemannRochRows.lean:27-30`.
- **WeilDualityAdelic** (`def`): adelic Serre-duality formula
  `i(D) = ℓ(K - D)`. Source:
  `FLTForHuman/AlgebraicCurve/Defs/RiemannRochRows.lean:32-36`.
- **WeilDuality** (`def`): `ℓ(D) - (deg D + 1 - g) = ℓ(K - D)`. Source:
  `FLTForHuman/AlgebraicCurve/Defs/RiemannRochRows.lean:38-43`.
- **FunctionFieldRiemannRoch** (`def`): `ℓ(D) - ℓ(K - D) = deg D + 1 - g`, with
  `K = divisor(canonicalDifferential)`. Source:
  `FLTForHuman/AlgebraicCurve/Defs/RiemannRochRows.lean:51-56`.
- **exists_weilCanonical_riemannRoch** (`theorem`): over `ℂ` (more generally perfect base with
  constants equal to the base), there is a canonical divisor `W` such that
  `ℓ(D) - ℓ(W - D) = deg D + 1 - genusFF` for all `D`. Source:
  `FLTForHuman/AlgebraicCurve/RiemannRoch/Assembly.lean:542-550`.
- **AlgebraicCurve.functionFieldRiemannRoch_of_isAlgClosed_of_isCurveOver** (`theorem`): the
  function-field Riemann–Roch equality under curve-over-algebraically-closed-base hypotheses.
  Source: `FLTForHuman/AlgebraicCurve/ResidueTheorem/RRAssembly.lean:776-809`.
- **AlgebraicCurve.riemannRoch_and_constantsAreBase** (`theorem`): packages Riemann–Roch together
  with the constants-are-base hypothesis. Source:
  `FLTForHuman/AlgebraicCurve/ResidueTheorem/RRAssembly.lean:810-876`.
- **AlgebraicCurve.exists_canonicalDivisor_genus_riemannRoch** (`theorem`, pin): over an
  algebraically closed field there exist a canonical divisor `Kc` and genus `g` with
  `ℓ(D) - ℓ(Kc - D) = deg D + 1 - g` for every divisor `D`. Source:
  `FLT@aa2d8b3:Theorems/Thm_AlgebraicCurve_exists_canonicalDivisor_genus_riemannRoch.lean:15-19`.
- **AlgebraicCurve.functionFieldRiemannRoch_of_isAlgClosed** (`theorem`, pin): the pin
  function-field Riemann–Roch theorem for algebraically closed constants, in the full curve/function
  field vocabulary. Source:
  `FLT@aa2d8b3:Theorems/Thm_AlgebraicCurve_functionFieldRiemannRoch_of_isAlgClosed.lean:17-20`.
- **ell_canonical_eq_genus** (`theorem`): under Riemann–Roch and constants-are-base,
  `ℓ(K) = g`. Source:
  `FLTForHuman/AlgebraicCurve/Canonical/RegularDifferentialsFinrank.lean:98-112`.
- **degree_canonical_eq** (`theorem`): `deg K = 2g - 2` under Riemann–Roch. Source:
  `FLTForHuman/AlgebraicCurve/Canonical/PolarDifferentials.lean:153-163`.
- **finite_and_finrank_regularDiffs_eq_genusFF_of_isAlgClosed** (`theorem`, pin):
  `regularDiffs` is finite-dimensional and its dimension equals `genusFF` (the algebraic
  `H¹(0)` genus). Source:
  `FLT@aa2d8b3:Theorems/Thm_AlgebraicCurve_finite_and_finrank_regularDiffs_eq_genusFF_of_isAlgClosed.lean:16-20`.
- **regularDiffs_eq_regularDifferentials** (`theorem`, pin): the pin's two definitions of regular
  differentials agree under curve hypotheses. Source:
  `FLT@aa2d8b3:Theorems/Thm_AlgebraicCurve_regularDiffs_eq_regularDifferentials.lean:12-14`.

#### Serre duality

- **serrePairing** (`def`, pin): the residue pairing
  `regularDifferentials × cechH1(0) → K`, `(ω, [f]) ↦ ∑_v Res_v(ω · f)`, defined from the residue
  theorem. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_SerrePairing.lean:226-247`.
- **serrePairing_bijective_and_flip_bijective** (`theorem`, pin): the Serre pairing and its flip are
  both bijective under properness/curve hypotheses and the residue theorem. Source:
  `FLT@aa2d8b3:Theorems/Thm_AlgebraicCurve_serrePairing_bijective_and_flip_bijective.lean:21-23`.
- **residuePairing** (`def`): the adelic residue pairing
  `omegaSpace(W) × L(D) → K`; its injectivity and dimension count drive adelic duality.
  Source: `FLTForHuman/AlgebraicCurve/Defs/AdelicIndex.lean:354-372`.
- **weilDualityAdelic_of_functionFieldRiemannRoch_of_stichtenothGenusExists** (`theorem`): adelic
  Serre duality derived from function-field Riemann–Roch and the Stichtenoth genus-existence
  hypotheses. Source:
  `FLTForHuman/AlgebraicCurve/RiemannRoch/Assembly.lean:302-344`.
- **WeilDuality** (`def`, pin): the pin spelling of the `ℓ(D) - ℓ(K-D)` duality equality. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_RiemannRochRows.lean:31-35`.
- **WeilDualityAdelic** (`def`, pin): the pin spelling of the adelic `i(D) = ℓ(K-D)` duality
  equality. Source: `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_RiemannRochRows.lean:25-29`.

## Harmonic forms and Hodge theory

### jacobian-challenge

No declarations for harmonic forms, a Hodge star, the Hodge Laplacian, Hodge decomposition,
harmonic representatives, elliptic regularity for a Hodge Laplacian, or an analytic
resolvent/Green operator for the Hodge Laplacian were found in `Jacobians/` or either
Kirov port.  The available material is either Hodge-adjacent smooth-form analysis or
statements that *assume* Hodge-theoretic input.

- **`SmoothCFunctions` / `SmoothCOneForms` / `dbar` / `dbarL` / `OneFormsZeroOne` /
  `DolbeaultH01`** (`abbrev`/`def`, Kirov port): smooth real-`C^∞` ℂ-valued functions,
  smooth real-linear ℂ-valued 1-forms, the intrinsic `∂̄`, the `(0,1)`-submodule, and the
  Dolbeault cokernel.  These are the analytic substrate on which a Hodge theory could be
  built, but there is no Hodge star, metric, or inner product on forms here.  Source:
  `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/RealForms.lean:34`, `:49`;
  `DolbeaultH01.lean:58`; `DolbeaultComparison.lean:139`, `:179`.  The port also notes
  that `DolbeaultH01` is constructed only as a real vector space, not a `Module ℂ`.
  Source: `DolbeaultComparison.lean:202`.
- **`SerreDualityData` / `serre_eq` / `arithmeticGenus`** (`structure`/`theorem`, Kirov
  port): the Forster §17 residue-pairing package, its dimension consequence
  `h¹(D) = l(K-D)`, and the `D = 0` genus equality.  The file header states explicitly that
  this is the direct Forster §17 route with “no Dolbeault comparison and no Hodge
  symmetry”; harmonic forms first appear in §19 and are not used here.  Source:
  `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/SerreDualityPairing.lean:15-18`,
  `:67`, `:88`, `:109`.
- **`exists_serreDualityData_cover`** (`theorem`, Kirov port): existence of a cover
  carrying `SerreDualityData`, i.e. Serre duality is obtained from the residue-pairing
  route rather than from a Hodge theorem.  Source:
  `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/KeystonePackaging.lean:242`.
- **`SerreDuality`** (`theorem`s, Kirov port): the finite-dimensional core of §17.6/§17.9.
  Its file header states that the §17.9 surjectivity argument bottoms out in pure
  finite-dimensional linear algebra — “no harmonic forms, no Weyl's lemma, no elliptic
  regularity.”  Source:
  `vendor/kirov-dolbeault-port/KirovDolbeault/Dolbeault/SerreDuality.lean:6-7`.
- **`AX_PeriodCycleBasis` / `PeriodCycleBasis` R2** (`axiom`/`structure` field, main): the
  only explicit Hodge input in the main development.  R2 is a Hodge-positivity field on an
  arc-level period matrix, equivalently `i ∫_X η ∧ η̄ > 0`; its truth is discussed via the
  Hodge norm, but no Hodge decomposition or harmonic-form theorem is constructed.  Source:
  `Jacobians/Axioms/PeriodCycleBasis.lean:55`, `:222-225`, `:237`.
- **`AX_RiemannBilinear`** (`theorem`, main): derives the symmetric period matrix and the
  Siegel upper-half-space point from `AX_PeriodCycleBasis` via R1/R2, so its Hodge content
  is inherited from the R2 axiom.  Source: `Jacobians/Axioms/RiemannBilinear.lean:78`.
- **Canonical Kirov `Dissection.lean` / `PeriodLattice.lean`**: the period-lattice
  discreteness/full-rank instances are derived from `exists_periodLattice_realBasis`,
  which is proved modulo the isolated surface-topology input `exists_canonicalDissection`;
  the analysis uses Riemann's cut-surface and Green's theorem, and the file header
  explicitly says “no Hodge/de Rham.”  Source:
  `vendor/kirov-dolbeault-port/KirovDolbeault/Dissection.lean:14-29`, `:107`;
  `PeriodLattice.lean:36-41`, `:855-874`.
- **Older `vendor/kirov-jacobian-claude` `PeriodLattice.lean`**: the older near-duplicate
  still labels `DiscreteTopology`/`IsZLattice` as consequences of Hodge decomposition and
  leaves them with `sorry` (`:690`, `:696`).  This is historical vendor material; the
  canonical port's current status is the dissection route above.
- **`GenusSphereBackward.lean`** (`theorem` remarks, Kirov port): records the missing
  homotopy invariance/de Rham input as the “de Rham / Hodge wall” (`:46-49`).  This is a
  gap marker, not a Hodge construction.

### Mathlib / FLTForHuman / FLT pin

- **Mathlib**: has harmonic *functions* on `ℂ` (mean-value property, Poisson formula,
  analyticity of harmonic functions: `Mathlib/Analysis/Complex/Harmonic/*`), harmonic
  functions on inner-product spaces (`Mathlib/Analysis/InnerProductSpace/Harmonic/*`), and
  a Laplacian on Schwartz functions and tempered distributions
  (`Mathlib/Analysis/Distribution/SchwartzSpace/Deriv.lean`,
  `Mathlib/Analysis/Distribution/TemperedDistribution.lean`).  It does not have a Hodge
  star, a Hodge Laplacian on manifold forms, Hodge decomposition, harmonic representatives
  for de Rham/Dolbeault cohomology, or elliptic regularity on a manifold.
- **FLTForHuman period-lattice, dissection, and Abel–Jacobi**: FLTForHuman has
  `Complex.dbar`, Pompeiu/residue analysis, algebraic function-field differentials, and the
  `Place ℂ F` period-lattice and dissection package (`AlgebraicCurve/AbelJacobi/PeriodLattice*`
  with `periodLattice_finite`, `periodLattice_finrank`, `periodLattice_realSpan`;
  `AlgebraicCurve/CellDissection` with `CellDissection` and
  `AlgebraicCurve.exists_cellDissection`).  It also has both the generic Abel–Jacobi
  presentation (`AlgebraicCurve/AbelJacobi/Surface.lean`, `Uniformization.lean`) and the
  modular Abel–Jacobi/uniformization (`ModularCurve/Period/AbelJacobiMap.lean`,
  `ModularUniformization.lean`), including the period-normalized dictionary and
  projected-segment identity.
- **Missing full Abel–Jacobi bridge**: what is not in the port is the full bridge between the
  generic and modular Abel–Jacobi presentations — the identification of the curve's
  `periodLattice` with the modular `periodLatticeOf`/`ΛH` and control of all loop periods and
  arbitrary paths.  The retired scaffold `lean/Reserve/AbelJacobi/Bridge.lean` is unused and
  contains incorrect bridge statements, so it is not a reliable formal statement of the
  comparison; `math/032-abel-jacobi-interface.md` §0, §3.3, §5.1 records that the full
  bridge / general converse-Abel comparison is Hodge-theoretic (period-subspace
  Lagrangian/positivity, Riemann bilinear relations, exponential sequence/Hodge
  decomposition).  The port's modular mouth is proved directly through the minimal dictionary
  (`periodNormalizedEquiv` and the projected-segment identity), not through the full bridge.
- **FLTForHuman modular Petersson and Riemann bilinear assets**: the modular tree has the
  coset Petersson pairing `CuspForm.PeterssonCoset.pair` over the modular fundamental domain
  `𝒟`, with positivity `eq_zero_of_pair_self_eq_zero`, equivariance
  (`pair_slash`, `pair_conj_symm`, `pair_smul_left`/`pair_smul_right`), the coset tiling
  `FLT.ModularFundamentalDomain.tsum_setLIntegral_fd_smul`, the Green theorem over the modular
  domain `Complex.integral_modularFundamentalDomain_eq_boundary_of_hasFDerivAt`, and the
  boundary unfolding
  `ModularCurve.integral_petersson_gammaFundamentalSet_eq_sum_conj_periodOf_mul_edgeIntegral`.
  The Reserve tree additionally has the modular holomorphic Riemann bilinear rows
  (`ModularCurve.sum_periodOf_mul_edgeIntegral_eq_zero`, `RiemannBilinearIntegrality`,
  `RiemannBilinearPeriodOf`, and `RiemannBilinearPairing`).  On the algebraic place surface,
  FLTForHuman already has the cell dissection (`AlgebraicCurve.exists_cellDissection`, with
  Euler count), the cell interface `Defs/CellDissection.lean`, the radial-loop area identity
  `Complex.integral_radial_loop_eq_two_mul_I_mul_setIntegral` (`CellDissection/RadialLoop.lean`),
  the tree/cotree and polygon-word combinatorics (`exists_tree_cotree`, `exists_polygonWord`),
  the reciprocity engine (`exists_loops_pathIntegral_reciprocity_raw`,
  `exists_loops_pathIntegral_reciprocity`), and the Riemann-frame package
  (`exists_riemannFrameData`, `RiemannFrameData.span_dual`,
  `RiemannFrameData.periodMap_injective`, `periodLattice_finrank`).  These are modular
  templates and the algebraic reciprocity engine; none is a ready Petersson pairing on a
  compact Dirichlet polygon in `𝔻` or a global smooth-form/de Rham complex.  They do, however,
  support the cell-sum pairing shortcut in `Hodge.md` §1.5 (define the Hermitian form directly
  as a sum of radial-cell area integrals and unfold it with the tree/cotree/polygon-word
  machinery), which is independent of uniformization Part 2.
- **FLTForHuman / FLT pin Hodge absence**: FLTForHuman still has no Hodge star, harmonic-form
  space, or Dolbeault/Hodge complex on `Place ℂ F`.  The revised Hodge plan in `Hodge.md` does
  not aim at harmonic forms: it uses a Petersson/Hermitian positive-definite form on
  holomorphic `1`-forms and Riemann bilinear identities to prove the period-map bijection.
  That form can be built either on the uniformization polygon or, without waiting for
  uniformization Part 2, as a cell-sum form on the existing `CellDissection` (planned
  `SurfaceHermitianForm (HoloOneForm 𝒟)` interface; not yet a declaration).  Global smooth
  forms/integration and the de Rham comparison remain separate missing layers.  The FLT pin has
  no harmonic forms or Hodge theory; its `IsRiemannForm` is an abelian-scheme polarisation
  predicate, not a Riemann-surface Hodge star or intersection form.

### What a harmonic/Sobolev Hodge development would add

A genuine harmonic/Sobolev Hodge route to Serre duality would need, on top of the existing Dolbeault
machinery: (1) a Hodge star and global `L²` inner product on 1-forms; (2) Sobolev/weak
formulations for the Hodge Laplacian; (3) elliptic regularity or an equivalent
Weyl/Green-operator theorem; (4) Hodge decomposition and the harmonic-representative
theorem; (5) the identification of harmonic `(1,0)`-forms with holomorphic 1-forms and the
Hodge symmetry; and (6) for full Serre duality for `O_X(D)`, a twisted version or an
additional Poincaré-duality argument.  None of these six layers is present in
jacobian-challenge, Mathlib, FLTForHuman, or the FLT pin.  The revised plan in `Hodge.md`
avoids this harmonic/Sobolev route and uses a Petersson/Hermitian pairing on holomorphic
`1`-forms together with the existing reciprocity/Riemann-bilinear engine instead.  The
cell-dissection version of the pairing is not blocked on uniformization Part 2; the compact
Dirichlet polygon only supplies the later geometric interpretation and compatibility check.
Global smooth forms with integration remain prerequisites for the de Rham comparison.  The
missing full Abel–Jacobi
bridge in FLTForHuman is another Hodge-theoretic input, distinct from the port's
already-present period-lattice/dissection package and direct modular Abel–Jacobi proof.

This is also why the canonical Kirov port does not use Hodge theory: its Serre duality is
the Forster §17 residue pairing, and its period-lattice/dissection material uses
cut-surface and Green's-theorem arguments.  The Hodge input still assumed in the main
jacobian-challenge development is localized in the R2 field of `AX_PeriodCycleBasis` and
its `AX_RiemannBilinear` consequence.

## Genus, homology, intersection form, periods, period matrices

### jacobian-challenge

- **`H1`** (`abbrev`, main): first integral homology `H₁(X,x₀) := Abelianization (π₁ X x₀)`. Source: `Jacobians/RiemannSurface/Homology.lean:41`; basepoint change `basepointEquiv` at `:50`.
- **`AX_H1FreeRank2g`** (`theorem`, main): `H₁(X,ℤ)` is free of rank `2g` on a compact Riemann surface. Source: `Jacobians/Axioms/H1FreeRank2g.lean:41`.
- **`AnalyticLoopsGenerateH1` / `analyticLoopsGenerateH1`** (`def`/`theorem`, main): the `2g` analytic loops generate `H₁(X,ℤ)`; this is the T-GEN theorem used for period-lattice discreteness. Source: `Jacobians/RiemannSurface/H1Composite.lean:105`, `Jacobians/RiemannSurface/ChartFlatHomotopyWallProof.lean:324`.
- **`periodMap`** (`def`, main): period pairing `H₁(X,x₀) →+ (H⁰(Ω¹))^*`, `γ ↦ (ω ↦ ∫_γ ω)`. Source: `Jacobians/RiemannSurface/Periods.lean:35`.
- **`periodLatticeInBasis`** (`def`, main): the period lattice in coordinates `Fin g → ℂ`, as the range of the period map in a chosen basis of holomorphic 1-forms. Source: `Jacobians/Axioms/PeriodLatticeBase.lean:33`.
- **`instPeriodLatticeDiscrete`** (`theorem`, main): the coordinate period lattice is discrete; `AX_PeriodLattice` proves it is a full `ℤ`-lattice (`IsZLattice ℝ`). Both are now axiom-free theorems from T-GEN. Source: `Jacobians/Axioms/PeriodLattice.lean:53`, `:69`.
- **`PeriodCycleBasis`** (`structure`, main): data of a piecewise-real-analytic ℤ-basis of `H₁(X,ℤ)` with arc-level period vectors satisfying R1 (isotropy) and R2 (Hodge positivity), with `loops_to_basis` tying loops to homology. Source: `Jacobians/Axioms/PeriodCycleBasis.lean:206`; `arcPeriodVec` at `:146`.
- **`AX_PeriodCycleBasis`** (`axiom`, main): existence of a `PeriodCycleBasis` for every compact connected Riemann surface. **Currently an axiom.** Source: `Jacobians/Axioms/PeriodCycleBasis.lean:237`.
- **`AX_RiemannBilinear`** (`theorem`, main): existence of a cycle basis, normalized holomorphic-1-form basis and period matrix `τ ∈ SiegelUpperHalfSpace g` with `∫_{α_i}ω_j=δ_{ij}`, `∫_{β_i}ω_j=τ_{ij}`; proved from `AX_PeriodCycleBasis` via R1/R2. Source: `Jacobians/Axioms/RiemannBilinear.lean:78`.
- **`periodVec` / `aPeriodMatrix` / `bPeriodMatrix` / `tauMatrix` / `tauSiegel`** (`def`, main Layer 3): arc period vectors, A/B period matrices, the normalized period matrix `τ = A⁻¹B`, and its packaged `SiegelUpperHalfSpace` point; `tauMatrix_isSymm`, `tauMatrix_posDef` are proved. Source: `Jacobians/Layer3/Periods.lean:47`, `:161`, `:167`, `:251`, `:283`, `:342`, `:354`.
- **`periodVec_fst_eq_aMulVec` / `periodVec_snd_eq_bMulVec`** (`theorem`, main Layer 3): the A/B block decomposition of arc periods and the normalization identities; `periodMapInBasis_normalized_alpha/beta`. Source: `Jacobians/Layer3/Periods.lean:182`, `:192`, `:457`, `:469`.
- **`intersectionForm`** (`axiom`, main): the intersection pairing `H₁(X,x₀) →+ (H₁(X,x₀) →+ ℤ)`. Source: `Jacobians/Axioms/IntersectionForm.lean:59`.
- **`AX_IntersectionForm_alternating` / `AX_IntersectionForm_perfect`** (`axiom`, main): the intersection form is alternating and unimodular; `AX_IntersectionForm_nondeg` is the derived nondegeneracy theorem. Source: `Jacobians/Axioms/IntersectionForm.lean:66`, `:91`, `:101`.
- **`exists_symplectic_basis`** (`theorem`, main Layer 3): over a field, every nondegenerate alternating bilinear form on a finite-dimensional vector space admits a symplectic basis. Source: `Jacobians/Layer3/SymplecticBasis.lean:270`.

### Mathlib / FLTForHuman / FLT pin

- **genus** (`def`): genus of a function field from the canonical divisor,
  `g = (deg K + 2) / 2`. Source: `FLTForHuman/AlgebraicCurve/Defs/CanonicalDivisor.lean:155-160`.
- **genusFF_ratFunc_eq_zero_of_isAlgClosed** (`theorem`): the genus of a rational function field is
  zero. Source: `FLTForHuman/AlgebraicCurve/Genus/RatFunc.lean:123-124`.
- **sum_ordDiff_D_le_two_mul_genusFF_of_isSeparable** (`theorem`): the different-divisor/Hurwitz
  bound for a separable extension of function fields. Source:
  `FLTForHuman/AlgebraicCurve/Genus/HurwitzBound.lean:223-298`.
- **two_mul_genus_sub_two_eq_of_degree_canonical** (`theorem`): for a curve over an algebraically
  closed field, `2g - 2 = deg K` (the canonical divisor degree). Source:
  `FLTForHuman/AlgebraicCurve/Differential/Hurwitz.lean:974-991`.
- **CellDissection** (`structure`): a finite cell decomposition of the charted place surface by
  closed cells/arcs with side identifications; used for period/residue decompositions on the
  surface. Source: `FLTForHuman/AlgebraicCurve/Defs/CellDissection.lean:115-167`.
- **CellDissection.edgeInt** (`def`): the integral of a differential along an edge of a cell
  dissection. Source: `FLTForHuman/AlgebraicCurve/Defs/CellDissection.lean:181-184`.
- **CellDissection.exists_int_pathIntegral_eq_sum_periods_add_sum_residues** (`theorem`): an
  integer path integral on the dissected surface is a sum of periods and residues.
  Source: `FLTForHuman/AlgebraicCurve/CellDissection/PeriodsResidues.lean:2763-2821`.
- **CellDissection.euler_count_grid** (`theorem`): Euler-count formula for grid cell dissections.
  Source: `FLTForHuman/AlgebraicCurve/CellDissection/Combinatorics.lean:1644-1675`.
- **AlgebraicCurve.exists_cellDissection** (`theorem`): existence of a `CellDissection` of the
  charted place surface from a curve/function-field datum and the chart/meromorphy
  compatibility hypotheses. Source:
  `FLTForHuman/AlgebraicCurve/CellDissection/Assembly.lean:747`.
- **CellDissection** (`structure`, pin): pin cell decomposition of the complex place surface.
  Source: `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_CellDissection.lean:79-132`.
- **IsRiemannForm** (`def`, pin): predicate for a Riemann form on a polarised abelian scheme,
  expressed through level pairings and Tate modules; this is the pin's abelian-variety Riemann-form
  notion, not an intersection form on `H¹` of a Riemann surface. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicGeometry_RiemannForm.lean:61-67`.
- No period-matrix or H¹-intersection-form construction was found. See Gap notes.

## Abel–Jacobi map and Abel's theorem

### jacobian-challenge

- **`pathIntegralBasepointFunctional`** (`def`, main): the ℂ-linear functional `ω ↦ ∫_{P₀}^{P} ω` computed by canonical arc integrals along a chosen bridge path. Source: `Jacobians/Axioms/AbelJacobiMap.lean:126`.
- **`AX_Period_Triangle`** (`theorem`, main): periods over a triangle of arcs differ by a period-lattice element, the period 1-cocycle property. Source: `Jacobians/Axioms/AbelJacobiMap.lean:179`.
- **`ofCurveAmbient` / `ofCurveImpl`** (`def`, main): ambient and quotient Abel–Jacobi maps `P ↦ (∫_{P₀}^{P}ω_i)_i` and `P₀: X → Jacobian X`, normalized so `ofCurveImpl X P₀ P₀ = 0`. Source: `Jacobians/Axioms/AbelJacobiMap.lean:542`, `:551`.
- **`ofCurveImpl_basepoint_independent`** (`theorem`, main): degree-zero Abel–Jacobi differences do not depend on the chosen basepoint. Source: `Jacobians/Axioms/AbelJacobiMap.lean:558`.
- **`AX_ofCurve_contMDiff` / `AX_ofCurve_self`** (`theorem`, main): the Abel–Jacobi map is holomorphic and sends the basepoint to zero. Source: `Jacobians/Axioms/AbelJacobiMap.lean:1167`, `:1436`.
- **`abelJacobiDiv`** (`def`, main): the Abel–Jacobi map extended linearly from points to all divisors, `Σ n_P P ↦ Σ n_P [ofCurve P]` with basepoint normalization. Source: `Jacobians/Axioms/AbelJacobiDivDef.lean:32`.
- **`principalDivisors_le_deg_ker`** (`theorem`, main): every principal divisor has degree zero. Source: `Jacobians/Axioms/AbelTheorem.lean:121`.
- **`AX_AbelSupset`** (`theorem`, main): every principal divisor lies in the kernel of the Abel–Jacobi map on divisors; formerly an axiom, now proved by the Liouville/symmetric-product route. Source: `Jacobians/Axioms/AbelTheorem.lean:113`.
- **`AX_AbelTheorem`** (`theorem`, main): Abel's theorem in the form `ker(abelJacobiDiv) ∩ ker(deg) = PrincipalDivisors X`, i.e. the degree-zero Picard group maps isomorphically to the Jacobian. Formerly an axiom; now a theorem (up to its structural inputs). Source: `Jacobians/Axioms/AbelTheorem.lean:145`.
- **`AX_ofCurve_inj`** (`theorem`, main): for `g>0`, the Abel–Jacobi map `X → Jacobian X` is injective; `ofCurveImpl_inj_of_tgen` is the T-GEN-based theorem used by the Challenge interface. Source: `Jacobians/Axioms/OfCurveInjective.lean:17`, `Jacobians/RiemannSurface/OfCurveInjOfTGen.lean:75`.
- **`pullbackImpl` / `pushforwardImpl`** (`def`, main): pullback and pushforward endomorphisms of Jacobians induced by maps of curves, built from the ambient linear maps and lattice preservation. Source: `Jacobians/Axioms/AbelJacobiMap.lean:1975`, `:1985`; ambient maps at `:1455`, `:1472`; functoriality/smoothness around `:2228`.
- **`AX_pushforward_pullback`** (`theorem`, main): `pushforward f ∘ pullback f = deg(f) · id` on `Jacobian Y`, the degree identity. Source: `Jacobians/Axioms/AbelJacobiMap.lean:2402`; Challenge wrapper `Jacobians/Challenge.lean:209`.

### Mathlib / FLTForHuman / FLT pin

- **FirstKind** (`abbrev`): the first-kind differentials `H⁰(Ω¹) = regularDifferentials ℂ F`.
  Source: `FLTForHuman/AlgebraicCurve/AbelJacobi/Surface.lean:167-167`.
- **periodAlong** (`def`): the period functional `u ↦ ∫_γ u` for a path `γ` between places.
  Source: `FLTForHuman/AlgebraicCurve/AbelJacobi/Surface.lean:170-178`.
- **periodLattice** (`def`): the `ℤ`-span of periods of first-kind differentials along loops.
  Source: `FLTForHuman/AlgebraicCurve/AbelJacobi/Surface.lean:180-184`.
- **`periodLattice_finite` / `periodLattice_free` / `periodLattice_finrank` /
  `periodLattice_realSpan`** (`theorem`s): the port's `periodLattice F` is finitely generated,
  free as a `ℤ`-module, of rank `2 * genus ℂ F`, and spans `Dual ℂ (FirstKind F)` over `ℝ`;
  `AlgebraicCurve.span_real_pathPeriodLattice_eq_top` is the coordinate real-span statement.
  Sources: `FLTForHuman/AlgebraicCurve/AbelJacobi/PeriodLatticeFinite.lean:29`, `:52`;
  `PeriodLatticeRank.lean:36`; `PeriodLatticeReal.lean:67`; `PeriodLatticeSpan.lean:671`.
- **abelJacobiPoint** (`def`): the Abel–Jacobi value of a point, a functional on first-kind
  differentials obtained by integrating along a path from `P₀`. Source:
  `FLTForHuman/AlgebraicCurve/AbelJacobi/Surface.lean:186-188`.
- **abelJacobi** (`def`): the additive Abel–Jacobi map on divisors, valued in
  `Dual ℂ (FirstKind)`. Source: `FLTForHuman/AlgebraicCurve/AbelJacobi/Surface.lean:190-193`.
- **IsThirdKind** (`def`): a differential of the third kind for a divisor `D`: at worst simple
  poles, residue at `v` equal to `D(v)`. Source:
  `FLTForHuman/AlgebraicCurve/AbelJacobi/Surface.lean:195-199`.
- **pathIntegral** (`def`): the path integral `∫_γ ω` of a Kähler differential between two places.
  Source: `FLTForHuman/AlgebraicCurve/Defs/ComplexLineIntegral.lean:92-94`.
- **abelJacobiDiv** (`def`): the coordinate-vector Abel–Jacobi map
  `Diviser ℂ F →+ (Fin n → ℂ)`, defined by integrating a family of differentials.
  Source: `FLTForHuman/AlgebraicCurve/Defs/ComplexLineIntegral.lean:111-113`.
- **pathPeriodLattice** (`def`): the `ℤ`-lattice of loop periods in `Fin n → ℂ` attached to a
  family of differentials. Source:
  `FLTForHuman/AlgebraicCurve/Defs/ComplexLineIntegral.lean:125-126`.
- **abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal** (`theorem`): forward Abel's theorem:
  the Abel–Jacobi vector of a principal divisor is a period. Source:
  `FLTForHuman/AlgebraicCurve/AbelJacobi/ForwardAbel.lean:185-199`.
- **Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice** (`theorem`): converse Abel's
  theorem: a degree-zero divisor whose Abel–Jacobi vector is a period is principal. Source:
  `FLTForHuman/AlgebraicCurve/AbelJacobi/ConverseAbel.lean:147-156`.
- **exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice** (`theorem`): Jacobi
  inversion/surjectivity: every coordinate vector `u` is the Abel–Jacobi vector of a degree-zero
  divisor modulo the period lattice. Source:
  `FLTForHuman/AlgebraicCurve/AbelJacobi/JacobiInversion.lean:339-370`.
- **abelJacobiClass** (`def`): the Abel–Jacobi map on divisors modulo the period lattice.
  Source: `FLTForHuman/AlgebraicCurve/AbelJacobi/Uniformization.lean:44-47`.
- **abelJacobiClass_eq_zero_iff** (`theorem`): a degree-zero divisor class has vanishing
  Abel–Jacobi value exactly when it is principal. Source:
  `FLTForHuman/AlgebraicCurve/AbelJacobi/Uniformization.lean:61-72`.
- **nonempty_pic0_equiv_quotient_periodLattice** (`theorem`): the Jacobian uniformization
  `Pic0 ℂ F ≃+ (Dual ℂ (FirstKind) ⧸ periodLattice)`. Source:
  `FLTForHuman/AlgebraicCurve/AbelJacobi/Uniformization.lean:74-119`.
- **`periodAlongOf` / `periodLatticeOf` / `periodMapOf` / `ΛH`** (`def`/`abbrev`): the modular
  period vocabulary: the segment period `∫_{τ₀}^{τ₁} f dτ` of a weight-two cusp form, the
  period lattice of cusp forms, the period map, and the subgroup `ΛH` of `Dual ℂ (SH M H)`.
  Sources: `FLTForHuman/ModularForms/EichlerShimura/PeriodOf.lean:79`, `:222`, `:236`;
  `FLTForHuman/ModularCurve/XH/Curve.lean:44`.
- **`periodNormalizedEquiv` / `segmentPathsProjected_periodDictionary` /
  `latticeSurjective_periodDictionary` / `pathIntegral_projectedSegment_periodDictionary`**
  (`def`/`theorem`s): the `(2πi)⁻¹`-normalized cusp-form/first-kind dictionary and its exact
  projected-segment integral identity along the complex-place dictionary; this is the port's
  minimal modular bridge.  Sources:
  `FLTForHuman/ModularCurve/Period/PeriodDictionary.lean:43`, `:132`, `:140`, `:149`.
- **`isPrincipal_of_mem_periodLattice_of_periodDictionary` /
  `isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH`** (`theorem`s): modular converse-Abel
  criterion: a degree-zero divisor whose modular period sum lies in `periodLatticeOf` is
  principal, via the period-normalized dictionary and projected-segment identity.  Sources:
  `FLTForHuman/ModularCurve/Period/PeriodDictionary.lean:161`, `:180`.
- **`periodAlongOf_eq_periodSum` / `periodSum_sub_mem_periodLattice_of_decomp` /
  `exists_abelJacobi_bijective`** (`theorem`s): the modular Abel–Jacobi map
  `Pic⁰(X_H(M)) → Dual ℂ (SH M H) ⧸ ΛH`; `periodAlongOf_eq_periodSum` and
  `periodSum_sub_mem_periodLattice_of_decomp` are the forward Abel period-sum identities, and
  `exists_abelJacobi_bijective` is bijectivity under the two analytic inputs `hC0`, `hC1`
  (Abel's theorem at `X_H(M)` in both directions).  Sources:
  `FLTForHuman/ModularCurve/Period/AbelJacobiMap.lean:69`, `:197`, `:218`.
- **`exists_abelJacobiUniformization` /
  `exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf`**
  (`theorem`s): the unconditional modular Abel–Jacobi uniformization with its
  Hecke/diamond/conjugation equivariance, and the pin's explicit wrapper statement; the strong
  theorem discharges the Hecke-input and period-lattice-stability hypotheses.  Sources:
  `FLTForHuman/ModularCurve/Period/ModularUniformization.lean:730`, `:798`;
  `FLTForHuman/ModularCurve/Period/HeckeAbelJacobi.lean:93` (`aj`).
- **Generic–modular bridge status**: the port has both the generic Abel–Jacobi presentation and
  the modular Abel–Jacobi/uniformization above, but not the full bridge comparing the two
  period lattices and all paths/loops.  The retired scaffold
  `lean/Reserve/AbelJacobi/Bridge.lean` is unused and has incorrect bridge statements;
  `math/032-abel-jacobi-interface.md` §0, §3.3, §5.1 explains that the full bridge / general
  converse-Abel comparison is Hodge-theoretic, while
  the minimal dictionary suffices for the modular criterion and is the route used by the port.
- **WeierstrassCurve.AbelTheorem** (`class`): for a Weierstrass model, degree-zero divisors are
  principal iff their divisor sum in `W.Point` is zero. Source:
  `FLTForHuman/WeierstrassCurve/GenusOnePlaceGate.lean:130-135`.
- **WeierstrassCurve.genusOnePic0Equiv** (`def`): the genus-one uniformization
  `Pic0 F W.FunctionField ≃+ W.Point`. Source:
  `FLTForHuman/WeierstrassCurve/GenusOnePlaceGate.lean:184-186`.
- **AlgebraicCurve.exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice** (`theorem`,
  pin): pin Jacobi inversion in the coordinate/basis spelling. Source:
  `FLT@aa2d8b3:Theorems/Thm_AlgebraicCurve_exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice.lean:16-20`.
- **AlgebraicCurve.Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice** (`theorem`, pin):
  pin converse Abel theorem. Source:
  `FLT@aa2d8b3:Theorems/Thm_AlgebraicCurve_Divisor_isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice.lean:20-24`.
- **AlgebraicCurve.abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal** (`theorem`, pin): pin
  forward Abel theorem. Source:
  `FLT@aa2d8b3:Theorems/Thm_AlgebraicCurve_abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal.lean:17-33`
  (main statement file).
- **AlgebraicCurve.Pic0.exists_addEquiv_quotient_submodule_of_chartedSpace_complex** (`theorem`,
  pin): for a complex place surface, `Pic0 ℂ F` is additively equivalent to
  `(Fin g → ℂ) / L` for a free rank-`2g` lattice `L`, i.e. the complex-torus uniformization.
  Source:
  `FLT@aa2d8b3:Theorems/Thm_AlgebraicCurve_Pic0_exists_addEquiv_quotient_submodule_of_chartedSpace_complex.lean:18-22`.

## Jacobian, Picard varieties, abelian varieties, complex tori

### jacobian-challenge

- **`ComplexTorus`** (`def`, main): the complex torus `V ⧸ L` for a full-rank ℤ-lattice `L` in a finite-dimensional ℂ-vector space `V`; carries `AddCommGroup`, topological group, `T2Space`, compact, connected, `ChartedSpace ℂ`, manifold and Lie-group instances. Source: `Jacobians/AbelianVariety/ComplexTorus.lean:15`; instance block around `:22-182`.
- **`ZLatticeQuotient`** (`theorem`s, Kirov): quotient `E/Λ` by a discrete subgroup is a covering map/local homeomorphism, and carries a `ChartedSpace`/Lie-group structure; `isCoveringMap_mk`, `chartedSpaceQuotient`. Source: `Jacobians/Vendor/Kirov/ZLatticeQuotient.lean:58`, `:73`.
- **`SiegelUpperHalfSpace`** (`def`, main): `𝔥_g`, complex symmetric `g×g` matrices with positive-definite imaginary part. Source: `Jacobians/AbelianVariety/Siegel.lean:47`.
- **`RiemannTheta` / `thetaSummand`** (`def`, main): the Riemann theta series `ϑ(z,τ)=Σ_{n∈ℤ^g} exp(πi nᵀτn+2πi nᵀz)`; only the definition is present, with summability/analyticity/quasi-periodicity left as TODOs. Source: `Jacobians/AbelianVariety/Theta.lean:45`, `:53`.
- **`jacobianBasis` / `JacobianAmbient` / `Jacobian`** (`def`/`abbrev`, main): a basis of `H⁰(Ω¹)`, the concrete complex torus `(Fin g → ℂ)/Λ`, and its universe-lifted version `Jacobian X` with the seven Buzzard typeclass instances. Source: `Jacobians/Jacobian/Construction.lean:125`, `:134`, `:148`.
- **`TorusPresentation` / `TorusSelfAlbanesePresentation`** (`structure`/`class`, main): a presentation of a compact connected complex Lie group of dimension `m` by a lattice quotient and the self-Albanese presentation used by the universal property. Source: `Jacobians/Axioms/TorusAlbanese.lean:39`, `:269`.
- **`AX_torus_uniformization`** (`axiom`, main): every compact connected complex Lie group of dimension `m` admits a `TorusSelfAlbanesePresentation m A` (equivalently a uniformization by `ℂ^m/Λ`). **Currently an axiom**, explicitly outside the universal-property headline closure. Source: `Jacobians/Axioms/AlbaneseInterface.lean:63`.
- **`AX_curve_image_subgroup_isOpen`** (`theorem`, main): the Abel–Jacobi image of a positive-genus curve generates a subgroup of the Jacobian with nonempty interior, the local Jacobi-inversion/open-image input (formerly the AK interface). Source: `Jacobians/Axioms/AlbaneseInterface.lean:85`.
- **`IsJacobian`** (`structure`, main): the Albanese/universal property of `(Jacobian X, ofCurve x₀)` as a pointed complex torus: every pointed holomorphic map to a complex torus factors uniquely through a holomorphic group homomorphism. Source: `Jacobians/UniversalProperty.lean:110`.
- **`ofCurve_isJacobian` / `isJacobian_unique` / `isJacobian_iso_jacobian`** (`theorem`, main): the concrete Jacobian satisfies the universal property, any two instances are uniquely isomorphic, and `IsJacobian` is categorical. Source: `Jacobians/UniversalProperty.lean:901`, `:947`, `:990`.
- **`Challenge.Jacobian` / `Challenge.ofCurve`** (`def`, main challenge interface): Buzzard-style `Jacobian : Type u` and `ofCurve : X → Jacobian X`, with genus/homeomorphism, Abel injectivity, pullback/pushforward functoriality and `pushforward_pullback`. Source: `Jacobians/Challenge.lean:86`, `:135`; `genus` at `:66`, `genus_eq_zero_iff_homeo` at `:75`, `pushforward_pullback` at `:209`.

### Mathlib / FLTForHuman / FLT pin

- **periodLattice_finrank** (`theorem`): the period lattice of a one-variable complex function field
  has rank `2g`: `finrank ℤ (periodLattice F) = 2 * genus ℂ F`. Source:
  `FLTForHuman/AlgebraicCurve/AbelJacobi/PeriodLatticeRank.lean:36-37`.
- **periodLattice_finite** (`theorem`): the period lattice is finitely generated over `ℤ`. Source:
  `FLTForHuman/AlgebraicCurve/AbelJacobi/PeriodLatticeFinite.lean:29-30`.
- **periodLattice_free** (`theorem`): the period lattice is free over `ℤ`. Source:
  `FLTForHuman/AlgebraicCurve/AbelJacobi/PeriodLatticeFinite.lean:52-53`.
- **AlgebraicCurve.Pic0.exists_jacobianPack_of_isAlgClosed** (`theorem`, pin): constructs a smooth
  proper connected Jacobian scheme `J` over `K` whose `K`-points are additively equivalent to
  `Pic0 K F`, with the group law from `J × J → J`. Source:
  `FLT@aa2d8b3:Theorems/Thm_AlgebraicCurve_Pic0_exists_jacobianPack_of_isAlgClosed.lean:27-40`.
- **AlgebraicCurve.Pic0.natCard_torsion_prime_eq_pow_genus** (`theorem`, pin): the `pⁿ`-torsion of
  `Pic0` has order `p^(2gn)` (over a suitable field), matching the complex-torus description.
  Source:
  `FLT@aa2d8b3:Theorems/Thm_AlgebraicCurve_Pic0_natCard_torsion_prime_eq_pow_genus.lean:15-18`.
- **ModularCurve.exists_heckeEquivariant_addEquiv_pic0_complex_quotient_periodLattice**
  (`theorem`, pin): for the modular curve, gives a Hecke-equivariant additive equivalence
  `Pic0 ℂ F ≃+ (Dual ℂ (CuspForm Γ₀(N), 2) ⧸ periodLattice N)`, a concrete complex-torus
  uniformization. Source:
  `FLT@aa2d8b3:Theorems/Thm_ModularCurve_exists_heckeEquivariant_addEquiv_pic0_complex_quotient_periodLattice.lean:17-31`
  (main statement file).
- **PolarisedAbelianScheme** (`structure`, pin): an abelian scheme with a polarisation data package
  over a base scheme; the pin's algebraic-abelian-variety infrastructure. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicGeometry_PolarisedAbelianScheme.lean:36-77`.
- **EllipticCurve.Jacobian** (`abbrev`, Mathlib): the Jacobian model of a Weierstrass cubic, with
  projective coordinates and group law. Source:
  `Mathlib/AlgebraicGeometry/EllipticCurve/Jacobian/Basic.lean:111-114`.
- **EllipticCurve.Jacobian.Point** (`structure`, Mathlib): points of the Jacobian model.
  Source: `Mathlib/AlgebraicGeometry/EllipticCurve/Jacobian/Point.lean:372-379`.

## Lüroth and Weierstrass semigroups

### Mathlib / FLTForHuman / FLT pin

- **RatFunc.Luroth.eq_adjoin_generator** (`theorem`): Lüroth's theorem in field form: every
  intermediate field `K ⊆ E ⊆ K(X)` is generated by a single element
  (`E = K(generator E)`). Source: `Mathlib/FieldTheory/RatFunc/Luroth.lean:482-490`.
- **RatFunc.Luroth.algEquiv** (`def`): for `E ≠ ⊥`, the `K`-algebra equivalence
  `K(X) ≃ₐ[K] E` sending `X` to the Lüroth generator. Source:
  `Mathlib/FieldTheory/RatFunc/Luroth.lean:496-499`.
- **IntermediateField.finrank_eq_max_natDegree** (`theorem`): the degree `[K(X) : K(f)]` equals
  the maximum of the numerator and denominator degrees of `f`. Source:
  `Mathlib/FieldTheory/RatFunc/IntermediateField.lean:162-175`.
- No definition of a Weierstrass semigroup (or Lüroth semigroup of a place) was found in Mathlib,
  `FLTForHuman`, or the FLT pin. See Gap notes.

## Meromorphic function fields, explicit models, and degree maps

### jacobian-challenge

- **`ProjectiveLine`** (`abbrev`, main): `ℙ¹(ℂ)` as `OnePoint ℂ`; `genus_projectiveLine_eq_zero : g(ℙ¹)=0`. Source: `Jacobians/ProjectiveCurve/Line.lean:48`; genus theorem `Jacobians/ProjectiveCurve/Line/Genus.lean:29`.
- **`Elliptic`** (`def`, main): the elliptic curve `ℂ/(ℤω₁+ℤω₂)` as a complex torus, with all manifold/group instances; `Elliptic.ofUpperHalfPlane` normalizes to `ℂ/(ℤ+ℤτ)`. Source: `Jacobians/ProjectiveCurve/Elliptic.lean:91`, `:167`.
- **`ellipticDz`** (`def`, main): the invariant holomorphic 1-form `dz` on `Elliptic`, with `ellipticDz_ne_zero`; `genus_Elliptic_eq_one` proves `g(Elliptic)=1`. Source: `Jacobians/ProjectiveCurve/Elliptic/OneForm.lean:15`, `:46`, `:195`; `AX_genus_Elliptic_eq_one` at `Jacobians/ProjectiveCurve/Elliptic/Genus.lean:45`.
- **`ellipticH1Equiv` / `ellipticH1Basis` / `ellipticPeriodCycleBasis`** (`def`, main): explicit identification of the homology of the elliptic curve with its lattice and an explicit `PeriodCycleBasis` witness. Source: `Jacobians/ProjectiveCurve/Elliptic/H1Basis.lean:59`, `:162`, `:236`.
- **`HyperellipticData`** (`structure`, main): data for a hyperelliptic curve `y²=f(x)` with `f` squarefree of degree `≥3`; combinatorial genus `g=⌊(deg f−1)/2⌋`. Source: `Jacobians/ProjectiveCurve/Hyperelliptic/Basic.lean:35`, `:46`.
- **`HyperellipticOdd` / `HyperellipticEven` / `Hyperelliptic`** (`def`, main): explicit compactified models of `y²=f(x)` for odd and even degree, and their unified type; `Hyperelliptic` is a compact connected Riemann surface. Source: `Jacobians/ProjectiveCurve/Hyperelliptic.lean:25`, `:52`; `HyperellipticOdd` at `Jacobians/ProjectiveCurve/Hyperelliptic/Basic.lean:479`.
- **`genus_Hyperelliptic_eq`** (`theorem`, main): `g(y²=f(x))=⌊(deg f−1)/2⌋`, with odd/even-degree specializations and concrete degree-4/degree-3 checks. Source: `Jacobians/ProjectiveCurve/Hyperelliptic/Genus.lean:33`, `:41`, `:52`; even theorem `Jacobians/Extensions/HyperellipticEven.lean:161`; odd theorem `Jacobians/Extensions/HyperellipticOdd.lean:235`.
- **`PlaneCurveData` / `PlaneCurve`** (`structure`/`def`, main): data for a smooth irreducible projective plane curve of degree `d`, and the projective curve `{F=0}⊂ℙ²`; affine charts `PlaneCurveAffine`, `PlaneCurveAffineX`, `PlaneCurveAffineY`. Source: `Jacobians/ProjectiveCurve/PlaneCurve.lean:44`, `:622`; affine charts at `:74`, `:521`, `:556`.
- **`PlaneCurveData.genus`** (`def`, main): `g=(d−1)(d−2)/2`. Source: `Jacobians/ProjectiveCurve/PlaneCurve.lean:68`.
- **`AX_PluckerFormula`** (`axiom`, main): the degree-genus formula `g(PlaneCurve H)=(d−1)(d−2)/2` for smooth plane curves. **Currently an axiom.** Source: `Jacobians/Axioms/PluckerFormula.lean:56`; named consequences `plucker_genus`, `plucker_genus_cubic`, `plucker_genus_quartic` at `Jacobians/RiemannSurface/PluckerAPI.lean:53`, `:67`, `:73`.
- **`AX_PlaneCurveAffine_connected`** (`axiom`, main): the affine patch of a smooth irreducible plane curve not contained in the line at infinity is connected. **Currently an axiom.** Source: `Jacobians/ProjectiveCurve/PlaneCurve.lean:421`.

### Mathlib / FLTForHuman / FLT pin

- **IsFunctionField** (`class`): one-variable function field over `K`: there exists a transcendental
  `x` with `F` finite over `K(x)`. Source:
  `FLTForHuman/AlgebraicCurve/AbelJacobi/Surface.lean:57-60`.
- **FunctionField.finite_of_ratFuncAlgHom** (`theorem`): a `K`-algebra map `K(X) → F` arising from
  a transcendental element makes `F` finite over its image field. Source:
  `FLTForHuman/AlgebraicCurve/FunctionField.lean:202-239`.
- **RatFuncPlaces.finitePlace** (`def`): the place of `K(X)` attached to an irreducible polynomial.
  Source: `FLTForHuman/AlgebraicCurve/Defs/RatFuncPlaces.lean:141-143`.
- **RatFuncPlaces.placeInfty** (`def`): the place at infinity of `K(X)`. Source:
  `FLTForHuman/AlgebraicCurve/Defs/RatFuncPlaces.lean:272-285`.
- **FunctionFieldQuadratic.yCoord** (`def`): the `y`-coordinate in the function field of a
  Weierstrass curve, with `yCoord_relation` giving the quadratic relation over `K(X)`.
  Source: `FLTForHuman/WeierstrassCurve/FunctionFieldQuadratic.lean:134-138`.
- **FunctionFieldQuadratic.weierstrassQuadratic** (`def`): the monic quadratic equation of the
  Weierstrass function field over `K(X)`. Source:
  `FLTForHuman/WeierstrassCurve/FunctionFieldQuadratic.lean:139-142`.
- **CurveModel** (`structure`, pin): a proper smooth curve `C` over a field with function field
  identified with `L`, and a bijection between closed points and `Place K L`. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_CurveModel.lean:23-54`.
- **CurveModel.placeEquiv** (`def`, pin): the point–place equivalence of a curve model. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_CurveModel.lean:67-68`.
- **CurveModelConstruction.ofGenerator** (`def`, pin): explicit glued/projective curve model
  constructions from a transcendental generator `t`; this is the explicit projective-model
  construction. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_CurveModelConstruction.lean:1996-2006`.
- **CurveModel.nonempty_body** (`theorem`, pin): every finite extension of `K(X)` over an
  algebraically closed field of characteristic zero admits a `CurveModel`. Source:
  `FLT@aa2d8b3:Definitions/Def_AlgebraicCurve_CurveModelConstruction.lean:2070-2079`.
- **WeierstrassCurve** (`structure`, Mathlib): a Weierstrass equation model for an elliptic curve.
  Source: `Mathlib/AlgebraicGeometry/EllipticCurve/Weierstrass.lean:77-90`.
- **WeierstrassCurve.GenusOnePlaceGate.pointEquivPlace** (`abbrev`): for a Weierstrass model, an
  equivalence between its points and places of its function field. Source:
  `FLTForHuman/WeierstrassCurve/GenusOnePlaceGate.lean:61-62`.
- No hyperelliptic model was found in Mathlib, FLTForHuman, or the FLT pin. See Gap notes.

## Vendored Kirov/Wallace analytic infrastructure

### jacobian-challenge

- **`HolomorphicOneForms` / `genus`** (`def`, Kirov): holomorphic 1-forms as analytic cotangent-bundle sections and genus as their dimension. Source: `Jacobians/Vendor/Kirov/Genus.lean:48`, `:78`.
- **`LineIntegral.lineIntegral` / `pathSpeed`** (`def`, Kirov): line integral `∫_γ α = ∫_0^1 α(γt)(γ'(t))dt`, with additivity, reversal, concatenation and pullback rules. Source: `Jacobians/Vendor/Kirov/LineIntegral.lean:68`, `:75`; pullback identity `lineIntegral_pullback` at `:585`.
- **`Montel`/`Compactness`** (Kirov): Montel/Arzelà–Ascoli compactness for holomorphic 1-forms; supplies the dimension theorem and the analytic compactness input. Source: `Jacobians/Vendor/Kirov/HolomorphicForms.lean:84`; `Jacobians/Vendor/Kirov/Montel.lean` and `Jacobians/Vendor/Kirov/Montel/Compactness.lean`.
- **`analytic_local_mapping_theorem` / `exists_local_power_form`** (`theorem`, Wallace): local normal form of a holomorphic map `g(z)-g(z₀) = u(z)^k`, the local-mapping theorem used for ramification and local inversion. Source: `Jacobians/Vendor/Wallace/HolomorphicForms/AnalyticLocalMapping.lean:266`, `:134`.
- **`IsHolomorphic` / `mapAnalyticOrderAt` / `isHolomorphic_finite_fiber`** (`structure`/`def`/`theorem`, Wallace): bundled holomorphicity, analytic order at a point, and finite fibres of nonconstant holomorphic maps. Source: `Jacobians/Vendor/Wallace/HolomorphicForms/HolomorphicMap.lean:206`, `:174`, `:647`.
- **`MeromorphicAtX` / `orderAt`** (`def`, Wallace): chart-local meromorphy and order on a complex manifold, the analytic basis for divisors and vanishing orders. Source: `Jacobians/Vendor/Wallace/HolomorphicForms/VanishingOrder.lean:89`, `:103`.
- **`CotangentSpace`** (`abbrev`, Wallace): the cotangent fibre model and its manifold instances; used by the intrinsic bundle-section approach to forms. Source: `Jacobians/Vendor/Wallace/HolomorphicForms/CotangentBundle.lean:98`.
- **`KirovDolbeault.Abel.abelJacobi`** (`def`, Kirov port): degree-zero Abel–Jacobi map on `Div⁰` using smooth paths and period vectors; `abelJacobi_twoPointDivisor` is proved. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Abel.lean:581`, `:595`.
- **`KirovDolbeault.Abel.abelJacobi_twoPoint_ne_zero`** (`theorem`, Kirov port, **uses `sorry`**): on positive-genus surfaces, `AJ(P-Q)≠0` for `P≠Q`; the old port's residual Abel input. Source: `vendor/kirov-dolbeault-port/KirovDolbeault/Abel.lean:668`.

## Gap notes

The following are gaps or qualifications that span the catalogued sources.

- **Analytic Riemann–Roch and analytic Serre duality.** Jacobian-challenge has the Kirov–Dolbeault analytic route.  The canonical Kirov port's dedicated Serre duality is the PDE-free Forster §17 residue pairing (`SerreDualityData`, `exists_serreDualityData_cover`), not a Hodge-decomposition argument; its `SerreDuality.lean` records the finite-dimensional core and explicitly avoids harmonic forms, Weyl's lemma, and elliptic regularity.  Some surrounding geometric/period inputs remain axioms or conditional (notably `AX_PeriodCycleBasis` and its R2 Hodge-positivity field).  Mathlib and the FLT pin still have no analytic Riemann–Roch or analytic Serre duality; their Riemann–Roch/Serre material is algebraic function-field/adelic (or, in Mathlib, absent).  FLTForHuman, however, now has the ported analytic layers in `lean/FLTForHuman/RiemannSurface/`: `AnalyticRR`, `AnalyticSerreDuality`, `Sheaves`, `AnalyticOD`, `CechBound`, `CechDolbeaultLocal`, `HoloOneForm`, and `PlanarWeyl`.  These give unconditional `analyticGenus_eq_genus`, `finrank_holoOneForm_eq_genus`, and analytic Riemann–Roch; the working cohomology is a concrete bounded Čech/analytic-`O(D)` finite-cover theory on a chart-disk cover, not Mathlib's abstract site sheaf cohomology/Leray API and not a global Dolbeault complex.
- **Harmonic forms / Hodge theory.** No harmonic representatives, Hodge star, Hodge decomposition, Hodge Laplacian, elliptic regularity, or analytic resolvent/Green operator for the ∂̄-/Hodge Laplacian was found in any catalogue.  In jacobian-challenge, Hodge-adjacent smooth forms and ∂̄ exist (`SmoothCOneForms`, `dbarL`, `OneFormsZeroOne`, `DolbeaultH01`, and the Čech–Dolbeault comparison), but no Hodge star or `L²` metric on forms is defined; “Hodge positivity” appears only as the R2 field of `PeriodCycleBasis`/`AX_RiemannBilinear`, which is an axiom.  The canonical Kirov port deliberately avoids Hodge in its Serre duality (Forster §17 residue pairing) and in its period-lattice/dissection material (cut-surface plus Green's theorem); the older `vendor/kirov-jacobian-claude` `PeriodLattice.lean` still has `sorry` comments invoking Hodge decomposition.  Mathlib has planar harmonic functions and Schwartz/distribution Laplacians, but no Hodge decomposition on manifolds.  In the FLT pin, `IsRiemannForm` is an abelian-scheme polarisation predicate, not an intersection form or Hodge star on a Riemann surface.  FLTForHuman already has the period-lattice/dissection package and both generic and modular Abel–Jacobi, but no harmonic forms/Hodge theory; its missing full bridge between the generic and modular Abel–Jacobi presentations is Hodge-theoretic (see below).
- **Abel–Jacobi bridge (generic vs modular).** FLTForHuman proves the generic Abel–Jacobi/period-lattice uniformization and the modular Abel–Jacobi uniformization through the period-normalized dictionary, but not the full bridge identifying the curve's `periodLattice` with the modular `periodLatticeOf`/`ΛH` and controlling arbitrary paths and loop periods.  The retired `lean/Reserve/AbelJacobi/Bridge.lean` is unused and contains incorrect bridge statements; in `math/032-abel-jacobi-interface.md` the full bridge / general converse-Abel comparison is Hodge-theoretic, while the modular criterion needs only the minimal dictionary.
- **De Rham / Dolbeault complexes.** Jacobian-challenge has the Dolbeault complex, `∂̄`, `H^{0,1}`, and Čech–Dolbeault comparison, but no de Rham cohomology complex/theorem. Mathlib has the exterior derivative on normed spaces and abstract sheaf cohomology, but no de Rham complex of a Riemann surface. FLTForHuman has the concrete analytic Čech layer on chart-disk covers (`Sheaves`, `AnalyticOD`, `CechBound`, `CechDolbeaultLocal`, `AnalyticSerreDuality`) and local planar `∂̄`/Pompeiu/residue analysis, but still no global smooth Dolbeault complex or global de Rham complex on `Place ℂ F`.
- **Analytic sheaf cohomology on `Place ℂ F`.** Mathlib's site-level sheaf cohomology and its long exact sequence/Mayer–Vietoris API are category-theoretic and were excluded by scope; the pin/port two-chart Čech `H¹` is algebraic, not sheaf cohomology of the complex place surface.  FLTForHuman now has a concrete finite-cover analytic Čech theory on compact complex manifolds/`Place ℂ F`: `Sheaves` (`AbSheaf`, `FiniteCover`, finite-cover `H⁰`/`H¹`, `holomorphicSheaf`), `AnalyticOD` (`analyticODSheaf`, `ODSection`), `CechBound`/`CechMontel` (bounded Čech complex, refinement/cover independence, closed range, `BddHolo`), `CechDolbeaultLocal` (local bounded classes and partition-of-unity spanning), and `AnalyticSerreDuality` (injection `(Ȟ¹(O_X))^* ↪ H⁰(X, Ω¹_X)`, genus equality, analytic Riemann–Roch); `PlanarWeyl` supplies the planar Weyl lemma.  Still absent are general abstract/Leray sheaf cohomology for arbitrary covers, analytic `H¹` for non-chart-disk/unbounded complexes, and a global Dolbeault complex on `Place ℂ F` (the smooth-form complex of the Kirov port is not imported into FLTForHuman).  Jacobian-challenge has analytic `O(D)` sections, germs, Čech `H¹`, and `H^{0,1}` for an abstract compact Riemann surface.
- **Lüroth and Weierstrass semigroups.** Mathlib has Lüroth's theorem (`RatFunc.Luroth`) but no Lüroth semigroup or Weierstrass semigroup of places. No such semigroup material was found in Jacobian-challenge, FLTForHuman, or the FLT pin.
- **Picard group and Picard variety.** Jacobian-challenge has no separately constructed Picard group/variety; the identification `Div⁰/Principal ≃ Jac` is the content of `AX_AbelTheorem`. FLTForHuman has the divisor class groups `Pic`/`Pic0` and their Abel–Jacobi uniformization. The FLT pin has the general Jacobian scheme construction `Pic0.exists_jacobianPack_of_isAlgClosed` and `PolarisedAbelianScheme`; Mathlib has ring Picard groups and invertible modules.
- **Line bundles and `O(D)`.** Jacobian-challenge's `LineBundle D` is a divisor-indexed tag type with no transition functions, gluing data, or Picard-group multiplication; only its `H⁰` and `H¹` are real. The FLT pin has algebraic relative effective divisors, universal divisors, and rigidified line bundles. Mathlib has `CommRing.Pic` and invertible modules. No bundled holomorphic line bundle `O(D)` on `Place ℂ F` was found.
- **Remaining axioms and `sorry`s.** In jacobian-challenge: `AX_PeriodCycleBasis`; `intersectionForm`, `AX_IntersectionForm_alternating`, `AX_IntersectionForm_perfect`; `AX_PluckerFormula`; `AX_PlaneCurveAffine_connected`; `AX_torus_uniformization`. `Jacobians/RiemannSurface/Cohomology/RiemannRochAnchor.lean` proves its three headlines by `sorry`; Kirov's `abelJacobi_twoPoint_ne_zero` also uses `sorry`. Historical `AX_` names that are now theorems include `AX_RiemannRoch`, `AX_SerreDuality`, `AX_BranchLocus`, `AX_AbelTheorem`, and `AX_genus_eq_zero_iff_homeo` (see their entries for the current status).
- **Pin material not in the ported tree.** `serrePairing` and its bijectivity; two-chart `cechH1`, `cechH0`, `cechH1ToH1` and its bijectivity; logarithmic de Rham `H1`/`H1O`; general `CurveModel`/`CurveModelConstruction`; general Jacobian scheme construction; `PolarisedAbelianScheme`/`IsRiemannForm`; the pin's trace/Čech pullback machinery. The port has `CellDissection` (see the homology entries) and the adelic `WeilDuality`/`WeilDualityAdelic` rows instead of the pin's two-chart Čech and log de Rham material.
- **Covering spaces and branched covers.** Jacobian-challenge has covering spaces, monodromy, branched-cover data, branch loci, and local sheet systems. Mathlib has the general topological covering-map API (`IsEvenlyCovered`, `IsCoveringMap`, `IsCoveringMapOn`). FLTForHuman has the finite covering `isCoveringMapOn_evalAt` away from a finite branch set and the ramification-sum/different formulas. No general branched-covering category or Riemann–Hurwitz theorem as such is stated beyond these ingredients.
- **Explicit models.** Jacobian-challenge has projective-line, elliptic (complex torus), hyperelliptic, and plane-curve models. The FLT pin has Weierstrass/elliptic models and the general `CurveModel` construction. Mathlib has Weierstrass/Jacobian algebraic models. FLTForHuman has Weierstrass models and genus-one gates; no hyperelliptic model was found in Mathlib, FLTForHuman, or the pin.
- **Period matrices and intersection form.** Jacobian-challenge has period matrices (`tauMatrix`, `tauSiegel`, `SiegelUpperHalfSpace`) and an intersection form, but the latter is introduced by axioms (`intersectionForm` and its alternating/perfectness axioms). The pin's `RiemannForm` is not a Riemann-surface intersection form. Mathlib, FLTForHuman, and the pin have no `H¹` intersection form or period-matrix construction in this catalogue.
- **Vendor duplication in jacobian-challenge.** `Jacobians/Vendor/Kirov/` is a selected copy of Kirov forms/genus/line-integral code; the full Kirov–Dolbeault port is `vendor/kirov-dolbeault-port/KirovDolbeault/`, and `vendor/kirov-jacobian-claude-dolbeault/` is a near-duplicate of that port. Citations in the jacobian-challenge sections point to the canonical port where possible.
- **Riemann existence proper.** The usual analytic-to-algebraic Riemann existence theorem (abstract compact Riemann surface → function field/projective curve) is absent from all four sources. The FLT port's surface is built in the algebraic-to-analytic direction from `IsFunctionField ℂ F`; `jacobian-challenge` defers `AX_RiemannExistence` in its planning documents and sidesteps it with explicit projective models.


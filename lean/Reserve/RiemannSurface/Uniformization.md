# Survey: uniformization and the module plan

This note records a survey of the proposed elementary proof of the Uniformization Theorem
for compact Riemann surfaces, using Perron/Green-function methods rather than
L²/Sobolev/distribution theory.  The survey
ignores bibliographic ordering; it checks the mathematical content and Lean/Mathlib
support for the proposed module decomposition.

## 0. Context and scope

The analytic Serre-duality route in `SerreDuality.md` is complete and now lives in
`lean/FLTForHuman/RiemannSurface/`; it gives the unconditional genus equality
`analyticGenus X = genus` and the exact dimension `finrank H⁰(X, Ω¹) = genus`.
The Uniformization programme is therefore the next active frontier.  The completed
layers are the universal-cover construction (`UniversalCover.lean`), the planar
Dirichlet/Harnack layer (`DiskPoisson.lean`), subharmonic functions and Poisson
modification (`Subharmonic.lean`), Perron's theorem (`Perron.lean`), the Green-function
construction (`GreenPotential.lean`, `LocallyConstantCech.lean`, `GreenFunction.lean`),
the general degree-one holomorphism theorem (`DegreeOneHolo.lean`), and the compact
genus-zero layer of `Uniformization.lean`.

**Part 1 is complete; the next frontier is Part 2 (`PLAN.md` §3–§4).**  For a compact
connected simply connected Riemann surface `X`, the identification `X ≃ₜ OnePoint ℂ` is
now assembled: `RiemannSphere.lean` supplies the complex atlas on `OnePoint ℂ` and
`Uniformization.exists_homeomorph_onePoint` gives the biholomorphic homeomorphism; see
§1.6.  The remaining parts of the survey (non-compact exhaustion, disk/plane dichotomy,
quotient uniformization) are the next work.

1. existence and construction of the universal cover of a compact Riemann surface
   (done in `UniversalCover.lean`; quotient/deck packaging still open);
2. the general Uniformization Theorem (classification of simply connected Riemann surfaces
   as sphere, plane, or disk, and the quotient form for general surfaces).

The proposed module decomposition is (with the Green-function layer split into a
potential-theory module and a Stage 2/3 uniformizer module, plus the reusable Čech
cocycle extraction):

* `UniversalCover.lean`
* `DiskPoisson.lean`
* `Subharmonic.lean`
* `Perron.lean`
* `GreenPotential.lean`
* `LocallyConstantCech.lean`
* `GreenFunction.lean`
* `DegreeOneHolo.lean`
* `RiemannSphere.lean`
* `Uniformization.lean`

The ten Uniformization modules listed above stay under `lean/Reserve/RiemannSurface/`; the
supporting Riemann-existence and analytic infrastructure (`Sheaves`, `ChartDiskCover`,
`HoloOneForm`, `AnalyticSerreDuality`, `CechMontel`, `Covering`, etc.) now lives under
`lean/FLTForHuman/RiemannSurface/` so it can be imported from the main tree.

## 1. Module-by-module survey

### 1.1 UniversalCover.lean

**Mathematical content.** Given a connected Riemann surface `X` with basepoint `x₀`,
construct the universal cover as based paths from `x₀` modulo homotopy with fixed
endpoints, prove the projection is a covering map, pull back the complex atlas, and prove
the total space is simply connected.

**Mathlib support and gaps.**

* `Path.Homotopic.Quotient` exists in `Mathlib/Topology/Homotopy/Path.lean`.
* `IsCoveringMap`, `IsEvenlyCovered`, `IsCoveringMapOn` exist in
  `Mathlib/Topology/Covering/Basic.lean`.
* Path and homotopy lifting are available in `Mathlib/Topology/Homotopy/Lifting.lean`,
  including `IsCoveringMap.exists_path_lifts`, `IsCoveringMap.liftPath`,
  `IsCoveringMap.liftPathQuotient`, `IsCoveringMap.map_liftPathQuotient`, and
  `IsCoveringMap.existsUnique_continuousMap_lifts`.
* There is **no universal-cover construction/existence theorem in Mathlib** as far as the
  survey found.  The file `lean/FLTForHuman/RiemannSurface/Covering.lean` defines a
  bundled `UniversalCover X` structure and deck transformations, but explicitly does not
  assert existence.

**Assessment.** Mathematically viable and standard, but the `UniversalCover` module is
not just “lift the charts”: one must construct the path-homotopy quotient topology, prove
the projection is a covering map (using local contractibility/semilocal simple
connectivity of manifolds), prove simple connectivity of the total space, and verify the
pulled-back atlas makes the projection locally biholomorphic.  The statement that disks in
a `ChartDiskCover` are evenly covered is mathematically reasonable because disks are
simply connected once the covering map exists.  The main missing Mathlib piece is the
universal-cover existence construction itself.

**Status in the repository (after the second-countability work).**  `UniversalCover.lean`
now compiles and proves the existence theorem `exists_universalCover` for connected complex
manifolds, together with:

* `proj_continuous`, `proj_isOpenMap`, and `isCoveringMap_proj`;
* `carrierT2Space`, `carrierPathConnected`, and `carrierSimplyConnected`;
* the pulled-back complex atlas (`carrierChartedSpace`, `carrierIsManifold`) and
  `proj_mdifferentiable`;
* `carrierSecondCountable`, now unconditional under `[SecondCountableTopology X]` (the
  former explicit fibre-countability hypothesis is gone).

What remains in this direction is not existence of the cover but the deck-transformation/
quotient packaging and the analytic uniformization of the cover (disk/plane/sphere).  The
construction works without second countability; second countability of the total space is
the extra theorem needed when the base is second countable.

#### 1.1.1 Hard-earned insight: counting path-homotopy classes

Proving `Countable (Path.Homotopic.Quotient x₀ x)` by subdividing `[0, 1]` into `Fin N` equal
pieces is a trap: it forces dependent `Fin (N + 1)` casts, subpath boundary re-indexing, and
path-concatenation associativity bookkeeping.  Two subtler mathematical traps also appear:

* **Dyadic bisection still has an endpoint-mismatch problem.**  Splitting two paths at the
  midpoint gives halves with different midpoint values, so they cannot be compared
  relative-endpointwise without moving subdivision vertices along paths.
* **A disk sequence alone need not determine a class.**  If adjacent chart-disk
  intersections are disconnected, choosing junction points in different path components
  can change the homotopy class by a loop in the union of the two disks.  One must record
  path-component information, or work with dense vertices that already encode it.

The working proof in `UniversalCover.lean` avoids both issues as follows:

1. Use `exists_path_partition` to split a path into chart-disk pieces, avoiding manual
   `Fin (N + 1)` boundary arithmetic.
2. Take a countable dense set `V` containing the basepoint (`exists_countable_dense_with_base`)
   and move every subdivision point to a point of `V` in the same **path component** of the
   relevant intersection, using `pathComponentIn`, `IsOpen.pathComponentIn`,
   `Dense.exists_mem_open`, and `JoinedIn.somePath`.
3. Index the resulting combinatorial datum by the countable sigma type
   `(M : ℕ) × (Fin M → V) × (Fin (M + 1) → ι)`, where the first `Fin` entries are dense
   interior vertices and the second are chart-disk indices.
4. Compare the original path with the canonical quotient concatenation using the existing
   `concatQFin_conj` telescoping lemma, together with small quotient-cast/cancellation
   lemmas added in the file (`quotient_cast_trans`, `mk_const_trans_left`,
   `mk_trans_const_right`).

The resulting theorem is `countable_pathHomotopicQuotient`, and it is what discharges the
old hypothesis in `carrierSecondCountable`.  The proof is longer than the optimistic
“~80 lines” estimate, but it is local, reusable, and avoids the dependent `Fin`-reindexing
pain.  The lesson for the remaining Riemann-surface modules is that countable-invariant
arguments in Lean should go through existing quotient-groupoid algebra and explicit
combinatorial data types, not through raw `Fin` subdivision of paths.

### 1.2 DiskPoisson.lean

**Mathematical content.** On a disk `ball c R`, define the Poisson integral of continuous
boundary data, prove it is harmonic, prove boundary convergence, prove Harnack's
inequality, and show that locally uniform limits of harmonic functions are harmonic.

**Mathlib support and gaps.**

* `Real.circleAverage` exists in `Mathlib/MeasureTheory/Integral/CircleAverage.lean`.
  It is explicitly a measure-theoretic circle average (an integral against the
  rotation-invariant measure).
* The Poisson kernel exists as root-namespace `poissonKernel` in
  `Mathlib/Analysis/Complex/Poisson.lean` (not `Complex.poissonKernel`).
* The Poisson formula for already-holomorphic/harmonic functions exists, e.g.
  `DiffContOnCl.circleAverage_poissonKernel_smul` at
  `Mathlib/Analysis/Complex/Poisson.lean:277`, and
  `InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul` /
  `HarmonicContOnCl.circleAverage_poissonKernel_smul` in
  `Mathlib/Analysis/Complex/Harmonic/Poisson.lean`.
* Mathlib's `HarmonicOnNhd` / `HarmonicAt` in
  `Mathlib/Analysis/InnerProductSpace/Harmonic/Basic.lean` define harmonicity via the
  Laplacian on finite-dimensional inner product spaces.  So one does not need to define
  Laplacian from scratch if that API is used; alternatively, a complex-analytic local
  real-part definition is possible, but it is a separate design choice.
* Mathlib does **not** have the Poisson-integral Dirichlet solver for arbitrary continuous
  boundary data, the kernel-peaking/boundary-limit theorem, Harnack's inequality/theorem, or
  a general “local uniform limit of harmonic functions is harmonic” theorem (the
  holomorphic local-uniform-limit theorem is in
  `Mathlib/Analysis/Complex/LocallyUniformLimit.lean`).

**Assessment.** This is a reasonable first analytic prototype because the circle average,
Poisson kernel, harmonic-on-inner-product-space API, and removable-singularity results are
already present.  However, the boundary-value solver, boundary convergence, and Harnack
inequality are new.  The phrase “without measure theory” should be interpreted as
“without Sobolev spaces, L² theory, or distributions”; `Real.circleAverage` itself is
measure-theoretic.

**Landed first layer in the repository.**  `DiskPoisson.lean` now contains the foundational
definition and the first analytic identities:

* `diskPoissonIntegral c R f w = circleAverage (fun z => poissonKernel c w z * f z) c R`;
* `diskPoissonIntegral_eq_self` — reproduction for functions harmonic on `ball c R` and
  continuous on `closedBall c R`;
* `diskPoissonIntegral_const` and `diskPoissonIntegral_nonneg`;
* `harmonicOnNhd_diskPoissonIntegral`;
* `exists_holomorphic_re_eq_diskPoissonIntegral`.

Two implementation points are worth recording:

1. The reproduction lemma should go through
   `InnerProductSpace.HarmonicContOnCl.mk_ball` and
   `HarmonicContOnCl.circleAverage_poissonKernel_smul`, rather than applying
   `HarmonicOnNhd.circleAverage_poissonKernel_smul` directly: the Mathlib harmonic formula in
   the latter form wants harmonicity on the **closed** disk, while the natural hypothesis here
   is harmonicity on the open disk plus continuity on the closed disk.
2. Harmonicity and the holomorphic lift are proved together via the complex Herglotz–Riesz
   integral `diskHerglotzIntegral`, whose real part is the Poisson integral.  Translating the
   center to `0` with `circleAverage_map_add_const` lets one use Mathlib's
   `analyticOnNhd_circleAverage_herglotzRieszKernel_smul` and
   `re_circleAverage_herglotzRieszKernel_smul`; harmonicity then follows from
   `AnalyticAt.harmonicAt_re` (needs an import of
   `Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions`).

**Status.** The remaining obligations are now landed in `DiskPoisson.lean`:
`poissonKernel_le_of_dist_ge`, `tendsto_diskPoissonIntegral_boundary`, `poissonKernel_bounds`,
`harnack_inequality`, and `harmonicOnNhd_of_tendstoLocallyUniformlyOn`.  The locally-uniform-limit
step restricts to a closed disk and its compact boundary sphere, uses local uniform convergence to
obtain uniform convergence on the sphere, reproduces each harmonic `F n` by its Poisson integral
on the open disk, and identifies the limit by uniqueness of limits (no holomorphic lift needed).

### 1.3 Subharmonic.lean

**Mathematical content.** Define subharmonic functions on a domain/on `X` via upper
semicontinuity and circle-average inequalities, prove the strong maximum principle, and
construct Poisson modifications of subharmonic functions on balls.

**Mathlib support and gaps.**

* `UpperSemicontinuousOn` exists in `Mathlib/Topology/Semicontinuity/Defs.lean`.
* There is no `SubharmonicOn` definition in Mathlib.  `Subharmonic`, strong maximum
  principle, and Poisson modification of subharmonic functions must be developed.
* If subharmonic functions are allowed to take `-∞`, `Real.circleAverage` is not directly
  available on `EReal` (it is stated for normed real spaces).  One must either use
  finite-valued `ℝ` functions or build a careful extended-value/circle-integrability layer.

**Assessment.** Mathematically standard and mostly elementary, but the definition and the
`-∞` conventions need careful design.  `poissonModify_subharmonic` depends on the Dirichlet
solver in `DiskPoisson.lean`; the upper-semicontinuity preservation and circle-average
inequality are the main bookkeeping.

**Status.** The finite-valued real layer is landed in `Subharmonic.lean`: it defines
`SubharmonicOnPlanar` on open subsets of `ℂ` and `SubharmonicOn` on a complex manifold via
canonical charts, proves monotonicity and closure under `max`, addition, and nonnegative scalar
multiplication, and establishes the strong maximum principle on connected open sets (planar and
surface versions).  The upper-semicontinuous disk Poisson integral `diskPoissonIntegralUSC` is
defined via the infimum over continuous majorants (equivalently the decreasing sup-convolution
envelope), with `harmonicOnNhd_diskPoissonIntegralUSC` and boundary upper-semicontinuity.  The
Poisson modification `poissonModify` comes with its agreement lemmas, domination
(`le_poissonModify`), upper semicontinuity
(`poissonModify_upperSemicontinuousOn`), harmonicity on the open ball
(`poissonModify_harmonicOnNhd_ball`), and preservation of subharmonicity
(`poissonModify_subharmonicOnPlanar`).  These declarations compile without `sorry`.

### 1.4 Perron.lean

**Mathematical content.** Define a Perron family (non-empty, locally bounded above, closed
under max and Poisson modification), prove its supremum is harmonic, and use this as the
supremum engine for the Dirichlet problem/Green function.

**Mathlib support and gaps.**

* No Perron family or Perron’s theorem for harmonic functions exists in Mathlib.  The
  “Perron integral” in `Mathlib/Analysis/BoxIntegral` is unrelated.
* Harnack’s theorem, which the proof sketch invokes, must be proved in `DiskPoisson.lean`.

**Mathematical caveats.**

* “Without measure theory” again means no Sobolev/distribution theory; circle averages
  and Poisson integrals are measure-theoretic.
* The sketch “take a maximizing sequence at `z₀`, replace by Poisson modifications of
  `max u_1 … u_n`, and use Harnack to show the limit agrees with `sSup ℱ` everywhere on
  the ball” omits the standard comparison argument: one must show the increasing harmonic
  limit on a subball equals the Perron supremum at every point of that ball, not only at
  `z₀`.  This is true but requires the usual Harnack/comparison lemma.
* The hypotheses for a Perron family must include the right local boundedness/upper
  semicontinuity and boundary conditions for the intended Dirichlet problem; a generic
  “non-empty, locally bounded above, closed under max/Poisson modification” family is only
  the abstract supremum engine, not yet a Dirichlet solution.

**Status (landed declarations).** `Perron.lean` now compiles without `sorry`.  It provides
canonical chart disks (`chartDisk`, `isOpen_chartDisk`, `center_mem_chartDisk`,
`extChartAt_symm_mem_chartDisk`, `exists_radius_disk_subset`), the chart-compatible
subharmonicity predicate `SubharmonicOnCharts` (with `SubharmonicOnCharts.toSubharmonicOn`),
and the surface Poisson modification `poissonModifySurface` with agreement
(`poissonModifySurface_of_mem`, `poissonModifySurface_of_not_mem`,
`poissonModifySurface_eq_self_on_sphere`), domination (`le_poissonModifySurface`),
harmonicity in the `p₀` chart (`poissonModifySurface_harmonicOnNhd_ball`), upper
semicontinuity (`poissonModifySurface_upperSemicontinuousOn`), and preservation of
chart-compatible subharmonicity (`poissonModifySurface_subharmonicOnCharts`).  The Perron
layer defines `perronFunction`, `PerronFamily`, a maximizing sequence
(`PerronFamily.exists_maximizing_sequence`), the harmonic limit of Poisson-modified
cumulative maxima (`PerronFamily.exists_harmonic_limit`), the ball version
`perron_harmonicOn_of_lt`, and the main canonical-chart statement `perron_harmonicOn`.
The key design point is that the existing local `SubharmonicOn` definition does not by
itself give planar subharmonicity on every chart ball without a holomorphic
chart-change theorem for subharmonicity; `PerronFamily` therefore carries both the
`SubharmonicOn` field and the stronger `SubharmonicOnCharts` field used by the Poisson
modification closure.  The preservation theorem also uses a planar harmonic-replacement
lemma (`SubharmonicOnPlanar.of_harmonic_replace`) and harmonicity under holomorphic chart
transitions, assuming `T2Space X` and `IsManifold 𝓘(ℂ) ω X`.  The Perron comparison step
combines the previous maximizing sequence with a maximizing sequence at the new point via
cumulative maxima, then applies the planar strong maximum principle to the nonnegative
harmonic difference.

### 1.5 GreenFunction.lean

**Module split (refactor).**  The Green-function layer is now organized into three
modules.  `GreenPotential.lean` holds Stage 1 potential theory: the boundary maximum
principle, `poleHarm`, `GreenFamily` and its closure/projection lemmas, `greenFunction`,
`greenPerronFamily`, and the Stage 1 harmonicity, nonnegativity, pole-bound, local
positivity and global positivity results.  `GreenFunction.lean` is the slimmer Stage 2/3
module (local holomorphic lifts, the planar removable-singularity theorem, near-pole
uniformizers, the conditional global lift, and the properness/open-mapping/surjectivity
layer); it imports `GreenPotential.lean` and `LocallyConstantCech.lean`.
`LocallyConstantCech.lean` contains the reusable discrete-fiber Čech splitting theorem
`LocallyConstantCocycle.exists_splitting` (with additive twin
`LocallyConstantAddCocycle.exists_splitting`), extracted from the uniformizer gluing
argument.  `GreenUniformizerAtlas.exists_globalPhi` now calls
`LocallyConstantCocycle.exists_splitting` directly on the `ratioSpin` cocycle instead of
building an inline `FiberBundleCore`; the global uniformizer theorems keep their previous
statements.  All three modules compile individually with no `sorry`/`admit`, and no
unsupported axioms were added.

**Mathematical content.** Define the Green family at a pole `p₀`, prove the Green function
exists when the family is non-empty, and use local harmonic conjugates to construct
`Φ = exp(-G - i G*)` mapping a simply connected surface to the disk.

**Adopted sign/support convention (correction carried into implementation).**

Work on a relatively compact open domain `Ω ⋐ X` with `p₀ ∈ Ω`.  Define a
`GreenFamily Ω p₀` to consist of subharmonic functions `u ≤ 0` on `Ω \ {p₀}` that vanish
outside a compact subset of `Ω` (equivalently, `limsup` at `∂Ω` is `≤ 0`) and satisfy
`u(z) - log ‖z‖ ≤ C` near `p₀` in a chart centered at `p₀`.  Then
`G_Ω = - sSup (GreenFamily Ω p₀)` is positive on `Ω \ {p₀}` and has
`G_Ω(z) + log ‖z‖` bounded near the pole.  For the global surface use
`G_X = sup_n G_{Ω_n}` over an exhaustion.  This is the convention under which
`Φ = exp(-G - i G*)` maps into the unit disk.

**Mathlib support and gaps.**

* `Complex.log` exists.
* `Complex.differentiableOn_update_limUnder_of_bddAbove` exists in
  `Mathlib/Analysis/Complex/RemovableSingularity.lean` (inside namespace `Complex`).
* Local holomorphic primitives on disks are available via
  `DifferentiableOn.isExactOn_ball` in `Mathlib/Analysis/Complex/HasPrimitives.lean`.
* There is no Green-function theory, harmonic-conjugate monodromy package, or general
  uniformizer construction in Mathlib.

**Remaining mathematical obligations.**

* `exists_greenFunction (when GreenFamily is nonempty)` is only a conditional statement;
  actual existence of the Green function for the domains used in `Uniformization.lean`
  must be proved separately.
* The claim that `Φ` is a biholomorphism onto the punctured disk needs the properness/
  boundary/degree-one argument, not only local single-valuedness of `exp`.  The period
  around `p₀` has the expected `±2πi` value after fixing the sign convention, and the
  statement “zero around all other loops since `SimplyConnectedSpace X`” needs the
  corresponding fundamental-group/primitive argument on `X \ {p₀}`.

**Status after the first implementation pass (`GreenFunction.lean`).**

`GreenFunction.lean` compiles (single-file check) with no `sorry`/`admit`.  Landed in
Stage 1:

* `GreenFamily Ω p₀ r₀` with its projections, `GreenFamily.max_mem`,
  `GreenFamily.poissonModify_mem`, `GreenFamily.bddAbove_local`, the one-sided pole
  upper bound `pole_bound`/`pole_upper_bound`, and
  `exists_compact_support_of_isCompact_closure`;
  `GreenFamilyLowerPoleBound` records the extra hypothesis that the family contains a
  genuine logarithmically bounded pole (needed for the two-sided Green-function pole
  bound; the old two-sided family specification made `GreenFamily` empty for large
  domains);
* `greenPerronFamily` and `greenFunction`, with `greenFunction_harmonicOn`,
  `greenFunction_nonneg`, `greenFunction_add_poleHarm_ge`,
  `greenFunction_add_poleHarm_bounded` (the latter now takes
  `GreenFamilyLowerPoleBound` and returns an existential bound),
  `greenFunction_pos_local`, `continuousAt_greenFunction`,
  `subharmonicOn_neg_greenFunction`, and `greenFunction_pos` (the last under
  `chartDisk p₀ r₀ ⊆ Ω` and `IsPreconnected (Ω \ {p₀})`).

Two conventions were adjusted to keep the family nonempty and the pole expansion usable:
the pole radius `r₀` is an explicit parameter of `GreenFamily`/`greenFunction`, and the
support condition is `∀ p ∉ Ω, u p = 0` (for relatively compact `Ω` this gives compact
support in `closure Ω`); the literal condition
`∃ K ⊆ Ω, IsCompact K ∧ ∀ p ∉ K, u p = 0` is incompatible with `u ≤ 0` being subharmonic
and having a nontrivial logarithmic pole.  The pole bound is stored in the
radius-absorbed **one-sided** form
`u p - log ‖e₀ p - e₀ p₀‖ ≤ -log r₀` on `chartDisk p₀ r₀ \ {p₀}`.  (An earlier
two-sided `|u - log ‖·‖| ≤ -log r₀` specification was removed because it made
`GreenFamily Ω p₀ r₀` empty for large domains such as `B(0,100)` with `r₀ = 1/2`.)
The lower bound on `G + log ‖e₀ · - e₀ p₀‖` follows from the one-sided family bound via
`greenFunction_add_poleHarm_ge`; a genuine lower-bounded pole witness is recorded by
`GreenFamilyLowerPoleBound` for the two-sided bound used in the near-pole removable-
singularity argument.

**Status after the second implementation pass (`GreenFunction.lean`).**

`GreenFunction.lean` still compiles (single-file check) with no `sorry`/`admit`.

Stage 2 near-pole obligations are now unconditional.  The key removable-singularity
argument is encapsulated in the general planar theorem
`exists_holomorphic_on_ball_of_bounded_harmonic_punctured` (bounded harmonic on a
punctured disk extends as the real part of a holomorphic function on the half-radius
disk).  Applying it to `G + log ‖e₀ · - e₀ p₀‖` gives:

* `harmonicOnNhd_greenFunction_poleChart` and
  `harmonicOnNhd_greenFunction_add_poleHarm` (harmonicity in the pole chart);
* `greenFunction_add_poleHarm_ge_chart` (the one-sided lower bound at the pole);
* `exists_near_pole_holomorphic_lift`, `exists_near_pole_harmonic_extension` and
  `exists_near_pole_localUniformizer` (these near-pole theorems now take
  `GreenFamilyLowerPoleBound`), the last with the modulus identity
  `‖localUniformizer c₀ h₀ w‖ = exp(-G(e₀⁻¹ w))` on the punctured half-radius chart
  ball.  The older conditional `exists_near_pole_holomorphic_lift_of_extension` is kept
  for backward compatibility.

The global cocycle-gluing step is stated conditionally as
`exists_global_uniformizer_of_global_lift`: assuming a global holomorphic lift `f` of
`G` on `Ω \ {p₀}` (with `Re f = G`), `exp(-f)` extends across `p₀` by removable
singularity to a global holomorphic `Φ` with `Φ(p₀)=0` and `‖Φ‖ = exp(-G)` on
`Ω \ {p₀}`.  The unresolved point is the cocycle trivialization itself: producing `f`
from the local lifts on simply connected `Ω` via the locally constant `ℂ^×`/additive
monodromy cocycle (equivalently glueing `localUniformizer` and `exp(-f_i)` directly on
`Ω`).

Stage 3 ingredients landed: `greenFunction_le_neg_of_mem`,
`tendsto_greenFunction_zero_of_barrier` (barrier decay `G → 0` at a frontier point from
`c * b ∈ GreenFamily`), `uniformizer_maps_ball` (a uniformizer with `G > 0` maps into the
unit disk), `tendsto_norm_uniformizer_one_of_barrier` (`‖Φ‖ → 1` at the frontier), and the
conditional topological conclusion `exists_uniformizer_homeomorph` (a proper, surjective
and injective uniformizer yields a homeomorphism onto the unit disk).  Still missing for
Stage 3: the unconditional cocycle gluing; deriving properness from the boundary modulus
and relative compactness of `Ω`; the open-mapping/surjectivity step; and the degree-one
argument giving injectivity (simple zero at `p₀`, discrete branch locus, constant fiber
cardinality) together with holomorphy of the inverse.  No unsupported axioms were added.

**Status after the third implementation pass (`GreenFunction.lean`).**

`GreenFunction.lean` still compiles (single-file check) with no `sorry`/`admit`.

Three of the four remaining Stage 3 gaps were closed without sheaf/étale-space
infrastructure (the fourth, Gap 4, was closed in the pass recorded below):

* **Global uniformizer (Gap 1).**  `GreenUniformizerAtlas` packages a cover of `Ω` by
  canonical chart disks with holomorphic local uniformizers, normalized at the pole.
  `exists_greenUniformizerAtlas` constructs this atlas from the near-pole uniformizer and
  `exists_local_holomorphic_lift`.  `GreenUniformizerAtlas.exists_globalPhi` builds the
  explicit discrete `S¹`-bundle of the atlas via `FiberBundleCore` (transition factors
  `ratioSpin` are locally constant by the local uniqueness lemma
  `green_ratio_eq_const`), obtains a covering map with
  `FiberBundle.isCoveringMap`, and lifts the identity of `Ω` using
  `IsCoveringMap.existsUnique_continuousMap_lifts` under `[SimplyConnectedSpace Ω]`.
  The resulting global holomorphic `Φ` satisfies `GreenSolutionOn` (hence
  `|Φ p| = exp(-G p)` off the pole, `Φ p₀ = 0`) and agrees with the near-pole
  `localUniformizer`.  `exists_global_uniformizer` is the unconditional packaged form,
  including the chart derivative formula
  `deriv (Φ ∘ e₀⁻¹) c₀ = exp(-h₀ c₀) ≠ 0`.  Supporting lemmas include
  `green_mdifferentiableOn_comp_chart`, `greenSolutionOn_exp_neg_chartLift`,
  `greenSolutionOn_nearPole`, and `localUniformizer_hasDerivAt`.

* **Properness (Gap 2).**  `isProperMap_uniformizer_of_boundary` proves that a holomorphic
  `Φ` on a relatively compact `Ω` (`IsCompact (closure Ω)`), mapping into the unit disk
  and with `‖Φ p‖ → 1` at every frontier point, is proper onto the unit disk.  The proof
  extracts a finite frontier subcover of boundary neighborhoods and uses compactness of
  `closure Ω \ V`; it uses `isProperMap_iff_isCompact_preimage`.

* **Open mapping and surjectivity (Gap 3).**  The identity theorem for holomorphic
  functions on preconnected domains is `holo_eqOn_of_preconnected_of_nonempty_open_eq`.
  Together with `green_ratio_eq_const` and the nonconstancy lemma
  `GreenSolutionOn.not_constant`, it gives `uniformizer_isOpenMap` via the local
  open-mapping theorem in charts; `uniformizer_surjective` then combines openness,
  properness and connectedness of the unit disk to obtain surjectivity onto the unit
  disk.

**Gap 4 closed (degree one and holomorphic inverse).**  The critical set of the global
uniformizer is handled by the manifold-derivative/chart-derivative dictionary
`mfderiv_eq_zero_iff_deriv_chart`; its zero set is closed (`isClosed_mfderiv_eq_zero`),
discrete (`isDiscrete_mfderiv_eq_zero`), and countable (`countable_mfderiv_eq_zero_of_proper`)
using the compact exhaustion supplied by properness.  Every fiber is finite
(`finite_fiber_of_proper_holomorphic`), the map restricts to a local homeomorphism and an
open map on the regular locus (`isLocalHomeomorphOn_ball_of_mfderiv_ne_zero`,
`isOpenMap_ball_of_holomorphic`), and the image of the critical set is closed and discrete
(`isClosed_isDiscrete_image_criticalSet`).  Removing the countable critical-value set from
the unit disk leaves a preconnected set (`isPreconnected_ball_diff_countable`) which is
also dense (`dense_ball_diff_countable`).  Over the regular values the map is a covering
map (`isCoveringMapOn_regularValues`); fibers have locally constant cardinality
(`natCard_fiber_eq_of_homeomorph`, `isLocallyConstant_natCard_fiber`), and the simple zero
at `p₀` gives a regular value of fiber cardinality one
(`exists_regularValue_fiber_card_one`, `natCard_fiber_eq_one_of_mem_regularValues`), hence
fiber cardinality one over every regular value.  Injectivity then follows from the open
mapping theorem, Hausdorff separation, and density of the regular values
(`injective_of_proper_holomorphic`).  The inverse is holomorphic on the regular values by
the inverse-function theorem in charts (`mdifferentiableAt_inv_of_mem_regularValues`), and
extends across the closed discrete critical-value set by the removable-singularity theorem
(`mdifferentiableAt_inv_of_proper`).  The packaged conclusion is
`uniformizer_injective_and_holomorphic_inverse`, with the Green-uniformizer specialization
`uniformizer_injective_and_holomorphic_inverse_of_green`.  No unsupported axioms were
added.

**Status after the extraction/refactor pass (`GreenPotential.lean`,
`LocallyConstantCech.lean`, `GreenFunction.lean`).**  Stage 1 was moved verbatim into
`GreenPotential.lean`; Stages 2 and 3 remain in `GreenFunction.lean`, which now imports
`GreenPotential.lean` and `LocallyConstantCech.lean`.  The discrete-fiber `FiberBundleCore`
plus `IsCoveringMap.existsUnique_continuousMap_lifts` gluing argument formerly inline in
`GreenUniformizerAtlas.exists_globalPhi` is now the standalone theorem
`LocallyConstantCocycle.exists_splitting` in `LocallyConstantCech.lean`; its additive
version `LocallyConstantAddCocycle.exists_splitting` is generated by `to_additive`.
`exists_global_uniformizer_of_global_lift`, the properness, open-mapping and surjectivity
theorems are unchanged.  `GreenUniformizerAtlas.exists_globalPhi` now takes the cohomological
splitting hypothesis `HasLocallyConstantSplitting Ω` (defined in `LocallyConstantCech.lean`)
instead of `[SimplyConnectedSpace Ω]`; `GreenFunction.exists_global_uniformizer_of_splitting`
is the splitting-based global uniformizer, and `exists_global_uniformizer` remains its
simply-connected corollary.  Gap 4 was closed by
`uniformizer_injective_and_holomorphic_inverse` and has now been factored into the
general module `DegreeOneHolo.lean`.

**Degree-one holomorphisms (`DegreeOneHolo.lean`).**  `DegreeOneHolo.lean` isolates the
Gap 4 argument for arbitrary connected Hausdorff Riemann surfaces `M`, `N`: the critical
set is closed and discrete (`isClosed_mfderiv_eq_zero_general`,
`isDiscrete_mfderiv_eq_zero_general`), the critical values are closed and locally finite
(`isClosed_and_locallyFinite_criticalValues_of_proper`), the regular-value complement is
preconnected and dense (`isPreconnected_and_dense_compl_of_localChart`), the map is a
covering map over the regular values (`isCoveringMapOn_regularValues_of_proper`), fibre
cardinality is locally constant (`isLocallyConstant_natCard_fiber_general`), and the unique
unramified preimage pins it to one.  Open mapping and the inverse-function/removable-
singularity argument give the main theorem
`biholomorph_of_isProperMap_of_unique_preimage`.  In `GreenFunction.lean`,
`uniformizer_injective_and_holomorphic_inverse` and
`uniformizer_injective_and_holomorphic_inverse_of_green` now call this general theorem
directly (with the unit disk as target), while their previous statement names and the
Stage 1/2/3 Green-uniformizer API are preserved.  `GreenFunction.lean` remains green with no
`sorry`/`admit`.

### 1.6 Uniformization.lean

**Mathematical content.** Prove the three-model classification: compact simply connected
case (`X ≅ ℙ¹`), non-compact exhaustion by relatively compact simply connected domains,
and the Green-function/Montel dichotomy giving `X ≅ 𝔻` or `X ≅ ℂ`, then quotient
uniformization.

**Mathlib support and gaps.**

* There is no Riemann-surface Uniformization Theorem or Riemann-mapping theorem in
  Mathlib.  (The Mathlib category-theory “Uniformization” file is unrelated.)
* There is no ready-made holomorphic **Montel normal-families theorem** or **Koebe
  distortion theorem** in Mathlib.  Mathlib’s `MontelSpace` is a locally convex
  functional-analytic notion, not Montel’s theorem for holomorphic functions.  However,
  the Reserve already has `CechMontel.lean`, which derives scalar Montel compactness from
  the Cauchy derivative estimate
  `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` and
  `BoundedContinuousFunction.arzela_ascoli`; `BddHolo.lean` transports this intrinsically
  to Riemann surfaces.  This can be adapted for normal families of holomorphic maps.  The
  Koebe distortion estimates still have to be proved.
* The compact case needs more than the genus equality alone.  The new Serre assembly gives
  `finrank HoloOneForm = genus`.  For compact simply connected `X`, one still needs the
  step from simple connectivity to `g = 0`: either prove that every holomorphic 1-form on
  simply connected `X` has a global holomorphic primitive (hence is zero because
  holomorphic functions on compact connected `X` are constant), or prove a bridge from
  `H¹(X, ℤ) = 0` to the analytic genus.  The first route can use the constant-on-compact
  theorem in `CechMontel.lean`; the topological/analytic genus bridge is not currently
  packaged in Reserve.  Once `g = 0`, Riemann–Roch on `D = P` gives `ell(P) = 2`, hence a
  nonconstant meromorphic function with a single simple pole and a degree-one map
  `X → ℙ¹`; the degree-one/biholomorphism step still needs its standard proof/port.
* The exhaustion theorem `exists_exhaustion_chartDisks` (non-compact connected Riemann
  surface as a nested union of relatively compact simply connected domains) is standard but
  not present in Mathlib/Reserve.  A constructive route is to take finite unions of
  overlapping coordinate disks from the atlas, filling compact complementary components so
  that each step remains simply connected; every boundary point then lies on the boundary
  circle of some disk, giving the exterior-disk barrier `Re(...)`.
* The statement “`∂Ω_n ≠ ∅` implies every `Ω_n` has a Green’s function (barrier at a
  boundary point)” is too quick for arbitrary exhaustions: irregular boundary points cannot
  be ignored.  The constructive disk-union exhaustion above is the intended fix; its
  barrier and regularity claims still need formal proof.
* The dichotomy `sup R_n < ∞` versus `R_n → ∞`, and the use of Koebe distortion/normal
  families to obtain a local uniform limit `X ≃ ℂ`, are significant analytic steps; the
  compactness side can be adapted from `CechMontel.lean`, while the Koebe estimates remain
  new.

**Status of `Uniformization.lean` (compact Part 1).**  `Uniformization.lean` now
proves the compact genus-zero layer without `sorry`/`admit`:

* `isLocallyConstant_mdifferentiable` and the local-primitive/Čech-gluing argument
  `holoOneForm_eq_zero_of_simplyConnected`: on a compact connected simply connected Riemann
  surface every holomorphic `1`-form on a chart-disk cover vanishes.  Local holomorphic
  primitives come from `DifferentiableOn.isExactOn_ball`, their differences on overlaps are
  locally constant by the cotangent transition law, and `LocallyConstantAddCocycle.exists_splitting`
  glues them to a global holomorphic function, which is constant on the compact connected
  space.
* `genus_eq_zero_of_simplyConnected`: combining the vanishing of holomorphic `1`-forms with
  the unconditional analytic Serre duality `finrank_holoOneForm_eq_genus` gives
  `genus ℂ (MeroField X) = 0`.
* `ell_mapDivisor_pointDivisor_eq_two` and
  `isAnalyticPoleOrder_one_of_genus_eq_zero`: Riemann–Roch in genus zero gives
  `ell (pointDivisor P) = 2` at every `P`, hence a global meromorphic function with a single
  simple pole at `P` and no other poles.

**Part 1 assembly completed (was the final gap).**  `RiemannSphere.lean` now endows
`OnePoint ℂ` with its standard two-chart complex-manifold structure (`finiteChart`,
`inftyChart`, `instChartedSpaceOnePointComplex`, `instIsManifoldOnePointComplex`, and
chart/`extChartAt` simplification lemmas).  In `Uniformization.lean`:

* `sphereMap P f : X → OnePoint ℂ` is the map induced by a meromorphic function `f` with a
  single simple pole at `P`;
* `mdifferentiableAt_sphereMap_of_ne` and `mdifferentiableAt_sphereMap_of_pole` prove
  holomorphy away from the pole and at the pole (using `f⁻¹` and the local chart at `∞`);
* `mfderiv_sphereMap_ne_zero_of_pole` proves the simple pole is unramified;
* `sphereMap_eq_infty_iff` gives the unique preimage `{P}` of `∞`;
* `mdifferentiable_sphereMap` gives global holomorphy, hence properness on compact `X`;
* `exists_homeomorph_onePoint` applies
  `DegreeOneHolo.biholomorph_of_isProperMap_of_unique_preimage` and concludes
  `∃ e : X ≃ₜ OnePoint ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm`.

Thus Part 1 of the Uniformization Theorem is complete; the non-compact
exhaustion/disk-plane classification and quotient uniformization remain later work as
described above.

## 2. Overall assessment

* The module decomposition was a reasonable **long-term roadmap** for an elementary
  proof without L²/Sobolev/distribution theory, and most of its analytic bricks have now
  landed (see §1 and `PLAN.md` §2).
* It is **not** a survey of already-available Mathlib infrastructure: the planar
  Poisson kernel/circle-average/harmonic API, basic covering-map/lifting API, and removable
  singularity/local-uniform-limit results were already present, but the rest was built
  here.
* What remains is now concentrated:
  * non-compact exhaustion, barriers, the disk/plane dichotomy (normal families adaptable
    from the existing `CechMontel`/Arzelà–Ascoli layer), and Koebe distortion (Part 2);
  * deck-transformation/quotient packaging and analytic uniformization of the universal
    cover.
* The route still avoids Sobolev spaces, distributions, and L² theory, but it does not
  avoid measure-theoretic circle averages or substantial complex analysis.

## 3. Suggested order after Serre/genus equality

The pre-Serre order and the compact Part 1 assembly have been carried out; the current
order is:

1. **Non-compact uniformization (Part 2):** exhaustion by relatively compact simply
   connected chart-disk domains, Green-function existence/barrier decay for the
   exhaustion, and the Montel/Koebe dichotomy `X ≅ 𝔻` or `X ≅ ℂ`.
2. **Quotient uniformization:** package the deck-transformation action of the universal
   cover (`UniversalCover.lean`) and the quotient Riemann-surface structure, giving the
   `ℂ/Λ` and `ℍ/Γ` classification for general compact surfaces.

The completed stages (`DiskPoisson`, `Subharmonic`, `Perron`, `GreenPotential`,
`LocallyConstantCech`, `GreenFunction`, `DegreeOneHolo`, and most of `UniversalCover`)
already provide the analytic and topological machinery these steps consume.

## 4. Exact Mathlib API notes from the survey

* `Real.circleAverage` — `Mathlib/MeasureTheory/Integral/CircleAverage.lean`.
* `poissonKernel` — root namespace in `Mathlib/Analysis/Complex/Poisson.lean` (not
  `Complex.poissonKernel`).
* `DiffContOnCl.circleAverage_poissonKernel_smul` —
  `Mathlib/Analysis/Complex/Poisson.lean:277`.
* `InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul` —
  `Mathlib/Analysis/Complex/Harmonic/Poisson.lean:92` (and `HarmonicContOnCl` variant at
  `:103`).
* `InnerProductSpace.HarmonicAt` / `HarmonicOnNhd` —
  `Mathlib/Analysis/InnerProductSpace/Harmonic/Basic.lean`.
* `UpperSemicontinuousOn` — `Mathlib/Topology/Semicontinuity/Defs.lean`.
* `Path.Homotopic.Quotient` — `Mathlib/Topology/Homotopy/Path.lean`.
* `Path.Homotopic.Quotient.cast`, `mk_cast`, `cast_cast`, `cast_rfl_rfl` — endpoint
  transport for path-homotopy classes, used in the second-countability proof.
* `pathComponentIn`, `JoinedIn.somePath`, `Dense.exists_mem_open` — the path-component and
  dense-vertex machinery used to round subdivision points.
* `IsCoveringMap`, `IsEvenlyCovered`, `IsCoveringMapOn` —
  `Mathlib/Topology/Covering/Basic.lean`.
* Covering path/homotopy lifting — `Mathlib/Topology/Homotopy/Lifting.lean`.
* `Complex.differentiableOn_update_limUnder_of_bddAbove` —
  `Mathlib/Analysis/Complex/RemovableSingularity.lean`.
* `TendstoLocallyUniformlyOn.differentiableOn` —
  `Mathlib/Analysis/Complex/LocallyUniformLimit.lean`.
* `DifferentiableOn.isExactOn_ball` —
  `Mathlib/Analysis/Complex/HasPrimitives.lean`.
* `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` —
  `Mathlib/Analysis/Complex/Liouville.lean`.
* `BoundedContinuousFunction.arzela_ascoli` — Mathlib Arzelà–Ascoli compactness;
  already used in `lean/FLTForHuman/RiemannSurface/CechMontel.lean` for scalar Montel
  compactness.

## 5. References in the tracked notes

* `PLAN.md` — current status index and next immediate goal.
* `UniformizationPart2.md` — detailed plan for Part 2 (non-compact uniformization) and the
  available assets/gaps.
* `SerreDuality.md` — completed Serre-duality route (retained as design record).
* `AnalyticGenusGap.md` — completed analytic-genus route (retained as design record).
* `Existing.md` — catalogue of existing Riemann-surface and Dolbeault material; see the
  Hodge and gap sections.
* `lean/FLTForHuman/RiemannSurface/Covering.lean` — universal-cover structure and deck
  transformation vocabulary; existence is proved in `UniversalCover.lean`.
* `lean/Reserve/RiemannSurface/RiemannExistence.md` — Riemann-existence and
  algebraic-to-analytic bridge status.
* `math/032-abel-jacobi-interface.md` — full Abel–Jacobi bridge and its Hodge-theoretic
  content.

## 6. Corrections carried into the implementation plan

1. **Green function sign/support.**  Use the positive Green function convention
   `G_Ω = - sSup (GreenFamily Ω p₀)` on relatively compact `Ω ⋐ X` with `p₀ ∈ Ω`, where
   `u ≤ 0`, `u(z) - log ‖z‖ ≤ C` near `p₀`, and `u` vanishes outside a compact subset of
   `Ω` (or has `limsup ≤ 0` at `∂Ω`).  This replaces the inconsistent original
   `u(z) + log ‖z‖` condition and the impossible “compact support in `X \ {p₀}`” wording.
2. **Exhaustion boundaries.**  Build the exhaustion explicitly from finite unions of
   overlapping coordinate disks and fill compact complementary components.  Boundary
   points then lie on disk boundary circles, where an explicit exterior-disk barrier can
   be used instead of assuming arbitrary boundary regularity.
3. **Normal families without a Mathlib Montel theorem.**  Use the Cauchy derivative
   estimate (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) to get equicontinuity,
   `BoundedContinuousFunction.arzela_ascoli` for sequential compactness, and
   `TendstoLocallyUniformlyOn.differentiableOn` to keep the limit holomorphic; the
   existing `CechMontel.lean`/`BddHolo.lean` scalar Montel layer is the model.
4. **Compact genus-zero case.**  Use the new genus theorem together with either a
   primitive-of-holomorphic-1-forms argument or a topological/analytic genus bridge to get
   `g = 0` for compact simply connected `X`; then Riemann–Roch at a point gives
   `ell(P) = 2`, hence a degree-one map to `ℙ¹` and the genus-zero classification.
5. **Exact API names.**  `poissonKernel` is root-namespace,
   `InnerProductSpace.HarmonicOnNhd` is the harmonic-on-inner-product-space API, and
   `Complex.differentiableOn_update_limUnder_of_bddAbove` is the removable-singularity
   theorem.
6. **Countability of path-homotopy fibres.**  Do not try to prove
   `Countable (Path.Homotopic.Quotient x₀ x)` by `Fin N` or dyadic subdivision alone.  Use a
   countable dense set to pick subdivision vertices inside the correct path components of
   chart-disk intersections, then compare via the existing `concatQFin_conj` telescoping
   lemma.  This is now implemented as `countable_pathHomotopicQuotient` in
   `UniversalCover.lean`, and `carrierSecondCountable` no longer assumes fibre countability.
7. **DiskPoisson reproduction and holomorphic lift.**  Use `HarmonicContOnCl.mk_ball` for the
   Poisson reproduction formula on an open disk with continuous boundary values, and use the
   complex Herglotz–Riesz integral for both harmonicity of the disk Poisson integral and the
   holomorphic lift `exists_holomorphic_re_eq_diskPoissonIntegral` (`DiskPoisson.lean`).

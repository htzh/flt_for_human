# Survey: Milnor-style uniformization and the six-module plan

This note records a survey of the proposed elementary proof of the Uniformization Theorem
for compact Riemann surfaces, following the spirit of Milnor's treatment and using
Perron/Green-function methods rather than L²/Sobolev/distribution theory.  The survey
ignores bibliographic ordering; it checks the mathematical content and Lean/Mathlib
support for the proposed module decomposition.

## 0. Context and scope

The immediate critical path is the final assembly of the analytic Serre-duality route in
`SerreDuality.md`, which will give the genus equality and the exact dimension of
`H⁰(X, Ω¹)`.  The post-Serre priority is to investigate:

1. existence and construction of the universal cover of a compact Riemann surface;
2. the general Uniformization Theorem (classification of simply connected Riemann surfaces
   as sphere, plane, or disk, and the quotient form for general surfaces).

The proposed six files are:

* `UniversalCover.lean`
* `DiskPoisson.lean`
* `Subharmonic.lean`
* `Perron.lean`
* `GreenFunction.lean`
* `Uniformization.lean`

All under `lean/Reserve/RiemannSurface/`.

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
  survey found.  The Reserve file `lean/Reserve/RiemannSurface/Covering.lean` defines a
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

### 1.5 GreenFunction.lean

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

## 2. Overall assessment

* The six-module decomposition is a reasonable **long-term roadmap** for a Milnor-style
  proof without L²/Sobolev/distribution theory.
* It is **not** a survey of already-available Mathlib infrastructure: only the planar
  Poisson kernel/circle-average/harmonic API, basic covering-map/lifting API, and removable
  singularity/local-uniform-limit results are already present.
* The main missing bricks are:
  * universal-cover construction and lifted Riemann-surface structure;
  * disk Dirichlet solver with boundary convergence and Harnack;
  * subharmonic functions and Poisson modification;
  * Perron’s theorem and comparison argument;
  * consistent Green-family/Green-function construction and the disk uniformizer proof;
  * exhaustion, barriers, compact genus-zero classification, normal families (adaptable
    from the existing `CechMontel`/Arzelà–Ascoli layer), and Koebe distortion.
* The route still avoids Sobolev spaces, distributions, and L² theory, but it does not
  avoid measure-theoretic circle averages or substantial complex analysis.

## 3. Suggested order after Serre/genus equality

The proposed order is mathematically sensible in the following sense:

1. `DiskPoisson.lean` and `Subharmonic.lean` are the most self-contained first targets and
   can be prototyped independently of the covering theory.  `DiskPoisson.lean` has the
   strongest existing Mathlib support (`Real.circleAverage`, `poissonKernel`,
   `HarmonicOnNhd`, `DiffContOnCl.circleAverage_poissonKernel_smul`).
2. `Perron.lean` and `GreenFunction.lean` then depend on the disk/Harnack/subharmonic
   layer and on `SimplyConnectedSpace`.
3. `UniversalCover.lean` and `Uniformization.lean` wire the topological cover, exhaustion,
   and classification into the final theorem.  `UniversalCover.lean` is independent of the
   planar analytic modules but has no Mathlib universal-cover existence construction; it
   should be surveyed/designed carefully before promising the final quotient theorem.

For a first prototype after the Serre assembly, `DiskPoisson.lean` is the lowest-risk
entry point because its Mathlib building blocks already exist.  `UniversalCover.lean` is
the more foundational topological module for the general uniformization statement and
should be planned alongside it, but it is not just chart-lifting bookkeeping: the existence
and topology of the path-homotopy quotient cover still have to be built.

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
  already used in `lean/Reserve/RiemannSurface/CechMontel.lean` for scalar Montel
  compactness.

## 5. References in the tracked notes

* `SerreDuality.md` — current Serre/genus-bound plan.
* `Existing.md` — catalogue of existing Riemann-surface and Dolbeault material; see the
  Hodge and gap sections.
* `lean/Reserve/RiemannSurface/Covering.lean` — universal-cover structure without existence.
* `lean/Reserve/RiemannSurface/RiemannExistence.md` — current Riemann-existence and
  uniformization status.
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

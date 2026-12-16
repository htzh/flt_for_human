# Riemann existence: foundation plan and design notes

This note records the plan and the conceptual constraints for proving Riemann
existence for an **arbitrary compact Riemann surface** `X`.  It is a design note,
not a completed proof.  The existing `Place ℂ F` development is useful as an
output model, but it is not the input: `Place ℂ F` already assumes
`IsFunctionField ℂ F`, which is part of what Riemann existence has to produce.

The intended output of the programme is a one-variable function field of
meromorphic functions on `X` and the analytic-to-algebraic bridge identifying
`X` with the corresponding place space `Place ℂ F`.  The first analytic
milestones are:

* enough meromorphic functions to be nonconstant;
* enough meromorphic functions to separate any two distinct points of `X`;
* the resulting function field, and the comparison with `Place ℂ F`.

Before that bridge can be stated, the analytic sheaves and the finiteness of
Čech `H¹` have to be built on an arbitrary `X`.

## 1. Current assets and their scope

The following layers already exist in `lean/Reserve/RiemannSurface/`:

* `Sheaves.lean`: `AbSheaf`, `FiniteCover`, finite-cover Čech cochains and
  `CechH0`/`CechH1`, the analytic sheaf `holomorphicSheaf : AbSheaf X`, and the
  unit sheaf `unitHolomorphicSheaf`.
* `SixTerm.lean`: the general finite-cover six-term exact sequence
  (`SheafHom`, `ShortExactOnCover`, `cechH0Map`, `cechH1Map`,
  `connectingHom`, `sixTermExactSeq`), together with the algebraic divisor
  sheaf `divisorSheaf` on `Place ℂ F` and the one-point sequence
  `0 → O_X(D) → O_X(D+P) → ℂ_P → 0`.
* `LineBundles.lean`: holomorphic line bundles on a fixed cover, `SectionSpace`,
  divisor bundle data on `Place ℂ F`, and the comparison map with
  `riemannRochSpace D`.
* `EulerCharacteristic.lean`: the Euler-characteristic step and the Čech
  dimension calculation for the divisor sequence, with finite-dimensionality of
  the relevant Čech `H¹` groups isolated as hypotheses.
* `Weierstrass.lean`: Weierstrass semigroups and gaps; the unconditional gap
  count uses existing Riemann–Roch machinery, while the Euler-step version
  retains the Čech `H¹` hypotheses.

Two distinctions are important throughout.

1. `Sheaves.holomorphicSheaf` is the analytic sheaf of holomorphic functions on
   open subsets of `X`.  The current `SixTerm.divisorSheaf D` is instead the
   **algebraic** model: locally constant `F`-valued functions on `Place ℂ F`
   with the pointwise divisor bound.  It is exactly what is needed for
   `riemannRochSpace D`, but it is not an analytic sheaf `O_X(D)` on an
   arbitrary compact Riemann surface `X`.
2. `LineBundles.SectionSpace` is the space of holomorphic sections of a line
   bundle on a **fixed finite cover**.  It is not yet an `AbSheaf X` of
   sections over all open sets.

The chart-disk cover and the analytic `O_X(D)` layer in this plan are aimed at
the second, generic-`X` side.

## 2. Tier 1: `ChartDiskCover`

The Kirov material catalogued in `Existing.md` contains `ChartDiskCover` and a
compactness construction of a finite chart-disk cover.  The planned port is a
small adaptation, not a wholesale import of `KirovDolbeault`.

### 2.1 Representation choices

* Use the project's `FiniteCover X`, whose index type is `Fin n`, rather than
  Kirov's abstract finite index type.  A `ChartDiskCover` should either extend
  `FiniteCover X` directly or carry `toFiniteCover : FiniteCover X` together
  with the chart data.  Downstream `SixTerm` code already expects `Fin n`.
* Do **not** store arbitrary chart maps `φ_i : U_i → ℂ` as independent data.
  Store the centers as points `center : Fin n → X`, and use the canonical chart
  `chartAt ℂ (center i)` (or `extChartAt 𝓘(ℂ) (center i)`) restricted to
  `U i`.  The complex center `c_i` is then the chart coordinate of
  `center i`.  This avoids proving compatibility between an extra `φ_i` and
  Mathlib's charted-space structure, and it reuses existing `Holo`/
  `extChartAt` lemmas.
* Use the project's model `𝓘(ℂ)`, not Kirov's sometimes-used `𝓘(ℝ, ℂ)`, and
  verify the relevant `extChartAt` lemmas against the current Mathlib.
* Include the condition that the closed outer coordinate ball lies inside the
  chart target.  Tier 1/2 themselves only need the open ball inside the chart,
  but the closed-ball condition is cheap and is needed by later cutoff or
  analytic arguments.

A convenient structure has fields along the following lines:

* `toFiniteCover : FiniteCover X`;
* `center : Fin n → X`;
* `outerRadius innerRadius : Fin n → ℝ` with
  `0 < innerRadius i < outerRadius i`;
* `outerDisk_eq : U i = chart-source ∩ chart⁻¹(ball (chart (center i))
  (outerRadius i))`;
* `innerDisk_eq` for the corresponding inner disk `V i`;
* `closedBall_outer_subset_target`;
* `inner_covers : ⨆ i, V i = ⊤`.

It should be explicit whether the `FiniteCover` used by `SixTerm` is the outer
cover `U_i` or the inner cover `V_i`.  The inner cover is the one that
survives shrinking and is the natural one to cover `X` in compactness
arguments; the outer disks provide room for analytic extension.  Recording both
covers explicitly avoids later confusion.

### 2.2 Existence

The construction is the standard compactness argument:

1. For each `x : X`, choose a coordinate ball around `x` whose closed ball lies
   in the chart target and which lies in a prescribed open neighborhood of `x`.
   Kirov's helper `exists_radius_disk_subset` is the right local shrinking
   lemma: given an open `V` with `x ∈ V`, it produces a radius such that the
   closed coordinate ball is in the chart target and the coordinate-disk
   preimage is contained in `V`.
2. Use the inner balls to form an open cover of the compact space `X`, extract
   a finite subcover, and index it by `Fin n` via `Finset.equivFin`.
3. Attach outer radii strictly larger than the inner radii, still with the
   closed outer ball in the chart target.

Only `T2Space`, `CompactSpace`, `ChartedSpace ℂ X`, and the manifold structure
are needed for this construction.  In particular, `ConnectedSpace` is not
needed for Tier 1 itself; it can be imposed only where the analytic or final
Riemann-existence arguments need it.  Tier 1 should not import
`KirovDolbeault` or `CellDissection`, and it should not include Leray or
simply-connectedness claims; those belong to a later analytic layer.

## 3. Tier 2: multi-point isolation and refinement

A bare `ChartDiskCover.isolating (S : Finset X)` cannot return only a
`ChartDiskCover`, because the result must remember which charts isolate which
points of `S`.  The API should expose at least:

* an injection `idx : S → ι`;
* `center (idx P) = P` for `P ∈ S`;
* pairwise disjointness of the isolated outer disks `U (idx P)` for distinct
  `P ∈ S`;
* avoidance: every other chart satisfies `P ∉ U i` for all `P ∈ S` (or the
  corresponding statement for the inner disks; the exact property should be
  stated once and reused);
* the inner disks still cover `X`.

Two variants are useful:

* `exists_isolating (S)` for a standalone isolating cover;
* `exists_isolatingWithin (𝒰₀) (S)` or a version with allowed open
  neighborhoods `W P ∋ P`.  The latter is required for two reasons.  First, the
  eventual Tier 3 cover-independence argument needs the isolating cover to
  refine a fixed cover `𝒰₀` (every new chart lies inside some chart of
  `𝒰₀`).  Second, an algebraic shortcut using a global local parameter `t_P`
  needs the isolated chart around `P` to lie inside the `goodOpen D P`-type
  neighborhood of `P`; the analytic chart-coordinate construction below only
  needs the chart itself to avoid the other support points, but a general
  `within` variant costs little and keeps both routes available.

The construction combines the following ingredients:

1. Choose pairwise disjoint open neighborhoods of the finite set `S` (T2 and
   finiteness; check the availability of a suitable Mathlib lemma, otherwise
   prove it by finite induction).
2. Inside each neighborhood, use the local shrinking lemma to choose a chart
   disk centered at the corresponding `P`, with outer and inner radii; shrink
   further if pairwise disjointness of outer disks is required.
3. The complement of the union of the inner disks at the points of `S` is
   closed in compact `X`, hence compact, and avoids `S`.  For each of its
   points choose a chart ball avoiding `S` and whose closed ball lies in the
   chart target; extract a finite subcover by inner disks.  If refinement of
   `𝒰₀` is required, choose each such chart ball inside a member of `𝒰₀`
   containing the point.
4. Verify the full inner cover and the avoidance/refinement properties.

A `Finset` stores distinct points.  For the immediate sequence
`0 → O_X → O_X(∑ P ∈ S, P) → ⊕_{P ∈ S} ℂ_P → 0` this is exactly right.  If
divisors with multiple poles at one point are needed later, use a `Finsupp` of
natural numbers or a multiplicities function, not a bare `Finset`.

Tier 1 + Tier 2 supply the geometric cover input.  They do **not** by
themselves define the analytic sheaves or prove the multi-point short exact
sequence; that is the next layer.

## 4. The analytic `O_X(D)` layer without a meromorphic-function sheaf

For an arbitrary compact Riemann surface `X`, introduce a point-supported
divisor type, for example `Divisor X := X →₀ ℤ`, with finite support.  The
support `supp D` is finite, hence closed in a T2 space, so
`U \ supp D` is open for every open `U ⊆ X`.

For an open `U`, define sections of `O_X(D)` as functions

* `f : U \ supp D → ℂ`;
* holomorphic on `U \ supp D` (using the existing manifold `MDifferentiable`
  API and, where convenient, `Holo`);
* for every `P ∈ U ∩ supp D`, in the canonical chart
  `ψ_P = extChartAt 𝓘(ℂ) P`, the function
  `z ↦ (z - ψ_P(P))^{D(P)} f(ψ_P⁻¹(z))` extends holomorphically across the
  center `ψ_P(P)`.

Equivalently, near `P`, `f` has a pole of order at most `D(P)` when `D(P) ≥ 0`,
and a zero of order at least `-D(P)` when `D(P) < 0`.  This is the usual
definition of `O_X(D)` with the sign convention `ord_P(f) ≥ -D(P)`.  The local
extension predicate should be stated on a neighborhood of the chart center in
`ℂ` contained in the chart image of `U`; independence of the chosen canonical
chart is not needed if the chart is fixed by the charted-space structure, but
the statement should be formulated so that it is local in `X`.

### 4.1 Why this avoids `MeroField`/germ quotients

No equivalence classes of meromorphic germs and no field of meromorphic
functions are needed before the short exact sequence.  A section is an actual
function on `U \ supp D` with a local holomorphic-extension condition at the
finite support.  For `D = 0`, the support is empty and the sections are simply
the holomorphic functions on `U`; hence `O_X(0)` is the existing
`holomorphicSheaf`.

The `AbSheaf` structure is assembled from:

* pointwise addition and complex scalar multiplication;
* restriction by restriction of functions;
* locality by equality of functions on the dense/nonempty open pieces (the
  finite support is removed only at finitely many points);
* gluing by the existing holomorphic gluing on the punctured opens, followed by
  extending the local chart product across each support point.  On overlaps
  the local extensions agree on a punctured neighborhood and hence at the
  center by continuity/identity of holomorphic functions.

This is deliberately much lighter than porting `MGerm`, `OmegaD`, and the
meromorphic-function quotient machinery.

### 4.2 The point short exact sequence

For a point `P` and a divisor `D`, the sequence on a cover adapted to the
support of `D + P` is

```text
0 → O_X(D) → O_X(D + P) → ℂ_P → 0.
```

On an open `U` containing `P`, the map `O_X(D + P) → ℂ_P` reads a section `f`
in the canonical chart at `P` and sends it to the value at `ψ_P(P)` of

```text
z ↦ (z - ψ_P(P))^{D(P)+1} f(ψ_P⁻¹(z)).
```

The denominator power `D(P)+1` is chosen so that this is holomorphic at the
center for sections of `O_X(D+P)`.  For `U` not containing `P`, the skyscraper
sheaf has zero sections and the map is zero.  The map is additive and
`ℂ`-linear.

The exactness proof on an arbitrary open `U` is local:

* injectivity of the inclusion is immediate;
* if `U` does not contain `P`, then `D` and `D+P` agree on `U` and the
  skyscraper target is zero;
* if `U` contains `P`, vanishing of the principal-part value means the
  holomorphic function
  `(z - ψ_P(P))^{D(P)+1} f(ψ_P⁻¹(z))` vanishes at the center, so dividing by
  one factor `z - ψ_P(P)` gives the holomorphic extension required for
  `O_X(D)`.  This elementary analytic division lemma (a holomorphic function
  on a disk vanishing at the center is divisible by `z - center`) should be
  isolated once and used for both the set-theoretic and module statements.

For `epi_cover`, use an isolated chart `U_P` from `exists_isolatingWithin`
around `P` whose closure/other support points are controlled.  The lift of
`c ∈ ℂ_P` is the section of `O_X(D+P)` represented in that chart by

```text
z ↦ c · (z - ψ_P(P))^{-(D(P)+1)}.
```

The factor `z - ψ_P(P)` has no other zeros in the chart of `P`; away from `P`
the lift is holomorphic with the required bound, and at `P` multiplying by
`(z - ψ_P(P))^{D(P)+1}` gives the constant `c`.  This is exactly the same
isolated-chart trick as the `principalCover` shortcut in `SixTerm.lean`, but
it uses the chart coordinate rather than a global `t_P` from a function field.

For a general point-supported `D`, the isolated chart should be chosen to
contain no other point of `supp D` besides `P` (or the sequence can be applied
with `D` supported away from `P` in the cases needed below).  For the
sum-of-points divisor used for Riemann existence, `D = ∑_{P ∈ S} P`, this is
automatic from the isolation properties.

### 4.3 Multi-point sequence and its immediate uses

Let `S : Finset X` and let `D_S : Divisor X` be the sum of the point divisors
at the points of `S`.  Define a finite-product (equivalently finite-direct-sum)
skyscraper sheaf

```text
ℂ_S : AbSheaf X,    sections U = ∏ P : S, (skyscraper at P over U).
```

The existing single-point skyscraper construction is independent of
`Place ℂ F` except for its current namespace and can be generalized or
duplicated for arbitrary `X`.  On an isolating cover for `S`, the sequence

```text
0 → O_X → O_X(D_S) → ⊕_{P ∈ S} ℂ_P → 0
```

has the same local exactness proof as the one-point sequence.  The `epi_cover`
argument is the reason isolation matters: each cover chart contains at most one
point of `S`, so at most one factor of the product target is nonzero there;
on the isolated chart for `P` the lift is the single-chart expression above,
and on all other charts avoiding `S` the target is the zero group.  Without
isolation, a chart containing several points of `S` would require a local
multi-point principal-part construction (a Mittag-Leffler step), which Tier 1
does not provide.

For the analytic `O_X(D)` sheaf, the multi-point sequence works for any
point-supported `D`; the only restriction in the applications below is that
the cover may need to isolate the support points of `D + ∑_{P∈S} P`.
The two divisors repeatedly used are:

* `D_S = ∑_{k=1}^{g+1} P_k` for producing a nonconstant meromorphic function;
* `D_S + Q` for separation and for further function-field construction.

## 5. Tier 3: finite-dimensional Čech `H¹` and cover independence

For Riemann existence on an arbitrary compact `X`, the multi-point exact
sequence alone is not enough: one must know that
`dim_ℂ Ȟ¹(𝒰_S, O_X)` is finite and bounded by a number `g` independent of the
isolating points.  This is the role of Tier 3.

Kirov's full Tier 3 compares Čech and Dolbeault cohomology.  For the present
plan we can avoid the Dolbeault half: a Forster §14.9-style Banach-space argument
on Čech cochains is enough for finite-dimensionality of `H¹`.

### 5.1 The Čech/Montel route

Fix a chart-disk cover `𝒰` with outer disks `U_i` and concentric inner disks
`V_i` (`V_i ⋐ U_i`) from the Tier 1 radii.  Introduce Banach spaces of bounded
holomorphic cochains on the outer and inner covers:

* `B⁰(𝒰)`, `B¹(𝒰)` on the outer disks and their intersections;
* `B⁰(𝒱)`, `B¹(𝒱)` on the inner disks and their intersections;

with sup norms.  Let `Z¹(𝒰)` and `Z¹(𝒱)` denote the bounded
holomorphic `1`-cocycles in `B¹(𝒰)` and `B¹(𝒱)`.  The planned argument is:

1. The restriction map
   `ρ : Z¹(𝒰) → Z¹(𝒱)` is compact by Montel's theorem on the concentric
   disks `V_i ⋐ U_i` (normal families of bounded holomorphic functions).
2. Using Leray acyclicity on the disks `U_i` (the disk cover is acyclic for
   holomorphic functions; no Dolbeault comparison is required here), the sum
   map
   `Φ : B⁰(𝒱) ⊕ Z¹(𝒰) → Z¹(𝒱)`, `(u, w) ↦ δ⁰ u + ρ w`,
   is surjective.
3. The map
   `Ψ : B⁰(𝒱) ⊕ Z¹(𝒰) → Z¹(𝒱)`, `(u, w) ↦ ρ w`,
   is compact because the first component is zero and `ρ` is compact.
4. Schwartz's lemma (a compact perturbation of a surjective continuous linear
   map between Banach spaces has finite-dimensional cokernel) applied to
   `Φ` and `Ψ` shows that
   `coker(Φ - Ψ)` is finite-dimensional.  Since
   `(Φ - Ψ)(u, w) = δ⁰ u`, this cokernel is
   `Z¹(𝒱) / δ⁰ B⁰(𝒱)`, which is the Čech `H¹` on the inner cover.
   Hence `Ȟ¹(𝒱, O_X)` is finite-dimensional.

The precise Banach-space model and the comparison between bounded
holomorphic cochains and all holomorphic Čech cochains need to be checked
during formalization.  In particular, one must make sure the sup norms and the
boundedness conditions are the correct ones for Forster's argument, and that
the quotient `Z¹(𝒱)/δ⁰ B⁰(𝒱)` is the same as the `CechH1` quotient used in
`Sheaves.lean`.  These are isolated lemmas, not a reason to port Dolbeault
theory.

The needed analytic ingredients are therefore:

* existence and basic properties of the Banach spaces of bounded holomorphic
  functions on planar disks and intersections;
* Montel's compactness theorem in this form;
* the disk-acyclicity/Leray statement for `O_X` on chart disks;
* Schwartz's finite-cokernel lemma for compact perturbations of surjections;
* the comparison of bounded cocycles with the explicit finite-cover Čech
  groups.

Some of these are available in Mathlib or in the Kirov vendor material
catalogued in `Existing.md`; the port should take only the minimal lemmas
needed for the above chain.

### 5.2 Cover independence: isolating refinements

The cover `𝒰_S` from `exists_isolatingWithin` depends on the finite set
`S = {P_1, …, P_{g+1}}`.  Therefore the finite-dimensionality statement for a
single fixed cover is not enough; one needs

```text
dim_ℂ Ȟ¹(𝒰_S, O_X) = dim_ℂ Ȟ¹(𝒰₀, O_X)
```

for an isolating refinement `𝒰_S` of a fixed chart-disk cover `𝒰₀`.

The plan is:

1. Fix a chart-disk cover `𝒰₀` and define
   `g := dim_ℂ Ȟ¹(𝒰₀, O_X)`, finite by §5.1.
2. For any finite `S`, construct `𝒰_S` with `exists_isolatingWithin` so that
   every chart of `𝒰_S` lies inside a chart of `𝒰₀` and the points of `S` are
   isolated.  (This is the refinement variant of Tier 2; the local shrinking
   lemma inside the members of `𝒰₀` gives it.)
3. Prove invariance of `Ȟ¹(·, O_X)` under this refinement.  Two possible
   formalizations are:
   * a direct Čech refinement map
     `Ȟ¹(𝒰₀, O_X) → Ȟ¹(𝒰_S, O_X)` together with a homotopy inverse, using a
     common refinement and the standard partition-of-unity/acyclicity
     argument;
   * Leray's theorem in the relevant finite-cover form: every intersection of
     chart disks is Stein/acyclic for `O_X`, so the Čech cohomology of a
     chart-disk cover computes sheaf cohomology and is independent of the
     cover.
   At present `Sheaves.lean` has no refinement map and no cover-independence
   theorem; this is a genuine missing layer and should be assigned explicitly
   in a `CechRefinement`/`CoverIndependence` module rather than hidden inside
   the Riemann-existence proof.

### 5.3 From finite-dimensionality to meromorphic functions

Once `g` is defined and cover-independent, take `S` of cardinality `g+1`.
The multi-point short exact sequence on `𝒰_S`, together with the standard
identification of degree-zero groups with global sections, gives

```text
0 → H⁰(X, O_X) → H⁰(X, O_X(D_S)) → H⁰(X, ⊕_{P∈S} ℂ_P)
  → H¹(X, O_X) → H¹(X, O_X(D_S)) → ...
```

The middle target `H⁰(X, ⊕_{P∈S} ℂ_P)` has complex dimension `g+1`, while
`H¹(X, O_X)` has dimension `g`.  Hence the connecting map from the
`(g+1)`-dimensional principal-parts space to `H¹(X, O_X)` has a nonzero
kernel.  By exactness, that kernel is the image of
`H⁰(X, O_X(D_S))`; therefore there is a global section `f` of `O_X(D_S)`
with a nonzero principal part at at least one `P ∈ S`.  Such an `f` is a
nonconstant meromorphic function on `X`.

This is the analytic heart of Riemann existence: with `g+1` prescribed
points, one cannot avoid a linear relation in `H¹(O_X)`, and the relation
produces a nonconstant meromorphic function.  The same sequence with
`D_S + Q` is intended to supply the extra freedom needed to separate points
and to construct the function field; the exact linear-algebra formulation for
separation should be written in `RiemannExistence.lean` once the sheaf and
finiteness layers are in place.

The exact statement of `H⁰(X, O_X) ≅ ℂ` also needs to be established for a
compact connected Riemann surface (the maximum-modulus principle), or supplied
as an explicit analytic prerequisite if it is deferred.  It is used implicitly
when reading the exact sequence above.

## 6. What Tier 1/Tier 2 do and do not give

Tier 1 + Tier 2 are pure cover geometry:

* they give a finite chart-disk cover with inner/outer radii;
* they give isolating covers and refinements for arbitrary finite point sets;
* they make the `epi_cover` step of the analytic principal-part sequences
  immediate on isolated charts.

They do **not** give:

* the analytic sheaf `O_X(D)` and its `AbSheaf` axioms;
* the local analytic division lemma used in exactness of the principal-part
  sequence;
* the multi-point skyscraper sheaf and the generalized inclusion/principal-part
  maps;
* finite-dimensionality of `H¹`;
* cover independence under refinement;
* `H⁰(O_X) = ℂ`, compact Riemann-surface maximum principle, or the final
  function-field/`Place ℂ F` comparison.

In particular, the phrase "this immediately gives the analytic
`ShortExactOnCover`" should be read as "this gives the cover geometry needed
for the analytic short exact sequence"; the analytic sheaf, the exactness
proofs, and the multi-point maps are the next layer.

## 7. Suggested module and work order

A minimal sequence of modules, keeping each layer independent:

1. `ChartDiskCover.lean`
   * Tier 1 structure and existence;
   * local shrinking lemma adapted from Kirov;
   * Tier 2 `exists_isolating` and `exists_isolatingWithin`/refinement;
   * no `KirovDolbeault`, no Dolbeault, no Leray claims.
2. `AnalyticOD.lean` (name provisional)
   * generic point-supported `Divisor X` for arbitrary `X`;
   * analytic `O_X(D)` sheaf built from `holomorphicSheaf`/local chart
     extension;
   * generalized single-point and finite-product skyscraper sheaves;
   * inclusion and principal-part maps, `ShortExactOnCover` for
     `O_X(D) → O_X(D+P)` and for the multi-point sequence;
   * the local analytic division lemma.
3. `CechMontel.lean` (name provisional)
   * Banach spaces of bounded holomorphic cochains;
   * Montel compactness and restriction compactness;
   * disk acyclicity/Leray input;
   * Schwartz finite-cokernel lemma;
   * `finiteDimensional_cechH1` for a fixed chart-disk cover.
4. `CechRefinement.lean` / `CoverIndependence.lean`
   * explicit refinement map or Leray theorem;
   * `dim_ℂ Ȟ¹(𝒰_S, O_X) = g` for isolating refinements of a fixed cover.
5. `RiemannExistence.lean`
   * target statements for nonconstant meromorphic functions, separation, and
     the final function field/`Place ℂ F` bridge;
   * assemble the short exact sequence with the fixed `g`;
   * eventually discharge the finite-dimensionality and genus-identification
     hypotheses left in `EulerCharacteristic.lean`/`Weierstrass.lean`.

The present plan deliberately separates the analytic input (`Tier 3`) from the
cover and sheaf layers.  Building `ChartDiskCover.lean` and the analytic
`O_X(D)` sequence first does not require proving Tier 3, but the final
axiom-free Riemann-existence theorem does require the uniform `H¹` bound and
the cover-independence theorem.

## 8. Open conceptual points to settle before formalization

* Exact definition of the local holomorphic-extension predicate for `O_X(D)`
  in Lean (via chart readings, `AnalyticAt`, or `MDifferentiableAt`), and the
  precise analytic division lemma needed for exactness.
* Whether to use the outer or inner cover as `ShortExactOnCover`'s cover, and
  the exact fields of `ChartDiskCover` (two covers vs one cover plus
  shrinkable radii).
* The API for isolating covers: `exists_isolating` versus a bundled
  `IsolatingChartDiskCover`, and the exact refinement property needed later.
* The Banach-space model in Tier 3: bounded holomorphic cochains versus all
  holomorphic cochains, and how the quotient identifies with the existing
  `CechH1`.
* The shortest route to cover independence: explicit Čech refinement
  homotopy versus a finite-cover Leray theorem for `O_X` on chart disks.
* The analytic proof of `H⁰(X, O_X) = ℂ` on a compact connected Riemann
  surface, and its placement relative to the sheaf layer.
* The exact final statement of Riemann existence: existence of enough
  meromorphic functions, field generation, and the comparison/isomorphism with
  `Place ℂ F`, including whether the `Place ℂ F` side should be developed on a
  separately defined function field `F` or reused from the existing algebraic
  library.

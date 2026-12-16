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

**Chosen convention (design decision).**  The `toFiniteCover : FiniteCover X`
of a `ChartDiskCover` is the **inner** cover `V_i ≔ chartDisk (center i)
(innerRadius i)`.  The outer disks `U_i` are stored separately for analytic
extension.  This matters for Tier 3: since `V_i ⋐ U_i`, a holomorphic function
on `U_i` (or `U_i ∩ U_j`) restricts automatically to a bounded holomorphic
function on `V_i` (or `V_i ∩ V_j`) by compactness of the closure of the inner
disk inside the outer one.  That makes the Banach-space comparison in
`CechMontel.lean` essentially trivial.  The outer/inner role must be kept
consistent in `ShortExactOnCover` and in any code that uses the cover index.

A convenient structure has fields along the following lines:

* `toFiniteCover : FiniteCover X` (the inner cover `V_i`);
* `center : Fin n → X`;
* `outerRadius innerRadius : Fin n → ℝ` with
  `0 < innerRadius i < outerRadius i`;
* `innerDisk_eq : toFiniteCover.U i = chart-source ∩ chart⁻¹(ball
  (chart (center i)) (innerRadius i))`;
* `outerDisk_eq` for the outer disk `U i` with `outerRadius i`;
* `closedBall_outer_subset_target`;
* `inner_covers` (already the cover condition of `toFiniteCover`, or recorded
  explicitly if the structure is later refactored).

Note for implementation: the current first-pass `ChartDiskCover.lean` stores
the outer cover as `toFiniteCover` and keeps `innerDisk` separately; the
design decision above means that when wiring the analytic/Banach layers either
use `innerDisk` everywhere as the working cover or expose an
`innerFiniteCover`/swap the fields.  The mathematical convention is that the
working `FiniteCover` is the inner one.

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

**Required public interface for the transport bridge.**  `AnalyticOD.lean`
should expose a public local order function

```text
analyticOrd f P : ℤ
```

giving the vanishing/pole order of `f` at `P` in the canonical extended chart
`extChartAt 𝓘(ℂ) P` (negative at poles, positive at zeros).  The section
condition of `O_X(D)` should be stated directly in the uniform bound form

```text
f = 0 ∨ ∀ P ∈ U, -D P ≤ analyticOrd f P
```

(if the section carrier is functions on `U \ supp D`, define `analyticOrd`
using the chart reading on a punctured neighborhood/meromorphic order so that
the formula still makes sense at support points).  Then, once
`RiemannExistence.lean` proves that `analyticOrd` agrees with `Place.ord` on
`Place ℂ (MeroField X)`, the comparison between the analytic divisor sheaf and
`SixTerm.divisorSheaf D` reduces to `rfl`/`simp` rewriting rather than a
separate analytic-order dictionary.  The corresponding order lemmas
(additivity, negation, zero, scalar multiplication where needed) should be
public and simp-friendly.

### 4.1 Why this avoids `MeroField`/germ quotients

No equivalence classes of meromorphic germs and no field of meromorphic
functions are needed before the short exact sequence.  A section is an actual
function on `U \ supp D` with a local holomorphic-extension condition at the
finite support.  For `D = 0`, the support is empty and the sections are simply
the holomorphic functions on `U`; hence `O_X(0)` is the existing
`holomorphicSheaf`.

For formalization, state the local extension predicate with Mathlib's
`AnalyticAt ℂ` on planar disks, in the chart coordinates of `ψ_P`.  This keeps
the condition in the well-developed one-variable complex-analysis API rather
than in a new manifold-level meromorphic-function API.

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
  `O_X(D)`.  State this using Mathlib's `AnalyticAt ℂ` and the existing planar
  division/removable-singularity lemmas (`AnalyticAt.div_sub_of_eq_zero` and
  the removable-singularity theorem such as
  `Complex.analyticAt_of_differentiable_on_punctured_nhds_of_bounded`; verify
  the exact names against the current Mathlib).  In planar coordinates this is
  a few lines, and the same lemma serves both the set-theoretic and module
  statements.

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
`V_i` (`V_i ⋐ U_i`) from the Tier 1 radii.  Per §2.1 the working
`toFiniteCover` is the inner cover; the outer disks are the extension domains.
Because `V_i ⋐ U_i`, restrictions from outer to inner disk intersections are
automatically bounded by compactness, which is the main simplification in the
Banach comparison below.  Introduce Banach spaces of bounded holomorphic
cochains on the outer and inner covers:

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

### 5.2 Cover independence: Leray for a single chart-disk cover

**Chosen route (design decision).**  Use Leray's theorem for a single
chart-disk cover rather than constructing general Čech refinement homotopy
inverses.  Every non-empty finite intersection of inner disks is contained in
the chart source of any one of its member disks (since inner disks are
contained in their outer disks, which are contained in the chart source).
Hence such an intersection is, in that chart, an open subset of `ℂ`—a planar
open set—and is acyclic for `O_X`.  Equivalently, one may use
Dolbeault/`∂̄`-acyclicity on chart intersections via Kirov's existing disk
solver if that is the shortest formal route; the point is that only the local
disk/intersection acyclicity is needed, not the full Čech–Dolbeault comparison.

Consequently, `Ȟ¹(𝒱, O_X) ≅ H¹(X, O_X)` holds for every `ChartDiskCover 𝒱`,
and in particular

```text
dim_ℂ Ȟ¹(𝒰_S, O_X) = dim_ℂ Ȟ¹(𝒰₀, O_X)
```

immediately for every pair of chart-disk covers, including the isolating cover
`𝒰_S` and a fixed `𝒰₀`.  Under this decision the refinement property of
`exists_isolatingWithin` is no longer needed for cover independence, though it
remains useful for controlling isolated disks and for any later analytic
extension argument.

Implementation-wise, `Sheaves.lean` currently has only the finite-cover Čech
groups, not sheaf cohomology or a Leray comparison theorem.  The missing
declaration is a Leray theorem for chart-disk covers (or a direct proof that
two chart-disk covers have the same finite-dimensional `Ȟ¹` via acyclicity of
the finite intersections).  The right-hand side `H¹(X, O_X)` also needs to be
instantiated in our project (for example by defining it as the common value
of the Leray-computed Čech groups, or by porting the relevant sheaf-cohomology
comparison).  This is a small, explicit module (`CechRefinement.lean` /
`CoverIndependence.lean`), not a reason to port the full Dolbeault comparison.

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

**Design decision for `H⁰(X, O_X) ≅ ℂ`.**  Prove this directly from Mathlib's
maximum-modulus principle, in the form
`Complex.norm_eq_on_closedBall_of_isMaxOn` (verify the exact current name and
hypotheses).  On a compact connected `X`, `|f|` attains its global maximum at
some `x₀ ∈ X`.  In a chart disk around `x₀`, the chart reading of `f` is
holomorphic and attains a maximum at the center; the maximum-modulus principle
makes it locally constant.  The set where `f` is locally constant (or where
it agrees with its value at `x₀`) is open and closed, so by
`ConnectedSpace X` it is all of `X`; hence `f` is globally constant.

### 5.4 Reusing the `Place ℂ F` algebraic theory

**Design decision (design decision for the final bridge).**  Do not rebuild
the algebraic function-field theory.  Once the meromorphic functions on `X`
have been organized into the field `MeroField X` and the field structure is in
place, instantiate `IsFunctionField ℂ (MeroField X)` directly on it and prove
the comparison/homeomorphism

```text
X ≃ₜ Place ℂ (MeroField X).
```

This automatically transports all existing algebraic Riemann–Roch and
Jacobian theorems for `Place ℂ F` to `X`.  The analytic work is therefore:

* produce enough meromorphic functions (nonconstant and separating points);
* construct the field `MeroField X`;
* establish the place comparison `X ≃ₜ Place ℂ (MeroField X)`.

The existing `Place ℂ F` development remains the algebraic output side; it is
not used as an assumption about the input surface `X`.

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
   * Leray theorem for chart-disk covers (using planar acyclicity of finite
     inner-disk intersections; optionally the minimal Kirov disk solver);
   * `dim_ℂ Ȟ¹(𝒰_S, O_X) = dim_ℂ Ȟ¹(𝒰₀, O_X) = g` for chart-disk covers,
     including isolating ones.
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

## 8. Resolved design decisions and remaining details

The five biggest design choices in the earlier draft are now settled as
follows.

1. **Outer vs. inner cover.**  Use the inner cover `V_i` as
   `toFiniteCover : FiniteCover X`.  Since `V_i ⋐ U_i`, restriction of a
   holomorphic function from an outer disk (or an outer intersection) to the
   corresponding inner disk (or intersection) is automatically bounded by
   compactness of the closed inner disk in the outer one.  This is what makes
   the Banach-space comparison in `CechMontel.lean` straightforward.  The
   outer disks remain stored for analytic extension and for the local
   shrinking arguments.
2. **Local holomorphic extension and division.**  State both using Mathlib's
   `AnalyticAt ℂ` on planar chart disks.  Use the existing planar lemmas
   `AnalyticAt.div_sub_of_eq_zero` and the removable-singularity lemma (for
   example `Complex.analyticAt_of_differentiable_on_punctured_nhds_of_bounded`)
   to divide a holomorphic function on a disk by `z - c` when it vanishes at
   `c`.  This is a few lines in chart coordinates and avoids a new
   meromorphic-germ API.
3. **Shortest route to cover independence.**  Use Leray's theorem for a single
   chart-disk cover.  Non-empty finite intersections of inner disks are
   contained in a chart source (hence are planar open subsets) and are acyclic
   for `O_X`; this may be proved directly or via Kirov's disk `∂̄` solver.  Then
   `Ȟ¹(𝒱, O_X) ≅ H¹(X, O_X)` for every `ChartDiskCover 𝒱`, so
   `dim_ℂ Ȟ¹(𝒰_S, O_X) = dim_ℂ Ȟ¹(𝒰₀, O_X)` follows immediately for the
   fixed cover and the isolating cover.  No general Čech refinement homotopy
   inverse is needed.
4. **`H⁰(X, O_X) ≅ ℂ`.**  Prove it directly from Mathlib's maximum-modulus
   principle (`Complex.norm_eq_on_closedBall_of_isMaxOn`): on compact connected
   `X`, `|f|` attains a global maximum; in a chart disk the chart reading is
   locally constant by the maximum-modulus principle, and by `ConnectedSpace`
   the set where `f` equals its value at a maximum point is clopen, hence
   all of `X`.
5. **Reusing `Place ℂ F`.**  Do not rebuild algebraic function-field theory.
   Build the field `MeroField X` from the constructed meromorphic functions,
   instantiate `IsFunctionField ℂ (MeroField X)`, and prove
   `X ≃ₜ Place ℂ (MeroField X)`.  This transports the existing `Place ℂ F`
   Riemann–Roch and Jacobian results to `X`.

Remaining implementation details (not unresolved conceptual choices):

* The exact formal definition of `analyticOrd` and the local
  holomorphic-extension predicate in `O_X(D)` (chart reading + `AnalyticAt ℂ`),
  the uniform bound statement `f = 0 ∨ ∀ P ∈ U, -D P ≤ analyticOrd f P`, and
  the precise Mathlib names for the planar division/removable-singularity
  lemmas in the current version.
* The exact API by which `O_X(D)` and `ShortExactOnCover` use the inner cover
  as `toFiniteCover` while the outer disks remain available for extension.
* The Lean instantiation of the Leray statement and of the target
  `H¹(X, O_X)` (for example as the common value of the chart-disk Čech groups),
  plus the choice between proving disk-intersection acyclicity directly and
  using the minimal Kirov disk solver.
* The bounded-holomorphic-cochain Banach-space model and the comparison of its
  quotient with the existing `CechH1` type.
* The exact final statement of `MeroField X`, its field structure,
  `IsFunctionField ℂ (MeroField X)`, and the homeomorphism/biholomorphism
  `X ≃ₜ Place ℂ (MeroField X)`.
* The `H⁰` maximum-principle proof in the exact manifold/charted-space API of
  the current project.

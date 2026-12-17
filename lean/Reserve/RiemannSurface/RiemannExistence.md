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

## 5. Tier 3: bounded Čech `H¹` and the cover bound

For Riemann existence on an arbitrary compact `X`, the multi-point exact
sequence alone is not enough: one needs a finite-dimensional bound on the
relevant Čech `H¹` that does not grow with the isolating cover.  The first
draft of this section proposed two heavy layers that can both be eliminated:

* a comparison between the ordinary finite-cover `CechH1` and a bounded
  sup-norm Čech model (Forster §12.4);
* abstract sheaf cohomology `H¹(X, O_X)` and a general Leray theorem for all
  finite intersections (Forster §14.6 and the sheaf-cohomology comparison).

The revised plan avoids both.  It uses **bounded Čech cohomology** as the
finite-dimensional control object, and only a common-refinement upper bound
between two chart-disk covers.  No abstract sheaf cohomology is needed.

A precise point about the six-term sequence: `SixTerm.lean` and `AnalyticOD.lean`
use the ordinary finite-cover `CechH1` of the analytic sheaf.  We do not prove
that this ordinary `CechH1` equals bounded Čech cohomology.  Instead, bounded
cohomology supplies a finite-dimensional subspace of the ordinary `CechH1`
which contains the image of the principal-parts connecting map; that is all
the dimension argument needs.  Specifically, let

```text
j_𝒰 : Ȟ¹_bdd(𝒰, O_X) → Ȟ¹(𝒰, O_X)
```

be the natural map induced by the inclusion of bounded cocycles into all
holomorphic cocycles (bounded coboundaries are ordinary coboundaries).  We only
need an upper bound on `dim (range j_𝒰)`, not injectivity or surjectivity of
`j_𝒰`.

### 5.1 Bounded cohomology on a chart-disk cover

Work with one `ChartDiskCover 𝒰`: outer disks `U_i`, inner disks
`V_i ⋐ U_i` (the working `innerFiniteCover`), and optionally a third
concentric radius `W_i ⋐ V_i ⋐ U_i` when a shrinking step is convenient.
Because `V_i ⋐ U_i`, every holomorphic function on `U_i` (or `U_i ∩ U_j`)
restricts automatically to a bounded holomorphic function on `V_i` (or
`V_i ∩ V_j`) by compactness of the closure of the inner disk.  Thus the
outer-to-inner restriction of cochains is already bounded; one does not need
to prove that every unbounded cocycle is bounded up to a coboundary.

Define bounded holomorphic Čech cochains and cocycles on the inner (or
concentric) cover: `B⁰_bdd`, `B¹_bdd`, `Z¹_bdd`, and

```text
Ȟ¹_bdd(𝒰, O_X) := Z¹_bdd / δ⁰ B⁰_bdd.
```

The abstract Banach-space/Montel/Schwartz machinery already built in
`CechMontel.lean` (`BddHol`, `Coboundaries`, `finiteDimensional_supH1`,
`finiteDimensional_h1_of_leray_compact`) can be reused.  The concrete remaining
task is to instantiate the bounded complex from `ChartDiskCover` and prove its
`leray` field using only single-disk/planar vanishing of `O_X` (the disk
`U_i` is biholomorphic to a planar disk, so the induced cover on `U_i` is
acyclic).  The Forster §12.4 comparison `CechH1 (holomorphicSheaf) 𝒰 ≃ₗ[ℂ]
cob.supH1` is no longer needed and is dropped from the critical path.

The proof of finite-dimensionality of `Ȟ¹_bdd(𝒰, O_X)` is the
Forster §14.9 Čech/Montel argument:

1. The restriction map `ρ : Z¹_bdd(𝒰) → Z¹_bdd(𝒱)` between outer/inner
   bounded cocycles is compact by Montel's theorem on the concentric disks
   `V_i ⋐ U_i`.
2. Using single-disk acyclicity (planar disk vanishing, or the minimal Kirov
   disk `∂̄` solver if that is shorter), the sum map
   `Φ : B⁰_bdd(𝒱) ⊕ Z¹_bdd(𝒰) → Z¹_bdd(𝒱)`, `(u, w) ↦ δ⁰ u + ρ w`,
   is surjective.
3. `Ψ : B⁰_bdd(𝒱) ⊕ Z¹_bdd(𝒰) → Z¹_bdd(𝒱)`, `(u, w) ↦ ρ w`, is compact.
4. Schwartz's lemma on `Φ` and `Ψ` makes
   `coker(Φ - Ψ) = Z¹_bdd(𝒱)/δ⁰ B⁰_bdd(𝒱)` finite-dimensional.

Thus `Ȟ¹_bdd(𝒰, O_X)` is finite-dimensional for every chart-disk cover `𝒰`.
The needed analytic ingredients are now only: bounded holomorphic Banach
spaces, Montel compactness, single-disk planar vanishing of `H¹(O)`, and the
Schwartz finite-cokernel lemma.  The bounded-model details (sup norms and the
identification of the concrete quotient with the abstract `Coboundaries`
quotient) still need to be checked in Lean, but there is no bounded-versus-
unbounded comparison layer.  The current concrete API is in `CechBound.lean`
(`H1Bdd`, `BddLeraySurj`, `rhoBddOuter_compact`, `refineH1Bdd`,
`planar_cousin_on_innerDisk`).

### 5.2 Unified bounded refinement-extension lemma

Both remaining analytic obligations — `BddLeraySurj 𝒟` and surjectivity of
`refineH1Bdd` for an isolating refinement — are the same theorem.  State one
**unified bounded refinement-extension lemma**:

> Let `W = {W_α}` be a finite open cover refining a chart-disk cover
> `U = {U_i}` via `τ : α ↦ i` with `W_α ⊆ V_{τ(α)}`, where
> `V = {V_i}` is a concentric inner shrinking of `U` (`V_i ⋐ U_i`), with
> `closure W_α` compact and contained in `V_{τ(α)}` (as holds for inner
> disks of our chart-disk covers and their isolating refinements).  Then for
> every bounded cocycle `z ∈ Z¹_bdd(W)` there exist a bounded `0`-cochain
> `u ∈ B⁰_bdd(W)` and a bounded cocycle `w ∈ Z¹_bdd(V)` such that
>
> ```text
> z = δ⁰ u + τ* w.
> ```

The proof is the Forster cocycle argument powered by the already-proved
`PlanarCousin.planar_cousin_split` / `planar_cousin_on_innerDisk`:

1. On each disk `U_i`, restrict `z` to the induced cover
   `{W_α ∩ U_i}` and apply the planar single-disk splitting (on a slightly
   shrunk disk `U'_i` with `V_i ⋐ U'_i ⋐ U_i`) to obtain holomorphic
   `b_{i,α}` on `W_α ∩ U'_i` with `b_{i,β} - b_{i,α} = z_{αβ}` on
   `W_α ∩ W_β ∩ U'_i`.
2. On `U'_i ∩ U'_j`, define `w_{ij}` locally on
   `W_α ∩ U'_i ∩ U'_j` by `b_{j,α} - b_{i,α}`.  The cocycle identity for
   `z` makes these agree on `W_α ∩ W_β`, so holomorphic sheaf gluing gives a
   holomorphic function `w_{ij}` on `U'_i ∩ U'_j`; the same identities give
   the cocycle equation for `w`.
3. Since `closure(V_i ∩ V_j) ⊆ U'_i ∩ U'_j` is compact, `w_{ij}` is
   automatically bounded on `V_i ∩ V_j`; hence `w ∈ Z¹_bdd(V)` without any
   norm estimates inside the planar solver.
4. Set `u_α := -b_{τ(α),α}` on `W_α`.  On `W_α ∩ W_β` one has
   `δ⁰u + τ*w = z`.  Boundedness of `u_α` on `W_α` is genuine and must be
   proved explicitly.  The boundary argument uses the relative compactness of
   `W_α`:
   * `K_α := closure W_α` is compact and contained in the outer disk of `W`;
   * since `{W_β}` covers `X`, every `x ∈ K_α` lies in some `W_{β(x)}`;
   * choose an open neighborhood `N_x ∋ x` with `closure N_x ⊆ W_{β(x)}`
     (regularity/T2 plus local compactness);
   * by compactness of `K_α`, finitely many `N_{x_1}, …, N_{x_m}` cover
     `K_α`, hence `W_α`;
   * on `W_α ∩ N_{x_k}`, the identity `u_α = z_{α,β(x_k)} + u_{β(x_k)}`
     gives a uniform bound: `z_{α,β(x_k)}` is bounded because `z` is a
     bounded cocycle, and `u_{β(x_k)} = -b_{τ(β(x_k)), β(x_k)}` is
     holomorphic on `W_{β(x_k)}`, hence bounded on the compact
     `closure N_{x_k} ⊆ W_{β(x_k)}`;
   * taking the maximum over the finitely many `k` bounds `u_α` on all of
     `W_α`.

   (When the planar splitting can be applied on an outer enlargement of `W`
   where the cocycle is already available, one can instead arrange for
   `b_{τ(α),α}` to be holomorphic on a neighborhood of `closure W_α`, making
   boundedness immediate by compactness.  The boundary argument above is the
   version that does not require extending `z` to any larger cover and is the
   one to formalize first.)

**Application to `BddLeraySurj` (three concentric levels).**  The current
`BddLeraySurj` expects the output cocycle to be bounded on the **outer** disks
of `𝒟`, so the unified lemma needs an outer step above `𝒟`'s outer disks:
* Level 1 (innermost): `W_i = innerDisk i` (radius `r_i`);
* Level 2 (middle): `V_i = outerDisk i` (radius `R_i`);
* Level 3 (enlarged outer): `U_i = chartDisk (center i) R'_i` with
  `R_i < R'_i` and `closedBall (chart (center i)) R'_i ⊆ chart target`,
  constructed via `exists_outerRadius_closedBall_subset_target`.

Apply the planar splitting on disks `U''_i` with
`V_i ⋐ U''_i ⋐ U_i`; this produces a holomorphic cocycle `w_{ij}` on
`U''_i ∩ U''_j`.  Since `closure(V_i ∩ V_j) ⊆ U''_i ∩ U''_j` is compact,
restricting `w_{ij}` to `V_i ∩ V_j` automatically lands in `Z¹_bddOuter 𝒟`.
Then the unified lemma gives exactly `BddLeraySurj 𝒟`: every bounded inner
cocycle is a bounded inner coboundary plus the restriction of a bounded outer
cocycle.

**Application to isolating refinement.**  Fix a base `ChartDiskCover 𝒰₀`.
For an isolating refinement `𝒰_S` from `exists_isolatingWithin` (with every
inner disk of `𝒰_S` inside an inner disk of `𝒰₀`), take `W` = inner cover of
`𝒰_S`, `V` = inner cover of `𝒰₀`, and `U` = outer cover of `𝒰₀`.  The
lemma shows that every bounded cocycle `z` on `𝒰_S` satisfies
`[z] = refineH1Bdd([w])`, so the bounded refinement map is surjective and
hence

```text
finrank_ℂ Ȟ¹_bdd(𝒰_S, O_X) ≤ finrank_ℂ Ȱ¹_bdd(𝒰₀, O_X) = g.
```

Only this **upper-bound/surjectivity** direction is used.  We do not need (and
should not assert without suitable acyclicity hypotheses) that an arbitrary
refinement pullback is injective; for our argument the inequality is enough.
No abstract sheaf cohomology `H¹(X, O_X)` and no Leray theorem for arbitrary
finite intersections are needed.  The only analytic input is the planar
single-disk splitting (`PlanarCousin`), not the Bott–Tu/Dolbeault global solve.

### 5.3 From the bounded rank bound to meromorphic functions

Let `S` have cardinality `g+1`, and use the multi-point short exact sequence
on `𝒰_S` (with inner cover).  To apply rank-nullity, use the `ℂ`-linear
six-term exact sequence: the additive exactness from `SixTerm.lean` must be
paired with the `ℂ`-module structures on the analytic sheaf groups and the
linear versions of `cechH0Map`, `cechH1Map`, and `connectingHom` (the generic
linear-sheaf pattern in `EulerCharacteristic.lean` can be reused).  We obtain

```text
0 → H⁰(O_X) → H⁰(O_X(D_S)) → ⊕_{P∈S} ℂ_P → Ȟ¹(O_X)
  → Ȟ¹(O_X(D_S)) → ...
```

where the `Ȟ¹` groups are the ordinary finite-cover `CechH1` of
`AnalyticOD.lean`.  The middle principal-parts group has dimension `g+1`.
Let `K_S := range(j_{𝒰_S})` be the image of bounded cohomology in the
ordinary `CechH1(O_X)`; by the previous subsections,

```text
dim K_S ≤ finrank Ȟ¹_bdd(𝒰_S) ≤ g.
```

The connecting cocycle of a principal-part vector `(c_P)_{P∈S}` is bounded:
on the isolated chart `V_P` it is represented by the single-chart section
`c_P · (z - ψ_P(P))^{-1}` (or the corresponding `D(P)+1` power in the general
sequence), and on an overlap `V_P ∩ V_j` with `j ≠ P`, the point `P` is not in
the closure of `V_j` because `V_j ⋐ U_j` and the outer chart `U_j` avoids all
isolated points.  Hence `(z - ψ_P(P))^{-1}` is bounded on every such overlap;
all overlaps not involving `P` give zero.  Therefore the connecting map

```text
δ_S : ⊕_{P∈S} ℂ_P → Ȟ¹(O_X)
```

lands inside `K_S`.  Its image has dimension at most `g`, while its domain has
dimension `g+1`; hence `δ_S` has a nonzero kernel.  By exactness, every
nonzero kernel element is the image of a section `f ∈ H⁰(O_X(D_S))` whose
principal-part vector is nonzero.  Such an `f` is a nonconstant meromorphic
function on `X`.

This argument never computes the full dimension of the ordinary `CechH1`, and
never compares bounded and unbounded Čech cohomology: the bounded model merely
furnishes the finite-dimensional subspace `K_S` containing the connecting
image.  The same sequence with `D_S + Q` is intended to supply point
separation along the same rank-bound pattern; the exact linear-algebra
formulation for separation is to be written in `RiemannExistence.lean`.

The `H⁰(X, O_X) ≅ ℂ` result (proved in `CechMontel.lean` by maximum modulus)
is not needed for the above kernel-dimension count, but it is useful for the
later field/`Place ℂ F` bridge; see §5.4 and §8.4.

**Implementation of the rank argument.**  The unified lemma is implemented as
`CoverBound.unified_bdd_refinement_extension`.  The natural map
`jBdd : H1Bdd 𝒟 → CechH1 (holomorphicSheaf) 𝒟.innerFiniteCover` is proved to be a
bijection (`CechBound.jBdd_bijective`), and the two mocked theorems are removed:
`analyticGenus X` is defined as `finrank ℂ (H1Bdd (fixedChartDiskCover X))`, while
`finiteDimensional_cechH1_concrete` is proved from the bijection.  In Main theorem 1
the isolating cover is chosen as a `BddRefinement` of the fixed cover via
`exists_bddRefinement_isolatingWithin`, so the refinement upper bound gives
`finrank CechH1(O_X) ≤ analyticGenus X`; the `g+1` point rank argument then produces
the nonzero kernel element.  This uses the bounded-Čech/unified-lemma API only;
no codomain restriction to `K_S` is needed once `jBdd` is known to be bijective.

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

**Implementation status (`MeroField.lean`).**  The field `MeroField X` is now
constructed as total meromorphic functions `MeroFun X` modulo equality of germs
at every point (`meroSetoid`); pointwise operations turn it into a `Field` and a
`ℂ`-algebra (`constRingHom`).  `orderAt : X → MeroField X → WithTop ℤ` is the
analytic order and has the multiplicative/additive/inverse laws and the
dictionary with sections of `O_X(D)` (`orderAt_sectionClass_of_not_mem_support`,
`orderAt_sectionClass_nonneg_of_ne`,
`orderAt_lt_zero_of_principalPartValueAt_ne_zero`).  Analytic continuation
gives `evalAtPoint`.  Using the analytic dimension bound
(`Manifold.exists_ne_zero_and_sum_mul_eventuallyEq_zero_of_degree_lt_card`)
to prove that any `m+1` elements are linearly dependent over `ℂ(x)`, the field
is proved to satisfy `AlgebraicCurve.IsFunctionField ℂ (MeroField X)`
(`MeroField.isFunctionField`).  The point-to-place map `toPlace : X →
Place ℂ (MeroField X)` is constructed from the valuation subring of functions of
nonnegative order at `P`; it is proved injective, surjective and hence bijective
(`toPlace_bijective`), and its order-sign dictionary is
`placeAt_mem_iff` / `placeAt_ord_neg_iff`.  The full comparison is completed in
`MeroFieldBridge.lean` (see §9): the analytic and place orders are identified, the
evaluation dictionaries are proved, and `toPlaceHomeomorph` is the comparison
homeomorphism `X ≃ₜ Place ℂ (MeroField X)`, with chart compatibility
`toPlace_chart_analyticAt`.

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
3. `CechMontel.lean` (already has the abstract Schwartz/Montel/BddHol
   results) plus the concrete bounded-complex instantiation:
   * instantiate the bounded holomorphic Čech cochains/cocycles from a
     `ChartDiskCover` (three concentric radii if useful);
   * prove the concrete `leray` field by single-disk planar vanishing;
   * prove finite-dimensionality of `Ȟ¹_bdd(𝒰, O_X)` for a fixed cover;
   * do NOT prove `CechH1 ≃ cob.supH1` or abstract sheaf cohomology.
4. `CechBound.lean` / `CoverBound.lean`
   * refinement pullback on bounded cohomology;
   * local single-disk vanishing ⇒ the upper bound
     `finrank Ȟ¹_bdd(𝒰_S, O_X) ≤ g` for `exists_isolatingWithin`
     refinements of a fixed `𝒰₀` (surjectivity/upper-bound direction only).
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
3. **Shortest route to cover independence.**  Avoid abstract sheaf
   cohomology `H¹(X, O_X)`, full Leray for arbitrary intersections, and any
   comparison between bounded and unbounded Čech cohomology.  Use bounded
   Čech cohomology `Ȟ¹_bdd` directly: fix a base chart-disk cover `𝒰₀` with
   `g := finrank ℂ Ȟ¹_bdd(𝒰₀, O_X) < ∞`; for an isolating refinement
   `𝒰_S` (via `exists_isolatingWithin`) prove the single-disk local vanishing
   on each disk of `𝒰₀`, which gives the refinement upper bound
   `finrank ℂ Ȟ¹_bdd(𝒰_S, O_X) ≤ g` (surjectivity/upper-bound direction only;
   no general injectivity of refinement pullbacks is asserted).  The ordinary
   `CechH1` is used only as the ambient codomain of the six-term sequence; its
   finite-dimensional subspace `K_S = range(Ȟ¹_bdd(𝒰_S) → Ȟ¹(𝒰_S))` contains
   the connecting image because the isolated-chart connecting cocycles are
   bounded, and `dim K_S ≤ g` suffices for the rank argument.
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

Implementation details (resolved or remaining):

* **Resolved.**  The formal definition of `analyticOrd` and the local
  holomorphic-extension predicate in `O_X(D)` are in `AnalyticOD.lean`; the
  planar division/removable-singularity lemmas are instantiated there.
* **Resolved.**  The API by which `O_X(D)` and `ShortExactOnCover` use the
  inner cover as `toFiniteCover` while the outer disks remain available for
  extension is in `AnalyticOD.lean`.
* **Resolved.**  The unified bounded refinement-extension lemma is
  `CoverBound.unified_bdd_refinement_extension`; the finite-cover boundary
  argument for boundedness of `u` is
  `CoverBound.bounded_of_bounded_differences`; the three-level application to
  `BddLeraySurj` is `CechBound.bddLeraySurj_of_chartDiskCover`.
* **Resolved differently.**  Instead of bounding isolated-chart connecting
  cocycles directly, the development proves that
  `jBdd : H1Bdd 𝒟 → CechH1(holomorphicSheaf) 𝒟.innerFiniteCover` is a
  bijection (`CechBound.jBdd_bijective`).  This identifies the finite-dimensional
  bounded model with the ordinary Čech `H¹` on every chart-disk cover and
  removes the need for a separate connecting-cocycle boundedness lemma.  The
  older templates `connectingClassOfLift_eq_jBdd_of_bounded_rep` and
  `class_mem_range_jBdd_of_bounded_cocycle` remain available.
* **Resolved.**  The mock-based dimension argument is replaced by
  `analyticGenus X := finrank (H1Bdd (fixedChartDiskCover X))`; Main theorem 1
  uses an isolating `BddRefinement` of the fixed cover and the refinement upper
  bound `CechBound.finrank_H1Bdd_le_of_refinement`.
* **Resolved.**  The complex-linear version of the six-term sequence for the
  analytic sheaves is in `EulerCharacteristic.lean` and is used in
  `RiemannExistence.lean`.
* **Resolved.**  The maximum-principle proof of `H⁰(X, O_X) ≅ ℂ` is in
  `CechMontel.lean`.
* **Resolved in `MeroField.lean`.**  The field `MeroField X`, its `ℂ`-algebra
  structure, the analytic order and evaluation API, and
  `IsFunctionField ℂ (MeroField X)` are constructed and proved without `sorry`.
  The point-to-place map `toPlace : X → Place ℂ (MeroField X)` is proved
  bijective with the order-sign dictionary.
* **Resolved in `MeroFieldBridge.lean`.**  The comparison homeomorphism
  `toPlaceHomeomorph : X ≃ₜ Place ℂ (MeroField X)` and the chart compatibility
  `toPlace_chart_analyticAt` (analytic with nonzero derivative in the canonical charts)
  are proved.  The key inputs are the exact order dictionary
  `orderAtInt_eq_placeAt_ord` / `orderAt_eq_placeAt_ord`, the evaluation dictionary
  `placeAt_evalAt_eq_evalAtPoint`, and the theorem `ramificationIndex_eq_one`: the
  analytic order differs from the place order by a positive integer ramification
  index, and the analytic dimension lower bound for `O_X(kP)` together with the
  algebraic Riemann–Roch bound `ell(nP) ≤ n+1` force that index to be one at every
  point.

## 9. Implementation status of `RiemannExistence.lean`

All previously mocked analytic inputs are now discharged, and
`lean/Reserve/RiemannSurface/RiemannExistence.lean` contains no `sorry`, `admit`,
new axiom, `opaque`, `unsafe`, `implemented_by`, or `native_decide`.  The main
theorems depend only on the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

`RiemannExistence.lean` now contains:

* complex-linear structures on the analytic sections `ODSection D U`, on the generic
  skyscraper sheaves, and linearity of the divisor inclusions and principal-part maps;
* the complex-linear comparison `O_X(0) ≃ O_X` (hence linear equivalences on Čech `H⁰`
  and `H¹`), plus `H⁰(O_X) ≅ ℂ`, `dim H⁰(ℂ_S) = |S|`, finite-dimensionality of `H⁰(O_X(D))`,
  and propagation of finite-dimensional `H¹` along one-point sequences;
* the genus definition `analyticGenus X := finrank ℂ (H1Bdd (fixedChartDiskCover X))`
  using bounded Čech cohomology, and the proved theorem
  `finiteDimensional_cechH1_concrete` for every chart-disk cover;
* the upper bound `finrank_cechH1_ODZero_le_genus` for any chart-disk cover refining
  the fixed cover;
* **Main theorem 1** (`exists_nonzero_principal_part_section` and
  `exists_nonconstant_meromorphic_function`): for `|S| = g + 1` points there is a section
  of `O_X(D_S)` with nonzero principal part at some `P ∈ S`; its total function is
  nonconstant.  The isolating cover for `S` is built as an isolating refinement of the
  fixed chart-disk cover, and the proof uses the `g + 1` point six-term dimension count
  together with the refinement upper bound;
* **Main theorem 2** (`exists_meromorphic_function_pole_at`,
  `exists_separating_meromorphic_function`): for every `P` there is `n > 0` and a section
  of `O_X(nP)` with a nonzero principal part at `P` (a meromorphic function whose only
  possible pole is `P`); for `P ≠ Q` such a function is holomorphic at `Q`, giving point
  separation.  The proof iterates the one-point sequence and the Euler step `g' + 1`
  times on a cover isolating `P` (where `g'` is the finite dimension of `H¹` for that
  cover, so no cover-independence statement is required).

### Analytic input now proved in `CoverBound.lean` and `CechBound.lean`

The unified bounded refinement–extension lemma is implemented in `CoverBound.lean`:

* `CoverBound.unified_bdd_refinement_extension`: for a finite open cover `W` refining
  the middle level of a three-level chart-disk cover via `τ`, with
  `closure W_α ⊆ midDisk (τ α)`, every bounded cocycle `z` on `W` splits as
  `z = δ⁰u + τ*w` with `u` bounded on `W` and `w` bounded on the middle level.  The
  proof uses `PlanarCousin.planar_cousin_split` on each outer chart disk, glues the
  resulting cocycle with `holo_glue`, and proves boundedness of `u` by the finite-cover
  boundary argument `CoverBound.bounded_of_bounded_differences`;
* `CoverBound.unified_holo_refinement_extension`: the unbounded-input version, which
  produces a *bounded* middle-level cocycle for every holomorphic cocycle on `W` and is
  used to prove surjectivity of the bounded-to-ordinary comparison `jBdd`.

`CechBound.lean` now proves:

* `bddLeraySurj_of_chartDiskCover`: bounded Leray surjectivity for every chart-disk
  cover (three concentric levels via `exists_outerRadius_closedBall_subset_target`);
* `finiteDimensional_H1Bdd_chartDisk`: finite-dimensionality of `H1Bdd` for every
  chart-disk cover;
* `surjective_refineH1Bdd` and `finrank_H1Bdd_le_of_refinement`: surjectivity and the
  dimension upper bound for every `BddRefinement` of chart-disk covers;
* `jBdd_surjective` and `jBdd_injective` (hence `jBdd_bijective`): the natural map
  from bounded to ordinary holomorphic Čech `H¹` on a chart-disk cover is an
  isomorphism; injectivity uses the boundary argument on an ordinary primitive whose
  differences are bounded;
* `finiteDimensional_cechH1_holomorphic` and
  `finrank_cechH1_eq_finrank_H1Bdd`.

The older API (`BddCochain0/1/2`, `Z1Bdd`, `H1Bdd`, `BddLeraySurj`,
`rhoBddOuter_compact`, `jBdd`, `class_mem_range_jBdd_of_bounded_cocycle`,
`connectingClassOfLift_eq_jBdd_of_bounded_rep`, `planar_cousin_on_innerDisk`,
`BddRefinement`, `refineH1Bdd`, `exists_bddRefinement_isolatingWithin`) remains in
`CechBound.lean` and is used by the new proofs.

`BddHolo.lean` supplies the intrinsic bounded-holomorphic-on-manifold layer:

* chart reading is an isometric linear equivalence `chartIsometry` with norm lemmas
  `norm_toPlanar_le`, `le_norm_toPlanar`, `norm_toPlanar`, `norm_ofPlanar`;
* `BddHolo.completeSpace` proves completeness for any open set inside a chart source;
* `BddHolo.restrictCLM_isCompactOperator` proves Montel compactness of restriction for a
  relatively compact open inclusion `closure V ⊆ U` inside a chart source (via the planar
  compact operator `BddHol.isCompactOperator_restrictOpenCLM_of_compact`).

### Remaining work

No analytic-topological gap remains in the §5.4 comparison.  The remaining work for
this bridge was completed in `lean/Reserve/RiemannSurface/MeroFieldBridge.lean`:

* the exact order dictionary `orderAtInt_eq_placeAt_ord` and
  `orderAt_eq_placeAt_ord` (analytic order equals place order), obtained from the
  proportional comparison `orderAtInt_eq_ramificationIndex_mul_ord`;
* the proof `ramificationIndex_eq_one` that every local ramification index is one,
  using the analytic lower bound `finrank_ODSection_nsmul_pointDivisor_ge`, the
  injection `sectionClassLinearMap` into the algebraic Riemann–Roch space, and the
  Riemann–Roch upper bound `finrank_ODSection_ramification_mul_le`;
* the evaluation dictionary `placeAt_evalAt_eq_evalAtPoint`, identifying place
  evaluation with analytic evaluation for regular functions, and the analytic reading
  lemma `exists_open_evalAtPoint_eq_analytic`;
* continuity of the inverse comparison map `continuous_toPlaceEquiv_symm` and hence
  the homeomorphism `toPlaceHomeomorph : X ≃ₜ Place ℂ (MeroField X)` (with
  `continuous_toPlace` and `toPlaceEquiv`);
* the chart compatibility theorem `toPlace_chart_analyticAt`, showing that the
  comparison is analytic with nonzero derivative in the canonical charts (so it is a
  biholomorphism as well as a homeomorphism).

All main declarations in `MeroFieldBridge.lean` are axiom-clean; the only axioms used
are the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

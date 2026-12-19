# Closing the analytic genus upper bound without full Cartan B

> **Status: closed (historical design record).**  The gap described here was closed by
> the analytic Serre-duality assembly in `lean/FLTForHuman/RiemannSurface/`
> (`AnalyticSerreDuality.lean`, together with `HoloOneForm.lean`,
> `CechDolbeaultLocal.lean`, `PlanarDbarBounded.lean`, and `PlanarWeyl.lean`).  The
> resulting theorems `analyticGenus_le_genus`, `analyticGenus_eq_genus`,
> `analytic_riemannRoch_analyticGenus`, `analyticWeierstrassGaps_card_eq_analyticGenus`,
> and `finrank_holoOneForm_eq_genus` are unconditional.  The conditional forms in
> `AnalyticRR.lean` remain but are discharged by `analyticGenus_eq_genus`.  The steps below
> are retained as the design/history of the route; no remaining obligation is tracked
> here.  For the current next goal see `PLAN.md` §3 and `Uniformization.md`.

This note records a route for discharging the fixed-cover upper bound in
the analytic-to-algebraic transport of `RiemannExistence.md` §10:

```text
finrank ℂ (CechH1 (analyticODSheaf 0) (fixedChartDiskCover X).innerFiniteCover)
  ≤ AlgebraicCurve.genus ℂ (MeroField X)
```

The goal of this note was to avoid porting the full Dolbeault/Cartan-B or
Serre-duality machinery here.  The work is split into three items: the
principal-parts rank computation, refinement injectivity/cover independence,
and principal-part surjectivity.  The first two are implemented in
`AnalyticGenusSupport.lean`.  The third was deferred to the analytic
Serre-duality (vanishing) theorem rather than proved separately by
Runge/`∂̄`-with-pole; that Serre-duality route is now complete and supplies the
missing bound.

## 1. The missing statement in context

`AnalyticRR.lean` proves the reverse inequality

```text
algebraicGenus_le_analyticGenus :
  AlgebraicCurve.genus ℂ (MeroField X) ≤ analyticGenus X
```

and identifies `analyticGenus X` with the dimension of the fixed-cover Čech `H¹` of
`analyticODSheaf 0`:

```text
analyticGenus_eq_finrank_cechH1_ODZero.
```

The exact remaining hypothesis is isolated in

```text
analyticGenus_eq_genus_of_finrank_le :
  finrank ℂ (CechH1 (analyticODSheaf 0)
    (fixedChartDiskCover X).innerFiniteCover) ≤
      AlgebraicCurve.genus ℂ (MeroField X) →
  analyticGenus X = AlgebraicCurve.genus ℂ (MeroField X)
```

and in `analyticGenus_eq_genus_of_le`.  The conditional forms
`analytic_riemannRoch_analyticGenus` and
`analyticWeierstrassGaps_card_eq_analyticGenus` depend only on this missing
bound.  No `sorry` or unproved global assumption is used elsewhere.

## 2. Principal-parts map and its rank

### 2.1 Functions with prescribed high pole order

Choose one base point `p_0` in a chart disk `U_1` with local coordinate
`z : U_1 ≃ Δ`, `z(p_0) = 0` (one base point per connected component; here `X`
is connected).  Algebraic Riemann–Roch on `MeroField X` gives, for every
`k > 2 * g_alg` (indeed whenever `k > 2 * g_alg - 2`),

```text
ell (k • pointDivisor (placeAt p_0))
  - ell ((k - 1) • pointDivisor (placeAt p_0)) = 1.
```

Translating through `mapDivisor` and the order dictionary yields a nonzero
meromorphic function `f_k ∈ MeroField X` that is holomorphic on `X \ {p_0}` and
has a pole of exact order `k` at `p_0` (with leading term `z^{-k}` in the chart
`z`).  These functions are the algebraic input to the Runge/`∂̄`-with-pole
approximation step below.  They can be used either as a sequence of test
functions or to build the finite principal-parts cocycle at one point of
increasing pole order.

### 2.2 Principal-parts map

Let `𝒱 = {V_1, …, V_m}` be a finite chart-disk cover (in practice, an isolating
refinement of the fixed cover for a finite set of points).  Choose distinct points
`p_1, …, p_N` in a chart disk with local coordinate `z` centered at a base point,
so that the functions `1 / (z - z(p_k))` are holomorphic on every relevant pairwise
overlap (for example because each `p_k` lies in a chart whose outer disk avoids the
other charts, as provided by `exists_isolating`).  Define the principal-parts map

```text
δ : ℂ^N → CechH1 (analyticODSheaf 0) 𝒱
```

by sending `(a_1, …, a_N)` to the Čech 1-cocycle supported on the distinguished
chart, with overlap component `Σ_k a_k / (z - z(p_k))`.

For `D = Σ_k pointDivisor p_k`, the localized one-point/multi-point short exact
sequence gives

```text
0 → H⁰(O_X) → H⁰(O_X(D)) → ℂ^N → H¹(O_X) → …
```

with `δ` as the connecting map.  Using
`odSectionLinearEquivRiemannRochSpace` and the transported algebraic
Riemann–Roch formula `riemannRoch_mapDivisor`, for `N > 2 * g_alg` one obtains

```text
dim ker δ = ell(mapDivisor D) - ell(0) = (N + 1 - g_alg) - 1 = N - g_alg,
```

and hence, by rank-nullity,

```text
rank δ = g_alg.
```

Equivalently, `odSectionLinearEquivRiemannRochSpace` identifies the liftable
principal-parts vectors `ker δ` with `riemannRochSpace (mapDivisor D) / ℂ`, and
algebraic Riemann–Roch computes their dimension.  Thus `rank δ = g_alg` is already
a consequence of the existing transport module.  The existing theorem
`algebraicGenus_le_analyticGenus` is the corresponding lower bound, obtained by
combining this rank computation on an isolating refinement with the refinement
upper bound `finrank_cechH1_ODZero_le_genus`.

## 3. What still has to be shown

To conclude the reverse inequality it is enough to prove one of the following
equivalent statements for a cover whose `H¹` dimension is known to agree with
`analyticGenus X`.

1. **Surjectivity of `δ`.**  Every class in `CechH1 (analyticODSheaf 0) 𝒱` is
   represented by a principal-part cocycle `Σ_k a_k / (z - z(p_k))`.  Together
   with `rank δ = g_alg` this gives
   `finrank ℂ (CechH1 (analyticODSheaf 0) 𝒱) = g_alg`.
2. **Vanishing for a large positive divisor.**  For an isolating cover around a
   point `P`, the Euler step and `finrank_ODSection_eq_ell_mapDivisor` reduce the
   upper bound to `CechH1 (analyticODSheaf (n • pointDivisor P)) 𝒱 = 0` for some
   (equivalently all sufficiently large) `n`; algebraically this is the statement
   `ell(K - nP) = 0`.  This is the Čech form of Serre vanishing/duality.
3. **Cover independence.**  If the refinement pullback
   `CechH1 (analyticODSheaf 0) (fixed cover) → CechH1 (analyticODSheaf 0) 𝒱` is
   injective for an isolating refinement (Forster 12.4, using only the sheaf
   gluing axioms), then its already-proved surjectivity on chart-disk covers
   upgrades to an isomorphism, and the rank computation on `𝒱` gives the fixed
   cover dimension as well.

### Analytic routes for surjectivity of `δ`

* **Smooth trivialization + `∂̄`-solver with a pole.**  Use a smooth partition of
  unity subordinate to the cover to write a holomorphic cocycle
  `c_{ij} = ψ_j - ψ_i` with smooth `ψ_i`.  The forms `∂̄ψ_i` glue to a global
  smooth `(0,1)`-form `η` because `∂̄ c_{ij} = 0`.  Solve `∂̄ u = η` on the
  complement of the chosen base point (with the prescribed pole/Runge behavior at
  that point) using the planar `∂̄`-solver already ported in `PlanarDbar*`.  Then
  `ψ_i - u` is holomorphic away from the pole, and the pole part is the desired
  rational principal-part cocycle.  This route isolates the noncompact
  Runge/approximation input precisely.
* **Schwartz compact-operator alternative.**  Let `B¹(𝒰) ⊆ Z¹(𝒰)` be the
  coboundaries of a larger outer cover `𝒰` (with `V_i ⋐ U_i`).  The restriction
  map `r : Z¹(𝒰) → Z¹(𝒱)` is compact by Montel/Cauchy estimates on the relatively
  compact disks `V_i ⋐ U_i`; the map

  ```text
  Φ : Z¹(𝒰) ⊕ C⁰(𝒱) → Z¹(𝒱),    (c, b) ↦ r(c) + δ⁰ b
  ```

  is surjective, so Schwartz's lemma yields finite-dimensionality of
  `H¹(𝒱, O_X)` and surjectivity of the outer-to-inner restriction map.  In the
  current development this compactness and surjectivity are already formalized:
  `CechBound.rhoBddOuter_compact`, `bddLeraySurj_of_chartDiskCover`,
  `surjective_refineH1Bdd`, and `jBdd_bijective` supply the bounded/ordinary
  chart-disk version.  This Schwartz step alone gives finiteness and refinement
  surjectivity; it does **not** by itself identify every class with a
  principal-part cocycle at finitely many points.  The remaining analytic content
  for (1) is the principal-part surjectivity (Runge/`∂̄`-with-pole) step above.

### Details of the reduction and cover bookkeeping

The rank computation in §2 is meaningful on a chart-disk cover on which the
localized divisor sequence for `D = Σ_k pointDivisor p_k` is short exact.  The
existing isolating-cover construction (`exists_isolating`) provides such a cover
with the required avoidance of the other outer charts.  For the fixed cover one
needs one of the cover-comparison bridges listed in §3:

* If Forster 12.4 refinement injectivity is formalized, then for an isolating
  refinement `𝒱` of the fixed cover the ordinary Čech pullback is injective; the
  existing bounded/ordinary refinement surjectivity (`surjective_refineH1Bdd`
  together with `jBdd_bijective`) makes it an isomorphism.  Hence
  `finrank CechH1(fixed) = finrank CechH1(𝒱)`, and surjectivity of `δ` on `𝒱`
  gives the desired upper bound.
* Alternatively, one may work on a single isolating refinement from the start and
  prove directly that its `H¹` dimension is at most `analyticGenus X` (the
  existing `finrank_cechH1_ODZero_le_genus` gives the inequality in the reverse
  direction, so equality would follow once the refinement-injectivity/cover
  independence step is supplied).
* The smooth trivialization/`∂̄` route does not require a separate choice of
  `N` points if one works with the one-point divisor `k • pointDivisor p_0`:
  the principal-parts space is then the finite-dimensional jet space at `p_0`,
  and `f_k` supplies the algebraic high-order directions.  The distinct-point
  formulation in §2 is the version used in the suggested Step 4 and is
  combinatorially cleaner for the Čech cocycle supported on one chart.

In every case, the missing analytic input is the same: a principal-part
approximation (Runge/`∂̄` with a controlled pole) statement on `X` minus a finite
set, or equivalently surjectivity of `δ`.

The principal-parts rank computation and the cover-independence step are
implemented in `AnalyticGenusSupport.lean`; this note keeps the analytic
surjectivity/vanishing input deferred.  These two steps are useful and cheap,
but they do not by themselves prove the upper bound: the rank computation gives
`rank δ = g_alg` (hence only the already-proved lower bound), and cover
independence only transfers the unknown dimension between covers.

Once Serre duality is available in the form
`finrank CechH1(analyticODSheaf D) = ell (K - mapDivisor D)` (or just the
vanishing `CechH1(analyticODSheaf D) = 0` for `deg D > 2 * g_alg - 2`), the
principal-part surjectivity needed here follows automatically from exactness
and the rank computation, so no separate Runge/`∂̄`-with-pole theorem is
planned.  The planned analytic Serre-duality route (holomorphic 1-forms, the
planar Weyl lemma, and the injection `(Ȟ¹(O_X))^* ↪ H⁰(X, Ω¹_X)`) is recorded in
`SerreDuality.md`.

## 4. Implementation order and final status

All steps are now implemented; this section is retained as the completion record.

Steps 1 and 2 are in `AnalyticGenusSupport.lean`; step 3 was carried out by the
Serre-duality route described in `SerreDuality.md` and implemented in the ported
`FLTForHuman/RiemannSurface/` modules.

1. **Principal-parts rank (step 1, implemented).**  The principal-parts map `δ`
   for a finite set of isolated points, and the rank computation
   `finrank (range δ) = g_alg` for `2 * g_alg < |S|`, are proved in
   `AnalyticGenusSupport.lean`
   (`finrank_range_multiPointConnectingHom_eq_genus`,
   `finrank_range_multiPointConnectingHomOfIsolating_eq_genus`, and
   `exists_isolatingRefinement_principalParts_rank_eq_genus`).  The proof uses
   the localized six-term sequence, `odSectionLinearEquivRiemannRochSpace`,
   `riemannRoch_mapDivisor`, and rank-nullity.
2. **Refinement injectivity and cover independence (step 2, implemented).**
   Forster 12.4 refinement injectivity on ordinary `CechH1` for an arbitrary
   `AbSheaf` is proved from the gluing/locality axioms alone
   (`CoverRefinement.refineH1Linear_injective`), and combined with the existing
   refinement surjectivity to obtain cover independence of the chart-disk `H¹`
   (`finrank_cechH1_analyticODZero_eq_of_chartDiskCover`,
   `analyticGenus_eq_finrank_cechH1_ODZero_of_chartDiskCover`).  Thus
   `analyticGenus` is independent of the chosen chart-disk cover and rank
   computations transfer between refinements.
3. **Principal-part surjectivity (step 3, completed via Serre duality).**  The
   Runge/`∂̄`-with-pole statement was not proved independently.  It is obtained as
   a corollary of the Serre-duality/vanishing theorem of `SerreDuality.md`: the
   injection `(Ȟ¹(O_X))^* ↪ H⁰(X, Ω¹_X)` together with
   `finrank H⁰(X, Ω¹_X) ≤ g_alg` gives the missing upper bound directly (equivalently
   exactness of the principal-parts sequence together with step 1 gives
   surjectivity of `δ`).
4. **Discharge the conditional statements (completed).**  The bound is supplied by
   `AnalyticSerreDuality.analyticGenus_le_genus`; `analyticGenus_eq_genus` removes
   the hypothesis of `analyticGenus_eq_genus_of_finrank_le`, and
   `analytic_riemannRoch_analyticGenus` and
   `analyticWeierstrassGaps_card_eq_analyticGenus` are unconditional in
   `AnalyticSerreDuality.lean`.

The exact missing hypothesis formerly isolated in
`analyticGenus_eq_genus_of_finrank_le` and `analyticGenus_eq_genus_of_le` is now
closed, with no `sorry` and no unproved global assumption elsewhere in the
development.

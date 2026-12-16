# The modular period dictionary: diagnosis of `Bridge.lean` and plan for the chart/path bridge

**Status: plan, 2026-12-15.** This note preserves the conclusions of the dictionary review and
sets out a corrected plan for the bridge between the modular `ℍ`-side and the curve side
`Place ℂ (XH M H)`. It diagnoses why the retired `Reserve/AbelJacobi/Bridge.lean` effort was
aimed at the wrong predicates, records what is already in the tree, and lists the work packages
for a dictionary that can actually be proved. Nothing here is on the critical path of the already
closed modular `(C₁)`: that row was closed by the A-side RBR and multiplier chain
([WORKORDER-RBR-A-side](WORKORDER-RBR-A-side.md) §4.3). The dictionary is now a separate,
reusable project; if built, it gives a second route to `(C₁)` that avoids the A-side RBR and
multiplier/Petersson chain.

Companions: [TOPIC-modular-period-comparison](TOPIC-modular-period-comparison.md) (§0–§4; its
§0.1 is the short diagnosis of the old predicates), [TOPIC-modular-period-bridge](TOPIC-modular-period-bridge.md),
[PROPOSAL-modular-mouth-without-bridge](PROPOSAL-modular-mouth-without-bridge.md),
[TOPIC-hecke-trace-vs-abel-converse](TOPIC-hecke-trace-vs-abel-converse.md),
[WORKORDER-RBR-A-side](WORKORDER-RBR-A-side.md). Pin `anthropics/fermats-last-theorem@aa2d8b3`.

## 0. The conclusions to keep

1. **The compact-Riemann-surface converse Abel statement is the B-side `(C₁)`, not a dictionary.**
   The theorem

   ```text
   For a compact Riemann surface X, if ∫_D ω lies in the image of
   H_1(X, ℤ) → Ω¹(X)^* for every ω ∈ Ω¹(X), then D = div(f)
   ```

   is the analytic form of the already-proved
   `AlgebraicCurve.isPrincipal_of_mem_periodLattice`
   (`AlgebraicCurve/AbelJacobi/ConverseAbel.lean`). It consumes `X`, its holomorphic 1-forms,
   its period lattice and its divisors. It does not identify `X_H(M)` with `Γ_H\ℍ*`, does not
   identify `S₂(Γ_H)` with `Ω¹(X)`, and does not construct a period-lattice dictionary. It is
   the last step of a bridge, not a way to build one.

2. **The only way that theorem closes the modular `(C₁)` without the A-side RBR** is to supply the
   dictionary first: a differential dictionary `Φ : S₂(Γ_H) ≃ FirstKind (XH M H)` and the
   projected-segment/chart identity

   ```text
   ∫_{σ_τ} Φ f = periodAlongOf Γ_H I τ f
   ```

   from the place over `I` to places over `τ`. Then the B-side
   `isPrincipal_of_mem_periodLattice` (equivalently the Donaldson statement above) finishes.
   This is the comparison route of [TOPIC-modular-period-comparison](TOPIC-modular-period-comparison.md)
   §3–§4. No A-side RBR or multiplier chain is then needed; the dictionary itself is the work.

3. **`Place ℂ F` already is the compact Riemann surface.** For `F = XH M H`,
   `isFunctionField_XH M H` (`ModularCurve/XH/Curve.lean`) supplies `TopologicalSpace`,
   `ChartedSpace`, `IsManifold`, `T2Space`, `CompactSpace`, `ConnectedSpace` and
   `PathConnectedSpace` on `Place ℂ F` (`AlgebraicCurve/AbelJacobi/Surface.lean`), and
   `chartsRead F` / `ChartsReadOrd F` give the meromorphic chart readings and their orders.
   The bridge must **not** build a second quotient `ChartedSpace` for `Γ_H\ℍ*`: it must use the
   existing charts of `Place ℂ F` and prove chart compatibility of `D.pt : ℍ → Place ℂ F`.

4. **`Φ` is the more mechanical half; the chart/path dictionary is the load-bearing half.**
   `TOPIC-modular-period-comparison.md` §2.3–§2.4 gives the q-expansion plan for `Φ`
   (Rankin–Cohen `dt/dτ`, `f/(dt/dτ) • Dt`, cuspidal clearing, `Γ₁` precedents and the general
   `Γ₁ ≤ Γ ≤ Γ₀` analytic-to-algebraic step), estimated at a few hundred lines, with the general
   nonconstant `t` row still to be written. The chart/path dictionary is mathematically
   elementary (local charts, covering, path lifting, chain rule) but its formal cost is
   unmeasured, and the old attempt's predicates were false as stated.

## 1. Diagnosis of `Reserve/AbelJacobi/Bridge.lean`

`Reserve/AbelJacobi/Bridge.lean` is marked retired (2026-12-07) and is kept as the historical
record. Its algebra of reductions (`segmentCompatible_iff`, `abelJacobi_mapDomain_eq`,
`map_periodLattice_le`, `latticeIdentified_iff`, and the `ExactBridge` lemmas) is coherent. What
is wrong is the **dictionary interface** and its **scope**.

### 1.1 Wrong chart predicate: `ChartsReadSegments`

The old definition is

```text
ChartsReadSegments D :=
  ∀ τ₀ τ₁ t₀, ∀ᶠ t near t₀,
    extChartAt 𝓘(ℂ, ℂ) (D.pt (segmentPath τ₀ τ₁ t₀))
      (D.pt (segmentPath τ₀ τ₁ t)) = segmentPoint τ₀ τ₁ t.
```

It is false as stated, for two independent reasons:

* At `t = t₀`, the left side is a chart value at its own centre,
  `extChartAt ... P P = 0` (`ChartedSpace.extChartAt_self`), while the right side is
  `segmentPoint τ₀ τ₁ t₀`, the image of a point of `ℍ`, which is never `0 ∈ ℂ`. Thus the
  displayed equality already fails at `t = t₀` on a neighbourhood of `t₀`.
* At an elliptic point, `e = D.ramification τ₀ > 1`, the chart coordinate of `D.pt τ` near
  `τ₀` vanishes to order `e`; it behaves like `(τ - τ₀)^e` times an analytic unit, not like
  `τ - τ₀`, and in particular not like the affine function `segmentPoint τ₀ τ₁ t` in `t`.

The `D.pt` map is invariant under `Γ_H` and branched at elliptic points, so there is no choice
of chart in which the chart coordinate is literally the segment parameter. The corrected
statement is intrinsic: at a place `v = D.pt τ₀` with a local parameter `π` (`v.ord π = 1`,
`v.evalAt π = 0`), the scalar function

```text
τ ↦ Place.evalAt (D.pt τ) π
```

is analytic near `τ₀` and has zero of order `e = D.ramification τ₀`; equivalently, the
coordinate `P.chart v (D.pt τ)` is analytic at `τ₀` and vanishes to order `e` at `0`. No
`segmentPoint` equality is needed.

**Consequence for the old proof.** `segmentPathsProjected_of_dictionary` type-checks because it
takes `ChartsReadSegments` as a hypothesis, but the hypothesis is unprovable as stated. The
theorem is vacuous, not a bridge.

### 1.2 Wrong differential reading: `ReadDifferentialNormalized`

The old definition is

```text
ReadDifferentialNormalized Φ D :=
  ∀ τ f, ∀ᶠ z in 𝓝 ((τ : ℍ) : ℂ),
    (D.pt τ).readDifferential (Φ f) z = f (ofComplex z).
```

There are two mismatches with the tree's `readDifferential`:

* `readDifferential` at a place `v` is defined in the chart **centred at `v`**, whose coordinate
  centre is `0` (`P.chart v v = 0`, `extChartAt v v = 0`), not near the absolute upper-half-plane
  point `τ ∈ ℂ`. Evaluating it at `z` near `τ` uses the wrong chart coordinate.
* The correct pullback law includes the derivative of the chart coordinate. If `t_v` is a local
  coordinate at `v = D.pt τ` (or `P.chart v` is the chart), then the reading of `Φ f` in that
  chart is the coefficient `g` in `Φ f = g • d t_v`; the chain rule says that along `pt` the
  pulled-back differential is `f(τ) dτ`, which relates `g` to `f` by the derivative of
  `t_v ∘ D.pt` — a factor `e (t_v ∘ D.pt)^(e-1)` near a branch point, not the identity `f(τ)`.
  In particular the derivative vanishes at elliptic points, so no literal equality of coefficients
  can hold there.

The right target is the intrinsic pullback statement `(D.pt)^* (Φ f) = f dτ` on `ℍ` (or its
chart-coordinate version: the chart reading of `Φ f` composed with `D.pt` and multiplied by the
derivative of the coordinate is `f`). This is a change-of-variables statement, not a definition
of `readDifferential`.

### 1.3 The missing value-level link between `evalAt` and `realizeOf`

The dictionary `ComplexPlaceDictionaryOf` carries `pt`, `ramification`, `pt_smul`, `mem_pt_iff`
and `meromorphicOrderAt_realizeOf`. The order law is about `realizeOf`:

```text
meromorphicOrderAt (realizeOf Γ x ∘ ofComplex) τ
  = D.ramification τ * (D.pt τ).ord x,
```

and `mem_pt_iff` is about boundedness of `realizeOf` near `τ`. Neither says that the place
evaluation agrees with the function value:

```text
Place.evalAt (D.pt τ) x = realizeOf Γ x τ
```

(for `x` where `realizeOf` is defined / in the valuation ring). Without that value compatibility,
“order of the chart coordinate is `e`” does not by itself make `τ ↦ Place.evalAt (D.pt τ) π`
analytic. This missing lemma — provable from uniqueness of the ℂ-algebra residue map on the
valuation subring and the germ homomorphism properties of `realizeOf` — is the first concrete new
piece of the bridge.

### 1.4 Chart-source membership and holomorphy of `D.pt`

Even with value compatibility and the order law, a map into a charted space must be shown to map
nearby `τ` into the chart source and to agree with the chart inverse there. For a local parameter
`π = P.t v` at `v = D.pt τ₀`, one needs

```text
D.pt τ = P.γ v (Place.evalAt (D.pt τ) π)
```

for `τ` near `τ₀` (where `P.γ v` is the local branch inverse of `P.chart v`). The tree has the
local branch/transition machinery (`Place/ChartedSpace.lean`, `Place/BranchUniqueness.lean`,
`Place/AnalyticCoord.lean`, `Place/LocalCoordinate.lean`), and the orbit fiber theorem
`pt_eq_pt_iff_gammaH` (`ComplexPlaceDictionaryOrbit.lean`); the local argument is feasible but
has to be written. Away from elliptic points `e = 1` and the map is a local biholomorphism; at
elliptic points `e = 2` or `3`, with the factor-of-two normalization
`2 * D.ramification τ = card(stabilizer of τ)` because `Γ_H` contains `-1`.

### 1.5 Scope inflation in the old effort

The old bridge aimed at the **full** comparison:

* `SegmentCompatible` for every path between any two places, split into
  `ChosenPathComparison` + `LoopPeriods`;
* `LatticeIdentified` (both inclusions of `Φ^* periodLattice` and `ΛH`);
* `PlacePathOfSegments`, `ChartsReadSegments`, `ReadDifferentialNormalized`;
* `ExactBridge`, `SegmentPathsProjected`, `SegmentLoopsRealize`, `DeckComparisonModLattice`.

The consumer-driven target in `TOPIC-modular-period-comparison.md` §3 needs much less:
`Φ` an equivalence, and exact projected segments **from the base point `I`**. B's
`periodLattice` absorbs loop differences, so neither `LoopPeriods`, nor the reverse lattice
inclusion, nor cusps, nor a covering-space/H₁ surjectivity theorem is needed for `(C₁)`. The old
`Bridge.lean` effort spent its structure on the full lattice comparison and never reached the
value/chart lemmas that are actually needed. `PlacePathOfSegments` is a correct statement (once
`D.pt` is continuous/holomorphic), but it was left as an unproved hypothesis; the other two
dictionary predicates were not merely unproved but false as written.

### 1.6 Other legacy caveats

`Reserve/AbelJacobi/Bridge.lean` also carries `set_option maxHeartbeats 2000000` and is not a
current-standard module; it must not be copied as a template. Its conditional reduction lemmas
are fine to consult, but the new work should use the current build discipline and the existing
`Place` charted-space API.

## 2. The corrected architecture

For `F = XH M H`, the tree already has:

* `isFunctionField_XH M H` and the instances in `AlgebraicCurve/AbelJacobi/Surface.lean`:
  `instTopologicalSpace`, `instChartedSpace`, `instIsManifold`, `instT2Space`,
  `instCompactSpace`, `instConnectedSpace`, `instPathConnectedSpace`, and `chartsRead` /
  `instChartsReadOrd`;
* the charted-space `ParamData` API in `AlgebraicCurve/Place/ChartedSpace.lean`:
  `P.chart v w = w.evalAt (P.t v)`, `P.chart_symm_apply`, `P.evalAt_γ_t`,
  `P.analyticAt_coordChange`, local branches `P.γ v`;
* the differential/path API in `AlgebraicCurve/Place/ReadDifferential.lean`,
  `AlgebraicCurve/Place/LocalCoordinate.lean`, `AlgebraicCurve/Defs/ComplexLineIntegral.lean`
  (`Place.readDifferential`, `IsPrimitiveAlong`, `pathIntegral`);
* the dictionary fields in `ModularCurve/ComplexPlaceDictionaryOf.lean` (`pt`, `ramification`,
  `mem_pt_iff`, `meromorphicOrderAt_realizeOf`), the orbit theorem
  `ComplexPlaceDictionaryOf.pt_eq_pt_iff_gammaH` (`ComplexPlaceDictionaryOrbit.lean`), and the
  non-cusp surjectivity `exists_pt_eq_of_mem` (`ComplexPlaceDictionaryPoint.lean`);
* the B-side converse Abel theorem
  `AlgebraicCurve.isPrincipal_of_mem_periodLattice`
  (`AlgebraicCurve/AbelJacobi/ConverseAbel.lean`), and `FirstKind`/`periodLattice`/`pathIntegral`
  in `AlgebraicCurve/AbelJacobi/Surface.lean`.

The bridge is the map `D.pt : ℍ → Place ℂ (XH M H)` (plus its cusp extension only if the full
dictionary is wanted) interpreted as a holomorphic map into the existing charts. There is no
second `Place` or quotient manifold.

## 3. Work packages

### WP1 — Finish the differential dictionary `Φ`

**Target.** A `ℂ`-linear equivalence

```text
Φ : CuspForm (GammaH M H) 2 ≃ₗ[ℂ] FirstKind (XH M H)
```

where `FirstKind (XH M H) = regularDifferentials ℂ (XH M H)`.

**Blueprint.** From [TOPIC-modular-period-comparison](TOPIC-modular-period-comparison.md) §2.3:
pick a nonconstant `t ∈ XH M H`; `Ω[XH/ℂ]` is free of rank one over `XH` on `Dt`; define

```text
Φ f = (f / (dt/dτ)) • Dt,
```

or equivalently `Ψ : CuspForm ≃ₗ LSpace (canonicalDivisorOf (D t))`, using the `q`-Euler
derivation and the first Rankin–Cohen bracket for `q dt/dq`; clear cuspidal poles with a power of
`Δ`; use `ℓSpaceCanonicalEquivRegular`.

**Existing assets.** The `Γ₁` equivalence
`ModularCurve.exists_linearEquiv_tensor_regularDifferentials_x1FunctionFieldBar_cuspForm`
(`ModularCurve/X1/RegularDifferentialsCuspForm.lean`), the analytic-to-algebraic regularity
statements in `ModularCurve/X1/IntegralityDifferential.lean` (already for `Γ₁ ≤ Γ ≤ Γ₀`, hence
`Γ_H`), and the q-expansion/function-field API in `ModularCurve/Period/CuspFormRegularDifferentials.lean`
and `ModularCurve/Period/CuspFormDifferentialGammaH.lean`.

**Missing.** The general nonconstant `t` row `dt/dτ ∈ XH` (the `qEuler`/Rankin–Cohen bracket
identity), the `Γ₁ → Γ_H` generalization steps, and the cuspidal clearing/regularity check. The
target is expected to be a few hundred lines of q-expansion algebra. It is independent of WP2
and should be done first: it is useful for any `FirstKind`-valued statement.

### WP2 — Value compatibility and holomorphy of `D.pt`

**WP2a — value compatibility.** Prove the value/chart compatibility between place evaluation
and the realization map, in the form needed for local charts:

```text
Place.evalAt (D.pt τ) x = realizeOf Γ x τ
```

whenever `x ∈ (D.pt τ).toValuationSubring` (at least for the local chart functions; on the
valuation ring the residue field is `ℂ`, so the ℂ-algebra residue map is unique and the
multiplicative/additive germ laws of `realizeOf` identify the two). Use
`meromorphicAt_realize` / `realize_*_eventuallyEq` (the germ realization of
`ModularCurve/Period/RealizeOfDerivResidue.lean` / `RealizeOfMeromorphic.lean`) plus the
uniqueness of `Place.evalAt` on the valuation subring.

**WP2b — chart holomorphy.** For `τ₀ ∈ ℍ` and `v = D.pt τ₀`, choose a local parameter
`π = P.t v` (`v.ord π = 1`, `v.evalAt π = 0`). Prove:

1. `τ ↦ Place.evalAt (D.pt τ) π` is analytic near `τ₀` and has zero of order
   `e = D.ramification τ₀` at `τ₀`;
2. `D.pt τ` lies in the chart source and `D.pt τ = P.γ v (P.chart v (D.pt τ))` near `τ₀`, so
   `D.pt` is holomorphic from `ℍ` into `Place ℂ F`;
3. consequently `D.pt` is continuous on `ℍ`, is a local biholomorphism away from elliptic points,
   and has the ramification behaviour at elliptic points (`2 * D.ramification τ = card stabilizer`);
4. for segments, `PlacePathOfSegments` follows by composing the continuous/holomorphic map with
   `segmentPath`, i.e. the projected path `σ_τ` is `D.pt ∘ segmentPath` (with the `Path`/`unitInterval`
   packaging).

**Concrete obstacles to resolve in WP2b:**

* the chart-source membership/equality
  `D.pt τ = P.γ v (Place.evalAt (D.pt τ) π)` near `τ₀`;
* the relation of `evalAt` to `realizeOf` (WP2a), since the dictionary's order law is for
  `realizeOf`;
* the factor of two between `ramification` and the stabilizer order, and the branch order at
  elliptic points;
* `π` is a local parameter at `v`, so `ord_v π = 1`; the zero order of the chart coordinate along
  `D.pt` is `e`, not the `ord` of `π` divided by anything.

**Suggested homes.** A new tree module under `ModularCurve/Period/` (for example a
`PlaceChartDictionary`/`PeriodChartDictionary` module) or beside the existing dictionary
modules; no new pin source is expected (the bridge has no pin row). Keep the statements
intrinsic to the `Place` charts. Do not use the old `ChartsReadSegments` or
`ReadDifferentialNormalized` formulations.

### WP3 — Pullback of `Φ` and the projected-segment identity

**Target.** For `Φ` of WP1 and `τ ∈ ℍ`, let `σ_τ : Path (D.pt I) (D.pt τ)` be the path induced
by `D.pt ∘ segmentPath I τ` (using WP2). Prove

```text
pathIntegral (Φ f : Ω[(XH M H) ⁄ ℂ]) σ_τ
  = ModularCurve.periodAlongOf (GammaH M H) I τ f
```

for every `f : SH M H`.

**Plan.** Prove the local pullback identity of 1-forms: the pullback of `Φ f` under `D.pt` is
`f dτ` (equivalently, in each chart `P.chart v`, the chart reading of `Φ f` composed with
`D.pt` is `f` times the `1/deriv` of the coordinate; at branch points the chain rule has the
usual vanishing derivative). Then use the definition of `pathIntegral`/`IsPrimitiveAlong` and
the chain rule for path integrals under the holomorphic map `D.pt`, together with
`periodAlongOf_eq_sub`/`exists_hasEquivariantPrimitiveOf` on the `ℍ` side. Handle branch points
by keeping differentials (not primitives) or by splitting the path; the integral of a regular
differential is invariant under the map and the ramification points are isolated.

**Assets.** `Place.readDifferential` and its chart identities
(`AlgebraicCurve/Place/ReadDifferential.lean`), `Place/AnalyticCoord.lean`,
`Place/LocalCoordinate.lean`, `ComplexLineIntegral.lean` (`IsPrimitiveAlong`, `pathIntegral`,
`pathIntegral_trans`, `pathIntegral_symm`, `pathIntegral_eq_of_isPrimitiveAlong`),
`ModularCurve/Period/RealizeOfDerivResidue.lean` for the `realizeOf · deriv` computation.

**Deliverable.** The corrected projected-segment theorem, replacing the old
`PlacePathOfSegments`/`ChartsReadSegments`/`ReadDifferentialNormalized` package.

### WP4 — Close `(C₁)` via the minimal target

Once WP1–WP3 are in place, follow [TOPIC-modular-period-comparison](TOPIC-modular-period-comparison.md) §3:

1. For `c : UpperHalfPlane →₀ ℤ` with `degree (Finsupp.mapDomain D.pt c) = 0` and
   `periodSum c ∈ ΛH`, use the projected segments `σ_τ` and the equivalence `Φ` to show
   `abelJacobi (mapDomain D.pt c) ∈ periodLattice (XH M H)` (B's `periodLattice` absorbs the
   loop differences, so no arbitrary-path or loop-period comparison is needed).
2. Apply `AlgebraicCurve.isPrincipal_of_mem_periodLattice` to get
   `Divisor.IsPrincipal (Finsupp.mapDomain D.pt c)`.

This yields a bridge proof of the pin row
`ModularCurve.ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH`
without the A-side RBR block and without the multiplier/Petersson chain. The row is already
proved in the tree via the A-side route (`CriterionC1XH.lean`), so WP4 is a validation/reuse
deliverable, not a replacement required for the existing mouth.

No cusp extension, no `LoopPeriods`, no `LatticeIdentified`, no surjectivity onto `H_1`, and no
covering-space theorem are needed for WP4.

### WP5 — Optional full dictionary

Only if a consumer needs the full identification of periods/lattices or arbitrary paths:

* extend `D.pt` to cusps using local `q_w`-charts and the cusp places/order computations
  (`ModularCurve/Analytic/CuspBookkeeping.lean`, `ModularCurve/Defs/QAdicPlace.lean`,
  `ModularCurve/Period/RealizeDerivSlashDecay.lean`, `ModularCurve/LevelN/Places.lean`);
* prove that over the complement of the branch/cusp locus, `D.pt` is a covering onto its image
  (local biholomorphism, discrete fibers, properness), with fibers `Γ_H`-orbits
  (`pt_eq_pt_iff_gammaH`);
* derive loop-period membership and the full lattice identification; the algebraic reductions in
  `Reserve/AbelJacobi/Bridge.lean` can be reused for this part, but only after the three
  dictionary predicates are replaced by the corrected WP2/WP3 statements.

This package is not needed for `(C₁)` and should not delay WP1–WP4.

## 4. Order and first scoping steps

1. **WP1 first** (independent q-expansion algebra): finish the general-`t` `dt/dτ`/`qEuler`
   identity and the `Γ₁ → Γ_H` dictionary; it is useful on its own.
2. **WP2 scoping next** (the load-bearing step): prove WP2a (`evalAt`/`realizeOf`), then the
   local chart holomorphy of `D.pt` at an unramified point and at an elliptic point. This is the
   correct place to decide feasibility and cost; do not start by porting old `Bridge.lean`
   predicates.
3. **WP3** after WP1+WP2: pullback of `Φ` and the projected-segment identity.
4. **WP4** after WP3: the minimal `(C₁)` derivation.
5. **WP5** only later, if a full dictionary is wanted.

The first concrete questions for WP2 are: the exact value-compatibility statement for
`evalAt`/`realizeOf`, the local-parameter chart equality
`D.pt τ = P.γ v (Place.evalAt (D.pt τ) π)`, and the analyticity/order of
`τ ↦ Place.evalAt (D.pt τ) π`; these are the missing lemmas that the retired `Bridge.lean`
assumed without stating.

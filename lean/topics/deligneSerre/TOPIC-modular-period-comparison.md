# The modular period comparison: the B-side path and the modular path

**Status: scoping note, after the earlier bridge attempt (its formal results are now in
`Reserve/AbelJacobi/Bridge.lean`; the rest of that scratch is untracked and not referenced here).**
The comparison is not on the current `817` critical path: the selected modular route is path-free
([TOPIC-modular-period-bridge.md](TOPIC-modular-period-bridge.md),
[PROPOSAL-modular-mouth-without-bridge.md](PROPOSAL-modular-mouth-without-bridge.md)). This note
records what the comparison would take if we decide to build it anyway, why the earlier attempt did
not close it, and one consumer-specific weakening that removes several unnecessary hypotheses.

## 0. The comparison and the mismatch

The comparison is stated over

```text
D : ComplexPlaceDictionaryOf (GammaH M H) (xHFunctionField M H)
Φ : SH M H ≃ₗ[ℂ] FirstKind (XH M H)
```

with two clauses:

* map level: `SegmentCompatible Φ D` — along every path `γ` between places over `τ₀, τ₁`, the path
  integral of `Φ f` is `periodAlongOf Γ τ₀ τ₁ f` modulo `ΛH`;
* lattice level: `LatticeIdentified Φ` — `Φ^*` carries the curve's `periodLattice (XH M H)` onto
  `ΛH = periodLatticeOf Γ_H`.

The mismatch is structural, not bookkeeping:

* **B side.** `Path P Q` is an arbitrary continuous path on the abstract place surface `Place ℂ F`;
  `pathIntegral` is defined chartwise through `IsPrimitiveAlong`/`readDifferential`
  (`AlgebraicCurve/AbelJacobi/Surface.lean`, `AlgebraicCurve/Defs/ComplexLineIntegral.lean`), and
  `periodLattice F` is the `ℤ`-span of loop integrals over *all* such paths.
* **A side.** The path is the explicit geodesic `segmentPath τ₀ τ₁` in `ℍ`, and `periodAlongOf` is
  the interval integral of the cusp form. Its periods come from deck elements
  `periodOf γ = periodAlongOf I (γ • I)`.
* **The dictionary `D.pt` is valuation-level.** It carries `pt`, `ramification`, `pt_smul`,
  `mem_pt_iff`, and `meromorphicOrderAt_realizeOf`, but no continuity of `pt`, no chart data, and
  no ℍ-parametrisation. `Place ℂ F` is glued from the function-field chart construction
  (`AlgebraicCurve/Place/ChartedSpace.lean`, `Place.RiemannSurfaceGlue.ParamData`), not constructed
  as `ℍ/Γ_H`. An order law does not determine a chart reading — it is only defined up to a unit,
  while an integral needs the actual derivative value.

GAGA does not bridge this: `ModularCurve/XH/GAGA.lean` identifies a `Γ_H`-invariant meromorphic
function with `realizeOf` of an element of `xHFunctionField` at the level of *values*. It does not
identify charts, derivatives, or paths, so it cannot imply `ChartsReadSegments` or
`ReadDifferentialNormalized`.

### 0.1 The chart-reading predicates in `Bridge.lean` need repair

The three predicates in `Reserve/AbelJacobi/Bridge.lean` were written as hypotheses and never
tested against the chart convention. Two of them are wrong as stated:

* `ChartsReadSegments` asks for
  `extChartAt 𝓘(ℂ, ℂ) (D.pt τ(t₀)) (D.pt τ(t)) = segmentPoint τ₀ τ₁ t` near `t₀`.
  At `t = t₀` the left side is `0` (`ChartedSpace.extChartAt_self`), while the right side is
  `τ(t₀) ∈ ℍ`, which is never `0`. Moreover, at a ramification point
  `e = D.ramification τ₀ > 1`, the chart coordinate of `D.pt τ` near `τ₀` has a zero of order
  `e` (it behaves like `(τ - τ₀)^e` up to an analytic unit), not like `τ - τ₀`.
* `ReadDifferentialNormalized` evaluates `(D.pt τ).readDifferential (Φ f)` at `z` near the
  absolute point `τ`, while `readDifferential` is defined in the chart *centred at* `D.pt τ`
  (so `z` should be near `0`), and the correct pullback law relates the differential in the
  chart coordinate to `f dτ` by the derivative of the coordinate map.

What is correct and sufficient is stated in terms of the actual chart coordinate along `pt`:
at a place `v = D.pt τ₀` with a local parameter `π` (`ord_v π = 1`, `evalAt v π = 0`), the
scalar function `τ ↦ evalAt (D.pt τ) π` is analytic near `τ₀` (with a zero of order
`e = D.ramification τ₀`), and for `Φ f` the pullback of the chart reading satisfies the
chain-rule identity with `f`. The path-integral computation only needs this local analytic
coordinate and the chain rule; it does not need the coordinate to equal `τ` literally.

This does not change the reduction structure of `Bridge.lean`, but the three dictionary
predicates should be restated in this intrinsic form before any attempt to prove them.
`PlacePathOfSegments` (continuity of `pt` along segments) is not affected by the translation
issue, but it is also unproved.

## 1. What is already formal in the tracked tree

`Reserve/AbelJacobi/Bridge.lean` is the home of the conditional reduction:

* `segmentCompatible_iff`: `SegmentCompatible Φ D ↔ ChosenPathComparison ∧ LoopPeriods`. An
  arbitrary path is the chosen path composed with a loop, so the path arithmetic is free.
* `map_periodLattice_le`: `Φ^*(periodLattice (XH M H)) ≤ ΛH` follows from `SegmentCompatible`
  unconditionally; the loop half is base-point free (`loopPeriods_any_base`), so surjectivity of
  `D.pt` onto the places is not used. It is in fact not onto the cusps.
* `latticeIdentified_iff`: `LatticeIdentified ↔ (map ≤ ΛH) ∧ LatticeSurjective`. The forward
  inclusion is `map_periodLattice_le`; the reverse inclusion `LatticeSurjective` follows from
  `SegmentPathsProjected` through `segmentLoopsRealize_of_segmentPathsProjected` and
  `latticeSurjective_of_segmentLoops`.
* `SegmentPathsProjected`: the exact projected-segment identity — every segment of `ℍ` projects to a
  path of the place space whose integral of `Φ f` is `periodAlongOf` with **no correction**.
  The weaker comparison modulo `ΛH` (`DeckComparisonModLattice`) is provably insufficient for the
  reverse inclusion: its correction lives in the very lattice whose generators must be produced
  (exact normalization `l = 0` is the chosen sufficient condition, not a claimed necessity).
* `segmentPathsProjected_of_dictionary`: `SegmentPathsProjected` from three named value-level
  properties of the dictionary:

  | property | mathematical content |
  |---|---|
  | `PlacePathOfSegments` | places over a segment form a genuine `Path`, `σ t = D.pt (segmentPath … t)` |
  | `ChartsReadSegments` | near every point the extended chart reads the segment coordinate itself |
  | `ReadDifferentialNormalized` | in the chart at `pt τ`, `Φ f` reads as `f(τ)`, i.e. `Φ f = pt^*(f dτ)` |

* `ExactBridge`: the two analytic inputs `SegmentPathsProjected` and `LoopPeriods`, with
  `latticeIdentified_of_exact` and `exists_segmentCompatible_dual_map_periodLattice_eq_of_exact`
  assembling the full comparison from them.

`Reserve/AbelJacobi/CriterionAtXH.lean` contains the W6 transport rows (28–32), proved from a
hypothetical segment-compatible bridge; in the tree they still cite the reserve's row 26, whose
existence is exactly the open comparison. `Reserve/AbelJacobi/CurveCriterion.lean` is the parked
curve-level assembly.

On side B the criterion itself is delivered for every `IsFunctionField ℂ F`:
`AlgebraicCurve.isPrincipal_of_mem_periodLattice` (`AlgebraicCurve/AbelJacobi/ConverseAbel.lean:188`)
and `AlgebraicCurve.abelJacobi_divisorOf_mem_periodLattice`
(`AlgebraicCurve/AbelJacobi/ForwardAbel.lean:250`). `isFunctionField_XH` is already an instance in
`ModularCurve/XH/Curve.lean`. So once the comparison exists, no B-side work remains.

On the differential side the tree does **not** contain `Φ`:

* `ModularCurve/X1/RegularDifferentialsCuspForm.lean` proves an equivalence only at `Γ₁`, in
  tensor form `ℂ ⊗[ℚ̄] FirstKind (x₁-curve) ≃ CuspForm (Γ₁ M) 2`.
* `ModularCurve/Period/CuspFormRegularDifferentials.lean` explicitly avoids constructing a base
  change of regular differentials; it proves only the dimension comparison.
* `ModularCurve/LevelN/Differentials.lean` gives an injective linear map
  `regularDifferentials ℂ K → CuspForm (Γ N) 2`, not an equivalence at `Γ_H`.
* `ModularForms/EichlerShimura/WeightTwoCohomology.lean` has the cohomological Eichler–Shimura
  statement `CuspForm Γ_H 2 → H¹_par(Γ_H)`, with no Hodge bridge to `FirstKind`.
* No declaration in the tree mentions a first-kind differential of `X_H`.

## 2. What the earlier bridge attempt established (untracked work, summarized)

The earlier W5/W6 round produced the formal reductions now homed in `Reserve/AbelJacobi/Bridge.lean`
and `Reserve/AbelJacobi/CriterionAtXH.lean`; its remaining untracked Lean files contain no
further reusable theorem (one rank-one restatement of an existing tree lemma, one vacuous/mis-stated
lemma, and `sorry` stubs). Its substantive findings are:

1. **The obstruction is the quotient uniformisation, not path algebra.** `pt` has no continuity and
   `Place` has no ℍ-parametrisation; the dictionary has no chart-level data. `segmentCompatible_iff`
   already discharges the path-composition bookkeeping. The exact deck-generator comparison
   (`SegmentLoopsRealize`) and the exact projected segment are what remain.
2. **`pt` is not onto the places.** `exists_pt_eq_of_mem` requires `j` integral at the place; cusps
   are excluded and cannot all be included because `j` is transcendental. This is harmless for the
   forward inclusion (`map_periodLattice_le` is base-point free) and for the earlier assembly.
3. **`Φ` does not exist in the tree, but a q-expansion construction is plausible.** Pick a
   nonconstant `t ∈ XH`; `Ω[XH/ℂ]` is free of rank one over `XH` on `Dt`
   (`KaehlerDifferential.exists_unique_smul_D_of_transcendental`), and the proposed dictionary is

   ```text
   Φ f = (f / (dt/dτ)) • Dt
   ```

   Equivalently `Ψ : SH M H ≃ₗ LSpace (canonicalDivisorOf (D t))`, `f ↦ f / (dt/dτ)`, followed by
   `lSpaceCanonicalEquivRegular`. For `t = A/B` a ratio of common-weight forms,
   `q dt/dq = (θ A · B − A · θ B)/B²`, and the numerator is a holomorphic form of weight `2k+2`
   (the first Rankin–Cohen bracket), so weight bookkeeping puts `f/(dt/dτ)` in the function field;
   cuspidal poles are cleared by a power of `Δ`. No dimension count or Riemann–Roch is needed.
   The two directions have Γ₁ precedents
   (`mem_regularDifferentials_x1FunctionFieldBar_of_coeffMap_diffQExp_eq_qExpansion`,
   `exists_cuspForm_coeffMap_diffQExp_x1FunctionFieldBar_eq_qExpansion_of_mem_regularDifferentials`),
   and the analytic-to-algebraic step is already stated for general `Γ` with
   `Γ₁ ≤ Γ ≤ Γ₀` (hence for `Γ_H`) in `X1/IntegralityDifferential.lean`. This is estimated at a few
   hundred lines of q-expansion algebra, and is worth having independently of the comparison.
4. **`Φ` does not give the lattice comparison.** `q`-expansions cannot see `π₁` or `Path`:
   `periodLattice (XH)` is a span of loop integrals on the place surface, while `ΛH` is a span of
   deck periods. `LatticeIdentified` still needs the path/uniformisation dictionary, or the weakened
   target below.
5. **The pin has no bridge row.** The pin never states `SegmentCompatible` or a segment-compatible
   dictionary; the comparison cannot be transcribed from the pin.

## 3. A weaker target sufficient for `817`'s `(C₁)`

The full comparison needs `SegmentCompatible` (all paths, modulo `ΛH`) and `LatticeIdentified`
(both inclusions), hence `LoopPeriods`. For `817`'s converse direction `(C₁)` in
`ModularCurve/Period/AbelJacobiMap.lean` one needs much less:

* `Φ : SH M H →ₗ[ℂ] FirstKind (XH M H)` surjective (e.g. the equivalence from §2.3); and
* exact projected segments **from `I`**: for every `τ`, a path `σ_τ : Path (D.pt I) (D.pt τ)`
  with `Φ.dualMap (periodAlong σ_τ) = segAt τ` — i.e. `∫_{σ_τ} Φ f = periodAlongOf Γ I τ f`
  for all `f`. (The exact segment identity for general `τ₀ → τ₁` is stronger than needed; the
  deck case `I → γ • I` is the special case `τ = γ • I`, and there the projected segment is a loop
  at `D.pt I` because `D.pt_smul` gives `D.pt (γ • I) = D.pt I`.)

Why this suffices. Let `c : ℍ →₀ ℤ` with `degree (mapDomain D.pt c) = 0` and
`periodSum c ∈ ΛH`. Let `P₀ = D.pt I`.

1. By the definition of `abelJacobi` on the curve,
   `abelJacobi P₀ (mapDomain D.pt c) = Σ_τ c τ • periodAlong (c_τ)`, where `c_τ` is B's chosen
   path from `P₀` to `D.pt τ` (`abelJacobiPoint`).
2. For each `τ`, `c_τ` and `σ_τ` connect the same endpoints, so they differ by a loop. Its
   `periodAlong` lies in `periodLattice (XH M H)` by definition. Hence
   `abelJacobi P₀ (mapDomain D.pt c) = u + w` for some `w ∈ periodLattice (XH M H)`, where
   `u := Σ_τ c τ • periodAlong σ_τ` satisfies `Φ.dualMap u = periodSum c`.
3. Write `periodSum c = Σ_γ n_γ • periodOf γ` (`ΛH` is generated by the deck periods). For each
   `γ`, the projected segment `σ_{γ • I}` is a loop at `P₀`, so
   `u' := Σ_γ n_γ • periodAlong σ_{γ • I} ∈ periodLattice (XH M H)` and
   `Φ.dualMap u' = periodSum c`. If `Φ` is an equivalence, `Φ.dualMap` is injective, so `u = u'`;
   therefore `u ∈ periodLattice (XH M H)`, and so does `u + w`.
4. `AlgebraicCurve.isPrincipal_of_mem_periodLattice P₀ (mapDomain D.pt c) hdegree` now gives
   `IsPrincipal (mapDomain D.pt c)`, which is `hC1`.

This target removes `LoopPeriods`, the arbitrary-path comparison modulo `ΛH`, and the equality
direction of `LatticeIdentified`. It does **not** remove the wall: proving the exact projected
segments from `I` still needs the projected path, the chart coordinate, and the pullback
differential reading — i.e. the three dictionary properties of `Bridge.lean`, at least along the
segments from `I`. But it is a smaller definition of done for a consumer-driven bridge, and it
matches the forward direction already proved.

## 4. The hard residue and the work order

Two independent pieces:

1. **The Γ_H Hodge dictionary `Φ` (§2.3).** Algebraic q-expansion work; no uniformisation and no
   GAGA. It should be done first: it is independently useful for any `FirstKind`-valued statement,
   and it is the only part with a plausible mechanical blueprint. The missing `dt/dτ ∈ XH` row for a
   general nonconstant `t` (the `qEuler` bracket identity) and the two generalization steps from
   `Γ₁` to `Γ_H` are the work.
2. **The value-level quotient dictionary (§1).** Construct/identify the place surface with the
   analytic quotient `ℍ/Γ_H` enough to prove `PlacePathOfSegments`,
   `ChartsReadSegments`, and `ReadDifferentialNormalized` along projected segments (for the
   weakened target only those from `I`). This is the load-bearing new mathematics; it is not in the
   pin and not in the port, and cannot be derived from `meromorphicOrderAt_realizeOf` or GAGA. It
   requires the quotient Riemann surface structure and its ℍ-coordinate charts, not just the
   function-field charts.
3. **Loop-period lifting `LoopPeriods`.** Needed only for the full comparison
   (`ExactBridge`/`SegmentCompatible` with correction in `ΛH`); for the weakened `hC1` target it is
   bypassed because B's `periodLattice` absorbs loop differences. Once the quotient map is built as
   a covering, this is the expected path-lifting consequence.

**Relation to the modular Riemann-bilinear route.** The comparison route and the Petersson/Riemann
bilinear route are alternatives for the same missing identity (see
[PLAN-consumers-clearance.md](PLAN-consumers-clearance.md) §5b–§5d). The comparison route would let
us reuse B's delivered normalization/reciprocity/exponentiation instead of reproducing them in the
modular spelling, but only after piece 2 is built. No measured price for piece 2 exists; the
earlier estimate of the differential dictionary alone was a few hundred lines, and the uniformisation
piece was never measured. A scoping round on piece 2 is cheaper than either full route and is the
right next step if the comparison is to be built intentionally.

## 5. Salvage note

The earlier scratch's formal bridge reductions are already in
`Reserve/AbelJacobi/Bridge.lean`; the W6 transports are already in
`Reserve/AbelJacobi/CriterionAtXH.lean`. Nothing else in that scratch is worth moving into the
Reserve: the remaining theorems are either a restatement of an existing tree lemma, vacuous, or
`sorry` placeholders. No additional Lean code was added by this note.

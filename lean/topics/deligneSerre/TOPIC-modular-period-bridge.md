# The modular period bridge: why the modular mouth does not need it

**Status: revised architectural assessment; the selected route is landed (2026-12-07).** The modular
mouth is `ModularCurve/Period/AbelJacobiMap.lean` — `sorry`-free, no `Reserve.AbelJacobi.Uniformization`
in its cone, Abel's theorem at `X_H` in the two directions as hypotheses — so the bridge analysed here
is not built, not owed by the mouth, and now retired: its modules are kept in `Reserve/AbelJacobi/` with
their headers saying so, and no live route uses them. Its obligations survive only for an arbitrary curve's
`Path`-facing consumers, which are priced in [PLAN-AJ-consumers.md](../aj/PLAN-consumers.md) §3.4/§3.5.
The general frame and normalization supplier are proved. The
exact-segment work analyzed below is a correct conditional reduction, but it is **not required for the modular
uniformization consumer**. The pin already supplies a direct modular route whose mouth is formulated entirely in
terms of places, divisors, cusp forms and `periodLatticeOf`. The selected architecture is therefore to use that
route, not to construct a quotient-surface bridge.

Companions: [PROPOSAL-modular-mouth-without-bridge.md](PROPOSAL-modular-mouth-without-bridge.md) (the selected
path-free modular route and its evidence),
[WORKORDER-AJ1-uniformization-closeout.md](WORKORDER-AJ1-uniformization-closeout.md) §2 W5,
[TOPIC-abel-jacobi-normalization-supplier.md](TOPIC-abel-jacobi-normalization-supplier.md), and
[math/032](../../../math/032-abel-jacobi-interface.md) §§3.10, 4.6, 6.1. Pin
`anthropics/fermats-last-theorem@aa2d8b3`. Scratch proof reports are summarized here rather than cited from
tracked prose.

## 0. The decision

The earlier note correctly identified a real gap in the proposed **generic-surface route**:

```text
generic Abel–Jacobi on Place ℂ (XH M H)
  + a normalized cusp-form/differential equivalence
  + comparison of path periods with modular segment periods
  ⇒ the modular uniformization mouth.
```

The mistake was to treat that route's missing bridge as an obligation imposed by the consumers. It was an
obligation of our chosen one-vocabulary architecture only.

The pin's actual modular mouth is
[`ModularCurve.exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf.lean).
Its map has the form

```text
abelJacobi : Pic0 ℂ (XH M H) →+ Dual ℂ (CuspForm Γ_H 2) ⧸ periodLatticeOf Γ_H,
```

together with bijectivity and Hecke, diamond and conjugation compatibility. Its construction uses the place
dictionary and segment functionals directly. It does not form `FirstKind (XH M H)`, does not integrate along a
path of places, and does not compare `periodLattice (XH M H)` with `periodLatticeOf Γ_H`.

Consequently the modular proof needs **no** `SegmentCompatible`, `ChosenPathComparison`, `LoopPeriods`,
`LatticeIdentified`, `SegmentPathsProjected`, or normalized `Φ`. This is not a proof that those statements are
easy or false. It is the stronger porting observation that the consumer never asks for them.

## 1. Separate the two public interfaces

The reserve's `SegmentCompatible Φ D` says that for every path `γ` between places over `τ₀` and `τ₁`, there is a
modular period `l ∈ Λ_H` such that, for every cusp form `f`,

```text
∫_γ Φ f = periodAlongOf Γ τ₀ τ₁ f + l f.
```

This is a good interface **for a comparison theorem between two Abel–Jacobi presentations**. It hides the choice
of lift and chart and states agreement modulo periods. But it should not be the interface through which the
modular consumer receives its theorem.

The consumer-facing modular interface is the pin's direct map into the cusp-form dual modulo `Λ_H`. That map is
built by:

1. summing `periodAlongOf Γ I τ` over a finitely supported integral chain on `ℍ`;
2. pushing the chain forward through `D.pt` to a divisor of places;
3. proving that principal divisors descend to zero and that the resulting map on `Pic0` is bijective;
4. proving the operator clauses directly from modular-symbol and Hecke-divisor identities.

Thus there are two legitimate but different statements: a general geometric comparison, and the modular
uniformization actually consumed downstream. Only the first contains the missing bridge.

## 2. What the bridge scaffold proved

These results remain valid mathematics, but become optional comparison machinery rather than the next required
package.

### The path reduction

The proof splits segment compatibility into

```text
ChosenPathComparison ∧ LoopPeriods
```

by path arithmetic. An arbitrary path between two places is the chosen path composed with a loop;
`pathIntegral_trans` and `pathIntegral_symm` supply the identities. This removes lift-and-deck work *inside the
reduction*. It does not construct a path with a prescribed integral.

`map_periodLattice_le` proves `Φ^*(Λ) ≤ Λ_H` from `SegmentCompatible`. The loop condition is base-point free:
conjugate a loop at an arbitrary place by a path from `pt I` and cancel the connecting integrals. No surjectivity
of `pt` is needed. This matters because `exists_pt_eq_of_mem` covers only places at which the relevant
`j`-function is regular, not the cusps.

### The other inclusion and the exact-segment strategy

`LatticeIdentified` splits into that inclusion and `LatticeSurjective`. The latter follows from the exact
projected-segment identity:

```text
SegmentPathsProjected:
  every segment τ₀ → τ₁ projects to a path σ with
  ∫_σ Φ f = periodAlongOf Γ τ₀ τ₁ f exactly.
```

Specializing at `I → γ•I` and using `pt (γ•I) = pt I` produces a loop whose period is `periodOf γ`. Span induction
then gives `Λ_H ≤ Φ^*(Λ)`.

The exactness matters for this strategy. A comparison with `+ l f`, `l ∈ Λ_H`, is already a consequence of
`SegmentCompatible`, and using it to produce the generators of `Λ_H` would be circular. But
`SegmentPathsProjected` is only a sufficient normalization condition, not a proved equivalent of
`LatticeSurjective`; “only `l = 0` works” describes this proof, not a logical necessity.

### The formal chain-rule reduction

`segmentPathsProjected_of_dictionary` proves the exact identity from:

| property | mathematical content |
|---|---|
| `PlacePathOfSegments` | the places over a segment form a genuine path, with `σ t = D.pt (segmentPath … t)` |
| `ChartsReadSegments` | near each point of the path, the extended chart reads the segment coordinate itself |
| `ReadDifferentialNormalized` | the chart reading of `Φ f` is the cusp form `f`, i.e. the pullback normalization |

The proof composes a primitive `F` of `f` with the segment and obtains `F τ₁ - F τ₀`, hence `periodAlongOf`, by the
primitive-difference theorem. This is a genuine and clean formal reduction. It does not prove the three properties.

## 3. Why the existing place dictionary cannot close that comparison

The ported `ComplexPlaceDictionaryOf` is a valuation-level object. Its fields supply `pt`, `Γ`-invariance,
ramification data, boundedness through `mem_pt_iff`, and the order law for `meromorphicOrderAt_realizeOf`.

None of these determines a chart coordinate or derivative value. An order law is unchanged under multiplication
by a unit, whereas an exact integral depends on values of a primitive's derivative. Thus `mem_pt_iff` and the
order law cannot imply `ChartsReadSegments` or `ReadDifferentialNormalized`.

Likewise:

* `Place.nonempty_path` supplies some path, with no integral control;
* `isCoveringMapOn_evalAt` concerns evaluation coverings between place spaces, not the quotient map from `ℍ`;
* `exists_pt_eq_of_mem` is restricted surjectivity, not a quotient parametrization;
* the dictionary fields carry no continuity statement for `D.pt`.

The pin also proves an exact fibre law, `ComplexPlaceDictionaryOf.pt_eq_pt_iff_gammaH`, identifying equality of
`D.pt τ` and `D.pt τ'` with membership in a `Γ_H`-orbit. That is useful quotient combinatorics, but still not a
homeomorphism of surfaces, a chart normalization, or a differential pullback law.

So the bridge is not definitional bookkeeping. If one wants the comparison theorem, one must construct the
quotient/uniformization compatibility and normalized differential reading. The error was architectural, not this
diagnosis.

## 4. The path objection: what is true and what is not

The general B-side theory is **not** restricted to paths arising from polygon sides.

* A B-side `Path P Q` is mathlib's arbitrary continuous path on `Place ℂ F`.
* `pathIntegral` is defined through chartwise local primitives along such a path, not by a dissection of the
  path into cell edges.
* `Place.nonempty_path` and paths avoiding finite sets are obtained from the connected Riemann-surface
  construction.
* `CellDissection` constructs particular arcs and loops on a cell skeleton. Its `RadialRegion` is not necessarily
  a polygon, and its edge-integral comparison includes substantial analytic regularity work. Those particular
  loops supply reciprocity and period generation; they are not the definition of every path.

Moreover, the generic place surface is constructed from `IsFunctionField ℂ F`. Its charts, analytic transitions,
Hausdorffness, compactness and connectedness are proved, not seven consumer-supplied hypotheses. The regularity
burden is therefore real but already part of B; it is not evidence that B can describe only combinatorial curves.

The accurate criticism is different. A and B are distinct engines with a shared algebraic floor:

* A integrates cusp forms along explicit segments in `ℍ` and reaches algebraic divisors through `D.pt`,
  `realizeOf`, order laws and `q`-expansion realization.
* B integrates regular differentials along paths on the Riemann surface of places of an arbitrary one-variable
  function field.
* A proves modular, Hecke-equivariant and Tate-module statements unavailable from bare B; B proves statements for
  arbitrary complex curves unavailable from modular A.

They already meet at the type `Place` and in the pin's direct modular principality proofs. What they do not have
is a proved identification of their two period presentations. That comparison is not needed to use A's algebraic
conclusions.

This also qualifies the claim that “analysis is only a tool.” For torsion, divisibility and pairing consequences,
analysis is indeed one possible supplier of algebraic facts. For the Abel criterion and the transcendental
uniformization statements themselves, analytic content is part of the theorem, not disposable scaffolding.

## 5. The `q`-expansion proposal for `Φ`: useful, but not a lattice bridge

No existing declaration supplies

```text
Φ : SH M H ≃ₗ[ℂ] FirstKind (XH M H).
```

The existing `X₁` theorem has level `Γ₁`, a tensor carrier over `ℚ̄`, and the wrong function field for an immediate
specialization. However, the proposed direct algebraic construction is a credible improvement on transporting
that tensor equivalence.

Choose a nonconstant `t ∈ XH M H` and use

```text
f ↦ (f / (dt/dτ)) • D t.
```

Equivalently, construct

```text
Ψ : SH M H ≃ₗ LSpace (canonicalDivisorOf (D t)),
  f ↦ f / (dt/dτ),
```

and compose with `lSpaceCanonicalEquivRegular`. Since the Kähler-differential module of a one-variable function
field is one-dimensional over that field, regularity and the cusp-form characterization give the equivalence;
a separate genus/dimension count is not needed.

The weight bookkeeping explains why the middle factor is algebraic. Write `t = A/B` with `A`, `B` forms of a common
weight. The first Rankin–Cohen bracket makes the numerator of `dt/dτ` a form of weight `2k+2`, so `dt/dτ` is a
weight-two modular form expressed as a ratio within the function-field construction. Multiplication by the
weight-two cusp form `f` therefore gives weight zero after division. Clearing cuspidal poles by a suitable power
of `Δ` preserves the equal-weight ratio presentation. The two directions have close precedents in the `X₁`
regular-differential/`q`-expansion lemmas, and one analytic-to-algebraic step is already stated for general
intermediate `Γ`, including `Γ_H`.

This is a plausible algebraic construction to formalize, not an existing theorem or a substitute for checking its
regularity hypotheses. It is worth having for `FirstKind`-valued statements. It does **not** make the modular
mouth cheaper:

* `q`-expansions can prove differential/operator compatibility, but know nothing about loops on the place
  surface;
* `LatticeIdentified` compares the `ℤ`-span of path periods with the `ℤ`-span of deck-element periods;
* deriving the pin's mouth through generic `(U)` and `Φ` would therefore still require that lattice comparison,
  and the operator clause would also invite the separate generic `abelJacobi_correspondence` development.

Thus constructing `Φ` does not close the path bridge. The direct modular route avoids both obligations.

## 6. Selected path-free modular package

Port the pin's own modular proof rather than the bridge:

1. **Direct modular Abel criterion at `X_H`.** Supply `(C₀)` and `(C₁)` from the `ℍ` engine: the third-kind form,
   exponentiation, multiplier and `q`-expansion/GAGA realization arguments, followed by the place-order
   dictionary. These are real remaining inputs; the no-path decision does not prove them.
2. **Hecke divisor compatibility.** Port
   `ComplexPlaceDictionaryOf.exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf`.
   Its roughly 684-line proof works with chains, segment functionals and `Λ_H`, not with place paths or
   `FirstKind`.
3. **Assembly of `abelJacobi`.** Port the remaining roughly 300-line construction: the chain functional, its
   modular-symbol transformation law, divisor decompositions using `exists_pt_eq_of_mem` and approximation,
   descent by `QuotientAddGroup.lift`, injectivity from `(C₁)`, and surjectivity from
   `addSubgroupClosure_range_periodAlongOf_eq_top`.
4. **Operator clauses.** Use the divisor compatibility together with the already ported lattice-stability
   results for Hecke, diamond and conjugation actions. Do not route them through generic
   `abelJacobi_correspondence`.
5. **Consumers.** Keep the modular statements currently exposed by `CriterionAtXH`, but prove them directly in
   the cusp-form/`Λ_H` vocabulary. The path-facing bridge should leave the critical dependency chain; it may be
   retained only as an independently interesting comparison development.

The generic uniformization, generic Abel criterion and generic correspondence theorem remain separate work for
consumers that actually quantify over arbitrary curves. They are not prerequisites for this modular mouth.

The route has now been tested in Lean in
[`Reserve/AbelJacobi/Mouth.lean`](../../Reserve/AbelJacobi/Mouth.lean). It constructs the period sum, proves the
divisor decomposition, descends the map to `Pic0`, and assembles bijectivity from the two Abel directions. Its one
remaining `sorry` is the Hecke divisor row; the two Abel directions are explicit hypotheses. This is concrete
evidence that the path-free assembly is feasible. It does not by itself discharge the direct analytic criterion or
the Hecke compatibility.

## 7. FLT-wide dependency findings: written dependence is not mathematical necessity

The dependency survey supports three different claims, which must not be collapsed into one another:

1. **B is load-bearing in the proof as written.** The pinned proofs cite its theorems, so deleting those
   declarations without replacing their uses breaks the development.
2. **B is not mathematically indispensable to all of its arithmetic consequences.** Those consequences are
   algebraic statements with other proof principles, and some modular or positive-characteristic instances
   already have alternative supplies.
3. **B's analytic statements are not themselves algebraic consequences in disguise.** Uniformization and the
   Abel criterion assert a complex-geometric comparison; if those are the desired conclusions, analytic input
   remains essential.

### 7.1 What “broad as written” means

B's algebraic outputs feed Deligne–Serre and also modularity lifting, Mazur/Eisenstein-ideal arguments,
Ribet/Čerednik–Drinfeld level lowering, Néron-model bounds and Weil-pairing constructions. The final
`fermat_last_theorem` wrapper mentions neither A nor B: they enter transitively through the major proof branches.
There is therefore no single final call site at which B can be replaced.

The graph shows **wide bodies with narrow mouths**. At the pin, representative direct fan-ins were:

| B-side interface | direct consumers | principal use |
|---|---:|---|
| `Pic0.exists_addEquiv_quotient_submodule_complex` | 1 | torsion of the complex torus |
| `Pic0.natCard_torsion_prime_eq_pow_genus_complex` | 2 | general characteristic-zero torsion count and finiteness |
| `Pic0.abelJacobiCard_genus` | 12 | prime-power torsion cardinalities |
| `Pic0.exists_nsmul_eq` | 32 | divisibility of `Pic0` |
| `Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero` | 2 | Hecke-algebra/cotangent faithfulness |
| `Pic0.finite_torsion_of_isAlgClosed_of_charZero` | 6 | modular and Néron finiteness applications |

The general analytic uniformization itself has only one direct consumer, which extracts the torsion count of the
complex torus. The resulting algebraic torsion and divisibility statements then fan out. Thus “broad dependence”
describes the downstream footprint of a few algebraic interfaces, not dozens of independent appeals to path
integrals or Riemann surfaces.

This is why B is an effective architectural shortcut. A substantial analytic engine is written once and then
supplies several general algebraic facts. Calling it a shortcut does not make its proofs shallow; it describes
where its cost and reuse lie.

### 7.2 Why that dependence is not mathematically necessary

The important distinction is between a **general theorem** and the **instances consumed by FLT**. B proves
uniformization for an arbitrary complex one-variable function field. A consumer that instantiates a consequence
only at a modular curve need not reproduce B's universal theorem: it can instead use A's modular uniformization,
provided the required modular hypotheses and operator conclusions are available. Replacing such an instance does
not replace, or even address, B's general statement.

There are three distinct alternative mechanisms:

* **The modular engine A.** For suitable modular-curve consumers, A supplies period-lattice uniformization,
  torsion finiteness and finite/free Tate-module conclusions, together with Hecke compatibility. The direct
  `Mouth.lean` route is the concrete example: it obtains the modular `Pic0` presentation without B's path
  integral. A does not supply B's assertion for an arbitrary curve, and B alone does not supply A's Hecke/Tate
  conclusions.
* **Algebraic Jacobian/abelian-variety theory.** Standard algebraic proofs give divisibility, torsion
  cardinality and finiteness, and the tangent/cotangent theory of the Jacobian supplies the usual faithfulness
  arguments. These are genuine mathematical alternatives to obtaining the same arithmetic from a complex torus.
  They are not presently a drop-in replacement in this port or mathlib: the required general Picard/abelian-
  variety and cotangent interface would itself have to be constructed.
* **Positive-characteristic Frobenius arguments.** The pin's Drinfeld-curve and arbitrary-characteristic
  `q`-expansion applications use algebraic Frobenius/fixed-point and divisibility inputs rather than B. This is
  an alternative already present in the source, but it proves the relevant positive-characteristic statements,
  not B's characteristic-zero theorem.

The pairing applications illustrate the same separation. Weil reciprocity and the divisorial pairing construction
are algebraic; B enters through a divisibility or torsion input. Replacing that input changes the supplier, not
the pairing mathematics. Likewise, a torsion count computed from a period lattice can instead be computed from
the algebraic theory of an abelian variety. The consumer's conclusion does not remember which proof supplied it.

So “not mathematically indispensable” means precisely that the **arithmetic outputs** have independent proof
routes. It does not mean that the current port already contains all those routes, nor that every B declaration
can be erased. In particular, the modular `Mouth.lean` construction replaces B only at its modular consumer; it
leaves generic uniformization, the generic Abel criterion and generic correspondence faithfulness untouched.

### 7.3 What a deletion claim would actually require

“Not indispensable” is therefore not “free to delete.” A global replacement must enumerate the retained
consumers and supply each one's actual statement, not merely a morally similar theorem. Some need only a modular
instance and can use A; some already have a positive-characteristic algebraic proof; some require the missing
general abelian-variety machinery; and some genuinely ask for an analytic uniformization.

The D–S prune is a **rewiring hypothesis**, not a theorem that the pruned mathematics is redundant. Its
`prunable(R)` calculation measures what becomes unreachable after selected proof edges are removed and their
frontier is rewired. Its broad `abelJacobi` matching cuts both general B and modular A obligations. Its payout
numbers consequently measure a proposed dependency scenario, not a demonstration that either engine has no
consumers or that its replacement has already been written.

The supported conclusion is:

> The pinned proof uses B as a broad analytic shortcut to algebraic theorems. B is operationally load-bearing in
> the current dependency graph, but its arithmetic role is not a foundational necessity of FLT. Replacement is a
> consumer-by-consumer architectural task, not a single bridge theorem. For the modular mouth specifically, the
> pin already provides and `Mouth.lean` now tests the cleaner replacement: use A directly and do not construct
> an A–B path comparison.

## 8. Corrections to the earlier account

Three distinctions should now remain explicit.

1. **The bridge is not a definition.** The tautological `f ↦ f dτ` on `ℍ` is not yet a comparison of the
   algebraic place surface with `ℍ/Γ_H`. Once quotient uniformization and the normalized differential reading
   are constructed, the exact segment identity is a primitive-difference computation; the construction is the
   mathematical content.
2. **B is not a polygon-side path theory.** Its general paths and surface atlas are analytic/topological objects.
   Cell dissections are a particular period-generation engine, not a foundational restriction on all paths.
3. **A missing bridge is not a missing consumer theorem.** The earlier statement that A's direct engine could be
   deleted only after proving the bridge was valid only inside our one-vocabulary proposal. The pin's direct
   modular construction crosses from `ℍ` to algebraic places without B's paths, so the correct response is to
   change architecture, not to develop a new Riemann-surface comparison package.

The modular route and the generic route should now be planned independently. The former owes the direct analytic
criterion, Hecke divisor compatibility and assembly. The latter owes its own generic uniformization and
correspondence facts. Neither should be used to manufacture prerequisites for the other.

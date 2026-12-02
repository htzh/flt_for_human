# The modular period bridge: what the exact segment identity requires

**Status: interface analysis, 2026-12-04.** The general Abel–Jacobi criterion and its normalization are
proved; the remaining bridge to `X_H` is not. This note records what the W5 work actually established, what
its remaining blocker is, and what it changes in the mathematical account.

Companions: [WORKORDER-AJ1-uniformization-closeout.md](WORKORDER-AJ1-uniformization-closeout.md) §2 W5,
[TOPIC-abel-jacobi-normalization-supplier.md](TOPIC-abel-jacobi-normalization-supplier.md), and
[math/032](../../../math/032-abel-jacobi-interface.md) §§3.10, 4.6, 6.1. Pin
`anthropics/fermats-last-theorem@aa2d8b3`. The scratch proof reports live in `lean/tmp/aj1_w5w6/`; they are
not public references and are summarized here rather than cited from tracked prose.

## 0. The answer

The bridge is not a definition, and its difficulty is not only a path-lifting convention. The remaining
work is a **value-level uniformization dictionary at `Γ_H`**:

1. a normalized identification `SH M H ≃ₗ[ℂ] FirstKind (XH M H)`, with the cusp form read as the pullback
   of the differential;
2. the projection of a segment in `ℍ` to an actual path of places, with the quotient chart reading that
   segment coordinate;
3. the exact integral identity along that path, with no period correction;
4. the resulting loop-period condition and lattice identification.

The path calculus and the algebraic transport are already proved. What is missing is the analytic object
that makes them applicable. This is new mathematics at the interface, not a missing transcription.

## 1. The bridge's consumer-facing statement

The reserve's `SegmentCompatible Φ D` says that for every path `γ` between places over `τ₀` and `τ₁`,
there is a modular period `l ∈ Λ_H` such that, for every cusp form `f`,

```text
∫_γ Φ f = periodAlongOf Γ τ₀ τ₁ f + l f.
```

This is the right public interface: it states agreement of the two Abel–Jacobi maps modulo periods,
without exposing a particular choice of lift or coordinate system. The existential bridge row 26 packages
such a `Φ` together with the lattice identification; row 27 transports it to divisor values.

The reserve interface should remain at this level. A particular projected-segment construction is an
implementation detail, not a new consumer premise.

## 2. What the scaffold actually proved

### The reduction

The proof splits segment compatibility into

```text
ChosenPathComparison  ∧  LoopPeriods
```

and proves the equivalence by path arithmetic. An arbitrary path between two places is the chosen path
composed with a loop; `pathIntegral_trans` and `pathIntegral_symm` supply the identities. This is genuine
formal progress, and it removes the need for a separate general lift-and-deck development *inside the
reduction*.

It does not construct a path with a prescribed integral. It says only how an arbitrary path differs from a
chosen one after such a comparison has been supplied.

### The lattice inclusion

`map_periodLattice_le` proves `Φ^*(Λ) ≤ Λ_H` from `SegmentCompatible`. The loop condition is base-point
free: conjugate a loop at an arbitrary place by a path from `pt I` and cancel the two connecting integrals.
No surjectivity of `pt` is needed. This matters because the dictionary's `exists_pt_eq_of_mem` covers only
places at which the relevant `j`-function is regular, not the cusps.

### The other inclusion

`LatticeIdentified` splits into that inclusion and `LatticeSurjective`. The latter follows from the exact
projected-segment identity:

```text
SegmentPathsProjected:
  every segment τ₀ → τ₁ projects to a path σ with
  ∫_σ Φ f = periodAlongOf Γ τ₀ τ₁ f  exactly.
```

Specializing at `I → γ•I` and using `pt (γ•I) = pt I` produces a loop whose period is `periodOf γ` on the
nose. Span induction then gives every generator of `Λ_H`, hence `Λ_H ≤ Φ^*(Λ)`.

The exactness is the point. A statement with `+ l f`, `l ∈ Λ_H`, is already a consequence of
`SegmentCompatible`, but its correction ranges over the lattice whose generators must be produced. Using
that form to prove surjectivity would be circular. This is a dependency observation, not a theorem that no
other proof of surjectivity exists.

`SegmentPathsProjected` is therefore a **sufficient normalization condition**, not a proved equivalent of
`LatticeSurjective`; “only `l = 0` works” describes this strategy, not a logical necessity.

## 3. The exact identity is now a formal reduction

`W5Closure.lean` proves `segmentPathsProjected_of_dictionary`: three properties imply the exact identity.

| property | mathematical content |
|---|---|
| `PlacePathOfSegments` | the places over a segment form a genuine path, with `σ t = D.pt (segmentPath … t)` |
| `ChartsReadSegments` | near each point of the path, the extended chart reads the segment coordinate itself |
| `ReadDifferentialNormalized` | the chart reading of `Φ f` is the cusp form `f`, i.e. the pullback normalization |

The proof exhibits the composition of a primitive `F` of `f` with the segment as a primitive of `Φ f` along
the projected path. The path integral is then `F τ₁ - F τ₀`, which is `periodAlongOf Γ τ₀ τ₁ f` by the
primitive-difference theorem. This is the chain-rule computation *once the quotient surface and normalized
dictionary exist*. No global chart-change cocycle is used.

That reduction is valuable precisely because it makes the remaining analytic content visible. It does not
prove the three properties.

## 4. Why the existing dictionary cannot supply them

The ported `ComplexPlaceDictionaryOf` is a valuation-level object. Its fields supply:

* `pt` and its `Γ`-invariance;
* ramification data;
* boundedness of the realization through `mem_pt_iff`;
* the order law for `meromorphicOrderAt_realizeOf`.

None of these determines a chart coordinate or a derivative value. An order law is unchanged under
multiplication by a unit, whereas the exact integral depends on values of a primitive's derivative. Thus
`mem_pt_iff` and the order law cannot imply `ChartsReadSegments` or `ReadDifferentialNormalized`.

Likewise:

* `Place.nonempty_path` supplies some path, with no integral control;
* `isCoveringMapOn_evalAt` concerns finite evaluation coverings between place spaces, not the quotient
  map from `ℍ`;
* `exists_pt_eq_of_mem` is restricted surjectivity, not a quotient parametrization;
* no continuity statement for `D.pt` is carried by the dictionary.

This is why the residual blocker is not closable by a local path-integral rewrite. It is the missing
quotient-uniformization content.

## 5. Why the ported Eichler–Shimura results do not close it

The port has two useful but different statements:

* cohomological Eichler–Shimura at `Γ_H`, giving a period map into parabolic group cohomology;
* the `Γ₁` tensor-level equivalence between a base-changed space of regular differentials and cusp forms,
  with `q`-expansion compatibility.

Neither is the normalized Hodge dictionary `SH M H ≃ₗ[ℂ] FirstKind (XH M H)` at the places of `X_H`.
The cohomological statement has no path integral on the curve; the `Γ₁` statement has the wrong group and
an algebraic `q`-expansion carrier rather than the required analytic pullback. A dictionary of bare linear
equivalences contains no segment data at all.

The pin itself has no `SegmentCompatible` declaration to transcribe. Its modular proof uses the direct
`ℍ` engine; the bridge being built here is the port's own interface.

## 6. What the conditional version does and does not buy

The conditional assembly is worth keeping: it proves that once the normalized dictionary, exact segment
identity and `LoopPeriods` condition exist, the modular criterion and modular uniformization follow
without A's analytic engine.
It also gives a clean acceptance boundary for the remaining work.

It is **not** sufficient for the D–S consumers, because they need the actual modular statements rather than
implications from an unconstructed dictionary. In particular, the current conditional result does not
supply 817's three premises.

This does not imply that A's third-kind/multiplier/GAGA route must be restored. It means the chosen
one-vocabulary route owes a new `Γ_H` uniformization package. The alternative would be to change the proof
architecture, not merely to weaken the public statement.

## 7. Required next package

Build the missing supplier in the following order:

1. **The quotient surface of places.** Construct the topology/charts on `Place ℂ (XH M H)` from the
   quotient of `ℍ`, or prove a compatibility theorem with the surface used by the general Abel–Jacobi
   interface. Establish path projection and the chart reading of a segment.
2. **The normalized Hodge dictionary.** First construct the analytic pullback linear map from cusp forms
   to first-kind differentials and prove the normalization statement `ReadDifferentialNormalized` for
   that underlying map; then prove that it is a `ℂ`-linear equivalence
   `Φ : SH M H ≃ₗ[ℂ] FirstKind (XH M H)`. Only after that should the exact-segment reduction's
   equivalence-valued predicate be applied. The map must exist before its normalization can be stated,
   but the equivalence need not be proved before normalization.
3. **The exact segment theorem.** Apply the existing `segmentPathsProjected_of_dictionary`.
4. **Loop periods.** Derive `LoopPeriods` from the quotient/path-lifting structure; the existing
   base-point-free transport then gives the lattice inclusion.
5. **Assembly.** Use the proved inclusions and the existing transport to discharge reserve rows 26–27,
   then W6's transports.

The same surface must be used on both sides. A dictionary for one `ParamData` and an Abel–Jacobi map for
another does not constitute a bridge without a coherence theorem.

This package is genuinely analytic and should be priced as new work, not as a small transport. Once it is
proved, the A-engine deletions become justified; before that point they remain unproved alternatives.

## 8. Consequences for the mathematical note

The earlier summary is too strong in two places:

* “The bridge is a definition; the isomorphism is a theorem” conflates the tautological map `f ↦ f dτ` on
  `ℍ` with the comparison of the *algebraic place surface* and the quotient `ℍ/Γ`.
* “The segment-equals-loop identity is the chain rule — not a theorem about integrals” omits the quotient
  parametrization and normalized differential reading needed to apply the chain rule at all.

The correct statement is: **once the quotient uniformization and normalized differential dictionary are
constructed, the exact segment identity is a primitive-difference/chain-rule computation.** The
construction is the theorem's content.

This does not change the general criterion, the normalization supplier, the two converse engines, or the
non-implications between the universal and modular statements. It adds a precise missing item to the
modular bridge and prevents it from being counted as definitional bookkeeping.

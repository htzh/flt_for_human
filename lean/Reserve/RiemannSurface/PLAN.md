# Riemann-surface theory: feasibility review and phased plan

This is a planning document, not a commitment to a particular Lean module layout or
statement set. It reviews the proposed three-part roadmap against the material catalogued
in [Existing.md](Existing.md).

## 0. Verdict

The programme is viable, but only as a **staged, definition-first** project. It is not
viable as three independent first-pass modules with the headline theorems listed in the
proposal.

What is realistic in the near term:

- concrete definitions of sheaves, Čech cochains, line-bundle cocycles, the metric-free
  Hodge star on 1-forms, Weierstrass semigroups and gaps, and a bundled universal-cover
  datum;
- the concrete six-term sequence for
  `0 → O_X(D) → O_X(D+P) → C_P → 0`, adapted from the existing Kirov/Layer-3 proofs;
- basic line-bundle constructions from divisors, once a general finite-cover Čech `H¹`
  layer exists.

What is not a near-term consequence of those definitions:

- Hodge decomposition and the identification of harmonic 1-forms with holomorphic 1-forms;
- a de Rham theorem;
- discharge of `AX_PeriodCycleBasis`, `AX_IntersectionForm_perfect`, or the other analytic
  axioms of `jacobian-challenge`;
- `analyticFunctionField (X) : IsFunctionField ℂ (MeroField X)`, which is Riemann
  existence proper;
- Gunning's cohomological proof of `AnalyticPic0 X ≃ Jacobian X` via the exponential
  sequence and `chernClass`;
- existence of a universal cover of an arbitrary compact Riemann surface.

The plan should therefore separate **definition modules** from **theorem modules**, and
put the hard analytic theorems in an explicitly later phase.

## 1. Constraints that the proposal did not account for

### 1.1 The repositories are not directly importable into each other

The Lean project in `lean/` depends only on Mathlib at `v4.34.0`. The
`jacobian-challenge` repository is a separate Lake package pinned to Mathlib `v4.30.0`
with its own local `KirovDolbeault` dependency. `FLTForHuman` does not import
`jacobian-challenge`, and `Reserve` cannot either without adding a new dependency and
reconciling the Mathlib pins.

Consequently "unify the existing material" means:

- port or adapt the selected `jacobian-challenge` declarations into
  `lean/Reserve/RiemannSurface/` against Mathlib `v4.34.0`;
- keep `jacobian-challenge` as the source/reference while porting;
- port only the dependencies needed by the current phase, not the whole repository.

This is a real cost and should be Phase 0. `KirovDolbeault` should not be assumed to be
available by import.

### 1.2 The meromorphic objects are not yet a field

In `jacobian-challenge`:

- `MeroField X` is an additive `ℂ`-vector space quotient of meromorphic functions by
  germ-zero representatives; it is used to define `riemannRochSpace`, not as a field;
- `MeromorphicFunctionField X` is the multiplicative group of nonzero meromorphic
  functions.

Neither is currently installed as a `Field` with the function-field structure required by
`IsFunctionField ℂ F`. The proposal's
`analyticFunctionField (X) : IsFunctionField ℂ (MeroField X)` is therefore not a short
packaging lemma: it needs

1. a field structure on meromorphic functions (adjoining zero and defining addition and
   multiplication coherently with the existing punctured-germ equality);
2. enough nonconstant meromorphic functions;
3. finite generation over `ℂ`;
4. the identification of `X` with the place space of that field, or at least the
   relevant analytic/algebraic transport.

This is the analytic-to-algebraic Riemann existence theorem in a concrete form. It
belongs in a late phase and should be stated as a target, not as a consequence of
`finiteDimensional_cechH1` and a six-term sequence alone.

### 1.3 `O_X^*` is multiplicative, while the proposed `AbSheaf` is additive

`AbSheaf` as proposed has `AddCommGroup` sections. The unit sheaf `O_X^*` is a sheaf of
abelian groups under multiplication, and the exponential sequence is usually written with
multiplicative notation on the right. The design must either:

- define a sheaf of commutative groups with multiplicative notation, or
- keep one additive cohomology API and represent `O_X^*` by `Additive` of the unit group.

The second option keeps Čech cochains and quotients uniform and is probably the smaller
path, but it must be decided before `LineBundleClass` and `exponentialSequence` are
written.

### 1.4 More analytic container types are needed for harmonic forms

Kirov's `RealForms.lean` has:

- `SmoothCFunctions X`, the real-`C^∞` `ℂ`-valued functions;
- `SmoothCOneForms X`, the smooth `ℂ`-valued real 1-forms;
- `differential : SmoothCFunctions X → SmoothCOneForms X`;
- `proj01`, `dbar`, and the `(0,1)` projection.

It does **not** currently provide a manifold-level 2-form type or an exterior derivative
`A¹ → A²`. Mathlib's `extDeriv` is for differential forms on normed spaces, not for a
manifold `X`. Thus

`IsHarmonicOneForm α := d α = 0 ∧ d (*α) = 0`

cannot be written as a one-line wrapper over an existing manifold `extDeriv`. The
definition module needs either:

- a `SmoothCTwoForms X` container and `extDerivOneForm : SmoothCOneForms X → ...`, or
- an equivalent chart-local definition of closedness and holomorphy for 1-forms.

The second route may be smaller, but it must be tested against the existing `proj01`/`dbar`
conventions and the `ℂ`-versus-`ℝ` scalar structure.

### 1.5 The Hodge-star proposal is sound, but the decomposition is deep

For 1-forms on a complex curve, the Hodge star is conformally invariant and is given by
the complex structure:

`*α = -α ∘ J`

with the usual sign convention. The metric-free formula is appropriate, and the existing
`mulI = J` and `proj01` material is the natural starting point. However:

- `SmoothCOneForms` is currently only a real vector space in Kirov's setup. The
  complex-linear statement `HarmonicOneForms X ≃ₗ[ℂ] HolomorphicOneForms X` needs a
  deliberate complex-structure/module layer;
- proving `harmonicSplitEquiv` and `hodgeDecomp` is Hodge theory, not a definitional
  consequence. It requires harmonic representatives, elliptic regularity or an equivalent
  analytic theorem, and a de Rham comparison.

The `hodgeStar` definition is a good early target. The decomposition is a Phase 3 target.

### 1.6 Remaining axioms and `sorry`s are not discharged by definitions

`Existing.md` records that `jacobian-challenge` still has:

- `AX_PeriodCycleBasis`;
- `intersectionForm`, `AX_IntersectionForm_alternating`, `AX_IntersectionForm_perfect`;
- `AX_PluckerFormula`, `AX_PlaneCurveAffine_connected`, `AX_torus_uniformization`;
- `sorry` in `RiemannRochAnchor.lean` and Kirov's `abelJacobi_twoPoint_ne_zero`.

Introducing `hodgeStar` and `IsHarmonicOneForm` does not remove these axioms. The period
cycle basis and perfect intersection form require serious topology/Hodge theory; any
claim that they fall out of `∫ α ∧ β` should be treated as a Phase 3 research target.

### 1.7 Naming: `lurothSemigroup` versus the Weierstrass semigroup

The proposed definition

`{ n | ∃ f, (∀ q ≠ p, 0 ≤ ord_q f) ∧ ord_p f = -(n : ℤ) }`

is the standard Weierstrass semigroup `H(p)` of pole orders at a single point. The plan
should use `weierstrassSemigroup` and `weierstrassGaps` as the primary names unless the
intended Gunning "Lüroth semigroup" is checked to be the same object; if it is the same
object in the source, record the synonym explicitly rather than carrying two definitions.
A separate `lurothSemigroup` should only be added after that check.

The proposed `IsHyperelliptic := ∃ p, 2 ∈ weierstrassSemigroup X p` should be stated with
the usual genus restriction (usually `genus X ≥ 2`) and proved equivalent to the
existence of a degree-2 meromorphic function; for genus 0 and 1 the naive statement is
not the standard "hyperelliptic" convention.

### 1.8 Universal covers are not in Mathlib

Mathlib has the topological covering-map API (`IsCoveringMap`, `IsCoveringMapOn`) and a
deck-transformation group `deck p` (`Mathlib/Topology/Covering/Deck.lean`). It does not
provide a universal-cover construction. A structure

`UniversalCover X := (X̃, π, IsCoveringMap π, SimplyConnectedSpace X̃)`

is easy to state, and deck transformations can be attached using `deck π`, but proving
existence for every compact Riemann surface is a separate topological project. Existing
`jacobian-challenge` material (`deckMulEquivPi1`, `pi1EquivFiber`, monodromy) can be
ported for quotient coverings, but it is not a universal-cover existence theorem.

## 2. Recommended architecture

Work in `lean/Reserve/RiemannSurface/` and use namespace `RiemannSurface` with
sub-namespaces (`Sheaf`, `LineBundle`, `Hodge`, `Weierstrass`, `Covering`). Keep the
existing convention: `X` is a type with the required topological/charted/manifold
instances; do not introduce a bundled `RiemannSurface` structure merely to restate them.

Proposed module split (names are provisional):

| module | role |
|---|---|
| `Basic.lean` | shared abbreviations/instances, bridges to `Place ℂ F`, `MeroField`/`MeromorphicFunctionField` vocabulary, no new mathematics |
| `Compat/` | thin adaptations of selected `jacobian-challenge`/Kirov declarations to Mathlib `v4.34.0` |
| `Sheaves.lean` | `AbSheaf`, finite cover, Čech cochains/differentials, `CechH0`, `CechH1`; instances `O_X`, `O_X^*`, `OmegaD`, `Omega¹`, `Mero` |
| `SixTerm.lean` | `ShortExactSheafSeq`, `sixTermExactSeq` for the divisor sequence |
| `LineBundles.lean` | `HolomorphicLineBundle`, `LineBundleClass`, `AnalyticPic`, `bundleOfDivisor`; exponential-sequence and `chernClass` later |
| `Hodge.lean` | `hodgeStar`, `IsHarmonicOneForm`, `HarmonicOneForms`; two-form/exterior-derivative prerequisites |
| `Weierstrass.lean` | `weierstrassSemigroup`, `weierstrassGaps`, Weierstrass-point and hyperelliptic predicates |
| `Covering.lean` | `UniversalCover` structure, deck action, monodromy bridge; existence deferred |
| `RiemannExistence.lean` | target statements and conditional reductions for the analytic-to-algebraic bridge; no claimed proof early |

`Existing.md` is a catalogue, not an import list. Every module above should import only
the material it actually uses. Development should be verified module by module with
timeouts; do not run a full tree build without explicit permission.

## 3. Phased plan

### Phase 0 — source adaptation and vocabulary

Goal: make the selected `jacobian-challenge`/Kirov material available in the port.

Work:

- port a thin compatibility layer for the definitions needed by the first modules:
  `SmoothCFunctions`, `SmoothCOneForms`, `differential`, `proj01`/`dbar`,
  `FiniteFamily`/`FiniteCover`/`MGerm`, the `CechComplex` pattern,
  `LineSystem`/`RiemannRochSpace`, and the covering/monodromy API;
- align names with Mathlib `v4.34.0` and the port's existing `FLTForHuman` vocabulary;
- keep `jacobian-challenge` as a reference only; do not add it as a Lake dependency;
- record which target declarations are adapted, which are stated conditionally, and which
  still point to an axiom/`sorry` in the source.

Deliverable: a compiling `Compat/` layer and `Basic.lean` with no new hard theorems. This
is a prerequisite for all later phases.

### Phase 1 — safe definitions

Goal: introduce the definitions that organize the catalogue without claiming the deep
theorems.

Targets:

- `Sheaves.lean`:
  - `AbSheaf X` with sections on `Opens X`, restriction maps, identity/composition, and
    gluing; additive notation for the cohomology API, with `O_X^*` represented via
    `Additive` or a parallel multiplicative sheaf API;
  - a finite-cover Čech complex `Cochain0/1/2`, `cechDelta0/1`, `CechH0`, `CechH1`;
  - instances for `O_X`, `O_X^*`, `OmegaD`, `Ω¹`, `Mero`;
  - no direct-limit `SheafH1` in the first cut; use finite/good covers, matching
    Kirov's `FiniteCover`/`ChartDiskCover` machinery.
- `LineBundles.lean`:
  - `HolomorphicLineBundle X` as a cover plus a 1-cocycle in `O_X^*` on overlaps
    satisfying the triple-overlap cocycle identity;
  - `LineBundleClass X` as the Čech `H¹` of `O_X^*` for a fixed good cover, or as a
    structure carrying the cover explicitly until independence is proved;
  - `AnalyticPic X` only as a provisional name for that class group.
- `Hodge.lean`:
  - `hodgeStar : SmoothCOneForms X →ₗ[ℝ] SmoothCOneForms X` via the complex structure
    (`*α = -α ∘ J`), with the sign convention tested on local `dz`/`d\bar z` forms;
  - basic algebraic laws (`*` is an involution up to sign, commutes with the complex
    scalar structure in the appropriate sense, maps `(1,0)` to `(1,0)` up to a scalar);
  - hold `IsHarmonicOneForm` until `SmoothCTwoForms`/`extDerivOneForm` or an equivalent
    chart-local closure definition is in place.
- `Weierstrass.lean`:
  - `weierstrassSemigroup X p : AddSubmonoid ℕ` with the pole-order definition;
  - `weierstrassGaps X p`, `IsWeierstrassPoint`, `IsHyperelliptic` as definitions;
  - no gap-count theorem yet.
- `Covering.lean`:
  - `UniversalCover X` as a structure carrying `X̃`, `π`, the covering-map proof and
    simple connectedness;
  - `deck` action via Mathlib's `deck π`;
  - existence is not part of the definition module.

Deliverable: definition modules with no new axioms and minimal proofs; theorem
statements may be left for Phase 2.

### Phase 2 — medium-risk theorems from existing proofs

Goal: prove the concrete results that are close to existing Kirov/Layer-3/FLTForHuman
material.

Targets, in recommended order:

1. `SixTerm.lean`: the concrete six-term sequence
   `0 → O_X(D) → O_X(D+P) → C_P → 0`
   and its exactness/Euler-characteristic consequences, adapted from
   `SkyscraperLES`/`CohomologyLESData`. A general `ShortExactSheafSeq` LES can remain
   an interface, with the concrete divisor sequence as the first instance.
2. `LineBundles.lean`: `bundleOfDivisor` via local defining functions on a good cover,
   and the comparison between the cocycle class group and the divisor class group;
   this is the first point where the general `CechH1` layer pays for itself.
3. `Weierstrass.lean`: the basic gap facts that follow from Riemann–Roch (finiteness of
   gaps, `2g ∈ H(p)`, the `g`-gap statement if the existing RR/Serre chain is available);
   mark dependencies on any still-axiomatic RR input.
4. `Hodge.lean`: holomorphic 1-forms are harmonic for the metric-free star; local
   `(1,0)`/`(0,1)` decomposition; no Hodge decomposition theorem.
5. `Covering.lean`: port `deckMulEquivPi1`, monodromy, and the quotient-cover results;
   prove universal-cover existence only if the required topology is developed or
   isolated as a separate target.

Deliverable: concrete theorem modules with source dependencies and remaining assumptions
listed explicitly.

### Phase 3 — hard analytic targets

These are research-scale targets; they should be stated early but not used as prerequisites
for Phase 1–2 modules.

- **Hodge decomposition and de Rham comparison.** Build 2-forms, the exterior derivative,
  de Rham cohomology, harmonic representatives, and prove
  `H^1_dR(X,ℂ) ≃ H^{1,0}(X) ⊕ H^{0,1}(X)` and
  `HarmonicOneForms X ≃ₗ[ℂ] HolomorphicOneForms X`.
- **Period cycle basis and intersection form.** Use the Hodge/period theory to revisit
  `AX_PeriodCycleBasis` and the intersection-form axioms. Do not assume these are
  discharged by the definitions alone.
- **Analytic Riemann existence.** Build a field of meromorphic functions on `X`, prove
  it is a one-variable function field over `ℂ`, and relate `X` to `Place ℂ F`; this is
  the analytic-to-algebraic bridge. The current `MeroField`/`MeromorphicFunctionField`
  types are only the starting vocabulary, not the field.
- **Gunning's cohomological Picard/Jacobian comparison.** Exponential sequence,
  `chernClass`, `AnalyticPic0 X ≃ Jacobian X`, and the comparison with the existing
  `FLTForHuman` period-lattice uniformization. This needs the sheaf cohomology and Hodge
  inputs to be in place first.
- **Universal cover existence.** Construct a universal cover for a compact Riemann
  surface (or prove that the existing quotient-cover/monodromy machinery supplies it in
  the cases needed), and identify the period lattice/H¹ with the deck group where useful.

## 4. Feasibility summary

| proposed target | verdict | notes |
|---|---|---|
| `AbSheaf`, finite-cover `CechH0/H1` | medium | Kirov's `CechComplex` already implements the pattern for `OmegaD`; generalizing it is genuine work, especially multiplicative `O_X^*` and gluing |
| direct-limit `SheafH1` | hard | refinement/independence of good covers is not in the existing port; avoid for the first cut |
| `ShortExactSheafSeq`/general LES | medium/hard | concrete divisor sequence is close to `SkyscraperLES`/`CohomologyLESData`; general sheaf LES is much larger |
| `UniversalCover` structure | low | data structure is easy; Mathlib has covering maps and `deck`, not universal-cover existence |
| universal-cover existence | hard | needs topology of covering spaces/local simple connectedness; no existing theorem in Mathlib |
| `hodgeStar` | low/medium | metric-free formula is sound on 1-forms; check conventions and the real/complex vector-space structure |
| `IsHarmonicOneForm` | medium | needs a 2-form/exterior-derivative layer or an equivalent chart-local definition |
| `harmonicSplitEquiv`, `hodgeDecomp` | hard | Hodge theory/de Rham theorem, not a definitional consequence |
| `RiemannExistenceData`, `analyticFunctionField` | very hard | Riemann existence; current meromorphic types are not yet a field and finite generation/identification is missing |
| discharging `AX_PeriodCycleBasis`/intersection axioms | hard | requires Hodge/period/topology; not solved by definitions |
| `HolomorphicLineBundle` cocycles | medium | definitions are standard; gluing and group structure over a cover are the work |
| `LineBundleClass`/`AnalyticPic` | medium | depends on finite-cover `CechH1` and multiplicative `O_X^*` |
| `bundleOfDivisor` | medium | local defining functions and cocycle comparison; feasible once the line-bundle layer exists |
| `chernClass`/exponential sequence | hard | needs H²/degree or an equivalent analytic identification; not a first module |
| `NormalizedPeriodMatrix`/theta packaging | low for packaging | `tauMatrix`/`tauSiegel` exist in jacobian-challenge; `RiemannTheta` is only a definition, not analytic theory |
| `weierstrassSemigroup`/gaps | low for definitions, medium for gap theorems | rename from "Lüroth"; check genus hypotheses for `IsHyperelliptic` |
| `AnalyticPic0 X ≃ Jacobian X` | hard | Gunning/cohomological uniformization; requires several earlier phases |

## 5. Recommended first step

1. Execute Phase 0 narrowly: port only the Kirov/Kirov-Dolbeault and covering
   declarations needed by the first definition modules. Do not attempt a full port of
   `jacobian-challenge`.
2. Write `Sheaves.lean` first: finite-cover `AbSheaf`/`CechH0`/`CechH1` and the
   `O_X`, `O_X^*`, `OmegaD`, `Omega¹`, `Mero` instances. This unblocks line bundles and
   the six-term sequence.
3. In parallel, write `Hodge.lean` with only `hodgeStar` and its algebraic laws (and,
   if the two-form layer is accepted as part of the same cut, the harmonic-form
   definition). Do not include `hodgeDecomp` in the first cut.
4. Write `Weierstrass.lean` as a small independent module for the semigroup/gap
   definitions; keep the gap theorem conditional on the existing Riemann–Roch API.
5. Defer `RiemannExistence.lean`, `AnalyticPic0 ≃ Jacobian`, universal-cover existence,
   and the discharge of the period/intersection axioms to explicit Phase 3 targets.

If only one module is started, start with `Sheaves.lean` (finite-cover Čech layer). It is
the common dependency of `LineBundles.lean` and `SixTerm.lean`. `Hodge.lean` is a
smaller parallel win, but it does not unblock the line-bundle/Picard/Jacobian side.

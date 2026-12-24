# TOPIC — feasibility of building the ffg argument on the `ℙ¹` `SL₂`-action

**Status (2026-12-23): scoping note, with the low-risk work packages landed.**
Follow-up 4.2 (the algebraic action API) has landed in
`Modular/Algebra/ProjectiveLine.lean` and
`Modular/Algebra/BorelQuotient.lean`. WP-A (transport to `PrimCosetRep`) and
WP-D (an in-place orbit-stabilizer sanity lemma in the ffg capstone) have also
landed. This file scopes whether and how the function-field generation (`ffg`)
modules can use the action beyond that.

**Editing rule for this topic.** The ffg modules stay where they are. Any
pursued work is an **in-place refactor** under
`FLTForHuman/ModularCurve/FunctionFieldGeneration/` and its existing consumers;
this note does not propose moving or renaming any ffg module.

## 1. What has landed (Follow-up 4.2)

### In `Modular/Algebra/ProjectiveLine.lean`

For any commutative ring `R`:

* `isUnimodularRow_mulVec`: `SL₂(R)` preserves unimodular pairs;
* `UnimodularRow.smul`: left matrix-vector multiplication on pairs;
* `instMulActionProjectiveLine`:
  `MulAction (SL₂(R)) (ProjectiveLine R)`;
* `ProjectiveLine.smul_mk`: `g • ⟦v⟧ = ⟦g • v⟧`;
* `ProjectiveLine.map_smul`: naturality in the ring:
  `ProjectiveLine.map f (g • q) = (Matrix.SpecialLinearGroup.map f g) • ProjectiveLine.map f q`.

The implementation uses the concrete column formula
`(x, y) ↦ (g₀₀ x + g₀₁ y, g₁₀ x + g₁₁ y)`, matching the first column of `g * A`
under the Borel-quotient equivalence. `ProjectiveLine` was made an `abbrev`
(originally a `def`) so the `SMul` instance is found by typeclass search in the
common `g • (⟦v⟧ : ProjectiveLine R)` form without any linter suppression.

### In `Modular/Algebra/BorelQuotient.lean`

* `borelQuotientEquivProjectiveLine_smul`:
  `borelQuotientEquivProjectiveLine R (g • q) =
    g • borelQuotientEquivProjectiveLine R q`;
* `instIsPretransitiveProjectiveLine`:
  `SL₂(R)` acts pretransitively on `ProjectiveLine R`;
* `stabilizer_pointInf`:
  `MulAction.stabilizer (SL₂(R)) (firstColumnClass 1) = borel R`;
* `instMulActionSL2IntProjectiveLine`: the `SL₂(ℤ)`-action on
  `ProjectiveLine (ZMod N)` obtained by composing with reduction modulo `N`;
* `quotientEquivOfEq_smul` and `quotientComapEquiv_smul`: equivariance of the
  two quotient-transport equivalences used by the `Γ₀(N)` construction;
* `gamma0QuotientEquivProjectiveLine_smul`:
  equivariance of the explicit
  `SL₂(ℤ) ⧸ Γ₀(N) ≃ ProjectiveLine (ZMod N)`;
* `instIsPretransitiveSL2IntProjectiveLine`: pretransitivity of the induced
  `SL₂(ℤ)`-action on `ProjectiveLine (ZMod N)`, via `sl2_surj`;
* `stabilizer_pointInf_int`:
  `MulAction.stabilizer (SL₂(ℤ)) (firstColumnClass 1) = Γ₀(N)`.

### In `Modular/Algebra/PrimCosetReps.lean` (WP-A, landed)

* `instMulActionPrimCosetRep`:
  `MulAction (SL₂(ℤ)) (PrimCosetRep N)`, transported from
  `SL₂(ℤ) ⧸ Γ₀(N)` across `primCosetRepsEquivGamma0Quotient`;
* `primCosetRepsEquivGamma0Quotient_smul` and
  `primCosetRepsEquivProjectiveLine_smul`: equivariance of both explicit
  equivalences.

This gives the coordinate-free notation `γ • t` for a Hermite triple `t`
without unpacking `nA`, `nB`, `nD`.

### In `ModularCurve/FunctionFieldGeneration/Capstone.lean` (WP-D, landed in place)

* `card_primCosetReps_eq_gamma0_index_via_orbit`:
  `(primCosetReps N).card = (Gamma0 N).index`, proved through
  `MulAction.index_stabilizer_of_transitive`, `stabilizer_pointInf_int`, and
  `primCosetRepsEquivProjectiveLine`.

This is an added sanity lemma only; the strong-induction proof of
`functionFieldGeneration` and the existing degree theorem are unchanged.

Immediate corollaries of the API:

```text
(SL₂(ℤ) ⧸ Γ₀(N)) ≃ ℙ¹(ℤ/N)             -- explicit, equivariant
(SL₂(ℤ) / Γ₀(N))-orbit of ⟦1⟧ = ℙ¹(ℤ/N)
|orbit| = [SL₂(ℤ) : Γ₀(N)] = ψ(N)
```

The last equality uses `MulAction.index_stabilizer_of_transitive` together with
`stabilizer_pointInf_int`, or equivalently the already-landed cardinality
corollaries in `Gamma0Index.lean`. No new arithmetic is needed for the degree
bookkeeping.

## 2. What ffg currently does (and why it does not already use this action)

The current unconditional route is in
`FLTForHuman/ModularCurve/FunctionFieldGeneration/`:

* `Capstone.lean` proves `functionFieldGeneration`,
  `finrank_adjoin_jqN_eq_dedekindPsi`, and `relfinrank_full_eq_dedekindPsi` by a
  strong induction `hall_all` over divisors of `N`; the two invariants are
  `Tight` (relative degree `ψ(N)`) and `Gen` (field generation).
* `DegreeStep.lean`, `Generation.lean`, `Generic/`, and `CharP/` supply the
  prime/prime-power steps.
* The irreducibility engine is
  `Polynomial.irreducible_of_transitive_ringAut` (from
  `FLTForHuman/FieldTheory/CommonRoot.lean`), currently fed by the cyclotomic
  `qTwistEquiv ζ` / `coeffMapEquiv τ` automorphisms of `LaurentSeries K`. It is
  a **cyclic-automorphism** criterion: it asks for one ring automorphism that
  cycles the roots of the polynomial (with one distinguished root outside the
  base field), not merely for an abstract transitive group action.
* `cosetTwoVarPoly` is defined in `ModularCurve/Defs/PrimCosetReps.lean` using
  `cosetConj`, which depends on `cosetSubst ζ a b` in `Defs/PhiGen.lean`
  (`q ↦ ζ ^ (a b) q ^ (a a)`), indexed by Hermite triples `(a, b, d)`.

Therefore the landed action is a clean **combinatorial** statement about the
index set. It is not yet an algebraic action on the roots of `cosetTwoVarPoly`.

## 3. Feasibility matrix

| Goal | Directly available from the action? | Assessment |
|---|---|---|
| `PrimCosetRep N` and `ℙ¹(ℤ/N)` have the same cardinality `ψ(N)` | Yes, via the existing explicit equiv and cardinality corollaries | **Done / low risk** |
| `SL₂(ℤ)` acts transitively on `ℙ¹(ℤ/N)` | Yes: `instIsPretransitiveSL2IntProjectiveLine` | **Done / low risk** |
| Stabilizer of the base point `⟦1⟧` is `Γ₀(N)` | Yes: `stabilizer_pointInf_int` | **Done / low risk** |
| Orbit-stabilizer gives the index `[SL₂(ℤ) : Γ₀(N)] = orbcard` | Yes: `MulAction.index_stabilizer_of_transitive` | **Done / low risk** |
| Transport the action to `PrimCosetRep N` | Yes, via `primCosetRepsEquivGamma0Quotient` | **Small follow-on** (not yet an instance) |
| An invariant factor of `cosetTwoVarPoly` vanishing at one conjugate vanishes at all | **No** | Missing an algebraic action on roots |
| `cosetTwoVarPoly` is irreducible over `ℂ(j)` | **No, not directly** | Missing bridge to `irreducible_of_transitive_ringAut` |
| Replace the strong-induction ffg capstone by a short orbit argument | **No** | New analytic/Galois bridge required; high risk |

### The missing bridge, precisely

To turn transitivity on `primCosetReps N` into irreducibility of
`cosetTwoVarPoly ζ N J`, one needs at least:

1. A family of ring/field automorphisms of the relevant coefficient field or of
   its Galois closure that acts on the roots `cosetConj ζ J t` as a permutation
   of the index set.
2. A proof that this action is compatible with
   `primCosetRepsEquivGamma0Quotient` (the Hermite/coset identification) and
   with the `SL₂(ℤ)` action on `ℙ¹(ℤ/N)` from this topic.
3. A statement that the root set of `cosetTwoVarPoly ζ N J` is exactly the
   orbit of one root (and, for the current irreducibility engine, either a
   cyclic generator of that orbit or a general transitive-group irreducibility
   criterion).
4. A proof that the chosen base root lies outside the base field `ℂ(j)`, or the
   corresponding irreducibility argument.

None of these four items follows from the landed `MulAction` alone. In
particular:

* `cosetConj ζ J (a,b,d)` is a q-expansion substitution. An arbitrary element
  of `SL₂(ℤ) ⧸ Γ₀(N)` changes the Hermite triple by Hermite reduction, and the
  resulting transformation of `(a,b,d)` is not a single `qTwist` of the shape
  already used in `DegreeStep`. There is no lemma relating
  `cosetConj ζ J (g • t)` to a known ring automorphism.
* `SL₂(ℤ)` acts on the fibre/coset space, not by automorphisms of the base
  field `ℂ(j)` fixing `j`. The action relevant to irreducibility of the
  modular polynomial is monodromy/Galois action on the covering
  `X₀(N) → X(1)`; realizing it as field automorphisms requires analytic
  continuation or a Galois-theoretic construction outside the present algebraic
  layer.
* `irreducible_of_transitive_ringAut` is a one-cycle criterion. Even if the
  `SL₂(ℤ)`-action were upgraded to a transitive automorphism action, one would
  still need either a single cyclic automorphism cycling the roots or a
  different irreducibility lemma for general transitive actions.

## 4. What is realistically reusable in ffg

### Low-risk, useful immediately (landed)

* Use `stabilizer_pointInf_int` and
  `MulAction.index_stabilizer_of_transitive` as a conceptual certificate for the
  index `[SL₂(ℤ) : Γ₀(N)] = ψ(N)` and for the equality of the orbit with
  `primCosetReps N` through `primCosetRepsEquivGamma0Quotient`.
* Use `gamma0QuotientEquivProjectiveLine_smul` to state future root-permutation
  lemmas in terms of `primCosetRep N` rather than raw Hermite triples.
* WP-A: the transported action on `PrimCosetRep N` and its equivariance lemmas
  are now in `PrimCosetReps.lean`.
* WP-D: `card_primCosetReps_eq_gamma0_index_via_orbit` is now in
  `FunctionFieldGeneration/Capstone.lean`, in place.

### Medium/high-risk, only if a new bridge is built

* A new ffg-side lemma package relating Hermite triples, `cosetConj`, and a field
  automorphism. The natural place is an **in-place** addition under
  `FLTForHuman/ModularCurve/FunctionFieldGeneration/` (or `Defs/PhiGen.lean`),
  not a move.
* Replacing the existing strong-induction capstone with an orbit-stabilizer
  argument is **not recommended** until the root-action bridge is available.
  The current capstone is unconditional and tested; the action API is valuable
  as structural vocabulary and for degree/index bookkeeping, not as a drop-in
  replacement for the proof of function field generation.

## 5. Recommended work packages

1. **WP-A (landed, algebra layer):** `MulAction (SL₂(ℤ)) (PrimCosetRep N)` is
   transported from the quotient action across
   `primCosetRepsEquivGamma0Quotient`, together with equivariance of both
   `PrimCosetRep` equivalences. No ffg changes were needed.
2. **WP-B (exploratory, in place):** prove or refute the existence of a natural
   map from `SL₂(ℤ)` to automorphisms of the Galois closure of
   `ℂ(X₀(N)) / ℂ(j)` compatible with `cosetConj`. If it exists, state the
   root-orbit theorem in `FunctionFieldGeneration` in place.
3. **WP-C (only after WP-B):** decide whether to use
   `irreducible_of_transitive_ringAut` with a cyclic monodromy element, or add a
   general transitive-ring-automorphism irreducibility lemma in
   `FLTForHuman/FieldTheory/CommonRoot.lean`.
4. **WP-D (landed, in place):** `card_primCosetReps_eq_gamma0_index_via_orbit`
   computes `|primCosetReps N|` through
   `MulAction.index_stabilizer_of_transitive` and
   `primCosetRepsEquivProjectiveLine`, documenting the orbit/stabilizer view
   without changing the capstone proof. The lemma lives in
   `FunctionFieldGeneration/Capstone.lean`; no ffg module was moved.

## 6. Verdict

* **Follow-up 4.2 is feasible and landed** in the pure algebra layer.
* **WP-A and WP-D are landed** as the immediately useful structural tools.
* **The remaining ffg argument is not currently feasible from the action alone.** The
  action gives the right index-set combinatorics (transitivity, stabilizer,
  orbit size) but not the algebraic root-action bridge needed for
  irreducibility or field generation. Pursuing it is a new research/proof
  package (WP-B/WP-C), with in-place edits to existing ffg modules if it
  succeeds; it is not a mechanical refactor of the current strong-induction
  proof.
* Keep the current `FunctionFieldGeneration` files where they are and preserve
  their strong-induction capstone until WP-B supplies the bridge.

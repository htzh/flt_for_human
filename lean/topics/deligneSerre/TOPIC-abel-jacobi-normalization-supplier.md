# The normalization supplier: the frame, and what supplies it

**Status: settled (2026-12-04).** The frame is a proved object, the reserve interface is retargeted onto
it, and the route question is answered in
[TOPIC-abel-jacobi-port-structure.md](../TOPIC-abel-jacobi-port-structure.md). This note records the
supplier: what the frame is, what supplies it, and what the interface around it had wrong.

The mathematical background is [math/032](../../../math/032-abel-jacobi-interface.md) §3.13 (the analytic
input stated exactly) and §6.6 (the two presentations of `Pic⁰`). Pin references are
`anthropics/fermats-last-theorem@aa2d8b3`.

## 0. The settled answer, in five points

1. **The interface's only input is the field datum.** `F` is a one-variable function field over `ℂ`: a
   transcendental generator whose intermediate field has finite degree. From that datum one derives the
   curve axioms, the existence of a canonical divisor, and the compact connected Riemann surface of places
   with its charts and order dictionary. Nothing topological is an input; there is no chart hypothesis
   anywhere in the interface.
2. **The analytic package is the frame** at a base point `P₀` and a finite set `S`: `2g` loops avoiding
   `S ∪ {P₀}` with first-kind generation, third-kind generation with the `2πi` residue correction,
   isotropy, and the bilinear relation at `P₀` up to a period.
3. **The supplier is the pin's reciprocity** — the cell dissection with Stokes on the cut surface —
   ported, and the conversion of its five clauses into the frame's five fields is proved.
4. **The frame is not needed for the arithmetic.** Torsion, divisibility, finiteness, cotangent
   faithfulness and the Weil pairing all have algebraic proofs from `Pic⁰` as an abelian variety. The
   frame — and with it the analytic presentation `Pic⁰ ≅ V*/Λ` — is needed for the presentation
   statements `(U)`, `(M)`, and for the criterion `(Ab)`, which compares the two descriptions.
5. **What remains is the A-side**: the modular mouth's analytic engine, GAGA, the correspondence
   identity, the `XH` bridge, and the third-kind existence from Riemann–Roch. Nothing on the analytic
   side is owed.

## 1. What the frame is

Fix `P₀ ∈ X` and a finite `S ⊂ X`. A **frame** at `(P₀, S)` is loops `A_1 … A_g, B_1 … B_g`, all avoiding
`S ∪ {P₀}`, such that

```text
(i)   every loop period of a holomorphic form is an integral combination of the 2g frame periods;
(ii)  every loop avoiding S, and every form holomorphic off S with at worst simple poles, has its
      period given by *the same* integral combination of the frame periods plus 2πi times the
      residues of the form in S — the integer coefficients being the same for all such forms;
(iii) the frame's period vectors of holomorphic forms are isotropic (Riemann's first relation);
(iv)  the bilinear relation holds at P₀: the symplectic pairing of the frame's period vector with the
      period vector of a third-kind form is 2πi times its Abel–Jacobi value, up to a period.
```

Each clause is used once in the normalization proof, and none is decorative: (i) and (ii) are what pass
from the frame's `2g` loops to an *arbitrary* loop; (iii), together with the positivity of the period
pairing, makes the period vectors of holomorphic forms a Lagrangian subspace; (iv) is the only place
where the analytic periods and the algebraic divisor are compared. Lattice membership as an integral
combination, and spanning of the dual, are **theorems** of the frame, not fields, and the coordinate step
is span induction along the definition of the lattice: deriving coordinates from finite generation would
be circular, since finite generation of `Λ` is itself a consequence of the converse.

## 2. What supplies it

The pin's `exists_loops_pathIntegral_reciprocity`. Its five clauses are the frame's five fields.

| pin clause | frame field | the conversion |
|---|---|---|
| loops avoiding `S` and `P₀` | avoidance | verbatim |
| first-kind generation | generation of first-kind periods | the definitions of the period functionals are the clause's own integrals, so the step is a rewriting |
| third-kind generation with residues | generation of third-kind periods | likewise: the third-kind predicate unfolds to the clause's two order hypotheses, and the residue coefficient is the clause's residue reading |
| isotropy | isotropy | the symplectic pairing is the clause's sum |
| bilinear in basis coordinates | the bilinear field | **the one conversion**: the clause is stated at the `2g` basis elements, the frame states it for every holomorphic form. The correction is put into the period lattice by the span of the frame's own loops — never through lattice membership, which would be circular — and the identity is extended off the basis by linearity |

The frame's index is a basis of the first-kind space, finite-dimensional by Riemann–Roch
(`dim H⁰(X,Ω¹) = g`). The frame's derived facts then need real nondegeneracy of the period lattice, which
is the maximum-modulus argument in coordinate form, transferred to the basis-free statement through the
coordinate map of a basis.

## 3. What the interface had wrong

The reserve's Abel–Jacobi interface was stated under eight instance premises: a topology, charts, a
manifold structure, compactness, Hausdorffness, connectedness, a class bundling three algebraic facts, and
a chart-reading hypothesis. Two things were wrong, and both are mathematical.

* **The seven topological premises are one construction, not seven inputs.** They are the projections of a
  single chart datum that exists as a theorem from the field datum. A consumer cannot supply them except
  by reconstructing the surface — and the statements quantified over an arbitrary charted structure, so
  the reconstruction silently fixed a choice that the statements did not report.
* **The algebraic bundle was indexed by the topology it was supposed to produce.** All three of its fields
  are algebraic; over `ℂ`, which is perfect, the curve axioms follow from a transcendental generator, and
  canonical divisors follow from the curve axioms. Keeping them as a hypothesis made the algebraic input
  depend on the structure it should have produced.

The calculus rows inherited the defect: three of the four were stated from regularity alone, without the
chart reading in scope, so they were under-hypothesised, not merely unproved. With the surface
constructed, all four are corollaries of the ported laws, and the chart-reading hypothesis is an instance
at the constructed surface.

## 4. The delivery

| module | subject |
|---|---|
| `AlgebraicCurve/AbelJacobi/Surface.lean` | the field datum, the three instances it derives, the surface and its instances, the integral's calculus, the period vocabulary |
| `…/PeriodLatticeReal.lean` | a basis of the first-kind space, the coordinate presentation of the lattice, real nondegeneracy in basis-free form |
| `…/Frame.lean` | the frame; lattice coordinates from first-kind generation |
| `…/FrameExistence.lean` | the frame exists; spanning of the dual; injectivity of the period map |
| `…/Normalization.lean` | the normalization theorem: `AJ(D) ∈ Λ` gives a first-kind correction whose every period is in `2πiℤ` |

All five are `sorry`-free and axiom-clean over the field datum. The reserve's Abel–Jacobi modules import
them: `Normalization.lean` keeps only the base-point-change adapter, and every interface row the port now
proves — the frame, its derived facts, real nondegeneracy, the normalization — is a one-line reference or
a deleted duplicate. What survives in the reserve as `sorry` is the A-side list.

## 5. Do not re-litigate

* **The base point is fixed.** The bilinear relation is stated at `P₀` and the loops avoid it. The
  universal statement is an adapter through `AJ_{P₀′}(D) − AJ_{P₀}(D) ∈ Λ` for `deg D = 0`, not a
  strengthening that comes free.
* **Do not add lattice membership or spanning of the dual as frame fields.** Both are consequences; the
  coordinate step must run by span induction from generation, never from finite generation.
* **The surface is constructed.** A chart datum is not a consumer-supplied input, and no statement of the
  interface may assume one.
* **The arithmetic does not need the frame.** Routing the torsion or pairing rows through the period torus
  spends analysis the algebraic theory does not need.

## 6. Two deferred choices, and one decision taken

Two pieces of the delivery are *proved mathematics that the project does not use*. They are recorded
here so that neither is promoted or deleted by reflex.

**Decision: the base-point adapter stays in `Reserve`.** `Reserve/AbelJacobi/Normalization.lean` now
holds one theorem, `abelJacobi_sub_basepoint`: for a divisor of degree zero, moving the base point moves
the Abel–Jacobi functional by a period. It is real mathematics — it is exactly what the fixed-basepoint
bilinear relation needs to become a universal statement — and nothing in the tree calls it, since the
frame is fixed at `P₀` and the normalization theorem is stated there. That is what `Reserve` is for:
the repository's own rule is that *deferred API which has been ported and verified lives in `Reserve/`,
not in the carry-forward register*. So it stays, and a later pass that wants the universal-basepoint
frame takes it from there rather than re-deriving it; it is **not** to be promoted into the port
without a consumer, and not deleted as "unused", because the proof is the only one of that statement.

**Deferred refactor: the transverse period map.** The Lagrangian step of the normalization —
the period map `Φ : H⁰(Ω¹) → ℂ^{2g}`, its transpose `Φᵀ : ℂ^{2g} → H⁰(Ω¹)*`, and
`range Φ = ker Φᵀ` — is proved inside `AbelJacobi/Normalization.lean`, where it is `private` and
occupies roughly the block from `vecPair` to the end of `exists_firstKind_of_vecPair_eq_zero`
(≈350 lines including its coordinate scaffolding). It is not a normalization fact: it uses only the
frame's `isotropic` field, `span_dual` and the frame's index, and its two halves are exactly the two
theorems the frame layer already exports (`span_dual` is the transpose being onto,
`periodMap_injective` is `Φ` being injective).

Promoting it would mean: a light module between `Frame` and `FrameExistence` — `Frame` and
`PeriodLatticeReal` are all it needs, and it must not import `Reciprocity`, so that the frame's linear
algebra is usable without the cell dissection — carrying `Φ`, `Φᵀ`, `range Φ = ker Φᵀ`, the corollary
"a coordinate vector orthogonal to every period vector is a period vector", and (moved there from
`FrameExistence`) `span_dual` and `periodMap_injective` as its two halves. Two design points would have
to be settled first: the *public shape*, since `⊆` is isotropy and `⊇` is the Lagrangian property, so
the coordinate statement may want a functional companion stated through `symplecticPair`; and the *sign
convention*, since the frame's isotropy field and the coordinate pairing currently differ by a sign and
the bridge should be public and single.

**Trigger.** Not scheduled. It is either taken when a real consumer appears — the reserve's interface
wanting to state Riemann's relations without importing the frame's existence proof; the A-side modular
analogue ("the segment periods span the dual") wanting the shared linear-algebra form; any second
consumer of the Lagrangian step — or left where it is, since the normalization is proved either way. It
is a refactor for clarity, not owed mathematics.

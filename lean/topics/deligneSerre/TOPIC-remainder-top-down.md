# The remainder, top-down — what the D–S port still owes

**Status: rewritten 2026-11-30, now that the wall-free shelf is empty.** Every demanded row still outstanding
is held by one of two decisions: the prunable complex-analytic subject (`R_DS`), or the `XMult`/`TateCurve`
column. This note is only about that remainder — what is left, how the pieces depend on each other, what each
decision costs and buys, and how far the port goes while both stay deferred.

Companions: [../PORTING-DeligneSerre.md](../PORTING-DeligneSerre.md) §2/§7 (the frontier and the two gates),
[TOPIC-scoping-a-ds-set.md](TOPIC-scoping-a-ds-set.md) (how a set is cut once a gap is opened),
[PRUNABLE-complex-analytic.md](PRUNABLE-complex-analytic.md) (the excluded subject).

Every figure is the pin's (`anthropics/fermats-last-theorem@aa2d8b3`) read through `tools/deps` on the port's
`mathlib v4.34.0` tree. §5 lists what the instruments do **not** see; several of those caveats decide how to
read the tables below.

## 0. The read, and the one number

```bash
cd tools/deps
python3 frontier.py --ds --list --top 0 --json > build/needed.json
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0
python3 ds_prunable.py
```

| quantity | read |
|---|---:|
| target cone (the head's closure) | 2,103 nodes / 982,173 |
| demand `needed` | **58 nodes / 32,895** |
| of it, ready to port | **0** |
| withheld from the ready list (own proof cites an unported `R_DS` premise) | 6 |
| leaves (no premises; both are the `XMult` column) | 2 |
| avoided subject `R_DS`, unported | 140 nodes / 74,620 |
| `R_DS` as a subject | 205 / 107,257 |
| of it, inside the D–S cone | 44 / 30,570 |

**Zero ready rows.** That is the situation this note describes: the port has no wall-free shelf left to
spend, so the next move is a decision rather than a set — and, because both decisions are priced from
closure graphs that describe the pin's packaging rather than the mathematics, a study before the
decision (§3.4, §4.1). The three numbers to keep straight are 58 / 32,895
(the demand), 31 / 13,818 (what the prune holds) and 36 / 22,537 (what `XMult` holds) — the two walls
overlap on 9 rows / 3,460, and their union is the whole demand.

By namespace, over the 58 rows:

| namespace | rows | silo |
|---|---:|---:|
| `ModularCurve` | 43 | 27,674 |
| `AlgebraicCurve` | 6 | 1,596 |
| `WeierstrassCurve` | 2 | 1,035 |
| `DeligneSerre` | 3 | 1,017 |
| `CuspForm` | 2 | 855 |
| `TateCurve` | 2 | 718 |

`ModularCurve` is the remainder, and it is not diffuse: §3 and §4 show that the two decisions sit inside it.

## 1. The shape: 8 roots, 23 levels, no wall

Resolving every demanded row against its *pin premises among the demanded rows* gives a DAG, not a shelf.
Longest-path level of each row:

| level | 0 | 1–3 | 4–8 | 9–13 | 14–19 | 20–22 |
|---|---:|---:|---:|---:|---:|---:|
| rows | 8 | 17 | 15 | 8 | 7 | 3 |
| silo | 2,688 | 9,579 | 11,848 | 5,269 | 2,494 | 1,017 |

Three consequences, and they are the whole of the cutting strategy:

1. **There is no wall to climb over by size.** The largest single level is 3,571 silo (level 2); the deepest
   is one row (level 22, the head).
2. **Parallelism is across the level-0 roots and inside a level, never across levels.** A row cannot start
   before its own premises are in the tree, so an order that spans levels is a *chain*, and its agent must
   be given the whole chain, not the top of it.
3. **The mass is not at the bottom.** The 8 roots are 2,688 silo — 8 % of the remainder; the ladder above
   them is 92 %. Opening a root is necessary and buys the root only.

All 8 roots, with what gates each — there is no free root left:

| silo | root | gate |
|---:|---|---|
| 817 | `ModularCurve.exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf` | prune (tier A) |
| 327 | `ModularCurve.moduleFinite_and_free_padicInt_tateModule_jH` | prune (tier B) |
| 322 | `AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero` | prune (tier C) |
| 283 | `ModularCurve.moduleFinite_padicInt_tateModule_jOne` | prune (tier B) |
| 126 | `AlgebraicCurve.Place.exists_natCast_dvd_ord_sub_single_sub_single_complex` | prune (tier C) |
| 95 | `AlgebraicCurve.Pic0.finite_torsion_of_isAlgClosed_of_charZero` | prune (tier C) |
| 471 | `TateCurve.point_mul_eq_add_of_norm_le_one` | `XMult` |
| 247 | `TateCurve.point_mul_eq_add_of_norm_eq_one` | `XMult` |

Six are prune-citing and two are behind `XMult`. The silo figures are per row, so two different rows can
carry the same one; the name is the key.

## 2. The head, and the one premise it still lacks

The head `DeligneSerre.exists_galoisRep_of_weightOne_qCoeff_hecke_eigen` (291, level 22) is a wrapper over
seven premises. Its only outstanding premise is the *residual* row, and that row is the top of a five-rung
chain:

```
291  exists_galoisRep_of_weightOne_qCoeff_hecke_eigen                                    level 22
271  …_of_weightOne_hecke_eigen  (the residual row)                                     level 21
455  DeligneSerre.exists_residual_galoisRep_charpoly_frobenius_eq_of_weightTwo_hecke_eigen    20
319  CuspForm.IsEigenformWith.exists_galoisRepAdic_charpoly_frobenius_eq_and_isUnramifiedAt    19
727  ModularCurve.exists_galoisRepAdic_charpoly_frobenius_of_heckeDiamondChar                 18
```

The 727-line row is where the automorphic spine, the ord-census ladder, the Tate-module rows and the
prunable subject all converge; below it the chain runs through the genus/ord-census ladder and ends at the
`TateCurve` roots:

```
727 → 121 → 308 → 267 → 689 → 789 → 1004 → 512 → 642 → 812 → 445 → 590
    → 1091(qTwist) → 919 → 471
```

(`1091(qTwist)` is `ModularCurve.exists_point_tateBase_qTwist_eq_add_of_isPrimitiveRoot`.) So **nothing at
level 15 or above can be cut while the prune decision of §3 stands** — levels 15–22 are all prune-held — and
the top of the ladder needs both decisions.

## 3. The prunable subject: the first decision

The prune (`--ds`) assumes the D–S column does not use the complex-analytic / path-integral / Abel–Jacobi /
`CellDissection` subject. That subject is 205 nodes / 107,257 lines; 140 / 74,620 of it is unported and
44 / 30,570 of it lies inside the D–S cone. The subject is **load-bearing on 42 % of the remainder** (`13,818 / 32,895`):

| quantity | rows | silo |
|---|---:|---:|
| rows whose own proof cites an `R_DS` premise | **6** | 1,970 |
| rows that depend on those, transitively | **31** of 58 | **13,818** |
| rows that are prune-free | **27** of 58 | 19,077 |
| of those, still reachable with the `XMult` wall also intact (§8) | **0** of 58 | 0 |

The six are not alike, and the difference decides the routes below. They are the whole consumer
side: two further rows cite the subject and are neither in the demand nor in the cone once the prune's
cut is applied (§0's 2,103 nodes), because the only rows citing them are pruned or below the pruned
set — `exists_pairedCellFamily` (the
dissection's existence, cited only by `exists_cellDissection`) and
`Pic0.natCard_torsion_prime_eq_pow_genus` (the `p`-torsion count under the pruned hub) — so nothing
is owed for either. §3.6 tracks the interface as a whole. Each one's *upward* closure is measured
separately, because a row is held by whichever of the six sits under it:

| tier | the row | cites | unlocks |
|---|---|---|---:|
| **A** | `exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf` (817) | three `ComplexPlaceDictionaryOf.*` lemmas | 13 rows / 7,225 |
| **B** | `moduleFinite_and_free_padicInt_tateModule_jH` (327), `moduleFinite_padicInt_tateModule_jOne` (283) | `Pic0.abelJacobiCard_genus` | 8 / 3,979 and 7 / 2,882 |
| **C** | `Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero` (322) | its own `_complex` twin | 7 / 2,961 |
| **C** | `Place.exists_natCast_dvd_ord_sub_single_sub_single_complex` (126) | two `pathPeriodLattice` lemmas | **18 / 7,381** |
| **C** | `Pic0.finite_torsion_of_isAlgClosed_of_charZero` (95) | `natCard_torsion_prime_eq_pow_genus_complex` | 7 / 2,412 |

**What "honouring the prune" can mean, tier by tier** — this is the distinction that decides the options, and
it is not the same question as "what the pin's proof cites":

* **Tier A has a supply, and it is the prune's own redundant one.** The `ComplexPlaceDictionary{,Of}` block —
  9 nodes / 3,228 lines, of which 8 are named `…abelJacobi_mem_periodLatticeOf…` and the rest its cusp-form
  companions — is the *modular* half of the subject: the period-lattice/Abel–Jacobi dictionary read on the
  modular side, the "second, redundant supply" the prune's rationale prices. It is inside `R_DS` by name (the
  `abelJacobi` pattern catches it), but it is not the CellDissection/path-integral machinery, and porting it
  is a bounded, self-contained job.
* **Tier B can be honoured on top of tier A, and only there.** `ModularCurve.finite_torsion_jOne` — 80 lines,
  outside the D–S cone, its own node — proves the torsion finiteness from the modular period lattice, and
  **its own `R_DS` closure is exactly tier A's 9 nodes / 3,228**. So tier B's rewiring is 80 lines *given*
  tier A, and 24,565 if the pin's `abelJacobiCard_genus` route is taken instead.
* **Tier C has no supply at all.** There is no rewired proof in the pin for the three rows: 126's proof needs
  the path-integral core (20,962 lines, itself proved *from* `CellDissection`), and 322 and 95 need their own
  `_complex` twins. "Honouring" the prune there is not a rewrite; it is porting `R_DS` material, i.e. a
  partial retirement wearing honour's clothes.

Three facts follow, and they are the whole decision:

1. **The six are not six independent costs: two of them share one column.** `Pic0.abelJacobiCard_genus`
   (tier B) has an `R_DS` closure of 31 nodes / 24,565 lines, and 20 of those / 19,965 are exactly the chain
   that tier C's 126 row pulls through `Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice`.
2. **The cheap move is the modular half, and it buys most of the spine's supply.** 3,228 + 80 lines reaches
   **13 demand rows / 7,225 silo** — the 817 row, its Tate-module and Hecke-algebra companions, the 727-line
   assembly row and the residual chain (`455 → 271 → 291`) — because `finite_torsion_jOne` reaches the same
   three lemmas the 817 row cites. Of those 13, **8 rows / 5,162 are opened outright** and **5 rows / 2,063
   stay under the `XMult` wall** (§8). It is still the cheapest route in the whole remainder.
3. **What is left after it is only the CellDissection/path-integral core.** Of the 31 prune-held rows the
   modular half reaches 13; the other **18 rows / 6,593 silo** (126 and its 18, G5's chain, the Weil pairing
   and `exists_nsmul_eq`, 322/95) need that core: 24,565 lines. The core's own closure reaches 26 rows /
   10,781, of which **17 / 7,321 are opened outright** and **9 / 3,460 are `XMult`-held** — that 9 is exactly
   the both-walls overlap, and the 8 rows / 4,188 the two prune routes share is the overlap between 13 and
   26. The whole in-cone subject — 44 nodes / 30,570 — is 31 rows / 13,818, of which **22 / 10,358 open with
   the prune alone**.

### 3.1 The two roads

`R_DS` is not one development but **two**, each a wide body of complex analysis with a narrow mouth,
each proving the *same* uniformization of `Pic⁰` for a different class of curves, and each with its own
consumers ([PRUNABLE-complex-analytic.md](PRUNABLE-complex-analytic.md) §7,
[../TOPIC-abel-jacobi-port-structure.md](../TOPIC-abel-jacobi-port-structure.md) §1):

| half | what it is | unported | serves |
|---|---|---:|---|
| **A** — modular period | `periodAlongOf`/`periodLatticeOf`, `ComplexPlaceDictionary{,Of}`, the Hecke-equivariant quotient `Pic⁰ ≃ (Fin g → ℂ) ⧸ L` | ≈ 57k (127 nodes) | the modular Jacobians — **and the D–S column's own supply** |
| **B** — Riemann surface | B0 complex prelude, B1 `CellDissection`, B2 Abel–Jacobi divisor/vector and path periods | ≈ 44k (61 nodes) | the general uniformization, `abelJacobiCard_genus` (fan-in 12), the Drinfeld / general-curve consumer |

Both halves are `R_DS` by name — the `abelJacobi` substring catches A's dictionary as well as B2 — so
honouring the prune for the D–S column means porting **A's in-cone slice**, an exception the
`--ds` switch does not know about. That slice is the *shortcut*:

* **shortcut (cone-local).** A's 9-node / 3,228 slice, whose `R_DS` closure is exactly what
  `finite_torsion_jOne` needs, plus that 80-line node, plus tier B's three rewritten proofs: 3,308
  lines. It opens 8 rows / 5,162 outright and reaches 5 more / 2,063 that are also `XMult`-held.
* **long road (project-wide).** The subject in its own right, in one of four structures
  ([../TOPIC-abel-jacobi-port-structure.md](../TOPIC-abel-jacobi-port-structure.md) §7): **P1** A-only
  (≈40k content, ≈28 dispatches), **P2** A+B (≈74k, ≈50), **P3** B-first (≈31k, ≈21), **P4** the
  conditional spine (the two mouths as structures, ≈400 lines, one dispatch — it buys the arithmetic
  layer now and is deliberately off the subject's own path). The Fermat cone needs 96 nodes / 44,050
  of the whole subject that the D–S cone does not, so the long road is a **project asset**, not a D–S
  luxury.

The decision is therefore not port-or-not. It is **which road is built, in which order, and whether
the cone's 3,308 lines are a first instalment of the long road or a parallel development.**

### 3.2 One vocabulary, not two parallel developments

**The standard.** A and B are not two subjects to be carried side by side. They prove the *same*
mathematics — that `Pic⁰` of a curve is a complex torus, that the Abel–Jacobi map is an isomorphism onto
it, that its torsion has cardinality `p^{2g}` — for different classes of curves, and the port must carry
that mathematics **once**. Where the pin states it as two different objects to suit two different
proofs, the port's job is to recover the single object and derive the cases, not to transcribe both
spellings. So the yardstick here is neither cost nor wasted effort: it is whether the tree ends with
**one vocabulary for one subject**, or with two vocabularies that happen to prove the same theorems.

**Where the duplication is** (the pairs are
[../TOPIC-abel-jacobi-port-structure.md](../TOPIC-abel-jacobi-port-structure.md) §4, and
[PRUNABLE-complex-analytic.md](PRUNABLE-complex-analytic.md) §7):

| mathematics | A's spelling | B's spelling |
|---|---|---|
| the period lattice | `periodLatticeOf`, from `periodAlongOf` (an explicit interval integral) | `pathPeriodLattice`, from `pathIntegral` (a choice-form definition) |
| the Abel–Jacobi map | `abelFibreSumOf` | `abelJacobiDiv` / `abelJacobiVec` |
| the principal-divisor criterion | the three `ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_*` lemmas | the three `…_of_abelJacobiDiv_mem_pathPeriodLattice` lemmas |
| the uniformization | the Hecke-equivariant quotient `Pic⁰ ≃ (Fin g → ℂ) ⧸ periodLatticeOf` | `Pic⁰ ≃ (Fin g → ℂ) ⧸ pathPeriodLattice` |
| the torsion cardinality | `natCard_torsion_jZero_eq_pow_finrank_periodLattice` | `natCard_torsion_prime_eq_pow_genus_complex` |

Each row is one statement in two carriers. That note says it in the plainest terms: statement for
statement *A's Abel lemmas are the modular instances of B's.* The two developments' interfaces are
disjoint only because each defines its own object first.

**The carrier is where the work is.** The shared object is the basis-free `periodLattice` on the dual
of the first-kind differentials, and the canonical Abel–Jacobi map to its quotient. `periodMatrix` and
`periodLatticeOf` are presentations, not second lattices. The carriers differ in *how the lattice is
presented* — an interval integral along the geodesic from `I` to `γ·I` versus a path integral with a
primitive-along hypothesis — and in *which curves* the construction is made for. B's parametric
`ajPic0 b P₀` supplies the pin's coordinate form, but is not the shared object itself. At `Γ_H`, the
required bridge is `SegmentCompatible` for the maps, with lattice transport as its corollary.

**The earlier claim on record, read against this standard.** The earlier read recorded in
[../TOPIC-abel-jacobi-port-structure.md](../TOPIC-abel-jacobi-port-structure.md) §4–§5 concludes "no
supplanting and no net simplification": B cannot carry A, and the 563 lines B would replace do not come out of A's
45-node / 16,867-line dictionary cleanly, because the rest of that dictionary — the ramification
`two_mul_ramification_eq_card_stabilizer` pair, the Hecke divisor correspondence, the
Galois/`ofAlgAut` point actions, the residue lemmas — has no analogue in B. Under the standard above,
that splits into two answers:

* the parts with **no B analogue are genuinely different mathematics** (the modular curve's
  ramification, its Hecke action, its Galois action); they are not duplication, they are A's own
  content, and they are stated once, in A's vocabulary;
* the parts that **are B's mathematics in another spelling are duplication**, and "no net
  simplification" prices that duplication as a cost — which is the wrong yardstick. The question is not
  whether the bridge is cheap, it is whether the dictionary splits into "the same object as B,
  differently spelled" and "an object of its own"; if it does, the first part is stated as instances of
  the shared object **even if that writes more lines**.

**The residual doubt is a proof-and-instantiation doubt.** The consumer obligations have since been
enumerated in the corrected, statement-only `Reserve` interface (§3.6). That removes the need to discover
the shared vocabulary by walking all 16,867 lines: the lattice, canonical Abel–Jacobi map, criterion,
operator packages and path-level bridge are now stated in one place. It does **not** prove the interface,
derive the six consumers from it, or settle the earlier verdict's cost question. Until those derivations
exist, "no net simplification" remains a statement about the pin's development, not evidence against the
single vocabulary now on record.

### 3.3 What the figures do not settle

* **Whether the shortcut can carry the whole cone.** Measured, it reaches 13 of the 31 prune-held rows
  and opens 8 outright. Tier C's 18 rows / 6,593 have no rewired proof in the pin — 126 needs the
  20,962-line path-integral core, 322 and 95 their own `_complex` twins — so on the pin's text the
  shortcut does *not* cover the cone, and whether a different proof could carry tier C from the modular
  side is unmeasured and not in the pin.
* **Whether the long road would carry the cone.** The pin's own route through `abelJacobiCard_genus`
  carries tier B; it does not carry 817's branch (B has no H/Γ dictionary) and does not carry 126
  without the path-integral core.
* **Error bars.** Projections here have been wrong in both directions. The same prune was once read as
  a satellite assumption on six rows, with the ladder "21 rows / 15,003, free" — wrong by 15 rows /
  6,285 silo. This note's own re-read corrected "the modular supply opens the head" to "8 rows / 5,162
  outright, the head still `XMult`-held". Read 5,162 / 7,225 / 10,358 as forecasts, not as facts.

### 3.4 The study that has to come first

No porting on this decision until these are answered. The interface enumeration of §3.6 is done, but its
proofs and the following consumer-level questions remain the bottleneck.

1. **A/B instantiation, against the enumerated interface.** Use the 44-obligation ledger of §3.6 rather
   than starting with a declaration-by-declaration walk of all 16,867 lines. For each `stated` entry,
   derive the obligation in the common vocabulary; for each `route` entry, identify the replacement proof.
   The genuinely modular residue — ramification, Hecke divisor correspondences, Galois point actions and
   the residue lemmas — stays in A's vocabulary. The bridge is owed at the level of maps
   (`SegmentCompatible`), with lattice equality as a corollary, not as a sufficient condition.
2. **Tier C.** For 126, 322 and 95, read what each takes from the cell/path-integral core and whether a
   modular route to the same statement exists in the mathematics (not in the pin). This is the
   sufficiency question of §3.3.
3. **The `TateCurve` column** (§4): read what the two `point_mul_eq_add_of_norm_*` rows actually
   consume — the whole column or a core.
4. **Deliverable.** The shared objects and their statements are already named in §3.6's two modules.
   What remains is one short proof/instantiation note per side (A/B, `TateCurve`): which `stated` entries
   have been derived, which `route` replacements are proved, which six consumers follow, and whether the
   `XMult` column reduces to a core. These are not line-count questions. The decision comes after that,
   and a set after the decision.

### 3.5 The routes, priced against each other


| route | cost | what it buys |
|---|---|---|
| **honour along the modular supply** | 3,228 (tier A) + 80 (`finite_torsion_jOne`) + three rewritten proofs | 13 rows / 7,225 off the prune wall: **8 / 5,162 opened outright** (817's branch, its Tate-module and Hecke-algebra companions), 5 / 2,063 still `XMult`-held |
| **+ retire the cell/path-integral column** | +24,565 (31 of the subject's 44 in-cone nodes) | the column opens 17 rows / 7,321 of its own; with the modular supply the pair is the 22 / 10,358 the prune alone can open |
| **retire the in-cone subject wholesale** | 30,570 (44 nodes) | the same 31 rows reached, for 2,697 more than the piecemeal pair (9 %) |
| **retire the whole subject** | 74,620 (140 nodes) | the same for D–S, plus the Fermat cone's 96 nodes / 44,050 that D–S does not need |

The table prices lines and rows, not vocabulary. §3.2's question is not in it: a route is preferable when
it lets one object be stated once, and a route that writes *more* lines to avoid a second statement of the
uniformization is the one the standard asks for.

**Decision: open**, and gated on the study of §3.4. Until it is taken, the prune-citing 31 rows are the
subject's work, not this column's.

Two consequences worth stating plainly, because they are what any future set has to live with:

- **G5 is not a prune-free branch.** Its entry row `reductionQExpModL_gammaH_heckeOperatorHAlong` (566) needs
  `exists_nsmul_eq`, which is in tier C's 126 closure. So the "reduction mod `ℓ`" gap cannot be finished
  under the prune either; only its dictionary can.
- **The deferral has a shelf life.** No prune-free row depends on the decision, but the ladder tops out at
  level 14 without it — the maximum level among the 27 non-prune-held rows is 14, and levels 15–22 are all
  prune-held: the spine plus the head.

### 3.6 The interface: obligations tracked, consumers identified

Since this note was written the subject's interface has been enumerated and put in the tree as two
`Reserve` modules, so the decision no longer rests on a prose reading. Read on this tree (pin
`aa2d8b3`, the port's current `FLTForHuman`):

| | read |
|---|---:|
| demand | 58 rows / 32,895 |
| pruned nodes inside the cone — the **obligations** | 44 / 30,570 |
| rows of the demand whose own proof cites one of them — the **consumers** | 6 |
| of those, in the demand | 6 |

The six consumers are the six of §3 — `817`, `327`, `283`, `322`, `126`, `95`. Two further rows cite
the subject outside the cut cone of §3 (the pair named there) and are not consumers: nothing is owed
for them. The obligations are the pruned statements those proofs take; the tiers of §3 group the
consumers, the obligations group by *content*: the integral's calculus, the lattice, the criterion in
both directions, the third-kind/normalization/exponentiation block, inversion (the same proof pattern as
the ported modular period-spanning development, with the common abstraction and general instantiation
still owed), the dissection (Stokes, residues, jumps, the Euler
count), the reciprocity law, the fibre-local lemmas, the correspondence identity, the mouths, the hub and the `ℂ`
torsion count, cotangent faithfulness, and the `X_H` block (the two criterion lemmas, the
divisor-level Hecke compatibility, `abelFibreSumOf`'s multiplier lemmas, and the necessity direction on
`Γ\ℍ*`).

Two modules, and the split is the point:

* `Reserve/AbelJacobi/Uniformization.lean` — the mathematics, in **one vocabulary**: the period datum
  (`periodLattice` as the `ℤ`-span of loop periods, with `periodMatrix` only as a presentation), the
  Abel–Jacobi map (`abelJacobi`, and its class form), the criterion in both directions, the canonical
  uniformization, the arithmetic clauses `(T) (D) (F)`, the correspondence identity **with lattice
  stability**, the `ℂ` and `ℚ̄` instances of the modular mouth with their operator clauses, and the
  path-level `SegmentCompatible` bridge. Every proof is `sorry`; these are statements, not completed
  ports or proofs of the six consumer rows.
* `Reserve/AbelJacobi/Interface.lean` — the **ledger**: every obligation restated in that vocabulary
  where it can be, each with a `Disposition` — `stated` (the content is a theorem of the mathematics
  module), `owed` (stated here, no proof), `route` (a step of the pin's own proof with no counterpart
  statement, discharged by proving the consumer differently) — and the six consumers identified but
  **not** restated, their statements staying as the pin states them.

What the dispositions say, in one line each:

* **`route` — 27 of the 44, and the replacements the decision is about**: the whole dissection
  (eleven `CellDissection` rows, 12,787 lines), the reciprocity law and its raw form, the fibre-local
  and ball-local lemmas, one step of the pin's path-to-one-path reduction, the pin's own surface form
  of exponentiation, A's Petersson multiplier trio, the divisor-level Hecke compatibility (the modular
  instance of the correspondence identity, not a second intertwining), forward Abel on `Γ\ℍ*`, and
  the topological spelling of discreteness. None of these is owed as a statement; each is owed as a
  *proof*, and the mathematics module names the statement that takes its place.
* **`stated` — the other 17**: the integral's calculus, the lattice's real span and its `≤ 2 dim V`
  generators, the criterion in both directions, the normalization, the exponentiation, inversion, the
  two mouths, the hub, the `ℂ` torsion count, cotangent faithfulness, and the `X_H` block (the two
  criterion lemmas, analytic sufficiency, the multiplier statement). Their content is a theorem of
  the mathematics module; the derivation and the proofs are the work.
* **`owed` — none of the obligations.** Each of the 44 is either a theorem of the mathematics module
  or a proof step it replaces. What is owed is the *six consumer rows* of `Interface.lean` §10, which
  the port proves against that interface rather than restates.

**The name scan, and a trap worth recording.** Both modules use no pin row name — the ledger prefixes
`pin_`, and the mathematics module names its statements in its own vocabulary with the pin row in the
docstring — so `frontier.py` reads only the pin's own rows and the figures above need no `--unport`.
The trap: a statement module that *did* reuse pin names with `sorry` bodies makes `frontier` read those
rows as ported. Measured, that reads 53 rows / 31,955 and **one** `AlgebraicCurve` row instead of six —
the scaffold caveat of §5.6, and the reason the two modules are shaped as they are.

What this does **not** settle is unchanged: whether the `route` rows can be re-proved from the
mathematics module, whether each `stated` entry really instantiates its obligation, and whether the six
consumers follow. The corrected interface removes earlier statement defects — missing curve hypotheses,
reversed `Pic⁰` word order, universal equivariance claims, a lattice-only bridge and missing operator
compatibilities — but none of those repairs is an analytic proof. §3.4's remaining work is therefore
proof and instantiation over a finite ledger, not a fresh vocabulary search.

## 4. The other decision: the `XMult` column

`TateCurve.point_mul_eq_add_of_norm_le_one` (471) and `…_of_norm_eq_one` (247) read on the graph as
**leaves with zero premises**, and two `ModularCurve` Tate-slot rows (704 and 919 silo) cite them. Their
proofs consume a closed theory body the port has never homed: 269 absent declarations over 11 pin modules
(6,031 lines) behind the four rows, and behind *that* 17 theorem nodes / 22,049 lines which the citation
graph cannot see at all (§5.7), because every path runs through a `Definitions/` import.

So the four rows are 2,341 silo of statement over ≈6,000 lines of definition and a 22,000-line body: a
**column**, not a row. Deferring them is a decision with a name (`XMult`), and it holds 36 rows / 22,537
transitively, 9 of which the prune holds as well.

### 4.1 The study that has to come first

The column's price is a closure figure, not a statement-level one, so — exactly as on the Abel–Jacobi
side (§3.2) — the first question is what the two `point_mul_eq_add_of_norm_*` statements actually consume.
Read the 11 pin modules behind them and separate the *arithmetic* content (the multiplication-by-`n` /
norm-one point arithmetic that the two rows use) from the *general theory* (the 269 declarations and the
17-node / 22,049-line body, §5.7), which may be hypothesised, deferred, or carried conditionally: P4's
device on the other side (§3.1) is the model — the mouth as a structure, the arithmetic proved off it.
The question is "column or core", and it is the same form-versus-substance question as §3.2: the closure
graph prices the pin's packaging, and the packaging is what a port may change.

## 5. What the instruments cannot see

1. **Leaves.** `--ready` drops graph leaves. Pair it with `--include-leaves`; today the two `TateCurve` roots
   are leaves, and a plain read hides them — which is exactly the column of §4.
2. **The `Definitions` closure is module-granular and over-counts — in both directions.** Every absent
   declaration of every `Def_*` module a proof imports is charged to the row:
   `Def_AlgebraicCurve_DivisorClassGroup` is *one* absent declaration sitting in the closure of 63 rows, and
   a 33-declaration module is charged in full to every row whose proof imports it. The opposite error is the
   dangerous one: a module can read as ported on its other names while a section it should carry is an empty
   stub. **Read the def gate one import deeper than the closure, and by statement.**
3. **`private` twins read as ported.** `frontier.py` scans private port declarations, so a pin node whose
   last name the port holds privately reads as ported. The correction is `--unport NAME`, and the fix is a
   *promotion* (restate it publicly at the pin's signature), not a port. Quote the corrected figure and say
   which names were unported.
4. **Namespace twins read as ported, and a bare-`Prop` statement makes it worse.** A `CuspForm` twin is
   strictly narrower than the pin's `ModularForm` column, so the pin's `ModularForm` parallel (the six-node
   twin column of §7.3) is invisible to every read. A statement-level premise check is the only instrument
   that sees it; run it per *cluster*. And the check has a failure mode of its own: a declaration whose
   signature is just `: Prop` (the six `def … : Prop` dictionary entries of `Def_HeckeGalois_EichlerShimura`,
   for instance) matches every other `def … : Prop` in the tree, so a twin scan credits it to an unrelated
   subject's definition and the declaration reads as ported when it is not. Read a twin hit on a degenerate
   statement as "no information", and confirm the home before trusting a credit.
5. **Declaration *kind* is part of a statement.** `check_port`'s kind table equates `def`/`theorem`/`lemma`/
   `abbrev` but not `instance`. A pin `instance` transcribed as a theorem — or dropped and left to instance
   search — loses the wire match. Any remaining row that pins an instance must declare it as one and
   unregister it in place where its consumers need the field.
6. **A scaffold reads as ported.** A module holding the row's statement with a `sorry` body satisfies the
   name tier, so any read taken while a wave is scaffolding is too optimistic by exactly that wave's rows.
   `--unport` each of them.
7. **The graph is definition-blind.** A theorem reached only through a `Definitions/` import has no citation
   edge from the target, so it is neither demanded nor avoided. The 17-node / 22,049-line body behind `XMult`
   (§4) is the measured case; the two `TateCurve` rows it hides read as leaves.

## 6. The definition layer still owed

Outside `XMult` and `Compat`, the def gate still reads:

| module | absent | gate of |
|---|---:|---|
| `Def_AlgebraicCurve_JacobianH1Autoduality` | 37 | G12's Weil pairing (656) |
| `Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial` | 23 | the same row |
| `Def_FreyPackage_GaloisRep` | 3 | G5's `frobeniusQuadratic_tateModule_jOne` |
| the residue of modules at ≤ 9 | small | distributed |

plus the three columns the silo does not price: `XMult`'s 269 declarations (§4), the `ModularForm` twin
column's six nodes / 3,778 lines (§7.3), and G10's `Def_Compat_Mathlib430` (23 declarations of vendored
mathlib-4.30 API, which is drift work rather than port work).

## 7. Carried, unresolved

Each of these is recorded with its price and trigger in [../../CARRY-FORWARD.md](../../CARRY-FORWARD.md);
they are listed here because each one makes a figure above an under-statement until it is closed.

1. **The prune decision** (§3). Holds 31 rows / 13,818 and the whole upper spine; gated on the A/B
   vocabulary and tier-C studies of §3.4.
2. **The `XMult` decision** (§4). Holds 36 rows / 22,537, nine of them shared with the prune; gated on
   the "column or core" study of §4.1.
3. **The `ModularForm` twin column** (six nodes / 3,778): six theorem nodes the port holds only as narrower
   `CuspForm` twins. Mechanical transcription, invisible to every read, and the G8 rows are small once it
   lands.
4. **`Def_NumberField_RayCharacterData`'s tail**: `isParity_one_empty`, `isPrimitiveMod_top` (≈6 lines each,
   immediate from the definitions). No open row uses them.
5. **`Def_ModularCurve_X1HeckeOperator` (4) and `Def_FreyPackage_GaloisRep` (3)**: no port home yet; the `X1`
   one has no wired module at all, and the `FreyPackage` one needs a home under `WeierstrassCurve/`. Both are
   cut by whichever order first needs them.
6. **`RamificationInertia` drift**: thirteen modules still spell `Ideal.inertiaDeg'` and friends. v4.34's
   `inertiaDeg` is a re-orientation, not a rename (`(p).inertiaDeg' P` became `P.inertiaDeg R`), and
   `Ideal.card_primesOverFinset_le_finrank` has no replacement declaration — its route is
   `Ideal.sum_ramification_inertia_eq_finrank` with the `Fintype (p.primesOver S)` instance. One pass, one
   order, whenever the drift list is next opened; `FrobeniusDensity/DegOneSumAsymptotic.lean` is the module in
   the D–S cone that carries eight of those warnings.
7. **Two stale artefacts**: `RayClass/NarrowRayClassGroup.lean`'s header still says it carries the Ray symbol,
   which now lives in `RayClass/RaySymbol.lean` (one line of prose, and editing that file rebuilds the whole
   `CompletedRayL` cone); and `FrobeniusDensity/DegOneSumAsymptotic.lean` is still in `old_check_stmts.py`'s
   `PORT_FILES` although it is now wired — that list's ordering is load-bearing ("appended last so no
   earlier last-name match can flip"), so the deletion is not free.

## 8. With both walls intact: where it now stops

Take both decisions as deferred — no `R_DS` ported, and the `XMult`/TateCurve body not homed — and measure
what is still reachable:

| | rows | silo |
|---|---:|---:|
| demand | 58 | 32,895 |
| held by the prune | 31 | 13,818 |
| held by the `XMult` wall | 36 | 22,537 |
| held by **both** | 9 | 3,460 |
| **reachable** | **0** | **0** |

**Nothing.** The wall-free shelf is empty: every remaining row cites, directly or transitively, an unported
premise of one wall or the other. So the next move is not a set but a decision, and the cheapest one is §3's
modular supply:

1. **Honour the prune along the modular supply** — 3,228 (tier A's `ComplexPlaceDictionary` block) + 80
   (`finite_torsion_jOne`) + the three rewired proofs. That opens **8 rows / 5,162 outright** (the 817
   branch, its Tate-module and Hecke-algebra companions); the other 5 rows it reaches / 2,063 (the 727
   assembly row, the residual chain `455 → 271 → 291`, and the head) stay under `XMult`. It is the cheapest
   genuine progress in the remainder, but on its own it does not reach the head.
2. **Then the ladder still stops at `XMult`.** The shortest path from the head down to the `TateCurve` wall
   runs

   ```
   291 → 271 → 455 → 319 → 727 → 121 → 308 → 267 → 689 → 789 → 1004 → 512
       → 642 → 812 → 445 → 590 → 1091(qTwist) → 919 → 471
   ```

   i.e. the genus/ord-census ladder is a premise of the 727-line assembly row, and the ladder is under the
   `XMult` wall. The prune opens 817's branch and its seven companions outright (§3); the 727 assembly row,
   the residual chain and the head all sit in the both-walls overlap, so the spine needs `XMult` as well.

The two walls are therefore **not symmetric and not independent**: `XMult` alone (≈6,000 definition lines +
22,049 out-of-cone proof, §4) opens 27 rows / 19,077 and leaves the head held by the prune; the prune alone
(30,570, or 3,308 for its modular supply) opens 22 rows / 10,358 (or 8 / 5,162) and leaves the head held by
`XMult`; **paying both is what 291 needs**, and the head sits in the 9 rows / 3,460 the two walls share.

The next move is therefore neither a port nor yet a decision, but the two studies of §3.4 and §4.1. Every
figure above prices the pin's *packaging* — closures, spellings, module boundaries — and the packaging is
precisely what a port is free to change. Until those notes exist, "one vocabulary or two" and "column or
core" are open questions, and the bottleneck is the mathematics, not the plan.

## 9. Reproducing this note

The instruments are under `tools/deps/`; nothing here needs a Lean build. Run the shell from `tools/deps`,
the Python from the repo root.

**0. The demand, and the port's frontier.** The one thing to get right is the `--unport` list: a module
holding a row's statement with a `sorry` body satisfies the name tier, so any row of a wave *in flight* reads
as ported (§5.6). Add one `--unport NAME` per scaffolded row when a wave is open; with no wave open the list
is empty and `needed` reads 58 nodes / 32,895 lines.

```bash
cd tools/deps
python3 frontier.py --ds --list --top 0 --json > build/needed.json
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0
python3 ds_prunable.py            # R_DS: 44 / 30,570 in the cone, 205 / 107,257 whole
```

**1. Everything else** is one pass over the same graph: resolve each demanded row, take its pin-citation
closure, and compute levels, the two walls, and each route's closure. From the repo root:

```python
"""Every figure in this note.  From the repo root, with
tools/deps/build/needed.json from `frontier.py --ds --list --top 0 --json`."""
import json, sys, functools, collections
sys.path.insert(0, 'tools/deps')
import frontier, ds_prunable

fr = frontier.Frontier(); pay = fr.pay
root = pay.pid(ds_prunable.TARGET)
cone = fr.closure(root)
R    = ds_prunable.removed(pay, cone)
n    = lambda S: f'{len(S):3d} nodes / {pay.total_lines(S):7d} lines'

dem = [pay.pid(q) for q in json.load(open('tools/deps/build/needed.json'))['needed']['names']]
Ds  = set(dem)
print('demand               ', n(dem))
by_ns = collections.defaultdict(list)
for i in dem:
    by_ns[pay.qual(i).split('.')[0]].append(i)
for ns, S in sorted(by_ns.items(), key=lambda kv: -pay.total_lines(kv[1])):
    print(f'  {ns:20s} {len(S):3d} / {pay.total_lines(S):7d}')

intra = {i: [p for p in pay.cites(i) if p in Ds] for i in dem}
@functools.lru_cache(None)
def lvl(i):
    return 0 if not intra[i] else 1 + max(lvl(p) for p in intra[i])
h, s = collections.Counter(), collections.Counter()
for i in dem:
    h[lvl(i)] += 1; s[lvl(i)] += pay.lines(i)
print('roots                ', len([i for i in dem if not intra[i]]))
print('levels               ', [(L, h[L], s[L]) for L in sorted(h)])

def below(i):
    seen, st = set(), [i]
    while st:
        for y in pay.cites(st.pop()):
            if y not in seen:
                seen.add(y); st.append(y)
    return seen
WALL = {pay.pid('TateCurve.point_mul_eq_add_of_norm_le_one'),
        pay.pid('TateCurve.point_mul_eq_add_of_norm_eq_one')}
P = {i for i in dem if below(i) & R}
X = {i for i in dem if i in WALL or below(i) & WALL}
free = [i for i in dem if i not in P and i not in X]
print('held by prune        ', n(P)); print('held by XMult        ', n(X))
print('held by both         ', n(P & X)); print('reachable            ', n(free))

rev = collections.defaultdict(list)
for j in cone:
    for k in pay.cites(j):
        rev[k].append(j)
def unlocked(S):
    seen, st = set(S), list(S)
    while st:
        for m in rev[st.pop()]:
            if m not in seen:
                seen.add(m); st.append(m)
    return seen & Ds
ftj = pay.pid('ModularCurve.finite_torsion_jOne')
ab  = pay.pid('AlgebraicCurve.Pic0.abelJacobiCard_genus')
print('modular half         ', n(pay.closure(ftj) & R))
print('  + finite_torsion_jOne unlocks', n(unlocked((pay.closure(ftj) & R) | {ftj})))
print('cell/path column     ', n(pay.closure(ab) & R))
print('  unlocks            ', n(unlocked((pay.closure(ab) & R) | {ab})))
print('whole in-cone subject', n(unlocked(R)))
```

Its output is the check: demand 58 / 32,895; the namespace table; 8 roots and the level buckets; the walls at
31 / 13,818 (prune), 36 / 22,537 (`XMult`), 9 / 3,460 (both) and 0 reachable; the modular half 9 / 3,228
unlocking 13 / 7,225; the cell/path column 31 / 24,565 unlocking 26 / 10,781; the whole in-cone subject
unlocking 31 / 13,818. §4's `XMult` figures (269 declarations, 17 out-of-cone nodes / 22,049) are the
earlier measurement from the rows' `Definitions` closure rather than this graph, and are not reproduced here.

**2. The six rows that cite `R_DS`, and what each cites.** The `--ready` read names them, with their
premises, in its `withheld` block (text output, or `ready_rank.withheld` in `--json`): six rows, of which this
note's tiers A/B/C are the grouping.

**3. A row's definition gate** is *not* its `Definitions` closure (§5.2). Read it as "the identifiers the
pin's `S_` file uses that are declared in the pin's `Definitions/Def_*.lean` and have no port declaration":
for one row, intersect the `S_` file's identifier set with the last names of the pin's `Definitions` corpus and
subtract the last names of the port's declarations. Two caveats decide the answer: a `private` port
declaration counts as "absent" here but reads as ported to `frontier.py`, and a pin declaration whose
signature is a bare `: Prop` will collide with every other `def … : Prop` in the port if the comparison is by
statement rather than by name (§5.4).

**Not in this recipe**: the net line count of a branch (`port_advise` per set), the module home for a row
(the import-direction rule of [TOPIC-scoping-a-ds-set.md](TOPIC-scoping-a-ds-set.md) §4 decides it per
order), and the cut itself. The grouping of §3 is a reading of this graph plus the pin's
`Definitions`/`S_` files; a reviewer who disagrees with it is the authority.

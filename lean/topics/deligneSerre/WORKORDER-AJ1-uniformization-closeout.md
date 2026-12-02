# WORKORDER AJ1 — delivering the Abel–Jacobi consumers

**Status: scoping, 2026-12-04.** The question this order answers is *how much work the A–J side alone
still owes the D–S consumers*, with every other premise excluded. It is a work order, not a wave: it
fixes the packages, their order, their homes and their gates, and it records the prices so that a later
cut is a decision rather than a guess. The pruned analytic subject is delivered and the analytic supplier
is proved; what is left is the interface's own rows and the modular engine behind three of them.

Pin `anthropics/fermats-last-theorem@aa2d8b3`, port tree at `f2ce0d1` (2026-12-04). Every figure is read
with `tools/deps` on the ported tree; §10 has the scripts. Companion notes:
[TOPIC-remainder-top-down.md](TOPIC-remainder-top-down.md) (the demand and the `XMult` column),
[../TOPIC-abel-jacobi-port-structure.md](../TOPIC-abel-jacobi-port-structure.md) (the settled subject),
[../aj/TOPIC-translation-a-b.md](../aj/TOPIC-translation-a-b.md) (the seven identifications),
[TOPIC-abel-jacobi-normalization-supplier.md](TOPIC-abel-jacobi-normalization-supplier.md) (what the
supplier closed). The standard is [../refactor.md](../refactor.md): one vocabulary, one proof per
statement, **no translations inside A–J**.

## 0. The answer, in five figures

1. **The outbound interface is 8 pin rows / 2,691 lines.** Six demand rows cite the A–J side, and those
   eight rows are *all* their unported direct premises: there is no other premise at the interface
   (§1). "A–J side alone" is therefore exact, not an approximation.
2. **Behind those 8 rows sit 131 unported pin nodes / 50,204 lines** (§2) — 34,234 on the modular
   (A) side, 14,680 on the curve (B) side, 1,290 of other subjects' drag. This is the eight rows' own
   closure — the D–S-scoped bound: nothing outside it closes D–S, and the part inside it that is another
   subject's is named and priced in §6 rather than silently included. Of the 131, **55 rows / 16,858
   lines are leaves** — every premise ported, only the local proof missing.
3. **The deliverable's own shape is 29 statement rows / 9,028 pin lines**, in eight packages (§4); the
   reserve's 45 `sorry` rows restate them in one vocabulary, of which 41 are on the D–S path (§3).
4. **Closing the A–J side brings every one of the six consumers to `needed 1`** — its own local proof,
   measured with the A–J closure supplied (§1). Two further demand rows (302, 653) sit above the 817 and
   are delivered with it.
5. **Nothing of the A–J side is behind `XMult`.** All eight rows, and 302/653, are on the unblocked side
   of the 36 / 22,537 split. The `XMult` decision does not gate any of the work below.

**And the identity that makes figure 1 a scoping statement rather than an anecdote (§1.1).** The head's
demand reads **185 nodes / 82,737 lines** unpruned and **58 / 32,895** under `frontier.py --ds`; the
difference is **127 nodes / 49,842 lines**, which is, row for row, what these eight rows need (§2). So the
58-row "demand" of [TOPIC-remainder-top-down.md](TOPIC-remainder-top-down.md) is the D–S remainder *given*
this subject — it is the right object to deliver against, and it is not the cone's remainder — and this
order is the price of making that assumption good.

## 1. The consumers, and the outbound interface

The consumers are the six demand rows that cite the A–J side from *outside* it. In the unpruned read 27
demand rows cite the pruned set directly: 21 of those are A–J rows themselves (the reserve's own
statements — the chain AJ-1 → AJ-2 → AJ-3, the ℍ engine's steps citing each other), and the pruned read
shows exactly the six external ones. That is the sense in which the note's 58-row list is "the demand
*given* this subject" (§1.1). The six, measured on the ported tree with `frontier`'s frontier `F`:

| row | silo | needed (nodes / lines) | unported direct premises |
|---|---:|---:|---|
| 817 `ModularCurve.exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf` | 817 | 97 / 36,721 | 684, 313, 133 |
| 327 `ModularCurve.moduleFinite_and_free_padicInt_tateModule_jH` | 327 | 30 / 11,185 | 113 |
| 283 `ModularCurve.moduleFinite_padicInt_tateModule_jOne` | 283 | 30 / 11,141 | 113 |
| 322 `AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero` | 322 | 21 / 9,979 | 323 |
| 126 `AlgebraicCurve.Place.exists_natCast_dvd_ord_sub_single_sub_single_complex` | 126 | 12 / 5,592 | 871, 193 |
| 95 `AlgebraicCurve.Pic0.finite_torsion_of_isAlgClosed_of_charZero` | 95 | 25 / 10,272 | 61 |

Every premise not listed is ported. The eight rows, with the reserve row that owns each and the package
(§4) that delivers it:

| pin row | lines | reserve row | consumers | package |
|---|---:|---|---|---|
| `ModularCurve.ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal` | 313 | `abelJacobi_mem_periodLatticeOf_of_isPrincipal` (C₀) at `X_H` | 817 | AJ-6 |
| `…isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH` | 133 | `isPrincipal_of_periodAlongOf_mem_periodLatticeOf` (C₁) at `X_H` | 817 | AJ-6 |
| `…exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf` | 684 | `abelJacobi_mapDomain_eq` + `abelJacobi_correspondence` | 817 | AJ-8 |
| `AlgebraicCurve.Pic0.abelJacobiCard_genus` | 113 | `abelJacobiCard_of_uniformization` (T) | 327, 283 | AJ-3 |
| `…natCard_torsion_prime_eq_pow_genus_complex` | 61 | `natCard_torsion_prime_of_uniformization` | 95 | AJ-3 |
| `AlgebraicCurve.exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice` | 871 | `exists_degree_eq_zero_and_abelJacobi_sub_mem_periodLattice` (C₃) | 126 | AJ-1 |
| `AlgebraicCurve.Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice` | 193 | `isPrincipal_of_mem_periodLattice` (C₁) | 126 | AJ-1 |
| `AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero_complex` | 323 | `correspondenceAction_eq_zero_of_firstKind_action_eq_zero` (C) | 322 | AJ-4 |

Two rows sit **above** 817 and are delivered with it: 302
`ModularCurve.exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf` (whose only
unported premise is 817) and 653
`ModularCurve.exists_heckeEquivariant_linearEquiv_tateModule_jH_padicInt_tensor_periodLatticeOf` (whose
only unported premise is 302). So the A–J side's delivered set is 8 demand rows, and the chain is
`653 ← 302 ← 817 ← {684, 313, 133}` on the modular side and `{327, 283} ← 113`, `322 ← 323`,
`126 ← {871, 193}`, `95 ← 61` on the curve side.

**All eight are unblocked.** The `XMult` column holds 36 rows / 22,537; none of the eight, nor 302/653,
is in it. The A–J side is entirely a member of the 22-row unblocked shelf (of the *pruned* demand; §1.1).

### 1.1 The two reads, and why they differ

The six-consumer table above is computed from the rows' own `cites`, so it does not depend on any prune
assumption. The list it was read against — the 58 rows / 32,895 lines that the remainder note calls "the
demand" — does. Two instrument reads of the same head
(`DeligneSerre.exists_galoisRep_of_weightOne_qCoeff_hecke_eigen`):

| read | cone | avoided `R` | needed [F terminal] | needed [literal] |
|---|---:|---:|---:|---:|
| `frontier.py --target …` | 2,308 / 1,089,430 | 0 (by construction) | **185 / 82,737** | 197 / 86,112 |
| `frontier.py --ds --target …` | 2,103 / 982,173 | **140 / 74,620** | **58 / 32,895** | 70 / 36,270 |

So the note's 58 / 32,895 reproduces exactly — as the **pruned** read, i.e. the D–S remainder *with the
A–J subject assumed supplied*. It is not the cone's remainder, which is 185 / 82,737. And the two differ
by exactly this order's subject:

```
unpruned demand   185 / 82,737
pruned demand      58 / 32,895
difference        127 / 49,842   =  the A–J closure inside the cone (A' ∩ cone, ported rows excluded)
```

Of the eight rows' closure as `frontier` reads it (132 unported nodes / 50,881 lines, before the twin
correction of §2), 127 / 49,842 are what `--ds` removes and the other five are rows whose *names* do not
match its patterns — two `q`-expansion rows (281, 235), two `Place` `ord` rows (267, 126) and the
divisibility row 130, 1,039 lines in all. The pruned demand is therefore
`{58 rows} = {the cone's remainder} − {this subject}` at the row level too: 58 + 127 = 185.

Two consequences for reading the note.

* **The prune is a name pattern, not a subject test.** `ds_prunable.py` holds four substrings
  (`CellDissection`, `pathIntegral`, `abelJacobi`, `pathPeriodLattice`) and four explicit names (the complex
mouth 33, its `chartedSpace` twin 159, the faithfulness twin 323, the prime torsion count 61). The CLI
  builds `R` over the whole pin graph — **140 nodes / 74,620 lines**, which is what its report prints as
  "avoided R" — and only **44 / 30,570** of it lies inside the head's cone (`ds_prunable.py` run bare
  prints exactly that pair). Rows of this subject whose names do not match (the ℍ engine's
  `slashInvariant`/`meromorphic`/`cuspForm_mul_exp` rows, the `ComplexPlaceDictionaryOf` rows, the two
  mouths) are *not* in `R`; they leave the demand only because they sit below a match. Of the 44 in the
  cone, 16 are ported and **28 are not**.
* **The note's "avoided `R` reads 0 / 0" does not reproduce.**
  [TOPIC-remainder-top-down.md](TOPIC-remainder-top-down.md) §0 and its §9 step 0 quote 0 / 0; that is
  the read *without* `--ds`, where the avoid set is empty by definition — the check is vacuous. With
  `--ds` the report prints the whole-graph 140 / 74,620, and `ds_prunable.py` prints the cone-restricted
  44 / 30,570. What the figure was meant to support — that nothing of the pruned subject is withheld any
  more — holds only for the *supplier* (the calculus, the frame, the reciprocity, the normalization); the
  28 unported `R` nodes in the cone are this order's work.

**One reading to correct in the note.**
[TOPIC-remainder-top-down.md](TOPIC-remainder-top-down.md) §8.1 says that "the A–J interface rows that
some of them cite are proved; the reserve's remaining rows are the A-side analytic engine, not the
interface". The second clause is what this read contradicts: the three rows 817 cites *are* interface rows
of the reserve — they are §6 of `Uniformization.lean`, not the engine — they are unported, and they are
817's only unported premises. The engine (AJ-5) sits behind them, in place of nothing. The first clause is
true of the *analytic supplier* — the calculus, the frame, the reciprocity and the normalization — which is
what the previous session delivered.

## 2. What closing the interface costs

The price of the eight rows is their unported closure, and nothing outside it closes D–S. Inside it,
three subjects are not this order's to write — the order dictionary, the `q`-expansion column and the
foreign drag (§6) — so the closure is the bound and §6 is the subtraction:

| side | nodes | lines |
|---|---:|---:|
| modular (A): `ModularCurve`/`UpperHalfPlane`/`ModularForm`/`CohCarrier` | 85 | 34,234 |
| curve (B): `AlgebraicCurve`/`Manifold`/`Complex`/`Submodule` | 38 | 14,680 |
| foreign drag: `FLT`/`PeriodPair`/`HeckeEis`/`Polynomial` | 8 | 1,290 |
| **total** | **131** | **50,204** |

Two corrections sit inside these numbers, both measured. The first cut read 135 / 52,080 against a 33-row
set; the three rows removed are `817` and `302` (the clients, delivered by AJ-7, not premises of the
eight) and `ModularCurve.finite_torsion_jOne` (80), which **no demand row reaches** (§6.2). The fourth
row removed is the B-side normalization 677, which is **charged but delivered**: the port's
`AbelJacobi.exists_regular_sub_period_mem_two_pi_I_mul` is that statement and is what the reserve's row
already cites (§2.1).

By subject (indicative — the buckets are a keyword rule, §10, not a decision):

| bucket | nodes | lines | who owns it |
|---|---:|---:|---|
| period / Abel–Jacobi: the statements, their fibre arguments, the criterion | 54 | 25,687 | this order |
| H¹ analysis on the fundamental domain: dbar, Petersson, winding pairing, edge integrals | 8 | 4,206 | this order (A side) |
| the order dictionary (`ComplexPlaceDictionaryOf.*`, `Place.*` order rows) | 34 | 13,710 | **decision D1** (§9) |
| the `q`-expansion column | 11 | 2,277 | the `jq`/q-expansion subject |
| `Pic⁰` algebra (torsion counts, divisibility, faithfulness) | 7 | 860 | this order (AJ-3, AJ-4) |
| other (Hecke cocycles, `PeriodPair`, a `Polynomial` root identity, and B's surface lemmas) | 18 | 4,141 | carried, see §6 |

The set is closed by construction: it is the eight rows' closure, so no row of the reserve that they do not
read is charged, and no row they do read is omitted. The one row that would be tempting to add — `142`,
the `X_H` torsion **count** — is excluded for a measured reason: its pin proof routes through
`AlgebraicGeometry.RiemannForm`/`TwoChartCech`/`GoodReductionJacobian` and drags **527 nodes / 126,007
lines** of another subject. The pin's own proof of that count is therefore not the interface's route, which
is why the reserve states it from `(T)` instead (§6.2).

Three caveats, all load-bearing.

* **This is the pin's packaging, not the port's work.** `frontier` prices `S_` files; a `route` row that
  is replaced rather than transcribed is charged here and will not be written (§7). The honest reading
  is "an upper bound on new mathematics, and the right order of magnitude": the ported supplier for this
  subject is 14,447 lines (§3) and the pin's own A body is ≈57k.
* **Twin over-count is not fully removable.** The one twin I could prove by statement (677) is subtracted
  above; others are cheap but not free — e.g. `exists_finset_card_le_span_eq_pathPeriodLattice` (267) is a
  local derivation off the ported spanning and rank facts, not a delivered statement. So read 131 as an
  upper bound by a few hundred lines, and `frontier`'s name tier as blind to the rest (§5 of the
  remainder note).
* **Not all of it is new mathematics.** `exists_finset_card_le_span_eq_pathPeriodLattice` and
  `discreteTopology_pathPeriodLattice_and_span_eq_top` are `.stated` in the ledger, i.e. derivations off
  the ported frame and the ported rank facts; they are in the 50,204 at their pin price and cost a
  fraction of it.
* **How the 131 sits against the demand (§1.1).** All 131 are inside the head's cone, and 126 / 49,165
  of them are exactly what `--ds` removes — the rows the D–S column currently assumes away. The other five
  (1,039 lines) are rows whose names do not match the prune's patterns (281, 235, 267, 126, 130), so they
  are charged to the demand as well as to this order.

### 2.1 What `frontier` no longer demands — route B, and why the silence is real

Route B's body was, at planning time, **≈44k unported / 61 nodes** — the figure is still in
[../TOPIC-abel-jacobi-port-structure.md](../TOPIC-abel-jacobi-port-structure.md) §1 (line 37), and §5
explains why it was 44k rather than 34k (`pathIntegral` is a choice-form definition). It is not there any
more, and it is not the prune that took it: B's **body** is in the tree.

| read | closure | ported | needed |
|---|---:|---:|---:|
| `AlgebraicCurve.exists_pairedCellFamily` (4,730) | 137 / 86,196 | 137 / 86,196 | **0 / 0** |
| `AlgebraicCurve.exists_loops_pathIntegral_reciprocity` (356) | 165 / 110,296 | 165 / 110,296 | **0 / 0** |
| `AlgebraicCurve.Pic0.exists_addEquiv_quotient_submodule_complex` (33, B's mouth) | 212 / 129,246 | 190 / 119,239 | 22 / 10,007 |
| `AlgebraicCurve.span_real_pathPeriodLattice_eq_top` (1,171) | 6 / 3,596 | 6 / 3,596 | **0 / 0** |

Four readings, and they say the same thing: the dissection (`exists_pairedCellFamily`), the reciprocity,
the real spanning and the integral's calculus are **all** in `F`, so `F` is terminal at them and the 86k of
pin body underneath is never charged. What still reads unported from B's mouth is 22 nodes / 10,007 — B's
interface only: the mouth pair (33, 159), the criterion (245, 193, 871, 82), the lattice (267, 106), the
hub (113, 61), the faithfulness twin (323) — and 677, the normalization, which is in that 22 but is
delivered (§2).

**The silence is a delivered body, not a measurement artifact** — but it is worth knowing why it is
legitimate and where the ratio comes from:

* the ported modules are wired and clean: `AlgebraicCurve/CellDissection/` is 12 modules / **18,157 lines**
  with `spec-pin:` headers (2–9 per module) and no `sorry`, and `AlgebraicCurve/AbelJacobi/` is 12 modules /
  **5,942 lines** with no `sorry` (five of those modules carry no wire because they are the port's own
  factoring of the calculus from the field datum, not pin transcriptions);
* so the 44k of pin **`S_` lines** became ≈24,099 port lines. That ratio is packaging and dedup, not
  omitted proof: B's body is 44k rather than 34k precisely because `pathIntegral` is a choice-form
  definition whose facts the pin re-derives in every file (§5 of the same note);
* the consequence for scope: **B's remaining D–S obligation is its interface, 38 nodes / 14,680**, and
  none of it is the body. A cut that assumed B still owed its analysis would over-price this order by
  ≈86k pin lines.

## 3. What the tree already has — do not re-prove any of it

The supplier is proved (no `sorry` in any of these modules):

| modules | lines | what it supplies |
|---|---:|---|
| `AlgebraicCurve/AbelJacobi/{Surface,PathPrimitive,PathIntegralCalculus,PrimitiveAlong,Periods}` | 2,109 | the field datum, the surface instances, the integral's calculus, first-kind forms, the period vocabulary, `abelJacobi` |
| `AlgebraicCurve/AbelJacobi/{Reciprocity,ReciprocityRaw}` | 2,018 | the frame exists (the pin's cell dissection and Stokes) |
| `AlgebraicCurve/AbelJacobi/{Frame,FrameExistence,PeriodLatticeReal,PeriodLatticeSpan}` | 1,269 | the frame, `span_dual`, injectivity of the period map, the real spanning (`periodLattice_realSpan`), lattice coordinates |
| `AlgebraicCurve/AbelJacobi/Normalization` | 546 | the normalization `AJ(D) ∈ Λ ⟹` a first-kind correction with periods in `2πiℤ` |
| `ModularCurve/Period/*` (13 modules) | 6,369 | `periodAlongOf`, `periodOf`, `periodLatticeOf`, the parabolic (period) functionals and their basis, the lattice's spanning/rank/boundary, Hecke stability, the period map's Hecke action |
| `ModularCurve/ComplexPlaceDictionary{,Of,Point,Action}` | 2,136 | the order dictionary's interface (`pt`, `ramification`, `realizeOf`, the order law) |
| `ModularCurve/XH/*` | 16,774 | the operators the mouth cites: `heckeOperatorHAlong`, `diamondHBar`, `tateGenOpH`, `JH`, `HeckeDiamondInputsHAll`, the diamond automorphism |
| `AlgebraicCurve/Pic0/{Torsion,WeilPairing,DivisorialPairing}`, `WeilExchange/WeilReciprocity` | 1,787 | the torsion finiteness reduction, the pairing, the reciprocity |

Four reserve rows are already proved and need no work: `periodLattice_realSpan` (one reference),
`exists_regular_sub_period_mem_two_pi_I_mul` (one reference), `Correspondence.mem_firstKind`, and
`divisorOf_apply`. One more is a derivation off ported material:
`exists_periodAlongOf_sub_mem_periodLatticeOf` (the ported
`ModularCurve.addSubgroupClosure_range_periodAlongOf_eq_top`). So of the reserve's 45 `sorry` rows, **40
are to be proved in the eight packages** (§4), **one** is that derivation, **one** is carried (the
Weil-pairing consumer, §6.1), and **three** are not on the D–S path at all (§6.2).
`Reserve/AbelJacobi/Normalization.lean` (the base-point adapter) is not owed and stays where it is.

## 4. The packages

Eight packages, one per mathematical unit. "Statements" is the sum of the pin `S_` files of the rows
listed; "body" is the part of the 50,881 behind them. Homes are proposals under the import-direction
rule ([TOPIC-scoping-a-ds-set.md](TOPIC-scoping-a-ds-set.md) §4): a home must sit above every module
holding a premise of the row, and a new module must carry its own `spec-pin:` wire or be a reserve
module.

### AJ-1 — the criterion on a curve: (C₀), (C₁), (C₃)

| | |
|---|---|
| reserve rows | `abelJacobi_divisorOf_mem_periodLattice`, `isPrincipal_of_mem_periodLattice`, `exists_degree_eq_zero_and_abelJacobi_sub_mem_periodLattice`, `abelJacobiClass_eq_zero_iff`, `exists_isThirdKind`, `isPrincipal_of_isThirdKind_period` |
| pin statements | 245, 193, 871, 82 — **1,391 lines** |
| body | the fibre/local-constancy rows (1,115, 1,031), the ball-local rows, and the surface analysis they open: `exists_eventuallyEq_evalAt_of_meromorphicAt` 771, `isPrimitiveAlong_comp_extChartAt…` 553, `exists_isUnit_det_evalAt_differentialCoeff` 507, `exists_ordDifferential_ge_neg_one…` 451, `Manifold.*` 551, `sum_fibre_evalAt…` 323, `exists_ordDifferential_eq_neg_one_of_ne` 188, `Complex.circleIntegral_*` 216 — **≈5,700** |
| home | `AbelJacobi/Criterion.lean` (new), above `Normalization.lean`; the third-kind existence in `AbelJacobi/ThirdKind.lean` |
| delivers | 126 (with AJ-3's `ord` row), and the criterion the rest stands on |
| gate | `(C₀)`, `(C₁)`, `(C₃)` stated at the reserve's generality over `IsFunctionField ℂ F`, no surface hypothesis; `exists_isThirdKind` proved from Riemann–Roch (`lSpace`/`index`), not from the pin's construction |

`exists_isThirdKind` is the only statement here with **no pin row**: the pin builds a third-kind form
inside its two Abel proofs. It is the one place where the port states new mathematics, and it is what
makes the normalization theorem's hypothesis satisfiable. Its proof is Riemann–Roch plus the residue
theorem; the ported RR block (`functionFieldRiemannRoch…`, `finiteDimensional_lSpace`) carries it.

### AJ-2 — the lattice and the mouth on a curve: (C₂) and (U)

| | |
|---|---|
| reserve rows | `periodLattice_free`, `periodLattice_finite`, `periodLattice_finrank`, `nonempty_pic0_equiv_quotient_periodLattice` |
| pin statements | 267, 106, 33, 159 — **565 lines**, most of it `.stated` (a derivation off the ported `periodLattice_realSpan`, `span_dual`, `periodMap_injective`, `finite_and_finrank_regularDifferentials_eq_genus`) |
| home | `AbelJacobi/Mouth.lean` (new), above `Criterion.lean` |
| delivers | the hypothesis of every arithmetic row in AJ-3 |
| gate | expected ≲200 port lines; if it exceeds the pin's 565 the factoring is wrong — read `exists_finset_card_le_span_eq_pathPeriodLattice` as "the ported basis of period vectors has size `2g`", not as a new finite-generation proof |

### AJ-3 — the arithmetic off the uniformization

| | |
|---|---|
| reserve rows | `natCard_torsion_quotient_eq_pow_finrank`, `natCard_torsion_eq_pow_genus`, `exists_nsmul_eq_of_uniformization`, `finite_torsion`, `abelJacobiCard_of_uniformization`, `exists_natCast_dvd_ord_of_uniformization`, `exists_nsmul_eq_of_isAlgClosed`, `finite_torsion_of_uniformization`, `exists_natCast_dvd_ord_complex_of_uniformization`, `natCard_torsion_prime_of_uniformization`, `moduleFinite_and_free_padicInt_tateModule` |
| pin statements | 109, 113, 130, 95, 61, 45, 126 — **679 lines** |
| home | `AlgebraicCurve/Pic0/TorsionCount.lean` (new), above `Pic0/Torsion.lean`; the `Place` `ord` rows stay in `Place/` |
| delivers | **327, 283, 95, 126** |
| gate | the two `moduleFinite*` rows are the pin's `pair` of consumers; they are proved from `(T)` + lattice algebra, so they must not re-open the Tate module. `(T)` is the hub: `Nat.card (Pic0.torsion K F n) = n ^ (2 * genus K F)` from `(U)` + `Submodule.natCard_torsionBy_quotient_eq_pow_finrank` + `periodLattice_finrank` |

### AJ-4 — the correspondence layer and cotangent faithfulness

| | |
|---|---|
| reserve rows | `Correspondence.divisor_mem_degZero`, `isPrincipal_divisor`, `abelJacobi_correspondence`, `correspondenceAction_eq_zero_of_firstKind_action_eq_zero` |
| pin statements | 323, 605 — **928 lines**; plus the ball-local correspondence rows (1,340, 599, 509) as body, and the general-field row 322, which is the *same statement* as 323 at an arbitrary closed field: write `(C)` once at `[IsAlgClosed 𝕂] [CharZero 𝕂]` and both pin rows are its instances |
| home | `AbelJacobi/Correspondence.lean` (new), above `Differential/CorrespondenceRegular.lean` |
| delivers | **322** |
| gate | `abelJacobi_correspondence` is *the* functoriality the modular mouth consumes; it must be stated with the lattice-stability clause (`∀ l ∈ Λ, Cᵀ l ∈ Λ`) as the reserve states it, not as a bare "up to a period" identity. The faithfulness row then follows transposition, not a second argument |

### AJ-5 — the ℍ engine: third-kind form, exponentiation, multiplier

| | |
|---|---|
| reserve rows | `exists_slashInvariant_residue_eq`, `exists_meromorphic_mul_eq_of_thirdKind`, `exists_cuspForm_mul_exp_periodOf_eq_one` |
| pin statements | 445 (step 1), 814 (step 2), 604 and 495 (step 3), 117 — **2,475 lines**. The reserve's docstrings name step 2 `ComplexPlaceDictionaryOf.exists_meromorphic_mul_eq_of_thirdKind`, which the pin does not carry: the pin's row is `ModularCurve.exists_meromorphic_smul_eq_mul_of_slashInvariant_residue` (814), and the reserve's statement is that row's content in the uniform vocabulary |
| body | the fundamental-domain analysis: `exists_invariant_localModel_dbarLogDeriv…` 1,215, `integral_dbar_mul_cuspForm_gammaFundamentalSet_eq_sidePairing` 841, `exists_mem_periodLatticeOf_tendsto_windingPairing_smoothedFundamental` 874, `integral_petersson_…` 693, the `smoothedFundamental` block (509, 478, 406), the edge integral rows (1,052, 810, 596), the `UpperHalfPlane` residue rows (410, 344, 435, 156) — **≈8,800** |
| home | `ModularCurve/Period/SlashInvariant.lean` and `ModularCurve/Period/Multiplier.lean` (new), above the ported `Period/ParabolicHoms*.lean`; the dbar/Petersson machinery in `ModularCurve/Period/FundamentalDomain.lean` |
| delivers | `(C₁)` at `X_H` together with AJ-6 — i.e. the proof of two of 817's three premises |
| gate | this is the largest package and the only one that is analysis on ℍ. Its statements are the reserve's, and the pin's `_petersson_` and `abelFibreSumOf` rows are `route` rows: the multiplier statement is to be proved from the third-kind form and parabolic-functional duality, **not** transcribed from A's Petersson route |

### AJ-6 — GAGA and the criterion at `X_H`

| | |
|---|---|
| reserve rows | `exists_realizeOf_eventuallyEq_of_meromorphic`, `abelJacobi_mem_periodLatticeOf_of_isPrincipal`, `isPrincipal_of_periodAlongOf_mem_periodLatticeOf`, (`exists_periodAlongOf_sub_mem_periodLatticeOf` — free) |
| pin statements | 88, 313, 133 — **534 lines** |
| home | `ModularCurve/XH/GAGA.lean` and `ModularCurve/XH/AbelJacobi.lean` (new), above `ComplexPlaceDictionaryOf` and `Period/*` |
| delivers | **817**'s first two premises |
| gate | GAGA is one statement (invariant meromorphic with finite nonzero cusp limits is a `q`-expansion element) and must be proved once for `X_H`, not per consumer. `(C₀)` at `X_H` is `(C₀)` read through the dictionary; `(C₁)` at `X_H` is AJ-5's multiplier statement plus the ported `exists_hasEquivariantPrimitiveOf` — neither is a new criterion |

### AJ-7 — the modular mouth, its operators, and the ℚ̄ model

| | |
|---|---|
| reserve rows | `nonempty_pic0_equiv_quotient_periodLatticeOf` (M), `mem_periodLatticeOf_of_forall_eq_neg_conj`, `exists_equivariant_pic0_quotient_periodLatticeOf`, `exists_injective_addMonoidHom_pic0_quotient_periodLatticeOf`, `exists_injective_addMonoidHom_JH_quotient_periodLattice`, the two `exists_heckeEquivariant_tateModule_tensor_periodLattice_JH` rows |
| pin statements | 817, 302, 653 — **1,772 lines**. These are the clients, not premises of the eight: 817 is one of the six consumers, 302 and 653 sit above it (§1). The pin's *variants* of the same three statements (630, 1,095, 796, 216) are not delivered rows and are not owed; the two `X_H` torsion rows are outside the demand altogether (§6.2) |
| home | `ModularCurve/XH/Mouth.lean` (new), above `XH/AbelJacobi.lean` and `XH/Inputs.lean` |
| delivers | **817** (as its own statement), **302**, **653**, and the two xH torsion rows |
| gate | the four operator clauses are one theorem (`exists_equivariant…`) with four `def`-stated predicates, per the reserve; do not split them into four theorems about four maps. `mem_periodLatticeOf_of_forall_eq_neg_conj` is the pin's fourth stability hypothesis and the only lattice-stability clause the port lacks — it is a conjugation computation on segment periods, not an analysis |
| note | this package's rows are *consumer* statements at the port's generality, not new mathematics: their proofs are the interface applied. If a row here needs more than its own silo, the interface is under-stated and that is a finding, not a wave |

### AJ-8 — the bridge between the two instances

| | |
|---|---|
| reserve rows | `exists_segmentCompatible_dual_map_periodLattice_eq`, `abelJacobi_mapDomain_eq` |
| pin statements | 684 (the divisor-level Hecke row it discharges) — **684 lines**; no pin row for either bridge statement |
| home | `ModularCurve/XH/Bridge.lean` (new), above `XH/AbelJacobi.lean` |
| delivers | **817**'s third premise |
| gate | the bridge hypothesis is the **map-level** `SegmentCompatible` (every projected segment's path integral equals the modular one modulo a period), not equality of the two lattices; lattice equality is a corollary. Proved pointwise through the derivative dictionary at `pt τ` — no global chart-change cocycle ([../aj/TOPIC-translation-a-b.md](../aj/TOPIC-translation-a-b.md) §5) |

### Summary

| package | pin statement rows | lines | reserve rows | delivers |
|---|---:|---:|---:|---|
| AJ-1 criterion (B) | 4 | 1,391 | 6 | 126 (with AJ-3) |
| AJ-2 lattice + mouth (B) | 4 | 565 | 4 | hypothesis of AJ-3 |
| AJ-3 arithmetic | 7 | 679 | 11 | 327, 283, 95, 126 |
| AJ-4 correspondence | 2 | 928 | 4 | 322 |
| AJ-5 ℍ engine | 5 | 2,475 | 3 | 817 |
| AJ-6 GAGA + criterion at `X_H` | 3 | 534 | 4 | 817 |
| AJ-7 mouth + operators | 3 | 1,772 | 7 | 817, 302, 653 |
| AJ-8 bridge | 1 | 684 | 2 | 817 |
| **total** | **29** | **9,028** | **41** | 8 demand rows |

The 41 reserve rows are the 45 `sorry` declarations of
`Reserve/AbelJacobi/Uniformization.lean` minus the one carried (§6.1) and the three not on the D–S path
(§6.2); the count is a check, not a second measurement.

## 5. Order, critical path, parallelism

Two chains, and they meet only at 817:

```
AJ-1 → AJ-2 → AJ-3            → 126, 327, 283, 95        (curve side)
AJ-4 (independent)            → 322
AJ-5 → AJ-6 → AJ-7            → 817 → 302 → 653          (modular side)
AJ-8 (after AJ-5 step 1, AJ-6) → 817
```

* **AJ-5 is the critical path by size** (≈2,475 of statements over ≈8,800 of analysis) and it depends on
  nothing in this order except the ported dictionary interface. Start it first and run it in parallel
  with AJ-1/AJ-2/AJ-3, which are the cheap chain.
* **AJ-1 → AJ-2 → AJ-3 is a strict chain** and it alone delivers four of the six consumers. It is the
  natural first delivery: three waves, four consumers, and the mouth (817) is not needed for any of
  them.
* **AJ-8 cannot start before AJ-6's `(C₀)`/`(C₁)` at `X_H`** — the bridge's statement is the dictionary
  comparison of those two maps — but its proof needs only the derivative dictionary, so it can be written
  against statements that are `sorry`-free by then.
* **AJ-7 last.** Its rows are the interface applied; writing them earlier would transcribe statements
  whose premises are still `sorry`, which is exactly the scaffolding the remainder note §5.6 warns about.

Checkpoints, reported to the manager and not polled:

| checkpoint | after | evidence |
|---|---|---|
| C1 | AJ-3 | 126, 327, 283, 95 re-read at `needed 1`; `check_port` clean on the new modules; axioms probe on the four rows |
| C2 | AJ-4 | 322 and its complex twin 323 at `needed 1`; `(C)` proved **once** at `[IsAlgClosed 𝕂] [CharZero 𝕂]`, the two pin rows being its instances |
| C3 | AJ-5 | the three engine rows axiom-clean; `dedup.py` on `ModularCurve/Period/` reads 0 clusters |
| C4 | AJ-6 + AJ-8 | 817's three premises ported; the reserve's §6 rows shrink to AJ-7's list |
| C5 | AJ-7 | 817, 302, 653 at `needed 1`; the reserve's `sorry` count 45 → 4 (the carried row and the three not on the path, §6.1–6.2) |

## 6. Out of scope, priced

Named so that no package claims a consumer it does not deliver.

1. **The Weil-pairing consumer — `exists_weilPairing_of_divisible` (the one reserve row no package
   owns).** Its pin row is `AlgebraicCurve.Pic0.exists_weilPairing` (553), and its mathematics is the
   divisorial pairing plus Weil reciprocity, both ported (`Pic0/WeilPairing.lean` 911,
   `Pic0/DivisorialPairing.lean` 542, `WeilExchange/WeilReciprocity.lean` 127), together with
   divisibility, which is AJ-3. It is not one of the six consumers, it is not on their path, and its own
   premises are `AlgCurve.DivisorialWeilPairingData.*` rows of the pairing subject rather than of this
   one — so it is carried, to be taken up with the pairing's own order (with the definition-layer item
   below, which its statement reads). A reader who wants it delivered should price it as AJ-3 plus a
   small pairing assembly, not as an A–J row.
2. **Three reserve rows that no D–S row reaches.** `nonempty_torsion_equiv_zmod` (the `(ℤ/n)^{2g}`
   packaging of `(T)`+`(D)`+`(F)`), `finite_torsion_xH` and `natCard_torsion_xH`. Measured: the first has
   no pin node and no consumer; the second's pin counterpart `ModularCurve.finite_torsion_jOne` (80) is in
   no demand row's closure; the third's (142) is outside the head's cone as well as absent from `R`. They
   are owed for the subject's completeness and are **not** priced in this order — a cut that drops them
   loses nothing on the demand. If the subject is wanted whole, 142 is the expensive one: its pin proof
   routes through the Riemann form and drags 527 nodes / 126,007 lines, so the interface's route (re-prove
   the count from `(T)` at `X_H`) is the cheap one and is what the reserve states.
3. **The order dictionary (13,710 lines, decision D1).** The §6 rows are stated in
   `ComplexPlaceDictionaryOf`'s vocabulary and their proofs need the rows that compute orders:
   `two_mul_ramification_eq_card_stabilizer` 1,115, `heckeDivHBar_single_pt` 1,215,
   `exists_realizeOf_mul_deriv_realizeOf_eq_div_add_gammaH` 625, `pt_eq_pt_iff_gammaH` 207, the
   `card_stabilizer`/`ramification` family, and the `Place` order rows behind them. They are not A–J
   mathematics and they are not in `ComplexPlaceDictionary{,Of,Point,Action}` (2,136 lines today). Either
   AJ-5/AJ-6 own them (§9, D1) or a separate order-dictionary package supplies them first.
4. **The `q`-expansion column (2,277).** `exists_modularForm_eventuallyEq_div_of_meromorphic_of_finiteIndex`
   659 and the `ModularForm.exists_gammaH_*` family. Owned by the q-expansion/jq subject; a consumer of
   GAGA's output, not a premise of it.
5. **`XMult` (36 rows / 22,537).** Holds the `TateCurve` column, not A–J. Its own study is
   [TOPIC-remainder-top-down.md](TOPIC-remainder-top-down.md) §4.1.
6. **The definition layer** ([TOPIC-remainder-top-down.md](TOPIC-remainder-top-down.md) §6):
   `Def_AlgebraicCurve_JacobianH1Autoduality` (37),
   `Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial` (23), `Def_FreyPackage_GaloisRep` (3),
   `Def_Compat_Mathlib430` (23). None is on the eight rows' path; the pairing data is what the *Weil
   pairing* consumer of item 1 reads.
7. **The `ModularForm` twin column** (six nodes / 3,778). Mechanical transcription; on the G8 rows.
8. **Descent and the reduction.** The `ℂ → K̄` descent is ported (`Pic0/BaseChangeDescent.lean`,
   `IsCurveOver/ConstantFieldExtension.lean`), and it is how the arithmetic clauses `(T)`, `(D)`, `(F)`,
   `(C)` reach the pin's generality — so the general-field forms of the consumers are not separate A–J
   work. The reduction mod `ℓ` — the congruence identifying arithmetic Frobenius with the Hecke operator,
   and the inertia action on the torsion — is **not** ported and is not A–J
   ([../Reserve/AbelJacobi/Uniformization.lean](../Reserve/AbelJacobi/Uniformization.lean) header, third
   item). No row in this order reads it.
9. **`PeriodPair`, `HeckeEis` cocycles, the `Polynomial` root identity (1,290).** These appear in the
   50,881 as premises of A's winding-pairing/Petersson argument. They belong to their own subjects; a
   port that needs them should prove them where they live, and AJ-5 should be written so that it needs
   the *statement* it wants from them, not their developments.

## 7. Discipline — the standard, applied

1. **No translations inside A–J.** The pin states this subject twice (A on `X_H`, B on a Riemann
   surface) and the port states it once. So no row here is ported from a pin `S_` file: the reserve's
   statement is the target, the pin's `S_` file is the argument to be read, and the pin's
   `_complex`/`_jH` twins are *instances*, not separate rows. Concretely: the eight outbound rows are
   transcribed (their statements are fixed by the pin — they are the demand's own vocabulary), and
   everything below them is proved in the reserve's vocabulary.
2. **`route` rows are replaced, not transcribed.** The ledger's dispositions
   ([../Reserve/AbelJacobi/Interface.lean](../Reserve/AbelJacobi/Interface.lean) §5, §6, §9) name which pin
   rows are a *proof* of a statement the port already has: the fibre local constancy (1,115, 1,031), the
   ball-local correspondence (1,340, 599, 509, 605), the Petersson multiplier route (548, 281, 242), the
   `abelFibreSumOf` route (1,547, 100). None of them is a statement to be written. Their mathematics is
   owed at proof level; their names are not.
3. **One proof per statement.** The reserve's `(C₀)`/`(C₁)` are stated once over `IsFunctionField ℂ F`
   and once at `X_H`; the `X_H` pair is the general pair read through the dictionary. If a package ends up
   proving the same thing twice, the second copy is the bug.
4. **The reserve shrinks; it does not grow.** Each row is proved at its port home and the reserve's copy
   is deleted. When `Uniformization.lean` holds no `sorry`, both `Uniformization.lean` and
   `Interface.lean` go, and `Reserve/AbelJacobi/Normalization.lean` (the base-point adapter, real
   mathematics with no consumer) stays. No reserve module is ever a home for new work.
5. **Wiring.** A transcribed demand row lives in a `spec-pin:`-wired module and is checked; a proved
   reserve row lives where the subject lives. A new module with no wire is tier 3 and gated by nothing —
   do not put a delivered consumer in one.
6. **Hygiene of the usual kind.** No tree build, one cascade per wave, `dedup.py`/`move_dead.py` on
   touched modules, `#print axioms` on every headline, no inline comments, docstrings only. A row that
   reads `needed 1` under a scaffold is scaffolding (§5.6 of the remainder note): `--unport` it in the
   read that reports it.

## 8. Acceptance

A package is delivered when

* its reserve rows are proved, the pin's statement (or the reserve's, for the four rows with no pin
  counterpart) is reproduced **verbatim in the uniform vocabulary**, and the reserve's copies are
  deleted;
* `#print axioms` on every new headline reads `[propext, Classical.choice, Quot.sound]`;
* the consumer it delivers re-reads at `needed 1`, quoted with the command, and the reading is taken
  with the scaffold rows `--unport`-ed;
* `check_port` is 0 mismatch / 0 missing on every wired module touched, and `dedup.py` on the touched
  directory reads 0 clusters;
* no new module is unwired without the tier-3 register entry, and no `Def_*` gap was opened (§6.6).

The whole order is delivered when the six consumers re-read at `needed 1`, 302 and 653 follow, and
`Reserve/AbelJacobi/Uniformization.lean` holds no `sorry`.

## 9. Decisions this order does not take

**D1 — does AJ-5/AJ-6 own the order dictionary?** The eight outbound rows' *statements* only need the
dictionary's interface (ported). Their *proofs* need ~13,710 lines of order rows the port does not have.
Two answers: (a) the A–J order owns them — it is then ~31k of A–J work plus ~21k of dictionary, and the
two must be sequenced (the dictionary is a premise, so it goes first); (b) the dictionary is a separate
subject with its own order, and AJ-5/AJ-6 are written against a dictionary interface strong enough to
state them, with the order computations supplied later. (a) is honest about the price; (b) is honest about
the subject boundary. This order assumes (b) for pricing and says so: **the 50,204 in §2 includes the
13,710, and the A–J packages are the other 36,494** — of which ≈33,500 is this order's own mathematics and
the rest is the `q`-expansion column and the foreign drag (§6.4, §6.9). Taking (a) changes no package,
only the order.

**D2 — `exists_isThirdKind` from Riemann–Roch, or from the pin's construction?** The statement has no pin
row. The pin builds such a form inside each Abel proof (twice). The port states it once. Taking the RR
route keeps the "one proof per statement" rule and makes the normalization's hypothesis satisfiable
generally; taking the pin's route means two constructions. This order assumes RR, and it is the only
new mathematics the port states here.

**D3 — the bridge's home and public shape.** `SegmentCompatible` is stated over a `SH ≃ₗ[ℂ] FirstKind`
dictionary. Whether the port exports the *lattice* equality, the *map*-level statement, or both is a
public-API decision with a real cost (the reserve currently states both, with the map-level one as the
hypothesis). This order assumes the reserve's shape: map-level is the hypothesis, lattice equality the
corollary.

**D4 — the ℚ̄ mouth rows.** 302 and 653 are in the demand and are delivered by AJ-7, but their statements
are the pin's, not the interface's, and their proofs are the descent's plus the interface. If the D–S
side re-wires 302 onto 817 directly, AJ-7 loses two rows. That is a D–S decision, not an A–J one; AJ-7
is priced with them.

## 10. Reproducing the figures

From the repo root; the instruments are `tools/deps`, the Python runs from the repo root. Nothing here
needs a Lean build.

**The consumers' interface (§1).** For each of the six rows: `needed`, and the unported direct premises.

```python
import json, sys
sys.path.insert(0, 'tools/deps')
import frontier
fr = frontier.Frontier(); pay = fr.pay; F = fr.frontier()
for t in ["ModularCurve.exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf",
          "ModularCurve.moduleFinite_and_free_padicInt_tateModule_jH",
          "ModularCurve.moduleFinite_padicInt_tateModule_jOne",
          "AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero",
          "AlgebraicCurve.Place.exists_natCast_dvd_ord_sub_single_sub_single_complex",
          "AlgebraicCurve.Pic0.finite_torsion_of_isAlgClosed_of_charZero"]:
    i = pay.pid(t)
    need = fr.closure(i) - F
    print(f"{pay.qual(i).split('.')[-1][:40]:42s} {len(need):3d} / {pay.total_lines(need):6d}")
    for p in sorted(set(pay.cites(i)) - F, key=lambda p: -pay.lines(p)):
        print(f"      {pay.lines(p):5d}  {pay.qual(p)}")
```

**The eight rows, and the six external consumers (§1).** Intersect each demand row's direct premises with
`ds_prunable.removed(pay, cone)`. On the **pruned** demand (`build/needed_after_af131.json`, written with
`--ds`) exactly six rows have such a premise set — 3, 1, 1, 1, 2 and 1 premises — and no other row has
any; on the **unpruned** demand the same computation returns 27 rows, 21 of which are A–J rows
themselves, which is the whole point of §1.1.

```python
import json, sys
sys.path.insert(0, 'tools/deps')
import frontier, ds_prunable
fr = frontier.Frontier(); pay = fr.pay; F = fr.frontier()
head = pay.pid(ds_prunable.TARGET); cone = fr.closure(head)
R = ds_prunable.removed(pay, cone)
pruned = [pay.pid(q) for q in json.load(open('tools/deps/build/needed_after_af131.json'))['needed']['names']]
unpruned = cone - F
for label, dem in (("pruned", pruned), ("unpruned", unpruned)):
    hits = [(i, sorted(set(pay.cites(i)) & R)) for i in dem]
    hits = [(i, h) for i, h in hits if h]
    print(label, len(hits), sum(pay.lines(p) for _, h in hits for p in h))
# pruned   6 2804   (8 distinct premises / 2,691 lines: 113 is cited by two rows)
# unpruned 27 18206  (30 distinct premises; 21 of the 27 rows are A–J rows themselves)
```

**The two reads of the demand (§1.1).** The authoritative figures are the instrument's own, and both are
one command:

```bash
cd tools/deps
python3 frontier.py --target DeligneSerre.exists_galoisRep_of_weightOne_qCoeff_hecke_eigen
#   cone 2,308 / 1,089,430; avoided R 0 (no --ds); needed [F terminal] 185 / 82,737
python3 frontier.py --ds --target DeligneSerre.exists_galoisRep_of_weightOne_qCoeff_hecke_eigen
#   cone 2,103 /   982,173; avoided R 140 / 74,620; needed [F terminal]  58 / 32,895
```

`ds_prunable.py` run bare prints the set itself: `R_DS: 44 nodes / 30570`, `prunable: 205 / 107257`.
Note which column to quote: the *terminal* reading is the one the note's 58 / 32,895 matches, and
`needed [literal]` (70 / 36,270 pruned, 197 / 86,112 unpruned) is the closure-minus-`F` figure — the
difference is the ported nodes that are terminal, so quoting one against the other silently adds rows.

**The D–S-scoped closure (§2).** The eight rows themselves, no other statement rows: union their closures,
subtract the frontier. That is the whole of the price.

```python
import sys
sys.path.insert(0, 'tools/deps')
import frontier
fr = frontier.Frontier(); pay = fr.pay; F = fr.frontier()
EIGHT = """
ModularCurve.ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal
ModularCurve.ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH
ModularCurve.ComplexPlaceDictionaryOf.exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf
AlgebraicCurve.Pic0.abelJacobiCard_genus
AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero_complex
AlgebraicCurve.exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice
AlgebraicCurve.Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice
AlgebraicCurve.Pic0.natCard_torsion_prime_eq_pow_genus_complex
"""
ids, missing = pay.ids([n for n in EIGHT.split() if n])
assert len(ids) == 8 and not missing
Cl = set().union(*[fr.closure(i) for i in ids])
need = Cl - F
print(len(need), pay.total_lines(need))          # 132  50,881
# the twin correction (§2): 677 is delivered under the port's own name
t = pay.pid("AlgebraicCurve.exists_regular_pathIntegral_sub_eq_of_abelJacobiDiv_mem_pathPeriodLattice")
print(len(need - {t}), pay.total_lines(need - {t}))   # 131  50,204
# the leaf rows: every premise ported, only the local proof missing
leaf = [i for i in need if (fr.closure(i) - F) == {i}]
print(len(leaf), pay.total_lines(leaf))              # 55   16,858
```

The by-subject table of §2 comes from bucketing that same `need` by keyword (`period`, `abelJacobi`,
`thirdKind`/`slashInvariant`/`multiplier`, `dbar`/`petersson`/`winding`/`Fundamental`,
`qExpand`/`jq`/`PhiGen`, `ComplexPlaceDictionaryOf`/`ord_`, `torsion`/`nsmul`, else); the bucketing is a
keyword rule and is quoted as indicative, never as a decision. The four rows dropped from the earlier
33-row reading (`817`, `302`, `80`, `142`) are exactly the ones §6.1–6.2 price as not-on-the-path.

The three exclusions are measured, not assumed: adding 109, 130, 302 or 817 adds `+0`, 216 adds
`+1 / 216`, 653 `+1 / 653`, 796 `+2 / 1,528`, and the two `ℚ̄` rows bring 318 nodes / 100,914
(`levelAut` alone routes into `jBar`/level), while 142 brings 527 nodes / 126,007 (`RiemannForm`).

**The eight unblocked (§0.5).** Recompute the remainder note's `X` set (its §9 recipe) and intersect with
the eight A–J rows and 302/653: the intersection is empty.

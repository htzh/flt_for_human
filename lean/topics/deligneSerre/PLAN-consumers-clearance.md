# The six D–S consumers of Abel–Jacobi: what is delivered, and what is assembly

**Status: understanding + write order, 2026-12-07; the B side corrected the same day.** The analytic
engine of Abel–Jacobi is delivered on both sides. What the D–S column still has is **six rows to write
over that delivered material**, and on side B they are not all cheap assemblies: the pin rows they rest
on run from 82 to 1,340 lines each, and the side's pruned debt is 23 rows / 10,009 raw lines plus the
engine rows below it ([TOPIC-b-side-spellings](TOPIC-b-side-spellings.md) §3). This note says which side
each of the six belongs to, which delivered rows it will cite, and exactly which rows between it and the
tree still have to be written — measured, per row, as how many of its premises are already ported, and,
on side B, in which of the side's two spellings that measurement is taken.

It is the D–S-side counterpart of the A–J survey [../aj/PLAN-consumers.md](../aj/PLAN-consumers.md);
the costing unit for the rows below is [WORKORDER-AJ1](WORKORDER-AJ1-uniformization-closeout.md) §1–§2.
Pin `anthropics/fermats-last-theorem@aa2d8b3`, port `mathlib v4.34.0`; §6 reproduces §2–§3.

## 0. The frame — four things that are settled, and the words that misled the earlier drafts

1. **Abel–Jacobi is delivered, in two independent developments.** *Side A* is the modular one:
   `ModularCurve/Period/*` (the period lattice and its rank, the period sums, the Hecke Abel–Jacobi
   rows, the fibre sum and its constancy, the mouth) over `ModularCurve/ComplexPlaceDictionary*`.
   *Side B* is the generic-curve one: `AlgebraicCurve/AbelJacobi/*` (the field datum and surface, the
   integral's calculus, the frame and its existence, the normalization, third-kind existence, the
   reciprocity, the real span) and `AlgebraicCurve/Pic0/*` (torsion, base change and descent, the
   divisorial pairing and the Weil pairing). Both are in the tree, `sorry`-free, and are what the rows
   below cite.

2. **There is no bridge between the sides, and that is a fact about the subjects, not a debt.** No
   dictionary identifies `periodLattice (XH M H)` with `ΛH M H`, and none is wanted: a consumer is
   served by *its own* side. The route that once proposed such a dictionary is retired — its modules
   are kept in `Reserve/AbelJacobi/` as the record, their headers say so, and nothing live uses them.
   "No bridge" is therefore **not** a work item, and it is not a reason to prove anything twice.

3. **`Reserve/AbelJacobi/{Uniformization,Interface}.lean` are the interface register, not owed
   mathematics.** They state the pin's rows at the pin's generality with `sorry` bodies — a `sorry`
   there is a statement placeholder, and `Interface.lean`'s `stated` dispositions say which reserve
   statement carries which obligation. The content a D–S consumer needs lives in the tree under the
   port's own names (§1). Two of the 38 `sorry` rows are not placeholders but proved:
   `exists_isThirdKind` (four lines from the ported pin row) and
   `exists_regular_sub_period_mem_two_pi_I_mul` (one line citing `AbelJacobi/Normalization.lean`).

4. **Side B is stated twice, and the dependency tools see one spelling only.** The pin states the
   criterion on the coordinate model (`abelJacobiDiv b P₀ D`, `pathPeriodLattice b`, a basis `b`, and
   an explicit ten-hypothesis instance bundle); the port states it on the basis-free model
   (`abelJacobi P₀ D`, `periodLattice F`, the one hypothesis `IsFunctionField ℂ F`) in
   `AbelJacobi/{Surface,Periods,Frame,FrameExistence,Normalization,PeriodLatticeReal}`, which carry no
   `spec-pin:` wire because the pin has no node for them. Two rows already in the tree move between the
   spellings — `abelJacobiDiv_apply_basis` and `map_coordinates_periodLattice` — so a row of one
   spelling is a short deduction from the other. But `frontier.py` counts a pin node as ported by a
   *name* match, so the port's spelling is invisible to it: 2 of the 69 declarations in those six
   modules carry a pin node's last name, and the delivered 677 (`exists_regular_sub_period_mem_two_pi_I_mul`)
   reads as unported. §3's figures below are therefore the **pin spelling's** premise closure and
   nothing more; [TOPIC-b-side-spellings](TOPIC-b-side-spellings.md) has the per-row mapping, the
   rows this section first missed, and the ordinary port debt underneath them.

So: **there are no A–J obligations left in D–S.** What is left is writing rows. The useful measurement
is not "is this pin row ported" (under its pin name, usually not) but **how many of a row's premises are
already in the tree**; that fraction decides whether the row's proof still needs new mathematics. It does
not decide the size of the row — on side B that is the whole correction — so §3 gives both, and §4's
order reads them together.

## 1. The delivered inventory the six cite

| side | modules | what they give |
|---|---|---|
| **A** (modular) | `ModularCurve/Period/{PeriodLatticeBasis,PeriodLatticeRank,PeriodLatticeSpan,PeriodSumDivisor,AbelFibreSum,AbelFibreConstancy,AbelJacobiMap,HeckeAbelJacobi}`, `ModularCurve/ComplexPlaceDictionary*`, `ModularForms/Analytic/{CuspFormResidue,LevelOneResidue,PeriodicVanishing,SlashInvariantResidueSum}` | the period lattice and its rank, the period sums, the Hecke Abel–Jacobi rows, the fibre sum and its local constancy, `Pic⁰(X_H) ≅ Dual ⧸ Λ` *modulo the two Abel directions*, the place dictionary and its order law, the `ℍ`-level residue theorem |
| **B** (generic curve) | `AlgebraicCurve/AbelJacobi/{Surface,PathIntegralCalculus,Periods,Frame,FrameExistence,Normalization,ThirdKindExistence,PrimitiveAlong,Reciprocity,ReciprocityRaw,PeriodLatticeReal,PeriodLatticeSpan}`, `AlgebraicCurve/Pic0/{Torsion,BaseChange,BaseChangeDescent,DivisorialPairing,WeilPairing}`, `AlgebraicCurve/Differential/*`, `AlgebraicCurve/Place/*` | the curve from `IsFunctionField ℂ F`, the path integral and its calculus, the frame of loops and its existence, the normalization, third-kind existence, the real span, torsion finiteness at prime powers, base change and descent, the divisorial and Weil pairings |

The wired half of the table is `spec-pin`-wired and axiom-clean, and that is what lets its rows be
read, counted and transcribed: `AbelJacobi/{PathIntegralCalculus,PathPrimitive,PrimitiveAlong,PeriodLatticeSpan,Reciprocity,
ReciprocityRaw,ThirdKindExistence}`, `Pic0/*`, `Differential/*`, `Place/*`. The other six B modules —
`AbelJacobi/{Surface,Periods,Frame,FrameExistence,Normalization,PeriodLatticeReal}`, i.e. the datum, the
basis-free period vocabulary, the frame and its existence, the normalization and the real span — carry
**no** wire and no pin node, by construction (§0.4). They are the B side's real content and the reason
that side cannot be read off a frontier ([TOPIC-b-side-spellings](TOPIC-b-side-spellings.md) §1).

## 2. The six consumers

Measured: a demanded row of the `--ds` read that cites a row of the pruned complex-analytic set. One is
side A (817), **three are side B** (322, 126, 95), and the two `Pic0`-arithmetic ones (327, 283) are
side-A rows whose *content* is side B's arithmetic — which is exactly why the sides are separate and why
nothing is transported.

| consumer | side | delivered vs to write |
|---|---|---|
| `ModularCurve.exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf` (817) | A | **delivered:** `exists_mapDomain_eq_heckeDivHBar_…` (the Hecke divisor row), the place dictionary, `addSubgroupClosure_range_periodAlongOf_eq_top`, `exists_hasEquivariantPrimitiveOf`, and `AbelJacobiMap`'s assembly. **to write:** `(C₀)` 313, `(C₁)` 133 |
| `ModularCurve.moduleFinite_and_free_padicInt_tateModule_jH` (327) | A + B arithmetic | **to write:** `Pic0.abelJacobiCard_genus` 113 |
| `ModularCurve.moduleFinite_padicInt_tateModule_jOne` (283) | A + B arithmetic | same 113 |
| `AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero` (322) | B | **delivered:** `hasCanonicalDivisor_of_isCurveOver`, `Differential.correspondence_mem_regularDifferentials`, the charted order law, `finite_and_finrank_regularDifferentials_eq_genus`. **to write:** `…_complex` 323, whose own gap is 605 and 193 |
| `AlgebraicCurve.Place.exists_natCast_dvd_ord_sub_single_sub_single_complex` (126) | B | **delivered:** `AlgebraicCurve/Pic0/Divisibility.lean` over `(C₁)` (`ConverseAbel`) and `(C₃)` (`JacobiInversion`); axiom-clean, statement-checked |
| `AlgebraicCurve.Pic0.finite_torsion_of_isAlgClosed_of_charZero` (95) | B | **delivered:** `AlgebraicCurve/Pic0/FiniteTorsion.lean` — finiteness at `ℂ` from `(C₀)`+`(C₁)`+`periodLattice_finite` (no count, no `(U)`), then the ported descent/extension card equalities; axiom-clean, statement-checked |

The B cells above name only pin-spelled rows, and only those that are already in the tree. The B side
also holds delivered rows the cells cannot mention, because they are stated in the port's own vocabulary
and have no pin node: 677's content is `exists_regular_sub_period_mem_two_pi_I_mul`
(`AbelJacobi/Normalization.lean`), third-kind existence is the ported pin row plus a four-line
`exists_isThirdKind`, and the real span is `periodLattice_realSpan`. Conversely the "to write" entries
are not closed — 126's `193` waits on `82`, and `82` on `1129` and `771`; 95's `61` waits on `33` and
`109`, and `33` on `159`, which waits on `(C₀)` 245. The transitive graph is §3; the spelling question is
[TOPIC-b-side-spellings](TOPIC-b-side-spellings.md).

## 3. The rows to write, with what each still lacks

The fraction is **premises already ported / premises**, by count; the "still absent" column is what the
row itself waits on. *n/n* means the row's **premise closure**: the pin's own proof stays inside ported
material, so the row can be transcribed instead of re-founded. It is not a size: 871 at 5/5 is still 871
lines of pin proof (0.8 × 871 ≈ 696 port lines). A row whose content is already delivered under a port
name is a `C` row instead, and §3's fraction does not say so — 677 is the case.

| row | lines | ported/total | still absent |
|---|---:|---|---|
| `AlgebraicCurve.exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice` (`(C₃)`, B) | 871 | **5/5** | — |
| `AlgebraicCurve.exists_regular_pathIntegral_sub_eq_of_abelJacobiDiv_mem_pathPeriodLattice` (B) | 677 | **5/5** | — delivered in the port spelling (`Normalization`): **C**, ≈20 |
| `ModularCurve.abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer` (forward Abel assembly, A) | 415 | **3/3** | — |
| `ModularCurve.ComplexPlaceDictionaryOf.two_mul_ramification_eq_card_stabilizer_gammaH` (A) | 30 | — | delivered under a port name (`OrbitStabilizer`, `CardStabilizerRamification`): an adapter, not a proof |
| `ModularCurve.ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal` (`(C₀)`, A) | 313 | 5/8 | 1073, 415, 30 |
| `ModularCurve.ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH` (`(C₁)`, A) | 133 | 3/5 | 219, 117 |
| `AlgebraicCurve.abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal` (`(C₀)`, B) | 245 | 0/1 | 1115 |
| `AlgebraicCurve.eventually_abelJacobiDiv_fibre_sub_mem_pathPeriodLattice` (B) | 1,115 | 6/9 | 599, 323 `sum_fibre_evalAt…`, 156 |
| `AlgebraicCurve.Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice` (`(C₁)`, B) | 193 | 3/5 | 677, 82 — its pin proof is a three-call assembly over four small glue rows: **C**, ≈60–100 |
| `AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero_complex` (B) | 323 | 6/8 | 605, 193 |
| `AlgebraicCurve.abelJacobiDiv_correspondence_sub_vecMul_mem_pathPeriodLattice` (B) | 605 | 5/7 | 1340, 599 |
| `AlgebraicCurve.exists_ball_abelJacobiVec_sub_sub_mem_pathPeriodLattice` (B) | 599 | 5/5 | — |
| `AlgebraicCurve.exists_ball_abelJacobiVec_restrictAlong_sub_sub_mem_pathPeriodLattice` (B) | 509 | 4/6 | 599, 246 |
| `AlgebraicCurve.exists_ball_abelJacobiDiv_correspondence_sub_sub_mem_pathPeriodLattice` (B) | 1,340 | 11/17 | 156, 938, 246, 286, 60, 509 |
| `AlgebraicCurve.exists_abelJacobiDiv_sub_mem_pathPeriodLattice_and_image_mem_nhds` (B) | 1,031 | 4/4 | — |
| `AlgebraicCurve.Pic0.exists_addEquiv_quotient_submodule_of_chartedSpace_complex` (the pin's `(U)`: packaging over `(C₀)`, `(C₁)`, `(C₃)`, not a fourth obligation, B) | 159 | 2/6 | 106, 245, 193, 871 |
| `AlgebraicCurve.discreteTopology_pathPeriodLattice_and_span_eq_top` (B) | 106 | 1/2 | 267 |
| `AlgebraicCurve.exists_finset_card_le_span_eq_pathPeriodLattice` (B) | 267 | 0/3 | 507, 1031, 193 |
| `ModularCurve.exists_tendsto_realizeOf_smul_of_forall_ord_eq_zero` (A) | 1,073 | 2/3 | one 102-line row |
| `ModularCurve.ord_eq_zero_of_not_mem_of_realizeOf_tendsto` (A) | 219 | 5/9 | 4 rows |
| `ModularCurve.ComplexPlaceDictionaryOf.exists_meromorphic_meromorphicOrderAt_eq_of_…_gammaH` (A) | 117 | 2/5 | 445, 814, 495 |
| `AlgebraicCurve.Divisor.isPrincipal_of_forall_pathIntegral_eq_two_pi_I_mul` (B) | 82 | 0/2 | 1129, 771 |
| `AlgebraicCurve.exists_meromorphicOrderAt_eq_of_forall_pathIntegral_eq_two_pi_I_mul` (B) | 1,129 | 4/5 | 553 |
| `AlgebraicCurve.Pic0.abelJacobiCard_genus` (B) | 113 | 0/2 | 130, 45 |
| `AlgebraicCurve.Pic0.natCard_torsion_prime_eq_pow_genus_complex` (B) | 61 | 0/2 | 109, 33 |
| `AlgebraicCurve.Pic0.exists_nsmul_eq` (B) | 130 | 0/1 | 267 |
| `AlgebraicCurve.Place.exists_natCast_dvd_ord_sub_single_sub_single` (B) | 267 | 6/7 | 126 |
| `Submodule.natCard_torsionBy_quotient_eq_pow_finrank` (B) | 109 | leaf | — (lattice algebra) |
| `AlgebraicCurve.Pic0.natCard_torsion_prime_eq_pow_genus` (B) | 45 | 4/5 | 61 |
| `AlgebraicCurve.Pic0.exists_addEquiv_quotient_submodule_complex` (B) | 33 | 1/2 | 159 |

The B block above is the first draft's twelve rows plus the eleven it omitted from the row list: `245`,
`1115`, `599`, `509`, `1340`, `1031`, `159`, `106`, `267` (both the `Place` row and the
`exists_finset_card_le_span` row are 267 lines, and the first draft named only one of them, in a cell),
`1129` — the second-largest item on this side at 1,129 lines, cited by 82 — and it is 23 rows /
10,009 raw lines in all. It is now closed under its own `still absent` column *except* for eleven rows
that are not in the pruned set at all — ordinary port debt, 4,391 raw lines, nine of them named in a cell
and two (`376` ← `175`) below 771: `Place.evalAt_trace_eq_sum_fiber`
938, `exists_eventuallyEq_evalAt_of_meromorphicAt` 771, `isPrimitiveAlong_comp_extChartAt_…` 553,
`exists_isUnit_det_evalAt_differentialCoeff` 507,
`Manifold.exists_ne_zero_and_sum_mul_eventuallyEq_zero_of_degree_lt_card` 376, `sum_fibre_evalAt…` 323,
`ord_sub_algebraMap_eq_analyticOrderNatAt_chartRead` 286, `continuous_restrictAlong` 246,
`Manifold.exists_forall_eventuallyEq_const_of_meromorphicOrderAt_nonneg` 175,
`circleIntegral_mul_deriv_div_sub_eq_sum_analyticOrderNatAt` 156,
`circleIntegral_div_sub_eq_sum_div_deriv` 60. [TOPIC-b-side-spellings](TOPIC-b-side-spellings.md) §3
lists them with their glosses and prices the whole B side.

Read the table as a write graph, not a list. Its **roots** — the only places where a proof has to be
found rather than assembled — are the leaf 109, `1129` ← `553` and `771` ← `376` ← `175`,
`245` ← `1115`, `599`, `1031`, `267`, and the three `ℍ`-engine rows 445 / 814 / 495. They are exactly
[AJ1](WORKORDER-AJ1-uniformization-closeout.md) §2's rows 11–21 (side B) and W6's rows 28–32 (side A),
which is why AJ1's costing unit — *where the proof comes from and what it costs*, source `A`
(transcribe the pin: 0.8 × its `S_` lines), `B` (write from math/032), `C` (cite the port) — is the right
instrument for them, and a frontier read is not. On side B the labels fall out of the row rather than
out of the vocabulary: every pruned row whose `S_` proof is route-free is `A` (871, 1129, 599, 605, 1340,
245, 1115, 1031, 267, 82, 109, 61, 45, 130, 113, 33, 159, 106, 509, 323); `677` and `193` are `C`
because the tree already has their content; nothing on this side is `B`.

## 4. Order

The sides are independent, so the six split into two parallel orders.

**Side A → `817`.** `415` (assembly) → `30` (adapter) → `1073`, whose one missing premise is a 102-line
row → `313` (`(C₀)`). Then `133` (`(C₁)`): `219` ← 4 rows, and `117` ← `445`/`814`/`495`, which is the
pin's multiplier/Petersson route. `133` is the one row in the graph whose proof is a genuine choice —
the pin's multiplier route, or the port's exponentiation chain (AJ2 §2.3; third kind and normalization
already delivered) — and AJ2 §2.3's argument for the chain stands. `327` and `283` wait on side B's `113`.

**Side B → `126`, `95`, `322`.** `677` first, and not as a transcription: its content is delivered, so
it is a `C` row (≈20 lines through `abelJacobiDiv_apply_basis` and `map_coordinates_periodLattice`,
[TOPIC-b-side-spellings](TOPIC-b-side-spellings.md) §0). Then the exponentiation chain, which is the
order's real wall: `82` ← `1129` ← `553`, and `771` ← `376` ← `175` — 82 + 1,129 + 553 and
771 + 376 + 175 raw lines, all transcribable (`A`), so ≈2,470 port lines. `193` is then a `C` row (its
pin proof is three calls). `871` is an `A` row of 871 lines: 5/5 premises, but a full proof body.
`322`: `323` ← `605` ← `1340`, `509`, `599` — `(C₁)` only, so this runs beside everything else.

`126` itself is already written, in scratch (65 lines, untracked), over `(C₁)` and `(C₃)` alone — the
pin's statement with its `spec-pin:` wires, six `have`s
([TOPIC-b-side-spellings](TOPIC-b-side-spellings.md) §3.4), and the architecture of this section — consumer
at the pin's statement, everything below it in the uniform vocabulary — is confirmed on the cheapest node.
**Both rows are now in the tree**, and 126 is homed: `(C₁)` is `AbelJacobi/ConverseAbel.lean`, `(C₃)` is
`AbelJacobi/JacobiInversion.lean`, and the consumer is `AlgebraicCurve/Pic0/Divisibility.lean` (67 lines,
`spec-pin`-checked, axiom-clean — no `sorryAx`, which the scratch still had). `95`'s bottom was likewise complete (`ForwardAbel`, `ConverseAbel`, `PeriodLatticeFinite`) and it is
homed too: `AlgebraicCurve/Pic0/FiniteTorsion.lean`, 204 lines, axiom-clean and `1 ok / 0 mismatch`,
proving finiteness at `ℂ` from `(C₀)`+`(C₁)`+`periodLattice_finite` and then the pin's own
descent/extension transfer — the count is not touched, so `95` never needed `(U)` or `61`. `322` has
gained `599` (`AbelJacobi/FibreSumConstancy.lean`) with `509`/`605`/`1340` still owed.

`95` **does not need the count** and should not be routed through it. Its pin proof uses the complex
count for exactly one thing, `Nat.card ≠ 0`, and then `Nat.finite_of_card_ne_zero`; a *finiteness*
statement at `ℂ` does the same job, and that is the cheap one: `AJ` descends to `Pic⁰` by `(C₀)`, is
injective by `(C₁)`, and `Pic⁰[n] ↪ (1/n)Λ/Λ` is finite once `Λ` is finitely generated
(`periodLattice_finite`, W2 row 8, ≈40 lines). So `95` = `(C₀)` + `(C₁)` + `periodLattice_finite` +
the ported `natCard_torsion_eq_of_constantFieldExtension` pair + ≈15 lines — it need not wait on `61`,
`(U)` or the lattice-algebra block ([TOPIC-b-side-spellings](TOPIC-b-side-spellings.md) §3.4).

`327` and `283` are the only consumers that need the count, and their single unported premise is `113`
(the cardinality `p^(2 g n)` at `AlgebraicClosure ℚ`, which is `JH`'s field). They wait on
`(C₀)`, `(C₁)`, `(C₃)` through `159` — the count's lower bound is `(C₃)`'s content — then the lattice
algebra `109` and `61` ← `33`, `45`, `113`. So side B's critical path is `(C₁)` (every consumer) →
`(C₃)` (126, and the count) → `(C₀)` (95, and the count) → `159`/`33` → `109` → `61` → `45` → `113`
→ `327`/`283`.

## 5. What is not owed, and cannot be read off a frontier

* **No bridge, no dictionary, no lattice identification.** A consumer is served by its own side; the two
  sides' period lattices are never compared.
* **No new analytic input.** The `ℍ` residue theorem, third-kind existence, the normalization, the frame
  and its existence, the reciprocity and the real span are all delivered (§1).
* **A row's absence from the frontier is not a debt.** `frontier.py` matches pin names and wires, so a
  row whose content is in the tree under a port name reads as "needed" — `two_mul_ramification` above is
  the small case, and 677 is the B-side one. The instrument that decides what to write is the **premise
  fraction** of §3, read by hand.
* **On side B the instrument sees one of the two spellings.** The port's criterion rows have no pin node
  (`pay.has` is `False` for all of them) and 2 of the 69 declarations in the six modules that state them
  carry a pin node's name, so neither a delivered port row nor a planned port row can be placed or
  counted by a frontier read. The premise fractions of §3 are the *pin spelling's*; the port spelling is
  the register in `Reserve/AbelJacobi/Uniformization.lean` (38 rows) plus those six modules. Read them
  together; [TOPIC-b-side-spellings](TOPIC-b-side-spellings.md) §1 has the measurement.
* **The reserve's `sorry`s are the register, not a backlog**: 30 in `Uniformization.lean` and 14 in
  `Interface.lean` (measured as `sorry` tokens in declarations; the files' two further occurrences are
  docstrings). `Uniformization.lean` was 38 before the criterion landed: seven rows became tree rows in
  one touch and then left the reserve entirely, together with `AbelJacobiClass`/`divisorOf`/
  `divisorOf_apply`/`periodLattice_realSpan`/`finite_torsion`
  ([TOPIC-b-side-spellings](TOPIC-b-side-spellings.md) §4a). None of the remaining rows sits in a cone.

## 6. Reproducing §2–§3

From the repo root:

```python
import json, sys
sys.path.insert(0, 'tools/deps')
import frontier, prune, ds_prunable
fr = frontier.Frontier(); pay = fr.pay
F = fr.frontier(mode='union', include_s=False)
root = pay.closure(pay.pid(ds_prunable.TARGET))
R, _, _ = prune.build_removed(pay, 'none', root, also=list(ds_prunable.EXTRA))
R |= pay.nodes_matching(list(ds_prunable.PATTERNS), root)
dem = [pay.pid(q) for q in json.load(open('tools/deps/build/needed_after_af131.json'))['needed']['names']]
six = [n for n in dem if any(c in R for c in pay.cites(n))]          # §2
print(len(six), pay.total_lines(six))                                 # 6 / 1970
for n in six: print(' ', pay.lines(n), pay.qual(n))
rows = ['AlgebraicCurve.exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice',
        'AlgebraicCurve.exists_regular_pathIntegral_sub_eq_of_abelJacobiDiv_mem_pathPeriodLattice',
        'ModularCurve.abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer',
        'ModularCurve.ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal',
        'ModularCurve.ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH',
        'AlgebraicCurve.Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice',
        'AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero_complex',
        'AlgebraicCurve.Pic0.abelJacobiCard_genus',
        'AlgebraicCurve.Pic0.natCard_torsion_prime_eq_pow_genus_complex',
        'AlgebraicCurve.Pic0.exists_nsmul_eq',
        'Submodule.natCard_torsionBy_quotient_eq_pow_finrank']
for q in rows:                                                        # §3
    i = pay.pid(q); ps = pay.cites(i)
    print(f'{len([c for c in ps if c in F])}/{len(ps)}  {pay.lines(i):5d}  {q}',
          [pay.qual(c) for c in ps if c not in F])
# §3's second half — the row set, not a hand-written list
cons = ['AlgebraicCurve.Place.exists_natCast_dvd_ord_sub_single_sub_single_complex',
        'AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero',
        'AlgebraicCurve.Pic0.finite_torsion_of_isAlgClosed_of_charZero']
B = set()
for q in cons:
    B |= {i for i in fr.closure(pay.pid(q)) if i in R and i not in F}
print(len(B), pay.total_lines(B))                                      # 22 rows / 9742 raw lines
for i in sorted(B, key=lambda i: -pay.lines(i)):
    ps = pay.cites(i)
    print(f'{len([c for c in ps if c in F])}/{len(ps)}  {pay.lines(i):5d}  {pay.qual(i)}')
```

Expected: `6 / 1970` and the six rows of §2; then §3's first fractions, `5/5`, `5/5`, `3/3`, `5/8`,
`3/5`, `3/5`, `6/8`, `0/2`, `0/2`, `0/1`, `0/0`; then `18 9345` and the eighteen B rows of the three B
consumers. The table's twenty-three B rows are those eighteen plus the five arithmetic rows that serve
`327`/`283` through `113` (`113`, `45`, `130`, `109`, and the `Place` row `267`), so the six consumers'
B debt is 23 rows / 10,009 raw lines.

The spelling measurement is one command and is in [TOPIC-b-side-spellings](TOPIC-b-side-spellings.md) §5:
`pay.has` is `False` for every port-vocabulary row and `True` for its pin twin, and 2 of the 69
declarations in the six plan-side modules name a pin node.

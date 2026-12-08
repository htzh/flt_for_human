# The six D–S consumers of Abel–Jacobi: what is delivered, and what is assembly

**Status: understanding + write order, 2026-12-07; the B side corrected and then delivered the same day;
five of the six consumers closed, the sixth stopped with a priced handoff.** The analytic engine of
Abel–Jacobi is delivered on both sides, and so are the rows the D–S column needed on top of it — except the
`ℍ`-engine tail behind `817`. This note keeps three things: the measurement of where each consumer stood
(§2–§3, in the pin's spelling, which is how the side was read before it was written), the order the work
actually took (§4), and the **corrected costing model** (§7) that the last three rounds produced, because
the first two readings of the remaining work were both wrong in the same way — they measured in the pin's
decomposition while the port had re-decomposed the mathematics into subject modules. The per-row history of
the B side is [TOPIC-b-side-spellings](TOPIC-b-side-spellings.md).

**Current status (end of 2026-12-07).**

* **Five of the six consumers are in the tree**, `sorry`-free, axiom-clean and statement-checked: `126`
  (`Pic0/Divisibility.lean`), `95` (`Pic0/FiniteTorsion.lean`), `322` (`Pic0/CorrespondenceFaithful.lean`),
  `327` and `283` (`ModularCurve/TateModuleFiniteness.lean`). The B side is finished: the criterion
  `(C₀)`/`(C₁)`/`(C₃)`, the lattice `(C₂)` and `(U)` are all delivered, the reserve's `Uniformization.lean`
  is down from 38 to 23 `sorry`s (only what is still owed), and its ledger carries a `.ported` disposition
  on 22 entries.
* **`817` is stopped for review**, not abandoned: five of its eight rows are in the tree and the remaining
  ℍ-engine block is handed off with measured cones in `lean/tmp/wo-cstar/h117/REVIEW.md`.
* **The dedup round is running** (`lean/tmp/wo-dedup/WORKORDER.md`): the elliptic Tate module's rank-2 tail as
  the `d := 2` instance of the new generic block; the chart-reading prelude rebound to one home; and the
  ℍ-engine rows rebound onto the ported dictionary engine (adapters and promotions first, transcription
  only for what provably has no counterpart). **Items 1 and 2 are done**: `AlgebraicCurve/AbelJacobi` went
  from 21 clusters / 213 L to **2 clusters / 24 L** (13 rows promoted private→public in `PrimitiveAlong`,
  whose checker reading rose `4 ok → 17 ok` because the promoted rows *are* pin rows, plus `seg`/`continuous_seg`
  in `PeriodLatticeSpan`, `1 ok → 3 ok`), net −269 lines; and the elliptic Tate module's rank-2 tail is now
  15 one-line citations of the generic block at `d := 2` plus 6 spelling adapters, net −88 lines, checker
  `119 ok / 0 mismatch / 0 own`. Two survivors are named with reasons (a pair with no pin name whose
  publicising would mismatch a wired module, and a `Surface` façade that is already a one-line citation).
  The ℍ-engine part has **reported and is research-only from here**: behind `117` it is **≈2,535 new lines, not 3,500–4,000**, because the `qL`/`Pres`/`realize_*`
  engine is already public in `ModularCurve.UnramifiedGamma` (`X1/JqRamification.lean`) and `realizeG` *is*
  `realizeOf` (`realizeOf_eq_realizeG := rfl`); **one row needs new mathematics, `281` ≈1,020** — the
  Petersson lattice pairing `petersson_mem_periodLatticeOf ↔ re periodOf ∈ ℤ` and a unitary-reciprocity
  argument, neither of which has a single hit in the tree. `817` is gated on that theory.
* **Audit of the delivered consumers** (directory-scope `dedup`, since the agents had only run it per
  module): `AlgebraicCurve` reads 304 clusters / 4,596 removable lines, all pre-existing, and **no new
  module appears in any cluster** — the delivered rows do not duplicate ported statements or bodies. The one
  structural exception is not a copy: `Place/EvalAtTrace.lean` had to write its statements unfolded because
  `conductorIdeal`/`fiberCenterPow` are `private` abbrevs in `Place/EvalAtNorm.lean` while their consumer
  rows are public (§7).
* **The costing lesson of the day**, which the three deferred rounds exist to apply: a pin row's cone must be
  read in the **port's** decomposition, not the pin's. The port re-decomposed the same mathematics into
  subject modules (`ComplexPlaceDictionary*`, `PlaceDictionaryAction`, `GAGAMeroFun`, `JqRamification`,
  `HolDiff`, `SumOrdResidue`, `RegularProlongation*`), so `port_advise` reports 22–29 of each pin `S_` file's
  declarations as already importable, while the pin repeats a file-local prelude in every file. Pin line
  counts therefore overstate the cost, sometimes by an order of magnitude (`1073` really was 1,073 lines;
  the ℍ block is not 3,500).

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
   rows this section first missed, and the ordinary port debt underneath them. The same blindness exists
   one level up — the port re-decomposed whole subjects into modules, so a pin row's *cone* is mostly one
   import (§7).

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
| `ModularCurve.moduleFinite_and_free_padicInt_tateModule_jH` (327) | A + B arithmetic | **delivered:** `ModularCurve/TateModuleFiniteness.lean` over `Pic0.abelJacobiCard_genus` (`Pic0/DivisibilityGeneral.lean`), the d-generic Tate block (`Elliptic/TateModuleRankD.lean`) and the count chain (`Pic0/PeriodCard`, `LinearAlgebra/TorsionQuotientCard`, `AbelJacobi/PeriodLatticeRank`); axiom-clean |
| `ModularCurve.moduleFinite_padicInt_tateModule_jOne` (283) | A + B arithmetic | same, one statement two instances — the second instance is the pin's marginal |
| `AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero` (322) | B | **delivered:** `Pic0/CorrespondenceFaithful.lean` over the transcribed correspondence chain (`Place/EvalAtTrace`, `Place/RestrictAlongContinuity`, `AbelJacobi/{ChartReadOrder,CorrespondenceBall,CorrespondenceBallDiv,CorrespondenceVec}`) with `hasCanonicalDivisor_of_isCurveOver`, `Differential.correspondence_mem_regularDifferentials`, the charted order law and `finite_and_finrank_regularDifferentials_eq_genus`; axiom-clean |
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

**What this table is now.** It is the *pre-delivery* measurement of the pin-spelling write graph, kept
because it is the record of how the side was read. Its B block is fully delivered — `(C₀)`, `(C₁)`,
`(C₃)`, `(C₂)`, `(U)`, the converse chain, the forward fibre-sum chain, the count and the two consumers —
and so is the A-side prefix `415`, `30`, `1073`, `313`, `219`. What is left is the A-side tail
`445`/`814`/`495` → `117` → `133` → `817`, priced in §4 and §7, and the `still absent` figures below no
longer describe the tree.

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
| `ModularCurve.ComplexPlaceDictionaryOf.exists_meromorphic_meromorphicOrderAt_eq_of_…_gammaH` (A) | 117 | 2/5 | 445, 814, 495 — and their own cones are ≈3,500–4,000 lines, not 1,754 (measured, §4) |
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

**State, end of the day.** Five of the six consumers are in the tree, axiom-clean and
statement-checked: `126` (`Pic0/Divisibility.lean`), `95` (`Pic0/FiniteTorsion.lean`), `322`
(`Pic0/CorrespondenceFaithful.lean`), `327` and `283` (`ModularCurve/TateModuleFiniteness.lean`). Only
`817` remains, and it is A-side: its `hC0` (row 4) and `hC1` (row 7) are the last two rows, with row 6
(the `ℍ`-engine block `445`/`814`/`495` behind `117`) in flight beside them; the mouth's assembly itself
is the delivered `AbelJacobiMap.exists_abelJacobi_bijective`, so `817` is discharge plus four operator
clauses. The sides are independent, so the six split into two parallel orders.

**Side A → `817`.** Five of its eight rows are in the tree: `415` (`Period/AbelFibrePrinciple`), `30`
(`ModularCurve/RamificationGammaH`, a 50-line adapter), `1073` (`Period/RealizeTendsto`, 1,095 lines — its
"one 102-line premise" was wrong, the whole `S_` file had to be transcribed, and the four rows
`port_advise` offered as substitutes were `415`'s group-theory rows), `313` (`(C₀)` at `X_H`,
`Period/CriterionC0XH`), and `219` (`Period/OrdZeroOfRealize` plus its three premise modules
`LevelN/{AlgHomQExpand,MonicEvalInvDiv}`, `Period/TendstoDivSmul`, `Place/MonicEvalOrd`). What remains is
`133` (`(C₁)` at `X_H`) and `817` itself, and the cost is in `117` ← `445`/`814`/`495`:

* priced by pin line count, those three rows are **not premise-closed**: `445` alone needs
  `exists_slashInvariant_residue_ne_zero_of_pt_ne_gammaH` (419) ←
  `exists_realizeOf_mul_deriv_realizeOf_eq_div_add_gammaH` (625) +
  `exists_isBigO_slash_realizeOf_mul_deriv_realizeOf_of_forall_ordDifferential_nonneg` (1,028) +
  `sum_residue_eq_zero_of_slashInvariant_gammaH` (156, delivered), and `495` needs the multiplier route
  (`281` and its premises) — ≈3,500–4,000 lines on that reading.
* **the research round corrected that to ≈2,535** (`lean/tmp/wo-dedup/REPORT-H.md`), and the correction is
  the whole lesson of §7: ≈1,515 of the pin figure is engine that the pin re-proves *per file* and the port
  hosts once, publicly, in `ModularCurve.UnramifiedGamma` — `realizeG` *is* `realizeOf`
  (`realizeOf_eq_realizeG := rfl`), so the pin's 625-lines 28–311 cost zero new lines and zero promotions.
  Of the ≈2,535, **`281` ≈1,020 is the only genuinely new mathematics**: the Petersson lattice pairing
  `petersson_mem_periodLatticeOf ↔ re periodOf ∈ ℤ` (≈124 lines) and the unitary-reciprocity argument of its
  548-line premise. `1028` is ≈515 (a q-coordinate engine plus an `IsBigO` cusp bound, neither in the tree),
  `625` ≈280, `419` ≈110–130 (assembly only — its `exists_ordDifferential_eq_neg_one_of_ne` premise is
  already in `AbelJacobi/ThirdKindExistence.lean:117`), `495` ≈250–280, `117` ≈60. **No promotions were
  needed** for that engine; the one candidate was a *second* copy of it (§7).
* `117` is the last of the three, and `133` consumes `117` and `219`; `817` then discharges the delivered
  `AbelJacobiMap.exists_abelJacobi_bijective` with `(C₀)`=`313` and `(C₁)`=`133` plus the four operator
  clauses (`Period/HeckeAbelJacobi`, `Period/HeckeStability`). So `817` is a multi-session job gated on the
  `ℍ`-engine block, not a transcription of 817 lines — and it is **stopped for review** as of
  2026-12-07, tree green. The handoff, the measured cones and the one decision it needs (promote the private
  `realizeOf` prelude of `Period/RealizeTendsto.lean` to public rather than re-transcribe it) are in
  `lean/tmp/wo-cstar/h117/REVIEW.md`; the `ℍ`-engine pieces already delivered are `445`'s third premise
  (`Period/SumResidueGammaH`, 156), `814` (`Period/MeromorphicSmulEq`, 853) and that row's 557-line
  `Analytic/MeromorphicLogDeriv` premise.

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
  the small case, and 677 is the B-side one. What decides what to write is §7's **two-sided check** (is the
  statement ported? is its calculus ported?) per row, not the premise fraction and not a frontier read.
* **The port re-decomposed the subjects.** The pin repeats a file-local prelude in every `S_` file and
  states its dictionary rows one file at a time; the port hosts the engine once, in subject modules
  (`ComplexPlaceDictionary*`, `PlaceDictionaryAction`, `UnramifiedGamma`, `GAGAMeroFun`, `HolDiff`,
  `SumOrdResidue`, `AbelJacobi/{Surface,Periods,ChartReading}`). A pin row's cone therefore looks like
  hundreds of lines of debt and is often one import — which is why pin line counts must not be summed as
  work (§7).
* **On side B the instrument sees one of the two spellings.** The port's criterion rows have no pin node
  (`pay.has` is `False` for all of them) and 2 of the 69 declarations in the six modules that state them
  carry a pin node's name, so neither a delivered port row nor a planned port row can be placed or
  counted by a frontier read. The premise fractions of §3 are the *pin spelling's*; the port spelling is
  the register in `Reserve/AbelJacobi/Uniformization.lean` (38 rows) plus those six modules. Read them
  together; [TOPIC-b-side-spellings](TOPIC-b-side-spellings.md) §1 has the measurement.
* **The reserve's `sorry`s are the register, not a backlog**: **23** in `Uniformization.lean` and 14 in
  `Interface.lean` (measured as `sorry` tokens in declarations; the files' two further occurrences are
  docstrings). `Uniformization.lean` was 38 before the criterion landed: seven rows became tree rows in one
  touch and then left the reserve entirely, together with
  `AbelJacobiClass`/`divisorOf`/`divisorOf_apply`/`periodLattice_realSpan`/`finite_torsion` and, with the
  count, `periodLattice_finrank` and five §8 consumer forms. `Interface.lean` now carries a `.ported`
  disposition on 22 entries. None of the remaining rows sits in a cone.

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

## 7. The costing model, corrected

Everything above measures in the pin's decomposition. That works for the B side (the port keeps the pin's
rows there) and it failed for the A side, twice, in a way worth writing down: the port **re-decomposed** the
same mathematics into subject modules, and a pin row's cone is then mostly *one import*.

**The two-sided check.** Before pricing a row, ask separately:

1. **is the row's statement in the port?** — `port_advise --nodes <row>` substitutes, `spec/check_port.py`
   on the candidate module, and a content grep (not a name grep: the port's homes are subject-named).
2. **is the calculus its proof uses in the port?** — the port's subject modules, e.g.
   `ModularCurve/ComplexPlaceDictionary{,Of,Point,Orbit}`, `ComplexPlaceDictionaryAction`,
   `X1/JqRamification` (`UnramifiedGamma.*`), `LevelN/Differentials` (`HolDiff.*`),
   `ModularForms/MeromorphicQuotient` (`GAGAMeroFun.*`), `RegularProlongationSumOrdResidue`
   (`SumOrdResidue.*`), `AbelJacobi/{Surface,Periods,ChartReading,FrameExistence}`,
   `Differential/{CorrespondenceRegular,FreeAlgebraLift,PushPull}`.

A row whose statement is ported is an **adapter** (a few lines are fine — they are cheaper than an import
when the import would drag a whole subject). A row whose calculus is ported but whose statement is not is
**adapter + residue**. Only a row with neither is a transcription, and it is priced at 0.8 × its `S_` lines.

**The failure modes, all hit during this work:**

* **name-based instruments.** `frontier.py`'s `F` and `grep "theorem <name>"` match pin names; the port's
  homes are subject names, and declarations are often namespace-qualified (`theorem Place.continuous_restrictAlong`)
  or line-final, so the plain grep misses them. Three separate "unported" findings were artifacts of this:
  677 (delivered as `Normalization`), `33` (the tree's `(U)`), and the ℍ-engine row's own prelude (22 of its
  file's 64 declarations, ≈170 lines, already importable).
* **`dedup` is blind to numeric specialisation.** The Tate module's rank-2 tail and the rank-`d` block were
  the same proofs with `2` for `d`; the tiers read that comparison as `generalise` and reported *no* cluster
  before and after (3 clusters / 21 L in `Elliptic` both ways). That duplication was found by reading the two
  modules, not by the tool — so a clean `dedup` is not evidence of no duplication, it is evidence about the
  tiers.
* **A promotion can make the checker verify more.** Promoting the 13 private chart-reading rows to public in
  `PrimitiveAlong` moved that module from `4 ok` to `17 ok` with 0 mismatch: the promoted rows are pin rows of
  its two `S_` files. A promotion is therefore not a checker cost but a checker gain — the opposite of the
  assumption that made the agents keep copies.
* **`port_advise`'s substitute tier is a candidate list, not an answer.** It has false positives — it offered
  `415`'s group-theory rows as substitutes for `1073` — so "no substitute" is not evidence of absence either.
* **the pin's file-local preludes.** Each `S_` file repeats ~200 lines of prelude; summing pin rows counts
  that once per file. The port hosts it once, so pin line counts overstate by the number of files, and the
  overstatement was ≈1,515 lines in one block.
* **private declarations hide ported mathematics.** A *public* theorem whose type mentions a `private abbrev`
  can be used but not rewritten, so a consumer that needs the statement ends up restating the mathematics in
  unfolded form. This cost `Place/EvalAtTrace.lean` its shape: `conductorIdeal` and `fiberCenterPow` are
  private in `Place/EvalAtNorm.lean` (lines 150, 223) while `conductorIdeal_eq_prod_fiber` (390),
  `neg_log_valuation_fiberCenter_eq_ord`, `inertiaDeg_eq_inertiaDeg_fiberCenter` and
  `surjective_residueOfCenter` are public. **Promote the abbrev, not the row**, and the consumer rebinds by
  name. A wired module that then reads `k ok` instead of `1 ok / 0 own` is not a defect.
* **rows are instances, not atoms.** `_gammaH` rows are instances of the general dictionary rows, `_complex`
  twins are `ℂ`-instances, and the pin's abstract-bundle rows specialise the port's `IsFunctionField` rows.
  `193` is the canonical case: a verbatim pin-bundle statement is blocked on the pin's `677`, whose only port
  home is the uniform normalization, so the port states it at its own bundle and the pin's bundle pair is
  not on the route.

**What the audit of the delivered consumers found.** None of them suffers the failure: directory-scope
`dedup` over `AlgebraicCurve` (304 clusters / 4,596 removable lines, all pre-existing) names **no new
module**, and every delivered headline's statement is absent from the port while its prelude is imported.
The one exception is the `EvalAtTrace` shape above, which is promotion debt rather than a duplicate.

**The honest counter-example.** `1073` really was 1,095 new lines: its calculus (`wd`, `exists_chart`,
`orderPlace`, `Φσ`, `cuspRatio`, `Lq`) is *not* in the tree, verified by grep. So the rule is two-sided, and
a cheap-looking row can still be expensive. The instrument that decides is the pair of checks above, per
row — never a name graph, and never a line count taken from the pin's file layout.

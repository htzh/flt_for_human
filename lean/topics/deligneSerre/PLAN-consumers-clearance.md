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

**Scope of the RBR round (2026-12-15).** [WORKORDER-RBR-A-side](WORKORDER-RBR-A-side.md) measures the
next phase against the current tree. With Reserve excluded and exact names (`frontier.py --frontier names
--port-root lean/FLTForHuman`), the modular mouth module (then isolated in
`Reserve/AbelJacobi/ModularUniformization.lean`, now moved into the tree as
`ModularCurve/Period/ModularUniformization.lean`) still needed 38 rows / 16,566 raw pin lines at
that reading. The round completed on 2026-12-15 with 0 rows remaining (see
[WORKORDER-RBR-A-side](WORKORDER-RBR-A-side.md) §4.3). The landed `267` and `693` have taken the A-side Riemann bilinear block to
eight remaining rows (`596`, `810`, `1052`, `452`, `391`, `124`, `194`, `80`, plus adapters), priced there
at ≈1,800–2,300 new port lines. That block is necessary but not sufficient: with it simulated as landed,
`frontier.py` still leaves 28 rows / 12,491 raw pin lines (26 / 11,627 after `419`/`445`) — the W4a
smoothing/local-model/orbit computation, the W4b residual `874`, the multiplier/unitary chain `281`←`548`
etc., and the small `495`/`117`/`133` assemblies. The work order records the row-by-row split, the reuse
against `LevelOneResidue`/`ResidueTrace`/`PeterssonBoundaryUnfolding`, and the comparison-route alternative.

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
  `realizeOf` (`realizeOf_eq_realizeG := rfl`); **one row needs new mathematics, `281`** — priced here
  at ≈1,020, **superseded by §5b** (its premise file rests on the pin's ≈3,500-line tiling block — the
  Riemann bilinear relations for `X_H`, expected ≈1,100–1,600 port lines for the one direction `817`
  needs) — the
  Petersson lattice pairing `petersson_mem_periodLatticeOf ↔ re periodOf ∈ ℤ` and a unitary-reciprocity
  argument, neither of which has a single hit in the tree. `817` is gated on that theory.
* **Delivery, 2026-12-08** (§5a–§5d are this round's analysis). Landed: **row `625`** with its headline
  proved (`Period/RealizeOfDerivResidue.lean`, 377 L, `11 ok / 0 mismatch`; axioms clean) on **one home**
  for the germ ring — `ModularCurve.GermRing`, filter-generic over `𝓕 : Filter ℂ`, inside
  `LevelN/Differentials.lean`, with `HolDiff` now its instantiation and `δ` = `Realization.derivation`
  (that module `150 ok / 0 mismatch`; 24 `own:` markers, one reason: the pin writes the block once per
  `𝓝[≠] τ` row); the **tiling-independent half of the Petersson pairing** (§5b); and the **residue-prelude
  hygiene pass** (157 → 12 removable dedup lines, `CriterionC0XH` still `1 ok / 0 mismatch / 0 own`, no
  consumer rebound). So `1028`'s germ/`δ` block (pin 823–927, ≈105 L) is covered by that one home; what
  remains there is the q-coordinate place engine, whose `exists_place` analogue exists *privately* in
  `Period/RealizeTendsto.lean` — the promotion the `1028` round owes. **The rest of the `ℍ` chain is held
  until the §5c/§5d route decision**: if the torsion-dual route closes, `1028`, `419`, `445`, `495`, `117`
  and `133` all leave the `817` cone.
* **Audit of the delivered consumers** (directory-scope `dedup`, since the agents had only run it per
  module): `AlgebraicCurve` reads 304 clusters / 4,596 removable lines, all pre-existing, and **no new
  module appears in any cluster** — the delivered rows do not duplicate ported statements or bodies. The one
  structural exception is not a copy: `Place/EvalAtTrace.lean` had to write its statements unfolded because
  `conductorIdeal`/`fiberCenterPow` are `private` abbrevs in `Place/EvalAtNorm.lean` while their consumer
  rows are public (§7).
* **The 2026-12-08 audit** (§5a) settled the two questions the rounds above could not: the remaining
  A-side rows are **not** derivable from the B side (no declaration anywhere relates `ΛH` to
  `AlgebraicCurve.periodLattice`, so no B criterion instantiates at `X_H` without the retired bridge),
  and the just-ported `X_H` residue sum is **not** a duplicate (one call into the ported `ℍ` theorem; the
  dedup sweep reads 0 cross-module clusters over the residue set). It also corrected two prices: `117`
  and `133` are three-call and two-call assemblies (≈60 and ≈50–100), and `817`'s four stability clauses
  are the pin's *hypotheses*, so `817` is discharge plus wiring. The dispatch of 2026-12-08 runs the
  Petersson pairing (`281`'s first premise), row `625` with the one home for the germ/`realizeOf`
  engine, and the residue-prelude hygiene pass.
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
  Of the ≈2,535, **`281` ≈1,020 was the only figure taken as genuinely new mathematics — superseded by
  §5b: the pairing's `bilRe` needs an unported tiling block (pin ≈3,500 lines, expected ≈1,100–1,600
  port lines for the direction `817` needs), so `281` carries that and the ≈2,535 total does too**:
  the Petersson lattice pairing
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

## 5a. The audit of 2026-12-08: the two questions the plan could not answer itself

The three rounds before this one read the side with the port dependency tools, and those tools are
blind exactly where the remaining work lives (§7). This round re-read the pin's own `S_` files and the
tree's statements instead, and settled two questions the plan left open.

**Are the remaining A-side rows truly modular facts, or are they the B side in disguise?** They are
modular, and the proof is an absence. Every B-side criterion is stated on the generic curve
(`abelJacobiDiv … ∈ pathPeriodLattice b`, `abelJacobi P₀ D ∈ periodLattice F`), while every remaining
A row is stated on `ΛH = periodLatticeOf Γ_H` (`Submodule ℤ (Dual (CuspForm Γ_H 2))`) or on `ℍ`
objects (`realizeOf`, `periodAlongOf`, `D.pt`/`D.ramification`, the multiplier, the Petersson
product). **No declaration in the tree relates the two lattices** — not an identity, not an inclusion,
not a map: no line mentions `xHFunctionField` and `AlgebraicCurve.periodLattice` together, and nothing
in `AlgebraicCurve/` mentions `ΛH` or `periodLatticeOf`. Without that identification no B-side
criterion can be instantiated at `X_H`, so the A rows are not derivable from B "for free"; they are
derivable only through the bridge the plan retires, which is why they must be written on their own
terms. Where the A side *does* cite B it cites generic facts about an arbitrary function field
(`AbelJacobi/ThirdKindExistence.lean:117` for `419`, `differentialCoeff_ne_zero`, the GAGA/`realizeOf`
rows) — an instantiation at `X_H`'s function field, which is not a bridge. The one genuine
*content* overlap is the residue theorem: B's `weilOfKaehler_diagonal_eq_zero_of_isFunctionField`
(`ResidueTheorem/ResidueDivSub.lean`) is the mathematics under the residue-sum row. It is not the same
statement — the A row's `ω` is an arbitrary `ℍ → ℂ` given only by local principal parts — and reaching
it from B would need a dictionary lemma (ω ↦ `realizeOf`, residues ↦ `localResidue`, ramification
weights) that does not exist, so the port's route through the ported `ℍ` theorem is both the pin's and
the cheaper one. §0.1's "two independent developments" stands.

**Is the just-ported `X_H` residue sum a duplicate?** No. `Period/SumResidueGammaH.lean` (179 L) is a
faithful port of the pin's 156-line `S_…sum_residue_eq_zero_of_slashInvariant_gammaH` — two glue
lemmas (`mem_sup_zpowers_neg_one_iff`, `slash_two_neg`) and the row, whose body is **one call** into
`UpperHalfPlane.sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant` plus the transport
`two_mul_ramification_eq_card_stabilizer_gammaH`. It has one home in the tree (nothing else states a
`Place`-indexed `r.sum = 0`), it is wired to both pin files with no `own:` marker, and it is cited by
nothing yet: it is `445`'s third premise. Measured: `dedup.py` over
`{SumResidueGammaH, SlashInvariantResidueSum, CuspFormResidue, LevelOneResidue, PeriodicVanishing}`
reads **2 clusters / 26 L, both intra-module `main` → public headline, 0 cross-module** — the normal
transcription pattern — and over
`{MeromorphicSmulEq, JqRamification, MeromorphicLogDeriv, RealizeTendsto, SlashInvariantResidueSum}`
**2 clusters / 26 L**, the only real one being a 17-line `isPreconnected_range_diff_of_countable` copy
(`MeromorphicSmulEq:292` / `MeromorphicLogDeriv:212`). The residue *debt* is therefore small and
independent of `817`: that 17 L, `CriterionC0XH`'s private prelude against `JqRamification` (6 clusters
/ 35 L), `realizeOf_smul` (30 L, private at `CriterionC0XH:126` vs public at
`CardStabilizerRamification:53`), the three `hasDerivAt_moeb` copies (18–20 L each), and §7's item 4,
which still reads **13 clusters / 105 removable lines** between `X1/JqRamification` and
`ComplexPlaceDictionaryAction` (both public, so a genuine two-home duplicate).

**Two corrections to §2–§4's write graph**, both from the pin's own text:

* `117` and `133` are assemblies, not transpositions. `117`'s `S_` proof is three calls — rows `445`,
  `814`, `495` — plus two 10-line glued facts about `exp(Φ ∘ ofComplex)`; `133`'s is two calls — `117`
  and the delivered `219` (`OrdZeroOfRealize`) — plus the delivered `XH/GAGA.lean:65`
  (`exists_realizeOf_eventuallyEq_of_meromorphic_gammaH`) and `meromorphicOrderAt_realizeOf`. So they
  cost ≈60 and ≈50–100, and their pin line counts (117, 133) are the *files'* size, not the work.
* `817`'s four operator clauses are mostly inherited: the pin's `solution` takes `hstT`, `hstU`,
  `hstD`, `hstC` as **hypotheses** (the Hecke/real-structure stability of `ΛH`), and its conclusion's
  operator conjuncts are the *equivariances*, whose homes exist (`Period/HeckeAbelJacobi.lean`,
  `Period/HeckeStability.lean`, `stableT/U/D`). So `817` is discharge plus wiring; the one unmeasured
  piece is whether each of the four equivariance conjuncts is covered by those two modules, and
  whether the port passes the four stability clauses as hypotheses (the pin's shape) or supplies them.

**One costing finding the earlier rounds under-priced.** `1028`'s ≈515 rests on a 388-line
q-coordinate order/place engine (`T`, `Phi`, `nu`, `G`, `H`, `PX`, `exists_place` over
`Place.exists_of_orderMap`). `Period/RealizeTendsto.lean` already contains that engine privately
(`orderValuationSubring` 324, `orderPlace` 437, `Lq` 497, `cuspRatio` 519, `exists_chart` 125–203).
The `ℍ`-engine report priced "promote the prelude" at ≈24 L; the promotable/generalisable block is a
few hundred lines and serves `625` and `1028` both. Decision taken: **promote it and generalise the
order/place engine once**, instantiating it in the pin's two coordinate spellings — one home, and the
`1028` round consumes it instead of re-deriving it.

### 5b. The third correction, and the largest one: the pairing is a Riemann-bilinear-relations block

The 2026-12-08 Petersson round priced `281`'s first premise —
`petersson_mem_periodLatticeOf_iff_re_periodOf_int_gammaH`, 124 pin lines — at ≈200 new lines,
counting *that file*. That is §7's mistake inverted: it read the row's `S_` file and not that file's
premise files. The 124-line file is a one-line `transport` of a **391-line general file**, and that
file's `bilRe` — the only row relating `pet` to `periodOf`, and the mathematical heart of the pairing
— is a Stokes identity on the *tiled* fundamental set. Its four inputs and their two premises are
unported:

| pin row | L | in tree |
|---|---:|---|
| `integral_petersson_gammaFundamentalSet_eq_sum_conj_periodOf_mul_edgeIntegral` | 693 | no |
| `sum_periodOf_mul_edgeIntegral_eq_zero` | 596 | no |
| `exists_isParabolicHom_sum_intCast_mul_edgeIntegral_eq_periodOf` | 1,052 | no |
| `exists_mem_periodLatticeOf_eq_sum_intCast_mul_edgeIntegral_of_isParabolicHom` | 810 | no |
| `gammaFundamentalSet_boundary_sidePairing_of_slash_eq_add` | 267 | no |
| `FLT.Gamma0FundamentalSet.integral_gammaFundamentalSet_eq_finsum_integral_fd` | 80 | no |

≈3,500 pin lines. **That figure is the pin's, not the port's**, and §7's rule applies here in the
favourable direction: the analytic core of three of the six pieces is already in the tree.
`FundamentalDomainStokes`'s `integral_modularFundamentalDomain_eq_boundary_of_hasFDerivAt` is Stokes on
the modular domain `𝒟`, with exactly the shape the 693 row's right-hand side has (two vertical rays and
the arc); `Analytic/PeterssonCoset` is the coset tiling of the Petersson integral (`pair`,
`integral_cosum_*`, `pair_self_eq_lintegral`, `pair_eq_relIndex_mul`); `Analytic/PeterssonPairing` is
the Riesz representation of functionals. What is missing is the **boundary side**: the edge integrals,
the side pairing, the cancellation of the boundary sums, and the 1,052-line realization of a period
functional by an integer parabolic hom — the Riemann bilinear relations for `X_H`, tiled. Scouting the
shapes (in the 693 row `G` is a *parameter* with its own `hG`, not a definition, so the row is a sum of
per-coset applications of the delivered Stokes) suggests **≈1,100–1,600 port lines** for the `.mp`
route; that is a measurement for the next round to make, not a claim of this note. Either way `281` is
not 1,020, and §4's "≈2,535 behind `117`" is wrong by the same factor.

Two things are favourable. **`817` needs only one direction**: `281` consumes `(…).mp` — "the
Petersson integral is a period ⟹ the real periods are integral" — at a single cusp form, so the
810-line row is not on the route; the `.mpr` direction is only needed for the full iff. And the round
landed the tiling-independent half:
`ModularForms/EichlerShimura/PeterssonPeriodPairing.lean` (202 L — `period_mul_and_parabolic`, the
absent 58-line `exists_cuspForm_re_period_eq`, `pet`, `measurableSet_gammaFundamentalSet`, `pet_conj`,
`eq_of_pet_eq`; checker `6 ok / 0 mismatch / 0 own`; axioms clean), plus two promotions in
`Period/PeriodLatticeBasis` (`exists_isParabolicHom_apply_eq_periodOf`,
`finrank_parabolicHoms_real_le`), dedup 0 clusters. The round also measured the two other premises of
`281`: the 548-line unitary-reciprocity file is ≈230 new lines after ~10 promotion-only rows, and the
273-line constancy file is ≈60–90 new lines after generalising the maximum-modulus argument of
`Period/PeriodLatticeRank`.

### 5c. Prior work on this block, and why the pin's route is the wrong one to finish

The block is not unconsidered — the A–J side built its analysis *on purpose*, priced it, and then
declined it. Four stages, all still in the tree and in the notes:

1. **The analytic core was built for these rows.** [PLAN-W1-stokes](../aj/PLAN-W1-stokes.md) §8 names
   node 7's consumers as exactly `integral_petersson_gammaFundamentalSet_eq_sidePairing` (841) and the
   winding-pairing row (874); W1 landed the ∂̄/Stokes supplement (2,768 lines in
   `Analysis/Complex/{Dbar,DbarPompeiu,MeromorphicResidue,CircleIntegralResidue,Pompeiu}` and
   `ModularForms/FundamentalDomainStokes.lean`), and W2 landed the parabolic-hom lattice
   (`ParabolicHomsBasis` 974, `ParabolicHomsDetermination` 793) that the `PDZ φ` formulation needs.
2. **The block was then priced and deliberately not scheduled.**
   [PLAN-W3-honest-integral](../aj/PLAN-W3-honest-integral.md) §7 splits it: "W4a — the modular
   computation (survives every decision, 13 nodes / 6,308 lines … ≈3,931, plus the
   `smoothedFundamental` definition 187)" including the 841 side-pairing row; and "**W4b — A's row-2
   reciprocity (810, 874, 693 inside the cluster; 1052, 596 outside = 4,025): not scheduled** … Do not
   open it 'because it is ready'."
3. **The bridge attempt retired the comparison that would have justified it.** The revised
   [TOPIC-modular-period-bridge](TOPIC-modular-period-bridge.md) keeps only a conditional reduction;
   [TOPIC-translation-a-b](../aj/TOPIC-translation-a-b.md) §2 retires fields 5 and 6 (the integrals and
   the lattices) and says the merged theory needs one **pointwise derivative dictionary** instead.
4. **The A–J survey re-priced the whole family and called it optional.**
   [PLAN-consumers](../aj/PLAN-consumers.md) §3.3: the multiplier/Petersson family is *43 nodes /
   20,400 lines* — `242`, `281`, `548`, `495`, `391`/`124`, `256`, `606`, `814`, `874` and the two
   integral rows — "**the expensive one, and it is optional**", because `133` has other routes; §6.1
   recommends the exponentiation chain and [WORKORDER-AJ2](WORKORDER-AJ2-criterion-b-side.md) §4 gives
   a third: a torsion-dual count, needing only `#Pic0[n] = n^{2g}` at `X_H` and the dimension equality.

**So the D–S plan took the pin's route for `hC1` while the A–J plan had just declared that route
optional and priced everything else.** That inconsistency is the origin of §5b's 3,500-line surprise:
§4 above inherits `hC1 = 133`, and `133` is the multiplier family.

**What that leaves, and what the scout then settled** (the paragraph below is kept as written, with its
one error corrected in place — see §5e for the verdict that supersedes it). Of the two bridge-free
alternatives, the exponentiation chain is delivered on B *but* needs the period comparison at `X_H` — the
retired bridge — so it does not serve the modular statement. The torsion-dual route's *statements* are
free: `Pic0/PeriodCard.exists_addEquiv_quotient_submodule_complex` gives, for any `F` with a transcendental
generator, `IsCurveOver` and `HasCanonicalDivisor`, `Pic0 ℂ F ≃+ (Fin (genus ℂ F) → ℂ) ⧸ L` with `L`
free, finite, of rank `2 · genus`, and `natCard_torsion_prime_eq_pow_genus_complex` gives
`#Pic0[p] = p ^ (2 · genus)`. **It was wrong to call that "not a criterion":** the count's statement
instantiates freely at `X_H`, but its *proof* runs through the general-curve Abel converse, and the route
dies on a kernel step no count can reach (§5e). What the route would still have needed: the dimension
equality `finrank ℂ (S₂ Γ_H) = genus ℂ (X_H)`. 

**The dual half is delivered too, and it is the same material as the `327`/`283` content.** The port's
p-adic Tate module is exactly this dual: `LinearAlgebra/TorsionQuotientCard`'s
`natCard_torsionBy_quotient_eq_pow_finrank` (torsion of a quotient by a free finite-rank lattice),
`Elliptic/TateModuleRankD` (the `d`-generic block), and — at the modular field — `ModularCurve/TateModuleFiniteness`'s
`card_torsionBy_jH` and `moduleFinite_and_free_padicInt_tateModule_jH`. Delivered, and strictly downstream
of the count, so it adds nothing to the kernel question (§5e). Note also that the pin's own
`abelJacobi_injective` calls `133` (`isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH`) — so this route
was the *port's* proposal, not the pin's.

**Recommendation, superseded by §5e: the scout was run and the route is struck.** §5e records why; the
fallback is §5b's `.mp` route, and the W4a/W4b split above is its work order.

### 5e. The torsion-dual route, scouted and struck

`lean/tmp/wo-clearance/TORSION/REPORT.md` (with green scratch `CountsAtXH.lean`, `KernelVerdict.lean`).
Two findings, both machine-checked or read off the proof term:

* **F1 — the count is not criterion-free.** `natCard_torsion_prime_eq_pow_genus_complex`
  (`Pic0/PeriodCard.lean:83`) is proved from `nonempty_pic0_equiv_quotient_periodLattice`
  (`AbelJacobi/Uniformization.lean:74`), whose own step is `abelJacobiClass_eq_zero_iff` (`:61`) —
  i.e. `isPrincipal_of_mem_periodLattice` (`AbelJacobi/ConverseAbel.lean:188`). The count's *statement*
  instantiates at `X_H`; its *proof* already contains an Abel converse, so the route was never away from
  one. This corrects the paragraph above and AJ2 §4.2's "the count consumes `(U)`, so not circular" caveat
  in the other direction: it is circular in the way that matters less, and non-free in the way that matters
  more.
* **F2 — every dual is vacuous on the kernel.** For divisible torsion-free `K`, `Hom (ℚ/ℤ, K) = 0` and
  `Hom (K, ℝ/ℤ) = 0` for every such `K`, including `K ≠ 0`. `KernelVerdict.lean`'s
  `counts_do_not_imply_injective` exhibits divisible `A`, `B`, a surjective non-injective `v : A ↠ B`,
  trivial (= equal) `n`-torsion on both sides for every `n`, and a torsion-free kernel — the exact data a
  cardinality argument has. At torus level the same holds with the count shape `T^{2g} ≅ (ℚ/ℤ)^{2g} ⊕
  ℚ^{(𝔠)}`: kill a direct summand of the `ℚ`-part. So AJ2 §4.1's last step ("`T K = 0 ⟹ K = 0`") is
  **false** for the hypotheses the tree has.

What the route reduces to is exactly **one hypothesis**: `Finite (ker AJ)`. With it the scout's
`injective_of_surjective_of_ker_finite` closes everything in 11 lines (green, axioms clean). But that
hypothesis is the analytic content itself — `Pic⁰` a compact complex torus and `AJ` a morphism of tori —
and it is unavailable in the strongest possible way: the tree has **no** `TopologicalSpace`/`CompactSpace`
instance on `Pic0` and no `Continuous abelJacobi` (0 hits), and the mouth's `AJ` is a
`Classical.choose` assembly over `exists_decomp` (`AbelJacobiMap.lean:234–236`, `:241–283`), so the
hypothesis cannot even be *stated* of it without replacing the assembly. That is the same content the pin
puts behind `S_…:133` — 43 nodes / 20,400 pin lines — which is the point of §5d: the third spelling leads
back to the same theorem.

By-products, worth keeping: the source count at `X_H` and the target count at `ΛH` both instantiate in two
lines (green), so the dimension equality's *cheap* direction comes free — `genus ℂ (X_H) ≥ finrank ℂ (S₂ Γ_H)`
from the two counts, once a consumer wants it; and the field-spelling worry of §5c is a red herring (both
counts are generic over `ℂ`; `HasCanonicalDivisor` is already an instance at `X_H`). The two gaps that
remain for that route are `Finite (ker AJ)` and the dimension equality (AJ2 §5's three items).

**Consequence for the order.** There is only one route: the modular spelling of the analytic Abel converse.
`1028` → `419` → `445` (the `ℍ` engine, with the germ home already delivered) and the boundary/side-pairing
rows → `bilRe` → `281` → `495` → `117` → `133` → `817`. Both are dispatched as of this round.

### 5f. How much of the prunable set the D–S cone actually needed: 92 %

Measured with §6's own recipe (`R` for the D–S cone, `F` for what the port holds):

| | nodes | lines |
|---|---:|---:|
| D–S cone closure | 2,308 | 1,089,430 |
| **`R` (excludable, in-cone)** | **44** | **30,570** |
| `R` ported, by name match | 33 | 26,514 (86.7 %) |
| `R` ported, by content (`677` = `Normalization`'s row, `159` = `PeriodCard`'s `(U)`) | 35 | ≈28,170 (**≈92 %**) |
| `R` still owed | 9 | ≈2,400 — `242`, `281`, `548`, `495`, `117`, `133`, `267`, `106`, `1031` |

Nineteen of `R`'s twenty largest nodes are in the tree — the cell dissection (3,374), the reciprocity
(2,388), the ball rows (1,340), the exponentiation chain (1,129), the fibre rows (1,115) — because the
consumers' own premises are that engine (`322`, `126`, `95`, `327`, `283`). `R` is 10–17 % of each
B-side consumer's closure and 2 % of `817`'s, and the D–S route needed it. The prune's genuine saving is
the part **outside** the cone: 161 nodes / 76,687 lines reachable only through the subject, which is the
RR column's phase 3. The mistake, its four mechanical causes and the rules that would have caught it are
in [RETRO-analytic-scoping](RETRO-analytic-scoping.md).

### 5d. Why the side keeps circling: one missing identity, in whichever spelling

[math/032](../../../math/032-abel-jacobi-interface.md) is the document that states the whole subject's
analytic core, and it is right about almost everything — including the two irreducible analytic inputs:
**positivity of the period pairing** and **Riemann's bilinear relation** ("$`\langle\Omega(\omega),\Omega(\omega')\rangle = 2\pi i\,\mathrm{AJ}(D)(\omega')`$",
§3.11). Its §3.13 table then splits them by side:

| input | general curve | modular curve |
|---|---|---|
| bilinear relation | analytic: Stokes on a cut surface | **absent**: the multiplier is killed by a cusp form's periods instead |

**That "absent" is the load-bearing error, and two paragraphs above it the note says the opposite**:
"the two inputs — the parabolic-functional duality of §4.3(iii) and the bilinear relation here — **are the
same statement in two geometries** … they are not one theorem, and this is the one place where the two
developments use different analysis for one conclusion." It is not a different analysis; it is the same
identity. On the general side it is ported — `AlgebraicCurve/AbelJacobi/Normalization.lean`'s docstring
says so verbatim ("this is the step of the converse Abel theorem that uses the lattice, and the one place
where Riemann's bilinear relation enters"), and `Reciprocity.lean` states it as the pin's reciprocity law.
On the modular side the same identity is the pin's `I · pet(f,g) = Σ_q conj(periodOf γ_T^q f) · (edge
integral)` — the block of §5b. §4.6 of the note lists that as owed (§4.3(iii) "the step from a parabolic
hom to a cusp form realising it", and item 6 "the differential dictionary and quotient uniformization at
`Γ_H`"), but the table had already filed the modular spelling as "absent", and every later plan inherited
the table.

**So the mathematics that is missing is one identity of the two period data at `X_H`**, and every route
to `(C₁)` needs it in some spelling:

| route | the missing identity appears as |
|---|---|
| pin multiplier family (`281`/`495`/`117`/`133`) | the Petersson–period identity (Riemann bilinear relation at `X_H`) — §5b |
| torsion dual (§5c, **struck in §5e**) | kernel finiteness, i.e. that the modular period map is a *morphism of tori of the same dimension* — the same comparison again, confirmed the hard way |
| exponentiation chain (B's delivered package) | `ΛH = Θ^*(periodLattice (XH))` and `abelJacobi ≡ periodSum mod ΛH` — the lattice half of the retired bridge |

That is why nothing converges: the three routes were priced as three different works, and they are one
theorem with three spellings, so each wave re-derives the cost of the same object. §5e's scout then
confirmed it at the third spelling rather than merely predicting it: the torsion route needs
`Finite (ker AJ)`, which *is* "the modular period map is a morphism of tori", and the tree cannot even
state it of the existing `Classical.choose` assembly. **The interface claim
"all the modular facts are at the mouth" is true and vacuous**: the mouth takes `(C₀)` and `(C₁)` as
hypotheses, so nothing is owed *at the mouth* (math/032 §0.1, §1.5; `TOPIC-modular-period-bridge`), while
`(C₁)`'s own proof is where the identity lives. Obligations were tracked per pin row and per line count,
and this content is one theorem spread over five or six rows, so no row's figure ever showed it.

**What that implies for the work order, and it is the one decision the D–S side has not taken:** either
prove the comparison (the lattice half of math/032 §4.6 item 6 — and then B's delivered reciprocity,
normalization, third-kind and exponentiation serve the modular criterion, no analytic duplication), or
prove the identity in the modular spelling (§5b, ≈1,100–1,600 port lines, a second copy of B's
`Normalization`). The bridge note priced the comparison's *geometric* content — charts, projected paths,
normalized differential reading — as expensive, and that is what made "retire the bridge" look free; but
the part `(C₁)` needs is the *lattice* statement, which is a different and possibly much smaller claim.
Scouting it is cheaper than either full route.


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

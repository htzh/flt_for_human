# The B side is stated twice, and the frontier instrument sees one spelling

**Status: measurement, 2026-12-07; corrects the B side of
[PLAN-consumers-clearance](PLAN-consumers-clearance.md) §1–§4.** The B side of that note is written in
the pin's row names and priced by "premises already ported". Both habits are wrong for this side, and
they are wrong in opposite directions: the port's own statements of the same mathematics carry no pin
node, so a *delivered* row reads as absent; and a pin row's premise count cannot be read off the port,
because the port states the criterion from one datum in a basis-free vocabulary. What follows is the
measured state, the per-row mapping between the two spellings, and the write graph that §3 was meant to
list.

Companions: [WORKORDER-AJ2](WORKORDER-AJ2-criterion-b-side.md) (the B-side order this corrects),
[WORKORDER-AJ1](WORKORDER-AJ1-uniformization-closeout.md) §1 (the costing unit used here and in §3),
[math/032](../../../math/032-abel-jacobi-interface.md) (the interface and its vocabulary),
[TOPIC-abel-jacobi-port-structure](../TOPIC-abel-jacobi-port-structure.md). Pin
`anthropics/fermats-last-theorem@aa2d8b3`.

## 0. The fact: two spellings of one criterion

The pin states the criterion on the **coordinate model**: `abelJacobiDiv b P₀ D` for a basis
`b : Module.Basis (Fin n) ℂ (regularDifferentials ℂ F)`, membership in `pathPeriodLattice b`, and an
explicit ten-hypothesis bundle (`hfg`, `[IsCurveOver]`, `[HasCanonicalDivisor]`, the surface instances,
`hF`). Every one of its rows names that bundle.

The port states the same criterion on the **basis-free model**, in six modules:

| port module | what it holds | pin node |
|---|---|---|
| `AbelJacobi/Surface.lean` | `IsFunctionField`, the derived instance bundle, `FirstKind`, `periodAlong`, `periodLattice`, `abelJacobi`, `IsThirdKind` | none |
| `AbelJacobi/Periods.lean` | the loop/period/residue vocabulary, `IsThirdKindOff`, `symplecticPair` | none |
| `AbelJacobi/Frame.lean`, `FrameExistence.lean` | `RiemannFrameData`, `exists_riemannFrameData`, `span_dual`, `periodMap_injective` | none |
| `AbelJacobi/Normalization.lean` | `exists_regular_sub_period_mem_two_pi_I_mul` — the pin's 677 | none |
| `AbelJacobi/PeriodLatticeReal.lean` | `coordinatesOfBasis`, `map_coordinates_periodLattice`, `periodLattice_realSpan` | none |

The two models are related by two rows already in the tree, so neither spelling has to be developed from
the other:

* `abelJacobiDiv_apply_basis` (`FrameExistence.lean`): for a basis `b`,
  `abelJacobiDiv (fun i => (b i : Ω)) P₀ D i = abelJacobi P₀ D (b i)` — coordinatewise, definitionally
  the same functional;
* `map_coordinates_periodLattice` (`PeriodLatticeReal.lean`):
  `Submodule.map (coordinatesOfBasis b) (periodLattice F) = pathPeriodLattice b`, with
  `coordinatesOfBasis b u = fun i => u (b i)` a `ℂ`-linear equivalence — so membership transports both
  ways.

A row of one spelling is therefore a ~15–30 line deduction from a row of the other. That is the whole
relationship between them: two presentations, not a bridge and not a second theory. It has nothing to do
with the retired A–B bridge — the `Γ_H` differential dictionary is between the *sides*, and is still out
([PROPOSAL-modular-mouth-without-bridge](PROPOSAL-modular-mouth-without-bridge.md)).

The port's register of the uniform statements is `Reserve/AbelJacobi/Uniformization.lean`: 38 `sorry`
bodies, and two rows of that same section are **proved**, not placeholders:

* `exists_isThirdKind` — four lines from the ported pin row
  `AlgebraicCurve.exists_ordDifferential_ge_neg_one_and_evalAt_eq_of_degree_eq_zero`;
* `exists_regular_sub_period_mem_two_pi_I_mul` — one line, the citation of the port module.

`exists_regular_sub_period_mem_two_pi_I_mul` **is** the pin's
`AlgebraicCurve.exists_regular_pathIntegral_sub_eq_of_abelJacobiDiv_mem_pathPeriodLattice` (677): same
conclusion, with `IsThirdKind u D` in place of the pin's separate `hη`/`hres` pair (that predicate *is*
the pair) and the basis-free membership in place of the coordinate one.

## 1. What the frontier instrument counts, and what it cannot

`frontier.Frontier.frontier()` is the union of two sets: the statement checker's `SOURCES` (pin files
checked statement-by-statement) and the port's declarations whose **last name** also names a pin node
(`tiers()`'s `names`; private declarations included, which is the tool's recorded false-positive
direction in the other sense — a pin row can read as ported because a `private` helper of the same last
name exists). It scans `lean/FLTForHuman` *and* `lean/Reserve` (`DEFAULT_PORT_ROOTS`), so the reserve is
read — but a reserve row in the port's own vocabulary still contributes nothing, because its name
matches no pin node.

Measured on the current tree:

* `pay.has` is `False` for every port-vocabulary row of the interface:
  `AlgebraicCurve.isPrincipal_of_mem_periodLattice`,
  `AlgebraicCurve.abelJacobi_divisorOf_mem_periodLattice`,
  `AlgebraicCurve.exists_degree_eq_zero_and_abelJacobi_sub_mem_periodLattice`,
  `AlgebraicCurve.nonempty_pic0_equiv_quotient_periodLattice`,
  `AlgebraicCurve.exists_isThirdKind`,
  `AlgebraicCurve.exists_regular_sub_period_mem_two_pi_I_mul`,
  `AlgebraicCurve.exists_riemannFrameData`, `AlgebraicCurve.periodLattice_realSpan`,
  `AlgebraicCurve.abelJacobiClass_eq_zero_iff`, `AlgebraicCurve.abelJacobi_correspondence`,
  `AlgebraicCurve.isPrincipal_of_isThirdKind_period`. Only the pin twin,
  `AlgebraicCurve.abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal`, resolves.
* Of the **69 declarations** in the six modules of §0, exactly **2** have a last name that also names a
  pin node, and both are coincidences: `ord_neg` (an S_ prelude lemma, `AlgebraicCurve.Place.ord_neg`)
  and `periodMap_injective`, which is the *A-side* node `ModularCurve.periodMap_injective`. The second
  is a false positive in the other direction — the frontier marks a 26-line A-side row ported because a
  B-side row bears its name. It is outside the D–S cone, so it does not move §3's figures; it is the
  mechanism, visible.
* `spec-pin:` wires: the B modules that carry pin rows carry them (`PathPrimitive` 6, `PathIntegralCalculus`
  4, `PrimitiveAlong` 4, `PeriodLatticeSpan` 2, `Reciprocity` 2, `ReciprocityRaw` 2, `ThirdKindExistence`
  4, `Pic0/*` 5–6); the six modules of §0 carry **0**.

Two consequences, and they are the reason the plan's B numbers mislead:

1. **A delivered row can read as absent.** 677 is delivered (`Normalization.lean:470`, no `sorry`), yet
   the pin node 677 is outside the frontier, so §3 lists it as a row to write.
2. **A planned port row has no measurement at all.** The criterion rows AJ1 W1 and AJ2 §2 name are not
   pin nodes; their premise sets are port lemmas, and the frontier cannot see either side of the
   comparison.

## 2. What the plan's B table gets wrong

* **§1's wiring sentence.** "Every module in the table is `spec-pin`-wired" is false for the six modules
  of §0 — that is 6 of the 13 B modules, and they are the ones that hold the criterion's vocabulary.
* **"A row at n/n is pure assembly."** The fraction measures *premise closure*: the pin's own proof stays
  inside ported material. It says nothing about the size of the proof body. 871 is 5/5 and is 871 lines
  of pin proof; transcribing it is the A-row price, 0.8 × 871 ≈ 696 lines.
* **677 is not a row to write.** It is a C row: the delivered port row plus the two adapters of §0, ≈20
  lines. The plan puts it in the same "pure assembly" bracket as 871, and §4's order starts with the two
  as if they were the same size.
* **193 is an assembly in its own pin proof.** Its `S_` file is 193 lines, but the proof is three calls —
  `exists_ordDifferential_…_of_degree_eq_zero`, the 677 twin, `isPrincipal_of_forall_pathIntegral_eq_two_pi_I_mul`
  — plus four small glue rows from its prelude (`thirdKind_sub`, `dCoordFn_mul_mem_of_le`,
  `le_ord_of_dCoordFn_mul_mem`, `evalAt_dCoordFn_mul_of_mem`), none of which is homed publicly
  (`Normalization.lean:231` has only a `private` `isThirdKindOff_sub`). Once 677 and 82 exist it is a C
  row, ≈60–100 lines.
* **The table is incomplete.** Eleven rows of the measured set had no row of the table: six were not
  named anywhere (`245`, `1115`, `509`, `1031`, `106`, and the `exists_finset_card_le_span_eq_pathPeriodLattice`
  row — there are two different 267-line rows, and only the `Place` one was named), and five only inside
  a cell (`1340`, `599`, `1129`, `159`, the `Place` `267`). The ordinary port debt below the B rows is in
  no row at all (§3.5).
* **The roots list omits its second-largest item.** §3's paragraph names 267, 159, 599, 1340 and 771 as
  roots; it omits `exists_meromorphicOrderAt_eq_of_forall_pathIntegral_eq_two_pi_I_mul` (1,129 lines,
  cited by 82), the largest row on this side after 1340, and the engine rows under it.

## 3. The measured B-side write graph

Three consumers, measured with the frontier's own conventions (ported set `F`, pruned set `R` from
`ds_prunable`): the rows below are the pruned rows in the consumers' cones that are absent from `F`.
`P/T` is premises ported / premises. Cost is the A-row price, 0.8 × the pin file's lines.

### 3.1 The criterion and the converse-Abel chain

| row | lines | P/T | A-cost | still absent |
|---|---:|---|---:|---|
| `AlgebraicCurve.abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal` (C₀) | 245 | 0/1 | 196 | 1115 |
| `AlgebraicCurve.eventually_abelJacobiDiv_fibre_sub_mem_pathPeriodLattice` | 1,115 | 6/9 | 892 | 599, `sum_fibre_evalAt_eq_zero_of_smul_D_mem_regularDifferentials`, 156 |
| `AlgebraicCurve.exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice` (C₃) | 871 | 5/5 | 696 | — |
| `…exists_regular_pathIntegral_sub_eq_of_abelJacobiDiv_mem_pathPeriodLattice` (677) | 677 | 5/5 | **C ≈20** | delivered (`Normalization`) |
| `AlgebraicCurve.Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice` (C₁) | 193 | 3/5 | **C ≈60** | 677, 82 |
| `AlgebraicCurve.Divisor.isPrincipal_of_forall_pathIntegral_eq_two_pi_I_mul` (82) | 82 | 0/2 | 65 | 1129, 771 |
| `…exists_meromorphicOrderAt_eq_of_forall_pathIntegral_eq_two_pi_I_mul` (1129) | 1,129 | 4/5 | 903 | 553 |

### 3.2 The correspondence layer (for `322`)

| row | lines | P/T | A-cost | still absent |
|---|---:|---|---:|---|
| `…exists_ball_abelJacobiVec_sub_sub_mem_pathPeriodLattice` | 599 | 5/5 | 479 | — |
| `…exists_ball_abelJacobiVec_restrictAlong_sub_sub_mem_pathPeriodLattice` | 509 | 4/6 | 407 | 599, 246 |
| `AlgebraicCurve.abelJacobiDiv_correspondence_sub_vecMul_mem_pathPeriodLattice` | 605 | 5/7 | 484 | 1340, 599 |
| `…exists_ball_abelJacobiDiv_correspondence_sub_sub_mem_pathPeriodLattice` | 1,340 | 11/17 | 1,072 | 156, 938, 246, 286, 60, 509 |
| `…Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero_complex` | 323 | 6/8 | 258 | 605, 193 |

### 3.3 `(U)`, the lattice and the arithmetic (for `95`)

| row | lines | P/T | A-cost | still absent |
|---|---:|---|---:|---|
| `…exists_abelJacobiDiv_sub_mem_pathPeriodLattice_and_image_mem_nhds` | 1,031 | 4/4 | 824 | — |
| `…Pic0.exists_addEquiv_quotient_submodule_of_chartedSpace_complex` (the pin's `(U)`) | 159 | 2/6 | 127 | 106, 245, 193, 871 |
| `…discreteTopology_pathPeriodLattice_and_span_eq_top` | 106 | 1/2 | 84 | 267 (`exists_finset_card_le_span_eq_pathPeriodLattice`) |
| `…exists_finset_card_le_span_eq_pathPeriodLattice` | 267 | 0/3 | 213 | 507, 1031, 193 |
| `…Pic0.exists_addEquiv_quotient_submodule_complex` | 33 | 1/2 | 26 | 159 |
| `…Pic0.natCard_torsion_prime_eq_pow_genus_complex` | 61 | 0/2 | 48 | 33, 109 |
| `Submodule.natCard_torsionBy_quotient_eq_pow_finrank` | 109 | leaf | 87 | — |
| `…Pic0.natCard_torsion_prime_eq_pow_genus` | 45 | 4/5 | 36 | 61 |
| `…Pic0.exists_nsmul_eq` | 130 | 0/1 | 104 | 267 (`Place.exists_natCast_dvd_ord_sub_single_sub_single`) |
| `…Place.exists_natCast_dvd_ord_sub_single_sub_single` | 267 | 6/7 | 213 | 126 |
| `…Pic0.abelJacobiCard_genus` (the `327`/`283` hub) | 113 | 0/2 | 90 | 45, 130 |

The three consumer rows themselves are §2's: `…_complex` (126, 4/6, 100), `…freeAlgebra_…` (322, 12/13,
257), `…finite_torsion_of_isAlgClosed_of_charZero` (95, 7/8, 76).

### 3.4 Which of these rows each consumer's pin proof actually cites

The rows above are one graph, but no consumer needs all of it. Measured, membership of the consumer's
closure (not just its direct premises):

| row | 126 | 322 | 95 | 327 / 283 |
|---|:-:|:-:|:-:|:-:|
| `(C₁)` 193 | ✓ | ✓ | ✓ | ✓ |
| `(C₃)` 871 | ✓ | — | ✓ | ✓ |
| `(C₀)` 245 | — | — | ✓ | ✓ |
| `(U)` 159 / 33 | — | — | ✓ | ✓ |
| the count 109 / 61 / 45 / 113 | — | — | ✓ | ✓ |
| 599, the ball row | — | ✓ | ✓ | ✓ |
| 509 / 605 / 1340, the correspondence proper | — | ✓ | — | — |

So the triple is forced without the count at all: `(C₁)` by every consumer, `(C₃)` by 126 alone, `(C₀)`
by 95's own count-free route. What the count branch adds is not a fourth criterion row — it is `(U)`,
the arithmetic block and the count — and it enters through one door only: the two Tate-module consumers
327 and 283, whose single unported premise is `Pic0.abelJacobiCard_genus` (113), the *cardinality*
`∀ n, Nat.card (Pic0.torsion (p^n)) = p^(2 g n)` at the curve's own field (their proofs instantiate it
at `AlgebraicClosure ℚ`, which is `JH`'s field, `ModularCurve/XH/FunctionField.lean:123`).

`(U)` is not a fourth obligation: it is the pin's 159-line packaging of `(C₀)`, `(C₁)` and `(C₃)`
(`Nonempty (Pic0 ≃+ Dual ⧸ Λ)`, built by `Submodule.mkQ` from the three), and once the three exist its
marginal cost is the assembly itself, ≈127 lines, plus the 33-line complex instance. What the count
needs from it is the *lower* bound (`AJ` is onto the `p`-torsion of the torus), which is `(C₃)`'s
content — so `(C₃)` is needed for 327/283 through the count even if 126 were rerouted.

**Measured for the cheapest consumer.** 126 was closed in scratch (65 lines, untracked, not part of the
port) over exactly `(C₁)` and `(C₃)` and divisor algebra: one headline at the pin's statement with its
`spec-pin:` wires, the main line six `have`s, `#print axioms` `[propext, Classical.choice, Quot.sound,
sorryAx]` with the `sorryAx` only from the two uniform rows. Nothing the consumer needs was inexpressible
in the uniform vocabulary — the pin's own proof's chart reading (`hF`), its basis `b`, its `finrank`
argument and its `Nonempty (Place ℂ F)` case split all disappear. So the residual for 126 is
[WORKORDER-AJ1](WORKORDER-AJ1-uniformization-closeout.md)'s rows 1 and 6 (`(C₃)` and `(C₁)`), not 126's
node — and it cannot be homed before they land in the tree, because `lean/lakefile.lean` keeps the
dependency one-way: `Reserve` may import `FLTForHuman`, and `FLTForHuman` must never import `Reserve`
(the tree has zero such imports). The reserve's interface rows are therefore a *statement* register, not
something a tree consumer can cite; each of them has to land in the tree before its consumers do.

**95 does not need the count.** Its pin proof uses the complex count
(`natCard_torsion_prime_eq_pow_genus_complex`, 61) for exactly one thing — `Nat.card ≠ 0` — and then
`Nat.finite_of_card_ne_zero`. The route is: descent to `K₀`, extension to `ℂ`, the two ported
`natCard_torsion_eq_of_constantFieldExtension` equalities, and `h3`. A *finiteness* statement at `ℂ`
serves the same purpose (`Nat.card` of a finite nonempty type is positive, and `0` is in the torsion),
and finiteness at `ℂ` is the cheap thing: `AJ` descends to `Pic⁰` by `(C₀)`, is injective by `(C₁)`,
and `Pic⁰[n] ↪ (1/n)Λ/Λ` is finite once `Λ` is finitely generated (`periodLattice_finite`, the
reserve's W2 row 8, ≈40 lines off the frame). So 95 can be closed by `(C₀)` + `(C₁)` +
`periodLattice_finite` + the ported descent rows + ≈15 lines, and it need not wait on 61, `(U)` or the
lattice-algebra block. What the pin's own proof does not supply is any *torsion data at a field*: the
ported `Pic0/Torsion.lean` rows are reductions (`finite_torsion_of_forall_primePow` takes the
prime-power finiteness as a hypothesis; `natCard_torsion_eq_of_constantFieldExtension` moves counts
between fields); the only datum in the chain is the complex count, which the criterion supplies.

### 3.5 The ordinary debt below them, in no row of the plan

These are not in the pruned set (no subject pattern in their names); they are ordinary port rows the
same proofs cite. 11 rows / 4,391 raw lines:

| row | lines | gloss |
|---|---:|---|
| `AlgebraicCurve.Place.evalAt_trace_eq_sum_fiber` | 938 | the trace/residue formula over a fibre; the correspondence layer's engine |
| `AlgebraicCurve.exists_eventuallyEq_evalAt_of_meromorphicAt` | 771 | analytic-to-algebraic: a function meromorphic everywhere is in the field |
| `AlgebraicCurve.isPrimitiveAlong_comp_extChartAt_of_hasDerivAt_readDifferential` | 553 | the `IsPrimitiveAlong` chain rule the exponentiation reads a chart with |
| `AlgebraicCurve.exists_isUnit_det_evalAt_differentialCoeff` | 507 | the period matrix of a basis of regular differentials is invertible |
| `Manifold.exists_ne_zero_and_sum_mul_eventuallyEq_zero_of_degree_lt_card` | 376 | the Riemann–Roch half of 771 |
| `AlgebraicCurve.sum_fibre_evalAt_eq_zero_of_smul_D_mem_regularDifferentials` | 323 | the fibre sum of a regular multiple vanishes |
| `AlgebraicCurve.Place.ord_sub_algebraMap_eq_analyticOrderNatAt_chartRead` | 286 | order vs chart order along a restriction |
| `AlgebraicCurve.Place.continuous_restrictAlong` | 246 | continuity of the finite-extension place map |
| `Manifold.exists_forall_eventuallyEq_const_of_meromorphicOrderAt_nonneg` | 175 | constancy from nonnegative order (maximum principle) |
| `Complex.circleIntegral_mul_deriv_div_sub_eq_sum_analyticOrderNatAt` | 156 | the circle integral of `G·Φ'/ (Φ − t)` as a residue sum |
| `Complex.circleIntegral_div_sub_eq_sum_div_deriv` | 60 | its simple-pole case |

## 4. What this changes in the plan

**Scope.** The B side's pin-spelled debt is 23 rows / 10,009 raw lines on the criterion, correspondence,
`(U)` and arithmetic — 18 of them / 9,345 in the three B consumers' cones, and `113`, `45`, `130`, `109`
and the `Place` row `267` added for `327`/`283` — plus 11 engine rows / 4,391 raw lines, plus the three
consumers / 543. With 677 and 193 taken as the `C` rows they are, that is ≈11,300 port lines. The
plan's reading — "four rows in the port's vocabulary, of which `(C₃)` is ≈870 and `(U)` ≈145" — prices a
*different* route: the port's own one-datum statement of
the four criterion rows, whose proof is not the pin's and whose cost is unknown (AJ2 §2.3's wall stands
either way, because 82 ← 1129 is the exponentiation in both routes). The two routes are close in price,
not far: the uniform route buys `(C₀)` ≈1,700, `(C₃)` ≈870, `(C₁)` the 2,453-line chain and `(U)` ≈145,
and still owes the pin-spelled statements the consumers cite, as adapters; the transcription route buys
the same chain plus 871, 245, 1115 and the rest at their `S_` files. What separates them is **risk, not
size**: every row of the transcription route has a file to copy, three of the uniform route's four have
no proof anywhere.

**The double count, which is the actual defect.** The two orders name the same rows twice and neither
says so: AJ1 W1 rows 3–5 (`abelJacobi_divisorOf_mem_periodLattice`, `isPrincipal_of_mem_periodLattice`,
`exists_degree_eq_zero_and_abelJacobi_sub_mem_periodLattice`) are `B`/unknown, while PLAN §3's `(C₀)`
245, `(C₃)` 871, `(C₁)` 193 and 82 are the same content at the pin's names. A manager reading both counts
`(C₃)` twice — ≈870 in AJ2 §2.4 and 696 in §3 — and `(C₁)` twice, and `(C₀)` twice. One family has to be
the home and the other marked as adapters; there are 22 of them at ≈25 lines each, so the choice is
which proofs are transcribed, never whether a bridge exists.

**Home and direction.** One spelling per row, and the direction should be the one the tree already
enforces: the pin's rows are the transcribable ones (their proofs are the `S_` files, their premises are
in `F`, and the D–S consumers literally cite them), and the port's uniform rows are *derived* from them
by the two adapters of §0. That is the opposite of AJ1 W1 rows 3–5's `B` label ("write from math/032",
unknown) and of AJ2 §2.4's "≈870 written": under this reading `(C₃)` is A (≈696 + the adapter), `(C₁)` is
C (677 delivered + 82 transcribed + glue), `(C₀)` is A from 245 ← 1115 (≈196 + 892) unless the port's
log-derivative route is chosen, and `(U)` is the pin's 159 (A ≈127) over 106/245/193/871, the port's uniform `(U)` being an
adapter from it.

**What is genuinely port-side, and stays.** The frame and its existence (`exists_riemannFrameData`, from
the ported reciprocity), the normalization (677's content), third-kind existence, the real span, and the
correspondence's *definitions*. These replace the cell-dissection/reciprocity subject — which is why the
eleven large `CellDissection` rows and the 2,388-line `exists_loops_pathIntegral_reciprocity_raw` are on
no list: they are in `F` at their pin names.

**Order, on the measured graph.** 677 (C) and 599 (A) first — both premise-closed. Then the
exponentiation chain: 82 ← 1129 ← 553, 771 ← 376 ← 175 (3,086 raw lines, ≈2,470). Then 193 (C), 871 (A), 605 ← 1340/509/599,
then `(C₀)` 245 ← 1115 (or the log-derivative route), then `(U)`: 106 ← 267 ← 507, 1031, 193;
159 ← 106, 245, 193, 871; 33; and the arithmetic 61 ← 33, 109; 45; 130 ← 267; 113.

95 forks off before `(U)`: with §3.4's substitution it needs `(C₀)`, `(C₁)` and `periodLattice_finite`
only, and closes while the count is still in progress. So the count's chain — `159`/`33`, `109`, `61`,
`45`, `130`, `113` — is a branch for `327`/`283` alone, not a gate on `95` or on `126`/`322`.

## 4a. Delivered (2026-12-07): the criterion, the lattice and `(U)`

The six rows of the `C*` order are in the tree, `sorry`-free, axiom-clean
(`[propext, Classical.choice, Quot.sound]` on every one), each in its own descriptive module with the
reserve's statement:

| row | tree home | what it holds |
|---|---|---|
| `(C₃)` | `AbelJacobi/JacobiInversion.lean` | pin `871` verbatim, wired, + the basis-free row (own) |
| `(C₀)` | `AbelJacobi/ForwardAbel.lean` | pin `245` verbatim, wired, + the basis-free row (own) |
| `(C₁)` | `AbelJacobi/ConverseAbel.lean` | pin `82` verbatim, wired; the coordinate `193` at the port's bundle (own); the basis-free row (own) |
| `(U)` | `AbelJacobi/Uniformization.lean` | `abelJacobiClass`, `abelJacobiClass_eq_zero_iff`, `Nonempty (Pic0 ≃+ Dual ⧸ Λ)` |
| `(C₂)` | `AbelJacobi/PeriodLatticeFinite.lean`, `AbelJacobi/PeriodLatticeRank.lean` | `Module.Finite`, `Module.Free`, and `finrank ℤ Λ = 2 * genus` off the frame |

The converse-Abel chain below `193` is in the tree too: `553` (`AbelJacobi/PrimitiveChartRule.lean`),
`1129` (`AbelJacobi/Exponentiation.lean`), `771` (`Place/MeroAlgebraic.lean`),
`175`/`376` (`Analysis/Complex/MeromorphicConstancy.lean`), and on the `(C₀)` side `156`
(`Analysis/Complex/CircleIntegralOrderNat.lean`), `599`/`323`/`1115` (`AbelJacobi/FibreSumConstancy.lean`),
`245` (`ForwardAbel`). Third-kind existence and the normalization were already there. The reserve shrank
in the same touch: its copies of the ported rows are gone — not aliased — so
`Reserve/AbelJacobi/Uniformization.lean` lost `abelJacobiClass`, `divisorOf`, `divisorOf_apply`,
`(C₀)`, `(C₁)`, `(C₃)`, `abelJacobiClass_eq_zero_iff`, `periodLattice_finite`, `periodLattice_free`,
`periodLattice_realSpan` and `(U)`, and what remains there is the register of what is still owed
(`periodLattice_finrank` and §3–§8; 38 `sorry`s → 31). Nothing in the reserve referred to the deleted
rows, and every module under `Reserve/AbelJacobi/` still builds.

**What this opened.** `126` is homed: `AbelJacobi/Pic0/Divisibility.lean` (67 lines) proves the pin's
row at its statement, `spec-pin`-checked, and — because its two premises are now tree rows — it is
**axiom-clean** (`[propext, Classical.choice, Quot.sound]`), where the scratch version still carried
`sorryAx` from the reserve. `95` is homed too: `AlgebraicCurve/Pic0/FiniteTorsion.lean` (204 lines, axiom-clean,
`1 ok / 0 mismatch`) proves finiteness at `ℂ` from `(C₀)`, `(C₁)` and `periodLattice_finite` — no
count, no `(U)`, so the fork in §3.4 was right — and then transfers to the consumer's field by the
pin's own descent/extension card equalities and `Nat.finite_of_card_ne_zero`. The count is needed only
for the cardinality, i.e. for `327`/`283`. And `322` gained `599`, with `509`/`605`/`1340` (the
correspondence proper) still owed.

The shared prelude then got its home: `AbelJacobi/ChartReading.lean` (967 lines, unwired, tier 3) now
carries the `FibreSumProof` block verbatim — same namespace, same names, so every citation resolves
unchanged — and `FibreSumConstancy` fell from 1,725 to 848 lines, keeping only its three wired headlines.
That removed 15 `spec/decl_markers.tsv` entries at once (the block is now in an unwired module, so
nothing in it is diffed) and let the wired module read `3 ok / 0 mismatch / 0 own`. What remains in
`dedup` is **debt, not a design**: 20 clusters / ~190 lines of small private helpers, duplicated across
`PeriodLatticeSpan`, `PrimitiveChartRule`, `Exponentiation`, `PrimitiveAlong`, `ChartReading`,
`Reciprocity`, `ReciprocityRaw` and `Surface`. It is an artifact of the porting order — each wave
transcribed one `S_` file whole, and each `S_` file carries its own file-local prelude — and nobody has
rebound the copies. The fact that the pin duplicates these rows does not excuse the port: a *private*
helper is not statement-diffed, so fidelity to the pin imposes nothing on it. Two of the clusters
(`dCoordFn_mem`, `differentialCoeff_mem`) already have a home in `CellDissection/{LocalCalculus,
PeriodsResidues}.lean`, and depending on that subject is fine — the pruned set is only a device that stops
`frontier.py` from porting those nodes on its own, not an import constraint. Four more
(`infinite_place`, `analyticAt_coordChange`, `isRational`,
`ordDifferential_nonneg_of_mem_regularDifferentials`) have `Place/` or `Surface` homes already; the rest
belong in `ChartReading.lean` or should be inlined (< 6 lines each). Rebind, do not copy: that is the
cleanup owed. One more item is not even a copy-removal but a *specialisation*: the rank-two tail of
`Elliptic/TateModule.lean` (`finite_torsionBy`, `mulP_surjective`, `proj_surjective`, `basisOfCard`,
`moduleFinite_and_free`, `finrank = 2`, all under `hcard = (p^n)^2`) is the `d := 2` instance of
`Elliptic/TateModuleRankD.lean`, whose hypothesis is the same `hcard` with `d` in place of `2`. So that tail
is one-line citations of the generic block, its statements unchanged, the Galois-action `rep` and the
coordinate-set API staying where they are.

The reserve followed: `finite_torsion` left it as well (its `ℂ` content is the tree's
`Pic0.finite_torsion_of_isFunctionField`), so `Uniformization.lean` is at 30 `sorry`s, and its §3 header
now says the finiteness is not owed there.

**A trap worth recording: the rank is not free from spanning plus finiteness.** `finrank ℤ Λ = 2 * g` does
**not** follow from "`Λ` is free and spans `Dual ℂ V` over `ℝ`": `ℤ·2 + ℤ·π ⊆ ℝ` is free of rank two and
`ℝ`-spans a one-dimensional space. What makes it work is having *both* bounds — the frame gives `Λ` as the
`ℤ`-span of `2 g` periods, so `finrank ℤ Λ ≤ 2 g`, and a `ℤ`-basis of `Λ` spans `Λ` over `ℝ` too
(`Submodule.span_span_of_tower` with `periodLattice_realSpan`), so `2 g = finrank ℝ (Dual ℂ V) ≤
finrank ℤ Λ`. Equality follows, and no discreteness argument is needed.

**A bundle-level fact the delivery exposed.** The pin states its rows at *two* levels: the abstract
instance bundle (`[TopologicalSpace (Place ℂ F)] [ChartedSpace …] [IsManifold …] …`) and, in the
interface, `IsFunctionField ℂ F`. A pin row at the abstract bundle is transcribable only when its whole
cone is ported there — true for `871`, `82`, `1129`, `771`; false for `193`, whose proof needs the pin's
`677`, and the only port home for that row is the *uniform* normalization, whose type bakes in the
surface's `@instTopologicalSpace` and so cannot be applied at a free topology variable. The reserve
records the same fact (`Interface.lean:184`, `pin_exists_regular_pathIntegral_sub_eq`, `.stated`). So
`193` is delivered at the port's bundle and the pin-bundle `193`/`677` pair is not on the route. This
does not touch the D–S consumers: `126`, `95` and `322` state themselves at `hfg` + `[IsCurveOver]` +
`[IsAlgClosed] [CharZero]`, with no abstract bundle.

## 5. Reproduce

From the repo root (`tools/deps` is untracked; run the scripts with it on the path):

```python
import sys; sys.path.insert(0, 'tools/deps')
import frontier
fr = frontier.Frontier(); pay = fr.pay
# 1. the port's rows are not pin nodes
for q in ['AlgebraicCurve.isPrincipal_of_mem_periodLattice',
          'AlgebraicCurve.exists_regular_sub_period_mem_two_pi_I_mul',
          'AlgebraicCurve.exists_isThirdKind']:
    print(pay.has(q), q)                     # False, False, False
print(pay.has('AlgebraicCurve.abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal'))  # True
# 2. two of 69 declarations of the six plan-side modules name a pin node
pinlast = {q.rsplit('.', 1)[-1] for q in pay.d.names}
import re
pat = re.compile(r'^(?:private |noncomputable |protected )*(?:theorem|lemma|def|abbrev|instance)\s+([\w.]+)')
names = []
for m in ['Surface', 'Frame', 'FrameExistence', 'Normalization', 'Periods', 'PeriodLatticeReal']:
    src = open(f'lean/FLTForHuman/AlgebraicCurve/AbelJacobi/{m}.lean').read().split('\n')
    names += [mm.group(1).rsplit('.', 1)[-1] for l in src if (mm := pat.match(l))]
print(len(names), len([n for n in names if n in pinlast]))      # 69 2
```

For the tables of §3, take the pruned set as in [PLAN-consumers-clearance](PLAN-consumers-clearance.md)
§6 and, for each row, print `pay.lines`, the fraction of `pay.cites` inside `fr.frontier(...)`, and the
names of the absent ones; the row set is `R ∩ cone(consumer) \ F` for the three consumers, plus the
ordinary part obtained by dropping the pruned set from the same closure (`needed(..., avoided=frozenset())`).

# The consumers of A–J — and whether the A–J side is ready

**Status: plan, 2026-12-07.** This is the A–J-side survey: who consumes the Abel–Jacobi interface, what
they will cite, and whether *that* is ready. It is deliberately not scoped to one target — the consumers
are the rows of any demand whose cone reaches an A–J row, and the D–S remainder is the largest such
demand, so §0.1 states how the two readings relate.

Every figure is measured on the current tree with `tools/deps` on the pin
`anthropics/fermats-last-theorem@aa2d8b3`, port `mathlib v4.34.0`, with the CLI's default frontier
reading (`include_s=False`); §7 reproduces all of it.

Companions: [WORKORDER-AJ2](../deligneSerre/WORKORDER-AJ2-criterion-b-side.md) (§2 the four criterion
rows, §3 the `X_H` row, §6 the W0 hygiene that landed),
[TOPIC-abel-jacobi-port-structure](../TOPIC-abel-jacobi-port-structure.md) (the subject),
[TOPIC-abel-jacobi-normalization-supplier](../deligneSerre/TOPIC-abel-jacobi-normalization-supplier.md),
[TOPIC-remainder-top-down](../deligneSerre/TOPIC-remainder-top-down.md) (the demand whose A–J part this
note prices), and the wave just landed, [WORKORDER-AJ2-w1-fibre-constancy](../deligneSerre/WORKORDER-AJ2-w1-fibre-constancy.md).

## 0. The verdict

**The interface is delivered; what remains is assembly, and this note measures how much.** Nine demanded
rows are the entry doors to A–J. Across their cones sit **55 interface rows that the port does not
declare under their pin names**; the closure under them is **95 nodes / 41,081 lines**, in two *disjoint*
families (§2) — and **38 of those 95 nodes (15,419 lines) have every premise already ported**, i.e. they
are rows to write over delivered material, not mathematics to find. The remaining 57 are dominated by
three roots (below), which AJ1's costing unit prices. §4 is the order; §5 the acceptance test per consumer.

Three findings shape it:

* **the two sides are disjoint** — the closure of the modular interface rows is 57 nodes / 25,482 lines
  and that of the `Path` ones 38 nodes / 15,599, with no node in common, so they are two independent
  orders, not one. (Partitioning the 95 nodes by the family they are *stated* in gives 61 `ModularCurve`
  / 26,207 and 34 `AlgebraicCurve` / 14,874 — a different and equally valid cut; the row-side one is the
  one that prices the waves.) Four consumers are served by the modular side, five by the `Path` side —
  and, because there is no bridge, nothing is transported between them;
* **the `Path` consumers are almost pure interface**: their five-row union cone is 15,926 lines, of which
  15,599 are interface rows. The modular consumers' union cone is 25,872, of which only 9,889 are — the
  rest is the place dictionary and the Hecke algebra, which they need anyway;
* **the pin's own `(C₁)` route at `X_H` costs ≈21,800 lines**, because it runs through the
  multiplier/Petersson family; that single fact re-prices the modular consumers (§3.3, §6.1) and is the
  one place where the port should not follow the pin.

Two statements elsewhere needed correcting, and are corrected there in this pass: that the interface rows
are "proved" (they are not declared under their pin names — they are written as assemblies, §3), and that
the pruned subject is "unported" (its engines are delivered; the reserve's 53 `sorry`s are the statement
register, §6.2).

## 0.1 Scope: this survey, and how it sits in the D–S reading

The nine rows of §1 are the demanded rows whose *own names* are A–J-shaped, taken from the `--ds` demand
snapshot (`needed_after_af131.json`, 58 rows). That snapshot applies the D–S prune
(`ds_prunable.removed`: the `abelJacobi` / `pathIntegral` / `CellDissection` / `pathPeriodLattice` names,
44 nodes / 30,570; `frontier.py --ds` avoids 140 / 74,620 once the nodes only reachable through them are
counted). The two readings are

| reading | needed |
|---|---:|
| D–S target, `--ds` (the demand snapshot, and this survey's entry doors) | 58 nodes / 32,895 lines |
| D–S target, prune off | 144 nodes / 70,608 lines |

**The pruned 58 is not a closed plan, and that is the reason this survey exists.** Eight A–J-shaped rows
survive the prune — 817, 653, 302, 656, 322, 130, 95, 57 (3,032 lines) — and *their* A–J premises do not:
`ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal` (313),
`…isPrincipal_of_…` (133) and the 415-line assembly all match the `abelJacobi` pattern and are cut with
the subject. The prune's own justification is a single step — the `freeAlgebra_lift` supply, whose
replacing row (`exists_linearEquiv_tensor_regularDifferentials_x1FunctionFieldBar_cuspForm`, 329 lines)
*is* ported — so the switch is legitimate for that supply and does not reach the eight retained capstones.

Two consequences for the plan. The A–J work D–S owes is the **interface** path: the obligations behind
those eight rows, which is what §1–§5 price. And the prunable part is the general-curve **`Path`
supply** — the `pathIntegral` / `CellDissection` family, 10,333 lines of obligation and 15,599 of closure
(§2) — which D–S may drop and an arbitrary-curve consumer may not.

The survey prices both from the nine entry doors, because that is the cut that decides the order: 55
obligations / 25,780 lines, 95 nodes / 41,081 lines of closure, 38 / 15,419 premise-complete.

## 1. The consumers

| row | silo | needed (whole cone) | of which A–J | family |
|---|---:|---:|---:|---|
| `ModularCurve.exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf` | 817 | 55 / 24,527 | 14,492 | Mod |
| `ModularCurve.exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf` | 302 | 56 / 24,829 | 14,794 | Mod |
| `ModularCurve.exists_heckeEquivariant_linearEquiv_tateModule_jH_padicInt_tensor_periodLatticeOf` | 653 | 57 / 25,482 | 15,447 | Mod |
| `ModularCurve.exists_heckeEquivariant_parabolicHoms_to_dual_tateModule_jH` | 390 | 58 / 25,872 | 15,447 | Mod |
| `ModularCurve.moduleFinite_and_free_padicInt_tateModule_jH` | 327 | 28 / 10,546 | 6,483 | Path |
| `AlgebraicCurve.Pic0.finite_torsion_of_isAlgClosed_of_charZero` | 95 | 23 / 9,633 | 6,290 | Path |
| `AlgebraicCurve.Pic0.exists_nsmul_eq` | 130 | 12 / 5,350 | 3,082 | Path |
| `AlgebraicCurve.Pic0.exists_antisymmWeilPairing` | 656 | 13 / 6,006 | 3,738 | Path |
| `AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero` | 322 | 19 / 9,340 | 5,779 | Path |

Union of the four modular cones: 58 nodes / 25,872. Union of the five `Path` cones: 39 nodes / 15,926.
The "of which A–J" column counts A–J-shaped nodes in the row's own cone, so the modular rows grew when
the canonical reading is used (the tier-3 `S_`-only registrations are not credited) while the `Path` rows
did not. The two demanded rows that *look* like A–J consumers are not:
`ModularCurve.JOne.exists_finiteDimensional_smul_eq_self_of_torsion` and
`ModularCurve.exists_orbitMap_torsionOrbit_places_qExpFunctionFieldC_gammaH` have no A–J row in their
needed sets.

The **direct** A–J premises are few, and they form chains — which is what makes the order in §4 obvious:

```text
Mod:   313 (C₀ at X_H) ─┐
       133 (C₁ at X_H) ─┼→ 817 ─→ 302 ─→ 653 ─→ 390
       684 (Hecke row) ─┘        (ported)

Path:  113 (abelJacobiCard_genus) ──────────────────────→ 327
       61 (natCard_torsion_prime_eq_pow_genus[_complex]) → 95
       193 (C₁ Path), 871 (C₃ Path), 599/509/605/1340 (ball rows) → 130, 656, 322
```

`817`'s third direct premise, `ComplexPlaceDictionaryOf.exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf`
(684), **is** ported (`HeckeAbelJacobi.lean`, `spec-pin`-wired), so it is not in the needed sets.

## 2. The obligation inventory, in two disjoint families

| family | rows | silo | closure under that family's obligations |
|---|---:|---:|---:|
| `ModularCurve` — the `ℍ` engine at `X_H`: the criterion, its multipliers, its Petersson/winding rows | 33 | 15,447 | 57 nodes / 25,482 |
| `AlgebraicCurve` — the `Path`/`pathPeriodLattice` criterion at an arbitrary curve | 22 | 10,333 | 38 nodes / 15,599 |
| **both** | **55** | **25,780** | **95 nodes / 41,081** |

The closures are disjoint (57 + 38 = 95), so the families can be dispatched simultaneously. The largest
single obligations are the four modular capstones (817 / 653 / 390 / 302), the dictionary row
`exists_tendsto_realizeOf_smul_of_forall_ord_eq_zero` (1,073), the `Path` fibre-constancy row
`eventually_abelJacobiDiv_fibre_sub_mem_pathPeriodLattice` (1,115) and the `Path` exponential row
`exists_meromorphicOrderAt_eq_of_forall_pathIntegral_eq_two_pi_I_mul` (1,129).

## 3. The one shelf and the four bottlenecks

**3.1 The premise-complete shelf — 38 nodes / 15,419 lines.** Every one of these has *all* its premises
already in the tree; the measured own-closure is the row itself. Seven are A–J interface rows:

| row | lines | family |
|---|---:|---|
| `ModularCurve.abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer` (the pin's forward Abel at `X_H`) | 415 | Mod |
| `ModularCurve.exists_meromorphic_logDeriv_eq_of_int_residue` | 557 | Mod |
| `ModularCurve.exists_mem_periodLatticeOf_eq_sum_intCast_mul_edgeIntegral_of_isParabolicHom` | 810 | Mod |
| `AlgebraicCurve.exists_abelJacobiDiv_sub_mem_pathPeriodLattice_and_image_mem_nhds` | 1,031 | Path |
| `AlgebraicCurve.exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice` (the pin's `(C₃)`) | 871 | Path |
| `AlgebraicCurve.exists_regular_pathIntegral_sub_eq_of_abelJacobiDiv_mem_pathPeriodLattice` | 677 | Path |
| `AlgebraicCurve.exists_ball_abelJacobiVec_sub_sub_mem_pathPeriodLattice` | 599 | Path |

The other 31 are the engine rows directly under them —
`exists_isBigO_slash_realizeOf_mul_deriv_realizeOf_of_forall_ordDifferential_nonneg` (1,028),
`Place.evalAt_trace_eq_sum_fiber` (938),
`ComplexPlaceDictionaryOf.exists_realizeOf_mul_deriv_realizeOf_eq_div_add_gammaH` (625),
`isPrimitiveAlong_comp_extChartAt_of_hasDerivAt_readDifferential` (553), and smaller. Split: 27 nodes /
9,237 lines `ModularCurve`, 11 nodes / 6,182 lines `Path`.

**The 415-line row is the one to land first.** It is the pin's
`abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer`, and its three premises —
`eventually_abelFibreSumOf_sub_mem_periodLatticeOf` (1,547, the node ported in the previous wave),
`abelFibreSumOf_inv` (100) and `periodAlongOf_smul_sub_periodAlongOf_eq_periodOf` (98) — are all
ported. It is the assembly the WORKORDER-AJ2 §3.5 table records as owed (the `Finset`/`Int.toNat`
bookkeeping and the place-order weighting), it is the direct premise of `313` (`(C₀)` at `X_H`) and
through it of the whole modular chain to `390`, and it is the only A–J row on that chain with no
research left in it.

**3.2 Bottleneck I — the `ℍ`→algebraic dictionary at `X_H`: 4 nodes / 2,181 lines.**
`exists_tendsto_realizeOf_smul_of_forall_ord_eq_zero` (1,073) is what lets the fibre-sum statement be
read at the *algebraic* place dictionary, and it is the only premise `313` has that is not available.
Beside it sit `exists_realizeOf_mul_deriv_realizeOf_eq_div_add_gammaH` (625) and
`exists_tendsto_div_smul_of_eventuallyEq_realizeOf_of_tendsto` (381). This is where the `ℍ` side meets
the place side, and it is why `313` closes a 1,933-line cone over a 313-line silo.

**3.3 Bottleneck II — the multiplier/Petersson family: 43 nodes / 20,400 lines.** The pin's route to
`(C₁)` and `(U)` at `X_H`: `multiplier_eq_exp_of_abelJacobi_add_petersson_eq_zero_gammaH` (242),
`multiplier_eq_one_of_norm_eq_one_...` (281), `exists_norm_multiplier_eq_one_and_...` (548),
`exists_cuspForm_mul_exp_periodOf_eq_one_...` (495), `petersson_mem_periodLatticeOf_iff_re_periodOf_int`
(391 / 124), `periodAlongOf_add_petersson_mem_periodLatticeOf_of_multiplier_eq_exp` (256),
`exists_mem_periodLatticeOf_sum_periodAlongOf_add_petersson_...` (606),
`exists_meromorphic_smul_eq_mul_of_slashInvariant_residue` (814),
`exists_mem_periodLatticeOf_tendsto_windingPairing_smoothedFundamental` (874), and the two integral rows
(841, 693). **This is the expensive one, and it is optional**: `133` — the row it exists to prove — has a
21,807-line closure, 85 % of the whole modular consumers' cone. §6.1 decides.

**3.4 Bottleneck III — the `Path` exponential: 12 nodes / 7,254 lines.**
`exists_meromorphicOrderAt_eq_of_forall_pathIntegral_eq_two_pi_I_mul` (1,129) is the pin's
exponentiation chain on the dissected surface; `eventually_abelJacobiDiv_fibre_sub_mem_pathPeriodLattice`
(1,115) is the `Path` twin of the row the previous wave landed (fibre-sum local constancy, in the
path-period vocabulary); `exists_ball_abelJacobiDiv_correspondence_sub_sub_mem_pathPeriodLattice` (1,340)
is the correspondence-ball row behind `freeAlgebra_lift_...`. Nothing in the port covers these: the
`Path`-free proposal replaced this route at `X_H`, not at an arbitrary curve.

**3.5 Bottleneck IV — the `Path` chart calculus: 6 nodes / 2,438 lines.**
`dCoordGenerates_of_isCurveOver` (1,237 — the global `DCoordGenerates` instance WORKORDER-AJ2 §8.4
already flags as a ~20-line port repair), `exists_isPrimitiveAlong_of_mem_regularDifferentials` (730),
`Place.readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv` (462),
`exists_isUnit_det_evalAt_differentialCoeff` (507),
`sum_fibre_evalAt_eq_zero_of_smul_D_mem_regularDifferentials` (323),
`exists_eventuallyEq_evalAt_of_meromorphicAt` (771).

The four bottleneck unions overlap (they share engine rows), so they do not add: the authoritative
totals are the family split of §2 — 16,970 lines of `ModularCurve` bottleneck and 8,692 of `Path`.

## 4. The waves

Size in port lines; each wave is premise-closed under the ones before it, except where §6.1 says
otherwise.

| wave | content | size | unblocks |
|---|---|---:|---|
| **A1** | the premise-complete **Modular** shelf: the 415-line assembly and the 26 engine rows under it | **9,237** | the `(C₀)` side of the modular chain; no research below it |
| **A2** | the premise-complete **`Path`** shelf: `(C₃)`-shape 871, the image/nhds row 1,031, the regular-integral row 677, the ball row 599 and 7 engine rows | **6,182** | `Pic0.exists_nsmul_eq` and the `Pic0` torsion chain |
| **B1** | bottleneck I, the `ℍ`→algebraic dictionary | **2,181** | `313`; `(C₀)` at `X_H` complete |
| **B2** | bottleneck III, the `Path` exponential chain | **7,254** | `245` (`(C₀)`-Path), then `193` (`(C₁)`-Path) |
| **B3** | bottleneck IV, the `Path` chart calculus (make the `DCoordGenerates` instance first, §6.3) | **2,438** | `193`, `871`'s chart inputs, the ball rows |
| **C1** | `313`, then `133` — `(C₀)` and `(C₁)` at `X_H` | **446** | the modular chain |
| **C2** | `817` — the capstone `Pic⁰ ≅ Dual ⧸ Λ` with Hecke equivariance | **817** | `302` |
| **C3** | `302`, then the two Tate-module rows `653` / `390` | **1,345** | the four modular consumers |
| **D1** | bottleneck II, the multiplier/Petersson family | **20,400** | `133` on the pin's route — **replaceable, §6.1** |
| **E** | the nine consumers themselves (§5) | 9 rows | the D–S remainder §8 |

Three observations that decide the dispatch:

1. **A1 + A2 are transcription-grade and independent.** 15,419 lines whose premises are all in the tree,
   split 9,237 / 6,182 between the families; they are the only A–J work with no research risk, and they
   are ready to dispatch today to two agents.
2. **The modular chain is `A1 → B1 → C1 → C2 → C3`** *only if* `133` is routed through the port's own
   exponentiation chain (§6.1). On the pin's route the chain also needs D1, and D1 is 20,400 lines —
   more than every other A–J wave combined.
3. **The `Path` chain is `A2 → B3 → B2 → 193 → {130, 656, 322}`**, and the `Path` consumers need almost
   nothing else: their union cone is 15,926 lines of which 15,599 is A–J. They are the cheaper half by
   a wide margin, provided `193` (`(C₁)`-Path) collapses as B2 + B3 expect — the port already has
   `exists_ordDifferential_ge_neg_one_and_evalAt_eq_of_degree_eq_zero` and the normalisation, which is
   why `193`'s closure is 3,956 rather than the pin's 193-line silo suggests.

## 5. Acceptance, per consumer

A consumer is unblocked when its **direct** A–J premises are ported and statement-checked; the check is
`#print axioms` on the consumer (no `sorryAx`) plus `spec/check_port.py` on the row that carries it.

| consumer | direct A–J premises | after |
|---|---|---|
| `817` | `313`, `133`, `684` (ported) | A1 + B1 + C1 + (D1 or §6.1) |
| `302` | `817` | C2 |
| `653` | `302` + `exists_basis_periodLatticeOf_...` | C3 |
| `390` | `653` + `exists_linearEquiv_parabolicHoms_dual_...` | C3 |
| `327` | `Pic0.abelJacobiCard_genus` (113) | A2 |
| `95` | `natCard_torsion_prime_eq_pow_genus[_complex]` (61 / 45) | A2 + the `Pic0` count |
| `130` | none direct; `193`, `871`, `599` sit in its cone | A2 + B2 + B3 |
| `656` | `130` + `torsion.exists_addMonoidHom_eval_eq_pairing` | `130` |
| `322` | the three `freeAlgebra_lift_...` rows, whose `_complex` (323) sits on the ball rows `605` / `1,340` | A2 + B2 |

## 6. Decisions this plan needs

**6.1 `(C₁)` at `X_H`: the pin's multiplier route (20,400 lines) or the port's exponentiation chain
(≈2,500)?** The pin proves `isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH` (133) through the
multiplier/Petersson family: a multiplier of modulus one is `exp` of a period, so the principal divisor
is read off a `cuspForm · exp(periodOf)`. Its closure is 21,807 lines. The port's alternative is
WORKORDER-AJ2 §2.3's chain — third kind **proved**, normalisation **proved**, exponentiation **owed**
(blueprint 2,453 raw lines, to be brought in under that by the ported
`Analysis/Complex/LogBranchAndPrimitiveRoot.lean`). **Recommendation: take the exponentiation chain.**
It is cheaper by an order of magnitude, it is the statement that also serves an arbitrary curve, and
the multiplier route's other dividend (`(U)` at `X_H`) is delivered by `C2`/`C3` anyway. The cost of the
choice is that D1 is then off the modular critical path — which is the point.

**6.2 The reserve's 53 `sorry`s.** `Reserve/AbelJacobi/Uniformization.lean` (38) and `Interface.lean`
(15) state the general-curve interface and the obligation ledger with `sorry` bodies. Nothing in
`FLTForHuman/`'s cone imports them any more (W0 cut the mouth's import), so they are honest statements
of intent — but `Interface.lean`'s `stated` dispositions now read as claims that the reserve *has* the
content, which it does not. **Recommendation:** re-audit the ledger in wave A1, when the `ModularCurve`
rows land and its `stated` entries can point at proofs rather than at the interface.

**6.3 `dCoordGenerates_of_isCurveOver` (1,237) is a port repair, not a port.** WORKORDER-AJ2 §8.4
records that `Place.ordDifferential` of the zero differential is junk-valued outside the *scoped*
`DCoordGenerates` instances, and that a ~20-line global instance would retire two caveats (`§8.4` and the
`criticalValues_finite` hypothesis). The `Path` family needs the 1,237-line pin row; the port needs the
instance. **Recommendation:** make the instance first and re-measure — the row may collapse, and B3 is
already the cheapest `Path` bottleneck.

## 7. Reproducing this note

From the repo root, no Lean build needed:

```python
import json, sys
sys.path.insert(0, 'tools/deps')
import frontier
fr = frontier.Frontier(); pay = fr.pay
P = fr.frontier(mode='union', include_s=False)             # what the port holds (the CLI default)
names = json.load(open('tools/deps/build/needed_after_af131.json'))['needed']['names']
aj_keys = ('abelJacobi', 'periodLattice', 'PathIntegral', 'pathIntegral', 'segAt', 'mouth',
           'residue', 'Residue', 'Pic0', 'pic0', 'periodAlongOf', 'periodOf')
aj = lambda n: any(k in pay.qual(n) for k in aj_keys)
cons = [q for q in names
        if any(k in q for k in ('abelJacobi', 'periodLatticeOf', 'pic0_complex', 'tateModule_jH', 'Pic0.'))]
for q in cons:                                              # §1
    i = pay.pid(q); need = frontier.needed(pay.cites, i, ported=P)
    print(f'{pay.lines(i):5d} {len(need):3d}/{pay.total_lines(need):6d} '
          f'A-J {pay.total_lines({n for n in need if aj(n)}):5d}  {q}')
oblig = set()                                               # §2
for q in cons:
    oblig |= {n for n in frontier.needed(pay.cites, pay.pid(q), ported=P) if aj(n)}
cl = set()                                                  # §3
for n in oblig: cl |= frontier.needed(pay.cites, n, ported=P)
ready = [n for n in cl if frontier.needed(pay.cites, n, ported=P) == {n}]
fam = lambda n: 'Path' if pay.qual(n).startswith('AlgebraicCurve.') else 'Mod'
for f in ('Mod', 'Path'):
    print(f, len([n for n in oblig if fam(n) == f]), pay.total_lines([n for n in oblig if fam(n) == f]),
          len([n for n in cl if fam(n) == f]), pay.total_lines([n for n in cl if fam(n) == f]),
          len([n for n in ready if fam(n) == f]), pay.total_lines([n for n in ready if fam(n) == f]))
```

Expected: §1's nine rows, with the A–J totals `14,492 / 14,794 / 15,447 / 15,447 / 6,483 / 6,290 / 3,082 /
3,738 / 5,779`; the union cones 25,872 (Mod) and 15,926 (`Path`); §2's `55 / 25,780 / 95 / 41,081`, whose
per-family closures are `57 / 25,482` (modular obligations) and `38 / 15,599` (`Path` obligations), and
whose partition by the family a node is stated in is `61 / 26,207` and `34 / 14,874`;
§3's ready shelf `38 / 15,419`, split `27 / 9,237` and `11 / 6,182`; §0.1's D–S reading `144 / 70,608`
prune off, `58 / 32,895` with `--ds`, and the 56 A–J rows' closure `120 / 59,799`.

**Not in this recipe:** the silo of the consumer rows themselves (they are pin rows; their sizes are
TOPIC-remainder-top-down §1), and any judgement about whether a pin row can be replaced by a port-side
statement — that is decision 6.1, a mathematics question, not a measurement.

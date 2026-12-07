# Clearing the six A–J-blocked D–S consumers

**Status: plan, 2026-12-07.** The D–S column's remaining work that depends on the Abel–Jacobi interface
is concentrated in **six demanded rows**. This note names them, names the eight interface rows that
block them, prices each, and gives the order. It is the D–S-side counterpart of the A–J survey
[../aj/PLAN-consumers.md](../aj/PLAN-consumers.md); the subject itself is
[../TOPIC-abel-jacobi-port-structure.md](../TOPIC-abel-jacobi-port-structure.md).

Pin `anthropics/fermats-last-theorem@aa2d8b3`, port `mathlib v4.34.0`. Every figure is measured with
`tools/deps` on the current tree, CLI default reading; §7 reproduces it.

## 0. What "the six" are, and why they cannot be pruned

The D–S demand is read with `--ds`, which avoids the prunable set
`R` = `ds_prunable` (`abelJacobi` / `pathIntegral` / `CellDissection` / `pathPeriodLattice` names):
44 nodes / 30,570 lines, of which the D–S cone contains 140 / 74,620 once the nodes only reachable
through them are counted. That reading needs **58 nodes / 32,895**; without the prune the target needs
**144 / 70,608**.

The prune is legitimate where the note that defines it says it is — one supply step, the
`freeAlgebra_lift` row, replaced by the ported differentials ↔ cusp-forms transport
(`exists_linearEquiv_tensor_regularDifferentials_x1FunctionFieldBar_cuspForm`, 329 lines, in the tree).
It is **not** a discharge of the rows that *cite* `R`: a demanded row with an edge into `R` has no
premise left once `R` is avoided, and the `--ds` frontier cuts that edge silently. Measured on the
census of demanded rows that cite a node of `R` directly:

**six rows, 1,970 lines of statement, and they cannot be reached without the pruned set.**

| consumer | silo | stranded premise(s) |
|---|---:|---|
| `ModularCurve.exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf` | 817 | `ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal` (313), `…isPrincipal_of_…` (133), `…exists_mapDomain_eq_heckeDivHBar_…` (684, **ported**) |
| `ModularCurve.moduleFinite_and_free_padicInt_tateModule_jH` | 327 | `Pic0.abelJacobiCard_genus` (113) |
| `AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero` | 322 | `…freeAlgebra_lift_…_complex` (323) |
| `ModularCurve.moduleFinite_padicInt_tateModule_jOne` | 283 | `Pic0.abelJacobiCard_genus` (113) |
| `AlgebraicCurve.Place.exists_natCast_dvd_ord_sub_single_sub_single_complex` | 126 | `Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice` (193), `exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice` (871) |
| `AlgebraicCurve.Pic0.finite_torsion_of_isAlgClosed_of_charZero` | 95 | `Pic0.natCard_torsion_prime_eq_pow_genus_complex` (61) |

(`frontier.py --ds` also prints "2 needed nodes cannot reach F without R"; those are the two `TateCurve`
leaves and a different diagnostic. The six above are the *consumers* of the pruned subject.)

## 1. The eight blocking rows, and what each costs

They are 2,691 lines of statement over 8 rows; one is ported, so seven remain.

| blocker | lines | closure | state |
|---|---:|---:|---|
| `ComplexPlaceDictionaryOf.exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf` | 684 | 0 | **ported** (`ModularCurve/Period/HeckeAbelJacobi.lean`) |
| `AlgebraicCurve.exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice` (the pin's `(C₃)` in the `Path` vocabulary) | 871 | **871** | **premise-complete** |
| `ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal` (`(C₀)` at `X_H`) | 313 | 1,933 | needs the 415-line assembly + the 1,073-line dictionary |
| `AlgebraicCurve.Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice` (`(C₁)` in the `Path` vocabulary) | 193 | 3,956 | needs the `Path` exponential and chart calculus |
| `AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero_complex` | 323 | 9,018 | `Path` correspondence balls |
| `AlgebraicCurve.Pic0.natCard_torsion_prime_eq_pow_genus_complex` | 61 | 9,538 | `Path` count |
| `AlgebraicCurve.Pic0.abelJacobiCard_genus` | 113 | 10,219 | `Path` count |
| `ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH` (`(C₁)` at `X_H`) | 133 | 21,807 | the pin's multiplier/Petersson route — or the port's exponentiation chain (§4.6) |

Union closure of the seven unported: **89 nodes / 38,236 lines**, of which **38 nodes / 15,419 are
premise-complete** — every premise already in the tree. The two families are disjoint again: 58 nodes /
24,435 modular, 31 / 13,801 `Path`; the premise-complete halves are 27 / 9,237 and 11 / 6,182.

## 2. The order

Each wave is premise-closed under the ones before it; "clears" names the consumer(s) it unblocks.

| wave | content | size | clears |
|---|---|---:|---|
| **P1** | the premise-complete shelf: `(C₃)`-`Path` (871), the 415-line assembly `abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer`, and the 36 engine rows under them | **15,419** | half of `126`; the ground under `313` |
| **P2** | the `ℍ`→algebraic dictionary (`exists_tendsto_realizeOf_smul_of_forall_ord_eq_zero`, 1,073, with its two small companions) | **2,181** | — (completes `313`'s premises) |
| **P3** | `313` (`(C₀)` at `X_H`, 313) | **313** | — (`817`'s first premise) |
| **P4** | the `Path` engine: `exists_meromorphicOrderAt_eq_of_forall_pathIntegral_eq_two_pi_I_mul` (1,129), `eventually_abelJacobiDiv_fibre_sub_mem_pathPeriodLattice` (1,115), the chart calculus, then `193` | **≈7,400** | `126` |
| **P5** | `113` (`abelJacobiCard_genus`, 10,219) and `61` (`natCard_torsion_prime_eq_pow_genus_complex`, 9,538), sharing their `Pic0` count engine | **≈13,000** | `327`, `283`, `95` |
| **P6** | `323` and the correspondence balls (9,018) | **≈6,000** | `322` |
| **P7** | `133` (`(C₁)` at `X_H`) by the route of §4.6 | **≈2,500** or **20,400** | `817` |

`817` is last because `133` is: with `P1`–`P3` done it is one row away from the pin's `(C₀)`, and the
whole `A–J` interface is then reduced to the converse direction.

## 3. What is already in place, and must not be rebuilt

The waves of 2026-12-05..07 landed the pieces every one of these rows rests on:

* the `ℍ`-level residue theorem (`ModularForms/Analytic/{CuspFormResidue,LevelOneResidue,PeriodicVanishing,SlashInvariantResidueSum}.lean`);
* the fibre-sum constancy node `eventually_abelFibreSumOf_sub_mem_periodLatticeOf`
  (`ModularCurve/Period/AbelFibreConstancy.lean`), `sorry`-free, its `hvan` discharged;
* the modular mouth `ModularCurve/Period/AbelJacobiMap.lean` — `Pic⁰(X_H) ≅ Dual ⧸ Λ` with `(C₀)`/`(C₁)`
  as hypotheses, no `Path`, no bridge, no `Reserve` import;
* the third kind (`AbelJacobi/ThirdKindExistence.lean`) and the normalisation
  (`AbelJacobi/Normalization.lean`).

## 4. Decisions, and the ones already taken

**4.1 There is no bridge on any live route.** The `SegmentCompatible` differential dictionary, the
lattice identification `LatticeIdentified`, `DictEquiv` and `Bridge.map_periodLattice_le` are **retired**:
no step of this plan compares the modular period data with an arbitrary curve's. The modular rows are
read in the port's own vocabulary (`periodLatticeOf`, `periodAlongOf`, `abelFibreSumOf`) and the `Path`
rows in theirs.

The mathematics stays where it is, in `Reserve/AbelJacobi/` — `Bridge.lean` (the dictionary and the
lattice comparison), `CriterionAtXH.lean` (Abel at `X_H` read through it) and `CurveCriterion.lean` (the
curve-level `hC0` assembly over it), plus §7 of `Uniformization.lean` where the `SegmentCompatible`
definition is stated — because a later consumer of both spellings may want the definitions. Each of those
headers now says it is retired and points here; a note or docstring that presents a bridge as a live step
is stale. What the mouth uses instead is `ModularCurve/Period/AbelJacobiMap.lean`, which has no bridge,
no `Path`, and no `Reserve` import.

**4.2 The `(C₀)`/`(C₁)` rows are stated, not assumed.** `Uniformization.lean` §8 states the consumers at
the pin's generality with `sorry` bodies; those are the statements of intent, and this plan's rows
discharge the modular and `Path` instances of them.

**4.3 `dCoordGenerates_of_isCurveOver` is a port repair.** WORKORDER-AJ2 §8.4 records that
`Place.ordDifferential` of the zero differential is junk outside the *scoped* `DCoordGenerates`
instances; a ~20-line global instance would retire that caveat and may collapse the 1,237-line pin row
the `Path` exponential needs. Do it before P4.

**4.4 Which `(C₁)` at `X_H`.** The pin's route to `133` runs through the multiplier/Petersson family
(20,400 lines, 43 nodes). The port's alternative is the exponentiation chain of WORKORDER-AJ2 §2.3 —
third kind and normalisation proved, the exponentiation owed (blueprint 2,453 raw lines, and
`Analysis/Complex/LogBranchAndPrimitiveRoot.lean` is already ported). **Recommendation: the
exponentiation chain**; it is cheaper by an order of magnitude, it is the statement that also serves an
arbitrary curve, and the multiplier route's only extra dividend, `(U)` at `X_H`, is delivered by `817`
anyway.

**4.5 The reserve's 53 `sorry`s.** `Uniformization.lean` (38) and `Interface.lean` (15) state the
general-curve interface and the obligation ledger. Nothing in `FLTForHuman/`'s cone imports them. Read
their `stated` dispositions as "the interface states this", never as "the port holds this".

## 5. Acceptance, per consumer

Unblocked = its stranded premises ported, `lake build` green, `#print axioms` = `[propext,
Classical.choice, Quot.sound]`, and `spec/check_port.py` clean on the row that carries it.

| consumer | becomes reachable after | check |
|---|---|---|
| `817` | P1–P3 and P7 | `#print axioms ModularCurve.exists_bijective_…` |
| `327`, `283` | P5 | `…moduleFinite_and_free_padicInt_tateModule_jH`, `…_jOne` |
| `322` | P6 | `…freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero` |
| `126` | P1 and P4 | `…exists_natCast_dvd_ord_sub_single_sub_single_complex` |
| `95` | P5 | `…finite_torsion_of_isAlgClosed_of_charZero` |

## 6. Where the status lives now

The A–J status was scattered over six notes. It is consolidated as follows; a change goes in one place.

| question | file |
|---|---|
| what the subject is, and what it is not | [../TOPIC-abel-jacobi-port-structure.md](../TOPIC-abel-jacobi-port-structure.md) |
| what the interface owes, and the four criterion rows | [WORKORDER-AJ2-criterion-b-side.md](WORKORDER-AJ2-criterion-b-side.md) |
| who consumes it, and what each consumer's cone costs | [../aj/PLAN-consumers.md](../aj/PLAN-consumers.md) |
| the D–S rows that are blocked, and the order to clear them | this file |
| the D–S remainder as a whole | [TOPIC-remainder-top-down.md](TOPIC-remainder-top-down.md) §8 |
| why the bridge route is out, and what replaced it | [PROPOSAL-modular-mouth-without-bridge.md](PROPOSAL-modular-mouth-without-bridge.md) §5/§7/§8, [TOPIC-modular-period-bridge.md](TOPIC-modular-period-bridge.md) |
| the residue theorem's route, and its resolution | [TOPIC-residue-theorem-routes.md](TOPIC-residue-theorem-routes.md) |
| the last landed wave, with its traps | [logs/aj2-w1-fibre-constancy.md](../../logs/aj2-w1-fibre-constancy.md) |

## 7. Reproducing this note

From the repo root:

```python
import json, sys
sys.path.insert(0, 'tools/deps')
import frontier, prune, ds_prunable
fr = frontier.Frontier(); pay = fr.pay
P = fr.frontier(mode='union', include_s=False)          # the CLI default reading
root = pay.closure(pay.pid(ds_prunable.TARGET))
R, _, _ = prune.build_removed(pay, 'none', root, also=list(ds_prunable.EXTRA))
R |= pay.nodes_matching(list(ds_prunable.PATTERNS), root)      # what --ds avoids
dem = [pay.pid(q) for q in json.load(open('tools/deps/build/needed_after_af131.json'))['needed']['names']]
six = [n for n in dem if any(c in R for c in pay.cites(n))]
print(len(six), pay.total_lines(six))                          # 6 / 1970
pre = {c for n in six for c in pay.cites(n) if c in R}
print(len(pre), pay.total_lines(pre))                          # 8 / 2691
unported = {n for n in pre if n not in P}
U = set()
for n in unported: U |= frontier.needed(pay.cites, n, ported=P)
ready = {n for n in U if frontier.needed(pay.cites, n, ported=P) == {n}}
print(len(unported), pay.total_lines(unported))                # 7 / 2007
print(len(U), pay.total_lines(U), len(ready), pay.total_lines(ready))   # 89 / 38236 / 38 / 15419
```

Expected: `6 / 1970`, `8 / 2691`, `7 / 2007`, `89 / 38236`, `38 / 15419`.

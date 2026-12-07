# The six D–S consumers of Abel–Jacobi: what is delivered, and what is assembly

**Status: understanding + write order, 2026-12-07.** Abel–Jacobi is delivered, on both sides. What the
D–S column still has is **six rows whose proofs are assemblies over that delivered material**. This note
says which side each of the six belongs to, which delivered rows it will cite, and exactly which rows
between it and the tree still have to be written — measured, per row, as how many of its premises are
already ported.

It is the D–S-side counterpart of the A–J survey [../aj/PLAN-consumers.md](../aj/PLAN-consumers.md);
the costing unit for the rows below is [WORKORDER-AJ1](WORKORDER-AJ1-uniformization-closeout.md) §1–§2.
Pin `anthropics/fermats-last-theorem@aa2d8b3`, port `mathlib v4.34.0`; §6 reproduces §2–§3.

## 0. The frame — three things that are settled, and the word that misled the earlier drafts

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
   port's own names (§1).

So: **there are no A–J obligations left in D–S.** What is left is writing rows. The useful measurement
is not "is this pin row ported" (under its pin name, usually not) but **how many of a row's premises are
already in the tree**; that fraction decides whether a row is assembly or work.

## 1. The delivered inventory the six cite

| side | modules | what they give |
|---|---|---|
| **A** (modular) | `ModularCurve/Period/{PeriodLatticeBasis,PeriodLatticeRank,PeriodLatticeSpan,PeriodSumDivisor,AbelFibreSum,AbelFibreConstancy,AbelJacobiMap,HeckeAbelJacobi}`, `ModularCurve/ComplexPlaceDictionary*`, `ModularForms/Analytic/{CuspFormResidue,LevelOneResidue,PeriodicVanishing,SlashInvariantResidueSum}` | the period lattice and its rank, the period sums, the Hecke Abel–Jacobi rows, the fibre sum and its local constancy, `Pic⁰(X_H) ≅ Dual ⧸ Λ` *modulo the two Abel directions*, the place dictionary and its order law, the `ℍ`-level residue theorem |
| **B** (generic curve) | `AlgebraicCurve/AbelJacobi/{Surface,PathIntegralCalculus,Periods,Frame,FrameExistence,Normalization,ThirdKindExistence,PrimitiveAlong,Reciprocity,ReciprocityRaw,PeriodLatticeReal,PeriodLatticeSpan}`, `AlgebraicCurve/Pic0/{Torsion,BaseChange,BaseChangeDescent,DivisorialPairing,WeilPairing}`, `AlgebraicCurve/Differential/*`, `AlgebraicCurve/Place/*` | the curve from `IsFunctionField ℂ F`, the path integral and its calculus, the frame of loops and its existence, the normalization, third-kind existence, the real span, torsion finiteness at prime powers, base change and descent, the divisorial and Weil pairings |

Every module in the table is `spec-pin`-wired and axiom-clean; that is what makes §3's rows short.

## 2. The six consumers

Measured: a demanded row of the `--ds` read that cites a row of the pruned complex-analytic set. Four are
side A, two are side B, and the two `Pic0`-arithmetic ones (327, 283) are side-A rows whose *content* is
side B's arithmetic — which is exactly why the sides are separate and why nothing is transported.

| consumer | side | delivered vs to write |
|---|---|---|
| `ModularCurve.exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf` (817) | A | **delivered:** `exists_mapDomain_eq_heckeDivHBar_…` (the Hecke divisor row), the place dictionary, `addSubgroupClosure_range_periodAlongOf_eq_top`, `exists_hasEquivariantPrimitiveOf`, and `AbelJacobiMap`'s assembly. **to write:** `(C₀)` 313, `(C₁)` 133 |
| `ModularCurve.moduleFinite_and_free_padicInt_tateModule_jH` (327) | A + B arithmetic | **to write:** `Pic0.abelJacobiCard_genus` 113 |
| `ModularCurve.moduleFinite_padicInt_tateModule_jOne` (283) | A + B arithmetic | same 113 |
| `AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero` (322) | B | **delivered:** `hasCanonicalDivisor_of_isCurveOver`, `Differential.correspondence_mem_regularDifferentials`, the charted order law, `finite_and_finrank_regularDifferentials_eq_genus`. **to write:** `…_complex` 323, whose own gap is 605 and 193 |
| `AlgebraicCurve.Place.exists_natCast_dvd_ord_sub_single_sub_single_complex` (126) | B | **to write:** 193 (`(C₁)`) and 871 (`(C₃)`) |
| `AlgebraicCurve.Pic0.finite_torsion_of_isAlgClosed_of_charZero` (95) | B | **delivered:** `Pic0.finite_torsion_of_forall_primePow`, `natCard_torsion_eq_of_constantFieldExtension`. **to write:** 61 |

## 3. The rows to write, with what each still lacks

The fraction is **premises already ported / premises**, by count; the "still absent" column is what the
row itself waits on. A row at *n/n* is pure assembly.

| row | lines | ported/total | still absent |
|---|---:|---|---|
| `AlgebraicCurve.exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice` (`(C₃)`, B) | 871 | **5/5** | — |
| `AlgebraicCurve.exists_regular_pathIntegral_sub_eq_of_abelJacobiDiv_mem_pathPeriodLattice` (B) | 677 | **5/5** | — |
| `ModularCurve.abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer` (forward Abel assembly, A) | 415 | **3/3** | — |
| `ModularCurve.ComplexPlaceDictionaryOf.two_mul_ramification_eq_card_stabilizer_gammaH` (A) | 30 | — | delivered under a port name (`OrbitStabilizer`, `CardStabilizerRamification`): an adapter, not a proof |
| `ModularCurve.ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal` (`(C₀)`, A) | 313 | 5/8 | 1073, 415, 30 |
| `ModularCurve.ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH` (`(C₁)`, A) | 133 | 3/5 | 219, 117 |
| `AlgebraicCurve.Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice` (`(C₁)`, B) | 193 | 3/5 | 677, 82 |
| `AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero_complex` (B) | 323 | 6/8 | 605, 193 |
| `AlgebraicCurve.abelJacobiDiv_correspondence_sub_vecMul_mem_pathPeriodLattice` (B) | 605 | 5/7 | 1340, 599 |
| `ModularCurve.exists_tendsto_realizeOf_smul_of_forall_ord_eq_zero` (A) | 1,073 | 2/3 | one 102-line row |
| `ModularCurve.ord_eq_zero_of_not_mem_of_realizeOf_tendsto` (A) | 219 | 5/9 | 4 rows |
| `ModularCurve.ComplexPlaceDictionaryOf.exists_meromorphic_meromorphicOrderAt_eq_of_…_gammaH` (A) | 117 | 2/5 | 445, 814, 495 |
| `AlgebraicCurve.Divisor.isPrincipal_of_forall_pathIntegral_eq_two_pi_I_mul` (B) | 82 | 0/2 | 1129, 771 |
| `AlgebraicCurve.Pic0.abelJacobiCard_genus` (B) | 113 | 0/2 | 130, 45 |
| `AlgebraicCurve.Pic0.natCard_torsion_prime_eq_pow_genus_complex` (B) | 61 | 0/2 | 109, 33 |
| `AlgebraicCurve.Pic0.exists_nsmul_eq` (B) | 130 | 0/1 | 267 |
| `Submodule.natCard_torsionBy_quotient_eq_pow_finrank` (B) | 109 | leaf | — (lattice algebra) |
| `AlgebraicCurve.Pic0.natCard_torsion_prime_eq_pow_genus` (B) | 45 | 4/5 | 61 |
| `AlgebraicCurve.Pic0.exists_addEquiv_quotient_submodule_complex` (B) | 33 | 1/2 | 159 |

Read the table as a write graph, not a list. Its **roots** — the only places where a proof has to be
found rather than assembled — are the leaf 109 and the few rows whose premises are themselves rows above
them: 267, 159, 599 and 1340, 771, and the three `ℍ`-engine rows 445 / 814 / 495. They are exactly
[AJ1](WORKORDER-AJ1-uniformization-closeout.md) §2's rows 11–21 (side B) and W6's rows 28–32 (side A),
which is why AJ1's costing unit — *where the proof comes from and what it costs*, source `A`
(transcribe the pin: 0.8 × its `S_` lines), `B` (write from math/032), `C` (cite the port) — is the right
instrument for them, and a frontier read is not.

## 4. Order

The sides are independent, so the six split into two parallel orders.

**Side A → `817`.** `415` (assembly) → `30` (adapter) → `1073`, whose one missing premise is a 102-line
row → `313` (`(C₀)`). Then `133` (`(C₁)`): `219` ← 4 rows, and `117` ← `445`/`814`/`495`, which is the
pin's multiplier/Petersson route. `133` is the one row in the graph whose proof is a genuine choice —
the pin's multiplier route, or the port's exponentiation chain (AJ2 §2.3; third kind and normalization
already delivered) — and AJ2 §2.3's argument for the chain stands. `327` and `283` wait on side B's `113`.

**Side B → `126`, `95`, `322`.** `871` and `677` (both pure assembly) → `193` → `82` ← `1129`, `771`.
`95`: `61` ← `109` (leaf) and `33` ← `159`; `113` ← `130` ← `267`. `322`: `323` ← `605` ← `599`/`1340`,
and `193`.

## 5. What is not owed, and cannot be read off a frontier

* **No bridge, no dictionary, no lattice identification.** A consumer is served by its own side; the two
  sides' period lattices are never compared.
* **No new analytic input.** The `ℍ` residue theorem, third-kind existence, the normalization, the frame
  and its existence, the reciprocity and the real span are all delivered (§1).
* **A row's absence from the frontier is not a debt.** `frontier.py` matches pin names and wires, so a
  row whose content is in the tree under a port name reads as "needed" — `two_mul_ramification` above is
  the small case. The instrument that decides what to write is the **premise fraction** of §3, read by
  hand.
* **The reserve's `sorry`s are the register, not a backlog**: 38 in `Uniformization.lean` and 15 in
  `Interface.lean`, all statements of intent, none in any cone.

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
```

Expected: `6 / 1970` and the six rows of §2; then §3's fractions, `5/5`, `5/5`, `3/3`, `5/8`, `3/5`,
`3/5`, `6/8`, `0/2`, `0/2`, `0/1`, `0/0`.

# The remainder, top-down — what the D–S port still owes

**Status: rewritten 2026-12-04, A–J sections revised 2026-12-07.** The route is settled and the prunable
complex-analytic subject is ported, so the earlier version's "two walls" framing is dead. What remains is
the demand's own rows, the one open column (`XMult`), the definition layer, and the carried items.

Since the rewrite, the Abel–Jacobi side moved twice: the `ℍ`-level residue theorem landed
(`ModularForms/Analytic/{CuspFormResidue,LevelOneResidue,PeriodicVanishing,SlashInvariantResidueSum}.lean`)
and the modular mouth is landed `sorry`-free modulo Abel's theorem at `X_H` in two directions
(`ModularCurve/Period/AbelJacobiMap.lean`, W0 of [WORKORDER-AJ2](WORKORDER-AJ2-criterion-b-side.md)). That
does not make the A–J interface rows ported: §8 now carries the measurement, and
[PLAN-AJ-consumers](../aj/PLAN-consumers.md) is the plan for them.

Companions: [../PORTING-DeligneSerre.md](../PORTING-DeligneSerre.md) §2/§7 (the frontier and the gates),
[TOPIC-scoping-a-ds-set.md](TOPIC-scoping-a-ds-set.md) (how a set is cut once a gap is opened),
[TOPIC-abel-jacobi-port-structure.md](../TOPIC-abel-jacobi-port-structure.md) (the settled A–J view),
[PLAN-AJ-consumers.md](../aj/PLAN-consumers.md) (the consumers of A–J and the state of that dependency).

Every figure is the pin's (`anthropics/fermats-last-theorem@aa2d8b3`) read through `tools/deps` on the
port's `mathlib v4.34.0` tree. §5 lists what the instruments do **not** see.

## 0. What is settled, and what it changed here

* **The prunable subject is the D–S switch, and the 58-row demand is the reading that applies it.**
  Everything in this note is the `--ds` reading: 58 nodes / 32,895, with `avoided R` = 140 / 74,620. The
  plain reading is 144 / 70,608, and its `avoided R` reads 0 only because no prune is applied. The prune
  remains justified where this note always justified it — one step, whose replacing supply is ported — but
  it cuts the Abel–Jacobi premises of the rows the pruned demand **keeps**. Those premises are not missed
  mathematics: the Abel–Jacobi engines are delivered on both sides, and what the cut hides is **thin rows
  to write over them**. §8 names them.
* **The route question is settled**, and not as a contest between two developments: the arithmetic clauses
  have algebraic proofs from `Pic⁰` as an abelian variety, the analytic package is needed for the
  presentation statements and for the criterion, and both are now in the tree.
* **Consequence for this note.** The remainder is no longer "every row is held by one of two decisions". One
  decision remains (`XMult`); the other half of the demand is ordinary unproved work.

## 1. The demand, and which gates remain

The demand was measured as **58 rows / 32,895 lines** of pin silo:

| namespace | rows | silo |
|---|---:|---:|
| `ModularCurve` | 43 | 27,674 |
| `AlgebraicCurve` | 6 | 1,596 |
| `WeierstrassCurve` | 2 | 1,035 |
| `DeligneSerre` | 3 | 1,017 |
| `CuspForm` | 2 | 855 |
| `TateCurve` | 2 | 718 |

**2026-12-08 — SET-DS1 landed the last five ungated rows** (656, 767, 441, 182, 254;
[SET-DS1](SET-DS1.md) §9): the demand now reads **46 rows / 29,045** and `AlgebraicCurve` has no row
left in it. The current table is read by §9's first command:

| namespace | rows | silo |
|---|---:|---:|
| `ModularCurve` | 37 | 25,420 |
| `WeierstrassCurve` | 2 | 1,035 |
| `DeligneSerre` | 3 | 1,017 |
| `CuspForm` | 2 | 855 |
| `TateCurve` | 2 | 718 |

The split below is the 2026-12-07 measurement and is kept as the record of how the shelf was cut; with
the five rows landed the ungated half is **17 rows / 8,058**, and one row left the ready shelf into the
tree by way of it:
`ModularCurve.exists_diamondFrobeniusSimilitudePairing_rationalTateModule_jH` (926) is now the whole
ready shelf, made ready by `Pic0.exists_antisymmWeilPairing`.

31 of those rows (13,818) cited the prunable subject and 36 (22,537) cite the `TateCurve`/`XMult` column; 9
rows (3,460) cite both, so the two gates covered the whole demand. With the first gate gone:

| | rows | silo |
|---|---:|---:|
| no longer gated (the prune's half) | **22** | **10,358** |
| still gated by `XMult` | **36** | **22,537** |

"Ungated" is a statement about premises, not about proofs: these are the port's next sets. A single row's
current frontier is one command — `python3 frontier.py --target <row>` — and it is the figure to quote for
work planning; `ModularCurve.moduleFinite_padicInt_tateModule_jOne`, for instance, reads 30 needed nodes /
11,141 lines rather than the 283 of its own silo, because its premises are rows of the same demand.

## 2. The shape: 8 roots, 23 levels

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
   before its own premises are in the tree, so an order that spans levels is a *chain*, and its agent must be
   given the whole chain, not the top of it.
3. **The mass is not at the bottom.** The 8 roots are 2,688 silo — 8 % of the remainder; the ladder above
   them is 92 %. Opening a root buys the root.

All 8 roots, with their gate as it now reads:

| silo | root | gate |
|---:|---|---|
| 817 | `ModularCurve.exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf` | open |
| 327 | `ModularCurve.moduleFinite_and_free_padicInt_tateModule_jH` | `XMult` |
| 322 | `AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero` | open |
| 283 | `ModularCurve.moduleFinite_padicInt_tateModule_jOne` | `XMult` |
| 126 | `AlgebraicCurve.Place.exists_natCast_dvd_ord_sub_single_sub_single_complex` | open |
| 95 | `AlgebraicCurve.Pic0.finite_torsion_of_isAlgClosed_of_charZero` | open |
| 471 | `TateCurve.point_mul_eq_add_of_norm_le_one` | `XMult` |
| 247 | `TateCurve.point_mul_eq_add_of_norm_eq_one` | `XMult` |

Six roots were prune-gated; four of them are now open work. The two `TateCurve` roots are leaves whose
premises the citation graph cannot see (§5.7), which is why `XMult` is a *column* and not a row.

## 3. The head, and the one premise it still lacks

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

The 727-line row is where the automorphic spine, the ord-census ladder, the Tate-module rows and the (now
ported) analytic subject converge; below it the chain runs through the genus/ord-census ladder and ends at
the `TateCurve` roots:

```
727 → 121 → 308 → 267 → 689 → 789 → 1004 → 512 → 642 → 812 → 445 → 590
    → 1091(qTwist) → 919 → 471
```

(`1091(qTwist)` is `ModularCurve.exists_point_tateBase_qTwist_eq_add_of_isPrimitiveRoot`.) With the analytic
subject ported, the prune side of the old two-wall picture is gone: the single remaining gate on the top of
the ladder is the `TateCurve` column.

## 4. The one open decision: the `XMult` column

`TateCurve.point_mul_eq_add_of_norm_le_one` (471) and `…_of_norm_eq_one` (247) read on the graph as
**leaves with zero premises**, and two `ModularCurve` Tate-slot rows (704 and 919 silo) cite them. Their
proofs consume a closed theory body the port has never homed: 269 absent declarations over 11 pin modules
(6,031 lines) behind the four rows, and behind *that* 17 theorem nodes / 22,049 lines which the citation
graph cannot see at all (§5.7), because every path runs through a `Definitions/` import.

So the four rows are 2,341 silo of statement over ≈6,000 lines of definition and a 22,000-line body: a
**column**, not a row. Deferring them is a decision with a name (`XMult`), and it holds 36 rows / 22,537.

### 4.1 The study that has to come first

The column's price is a closure figure, not a statement-level one, so the first question is what the two
`point_mul_eq_add_of_norm_*` statements actually consume. Read the 11 pin modules behind them and separate
the *arithmetic* content (the multiplication-by-`n` / norm-one point arithmetic that the two rows use) from
the *general theory* (the 269 declarations and the 17-node / 22,049-line body, §5.7), which may be
hypothesised, deferred, or carried conditionally: the pattern now used on the A–J side — the mouth as a
structure, the arithmetic proved off it — is the model. The question is "column or core", and it is a
form-versus-substance question: the closure graph prices the pin's packaging, and the packaging is what a
port may change.

**2026-12-25 — Route-2 bypass in progress.** The call-site audit in
[TOPIC-direct-926-to-291](TOPIC-direct-926-to-291.md) §15 found that the two `point_mul_eq_add_of_norm_*`
leaves are consumed only by the two `toricPoint_add_*` rows, at constant/single-monomial inputs, so the
general valued-field `XMult` stack is not needed. Five Route-2 modules are now in the port
(`ModularCurve/{TateXBridge,TateXAdd,TateXComplex,TateXAnalytic}.lean`,
`TateCurve/AdditionAlgebra.lean`): the x-bridges, the algebraic core, the analytic `a₄`/`a₆` q-expansions,
the complex x-only identities, and the analytic x-only identities in Tate coordinates. They build green with
no `sorry`; the handoff/next steps (formal `SymAddHyps`/`DiffHyp`, specialized `toricPoint_add_*` rows, the
downstream `exists_point_*` rows) are in the direct-route note §16 and `lean/tmp/wp1-route2/REPORT.md`.

## 5. What the instruments cannot see

1. **Leaves.** `--ready` drops graph leaves. Pair it with `--include-leaves`; the two `TateCurve` roots are
   leaves, and a plain read hides them — which is exactly the column of §4.
2. **The `Definitions` closure is module-granular and over-counts — in both directions.** Every absent
   declaration of every `Def_*` module a proof imports is charged to the row, and the dangerous error is the
   opposite one: a module can read as ported on its other names while a section it should carry is an empty
   stub. Read the def gate one import deeper than the closure, and by statement.
3. **`private` twins read as ported.** A pin node whose last name the port holds privately reads as ported.
   Correction: `--unport NAME`; the fix is a *promotion* at the pin's signature, not a port.
4. **Namespace twins read as ported, and a bare-`Prop` statement makes it worse.** A `CuspForm` twin is
   strictly narrower than the pin's `ModularForm` column, so the pin's `ModularForm` parallel (the six-node
   twin column of §6) is invisible to every read; and a declaration whose signature is just `: Prop` matches
   every other `def … : Prop`, so a twin scan credits it to an unrelated subject. Read a twin hit on a
   degenerate statement as "no information".
5. **Declaration *kind* is part of a statement.** `check_port`'s kind table equates `def`/`theorem`/`lemma`/
   `abbrev` but not `instance`; a pin `instance` transcribed as a theorem loses the wire match.
6. **A scaffold reads as ported.** A module holding a row's statement with a `sorry` body satisfies the name
   tier, so a read taken while a wave is scaffolding is too optimistic by exactly that wave's rows.
   `--unport` each of them. The same caveat covers the reserve: its rows are statements with `sorry` bodies.
7. **The graph is definition-blind.** A theorem reached only through a `Definitions/` import has no citation
   edge from the target, so it is neither demanded nor avoided. The 17-node / 22,049-line body behind
   `XMult` (§4) is the measured case.

## 6. The definition layer still owed

Outside `XMult` and `Compat`, the def gate still reads:

| module | absent | gate of |
|---|---:|---|
| `Def_AlgebraicCurve_JacobianH1Autoduality` | 37 | G12's Weil pairing (656) |
| `Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial` | 23 | the same row |
| `Def_FreyPackage_GaloisRep` | 3 | G5's `frobeniusQuadratic_tateModule_jOne` |
| the residue of modules at ≤ 9 | small | distributed |

plus the columns the silo does not price: `XMult`'s 269 declarations (§4), the `ModularForm` twin column's
six nodes / 3,778 lines, and G10's `Def_Compat_Mathlib430` (23 declarations of vendored mathlib-4.30 API,
which is drift work rather than port work).

## 7. Carried, unresolved

Each is recorded with its price and trigger in [../../CARRY-FORWARD.md](../../CARRY-FORWARD.md); they are
listed because each one makes a figure above an under-statement until it is closed.

1. **The `XMult` decision** (§4). Holds 36 rows / 22,537, gated on the "column or core" study of §4.1.
2. **The `ModularForm` twin column** (six nodes / 3,778): six theorem nodes the port holds only as narrower
   `CuspForm` twins. Mechanical transcription, invisible to every read; the G8 rows are small once it lands.
3. **`Def_NumberField_RayCharacterData`'s tail**: `isParity_one_empty`, `isPrimitiveMod_top` (≈6 lines each,
   immediate from the definitions). No open row uses them.
4. **`Def_ModularCurve_X1HeckeOperator` (4) and `Def_FreyPackage_GaloisRep` (3)**: no port home yet; the `X1`
   one has no wired module at all, and the `FreyPackage` one needs a home under `WeierstrassCurve/`.
5. **`RamificationInertia` drift**: thirteen modules still spell `Ideal.inertiaDeg'` and friends; v4.34's
   `inertiaDeg` is a re-orientation, not a rename, and `Ideal.card_primesOverFinset_le_finrank` has no
   replacement declaration (its route is `Ideal.sum_ramification_inertia_eq_finrank` with the
   `Fintype (p.primesOver S)` instance). One pass, one order; `FrobeniusDensity/DegOneSumAsymptotic.lean` is
   the module in the D–S cone carrying eight of those warnings.
6. **Two stale artefacts**: `RayClass/NarrowRayClassGroup.lean`'s header still claims the Ray symbol, which
   now lives in `RayClass/RaySymbol.lean`; and `FrobeniusDensity/DegOneSumAsymptotic.lean` is still in
   `old_check_stmts.py`'s `PORT_FILES` although it is now wired — that list's ordering is load-bearing, so
   the deletion is not free.

## 8. Where the port can now reach

With the analytic subject ported and `XMult` still deferred:

| | rows | silo |
|---|---:|---:|
| demand | 58 | 32,895 |
| unblocked by the port of the analytic subject | 22 | 10,358 |
| still held by `XMult` | 36 | 22,537 |

**2026-12-08.** SET-DS1 took the five rows that were the whole ready shelf of the unblocked half, so
the figures now read: demand **46 / 29,045**, unblocked **17 / 8,058**, `XMult`-held **36 / 22,537**
(unchanged — none of the five was gated by the column). The unblocked ready shelf was then the single
926-line `exists_diamondFrobeniusSimilitudePairing_rationalTateModule_jH`, which SET-DS1's Weil-pairing
row made ready; `817` remained withheld (the ℍ-engine block) and the two `TateCurve` rows remained the
leaves block.

**2026-12-08 — SET-DS2 landed that 926-line row** ([SET-DS2](SET-DS2.md)): the demand now reads
**44 rows / 27,302**, and the ready shelf is two rows,
`ModularCurve.diamond_mul_coordDet_eq_of_basis_rationalTateModule_jH` (420) and
`ModularCurve.exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf` (302);
the leaves block is still the two `TateCurve` rows.

**2026-12-08 — direct route decision.** With 926 landed,
[TOPIC-direct-926-to-291](TOPIC-direct-926-to-291.md) scopes bypassing the `XMult` column by
proving 727 directly from 926 and closing 319 → 455 → 271 → 291 over the assets already in the
tree. It records the asset map, the 319/536 fork (the pin's 536 cites the ready row 302 and the
unported row 875), and the five work packages.

**2026-12-25 — direct-route checkpoint.** The direct-route note has landed 926 and the 302/653
period-lattice rows, the WP2 base-change half (`Hecke/WeightTwoEigenpacket.lean`, conditional
only on `hℂ`), the WP3 pairing intermediate (`X1/JOneSimilitudePairing.lean`), and WP1 closure
waves 1–5. WP1 wave 6 is partially landed: `FibrePrelude.lean`, `OrbitMap.lean` (pin 512), and
`DoubleCosetOrdPos.lean` (pin 1305) are green; the third wave-6 row
`card_fibres_jqModC_qExpFunctionFieldC_gammaH_le_natCard_doubleCoset` (798) is not started.
WP4 is a mechanical `875 → 536 → 319` port (no 319/536 faithfulness fork, §28 of the direct
note); WP3 still waits on the two WP1 headlines (`rep_tateModule_jOne_eq_self_of_mem_inertiaSubgroupIn`,
`frobeniusQuadratic_tateModule_jOne`).

The unblocked half is ordinary sets now: the 817 branch and its Tate-module and Hecke-algebra companions, the
criterion rows, and the finite-torsion and `Pic⁰`-divisibility rows. What it does not reach is the head: the
727-line assembly row, the residual chain `455 → 271 → 291` and the head itself all sit in the `XMult`-held
overlap, and the genus/ord-census ladder is a premise of the assembly row.

So the remaining work is one decision and two shelves:

1. **The unblocked shelf** — was 22 rows / 10,358, of which SET-DS1 took five and SET-DS2 took the
   ready row (926), now 44 / 27,302 with two ready rows (420, 302), cut as sets in the usual way.
   **Six rows of this demand
   cite Abel–Jacobi, and their proofs are assemblies over delivered material**, not missing mathematics:
   `817`, `327`, `283`, `322`, `126`, `95`. The engines on both sides are in the tree
   (`ModularCurve/Period/*` and `AlgebraicCurve/AbelJacobi/*` + `Pic0/*`), the sides are independent by
   design (there is no bridge between them and none is wanted), and the rows between each consumer and
   the tree are thin — three of them have *every* premise ported. [PLAN-consumers-clearance](PLAN-consumers-clearance.md)
   is the per-consumer write order; [../aj/PLAN-consumers.md](../aj/PLAN-consumers.md) prices the
   interface rows from nine entry doors. An earlier revision of this section said those interface rows
   "are proved", and a later one called them "obligations": both were wrong in the same way — they are
   rows to write.
2. **The `XMult` study** (§4.1) — before any port of the column.
3. **The definition layer** (§6) — small, distributed, and on the path of G12's pairing row and G5.

## 9. Reproducing this note

The instruments are under `tools/deps/`; nothing here needs a Lean build. Run the shell from `tools/deps`,
the Python from the repo root.

**0. The one-line checks.** The analytic subject is gone as an obstruction, and a row's frontier is a single
call:

```bash
cd tools/deps
python3 frontier.py --target AlgebraicCurve.exists_loops_pathIntegral_reciprocity   # avoided R: 0 / 0
python3 frontier.py --target ModularCurve.moduleFinite_padicInt_tateModule_jOne     # 30 nodes / 11,141
```

**1. The demand, namespaces, levels, roots, and the `XMult` wall.** From the repo root:

```python
"""Every figure of §1, §2 and §8.  From the repo root."""
import json, sys, functools, collections, subprocess
sys.path.insert(0, 'tools/deps')
import frontier

fr = frontier.Frontier(); pay = fr.pay
n = lambda S: f'{len(S):3d} nodes / {pay.total_lines(S):7d} lines'

# The demand is the `--ds` read's needed list.  `build/needed_after_af131.json` is the
# 2026-11-30 snapshot the figures of §1/§2 were first measured on; regenerate instead:
raw = subprocess.run(['python3', 'frontier.py', '--ds', '--list', '--json', '--top', '0'],
                     cwd='tools/deps', capture_output=True, text=True).stdout
dem = [pay.pid(q) for q in json.loads(raw)['needed']['names']]
Ds = set(dem)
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
X = {i for i in dem if i in WALL or below(i) & WALL}
print('held by XMult        ', n(X)); print('unblocked            ', n([i for i in dem if i not in X]))
```

Its check: demand 58 / 32,895; the namespace table of §1; 8 roots and the level buckets of §2; `XMult` at
36 / 22,537 and the unblocked 22 / 10,358. §1's first split (31 / 13,818 and 9 / 3,460) is the historical
measurement and is not recomputed: the prune is empty now.

**2. A row's definition gate** is *not* its `Definitions` closure (§5.2): read it as the identifiers the pin's
`S_` file uses that are declared in the pin's `Definitions/Def_*.lean` and have no port declaration — with the
two caveats of §5.2 (a `private` port declaration counts as absent here but reads as ported to `frontier.py`;
a pin declaration whose signature is a bare `: Prop` collides with every other `def … : Prop`).

**Not in this recipe**: the net line count of a branch (`port_advise` per set), the module home for a row
(the import-direction rule of [TOPIC-scoping-a-ds-set.md](TOPIC-scoping-a-ds-set.md) §4 decides it per order),
and the cut itself.

**2026-12-27 — Wave 6 completed.** The third Wave 6 row
`ModularCurve.card_fibres_jqModC_qExpFunctionFieldC_gammaH_le_natCard_doubleCoset` (pin `S_`
798) landed in `FLTForHuman/ModularCurve/QExpNaturality/FibreCount.lean` (723 lines, 70
declarations, 63 public): `check_port --force` 63 ok / 0 mismatch / 0 missing, `scaffold_audit`
complete (72 wire rows), clean `#print axioms`, `dedup` 0 clusters, `move_dead` 0, and the locked
target build exit 0 with no module warnings; logs under `lean/tmp/wave6/`. The remaining WP1 map
is Wave 7 (`ord_census...char_two/three`, `exists_isGalois_ord_dvd_{twelve,six}`, the wild index
bound `two_mul_index...of_lt_five`, the four genus-equality rows, the two Hecke reduction rows)
and the two WP1 headlines; see §30–§31 of the direct-route note.

**2026-12-27 — Wave 7 and WP1 headlines landed.** The full WP1 closure map is now in the tree
(§32 of the direct-route note): `QExpNaturality/{CensusCharTwo,CensusCharThree,
IsGaloisOrdCharTwo,IsGaloisOrdCharThree,WildIndexBound,GenusBoundHard,GenusEquality}.lean`,
`Reduction/{HeckeReductionPrelude,Gamma1ReductionPrelude,HeckeReduction,QExpTorsionInjective,
EichlerShimuraCongruence}.lean`. The twelve new modules total 6,713 lines; `check_port --force`
is 448 ok / 0 mismatch / 0 missing / 0 own / 0 kw, `scaffold_audit` is complete for each, all
`#print axioms` are `[propext, Classical.choice, Quot.sound]` only, `dedup` and `move_dead`
report 0 for each, and every locked target build is exit 0 with no new-module warnings (final
top-of-chain rebuild log `lean/tmp/wave7/final-top-build.log`). The landings include the two WP1
headlines `ModularCurve.rep_tateModule_jOne_eq_self_of_mem_inertiaSubgroupIn` and
`ModularCurve.frobeniusQuadratic_tateModule_jOne`, plus the unlisted prerequisite
`eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero`. WP2 still waits on the `hℂ`
input, WP3 on WP2 plus the two WP1 headlines, and WP4 on the mechanical `875 → 536 → 319` chain;
the `TateCurve` leaves and `XMult` column remain out of scope.

**2026-12-27 — WP4 independent rows landed (875, 536).**
`FLTForHuman/ModularCurve/X1/RationalHeckeFaithfulness.lean` (887 lines, 8 checked
public declarations, `check_port --force` 8 ok / 0 mismatch / 0 missing / 0 own / 0 kw)
lands `ModularCurve.linearIndependent_rationalHeckeRepOne_of_linearIndependent`
(pin 875), and `FLTForHuman/ModularForms/RationalHeckeCharacter.lean` (571 lines,
`check_port` 2 ok / 0 mismatch / 0 missing) lands
`CuspForm.IsEigenformWith.exists_ringHom_rationalHeckeAlgebraOne_mul_eq` (pin 536)
over it. Both modules have complete `scaffold_audit`, clean `#print axioms`
(`[propext, Classical.choice, Quot.sound]`), no `sorry`/`axiom`/`native_decide`/
`maxHeartbeats`, `dedup` 0 clusters and `move_dead` 0 dead declarations, and exit-0
locked target builds with no new-module warnings; logs are under `lean/tmp/wave8/`.
The direct-route note §33 has the measured details and the remaining map: WP4's
`319 → 455 → 271` and WP5's `291` still wait on WP3's 727, which waits on WP2's
unconditional `finrank_eigenspacePeriod_eq_two` (its four `hℂ` inputs are still
missing); the `TateCurve` leaves and `XMult` column remain out of scope.

**2026-12-27 — WP2 partial landing (complexification and conditional dimension).**
`FLTForHuman/Hecke/WeightTwoPeriodComplexification.lean` (653 lines) lands the
Hecke/diamond-equivariant complexification
`ℂ ⊗[ℤ] Λ_per(N) ≃ₗ[ℂ] Dual ℂ (S₂(Γ_H(N, ⊥)) × S₂(Γ_H(N, ⊥)))`, and
`FLTForHuman/Hecke/WeightTwoEigenpacketDimension.lean` (1229 lines) lands
`mem_eigenspaceOf_iff`, the transfer through the complexification and the
conditional theorem `finrank_eigenspacePeriod_eq_two_of_S2` (S₂ good eigenspace
dimension 1 for `χ`, matching `m` on generators ⇒ period-lattice eigenspace
dimension 2). Both modules are green with `check_port` 0 mismatch / 0 missing
(tier 3, no `spec-pin`), clean 37-declaration `#print axioms`
(`[propext, Classical.choice, Quot.sound]`), no forbidden constructs, `dedup` 0
clusters and `move_dead` 0; locked target builds exit 0 with no new-module
warnings (logs `lean/tmp/wave9/`). The unconditional WP2 theorem still needs
minimal-level extraction/`Λ₀` (including diamonds) and the minimal-level SMO
count `dim_ℂ S₂(Γ₁(N))[m] = 1` from the `ℓ ∤ M` eigenvalues; the direct note §34
records the landing and the remaining map. WP3's 727 and WP4/WP5 remain open;
the `TateCurve` leaves and `XMult` column remain out of scope.

**2026-12-27 — WP2/WP3 dictionary partial landing.**
Additive pairing export in `FLTForHuman/ModularCurve/X1/JOneSimilitudePairing.lean`
(`pairingJOne_heckeGenOne_selfAdjoint`, `pairingJOne_diamondGen_selfAdjoint`,
`pairingJOne_frobenius_similitude`; `check_port --force` 0 mismatch / 0 missing / 8 own,
3 new `own:` rows in `spec/decl_markers.tsv`; target build exit 0). New green modules:
`FLTForHuman/ModularCurve/X1/JOnePeriodDictionary.lean` (571 lines) lands the rational
period-lattice equivalence `periodTateEquiv` and generator intertwining
`periodTateEquiv_rationalHeckeOne`/`periodTateEquiv_diamondGen`;
`FLTForHuman/Hecke/WeightTwoGoodCharacter.lean` (345 lines) lands the rational good
character `goodCharOfΛ` from a constant-compatible `Λ` and its generator values;
`FLTForHuman/Hecke/WeightTwoComplexify.lean` (318 lines, partial) lands the injective
`ℚ`-algebra map `s2ImageAlg` and its generator values. All three are tier 3,
`check_port` 0/0, `dedup` 0 clusters, `move_dead` 0 dead, warning-free locked target
builds, and clean `#print axioms`. Logs are under `lean/tmp/wave10/`. Remaining:
the complexification-isomorphism kernel step (draft hit the heartbeat cap in
`lean/tmp/wave10/WeightTwoComplexify.draft.lean`), WP2 minimal-level extraction and
`dim_ℂ S₂[m₀] = 1`, then WP3 `V_O/L_O ∩ W₀`, pairing nondegeneracy, Frobenius
quadratic/determinant and `GaloisRepAdic` continuity. Row 727 is not yet landed.

**2026-12-27 — WP2/WP3 mechanical chain row 390 landed.**
`FLTForHuman/ModularCurve/Period/ParabolicHomsDual.lean` (new, 425 lines) lands
`ModularCurve.exists_heckeEquivariant_parabolicHoms_to_dual_tateModule_jH` (pin row 390)
at the pin statement with private helper blocks; `check_port --force` 1 ok / 0 mismatch /
0 missing / 0 own, `scaffold_audit` complete, clean `#print axioms`, zero-warning locked
target build, `dedup` 0 clusters and `move_dead` 0 dead. Logs under `lean/tmp/wave11/`.
Remaining mechanical chain: 420, 816, 773, 727.

**2026-12-27 — WP2/WP3 mechanical chain row 420 landed.**
`FLTForHuman/ModularCurve/TateModule/DiamondMulCoordDet.lean` (new, 442 lines) lands
`ModularCurve.diamond_mul_coordDet_eq_of_basis_rationalTateModule_jH` (pin row 420) at the
pin statement with private helper blocks; `check_port --force` 1 ok / 0 mismatch / 0
missing / 0 own, `scaffold_audit` complete, clean `#print axioms`, zero-warning locked
target build, `dedup` 0 clusters; `move_dead` reports 2 retained pin helpers
(`bc_apply`, `lam_neg`) kept for whole-node transcription. Logs under `lean/tmp/wave11/`.
Remaining mechanical chain: 816, 773, 727.

**2026-12-27 — WP2/WP3 mechanical chain row 816 landed.**
`FLTForHuman/ModularCurve/TateModule/NonemptyBasisFinTwo.lean` (new, 847 lines) lands
`ModularCurve.nonempty_basis_fin_two_rationalTateModule_jH` (pin row 816) at the pin
statement with private helper blocks, no `maxHeartbeats` or attribute preludes;
`check_port --force` 1 ok / 0 mismatch / 0 missing / 0 own, `scaffold_audit` complete,
clean `#print axioms`, zero-warning locked target build, `dedup` 0 clusters; `move_dead`
reports 5 retained pin helpers (33 lines). Logs under `lean/tmp/wave11/`. Remaining
mechanical chain: 773, 727.

**2026-12-27 — WP2/WP3 mechanical chain row 773 landed.**
`FLTForHuman/ModularCurve/X1/RationalRankTwoNebentypus.lean` (new, 801 lines) lands
`ModularCurve.rationalRankTwoNebentypus_family` (pin row 773) at the pin statement with
private helper blocks; one scoped `linter.unusedVariables false` for the pin wrapper's
dead `hM` binder (same measured reason as `WeightTwoCohomology`). `check_port --force`
1 ok / 0 mismatch / 0 missing / 0 own, `scaffold_audit` complete, clean `#print axioms`,
zero-warning locked target build, `dedup` 0 clusters; `move_dead` reports 2 retained pin
helpers (4 lines). Logs under `lean/tmp/wave11/`. Remaining mechanical chain: 727.

**2026-12-27 — WP2/WP3 mechanical chain row 727 landed.**
`FLTForHuman/ModularCurve/X1/GaloisRepAdicCharpoly.lean` (new, 768 lines) lands
`ModularCurve.exists_galoisRepAdic_charpoly_frobenius_of_heckeDiamondChar` (pin row 727)
at the pin statement with private helper blocks; `check_port --force` 1 ok / 0 mismatch
/ 0 missing / 0 own, `scaffold_audit` complete (61 pin public declarations, 1 import
closure), clean `#print axioms`, zero-warning locked target build, `dedup` 0 clusters and
`move_dead` 0 dead. Logs under `lean/tmp/wave11/` (build-727, check-727, scaffold-727,
axioms-727). The stale `spec-pin:` wires on the deferred shortcut modules
`Hecke/WeightTwoEigenpacket.lean` and `ModularCurve/X1/JOneSimilitudePairing.lean` were
removed together with their 21 orphan `own:` rows in `spec/decl_markers.tsv`; both
shortcut modules remain and target-build green (tier 3). `frontier` now reports the 727
target ported (`needed 0`) and `--unport` on the five names reports the five rows
390/420/816/773/727 (3,126 lines). Cross-module `dedup --tier name,shape --cross` over
the five new modules reports only the three pin-shared private prelude helpers
(`heckeT_apply_eq_sum`, `trace_conjUpperMat`, `trace_sq_conj_pow`, 44 lines), kept in
both 390 and 816 as in the pin's two `S_` files; each module's `--within` dedup is 0.

**2026-12-27 — final ladder row 319 landed.**
`FLTForHuman/ModularForms/AdicGaloisRep.lean` (new, 326 lines) lands
`CuspForm.IsEigenformWith.exists_galoisRepAdic_charpoly_frobenius_eq_and_isUnramifiedAt`
(pin row 319), assembled over row 536 and row 727 with the `E1G1` helper block private
and `solution` folded into the headline. Gates: `check_port --force` 1 ok / 0 mismatch /
0 missing / 0 own, `scaffold_audit` complete, clean `#print axioms`, zero-warning locked
target build, `dedup --within` 1 cluster (the pin's own `main ↔ headline` statement
pair, kept), `move_dead` 0 dead. Logs under `lean/tmp/wave13/`. Remaining ladder:
455 → 271 → 291.

**2026-12-27 — alternate WP2 complexification and minimal-level eigenpacket landed.**
`FLTForHuman/Hecke/WeightTwoComplexify.lean` (modified additive) now lands
`extendCharToGoodS2` and `extendCharToGoodS2_pullCharacter`, using the domain
`ℂ ⊗[ℚ] goodHeckeSubalgebra` and `IsBaseChange.end` (no heartbeat bump; green under the
default 200,000-beat cap). `FLTForHuman/Hecke/WeightTwoMinimalLevel.lean` (new) lands the
WP2 minimal-level extraction: `exists_eigenvector_of_char`, `charOfEigenvector`,
`finrank_eigenspace_eq_card_matching`, `finrank_eigenspace_eq_one_at_primitiveLevel`,
`finrank_eigenspacePeriod_eq_two_of_primitiveForm`,
`exists_primitiveForm_matching_char`, `exists_primitiveForm_matching_rationalChar` and
`exists_primitiveForm_matching_fieldChar`. Both modules pass tier-3 `check_port` 0/0,
`dedup --within` 0, `move_dead` 0, clean `#print axioms`, and zero-warning locked target
builds; logs under `lean/tmp/wave12/`. Alternate WP3 (rank-two nondegeneracy, `V_O`
lattice, Frobenius determinant/adic continuity) remains open; no mechanical-port module
was edited.

**2026-12-27 — final ladder row 455 landed.**
`FLTForHuman/DeligneSerre/ResidualWeightTwo.lean` (new, 697 lines) lands
`DeligneSerre.exists_residual_galoisRep_charpoly_frobenius_eq_of_weightTwo_hecke_eigen`
(pin row 455). Because `ModularForms/PrimitiveFormExistence.lean` imports the legacy
`ModularForms/NewformDecomposition.lean`, which collides with the landed 319 chain's
`Hecke/WeightTwoNewformDecomposition.lean`, the module carries a private weight-two
primitive-form-existence helper over the new weight-two decomposition instead of
importing the legacy module. Gates: `check_port --force` 1 ok / 0 mismatch / 0 missing /
0 own, `scaffold_audit` complete, clean `#print axioms`, zero-warning locked target
build, `dedup` 0 clusters, `move_dead` 1 retained pin helper (23 lines). Logs under
`lean/tmp/wave13/`. Remaining ladder: 271 → 291.

**2026-12-27 — final ladder row 271 landed.**
`FLTForHuman/DeligneSerre/ResidualWeightOne.lean` (new, 270 lines) lands
`DeligneSerre.exists_residual_galoisRep_charpoly_frobenius_eq_of_weightOne_hecke_eigen`
(pin row 271) over `DeligneSerre/Lifting.lean`, `AtkinLehnerLowering`, and row 455, with
the depletion helpers private and `solution` folded into the headline. Gates:
`check_port --force` 1 ok / 0 mismatch / 0 missing / 0 own, `scaffold_audit` complete,
clean `#print axioms`, zero-warning locked target build, `dedup` 0 clusters, `move_dead`
0 dead. Logs under `lean/tmp/wave13/`. Remaining ladder: 291.

**2026-12-27 — final ladder row 291 landed; direct route complete.**
`FLTForHuman/DeligneSerre/WeightOneGaloisRep.lean` (new, 244 lines) lands
`DeligneSerre.exists_galoisRep_of_weightOne_qCoeff_hecke_eigen` (pin row 291) over the
landed density/growth/coefficient-ring/range/assembly/irreducibility rows,
`slash_eq_dirichlet_smul_of_qCoeff_hecke_eigen`, the shared
`GaloisRep.finite_range_of_factorsThroughFiniteLevel`, and row 271, with the
`DeligneSerre41` helper block private and `solution` folded into the headline. The
prerequisite `DeligneSerre/QCoeffDensity.lean` received one missing mathlib import
(`Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings`); its `check_port --force`
(6 ok / 0/0/0) and `scaffold_audit` are complete and its target build is green. Row 291
passes `check_port --force` 1 ok / 0 mismatch / 0 missing / 0 own, `scaffold_audit`
complete, clean `#print axioms`, zero-warning locked target build, `dedup` 0 clusters,
`move_dead` 0 dead. Logs under `lean/tmp/wave13/`. All four rows 319 → 455 → 271 → 291
are landed; the direct route is complete and no deferred alternate WP2/WP3 or mechanical
727 chain module was edited.

**2026-12-27 — alternate WP3 assembly skeleton and field-transport interface landed.**
`FLTForHuman/ModularCurve/X1/AlternateRankTwoAssembly.lean` (new) lands reusable
alternate-WP3 lattice/Galois/continuity/pairing/charpoly lemmas
(`periodLattice_finite/free/finrank`, `restrictGaloisO`, `periodLattice_isAdicContinuous`,
`det_eq_of_alternating_similitude`, `algebraMap_det_eq_det_of_lattice`,
`lattice_quadratic_of_K`, `charpoly_eq_of_lattice_data`).
`FLTForHuman/Hecke/WeightTwoNumberField.lean` (new) lands `rangeField`,
`rangeChar`, finiteness/algebraicity and `exists_algHom_rangeField_complex`.
`FLTForHuman/Hecke/WeightTwoFieldCharacter.lean` (new) lands
`exists_KCharacter_of_subrange`, descending a complex minimal-level character through
an abstract number field with embeddings `E ↪ ℂ` and `E → K` and base-changing the
period-lattice eigenspace dimension to `K`. All three pass locked target builds exit 0
warning-free, tier-3 `check_port` 0/0, `dedup` 0, `move_dead` 0 and clean `#print
axioms`; logs under `lean/tmp/wave12/`. Remaining alternate-WP3 blocker: the leaked
high-priority private `ModularCurve.algebra_canon` `Algebra ℚ ↥A` instance on
`IntermediateField` clashes with `SubfieldClass.instSMulRat` in `IsScalarTower`, so
instantiating the abstract field transport from `rangeField m` still needs a packaged
range-field carrier (or bypassing the instance diamond), the `hsub` diamond/unit-lift
extraction, and the level-`M₀` `W₀ ⊂ K ⊗ V_p(J₁ M₀)` / `AlternateRankTwoAssembly`
instantiation. No mechanical 727 module or `spec-pin` wire was touched.

**2026-12-27 — alternate WP2/WP3 instance fix, minimal-level extraction and Tate eigenspace landed.**
The five `Modular/...` `algebra_canon`/`semiring_canon` instances were made
`private local instance` (no global leak; linter suppressions removed and the
six `haveI` in `CellPairing` rewritten), and the five modules plus the
downstream set `GammaHDiagDictionary`, `GammaHNormalizer`, `QExpCorrespondence`,
`HeckeSpectral`, `PeriodLatticeStability`, `WeightTwoNormBounds` build green
under the locked target build. Three new tier-3 modules landed green with
`check_port --force` 0/0, `dedup --within` 0 clusters, `move_dead` 0 dead and
clean `#print axioms` (logs in `lean/tmp/wave14/`):
`Hecke/WeightTwoMinimalLevelExtraction.lean` (`exists_minimalLevel_KCharacter`,
range containment `hsub` with the `ZMod.unitsMap_surjective` diamond lift),
`Hecke/WeightTwoMinimalLevelPadic.lean`
(`exists_padicAlgebra_of_compatible`, `rationalDiamondOne_congr`,
`exists_minimalLevel_KCharacter_of_Λ`), and
`Hecke/WeightTwoMinimalLevelTate.lean` (`periodTateEquivK`, `eigenspaceW`,
`finrank_eigenspaceW`, `mem_eigenspaceW_iff`, `galoisRepK`,
`galois_stable_eigenspaceW` and the good-Hecke/Galois commutation lemmas).
`WeightTwoFieldCharacter.lean` additionally exposes
`exists_KCharacter_of_subrange_agree`. Remaining alternate-WP3 work: the
base-changed alternating pairing on `W₀` with nondegeneracy/self-adjointness/
Frobenius-similitude and determinant, the `V_O = W₀ ∩ L_O` lattice and adic
continuity, and the fresh-named alternate 727 theorem via
`AlternateRankTwoAssembly`; no mechanical/final-ladder module or `spec-pin` wire
was touched.

**2026-12-27 — alternate WP3 pairing base-change/self-adjointness toolkit landed.**
`FLTForHuman/ModularCurve/X1/TatePairingEigenspace.lean` (new tier-3 module,
math-role name) lands the good-Hecke reducedness/commutativity instances
(`isReduced_goodHeckeSubalgebra`, reducedness of `K ⊗[ℚ] E` for a finite field
extension `E`), the field eigenprojector (`exists_eigenProjector_field`) and
semisimple ideal idempotent (`exists_idempotent_ideal_of_isReduced`), generic
bilinear base-change lemmas (alternation, self-adjointness, nondegeneracy,
similitude), the base-changed `pairingJOne` at level `N`
(`pairingJOneK`, alternation, nondegeneracy, good Hecke/diamond
self-adjointness, `pairingJOne_baseChange_frobenius_similitude`), and the
`K`-algebra action `actionKAlgHom` with full good-Hecke self-adjointness
(`pairingJOne_baseChange_goodPsiAlg_selfAdjoint`,
`pairingJOne_baseChange_actionK_selfAdjoint`). Gates: locked target build exit
0 with no new-module warnings; `check_port --force` tier-3 0/0; `dedup
--within` 0 clusters; `move_dead --select dead` 0 dead; `#print axioms`
`[propext, Classical.choice, Quot.sound]`; logs under `lean/tmp/wave15/`.
Not landed: the eigenspace nondegeneracy proof and the alternate rank-two
assembly/headline. Scratch drafts `tmp/wave15/Alt2.lean` and `Alt2b.lean`
contain the abstract splitting lemma and the algebra construction for the
manager's idempotent-splitting shortcut; they currently hit deterministic
200,000-beat elaboration timeouts around `K ⊗[ℚ] m₀.range` / image-subalgebra
typeclass cost and need restructuring. No mechanical/final-ladder or `Reserve`
module or `spec-pin` wire was touched; the existing mechanical headline name
was left in place (no swap performed). Remaining items: finish the nondegeneracy
theorem, build the `O`-lattice `V_O = W₀ ∩ L_O`, adic continuity, charpoly/
determinant packaging, and the fresh-named alternate 727 theorem (with the
mechanical module still live until the manager performs the `Reserve/` swap).


**Landing update (eigenspace nondegeneracy).**  New tier-3 module
`lean/FLTForHuman/ModularCurve/X1/TateEigenspaceNondegenerate.lean` now proves
`ModularCurve.eigenspaceW_pairing_nondegenerate`: the base-changed pairing
`pairingJOneK N p K` on the minimal-level good-Hecke eigenspace
`ModularCurve.Hecke.eigenspaceW M N p hMN K m₀` is nondegenerate.  The proof
uses the manager's squarefree-minpoly/commuting-semisimple splitting route
(abstract `listKer`/`listRange` complement and orthogonality lemmas,
`minpoly_squarefree_of_isReduced`, semisimplicity of the good action, and
`eigenspaceW_eq_listKer`), avoiding the expensive `K ⊗[ℚ] m₀.range` image-field
construction that stalled `Alt2`/`Alt2b`.  Gates: locked target build exit 0,
no new-module warnings; `check_port --force` tier-3 0/0; `dedup --within` 0
clusters; `move_dead --select dead` 0 dead; `#print axioms`
`[propext, Classical.choice, Quot.sound]`; logs under `lean/tmp/wave15/`.
Still not landed: the alternate rank-two assembly/headline (the `O`-lattice,
adic continuity, quadratic relation, charpoly/determinant packaging, and the
fresh-named alternate 727 theorem).  No mechanical/final-ladder or `Reserve`
module or `spec-pin` wire was touched; the mechanical headline name remains in
place pending the manager's optional swap.

**2026-12-27 — alternate WP3 rank-two assembly and fresh-named 727 theorem landed.**
`FLTForHuman/ModularCurve/X1/MinimalLevelGaloisRep.lean` (new tier-3 module, 1057
lines) lands `ModularCurve.exists_galoisRepAdic_charpoly_frobenius_of_compatible`,
the alternate 727 theorem for every constant-compatible `Λ :
rationalHeckeAlgebraOne p (J₁ M) →+* K` (same statement shape as the mechanical
headline, including the `letI := heckeModuleOneBar M` target, under a fresh
name).  It extracts the minimal level `M₀ ∣ M` via
`exists_minimalLevel_KCharacter_of_Λ`, embeds the integral Tate module into
`K ⊗ V_p(J₁ M₀)` with full `K`-span, forms the Galois-stable `O`-lattice
`minimalLevelVO = periodLattice W₀ ι` with free rank 2 and adic continuity from
`JOne.exists_finiteDimensional_smul_eq_self_of_torsion`, uses
`eigenspaceW_pairing_nondegenerate` for nondegeneracy on `W₀`, transports the
quadratic/determinant data (`frobeniusQuadratic_tateModule_jOne`,
`pairingJOne_baseChange_frobenius_similitude`,
`det_eq_of_alternating_similitude`, `charpoly_eq_of_lattice_data`), and proves
the Frobenius charpoly `X² - d a X + d ℓ` and unramifiedness at every
`ℓ ∤ M p`.  Gates: locked target build exit 0 warning-free; tier-3
`check_port --force` 0/0; `dedup --within` 0 clusters; `move_dead --select dead`
0 dead; `#print axioms` on the headline `[propext, Classical.choice,
Quot.sound]`; logs under `lean/tmp/wave16/` (`build-minimal.log`,
`check-minimal.log`, `dedup-minimal.log`, `dead-minimal.log`,
`ax-minimal.log`).  No mechanical/final-ladder or `Reserve` module,
`AlternateRankTwoAssembly` name, or `spec-pin` wire was touched; the manager's
headline swap and mechanical retirement to `Reserve/` remain to be performed.

**2026-12-28 — alternate 727 live and mechanical chain retired.** The live
headline `ModularCurve.exists_galoisRepAdic_charpoly_frobenius_of_heckeDiamondChar`
is now in `FLTForHuman/ModularCurve/X1/MinimalLevelGaloisRep.lean` (pin-wired,
`check_port` 1 ok / 0 mismatch / 0 missing; alternate helpers privatized). The
mechanical row 727 and its 390/420/816/773 chain moved to
`Reserve/ModularCurve/...` and remain check_port green; `AdicGaloisRep` imports
the live alternate module and builds green. `AlternateRankTwoAssembly.lean` is
renamed `RankTwoEigenspaceAssembly.lean` with imports updated.

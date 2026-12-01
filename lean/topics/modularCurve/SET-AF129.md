# SET-AF129 — the `X_H` branch bottoms, and the G3–G6 dictionary

**Status: a plan, cut and scoped but not yet finished (2026-11-30).** The next set after the analytic
tail (G1, [../numberTheory/TOPIC-g1-analytic-tail.md](../numberTheory/TOPIC-g1-analytic-tail.md)). It takes
the **decision-free bottom of G6** (rows) and the **definition layer of G3/G4/G5** (no rows), because those
are the only two pieces of the D–S remainder that can be worked without the prune decision of the top-down
note's §5.

Everything below is measured with `tools/deps` on the pin (`aa2d8b3`) against the tree as it stands after
G1 and the RayL warning pass; the instrument and the exact commands — including the `--unport` list that
keeps a wave's own scaffolds out of the ported count — are
[../deligneSerre/TOPIC-remainder-top-down.md](../deligneSerre/TOPIC-remainder-top-down.md) §9.

## 0. The read: the remainder is a 23-level ladder

`frontier.py --ds --list --top 0` (with G1's two scaffolded-but-unproved rows `--unport`ed) gives 75 rows /
43,853 lines. Resolving each row's *pin premises* among those 75 and taking the longest-path level:

| level | rows | silo | what it is |
|---:|---:|---:|---|
| 0 | 13 | 6,516 | the 13 graph roots — **all premises ported** |
| 1 | 11 | 6,614 | |
| 2 | 10 | 6,085 | |
| 3 | 8 | 4,010 | |
| 4–8 | 15 | 9,729 | |
| 9–13 | 8 | 5,963 | |
| 14–19 | 5 | 2,312 | ends at the two `CuspForm` rows (G3) |
| 20–22 | 3 | 1,017 | the two `DeligneSerre` residual rows and the head |

So there is no "wall": the demand is a ladder whose rungs are narrow (1–13 rows) and whose *level 0* is
where every branch starts. The 13 roots, with the prune status of each:

| silo | root | gap | status |
|---:|---|---|---|
| 1,295 | `NumberField.sub_mul_log_le_tsum_ncard_isArithFrobAt` | G1 | landed (row 5 of that wave) |
| 1,129 | `ModularCurve.exists_algHom_qExpFunctionFieldC_gammaH_coe_eq_div_of_map_eq_smul_qExpansion_slash` | G6 | **free** |
| 1,070 | `ModularCurve.exists_monoidHom_gamma0_algEquiv_qExpFunctionFieldC_zmod` | G6 | **free** |
| 817 | `ModularCurve.exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf` | G4 | **prune-citing** |
| 471 | `TateCurve.point_mul_eq_add_of_norm_le_one` | G7/G9 | `XMult` decision |
| 327 | `ModularCurve.moduleFinite_and_free_padicInt_tateModule_jH` | G4 | **prune-citing** |
| 322 | `AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero` | G11 | **prune-citing** |
| 283 | `ModularCurve.moduleFinite_padicInt_tateModule_jOne` | G4 | **prune-citing** |
| 271 | `DeligneSerre.exists_tsum_norm_qCoeff_sq_mul_rpow_le_log_of_weightOne_hecke_eigen` | G2 | free, `ready` |
| 247 | `TateCurve.point_mul_eq_add_of_norm_eq_one` | G7/G9 | `XMult` decision |
| 126 | `AlgebraicCurve.Place.exists_natCast_dvd_ord_sub_single_sub_single_complex` | G11 | **prune-citing** |
| 95 | `AlgebraicCurve.Pic0.finite_torsion_of_isAlgClosed_of_charZero` | G11 | **prune-citing** |
| 63 | `ModularCurve.exists_equiv_algHom_modularFunctionFieldFullC_of_transcendental_j` | G6 | free, `ready` |

**Six of the thirteen roots are prune-citing, and they are the whole of G4's bottom and three of G11's
five rows.** G3 sits above one of them. So G3+G4 (14 rows / 7,144 silo) is not cuttable until the §5
decision is taken; **this set therefore contains no G3/G4/G5 rows**, only their dictionary.

## 1. The four orders

Two row chains and two definition-layer orders. They are pairwise independent — no order's modules are
imported by another's — so all four can run at once.

| order | content | rows / decls | pin lines |
|---|---|---|---|
| **A** | the G6 left chain: `63`, `1070`, `446`, `861`, `581`, `100` | 6 rows | 3,121 silo |
| **B** | the G6 right chain: `1129`, `1181`, `792` | 3 rows | 3,102 silo |
| **C** | the G3/G4 dictionary: `Def_HeckeGalois_EichlerShimura` (26), `Def_ModularCurve_PeriodLattice` (27), `Def_ModularCurve_XH` tail (5), `…_XHOperators` (2) | 60 decls | 1,092 |
| **D** | the G5/G6 place-reduction dictionary: `Def_ModularCurve_FrobeniusModL` (33), `Def_ModularCurve_QAdicPlaceMod` (33), `Def_ValuationSubring_ReduceAt` (23) | 89 decls | 1,012 |

Two methodological notes on the orders, because both rows are large `qExpFunctionFieldC` /
`diamondPullbackModL` statements and that is where instance inference bites:

* **Every order's edit loop runs at the project's 200 000-heartbeat cap**
  (`lake env lean -DautoImplicit=false -DmaxHeartbeats=200000`), and that cap is the
  instance-inference *detector*, not a budget — `lake env lean` does not inherit the lakefile's 4,000,000,
  so a module that passes `lake build` but aborts in the loop is a defect. A declaration that will not fit
  is diagnosed and its inference changed; the bound is never raised, no module carries a
  `set_option maxHeartbeats`, and the pin's bumps are never transcribed (playbook §3.5).
* **A blow-up is never measured.** No cap ladders in either direction, no "silent at X / fails at Y", no
  timings, no probe pairs kept for the record: two `sorry`-stubs (the offending proof, then the whole
  module) are the toolkit, then the statement's terms are bisected in a scratch file and `diagnostics true`
  on the one declaration names the instance. Build time is reported in one sentence — what blew up, what
  changed, that the module is silent at 200 000.
* **Every command runs under `timeout 110`, with no exception and no larger bound** — the edit loop, the
  per-module `lake build`, the checkers. A build that hits the cap is a defect to diagnose (above), never a
  command to re-run with a bigger timeout and never something to leave running in the background "so it can
  finish". The cap is a stop-loss as much as a discipline: an uncapped elaboration allocates without bound,
  and one runaway build is enough to put the whole machine under memory pressure. If a module cannot finish
  inside the cap, that is a reportable finding.
* **One module per command, and never a larger bound for one module than another.** Several modules are
  several invocations, one after another; a loop of builds inside one shell command, or several folded
  into one background job, is the circumvention the cap exists to prevent — and it starves the sibling
  orders, because it holds the shared build lock for the whole loop. That is why the cap is absolute: the
  orders run in parallel.

The two row orders are the two G6 roots' chains; their rows are *within* one connected component of the
whole remainder, but the two chains share only `1070` (A's) and `1129` (B's) as roots and nothing else, so
they never import each other. The two def orders are new modules with no consumers yet: they close every
"def gate" of the top-down note's §2 except G7/G9's `XMult` and G10's `Compat` **for the modules they
cover**, and they are what makes G3/G4/G5 cuttable the moment the prune is settled.

## 2. Why rows A and B are the right bottom

Each is a chain of rows whose premises are *each other*, so one agent per chain is one agent per
sequence — no waiting, no idle.

**A** (3,121 silo, 6 rows): the `ZMod` dictionary of `qExpFunctionFieldC` and the
`diamondPullbackModL`/`finrank` layer under it.

```
63   exists_equiv_algHom_modularFunctionFieldFullC_of_transcendental_j              (ready)
1070 exists_monoidHom_gamma0_algEquiv_qExpFunctionFieldC_zmod
446  exists_isDiamondPullbackModL_bot_of_natCast_ne_zero                <- 1070
581  index_gammaH_le_finrank_adjoin_jqModC_qExpFunctionFieldC_residueField  <- 1070
861  exists_isDiamondPullbackModL_bot_forall_coe_mem_gammaH_iff         <- 446
100  finrank_gammaH_le_finrank_gammaH_residueField_of_not_dvd           <- 581
```

**B** (3,102 silo, 3 rows): the slash/diamond dictionary and the `ord_pos`/`ord_neg` injection it feeds.

```
1129 exists_algHom_qExpFunctionFieldC_gammaH_coe_eq_div_of_map_eq_smul_qExpansion_slash
1181 exists_algHom_qExpFunctionFieldC_gammaH_eq_slot_and_diamondPullbackModL_eq_qTwist  <- 1129
792  exists_injective_doubleCoset_forall_diamondPullbackModL_smul_place_eq_of_ord_neg   <- 1181
```

Neither needs a single unported definition: the per-row definition gate is empty for both
(`tmp/g1/vocab.py` over the two pin `S_` files finds no pin-only last name that is used in the proof —
the one hit, `FreyPackage.galoisRep_apply`, is in an `attribute [-simp]` line, i.e. scaffolding).

## 3. The definition layer: what is actually missing

Re-read **by statement** (`twin_scan`'s checker), not by last name, because several of these modules read
as ported through namesakes in unrelated subjects:

| pin module | pin lines | public | missing | home |
|---|---:|---:|---:|---|
| `Def_HeckeGalois_EichlerShimura` | 229 | 28 | **26** | `ModularCurve/TateModule/EichlerShimura.lean` (new) |
| `Def_ModularCurve_PeriodLattice` | 299 | 49 | **27** | `ModularCurve/Period/CuspHeckeRep.lean` (new) |
| `Def_ModularCurve_XH` | 180 | 25 | **5** | `ModularCurve/XH/FunctionField.lean` (exists, wired) |
| `Def_ModularCurve_XHHeckeOperator` | 250 | 27 | 0 | `ModularCurve/XH/HeckeOperator.lean` (already complete) |
| `Def_ModularCurve_XHOperators` | 134 | 16 | **2** | `ModularCurve/XH/Operators.lean` (exists, wired) |
| `Def_ModularCurve_FrobeniusModL` | 343 | 39 | **33** | `ModularCurve/Frobenius/Defs.lean` (exists, wired) |
| `Def_ModularCurve_QAdicPlaceMod` | 364 | 33 | **33** | `ModularCurve/Defs/QAdicPlaceMod.lean` (new) |
| `Def_ValuationSubring_ReduceAt` | 305 | 23 | **23** | `NumberTheory/ValuationSubring/ReduceAt.lean` (new) |

`PeriodLattice` is half-portable: its `periodIntegral` block (`clamp01`, `segmentPoint`, `period`,
`periodLattice`, …) is already in `ModularForms/EichlerShimura/PeriodIntegral.lean`; what is missing is
the Hecke-representation half (`cuspHeckeGen`, `cuspHeckeAeval`, `cuspHeckeRep`, `dualHeckeRep`), which is
also independent of `EichlerShimura` in substance even though the pin module imports it.

Two modules are **not** in this set and are carried forward instead: `Def_ModularCurve_X1HeckeOperator`
(4 declarations, home to be found by the order that first needs it — no port module claims that wire),
and `Def_FreyPackage_GaloisRep` (3 declarations, `Point.galoisRep`/`galoisRep_apply`/`freyGaloisRep`, no
port home yet; only G5's `frobeniusQuadratic_tateModule_jOne` uses it).

## 4. What this set does not take

- **G4, and therefore G3.** Its three roots are prune-citing; the choice is the top-down note's §5: honour
  the prune (rewrite `moduleFinite_padicInt_tateModule_jOne` and `…_jH` against the pin's modular supply
  `ModularCurve.finite_torsion_jOne`, 80 lines, and the 817 row against the period-lattice block, +9
  nodes / +3,228) or retire it (+170 nodes / +85,441).

  **Decision (2026-11-30): defer.** G3 and G4 stay out of the next set as well, so this set's order **C**
  is pure preparation for them — which is why it is cut as a dictionary order with no rows. Their 14 rows
  / 7,144 silo are the only part of the remainder that a *decision* rather than work holds, and it is
  the one thing that stays held.
- **G5's rows.** They are levels 15–17, on top of `principal_le_closure_divisor_laurentIntegral_diamondAutHBar`
  (1,091, level 3) and `exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd` (51, level 14)
  — i.e. on the ord-census ladder of §0. Order **D** is its dictionary, done ahead of it.
- **G11/G12.** `JacobianH1Autoduality` (39 declarations) and `FunctionFieldWeilPairingDivisorial` (24) are
  the remaining def gates of the note's §7 order #1, and both are in the G11/G12 satellites; they belong to
  a satellite order, not here.
- **The `XMult` wall.** Still a decision, unchanged.

## 5. What should be ready when this lands

- G6's levels 0–2 are done (9 rows / 6,223 silo); the next G6 set is the ord-census ladder
  (levels 8–13: `1305`, `512`, `1357`, `1004`, `798`, `789`, `689`, `267`) — 8 rows / 6,715 silo, which is
  one agent's worth of *sequential* work but three branches' worth of parallelism with the def work done.
- G5's four def gates are closed, so its chain (levels 15–17, 5 rows / 2,162) is `ready` the moment its
  ladder reaches it.
- G4's 12 rows and G3's 2 stay deferred by the 2026-11-30 decision; order C has their dictionary ready
  for whenever that is revisited.

So the set after this one is the **prune-free remainder**: G6's ord-census ladder (levels 8–13, 8 rows /
6,715), G5's chain once its ladder reaches it (levels 15–17, 5 rows / 2,162), and the G11/G12 satellites
(`exists_natCast_dvd_ord_sub_single_sub_single` 267, `exists_nsmul_eq` 130, `exists_antisymmWeilPairing`
656, plus G11's two remaining rows) — with `JacobianH1Autoduality` (39 declarations) and
`FunctionFieldWeilPairingDivisorial` (24) as its def gates.

## 5a. What has landed

The set is in the tree whole. Order **A**: six modules, 3,322 lines against the pin's 3,121, 290 public
declarations. Order **B**: three modules — `CuspExpansionSlash.lean` (1,164 lines, 127 ok),
`SlotDiamondDictionary.lean` (1,206 lines, 110 ok) and `OrdNegInjection.lean` (844 lines, 51 ok).
Orders **C** and **D**: the 149 definition declarations of §6. `check_port` reads `0 mismatch / 0 missing`
on every one of them, each is silent under the project cap, and each has its row reading `ok` against the
pin's `Theorems/` wrapper. The demand stands at **64 nodes / 35,390 lines**.

Three port deltas the next order in this area should know, each recorded in its module:

* **`dedekindPsi` must be spelled `ModularCurve.dedekindPsi`** in a module that does `open … ModularCurve`:
  the port carries both the root name and the `Defs/DedekindPsi.lean` alias, so the bare name is
  ambiguous. `check_port`'s normalisation erases the prefix, so the wire still reads `ok`; if the alias is
  ever retired the spellings can go back to bare.
* **The `Γ_H(M ⊔ ⟨-1⟩)` glue is one block, not two.** Order A's last row and its second share five lemmas
  (`mem_sup_zpowers_neg_one_iff`, `neg_mem_Gamma0`, `gamma0Units_neg`,
  `mem_or_neg_mem_of_mem_GammaH_sup`, and `GammaH_mono` which is already public elsewhere); the later
  module imports them rather than duplicating them.
* **A `def`-built carrier is what the cap looks like when it fires.** Order B's last row arrived carrying
  the pin's `set_option maxHeartbeats 3200000` (it was in the handover file, transcribed on first
  assembly). With it removed, the cost was two inference defects around one type: `Fix ρ` was a `def`
  (`Subfield.copy` over an infimum), so the head never reduced at instance transparency and every
  coercion into `FbK` re-entered search — the pin survives that only with its `synthInstance.maxHeartbeats
  1600000` — and `incl_psi`'s `Subtype.ext rfl` then whnf'd the one place where the two big types meet.
  `abbrev Gr`/`abbrev Fix` and an explicit bridge fixed both, statement text untouched, and the whole
  engine is silent at 200 000. Playbook §6 now carries the dual of its "instance keyed on a
  semireducible `def`" lever for this.

## 6. What the orders measured, against what was planned

Three of this note's figures were wrong, all in the same direction — the definition layer is *smaller*
than the last-name pricing said. Recorded because they are the same instrument defect twice:

* **`XHHeckeOperator` was never short.** The pricing said 4 absent of 27; the module had been complete for
  several sets. `X1HeckeOperator` (4 of 23) turned out complete too, so it is not in the set at all.
* **`EichlerShimura` had 2 statement twins, not 7.** The other five (`MTorsionNeBot`, `UnramifiedOutside`,
  `FrobeniusQuadratic`, `SpecializationExists`, `IsSpecialization`) are `def … : Prop`, whose checker
  signature is bare `: Prop`, so a statement-level twin scan credits them to *any* other `def … : Prop` in
  the tree — in this case to `AlgebraicCurve/Canonical/AffineChart.lean`. The pin's six really were
  unported, and they are now declared at the pin's names.
* **The `X_H` tail was not blocked on the `XMult` column.** Its docstring blamed unported
  `Def_TateCurve_*` vocabulary; `Elliptic/TateModule.lean` carries the pin's Tate module whole, so the
  `tateEnd`/`tateGaloisRep`/`JHC` trio and the `tateGenOpH` pair landed with nothing deferred.

The set's real total: **orders C and D wrote 149 declarations in 8 modules, all `0 mismatch, 0 missing`,
all silent** — and with the analytic tail's 64, the definition layer stands at 213 of its 277, leaving
`JacobianH1Autoduality` (37), `FunctionFieldWeilPairingDivisorial` (23), `FreyPackage_GaloisRep` (3) and a
small tail.

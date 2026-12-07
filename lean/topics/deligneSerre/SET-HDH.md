# SET HDH — `heckeDivHBar_single_pt` and its `--include-leaves` cone

**Status: landed 2026-12-06.** All six orders (HDH1–HDH6) landed and reviewed (§7); the
set's dedup round is done; the cone reads fully ported (`needed 0 / 0`, both readings) and
the target's checker and axioms gates are closed.
Six orders in three waves. Target
`ModularCurve.ComplexPlaceDictionaryOf.heckeDivHBar_single_pt`, pin
`anthropics/fermats-last-theorem@aa2d8b3`, port mathlib `v4.34.0`.

This file is the measurement, the module plan, the schedule and the cross-order contract.
The mathematics — the statement, why it is true, and where each ingredient lives — is
[TOPIC-hecke-div-hbar-single-pt.md](TOPIC-hecke-div-hbar-single-pt.md). Each worker reads
only its own order; the manager owns this file, the topic, the reviews and the capstone.
The pin is `~/proj/fermats-last-theorem`; the port is `lean/`.

## 1. The measurement

```bash
python tools/deps/frontier.py --target heckeDivHBar_single_pt --include-leaves
python tools/deps/frontier.py --target heckeDivHBar_single_pt --include-leaves --json
python tools/deps/port_advise.py --targets tmp/hdh_nodes.txt --json tmp/advise_all.json
python tools/deps/port_plan.py --json tmp/advise_all.json
```

The `needed` list is the 22 names the first command prints under `every needed node:`;
write it to a scratch file (untracked, e.g. `tmp/hdh_nodes.txt`, one name per line) and
feed it to `port_advise --targets`. Regenerate the list with

```bash
python tools/deps/frontier.py --target heckeDivHBar_single_pt --include-leaves --list --top 0 \
  | sed -n '/every needed node:/,$p' | tail -n +2 | sed 's/^ *//' > tmp/hdh_nodes.txt
```

### 1.1 The cone

| metric | value |
|---|---:|
| target cone (transitive closure) | 267 nodes / 75,121 raw lines |
| frontier F inside the cone | 243 nodes / 69,597 lines |
| tier-3-only ported in the cone | 71 nodes / 34,081 lines |
| avoided R (no prune scenario) | 0 |
| **unported demand (`needed`, F-terminal)** | **22 nodes / 5,008 raw `S_` lines** |
| needed, literal (drops the F-terminal filter) | 24 nodes / 5,524 lines |
| shortest citation hop to F | 1 (12 nodes at distance 1, 1 at distance 2) |

So the cone is 91 % ported by node count and the remaining demand is exactly the 22 `S_`
files below. The frontier figure counts *source files*: a file ported under renamed
headlines still reads as unported, so §3 lists what the port already proves.

`port_plan` budget over the 22 nodes:

| line | value |
|---|---:|
| raw `S_` lines | 5,008 |
| declaration lines | 4,596 |
| duplicate copies (removable by porting once) | 364 |
| boilerplate (imports / `attribute` / `p2m_*`) | 412 |
| distinct declaration groups | 334 |
| once-cost after dedup | 4,232 |
| already in the port (vetted: 166 tier 1 + 4 tier 3) | 170 |
| **net new math lines** | **4,062** |

Declarations: **372** in the 22 `S_` files plus the 22 trivial `Them_`/`Thm_` wrapper rows.

### 1.2 The pin sources, by home

`S_` lines / declarations are the pin file's whole length; the wrapper column is the
statement authority (`Theorems/Thm_<stem>.lean`, statement at that line).

| wave | node | pin `S_` | lines | decls | wrapper | port module |
|---|---|---|---:|---:|---|---|
| 1 | `UpperHalfPlane.natCard_stabilizer_dvd_two_mul_of_meromorphicOrderAt_eq` | `S_UpperHalfPlane_natCard_stabilizer_dvd_two_mul_of_meromorphicOrderAt_eq` | 243 | 21 | `:8-12` | `ModularForms/Analytic/PointStabilizer.lean` |
| 1 | `AlgebraicCurve.Place.ramificationIndexAlong_eq_ord_sub_of_restrictAlong_eq_placeOfPoint` | `S_AlgebraicCurve_Place_ramificationIndexAlong_eq_ord_sub_of_restrictAlong_eq_placeOfPoint` | 41 | 2 | `:10-16` | `AlgebraicCurve/Place/PlaceOfPointRamification.lean` |
| 1 | `PeriodPair.g2_ofTau_and_g3_ofTau` | `S_PeriodPair_g2_ofTau_and_g3_ofTau` | 47 | 4 | `:8-10` | `Elliptic/PeriodPair/EisensteinBridge.lean` |
| 1 | `PeriodPair.weierstrassP_scale` | `S_PeriodPair_weierstrassP_scale` | 22 | 1 | `:8-9` | `Elliptic/PeriodPair/ScaleUnits.lean` |
| 1 | `PeriodPair.scale_lattice_eq_of_pow_four_eq_one_or_g2_eq_zero` | `S_PeriodPair_scale_lattice_eq_of_pow_four_eq_one_or_g2_eq_zero` | 47 | 4 | `:8-10` | `Elliptic/PeriodPair/ScaleUnits.lean` |
| 1 | `PeriodPair.sub_mem_lattice_or_add_mem_lattice_of_weierstrassP_eq` | `S_PeriodPair_sub_mem_lattice_or_add_mem_lattice_of_weierstrassP_eq` | 43 | 1 | `:8-10` | `Elliptic/PeriodPair/Separation.lean` |
| 1 | `CohCarrier.exists_mem_GammaH_smul_eq_of_forall_sum_weierstrassP_pow_eq` | `S_CohCarrier_exists_mem_GammaH_smul_eq_of_forall_sum_weierstrassP_pow_eq` | 347 | 17 | `:11-20` | `ModularForms/CohCarrier/DivisionValues.lean` |
| 1 | `CohCarrier.gammaH_inf_gamma0_mul_eq_gammaH_comap_unitsMap` | `S_CohCarrier_gammaH_inf_gamma0_mul_eq_gammaH_comap_unitsMap` | 35 | 1 | `:10-13` | `ModularForms/CohCarrier/GammaHAlgebra.lean` (append) |
| 1 | `ModularCurve.xHTopFunctionFieldC_mul_eq_xHFunctionField_comap_unitsMap` | `S_ModularCurve_xHTopFunctionFieldC_mul_eq_xHFunctionField_comap_unitsMap` | 17 | 1 | `:10-13` | `ModularCurve/XH/FunctionFieldComap.lean` |
| 1 | `ModularCurve.ComplexPlaceDictionaryOf.restrictAlong_pt_eq_pt_of_le` | `S_ModularCurve_ComplexPlaceDictionaryOf_restrictAlong_pt_eq_pt_of_le` | 95 | 9 | `:12-20` | `ModularCurve/RestrictAlongPt.lean` |
| 1 | `ModularCurve.ComplexPlaceDictionaryOf.restrictAlong_pt_qExpand` | `S_ModularCurve_ComplexPlaceDictionaryOf_restrictAlong_pt_qExpand` | 303 | 21 | `:12-24` | `ModularCurve/RestrictAlongPt.lean` |
| 2 | `ModularForm.exists_gamma0_apply_mul_apply_ne_of_forall_smul_ne` | `S_ModularForm_exists_gamma0_apply_mul_apply_ne_of_forall_smul_ne` | 418 | 29 | `:9-12` | `ModularForms/Gamma0Separation.lean` |
| 2 | `ModularForm.exists_gammaH_coe_eq_of_forall_slash_eq` | `S_ModularForm_exists_gammaH_coe_eq_of_forall_slash_eq` | 55 | 3 | `:10-15` | `ModularForms/GammaHSeparation.lean` |
| 2 | `ModularForm.exists_gammaH_coe_eq_sum_of_forall_slash_eq` | `S_ModularForm_exists_gammaH_coe_eq_sum_of_forall_slash_eq` | 63 | 2 | `:10-19` | `ModularForms/GammaHSeparation.lean` |
| 2 | `ModularForm.exists_gamma1_coe_eq_pow_of_forall_slash_eq` | `S_ModularForm_exists_gamma1_coe_eq_pow_of_forall_slash_eq` | 31 | 1 | `:9-17` | `ModularForms/GammaHSeparation.lean` |
| 2 | `ModularForm.exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne_of_gamma0_smul_eq` | `S_ModularForm_exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne_of_gamma0_smul_eq` | 230 | 7 | `:11-17` | `ModularForms/GammaHSeparation.lean` |
| 2 | `ModularForm.exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne` | `S_ModularForm_exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne` | 32 | 1 | `:13-18` | `ModularForms/GammaHSeparation.lean` |
| 2 | `ModularCurve.card_stabilizer_sup_zpowers_negOne_mul_card_inf_eq_two_mul_card_stabilizer` | `S_ModularCurve_card_stabilizer_sup_zpowers_negOne_mul_card_inf_eq_two_mul_card_stabilizer` | 283 | 19 | `:9-13` | `ModularCurve/OrbitStabilizer.lean` |
| 2 | `ModularCurve.ComplexPlaceDictionaryOf.card_stabilizer_dvd_two_mul_ramification` | `S_ModularCurve_ComplexPlaceDictionaryOf_card_stabilizer_dvd_two_mul_ramification` | 119 | 9 | `:10-15` | `ModularCurve/CardStabilizerRamification.lean` |
| 2 | `ModularCurve.ComplexPlaceDictionaryOf.two_mul_ramification_eq_card_stabilizer` | `S_ModularCurve_ComplexPlaceDictionaryOf_two_mul_ramification_eq_card_stabilizer` | 1,115 | 95 | `:16-23` | `ModularCurve/RamificationEqCardStabilizer.lean` |
| 3 | `ModularCurve.ComplexPlaceDictionaryOf.pt_eq_pt_iff_gammaH` | `S_ModularCurve_ComplexPlaceDictionaryOf_pt_eq_pt_iff_gammaH` | 207 | 16 | `:12-16` | `ModularCurve/ComplexPlaceDictionaryOrbit.lean` |
| 3 | `ModularCurve.ComplexPlaceDictionaryOf.heckeDivHBar_single_pt` | `S_ModularCurve_ComplexPlaceDictionaryOf_heckeDivHBar_single_pt` | 1,215 | 108 | `:18-33` | `ModularCurve/HeckeDivHBarSinglePt.lean` |

Totals by wave: **1** — 11 nodes / 1,240 lines / 82 decls; **2** — 9 nodes / 2,346 lines
/ 166 decls; **3** — 2 nodes / 1,422 lines / 124 decls.

### 1.3 The internal DAG (the schedule is read off it)

Three independent chains meet only at wave 3.

```
PeriodPair x4 ──► CohCarrier.exists_mem ──┐
                                            ├──► ModularForm.gammaH_of_gamma0_smul_eq
ModularForm.gamma1_coe_eq_pow ─────────────┤        └──► gammaH_apply_mul_apply_ne
ModularForm.gammaH_coe_eq_sum ────────────┘                     └──► pt_eq_pt_iff_gammaH ─┐
ModularForm.exists_gamma0_apply *independent* ──► gammaH_apply_mul_apply_ne             │
                                                                                        ├─► heckeDivHBar_single_pt
UpperHalfPlane.natCard ──► card_stabilizer_dvd_two_mul ─┐                               │
                                                          ├──► two_mul_ramification ────┤
AlgebraicCurve.Place.ramificationIndexAlong ─────────────┘                             │
card_stabilizer_sup_zpowers (engine, independent) ──────────────────────────────────────┤
restrictAlong_pt_eq_pt_of_le / restrictAlong_pt_qExpand (independent) ──────────────────┤
CohCarrier.gammaH_inf ──► xHTopFunctionFieldC_mul (independent) ─────────────────────────┘
```

### 1.4 The cut is validated by `--port`

`frontier.py --port` reads the shelf as if a node had landed. Marking the **eleven**
wave-1 nodes as ported gives

```
port cone 267 / 75,121      F inside the cone 254 / 70,837
needed [F terminal]  11 nodes / 3,768 lines / 11 files
  closest new nodes: pt_eq_pt_iff_gammaH (207), exists_gamma0_apply_mul_apply_ne_… (418),
  two_mul_ramification_… (1,115), card_stabilizer_dvd_two_mul_ramification (119),
  gammaH_apply_mul_apply_ne_…_of_gamma0_smul_eq (230), gammaH_apply_mul_apply_ne_… (32),
  heckeDivHBar_single_pt (1,215)
```

i.e. exactly wave 2's nine nodes plus wave 3's two — nothing else is left, and no node of
wave 2 or 3 is reachable before wave 1. The same command with the nine wave-2 nodes marked
should leave the target plus `pt_eq_pt_iff_gammaH`; re-run it as each wave is reviewed.

Regenerate:

```bash
python tools/deps/frontier.py --target heckeDivHBar_single_pt --include-leaves \
  $(sed 's/^/--port /' tmp/wave1_nodes.txt)
```

## 2. Module plan

Fifteen modules, five new files per wave at most, **no file shared between two orders**.
Namespace policy: keep the pin's subject namespace (`UpperHalfPlane`, `AlgebraicCurve.Place`,
`PeriodPair`, `CohCarrier`, `ModularForm`, `ModularCurve`); each headline sits at the
wrapper's printed name; engine rows sit in the pin's per-file *subject* namespace with its
pipeline label dropped (`UpperHalfPlane.StabilizerDvdTwoMulOrder`,
`PeriodPair.EisensteinBridge`, `PeriodPair.ScaleUnits`, `ModularForm.Gamma0Separation`,
`ModularForm.GammaHDiamondSeparation`, `ModularCurve.OrbitStabilizer`,
`ModularCurve.ComplexPlaceDictionaryOf.RamEqCard`, …). The `Ws49`, `CCPL`, `R1G1H1` family
are search labels and are never transcribed.

Engine namespaces must stay disjoint from `ModularCurve.ComplexPlaceDictionaryOf`'s
existing public surface (`ComplexPlaceDictionaryPoint.lean` already declares
`restrict`, `qL`, `coe_restrict`, `continuous_coe`, `one_mem_strictPeriods`,
`qL_ne_zero`, `CF`, `A`, `B`, `Kj`, `G`, `H`, … under that name); a second public copy of
one of those last names in a co-imported module is a hard `already declared` error. Every
new module that needs such a row puts it in its own engine sub-namespace.

## 3. What the port already proves — import, do not re-derive

`port_advise` reports **38 declarations of the 22 `S_` files whose statement the port
already has** (29 byte-identical, 9 shape-identical), ≈230 lines; all but one are public.
A further **33 are the same name with a different binder skeleton** (a pointer, not a
verdict: read both texts), and one (`pm`) exists only `private` in
`ModularCurve/Period/ParabolicHomsDetermination.lean`.

The load-bearing reuse, per order:

* **HDH1.** `PeriodPair.G_scale`, `g₂_scale`, `g₃_scale` (`Elliptic/PeriodPair/Lattice.lean`);
  `lattice_eq_of_g2_eq_of_g3_eq` and `isUniformization_toPoint`,
  `discriminant_ne_zero` (`Elliptic/PeriodPair/*`); `RationalFunctionField.ord_placeOfPoint`'s
  algebra-map form (`AlgebraicCurve/RatFuncPlaces`).
* **HDH2.** `CohCarrier.GammaH`, `mem_GammaH_iff` (`ModularForms/Defs/GammaH.lean`);
  `Polynomial.eq_of_forall_sum_roots_pow_eq` (`RingTheory/Polynomial/RootsPowerSum.lean`,
  the port's general form of the pin's `multiset_eq_of_forall_sum_pow_eq`);
  `EIS2K1.weierstrassP_congr` (`Elliptic/PeriodPair/InvariantsTorsion.lean`).
* **HDH3.** `ModularCurve.realizeOf_eq_div`, `realizeOf`, `ComplexPlaceDictionaryOf`
  (`ModularCurve/ComplexPlaceDictionaryOf.lean`, `ComplexPlaceDictionaryPoint.lean`);
  `CuspForm.LiNormSq.qParam_heckeDiag_smul` (`ModularForms/Analytic/NormSqPow.lean`);
  `AlgebraicCurve.Place.mem_restrictAlong_iff` (`AlgebraicCurve/Defs/RestrictAlongAPI.lean`).
* **HDH4.** `ModularCurve.JSeparatesOrbits.{exists_scalar, int_indep,
  E₄_cube_sub_E₆_sq_ne_zero, pow_four_six_of_sq}` and `JMultiplicity.*`
  (`ModularCurve/TateSlots/Invariants.lean`); `ModularForm.Gamma_le_GammaH'`
  (`ModularForms/CuspFormSlashHecke.lean`); `PeriodPair.G_scale`/`g₂_scale`/`g₃_scale`.
* **HDH5.** `FreeProductCrossed.neg_one_mem_center`
  (`GroupTheory/FreeProductCrossed.lean`); the port's `place_deg_eq_one_…`,
  `finrank_adjoin_jqModC_…`, `transcendental_and_finiteDimensional_…`,
  `meromorphicOrderAt_E4_cube_div_discriminant_sub_eq_card_stabilizer_div_two`,
  `jqModC_*`, `realizeOf_eq_div`, `exists_pt_eq_of_mem` — all ported (they are the `Thm_`
  premises that are already in F).
* **HDH6.** `ModularCurve.heckeDivHBar`, `heckeAlphaHBar`, `heckeBetaHBar`,
  `HeckeAlphaHBarIntegral`, `HeckeBetaHBarIntegral`, `HeckeBetaHDefined`
  (`ModularCurve/XH/HeckeOperator.lean`); `inertiaDegAlong_eq_one_…`,
  `exists_complexPlaceDictionaryOf`, `jqModC_mem_intFormRatiosC`,
  `xHTopFunctionFieldC_mul_…` (HDH2), `restrictAlong_pt_*` (HDH3), `two_mul_ramification_…`
  and `card_stabilizer_sup_zpowers_…` (HDH5), `pt_eq_pt_iff_gammaH` (HDH6's first module).

**The one real duplicate block.** `card_stabilizer_sup_zpowers_mul_card_inf` (51 lines),
`card_fiber` (48), `mem_or_mul_mem_of_mem_sup_zpowers` (34),
`finsum_relIndex_stabilizer_eq_index_negOne_sup` (21), `finsum_relIndex_stabilizer_eq_index`
(19), `relIndex_stabilizer_smul_of_mem` (15), `card_stabilizer_subgroup` (13),
`exists_smul_out_eq` (10), `relIndex_stabilizer_mul_card_stabilizer` (9),
`card_stabilizer_negOne_sup_mul_card_inf_zpowers_negOne` (8) — **253 lines / 15 proofs
shared by the two stabilizer `S_` files**. It is written **once**, in
`ModularCurve/OrbitStabilizer.lean`, and `RamificationEqCardStabilizer.lean` imports it.
That is the 364-line dedup figure; the other 111 removable lines are the `restrict` ×9 /
`mem_restrictAlong_iff` ×12 / `G_scale` ×10 prelude rows, which the port already owns and
which stay imported.

## 4. Schedule and the cross-order contract

Each wave starts only after the manager has reviewed the previous one. Within a wave the
orders touch disjoint files, so they can run concurrently; their `lake build`s serialize
on `flock .lake/flt_build.lock`, run from `lean/` (the lock must live in the lake tree: `/tmp` is tmpfs here and does not persist between calls).

| wave | order | works in | consumes |
|---|---|---|---|
| 1 | `WORKORDER-HDH1-leaves-orders-ramification.md` | 5 new modules, `UpperHalfPlane` / `AlgebraicCurve.Place` / `PeriodPair` | nothing unported |
| 1 | `WORKORDER-HDH2-division-values-gammaH-dictionary.md` | 2 new + 1 append, `CohCarrier` / `ModularCurve.XH` | nothing unported |
| 1 | `WORKORDER-HDH3-restrict-along-pt.md` | 1 new, `ModularCurve.RestrictAlongPt` | nothing unported |
| 2 | `WORKORDER-HDH4-gammaH-separation.md` | 2 new, `ModularForm.Gamma0Separation` / `GammaHSeparation` | HDH1's `g2_ofTau_and_g3_ofTau`; HDH2's `exists_mem_GammaH_smul_eq_of_forall_sum_weierstrassP_pow_eq` |
| 2 | `WORKORDER-HDH5-stabilizer-ramification-engine.md` | 3 new, `OrbitStabilizer` / `CardStabilizerRamification` / `RamificationEqCardStabilizer` | HDH1's `natCard_stabilizer_dvd_two_mul_…` and `ramificationIndexAlong_…` |
| 3 | `WORKORDER-HDH6-hecke-div-hbar-single-pt.md` | 2 new, `ComplexPlaceDictionaryOrbit` / `HeckeDivHBarSinglePt` | HDH1 `PeriodPair.*`; HDH2 both CohCarrier rows and `xHTopFunctionFieldC_mul`; HDH3 both `restrictAlong_pt_*`; HDH4's `exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne`; HDH5's `two_mul_ramification_…` and `card_stabilizer_sup_zpowers_…` |

**Frozen names.** A later order imports these exactly; a worker may not rename them:

```
UpperHalfPlane.natCard_stabilizer_dvd_two_mul_of_meromorphicOrderAt_eq
AlgebraicCurve.Place.ramificationIndexAlong_eq_ord_sub_of_restrictAlong_eq_placeOfPoint
PeriodPair.g2_ofTau_and_g3_ofTau
PeriodPair.weierstrassP_scale
PeriodPair.scale_lattice_eq_of_pow_four_eq_one_or_g2_eq_zero
PeriodPair.sub_mem_lattice_or_add_mem_lattice_of_weierstrassP_eq
CohCarrier.exists_mem_GammaH_smul_eq_of_forall_sum_weierstrassP_pow_eq
CohCarrier.gammaH_inf_gamma0_mul_eq_gammaH_comap_unitsMap
ModularCurve.xHTopFunctionFieldC_mul_eq_xHFunctionField_comap_unitsMap
ModularCurve.ComplexPlaceDictionaryOf.restrictAlong_pt_eq_pt_of_le
ModularCurve.ComplexPlaceDictionaryOf.restrictAlong_pt_qExpand
ModularForm.exists_gamma0_apply_mul_apply_ne_of_forall_smul_ne
ModularForm.exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne
ModularForm.exists_gammaH_coe_eq_of_forall_slash_eq
ModularForm.exists_gammaH_coe_eq_sum_of_forall_slash_eq
ModularForm.exists_gamma1_coe_eq_pow_of_forall_slash_eq
ModularCurve.ComplexPlaceDictionaryOf.two_mul_ramification_eq_card_stabilizer
ModularCurve.card_stabilizer_sup_zpowers_negOne_mul_card_inf_eq_two_mul_card_stabilizer
ModularCurve.ComplexPlaceDictionaryOf.card_stabilizer_dvd_two_mul_ramification
ModularCurve.ComplexPlaceDictionaryOf.pt_eq_pt_iff_gammaH
ModularCurve.ComplexPlaceDictionaryOf.heckeDivHBar_single_pt
```

A worker that believes a frozen name must move or change statement **stops and reports**
before editing.

## 5. Gates

Per module, in this order (each command under `timeout 110`):

1. edit loop `lake env lean -DautoImplicit=false -DmaxHeartbeats=200000 <file>` — silent;
2. `flock .lake/flt_build.lock timeout 110 lake build <Module>` — one module per command;
3. `python3 spec/check_port.py --force FLTForHuman/<path>.lean` — `0 mismatch / 0 missing`;
   an `own:` marker is **not** a gate on this wave — every row is the pin's;
4. `#print axioms` on every public headline (probe file under `lean/tmp/`) — a subset of
   `[propext, Classical.choice, Quot.sound]`, no `sorryAx`;
5. `python3 ../tools/deps/dedup.py --module '*<Module>*'` — 0 clusters, or a recorded
   exception; `python3 ../tools/deps/move_dead.py --source <module> --target <scratch>/Dead.lean --select dead --dry-run` — 0 declarations;
6. `grep -c 'sorry\|admit'` on the file — 0; no `set_option maxHeartbeats`, no
   `native_decide`, no `axiom`.

Wave gate (manager): the wave's modules build, the five gates above hold, and
`frontier.py --target heckeDivHBar_single_pt --include-leaves` shows the wave's nodes
leaving the `needed` list.

## 6. Risk register

| # | risk | mitigation | status |
|---|---|---|---|
| 1 | `lake` contention between concurrent workers | `flock .lake/flt_build.lock` from `lean/` (persistent; `/tmp` is not), one module per command, `timeout 110` | resolved |
| 2 | a module re-declares an existing public last name in `ModularCurve.ComplexPlaceDictionaryOf` | engine rows live in a per-module sub-namespace; `grep -rnw` the last name before writing it | open |
| 3 | `RamEqCard`'s `restrict`/`qL`/`CF` collide with `ComplexPlaceDictionaryPoint`'s | keep them in `ModularCurve.ComplexPlaceDictionaryOf.RamEqCard` | open |
| 4 | transcription of the pin's `attribute [-instance]`/`attribute [-simp]` walls | never transcribed (they are `p2m` plumbing); if a proof needs one, it is a `private` local instance or an explicit `haveI` | open |
| 5 | `XH/FunctionField.lean` is a 54-module hub (≈439 s cascade) | `xHTopFunctionFieldC_mul_…` goes in the sibling `XH/FunctionFieldComap.lean`, recorded deviation from home-by-subject | resolved |
| 6 | `GammaHAlgebra.lean` append cascades 20 modules (≈181 s) | accepted once, in wave 1, so the cascade is paid before wave 2's builds | resolved |
| 7 | `two_mul_ramification` (95 decls / 1,115 lines) blows the 200 k cap | two `sorry`-stub probes, then fix the inference (§3.5); no cap bump, no ladder | open |
| 8 | the target's 108-row engine is a near-copy of `pt_eq_pt_iff_gammaH`'s and of `ComplexPlaceDictionaryPoint`'s prelude | import the ported rows; transcribe only rows whose *text* is needed by a declared statement; report the residue | open |
| 9 | `check_port` reports `mismatch` for a reused row whose text differs | the checker only reads declarations the module *makes*: a row that is imported and not re-declared is not diffed. Re-declare only at the pin's text | resolved |
| 10 | the pin duplicates a six-line `restrict` per `S_` file, so `dedup` reports clusters after the fact | merged where the statements agree (two of three cases), kept where they do not (§7, dedup round) | resolved |

## 7. Review record

Filled in by the manager as each wave lands: the order, its module, checker summary,
build, axioms, dedup/dead, and the split between worker and manager where a set was
interrupted.

### HDH2 — landed and reviewed 2026-12-06 (wave 1)

| module | lines | decls | checker | axioms | dedup / dead |
|---|---:|---:|---|---|---|
| `ModularForms/CohCarrier/DivisionValues.lean` (new) | 403 | 17 | 17 ok / 0 / 0 | `[propext, Classical.choice, Quot.sound]` | 0 clusters / 0 dead |
| `ModularForms/CohCarrier/GammaHAlgebra.lean` (append, 731 → 769) | 769 | 51 | 50 ok / 0 / 0 | same | – |
| `ModularCurve/XH/FunctionFieldComap.lean` (new) | 62 | 1 | 1 ok / 0 / 0 | same | 0 clusters / 0 dead |

Manager's own re-run: `check_port --force` on the three files → `68 ok, 0 mismatch, 0
missing, 0 own, 0 kw` (corpus `aa2d8b3`). Builds per the worker: 6.4 s / 25 s / 5.5 s.

Two deviations adopted, both proof-side only: the pin's 22-line
`multiset_eq_of_forall_sum_pow_eq` delegates to the port's general
`Polynomial.multiset_eq_forall_sum_pow_eq`-shaped row in
`RingTheory/Polynomial/RootsPowerSum.lean:42`, and the pin's pointwise
`weierstrassP_congr` delegates to `EIS2K1.weierstrassP_congr`
(`Elliptic/PeriodPair/InvariantsTorsion.lean:327`). Statements untouched, so the checker
sees the pin's text.

**Cross-order coupling found at review** (the reason the wave is not embarrassingly
parallel): `DivisionValues` imports three of HDH1's rows —
`PeriodPair.weierstrassP_scale` and `PeriodPair.scale_lattice_eq_of_pow_four_eq_one_or_g2_eq_zero`
(`Elliptic/PeriodPair/ScaleUnits.lean`) and
`PeriodPair.sub_mem_lattice_or_add_mem_lattice_of_weierstrassP_eq`
(`Elliptic/PeriodPair/Separation.lean`) — which HDH2 built mid-run, while HDH1 was still
writing them. HDH1 has been told to freeze those three names and statements; if one moves,
`DivisionValues` must be re-checked and rebuilt. Neither the SET's DAG (§1.3) nor
`port_advise` predicted this edge: it is a *proof*-level reuse across an order boundary that
the pin's citation graph does not carry, and it is the one thing to watch in wave 2, where
`GammaHSeparation` will import HDH1's `EisensteinBridge` and HDH5 will import HDH1's
`PointStabilizer` and `PlaceOfPointRamification`.

Wall time was inverted from the prediction: ≈5 s of the 7.8 s is olean loading, `finish` is
under the noise floor, and nothing approaches the 200 k cap.

### HDH1 — landed and reviewed 2026-12-06 (wave 1)

| module | lines | checker | axioms |
|---|---:|---|---|
| `ModularForms/Analytic/PointStabilizer.lean` | 279 | 19 ok / 0 / 0 | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicCurve/Place/PlaceOfPointRamification.lean` | 87 | 1 ok / 0 / 0 | same |
| `Elliptic/PeriodPair/EisensteinBridge.lean` | 85 | 4 ok / 0 / 0 | same |
| `Elliptic/PeriodPair/ScaleUnits.lean` | 73 | 2 ok / 0 / 0 | same |
| `Elliptic/PeriodPair/Separation.lean` | 73 | 1 ok / 0 / 0 | same |

Manager's own re-run: `check_port --force` on the five → `27 ok, 0 mismatch, 0 missing, 0
own, 0 kw`. The 21 → 19 gap in `PointStabilizer` is the pin's `private` helper plus its
anonymous `scoped instance`; the pin's private `solution_impl` in
`PlaceOfPointRamification` is likewise `private`.

Two `dedup` clusters are the pin's own structure, not port drift: `main` ↔ headline in
`PointStabilizer` and `solution_impl` ↔ headline in `PlaceOfPointRamification` (in both
cases the pin writes the theorem twice, once privately and once as `solution`). The one
`move_dead` hit is the private `finite_stabilizer`, whose only declarer is an anonymous
`scoped instance` the tool does not count: a false positive, kept at the pin.

**Decision taken at this review — `G_ofTau_eq`.** The port already owns the statement at
`PeriodPair.G_ofTau_eq` (`Elliptic/PeriodPair/Discriminant.lean:86`, general in
`{k : ℕ} (hk : 3 ≤ k)`), and HDH1 additionally landed
`PeriodPair.EisensteinBridge.G_ofTau_eq` with identical mathematics (the only text
difference is `E` vs `ModularForm.E`, which `open ModularForm` reconciles). Three copies were
in prospect, so: **HDH4 must not declare the row** (its order now says so), and the second
copy is removed in the set's refactor round, after wave 3, when no module is mid-build.
Deleting a declared row costs `ok` count only — `missing` tracks declarations the module
*makes* that the wire cannot resolve, never rows it omits.

Note that the port's `PeriodPair.g₂_ofTau`/`g₃_ofTau` (`Discriminant.lean`) are **not**
duplicates of the pin's: they are stated against `π`-powers (`4π⁴/3`, `8π⁶/27`) while the
pin's are against `riemannZeta 4`/`riemannZeta 6`, so HDH1's `EisensteinBridge` rows are the
pin's text and stay.

**Wall time.** No declaration came near the 200 k cap and no `sorry`-stub probe was needed —
the 279-line `PointStabilizer` elaborates in 4.6 s including `chi_zpow_eq_one`. The only real
cost was first-build import cascades (`PlaceOfPointRamification` 42 s / 2,684 jobs,
`EisensteinBridge` 29 s / 3,797 jobs), i.e. olean loading, not proof.

### HDH3 — landed and reviewed 2026-12-06 (wave 1 complete)

`ModularCurve/RestrictAlongPt.lean` (new, 472 lines, 30 pin rows in the pin's two
namespaces): `22 ok, 0 mismatch, 0 missing, 0 own, 0 kw` on both wires (manager's re-run
confirms), `[propext, Classical.choice, Quot.sound]` on both headlines, build
`✔ [4437/4437] … (9.1 s)`, no `private` rows. Eight pin rows are imported rather than
transcribed: `Place.mem_restrictAlong_iff`, `CuspForm.LiNormSq.qParam_heckeDiag_smul`,
`JOneES.JOneESNorm.one_mem_strictPeriods`, `GAGAMeroFun.{map_coe_nhdsNE,
eventually_nhdsNE_coe_iff}`, `PlaceDictionaryAction.{coe_eq_zero_iff, eventually_ne_zero}`
(the last two only for the `qExpand` carrier; the `GL` forms are transcribed locally).

Two facts to carry forward. **First**, the order's premise that the two `restrict` rows
differ is *wrong* — the pin's two copies are identical (`[Γ'.HasDetPlusMinusOne]` in both),
so `dedup` reports 2 intra-module clusters / 13 lines over `restrict`/`coe_restrict`/
`isBoundedUnder_congr`; the two namespaces stay because two *other* rows really do differ by
carrier, and the merge is deferred to the refactor round. **Second**, the edit-loop cost is
dominated by olean loading: a probe importing the `Mathlib` umbrella costs ~100 s per
invocation, a probe with specific `FLTForHuman` imports ~9 s. That is logged as FR-0384 in
[../../logs/frictions.md](../../logs/frictions.md), and it is the reason HDH6's order says
to list specific imports and never copy the pin's `import Mathlib` line.

### HDH5 — landed and reviewed 2026-12-06 (wave 2, first half)

| module | lines | checker | axioms | dedup / dead |
|---|---:|---|---|---|
| `ModularCurve/OrbitStabilizer.lean` | 341 | 14 ok / 0 / 0 | `[propext, Classical.choice, Quot.sound]` | 0 / 0 |
| `ModularCurve/CardStabilizerRamification.lean` | 155 | 9 ok / 0 / 0 | same | 0 / 0 |
| `ModularCurve/RamificationEqCardStabilizer.lean` | 891 | 76 ok / 0 / 0 | same | 1 cluster / 3 lines (see below) |

Manager's own re-run: `check_port --force` → `99 ok, 0 mismatch, 0 missing, 0 own, 0 kw`;
`dedup.py` → 106 declarations, **1 cluster / 3 removable lines**; `move_dead.py --dry-run` →
**0 declarations** on all three.

**The dedup worked, and one row further than ordered.** The 18-row `Ws49.OrbitStab` block is
declared only in `OrbitStabilizer.lean`; the third module has 11 of the names at zero hits
and the other six as fully qualified uses. `negOne_mem_center` is not even declared there —
it is byte-identical to `FreeProductCrossed.neg_one_mem_center`
(`GroupTheory/FreeProductCrossed.lean:664`), so `OrbitStabilizer` declares 17 rows and imports
that one. That is why `RamificationEqCardStabilizer` is 891 lines against the pin's 1,115 and
the checker counts 76 rows against the pin's 95.

The single remaining cluster is `qL` ↔ `qL₁` (`RamificationEqCardStabilizer.lean:223/226`,
3 lines, same body): the pin declares both abbreviations and both are pinned rows, so it is
the pin's own structure, not port drift. Accepted.

**Order defect found and fixed.** HDH5's §6 named `dedup.py`/`move_dead.py` without their path
(the tools live at `tools/deps/`, i.e. `../tools/deps/` from `lean/`), and `move_dead.py`
additionally requires `--target` even for `--dry-run`; the worker reported both as
non-existent. Every order now carries the full invocation, and the manager ran both gates
above. This is the same class as FR-0383 and is folded into it.

**API drift absorbed in proof bodies only** (statements verbatim, checker 0 mismatch):
`one_mem_strictPeriods` via `Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem`;
`RatFunc.algebraMap_C` split into `algebraMap_C`/`algebraMap_eq_C`;
`RationalFunctionField.ord_X_sub_C` now takes the place explicitly; the deprecated
`ModularForm.coe_sub`/`sub_apply`/`smul_apply`/`IsGLPos.*`/`push_neg` family replaced by
`FunLike.*`/`push Not`. Two file-level linter switches keep the pin's `haveI` text verbatim.

**Wall time**: the dearest single declaration is `sum_ord_eq_finrankAlong` at ≈2.8 s (78-line
fibre/`Finsupp` block); the whole 891-line file elaborates in 25 s. Nothing approached the
200 k cap, so no `sorry`-stub probe was needed.

### HDH4 — landed and reviewed 2026-12-06 (wave 2 complete)

| module | lines | checker | axioms |
|---|---:|---|---|
| `ModularForms/Gamma0Separation.lean` | 425 | 20 ok / 0 / 0 | `[propext, Classical.choice, Quot.sound]` |
| `ModularForms/GammaHSeparation.lean` | 443 | 10 ok / 0 / 0 | same (all five headlines) |

Manager's own re-run: `check_port --force` → `30 ok, 0 mismatch, 0 missing`; `move_dead
--dry-run` → 0 declarations on both. The `G_ofTau_eq` amendment worked: the row is not
declared, and `PeriodPair.G_ofTau_eq` (or HDH1's copy) carries the proofs.

**Two findings worth keeping.**

1. `port_advise`'s `exists_scalar` "substitution" is **not** a binder-spelling variant:
   `ModularCurve.JSeparatesOrbits.exists_scalar` proves only the `(a, b)` half (five
   arguments), while the pin's four-conclusion statement also needs the two degenerate
   branches `a₁ = 0` (a cube-root-of-unity adjustment) and `b₁ = 0` (`1` or `I`). HDH4
   declared the pin's four-conclusion version as an extension. This is the recorded-negative
   instance of §2.2's warning that a shape-tier match is a pointer, not a verdict.
2. The `JMultiplicity` block of `ModularCurve/TateSlots/Invariants.lean` (the A₄/E₆
   elliptic-point classification: `natCard_stabilizer_I = 4`, `natCard_stabilizer_ρ = 6`,
   `orbit_trichotomy`, `natCard_stabilizer_eq_two`, the three `case_*` splits) turned out **not
   to be needed**: the pin's proof only splits on `E₄ τ = 0` / `E₆ τ = 0` and uses the single
   value-level fact `E₄³ − E₆² ≠ 0`. Worth knowing before anyone ports the trichotomy for
   this cone again.

`dedup --cross` reports the pin's own `restrict` / `restrict_apply` pair once per module
(8 + 6 lines): both `S_` files declare them, and `GammaHSeparation` imports
`Gamma0Separation`, so the merge is trivial — deferred, with the `G_ofTau_eq` and
`RestrictAlongPt` merges, to the set's single refactor round after wave 3 (§6, risk 9).

**Order defect found and fixed (again).** The worker's "dedup 0 clusters" was a *within-module*
reading; the cross-module reading is the one above. `dedup.py --cross` is the gate that
matters when a wave lands several modules of one subject.

**Wall time**: module elaboration is 1.0 s tactics + 1.6 s TC inference (Γ₀) and 0.8 + 1.0 s
(Γ_H); the expensive steps were `gamma0_le_conj` (three new private helpers so the `SL → GL`
matrix entry reduces behind a variable) and `exists_scalar`'s two degenerate branches. No cap
issue.

### HDH6 — landed and reviewed 2026-12-06 (wave 3: the target)

| module | lines | checker | axioms |
|---|---:|---|---|
| `ModularCurve/ComplexPlaceDictionaryOrbit.lean` | 212 | 10 ok / 0 / 0 | `[propext, Classical.choice, Quot.sound]` |
| `ModularCurve/HeckeDivHBarSinglePt.lean` | 1,331 | 106 ok / 0 / 0 | same |

Manager's own re-run: `check_port --force` → `116 ok, 0 mismatch, 0 missing, 0 own, 0 kw`;
`dedup` → 118 declarations, 0 clusters; `move_dead --dry-run` → 0 declarations.
`#print axioms ModularCurve.ComplexPlaceDictionaryOf.heckeDivHBar_single_pt` →
`[propext, Classical.choice, Quot.sound]`, no `sorryAx`.

The one `private` declaration in the target module is `pullbackAlong_single`, a three-line
`letI` bridge to the port's `Divisor.pullback_single` standing in for the pin's
`Divisor.pullbackAlong_single`, which the port's `Defs/Correspondence.lean` does not carry.
It is not a pin row, so `private` is what keeps `missing` at 0.

**The `port_advise` table, resolved.** Two pin rows are imported (`mem_restrictAlong_iff`
from `Defs/RestrictAlongAPI`, `coeffEmb_jq_eq` from `Defs/JqCoeff`); six are transcribed on
purpose: `restrict`/`coe_restrict` because `coe_restrict`'s statement writes `restrict` bare
while three co-imported namespaces carry that last name; `qL`/`qL_ne_zero` to avoid a second
public `qL` at the `GL` carrier; `continuous_coe` because the port's copy is `private`;
`le_SL` because the port's copy takes `Γ` implicit where the pin takes `Δ` explicit (the
checker's binder-position normalisation cannot reconcile an implicit/explicit flip); and two
`port_advise` "matches" were spurious (`gInfMat`/`gPrimeMat` against `AtkinLehnerDatum.mat`,
a different matrix).

**The real drift, for the playbook (§7).** `Matrix.SpecialLinearGroup` is a `def`
(`{A // A.det = 1}`), so `(⟨A, h⟩ : SL(2, ℤ))` elaborates at the `Subtype` and `rw` at
*implicit* transparency then refuses to see it as `SL(2, ℤ)`; every such site needed
`(show SL(2, ℤ) from ⟨A, h⟩)` or a direct `Gamma0_mem.mpr`. The same cause made
`Divisor.correspondence β α hβ hα` / `Place.fiberAlong β hβ` invisible once `β`/`α` were
local `set`s, because `HeckeBetaHBarIntegral`/`HeckeAlphaHBarIntegral` are `def`s; the fix is
the two definitionally-equal locals `hβi := hβ`, `hαi := hα`, which a local `def` makes
zeta-reducible.

**Wall time**: 20.4 s for the 1,331-line file, typeclass inference 10.5 s of it; two ~0.9 s
spikes over the level dictionary (`exists_complexPlaceDictionaryOf` at the head of `main`,
and the `FiniteIndex (Γ_H(M) ⊓ Γ₀(Mℓ))` search in `exists_pt_of_restrictAlong_beta`). Nothing
approached the 200 k cap, so no `sorry`-stub probe was needed.

### The set at landing

| metric | value |
|---|---:|
| pin `S_` nodes | 22 |
| pin raw lines | 5,008 |
| new/edited port lines | 5,265 (16 modules; the consumer is 176 more, outside the libraries) |
| `check_port`, 16 modules | **358 ok / 0 mismatch / 0 missing / 0 own / 0 kw** |
| axioms on every headline | `[propext, Classical.choice, Quot.sound]`, no `sorryAx` |
| `frontier --target heckeDivHBar_single_pt --include-leaves` | `needed 0 / 0` (both readings), cone 267 = F inside cone 267, target hops 0 |
| `dedup` on the 16 modules | 0 clusters outside the pin's own `mpow`/`qL₁`-style rows |
| `move_dead --dry-run` | 0 declarations on every module |
| consumer `spec/SetHDHConsumer.lean` | **0 errors** (four zones: `[orbit]`, `[stabilizer]`, `[division]`, `[target]`) |

### The dedup round, and the two merges that were refused

Run after HDH6, when nothing was mid-build.

* **Merged — `PeriodPair.G_ofTau_eq`.** `EisensteinBridge.lean` restated the row that
  `Discriminant.lean` already had (identical mathematics, `E` vs `ModularForm.E` text). It now
  imports it; `EisensteinBridge` declares three of the pin's four rows, the checker reads
  `3 ok / 0 / 0`, and its two dependents were rebuilt.
* **Merged — `RestrictAlongPt.restrict` / `coe_restrict` / `isBoundedUnder_congr`.** The two
  pin files' copies are textually identical, so `RestrictAlongPtQExpand` opens
  `RestrictAlongPtOfLe` instead of restating 13 lines; the module is `19 ok / 0 / 0` with
  **0 `dedup` clusters**, and `HeckeDivHBarSinglePt` (its dependent) was rebuilt.
* **Refused — `GammaHSeparation.restrict` / `restrict_apply`.** `dedup` reports them as a
  cross-module cluster by *name*, but the two are not the same statement: the pin's
  `Gamma0Separation` copy takes `(hle) (f)` and builds a `toSlashInvariantForm`, while the
  `GammaHDiamondSeparation` copy takes `(f) (h)`. Merging them would change the pin's text.
  This is §2.4's "verify at the call sites before deleting one", caught at the point of
  deletion rather than after.
* **Refused — the pin's own `mpow`/`qL₁`-style rows**: pinned declarations, not port drift.

### The two remaining cone nodes, parked rather than ported

With HDH6 landed, `needed` was 0 but `needed_literal` was still `2 nodes / 516 lines`:
`ModularCurve.PhiGen.PhiGenDescends.hasSum_cosetPoly_coeff` and
`ModularCurve.hasSum_jNum_qParam`. Both are already in the port — `ModularForms/PhiGenDescends.lean`
and `ModularForms/JqAnalyticModel.lean` carry their mathematics, the first inlined into its
consumer, the second inlined into `hasSum_jq_qParam` as its `hnum`/`hcoeff` steps — but neither
node's own rows are declared, so the name-based frontier still read them as demand. They are
**parked** in `Reserve/ModularForms/PortOwnedSpecPins.lean` with Entry 11 of
[TOPIC-interface-changes.md](../TOPIC-interface-changes.md) recording the pin shape, the port
shape and the covering declarations. `frontier` now reads `needed 0 / 0` on both lines.

### The consumer (`spec/SetHDHConsumer.lean`, 0 errors)

The set's integration instrument, outside every library, four zones:

* `[orbit]` — `pt_eq_pt_iff_gammaH` in both directions at `M = 1`, `H = ⊤`: a place equality
  *produces* the orbit witness, and an orbit witness reproduces the equality.
* `[stabilizer]` — the composition that matters: the `hsep` hypothesis of
  `two_mul_ramification_eq_card_stabilizer` **is** the forward direction of
  `pt_eq_pt_iff_gammaH`, so the theorem is instantiated at `Γ = Γ_H(M)` with no extra
  assumption (`card_stabilizer_dvd_two_mul_ramification` is read off the same data beside it).
* `[division]` — the division-values headline at `N = 1`, `H = ⊤` in hypothesis form (the
  `Fintype ↥⊤` instance is supplied by the caller), so the port's two independent routes to
  separating `Γ_H`-orbits sit side by side.
* `[target]` — the headline in both cases, and one `Finsupp`-level consequence: in the
  `ℓ ∣ M` case the operator's output has multiplicity at least one at
  `D.pt (heckeMatrix ℓ 0 • τ)`. That last one is what turns "the formula is a divisor
  identity" into a usable statement about the `Divisor` carrier.

Deleting any one of the sixteen modules makes the file fail to elaborate.

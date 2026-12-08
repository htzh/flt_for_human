# SET-DS1 — the five free rows of the unblocked shelf

**Status: landed 2026-12-08 — four orders, five rows, every module green and `sorry`-free.** This is the set [TOPIC-remainder-top-down](TOPIC-remainder-top-down.md)
§8.1 calls *the unblocked shelf*: the demand rows whose premises are all in the tree and which cite
neither the prunable subject as a proof route nor the `XMult` column. It is what is left of that shelf
after the six SET-AF131 rows and the six Abel–Jacobi consumers landed. Nothing here opens, prices or
needs either wall.

The read, the definitions, the promotions and the homes are the manager's; the proof bodies are the
orders'. Section §7 fixes the gates.

## 0. The read

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json > build/ds_shelf_now.json
```

The demand is now **51 rows / 31,345 lines** (it was 58 / 32,895 on the pin reading of
TOPIC-remainder-top-down §1): the seven rows the Abel–Jacobi consumers took are gone from the shelf.
The ready list is **five rows / 2,300**, its withheld block is the one `817` row (the ℍ engine,
`lean/tmp/wo-cstar/h117/REVIEW.md`), and its leaves block is the two `TateCurve` rows — the `XMult`
column, **excluded from this set by the reviewer's instruction**. So the set is exactly the ready
list, all five rows, and nothing is left on the shelf afterwards.

| silo | row | what it is |
|---:|---|---|
| 767 | `ModularCurve.exists_injective_ringHom_adjoin_heckeDiamondGenBar_cuspForm` | the Hecke–diamond algebra of `J₁(M)` embeds in `End_ℂ S₂(Γ₁(M))`, intertwining `T_ℓ` with `heckeTLinOne` and `⟨d⟩` with `diamondLinOne` |
| 656 | `AlgebraicCurve.Pic0.exists_antisymmWeilPairing` | the Weil pairing `e_n` on `Pic⁰[n]` with its nine axioms: `μ_n`-valued, biadditive, non-degenerate both sides, `e_n(mx,my) = e_{nm}(x,y)^m`, semilinear-equivariant, adjoint for correspondences, antisymmetric |
| 441 | `ModularCurve.reductionQExpModL_gammaH_smul_of_isFrobeniusAt` | arithmetic Frobenius at `A ∣ ℓ` reduces to the geometric Frobenius push-forward on `J_H` (Deuring/Serre–Tate compatibility) |
| 254 | `ModularCurve.JOne.exists_finiteDimensional_smul_eq_self_of_torsion` | the `n`-torsion of `J₁(M)` is fixed pointwise by the absolute Galois group of a number field |
| 182 | `ModularCurve.reductionQExpModL_gammaH_smul_eq_self_of_mem_inertiaSubgroupIn` | inertia at `A` acts trivially on the reduction of `J_H` |

441 and 182 are one story (2 declarations of shared prelude, see §2.2) and one order.

## 1. The definition layer is closed but for one lemma

Measured the way TOPIC-remainder-top-down §9.2 prescribes — the identifiers each pin `S_` file
*uses* that are declared in a pin `Definitions/Def_*.lean` and have no port declaration — over the
`Definitions` imports of the five files:

| row | `Definitions` imports | used-and-absent |
|---|---|---|
| 767 | `Def_ModularCurve_X1HeckeModule`, `Def_CuspForm_Gamma1HeckeOperators`, `Def_ModularCurve_HeckeDifferential`, `Def_AlgebraicCurve_RegularDifferentials`, `Def_AlgebraicCurve_IsCurveOver`, `Def_FLTPrelim_Modularity` | **none** |
| 656 | `Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial`, `Def_AlgebraicCurve_Correspondence`, `Def_AlgebraicCurve_BaseChangeGalois`, `Def_AlgebraicCurve_IsCurveOver` | **`DivisorialWeilPairingData.pair_pow_eq_one`** |
| 441 | `Def_ModularCurve_QExpReductionModL`, `Def_ModularCurve_QExpFrobeniusModL`, `Def_ModularCurve_XH`, `Def_EllipticCurve_FrobeniusTrace`, `Def_AlgebraicCurve_IsCurveOver` | **none** |
| 182 | same minus `QExpFrobeniusModL` | **none** |
| 254 | `Def_ModularCurve_X1`, `Def_AlgebraicCurve_DivisorClassGroup`, `Def_AlgebraicCurve_IsCurveOver` | **none** |

`pair_pow_eq_one` is the pin's `d.pairing ^ n = 1` off Weil reciprocity; the port's
`AlgebraicCurve/Defs/WeilDatum.lean` and `Pic0/{WeilPairing,DivisorialPairing}.lean` carry every
other `DivisorialWeilPairingData` row (`pair_ne_zero`, `pair_add_left/right`, `pair_zero_left/right`,
`pair_swap_eq_inv`, `pair_mul_pair_swap`, `toChar`, `toHom`) but not this one, whose pin proof runs
through the two `evalFun_*_pow` conjugates that the port does not have either. It is order A's to
write, wired by the `Def_` file (§3, A).

The rest of the `Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial` tail — `Perfect`,
`toWeilPairingData`, `ExistsPerfectDivisorialWeilPairing`,
`nonempty_weilPairingData_of_existsPerfectDivisorialWeilPairing`, `WeilDatum.galSmul` and its four
lemmas, the four `Place.*_smul` rows — is **not used by any of the five `S_` files** (`grep` over the
five: 0 hits). It is the pin's other packaging of the same subject, not this set's gate; the port
reaches non-degeneracy by the landed `DivisorialWeilPairingData.toHom_injective_of_divisible`
(`Pic0/DivisorialPairing.lean`, the row SET-AF112's G12 work delivered).

## 2. The price

`port_advise --with-defs` over the five nodes (`build/set_ds1_advise.json`) and `port_plan` on it:

| quantity | read |
|---|---:|
| raw `S_` lines | 2,300 |
| declaration lines | 2,128 |
| of which duplicate copies | 47 |
| boilerplate (imports/attrs/p2m) | 172 |
| distinct declaration groups | 155 |
| once-cost after dedup | 2,081 |
| already in the port (vetted, tier 1) | 94 |
| **net new math lines** | **1,987** |
| substitutions over the whole target set | 295 trusted / 19 suspect |

The definition modules are ports of surfaces the tree holds: 314 of the 509 target declarations
already have their statement in the port (≈2,450 lines), so no `Definitions` wave is in this set.

### 2.1 The pin's public surface is the order's surface

Every declaration of the five `S_` files is **public** in the pin (no `private` and no `scoped` in any
of the 163 rows), and they sit under pipeline-label namespaces (`R1G1COT`, `A1G1COT`,
`QExpFrobRed`, `QExpInertRed`, `A2JOneLevel`). The port's rule is unchanged: the last name is
the API, the namespace is the port's (`check_port` matches on the last name, dropping part and stage
labels), and `check_port` cannot see an omission — **`scaffold_audit` is the completeness gate** for
each module, not a `1 ok` reading.

### 2.2 Two rows, one prelude

441 and 182 share three declarations (`FL`, `coeffMap_subtype_coeffMap`, `mapDomain_eq_zero_of_const`
— 5 + 6 + 17 lines). They are the same subject and go in one module (§3, C): written once, at the
pin's names.

## 3. The orders, and why each home is where it is

Four orders, pairwise disjoint in files; only the build lock is shared. Each home is a **new** module
above all of its premises, so no order edits an existing module (the one exception is the promotion
wave, §4, which the manager does before dispatch).

| order | rows | home (new) | imports above |
|---|---|---|---|
| **A** | 656 | `AlgebraicCurve/Pic0/WeilPairingAxioms.lean` | `Pic0/{DivisorialPairing,DivisibilityGeneral}`, `Place/{OrderArithmetic,EvalAtNorm,DegreeOne,ConstantFieldExtension}`, `IsCurveOver/Transcendental`, `Defs/{SemilinearAut,Correspondence,IsCurveOver}`, `WeilExchange/WeilReciprocity` |
| **B** | 767 | `ModularCurve/X1/HeckeDiamondCuspForm.lean` | `ModularCurve/X1/{RegularDifferentialsCuspForm,HeckeModule,HeckeCorrespondence,DiamondCorrespondence,HeckeCommute,CoeffMap}`, `ModularCurve/{HeckeDiamondCommute,QExpansionDifferentialLift}`, `ModularForms/{Defs/Gamma1HeckeOperators,Defs/HeckeRepresentatives,Level/Diamond,HeckeTLinOneQCoeff}`, `AlgebraicCurve/Pic0/CorrespondenceFaithful`, `AlgebraicCurve/Differential/FreeAlgebraLift` |
| **C** | 441, 182 | `ModularCurve/Reduction/JHGalois.lean` | `ModularCurve/Reduction/QExpModL`, `ModularCurve/{ConstantReductionQExp}`, `ModularCurve/Frobenius/{Defs,QExpModL}`, `ModularCurve/Defs/{QExpReductionModL,QExpValuationReduction}`, `ModularCurve/XH/{FunctionField,HeckeInputs}`, `AlgebraicCurve/IsCurveOver/Transcendental`, `AlgebraicCurve/Pic0/DivisibilityGeneral` |
| **D** | 254 | `ModularCurve/X1/TorsionDefinedOver.lean` | `ModularCurve/{TateModuleFiniteness}`, `ModularCurve/X1/{Pic0Correspondence,FunctionField,FunctionFieldIsAlgClosed}`, `AlgebraicCurve/Pic0/{FiniteTorsion,Divisibility}`, `AlgebraicCurve/IsCurveOver/Transcendental` |

The import direction was checked on the port's own graph, not only before writing
(`lean/tmp/ds1/homes_audit.py`: 34 premise edges over the five rows). It found **three premise
modules missing from order B's import list** — `CorrespondenceFaithful`, `Differential/FreeAlgebraLift`
(the cotangent-faithfulness pair) and `Forms/HeckeTLinOneQCoeff` (`CuspForm.qCoeff_heckeTLinOne`) —
and they were added before the order's first edit; A, C and D read clean. Run the script again on
the landed tree (§7).

Why these are homes and not insertions: `Pic0/WeilPairing.lean` (911 L, the divisorial datum and
`toHom`) and `Pic0/DivisorialPairing.lean` (542 L, `toHom_injective_of_divisible`) are hubs of the
`Pic0` layer A stands *above*; `X1/HeckeModule.lean` (622 L) is the ported `Def_` module B stands
above; `Reduction/QExpModL.lean` is the reduction-*inputs* module and C's subject is the *action*.
Each new module imports its premises and nothing imports it yet, so every order is cascade-free
except for its own build.

### 3.1 The substitutions each order must import, not re-prove

`port_advise` finds these already in the tree at the pin's statement (or a binder variant of it):

* **A**: `ratFuncAlgebra` is `AlgebraicCurve.ratFuncAlgebra` (`DivisorPlaceReduction.lean`, binder
  spelling); the rest of A's 36 declarations is new.
* **B**: `T_mem_inf`, `T_mem`, `one_mem_strictPeriods`, `separableAlong_algEquiv`, `cusp_holo`,
  `cusp_periodic`, `cusp_bdd`, `cusp_ext_of_qCoeff` (8 declarations, byte-identical, in
  `X1/HeckeCommute.lean`, `Elliptic/PeriodPair/InvariantsTorsion.lean`,
  `ModularForms/{PrimitiveFormSlash,Analytic/HeckeEigenvalueConj}.lean`,
  `LanglandsTunnell/WeightOneLiftQCoeffConverse.lean`, `AlgebraicCurve/Differential/AutTrace.lean`).
* **C**: `coeffMap_mem_qExpFunctionFieldC`, `FL`, `coeffMap_intSeriesC`,
  `degree_eq_zero_of_mem_principal` — all four exist only `private` today and are promoted in §4;
  `coeffMap_qExpand'` is the already-public `coeffMap_qExpand` (`Defs/Laurent.lean`);
  `deg_restrictAlong_mul_inertiaDegAlong` is `AlgebraicCurve.Place.deg_restrictAlong_mul_inertiaDegAlong`
  (`WeierstrassCurve/Isogeny/ConditionalCurrency.lean`, binder variant).
* **D**: `isCurveOver_x1FunctionFieldBar`, `exists_transcendental_finiteDimensional_x1FunctionFieldBar`
  (`ModularCurve/TateModuleFiniteness.lean`, byte-identical), `T_mem_Gamma1`
  (`X1/FunctionFieldIsAlgClosed.lean`).

## 4. The manager's ground work (done before dispatch)

1. **Five statements scaffolded** in the four new modules, bodies `sorry`, each `check_port --force`
   reading `1 ok / 0 mismatch` (A, B, D) or `2 ok / 0 mismatch` (C), statement frozen at the
   `Theorems/` wrapper's binders; the work order says do not touch it.
2. **One checker marker**, for the one row A declares that is not on its `S_`-file wire:
   `AlgebraicCurve.DivisorialWeilPairingData.pair_pow_eq_one` ← the pin's
   `Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial.lean:643` (§1).
3. **No promotion, and why.** `port_advise` reports four of the rows' own public declarations as
   present in the port only `private` — `FL` and `coeffMap_intSeriesC`
   (`Defs/QExpValuationReduction.lean`), `coeffMap_mem_qExpFunctionFieldC`
   (`Frobenius/QExpModL.lean`), `degree_eq_zero_of_mem_principal`
   (`Pic0/DivisibilityGeneral.lean`). All four are declared **by the pin's own `S_` file**, so they
   are the row's public surface and are transcribed with it (playbook §2.3, a node is ported whole);
   the port's `private` copies are copies of the *general* block of
   `Definitions/Def_ModularCurve_QExpCoeffSemilinearAut.lean` (35 declarations / 271 lines), which
   has no port home yet. Homing that module and retiring the private copies is a definition-layer
   set, registered in [../../CARRY-FORWARD.md](../../CARRY-FORWARD.md); promoting into a legacy
   tier-1 module here would be a migration of that module (its own wire, its `PORT_FILES` row), a
   different and larger touch than this set needs.
4. **Nothing else.** No hub edit, no `Definitions` module, no `set_option`.

## 5. What the set does not do

* **The two `TateCurve` leaves** (`point_mul_eq_add_of_norm_le_one`, 471;
  `…_of_norm_eq_one`, 247) — the `XMult` column, excluded by the reviewer. Nothing here cites them.
* **`817`** (`exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf`)
  — withheld from the ready list by the FR-0044 guard (its premise
  `ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH` is the ℍ-engine row
  still in `lean/tmp/wo-cstar/h117/REVIEW.md`).
* **The `XMult`-held rows.** 441 and 182 are cited by `frobeniusQuadratic_tateModule_{jH,jOne}`,
  which are `XMult` rows: this set takes the *free* rows under them, not the Tate-module assembly.
* **The head.** After this set the residual chain `291 ← 271 ← 455 ← 319 ← 727` is untouched, and
  the `727` assembly's genus/ord-census premises are not in this set.

## 6. The orders

Each order is its own file in `lean/tmp/ds1/`, and each carries the build discipline block. A summary:

| order | rows | decls on the wire | raw `S_` lines |
|---|---|---:|---:|
| A | 656 | 36 (`S_`) + 1 (`Def_`) | 656 |
| B | 767 | 80 (`S_`) | 767 |
| C | 441 + 182 | 23 + 7 (`S_`) | 441 + 182 |
| D | 254 | 17 (`S_`) | 254 |

The set's net new math lines are the measured **1,987** of §2; per order the silo is the proxy, and
each order's own advise run re-prices it (§5 of the scoping recipe).

## 7. The gates, per order

1. `python3 spec/check_port.py --force <module>` — **0 mismatch, 0 missing**, every declaration `ok`
   (or a `pin:`/`own:` row in `spec/decl_markers.tsv`, which the manager writes);
   `python3 tools/deps/scaffold_audit.py <module>` — **no missing row** (the omission gate, §2.1).
2. `#print axioms` on every headline → `[propext, Classical.choice, Quot.sound]`, no `sorryAx`.
3. The module's own `lake build` under `flock`/`timeout 110`, zero warnings, no `sorry`.
4. `dedup.py` / `move_dead.py` on the module; a `private` engine shared with another module is a
   promotion candidate, reported, not worked around.
5. The edit loop at the project's 200,000-heartbeat cap; a declaration that will not fit is diagnosed
   with the playbook's two probes and *fixed*, never given a `set_option maxHeartbeats`.
6. No `lake build` of the tree, no dependent builds, no polling the manager.

## 8. Reproducing this note

From the repo root (`tools/deps` for the first, `lean/` for the last):

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json > build/ds_shelf_now.json
python3 port_advise.py --nodes ModularCurve.exists_injective_ringHom_adjoin_heckeDiamondGenBar_cuspForm \
  --nodes AlgebraicCurve.Pic0.exists_antisymmWeilPairing \
  --nodes ModularCurve.reductionQExpModL_gammaH_smul_of_isFrobeniusAt \
  --nodes ModularCurve.JOne.exists_finiteDimensional_smul_eq_self_of_torsion \
  --nodes ModularCurve.reductionQExpModL_gammaH_smul_eq_self_of_mem_inertiaSubgroupIn \
  --with-defs --json build/set_ds1_advise.json
python3 port_plan.py --json build/set_ds1_advise.json
python3 scaffold_audit.py ../../lean/FLTForHuman/<Module>.lean
```

The definition gate of §1 is `lean/tmp/ds1/gate.py` (`python3 lean/tmp/ds1/gate.py <S_ file> <Def_ files…>`):
it reads the pin's declaration corpus, keeps the declarations of the `Def_` modules the `S_` file
*textually uses*, and reports the ones no port declaration covers.

## 9. The landing

Four modules, five rows, all `sorry`-free, axiom-clean and checker-green. The review numbers are the
manager's own re-runs on the landed text (not the orders' self-reports):

| order | row(s) | module | lines | on the wire | `check_port` | `scaffold_audit` | build | axioms |
|---|---|---|---:|---:|---|---|---|---|
| A | 656 | `AlgebraicCurve/Pic0/WeilPairingAxioms.lean` | 839 | 38 | 38 ok / 0 / 0 | complete | silent 13 s | clean |
| B | 767 | `ModularCurve/X1/HeckeDiamondCuspForm.lean` | 786 | 81 | 81 ok / 0 / 0 | complete | silent 26 s | clean |
| C | 441 + 182 | `ModularCurve/Reduction/JHGalois.lean` | 681 | 26 (+1 `private`) | 26 ok / 0 / 0 | complete | silent 24 s | clean |
| D | 254 | `ModularCurve/X1/TorsionDefinedOver.lean` | 294 | 18 | 18 ok / 0 / 0 | complete | silent 12 s | clean |

"Clean" axioms = `[propext, Classical.choice, Quot.sound]` on every headline and on B's `solution`.
`dedup.py --within` reads 0 clusters for C and D and two pin-pattern clusters each for A
(`solution`/headline, the pin's `main`↔`solution` pair; and the two `coe_class*_levelDown` rows) and
B (`hin_hecke`/`h0`/`hα`/`hβ`/`hFIβ` and `hFI`/`hNF`, the pin's destructuring rows on the required
public surface). `move_dead.py --dry-run` reads 0 declarations / 0 lines on all four.

Six deviations from the pin's proof text are carried, none statement-level:

1. **B's `solution`** — the pin's own 3.2 M-heartbeat site; the unifier was comparing two large
   instance spines at a metavariable-headed type. Fixed by *naming the type* (the faithful-representation
   device gets `have hall : ∃ ρ : …` first), 200 k cap, no `set_option`.
2. **C's Frobenius `main`** — the pin's 3.2 M is *not* the residue-field chain but the elimination of
   the `QExpFrobeniusInputsModL` existential, whose fields carry `letI := algebraAlong` arguments, so
   each unfolding re-checks them; carved into `private theorem main_step` (its own budget) and the
   pin's goal-scanning `set … with` became `let …`.
3. **C's `deg_restrictAlong_mul_inertiaDegAlong`** is not restated: it *is*
   `AlgebraicCurve.Place.deg_restrictAlong_mul_inertiaDegAlong`
   (`WeierstrassCurve/Isogeny/ConditionalCurrency.lean`), imported — one home; `scaffold_audit` counts
   it as satisfied by the import closure.
4. **A's `eq_zero_of_forall_pair_eq_one`** — `rw [map_zero]` at a `Pic0`-quotient goal is
   kernel-ill-typed (an `AddSubmonoidClass` instance where the `Subgroup.Normal` one is expected, a
   pre-existing port defect reachable only through that motive); the landed proof compares the two
   characters pointwise and concludes by `AddChar.ext`.
5. **The pin's `haveI`/`letI`** are the port's `have`/`let` throughout (the `linter.style.haveILetI`
   is on; a plain local hypothesis of a class type is an instance candidate), and the pin's deprecated
   spellings (`dif_pos`/`if_neg`/`push_neg`/`Set.mem_setOf_eq`/`TensorProduct.induction_on`) take the
   v4.34 names. No `set_option` is used anywhere.
6. **Structural**: the pins' pipeline labels (`R1G1COT`, `QExpFrobRed`, `QExpInertRed`, `A2JOneLevel`)
   become subject namespaces; the pin's `attribute [-instance]`/`[-simp]` walls are not transcribed.

### 9.1 What the set bought

The shelf re-read (§0's command, same day):

| before | after |
|---|---|
| demand **51 rows / 31,345** | **46 rows / 29,045** |
| ready shelf **5 rows / 2,300** | **1 row / 926** |
| `AlgebraicCurve` in the demand: 1 row / 656 | **gone** — no `AlgebraicCurve` row is left in the D–S demand |

One row **became ready because of the set**:
`ModularCurve.exists_diamondFrobeniusSimilitudePairing_rationalTateModule_jH` (926), whose premises
are `AlgebraicCurve.Pic0.exists_antisymmWeilPairing` (order A) and the XMult-free rational Tate-module
machinery. The withheld block is still `817` alone, and the leaves block is still the two `TateCurve`
rows.

### 9.2 The frictions this set produced

Recorded in [../../logs/frictions.md](../../logs/frictions.md): `FR-0404` (the coarse `Definitions`
gate over-counts by an order of magnitude: 23 "absent" instead of 1), `FR-0405` (`port_advise`'s
`drags` section reads 0 helpers for every file), `FR-0406` (three tool CLIs that fail on the obvious
spelling), `FR-0407` (a `timeout`-killed `lake build` deletes `.olean` targets in the shared cone and
Lake then reports them up to date), `FR-0408` (`LEAN_NUM_THREADS=4` and one build at a time — the
single-command repair of 5,328 jobs that ended a 40-minute olean-churn loop), `FR-0409` (the
`rw [map_zero]` instance hazard above).

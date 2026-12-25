# SET-DS2 — the diamond–Frobenius similitude pairing on the rational Tate module of `J_H`

**Status: landed 2026-12-08 — one order, one row, one module, `sorry`-free.** This is the 926-line
ready row that [SET-DS1](SET-DS1.md) left as the whole ready shelf of the unblocked half. The read,
the definition-layer gate and the one scaffold are the manager's; the proof body is the order's.
Section §5 fixes the gates.

## 0. The read

The canonical D–S reading (`frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json`)
before the port:

| quantity | before |
|---|---:|
| demand (needed) | 45 rows / 28,228 lines |
| ready shelf | 2 rows: this row (926) and `exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf` (302) |
| leaves block | the two `TateCurve` rows (471 / 247) |

The target was
`ModularCurve.exists_diamondFrobeniusSimilitudePairing_rationalTateModule_jH` (926 silo lines,
59 declarations on the pin's `S_` wire, two scoped instances, and the `Theorems/` wrapper). Its
premises all landed: the Weil-pairing axioms, the Fricke involution, `Pic⁰` divisibility, the
`q`-expansion function-field presentation, Hecke/diamond/operator dictionary and the Tate module.
The frontier's own target read was one needed node (this row) with 11 premises and no pruned
premise.

## 1. The definition layer is closed

Measured with the `tmp/ds1/gate.py` rule over the pin `S_` file's `Definitions/` imports
(`Def_ModularCurve_XHOperators`, `Def_EllipticCurve_FrobeniusTrace`,
`Def_AlgebraicCurve_IsCurveOver`): **0 declarations used by the `S_` file are missing from the
port**. No definition wave is in this set.

## 2. The price

`port_advise --nodes ModularCurve.exists_diamondFrobeniusSimilitudePairing_rationalTateModule_jH
--with-defs` (JSON in `lean/tmp/ds2/advise.json`) and `port_plan` over it:

| quantity | read |
|---|---:|
| raw `S_` lines | 926 |
| declaration lines | 891 |
| boilerplate (imports/attrs/p2m) | 35 |
| distinct declaration groups | 59 |
| once-cost after dedup | 891 |
| already in the port (vetted) | 35 |
| **net new math lines** | **856** |
| substitutions | 24 trusted / 1 suspect |

The 25 substitutions are 23 byte-identical rows from the two `Definitions/` modules plus two
binder-spelling copies (`T_mem_inf`, `transcendental_map`). Four more names are already defined
in the port with a different binder skeleton (`finiteAlong_of_hom`, `charZero_bot`,
`finiteAlong_of_finiteDimensional_adjoin`, `T_mem_inf`); the five helpers live in
`ModularCurve/XH/HeckeInputs.lean` as `ModularCurve.HeckeInputsHAll.*` and are reused, not
re-proved.

## 3. The home and the order

New module **`lean/FLTForHuman/ModularCurve/TateModule/SimilitudePairing.lean`**, namespace
`ModularCurve.SimilitudePairing` (nested `LevelPairing`), headline
`ModularCurve.exists_diamondFrobeniusSimilitudePairing_rationalTateModule_jH`. The pin file's
generic engine (`SimilitudeEngineH`: root tower, `LevelPairing`, `assembleH`) and its `J_H(M)`
specialization (`KSimJH`: presentation, adjointness, twist data, `simil`, `core`) are one
mathematical story and stay together in this module; the pin's generated grouping tokens are
dropped, its last names kept.

One order (work order in untracked `lean/tmp/ds2/WO-SIM1-similitude-pairing.md`), 53 wire
declarations plus the two scoped instances; the five helper rows are imported from
`HeckeInputsHAll`, and the pin `solution` is folded into the wrapper headline name. The headline
statement was scaffolded and checker-frozen before dispatch (`1 ok / 0 mismatch`).

## 4. What landed

| item | reading |
|---|---|
| module | `ModularCurve/TateModule/SimilitudePairing.lean`, **926 lines** |
| wire declarations | **54 ok** in `check_port` (53 internal + the headline) |
| scoped instances | 2, one-line aliases of `HeckeInputsHAll.gammaH_finiteIndex` / `gammaH_inf_finiteIndex` |
| private helpers | 3, carved for elaboration budget (`twist_data_frob`, `twist_data_DG`, `twist_data_WG`) |
| definition gate | **0 missing** |
| `check_port --force` | **54 ok, 0 mismatch, 0 missing, 0 own, 0 kw** |
| `scaffold_audit` | **complete** — 60 pin public declarations, 57 port declarations, 6 satisfied by import closure |
| `#print axioms` | headline, `core`, `assembleH`: `[propext, Classical.choice, Quot.sound]` only |
| `dedup.py --within ModularCurve/TateModule/SimilitudePairing` | **0 duplicate clusters**, removable 0 lines |
| `move_dead.py --dry-run` | **0 declarations, 0 lines** |
| module build | `LEAN_NUM_THREADS=3 timeout 110 flock /tmp/flt.lock lake build FLTForHuman.ModularCurve.TateModule.SimilitudePairing` — `Build completed successfully (4755 jobs)`, target built in 27 s, no target warnings; edit loop silent at 200 000 |

The pin's `set_option maxHeartbeats 1600000`, its `attribute [-instance]` / `[-simp]` walls and
its `p2m_reactivate` lines are not transcribed; the module carries only
`set_option autoImplicit false`.

### 4.1 Deviations from the pin proofs (statements unchanged)

1. Added the specific import `Mathlib.LinearAlgebra.BilinearForm.TensorProduct` for
   `LinearMap.BilinForm.baseChange` / `baseChange_tmul` (FR-0417).
2. Replaced deprecated `dif_pos` with `dite_eq_left` and `TensorProduct.induction_on` with
   `TensorProduct.inductionOn`.
3. Used the five `HeckeInputsHAll` helpers rather than re-proving the pin's copied prelude.
4. `assembleH`: `TateModule.rep` applied to `f : J →+ J` is only defeq (not implicit-transparency
   defeq) to `AddMonoid.End J` in v4.34, so the `rw [TateModule.rep_apply]` became a `change` to
   the pointwise `f (x k)` form (FR-0418).
5. `twist_data` / `simil`: replaced `obtain` over the large existential goal with `.choose` /
   `.choose_spec` projections and carved the three clauses of `twist_data` into the three private
   helpers, because `obtain` at the 200 000-heartbeat edit cap exhausted the budget (FR-0419);
   no heartbeat option was added.
6. Proof-level `haveI` became `have` where the linter advised (the goals are propositions).

## 5. The gates

1. `cd lean && python3 spec/check_port.py --force FLTForHuman/ModularCurve/TateModule/SimilitudePairing.lean`
   → 54 ok / 0 mismatch / 0 missing / 0 own.
2. From `tools/deps`: `python3 scaffold_audit.py ../../lean/FLTForHuman/ModularCurve/TateModule/SimilitudePairing.lean`
   → complete.
3. `#print axioms` on the headline (and `core`, `assembleH`) → clean, no `sorryAx`.
4. From `tools/deps`: `dedup.py --within ModularCurve/TateModule/SimilitudePairing` and
   `move_dead.py --dry-run --source ../../lean/FLTForHuman/ModularCurve/TateModule/SimilitudePairing.lean`
   → clean.
5. The module's own locked build, zero warnings, no `sorry`, no `set_option maxHeartbeats`, no
   `attribute [-instance]` walls, no `p2m_*` lines, no generated grouping tokens.

## 6. The re-read and the next shelf

After the port the same D–S command reads:

| quantity | after |
|---|---:|
| demand (needed) | **44 rows / 27,302 lines** |
| ready shelf | **2 rows**: `ModularCurve.diamond_mul_coordDet_eq_of_basis_rationalTateModule_jH` (420) and `ModularCurve.exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf` (302) |
| leaves block | the two `TateCurve` rows (471 / 247), unchanged |

The landed row was the only ready row of the unblocked shelf before this set; the next ready row
`diamond_mul_coordDet_eq_of_basis_rationalTateModule_jH` became ready once its premise landed.
The other ready row was already on the shelf. The `817` branch and the two `TateCurve` leaves
remain outside this set.

## 7. Reproducing this note

From the repo root:

```bash
python3 tools/deps/frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json
python3 tools/deps/port_advise.py --nodes ModularCurve.exists_diamondFrobeniusSimilitudePairing_rationalTateModule_jH --with-defs --json lean/tmp/ds2/advise.json
python3 tools/deps/port_plan.py --json lean/tmp/ds2/advise.json
```

From `lean/`:

```bash
python3 spec/check_port.py --force FLTForHuman/ModularCurve/TateModule/SimilitudePairing.lean
LEAN_NUM_THREADS=3 timeout 110 flock /tmp/flt.lock lake build FLTForHuman.ModularCurve.TateModule.SimilitudePairing
```

From `tools/deps/`:

```bash
python3 scaffold_audit.py ../../lean/FLTForHuman/ModularCurve/TateModule/SimilitudePairing.lean
python3 dedup.py --within ModularCurve/TateModule/SimilitudePairing
python3 move_dead.py --dry-run --source ../../lean/FLTForHuman/ModularCurve/TateModule/SimilitudePairing.lean --target ../../lean/Reserve/ModularCurve/TateModuleSimilitudePairingDead.lean
```

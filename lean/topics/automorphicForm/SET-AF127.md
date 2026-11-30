# SET-AF127 — the Rankin–Selberg test data, its `L`-function, and the end of the AF block

**Status: landed (2026-11-30) — three orders, four new modules, five rows, every gate green.  The AF
block is closed: the namespace has no unported node left.** The last set of the
AF column in the D–S cone, scoped per
[../deligneSerre/TOPIC-scoping-a-ds-set.md](../deligneSerre/TOPIC-scoping-a-ds-set.md) with
`--include-leaves`. It takes the **whole remaining AF demand** — the Rankin–Selberg family — and closes
the block: after it the AF namespace has no unported node left.

| # | order | rows | pin lines | modules |
|---|---|---:|---:|---|
| A | the Rankin–Selberg test data and the analyticity of the `S`-part integral | 1 | 1,441 | `Adelic/RankinSelbergTestData.lean` (new) |
| B | the Euler product of the test data, and the coefficient growth of the `L`-series | 2 | 851 | `Adelic/RankinSelbergTestDataProduct.lean` (new) + `Adelic/RankinSelbergCoefficientGrowth.lean` (new) |
| C | the `L`-function's meromorphic continuation, its pole at `1`, and its Euler product | 2 | 589 | `Adelic/RankinSelbergMeromorphic.lean` (new) |
| **total** | | **5** | **2,881** | 4 new modules |

The five form a **linear chain** (A → B → C → B's growth module), which the scaffolds make concurrent:
each row's proof needs only its predecessor's *statement*.

## 0. The read

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json > build/shelf27.json
python3 frontier.py --ds --ready --include-leaves --selfcheck
```

| figure | value |
|---|---:|
| `needed [F terminal]` | **94 / 52,368** |
| frontier (union) | 2,351 / 1,080,662 |
| F inside the cone | 1,996 / 926,105 |
| ready rows, all namespaces | **4 / 1,556** |
| leaves, all namespaces | **4 / 1,635** |
| withheld by the FR-0044 guard | 6 / 1,970 |
| cone / avoided | 2,103 / 982,173 · **140 / 74,620** |
| `needed_literal` | 107 / 56,068 |

**The AF block is exactly five nodes / 2,881 lines** (`--list`, per-node `S_` lines and need counts):

| node (prefixes dropped) | silo | need | `S_` lines | disposition |
|---|---:|---:|---:|---|
| `RankinSelberg.exists_testData_sPartIntegral_self_analyticOnNhd_re_pos` | 1,441 | **1 (ready)** | 1,441 | **A** |
| `RankinSelberg.exists_testData_analyticOnNhd_sub_one_half_mul_peterssonIntegral_and_hasProd_rsEulerPoly_self` | 2,011 | 2 | 570 | **B** |
| `exists_finset_lt_one_meromorphicOn_meromorphicOrderAt_one_eq_neg_one_analyticAt_hasProd_rsEulerPoly_self` | 2,385 | 3 | 374 | **C** |
| `exists_finset_forall_lt_one_meromorphicOn_meromorphicOrderAt_one_eq_neg_one_analyticAt_hasProd_rsEulerPoly_self` | 2,600 | 4 | 215 | **C** |
| `exists_tsum_norm_a_sq_mul_rpow_absNorm_le_log_of_isArithGenuineCuspRealizable` | 2,881 | 5 | 281 | **B** |

`--selfcheck` reads **INCONSISTENT** with the same **21** `source node not covered by the name scan`
lines as SET-AF126 (the MD-005 phi family, MD-007, `M4aTorus.completedRayL_fe`,
`ModularCurve.JOne.degeneracyPullbackInputs`, `ModularCurve.FullLevel.laurentBaseChange_gamma0_le_fieldBar`,
`AlgebraicCurve.Annulus.abv_evalAt_…`, the two `ModularPolynomialData.*`, and
`ModularForm.heckeU_add_smul_slash_heckeDiagMatrix_slash_of_mem_Gamma0`). None of them is a premise of a
row this set cuts — `tmp/af127/premcheck.py` walks every one of the five rows' premises and finds the
only unported ones are the five themselves.

**The five rows' closure is the five rows.** Measured with `tmp/af127/premcheck.py` (premise by
statement through the checker's own `PortIndex`), not one external premise is missing: the big row has
**51 premises over 42 port modules**, and 28 of the 32 pin-public declarations on its wire are already
satisfied by that import closure — the definition layer is fully ported, so this set has **no
definition work**.

## 1. The stories

### A — the test data of the Rankin–Selberg unfolding (1,441)

From a genuine cusp realization `R` of a Hecke eigensystem `Θ` and a constituent `V` containing it:
a finite exceptional set, a factorizable test function, an induced-section family `φ` with the growth,
support and half-integral positivity the unfolding needs, a fundamental domain in a determinant slab
with a centre-cut Siegel cover, the `rightConv` translate with its cuspidality/character/Whittaker
data, and the conclusion that `s ↦ sPartIntegral … φ s` is analytic and strictly positive-real on
`{a < s.re}` for some `a < 1/2`.

### B — the product, and the coefficient growth (570 + 281)

The same package with `A s = (s - 1/2) · peterssonIntegral …` analytic and `Λ` the `S`-cut Euler
product (`RankinSelbergTestDataProduct`), and — on `ℚ` — the summability and `log (1/(σ-1))` bound for
`∑_p ‖Φ.a p‖² p^{-σ}` on `1 < σ < 2` (`RankinSelbergCoefficientGrowth`).

### C — the `L`-function itself (374 + 215)

Meromorphic continuation to a half-plane with `meromorphicOrderAt Λ 1 = -1`, analyticity on `(1, ∞)`,
and equality to the `S`-cut Euler product on a right half-plane; the second row makes one finite `S₁`
work for every larger `S`.

## 2. The homes

| row | home | why |
|---|---|---|
| A | `Adelic/RankinSelbergTestData.lean` (new) | above its 42 premise modules (the top of the block; the existing `RankinSelberg*` modules sit below or beside it) |
| B (product) | `Adelic/RankinSelbergTestDataProduct.lean` (new) | above `RankinSelbergTestData` and the 13 premise modules of the `EulerProduct`/`Unfolding` layer |
| B (growth) | `Adelic/RankinSelbergCoefficientGrowth.lean` (new) | above `RankinSelbergMeromorphic` (its row is the premise) and the `LSeries`/`Converse`/`FiniteCover` layer; its own subject (coefficient growth) |
| C | `Adelic/RankinSelbergMeromorphic.lean` (new) | above `RankinSelbergTestDataProduct`, `Cusp/SatakeConsequence`, `Cusp/IsotypicConstituentDetermination`; the two rows are one statement at two `S`-quantifications |

All four are new modules, so the set edits **no existing module**; each carries its own `spec-pin:`
wire (5 wires over 4 modules; `RankinSelbergMeromorphic` has 4).

## 3. What is not cut, and why

* the four **leaves** (`NumberField.exists_continuousOn_exp_eq_rayClassLSeries` 684,
  `TateCurve.point_mul_eq_add_of_norm_{le,eq}_one` 471 + 247, `NumberField.ncard_primesOver_eq_…` 233) —
  other columns' subjects; the two `point_mul` leaves are this column's standing avoidance.
* the **withheld** 6 / 1,970 — the pruned complex-analytic subject, unchanged.
* `ModularCurve.exists_equiv_algHom_modularFunctionFieldFullC_of_transcendental_j` (63),
  `ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` (36, a registered false ready) and
  `TateCurve.equation_pointX_pointY` (16) — ready rows of other subjects, unchanged since AF126.

## 4. The orders

| order | module | rows | pin lines | dispatch |
|---|---|---|---:|---|
| A | `Adelic/RankinSelbergTestData.lean` | 1 | 1,441 | worker |
| B | `Adelic/RankinSelbergTestDataProduct.lean` + `Adelic/RankinSelbergCoefficientGrowth.lean` | 2 | 851 | worker |
| C | `Adelic/RankinSelbergMeromorphic.lean` | 2 | 589 | worker |

A, B and C touch disjoint files; their in-set premises are scaffolded statements with `.olean`s, so all
three run concurrently. Work orders are `lean/tmp/af127/WO-{PREAMBLE,A,B,C}.md`.

## 5. Landing, as it is measured

| order | module | lines | declarations | `check_port` | axioms | build |
|---|---|---:|---|---|---|---|
| A | `Adelic/RankinSelbergTestData.lean` | 1,156 | 5 (row + 3 public engine rows + 1 `private abbrev`) | **4 ok / 0 / 0** | clean ×4 | ✔ silent |
| B | `Adelic/RankinSelbergTestDataProduct.lean` | 596 | 4 (row + 3 public helpers) | **4 ok / 0 / 0** | clean ×4 | ✔ silent |
| B | `Adelic/RankinSelbergCoefficientGrowth.lean` | 317 | 7 (row + 6 public helpers) | **7 ok / 0 / 0** | clean ×7 | ✔ silent |
| C | `Adelic/RankinSelbergMeromorphic.lean` | 639 | 16 (2 rows + 14 public helpers) | **16 ok / 0 / 0** | clean ×16 | ✔ silent |
| **total** | **4 new modules, no existing module edited** | **2,708** | **32** (31 public checked) | **31 ok / 0 mismatch / 0 missing / 0 own / 0 kw** | `[propext, Classical.choice, Quot.sound]`, **0 `sorryAx`** | one `flock`ed build, **`Build completed successfully (5040 jobs)`** |

Set-end gates, all read after the last edit:

* `check_port --force` on the four modules → **31 ok, 0 mismatch, 0 missing, 0 own, 0 kw — 4 modules,
  4 checked** (corpus `aa2d8b3`).
* `scaffold_audit.py` → **`complete` on all four** (74 pin-public declarations on the four wires; the
  pin's `solution` wrappers read `FOLDED`, and order C's one `RENAMED?` line — `pole0_of_rsrep_gen`,
  pin `S_`:315 — resolved as a statement-identical alias of row 1, proved by `exact`, exactly the pin's
  own structure).
* `#print axioms` on **all 31 public declarations** → `[propext, Classical.choice, Quot.sound]`, **no
  `sorryAx`** (`tmp/af127/logs/axioms.log`). Two mid-set readings were `sorryAx`-tainted through
  *another* order's scaffold (order C's rows through B's product row, order B's growth row through C's
  second row) and both went clean with no edit on the reading side — the set-end probe is the one that
  counts.
* `grep -c sorry` → **0** in all four; no module carries `set_option maxHeartbeats`; every module
  elaborates at the 200 000 edit cap. The only warnings in the set-end build log (9, plus the ones from
  the `Poisson.lean` replay) belong to `NumberTheory/NumberField/CompletedDedekindZeta/Poisson.lean`, a
  pre-existing module in the replay; **no line names a module of this set**.
* `dedup.py --within --min-cost 0` → 0 clusters in three modules and **1 in
  `RankinSelbergMeromorphic`**, which is `pole0_of_rsrep_gen` ↔ row 1 (34 lines, statement-identical).
  **Deliberately kept, count 1:** the wire requires both declarations (the pin carries the same pair at
  `S_`:315-335 and :353-374), and the audit gate reads `complete` only with both. Dropping the alias
  would trade `dedup` 0 for `scaffold_audit` `MISSING` — a pin-`solution` alias is an allowed dedup
  cluster.
* `move_dead.py --select dead` → 0 declarations / 0 lines per module; liveness by hand: order A's
  `private abbrev` `testPins` is used 28 times, and every public helper has a consumer in its own row.
* `spec/SetAF127Consumer.lean` (unwired) elaborates **silently** (exit 0) with two zones: **(1)** order
  C's two rows composed — row 1's non-vanishing at its own `S₀` with row 2's `∀ S ⊇ S₁` bundle at
  `S := S₁ ∪ S₀`, giving one `Λ` with the pole, the analyticity, the `S`-cut Euler product *and* every
  local factor outside `S` non-zero (neither row states that bundle); **(2)** order B's growth row
  specialised to a fixed `σ ∈ (1,2)`, the summability half of the coefficient bound. The four modules
  are all on the consumer's import chain, so deleting any one breaks it.

**The one real capping decision, and how it was cured.** The pin carries
`set_option maxHeartbeats 6400000 in` on order A's `solution`; transcribed literally the row needs
200 000 < N ≤ 250 000 heartbeats and dies at the project cap on an `isDefEq`. The order **named the
28-fold-repeated `productionPinsOf K (⋃ x ∈ T, …) …` bundle once** as a `private abbrev` (`testPins`)
instead, and the row then meets 200 000 with nothing weakened — the playbook's "shrink the statement,
not the file", and a house rule worth carrying: *name the repeated bundle, do not raise the cap*.

**The post-landing read** (§0's command, re-run on the landed tree): `needed [F terminal]`
**89 / 49,487** (from 94 / 52,368), `needed_literal` **102 / 53,187**, ready **4 / 386**, withheld
unchanged at 6 / 1,970. **`AutomorphicForm.` no longer appears in the unported demand at all** — the AF
block is empty.

## 6. The post-landing forecast

Priced before the landing with `frontier.py … --port <each of the five rows>`:

| figure | before | after (forecast) |
|---|---:|---:|
| `needed [F terminal]` | 94 / 52,368 | **89 / 49,487** |
| AF block | 5 / 2,881 | **empty** |
| ready rows | 4 / 1,556 | 4 / 386 |

The set leaves the AF subject empty, and the row it makes ready is
`DeligneSerre.exists_tsum_norm_qCoeff_sq_mul_rpow_le_log_of_weightOne_hecke_eigen` (271) — the
weight-one twin of the coefficient growth the set's `RankinSelbergCoefficientGrowth` proves. That row
is the natural next subject of this column.

## 7. Frictions, and what the next set inherits

Two drift rows were added to [../TOPIC-mathlib-drift.md](../TOPIC-mathlib-drift.md) from this set:

* **`open Topology` no longer activates `𝓝`** in v4.34 — it is `scoped[Topology] notation`, so the
  pin's `open Topology` must become `open scoped Topology` (order C, `RankinSelbergMeromorphic`). A
  pin that writes `𝓝` with only `open Topology` will fail at the first `Tendsto`.
* **`Measurable.nnreal_tsum` is `@[deprecated]` in favour of `Measurable.tsum`, which does not exist**
  in this checkout (`Mathlib/MeasureTheory/Constructions/Polish/Basic.lean` defines no `tsum` lemma at
  all). Order A's `measurable_majorant` therefore carries a one-declaration
  `set_option linter.deprecated false in` with the reason in the module header — the only linter
  exception in the set, and the correct one (there is no replacement to switch to).

Two process findings worth carrying:

* **A sibling order's rebuild deletes its `.olean` mid-edit-loop**, and every dependent module's edit
  loop then dies with `object file … does not exist` — orders B and C each lost time to this before
  the sibling landed. It is not a proof error and needs no work-around beyond retrying after the
  sibling's build; the set that dispatches a **chain** concurrently should say so in the preamble (this
  one did, and it still cost two retries).
* **`scaffold_audit` at scaffold time again decided the public surface**: the four MISSING lists (3 + 3
  + 14 + 6 declarations) were the orders' public checklists, and every one of them landed at the pin's
  name — the checked surface is 31 declarations where the pin wires carry 74 (the rest is the import
  closure). The one `RENAMED?` line is the pin's own statement alias and was resolved by `exact`.

**What the column opens next.** With the AF block empty, the ready shelf's only AF-shaped row is
`DeligneSerre.exists_tsum_norm_qCoeff_sq_mul_rpow_le_log_of_weightOne_hecke_eigen` (271) — the
weight-one twin of this set's `RankinSelbergCoefficientGrowth` — plus the two ModularCurve rows (63, 36)
and the one TateCurve row (16). The remaining 89 nodes / 49,487 lines are ModularCurve (63 / 38,461),
DeligneSerre (7 / 2,297), AlgebraicCurve (6 / 1,596), NumberField (5 / 3,564), CuspForm (2 / 855),
TateCurve (3 / 734), WeierstrassCurve (2 / 1,035) and GaloisRep (1 / 945) work, none of it AF.

# SET-AF126 — the archimedean core and the diagonal-torus Whittaker bounds

**Status: landed (2026-11-30) — four orders, five new modules, thirteen rows, every gate green.** The next set of
the AF column in the D–S cone, scoped per
[../deligneSerre/TOPIC-scoping-a-ds-set.md](../deligneSerre/TOPIC-scoping-a-ds-set.md) with
`--include-leaves`. The set closes the AF block's **Whittaker family**: the Casimir trichotomy at a
cusp constituent, the archimedean core hypotheses of a pure-weight cut vector, the complex-place
Whittaker coefficient, and the diagonal-torus decay over the idele norm — the hypothesis the
Rankin–Selberg unfolding consumes.

| # | order | rows | pin lines | module |
|---|---|---:|---:|---|
| A | the Casimir trichotomy, and the core hypotheses of a cut vector | 5 | 1,087 | `Cusp/CasimirTrichotomy.lean` (new) + `Cusp/CutCoreHypotheses.lean` (new) |
| B | the complex-place Whittaker coefficient of a cut vector | 3 | 791 | `Cusp/CutWhittakerComplex.lean` (new) |
| C | the diagonal-torus decay over the idele norm | 3 | 927 | `Cusp/CutWhittakerTorusDecay.lean` (new) |
| D | an isotypic cusp submodule is spanned by the constituents that meet it | 2 | 129 | `Cusp/IsotypicConstituentDetermination.lean` (new) |
| **total** | | **13** | **2,934** | 5 new modules |

A, B and C are disjoint files with scaffolds already in the tree; D is the manager's own (both of
its proofs are short transcriptions of the pin's `solution` bodies).

## 0. The read

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json > build/shelf26.json
python3 frontier.py --ds --ready --include-leaves --selfcheck
```

| figure | value |
|---|---:|
| `needed [F terminal]` | **107 / 55,302** |
| frontier (union) | 2,338 / 1,077,728 |
| F inside the cone | 1,983 / 923,171 |
| ready rows, all namespaces | **8 / 1,129** |
| leaves, all namespaces | **4 / 1,635** |
| withheld by the FR-0044 guard | 6 / 1,970 |
| cone / avoided | 2,103 / 982,173 · **140 / 74,620** |
| `needed_literal` | 120 / 59,002 |

The unported demand's AF block is **18 nodes / 5,815 raw `S_` lines**, and this set takes the
**eleven-node Whittaker family** out of it (2,805) plus the two isotypic rows (129). What it leaves in
AF is one subject: the Rankin–Selberg test data (`exists_testData_…` 570, `exists_testData_sPartIntegral_self_…`
1,441, `exists_finset_lt_one_…` 374 + 215, `exists_tsum_norm_a_sq_…` 281 — a chain of 12–18 new nodes
each, not this set's subject).

`--selfcheck` reads **INCONSISTENT**, 21 `source node not covered by the name scan` lines: the standing
MD-005 phi-family inventory (`ModularCurve.PhiGen.*`, `exists_phiIrreducible*`, `phiIrreducible_all`,
`isInftySide_cuspInftyBar`), MD-007, `M4aTorus.completedRayL_fe`, `ModularCurve.JOne.degeneracyPullbackInputs`,
`ModularCurve.FullLevel.laurentBaseChange_gamma0_le_fieldBar`, `AlgebraicCurve.Annulus.abv_evalAt_le_max_of_isAttached_both_ends`,
two `ModularCurve.ModularPolynomialData.*`, and `ModularForm.heckeU_add_smul_slash_heckeDiagMatrix_slash_of_mem_Gamma0`.
They are the standing marker set; no row this set cuts is touched by them, so the figure above is quoted
uncorrected.

**The ready shelf, quoted whole** (`prem` = graph premises, `lev` = cone/project leverage):

| row (prefixes dropped) | silo | prem | lev | disposition |
|---|---:|---:|---|---|
| `CuspidalConstituent.exists_norm_whittakerCoefficient_diagOne_mul_le_min_norm_infinitePlace_rpow_of_isComplex_of_glArch_eq_one` | 314 | 7 | 2 / 2 | **B** |
| `CuspidalConstituent.exists_forall_whittakerCoefficient_diagOne_mul_eq_sum_mul_of_isComplex_of_glArch_eq_one` | 253 | 5 | 1 / 1 | **B** |
| `CuspidalConstituent.casimir_real_and_pos_or_discrete_or_trivial_of_isCuspConstituent_of_forall_isReal` | 199 | 7 | 2 / 2 | **A** |
| `CuspidalConstituent.casimir_real_and_pos_or_discrete_or_trivial_of_isCuspConstituent_of_exists_isComplex` | 191 | 7 | 1 / 1 | **A** |
| `AutomorphicForm.isotypicCuspSubmodule_inf_archCutSubmodule_le_iSup_isCuspConstituent` | 57 | 3 | 1 / 12 | **D** |
| `ModularCurve.exists_equiv_algHom_modularFunctionFieldFullC_of_transcendental_j` | 63 | 3 | 1 / 4 | not cut (§3) |
| `ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` | 36 | 2 | 1 / 3 | not cut (§3, false ready) |
| `TateCurve.equation_pointX_pointY` | 16 | 2 | 1 / 2 | not cut (§3) |

`leaves_rank` (its own block, all four non-AF): `NumberField.exists_continuousOn_exp_eq_rayClassLSeries`
(684), `TateCurve.point_mul_eq_add_of_norm_le_one` (471), `TateCurve.point_mul_eq_add_of_norm_eq_one`
(247), `NumberField.ncard_primesOver_eq_finrank_of_isCyclotomicExtension_of_absNorm_modEq_one` (233).
The two `point_mul` leaves are the column CARRY-FORWARD re-priced after SET-AF124 and are avoided by
this column's brief; the ray-class leaf belongs to that column; the fourth needs
`Def_LanglandsTunnell_NormClass` (a definition wave).

Withheld (6 / 1,970) is the pruned complex-analytic subject, unchanged.

**The family's closure, measured with `tmp/af126/premcheck.py`** (premise by statement, not by last
name — the checker's own `PortIndex`): every premise of the eleven Whittaker rows is a public port
declaration **except** the rows inside the family, and the closure is exactly

```
C1 casimir_…_of_forall_isReal (199) ─┐
C2 casimir_…_of_exists_isComplex (191) ─┴→ Cg casimir_… (55)   [case split]
C1 → H1 coreHypotheses_…_of_forall_isReal (326) → H2 coreHypotheses_… (316)
H2, W1, W2 → W5 …_prod_norm_infinitePlace_rpow_mul_min_rpow_… (224)
H1 → W3 …_ideleNorm_rpow_mul_prod_min_…_of_forall_isReal (427)
H2, W1, W5 → W4 …_ideleNorm_rpow_mul_prod_min_…_of_isComplex (440)
W3, W4 → Wc …_ideleNorm_rpow_mul_prod_min_of_isCuspConstituent_mul_of_glArch_eq_one (60)
```

The two isotypic rows are a second, disjoint chain: `isotypic…le_iSup…` (57) → `exists_isCuspConstituent_isIsotypicCuspFormAt…`
(72). The definition layer is **fully ported** — every `Def_*` module the eleven wrappers import
(`ProductionPinsGeneral`, `CuspidalConstituent`, `ArchDerivCasimir{,Complex}`, `ArchWeightCharTransport`,
`WhittakerCoefficient`, `AdelicTraceFin`, `TateGlobalZeta`) is in the tree — so this set has **no
definition work and no promotions**.

**Silo is not content.** The eleven rows are 2,805 raw `S_` lines. The pin writes the twin pairs'
engines twice (C1/C2 share the weight-set/`posS` development; H1/H2 share the core-hypotheses engine;
W3/W4 share the torus-decay engine), so the module pairs are written once each by one order; the
measured `port_advise`/`dedup` numbers are in the orders' reports and §5.

## 1. The stories

### A — the Casimir trichotomy and the core hypotheses (1,087 pin lines)

**Trichotomy.** For a real place `w` at which the Casimir acts on the constituent `V` by `lam`,
unitarity forces `lam.im = 0` and one of: `0 < lam.re`; or the discrete-series value
`k₀/2 · (1 - k₀/2)` with `k₀ ≥ 2`, the weight gap `k₀ ≤ |n|` and the parity `(n - k₀) % 2 = 0` on every
pure-weight vector of the cut; or `lam = 0` with right-`SL₂(ℝ)`-invariance of the whole constituent.
Two variants (reality at every place / existence of a complex place) and the unconditional case split,
which is three lines.

**Core hypotheses.** For a pure-weight vector `y` of the cut, the packaged list: continuity, left
`GL₂(K)`-invariance, the central character, smoothness and continuity of every iterated flow
derivative, the Whittaker growth bound, and the per-place real Casimir eigenvalues with Bargmann's
trichotomy — two variants (a character at each real place; pure weights), the second derived from the
first.

### B — the complex-place Whittaker coefficient (791)

The coefficient `W(y)(diagOne a * g)` at a complex place is a finite sum of characters
(`∃ d φ, ∀ b, ∃ cb, ∀ a, W = ∑ k, cb k * φ k (a_w)`) and obeys `‖W‖ ≤ C * min 1 ‖a_w‖ ^ δ`; the global
form multiplies the local bounds over the infinite places with at least two complex ones.

### C — the diagonal-torus decay over the idele norm (927)

`‖W(y)(diagOne a * g)‖ ≤ C * ‖a‖ ^ (w₀/2) * ∏_w (min 1 ‖a_w‖) ^ δ`, in the real-place variant, the
complex-place variant, and the unconditional case split.

### D — the isotypic decomposition on the cut (129, the manager's)

`isotypicCuspSubmodule ⊓ archCutSubmodule ≤ ⨆ V (IsCuspConstituent … ∧ Meets … ∧ V ⊓ cut ≠ ⊥)`, and
its arithmetic instantiation: a realizable Hecke eigensystem yields such a constituent carrying the
isotypic vector.

## 2. The homes

| row | home | why |
|---|---|---|
| C1, C2, Cg | `Cusp/CasimirTrichotomy.lean` (new) | above `CasimirReality` (AF125's engine), `CutWeightDecomposition`, `CutWeightIterate`, `ArchCasimir`, `ConstituentRightConv`, `LanglandsTunnell/TorusSystemGrowth`; the trichotomy is its own role, one level above the reality rows |
| H1, H2 | `Cusp/CutCoreHypotheses.lean` (new) | above `CutArchDerivatives`, `CutWeightIterate`, `CutDerivBounds`, `CasimirEigenvalue` and the trichotomy |
| W2, W1, W5 | `Cusp/CutWhittakerComplex.lean` (new) | above `CutSu2StringDecomposition` (AF125 L), `CasimirEigenvalue`, `CasimirBounds`, the `Whittaker{DiagOneBound,DiagOneSu2,Diagonal}` layer and `CutCoreHypotheses` |
| W3, W4, Wc | `Cusp/CutWhittakerTorusDecay.lean` (new) | above `CutWeightDecomposition`, `WhittakerDiagOne`, `WhittakerTorusDecay` and `CutWhittakerComplex` |
| D (both) | `Cusp/IsotypicConstituentDetermination.lean` (new) | above `ConstituentDetermination`, `CutRightConvDecomposition`, `CutDerivBounds`, `ArchTypeCutIsotypic`, `IsotypicArchType`, `LanglandsTunnell/IsotypicCuspSubmodule` |

All five are new modules, so the set edits **no existing module** (cascade-free); each carries its own
`spec-pin:` wire, so gate 1 applies to every one of them.

## 3. What is not cut, and why

* **`ModularCurve.exists_equiv_algHom_modularFunctionFieldFullC_of_transcendental_j` (63)** — not AF,
  and its sibling `WeierstrassCurve.exists_equiv_addSubgroup_…` landed in SET-AF125's order P; it is a
  ready ModularCurve row for that column's next read.
* **`ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` (36)** — false ready; its premise
  `ModularForm.exists_basis_gamma1_qCoeff_mem_range_ratCast` shadows (registered since SET-AF102).
* **`TateCurve.equation_pointX_pointY` (16)** — a Tate leaf; its two `point_mul` siblings are the
  avoided silo pair, so the three belong to whichever set takes that subject.
* **The Rankin–Selberg block** (570 / 1,441 / 374 / 215 / 281) and **the four leaves**: §0. Not this
  subject, and each needs a chain of 12–18 new nodes.

## 4. The orders

| order | module | rows | pin lines | dispatch |
|---|---|---|---:|---|
| A | `Cusp/CasimirTrichotomy.lean` + `Cusp/CutCoreHypotheses.lean` | C1, C2, Cg, H1, H2 | 1,087 | worker |
| B | `Cusp/CutWhittakerComplex.lean` | W2, W1, W5 | 791 | worker |
| C | `Cusp/CutWhittakerTorusDecay.lean` | W3, W4, Wc | 927 | worker |
| D | `Cusp/IsotypicConstituentDetermination.lean` | the two isotypic rows | 129 | manager |

A, B and C touch disjoint files; their premises inside the set are **scaffolded statements** (body
`sorry`, `.olean` present), so each can be proved independently of the others' progress, and all three
run concurrently. Work orders are `lean/tmp/af126/WO-{PREAMBLE,A,B,C}.md`.

## 5. Landing, as it is measured

| order | module | lines | declarations | `check_port` | axioms | build |
|---|---|---:|---|---|---|---|
| A | `Cusp/CasimirTrichotomy.lean` | 376 | 7 (3 rows, 1 engine, 3 `private abbrev`) | **3 ok / 0 / 0** | clean ×3 | ✔ silent |
| A | `Cusp/CutCoreHypotheses.lean` | 464 | 8 (2 rows + public `isLsXi_of_mem_cuspKFiniteSubmodule`, 1 engine, 4 `private abbrev`) | **3 ok / 0 / 0** | clean ×3 | ✔ silent |
| B | `Cusp/CutWhittakerComplex.lean` | 766 | 13 (3 rows + 8 public `Translate.*`, 2 `private`) | **11 ok / 0 / 0** | clean ×11 | ✔ silent |
| C | `Cusp/CutWhittakerTorusDecay.lean` | 790 | 10 (3 rows + 4 public engine rows in two variant namespaces, 3 `private`) | **7 ok / 0 / 0** | clean ×7 | ✔ silent |
| D | `Cusp/IsotypicConstituentDetermination.lean` | 126 | 2 (both rows) | **2 ok / 0 / 0** | clean ×2 | ✔ silent |
| **total** | **5 new modules, no existing module edited** | **2,522** | **40** (26 public checked) | **26 ok / 0 mismatch / 0 missing / 0 own / 0 kw** | `[propext, Classical.choice, Quot.sound]`, **0 `sorryAx`** | one `flock`ed build, **`Build completed successfully (4854 jobs)`**, 0 warnings |

Set-end gates, all read after the last edit:

* `python3 spec/check_port.py --force` on the five modules → **26 ok, 0 mismatch, 0 missing, 0 own,
  0 kw — 5 module(s), 5 checked** (corpus `aa2d8b3`).
* `scaffold_audit.py` → `complete` on **all five** (the pin's `solution` wrappers reported `FOLDED`;
  no `MISSING`). This is the gate that grew during the set: at scaffold it read `MISSING
  isLsXi_of_mem_cuspKFiniteSubmodule` (A), `MISSING pure_translate` (B) and four `MISSING` in C, which
  is what turned three pin-public engine blocks from `private` into public declarations at the pin's
  statements (see §7's rulings).
* `#print axioms` on **all thirteen rows and every public declaration** → `[propext,
  Classical.choice, Quot.sound]`, no `sorryAx` (`tmp/af126/axioms.lean`). Order B's row 3 and
  `pure_translate` were `sorryAx`-tainted *during* the set (their proof consumes A's row 5); both went
  clean when A landed, and the probe was re-run — nothing on B's side needed editing.
* `grep -c sorry` on the five modules → **0**; no module carries `set_option maxHeartbeats` and no
  heartbeat bump was transcribed; every module elaborates at the 200 000 edit cap.
* `dedup.py --within --min-cost 0` → **0 clusters** in each of the five (40 declarations).
  `dedup.py --module '*Cusp*'` (cross-module) reports two clusters that involve the new modules:
  the `private abbrev pinsOf` (5 lines, shared with AF125's `CasimirReality` — three modules now) and
  the `private abbrev coverSet` (6 lines). **Deliberately not cut**, and the count is 2:
  a `private abbrev` of a type alias is the documented per-module build tool, and merging it would
  make the alias public (`CasimirReality`'s precedent, SET-AF125 §5).
* `move_dead.py --select dead` → 0 declarations / 0 lines per module, and liveness checked by hand:
  every `private` engine and abbrev the five modules declare is used (A's report walks the list).
* `spec/SetAF126Consumer.lean` (unwired) elaborates **silently** (`lake env lean`, exit 0) with two
  zones, each a real composition: (1) A's core hypotheses × C's unconditional decay ⇒ the minimum of
  the two bounds at `diagOne a * k * g`; (2) D's arithmetic row ⇒ its `iSup` row at the vector it
  produces, through `IsIsotypicCuspFormAt.mem_isotypicCuspSubmodule`.

**The engine rulings, as they landed** (they are the set's real design decisions):

* **The shared translate engine is one public block in B.** The pin's three torus-decay `S_` files
  carry eight byte-identical helpers; the manager wrote seven of them (`CutWhittakerComplex.Translate.*`,
  public at the pin's names) before dispatch, the eighth (`glFin_diagOne_of_snd_eq_one`) being the
  port's existing public copy in `WhittakerDiagOne`, and order C imports the block rather than
  restating it.
* **The twin pairs are one engine each.** C1/C2 (the trichotomy) read the weight set once — the two
  sets are equal — so both rows call the `_of_forall_hasArchCharacterAt` port engine and `hreal`/`hcx`
  are *dead binders*, discharged with `have _ := …` (the pin's own `_of_exists_isComplex` proof ignores
  `hcx` too). H1 = H2 + `hreal`, so one `main_engine` proves both. C's twin pair keeps each variant's
  `pure_translate`/`cut_translate` as a **public statement** (namespace split `TranslateIsReal` /
  `TranslateIsComplex`, the pin's pipeline labels rectified) over **one private engine**
  (`pure_translate_engine`, `cut_translate_engine`, `solution_of_component_bounds`).
* **Public engine, no shell module:** `isLsXi_of_mem_cuspKFiniteSubmodule` is public in A's module at
  the pin's `D`-indexed statement; the port's older copy in `CutSu2StringDecomposition` stays `private`
  and is a *different, more general* statement (`CarrierPins`-indexed), so there is no FR-0274
  collision — but a reader looking for "the" helper now finds two, which is recorded here for the next
  set.
* **Three substitutions the pin did not need:** `whittakerCoefficient_mul_right` (public in
  `WhittakerDiagOneBound`), `rightTranslate_one` (public in `CasimirBounds`) and
  `glFin_diagOne_of_snd_eq_one` (public in `WhittakerDiagOne`) are imported, not restated.

**The post-landing read** (§0's command, re-run on the landed tree): `needed [F terminal]`
**94 / 52,368** (from 107 / 55,302), `needed_literal` **107 / 56,068**, ready **4 / 1,556**,
withheld unchanged at 6 / 1,970. The AF block is down to **5 / 2,881**, and the row that became ready
is the 1,441-line Rankin–Selberg one (§6).

## 6. The post-landing forecast, and what it leaves

Priced before the landing with `frontier.py … --port <each of the set's thirteen rows>` (the dual of
`--unport`: the read the shelf gives once the rows are in the tree):

| figure | before | after (forecast) |
|---|---:|---:|
| `needed [F terminal]` | 107 / 55,302 | **94 / 52,368** |
| AF block | 18 / 5,815 | **5 / 2,881** |
| ready rows | 8 / 1,129 | 4 / 1,556 |

The **one row the set makes ready** is `RankinSelberg.exists_testData_sPartIntegral_self_analyticOnNhd_re_pos`
(1,441) — the largest single row of the AF block, and it is ready **because** this set landed: its
`S_` file cites `exists_norm_whittakerCoefficient_diagOne_mul_le_ideleNorm_rpow_mul_prod_min_of_isCuspConstituent_mul_of_glArch_eq_one`
(order C's headline) among its premises (`tmp/af126/premcheck.py` walks the rest: the other twelve are
already ported and public). What remains in AF is exactly the Rankin–Selberg test
data family: that row (1,441, ready), `exists_testData_analyticOnNhd_sub_one_half_mul_peterssonIntegral_and_hasProd_rsEulerPoly_self`
(570, 2 nodes), `exists_finset_lt_one_meromorphicOn_…` (374, 3), `exists_finset_forall_lt_one_…` (215, 4)
and `exists_tsum_norm_a_sq_mul_rpow_absNorm_le_log_of_isArithGenuineCuspRealizable` (281, 5) — one
subject, chained, and SET-AF127's cut.

## 7. Frictions, and what the next set inherits

Appended to [../../logs/frictions.md](../../logs/frictions.md) while they were hit, and one drift row
to [../TOPIC-mathlib-drift.md](../TOPIC-mathlib-drift.md):

* **FR-0374** — a docstring `/-- … -/` immediately before `namespace` is a parse error
  (`unexpected token 'namespace'; expected 'lemma'`), reported at the wrong line. Use `/- … -/` for a
  namespace-level explanation.
* **FR-0375** — `#print axioms` on a **stale `.olean`** reports `sorryAx` on a row whose source is
  already sorry-free (order D hit it: the probe imports the module, it does not re-elaborate it). Build
  the module before any importing-file probe. This is the playbook's stale-olean trap in the
  opposite direction, and it cost a diagnosis.
* **Drift row** — `rw [<transport lemma> hw _ hk]` does not instantiate the lemma's instance
  metavariable from the goal (four sites in order B); bind it in a typed `have` first.

Two process findings worth carrying:

* **`scaffold_audit` is the gate that decides `public`/`private` for a pin-public engine block**, and
  it must be run *at scaffold time*: it is what turned three engine blocks from `private` into public
  declarations in this set (order A's `isLsXi_of_mem_cuspKFiniteSubmodule`, B's `pure_translate`, C's
  two variant pairs), after the orders had already been written. The cheap protocol is to run it on
  every scaffold the moment the statements are in the tree, and to put its outcome in the work order.
* **A scaffold with `sorry` bodies is enough to dispatch a whole dependency chain**: orders B and C
  were proved against A's *statements* while A was still `sorry`, and B's row 3 was
  `sorryAx`-tainted until A landed — no edit was needed on B's side once it did. The set therefore ran
  three orders fully concurrently over a chain that is sequential in the mathematics. The one cost is
  the axiom probe: it must be **re-run at the set end**, never trusted from mid-set.

* **A worker's report can precede its last build.** Order C's final edit (a header line) landed after
  its "build ✔, 7 ok" milestone was written, and its last `lake build` was killed with an empty log —
  so `CutWhittakerTorusDecay.olean` was *absent* while its report read green, and the consumer zone
  failed with "object file … does not exist". The set-end build is therefore not a formality: the
  manager rebuilds **all** modules of the set after the last report, then re-reads the checker, the
  axioms and the consumer (done here: `Build completed successfully (4854 jobs)`, 0 warnings,
  26 ok / 0 / 0, consumer exit 0, no `sorryAx`). Same rule as FR-0033, from the worker's side.

* **`scaffold_audit` keys a declaration by its *last* name**, so for a same-name pin pair one public
  declaration would have satisfied both pin files (order C's finding: a single public `pure_translate`
  would read `complete`). The two-variant namespace split is therefore held honest by `check_port`
  (each variant diffs against its own file and line), and the audit is a completeness gate, not a
  one-per-file gate — worth knowing before using it as the sole surface test on a same-name pair.

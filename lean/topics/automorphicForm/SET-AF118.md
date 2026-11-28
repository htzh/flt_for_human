# SET-AF118 — the cusp subcarrier under right convolution, and the arch-type cut

**Status: landed (2026-11-29).** The next set of the AF column in the D–S cone, scoped per
[../deligneSerre/TOPIC-scoping-a-ds-set.md](../deligneSerre/TOPIC-scoping-a-ds-set.md) with
`--include-leaves`. SET-AF117's landing left a ready shelf of **15 rows / 16,430 silo** — **eleven** of
them rows it made ready, all consumers of the engine it wrote. This set cuts **ten of those eleven,
3,630 silo**, in four orders over one wave; the eleventh (11,465 silo) is priced and deferred as its own
project (§5). It lands at **25 ok / 0 mismatch**, ≈3,200 new lines (§9).

| # | order | rows | silo | lines to write | module |
|---|---|---:|---:|---|
| A | the arch-type family's cut meets the isotypic cusp submodule | 1 | 1,863 | ≈1,780 | `AutomorphicForm/Adelic/Cusp/ArchTypeCutIsotypic.lean` (new) |
| B | right convolution on the cusp subcarrier's submodules | 7 | 1,318 | ≈1,330 | `AutomorphicForm/Adelic/Cusp/RightConvSubmoduleStability.lean` (new) |
| C | right convolution is bounded on Siegel windows (the predicate) | 1 | 60 | ≈60 | `AutomorphicForm/Adelic/Siegel/RightConvWindowBound.lean` (new) |
| D | the Bruhat–Eisenstein continuation at `s = 1/2` | 1 | 449 | ≈450 | `AutomorphicForm/Adelic/BruhatEisensteinHalfContinuation.lean` (new) |
| **total** | | **10** | **3,630** | ≈3,620 | 4 new modules, **no insertions** |

**One wave, four disjoint new files.** No insertions and no promotions: every order writes its own module
and imports what it needs, so all four dispatch together and the only shared resource is the build lock.

## 0. The read

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json > build/shelf18.json
```

| figure | value |
|---|---:|
| `needed [F terminal]` | **170 / 98,962** |
| frontier (union) | 2,271 / 1,033,657 |
| ready rows, all namespaces | **15 / 16,430** |
| leaves, all namespaces | **5 / 13,761** |
| withheld by the FR-0044 guard | 6 / 1,970 |
| cone / avoided | 2,103 / 982,173 · 140 / 74,620 |

**The delta is the previous cut, and the arrivals are its promotions.** SET-AF117 quoted **176 /
108,400** and consumed six nodes and 9,438 lines; the figure is now **170 / 98,962**. Its landing put
**eleven new rows / 15,095 silo** on the shelf, of which **nine are consumers of its own
`RightConvSupBound.lean`** — the pattern §10 of that brief predicted, now the set's whole material.
`--selfcheck` is again the same twenty false markers of SET-AF109 (`lean/tmp/af108/unport_final.txt`);
on this shelf they change no row, so there is one set of figures.

**The ready shelf, quoted whole** (the four deferred rows are the same four SET-AF116/117 deferred):

| row (prefixes dropped) | silo | prem | what it is |
|---|---:|---:|---|
| `AutomorphicForm.exists_setLIntegral_sub_sum_translate_sq_lt_of_agreesAwayFromFinite_of_coversModCentre_ample` | 11,465 | 42 | **deferred, priced in §5** |
| `AutomorphicForm.exists_archTypeFamily_isotypicCuspSubmodule_inf_archCutSubmodule_ne_bot` | 1,863 | 5 | **A** |
| `WeierstrassCurve.bijOn_cyclicQuotientJ_isRoot_modularPolynomial_of_transcendental_j` | 1,133 | 20 | deferred (false ready, MD-005) |
| `AutomorphicForm.exists_tendsto_sub_one_half_mul_bruhatEisenstein_continuation_of_isArchKFinite_family` | 449 | 13 | **D** |
| `AutomorphicForm.CuspidalSpectrum.exists_mem_cuspMemberSubmodule_toCuspSubcarrier_eq_rightConv_eq_smul` | 341 | 7 | **B** |
| `AutomorphicForm.CuspidalSpectrum.isCompactOperator_lift_rightConv_comp_cuspSubcarrier` | 285 | 10 | **B** |
| `AutomorphicForm.CuspidalConstituent.le_cuspKFiniteSubmodule_of_isCuspConstituent_of_exists_mem_levelInvariantSubmodule` | 274 | 10 | **B** |
| `TateCurve.lineCoeff_eq_zero` | 142 | 3 | deferred (definition layer) |
| `AutomorphicForm.mem_cuspKFiniteSubmodule_of_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_rightConv_eq_smul` | 100 | 5 | **B** |
| `AutomorphicForm.CuspidalSpectrum.mem_cuspKFiniteSubmodule_of_mem_cuspMemberSubmodule_of_rightConv_eq_smul` | 98 | 4 | **B** |
| `AutomorphicForm.CuspidalSpectrum.rightConv_mem_cuspKFiniteSubmodule_of_mem_cuspMemberSubmodule_of_isArchBiFinite` | 89 | 5 | **B** |
| `AutomorphicForm.finiteDimensional_of_forall_mem_rightConv_eq_self` | 71 | 5 | **B** |
| `AutomorphicForm.isBoundedOnSiegelWindows_rightConv_of_isCuspAutomorphicFnAt_of_coversModCentre` | 60 | 3 | **C** |
| `ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` | 36 | 2 | deferred (false ready, shadow premise) |
| `ModularCurve.rep_tateModule_jOne_comm` | 24 | 1 | deferred (definition layer) |

**Silo is not content, and this time the cut is a *writer*, not a consumer.** The pre-scaffold pricing
run over the eleven AF rows (`port_advise` + `port_plan`, 15,095 raw) reads **13,272 net new lines** — a
0.88 ratio, against SET-AF117's 0.53. That is one row: the 11,465-silo node is **582 declarations, 10,602
helper lines, 9,682 of them new**, and 42 premises (§5). The ten rows this set cuts are the remainder
(≈3,220 net new *by the tables*, ≈3,460 by the pin: the big row alone is 151 declarations / 1,818 lines,
not the 129 / 1,576 the inventory predicted). Their bodies are transcriptions that *spend* the port's
machinery, not engines.

## 1. The stories

### A — the arch-type family's cut meets the isotypic cusp submodule (1,863)

For a level-`N` Hecke eigensystem `Φ`, a finite `S`, an archimedean type family `tys` and an **ample**
centre-cut Siegel window, `isotypicCuspSubmodule ⊓ archCutSubmodule tys` is non-trivial. The proof is one
1,863-line development: the arch-type transport through the mixed space (`mixedHomeo`, `matHomeo`,
`pairHomeo`, `J`, `Ψ`, `isClosedEmbedding_J` — the port's `TestFnNearIdentity.lean` already has all of
them **public**, so they are imported), the centre-cut translations of a type family
(`centralScalar_mul_mem_centreCutSiegelSet`), and the eigenvalue bookkeeping that turns a `rightConv`
eigenvector into an isotypic vector (spending SET-AF117's `RightConvSupBound` row 2 and the port's
`RightConvStructurePreservation`).

Its five premises are all ported and public. The pin file has **151 declarations** (the tables said 129 —
FR-0354); **eight** are importable from the port (`lean/tmp/af118/A-substitutions.tsv` after the landing's
correction) and the other 143 are transcribed, of which two of the table's ten rows turned out **wrong**
(FR-0356: `contDiff_q` matched the port's lemma for the pin's *other* function `N`, and `θlow` matched
`BumpAux.cut`, a step of the opposite direction) — both restated from the pin, and the two rows are kept
with their reasons in `A-substitutions-WRONG.tsv`.

### B — right convolution on the cusp subcarrier's submodules (1,318)

Seven rows, no engine: the `rightConv_eq_smul` characterisation of a cusp member submodule (341), the
**compactness** of the lifted right convolution composed with the cusp subcarrier inclusion (285), the
constituent row (274), four membership lemmas moving a vector between `cuspMemberSubmodule`,
`isotypicCuspSubmodule`, `archCutSubmodule` and `cuspKFiniteSubmodule`, and
`finiteDimensional_of_forall_mem_rightConv_eq_self` (71) — a space all of whose members are
`rightConv`-eigenvectors is finite-dimensional.

This is where SET-AF117's uniform bound is *spent*: every one of the seven consumes it, together with the
carrier API (`Cusp/Spectrum{CarrierAPI,ConvAction,Translation}.lean`). Row 3's pin file also declares five
**pin-public** helpers (`appendFam`, the two `isContainedIn_appendFam_*`, the `archCut` membership and the
`commute_rowIsometryInclAt₀` bridge) which the port holds **privately** under subject names in
`IsotypicCuspSpace.lean` and `Cusp/` — so the order writes them public at the pin's names.

### C — right convolution is bounded on Siegel windows (60)

The **predicate form** of SET-AF117's row 3: `IsBoundedOnSiegelWindows (rightConv K φ f)` for a cusp form
at level whose window covers the centre. Two premises, one composition: continuity/`ContDiff` of
`rightConv` plus the uniform estimate on the window.

### D — the Bruhat–Eisenstein continuation at `s = 1/2` (449)

For a `K`-finite smooth family `φ` and `S ⊇ S₀`, the product of the outside-`S` Euler factors of `ζ(2s)`
with `(s - 1/2) * E_s(g)` has a limit at `s = 1/2` along `Re s > 1/2`. It is the Bruhat–Eisenstein
analogue of SET-AF117's order C, and its **first premise is that order's headline**: the transport runs
through the constant-term decomposition of `E s` and the Euler-product continuation rows.

## 2. The scaffolds

| order | module | statements | scaffold `check_port` |
|---|---|---|---:|
| A | `Cusp/ArchTypeCutIsotypic.lean` | 1 | **1 ok** |
| B | `Cusp/RightConvSubmoduleStability.lean` | 7 | **7 ok** |
| C | `Siegel/RightConvWindowBound.lean` | 1 | **1 ok** |
| D | `BruhatEisensteinHalfContinuation.lean` | 1 | **1 ok** |

The generator is `lean/tmp/af118/gen.py`; all four elaborate at the 200 k edit-loop cap and
`check_port` reads **10 ok / 0 mismatch / 0 missing** across them. The statements are the pin
`Theorems/` wrappers' verbatim; each module carries its own `spec-pin:` wire (wrapper **and** `S_` file).

## 3. Homes

| row | premises' homes | why this home |
|---|---|---|
| A | `RightConvStructurePreservation`, `RightConvRegularity`, `RightConvNeZero`, `TestFnTop`, and SET-AF117's `RightConvSupBound` | new, in `Cusp/` (the cuspidal-spectrum directory): the subject *is* the cuspidal spectrum's arch-cut intersection; `Cusp/ArchTypeSubmodule.lean` holds the arch-type decomposition and `IsotypicCuspSpace.lean` the isotypic vocabulary, but neither states this row, and an insertion into either would edit a hub whose dependents are many. Above every premise, and its ten importable engine rows come from `TestFnNearIdentity.lean` |
| B | `LsXiBound`, `LsXiL2BoundExists`, `RightConvLpContinuity`, `RightConvPreservation`, `RightConvRegularity`, SET-AF117's `RightConvSupBound`, `Siegel/{FiniteCover,SlabCovering,SlabVolume}`, `TestFnTop`, `Analysis/Measure/LpFinrank`, `MeasureTheory/HaarAveraging`, and the carrier API (`Cusp/Spectrum*`, `Cusp/Constituent*`, `IsotypicCuspSpace`) | new, `Cusp/`: the seven rows share one subject — the right-convolution action on the cuspidal carrier's submodules — and their natural homes (`Cusp/SpectrumConvAction.lean`, `Cusp/ConstituentIntersection.lean`, …) are **six different modules**, most of them hubs with dependents. One new module above all of them is cascade-free and keeps the seven rows where a reader will look for them |
| C | `RightConvRegularity`, `RightConvSupBound`, `Siegel/WindowCriterion` | new, in `Siegel/`: the statement is about the Siegel window's boundedness predicate, so the home is the Siegel directory, not the cuspidal-spectrum one |
| D | `BruhatEisenstein`, `BruhatEisensteinContinuation`, `BruhatEisensteinDecomposition`, `EulerProductMeromorphic`, `EulerProductEntire`, SET-AF117's `WeylEulerProductTendsto`, `NumberField.ZetaEuler` | new, beside `BruhatEisensteinContinuation.lean` (whose third row is this row's sibling: the *bound* at `1/2` rather than the *limit*). An insertion was the alternative; it would edit a 1,361-line module that another order's row (A) does not import but whose own cascade is non-zero, for a row that reads naturally as its own "half-continuation" module |

All four are checked for the import direction (each imports only premise modules) and for the wire (§2).

## 4. Ground prep — the definition layer, and why there are no promotions

**The def layer is complete**, read not assumed (`lean/tmp/af118/recon.json`, `recon-big.json`): every
`Definitions/Def_*` module the ten pin files import is ported. Six of them read `part` rather than `ok`
(`Def_AutomorphicForm_{CuspidalSpectrumCarrier,CuspidalConstituent,CuspidalSpectrumSubrep,IsotypicCuspSpace,WhittakerCoefficient}`,
`Def_NumberField_StandardGlobalAddChar`), with 2–7 `absent` declarations each; those are the pins' own
**structure fields** and `_impl` staging rows, written implicitly by the port's declarations. The decisive
test is not the count but the elaboration: all ten statements elaborate against the port and
`check_port` reads them `ok`, so no vocabulary is missing and there is nothing to write.

**No promotions, and the measurement that says so.** `port_advise` reports **10 importable declarations**
(eight after the landing's correction — FR-0356)
for the big row (all public, tier 1: `TestFnNearIdentity.{Ψ, J, mixedHomeo, matHomeo, pairHomeo,
isClosedEmbedding_J, continuous_ringEquiv_mixedSpace_symm}`, `TestFnTop.continuous_archEntries`,
`RightConvNeZeroArch.contDiff_q`, `Siegel/CentreCutCover.cut`) — they are imported, not promoted. For row
B's 274-line pin file, three declarations the pin states **publicly** are held **privately** in the port
under subject names (`AutomorphicForm.archTypeFamilyJoin` for the pin's `appendFam`,
`exists_archTypeFamily_mem_archCutSubmodule_of_mem_cuspKFiniteSubmodule`,
`SphericalCutScalar.commute_rowIsometryInclAt₀`); promoting them would mean editing
`IsotypicCuspSpace.lean` and two `Cusp/` modules (hubs) for three 5–17-line statements, so the order
writes the pin's public copies in its own module instead — cheaper, and the checker diffs them.

**A recorded debt, not this set's work**: the same pattern as SET-AF117's `r1_*` engine (registered in
[../../CARRY-FORWARD.md](../../CARRY-FORWARD.md)).

## 5. What is not cut, and why

* **`AutomorphicForm.exists_setLIntegral_sub_sum_translate_sq_lt_of_agreesAwayFromFinite_of_coversModCentre_ample`
  (11,465)** — **priced and deferred**: 582 declarations, 10,602 helper lines, **9,682 new** (only 920
  in-port), and **42 premises** — seven orders by the §5 rule of the scoping note (1,300–1,600 silo per
  dispatch), and the highest glue risk on the shelf (the note's warning is a 15-premise node; this is
  42). It is a set of its own, and it should be opened with a per-block `port_plan` (its `blocks` section
  already shows 82 declarations shared inside the file, 779 lines in-port).
* **`WeierstrassCurve.bijOn_cyclicQuotientJ_isRoot_modularPolynomial_of_transcendental_j` (1,133)** —
  false ready (MD-005 + a missing premise); CARRY-FORWARD.
* **`ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` (36)** — false ready (shadow premise).
* **`TateCurve.lineCoeff_eq_zero` (142)** and **`ModularCurve.rep_tateModule_jOne_comm` (24)** —
  definition-layer gates.
* **The five leaves** (13,761 silo) — definition-layer gates.
* **The withheld block** (6 rows, 1,970) — the prunable subject's work (§0).

## 6. Traps for this set

1. **A is a 1,863-line single row.** Work in the pin's order, milestone by milestone, and report at each
   — do not batch a 1,863-line transcription into one silent run. Its ten importable rows are the
   *test-function* half (`Ψ`, `J`, the three homeomorphisms, the mixed-space ring equivalence): import
   them first and the remaining 118 declarations are the arch-type/eigenvalue development.
2. **B's row 3 declares five pin-*public* helpers** that the port holds privately under subject names.
   Write them public at the pin's names; the checker diffs every public declaration in the module, so an
   adaptation there is a `mismatch`, not a delta.
3. **C is a predicate row**: find `IsBoundedOnSiegelWindows` in the port before writing (`rg
   'IsBoundedOnSiegelWindows'`), and do not restate the predicate.
4. **D's proof is a transport of SET-AF117's Weyl limit**, not a new estimate. If it needs a hypothesis
   the port's `WeylEulerProductTendsto` headline lacks (a flat-family condition, say), report it — the
   statement is the wrapper's and is not to be weakened.
5. **`cuspKFiniteSubmodule` lives in `AutomorphicForm.CuspidalConstituent`** (`Cusp/Constituent.lean`),
   and the scaffold opens that namespace; qualify rather than re-open when a name is ambiguous.
6. **The declaration tables undercount the pin, badly** (FR-0354): `port_advise`'s drags missed 9 rows in
   SET-AF117's D1 range, 4 in D2's, and **22** in this set's big row (151 declarations against the
   inventory's 129 — `θup`/`θlow`'s eight rows, `continuousOn_Ψinv`, the `relevelRaw_*`/`relevelRealization_*`
   block, `substFinite`, `PD_nonneg`, `solution`, `Ψinv`, `Ψinv_archEntries`). The pin file is the
   authority; `A-inventory.tsv` is an index, never a list. **And a tier-1 `def` row of the substitution
   table can be a different function of the same type** (FR-0356) — read the two bodies before importing.
7. **The `hhalf` witness is row-specific.** SET-AF117's order C dropped the pin's `hhalf` (pin
   `:89–93`) as dead; order D found it **needed** here: `tendsto_nhds_unique` (pin `:441`) runs at
   `𝓝[{s : ℂ | 1/2 < s.re}] (1/2)` and needs that filter `NeBot`. It also found the pin's
   `Complex.closure_setOf_lt_re` is a `@[deprecated]` alias at the port's mathlib — the live name is
   `Complex.closure_setOfPred_lt_re`, and verbatim would break the silence gate.
8. **Never price a set after scaffolding it** (FR-0355): `port_advise` reads a `sorry`-bodied headline as
   ported, so a run made after the scaffolds exist prices the rows at "already in the port" (this set's
   post-scaffold read said 182 new lines against the pre-scaffold 3,220). Price before, or `--unport`
   each scaffolded headline.

## 7. Gates

Per order: `check_port --force` **0 mismatch / 0 missing**, every added public declaration `ok`; the
module's own `lake build` under `flock`/`timeout`, **silent**; `#print axioms` on every headline →
`[propext, Classical.choice, Quot.sound]`; `dedup.py` / `move_dead.py`; no `sorry`, no `marker rows`
without the manager, no `maxHeartbeats` override. No tree build. The set-end consumer zone in `spec/` is
the manager's.

## 8. Reproduce

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json > build/shelf18.json
python3 port_advise.py --nodes <the eleven AF rows> --with-defs --json build/set18_advise.json   # BEFORE scaffolding
python3 port_plan.py --json build/set18_advise.json
cd ../../lean && python3 tmp/af118/recon.py $(cat tmp/af118/rows.txt) --json tmp/af118/recon.json
python3 tmp/af118/recon.py AutomorphicForm.exists_archTypeFamily_isotypicCuspSubmodule_inf_archCutSubmodule_ne_bot --json tmp/af118/recon-big.json
```

The order files are `lean/tmp/af118/WO-{PREAMBLE,A,B,C,D}.md`; the big row's inventory and substitution
table are `A-inventory.tsv` / `A-substitutions.tsv`; the nine-row premise audit is `recon.json`, the big
row's `recon-big.json`.

## 9. The landing, measured

**Status: landed (2026-11-29). Four orders, one wave, ten rows, four new modules.**

| order | module | lines | declarations | `check_port` |
|---|---|---:|---|---|
| A | `Cusp/ArchTypeCutIsotypic.lean` (new) | **1,818** (scaffold 77) | 1 public + 139 pin rows | **1 ok** |
| B | `Cusp/RightConvSubmoduleStability.lean` (new) | **1,286** (scaffold 238) | 22 public + 1 `private` | **22 ok** |
| C | `Siegel/RightConvWindowBound.lean` (new) | **96** (scaffold 68) | 1 public | **1 ok** |
| D | `BruhatEisensteinHalfContinuation.lean` (new) | **484** | 1 public | **1 ok** |
| — | `spec/SetAF118Consumer.lean` (2 zones) | 112 | consumer, not wired | **silent**, axioms clean |

**25 ok / 0 mismatch / 0 missing / 0 own** across the four modules. Every module is **silent at the
200 k edit loop**, its own `lake build` exit 0 under `flock`, no `sorry`, no `maxHeartbeats` override;
`#print axioms` on all **ten headlines** is exactly `[propext, Classical.choice, Quot.sound]`
(manager-verified). `dedup --within`: B, C, D **0 clusters**; A **2 clusters / 15 lines**, both the pin's
own duplicates kept at the pin's names (`rightConv_mul_right` at `S_:94`/`:476`, `E` at `:1021`/`:1524`).
`move_dead`: B, C, D **0**; A **8 declarations / 38 lines**, the pin's vestigial `private` API
(`relevelRaw_*`, `relevelRealization_*`, `PD_nonneg`, `substFinite`) — kept, since the module's contract is
the pin's text and they are private.

**Silo is not content — and this set's ratio was predicted, not discovered.** 3,630 silo bought ≈3,200
lines (A 1,741, B 1,048, C 28, D ≈390) = **0.88×**, the writer ratio the pre-scaffold pricing had read
(13,272 / 15,095 = 0.88 for the eleven-row slice). SET-AF117's 0.53 was a consumer wave; this one is a
transcription wave, and the two ratios are the two kinds of cut.

**Two manager's calls.**

* **B's fifteen pin-public helpers stay public** (22 `ok`, not 15). The pin states all fifteen `public`;
  the checker diffs them and they are `ok`, so privatising them would have shrunk the module's *checked
  surface* below the mathematics it carries — the §5 surface gate of the scoping note, in the direction
  that matters here. One of the two blocks had a **token namespace** in the pin (`CT6`); it was renamed
  to `AutomorphicForm.CuspidalSpectrum.CutWindow` (no tokens in names), which is the one name this set did
  not take from the pin.
* **A's eight dead private rows stay.** They are the pin's own vestigial API, `private`, and unreachable
  from the headline; dropping them would deviate from the pin's text for no gate's sake (unlike
  SET-AF117's three *duplicated* twins, which were removed because they were a second copy of the same
  mathematics).

**The consumer zone** (two zones, no `#check`s). (1) **A with the carrier API**: there is an arch-type
family whose isotypic-and-arch-cut part is a non-zero **cusp member** — the three-way intersection the
constituent analysis reads. (2) **A with B**: that intersection is stable under right convolution by an
arch-bi-finite test function — "isotypic + arch-cut" becomes "isotypic + arch-cut + `K`-finite". Both
axiom-clean.

**Three instrument findings**, all recorded, two of them new:

* **FR-0354, harder than last set**: the big row's pin file has **151 declarations**, not the inventory's
  129 — the `θup`/`θlow` block (8), `continuousOn_Ψinv`, `isUnit_detE_of_{PD_ne_zero,mem_ZE}`, the
  `relevelRaw_*`/`relevelRealization_*` block (6), `substFinite`, `PD_nonneg`, `solution`, `Ψinv`,
  `Ψinv_archEntries`. The module is 1,818 lines, not the 1,576 predicted.
* **FR-0356 (new)**: two of the ten importable rows of `port_advise`'s substitution table were **wrong** —
  `contDiff_q` matched the port's lemma for the pin's *other* function `N`, and `θlow` matched
  `BumpAux.cut`, a step of the **opposite direction**. The theorem rows are safe (their statements are
  diffed); it is the `def` rows that need the two bodies read. The table is corrected and the rows kept in
  `A-substitutions-WRONG.tsv`.
* **FR-0355 (new)**: pricing a set after scaffolding it reads ~5 % of the silo as new, because
  `port_advise` counts your own `sorry`-bodied headlines as ported.

## 10. After the landing — the shelf re-read

| figure | before | after |
|---|---:|---:|
| `needed [F terminal]` | 170 / 98,962 | **160 / 95,332** |
| frontier (union) | 2,271 / 1,033,657 | 2,281 / 1,037,287 |
| ready rows | 15 / 16,430 | **12 / 15,329** |
| withheld (FR-0044) | 6 / 1,970 | 6 / 1,970 |
| leaves | 5 / 13,761 | 5 / 13,761 |

**The set consumed exactly its cut**: ten nodes and **3,630 lines**, no out-of-scope premise.

**Seven rows became ready because of it — 2,529 silo**, and every one of them is a consumer of this set's
own modules:

| row | silo | consumes |
|---|---:|---|
| `AutomorphicForm.convOp_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_isUnitFactorizableAboveOfType` | 1,231 | **A** |
| `AutomorphicForm.memLp_two_rightConv_restrict_of_isCuspAutomorphicFnAt_of_coversModCentre_of_pos` | 786 | **C** |
| `AutomorphicForm.CuspidalSpectrum.isCuspSubrep_cuspKFiniteSubmodule_inf_map_subtype_comap_toCuspSubcarrier_of_isClosedCuspSubrep` | 182 | **B** |
| `AutomorphicForm.CuspidalSpectrum.exists_isCompactOperator_isSymmetric_lift_rightConv` | 114 | **B** (the compactness row) |
| `AutomorphicForm.exists_forall_norm_rightConv_le_of_ideleNorm_det_mem_Icc` | 105 | **A/B** |
| `AutomorphicForm.finiteDimensional_of_forall_mem_rightConv_eq_smul` | 68 | **B** (`finiteDimensional_of_forall_mem_rightConv_eq_self`, its `•`-form) |
| `AutomorphicForm.CuspidalSpectrum.exists_isCuspLift_rightConv_isCompactOperator` | 43 | **B** |

The pattern of the column is now visible across three sets: **an engine set (0.53×) makes ~10–15 consumer
rows ready at once; a transcription set (0.88×) makes ~5–7.** The next AF shelf is dominated by the
11,465-silo `_ample` row (deferred here, §5) plus `convOp_…` (1,231) and `memLp_two_rightConv_…` (786) —
one engine project and one small consumer wave.


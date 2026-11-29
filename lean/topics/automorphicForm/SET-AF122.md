# SET-AF122 — the archimedean cut calculus, its iteration, and the determination of constituents

**Status: landed (2026-11-30) — 11 rows, 2,049 net new lines, all gates green.** The next set of the AF column in the D–S cone, scoped per
[../deligneSerre/TOPIC-scoping-a-ds-set.md](../deligneSerre/TOPIC-scoping-a-ds-set.md) with
`--include-leaves`. SET-AF121's landing left a ready shelf of eleven AF rows; this set takes **all
eleven**, 3,539 silo, in three orders over three new modules, one wave.

| # | order | rows | silo | net new | module |
|---|---|---:|---:|---:|---|
| E | the archimedean cut and its derivatives | 7 | 603 | 443 | `AutomorphicForm/Adelic/Cusp/CutArchDerivatives.lean` (new) |
| F | iterating the archimedean weight operators | 2 | 2,345 | 1,536 | `AutomorphicForm/Adelic/Cusp/CutWeightIterate.lean` (new) |
| G | determination and realization of constituents | 2 | 591 | 478 | `AutomorphicForm/Adelic/Cusp/ConstituentDetermination.lean` (new) |
| **total** | | **11** | **3,539** | **2,457** | 3 new modules, no insertions |

## 0. The read

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json > build/shelf122.json
```

| figure | value |
|---|---:|
| `needed [F terminal]` | **138 / 65,631** |
| frontier (union) | 2,283 / 1,025,999 |
| ready rows, all namespaces | **15 / 7,682** |
| leaves, all namespaces | **4 / 1,635** |
| withheld by FR-0044 | 6 / 1,970 |
| cone / avoided | 2,103 / 982,173 · 140 / 74,620 |

This read is SET-AF121's post-landing read (the twelve rows of that set removed 3,479 silo and left
`needed` at 138 / 65,631); it is not a fresh shelf in between. **Seven of the eleven AF ready rows are
the ones that set made ready**, and the other four were already on the shelf and were not cut then.

**The ready shelf, quoted whole.**

| row (prefixes dropped) | silo | prem | what it is |
|---|---:|---:|---|
| `CuspidalConstituent.exists_iterate_lower_mem_cut_and_iterate_raise_mem_cut_of_hasArchCharacterAt` | 1,416 | 5 | **F** |
| `WeierstrassCurve.bijOn_cyclicQuotientJ_isRoot_modularPolynomial_of_transcendental_j` | 1,133 | 20 | deferred (false ready, MD-005) |
| `CuspidalConstituent.iterate_lower_mem_cut_ofChar_and_iterate_raise_mem_cut_ofChar` | 929 | 4 | **F** |
| `AutomorphicForm.eq_of_isCuspConstituent_of_cuspConstituentMeets_of_coversModCentre` | 340 | 10 | **G** |
| `CuspidalSpectrum.exists_isCuspConstituent_forall_mem_iff_toCuspSubcarrier_mem_of_isIrreducibleCuspSubrep` | 251 | 9 | **G** |
| `CuspidalConstituent.exists_norm_le_mul_ideleNorm_det_rpow_of_isCuspConstituent` | 148 | 4 | **E** |
| `TateCurve.lineCoeff_eq_zero` | 142 | 3 | deferred (definition layer) |
| `CuspidalConstituent.exists_forall_norm_foldr_archDerivAtComplex_le_of_mem_cut` | 110 | 4 | **E** |
| `CuspidalConstituent.isArchSmoothAt_and_continuous_foldr_archDerivAt_of_mem_cut` | 87 | 3 | **E** |
| `CuspidalConstituent.isArchSmoothAtComplex_and_continuous_foldr_archDerivAtComplex_of_mem_cut` | 87 | 3 | **E** |
| `CuspidalConstituent.isArchSmoothAtComplex_and_continuous_archDerivAtComplex_and_archCasimirAtComplex_mem_of_mem_cut` | 60 | 2 | **E** |
| `CuspidalConstituent.isArchSmoothAt_and_continuous_archDerivAt_and_archCasimirAt_mem_of_mem_cut_ofChar` | 56 | 2 | **E** |
| `CuspidalConstituent.isArchSmoothAt_and_continuous_archDerivAt_and_archCasimirAt_mem_of_mem_cut` | 55 | 2 | **E** |
| `ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` | 36 | 2 | deferred (false ready, shadow premise) |
| `ModularCurve.rep_tateModule_jOne_comm` | 24 | 1 | deferred (definition layer) |

`leaves_rank` (its own block, four rows, all non-AF): `NumberField.exists_continuousOn_exp_eq_rayClassLSeries`
(684), `TateCurve.point_mul_eq_add_of_norm_le_one` (471), `TateCurve.point_mul_eq_add_of_norm_eq_one`
(247), `NumberField.ncard_primesOver_eq_finrank_of_isCyclotomicExtension_of_absNorm_modEq_one` (233).
Withheld (6 / 1,970) is the pruned complex-analytic subject.

**Silo is not content.** `port_advise` + `port_plan` price the eleven at 3,539 raw → **2,457 net new**
(0.69×): E 603 → 443, F 2,345 → **1,536** (the twins share 691 duplicate lines and 77 declarations, and
28 of their rows are already statement-identical in the port), G 591 → 478 (45 lines already in the
port). The definition layer is already ported (`ProductionPinsGeneral`, `CuspidalConstituent`,
`ArchDerivCasimir{Complex}`, `FactorizableTestFn`, `RightConvolution`, `CuspidalSpectrumSubrep`,
`WhittakerCoefficient`, `RowIsometryInvariance`, `AdelicTraceFin`, `TateGlobalZeta` all have port homes),
so the set needs no `Def_*` work and no definition promotion.

## 1. The stories

### E — the archimedean cut and its derivatives (603 silo, 443 net)

Seven rows stating what membership in `archCutSubmodule tys` buys analytically: a cusp-constituent
member is bounded by a power of the determinant norm; a cut member is archimedean-smooth with continuous
iterated archimedean derivatives at the real and the complex places; the iterated complex derivatives
grow at most like a fixed power of the determinant norm; and the derivative and Casimir images of a cut
member stay in the cut (three variants: real with a character hypothesis, real, complex). It is one
subject — **the cut is stable under the archimedean differential operators and its members are smooth
with controlled growth** — and its seven rows are the same two or three statements at the real and the
complex places.

### F — iterating the archimedean weight operators (2,345 silo, 1,536 net)

The set's one big development. The archimedean lowering and raising operators at a real place `w`,

`lower x = archDerivAt w .H x - I • (archDerivAt w .E x + archDerivAt w .Fm x)`, and its `raise`
companion, move a cut vector along the archimedean weight: every iterate stays in the constituent and in
the level-invariant part, the weight at `w` drops (rises) by `2` per step, the weights at the other
places do not move, and the archimedean cut family must be re-chosen per iterate. Two statements: the
`HasArchCharacterAt₀` form, and the `ArchTypeFamily.ofChar` form where a character family is shifted
along with the iterate. The pin's two `S_` files are **one development**: 77 declarations are proved in
both, and the second headline's proof is the first's with the character bookkeeping moved into
`ArchTypeFamily.ofChar`. The module writes the shared engine once.

### G — determination and realization of constituents (591 silo, 478 net)

Two rows about what a cusp constituent is. **Determination**: two cusp constituents that meet the same
spectral data (the same level ideal, the same finite set of places, the same Hecke eigensystem, over one
ample centre-cut window) are equal. **Realization**: every irreducible cuspidal subrepresentation `M` has
a constituent `V` whose `K`-finite part is exactly the preimage of `M` under the subcarrier projection.
Together they say the constituents and the irreducible subrepresentations determine each other.

## 2. The homes

Three new modules, no insertions, no promotions:

| order | module | why there |
|---|---|---|
| E | `Cusp/CutArchDerivatives.lean` | the archimedean calculus on the cut; its premises are `ArchDerivCasimir{Complex}`, `ArchDerivRightConv{Complex}`, `LeftCasimirTestFn` and AF121's `ConstituentCutFiniteness` |
| F | `Cusp/CutWeightIterate.lean` | the iterate subject; beside E and `Cusp/ConstituentCutFiniteness.lean` |
| G | `Cusp/ConstituentDetermination.lean` | the constituent/subrepresentation correspondence; above `Cusp/SpectrumConstituentClosure.lean` and `Cusp/SpectrumSubrep.lean` |

Each module's import list is the union of its rows' premise modules (`premise_imports.py`), so every
proof is writable where it sits. No module of the three is in another's import closure, so the orders
are independent.

## 3. What is deliberately not in this set

* `TateCurve.lineCoeff_eq_zero` (142) and `ModularCurve.rep_tateModule_jOne_comm` (24) — the
  definition-layer deferrals of SET-AF112, which need their `Def_*` surface first.
* `WeierstrassCurve.bijOn_cyclicQuotientJ_isRoot_modularPolynomial_of_transcendental_j` (1,133) and
  `ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` (36) — false ready rows (MD-005 and the
  FR-0047 shadow).
* The four `leaves_rank` rows — other namespaces, 1,635 silo.

No promotion is needed: every row's premises are public (the definition layer too), and no pin-public
declaration of the three `S_` files is held `private` in the port. The one caveat the orders carry is
the opposite of a promotion — `port_advise` reports the twins' 77 shared declarations and the 28
tier-1 substitutions of F, and those must be imported, not restated.

## 4. Dispatch

| wave | orders | why |
|---|---|---|
| 1 | E, F, G | three disjoint new files, scaffolds in the tree and checker-wired |

| module | checker, scaffold |
|---|---|
| `Cusp/CutArchDerivatives.lean` | 7 ok / 0 / 0 |
| `Cusp/CutWeightIterate.lean` | 2 ok / 0 / 0 |
| `Cusp/ConstituentDetermination.lean` | 2 ok / 0 / 0 |

Orders: `lean/tmp/af122/WO-E.md`, `WO-F.md`, `WO-G.md`, under the shared brief `WO-PREAMBLE.md`; each
with its declaration inventory `inventory-<X>.md` (pin line, kind, port status) and premise map
`premises-<X>.md`.

## 5. Gates

Per order: `check_port --force` **0 mismatch / 0 missing**, every headline `ok`; the module's own
`lake build` under the set's `flock`, silent apart from the `sorry` it is filling; `#print axioms` on
every headline → `[propext, Classical.choice, Quot.sound]`; `dedup.py` / `move_dead.py` on the module; no
`sorry` at landing, no `maxHeartbeats` override. No tree build.

Set end: the three modules built, a `spec/` consumer zone green, the shelf re-read (§7), and the landing
table in §6.

## 6. The landing table

One wave, three orders, three agents; the manager wrote the three scaffolds, the consumer zone, and the
two duplication decisions below.

| order | declared | module lines | net new | build | axioms | checker (`ok/mis/miss`) | dedup |
|---|---|---|---:|---:|---|---|---|---|
| E | 7 headlines + 6 engine (4 public, 2 private) | 260 → 523 | +263 | exit 0, silent | 7 / 7 clean | 11 / 0 / 0 | 0 |
| F | 2 headlines + 59 private engine declarations | 130 → 1,380 | +1,250 | exit 0, silent | 2 / 2 clean | 2 + 59 private / 0 / 0 | 0 clusters (`move_dead`: the pin's own unused `stableRep_apply`, kept as a pin row) |
| G | 2 headlines + 18 engine (16 public, 2 private) | 113 → 649 | +536 | exit 0, silent | 2 / 2 clean | 18 / 0 / 0 | 0 |

The eleven headlines are all axiom-clean (`[propext, Classical.choice, Quot.sound]`); the three modules
are silent with no `sorry` and no cap override. F's engine is the one place the set had to *choose*
rather than transcribe: the pin's second `S_` file re-proves its `step` (137 lines) as the `ofChar`
instance of the first file's `step_gen`, and the second headline's frozen `hreal : ∀ v, v.IsReal` is
exactly what closes `step_gen`'s existential family to `ArchTypeFamily.ofChar K (χ' (n ± 2j))` — so both
headlines run on the single `step`, and the 691 duplicate lines the plan priced are not written. The
port's 53 `IsFactorizableTestFn.lift*` rows replace the pin's 53 `g5*` rows (bodies read, same functions).

**Two deliberate duplicates, recorded rather than cut.**

* **`det_centralScalar`** (E): the two port copies are in `Adelic/WhittakerRightConvBound.lean` (as
  `RightConvGrowth.Invariance.det_centralScalar`, public) and `Adelic/RankinSelbergTorusIntegral.lean`
  (`RankinSelberg.SPart.det_centralScalar`, public), and neither is in E's import closure. The order
  wrote the pin's own four-line proof as a `private` helper instead of importing a `RankinSelberg`-sized
  module for four lines. Retire it — by importing, or by promoting one shared copy to a module above
  both — when a wave next opens the central-scalar subject.
* **`stdPins`** (G): the pin spells the binder differently in the two files — `stdPins F D` in G's row-1
  file, `stdPins D` (with `F` a section variable) in E's and A's files. `check_port` compares statement
  text, so a single port copy cannot serve both: A's promotion (`CuspidalConstituent.SmoothCuspEngine.stdPins`,
  `F` implicit) is right for its own rows and G's local `AutomorphicForm.stdPins` (`F` explicit, pin `:37`)
  is right for its. The pin itself carries one such copy per file, which is the same pattern. The clean
  fix, if the two are ever merged, is to hoist one abbreviation above the `variable {F}` scope with an
  explicit binder and re-point both; not worth a hub edit for four lines now.

## 7. After the landing — the forecast

Forecast with `--port` on the eleven rows before the wave, confirmed by the same read after the bodies
landed (identical to the line):

| figure | read (§0) | after the set (forecast = measured) |
|---|---:|---:|
| `needed [F terminal]` | 138 / 65,631 | **127 / 62,092** |
| AF in `needed` | 44 / 14,539 | **33 / 11,000** |

The eleven nodes and 3,539 silo are exactly the set's own silo. The shelf the set makes ready is nine AF
rows, ≈3,000 silo — the **archimedean Casimir and highest-weight** subject (`neg_le_casimir_re_…`, 733;
`casimirBar_eq_conj_and_sl2Invariant_…`, 695; the Casimir eigenvector rows 318/177/173; the derivative
bounds 316/308) together with three small ones (273, 123, 52). One story, the natural next set — and the
last big block of the `CuspidalConstituent` cut subject before the `ModularCurve` side of the cone.

## 8. Plan vs actual

| | planned net | landed net | declared | checker `ok` |
|---|---:|---:|---:|---:|
| E | 443 | 263 | 7 headlines + 6 engine (4 public, 2 private) | 11 |
| F | 1,536 | 1,250 | 2 headlines + 59 private engine | 2 (+59 private) |
| G | 478 | 536 | 2 headlines + 18 engine (16 public, 2 private) | 18 |
| **sum** | **2,457** | **2,049** (−17 %) | **94** | **31** |

The 17 % undershoot is E: its seven rows turned out to share more than `port_advise` could see — the
real/complex twin pairs are the same proof with two substitutions, so the "seven rows, 16 declaration
groups" reading was a 443-line budget for roughly 263 lines of distinct mathematics. F undershot by 19 %
because the second pin `S_` file's `step` (137 lines) is the `ofChar` instance of the first's `step_gen`
and was not transcribed, and G overshot by 12 % because its `Nesting` engine needed two intermediate
equality criteria the pin states inline.

**Two things this set fixed outside its modules**, both surfaced by the orders and both project-wide:

* **`spec/lean_parser.py`'s `ENCLOSE_RE`** read an `end`'s optional name with `\s+`, which crosses a
  newline: on `end` followed by `end Foo` the second `end` was swallowed and every later declaration was
  attributed to a namespace Lean had already closed. Order F hit it and restructured its module to avoid
  it; the fix is `[ \t]+` in that group, `statement_db selftest` passes, the statement corpus was rebuilt
  (`statement_db.py build`, 38 s), and the seven AF modules plus the one wired module carrying the
  pattern re-check to identical counts (FR-0367).
* **`AlgebraicCurve/Defs/LocalResidue.lean`** carried eight `unusedSectionVars` warnings (the `K`
  instance is in scope but unused in those statements) which every cascade through that module printed
  into the set's build logs. Fixed with eight declaration-scoped `omit [HasCanonicalLocalResidueKStar K F] in`
  — no block-wide silencing — and the module rebuilt silent (FR-0364 records the same drift class).

# SET-AF121 — the isotypic cut: invariance, finiteness, and the Whittaker bound

**Status: landed (2026-11-30) — 12 rows, 2,573 net new lines, all gates green.** The next set of the AF column in the D–S cone, scoped per
[../deligneSerre/TOPIC-scoping-a-ds-set.md](../deligneSerre/TOPIC-scoping-a-ds-set.md) with
`--include-leaves`. The previous AF set (SET-AF120) was the ample-window project, one 11,465-silo row;
this set takes the **consumer row chain that the ample-window row left on the shelf** — twelve rows,
3,479 silo, in four orders over four new modules, one wave.

| # | order | rows | silo | net new | module |
|---|---|---:|---:|---:|---|
| A | the isotypic cut of a cusp constituent | 4 | 728 | 614 | `AutomorphicForm/Adelic/Cusp/ConstituentCutFiniteness.lean` (new) |
| B | the eigenspace slice of the cut | 5 | 908 | 781 | `AutomorphicForm/Adelic/Cusp/SpectrumEigenspaceDecomposition.lean` (new) |
| C | growth of `rightConv`, and the Whittaker bound | 2 | 1,623 | ≈1,100 | `AutomorphicForm/Adelic/WhittakerRightConvBound.lean` (new) |
| D | height-weighted `L²` of `rightConv` on a Siegel window | 1 | 220 | ≈200 | `AutomorphicForm/Adelic/Siegel/RightConvHeightIntegral.lean` (new) |
| **total** | | **12** | **3,479** | **≈2,700** | 4 new modules, no insertions |

Correction carried in place: the table's first row of C (`exists_norm_rightConv_le_mul_max_ideleNorm_det_pow`,
227 silo) is a *premise* of C's Whittaker row, so it is in C's order rather than in a fourth one — a
separate order for it would be a 200-line dispatch followed by a hard dependency.

## 0. The read

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json > build/shelf121.json
```

| figure | value |
|---|---:|
| `needed [F terminal]` | **150 / 69,110** |
| frontier (union) | 2,295 / 1,053,081 |
| needed_literal | 164 / 84,936 |
| ready rows, all namespaces | **12 / 8,187** |
| leaves, all namespaces | **4 / 1,635** |
| withheld by the FR-0044 guard | 6 / 1,970 |
| cone / avoided | 2,103 / 982,173 · 140 / 74,620 |

**The delta is an interval, not a set.** SET-AF119's read was 160 / 95,332 after its landing; between
that read and this one the ample-window project (SET-AF120, the 11,465-silo `_ample` row, five new
Siegel modules) and the ray-class work (`NumberField/RayClass`, `CompletedRayL`) both landed, and this
read was not repeated in between. The drop is their sum: 150 / 69,110. What the delta *does* say is
that the AF shelf is now **only consumers**: the twelve ready rows are all one or two premises above
the ported frontier, and every one of them is the next step of a chain the ample-window row opened.

**The ready shelf, quoted whole** (both blocks; the `leaves_rank` block is printed as a block, not
merged into the ready count):

| row (prefixes dropped) | silo | prem | what it is |
|---|---:|---:|---|
| `WeierstrassCurve.bijOn_cyclicQuotientJ_isRoot_modularPolynomial_of_transcendental_j` | 1,133 | 20 | deferred (false ready, MD-005) |
| `AutomorphicForm.CuspidalSpectrum.exists_slice_sub_mem_eigenspace_orthogonal` | 364 | 10 | **B** |
| `AutomorphicForm.finiteDimensional_inf_levelInvariantSubmodule_inf_archCutSubmodule_of_isCuspConstituent` | 240 | 5 | **A** |
| `AutomorphicForm.exists_norm_rightConv_le_mul_max_ideleNorm_det_pow` | 227 | 4 | **C** |
| `AutomorphicForm.integrableOn_norm_rightConv_sq_mul_archHeight_pow_mul_ideleNorm_rpow_inter_centreCutSiegelSet` | 220 | 5 | **D** |
| `AutomorphicForm.CuspidalSpectrum.exists_le_iSup_rightConv_eq_smul_of_finiteDimensional` | 188 | 2 | **B** |
| `AutomorphicForm.CuspidalConstituent.rightConv_mem_isotypicCuspSubmodule_inf_archCutSubmodule` | 181 | 5 | **A** |
| `AutomorphicForm.CuspidalSpectrum.finiteDimensional_of_le_cuspKFiniteSubmodule_of_toCuspSubcarrier_mem_of_isIrreducibleCuspSubrep` | 172 | 9 | **B** |
| `TateCurve.lineCoeff_eq_zero` | 142 | 3 | deferred (definition layer) |
| `AutomorphicForm.CuspidalSpectrum.exists_isArchBiFinite_flat_isCompactOperator_lift_rightConv_apply_ne_zero` | 69 | 3 | **B** |
| `ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` | 36 | 2 | deferred (false ready, shadow premise) |
| `ModularCurve.rep_tateModule_jOne_comm` | 24 | 1 | deferred (definition layer) |

`leaves_rank` (its own block, four rows): `NumberField.exists_continuousOn_exp_eq_rayClassLSeries`
(684), `TateCurve.point_mul_eq_add_of_norm_le_one` (471), `TateCurve.point_mul_eq_add_of_norm_eq_one`
(247), `NumberField.ncard_primesOver_eq_finrank_of_isCyclotomicExtension_of_absNorm_modEq_one` (233).
None is AF; all four are deferred to their own namespaces.

Withheld (6 / 1,970) are all the pruned complex-analytic set's subject; not this column's work.

**Why the set is larger than the eight plain ready AF rows.** The eight are a *chain*, not a leaf set:
forecasting with `--port` on the eight, the shelf immediately yields five more AF rows
(`exists_norm_whittakerCoefficient_rightConv_diagOne_mul_le_…` 1,396, `exists_eq_rightConv_of_mem_cut`
204, `exists_ne_zero_mem_cuspKFiniteSubmodule_toCuspSubcarrier_mem_…` 115,
`mem_of_isCuspConstituent_of_mem_of_forall_exists_setLIntegral_…` 103), and the round after that yields
eleven. The set therefore cuts **twelve** — the eight plus the four whose only missing premise is one
of the eight. Order D takes the `integrableOn…` row, which was already ready: its subject is the
Siegel-window side of the `L²` bound, not the cut, but it is the last ready AF row and it is disjoint.

**Silo is not content.** `port_advise` + `port_plan` price the twelve at 3,259 raw → **≈2,500 net new**
(0.78×): A 728 → 614, B 908 → 781, C 1,623 → ≈1,100 (the Whittaker row alone is 1,396 raw → **898**
net, 37 of its 92 declarations already statement-identical in the port), D 220 → ≈200. This is a consumer set like
SET-AF117's 0.53×, not a transcription set.

## 1. The stories

### A — the isotypic cut of a cusp constituent (728 silo, 614 net)

`rightConv` by a factorizable test function that is archimedean-bi-finite and level-invariant
preserves the intersection `isotypicCuspSubmodule ⊓ archCutSubmodule`; for a cusp constituent the
intersection with `levelInvariantSubmodule N` is finite-dimensional; every member of that
finite-dimensional cut is itself a `rightConv` of a member by a factorizable test function; and
membership in a cusp constituent follows from an `L²` approximation of the function by finite linear
combinations of translates of one member over an *ample* centre-cut Siegel window.

The mathematical content is the archimedean cut: `archCutSubmodule tys` is what makes the space
finite-dimensional, and the `L²`-approximation form is the criterion SET-AF120's ample-window row
made available. Four rows, one new module; the first is the operator form of SET-AF119A's `convOp`
statement (which assumes the test function is unit-factorizable above `tys`, a stronger hypothesis).

### B — the eigenspace slice of the cut (908 silo, 781 net)

The spectral statements the D–S route reads out of the compact operator of SET-AF119C: an
eigenvector of the lifted operator `Tc` is realised by a genuine `rightConv`-eigenvector of the cut
(`exists_slice_sub_mem_eigenspace_orthogonal`, whose proof is the set's only engine: the orthogonal
projection onto the high part of the spectrum, `exists_eigen_family`); a finite-dimensional
rightConv-stable subspace inside the cut splits into eigen-submodules with nonzero eigenvalues; a
subspace of the `K`-finite cusp module whose subcarrier classes lie in an irreducible cusp
subrepresentation is finite-dimensional; and a nonzero closed cuspidal subrepresentation owns a
nonzero `K`-finite vector.

### C — growth of `rightConv`, and the Whittaker bound (1,623 silo, ≈1,100 net)

The last big analytic row of the automorphic side: the Whittaker coefficient of `rightConv φ f` at
`diagOne a * k`, with `a` of trivial finite part, decays at every infinite place like
`‖a w‖ ^ (-m)` for every `m`, uniformly over the maximal compact. Its proof expands the coefficient
as a full derivative chain along the unipotent (`Lop`, `fT`, `coeff`, `xs`) and bounds term by term.
Its growth input — `exists_norm_rightConv_le_mul_max_ideleNorm_det_pow`, the polynomial growth of the
right convolution in `max ‖det g‖ ‖det g‖⁻¹` — is the order's first row and its own pin node.

The Whittaker row is the one whose prelude the port already holds under other names: 37 of its 92
declarations are statement-identical in `Adelic/WhittakerDiagOne.lean`,
`Adelic/WhittakerNormBound.lean`, `Cusp/CutWeightDecomposition.lean` and
`NumberField/TateGlobal/IdeleNormValues.lean`, 456 pin lines in all. The order imports them by their
port names (the full map is `inventory-C.md` in its work order).

## 2. The cut and the homes

Three new modules, no insertions, no promotions (the two candidates are recorded in §3). The homes are
by subject and above the proof's premises — each module's import list is exactly the union of its
rows' premise modules (`premise_imports.py`), which is what makes the proof writable there:

| order | module | why there |
|---|---|---|
| A | `Cusp/ConstituentCutFiniteness.lean` | the constituent side of the cut; the port's `Cusp/Constituent*.lean` family |
| B | `Cusp/SpectrumEigenspaceDecomposition.lean` | the spectrum side; beside `Cusp/SpectrumLift.lean` and `Cusp/CompactOperatorAPI.lean` |
| C | `Adelic/WhittakerRightConvBound.lean` | the Whittaker-and-growth subject; beside `Adelic/WhittakerNormBound.lean` |
| D | `Siegel/RightConvHeightIntegral.lean` | the Siegel-window side; beside `Siegel/RightConvLpTwoBound.lean` |

No module of the three is in another's import closure: A and B are disjoint, C imports neither (its
growth row is ported inside C, and its two premises are the port's `RightConvDerivatives`/
`WhittakerNormBound`/`TateGlobal` modules).

## 3. What is deliberately not in this set

* `TateCurve.lineCoeff_eq_zero` (142) and `ModularCurve.rep_tateModule_jOne_comm` (24) — the
  definition-layer deferrals of SET-AF112 (the `TateCurve`/`padic Tate module` Def nodes), which need
  their `Def_*` surface first.
* `WeierstrassCurve.bijOn_cyclicQuotientJ_isRoot_modularPolynomial_of_transcendental_j` (1,133) and
  `ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` (36) — false ready rows (MD-005 and the
  FR-0047 shadow), not reachable until their premise markers are corrected.
* The four `leaves_rank` rows — other namespaces, 1,635 silo, untouched.

**Promotion candidates found in the ground pass, deferred:**

* `AutomorphicForm.CuspidalConstituent.Spine.prodPins` — `private` in `Cusp/ConstituentSpine.lean`,
  4 lines; the pin's `stdPins` of A's `finiteDimensional…` row is the same record. A's order writes
  the pin's local `abbrev` instead of opening the hub; promote on the next pass over that module.
* `NumberField.TateGlobal.exists_archIdele_norm_eq` — `private` in
  `NumberTheory/NumberField/TateGlobal/IdeleNormValues.lean`, 23 lines, and C's Whittaker row uses the
  pin's `exists_archIdele_norm_eq` in its `ubnd` engine. Same treatment: report if the proof cannot be
  written against the public copy.

## 4. Dispatch

| wave | orders | why |
|---|---|---|
| 1 | A, B, C, D | four disjoint files; each scaffold is in the tree and checker-wired, so the orders are independent even though C's growth row would otherwise gate its Whittaker row |

All three scaffolds were written by the manager (statements verbatim from the wrappers, `sorry`
bodies) and are in the tree at `0 mismatch / 0 missing`:

| module | checker, scaffold |
|---|---|
| `Cusp/ConstituentCutFiniteness.lean` | 4 ok / 0 / 0 |
| `Cusp/SpectrumEigenspaceDecomposition.lean` | 5 ok / 0 / 0 |
| `Adelic/WhittakerRightConvBound.lean` | 2 ok / 0 / 0 |
| `Siegel/RightConvHeightIntegral.lean` | 1 ok / 0 / 0 |

Each order's work order is `lean/tmp/af121/WO-<A|B|C>.md` with the shared brief `WO-PREAMBLE.md`,
its declaration inventory `inventory-<A|B|C>.md`, and `rows-<A|B|C>.txt`.

## 5. Gates

Per order: `check_port --force` **0 mismatch / 0 missing**, every headline `ok`; the module's own
`lake build` under the set's `flock`, silent apart from the `sorry` it is filling; `#print axioms` on
every headline → `[propext, Classical.choice, Quot.sound]`; `dedup.py` / `move_dead.py` on the module;
no `sorry` at landing, no `maxHeartbeats` override. No tree build.

Set end: the three modules built, the consumers in `spec/` green, the shelf re-read (§7), and the
landing table in §6.

## 6. The landing table

One wave, four orders, four agents. Every order wrote its own module (no insertion, no existing file
edited by a worker); the manager wrote the four scaffolds, the consumer zone, the one promotion and the
two markers.

| order | declared | module lines | net new | build | axioms | checker (`ok/mis/miss`) | dedup |
|---|---|---|---:|---:|---|---|---|---|
| A | 4 headlines + 9 public engine + 4 private (17) | 176 → 778 | +602 | exit 0, silent | 4 / 4 clean | 13 / 0 / 0 (12 before the manager's `stdPins` promotion) | 1 intra-module shape cluster (the pin's own `Surj.main` + wrapper pair, kept) |
| B | 5 headlines + 1 public engine + 2 private (8) | 202 → 911 | +709 | exit 0, silent | 5 / 5 clean | 6 / 0 / 0 | 0 |
| C | 2 headlines + 51 engine declarations (53) | 104 → 1,175 | +1,071 | exit 0, silent | 2 / 2 clean | 59 / 0 / 0 | 1 intra-module shape cluster (headline ≡ `RightConvGrowth.solution`, the pin's own wrapper/silo pair, kept) |
| D | 1 headline + 7 public engine (8) | 71 → 262 | +191 | exit 0, silent | 2 / 2 clean | 8 / 0 / 0 | 0 |

`scaffold_audit` reads `complete` on B. On C it reads 103 pin publics on the wire — 59 declared here,
40 satisfied by the import closure, 2 reported `MISSING` (`unipotentGL2_algebraMap`, the port's
`unipotentGL2_algebraMap_eq_globalPoints` in `WhittakerSystem.lean`; and `exists_archIdele_norm_eq`, the
promotion renamed `exists_arch_norm_eq`), both recorded renames, so complete modulo the name tier. On A and D it reports rows the port holds elsewhere. On A it reports one `MISSING` (`centreCutSiegelSet_mono_left`,
pin :160), which is the port's `DetBand.window_mono` under its own name — the row is in the module's
header as a recorded substitution, so this is the tool's name tier, not an omission. On D it reports
`dn_pos` and `continuous_dn` the same way: the port holds those statements in
`PeterssonSlabPairing`/`PeterssonSelfPairing`, the former outside D's import closure and the latter
`private`, so D's proof uses the pin's own one-line term (recorded in the module and in the frictions
log).

**Linter discipline.** Four declaration-scoped `set_option linter.unusedVariables false in` are in the
set (one in A, two in B): each sits on a headline whose *frozen* statement binds hypotheses the pin's own
proof does not consume (`hd`/`hcov` in B's slice and nonzero-subrep rows, `hd₁` in A's invariance row). No
block-wide silencing, no `set_option maxHeartbeats`, and no `sorry` in any of the four modules. C needed
none: its pin binds nothing unused.

**Manager's share.** The four scaffolds (statements verbatim from the wrappers, `sorry` bodies, checker
`0 / 0` from the first minute), the consumer zone (`spec/SetAF121Consumer.lean`, three zones), the
`stdPins` promotion out of `private` in order A (12 → 13 checked declarations, so the public engine's
statements are readable), the `exists_arch_norm_eq` promotion in `TateGlobal/IdeleNormValues.lean` (with
its `own:` marker), and the carry-forward entries.

## 7. After the landing — the forecast

Forecast before the wave with `--port` on the twelve rows (the dual of `--unport`), and the same read
run again after the bodies landed; the two agree to the line, so the table below is both the forecast
and the measurement:

```bash
cd tools/deps
P=""; for n in $(cut -f1 ../../lean/tmp/af121/rows-*.txt); do P="$P --port $n"; done
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 $P --json > build/shelf121-post.json
```

| figure | read (§0) | after the set (forecast = measured) |
|---|---:|---:|
| `needed [F terminal]` | 150 / 69,110 | **138 / 65,631** |
| AF in `needed` | 56 / 18,018 | **44 / 14,539** |

The twelve nodes and 3,479 silo lines are exactly the set's own silo, so the set consumes all of what
it cut and nothing else moves. The shelf the set makes ready is the next one — ten AF rows, ≈4,100
silo:

| row (prefixes dropped) | silo |
|---|---:|
| `CuspidalConstituent.exists_iterate_lower_mem_cut_and_iterate_raise_mem_cut_of_hasArchCharacterAt` | 1,416 |
| `CuspidalConstituent.iterate_lower_mem_cut_ofChar_and_iterate_raise_mem_cut_ofChar` | 929 |
| `eq_of_isCuspConstituent_of_cuspConstituentMeets_of_coversModCentre` | 340 |
| `CuspidalSpectrum.exists_isCuspConstituent_forall_mem_iff_toCuspSubcarrier_mem_of_isIrreducibleCuspSubrep` | 251 |
| `CuspidalConstituent.exists_norm_le_mul_ideleNorm_det_rpow_of_isCuspConstituent` | 148 |
| `CuspidalConstituent.exists_forall_norm_foldr_archDerivAtComplex_le_of_mem_cut` | 110 |
| `CuspidalConstituent.isArchSmoothAt_and_continuous_foldr_archDerivAt_of_mem_cut` | 87 |
| `CuspidalConstituent.isArchSmoothAtComplex_and_continuous_foldr_archDerivAtComplex_of_mem_cut` | 87 |
| `CuspidalConstituent.isArchSmoothAtComplex_and_continuous_archDerivAtComplex_and_archCasimirAtComplex_mem_of_mem_cut` | 60 |
| `CuspidalConstituent.isArchSmoothAt_and_continuous_archDerivAt_and_archCasimirAt_mem_of_mem_cut_ofChar` | 56 |
| `CuspidalConstituent.isArchSmoothAt_and_continuous_archDerivAt_and_archCasimirAt_mem_of_mem_cut` | 55 |

That is the `CuspidalConstituent` cut-weight subject (the archimedean smoothness and derivative bounds
on the cut) plus the two heavy iterate rows — one story, and the natural next set. It is priced at
≈4,100 silo (≈3,000 net), one wave of three orders.

The ready shelf also still carries the two false-ready `WeierstrassCurve`/`ModularCurve` rows, the two
definition-layer deferrals (`TateCurve.lineCoeff_eq_zero`, `ModularCurve.rep_tateModule_jOne_comm`) and
the four `leaves_rank` rows — none of them AF and none of them moved by this set.

## 8. Plan vs actual

| | planned net | landed net | declared | checker `ok` |
|---|---:|---:|---:|---:|
| A | 614 | 602 | 17 (4 headlines + 9 public engine + 4 private) | 13 (12 + the `stdPins` promotion) |
| B | 781 | 709 | 8 (5 headlines + 1 public engine + 2 private) | 6 |
| C | ≈1,100 | 1,071 | 53 (2 headlines + 51 engine) | 59 |
| D | ≈200 | 191 | 8 (1 headline + 7 engine) | 8 |
| **sum** | **≈2,695** | **2,573** (−5 %) | **86** | **86** |

The estimate held within 5 % order by order, which is the usual accuracy of a consumer set priced by
`port_advise` — the error is one-sided and small because the substitutions (456 pin lines in C alone)
were imported rather than restated. Two plan deviations, both recorded above:

* **the two `stdPins`/`exists_arch_norm_eq` promotions**: the plan said both were deferred, but A's
  `stdPins` turned out to be mentioned in the *statement* of a public engine declaration and C's
  `exists_archIdele_norm_eq` in the `ubnd` engine, so both were promoted during the wave (the first by
  the manager as a `private` removed, the second with an `own:` marker). Neither was a cascade: 8 s and
  one module.
* **the engine attribution of B**: the order said the slice row carries `exists_eigen_family`; the pin
  has it in the decomposition row's `S_` file. The worker found it, the module docstring was corrected,
  and the statement set is unchanged.

The set also produced four friction entries (FR-0358 … FR-0366) — the build-target prefix, a killed
build holding the lock, a statement-sharing-line extraction bug in the ground pass, a substitution
outside the home's import closure, and the v4.34 drift the orders met (`prod_le_prod₀`,
`LinearEquiv.finiteDimensional`, `orthogonalProjectionOnto`, `AdeleRing` as a `def`).

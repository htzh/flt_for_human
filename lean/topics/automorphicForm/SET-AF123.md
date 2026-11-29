# SET-AF123 — the Casimir on a constituent, the derivative bound, and two consumers

**Status: landed (2026-11-30) — 9 rows, 2,094 net new lines, all gates green.** The next set of the AF column in the D–S cone, scoped per
[../deligneSerre/TOPIC-scoping-a-ds-set.md](../deligneSerre/TOPIC-scoping-a-ds-set.md) with
`--include-leaves`. SET-AF122's landing left nine ready AF rows; this set takes **all nine**, 3,116 silo,
in three orders over three new modules, one wave.

| # | order | rows | silo | net new | module |
|---|---|---:|---:|---:|---|
| H | the Casimir on a constituent: highest-weight bound and kernel | 2 | 1,428 | 895 | `AutomorphicForm/Adelic/Cusp/CasimirBounds.lean` (new) |
| I | the Casimir eigenvalue on a constituent | 3 | 668 | 521 | `AutomorphicForm/Adelic/Cusp/CasimirEigenvalue.lean` (new) |
| J | the archimedean derivative bound and its consumers | 4 | 1,020 | 743 | `AutomorphicForm/Adelic/Cusp/CutDerivBounds.lean` (new) |
| **total** | | **9** | **3,116** | **2,159** | 3 new modules, no insertions |

## 0. The read

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json > build/shelf123.json
```

| figure | value |
|---|---:|
| `needed [F terminal]` | **127 / 62,092** |
| frontier (union) | 2,272 / 1,022,460 |
| ready rows, all namespaces | **14 / 6,169** |
| leaves, all namespaces | **4 / 1,635** |
| withheld by FR-0044 | 6 / 1,970 |
| cone / avoided | 2,103 / 982,173 · 140 / 74,620 |

This read is SET-AF122's post-landing read (its eleven rows removed 3,539 silo and left `needed` at
127 / 62,092). **All nine AF ready rows are the ones that set made ready** — the Casimir and
highest-weight block of the `CuspidalConstituent` cut subject.

**The ready shelf, quoted whole.**

| row (prefixes dropped) | silo | prem | what it is |
|---|---:|---:|---|
| `WeierstrassCurve.bijOn_cyclicQuotientJ_isRoot_modularPolynomial_of_transcendental_j` | 1,133 | 20 | deferred (false ready, MD-005) |
| `CuspidalConstituent.neg_le_casimir_re_of_highestWeight_of_isCuspConstituent_of_isComplex` | 733 | 13 | **H** |
| `CuspidalConstituent.casimirBar_eq_conj_and_sl2Invariant_of_casimir_eq_zero_of_isCuspConstituent_of_isComplex` | 695 | 11 | **H** |
| `CuspidalConstituent.exists_forall_isArchSmoothAtComplex_and_archCasimirAtComplex_eq_smul_of_isCuspConstituent` | 318 | 3 | **I** |
| `CuspidalConstituent.exists_forall_norm_archDerivAt_le_of_mem_cut_ofChar_of_forall_isReal` | 316 | 4 | **J** |
| `CuspidalConstituent.exists_forall_norm_archDerivAt_le_of_mem_cut_of_forall_hasArchCharacterAt` | 308 | 4 | **J** |
| `CuspidalConstituent.mem_iSup_isCuspConstituent_of_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_rightConv_eq_smul` | 273 | 18 | **J** |
| `CuspidalConstituent.exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent_of_forall_isReal` | 177 | 4 | **I** |
| `CuspidalConstituent.exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent_of_exists_isComplex` | 173 | 3 | **I** |
| `TateCurve.lineCoeff_eq_zero` | 142 | 3 | deferred (definition layer) |
| `CuspidalConstituent.exists_norm_whittakerCoefficient_le_mul_ideleNorm_det_rpow_of_isCuspConstituent` | 123 | 1 | **J** |
| `ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` | 36 | 2 | deferred (false ready, shadow premise) |
| `ModularCurve.rep_tateModule_jOne_comm` | 24 | 1 | deferred (definition layer) |

`leaves_rank` (its own block, four rows, all non-AF): `NumberField.exists_continuousOn_exp_eq_rayClassLSeries`
(684), `TateCurve.point_mul_eq_add_of_norm_le_one` (471), `TateCurve.point_mul_eq_add_of_norm_eq_one`
(247), `NumberField.ncard_primesOver_eq_finrank_of_isCyclotomicExtension_of_absNorm_modEq_one` (233).
Withheld (6 / 1,970) is the pruned complex-analytic subject.

**Silo is not content.** 3,116 raw → **2,159 net new** (0.69×): H 1,428 → 895 (449 of its two rows' lines
are proved twice — they are one development), I 668 → 521 (56 lines already in the port, 9
substitutions), J 1,020 → 743 (25 lines in the port). The definition layer is ported (`ArchDerivCasimir{Complex}`,
`ProductionPinsGeneral`, `CuspidalConstituent`, `TateGlobalZeta`, `RowIsometryInvariance`,
`WhittakerCoefficient`, `AdelicTraceFin`), so no `Def_*` work.

## 1. The stories

### H — the Casimir on a constituent at a complex place (1,428 silo, 895 net)

Two rows about the Casimir's spectrum. At a highest-weight vector of a constituent's archimedean module
the real part of the Casimir eigenvalue is bounded below (`neg_le_casimir_re_of_highestWeight_…`) — the
positivity that makes the cuspidal spectrum discrete; and when the Casimir eigenvalue vanishes the
Casimir-bar eigenvalue is its complex conjugate and the archimedean `sl₂`-triple is `sl₂`-invariant
(`casimirBar_eq_conj_and_sl2Invariant_…`), so the kernel is a genuine lowest-weight module. The two share
449 lines of weight calculus: write it once.

### I — the Casimir eigenvalue on a constituent (668 silo, 521 net)

On the nonzero part of a constituent's cut the Casimir acts by a **single** scalar — the real-place
statement and its two companions (one for the case where a complex place exists, one for the complex
places themselves), all carrying the archimedean smoothness of the members with them.

### J — the archimedean derivative bound and two consumers (1,020 silo, 743 net)

The derivative bound on a cut vector of fixed archimedean character, in its two presentations
(`ArchTypeFamily.ofChar` and `HasArchCharacterAt₀`), then the two consumers it feeds: a right-convolution
eigenvector of the isotypic-and-arch-cut intersection lies in the supremum of the cusp constituents, and
the Whittaker coefficient of a constituent member grows at most like a power of the determinant norm.

## 2. The homes

Three new modules, no insertions, no promotions. Each module's imports are the union of its rows'
premise modules (`premise_imports.py`); the three are mutually disjoint, so the orders are independent:

| order | module | above |
|---|---|---|
| H | `Cusp/CasimirBounds.lean` | `Adelic/ArchCasimirComplex.lean`, `Cusp/CutArchDerivatives.lean`, `Adelic/Petersson{SelfPairing,SkewAdjunction}.lean`, `Siegel/SlabVolume.lean` |
| I | `Cusp/CasimirEigenvalue.lean` | `Adelic/ArchDerivRightConv.lean`, `Cusp/ConstituentCutFiniteness.lean`, `Cusp/CutArchDerivatives.lean`, `Adelic/RightConvComm/Action.lean` |
| J | `Cusp/CutDerivBounds.lean` | `Cusp/CutArchDerivatives.lean`, `Cusp/CutWeightIterate.lean`, `Cusp/ConstituentDetermination.lean`, the constituent and Whittaker modules |

## 3. What is deliberately not in this set

* `TateCurve.lineCoeff_eq_zero` (142) and `ModularCurve.rep_tateModule_jOne_comm` (24) — the
  definition-layer deferrals of SET-AF112.
* `WeierstrassCurve.bijOn_cyclicQuotientJ_isRoot_modularPolynomial_of_transcendental_j` (1,133) and
  `ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` (36) — false ready rows (MD-005, FR-0047).
* The four `leaves_rank` rows — other namespaces, 1,635 silo.

No promotion is needed: every premise is public, and no pin-public declaration of the seven `S_` files
is held `private` in the port.

## 4. Dispatch

| wave | orders | why |
|---|---|---|
| 1 | H, I, J | three disjoint new files; scaffolds in the tree and checker-wired (2 / 3 / 4 ok) |

Orders: `lean/tmp/af123/WO-H.md`, `WO-I.md`, `WO-J.md`, under the shared brief `WO-PREAMBLE.md`, with
`inventory-<X>.md` and `premises-<X>.md`.

## 5. Gates

Per order: `check_port --force` **0 mismatch / 0 missing**, every headline `ok`; the module's own
`lake build` under the set's `flock`, silent; `#print axioms` on every headline →
`[propext, Classical.choice, Quot.sound]`; `dedup.py` / `move_dead.py` on the module; no `sorry` at
landing, no `maxHeartbeats` override. No tree build.

## 6. The landing table

One wave, three orders, three agents; the manager wrote the three scaffolds, the consumer zone, one
promotion and the two surface-gate probes.

| order | declared | module lines | net new | build | axioms | checker (`ok/mis/miss`) | dedup |
|---|---|---|---:|---:|---|---|---|---|
| H | 2 headlines + 24 public engine + 2 private instances | 126 → 990 | +864 | exit 0, silent | 2 / 2 clean | **26 / 0 / 0** | 0 |
| I | 3 headlines + 14 private engine declarations | 124 → 561 | +437 | exit 0, silent | 3 / 3 clean | **3 / 0 / 0** | 0 |
| J | 4 headlines + engine (all private but `CutWindow.core`) | 191 → 984 | +793 | exit 0, silent | 4 / 4 clean | **5 / 0 / 0** | 0 |

**The surface gate, run on two orders.** De-privatising a module and re-checking tells the port which
of its private engine is pin mathematics:

* **H**: 26 ok / 0 mismatch / 2 missing under the probe — the 24 engine declarations were already public
  and all hash-match the pin; the two `missing` are the port's `Fintype`/`Nonempty ArchDirComplex`
  instances, which the pin supplies as an anonymous `D_…_DecidableEq` block. They stay `private` for now
  (no consumer yet); if a later module wants them, add `deriving DecidableEq, Fintype` to the inductive in
  `Adelic/ArchDerivCasimirComplex.lean` rather than a third private copy.
* **J**: 7 ok / 8 mismatch / 12 missing under the probe. The 8 mismatches are renames whose pin
  namespaces (`BddSlab25`, `RS11SMO3`) the module rectified to `CutDerivBound`/`CutWindow`; the 12
  missing are port-side helpers the pin does not have. One of the 7 ok rows, `CutWindow.core`, is the
  pin's own 130-line eigenvector-criterion engine, and promoting it is exactly what the gate is for — the
  next consumer (the sum decomposition of the same space) will cite it rather than re-derive it — so it
  was promoted (4 → 5 checked declarations); the other two `ok` rows are one-line trivialities and stay
  private.

No promotions were needed beyond that: every premise of the nine rows is public, and the definition
layer is ported.

**Two duplicate decisions, recorded in `CARRY-FORWARD.md`:** `det_unipotentGL2` (J) is the pin's
one-liner, whose only public port copy is outside J's import closure, so the private local copy stays;
`det_centralScalar` (SET-AF122's E) is the same story and already recorded there.

## 7. After the landing — the forecast

Forecast with `--port` on the nine rows before the wave, and the same read after the bodies landed —
identical to the line:

| figure | read (§0) | after the set (forecast = measured) |
|---|---:|---:|
| `needed [F terminal]` | 127 / 62,092 | **118 / 58,976** |
| AF in `needed` | 33 / 11,000 | **24 / 7,884** |

The nine nodes and 3,116 silo are exactly the set's own silo. What the set leaves ready is five AF rows,
≈2,017 silo — the second Casimir wave (`casimir_im_eq_zero_and_nonneg_and_lower_ne_zero_…` in its two
presentations, 454 + 454; `exists_eq_sum_su2String_highestWeight_of_mem_cut_of_isComplex`, 458; the
`rightConv`-eigenvector sum decomposition, 607; and a 44-line Casimir-eigenvalue variant). After that the
AF column is down to the `ModularCurve` side of the cone, which is 64 nodes / 38,485 lines of the
`needed` total.

## 8. Plan vs actual

| | planned net | landed net | declared | checker `ok` |
|---|---:|---:|---:|---:|
| H | 895 | 864 | 2 headlines + 24 public engine + 2 private instances | 26 |
| I | 521 | 437 | 3 headlines + 14 private engine | 3 |
| J | 743 | 793 | 4 headlines + engine (one public: `CutWindow.core`) | 5 |
| **sum** | **2,159** | **2,094** (−3 %) | **49** | **34** |

**Two things the surface gate and the frictions turned up:**

* **J's engine was over-private.** De-privatising J gives 7 ok / 8 mismatch / 12 missing: the eight
  mismatches are engine renames whose pin namespaces (`BddSlab25`, `RS11SMO3`) the module had rectified,
  the twelve missing are port-side helpers the pin does not have, and one of the seven `ok` rows is the
  pin's own 130-line eigenvector-criterion engine — promoted (`CutWindow.core`), because the next
  consumer of the criterion will cite it. H's probe read 26 ok / 0 / 2 missing (its engine was already
  public and pin-faithful); I's read 3 ok / 1 mismatch / 15 missing (its engine is a genuine interface
  over two instantiations, which the pin states inline — keeping it private is right).
* **two inventory drifts**: J's `Lo`/`Ra`/`archDerivAt_sub'` are the port's `OsAlg.lower`/`.raise`/
  `.archDerivAt_sub'` (a prefix-adding rename the tool cannot see), and I's two `_smul'` rows are in the
  port under another binder order (substitutions 11, not 9). Both cost nothing — the workers found the
  port copies — but they are recorded (FR-0370).

**Promotions.** One taken (the four `rightConv` laws of `Adelic/ArchDualCut.lean`, public now — the
register had flagged them and I was the next consumer); three recorded with their exact fix in
`CARRY-FORWARD.md` (`Fintype`/`Nonempty ArchDirComplex`, `det_unipotentGL2`, and I's local
`rightConv_smul_left`, which the promotion above makes redundant on that module's next pass).

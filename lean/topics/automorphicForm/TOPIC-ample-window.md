# The `_ample` window row — a project, not a set

**Status: landed (2026-11-30).** The last big AF row of the D–S cone, planned and then ported:
`AutomorphicForm.exists_setLIntegral_sub_sum_translate_sq_lt_of_agreesAwayFromFinite_of_coversModCentre_ample`
— **11,465 pin `S_` lines, 619 pin declarations, 42 premises, 9,682 new lines**. SET-AF116, -117, -118
and -119 each deferred it (§5 of their briefs) for the same reason: it is a project, and a set that cuts
part of a single node leaves a scaffold full of `sorry`s and no shelf delta to report. §6 is the landing.

## 0. The figures, measured

| figure | value |
|---|---:|
| pin `S_` lines / declarations | 11,465 / **619** |
| the pin's inlined F-level pairing block (pin 82–1107) | 1,108 lines, **already ported** |
| declarations already in the port (statement present) | 107 / 1,202 lines |
| **new declarations** | **500** |
| **new lines** | **9,682** |
| in-file name duplication (`dn`, `peterssonIntegral_*`, … re-declared per block) | 19 names / 212 lines |
| def layer (`def`/`abbrev`/`structure`) in the row | 61 declarations / 402 lines |
| graph premises | **42**, every one public and ported |
| declarations a later module must import, by *statement* | 128 (105 written by the row, 13 already public, 5 promoted) |
| — and by *proof* (the number that matters, see §6) | +12, found only once bodies were transcribed |

**The pin inlines another node.** Lines 449–1105 of the `S_` file are the F-level node
`AutomorphicForm.exists_sesqForm_eq_peterssonIntegral_of_isGenuineCuspRealizationAt_of_isFundamentalDomain`
transcribed whole, and the port already carries it (`AutomorphicForm/Adelic/PeterssonSlabPairing.lean`,
wired to that node's own pin file). So the row imports it instead of porting it, and the six rows a
pricing run reports as "new" there (`rt`, `dn`, `exists_norm_pow_mult_eq`, `coveredBy_of_forall`,
`main`, the private sesqui-linear headline) are those copies under other names and shapes. The same
holds for the 16 rows behind them: the checker compares port → pin, never pin → port, so nothing
outside the headline's proof closure has to be written.

The premise audit run for SET-AF119 reads **42 / 42 public**, spanning the
Whittaker dictionary (`WhittakerCoefficient`, `WhittakerSum`, `WhittakerPositivity`,
`WhittakerSmoothSummability`), the Siegel machinery (`Siegel/FiniteCover`, `Siegel/SlabCovering`,
`Siegel/SlabVolume`, `DetNormSlabFundamentalDomain`, `ProductionPinsTail`), the Fourier transform
(`AdelicFourier/{Space,SchwartzClosure,FourierInversion}`), the test-function rows (`TestFnTop`,
`RightConvRegularity`, `RightConvNeZero`, `RightConvolution`, `RightConvSupBound`), the
additive-character dictionary (`StandardAddChar/GlobalAndInfinite`, `AddCharLocalComponents`,
`GlobalAddChar/Circle`), the Hecke seam (`HeckeCosetSeam`), and the Iwasawa/Borel rows
(`AdelicIwasawa`, `MaximalCompactFactors`). **Nothing is missing** — this is a writer row, not a gate.

## 1. The mathematics

For a `K`-finite smooth family of cusp forms at level that agrees away from a finite set with a genuine
cusp realization of type `σ`, and an ample centre-cut Siegel window, the difference between the window's
`setLIntegral` of the squared unipotent-translate sum and the sum of the translates' `setLIntegral`s is
strictly bounded by the window's own mass — the "ample window" comparison that lets the pretrace formula
be evaluated by moving the sum inside the integral. It is the analytic input of the cuspidal-spectrum
trace computation the previous sets have been assembling.

## 2. The block map

The pin is one row whose body is 44 blocks (its own `section`/`namespace` boundaries). The large ones:

| pin line | block | lines |
|---:|---|---:|
| 82 | `SlabPairing` (the F-level block — **already ported**) | 1,108 |
| 1108 / 1913 | `MatchVectors`, `ExceptionalFinset` | 163 / 413 |
| 2539 / 6685 | `CutShape` (two blocks) | 475 / 332 |
| 3012 | `BorelDensity` | 851 |
| 3857 / 4189 | `CompactSlabComparison` (+ four later blocks) | 334 + 1,190 |
| 4278 / 4573 | `UnipotentAverage` (two blocks) | 304 / 527 |
| 5113 | `LocalInsertion` | 614 |
| 5968 | `KfSpan` | 181 |
| 7237 / 7426 / 7741 / 7936 | `LimitVector` (four blocks) | 1,100 |
| 8337 | `ArchInsertionNhds` | 1,460 |
| 10348 / 10682 | `Absorb`, `Exponents` | 213 / 403 |
| 11181 | `SiegelCovering.WindowSlab` | 268 |
| 11357 | the assembly and the headline | 110 |

## 3. The module split and the order plan

Five new modules under `AutomorphicForm/Adelic/Siegel/`, one per subject boundary of the pin. Order 1
is the vocabulary module and gates the rest; 2–5 import it.

| # | order | pin range | module | decls | lines | new | seam |
|---|---|---|---:|---|---:|---:|---:|
| 1 | the window's local data | 1108–3011 | `Siegel/AmpleWindowData.lean` | 135 | 1,890 | 117 | 48 |
| 2 | the compact slab comparison | 3012–4277 | `Siegel/CompactSlabComparison.lean` | 95 | 1,270 | 89 | 39 |
| 3 | the unipotent average and the `K`-finite span | 4278–7236 | `Siegel/UnipotentAveragePairing.lean` | 104 | 2,955 | 100 | 22 |
| 4 | the limit vector and the archimedean insertion | 7237–9752 | `Siegel/ArchInsertion.lean` | 86 | 2,560 | 84 | 7 |
| 5 | the peel, the absorption, and the headline | 9753–11465 | `Siegel/AmpleWindowComparison.lean` | 122 | 1,666 | 116 | — |
| **total** | | | **5 new modules** | **542** | **10,341** | **500** | |

Order 3 is two dispatch milestones over one file (split at the `KfSpan` block, pin 5968): 3a the
average and the local insertion, 3b the `K`-finite span and pairing covariance. The dispatch is three
waves: **1**; then **2, 3a, 4**; then **3b, 5**.

**The seam is the manager's.** 128 declarations in this row are imported by another module. They are
the scaffold: stated exactly as the pin states them, `sorry`-bodied, public, and not to be restated or
moved by an order, because the importing module's statements are written against them. Order 1's 48
seam rows are in the tree and green (`45 ok / 0 mismatch / 0 missing`); orders 2–4 have generator
skeletons to finish.

**Two structural decisions, both taken.**

1. **A chain of modules, not one.** The blocks are separable (each is consumed by the next and rarely
   back), so a chain of five modules with the block-boundary declarations made public is the cheap
   shape: each order builds on a stable `.olean`. The cost is that 105 pin-`private` declarations become
   public in their own module at the seams — the same trade SET-AF116 §4 made for `FujisakiCompact`.
2. **The headline lands in order 5**, and only there. The row's public surface is the `Theorems/`
   wrapper's statement; it is already scaffolded and `ok`, so the row is checked against the pin from
   the first milestone on.

## 4. Trap list for the orders

* **FR-0356 fires hard here.** Every `port_advise` substitution that matched a small `def` is a
  different function of the same type: pin `archTorus` was matched to the port's `nz`, `haarGL` to a
  general measure abbreviation, `detNorm` to `PeterssonSkewAdjunction.dn`. The row writes those at the
  pin's names; it does not import the lookalike.
* **The port's private prelude is promoted, not re-proved.** Five generic measure-theory rows
  (`isFundamentalDomain_image_mul_right`, `memLp_comp_mul_right`, `integrable_mul_conj_mul`,
  `integrable_norm_sq_mul`, `integral_mul_conj_mul_self`) were `private` in
  `PeterssonSlabPairing.lean`; they are public now. The three `RightConvRegularity` abbreviations
  (`archTorus`, `instNG`, `instNS`) stay `private` in the hub while SET-AF119 imports it, and are
  written at the pin's names in order 1's module; promoting them is the follow-up when SET-AF119 lands.
* **The 42 premises are the highest glue risk in the column.** The scoping note's warning is a
  15-premise node; this is 42 — but all 42 are public and ported (the audit above), so the risk is
  statement glue, not absence: read the premise's port statement before writing the call.
* **The in-file duplication is small but real**: 19 names are declared twice (the pin re-proves its
  prelude per block), 212 lines. Write each once in its module's vocabulary and do not be surprised if
  `dedup --within` reports the pin's own repeats — record the reason.
* **`MemLp`, `eLpNorm`, `AEStronglyMeasurable`**: this row is measure-theoretic throughout, so the
  v4.34 drift will fire — expect added measurability hypotheses on *private* helpers and, where a pin
  lemma is false as written, an `own:` marker written by the manager, not a `sorry`.
* **The tables undercount** (FR-0354): this pin has 619 declarations where the first inventory said
  578, and `port_advise`'s drags column misses rows whose pin line its scanner does not attach (the
  `private theorem` with the qualified name on its own line at pin 1043). Read the pin, not the table.

## 5. Gates (the standing set gates, plus two)

`check_port --force --strict-markers` **0 mismatch / 0 missing**; `#print axioms` on the headline →
`[propext, Classical.choice, Quot.sound]`; each module silent at 200 k and its own `lake build` under
`flock`; `dedup --within`, `move_dead`; **plus** (a) `scaffold_audit` `complete` on every module (a
five-module chain is where a dropped declaration hides), and (b) the set-end consumer zone in `spec/`
composing the headline with SET-AF118's
`exists_archTypeFamily_isotypicCuspSubmodule_inf_archCutSubmodule_ne_bot` and SET-AF119's
`memLp_two_rightConv_restrict_…` — the trace-formula composition the row exists for.

## 6. The landing, measured

Five new modules plus one dependency gate, **10,314 lines**, **0 `sorry`**, `127 ok / 0 mismatch /
0 missing` across the row.

| order | module | lines | decls | `check_port` |
|---|---|---:|---|---|
| 1 | `Siegel/AmpleWindowData.lean` | 1,813 | 135 pin rows | **48 ok** |
| 2 | `Siegel/CompactSlabComparison.lean` | 1,324 | 95 | **42 ok** |
| 3 | `Siegel/UnipotentAveragePairing.lean` | 2,707 | 104 | **29 ok** |
| 4 | `Siegel/ArchInsertion.lean` | 2,481 | 86 | **7 ok** |
| 5 | `Siegel/AmpleWindowComparison.lean` | 1,695 | 122 | **1 ok** |
| gate | `NumberTheory/AdelicFourier/SchwartzInversion.lean` | 294 | 3 | **3 ok** |

Every module builds under `flock` (no tree build) with **no warning from itself**; the headline's
`#print axioms` is exactly `[propext, Classical.choice, Quot.sound]`; the consumer zone
`spec/SetAF120Consumer.lean` composes the headline with order 2's public `mem_translateSpan_iff` (the
window approximation taken *inside* `translateSpan K R.toFun`) and is axiom-clean. `dedup --within`
across the five reads **1 cluster / 7 lines** — the pin's own duplicate `rightConv_globalPoints_mul`
(pin 4846/6258), kept at the pin's names. `move_dead` reads 11 private rows / 146 lines unreachable
from the public surface, kept: they are the pin's own vestigial `private` API and the module's
contract is the pin's text.

**The figures that were wrong, and why.** The row is 9,682 new lines, not 10,247 (§0): the pin inlines
the F-level pairing node, which the port already had. And `port_advise`'s drags column undercounts by
the pin's one `private theorem` whose qualified name sits on its own line (pin 1043), whose prelude is
therefore never walked — the closure is the pin, not the table.

**Four instrument findings.**

* **The seam instrument must read proofs, not statements.** The manager's scaffold was computed from
  *statement* closure (128 uses); once the orders began transcribing pin *bodies*, 12 more rows turned
  out to be needed across module boundaries (49/43/28/8 per module by a text scan of the pin's later
  ranges) and had to be promoted mid-flight. A statement-level seam table silently under-specifies a
  chain of transcribed modules. Recorded as the row's main instrument lesson.
* **`check_port` cannot see `K`'s binder status.** The pin toggles `K` between explicit and implicit
  with bare `variable (K)`/`variable {K}` lines, scoped by `section`/`end`; the statement *text* is the
  same either way, but the *call sites* are not. Two orders' proofs failed on rows whose status had
  been flattened, and the fix was a nesting-aware re-derivation of the status per declaration. A chain
  split of one `S_` file must reproduce the pin's section nesting for this reason alone.
* **A private redeclaration over an imported public name is a Lean error**, not a shadowing: the pin's
  `private def atPlace` and `private theorem continuous_finEmbed` could not be restated at the pin's
  names because the port has public declarations of those names (different functions in the first
  case). Both are renamed or imported; `continuous_finEmbed` is the port's own statement, verified.
* **The pin's `sq_eLpNorm_two` is false in this mathlib** (`eLpNorm` is measurability-gated), so the
  row never publishes it; the two modules that need the identity carry it privately with the
  measurability hypothesis and a `-- port note:`. The same gate made `memLp_rightConv_mul_right` cost
  three formulations before the bound was carried in `∫⁻` form.

**The gate that was opened.** `exists_adapted_superset` needs the pin's adèlic Schwartz inversion, which
the port did not have (its same-last-name lemma is the locally-constant finite-adèle inversion). The
three-node cluster is now `NumberTheory/AdelicFourier/SchwartzInversion.lean` — 294 lines, no
`maxHeartbeats` override, silent. That is a dependency the row paid for and the Fourier column gets.

**Two debts registered** in `CARRY-FORWARD.md`: the hub's `RightConvRegularity` block is now owned twice
(eleven private copies in `AmpleWindowData`, three of them public), and
`archTorusSmooth_rightConv`'s `K` status is the pin's implicit on the pin's side.

## 7. Parallel effort

SET-AF119 was in flight in `AutomorphicForm/Adelic/Cusp/ConvOpIsotypicCut.lean`,
`Cusp/CompactOperatorAPI.lean` and `Siegel/RightConvLpTwoBound.lean` while this row was written. The row
touched none of them: the two hubs it needed rows from (`RightConvRegularity.lean`) were never edited
(the row carries private copies instead, registered as a debt), and every build took the shared lock for
one module at a time.

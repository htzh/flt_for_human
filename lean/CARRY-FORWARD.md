# Carry-forward register

Status of work that is **not done** — deferred API, open follow-ups, cleanup — with the facts
needed to price it. Grep this file for a node name before pricing that node: an entry means its
`lines`/`needed` does not yet account for something its consumers need. Add an entry when part of a
pin file's surface is deferred; delete it when the work lands. The general scoping cautions are in
[porting-playbook.md](porting-playbook.md) §2.1.

Deferred API that has been ported and verified is in `Reserve/`, not here.

### The Tate curve's torsion-parametrisation leaves — a column, not a row (SET-AF112's third gate)

`TateCurve.point_mul_eq_add_of_norm_le_one` (471) and `TateCurve.point_mul_eq_add_of_norm_eq_one` (247)
are the parametrisation of the Tate curve's `p`-torsion by `u`. SET-AF112 priced them at 471 + 247 silo
with `Def_TateCurve_TorsionParametrization` (1,088 lines, 34 declarations) as the gate. **That price was
the two rows' own `S_` files.** `frontier.py` reads the docs-site *theorem* graph, in which `Def_*`
modules are `defmod`/`defdecl` kinds and not nodes at all (they enter only through
`port_advise --with-defs`/`gate_scan`, whose ported test is a last-name index over the port tree), so a
row that stands on a definition layer prices at itself. Measured by the pin's import closure instead:

| figure | value |
|---|---:|
| modules behind the two rows | 108 in the closure, **53** with absent declarations |
| pin lines in those 53 | **37,929** |
| absent public declarations | **1,469** of 1,943 |

The rows are **not statable in the port today**: their statements name `SymAddHyps`
(`Definitions/Def_TateCurve_XMultAlignment.lean`) and `DiffHyp`/`OffLattice`
(`Definitions/Def_TateCurve_KeystoneVocab.lean`), none of which has a port declaration, and that
vocabulary is only the top of the tower — `Def_TateCurve_XMultDistinctRouteB` (1,452 lines),
`XMultStructure` (697), `XMultSeparation` (505), `XMultIdentities` (286), `TateFiltrationPrep` (94),
then `TorsionParametrization` (1,088) — and behind those the pin's keystone-17 export packs
(`S_TateCurve_ks17_{A,B,C1,C2,C3,D2,D3}_exports`, 7 files, ~16,500 lines, ~570 public declarations),
`S_TateCurve_symAdd_sum_regional` (3,093 / 196), `S_TateCurve_diffHyp_unconditional` (1,814 / 138),
`Def_WeierstrassCurve_EDSEngine` (64 of 280 absent) and `…_DivPolyMulFormula` (66 of 71).

**Price: a dedicated column** over the Tate-curve point arithmetic, ~1,470 public declarations — take it
as its own set with its own shelf read, not as the tail of a definition wave. The layer *below* it is
landed: `TateCurve/{Defect,DefectLines,QShift,SeriesIdentities}.lean` and
`NumberTheory/DivisorConvolution.lean`, including `TateCurve.lineCoeff_eq_zero` and the interior normal
form (SET-AF124, [topics/tateCurve/SET-AF124.md](topics/tateCurve/SET-AF124.md)), so the column starts
from a green defect-line layer rather than an unported one.

### The cuspidality pin's unreachable delta-lift block, deferred by SET-AF93B

`P2M/Sol/S_LanglandsTunnell_isCuspidalFn_weightOneLift.lean` carries **40 private declarations
that nothing in the pin — its own `solution` included — reaches**: the `LanglandsTunnell.P4.I2`
delta-lift construction, the `span_243` block, and a set of arch-lift leaves. SET-AF93B cut them
(the module is `LanglandsTunnell/WeightOneLiftCuspidal.lean`, 47 declarations) so that `move_dead`
reads `0 / 0`, and registered them here rather than in the module's surface.

Their mathematics is another node's content, which the port already holds: the delta lift is
`LanglandsTunnell/DeltaLift.lean` (`deltaArchLift`, `HasDeltaDecomp`, `deltaLift`) and the arch
lift's boundedness is `LanglandsTunnell/WeightOneBound.lean`. They are therefore **not** port-once
candidates — a future set that wants the cuspidality pin's *own* spelling of that block (its
`deltaLiftFn` is the pin's private copy of `deltaLift`) should read `DeltaLift.lean` first.

The pin's unreachable set is 55, not 40: 9 are shared-prelude declarations that other rows consume
(they live in `LanglandsTunnell/WeightOneLiftAdelic.lean`), and 6 (`continuous_ratArch`,
`continuous_num_I`, `continuous_archAdele`, `continuous_unipotentGL2`, `isOpen_detPos`,
`unipotentGL2_inv_coe`) are dead in the pin but live in the port module, because the port's flat
`LanglandsTunnell` namespace makes its own copy win where the pin's bare reference resolves to a
same-named imported declaration.

| declaration | pin | declaration | pin |
|---|---|---|---|
| `deltaArch` | `:31` | `deltaLiftFn_one` | `:391` |
| `deltaArch_def` | `:34` | `deltaLiftFn_one_ne_zero` | `:394` |
| `deltaArch_sl_mul` | `:38` | `exists_isDeltaDecomp_of_strongApprox` | `:398` |
| `slash_scalar` | `:49` | `isDeltaDecomp_mul` | `:476` |
| `deltaArch_scalar_mul` | `:78` | `deltaLiftFn_mul_eq` | `:490` |
| `deltaArch_one` | `:103` | `deltaArch_eq_of_det_pos` | `:531` |
| `deltaArch_one_ne_zero` | `:106` | `continuousOn_discriminant_smul_I` | `:548` |
| `norm_deltaArch_le` | `:110` | `continuousOn_deltaArch` | `:555` |
| `IsDeltaDecomp` | `:283` | `continuous_deltaLiftFn` | `:566` |
| `deltaArch_ratArch_eq_of_isDeltaDecomp` | `:288` | `norm_deltaLiftFn_le` | `:600` |
| `deltaLiftFn` | `:342` | `memLp_two_deltaLiftFn` | `:610` |
| `deltaLiftFn_eq` | `:346` | `finPart_globalPoints_mapGL_mem_U` | `:716` |
| `deltaLiftFn_of_not` | `:355` | `weightOneArchLift_one` | `:807` |
| `deltaLiftFn_globalPoints_mul` | `:361` | `weightOneArchLift_iwasawa` | `:810` |
| `deltaLiftFn_mul_of_mem_U` | `:373` | `span_243_ne_bot` | `:893` |
| `isDeltaDecomp_one` | `:386` | `hasWeightOneDecomp_243` | `:898` |
| `not_exists_not_hasWeightOneDecomp` | `:902` | `weightOneLift_eq_dif_pos` | `:906` |
| `algebraMap_det_mem_integral` | `:1131` | `abs_det_eq_one_of_glFin_mem_finiteIntegralGL2` | `:1141` |
| `det_ratArch_eq_archDetNorm` | `:1165` | `norm_weightOneLift_le_of_mem_D` | `:1188` |
| `memLp_two_weightOneLift` | `:1321` | `gamma1_slash_binder_of_SL_slash` | `:1341` |

Price to revive: the block is ~470 pin lines; the port's `DeltaLift.lean` already proves the
corresponding statements, so a consumer should import it rather than transcribe.

### `P2.Artin.absNorm_coprime_of_not_dvd` — **RESOLVED 2026-11-30**: the second consumer appeared

`P2M/Sol/S_LanglandsTunnell_isHeckeCosetEigenfunctionAt_weightOneLift.lean:1100` uses a private
helper `P2.Artin.absNorm_coprime_of_not_dvd` that the port did not have. SET-AF93C inlined its proof as
a `have` inside `exists_twist_data` rather than adding a lemma with one consumer.

The second consumer is G1: `NumberField.ncard_primesOver_eq_finrank_of_isCyclotomicExtension_…` and
`NumberField.exists_forall_abs_tsum_absNorm_rpow_neg_…` both take it, so the lemma is now ported whole
with its pin module as `NumberField.RayClass.absNorm_coprime_of_not_dvd`
(`NumberTheory/NumberField/RayClass/NormClassCharacter.lean`, nine declarations, `check_port` 9 ok).
The inlined copy inside `exists_twist_data` is now a duplicate of it; retiring it is a five-line edit
for the next time that module is opened.


### The `AdelicSpan` carrier — the second definition gate of the weight-one lift's rows

`Definitions/Def_LocalNewvector_AdelicSpanCarrier.lean` declares `AdelicFnCarrier`,
`AdelicFnCarrier.{mk,toFn}`, `AdelicSpanSubmodule` and `AdelicSpan` (a `Submodule` of the carrier
over `ℂ`, generated by the right translates of a function), with the coercions and the `map`
lemmas the Nebentypus row uses. **None of it is ported**: `grep AdelicSpan lean/FLTForHuman` finds
nothing before SET-AF94's own scaffolds.

SET-AF94 cut the row that needs it,
`DihedralWeightOne.exists_hasNebentypus_eq_weightOneLift_of_mem_span_of_apply_mul_finEmbed_eq_inv_mul`
(853 silo, pin `S_…exists_hasNebentypus_eq_weightOneLift_…:776`), because the row's own block
(`HasReading` and the `AdelicSpan`-valued arguments) cannot be stated without the carrier.

The whole of pin 2 is deferred with it — its 33 `private` and 2 public declarations (pin
`:168`–`:217`, `:219`–`:281`, `:307`–`:314`, `:364`–`:382`, `:514`–`:529`, `:587`–`:650`,
`:664`–`:768`, and the row `:776`–`:853`; `exists_gamma1_cuspForm_coe_eq` at `:634` is the only one of
its publics no port module declares). Note also that pin 2 carries the *general* `Ψ` form of
`sum_apply_eq_slash` (`:810`) which the prelude does not hold — see the q-expansion entry above.

Price: the carrier block is the first ~85 lines of that `Definitions` module (4 `def`s and their
`mk`/`toFn`/coercion lemmas); the rest of the module is the span's `map` API that the row does not
consume. Port it into `NumberTheory/LocalNewvector/` (the directory whose subject it is) with its own
wire, then the row and its 853 silo are ready. The other deferred row of the same family,
`LanglandsTunnell.weightOneLift_centralScalar_mul` (1,134), is the `DirichletIdeleChar` gate recorded
below.


### The q-expansion pins' dead surface, and pin 2's *general* `sum_apply_eq_slash` that the prelude left out

SET-AF94C's module (`LanglandsTunnell/WeightOneLiftQCoeff.lean`, 7 declarations) dropped **16 pin
declarations** to reach `move_dead 0 / 0`. Thirteen are dead in their own pin as well (`repZ_of_lt
:31`, `repZ_last :35`, `coe_finComponent :46`, `glEq_of_forall_finComponent_eq :56`,
`commute_of_finComponent_eq_one :65`, `mapMatrix_injective :78`, `exists_glMap_eq :84`,
`exists_finComponent_eq_padicGL_map :105`, `ι :149`, `ι_mem_padicK1_zero :152`, `coe_ι :155`,
`sum_slash_map_repQ :550`, `padicPlace_ne_of_ne' :903`, all pin 1), and one is a duplicate of the
prelude's own copy (`det_mapGL_mul`, pin 1 `:989` vs `WeightOneLiftLevel`'s private copy).

**Three are not dead in their own pin.** `det_val_mapGL` (pin 2 `:727`), `isLift1_weightOneLift`
(pin 2 `:873`) and the `Ψ`-general `sum_apply_eq_slash` (pin 2 `:810`) are alive in pin 2; they are
dead in the port only because the shared prelude took **pin 1 `:1084`'s specialised**
`sum_apply_eq_slash` (no `Ψ`, no `IsLift1`) instead of pin 2's general form. The port therefore
holds the special case and not the general one, which is the direction the playbook forbids when
the general does not cite the special (and it does not: pin 2 `:810` is independent).

Price to correct: add pin 2 `:810`'s `sum_apply_eq_slash` to `WeightOneLiftLevel` as its own
declaration (both names are on a pin surface; the pin's own precedent for a same-name pair with two
statements is a namespace split), then re-add `det_val_mapGL` and `isLift1_weightOneLift` and
restore pin 2's `solution` body argument in the q-expansion row. Roughly 40–60 lines, no statement of
the surviving rows changes.


### The conductor datum behind the `AdelicSpan` carrier

`Definitions/Def_LocalNewvector_ConductorDatum.lean` declares the newvector datum — `fixedSubmodule`,
`HasNewvectorConductor` and the conductor's API — which the span carrier's last two statements are
stated over. SET-AF95A transcribed those two statements' *vocabulary* verbatim into
`NumberTheory/LocalNewvector/AdelicSpan.lean` as `private` declarations (so its public surface stays
exactly its own pin's, and both checkers skip them), which is enough for the carrier.

What is owed: the conductor datum as its own public module (its subject is the local newvector, so
`NumberTheory/LocalNewvector/ConductorDatum.lean`, with its own wire), and then the two `private`
stubs deleted and replaced by the public names. Price: the `Def_` module's own surface; no consumer
in this set needs it publicly yet.


## Deferred API

### `TateGlobal/FujisakiCompact.lean` — a tier-3 module that SET-AF116 promoted 82 declarations in

SET-AF116's ground prep promoted 82 declarations of `NumberTheory/NumberField/TateGlobal/FujisakiCompact.lean`
to public (the Fujisaki C2/C3 prelude the big D2 zeta-integral node consumes: `archLog`, `archBall`,
`annulus`, `paramSet`, `fiberGroup`, `fiberCompact`, `inclHom`, `fiberMap`, `fracIdealAtUnit`,
`fracIdealProd`, `fracIdealProdHom`, `ideleIdeal`, `ideleClass`, `integralUnitEmb`, `logBasis`,
`boundR`, `unitElem`, …). They are byte-identical to the pin's public statements
(`port_advise`: `byte-identical`), so the promotion is safe — but the module is **tier 3**: it carries no
`spec-pin:` wire, so not one of those statements is checker-diffed.

**Why it was left unwired.** Wiring it (the big `S_` file plus the Fujisaki source its `-- pin:`
markers name) reads `0 ok / 85 missing`: its public surface carries `-- pin:` markers naming
declarations that source does not state — `exists_isCompact_impl` and
`compactSpace_normOneIdeleClass_impl` are port-side `_impl` renames of `M4aLocalCFT.FujisakiR1.exists_isCompact`
and `M4aLocalCFT.FujisakiC2c.compactSpace_normOneIdeleClass_quad`. So the migration is a **marker repair
over 85 declarations plus the wire**, not a one-line touch, and half-doing it here would have turned a
tier-3 module into a module with a failing gate.

**The work:** map each of the 85 `-- pin:` markers to the declaration the source actually states
(renames and adapter spellings), then add the wire (one `spec-pin:` per source) and read
`check_port` at `0 mismatch / 0 missing`. That also retires the three `_impl`-suffixed public names,
which are port-side spellings (an `own:` marker is the alternative if a rename is not wanted).

### SET-AF114A's `diagOne` value dictionary — one home, and it is `private` in the sibling module

The pin declares the twelve-declaration `T1Helpers` block (`adelicWeyl_val`, `diagOne_val`,
`diagOne_inv_val`, `centralScalar_val`, `diagOne_mem_adelicBorel`,
`centralScalar_mul_diagOne_inv_mem_adelicBorel`, `centralScalar_mul_diagOne_inv_val`,
`borelDiagFst/Snd_centralScalar_mul_diagOne_inv`, `adelicWeyl_mul_unipotentGL2_mul_diagOne`,
`exists_borel_adelicWeyl_mul_unipotentGL2_mul_diagOne`,
`apply_adelicWeyl_mul_unipotentGL2_mul_diagOne_of_isInducedSection`) in every `S_` file of the
`diagOne` family. The port wrote it once, `private`, in
`AutomorphicForm/Adelic/WhittakerDiagOneEulerProduct.lean` (SET-AF113A, where its own proof consumes
it); SET-AF114A transcribed it a second time and **deleted it**, because in that module the block is
dead (`move_dead`: 12 of 19 declarations, 152 lines with the 7 helpers they consumed).

Nothing is owed for correctness — `check_port` checks the public headline only, and the deletion left
A at `0 declarations / 0 lines` dead. What is owed is the **promotion** when a future `diagOne` row
needs one of these names without the hypotheses of the AF113A wrapper: promote in
`WhittakerDiagOneEulerProduct.lean` (its `spec-pin:` already names the pin file that states them), do
not re-transcribe.

### The duplicated pin prelude of SET-AF90 — one home per lemma when the two sides next meet

The four declarations below are the pin's own duplicated prelude, public in the `S_` file that states
them as engine and `private` in the module that transcribed them for another row. The port mirrors
the pin (SET-AF90 declared each at the public pin's name in the new module and left the private copy
alone), so nothing is missing; what is owed is the fusion when either side is next opened.

| declaration | public home (wire) | private copy |
|---|---|---|
| `LevelCovering.exists_algebraMap_eq_of_mem_integralFiniteAdeles` | `NumberTheory/AdelicLevel/ArchLevelLattice.lean` (B1 pin `:26`) | `LanglandsTunnell/WeightOneLiftAdelic.lean` (SET-AF93 moved it here from `WeightOneBound.lean`, as the pin's own generic spelling `exists_algebraMap_eq_of_mem_integralFiniteAdeles`) |
| `ArchLevel.map_unipotentGL2` | `NumberTheory/AdelicLevel/ArchLevelLattice.lean` (B2 pin `:102`) | `AutomorphicForm/Adelic/Cusp/LevelOneObstruction.lean` |
| `neg_mem_integralFiniteAdeles` | `NumberTheory/AdelicBox/Measure.lean` (D1 pin `:109`, D3 `:107`) | `AutomorphicForm/Adelic/FiniteIntegralConjugation.lean` |
| `continuous_of_mem_cuspKFiniteSubmodule` | private in `Cusp/SpectrumConstituentClosure.lean` (A3 pin `:25`) | private in `Cusp/IrreducibleSpine.lean` (same 11-line lemma) |

SET-AF93 has since made the *pin's* generic spelling of the first row public in
`LanglandsTunnell/WeightOneLiftAdelic.lean` (`DetIntegral.exists_algebraMap_eq_of_mem_integralFiniteAdeles`)
and kept the `𝓞 ℚ`-specialised `DetIntegral.exists_algebraMap_eq_of_mem_integral` beside it, because
the pin states both and both have consumers there; what is still owed for that row is the fusion
with `ArchLevelLattice`'s section-variable form (a binder-spelling question, not a statement one).

Price: one import line plus the deletion of each private copy (or, for the last row, of one of two
private proofs); no statement changes, no wire changes, and `dedup --within` moves not at all.
The end-state is one public declaration at the pin's name for the first three, and one private proof
shared through a small public lemma for the fourth.

### The two `exists_digit`s — one general, one pinned, to be fused when `Place/ConstantFieldExtension.lean` is next opened

`Place/ConstantFieldExtension.lean`'s `ConstantFieldPlaceLift.exists_digit` is a **pin
declaration** (pin `S_…Place_exists_comap_algebraMap_eq_of_constantFieldExtension.lean:241`,
checked `ok`): `[IsAlgClosed K] [IsCurveOver K F]` and the conclusion
`∃ a o', o = algebraMap … a + π * o' ∧ (o = 0 → o' = 0)`. SET 3's BC4 needed the same digit
decomposition under weaker hypotheses — only `[Module.Finite K v.ResidueField]` and no
`IsCurveOver`, which its frozen ramification statement does not provide — so it states the
general form publicly at `AlgebraicCurve.Place.exists_digit` in
`Place/ConstantFieldExtensionRamification.lean`, without the `(o = 0 → o' = 0)` conjunct.

The two are the same argument. The clean end-state is **one** public lemma with the stronger
conclusion at the weaker hypotheses, with the pinned statement a three-line wrapper on top —
which is an edit to a hub module in the direction *opposite* to the current import edge
(`ConstantFieldExtensionRamification` already imports the place dictionary, and
`Place/ConstantFieldExtension.lean` must not import it back). So the fusion waits for the next
refactor round of that module, not for a consumer.

Price: ~10 lines moved plus one wrapper, no statement change; the checker is unaffected.

### Four dropped declarations of the ported `Defs/` modules (SET 3 audit, 2026-10-27)

The SET 3 ground audit of the twelve pin `Def_*` modules in the next AlgebraicCurve cluster's
closure found their ported surface complete **for that cluster**, with four recorded drops.
Two of them have live pin consumers and will be wanted by another column's node:

* `Place.fiber_eq_fiberOver` (`Definitions/Def_AlgebraicCurve_PlacesOverDVR.lean`, 2 lines) is
  the `fiber = fiberOver` identification; **five** pin `S_` files use it (`S_…Place_hasValue_norm_along_of_separableAlong`,
  `S_…ModularCurve_JZero_exists_pointHt_le_absLogHeight_jCoord` and three more), while the port
  inlines `ext w; rw [mem_fiber, mem_fiberOver]` at each site (e.g. `WeilExchange/Transport.lean`).
  Home: `Defs/PlacesOverDVR.lean`, wired 36 ok / 0 / 0.
* `Place.finite_setOf_forall_mem_and_ord_pos` (same pin file, ~20 lines) — the finiteness of the
  places centred in a DVR with positive order at `r₀`; four pin `S_` files use it, including the
  `pushforwardNormFormula` pair. Home: the same module.

The other two are pin-dead and should stay dropped: `Divisor.mapRestrict`/`mapRestrict_single`
(used only inside their own pin `Def_` file — `grep -c` over the pin tree gives 1) and
`Divisor.card_fiberOver_eq` (same). `AbelJacobiCard` (`Def_AlgebraicCurve_DivisorClassGroup.lean`)
is the statement of an unported Abel–Jacobi node, not definition surface: it belongs to the
pruned complex-analytic subject.

Price: two declarations, no statement changes, no checker movement on any existing module; take
them when `Defs/PlacesOverDVR.lean` is next opened.

### The DC1 wave's homing debt — `rightConv` laws and `orbitSpan` support in `ArchDualCut`

Landed 2026-10-25 ([automorphicForm/WORKORDER-DC1-arch-dual-cut.md](automorphicForm/WORKORDER-DC1-arch-dual-cut.md)).
Two public results of the dual-cut node are not about the dual cut, and they sit in
`AutomorphicForm/Adelic/ArchDualCut.lean` only because their natural owners were frozen for the
wave:

* `hasCompactSupport_of_mem_orbitSpan` (pin `S_ …archDualCutSubmodule_and_rightConv_eq.lean:788`) —
  a property of the orbit span; its home is `AutomorphicForm/Adelic/ArchCompactOrbit.lean`, beside
  `orbitSpan`'s membership API. The cut-side sibling's pin file carries the same lemma and will
  want it too;
* `rightConv_rightTranslate_rightTranslate'` (:800) — invariance of `rightConv` under simultaneous
  right translation; its home is the `Operators` section of
  `AutomorphicForm/Adelic/IsotypicCuspSpace.lean`, beside `rightConv_add_left`, with it the four
  private `rightConv` laws of `ArchDualCut` (`integrable_mul_rightConv`, `rightConv_add_right`,
  `rightConv_smul_right`, `rightConv_smul_left`), which are the second-argument bilinearity of
  `rightConv` and will be re-proved by any other right-convolution consumer that needs them.

Price: additions to two existing modules (~12 + ~12 lines plus four ~8-line lemmas and their
docstrings), no statement of an existing module changes, so the checker is unaffected; take it
when one of those modules is opened for another reason. Until then the two results are public and
checked where they are.

### SET-AF55's A8 — homed one import above its subject, to be moved into `CutWeightDecomposition` when that module is migrated

Landed 2026-11-13 ([automorphicForm/SET-AF55.md](automorphicForm/SET-AF55.md) §3.3). The row
`AutomorphicForm.CuspidalConstituent.exists_inf_archCutSubmodule_ofChar_ne_bot_of_ne_bot` (56 silo,
pin `P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_inf_archCutSubmodule_ofChar_ne_bot_of_ne_bot.lean`)
is homed in `AutomorphicForm/Adelic/Cusp/ConstituentCharCut.lean` — a one-headline module — only
because its subject home, `AutomorphicForm/Adelic/Cusp/CutWeightDecomposition.lean` (which holds the
row's single premise), is still wired through the frozen `spec/old_check_stmts.py` `PORT_FILES`, and
appending there would have dragged that module's whole legacy migration (a `spec-pin:` wire over a
906-line pin source, the `PORT_FILES` deletion, a ~76-declaration public-surface diff) into the wave.

**The debt**: when `CutWeightDecomposition` is next opened, move the declaration down into it, delete
`ConstituentCharCut.lean`, and (if it is then the only declaration with that subject) keep the
`spec-pin:` pair with the moved declaration. The statement does not change and the checker's reading
of the declaration moves with it. Price: one file deletion plus a wire line; no mathematics.

### The third generic type-submodule equation — homed under the cusp module for want of a `RepTheory` home

Landed 2026-11-14 ([automorphicForm/SET-AF83.md](automorphicForm/SET-AF83.md) §5).
`AutomorphicForm.typeSubmodule_inf_typeSubmodule_eq_bot` (`{H G} [Group …]`,
`(ι : H →* G)`, two inequivalent irreducible `Representation ℂ H W`) is pure representation theory with
no automorphic-form content, and it is homed in
`AutomorphicForm/Adelic/Cusp/ArchTypeSubmodule.lean` because `typeSubmodule` itself lives in
`AutomorphicForm/Adelic/IsotypicCuspSpace.lean` — the equation has to sit above the definition, and the
definition has not moved. It is not a duplicate of anything (`dedup` reads 0 clusters) and not a
transcription of one of the four recorded generic lemmas above; it is a third, independent generic row
whose natural home is wherever `typeSubmodule`/`typeSpan` end up.

**The debt**: when `typeSubmodule` moves to a `RepTheory` home (see the entry above — the move that would
also give the four generic lemmas one home), take this row with it. Price: one declaration (~10 lines) and
its `spec-pin:` line; no statement changes.

### The four generic type-submodule lemmas — transcribed twice, one home still owed

`comp_mem_typeSubmodule_of_map`, `comp_mem_iSup_of_forall`,
`commute_of_glArch_eq_one_of_glFin_eq_one` and `eq_of_glArch_eq_of_glFin_eq` are generic
representation-theory rows (`{H G G' W} [Group …] [AddCommGroup W] [Module ℂ W]`, no automorphic-form
content). The port holds the first three in `AutomorphicForm/Adelic/RightConvIntegral.lean` and the
fourth as `CuspidalSpectrum.eq_of_glArch_eq_of_glFin_eq` in `AutomorphicForm/Adelic/Cusp/SpectrumLift.lean`;
SET-AF55's A3 transcribes all four again in `AutomorphicForm/Adelic/TestFnInvariance.lean`, because
both holding modules sit **above** it and importing is a cycle (FR-0191).

**The debt**: their home is a `RepTheory` module below `RightConvIntegral` and below `TestFnInvariance`
(`RepTheory/TypeSpan.lean` is the natural owner of the type-submodule span induction). Move them
there, then delete the `RightConvIntegral` and `TestFnInvariance` copies and let `SpectrumLift` import
the generic one. Price: four declarations (~47 lines) plus the three call sites' imports; no statement
changes in the consuming modules. Until then both copies are public, checked where they are, and
`dedup.py`'s `shape` clusters between them are the recorded ruling (SET-AF55 §3.4).

### The cuspidal unfolding (`integral_mul_eq_integral_mul_weight_mul_tsum_sub_average_of_isCuspidalFn`, 635) — deferred at SET-AF56's scaffold, **homed at SET-AF57**

Read off the D–S shelf and cut at the scaffold, not by preference: the row's **statement** needs the
adele ring's `MeasurableSpace`/`SecondCountableTopology` instances, which the pin derives privately in
the proof file and the port does not carry globally (FR-0194). The three things a definition-layer set
has to settle first: the `attribute [local instance] NumberField.AdelicHaar.adeleBorel` convention (a
per-module pin, not an instance), the v4.34 spelling of the finite-adeles second-countability
(`NumberField.AdelicHaar.ProductMeasure.L1.secondCountableTopology_finiteAdeleRing`, a theorem), and
whether the pin's `private scoped instance` block can be dropped wholesale against the port's
`AdelicHaar/PlaceMeasure` scoped instances. **Resolved the next day.** The three things are FR-0196's three steps (`adeleBorel`/`glBorel` pinned
**inside** the section, and `open scoped ProbabilityTheory` for `μ[|s]`), and with them the 635-line
statement elaborates in one probe — the pin's derived-instance block is simply dropped. The row is now
homed in `AutomorphicForm/Adelic/CuspidalUnfolding.lean` (31 declarations at the pin's names, 30 of them
`private`), scaffolded and checker-green under SET-AF57, with its leaf neighbour
`constantTerm_adelicBox_unipotentGL2_mul` (144, 14 project consumers) in
`AutomorphicForm/Adelic/ConstantTermUnipotent.lean`.

### `Finset.map_noncommProd` inside `rw` — a v4.34 elaboration trap with a written cure (FR-0195)

Not a debt but a recipe to reuse: `rw [Finset.map_noncommProd]` fails at v4.34 with "target expression
is not type-correct under the `implicit` transparency level", because the lemma's right-hand side is
`fun _ hx _ hy _ => (comm.forall₂ hx hy).map g` and `rw` elaborates patterns at *implicit*
transparency. State the step as a closed `have` (default transparency) and `rw` with it. Found and
cured in SET-AF56's row A (`RightConvProduct.iota_mulSingle`); the worked line pair is in
[logs/frictions.md](logs/frictions.md) FR-0195. Any future port of a `noncommProd`/`noncommSum`
argument (the Hecke-coset and `Finset.map` families) should expect it.

### Two dead prelude lemmas of the dual-cut node — dropped, not ported

`orbitSpan_le_Ecf` (pin `S_ …archDualCutSubmodule_and_rightConv_eq.lean:268`) and
`placeOrbitSpan_mono_of_mem` (:460) are declared in that `S_` file and used **nowhere** in it or in
any ported consumer: the only other occurrences in the pin are copies inside sibling `S_` files,
and the landed cut module (`ArchCutProjector`, which carries the same prelude block) does not have
them either. They were therefore dropped as dead prelude rather than transcribed. If a future node
needs them, its own file carries a copy: port them there at the pin's statement. Prices: 2–6 lines
each.

### The pin's proof-search **task labels** still in the port — a naming pass of its own

The pin nests its generated proofs in task-label namespaces (`P6B`, `JE2aFlat`, `JE2aHMod`, `M4aS4`,
`M4aP3B`, `RINHFold`). Those are **not subjects**: the same label carries unrelated mathematics in
different pin files — `P6B.JE2aFlat` is 11 pin `S_` files, from `LocalNewvector_PSCarrier_*` to
`NumberField_dedekindZeta_ne_zero`; `M4aS4` is 6; `M4aP3B` 19. The port's rule is explicit ("no
random tokens in names") and it has a precedent: SET-AF4 dropped `P6B.RFCSol` as "a proof-search
label: keep the names". Five labels survived, either deliberately (the headers of
`Adelic/InducedSectionFlat.lean` and `NumberTheory/AdelicHaar/AdelicModulus.lean` say the pin
namespaces are kept) or by inheritance:

**Resolved 2026-11-02** (the instruction was to fix the label that had reached a module under edit,
and any co-occurring label in the same modules): `P6B.JE2aFlat` → `FlatInducedSection`
(`AutomorphicForm`, `Adelic/InducedSectionFlat.lean`) and → `PlaceModulus` (`NumberField.AdelicHaar`,
`NumberTheory/AdelicHaar/AdelicModulus.lean`); `P6B.JE2aHMod` → `ZhatModulus`; the `RINHFold_*` and
`RHMODFold_*` **section** labels dropped. Four modules edited, all their importers rebuilt and green,
the checker unchanged. **Still open:** `M4aS4` — it is one namespace spread over
`AdelicHaar/PlaceMeasure.lean` (29 declarations) and `AdelicHaar/AdelicModulus.lean` (4, which use
PlaceMeasure's `placeBorel`/`finMeasure` unqualified), so it moves only in a sweep over both, together
with its ~15 references in `WeylIntegrable/*`, `Iwasawa/Complex/*`, `MeasureTheory/FourierDecay`,
`Analysis/Calculus/SeminormBound` and the big-cell module's `attribute [local instance]` lines; and
`M4aP3B`, which is only four docstring references to pin file names.

**Second pass, 2026-11-02 — the AF column's `arch*` and `Iwasawa` modules, and the Iwasawa
migration.** Two families, nine labels on namespaces and four more in the Iwasawa column:

* **arch-Casimir** (`Adelic/ArchCasimir.lean`, `Adelic/ArchCasimirComplex.lean`,
  `Adelic/ArchDerivRightConv.lean`): `CasCore17`→`CasCore`, `CommAway17`→`CommAway`,
  `Elem17LR`→`ElemLR`, `CasLR17`→`CasLR`, `OsAlg17`→`OsAlg`, `OsInf17`→`OsInf`,
  `InvZero22`→`InvZero`, `CommAway40`→`CommAwayC` (the complex twin), `CommConv17`→`CommConv`,
  `CasLeft2`→`CasLeft`; the pin's file wrappers `Ws23`/`M0a`/`Ws26`/`Ws50KDER0` dropped.
  Statements untouched, so the checker's name tier loses and its **content-hash tier** carries:
  measured **135 / 106 / 5 ok, 0 mismatch / 0 missing** before and after, wires unchanged.
* **Iwasawa** (`AutomorphicForm/Iwasawa/{Real,Complex}/*`): `B2bCL1`→`ComplexIwasawa.UniformDecay`,
  `B2bCL2`→`ComplexIwasawa.Decay`, `B2bRUnif`→`RealIwasawa.UniformDecay`, and
  `RealIwasawa.Ws1.HARCHR`→`RealIwasawa.HARCHR` (the `.Ws1` file label dropped; the complex twin
  `HARCHC` never carried one).

**The Iwasawa modules were then migrated to `spec-pin`** (they were tier 3, unwired). Three
findings worth keeping:

1. **A `-- pin:` marker that names a *bare* pin file is `UNKNOWN PIN FILE` to `check_port`.** Every
   one of those modules carried markers of the form `-- pin: kC (S_….lean:33)` — no `P2M/Sol/`
   prefix — so the checker could not resolve them and every marked declaration came out `missing`
   until the markers were stripped and the files moved into the header (`spec-pin: P2M/Sol/S_….lean`).
   The old checker resolved bare names; `spec-pin` does not. **Strip-on-touch is also what unblocks
   a migration.**
2. **The wire is discoverable from the checker**: with one or two files wired, each `missing` line
   prints `identical statement at <file>:<line> (not in this wire)` — that hint *is* the missing wire
   entry. Ten modules needed 2–9 pin files each (the pin's per-file preludes overlap heavily).
3. **One statement genuinely differs by a pipeline label**: `RealIwasawa.RealDecay.radR_eq_rad`
   states its right-hand side with the pin's `M4aP3B.RealIwasawa.rad` label, which has no port
   namespace; it is now an `own:` row in `spec/decl_markers.tsv` with that reason. It is the only
   such row the migration needed.

Result: 282 markers stripped, ten modules wired, `check_port` per module **0 mismatch / 0 missing**
(4, 1, 93, 11, 9, 16 for `Complex/{Basic,Continuation,Core,Decay,Estimates,UniformDecay}`; 1, 113, 52,
4 for `Real/{Continuation,Core,Decay,Estimates}`), one `own:` row, headers rewired (the "(tier 3,
unlisted)" and "every declaration carries a `-- pin:` comment" sentences are gone),
`spec/UNWIRED-PUBLIC.md` **112 → 105 modules / 3,394 → 3,106 public declarations** (the ten
Iwasawa modules are gone from it), all ten modules rebuilt.

**Still open elsewhere — the survey, re-measured 2026-11-02.** 151 digit-carrying namespaces remain
in the port; most are *mathematical* (`Pic0` 12 files, `LocalGL2` 4, `X1DiamondRational`/`X1HeckeCommute`/
`X1x0`, `Gamma1Hecke`, `HeckeGamma1`, `KatzGamma0Form`, `CuspForm.Gamma1Hecke`, `Module.End.Sl2Strings`,
`FLT.Gamma0FundamentalSet`) and must stay. The pipeline families, by the number of namespaces:
`WLightS9/S10/S11` (16 — they are *pin file names* used as namespaces), `Ldgr*` (11), `Mmr*` (7),
`P2MKc*` (6), `W7X*` (5) over 4 files, `MilneAvAg*` (4), `N5ID*` (4), `Mp72a*` (4 over 2 files),
`Es1a1` (4 files), `X1DiamondRational` (3, math), `FujisakiC*` (3), `GL2StrongApproxW8M` (5 files),
plus singletons (`A2*`, `B2`, `K1HBC`, `EIS2K1`, `ES1Sol`, `F10d`, `FF2`, `FrobChareqC2`, `G1Discharge`,
`G2Proof`, `IharaSlashB2a`, `Lg37`, `P1Tower`, `P2mS26B6b`, `S06W2`, `S12R`, `S13Bridge`, `SEXP1`,
`SU2EulerAux`, `RatioE96`, `Velu5Generic`, `Cotpk43T3`, `W1`, `W2`, `W4B*`, `WL12Pen`, `WLightR2`,
`WPGamma1`, `Ws13S7`, `Ws18BDeg`, `Ws18BDist`, `Ws47`, `X1`, `ArchModS44`, `ElevenA1`, `GF24a*` 3,
`Aux4SevenTN*` 2, `DeligneSerre271`/`72`, `M4aHerbrand*` 2, `M4aLocalCFT.*` 4, `M4aS4` 2,
`P2MTwisted*`/`P2mWInert*` 2, `S_*` 16 in `WLightS9/S10/S11`, …). `M4aS4` is still **live in code**
(`attribute [local instance] M4aS4.placeBorel`/`infMS`, `BigCellExpansion.lean` ×3 and
`WeylIntegrable/UniformBound.lean` ×1), so its sweep also repoints four `attribute` lines.

Method for any of them (measured twice now): strip the markers, put **every** file they named into
the header as `spec-pin:` with its full `P2M/Sol/…` path, keep the abbreviation and drop the id, and
let the checker's `identical statement at … (not in this wire)` hints complete the wire. It is free
on the checker side (namespace segments are not compared), the statements do not move, and no wire
that already exists changes — only the modules' own headers, plus one rebuild each.

The table below is the survey as written:

| label | port files | occurrences | what it actually holds there |
|---|---|---:|---|
| `P6B.JE2aFlat` | `Adelic/InducedSectionFlat`, `Adelic/BigCellExpansion` (an `open`), `NumberTheory/AdelicHaar/AdelicModulus` | 12 | the flat induced section (34 decls) **and**, in the NumberTheory module, `placeModulus` + the fin-component norm lemmas (5 decls) — two subjects under one label |
| `P6B.JE2aHMod` | `NumberTheory/AdelicHaar/AdelicModulus` | 19 | the `ẑ`-coset / transversal modulus machinery (46 decls) |
| `M4aS4` | `NumberTheory/AdelicHaar/{PlaceMeasure,AdelicModulus,ArchModulus}`, `Adelic/WeylIntegrable/{Assembly,LatticeEstimates,UniformBound}`, `Iwasawa/Complex/{Core,Decay}`, `Analysis/Calculus/SeminormBound`, `MeasureTheory/FourierDecay` | 30 | place measures (29 decls in `PlaceMeasure`) **and** transversals (4 decls in `AdelicModulus`) |
| `M4aP3B` | `Analysis/Calculus/SeminormBound` (`M4aP3B.Rows.UniformSeminorm`), `MeasureTheory/FourierDecay` and `Iwasawa/Complex/{Core,Decay}` (`M4aP3B.FourierDecay`) | 4 | **a source-file reference in a docstring**, not a namespace — drop or repoint |
| `RINHFold` | `Adelic/InducedSectionFlat` (sections only) | 6 | fold markers, not namespaces |

Proposed map as executed: `P6B.JE2aFlat` (InducedSectionFlat) →
`AutomorphicForm.FlatInducedSection`; `P6B.JE2aFlat` (AdelicModulus) →
`NumberField.AdeleRing.PlaceModulus`; `P6B.JE2aHMod` → `NumberField.AdeleRing.ZhatModulus`;
`M4aS4` (PlaceMeasure) → `NumberField.AdelicHaar.PlaceMeasure`, `M4aS4` (AdelicModulus) →
`NumberField.AdeleRing.HasTransversal`; `M4aP3B`/`RINHFold` → drop (sections and 4 helpers).
Two of these pairs **must move together** (`P6B.JE2aFlat` is declared in two modules and
`InducedSectionFlat` reuses `AdelicModulus`'s copy), so it is all-or-nothing per label —
a naming sweep, not a set: ~11 files, 3 hub modules (2 and 8 importers), mechanical edits, a
`dedup`-free pass with only builds to pay. Not done as of 2026-11-02 (SET-AF7 §5 records where it
was noticed: the new `open AutomorphicForm.P6B.JE2aFlat` in the big-cell module).

### The FTF1 left half's nine pre-cut declarations — in the pin only — **RESOLVED 2026-11-02**

> **Resolved by SET-AF6's manager's layer.** The left halves were promoted out of `Reserve/` into
> `FLTForHuman/AutomorphicForm/Adelic/FactorizableTestFnArchSmooth{,Complex}Left.lean`, public at the
> port's content names, and all nine declarations below were restored from the pin there (the four
> real ones and the five complex ones). `Reserve/AutomorphicForm/Adelic/` is now empty. The record
> below is kept as written.

On 2026-10-23 the FTF1 left halves moved to
`Reserve/AutomorphicForm/Adelic/FactorizableTestFnArchSmooth{,Complex}Dead.lean`, but an earlier
pass had already cut nine declarations of that half from the live modules, so they have no home in
the port at all:

* real, `S_AutomorphicForm_IsFactorizableTestFn_isArchSmoothAt_and_archDerivAt_eq_tensor.lean`:
  `e8l5_archFlowAt_inv` :392, `e8l5_continuous_cD` :427, `e8l5_glFin_archFlowAt` :486,
  `e8l5_isFactorizableTestFn_leftDeriv` :541;
* complex, `S_…_isArchSmoothAtComplex_and_archDerivAtComplex_eq_tensor.lean`:
  `e8l5_exists_compact_support` :363, `e8l5_continuous_cD` :429, `e8l5_continuous_LD` :433,
  `e8l5_isFactorizableTestFn_leftDeriv` :543, `e8l5_leftDeriv_tensor` :550.

Nothing in the port needs them — the headline and the pin's own `solution` reach only the right
half — so this is deferred API, not a gap in a proof. It matters only if the left action is taken
up: the shelves then lack these nine (and are ragged against each other, see their headers), and
the fix is to port them from the pin under the rename map the shelf headers carry. Prices: 3–19
lines each, all `private`.

### `Eaux_apply` — a pin-public unfolding lemma with no consumer, deferred from FR1

`Eaux_apply (a b : ℕ) (τ : ℍ) : Eaux a b τ = E₄ τ ^ a * E₆ τ ^ b` is pin-public at
`S_ModularCurve_exists_qExpansion_slash_fricke_eq_and_conj_eq_slash_gamma0.lean:605`. It is used
**nowhere** in the pin — a `grep -c` over the whole tree finds the declaration line only — and the
FR1 module does not need it, so [deligneSerre/WORKORDER-FR1-fricke-reciprocity.md](deligneSerre/WORKORDER-FR1-fricke-reciprocity.md)
deferred it rather than open `WeightOne/Gamma0Integral.lean` to append one line. If a consumer ever
appears its home is beside the public `Eaux` in that module (`:1628`), appended at the pin's
signature with a `pin:` row — the treatment `frickeConj` got. Nothing any pin file uses is missing;
the entry is here so that a later reader does not mistake the omission for an oversight.

### `Def_AutomorphicForm_CuspidalSpectrumCarrier` — **closed 2026-11-02 (landed and consumed)**

Landed as `FLTForHuman/AutomorphicForm/Adelic/Cusp/SpectrumCarrier.lean` (289 lines, **41 declarations,
41 `ok`**) with its `Def_AutomorphicForm_CuspidalSpectrumSubrep` sibling (104 lines, 11 `ok`) in
`Cusp/SpectrumSubrep.lean`, and consumed in the same set: the deferred 234-line slab bound
(`CuspidalSpectrum.exists_forall_setLIntegral_le_mul_setLIntegral_of_isSlabFundamentalDomain_of_coversModCentre_ample`)
landed in `Cusp/SpectrumPairing.lean` (`2 ok`), together with five carrier-API rows, the general
norm-exponent node whose only port copy had been the ℚ statement (FR-0092), and the row the set makes
ready (`exists_hasModulus_of_isCuspConstituent`, 37). Scope and numbers:
[topics/automorphicForm/SET-AF1.md](topics/automorphicForm/SET-AF1.md) §1.4–§1.5; the entry is deleted
because nothing of it is owed.

### `Def_ModularCurve_EigenformIdeal` — the gate of `omegaRow_T2`'s definition layer

Deferred 2026-10-20 while porting the nine small-family pairs (WORKORDER-MG3, group C). The 24-line pin
module defines three declarations **in terms of** declarations of another pin definition module:

- `ModularCurve.IsEigenformIdeal (N) (𝔪 : Ideal HeckeAlg) : Prop` :=
  `∃ f IsNormalizedEigenform …, 𝔪 = eigenIdeal (…)` — uses `eigenIdeal`;
- `ModularCurve.EigenformSupportAt` := `EigenformSupport p J (IsEigenformIdeal N)` — uses `EigenformSupport`;
- `ModularCurve.EichlerShimuraDataAt` := `EichlerShimuraDataReduced … (IsEigenformIdeal N)` — uses
  `EichlerShimuraDataReduced`.

All three of `eigenIdeal`, `EigenformSupport`, `EichlerShimuraDataReduced` live in
`Definitions/Def_HeckeGalois_EichlerShimura.lean`, which this register already records as blocked
(`ModularForms/HeckeFiniteAlgebra.lean`, "Still blocked (not this module)"; §`exists_hasEquivariantPrimitiveOf`
above). Homing the 24-line gate therefore means homing that module and its prerequisites first.

**What is deferred is only the gate.** `ModularCurve.omegaRow_T2` (447 pin lines) and its six
`ModularForm`/`ModularCurve` premises reference none of the three declarations
(`rg -c 'eigenIdeal|EigenformSupport|EichlerShimuraDataReduced' P2M/Sol/S_omegaRow_T2.lean` → 0), so the
pair landed without it. **Trigger:** a consumer that states `IsEigenformIdeal`, `EigenformSupportAt` or
`EichlerShimuraDataAt` — i.e. any `Def_HeckeGalois_EichlerShimura` consumer — must home that module (and
then this 24-line gate) first. Do not port a consumer of the three by stubbing them.

### `Def_Compat_Mathlib430` blocks A–C — not homed, only block D is

Decided 2026-10-20 while porting `AddAut.exists_mem_apply_eq_of_addOrderOf_eq_of_transvection_mem`
(WORKORDER-MG3 group D). The pin module (`Definitions/Def_Compat_Mathlib430.lean`, 340 lines, imported
by 197 pin `S_`/`Theorems` files) vendors four blocks of mathlib **4.30.0** API that `v4.34.0` renamed or
removed:

- **block D** (lines 124–340): `instance : Group (AddAut A)` plus thirteen primed lemmas
  (`coe_mul'`, `mul_apply'`, `inv_def'`, …). **Homed** as `FLTForHuman/Algebra/AddAut/Compat.lean`,
  because v4.34 gives `AddAut` only an *additive* group and the `AddAut` node's statement
  (`(H : Subgroup (AddAut (ZMod M × ZMod M)))`) cannot elaborate without a `Group` instance. `rg` cannot
  see this need — it is a typeclass instance, not a symbol — so a "the compat import is dead" reading is
  wrong here.
- **blocks A–C** (lines 20–122): the v4.30 `Representation`/`Rep` API (`ofMulActionFinsupp*`,
  `leftRegularHomFinsupp*`, and their `Bridge` lemmas). **Not homed**: no port consumer, and vendoring
  old representation API wholesale invites future landings to use it instead of adapting to `v4.34`.
  Trigger: any ported node whose statement or proof names one of those declarations — then home the
  block that is needed, verbatim, at the pin's suffixed names, and record it here.

### `HeckeEis.coresHom_eq_transfer` — a definition gate still deferred

Deferred 2026-10-20 at the close of WORKORDER-MG3 phase 2, when the column stopped cutting this front.
It is a statement-level gap (nothing in the port can be imported for it) and it asks for a pin
definition module the port has never homed:

| node | pin lines | gate module | gate lines | pin importers |
|---|---:|---|---:|---:|
| `HeckeEis.coresHom_eq_transfer` | 59 | `Def_Gamma0HeckeOperatorHom` (`HeckeEis.coresHom`, `transferAux`, `coe_transferAux`) | 304 | 144 |

`rg` over `FLTForHuman/` still finds no `coresHom`/`transferAux`; that gate remains deferred.
**Trigger**: home `Def_Gamma0HeckeOperatorHom` **whole and verbatim** (playbook §2.3), with its own
`spec-pin:` header, before stating the node.

### The `LocalNewvector` pair of WORKORDER-MG3 — a definition gate bigger than the family

Deferred 2026-10-20 while phase 2 was dispatching. The two nodes — `LocalNewvector.AdelicSpan.exists_hasNewvectorConductor_le_factorization`
(58 pin lines) and `…exists_mem_span_fixed_padicK1_of_fixedSubmodule_padicK1_ne_bot_of_apply_mul_finEmbed_eq` (589) — total
647 pin lines, but **none of the vocabulary they are stated over is homed**. The gate, measured by the group that found it:

| pin module | lines | pin importers | needed for |
|---|---:|---:|---|
| `Def_LocalNewvector_AdelicSpanCarrier` | 179 | **173** | both (`LocalNewvector.AdelicSpan`, `AdelicFnCarrier`, `AdelicSpanSubmodule`) |
| `Def_LocalNewvector_ConductorDatum` | 114 | 56 | both (`fixedSubmodule`, `mem_fixedSubmodule_iff`, `HasNewvectorConductor`, `congruenceK1_le_integralSubgroup`) |
| `Def_RepTheory_GL2CongruenceSubgroup` | 531 | 23 | node 2 (`FLT.SmoothVectors.gl2CongruenceSubgroup` and its API) |
| `Def_LocalLanglands_IntegralSubgroupCompact` | 40 | 17 | node 2 (`FLT.SpectralSide.isCompact_coe_integralSubgroup_padic`) |

≈ **864 pin definition lines for a 647-line family** — it is not a small family, and `AdelicSpanCarrier`
(173 pin importers) and `GL2CongruenceSubgroup` (531 lines) are definition sets with consumers of their
own, so they want an order and a review of their own rather than being a side-charge on a pair.

Two further pin definition modules are touched **only** by the wrappers' `open`/`attribute` lines (so
dropping them leaves no statement effect; record the drift): `Def_LocalNewvector_PrincipalSeriesCarrier`
(255, the `PSCarrier` `attribute [-instance]`/`[-simp]` prelude) and
`Def_AutomorphicForm_DihedralWeightOneLift` (30, an `open … DihedralWeightOne`).

**Update 2026-11-19 (SET-AF89):** `Def_AutomorphicForm_DihedralWeightOneLift` is no longer owed by
this family — it was ported whole, with its own `Def_LanglandsTunnell_DeltaLift` dependency, at
`FLTForHuman/LanglandsTunnell/DihedralWeightOneLift.lean` and `…/DeltaLift.lean` for the weight-one
boundedness row. The `Def_LocalNewvector_PrincipalSeriesCarrier` half and the 864-line gate above
remain open.

Already homed and *not* owed: `LocalNewvector.padicK1`/`congruenceK0`
(`RepTheory/LocalNewvector/CongruenceSubgroupK1.lean`), `AdelicDock.*`
(`NumberTheory/AdelicDock/LocalEmbedding.lean`), `FLT.SmoothVectors` (`RepTheory/SmoothVectors.lean`),
`AdelicLevel.*`, `LocalGL2.integralSubgroup`, and the `open`-only
`FLT.SpectralSide.isOpen_coe_integralSubgroup_padic`. **Trigger:** the next session that wants these two
nodes homes the four modules **whole and verbatim** (playbook §2.3), `spec-pin:`-header each, before
stating either node.

### The exact-volume / L2 chain — `Def_AutomorphicForm_{Gamma0ExactVolume,FundamentalDomainExactVolume,EisensteinScattering,L2ProductionInstance,L2AutomorphicCarrier,TruncatedDomainPartition}`

Deferred 2026-10-17 while porting `CuspForm.peterssonOn_hecke_eq_conj_mul_of_hasNebentypus`
(record: [topics/deligneSerre/TOPIC-petersson-hecke-adjointness.md](topics/deligneSerre/TOPIC-petersson-hecke-adjointness.md)). The pin's
`Def_AutomorphicForm_ModularFundamentalDomain.lean` (217 lines) reaches this six-module chain
(1,436 pin lines: 176 + 236 + 278 + 111 + 147 + 488) only for five facts:
`volume_fd_diff_fdo`, `volume_fdo_eq_volume_fd` (from `Gamma0ExactVolume`), `volume_fd_eq`,
`gate_volume_ne_zero` (from `FundamentalDomainExactVolume`) and `measurableSet_smul_fd` (from
`L2ProductionInstance`). The port's
`FLTForHuman/AutomorphicForm/UpperHalfPlane/ModularFundamentalDomain.lean` carries the first two
and the last `private` — short measure-theory proofs over the already-ported
`FundamentalDomainVolume`/`HyperbolicMeasure` — and wires the other 16 public declarations of the
module verbatim.

Deferred:
- the four gate theorems of `ModularFundamentalDomain` (`gate_not_isFundamentalDomain_sl2z`,
  `gate_two_routes`, `gate_factor_two_load_bearing`, `gate_two_routes_ne_zero_ne_top`), the only
  consumers of `volume_fd_eq = ENNReal.ofReal (π / 3)`;
- the whole public surface of the six modules above.

**Not a D-S dependency of its own.** Checked against the 1,396 needed rows of
`frontier.py --ds --include-leaves --list`: no needed node imports any of the six directly; they
enter only through `ModularFundamentalDomain`, which three needed nodes use — this row,
`CuspForm.norm_sq_eq_pow_of_qCoeff_mul_eq_of_not_factorsThrough` and
`CuspForm.norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen`. The latter two additionally need
`Definitions/Def_CuspForm_PeterssonCoset.lean` (744 lines), not ported and not needed here.

### `MeasureAssembly.archBorel` — duplicate of `AutomorphicForm.glBorelOf`

`AutomorphicForm.MeasureAssembly.archBorel`
(`FLTForHuman/AutomorphicForm/Adelic/RightConvComm/MeasureAssembly.lean:61`) is statement-identical
to the pin's `glBorelOf`, which landed at `AutomorphicForm/Adelic/ArchHaar.lean`. The adapter is
used as a `local instance` in `MeasureAssembly.lean` and in `SliceCentrality.lean:55`. Collapsing
the twin edits two modules of the `RightConvComm` cone. Price:
`build_ladder.py --edit FLTForHuman/AutomorphicForm/Adelic/RightConvComm/MeasureAssembly.lean`.

### `CuspForm.exists_degeneracy_gamma1_hasNebentypus` — two unported definition modules

The frontier lists this row ready (218 silo lines); it is not. Its `S_` file imports and uses
`FreyPackage.ModMCarrier.rescaleSlash_isZeroAt`, and neither of the modules supplying it is ported:

- `Definitions/Def_ModularForm_AtkinLehnerDatum.lean` (157 lines, 21 declarations);
- `Definitions/Def_FreyPackage_ModMCarrier_Rescale.lean` (176 lines, 10 declarations).

It is a different subject from the landed Γ₁/Nebentypus pair (nebentypus under the `V_d`
rescaling) and needs its own definition-first order. Reproduce:
`python3 tools/deps/port_advise.py --nodes CuspForm.exists_degeneracy_gamma1_hasNebentypus`.

### `ModularCurve.exists_hasEquivariantPrimitiveOf` — unported pieces of the period API

Landed with its 28-citer `ModularCurve.Period` API in
`FLTForHuman/ModularForms/EichlerShimura/{PeriodPrimitive,PeriodIntegral,PeriodOf}.lean`
(vocabulary and `Γ₀(N)` lattice; `periodOf`/`periodLatticeOf`/`HasEquivariantPrimitiveOf`/
`periodMapOf`). Not ported, because no consumer of this node reaches them:

- `Def_ModularCurve_PeriodTransfer.lean` (150 raw / 104 content): `conjRel`/`conjSubgroup`/
  `conjPrimitive`, `traceRep`/`transferElt`/`traceSum`, `IsEquivariantPrimitive.traceSum`;
- the `Hecke` section of `Def_ModularCurve_PeriodLattice.lean` (≈185 raw):
  `cuspHeckeGen`/`cuspHeckeAeval`/`cuspHeckeRep`/`dualHeckeRep`/`PeriodLatticeHeckeStable`/
  `periodLatticeModule` — the only piece that pulls in `Def_CuspForm_HeckeAlgebra` and
  `Def_HeckeGalois_EichlerShimura`;
- the `CuspForm` Petersson block of `Def_ModularCurve_PeriodOf.lean` (≈30 raw):
  `peterssonIntegrandOf`/`peterssonOf`.

Trigger: the Hecke-stability consumers (`periodLatticeHeckeEnd*`, `PeriodLatticeHeckeStable`) and
the period-transfer consumers (`IsEquivariantPrimitive.traceSum`).
`Def_ModularCurve_PeriodLattice.lean` is in the checker's `SOURCES` for its `Period` section only;
adding the `Hecke` section must not disturb the names already verified from it.

### `JOne.torsionGaloisRep` / `diamondOneBar` — the unported `Pic0` action/torsion block

Five declarations omitted from the X₁ Hecke/diamond inputs because their prerequisite is unported:

- `JOne.torsionGaloisRep`, `JOne.torsionGaloisRep_apply`, `JOne.coe_torsionGaloisRep_apply`
  (pin `Definitions/Def_ModularCurve_X1.lean:189-207`);
- `diamondOneBar`, `diamondOneBar_apply` (pin `Definitions/Def_ModularCurve_X1Diamond.lean:98-103`).

The missing prerequisite:

- `Pic0.torsion` / `mem_torsion` / `instModuleZModTorsion` (pin
  `Definitions/Def_AlgebraicCurve_DivisorClassGroup.lean`);
- the `SMul`/`DistribMulAction (SemilinearAut K F)` actions on `Divisor` and `Pic0`,
  `degZeroSMulHom`, `smul_mem_torsion`, `instSMulTorsion`/`instDistribMulActionTorsion`,
  `instSMulCommClassZModTorsion`, `SemilinearAut.torsionRep` (pin
  `Definitions/Def_AlgebraicCurve_BaseChangeGalois.lean:206-356`, ≈150 content lines); decided
  home `AlgebraicCurve/Defs/SemilinearAut.lean`, beside the `Pic0.torsion` block in
  `AlgebraicCurve/Defs/Divisor.lean`;
- `ModularCurve.PicAction` (pin `Definitions/Def_ModularCurve_ArithmeticGalois.lean:85-105`),
  decided home `ModularCurve/Defs/ArithmeticGalois.lean`.

Size ≈170 content lines plus the `Pic0.torsion` block; it edits three frozen files, so it is a
definitions-first mini-set with its own review gate. Consumers: the five declarations above and the
successor targets `ModularCurve.heckeDiamondCommuteBar`,
`ModularCurve.rationalRankTwoNebentypus_family`,
`ModularCurve.moduleFinite_padicInt_tateModule_jOne`, `CuspForm.IsEigenformWith.exists_galoisRepAdic_*`.
Not on the `heckeDiamondInputsAll` cone.

Frontier caveat: `ModularCurve/X1/Defs.lean` and `X1/Diamond.lean` are in `PORT_FILES` and their pin
files in `SOURCES`, so a citer that reaches `JOne.torsionGaloisRep` reads one node closer than it
is. Treat those citers as blocked on this entry.

### `Def_EllipticCurve_FunctionFieldPullback` — the remainder behind `placeOf`/`transEquiv`

`FLTForHuman/WeierstrassCurve/Place/PointPlace.lean` ports only what the `weilPairing0` entry point
consumes: `Point.xc`/`yc` (with `xc_some`/`yc_some`, `nonsingular_xc_yc`, `eq_some_xc_yc`),
`placeOf`/`placeOf_asIdeal`, `transEquiv`. `placeOf` is re-derived over the port's
`CoordinateRing.heightOneSpectrumOfEquation` and `transEquiv` over
`WeierstrassCurve.Affine.translationAlgEquivOf` (`Velu/Engine.lean`); the pin's
`transPull`/`pointPull`/`pointHom` route is not transcribed.

Unported (the node's algebraic content — the pullback/translation/multiplication dictionary):
`genericX`/`genericY`, `evalEval_baseChange_polynomial`, `genericPoint`, `pointHom` and its lemmas,
`pointPull`, `FunctionField.algHom_ext`, `exists_eq_baseChange_of_isIntegral_xc`,
`not_isIntegral_xc_of_ne_baseChange`, `genericPoint_*`, `transPull` (with `map_*`/`transPull_*`),
the `transEquiv_*` lemmas beyond the definition, `negPull`/`negEquiv`/`MulGood`/`mulPull`,
`exists_point_xc_eq`/`infinite_point`.

Consumers: the Frey/Galois-representation and `Elliptic/PeriodPair` cones; port the node whole
before pricing those through `PointPlace.lean`. Frontier caveat: the pin file is in `SOURCES` and
`Place/PointPlace.lean` in `PORT_FILES`, so a citer reaching `transPull`, `pointHom`, `genericPoint`
or `negPull` also reads one node closer than it is.

### `NumberField.TateGlobal.integrable_refMeasure_mul` — blocked on the `v4.34.0` product-measure API

Pin file **B**, `S_NumberField_TateGlobal_integrable_zetaIntegrand.lean:5146` (pinned `aa2d8b3`):

```lean
theorem integrable_refMeasure_mul {L} [NormedRing L] {A} {B} {C}
    (hA : Integrable A (archRef μa)) (hB : Integrable B (sRef S μf))
    (hC : Integrable C (deepRef S)) :
    Integrable (fun q => A q.1 * (B q.2.1 * C q.2.2)) (refMeasure S μa μf)
```

The statement carries no measure hypotheses (mathlib `v4.33.0` proved `Integrable.mul_prod`/
`smul_prod`/`op_fst_snd` with `omit [SFinite ν]`). In `v4.34.0` those lemmas carry `[SFinite ν]`,
and the gap is wider than them: `Measure.prod_restrict` needs `[SFinite μ] [SFinite ν]` on the
**unrestricted** factors, and `Measure.prod_eq` needs `SigmaFinite`.

The statement is true and the port already proves the needed s-finiteness — `Integrable f μ` makes
`μ.restrict (Function.support f)` s-finite, which is
`MeasureTheory.sFinite_restrict_support_of_integrable` in
`FLTForHuman/MeasureTheory/Integral/Prod.lean` — but the `v4.34.0` product-measure API cannot
consume it. A general-statement dispatch must first redevelop that API for non-s-finite measures;
it must not change the statement.

The headline `NumberField.TateGlobal.integrable_zetaIntegrand` and the downstream chain are
complete: the declaration's only consumer, `integrableOn_unitsOutside_norm_mul_ideleNorm_rpow`
(B:5190), states the step in a section that carries the Haar hypotheses, and the port inlines the
s-finiteness there. Any other `S_NumberField_TateGlobal_*` file needing the general form is blocked
on the same redevelopment.

### `AlgebraicCurve.linearIndependent_of_constantFieldExtension` — the unported second node

The landed node is
`AlgebraicCurve.linearIndependent_of_constantFieldExtension_of_isAlgClosed` (583 lines, silo rank 1)
in `FLTForHuman/AlgebraicCurve/IsCurveOver/ConstantFieldExtension.lean`. The pin proves the same
development a second time in `S_AlgebraicCurve_linearIndependent_of_constantFieldExtension.lean`
(579 lines, `[CharZero K]` in place of the separating-transcendental route); **17 of its 21
declarations are statement-identical** to the landed ones.

That second node is unported, is demanded by 16 nodes of the same cone, and cites nothing — a graph
leaf, so `frontier.py --ready` drops it by design and it appears only under `--include-leaves`
(`used_by` 16 / 19). Four further declarations (`algebraMap_mem_adjoin`, `exists_ringHom_adjoin`,
`isIntegral_algebraMap`, `transcendental_algebraMap`) are statement-identical in the unported
`S_AlgebraicCurve_genus_eq_of_constantFieldExtension_of_isAlgClosed.lean`
(lines 344/353/358/368) and want one home. Cut the two as one cluster; scope and prices are in
[topics/algebraicCurve/TOPIC-constant-field-extension.md](topics/algebraicCurve/TOPIC-constant-field-extension.md).

### `ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` — the unported C2 row

Not a leaf: its one substantive proof step is the premise
`ModularForm.exists_basis_gamma1_qCoeff_mem_range_ratCast`, which is unported — only the `CuspForm`
twin is (`FLTForHuman/ModularForms/WeightOne/Gamma1IntegralBasis.lean:871`) — and the twin cannot
substitute, because the headline's `f` is a `ModularForm (Gamma1 N) k` for arbitrary `k : ℤ` and
the cuspidal subspace does not span the Eisenstein part.

Unported closure under `--frontier sources`: **10 nodes / 5,172 raw `S_` lines** (8 `ModularForm` +
1 `WLight` + the row's 36), headed by `ModularForm.span_frickeRational_E4_pow_E6_pow_eq_top` (1,524)
and `ModularForm.exists_gamma1_frickeRational_sigmaTransport` (772), then the
`…_mem_adjoin_exp`/`…_eq_algEquiv_apply`/`…_mem_range_ratCast` steps and
`ModularForm.exists_mul_E4_pow_mul_E6_pow_eq_iff` (424). The default frontier prices the row at
1 node / 36 lines.

Needs its own definition-layer-first `ModularForm`-side work order, not a row on a `ModularCurve`
shelf. Reproduce:
`python3 tools/deps/frontier.py --target ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1 --frontier sources`.
Record: [topics/modularCurve/WORKORDER-C2-x1-function-field.md](topics/modularCurve/WORKORDER-C2-x1-function-field.md)
§2, §9, and the docstring of `FLTForHuman/ModularCurve/X1/IntegralityJqNModC.lean`.

### `WeierstrassCurve.Affine.exists_intermediateField_countable_map_eq_of_isAddCyclic_ker_pointMapOfPushforward`

The D row restated in two-curve form; do not transcribe the pin file. `port_advise` finds **107 of
its 183 declarations** already statement-identical in the port (≈2,077 raw lines; 76 trusted + 31
suspect), of which 26 of the 27 `private` hits are D-2's descent core in
`WeierstrassCurve/Isogeny/IntermediateField.lean` (`iA_*`, `iCa_*`, `iPFA_*`, `iPFE_*`, `iCa_K₀`,
`iP_xP`); 9 of the 31 suspect hits are the tool's type-only `def … : Prop` match against
`PeriodPair.DiscriminantNeZero`, where the `KwD5*` class wrappers are new and the match is not.
`port_plan` prices it at **1,975 net-new** lines, not 3,729.

Genuinely new: the two-curve case — `ι : E'.FunctionField →ₐ[K] E.FunctionField` between
*different* curves, `KwD5BetweenCurvesSubfieldDescent` — which occurs only in this file; every
`∃ K₀ …` in the port is one-curve. The new layer is the `hSD_*`/`cfe_*`/`ChiCompChiEqPhi` block plus
the `NoAC` engine (below), ≈1.1k lines by hand.

Work shape: generalise D-2's landed chain to two curves in place (the descent helpers are already
`private` in `IntermediateField.lean`, so it is a promotion plus a second curve), and let the
headline compose with D-5's. Its only consumer is the 415-line capstone
`eval_modularPolynomial_map_j_eq_zero_of_isAddCyclic_ker_pointMapOfPushforward`. Reproduce:
`port_advise.py --nodes WeierstrassCurve.Affine.exists_intermediateField_countable_map_eq_of_isAddCyclic_ker_pointMapOfPushforward`,
then `port_plan.py` on its `--json`.

### The uniformization gate's remaining columns

The gate's unported closure is **13 nodes / 11,880 lines**: the S family (seam/index) 6,537 and the
D-descent family 4,764 (the D family has since landed). The j-line is on the `DeligneSerre` capstone
cone — `frontier.py --target DeligneSerre.exists_galoisRep_of_weightOne_qCoeff_hecke_eigen` lists
14 unported `PeriodPair.*` nodes / 9,071 lines, `jLattice_surjective` among them. Measurement:
[topics/velu/TOPIC-V5-periodpair-uniformization.md](topics/velu/TOPIC-V5-periodpair-uniformization.md)
(15,179 lines; the two classical theorems are on the path, not prelude).

Note: the port's `ModularForms/WeightOne/Defs/PeriodPair.lean` is a **different** object — the
weight-one prelude `periodPairOfTau`/`smulPeriodPair` over mathlib's `PeriodPair` struct.

### The rest of the `AutomorphicForm.LocalIntertwining` cluster

Two of the 19 nodes are ported — `integral_unramifiedWeylIntegrand_adicCompletion` and
`integral_smoothWeylIntegrand_adicCompletion`, sets LI-1/LI-2, with their prelude
(`TateGlobal/{WeylPrelude,WeylShell}.lean`); record:
[topics/automorphicForm/TOPIC-local-intertwining-weyl-integrand.md](topics/automorphicForm/TOPIC-local-intertwining-weyl-integrand.md).
The prelude is now in the port, so the rest are their own new files. Remaining, by the cluster's own
import order:

- **layer 0** — `integral_one_add_norm_sq_cpow_neg_eq_pi_div`,
  `integral_one_add_sq_cpow_neg_eq_GammaReal_div`,
  `integral_pow_mul_conj_pow_mul_one_add_norm_sq_cpow_neg`,
  `exists_bound_norm_integral_mixedSpace_archAtom_prod`,
  `integrable_{complex,real}Atom_and_integrable_moebiusShift`, the two
  `bounded_and_tendsto_integral_{weylShift_sub_integral_smoothAtom_adicCompletion,moebiusShift_sub_integral_*Atom}`,
  the two `tendsto_integral_{normSq_rpow_sub_one_mul_complexAtom,sq_rpow_sub_one_mul_realAtom}_nhdsGT_one_half`
  — 5–25 declarations each, and a 13-declaration shared block between
  `bounded_and_tendsto_integral_weylShift_…` and `integrable_smoothAtom_and_integrable_weylShift_adicCompletion`;
- **layer 1** — the two `moebiusShift` rows,
  `exists_meromorphicOn_eq_integral_smoothWeylIntegrand_adicCompletion`,
  `exists_one_sub_mul_integral_smoothWeylIntegrand_eq_sum`,
  `integral_finiteAdeleRing_prod_mul_finprod_unramifiedWeylIntegrand_mul_tprod` (1,291 lines, its own
  5-declaration block), `integral_pow_mul_conj_pow_mul_one_add_norm_sq_cpow_neg`,
  `integral_sub_I_div_sqrt_one_add_sq_zpow_mul_cpow_neg_eq_GammaReal` (465);
- **layer 2** — `integral_adeleRing_pureTensor_prod_mul_finprod_unramifiedWeylIntegrand_mul_tprod`.

### `Definitions/Def_LanglandsTunnell_TateLocalConstantsAt.lean` — the remainder

Only `higherUnitsAt` is ported (with the smooth headline, in `TateGlobal/WeylSmooth.lean`; the pin
file is in `SOURCES` for that one declaration). The rest of the module — `HasConductorExponentAt`,
`conductorExponentAt`, … — is unported; port the node whole when a consumer needs it.

### `ofReal_pow_cpow` — two `private` re-proofs beside a public port copy

`TateGlobal/WeylShell.lean` and `TateGlobal/WeylSmooth.lean` each re-prove it `private`: the public
port copy at `NumberTheory/NumberField/TateGlobal/EulerFactors.lean:80` is the same identity with the
binders `(x) (m) (s)`, while the LocalIntertwining pin spells them `(a) (s) (k)`, and a `private`
declaration is not importable. Unifying them means generalising the public copy's binders, which
edits a frozen module.

### Orphan phantoms — pin headlines the port states only from behind `private`

`frontier.py`'s `names` tier counts `private` declarations as ported, so a pin headline whose only copy
is `private` leaves the demand while nothing can import it and no checker has diffed it. Scanning every
port module's private declarations against the pin's public `Theorems/` statements
(`tools/deps/phantom_scan.py`, untracked; method in
[logs/phantom-landings.md](logs/phantom-landings.md)) leaves **17 declarations in 12 modules** (scan
re-run 2026-10-25):

```
Algebra/FaithfulLatticeEigenvector.lean:98             Module.exists_ne_zero_forall_smul_eq_smul_of_algHom
AlgebraicCurve/IsCurveOver/FrobeniusSubfield.lean:386   AlgebraicCurve.existsUnique_pDigits_of_transcendental
AlgebraicCurve/P1/DivisorAction.lean:21                AlgebraicCurve.Place.ord_add_eq_of_lt
AlgebraicCurve/WeilExchange/Transport.lean:293         AlgebraicCurve.Place.sum_ramificationIndex_mul_inertiaDeg
ModularCurve/Analytic/Gamma0InvariantCore.lean:116     ModularCurve.PhiGen.mem_range_coeffEmb_of_forall_coeffMap_eq
ModularCurve/Analytic/Gamma0InvariantCore.lean:133     ModularCurve.PhiGen.exists_galoisPerm
ModularCurve/Analytic/Gamma0InvariantCore.lean:153     ModularCurve.PhiGen.mem_range_coeffEmb_qExpand_of_mem_inter
ModularCurve/Degree/Roof.lean:61                       ModularCurve.finrankAlong_heckeBetaBar
ModularCurve/Degree/Roof.lean:140                      ModularCurve.finrankAlong_towerInclBar_of_eq
ModularCurve/Degree/Roof.lean:150                      ModularCurve.finrankAlong_towerSubstBar_roof
ModularCurve/Degree/Roof.lean:220                      ModularCurve.laurentBaseChange_adjoin_pair
ModularCurve/PhiGenIntegrality.lean:232                ModularCurve.PhiGen.intCoeffs_jq_pow
ModularCurve/PhiGenPoleBounds.lean:270                 ModularCurve.PhiGen.tPoleOrderLE_phiProd_conj_of_ne_zero
ModularCurve/X1/IntegralityJqNModC.lean:99             ModularCurve.qExpansion_E6_eq_map_mk
ModularForms/Hauptmodul.lean:342                       ModularCurve.exists_aeval_jq_sub_holomorphicAtInfty
WeierstrassCurve/IsogenyEndDatum/DualEndData.lean:63    WeierstrassCurve.finite_torsionBy_of_natCast_ne_zero
```

The fix is per node a one-line `private` → public where the statement is the module's own subject, or
a lift into a subject module where it is not — plus the same `spec-pin:` wiring. Twelve of the
seventeen are the `ModularCurve` q-expansion / `PhiGen` / degree layer, so one order can take them
as a family. **Do not schedule them off `--ready`-style pricing:** the demand does not currently show
them at all (that is the bug). The batched dependent wave for these refactors is owed and recorded in
[logs/build-time-issues.md](logs/build-time-issues.md) §3b.

The **29 `twin`** hits are *not* on this list: a public declaration elsewhere already states the same
theorem under another name (the pin's `solution`/`impl` wiring, e.g. `Saturation.main`). Leave them.

## Open follow-ups

### The `phiIrreducible` block: an **interface change**, not unported mathematics (the MD-005 five)

Two columns read the five `phiIrreducible` rows of `spec/METADATA-ISSUES.md` §MD-005
(`ModularPolynomialData.eq_all`, `phiIrreducible_of_prime`, `exists_phiIrreducible`,
`exists_phiIrreducible_of_finrank_eq`, `phiIrreducible_all`) as porting debt, and SET-AF125 priced a
"~1,900-line column" behind them. **That reading is wrong**: the `jq refactor` (`656567c`, 2026-11-13)
refactored the block. Its mathematics is in the port in the refactored shapes, and the pin's bundled —
and, for `phiIrreducible_all`, universal — statements were **removed because of their shape**, not
deferred. There is no phi column to port.
The registry entry with the pin shape, the port shape, the bridges and the porting recipe is
[topics/TOPIC-interface-changes.md](topics/TOPIC-interface-changes.md) **Entry 10**; the short version:

| pin row | port shape (home) | state |
|---|---|---|
| `phiIrreducible_all`, `phiIrreducible_of_prime` | `PhiGen.phiIrreducible_of_splits` — irreducibility given the split at a prime level, over an arbitrary field (`ModularEquation/Existence.lean:580`) | **ported** |
| `exists_phiIrreducible`, `exists_phiIrreducible_of_finrank_eq` | `PhiGen.exists_phiIrreducible_evalSymm` — existence at a prime level, `EvalSymm` included (`ModularEquation/Existence.lean:747`) | **ported** |
| `ModularPolynomialData.eq_all` | `eq_all` verbatim (`:447`) **and** `ModularPolynomialData.subsingleton` (`:457`) in `ModularPolynomialHasseDescent.lean` | **ported** |

The follow-up is the *wire*, not the mathematics: MD-005 lists these five as `SOURCES`/`Thm_` rows whose
pin node no port declaration carries, so `frontier.py`'s source tier counts them as ported (correctly,
by accident) and `twin_scan --node` reports each `new` (name/statement-anchored, so it cannot see the
refactor). The phi workstream's cure is its own: promote, or close the wire by deleting the five
`Theorems/Thm_…` rows (the `S_` rows stay). Until then, a set's shelf read should treat them as ported
and **not** as a column — `--selfcheck` will keep listing them, and that listing is the marker set, not
a work backlog.

**What the same audit corrected.** The `bijOn`-side row SET-AF112 recorded as a false ready,
`WeierstrassCurve.bijOn_cyclicQuotientJ_isRoot_modularPolynomial_of_transcendental_j` (1,133 silo), is
**ported and `check_port`-green** (`ModularCurve/ModularPolynomialCyclicQuotient.lean`, 1 ok / 0
mismatch), as are its three premise rows (`twin_scan`: TWIN-public). Its consumer,
`WeierstrassCurve.exists_equiv_addSubgroup_isAddCyclic_isRoot_modularPolynomial_of_transcendental_j`
(292 silo, 6 `private` helpers), was therefore never gated — SET-AF125 took it as its order P
([topics/automorphicForm/SET-AF125.md](topics/automorphicForm/SET-AF125.md) §4).


### `lean_parser.ENCLOSE_RE` swallows a bare `end` followed by `end Name` — full names key one frame too deep

**Open.** `spec/lean_parser.ENCLOSE_RE` matches an `end` and then, optionally, `\s+` plus its name; the
`\s+` crosses newlines, so

```lean
end          -- closes a section
end Foo      -- closes a namespace
```

is read as one event whose endname is the word `end`, and the `end Foo` is swallowed. Every
declaration after it is keyed one frame too deep — observed in
`AutomorphicForm/Adelic/FactorizableTestFnArchSmoothComplex.lean`, where the private twin first came
out as `…IsFactorizableTestFn.Complex.AutomorphicForm.IsFactorizableTestFn.solution`, which is why that
module's engine section is *named* (`section E8Engine`). Matching is by last name and content hash, so
no verdict is wrong today; the damage is confined to full-name keys — `spec/decl_markers.tsv` rows, the
corpus's name column, and any tool that resolves a full name. Exposure, measured 2026-10-23:
**82 adjacencies in 62 port files**, 1,662 in 1,211 pin files.

**A second consequence, measured 2026-11-27 (SET-AF110A, FR-0334).** It is no longer only a full-name
key: the manager's review harness generates its `#print axioms` probe from the *parsed* names, so a module
laid out `end` … `end Foo` made that probe fail with `unknownIdentifier` and the harness print
`PROBLEMS: 1` while every axiom was clean. The workaround there was a re-layout (the headline declared
inside the namespace at its bare name); the *diagnosis* rule is that a harness `PROBLEMS: 1` on an axioms
probe with no `sorry`/`error` line is this bug until the probe's names are checked.

**Fix.** `\s+` → `[ \t]+` in the two name groups of `ENCLOSE_RE` (and `(?P<indent>\s*)` → `[ \t]*`).
Then rebuild the corpus — `python3 spec/statement_db.py build`; the stamp carries the parser digest, so
every cached verdict invalidates — and re-run `check_port --all` plus `--strict-markers`, expecting
0 mismatch / 0 missing / 0 stale. **Workaround until then**: name every `section` (`section Foo` /
`end Foo`), which makes both `end`s explicit.

### The AC3 engine carries the pin's engine tokens — a checker rename map, then one rename pass

**Open.** `AutomorphicForm/Adelic/ArchCompactOrbit.lean` and `ArchCutProjector.lean` (landed
2026-10-22) ship their public surface under the pin's spellings: `Ecf`, `ρc`, `QM`, `Qc`, `CA`, `CB`,
`projCA`, `goodComponents`, `cutc`, `cutM`, `underSub`, `archRep`, `ArchIsometryProd`, `ℂK`. The target
spelling is [WORKORDER-AC3](automorphicForm/WORKORDER-AC3-arch-cut-projector.md) §3; why they were
kept, and the mechanism that unblocks a rename (a `pin:`-driven rename map applied to the pin side of
the comparison before hashing), are in that order's §3 and §9. **Price**: ~20 lines in
`spec/check_port.py` plus a `--selftest` case with a renamed type inside a statement; then the
fourteen names move in one pass (79 statements, no mathematics), the `pin:` rows are re-pointed and
the two module headers updated. **Trigger**: the pass that opens these modules for another reason —
both sibling consumers (`exists_linearMap_archCutProjector`,
`exists_rightConv_eq_of_archCutProjector`) are unstarted, so the churn is at its minimum today and
grows with the first import.

### `typeSubmodule_eq_typeSpan` is one codomain short — a generic bridge at arbitrary `G`

`AutomorphicForm/Adelic/RightConvComm/SliceCentrality.lean:76` states the type-submodule ↔ type-span
dictionary for `e : H →* GL (Fin 2) (InfiniteAdeleRing F)`, but the archimedean cut lives on
`AdelicGL2 (𝓞 F) F`, so it does not apply there. `AutomorphicForm/Adelic/ArchCutProjector.lean`
(landed 2026-10-22, [WORKORDER-AC3](automorphicForm/WORKORDER-AC3-arch-cut-projector.md) §9) carries a
`private` twelve-line adapter, `typeSubmodule_eq_typeSpanOf`, at arbitrary `G` — the same proof with the
codomain generalized. The generic form (`e : H →* G`, both groups arbitrary) belongs beside
`typeSpan`/`rightRep` in `RepTheory/BiIsotypic.lean`, where the port's generic representation theory
lives; the adapter then goes. Price: an edit to an existing module, so a manager's call with
`tools/deps/build_ladder.py --edit` (twelve lines plus its wire) — **no statement of an existing module
changes**, so the checker is unaffected. Take it when a second cut consumer appears, or when
`BiIsotypic` is opened for another reason. Known not to be needed yet: `exists_rightConv_eq_of_archCutProjector`'s
pin file carries no `Qc`/`projCA`/`cutc`, so that sibling imports `ArchCompactOrbit` and not this bridge.

### The `Γ₁` slash/level toolkit has a home; the copies it replaces are still in place

`FLTForHuman/ModularForms/Level/Gamma1Slash.lean` landed 2026-10-20 as the home of the block the
pin carries as `section Level` of
`S_ModularCurve_exists_qExpansion_slash_fricke_eq_and_conj_eq_slash_gamma0.lean`: `ΓGL`,
`restrictF`/`coe_restrictF`, `resLevel`/`coe_resLevel`, `resSL`/`coe_resSL`, `le_conj_of_SL`,
`slashForm`/`coe_slashForm`, the four property transfers `periodic_slash`,
`mdifferentiable_slash`, `bdd_slash`, `analyticAt_slash`, and the `Γ₁` facts `T_mem_Gamma1`,
`one_mem_strictPeriods`, `L_mem_strictPeriods_Gamma`, `Gamma_le_Gamma1` (18 declarations, wired to
the pin file, checker 18 ok). It is **not** a consolidation: the copies below were left in place,
because each sits inside a silo that the port transcribed whole and folding them in is a wave of
its own, to be taken when one of those modules is opened for another reason.

- `restrictF` (`restrictForm` elsewhere): **public at its pin home**,
  `ModularCurve/X1/Defs.lean:53` (+ `coe_restrictForm`, `restrictForm_apply`) — the pin's
  `Restrict` block of `Definitions/Def_ModularCurve_X1.lean`, where it belongs; `private restrictForm`
  at `WeightOne/Gamma0Integral.lean:1349`; `private restrictMF` at `Level/Degeneracy.lean:44`.
  Two private copies of a six-line `ModularForm` constructor remain.
- `T_mem_Gamma1`: public at `WeightOne/Defs/GammaRational.lean:262`,
  `Elliptic/PeriodPair/InvariantsTorsion.lean:1119`,
  `ModularCurve/X1/AtkinLehnerExchange.lean:1241`,
  `ModularForms/Eisenstein/WeightOneMultiplier.lean:645`; private at
  `ModularCurve/X1/Inputs.lean:154`, `HeckeEigenNebentypus.lean:120`.
- `one_mem_strictPeriods`: **the fact is mathlib's** — `Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem`
  for `T ∈ Γ`, and `@[simp] CongruenceSubgroup.strictPeriods_Gamma0`/`strictPeriods_Gamma1` for the
  level instances — so no home and no promotion is wanted: it is a `simp` at the call site
  ([logs/qexp-definition-layer-homes.md](logs/qexp-definition-layer-homes.md) §3). 37 copies remain
  (95 proof lines; 34 of them 1–2-line `simp`/`rw` spellings, the one real re-derivation being
  `ModularCurve/X1/FunctionField.lean:361`). A copy never earns a *promotion*; what it may keep is
  its `by simp` body. The working rule, refined: a single site writes `by simp` and no lemma; a
  `private` one-liner used twice or more in one file may stay (one elaboration in the olean instead
  of N `simp` calls, one point of repair, readable call sites) provided the body is `by simp`; a
  public copy stays only where a pin file states it, and a consumer that needs the fact should write
  `by simp` rather than import the module for it.
- `Gamma_le_Gamma1`: public at `Analytic/NormSqPow.lean:121` and `Defs/GammaRational.lean:272`;
  private at `Gamma0Integral.lean:1959` and `Gamma1IntegralBasis.lean:120`.
- `mul_inv_mem_Gamma1`: private at `X1/DiamondAut.lean:122` (the `γ 0 0` variant) and
  `Gamma0Integral.lean:1460` (the `γ 1 1` variant — the one the pin states).
- `slash_of_neg_mem`: private at `Gamma0Integral.lean:1750`.
- `coe_Eaux`: `Gamma0Integral.lean`'s copy is `private`, so `ModularForms/FrickeReciprocity.lean`
  writes its own two-line copy. That is the FR1 set's **single added twin** in the shape index
  (`shapes.py` on the landed module: 59 theorem/lemmas, one port twin, `coe_Eaux`); promote the
  host's copy in the wave that folds this block.
- `frickeConj`: now public at `ModularForms/HeckeFrickeTrace.lean`
  (`ALTraceIdentity.frickeConj`, appended 2026-10-20 at the pin's `[NeZero L]` signature, with a
  `pin:` row in `spec/decl_markers.tsv`). Two private spellings remain —
  `HeckeFricke.lean:274` (`(p) (g) (hg)`) and `HeckeNebentypusFricke.lean:80` (`(γ) (hγ)` under a
  section variable). They are the same conjugation in three spellings; unifying them means
  rewriting `HeckeFricke`'s call sites, which is not worth it for ten lines. Note when folding:
  the pin's `diagGL (t : ℝ) (ht : 0 < t)` is `Defs/HeckeOperator.heckeDiagMatrix` at a real
  parameter — if a second consumer ever needs the real form, generalise that hub rather than
  copy the pin's version again.

The same file also carries **two different `IsRat`s**: public at `Gamma0Integral.lean:1360`
(`∀ n, ∃ r : ℚ, q.coeff n = (r : ℂ)`, the pin's) and private at `:359`
(`∃ p : PowerSeries ℚ, p.map (algebraMap ℚ ℂ) = φ`). They are equivalent but not defeq, and a
consumer that opens the wrong namespace proves against the wrong predicate.

### Two promotion candidates the Gauss-prolongation set left `private`

Both are in `X1/FunctionFieldResidue.lean`'s reach but not in its surface, so the set that needed them
re-derived them `private` ([logs/qexp-regular-prolongation.md](logs/qexp-regular-prolongation.md)):

* `ModularCurve.laurentBaseChange_le` — `laurentBaseChange L (qExpFunctionFieldC ℚ Γ) ≤
  qExpFunctionFieldC L Γ`, the pin's own 17-line lemma (`S_:301–320`), re-derived `private` in
  `X1/QExpRegularProlongation.lean`. Its home is beside `laurentBaseChange_le_adjoin_gensZ`
  (`FunctionFieldResidue.lean:264`), which is only the *`gensZ`* strengthening; the
  `intFormRatiosC`-target inclusion exists nowhere in that closure (`Degree/LaurentGlue.lean:221`
  proves the stronger equality but is not in the closure). Every future consumer of the pin's
  `exists_frac_form` re-derives it until it is promoted.
* The seven Gauss-block helpers the engine dropped and the new module carries `private`:
  `coe_LamSub` (pin:188), `resHom_apply` (:550), `ι_mem_gaussRing` (:556), `resHom_ι` (:559),
  `ker_resHom` (:594), `coe_smul'` (:636), `exists_smul_mem_gaussRing` (:640). Promote into
  `QExpDeuring` in one pass, with the usual price — they are one block, and the wave is the same
  price for one move or seven. Note when promoting: `gaussProlongation` must stay an `abbrev` (a
  plain `def` breaks the sibling assemblies' `change`/`rw` at `implicit` transparency).

### `Defs/TS.lean`'s `TS` is the `ℚ`-model — the pin has two spellings of it

The pin defines `TS` twice, and the two agree by `coeffEmb K jq = jqModC K` but not by binders:

* `S_ModularCurve_functionFieldGeneration.lean:39–101` (the port's source for `Defs/TS.lean`,
  transcribed whole) — `def TS (K) [Field K] [Algebra ℚ K] (e) [NeZero e] (u : Kˣ) :=
  qExpand K e (qTwist u (coeffEmb K jq))`;
* the `p`-torsion blocks of `S_ModularCurve_jqNModC_prime_not_mem_adjoin_of_{charZero,
  forall_aeval_ne}.lean` (pin lines 35–42) and of `S_ModularCurve_StarBank_press.lean` — the same
  name at `[Field K]`, over `jqModC K`.

The port homes the first spelling as `ModularCurve.TS`, so a pin statement that *mentions* `TS` at
`[Field K]` cannot be transcribed at the pin's binders: `Algebra ℚ K` is not synthesizable from
`[Field K]`, and no pin copy of those statements exists over a `ℚ`-algebra. Two declarations are
affected today — `ModularCurve.phiAtSeed_TS_eval` and `phiAtSeed_TS_eval_symm` in
`ModularCurve/Degree/JqCyclotomicConjugates.lean`, both registered as `own:` rows in
`spec/decl_markers.tsv` (so `check_port` reads `21 ok + 2 own` on that module) and both stated one
hypothesis stronger. Every other `TS` fact the column needed is proved around it instead
(`coeff_jqNModC_self`, `coeff_jqNModC_of_lt`, `qTwist_pow_jqModC_injective` go through `qExpand`'s
coefficient API).

**Price and shape of the fix.** Generalise the one home: `def TS (K) [Field K] (e) [NeZero e]
(u : Kˣ) := qExpand K e (qTwist u (jqModC K))` — three `coeffEmb K jq` sites and three
`[Algebra ℚ K]` binders in the module itself — then re-state `TS_coeff_mul` and `TS_coeff_neg` at
the pin's text (`(jqModC K).coeff n` in place of `algebraMap ℚ K (jq.coeff n)`), add the module's
`spec-pin:` lines for its own pin source (`Defs/TS.lean` is in `PORT_FILES` and carries no wire
today), re-run `check_port --force` on it, and delete the two `own:` rows with the two statements
restored at `[Field K]`. The pass must also decide which of the pin's two spellings is the
statement authority and mark the other (`pin:`), because the frozen registry's ten rows were
diffed against the *first* file. **Trigger**: the next set that states a pin `TS` fact at
`[Field K]`, or the sweep that wires `Defs/TS.lean`; the dependent wave is the eight files that
state `TS`-facts over a `ℚ`-algebra (`qTwistEquiv`, `phiAtSeed_TS_eval*`, `qTwist_TS_one_cycle`,
`coeffMap_TS` call sites), priced with `build_ladder.py --edit`.

### The `mapGL` entry lemmas have no library home

`mapGL_apply`, `val_mapGL_eq`, `mapGL_injective` and `det_entries` live with their modular-forms
consumers in `FLTForHuman/ModularForms/Analytic/PeterssonCoset.lean`. The group-theory module
`GroupTheory/ModularGroup/FreeProduct` used to import that module for `det_entries` — a dependency
inversion, broken 2026-10-20 by a private local copy (the pin restates the same five lines) — and a
single library home, `LinearAlgebra/Matrix/SpecialLinearGroupMapGL.lean`, is the proper fix once
the five consumers (`Analytic/NormSqPow`, `HeckePrelude`, `SturmBound`, `Analytic/PeterssonCoset`,
and the private copies in `ModularGroup`/`Gamma1Vanishing`) are updated together. Do not move them
piecemeal: the four are general `SL(2, ℤ)`/`mapGL` facts, but moving them changes every unqualified
reference reached through `open CuspForm.PeterssonCoset`.

### The `JOneES` engine is re-derived in its three siblings

Measured 2026-10-25 with `dedup.py --module '*X1/FunctionField*' --module '*JqIntegralRatios*'`:
239 declarations in 8 modules, **11 clusters / 176 removable lines**, every one of them a copy of
the promoted `JOneES` engine in `X1/FunctionField.lean` (public there) or of a pin spelling that
lives beside it:

| cluster | tier | copies | removable |
|---|---|---|---:|
| `qExpansion_mem_monomialSpan` | name | `X1/FunctionField:281` (88 L, public) vs `X1/FunctionFieldDegree:128` (76 L, public) | 76 |
| `eq_C_of_isAlgebraic` | name | `FunctionField:108` (public) vs `FunctionFieldBaseChange:69` (private) | 33 |
| `valuation_le_one_of_isAlgebraic` | name | `:89` vs `:50` (private) | 19 |
| `transcendental_of_coeff_ne_zero` | name | `:141` (13 L) vs `:102` (21 L, private) | 13 |
| `intSeriesC_neg'` vs `FIdxLevelOne.intSeriesC_neg` | shape | `:742` vs `FunctionFieldDegree:348` | 9 |
| `valuation_algebraMap_le_one` | name | `:82` vs `:43` (private) | 7 |
| `intSeriesC_add'` vs `FIdxLevelOne.intSeriesC_add` | shape | `:737` vs `FunctionFieldDegree:343` | 5 |
| `isIntegralQExp_E4` | name | `JqIntegralRatios:63` vs `FunctionField:647` (`JOneESRat`) | 4 |
| `coeffEmb_intSeriesC` | shape | `JqIntegralRatios:173` vs `QExpDeuring` (`FunctionFieldResidue:107`) | 4 |
| `e4cube` vs `A12` | body | `JqIntegralRatios:67` vs `FunctionField:662` (`JOneESRat`) | 3 |
| `jqModC_mem` vs `jqModC_mem_rat` | shape | `FunctionFieldDegree:524` vs `FunctionFieldResidue:587` | 3 |

**Two cautions on this table.** (i) The `coeffEmb_intSeriesC` row is *not* a deletion candidate:
the two declarations have different statements — `ModularCurve.coeffEmb_intSeriesC` in
`JqIntegralRatios.lean` is the general form, `JOneES.JOneESAlg.JOneESLevelOne.JOneESNorm.JOneESRat.coeffEmb_intSeriesC`
in `X1/FunctionField.lean` is the pin's `S_`:782 `.map` form — and the latter has a qualified
consumer (`X1/QExpansionDiv.lean:461`), so deleting it breaks the build (tried and reverted
2026-10-25). What is shared is the *last component*, which is what makes an unqualified use inside
`namespace ModularCurve` resolve to the general one: qualify such a use, or unfold `intSeriesC`
(`X1/FunctionFieldDegree.lean`). (ii) The `isIntegralQExp_E4` and `e4cube`/`A12` rows are the same
shape of thing — one statement under two pin names in two namespaces — and stay.

**The row worth doing first** is the first one: `X1/FunctionFieldDegree.lean` re-derives the
76-line `monomialSpan` induction that `X1/FunctionField.lean` already carries public (its own
docstring says the promoted `JOneES*` engine is *imported*, not re-transcribed), and it re-declares
the `intSeriesC_add`/`intSeriesC_neg` pair under its own `FIdxLevelOne` names. Deleting those three
and calling the engine's — already imported in that module — removes the `FIdxLevelOne` monomial
block; its `hc`/`hQEi` rewrites then spell the engine's names. The `FunctionFieldBaseChange` rows
are `private` copies, so deleting them is free but every proof there must re-point at the engine.
The last three rows are **not** to be renamed: `JOneES.JOneESRat.*`, `FIdxLevelOne.*` and
`QExpDeuring.*` are each faithful to a different pin `S_` file and each module is diffed against
its own wire, so they are the "one statement, two pin names" case (dedup's cost-0 class).
**Trigger**: the next pass that opens `X1/FunctionFieldDegree` or `X1/FunctionFieldBaseChange`;
price the wave with `build_ladder.py --edit` after the edit.

### `AlgebraicCurve.essFiniteType_of_transcendental_of_finiteDimensional`

Landed at `FLTForHuman/AlgebraicCurve/IsCurveOver/EssFiniteType.lean`. Its consumer test
(`spec/AlgebraicCurveConsumer.lean`, Zone L) is hypothesis-form: the concrete witness
`F = ↥K⟮X⟯` needs the subtype coercion of `RatFunc.X` through `RatFunc.transcendental_X`'s `K⟮X⟯`
notation. The node has no ported consumer — the pin's consumers are the `essFiniteType_*` targets
— so it is a pre-payment, not a link in a chain.

### Patching `class` binder spelling

Four deviations are exempted by dotted name in the checker's `OWN_PROOFS`, all in
`FLTForHuman/Patching/PatchingConstruction.lean`:

- `IsLocalRing.IsAdicTopology` writes `(R)` where the pin
  (`Definitions/Def_Patching_SystemTypes.lean`) writes `(R : Type*)`;
- `Algebra.TopologicallyFG` and `IsPatchingSystem` spell their binders through surrounding
  `variable`s where the pin is explicit;
- `PatchingAlgebra.smulData` has no textual counterpart under that name.

The Patching effort should re-spell the three binders as the pin does and re-home or rename
`smulData`, which removes the exemptions.

### Duplicate `private` norm-formula blocks

Char-free fibre-centre norm formula, two byte-identical `private` copies:
`ord_norm_eq_sum_fiberOver` (29 lines) and `pushforwardNormFormula_of_finiteDimensional` (17
lines), at `AlgebraicCurve/PrincipalDivisors/Transcendence.lean:309`/`:345` and
`WeierstrassCurve/Velu/RestrictAlong.lean:1713`/`:1749`. They cannot be retired by pointing
`Transcendence.lean` at the public home: `Velu/RestrictAlong.lean` already reaches
`Transcendence.lean`, so that would be a cycle. Retiring them means extracting the char-free
formula into a module **below** `Transcendence.lean` and rebuilding that cone once (52-module
cascade, measured); until then both private bodies stay.

`ord_coe_eq_of_span_singleton_eq_pow_maximalIdeal`, statement-identical `private` copies at
`AlgebraicCurve/PrincipalDivisors/Transcendence.lean:138` and
`WeierstrassCurve/Velu/RestrictAlong.lean:1547` (about `v.ord` for a curve's place, unrelated to the
DVR order). Waves are lopsided: `build_ladder.py --edit` prices the `Transcendence` side at
**81 modules / 49,336 lines ≈ 598 s** and the `RestrictAlong` side at 2 modules / 670 lines ≈ 34 s.
Cheap shape: a public home beside `ord` in `AlgebraicCurve/Defs/Place.lean` with both consumers
importing it.

`AlgebraicCurve.Place.isRational_of_deg_eq_one` is public at one FQN in two modules —
`AlgebraicCurve/P1/Dictionary.lean:59` and `WeierstrassCurve/Velu/Discharge.lean:38` — with
byte-identical bodies, so the two modules *are* co-importable (Lean merges identical declarations
silently) but the tree carries two copies. Dedup: keep the lower `P1/` copy, delete or alias the
`Velu/Discharge.lean` one. Same family: `finite_setOf_ord_ne_zero_of_finiteDimensional`
(`P1/EnginePrelude.lean:652` public vs `PrincipalDivisors/Transcendence.lean:387` private).
`Velu/Discharge.lean` is the larger cascade.

### The second-order `XYIdeal` block (`IsogenyEndDatum/DualEndData.lean`)

`DualEndData.lean` carries a generic second-order-at-a-point development:
`derivative_polynomial`, `evalEval_eq_zero_of_mem_span`, `evalEval_derivative_eq_zero_of_mem_span_sq`,
`exists_eq_add_mul_polynomial_of_mem_XYIdeal_sq`, `X_sub_C_dvd_eval_of_mem_span`,
`X_sub_C_sq_dvd_eval_of_mem_span_sq`, `XClass_notMem_XYIdeal_sq`, `ord_placeOfEquation_XClass_self`
and the `ord_ofHeightOneSpectrum_*` family (`:1134`, `:1360`, `:1387`–`:1478`). None is
`IsogenyEndDatum`-specific; the V3 node
`WeierstrassCurve.Affine.exists_algEquiv_restrictAlong_placeOfPoint_eq_add` needs two members of it.

The current cost is `TranslationAlgEquiv.lean`'s import of `DualEndData` (1 m 21 s fixed per
`lake env lean` check, against 23.5 s for the `Engine`-only cone). Trigger for the refactor: when a
third cone needs the block, extract it to a module under `Place/` below `DualEndData` and drop that
import. Price: `build_ladder.py --edit DualEndData.lean` (5 modules / ≈119 s) plus the new home's
dependents.

### The `General`/`NoAC` engine split (`KernelBaseChange.lean`)

`KernelBaseChange.lean:133–420` is landed `General`-only — its section carries `[IsAlgClosed F]
[IsAlgClosed F']` and four `GenusOnePlaceGate`/`IsCentred`/`AbelTheorem` blocks — so it cannot be
instantiated at a subfield. The two-curve descent needs it at `F = K₀`, and therefore transcribes
the pin's `NoAC` engine `private` (≈320 lines). D-1 resolved the same split in the function-field
prelude by making the `NoAC` name the primitive and each `General` name a one-line invocation.

Refactor: restate the engine's section gate-free (`kw_surge_hgf4_bcTensorIota`,
`…bcTensorFracIota`, `…bcTensorFracIotaAlg`, `…bcIota₁`, `…bcTensorFracIotaSeam`,
`…bcIota₁_{finiteAlong,isIntegral,finrankAlong,compat}`), keep the `General` names as one-line
invocations of the gate-free ones, delete the private copies and re-point their file at the
imports. The two D-5 headline statements do not move. `KernelBaseChange.lean` is a leaf, so the
cascade should be small; price with `build_ladder.py --edit`. Do not reopen
`Isogeny/TwoCurveDescent.lean` mid-set.

Related measurement: `gateDescent_of_descent` carries the pin's
`set_option maxHeartbeats 48000000` / `synthInstance.maxHeartbeats 8000000` and ≈120 lines of
`⁄`-spelling instance/`Eq.trans` scaffolding (`S_:2882–2885`); re-measure it if the engine promotion
happens.

### Deprecated-name sweep in frozen modules

The milestone build prints deprecation warnings from frozen port modules:
`WeierstrassCurve/Velu/OrderTwo.lean:224` (`dif_neg` → `dite_eq_right`) and `:452`
(`linter.style.haveILetI` on the pinned `haveI` in `veluQuotient2_j`'s statement), plus `if_neg`/
`if_true`/`TensorProduct.induction_on`/`TensorProduction.inductionOn` in
`WeierstrassCurve/IsogenyEndDatum/DualEndData.lean` and `Isogeny/TwoCurveDescent.lean`. Lake replays
their cached logs, so they do not recompute. New modules of every set are 0-warning; the debt is in
the older ones only. Sweep a maintenance round, one file at a time, priced with
`build_ladder.py --edit`, never mid-set.

### Narrowed linter suppressions are house style

The subject-A modules carry 15 `set_option linter.* false in` suppressions (13
`unusedSectionVars`, 1 `style.haveILetI`, 1 `unusedVariables`), each on a single declaration. They
are forced: Lean auto-includes `[NeZero N]` in a signature when the *value* uses it but the *type*
does not, the linter then reports it unused, and `omit [NeZero N] in` is refused
(`cannot omit referenced section variable`). The pin sets `linter.unusedSectionVars false` /
`linter.unusedVariables false` in 7 of these 8 `S_` files
(`S_ModularCurve_LevelN_isDomain_ring.lean` excepted), and ~190 other port modules set them too. A
work order's "no `set_option linter.*` suppression" line means *no file-wide suppression and no
suppression of a real warning*; each narrowed use is recorded in the set's report.

### Tier-3 theories not in `PORT_FILES`

The completed Dedekind zeta package (`NumberField.exists_completedDedekindZeta_package`, 7,555 pin
lines / 388 public declarations, one consumed headline) is ported as a natural-named theory in
`FLTForHuman/NumberTheory/CompletedDedekindZeta/` plus a thin listed façade carrying the headline.
Its ten pin consumers and the two sibling silos that re-declare the same obligation vocabulary stay
unported by design. Order:
[topics/numberTheory/WORKORDER-Z1-completed-dedekind-zeta.md](topics/numberTheory/WORKORDER-Z1-completed-dedekind-zeta.md).

The cell-dissection / radial-region cluster
([topics/algebraicCurve/TOPIC-cell-dissection.md](topics/algebraicCurve/TOPIC-cell-dissection.md))
is ported the same way. Its pin `S_` files declare the development's lemmas public
(537 across the nine `RadialRegion` nodes, more in the `CellDissection` half); per
playbook §0.5/§4.1 they stay public and stay unwired, in per-node tier-3 engines
`AlgebraicCurve/RadialRegion/Engine/<Node>.lean` (registered with `-- pin:`
provenance), with a thin listed façade `AlgebraicCurve/RadialRegion/<Node>.lean` per
node carrying the wrapper headline. First order:
[topics/algebraicCurve/WORKORDER-R1-radial-rectangle.md](topics/algebraicCurve/WORKORDER-R1-radial-rectangle.md).

### SET-AF109: the promotions it took, and the one still open

SET-AF109A needed fourteen rows of the pin family's shared prelude that SET-AF108F had landed `private`
in `EisensteinGeneral/PieceWeylIntegrability.lean`. They are **promoted** (public at the pin's names;
`check_port` on that module reads 15 ok / 0 mismatch), so the shared engine is importable and the wave
carries no cross-module copy: `ch_norm_realWeightIntegrand`, `ch_continuous_realWeightIntegrand`,
`integrable_realWeightIntegrand`, `ch_majorant_integrable`, `integrable_complexWeightIntegrand`,
`integrable_mixedSpace_prod` (`EisensteinGeneral.WeylGlue`) and `pc_norm_mul_cpow_lt_one`,
`pc_excess_bounds`, `pc_isCompact_integers`, `pc_integrable_realWeight`,
`pc_integrable_complexWeight`, `pc_integrable_comp_smul`, `pc_integrable_arch`,
`pc_integrable_affine` (`EisensteinGeneral.Piece`). Delete this paragraph's list when a later set finds it
stale — the fact to keep is that the module's surface is now **15 public**, not 1.

The same set landed the def-layer module **`TateCurve/Tails.lean`** (`Definitions/Def_TateCurve_Tails.lean`,
90 pin lines, 13 checked declarations: `xDivTerm`, `yDivTerm`, `xCoeff`, `yCoeff`, `growthBound` and their
ten bounds). The pin's torsion-parametrisation dossier below therefore no longer needs that step; the two
`q`-expansion rows it calls "the first step" are SET-AF109F's.

Still open, and not this set's business:

* **`EisensteinGeneral.Arch.majorant_integrable`** (`EisensteinGeneral/ArchKType.lean:729`) is `private`
  while the pin states it publicly. SET-AF108F transcribed the pin's *other* copy of the same bound as
  `ch_majorant_integrable` in `PieceWeylIntegrability.lean`, and SET-AF109A has now made that one
  **public** (it is one of the fourteen promotions). So the item is no longer "promote", it is a `dedup`
  decision: the two declarations are the same bound under two pin names, and the pin carries both, so the
  port may keep both — but `ArchKType.majorant_integrable` should be promoted (mechanical: `private` →
  public, `check_port` reads it `ok`, statement pin-hash-identical) the next time that module is touched
  for another reason, and the pair recorded as the pin's own duplication rather than a port one.
* the nine `W7XL2`/`TorsionDescentDeriv` promotions and the
  `CoeffMap.linearIndependent_coeffMap_comp_of_linearIndependent` instance fix, both unchanged from
  SET-AF108's register.

### Two `Divisor`/`Place` rows SET-AF109D deferred, and one weaker namesake it did not touch

* **`mem_compositeRing_iff`** (`S_AlgebraicCurve_Divisor_isPrincipal_…:329`, 3 lines, body `Iff.rfl`) is the
  one declaration of that pin's 29 that is **not** ported. It unfolds `compositeRing`, which is
  `AlgebraicCurve.Pic0.BaseChange.compositeRing` (`AlgebraicCurve/Pic0/BaseChange.lean`), so its home is that
  module — but the module's wire is the *other* pin file, and adding this one as a second `spec-pin:` source
  would re-attribute its 15-row helper block in `check_port`. Nothing consumes the row. Cost when someone
  takes it: one `spec-pin:` line, a 3-line declaration, one rebuild, and a `check_port` re-read (expect all
  rows to stay `ok`, they are hash-identical to the same helper block).
* **`AlgebraicCurve.mem_range_of_forall_ord_nonneg` now exists twice with different statements**:
  `Genus/ConstantFieldExtensionDivisor.lean:163` (the weaker `Pole` form: `[IsAlgClosed K] [IsCurveOver K F]`,
  a transcendental `j` with `FiniteDimensional (adjoin K {j}) F`) and
  `AlgebraicCurve.SpecializationPrincipleAux.mem_range_of_forall_ord_nonneg` in
  `Genus/PlaceReductionRiemannRoch.lean` (the pin's stronger `(v₀ : Place K F)` form, added by SET-AF109D).
  The two are not interchangeable — the strong one proves the weak one — and **no gate sees the pair**
  (different full names, different modules, both `ok` against their own wires). A later refactor should make
  the strong row the home and the weak one its corollary, which is a one-line proof in the weak module and
  needs the import direction checked first (the weak module is *above* the strong one today, which is the
  cycle SET-AF109D reported).

### `sub_mem_integralFiniteAdeles` is spelled two ways in the pin (SET-AF111D)

`S_NumberField_AdelicFourier_measure_setOf_forall_addChar_finitePart_mul_eq_one.lean:33` states the row
**bare** (`y ∈ integralFiniteAdeles (𝓞 F) F`, binders `{y z}`), while the source that
`NumberTheory/AdelicFourier/Space.lean` wires states it **qualified** (`AdelicBox.integralFiniteAdeles …`,
binders `{a b}`). The port's copy at `Space.lean:442` spells the qualified form, so
`tools/deps/port_omissions.py`'s ALPHA tier reports the row MISSING on the `TraceDual` wire (6/7) although it
is declared, imported and used. **Do not "fix" this by de-qualifying** — measured: that turns
`check_port` on `Space.lean` red (`MISMATCH`, direct name), because that module's own wire carries the
qualified text. The only real cure is an alias (a second statement text) or a change to the omission tool's
matching; both are quiet-tree work. FR-0336 records it.

### `Measure.exists_eq_prod_of_forall_map_add_left` — a mathlib-supplement row the port lacks, and two weaker namesakes

The D–S column's `adelicAddHaar` product decomposition consumes the pin's own supplement
`MeasureTheory.Measure.exists_eq_prod_of_forall_map_add_left`
(`S_MeasureTheory_Measure_exists_eq_prod_of_forall_map_add_left.lean`, **149 lines / 7 declarations**): a
measure on `α × β` is a product iff every section of the **σ-finite exhaustion** has finite measure
(`∃ B, ⋃ n, B n = univ ∧ ∀ n K, ρ (K ×ˢ B n) < ⊤`). The port has two declarations of that last name and
**neither is the statement**: `AutomorphicForm.LocalIntertwining.FiniteAdeleAssembly.…` and
`EisensteinGeneral.FiniteAdelicFactorization.…` both ask the *finite* second marginal
(`∀ K, ρ (K ×ˢ univ) < ⊤`), which is strictly weaker and useless for `adelicAddHaar` (its second marginal is
the finite-adele measure, σ-finite but not finite). SET-AF111A transcribed the pin's proof `private` into
`AutomorphicForm/Adelic/PolyDecay.lean` (7 declarations) rather than add a supplement module mid-order.

The work, when someone takes it: one mathlib-supplement module (its home is with the other supplements, see
`topics/TOPIC-mathlib-supplements.md`), the pin's seven declarations public, its own `spec-pin:` wire, and
then (a) `PolyDecay.lean`'s seven private helpers deleted in favour of the import, and (b) the two weaker
namesakes either re-stated as the stronger lemma (if their proofs support it) or renamed so the readiness
test stops crediting them. The pair is a **FR-0047 shadow** and FR-0338 records the process lesson: run
`premcheck.py` at scoping.

## Cleanup families

### Two pin-chapter namespaces still in use

Two modules declare under the pin's transcription-device namespaces, which name a chapter rather
than a theory:

| namespace | declared in | reference sites | consumer modules |
|---|---|---|---|
| `M4aS4` | `AdelicHaar/{AdelicModulus,PlaceMeasure}.lean` | 6 | `AutomorphicForm/Adelic/WeylIntegrable/{Assembly,LatticeEstimates,UniformBound}.lean` + the two declarers |
| `M4aLocalCFT` | `NumberField/TateGlobal/FujisakiCompact.lean` | 59 | most of the T1 `TateGlobal/*` cluster |

**Resolved 2026-11-02 (the `FltWs24` sweep, triggered by SET-AF12).** `FltWs24` →
`NumberField.AdelicHaar` in `NumberTheory/AdelicHaar/ProductFormula.lean`, with the two sub-chapter
namespaces `AdelicModulusOne` and `AdelicModulusOneChar` folded into it and the duplicate
`variable`/`local notation` pair that the merge exposed deleted. The module was **wired** on the way
(its four `S_` files as the header's `spec-pin:` lines, grandfathered `-- pin:` markers stripped,
**9 ok / 0 mismatch / 0 missing**), and its tier-1 façade `NumberTheory/AdelicModulus.lean` was handed
over to the checker (six `Theorems/` wrappers as the wire, markers stripped, **6 ok / 0 / 0**, its
`PORT_FILES` row retired — its `SOURCES` rows stay). The two `haveI` walls in the façade and the nine
in the engine were rewritten as `have` (Lean 4 registers a local instance for `have`/`let`, so no
suppression is needed anywhere) and the engine's file-wide `linter.style.haveILetI false` is gone.
The two modules are `dedup --within` 0 clusters and `move_dead` 0/0. Remaining: `M4aS4` (the
`AdelicModulus` half is 4 declarations, the `PlaceMeasure` half 29) and `M4aLocalCFT`.

Merging one into an existing theory namespace (`NumberField.AdelicHaar`, `NumberField.TateGlobal`)
is the case playbook §3.2 warns about — two chapters can hold the same declaration name with
different statements — so each rename needs a collision check before the wave, and the
`M4aLocalCFT` one is a 59-site job over a frozen cluster. Do them as their own wave when the owning
cluster is next active, keeping every last name so the checker's dotted fallback still matches.

### Tool hazards


- **`frontier.py` credits a `spec-pin:` header before the module is green.** The `sources`
  tier now reads the `spec-pin:` lines of the port tree, so a node counts as ported as soon
  as the header exists — including while the module is still half-written and does not
  compile (the `names` tier behaves the same way: a partial file already declares some
  names). Harmless for the final reading, misleading mid-wave: do not trust the frontier
  between dispatch and review, and use `check_port` as the gate.
- `spec/unwired_register.py --json` rewrites `lean/spec/UNWIRED-PUBLIC.md` unconditionally, even
  with `--json` — a read-only-looking invocation still writes the register (it is git-ignored
  now, so only the working tree is touched). Use `--check` unless the register is meant to be
  regenerated.
- Re-running `port_advise` on a pin file **after** its engine has landed reports the engine's own
  declarations as substitutions (the tool scans the whole port tree, so every transcribed
  declaration matches itself). Use the advise file generated before the module was written, or
  exclude the new module.
- The checker's `DECL_RE` admits only `private`/`noncomputable`, so a `scoped instance` is
  invisible to `raw_declarations`: `unwired_register.py` skips it (the P1 prelude registers 121 of
  its 124 declarations — `A` 68/70, `B` 53/54), and the statement checker would not diff it if its
  module were wired. The three are present, public and pinned. Teaching the tracked checker to see
  `scoped` changes the global checked surface and needs its own pass with `--selftest`; record in
  `logs/ac-port.md` §13.
- **`inductive` is invisible to the statement parser.** `DECL_RE` admits
  `def|theorem|lemma|abbrev|structure|class|instance` only, so a pin `inductive` is in neither the
  corpus nor a port module's parse: `CohCarrier.Gen` (`ModularForms/CohCarrier/Inst.lean`) is
  checked by nothing, although it is the *type* of two rows' `genOpH`/`opFamily`. Same fixing rule
  as the `scoped instance` above (a checker pass with `--selftest`, not a rider); read such a
  declaration by eye against the pin. FR-0057.
- **A `haveI`/`letI` binding in a statement's *type* truncates the diff.** `top_level_cut` looks for
  the first top-level `:=` to find where the proof starts, and an instance binding's value is such a
  `:=`: `CuspForm.coe_heckeTLinH_apply`/`coe_heckeTLinH_eq` (`ModularForms/Defs/GammaH.lean`) are
  therefore only diffed on their binder prefix. Read them by eye; a fix is the same kind of checker
  pass. FR-0056.
- The checker's `strip_comments` removes only block comments (`/- … -/`), not `--` line
  comments, while `top_level_cut` finds no `:=` in an equation-style `def` — so a `-- pin:`
  line above the *next* declaration is absorbed into an equation-style def's statement. Harmless
  today (only unlisted tier-3 engines carry per-declaration `-- pin:` comments, and the register
  does not compare statements), but a wired module with that pairing would report a spurious
  mismatch. Fixing it means stripping `--` comments in the tracked checker and re-running its
  selftest; deliberately not a rider on a set (see `logs/ac-port.md` §13).
- **Measured 2026-11-07 (SET-AF20 order C): the same `--` asymmetry mis-attributes *namespaces*.**
  `lean_parser.strip_line_comments` deletes `--` comments from the text, but the declaration offsets
  it then compares are computed on the *un-stripped* text, so every `--` comment (and every `-- pin:`
  / `-- own:` marker) shifts the `namespace`/`end` scan leftwards relative to the declarations. In a
  module with two helper namespaces of 20+ declarations each, declarations after the first several
  markers were reported under the *wrong* enclosing namespace (`…CentreUnipotent.isHaarMeasure` as
  `…TorusUnipotent.isHaarMeasure`, the last two as a bare `isHaarMeasure`). Matching survives — the
  checker keys on last name and statement hash, and `0 mismatch` was unaffected — but a `-- own:`
  marker can attach to the wrong declaration, and 7 of 8 did. **Rule: do not put `-- own:`/`-- pin:`
  markers in a multi-namespace module; write the row in `spec/decl_markers.tsv` instead** (which is
  where the markers are going anyway). Also note that `decl_markers.py` reads only a single-line
  marker placed *immediately* above the declaration (the walk stops at the first non-attribute line).

### Co-import constraint: the gate producer and `Engine`

`WeierstrassCurve/GenusOnePlaceGateCentred.lean` (the producer
`exists_genusOnePlaceGate_isCentred_and_abelTheorem`) cannot be co-imported with
`WeierstrassCurve/IsogenyEndDatum/Engine.lean` — both reach a declaration of
`WeierstrassCurve.Affine.instInfinitePlace`, and no environment holds the two. A consumer that
*produces* the gate instances and one that uses `Engine` must therefore stay in separate `spec/`
files until one instance is reconciled; the capstone
`ModularCurve/ModularPolynomialEvalJ.lean` holds both because it reaches the producer without
importing `Engine`. Rule for the column:
[topics/velu/WORKORDER-P2-basechange.md](topics/velu/WORKORDER-P2-basechange.md) §3.1.

### The nine engines SET-AF96 promoted out of the weight-one preludes

The factorization row's pin (`S_DihedralWeightOne_factorization_le_of_mem_span_weightOneLift_of_mem_fixedSubmodule_padicK1.lean`,
921 lines) is a self-contained development, but sixteen of its 48 declarations were already in the
port, and nine of them were `private` where the pin also declares the same engine **public** in other
`S_` files:

| declaration | now public in |
|---|---|
| `coe_finComponent`, `glEq_of_forall_finComponent_eq`, `commute_of_finComponent_eq_one`, `mapMatrix_injective`, `exists_glMap_eq` | `LanglandsTunnell/WeightOneLiftQCoeffConverse.lean` |
| `fn`, `fn_add`, `fn_csmul`, `fn_zero` | `LanglandsTunnell/WeightOneLiftNebentypusExists.lean` |

They are public at the pin's names, the two modules re-read `17 ok` and `6 ok` on the checker, and
`LanglandsTunnell/WeightOneLiftFactorizationBound.lean` imports them instead of re-proving ≈194 lines.
A future set that wants the pin's *own* spelling of that block should read these two modules first —
the pin's `DescentSupportA`/`DescentEngine` namespaces are flattened away in the port, so the pin's
`DescentSupportA.coe_finComponent` is `coe_finComponent` here.

The same reading applies to the fifteen engines of
`S_LocalNewvector_AdelicSpan_exists_mem_span_fixed_padicK1_…`: the pin marks them `private`, the port
holds them public in `NumberTheory/LocalNewvector/AdelicSpanConductor.lean` (each statement reads `ok`
against the pin's copy, and the pin publishes the same family in other `S_` files). Nothing is
deferred there; the note is for a reader looking for the pin's `Ws50Y`/`P63DockRows` namespaces, which
are flattened away.

### The Iwasawa shell index's shared helper is public (SET-AF96G)

`AutomorphicForm/Adelic/IwasawaShellInvariance.lean` carries
`AutomorphicForm.globalPoints_scalar_eq_centralScalar` — `globalPoints` of a scalar matrix is the
central scalar — as a **public** declaration at the pin's name. The pin declares it publicly (`:17`)
and the two rows of the module consume it; a work order that calls it "private" is wrong and would
make `check_port` skip it (FR-0242). It is also the natural import for anything that has to move
between `globalPoints` and `centralScalar` without reproving the scalar-matrix identity.

### The Haar quotient's density: four copies of one engine (SET-AF97G)

`MeasureTheory/HaarQuotientDensity.lean` (SET-AF97) carries the pin's twelve declarations for
`HaarQuotient.lintegral_density_mul_eq_one`. That mathematics is **already in the port**: the
`private orb_density` of `MeasureTheory/HaarQuotient.lean:334–346` **is** this row, since the port's
`orb H μH φ` (`:78–81`) is the pin's `orbit` generalised and the density is its `φ := weight` case.
Mapping: `orbit` = `orb`, `orbit_mul` = `orb_mul_left`, `orbit_ne_zero` = `orb_weight_ne_zero`,
`orbit_ne_top` = `orb_weight_lt_top` (proved on a different, absolute-bound route), `lintegral_density`
= `orb_density`; `weight_eq`/`measurable_weight`/`coef` exist under the same names; only the pin's
`weight_pos` has no counterpart.

So the density block now exists in three places (`HaarQuotient.lean`, `HaarQuotientFubini.lean`,
`HaarQuotientFubiniDead.lean`, the last in `Reserve/`) plus this pin-named copy, and `dedup --cross`
over the four reads 33 clusters / 405 removable lines. The dedup is a manager decision, not a set's:
either promote `orb`/`orb_density`/`orb_weight_*` in `HaarQuotient.lean` and let this module's headline
become `exact orb_density …` (retiring eight engines), or hoist the pin-named engine into one module
and have all four import it. `scaffold_audit` now skips `private` declarations in an import closure
(FR-0258), so the private copy no longer counts as "satisfied" anywhere.

### The two `IsCuspidalFn` rows are landed twice (SET-AF97E's finding)

`AutomorphicForm/Adelic/ProductionPinsTail.lean` already declares `AutomorphicForm.IsCuspidalFn.add`
and `.smul` from `S_AutomorphicForm_IsCuspidalFn_add.lean` / `…_smul.lean` (its wire lines 4–5 of its
five), and SET-AF97's `AutomorphicForm/Adelic/CuspidalSpace.lean` declares them again from the same
two pins. **The two modules must not be imported together** — identical full names — and
`check_port` cannot see it (each module is green on its own wire) nor `dedup --within` (within-module
only).

The intended resolution, when the module is next touched: keep `CuspidalSpace.lean` as the owner (its
whole 78-line surface *is* those two rows, and by subject they belong with the cuspidal space, not in
a 286-line "production-pins tail" that bundles five unrelated facts), delete the
`namespace IsCuspidalFn` block and the two pin wires from `ProductionPinsTail.lean`, and repoint
`spec/AutomorphicFormSetAF92EConsumer.lean`'s import at `CuspidalSpace.lean`. It is deferred because
three AF modules import `ProductionPinsTail` (`WeightOneLiftAdelic`, `…HeckeEigen`,
`…CentralScalar`) and rebuilding that chain while a set is in flight costs more than the duplication
does.

### `SPart.continuous_diagOne` is public in one module and byte-identically `private` in another (SET-AF97B)

`AutomorphicForm/Adelic/ShellMeasureIntegral.lean` declares `AutomorphicForm.SPart.continuous_diagOne`
publicly (the pin has it public, and its wire needs it), while
`AutomorphicForm/Adelic/BorelHaarDisintegration.lean:79` already holds the same lemma byte-identically
as a `private` declaration. `port_advise` flags it as "only as a port-private declaration: promote or
move to a home". The clean fix is a public home in `AutomorphicForm/Adelic/Basic.lean` (or a shared
`SPart` module) imported by both — a manager decision, not a set's, and it was not taken mid-wave.
Until then the two copies must not drift: `check_port`'s statement hash guards the public one only.

Note also that after FR-0258's fix, `scaffold_audit` no longer credits a `private` copy in an import
closure, so the private copy cannot mask a missing row.

### Two rows the shelf would not credit — resolved by FR-0264

`AutomorphicForm.IsCuspidalFn.add` and `.smul` read `needed` on every DSH read from SET-AF95 through
SET-AF97 although the port has held both since AF95 (`Adelic/ProductionPinsTail.lean`, now
`Adelic/CuspidalSpace.lean`), with the pin wired and `check_port` reading each `ok`. The cause was the
front-end, not the port: the name scan drops a last name shorter than six characters with no
underscore or capital (`add`, `smul`), and the sources reading only mapped `Thm_` sources, so an
`S_`-only wire contributed nothing. `frontier.py` now credits the nodes of the pin
sources a tracked module's header wires — file level, never statements (FR-0264/FR-0265). With the
fix, `needed [F terminal]` is **417 / 206,821** and the two rows are off the shelf. The five
over-broad wires the same rule admits are listed in FR-0265 and printed by `--selfcheck`.

### The level-`N` alias `jAnalytic` is public; privatise it when the `LevelN` files are next touched

`ModularCurve/LevelN/FunctionField.lean` defines the pin's `jAnalytic` as a delegation to
`ModularForm.j`, so the tree holds one public definition of the invariant (`Defs/JInvariant.lean`)
plus that one public alias. Every library use of the alias is inside `ModularCurve/LevelN/` — 78
sites across the eight files — so it is not a cross-module dependency in the sense that matters
(no module outside the subject names it; the only outside mention is
`spec/ModularCurveReady2Consumer.lean:171,173`, a consumer test of the pin's row).

Privatising it is a mechanical rewrite to `ModularForm.j` at those 78 sites, and it was deferred
rather than done: several of them are in **public, pin-wired statements** (`isDomain_ring`,
`exists_place_ord_sub_pos_forall_smul_eq`, `jAnalytic_smul`, `jAnalytic_transcendental`, the
`jSub`/`coe_jSub` block, `jAnalytic_ρ`/`jAnalytic_I`), so the port's statement text moves off the
pin's `jAnalytic` spelling, and `check_port` skips `private` port declarations — the pin's
`Definitions/Def_ModularCurve_LevelNFunctionField.lean` row would no longer be readable. Checker
questions are settled last (`topics/refactor.md`), so do this only together with that decision.

Already done, for contrast: `WLight.j` (`ModularForms/WeightOne/LevelField.lean:78`) is `private`
now, and its only external users (`ModularForms/WeightOne/LevelN.lean:120,129`) spell
`ModularForm.j`; `LevelN.lean` and `LevelField.lean` build. That edit leaves the dependents of
`LevelN.lean` stale (hash cascade only — no statement changed), which the next tree build pays.

### The archimedean Whittaker pins' compressed names (`eC`, `W`, `Fstr`, …) are kept for the checker

`AutomorphicForm/Adelic/WhittakerSystem.lean` transcribes the three `S_` pins of SET-AF98 order A,
whose public surface carries the pin's compressed definitions `eC`, `iotaW`, `bprime`, `g0`, `W`,
`Fstr`, `DFstr`, `DDstr`, `fstr`. They were **not** rectified: they occur inside the pins' public
*statements* (`W D (x p) 1 (…) = lam * …` is the shape of two headlines), the statement check is
textual, and a rename therefore turns every statement that mentions the token into a `MISMATCH` —
one `own:` row per affected declaration in `spec/decl_markers.tsv` is the price. The pipeline label
on the namespace *is* dropped (`E40DCFN` → `DCFN`). The precedent in the same column is `kIw`
(`ArchWhittaker.lean`), kept for the same reason.

Rectifying them is a refactor, and it is cheap to do *together with* a statement-wide touch of that
module: the `spec/decl_markers.tsv` `own:` rows are keyed by `(module, full declaration name)`, so
they must move with the rename or `--strict-markers` fails.

### The Petersson-unfolding engine exists twice: root (SET-AF99 A) and `AutomorphicForm.BorelUnfolding` (SET-AF98 D)

`AutomorphicForm/Adelic/PeterssonUnfolding.lean` (SET-AF99 A) and
`AutomorphicForm/Adelic/BorelFundamentalDomain.lean` (SET-AF98 D) transcribe pins that copy the same
`RS11C9` prelude. AF98 D put its copies under the sub-namespace `AutomorphicForm.BorelUnfolding` to
avoid FR-0259 collisions; AF99 A needed them at the **root** because the pin's helper *statements* name
`slab` bare (`unipotentGL2_mul_mem_slab_iff`, `preimage_slab`, `indicator_comp_globalPoints_mul`), and
a sub-namespaced copy does not satisfy that spelling — the scaffold's statement did not even elaborate
until root copies existed (`slab` silently resolved to `NumberField.TateGlobal.slab`, a different
object; see SET-AF99 §8).

Measured now: `dedup.py --cross --modules PeterssonUnfolding BorelFundamentalDomain` reports **one**
cluster, `ofReal_sq_norm` (3 lines); the other six helpers differ enough in shape to escape it (they
are the same mathematics at two namespaces). No consumer can fail on this (different full names), and
the duplication is the price of the root spelling.

The dedup, when a round takes it: point the root copies' bodies at the `BorelUnfolding` ones (or
retire the sub-namespace and re-nest its 26 rows), one module at a time, and re-run the credit probe —
the risk is that a root statement's `slab` stops elaborating if the root copy is removed without
replacing its spelling.

### The AF-subject half of the ready shelf is empty after SET-AF100 — the next AF set is a leaves set

SET-AF100's landing consumed the last fifteen AF-subject rows of the ready shelf. The rows that
remain in `frontier.py --ds --ready --include-leaves` are the other columns' (`ModularCurve`,
`ModularForm`, `WeierstrassCurve`, `GaloisRep`, `AlgebraicCurve`), so the next AF column set cannot
be cut from the ready block at all: it has to be a **leaves** set (`--include-leaves`' second block,
44 rows / 18,163 silo), and the block splits into three priced stories:

* `NumberField.mixedEmbedding.*` (392 silo, four rows: `trace_mixedEmbedding`,
  `summable_norm_schwartzMap_ringOfIntegers_translate`, `exists_forall_norm_embedding_sub_le`,
  `exists_forall_tsum_fractionalIdeal_weight_le_rpow_neg`) — ~~**blocked on a definition layer**~~ **NO
  GATE — SET-AF107 order F, 2026-11-27.** The "blocked on a definition layer" reading this entry carried
  for four sets was wrong (FR-0317): `NumberField.mixedEmbedding` is **mathlib's** namespace
  (`Mathlib/NumberTheory/NumberField/CanonicalEmbedding/Basic.lean`), the pin's `S_` files import no
  `Definitions/` module at all, and all four rows' wrappers elaborate first-try against the port's
  mathlib. The empty `rg MixedEmbedding lean/` meant "no port module of that name", not "no definitions".
  The same correction applies to the `Units`/`InfinitePlace`/`MeasureTheory.Lp` leaves of the paragraph
  below; **the rows that really are gated** are the ones whose `S_` file imports a `Def_` module the port
  lacks — `M4aTorus.completedRayL_fe`, the ray-class L-series pair (both on
  `Def_NumberField_{CompletedRayL,RayCharacterData}`), `ncard_primesOver_…`
  (`Def_LanglandsTunnell_NormClass`) and the two Tate-curve points-law leaves
  (`Def_TateCurve_TorsionParametrization`). Read the `S_` file, not the namespace (FR-0298).
* `TateCurve.*` (1,038 silo, ten rows) and the sixteen `WeierstrassCurve` leaves (≈3,000 silo) —
  their own subject (the Tate curve / the modular-curve arithmetic), not the AF unfolding;
* `NumberField`'s three small leaves (`summable_heightOneSpectrum_absNorm_rpow_neg_of_one_lt` 69 with
  project fan-in 41, `…sign_norm_eq_prod_sign_embedding_of_isReal` 94, `Units.exists_forall_abs_sub_mult_mul_log_le`
  98) — cheap, high fan-in, and the natural first leaves order.

### The `Γ₁` integral `q`-expansion basis chain — cut from SET-AF107H at its missing premise

`ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` (36 silo) was cut mid-order when the order
found its first premise unported: `ModularForm.exists_basis_gamma1_qCoeff_mem_range_ratCast`
(**261 pin `S_` lines**), whose own premises are two further unported nodes
(`ModularForm.exists_basis_gamma1_qCoeff_mem_adjoin_exp`,
`ModularForm.exists_gamma1_qCoeff_eq_algEquiv_apply`). The port has no `ModularForm`↔`CuspForm`
decomposition at `Γ₁` (`eisensteinSubmodule`, `cuspPart`, the `ModularForm ⊔ CuspForm` sup are all
absent), so there is no shortcut: this is a three-node chain and the natural first order of the next AF
set of this column.

The row read as **ready** because the port's only same-last-name declaration is
`CuspForm.exists_basis_gamma1_qCoeff_mem_range_ratCast` (`ModularForms/WeightOne/Gamma1IntegralBasis.lean`,
declared inside the pin-label namespace `WLightS11.S_CuspForm_…`) — a **different statement on a different
type**, credited by the name tier. That is FR-0047's class (a last-name shadow), and it is worth an
`--unport ModularForm.exists_basis_gamma1_qCoeff_mem_range_ratCast` on the next shelf read so the consumer
does not read as ready again (FR-0317's lesson: the shadow is invisible to the gate that matters).

The scaffold module `ModularCurve/WeightOneIntegral.lean` was deleted with the row (SET-AF101's precedent:
deleting is more honest than leaving a `sorry`-bodied headline).

### `CoeffMap`'s `linearIndependent_coeffMap_comp_of_linearIndependent` is `ok` and unappliable — an instance-fixed public signature

`ModularCurve.linearIndependent_coeffMap_comp_of_linearIndependent`
(`ModularCurve/X1/CoeffMap.lean:270`) is a public, checker-green row that **no consumer can apply**: its
stored signature elaborates `Module κ (LaurentSeries κ)` to `Algebra.toModule`, while an ordinary
`LinearIndependent κ f` in a consumer elaborates it to `HahnSeries.instModule`, and the two do not unify
(reproduced in a two-line probe against `CoeffMap.lean` alone, FR-0324). Its companion
`QExpAutBaseChange.coeff_smul'` (`:89`) is instance-fixed the same way and does not fire at v4.34's
`HahnSeries` instances.

SET-AF108D paid for it with a one-declaration `private` restatement
(`RegularDifferentialsCuspForm.lean`'s `linearIndependent_coeffMap_comp`, the engine diff's single
unaccounted row), which can be deleted once the fix lands.

**The fix must keep the checker green**, and that constrains it: `check_port` hashes the pin's statement
*text*, so respelling the existing row would read `MISMATCH`. The shape that works is a **second**,
instance-polymorphic lemma (stated with `HahnSeries.coeff_smul` so both elaborations meet), with the pin's row
kept as its corollary — then the consumer imports the polymorphic one and the pin's row keeps its `ok`.

### Two hub promotions SET-AF108's transcriptions point at (2026-11-27)

Both are the FR-0266/§4 shape: a row's engine is **public in the pin and `private` in the port**, so the
consumer transcribes it. Neither blocks anything; each is a deletion waiting for a quiet tree.

**(a) `EisensteinGeneral.Arch.majorant_integrable`** (`EisensteinGeneral/ArchKType.lean:729`) is
`private`, so order AF108F transcribed the pin's 18-line row into
`EisensteinGeneral/PieceWeylIntegrability.lean` (statement hash-identical, kept `private`). Its sibling
`norm_pow_le` is `private` in the same module but **has a public copy** at
`AutomorphicForm.LocalIntertwining.ComplexAtomLimit.norm_pow_le`, so this is the only one of the pair with
no public route. Promote it at the pin's statement, point the copy at it, and the 18 lines go.

**(b) nine `private` constant-field-extension rows** in `AlgebraicCurve/Genus/ConstantFieldExtension.lean`:
`W7XL2.{liftPlace, liftPlace_spec, liftPlace_comap, ord_liftPlace, eq_liftPlace, liftPlace_injective,
ord_algebraMap_eq_zero_of_forall_ne}` and `TorsionDescentDeriv.{constantsAreBase_of_isAlgClosed,
exists_riemann_inequality}`. Order AF108A transcribed all nine (public, at the pin's names) into
`Genus/ConstantFieldExtensionDivisor.lean` because a `private` declaration is not importable — and the
promotion is **not mechanical on its own**: two of the nine also depend on the module's `private divOf`, so
the round must promote `divOf` with them (or re-route those two through
`HasPrincipalDivisors.exists_divisor`, which is what AF108A did). `port_advise` already reports the nine as
`port_private: true, port_public_count: 0`, so the tool sees the gap even when it cannot act on it.

### SET-AF107's four carry-forward items (2026-11-27)

**(a) `hasCanonicalDivisor_of_fg` — a public promotion in a hub.** Order B needed the pin's
`hasCanonicalDivisor_of_fg` (which carries `[IsAlgClosed K]`) and the port has
`AlgebraicCurve.hasCanonicalDivisor_of_charZero` (which carries `[CharZero K]`) in
`AlgebraicCurve/IsCurveOver/ConstantFieldExtensionExists.lean`. B discharged it locally in one line
(`charZero_of_injective_algebraMap (algebraMap K E).injective`), so nothing is blocked; the promotion is
worth doing because the hub module is in the import closure of most of the `AlgebraicCurve` tree, which is
also why the manager deferred it to a quiet tree rather than to the middle of a running wave.

**(b) `reduceHom_injOn` is public in one module and `private` in another.** Order G's
`WeierstrassCurve/Velu/Reduction.lean` declares `reduceHom_injOn` public;
`WeierstrassCurve/Reduction/ReduceHomSurjective.lean` holds the same mathematics as a private
`reduceHom_injOn'` (unimportable, so G transcribed rather than imported). One of the two should absorb the
other: promote the `Reduction/` copy and import it, or fold G's copy into that module — a refactor-round
edit, since `ReduceHomSurjective` is a hub.

**(c) five `TDescent` base-change rows are written twice.** Order G transcribed the five
`ModularCurve.TDescent.{map_veluT,map_veluW,map_veluTSum,map_veluWSum,veluQuotient_map}` rows
(`ModularCurve/ModularPolynomialVelu.lean`) as private copies in
`WeierstrassCurve/Velu/Reduction.lean` instead of importing them, because that module imports **eight**
`WeierstrassCurve` modules: importing it from the Weierstrass layer inverts the layering (and cost
4,563 → 3,281 jobs to avoid). The clean fix is the opposite direction: move those five rows **down** to a
Weierstrass-level module (they are stated at the pin's `WeierstrassCurve` layer already), then import them
from both sites — the copies become a deletion.

**(d) `ValuationSubringPolynomial.lean` is unwired, and one row's home had to route around it.** The
module holds the `ZfSol.IsW`/`IsMW` engine but carries no `spec-pin:` line, so a new declaration there is
never diffed by `check_port` (FR-0316). Order H put its residue-polynomial row in a new module above both
premise modules instead. If a later set needs to add to `ValuationSubringPolynomial.lean`, migrate it in the
same touch (its own wire + `PORT_FILES` deletion + a silent build).

### `unipotentGL2_algebraMap` is declared twice in the port, identically — a refactor-round dedup

`AutomorphicForm.TorusDecay.Aux.unipotentGL2_algebraMap` (SET-AF100A,
`AutomorphicForm/Adelic/WhittakerTorusDecay.lean:149`) and
`AutomorphicForm.UFnAux.unipotentGL2_algebraMap`
(`LanglandsTunnell/WhittakerODELinearDependence.lean:1225`, SET-AF99B) are **byte-identical**, 8 lines
each, and both are pin-public: each pin states the lemma inside its own copied prelude.

SET-AF100A kept its copy rather than importing the other: the two sit in different subject
namespaces, the `LanglandsTunnell` one sits under a **pipeline label** (`UFnAux`) that this column
must not propagate into a new module, and the saving is 8 lines. The dedup, when a round takes it:
give the lemma one public home in `AutomorphicForm/Adelic/Basic.lean` (or the `WhittakerCoefficient`
module) at the pin's name, point both call sites at it, and re-run `check_port` on both modules — the
content tier accepts the shared declaration for both wires. Do not re-key anything in
`spec/decl_markers.tsv`: neither copy is a rename.

### The Tate curve's torsion parametrisation is a definition layer, and two points-law leaves sit on it

`TateCurve.point_mul_eq_add_of_norm_le_one` (471 silo) and `…_of_norm_eq_one` (247) were cut from
SET-AF101 after their work order hit the definition gate (FR-0049, and FR-0298 for the read that
missed it). The port holds `TateCurve/QSeries.lean` and `TateCurve/PointSeries.lean` — the `q`-series
and the point coordinates — but **not** the structure the law is proved in:

* `Definitions/Def_TateCurve_XMultStructure.lean` — `OffLattice q w : Prop := ∀ n : ℤ, q ^ n * w ≠ 1`
  (`:63`), its `.zpow_mul`/`.q_mul`/`.inv` rows (`:65–75`), `AddParams` (`:89`),
  `offLattice_of_norm_eq_one` (`:326`), `ne_zero_of_norm_eq_one` (`:394`);
* `Definitions/Def_TateCurve_TorsionParametrization.lean` — `SymAddHyps` (`:51`-ish),
  `point_mul_eq_add_of_symAddHyps_of_diffHyp` (`:361`);
* `Definitions/Def_TateCurve_XMultDistinctRouteB.lean` — `eq_or_mul_eq_one_of_pointX_eq` (`:306`),
  `two_nsmul_point_ne_zero` (`:572`); `Definitions/Def_TateCurve_XMultAlignment.lean` —
  `nonsingular_point` (`:76`), `SymAddHyps` (`:51`);
* three `Theorems/` rows: `TateCurve_symAddHyps_unconditional`, `TateCurve_diffHyp_unconditional`,
  and `TateCurve_pointX_inv` (the last is used at `S_…_norm_le_one.lean:123`).

The import closure reachable from `Def_TateCurve_TorsionParametrization` alone is **28 pin files,
≈9,859 lines**: a definition-layer set of its own, not a row of another set. The four layer files are
`Def_TateCurve_XMultStructure` (697 lines, 59 public declarations), `…_XMultAlignment` (331),
`…_XMultDistinctRouteB` (1452) and `…_TorsionParametrization` (1088), and `XMultStructure` itself is
**not** self-contained either: it imports `Def_TateCurve_QShift` plus the `Theorems/` rows
`pointX_inv` and `pointX_zpow_mul`, none of which is in the port (`TateCurve/` holds only
`QSeries.lean` and `PointSeries.lean`).

**A four-step order for that set** (measured by the T1 worker, whose proofs for steps 1 are already
verified in `lean/tmp/af101/T1-offlattice-rows.lean`): (1) the `OffLattice`/`AddParams` slice of
`XMultStructure` (`:63–96`, `:326`, `:394`) — mathlib-only once the `abbrev` exists, and it makes
seven of T1's nineteen engine rows *statable*; (2) `Δ_ne_zero` + `equation_pointX_pointY` →
`nonsingular_point`; (3) `eq_or_mul_eq_one_of_pointX_eq`; (4) the `SymAddHyps`/`DiffHyp` stack → both
`point_mul_eq_add_generic` → `main_of_le` → the two `'` wrappers → the two headline one-liners.
**FR-0274 warning for step 1**: `TateCurve.pointX_q_mul` and `pointY_q_mul` are already public in
`Automorphic…` no — in `FLTForHuman/TateCurve/SeriesIdentities.lean:58`/`:62` (SET-AF101T2), so the
layer imports them instead of re-declaring; the same holds for `ne_zero_of_norm_eq_one` if step 1
transcribes it. Seven of the two pins' 19
engine rows cannot even be *stated* without `OffLattice` (they appear in their statements), so the
leaf is not "1 node / 1 premise" in any useful sense. The dossier with the row-by-row inventory and the
five rows that *were* proved in full before the cut is `lean/tmp/af101/AF101T1-REPORT.md` (untracked;
quote it into the layer order when that set is cut).

**Update (2026-11-22, after SET-AF101T2 landed).** One of the layer's prerequisites is now a *ready
row* rather than part of the closure: `TateCurve.pointX_zpow_mul` (22 silo) and
`TateCurve.pointY_zpow_mul` (22) appeared on the ready shelf when T2's `pointX_q_mul`/`pointY_q_mul`
landed, together with `TateCurve.sOne_eq_tsum_xfun` (101) and `TateCurve.defectCoeff_zero` (13). So the
layer set's first steps are cheaper than the dossier priced: port those two 22-line rows first and the
`pointX_inv`/`pointX_zpow_mul` half of `XMultStructure`'s import list shrinks to `pointX_inv` alone.

### The `D0Aux` block of the transcendental-`j` pin exists twice in the port

`WeierstrassCurve/Automorphism/NormalForm.lean` (SET-AF101W3) declares the pin's three-row `D0Aux`
engine verbatim — `isLocalHom_powerSeriesC`, `powerSeriesC_injective`, `eval₂_C_X_powerSeries` — and
`RingTheory/WittVector/Lift.lean:136,140,143` already declares the **same three statements, verbatim**,
under `namespace WittVector`. Different full names, so it is not an FR-0274 collision, and
`dedup --within` is intra-module, so no gate reports it.

W3 kept the copies: they are pin-public rows on that module's wire, and the alternative is importing
`RingTheory/WittVector/Lift` into a Weierstrass-automorphism module to alias three one-line helpers.
The dedup, when a refactor round takes it, is either (a) aliases —
`theorem isLocalHom_powerSeriesC ... := WittVector.isLocalHom_powerSeriesC` — with the same import, or
(b) one public home in `RingTheory/PowerSeries/…` that both namespaces point at. Statement hashes are
identical either way, so `check_port` stays green through the change.

### The `ModularForm`-level Gamma₁ rational structure, and the row that waits for it

`ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` (36 silo) was cut from SET-AF102 at the
pricing pass (FR-0299) although the shelf reads it `needed = 1, premises = 0`. Its proof's only
non-elementary input is

* `ModularForm.exists_basis_gamma1_qCoeff_mem_range_ratCast` (261 silo) — the **`ModularForm`**
  statement that `M_k(Γ₁(N))` has a basis with rational `q`-expansion coefficients,

and the port holds only the `CuspForm` twin (`CuspForm.exists_basis_gamma1_qCoeff_mem_range_ratCast`,
`ModularForms/WeightOne/Gamma1IntegralBasis.lean:866`), which is a *different statement*: the frontier
credits the pin node to it by last name, so the row looked ready while its premise does not exist.

The chain behind the missing statement, by pin `S_` size, is a set of its own:

| node | `S_` lines |
|---|---:|
| `ModularForm.span_frickeRational_E4_pow_E6_pow_eq_top` | 1,524 |
| `ModularForm.exists_gamma1_qCoeff_eq_algEquiv_apply_of_even` | 913 |
| `ModularForm.exists_gamma1_qCoeff_eq_algEquiv_apply` | 341 |
| `ModularForm.exists_basis_gamma1_qCoeff_mem_range_ratCast` | 261 |

(≈3,040 silo before the `exists_gamma1_qCoeff_mem_adjoin_exp*` pair, whose `S_` files are not in the
pin under those exact names — resolve them from
`S_ModularForm_exists_gamma1_qCoeff_eq_algEquiv_apply_of_even.lean`'s `Theorems/` imports when the set
is cut.) Two things make it cheaper than the raw count: the port's `CuspForm`-level development
(`Gamma1IntegralBasis.lean`, 1,000+ lines, its own `S_` at 617–871) is the same argument with the
`ModularForm`/`CuspForm` distinction removed, and `ModularForms/WeightOne/GammaRational.lean` already
has the Galois-transport vocabulary (`X1DiamondRational.Gamma_le_Gamma1` etc.). The natural order:
(1) the `ModularForm`-vs-`CuspForm` bridge, (2) the Galois transport, (3) the Fricke-rational span.
The row itself is 36 lines and lands with step (3).

Note for whoever cuts it: the port's `ModularCurve/X1/IntegralityJqNModC.lean` header carries the
MD-001 "Not ported here" prose and the deferred `spec-pin:` line; when the row lands there, the prose
goes and the wire stays.

### `LevelN/GenusFF.lean`'s `ST_pow_three`/`S_pow_two` twins — one home owed to SET-AF102A2

SET-AF102A2 (`ModularCurve/LevelN/TorsionOrbit.lean`) declares **four** double-coset power rows
publicly at the pin's names — `ST_pow_three`, `ST_pow_six`, `S_pow_two`, `S_pow_four` — because its
pin (the 697 pin, lines 235–242) has them as rows of its own wire. Three of them already exist
`private` in the port:

| row | private twin | module |
|---|---|---|
| `ST_pow_three` | `ST_pow_three` | `ModularCurve/LevelN/GenusFF.lean` |
| `ST_pow_six` | `ST_pow_six` | `ModularCurve/LevelN/GenusFF.lean` |
| `S_pow_four` | `S_pow_four` | `ModularCurve/LevelN/GenusFF.lean` |
| `S_pow_two` | — | (none there; `Period/ParabolicHomsBasis.lean` has a third copy of the family) |

So the same mathematics is written in up to three modules. The refactor, when a round takes it:
promote the three in `GenusFF.lean` to public at their names (adding `S_pow_two`), give them their own
`spec-pin:` wire there, and let `LevelN/TorsionOrbit.lean` import them — A2's four rows then become
imports and the module drops ≈30 lines, and `check_port` stays green because the pin's rows are
accounted by hash either way (A3 did exactly this with `DeuringLocal.val_natCast_le`).

It was **not** done in SET-AF102: it edits a hub (`GenusFF.lean`, 833 lines, whose dependents
re-elaborate) plus a landed module, for a 30-line saving — the AF101W3 `D0Aux` precedent.

### SET-AF103A's `main`: two carve sites for a refactor round (the set's one edit-loop exception)

`ModularCurve/Reduction/EquivariantTorsion.lean` (SET-AF103A) is **complete and green except the edit
loop**: `check_port` 65 ok / 0 / 0, the 64 engine rows hash-identical to the pin, axioms clean on all
65 public declarations, `dedup` 0, `move_dead` 0/0, nothing installed (no `maxHeartbeats`, no
`synthInstance.*`, no `attribute [-instance]`/`[-simp]` wall) — and it **builds**
(`✔ Built (66 s)`, `Build completed successfully (3474 jobs)`, 0 warnings from the file) because
`lakefile.lean:11` ships a 4 M cap. Its `main` is silent at **2,000,000** and fails at 1,500,000, so the
**200 k edit loop** reports `main` alone. That is the only such module in the column; every other
landed module is silent at 200 k.

Three carves are already in the file and each fits 200 k (`stabilizer_card_bound`) or 50 k
(`torsion_card_eq_sq`, `exists_good_model_route`), plus `gK_conj_mul`. **Update (same day, after two more carves).** The two blocks named above are now carved and fit:
`gK_conj_mul` (the pin's `hc4` — *the residue-induced variable change is multiplicative*,
`γ₀ * gK (σ*τ) * γ₀⁻¹ = (γ₀ * gK σ * γ₀⁻¹) * (γ₀ * gK τ * γ₀⁻¹)`, silent at 50,000) and
`eq_of_forall_nsmul_eq_of_faithful` (the pin's `hLfix`, generic in `F`/`Ω`/`E` — faithful torsion action
⇒ pointwise fix, silent at 50,000). They removed the 400 k and 800 k failure sites but **did not move
the bracket**: `main` fails at 200 k / 500 k / 750 k / 1 M / 1.5 M and is silent at 2 M. So the residual
is now the pin's **`θ`/`ρ` construction** and **the `γ` bullet's own tail** — the next round's two
sites, and the same discipline applies (carve, accept at the low cap, confirm the helpers' budgets sum
below the removed one).

Two measured negatives to carry, so the round does not repeat them: **hoisting `gK`/`ρ` into named
`private def`s does not help** (no gate movement, and it breaks a `rw` match in `hc4` — reverted), and
`synthInstance.maxHeartbeats 1.6 M` changes nothing (no single search is the defect). The pin needed
16 M; the port needs 2 M with the wall gone, so the remaining factor is ~10× and is a `whnf`/`isDefEq`
cost through the `VariableChange`/`Point`/`Place` transports (FR-0304).

When the two carves land, re-run the ladder — the target is `main` silent at 200,000 with nothing
installed, and the brief's §6.1 should be rewritten to drop the exception.

### SET-AF104E's 346 headline: one edit-loop gap for a refactor round

`ModularCurve/X1/GenusBound.lean` (SET-AF104E) is **complete and green except the edit loop**: `check_port`
50 ok / 0 / 0, axioms clean on all 50 public declarations, `dedup` 0 real clusters (the one reported is
the `_pkg` shape false positive), `move_dead` 0/0, nothing installed (no `maxHeartbeats`, no
`synthInstance.*`, no `attribute [-]` wall) — and it **builds** (`✔ [4729/4729] … GenusBound (53 s)`,
`Build completed successfully`, 0 warnings from the file) because `lakefile.lean:11` ships a 4 M cap.

Its residual is **one command**: `ModularCurve.ord_le_three_and_ord_sub_le_two_and_ord_sub_le_one_laurentBaseChange_qExpFunctionFieldC_algebraicClosure`
(the 346 `solution`, pin `:181`, whose pin carries `maxHeartbeats 6400000` +
`synthInstance.maxHeartbeats 1600000`). The downward ladder at the low cap localises it exactly — 200 000
→ **1** timeout, 40 000 → 5, 20 000 → 8, 10 000 → 8, 5 000 → 15, 1 000 → below the module floor — so it
is one command, not a spread, and nothing else in the module is within an order of magnitude of the cap.

Already done, and not to be repeated: four `private` carves of the pin's `have`-blocks
(`natCard_fibre_le` 33 L, `ord_le_of_ord_pos` 13 L, `finiteDimensional_adjoin_singleton` 22 L,
`isIntegral_of_algHom_apply_eq` 24 L) and the brick fixes on the two search goals
(`IntermediateField.finiteDimensional_left E₂` for `FiniteDimensional ↥ℂ⟮t⟯ ↥E₂`, `haveI := hfin` at the
lemma head for `Finite (K ≃ₐ[↥ℂ⟮t⟯] K)`, and `Algebra.IsAlgebraic.of_finite` replacing an inherited search
in 812's `main`). Those took nine of the ten bounded pin declarations to silence at 200 000.

The next round's site is the headline's own proof body (the pin's `Γ`-bullet fibre count and the
restriction-along comparison); the target is silent at 200 000 with nothing installed. Same discipline as
the SET-AF103A entry above: carve, accept at the low cap, confirm the helpers' budgets sum below the
removed one, and **do not** install an option or a `sorry`.

### SET-AF106D's eight arch-type helpers: a promotion for a refactor round

`AutomorphicForm/Adelic/Cusp/ConstituentIntersection.lean` (SET-AF106D) transcribes nine pin `private`
helpers, of which **eight** already exist `private` in `Cusp/ArchTypeSubmodule.lean`:
`typeSubmodule_le_of_equiv`, `typeSubmodule_eq_of_equiv`, `rightTranslationRep`,
`intertwiningOfEquivariant`, `asModuleMap`, `nonzeroRanges`, `nonzeroRanges_equiv`,
`mem_sSup_nonzeroRanges` (≈70 lines). The module's copies are `private` and its `check_port` is 2 ok.

**The work:** promote the eight in `Cusp/ArchTypeSubmodule.lean` (public, at their existing names), then
delete this module's copies and import them. Do **not** promote this module's copies instead — that
publishes a second copy of the same mathematics at root level, which is what §5's "one home" forbids.

**Why it is deferred:** `ArchTypeSubmodule.lean` is a hub (its dependents re-elaborate), and the wave it
was found in had four other porters building against the tree. The surface probe's `36 ok` for this
module is recorded in its header, so the promotion is priced and one edit away. Re-run the set's
collision probe after it (FR-0274).

### SET-AF106C's hypothesis-free norm formula: promote, do not re-derive

`AlgebraicCurve/DivisorPlaceReduction.lean` (SET-AF106C) carries a 12-line local `have hformula`
proving the hypothesis-free `Divisor.PushforwardNormFormula k (RatFunc k) L`, because the port holds it
as the **`private`** `Divisor.pushforwardNormFormula_of_finiteDimensional`
(`AlgebraicCurve/PrincipalDivisors/Transcendence.lean:359`). The *public*
`Divisor.pushforwardNormFormula` is not a substitute — it demands `[HasPrincipalDivisors k L]` and
`[Algebra.IsSeparable (RatFunc k) L]`, which the pin's row does not supply.

**The work:** drop the `private` (public at the pin's name; the module's `spec-pin:` already wires that
node, so `check_port` will diff it and reads `ok`), then delete the local `have` in
`DivisorPlaceReduction.lean`. Registered in [spec/METADATA-ISSUES.md](../spec/METADATA-ISSUES.md) as
**MD-008**, because it is also a metadata inconsistency: a wired node whose declaration is `private`
reads as ported while being unimportable.

**Why it is deferred:** `Transcendence.lean` is a hub (dependents re-elaborate) and the wave had three
porters building; one word plus a cascade, priced and registered.

### SET-AF106E's three deferred items: an unclaimed node, a homing move, and a one-word duplicate

Found while porting the psi pin; none blocks the module (which reads 1 ok + 10 ok), all three are
someone's next edit.

1. **An unclaimed node.** The psi pin's `S_` file (`S_ModularCurve_card_quotient_gamma0_le_dedekindPsi`)
   carries a 240-line `AHBridge` block (35 declarations) that is not its own headline's engine: it is the
   engine of **`ModularCurve.qExpansion_div_mem_laurentBaseChange`** (65 pin lines), a *different* node
   that **no wire in the port names**. The port has only the Γ_H analogue,
   `ModularCurve.qExpansion_div_mem_laurentBaseChange_xHFunctionField`
   (`ModularCurve/X1/QExpansionDiv.lean`, whose `XHRationalStructure.main` is `private`). So that node is
   unported, its engine is transcribed nowhere, and it is not on the ready shelf — it is deeper in the
   D–S cone. A set that takes it ports 65 silo + a 240-line engine; the analogue already in
   `X1/QExpansionDiv.lean` is the model for the private/public split.
2. **A homing move.** `ModularCurve.ModularPolynomialData.eq_all` and its two helpers
   (`subsingleton`, `natDegree_toAdjoin`) sit in `ModularCurve/ModularPolynomialHasseDescent.lean`, but
   their subject is the *uniqueness* of the modular-polynomial data and
   `ModularCurve/ModularPolynomialUniquenessIrreducible.lean` already carries this row's own `spec-pin:`
   and `toAdjoin_eq_minpoly_all` — the mathematics is home there, and this module's wire duplicates it.
   The move is four lines: declare them there, drop the two wires from the Hasse-descent module (it keeps
   the 407-silo row and reads 2 ok).
3. **A one-word duplicate.** `ModularCurve.W1.algebraMap_laurent_eq_single` restates
   `ModularCurve/Defs/Laurent.lean`'s `algebraMap_laurentSeries_eq_single` in *weaker* generality
   (`CommRing` vs `Field`) because the headline needs it at `ℤ`. Widening the `Defs/` copy to `CommRing`
   retires the local one; `dedup --within` does not see the pair (different carriers) and no gate fails.

All three are edits to existing modules (two of them hubs) and SET-AF106's wave had porters in flight;
the pricing is in `lean/tmp/af106/AF106E-REPORT.md`.

### SET-AF106B's heartbeat floor: one `abbrev` in `XH/FunctionField.lean`

`ModularCurve/XH/FrickeAlgEquiv.lean` (SET-AF106B) is silent at the 200 k edit loop, but its **floor is
between 100 000 and 200 000** — the set's tightest module. Every failing declaration fails in its
*statement*, and the cause is a port-vs-pin shape difference: `XH/FunctionField.lean` has
`def xHFunctionFieldC` plus `abbrev xHFunctionField`, while the pin has one `def`, so `LBC Γ` and
`laurentBaseChange Qb (xHFunctionField Γ)` are only **default-transparency** defeq (FR-0312). The same
cause makes the pin's bare `rw` fail in `leg_alpha`/`leg_beta`; the landed module instantiates those
rewrites explicitly instead.

**The work (optional, performance only):** make `xHFunctionFieldC` an `abbrev`, or give `xHFunctionField`
and `xHFunctionFieldC` one syntactic shape at the places they are compared. The worker measured that
this brings the floor below 40 000. It is a hub edit (`XH/FunctionField.lean`'s dependents re-elaborate)
and the module passes every gate as it stands, so it is a refactor-round item, not a defect.

### The `r1_*` conjugation/integrality engine is now private in three modules, priced by SET-AF117

The pin re-proves the same ~330-line `r1_*` block (and with it `h0_bound`, `cs_bound`,
`compact_mass_bound`, the `slab`/`sq`/`shifts`/`transfer`/`unfold` unfolding dictionary) in **every** `S_`
file of the right-convolution cluster. The port holds it privately in
`AutomorphicForm/Adelic/FiniteIntegralConjugation.lean` (at subject names: `norm_conj_unipotentGL2_*`,
`exists_absorbing_compact_image`, `unimodularBall`, `exists_haar_image2_le`) and in
`AutomorphicForm/Adelic/LsXiBound.lean` / `RightTranslateAdjoint.lean` (at the pin's names), and
SET-AF117's `AutomorphicForm/Adelic/RightConvSupBound.lean` carries a third copy (the pin's own, in its
inner namespaces), because a **promotion is not available**: `AutomorphicForm.slab` (and two more public
`slab`s) already exist, so promoting the pin's generic per-file names collides, and the subject-named
copies are buried inside private proof blocks.

**The work (a refactor round, not a defect).** Factor the block into one public module above
`FiniteIntegralConjugation`, `LsXiBound` and `RightTranslateAdjoint`, at subject names, and delete the
three private copies. Two of the modules are hubs, so the edit re-elaborates a cascade; there is no
correctness debt and no gate fails today.

**Measured** (`tools/deps/dedup.py --cross`, SET-AF117's landing): against
`AutomorphicForm/Adelic/RightConvSupBound.lean` the duplication is **231 removable lines / 17 clusters**
with `FiniteIntegralConjugation.lean`, **393 / 28** with `LsXiBound.lean`, **258 / 25** with
`LsXiL2FundamentalDomain.lean` and **80 / 14** with `RightTranslateAdjoint.lean` — the factoring is worth
≈960 lines when it is done. It is priced in `lean/tmp/af117/WO-A.md`; note that the "in-port" 37/19/19 of
`port_advise` are a **stale-index** artefact, not importable copies (`rg 'r1_bound' lean/FLTForHuman`
reads nothing — the port's copies are re-spelled at their subject names and `private`).

### The pin's `appendFam`/`archCut` membership helpers now exist twice, priced by SET-AF118

The pin's 274-line `S_AutomorphicForm_CuspidalConstituent_le_cuspKFiniteSubmodule_of_…` file states five
helpers **publicly** (`appendFam`, the two `isContainedIn_appendFam_*`, the `archCutSubmodule` membership
and the `commute_rowIsometryInclAt₀_…` bridge, plus a `rightTranslate`/`rightConv` membership pair). The
port holds private copies of three of them under subject names in **three different modules** —
`AutomorphicForm.archTypeFamilyJoin` in `IsotypicCuspSpace.lean`,
`exists_archTypeFamily_mem_archCutSubmodule_of_mem_cuspKFiniteSubmodule` in
`Cusp/ConstituentIntersection.lean`, `SphericalCutScalar.commute_rowIsometryInclAt₀` in
`Cusp/ArchTypeProjector.lean` — so SET-AF118's order B wrote the pin's public copies at the pin's names in
`Cusp/RightConvSubmoduleStability.lean` (they are checker-`ok` there, which the private copies are not).

**The work (a refactor round).** Move the three private copies out of their modules to the public names,
and have order B's module import them. Measured duplication today: `dedup --cross` reads **1 cluster /
15 removable lines** against `Cusp/ConstituentIntersection.lean` and **0** against the other two (the
signatures differ in binder order there, so the shape tier does not fire) — so the *line* saving is small;
the reason to do it is the same as the `r1_*` entry above: three modules should not each own a private copy
of a pin-public statement. Two of them are hubs, so it is a refactor-round edit.

### The `RightConvRegularity` block is now owned twice (SET-AF120, a refactor round)

The ample-window row's `Siegel/AmpleWindowData.lean` carries eleven `private` copies of the pin's
`RightConvRegularity` block (pin 2322–2538) in `namespace RightConvRegularity`, because the pin's own
statements and later blocks refer to them by that qualified name and the port's hub
(`AutomorphicForm/Adelic/RightConvRegularity.lean`) holds them `private`. Three of them are public in the
row (`instNG`, `instNS`, `continuous_symm_ringEquiv_mixedSpace`) — the three a later order imports. The
deferral was made while SET-AF119 was in flight on that hub's import closure; it has since landed.

**The work.** Promote the remaining eight in the hub (or move the block to a home above both) and have
`Siegel/AmpleWindowData.lean` import them, deleting its eleven copies. The saving is small in lines (the
copies are ~150); the reason is that a hub and a row module should not each own a private copy of the same
pin-private block. `dedup --within` does not fire on it today (the copies sit in one module and the hub's
are private and unimported), so check by hand.

### `AutomorphicForm.archTorusSmooth_rightConv` has `K` explicit where the pin has it implicit

A cosmetic seam drift with a real cause: the pin writes `attribute […] in` immediately followed by
`variable {K}`, and this module's generator stripped the `in`, which makes the `variable` the scoped
command, so the pin's `{K}` never takes effect and `K` stays explicit. `check_port` compares statement
*text*, which is identical either way, so the checker cannot see it; the two call sites in the pin
(8883, 10877) call it with `K` implicit and the port's two callers pass it explicitly (one by a named
argument, which works under either status). Fix: re-state the row with the pin's section context and
adjust the two call sites — or leave it, since nothing outside the row calls it.

### SET-AF121's two private preludes — one promoted, one deferred to a pass over its own module

Both are pin declarations that the set's rows use, held `private` in the port by the module that first
needed them. `exists_arch_norm_eq` was promoted during the wave (it is cheap: one module, one docstring);
`prodPins` was not, because `Cusp/ConstituentSpine.lean` is a hub of the automorphic cut and opening it
for a four-line abbreviation re-elaborates a cascade the wave did not need to pay.

* `AutomorphicForm.CuspidalConstituent.Spine.prodPins` — `private abbrev`, 4 lines, in
  `AutomorphicForm/Adelic/Cusp/ConstituentSpine.lean`. It is the pin's `stdPins` (the pin copies it into
  every `CuspidalConstituent` `S_` file that states a `CarrierPins` by hand). Promotion is one `private`
  removed plus its own wire; take it the next time that module is opened. The row that wanted it:
  `AutomorphicForm.finiteDimensional_inf_levelInvariantSubmodule_inf_archCutSubmodule_of_isCuspConstituent`
  (`Cusp/ConstituentCutFiniteness.lean`), which writes the four-line abbreviation locally.
* `NumberField.TateGlobal.exists_arch_norm_eq` — **promoted 2026-11-30** (was `private`, 23 lines, in
  `NumberTheory/NumberField/TateGlobal/IdeleNormValues.lean`; the pin's `exists_archIdele_norm_eq`, the
  archimedean part of an idèle of prescribed norm, and the `ubnd` engine's step in
  `AutomorphicForm/Adelic/WhittakerRightConvBound.lean`). The statement is the pin's up to the `K`
  binder spelling, recorded as an `own:` row in `spec/decl_markers.tsv`; the module reads
  `6 ok / 0 mismatch / 0 missing / 1 own`.

### SET-AF121's Whittaker row — the `trSpan` name

The row `AutomorphicForm.exists_norm_whittakerCoefficient_rightConv_diagOne_mul_le_…`
(`AutomorphicForm/Adelic/WhittakerRightConvBound.lean`) declares the pin's `trSpan`
`x ↦ span (rightTranslate h x | h ∈ Harch)`. The port already holds `AutomorphicForm.ArchBiFinite.trSpan`
(`Adelic/RightTranslateSpan.lean`) — a *different* function (span over a subgroup `H` mapped by `ι`)
under a namespace, so no full-name collision; the two must not be merged. If a later promotion of
either one is attempted, they stay separate names.

### SET-AF122's two engine duplicates — where they should be retired

Both are the pin's own per-file prelude, carried per file by the port because the pin spells them
differently in different files. Neither blocks anything; both are one-line edits on a later pass.

* `det_centralScalar` — `private` in `AutomorphicForm/Adelic/Cusp/CutArchDerivatives.lean` (the seven-row
  archimedean set, 4 lines) because both public port copies
  (`AutomorphicForm.RightConvGrowth.Invariance.det_centralScalar` in `Adelic/WhittakerRightConvBound.lean`
  and `AutomorphicForm.RankinSelberg.SPart.det_centralScalar` in `Adelic/RankinSelbergTorusIntegral.lean`)
  are outside that module's import closure and importing a `RankinSelberg`-sized module for four lines is
  the wrong trade. Retire by adding the import when a wave next opens the central-scalar subject, or by
  promoting one shared copy to a module above both.
* `stdPins` — `AutomorphicForm.stdPins` in `AutomorphicForm/Adelic/Cusp/ConstituentDetermination.lean`
  (`F` explicit, at pin `S_…eq_of_isCuspConstituent…:37`) duplicates
  `AutomorphicForm.CuspidalConstituent.SmoothCuspEngine.stdPins` (`F` implicit, promoted by SET-AF121).
  The pin spells the binder differently in the two files and `check_port` compares statement text, so one
  port copy cannot serve both. The clean merge is to hoist a single abbreviation above the `variable {F}`
  scope with an explicit binder and re-point both call sites — a hub edit, worth doing only when that
  module is opened for another reason.

### SET-AF123 — three promotions, one taken and two recorded

Taken during the set:

* **The four `rightConv` laws of `Adelic/ArchDualCut.lean`** — `integrable_mul_rightConv`,
  `rightConv_add_right`, `rightConv_smul_right`, `rightConv_smul_left` — are now public (they were the
  private block this register already flagged as "will be re-proved by any other right-convolution
  consumer"). SET-AF123's order I was that consumer: it re-proved `rightConv_smul_left` locally. The
  local copy stays for now (importing `ArchDualCut` into that module for one lemma costs more than the
  five lines); delete it the next time the module is opened. `check_port` on `ArchDualCut` reads
  26 ok / 0 / 0 before and after (the four are pin-*private* declarations, so they add no checker row).

Recorded, not taken:

* **`Fintype`/`Nonempty ArchDirComplex` instances** — `private` in
  `Cusp/CasimirBounds.lean` (SET-AF123's H), where the pin supplies them as an anonymous
  `D_…_DecidableEq` block. No other module in the tree has them (`ArchDirComplex` is the six-constructor
  inductive of `Adelic/ArchDerivCasimirComplex.lean`, declared without `deriving`). When a second
  consumer needs them, add `deriving DecidableEq, Fintype` to that inductive (or the two instances
  publicly beside it) rather than a second private copy.
* **`det_unipotentGL2`** — `private` in `Cusp/CutDerivBounds.lean` (SET-AF123's J), the pin's one-liner;
  the only public port copy (`PeterssonUnfolding`) is outside J's import closure. Same treatment as
  `det_centralScalar` in the entry above: retire by import when the module is next opened.
* **The parallel proof text of the pin's `ModularForm`/`CuspForm` columns** — both columns are ported
  now (the cuspidal one earlier, the modular one in SET-AF128), and they are *one proof scheme over two
  carriers*: 3,020 of the modular column's 3,751 content lines are line-identical to the cuspidal text
  modulo `ModularForm↔CuspForm` / `IsBoundedAtImInfty↔IsZeroAtImInfty`, and the pin's own two files are
  95–99.9 % identical token-for-token. The statements are genuinely two (a basis of `S_k` vs of `M_k`),
  so this is not a duplicate theorem; the *proof text* is the duplicate. Not refactored, with a
  measured price and a trigger: **R1 of [topics/TOPIC-dedup-refactoring.md](topics/TOPIC-dedup-refactoring.md)
  §11** — reopen when a third carrier of the same scheme appears (the pin's nebentypus/`X_H` layer would
  supply one). The same section carries R2–R5 (a narrow instance proved beside its general twin, the
  four homes of `whittakerCoefficient_mul_right`, the general private `isLsXi` copied into a pin-public
  row, and two promotions the sets needed) and the three exclusions that must not be re-opened.

### G1's def layer — one pin module landed whole, one tail still deferred (2026-11-30)

G1's definition gate was three modules, all three now declared and statement-checked
(`topics/numberTheory/TOPIC-g1-analytic-tail.md` §2):

| pin module | port | wire |
|---|---|---|
| `Def_NarrowRayClassGroup`, the `Symbol`/`Packaging` sections (22) | `NumberTheory/NumberField/RayClass/RaySymbol.lean` | 22 ok, 0 / 0 |
| `Def_LanglandsTunnell_NormClass` (9) | `NumberTheory/NumberField/RayClass/NormClassCharacter.lean` | 9 ok, 0 / 0 |
| `Def_NumberField_NormResidueCharacter` (33) | `NumberTheory/NumberField/RayClass/NormResidueCharacter.lean` | 33 ok, 0 / 0 |

Two things are carried forward rather than done:

* **`Def_NumberField_RayCharacterData`'s tail** — `isParity_one_empty` and `isPrimitiveMod_top` are the
  only two declarations of that module the port does not have (`IsPrimitiveMod` itself reads as ported
  by a *namesake* in `AlgebraicCurve/Canonical/AffineChart.lean` with an unrelated statement; the
  last-name tier credits it, `check_port` on a module that wanted it would not). **No G1 row uses
  either**, so they stay deferred. Price: ~6 lines each, both immediate from the definitions
  (`IsParity` on the empty set, `IsPrimitiveMod` at `⊤`). Add them the first time a row's `S_` file
  cites them, in `NumberField/RayClass/CharacterData.lean`.
* **`Def_NarrowRayClassGroup` is now split over two port modules** — the carrier
  (`RayClass/NarrowRayClassGroup.lean`) and the symbol (`RayClass/RaySymbol.lean`), because the symbol
  is a different mathematical role and `Def_LanglandsTunnell_NormClass` builds on it. The carrier
  module's *header* still says it carries the symbol section (it was written when the section was
  empty); the header is one line of prose and the correction is deferred only because editing that file
  rebuilds the whole `CompletedRayL` cone — do it when the cone is next rebuilt for another reason.

### `Def_ModularCurve_QExpCoeffSemilinearAut` — the coefficient-semilinear action, no port home (SET-DS1)

`Definitions/Def_ModularCurve_QExpCoeffSemilinearAut.lean` (271 lines, **35 public declarations**, none
of them ported as a block): `coeffMap_intSeriesC`, `coeffMap_mem_intFormRatiosC_of_mem`,
`coeffMap_mem_qExpFunctionFieldC_of_mem`, `coeffMap_mem_qExpFunctionFieldC`, `qExpCoeffRingAut` (+3),
`qExpCoeffSemilinearAut` (+5), `qExpCoeffSemilinearAutHom` (+2), `eq_qExpCoeffSemilinearAut_smul_of_coeff_eq`,
`baseAut_eq_of_coeff_eq`, `eq_qExpCoeffSemilinearAut_of_coeff_eq`, `qExpArithFrobC` (+5),
`eq_qExpArithFrobC_smul_of_coeff_eq`, `eq_qExpArithFrobC_of_coeff_eq`, `x1ArithFrobC` (+4),
`x1x0ArithFrobC` (+4). It is the coefficientwise Galois action on the `q`-expansion function fields
(`qExpCoeffRingAut`, `qExpCoeffSemilinearAut`) and its arithmetic-Frobenius instances
(`qExpArithFrobC`, `x1ArithFrobC`, `x1x0ArithFrobC`), which the pin's `S_` files re-declare locally
under their own names (`coeffRingAut`, `coeffSemilinearAut`, `arithFrob`).

Two of its rows are already in the port, `private`, with the pin's statements:
`coeffMap_intSeriesC` (`ModularCurve/Defs/QExpValuationReduction.lean:253`) and
`coeffMap_mem_qExpFunctionFieldC` (`ModularCurve/Frobenius/QExpModL.lean:63`, named
`coeffMap_mem` there — the statement is the pin's). Both modules are legacy `PORT_FILES` tier 1, so
promoting in place is a migration of that module, not a one-line edit.

SET-DS1's row 441/182 (`ModularCurve/Reduction/JHGalois.lean`) therefore transcribes the pin's `S_`
copies at the pin's names (`FL`, `coeffMap_intSeriesC`, `coeffMap_mem_qExpFunctionFieldC`), which is
the pin's own duplication. **Price to revive:** write the 35 declarations in one wired module
(`ModularCurve/Defs/QExpCoeffSemilinearAut.lean`, `spec-pin:` the `Def_` file), cite it from row
441/182, and retire the two `private` copies and the transcribed S_ copies; ≈271 pin lines, the
general statements are strictly stronger than the S_ specialisations, and `dedup.py` will flag the
three-way copies until then.

### WP1 closure wave 3 — promote the two private torsion-count helpers, or keep the public prelude copies

`ModularCurve/ModularPolynomialCyclicQuotient.lean` still carries two pin-helper declarations as
`private` with the pin's statements:

* `exists_eq_of_nsmul_eq_zero` (`:824`) — the `N`-torsion fibre-hit lemma for an injective additive
  map between algebraically closed fields;
* `natCard_torsion_of_isAlgClosed` (`:837`) — the cardinality of the `N`-torsion of an elliptic
  curve over an algebraically closed field.

The WP1 closure wave-3 work (new `WeierstrassCurve/Monodromy/` modules) needs these statements as
public shared preludes.  The manager's decision for that wave was to **not** open the tracked
`ModularPolynomialCyclicQuotient.lean` cascade: the wave writes public shared copies once in its
new wave-3 prelude, while the tracked module keeps its private copies and its existing call sites
(`:890–892`, `:1280–1282`).

**Follow-up for a separate refactor wave.**  Either promote the two declarations in place in
`ModularPolynomialCyclicQuotient.lean` (removing `private`, adding the appropriate wire) or move
them to a shared public home above both consumers, then have the wave-3 modules import that home
and delete their local copies.  This is purely redundancy removal (the two copies are the same
pin-private prelude); the saving is small in lines but leaves one public home instead of a
private copy plus a wave-3 copy.  The tracked module's rebuild cascade is why it was deferred.

**Trigger / price.**  One module (the cyclic-quotient module) plus the new prelude's imports; two
short declarations.  `rg` both names before editing, and re-run `check_port` on
`ModularPolynomialCyclicQuotient` after the promotion: the two declarations are pin-private, so
the checker's public row count should not change, but the module's existing private call sites
must keep compiling.

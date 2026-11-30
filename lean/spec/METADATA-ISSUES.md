# Metadata issues

Bookkeeping problems in the port's **metadata** — `spec-pin:` wires, `PORT_FILES` /
`SOURCES` entries, `decl_markers.tsv` rows, module headers — that do not touch a proof
but make a tool read the tree wrongly.  This is the register for them: the declarations
are right, the metadata says otherwise, and the fix is a header/registry edit made on
that module's **next edit** (the playbook rule: batch the prose and the metadata with the
code change, so no separate build is paid for it).

This is not a register of:

* unverified public surface — that is the generated [UNWIRED-PUBLIC.md](UNWIRED-PUBLIC.md);
* declaration-level checker exceptions — those are rows in [decl_markers.tsv](decl_markers.tsv);
* mathematical, Lean or build frictions — those go to the log in
  [../logs/frictions.md](../logs/frictions.md).  An FR entry may point here when the
  cause is metadata, and a metadata entry may cite the FR that found it.

A metadata issue matters because the planning/checking tools read metadata as evidence:
`frontier.py` decides "ported" partly from a module's `spec-pin:` lines and the checker's
`SOURCES`, so a wire that names a pin source the module does not transpose hides a
missing node from the demand and can put a consumer on the ready shelf.  That is a *false
ready* with the same effect as FR-0044, by a different mechanism.  `check_port.py` does
**not** catch it: it checks the module's declarations against the wire, not the wire's
declarations against the module, so the wired-but-absent source reads `0 missing` (see
MD-002 for the measurement).

## Detecting them

`frontier.py --selfcheck` prints `source node not covered by the name scan` for every
node the source tier claims (a `Thm_` source in `SOURCES` or a `spec-pin:` line) that no
port declaration carries by last name.  **The live inventory is MD-005** (fifteen phi-refactor
`ModularCurve` rows — ten opened 2026-11-12, five more added by the `jq refactor` commit of
2026-11-13) together with MD-007 (one re-spelled statement, deliberate: its wire is in the
Reserve register).  On 2026-10-27 the inventory was MD-001..003 below;
SET 7 fixed MD-002 and MD-003, and SET MC-7 fixed MD-001, so the live inventory was
**empty** (`--selfcheck` PASSes).  MD-004 was the mirror case — a node the port does not
declare at all, read as ported — and was found and resolved by SET-AF18 (2026-11-07); with
it, the live inventory is **empty** again.  It cannot see a node
that a *different* pin node's last name
shadows (the FR-0047 name-shadow artifact; `weilReciprocity` and
`Place.isRational_of_isAlgClosed` are the two known cases — that is a tool limitation, not
tree metadata, and they are not listed here; MD-004 was the same shadow *and* tree
metadata: the port had the mathematics under a name the checker cannot diff, so its cure
was a declaration).  `twin_scan.py --node <qual>`
says whether the missing statement exists in the port under another name (`twin-public` /
`twin-private`), which is how to tell a wire that only needs a rename from a wire that
names mathematics the port does not have.

A module header edit has no Lean elaboration effect; a registry edit
(`old_check_stmts.py`, `decl_markers.tsv`) never runs Lean either.  Only the declaration
added for an `open` entry's fix needs the module's own build gate.

## Format

Each entry: an id `MD-NNN`, the module/registry and the exact metadata, the symptom, the
effect on each tool (with the command that shows it), the correction (the literal edit),
the verification, and a status.  Do not delete a resolved entry; mark it resolved and keep
the check, so the next reader can see what was wrong.  `open` entries are the work list
for the next edit of their module.

## MD-001 — `IntegralityJqNModC.lean` wires a pin source it deliberately does not port

- **module**: `FLTForHuman/ModularCurve/X1/IntegralityJqNModC.lean`
- **metadata**: header lines 64 and 68 name the deferred row's pin files:
  `spec-pin: Theorems/Thm_ModularCurve_exists_sum_smul_eq_of_isIntegralQExp_gamma1.lean`
  and its `P2M/Sol/S_…_exists_sum_smul_eq_of_isIntegralQExp_gamma1.lean`.  The module's
  own prose (lines 42–47) says **"Not ported here"**: the headline's one non-elementary
  input is the *modular-form* Gamma₁ rational structure, and the pin chain behind it is
  unported.  The checker's `SOURCES` deliberately has no row for it (see the comment
  above the `Theorems/` block in `old_check_stmts.py`), so the header is the only place
  it is claimed.
- **symptom**: `frontier.py --selfcheck` reports
  `FAIL source tier covered by name tier`, naming
  `ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1`.  `Frontier.wired_sources()`
  reads every `spec-pin:` line in a module header, so the deferred node is added to the
  frontier and treated as **ported**.
- **effect** (the D–S read, 2026-10-27):
  * `needed [F terminal]` is **1,026 / 406,533** instead of **1,027 / 406,569** (+1 node /
    +36 lines: the node's own `S_` file).  The node's own demand reads as itself only
    because its premise `ModularForm.exists_basis_gamma1_qCoeff_mem_range_ratCast` is
    itself caught by the name tier through the *`CuspForm` twin's* last name in
    `Gamma1IntegralBasis.lean` (the pin has both a `ModularForm` and a `CuspForm` node
    with that last name; only the twin is ported).  The deeper undercount is that name
    shadow, not this wire — see the name-shadow note in the frontier README;
  * its consumer `ModularCurve.exists_sum_smul_eq_of_qExpansion_coeff_mem` (80 silo) sits
    on the ready shelf as `needed = 1` / `premises_unported = 0`, because its premise is
    read as ported — a false ready, not visible in the `withheld` block (that block
    covers the prune set only).
- **correction (on the next edit of the module)**: delete the two `spec-pin:` lines for
  the deferred row (64 and 68).  Keep the prose block and the pin citation — they are the
  record of the deferral.  Do not add a `SOURCES`/`PORT_FILES` row; do not touch
  `decl_markers.tsv` (the row is not a declaration exception — it is not in the module at
  all).
- **verify**:
  * `python3 frontier.py --selfcheck` → the `evalFun_pullback` and `inertiaDeg_pos`
    entries disappear with MD-002/003; this one goes too;
  * `python3 frontier.py --ds --ready` → the MC ready shelf loses
    `ModularCurve.exists_sum_smul_eq_of_qExpansion_coeff_mem` (`needed` 1 → 2);
  * `python3 spec/check_port.py --force FLTForHuman/ModularCurve/X1/IntegralityJqNModC.lean`
    → still **3 ok / 0 / 0** (no declaration changes);
  * `python3 spec/unwired_register.py --check` → unchanged (the deferred declaration is
    not declared in the module at all).
- **status**: **resolved 2026-10-27** (SET MC-7, `lean/topics/modularCurve/SET-MC7.md` §0).
  The two `spec-pin:` lines (64, 68) are deleted; the prose block and the pin citations stay
  as the deferral record, plus a two-line note saying why the wire was closed.  Measured on
  the same tree: `--selfcheck` goes from one live source claim to **PASS**; the frontier drops
  the node (1,390 → 1,389 nodes, 721,642 → 721,606 raw); `needed [F terminal]` moves
  1,018 / 404,790 → **1,019 / 404,826**; the instrument's MC shelf becomes 26 / 8,704 (the 80
  row leaves as a false ready, the 36 row enters as a plain ready row) while the corrected MC
  shelf is unchanged at 25 / 8,668; `check_port --force` on the module is still **3 ok / 0 / 0**.
  The 36's own premise, the 261-line `ModularForm` basis shadow, is *not* fixed by this — it is
  the C2 §9 subject and the remaining MC-neighbourhood marker (see SET-MC7 §0.1, which also
  records that the shelf's corrected `needed` line 1,020 / 404,926 does not reproduce: the
  documented three-`--unport` command gives 1,021 / 405,187).

## MD-002 — `PlaceEvaluationAlgebra.lean` wires `Divisor.evalFun_pullback`, which it does not declare and cannot host

- **module**: `FLTForHuman/AlgebraicCurve/Defs/PlaceEvaluationAlgebra.lean`
- **metadata**: header line 25,
  `spec-pin: Theorems/Thm_AlgebraicCurve_Divisor_evalFun_pullback.lean`.  The module
  declares the other `evalFun_*` wrappers and `evalFun_single_sub_single`, but **not**
  `AlgebraicCurve.Divisor.evalFun_pullback`; the declaration exists nowhere in the port
  (`twin_scan.py --node AlgebraicCurve.Divisor.evalFun_pullback` → `new`).
- **symptom**: `frontier.py --selfcheck` names `AlgebraicCurve.Divisor.evalFun_pullback`
  as a source node not covered by the name scan, and the frontier treats it as ported.
- **effect**:
  * the pin node (33 silo) is absent from the demand; with the wire removed it is a
    **ready** row (its three premises — `Place.evalAt_norm_eq_prod_fiber`,
    `Place.pairwiseDisjoint_fiber`, `Divisor.support_pullback_subset` — are ported);
  * its consumer `AlgebraicCurve.weilReciprocity_algebraMap` (58) is hidden by the FR-0047
    shadow on the instrument's shelf; in the corrected (shadow-aware) read it would read
    `needed = 1` because this lemma is read ported, although its proof uses it.  The row is
    therefore *not* really ready (it is one row behind the pullback);
  * the module **cannot** host the lemma: the proof needs
    `Place.evalAt_norm_eq_prod_fiber` from `Place/EvalAtNorm.lean`, which the Defs module
    does not import (it imports only `Defs.PlaceEvaluation`), and a `Defs/` module must
    not be moved above the Place layer to reach it.  A wire does not move a declaration
    above its premises;
  * `check_port.py --force` on the module still reports **17 ok / 0 mismatch / 0
    missing** (measured), because it checks the module's declarations against the wire,
    not the reverse.  The false wire is invisible to the checker and live to the
    frontier.
- **correction (SET 7's PAIR order, with the manager's wire fix)**: transcribe the row in
  `Place/EvalAtNorm.lean` (its own subject: the value of a norm on a fibre, and the
  `evalFun` pullback is the fibre computation), wiring **there** the wrapper and the
  `S_` copy; delete line 25 from `PlaceEvaluationAlgebra.lean`.  The row's statement and
  the pin's proof are 33 lines, net 28 (measured `port_advise`/`port_plan` on the row).
- **verify**:
  * `python3 frontier.py --selfcheck` → this entry disappears (the other two remain until
    MD-001/003 land);
  * `python3 frontier.py --ds --ready` → the instrument's shelf gains
    `AlgebraicCurve.Divisor.evalFun_pullback` (33);
  * `AlgebraicCurve.weilReciprocity_algebraMap` (58) is hidden by the FR-0047 shadow on the
    instrument's shelf, but the corrected read drops its `needed` from 2 to 1 as soon as the
    33 is ported — that is the row's own order, not this wire fix;
  * `python3 spec/check_port.py --force FLTForHuman/AlgebraicCurve/Place/EvalAtNorm.lean`
    → 28 → **29 ok**, 0 / 0;
  * `python3 spec/check_port.py --force FLTForHuman/AlgebraicCurve/Defs/PlaceEvaluationAlgebra.lean`
    → still **17 ok / 0 / 0**.
- **status**: **resolved (2026-10-27, SET 7)** — the row landed in `Place/EvalAtNorm.lean`
  (checker **29 ok / 0 mismatch / 0 missing**), the false wire was deleted from
  `PlaceEvaluationAlgebra.lean` (still **17 ok / 0 / 0**), and `frontier.py --selfcheck` no
  longer names the node.  The 33 row is ported; the 58 row is one row behind it (the FR-0047
  shadow still hides it), as planned.

## MD-003 — the checker's `SOURCES` claim the weaker `Place.inertiaDeg_pos`, the port has only the strong form

- **registry**: `lean/spec/old_check_stmts.py:376`,
  `"Theorems/Thm_AlgebraicCurve_Place_inertiaDeg_pos.lean"`.  The port declares only
  `Place.inertiaDeg_pos_of_finiteDimensional` (`WeilExchange/FiberOverCount.lean`, with
  `[FiniteDimensional F F']`; its header lines 5–8 say the pin's weaker `inertiaDeg_pos`
  node is "deliberately not reproduced: it is a consequence of the strong form in three
  lines").
- **symptom**: `frontier.py --selfcheck` names `AlgebraicCurve.Place.inertiaDeg_pos` as a
  source node not covered by the name scan; the sources tier treats it as ported.
- **effect**: the node (214 silo) is absent from the demand and from the shelf, although
  the port has no declaration with that last name.  Removing the source claim (or
  fixing it) is what makes the frontier honest; the alias below is the better fix
  because the node is a real pin row with five call sites.
- **correction (SET 7's manager lane)**: add the two-line alias at the pin's name and
  binders (`[FiniteDimensional F F'] [Algebra.IsSeparable F F']`, the separability unused)
  in `WeilExchange/FiberOverCount.lean`, applying `inertiaDeg_pos_of_finiteDimensional`;
  add `spec-pin:` for the weak `Theorems/Thm_…_inertiaDeg_pos.lean` and its `S_` copy to
  that module's wire.  Keep the `SOURCES` row — it then names a ported statement.
- **verify**:
  * `python3 frontier.py --selfcheck` → this entry disappears;
  * in the corrected read (the false source claim removed), the 214 node enters `needed`;
    after the alias it is ported and the figure falls by 214 lines.  On the instrument the
    alias changes no figure — the node was already read ported — but the marker becomes
    true, which is the point;
  * `python3 spec/check_port.py --force FLTForHuman/AlgebraicCurve/WeilExchange/FiberOverCount.lean`
    → 3 → **4 ok**, 0 / 0 (the alias matched to the weak wrapper).
- **status**: **resolved (2026-10-27, SET 7)** — the two-line alias and its wire landed in
  `WeilExchange/FiberOverCount.lean` (checker **4 ok / 0 mismatch / 0 missing**), and
  `frontier.py --selfcheck` no longer names the node; the `SOURCES` row now names a ported
  statement.  The 214 row left the demand.

## MD-004 — the port has no declaration for `NumberField.AdeleRing.secondCountableTopology`; its last name is shadowed by an unrelated lemma

- **module**: `FLTForHuman/NumberTheory/AdelicLevel/Countability.lean` (the home the pin's block belongs in).
- **metadata**: the pin node `NumberField.AdeleRing.secondCountableTopology` (62 silo) and its consumer
  `NumberField.AdeleRing.secondCountableTopology_generalLinearGroup_finTwo` (32, a graph leaf whose only
  premise is the 62) had **no port declaration at either name**. The port held the mathematics as
  `scoped instance instSecondCountableAdeleRing` (and the whole instance block beside it), at names the pin's
  `Theorems/` wrappers do not carry and which the checker therefore cannot diff.
- **symptom**: `frontier.py --selfcheck` **PASSes**, but the shelf carries four rows whose premise is the
  62-line node (`--selfcheck` cannot see a shadow: it checks only that `Thm_` *source* claims are covered by
  the name tier). The names tier marks the node ported because the port declares
  `lemma RestrictedProduct.secondCountableTopology`
  (`FLTForHuman/Topology/Algebra/RestrictedProduct/TopologicalSpace.lean`, a different statement, same last
  name) — the FR-0047 mechanism, third instance after `AlgebraicCurve.weilReciprocity` and
  `Place.isRational_of_isAlgClosed`. `twin_scan.py --node NumberField.AdeleRing.secondCountableTopology`
  reports `relative=1` (same last name, different statement), i.e. no twin either.
- **effect**: the 32-line leaf and three `NumberField.AdelicHaar` rows (215 / 128 / 119) read **ready** when
  their premise is absent — the corrected read
  (`frontier.py --ds --ready --include-leaves --unport NumberField.AdeleRing.secondCountableTopology`)
  moves `needed` 838/344,897 → 839/344,959 and takes those four rows (494 silo) off the shelf. Three
  `AutomorphicForm` rows are gated on the same chain.
- **correction (SET-AF18's ground prep, 2026-11-07)**: declare the two pin statements as **theorems** in
  `NumberTheory/AdelicLevel/Countability.lean`, in `namespace NumberField.AdeleRing`, at the pin's text
  (`theorem secondCountableTopology (K : Type*) [Field K] [NumberField K] : SecondCountableTopology
  (NumberField.AdeleRing (NumberField.RingOfIntegers K) K)` and the `GeneralLinearGroup (Fin 2)` form),
  proved by the module's own instances — no re-proof, no new module. Add `spec-pin:` wires for the two
  wrappers and their two `S_` copies, and strip the module's twelve grandfathered `-- pin:` markers into a
  single wire for the bruhat `S_` file they all came from (the module is now **wired**, where it was tier-3
  unchecked).
- **verify**:
  * `python3 spec/check_port.py --force FLTForHuman/NumberTheory/AdelicLevel/Countability.lean` →
    **4 ok / 0 mismatch / 0 missing / 0 own**;
  * `python3 frontier.py --selfcheck` still PASSes, and the node is now genuinely in the names tier;
  * the read moves `needed` 838/344,897 → **836/344,831** and the shelf goes 61 / 16,105 → **64 / 17,200**
    (four rows in: the leaf is ported and three rows become ready).
- **status**: **resolved (2026-11-07, SET-AF18 §3.1)**. Recorded in `logs/frictions.md` as FR-0138.

## MD-005 — fifteen `ModularCurve` `SOURCES` rows name `PhiGen`/`ModularPolynomialData` nodes the port does not declare

- **module**: `FLTForHuman/ModularCurve/ModularEquation/Construction.lean` and its neighbours — the
  rows sit in the `SOURCES` list of the module that carries the phi construction.
- **metadata**: ten `Theorems/Thm_…` rows (and the `P2M/Sol/S_…` rows beside them) whose pin nodes no
  port declaration matches:
  `ModularCurve.ModularPolynomialData.evalSymm_of_irreducible`,
  `ModularCurve.ModularPolynomialData.transposeToAdjoin_monic_of_qExpansion`,
  `ModularCurve.PhiGen.evalSymm_of_coeff_evalAtJ_eq`, `ModularCurve.PhiGen.evalSymm_of_splits`,
  `ModularCurve.PhiGen.splits_of_coeff_evalAtJ_eq`, `ModularCurve.PhiGen.PhiGenDescends.c_eq_zero`,
  `ModularCurve.PhiGen.PhiGenDescends.c_top`, `ModularCurve.PhiGen.PhiGenDescends.poleOrderLE`,
  `ModularCurve.PhiGen.PhiGenDescends.sum_mul_jqN_pow_eq_zero`,
  `ModularCurve.PhiGen.exists_modularPolynomialData_coeff_eq`.
  The rows are **deliberate pin sides for a future promote** — the comments above them say so ("would
  verify the block's `c_top` etc. if a later topic promotes more of it") — not stale wires, and the
  mathematics is not in the port under another name (`twin_scan --node` reports `new` for each).
  **Five more rows of the same family were added on 2026-11-13** by the `jq refactor` commit
  (`656567c`) in the `ModularCurve/ModularEquation/Construction` `SOURCES` block —
  `ModularCurve.ModularPolynomialData.eq_all`, `ModularCurve.phiIrreducible_of_prime`,
  `ModularCurve.exists_phiIrreducible`, `ModularCurve.exists_phiIrreducible_of_finrank_eq` and
  `ModularCurve.phiIrreducible_all` (the `phiIrreducible` block's pin files, whose ported declarations
  the refactor renamed). They are the same class: a `Thm_` row for a node no port declaration carries.
  **The five are an interface change, not porting debt** — their mathematics is in the port under the
  refactored shapes (`PhiGen.phiIrreducible_of_splits`, `PhiGen.exists_phiIrreducible_evalSymm`,
  `ModularPolynomialData.subsingleton`); the pin shape, the port shape and the porting recipe are
  [../topics/TOPIC-interface-changes.md](../topics/TOPIC-interface-changes.md) **Entry 10**, with the
  shelf consequence in [../CARRY-FORWARD.md](../CARRY-FORWARD.md) § *The `phiIrreducible` block*. A
  planning read must treat these five as **ported**, not as a column to price.
- **symptom**: `frontier.py --selfcheck` fails its "source tier covered by name tier" line with these
  ten, and `frontier.py`'s source tier — which is a **ported** tier — therefore counts ten unported
  nodes as ported.
- **effect** (the D–S read, 2026-11-12, SET-AF47 §0): `needed [F terminal]` is unchanged
  (**712 / 299,802** — none of the ten is in the terminal mask) but the literal column reads
  724 / 303,267 instead of **733 / 306,724**, and the frontier reads 1,704 / 827,574 instead of
  **1,694 / 823,223**. A row whose premise were one of the ten would read ready falsely; on this read
  none is.
- **correction (the phi workstream's, not this column's)** — one of two, per node:
  (a) **promote** the declaration (the topic the row was listed for), or
  (b) **close the wire** by deleting its `Theorems/` row (the `S_` row still serves the private
  originals the checker's dotted fallback reads — the MD-001 distinction, so delete only the `Thm_`
  side, and only if no `S_`-side private declaration needs it).
  Do not "fix" it with a `decl_markers.tsv` row: there is no declaration to mark.
- **verify**: `python3 frontier.py --selfcheck` → PASSes; `python3 frontier.py --ds --ready
  --include-leaves` → `needed [literal]` **733 / 306,724** as a plain (uncorrected) read;
  `python3 spec/check_port.py --force FLTForHuman/ModularCurve/ModularEquation/Construction.lean` →
  unchanged.
- **status**: **open (recorded 2026-11-12, SET-AF47; extended to fifteen 2026-11-14, SET-AF63)**. The
  workaround for planning reads is `--unport` on each of the fifteen; the SET-AF47 brief's corrected
  column is that read. **The 2026-11-14 measurement (the D–S read, SET-AF63 §0) is the first on which
  the correction is not zero in `needed`**: un-porting all fifteen moves the terminal column by
  **+1 node / +75 lines** — `ModularCurve.ModularPolynomialData.eq_all` is in the terminal demand, the
  other fourteen are off-path — so on SET-AF63's opening tree the corrected read is
  **663 / 286,059** against the plain **662 / 285,984**; `needed [literal]` moves **+14 / +4,947**
  (675 / 289,684 → **689 / 294,631**) and the frontier **−8 / −3,568**
  (1,754 / 841,333 → **1,746 / 837,765**). The deltas are the tree-independent part; the column
  figures quoted here are SET-AF63's opening read.

## MD-006 — a name-tier shadow now *inflates* the frontier by 176 lines: `ValuationSubring.isIntegral_of_forall_mem`

- **module**: none — this one is created by two new modules (`AlgebraicCurve/RegularProlongationReducedPlace.lean`
  and `AlgebraicCurve/DeuringMultiplicity.lean`), which declare `AlgebraicCurve.RegularProlongation.ReducedPlace.isIntegral_of_forall_mem`
  and `…DeuringMultiplicity.isIntegral_of_forall_mem` (both transcriptions of the *same* pin `S_` declaration,
  the 1,083-line file's `:103`).
- **metadata**: the frontier's *name tier* maps the pin node **`ValuationSubring.isIntegral_of_forall_mem`**
  (176 silo) to those declarations by last name. `twin_scan --node ValuationSubring.isIntegral_of_forall_mem`
  → **`relative=1`** — same last name, **different statement**, so the pin node is *not* ported.
- **symptom**: `frontier.py --ds ... ` after SET-AF48+AF49 reads frontier **1,704 / 828,508**, while the four
  ported rows account for 2,956 lines: the extra **176** is this node. Every other cell closes exactly
  (`needed` 707 → 703 / 297,649 → 294,693, literal −2,956, ready 52 → 50 with −4 cut +2 entered, AC demand
  −4 nodes / −2,956 lines).
- **cause**: the FR-0047 limitation, seen from the other side. The known cases hid a *missing* node (a
  same-last-name declaration in another namespace made the node read ported); here it *adds* a node the port
  does not have. The direction changes which column moves — a hidden node inflates `needed`, an inflated one
  inflates the frontier and the `literal` count would too if the node were on the target closure (it is not).
- **effect**: benign on this read (`needed` is untouched, the node is off-path), but the frontier figure is
  176 lines too high and a future shelf that wanted that node would not show it. Nothing else moves.
- **correction**: two options, and the next scoping read does not need to wait for either —
  1. **read** with `--unport ValuationSubring.isIntegral_of_forall_mem` (alongside MD-005's ten), or
  2. **port the node** (176 silo, `ValuationSubring.isIntegral_of_forall_mem`) if a later story wants it —
     it is a valuation-subring integrality criterion, a plausible `FieldTheory/ValuationSubring*.lean` row.
  Do not rename the port's two copies to "free" the name: they are the pin's own declarations at the AC
  namespaces, and a rename is a statement-level change for a metadata artefact.
- **verify**: `python3 frontier.py --ds --ready --include-leaves --unport ValuationSubring.isIntegral_of_forall_mem`
  (plus MD-005's ten) → frontier **1,703 / 828,332**, i.e. 825,376 + the four rows' 2,956 exactly, one
  node and 176 lines below the uncorrected **1,704 / 828,508**;
  `python3 spec/check_port.py --force` on the two modules → unchanged (44 and 35 `ok`).
- **status**: **open (recorded 2026-11-12, SET-AF48 §6.2)**.

## MD-007 — the `NebentypusEigenbasis` invariance wire is in Reserve, so its node is ported without a declaration of that name

- **module**: `FLTForHuman/ModularForms/NebentypusEigenbasis.lean` (header wires) and
  `lean/Reserve/ModularForms/PortOwnedSpecPins.lean` (where those wires now sit).
- **metadata**: the two lines
  `spec-pin: Theorems/Thm_ModularForm_heckeU_add_smul_slash_heckeDiagMatrix_slash_of_mem_Gamma0.lean`
  and its `P2M/Sol/S_` file were moved out of the module header into the Reserve register, because
  the statement is now proved as `SSbasis.heckeTOne_slash` — for the diamond-twisted `T_p` — rather
  than under the pin's name and hypothesis shape (`topics/TOPIC-interface-changes.md` Entry 8).
- **symptom**: `frontier.py --selfcheck` reports
  `source node not covered by the name scan: ModularForm.heckeU_add_smul_slash_heckeDiagMatrix_slash_of_mem_Gamma0`.
  The source tier claims the node (a `spec-pin:` line anywhere under the port roots, `Reserve`
  included) and no port declaration carries that last name.
- **effect**: the node reads **ported**, which is the intent —
  `frontier.py --target ModularForm.heckeU_add_smul_slash_heckeDiagMatrix_slash_of_mem_Gamma0`
  prints `needed 0` and `target hops to F (shortest) 0   (target is ported)`. This is not a
  false-ported node of the MD-001 kind: the mathematics is in the port, under a spelling the name
  scan cannot match.
- **not a missing statement**: `twin_scan.py --node
  ModularForm.heckeU_add_smul_slash_heckeDiagMatrix_slash_of_mem_Gamma0` reads `new`, because it
  compares statements and the port's differs (operator `heckeTOne` instead of
  `U_p + ε(p) • (· ∣ diag)`, hypothesis `HasNebentypus` instead of the function-level law). The
  bridge is `SSbasis.coe_heckeTOne_nebentypus`, so the row must not be read as "mathematics
  absent".
- **correction**: none open. If the port ever wants the pin's name back, add a `CuspForm`-level
  wrapper stating the pin's form, wire it in the module header, and delete the two Reserve lines
  and this entry.
- **verification**: the two frontier commands above, and
  `python3 spec/check_port.py --force FLTForHuman/ModularForms/NebentypusEigenbasis.lean` — it
  stays `[ok]`, since all 50 of its matches come from the eigenbasis pin pair, not from this one.
- **status**: **open by design (recorded 2026-11-22)** — expected while the statement keeps the
  `heckeTOne` spelling; Entry 8 is the decision it records.

## Resolved / not metadata

* **FR-0044** (`--ready` blind to a prune-set premise): fixed in `frontier.py` on
  2026-10-27; the tool now withholds such rows and reports them.  Recorded in
  [../logs/frictions.md](../logs/frictions.md), not here — it was a tool bug, not tree
  metadata.
* **The FR-0047 name shadow** (`AlgebraicCurve.weilReciprocity` read ported because the ℙ¹
  node `RationalFunctionField.weilReciprocity` shares its last name): a frontier tier
  limitation, recorded in the frontier README's "Notes and limits" and in SET 6 §8.  It
  is not fixed by a header edit — the cure is to port the general node.  SET 7 defers the
  consumer and names the chain.

## MD-008 — a wired node whose declaration the port holds `private` (status: open, deferred to a refactor round)

**Module / registry.** `FLTForHuman/AlgebraicCurve/PrincipalDivisors/Transcendence.lean`, its header's
`spec-pin: P2M/Sol/S_AlgebraicCurve_Divisor_pushforwardNormFormula_of_finiteDimensional.lean` (line 43),
and the declaration `Divisor.pushforwardNormFormula_of_finiteDimensional` at line 359 — **`private`**.

**Symptom.** The node is ported (the statement is the pin's), the wire claims it, and the declaration is
invisible outside its module. A consumer that needs the *hypothesis-free* norm formula finds only
`Divisor.pushforwardNormFormula`, which demands `[HasPrincipalDivisors k L]` and
`[Algebra.IsSeparable (RatFunc k) L]` — hypotheses the caller does not have.

**Effect per tool.** `check_port` reads the module clean (it checks the module's declarations, and a
`private` declaration is simply not diffed). `frontier.py --selfcheck`'s name scan does not see a
`private` declaration, so the source tier claims a node the name tier cannot cover: the node reads as
ported by the wire while no declaration is reachable. `twin_scan.py --node
AlgebraicCurve.Divisor.pushforwardNormFormula_of_finiteDimensional` reports `twin-private`, which is the
distinguishing signal.

**Cost already paid.** SET-AF106C needed the formula in
`AlgebraicCurve/DivisorPlaceReduction.lean`'s `sum_restrict_eq_ord_norm` and carried its 12-line proof as
a local `have` (`AF106C-REPORT.md` §"friction"), because a `private` declaration is not importable
(the preamble's rule).

**Correction (the literal edit).** In `Transcendence.lean`, drop the `private` from
`pushforwardNormFormula_of_finiteDimensional` (public at the pin's name; it keeps its wire, so
`check_port` will diff it and reads `ok`), then delete SET-AF106C's local `have hformula` and import the
now-public row.

**Verification.** `check_port --force` on `Transcendence.lean` (its row set grows by one, `ok`),
`twin_scan --node` flips from `twin-private` to `twin-public`, and `DivisorPlaceReduction.lean` still
reads 26 ok with the `have` gone.

**Why deferred.** It is a hub edit (the module's dependents re-elaborate) and SET-AF106's wave had three
porters building against the tree; the cost is one word plus a cascade, and the register entry is the
work list for that module's next edit.

# WORKORDER-HDH1 — the three cone leaves: elliptic-point orders, place ramification, lattice scaling

**Status: wave 1, ready to dispatch (2026-12-06).** Read
[SET-HDH.md](SET-HDH.md) §1.3 and §4 for the schedule, and §3 for the reuse table.
This order and HDH2/HDH3 run concurrently and touch **disjoint files**; do not edit,
move or "tidy" any module outside the five listed in §3.

**Pin**: `~/proj/fermats-last-theorem` at `aa2d8b3` (public mirror
<https://github.com/anthropics/fermats-last-theorem/tree/aa2d8b3>).
**Port**: `~/proj/reasonix-sandbox/flt_for_human/lean` (mathlib `v4.34.0`).

## 1. Scope

Six pin nodes, each taken **whole** (every declaration the `S_` file makes), in five new
modules:

| node | pin `S_` (whole) | lines | decls | new module |
|---|---|---:|---:|---|
| `UpperHalfPlane.natCard_stabilizer_dvd_two_mul_of_meromorphicOrderAt_eq` | `P2M/Sol/S_UpperHalfPlane_natCard_stabilizer_dvd_two_mul_of_meromorphicOrderAt_eq.lean` | 243 | 21 | `ModularForms/Analytic/PointStabilizer.lean` |
| `AlgebraicCurve.Place.ramificationIndexAlong_eq_ord_sub_of_restrictAlong_eq_placeOfPoint` | `P2M/Sol/S_AlgebraicCurve_Place_ramificationIndexAlong_eq_ord_sub_of_restrictAlong_eq_placeOfPoint.lean` | 41 | 2 | `AlgebraicCurve/Place/PlaceOfPointRamification.lean` |
| `PeriodPair.g2_ofTau_and_g3_ofTau` | `P2M/Sol/S_PeriodPair_g2_ofTau_and_g3_ofTau.lean` | 47 | 4 | `Elliptic/PeriodPair/EisensteinBridge.lean` |
| `PeriodPair.weierstrassP_scale` | `P2M/Sol/S_PeriodPair_weierstrassP_scale.lean` | 22 | 1 | `Elliptic/PeriodPair/ScaleUnits.lean` |
| `PeriodPair.scale_lattice_eq_of_pow_four_eq_one_or_g2_eq_zero` | `P2M/Sol/S_PeriodPair_scale_lattice_eq_of_pow_four_eq_one_or_g2_eq_zero.lean` | 47 | 4 | `Elliptic/PeriodPair/ScaleUnits.lean` |
| `PeriodPair.sub_mem_lattice_or_add_mem_lattice_of_weierstrassP_eq` | `P2M/Sol/S_PeriodPair_sub_mem_lattice_or_add_mem_lattice_of_weierstrassP_eq.lean` | 43 | 1 | `Elliptic/PeriodPair/Separation.lean` |

**Not this order**: `/Elliptic/PeriodPair/{Lattice,Basic,Uniformization,JLine}.lean`,
`ModularCurve/` (except the two files in HDH2 and HDH3, which are other workers'),
`ModularForms/CohCarrier/` (HDH2's). Do not touch `ComplexPlaceDictionaryPoint.lean` or any
`ModularCurve` module — HDH3 and the existing CPD engine are live next door.

The mathematics: (i) the order of a meromorphic function on `ℍ` at a point `τ` is a multiple
of half the order of `τ`'s stabiliser in `Γ` — the elliptic-point counting that the
`two_mul_ramification` machinery consumes; (ii) at a place of `RatFunc K` lying over
`placeOfPoint a`, the ramification index of a rational map is the valuation of `X - a`;
(iii) `℘` and the Weierstrass invariants scale as `α⁻²`, `α⁻⁴`, `α⁻⁶`, the scale map is
injective on lattices unless the curve has `j = 0` or `j = 1728`, and `℘` separates points
up to sign.

## 2. Source, statement and wire

Statements are taken from the `Theorems/` wrapper, verbatim in binder spelling (the
checker diffs the wrapper's text, not the `S_` file's):

| node | wrapper | statement |
|---|---|---|
| `UpperHalfPlane.natCard_stabilizer_dvd_two_mul_of_meromorphicOrderAt_eq` | `Theorems/Thm_UpperHalfPlane_natCard_stabilizer_dvd_two_mul_of_meromorphicOrderAt_eq.lean` | `:8-12` |
| `AlgebraicCurve.Place.ramificationIndexAlong_eq_ord_sub_of_restrictAlong_eq_placeOfPoint` | `Theorems/Thm_AlgebraicCurve_Place_ramificationIndexAlong_eq_ord_sub_of_restrictAlong_eq_placeOfPoint.lean` | `:10-16` |
| `PeriodPair.g2_ofTau_and_g3_ofTau` | `Theorems/Thm_PeriodPair_g2_ofTau_and_g3_ofTau.lean` | `:8-10` |
| `PeriodPair.weierstrassP_scale` | `Theorems/Thm_PeriodPair_weierstrassP_scale.lean` | `:8-9` |
| `PeriodPair.scale_lattice_eq_of_pow_four_eq_one_or_g2_eq_zero` | `Theorems/Thm_PeriodPair_scale_lattice_eq_of_pow_four_eq_one_or_g2_eq_zero.lean` | `:8-10` |
| `PeriodPair.sub_mem_lattice_or_add_mem_lattice_of_weierstrassP_eq` | `Theorems/Thm_PeriodPair_sub_mem_lattice_or_add_mem_lattice_of_weierstrassP_eq.lean` | `:8-10` |

Each module's leading `/- … -/` block carries one `spec-pin:` line per pin source it
transcribes: the `S_` file **and** the `Them_`/`Thm_` wrapper (`Theorems/`). E.g.
`ModularForms/Analytic/PointStabilizer.lean`:

```
spec-pin: Theorems/Thm_UpperHalfPlane_natCard_stabilizer_dvd_two_mul_of_meromorphicOrderAt_eq.lean
spec-pin: P2M/Sol/S_UpperHalfPlane_natCard_stabilizer_dvd_two_mul_of_meromorphicOrderAt_eq.lean
```

No `spec/decl_markers.tsv` row: every declaration is the pin's at the pin's name. If you
must rename one, stop and report (§5.4).

## 3. Module plan, namespaces, declaration lists

Pin engine namespaces are kept with their pipeline labels dropped:
`UpperHalfPlane.StabilizerDvdTwoMulOrder`, `AlgebraicCurve.Place` (the pin nests it twice,
`…S_…AlgebraicCurve.AlgebraicCurve.Place` — flatten to one), `PeriodPair.EisensteinBridge`,
`PeriodPair.ScaleUnits`.

**`ModularForms/Analytic/PointStabilizer.lean`** — 21 declarations, in
`namespace UpperHalfPlane` / `namespace StabilizerDvdTwoMulOrder`,
`variable (Γ : Subgroup SL(2, ℤ))` per the pin, headline at
`UpperHalfPlane.natCard_stabilizer_dvd_two_mul_of_meromorphicOrderAt_eq` (the pin's
`solution`, `S_:238`). Rows: `coe_mul_GL`, `denom_mul_of_smul_eq`, `bottom_row_eq`, `chi`,
`chi_apply`, `eq_one_of_denom_eq_one`, `chi_injective`, `finite_stabilizer` (pin-private —
keep `private`), a `Fintype`/`Finite`-style instance at `S_:91` (keep `scoped` if the pin
has it `scoped`), `isCyclic_stabilizer`, `card_dvd_of_forall_chi_zpow_eq_one`,
`num_mul_denom_sub`, `det_coe_SL`, `moeb`, `coe_smul_eq_moeb`, `moeb_sub`,
`continuousAt_moeb`, `continuous_denom`, `chi_zpow_eq_one`, `main`. The port has
`ModularCurve.LevelN.FieldGalois.moeb` and `JSeparatesOrbits.natCard_stabilizer_{I,ρ,smul,
eq_two}` — read them; reuse only where the *statement text* you need is already the pin's
(the `moeb` row's binders differ, `moeb : (g : SL(2,ℤ)) (z : ℂ)`, so this one is likely a
transcription in your own namespace).

**`AlgebraicCurve/Place/PlaceOfPointRamification.lean`** — 2 declarations in
`namespace AlgebraicCurve.Place`: `solution_impl` (the pin's private helper, `S_:15`, 23
lines) and the headline (`S_:38`). Import `FLTForHuman.AlgebraicCurve.Defs.RestrictAlongAPI`
and `…Defs.RatFuncPlaces`; `RationalFunctionField.placeOfPoint`,
`Place.restrictAlong`, `Place.ord`, `Place.ramificationIndexAlong` are ported.

**`Elliptic/PeriodPair/EisensteinBridge.lean`** — 4 declarations:
`PeriodPair.EisensteinBridge.{G_ofTau_eq, g₂_ofTau, g₃_ofTau}` and the headline
`PeriodPair.g2_ofTau_and_g3_ofTau` (`S_:44`). `G_ofTau_eq` is a `port_advise` duplicate of
`ModularForm.Gamma0Separation.G_ofTau_eq` (HDH4, a parallel order) — **do not depend on
HDH4**; write the row here and note the duplication in your report. `ofTau` is
`Elliptic/PeriodPair/Basic.lean:139`.

**`Elliptic/PeriodPair/ScaleUnits.lean`** — 5 declarations:
`PeriodPair.ScaleUnits.{G_scale, g₂_scale, g₃_scale}` (the pin's copies, `S_:18/27/30`) and
the headline `PeriodPair.weierstrassP_scale` (`S_:12`), plus the headline
`PeriodPair.scale_lattice_eq_of_pow_four_eq_one_or_g2_eq_zero` (`S_:36`) — the two pin nodes
are two `S_` files but one subject (`scale`), so one module with both `spec-pin:` pairs.
`G_scale`/`g₂_scale`/`g₃_scale` are already public in `Elliptic/PeriodPair/Lattice.lean` at
`(L : PeriodPair) (α : ℂˣ)`; check the pin rows' text against them and **import rather than
redeclare** if they agree — the three pin copies exist only to make a statement text
available, and none of your declared rows mentions them by name. `scale` is
`Elliptic/PeriodPair/Basic.lean:161`; `PeriodPair.lattice`, `g₂`, `g₃` are there too.

**`Elliptic/PeriodPair/Separation.lean`** — 1 declaration, the headline
`PeriodPair.sub_mem_lattice_or_add_mem_lattice_of_weierstrassP_eq` (`S_:14`). The port has
`PeriodPair.isUniformization_toPoint` and `PeriodPair.discriminant_ne_zero`
(`Elliptic/PeriodPair/Uniformization.lean`, `…/Discriminant.lean`) — read them; the pin's
proof may reduce to one of them.

## 4. Route and risks

The route is **transcription**, not new mathematics: all six `S_` files are `Mathlib` +
`Definitions/` + the port's own engine. Read the pin's proof text; adapt only the API
names the port spells differently (mathlib `v4.34.0` vs the pin's `v4.33.1/mathlib
db584cd6`) — the drift table is
[../TOPIC-mathlib-drift.md](../TOPIC-mathlib-drift.md).

Stop-early list — send the manager a **one-line** blocker and continue on the rest:

* a `Theorems/` statement that cannot be matched, or a frozen name (§4 of the SET) that
  must move;
* a prerequisite that is not in the port (name it with its pin `:line`);
* an existing-module edit you believe is needed (it is not yours to make in this order —
  the only append in this order's gift is none; say so and stop);
* a declaration that cannot fit `-DmaxHeartbeats=200000` after the two `sorry`-stub probes
  of the playbook (§3.5): report *what* you stubbed, never a table of caps.

Deviation protocol: a statement that has to be respelled is a recorded `own:` row in
`spec/decl_markers.tsv` **only** if the manager approves it; do not write the row
yourself. A proof-side workaround is free.

## 5. Build discipline (copied, no exceptions)

> Edit loop `timeout 110 lake env lean -DautoImplicit=false -DmaxHeartbeats=200000 <file>`
> — the cap is **low on purpose**: a declaration that exceeds it has an
> instance-inference defect, and the low cap is what finds it. Never raise
> `maxHeartbeats`, never add a module `set_option maxHeartbeats`, and never measure a
> blow-up: the cap aborts it, the two `sorry`-stubs attribute it, and the fix is in the
> inference. **No command outlives two minutes, under any condition** — every `lake` and
> Lean invocation carries `timeout 110`, including the per-file `lake build`, which is
> serialized with `flock .lake/flt_build.lock` **run from `lean/`** (the lock lives in the lake tree and persists between calls; `/tmp` is tmpfs here and does not). **One module per command**: several modules
> are several invocations, one after another — never a loop of builds in one shell
> command, never several folded into one background job, and never a larger bound for one
> module than another. The cap is absolute because agents work in parallel: every second a
> command holds `flock` is a second the others cannot build. **Never a whole-tree
> `lake build`**: it does not fit the cap, so it is the user's action, not the agent's.

Also: `lake env lean` does not inherit the lakefile's `leanOptions`, so keep
`-DautoImplicit=false` on every edit-loop run; a stale `.olean` reads as a missing
declaration. Log long output to `lean/tmp/hdh1-*.log` and read the file.

## 6. Verification

1. each of the five files: edit loop silent, **zero warnings**;
2. `flock .lake/flt_build.lock timeout 110 lake build FLTForHuman.ModularForms.Analytic.PointStabilizer`
   (then `…AlgebraicCurve.Place.PlaceOfPointRamification`, `…Elliptic.PeriodPair.EisensteinBridge`,
   `…Elliptic.PeriodPair.ScaleUnits`, `…Elliptic.PeriodPair.Separation`) — one per command;
3. `python3 spec/check_port.py --force <module path>` per module — `0 mismatch / 0 missing`;
4. `#print axioms` on each of the six headlines (probe file under `lean/tmp/hdh1-axioms.lean`)
   — a subset of `[propext, Classical.choice, Quot.sound]`, no `sorryAx`;
5. `python3 ../tools/deps/dedup.py --module '*PointStabilizer*'` etc. — 0 clusters;
   `python3 ../tools/deps/move_dead.py --source <file> --dry-run` — 0 declarations;
6. no `sorry`/`admit`/`axiom`/`native_decide`; no `set_option maxHeartbeats`; no edit
   outside the five files; do not commit or push.

## 7. Report back

Per module: checker summary line, axioms line, the build log's last two lines, final line
count, declarations kept `private` and why, pin declarations skipped and why. Plus: the
pin rows you *imported* instead of transcribing (with the port path), any duplicated row
you wrote on purpose (`G_ofTau_eq`) and the statement-text difference that forced it, and
the one or two declarations that cost wall time with their measured behaviour.

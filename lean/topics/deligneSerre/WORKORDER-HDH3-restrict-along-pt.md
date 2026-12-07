# WORKORDER-HDH3 — the restricted place along a field inclusion, and along `q ↦ q^ℓ`

**Status: wave 1, ready to dispatch (2026-12-06).** Companions: [SET-HDH.md](SET-HDH.md)
§1.3, §3, §4. Runs concurrently with HDH1 and HDH2 on **disjoint files**: this order owns
exactly one new file and edits nothing else.

**Pin**: `~/proj/fermats-last-theorem` at `aa2d8b3` (public mirror
<https://github.com/anthropics/fermats-last-theorem/tree/aa2d8b3>).
**Port**: `~/proj/reasonix-sandbox/flt_for_human/lean` (mathlib `v4.34.0`).

## 1. Scope

Two pin nodes, each taken **whole**, in **one** new module
`lean/FLTForHuman/ModularCurve/RestrictAlongPt.lean` (398 pin lines, 30 declarations):

| node | pin `S_` | lines | decls | wrapper (`statement`) |
|---|---|---:|---:|---|
| `ModularCurve.ComplexPlaceDictionaryOf.restrictAlong_pt_eq_pt_of_le` | `P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_restrictAlong_pt_eq_pt_of_le.lean` | 95 | 9 | `Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_restrictAlong_pt_eq_pt_of_le.lean` `:12-20` |
| `ModularCurve.ComplexPlaceDictionaryOf.restrictAlong_pt_qExpand` | `P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_restrictAlong_pt_qExpand.lean` | 303 | 21 | `Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_restrictAlong_pt_qExpand.lean` `:12-24` |

They are one subject — how a place of a function field restricts along a map of function
fields — and the second is the `q ↦ q^ℓ` instance of the first with a ramification
computation attached, so they are one module with two headlines and one shared prelude:

* `restrictAlong_pt_eq_pt_of_le`: for `Γ' ≤ Γ`, `T ∈ Γ'`, a dictionary `D` for
  `(Γ, qExpFunctionFieldC ℚ Γ)` and `D'` for `(Γ', F₀')`, and an integral `ℂ`-algebra map `ι`
  of the base-changed fields that is the identity on `LaurentSeries ℂ`,
  `(D'.pt τ).restrictAlong ι hint = D.pt τ`.
* `restrictAlong_pt_qExpand`: for `T ∈ Γ`, `T ∈ Γ'`, `Γ' ≤ conjGL Γ (heckeDiagMatrix ℓ)`, a
  `β` realising `q ↦ q^ℓ` and integral,
  `(D'.pt τ).restrictAlong β hβ = D.pt (heckeDiagMatrix ℓ • τ)` **and**
  `D'.ramification τ * (D'.pt τ).ramificationIndexAlong β = D.ramification (heckeDiagMatrix ℓ • τ)`.

**Not this order**: `ModularCurve/ComplexPlaceDictionary*.lean`, `…/XH/*`,
`ModularForms/*`, `AlgebraicCurve/*`. Do not edit any existing module.

## 2. Source, wire, namespaces

Wire (both pin files, `S_` + wrapper — four lines in the leading `/- … -/` block):

```
spec-pin: Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_restrictAlong_pt_eq_pt_of_le.lean
spec-pin: P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_restrictAlong_pt_eq_pt_of_le.lean
spec-pin: Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_restrictAlong_pt_qExpand.lean
spec-pin: P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_restrictAlong_pt_qExpand.lean
```

**Namespaces: keep the pin's two**, `ModularCurve.RestrictAlongPtOfLe` and
`ModularCurve.RestrictAlongPtQExpand` (they are subject names, not pipeline labels), with
the two headlines at their wrapper names in
`ModularCurve.ComplexPlaceDictionaryOf`. This is load-bearing, not cosmetic: the two files
each declare `restrict`, `coe_restrict`, `mem_restrictAlong_iff`, `coe_eq_zero_iff`,
`eventually_ne_zero`, `isBoundedUnder_congr`, `one_mem_strictPeriods`, `map_coe_nhdsNE` /
`eventually_nhdsNE_coe_iff`.

> **Post-landing correction (manager, 2026-12-06).** This order claimed the two `restrict`
> rows *differ*; the landed worker checked the pin and they do not — both take
> `[Γ'.HasDetPlusMinusOne]` and are textually identical, with `coe_restrict` following.
> The two namespaces are still right, because `coe_eq_zero_iff` and `eventually_ne_zero`
> really are stated over different carriers (`SL(2, ℤ)` vs `GL (Fin 2) ℝ`). The identical
> trio (`restrict`, `coe_restrict`, `isBoundedUnder_congr`, 13 lines / 2 `dedup` clusters) is
> the pin's own duplication and is left standing for the set's refactor round. They cannot
share one name; the pin's two namespaces are the honest split. Declaring either one in
`ModularCurve.ComplexPlaceDictionaryOf` would also collide with the existing public
`ModularCurve.ComplexPlaceDictionaryOf.restrict` (`ComplexPlaceDictionaryPoint.lean:209`,
the `FunLike` form) and with `complexPlaceDictionaryOf`, both imported here.

## 3. Declaration lists

`ModularCurve.RestrictAlongPtOfLe` (file 1, 9 rows, pin lines in parentheses):
`restrict` (22), `coe_restrict` (28), `map_le_of_le` (32), `coe_eq_zero_iff` (36),
`eventually_ne_zero` (43), `mem_restrictAlong_iff` (50), `isBoundedUnder_congr` (55),
`realizeOf_eventuallyEq_realizeOf_of_le` (59), then `solution` (81) = the headline
`ModularCurve.ComplexPlaceDictionaryOf.restrictAlong_pt_eq_pt_of_le`.

`ModularCurve.RestrictAlongPtQExpand` (file 2, 21 rows):
`restrict` (21), `coe_restrict` (27), `coe_le_conj_of_le_conjGL` (31), `shift` (41),
`shift_apply` (47), `one_mem_strictPeriods` (55), `qParam_heckeDiag_smul` (60),
`shiftCoeff` (69), `hasSum_shift` (72), `qExpansion_shift_coeff` (100),
`coe_qExpansion_shift` (108), `coe_eq_zero_iff` (141), `eventually_ne_zero` (148),
`map_heckeDiag_smul_nhdsNE` (157), `map_coe_nhdsNE` (161), `eventually_nhdsNE_coe_iff`
(169), `isBoundedUnder_congr` (174), `mem_restrictAlong_iff` (178), `exists_presentation`
(183), `realizeOf_qExpand_eventuallyEq` (207), then `solution` (242) = the headline
`ModularCurve.ComplexPlaceDictionaryOf.restrictAlong_pt_qExpand`.

## 4. What the port already has — import, do not re-derive

`port_advise` on these two nodes reports **13 declarations with an existing statement**,
of which the load-bearing ones:

| pin row | port copy | verdict |
|---|---|---|
| `mem_restrictAlong_iff` | `AlgebraicCurve.Place.mem_restrictAlong_iff` (`AlgebraicCurve/Defs/RestrictAlongAPI.lean:28`) | `Iff.rfl`; the pin writes `x`, the port `f`, and the pin inlines the section variables — the checker's binder-position normalisation accepts it. **Import; do not write a 12th copy** |
| `qParam_heckeDiag_smul` | `CuspForm.LiNormSq.qParam_heckeDiag_smul` (`ModularForms/Analytic/NormSqPow.lean:…`) | byte-identical; import |
| `one_mem_strictPeriods` | `ModularCurve.JOneES.JOneESNorm.one_mem_strictPeriods` (`ModularCurve/X1/FunctionField.lean`), `IntegralGammaAux.one_mem_strictPeriods` (`Analytic/JqModCIntegral.lean`) | byte-identical text; import. Do **not** re-declare `one_mem_strictPeriods` in `RestrictAlongPtQExpand` unless a declared row's statement needs that exact spelling |
| `coe_eq_zero_iff`, `eventually_ne_zero` | `ModularCurve.PlaceDictionaryAction.{coe_eq_zero_iff, eventually_ne_zero}` (`ComplexPlaceDictionaryAction.lean`) | the pin's copies are stated for `Subgroup (GL (Fin 2) ℝ)` / `Subgroup SL(2,ℤ)` in one file and the port's differ in the carrier — read both; reuse where the text agrees, otherwise transcribe in the local namespace |
| `map_coe_nhdsNE`, `eventually_nhdsNE_coe_iff` | `ModularCurve.GAGAMeroFun.{map_coe_nhdsNE, eventually_nhdsNE_coe_iff}` (`ModularForms/MeromorphicQuotient.lean`) | same caveat |
| `restrict`, `coe_restrict`, `shift`, `restrict` | nothing importable at these statements; `ModularCurve.IntegralGammaAux.restrict` (`Analytic/JqModCIntegral.lean`) and `ModularCurve.ComplexPlaceDictionaryOf.restrict` are *other* statements | transcribe in the local namespace |
| `realizeOf`, `realizeOf_eq_div`, `ComplexPlaceDictionaryOf`, `laurentBaseChange`, `qExpand`, `qExpansion` | `ModularCurve/ComplexPlaceDictionaryOf.lean`, `ComplexPlaceDictionaryPoint.lean`, `Defs/Laurent.lean` | import |
| `exists_modularForm_mul_qExpansion_eq_of_mem_laurentBaseChange_qExpFunctionFieldC_of_T_mem` | ported (it is in F) | import |
| `UpperHalfPlane.meromorphicOrderAt_comp_smul`, `…det_heckeDiagMatrix_pos`, `Place.ord_restrictAlong`, `…ord_coe_irreducible`, `…restrictAlong` | ported | import |

Because the checker only diffs the declarations **your module makes**, an imported row
costs nothing and a re-declared row must match the pin's text exactly. So the rule is:
**import everything on the reuse list; transcribe the rest at the pin's text.**

## 5. Route and risks

The route is transcription. The engine is `exists_presentation` /
`realizeOf_qExpand_eventuallyEq` (207–242): the pin builds `g, h` from a presentation of `x`
and compares the two realisations along `q ↦ q^ℓ` through `hasSum_shift` and
`qExpansion_shift_coeff`. Read `S_:69-140` carefully before writing anything — that block
(`shiftCoeff`, `hasSum_shift`, `qExpansion_shift_coeff`, `coe_qExpansion_shift`) is the only
place where the mathematics is not bookkeeping, and all four rows are new.

Stop-early list — one-line message to the manager, then continue on the rest:

* a wrapper statement you cannot match, or a frozen name (SET-HDH §4) that must move;
* an unported prerequisite (name it with its pin `:line`);
* an existing-module edit that you believe is needed — say so and stop;
* a declaration that will not fit `-DmaxHeartbeats=200000` after the playbook's two
  `sorry`-stub probes. Report what you stubbed; never a table of caps.

A proof-side workaround is free. A statement-level change is the manager's call: report it,
do not make it.

## 6. Build discipline (copied, no exceptions)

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

Two other workers are building in this tree now (HDH1, HDH2). Log long output to
`lean/tmp/hdh3-*.log` and read the file, never a live stream.

## 7. Verification

1. `timeout 110 lake env lean -DautoImplicit=false -DmaxHeartbeats=200000 lean/FLTForHuman/ModularCurve/RestrictAlongPt.lean`
   — silent, zero warnings;
2. `flock .lake/flt_build.lock timeout 110 lake build FLTForHuman.ModularCurve.RestrictAlongPt`
   — one command, after the edit loop closes;
3. `python3 spec/check_port.py --force FLTForHuman/ModularCurve/RestrictAlongPt.lean` —
   `0 mismatch / 0 missing` over both wires;
4. `#print axioms` on both headlines (probe `lean/tmp/hdh3-axioms.lean`) — a subset of
   `[propext, Classical.choice, Quot.sound]`, no `sorryAx`;
5. `python3 ../tools/deps/dedup.py --module '*RestrictAlongPt*'` — 0 clusters;
   `python3 ../tools/deps/move_dead.py --source lean/FLTForHuman/ModularCurve/RestrictAlongPt.lean --dry-run`
   — 0 declarations;
6. no `sorry`/`admit`/`axiom`/`native_decide`; no `set_option maxHeartbeats`; no file
   other than `ModularCurve/RestrictAlongPt.lean` (plus your own `lean/tmp/` logs and
   probes); no commit, no push.

## 8. Report back

The checker summary line (both wires), the axioms line, the build log's last two lines, the
final line count, the rows you imported instead of transcribing (with the port path), the
declarations kept `private` and why, and the one or two steps that cost wall time —
`exists_presentation` and `realizeOf_qExpand_eventuallyEq` are the expected pair, with the
second part of the `qExpand` headline (the ramification equality) the likely surprise.

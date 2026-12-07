# WORKORDER-HDH2 — division values and the `Γ_H(M) ∩ Γ₀(Mℓ)` dictionary

**Status: wave 1, ready to dispatch (2026-12-06).** Companions: [SET-HDH.md](SET-HDH.md)
§1.3, §3, §4. Runs concurrently with HDH1 and HDH3 on **disjoint files**.

**Pin**: `~/proj/fermats-last-theorem` at `aa2d8b3` (public mirror
<https://github.com/anthropics/fermats-last-theorem/tree/aa2d8b3>).
**Port**: `~/proj/reasonix-sandbox/flt_for_human/lean` (mathlib `v4.34.0`).

## 1. Scope

Three pin nodes, each taken **whole**:

| node | pin `S_` | lines | decls | module |
|---|---|---:|---:|---|
| `CohCarrier.exists_mem_GammaH_smul_eq_of_forall_sum_weierstrassP_pow_eq` | `P2M/Sol/S_CohCarrier_exists_mem_GammaH_smul_eq_of_forall_sum_weierstrassP_pow_eq.lean` | 347 | 17 | **new** `ModularForms/CohCarrier/DivisionValues.lean` |
| `CohCarrier.gammaH_inf_gamma0_mul_eq_gammaH_comap_unitsMap` | `P2M/Sol/S_CohCarrier_gammaH_inf_gamma0_mul_eq_gammaH_comap_unitsMap.lean` | 35 | 1 | **append** `ModularForms/CohCarrier/GammaHAlgebra.lean` |
| `ModularCurve.xHTopFunctionFieldC_mul_eq_xHFunctionField_comap_unitsMap` | `P2M/Sol/S_ModularCurve_xHTopFunctionFieldC_mul_eq_xHFunctionField_comap_unitsMap.lean` | 17 | 1 | **new** `ModularCurve/XH/FunctionFieldComap.lean` |

**Not this order**: `ModularForms/CohCarrier/{Fricke,CommTriplet,DiamondDivisorSum,HeckeData,
Inst,TorsionOrbit,CharInvolution}.lean`, `ModularForms/CohCarrier/Engine/`, anything under
`ModularCurve/` except the one new `XH/FunctionFieldComap.lean`, and every module that
`GammaHAlgebra.lean` imports. In particular **do not edit `ModularCurve/XH/FunctionField.lean`**
— it is a 54-module hub (≈439 s cascade) and the comparison lemma goes in the sibling
module by design (SET-HDH §6, risk 5).

The mathematics: (i) if two `Γ_H(N)`-orbits of `ℍ` have the same power sums of the division
values `℘(h/N)` (up to the `j = 0`, `j = 1728` degeneracies `d`), then the points are in the
same `Γ_H(N)`-orbit — this is the separation of orbits by division values that
`pt_eq_pt_iff_gammaH` consumes; (ii) `Γ_H(M) ∩ Γ₀(Mℓ) = Γ_{H.comap unitsMap}(Mℓ)`; (iii) the
`q`-expansion field of the left side equals that of the right.

## 2. Source, statements, wire

Statements are the wrappers' text, verbatim:

| node | wrapper | statement |
|---|---|---|
| `CohCarrier.exists_mem_GammaH_smul_eq_of_forall_sum_weierstrassP_pow_eq` | `Theorems/Thm_CohCarrier_exists_mem_GammaH_smul_eq_of_forall_sum_weierstrassP_pow_eq.lean` | `:11-20`: `(N) [NeZero N] (H) [Fintype H] (τ) (γ₀) (hγ₀) (d) (hd : d = 1 ∨ (d = 2 ∧ g₃ = 0) ∨ (d = 3 ∧ g₂ = 0)) (hsum : ∀ j, 0 < j → ∑ h : H, ℘(…) ^ (d*j) = ∑ h : H, ℘(…) ^ (d*j)) : ∃ γ ∈ GammaH N H, γ • τ = γ₀ • τ` |
| `CohCarrier.gammaH_inf_gamma0_mul_eq_gammaH_comap_unitsMap` | `Theorems/Thm_CohCarrier_gammaH_inf_gamma0_mul_eq_gammaH_comap_unitsMap.lean` | `:10-13` |
| `ModularCurve.xHTopFunctionFieldC_mul_eq_xHFunctionField_comap_unitsMap` | `Theorems/Thm_ModularCurve_xHTopFunctionFieldC_mul_eq_xHFunctionField_comap_unitsMap.lean` | `:10-13` |

Wire for the new modules (two lines each, `S_` + wrapper):

```
spec-pin: Theorems/Thm_CohCarrier_exists_mem_GammaH_smul_eq_of_forall_sum_weierstrassP_pow_eq.lean
spec-pin: P2M/Sol/S_CohCarrier_exists_mem_GammaH_smul_eq_of_forall_sum_weierstrassP_pow_eq.lean
```

```
spec-pin: Theorems/Thm_ModularCurve_xHTopFunctionFieldC_mul_eq_xHFunctionField_comap_unitsMap.lean
spec-pin: P2M/Sol/S_ModularCurve_xHTopFunctionFieldC_mul_eq_xHFunctionField_comap_unitsMap.lean
```

For the append, add the same two lines to `GammaHAlgebra.lean`'s existing leading block,
in its existing indentation style (`  spec-pin: …`), and extend the header prose by one
bullet stating the new headline and its `S_` source.

## 3. Module plan and declaration lists

**`ModularForms/CohCarrier/DivisionValues.lean`** — 17 declarations in
`namespace CohCarrier` / `namespace DivisionValuesCore` (the pin's subject label with its
pipeline wrapper dropped), headline `CohCarrier.exists_mem_GammaH_smul_eq_of_forall_sum_weierstrassP_pow_eq`
(the pin's `solution`, `S_:271`). Rows, in pin order:
`multiset_eq_of_forall_sum_pow_eq` (`S_:23`, 22 lines), `int_indep`, `mem_ofTau_lattice`,
`mem_scale_lattice`, `weierstrassP_congr`, `div_notMem`, `finish` (`S_:107`, 84 lines — the
one heavy proof), `rho`, `rho_prim`, `rho_cube`, `rho_six`, `rho_sq_add`,
`mul_conj_eq_one_of_norm`, `rho_conj`, `rho_ne_zero`, `exists_unit` (`S_:219`, 52 lines).

Reuse, do not re-derive:
* `Polynomial.eq_of_forall_sum_roots_pow_eq`
  (`FLTForHuman/RingTheory/Polynomial/RootsPowerSum.lean`) is the port's general form of
  the pin's `multiset_eq_of_forall_sum_pow_eq`; read both texts and either import it and
  keep only the multiset wrapper, or transcribe the pin's row if the text differs.
* `EIS2K1.weierstrassP_congr` (`Elliptic/PeriodPair/InvariantsTorsion.lean`) is the
  `weierstrassP_congr` row (binder-spelling variant).
* `PeriodPair.mem_scale_lattice`, `PeriodPair.lattice`, `PeriodPair.ofTau_*` are ported
  (`Elliptic/PeriodPair/Lattice.lean`, `…/Basic.lean`).
* `CohCarrier.GammaH`, `mem_GammaH_iff`, `gamma0Units`, `val_gamma0Units`
  (`ModularForms/Defs/GammaH.lean`, re-exported at `CohCarrier`).

The proof is new mathematics only in the `finish`/`exists_unit` step (the `ρ` of the
division values is a root of a `ℂ`-polynomial of degree `≤ #H` and is fixed by `γ₀`); the
rest transcribes.

**`ModularForms/CohCarrier/GammaHAlgebra.lean` (append)** — one declaration,
`CohCarrier.gammaH_inf_gamma0_mul_eq_gammaH_comap_unitsMap`, in `namespace CohCarrier`,
placed in the module's existing subject order (after the `Γ_H` index facts, before the
double-coset block; state where you put it in your report). The pin's proof is 35 lines and
transcribes: `Subgroup.mem_inf`, `mem_GammaH_iff`, `Subgroup.mem_comap`,
`ZMod.unitsMap_val`, `val_gamma0Units`, `ZMod.cast_intCast (dvd_mul_right M ℓ)`, and
`Int.natCast_dvd_natCast.mpr (dvd_mul_right M ℓ)`. All of these are mathlib or ported; the
only trap is `ZMod.unitsMap_val`'s `v4.34.0` spelling — check with `#check` before
committing to a name. **This file is imported by 20 modules (≈181 s cascade)**: build it
once, at the end, and expect the build to take the cascade — do not rebuild it twice.

**`ModularCurve/XH/FunctionFieldComap.lean`** (new, small) — one declaration,
`ModularCurve.xHTopFunctionFieldC_mul_eq_xHFunctionField_comap_unitsMap`, in
`namespace ModularCurve`. The pin's proof is three lines: `show` the two spellings of
`qExpFunctionFieldC`, then `rw [CohCarrier.gammaH_inf_gamma0_mul_eq_gammaH_comap_unitsMap]`.
Imports: `FLTForHuman.ModularCurve.XH.FunctionField` (for `xHTopFunctionFieldC`,
`xHFunctionField`, `qExpFunctionFieldC`) and
`FLTForHuman.ModularForms.CohCarrier.GammaHAlgebra` (the HDH2 append). Header states that
the comparison lives beside, not inside, `XH/FunctionField.lean`, and why (the hub's
cascade; SET-HDH §6 risk 5 is the record — do **not** cite the SET in the source, write the
mathematical reason: "the identification with the `unitsMap`-comap quotient is a statement
about the level dictionary, not about the field's construction").

## 4. Route and risks

Transcription with two shape risks:

1. **`Fintype H` vs `Finite H`** — the wrapper writes `[Fintype H]`; keep it, and if the
   proof needs `Fintype` for a `Finset.univ` sum, supply `Fintype.ofFinite` locally rather
   than changing the binder.
2. **`ZMod` coercion chains** — `((((h : (ZMod N)ˣ) : ZMod N).val : ℂ) / N)` must be
   transcribed literally. If a `rw` reports no progress on such a term, prove the
   monomorphic coercion helper once (`private`) rather than restructuring the statement.
3. **`gamma0Units` in HDH2's own namespace** — write `CohCarrier.gamma0Units`, qualified:
   `private` is not dot-accessible across namespaces.

Stop-early list — one-line message to the manager, then continue on the rest:

* a wrapper statement you cannot match, or a frozen name (SET-HDH §4) that must move;
* an unported prerequisite (name it with its pin `:line`);
* a needed edit to `ModularCurve/XH/FunctionField.lean`, `ModularForms/Defs/GammaH.lean`, or
  any module outside the three of §3 — say so and stop; do not make it;
* a declaration that will not fit `-DmaxHeartbeats=200000` after the playbook's two
  `sorry`-stub probes. Report what you stubbed; never a table of caps.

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

Two workers are building in the same tree right now (HDH1, HDH3). Hold `flock` for one
module, release, and let them in. Log long output to `lean/tmp/hdh2-*.log`.

## 6. Verification

1. edit loop on each of the three files — silent, zero warnings;
2. `flock .lake/flt_build.lock timeout 110 lake build FLTForHuman.ModularForms.CohCarrier.DivisionValues`;
   then `…ModularForms.CohCarrier.GammaHAlgebra`; then `…ModularCurve.XH.FunctionFieldComap`
   — three separate commands, in that order;
3. `python3 spec/check_port.py --force <module>` per module — `0 mismatch / 0 missing`
   (the appended module now makes one more declaration than its stored verdict knows;
   `--force` is required);
4. `#print axioms` on the three headlines — a subset of
   `[propext, Classical.choice, Quot.sound]`, no `sorryAx`;
5. `python3 ../tools/deps/dedup.py --module '*DivisionValues*'` / `*FunctionFieldComap*` — 0 clusters;
   `python3 ../tools/deps/move_dead.py --source <file> --target <scratch>/Dead.lean --select dead --dry-run` — 0 declarations;
6. no `sorry`/`admit`/`axiom`/`native_decide`; no `set_option maxHeartbeats`; nothing
   outside the three files (plus your own log and probe files under `lean/tmp/`);
   no commit, no push.

## 7. Report back

Per module: checker summary, axioms line, build log's last two lines, line count,
declarations kept `private` and why, rows imported rather than transcribed (with the port
path), and the exact place the append landed in `GammaHAlgebra.lean`. Name the one or two
declarations that cost wall time and what the cost was (`finish` and `exists_unit` are the
expected pair).

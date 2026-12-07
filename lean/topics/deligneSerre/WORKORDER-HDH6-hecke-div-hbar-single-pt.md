# WORKORDER-HDH6 — the target: `heckeDivHBar` on a single point divisor

**Status: wave 3 (dispatch only after HDH1–HDH5 have landed and been reviewed).**
This order delivers the set's headline. Companions: [SET-HDH.md](SET-HDH.md) §1.3, §3,
§4, §6.

**Pin**: `~/proj/fermats-last-theorem` at `aa2d8b3` (public mirror
<https://github.com/anthropics/fermats-last-theorem/tree/aa2d8b3>).
**Port**: `~/proj/reasonix-sandbox/flt_for_human/lean` (mathlib `v4.34.0`).

## 1. Scope

Two pin nodes, each taken **whole**, in **two** new modules (1,422 pin lines, 124
declarations):

| node | pin `S_` | lines | decls | wrapper (`statement`) | module |
|---|---|---:|---:|---|---|
| `ModularCurve.ComplexPlaceDictionaryOf.pt_eq_pt_iff_gammaH` | `S_ModularCurve_ComplexPlaceDictionaryOf_pt_eq_pt_iff_gammaH` | 207 | 16 | `:12-16` | `ModularCurve/ComplexPlaceDictionaryOrbit.lean` |
| `ModularCurve.ComplexPlaceDictionaryOf.heckeDivHBar_single_pt` | `S_ModularCurve_ComplexPlaceDictionaryOf_heckeDivHBar_single_pt` | 1,215 | 108 | `:18-33` | `ModularCurve/HeckeDivHBarSinglePt.lean` |

The statements, verbatim from the wrappers (the checker's authority):

```
theorem ModularCurve.ComplexPlaceDictionaryOf.pt_eq_pt_iff_gammaH (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ)
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (ModularCurve.xHFunctionField M H))
    (τ τ' : UpperHalfPlane) :
    D.pt τ = D.pt τ' ↔ ∃ γ ∈ CohCarrier.GammaH M H, γ • τ = τ'
```
```
theorem ModularCurve.ComplexPlaceDictionaryOf.heckeDivHBar_single_pt
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (ModularCurve.xHFunctionField M H))
    (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (h0 : ModularCurve.HeckeBetaHDefined M H ℓ)
    (hα : ModularCurve.HeckeAlphaHBarIntegral ℂ M H ℓ) (hβ : ModularCurve.HeckeBetaHBarIntegral ℂ M H ℓ)
    [AlgebraicCurve.HasPrincipalDivisors ℂ
      (ModularCurve.laurentBaseChange ℂ (ModularCurve.xHTopFunctionFieldC ℚ M H (M * ℓ)))]
    (τ : UpperHalfPlane) :
    (∀ (hℓM : ¬ ℓ ∣ M) (ρ : CongruenceSubgroup.Gamma0 M), (((ρ : SL(2, ℤ)) 1 1 : ℤ) : ZMod M) = ℓ →
      ModularCurve.heckeDivHBar hα hβ (Finsupp.single (D.pt τ) 1) =
        ∑ j ∈ Finset.range ℓ, Finsupp.single (D.pt (ModularForm.heckeMatrix ℓ j • τ)) 1 +
          Finsupp.single (D.pt (((Matrix.SpecialLinearGroup.mapGL ℝ (ρ : SL(2, ℤ)) : GL (Fin 2) ℝ) *
            ModularForm.heckeDiagMatrix ℓ) • τ)) 1) ∧
    (ℓ ∣ M →
      ModularCurve.heckeDivHBar hα hβ (Finsupp.single (D.pt τ) 1) =
        ∑ j ∈ Finset.range ℓ, Finsupp.single (D.pt (ModularForm.heckeMatrix ℓ j • τ)) 1)
```

**Not this order**: everything imported. Do not edit `ModularCurve/XH/HeckeOperator.lean`,
`ComplexPlaceDictionary*.lean`, or any wave-1/2 module — if one of them will not serve,
stop and report.

## 2. Source, wire, namespaces

Wire:

```
spec-pin: Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_pt_eq_pt_iff_gammaH.lean
spec-pin: P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_pt_eq_pt_iff_gammaH.lean
```
```
spec-pin: Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_heckeDivHBar_single_pt.lean
spec-pin: P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_heckeDivHBar_single_pt.lean
```

Namespaces: `ModularCurve.ComplexPlaceDictionaryOfOrbitH` (the pin's subject label; keep)
and `ModularCurve.HeckeDivHBarSinglePt` (keep), with the two headlines at their wrapper
names in `ModularCurve.ComplexPlaceDictionaryOf`. The pin's file wraps three nested
namespaces (`…CohCarrier.ModularCurve.HeckeDivHBarSinglePt`, plus a bare `ModularCurve`
block); flatten them to `ModularCurve.HeckeDivHBarSinglePt` and `ModularCurve`, noting the
flattening in the header prose. Do **not** put the engine's `restrict`/`qL`/`CF`/`le_SL`
in `ModularCurve.ComplexPlaceDictionaryOf` itself — `ComplexPlaceDictionaryPoint.lean` and
HDH5's `RamEqCard` already own those last names there.

## 3. Module plan, order and declaration lists

Work in this order.

### 3.1 `ModularCurve/ComplexPlaceDictionaryOrbit.lean` — 207 lines, 16 rows

`ModularCurve.ComplexPlaceDictionaryOfOrbitH`: `qL` (25, abbrev), `one_mem_strictPeriods`
(28), `map_coe_nhdsNE` (33), `continuous_coe` (46), `coe_eq_zero_iff` (49),
`ne_zero_of_apply_ne_zero` (55), `eventually_ne_zero` (60), `qL_ne_zero` (67),
`exists_normalised_pair` (75), `quot` (104, def), `quot_mul_eq` (107),
`realizeOf_quot_eq` (111), `isBoundedUnder_realizeOf_quot` (117),
`not_isBoundedUnder_realizeOf_quot` (136), `pt_ne_pt_of_forall_smul_ne` (164), then the
headline `ModularCurve.ComplexPlaceDictionaryOf.pt_eq_pt_iff_gammaH` (the pin's `solution`,
`:196`).

Import and reuse (all ported): `ModularCurve.realizeOf_eq_div`,
`ModularCurve.qExpansion_div_mem_laurentBaseChange_xHFunctionField`,
`ModularForm.exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne` (**HDH4**),
`ModularCurve.ComplexPlaceDictionaryOf.exists_pt_eq_of_mem`
(`ComplexPlaceDictionaryPoint.lean` — read its leading block: it is the model for this
module's engine, and its `qL`, `continuous_coe`, `qL_ne_zero`, `coe_eq_zero_iff`,
`eventually_ne_zero`, `one_mem_strictPeriods` are *different* statements from the ones
here, so yours go in `ComplexPlaceDictionaryOfOrbitH`), and
`ModularCurve.PlaceDictionaryAction.{map_coe_nhdsNE, eventually_nhdsNE_coe_iff,
coe_eq_zero_iff, eventually_ne_zero, meromorphicOrderAt_*}`
(`ComplexPlaceDictionaryAction.lean`) — the pin re-derives that block a third time; import
it where the texts agree and transcribe only what differs. Report which.

### 3.2 `ModularCurve/HeckeDivHBarSinglePt.lean` — 1,215 lines, 108 rows

`ModularCurve.HeckeDivHBarSinglePt`, in pin order, in four blocks (the pin's own section
split, which is by subject and worth keeping):

1. **`ModularCurve.GammaHConjGL`** (51–96): `lowerConj` (51, def), the four
   `lowerConj_apply_*` (62/65/68/71), `heckeDiag_mul` (74), and
   `CohCarrier.GammaH_inf_Gamma0_le_conjGL` (96). New mathematics (the `ℓ`-conjugated lower
   row); read the proof text, it is matrix bookkeeping.
2. **`CardStabilizerEqCardFilter`** (140–241): `card_stabilizer_eq_card_filter_mul`.
   This is the orbit-count computation on `Finset.range ℓ`; it consumes HDH5's group
   counting and HDH4/HDH5's orbit separation.
3. **The engine** (241–1093), ~75 rows: `hℓ0`, `hℓ0'`, `mem_GammaH_of_apply_11_eq_one`,
   `Tpow`, `coe_Tpow`, `exists_bezout`, `bez`, `bez_spec`, `gInfMat`, `det_gInfMat`,
   `gInf`, `coe_gInf`, `gPrimeMat`, `det_gPrimeMat`, `gPrime`, `coe_gPrime`, `rep`,
   `idxSet`, `some_mem_idxSet`, `none_mem_idxSet`, `mem_idxSet_iff`, `mem_upper_iff`,
   `SL_mul_apply01`, `SL_inv_apply`, `T_zpow_apply`, `gInf_apply`, `gPrime_apply`,
   `gPrime_apply_11_mod`, `not_dvd_apply00`, `bez2_ne_zero`, `cover`, `disjoint`,
   `conjUpperMat_mem_top`, `up`, `coe_up`, `conjUpperMat_apply`, `up_bijective`,
   `heckeDiag_smul_heckeMatrix_zero`, `heckeMatrix_zero_smul_heckeDiag`,
   `heckeDiag_smul_heckeMatrix`, `coe_sl_smul`, `sl_denom_ne_zero`, `conjUpperMat_smul`,
   `heckeDiag_smul_gPrime_smul`, `upper_smul`, `top_smul`, `card_stabilizer_up`,
   `mem_restrictAlong_iff`, `comp_aeval_toRingHom`, `aeval_mem_of_mem`,
   `jq_mem_qExpFunctionFieldC`, `le_SL`, `restrict`, `coe_restrict`, `GΔ`, `HΔ`,
   `coe_GΔ`, `coe_HΔ`, `HΔ_apply_ne_zero`, `qL`, `one_mem_strictPeriods_of_T_mem`,
   `continuous_coe`, `qL_ne_zero`, `HΔ_ne_zero`, `qL_GΔ`, `qL_HΔ`, `coeffEmb_jq_eq`,
   `coeffEmb_jq_mul_qL_HΔ`, `realizeOf_coeffEmb_jq`, `isBoundedUnder_realizeOf_coeffEmb_jq`,
   `CF`, `CF'`, `jX`, `jX'`, `coe_jX`, `coe_jX'`, `jX_mem_pt`, `T_mem_top`, `jX'_mem_pt`,
   `coeffEmb_qExpand_eq`, `coe_heckeBetaHBar_jX`, `eval_map_Phi_jX`,
   `exists_pt_eq_of_restrictAlong_beta`, `T_mem`, `neg_one_mem_top_iff`,
   `pt_eq_pt_iff_of_eq_gammaH`, `sep_bot`, `pt_eq_pt_iff_top`, `sep_top`,
   `card_inf_zpowers_mul_ramification`, `card_inf_zpowers_pos`, `top_inf_zpowers_eq`,
   `restrictAlong_pt_heckeBetaHBar`, `restrictAlong_pt_heckeAlphaHBar`,
   `inertiaDegAlong_heckeAlphaHBar_eq_one`, `pt_eq_pt_iff_mem_orbit`,
   `ramificationIndexAlong_eq_card`, `mul_inv_mem_GammaH`, `main`.
4. **The headline**: `ModularCurve.ComplexPlaceDictionaryOf.heckeDivHBar_single_pt` (the
   pin's `solution`, `:1199`, one line applying `main`).

Reuse, do not re-derive (all in the port, all imported by `XH/HeckeOperator.lean` and
friends): `ModularCurve.{heckeDivHBar, heckeAlphaHBar, heckeBetaHBar, HeckeBetaHDefined,
HeckeAlphaHBarIntegral, HeckeBetaHBarIntegral, coe_heckeBetaHBar, heckeBetaHBar_eq}`
(`XH/HeckeOperator.lean`), `hα`/`hβ`'s supporting API, `ModularForm.{heckeMatrix,
heckeDiagMatrix, heckeMatrix_zero, heckeDiagMatrix_zero, det_heckeDiagMatrix}`,
`ModularCurve.realizeOf_eq_div`, `coeffEmb_*` (`JqIntegralRatios.lean`, `Analytic/ANb.lean`),
`ModularCurve.inertiaDegAlong_eq_one_laurentBaseChange_qExpFunctionFieldC`,
`ModularCurve.exists_modularPolynomialData_evalSymm`, `ModularCurve.jqModC_eq_qExpansion_E4_cube_div_discriminant`,
`ModularCurve.exists_complexPlaceDictionaryOf`, `ModularCurve.jqModC_mem_intFormRatiosC`,
`ModularCurve.realizeOf_eq_div`, `AlgebraicCurve.Place.restrictAlong`/`ord_restrictAlong`/
`ramificationIndexAlong`, `Matrix.SpecialLinearGroup.mapGL`, and
`ModularForm.heckeMatrix_zero_smul_heckeDiag`-shaped facts if the port has them.
From waves 1–3: `CohCarrier.gammaH_inf_gamma0_mul_eq_gammaH_comap_unitsMap` and
`ModularCurve.xHTopFunctionFieldC_mul_eq_xHFunctionField_comap_unitsMap` (HDH2),
`ComplexPlaceDictionaryOf.restrictAlong_pt_eq_pt_of_le` and `…restrictAlong_pt_qExpand`
(HDH3), `ModularForm.exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne` (HDH4),
`ComplexPlaceDictionaryOf.two_mul_ramification_eq_card_stabilizer` and
`ModularCurve.card_stabilizer_sup_zpowers_negOne_mul_card_inf_eq_two_mul_card_stabilizer`
(HDH5), and this order's own `pt_eq_pt_iff_gammaH`.

`port_advise` on the 108 rows: `restrict` (712) and `mem_restrictAlong_iff` (682) and
`qL`/`qL_ne_zero`/`continuous_coe`/`le_SL`/`one_mem_strictPeriods`/`coeffEmb_jq_eq`/`gInfMat`/
`gPrimeMat` have matches in the port, mostly at a different binder skeleton
(`ModularCurve.IntegralGammaAux.*`, `ModularCurve.RelIndex.*`,
`AlgebraicCurve.Place.mem_restrictAlong_iff`, `ModularForm.AtkinLehnerDatum.mat`,
`ANb.coeffEmb_jq`, `ModularCurve.ComplexPlaceDictionaryPoint.continuous_coe`). Read each
pair and prefer import; the ones whose last name your *declared* rows mention in their
statement have to exist at the pin's spelling, which may force a local transcription —
say which in the report.

## 4. Route and risks

The mathematics is the classical description of `T_ℓ` (resp. `U_ℓ`) on `[D.pt τ]`: the
`ℓ+1` (resp. `ℓ`) coset representatives of `Γ_H(M) diag(1,ℓ) Γ_H(M)`, the last twisted by the
diamond operator. Route: transcription. The one genuinely new assembly is `main`, which
combines §3.2's orbit-count, the `pt_eq_pt_iff_gammaH` dictionary identifications, and the
`β_*α^*` correspondence (`heckeDivHBar`) — it is 106 lines and should be read first, with
the rest of the file written to serve it.

Shape risks, in the order they will bite:

1. **`Divisor` is `Finsupp`** — the statement's `Finsupp.single (D.pt τ) 1` and `∑ … ` are
   the port's `Divisor` API; check `Divisor.correspondence`, `Divisor.single`,
   `Finsupp.single` and the `∑ j ∈ Finset.range ℓ` spelling against
   `modularCurve/XH/HeckeOperator.lean` and `AlgebraicCurve/Defs/Correspondence.lean`.
2. **`D.pt τ : Place ℂ (laurentBaseChange ℂ F₀)` vs `Place ℂ (CF …)`** — the engine's
   `CF`/`CF'` abbreviations must not be unified with `ComplexPlaceDictionaryPoint`'s `CF`
   (different argument spine); keep them local to the engine namespace.
3. **`p2m_reactivate`/`p2m_export`** walls: never transcribed. If a name resolves only
   through one of them, it is a missing import — add the import.
4. **The `attribute [-instance]`/`attribute [-simp]` walls** (lines 35–50 of the pin file):
   never transcribed. If a proof needs the `simp` set restrained, use a local
   `simp only [...]`.
5. **The pin's `import Mathlib`** (line 1 of both `S_` files): never copy it. A `lake env lean`
   run that loads the umbrella costs ~100 s per invocation against ~9 s with specific
   imports (FR-0384, [../../logs/frictions.md](../../logs/frictions.md)), which is paid on
   every edit-loop iteration of a 1,215-line file. List the specific `Mathlib.*` and
   `FLTForHuman.*` modules; `XH/HeckeOperator.lean` and `ComplexPlaceDictionaryOf.lean`
   already re-export what the pin's `Definitions/` imports supply.

Stop-early list — one-line message to the manager, then continue on the rest:

* a wrapper statement you cannot match, or a frozen name (SET-HDH §4) that must move;
* a wave-1/2 module whose declaration is missing or differently shaped than §3 says;
* an existing-module edit you believe is needed — say so and stop;
* a declaration that will not fit `-DmaxHeartbeats=200000` after the playbook's two
  `sorry`-stub probes. `main`, `up_bijective`, `heckeDiag_smul_gPrime_smul`,
  `ramificationIndexAlong_eq_card` and `pt_eq_pt_iff_mem_orbit` are the expected offenders.
  Report what you stubbed; never a table of caps.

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

Log long output to `lean/tmp/hdh6-*.log`.

## 6. Verification

1. edit loop on each of the two files — silent, zero warnings;
2. `flock .lake/flt_build.lock timeout 110 lake build FLTForHuman.ModularCurve.ComplexPlaceDictionaryOrbit`,
   then `…ModularCurve.HeckeDivHBarSinglePt` — two commands, in that order;
3. `python3 spec/check_port.py --force <module>` per module — `0 mismatch / 0 missing`;
4. `#print axioms` on both headlines — a subset of
   `[propext, Classical.choice, Quot.sound]`, no `sorryAx`; the target's line is the set's
   headline artefact, quote it verbatim in the report;
5. `python3 ../tools/deps/dedup.py --module '*ComplexPlaceDictionaryOrbit*'` / `*HeckeDivHBarSinglePt*` — 0
   clusters, or a recorded exception with its line count; `move_dead.py --source <file>
   --dry-run` — 0 declarations;
6. no `sorry`/`admit`/`axiom`/`native_decide`; no `set_option maxHeartbeats`; nothing
   outside the two files; no commit, no push.

## 7. Report back

Per module: checker summary, axioms line, build log's last two lines, line count,
declarations kept `private` and why, the rows imported vs transcribed from the
`port_advise` list in §3.2 (this is the set's most informative table), the shape risks 1–3
as they actually presented themselves, and the one or two declarations that cost wall time
with what the cost was.

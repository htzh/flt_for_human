# WORKORDER-HDH5 — the stabiliser / ramification engine: `2·ram = #stab(Γ ⊔ ⟨-1⟩)`

**Status: wave 2 (dispatch after HDH1 lands and is reviewed).** Companions:
[SET-HDH.md](SET-HDH.md) §1.3, §3, §4, §6.

**Pin**: `~/proj/fermats-last-theorem` at `aa2d8b3` (public mirror
<https://github.com/anthropics/fermats-last-theorem/tree/aa2d8b3>).
**Port**: `~/proj/reasonix-sandbox/flt_for_human/lean` (mathlib `v4.34.0`).

## 1. Scope

Three pin nodes, each taken **whole**, in **three** new modules (1,517 pin lines, 123
declarations). This is the largest set of the wave and the one with the real dedup.

| node | pin `S_` | lines | decls | wrapper (`statement`) | module |
|---|---|---:|---:|---|---|
| `ModularCurve.card_stabilizer_sup_zpowers_negOne_mul_card_inf_eq_two_mul_card_stabilizer` | `S_ModularCurve_card_stabilizer_sup_zpowers_negOne_mul_card_inf_eq_two_mul_card_stabilizer` | 283 | 19 | `:9-13` | `ModularCurve/OrbitStabilizer.lean` |
| `ModularCurve.ComplexPlaceDictionaryOf.card_stabilizer_dvd_two_mul_ramification` | `S_ModularCurve_ComplexPlaceDictionaryOf_card_stabilizer_dvd_two_mul_ramification` | 119 | 9 | `:10-15` | `ModularCurve/CardStabilizerRamification.lean` |
| `ModularCurve.ComplexPlaceDictionaryOf.two_mul_ramification_eq_card_stabilizer` | `S_ModularCurve_ComplexPlaceDictionaryOf_two_mul_ramification_eq_card_stabilizer` | 1,115 | 95 | `:16-23` | `ModularCurve/RamificationEqCardStabilizer.lean` |

The three statements, verbatim from the wrappers (they are the checker's authority):

```
Nat.card (MulAction.stabilizer (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) τ) *
    Nat.card (Γ ⊓ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) =
  2 * Nat.card (MulAction.stabilizer Γ τ)
```
```
Nat.card (MulAction.stabilizer (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) τ) ∣
  2 * D.ramification τ
```
```
2 * D.ramification τ =
  Nat.card (MulAction.stabilizer (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) τ)
```
(the third carries `[Γ.FiniteIndex]`, `(hT : ModularGroup.T ∈ Γ)`,
`(hF : F₀ = qExpFunctionFieldC ℚ Γ)` and
`(hsep : ∀ τ τ', D.pt τ = D.pt τ' → ∃ γ ∈ Γ, γ • τ = τ')`; the second carries `hT` only).

**Not this order**: `ModularCurve/ComplexPlaceDictionary*.lean`, `…/XH/*`,
`ModularForms/*`, `Elliptic/*`, `AlgebraicCurve/*` — all imports only. HDH4 is live next
door in `ModularForms/`. Do not edit any existing module.

## 2. Source, wire, namespaces

Wire (one `S_` + wrapper pair per module):

```
spec-pin: Theorems/Thm_ModularCurve_card_stabilizer_sup_zpowers_negOne_mul_card_inf_eq_two_mul_card_stabilizer.lean
spec-pin: P2M/Sol/S_ModularCurve_card_stabilizer_sup_zpowers_negOne_mul_card_inf_eq_two_mul_card_stabilizer.lean
```
```
spec-pin: Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_card_stabilizer_dvd_two_mul_ramification.lean
spec-pin: P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_card_stabilizer_dvd_two_mul_ramification.lean
```
```
spec-pin: Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_two_mul_ramification_eq_card_stabilizer.lean
spec-pin: P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_two_mul_ramification_eq_card_stabilizer.lean
```

Namespaces: the pin's `Ws49.OrbitStab` is a search label — drop `Ws49`, keep
`ModularCurve.OrbitStabilizer` for the group counting;
`ModularCurve.ComplexPlaceDictionaryOf.CardStabilizerDvd` and
`ModularCurve.ComplexPlaceDictionaryOf.RamEqCard` are subject names and are kept. In
particular `RamEqCard` **must** be a sub-namespace of
`ModularCurve.ComplexPlaceDictionaryOf`, not that namespace itself: `ComplexPlaceDictionaryPoint.lean`
already declares public `restrict`, `qL`, `coe_restrict`, `CF`, `A`, `B`, `Kj`,
`le_SL`, `one_mem_strictPeriods`, `qL_ne_zero` there, and `RamEqCard` re-declares `CF`,
`restrict`, `qL`, `le_SL`, `one_mem_strictPeriods`, `qL_ne_zero`. Two public declarations
with one last name in co-imported modules is a hard `already declared` error.

## 3. Module plan, order of work and declaration lists

Work in this order: (1) `OrbitStabilizer`, (2) `CardStabilizerRamification`,
(3) `RamificationEqCardStabilizer`. Each builds on the previous and on HDH1.

### 3.1 `ModularCurve/OrbitStabilizer.lean` — the one home of the shared engine

The pin copies this block **twice** (once in `S_…two_mul_ramification…:50–318`, once in
`S_…card_stabilizer_sup_zpowers…:17–278`): 18 declarations, **253 lines / 15 proofs**.
Write it **once**, here, at the pin's statements, in `ModularCurve.OrbitStabilizer`:

`card_stabilizer_subgroup` (13), `relIndex_stabilizer_smul_of_mem` (15),
`relIndex_stabilizer_mul_card_stabilizer` (9), `fib` (9, private in the pin — keep
`private`), `fib_mk` (3, private), `fib_surjective` (7, private),
`finite_orbitRelQuotient_orbit` (5), `card_fiber` (48, private — the one real proof),
`exists_smul_out_eq` (10), `finsum_relIndex_stabilizer_eq_index` (19),
`mem_or_mul_mem_of_mem_sup_zpowers` (34), `card_stabilizer_sup_zpowers_mul_card_inf` (51),
`negOne_mem_center` (5), `negOne_mul_negOne` (3), `negOne_ne_one` (3), `negOne_smul` (3),
`card_stabilizer_negOne_sup_mul_card_inf_zpowers_negOne` (8),
`finsum_relIndex_stabilizer_eq_index_negOne_sup` (21/14 — the two copies' lengths differ,
read both), then the headline `ModularCurve.card_stabilizer_sup_zpowers_negOne_mul_card_inf_eq_two_mul_card_stabilizer`
(the pin's `solution`, one line applying `card_stabilizer_negOne_sup_mul_card_inf_zpowers_negOne`).

`negOne_mem_center` is byte-identical to `FreeProductCrossed.neg_one_mem_center`
(`GroupTheory/FreeProductCrossed.lean`) — compare the texts; if they agree, import and
**do not** put a copy here. The other four `negOne_*` rows are new.

This module is pure group theory (`MulAction.stabilizer`, `Subgroup.relIndex`,
`IsCyclic`, `Finset.univ`); it imports `Mathlib` (specific: `Mathlib.GroupTheory.*`,
`Mathlib.GroupTheory.Index`) and `FLTForHuman.GroupTheory.FreeProductCrossed` if you use
`neg_one_mem_center`. **Do not cite the SET or any note in the header.**

### 3.2 `ModularCurve/CardStabilizerRamification.lean` — 9 rows

`ModularCurve.ComplexPlaceDictionaryOf.CardStabilizerDvd`: `realizeOf_smul` (22),
`realizeOf_neg_one_smul` (50), `invariantSubgroup` (54), `mem_invariantSubgroup_iff` (66),
`sup_le_invariantSubgroup` (70), `realizeOf_smul_of_mem_sup` (82), `exists_ord_eq_one` (89),
`card_dvd_two_mul_ram` (97), then the headline
`ModularCurve.ComplexPlaceDictionaryOf.card_stabilizer_dvd_two_mul_ramification` (the pin's
`solution`, `:113`, one line applying `card_dvd_two_mul_ram`).

The proof uses **HDH1's** `UpperHalfPlane.natCard_stabilizer_dvd_two_mul_of_meromorphicOrderAt_eq`
(`ModularForms/Analytic/PointStabilizer.lean`) and the ported
`ModularCurve.realizeOf_eq_div`, `ComplexPlaceDictionaryOf.meromorphicOrderAt_realizeOf`,
`mem_pt_iff`. Import them; do not re-derive.

### 3.3 `ModularCurve/RamificationEqCardStabilizer.lean` — 1,115 lines, the big one

`ModularCurve.ComplexPlaceDictionaryOf.RamEqCard`, 95 rows. **First** delete from your
transcription the 18 rows of §3.1 (import them from `OrbitStabilizer` instead — that is the
253-line saving and the reason the two pin files are one subject). Then transcribe, in pin
order:

* `RamEqCard`: `pm` (318, abbrev), `le_pm` (320), `neg_one_mem_pm` (322),
  `mem_zpowers_neg_one_iff` (333), `mem_pm_iff` (345), the `instance` at 360 (keep it
  `scoped`/local as the pin has it), `jfun` (381), `jfun_smul` (383),
  `exists_smul_eq_of_jfun_eq` (386), `CF` (391, abbrev), `exists_coe_eq_jqModC` (393),
  `sub_algebraMap_ne_zero` (402), `restrict` (425), `restrict_apply` (433), `le_SL` (436),
  `res` (439), `res_apply` (442), `qL` (444, abbrev), `qL₁` (447), `one_mem_strictPeriods`
  (452), `qL_mul` (460), `qL_sub` (465), `algebraMap_laurentSeries_eq_C` (470),
  `qL_smul` (474), `qL_mcast` (480), `qL_res` (484), `numer` (488), `numer_apply` (492),
  `qL_numer` (499), `pres_numer` (505), `A4` (512), `B12` (516), `A4_apply` (519),
  `B12_apply` (520), `B12_ne` (522), `qL_ne_zero` (524), `qL_B12_ne` (532), `jqModC_eq` (535),
  `coe_algebraMap` (541), `realizeOf_sub` (544), `ord_mul_ramification` (556),
  `negOne` (574), `orderOf_negOne` (577), `two_dvd_card_stabilizer` (585),
  `two_le_card_stabilizer` (589), `ord_pos_of_jfun_eq` (592), `jfun_eq_of_ord_pos` (608),
  `pt_smul_of_mem_pm` (641), `JLine` (649, structure), `jphi` (666), `jphi_apply` (670),
  `jphi_X` (674), `jphi_symm` (678), `jphi_compat` (682), `finiteAlong_jphi` (695),
  `isIntegral_jphi` (702), `separableAlong_jphi` (708), `finrankAlong_jphi` (713),
  `sum_ord_eq_finrankAlong` (721), `nonempty_jLine` (809), `OrbQ` (833, abbrev),
  `rep` (836), `exists_smul_eq_rep` (840), `jfun_rep` (843), `card_stabilizer_rep` (847),
  `exists_mem_pm_smul_rep_eq` (853), `two_mul_card_div_two` (857),
  `two_le_card_stabilizer_pm` (865), `termwise` (882), `sum_relIndex_eq_index` (929),
  `sum_ord_rep_eq` (940), `twoI` (992), `twoI_mem_fd` (994), `card_stabilizer_twoI` (1001),
  `index_le_finrankAlong` (1039), `two_mul_ramification_eq` (1065), then the headline
  `ModularCurve.ComplexPlaceDictionaryOf.two_mul_ramification_eq_card_stabilizer` (the pin's
  `solution`, `:1107`, one line applying `two_mul_ramification_eq`).

Reuse, do not re-derive (all already in the port, all `Thm_` premises that are in F):
`place_deg_eq_one_laurentBaseChange_qExpFunctionFieldC`,
`finrank_adjoin_jqModC_laurentBaseChange_qExpFunctionFieldC_le_index`,
`transcendental_and_finiteDimensional_adjoin_laurentBaseChange_qExpFunctionFieldC_of_coe_eq_jqModC`,
`meromorphicOrderAt_E4_cube_div_discriminant_sub_eq_card_stabilizer_div_two`,
`exists_smul_eq_of_E4_cube_div_discriminant_eq`, `E4_cube_div_discriminant_smul`,
`jqModC_eq_qExpansion_E4_cube_div_discriminant`, `jqModC_mem_intFormRatiosC`,
`realizeOf_eq_div`, `ComplexPlaceDictionaryOf.exists_pt_eq_of_mem`,
`AlgebraicCurve.{fundamentalIdentityAlong, hasPrincipalDivisors_of_transcendental,
RationalFunctionField.ord_X_sub_C, RationalFunctionField.eq_placeOfPoint_or_eq_placeInfty,
RationalFunctionField.placeOfPoint_ne_placeInfty, Place.mem_of_ord_nonneg}`.
`algebraMap_laurentSeries_eq_C` is `ModularCurve.RelIndex.algebraMap_laurentSeries_eq_C`
(`ModularCurve/RelIndex/RatioField.lean`, tier-3 registered — importable).
`qL_ne_zero` also exists as `ModularCurve.IntegralGammaAux.qL_ne_zero`
(`Analytic/JqModCIntegral.lean`, different binders) — read both texts and transcribe the
pin's `{Δ : Subgroup SL(2, ℤ)}` form in `RamEqCard` if the port's does not match.

## 4. Route and risks

The mathematics is the orbit-stabiliser count for the action of `Γ` on `ℍ` plus the
`j`-line's function-field degree: `2·ram(τ) = #stab_{Γ ⊔ ⟨-1⟩}(τ)` follows from the
orbit-counting identity (§3.1, pure group theory) and the ramification of `D.pt` along the
`jphi`/`JLine` presentation of the function field (§3.3). Route: transcription; the only
new assembly is `two_mul_ramification_eq`.

Stop-early list — one-line message to the manager, then continue on the rest:

* a wrapper statement you cannot match, or a frozen name (SET-HDH §4) that must move;
* HDH1's `UpperHalfPlane.natCard_…` or `AlgebraicCurve.Place.ramificationIndexAlong_…` not
  where §3.2/§3.3 says (name the module you found instead, and use it);
* an existing-module edit you believe is needed — say so and stop;
* a declaration that will not fit `-DmaxHeartbeats=200000` after the playbook's two
  `sorry`-stub probes. `sum_ord_eq_finrankAlong`, `jfun_eq_of_ord_pos` and `termwise` are
  the expected offenders. Report what you stubbed, never a table of caps.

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

HDH4 runs concurrently in `ModularForms/`. Log long output to `lean/tmp/hdh5-*.log`.

## 6. Verification

1. edit loop on each file — silent, zero warnings;
2. `flock .lake/flt_build.lock timeout 110 lake build FLTForHuman.ModularCurve.OrbitStabilizer`,
   then `…ModularCurve.CardStabilizerRamification`, then
   `…ModularCurve.RamificationEqCardStabilizer` — three commands, in that order;
3. `python3 spec/check_port.py --force <module>` per module — `0 mismatch / 0 missing`;
4. `#print axioms` on the three headlines — a subset of
   `[propext, Classical.choice, Quot.sound]`, no `sorryAx`;
5. **the dedup gate**: `grep -c` the 18 §3.1 names in `RamificationEqCardStabilizer.lean`
   must find only uses, no declarations; `python3 ../tools/deps/dedup.py --module '*RamificationEqCardStabilizer*'`
   — 0 clusters; `python3 ../tools/deps/move_dead.py --source <file> --target <scratch>/Dead.lean --select dead --dry-run` — 0 declarations;
6. no `sorry`/`admit`/`axiom`/`native_decide`; no `set_option maxHeartbeats`; nothing
   outside the three files; no commit, no push.

## 7. Report back

Per module: checker summary, axioms line, build log's last two lines, line count,
declarations kept `private` and why, the 18 imported rows confirmed absent from
`RamificationEqCardStabilizer`, the port rows you imported instead of transcribing, and the
one or two declarations that cost wall time with what the cost was.

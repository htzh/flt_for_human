# WORKORDER-HDH4 — separating `Γ_H(N)`-orbits by ratios of modular forms

**Status: wave 2 (dispatch after HDH1 and HDH2 land and are reviewed).** Companions:
[SET-HDH.md](SET-HDH.md) §1.3, §3, §4, §6.

**Pin**: `~/proj/fermats-last-theorem` at `aa2d8b3` (public mirror
<https://github.com/anthropics/fermats-last-theorem/tree/aa2d8b3>).
**Port**: `~/proj/reasonix-sandbox/flt_for_human/lean` (mathlib `v4.34.0`).

## 1. Scope

Six pin nodes, each taken **whole**, in **two** new modules (829 pin lines, 43 declarations):

| node | pin `S_` | lines | decls | wrapper (`statement`) | module |
|---|---|---:|---:|---|---|
| `ModularForm.exists_gamma0_apply_mul_apply_ne_of_forall_smul_ne` | `S_ModularForm_exists_gamma0_apply_mul_apply_ne_of_forall_smul_ne` | 418 | 29 | `:9-12` | `ModularForms/Gamma0Separation.lean` |
| `ModularForm.exists_gammaH_coe_eq_of_forall_slash_eq` | `S_ModularForm_exists_gammaH_coe_eq_of_forall_slash_eq` | 55 | 3 | `:10-15` | `ModularForms/GammaHSeparation.lean` |
| `ModularForm.exists_gammaH_coe_eq_sum_of_forall_slash_eq` | `S_ModularForm_exists_gammaH_coe_eq_sum_of_forall_slash_eq` | 63 | 2 | `:10-19` | same |
| `ModularForm.exists_gamma1_coe_eq_pow_of_forall_slash_eq` | `S_ModularForm_exists_gamma1_coe_eq_pow_of_forall_slash_eq` | 31 | 1 | `:9-17` | same |
| `ModularForm.exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne_of_gamma0_smul_eq` | `S_ModularForm_exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne_of_gamma0_smul_eq` | 230 | 7 | `:11-17` | same |
| `ModularForm.exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne` | `S_ModularForm_exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne` | 32 | 1 | `:13-18` | same |

The mathematics: two points of `ℍ` that are not `Γ_H(N)`-equivalent are separated by the
ratio `g τ · h τ' / (g τ' · h τ)` of two `Γ_H(N)`-modular forms of one weight (`k` chosen).
The `Γ₀(N)` case is the engine (`Gamma0Separation`), the `Γ_H` case adds the diamond twist
(`mpow`, `eq_of_sq_eq_of_cube_eq`, the `Γ₁` power trick `P t = F t ^ i`), and the last, 32-line
node removes the hypothesis that the two are `Γ₀(N)`-conjugate by taking `γ₀ = 1`.

**Not this order**: `ModularForms/GammaHDictionary.lean`, `…/CuspFormSlashHecke.lean`,
`…/TateSlots/Invariants.lean` (you import it), `ModularCurve/*` (HDH5 is live next door),
`ModularForms/CohCarrier/*` (HDH2), `Elliptic/PeriodPair/*` (HDH1). Do not edit any existing
module.

## 2. Source, wire, namespaces

Wire (`S_` + wrapper per pin file; put these in the leading `/- … -/` block; a module that
takes several pin files lists all of them, one pair per node):

```
spec-pin: Theorems/Thm_ModularForm_exists_gamma0_apply_mul_apply_ne_of_forall_smul_ne.lean
spec-pin: P2M/Sol/S_ModularForm_exists_gamma0_apply_mul_apply_ne_of_forall_smul_ne.lean
```
```
spec-pin: Theorems/Thm_ModularForm_exists_gammaH_coe_eq_of_forall_slash_eq.lean
spec-pin: P2M/Sol/S_ModularForm_exists_gammaH_coe_eq_of_forall_slash_eq.lean
spec-pin: Theorems/Thm_ModularForm_exists_gammaH_coe_eq_sum_of_forall_slash_eq.lean
spec-pin: P2M/Sol/S_ModularForm_exists_gammaH_coe_eq_sum_of_forall_slash_eq.lean
spec-pin: Theorems/Thm_ModularForm_exists_gamma1_coe_eq_pow_of_forall_slash_eq.lean
spec-pin: P2M/Sol/S_ModularForm_exists_gamma1_coe_eq_pow_of_forall_slash_eq.lean
spec-pin: Theorems/Thm_ModularForm_exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne_of_gamma0_smul_eq.lean
spec-pin: P2M/Sol/S_ModularForm_exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne_of_gamma0_smul_eq.lean
spec-pin: Theorems/Thm_ModularForm_exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne.lean
spec-pin: P2M/Sol/S_ModularForm_exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne.lean
```

Namespaces: the pin's subject names, `ModularForm.Gamma0Separation` and
`ModularForm.GammaHDiamondSeparation` (the `GammaHDiamondSeparation` label is a subject, not
a pipeline id — keep it), with the five headlines at their wrapper names in `ModularForm`.

## 3. Declaration lists

**`ModularForms/Gamma0Separation.lean`** — `ModularForm.Gamma0Separation`, 29 rows:
`restrict` (19), `restrict_apply` (27), `gN` (32), `gN_apply` (36), `gN_det` (39),
`gN_det_pos` (42), `gamma0_le_SL` (47), `gamma0_le_conj` (51), `liftN` (72), `mulN` (76),
`coe_mulN` (78), `liftN_apply` (82), `res` (88), `res_apply` (93),
`pow_four_six_of_sq` (95, pin-private — keep `private`), `exists_scalar` (99),
`int_indep` (202), `exists_gamma0_of_lattice_rel` (217), `G_ofTau_eq` (280), `G_scale` (296),
`g₂_scale` (305), `g₃_scale` (308), `g₂_ofTau` (311), `g₃_ofTau` (314), `mem_scale_lattice`
(317), `C₄_ne_zero` (325), `C₆_ne_zero` (328), `E₄_cube_sub_E₆_sq_ne_zero` (333), and
`solution` (343) = `ModularForm.exists_gamma0_apply_mul_apply_ne_of_forall_smul_ne`.

**`ModularForms/GammaHSeparation.lean`** — `ModularForm.GammaHDiamondSeparation` for the
first three families, plus the two `solution`s at their wrapper names in `ModularForm`.
Rows: `restrict` (24), `restrict_apply` (32), `mpow` (35), `coe_mpow` (39),
`E₄_cube_sub_E₆_sq_ne_zero` (49), `eq_of_sq_eq_of_cube_eq` (54), `solution` (67)
[`…_of_gamma0_smul_eq`]; then the `Γ₁`/`Γ_H` rows `Gamma_le_GammaH` (10, pin-private),
`exists_coe_eq_of_forall_slash_eq_of_finiteIndex` (29, pin-private), `solution` (48)
[`exists_gammaH_coe_eq_of_forall_slash_eq`]; `sum_slash` (11, pin-private), `solution` (19)
[`exists_gammaH_coe_eq_sum_of_forall_slash_eq`]; `solution` (9)
[`exists_gamma1_coe_eq_pow_of_forall_slash_eq`]; and `solution` (14)
[`exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne`].

`GammaHSeparation` imports `Gamma0Separation` (the last node's proof applies the
`Γ₀`-headline). Order the file so that the import is used at the end, as in the pin.

## 4. What the port already has — import, do not re-derive

`port_advise` reports **7 declarations with an existing statement** here, and most of the
`Gamma0Separation` engine is *already ported under a different namespace*:

| pin rows | port copy | verdict |
|---|---|---|
| `exists_scalar`, `int_indep`, `E₄_cube_sub_E₆_sq_ne_zero`, `pow_four_six_of_sq` | `ModularCurve.JSeparatesOrbits.{exists_scalar, int_indep, E₄_cube_sub_E₆_sq_ne_zero, pow_four_six_of_sq}` (`ModularCurve/TateSlots/Invariants.lean:749+`) | **import**. `pow_four_six_of_sq` is byte-identical; `exists_scalar`/`int_indep`/`E₄_cube_sub_E₆_sq_ne_zero` are binder-spelling variants (read both texts). Do not re-prove 103 lines |
| `G_scale`, `g₂_scale`, `g₃_scale` | `PeriodPair.{G_scale, g₂_scale, g₃_scale}` (`Elliptic/PeriodPair/Lattice.lean:122/128/131`) | import |
| `Gamma_le_GammaH` | `ModularForm.Gamma_le_GammaH'` (`ModularForms/CuspFormSlashHecke.lean`) and `IharaSubgroup.Gamma_le_GammaH` (`ModularForms/CohCarrier/GammaHAlgebra.lean`) | read the pin row; it is `Γ_H ≤ Γ₁`; reuse if the text agrees, else transcribe `private` |
| `G_ofTau_eq` | `PeriodPair.G_ofTau_eq` (`Elliptic/PeriodPair/Discriminant.lean:86`), general in `{k : ℕ} (hk : 3 ≤ k) (τ : ℍ)`; **and** the copy HDH1 landed at `PeriodPair.EisensteinBridge.G_ofTau_eq` | **Do not declare this row.** The port already owns the statement, and the file set now carries two copies of it (the pin's `Gamma0Separation` text has `ModularForm.E` where `Discriminant.lean` has `E` under `open ModularForm`). Import `FLTForHuman.Elliptic.PeriodPair.Discriminant` and use `G_ofTau_eq`; the manager removes the second copy in the set's refactor round |
| `lattice_eq_of_g2_eq_of_g3_eq`, `exists_sl2z_of_lattice_rel`-style content | `PeriodPair.lattice_eq_of_g2_eq_of_g3_eq` and `JSeparatesOrbits.{exists_sl2z_of_lattice_rel, natCard_stabilizer_*}` | read before writing `exists_gamma0_of_lattice_rel` |
| `res`, `res_apply`, `restrict`, `restrict_apply`, `mpow`, `coe_mpow` | nothing importable at these statements (`ModularForm.LevelOneBasis.restrict`, `ModularCurve.IntegralGammaAux.restrict`, `ComplexPlaceDictionaryOf.restrict` are *other* statements) | transcribe in the local namespace |
| `E₆`, `E₄`, `ModularForm.discriminant`, `slash`, `qExpansion`, `mcast`, `coe_*` | mathlib / `ModularForms/*` | import |

**The `G_ofTau_eq` decision, made at the wave-1 review.** The pin's `S_` file declares
`G_ofTau_eq` in its `Gamma0Separation` block, but the statement is already public twice in
the port (`PeriodPair.G_ofTau_eq` in `Discriminant.lean`, and HDH1's copy in
`EisensteinBridge.lean`). A third copy would be pure duplication, and the checker never
reports an undeclared row, so the rule of §2.4 applies: import, use, do not restate. If one
of your declared rows' *statement text* needs the row to exist at a particular spelling,
say so in the report instead of writing the copy.

`ModularCurve/TateSlots/Invariants.lean` also carries a full `JMultiplicity` development
(`jf`, `natCard_stabilizer_I = 4`, `ρ = 6`, `orbit_trichotomy`, `natCard_stabilizer_eq_two`)
— read it before writing anything about the `A₄`/`E₆`/`j`-degeneracies: it may contain the
mathematics of `C₄_ne_zero`/`C₆_ne_zero` and of the `exists_scalar` step in a form you can
cite. Report what you found.

## 5. Route and risks

Route: transcription plus one real recombination (`GammaHSeparation`'s
`eq_of_sq_eq_of_cube_eq`, the `P = F^i` power trick and the diamond twist `mpow`). The
`S_` proof of `exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne` reduces to the
`_of_gamma0_smul_eq` node at `γ₀ = 1`, so do it last.

Shape risks:

1. **`[Fintype H]` vs `Finite H`** in `exists_gammaH_coe_eq_sum_of_forall_slash_eq` — keep
   the wrapper's `[Fintype H]`; supply `Fintype.ofFinite` locally if a proof wants it.
2. **`Subgroup (GL (Fin 2) ℝ)` vs `Subgroup SL(2, ℤ)` carriers** — the wrappers mix them
   (`Gamma1 M : Subgroup (GL (Fin 2) ℝ)`, `GammaH M H : Subgroup (GL (Fin 2) ℝ)`, but the
   slash hypothesis quantifies `γ : SL(2, ℤ)`). Transcribe the wrapper's coercion exactly;
   a `coe_le_…` bridge proved once (`private`) is cheaper than restating.
3. **`UpperHalfPlane → ℂ` coercions** in the slash statements: write them with `⇑f` as the
   pin does, not with `fun z => f z` — the checker diffs the text.

Stop-early list — one-line message to the manager, then continue on the rest:

* a wrapper statement you cannot match, or a frozen name (SET-HDH §4) that must move;
* an unported prerequisite (name it with its pin `:line`) — in particular if HDH1's
  `G_ofTau_eq` or `g₂_ofTau`/`g₃_ofTau` are not where §4 says, report and use the pin text;
* an existing-module edit you believe is needed — say so and stop;
* a declaration that will not fit `-DmaxHeartbeats=200000` after the playbook's two
  `sorry`-stub probes. Report what you stubbed; never a table of caps.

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

HDH5 runs concurrently. Log long output to `lean/tmp/hdh4-*.log`.

## 7. Verification

1. edit loop on each of the two files — silent, zero warnings;
2. `flock .lake/flt_build.lock timeout 110 lake build FLTForHuman.ModularForms.Gamma0Separation`,
   then `…ModularForms.GammaHSeparation` — two commands, in that order;
3. `python3 spec/check_port.py --force <module>` per module — `0 mismatch / 0 missing`;
4. `#print axioms` on all six headlines (probe `lean/tmp/hdh4-axioms.lean`) — a subset of
   `[propext, Classical.choice, Quot.sound]`, no `sorryAx`;
5. `python3 ../tools/deps/dedup.py --module '*Gamma0Separation*'` / `*GammaHSeparation*` — 0 clusters;
   `python3 ../tools/deps/move_dead.py --source <file> --target <scratch>/Dead.lean --select dead --dry-run` — 0 declarations;
6. no `sorry`/`admit`/`axiom`/`native_decide`; no `set_option maxHeartbeats`; nothing
   outside the two files; no commit, no push.

## 8. Report back

Per module: checker summary, axioms line, build log's last two lines, line count,
declarations kept `private` and why, rows imported instead of transcribed (with port path),
what `JMultiplicity` already supplied, and the one or two declarations that cost wall time
(`exists_scalar` and `eq_of_sq_eq_of_cube_eq` are the expected pair).

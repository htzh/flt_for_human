# The remainder, top-down — what the D–S port still owes

**Status: rewritten 2026-11-30, after the analytic tail closed and SET-AF129 landed whole.** This is the forward map of the D–S
remainder: what is left under `DeligneSerre.exists_galoisRep_of_weightOne_qCoeff_hecke_eigen`, how the
pieces depend on each other, and the two places where a **decision** rather than work blocks the tree. G1
landed whole (seven rows / 4,667 silo, including the hidden `private`-twin row of §5.3), which took the
demand from 80 / 46,280 to **73 / 41,613** — the forecast this note's first revision carried, now
measured; the definition layer is two-thirds ported; and the two decisions are still open.

Companions: [../PORTING-DeligneSerre.md](../PORTING-DeligneSerre.md) §2/§7 (the frontier and the two
gates), [TOPIC-scoping-a-ds-set.md](TOPIC-scoping-a-ds-set.md) (how a set is cut once a gap is opened),
[PRUNABLE-complex-analytic.md](PRUNABLE-complex-analytic.md) (the excluded subject),
[../numberTheory/TOPIC-g1-analytic-tail.md](../numberTheory/TOPIC-g1-analytic-tail.md) (the gap that just
closed) and [../modularCurve/SET-AF129.md](../modularCurve/SET-AF129.md) (the set in flight).

Every figure is the pin's (`anthropics/fermats-last-theorem@aa2d8b3`) read through `tools/deps` on the
port's `mathlib v4.34.0` tree. §5 lists what the instruments do **not** see; five of those caveats decide
how to read the tables below.

## 0. The read, and the one number that matters

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json > build/shelf.json
python3 frontier.py --ds --list --top 0 --json          # the demand, by name
python3 ds_prunable.py                                  # R_DS and its payout
```

| quantity | read |
|---|---:|
| target cone (`S_` lines of the closure) | 2,103 nodes / 982,173 |
| demand `needed` | **64 nodes / 35,390** |
| the avoided subject `R_DS` (unported) | 140 nodes / 74,620 |
| `R_DS` as a subject (ported part included) | 205 / 107,257 |
| of it, inside the D–S cone | 44 / 30,570 |

By namespace, over the remainder (64 rows / 35,390):

| namespace | rows | silo | share |
|---|---:|---:|---:|
| `ModularCurve` | 45 | 28,889 | 82 % |
| `DeligneSerre` | 7 | 2,297 | 6.5 % |
| `AlgebraicCurve` | 6 | 1,596 | 4.5 % |
| `WeierstrassCurve` | 2 | 1,035 | 2.9 % |
| `CuspForm` | 2 | 855 | 2.4 % |
| `TateCurve` | 2 | 718 | 2.0 % |

`ModularCurve` is the remainder, and it is not diffuse — §3 and §4 show that two decisions sit inside it.

## 1. The shape: a 23-level ladder with 13 roots

Resolving every demanded row against its *pin premises among the demanded rows* gives a DAG, not a shelf.
Taking the longest-path level of each row (post-wave remainder):

| level | 0 | 1 | 2 | 3 | 4–8 | 9–13 | 14–19 | 20–22 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| rows | 13 | 7 | 5 | 6 | 15 | 8 | 7 | 3 |
| silo | 4,935 | 3,461 | 3,571 | 2,795 | 11,848 | 5,269 | 2,494 | 1,017 |

Three consequences, and they are the whole of the cutting strategy:

1. **There is no wall.** The largest single level is 4,935 silo; the deepest is one row.
2. **Parallelism is across the level-0 roots and inside a level, never across levels.** A row cannot start
   before its own premises are in the tree, so an order that spans levels is a *chain*, and its agent must
   be given the whole chain, not the top of it.
3. **The mass is not at the bottom.** The 13 roots are 14 % of the silo; the ladder above them is 86 %.

The 13 roots of the post-wave remainder, by what gates them:

| silo | root | gate |
|---:|---|---|
| 1,091 | `ModularCurve.principal_le_closure_divisor_laurentIntegral_diamondAutHBar` | **free** |
| 817 | `ModularCurve.exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf` | prune (tier A) |
| 478 | `DeligneSerre.isIrreducible_matrixRepresentation_of_tsum_norm_trace_sq_le_log_of_odd` | **free** |
| 471 | `TateCurve.point_mul_eq_add_of_norm_le_one` | `XMult` |
| 327 | `ModularCurve.moduleFinite_and_free_padicInt_tateModule_jH` | prune (tier B) |
| 322 | `AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero` | prune (tier C) |
| 283 | `DeligneSerre.exists_natCard_range_le_of_charpoly_frobenius_mem_of_upperDensity_le` | **free** |
| 283 | `ModularCurve.moduleFinite_padicInt_tateModule_jOne` | prune (tier B) |
| 271 | `DeligneSerre.exists_tsum_norm_qCoeff_sq_mul_rpow_le_log_of_weightOne_hecke_eigen` | **free** |
| 247 | `TateCurve.point_mul_eq_add_of_norm_eq_one` | `XMult` |
| 126 | `AlgebraicCurve.Place.exists_natCast_dvd_ord_sub_single_sub_single_complex` | prune (tier C) |
| 124 | `ModularCurve.exists_transcendental_finrank_adjoin_eq_xHFunctionFieldC_of_not_dvd` | **free** |
| 95 | `AlgebraicCurve.Pic0.finite_torsion_of_isAlgClosed_of_charZero` | prune (tier C) |

Six of the thirteen are prune-citing; two are behind `XMult`; five are free.

## 2. The head: four of its five premises are now close

The target is a 291-line wrapper over seven premises. Their status:

| premise | silo | level | gate |
|---|---:|---:|---|
| `exists_galoisRep_complex_trace_frobenius_eq_of_forall_residual` | 463 | — | ported |
| `CuspForm.slash_eq_dirichlet_smul_of_qCoeff_hecke_eigen` | 436 | — | ported |
| `isIrreducible_matrixRepresentation_of_tsum_norm_trace_sq_le_log_of_odd` | 478 | **0** | free |
| `exists_natCard_range_le_of_charpoly_frobenius_mem_of_upperDensity_le` | 283 | **0** | free |
| `exists_tsum_norm_qCoeff_sq_mul_rpow_le_log_of_weightOne_hecke_eigen` | 271 | **0** | free, `ready` |
| `exists_finset_qCoeff_mem_of_upperDensity_le_of_weightOne_hecke_eigen` | 248 | **1** | free |
| `exists_residual_galoisRep_charpoly_frobenius_eq_of_weightOne_hecke_eigen` | 271 | **21** | free, but behind the spine |

So the **analytic half of the head is no longer the bottleneck**: after G1, four of the five demanded
premises sit at levels 0–1 and the fifth is a two-row wrapping of the *residual* row. What holds the head
is the residual chain

```
727  exists_galoisRepAdic_charpoly_frobenius_of_heckeDiamondChar            level 18
319  CuspForm.IsEigenformWith.exists_galoisRepAdic_charpoly_frobenius_eq_and_isUnramifiedAt   19
455  DeligneSerre.exists_residual_galoisRep_charpoly_frobenius_eq_of_weightTwo_hecke_eigen     20
271  …_of_weightOne_hecke_eigen                                            21
291  …_of_weightOne_qCoeff_hecke_eigen (the head's own premise)            22
```

and the 727-line row is where the automorphic spine (G4/G3), the ord-census ladder (G6), the Tate-module
rows and the prunable set all converge. **Nothing above level 17 can be cut while the prune decision of
§3 stands.**

## 3. The prunable set: what actually depends on it

The prune (`--ds`) assumes the D–S column does not use the complex-analytic / path-integral /
Abel–Jacobi / `CellDissection` subject. That subject is 205 nodes / 107,257 lines; 140 / 74,620 of it is
unported and 44 / 30,570 of it lies inside the D–S cone. The old reading priced it as a satellite
assumption on six rows. Re-read row by row, **it is load-bearing on 39 % of the remainder**:

| quantity | rows | silo |
|---|---:|---:|
| rows whose own proof cites an `R_DS` premise | **6** | 1,970 |
| rows that depend on those, transitively | **31** of 64 | **13,818** (39 %) |
| rows that are prune-free | **33** of 64 | 21,572 |
| of those, still reachable with the `XMult` wall also intact (§8) | **15** of 64 | 8,718 |

The six are not alike, and the difference decides the routes below. Each one's *upward* closure is
measured separately, because a row is held by whichever of the six sits under it:

| tier | the row | cites | unlocks |
|---|---|---|---:|
| **A** | `exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf` (817) | three `ComplexPlaceDictionaryOf.*` lemmas | 13 rows / 7,225 |
| **B** | `moduleFinite_and_free_padicInt_tateModule_jH` (327), `moduleFinite_padicInt_tateModule_jOne` (283) | `Pic0.abelJacobiCard_genus` | 8 / 3,979 and 7 / 2,882 |
| **C** | `Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero` (322) | its own `_complex` twin | 7 / 2,961 |
| **C** | `Place.exists_natCast_dvd_ord_sub_single_sub_single_complex` (126) | two `pathPeriodLattice` lemmas | **18 / 7,381** |
| **C** | `Pic0.finite_torsion_of_isAlgClosed_of_charZero` (95) | `natCard_torsion_prime_eq_pow_genus_complex` | 7 / 2,412 |

**What "honouring the prune" can mean, tier by tier** — this is the distinction that decides the
options, and it is not the same question as "what the pin's proof cites":

* **Tier A has a supply, and it is the prune's own redundant one.** The `ComplexPlaceDictionary{,Of}` block
  — 9 nodes / 3,228 lines, of which 8 named `…abelJacobi_mem_periodLatticeOf…` and the rest its cusp-form
  companions — is the *modular* half of the subject: the period-lattice/Abel–Jacobi dictionary read on the
  modular side, which is the "second, redundant supply" the prune's rationale prices. It is inside
  `R_DS` by name (the `abelJacobi` pattern catches it), but it is not the CellDissection/path-integral
  machinery, and porting it is a bounded, self-contained job.
* **Tier B can be honoured on top of tier A, and only there.** `ModularCurve.finite_torsion_jOne` — 80
  lines, outside the D–S cone, its own node — proves the torsion finiteness from the modular period
  lattice, and **its own `R_DS` closure is exactly tier A's 9 nodes / 3,228**. So tier B's rewiring is
  80 lines *given* tier A, and 24,565 if the pin's `abelJacobiCard_genus` route is taken instead.
* **Tier C has no supply at all.** There is no rewired proof in the pin for the three rows: 126's proof
  needs the path-integral core (20,962 lines, and that core is proved *from* `CellDissection`), and 322
  and 95 need their own `_complex` twins. "Honouring" the prune there is not a rewrite; it is porting
  `R_DS` material, i.e. a partial retirement wearing honour's clothes.

Three facts then follow, and they are the whole decision:

1. **The six are not six independent costs: two of them share one column.** `Pic0.abelJacobiCard_genus`
   (tier B) has an `R_DS` closure of 31 nodes / 24,565 lines, and 20 of those / 19,965 are exactly the
   chain that tier C's 126 row pulls through
   `Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice`.
2. **The cheap move is the modular half, and it buys the spine.** 3,228 + 80 lines unlocks **13 demand
   rows / 7,225 silo** — the 817 row, the 727-line assembly row, the whole residual chain
   (`455 → 271 → 291`, i.e. the head) and its consumers — because `finite_torsion_jOne` reaches the same
   three lemmas the 817 row cites. That is the old reading's "the prune honoured along the modular
   supply: +9 nodes / +3,228", and it is the *cheapest* route in the whole remainder.
3. **What is left after it is only the CellDissection/path-integral core.** The remaining 26 rows /
   10,781 silo (126 and its 18, G5's chain, the Weil pairing and `exists_nsmul_eq`, 322/95) need that
   core: 24,565 lines. The whole in-cone subject — 44 nodes / 30,570 — is 31 rows / 13,818.

The routes, priced against each other:

| route | cost | what it buys |
|---|---|---|
| **honour along the modular supply** | 3,228 (tier A) + 80 (`finite_torsion_jOne`) + three rewritten proofs | **13 rows / 7,225**: 817's branch, the assembly row, the residual chain, the head |
| **+ retire the cell/path-integral column** | +24,565 (31 of the subject's 44 in-cone nodes) | the other 26 rows / 10,781; the two routes overlap in 8 rows, so together they are the 31 |
| **retire the in-cone subject wholesale** | 30,570 (44 nodes) | the same 31 / 13,818, for 2,697 more than the piecemeal pair (9 %), and it is the RR column's CellDissection phase 3 whole rather than an un-pruned patch of it |
| **retire the whole subject** | 74,620 (140 nodes) | the same for D–S, plus the Fermat cone's 96 nodes / 44,050 that D–S does not need |

**Decision: deferred (2026-11-30).** The tree is therefore being cut *around* the subject: the definition
layer of G3/G4 is being ported ahead ([../modularCurve/SET-AF129.md](../modularCurve/SET-AF129.md) order C),
the prune-free half of G6 and G2 is being worked, and everything in the table above waits. The measured
consequence of continuing to defer is the shelf, not the ladder: the ready list loses the 26 rows the
column above would open, and with them the residual chain that is the head's last premise.

Two consequences worth stating plainly, because they are what a future set has to live with:

- **G5 is not a prune-free branch.** Its entry row `reductionQExpModL_gammaH_heckeOperatorHAlong` (566)
   needs `exists_nsmul_eq`, which is in tier C's 126 closure. So the "reduction mod `ℓ`" gap cannot be
   finished under the prune either; only its dictionary (order D) can.
- **The deferral has a shelf life.** Nothing in the 33 prune-free rows depends on the decision, but the
  ladder tops out at level 14 (§8) without it: the last eight levels are the spine plus the head.

## 4. The other decision: the `XMult` column

`TateCurve.point_mul_eq_add_of_norm_le_one` (471) and `…_of_norm_eq_one` (247) read on the graph as
**leaves with zero premises**, and two `ModularCurve` Tate-slot rows (704, 919) cite them. Their proofs
consume a closed theory body the port has never homed: 269 absent declarations over 11 pin modules
(6,031 lines) behind the four rows, and behind *that* 17 theorem nodes / 22,049 lines which the citation
graph cannot see at all (§5.7), because every path runs through a `Definitions/` import.

So the four rows are 2,341 silo of statement over ≈6,000 lines of definition and a 22,000-line body: a
**column**, not a row. Deferring them is a decision with a name (`XMult`) and it is unchanged.

## 5. What the instruments cannot see

1. **Leaves.** `--ready` drops graph leaves. Pair it with `--include-leaves`; the two `TateCurve` roots
   and (until this wave) two `NumberField` rows are leaves, and a plain read hides them.
2. **The `Definitions` closure is module-granular and over-counts — in both directions.** Every absent
   declaration of every `Def_*` module a proof imports is charged to the row: `Def_AlgebraicCurve_DivisorClassGroup`
   is *one* absent declaration sitting in the closure of 63 rows, and a 33-declaration module is charged in
   full to every row whose proof imports it, however few of its declarations that proof names. The
   opposite error is the dangerous one: the G1 wave's def gate
   was **three** modules, not the two the closure named, because `Def_LanglandsTunnell_NormClass` builds on
   a ray-symbol section that the port's `NarrowRayClassGroup.lean` declared as an **empty `section Symbol`**
   — 22 declarations that no instrument counts, because the module reads as ported on its other names.
   **Read the def gate one import deeper than the closure, and by statement.**
3. **`private` twins read as ported.** `frontier.py` scans private port declarations, so a pin node whose
   last name the port holds privately reads as ported. `FrobeniusDensity.tailSum_le` (158 silo) was such a
   row for three whole sets; the correction is `--unport NAME`, and the fix is a *promotion* (restate it
   publicly at the pin's signature in the module that already proves it), not a port. Quote the corrected
   figure and say which names were unported.
4. **Namespace twins read as ported, and a bare-`Prop` statement makes it worse.** `ModularForm.
   exists_basis_gamma1_…qCoeff_mem_range_ratCast` is satisfied by its `CuspForm` twin, which is strictly
   narrower — the pin's parallel `ModularForm` column (6 nodes / 3,778 lines) is still **unported** and
   invisible to every read. A statement-level premise check is the only instrument that sees it; run it
   per *cluster*. And the check has a failure mode of its own: a declaration whose signature is just
   `: Prop` (the six `def … : Prop` dictionary entries of `Def_HeckeGalois_EichlerShimura`, for instance)
   matches every other `def … : Prop` in the tree, so a twin scan credits it to an unrelated subject's
   definition and the declaration reads as ported when it is not. Read a twin hit on a degenerate
   statement as "no information", and confirm the home before trusting a credit.
5. **Declaration *kind* is part of a statement.** `check_port`'s kind table equates `def`/`theorem`/`lemma`/
   `abbrev` but not `instance`. The pin declares `finite_G`/`fintype_G`/`instNormalRayClassSubgroup` as
   instances and every consumer unregisters them with `attribute [-instance]`; a port that drops the
   instance loses the wire match. The port's answer for the two `NormResidueChar` ones is to declare them
   as the pin's instances and unregister them once, in place.
6. **A scaffold reads as ported.** A module holding the row's statement with a `sorry` body satisfies the
   name tier, so any read taken while a wave is scaffolding is too optimistic by exactly that wave's rows.
   `--unport` each of them.
7. **The graph is definition-blind.** A theorem reached only through a `Definitions/` import has no
   citation edge from the target, so it is neither demanded nor avoided. The 17-node / 22,049-line body
   behind `XMult` (§4) is the measured case; the two `TateCurve` rows it hides read as leaves.

## 6. The definition layer: what is left

The wave that priced the remainder put the definition layer outside `XMult` and `Compat` at **277 absent
declarations over 19 pin modules**, and recommended cutting it as one order because it turns every
"def gate" column of the gaps to zero. **213 of them are now ported**, in eleven modules: the analytic
tail's three (the ray symbol 22, the norm class character 9, the norm residue character 30) and the
place-reduction and Hecke–Tate dictionaries (`EichlerShimura` 26, the cuspidal Hecke representation 27, the
`X_H` operator tails 7, `FrobeniusModL` 33, `QAdicPlaceMod` 33, `ReduceAt` 23). Two of the nineteen turned
out never to have been short (`XHHeckeOperator` 23/23, `X1HeckeOperator` 23/23): their "absent" counts in
the pricing came from a last-name read against a tree that had already been completed.

Left:

| module | absent | gate of |
|---|---:|---|
| `Def_AlgebraicCurve_JacobianH1Autoduality` | 37 | G12's Weil pairing (656) |
| `Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial` | 23 | the same row |
| `Def_FreyPackage_GaloisRep` | 3 | G5's `frobeniusQuadratic_tateModule_jOne` |
| `Def_ModularCurve_XH` | 0 | — the `tateEnd`/`tateGaloisRep`/`JHC` tail landed with the `X_H` operator work |
| the residue of modules at ≤ 9 | small | distributed |

plus the three columns the silo does not price: `XMult`'s 269 declarations (§4), the `ModularForm` twin
column's six nodes / 3,778 lines (§5.4, G8), and G10's `Def_Compat_Mathlib430` (23 declarations of vendored
mathlib-4.30 API, which is drift work rather than port work).

## 7. Carried, unresolved

Each of these is recorded with its price and trigger in [../../CARRY-FORWARD.md](../../CARRY-FORWARD.md);
they are listed here because each one makes a figure above an under-statement until it is closed.

1. **The prune decision** (§3). Holds 31 rows / 13,818 silo and the whole upper spine.
2. **The `XMult` decision** (§4). Holds 4 rows / 2,341 silo of statement over ~6,000 lines of definition
   and 22,049 lines of out-of-cone proof.
3. **G8's `ModularForm` twin column** (6 nodes / 3,778): six theorem nodes the port believes it has as
   `CuspForm` twins. Mechanical transcription, invisible to every read, and the six G8 rows are small once
   it lands.
4. **`Def_NumberField_RayCharacterData`'s tail**: `isParity_one_empty`, `isPrimitiveMod_top` (≈6 lines each,
   immediate from the definitions). No row of the closed G1 or of SET-AF129 uses them.
5. **`Def_ModularCurve_XH`'s tail is closed** — the `tateEnd`/`tateGaloisRep`/`JHC` trio landed with the
   `X_H` operator work once it turned out the pin's Tate module is already ported (`Elliptic/TateModule.lean`).
6. **`Def_ModularCurve_X1HeckeOperator` (4) and `Def_FreyPackage_GaloisRep` (3)**: no port home yet; the
   `X1` one has no wired module at all, and the `FreyPackage` one needs a home under
   `WeierstrassCurve/`. Both are cut by whichever order first needs them.
7. **`RamificationInertia` drift**: thirteen modules still spell `Ideal.inertiaDeg'` and friends. v4.34's
   `inertiaDeg` is a re-orientation, not a rename (`(p).inertiaDeg' P` became `P.inertiaDeg R`), and
   `Ideal.card_primesOverFinset_le_finrank` has no replacement declaration — its route is
   `Ideal.sum_ramification_inertia_eq_finrank` with the `Fintype (p.primesOver S)` instance. One pass, one
   order, whenever the drift list is next opened; `FrobeniusDensity/DegOneSumAsymptotic.lean` is the
   module in the D–S cone that carries eight of those warnings.
8. **Two stale artefacts of the waves that closed**: `RayClass/NarrowRayClassGroup.lean`'s header still
   says it carries the Ray symbol, which now lives in `RayClass/RaySymbol.lean` (one line of prose, and
   editing that file rebuilds the whole `CompletedRayL` cone); and `FrobeniusDensity/DegOneSumAsymptotic.lean`
   is still in `old_check_stmts.py`'s `PORT_FILES` although it is now wired — that list's ordering is
   load-bearing ("appended last so no earlier last-name match can flip"), so the deletion is not free.

## 8. How far it goes with both walls intact

The sharpest question to ask of this remainder is not "what is next" but **"where does it stop"**. Take the
two decisions as deferred — no `R_DS` ported, and the `XMult`/TateCurve body (§4) not homed — and measure
what is still reachable:

| | rows | silo |
|---|---:|---:|
| demand | 73 | 41,613 |
| held by the prune | 31 | 13,818 |
| held by the `XMult` wall | 36 | 22,537 |
| held by **both** | 9 | 3,460 |
| **reachable** | **15** | **8,718** (21 %) |

The 15, with what each is:

| silo | row | level |
|---:|---|---:|
| 1,181 | `exists_algHom_qExpFunctionFieldC_gammaH_eq_slot_and_diamondPullbackModL_eq_qTwist` | 1 |
| 1,129 | `exists_algHom_qExpFunctionFieldC_gammaH_coe_eq_div_of_map_eq_smul_qExpansion_slash` | 0 |
| 1,091 | `principal_le_closure_divisor_laurentIntegral_diamondAutHBar` | 0 |
| 1,070 | `exists_monoidHom_gamma0_algEquiv_qExpFunctionFieldC_zmod` | 0 |
| 861 | `exists_isDiamondPullbackModL_bot_forall_coe_mem_gammaH_iff` | 2 |
| 792 | `exists_injective_doubleCoset_forall_diamondPullbackModL_smul_place_eq_of_ord_neg` | 2 |
| 581 | `index_gammaH_le_finrank_adjoin_jqModC_qExpFunctionFieldC_residueField` | 1 |
| 478 | `DeligneSerre.isIrreducible_matrixRepresentation_of_tsum_norm_trace_sq_le_log_of_odd` | 0 |
| 446 | `exists_isDiamondPullbackModL_bot_of_natCast_ne_zero` | 1 |
| 283 | `DeligneSerre.exists_natCard_range_le_of_charpoly_frobenius_mem_of_upperDensity_le` | 0 |
| 271 | `DeligneSerre.exists_tsum_norm_qCoeff_sq_mul_rpow_le_log_of_weightOne_hecke_eigen` | 0 |
| 248 | `DeligneSerre.exists_finset_qCoeff_mem_of_upperDensity_le_of_weightOne_hecke_eigen` | 1 |
| 124 | `exists_transcendental_finrank_adjoin_eq_xHFunctionFieldC_of_not_dvd` | 0 |
| 100 | `finrank_gammaH_le_finrank_gammaH_residueField_of_not_dvd` | 2 |
| 63 | `exists_equiv_algHom_modularFunctionFieldFullC_of_transcendental_j` | 0 |

Nine of the fifteen (6,223 silo) are SET-AF129 order A and B, in the tree and being proved. **What is
left to dispatch is six rows / 2,495 silo**: `principal_le_closure…` (1,091), the three DeligneSerre head
premises 478, 283, 271, the upper-density row 248, and 124.

**What that stopping point is worth.** It closes the `X_H` q-expansion *dictionary* layer and the head's
whole analytic side — 478, 283, 271 and 248 are exactly the four non-residual premises of the head — and
it leaves every statement above them untouched. The port would then stand at 2,032 of the cone's 2,103
nodes with the head still unreachable.

**Why: the two walls are not independent obstacles, they are stacked.** The shortest path from the head
down to the TateCurve wall is

```
291 → 271(residual) → 455 → 319 → 727 → 121 → 308 → 267 → 689 → 789 → 1004 → 512
    → 642 → 812 → 445 → 590 → 1091(qTwist) → 919 → 471
```

— that is, **the genus/ord-census ladder is a premise of the 727-line assembly row, and the ladder is
under the `XMult` wall.** So the ladder is not a prune-free main course after all: only its *bottom*
(1070/446/581/861/100/124 and the two dictionaries) is free of both walls, and every rung from 512 upward
needs `exists_point_tateBase_qTwist_eq_add_of_isPrimitiveRoot` (1,091), which needs the two
`TateCurve.point_mul_…` rows. A previous read of this section called the ladder "21 rows / 15,003, free";
that was measured with the prune as the only gate and is wrong by 15 rows / 6,285 silo.

**So the decisions are not symmetric and not independent.** Paying `XMult` (≈6,000 definition lines +
22,049 out-of-cone proof, §4) opens 27 rows / 19,077 and leaves the head held by the prune; paying the
prune along its modular supply (3,308, §3) opens 13 rows / 7,225 and leaves the head held by `XMult`;
paying both is what 291 needs. The cheapest genuine progress is therefore the six rows above — the head's
analytic side — and after them a decision, not a set.

**The six, as a set.** Five are free of both walls and one (`124`) is the `finrank` companion of `100`;
they are 2,495 silo, which is one order at the playbook's sizing, and 1,091 of it is a single row. They do
not form a chain: 478, 283, 271 and 124 are independent roots, 248 needs 271, and
`principal_le_closure…` needs only the (done) `finrank_gammaH_le_finrank…`. So it is four parallel
one-row orders plus a two-row chain, or one agent doing them in sequence.

## 9. Reproducing this note

Three instruments, all under `tools/deps/`, read the pin's docs-site graph
(`anthropics/fermats-last-theorem@aa2d8b3`, cloned at `~/proj/fermats-last-theorem`) and the port's
declarations; nothing here needs a Lean build. Run the shell from `tools/deps/`, the Python from the repo
root.

**0. The demand, and the port's frontier.** The one thing to get right is the `--unport` list: a module
holding a row's statement with a `sorry` body satisfies the name tier, so any row of a wave *in flight*
reads as ported (§5.6). Today that is the nine rows of SET-AF129 orders A and B; the figures below are the
read with those nine unported.

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0          # §0's read, + the shelf
python3 frontier.py --ds --list --top 0 --json > needed.json                       # §0's demand, by name
python3 ds_prunable.py                                                             # R_DS and its payout
```

`needed` reads **73 nodes / 41,613 lines** with those nine unported (64 / 35,390 once they land), and
`ds_prunable.py` prints the subject as **44 / 30,570 inside the cone** and **205 / 107,257 whole**; the
frontier's own `avoided R` line, 140 / 74,620, is the *unported* part of it.

**1. Everything else in this note** is one pass over the same graph: resolve each demanded row, take its
pin-citation closure, and compute levels, the two walls, and each route's closure. The script below
reproduces §1's ladder, §3's tier table and route prices, and §8's stopping point; it prints every figure
in those sections.

```python
"""Reproduce every figure in TOPIC-remainder-top-down.md.  From the repo root:
     python3 repro.py tools/deps/needed.json
where needed.json is `python3 frontier.py --ds --list --top 0 --json` run in tools/deps (with
--unport for any row currently scaffolded)."""
import json, sys, functools, collections
sys.path.insert(0, 'tools/deps')
import frontier, ds_prunable

fr = frontier.Frontier()
pay = fr.pay
root = pay.pid(ds_prunable.TARGET)
cone = fr.closure(root)
R    = ds_prunable.removed(pay, cone)          # the prunable subject, inside the D-S cone
n    = lambda S: f'{len(S):3d} nodes / {pay.total_lines(S):7d} lines'

print('R_DS in cone          ', n(R))
print('R_DS whole subject    ', n(pay.prunable(root, R)))

dem = [pay.pid(q) for q in json.load(open(sys.argv[1]))['needed']['names']]
Ds  = set(dem)
print('demand                ', n(dem))

# the ladder: longest path over the demand-restricted premise graph
intra = {i: [p for p in pay.cites(i) if p in Ds] for i in dem}
@functools.lru_cache(None)
def lvl(i):
    return 0 if not intra[i] else 1 + max(lvl(p) for p in intra[i])
h, s = collections.Counter(), collections.Counter()
for i in dem:
    h[lvl(i)] += 1; s[lvl(i)] += pay.lines(i)
print('roots                 ', len([i for i in dem if not intra[i]]))
print('levels                ', [(L, h[L], s[L]) for L in sorted(h)])

# the two walls
def below(i):                                  # the pin-citation closure of one row
    seen, st = set(), [i]
    while st:
        for y in pay.cites(st.pop()):
            if y not in seen:
                seen.add(y); st.append(y)
    return seen
WALL = {pay.pid('TateCurve.point_mul_eq_add_of_norm_le_one'),
        pay.pid('TateCurve.point_mul_eq_add_of_norm_eq_one')}
P = {i for i in dem if below(i) & R}
X = {i for i in dem if i in WALL or below(i) & WALL}
free = [i for i in dem if i not in P and i not in X]
print('held by prune         ', n(P)); print('held by XMult         ', n(X))
print('held by both          ', n(P & X)); print('reachable             ', n(free))

# the routes: what a block of the subject costs and what it unlocks (demand rows whose proof reaches it)
rev = collections.defaultdict(list)
for j in cone:
    for k in pay.cites(j):
        rev[k].append(j)
def unlocked(S):
    seen, st = set(S), list(S)
    while st:
        for m in rev[st.pop()]:
            if m not in seen:
                seen.add(m); st.append(m)
    return seen & Ds
ftj = pay.pid('ModularCurve.finite_torsion_jOne')
ab  = pay.pid('AlgebraicCurve.Pic0.abelJacobiCard_genus')
print('modular half          ', n(pay.closure(ftj) & R))
print('  + finite_torsion_jOne unlocks', n(unlocked((pay.closure(ftj) & R) | {ftj})))
print('cell/path column      ', n(pay.closure(ab) & R))
print('  unlocks             ', n(unlocked((pay.closure(ab) & R) | {ab})))
print('whole in-cone subject ', n(unlocked(R)))
```

Its output is the check: `R_DS` 44 / 30,570 and 205 / 107,257; demand 73 / 41,613; the ladder's buckets; the
walls at 31 / 13,818 (prune), 36 / 22,537 (XMult), 9 / 3,460 (both) and 15 / 8,718 reachable; the modular
half 9 / 3,228 unlocking 13 / 7,225; the cell/path column 31 / 24,565 unlocking 26 / 10,781; the whole
in-cone subject unlocking 31 / 13,818. §1's ladder is the same pass over the demand *after* SET-AF129
lands; §4's `XMult` figures (269 declarations, 17 out-of-cone nodes / 22,049) are the note's earlier
measurement, from the rows' `Definitions` closure rather than this graph, and are not reproduced here.

**2. The six rows that cite `R_DS`, and what each cites.** The `--ready` read names them, with their
premises, in its `withheld` block (text output, or `ready_rank.withheld` in `--json`): six rows, of which
this note's tiers A/B/C are the grouping.

**3. A row's definition gate** is *not* its `Definitions` closure (§5.2). Read it as "the identifiers the
pin's `S_` file uses that are declared in the pin's `Definitions/Def_*.lean` and have no port
declaration": for one row, intersect the `S_` file's identifier set with the last names of the pin's
`Definitions` corpus and subtract the last names of the port's declarations. Two caveats decide the
answer: a `private` port declaration counts as "absent" here but reads as ported to `frontier.py`, and a
pin declaration whose signature is a bare `: Prop` will collide with every other `def … : Prop` in the
port if the comparison is by statement rather than by name (§5.4).

**Not in this recipe**: the net line count of a branch (`port_advise` per set), the module home for a row
(the import-direction rule of [TOPIC-scoping-a-ds-set.md](TOPIC-scoping-a-ds-set.md) §4 decides it per
order), and the cut itself. The grouping of §8 is a reading of this graph plus the pin's
`Definitions`/`S_` files; a reviewer who disagrees with it is the authority.

# G1 — the analytic tail, and its seven rows

**Status: a plan for one gap (2026-11-30).** G1 of
[../deligneSerre/TOPIC-remainder-top-down.md](../deligneSerre/TOPIC-remainder-top-down.md) §2: the
`NumberField`/`GaloisRep` block that feeds **both** endgame consumers of the D–S head. This note
re-reads it against the tree as it stands, names the seven rows, the definition layer under them, and
the six homes. Figures are `tools/deps` on `anthropics/fermats-last-theorem@aa2d8b3` read through the
port's `mathlib v4.34.0` tree.

## 0. The read

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --unport FrobeniusDensity.tailSum_le
```

| | nodes | lines |
|---|---:|---:|
| `needed [F terminal]`, uncorrected | 79 | 46,122 |
| `needed [F terminal]`, corrected for the `tailSum_le` shadow below | 80 | 46,280 |
| **G1** | **7** | **4,667** |

The seven rows and their pin `S_` sizes:

| # | row | silo | premises | hops | kind |
|---|---|---:|---:|---|---|
| 0 | `FrobeniusDensity.tailSum_le` | 158 | none (leaves: `Def_FrobeniusDensity_PrimeSums`) | — | **shadow**, §1 |
| 1 | `NumberField.exists_continuousOn_exp_eq_rayClassLSeries` | 684 | none | leaf | graph leaf |
| 2 | `NumberField.ncard_primesOver_eq_finrank_of_isCyclotomicExtension_of_absNorm_modEq_one` | 233 | none | leaf | graph leaf |
| 3 | `NumberField.exists_forall_abs_tsum_absNorm_rpow_neg_sub_inv_finrank_mul_log_le_of_isCyclotomicExtension` | 923 | 7 (4 in G1, 3 ported) | 2 | the hub |
| 4 | `NumberField.sub_mul_log_le_tsum_ncard_isArithFrobAt_of_isCyclotomicExtension` | 429 | 2 | 1 | cyclotomic case |
| 5 | `NumberField.sub_mul_log_le_tsum_ncard_isArithFrobAt` | 1,295 | 1 | 1 | arbitrary `L/ℚ` |
| 6 | `GaloisRep.sub_mul_log_le_tsum_rpow_neg_of_frobenius_mem_of_surjective` | 945 | 2 (1 in G1) | 1 | quotient form |

The dependency DAG is a **path**, not a fan:

```
0 tailSum_le ─┐
              ├─→ 3 Hecke density ─→ 4 cyclotomic Chebotarev ─→ 5 Chebotarev (L/ℚ) ─→ 6 Galois
1 log Euler ──┤                                                                          (quotient)
2 split ──────┘
```

Rows 1 and 2 are the two `--include-leaves` leaves of the top-down note's §8.1; row 0 is a shadow that
every read so far has missed (§1). Only **rows 1 and 2 are mutually parallel** — everything else is one
chain, and the chain is why G1 cannot be fanned out.

## 1. The seventh row: a `private` twin that reads as ported

`frontier.py` scans the port's **private** declarations when it decides what is ported (its own
documented limit). The port holds `FrobeniusDensity.tailSum_le` as a `private theorem` inside
`FLTForHuman/NumberTheory/FrobeniusDensity/DegOneSumAsymptotic.lean:137`, re-derived there for the
`degOneSum_add_log_isBigO` chain. So the pin's node reads as ported and never appears on `needed`:

```
python3 frontier.py --ds --ready --include-leaves --top 0 | sed -n 6p         # 79 / 46,122
python3 frontier.py … --unport FrobeniusDensity.tailSum_le | sed -n 6p        # 80 / 46,280
```

`--unport` moves exactly one node in, `FrobeniusDensity.` 1 / 158, at distance 3. A `private` declaration
cannot be imported, so rows 3 and 4 cannot cite it as the pin does. **The fix is a promotion, not a
port**: restate it publicly at the pin's name and signature in the module that already proves it, and
let rows 3/4 consume it. This is a manager decision (playbook §3.4) and it is the first order of the
wave; the promotion is recorded on the row, not as a new module.

The same reading applied to G1's other premises found nothing else: the three ported premises of row 3
(`exists_differentiable_eq_rayClassLSeries_of_ne_one`,
`InfinitePlace.sign_norm_eq_prod_sign_embedding_of_isReal`,
`Complex.exists_norm_le_of_continuousOn_of_exp_eq_of_tendsto`) and row 6's
`ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure` are all public and all statement-checked.

## 2. The definition layer — three modules, not two

The top-down note prices G1's def gate as `LanglandsTunnell_NormClass` 9/9 and
`NumberField_NormResidueCharacter` 30/33. Re-read **by statement** (`twin_scan`'s checker, not last
names) and **one import deeper**, it is three modules:

| pin module | pin lines | public decls | missing in the port | needed by |
|---|---:|---:|---:|---|
| `Def_NarrowRayClassGroup` — the **Ray symbol** section | ~200 | 22 | 22 | via `Def_LanglandsTunnell_NormClass` |
| `Def_LanglandsTunnell_NormClass` | 292 | 9 | 9 | rows 2, 3 |
| `Def_NumberField_NormResidueCharacter` | 352 | 33 | 30 | row 3 |

The port's `NumberTheory/NumberField/RayClass/NarrowRayClassGroup.lean` carries the group, the
finiteness and the comparison with the class group, but its `section Symbol` and `section Packaging`
are **empty**: `raySymbol`, `raySymbolHom`, `raySymbolDescend`, `primeUnit`/`primeClass`,
`narrowRaySubgroupOf_le_ker_raySymbolHom` and `raySymbolIdealHom` were deferred. They are the pin's own
section, they were not counted anywhere (the module reads as ported because most of its names are),
and `Def_LanglandsTunnell_NormClass` is nothing but `raySymbol` applied to `normClass`:

```lean
def normClassChar {𝔣} (hq𝔣 : Ideal.span {(q : 𝓞 K)} ∣ 𝔣) : NarrowRayClassGroup K 𝔣 →* (ZMod q)ˣ :=
  raySymbolDescend K (normClass K q) (normClassKillsRay K q hq𝔣)
```

So the cheap reading ("only `absNorm_coprime_of_not_dvd` is needed") is wrong; the norm **character** is
what row 3 wants (`nu K m = normClassChar K m _`, `range_nu_le_U0`), and it pulls the whole symbol
section. That is the honest def gate: **61 declarations / ~840 pin lines**, not 39 / 644.

Two statements from `Def_NumberField_RayCharacterData` (`isParity_one_empty`, `isPrimitiveMod_top`) are
also absent (the port matched `IsPrimitiveMod` to an unrelated namesake in
`AlgebraicCurve/Canonical/AffineChart.lean`; the two lemmas have no namesake). **Neither row uses them**,
so they stay deferred with the rest of that module's tail — the module-level def gate over-counts there
(§8.2 of the top-down note).

One further adaptation is forced by the port and needs no module: the pin declares

```lean
instance finite_G : Finite (NarrowRayClassGroup K (fm K m))
noncomputable instance fintype_G : Fintype (NarrowRayClassGroup K (fm K m))
```

and every consumer immediately writes `attribute [-instance] … fintype_G … finite_G`. The port ports
them as **theorems** (`theorem finite_G`, `theorem fintype_G`) — same statement text, no global instance,
and the pin's own proofs do not use them as instances (only the `attribute` lines name them, and those
are build hygiene, not transcription). This is the port's existing convention for
`NarrowRayClassGroup.finite`, which is a theorem for the same reason.

## 3. The homes

| pin | pin namespace | port module | port namespace | why there |
|---|---|---|---|---|
| `Def_NarrowRayClassGroup` (symbol tail) | `NumberField.RayClass` | `NumberTheory/NumberField/RayClass/RaySymbol.lean` (new) | `NumberField.RayClass` | same subject as the group module, different mathematical role (§3.1 of the playbook) |
| `Def_LanglandsTunnell_NormClass` | `LanglandsTunnell.P2.Artin` | `NumberTheory/NumberField/RayClass/NormClassCharacter.lean` (new) | `NumberField.RayClass` | a character *of the narrow ray class group*; the pin's namespace is a column, not a subject |
| `Def_NumberField_NormResidueCharacter` | `NumberField.NormResidueChar` | `NumberTheory/NumberField/RayClass/NormResidueCharacter.lean` (new) | `NumberField.NormResidueChar` | the pin's own subject namespace, kept |
| row 1 | `NumberField` | `NumberTheory/NumberField/CompletedRayL/LogEulerProduct.lean` (new) | `NumberField` | the log of the Euler product of `rayClassLSeries`; the `CompletedRayL` shelf |
| row 2 | `NumberField` | `NumberTheory/FrobeniusDensity/CyclotomicSplit.lean` (new) | `NumberField` | a decomposition-law input to the density statements |
| row 3 | `NumberField` | `NumberTheory/FrobeniusDensity/HeckeDensity.lean` (new) | `NumberField` | Hecke's density theorem — the density subject |
| row 4 | `NumberField` | `NumberTheory/FrobeniusDensity/CyclotomicChebotarev.lean` (new) | `NumberField` | Chebotarev in the cyclotomic case |
| row 5 | `NumberField` | `NumberTheory/FrobeniusDensity/Chebotarev.lean` (new) | `NumberField` | Chebotarev for `L/ℚ`, the general case |
| row 6 | `GaloisRep` | `GaloisRep/Chebotarev.lean` (new) | `GaloisRep` | a statement about `Γ_ℚ →* Q`; the same shelf as `Prelude.lean`/`ConjFromFrobenius.lean` |

## 4. What the port already gives the proofs

The wave is *not* 4,667 lines of new analysis. Measured on the six `S_` files, the pin-only vocabulary
(a last name declared in the pin's `Definitions/` corpus with no port declaration) is:

| row | pin-only names it needs |
|---|---|
| 1 | none |
| 2 | `absNorm_coprime_of_not_dvd`, `absNorm_mem` |
| 3 | 18 of the `NormResidueChar` declarations + `absNorm_mem` |
| 4 | `absNorm_mem`, and the two instances it unregisters |
| 5 | nothing (the two instances again) |
| 6 | nothing (the two instances again) |

That is the whole def gate — one module's dictionary and the symbol under it. Everything else the six
proofs touch is mathlib or already in the port:

- **row 1** is self-contained and needs `CompletedRayL/` only. Its bridge (`term χ s I` as a sum over
  ideals) is already in the port as `rayClassLSeries_eq_tsum_chiIdeal`
  ([`RayCoefficients.lean`](../../FLTForHuman/NumberTheory/NumberField/CompletedRayL/RayCoefficients.lean)),
  stated over `(Ideal (𝓞 K))⁰`; the pin sums over all ideals with a vanishing `⊥` term, so the passage
  is `tsum_subtype` and `term_bot`. The Euler-product half (`Fac`, `lam`, `Lam`, `TN`/`SN`,
  `tsum_Fac_eq_prod`, `tendsto_tsum_Fac`) is **not** in the port and is the bulk of the 684 lines.
- **rows 3–6** stand on the ported Frobenius-density engine: `primeSum_toReal_add_log_isBigO`
  ([`PrimeSumAsymptotic.lean`](../../FLTForHuman/NumberTheory/FrobeniusDensity/PrimeSumAsymptotic.lean)),
  `degOneSum_add_log_isBigO`, `degOneAsymptotic`, `statement` — plus, after the promotion of §1,
  `tailSum_le`.
- **row 2** is mathlib API only (`Ideal.rootsOfUnityMapQuot_injective`,
  `Ideal.ncard_primesOver_mul_card_inertia_mul_finrank`, `Ideal.inertiaDeg'_eq_inertiaDeg`,
  `Module.natCard_eq_pow_finrank`) plus one pin lemma.
- **row 6** consumes the ported `ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure`
  ([`FrobeniusAtPlace.lean`](../../FLTForHuman/NumberTheory/FrobeniusAtPlace.lean)) and the ported
  `GaloisFactorsThroughFiniteLevel` (`GaloisRep/Defs/Residual.lean`).

## 5. The orders

Sequential, in this order; only orders D and 1 run together.

| order | content | pin lines | needs |
|---|---|---:|---|
| **P** | promote `FrobeniusDensity.tailSum_le` (§1) | 158 | — |
| **D** | the three def modules (§2), 64 declarations | ~840 | — |
| **1** | row 1, `LogEulerProduct` | 684 | — |
| **2** | row 2, `CyclotomicSplit` | 233 | D |
| **3** | row 3, `HeckeDensity` | 923 | D, 1, 2, P |
| **4** | row 4, `CyclotomicChebotarev`, **and the engine module** `ArithFrobCount` (§7) | 429 + engine | 3, P |
| **5** | row 5, `Chebotarev` | 1,295 | 4 (engine from 4) |
| **6** | row 6, `GaloisRep/Chebotarev` | 945 | 5 (engine from 4) |

Row 5 is the largest and the least "analytic": it reduces an arbitrary `L/ℚ` (and an automorphism
`σ : L ≃ₐ[ℚ] L`) to the cyclotomic case of row 4 through the displacement ideal
`Ideal.span (range fun x => ι • x - x)` and the inertia of `σ`. Its proof's own imports are one theorem
(row 4) and mathlib, so it is a self-contained general-number-field argument.

**Row P landed (2026-11-30).** `FrobeniusDensity.tailSum_le` is now public at the pin's signature in
`NumberTheory/FrobeniusDensity/DegOneSumAsymptotic.lean`, the module carries the pin's six `spec-pin:`
files, and `check_port --force` reads `3 ok, 0 mismatch, 0 missing` on it — the private twin is the
promoted declaration, not a re-proof. Two loose ends recorded rather than taken:

* the module still carries **eight** `RamificationInertia`-drift warnings (`Ideal.inertiaDeg'` and its
  three companions, `Ideal.card_primesOverFinset_le_finrank`, and the deprecated import of
  `Mathlib.NumberTheory.RamificationInertia.Basic`, which is a whole `deprecated_module`). An attempt to
  clear them was reverted: v4.34's `inertiaDeg` is **not** a rename of `inertiaDeg'` — the old API is
  `(p : Ideal R).inertiaDeg' P` (base prime first, extension ideal second) and the new one is
  `P.inertiaDeg R` (extension ideal as the receiver), so every call site is a re-elaboration and not a
  substitution; and `card_primesOverFinset_le_finrank` has **no replacement declaration** — its
  deprecation names the whole module, and re-deriving it from `sum_ramification_inertia_eq_finrank`
  needs a `Fintype (p.primesOver S)` instance that mathlib does not supply. That is a tree-wide drift
  item (13 modules use `inertiaDeg'`), so it goes to the `RamificationInertia` pass, not into this wave;
* the module is still in old_check_stmts.py's `PORT_FILES`. Removing it is not free: that list's ordering
  is load-bearing ("appended last so no earlier last-name match can flip"), and `check_port` now checks
  the module anyway.

**Row D landed (2026-11-30).** The three definition modules are in the tree and statement-checked against
their pin files: `RayClass/RaySymbol.lean` (22 ok), `RayClass/NormClassCharacter.lean` (9 ok),
`RayClass/NormResidueCharacter.lean` (33 ok), all `0 mismatch, 0 missing`, silent. Three adaptations are
in the headers: the symbol section lives in its own module and the group module keeps the carrier; the
pin's `LanglandsTunnell.P2.Artin` namespace becomes `NumberField.RayClass` (last names unchanged); and
`finite_G`/`fintype_G` are the pin's instances **unregistered once in place** instead of at every
consumer, because `check_port` compares declaration kinds and the pin's consumers all unregister them.

**Row 1 landed (2026-11-30).** `NumberField.exists_continuousOn_exp_eq_rayClassLSeries` is proved in
`NumberTheory/NumberField/CompletedRayL/LogEulerProduct.lean` (595 lines, 60 declarations: 57 public + 3
private), `check_port` `57 ok, 0 mismatch, 0 missing`, silent, axioms clean. The whole pin engine is
ported at the pin's names in `NumberField.RayEuler`; the headline is the pin's `main`.

Two measured deltas, both of which shrink the row:

* **The pin's `LSeries` bridge is not transcribed.** Its 13 declarations (`rayZetaEquiv`,
  `rayZetaCoeff_eq_card`, `sum_mul_rayZetaCoeff_eq`, `coeff`, `rayZetaCoeff_le`, `summable_rayZetaCoeff`,
  `rayClassLSeries_eq_LSeries`, `term_LSeries_eq`, …) *are* the port's
  `rayClassLSeries_eq_tsum_chiIdeal` in `CompletedRayL/RayCoefficients.lean`, stated over
  `(Ideal (𝓞 K))⁰` for `1 < s.re`. What remained is the passage to all ideals at real `s > 1`, which is
  the pin's own `rayClassLSeries_eq_tsum` (statement verbatim) via `tsum_subtype` + `term_bot`.
* **The pin's `Fac`-factorisation is not transcribed either**: `consFactored`,
  `consFactored_injective`, `consFactored_surjective`, `consFactoredEquiv` are already public in
  `FrobeniusDensity/PrimeSumAsymptotic.lean`, over the pin's own carrier `T × ℕ`-style index
  (`{I : Ideal (𝓞 K) // IsFactoredBy T I}`, which is the pin's `Fac T := {I | IsFactoredBy T I}` as a
  subtype), and `tsum_Fac_cons` consumes them from there. One import was added for it.

So 58 of the pin's 76 names are declared; the 18 absent are the 13 bridge names, the 4 `consFactored*`,
and `solution`. This is the §4 claim measured: the port's `CompletedRayL` shelf is most of the row.

**Row 3 landed (2026-11-30).** `NumberField.exists_forall_abs_tsum_absNorm_rpow_neg_sub_inv_finrank_mul_log_le_of_isCyclotomicExtension`
is proved in `NumberTheory/FrobeniusDensity/HeckeDensity.lean` (994 lines against the pin's 923; 43 public
declarations = the pin's 42 engine names in `NumberField.HeckeDensity` + the row), `check_port`
`43 ok, 0 mismatch, 0 missing`, silent, axioms clean, and it needed **no** heartbeat bump — the pin's
`maxHeartbeats 1600000` above `main` is neither transcribed nor needed at the port's 4M library budget.
Its proof added 14 imports, five of them mathlib modules the pin's blanket `import Mathlib` hides
(`DirichletCharacter/{Bounds,Orthogonality}`, `FiniteAbelian/Duality`, and
`RootsOfUnity/AlgebraicallyClosed` **plus** `Analysis/Complex/Polynomial/Basic` for the `ℂ`
`HasEnoughRootsOfUnity` instance), and its only structural deltas are `omit … in` on seven declarations
(not statement text, all still `ok`) and the port's explicit `F`/`m` binders in the `PrimeNormSum` tail
API.

That closes the bottom of G1: rows 0/1/2 are the two leaves and the promotion, and row 3 is the hub that
consumes all of them plus three already-ported premises. **Nothing in rows 1–3 needed
`Def_NumberField_RayCharacterData`'s two deferred lemmas** — so that entry is now the whole remaining
surface of the definition layer.

**Row 5 landed (2026-11-30).** `NumberField.sub_mul_log_le_tsum_ncard_isArithFrobAt` — Chebotarev for an
arbitrary `L/ℚ` — is proved in `NumberTheory/FrobeniusDensity/Chebotarev.lean` (1,176 lines against the
pin's 1,295: 1 public row + 27 `private` helpers), `check_port` `1 ok, 0 mismatch, 0 missing`, silent,
axioms clean. It is the row where the wave's engine investment paid: the pin's `OverPrime`/`Ramified`/
`CountingSets`/`Crude` blocks (23 declarations) were deleted and imported from `FrobCount` instead, and
the row's own content is the `Tower` block (Frobenius up and down a tower `L ⊂ L'`), the cyclic count, the
cyclotomic character and the density assembly. Its v4.34 adaptations are all on `private` declarations:
`FixedPoints.subfield` → `IntermediateField.fixedField` (so the row's `IsGalois K L` goes through
`IsGalois.of_fixed_field` rather than instance search), `exists_ker_smul_eq`'s new `Algebra.IsInvariant`
argument, and `Polynomial.IsSplittingField` as a predicate.

**Row 6 landed (2026-11-30): G1 is closed.** `GaloisRep.sub_mul_log_le_tsum_rpow_neg_of_frobenius_mem_of_surjective`
is proved in `GaloisRep/Chebotarev.lean` (841 lines against the pin's 945: one public row and 29 `private`
helpers), `check_port` `1 ok, 0 mismatch, 0 missing`, silent, axioms clean — and the pin's proof needed
**no** mathematical adaptation at v4.34, which is the first row of the wave of which that is true. Its 21
engine declarations were dropped and imported from `FrobCount`, so the pin's third copy of the
`OverPrime`/`Ramified`/`Counting` blocks is gone from the tree as well as from the demand. Two of its
`Counting` bounds are *not* engine copies — the pin states them against `Nat.card (F ≃ₐ[ℚ] F)` where the
engine states `Module.finrank ℚ F` — so they stay `private` under `_card` names.

**What the seven rows add up to.** `needed` 80 / 46,280 → **73 / 41,613**: 7 rows / 4,667 silo, and the
`NumberField` and `GaloisRep` namespaces leave the demand entirely. The wave's own reading was 4,509 silo
over six rows; the seventh (the `private`-twin promotion of §1) was invisible to every shelf.

**The one thing G1 does *not* close.** The head's analytic premises are `isIrreducible…` (478),
`natCard_range…` (283), `exists_tsum_norm_qCoeff_sq_mul_rpow_le_log_of_weightOne_hecke_eigen` (271) — the
weight-one `qCoeff` `tsum` bound — `exists_finset_qCoeff_mem…` (248) and the residual chain. G1 supplies
rows 3 and 6, which are the two analytic inputs of the cyclotomic/Chebotarev kind; the weight-one `tsum`
bound is a `ModularForms`-column node that **is not ported** and never was. It is `ready` now (all its
premises ported, 271 silo), and [../automorphicForm/SET-AF127.md](../automorphicForm/SET-AF127.md) §6
already named it as the natural next subject of that column: after G1 the three rows 478, 283 and 271 sit
on the ready shelf together, which is the first time the head's analytic side has been one order from
done.

**Row 2 landed (2026-11-30).** `NumberField.ncard_primesOver_eq_finrank_of_isCyclotomicExtension_of_absNorm_modEq_one`
is proved in `NumberTheory/FrobeniusDensity/CyclotomicSplit.lean` (266 lines, 1 public row + 2 `private`
engine lemmas), `check_port` `1 ok, 0 mismatch, 0 missing`, silent, `#print axioms` clean. Three deltas
are recorded in its header: the pin's deprecated `Ideal.inertiaDeg'` chain collapses to the single
`Ideal.inertiaDeg_eq_of_isMaximal`; the pin's private `card_le_of_forall_pow_eq` is not restated because
`FrobeniusDensity.card_le_of_forall_pow_eq` is already public; and the premise
`P2.Artin.absNorm_coprime_of_not_dvd` is the port's `RayClass.absNorm_coprime_of_not_dvd` — the first
consumer of the definition layer of §2.

**A watch item from row 2.** Its two private engine lemmas (`algEquiv_eq_of_apply_eq`,
`eq_of_pow_eq_one_of_sub_mem`) are pin-faithful *for that row*, but the pin carries the first again in
row 4's file — and there it is **general in the base field** (`{σ τ : L ≃ₐ[E] L}`) where row 2's copy
carries `[IsCyclotomicExtension {m} K L]`. So row 2's is the specialisation, not a duplicate: the general
form is declared publicly once, in the engine module of §7, and row 2's private copy stays. The second
lemma (`eq_of_pow_eq_one_of_sub_mem`) has two further pin consumers outside this gap
(`S_NumberField_exists_forall_pow_dvd_natCard_decomp_cyclotomicField_and_dvd_natCard_algEquiv` and
`…_isMulCommutative_algHom_cyclotomicField_ramificationIdx_eq_one_…`); it is re-homed when one of those is
cut, not before.

**The forecast once all seven land**, read with the correction of §1 applied
(`--unport FrobeniusDensity.tailSum_le` plus one `--port` per row):

| | before G1 | after G1 |
|---|---:|---:|
| `needed [F terminal]` | 80 / 46,280 | **73 / 41,613** |
| of which distance 1 / 2 / 3 from `F` | 69 / 5 / 1 | 68 / 3 / 2 |
| `NumberField.` in the demand | 5 / 3,564 | 0 |
| `GaloisRep.` in the demand | 1 / 945 | 0 |

So G1 removes **7 nodes / 4,667 lines** and the two namespaces leave the remainder entirely — the
`ModularCurve` column (54 rows / 35,112) is then 84 % of what is left, and the demand's distance profile
does not move: these were never on the `ModularCurve` ladder.

## 7. An engine block that rows 4–6 share

The pin's `S_` files for rows 4, 5 and 6 each carry a copy of the same arithmetic-Frobenius counting
engine — the primes over a rational prime (`overSet`), the count of those at which an automorphism is the
Frobenius (`frobSet`, `frobCount`), the counting bounds, and the ramification/displacement-ideal block
(`displacementIdeal`, `finite_setOf_inertia_ne_bot`, `ramifiedPrimes`, `inertia_eq_bot_of_notMem`). About
250 pin lines are duplicated three times, with the only real difference being the binder: row 5 writes
`ι : F ≃ₐ[K] F` and row 6 the `ℚ`-specialised `ι : F ≃ₐ[ℚ] F`.

The port writes it once: `NumberTheory/FrobeniusDensity/ArithFrobCount.lean`, namespace
`NumberField.FrobCount`, general `K` binders, created by order 4 and imported by 5 and 6 with their copies
deleted. This is the same move `GaloisRep/Prelude.lean` made for
`finite_range_of_factorsThroughFiniteLevel`, and the reason it is worth a module of its own rather than a
private block in row 4: three consumers, one of them two orders later.

## 6. Not in this gap

- **No prunable set.** Nothing in G1 touches `R_DS`: `ds_prunable.py` puts none of the seven in the
  avoided subject. The prune decision (§5 of the top-down note) does not enter here.
- **`isParity_one_empty` / `isPrimitiveMod_top`** (`Def_NumberField_RayCharacterData`) and the rest of
  that module's tail stay deferred; no row of G1 uses them.
- **`NumberField.exists_forall_le_tsum_absNorm_rpow_neg_of_isCyclotomicExtension`** — the sibling of
  row 3, `cited by 2`, and *outside* the D–S cone (`needed` does not carry it). It shares row 3's proof
  scheme but is not this wave's work; if it is ever cut, it is a second consumer of rows 1 and 2.
- **The `NumberField` 5 rows' `Definitions` closure over-counts** (`Def_AlgebraicCurve_DivisorClassGroup`
  and friends, 63 of the 89 rows): the closure figures on the top-down note's `gate` column are
  module-granular, and the per-row reading of §4 is the one to work from.

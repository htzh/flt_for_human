# SET-AF115 — the boundary set: the Bruhat–Eisenstein coefficient bounds, the maximal-compact Weyl limits, and Poisson summation on Schwartz–Bruhat

**Status: landed (2026-11-28).** The next set of the AF column in the D–S cone,
scoped per [../deligneSerre/TOPIC-scoping-a-ds-set.md](../deligneSerre/TOPIC-scoping-a-ds-set.md)
with `--include-leaves`. SET-AF114 left a ready shelf of **8 rows / 3,000 silo**, four of which it had
made ready itself; this set cuts **ten rows, 2,450 silo**, in three orders — the ready four and the two
forecast rings they unlock, one module per story, **two promotions**.

| # | order | rows | silo | module(s) |
|---|---|---:|---:|---|
| A | the Bruhat–Eisenstein coefficient bounds | 3 | 1,392 | `AutomorphicForm/Adelic/BruhatEisensteinContinuation.lean` (new) |
| B | the Weyl limit at `s = 1/2` for a maximal-compact element | 4 | 856 | `AutomorphicForm/Adelic/WeylIntertwiningTendstoMaximalCompact.lean` (new) |
| C | Poisson summation on the Schwartz–Bruhat space | 3 | 202 | insertion into `NumberTheory/AdelicFourier/PoissonNormalized.lean` |
| **total** | | **10** | **2,450** | 2 new modules + 1 insertion + 2 promotions |

§0 the read; §1 the stories; §2 the scaffolds; §3 homes; §4 ground prep (the promotions); §5 what is
**not** cut, and why; §6 traps; §7 gates; §8 reproduce and the forecast; §9 the landing.

## 0. The read

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json > build/shelf14.json
python3 frontier.py --selfcheck
```

The 20-name unport correction list of SET-AF109 (`lean/tmp/af108/unport_final.txt`) is **again
identical** on this shelf — the corrected read (`build/shelf14_corr.json`) reproduces the plain read,
so there is one set of figures:

| figure | value |
|---|---:|
| `needed [F terminal]` | **189 / 120,499** |
| frontier (union) | 2,251 / 1,012,015 |
| ready rows, all namespaces | **8 / 3,000** |
| leaves, all namespaces | **5 / 13,761** |
| withheld by the FR-0044 guard | 6 / 1,970 |
| cone / avoided | 2,103 / 982,173 · 140 / 74,620 |

**`--selfcheck` is INCONSISTENT**, still the same twenty names (the MD-005 phi-family inventory,
MD-007, `ncard_fibSet`); no AF shelf row is affected.

**The AF ready shelf, quoted whole** (rank by silo; `prem` = graph premises, `lev` = leverage
cone/project):

| row (prefixes dropped where noted) | silo | prem | lev | what it is |
|---|---:|---:|---:|---|
| `WeierstrassCurve.bijOn_cyclicQuotientJ_isRoot_modularPolynomial_of_transcendental_j` | 1,133 | 20 | 1 / 5 | deferred (§5) |
| `AutomorphicForm.exists_whittakerCoefficient_bruhatEisenstein_continuation_summable_norm_tsum_le_rpow_neg_of_isArchKFinite_family` | 872 | 13 | 1 / 1 | **A**: the coefficient `∑'` norm bound |
| `AutomorphicForm.tendsto_…_of_mem_maximalCompactAt_singleton` | 480 | 9 | 1 / 1 | **B**: the Weyl limit at `maximalCompactAt K {v}` |
| `AutomorphicForm.tendsto_…_of_mem_maximalCompactAt_empty` | 168 | 3 | 1 / 1 | **B**: at `maximalCompactAt K ∅` |
| `NumberField.AdelicFourier.tsum_translate_eq_inv_measure_mul_tsum_fourierIntegral` | 145 | 6 | 1 / 1 | **C**: Poisson summation, with the translate |
| `TateCurve.lineCoeff_eq_zero` | 142 | 3 | 1 / 1 | deferred (§5) |
| `ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` | 36 | 2 | 1 / 3 | deferred (§5) |
| `ModularCurve.rep_tateModule_jOne_comm` | 24 | 1 | 1 / 6 | deferred (§5) |

**The forecast rings.** With the four cuttable rows ported (`--port`), three more become ready —
`exists_analyticOnNhd_bruhatEisenstein_sub_constantTerm_norm_le_rpow_neg_…` (274),
`tendsto_…_sub_apply_one_…_of_flat_family` (123), `tsum_eq_inv_measure_mul_tsum_fourierIntegral` (21) —
and with those, three more: `exists_analyticOnNhd_sub_one_half_mul_bruhatEisenstein_norm_le_archHeight_pow_…`
(246), `tendsto_…_sub_apply_one_nhds_zero_of_mem_maximalCompact` (85),
`tsum_sub_inv_measure_mul_integral_eq_inv_measure_mul_tsum_fourierIntegral_ne_zero` (36). The set cuts
all ten, **2,450 silo**, one module per story; the forecast read with all ten landed is
`needed 179 / 118,049` — ten nodes and 2,450 lines, the cut's own figure.

**The premise audit was run before the cut** (FR-0338): 63 premise edges over the ten rows, all
`ported` except three families of statement-identical shadows — `norm_apply_eq_one_of_isGlobalAddChar`
(×3, the known notation artefact), `su(mmable)_translate_of_mem_schwartzBruhat` and
`integrable_of_mem_schwartzBruhat` (port **generalisations** over a general carrier `𝔸`, applied at the
pin's arguments) — and the in-set premises, which this set ports. The def layer is `ok` everywhere (the
`part` rows are structure fields, as in the previous sets).

## 1. The stories

### A — the Bruhat–Eisenstein coefficient bounds (1,392)

For a `K`-finite smooth family `φ` of induced sections, the Bruhat–Eisenstein continuation
`E s = φ s + ∑' ξ, φ s (weyl * unipotent ξ * ·)` is meromorphic on the right half-plane, and this
order proves its three norm statements, in the pin's own chain:

* **872**: there are a compact set `C` of parameters, a fractional ideal `I` and an archimedean height
  `yB` with the `diagOne` coefficients of `E s` summable under a majorant
  `c * height^{-N} * |N ξ|^{-k}` — the coefficient decay that makes the Fourier expansion locally
  uniform (the pin's `NCTProof` block: `Eis`/`xB`/`yB`, the Iwasawa formula, `exists_summable_majorant`,
  `exists_tsum_norm_le_mul_rpow_neg`, `main`);
* **274**: `E s - constantTerm(E s)` is analytic on `Re s > 1/2` and bounded by a negative power of the
  height (the pin's `B2Proof`: `isIdeleClassChar_one`, `closedBall_subset_re_pos`, `main`);
* **246**: `(s - 1/2) * E s` is analytic and bounded by a power of the archimedean height (the pin's
  `BoundMSkeleton`: the three `rpow` lemmas, `norm_etaFst/Snd_one`, `norm_apply_borel_mul_eq`).

The chain is visible in the premises: 274 consumes 872, and 246 consumes 274. The port's previous set
supplies the continuation of the `diagOne` coefficient (872's first premise), and the port already has
`isUnitaryChar_one`, `isInducedSection_finset_sum`, `eq_of_isInducedSection_of_eqOn_K`, `isK_mul`,
`isClosed_adelicBorel`, `whittakerCoefficient_mul_right`, `centralScalar_mul_comm`,
`apply_unipotentGL2_mul_of_isInducedSection` and the pin's `Eis` (= `EisensteinGeneral.Unfolding.bruhatSeries`).

### B — the Weyl limit at a maximal-compact element (856)

Both of the previous set's vanishing rows have `k` pinned to a single supported place or the local Weyl
element. This order lifts them to `k ∈ maximalCompactAt K S`:

* **480**: `S = {v}` — the pin's `FinOneKit` decomposition of `k` into an archimedean-supported part
  and a local Weyl translate, with the `atPlace` dictionary (`atPlace`, `atPlace_apply`,
  `atPlace_mem`, `atPlace_entry`, `atPlace_unipotentGL2`, `splice_self_apply`) and the
  `weylIntertwiningIntegral` translate laws;
* **168**: `S = ∅` — `k` is archimedean-supported everywhere and the `archSupportedAt` row applies
  (`A6Kit`: `glInfinite_ext`, `adelicGL2_ext`, `eq_one_of_forall_archComponent_eq_one`);
* **123**: the difference `W(φ s, k) - W(φ s, 1)` itself, for a flat family and arbitrary `k` in the
  maximal compact at a finite set, by splitting `k` at its support;
* **85**: the same for `k ∈ maximalCompactAt` (the general form).

The port already carries the `atPlace` block publicly in `MaximalCompactFactors.lean`
(`atPlace`, `glArch_atPlace`, `finComponent_atPlace_self/of_ne`, `localEmbed_entries_integral`) and in
`WeylTranslateValues.lean` (`atPlace_entry`, `finComponent_atPlace_self`), and this set promotes the two
that were `private` there (§4).

### C — Poisson summation on the Schwartz–Bruhat space (202)

The pure-tensor Poisson summation row (`tsum_eq_inv_measure_mul_tsum_fourierIntegral_of_mem_pureTensorSet`)
holds on `pureTensorSet F`; the Schwartz–Bruhat space is its closure and the Fourier transform preserves
it (the previous set's unrestricted closure row), so this order lifts the identity to every
`f ∈ schwartzBruhat F` in the three forms the functional-equation argument consumes: with the translate
`x` (145), without it (21), and with the `ξ = 0` integral separated from the nonzero Fourier coefficients
(36).

## 2. The scaffolds

| order | module | statements | scaffold `check_port` |
|---|---|---|---:|
| A | `AutomorphicForm/Adelic/BruhatEisensteinContinuation.lean` | 3 | **3 ok** |
| B | `AutomorphicForm/Adelic/WeylIntertwiningTendstoMaximalCompact.lean` | 4 | **4 ok** |
| C | insertion into `NumberTheory/AdelicFourier/PoissonNormalized.lean` | 3 | **5 ok** (module) |

All elaborate at the 200 k edit-loop cap with only their `sorry`s. The generator is
`lean/tmp/af115/gen.py` (statements from the pin `Theorems/` wrappers, imports from the rows' premise
homes plus the AF base); the insertion's three statements are written by hand at the end of the module,
in its own dotted-name convention, with the three `spec-pin:` pairs added to its header and two imports
(`AdelicFourier/Space`, `AdelicFourier/SchwartzClosure`) — nothing imports `PoissonNormalized`, so the
cascade is nil.

## 3. Homes

| row | premises' homes | why this home |
|---|---|---|
| A | `WhittakerDiagOneContinuation`, `WeylIntertwiningContinuation`, `WeylIntegrable`, `InducedSectionKRegular`, `InducedSectionSpan`, `KfSmoothSpan`, `AdelicIwasawa`, `BruhatEisenstein{,Decomposition}`, `Cusp/UnramifiedPackage`, `EisensteinGeneral/Unfolding`, `ArchIntegralBound`, `NumberField/AdelicCompactness`, `MixedEmbedding` | new, above the whole Bruhat–Eisenstein and `diagOne`-continuation machinery; the subject *is* the Bruhat–Eisenstein continuation's coefficient theory |
| B | `WeylIntertwiningTendsto`, `MaximalCompactFactors`, `InducedSectionMaximalCompact`, `WeylTranslateValues`, `EulerProductMeromorphic`, `RankinSelbergEulerProduct`, `EisensteinGeneral/ArchIntegralBound`, `LSeries/DedekindZeta*` | new, above the previous set's `WeylIntertwiningTendsto` and the maximal-compact factor dictionary; an insertion into `WeylIntertwiningTendsto.lean` would be a cycle (`MaximalCompactFactors` is below it) |
| C | `Space`, `SchwartzClosure` (the previous set's closure row), `NonzeroTrace`, `PureTensorPoisson`, the module's own pure-tensor row | **insertion**: the module's subject is exactly the normalized Poisson summation, its pure-tensor row is the premise, and nothing imports it |

All three are checked for import direction and for the wire (§3 of the scoping note): each new module
carries its own `spec-pin:` pairs; the insertion adds three to a module that already carries two.

## 4. Ground prep — 2 promotions

`port_advise`'s *only as a port-private declaration* block names three; two are promoted (the third,
`FinOneKit.atPlace`, is already **public** in `MaximalCompactFactors.lean` — the pin's other `atPlace`
copy, `private` in `Cusp/LevelOneObstruction.lean`, is a different declaration):

| module | promoted | `check_port` before → after |
|---|---|---:|
| `AutomorphicForm/Adelic/MaximalCompactFactors.lean` | **2** (`finEntry_eq`, `adelicGL2_ext` — the finite-component and full-matrix extensionality lemmas the pin states in both maximal-compact rows) | 12 ok → **14 ok** |

Both keep the pin's `variable {F : Type} [Field F] [NumberField F]` section shape (the FR-0344 lesson),
and the module's wire gains the two pin `S_` files that state them, so the checker diffs them directly;
`0 mismatch / 0 missing`.

## 5. What is not cut, and why

* **`WeierstrassCurve.bijOn_cyclicQuotientJ_isRoot_modularPolynomial_of_transcendental_j` (1,133)** —
  still false ready: its premise `ModularCurve.ModularPolynomialData.dvd_resultant_of_mul` has no port
  declaration and its own premise `phiIrreducible_all` is an MD-005 false marker (CARRY-FORWARD).
* **`ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` (36)** — false ready (shadow premise);
  CARRY-FORWARD since SET-AF102.
* **`TateCurve.lineCoeff_eq_zero` (142)** and **`ModularCurve.rep_tateModule_jOne_comm` (24)** —
  definition-layer gates (CARRY-FORWARD, SET-AF112).
* **The five leaves** (13,761 silo) — definition-layer gates.
* **The next rings and the two large rows.** After this set the ready shelf is
  `NumberField.TateGlobal.zetaIntegral_meromorphic_continuation_fe` (**7,689**),
  `AutomorphicForm.norm_tsum_sub_average_le_mul_inv_archHeight_pow_of_isFactorizableTestFn` (**1,707**),
  and `tendsto_…_sub_apply_one_…_of_isArchKFinite_family` (253). The first is four times the largest
  order this column has written and needs its own scoping pass (an engine split, not a work order);
  the second is a single 1,707-line analytic row and is the natural next headline.

## 6. Traps for this set

1. **A is a chain of three rows in one module.** 274's proof consumes 872's headline, and 246's
   consumes 274's; write them in that order in one file, with 872's `NCTProof` engine private (the pin
   states all of it `private`) and 274's/246's pin-public helpers public (`B2Proof.*`,
   `BoundMSkeleton.*`).
2. **A's `Eis` is the port's `EisensteinGeneral.Unfolding.bruhatSeries`** (a `def`, binder spelling);
   the advise's pointer is the body check, not a rename.
3. **The 19 port substitutes** (`isUnitaryChar_one`, `isInducedSection_finset_sum`,
   `eq_of_isInducedSection_of_eqOn_K`, `isK_mul`, `isClosed_adelicBorel`,
   `apply_unipotentGL2_mul_of_isInducedSection`, `whittakerCoefficient_mul_right`,
   `centralScalar_mul_comm`, `hasProd_of_hasProd_inv`, `integrables_*`, `localEmbed_entries_integral`,
   `glArch_atPlace`, `finComponent_atPlace_of_ne`, `atPlace`/`atPlace_entry`, `finComponent_atPlace_self`,
   `glArch_ext`, the `integrable_fourierIntegrand`) — import them, do not re-prove; the exact
   pin-name → port-name table is `tools/deps/build/af115_advise.json`'s `substitutions`. Two of them
   (`finEntry_eq`, `adelicGL2_ext`) are this set's promotions (§4).
4. **C's three rows are `f ∈ schwartzBruhat` versions of a `pureTensorSet` lemma**: the induction is
   `schwartzBruhat_induction` over the generating pure tensors, and the generalised
   `summable_translate_of_mem_schwartzBruhat` / `integrable_of_mem_schwartzBruhat` take a general
   carrier `𝔸` — instantiate at `AdeleRing (𝓞 F) F`, do not restate.
5. **B's 480 row declares 16 public helpers** (`FinOneKit`): the port already has most of them public
   (`MaximalCompactFactors`, `WeylTranslateValues`), so import; the pin-public ones *not* in the port
   (`atPlace_mem`, `atPlace_mem_adelicBorel`, `atPlace_unipotentGL2`, `splice_self_apply`,
   `weylIntertwiningIntegral_unipotentGL2`, `weylIntertwiningIntegral_mul_right`) must be written public.
6. **Do not edit `MaximalCompactFactors.lean`** — the promotions are done; if a name is still
   `private`, report it.

## 7. Gates

Per order: `check_port` **0 mismatch / 0 missing** with every added declaration `ok` (A target 14,
B target 21, C target 7 — the pin's public surfaces); the module's own `lake build` under
`flock`/`timeout`, silent; `#print axioms` on every headline → `[propext, Classical.choice,
Quot.sound]`; `dedup.py` / `move_dead.py`; the set-end consumer zone in `spec/` is the manager's. No
tree build.

## 8. Reproduce

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json > build/shelf14.json
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json \
  $(printf -- '--port %s ' $(cat ../../lean/tmp/af115/rows.txt)) > build/shelf14_af115.json
python3 port_advise.py $(sed 's/^/--nodes /' ../../lean/tmp/af115/rows.txt | tr '\n' ' ') \
  --json build/af115_advise.json
```

The measured substitutions: **19 declarations already in the port (≈145 lines)**, 5 binder-variant
pointers, 1 shared pin-public helper (`isUnitaryChar_one`, 3 copies in the pins, one home in the port)
and **2 promotions**.

The post-landing read is the same command on the landed tree (`build/shelf15_final.json`):
`needed [F terminal]` **179 / 118,049**, ready **7 / 10,984**, leaves 5 / 13,761, withheld 6 / 1,970
(§9).

## 9. The landing, measured

**Status: landed (2026-11-28).** Three orders, ten rows, two new modules, one insertion, two
promotions.

| order | module | lines | declarations | `check_port` |
|---|---|---:|---|---|
| A | `AutomorphicForm/Adelic/BruhatEisensteinContinuation.lean` (new) | **1,361** | 12 public + 25 `private` | **12 ok** |
| B | `AutomorphicForm/Adelic/WeylIntertwiningTendstoMaximalCompact.lean` (new) | **806** | 12 public + 1 `private` | **12 ok** |
| C | `NumberTheory/AdelicFourier/PoissonNormalized.lean` (insertion) | +156 | +6 public | **8 ok** |
| — | promotions (§4) | 0 new | +2 public | **14 ok** |
| — | `spec/SetAF115Consumer.lean` (2 zones) | 118 | consumer, not wired | **silent** |

**2,323 lines** of new module code for 2,450 pin lines (0.95×), the highest reuse ratio of the column
so far — the set is almost entirely consumer work. Every file `0 mismatch / 0 missing`, silent at the
200 k edit loop, its own `lake build` exit 0 under `flock`, `move_dead` **0 declarations** in all three,
`dedup --within` **0 clusters** and `dedup --cross` over the three modules **0 clusters**. The ten
headlines' `#print axioms`: exactly `[propext, Classical.choice, Quot.sound]`, no `sorryAx`.

**The consumer zone** (two zones, no `#check`s): (1) **B with AF114's `Mreg`**: the regularised Weyl
difference `Mreg s k - Mreg s 1` vanishes at `1/2` along `Re s > 1/2` for *every* `k` in the
finite-integral part of `GL₂` with row-isometric archimedean components — the previous set's
single-place statement lifted to the maximal compact; (2) **C with AF114's closure**: Poisson summation
applied to the Fourier transform itself, `∑' ξ 𝓕f(ξ) = covolume⁻¹ ∑' ξ 𝓕𝓕f(ξ)`, the step the
functional-equation argument iterates.

**Plan vs actual.**

* **The measured saving is exactly the set's silo.** `needed [F terminal]` **189 / 120,499 →
  179 / 118,049**: ten nodes and **2,450 lines**, the cut's own figure. Nothing dragged an
  out-of-scope premise.
* **The two promotions paid twice.** `finEntry_eq`/`adelicGL2_ext` were imported by both B rows and
  by the A-chain's substitutes; the promotion left `MaximalCompactFactors.lean` at **14 ok** and B at
  12 public declarations rather than 21 (nine of the pin's 21 are now importable).
* **Order A is the set's only engine.** 25 `private` `NCTProof` declarations for 872 silo; its three
  headlines chain (274 consumes 872, 246 consumes 274) and each is a consumer of the previous set's
  continuation row. One heartbeat-shaped fix: the pin's `congr 1` in `Eis_unipotent_periodic` timed out
  at `whnf` and was replaced by the pin's own steps with the beta-redex stated literally — no cap
  raised, no ladder.
* **Order C was the cheapest and the most consequential.** 119 lines of code, and its 36-line
  `ξ = 0`-separated Poisson row unblocked both of the next shelf's big rows (§below).
* **`isUnitaryChar_one` was not restated** in order A: the port owns it at the pin's generic shape and
  the pin's three copies are one statement, so A declares 12 public declarations rather than the pin's
  raw 14 — the surface gate's question, answered on the record.

**Post-landing read.** `needed [F terminal]` **179 / 118,049**; ready **7 / 10,984** (was 8 / 3,000);
leaves 5 / 13,761 and withheld 6 / 1,970 unchanged. **Three rows / 9,649 silo became ready because of
this set**, and the two big ones are the next two headlines of the column:

| new ready row | silo | cites |
|---|---:|---|
| `NumberField.TateGlobal.zetaIntegral_meromorphic_continuation_fe` | 7,689 | C (`ξ = 0` Poisson) |
| `AutomorphicForm.norm_tsum_sub_average_le_mul_inv_archHeight_pow_of_isFactorizableTestFn` | 1,707 | C (`ξ = 0` Poisson) |
| `AutomorphicForm.tendsto_…_sub_apply_one_…_of_isArchKFinite_family` | 253 | B (the general difference row) |

The 7,689-line row is four times the largest order this column has written and needs its own scoping
pass (an engine split, §5); the 1,707-line row is a single analytic headline and is the natural next
set's centre. The 253-line row is the general family form of B's last row and is the cheapest next cut.

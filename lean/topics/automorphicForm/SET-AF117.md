# SET-AF117 — the right-convolution windows, and the partial Euler product

**Status: scaffolded (2026-11-29).** The next set of the AF column in the D–S cone, scoped per
[../deligneSerre/TOPIC-scoping-a-ds-set.md](../deligneSerre/TOPIC-scoping-a-ds-set.md) with
`--include-leaves`. SET-AF116 left a ready shelf of **10 rows / 10,773 silo** — its own landing added
**six** of them (§0). This set cuts **six rows, 9,438 silo**, in **five orders over two waves**: the four
automorphic right-convolution rows (all of them) and the partial Euler product (the biggest row in the
column, and the D-series step downstream of SET-AF116's D2 zeta continuation).

| # | order | rows | silo | lines to write | module(s) |
|---|---|---:|---:|---|
| A | right convolution on centre-cut Siegel windows | 3 | 2,508 | ≈1,500 | `AutomorphicForm/Adelic/RightConvSupBound.lean` (new) |
| B | the decay at the high cusp ends | 1 | 268 | ≈250 | `AutomorphicForm/Adelic/RightConvCuspDecay.lean` (new) |
| C | the Euler product × Weyl integral at `1/2` | 1 | 304 | ≈300 | `AutomorphicForm/Adelic/WeylEulerProductTendsto.lean` (new) |
| D1 | the partial Euler product: the archimedean and finite material | 1 (part) | — | ≈1,490 | `NumberTheory/NumberField/TateGlobal/PartialEulerProduct.lean` (new) |
| D2 | the partial Euler product: the unramifiedness and the headline | 1 (part) | — | ≈1,320 | the same module (wave 2) |
| **total** | | **6** | **9,438** | ≈4,860 | 4 new modules |

**Two waves.** A, B, C and D1 are four disjoint new modules and go in parallel; D2 is issued only after
D1's report (it finishes the same module D1 starts, so the two orders are serialised by construction).

## 0. The read

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json > build/shelf17.json
python3 frontier.py --selfcheck
```

`--selfcheck` is **INCONSISTENT** again, and the twenty false-ported markers of SET-AF109
(`lean/tmp/af108/unport_final.txt`) are **identical** on this shelf, so there is one set of figures:

| figure | value |
|---|---:|
| `needed [F terminal]` | **176 / 108,400** |
| frontier (union) | 2,264 / 1,024,114 |
| ready rows, all namespaces | **10 / 10,773** |
| leaves, all namespaces | **5 / 13,761** |
| withheld by the FR-0044 guard | 6 / 1,970 |
| cone / avoided | 2,103 / 982,173 · 140 / 74,620 |

**The delta is exactly the previous cut, and the arrivals are its promotions.** SET-AF116 quoted
**179 / 118,049**; the set consumed three nodes and **9,649 lines** and the figure is now
**176 / 108,400**. Six rows **entered** the shelf because of that landing — the four
`AutomorphicForm.exists_…rightConv…` rows (its `84 promotions` and the two modules it wrote) and
`NumberField.TateGlobal.exists_meromorphicOn_eq_partialEulerProduct` (its C1/C2 are that row's two
heaviest premises) — and three left it (the three it cut). A shelf re-read, not a shelf memory, is what
this set was cut from.

**The AF ready shelf, quoted whole:**

| row (prefixes dropped) | silo | prem | what it is |
|---|---:|---:|---|
| `NumberField.TateGlobal.exists_meromorphicOn_eq_partialEulerProduct` | 6,358 | 6 | **D1+D2**: the partial Hecke Euler product's meromorphic continuation |
| `AutomorphicForm.exists_forall_norm_rightConv_le_mul_eLpNorm_of_isLsXiFunction_of_isCuspidalFn_of_isFundamentalDomain` | 1,165 | 12 | **A**: the uniform bound over a window, L² over a fundamental domain |
| `WeierstrassCurve.bijOn_cyclicQuotientJ_isRoot_modularPolynomial_of_transcendental_j` | 1,133 | 20 | deferred (§5) |
| `AutomorphicForm.exists_forall_norm_rightConv_le_mul_eLpNorm_of_isSmoothCuspAutomorphicFnAt_of_coversModCentre` | 765 | 8 | **A**: the same for a smooth cusp form at level |
| `AutomorphicForm.exists_norm_rightConv_mul_le_of_lt_localHeight_of_isCuspAutomorphicFnAt_of_coversModCentre` | 578 | 6 | **A**: the same, under a local-height cap |
| `AutomorphicForm.exists_tendsto_tprod_one_sub_absNorm_cpow_mul_weylIntertwiningIntegral_nhds_one_half_of_isArchKFinite_family` | 304 | 7 | **C**: the Euler product × Weyl integral at `1/2` |
| `AutomorphicForm.exists_norm_rightConv_mul_le_mul_inv_archHeight_pow_of_lt_localHeight_of_isCuspAutomorphicFnAt_of_coversModCentre` | 268 | 7 | **B**: the `archHeight`-decay at the high cusp ends |
| `TateCurve.lineCoeff_eq_zero` | 142 | 3 | deferred (§5) |
| `ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` | 36 | 2 | deferred (§5) |
| `ModularCurve.rep_tateModule_jOne_comm` | 24 | 1 | deferred (§5) |

The **withheld** block is unchanged (six `ModularCurve`/`AlgebraicCurve` rows, 1,970 silo, each with a
direct premise inside the pruned `R` — FR-0044; the prunable subject's work, not this column's). The
**five leaves** (13,761 silo: `M4aTorus.completedRayL_fe` 12,126, `exists_continuousOn_exp_eq_rayClassLSeries`
684, the two `TateCurve.point_mul_eq_add_*` rows, `ncard_primesOver_eq_finrank_of_isCyclotomic…` 233) are
definition-layer gates, as in SET-AF116 §5.

**Silo is not content, measured twice.** `port_plan` prices the six rows at **9,438 raw → 4,195 net new
lines** (1,116 duplicate copies removed, 210 boilerplate, 3,917 already in the port) — but that
"already in the port" figure is inflated by a **stale index** (§4):

* the **A cluster** is one shared engine: 2,508 pin lines, **51 distinct helpers, 1,174 lines**, and
  31 of them are textually identical across the three files. It is written **once**.
* the **D row** is 6,358 pin lines of which 3,354 are `Fold_*` blocks the port already carries
  publicly (imported, not restated) and **2,774 lines / 120 declarations are new**; with the core (288)
  and the preview (91) the new code is ≈3,164 lines, over two orders.
* **B** and **C** are small and self-contained: their pin files have 8 and 1 declarations besides the
  headline, 7 of them public in the pin; only `unipotentGL2_algebraMap_eq_globalPoints` (B, in
  `WhittakerSystem.lean`) and `hasProd_of_hasProd_inv` (C, in `RankinSelbergEulerProduct.lean`) are
  importable.

## 1. The stories

### A — right convolution on centre-cut Siegel windows (2,508)

Three statements of one operator `R(f) = (· * f)`:

* (1,165) for every continuous cuspidal `φ` of central character `ξ` that is L² over a determinant-slab
  fundamental domain `Φ₀`, one constant `C` with
  `‖rightConv K φ f g‖ ≤ C * eLpNorm φ 2 (Φ₀.restrict)` for every `g` in a translate of the centre-cut
  Siegel set `Σ(c,u,d₁,d₂)`;
* (765) the same for a smooth cusp form at level over a window that covers the centre;
* (578) the same with the extra hypothesis that some archimedean local height stays below `Ccap` — the
  form in which the growth estimates of class sums and the isotypic-cuspidal identification use it.

The pin proves all three from one engine: the `r1_*` conjugation/integrality block (moving `s` into a
fixed integral subgroup, bounding `unipotentGL2 t` entries, the compact `image2` measure bound), the
slab/unfolding dictionary (`slab`, `sq`, `shifts`, `transfer`, `unfold`, `compact_mass_bound`,
`detRange_of_isCompact`), `h0_bound`, and the three row-specific bounds `cs_bound` / `lowcs_bound` /
`seam_bound` built on `per_translate`. **One module carries one copy of the shared engine**, each row's
own block in the pin's sub-namespace (`UniformSupOverFundamentalDomain`, `UniformSupEnds`,
`HighCuspEnds`), then the three headlines.

### B — the decay at the high cusp ends (268)

For a cusp form `φ` at level, factorizable `f`, `s` a window point with a local-height cap, and every
`N`: `‖rightConv K φ f (s * t)‖ ≤ C * archHeight(s)^{-N} * eLpNorm φ 2`. It is A's estimate integrated
against `archHeight`, and the pin's engine is the `CuspDecayAux` block: the right-convolution integral
form, the unipotent translate of a rational point, local integrability, and the two `setIntegral`
lemmas that convert the mass bound into the `L²` norm.

### C — the Euler product × Weyl integral at `1/2` (304)

For a family `φ` that is only `IsArchKFinite` (plus `IsKfSmooth`, joint continuity, holomorphy), the
product of the outside-`S` Euler factors of `ζ(2s)` with `weylIntertwiningIntegral (φ s) g` has a limit
as `s → 1/2` along `Re s > 1/2`, for every `g`, and the limit is nonzero when `φ(1/2)` is nonnegative
and nonzero at the finite-integral row-isometry points. Two mechanisms meet: the Weyl integral's own
`(s - 1/2)`-regularisation (already in the port, SET-AF114/115/116) and the meromorphic continuation of
the Euler product times the integral (`EulerProductMeromorphic.lean`).

### D — the partial Euler product (6,358)

For `F`, a finite `S` with chosen uniformisers `ϖ`, and a continuous unitary idèle-class character `χ`,
there is `L` meromorphic on `ℂ` with `L s = (∏' v ∉ S, (1 - χ_v(ϖ_v) N(v)^{-s}))⁻¹` for `Re s > 1` — no
unramifiedness at the places outside `S`. This is the D-series step: `NumberField.TateGlobal.zetaIntegral_meromorphic_continuation_fe`
(SET-AF116) times its Euler factorisation, with the archimedean local zeta evaluated at every place and
the unramifiedness of `χ` off a cofinite set supplied separately.

The pin's file is one node of 6,358 lines, laid out in the pin's own `Fold_*` sections:

* **1–3,354 — already in the port, imported.** The `ArchMulHaar*`, `PlaceSum`, `TateSDecomp*`,
  `ValuationOrd`, `LocalHaarModulus`, `LocalZetaUnramified`, `MulHaarFromAdditive`,
  `LocalGlobalModulus`, `ShellBound`, `TateAssembly*`, `ArchLocalGlobalModulus`, `FujisakiC3*`,
  `ShellSupport`, `ValuedOrdBridge`, `TateReference`, `TateFubini`, `G2Proof`, `LocalBoxIntegrable`
  blocks: 85 declarations, **1,556 lines**, public in `TateGlobal/{ArchMulHaar,PlaceSum,Order,
  Coordinates,FiniteSlab,FujisakiC3,ShellBound,ShellSupport,ValuedOrdBridge,LocalZetaUnramified,
  MulHaarFromAdditive,EulerFactors,ZetaIntegrand,ReferenceMeasure,NormIntegrable}.lean`. The exact
  pin-name → port-name table is `lean/tmp/af117/D-substitutions.tsv` (234 rows, mechanically validated
  against the tree).
* **D1 — 3,357–4,990, new (≈1,490 lines).** The `M4aD3Glue` Gaussian/Schwartz dictionary
  (`gaussSchwartzMap`, `archGaussTensor`, the mixed-space dilation `cxDil`/`toEuclidGauss`, the
  coordinate CLM's and the iterated-derivative seminorm bounds), the finite box and the test function
  (`finBox`, `scaleAdele`, `d3Witness`, its `Schwartz–Bruhat` membership), the archimedean character
  classification at real and complex places (`circleHom_eq_exp`, `realUnits_char_classification_of_gamma1b`,
  `complexUnits_char_classification_of_gamma1b`), the Gaussian Mellin evaluation
  (`mellin_gaussian`, `realZeta_classified_eval`, `complexZeta_classified_eval`) and the transport of
  the local zeta integral along the place parametrisations (`localZeta_map'`, `realPlaceMeasurableEquiv`,
  `localZeta_realPlace`, `localZeta_complexPlace`).
* **D2 — 4,993–6,358, new (≈1,320 lines).** `sq_dist_ge`/`escape_radial`/`eq_one_of_forall_zpow_dist_lt`,
  `unramified_cofinite_of_continuous` (161 lines), `continuous_localChar`,
  `exists_localZeta_indicator_const` (242), the infinite-product peeling (`mulIndicator_one_add`,
  `summable_norm_indicator`, `tprod_subtype_peel`), the witness assembly (`w1_mu`/`w1_nu`/`w1_psi`,
  `archMeas`, `archFactor`, `prod_places_split`, `archGauss_coord`, `isFactorizable_d3Witness`), the
  pulled characters and their Euler terms (`pulledRealChar`, …, `norm_eulerTerm`, `tprod_conv`), and
  then the pin's `core` (288), `d3_solution_preview` (91) and the public headline.

## 2. The scaffolds

| order | module | statements | scaffold `check_port` |
|---|---|---|---:|
| A | `AutomorphicForm/Adelic/RightConvSupBound.lean` | 3 | **3 ok** |
| B | `AutomorphicForm/Adelic/RightConvCuspDecay.lean` | 1 | **1 ok** |
| C | `AutomorphicForm/Adelic/WeylEulerProductTendsto.lean` | 1 | **1 ok** |
| D1+D2 | `NumberTheory/NumberField/TateGlobal/PartialEulerProduct.lean` | 1 | **1 ok** |

The generator is `lean/tmp/af117/gen.py`; all four elaborate at the 200 k edit-loop cap. The three A
rows are in the module in the pin's order; row (1) carries its own `section` with the pin's
`attribute [local instance] NumberField.AdelicHaar.adeleBorel glBorel` (the statement needs the adelic
measurable space; the other two rows do not, and must not inherit it during elaboration).

## 3. Homes

| row | premises' homes | why this home |
|---|---|---|
| A | `LsXiL2FundamentalDomain`, `LsXiL2BoundExists`, `LsXiL2Bound`, `LsXiBound`, `UnipotentKernelDecay`, `CuspidalityBound`, `Siegel/WindowCriterion`, `TestFnTop`, `TestFnInvariance`, `RightConvolution`, `IdeleNormDet`, `TateGlobalIdeleNormDet`, `PlaceMeasure`, `TateGlobalContinuousIdeleNorm`, `AdelicDiscreteness` | new, **above** every premise; no existing module of the right-convolution subject sits above `LsXiL2FundamentalDomain` (the port's own copies of the pin's `r1_*`/slab engine live in `FiniteIntegralConjugation`/`LsXiBound`/`RightTranslateAdjoint`, which are **siblings** of that module, not above it — a home there is an import cycle, FR-0037) |
| B | as A, plus `FiniteIntegralConjugation` (the `image2` row) and `WhittakerSystem` | new, above every premise; the subject is the `archHeight`-decay of the same operator |
| C | `EulerProductMeromorphic`, `WeylIntertwiningIntegralBound`, `WeylIntertwiningTendstoMaximalCompact`, `LSeries/DedekindZeta{Euler,EulerProduct}`, `CompletedDedekindZeta/RegularizedZeta` | new: the subject is the *limit* of the product at `1/2`, which none of the three existing Weyl modules states (`WeylIntertwiningTendsto` has the `(s-1/2)`-difference, `Continuation` the analyticity, `EulerProductMeromorphic` the meromorphic-on-a-neighbourhood form); an insertion into any of them edits a hub for a row they do not carry |
| D1/D2 | `TateGlobal/{ZetaIntegralContinuation,ZetaIntegralPrelude,EulerFactors,ArchMulHaar,Coordinates,FiniteSlab,FujisakiC3,FujisakiCompact,LocalZetaUnramified,PlaceSum,ShellBound,ValuedOrdBridge}`, `StandardAddChar/GlobalAndInfinite`, `LanglandsTunnell/TateLocalZetaComparison`, `AdelicFourier/NonzeroTrace` | new, in `NumberTheory/NumberField/TateGlobal/` (the Tate/Fujisaki theory's directory), **above every premise**; it is the pin's own layering, and the row's `Fold_*` prelude is imported from the same directory |

Each module carries its own `spec-pin:` wire (its `Theorems/` wrapper **and** its `P2M/Sol/S_` file), so
`check_port` diffs it; `grep -c spec-pin` and the checker run at scaffold time (§2).

## 4. Ground prep — the definition layer is complete; **no promotions**, and why

**The def layer is `ok`, read not assumed** (`lean/tmp/af117/recon.json`): all 21 `Definitions/Def_*`
modules the six pin files import are ported, with 0 absent declarations (the two `private` rows — one in
`Def_AutomorphicForm_ConstantTerm`, two in `Def_AutomorphicForm_ProductionPinsGeneral` — are the pin's
own `private` helpers, already carried). Nothing to write there.

**Promotions: considered, and rejected with the measurement.** `port_advise` reports 40 of the A/B
cluster's helpers as "already in the port, private" (the `r1_*` block 17 in
`FiniteIntegralConjugation.lean`, `compact_mass_bound`/`shifts`/`transfer`/`unfold`/`slab`/`sq` … 22 in
`LsXiBound.lean` and `RightTranslateAdjoint.lean`, 1 in `CuspidalUnfolding.lean`), and promoting them
would have made ≈1,000 lines importable. It is the wrong move here, for two reasons found by reading the
tree rather than the report:

1. **The advise's port index is stale, and these copies are not at those names at all.**
   `rg 'r1_bound'` over `lean/FLTForHuman` reads **nothing**: that engine was re-spelled at its subject
   names when it was ported (`norm_conj_unipotentGL2_sub_one_apply_le`, `exists_absorbing_compact_image`,
   `unimodularBall`, `exists_haar_image2_le` …) and it is **private**. The advise's `in-port` flags for
   the A cluster (37 / 19 / 19) are a name-anchored match against a previous tree — the documented
   false-negative of §3 of the scoping note, in its other direction.
2. **The pin's own names cannot be promoted.** `slab`, `sq`, `transfer`, `unfold`, `shifts`,
   `central_comm` are the pin's *per-file private* vocabulary for `S_` files that share it; the port
   already holds `AutomorphicForm.slab` **publicly** (with two other public `slab`s in sibling
   namespaces), so promoting `LsXiBound`'s private `slab` into `AutomorphicForm` is a name collision, and
   promoting the rest widens `AutomorphicForm`'s public surface with a per-file prelude. The pin's
   precedent — and `UnipotentKernelDecay.lean`'s (SET-AF116 A, 119 private declarations) — is that the
   engine is transcribed with the row, `private`, in the pin's sub-namespace.

So **A and B carry their own private engine** (A once, shared by its three rows, which is where the pin's
three copies collapse into one). The D row needs no promotion either: its 85 in-port helpers are already
**public** (§1), and only `piUnit_val` in the substitution table is stale (absent from
`LocalZetaUnramified.lean` — it is D2's `Fold_*` block; report it if it is really needed).

**A recorded debt, not this set's work**: the `norm_conj_unipotentGL2_*` engine now appears privately in
three modules (`FiniteIntegralConjugation`, `LsXiBound`, and A's new module). Factoring it into one
shared public module is a refactor with two hubs in it; it is registered in
[../../CARRY-FORWARD.md](../../CARRY-FORWARD.md) instead of being half-done here.

## 5. What is not cut, and why

* **`WeierstrassCurve.bijOn_cyclicQuotientJ_isRoot_modularPolynomial_of_transcendental_j` (1,133)** —
  false ready (MD-005 + a missing premise); CARRY-FORWARD, as in SET-AF116 §5.
* **`ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` (36)** — false ready (shadow premise).
* **`TateCurve.lineCoeff_eq_zero` (142)** and **`ModularCurve.rep_tateModule_jOne_comm` (24)** —
  definition-layer gates.
* **The five leaves** (13,761 silo) — definition-layer gates.
* **The withheld block** (6 rows, 1,970) — the prunable subject's work (§0).
* **Nothing of the D row is left behind**: D1+D2 carry all 120 new declarations and the headline; the 85
  in-port ones are imported.

## 6. Traps for this set

1. **A is a three-row, one-engine order.** The engine is the pin's own duplication collapsed: 51
   declarations, 1,174 lines, written once, `private`, in the pin's sub-namespaces. **Measured on the
   landing** (the order's own finding, correcting this brief's first draft): `cs_bound` is *textually
   identical* in all three pin files (spans 100/100/100, pin `:388`/`:376`/`:371`), and `lowcs_bound`'s
   span difference (114 vs 112) is trailing blank lines — so one copy of each serves all three rows. The
   genuine per-row material is `per_translate` (two versions: the row-1 one and the 117-line
   covering-window one), `g1_core`, `a1_core`, `core`, `h0_bound` and the slab/unfolding dictionary.
2. **A row (1) needs the adelic instance; rows (2) and (3) must not see it.** The scaffold puts
   `attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.glBorel` inside
   `section RowLocalInstances` around row (1) only. Keep it that way: with the instance in scope the
   other two statements re-elaborate to a different spelling than their wrappers'.
3. **The engine's names are the pin's, and some are taken publicly.** `slab`, `sq`, `transfer`,
   `central_comm` exist publicly in `AutomorphicForm` from other modules. Inside the pin's inner
   namespace (`UniformSupOverFundamentalDomain.…)` there is no clash; a `private` copy at the module's
   top level would collide (FR-0274). Keep the pin's nesting.
4. **B's helpers are pin-*public*** (`theorem`, no `private`) in the pin's `CuspDecayAux` namespace, and
   the checker will diff every one of them: write them public at the pin's names, in that namespace,
   except the one the port already has (`unipotentGL2_algebraMap_eq_globalPoints`, `WhittakerSystem.lean`).
5. **C's `tprod` is over `{v // v ∉ S}` and the exponent is `-(2 * s)`** — the Euler factors of `ζ(2s)`,
   not of `ζ(s)`. The limit is along `𝓝[{s | 1/2 < s.re}] (1/2)`. Both are in the scaffold; do not
   "simplify" them.
6. **D1/D2 transcribe *fragments* of one pin file** (§1): the `Fold_*` sections 1–3,354 are **imported,
   never restated** (`D-substitutions.tsv`), and the two orders split at pin `:4990`. D1 must leave the
   module compiling with its helpers `private` and the headline still `sorry`; D2 finishes the module.
   The `Fold_*` section labels travel into the module as section comments, not as namespaces, where the
   port's namespace already exists.
7. **The declaration tables undercount.** `port_advise`'s drags (and so the per-order TSV inventories)
   miss declarations whose names are unicode (`Gammaℝ_mul_invGR`, `piGammaℂ_mul_invGC`,
   `gamma_ne_zero_of_re_pos`) or that are `def`s inside a section (`cxDil_apply`, `realCoordCLM_apply`,
   `mellin_gaussian₂`, `integral_comp_abs_cx`, …): D1 found **9** such rows in its range and D2 **4**.
   The pin file is the authority; the tables are an index.
8. **Tier-3 substitutions are unchecked**: an in-port D helper matched by name has *not* been
   statement-diffed. If a call site needs a different argument list or an extra hypothesis, adapt at the
   call site and record it under `## Port deltas` — do not restate the helper.
8. **C's `exists_meromorphicOn_partialEulerProduct_mul_weylIntertwiningIntegral_eq_mul`** is the pin's
   995-line row, ported in `EulerProductMeromorphic.lean` — its statement is the port's; apply it at the
   pin's arguments and do not re-derive it.

## 7. Gates

Per order: `check_port` **0 mismatch / 0 missing** with every added declaration `ok`; the module's own
`lake build` under `flock`/`timeout`, **silent**; `#print axioms` on every headline →
`[propext, Classical.choice, Quot.sound]`; `dedup.py` / `move_dead.py`; no `sorry`, no marker rows, no
`maxHeartbeats` override. No tree build. The set-end consumer zone in `spec/` is the manager's.

## 8. Reproduce

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json > build/shelf17.json
python3 frontier.py --selfcheck
python3 port_advise.py --nodes <the six nodes> --with-defs --json build/set17_advise.json
python3 port_plan.py --json build/set17_advise.json
cd ../../lean && python3 tmp/af117/recon.py $(cat tmp/af117/rows.txt) --json tmp/af117/recon.json
```

The order files are `lean/tmp/af117/WO-{PREAMBLE,A,B,C,D1,D2}.md`; the per-order declaration
inventories are `A{1,2,3}-inventory.tsv`, `D-inventory.tsv`, and the D substitution table is
`D-substitutions.tsv`.

## 9. The landing, measured

**Status: landed (2026-11-29). Five orders, two waves, six rows, four new modules.**

| order | module | lines | declarations | `check_port` |
|---|---|---:|---|---|
| A | `AutomorphicForm/Adelic/RightConvSupBound.lean` (new) | **1,571** (scaffold 147) | 3 public + 62 `private` | **3 ok** |
| B | `AutomorphicForm/Adelic/RightConvCuspDecay.lean` (new) | **352** (scaffold 78) | 8 public (7 + the marker row) | **7 ok / 1 own** |
| C | `AutomorphicForm/Adelic/WeylEulerProductTendsto.lean` (new) | **341** (scaffold 89) | 1 public | **1 ok** |
| D1 | `NumberTheory/NumberField/TateGlobal/PartialEulerProduct.lean` (new, half) | 1,766 (scaffold 92) | 87 `private` | 1 ok (headline still `sorry`) |
| D2 | the same module, finished | **3,110** | +45 `private` + the headline | **1 ok**, audit `complete` + 1 `FOLDED` |
| — | `spec/SetAF117Consumer.lean` (2 zones) | 139 | consumer, not wired | silent, axioms clean |

Every landed file is `0 mismatch / 0 missing`, **silent at the 200 k edit loop**, its own `lake build`
exit 0 under `flock`, no `sorry`, no `maxHeartbeats` override. The headlines' `#print axioms` read
exactly `[propext, Classical.choice, Quot.sound]` (manager-verified, not only reported). `dedup
--within` on A reads 2 `shape` clusters (the pin's own wrapper-over-`core` architecture: `g1_core` /
`a1_core` against their headlines, 0 duplicated proof text); `dedup --cross` over A and B reads **0
clusters**.

**Silo is not content, measured on the whole cut.** 9,438 silo bought **4,968 lines** of new module code
(A 1,424, B 274, C 252, D 3,018) — **0.53×**, the column's best ratio after SET-AF116's 0.54×, and for
two different reasons: A's 1,424 is *less than half* the pin's 2,508 because the three rows' engine
collapses to one copy (the pin's own duplication removed), and D's 3,018 is 47 % of its 6,358 because
1,556 lines of its prelude were already public in the port and two of its blocks are the pin's own
re-proofs. The `port_plan` estimate before the cut was 4,195 net lines; the landing came out **higher**,
because the estimate's "3,917 already in the port" counted the A cluster's stale-index copies (§4).

**Two instrument findings, both new, both recorded.**

* **FR-0352 — a pin helper that is false on the port's mathlib.** Order B's
  `CuspDecayAux.lintegral_nnnorm_sq_rpow_half_eq_eLpNorm_restrict` (pin `:69`) cannot be true: at v4.34
  `eLpNorm` is `∞` unless `AEStronglyMeasurable`, so the pin's *unconditional* identity fails on a
  bounded non-measurable `φ`. The cure is the pin's own sibling hypothesis (`Continuous φ`, pin `:78`),
  kept as a real proof and registered as an `own:` row in `spec/decl_markers.tsv` — the same class, and
  the same cure, as the `AvgLift.eLpNorm_two_pow_two` row. Order A hit the same drift on a *private*
  helper (`seam_bound` gains `AEStronglyMeasurable φ (μ.restrict W)`), which needs no marker.
* **The declaration tables undercount the pin.** `port_advise`'s drags miss unicode names
  (`Gammaℝ_mul_invGR`, `piGammaℂ_mul_invGC`) and section-local `def`s (`cxDil_apply`,
  `mellin_gaussian₂`, `integral_comp_abs_cx`, …): D1 found 9 in its range, D2 4 more — one of them the
  public `solution`. §6 trap 7.

**Two manager's calls at the set's end, both one-edit and both taken.**

* **The pin's trailing `solution` (pin `:6348`) folds into the row.** Order D2 wrote it as
  `NumberField.TateGlobal.solution` (2 ok); the port's convention for a wrapper-level `solution` whose
  statement *is* the row's — the precedent `TateGlobal/BalancedCompact.lean` and
  `TateGlobal/FundamentalDomain.lean` both document, and `scaffold_audit` hard-codes (`if last ==
  "solution"`) — is to fold. Deleting the 25-line `section Solution` gives `check_port` **1 ok** and
  `scaffold_audit` **complete** with one `FOLDED` row, and removes a 41-line `core`/`solution`/headline
  dedup cluster; the headline's proof is the pin's own term and is unaffected.
* **The pin's un-primed Mellin twins are dropped, not transcribed twice.** The pin states
  `integral_comp_abs_cx`, `exp_I_mul_log`, `mellin_gaussian` and then again with `'`/`₂`
  (pins `:4389`–`:4627`); the port's call sites use the `'`/`₂` forms, so the three un-primed copies
  were dead (61 lines, `move_dead`'s only finding). They were moved to
  `lean/tmp/af117/DeadPrelude.lean` with `move_dead --select names --apply`, which also clears two
  `dedup --within` clusters: the module now reads **0 dead declarations** and **2 clusters / 21 lines**
  (the pin's remaining in-range duplicates).

**The consumer zone** (two zones, no `#check`s). (1) **A with B**: the uniform bound and the
`archHeight` decay of the same operator hold simultaneously on the same window under one local-height
cap (`min` of the two). (2) **D read on `ζ_K`**: at the trivial character and `S = ∅` the row's `L`
agrees with `dedekindZeta K` on `Re s > 1`, hence is a **meromorphic continuation of the Dedekind zeta
function to ℂ** — the D-series step of the column, identified for the first time, through the port's
`NumberField.ZetaEuler` Euler product (the `HasProd` inverted once, and the `S = ∅` subtype removed from
the `tprod`).

**The engine debt is now measured, not estimated.** `dedup --cross` against A's module: 231 removable
lines with `FiniteIntegralConjugation.lean`, 393 with `LsXiBound.lean`, 258 with
`LsXiL2FundamentalDomain.lean`, 80 with `RightTranslateAdjoint.lean` — ≈960 lines when the `r1_*` engine
is factored into one public module. Registered in [../../CARRY-FORWARD.md](../../CARRY-FORWARD.md) as a
refactor round, not this set's work (§4).

## 10. After the landing — the shelf re-read

Same command as §0, run on the landed tree:

| figure | before | after |
|---|---:|---:|
| `needed [F terminal]` | 176 / 108,400 | **170 / 98,962** |
| frontier (union) | 2,264 / 1,024,114 | 2,271 / 1,033,657 |
| ready rows | 10 / 10,773 | **15 / 16,430** |
| withheld (FR-0044) | 6 / 1,970 | 6 / 1,970 |
| leaves | 5 / 13,761 | 5 / 13,761 |

**The set consumed exactly its cut**: six nodes and **9,438 lines**, no out-of-scope premise dragged in.

**Eleven rows became ready because of it** — **15,095 silo** of new shelf work, the promotions a consumer set is worth:

| row | silo |
|---|---:|
| `AutomorphicForm.exists_setLIntegral_sub_sum_translate_sq_lt_of_agreesAwayFromFinite_of_coversModCentre_ample` | **11,465** |
| `AutomorphicForm.exists_archTypeFamily_isotypicCuspSubmodule_inf_archCutSubmodule_ne_bot` | 1,863 |
| `AutomorphicForm.exists_tendsto_sub_one_half_mul_bruhatEisenstein_continuation_of_isArchKFinite_family` | 449 |
| `AutomorphicForm.CuspidalSpectrum.exists_mem_cuspMemberSubmodule_toCuspSubcarrier_eq_rightConv_eq_smul` | 341 |
| `AutomorphicForm.CuspidalSpectrum.isCompactOperator_lift_rightConv_comp_cuspSubcarrier` | 285 |
| `AutomorphicForm.CuspidalConstituent.le_cuspKFiniteSubmodule_of_isCuspConstituent_of_exists_mem_levelInvariantSubmodule` | 274 |
| `AutomorphicForm.mem_cuspKFiniteSubmodule_of_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_rightConv_eq_smul` | 100 |
| `AutomorphicForm.CuspidalSpectrum.mem_cuspKFiniteSubmodule_of_mem_cuspMemberSubmodule_of_rightConv_eq_smul` | 98 |
| `AutomorphicForm.CuspidalSpectrum.rightConv_mem_cuspKFiniteSubmodule_of_mem_cuspMemberSubmodule_of_isArchBiFinite` | 89 |
| `AutomorphicForm.finiteDimensional_of_forall_mem_rightConv_eq_self` | 71 |
| `AutomorphicForm.isBoundedOnSiegelWindows_rightConv_of_isCuspAutomorphicFnAt_of_coversModCentre` | 60 |

Two signals for the next scoping. (1) **The set's own engine is what the shelf wanted**: ten of the
eleven new rows are right-convolution / cusp-subcarrier consumers — A's `RightConvSupBound` is the
premise that unlocked them, and the small one (`isBoundedOnSiegelWindows_rightConv…`, 60 silo) is A row
(1)'s own predicate form. The natural next story is the **cusp-subcarrier cluster** (341 + 285 + 98 + 89
+ 100 + 71 + 60 ≈ 1,044 silo of consumers, plus the 1,863 and the 11,465 engines above them), which is
the trace-formula side of the cone. (2) **The 11,465-silo row is a consumer of consumers**: price it with
`port_advise` before cutting, not by its silo (SET-AF116's 7,689-silo row came out at 0.54×, and this
set's A at 0.57×).

The four rows SET-AF116 deferred are still deferred (§5), and so are the five leaves.


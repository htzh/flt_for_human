# SET-AF116 — the two big boundary rows: the unipotent kernel decay, and the D2 zeta integral's continuation

**Status: landed (2026-11-28).** The next set of the AF column in the D–S cone, scoped
per [../deligneSerre/TOPIC-scoping-a-ds-set.md](../deligneSerre/TOPIC-scoping-a-ds-set.md) with
`--include-leaves`. SET-AF115 left a ready shelf of **7 rows / 10,984 silo**; this set cuts **three of
them, 9,649 silo**, in four orders over two waves — the largest cut of the column so far, and mostly a
**consumer** wave: 340 of the big node's 448 declarations, and 2 of the unipotent row's 120, are
already public in the port.

| # | order | rows | silo | lines to write | module(s) |
|---|---|---:|---:|---|
| A | the unipotent kernel decay | 1 | 1,707 | ≈1,700 | `AutomorphicForm/Adelic/UnipotentKernelDecay.lean` (new) |
| B | the Weyl limit for a merely `IsArchKFinite` family | 1 | 253 | ≈250 | insertion into `AutomorphicForm/Adelic/WeylIntertwiningTendstoMaximalCompact.lean` |
| C1 | the D2 zeta integral: the prelude (pin `:4222`–`:5902`) | 1 (part) | — | ≈1,330 | `NumberTheory/NumberField/TateGlobal/ZetaIntegralPrelude.lean` (new) |
| C2 | the D2 zeta integral: the skeleton and the headline (pin `≥ :5902`) | 1 (part) | — | ≈1,790 | `NumberTheory/NumberField/TateGlobal/ZetaIntegralContinuation.lean` (new) |
| **total** | | **3** | **9,649** | ≈5,070 | 3 new modules + 1 insertion + 84 promotions |

**Two waves.** C2 consumes C1's `M4aD2Glue` block, so C2 dispatches after C1 lands; A, B and C1 go in
parallel. §1 the stories; §2 the scaffolds; §3 homes; §4 ground prep (the promotions and the split);
§5 what is **not** cut; §6 traps; §7 gates; §8 reproduce and the forecast; §9 the landing.

## 0. The read

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json > build/shelf16.json
python3 frontier.py --selfcheck
```

The 20-name unport correction list of SET-AF109 (`lean/tmp/af108/unport_final.txt`) is **again
identical** on this shelf, so there is one set of figures:

| figure | value |
|---|---:|
| `needed [F terminal]` | **179 / 118,049** |
| frontier (union) | 2,261 / 1,014,465 |
| ready rows, all namespaces | **7 / 10,984** |
| leaves, all namespaces | **5 / 13,761** |
| withheld by the FR-0044 guard | 6 / 1,970 |
| cone / avoided | 2,103 / 982,173 · 140 / 74,620 |

**`--selfcheck` is INCONSISTENT**, still the same twenty names; no AF shelf row is affected.

**The AF ready shelf, quoted whole:**

| row (prefixes dropped where noted) | silo | prem | what it is |
|---|---:|---:|---|
| `NumberField.TateGlobal.zetaIntegral_meromorphic_continuation_fe` | 7,689 | 7 | **C1+C2**: the D2 zeta integral's meromorphic continuation and functional equation |
| `AutomorphicForm.norm_tsum_sub_average_le_mul_inv_archHeight_pow_of_isFactorizableTestFn` | 1,707 | 16 | **A**: the unipotent kernel's `∑'`-minus-average decay |
| `WeierstrassCurve.bijOn_cyclicQuotientJ_isRoot_modularPolynomial_of_transcendental_j` | 1,133 | 20 | deferred (§5) |
| `AutomorphicForm.tendsto_…_sub_apply_one_…_of_isArchKFinite_family` | 253 | 8 | **B**: the Weyl limit for a non-flat family, every `g` |
| `TateCurve.lineCoeff_eq_zero` | 142 | 3 | deferred (§5) |
| `ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` | 36 | 2 | deferred (§5) |
| `ModularCurve.rep_tateModule_jOne_comm` | 24 | 1 | deferred (§5) |

**Silo is not content — the measurement that made this set.** `port_advise` prices the 7,689-silo row
at **322 declarations (≈4,254 lines) already in the port**; the checker's own twin index
(`lean/tmp/af116/portcover.py`) reads its 448 declarations as **249 in-port public + 91 in-port private
+ 108 new**, and the new ones are ≈3,115 lines — a third of the silo. The work figure is the new code,
not the row's size, and the row is therefore *two* orders, not one 7,689-line dispatch. The other big
row prices the opposite way: 1,707 silo, **118 new of 120 declarations**, a single-engine order.

**The premise audit was run before the cut** (FR-0338): the 31 premise edges of the three rows are all
`ported` except `norm_apply_eq_one_of_isGlobalAddChar` (the known notation artefact) and the two
`AdelicFourier` generalisations. The def layer is `ok` (`part` = structure fields).

## 1. The stories

### A — the unipotent kernel decay (1,707)

For a factorizable test function `f`, a point `x` of the integral windowed Siegel set with
`archHeight x ≥ 1`, and any `y`,

  `‖∑' β : K, f (x⁻¹ * unipotent β * y) - covolume⁻¹ * ∫ t, f (x⁻¹ * unipotent t * y)‖ ≤ C * archHeight(x)^{-N}`

for every `N` — the estimate the relative-trace/pretrace argument runs on. The pin's engine is its own
`UnipotentKernelDecay` block (119 declarations, ~1,700 lines): the diagonal-torus dictionary
(`diagGL2`, `localHeight_torus_mul`, `xWindowSq_torus_mul`, the unipotent×diagonal decomposition
`eq_unipotent_mul_diag_of_apply_one_zero`), the slice decomposition (`slice`, `SliceDecayOn`,
`SliceTensorOn`, `ArchDecayOn`, `FinSupportOn`), the affine Fourier transform
(`fourierIntegral_affine`, `pow_mul_norm_fourierIntegral_le`,
`one_add_norm_pow_mul_norm_fourierIntegral_le`), the test function (`testFn`, `testSchwartz`) and the
regrouping identities (`conj_regroup`, `translate_regroup`,
`exists_bound_tsum_sub_average_conj`).

Its premise 4 is SET-AF115's `ξ = 0`-separated Poisson row — the reason this row became ready.

### B — the Weyl limit for a non-flat family (253)

The previous set's four rows assume a **flat** family and a `k` in the maximal compact. This row drops
both: for a family that is only `IsArchKFinite` (plus smoothness and holomorphy), the same
`(s - 1/2) * (W(φ s, g) - W(φ s, 1)) → 0` holds for **every** `g : AdelicGL2`. It is inserted beside
its premise (the `of_flat_family` row) in the module SET-AF115B wrote, and its pin block is the small
`ConstFromConstK` product identity plus the flat reduction.

### C1 + C2 — the D2 zeta integral's meromorphic continuation (7,689)

For a Haar measure `ν` on the idèles, the additive Haar measure `μ` normalized on the box, a global
additive character `ψ` with the standard archimedean component, a Schwartz–Bruhat `f` and a continuous
unitary idèle-class character `χ`, there is `Z` meromorphic on `ℂ` with

  `Z s = zetaIntegral ν f χ s` for `Re s > 1`  and  `Z (1 - s) = zetaIntegral ν (𝓕 f) χ⁻¹ s` for `Re s > 1`

— the D2 zeta integral's continuation and functional equation, the analytic input of the Weil explicit
formula. The node is split **by its own layering**, not arbitrarily:

* **C1** (pin `:4222`–`:5902`, 61 public declarations, ≈1,330 lines): the tail of the Fujisaki C3
  measure theory (norm-one idèles closed/compact, the norm-one part of an idèle, `idelesSplit`), the
  `WeilDomain` block (separation, compact `smul` cover, fundamental domain on the norm-one idèles, the
  preimage under `fst ∘ idelesSplit`), and the `M4aD2Glue` exponential/theta dictionary (`expUnit`,
  `expHomeo`, `tauLog`, the window integrals, `meromorphicOn_univ_of_differentiable`, `ThetaSum`,
  `theta_inversion`).
* **C2** (pin `≥ :5902`, 47 declarations, ≈1,790 lines): the `M4aD2Skeleton` block — the theta sum's
  `s ↦ 1 - s` inversion (`theta_inversion_flip`), the character `χN`/`etaHom` dictionary, the
  fundamental domains `domPlus`/`domMinus`, the measure `nu1`, the window values, the edge integration
  `differentiable_edge_integral` (143 lines), the assembled body `skeleton_D2_body` (653 lines) and the
  headline.

## 2. The scaffolds

| order | module | statements | scaffold `check_port` |
|---|---|---|---:|
| A | `AutomorphicForm/Adelic/UnipotentKernelDecay.lean` | 1 | **1 ok** |
| B | insertion into `WeylIntertwiningTendstoMaximalCompact.lean` | 1 | **13 ok** (module; 12 before) |
| C1 | `NumberTheory/NumberField/TateGlobal/ZetaIntegralPrelude.lean` | 0 (header + wire + imports) | **0 ok** (a fragment module: the pin's 61 declarations are the work) |
| C2 | `NumberTheory/NumberField/TateGlobal/ZetaIntegralContinuation.lean` | 1 | **1 ok** |

The generator is `lean/tmp/af116/gen.py`; C1's module is written by hand (a fragment has no wrapper to
slice). All four elaborate at the 200 k edit-loop cap.

## 3. Homes

| row | premises' homes | why this home |
|---|---|---|
| A | `WindowedSiegel/Set` (`archHeight`, `integralWindowedSiegelSet`), `Siegel/ArchHeightCover`, `TestFnTop`, `KfSmoothTensor`, `FactorizableTestFn`, `UnitFactorizableEngine`, `AdelicFourier/{SchwartzClosure,Transform,PoissonNormalized}`, `StandardAddChar{,Trace}`, `InfinitePlaceWeightedSum`, `Analysis/Calculus/SeminormBound`, `Topology/Algebra/LocallyConstantCompactSupport` | new, above the whole Siegel/test-function/Fourier machinery; the subject is one estimate on `GL₂(𝔸)` and the pin's engine is self-contained in one `UnipotentKernelDecay` block |
| B | `WeylIntertwiningTendsto{,MaximalCompact}` (SET-AF114B/AF115B), `EulerProductMeromorphic`, `RankinSelbergEulerProduct`, `ArchIntegralBound`, `LSeries/DedekindZeta*` | **insertion**: the row's premise is the module's own `of_flat_family` headline, and the row is the family-level generalisation of the four rows already there |
| C1 | `TateGlobal{,.Defs,.Ideles,.Coordinates,.ArchNorm,.ArchMulHaar,.ArchSlab,.FujisakiC3,.FujisakiCompact,.FundamentalDomain,.LocalZetaUnramified,.ValuedOrdBridge,.WeilSmooth}`, `RatIdele/ClassCharNorm`, `Siegel/SlabCovering`, `AdelicModulus`, `MixedEmbedding`, `StandardAddChar` | new, in `NumberTheory/NumberField/TateGlobal/` (the Tate/Fujisaki theory's directory), above every premise; it is the first half of the pin's own layering |
| C2 | C1's module (the `M4aD2Glue` block), `FujisakiCompact`, `FundamentalDomain`, `ClassCharNorm`, `AdelicFourier/*`, `LocalIntertwiningFinprod`, `PolyDecay`, `Factorization/ProductMeasure` | new, **above C1**; the pin's `M4aD2Skeleton` block consumes the `M4aD2Glue` dictionary, so this is the pin's own dependency order |

All four are checked for import direction and for the wire: each module carries the pin `S_` file (C1
and C2 the same one — the two halves of one node, each diffed against it); the insertion adds its pair
to a module that already carries four.

## 4. Ground prep — 86 promotions, and the split

`port_advise` reports **86 declarations only as port-private** copies of the big node's surface:

| module | promoted | after |
|---|---|---:|
| `NumberTheory/NumberField/TateGlobal/FujisakiCompact.lean` | **82** (the Fujisaki C2/C3 prelude: `archLog`, `fiberGroup`, `isCompact_annulus`, `archBall`, `paramSet`, `idelesSplitAt`'s ancestors, `fracIdealProd`, `ideleIdeal`, …) | tier 3 (unwired) — see below |
| `NumberTheory/RatIdele/ClassCharNorm.lean` | **2** (`expUnit_zero`, `expUnit_add`) | 3 ok |
| `AutomorphicForm/Adelic/Siegel/SlabCovering.lean` | **1** (`ideleNorm_inv`) | 4 ok |
| `AutomorphicForm/Adelic/PolyDecay.lean` | **1** (`WeylUnipotentDecay.InvariantProd.exists_eq_prod_of_forall_map_add_left` — the σ-finite-exhaustion form of the product-measure premise, which the port held `private` from the PolyDecay row and which order C1 needs for `exists_map_idelesSplit_eq_prod`) | 3 ok → **4 ok** |

Two of the three are wired and green. **`FujisakiCompact.lean` is tier 3 — it carries no `spec-pin:`
wire at all** — so its 82 promotions are importable but *unchecked*, and attempting to wire it (the big
`S_` file plus the Fujisaki source its `-- pin:` markers name) surfaces a pre-existing metadata debt:
its 85 public declarations carry `-- pin:` markers naming declarations that source does not state
(`exists_isCompact_impl`, `compactSpace_normOneIdeleClass_impl` are port-side `_impl` renames), so
wiring it reads `0 ok / 85 missing`. The promotions are kept (they are byte-identical to the pin's
public statements), the module is left **tier 3** exactly as it was, and the migration is registered in
[CARRY-FORWARD.md](../CARRY-FORWARD.md) rather than half-done here. This is FR-0316's second cure
("the module's own wire" is a migration, not a one-line touch) applied honestly.

## 5. What is not cut, and why

* **`WeierstrassCurve.bijOn_cyclicQuotientJ_isRoot_modularPolynomial_of_transcendental_j` (1,133)** —
  false ready (MD-005 + a missing premise); CARRY-FORWARD.
* **`ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` (36)** — false ready (shadow premise).
* **`TateCurve.lineCoeff_eq_zero` (142)** and **`ModularCurve.rep_tateModule_jOne_comm` (24)** —
  definition-layer gates.
* **The five leaves** (13,761 silo) — definition-layer gates.
* **Nothing of the big node is left behind**: C1 + C2 carry all 108 new declarations and the headline;
  the 340 in-port ones are imported.

## 6. Traps for this set

1. **A is a single-engine order.** 119 private declarations, ~1,700 lines, one public headline; keep the
   pin's `UnipotentKernelDecay` label as an inner namespace (the `Cusp/UnramifiedPackage` precedent).
2. **A's premise 4 is SET-AF115's `tsum_sub_inv_measure_mul_integral_…_ne_zero`** — the `ξ = 0`
   Poisson row; its statement is the pin's (the previous set's order C).
3. **B's statement is `∀ g` and has no flat hypothesis** — do not copy the sibling `…_of_mem_maximalCompact`'s
   shape. FR-0347: the checker's `_of_<label>` tier will *accept* a sibling's statement as `ok`, so the
   scaffold's text (the wrapper's) is the contract, not the checker's verdict.
4. **C1/C2 transcribe *fragments* of one pin file.** Every declaration is at the pin's public name and
   statement (the checker diffs each against the same `S_` file); the 3 pin-private helpers of the new
   block (`exists_symm_box`, `idelesSplit_normSectionAt`, `swap_split_section_mul`) are written
   `private`. Do not re-declare what is already public in the port (340 declarations) — import it, and
   do not re-declare what C1 declares in C2.
5. **The 82 FujisakiCompact promotions are tier-3 (unchecked)**; if a promoted statement is wrong at a
   call site, that is a port bug to report, not to fix by re-stating.
6. **C2 is a second wave**: it imports C1's module. Do not start it before C1's report.

## 7. Gates

Per order: `check_port` **0 mismatch / 0 missing** with every added declaration `ok`; the module's own
`lake build` under `flock`/`timeout`, silent; `#print axioms` on every headline → `[propext,
Classical.choice, Quot.sound]`; `dedup.py` / `move_dead.py`; the set-end consumer zone in `spec/` is the
manager's. No tree build.

## 8. Reproduce

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json > build/shelf16.json
python3 port_advise.py --nodes NumberField.TateGlobal.zetaIntegral_meromorphic_continuation_fe \
  --drags-full --json build/af116_advise_big.json
python3 ../../lean/tmp/af116/portcover.py NumberField_TateGlobal_zetaIntegral_meromorphic_continuation_fe
```

The measured substitutions: **322 declarations (≈4,254 lines) already in the port** for the big node,
**86 port-private** (84 promoted), and **108 new**; for the unipotent row, **2 in port, 118 new**.

## 9. The landing, measured

**Status: landed (2026-11-28).** Four orders (two waves), three rows, three new modules, one insertion,
**86 promotions**.

| order | module | lines | declarations | `check_port` |
|---|---|---:|---|---|
| A | `AutomorphicForm/Adelic/UnipotentKernelDecay.lean` (new) | **1,797** | 1 public + 119 `private` | **1 ok** |
| B | insertion into `WeylIntertwiningTendstoMaximalCompact.lean` | +190 | +0 (13 public) | **13 ok** |
| C1 | `NumberTheory/NumberField/TateGlobal/ZetaIntegralPrelude.lean` (new) | **1,336** | 60 public + 10 `private` | **60 ok** |
| C2 | `NumberTheory/NumberField/TateGlobal/ZetaIntegralContinuation.lean` (new) | **1,910** | 47 public | **47 ok** |
| — | promotions (§4) | 0 new | +86 public | tier 3 · **3 ok** · **4 ok** · **4 ok** |
| — | `spec/SetAF116Consumer.lean` (2 zones) | 120 | consumer, not wired | **silent** |

**5,233 lines** of new module code for 9,649 silo (**0.54×** — the column's highest reuse ratio by far),
because 340 of the big node's 448 declarations and all but two of the unipotent row's are in the port.
Every file `0 mismatch / 0 missing`, silent at the 200 k edit loop, its own `lake build` exit 0 under
`flock`, `move_dead` **0 declarations** in all four, `dedup --within` 0 clusters (C1's 18 lines are the
pin's own `principalMulEquiv` duplication at its two names), and `dedup --cross` over the four modules
**0 clusters**. The headlines' `#print axioms`: exactly `[propext, Classical.choice, Quot.sound]`,
no `sorryAx` — including `skeleton_D2_body` and `differentiable_edge_integral`.

**The consumer zone** (two zones, no `#check`s): (1) **B with AF114's `Mreg`**: for a family that is only
`IsArchKFinite` and **every** `g : AdelicGL2`, the regularised Weyl difference `Mreg s g - Mreg s 1`
vanishes at `1/2` along `Re s > 1/2` — AF115's zone-1 composition with both hypotheses removed;
(2) **C2 twice with AF114's closure**: applying the D2 continuation to `(f, χ)` and to the dual pair
`(𝓕f, χ⁻¹)` — admissible because `𝓕f` is Schwartz–Bruhat by AF114's unrestricted closure row — gives two
continued `Z, Z'` interchanged by `s ↦ 1 - s`, the involution the functional-equation argument iterates.

**Plan vs actual.**

* **The measured saving is exactly the set's silo.** `needed [F terminal]` **179 / 118,049 →
  176 / 108,400**: three nodes and **9,649 lines**, the cut's own figure. Nothing dragged an
  out-of-scope premise.
* **The split of the 7,689-silo node into two orders was the set's central judgement, and it held.**
  C1 (prelude, pin `:4222`–`:5902`) and C2 (skeleton + headline, `≥ :5902`) each landed in one dispatch
  with every declaration at the pin's statement; C2 was dispatched only after C1's report, as planned.
  Its new content was ≈3,100 lines, a third of the silo — the coverage read (`port_advise` + the
  checker's twin index) is what made the split visible.
* **Three more false coverage twins.** The advise's *substitute* block listed `normOnePart` and
  `expUnit_zero` as in-port (a def-*type* match on `ZhatModulus.archUnit`, and the `ℝˣ` rather than
  `ℝ≥0ˣ` form), so C1 transcribed both — its 60 public rows are 58 of the 61 the order listed plus those
  two. The same class cost order A nothing but is now a standing caveat: **the substitute block is a
  name/shape instrument, and a def matched on its type alone is not a substitute** (FR-0266).
* **A pin's raised cap is a diagnosis** (FR-0351). `thetaSum_eq_tsum_neZero` (pin `:5812`) carries
  `set_option maxHeartbeats 3200000 in` in the pin itself; at 200 k the cost is `⇑` of a composed
  `Equiv` (`EquivLike.coe` ≈ 415 k reductions, `AdeleRing` ≈ 33 k through its product unfolding), and
  naming the reindexing map opaquely makes the pin's proof fit unchanged. C2's `skeleton_D2_body` (653
  lines) carries no such cap and went in proof-for-proof.
* **The checker's parser and the statement text.** Two tooling lessons landed as frictions: FR-0347 (the
  `_of_<label>` tier can accept a *sibling's* statement — order B's first scaffold read `ok` while being
  the neighbouring row) and FR-0349 (a statement written with qualified port names reads MISMATCH —
  `open` the pin's namespace and keep the pin's bare names, which fixed six of C1's rows).
* **One promotion added mid-wave**: C1 needed the σ-finite-exhaustion product-measure premise, and the
  port held it `private` in `PolyDecay.lean` (from the PolyDecay row's own transcription of the pin).
  Promoted there rather than copied (FR-0316's "one home" rule), `3 ok → 4 ok`, and C1 imported it.

**Post-landing read.** `needed [F terminal]` **176 / 108,400**; ready **10 / 10,773** (was 7 / 10,984);
leaves 5 / 13,761 and withheld 6 / 1,970 unchanged. **Six rows / 9,438 silo became ready because of this
set** — the whole next layer of the column, each citing one of the three:

| new ready row | silo | cites |
|---|---:|---|
| `NumberField.TateGlobal.exists_meromorphicOn_eq_partialEulerProduct` | 6,358 | C2 |
| `AutomorphicForm.exists_forall_norm_rightConv_le_mul_eLpNorm_of_isLsXiFunction_of_isCuspidalFn_of_isFundamentalDomain` | 1,165 | A |
| `AutomorphicForm.exists_forall_norm_rightConv_le_mul_eLpNorm_of_isSmoothCuspAutomorphicFnAt_of_coversModCentre` | 765 | A |
| `AutomorphicForm.exists_norm_rightConv_mul_le_of_lt_localHeight_of_isCuspAutomorphicFnAt_of_coversModCentre` | 578 | A |
| `AutomorphicForm.exists_tendsto_tprod_one_sub_absNorm_cpow_mul_weylIntertwiningIntegral_nhds_one_half_of_isArchKFinite_family` | 304 | B |
| `AutomorphicForm.exists_norm_rightConv_mul_le_mul_inv_archHeight_pow_of_lt_localHeight_of_isCuspAutomorphicFnAt_of_coversModCentre` | 268 | A |

The 6,358-line `exists_meromorphicOn_eq_partialEulerProduct` is the next headline of the column (a
single-row order at the top of the dispatch size, like this set's A); the four `rightConv`/`eLpNorm` rows
are A's decay applied to cusp forms and are a natural story of their own (1,165 + 765 + 578 + 268).

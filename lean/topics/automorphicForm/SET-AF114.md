# SET-AF114 — the continuation wave: the `diagOne` coefficient past `Re s > 1`, and the Weyl integral at `s = 1/2`

**Status: landed (2026-11-28).** The next set of the AF column in the D–S cone, scoped
per [../deligneSerre/TOPIC-scoping-a-ds-set.md](../deligneSerre/TOPIC-scoping-a-ds-set.md) with
`--include-leaves`. SET-AF113 left a ready shelf of **10 rows / 6,918 silo** and made six of them ready
itself; this set cuts **all six of those, 5,583 silo**, in four orders: four new modules, one insertion
and **eight promotions**.

| # | order | rows | silo | module(s) |
|---|---|---:|---:|---|
| A | the analytic continuation of the `diagOne` Whittaker coefficient | 1 | 1,993 | `AutomorphicForm/Adelic/WhittakerDiagOneContinuation.lean` (new) |
| B | the Weyl intertwining integral at `s = 1/2`: the two vanishing rows | 2 | 2,280 | `AutomorphicForm/Adelic/WeylIntertwiningTendsto.lean` (new) |
| C | the regularised Weyl integral, `s ↦ -s` induced, and the Schwartz closure | 2 | 675 | `AutomorphicForm/Adelic/WeylIntertwiningContinuation.lean` (new); insertion into `NumberTheory/AdelicFourier/SchwartzClosure.lean` |
| D | a nonzero `diagOne` coefficient at a maximal-compact point | 1 | 635 | `AutomorphicForm/Adelic/Cusp/WhittakerMaximalCompact.lean` (new) |
| **total** | | **6** | **5,583** | 4 new modules + 1 insertion + 8 promotions |

§0 the read; §1 the stories; §2 the scaffolds; §3 homes; §4 ground prep (the promotions); §5 what is
**not** cut, and why; §6 traps; §7 gates; §8 reproduce and the forecast; §9 the landing.

## 0. The read

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json > build/shelf13.json
python3 frontier.py --selfcheck
```

The 20-name unport correction list of SET-AF109 (`lean/tmp/af108/unport_final.txt`) is **again
identical** on this shelf — the corrected read (`build/shelf13_corr.json`) reproduces the plain read
exactly, so there is one set of figures:

| figure | value |
|---|---:|
| `needed [F terminal]` | **195 / 126,082** |
| frontier (union) | 2,239 / 1,005,550 |
| ready rows, all namespaces | **10 / 6,918** |
| leaves, all namespaces | **5 / 13,761** |
| withheld by the FR-0044 guard | 6 / 1,970 |
| cone / avoided | 2,103 / 982,173 · 140 / 74,620 |

**`--selfcheck` is INCONSISTENT**, still the same twenty names: the live **MD-005** phi-family inventory
(`ModularCurve.PhiGen.*`, `ModularCurve.{exists_phiIrreducible*, phiIrreducible_*}`,
`isInftySide_cuspInftyBar`), **MD-007**
(`ModularForm.heckeU_add_smul_slash_heckeDiagMatrix_slash_of_mem_Gamma0`) and
`WeierstrassCurve.Affine.ncard_fibSet`. No AF shelf row is affected.

**The AF ready shelf, quoted whole** (rank by silo; `prem` = graph premises, `lev` = leverage
cone/project):

| row (prefixes dropped where noted) | silo | prem | lev | what it is |
|---|---:|---:|---:|---|
| `AutomorphicForm.exists_whittakerCoefficient_diagOne_continuation_of_flat_family` | 1,993 | 10 | 1 / 1 | **A**: the `diagOne` coefficient continued to `Re s > 0` |
| `AutomorphicForm.tendsto_sub_one_half_mul_weylIntertwiningIntegral_sub_nhds_zero_of_flat_family_of_archSupportedAt` | 1,218 | 19 | 1 / 1 | **B**: `(s-1/2)(W(φ s,k) - W(φ s,1)) → 0`, `k` archimedean-supported |
| `WeierstrassCurve.bijOn_cyclicQuotientJ_isRoot_modularPolynomial_of_transcendental_j` | 1,133 | 20 | 1 / 5 | deferred (§5) |
| `AutomorphicForm.tendsto_sub_one_half_mul_weylIntertwiningIntegral_localWeyl_sub_nhds_zero_of_flat_family` | 1,062 | 16 | 1 / 1 | **B**: the same, `k` the local Weyl element at a finite place |
| `AutomorphicForm.SmoothCuspRealizationAt.exists_mem_maximalCompactAt_whittakerCoefficient_rightConv_diagOne_mul_ne_zero` | 635 | 10 | 1 / 2 | **D**: a nonzero coefficient at a maximal-compact point |
| `AutomorphicForm.exists_analyticOnNhd_sub_one_half_mul_weylIntertwiningIntegral_isInducedSection_of_isArchKFinite_family` | 574 | 12 | 2 / 3 | **C**: the regularised `Mreg`, analytic and induced at `-s` |
| `TateCurve.lineCoeff_eq_zero` | 142 | 3 | 1 / 1 | deferred (§5) |
| `NumberField.AdelicFourier.fourierIntegral_mem_schwartzBruhat` | 101 | 3 | 4 / 11 | **C**: the unrestricted Schwartz–Bruhat closure |
| `ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` | 36 | 2 | 1 / 3 | deferred (§5) |
| `ModularCurve.rep_tateModule_jOne_comm` | 24 | 1 | 1 / 6 | deferred (§5) |

**The premise audit was run before the cut** (FR-0338), on all 70 premise edges: every premise reads
`ported` except two `SHADOW` entries, both false alarms with a statement-identical port copy —
`norm_apply_eq_one_of_isGlobalAddChar` (the known notation artefact, ×3 across AF sets) and
`comp_mul_algebraMap_mem_pureTensorSet` (row C's Schwartz helper: `Space.lean:85` is byte-identical to
the pin's, the checker's twins lookup misses it). The premise homes are in
`lean/tmp/af114/premcheck.txt`; the definition layer is `ok` everywhere — the "absent" declarations of
the `part` modules are structure fields (2 of `Def_AutomorphicForm_WhittakerCoefficient`, 2 of
`Def_NumberField_AdelicLevel`, 2 of `Def_AdelicDock_LocalEmbedding`, 5 of
`Def_AutomorphicForm_SmoothCuspRealization`, 2 of `Def_M4aHerbrand_IdeleClassVocab`), not gates.

## 1. The stories

### A — the analytic continuation of the `diagOne` coefficient (1,993)

The set's headline, and the analytic-continuation step of the cusp-form Fourier expansion. For a flat
family `φ` of induced sections, a global additive character `ψ` with its local data, and a uniformiser
family, SET-AF113A proved the coefficient at the `diagOne` torus is, for `Re s > 1`,

  `w(E s, ξ, diagOne y) = cpowChar α (1/2 - s) y * ∑_j C_j(s) * (local factors) * (Euler product)`.

This row produces the **explicit continued** coefficient: the archimedean integrals `T1jR`/`T1jC` (the
real and complex Iwasawa weight–Fourier integrals, which converge on `Re w > 1/2` and
`Re w > (a+b)/2 + 1`), the Dedekind-zeta Euler product `∏' (1 - |Nv|^{-(2s+1)})`, and the local twisted
factors, assembled as the pin's `T1J`; then the five properties — holomorphy on `Re s > 0`, agreement for
`Re s > 1`, joint continuity, principal-idèle equivariance, and the polynomial-decay bound with its
finite fractional ideal `I` outside which the coefficient vanishes.

**It is a consumer of its own engine.** `port_advise` prices 69 helpers (≈1,543 lines) as new, and only
5 of them already in the port — but **7 of the 9 in-port-private hits are engine this set promotes**
(§4), so the order imports `T1F3_*`/`setIntegral_*`-class names instead of re-proving them, and the
remaining 11 binder-variant pointers are applied at the site (`T1jR` is the port's private
`EisensteinGeneral.Arch.realJ`; `T1F4_snd_apply_ne_zero` is `PlaceModulus.finComp_ne_zero`; …).

### B — the Weyl intertwining integral at `s = 1/2` (2,280, two rows)

The Weyl integral has a meromorphic continuation; at `s = 1/2` its pole is removable, in the two
supportedness variants that the Eisenstein theory consumes:

* `k` archimedean-supported at a single place `w` (a row isometry there, `1` elsewhere);
* `k = finEmbed (localEmbed v gl2Weyl)`, the local Weyl element at a finite place `v`.

Both read `(s - 1/2) * (W(φ s, k) - W(φ s, 1)) → 0` along `Re s > 1/2 → 1/2`. The pin proves the shared
engine **twice** — 16 declarations in `A5Kit` and in `W6Kit`, ≈314 lines — which is the advise's
*port once* block. This set writes it **once** (one module, both headlines), the AF112A pattern: the
engine is public at the pin's names, and the two variants differ only in the archimedean factor
(`archProd` vs `archF`) and the transport lemma.

The engine: `atom`/`finPart`/`tensor` (the local atom decomposition and the finite part),
`levelAtom_eq_atom`/`unrAtom_eq_atom`/`unrTwisted_eq_atom` (the ramified/unramified/twisted atom
identifications), `reindex` (moving a finite set of places out of a `finprod`), the integrability
lemmas (`integrable_atom_one_and_term_le` 71 lines, `integrable_finitePart` 58, `integrable_tensor`),
`norm_cpow_lt_one`, `two_le_absNorm`, `tendsto_zero_of_parts` (the product/tendsto splitting) and
`hasProd_of_hasProd_inv'` (in the port: `RankinSelberg.EulerUnfold.hasProd_of_hasProd_inv`).

### C — the regularised Weyl integral, and the Schwartz closure (675)

* `exists_analyticOnNhd_sub_one_half_mul_weylIntertwiningIntegral_isInducedSection_of_isArchKFinite_family`
  (574): for a family of induced sections that is `IsArchKFinite` and `IsKfSmooth` with holomorphic
  dependence, there are `a < 1/2` and `Mreg`, holomorphic on `{Re s > a}`, equal to
  `(s - 1/2) * covolume⁻¹ * W(φ s, g)` on `Re s > 1/2`, jointly continuous, and **inducing the `-s`
  character**: `Mreg s` is an induced section of `etaFst 1 α hα (-s)`, `etaSnd 1 α hα (-s)`. The pin's
  surface is 17 public declarations of a generic analytic flavour (`weylIntertwiningIntegral_finset_sum`,
  `differentiableOn_update_of_tendsto`, the zeta-regularisation `exists_zetaRegularisation`, the
  `IsK`-invariance `eq_of_isInducedSection_of_eqOn_K`), all of which belong public.
* `fourierIntegral_mem_schwartzBruhat` (101): the Fourier transform preserves `schwartzBruhat F` for an
  **arbitrary** global additive character — the translate-argument closing AF113E's
  `…_of_apply_eq_fourierChar_trace`. Inserted beside its premise in `SchwartzClosure.lean` (§3).

### D — a nonzero `diagOne` coefficient at a maximal-compact point (635)

For a genuine cusp realisation `R` of `Θ` and a factorizable test function `f` with
`rightConv R f ≢ 0`, there are `t₀` (trivial outside a finite `S`) and `k₀ ∈ maximalCompactAt K S` with
`w(rightConv R f, 1, diagOne t₀ * k₀) ≠ 0`. It is the "some coefficient does not vanish" step of the
cuspidal Fourier expansion, with the point controlled, and it consumes SET-AF113D's principal-idèle
`HasSum`, SET-AF112's smooth summability, and the unramified Hecke package. Its pin surface is **28
public declarations**, 19 of which the port already carries under `SmoothCuspRealizationAt.RS12*`
(`Cusp/UnramifiedPackage.lean`) — `placeEmbed_unipotent`, `det_placeEmbed_diagZ_one`,
`zIdele`/`zIdele_fst`/`zIdele_snd_*`, `centralScalar_comm`, `isHeckeCosetSystem_comp_equiv`,
`whittakerCoefficient_mul_right`/`_central`/`…_eq_of_forall`, `sum_whittakerCoefficient_mul_right_eq`, … —
so the order imports them and writes the `RS27` block plus the headline.

## 2. The scaffolds

Four new modules and one insertion are scaffolded before any order starts. All elaborate at the 200 k
edit-loop cap with only their `sorry`s; `check_port` reads the headline `ok` where the checker's
statement comparison agrees (see the §6 trap on the insertion's three rows).

| order | module | statements | scaffold `check_port` |
|---|---|---|---:|
| A | `AutomorphicForm/Adelic/WhittakerDiagOneContinuation.lean` | 1 | **1 ok** |
| B | `AutomorphicForm/Adelic/WeylIntertwiningTendsto.lean` | 2 | **2 ok** |
| C | `AutomorphicForm/Adelic/WeylIntertwiningContinuation.lean` | 1 | **1 ok** |
| C | insertion into `NumberTheory/AdelicFourier/SchwartzClosure.lean` | 3 | **3 ok** (module: 7 ok) |
| D | `AutomorphicForm/Adelic/Cusp/WhittakerMaximalCompact.lean` | 1 | **1 ok** |

The generator is `lean/tmp/af114/gen.py` (statements sliced from the pin `Theorems/` wrappers, imports
from the rows' premise homes plus the AF base); the insertion's declarations are written by hand in the
existing module, at the pin's names and in the module's own flattened convention (`Ws25FStab` dropped).

## 3. Homes

| row | premises' homes | why this home |
|---|---|---|
| A | `WhittakerDiagOneEulerProduct`, `EisensteinGeneral/{PiecePartialEulerProduct,PieceWeylIntegrability,ArchIntegralBound,LocalRam,LocalUnr}`, `Iwasawa/{Real,Complex}/Continuation`, `AddCharLocalComponents`, `LSeries/DedekindZetaEuler{Product}`, `CompletedDedekindZeta/RegularizedZeta`, `NumberField/IntegralAdeles`, `TateGlobal{FujisakiC3,ContinuousIdeleNorm}`, `GlobalAddChar/Circle` | new, above the whole Euler-product engine and the Iwasawa continuation rows; the subject is the `AutomorphicForm/Adelic` Whittaker coefficient, which is where the flat-family and Euler-product rows already live |
| B | `EulerProductMeromorphic`, `LocalAtomIntegrable`, `WeylIntegrable{,/PureTensorProd,/ShiftConvergence,/ShiftConvergenceArch}`, `WeylTranslateValues`, `BigCellExpansion`, `HeightWeylMass`, `ArchAtomValues`, `RankinSelbergEulerProduct`, `EisensteinGeneral/{ArchIntegralBound,Factorization,LocalUnr}`, `NumberField/HeightOneSpectrumSummable`, `CompletedDedekindZeta/RegularizedZeta` | new, above every premise; both headlines' premises include the AF113C meromorphic row, so no existing module sits above them all without a cycle |
| C (574) | `EulerProductMeromorphic`, `InducedSectionSpan`, `InducedSectionKRegular`, `AdelicIwasawa`, `BruhatEisenstein`, `KfSmoothSpan`, `WeylIntegrable`, `EisensteinGeneral/ArchIntegralBound`, `CompletedDedekindZeta/EulerProduct`, `HeightOneSpectrumSummable` | new, above the induced-section and continuation machinery (the module *is* the continuation of the Weyl integral along induced families) |
| C (101) | `Space` (the pure-tensor translate), `NonzeroTrace` (the character normalisation), the module's own AF113E row | **insertion**: the subject is exactly the module AF113E created, and the new row's proof opens with the row already there; the only importer is the set's own consumer zone, so the cascade is nil |
| D | `Cusp/UnramifiedPackage`, `MaximalCompactReductions`, `WhittakerDiagOneExpansion`, `WhittakerSmoothSummability`, `WhittakerSystem`, `HeckeCosetSeam`, `RightConvRegularity`, `TestFnTop`, `RankinSelbergShellIndicator`, `RepTheory/LocalLanglands/WhittakerShell`, `StandardAddChar/GlobalAndInfinite` | new, in `Cusp/` (the `SmoothCuspRealizationAt` theory's directory), above every premise; an insertion into `UnramifiedPackage` was rejected because the row consumes AF113D's principal-idèle expansion and the maximal-compact reduction, and keeping the cusp-realisation package free of its consumers is the directory's own convention |

All five homes are checked for import direction against `lean/tmp/af114/premcheck.txt` and for the wire
(§3 of the scoping note): every new module carries its `spec-pin:` pair; the insertion adds its pair to
a module that already carries one.

## 4. Ground prep — 8 promotions

`port_advise`'s *only as a port-private declaration* block, 9 names; 8 are promoted here (the ninth,
`T1jR`, is the port's private `EisensteinGeneral.Arch.realJ` — a rename, transcribed locally at the
pin's name because the pin's own file defines it):

| module | promoted | `check_port` before → after |
|---|---|---:|
| `AutomorphicForm/Adelic/WhittakerDiagOneEulerProduct.lean` | **5** (`addChar_neg_mul_eq_of_valued_le`, `setIntegral_integers_twist_eq_of_valued_sub_le`, `setIntegral_shell_twist_eq_of_valued_sub_le`, `valued_eq_of_valued_sub_lt`, `cpowChar_neg_add_half_mul_self`) | 1 ok → **6 ok** |
| `EisensteinGeneral/PiecePartialEulerProduct.lean` | **2** (`exists_fractionalIdeal_ne_zero_mem_of_forall_valued_le`, `exists_pos_finprod_absNorm_pow_toNat_neg_le_mul_abs_norm`, in `EisensteinGeneral.WeylGlue`) | 71 ok → **73 ok** |
| `AutomorphicForm/Adelic/RankinSelbergShellIndicator.lean` | **1** (`gl_ext`, in `AutomorphicForm.RankinSelberg.UnipotentSurgery`) | 41 ok → **42 ok** |

All `0 mismatch / 0 missing`. The wire needed no change: each promoted declaration is proved in a pin
`S_` file the module already names, so the checker diffs it directly. One promotion exposed a checker
subtlety that is now a rule for this set: `cpowChar_neg_add_half_mul_self` read **MISMATCH** while it
was spelled `(F : Type) [Field F] [NumberField F] (α …)` and reads `ok` once `F` is a section
`variable` (the pin's shape) — the checker's telescope comparison is sensitive to section-variable
provenance on a direct-name match.

## 5. What is not cut, and why

* **`WeierstrassCurve.bijOn_cyclicQuotientJ_isRoot_modularPolynomial_of_transcendental_j` (1,133)** —
  still false ready: its premise `ModularCurve.ModularPolynomialData.dvd_resultant_of_mul` has no port
  declaration and its own premise `phiIrreducible_all` is an MD-005 false marker (CARRY-FORWARD,
  SET-AF112).
* **`ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` (36)** — false ready (shadow premise);
  CARRY-FORWARD since SET-AF102.
* **`TateCurve.lineCoeff_eq_zero` (142)** and **`ModularCurve.rep_tateModule_jOne_comm` (24)** —
  definition-layer gates, registered in CARRY-FORWARD (SET-AF112).
* **The five leaves** (13,761 silo: `M4aTorus.completedRayL_fe` 12,126, the ray-class L-series row 684,
  the two Tate-curve point rows 471 + 247, the cyclotomic primes-over row 233) — all definition-layer
  gates, unchanged from SET-AF113.

## 6. Traps for this set

1. **B is a two-in-one order.** The pin proves the same 16-declaration engine in `A5Kit` (row 1) and
   `W6Kit` (row 2). Write it once, publicly, at the pin's names, with `atom`/`finPart`/`tensor`/
   `reindex`/`integrable_*` shared; the variants differ in `archProd` vs `archF`, in `transport_arch`
   vs `transport`, and in `tendsto_zero_of_parts` (two statements — the pin's second takes an extra
   `Af`; write the more general one and use it twice, or keep two `private` copies and say why).
2. **A's engine is `T1*`-labelled.** Keep the pin's names, drop the stage labels to the module
   namespace. `T1jR`/`T1jC` are the real and complex Iwasawa integrals of
   `Iwasawa/{Real,Complex}/Continuation.lean` (the port's `RealIwasawa`/`ComplexIwasawa` rows); their
   `_spec` lemmas are one-line applications, not transcriptions.
3. **The promotions are done.** Do not edit `WhittakerDiagOneEulerProduct`, `PiecePartialEulerProduct`,
   `RankinSelbergShellIndicator` or `SchwartzClosure` beyond the insertion point already scaffolded;
   if a name is still `private`, report it.
4. **The insertion's three statements read `ok` at the scaffold** (module: 7 ok, 0 mismatch) — the two
   helpers are pin-public and the module now wires the pin `S_` file that states them, so `check_port`
   diffs them directly. The module's own two `spec-pin:` pairs stay; do not add a third.
5. **D's surface is public.** 28 pin-public declarations; 19 are already in the port
   (`SmoothCuspRealizationAt.RS12*`, import them), and the `RS27` block plus the headline are yours. Keep
   the pin's `RS27`/`RS12T` labels as the module's inner namespaces (the `Cusp/UnramifiedPackage`
   precedent); `RS27.W1` is an `abbrev`.
6. **D's `evalAt` is the port's `AutomorphicForm.BorelIndicator.πv`** (a rename, byte-identical
   statement); `gl_ext` is promoted (§4).
7. **`AdelicDock` for row B's second headline**: `finEmbed (localEmbed v gl2Weyl)` — the port's
   `AdelicDock/localEmbedding` module, 62 of 65 declarations public (the 2 absent are the
   `IsLocalLevelOne` projection fields `lowerLeft`/`lowerRight`).
8. **Row C's `Mreg` is a bundled `∃`**: `∃ a Mreg, a < 1/2 ∧ (holomorphic) ∧ (agreement) ∧
   (continuous) ∧ (induced at -s)`. The last conjunct is the *only* place `-s` appears; do not reorder
   the five.

## 7. Gates

Per order: `check_port` **0 mismatch / 0 missing** with every added declaration `ok` (or a manager-written
`pin:` marker); the module's own `lake build` under `flock`/`timeout`, silent but for its `sorry`s
(removed); `#print axioms` on every headline → `[propext, Classical.choice, Quot.sound]`; `dedup.py` /
`move_dead.py`; the set-end consumer zone in `spec/` is the manager's. No tree build.

## 8. Reproduce

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json > build/shelf13.json
python3 frontier.py --selfcheck
python3 port_advise.py $(sed 's/^/--nodes /' ../../lean/tmp/af114/rows.txt | tr '\n' ' ') \
  --json build/af114_advise.json
```

The measured substitutions: **46 declarations already in the port (≈597 lines)**, 11 binder-variant
pointers, 2 statement variants, **16 shared engine declarations (≈314 lines, written once)** and
**8 promotions**.

The post-landing read is the same command on the landed tree (`build/shelf13_final.json`):
`needed [F terminal]` **189 / 120,499**, ready **8 / 3,000**, leaves 5 / 13,761, withheld 6 / 1,970
(§9).

## 9. The landing, measured

**Status: landed (2026-11-28).** Four orders, six rows, four new modules, one insertion, eight
promotions.

| order | module | lines | declarations | `check_port` |
|---|---|---:|---|---|
| A | `AutomorphicForm/Adelic/WhittakerDiagOneContinuation.lean` (new) | **1,868** | 1 public + 68 `private`, all live | **1 ok** |
| B | `AutomorphicForm/Adelic/WeylIntertwiningTendsto.lean` (new) | **1,934** | 30 public (28 engine + 2 headlines) | **30 ok** |
| C | `AutomorphicForm/Adelic/WeylIntertwiningContinuation.lean` (new) | **638** | 17 public | **17 ok** |
| C | `NumberTheory/AdelicFourier/SchwartzClosure.lean` (insertion) | +101 | +3 public | **7 ok** |
| D | `AutomorphicForm/Adelic/Cusp/WhittakerMaximalCompact.lean` (new) | **506** | 10 public (9 written + headline; 19 imported) | **10 ok** |
| — | promotions (§4) | 0 new | +8 public | **6 · 73 · 42 ok** |
| — | `spec/SetAF114Consumer.lean` (2 zones) | **101** | consumer, not wired | **silent** |

**5,047 lines** of new module code for 5,583 pin lines (0.90×) — the set is a consumer wave: the
engine it does not re-prove is either promoted (§4), imported from the port (§4, §1), or written once
for two headlines (order B). Every file `0 mismatch / 0 missing`, its own `lake build` exit 0 under
`flock`, its edit loop silent at the 200 k cap, `move_dead` **0 declarations** in all five, and
`dedup --cross` over the five modules **0 clusters / 0 removable lines**. The six headlines'
`#print axioms`: exactly `[propext, Classical.choice, Quot.sound]`, no `sorryAx`.

**The consumer zone** (two zones, no `#check`s): (1) the unrestricted Schwartz–Bruhat closure composed
with `integrable_of_mem_schwartzBruhat` and applied twice — the transform is integrable and the space
is closed under the iterated transform at an *arbitrary* character; (2) **B with C**: AF114C's
regularised `Mreg` (holomorphic on `Re s > a`, agreeing with `(s - 1/2) covolume⁻¹ W`) and AF114B's
first row (`(s-1/2)(W k - W 1) → 0`) give `Mreg s k - Mreg s 1 → 0` at `1/2` along `Re s > 1/2` — the
regularised integral's boundary difference vanishes, from the two statements and no new analysis.

**Plan vs actual.**

* **The measured saving is exactly the set's silo.** `needed [F terminal]` **195 / 126,082 →
  189 / 120,499**: six nodes and **5,583 lines**, the cut's own figure. Nothing dragged an
  out-of-scope premise.
* **The engine-write-once decision paid 157 lines and a clean dedup.** Order B's two pins prove the
  same 16-declaration `A5Kit`/`W6Kit` block; the port wrote it once (14 written + 2 imported) and
  `dedup --cross` over the five modules reads 0 clusters. `tendsto_zero_of_parts` is the one statement
  the two pins disagree on: the general form (the second pin's, with `Af`) subsumes the first, whose
  call site passes `Af := fun _ _ => 1` and closes with `simpa only [one_mul]` — the only adaptation in
  row 1's proof.
* **`private` and the surface gate.** Order A's 68 engine declarations are `private` because the pin
  states them `private` and its file's only public declaration is the headline; order B's 28 are
  public because they are the two rows' *shared* engine — and because principle 5 (public API) applies
  to it; orders C and D are public because the pin's own surfaces are (17 and 28 declarations). Every
  module's checked surface equals its pin's public surface; nothing needed a `decl_markers.tsv` row.
* **One deletion, not a deferral.** A transcribed the pin's 12-declaration `diagOne` value dictionary
  and 7 helpers it alone consumed; the block is byte-identical to `WhittakerDiagOneEulerProduct.lean`'s
  private copy (which has its own consumer), so it was **deleted** — `move_dead` to a fixpoint,
  1,868 lines from 2,021, every one of the 69 remaining declarations reachable from the headline. The
  one home is recorded in `CARRY-FORWARD.md`.
* **A v4.34 trap worth carrying.** The pin's two-argument `Finset.prod_le_prod` is
  `Finset.prod_le_prod₀` now (bare `prod_le_prod` demands `[MulLeftMono N]`, which `ℝ` lacks): three
  sites in order A. Order B needed `attribute [local implicit_reducible] InfiniteAdeleRing AdeleRing
  FiniteAdeleRing` for the pin's `Function.update … ↑i` rewrites (FR-0238 class) — one `local` line, no
  heartbeat effect. Order C's `hψ'_inf` needed a `mkInf` type pin because `AdeleRing` is a `def` to a
  product.
* **The one promotion friction** is FR-0344: a promoted pin-private row with `F` written as an
  explicit binder read MISMATCH until it was re-spelled with the pin's section `variable`.

**Post-landing read.** `needed [F terminal]` **189 / 120,499**; ready **8 / 3,000** (was 10 / 6,918);
leaves 5 / 13,761 and withheld 6 / 1,970 unchanged. **Four rows / 1,665 silo became ready because of
this set**, each citing exactly one of the six:

| new ready row | silo | cites |
|---|---:|---|
| `AutomorphicForm.exists_whittakerCoefficient_bruhatEisenstein_continuation_summable_norm_tsum_le_rpow_neg_of_isArchKFinite_family` | 872 | A |
| `AutomorphicForm.tendsto_…_sub_nhds_zero_of_flat_family_of_mem_maximalCompactAt_singleton` | 480 | B (`localWeyl`) |
| `AutomorphicForm.tendsto_…_sub_nhds_zero_of_flat_family_of_mem_maximalCompactAt_empty` | 168 | B (`archSupportedAt`) |
| `NumberField.AdelicFourier.tsum_translate_eq_inv_measure_mul_tsum_fourierIntegral` | 145 | C (Schwartz closure) |

The two `_of_mem_maximalCompactAt_*` rows are B's two variants generalised from a single supported
place to an element of `maximalCompactAt K S` (a singleton and the empty set) — the natural next
story, and the cheapest next set (both are B's engine applied once more).

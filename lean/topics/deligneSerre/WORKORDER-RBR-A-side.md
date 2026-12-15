# WORKORDER — the A-side Riemann bilinear block, and what else stands before the `(C₁)` sorry

**Status: scoping note, 2026-12-15.** Target: remove the single `sorry` in
`Reserve/AbelJacobi/ModularUniformization.lean`, i.e. the pin row
`ModularCurve.ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH`
(`133`), by porting the A-side Riemann bilinear block behind `281`'s first premise.
Pin `anthropics/fermats-last-theorem@aa2d8b3`; port `mathlib v4.34.0`.

Companions: [PLAN-consumers-clearance](PLAN-consumers-clearance.md) §5b–§5e and §7 (the
plan and the two-sided costing rule), [PLAN-consumers](../aj/PLAN-consumers.md) §3.3 and
§6.1 (the `D1` multiplier/Petersson family), [PLAN-W3-honest-integral](../aj/PLAN-W3-honest-integral.md)
§7 (the W4a/W4b split), [TOPIC-modular-period-comparison](TOPIC-modular-period-comparison.md)
§4 (the comparison alternative), and [refactor.md](../refactor.md).

## 0. The headline: what is really left

The default `frontier.py` reading counts the target as ported because the statement is
declared (with `sorry`) in `Reserve/`, and the union reading also credits whole pin files
wired by a partial module (`PeterssonPeriodPairing` wires the two pairing files,
`PeterssonBoundaryUnfolding` wires `693`, `GammaFundamentalSetBoundary` wires `267`). Read
the true tree with the Reserve excluded and exact names:

```text
python3 tools/deps/frontier.py \
  --target ModularCurve.ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH \
  --frontier names --port-root lean/FLTForHuman --rank --top 0
```

It reads: target cone `452` nodes / `187,201` raw pin lines; tree holds `401` of those
nodes; **`38` rows / `16,566` raw pin lines remain** (`9` of them are flagged by the
frontier report as unable to reach F without the pruned complex-analytic subject). One of those 38 is `86`
(`periodAlongOf_apply_eq_sub_of_hasDerivAt`), already recorded as ported in
`Reserve/ModularCurve/Period/PinRecord.lean` through `ModularCurve.periodAlongOf_eq_sub`;
one is `290`, whose statement is the inequality half of the public
`ModularCurve.PeriodRealStructureOf.finrank_parabolicHoms_real_le`; one is `80`, already
proved privately as `integral_gammaFundamentalSet_eq_sum_fd` in
`ModularCurve/Analytic/PeterssonBoundaryUnfolding.lean:675`.

The landing since `PLAN-consumers-clearance` was written:

* `693` (`integral_petersson_gammaFundamentalSet_eq_sum_conj_periodOf_mul_edgeIntegral`) is
  in `ModularCurve/Analytic/PeterssonBoundaryUnfolding.lean` (`1 ok / 0 mismatch`);
* `267` (`gammaFundamentalSet_boundary_sidePairing_of_slash_eq_add`) is in
  `ModularForms/Analytic/GammaFundamentalSetBoundary.lean` (`1 ok / 0 mismatch / 3 own`);
* `1028` is in `ModularCurve/Period/RealizeDerivSlashDecay.lean`; `625` is in
  `RealizeOfDerivResidue.lean`; `814` is `MeromorphicSmulEq.lean`; `219` and `313` are
  delivered. So `419` and `445` now have all their imports in the tree and are assemblies.
* `PeterssonPeriodPairing.lean` currently reads `6 ok / 0 mismatch` and already holds
  `pet`, `measurableSet_gammaFundamentalSet`, `pet_conj`, `eq_of_pet_eq`,
  `exists_cuspForm_re_period_eq`, `period_mul_and_parabolic`.
* **B side does not yet discharge the A rows.** The uniform `(C₁)`
  (`AlgebraicCurve.isPrincipal_of_mem_periodLattice`) is in the tree, but no declaration
  relates its `periodLattice` to `ΛH`/`periodAlongOf` (the plan's §5a absence test still
  holds). `twin_scan.py --port lean/FLTForHuman` over the 37 genuinely missing rows reports
  every one `new`: there is no exact public or private twin under a uniform name. The
  B-side lemmas that matter here are the generic analytic ones (normalisation, reciprocity,
  exponentiation), not these A-side multiplier/Petersson/local-model rows.

So the RBR block is **not** the whole of the remaining work. It is the first, cleanly
separable phase; after it lands, `frontier.py` with the RBR rows supplied through `--port`
still reads **`28` nodes / `12,491` raw pin lines** before `133`; adding `419`/`445` still
leaves **`26` nodes / `11,627` raw pin lines**. §2 identifies that second block.

## 1. Scope of the RBR block (the requested phase)

The RBR block is the pin's tiled-boundary Riemann bilinear relation for `X_H`:

* the boundary/tiling rows already landed: `267` and `693`;
* the remaining rows below. `port_advise` over the eight new rows sees 40 target
  declarations already in the tree (≈321 lines), 14 private promotion candidates, and 39
  names shared between `596`/`810`/`1052` (≈475 duplicate target lines).

| row | pin lines | tree state | work and measured reuse | new port lines |
|---|---:|---|---|---:|
| `80` `integral_gammaFundamentalSet_eq_finsum_integral_fd` | 80 | private `integral_gammaFundamentalSet_eq_sum_fd` at `PeterssonBoundaryUnfolding.lean:675` | promote/restate the public `∑ᶠ` form; its helpers `aedisjoint_tiles`, `measurePreserving_smul`, `setIntegral_smul_fd` are private there too (promote or re-export) | 10–20 |
| `596` `sum_periodOf_mul_edgeIntegral_eq_zero` | 596 | absent; `port_advise`: 13 declarations already in the tree (63 lines, mostly private engine helpers); same engine as the landed `693` with `Φh = V * slashC` and un-conjugated `cχ = periodOf`, not `conj ∘ periodOf` | **generalise the landed `693` engine once** (in `PeterssonBoundaryUnfolding.lean` or a factored `PeterssonBilinear` module), then `596` is the second side-pairing/solution; do not copy the ~400-line CuspAnalytics/Primitive/Tile/Edge prelude (FR-0399) | 80–150 |
| `810` `exists_mem_periodLatticeOf_eq_sum_intCast_mul_edgeIntegral_of_isParabolicHom` | 810 | absent; `port_advise`: 7 declarations already in the tree (25 lines); `ResidueTrace` and `PeterssonBoundaryUnfolding` supply most of the prelude (21 importable public declarations and 14 private promotions across the block) | new: coboundary/cocycle section, edge evaluations `I_mul_integral_ray`/`integral_arc`, corners/limits, `solution`; share the tiled engine and the public `UpperHalfPlane.ResidueTrace` rows (`mob`, `hasDerivAt_mob`, `im_mob_pos`, `ofComplex_mob`, …) | 450–550 |
| `1052` `exists_isParabolicHom_sum_intCast_mul_edgeIntegral_eq_periodOf` | 1,052 | absent; depends on `452`; shares the `810`/`596` engine; `port_advise`: 7 declarations already in the tree (30 lines) | new: the `Algebra` section (cocycle presentation, `coind`, `WordProp`, `ell_out`, `wordProp`), assembly, `solution` | 550–700 |
| `452` `HeckeEis.existsUnique_coeffCocycles_sl2z_apply_S_ST_eq` | 452 | absent; tree has only `HeckeEis.coeffCocycles` in `ModularForms/EichlerShimura/CoeffCohomology.lean` | self-contained `SL₂(ℤ)` cocycle uniqueness (`Ext`, `sig`/`ups`/`cc`, normal form, `sec`, `main`); port into `ModularForms/EichlerShimura/CoeffCocyclesSL2Z.lean` (or extend `CoeffCohomology.lean`); no `Reserve`/B-side twin | 320–380 |
| `391` `petersson_mem_periodLatticeOf_iff_re_periodOf_int` | 391 | absent; 9 declarations already in the tree (≈150 lines), 4 private promotions in `PeriodLatticeBasis` (`fg_SL2Z`, `fg_Gamma0`, `finite_addMonoidHom_real`, `addMonoidHom_eq_of_eqOn_gen`), and `period_mul_and_parabolic`/`exists_cuspForm_re_period_eq`/`pet_conj`/`eq_of_pet_eq` are public | new: `gT`, `gS`, `Gp`, `ray`, `arc`, `PD`, `PDZ`, `sum_half_split`, `bilRe`, `bilRe_int`, `solution`; uses `693`, `596`, `810`, `1052`, and the public pairing half in `PeterssonPeriodPairing` | 180–250 |
| `124` `petersson_mem_periodLatticeOf_iff_re_periodOf_int_gammaH` | 124 | absent | `PetLatTransport` (`neg_one_zpow_eq_or`, `mem_or_neg_mem_of_mem_sup`, `transport`, `solution`) over `391` and `194` | 80–120 |
| `194` `exists_linearEquiv_cuspForm_sup_zpowers_neg_one_dualMap_periodOf` | 194 | absent; only named in a `PeterssonPeriodPairing` docstring | linear equivalence between `CuspForm (Γ ⊔ Subgroup.zpowers (-1)) 2` and `CuspForm Γ 2` with its period/dual-map/lattice clauses; one helper `slash_neg_two` is private in `SumResidueGammaH` | 130–180 |
| `290` `finrank_real_parabolicHoms_le_two_mul_finrank_cuspForm_of_isCongruenceSubgroup` | 290 | `PeriodRealStructureOf.finrank_parabolicHoms_real_le` is the stronger conjunction | one-line `.2` adapter or derive at the use | 5–10 |
| `86` `periodAlongOf_apply_eq_sub_of_hasDerivAt` | 86 | `ModularCurve.periodAlongOf_eq_sub`; recorded in `Reserve/ModularCurve/Period/PinRecord.lean` | none; do not re-declare | 0 |

**Price of the RBR phase: ≈1,800–2,300 new port lines** (raw pin lines of the eight new
rows: `3,699`; `80` is effectively already paid; `267`/`693` are landed). The range is
dominated by `452` + `1052` + `810`; `596` is cheap only if the `693` engine is
generalised rather than copied.

### 1.1 Order and homes

1. **One-home engine pass first.** Factor/generalise the tiled-boundary engine of
   `PeterssonBoundaryUnfolding.lean` (the `cχ` conjugation split, `Φt`/`Φh`, the primitive
   transport and edge/corner rows) so `596`/`810`/`1052` import it. Keep the public surface
   of a wired module to pin rows, or give every newly public helper its `own:` marker in
   `spec/decl_markers.tsv` and re-run `check_port.py`; the precedent is the DPAIR
   `pairElt`/`slashAt` promotion in `GammaFundamentalSetBoundary.lean`.
2. **Parallel independent leaves:** `452` (HeckeEis cocycle presentation) and `194`
   (`CuspForm` `-1` linear equivalence) depend on no other RBR row. `80` and the `290`/`86`
   adapters are small and can be done in the same pass.
3. **`596` and `810`** once the engine is public; then **`1052`** after `452` (or in
   parallel with a local stub-free port of `452`).
4. **`391`** after `596`/`810`/`1052` and the `80`/`290` adapters; then **`124`** after
   `391` and `194`.
5. **Suggested homes:** the tiled-boundary engine and `596`/`810`/`1052` stay under
   `ModularCurve/Analytic/` (the module of the landed `693`, or a factored sibling);
   `452` under `ModularForms/EichlerShimura/` beside `CoeffCohomology.lean`; `391`+`124`
   under `ModularForms/EichlerShimura/` beside `PeterssonPeriodPairing.lean` (or one new
   `RiemannBilinear.lean` wiring both pin sources); `194` under `ModularCurve/Period/`
   beside `PeriodLatticeBasis.lean` (or in `PeterssonPeriodPairing`'s cone). Every new
   module carries its `spec-pin:` lines to the `S_` and `Thm_` sources (pinned `aa2d8b3`).

### 1.2 Gates

* Edit-loop green with no warnings, `-DautoImplicit=false -DmaxHeartbeats=200000`, no tree
  build; one module per build command if a build is needed.
* `python3 spec/check_port.py <new module>` green for each pin-wired module; any
  deliberate respelling in `decl_markers.tsv` with a reason, nothing else.
* `#print axioms` on every public headline is `[propext, Classical.choice, Quot.sound]`.
* `dedup.py` on the touched modules: 0 clusters, or each survivor named (promotions are
  not duplicates).
* No `sorry`, `axiom`, `native_decide`, raised heartbeat cap, or `Reserve` import.
* A pin source list for the RBR rows (all `aa2d8b3`):
  `P2M/Sol/S_ModularCurve_sum_periodOf_mul_edgeIntegral_eq_zero.lean`,
  `S_ModularCurve_exists_mem_periodLatticeOf_eq_sum_intCast_mul_edgeIntegral_of_isParabolicHom.lean`,
  `S_ModularCurve_exists_isParabolicHom_sum_intCast_mul_edgeIntegral_eq_periodOf.lean`,
  `S_HeckeEis_existsUnique_coeffCocycles_sl2z_apply_S_ST_eq.lean`,
  `S_ModularCurve_petersson_mem_periodLatticeOf_iff_re_periodOf_int.lean`,
  `S_ModularCurve_petersson_mem_periodLatticeOf_iff_re_periodOf_int_gammaH.lean`,
  `S_ModularCurve_exists_linearEquiv_cuspForm_sup_zpowers_neg_one_dualMap_periodOf.lean`,
  `S_FLT_Gamma0FundamentalSet_integral_gammaFundamentalSet_eq_finsum_integral_fd.lean`
  (raw URL form:
  `https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/P2M/Sol/<file>`).

## 2. What RBR alone does and does not do

RBR closes `281`'s first premise
(`petersson_mem_periodLatticeOf_iff_re_periodOf_int_gammaH`). It does **not** remove the
sorry. The `frontier.py --port` check above says after the whole RBR phase (supplying
`596, 810, 1052, 452, 391, 124, 194, 80, 290, 86` as ported) the target still needs
**28 rows / 12,491 raw pin lines**; after `419`/`445` as well, **26 rows / 11,627 raw pin
lines**. Those rows split into:

| group | rows (pin lines) | state / cost |
|---|---|---|
| residue assemblies (`419`, `445`) | 419 + 445 = 864 | all imports delivered (`625`, `1028`, `156` in `SumResidueGammaH`, `814`, `place_deg_eq_one_…`); `445` still carries its own `Good`/`reg`/`Res` prelude rather than a one-call body, so price ≈250–450 port lines, not 50 |
| W4a smoothing/local-model/orbit rows | `509`, `478`, `1215`, `841`, `410`, `406`, `239`, `405`, `704`, `332`, `91` (5,630 pin lines) | **not in the tree**. `LevelOneResidue.lean` already has `pOne`/`pTwo`/`bump`/`box`/`recip`/`gcut`/`cover`/`pu`/`pu_contDiff`/`finsum_pu_mob`/`dbarR`; `port_advise` hands back 56 declarations (≈498 lines) and 9 private promotions, but the heavy heads (`1215`, `841`, `410`/`406`/`239`) are new. Old W3 plan price for W4a was ≈3,931 + 187 (13 nodes / 6,308 lines); after the landed `LevelOneResidue`/`ResidueTrace`/`PeterssonBoundaryUnfolding` reuse the working estimate is ≈3,000–3,900 port lines for W4a, plus `874` ≈600–700 |
| W4b residual | `874` (`exists_mem_periodLatticeOf_tendsto_windingPairing_smoothedFundamental`, 874 pin lines) | not in the tree; depends on `841`, `239`, `478`, `509`, `810`, `86`; estimate ≈600–700 port lines |
| multiplier/unitary chain | `281`, `548`, `242`, `121`, `256`, `275`, `606`, `604`, `384`, `265`, `796` (4,378 pin lines) | not in the tree; `port_advise` finds only 72 declarations/685 lines already in the port, 29 private promotion candidates, 45 shared prelude names (≈648 duplicate lines). Estimate ≈2,500–3,500 port lines after reuse; `281` itself is mostly new (`UnitaryReciprocityH`) |
| criterion assembly | `495`, `117`, `133` (745 pin lines) | `495` is assembly over `281` + delivered `219`; `117` is assembly over `445`, `814`, `495`; `133` is assembly over `117`, delivered `219`, `exists_realizeOf_eventuallyEq_of_meromorphic_gammaH`, `meromorphicOrderAt_realizeOf`, `ord_eq_zero_of_not_mem_of_realizeOf_tendsto`, `exists_pt_eq_of_mem`, `jqModC_mem_intFormRatiosC`; together ≈250–400 port lines. Home `133` and `117`/`495` in the tree (`ModularCurve/Period/`), then replace the `sorry` in `Reserve/AbelJacobi/ModularUniformization.lean` by a one-line citation to the tree `133` (and let `ModularCurve/Period/AbelJacobiMap.lean`'s `hC1` hypothesis be discharged there where wanted) |

So the second block after RBR is **≈6,000–7,500 port lines** on the current modular route,
and RBR is only ≈20–25 % of the full remaining cost to the sorry. The old plan's
"≈2,535 behind `117`" and "548 ≈230 new lines" figures measured files, not the transitive
cone; the `frontier.py` reading above is the corrected price of the same route.

### 2.1 The discussion this note should force

The docs already anticipated this family: [PLAN-consumers](../aj/PLAN-consumers.md) §3.3
prices the multiplier/Petersson family at 43 nodes / 20,400 pin lines and calls it
optional, §6.1 recommends the exponentiation chain instead, and
[PLAN-W3-honest-integral](../aj/PLAN-W3-honest-integral.md) §7 splits it into W4a (the
modular computation, "survives every decision", ≈3,931 + 187) and W4b (the reciprocity
block, 810/874/693/1052/596, 4,025, not scheduled). Since then:

* the exponentiation chain's modular use needs the period comparison at `X_H`, which
  [PLAN-consumers-clearance](PLAN-consumers-clearance.md) §5a/§5e and
  [TOPIC-modular-period-comparison](TOPIC-modular-period-comparison.md) §4 retired/left
  unbuilt (it needs the value-level quotient dictionary, no measured price);
* the torsion-dual route was struck in §5e;
* the B-side uniform `(C₁)` exists, but no bridge to `ΛH` is declared.

Therefore **on the only remaining modular route, the non-RBR part of D1 (W4a + the
multiplier/unitary chain) is required to remove the sorry**. Two ways forward:

1. **Recommended, if RBR is the chosen route:** land the RBR phase first as a self-contained
   work order (≈1,800–2,300 lines; it unblocks `124` and closes the mathematical heart
   `281` misses). In parallel, scope the W4a reuse against `LevelOneResidue.lean` /
   `ResidueTrace` / `PeterssonBoundaryUnfolding` (the definition layer is already mostly
   there under `UpperHalfPlane`, so the old ≈3,931 may drop), then schedule W4a, the
   multiplier chain, and finally `495`/`117`/`133`. Expect ≈8,000–10,000 new port lines in
   total to the sorry, not ≈2,000.
2. **Only alternative worth re-opening:** the comparison/bridge route of
   `TOPIC-modular-period-comparison` §4 (the value-level quotient dictionary), which would
   let B's delivered uniform `(C₁)`/reciprocity serve `X_H` and avoid the modular
   multiplier family. It is not measured and its piece 2 is the load-bearing new
   mathematics; do not start it without a scoping round of its own.

Unless the second is chosen, the RBR work order above is necessary but not sufficient; the
multiplier/smoothing cone should be scheduled explicitly rather than assumed to be
"already ported".

## 3. Reproduction and tooling notes

All commands from the repository root; no Lean build needed.

```bash
# true remaining cone (Reserve excluded, no file-level wire credit)
python3 tools/deps/frontier.py \
  --target ModularCurve.ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH \
  --frontier names --port-root lean/FLTForHuman --rank --top 0

# same after the RBR phase is simulated as landed
python3 tools/deps/frontier.py \
  --target ModularCurve.ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH \
  --frontier names --port-root lean/FLTForHuman \
  --port ModularCurve.sum_periodOf_mul_edgeIntegral_eq_zero \
  --port ModularCurve.exists_mem_periodLatticeOf_eq_sum_intCast_mul_edgeIntegral_of_isParabolicHom \
  --port ModularCurve.exists_isParabolicHom_sum_intCast_mul_edgeIntegral_eq_periodOf \
  --port HeckeEis.existsUnique_coeffCocycles_sl2z_apply_S_ST_eq \
  --port ModularCurve.petersson_mem_periodLatticeOf_iff_re_periodOf_int \
  --port ModularCurve.petersson_mem_periodLatticeOf_iff_re_periodOf_int_gammaH \
  --port ModularCurve.exists_linearEquiv_cuspForm_sup_zpowers_neg_one_dualMap_periodOf \
  --port FLT.Gamma0FundamentalSet.integral_gammaFundamentalSet_eq_finsum_integral_fd \
  --port ModularCurve.finrank_real_parabolicHoms_le_two_mul_finrank_cuspForm_of_isCongruenceSubgroup \
  --port ModularCurve.periodAlongOf_apply_eq_sub_of_hasDerivAt \
  --rank --top 0

# exact-statement twins in the tracked tree (default Reserve excluded)
python3 tools/deps/twin_scan.py --node <pin node> \
  --port /home/haitao/proj/reasonix-sandbox/flt_for_human/lean/FLTForHuman

# declaration-level reuse / private promotions / shared preludes
python3 tools/deps/port_advise.py --nodes <pin nodes> --json <out.json>
```

Reading traps confirmed in this scoping round:

* `frontier.py`'s default port roots include `Reserve`, and its union reading credits the
  whole pin source file of any `spec-pin:` wire (`PeterssonPeriodPairing.lean` wires the
  two pairing sources; `PeterssonBoundaryUnfolding.lean` wires `693`;
  `GammaFundamentalSetBoundary.lean` wires `267`). Use `--frontier names --port-root
  lean/FLTForHuman` for a true "is the statement in the tree" reading, then correct the
  few different-name/private cases by hand.
* `twin_scan.py --port FLTForHuman` needs the path to exist relative to the repo root;
  `FLTForHuman` alone silently indexes `0 modules` because the tree lives under `lean/`.
* `port_advise`'s `drags` section is blind to pin private preludes (FR-0405); use the
  `substitutions`/`factor`/`residue` sections (or `twin_scan`'s prelude counts) instead.

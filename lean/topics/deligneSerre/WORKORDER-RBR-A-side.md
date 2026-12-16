# WORKORDER — the A-side Riemann bilinear block, and what else stands before the `(C₁)` sorry

**Status: complete (2026-12-15).** All remaining rows of the cone are ported; the `(C₁)`
`sorry` is gone and the modular mouth module now lives in the tree as
`ModularCurve/Period/ModularUniformization.lean` (the former `Reserve/AbelJacobi/` copy is
removed). `frontier.py` reads target `133` as ported (0 remaining rows). Target: remove the
single `sorry` in the modular mouth module, i.e. the pin row
`ModularCurve.ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH`
(`133`), by porting the A-side Riemann bilinear block behind `281`'s first premise, then the
multiplier/unitary chain.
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

## 4. Delivered status (2026-12-15)

### 4.1 RBR phase — complete, reviewed

All target rows of §1 are ported/proved (row 86 remains the existing
`ModularCurve.periodAlongOf_eq_sub`, recorded in `Reserve/ModularCurve/Period/PinRecord.lean`).

New modules under `FLTForHuman/`:

* `ModularForms/EichlerShimura/CoeffCocyclesSL2Z.lean` (535) — row 452.
* `ModularCurve/Period/PeriodLatticeNegOne.lean` (243) — row 194.
* `ModularCurve/Period/RealParabolicRank.lean` (32) — row 290 adapter.
* `ModularCurve/Analytic/RiemannBilinear.lean` (328) — row 596; imports the shared engine.
* `ModularCurve/Analytic/RiemannBilinearIntegrality.lean` (690) — row 810.
* `ModularCurve/Analytic/RiemannBilinearPeriodOf.lean` (700) — row 1052.
* `ModularForms/EichlerShimura/RiemannBilinearPairing.lean` (243) — row 391.
* `ModularForms/EichlerShimura/RiemannBilinearGammaH.lean` (130) — row 124.

Existing module edited: `ModularCurve/Analytic/PeterssonBoundaryUnfolding.lean` (805). Row 80 is
now public as `FLT.Gamma0FundamentalSet.integral_gammaFundamentalSet_eq_finsum_integral_fd`;
`measurableSet_smul_fd`, `measurePreserving_smul`, `setIntegral_smul_fd`, `aedisjoint_tiles`, and
the shared tiled-boundary engine (`fdC`, `Ubox`, `measurableSet_fdC`, `isOpen_Ubox`,
`im_gt_of_mem_fdC`, `fdC_subset_Ubox`, `im_pos_of_mem_Ubox`, `sqrt3_div_two_gt`, `ray_mem_Ubox`,
`decay_weaken`, `V`, `D`, `D_apply`, `norm_D_le`, `continuous_D`, `I_smul_D_sub`,
`integrableOn_ray`, `intervalIntegrable_arc`, `slashAt_decay`, `deriv_slashAt_decay`,
`differentiableOn_slashAt`, `hasDerivAt_slashAt`, `continuousOn_slashAt`, `hasDerivAt_V`,
`continuousOn_V`, `V_bound`) are public; `RiemannBilinear.lean` and
`RiemannBilinearIntegrality.lean` import it rather than copying the engine. `spec/decl_markers.tsv`
has 25 `own:` rows for deliberately respelled promoted helpers; the target headlines are exact pin
statements with no marker. `logs/frictions.md` has `FR-0410`.

### 4.2 First post-RBR dispatch — complete, reviewed

Rows 419, 445, 509, 410, 405, 704, 384, 332, 265, 91 are ported/proved. New modules under
`FLTForHuman/`:

* `ModularCurve/Period/ResidueAssembly.lean` (688) — rows 419 and 445.
* `ModularCurve/Analytic/SmoothedFundamental.lean` (435) — `Def_ModularCurve_SmoothedFundamental`
  fragment (`puCut`, `puCut` lemmas, `ModularCurve.smoothedFundamental`,
  `smoothedFundamental_nonneg`, `smoothedFundamental_eq_sum`) and row 509.
* `Analysis/Complex/LocalModelPairing.lean` (424) — row 410.
* `ModularCurve/Period/MeromorphicOrder.lean` (113) — row 91 (`OrderFiniteProof` engine shared).
* `ModularCurve/Period/ParabolicCharExpansion.lean` (417) — row 384.
* `ModularCurve/Period/UnitaryMultiplierConstancy.lean` (283) — row 265.
* `ModularCurve/Period/SlashOrder.lean` (171) — shared Möbius/order/slash engine for 405/332/704.
* `ModularCurve/Period/EllipticOrder.lean` (224) — row 405.
* `ModularCurve/Period/OrbitReps.lean` (211) — row 332.
* `ModularCurve/Period/DegreeZero.lean` (541) — row 704.

Gate readings at handoff: all ten wired modules `50 ok / 0 mismatch / 0 missing / 0 own / 0 kw`;
RBR modules also green; `#print axioms` clean on all public declarations; `dedup.py` 0 duplicate
clusters in both batches; all imports narrow; no `sorry`/`axiom`/`native_decide`, no module
`maxHeartbeats`, no `Reserve` imports; `logs/frictions.md` has `FR-0411`. No marker entries were
needed for this batch.

### 4.3 Final tail and modular-mouth move — complete, reviewed (2026-12-15)

Rows `1215`, `841`, `478`, `406`, `239`, `874` (W4a/winding), `796`, `604` (multiplier leaves),
`606`, `275`, `256`, `121`, `242` (tail block A), and `548`, `281`, `495`, `117`, `133` (tail
block B) are ported. New modules under `FLTForHuman/`:

* `ModularCurve/Analytic/UnfoldingPrelude.lean` (253) — shared W4a `sm`/`dsm`/`∂̄` prelude
  (pinned to row 1215).
* `ModularCurve/Analytic/InvariantLocalModel.lean` (1009) — row 1215.
* `ModularCurve/Analytic/SidePairingIntegral.lean` (556) — row 841.
* `ModularCurve/Analytic/SmoothedFundamentalIntegral.lean` (749) — rows 478 and 406.
* `ModularCurve/Analytic/WindingPairing.lean` (905) — rows 239 and 874.
* `ModularCurve/Period/UntwistInvariant.lean` (694) — row 796.
* `ModularCurve/Period/CuspFormMultiplier.lean` (358) — row 604.
* `ModularCurve/Period/MultiplierPeriod.lean` (506) — row 606.
* `ModularCurve/Period/ChainPeriod.lean` (255) — row 275.
* `ModularCurve/Period/PeriodPeterssonLattice.lean` (213) — row 256.
* `ModularCurve/Period/MultiplierExpPeriod.lean` (142) — row 121.
* `ModularCurve/Period/MultiplierGammaH.lean` (212) — row 242.
* `ModularCurve/Period/NormMultiplierPetersson.lean` (282) — row 548.
* `ModularCurve/Period/MultiplierCriterion.lean` (285) — row 281.
* `ModularCurve/Period/CuspFormKillsMultiplier.lean` (76) — row 495.
* `ModularCurve/Period/AbelSufficiency.lean` (131) — row 117.
* `ModularCurve/Period/CriterionC1XH.lean` (135) — row 133 (`(C₁)` closed).
* `ModularCurve/Period/ModularUniformization.lean` (moved from
  `Reserve/AbelJacobi/ModularUniformization.lean`, 865) — the modular mouth, wired to its
  `Thm_`/`S_` sources: the pin's exact statement
  `ModularCurve.exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf`
  is checked `ok`, and its closed form `exists_abelJacobiUniformization` discharges the pin's
  Hecke-input and lattice-stability hypotheses.

Manager-side edits: `PeterssonBoundaryUnfolding.lean` promotions for rows 841/606 (including the
single public `SmoothedReciprocityOf.integrableOn_petersson`, now imported by `MultiplierPeriod`);
`PeriodLatticeBoundary.lean` promoted to `spec-pin` wiring and removed from the legacy checker
list; `spec/decl_markers.tsv` has the nine documented `own:` entries of the mouth's named
predicates/closed form and `NormMultiplierPetersson`'s `exists_unitary_with_cuspForm`;
`logs/frictions.md` has `FR-0412`–`FR-0416`. Final gates: all 20 checked modules
`133 ok / 0 mismatch / 0 missing / 19 own / 0 kw`; `#print axioms` clean on all public headlines
(moved mouth declarations included); `dedup.py` over the 20 modules reports one named surviving
2-line body coincidence (`WindingPairing.kC` vs the private `UntwistInvariant.FC`
`fun z => F (ofComplex z)`), no duplicated engine; no `sorry`/`axiom`/`native_decide`, no module
`maxHeartbeats`, no `import Mathlib`, no `Reserve` imports from tree code; `frontier.py` reads
the target as ported (0 remaining rows). The `Reserve` mouth file is deleted; no module imports
its old path.

## 5. Remaining cone and dependency order

With §4 landed, `frontier.py --target
ModularCurve.ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH
--frontier names --port-root lean/FLTForHuman` reads **18 rows / 8,527 raw pin lines** including
the target `133` (17 rows / 8,394 lines before the target). The dependency layers are:

```text
layer 1 (6 rows, 4,340 lines)
  1215, 841, 796, 604, 478, 406
layer 2 (1 row, 239)
  depends on 1215 and 406
layer 3 (1 row, 874)
  depends on 841, 239, 478
layer 4 (1 row, 606)
  depends on 796, 478, 874 (and landed 405, 704, 91)
layer 5 (1 row, 275)
  depends on 606 (and landed 91, 405, 332, 704)
layer 6 (1 row, 256)
  depends on 275 (and delivered PeriodLatticeBoundary)
layer 7 (1 row, 121)
  depends on 256, 604 (and landed 391)
layer 8 (1 row, 242)
  depends on 121 (and landed 194)
layer 9 (1 row, 548)
  depends on 242 and 445 (landed ResidueAssembly; also delivered 814)
layer 10 (1 row, 281)
  depends on 548 and 265 (landed UnitaryMultiplierConstancy; landed 124)
layer 11 (1 row, 495)
  depends on 281
layer 12 (1 row, 117)
  depends on 495 and 445 (landed ResidueAssembly; delivered 814, primitives)
layer 13 (target, 133)
  depends on 117 and the delivered 219/GAGA/place rows
```

Recommended parallel dispatch: **two simultaneous orders** — the W4a/winding order
(`1215`, `841`, `478`, `406`, then `239` → `874`) and the multiplier-leaves order (`796`, `604`).
Then one serial order for the tail `606` → `275` → `256` → `121` → `242` → `548` → `281` → `495` →
`117` → `133`. If only one agent is available, the same order can be done sequentially in that
order; the only cross-order waits are `606` on `874` (from the W4a/winding order) and the tail's
uses of `445` and `265` (already landed).

### 5.1 Row-by-row brief

All pin sources are under `P2M/Sol/S_<stem>.lean` with the matching statement wrapper
`Theorems/Thm_<stem>.lean` in `anthropics/fermats-last-theorem@aa2d8b3`. The pin clone is at
`/home/haitao/proj/fermats-last-theorem`; raw URLs use
`https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/P2M/Sol/<file>`.

| row | pin lines | pin source stem | remaining deps | landed reuse and suggested home | scope notes / rough new port lines |
|---|---:|---|---|---|---|
| `1215` `ModularCurve.exists_invariant_localModel_dbarLogDeriv_eq_sum_finsum_translate_of_finiteIndex` | 1,215 | `ModularCurve_exists_invariant_localModel_dbarLogDeriv_eq_sum_finsum_translate_of_finiteIndex` | none | `Analysis/Complex/LocalModelPairing.lean` (410), `ModularCurve/Analytic/SmoothedFundamental.lean` (509/defs), `Analysis/Complex/{Dbar,Pompeiu,MeromorphicResidue}.lean`, `ModularForms/Analytic/LevelOneResidue.lean`; suggested home `ModularCurve/Analytic/InvariantLocalModel.lean` | largest remaining row; assemble local models over orbifold representatives and translates; preserve low-cap discipline; ≈800–1,000 |
| `841` `ModularCurve.integral_dbar_mul_cuspForm_gammaFundamentalSet_eq_sidePairing` | 841 | `ModularCurve_integral_dbar_mul_cuspForm_gammaFundamentalSet_eq_sidePairing` | none | public row 80 in `PeterssonBoundaryUnfolding`, `gammaFundamentalSet_boundary_sidePairing_of_slash_eq_add` (`GammaFundamentalSetBoundary.lean`), public tiled engine (`Φt`, `fdC`, `slashAt`, measure transport); suggested home `ModularCurve/Analytic/SidePairingIntegral.lean` | ∂̄/Stokes identity over the fundamental set reducing to the side pairing; do not duplicate the public engine; ≈500–650 |
| `796` `ModularCurve.exists_invariant_untwist_of_multiplier_eq_exp_periodOf` | 796 | `ModularCurve_exists_invariant_untwist_of_multiplier_eq_exp_periodOf` | none | `ModularCurve/Period/MeromorphicOrder.lean` (91), delivered `ExistsEquivariantPrimitive.lean` (`exists_hasEquivariantPrimitiveOf`), `periodAlongOf_smul_sub_periodAlongOf_eq_periodOf`; suggested home `ModularCurve/Period/UntwistInvariant.lean` | construct the invariant untwisted function `Φ` and its local/order properties; ≈450–550 |
| `604` `ModularCurve.exists_cuspForm_multiplier_eq_exp_periodOf_of_norm_eq_one` | 604 | `ModularCurve_exists_cuspForm_multiplier_eq_exp_periodOf_of_norm_eq_one` | none | `ModularCurve/Period/ParabolicCharExpansion.lean` (384), `RealParabolicRank.lean` (290), RBR `RiemannBilinearPairing.lean` (391), delivered `PeterssonPeriodPairing.lean`, `PeriodRealStructureOf` in `PeriodLatticeBasis.lean`, `ParabolicHoms*.lean`; suggested home `ModularCurve/Period/CuspFormMultiplier.lean` | the pin file carries a large duplicated preamble; unique main is the cusp-form realization via `ParabolicCharExpansion` + `exists_cuspForm_re_period_eq`; ≈80–150 |
| `478` `FLT.Gamma0FundamentalSet.tendsto_integral_mul_smoothedFundamental` | 478 | `FLT_Gamma0FundamentalSet_tendsto_integral_mul_smoothedFundamental` | none | public row 80, `SmoothedFundamental.lean` (509/defs), `AutomorphicForm/UpperHalfPlane/Gamma0FundamentalSet.lean`, `ModularFundamentalDomain.lean`; suggested home `ModularCurve/Analytic/SmoothedFundamentalIntegral.lean` | approximate identity limit of the smoothed integral; reuse the partition-of-unity API; ≈250–350 |
| `406` `ModularCurve.tendsto_integral_mul_smoothedFundamental_mul_finsum_translate` | 406 | `ModularCurve_tendsto_integral_mul_smoothedFundamental_mul_finsum_translate` | none | `SmoothedFundamental.lean` (defs/509), delivered `Gamma0FundamentalSet`; suggested home same `SmoothedFundamentalIntegral.lean` or `ModularCurve/Analytic/SmoothedIntegralTransport.lean` | integral against the translate sum; ≈200–300 |
| `239` `ModularCurve.exists_invariant_localModel_tendsto_integral_dbarLogDeriv_smoothedFundamental_periodAlongOf` | 239 | `ModularCurve_exists_invariant_localModel_tendsto_integral_dbarLogDeriv_smoothedFundamental_periodAlongOf` | `1215`, `406` | landed `509`, `410`, `86`; suggested home `ModularCurve/Analytic/WindingPairing.lean` | combine the invariant local model with the smoothed integral limit; ≈180–250 |
| `874` `ModularCurve.exists_mem_periodLatticeOf_tendsto_windingPairing_smoothedFundamental` | 874 | `ModularCurve_exists_mem_periodLatticeOf_tendsto_windingPairing_smoothedFundamental` | `841`, `239`, `478` | landed `509`, `810` (`RiemannBilinearIntegrality.lean`), `86`; suggested home `ModularCurve/Analytic/WindingPairing.lean` | the winding-pairing/period-lattice membership theorem; ≈550–700 |
| `606` `ModularCurve.exists_mem_periodLatticeOf_sum_periodAlongOf_add_petersson_eq_of_multiplier_eq_exp` | 606 | `ModularCurve_exists_mem_periodLatticeOf_sum_periodAlongOf_add_petersson_eq_of_multiplier_eq_exp` | `796`, `478`, `874` | landed `91`, `405`, `704`, `SmoothedFundamental`, `Analysis/Complex/{Pompeiu,MeromorphicResidue}.lean`, `ExistsEquivariantPrimitive.lean`; suggested home `ModularCurve/Period/MultiplierPeriod.lean` | the smoothed period-plus-Petersson membership; depends on the W4a/winding output; ≈350–500 |
| `275` `ModularCurve.exists_chain_periodAlongOf_add_petersson_eq_zero_of_multiplier_eq_exp` | 275 | `ModularCurve_exists_chain_periodAlongOf_add_petersson_eq_zero_of_multiplier_eq_exp` | `606` | landed `91`, `405`, `332`, `704`, `DegreeZero.lean`, `OrbitReps.lean`; suggested home `ModularCurve/Period/ChainPeriod.lean` | orbit-representative chain of period sums; ≈200–300 |
| `256` `ModularCurve.periodAlongOf_add_petersson_mem_periodLatticeOf_of_multiplier_eq_exp` | 256 | `ModularCurve_periodAlongOf_add_petersson_mem_periodLatticeOf_of_multiplier_eq_exp` | `275` | delivered `ModularCurve/Period/PeriodLatticeBoundary.lean` (`sum_periodAlongOf_mem_periodLatticeOf_of_boundary_eq_zero`); suggested home `ModularCurve/Period/PeriodPeterssonLattice.lean` | boundary decomposition into period sums; ≈150–220 |
| `121` `ModularCurve.multiplier_eq_exp_of_periodAlongOf_add_petersson_mem_periodLatticeOf` | 121 | `ModularCurve_multiplier_eq_exp_of_periodAlongOf_add_petersson_mem_periodLatticeOf` | `256`, `604` | landed RBR `391` (`RiemannBilinearPairing.lean`), `PeterssonPeriodPairing.lean`; suggested home `ModularCurve/Period/MultiplierExpPeriod.lean` | identify the multiplier from the period+Petersson identity; ≈80–120 |
| `242` `ModularCurve.ComplexPlaceDictionaryOf.multiplier_eq_exp_of_abelJacobi_add_petersson_eq_zero_gammaH` | 242 | `ModularCurve_ComplexPlaceDictionaryOf_multiplier_eq_exp_of_abelJacobi_add_petersson_eq_zero_gammaH` | `121` | landed RBR `194` (`PeriodLatticeNegOne.lean`); suggested home `ModularCurve/Period/MultiplierGammaH.lean` | gammaH bundle/adapter over the general multiplier row; ≈150–220 |
| `548` `ModularCurve.ComplexPlaceDictionaryOf.exists_norm_multiplier_eq_one_and_abelJacobi_add_petersson_mem_periodLatticeOf_gammaH` | 548 | `ModularCurve_ComplexPlaceDictionaryOf_exists_norm_multiplier_eq_one_and_abelJacobi_add_petersson_mem_periodLatticeOf_gammaH` | `242` | landed 445 (`ResidueAssembly.lean`), `MeromorphicSmulEq.lean` (814), `PeterssonPeriodPairing.lean`, `PeriodRealStructureOf`; suggested home `ModularCurve/Period/NormMultiplierPetersson.lean` | unitary twist/reference function and Petersson condition; pin preamble is largely delivered; ≈200–300 |
| `281` `ModularCurve.ComplexPlaceDictionaryOf.multiplier_eq_one_of_norm_eq_one_of_abelJacobi_mem_periodLatticeOf_gammaH` | 281 | `ModularCurve_ComplexPlaceDictionaryOf_multiplier_eq_one_of_norm_eq_one_of_abelJacobi_mem_periodLatticeOf_gammaH` | `548` | landed `265` (`UnitaryMultiplierConstancy.lean`), RBR `124` (`RiemannBilinearGammaH.lean`); suggested home `ModularCurve/Period/MultiplierCriterion.lean` | the converse-Abel multiplier criterion; unique `UnitaryReciprocityH` engine; ≈180–250 |
| `495` `ModularCurve.ComplexPlaceDictionaryOf.exists_cuspForm_mul_exp_periodOf_eq_one_of_abelJacobi_mem_periodLatticeOf_gammaH` | 495 | `ModularCurve_ComplexPlaceDictionaryOf_exists_cuspForm_mul_exp_periodOf_eq_one_of_abelJacobi_mem_periodLatticeOf_gammaH` | `281` | landed `219`, `UnitaryMultiplierConstancy`, `ParabolicCharExpansion`; suggested home `ModularCurve/Period/CuspFormKillsMultiplier.lean` | kill the multiplier by a cusp form; duplicated preamble can import the delivered rows; ≈150–220 |
| `117` `ModularCurve.ComplexPlaceDictionaryOf.exists_meromorphic_meromorphicOrderAt_eq_of_abelJacobi_mem_periodLatticeOf_gammaH` | 117 | `ModularCurve_ComplexPlaceDictionaryOf_exists_meromorphic_meromorphicOrderAt_eq_of_abelJacobi_mem_periodLatticeOf_gammaH` | `495` | landed `445`, `814` (`MeromorphicSmulEq.lean`), `ExistsEquivariantPrimitive.lean`; suggested home `ModularCurve/Period/AbelSufficiency.lean` | multiply by `exp (primitive of f)` as in the pin; ≈50–80 |
| `133` `ModularCurve.ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH` | 133 | `ModularCurve_ComplexPlaceDictionaryOf_isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH` | `117` | landed `219` (`OrdZeroOfRealize.lean` plus premises), `exists_realizeOf_eventuallyEq_of_meromorphic_gammaH` (GAGA), `meromorphicOrderAt_realizeOf`, `exists_pt_eq_of_mem`, `jqModC_mem_intFormRatiosC`; suggested home `ModularCurve/Period/CriterionC1XH.lean` | final assembly; after it lands, replace the `sorry` in `Reserve/AbelJacobi/ModularUniformization.lean` with a one-line citation to the tree theorem (Reserve may import the tree; the tree must never import Reserve); optionally discharge `hC1` in `ModularCurve/Period/AbelJacobiMap.lean` if wanted; ≈50–80 |

The new-port line figures above are working estimates, not caps; use `port_advise.py --nodes …`
and `twin_scan.py` against the current tree for each row before writing. In particular, the rows
from `604` through `133` carry large duplicated pin preambles that are already in the tree under
`PeriodRealStructureOf` / `PeterssonPeriodPairing` / `ExistsEquivariantPrimitive` /
`MeromorphicSmulEq` / `SmoothedFundamental`; do not copy them.

## 6. Dispatch instructions for the new session

### 6.1 Ordering and parallel split

* **Wave A (can start immediately; two parallel agents on disjoint modules):**
  1. **W4a/winding order:** `1215`, `841`, `478`, `406`, then `239` → `874`. The first four are
     independent; `239` waits on `1215`/`406`; `874` waits on `841`/`239`/`478`. Suggested new
     homes: `ModularCurve/Analytic/InvariantLocalModel.lean`,
     `SidePairingIntegral.lean`, `SmoothedFundamentalIntegral.lean`, `WindingPairing.lean`.
     `841` and `478` must import the public row 80 and the promoted tiled engine from
     `PeterssonBoundaryUnfolding.lean`; `874` imports `RiemannBilinearIntegrality.lean` for row 810
     and `SmoothedFundamental.lean` for 509.
  2. **Multiplier-leaves order:** `796`, `604`. `796` imports `MeromorphicOrder.lean` (91); `604`
     imports `ParabolicCharExpansion.lean` (384), `RealParabolicRank.lean` (290),
     `RiemannBilinearPairing.lean` (391) and the delivered pairing/parabolic-hom rows. These two
     have no dependency on Wave A; after they land, this agent should stop and report (it must not
     start `606`, which waits for `874`).
* **Wave B (after Wave A's `874` and the multiplier-leaves order (`796`, `604`) are landed): one serial tail order:**
  `606` → `275` → `256` → `121` → `242` → `548` → `281` → `495` → `117` → `133`. Suggested new
  homes: `ModularCurve/Period/{MultiplierPeriod,ChainPeriod,PeriodPeterssonLattice,MultiplierExpPeriod,MultiplierGammaH,NormMultiplierPetersson,MultiplierCriterion,CuspFormKillsMultiplier,AbelSufficiency,CriterionC1XH}.lean`
  (subject names may move to `ModularCurve/Analytic/` where the row is analytic). `548` uses the
  landed `ResidueAssembly.lean` (445); `281` uses `UnitaryMultiplierConstancy.lean` (265) and
  `RiemannBilinearGammaH.lean` (124); final `133` uses `117` plus the delivered 219/GAGA/place rows.
* **Closing step:** the tree `133` lands in its new tree module, then edit
  `Reserve/AbelJacobi/ModularUniformization.lean` only to replace the `sorry` with a one-line
  citation to the tree theorem (check it still compiles; Reserve may import `FLTForHuman`, never the
  reverse). Do not change the tree's `AbelJacobiMap.lean` unless the `hC1` hypothesis is to be
  discharged there too; either is acceptable, the required deliverable is the tree `133` plus the
  Reserve file `sorry`-free.

### 6.2 Agent authorization and collaboration rules

* The new session is the manager. Agents dispatched from this order are porting proof bodies; they
  **must not spawn further subagents**. If a row needs manager-side work (promoting an existing
  `private` block to remove duplication, adding a missing definition fragment, or a small hub
  edit), the agent may do it itself for its own scope after consulting
  `lean/topics/instructions.md` — but it must not edit a file being edited by another concurrent
  agent; report a blocker instead. Keep one home per statement; do not duplicate the promoted
  engine or the smoothed/local-model machinery.
* **Build discipline is absolute** (see the §1.2 gates and `lean/porting-playbook.md` §3.5):
  * Edit loop: `timeout 110 flock /tmp/flt.lock lake env lean -DautoImplicit=false -DmaxHeartbeats=200000 <file>`.
  * Never measure a build-time blow-up: no heartbeat ladders, cap bisection, timing tables. A
    declaration exceeding the 200000 cap is an instance-inference defect to diagnose with
    `set_option trace.Meta.synthInstance true` / `diagnostics true` and fix/restructure. Never add
    `set_option maxHeartbeats`; never raise the cap.
  * No whole-tree `lake build`; one module per command if a module build is needed; log under the
    git-ignored scratch/log area (`lean/tmp/wo-rest/`). All commands finish well under two minutes.
  * If two agents are active, both must wrap `lake`/`lean` invocations in `flock /tmp/flt.lock` so
    builds serialize and do not damage the tree.
* **Imports:** use only narrow, specific mathlib imports; never `import Mathlib` in a library
  module. New modules must not import `Reserve`.
* **Statement checking:** new pin-wired modules declare `spec-pin:` lines to their `S_` and
  `Theorems/Thm_` sources. `spec/decl_markers.tsv` entries are **only** for genuinely changed
  signatures/spellings — `private` → public promotions need no marker (the checker matches public
  statements against the wire). Run `python3 spec/check_port.py <module>` on every touched/new wired
  module and report `ok / mismatch / missing / own`; fix warnings; `#print axioms` on every public
  headline must be `[propext, Classical.choice, Quot.sound]`; `dedup.py` on the touched modules
  should read 0 clusters (or name each survivor); append a tagged friction entry to
  `lean/logs/frictions.md` only for reusable issues.
* **No `sorry`, `axiom`, `native_decide`, or module `maxHeartbeats`.** Public API stays public;
  helpers may be `private`. Do not commit/push.

### 6.3 Final gates for the new session

1. Each new/touched module silent at `-DmaxHeartbeats=200000` with no warnings; targeted
   olean builds one module per command where needed.
2. `spec/check_port.py` green on all new/touched wired modules (0 mismatch / 0 missing; `own` only
   documented deliberate respellings).
3. `#print axioms` clean on every public headline in the new modules and on the final `133`.
4. `dedup.py` over the new modules reads 0 new duplicate clusters; no copied tiled-boundary,
   smoothed-fundamental, local-model, or multiplier engine.
5. No broad `import Mathlib`, no `Reserve` import from tree code, no tree-wide `lake build`.
6. `Reserve/AbelJacobi/ModularUniformization.lean` has no `sorry` in the `(C₁)` statement and its
   `#print axioms` is clean (or the statement cites the tree theorem whose axioms are clean).
7. Report per row: ported / blocked / home; checker, axioms, dedup readings; any promotions or hub
   edits; friction entries.

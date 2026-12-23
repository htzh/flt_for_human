# Rebuilt Hecke layer — first target scoping: algebraic correspondence and period-lattice stability

**Status: Stage 0, Stage 1, Milestone M1, Layer 1, Layer 2 Part 1 (cusp place,
cusp-order bridge, `diffQExp_injective` on regular differentials, `diamondOp`), and
Layer 2 Part 2 (`diamondAut`/`diffEquiv_diamond` + `HeckeLevelWitness`) landed
(2026-12-21); three-layer architecture adopted (2026-12-21); Layer 3
(`QExpCorrespondence`, matching, and period-lattice stability) plus the diamond and
`q ∣ M` (`U_q`) extensions landed (2026-12-21); Layer 4 wiring (`Hecke/InstanceWiring.lean`,
algebraic `periodLatticeOf_gammaH_heckeDiamondStable`, and retirement of the legacy
contour proof in `Period/HeckeStability.lean`) landed (2026-12-21); Phase 3
cellPair wiring, direct `T_ℓ`/diamond commutation, and legacy retirement landed
(2026-12-21, see `TOPIC-rebuild-2-cellpair-adjoint-gaps.md` §6.5).**
**Follow-up (2026-12-21):** the remaining transitive leak into
`ModularCurveBridgeInstance` is cut (see §9.1); the weight-two switch was surveyed and
reported as a gap rather than attempted (§9.2).
**Bridge scaffolding removed (2026-12-22).** The temporary `B`-parameterized
`ModularCurveBridgeData` scaffolding is gone: `ModularCurveBridgeInterface.lean`,
`ModularCurveBridgeInstance.lean`, and `Hecke/InstanceWiring.lean` are deleted.
The public bridge is now the concrete, unconditional API in
`FLTForHuman/Modular/Interface/{PeriodDictionary,CuspOrder,DiamondDictionary,HeckeWitness,CellPairing}.lean`,
with the analytic construction in `FLTForHuman/Modular/Analysis/DiamondHelpers.lean`.
The Hecke layer imports `Modular.Interface.*` and `Modular.Algebra.*` directly;
it never imports `Modular.Analysis.*`. See §10 for the file map, API, and import
audit.
**Weight-two newform rebuild (2026-12-22).** `Hecke/HeckeCommute.lean` gains
the `U_q` commutation laws, `Hecke/WeightTwoNewforms.lean` gains multiplicity
one, the newform orthonormal eigenbasis, the corrected oldform space
(including the `d = 1` inclusion oldforms, §9.3.4), the unconditional
`U_q`-eigenform statement and the primitive-form decomposition
(§§9.3.3–9.3.5).
**Parent:** [TOPIC-period-comparison-decoupling.md](TOPIC-period-comparison-decoupling.md).
**Follow-up:** [TOPIC-rebuild-2-cellpair-adjoint-gaps.md](TOPIC-rebuild-2-cellpair-adjoint-gaps.md) — audit of the `PrimitiveFormBasis`-leak fix via `CellHermitianPairing.cellPair`: clean assets, import-cone leak paths, and the gaps in the automorphism/pullback/trace-adjunction route.
**Owner:** this session.

This note scopes the first rebuilt-Hecke target described in the request:

1. define the algebraic correspondence action `T_alg = trace_β ∘ pullback_α` on
   `FirstKind (XH M H)` and prove it preserves the algebraic `periodLattice`;
2. match `T_alg` with the classical q-expansion Hecke operator `T_mod` on
   `SH M H = CuspForm (GammaH M H) 2` using the `ModularCurveBridgeData` dictionary;
3. derive period-lattice stability `T_mod.dualMap w ∈ ΛH M H` from (1), (2) and
   `B.latticeEq`.

**Binding architecture decision (2026-12-21; superseded 2026-12-22 — see §10).**
The interface is not the temporary
`B`-parameterized scaffolding: it is the permanent wall between **(1) Riemann
surfaces + line bundles** (`RiemannSurface/` and `PlaceLineBundles.lean`), **(2)
modular-curve bridge data** (`ModularCurveBridgeInterface.lean` /
`ModularCurveBridgeInstance.lean` and `B`), and **(3) pure algebra + q-expansions**
(`FLTForHuman/Hecke/`). The rebuild closes every analytic transport gap in Layer 1,
exposes only algebraic/q-expansion tools through Layer 2, and keeps Layer 3 free of
analysis, `CuspFormFirstKind`, `QExpandNorm`, and ad hoc base-change tricks. See §0
for the detailed layer contracts. In particular, the former cheap shortcut — exposing
`CuspFormFirstKind.diffQExp_FX_injective` and re-exporting the raw
`PlaceLineBundles.sturm_vanishing` — is retired.

The blueprint is directionally right, but scoping changes three of its premises:

* **Step 1 is mostly already in the tree**, in a cleaner form than the blueprint
  suggests: `AlgebraicCurve/AbelJacobi/CorrespondenceVec.lean` already proves
  coordinate period-lattice stability for an arbitrary algebraic correspondence, and
  `AlgebraicCurve/AbelJacobi/PeriodLatticeReal.lean` converts it to the basis-free
  `periodLattice`. No new upper-half-plane or path-lifting proof is needed.
* **Step 2's `T_mod` does not exist as a rebuilt object.** The natural operator is the
  existing `CuspForm.heckeTLinH 2 hℓ hℓM`. For general `H` its q-expansion law is
  diamond-twisted, not the scalar `χ(ℓ)` law in the blueprint; the scalar law holds
  only on a nebentypus component (or in the trivial-character case).
* **Step 2's `sturmVanishing` is not directly usable, and the raw re-export is
  retired.** The Interface's current `sturmVanishing` is just the universal
  `PlaceLineBundles.sturm_vanishing` theorem on an abstract compact Riemann surface
  `X` for sections of `MeroField X`; it is not stated for `XH M H`, `diffQExp`,
  `Place ℂ (XH M H)`, or differentials. The rebuild does **not** replace it by
  importing `CuspFormFirstKind.diffQExp_FX_injective`. Instead, Layer 1 transports
  Sturm vanishing through `MeroFieldBridge` to divisors on `Place ℂ F` and then to
  regular differentials; Layer 2 uses the cusp-place/`diffQExp` dictionary to derive
  `B.diffQExp_injective` from that line-bundle theorem. No consumer outside the
  Instance ever sees the raw analytic statement or `CuspFormFirstKind`.

The expensive part is not the period lattice: it is the **XH q-expansion formula for
`trace_β ∘ pullback_α`**. Ported templates exist (the X1 correspondence port and the
unported FLT `ModLH` engine), but there is no XH version in the port. This is the main
effort and the main source of estimate variance.

---

## 0. The permanent architectural wall: three strict layers

The interface is the permanent architectural boundary, not the temporary
`B : ModularCurveBridgeData` scaffolding. The three layers and their import
discipline are:

| layer | files | allowed content | forbidden content |
|---|---|---|---|
| **Layer 1** — Riemann surfaces + line bundles | `RiemannSurface/` (`MeroFieldBridge.lean`, `PlaceLineBundles.lean`, …) | analytic surface ↔ place dictionary, divisors, line bundles, Sturm vanishing, Riemann–Roch | modular curves, `XH`, `qExpansion`, `CuspFormFirstKind`, Hecke operators |
| **Layer 2** — modular-curve bridge data | `ModularCurveBridgeInterface.lean`, `ModularCurveBridgeInstance.lean` | the sealed fields of `B`, proved once in the Instance from Layer 1 and modular-curve geometry | algebraic theorems that belong to the rebuilt Hecke layer (correspondence q-exp formula, `T_mod`/`T_alg` matching, lattice stability) |
| **Layer 3** — pure algebra + q-expansions | `FLTForHuman/Hecke/` | `B`-parameterized algebra, q-expansion calculus, correspondence formulas, period-lattice stability | analysis, `RiemannSurface/`, `CuspFormFirstKind`, `QExpandNorm`, ad hoc base-change tricks, raw `sturmVanishing` |

`B` is the *carrier* of the wall, not the wall itself. Its fields may mention only
Layer-1/geometry objects and algebraic/q-expansion data; every proof in Layer 3 is
pure algebra/q-expansion calculation over `B`. The Instance is the single place where
heavy analytic/modular-curve imports are allowed to meet the interface.

### Layer 1 contract — prove the analytic transport first

Home: `RiemannSurface/PlaceLineBundles.lean` and `RiemannSurface/MeroFieldBridge.lean`
(zero modular-curve assumptions; no `XH M H` in statements).

1. **`PlaceLineBundles.sturm_vanishing_place`.** Transport
   `sturm_vanishing` from an abstract compact Riemann surface `X` to
   `Place ℂ F` using `MeroFieldBridge` (which identifies the analytic surface on
   `Place ℂ F` with its function field `F`; the existing dictionary pieces are
   `chartsRead F`, `toPlace_homeomorph`, `orderAt_eq_placeAt_ord`). Statement:
   for `f ∈ L(D)` on `Place ℂ F`, if
   `v.ord f > deg(D) - D(v)` at a place `v`, then `f = 0`.
   There are no modular-curve hypotheses.
2. **`PlaceLineBundles.eq_zero_of_ordDifferential_gt_two_mul_genus_sub_two`.**
   Pick a nonzero canonical differential `η₀` and let
   `η₀K = canonicalDivisorOf η₀`, with `deg η₀K = 2g - 2`. Any regular
   differential `ω ∈ regularDifferentials ℂ F` is `ω = f • η₀` with
   `f ∈ L(η₀K)`. Applying `sturm_vanishing_place` to `D = η₀K` gives:
   if `v.ordDifferential ω > 2g - 2` at some place `v`, then `ω = 0`
   (in particular, if `ω` vanishes to infinite order at `v`, then `ω = 0`).
   Proof of the vanishing: `v.ord f = v.ordDifferential ω - v.ordDifferential η₀
   = v.ordDifferential ω - η₀K(v) > (2g - 2) - η₀K(v) = deg η₀K - η₀K(v)`.

### Layer 2 contract — only algebraic/q-expansion tools cross the wall

Home: `ModularCurveBridgeInterface.lean` (field types) and
`ModularCurveBridgeInstance.lean` (proofs).

1. **Cusp order ↔ `diffQExp`.** Expose the cusp place as `cuspInftyXH`
   (`ModularCurve.cuspInfty` is already the rational-level cusp of `QAdicPlace.lean`,
   so the complex cusp uses the `XH` suffix) and the Instance field
   `ordDifferential_cuspInfty_of_diffQExp_eq_zero`:
   for **nonzero** `ξ`,
   `diffQExp (XH M H) ξ = 0 → 2g - 2 < (cuspInftyXH M H).ordDifferential ξ`.
   The nonzero hypothesis is necessary: `ordDifferential 0 = 0`, so the literal
   implication for all `ξ` is false when `g ≥ 1`; for nonzero `ξ` the implication is
   the correct cusp-order statement (and is vacuously sharp for kernel elements).
   Combined with Layer 1's `eq_zero_of_ordDifferential_gt_two_mul_genus_sub_two`, this
   proves `diffQExp_injective` on regular differentials **through Riemann surfaces +
   line bundles**, not from `CuspFormFirstKind.diffQExp_FX_injective`.
2. **Retire raw `sturmVanishing`.** Remove the raw
   `sturmVanishing` field from `ModularCurveBridgeData`. The Interface exposes only
   the resulting algebraic/q-expansion tool (`diffQExp_injective`, alongside the
   existing `diffQExp_diffEquiv`); `riemannRoch` remains a sealed Layer-1 fact.
3. **Diamond and Atkin–Lehner primitives behind `B`.** Interface must stay
   strictly at **0 Hecke-named modules**, so it cannot name
   `CuspForm.diamondLinH` (that lives in `GammaHHecke.lean`). Bundle
   `diamondOp : (ZMod M)ˣ → (SH M H →ₗ[ℂ] SH M H)` as a field of
   `ModularCurveBridgeData`, instantiate `diamondOp := CuspForm.diamondLinH 2` in
   the Instance, and expose
   `diamondAut : (ZMod M)ˣ → (XH M H ≃ₐ[ℂ] XH M H)` with
   `diffEquiv_diamond :
   ∀ d f, diffEquiv (diamondOp d f) =
     pullbackAlong (diamondAut d) (diffEquiv f)`
   together with its q-expansion law.
   Also expose the `ℓ`-level Atkin–Lehner / β-embedding witness
   `HeckeLevelWitness M H ℓ` behind `B`; the Instance proves it once from
   `QExpandNorm` + `JHDescent`. Since `heckeAlphaHBar`/`heckeBetaHBar` live in
   `XH/HeckeOperator.lean` (Hecke-named), `HeckeLevelWitness M H ℓ` is
   parameterized over arbitrary
   `α β : XH M H →ₐ[ℂ] XHTop M H ℓ` (using `XHTop` from `XH/Curve.lean`,
   which has 0 Hecke-named modules); the Instance fills it at
   `(heckeAlphaHBar ℂ M H ℓ, heckeBetaHBar ℂ M H ℓ)`. Layer 3 consumes only the
   witness and `diamondOp`/`diamondAut` through `B` and never imports
   `QExpandNorm`, `JHDescent`, or `XH/HeckeOperator`.

### Layer 3 contract — pure algebra and q-expansions

Home: `FLTForHuman/Hecke/`. Import only the Interface and pure
algebra/q-expansion modules. Zero analysis, zero `CuspFormFirstKind`, zero
`QExpandNorm`, zero ad hoc base-change tricks.

1. **`Hecke/QExpCorrespondence.lean`.** Prove the `X_H` correspondence
   q-expansion formula
   `diffQExp (correspondence β α ω)` purely algebraically from
   `QExpCalculus.lean` (`rootSum`, `diffQExp_pullbackAlong`) and
   `B.heckeLevelWitness`.
2. **`Hecke/PeriodLatticeStability.lean`.** Match `B.diffEquiv (T_mod f)` with
   `T_alg (B.diffEquiv f)` using `B.diffEquiv_diffQExp`,
   `B.diffEquiv_diamond`, and `B.diffQExp_injective` (now backed by Layer 1's
   line-bundle Sturm theorem), and conclude `T_mod.dualMap w ∈ ΛH M H` via
   `B.latticeEq` and `CorrespondencePeriodLattice`.

---

## 0.1 Implementation progress (Stage 0, Stage 1, and M1 landed)

Decisions from the 2026-12-21 review, updated by the §0 wall decision:

* Option A structuring: clean general theorem under `AlgebraicCurve/AbelJacobi/`, new
  rebuilt layer under `FLTForHuman/Hecke/`, `B`-parameterized layer kept separate from
  the eventual instance wiring.
* The raw `sturmVanishing` re-export is retired from `B`; `diffQExp_injective` is the
  algebraic tool that crosses the interface, and its proof is re-routed through
  Layer 1 (`sturm_vanishing_place` → regular-differential vanishing) and the Layer 2
  cusp-order dictionary. The landed Instance proof via
  `CuspFormFirstKind.diffQExp_FX_injective` is temporary and must be replaced.
* The legacy `XH/QExpandNorm.lean` Atkin–Lehner witness is accepted, but it is
  confined to the Layer 2 Instance: it is packaged as `B.heckeLevelWitness`
  (proved once from `QExpandNorm` + `JHDescent`). Layer 3 imports neither file.
* Stage 3 will be validated first on `H = ⊤` (trivial character), then general-`H`
  diamond intertwining is added; the latter is exposed through
  `B.diamondAut`/`B.diffEquiv_diamond`.

Landed so far (all touched modules build green):

* `AlgebraicCurve/AbelJacobi/CorrespondencePeriodLattice.lean`
  — general basis-free `periodLattice_correspondence_stable` from
  `CorrespondenceVec` and `PeriodLatticeReal`; closure 225 port modules / 0 Hecke-named.
* `ModularCurve/XH/Curve.lean`
  — `XHTop` abbreviation plus `exists_transcendental_XHTop`, `isCurveOver_XHTop`,
  `hasPrincipalDivisors_XHTop`.
* `ModularCurve/QExpCalculus.lean`
  — `rootSum`/`sum_zpow_pow`/`rootSum_coeff` moved here from
  `ModularCurve/X1/HeckeCorrespondence.lean`; canonical `coeffMap_qEuler` added.
  The X1 file now uses the shared declarations.
* `ModularCurve/Period/QExpansionDiff.lean`
  — generic `diffQExp_map_baseChange` added; `CuspFormFirstKind`'s M/H-specific
  theorem is now a one-line wrapper around it. The `coeffMap_qEuler` copies in
  `QExpansionDifferentialLift` and `X1/DiamondCorrespondence` delegate to the
  canonical QExpCalculus theorem.
* `ModularCurve/ModularCurveBridgeInterface.lean` / `...Instance.lean`
  — `diffQExp_diffEquiv` and `diffQExp_injective` added and filled. **Temporary
  wiring:** the current `diffQExp_injective` proof is
  `CuspFormFirstKind.diffQExp_FX_injective` and the current `sturmVanishing` field is
  the raw `PlaceLineBundles.sturm_vanishing`; both are slated for replacement under
  §0 (Layer 1 → Layer 2). The Interface closure is 282 port modules / 0 Hecke-named
  modules.
* `Hecke/AlgHeckeCorrespondence.lean`
  — `heckeCorrespondenceFirstKind` and
  `heckeCorrespondenceFirstKind_periodLattice_stable`; closure 271 / 7 Hecke-named
  (legacy `XH/HeckeInputs` and its `ModularForms` dependencies).
* `Hecke/CuspFormHecke.lean`
  — `qCoeff_heckeTLinH`, the diamond-twisted q-expansion law of the legacy
  `CuspForm.heckeTLinH`; closure 20 / 12 Hecke-named (the legacy `GammaHHecke`
  chain).
* `Hecke/PeriodLatticeStability.lean`
  — Milestone M1: `transportedHeckeOperator` and
  `transportedHeckeOperator_dualMap_mem_lattice`, composing `B.latticeEq` with the
  algebraic correspondence stability theorem; closure 304 / 8 Hecke-named.
* `RiemannSurface/PlaceLineBundles.lean` — **Layer 1 landed.**
  `sturm_vanishing_place` (line 345) proves Sturm vanishing directly for divisors on
  `Place ℂ F` and `f ∈ L(D)` with zero modular-curve assumptions (the place-level
  counterpart of `sturm_vanishing`, using the same algebraic Riemann–Roch argument
  and the `MeroFieldBridge`/`chartsRead` order dictionary);
  `eq_zero_of_ordDifferential_gt_two_mul_genus_sub_two` (line 379) specializes via a
  nonzero canonical differential `η₀` and `canonicalDivisorOf η₀` to prove that a
  regular differential with `ordDifferential > 2g - 2` at a place is zero. The module
  builds green.

* `ModularCurve/ModularCurveBridgeInterface.lean` / `...Instance.lean` — **Layer 2
  landed.** Interface defines `cuspInftyXH`, `cuspJqXH`, `HeckeLevelWitness` (with
  `HeckeLevelWitness.coeff_identity`), carries
  `ordDifferential_cuspInfty_of_diffQExp_eq_zero`, `diamondOp`, `diamondAut`,
  `diamondAut_fixes_cuspJq`, `diffEquiv_diamond`, `heckeLevelWitness` and
  `heckeLevelWitness_diamond`, drops the raw `sturmVanishing` field and the old
  `diffQExp_injective` field, and derives both
  `ModularCurveBridgeData.diffQExp_injective` (regular differentials) and
  `diffQExp_diamondAut` (`f • Dj` form) from the sealed fields. Instance fills the
  cusp field, `diamondOp := CuspForm.diamondLinH 2` and its q-expansion law,
  `diamondAut := fun d => diamondAutXH M H d` (lift of the inverse diamond over `ℚ̄` to
  `ℂ` via `K1HBC.exists_extend`), and the level witness via the standard Hecke maps
  (`heckeLevelWitness_standard`); all analytic/legacy Atkin–Lehner imports stay
  inside the Instance. Interface has the same import list as before (no new imports),
  so its closure remains 0 Hecke-named modules (743 modules audited). The old
  `CuspFormFirstKind.diffQExp_FX_injective` fill is gone. Both modules typecheck
  directly with the project heartbeat cap (`lake env lean -DmaxHeartbeats=4000000
  FLTForHuman/ModularCurve/ModularCurveBridgeInterface.lean` and the Instance file)
  and `lake build FLTForHuman.ModularCurve.ModularCurveBridgeInstance` completed
  green (exit 0); no `sorry` remains in either file.

* `Hecke/QExpCorrespondence.lean` — **Layer 3 landed.** Proves the `X_H`
  correspondence `q`-expansion formula from `B.heckeLevelWitness.coeff_identity`
  and `B.heckeLevelWitness_diamond`:
  `diffQExp_correspondence_coeff` (arbitrary Kähler differential),
  `diffQExp_correspondenceFirstKind_coeff` (`FirstKind` form), and
  `diffQExp_correspondence_smul_D_coeff` (the `f • D j` corollary using
  `B.diffQExp_diamondAut`). Closure = Interface cone + itself (290 port modules);
  adds zero forbidden modules.
* `Hecke/PeriodLatticeStability.lean` — **Layer 3 matching and stability landed.**
  `diffEquiv_hecke_comm` matches `CuspForm.heckeTLinH 2 hℓ hℓM` with
  `heckeCorrespondenceFirstKind` by comparing `q`-expansions via
  `B.diffQExp_diffEquiv`, `qCoeff_heckeTLinH`, `B.diamondOp_qExpansion`, and
  `QExpCorrespondence`, then `B.diffQExp_injective`. `hecke_dualMap_mem_lattice`
  derives `T_mod.dualMap w ∈ ΛH M H` from `diffEquiv_hecke_comm`, `B.latticeEq`,
  and `heckeCorrespondenceFirstKind_periodLattice_stable`. The M1 transported
  operator is retained. Closure 324 port modules (including `AutTrace`). Both
  modules build green with `lake build` and contain no `sorry`; no new module is
  wired into `spec/check_port.py` yet.
* **Part A — diamond stability landed.** `Hecke/AlgHeckeCorrespondence.lean`
  adds `pullbackAlongFirstKind` and
  `pullbackAlongFirstKind_periodLattice_stable` for any automorphism of `XH M H`
  (using `periodLattice_correspondence_stable` with `φ = id` and
  `correspondence_id_algEquiv`). `Hecke/PeriodLatticeStability.lean` adds
  `diamondOp_dualMap_mem_lattice`, dualizing `B.diffEquiv_diamond` via
  `B.latticeEq` and the automorphism stability theorem.
* **Part B — `U_q` (`q ∣ M`) Layer 2 landed.** `ModularCurveBridgeInterface.lean`
  defines `HeckeLevelWitnessDvd` (`q` twisted embeddings `Fin q`, no Atkin--Lehner
  branch) with `key_identity` and derives
  `HeckeLevelWitnessDvd.coeff_identity` (`corr.coeff n = ω.coeff (n * q)`).
  `ModularCurveBridgeInstance.lean` fills `B.heckeLevelWitnessDvd` at the standard
  Hecke maps via `heckeLevelWitnessDvd_standard` and the private
  `BridgeDataDvd`/`bridgeDvd_*` induction (using `finrankAlong_heckeBetaHBar` at
  `q ∣ M`, where the degree is `q`).
* **Part B — `U_q` (`q ∣ M`) Layer 3 landed.** `Hecke/CuspFormHecke.lean` adds
  `qCoeff_heckeULinH`; `Hecke/QExpCorrespondence.lean` adds
  `diffQExp_correspondenceDvd_coeff` and its `FirstKind` form;
  `Hecke/PeriodLatticeStability.lean` adds `diffEquiv_heckeU_comm` and
  `heckeULinH_dualMap_mem_lattice`. Together with the diamond theorem this closes
  the full `periodLatticeOf_gammaH_heckeDiamondStable` triple without contour
  integrals.
* **Layer 4 — wiring and contour retirement landed.** `Hecke/InstanceWiring.lean`
  instantiates `B := modularCurveBridgeData M H` and proves the unconditional
  `ModularCurve.periodLatticeOf_gammaH_heckeDiamondStable` triple directly from
  `hecke_dualMap_mem_lattice`, `heckeULinH_dualMap_mem_lattice`, and
  `diamondOp_dualMap_mem_lattice`. `ModularUniformization.lean` and
  `spec/ModularCurveMC4Consumer.lean` now import `InstanceWiring`.
  `Period/HeckeStability.lean` no longer contains the upper-half-plane contour
  proof or `PeriodSum` stability engine: it keeps the coset rows
  (`heckeU_eq_sum`, `heckeTFamilyH`, `sum_slash_heckeTFamilyH`,
  `det_heckeTFamilyH`) and proves the three legacy `*_dualMap_period_mem` rows
  from the new algebraic stability theorems via `modularCurveBridgeData`.
  `Period/HeckeAbelJacobi.lean` still imports it for the coset rows.
  `spec/check_port.py` is green on `Hecke/InstanceWiring.lean` (1 ok),
  `Period/HeckeStability.lean` (6 ok / 1 own / 0 missing), and
  `Period/ModularUniformization.lean` (1 ok / 9 own / 0 missing); all touched
  modules build green with `lake build`, and `spec/ModularCurveMC4Consumer.lean`
  typechecks.
* **Layer 3 import-cone audit (2026-12-21, after Layer 4).** For the pure Layer 3
  modules (`AlgHeckeCorrespondence`, `CuspFormHecke`, `QExpCorrespondence`,
  `PeriodLatticeStability`; excluding the intentionally heavy Layer 4 wiring
  module `InstanceWiring`), direct imports contain none of `Analysis/`,
  `RiemannSurface/`, `QExpandNorm`, `CuspFormFirstKind`,
  `PeriodLatticeComparison`, `ModularCurveBridgeInstance`, `JHDescent`, or
  `Period.HeckeStability`. Their full cone (324 port modules) has `QExpandNorm`,
  `CuspFormFirstKind`, `PeriodLatticeComparison`, `ModularCurveBridgeInstance`,
  `JHDescent`, `HeckeStability` all **0**; the 23 `RiemannSurface/` and 5
  `Analysis/` modules are inherited through the sealed Interface Layer 1 cone and
  the pre-existing correspondence engine, as before. `Hecke/InstanceWiring.lean`
  is Layer 4 and deliberately imports `ModularCurveBridgeInstance` (and hence the
  heavy instance cone); it is not part of Layer 3.

* **Next target progress — rebuilt Hecke algebra commutativity landed.**
  `ModularCurve/Period/AlgHeckeCommute.lean` adds the algebraic diamond
  correspondence `diamondFirstKind`, proves all six commutation laws among the
  rebuilt `T_ℓ`, `U_q`, and diamond correspondences on `FirstKind (XH M H)`
  (transported through `B.diffEquiv`), and packages the generated
  `ℤ`-subalgebra `rebuiltHeckeAlgebra` with `IsMulCommutative` and `CommRing`.
  The module sits outside `FLTForHuman/Hecke/` because it currently consumes the
  legacy cusp-form commutation theorem; the pure Layer 3 import audit is
  unchanged.

* **Target 1 — algebraic Pic⁰ Hecke/diamond equivariance landed.**
  `ModularCurve/Period/Pic0Equivariance.lean` builds the curve Abel–Jacobi map
  modulo the algebraic period lattice, proves its correspondence compatibility
  from `abelJacobiDiv_correspondence_sub_vecMul_mem_pathPeriodLattice`
  (`curveAJ_correspondence_sub_mem`), assembles the algebraic Abel–Jacobi map
  from `B.diffEquiv` and `B.latticeEq` (`algebraicAbelJacobi`), and proves:
  - `algebraicAbelJacobi_heckeT_equivariant` (`IsAbelJacobiHeckeTEquivariant`),
  - `algebraicAbelJacobi_heckeU_equivariant` (`IsAbelJacobiHeckeUEquivariant`),
  - `algebraicAbelJacobi_diamond_equivariant` for the concrete bridge
    instance (`IsAbelJacobiDiamondEquivariant`, via the comparison with
    `abelJacobi` and `abelJacobi_diamond`),
  - the packaged `algebraicAbelJacobi_modularCurveBridgeData_equivariant`.
  `PeriodLatticeComparison.lean` now exposes the comparison map and proves
  `comparisonMap_abelJacobi`; `abelJacobi_diamond` in
  `Period/ModularUniformization.lean` is public. The module builds green.

* **Target 1 landed (2026-12-21).** `ModularCurve/Period/Pic0Equivariance.lean`
  proves the algebraic Pic⁰ equivariance package:
  - `curveAJ_correspondence_sub_mem` from
    `AlgebraicCurve.abelJacobiDiv_correspondence_sub_vecMul_mem_pathPeriodLattice`,
  - `algebraicAbelJacobi` from `B.diffEquiv` + `B.latticeEq`,
  - `algebraicAbelJacobi_heckeT_equivariant`,
  - `algebraicAbelJacobi_heckeU_equivariant`,
  - `algebraicAbelJacobi_diamond_equivariant` (via the comparison with the
    modular Abel–Jacobi map and the exposed `abelJacobi_diamond`), and the
    packaged `algebraicAbelJacobi_modularCurveBridgeData_equivariant`.
  `PeriodLatticeComparison.lean` now exposes `comparisonMap`/`curveAJ` and proves
  `comparisonMap_abelJacobi`; `abelJacobi_diamond` is public with an `own`
  declaration marker. The module builds green.

* **Target 2 — adjoint compatibility and the spectral Hecke layer landed.**
  `ModularCurveBridgeInterface.lean` now seals the diamond unitarity law
  (`hermitianPair_diamond_unitary`), the Hecke adjoint law
  (`hermitianPair_heckeT_adjoint`), and the good Hecke algebra's multiplication
  and commutation laws (`diamondOp_one`, `diamondOp_mul`, `diamondOp_comm`,
  `heckeT_comm_diamond`, `heckeT_comm_heckeT`).  The Hecke adjoint law uses the
  inverse-diamond orientation `⟨d_ℓ⟩⁻¹` forced by the primitive-form
  conjugation law `conj a_ℓ = ε(ℓ)⁻¹ a_ℓ`; with the opposite orientation the law
  is incompatible with the conjugation theorem for non-quadratic characters.
  `ModularCurve/BridgeHermitian.lean` builds a positive-definite Hermitian form
  from the primitive eigenbasis of `S₂(Γ_H(M))` (instead of proving analytic
  change-of-variables for `cellPair`), and `ModularCurveBridgeInstance.lean`
  installs it and proves every sealed field.  `FLTForHuman/Hecke/HeckeSpectral.lean`
  then builds the `InnerProductSpace` via `InnerProductSpace.ofCore`, proves
  unitarity/normality of the diamond and `T_ℓ` operators, proves simultaneous
  diagonalizability by a generic finite-dimensional commuting-normal-operator
  theorem (using the self-adjoint real/imaginary parts), and proves that the good
  Hecke algebra is reduced.  The module keeps the Layer 3 import boundary: it
  does not import `Period/AlgHeckeCommute` or the legacy cusp-form commutation
  theorem.

---

## 1. Precise first target

Fix `M : ℕ` with `[NeZero M]`, `H : Subgroup (ZMod M)ˣ`, and a prime `ℓ` with
`ℓ ∤ M`. Let `B : ModularCurveBridgeData M H` be the sealed bridge.

The two degeneracy maps are in `ModularCurve/XH/HeckeOperator.lean`:

* `heckeAlphaHBar ℂ M H ℓ : XH_bottom →ₐ[ℂ] XH_top`, the inclusion of the function
  field of `X_H(M)` into that of `X_H(M) ∩ X_0(Mℓ)`;
* `heckeBetaHBar ℂ M H ℓ : XH_bottom →ₐ[ℂ] XH_top`, the `q ↦ q^ℓ` map (falling back
  to `α` if `HeckeBetaHDefined` fails).

Here

* `XH_bottom = laurentBaseChange ℂ (xHFunctionField M H) = XH M H`;
* `XH_top = laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))`.

`ModularCurve.heckeInputsHAlong ℂ M H ℓ` (`ModularCurve/XH/HeckeInputs.lean`) supplies
`HeckeBetaHDefined`, integrality of both maps, `HasPrincipalDivisors` for the top
field, `FiniteAlong ℂ α`, the fundamental identity for `β`, and the norm formula for
`α`.

The algebraic differential operator is the regular restriction of

```lean
Differential.correspondence (heckeBetaHBar ℂ M H ℓ) (heckeAlphaHBar ℂ M H ℓ)
  : Ω[XH_bottom⁄ℂ] →ₗ[ℂ] Ω[XH_bottom⁄ℂ]
```

(definition: `traceAlong β ∘ pullbackAlong α`). Call its restriction to
`FirstKind (XH M H)` `T_alg`.

The q-expansion operator is taken to be

```lean
T_mod := CuspForm.heckeTLinH 2 hℓ hℓM  -- `ModularForms/Defs/GammaHHecke.lean:225`
```

(or a later rebuilt replacement; see §3, G1). The two target statements are:

```lean
theorem diffEquiv_hecke_comm (B : ModularCurveBridgeData M H) :
    ∀ f : SH M H, B.diffEquiv (T_mod f) = T_alg (B.diffEquiv f)

theorem hecke_dualMap_mem_lattice (B : ModularCurveBridgeData M H) :
    ∀ w ∈ ΛH M H, T_mod.dualMap w ∈ ΛH M H
```

Once `diffEquiv_hecke_comm` and `periodLattice_correspondence_stable` (Step 1) hold,
the second theorem is the five-line argument from the blueprint: write `w = B.diffEquiv.dualMap u`
using `B.latticeEq`, dualize the commutation to
`T_mod.dualMap ∘ B.diffEquiv.dualMap = B.diffEquiv.dualMap ∘ T_alg.dualMap`, and use
`T_alg.dualMap u ∈ periodLattice`.

**Scope for the first target:** the `ℓ ∤ M` (`T_ℓ`) row only. The `q ∣ M` (`U_q`) row
and the diamond operators are related and reuse the same general correspondence
theorem, but have separate q-expansions and degree counts; defer them until the
`T_ℓ` path is green.

---

## 2. What the blueprint steps actually require here

### 2.1 Algebraic correspondence and regularity (Step 1a)

`AlgebraicCurve/Differential/CorrespondenceRegular.lean:636` proves

```lean
Differential.correspondence_mem_regularDifferentials
```

from `[IsCurveOver ℂ F]`, `[IsCurveOver ℂ F']`, a transcendental finite-degree
generator for `F`, integrality of both `φ` and `ψ`, and `FiniteAlong ℂ ψ`.

For the XH correspondence:

* `φ = heckeBetaHBar ℂ M H ℓ`, `ψ = heckeAlphaHBar ℂ M H ℓ`;
* integrality and `FiniteAlong ℂ α` come from `heckeInputsHAlong ℂ M H ℓ`;
* `[IsCurveOver ℂ (XH M H)]` is `ModularCurve.isCurveOver_XH M H`;
* `[IsCurveOver ℂ XH_top]` is not currently a public instance/lemma. It follows from
  `ModularCurve.JOneES.exists_transcendental_finiteDimensional_laurentBaseChange`
  (used by the top-field `HasPrincipalDivisors` proof
  `HeckeInputs.hasPrincipalDivisors_top`), or from
  `ModularCurve.K1HBC.fact_hfg_xHTop` plus `K1HBC.isCurveOverC` in
  `ModularCurve/XH/JHDescent.lean`. A small public top-field curve helper is a gap
  (G5).

No `FiniteAlong ℂ β` is needed for this direction. (The old `HeckeInputsHAlong`
bundle only records finiteness of `α`, which is exactly the direction
`CorrespondenceVec` consumes.)

### 2.2 Period-lattice stability (Step 1b) is already available

The basis-free lattice is `AlgebraicCurve.periodLattice F` in
`AlgebraicCurve/AbelJacobi/Surface.lean:180`: the `ℤ`-span of `periodAlong γ` over
loops `γ` in `Place ℂ F`.

The engine already exists:

* `AlgebraicCurve/AbelJacobi/CorrespondenceVec.lean:216`,
  `abelJacobiDiv_correspondence_sub_vecMul_mem_pathPeriodLattice`: for a basis `b` of
  `FirstKind F` and the matrix `S` of `Differential.correspondence φ ψ` on that basis,
  it proves
  `∀ u ∈ pathPeriodLattice b, Matrix.vecMul u S ∈ pathPeriodLattice b`
  (together with the Abel–Jacobi compatibility). Its hypotheses are the curve/analytic
  ones on `F`, `HasPrincipalDivisors ℂ F'`, `φ ψ` integral, and `FiniteAlong ℂ ψ`.
* `AlgebraicCurve/AbelJacobi/PeriodLatticeReal.lean:46`,
  `map_coordinates_periodLattice`: the coordinate map of a basis
  `FirstKind F → (Fin n → ℂ)` maps `periodLattice F` onto `pathPeriodLattice b`.

Therefore a general basis-free theorem is a short transfer, not a new contour
argument:

```lean
theorem periodLattice_correspondence_stable
    ... (hfin : FiniteAlong ℂ ψ) :
    ∀ u ∈ periodLattice F,
      (regularCorrespondence φ ψ).dualMap u ∈ periodLattice F
```

Sketch: choose a basis `b` of `FirstKind F`; let `S` be the matrix of the restricted
`Differential.correspondence φ ψ`; for `u ∈ periodLattice F`, the coordinates of `u`
lie in `pathPeriodLattice b`; the coordinates of `T.dualMap u` are
`Matrix.vecMul (coordinates u) S`; apply `CorrespondenceVec`; map back using
injectivity of the coordinate equivalence.

For XH this instantiates with `φ = β`, `ψ = α`, using:

* `exists_transcendental_xH M H` for `F = XH M H`;
* `AlgebraicCurve.chartsRead (XH M H)` and the `Surface.lean` instances for `Place ℂ (XH M H)`;
* `HasPrincipalDivisors ℂ XH_top` extracted from `heckeInputsHAlong ℂ M H ℓ`;
* `FiniteAlong ℂ α` extracted from the same bundle.

The port-module closure of `CorrespondenceVec` is 224 modules with 0 Hecke-named
modules; `PeriodLatticeReal` is 164 / 0. Both are clean relative to the decoupling
goal. This is the cheapest substantial part of the target.

### 2.3 The q-expansion dictionary and `diffQExp` injectivity

The actual dictionary behind `B.diffEquiv` is
`ModularCurve.PeriodDictionary.periodNormalizedEquiv` (`Period/PeriodDictionary.lean:43`),
which is `(2πi)⁻¹` times `CuspFormFirstKind.cuspFormFirstKindEquiv`. The latter has

```lean
cuspFormFirstKindEquiv_diffQExp :
  diffQExp (cuspFormFirstKindEquiv f) =
    HahnSeries.ofPowerSeries ℤ ℂ (qExpansion 1 f)
```

(`Period/CuspFormFirstKind.lean:1472`).

The Interface currently exposes `diffEquiv` only as an abstract linear equivalence. It
does **not** expose this q-expansion law. Without it, Step 2 cannot start from
`B.diffEquiv`; this is a hard interface gap (G2).

For the conclusion "same q-expansion implies same differential", the port currently
uses `CuspFormFirstKind.diffQExp_FX_injective`
(`Period/CuspFormFirstKind.lean:215`):

```lean
Function.Injective (diffQExp (FX M H))
```

where `FX M H = laurentBaseChange ℂ (xHFunctionField M H) = XH M H`. The heavy
`CuspFormFirstKind` proof is **no longer the route**: under the §0 architecture the
injectivity statement is proved through Layer 1's line-bundle Sturm theorem and the
Layer 2 cusp-order dictionary, and only the resulting algebraic field
`B.diffQExp_injective` is exposed; see G3.

The base-change map `diffQExp_map_baseChange` (`Period/CuspFormFirstKind.lean:252`)
is also relevant for the ℚ̄ → ℂ transfer discussed in §2.4. Its proof is generic and
can be moved/extracted to the clean `ModularCurve/Period/QExpansionDiff.lean`
(12 port-module closure, 0 Hecke) or to a small sister module.

### 2.4 The missing XH q-exp correspondence theorem

Under the §0 architecture, the analytic/Atkin–Lehner machinery described in this
subsection is proved once in the Layer 2 Instance and packaged as
`B.heckeLevelWitness`; the correspondence q-exp formula itself is then derived purely
algebraically in Layer 3 (`Hecke/QExpCorrespondence.lean`) from `QExpCalculus` and
the witness. The following is the template for the Instance-side witness proof.

The needed formula is the XH analogue of the X1 theorem in
`ModularCurve/X1/HeckeCorrespondence.lean:626`:

```lean
(diffQExp FN (correspondence β α ω)).coeff n =
  (diffQExp FN ω).coeff (n * ℓ) +
    ℓ * (if (ℓ : ℤ) ∣ n then
      (diffQExp FN (diamondPullback ω)).coeff (n / ℓ) else 0)
```

with `FN = XH` over the relevant base field, and with the diamond twist described
below. The port has no XH version.

Available ingredients and templates:

* **X1 port template:** `ModularCurve/X1/HeckeCorrespondence.lean` (656 lines) has the
  complete shape: `rootSum`/`sum_zpow_pow`/`rootSum_coeff` coefficient algebra,
  embeddings of the β-extension, the trace q-expansion `qExpand_trace`, the induction
  invariant `MC`, `key_identity`, and `coeff_identity`.
* **Unported FLT ModLH template:** at pinned commit `aa2d8b3`, the proof
  `P2M/Sol/S_ModularCurve_coeff_diffQExp_heckeDiffModLH_of_not_dvd_of_charP.lean`
  (497 lines) and
  `P2M/Sol/S_ModularCurve_coeff_trace_along_heckeBetaModLH_of_not_dvd.lean`
  (413 lines), plus the `_of_dvd` variants, are already generic in the field `K`, the
  level `N`, the subgroup `H'`, and the Atkin–Lehner `W`. The `CharP` assumption is
  used in the final wrapper to obtain `W`; the generic engine (`QCDndvd`) only needs
  the `ALData` structure. These are good templates for the XH engine, although the
  corresponding `ModLH` definitions are not ported.
  Pinned sources:
  <https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/P2M/Sol/S_ModularCurve_coeff_diffQExp_heckeDiffModLH_of_not_dvd_of_charP.lean>,
  <https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/P2M/Sol/S_ModularCurve_coeff_trace_along_heckeBetaModLH_of_not_dvd.lean>.
* **Port XH norm engine:** `ModularCurve/XH/QExpandNorm.lean` (355 lines) already
  constructs, over `AlgebraicClosure ℚ`, the Atkin–Lehner automorphism `W` with
  `W(α x) = β x` and `W(β x) = α(σ x)`, the `ℓ + 1` embeddings, and the norm formula
  `qExpand_norm_heckeBetaHBar`. Its engine is private, but it contains exactly the
  embedding/bijectivity/Atkin–Lehner machinery the trace formula needs.
* **Base-change compatibility:** `ModularCurve/XH/JHDescent.lean:660` and `:666` prove
  `phi (heckeAlphaHBar …) = heckeAlphaHBar ℂ …` and the β analogue, and
  `JHDescent.exists_extend` extends an automorphism of the `ℚ̄`-field to the `ℂ`-field.
  `AlgebraicCurve/Differential/CorrespondenceRegularCFE.lean:143` proves that the
  Kähler base-change map commutes with arbitrary correspondences and that the image
  of the `ℚ̄` regular differentials spans the `ℂ` regular differentials.

A viable route is therefore:

1. Prove a β-trace q-exp formula over `ℚ̄` (or over a generic field `K`) by extending
   `QExpandNorm` / porting the generic `ModLH` engine. `QExpandNorm`'s α-embeddings
   composed with `W⁻¹` are the β-embeddings: if `emb_α` is `KK`-linear for the
   α-structure, then `emb_α ∘ W⁻¹` is `KK`-linear for the β-structure, and
   bijectivity follows from bijectivity of `emb_α` and `W`.
2. Use `CorrespondenceRegularCFE.map_correspondence_regularDifferentials_of_constantFieldExtension`
   plus `diffQExp_map_baseChange` to transfer the q-exp formula from `ℚ̄` to `ℂ`.
   The spanning clause of the constant-field-extension theorem means one does not need
   the cusp-form spanning family from `CuspFormFirstKind`: every regular differential
   over `ℂ` is a `ℂ`-linear combination of base-changed `ℚ̄` differentials.
3. Scale by `(2πi)⁻¹` to get the `periodNormalizedEquiv` dictionary.

This route avoids constructing a new Atkin–Lehner automorphism over `ℂ`; the
ℚ̄-side `W` is already in `QExpandNorm`. The alternative (prove everything directly over
`ℂ` using `JHDescent.exists_extend` and repeat the embedding proof at `ℂ`) is
possible but more work and has the same Atkin–Lehner dependency.

---

## 3. Gaps found through scoping

### G1. No rebuilt `T_mod`; the general q-exp law is diamond-twisted

`T_mod` is not a new object in the tree. The natural candidate is the existing

```lean
CuspForm.heckeTLinH 2 hℓ hℓM
  : CuspForm (CohCarrier.GammaH M H) 2 →ₗ[ℂ] CuspForm (CohCarrier.GammaH M H) 2
```

defined in `ModularForms/Defs/GammaHHecke.lean:225` as
`heckeU + slash by (gammaLift M d)^* diagℓ`. On a general `f` its q-expansion law is

```text
qCoeff (T_mod f) n =
  qCoeff f (n * ℓ) +
    ℓ * (if ℓ ∣ n then qCoeff (diamondLinH 2 d f) (n / ℓ) else 0),
```

with `d = unitOfPrimeNotDvd hℓ hℓM` (of course for `ℓ ∤ M`). The scalar formula
`a_n(T_ℓ f) = a_{nℓ}(f) + χ(ℓ) ℓ a_{n/ℓ}(f)` is the special case of a nebentypus
eigenform; `ModularForms/GammaHDictionary.lean:143`
(`coe_diamondLinH_and_coe_heckeTLinH_and_coe_heckeULinH_of_hasNebentypus`) states it
for a form with `HasNebentypus ε`. For arbitrary `f : SH M H` there is no single
`χ(ℓ)`.

Consequences:

* If the target is to replace the old `HeckeStability` theorem for the actual legacy
  operator, use the diamond-twisted law and match the algebraic diamond twist.
* If one wants the blueprint's scalar `χ(ℓ)` formula, the first target must either
  restrict to the trivial-character case `H = ⊤` / a fixed nebentypus component, or
  use the nebentypus decomposition
  (`CuspForm.exists_finset_dirichlet_sum_eq_and_independent_of_gammaH`).
* A third option is to define `T_mod` by transport through `B.diffEquiv` (see §4/§5).
  That makes stability immediate but does not by itself replace the legacy operator
  used downstream.

The q-exp formula for the legacy operator should be added as a small helper (the
`Γ₁` analogue is `ModularForms/HeckeTLinOneQCoeff.lean:122`, `qCoeff_heckeTLinOne`).

### G2. The Interface does not connect `diffEquiv` to q-expansions

`ModularCurveBridgeData` (`ModularCurve/ModularCurveBridgeInterface.lean:46-93`)
contains `diffEquiv`, `latticeEq`, `diffQExp_injective`, `riemannRoch`, `ajEquiv`,
and `hermitianPair` (the raw `sturmVanishing` field is being retired, see G3). The
q-expansion compatibility field was added as part of Stage 1:

```lean
diffQExp_diffEquiv :
  ∀ f : SH M H,
    diffQExp (XH M H) (diffEquiv f : Ω[XH M H⁄ℂ]) =
      periodNormalization • HahnSeries.ofPowerSeries ℤ ℂ (qExpansion 1 f)
```

with `periodNormalization = (2 * Real.pi * Complex.I)⁻¹`. The Interface imports
`ModularCurve/QExpCalculus` (8 port-module deps, 0 Hecke) for `diffQExp`.

Under the §0 layer contract the Interface also carries the Layer 2 additions:
`diamondAut`, `diffEquiv_diamond`, and `heckeLevelWitness : HeckeLevelWitness M H ℓ`
(for the relevant prime `ℓ`), together with `diffQExp_injective` whose proof is
re-routed through Layer 1 rather than `CuspFormFirstKind`.

### G3. `sturmVanishing` was a raw re-export; resolved by the Layer 1 → Layer 2 transport

`B.sturmVanishing` is currently instantiated with
`RiemannSurface.LineBundle.sturm_vanishing`
(`RiemannSurface/PlaceLineBundles.lean:385`):

```lean
theorem sturm_vanishing (D : AnalyticDivisor X) (P : X)
    (f : riemannRochSpace (mapDivisor D)) (hf : (f : MeroField X) ≠ 0)
    (hord : ((analyticDegree D - D P : ℤ) : WithTop ℤ) < orderAt P (f : MeroField X)) :
    False
```

on an abstract compact connected Riemann surface `X`. It mentions neither `XH`,
`Place ℂ (XH M H)`, `diffQExp`, nor differentials, so re-exporting it through `B`
gave the Hecke layer no usable content and violated the wall.

The adopted resolution is exactly the three-layer decomposition of §0:

1. **Layer 1 (prove the analytic transport first).**
   `PlaceLineBundles.sturm_vanishing_place` transports `sturm_vanishing` via
   `MeroFieldBridge` to `Place ℂ F` (for any function field `F` over `ℂ`, with zero
   modular-curve assumptions), using the existing dictionary pieces `chartsRead F`,
   `toPlace_homeomorph`, and `orderAt_eq_placeAt_ord`.
   `PlaceLineBundles.eq_zero_of_ordDifferential_gt_two_mul_genus_sub_two` then
   specializes via a canonical differential `η₀` and its `canonicalDivisorOf η₀`
   (degree `2g - 2`): a regular differential whose order at any place exceeds
   `2g - 2` is zero.
2. **Layer 2 (expose only the derived algebraic tool).**
   In `ModularCurveBridgeInstance.lean`, the cusp-order dictionary
   `ordDifferential_cuspInfty_eq` links `qInftyPlaceBar ℂ (XH M H)` (from
   `QAdicPlace.lean` / `CuspBookkeeping.lean`) to `diffQExp (XH M H)`:
   `diffQExp (XH M H) ω = 0 → (qInftyPlaceBar ℂ (XH M H)).ordDifferential ω > 2g - 2`.
   Layer 1 then gives `diffQExp_injective : Function.Injective (diffQExp (XH M H))`
   over `ℂ`. `CuspFormFirstKind.diffQExp_FX_injective` is no longer used for this
   field.
3. **Retire the raw field.** `sturmVanishing` is removed from
   `ModularCurveBridgeData`; `B.diffQExp_injective` is the algebraic/q-expansion
   tool that Layer 3 consumes. Layer 3 never sees `AnalyticDivisor`, `MeroField X`,
   or any analytic/divisor statement.

Remaining small gap: the Instance must package the `MeroField (Place ℂ F) ≃ F`
identification needed to apply `MeroFieldBridge` to `Place ℂ F`; the dictionary
pieces listed above are already present, so this is bookkeeping in the Instance /
bridge layer, not a new analytic theorem.

### G4. Missing XH trace/correspondence q-exp engine (the main cost)

Detailed in §2.4. Summary:

* X1 port (`X1/HeckeCorrespondence.lean`, 656 lines) is the closest complete shape;
* unported FLT `ModLH` engine (497 + 413 + `_of_dvd` variants) is generic in `K`, `N`,
  `H'`, `W`, and is a better template for XH than X1 because the X1 proof has
  X1-specific separators/Atkin–Lehner data;
* port `XH/QExpandNorm.lean` (355 lines) already has the `ℚ̄` Atkin–Lehner `W`,
  embeddings, and norm formula; the trace formula can reuse its private engine by
  adding a public theorem in that module or extracting a generic version;
* `XH/JHDescent.lean` has the `ℚ̄ → ℂ` base-change compatibility for `α/β` and an
  automorphism extension theorem, but the packaged theorems use local instances and
  are not yet a one-line lift for `diamondAutHBar`.

**Legacy dependency warning.** `XH/QExpandNorm.lean`'s closure has 192 port modules
and 13 Hecke-named modules (including `X1/AtkinLehnerExchange.lean`, `XH/HeckeInputs`,
`XH/HeckeOperator`, and several `ModularForms` Hecke files). It does not import
`PeriodLatticeComparison` or `ModularCurveBridgeInstance`, so it is not part of the
circular analytic stack. Under the §0 architecture this dependency is **confined to
the Layer 2 Instance**, where it fills `B.heckeLevelWitness` once; Layer 3 must not
inherit it. Rebuilding a clean Atkin–Lehner exchange is a separate ~2,100-line /
13-module target and is the option if the Instance-level dependency is also to be
removed later.

### G5. Small missing top-field curve instances/glue

The following are not currently packaged as public lemmas/instances:

* `IsFunctionField ℂ (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ)))`;
* `IsCurveOver ℂ` of the same top field (needed by
  `correspondence_mem_regularDifferentials`);
* `HasPrincipalDivisors ℂ` of the top field is already proved inside
  `HeckeInputs.hasPrincipalDivisors_top` but is not a standalone lemma;
* the identification `laurentBaseChange ℂ (qExpFunctionFieldC ℚ Γ) = qExpFunctionFieldC ℂ Γ`
  exists in `ModularCurve/Degree/LaurentGlue.lean:225`
  (`laurentBaseChange_qExpFunctionFieldC`, 15 port-module closure, 0 Hecke), but a
  consumer must import it explicitly.

These are low-risk 20–60 line helpers, but they must exist before the general
correspondence theorem can be instantiated at the top field.

### G6. Packaging `T_alg` on `FirstKind`

`Differential.correspondence` is a linear map on Kähler differentials. The final
statements need a linear endomorphism of `FirstKind (XH M H)` (the subtype
`regularDifferentials`). Use `LinearMap.codRestrict` with
`correspondence_mem_regularDifferentials`. Minor, ~10–20 lines.

### G7. Basis-free period-lattice transfer

No path-lifting or change-of-variables theorem is needed. Use
`CorrespondenceVec` plus `map_coordinates_periodLattice` as in §2.2. This is a
general theorem, not an XH-specific one; it should be homed in a clean
`AlgebraicCurve/AbelJacobi` module so future correspondences (U_q, diamond) reuse it.

### G8. Diamond action over `ℂ` and dictionary intertwining

If the first target keeps general `H` and matches the legacy `heckeTLinH`, the second
term needs the algebraic diamond twist. Current state:

* `diamondAutHBar` / `diamondHBar` are defined over `AlgebraicClosure ℚ`
  (`XH/Operators.lean:89`, `:116`, built from `IsDiamondAutHBar`), not over `ℂ`;
* `ModularForms/GammaHDictionary.lean` gives the scalar diamond law only on a
  nebentypus component;
* there is no ported theorem identifying `CuspForm.diamondLinH 2 d` with the algebraic
  diamond on `FirstKind (XH M H)` through `diffEquiv`;
* the algebraic diamond is a chosen automorphism; `XH/Inputs.lean` constructs a
  `ℚ`-model and its base change, but a packaged lift to `ℂ` and an equality with the
  chosen `diamondAutHBar` (or a choice-independent statement) are not exposed.

Adopted resolution: expose the general-`H` diamond through Layer 2 as
`diamondOp : (ZMod M)ˣ → (SH M H →ₗ[ℂ] SH M H)`, instantiated as
`CuspForm.diamondLinH 2` in the Instance (not named in the Interface, to preserve
the 0-Hecke invariant), plus
`diamondAut : (ZMod M)ˣ → (XH M H ≃ₐ[ℂ] XH M H)` and
`diffEquiv_diamond : ∀ d f, diffEquiv (diamondOp d f) =
  pullbackAlong (diamondAut d) (diffEquiv f)` together with the q-expansion law of
`diamondOp`. The Instance proves this once, using the base-change machinery over `ℂ`
(`diamondAutHBar`, `XH/Inputs.lean`, `JHDescent.exists_extend`); Layer 3 then matches
the legacy `heckeTLinH` diamond term using only `B.diffEquiv_diamond` and
`B.diamondOp`. Staging: validate the engine first on `H = ⊤`
(trivial character), then turn on the general-`H` diamond fields.

The transported `T_mod := B.diffEquiv.symm ∘ T_alg ∘ B.diffEquiv` remains an early
internal check (M1), not the final replacement for the legacy operator.

### G9. Checker/wiring and import policy

* New modules are not automatically covered by `spec/check_port.py`; if the target
  ports pinned FLT theorem statements, add `spec-pin:` lines and register the modules
  in `SOURCES`/`PORT_FILES`, or accept tier-3 build-only coverage as the decoupling
  note did for moved declarations.
* The Layer 3 import boundary is now the §0 wall: **Layer 3 imports only the
  Interface plus pure algebra/q-expansion modules; it never imports
  `PeriodLatticeComparison`, `ModularCurveBridgeInstance`, `CuspFormFirstKind`,
  `QExpandNorm`, `JHDescent`, `RiemannSurface/`, or the old `Period.HeckeStability`
  contour proof.** All legacy dependencies (`XH/HeckeInputs`, `XH/HeckeOperator`,
  `XH/QExpandNorm`, `XH/JHDescent`, etc.) are confined to the Layer 2 Instance.
  Record the exact Instance import cone in the duplication/import log.
* Rewiring the old `HeckeStability` theorem (which is unconditional, no `B` parameter)
  will require a thin wiring module that imports `ModularCurveBridgeInstance` (or a
  new instance consumer) and instantiates `B`. Keep that wiring separate from the
  `B`-parameterized new layer so the new layer's build stays fast.

---

## 4. Structuring and homing options

### Option A (recommended): new `FLTForHuman/Hecke/` package

Create a new subject directory for the rebuilt layer, with the general curve theorem
kept separate:

* `FLTForHuman/AlgebraicCurve/AbelJacobi/CorrespondencePeriodLattice.lean`
  — general `periodLattice_correspondence_stable` from `CorrespondenceVec` plus
  `PeriodLatticeReal` (Hecke-free, reusable, no modular-curve imports).
* `FLTForHuman/Hecke/AlgHeckeCorrespondence.lean`
  — XH α/β specialization, top-field instances, `T_alg` on `FirstKind`, and the XH
  instance of period-lattice stability.
* `FLTForHuman/Hecke/QExpCorrespondence.lean`
  — XH trace/correspondence q-exp formula, proved purely algebraically from
  `QExpCalculus.lean` and `B.heckeLevelWitness` (Layer 3; imports neither
  `QExpandNorm` nor analysis/base-change modules).
* `FLTForHuman/Hecke/CuspFormHecke.lean`
  — the `T_mod` adapter (legacy `heckeTLinH` or transported operator), its q-exp
  law, and the diamond dictionary/intertwining helper.
* `FLTForHuman/Hecke/PeriodLatticeStability.lean`
  — `diffEquiv_hecke_comm` and `hecke_dualMap_mem_lattice` parameterized by `B`.
* `FLTForHuman/Hecke/InstanceWiring.lean` (or an extension of
  `ModularCurve/ModularCurveBridgeInstance.lean`)
  — instantiates `B = modularCurveBridgeData` and exposes the unconditional legacy
  theorem names.

Pros: explicit rebuilt-layer boundary; easy import audit; can keep the `B`-parameterized
layer small and fast; natural place for future U_q/diamond rows. Cons: new namespace
and directory; some XH helper lemmas must be promoted or re-exported from
`ModularCurve`; the legacy Atkin–Lehner dependency is confined to the Layer 2
Instance through `B.heckeLevelWitness`, never to Layer 3.

### Option B: home under `ModularCurve/XH/` and `ModularCurve/Period/`

* `ModularCurve/XH/HeckeCorrespondence.lean` — XH q-exp engine (natural beside
  `HeckeOperator`, `HeckeInputs`, `QExpandNorm`).
* `ModularCurve/Period/HeckeStabilityRebuild.lean` — final stability theorem.

Pros: follows existing `XH` file naming; reuses `ModularCurve` namespace and α/β
definitions without promotion; minimal path churn. Cons: mixes the rebuilt proof with
the legacy Hecke-named directory; makes it harder to state and enforce an import
boundary; the `Period` directory is exactly where the old contour theorem lives, so
accidental imports are more likely.

### Option C: extend `ModularCurveBridgeData` with correspondence/q-exp data

Add fields for the q-exp dictionary, `diffQExp` injectivity, and possibly the XH
correspondence q-exp formula, then make the new layer a thin statement over the
Interface.

Pros: minimal imports and build cost; exercises the Interface directly. Cons: the
correspondence q-exp formula is the theorem we are trying to prove, not a sealed
analytic fact; putting it in the Interface would let the Instance prove it by the old
route and defeat the rebuild. Only sealed **dictionary / analytic facts and
algebraic primitives** belong in the Interface: `diffQExp_diffEquiv`,
`diffQExp_injective` (backed by Layer 1), `diamondAut`, `diffEquiv_diamond`,
`heckeLevelWitness`, and the already-sealed `latticeEq`/`riemannRoch`/`ajEquiv`/
`hermitianPair`. The matching theorem and the correspondence q-exp formula must live
in Layer 3.

### Recommendation

Take Option A with the general theorem under `AlgebraicCurve/AbelJacobi/`, and enforce
the three-layer wall of §0:

* Layer 1 proves the line-bundle transport and regular-differential Sturm theorem
  first, with zero modular-curve hypotheses;
* Layer 2 carries only the sealed bridge fields (including `diamondAut`,
  `diffEquiv_diamond`, and `heckeLevelWitness`, with `QExpandNorm`/`JHDescent`
  confined to the Instance) and retires raw `sturmVanishing`;
* Layer 3 keeps the q-exp correspondence engine and the matching theorem on the pure
  algebra side, with no analysis, `CuspFormFirstKind`, `QExpandNorm`, or ad hoc
  base-change imports.

A fully clean Atkin–Lehner extraction remains a later topic if the legacy Instance
dependency is to be removed as well.

Useful small moves rather than copies:

* move `rootSum` and its coefficient lemmas out of `X1/HeckeCorrespondence.lean` into
  `ModularCurve/QExpCalculus.lean` (the generic twist algebra already lives there),
  and have X1 import it;
* move `diffQExp_map_baseChange` from `CuspFormFirstKind.lean` into
  `ModularCurve/Period/QExpansionDiff.lean` (or a new clean base-change module), and
  have `CuspFormFirstKind` import it;
* add the top-field curve/principal-divisor helper lemmas beside the existing
  `XH/Curve.lean` or `XH/HeckeInputs.lean` definitions.

Log any temporary duplication in the parent note's duplication log.

---

## 5. Staged plan and milestone split

The already-landed Stage 0 / Stage 1 / M1 work remains the foundation, but the
interface boundary is now governed by the three layers of §0. The revised execution
order is Layer 1 → Layer 2 → Layer 3 → rewire.

### Layer 1 — Riemann surfaces + line bundles (landed; zero modular curves)

Home: `RiemannSurface/PlaceLineBundles.lean` and
`RiemannSurface/MeroFieldBridge.lean`.

1. Package the `MeroField (Place ℂ F) ≃ F` / analytic-surface identification needed
   to apply `MeroFieldBridge` at `Place ℂ F`; reuse `chartsRead F`,
   `toPlace_homeomorph`, and `orderAt_eq_placeAt_ord`.
2. Prove `PlaceLineBundles.sturm_vanishing_place`:
   for `f ∈ L(D)` on `Place ℂ F`, `v.ord f > deg D - D(v) → f = 0`.
3. Prove `PlaceLineBundles.eq_zero_of_ordDifferential_gt_two_mul_genus_sub_two`:
   choose nonzero `η₀` and `canonicalDivisorOf η₀` of degree `2g - 2`; write a
   regular differential as `ω = f • η₀` with `f ∈ L(canonicalDivisorOf η₀)`; apply
   `sturm_vanishing_place` to `D = canonicalDivisorOf η₀` to get
   `v.ordDifferential ω > 2g - 2 → ω = 0`.

Expected size: ~150–300 lines; low risk, no new analytic content beyond packaging
the existing dictionary.

### Layer 2 — modular-curve bridge data (all analysis/modular imports meet here)

Home: `ModularCurveBridgeInterface.lean` and `ModularCurveBridgeInstance.lean`.

1. **(landed)** Define `cuspInftyXH` in the Interface and fill
   `ordDifferential_cuspInfty_of_diffQExp_eq_zero` in the Instance (for nonzero `ξ`:
   `diffQExp ξ = 0 → 2g - 2 < cuspInftyXH.ordDifferential ξ`).
2. **(landed)** Derive `ModularCurveBridgeData.diffQExp_injective` (regular
   differentials) from the cusp-order field and Layer 1's
   `eq_zero_of_ordDifferential_gt_two_mul_genus_sub_two`; it is a theorem, not an
   Instance field. The temporary `CuspFormFirstKind.diffQExp_FX_injective` proof is
   removed.
3. **(landed)** Remove the raw `sturmVanishing` field from
   `ModularCurveBridgeData`; keep `riemannRoch` as a sealed line-bundle fact.
4. **(diamondOp and diamond dictionary landed)** `B` carries
   `diamondOp : (ZMod M)ˣ → (SH M H →ₗ[ℂ] SH M H)` with its q-expansion law,
   `diamondAut : (ZMod M)ˣ → (XH M H ≃ₐ[ℂ] XH M H)`,
   `diamondAut_fixes_cuspJq`, and
   `diffEquiv_diamond : ∀ d f, diffEquiv (diamondOp d f) =
     pullbackAlong (diamondAut d) (diffEquiv f)`. The Interface derives the
   `diffQExp_diamondAut` form on `f • Dj` directly from `diffQExp_smul_D`. The
   Instance instantiates `diamondOp := CuspForm.diamondLinH 2`; `diamondAut d` is the
   lift of `diamondAutHBar M H d⁻¹` (equivalently the inverse of the lift of
   `diamondAutHBar M H d`), which matches the lower-right convention of
   `CuspForm.diamondLinH 2 d`; Interface still names no `GammaHHecke` declaration.
5. **(HeckeLevelWitness landed)** `B` carries `HeckeLevelWitness` (structure in the
   Interface, algebraic/field-theoretic data only), parameterized over arbitrary
   `α β : XH M H →ₐ[ℂ] XHTop M H (M * ℓ)` (the top field is at level `M * ℓ`, where
   the Hecke degeneracy maps land). The witness packages a primitive `ℓ`-th root `ζ`,
   the Atkin–Lehner automorphism `W`, the induced bottom-field `diamond`, the two
   q-expansion laws for `α, β`, `W_beta`/`W_alpha`, integrality/finiteness/
   separability of `β`, the `ℓ + 1` embeddings `emb : Option (Fin ℓ) → ...` with
   their closed forms and `β`-linearity, the field-trace q-expansion identity
   `trace_qExp`, and the differential-level `key_identity`; the Interface derives
   `HeckeLevelWitness.coeff_identity` by coefficient extraction. The Instance fills
   `B.heckeLevelWitness` at the standard Hecke maps for any `α, β` with the standard
   `q`-expansions, using `XH/Inputs.lean`, `XH/QExpandNorm.lean`,
   `XH/JHDescent.lean`, and `HeckeDiamondCommute.lean`; `heckeLevelWitness_diamond`
   records agreement of the witness diamond with `B.diamondAut` at the prime unit.
6. Keep the legacy `heckeTLinH` q-exp helper (already landed in `Hecke/CuspFormHecke.lean`
   as `qCoeff_heckeTLinH`), and ensure its q-exp statement is available through `B`
   without forcing Layer 3 to import the legacy `GammaHHecke` chain.

Expected size: ~200–450 lines; medium risk dominated by the diamond dictionary and
packaging the cusp-order bridge. The legacy Atkin–Lehner/`QExpandNorm` dependency is
confined to the Instance.

### Layer 3 — pure algebra + q-expansions (the rebuilt Hecke layer)

Home: `FLTForHuman/Hecke/`; imports only the Interface plus pure
algebra/q-expansion modules. No analysis, no `CuspFormFirstKind`, no `QExpandNorm`,
no ad hoc base-change tricks.

1. **`Hecke/QExpCorrespondence.lean`.** Prove the `X_H` correspondence q-expansion
   formula
   `diffQExp (correspondence β α ω) = …` purely algebraically from
   `QExpCalculus.lean` (`rootSum`, `diffQExp_pullbackAlong`) and
   `B.heckeLevelWitness`; the diamond term is stated using `B.diamondAut` /
   `B.diffEquiv_diamond`.
2. **`Hecke/PeriodLatticeStability.lean`.** Prove
   `diffEquiv (T_mod f) = T_alg (diffEquiv f)` from
   `B.diffEquiv_diffQExp`, `B.diffEquiv_diamond`, `B.diffQExp_injective`, and
   `B.latticeEq`. Then conclude
   `T_mod.dualMap w ∈ ΛH M H` via `CorrespondencePeriodLattice` and `B.latticeEq`.
3. Keep the already-landed M1 (`transportedHeckeOperator`) as a check on
   `B.latticeEq`; it is not the final replacement for the legacy `T_mod` until
   step 2 lands.
4. Validate first on `H = ⊤` (trivial character), then general `H` using the diamond
   fields; no matching work should need to leave Layer 3.

Expected size: ~250–550 lines; medium risk dominated by diamond matching and the
trace algebra, not by analysis.

### Layer 4 — rewire and retire

1. Instantiate the new theorem at `B = modularCurveBridgeData` in a thin wiring
   module and replace `periodLatticeOf_stable_heckeTLinH` /
   `heckeTLinH_dualMap_period_mem` (or the whole
   `periodLatticeOf_gammaH_heckeDiamondStable` triple after porting the U_q/diamond
   rows).
2. Remove the temporary `CuspFormFirstKind`/raw-`sturmVanishing` wiring and the old
   `PeriodSum` contour engine once all consumers are rewired; update
   `TOPIC-period-comparison-decoupling.md`, the duplication log, and the checker
   coverage note.
3. Audit the Layer 3 import cone: it must contain no `RiemannSurface/`,
   `CuspFormFirstKind`, `QExpandNorm`, or analysis modules.
4. Run module builds and the statement checker on touched modules; no whole-tree build
   without permission.

Expected size: ~100–250 lines; medium risk from downstream imports.

---

## 6. Effort estimate

These are scoping estimates, not measured build times. "Lines" means new or adapted
Lean lines, including private helpers.

| work item | lines | risk | notes |
|---|---:|---|---|
| Layer 1: `sturm_vanishing_place` + regular-differential corollary | 150–300 | low | `PlaceLineBundles` + `MeroFieldBridge`; zero modular curves |
| Layer 2: cusp-order bridge, retire raw `sturmVanishing`, re-prove `diffQExp_injective` | 80–180 | medium | `ordDifferential_cuspInfty_eq` in Instance |
| Layer 2: `diamondAut`/`diffEquiv_diamond` + `HeckeLevelWitness` | 200–450 | medium | proved once from `QExpandNorm` + `JHDescent` |
| Layer 3: `QExpCorrespondence` pure algebra | 250–550 | medium | `QExpCalculus` + `B.heckeLevelWitness` |
| Layer 3: matching and stability | 100–250 | medium | `B.diffQExp_injective` + `B.latticeEq` |
| general `periodLattice_correspondence_stable` + top-field helpers | 200–350 | low | landed / reused from `CorrespondenceVec`, `PeriodLatticeReal` |
| final assembly + rewire + checker/notes | 100–250 | medium | touches wired `ModularCurve` modules |
| **total (general `H`)** | **~1,000–1,850** | **medium-high** | **4–7 focused sessions** |

If the first target is restricted to `H = ⊤` (trivial character) or a fixed nebentypus
component, remove most of the diamond row and lower the estimate to roughly
**850–1,500 lines**. If one only wants the transported operator M1 (no q-exp matching),
the target drops to roughly **300–500 lines / 1–2 sessions**, but it does not
eliminate the old contour theorem.

The estimate is dominated by the XH q-exp trace engine; the algebraic correspondence
and lattice-stability half is small and low-risk because the general theorem already
exists in the tree.

---

## 7. Decisions on the open questions

1. **What is `T_mod`?** Target the legacy `CuspForm.heckeTLinH 2 hℓ hℓM` (needed to
   replace the old theorem), with the transported operator (M1) retained only as an
   early check on `B.latticeEq`.
2. **General `H` or trivial character first?** Validate Layer 3 first on `H = ⊤`
   (trivial character), then turn on the general-`H` diamond fields
   `B.diamondAut`/`B.diffEquiv_diamond`.
3. **Sturm vs injectivity.** Resolved by the three layers: prove the analytic
   transport in Layer 1 (`sturm_vanishing_place` and the regular-differential
   corollary), prove the cusp-order dictionary in Layer 2, and expose only
   `B.diffQExp_injective` to Layer 3. `B.sturmVanishing` is retired.
4. **Legacy Atkin–Lehner dependency.** Accept `XH/QExpandNorm` and `XH/JHDescent`
   only inside the Layer 2 Instance, where they fill `B.heckeLevelWitness` once.
   Layer 3 imports neither, and no Layer 3 module may see the legacy dependency cone.
   A fully clean Atkin–Lehner rebuild remains a separate later project.
5. **Interface changes.** `B` carries `diffQExp_diffEquiv`, `diffQExp_injective`,
   `diamondAut`, `diffEquiv_diamond`, `heckeLevelWitness`, `latticeEq`,
   `riemannRoch`, `ajEquiv`, and `hermitianPair`; raw `sturmVanishing` is removed.
   The matching theorem and the correspondence q-exp formula stay in Layer 3, not in
   the Interface.
6. **Checker/wiring.** Decide whether the new theorem module is wired into
   `spec/check_port.py` or kept as tier-3 build-only coverage; any Layer 3 module must
   also pass the import-cone audit above.

---

## 8. References

Local port files (all under `lean/FLTForHuman/`):

* `RiemannSurface/PlaceLineBundles.lean` — `sturm_vanishing` (original analytic
  statement); Layer 1 landed with `sturm_vanishing_place` (345) and
  `eq_zero_of_ordDifferential_gt_two_mul_genus_sub_two` (379).
* `RiemannSurface/MeroFieldBridge.lean` — `toPlace_homeomorph` (1255),
  `orderAtInt_eq_placeAt_ord` (1276), `orderAt_eq_placeAt_ord` (1281), and the
  chart/order dictionary used for the Layer 1 transport.
* `ModularCurve/ModularCurveBridgeInterface.lean` — `ModularCurveBridgeData` structure
  and fields (`diffEquiv` line 48, `latticeEq` lines 73–76); raw `sturmVanishing`
  field (78–83) to be retired; Layer 2 fields `diamondAut`, `diffEquiv_diamond`,
  `heckeLevelWitness`, and the re-proved `diffQExp_injective` to be added.
* `ModularCurve/ModularCurveBridgeInstance.lean` — the heavy instance;
  `diffEquiv = periodNormalizedEquiv` at line 55; current temporary
  `diffQExp_injective` proof via `CuspFormFirstKind.diffQExp_FX_injective` (to be
  replaced via Layer 1) and `sturmVanishing := sturm_vanishing` (to be removed).
* `ModularCurve/Analytic/CuspBookkeeping.lean` — `ord_qInftyPlaceBar` (80), the
  cusp-order input for Layer 2's `ordDifferential_cuspInfty_eq`.
* `ModularCurve/XH/HeckeOperator.lean` — `heckeAlphaHBar` (52), `heckeBetaHBar` (109),
  `HeckeInputsHAlong` (190).
* `ModularCurve/XH/HeckeInputs.lean` — `heckeInputsHAlong` (405/427) and
  `hasPrincipalDivisors_top` (383).
* `ModularCurve/XH/HeckeDegree.lean` — `finrankAlong_heckeAlphaHBar` (505),
  `finrankAlong_heckeBetaHBar` (819).
* `ModularCurve/XH/QExpandNorm.lean` — `qExpand_norm_heckeBetaHBar` (330) and its
  private Atkin–Lehner/embedding engine.
* `ModularCurve/XH/JHDescent.lean` — `phi_heckeAlphaHBar` (660),
  `phi_heckeBetaHBar` (666), `exists_algEquiv_extend_of_constantFieldExtension` (502).
* `ModularCurve/XH/Inputs.lean` — `heckeDiamondInputsHAll` (181).
* `ModularCurve/X1/AtkinLehnerExchange.lean` — `exists_algEquiv_atkinLehner_heckeAlphaHBar_heckeBetaHBar`
  (2028, over `AlgebraicClosure ℚ` only).
* `ModularCurve/X1/HeckeCorrespondence.lean` — full X1 correspondence q-exp template
  (656 lines; headline at 626).
* `AlgebraicCurve/Differential/CorrespondenceRegular.lean` —
  `correspondence_mem_regularDifferentials` (636), `pullbackAlong_mem` (516),
  `traceAlong_mem` (543).
* `AlgebraicCurve/Differential/CorrespondenceRegularCFE.lean` —
  `map_correspondence_regularDifferentials_of_constantFieldExtension` (143).
* `AlgebraicCurve/AbelJacobi/CorrespondenceVec.lean` —
  `abelJacobiDiv_correspondence_sub_vecMul_mem_pathPeriodLattice` (216).
* `AlgebraicCurve/AbelJacobi/PeriodLatticeReal.lean` — `map_coordinates_periodLattice`
  (46), `periodLattice_realSpan` (67).
* `AlgebraicCurve/AbelJacobi/Surface.lean` — `periodLattice` (180),
  `ordDifferential_nonneg_of_mem_regularDifferentials` (160).
* `ModularCurve/Period/CuspFormFirstKind.lean` — `diffQExp_FX_injective` (215),
  `diffQExp_map_baseChange` (252), `exists_spanning_qCoeff_intCast` (481),
  `exists_eta_qExpansion` (577), `cuspFormFirstKindEquiv` (1461),
  `cuspFormFirstKindEquiv_diffQExp` (1472).
* `ModularCurve/Period/PeriodDictionary.lean` — `periodNormalizedEquiv` (43).
* `ModularCurve/QExpCalculus.lean` — `diffQExp`, `diffQExp_pullbackAlong`,
  `diffQExp_smul`, `qEuler_qExpand`, twist calculus.
* `ModularCurve/Period/QExpansionDiff.lean` — natural clean home for
  `diffQExp_map_baseChange` (12 port-module closure, 0 Hecke).
* `ModularCurve/Defs/QAdicPlace.lean` and `ModularCurve/Analytic/CuspBookkeeping.lean` —
  `qInftyPlaceBar` and `ord_qInftyPlaceBar`.
* `ModularCurve/Degree/LaurentGlue.lean` — `laurentBaseChange_qExpFunctionFieldC` (225).
* `ModularForms/Defs/GammaHHecke.lean` — `heckeTLinH` (225),
  `coe_heckeTLinH_apply` (233).
* `ModularForms/HeckeQCoeff.lean` — `qCoeff_heckeU`, `qCoeff_heckeT`, and coefficient
  formulas.
* `ModularForms/GammaHDictionary.lean` — nebentypus formula for
  `diamondLinH`/`heckeTLinH` (143).
* `ModularForms/HeckeTLinOneQCoeff.lean` — `qCoeff_heckeTLinOne` (122), the `Γ₁`
  analogue of the q-exp coefficient helper.
* `ModularCurve/Period/HeckeStability.lean` — old contour-based theorem and engine
  (`heckeTLinH_dualMap_period_mem` 135, `periodLatticeOf_gammaH_heckeDiamondStable`
  224).
* `ModularCurve/PeriodSum.lean` — old Hecke-free period-sum engine (H-based).

Unported FLT templates (pinned `aa2d8b3`):

* `P2M/Sol/S_ModularCurve_coeff_diffQExp_heckeDiffModLH_of_not_dvd_of_charP.lean`
  (497 lines) —
  <https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/P2M/Sol/S_ModularCurve_coeff_diffQExp_heckeDiffModLH_of_not_dvd_of_charP.lean>
* `P2M/Sol/S_ModularCurve_coeff_trace_along_heckeBetaModLH_of_not_dvd.lean`
  (413 lines) —
  <https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/P2M/Sol/S_ModularCurve_coeff_trace_along_heckeBetaModLH_of_not_dvd.lean>
* `P2M/Sol/S_ModularCurve_coeff_diffQExp_heckeDiffModLH_of_dvd.lean` (394 lines) and
  `..._trace_along_heckeBetaModLH_of_dvd.lean` (329 lines) — the `ℓ ∣ M` variants.
* `Theorems/Thm_ModularCurve_coeff_diffQExp_heckeDiffModLH_of_not_dvd_of_charP.lean`
  and its `trace` sibling — wrapper statements.


---

## 9. Follow-up (2026-12-21): transitive leak cut and weight-two switch survey

**Weight-two switch findings:** findings on `WeightTwoCohomology`'s dependency surface and `WeightTwoMultiplicityOne`'s S-excluded step are recorded in [TOPIC-rebuild-3-weight-two-switch.md](TOPIC-rebuild-3-weight-two-switch.md).

### 9.1 Transitive leak cut landed

Two independent paths kept `PrimitiveFormBasis` / `ModularForms.Analytic.Petersson*`
in the `ModularCurveBridgeInstance` cone:

1. `CuspFormDifferentialGammaH` imported `PrimitiveFormBasis` directly (and used
   `X1.RegularDifferentialsCuspForm`, whose cone reached `Petersson*` through
   `GenusBound → AtkinLehnerLowering → NebentypusSeparation → CongruenceSubgroupLattice →
   NormSqPow → PeterssonCoset → Petersson`).
2. `NumberTheory.ModularForms.CongruenceSubgroupLattice` imported
   `ModularForms.Analytic.NormSqPow` only for the inclusion
   `CuspForm.LiNormSq.Gamma_le_Gamma1`. That inclusion is already homed as
   `CongruenceSubgroup.Gamma_le_Gamma1` in
   `NumberTheory.ModularForms.CongruenceSubgroupOrder`; the hub now imports that
   module (and `Mathlib.RingTheory.Int.Basic` directly for `Int.Prime.dvd_mul'`) and
   uses `CongruenceSubgroup.Gamma_le_Gamma1`. This removes the whole `NormSqPow` /
   `Petersson*` branch from every module importing the congruence-subgroup lattice.

The cut in `ModularCurve/Period/CuspFormDifferentialGammaH.lean` replaces the
eigenbasis/tensor-equivalence argument in `exists_reg_F1`: it now invokes
`ModularCurve.exists_coeffMap_diffQExp_x1FunctionFieldBar_eq_qExpansion`
(`ModularCurve/QExpansionDifferentialLift.lean`) to get the `ℚ̄`-differential with the
required `q`-expansion, and
`ModularCurve.mem_regularDifferentials_x1FunctionFieldBar_of_coeffMap_diffQExp_eq_qExpansion`
(`ModularCurve/X1/GenusBound.lean`) for regularity, then transports the existence
along `x1FunctionFieldBar_eq` by `Eq.rec`. The module no longer imports
`ModularForms.PrimitiveFormBasis` or `X1.RegularDifferentialsCuspForm` (its local cone
drops from 383 to 326 modules). The formerly transitive use of
`GammaHFormBasis.one_mem_strictPeriods_Gamma1` in `CuspFormFirstKind` is replaced by the
local `OmegaGammaHCharZeroProof.one_mem_strictPeriods M`, and `CuspFormFirstKind`
continues to build green.

Post-cut source import-cone audit (`Petersson*`, `PrimitiveFormBasis`,
`NebentypusEigenbasis`, `NormSq*` all zero):

| module | cone size | leak hits |
|---|---:|---:|
| `Hecke.CuspFormHecke` | 21 | 0 |
| `Hecke.QExpCorrespondence` | 290 | 0 |
| `Hecke.AlgHeckeCorrespondence` | 273 | 0 |
| `Hecke.PeriodLatticeStability` | 324 | 0 |
| `Hecke.HeckeCommute` | 353 | 0 |
| `Hecke.HeckeSpectral` | 372 | 0 |
| `ModularCurve.Period.CuspFormDifferentialGammaH` | 326 | 0 |
| `ModularCurve.Period.CuspFormFirstKind` | 421 | 0 |
| `ModularCurve.Period.PeriodDictionary` | 474 | 0 |
| `ModularCurve.Period.PeriodLatticeComparison` | 515 | 0 |
| `ModularCurve.ModularCurveBridgeInstance` | 844 | 0 |

Build/check record: `lake build` of the two edited modules
(`CuspFormDifferentialGammaH`, `CongruenceSubgroupLattice`) and then of
`CuspFormFirstKind` is green; the five direct importers of
`CongruenceSubgroupLattice` (`PeakedAuxiliary`, `QExpansionSlashCoeff`,
`X1/HeckeDegree`, `XH/HeckeDegree`) and `ModularCurveBridgeInstance` typecheck
directly; no new warning is introduced in the edited modules.

No module became newly orphaned after the cut, so none was moved to
`Reserve/HeckeRefactor/` in this pass. The remaining direct live importers of
`PrimitiveFormBasis` are `ModularForms.WeightTwoMultiplicityOne`,
`ModularCurve.Period.AlgHeckeCommute`, and
`LanglandsTunnell.WeightOneLiftNebentypusExists` (the last import appears unused, but
that file was left for a separate build-checked cleanup). `PrimitiveFormBasis` is
also the subject of the pinned `spec/ModularFormsSetAF68AConsumer.lean`, and
`RegularDifferentialsCuspForm` is still consumed by `X1/HeckeDiamondCuspForm`, so
neither is retired here. Likewise `NormSqPow` remains live through
`RestrictAlongPt`, `LanglandsTunnell.WeightOneLiftCentralScalar`, and
`PrimitiveFormLevelReduction`.

### 9.2 Weight-two switch survey: gap reported, not attempted

The pinned `WeightTwoMultiplicityOne` headline
`CuspForm.nonempty_basis_fin_one_gammaH_and_finrank_eigenspace_eq_one` is much
stronger than a reduced/diagonalizable good Hecke algebra. For every finite set `S`
it asks for:

* a one-generator module basis of the weight-two `Γ_H(M)` cusp-form space over the
  `ℂ`-algebra generated by `T_ℓ` (`ℓ` prime, `ℓ ∤ M`, `ℓ ∉ S`), `U_q` (`q ∣ M`),
  and the diamonds; and
* every character of that algebra to have a one-dimensional simultaneous eigenspace.

`Hecke/HeckeSpectral.lean` currently supplies only:
the good Hecke operators `T_ℓ` (`ℓ ∤ M`) and diamonds on `FirstKind (XH M H)`
(via the sealed `B`), their common orthonormal eigenbasis, and reducedness of that
good Hecke algebra. The missing pieces are concrete:

* **`U_q` and bad-prime structure.** `HeckeSpectral` has no `U_q` operator, no
  adjoint/normality law for `U_q` in the sealed Hermitian pairing, and no
  `U_q`-commutation/eigenbasis statement. `Hecke/HeckeCommute.lean` covers only
  `T_ℓ`/diamonds. Reducedness of the good algebra does not give one-dimensional
  simultaneous eigenspaces: oldforms `g(dτ)` with `d > 1` have `a_1 = 0` and are
  good-Hecke eigenvectors with the same good eigenvalues as `g`; the pinned proof
  separates them through the `U_q` divisor string (`Ur`/`cyclic`) and the
  Atkin–Lehner–Li primitive-form basis. `qCoeff_heckeTLinH` and
  `B.diffQExp_injective` control only q-expansions and cannot recover the missing
  `U_q`/bad-prime separation or the `a_1 ≠ 0` normalization for an arbitrary
  good-Hecke eigenform.
* **Arbitrary excluded finite sets `S`.** Even after full Hecke eigenforms are
  available, the pinned statement also needs the strong-multiplicity-one
  coefficient separation for spectra agreeing away from a finite set of primes, not
  just reducedness of the full algebra.
* **Eichler–Shimura cohomology.** `WeightTwoCohomology` additionally needs the
  period map `exists_eichlerShimura_H1_gammaH` to parabolic cohomology, its Hecke
  equivariance and range identification, and the `Fin 2` eigenbasis; none of this is
  supplied by `HeckeSpectral`.
* **Pinned consumers.** The old statements are still consumed by the pinned
  `spec/ModularFormsSetAF68AConsumer.lean`, `...AF68BConsumer.lean`, and
  `...AF70BConsumer.lean` (as well as the Langlands–Tunnell / primitive-form
  stacks `LanglandsTunnell/WeightOneLiftNebentypusExists.lean` and
  `WeightOneLiftCentralScalar.lean`), and `PrimitiveFormBasis` is itself the
  subject of a pinned spec module. Switching them off the legacy Petersson stack
  would require either a new proof of the full pinned Atkin–Lehner–Li /
  multiplicity-one headline or a separate new theorem surface for the spec
  consumers.

Accordingly no replacement theorem for `WeightTwoMultiplicityOne` /
`WeightTwoCohomology` is attempted in this pass, and both modules together with the
`ModularForms/Analytic/Petersson*` stack remain in `FLTForHuman/`.

### 9.3 Plan only (not started): weight-two `PrimitiveFormBasis` without `Petersson*`

**Status: plan recorded only; no Lean edits in this pass.** This is the planned
route to rebuild the weight-two `PrimitiveFormBasis` / `WeightTwoMultiplicityOne` /
`WeightTwoCohomology` layer inside the sealed stack, without importing
`Petersson*` or `PeterssonPeriodPairing`.

**What is already supplied.** In weight two the only genuine analytic input needed
by `PrimitiveFormBasis` is a positive-definite Hermitian form on `S_2(Γ_H(M))` for
which every diamond ⟨d⟩ is unitary and `T_ℓ^* = ⟨d_ℓ⟩^{-1} T_ℓ` for `ℓ ∤ M`.
That input is already supplied by `CellHermitianPairing` + `CellFunctoriality`
(`ModularCurveBridgeData.hermitianPair`, `hermitianPair_diamond_unitary`,
`hermitianPair_heckeT_adjoint`) and by `Hecke/HeckeSpectral.lean` (simultaneous
diagonalizability of the good Hecke and diamond operators). The remaining piece is
Atkin–Lehner's Lemma together with invariance of `S_2^old`; this is purely
algebraic/group-theoretic and uses zero `Petersson*` integrals and zero
`MeasureTheory`.

**Correction to the q-expansion/trace shortcut.** The planned q-expansion/trace
shortcut must not be stated as “show on q-expansions using
`B.diffQExp_injective` + `HeckeLevelWitnessDvd` for `U_q` and trace along
`X_1(M) → X_1(M/q)`” with inclusion–exclusion on `B_q ∘ U_q` at level `M`. It fails
already for composite `M = p₁ p₂`: take `g₁ ∈ S_2(Γ₀(p₂))` and
`g₂ ∈ S_2(Γ₀(p₁))`, and set
`f(τ) = g₁(p₁ τ) + g₂(p₂ τ) ∈ S_2(Γ₀(p₁ p₂))`. Then `a_n(f) = 0` for every
`gcd(n, p₁ p₂) = 1`, yet `U_{p₁}(f)(τ) = g₁(τ) + (U_{p₁} g₂)(p₂ τ)` still has level
`p₁ p₂`, and `B_{p₁}(U_{p₁}(f))` has level `p₁² p₂` rather than `p₁ p₂`. Hence
`B_q(U_q f)` does not in general land in `S_2(Γ₁(M/q))` or even `S_2(Γ₁(M))`, and
inclusion–exclusion with `B_q ∘ U_q` fails directly at level `M`.

**What the real proof of Atkin–Lehner's Lemma needs (still zero `Petersson*` / zero
integrals).**

1. **One-prime lemma.** If `f ∈ S_2(Γ₁(M))` satisfies `a_n(f) = 0` for all `n`
   not divisible by a single prime `p ∣ M`, then `g(τ) := f(τ / p)` lies in
   `S_2(Γ₁(M/p))` (or in the appropriate `Γ₁(M/p) ∩ Γ₀(p)` subgroup depending on
   whether `p² ∤ M`), because conjugating `Γ₁(M)` by
   `diag(p, 1)` and adjoining `τ ↦ τ + 1` generates the level-`M/p` group by
   elementary `SL₂(ℤ)` matrix generation.
2. **Multi-prime induction (Atkin–Lehner–Li).** Pass to level `M · p₂` via the
   `p₂`-sieving map `f ↦ f - B_{p₂}(U_{p₂}(f))` (which kills all coefficients with
   `p₂ ∣ n`, leaving only `p₁`-divisible coefficients so the one-prime lemma applies
   at `p₁`), then descend back from level `M p₂` to level `M` using the
   level-intersection / slash-matrix generation lemma (zero integrals; purely
   `SL₂(ℤ)` / `q`-expansion + `CuspForm` slash algebra).

Alternatively, the same argument can be carried out directly on `CuspForm` slash
invariance without touching `Petersson*`, and the resulting `S_2^old` / `S_2^new`
decomposition transported through `B.diffEquiv` and `cellPair`.

**Boundary split.**

* **Weight 2** (`PrimitiveFormBasis`, `WeightTwoMultiplicityOne`,
  `WeightTwoCohomology`): belongs entirely inside the sealed Riemann-surface +
  `CellFunctoriality` + `HeckeSpectral` + `SL₂(ℤ)`-slash wall, with zero
  `Petersson*`.
* **Higher weights `k > 2`** inside `LanglandsTunnell`
  (`WeightOneLiftNebentypusExists`): stays quarantined inside the automorphy /
  `MeasureTheory` cone alongside Rankin–Selberg.

### 9.3.1 Landed first block: `Modular/Algebra/LevelLowering.lean` (2026-12-22)

`FLTForHuman/Modular/Algebra/LevelLowering.lean` now contains the pure
`SL₂(ℤ)` / `CuspForm`-slash level-lowering algebra for weight two, with no
`Petersson*` and no analytic integral:

* `UnitCompatible`, `raiseLevel`, `raiseLevelMap`, and `raiseLevelGamma1`:
  the degeneracy raising maps `B_d` (`B_d g(τ) = g(d τ)`) for compatible
  `Γ_H` subgroups and for `Γ₁`, with `raiseLevel_apply`,
  `qCoeff_raiseLevel`, `raiseLevelGamma1_apply`, and
  `qCoeff_raiseLevelGamma1`;
* `exists_eq_raiseLevel_prime_of_qCoeff_eq_zero`: one-prime Atkin--Lehner
  descent. A weight-two `Γ₁(M)` cusp form supported on `p`-multiples is
  `B_p g` for `g(τ) = f(τ / p)` at level `Γ₁(M / p)`.  The proof uses
  `lowForm`, the stabilizer subgroup of the slash action, the lower-unipotent
  conjugation identity, and the elementary `Γ(M/p) ≤ Γ₁(M) ⊔ ⟨lowU(M/p)⟩`
  generation (then the `T`-factor decomposition giving `Γ₁(M/p)`), with no
  `DS575Sol` names;
* `atkinLehner_oldform_of_qCoeff_coprime_eq_zero` and
  `oldformSpaceGamma1`: multi-prime decomposition into the span of the
  images of `B_d` (`d ∣ M`, `d ≠ 1`); the oldform space was later widened to
  also include the level-inclusion degenerate images (§9.3.4);
* `atkinLehner_oldform_gammaH_of_qCoeff_coprime_eq_zero` and
  `oldformSpaceGammaH`: the `Γ_H` version, obtained by averaging the `Γ₁`
  decomposition over `H` using the diamond operators `diamondUnit` (with
  `diamondUnit_mul` and `raiseLevelGamma1_diamond`), likewise widened to
  include the inclusion oldforms in §9.3.4.

The elementary lower-unipotent and translation group block was moved out of
`ModularForms.NebentypusSeparation` into `Modular/Algebra/Gamma1Group.lean`;
the remaining separation development uses the descriptive namespace
`CuspForm.LevelLoweringSeparation`, and no `DS575Sol` token remains in the
Lean sources.

The module imports only pure-level-lowering/algebra prerequisites; its full
import cone is 44 modules, with zero `Petersson*`, `PrimitiveFormBasis`,
`NormSq*`, `NebentypusEigenbasis`, or `Modular.Analysis` modules.  It
typechecks with no warnings and builds as
`LEAN_NUM_THREADS=3 lake build FLTForHuman.Modular.Algebra.LevelLowering`
(green, no `sorry`).  The remaining weight-two work is the
`PrimitiveFormBasis` / `WeightTwoMultiplicityOne` consumer layer above this
module.

### 9.3.2 Landed second block: `Hecke/WeightTwoNewforms.lean` (2026-12-22)

`FLTForHuman/Hecke/WeightTwoNewforms.lean` transports the `Γ_H(M)` oldform space
to `FirstKind (XH M H)` and proves good-Hecke invariance:

* `oldformFirstKind M H` is the image of `CuspForm.oldformSpaceGammaH M H`
  under `periodNormalizedEquiv M H`, and `newformFirstKind M H` is its
  orthogonal complement for `hermitianInnerProductSpace M H` (the instance
  from `Hecke/HeckeSpectral.lean`).
* `qCoeff_raiseLevelMap` and `diamond_raiseLevelMap` give the `q`-coefficient
  law of the raising maps and their compatibility with diamond operators.
* `heckeTLinH_oldformSpaceGammaH` and `diamondLinH_oldformSpaceGammaH` prove
  that `T_ℓ` (`ℓ ∤ M`) and all diamonds map `oldformSpaceGammaH M H` into
  itself, using `qCoeff_heckeTLinH`, `coe_raiseLevel`, and the raising/diamond
  compatibility.
* Transporting through `periodNormalizedEquiv`, and using
  `heckeTOpV_star_eq` (`T_ℓ^* = T_ℓ ∘ ⟨d_ℓ⟩⁻¹`), gives
  `heckeTOpV_oldformFirstKind`, `heckeTOpV_star_oldformFirstKind`,
  `diamondOpV_oldformFirstKind`, and their adjoint/star versions.
* `heckeTOpV_newformFirstKind` and `diamondOpV_newformFirstKind` follow from
  the general orthogonality lemma: an operator whose adjoint preserves a
  subspace preserves its orthogonal complement.

The module contains no `sorry` and typechecks warning-free via
`lake env lean FLTForHuman/Hecke/WeightTwoNewforms.lean`.

### 9.3.3 Landed second half: multiplicity one, spectral basis, `U_q`, and primitive decomposition (2026-12-22)

`Hecke/HeckeCommute.lean` now proves the three `U_q` commutation laws directly,
without importing the legacy primitive-form basis:

* `CuspForm.heckeU_comm_diamond` — `U_q` commutes with every diamond;
* `CuspForm.heckeU_comm_heckeT` — `U_q` commutes with `T_ℓ` (`ℓ ∤ M`);
* `CuspForm.heckeU_comm_heckeU` — `U_q` commutes with `U_r` (`q, r ∣ M`).

`Hecke/WeightTwoNewforms.lean` now contains the second half:

* `newformSpaceGammaH M H` is the preimage of `newformFirstKind M H` under
  `periodNormalizedEquiv`, and
  `oldformSpaceGammaH_inf_newformSpaceGammaH_eq_bot` proves the old/new
  intersection is zero.
* `restrict_adjoint_eq` and the ambient commutation lemmas on `genOp` yield
  `newformGenOp` on `newformFirstKind M H` and
  `exists_orthonormalBasis_newformFirstKind`: an orthonormal simultaneous
  eigenbasis of all good `T_ℓ` and diamonds on the newform subspace.
* `qCoeff_coprime_eq_zero_of_goodHecke_eigenform_a1_eq_zero` proves the
  strong-induction recurrence for coprime coefficients from `a₁ = 0`;
  `qCoeff_one_ne_zero_of_eigenform_newform` combines it with
  `atkinLehner_oldform_gammaH_of_qCoeff_coprime_eq_zero` and the trivial
  old/new intersection, so every nonzero newform eigenform has `a₁ ≠ 0`.
* `eq_smul_of_eigenform_newform` and
  `eq_of_eigenform_newform_qCoeff_one_eq_one` give multiplicity one on the
  newform subspace; `eq_smul_of_eigenvector_newformFirstKind` transports it to
  the simultaneous eigenspaces on `newformFirstKind`.
* `heckeULinH_eigenform_of_newform` proves `U_q` preserves the good-Hecke and
  diamond eigenvalues of a newform eigenform;
  `heckeULinH_apply_eq_qCoeff_smul_of_newform` gives `U_q f = a_q(f) f`
  (originally conditional on an explicit `hU_new`; the hypothesis was later
  discharged in §9.3.5 after the oldform-space repair).
* `normalizedNewformSpan_eq_newformSpaceGammaH` shows the `a₁ = 1` newform
  vectors span the newform subspace, and the well-founded recursive space
  `raisedNewformSpan` satisfies `raisedNewformSpan_eq_top`: every
  `S₂(Γ_H(M))` form is a linear combination of normalized newforms raised from
  divisors of the level, by strong induction on `M` using the old/new
  decomposition and `oldformSpaceGammaH`.

Import audit: running `rg -n` with the forbidden patterns
`import FLTForHuman\.Modular\.Analysis`, `Petersson`, `PrimitiveFormBasis` over
`FLTForHuman/Hecke` returns no hits.  Both `Hecke/HeckeCommute.lean` and
`Hecke/WeightTwoNewforms.lean` contain no `sorry` and typecheck warning-free.

### 9.3.4 Defect repair: the `d = 1` inclusion oldforms (2026-12-22)

The oldform spaces in `Modular/Algebra/LevelLowering.lean` originally spanned
only the raising maps `B_d` (`raiseLevelGamma1`, `raiseLevelMap`), for
`d ∣ M`, `d ≠ 1`.  This omitted the *identity/inclusion* degeneracy component
from each proper divisor level `M / d`: a lower-level form `g` can be viewed at
level `M` either as `g(dτ)` (the raising map) or as `g(τ)` itself (the level
inclusion).  Consequently the oldform space was too small, its orthogonal
complement `newformSpaceGammaH` was too large, and the explicit hypothesis
`hU_new` in `heckeULinH_apply_eq_qCoeff_smul_of_newform` was not a theorem of
the defective oldform definition.

**Concrete counterexample to the old definition.**  Take `M = 22`, `H = ⊤`,
`q = 2`.  `S₂(Γ₀(11))` is one-dimensional, spanned by a normalized newform `g`;
the levels `2` and `1` have no weight-two cusp forms, so the old definition
gave `oldformSpaceGammaH 22 ⊤ = span {B₂g}` with `B₂g(τ) = g(2τ)`.  Write
`I g` for `g` viewed at level 22.  Then `U₂(B₂g) = I g`.  If `W` is the
level-22 Fricke involution and `T = tr_α ∘ pb_β` is the transpose
correspondence, the algebraic Fricke relation gives `T = W U₂ W`; classical
Fricke slash gives `W(B₂g) = (λ/2) I g` and `W(I g) = 2λ B₂g`, where
`W₁₁g = λ g` and `λ² = 1`.  Using the level-11 `T₂` q-expansion law
`a_{2n}(g) = a₂(g)a_n(g) - 2a_{n/2}(g)`, one obtains
`U₂(I g) = a₂(g) I g - 2 B₂g`, hence
`T(B₂g) = a₂(g) B₂g - (1/2) I g`.
This is not in `oldformFirstKind`: its q-coefficient at `n = 1` is `-1/2 ≠ 0`,
while every oldform generator with `d > 1` has zero q-coefficient at `n = 1`.
By the cell-pair trace/pullback adjunction, `T` is the adjoint of `U₂`, so
`U₂` does not preserve the old `newformFirstKind`; dropping `hU_new` would
therefore have produced a false statement.

**Correction landed.**  `Modular/Algebra/LevelLowering.lean` now defines the
inclusion degeneracy maps `includeLevelGamma1`, `includeLevel`, and
`includeLevelMap` (same underlying function, with q-coefficient and coherence
lemmas), and both `oldformSpaceGamma1` and `oldformSpaceGammaH` span the images
of *both* degeneracy maps for `d ∣ M`, `d ≠ 1`.  In `Hecke/WeightTwoNewforms.lean`:

* `diamond_includeLevelMap` and `heckeTLinH_includeLevelMap` prove the
  diamond and `T_ℓ` compatibility on inclusion generators;
* `heckeTLinH_oldformSpaceGammaH` and `diamondLinH_oldformSpaceGammaH` handle
  both `Or.inl` (raising) and `Or.inr` (inclusion) generators;
* `raisedNewformSpan` now also takes the `includeLevelMap` images of lower
  levels, and `raisedNewformSpan_eq_top` still holds by the same strong
  induction, covering the full corrected oldform space.

All affected files typecheck warning-free with no `sorry`, and the import
audit over `FLTForHuman/Hecke` remains clean.

### 9.3.5 Closure of `hU_new`

With the inclusion oldforms in place, `hU_new` is now discharged unconditionally:

* `Modular/Interface/CellPairing.lean` adds
  `heckeUTransposeFirstKind` and `xhHermitianPair_heckeU_adjoint`, identifying
  the cell-pair adjoint of `heckeCorrespondenceFirstKind M H q` (`q ∣ M`) with
  the transpose correspondence `tr_α ∘ β^*`, using
  `cellPair_traceAlong_left` and the `q ∣ M` witness.
* `Hecke/WeightTwoNewforms.lean` proves that the transpose preserves the
  corrected oldform space: the oldform good-Hecke eigenvectors are organized by
  `oldEigenGenerators` and an orthonormal eigenbasis of `oldformFirstKind`; an
  oldform eigenvector with a nonzero first coefficient is handled by subtracting
  a scalar multiple from its transpose and applying
  `qCoeff_coprime_eq_zero_of_goodHecke_eigenform_a1_eq_zero` and
  `atkinLehner_oldform_gammaH_of_qCoeff_coprime_eq_zero`.  The zero-first-
  coefficient case descends by strong induction on the level through the
  inclusion map.
* Hence `heckeUOpV_newformFirstKind` follows from
  `orthogonal_preserved_of_adjoint_preserved`,
  `heckeULinH_mem_newformSpaceGammaH` follows through `diffEquiv_heckeU_comm`,
  and `heckeULinH_apply_eq_qCoeff_smul_of_newform` no longer takes `hU_new`.

The proof of `heckeULinH_apply_eq_qCoeff_smul_of_newform` uses the local
membership term `hU_mem` obtained from `heckeULinH_mem_newformSpaceGammaH`; the
identifier `hU_new` no longer appears as an assumption or local hypothesis in
the statement/proof.

## 10. Bridge scaffolding removed and the permanent `Modular/Interface` wall (2026-12-22)

The bundle-parameter wall of §§0–9 is retired.  The former files
`ModularCurve/ModularCurveBridgeInterface.lean`,
`ModularCurve/ModularCurveBridgeInstance.lean`, and `Hecke/InstanceWiring.lean`
are deleted.  All bridge facts are now public, unconditional declarations; no
`B : ModularCurveBridgeData M H` and no `HasBridge` appears anywhere in the
Hecke or period layers.

### 10.1 Public modules

The public entry points live under `FLTForHuman/Modular/Interface/`:

| module | concrete declarations |
|---|---|
| `PeriodDictionary.lean` | `periodNormalizedEquiv`, `diffQExp_periodNormalizedEquiv`, `coeff_diffQExp_periodNormalizedEquiv`, `periodLattice_eq`, `ajEquiv` |
| `CuspOrder.lean` | `cuspJqXH`, `cuspInftyXH`, `ordDifferential_cuspInfty_of_diffQExp_eq_zero`, `diffQExp_injective` |
| `DiamondDictionary.lean` | `diamondAutXH` (constructed in `Modular/Analysis/DiamondHelpers.lean` and re-exported), `diamondAutXH_fixes_cuspJq`, `diffEquiv_diamond`, `diffQExp_diamondAut` |
| `HeckeWitness.lean` | `HeckeLevelWitness`, `HeckeLevelWitnessDvd`, their `coeff_identity` theorems, `heckeLevelWitness_standard`, `heckeLevelWitnessDvd_standard`, `heckeLevelWitness_diamond` |
| `CellPairing.lean` | `xhHermitianPair`, its five Hermitian axioms (`xhHermitianPair_add_left`, `_smul_left`, `_conj_symm`, `_self_nonneg`, `_eq_zero_of_self_eq_zero`), `xhHermitianPair_diamond_unitary`, `xhHermitianPair_heckeT_adjoint`, `heckeUTransposeFirstKind`, `xhHermitianPair_heckeU_adjoint` |

The analytic/`ℍ`-side helpers backing these live in
`FLTForHuman/Modular/Analysis/DiamondHelpers.lean` (`E4H`, `E6H`, `DeltaH`,
`G14H`, `F14H`, `slash_F14H`, `qExpForm`, `diamondAutXH_mul_theta_of_integral`,
and the `diamondAutXH` construction).  The general algebra layer lives in
`FLTForHuman/Modular/Algebra/`: `Gamma0Units.lean`, `Diamond.lean`,
`GammaH.lean`, `QExpCalculus.lean`, and `CuspFormHecke.lean`.  Their old paths
under `ModularForms/`, `ModularCurve/`, and `Hecke/` were deleted outright, not
kept as shims: all 68 direct importers of the old paths (59 in `FLTForHuman/`,
7 in `Reserve/`, 2 in `spec/`) were rewritten to the new paths.  This pays the
cascade-rebuild cost immediately rather than leaving compatibility shims behind.

### 10.2 Updated consumers

`Hecke/QExpCorrespondence.lean`, `Hecke/PeriodLatticeStability.lean`,
`Hecke/HeckeCommute.lean`, and `Hecke/HeckeSpectral.lean` now import
`Modular.Interface.*` (and `Modular.Algebra.*`) and call the concrete API
directly.  `Period/Pic0Equivariance.lean`, `Period/AlgHeckeCommute.lean`,
`Period/HeckeStability.lean`, and `Period/ModularUniformization.lean` were
updated the same way.  The headline
`ModularCurve.periodLatticeOf_gammaH_heckeDiamondStable` moved from the deleted
`Hecke/InstanceWiring.lean` to `Hecke/PeriodLatticeStability.lean`;
`spec/ModularCurveMC4Consumer.lean` imports that module.

### 10.3 Import rule (permanent)

* Every analytic-to-algebraic bridge fact flows through
  `FLTForHuman/Modular/Interface/`.  Nothing in `FLTForHuman/Hecke/` (or
  arithmetic geometry) imports `FLTForHuman/Modular/Analysis/` directly; those
  modules import only `Modular/Interface/` and `Modular/Algebra/` for bridge
  material.
* `FLTForHuman/Modular/Analysis/` may import `Modular/Interface/` and the
  Riemann-surface/period stack; `FLTForHuman/Modular/Interface/` may import
  `Modular/Analysis/`; the two directions are not mutually recursive.

Audit command (run from `lean/`):

```text
rg -n 'import FLTForHuman\.Modular\.Analysis' FLTForHuman/Hecke FLTForHuman/AlgebraicCurve
```

At the time of this change the command returns no matches, and a direct-import
audit of `FLTForHuman/Hecke/*.lean` shows no `Modular.Analysis` import (only the
`Modular.Interface.*` modules above, `Modular.Algebra.*`, and the pre-existing
algebraic-geometry/`ModularForms` algebra imports).  The old symbols
`ModularCurveBridgeData`, `modularCurveBridgeData`, `HasBridge`,
`ModularCurveBridgeInterface`, `ModularCurveBridgeInstance`, and
`Hecke.InstanceWiring` no longer occur in any Lean source.

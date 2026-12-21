# Rebuilt Hecke layer — first target scoping: algebraic correspondence and period-lattice stability

**Status: Stage 0, Stage 1, and Milestone M1 landed (2026-12-21); Stage 2/3 pending.**
**Parent:** [TOPIC-period-comparison-decoupling.md](TOPIC-period-comparison-decoupling.md).
**Owner:** this session.

This note scopes the first rebuilt-Hecke target described in the request:

1. define the algebraic correspondence action `T_alg = trace_β ∘ pullback_α` on
   `FirstKind (XH M H)` and prove it preserves the algebraic `periodLattice`;
2. match `T_alg` with the classical q-expansion Hecke operator `T_mod` on
   `SH M H = CuspForm (GammaH M H) 2` using the `ModularCurveBridgeData` dictionary;
3. derive period-lattice stability `T_mod.dualMap w ∈ ΛH M H` from (1), (2) and
   `B.latticeEq`.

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
* **Step 2's `sturmVanishing` is not directly usable.** The Interface's
  `sturmVanishing` is the universal `PlaceLineBundles.sturm_vanishing` theorem on an
  abstract compact Riemann surface `X` for sections of `MeroField X`; it is not stated
  for `XH M H`, `diffQExp`, `Place ℂ (XH M H)`, or differentials. Deriving the needed
  regular-differential vanishing statement from it requires a missing analytic bridge.
  The cheap replacement is `diffQExp` injectivity, which is already proved in
  `CuspFormFirstKind.diffQExp_FX_injective` and can be exposed through the Interface
  or re-proved in a small clean module.

The expensive part is not the period lattice: it is the **XH q-expansion formula for
`trace_β ∘ pullback_α`**. Ported templates exist (the X1 correspondence port and the
unported FLT `ModLH` engine), but there is no XH version in the port. This is the main
effort and the main source of estimate variance.

---

## 0. Implementation progress (Stage 0, Stage 1, and M1 landed)

Decisions adopted from the 2026-12-21 review:

* Option A structuring: clean general theorem under `AlgebraicCurve/AbelJacobi/`, new
  rebuilt layer under `FLTForHuman/Hecke/`, `B`-parameterized layer kept separate from
  the eventual instance wiring.
* `sturmVanishing` is not used for uniqueness; `diffQExp_injective` is exposed in
  `ModularCurveBridgeData` and used instead.
* The legacy `XH/QExpandNorm.lean` Atkin–Lehner witness is accepted for Stage 2; it has
  no circular dependency on `PeriodLatticeComparison` or the Bridge Instance.
* Stage 3 will be validated first on `H = ⊤` (trivial character), then general-`H`
  diamond intertwining is added.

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
  — `diffQExp_diffEquiv` and `diffQExp_injective` added and filled. The Interface
  closure is 282 port modules / 0 Hecke-named modules.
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

Stage 2 (XH q-exp correspondence engine) and Stage 3 (matching `T_alg` with the
legacy `T_mod` and the final `hecke_dualMap_mem_lattice`) remain. No new module has been
wired into `spec/check_port.py` yet.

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

For the conclusion "same q-expansion implies same differential", the port already has
`CuspFormFirstKind.diffQExp_FX_injective` (`Period/CuspFormFirstKind.lean:215`):

```lean
Function.Injective (diffQExp (FX M H))
```

where `FX M H = laurentBaseChange ℂ (xHFunctionField M H) = XH M H`. This is in the
heavy `CuspFormFirstKind` module (450 port-module closure), but the same statement can
be re-proved in a small clean module from `XH.Curve`, `QExpCalculus`, and
`IsCurveOver.finrank_kaehler`; see G3.

The base-change map `diffQExp_map_baseChange` (`Period/CuspFormFirstKind.lean:252`)
is also relevant for the ℚ̄ → ℂ transfer discussed in §2.4. Its proof is generic and
can be moved/extracted to the clean `ModularCurve/Period/QExpansionDiff.lean`
(12 port-module closure, 0 Hecke) or to a small sister module.

### 2.4 The missing XH q-exp correspondence theorem

This is the real work. The needed formula is the XH analogue of the X1 theorem in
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
contains `diffEquiv`, `latticeEq`, `sturmVanishing`, `riemannRoch`, `ajEquiv`, and
`hermitianPair`, but no q-expansion compatibility. The Instance proves
`diffEquiv = periodNormalizedEquiv` and would immediately give the missing field from
`periodNormalizedEquiv_apply` and `cuspFormFirstKindEquiv_diffQExp`.

Needed Interface addition (shape only; the scalar may be abstracted):

```lean
diffQExp_diffEquiv :
  ∀ f : SH M H,
    diffQExp (XH M H) (diffEquiv f : Ω[XH M H⁄ℂ]) =
      periodNormalization • HahnSeries.ofPowerSeries ℤ ℂ (qExpansion 1 f)
```

with `periodNormalization = (2 * Real.pi * Complex.I)⁻¹`. The Interface can import
`ModularCurve/QExpCalculus` (8 port-module deps, 0 Hecke) for `diffQExp`, and the
Instance already has all the ingredients. This is a small, low-risk change and is
required for the blueprint's Step 2.

### G3. `sturmVanishing` is not a ready `diffQExp` injectivity statement

`B.sturmVanishing` is instantiated with
`RiemannSurface.LineBundle.sturm_vanishing`
(`RiemannSurface/PlaceLineBundles.lean:385`):

```lean
theorem sturm_vanishing (D : AnalyticDivisor X) (P : X)
    (f : riemannRochSpace (mapDivisor D)) (hf : (f : MeroField X) ≠ 0)
    (hord : ((analyticDegree D - D P : ℤ) : WithTop ℤ) < orderAt P (f : MeroField X)) :
    False
```

on an abstract compact connected Riemann surface `X`. It mentions neither `XH`,
`Place ℂ (XH M H)`, `diffQExp`, nor differentials. To use it for the Step 2 conclusion,
one would need:

1. an analytic identification `MeroField (Place ℂ XH) ≃ XH` (or a construction of an
   analytic realization whose meromorphic field is `XH`);
2. a cusp place `qInftyPlaceBar ℂ (XH M H)` identified with a point of that surface
   and a chart whose reading is the `q`-expansion;
3. a relation between `diffQExp η` and the chart reading / order of the meromorphic
   function representing `η`;
4. a statement that a regular differential vanishing at the cusp to order `> 2g - 2`
   is zero (via Riemann–Roch/canonical divisor degree).

The port has pieces toward (2) and (3) — `ModularCurve/Defs/QAdicPlace.lean`
(`qInftyPlaceBar`), `ModularCurve/Analytic/CuspBookkeeping.lean` (`ord_qInftyPlaceBar`),
and `RiemannSurface/MeroFieldBridge.lean` — but no `MeroField (Place ℂ F) ≃ F`
identification was found. This is a nontrivial missing bridge and should be a separate
target if the Sturm statement is desired.

The cheap alternative is `diffQExp` injectivity. `CuspFormFirstKind.diffQExp_FX_injective`
already proves it over `ℂ`; expose it as an Interface field

```lean
diffQExp_injective : Function.Injective (diffQExp (XH M H))
```

(proved in the Instance from `CuspFormFirstKind.diffQExp_FX_injective`) or re-prove
it cleanly from `XH.Curve`, `QExpCalculus`, and rank-one Kähler differentials. Then
Step 2 only needs equality of q-expansions, with no Sturm/divisor machinery.

**Recommendation:** do not make the first target depend on `B.sturmVanishing`. If
exercising `sturmVanishing` is a requirement, add a separate interface field such as
`regularDifferential_eq_zero_of_diffQExp_eq_zero` and prove it in the Instance from
the Sturm bridge once that bridge exists; the new layer then consumes the derived
field rather than the raw universal theorem.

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
circular analytic stack, but it violates the literal "only Interface, 0 Hecke-named
modules" rule for the rebuilt layer. Rebuilding a clean Atkin–Lehner exchange is a
separate ~2,100-line / 13-module target. Accepting the legacy Atkin–Lehner dependency
for the first target and recording it in the duplication/import log is the pragmatic
choice unless strict zero-Hecke isolation is a hard requirement.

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

Routes:

1. **General H:** prove the dictionary intertwining
   `diffEquiv (diamondLinH 2 d f) = diamondPullback_d (diffEquiv f)`
   (or the q-exp-level version) using the base-change machinery; medium effort and
   medium risk.
2. **Trivial character / fixed nebentypus:** assume `H = ⊤` or `f` has
   `HasNebentypus ε`; then the diamond action is scalar `ε(d)`, the `χ(ℓ)` formula is
   correct, and the dictionary intertwining reduces to a coefficient twist. This is a
   good warm-up and removes the largest matching risk.
3. **Transported `T_mod`:** define `T_mod := B.diffEquiv.symm ∘ T_alg ∘ B.diffEquiv`.
   Then no diamond matching is needed for stability; the q-exp formula becomes a
   derived theorem. This does not replace the legacy `heckeTLinH` theorem without a
   later identification step.

### G9. Checker/wiring and import policy

* New modules are not automatically covered by `spec/check_port.py`; if the target
  ports pinned FLT theorem statements, add `spec-pin:` lines and register the modules
  in `SOURCES`/`PORT_FILES`, or accept tier-3 build-only coverage as the decoupling
  note did for moved declarations.
* "Rebuilt layer imports only `ModularCurveBridgeInterface`" is likely impossible for
  the first target if the legacy `T_mod`, α/β inputs, and Atkin–Lehner `W` are used:
  `XH/HeckeInputs.lean` alone pulls 5 Hecke-named modules, and `XH/QExpandNorm.lean`
  pulls 13. The more accurate boundary is: **no import of `PeriodLatticeComparison`,
  `ModularCurveBridgeInstance`, or the old `Period.HeckeStability` contour proof.**
  Recommend adopting that boundary explicitly for the first target and recording the
  exact legacy dependency set, rather than silently violating the original rule.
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
  — XH trace/correspondence q-exp formula. Likely imports `ModularCurve/XH/QExpandNorm`
  and `ModularCurve/Period/QExpansionDiff` (accepting the legacy Atkin–Lehner
  dependency for now).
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
`ModularCurve`; `Hecke` modules will still pull legacy Atkin–Lehner for now.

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
route and defeat the rebuild. Only the **dictionary data** (`diffQExp_diffEquiv`,
`diffQExp_injective`) belongs in the Interface; the matching theorem must live in the
new layer.

### Recommendation

Take Option A with the general theorem under `AlgebraicCurve/AbelJacobi/`, plus the
two Interface fields from G2/G3. Keep the q-exp engine in the rebuilt layer (not the
Interface). Accept and record the legacy Atkin–Lehner dependency for this target;
make "clean Atkin–Lehner extraction" a later topic if strict zero-Hecke isolation is
required.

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

### Stage 0 — cheap cleanups and general theorem (no new analytic math)

1. Add the general `periodLattice_correspondence_stable` theorem from
   `CorrespondenceVec` and `PeriodLatticeReal`.
2. Add the top-field `IsFunctionField`/`IsCurveOver`/`HasPrincipalDivisors` helpers
   and `laurentBaseChange_qExpFunctionFieldC` usage.
3. Move `rootSum` and `diffQExp_map_baseChange` to their clean homes.
4. Optionally expose `isDiamondAutHBar`/`diamondAutHBar` in the form needed later.

Expected size: ~200–350 lines; low risk.

### Stage 1 — Interface additions

1. Add `diffQExp_diffEquiv` and `diffQExp_injective` (or the derived
   `regularDifferential_eq_zero_of_diffQExp_eq_zero`) to
   `ModularCurveBridgeData`.
2. Fill both in `ModularCurveBridgeInstance.lean` from
   `PeriodDictionary.periodNormalizedEquiv_apply`,
   `CuspFormFirstKind.cuspFormFirstKindEquiv_diffQExp`, and
   `CuspFormFirstKind.diffQExp_FX_injective`.
3. Add the legacy `heckeTLinH` q-exp formula helper (diamond-twisted).

Expected size: ~40–100 lines; low risk.

### Stage 2 — XH q-exp correspondence (the expensive stage)

1. Extend `XH/QExpandNorm.lean` (or a generic sister module) with the β-trace
   q-exp formula over `AlgebraicClosure ℚ`, reusing its `W` and embeddings.
2. Port/adapt the generic `MC`/`key_identity`/`coeff_identity` engine to the XH
   `heckeAlphaHBar`/`heckeBetaHBar` maps, initially over `ℚ̄`.
3. Transfer to `ℂ` with `map_correspondence_regularDifferentials_of_constantFieldExtension`
   and `diffQExp_map_baseChange`; use the spanning clause of the constant-field
   extension theorem rather than the cusp-form spanning family.
4. Prove the `cuspFormFirstKindEquiv` q-exp formula for the correspondence and scale
   by `periodNormalization` to get the `periodNormalizedEquiv` formula.

Expected size: ~500–900 lines; high risk. This is where the legacy Atkin–Lehner
dependency enters.

### Stage 3 — matching and stability

1. Prove `diffEquiv_hecke_comm` by q-exp equality and `diffQExp_injective`:
   - LHS q-exp: `diffQExp_diffEquiv` + `heckeTLinH` q-exp formula;
   - RHS q-exp: the Stage 2 correspondence formula on `B.diffEquiv f` (written as a
     regular differential over `XH`), plus linearity;
   - if general `H`, match the algebraic diamond twist with `diamondLinH` (G8).
2. Prove `hecke_dualMap_mem_lattice` from `diffEquiv_hecke_comm`,
   `periodLattice_correspondence_stable`, and `B.latticeEq`.
3. Optional intermediate milestone M1: define
   `T_mod := B.diffEquiv.symm ∘ T_alg ∘ B.diffEquiv` and prove its stability
   immediately from Stage 0 + `B.latticeEq`, without any q-exp engine. This gives a
   new (transported) Hecke operator and validates `latticeEq` early, but does not
   replace the legacy `heckeTLinH` theorem until Stage 3 identifies it.

Expected size for Stage 3: ~100–250 lines; medium risk dominated by G8.

### Stage 4 — rewire and retire

1. Instantiate the new theorem at `B = modularCurveBridgeData` in a thin wiring
   module and replace `periodLatticeOf_stable_heckeTLinH` /
   `heckeTLinH_dualMap_period_mem` (or the whole
   `periodLatticeOf_gammaH_heckeDiamondStable` triple after porting the U_q/diamond
   rows).
2. Remove the old `PeriodSum` contour engine only after all its consumers are rewired;
   update `TOPIC-period-comparison-decoupling.md`, the duplication log, and the
   checker coverage note.
3. Run module builds and the statement checker on touched modules; no whole-tree build
   without permission.

Expected size: ~100–250 lines; medium risk from downstream imports.

---

## 6. Effort estimate

These are scoping estimates, not measured build times. "Lines" means new or adapted
Lean lines, including private helpers.

| work item | lines | risk | notes |
|---|---:|---|---|
| general `periodLattice_correspondence_stable` + top-field helpers | 200–350 | low | reuses `CorrespondenceVec`, `map_coordinates_periodLattice`, `JHDescent` facts |
| Interface fields + Instance + `heckeTLinH` q-exp helper | 60–120 | low | dictionary + injectivity |
| XH trace/correspondence q-exp engine over `ℚ̄`/generic `K` | 400–700 | high | extends `QExpandNorm` or ports FLT `ModLH` engine |
| base-change transfer to `ℂ` + normalization | 100–200 | medium | `CorrespondenceRegularCFE` + `diffQExp_map_baseChange` |
| diamond/dictionary intertwining (general `H`) | 100–250 | medium-high | removable by trivial-character/fixed-nebentypus staging |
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

## 7. Open decisions

1. **What is `T_mod`?**
   - (a) legacy `CuspForm.heckeTLinH 2 hℓ hℓM` (needed to replace the old theorem);
   - (b) a new operator defined by transport through `B.diffEquiv`;
   - (c) a new operator defined by the q-expansion formula and proved equal to (a).
   Recommendation: target (a), with (b) as an early internal milestone.
2. **General `H` or trivial character first?**
   Recommendation: if schedule pressure exists, do `H = ⊤` first to validate the
   q-exp engine without G8, then general `H`.
3. **Sturm vs injectivity.**
   Recommendation: use `diffQExp_injective`; treat the `sturmVanishing` bridge as a
   separate target unless the user explicitly requires exercising it.
4. **Legacy Atkin–Lehner dependency.**
   Accept `XH/QExpandNorm` / `X1/AtkinLehnerExchange` for the first target, or rebuild
   a clean Atkin–Lehner witness first? Recommendation: accept it for now and record
   the import cone; rebuilding Atkin–Lehner is a larger separate project.
5. **Interface changes.**
   Add only `diffQExp_diffEquiv` and `diffQExp_injective`; do not add the matching
   theorem itself to the Interface.
6. **Checker/wiring.**
   Decide whether the new theorem module is wired into `spec/check_port.py` or kept as
   tier-3 build-only coverage.

---

## 8. References

Local port files (all under `lean/FLTForHuman/`):

* `ModularCurve/ModularCurveBridgeInterface.lean` — `ModularCurveBridgeData` structure
  and fields (`diffEquiv` line 48, `latticeEq` lines 73–76, `sturmVanishing` 78–83).
* `ModularCurve/ModularCurveBridgeInstance.lean` — the heavy instance;
  `diffEquiv = periodNormalizedEquiv` at line 55.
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

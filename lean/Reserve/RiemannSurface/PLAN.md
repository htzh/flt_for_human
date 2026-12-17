# Riemann-surface theory: current status and remaining work

This file replaces the earlier feasibility/phased plan.  The project has moved past the
initial definition-first phases: the concrete sheaf, cover, analytic divisor, bounded Čech,
Riemann-existence, meromorphic-field, and transport layers are in place, and the current
critical path has a single isolated analytic gap.

## 0. Short history

The early plan separated safe definitions from medium-risk and hard analytic targets.  That
separation has been carried through in practice:

1. the concrete finite-cover sheaf and six-term machinery (`Sheaves`, `SixTerm`,
   `EulerCharacteristic`, `LineBundles`, `Weierstrass`) was built first;
2. `ChartDiskCover` supplied the finite chart-disk covers and isolating refinements;
3. `AnalyticOD` supplied the analytic sheaves `O_X(D)` without a meromorphic-germ quotient;
4. the bounded-Čech/Montel/Schwartz layer (`BddHolo`, `CechMontel`, `CoverBound`,
   `CechBound`) supplied finiteness, refinement surjectivity, and the bijection between
   bounded and ordinary holomorphic Čech `H¹`;
5. `RiemannExistence` proved the main analytic existence and point-separation theorems
   unconditionally;
6. `MeroField` and `MeroFieldBridge` constructed the function field `MeroField X`, proved
   `IsFunctionField ℂ (MeroField X)`, identified the analytic and place orders, and proved
   the comparison homeomorphism `X ≃ₜ Place ℂ (MeroField X)`;
7. `AnalyticRR` transported divisors, sections, Riemann–Roch, and Weierstrass gaps across
   the comparison;
8. `AnalyticGenusSupport` supplied ordinary refinement injectivity/cover independence,
   the principal-parts connecting map, and its rank computation `rank δ = g_alg`,
   deferring only the principal-part surjectivity/Serre-duality input.

The earlier questions (abstract sheaf cohomology vs. bounded Čech, Dolbeault porting,
whether to build a meromorphic-function sheaf) have been settled by the choices now in the
code and are no longer open design decisions.  The only currently undischarged analytic
input is the fixed-cover upper bound for the analytic genus, described in §3 and in
`AnalyticGenusGap.md`.

## 1. Current status

The files under `lean/Reserve/RiemannSurface/` contain no `sorry`, `admit`, new `axiom`,
`opaque`, `unsafe`, `implemented_by`, or `native_decide`.  The main Riemann-existence,
bridge, and transport theorems depend only on the standard Lean axioms `propext`,
`Classical.choice`, and `Quot.sound`.

### Proved unconditionally

* `ChartDiskCover` Tier 1/Tier 2: finite chart-disk covers, local shrinking, and
  `exists_isolating` / `exists_isolatingWithin` refinements.
* `AnalyticOD`: the analytic sheaf `O_X(D)`, the single-point and finite-product
  skyscraper sheaves, the analytic principal-part sequences, and the local analytic
  division/extension lemmas.
* `CechBound` / `CoverBound`: bounded Čech `H¹_bdd`, compactness of outer-to-inner
  restriction, the unified bounded refinement-extension lemma,
  `bddLeraySurj_of_chartDiskCover`, finite-dimensionality of `H1Bdd`,
  `surjective_refineH1Bdd`, the dimension upper bound under refinement, and
  `jBdd_bijective` identifying bounded and ordinary holomorphic Čech `H¹`.
* `RiemannExistence`: unconditional nonconstant meromorphic functions
  (`exists_nonconstant_meromorphic_function`), functions with a pole at a prescribed
  point (`exists_meromorphic_function_pole_at`), and point separation
  (`exists_separating_meromorphic_function`), with
  `analyticGenus X := finrank H1Bdd (fixedChartDiskCover X)`.
* `MeroField` / `MeroFieldBridge`: the field `MeroField X`, its `ℂ`-algebra structure,
  `orderAt`/`orderAtInt` and the section-order dictionary,
  `AlgebraicCurve.IsFunctionField ℂ (MeroField X)`, the places `placeAt`,
  the exact order dictionary `orderAtInt_eq_placeAt_ord`, the evaluation dictionary,
  `toPlaceHomeomorph : X ≃ₜ Place ℂ (MeroField X)`, and chart compatibility
  `toPlace_chart_analyticAt`.
* `AnalyticRR`: the divisor transport `mapDivisor`, the canonical linear equivalence
  `odSectionLinearEquivRiemannRochSpace : ODSection D ⊤ ≃ₗ[ℂ] riemannRochSpace (mapDivisor D)`,
  finite-dimensionality of `ODSection D ⊤`, the dimension formula
  `finrank_ODSection_eq_ell_mapDivisor`, transported Riemann–Roch
  (`analytic_riemannRoch`), the genus lower bound
  `algebraicGenus_le_analyticGenus`, and analytic Weierstrass gap/hyperelliptic
  transport (`analyticWeierstrassGaps_card_eq_genus`,
  `isAnalyticHyperelliptic_iff_weierstrass`,
  `isAnalyticHyperelliptic_iff_exists_gap_two`).
* `AnalyticGenusSupport`: Forster 12.4 refinement injectivity on ordinary Čech `H¹`
  (`CoverRefinement.refineH1Linear_injective`), cover independence of the chart-disk
  `H¹` and of `analyticGenus`
  (`analyticGenus_eq_finrank_cechH1_ODZero_of_chartDiskCover`), and the
  principal-parts connecting map with `rank δ = g_alg`
  (`finrank_range_multiPointConnectingHom_eq_genus`).

### Proved conditionally / remaining gap

The reverse genus inequality

```text
analyticGenus X ≤ AlgebraicCurve.genus ℂ (MeroField X)
```

is not yet proved.  Equivalently, the missing fixed-cover bound is

```text
finrank ℂ (CechH1 (analyticODSheaf 0) (fixedChartDiskCover X).innerFiniteCover)
  ≤ AlgebraicCurve.genus ℂ (MeroField X).
```

This is isolated as the hypothesis of
`analyticGenus_eq_genus_of_finrank_le` and `analyticGenus_eq_genus_of_le`; the
conditional forms `analytic_riemannRoch_analyticGenus` and
`analyticWeierstrassGaps_card_eq_analyticGenus` depend only on it.  No unproved global
assumption is used elsewhere.

## 2. Module map

| Module | Role | Status |
|---|---|---|
| `Sheaves.lean` | `AbSheaf`, `FiniteCover`, finite-cover Čech cochains/`H⁰`/`H¹`, `holomorphicSheaf`, `unitHolomorphicSheaf` | complete |
| `SixTerm.lean` | General finite-cover six-term exact sequence and the algebraic divisor sheaf/point sequence on `Place ℂ F` | complete |
| `EulerCharacteristic.lean` | Linear sheaf/Čech structures, Euler step, divisor-sheaf `H⁰` comparison | complete (cover-`H¹` finiteness hypotheses remain where stated) |
| `LineBundles.lean` | Holomorphic line bundles on a fixed cover, `SectionSpace`, `bundleOfDivisor`, `riemannRochSpaceEquivSectionSpace` on `Place ℂ F` | complete for the fixed-cover theory |
| `Weierstrass.lean` | Algebraic Weierstrass semigroups/gaps on `Place ℂ F`; unconditional gap count via algebraic Riemann–Roch | complete |
| `ChartDiskCover.lean` | Tier 1/Tier 2 covers, local shrinking, `exists_isolating`, `exists_isolatingWithin`; outer cover in `toFiniteCover`, inner cover via `innerFiniteCover` | complete |
| `AnalyticOD.lean` | `AnalyticDivisor X`, `analyticOrd`, `ODSection D U`, `analyticODSheaf D`, multi-point skyscraper sheaves, divisor maps | complete |
| `PlanarDbarDisk.lean`, `PlanarDbarDiskCohomology.lean`, `PlanarDbarLocal.lean`, `PlanarDbarOpenDisk.lean` | Planar `∂̄`-solvability and disk-acyclicity ingredients | complete for the planar local layer |
| `PlanarCousin.lean` | Planar additive Cousin splitting on a ball and chart-disk splitting | complete |
| `BddHolo.lean` | Intrinsic bounded holomorphic spaces, chart isometry, completeness, Montel compactness of restriction | complete |
| `CechMontel.lean` | Abstract Banach-space/Montel/Schwartz machinery and `H⁰(O_X) ≅ ℂ` | complete; the concrete Leray-model interface is superseded by `CechBound` |
| `CoverBound.lean` | Unified bounded refinement-extension lemma and chart-disk geometry | complete |
| `CechBound.lean` | Concrete bounded Čech complex on `innerFiniteCover`, `BddLeraySurj`, refinement surjectivity, `jBdd_bijective`, refinement dimension bounds | complete |
| `RiemannExistence.lean` | Analytic existence/separation theorems; `analyticGenus`; main theorem statements | complete |
| `MeroField.lean` | Field `MeroField X`, `orderAt`, `evalAtPoint`, `IsFunctionField`, `toPlace` | complete |
| `MeroFieldBridge.lean` | Order/evaluation dictionaries, `ramificationIndex_eq_one`, `toPlaceHomeomorph`, chart compatibility | complete |
| `AnalyticRR.lean` | Divisor/section transport, analytic Riemann–Roch transport, Weierstrass/hyperelliptic transport, conditional genus identification | complete except the reverse genus inequality |
| `AnalyticGenusSupport.lean` | Ordinary refinement injectivity/cover independence, principal-parts map and rank computation | complete |
| `Covering.lean` | Definition-level `UniversalCover` and deck-transformation packaging | definitions only; existence not addressed |
| `RiemannExistence.md` | Full design/implementation note, historical and conceptual discussion | current; keep up to date with the code |
| `AnalyticGenusGap.md` | Route for closing the reverse genus inequality without full Cartan B | roadmap |
| `SerreDuality.md` | Plan for analytic Serre duality via holomorphic 1-forms and the planar Weyl lemma | plan |
| `Existing.md` | Catalogue of available Mathlib / FLTForHuman / FLT / Kirov material | reference |

## 3. Remaining work

### 3.1 Critical path: close the analytic genus upper bound

The only remaining obligation in the Riemann-existence critical path is the bound in §1.
`AnalyticGenusGap.md` records the route in detail.  Steps 1 and 2 of that route are now
implemented in `AnalyticGenusSupport.lean`:

1. **Principal-parts rank computation (done).**  On an isolating chart-disk cover, the
   principal-parts connecting map `δ` has `rank δ = g_alg` for a large finite point set
   (`finrank_range_multiPointConnectingHom_eq_genus`).
2. **Cover comparison (done).**  Refinement injectivity on ordinary Čech `H¹`
   (`CoverRefinement.refineH1Linear_injective`) and cover independence of the chart-disk
   `H¹` are proved, including
   `analyticGenus_eq_finrank_cechH1_ODZero_of_chartDiskCover`.
3. **Principal-part surjectivity (deferred).**  This is not being proved independently by
   Runge/`∂̄`-with-pole; it is planned as a corollary of the Serre-duality/vanishing
   theorem, which will also give the missing upper bound.
4. **Discharge the conditional statements.**  Once the Serre-duality input lands, replace
   the hypothesis of `analyticGenus_eq_genus_of_finrank_le` by the resulting theorem, then
   make `analytic_riemannRoch_analyticGenus` and
   `analyticWeierstrassGaps_card_eq_analyticGenus` unconditional.

Until the Serre-duality input lands, keep the conditional statements honest and do not
introduce `sorry`, new axioms, or unproved assumptions.

### 3.2 Other programme items (not on the current critical path)

These are part of the wider Riemann-surface roadmap but are independent of the remaining
Riemann-existence gap:

* Hodge-star/Hodge-decomposition and de Rham comparison;
* Gunning's cohomological Picard/Jacobian comparison and the exponential sequence;
* universal-cover existence (only the definition-level `Covering.lean` packaging exists);
* further line-bundle/Picard constructions on arbitrary `X` beyond the fixed-cover theory
  already present in `LineBundles.lean`.

## 4. Working conventions

* Do not run a tree-wide `lake build` without explicit user permission.  Verify touched
  modules with targeted commands under the two-minute limit, e.g.
  `cd lean && timeout 115 lake build Reserve.RiemannSurface.<Module>`.
* Do not commit or push; only the user manages git.
* Tracked files are public: do not cross-reference untracked local files.
* Keep module docstrings and the status sections of `RiemannExistence.md` /
  `AnalyticGenusGap.md` aligned with the code.
* Check Markdown math-delimiter conventions with `tools/check_math_delimiters.py`.

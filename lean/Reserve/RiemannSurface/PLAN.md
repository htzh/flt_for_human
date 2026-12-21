# Riemann-surface theory: current status and next goal

This file replaces the earlier feasibility/phased plan.  Two milestones have changed the
picture since the previous revision:

1. the analytic genus upper bound is **closed** (via the completed analytic Serre-duality
   route), so `analyticGenus X = AlgebraicCurve.genus ℂ (MeroField X)` and the
   analytic Riemann--Roch / Weierstrass statements are unconditional;
2. the analytic, bounded-Čech, Riemann-existence, bridge, and Serre-duality modules have
   been **ported into the main tree** at `lean/FLTForHuman/RiemannSurface/`, importable as
   `FLTForHuman.RiemannSurface.<Module>`.

The Part 1 gap in `Uniformization.md` is now closed: `RiemannSphere.lean` supplies the
complex-manifold atlas on `OnePoint ℂ`, and `Uniformization.exists_homeomorph_onePoint`
assembles the compact genus-zero classification `X ≃ₜ OnePoint ℂ`.  The next frontier is
Part 2 of the Uniformization programme: the non-compact exhaustion/disk-plane
classification, followed by quotient uniformization.

## 0. Where the code lives now

### 0.1 Ported core: `lean/FLTForHuman/RiemannSurface/` (27 modules)

All imports use the module prefix `FLTForHuman.RiemannSurface.*`.  Nothing in
`FLTForHuman` imports `Reserve`; `Reserve` may import `FLTForHuman`.

* **Foundations and sheaves:** `Sheaves`, `SixTerm`, `ChartDiskCover`, `AnalyticOD`,
  `EulerCharacteristic`, `LineBundles`, `Weierstrass`.
* **Planar analysis:** `PlanarDbarDisk`, `PlanarDbarDiskCohomology`, `PlanarDbarLocal`,
  `PlanarDbarOpenDisk`, `PlanarDbarBounded`, `PlanarCousin`, `PlanarWeyl`.
* **Bounded Čech and Montel layer:** `BddHolo`, `CechMontel`, `CoverBound`,
  `CechBound`.
* **Riemann existence and algebraic bridge:** `RiemannExistence`, `MeroField`,
  `MeroFieldBridge`, `AnalyticRR`.
* **Genus bound and analytic Serre duality:** `AnalyticGenusSupport`, `HoloOneForm`,
  `CechDolbeaultLocal`, `AnalyticSerreDuality`.
* **Covering vocabulary:** `Covering` (bundled `UniversalCover` structure and deck
  transformation group; the existence construction lives in the Reserve module
  `UniversalCover.lean`).

The files contain no `sorry`, `admit`, new `axiom`, `opaque`, `unsafe`, `implemented_by`,
or `native_decide`.  The main capstone theorems depend only on the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`.

### 0.2 Uniformization tree: `lean/Reserve/RiemannSurface/` (10 modules plus docs)

The Uniformization programme and the standalone locally-constant Čech splitting lemma
still live here; these ten modules are not part of the critical-path port and nothing in
`FLTForHuman` imports them:

* `UniversalCover.lean`
* `LocallyConstantCech.lean`
* `DiskPoisson.lean`
* `Subharmonic.lean`
* `Perron.lean`
* `GreenPotential.lean`
* `GreenFunction.lean`
* `DegreeOneHolo.lean`
* `RiemannSphere.lean`
* `Uniformization.lean`

They also compile without `sorry`/`admit` and add no unsupported axioms.  Supporting notes
in this directory (`RiemannExistence.md`, `AnalyticGenusGap.md`, `SerreDuality.md`,
`Uniformization.md`, `Hodge.md`, `Existing.md`) record the history and the current
programme; `PLAN.md` is the status index.

## 1. Completed critical path: analytic genus gap closed

The former critical path was the reverse genus inequality

```text
analyticGenus X ≤ AlgebraicCurve.genus ℂ (MeroField X),
```

equivalently the fixed-cover bound

```text
finrank ℂ (CechH1 (analyticODSheaf 0) (fixedChartDiskCover X).innerFiniteCover)
  ≤ AlgebraicCurve.genus ℂ (MeroField X).
```

The Serre-duality route described in `SerreDuality.md` has been implemented.  Its modules
are now in `lean/FLTForHuman/RiemannSurface/`:

* `PlanarDbarBounded` and `PlanarWeyl` supply the bounded compact-support `∂̄` solution
  operator and the planar Weyl lemma;
* `CechBound` supplies finite-dimensionality, closed range, and the normed `H1Bdd` model;
* `HoloOneForm` defines fixed-cover holomorphic 1-forms and proves the algebraic bound
  `finrank H⁰(X, Ω¹_X) ≤ g_alg`;
* `CechDolbeaultLocal` supplies the partition-of-unity spanning and the bounded local
  class map;
* `AnalyticSerreDuality` assembles the injection
  `(Ȟ¹(O_X))^* ↪ H⁰(X, Ω¹_X)` and closes the bound.

Consequently the following are now **unconditional** theorems in
`FLTForHuman.RiemannSurface.AnalyticSerreDuality`:

* `finrank_cechH1_le_genus` and `analyticGenus_le_genus`;
* `analyticGenus_eq_genus`;
* `analytic_riemannRoch_analyticGenus`;
* `analyticWeierstrassGaps_card_eq_analyticGenus`;
* `finrank_holoOneForm_eq_genus`.

The earlier conditional forms in `AnalyticRR` (`analyticGenus_eq_genus_of_finrank_le`,
`analyticGenus_eq_genus_of_le`, and their Weierstrass variants) remain in the tree, but
the hypothesis is now discharged by `analyticGenus_eq_genus`; they are no longer
outstanding obligations.  `AnalyticGenusGap.md` and `SerreDuality.md` are retained as the
design record of the completed route.

## 2. Uniformization programme status

The module-by-module survey is in `Uniformization.md`.  The completed layers are:

* **Universal cover (`UniversalCover.lean`).**  For connected complex manifolds, the
  path-homotopy quotient cover is constructed and packaged as
  `RiemannSurface.Covering.UniversalCover X` (`exists_universalCover`), with
  `proj_continuous`, `proj_isOpenMap`, `isCoveringMap_proj`, `carrierT2Space`,
  `carrierPathConnected`, `carrierSimplyConnected`, the pulled-back complex atlas
  (`carrierChartedSpace`, `carrierIsManifold`), `proj_mdifferentiable`, and
  `carrierSecondCountable` under `[SecondCountableTopology X]`.  The deck-transformation
  group vocabulary is `Covering.DeckTransformationGroup`; quotient packaging is still
  open.
* **Planar Dirichlet/Harnack layer (`DiskPoisson.lean`).**  `diskPoissonIntegral`,
  reproduction, boundary convergence, kernel bounds, `harnack_inequality`, and
  `harmonicOnNhd_of_tendstoLocallyUniformlyOn`.
* **Subharmonic functions (`Subharmonic.lean`).**  `SubharmonicOnPlanar`, `SubharmonicOn`,
  closure under max/addition/nonnegative scaling, strong maximum principle, the upper
  semicontinuous Poisson integral, and `poissonModify_subharmonicOnPlanar`.
* **Perron layer (`Perron.lean`).**  Canonical chart disks, `SubharmonicOnCharts`, surface
  Poisson modification, `PerronFamily`, maximizing sequences, and `perron_harmonicOn`.
* **Green function (`GreenPotential.lean`, `LocallyConstantCech.lean`,
  `GreenFunction.lean`).**  Stage 1 potential theory in `GreenPotential`; the reusable
  discrete-fiber Čech splitting `LocallyConstantCocycle.exists_splitting` in
  `LocallyConstantCech`; near-pole uniformizers, global uniformizer
  (`exists_global_uniformizer_of_splitting`, with `exists_global_uniformizer` as the
  simply-connected corollary), properness, open mapping/surjectivity, and the packaged
  topological conclusion in `GreenFunction`.
* **Degree-one holomorphisms (`DegreeOneHolo.lean`).**  The general theorem
  `biholomorph_of_isProperMap_of_unique_preimage`: a proper holomorphic map between
  connected Hausdorff Riemann surfaces with a unique unramified preimage of one point is a
  homeomorphism with holomorphic inverse.  `GreenFunction.lean` calls this directly.
* **Compact genus-zero layer and Part 1 assembly (`Uniformization.lean`).**
  `genus_eq_zero_of_simplyConnected`, `ell_mapDivisor_point_divisor_eq_two`,
  `isAnalyticPoleOrder_one_of_genus_eq_zero`, the proper-holomorphic map
  `sphereMap P f : X → OnePoint ℂ`, its holomorphy/properness/unique preimage/nonzero
  derivative at the simple pole, and the resulting biholomorphic homeomorphism
  `exists_homeomorph_onePoint : ∃ e : X ≃ₜ OnePoint ℂ, MDifferentiable e.symm`.
  The complex atlas on `OnePoint ℂ` and the chart lemmas are in `RiemannSphere.lean`.

### Part 1 closed; next frontier

Part 1 of the Uniformization Theorem (compact simply connected surfaces are biholomorphic
to `OnePoint ℂ`) is complete.  The next frontier is Part 2 of the programme: the
non-compact classification and quotient uniformization (§4).

## 3. Current status of the Uniformization programme

The compact Part 1 gap is closed:

* `RiemannSphere.lean` provides the standard two-chart complex-manifold structure on
  `OnePoint ℂ`;
* `Uniformization.exists_homeomorph_onePoint` constructs a homeomorphism
  `X ≃ₜ OnePoint ℂ` with holomorphic inverse for every compact connected simply connected
  Riemann surface `X`.

The next open items are the non-compact exhaustion/disk-plane classification (Part 2) and
the quotient form, outlined in §4; the detailed plan and existing-asset inventory is in
`UniformizationPart2.md`.  Keep the existing convention: no `sorry`, no new axioms, and
targeted module builds only.

## 4. Remaining programme items

* **Non-compact uniformization (Part 2).**  Construct the exhaustion by relatively compact
  simply connected chart-disk domains, prove Green-function existence / barrier decay for
  it, and run the Montel/Koebe dichotomy giving `X ≅ 𝔻` or `X ≅ ℂ`.
* **Quotient uniformization.**  Package the universal cover's deck-transformation action
  and the quotient Riemann-surface structure, then conclude `ℂ/Λ` or `ℍ/Γ` classification.
* **Hodge theory and de Rham comparison.**  Revised plan (`Hodge.md`): use a positive-definite
  Petersson/Hermitian form on holomorphic `1`-forms, its positivity, and Riemann's bilinear
  identities / the existing reciprocity period frame to prove the holomorphic period-map
  bijection without harmonic forms, a Hodge star, global Weyl, or `∂∂̄`-solvability.  The
  cell-dissection route builds the form directly from `CellDissection` and can start without
  waiting for uniformization Part 2; the compact Dirichlet polygon only supplies the later
  geometric interpretation and compatibility.  Global smooth forms/integration and the de Rham
  comparison remain a separate work package.
* **Picard/Jacobian and line bundles on arbitrary `X`.**  Gunning's cohomological
  Picard/Jacobian comparison, the exponential sequence, and line-bundle constructions
  beyond the fixed-cover theory in `LineBundles.lean`.

## 5. Module map

### 5.1 `lean/FLTForHuman/RiemannSurface/`

| Module | Role | Status |
|---|---|---|
| `Sheaves.lean` | `AbSheaf`, `FiniteCover`, finite-cover Čech cochains/`H⁰`/`H¹`, `holomorphicSheaf`, `unitHolomorphicSheaf` | complete |
| `SixTerm.lean` | finite-cover six-term exact sequence; algebraic divisor sheaf/point sequence on `Place ℂ F` | complete |
| `EulerCharacteristic.lean` | linear sheaf/Čech structures, Euler step, divisor-sheaf `H⁰` comparison | complete |
| `LineBundles.lean` | holomorphic line bundles on a fixed cover, `SectionSpace`, `bundleOfDivisor`, Riemann--Roch equivalence on `Place ℂ F` | complete for fixed-cover theory |
| `Weierstrass.lean` | algebraic Weierstrass semigroups/gaps on `Place ℂ F` | complete |
| `ChartDiskCover.lean` | chart-disk covers, local shrinking, isolating refinements | complete |
| `AnalyticOD.lean` | analytic divisors, `ODSection D U`, `analyticODSheaf D`, skyscraper sheaves, principal-part maps | complete |
| `PlanarDbarDisk.lean`, `PlanarDbarDiskCohomology.lean`, `PlanarDbarLocal.lean`, `PlanarDbarOpenDisk.lean` | planar `∂̄` solvability and disk acyclicity | complete |
| `PlanarDbarBounded.lean` | bounded compact-support Cauchy transform | complete |
| `PlanarCousin.lean` | planar additive Cousin splitting and chart-disk splitting | complete |
| `PlanarWeyl.lean` | planar Weyl lemma with the `C⁰`/sup-norm interface and uniqueness | complete |
| `BddHolo.lean` | intrinsic bounded holomorphic spaces, chart isometry, completeness, Montel compactness | complete |
| `CechMontel.lean` | Banach/Montel/Schwartz machinery and `H⁰(O_X) ≅ ℂ` | complete |
| `CoverBound.lean` | unified bounded refinement-extension lemma, chart-disk geometry | complete |
| `CechBound.lean` | concrete bounded Čech complex, `BddLeraySurj`, refinement surjectivity, `jBdd_bijective`, closed range/normed `H1Bdd` | complete |
| `RiemannExistence.lean` | analytic existence/separation theorems, `analyticGenus`, main existence results | complete |
| `MeroField.lean` | field `MeroField X`, `orderAt`, `evalAtPoint`, `IsFunctionField`, `toPlace` | complete |
| `MeroFieldBridge.lean` | order/evaluation dictionaries, `ramificationIndex_eq_one`, `toPlaceHomeomorph`, chart compatibility | complete |
| `AnalyticRR.lean` | divisor/section transport, analytic Riemann--Roch transport, Weierstrass/hyperelliptic transport | complete |
| `AnalyticGenusSupport.lean` | refinement injectivity/cover independence, principal-parts map and rank computation | complete |
| `HoloOneForm.lean` | fixed-cover holomorphic 1-forms and algebraic bound `finrank H⁰(X, Ω¹_X) ≤ g_alg` | complete |
| `CechDolbeaultLocal.lean` | compactly supported local classes, bounded map, partition-of-unity spanning | complete |
| `AnalyticSerreDuality.lean` | injection `(Ȟ¹(O_X))^* ↪ H⁰(X, Ω¹_X)`, unconditional genus equality and consequences | complete |
| `Covering.lean` | definition-level `UniversalCover` and deck-transformation group | complete (existence elsewhere) |

### 5.2 `lean/Reserve/RiemannSurface/`

| Module | Role | Status |
|---|---|---|
| `UniversalCover.lean` | path-homotopy universal cover, covering map, complex atlas, simple connectivity, second countability | complete |
| `LocallyConstantCech.lean` | discrete-fiber Čech splitting `LocallyConstantCocycle.exists_splitting` (additive twin via `to_additive`) | complete |
| `DiskPoisson.lean` | disk Poisson integral, reproduction, boundary convergence, Harnack, locally uniform limits | complete |
| `Subharmonic.lean` | subharmonic functions, maximum principle, upper-semicontinuous Poisson integral, Poisson modification | complete |
| `Perron.lean` | chart-compatible subharmonicity, surface Poisson modification, Perron family and harmonicity theorem | complete |
| `GreenPotential.lean` | Stage 1 potential theory, `GreenFamily`, `greenFunction`, harmonicity/positivity/pole bounds | complete |
| `GreenFunction.lean` | Stage 2/3 near-pole uniformizers, global uniformizer, properness, open mapping/surjectivity; degree-one call | complete |
| `DegreeOneHolo.lean` | general degree-one proper holomorphic map theorem `biholomorph_of_isProperMap_of_unique_preimage` | complete |
| `RiemannSphere.lean` | complex-manifold atlas on `OnePoint ℂ`: `finiteChart`, `inftyChart`, charted-space/manifold instances, chart and `extChartAt` lemmas | complete |
| `Uniformization.lean` | compact genus-zero layer, simple-pole function, `sphereMap : X → OnePoint ℂ`, and `exists_homeomorph_onePoint` assembling `X ≃ₜ OnePoint ℂ` | Part 1 complete |

### 5.3 Documentation in `lean/Reserve/RiemannSurface/`

| Note | Role | Status |
|---|---|---|
| `PLAN.md` | this status index and next-goal plan | current |
| `Uniformization.md` | uniformization survey and module-by-module status | current; Part 1 closed, Part 2 next |
| `UniformizationPart2.md` | detailed Part 2/Part 3 implementation plan and existing-asset inventory | current plan |
| `RiemannExistence.md` | design/implementation record for Riemann existence and the bridge | historical design; status updated |
| `AnalyticGenusGap.md` | route for the reverse genus inequality | closed; retained as design record |
| `SerreDuality.md` | analytic Serre-duality route and module layout | complete; retained as design record |
| `Hodge.md` | Hodge/de Rham roadmap and gap analysis | revised Petersson/period-map roadmap; cell-dissection shortcut recorded; asset inventory recorded |
| `Existing.md` | catalogue of Mathlib / FLTForHuman / FLT / Kirov material | reference |

## 6. Working conventions

* Do not run a tree-wide `lake build` without explicit user permission.  Verify touched
  modules with targeted commands under the two-minute limit, e.g.
  `cd lean && timeout 115 lake build Reserve.RiemannSurface.<Module>` for Reserve modules
  and `cd lean && timeout 115 lake build FLTForHuman.RiemannSurface.<Module>` for ported
  modules.
* `Reserve` may import `FLTForHuman`; `FLTForHuman` must never import `Reserve`.
* Do not commit or push; only the user manages git.
* Tracked files are public: do not cross-reference untracked local files.
* Keep module docstrings and the status sections of `Uniformization.md`,
  `RiemannExistence.md`, `AnalyticGenusGap.md`, `SerreDuality.md`, and `Hodge.md` aligned
  with the code.
* Check Markdown math-delimiter conventions with `tools/check_math_delimiters.py`.

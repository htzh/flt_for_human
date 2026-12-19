# Part 2: non-compact uniformization — plan and existing assets

> **Status: plan, no implementation yet.**  Part 1 (compact simply connected surfaces are
> biholomorphic to `OnePoint ℂ`) is complete; see `PLAN.md` and `Uniformization.md`.
> This note is the implementation brief for Part 2, the classification of non-compact
> simply connected Riemann surfaces as the unit disk or the complex plane, and for Part 3
> (quotient uniformization).  It records exactly which results already exist in the tree
> and in Mathlib, which interfaces are missing, and a minimal implementation order.

## 0. Target statements

For a connected, second-countable, non-compact, simply connected complex surface `Y`, the
endpoint of Part 2 is a biholomorphic classification:

```text
theorem noncompact_uniformization
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y] [SimplyConnectedSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] :
    (∃ e : Y ≃ₜ Metric.ball (0 : ℂ) 1, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm) ∨
    (∃ e : Y ≃ₜ ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm)
```

The disk target is equipped with its charted-space/manifold structure from
`Metric.isOpen_ball.isOpenEmbedding_subtypeVal.singletonChartedSpace`, as already done in
`GreenFunction.uniformizer_injective_and_holomorphic_inverse`.

Part 3 will then apply this to the simply connected total space of the universal cover of a
compact connected Riemann surface `X`; when that total space is compact, Part 1 applies
instead.  The deck-transformation packaging already exists
(`RiemannSurface.Covering.UniversalCover`, `DeckTransformationGroup` in
`lean/FLTForHuman/RiemannSurface/Covering.lean`).

## 1. Existing assets

### 1.1 Part 1 (complete)

* `Reserve/RiemannSurface/RiemannSphere.lean` — standard two-chart complex-manifold
  structure on `OnePoint ℂ`: `finiteChart`, `inftyChart`, `instChartedSpaceOnePointComplex`,
  `instIsManifoldOnePointComplex`, `chartAt_coe`, `chartAt_infty`, `extChartAt_coe`,
  `extChartAt_infty`, and membership lemmas.
* `Reserve/RiemannSurface/Uniformization.lean` — `genus_eq_zero_of_simplyConnected`,
  `ell_mapDivisor_pointDivisor_eq_two`, `isAnalyticPoleOrder_one_of_genus_eq_zero`,
  `sphereMap`, `mdifferentiable_sphereMap`,
  `mfderiv_sphereMap_ne_zero_of_pole`, `exists_homeomorph_onePoint`.
* `Reserve/RiemannSurface/DegreeOneHolo.lean` —
  `biholomorph_of_isProperMap_of_unique_preimage`; also local inverse/removable-singularity
  tools (`mdifferentiableAt_inv_of_regular`, `mdifferentiableAt_inv_of_isolated_critical`,
  `isLocalHomeomorphOn_regular_of_mfderiv_ne_zero`).

### 1.2 Universal cover and topology

All in `Reserve/RiemannSurface/UniversalCover.lean` (namespace
`RiemannSurface.UniversalCoverConstruction` unless noted):

* `exists_universalCover`, `exists_universalCoverAt`, `pathUniversalCover` — existence of
  the covering space `RiemannSurface.Covering.UniversalCover X`.
* `isCoveringMap_proj`, `proj_continuous`, `proj_isOpenMap`, `proj_isLocalHomeomorph`,
  `proj_mdifferentiable`, `carrierChartedSpace`, `carrierIsManifold`,
  `carrierSimplyConnected`, `carrierT2Space`, `carrierPathConnected`.
* `carrierSecondCountable` — the universal cover of a second-countable connected complex
  manifold is second countable.
* **Important for Part 2:** `exists_countable_chartDisk_cover` gives, on every
  second-countable complex manifold, a countable family of open chart disks `D i` with
  `D i = chartDisk c r`, `0 < r`, and `closedBall (extChartAt c c) r ⊆ (extChartAt c).target`,
  covering all points.  This is the right cover for a **non-compact** `Y`.
* Do not use `ChartDiskCover` for `Y`: `ChartDiskCover.exists_chartDiskCover` requires
  compactness and produces a finite cover.
* Also useful: `ChartDisk.exists_radius_disk_subset`, `chartDisk_mono`,
  `isOpen_chartDisk`, `center_mem_chartDisk`, `chartDisk_subset_source`.

There is **no** existing theorem proving `SimplyConnectedSpace Ω_n` for an exhaustion
obtained by filling holes in a finite disk union.  This is a new topological work package
(§2.2); it is the main topological risk of Part 2.  Mathlib has
`IsSimplyConnected`/`SimplyConnectedSpace` and homotopy lifting, but no
“simply connected noncompact surface / filled disk union” criterion.

### 1.3 Potential theory and Green functions

In `Reserve/RiemannSurface/DiskPoisson.lean`, `Subharmonic.lean`, `Perron.lean`,
`GreenPotential.lean`, `GreenFunction.lean`:

* Planar Dirichlet/Harnack layer: `diskPoissonIntegral_eq_self`,
  `poissonKernel_bounds`, `tendsto_diskPoissonIntegral_boundary`, `harnack_inequality`,
  `harmonicOnNhd_of_tendstoLocallyUniformlyOn`.
* Subharmonic layer: `SubharmonicOnPlanar`, `SubharmonicOn`, strong maximum principle,
  `poissonModify_subharmonicOnPlanar`, `diskPoissonIntegralUSC`.
* Perron layer: `perronChartDisk`, `isOpen_perronChartDisk`,
  `extChartAt_symm_mem_perronChartDisk`, `SubharmonicOnCharts`,
  `poissonModifySurface_subharmonicOnCharts`, `PerronFamily.exists_harmonic_limit`,
  `perron_harmonicOn`.
* Green family (patched): `GreenFamily Ω p₀ r₀` with the **one-sided** pole bound
  `u p - log ‖e₀ p - e₀ p₀‖ ≤ -log r₀` (the old two-sided absolute bound made the family
  empty on large domains such as `B(0,100)` with `r₀ = 1/2`), plus
  `GreenFamily.max_mem`, `GreenFamily.poissonModify_mem`, `GreenFamily.pole_bound`,
  `GreenFamily.vanishing`, `GreenFamily.exists_compact_support_of_isCompact_closure`.
* `GreenFamilyLowerPoleBound Ω p₀ r₀` — the extra hypothesis that the family contains an
  element `u₀` with `log ‖e₀ p - e₀ p₀‖ - C ≤ u₀ p` near `p₀` (a genuine logarithmically
  bounded pole).  `GreenFamilyLowerPoleBound.nonempty` gives
  `(GreenFamily Ω p₀ r₀).Nonempty`.  The near-pole chain below now takes this stronger
  hypothesis instead of bare `Nonempty`; Part 2 supplies it from the explicit construction
  in Package B.5.
* Green function: `greenFunction_eq_neg_sSup`, `greenFunction_harmonicOn`,
  `greenFunction_nonneg`, `greenFunction_pos_local`, `greenFunction_pos`,
  `greenFunction_add_poleHarm_ge` (one-sided lower bound from any nonempty family),
  `greenFunction_add_poleHarm_bounded` (takes `GreenFamilyLowerPoleBound` and returns
  `∃ M, |G + poleHarm| ≤ M`), `continuousAt_greenFunction`.
* Uniformizer construction: `exists_near_pole_localUniformizer`,
  `exists_near_pole_harmonic_extension`, `exists_global_uniformizer_of_global_lift`,
  `GreenUniformizerAtlas`, `GreenSolutionOn`, and the unconditional
  `GreenFunction.exists_global_uniformizer` (requires `[SimplyConnectedSpace Ω]` and
  `GreenFamilyLowerPoleBound`).
* Properness and degree one: `uniformizer_maps_ball`,
  `isProperMap_uniformizer_of_boundary`, `uniformizer_isOpenMap`,
  `uniformizer_surjective`, `exists_uniformizer_homeomorph`,
  `uniformizer_injective_and_holomorphic_inverse_of_green`.  The last theorem yields a
  homeomorphism `Ω ≃ₜ Metric.ball (0 : ℂ) 1` with holomorphic inverse from
  `hΩconn`, `hΦ_ball`, `hproper`, and `hderiv0 ≠ 0`.
* Barrier theorem interface: `tendsto_greenFunction_zero_of_barrier` and
  `tendsto_norm_uniformizer_one_of_barrier` still take
  `hb_mem : (fun p => c * b p) ∈ GreenFamily Ω p₀ r₀` for a barrier `b` continuous on
  `closure Ω`.  This hypothesis is not directly instantiable for a continuous barrier:
  since `p₀ ∈ Ω`, `b` is finite near `p₀`, while a member of `GreenFamily` must have a
  logarithmic pole at `p₀`.  Package B.6 replaces this interface by a direct maximum-
  principle comparison on `U ∩ Ω_n` (see §2.2.6), bypassing membership of `c * b` in the
  Green family.

**Critical missing hypothesis.**  There is currently **no theorem constructing a
nonempty Green family or a `GreenFamilyLowerPoleBound`**, even for a chart disk or a
relatively compact domain with a barrier.  Package B.5 gives the explicit construction;
this remains required work, not an existing asset.

### 1.4 Normal families and Montel compactness

In `lean/FLTForHuman/RiemannSurface/CechMontel.lean` and `BddHolo.lean`:

* Scalar planar Montel compactness:
  `isCompact_closure_restrict_bddHolo_of_compact`,
  `isCompact_closure_restrict_bddHolo`,
  `uniformEquicontinuousOn_of_bounded_analyticOn_of_compact`,
  `exists_cauchy_deriv_bound`, `exists_cauchy_lipschitz_bound`.
* Analyticity of locally uniform limits:
  `analyticOn_of_tendstoLocallyUniformlyOn`,
  and Mathlib `TendstoLocallyUniformlyOn.differentiableOn`.
* Intrinsic bounded holomorphic spaces on manifolds:
  `BddHolo.completeSpace`, `BddHolo.restrictCLM_isCompactOperator`,
  `BddHolo.chartImage`, `BddHolo.toPlanar`, `BddHolo.ofPlanar`,
  `BddHolo.toPlanar_fun`/isometry lemmas.
* Constant holomorphic functions on compact connected manifolds:
  `CechMontel.holo_eq_const_of_compactSpace`.

There is **no** packaged normal-family/Montel theorem for a locally bounded family on a
non-compact complex manifold, and no diagonal-subsequence extraction lemma.  The pieces are
present, but §2.1 must assemble them.

### 1.5 Mathlib complex-analysis assets (already available)

These change the plan substantially: do not re-prove them.

* **Schwarz lemma:** `Mathlib/Analysis/Complex/Schwarz.lean`:
  `Complex.norm_deriv_le_div_of_mapsTo_ball`,
  `Complex.dist_le_div_mul_dist_of_mapsTo_ball`,
  `Complex.norm_dslope_le_div_of_mapsTo_ball`, and the equality/rigidity case
  `Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div`.
* **Branches of log and roots on simply connected open sets:**
  `Mathlib/Analysis/Complex/BranchLogRoot.lean`:
  `Complex.exists_continuousOn_eqOn_exp_comp` (continuous branch of `log ∘ g`),
  `Complex.exists_continuousOn_pow_eq` (continuous `n`-th root), and the `UnitDisc`
  version.  These give a continuous root on a simply connected domain; the root is
  holomorphic because `f = g / f` locally when `f ^ n = g` and `g` is nonvanishing.
* **Partial Riemann-mapping results:**
  `Mathlib/Analysis/Complex/RiemannMapping.lean` contains
  `Complex.exists_injective_not_dense_image_deriv_ne_zero` and
  `Complex.exists_mapsTo_unitBall_injOn_deriv_ne_zero`.  It is explicitly **not** the full
  Riemann Mapping Theorem (the complete proof is a pending Mathlib PR), but it already
  contains the square-root/bounded-injective-map step used in the non-surjectivity
  argument.
* **Locally uniform limits:**
  `Mathlib/Analysis/Complex/LocallyUniformLimit.lean`:
  `TendstoLocallyUniformlyOn.differentiableOn`,
  `TendstoLocallyUniformlyOn.deriv` (derivatives converge locally uniformly),
  `TendstoLocallyUniformlyOn.logDeriv_tendsto`.
* **Cauchy/circle integrals:** `Mathlib/Analysis/Complex/CauchyIntegral.lean` and
  `Mathlib/Analysis/MeasureTheory/Integral/CircleIntegral.lean` give the integration
  machinery, but there is no ready-made Rouché theorem or argument principle.
* **Unit disk:** `Mathlib/Analysis/Complex/UnitDisc/Basic.lean` has `Complex.UnitDisc`,
  `mk`, coercion, multiplication, and topology, but **no disk automorphisms**
  `z ↦ (z-a)/(1-conj a z)`; those are a small new library lemma.

There is no Hurwitz theorem, no Koebe growth theorem, and no area theorem/Gronwall
inequality in Mathlib (a search of `Mathlib/Analysis/Complex` finds none).  Those are new
work items.

## 2. Work packages

The order below is dependency-driven.  Each package has a clear interface and can be built
independently of the uniformization assembly.

### 2.1 Package A: planar toolkit and normal families

Suggested modules: `PlanarSchwarzKoebe.lean` (or a small pair
`SchwarzTools.lean` + `KoebeGrowth.lean`) and `NormalFamilies.lean`.

1. **Disk automorphisms and Schwarz wrappers.**
   * Define, for `0 < R` and `a ∈ ball 0 R`, the standard automorphism
     `diskAut a : ℂ → ℂ` (scale the unit-disk formula
     `z ↦ (z - a)/(1 - conj a z)` by `R`); prove it maps `ball 0 R` into itself,
     sends `a` to `0`, is an involution, and has explicit derivative at `a` and `0`.
   * Thin wrappers around Mathlib Schwarz:
     `schwarz_deriv_le_radius_ratio` and `schwarz_eq_identity_of_eq_radius`:
     if `h : ball 0 r → ball 0 R` is holomorphic, `h 0 = 0`, `h' 0 = 1`, then `r ≤ R`;
     if `r = R`, then `h = id`.
     Proofs are direct applications of `Complex.norm_deriv_le_div_of_mapsTo_ball` and
     `Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div`.
2. **Square-root / nonvanishing trick.**
   * Bridge `SimplyConnectedSpace Y` to `IsSimplyConnected (univ : Set Y)` (via the
     subtype homeomorphism), so `Complex.exists_continuousOn_pow_eq` applies to functions on
     `Y`.
   * Upgrade a continuous root `h` with `h ^ 2 = f` and `f` nonvanishing to a holomorphic
     root on an open set (`h = f / h`).  This is the exact pattern already visible in
     `RiemannMapping.exists_injective_not_dense_image_deriv_ne_zero`.
   * Package the standard normalization: from a simply connected planar domain
     `U ⊊ ℂ` and a point `a ∉ U` one can produce an injective holomorphic map into a
     bounded ball (using `Complex.exists_mapsTo_unitBall_injOn_deriv_ne_zero` plus a disk
     automorphism and scaling); record the derivative at the basepoint explicitly.
3. **Hurwitz theorem via `TendstoLocallyUniformlyOn.logDeriv_tendsto`.**
   * State and prove: if `f_n : U → ℂ` are injective holomorphic and `f_n → f` locally
     uniformly on a connected open `U`, and `f` is nonconstant (e.g. `f'(z₀) ≠ 0`), then
     `f` is injective.  For Riemann-surface domains it suffices to prove the planar
     version on chart balls and transfer by charts.
   * Minimal proof route (no general Rouché needed): suppose `f(a) = f(b)` with `a ≠ b`.
     Set `h_n(z) = f_n(z) - f_n(b)` and `h(z) = f(z) - f(b)`.  Choose `r > 0` so that
     `b ∉ closedBall a r` and `h` has no zeros on `closedBall a r \ {a}`.  Injectivity
     makes `h_n` nonzero on `closedBall a r` for all large `n` (indeed for all `n`),
     so by Cauchy's theorem `(2πi)⁻¹ ∮_{|z-a|=r} h_n'/h_n = 0`.  By
     `TendstoLocallyUniformlyOn.logDeriv_tendsto` this integral tends to
     `(2πi)⁻¹ ∮_{|z-a|=r} h'/h`, which equals the zero order `m ≥ 1` of `h` at `a`
     (write `h(z) = (z-a)^m g(z)` with `g` nonvanishing).  Contradiction.
   * This reuses `Mathlib/Analysis/Complex/LocallyUniformLimit.lean` and the existing
     Cauchy circle-integral API; only the small zero-count identity needs a new lemma.
4. **Koebe growth theorem.**
   * Target statement (enough for the plan):
     for univalent `h : ball 0 1 → ℂ` with `h 0 = 0` and `h' 0 = 1`,
     `‖h z‖ ≤ ‖z‖ / (1 - ‖z‖)^2`.
   * Proof route: the area theorem/Gronwall inequality for the exterior map
     `w ↦ 1/h(1/w) = w + b_0 + b_1/w + ...` gives `∑ n ‖b_n‖^2 ≤ 1`, in particular the
     Bieberbach bound `‖a_2‖ ≤ 2`; then use the Koebe transform
     `g_z(w) = (h((z+w)/(1+conj z w)) - h z)/((1-‖z‖^2) h'(z))`
     (univalent normalized on the unit disk) and apply the bound to its second
     coefficient to obtain the growth estimate.  The area computation uses only planar
     Lebesgue measure and power-series coefficients; it is not present in Mathlib and is
     the largest single analytic estimate in Part 2.
   * Only the growth bound on univalent maps from a disk is needed; do not aim for the
     full Bieberbach conjecture or Koebe 1/4 theorem.
5. **Normal-family theorem on non-compact manifolds.**
   * State: a family `F ⊆ (X → ℂ)` of holomorphic functions locally uniformly bounded on a
     complex manifold `X` has a sequence converging locally uniformly to a holomorphic
     function.
   * Proof using existing assets: take the countable chart-disk cover from
     `exists_countable_chartDisk_cover`; on each disk and each radius choose compact
     convex subdisks, use `CechMontel.isCompact_closure_restrict_bddHolo_of_compact` to
     extract convergent subsequences, and diagonalize over a countable nested exhaustion
     of compacts.  The limit is analytic by
     `CechMontel.analyticOn_of_tendstoLocallyUniformlyOn`; derivative convergence is
     `Mathlib.Analysis.Complex.LocallyUniformLimit.TendstoLocallyUniformlyOn.deriv`.
   * Variants needed for Part 2: a version for sequences with locally bounded norms on
     `Y`, and a version on a bounded planar domain `U ⊆ ℂ` used in the Case 1/2
     surjectivity arguments.
   * This package is new infrastructure; `CechMontel` currently packages scalar Montel
     compactness but not subsequence extraction on a non-compact base.

### 2.2 Package B: exhaustion and barriers

Suggested module: `NoncompactExhaustion.lean` (can import `UniversalCover`, `GreenPotential`,
`GreenFunction`).

1. **Countable disk cover.**  Reuse `exists_countable_chartDisk_cover` on `Y` (it needs
   `[SecondCountableTopology Y]`; the universal cover gets this from
   `UniversalCoverConstruction.carrierSecondCountable`).
2. **Nested connected disk unions.**  Fix a basepoint `p₀`.  Choose a finite connected union
   `U_n` of cover disks containing `closure Ω_{n-1} ∪ D_n` (connect new disks to the old
   union by chains of overlapping chart disks; use connectedness of `Y`).  Define `Ω_n` by
   adjoining to `U_n` all relatively compact connected components of `Y \ U_n`.  Prove:
   * each `Ω_n` is open, connected/preconnected, relatively compact, and nested;
   * `⋃_n Ω_n = Y`;
   * `Ω_0` contains a chosen chart disk `perronChartDisk p₀ r₀` around `p₀`.
3. **Simply connectedness of `Ω_n`.**  This is the topological core.  There is no existing
   theorem.  Planned route: use the path-partition/chart-disk homotopy machinery already in
   `UniversalCover.lean` (or direct loop contraction in local charts) to show every loop in
   `Ω_n` is nullhomotopic in `Ω_n`, by taking a finite tree of overlapping chart disks
   defining the connected part of `Ω_n` and contracting along the tree while the filled
   holes are included.  State the lemma as
   `exists_exhaustion_simplyConnected_chartDisks` with a proof-friendly formulation using
   `SimplyConnectedSpace Ω_n`.  If this lemma proves difficult, isolate it immediately: it
   is the only place Part 2 needs topology beyond `UniversalCover.lean`.
4. **Frontier barriers.**  For every `ζ ∈ frontier Ω_n`, choose a cover disk `D_k` whose
   boundary circle passes through `ζ` on the exterior/unbounded side and construct an
   explicit local logarithmic exterior-disk barrier using the canonical chart coordinate
   and `log ‖z - c‖ / R` (the same sign convention as `poleHarm`/`GreenPotential`).
   Assemble a global continuous barrier supported in `closure Ω_n` with `b ζ = 0` and
   `b ≤ 0` on `closure Ω_n`.
5. **Green-family nonemptiness and `GreenFamilyLowerPoleBound` (new, explicit).**
   Fix `0 < r₀ < r₁ ≤ 1` with `perronChartDisk p₀ r₁ ⊆ Ω`; write `D_j =
   perronChartDisk p₀ r_j` and `A = Ω ∖ closure D₀`.  Solve the bounded Perron Dirichlet
   problem on `A` with boundary value `1` on `∂D₀` and `0` on `∂Ω` (the constant
   sub/supersolutions make the Perron family nonempty), obtaining a harmonic
   `ω : A → [0,1]`.  By the strong maximum principle on the connected component of `A`
   containing `∂D₁`, `M := sup_{∂D₁} ω < 1`.  Put `L = log(r₁/r₀) > 0`,
   `C = 2L/(1-M)`, and choose `K` with `C M < K < C - L`; define
   `u₀ = log(‖e₀ - e₀p₀‖/r₁) - K` on `closure D₀ \ {p₀}`,
   `u₀ = max(log(‖e₀ - e₀p₀‖/r₁) - K, -C ω)` on `D₁ \ closure D₀`, and
   `u₀ = -C ω` on `Ω \ D₁`.  Near `∂D₀` (and in particular near `p₀`) this has
   `u₀ - log‖e₀ - e₀p₀‖ = -log r₁ - K`, giving a `GreenFamilyLowerPoleBound`; near
   `∂D₁` it equals `-C ω` so it is subharmonic across the gluing boundary; and `u₀ < 0`
   on `Ω \ {p₀}`.  Thus `u₀ ∈ GreenFamily Ω p₀ r₀` and supplies the hypothesis needed by
   `exists_global_uniformizer`.
   Existing ingredients: `SubharmonicOnPlanar.le_of_frontier`,
   `poissonModifySurface_subharmonicOnCharts`, `GreenFamily.max_mem`,
   `GreenFamily.poissonModify_mem`, `greenFunction_harmonicOn`,
   `perron_harmonicOn`.  **Acceptance criterion:** construct
   `GreenFamilyLowerPoleBound Ω_n p₀ r₀` (not merely `Nonempty`) for every `n`.
6. **Barrier decay via the maximum principle (interface repair).**  Once a member `u₀`
   with the logarithmic pole is available, do **not** put `c * b` into `GreenFamily`.
   For a continuous local barrier `b ≤ 0` near a frontier point `ζ ∈ ∂Ω_n` with
   `b ζ = 0` on a small neighborhood `U ∩ closure Ω_n` avoiding `p₀`, use that
   `G_{Ω_n}` is bounded on `U ∩ Ω_n`; choose `c > 0` large so `-c * b` dominates the
   boundary values of `G_{Ω_n}` on `∂(U ∩ Ω_n) ∩ Ω_n` and apply the maximum principle on
   `U ∩ Ω_n` to get `G_{Ω_n} ≤ -c * b` there.  As `b → 0` at `ζ`, this gives
   `G_{Ω_n} → 0` at the frontier, hence `‖Φ‖ → 1`.  Add a theorem
   `tendsto_greenFunction_zero_of_frontier_barrier` with these satisfiable hypotheses and
   use it to feed `isProperMap_uniformizer_of_boundary`.

### 2.3 Package C: exhaustion uniformizers and radii

Suggested module: `NoncompactUniformization.lean`.

1. For each `Ω_n`, apply `GreenFunction.exists_global_uniformizer` (with `Ω = Ω_n`,
   `p₀ ∈ Ω_0`, a fixed small chart radius `r₀` around `p₀`, and `[SimplyConnectedSpace Ω_n]`)
   to obtain the global uniformizer `Φ_n`.
2. Use `uniformizer_maps_ball` and the barrier decay plus
   `isProperMap_uniformizer_of_boundary` to get properness; then
   `uniformizer_injective_and_holomorphic_inverse_of_green` gives a biholomorphism
   `Φ_n : Ω_n ≃ B(0,1)` (as a homeomorphism with holomorphic inverse) with
   `Φ_n(p₀) = 0` and nonzero derivative `d_n = deriv (Φ_n ∘ e₀⁻¹)(c₀)`.
   Normalize `f_n = Φ_n / d_n` (as a complex scalar on the target); then
   `f_n : Ω_n ≃ B(0,R_n)` with `f_n(p₀) = 0`, `(f_n ∘ e₀⁻¹)'(c₀) = 1`, and
   `R_n = 1 / ‖d_n‖`.  Record the chart derivatives carefully:
   `deriv (f_n ∘ e₀⁻¹) c₀ = 1` in the canonical coordinate at `p₀`.
3. For `m ≤ n`, `g_{m,n} = f_n ∘ f_m⁻¹ : B(0,R_m) → B(0,R_n)` has
   `g(0) = 0` and `g'(0) = 1`.  Apply the Schwarz wrapper from §2.1 to get
   `R_m ≤ R_n`; `(R_n)` is monotone nondecreasing and has a limit `R ∈ (0,∞]`.
4. Note for the record: the derivative normalization requires a source coordinate chart
   and a destination scaling; make these explicit in the module to avoid sign/coordinate
   mistakes.

### 2.4 Package D: the two cases

1. **Case `sup R_n = R < ∞` (disk case).**
   * On every `Ω_m`, `‖f_n‖ ≤ R` for all `n ≥ m` (since `f_n(Ω_n) ⊆ B(0,R_n) ⊆ B(0,R)`),
     and the finitely many initial terms are bounded on `closure Ω_m`; so the family is
     locally uniformly bounded.  Apply the normal-family theorem of §2.1 to extract a
     subsequence converging locally uniformly on `Y` to `f : Y → B(0,R)`.
   * Derivative convergence (`TendstoLocallyUniformlyOn.deriv`) gives
     `f(p₀) = 0` and `(f ∘ e₀⁻¹)'(c₀) = 1`.
   * Hurwitz (§2.1) gives injectivity of `f`.
   * Surjectivity `f(Y) = B(0,R)`: the recommended minimal route is the standard
     square-root/extremality argument: if `a ∈ B(0,R) \ f(Y)`, compose with a disk
     automorphism sending `a` to `0`, take a holomorphic square root on the simply
     connected `Y` (`Complex.exists_continuousOn_pow_eq` + holomorphy upgrade), compose
     with a disk automorphism and rescale to derivative `1`.  This produces an injective
     holomorphic `F : Y → B(0,R')` with `F(p₀)=0`, `F'(p₀)=1`, and `R' < R` (strictly,
     because the square-root/automorphism construction increases the derivative in the
     unit-disk normalization); comparing `F` with `f_m` via Schwarz gives `R_m ≤ R'` for
     all `m`, hence `R ≤ R' < R`, contradiction.
     This avoids needing a separately proved Riemann mapping theorem for `f(Y)`.  If the
     alternative route via `GreenFunction` on `f(Y)` is preferred, note that it needs
     `GreenFamily.Nonempty` and barriers for the arbitrary planar domain `f(Y)` (an
     additional regularity assumption), so it is not the minimal plan.
   * Conclude `f : Y ≃ B(0,R) ≃ B(0,1)` (scale by `1/R`) with holomorphic inverse.  The
     inverse is holomorphic because an injective holomorphic map between Riemann surfaces
     is locally biholomorphic by the inverse function theorem and the local inverses glue
     (use `mdifferentiableAt_inv_of_regular` / the local-homeomorphism API in
     `DegreeOneHolo.lean`; a small general lemma `mdifferentiable_inv_of_injective_holo`
     is needed and reusable).
2. **Case `R_n → ∞` (plane case).**
   * Fix `m`.  The maps `φ_n = f_n ∘ f_m⁻¹ : B(0,R_m) → ℂ` are univalent with
     `φ_n(0)=0`, `φ_n'(0)=1`.  Rescale to the unit disk and apply Koebe growth (§2.1) to
     bound `‖φ_n(w)‖` on every compact `K ⊂ B(0,R_m)` independently of `n`.  Pull back by
     `f_m` to get local boundedness of `{f_n}` on every compact subset of `Y`.
   * Apply the normal-family theorem to extract a locally uniform limit
     `f : Y → ℂ`; derivative convergence gives `f(p₀)=0`, `f'(p₀)=1`; Hurwitz gives
     injectivity.
   * Surjectivity `f(Y) = ℂ`: if `a ∉ f(Y)`, translate `z ↦ z - a` so `0` is omitted.
     On the simply connected open planar domain `f(Y)` (or directly on `Y`), the
     nonvanishing square root `√(f(z)-a)` maps into a bounded disk, and a disk
     automorphism/rescaling + derivative normalization gives an injective map
     `Y → B(0,ρ)` with derivative `1` at `p₀`.  Comparing with `f_m` by Schwarz gives
     `R_m ≤ ρ` for all `m`, contradicting `R_m → ∞`.  The existing
     `Complex.exists_mapsTo_unitBall_injOn_deriv_ne_zero` is directly applicable to the
     open simply connected planar domain `f(Y) - a`; only the final automorphism/scaling
     normalization is new.
3. **Assembly.**  Combine the two cases into `noncompact_uniformization` (§0).  In the
   disk case, also record the radius `R = sup R_n` if useful for later normalization.

## 3. Part 3: quotient uniformization (after Part 2)

Suggested module: `QuotientUniformization.lean` (later).

* Given compact connected Riemann surface `X`, take the universal cover
  `U := pathUniversalCover` from `UniversalCover.lean`.  If `U.space` is compact, Part 1
  gives `U.space ≃ₜ OnePoint ℂ`; otherwise Part 2 gives `U.space ≃ₜ 𝔻` or `ℂ`.
* The deck group `Covering.DeckTransformationGroup U` acts freely and properly
  discontinuously; quotienting the model by the deck group yields `ℂ/Λ` and `ℍ/Γ`
  classifications.  Existing API: `IsCoveringMap`, `deck`, `proj_smul`, quotient topology
  and `UniversalCover` instance fields; missing: proper-discontinuous action packaging,
  quotient complex-manifold structure, and the classification of discrete subgroups of
  `Aut(𝔻)`/`Aut(ℂ)`.
* This part is out of scope until the noncompact theorem and the disk/plane classification
  are green.

## 4. Suggested module order and acceptance criteria

1. **`PlanarSchwarzKoebe.lean`** (or split into `SchwarzTools.lean` and `KoebeGrowth.lean`):
   disk automorphisms, Schwarz wrappers, square-root holomorphy, Rouché/zero-counting,
   Hurwitz, Koebe growth.  Build and verify independently; no manifold theory needed except
   optional transfer of Hurwitz to chart balls.
2. **`NormalFamilies.lean`**: diagonal Montel subsequence theorem on a countable
   chart-disk cover, locally uniform limit analytic and derivative convergence.  Verify
   against `CechMontel.isCompact_closure_restrict_bddHolo_of_compact` and `BddHolo`.
3. **`NoncompactExhaustion.lean`**: countable cover, nested filled disk unions,
   simply-connectedness lemma, exterior barriers, `GreenFamily.Nonempty` for the domains,
   and a corrected usable barrier/decay lemma.
4. **`NoncompactUniformization.lean`**: uniformizers on `Ω_n`, normalized radii, Schwarz
   monotonicity, Hurwitz/Montel limits, disk/plane dichotomy, final
   `noncompact_uniformization`.
5. **`QuotientUniformization.lean`**: only after steps 1–4.

Acceptance tests:
* no `sorry`, `admit`, new axioms, `opaque`, `unsafe`, `implemented_by`, or `native_decide`;
* targeted module builds under the two-minute limit (`cd lean && timeout 115 lake build
  Reserve.RiemannSurface.<Module>`), no tree-wide build without permission;
* `#print axioms` on `noncompact_uniformization` and the barrier/exhaustion lemmas reports
  only `propext`, `Classical.choice`, `Quot.sound`;
* keep `Uniformization.md`, `PLAN.md`, and this note aligned as packages land.

## 5. Risk register

* **Highest risk:** `SimplyConnectedSpace Ω_n` for the filled disk-union exhaustion.  The
  lemma is mathematical standard but not present in Mathlib; formalize it as early as
  possible, before investing in the analytic packages, because a change in the exhaustion
  design propagates to barriers.
* **Second risk:** `GreenFamily.Nonempty`/`GreenFamilyLowerPoleBound` and the barrier
  interface.  The Green family has been patched to its one-sided pole bound (the old
  two-sided bound made large-domain families empty), and the remaining work is the
  explicit construction in B.5 and the maximum-principle barrier comparison in B.6.
  The old `tendsto_greenFunction_zero_of_barrier` hypothesis `c * b ∈ GreenFamily` should
  not be used; replace it by the comparison lemma above.
* **Third risk:** Rouché/Hurwitz and the Koebe area estimate.  Both are new planar
  analysis; isolate them in Package A so they can be checked independently of the
  manifold/exhaustion work.
* **Circularity trap:** do not use the Riemann Mapping Theorem or Green uniformization for
  an arbitrary planar domain `f(Y)` in the Case 1 surjectivity proof unless that domain's
  Green-family nonemptiness/regularity is separately proved.  The square-root/extremality
  argument avoids this circularity.
* **Asset naming:** `Mathlib/Analysis/Complex/RiemannMapping.lean` is only a partial
  development; do not cite it as the full Riemann Mapping Theorem.

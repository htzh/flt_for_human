# Hodge theory on compact Riemann surfaces

This note records the revised plan for Hodge theory after the analytic Serre/genus equality
and after Part 1 of uniformization.  It supersedes the earlier harmonic-form blueprint.  The
current strategy avoids the fundamental-domain (FD) Petersson pairing for now:
Uniformization Part 2 turned out to be difficult with the current infrastructure and is
deferred, so the positivity pairing is built directly from the existing cell dissection on the
algebraic place surface and unfolded to the period frame using `RadialLoop` and
`ReciprocityRaw`.  Combined with the analytic Serre-duality dimension count and the
`2g_alg`-loop Riemann frame, this gives the full holomorphic Hodge decomposition and
period-map bijection for every compact connected Riemann surface of arbitrary genus without
uniformization Part 2.

The FD-based Petersson pairing on a compact Dirichlet polygon `F ⊂ 𝔻` (or the torus
parallelogram) is retained as an eventual alternative if general analytic uniformization is
finished one day; it is not on the critical path.

For modular curves `X = X_H(N)`, the weight-2 specialization identifies holomorphic `1`-forms
with weight-2 cusp forms `S₂(Γ_H)` via the map `f(τ) ↦ (2πi)⁻¹ f(τ) dτ`; the general
`1`-form Hodge theorem then specializes directly to weight `2`, sealing the period-lattice and
Abel–Jacobi bridge.  For higher weights `k ≥ 3`, the cell-dissection pairing is not needed to
recover the Petersson pairing: `PeterssonCoset.pair` is already proved for arbitrary weight `k`
on `ℍ`.  The higher-genus algebraic/geometric statements (pluricanonical bundles
`Ω^{⊗m}`, projective embeddings, basepoint-freeness via `deg D ≥ 2g`, and Sturm vanishing)
are packaged through `HoloLineBundle` in `PlaceLineBundles.lean`.

The purpose of this revision is twofold:

* record exactly which Petersson, fundamental-domain, boundary-integral, Riemann-bilinear, and
  cell-dissection assets are already in the tracked tree, and how far each one can be reused;
* distinguish the current cell-dissection route from the deferred uniformization/FD route, and
  correct the earlier identities where needed.

## 0. Status and prerequisites

The analytic Serre-duality assembly in `SerreDuality.md` is complete and lives in
`lean/FLTForHuman/RiemannSurface/` (`HoloOneForm`, `CechDolbeaultLocal`, `PlanarWeyl`,
`AnalyticSerreDuality`).  It gives the unconditional genus equality
`analyticGenus X = AlgebraicCurve.genus ℂ (MeroField X)` and
`finrank H⁰(X, Ω¹_X) = g_alg` for every chart-disk cover.  The exact dimension of holomorphic
`1`-forms is therefore no longer a Hodge obstacle.

The uniformization programme is complete through Part 1: `UniversalCover.lean` constructs the
universal cover, `RiemannSphere.lean` supplies the complex atlas on `OnePoint ℂ`, and
`Uniformization.exists_homeomorph_onePoint` proves the compact genus-zero classification
`X ≃ₜ OnePoint ℂ`.  Part 2 (non-compact exhaustion and the disk/plane dichotomy) and the
quotient/deck-group packaging are **deferred**; `PLAN.md` §3–§4 is the current status index.
`UniformizationPart2.md` retains the detailed deferred plan and asset inventory.

Consequently the compact Dirichlet fundamental polygon

```text
F ⊂ 𝔻,   X ≅ Γ \ 𝔻  (g ≥ 2),      or      X ≅ ℂ / Λ  (g = 1)
```

needed by the geometric Petersson layer is not available now and is not awaited.  The
algebraic place-surface model `Place ℂ (MeroField X)` of `X` is available through
`RiemannSurface.MeroFieldBridge.toPlaceHomeomorph`, and its cell dissection and reciprocity
machinery (§2.3) gives the primary unblocked cell-sum route to a positive-definite Hermitian
form and the period-map bijection (§1.5 and §4.1).

## 1. The period-frame strategy, with the identities corrected

The identities below are the common algebraic core of both routes.  In the current
cell-dissection route, the role of the compact Dirichlet polygon `F` is played by the cell
decomposition `𝒞` and its radial boundary loops; the area integral is rewritten along those
loops by `Complex.integral_radial_loop_eq_two_mul_I_mul_setIntegral`, and the side-pairing
unfolding is supplied by `ReciprocityRaw`.  In the deferred uniformization route, `F` is the
compact Dirichlet polygon (or torus parallelogram) supplied by uniformization.

For later reference, if `F` is available and `ω_j = f_j dz` on the cover, define

```text
⟨ω₁, ω₂⟩_F := (i / 2) ∫_F ω₁ ∧ \overline{ω₂}
            = ∫_F f₁ \overline{f₂} dx dy.
```

This is the generalized Petersson pairing on `H^{1,0}(X)`.  Because `F` is compact inside the
cover, there are no cusps and no growth conditions; positivity is immediate:

```text
ω ≠ 0  ⟹  ⟨ω, ω⟩_F = ∫_F |f|² dx dy > 0.
```

### 1.1 Riemann bilinear identities: the conjugation matters

On the simply connected cover, a holomorphic `1`-form `ω_j` has a global holomorphic primitive
`F_j` with `dF_j = ω_j`, and its period character is
`per(ω_j) ∈ Hom(Γ, ℂ)`, characterized by
`F_j(γ z) = F_j(z) + per(ω_j)(γ)` for `γ ∈ Γ`.  On a compact fundamental polygon, Stokes gives

```text
∫_{∂F} F₁ ω₂ = ∫_F d(F₁ ω₂) = ∫_F ω₁ ∧ ω₂,
∫_{∂F} F₁ \overline{ω₂} = ∫_F d(F₁ \overline{ω₂}) = ∫_F ω₁ ∧ \overline{ω₂}.
```

The boundary side pairings turn these boundary integrals into the combinatorial intersection
pairing `J` on `Hom(Γ, ℂ)` (or on the frame of `2g` loops; see §2.3).  With a consistent
orientation convention, the two identities are therefore

```text
J(per ω₁, per ω₂)                     = ∫_F ω₁ ∧ ω₂ = 0,
J(per ω₁, \overline{per ω₂})           = ∫_F ω₁ ∧ \overline{ω₂}
                                       = -2i ⟨ω₁, ω₂⟩_F     (up to a fixed nonzero constant).
```

The proposed blueprint wrote the second identity with `ω₂` rather than `\overline{ω₂}` and
concluded that `J(per(ω₁), \overline{per(ω₂)}) = 0`.  That is the wrong identity: the
holomorphic–holomorphic intersection vanishes, while the holomorphic–antiholomorphic
intersection is exactly the positive Petersson pairing (up to a nonzero constant).  This
correction is what makes the positivity argument work.

### 1.2 Injectivity of the period map

Consider

```text
Φ : H^{1,0}(X) ⊕ \overline{H^{1,0}(X)}  ⟶  Hom(Γ, ℂ),
    (ω₁, ω₂) ↦ per(ω₁) + \overline{per(ω₂)}.
```

Suppose `per(ω₁) + \overline{per(ω₂)} = 0`.  Conjugating gives
`\overline{per(ω₁)} = -per(ω₂)`.  Hence

```text
J(per ω₁, \overline{per ω₁})
  = -J(per ω₁, per ω₂)
  = 0,
```

using the holomorphic–holomorphic vanishing.  On the other hand the corrected bilinear identity
identifies the same expression with a nonzero multiple of `⟨ω₁, ω₁⟩_F`, so positivity forces
`ω₁ = 0`.  Then `per(ω₂) = 0`, and the identity applied to `ω₂` gives
`⟨ω₂, ω₂⟩_F = 0`, so `ω₂ = 0`.

The proposed line `J(per ω₁, per ω₁) = ⟨ω₁, ω₁⟩` is not correct: for holomorphic periods
`J(per ω₁, per ω₁) = 0`; the positive term is `J(per ω₁, \overline{per ω₁})`.  The overall
three-line strategy survives, with this correction.

### 1.3 Dimension matching

Serre duality supplies

```text
dim_ℂ H^{1,0}(X) = g_alg.
```

To turn injectivity into bijectivity one needs

```text
dim_ℂ Hom(Γ, ℂ) = 2 g_top = 2 g_alg,
```

or equivalently the corresponding rank statement for the `2g`-loop period frame used in place
of `Hom(Γ, ℂ)`.

There are two relevant routes in the current tree.

1. **Cell dissection route (already largely present).**  `exists_cellDissection` on
   `Place ℂ (MeroField X)` produces a finite cell decomposition with the Euler count

   ```text
   #V - #E + #C = 2 - 2 * dim_ℂ regularDifferentials
                = 2 - 2 * g_alg,
   ```

   and `toPlaceHomeomorph : X ≃ₜ Place ℂ (MeroField X)` transports the cell decomposition to
   `X`.  What remains is the standard surface/CW-homology step that the first Betti number of a
   compact connected orientable surface is `2 - χ` (equivalently, that the relevant tree/cotree
   cycles give a basis of `H₁`), plus the identification with `Hom(Γ, ℂ)`.  This is a
   topological bookkeeping task, not a new analytic theorem.

2. **Riemann–Hurwitz route.**  The algebraic Hurwitz formula is available:
   `AlgebraicCurve.two_mul_genus_sub_two_eq_of_degree_canonical` and
   `AlgebraicCurve.finsum_ramificationIndexAlong_sub_one_eq`.  However, to deduce
   `g_top = g_alg` from it one must still lift a triangulation of `ℙ¹` along a nonconstant
   `f : X → ℙ¹` and count vertices/edges/faces of the resulting triangulation of `X` using
   ramification indices.  That triangulation-lift work is not in the tree, and it duplicates
   what the existing cell dissection already supplies.  It should not be treated as a single
   already-available check.

A further simplification worth recording: the existing `RiemannFrameData` (§2.3) already gives
`2g_alg` explicit loops (with `g_alg = dim H^{1,0}`) and their period functionals.  If
injectivity is proved against these `2g_alg` frame periods rather than against all of
`Hom(Γ, ℂ)`, the target has dimension `2g_alg` already from `frame.hg`; no separate
`g_top = g_alg` computation is needed for the holomorphic period-map bijection.  The
`H₁`-generation statement is only needed later, for the de Rham comparison of arbitrary smooth
closed `1`-forms.

### 1.4 From holomorphic Hodge to smooth de Rham

Once `Φ` is bijective, for a smooth closed `1`-form `α` on `X` one chooses `ω₁`, `ω₂` with

```text
per(α) = per(ω₁) + \overline{per(ω₂)},
```

and then `β = α - ω₁ - \overline{ω₂}` is closed with zero periods.  Integrating `β` from a
basepoint produces `f` with `df = β`, hence

```text
α = ω₁ + \overline{ω₂} + df.
```

This avoids harmonic representatives, but it still needs a global smooth `1`-form/`2`-form
complex, global integration, the period map on smooth closed forms, and the argument that a
closed form with zero periods on every loop is exact.  Those layers are absent from
`FLTForHuman` (see §3.5).  Thus the revised route removes the Hodge star, harmonic forms,
global Weyl/elliptic regularity, and the Poisson-equation existence step; it does **not** remove
the global smooth-forms/de Rham infrastructure if the final de Rham statement is required.

### 1.5 Current route: cell-dissection positivity pairing

The current positivity construction does **not** wait for uniformization Part 2.  On
`Place ℂ (MeroField X)`, let `𝒞` be a `CellDissection`; it supplies compact radial cells
`C.R.K` with charts `C.ζ`, a finite cover, and side pairings.  For holomorphic `1`-forms
`ω₁`, `ω₂` (with chart coefficients `f₁`, `f₂` in each cell), define the cell-sum pairing

```text
⟨ω₁, ω₂⟩_𝒞 := ∑_{C} ∫_{C.R.K} f₁ \overline{f₂} dx dy.
```

Equivalently, the cell integral can be rewritten as a boundary integral along `C.R.loop`
using the already-landed polar Green/radial-loop identity
`Complex.integral_radial_loop_eq_two_mul_I_mul_setIntegral` (`CellDissection/RadialLoop.lean`).
Since the cells cover `X` and overlaps are contained in the common edges (measure zero), this
finite sum is positive-definite: it vanishes only if the coefficient vanishes on every cell
interior, and the identity theorem then forces the form to vanish.  This is the general
`1`-form analogue of the modular `pair_self_eq_lintegral` / `eq_zero_of_pair_self_eq_zero`
proof, and it works directly on global holomorphic `1`-forms
(`H⁰(X, Ω¹_X)` / `regularDifferentials ℂ F`).

Unfolding the shared edges with `exists_polygonWord` and `exists_tree_cotree` (and the edge
calculus already used in `ReciprocityRaw.lean`) relates `⟨·,·⟩_𝒞` to the period pairing of the
`2g_alg` loops of `exists_riemannFrameData`:

```text
J_frame(per ω₁, per ω₂)                     = 0                  (already `RiemannFrameData.isotropic`),
J_frame(per ω₁, \overline{per ω₂})           = c ⟨ω₁, ω₂⟩_𝒞     (the new conjugate/Petersson identity).
```

The injectivity argument of §1.2 then works against the frame periods, whose target dimension is
already `2g_alg = 2 * dim H^{1,0}` by `frame.hg`; the `g_top = g_alg` step is not needed for
this holomorphic period-map bijection.  The concrete deliverable is a positive-definite
Hermitian form on global holomorphic `1`-forms (`H⁰(X, Ω¹_X)` / `regularDifferentials ℂ F`),
with the fixed-cover `HoloOneForm 𝒟` version exposed through a planned
`SurfaceHermitianForm (HoloOneForm 𝒟)` interface (no declaration of that name exists in the
tree yet), together with the holomorphic period-map bijection.  Transporting the cell chart
coefficients to the fixed `ChartDiskCover` cocycle model is part of that interface work; the
cell dissection and the chart cover are different data.

When uniformization Part 2 and the quotient packaging eventually supply `F ⊂ 𝔻`, the two
pairings agree automatically: both equal the same frame-period form on the `2g_alg` loops (or
one can compare them by subdividing the polygon along the existing cell decomposition).  The
uniformization/FD route is therefore retained as an eventual compatibility and geometric
interpretation, not as a prerequisite.  The remaining work on the current cell route is the
cell-coefficient transport to `HoloOneForm 𝒟`, the measure-zero overlap/positivity argument,
and the frame-period unfolding; no new uniformization, PDE, or harmonic-form analysis is
involved.

### 1.6 Specialization to modular curves (weight 2)

For `X = X_H(N)`, the holomorphic `1`-forms on `X_H(N)` are identified with the weight-2
cusp forms `S₂(Γ_H)` via the classical dictionary

```text
f(τ) ↦ (2πi)⁻¹ f(τ) dτ.
```

The general compact-Riemann-surface Hodge decomposition of §1.5 specializes directly along this
identification to weight `2` on `X_H(N)`.  In particular the period-lattice and Abel–Jacobi
bridge for `X_H(N)` is obtained by transporting the general `1`-form statement, without
building a separate modular fundamental-domain pairing.  The modular `PeterssonCoset` and
`RiemannBilinear` assets remain useful as concrete models and sanity checks, but they are not
the source of the general positivity theorem.

### 1.7 Higher weights and higher-genus geometry

For weights `k ≥ 3`, the cell-dissection pairing is not used to recover the Petersson
pairing: `CuspForm.PeterssonCoset.pair` is already available for arbitrary weight `k` on
`ℍ`, with its Hermitian laws, positivity (`pair_self_eq_lintegral`,
`eq_zero_of_pair_self_eq_zero`), and slash/equivariance properties.

The higher-genus algebraic/geometric statements are already packaged through `HoloLineBundle`
in `lean/FLTForHuman/RiemannSurface/PlaceLineBundles.lean`:

* `ofDivisor`, `ofDivisorH0Equiv`, and `finrank_H0_ofDivisor` identify `H⁰(Place ℂ F, O(D))`
  with the Riemann–Roch space `L(D)`;
* `riemannRoch_ofDivisor` and `isBasepointFree_ofDivisor_of_deg_ge` give Riemann–Roch and
  basepoint-freeness of `O(D)` from `deg D ≥ 2g`;
* `HoloLineBundle.pow`, `zpow`, `dual`, and `tensor` supply the pluricanonical line bundles
  `Ω^{⊗m}` and their section spaces;
* `sturm_vanishing` and `sturm_vanishing_of_nonneg` give Sturm vanishing on a compact Riemann
  surface `X`.

These inputs cover the higher-genus geometric layer without requiring the cell-dissection
pairing or uniformization Part 2.

## 2. Existing assets relevant to the current plan

The declarations below are in tracked files.  The point of the inventory is to distinguish
assets that can be imported or adapted directly from assets that are only proof templates
because they are specialized to the modular fundamental domain or to the algebraic place model.

### 2.1 Analytic genus, Serre duality, and uniformization

* `lean/FLTForHuman/RiemannSurface/AnalyticSerreDuality.lean` —
  `analyticGenus_eq_genus`, `finrank_holoOneForm_eq_genus` (for every `ChartDiskCover`),
  `finrank_cechH1_le_genus`.
* `lean/FLTForHuman/RiemannSurface/HoloOneForm.lean` — `HoloOneForm` and
  `HoloOneForm.finrank_le_genus`; this is the chart-cocycle model of `H^{1,0}` whose dimension
  is now known to be `g_alg`.
* `lean/FLTForHuman/RiemannSurface/MeroFieldBridge.lean` —
  `toPlaceHomeomorph : X ≃ₜ Place ℂ (MeroField X)`, `ramificationIndex_eq_one`; the
  analytic-to-algebraic comparison is complete.
* `lean/Reserve/RiemannSurface/UniversalCover.lean` — `exists_universalCover` and the covering
  map/atlas/simple-connectivity theorems.
* `lean/Reserve/RiemannSurface/Uniformization.lean` —
  `exists_homeomorph_onePoint`; `RiemannSphere.lean` supplies the atlas on `OnePoint ℂ`.
  This closes only Part 1 (genus zero).  The compact Dirichlet polygon for `g ≥ 2` and the
  torus quotient `ℂ / Λ` for `g = 1` belong to the deferred Part 2/quotient work
  (`PLAN.md` §3–§4 and `UniformizationPart2.md`); they are no longer prerequisites for the
  holomorphic Hodge theorem.

### 2.2 Modular Petersson and fundamental-domain assets

These are the existing “FundamentalDomain / Petersson” proofs.  They are reusable *proof
patterns* for the deferred fundamental-domain route and for the weight-2/weight-`k` modular
theory, but they are modular-curve specific.

* `lean/FLTForHuman/ModularForms/Analytic/PeterssonCoset.lean` — the closest thing to a
  generic Petersson pairing already in the tree:
  * `dens k H x = ‖H x‖² * x.im^k`, `Nice Λ k H` (continuous, bounded density, invariant
    under `Λ`);
  * `pair Λ k F G = ∫_𝒟 cosum Λ 1 (petersson k F G)` over the modular fundamental domain
    `𝒟`;
  * `pair_slash`, `pair_conj_symm`, `pair_smul_left`, `pair_smul_right`, `pair_sum_left`,
    `pair_sum_right`, `pair_eq_relIndex_mul`, `unfold_sum`, `integral_cosum_pair`;
  * `pair_self_eq_lintegral`, `eq_zero_of_pair_self_eq_zero` (positive definiteness via the
    nonnegative density and the tiling identity).
  It is specialized to `ℍ`, `SL₂(ℤ)` cosets, weights `k`, and the fixed modular domain `𝒟`.
  There is no generic Fuchsian group, no disk model, and no statement that `pair` is
  independent of a chosen fundamental domain.
* `lean/FLTForHuman/ModularForms/FundamentalDomainStokes.lean` —
  `Complex.integral_modularFundamentalDomain_eq_boundary_of_hasFDerivAt`, Green's theorem for
  the modular domain `{|Re z| ≤ 1/2, 1 ≤ ‖z‖, 0 < Im z}` with explicit exponential decay at
  `∞`.  It is **not** a Stokes theorem for a general compact polygon in `𝔻`.
* `lean/FLTForHuman/AutomorphicForm/UpperHalfPlane/ModularFundamentalDomain.lean` —
  `volume_smul_fd_inter_fd`, `volume_compl_goodSet`, `tsum_indicator_smul_fd`,
  `setLIntegral_smul_fd`, `tsum_setLIntegral_fd_smul` (measure-preserving `SL₂(ℤ)` action,
  almost-disjoint tiling, coset summation).
* `lean/FLTForHuman/AutomorphicForm/UpperHalfPlane/Gamma0FundamentalSet.lean` —
  `gammaFundamentalSet`, `exists_smul_mem_gammaFundamentalSet`, `gammaFundamentalSet_eq_biUnion`,
  `volume_gammaFundamentalSet_lt_top`; `FundamentalDomainVolume.lean` supplies
  `volume_fd_pos`, `volume_fd_lt_top`.
* `lean/FLTForHuman/ModularCurve/Analytic/PeterssonPairing.lean` —
  `exists_cuspForm_petersson_eq_of_finiteIndex`, `exists_cuspForm_petersson_eq_gammaH`; the
  positive-definiteness/Riesz argument is here, specialized to cusp forms.
* `lean/FLTForHuman/ModularForms/EichlerShimura/PeterssonPeriodPairing.lean` —
  `pet`, `pet_conj`, `eq_of_pet_eq` (separation), `period_mul_and_parabolic`,
  `exists_cuspForm_re_period_eq`.  Its header records that the pin's pairing/period-lattice
  rows are not all ported here.
* `lean/FLTForHuman/ModularCurve/Analytic/PeterssonBoundaryUnfolding.lean` —
  `integral_petersson_gammaFundamentalSet_eq_sum_conj_periodOf_mul_edgeIntegral`,
  `integral_gammaFundamentalSet_eq_finsum_integral_fd`, `tile_identity`, `side_pairing`; this
  is the modular analogue of “Petersson integral = boundary periods” and the strongest
  existing template for the proposed generalization.  It rests on
  `ModularForms/Analytic/GammaFundamentalSetBoundary.lean`
  (`gammaFundamentalSet_boundary_sidePairing_of_slash_eq_add`).
* Reserve-only modular bilinear rows (tracked, but not in the `FLTForHuman` import graph):
  `lean/Reserve/ModularConverseAbel/ModularCurve/Analytic/RiemannBilinear.lean`
  (`sum_periodOf_mul_edgeIntegral_eq_zero`), `RiemannBilinearIntegrality.lean`,
  `RiemannBilinearPeriodOf.lean`, and
  `lean/Reserve/ModularConverseAbel/ModularForms/EichlerShimura/RiemannBilinearPairing.lean`
  (`petersson_mem_periodLatticeOf_iff_re_periodOf_int`) with its `GammaH` variant.  These prove
  the modular holomorphic Riemann bilinear relation and its period-lattice consequences.

**Reuse verdict.**  The modular files supply the proof architecture of a fundamental-domain
pairing: nonnegative self-pairing, tiling over a fundamental domain, positivity, equivariance,
and boundary-period unfolding.  They do not instantiate a compact Dirichlet polygon `F ⊂ 𝔻`, a
general Fuchsian group, disk Möbius transformations, or a general polygon Stokes theorem.
Those layers belong to the deferred Uniformization/FD track; the current cell-dissection route
instead reuses the algebraic engine in §2.3 for positivity and boundary unfolding.  The modular
`pair` is used directly for higher weights (`k ≥ 3`) and for weight-2 sanity checks.

### 2.3 Algebraic Riemann bilinear / reciprocity / cell-dissection assets

A major existing asset not reflected in the first version of this note is that the algebraic
place-surface development already contains a complete Riemann bilinear/reciprocity engine.

* `lean/FLTForHuman/AlgebraicCurve/Defs/CellDissection.lean` — the `Cell`/`CellDissection`
  interface used by the current route of §1.5: `Cell.R.K`, `Cell.ζ`, `Cell.bdry`, `Cell.arc`,
  `CellDissection.side`, `side_bij`, `arc_ends`, `arc_rev`, `cover`, `inter`, `conn`,
  `Cell.bdryIntegrand`, `CellDissection.edgeInt`.
* `lean/FLTForHuman/AlgebraicCurve/CellDissection/RadialLoop.lean` —
  `Complex.integral_radial_loop_eq_two_mul_I_mul_setIntegral`: the polar/Green identity
  rewriting the area integral over a radial cell `C.R.K` as a boundary integral over
  `C.R.loop`.  This is the cell analogue of the modular boundary-unfolding engine.
* `lean/FLTForHuman/AlgebraicCurve/CellDissection/Assembly.lean` —
  `AlgebraicCurve.exists_cellDissection` gives a finite cell decomposition of
  `Place ℂ F` including the Euler count
  `#V - #E + #C = 2 - 2 * finrank ℂ regularDifferentials ℂ F`.
  `CellDissection/Combinatorics.lean` supplies `euler_count_grid`, `exists_polygonWord`,
  `exists_tree_cotree`.
* `lean/FLTForHuman/AlgebraicCurve/AbelJacobi/ReciprocityRaw.lean` —
  `AlgebraicCurve.exists_loops_pathIntegral_reciprocity_raw`: from a basis of regular
  differentials, a basepoint, and a finite avoidance set, produces `2g_alg` loops `Z k` and a
  unimodular alternating matrix `Q` such that:
  * every loop's regular-differential period is an integral combination of the `Z k`
    periods;
  * the analogous third-kind generation statement holds;
  * the periods of two regular differentials are isotropic for `Q`;
  * the bilinear relation for a third-kind form holds up to a period-lattice correction.
* `lean/FLTForHuman/AlgebraicCurve/AbelJacobi/Reciprocity.lean` —
  `AlgebraicCurve.exists_loops_pathIntegral_reciprocity`: the same statement in symplectic
  normal form (`2g_alg` loops split into `α_j`/`β_j` with the standard alternating form).
* `lean/FLTForHuman/AlgebraicCurve/AbelJacobi/FrameExistence.lean` —
  `exists_riemannFrameData`, `RiemannFrameData.span_dual`,
  `RiemannFrameData.periodMap_injective`; `Frame.lean` packages the frame fields
  `generationFirst`, `generationThird`, `isotropic`, `bilinear`.
* `lean/FLTForHuman/AlgebraicCurve/AbelJacobi/PeriodLatticeRank.lean` —
  `periodLattice_finrank : finrank ℤ (periodLattice F) = 2 * genus ℂ F`;
  `PeriodLatticeSpan.lean` supplies `span_real_pathPeriodLattice_eq_top`.
* `lean/FLTForHuman/AlgebraicCurve/Place/RamificationFinsum.lean` —
  `finsum_ramificationIndexAlong_sub_one_eq`; `Differential/Hurwitz.lean` —
  `two_mul_genus_sub_two_eq_of_degree_canonical`.  These are the available algebraic
  Riemann–Hurwitz formulas.
* `lean/FLTForHuman/RiemannSurface/PlaceLineBundles.lean` —
  `ofDivisor`, `ofDivisorH0Equiv`, `finrank_H0_ofDivisor`, `riemannRoch_ofDivisor`,
  `isBasepointFree_ofDivisor_of_deg_ge`, `sturm_vanishing`, `sturm_vanishing_of_nonneg`;
  together with the `HoloLineBundle` operations (`pow`, `zpow`, `dual`, `tensor`) in
  `LineBundleGeometry.lean`, these package the higher-genus algebraic/geometric statements
  (pluricanonical bundles, projective embeddings, basepoint-freeness via `deg D ≥ 2g`, and
  Sturm vanishing).

**Reuse verdict.**  These assets already prove the holomorphic Riemann bilinear relation and
produce the `2g`-loop period frame on the algebraic place model, via the cell dissection and
its tree/cotree cycles.  The current Hodge plan transports/reuses this engine (via
`toPlaceHomeomorph`) and adds the *antiholomorphic/Petersson* identity for the cell-sum
pairing, rather than reproving the bilinear identities from scratch by generalizing
`Complex.integral_modularFundamentalDomain_eq_boundary_of_hasFDerivAt`.  What these assets do
not supply is the conjugate-positivity identity `J(per ω, \overline{per ω}) ∼ ⟨ω, ω⟩_𝒞`, the
cell-sum pairing itself, or a Hodge decomposition of smooth de Rham cohomology.

## 3. Assessment of the route choices

### 3.1 Positivity and fundamental-domain invariance: deferred with `F`

Mathematically, the compact Dirichlet polygon `F` is better behaved than the modular domain:
no cusps, no growth estimates, and `Γ`-invariance follows from the invariance of the pulled-back
`1`-forms and the change-of-variables formula for the orientation-preserving deck action on
`𝔻`.  Independence of `F` follows from the tiling by `Γ`-translates and measure-zero boundary.
The existing modular proofs (`pair_self_eq_lintegral`, `eq_zero_of_pair_self_eq_zero`,
`tsum_setLIntegral_fd_smul`) are the right templates.

However, the current declarations are for `SL₂(ℤ)` cosets on `ℍ` and the fixed domain `𝒟`;
there is no generic Fuchsian-group tiling, no disk-model invariance, and no theorem asserting
independence of the fundamental domain.  Since uniformization Part 2 is deferred, this
polygon layer is not on the critical path now.  It remains a modest eventual work package once
the quotient uniformization supplies `F` and the deck action.

### 3.2 Applying `FundamentalDomainStokes`: not a direct reuse

The existing `FundamentalDomainStokes` theorem is tied to the modular domain and to exponential
decay in `Im z`.  It cannot be applied to a compact polygon `F ⊂ 𝔻`.  A generalized compact
polygon Green/Stokes theorem is new work (piecewise-smooth boundary, orientation, side
pairing).  The current plan avoids this by reusing the already-landed algebraic reciprocity /
cell-dissection engine in §2.3 for the bilinear identities and keeping the new analytic work
focused on the cell-sum positivity identity.  If the polygon Stokes theorem is built later as
part of the deferred uniformization track, it should be stated once for a general compact
Dirichlet polygon, not as another instance of the modular theorem.

### 3.3 Period-map injectivity: correct after the conjugation fix

The strategy “positivity forces injectivity of Hodge” is correct, but the displayed
calculation in the proposal is not.  For holomorphic `1`-forms `ω₁`, `ω₂`:

```text
J(per ω₁, per ω₂) = 0,
J(per ω₁, \overline{per ω₂}) = c ⟨ω₁, ω₂⟩  (c ≠ 0),
```

where `⟨·,·⟩` is either the cell-sum pairing `⟨·,·⟩_𝒞` (current route) or the deferred
fundamental-domain pairing `⟨·,·⟩_F`.  The injectivity proof should apply the second identity
to the pair `(ω₁, ω₁)` after conjugating the assumed vanishing
`per(ω₁) + \overline{per(ω₂)} = 0`, as written in §1.2.  In particular one must not use
`J(per ω₁, per ω₁)` as the positive term.

### 3.4 Dimension matching is mostly topology, not a new Riemann–Hurwitz estimate

The proposal's “one extra check” via Riemann–Hurwitz is mathematically legitimate but
understates the formal situation in two ways:

* the algebraic Hurwitz formula alone does not compare with the Euler characteristic of a
  triangulation of `F`; one must lift a triangulation and count its cells via ramification
  indices;
* the tree already has `exists_cellDissection`, which gives an Euler characteristic
  `#V - #E + #C = 2 - 2 g_alg` on `Place ℂ (MeroField X)`, and `toPlaceHomeomorph` identifies
  this model with `X`.  The remaining step is the standard CW/surface homology identification
  of `rank H₁` with `2 - χ`, not an analytic estimate.

Moreover, if the `2g_alg` frame periods of `RiemannFrameData` are used as the target, the
target dimension is already `2g_alg`; the topological `H₁` generation statement only becomes
necessary when extending the decomposition to all smooth closed `1`-forms and de Rham
cohomology.

### 3.5 The smooth de Rham step still needs global smooth forms

The statement that “even smooth de Rham Hodge follows just by integrating” presumes a global
smooth `1`-form complex, global integration and Stokes theorem on `X`, a period map for smooth
closed forms, and the Poincaré/monodromy lemma (closed + zero periods ⇒ exact).  Those are
absent from `FLTForHuman`: the existing `Analysis/Complex/Dbar.lean` and
`RiemannSurface/PlanarDbar*` files are local planar `∂̄` tools, not global smooth-form
cohomology, and the smooth forms in the Kirov/jacobian-challenge catalog are not imported into
`FLTForHuman`.  This is the one substantial non-Petersson prerequisite that remains for the
full de Rham statement.  It is independent of harmonic forms and Weyl's lemma, so the revised
route is still substantially cheaper than the old harmonic-form blueprint.

## 4. Revised roadmap

The current critical path is the holomorphic Hodge theorem via cell dissection on
`Place ℂ (MeroField X)`.  The uniformization-polygon track is deferred and retained as the
eventual geometric interpretation and compatibility check.

### 4.1 Current track: cell-dissection Hodge and modular specializations

1. **Cell-sum Hermitian form on holomorphic `1`-forms.**  On `Place ℂ (MeroField X)`, use the
   existing `CellDissection` `𝒞` to define
   `⟨ω₁, ω₂⟩_𝒞 = ∑_C ∫_{C.R.K} f₁ \overline{f₂} dx dy` (or, equivalently, its boundary-loop
   form via `Complex.integral_radial_loop_eq_two_mul_I_mul_setIntegral`).  Prove the
   Hermitian-form laws, additivity, and positive-definiteness from the finite cell cover,
   measure-zero edge overlaps, and the identity theorem on cell interiors.  The target is a
   positive-definite Hermitian pairing directly on global holomorphic `1`-forms
   (`H⁰(X, Ω¹_X)` / `regularDifferentials ℂ F`), with the fixed-cover `HoloOneForm 𝒟` model
   exposed through a planned `SurfaceHermitianForm (HoloOneForm 𝒟)` interface (that
   declaration does not exist yet), including the cell-coefficient transport between `𝒞` and
   the cover.  This is the cell analogue of `pair_self_eq_lintegral` and
   `eq_zero_of_pair_self_eq_zero` in `PeterssonCoset`.
2. **Unfold the cell pairing to the frame periods.**  Use `exists_polygonWord`,
   `exists_tree_cotree`, the edge calculus of `ReciprocityRaw`, and `exists_riemannFrameData`
   to prove the antiholomorphic/Petersson identity
   `J_frame(per ω₁, \overline{per ω₂}) = c ⟨ω₁, ω₂⟩_𝒞`.  The holomorphic–holomorphic
   vanishing is already the `isotropic` clause of `RiemannFrameData`.
3. **Period-map bijection.**  Prove injectivity by the corrected positivity argument of §1.2,
   with target the `2g_alg` frame-period parameters of `RiemannFrameData`.  Since
   `frame.hg` identifies the target dimension with `2g_alg` and Serre duality gives
   `dim H^{1,0} = g_alg`, dimension matching yields surjectivity and the full holomorphic
   Hodge decomposition for every compact connected Riemann surface of arbitrary genus.  No
   `g_top = g_alg` or `H₁`-generation step is needed for this part.
4. **Weight-2 specialization to modular curves.**  Identify holomorphic `1`-forms on
   `X_H(N)` with weight-2 cusp forms `S₂(Γ_H)` via `f(τ) ↦ (2πi)⁻¹ f(τ) dτ`, and transport
   the general `1`-form Hodge theorem of steps 1–3 to weight `2`.  This seals the
   period-lattice and Abel–Jacobi bridge for `X_H(N)` without a separate fundamental-domain
   pairing.
5. **Higher weights and higher-genus geometry.**  For `k ≥ 3`, use the already-proved
   `PeterssonCoset.pair` on `ℍ` rather than the cell-dissection pairing.  Package the
   higher-genus algebraic/geometric inputs through `HoloLineBundle` in `PlaceLineBundles.lean`:
   pluricanonical bundles `Ω^{⊗m}`, projective embeddings, basepoint-freeness via
   `deg D ≥ 2g`, and Sturm vanishing (`isBasepointFree_ofDivisor_of_deg_ge`,
   `sturm_vanishing`, `sturm_vanishing_of_nonneg`).
6. **Transfer to the geometric surface.**  Transport along `toPlaceHomeomorph` as needed to
   state the same pairing and period-map bijection on `X`; compatibility with a geometric
   polygon `F ⊂ 𝔻` is deferred with §4.2.
7. **Global smooth forms and de Rham comparison.**  Build global smooth `0/1/2`-forms and
   integration on `X`, the period map on smooth closed `1`-forms, and the exactness of a
   closed form with zero periods (path integration on the universal cover).  Then deduce
   `α = ω_{1} + \overline{ω_{2}} + df` and the de Rham form of Hodge decomposition.  This
   package is independent of harmonic forms but is still required for the final de Rham
   statement; it can be developed in parallel with steps 1–6.  The `H₁`-generation statement
   for the frame loops enters here, to pass from frame periods to all loop periods.
8. **Functoriality and Hecke action.**  After the decomposition exists, prove
   pullback/trace naturality and relate it to Hecke equivariance on modular curves.

### 4.2 Deferred uniformization-polygon track (geometric interpretation and eventual route)

9. **Finish the deferred uniformization prerequisite.**  Part 2 (non-compact exhaustion,
   disk/plane dichotomy) and the quotient/deck-group packaging would produce `X ≅ Γ \ 𝔻` for
   `g ≥ 2` with a compact Dirichlet polygon `F` and side pairings, and `X ≅ ℂ / Λ` for
   `g = 1`.  This is deferred and is not needed for §4.1; see `UniformizationPart2.md`.
10. **General compact fundamental-domain layer.**  Package the `Γ`-action on `𝔻` (measure
    preservation, tiling, boundary measure zero), define the Petersson pairing
    `⟨ω₁, ω₂⟩_F = (i/2) ∫_F ω₁ ∧ \overline{ω₂}` on `H^{1,0}(X)`, and prove its
    `Γ`-invariance, fundamental-domain independence, and positive-definiteness.  Reuse the
    proof patterns of `PeterssonCoset` and `PeterssonBoundaryUnfolding`; do not expect the
    modular declarations themselves to instantiate `F`.
11. **Compatibility.**  Prove that the eventual `F`-pairing agrees with `⟨·,·⟩_𝒞`; both are
    the same frame-period form, or compare directly by subdividing the polygon along the cell
    decomposition.  This gives the Uniformization -> FD -> Hermitian pairing route if general
    analytic uniformization is completed one day.

The previous plan's “global `∂∂̄` solvability, harmonic representatives, Hodge star, and global
Weyl lemma” are no longer on the critical path for the holomorphic period-space decomposition.
The remaining critical work for §4.1 is the cell-sum Hermitian form, its frame unfolding, the
weight-2 specialization, and the smooth de Rham layer of step 7.  Uniformization Part 2 is
only needed for the deferred geometric polygon interpretation and compatibility check.  The
algebraic reciprocity, cell dissection, Serre dimension, modular Petersson, and
`HoloLineBundle` inputs are already available.

## 5. References within the tracked notes and tree

* `PLAN.md` — current status index and next immediate goals.
* `SerreDuality.md` — completed analytic Serre/genus route (design record).
* `UniformizationPart2.md` — deferred Part 2/Part 3 implementation plan and asset inventory.
* `Existing.md` — catalogue of existing material; Hodge section and gap notes.
* `math/032-abel-jacobi-interface.md` — full Abel–Jacobi bridge and its Hodge-theoretic
  content.
* `lean/FLTForHuman/RiemannSurface/` — `AnalyticSerreDuality.lean`, `HoloOneForm.lean`,
  `MeroFieldBridge.lean`, `PlaceLineBundles.lean`, `LineBundleGeometry.lean`, and the planar
  `∂̄`/Weyl layer.
* `lean/FLTForHuman/ModularForms/Analytic/PeterssonCoset.lean`,
  `lean/FLTForHuman/ModularForms/FundamentalDomainStokes.lean`,
  `lean/FLTForHuman/ModularCurve/Analytic/PeterssonBoundaryUnfolding.lean`,
  `lean/FLTForHuman/ModularCurve/Analytic/PeterssonPairing.lean` — modular Petersson and
  fundamental-domain templates.
* `lean/FLTForHuman/AlgebraicCurve/Defs/CellDissection.lean`,
  `lean/FLTForHuman/AlgebraicCurve/CellDissection/RadialLoop.lean`,
  `lean/FLTForHuman/AlgebraicCurve/CellDissection/Combinatorics.lean`,
  `lean/FLTForHuman/AlgebraicCurve/CellDissection/Assembly.lean`,
  `lean/FLTForHuman/AlgebraicCurve/AbelJacobi/ReciprocityRaw.lean`,
  `lean/FLTForHuman/AlgebraicCurve/AbelJacobi/Reciprocity.lean`,
  `lean/FLTForHuman/AlgebraicCurve/AbelJacobi/FrameExistence.lean`,
  `lean/FLTForHuman/AlgebraicCurve/AbelJacobi/PeriodLatticeRank.lean` — cell dissection,
  radial-loop area identity, tree/cotree and polygon word, reciprocity, and
  Riemann-bilinear/period-frame assets.
* `lean/Reserve/ModularConverseAbel/ModularCurve/Analytic/RiemannBilinear.lean` and the
  `ModularForms/EichlerShimura/RiemannBilinear*.lean` files — reserve-only modular bilinear
  rows.
* `lean/Reserve/RiemannSurface/UniversalCover.lean`,
  `lean/Reserve/RiemannSurface/RiemannSphere.lean`,
  `lean/Reserve/RiemannSurface/Uniformization.lean` — uniformization status (Part 1 complete;
  Part 2/quotient deferred).
* `lean/Reserve/RiemannSurface/Uniformization.md` — uniformization survey and remaining gap;
  `UniformizationPart2.md` — deferred Part 2/Part 3 plan.

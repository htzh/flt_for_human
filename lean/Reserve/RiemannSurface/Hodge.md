# Hodge theory on compact Riemann surfaces

This note records the prior discussion on an elementary Hodge-theory route after the
Serre-duality/genus-bound plan was assembled.  The aim is to track what is already
available, what the proposed elementary blueprint really needs, and what to do after the
Serre/genus equality is settled.

## 0. Status and immediate priority

The analytic Serre-duality assembly in `SerreDuality.md` is **complete** and now lives in
`lean/FLTForHuman/RiemannSurface/` (`HoloOneForm`, `CechDolbeaultLocal`,
`PlanarWeyl`, `AnalyticSerreDuality`).  It yields the unconditional genus equality
`analyticGenus X = AlgebraicCurve.genus ℂ (MeroField X)` and
`finrank H⁰(X, Ω¹_X) = g_alg` for every chart-disk cover.  So the exact dimension of
holomorphic 1-forms is no longer a Hodge obstacle.

Priority after Serre/genus equality has shifted to the Uniformization programme:
`UniversalCover.lean` now proves existence of the universal cover, and the planar,
subharmonic, Perron, Green-function, and degree-one layers are complete.  The **immediate
next goal** is the remaining Part 1 gap of `Uniformization.md` / `Uniformization.lean`:
construct the complex atlas on `OnePoint ℂ` and assemble the compact genus-zero
classification `X ≃ₜ OnePoint ℂ` (see `PLAN.md` §3).  The general uniformization theorem
(non-compact exhaustion, disk/plane dichotomy, quotient form) follows after that.  The
existing "uniformization" results elsewhere in the port are Abel–Jacobi/modular
uniformizations, not this analytic classification.

The missing Hodge ingredients remain global smooth-form/integration machinery, the global
solvability/Green-operator theorem, and the harmonic-representative/de Rham comparison.

## 1. Existing assets relevant to Hodge

From `Existing.md` and the current Reserve development:

* `CellDissection` on the charted place surface, with edge integrals, period/residue
  decompositions, and Euler-count results.
* The period-lattice package: finiteness, freeness, rank `2g`, real span, and the generic
  Abel–Jacobi uniformization `Pic0 ≃ Dual(FirstKind)/periodLattice`.
* The modular Abel–Jacobi/uniformization package, including the period-normalized dictionary.
* Local planar `∂̄`-solvability (`PlanarDbarDisk`, `PlanarDbarLocal`,
  `PlanarDbarDiskCohomology`, `PlanarDbarOpenDisk`), the bounded compact-support Cauchy
  transform (`PlanarDbarBounded`), and the planar Weyl lemma (`PlanarWeyl.lean`), all
  under `lean/FLTForHuman/RiemannSurface/`.
* Bounded holomorphic Čech cohomology `H1Bdd`, now with normed quotient structure, plus the
  local Čech–Dolbeault layer (`CechDolbeaultLocal`): local cocycles, `∂̄`-exactness,
  bounded local class maps, and partition-of-unity spanning; and the completed
  `HoloOneForm`/`AnalyticSerreDuality` layer giving `finrank H⁰(X, Ω¹_X) = g_alg`.
* Universal-cover existence and analytic structure, disk Poisson/Harnack, subharmonic
  functions, Perron's theorem, Green functions, and the degree-one holomorphism theorem
  under `lean/Reserve/RiemannSurface/` (`UniversalCover`, `DiskPoisson`, `Subharmonic`,
  `Perron`, `GreenPotential`, `GreenFunction`, `DegreeOneHolo`).

The Kirov/jacobian-challenge catalogue (`Existing.md`, Hodge section) has Hodge-adjacent
smooth forms (`SmoothCFunctions`, `SmoothCOneForms`, `dbarL`, `OneFormsZeroOne`,
`DolbeaultH01`), the global Čech–Dolbeault comparison, and the PDE-free Forster §17
residue-pairing Serre duality.  It has no Hodge star, Hodge Laplacian, harmonic-form space,
Hodge decomposition, elliptic regularity, or analytic resolvent/Green operator for the
Hodge Laplacian.  In the main jacobian-challenge development, Hodge positivity occurs only
as the R2 field of `AX_PeriodCycleBasis` (and its `AX_RiemannBilinear` consequence), which
is an axiom.

## 2. The claim under review

The claim was:

> Since the port already has uniformization, cell dissection, and the core Riemann-surface
> machinery, building Hodge theory on a compact Riemann surface reduces to a clean,
> self-contained geometric construction without L² spaces or Sobolev regularity.

The proposed blueprint had three stages:

1. **Algebraic core.** Define the conformal Hodge star on real 1-forms in a chart by
   ```text
   *(u dx + v dy) = -v dx + u dy,
   ```
   extend it `ℂ`-linearly, split `(1,0)`/`(0,1)` by the `∓i` eigenvalues, define harmonic
   1-forms by `dω = 0` and `d(*ω) = 0`, identify them locally with `Re(h(z) dz)`,
   and define the pairing `⟨α,β⟩ = ∬_X α ∧ *β`.  Pointwise positivity and Stokes give
   orthogonality of `H¹`, `dE⁰`, and `*dE⁰`.
2. **Analytic core.** Prove the global Poisson equation: for a smooth 2-form `η` with
   `∫_X η = 0`, find a smooth `f` with
   ```text
   d(*df) = η        (equivalently 2i ∂∂̄f = η up to convention).
   ```
   The blueprint proposed either:
   * **Route A:** lift to the universal cover and use explicit Green’s kernels for the
     sphere, torus, and hyperbolic case;
   * **Route B:** solve `∂∂̄u_i = η` locally on a chart disk cover, obtain the obstruction
     class in `H¹(X, Ω¹_X)`, and kill it using `∫η = 0` plus Serre duality/Riemann bilinear
     relations.
3. **Comparison with cells.** Use the harmonic forms to model de Rham `H¹`, obtain the Hodge
   decomposition of cohomology, and use pullback/trace naturality for Hecke equivariance.

## 3. Assessment

### 3.1 The conformal algebraic core is correct

On an oriented Riemann surface, the Hodge star on 1-forms is conformally invariant, so the
local formula above glues across holomorphic transitions.  The eigenvalue statements on
`(1,0)` and `(0,1)` forms, positivity of `α ∧ *α`, and the local identification of harmonic
1-forms with real parts of holomorphic forms are mathematically correct.

The formalization cost is nevertheless real: the port does not yet have a global smooth
form complex on `Place ℂ F`, a global Hodge star with transition invariance, integration of
arbitrary smooth 2-forms over `X`, or a general Stokes theorem for those forms.  The
existing `CellDissection` data has edge integrals and period/residue decompositions, not
this smooth-form integration complex.

### 3.2 “We already have uniformization” is not the classical uniformization theorem

The existing uniformizations are:

* `Pic0 ℂ F ≃ Dual ℂ (FirstKind F) ⧸ periodLattice` (Abel–Jacobi uniformization);
* the modular `X_H` Abel–Jacobi/uniformization.

They do **not** provide the analytic classification of an arbitrary compact Riemann surface
as
```text
ℙ¹,   ℂ/Λ,   or   ℍ/Γ.
```
`lean/Reserve/RiemannSurface/UniversalCover.lean` now proves existence of the universal cover
`exists_universalCover` (the `Covering.lean` packaging defines the structure and deck
transformation group).  `RiemannExistence.md` develops the algebraic-to-analytic direction
from `IsFunctionField ℂ F`, not this analytic classification.  The uniformization programme
is well advanced: the planar Dirichlet layer, subharmonic functions, Perron's theorem,
Green functions, and the degree-one holomorphism theorem are complete; the immediate gap is
the compact Part 1 assembly `X ≃ₜ OnePoint ℂ` (`PLAN.md` §3).  `Existing.md` records that
the torus uniformization in jacobian-challenge is still an axiom
(`AX_torus_uniformization`).

Consequently Route A still cannot be completed from Mathlib alone, although much of the
analytic infrastructure now exists in this tree.

### 3.3 Route A relocates the hard analysis rather than removing it

Even with the relevant covers and classification:

* the sphere case still needs global integration, partitions of unity, and Green-function
  estimates;
* the torus formula needs a genuinely doubly periodic Green’s function: the Weierstrass
  `σ`-function is quasi-periodic, the quadratic correction and constants require care, and
  the formula as sketched is not a complete construction;
* the hyperbolic Green’s function requires a convergent Poincaré series, hyperbolic
  geometry/fundamental domains, and estimates for the singular kernel;
* “smoothness for free” is not free: differentiating under an integral with a logarithmic
  singularity and proving global smoothness requires real estimates.  The planar `∂̄` and
  Weyl results for compactly supported data do not automatically imply the needed global
  Green-potential smoothness.

The route avoids Sobolev spaces if Green’s functions or Perron methods are available, but
those are substantial analytic theorems, not a short geometric construction.

### 3.4 Route B uses more than the current Serre/genus-bound assembly

Route B is only a sketch:

* the existing planar `PlanarDbar*` engine solves `∂̄u = g` on disks; a local `∂∂̄u = η`
  solver must be assembled from it (and boundary/domain details handled);
* the obstruction class lies in `H¹(X, Ω¹_X)`.  Showing it vanishes from `∫η = 0` uses the
  full Serre-duality/Dolbeault theory for `Ω¹`, not just the genus-bound injection now
  implemented in `SerreDuality.md`;
* the gluing step “correct `u_i` by holomorphic primitives” hides compatibility checks for
  both the holomorphic and anti-holomorphic parts of `u_j - u_i`;
* global smooth forms, global integration, and the relevant Čech/Dolbeault cohomology on
  `X` are additional infrastructure.

So Route B does not avoid global analysis merely by avoiding infinite series.

### 3.5 Cell dissection does not yet give de Rham cohomology

`CellDissection` gives a finite cell decomposition, side identifications, edge integrals,
period/residue decompositions, and Euler counts.  It does not give:

* a global complex of smooth differential forms with exterior derivative;
* a general Stokes theorem for smooth 2-forms over cells;
* de Rham cohomology;
* the Poincaré lemma;
* the harmonic-representative theorem.

The claimed isomorphism
```text
H¹_harm(X) ≃ H¹_dR(X, ℝ) ≃ Hom(H₁(X, ℤ), ℝ)
```
is the harmonic-representative/de Rham theorem, not an automatic consequence of having a
cell dissection.  Likewise, naturality of the Hodge decomposition under pullback/trace (and
hence Hecke equivariance) requires functoriality of the smooth-form constructions and is
additional work.

### 3.6 What follows from Serre/genus equality (now proved)

After the completed `SerreDuality.md` assembly:

* `finrank H⁰(X, Ω¹_X) ≤ g_alg` is proved in `HoloOneForm`;
* the injection `(Ȟ¹(O_X))^* ↪ H⁰(X, Ω¹_X)` is proved in `AnalyticSerreDuality`, and
  `analyticGenus X = g_alg` forces the injection to be an isomorphism;
* therefore `finrank H⁰(X, Ω¹_X) = g_alg` (stated as `finrank_holoOneForm_eq_genus`).

Thus the exact dimension of holomorphic 1-forms is obtained from Serre + the existing upper
bound.  What remains absent is the analytic Hodge theorem and its de Rham comparison, not
that dimension count.

## 4. Revised roadmap

The “elementary, minimum functional analysis” aspiration is reasonable as a long-term
direction, and should be organized as a separate programme now that Serre/genus equality is
complete:

1. **Universal covering and uniformization.** Existence of the universal cover is landed
   (`UniversalCover.lean`); what remains is the classification of simply connected Riemann
   surfaces, the deck transformation/quotient packaging, fundamental polygons, and the
   relation with the existing place/Riemann-existence development.  The immediate next
   step is closing the compact Part 1 gap `X ≃ₜ OnePoint ℂ` (`PLAN.md` §3).  This is the
   prerequisite for the explicit Green-kernel route.
2. **Global smooth forms and integration on `X`.** Build global `C^∞` 0/1/2-forms,
   the conformal Hodge star, integration over `X`, and Stokes theorem for smooth forms
   (on the fixed chart cover/cell dissection).
3. **Global Poisson/`∂∂̄` solvability.** Choose between Green’s function/Perron methods and
   a Dolbeault/Serre route for `Ω¹`; isolate the exact analytic theorem rather than assuming
   it follows from planar solvers.
4. **Hodge decomposition.** Prove the harmonic-representative theorem, the decomposition of
   smooth 1-forms/cohomology, and the de Rham comparison.
5. **Functoriality.** Prove pullback/trace naturality of the Hodge decomposition, then relate
   it to Hecke action on modular curves.

Until step 1–3 are settled, the blueprint should be treated as a roadmap, not as a
self-contained elementary construction available from the current port.  The immediate
critical path is the Uniformization Part 1 gap described in `PLAN.md` §3.

## 5. References within the tracked notes

* `PLAN.md` — current status index and next immediate goal.
* `SerreDuality.md` — completed analytic Serre/genus route (design record).
* `Existing.md` — catalogue of existing material; Hodge section and gap notes.
* `math/032-abel-jacobi-interface.md` — the full Abel–Jacobi bridge is Hodge-theoretic.
* `lean/FLTForHuman/RiemannSurface/Covering.lean` — universal-cover structure and deck
  transformation vocabulary.
* `lean/Reserve/RiemannSurface/UniversalCover.lean` — existence and topology of the
  universal cover.
* `lean/Reserve/RiemannSurface/RiemannExistence.md` — algebraic-to-analytic transport and
  Riemann-existence status.
* `lean/Reserve/RiemannSurface/Uniformization.md` — uniformization survey and remaining gap.

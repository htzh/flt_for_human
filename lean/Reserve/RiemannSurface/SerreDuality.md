# Analytic Serre duality and the remaining genus bound

> **Status: complete (historical design record).**  All six modules of this plan are now
> implemented and live under `lean/FLTForHuman/RiemannSurface/` (import prefix
> `FLTForHuman.RiemannSurface.*`): `PlanarDbarBounded`, `HoloOneForm`, `PlanarWeyl`,
> `CechDolbeaultLocal`, and `AnalyticSerreDuality`, with the closed-range/normed
> `H1Bdd` layer in `CechBound`.  The assembly yields the unconditional theorems
> `finrank_cechH1_le_genus`, `analyticGenus_le_genus`, `analyticGenus_eq_genus`,
> `analytic_riemannRoch_analyticGenus`,
> `analyticWeierstrassGaps_card_eq_analyticGenus`, and
> `finrank_holoOneForm_eq_genus`.  The remaining gap of this note is closed; the module
> layout and implementation order below are retained as the completion record.

This note records the analytic Serre-duality route that discharged the
fixed-cover upper bound in `AnalyticGenusGap.md` and, more generally, provided
the first analytic Serre-duality layer for the Riemann-surface development.

## 0. Status and target

The immediate target was the missing inequality

```text
analyticGenus X ≤ AlgebraicCurve.genus ℂ (MeroField X),
```

equivalently

```text
finrank ℂ (CechH1 (analyticODSheaf 0)
  (fixedChartDiskCover X).innerFiniteCover)
  ≤ AlgebraicCurve.genus ℂ (MeroField X).
```

Steps 1 and 2 of `AnalyticGenusGap.md` are implemented in
`AnalyticGenusSupport.lean`: ordinary refinement injectivity/cover independence of the
chart-disk Čech `H¹`, the principal-parts connecting map, and its rank computation
`rank δ = g_alg`.  The analytic vanishing/duality input is now supplied by
`AnalyticSerreDuality.lean` and the other modules listed above; the target inequality is
proved as `analyticGenus_le_genus` and the equality as `analyticGenus_eq_genus`.

Full Serre duality for `O_X(D)` is a later extension.  For closing the genus gap it is
enough to construct a linear injection

```text
(Ȟ¹(O_X))^*  ↪  H⁰(X, Ω¹_X)
```

together with the algebraic bound

```text
finrank ℂ H⁰(X, Ω¹_X) ≤ AlgebraicCurve.genus ℂ (MeroField X).
```

Then finite-dimensionality of `Ȟ¹(O_X)` (`CechBound` + `jBdd_bijective`) gives

```text
finrank ℂ Ȟ¹(O_X)
  = finrank ℂ (Ȟ¹(O_X))^*
  ≤ finrank ℂ H⁰(X, Ω¹_X)
  ≤ g_alg.
```

This does not require proving surjectivity of a residue pairing or duality for arbitrary
twisted sheaves.

## 1. Route choice

The chosen route is the Forster §17 functional-analytic one, specialized to the existing
`ChartDiskCover` / `CechBound` / `PlanarDbar*` infrastructure:

1. define holomorphic 1-forms on `X` as chart-family sections with the cotangent
   transition law;
2. prove the elementary algebraic upper bound `finrank H⁰(X, Ω¹_X) ≤ g_alg`;
3. identify dual classes in `Ȟ¹(O_X)` with compactly supported smooth `(0,1)`-data on
   chart disks;
4. use a planar Weyl lemma to represent the resulting local functionals by holomorphic
   functions, and glue the resulting chart coefficients via the change-of-variables law;
5. conclude the injection `(Ȟ¹(O_X))^* ↪ H⁰(X, Ω¹_X)`.

A residue-pairing transport from the algebraic function-field theory is not the first
target.  To define a Čech residue pairing directly on `X`, one must first realize
analytic Čech classes by local meromorphic principal parts (or Mittag–Leffler
distributions) on which residues can be evaluated, and to transport perfectness from the
algebraic side one must compare the analytic Čech model with the adelic/function-field
`H¹`.  Those are substantial analytic and comparison layers; they do not avoid the
global approximation issue.  The Kirov–Dolbeault material catalogued in `Existing.md`
contains a complete implementation of a related route, but its meromorphic-function,
meromorphic-one-form, residue-theorem and frame-trace layers are a much larger
definitional ecosystem than the present `analyticODSheaf` / `ChartDiskCover` development.
It is therefore not the lightest way to close the genus gap.

## 2. Layer 1: holomorphic 1-forms and the algebraic bound

Work on the inner chart disks `V_i` of a `ChartDiskCover`, with canonical chart maps
`ψ_i = extChartAt ℂ (center i)`.  A holomorphic 1-form on `X` is represented by a
family of holomorphic functions

```text
h_i : ψ_i(V_i) → ℂ
```

satisfying the cotangent transition law on every overlap.  If
`τ_ij = ψ_j ∘ ψ_i⁻¹`, then

```text
h_i(z) = h_j(τ_ij(z)) * D(τ_ij)(z)(1).
```

The module should provide:

- the type `HoloOneForm X` for such families on a fixed chart-disk cover (or on all opens
  of `X` once the local-to-global formulation is needed);
- the complex vector-space structure and the evaluation/restriction API;
- the chart-coefficient identification used when comparing with algebraic differentials.

The algebraic bound is not circular: it uses only the global meromorphic field
`MeroField X` and algebraic Riemann–Roch.  Pick a nonzero Kähler differential
`ω₀ : Ω[MeroField X⁄ℂ]` and let `K_alg = canonicalDivisorOf hω₀`.  For a nonzero
`η ∈ H⁰(X, Ω¹_X)`, the ratio `η / ω₀` is a global meromorphic function on `X`, hence an
element of `MeroField X` by the comparison `toPlaceEquiv`.  Its order satisfies

```text
ord_P(η / ω₀) = ord_P(η) - K_alg(P) ≥ -K_alg(P),
```

so `η / ω₀ ∈ riemannRochSpace K_alg`.  This gives an injective complex-linear map

```text
H⁰(X, Ω¹_X) → riemannRochSpace K_alg.
```

Using the already-proved identification `ell K_alg = g_alg` (algebraic Riemann–Roch)
yields

```text
finrank ℂ H⁰(X, Ω¹_X) ≤ g_alg.
```

The same argument with a nonzero meromorphic differential works when `g_alg = 0`:
`K_alg` has negative degree, so `riemannRochSpace K_alg = 0` and hence
`H⁰(X, Ω¹_X) = 0`.

Implementation ingredients: `Place.differentialCoeff`, `toPlace_chart_analyticAt`, the
analytic order dictionary `orderAtInt_eq_placeAt_ord`, and
`odSectionLinearEquivRiemannRochSpace` / algebraic Riemann–Roch.  The main work in this
layer is the chart-transition bookkeeping for 1-forms and the construction of the
analytic chart coefficient of an algebraic differential.  Here `HoloOneForm 𝒟` is taken
on the fixed cover `𝒟.innerFiniteCover`; the differential-order bridge and the exact
cover discipline are spelled out in §6.

## 3. Layer 2: smooth (0,1)-forms and the local Čech map

Let `V_i` be the inner chart disks of a chart-disk cover.  A smooth `(0,1)`-form on a chart
target is written as `g(z) dz̄`, with coefficient function `g`.  The needed analytic
ingredient is the planar `∂̄`-solver already present in `PlanarDbarOpenDisk` and
`PlanarDbarDisk`.

For a global smooth `(0,1)`-form `ω` (in applications it is enough to consider forms
compactly supported inside a chart disk), choose on each `V_j` a smooth solution

```text
∂̄ v_j = ω|_{V_j}.
```

Such a solution exists on the inner disk `V_j` by
`PlanarDbarOpenDisk.dbar_solvable_open_disk`.  Define

```text
c_ij = v_j - v_i    on V_i ∩ V_j.
```

Then:

1. `∂̄ c_ij = ω - ω = 0`, so `c_ij` is holomorphic on `V_i ∩ V_j` (using
   `PlanarCousin.differentiableAt_of_dbar_eq_zero_local` in chart coordinates);
2. the cocycle identity for `c_ij` follows directly from the definition;
3. changing the local solutions `v_j` changes every `c_ij` by a coboundary, so the class
   `[c(ω)] ∈ Ȟ¹(O_X)` is independent of the choices;
4. if `ω = ∂̄ φ` for a global smooth function `φ`, then `v_j = φ|_{V_j}` gives
   `c(ω) = 0`; in particular a compactly supported datum `∂̄ φ` in a chart (extended by
   zero globally) maps to zero;
5. the map `ω ↦ [c(ω)]` is complex-linear: for `ω₁ + ω₂`, the sum of chosen local
   solutions for `ω₁` and `ω₂` differs from any chosen solution for `ω₁ + ω₂` by a
   holomorphic 0-cochain, hence by a coboundary on `H¹`.

Two additional facts are required downstream:

- **Local compactly supported data are allowed.**  If a smooth `(0,1)`-form is compactly
  supported in `V_i`, extend it by zero to a global smooth form (the support is a compact
  subset of `V_i`) and apply the construction above.
- **Surjectivity/spanning.**  Every class in `Ȟ¹(O_X)` is in the span of the images of
  compactly supported local data `C_c^∞(V_i, (0,1))`.  Equivalently, the Čech-to-smooth
  map is surjective.  A standard proof uses a smooth partition of unity subordinate to a
  slight enlargement of the cover: split a holomorphic cocycle `c` smoothly into local
  differences, set `η_i = ∂̄ s_i`, observe that the `η_i` glue to a global smooth
  `(0,1)`-form `η`, and decompose `η` into compactly supported chart pieces via the
  partition of unity.  This fact is needed to prove injectivity of the map in Layer 4,
  not only well-definedness.

For the compactly supported pieces used in Layer 4, §6 records an explicit linear
bounded local solution operator based on the compact-support Cauchy transform; the
open-disk solver above remains useful as a general existence statement.

## 4. Layer 3: planar Weyl lemma

The new analytic core is a planar Weyl lemma for the `∂̄`-operator.  Let `D` be a disk
(or bounded open disk) in `ℂ`.  A continuous `ℂ`-linear functional

```text
T : C_c^∞(D, ℂ) → ℂ
```

is viewed as a functional on compactly supported smooth `(0,1)`-forms via
`g ↦ g dz̄` (or equivalently, keep the coefficient-function convention and fix the
constants once and for all).  If

```text
T(∂̄ φ) = 0    for all φ ∈ C_c^∞(D, ℂ),
```

then there is a holomorphic function `h : D → ℂ` such that, for all
`g ∈ C_c^∞(D, ℂ)`,

```text
T(g) = ∬_D h(z) g(z) dx dy
```

(up to the fixed normalization determined by `dz ∧ dz̄ = -2i dx ∧ dy`).

Equivalently, the holomorphic 1-form `h(z) dz` represents `T`.

### Proposed formalization route

A radial mollification proof avoids Sobolev spaces and Fourier series:

- choose a fixed radial smooth bump `ψ` with integral `1` and support in a small ball;
  let `χ_ε` be the radius-`ε` rescaling of such a bump;
- define `h_ε(z) = T(χ_ε(· - z))` on the part of `D` where the support stays in `D`;
- use `T(∂̄φ) = 0` to show `∂̄ h_ε = 0`, hence `h_ε` is holomorphic;
- use the mean-value property of holomorphic functions with the fixed radial `ψ` to
  rewrite `h_ε(z)` as `T((χ_ε * ψ)(· - z))`, which converges locally uniformly as
  `ε → 0`;
- pass to the limit in the distribution identity
  `T(g) = lim_ε ∬ h_ε g dx dy`.

The precise statement must include a continuity/boundedness hypothesis on `T`.
The convenient minimal hypothesis is local sup-norm boundedness: for every compact
`K ⊆ D` there is `C` with `|T(g)| ≤ C ‖g‖_∞` for all `g` supported in `K`.  Without
such a hypothesis, Weyl’s lemma is false for arbitrary algebraic linear functionals.
This `C^0` hypothesis is enough for the radial-mollifier proof, because the
mollification identity only uses uniform convergence `χ_ε * ψ → ψ` in sup norm; no
`C^k` seminorm is needed.  The exact Lean interface and the remaining details are
recorded in §6.

This layer is independent of Layer 1 and can be developed in parallel with it.

## 5. Layer 4: assembling the injection `(Ȟ¹(O_X))^* ↪ H⁰(X, Ω¹_X)`

Let `λ ∈ (Ȟ¹(O_X))^*`.  For each chart disk `V_i`, define

```text
T_i(ω) = λ([c(ω)])    for ω ∈ C_c^∞(V_i, (0,1)).
```

By Layer 2, `T_i` is complex-linear and annihilates `∂̄ φ` for all
`φ ∈ C_c^∞(V_i, ℂ)`.  The key technical point, not automatic from finite-dimensionality
of `Ȟ¹(O_X)`, is:

- **boundedness/continuity of `T_i`.**  A linear functional on an infinite-dimensional
  test space need not be continuous merely because the target `Ȟ¹(O_X)` is
  finite-dimensional.  One must either work with the bounded Čech model `H1Bdd` and
  `jBdd_bijective` together with an explicit estimate for the local `∂̄`-solution, or
  prove directly that the local representatives of `λ` are bounded in the relevant
  `C^k` seminorm.  This should be settled before or together with Layer 3 because it
  determines the exact hypotheses of the planar Weyl lemma.

Once `T_i` is known to satisfy the hypotheses of Layer 3, there is a holomorphic
function `h_i` on `V_i` representing `T_i`.  On an overlap `V_i ∩ V_j`, let
`z' = τ_ij(z)`.  Under the coordinate change,

```text
dz̄' = conj(τ_ij'(z)) dz̄,        dx' dy' = |τ_ij'(z)|² dx dy.
```

If a local `(0,1)`-form is `g(z) dz̄` in chart `i` and `g'(z') dz̄'` in chart `j`, then
`g'(z') = g(z) / conj(τ_ij'(z))`.  Comparing the integral representations of the same
functional on the overlap gives

```text
∬ h_i(z) g(z) dx dy
  = ∬ h_j(τ_ij(z)) g'(τ_ij(z)) dx' dy'
  = ∬ h_j(τ_ij(z)) (g(z) / conj(τ_ij'(z))) |τ_ij'(z)|² dx dy
  = ∬ h_j(τ_ij(z)) g(z) τ_ij'(z) dx dy.
```

Hence

```text
h_i(z) = h_j(τ_ij(z)) * τ_ij'(z).
```

Thus the local coefficients satisfy the cotangent transition law of Layer 1 and define a
global holomorphic 1-form `ω_λ ∈ H⁰(X, Ω¹_X)`.  The assignment `λ ↦ ω_λ` is
complex-linear.

Injectivity: if `ω_λ = 0`, then all `T_i` vanish on `C_c^∞(V_i, (0,1))`.  By the spanning
property in Layer 2, the compactly supported local classes span `Ȟ¹(O_X)`, so `λ = 0`.
Therefore

```text
Φ : (Ȟ¹(O_X))^*  ↪  H⁰(X, Ω¹_X)
```

is injective.  Combining with Layer 1 and finite-dimensionality gives the desired bound

```text
finrank ℂ Ȟ¹(O_X) ≤ finrank ℂ H⁰(X, Ω¹_X) ≤ g_alg.
```

## 6. Formalization prerequisites

This section records the interfaces that are implicit in Layers 1–4 but are not yet
available in the code.  They are the first things to settle before the module order in
§7 can be followed literally.

### 6.1 Exact objects and cover discipline

The note uses `H⁰(X, Ω¹_X)` before defining it.  For the genus bound the economical
choice is the fixed-cover chart-family model `HoloOneForm 𝒟` on the same cover as the
Čech group, namely `𝒟.innerFiniteCover`.  Write `V_i = 𝒟.innerDisk i`,
`ψ_i = extChartAt 𝓘(ℂ) (𝒟.center i)`, and `τ_ij = ψ_j ∘ ψ_i⁻¹`.  An element of
`HoloOneForm 𝒟` is a family

```text
h_i : ψ_i(V_i) → ℂ
```

of holomorphic functions satisfying

```text
h_i(z) = h_j(τ_ij(z)) * D(τ_ij)(z)(1)
```

on every overlap `ψ_i(V_i) ∩ ψ_j(V_j)`.  The chart transition is biholomorphic, so its
derivative is a unit; the transition law is therefore consistent and defines the
cotangent transition.  The module should provide the complex vector-space structure,
the evaluation/restriction API, and the chart-coefficient identification.

This model is enough for the desired inequality.  If an isolating refinement or a
different chart-disk cover is used later, either prove cover independence of
`HoloOneForm` as well, or stay on the fixed cover.  The existing
`analyticGenus_eq_finrank_cechH1_ODZero_of_chartDiskCover` transfers only the `H¹` side.

Standing assumptions for this section: `[T2Space X] [CompactSpace X] [ConnectedSpace X]
[IsManifold 𝓘(ℂ) ω X]`, with a fixed `ChartDiskCover X`.

### 6.2 Layer 1: the differential-order bridge to `canonicalDivisorOf`

Fix a nonzero algebraic differential `ω₀ : Ω[MeroField X⁄ℂ]` and put
`K_alg = canonicalDivisorOf hω₀`.  Let `g_{0,i}` be the chart coefficient of `ω₀` on
`V_i`; it is meromorphic, not generally holomorphic.  For `η ∈ HoloOneForm 𝒟` with
holomorphic coefficients `h_i`, the quotients `h_i / g_{0,i}` transform by the same
cotangent factor in numerator and denominator, hence agree on overlaps and glue to a
global meromorphic function.  Concretely, they define a `MeroFun X` modulo `GermEq`,
whose class `f_{η/ω₀} ∈ MeroField X` satisfies

```text
orderAt_P(f_{η/ω₀}) = ord_P(η) - K_alg(placeAt P) ≥ -K_alg(placeAt P).
```

Here `ord_P(η)` denotes the order of any chart coefficient of `η`; it is well defined
because chart-transition derivatives are units.

The key identification is

```text
ord_P(g_{0,i}) = (placeAt P).ordDifferential ω₀ = K_alg(placeAt P).
```

To prove it, write locally `ω₀ = c · d(u_P)` with
`c = (placeAt P).differentialCoeff ω₀` and `u_P` an algebraic uniformizer of analytic
order `1`.  Use `toPlace_chart_analyticAt` to compare the canonical chart at `P` with the
place chart at `placeAt P`; after passing to the chosen uniformizer (which differs from
the place chart coordinate by a unit), `ramificationIndex_eq_one` together with
`orderAtInt_eq_placeAt_ord` gives `orderAtInt_P(u_P) = 1`.  Reading `u_P` in the
canonical chart therefore gives an analytic function with a simple zero.  Its derivative
at the chart center is a unit by `deriv_ne_zero_of_analyticAt_meromorphicOrderAt_one`
(or `meromorphicOrderAt_deriv_eq_sub_one`).  Since the chart coefficient of `d(u_P)` is
this unit, the chart coefficient of `ω₀` is `c` times a unit and has order
`ord_P(c) = (placeAt P).ordDifferential ω₀`.

Thus no global meromorphic 1-form type beyond the local chart coefficients is needed:
only `MeroFun` and the existing function-order dictionary are used.  The case
`g_alg = 0` is included: `HoloOneForm 𝒟` may be zero while `riemannRochSpace K_alg = 0`.

### 6.3 Closed range, normed `H1Bdd`, and a bounded local `∂̄` operator

The current `H1Bdd` type carries only a module structure.  The norm needed for `T_i`
comes directly from the finite-dimensionality already proved in `CechBound`, without
proving a separate general closed-range theorem:

- Let `E = Z1Bdd 𝒟` and let
  `M = range (deltaBdd 𝒟 : BddCochain0 𝒟 →L[ℂ] Z1Bdd 𝒟)`.  Both `BddCochain0 𝒟` and
  `E` are Banach spaces.
- `finiteDimensional_H1Bdd_chartDisk` gives `dim(E / M) < ∞`.  Choose a
  finite-dimensional algebraic complement `W` with `E = M ⊕ W`
  (`Submodule.exists_isCompl`; `W` is finite-dimensional because `E / M` is).
- The map

  ```text
  T̃ : BddCochain0 𝒟 × W → E,    (u, w) ↦ deltaBdd 𝒟 u + w
  ```

  is a continuous linear bijection between Banach spaces.  Mathlib's
  `ContinuousLinearMap.isOpenMap` (the Banach open mapping theorem) makes `T̃` a
  homeomorphism, so `M = T̃(BddCochain0 𝒟 × {0})` is closed.
- Once `M` is closed, the quotient normed-group/normed-space instances for
  `H1Bdd 𝒟 = E ⧸ M` apply automatically (`Submodule.Quotient.normedAddCommGroup`
  and `normedSpace`).  Hence any linear functional on `H1Bdd` is continuous; for
  `λ : (CechH1 (analyticODSheaf 0) 𝒟.innerFiniteCover)^*`, the pullback
  `λ' = λ ∘ jBdd` is continuous on the finite-dimensional normed space `H1Bdd`.

On the analytic side, the local data needed for `T_i` are compactly supported in a
chart disk.  Read such a form in each chart `j`: its coefficient is compactly supported
and smooth on `ℂ`, so the explicit Cauchy transform
`PlanarDbarDisk.cauchyTransform` (equivalently `dbar_solvable_of_compactSupport`) gives
a local solution `v_j`.  Add to `PlanarDbarBounded.lean` (or extend
`PlanarDbarDisk.lean`):

- complex-linearity of `cauchyTransform` (the existing `cauchyTransform_smul` is stated
  for real scalars only);
- a local sup-norm estimate `‖cauchyTransform g‖_∞ ≤ C_K ‖g‖_∞` when `tsupport g ⊆ K`;
- the resulting chosen compact-support solution operator.

Then `c(ω)_{ij} = v_j - v_i` is a holomorphic cocycle whose sup norm is bounded by
`C ‖ω‖_∞` (the chart-transition factors are bounded on the compact support), so the map
from test functions to `Z1Bdd` is continuous.  Together with the norm above, this proves
the sup-norm bound for `T_i` required in §6.5.  These two requirements are not
alternatives.  `dbar_solvable_open_disk` is not needed for these compactly supported
pieces; it remains a useful general existence statement.

### 6.4 Layer 2: the spanning/partition-of-unity lemma

The sketch in Layer 2 should be a concrete lemma.  Choose a smooth partition of unity
`ρ_k` on the compact space `X`, subordinate to the inner cover `{V_k}` (Mathlib's
`Mathlib.Geometry.Manifold.PartitionOfUnity`; `PlanarCousin.exists_partition_of_unity`
is the ball-level prototype).  For a holomorphic cocycle `c` with components `c_ij`, set

```text
s_i = ∑_k ρ_k c_{ki}    on V_i,
```

using the convention that `c_{ki}` is defined on `V_i ∩ V_k` and extended by zero
outside `V_k`.  The support condition `tsupport ρ_k ⊆ V_k` makes each term smooth across
the boundary of `V_k`.  With the sign convention of `cechDelta1`, the cocycle identity
gives

```text
s_j - s_i = c_ij    on V_i ∩ V_j.
```

Then `η_i = ∂̄ s_i` satisfies `η_j = η_i` on overlaps, because `∂̄ c_ij = 0`, so the
`η_i` glue to the local chart data of a global smooth `(0,1)`-form `η`.  Decompose

```text
ω_k = ρ_k η,
```

with each `ω_k` compactly supported in `V_k`.  Define local solutions for `η` by summing
the chosen compact-support solutions for the pieces `ω_k`; then `v_j - s_j` is
holomorphic on every `V_j`, so the cocycle of `η` differs from `c` by a coboundary, and
additivity of the local-solution construction gives the class identity

```text
[c] = ∑_k [c(ω_k)].
```

This proves that the classes of compactly supported local data span `H¹`.  A full
global smooth-form type is optional: the chart-family data and the chartwise additivity
lemma are enough; if a global type is introduced, it is the glued family `η_i`.

### 6.5 Layer 3: exact Weyl-lemma interface

Define a test-function type (or the equivalent predicate formulation) for smooth
functions with compact support in `D`.  The minimal interface for the planar Weyl lemma
is a complex-linear functional

```text
T : C_c^∞(D, ℂ) →ₗ[ℂ] ℂ
```

satisfying local sup-norm boundedness

```text
hT : ∀ K ⊆ D, IsCompact K →
  ∃ C, ∀ g, ContDiff ℝ ⊤ g → tsupport g ⊆ K → ‖T g‖ ≤ C * ‖g‖_∞
```

and annihilation of `∂̄`-exact test functions

```text
hann : ∀ φ, ContDiff ℝ ⊤ φ → tsupport φ ⊆ D → T (∂̄ φ) = 0.
```

The conclusion is

```text
∃ h : ℂ → ℂ, DifferentiableOn ℂ h D ∧
  ∀ g, ContDiff ℝ ⊤ g → tsupport g ⊆ D →
    T g = ∫ z in D, h z * g z ∂volume,
```

with uniqueness of `h`.  The constants are fixed by the normalization in Layer 3
(`dz ∧ dz̄ = -2i dx ∧ dy`).

The radial-mollifier proof should be recorded precisely:

- choose a fixed radial smooth bump `ψ` with integral `1` and small support;
- define `h_ε(z) = T(χ_ε(· - z))` for `z` such that the support of `χ_ε(· - z)`
  lies in `D`, and prove `∂̄ h_ε = 0` using `hann`;
- use the mean-value property of the holomorphic `h_ε` to write

  ```text
  h_ε(z) = ∫ h_ε(w) ψ(w - z) dw = T((χ_ε * ψ)(· - z));
  ```

- let `ε → 0`; `χ_ε * ψ → ψ` uniformly on compact subsets of `D`, so the sup-norm
  bound `hT` gives local uniform convergence of `h_ε` to
  `h(z) = T(ψ(· - z))`, which is then holomorphic;
- prove the distribution identity `T(g) = lim_ε ∫ h_ε g` from the same sup-norm
  bound and pass to the limit.

Montel compactness is not needed.  The boundary issue is handled by working on compact
subsets of `D` and taking the local limit.  Uniqueness follows because a holomorphic
function is determined by its mean values against radial test functions.

### 6.6 Layer 4: overlap comparison and assembly

For `λ ∈ (Ȟ¹(O_X))^*` and `ω ∈ C_c^∞(V_i, (0,1))`, define

```text
T_i(ω) = λ([c(ω)]).
```

Section 6.3 gives the sup-norm bound for `T_i`, and §6.4 gives
`T_i(∂̄ φ) = 0` for `φ ∈ C_c^∞(V_i, ℂ)` (extend `φ` by zero to `X`).  Section 6.5
therefore produces `h_i` holomorphic on `V_i` with
`T_i(ω) = ∫ h_i(z) g(z) dx dy` for `ω = g dz̄`.

On `V_i ∩ V_j`, both `T_i` and `T_j` are defined on forms supported in the overlap and
agree there, since both are `λ([c(ω)])` for the same global compactly supported form.
Restricting to small chart disks inside `V_i ∩ V_j` and using the uniqueness part of §6.5
gives

```text
h_i(z) = h_j(τ_ij(z)) * τ_ij'(z).
```

Thus the `h_i` define an element of `HoloOneForm 𝒟`.  Injectivity of the resulting map
`λ ↦ (h_i)` follows from the spanning lemma: if all `h_i = 0`, then all `T_i` vanish, so
`λ` annihilates every compactly supported local class, and §6.4 implies `λ = 0`.
Finite-dimensionality then yields

```text
finrank ℂ Ȟ¹(O_X) ≤ finrank ℂ H⁰(X, Ω¹_X) ≤ g_alg.
```

## 7. Module layout and implementation order

All modules below are now implemented under `lean/FLTForHuman/RiemannSurface/`:

- `PlanarDbarBounded.lean` — complex-linearity and sup-norm estimates for
  `cauchyTransform`, and the compact-support solution operator (step 1).
- `HoloOneForm.lean` — fixed-cover holomorphic 1-forms and the algebraic bound
  `finrank H⁰(X, Ω¹_X) ≤ g_alg`, including the differential-order bridge to
  `canonicalDivisorOf` / `Place.differentialCoeff` (step 3).
- `PlanarWeyl.lean` — the exact `C^0`/sup-norm planar Weyl lemma with uniqueness
  (step 4).
- `CechDolbeaultLocal.lean` — Layer 2: the partition-of-unity splitting, compactly
  supported local classes, additivity/spanning, and the bounded map
  `C_c^∞(V_i) → Z^1_bdd` (step 5).
- `AnalyticSerreDuality.lean` — Layer 4: assembly of the injection and the resulting
  analytic genus upper bound; twisting to arbitrary divisors remains a later
  extension (step 6).

Changes to existing modules:

- `CechBound.lean` — the closed-range lemma and the resulting normed
  `H1Bdd` instances from §6.3 (step 2).

Implementation order (all steps complete):

1. `PlanarDbarBounded.lean` (or extend `PlanarDbarDisk.lean`): prove complex-linearity
   and sup-norm estimates for `cauchyTransform`, and expose the compact-support
   solution operator.
2. `CechBound.lean`: prove `IsClosed (range (deltaBdd 𝒟))` by the finite-dimensional
   quotient argument in §6.3, and derive the `NormedAddCommGroup` / `NormedSpace`
   instances on `H1Bdd 𝒟`.
3. `HoloOneForm.lean`: define fixed-cover holomorphic 1-forms, prove the algebraic bound
   `finrank H⁰(X, Ω¹_X) ≤ g_alg`, and supply the differential-order bridge in §6.2.
4. `PlanarWeyl.lean`: prove the planar Weyl lemma for the exact interface in §6.5,
   including uniqueness.
5. `CechDolbeaultLocal.lean`: prove the partition-of-unity spanning lemma, define the
   compactly supported local class map, and prove its boundedness in the sup norm.
6. `AnalyticSerreDuality.lean`: assemble the injection
   `(Ȟ¹(O_X))^* ↪ H⁰(X, Ω¹_X)` and the resulting analytic genus upper bound.

The unconditional restatements of the conditional theorems in `AnalyticRR.lean`
(`analyticGenus_eq_genus_of_finrank_le`, `analytic_riemannRoch_analyticGenus`,
`analyticWeierstrassGaps_card_eq_analyticGenus`) are provided in
`AnalyticSerreDuality.lean`.  Twisting by `O_X(D)` and proving the full Forster §17
residue pairing can follow as a separate extension.

Verification conventions are the same as for the other Reserve Riemann-surface modules:
targeted edit-loop and single-module builds under the two-minute cap, no tree-wide
`lake build`, no `sorry`/new axioms, and `#print axioms` on the main capstone theorems.

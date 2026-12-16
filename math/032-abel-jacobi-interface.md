# Abel–Jacobi, the period dictionary, and the bridge between the two presentations

Thirty-second of the `math/` notes. This note records, in mathematics only, the Abel–Jacobi
interface, the Hodge-theoretic content of the converse of Abel's theorem, the obstruction met
when trying to identify the algebraic and analytic presentations of a modular curve, and the
mathematical plan for the period dictionary and the chart/path bridge.

It contains no formalization status and no module layout. The question throughout is the
mathematical one: what data and what identities are needed to pass between the algebraic
presentation of a curve by places and divisors and the analytic presentation by a quotient of
the upper half-plane?

## 0. The principal conclusions

1. **Converse Abel is Hodge-theoretic.** For a compact Riemann surface `X`, a degree-zero
   divisor is principal if and only if its Abel–Jacobi class is zero. The forward direction is a
   fibre/monodromy argument. The converse direction is the identification
   `Pic⁰(X) ≅ H⁰(X,Ω¹)^* / Λ`; its proof uses a third-kind differential, the Riemann bilinear
   relation, the Lagrangian/positivity property of the period subspace of holomorphic forms,
   and exponentiation. Equivalently, it is the comparison
   `Pic⁰(X) ≅ H¹(X,O_X)/H¹(X,ℤ) ≅ H^{0,1}(X)/H¹(X,ℤ)` obtained from the exponential sequence,
   Serre duality and the Hodge decomposition. The statement mentions only integrals of
   holomorphic forms, but its sufficiency is a Hodge-theoretic comparison.

2. **A trace-of-pullback proof of Hecke equivariance is not a proof of converse Abel.** The trace
   argument for a finite correspondence `X ← Y → X` proves functoriality of the Abel–Jacobi map
   once the Jacobian is already defined: it lifts paths, takes traces of pullbacks of holomorphic
   forms, and checks that closed lifts push forward to closed cycles. It avoids Hodge theory
   because it proves only an equality in a given Jacobian. It says nothing about the kernel of
   the Abel–Jacobi map or about principal divisors, and therefore cannot replace the converse
   theorem.

3. **The bridge is a dictionary, not another converse Abel theorem.** A general converse Abel
   theorem for compact Riemann surfaces does not construct the identification between the
   analytic quotient `Γ\ℍ*` and the algebraic curve with its places and divisors. Three pieces
   must be supplied: a differential dictionary `Φ : S₂(Γ) ≅ H⁰(X,Ω¹)`, a value/chart
   compatibility of the place map `π : ℍ → X`, and the exact projected-segment identity
   `∫_{σ} Φ(f) = ∫ f dτ`. Once these exist, the general converse Abel theorem gives the modular
   converse Abel theorem without a separate modular Riemann bilinear block or multiplier chain.

4. **The differential dictionary is the more mechanical half; the chart/path dictionary is the
   uncertain half.** The differential dictionary is q-expansion algebra (Rankin–Cohen brackets for
   `q dt/dq`, weight bookkeeping, cuspidal clearing, generalization from level `Γ₁` to `Γ_H`).
   The chart/path dictionary is elementary in mathematical content (local charts, local branches,
   path integration, chain rule), but it is the place where the valuation-level presentation of
   the curve meets the analytic one; several naive formulations are literally false.

5. **The algebraic place space already carries its compact Riemann surface structure.** For a
   function field `F` of one variable over `ℂ`, the set of places of `F` is a compact connected
   Riemann surface, with the chart at a place given by a local uniformizer of `F`. Therefore the
   bridge does not need a second manifold `Γ\ℍ*` compared with the place surface: it needs the
   map `π : ℍ → X_alg` to be holomorphic into the existing charts of the place surface, and then
   the pullback/path identities along `π`.

## 1. The interface and the Abel criterion

### 1.1 Curves, places and divisors

Let `K` be an algebraically closed field of characteristic `0` and `F` a function field in one
variable over `K`: some `x ∈ F` is transcendental over `K` and `[F : K(x)]` is finite. A place
of `F` over `K` is a discrete valuation ring `O_v ⊂ F` containing `K` with fraction field `F`;
write `ord_v` for its normalized valuation and `Res_v` for residues of differentials. Let

```text
Div(F) = ⨁_v ℤ·v,        Div⁰(F) = { D = Σ n_v v : Σ n_v = 0 },
Prin(F) = { div(f) : f ∈ F^× },
Pic⁰(K,F) = Div⁰(F)/Prin(F).
```

When `K = ℂ` and `X` is the compact Riemann surface whose meromorphic function field is `F`:
places are points of `X`, `F = ℂ(X)`, and

```text
V = H⁰(X, Ω¹),      g = dim_ℂ V.
```

The period pairing is

```text
H₁(X,ℤ) × V → ℂ,      (γ, ω) ↦ ∫_γ ω.
```

Its adjoint `H₁(X,ℤ) → V^*` has image the **period lattice** `Λ ⊂ V^*`:

```text
Λ = im( H₁(X,ℤ) → V^* ),      γ ↦ ( ω ↦ ∫_γ ω ).
```

### 1.2 The Abel–Jacobi map and its criterion

For a base point `P₀ ∈ X` and a degree-zero divisor `D = Σ_v n_v v`, the **Abel–Jacobi class**

```text
AJ(D) = ( ω ↦ Σ_v n_v ∫_{P₀}^{v} ω ) ∈ V^* / Λ
```

is the class modulo `Λ` of the linear functional obtained by integrating from `P₀` to the
support of `D`. It is independent of the chosen paths modulo `Λ`, additive in divisor chains,
and well defined on divisor classes exactly by the forward direction of Abel's theorem.

**(Ab) Abel's criterion.** For every `D ∈ Div⁰(F)`:

```text
D ∈ Prin(F)   ⟺   AJ(D) = 0   in   V^*/Λ.
```

The two implications are:

* **Forward Abel** `(C₀)`: if `D = div(f)`, then `AJ(D) = 0`, i.e. `AJ(D) ∈ Λ`.
* **Converse Abel** `(C₁)`: if `deg D = 0` and `AJ(D) ∈ Λ`, then `D = div(f)` for some
  `f ∈ F^×`.

The **uniformization** is the assertion that `AJ` induces an isomorphism

```text
(U)      Pic⁰(ℂ,F)  ≅  V^* / Λ .
```

Equivalently, `(U)` is the conjunction of `(Ab)` and the surjectivity of `AJ` (together with the
fact that `Λ` is a full lattice in `V^*`, i.e. free of rank `2g`, discrete and `ℝ`-spanning
`V^*`).

Some arithmetic consequences of `(U)` and lattice algebra are worth naming, though they are not
the subject of the bridge:

* `(T)`: the `n`-torsion of `Pic⁰` has order `n^{2g}`;
* `(D)`: `Pic⁰` is divisible;
* `(F)`: `Pic⁰[n]` is finite;
* `(C)`: a correspondence acting trivially on `V` acts trivially on `Pic⁰`.

They follow from the torus presentation `V^*/Λ` and the change-of-variables identity for
divisor-level correspondence actions.

### 1.3 Forward Abel

Let `f ∈ F^×` and `D = div(f) = Σ_v ord_v(f) v`. Then

```text
D = f^*(0) − f^*(∞)
```

is the difference of two fibres of the rational map `f : X → ℙ¹`. For nearby values `t, t′`,
the fibres `f^*t` and `f^*t′` are homologous: the preimage of a path from `t` to `t′` is an
annulus whose boundary consists of the two fibres. Hence `AJ(f^*t) − AJ(f^*t′)` is a sum of
loop integrals of holomorphic forms, i.e. lies in `Λ`. Thus `t ↦ AJ(f^*t)` is locally constant
modulo `Λ` off the finitely many critical values of `f`. Since the complement of a finite set in
`ℙ¹` is connected, it is globally constant there, and its limits at `0` and `∞` give

```text
AJ(D) = 0 ∈ V^*/Λ.
```

No bilinear relation enters this direction.

### 1.4 The two directions have different mathematical content

The forward direction is a fibration/monodromy argument about fibres of a function. The converse
direction is the genuinely Hodge-theoretic comparison between period data and principal
divisors. This asymmetry is fundamental for the bridge problem: a topological or trace-of-pullback
proof of a statement about `AJ` on divisor chains does not address the converse.

## 2. Why converse Abel is Hodge-theoretic

### 2.1 The Hodge-theoretic form of the statement

On a compact Riemann surface `X` of genus `g`, Hodge theory gives the decomposition

```text
H¹(X,ℂ) = H^{1,0}(X) ⊕ H^{0,1}(X),      H⁰(X,Ω¹) = H^{1,0}(X).
```

The period map is the map `H₁(X,ℤ) → H^{1,0}(X)^*`; its image `Λ` is a full lattice, and the
analytic Jacobian is

```text
J(X) = H^{1,0}(X)^* / Λ.
```

The exponential sequence

```text
0 → ℤ → O_X → O_X^* → 1
```

gives

```text
Pic⁰(X) ≅ H¹(X,O_X) / H¹(X,ℤ).
```

By Serre duality and the Hodge decomposition,
`H¹(X,O_X) ≅ H^{0,1}(X) ≅ H^{1,0}(X)^*`, so `Pic⁰(X)` and `J(X)` are the same complex torus.
Converse Abel is precisely the assertion that the Abel–Jacobi map on degree-zero divisors induces
this isomorphism. In other words:

```text
AJ : Div⁰(X)/Prin(X)  ⟶  V^*/Λ
```

is an isomorphism of groups. The hypothesis `AJ(D) ∈ Λ` is a condition on the periods of
holomorphic `1`-forms — on `H^{1,0}` — and the conclusion `D ∈ Prin(X)` is the assertion that
the kernel of this Hodge-theoretic period map is exactly the principal divisors. The statement is
therefore about the comparison of the algebraic divisor group with the Hodge period torus, not
about a purely topological invariant.

### 2.2 The bilinear relation and the Lagrangian period subspace

Choose a symplectic basis `A₁, …, A_g, B₁, …, B_g` of `H₁(X,ℤ)` and write

```text
Ω(ω) = ( (∫_{A_j} ω)_j , (∫_{B_j} ω)_j ) ∈ ℂ^{2g}.
```

Let `W = Ω(V)` be the space of period vectors of holomorphic `1`-forms. The Riemann bilinear
relations say:

* for a third-kind form `η` with residue divisor `D = Σ n_v v` (`Res_v η = n_v`) and every
  holomorphic `ω`, the symplectic pairing
  `⟨(a,b),(c,d)⟩ = b·c − a·d` satisfies

  ```text
  ⟨Ω(η), Ω(ω)⟩ = 2πi · AJ(D)(ω).
  ```

* `W` is isotropic: for holomorphic `ω, ω′`,
  `⟨Ω(ω), Ω(ω′)⟩ = 0` (Riemann's first relation);
* `W` has real dimension `2g`, half of `dim_ℝ ℂ^{2g}`: positivity of the Hodge–Riemann form
  `i⟨conj Ω(ω), Ω(ω)⟩ > 0` for `ω ≠ 0` (together with the injectivity of `ω ↦ Ω(ω)`) makes the
  period map injective and `W` a maximal isotropic, i.e. Lagrangian, subspace of
  `(ℂ^{2g}, ⟨·,·⟩)`. Hence

  ```text
  W^⊥ = W.
  ```

The positivity is an independent analytic input; it is proved by the maximum modulus principle
for a primitive of a suitable linear combination of holomorphic forms.

### 2.3 Converse Abel by normalization of a third-kind form

Let `D ∈ Div⁰(F)` and suppose `AJ(D) ∈ Λ`. Choose `w ∈ ℤ^{2g}` representing `AJ(D)` under the
identification `Λ = { ω ↦ ⟨w, Ω(ω)⟩ : w ∈ ℤ^{2g} }`, and set `v = 2πi w`. Then

```text
2πi · AJ(D)(ω) = ⟨v, Ω(ω)⟩   for every holomorphic ω.
```

Choose a third-kind differential `η` with residues `n_v` at the points of `D`. Such an `η`
exists because the only obstruction to prescribing residues is that their sum, `deg D`, must
vanish; this is Riemann–Roch plus the residue theorem.

The bilinear relation gives

```text
⟨Ω(η), Ω(ω)⟩ = 2πi · AJ(D)(ω) = ⟨v, Ω(ω)⟩
```

for all `ω ∈ V`, so `Ω(η) − v ∈ W^⊥ = W`. Hence there exists a holomorphic differential `ζ`
with

```text
Ω(η − ζ) = v ∈ 2πi ℤ^{2g}.
```

Since `A₁, …, B_g` generate `H₁(X,ℤ)`, every loop period of `η − ζ` is an integral multiple of
`2πi`. Exponentiating a primitive of `η − ζ` gives a single-valued meromorphic function

```text
f = exp( ∫ (η − ζ) )
```

whose divisor is exactly `D`: the simple poles/zeros of the exponent give the coefficients `n_v`,
and the periods in `2πiℤ` make `exp` single-valued around every loop. Therefore `D` is
principal. This proves converse Abel.

The same proof can be read through the exponential sequence: the third-kind form defines a
`∂̄`-closed `1`-form / line bundle, the bilinear normalization is the Hodge-theoretic
orthogonal projection onto the Lagrangian subspace `W`, and exponentiation is the boundary map of
the exponential sequence. The conclusion is the identification `Pic⁰(X) ≅ H¹(X,O_X)/H¹(X,ℤ)`.

### 2.4 The trace-of-pullback Hecke argument does not prove converse Abel

Let `X ←^π₁ Y →^π₂ X` be finite branched coverings from a correspondence. For `η ∈ Ω¹(Y)`, the
trace `Tr_{π₁}(η)` along `π₁` is defined on a disk avoiding the branch locus by summing the
pullbacks along the local inverse branches, and extends holomorphically across branch points: in
local coordinates `z = w^e` and `η = h(w) dw`, the trace is

```text
Σ_{ζ^e=1} h(ζ z^{1/e}) ζ z^{1/e-1} dz
  = Σ_{k≥1} a_{ek-1} z^{k-1} dz,
```

if `h(w) = Σ a_m w^m`, hence is holomorphic at `z = 0`. Define

```text
T^*(ω) = Tr_{π₁}(π₂^* ω),      (T_*) = (T^*)^* on Ω¹(X)^*.
```

For a path `γ` in `X` avoiding the branch locus, lifting it to the `deg π₁` paths
`γ̃₁, …, γ̃_d` on `Y` gives

```text
∫_γ Tr_{π₁}(η) = Σ_i ∫_{γ̃_i} η.
```

If `γ` is closed, the lifts have the same set of endpoints as starting points, so
`Σ_i γ̃_i` is a closed `1`-cycle on `Y`, and its pushforward `(π₂)_*(Σ_i γ̃_i)` is a closed
`1`-cycle on `X`. Applying this to `η = π₂^* ω` shows that `T_*` preserves the period lattice
`Λ`. Applying it to a path from `P₀` to `P` and a generator `P − P₀` gives

```text
AJ(T(D)) = T_*(AJ(D))   in J(X).
```

This is a proof of Hecke equivariance of `AJ` by path lifting and trace of pullbacks. It avoids
Hodge theory because it takes `J(X)` and `Λ` as already given and produces an equality in that
given torus. It has no statement about `AJ(D) = 0` implying `D` principal, no third-kind form,
no bilinear relation and no positivity. It is orthogonal to converse Abel.

### 2.5 The modular Riemann bilinear block is the same Hodge content in modular form

On a modular curve `X = Γ_H\ℍ*`, the modular form of converse Abel can be proved with a
Riemann bilinear relation on a tiled fundamental domain of `Γ_H`. For cusp forms `f, g` of
weight two, integrating over the fundamental set and applying Stokes to the tiled boundary yields

```text
I · pet(f,g) = 1/2 Σ_q conj(per(γ_T q)(f)) · (edge integral of g on the ray)
             + 1/4 Σ_q conj(per(γ_S q)(f)) · (edge integral of g on the arc),
```

where `pet` is the Petersson pairing, `γ_T, γ_S` are the side-pairing cocycles at the two sides
of the fundamental set, and `per` denotes segment periods. This identity is the modular spelling
of the bilinear relation `⟨Ω(η), Ω(ω)⟩ = 2πi·AJ(D)(ω)` on the general curve. The resulting
period-lattice criterion, together with the multiplier/Petersson construction of a meromorphic
function from a divisor, is the modular proof of converse Abel.

Thus:

* the general-curve converse Abel theorem packages the Hodge–Riemann bilinear relation in the
  normalization step of a third-kind form;
* the modular-curve converse Abel proof packages the same bilinear relation as the
  Petersson–period identity on the tiled fundamental set.

The two routes are not one without the other; they are two presentations of the same
Hodge-theoretic core. Building a dictionary and applying the general theorem would reuse the
general Hodge theorem; it does not eliminate Hodge theory from converse Abel, but it removes the
need to re-prove the modular Riemann bilinear block for that criterion.

## 3. The two presentations of a modular curve and the bridge problem

### 3.1 The analytic presentation

Let `Γ = Γ_H(M) ≤ SL(2,ℤ)` be a finite-index congruence subgroup of the modular family, and
`X = Γ\ℍ*` the compactified quotient. Let `S₂(Γ)` be the space of weight-two cusp forms. A
cusp form `f` defines a holomorphic `1`-form `f(τ)dτ` on `ℍ`, invariant under `Γ` because of
weight two; cuspidality means it descends holomorphically to the cusps. The modular **segment
period** is

```text
per(τ₀, τ₁)(f) = ∫_{τ₀}^{τ₁} f(τ) dτ,
```

where the integral is along the geodesic segment in `ℍ`. The modular period lattice is

```text
Λ_Γ = ⟨ per(I, γ·I) : γ ∈ Γ ⟩_ℤ ⊂ S₂(Γ)^*.
```

The analytic presentation is therefore

```text
X^an = Γ\ℍ*,      H⁰(X^an, Ω¹) ≅ S₂(Γ) via f ↦ f dτ,      Λ_Γ ⊂ S₂(Γ)^*.
```

### 3.2 The algebraic presentation

On the other hand, the modular curve has a function field

```text
F = qExpFunctionField_C(Γ) = ℂ · F₀ ⊂ ℂ((q)),
```

where `F₀` is generated by ratios of integral `q`-expansions of modular forms on `Γ`. A place
`v` of `F` is a valuation subring of `F` over `ℂ`; the set of places is a compact connected
Riemann surface `X_alg`, and its points include cusps (the places where the modular invariant
`j` has a pole) and ordinary points in `ℍ`. The algebraic presentation is

```text
F = ℂ(X_alg),      Div⁰(F),      Pic⁰(ℂ,F).
```

There is a place map on the upper half-plane,

```text
π : ℍ → X_alg,      τ ↦ π(τ) = place corresponding to τ.
```

In the analytic model, `π` is induced by `τ ↦ Γ·τ`; in the algebraic model it is characterized by
the order law described below. The map is `Γ`-invariant, its fibres on `ℍ` are the `Γ`-orbits
(modulo the stabilizer), and it is **not onto all places** until it is extended to the cusps: the
cusps are the places where `j` has a pole.

### 3.3 What the bridge must supply

A full dictionary between the analytic and algebraic presentations consists of the following
data and identities.

**(D1) Differential dictionary.**

```text
Φ : S₂(Γ)  ≅  H⁰(X_alg, Ω¹),
```

a `ℂ`-linear isomorphism sending a cusp form `f` to a holomorphic differential on the algebraic
curve, with the property that along the place map `π` it pulls back to `f dτ`:

```text
π^*(Φ(f)) = f(τ) dτ      on ℍ.
```

**(D2) Place map, values and orders.** For the place map `π : ℍ → X_alg`:

* `π(γ·τ) = π(τ)` for `γ ∈ Γ`;
* for a modular function `x ∈ F` and `τ ∈ ℍ`,
  `ord_τ(x_an) = e_τ · ord_{π(τ)}(x)`, where `e_τ = |Stab_Γ(τ)|/2` is the ramification index
  of the quotient map at `τ` (so `e_τ = 1` off elliptic points, and `e_τ = 2` or `3` at
  elliptic points, since `-1 ∈ Γ`);
* for `x` regular at `π(τ)`, the value `x_{an}(τ)` equals the evaluation of `x` at the place
  `π(τ)`; more generally, the local reading of `x` at `π(τ)` and its analytic value agree where
  the place evaluation is finite;
* `π` is holomorphic from `ℍ` into the compact Riemann surface `X_alg`: for a place
  `v = π(τ₀)` and a local parameter `t_v` at `v` (`ord_v t_v = 1`, `t_v(v) = 0`), the chart
  coordinate

  ```text
  τ ↦ t_v(π(τ)) = (evaluation at π(τ) of t_v)
  ```

  is analytic near `τ₀`, vanishes at `τ₀`, and has zero of order `e_{τ₀}`. Equivalently, the
  chart of `X_alg` centred at `v` composes with `π` to a holomorphic function, and `π` is a
  local biholomorphism off elliptic points and has local model `z ↦ z^{e_τ}` at an elliptic
  point.

**(D3) Path/period identity.** For every `τ₀, τ₁ ∈ ℍ`, the path

```text
σ = π ∘ segment(τ₀, τ₁)
```

is a path in `X_alg` from `π(τ₀)` to `π(τ₁)`, and

```text
∫_σ Φ(f) = ∫_{τ₀}^{τ₁} f(τ) dτ        for every f ∈ S₂(Γ).
```

For the basepoint `I`, this gives

```text
∫_{π ∘ segment(I,τ)} Φ(f) = per(I,τ)(f).
```

The identity is **exact**, with no period correction.

A **minimal bridge** sufficient for the modular converse Abel theorem needs only (D1) with
`Φ` an isomorphism, (D2) enough to make `π` and the paths well-defined (holomorphy on `ℍ`,
fibres equal to `Γ`-orbits, ramification indices), and (D3) for segments from the basepoint `I`.
A **full bridge** additionally identifies the full period lattices,

```text
Φ^* (Λ_alg) = Λ_Γ,
```

and controls arbitrary paths and loops; that is not needed for the criterion.

### 3.4 The difficulties encountered in the bridge search

The bridge search ran into several structural and local obstacles. They are mathematical and
must be distinguished from one another.

#### 3.4.1 Valuation-level versus analytic-level data

The algebraic dictionary initially supplies only valuation-level data:

* the place `π(τ)` is characterized by its valuation ring, its order function and the boundedness
  of modular-function realizations near `τ`;
* for every nonzero modular function `x`, the meromorphic order of its analytic realization on
  `ℍ` is `e_τ · ord_{π(τ)}(x)`.

This gives orders, but not a continuous map into charts, not derivatives, not paths, and not the
actual values of functions at points of the place surface. A value-level theorem (GAGA-type
identification of invariant meromorphic functions with elements of `F`) identifies functions and
their orders or values, but it does not by itself identify charts, derivatives, or paths of the
place surface with the upper half-plane and its segment paths. The analytic charts of the place
surface come from local uniformizers in the function field, not from the coordinate `τ` on `ℍ`.

#### 3.4.2 The naive chart identity is false

A natural first guess is that a chart at the place `π(τ₀)` should send `π(τ)` to `τ` itself:

```text
chart_{π(τ₀)}(π(τ)) = τ.
```

This is false in several ways:

* a chart centred at a point `v` sends `v` itself to `0`, not to a nonzero point. At `τ = τ₀` the
  left side would be `0` while the right side is `τ₀ ∈ ℍ`;
* at an elliptic point, `τ₀`, the local coordinate of `π(τ)` has a zero of order `e_{τ₀} > 1`.
  It behaves like `c·(τ − τ₀)^{e_{τ₀}}` times an analytic unit, not like `τ − τ₀`;
* even away from elliptic points, the relation between the chart coordinate at `v` and the
  upper-half-plane coordinate `τ` is an analytic change of coordinate, not the identity
  `τ − τ₀`; only at `τ₀` do they match up to a nonvanishing derivative.

The correct statement is not an equality with the segment parameter, but an analyticity and
vanishing-order statement for the local parameter pulled back along `π`, exactly as in (D2).

#### 3.4.3 The naive chart reading of a differential is false

A second natural guess is that the chart reading of `Φ(f)` at `π(τ)` evaluated at a complex
number `z` near `τ` equals `f(τ)` (or `f(z)`). This is also false:

* a chart centred at a place `v` has its coordinate origin at `v`; to read a differential at
  `v` one evaluates its chart coefficient at `0` (or near the image of `v`), not at the absolute
  number `τ`;
* a `1`-form transforms by the derivative of the coordinate change. The pullback relation
  `π^*(Φ(f)) = f dτ` involves the derivative of `t_v ∘ π`. At an elliptic point this derivative
  vanishes (the local model is `z ↦ z^{e}`), so no equality of coefficients with `f` can hold
  without the chain-rule factor;
* the correct statement is the differential pullback `π^*(Φ(f)) = f dτ`, which is a statement
  about `1`-forms and their chart readings with Jacobians, not a pointwise equality of functions
  on a neighbourhood of `τ`.

#### 3.4.4 Missing value compatibility between evaluation and analytic realization

The order law gives `ord_τ(x) = e_τ ord_{π(τ)}(x)`, but to prove that the chart coordinate
`τ ↦ t_v(π(τ))` is analytic one needs to know that the place evaluation of `t_v` at `π(τ)`
agrees with the analytic value of the corresponding modular function `t_v` at `τ` (where it is
defined). This value-level compatibility is not a consequence of the order law alone. It requires
the uniqueness of the `ℂ`-algebra evaluation map on the valuation ring of a rational place and the
fact that the analytic realization of modular functions is compatible with addition,
multiplication and constants. Only after this identification can the order law be applied to the
chart coordinate and conclude that `τ ↦ t_v(π(τ))` is analytic of order `e_τ`.

#### 3.4.5 Local branch and chart-source membership

Even with the chart coordinate analytic, one must show that `π(τ)` actually lies in the chart
neighbourhood of `v = π(τ₀)` and equals the local inverse branch of the chart:

```text
π(τ) = chart_v^{-1}( t_v(π(τ)) )
```

for `τ` near `τ₀`. This is a local identity of places, and it uses the uniqueness of the place
with a given value of a local uniformizer (local branch uniqueness). Without it, the composite
of `π` with a chart is merely a function on `ℍ`; to prove `π` is holomorphic into `X_alg` one
must also know that this function is the chart reading of `π(τ)` and that `π(τ)` remains in the
chart source. This is a genuine local analytic step, not a formal consequence of the order law.

#### 3.4.6 Scope inflation of the full bridge

The full bridge asks for compatibility along all paths, membership of all loop periods in
`Λ_Γ`, the reverse inclusion of the period lattices, and cusp behavior. Most of this is
unnecessary for the Abel criterion. In particular:

* The modular converse Abel criterion for divisors supported on `π(ℍ)` needs only the exact
  projected segments from the base point `I` to `π(τ)`. The period lattice of the algebraic
  curve absorbs differences of paths; one does not need arbitrary-path compatibility modulo
  `Λ_Γ`.
* Loop periods and the full lattice identification are only needed if one wants a full
  comparison of the two Abel–Jacobi maps as maps on the same torus, or the operator/Hecke
  functoriality in the curve's own period lattice.
* The cusps are not in the image of `π : ℍ → X_alg`. For the criterion on divisors
  `D = Σ_{τ ∈ ℍ} c(τ) π(τ)` of degree zero, no cusp extension is needed. A cusp extension is
  needed for the full comparison or for a map on the compactification.

#### 3.4.7 What went wrong in the earlier bridge formulation

The earlier bridge formulation made four mistakes:

1. **It stated a chart equality with the segment parameter that is false.** Requiring the chart
   at `π(τ(t₀))` to send `π(τ(t))` to the upper-half-plane point `τ(t)` contradicts the chart
   centre and fails at elliptic points, where the chart coordinate has order `e > 1`.
2. **It stated a chart-reading formula for `Φ(f)` that used the wrong chart coordinate and omitted
   the chain rule.** `Φ(f)` is a `1`-form; its chart reading is the coefficient against a local
   coordinate, and the pullback along `π` involves the derivative of the coordinate, which vanishes
   at elliptic points.
3. **It did not establish value compatibility between place evaluation and analytic realization.**
   The order law alone cannot yield holomorphy of the chart coordinate; the missing step is the
   identification of the place's residue evaluation with the analytic value of a modular function
   on its valuation ring, and the local branch/ source membership of `π`.
4. **It aimed at the full comparison and assumed its dictionary predicates as hypotheses instead
   of proving them.** The full comparison includes arbitrary paths, loop periods, cusps and both
   lattice inclusions; the criterion needs much less, and the false predicates made the
   conditional reductions vacuous as a route to the criterion.

The positive lesson is that the place surface already is a compact Riemann surface with
function-field charts. The corrected formulation is local and chart-intrinsic: holomorphy of
`π` into the existing charts, value compatibility, and the pullback/path identity of `Φ`.

## 4. The mathematical plan

### 4.1 Goal A: the differential dictionary `Φ`

**Statement.** There is a `ℂ`-linear isomorphism

```text
Φ : S₂(Γ)  ⟶  H⁰(X_alg, Ω¹)
```

such that, for the place map `π : ℍ → X_alg`, the pullback of the holomorphic `1`-form
`Φ(f)` along `π` is `f(τ) dτ`:

```text
π^*(Φ(f)) = f(τ) dτ      on ℍ.
```

In particular `Φ` is injective (since `f dτ = 0` implies `f = 0`) and, if the dimensions agree
(`dim S₂(Γ) = g(X_alg)`), surjective.

**Construction.** Choose a nonconstant modular function `t ∈ F`. The module of Kähler
differentials `Ω¹(F/ℂ)` is free of rank one over `F`, generated by `dt`. Define

```text
Φ(f) = ( f / (dt/dτ) ) · dt,
```

or equivalently, in the `q`-coordinate,

```text
q dt/dq = (θA · B − A · θB) / B²
```

for a presentation `t = A/B` as a ratio of modular forms `A, B` of the same weight, where
`θ = q d/dq`. The numerator `θA·B − A·θB` is a holomorphic modular form of weight `2k+2`
(the first Rankin–Cohen bracket). Weight bookkeeping shows that `f/(dt/dτ)` is a modular
function; cuspidal vanishing of `f` at the cusps, together with sufficient vanishing of the
denominator, clears the cuspidal poles of the resulting differential. One then obtains a
regular differential at every place of `X_alg` and the pullback relation follows from the chain
rule `dt = (dt/dτ)dτ`.

**Work items.**

1. Prove the general nonconstant-`t` identity expressing `dt/dτ` in terms of the `q`-Euler
   derivative and the Rankin–Cohen bracket, with the correct weight and `q`-expansion.
2. Generalize the construction from level `Γ₁(N)` to the intermediate congruence subgroup
   `Γ_H(M)` (the same `q`-expansion/function-field construction applies whenever
   `Γ₁(N) ≤ Γ_H(M) ≤ Γ₀(N)`).
3. Check that `Φ(f)` is regular at all places, including the cusps, and that the assignment is
   bijective (or at least surjective; injectivity is immediate from `f dτ = 0`).
4. Record the pullback identity `π^*(Φ(f)) = f dτ` as the bridge to the analytic model.

This goal is algebraic `q`-expansion work; it uses no uniformization of the quotient and no
analytic chart dictionary.

### 4.2 Goal B: value compatibility and holomorphy of the place map

**B1. Value compatibility.** For every place `v = π(τ)` with `τ ∈ ℍ` and every modular function
`x ∈ F` that is regular at `v` (i.e. `x ∈ O_v`), the analytical value of `x` at `τ` equals the
residue value of `x` at the place `v`:

```text
x_{an}(τ)  =  eval_v(x)      (x ∈ O_v).
```

More generally, near `τ₀`, the equality holds for all places `π(τ)` in a neighbourhood in which
`x` remains integral, and extends meromorphically where `x` has a pole. The proof uses:

* the uniqueness of a `ℂ`-algebra map from the valuation ring `O_v` to `ℂ` (the residue field is
  `ℂ` for a rational place), and
* the fact that the analytic realization of modular functions is compatible with constants,
  addition and multiplication.

**B2. Chart holomorphy.** Fix `τ₀ ∈ ℍ`, `v = π(τ₀)`, and choose a local parameter `t_v` at `v`
with `ord_v(t_v) = 1`, `t_v(v) = 0`. Consider the chart coordinate

```text
c(τ) = t_v(π(τ)) := eval_{π(τ)}(t_v).
```

Prove:

1. `c` is analytic near `τ₀`, `c(τ₀) = 0`, and its zero order at `τ₀` is
   `e_{τ₀} = |Stab_Γ(τ₀)|/2` (the ramification index of the quotient map; `e = 1` off elliptic
   points, `e = 2` or `3` at elliptic points).
2. For `τ` near `τ₀`, `π(τ)` lies in the chart source at `v` and equals the local inverse branch
   of the chart:
   `π(τ) = chart_v^{-1}(c(τ))`.
3. Consequently `π : ℍ → X_alg` is holomorphic into the existing compact Riemann surface
   structure on the place space. Away from elliptic points it is a local biholomorphism; at an
   elliptic point it has local model `z ↦ z^{e_{τ₀}}` (up to an analytic unit).
4. The fibres of `π` on `ℍ` are the `Γ`-orbits, and `π` is continuous, so the images of
   segments `segment(τ₀, τ₁)` are paths in `X_alg`.

This goal is the local analytic core of the bridge. Its only global input about the target
manifold is the existence of the compact Riemann surface structure and of the function-field
charts on its places; no second manifold or second atlas is introduced.

### 4.3 Goal C: pullback and the exact projected-segment identity

**C1. Pullback of differentials.** For every `f ∈ S₂(Γ)`:

```text
π^*(Φ(f)) = f(τ) dτ      as holomorphic 1-forms on ℍ.
```

In local chart coordinates this is the chain-rule identity: if `u = t_v(π(τ))` is the chart
coordinate, then the chart reading `g(u)` of `Φ(f)` satisfies

```text
g(u) · du/dτ = f(τ),
```

and at a branch point `du/dτ` vanishes to order `e_{τ₀} - 1` while `g` has a compensating zero;
as a statement about `1`-forms the pullback is well defined and holomorphic at elliptic points.

**C2. Projected-segment identity.** For every `τ₀, τ₁ ∈ ℍ`, the path
`σ = π ∘ segment(τ₀, τ₁)` is a path from `π(τ₀)` to `π(τ₁)` in `X_alg`, and for every
`f ∈ S₂(Γ)`:

```text
∫_σ Φ(f) = ∫_{τ₀}^{τ₁} f(τ) dτ.
```

In particular, from the basepoint `I`:

```text
∫_{π ∘ segment(I,τ)} Φ(f) = per(I,τ)(f).
```

**Proof idea.** Use C1 and the change-of-variables formula for path integrals of holomorphic
`1`-forms under the holomorphic map `π`. On a charted piece of the path, both sides are the
integral of `f(τ)dτ` over a subinterval of `segment(τ₀,τ₁)`; at elliptic points the path can be
split at the isolated branch points, where the differential identity still holds. The exactness
(no period correction) is the essential feature: it gives a canonical representative of the
Abel–Jacobi functional at each `τ`.

**Work items.**

1. Prove the local chain-rule identity for the chart reading of `Φ(f)` under `π`.
2. Prove the path-integral change of variables for a holomorphic map between Riemann surfaces,
   in the charted-space language of the place surface and the `ℍ`-segments.
3. Handle the elliptic branch points by passing to `1`-forms or by splitting the path.
4. Define the projected paths `σ_τ` from `I`, and establish the exact segment identity.

### 4.4 Goal D: the modular converse Abel theorem from the dictionary

Assume Goals A–C. Let `c : ℍ → ℤ` be finitely supported and let

```text
D = Σ_{τ ∈ ℍ} c(τ) · π(τ) ∈ Div⁰(X_alg),
```

with `deg D = 0`. Let `per_D ∈ S₂(Γ)^*` be the period functional

```text
per_D(f) = Σ_{τ ∈ ℍ} c(τ) · per(I,τ)(f),
```

and suppose `per_D ∈ Λ_Γ`, where

```text
Λ_Γ = ⟨ per(I, γ·I) : γ ∈ Γ ⟩_ℤ.
```

Then `D ∈ Prin(F)`, i.e. `D` is the divisor of a modular function.

**Proof.**

1. For each `τ`, let `σ_τ = π ∘ segment(I, τ)` be the projected path from `P₀ = π(I)` to
   `π(τ)`. By the projected-segment identity (Goal C),

   ```text
   AJ_{X_alg}(D)(Φ(f)) = Σ_τ c(τ) ∫_{σ_τ} Φ(f) = per_D(f).
   ```

   Therefore, under the dual map `Φ^* : H⁰(X_alg,Ω¹)^* → S₂(Γ)^*`, the Abel–Jacobi functional
   of `D` is represented by `per_D`.

2. Write `per_D = Σ_γ n_γ per(I, γ·I)` (finite sum, `n_γ ∈ ℤ`). For each `γ ∈ Γ`, the
   projected path `σ_{γ·I}` is a loop at `P₀` because `π(γ·I) = π(I)`. Its period against
   `Φ(f)` is `per(I, γ·I)(f)`. Hence the functional

   ```text
   u' = Σ_γ n_γ (f ↦ ∫_{σ_{γ·I}} Φ(f))
   ```

   is a `ℤ`-linear combination of loop integrals on `X_alg`, i.e. lies in the period lattice
   `Λ_alg` of `X_alg` (under the identification `Ω¹(X_alg) = H⁰`). Since `Φ` is an isomorphism,
   `Φ^*` is injective (and in fact an isomorphism), so the functional of `D` equals `u'`.

3. Therefore `AJ_{X_alg}(D) ∈ Λ_alg`. By the general converse Abel theorem on the compact
   Riemann surface `X_alg` (Section 2: third-kind form + Riemann bilinear relation/Lagrangian
   normalization + exponentiation), `D` is principal.

This proves the modular converse Abel theorem from the dictionary and the general converse Abel
theorem. It avoids a separate modular Riemann bilinear/Petersson block and a multiplier chain;
the Hodge input is supplied by the general theorem. No cusp extension, no full loop-period
comparison, and no reverse lattice inclusion is needed.

### 4.5 Goal E (optional): the full dictionary

The following additional statements complete the full bridge; they are not required for Goal D.

**E1. Cusp extension.** Compactify `ℍ` to `ℍ* = ℍ ∪ ℙ¹(ℚ)`. For a cusp `c` of width `w` and
the corresponding cusp place `v_c` of `F`, the local parameter

```text
q_w(τ) = exp(2πi τ / w)
```

after translating `c` to `∞` gives a punctured disk chart. Extend `π` to the cusps by setting
`π(c) = v_c` and prove that the local chart coordinate `t_{v_c}(π(τ))` is a power of `q_w`
times an analytic unit, so that `π : ℍ* → X_alg` is holomorphic at the cusps as well.

**E2. Covering and full lattice comparison.** Remove the finite branch/cusp locus `S` in
`X_alg`. On the complement of `π^{-1}(S)`, the map `π` is a covering onto its image with fibres
the `Γ`-orbits. Path lifting and the identification of the fibres give the full loop-period
comparison:

```text
Φ^*(Λ_alg) = Λ_Γ,
```

and the full segment compatibility for arbitrary paths `τ₀ → τ₁` (not only those from `I`).
This yields the statement that the two period data and the two Abel–Jacobi maps agree in the
strong sense (map-level and lattice-level), which is what a full dictionary or functoriality
statement on the curve's period lattice would require.

**E3. Cusps and divisors.** Extend the divisor/place dictionary to cusps and prove the
corresponding Abel–Jacobi criterion for divisors on the compactified curve. This is not needed
for the criterion on divisors supported on `ℍ`.

## 5. Order of work and what is uncertain

1. **The differential dictionary (Goal A) is the first piece.** It is algebraic `q`-expansion
   work and is useful independently of the chart/path dictionary: it identifies the Hodge
   summand `H⁰(X_alg,Ω¹)` with cusp forms.
2. **The chart/path dictionary (Goals B and C) is the second and load-bearing piece.** The
   first concrete questions are:
   * the exact value-compatibility statement `x_{an}(τ) = eval_{π(τ)}(x)` for regular functions,
     and its proof from the uniqueness of the evaluation map on the valuation ring;
   * the analyticity and vanishing order of `τ ↦ t_v(π(τ))` and the local-branch equality
     `π(τ) = chart_v^{-1}(c(τ))` near `τ₀`;
   * the pullback identity `π^*(Φ(f)) = f dτ` and the path-integral change of variables.
   These are mathematically local but were not proved in the earlier bridge attempt; they are
   where the uncertain cost lies.
3. **Goal D follows once A–C hold.** It gives the modular converse Abel theorem via the general
   converse Abel theorem and the dictionary. It is the validation and reuse goal of the bridge.
4. **Goal E is optional and later.** Cusp extension, covering map, full loop/lattice comparison
   and compactified divisors are extra for a full dictionary; they are not needed for the
   converse criterion on divisors supported on `ℍ`.

### 5.1 What the bridge does and does not remove

* It **does not remove Hodge theory** from converse Abel. The general converse Abel theorem is
  Hodge-theoretic (third-kind form, Riemann bilinear relation, Lagrangian period subspace,
  positivity, exponential sequence). The modular Riemann bilinear/Petersson identity is a
  presentation of the same Hodge content on the modular curve.
* It **does remove the need to reprove the modular Riemann bilinear block** for the modular
  criterion if one builds the dictionary and invokes the general converse Abel theorem.
* It **does add the dictionary problem**: a differential dictionary `Φ`, value/chart
  compatibility of the place map `π`, and the pullback/projected-segment identity. The
  differential dictionary is algebraic; the value/chart compatibility and projected-segment
  identity are the analytic bridge.
* The trace-of-pullback proof of Hecke equivariance is independent of all of this: it proves
  functoriality of `AJ` under correspondences but neither converse Abel nor the dictionary.

### 5.2 Summary of the mathematical obstacles

| obstacle | mathematical nature | corrected formulation |
|---|---|---|
| place map has only valuation/order data | algebraic vs analytic presentation | prove value compatibility `x_{an}(τ)=eval_{π(τ)}(x)` for regular `x` |
| chart centred at `v` vs upper-half-plane coordinate | local analytic coordinate change | `τ ↦ t_v(π(τ))` analytic of order `e_τ`; no equality with `τ` |
| ramification at elliptic points | quotient by a group containing `-1` | local model `z ↦ z^{e_τ}`, `2e_τ = |Stab_Γ(τ)|` |
| `1`-form reading | chart coefficient vs pullback | prove `π^*(Φ(f)) = f dτ` with chain-rule factor |
| local chart source | uniqueness of place from local parameter | prove `π(τ) = chart_v^{-1}(t_v(π(τ)))` near `τ₀` |
| full comparison vs minimal criterion | scope | exact projected segments from `I` suffice; loops/cusps/lattice comparison optional |
| earlier bridge hypotheses | several are false as stated | replace by the intrinsic value/chart pullback statements above |

The plan is therefore a local analytic dictionary plus an algebraic differential dictionary,
with the global Hodge theorem supplied by the general converse Abel theorem. The place surface
already has its compact Riemann surface charts; the bridge is the holomorphy of `π` into those
charts and the pullback identity of `Φ`, not a second uniformization of the curve.

## 6. Confirmation of the plan

The constructions and identities of §4 are valid as stated, with one normalization adjustment in
Goal A/C. The bridge route of §3.3 therefore works mathematically, and §2.5's expectation is
confirmed: the modular converse Abel theorem follows from the dictionary and the general
converse Abel theorem without reproving a modular Riemann bilinear/Petersson relation or a
multiplier chain. The Hodge-theoretic input is still the general converse Abel theorem; what is
removed is its modular re-derivation.

### 6.1 Goal A: the differential dictionary

The dictionary `Φ : S₂(Γ_H(M)) ≃ H⁰(X_H(M), Ω¹)` exists as planned. Its construction is by the
`q`-expansion dictionary at level `Γ_H(M)`: a weight-two cusp form is matched to a holomorphic
differential of the `X_H(M)` function field by its `q`-expansion, using the `Γ₁(M)` basis and the
`Γ_H(M)` regularity step over `ℚ̄`, together with the constant-field-extension theorem for regular
differentials. No dimension equality or Riemann–Roch count is needed for the dictionary itself.
The explicit description in the `t = j` coordinate holds:

```text
Φ(f) = x · Dj,      x · θ(j) = q(f),      θ = q d/dq.
```

The general nonconstant-`t` Rankin–Cohen formula of §4.1 is not needed for the dictionary; the
`t = j` description above is sufficient and agrees with the construction.

**Normalization correction.** The `q`-expanded dictionary above is normalized so that its
`q`-expansion coordinate is `f`. Since `d/dτ = 2πi q d/dq = 2πi θ`, its pullback along `π` is

```text
π^*(Φ(f)) = 2πi · f dτ,
```

not `f dτ`. The period-normalized dictionary is the scalar multiple

```text
Φ_per(f) = (2πi)⁻¹ · Φ(f),
```

and it satisfies the pullback identity of §3.3 (D1) exactly:

```text
π^*(Φ_per(f)) = f dτ.
```

The factor `2πi` is the only adjustment to the original plan; it is forced by the convention
`θ = q d/dq` in the algebraic function field versus `d/dτ` in the analytic model.

### 6.2 Goal B: value compatibility and holomorphy of `π`

The value-level compatibility of §3.4.4 is valid. For `v = π(τ)` and `x` regular at `v`,

```text
x_an(τ) = eval_v(x).
```

Mathematically, the proof is the local-ring argument at the valuation ring: the integral closure
of the modular-forms ring in the function field is a Dedekind domain with fraction field `F`;
localizing at the centre prime of `v` writes `x` as a quotient of integral elements with
denominator a unit at `v`; every integral element is a modular form divided by a power of the
discriminant, whose denominator is non-vanishing on `ℍ`. Combining the numerators and
denominators gives a quotient with denominator non-vanishing at `τ`, and the uniqueness of the
`ℂ`-algebra residue map on the valuation ring identifies the place value with the analytic value.

Consequently the local-parameter chart coordinate

```text
τ ↦ t_v(π(τ)) = eval_{π(τ)}(t_v)
```

is analytic near `τ₀`, vanishes at `τ₀`, and has zero of order `e_{τ₀}`. The chart-source
membership and local branch identity `π(τ) = chart_v^{-1}(t_v(π(τ)))` follow near `τ₀`, so `π`
is holomorphic into the existing compact Riemann surface `X_alg`; away from elliptic points it
is a local biholomorphism, and at an elliptic point it has local model `z ↦ z^{e_{τ₀}}` up to
an analytic unit. The fibres of `π` on `ℍ` are the `Γ`-orbits as expected, and projected
segments are paths. This resolves the obstacles recorded in §3.4.4 and §3.4.5.

### 6.3 Goal C: the pullback and projected-segment identity

For the period-normalized dictionary `Φ_per`, the local pullback law

```text
π^*(Φ_per(f)) = f dτ
```

holds on `ℍ`, in the intrinsic chart-centered form of §3.3 (D1) with the chain-rule factor
`d(t_v ∘ π)/dτ`. At an elliptic point this factor vanishes to order `e_{τ₀} - 1`, and the
chart coefficient of `Φ_per(f)` compensates; the differential statement needs no division by a
vanishing derivative. Equivalently, the unnormalized `q`-expansion dictionary satisfies the same
law with `2πi f dτ`.

The change-of-variables/path-integral identity then gives, for the projected path
`σ = π ∘ segment(τ₀, τ₁)`,

```text
∫_σ Φ_per(f) = ∫_{τ₀}^{τ₁} f(τ) dτ
```

for every weight-two cusp form `f`, with no period correction and no cusp extension. In
particular the basepoint segment identity (`τ₀ = I`) holds exactly. The exactness is what the
minimal converse-Abel argument needs.

### 6.4 Goal D: the modular converse Abel theorem

The minimal bridge of §3.3 suffices, as planned. Let `c : ℍ → ℤ` be finitely supported with
`deg(Σ_τ c(τ) π(τ)) = 0` and

```text
per_c(f) = Σ_τ c(τ) · per(I, τ)(f) ∈ Λ_Γ.
```

Using the exact projected segments from `I`, the curve Abel–Jacobi functional of the divisor
maps under `Φ_per` to `per_c`. Writing `per_c = Σ_γ n_γ per(I, γ·I)` with `n_γ ∈ ℤ`, each
`σ_{γ·I}` is a loop at `π(I)` because `π(γ·I) = π(I)`; the resulting `ℤ`-linear combination of
loop periods lies in the curve's period lattice, and injectivity of `Φ_per` identifies it with
the Abel–Jacobi functional of the divisor. The general converse Abel theorem then makes the
divisor principal.

Thus the modular converse Abel theorem is proved from the dictionary and the general converse
Abel theorem alone. No loop-period comparison, no reverse lattice inclusion, no cusp extension,
and no modular Riemann bilinear/Petersson or multiplier chain is needed for this criterion. The
optional full-dictionary items of §4.5 (cusp extension, covering/full lattice comparison,
compactified divisors) remain separate and are not required for Goal D.

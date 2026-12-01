# The interface of the Abel–Jacobi segment, in mathematics

Thirty-second of the `math/` notes. This note answers, in mathematics only, the question the route decision
has been waiting on: **what does the prunable complex-analytic set have to supply at its consumer
interface, in what vocabulary, and how far can each of its statements be proved down to mathematics the
port already holds?**

It is deliberately not a port plan. There is no discussion of carriers, typeclass shapes, statement
adaptation or module layout. Where a statement is already in the port I name the mathematical statement
and give the module as a locator; the locator is an address, not a claim about syntax.

Inputs: [the A–J port structure](../lean/topics/TOPIC-abel-jacobi-port-structure.md) and
[the remainder, top-down](../lean/topics/deligneSerre/TOPIC-remainder-top-down.md) §3.4. Pin references are
`anthropics/fermats-last-theorem@aa2d8b3`.

## 0. The answer

1. **The interface is six statements, not a theory.** Three are about an arbitrary curve over an
   algebraically closed field of characteristic `0` — divisibility of `Pic⁰`, the order of its
   `n`-torsion, the faithfulness of the cotangent action of correspondences; one is the general
   uniformization `(U)`; one is the modular uniformization with operators `(M)`; one is the criterion
   `principal ⟺ period` `(Ab)`. Finiteness `(F)` is a corollary of the torsion order. The dissection, the
   residue theorem, the charts, any Hecke action on a general curve and the genus formula are **not**
   asked for.
2. **All of them are consequences of one theorem** — the uniformization `Pic⁰ ≅ V*/L` — plus lattice
   algebra and one change-of-variables identity. The modular statement is that theorem with an operator
   refinement. So "which route" is a question about *where* one theorem is proved, not about which of
   many theorems is wanted.
3. **The modular form of the theorem does not imply the general one**, and cannot: one is about a curve,
   the other about all curves.
4. **The trace lands, on the modular side, mostly on ported mathematics.** The interface's proof splits
   into six items: the integral and its additivity; the lattice (free, rank `2g`, spanning); the
   surjectivity of the Abel–Jacobi map; forward Abel; converse Abel; the functoriality of correspondences.
   On the modular side the integral, the lattice, the surjectivity lemma and the correspondence identity
   are already in the tree (the last in its period-map form), and **only Abel's theorem itself — both
   directions — is new mathematics**; the assembly and one lattice-stability hypothesis are bookkeeping
   still owed.
5. **The trace lands on the general side on the same six items.** Four have ported modular counterparts:
   the integral (ported for segments), the lattice and the surjectivity lemma (ported, proved there by
   another argument), and the correspondence identity (ported in its period-map form). Two are new on
   both sides — forward Abel and converse Abel — and both rest on one identity the modular development
   also uses, inside forward Abel: **Riemann's bilinear relation**. So the analytic core of the subject
   is two statements, the bilinear relation and the third-kind construction, not two developments.
6. **The sharpest finding of the trace**: the modular side's *surjectivity* result (the segment periods
   span the dual) and the general side's *Jacobi inversion* are **the same lemma** — a period map is a
   local homeomorphism, and an additive subgroup of a finite-dimensional real vector space with an
   interior is everything. The port already has the lemma on the modular side. So inversion is not where
   the two routes differ in difficulty; they differ only in that the modular proof is written.
7. **Where they do differ is the quantifier.** The demand, as measured, contains the *universal*
   statements. A port that keeps them as stated must prove the uniformization for an arbitrary curve. A
   port may instead re-prove their consumers at modular curves, and then the general half is never
   wanted — but that is a statement-by-statement rewrite of consumers, whose price is the modular
   instances of the same mathematics. Both routes are mathematically available.

## 1. The interface

### 1.1 Setting

`K` is an algebraically closed field of characteristic `0`, `F` a function field in one variable over `K`:
some `x ∈ F` is transcendental over `K` and `[F : K(x)]` is finite. A **place** is a valuation subring of
`F` containing `K`, proper and a principal ideal ring; over an algebraically closed field every place has
degree `1`. `Div(F)` is the free abelian group on places, `deg` the coefficient sum, `F^× → Div⁰`,
`f ↦ div f`, the principal divisors, and

```
Pic⁰(K, F) = Div⁰(F) / Prin(F) .
```

For `K = ℂ`: `X = Places(F/ℂ)` is a compact connected Riemann surface, `F = ℂ(X)`, a place is a point,
`V = H⁰(X, Ω¹)`, `g = dim V`, and

```
Λ = im( H₁(X, ℤ) → V* ),   γ ↦ ( ω ↦ ∫_γ ω )
```

is the **period lattice**. For `D = Σ_v n_v[v]` of degree `0` the **Abel–Jacobi value**

```
AJ(D) = ( ω ↦ Σ_v n_v ∫_{P₀}^{v} ω )   ∈ V* / Λ
```

is the class modulo `Λ` of the path integral from a base point `P₀`.

### 1.2 The statements

**(U) Uniformization.** There is a free `ℤ`-submodule `Λ ⊂ V*` of rank `2g`, discrete and cocompact
(equivalently `ℝ`-spanning `V*`), with an isomorphism of groups `Pic⁰(ℂ, F) ≅ V*/Λ`.

**(M) Modular uniformization with operators.** At `F = ℂ · F₀`, `F₀` the `q`-expansion function field of
`X_H(M)` over `ℚ`, with `Γ = Γ_H(M)`: the same isomorphism with `V = S₂(Γ)` and `Λ = Λ_Γ`, carrying the
Hecke correspondences `T_ℓ` (`ℓ ∤ M`), `U_q` (`q ∣ M`), the diamonds `⟨d⟩` and complex conjugation into
the transposed operators on `S₂(Γ)`.

**(Ab) Abel's criterion.** For `D` of degree `0`: `D` is principal if and only if `AJ(D) = 0`. The two
halves are *forward* (principal ⟹ period) and *converse* (period ⟹ principal).

**(T) Torsion order.** `#Pic⁰[n] = n^{2g}` for every `n ≥ 1`; equivalently `Pic⁰[pⁿ] ≅ (ℤ/pⁿ)^{2g}`.

**(D) Divisibility.** For every `n ≥ 1` and every `c ∈ Pic⁰` there is `c′` with `n·c′ = c`.

**(F) Finiteness.** `#Pic⁰[n] < ∞` for every `n ≥ 1`.

**(C) Cotangent faithfulness.** For a finite family of correspondences `(φ_i, ψ_i : F → F′_i)` and a
noncommutative `ℤ`-polynomial `p`: if `p`'s evaluation on `V` — via `tr_{φ_i} ∘ ψ_i^*`, composed in the
opposite order — kills `V`, then its evaluation on `Pic⁰` (via `ψ_{i*}φ_i^*`) is zero.

### 1.3 Who needs what

| consumer row (pin) | mathematics | what it is for |
|---|---|---|
| `…pic0_complex_xH_quotient_periodLatticeOf` (817) | **(M)** | Hecke-equivariant Abel–Jacobi isomorphism of `X_H` |
| `moduleFinite[_and_free]_padicInt_tateModule_j{H,One}` (327, 283) | **(T)** + **(D)**, or `T_p J ≅ Λ ⊗ ℤ_p` | finite-free Tate module |
| `Pic0.abelJacobiCard_genus` (113, fan-in 12) | **(T)** | `#J[pⁿ] = p^{2gn}` at an arbitrary curve |
| `Place.exists_natCast_dvd_ord_sub_single_sub_single_complex` (126) | **(D)** as "the class of `P−Q` is `n`-divisible" | all downstream divisibility |
| `Pic0.finite_torsion_of_isAlgClosed_of_charZero` (95) | **(F)** | torsion finiteness |
| `Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero` (322) | **(C)** | injectivity of Hecke algebras into `End(S₂)` |
| `Pic0.exists_antisymmWeilPairing` and the pairing family (1179 …) | **(D)** + Weil reciprocity | the divisorial Weil pairing |

Two of these are themselves *levers*: 95 compares torsion across constant-field extensions, and 126 is
used — through `exists_nsmul_eq` — by 32 rows, the pairing family being the largest block.

### 1.4 Two facts about the interface

**(i) It is not uniform in its quantification.** **(M)** is about one curve; **(T)**, **(D)**, **(F)**,
**(C)** are about all curves. A statement about one curve cannot imply a statement about all.

**(ii) The universal half is one theorem plus algebra.** Given **(U)** at a curve: **(T)** is the torsion
of a torus, `#(V*/Λ)[n] = n^{rank Λ}`; **(D)** is that a `ℂ`-vector space is divisible; **(F)** follows
from **(T)**; **(C)** is that a `ℂ`-linear endomorphism of a torus is determined by its transpose,
*plus* the identity that a correspondence acts on `Pic⁰` by that `ℂ`-linear map (the change-of-variables
identity of §5.4). So the interface is **one uniformization, one criterion, one identity about
integrals**, stated at the curves where it is consumed, with a modular refinement where operators are
needed.

### 1.5 What the segment must supply, and what it must not

**Must supply.** For each curve at which a consumer is posed: the period datum `(V, Λ)` with `Λ` the image
of `H₁` (§3.4, §3.6); the criterion `(Ab)` in both directions; the surjectivity `(C₃)`; and the
correspondence identity of §5.4 where operators appear. At `X_Γ`, `(M)` in addition.

**Must not supply.** Charts, dissections, residue theorems, fundamental domains, Poincaré series, theta
functions, polarizations, and any statement about the genus beyond what a consumer literally says. None
of these is asked for by the statements of §1.2, and each of them is a *means* in one of the two
proofs, not a claim at the interface. The one exception is instructive: the genus appears only in **(T)**,
where `2g` may equally be read as `rank Λ`, so even there the interface can avoid it.

## 2. The mathematics of the consumers

### 2.1 The modular mouth (817)

`Γ = Γ_H(M)`; `F₀ ⊂ ℚ((q))` generated by ratios of integral `q`-expansions of modular forms on `Γ`;
`F = ℂ·F₀`; `V = S₂(Γ)`; and

```
Λ_Γ = ⟨ f ↦ ∫_{I}^{γ·I} f(τ) dτ  :  γ ∈ Γ ⟩_ℤ  ⊂  V* .
```

The claim: there is an additive bijection `v : Pic⁰(ℂ,F) → V*/Λ_Γ` such that whenever `v(z) = [φ]`,

1. `v(T_ℓ z) = [ᵗT_ℓ φ]` for `ℓ ∤ M`, where `ᵗT_ℓ` is the transpose of the weight-two Hecke operator;
2. `v(U_q z) = [ᵗU_q φ]` for `q ∣ M`;
3. `v(σ·z) = [ᵗ⟨d⟩ φ]` whenever the `ℂ`-automorphism `σ` of `F` acts on `q`-expansions as the diamond
   of `d ∈ (ℤ/M)^×`;
4. `v(conj·z) = [φ′]` where `φ′(g) = −conj(φ(f))` for `g(τ) = conj(f(Jτ))`.

The mathematics is **(M)**. The pin's four hypotheses are stability statements for `Λ_Γ`: under the
transposed Hecke operators `T_ℓ`, `U_q`, the diamonds `⟨d⟩`, and under the conjugation pairing. The three
Hecke/diamond ones are theorems in the port; the fourth is not, though its two ingredients — the `J`-law
for segment periods and the conjugation action on the places of `X_H` — are.

### 2.2 The Tate module (327, 283)

`T_p J_H = lim_n J_H[pⁿ]`, `J_H = Pic⁰(ℚ̄, xHFunctionFieldBar)`. The row asserts finitely generated **and**
free over `ℤ_p`, no rank. Needed: `J[pⁿ] ≅ (ℤ/pⁿ)^{2g}` with surjective transitions — **(T)** and **(D)** —
whence `T_p J ≅ ℤ_p^{2g}`. The stronger modular replacement, `T_p J ≅ Λ ⊗_ℤ ℤ_p` Hecke-equivariantly, needs
no genus, only that `Λ` is free of finite rank.

### 2.3 The torsion order (hub, fan-in 12)

`#Pic⁰(K,F)[pⁿ] = p^{2gn}`, `g` computed from a canonical divisor. At the modular curve, `2g` may be read
as `rank Λ_Γ`: identifying `rank Λ_Γ = 2 dim S₂(Γ)` is the lattice's structure (ported), and
`dim S₂(Γ) = g(X_Γ)` is the differential dictionary plus Riemann–Roch.

### 2.4 Divisibility (126)

For `n ≥ 1` and places `P, Q` there is `f ≠ 0` with

```
n  ∣  ord_v f − (δ_P − δ_Q)(v)      for every place v,
```

i.e. `[P − Q]` is `n`-times a class; the general case follows by induction on a divisor, using that every
place has degree one. This is the shape in which the column consumes the analytic theory: not "`Pic⁰` is
a torus" but "classes have `n`-th roots".

### 2.5 Finiteness (95)

`#Pic⁰[n] < ∞`, from **(T)**, or from **(T)** at prime powers plus the multiplicativity of `n`-torsion in
coprime factors. The port has the reduction from prime powers (*ported*: finiteness of `n`-torsion from
that of every prime power, and the torsion representatives).

### 2.6 Cotangent faithfulness (322)

A noncommutative `ℤ`-polynomial whose evaluation on `V` is zero evaluates to zero on `Pic⁰`. Its use is
the injectivity of the Hecke algebra acting on `J_H` into `End S₂(Γ)`.

### 2.7 The pairing family

For torsion classes of exponent dividing `n`, choose `g_i` with `div g_i = nD_i` (needs **(D)**) and set

```
e_n(D₁, D₂) = g₁(D₂) / g₂(D₁) .
```

The `g_i` exist because `nD_i` is principal — that is what being `n`-torsion means. Weil reciprocity
`∏_v g₁(v)^{ord_v g₂} = ∏_v g₂(v)^{ord_v g₁}` makes the value independent of the choices of the `g_i` and
of the representatives of the classes, and **(D)** is what gives non-degeneracy: it lets one move a class
off a finite set of places and split the torsion. What is *not* used: no polarization, no ample divisor,
no algebraic group. So the pairing family consumes **(D)** and Weil reciprocity (the latter *ported*),
and nothing else from the analytic layer.

## 3. The vocabulary

The vocabulary must state the interface (§1), state the two proofs of the criterion (§4, §5), and make the
two developments' objects the same object. This section fixes it.

**3.1 Curves, places, divisors, classes.** As in §1.1. `div f = Σ_v ord_v(f)[v]`, of degree `0`; `Pic⁰` is
degree-zero classes modulo these. This vocabulary is the same for every `K`; the complex case adds no
algebraic structure.

**3.2 The complex curve.** For `K = ℂ`: `X = Places(F/ℂ)` with its compact connected Riemann-surface
structure; `F = ℂ(X)`; `Ω¹` the holomorphic differentials; `V = H⁰(X,Ω¹)`; `g = dim_ℂ V`. The identifications "meromorphic function = element of `F`" and
"order at a point = `ord_v`" are part of the structure, not theorems.

**3.3 Paths and integrals.** A *path* is piecewise `C¹`; a *loop* is closed. For `ω ∈ Ω¹` and a path in one
chart with reading `ω = w(z)dz`,

```
∫_γ ω = ∫₀¹ w(γ(t)) γ′(t) dt ,
```

and in general the sum over a subdivision into charted pieces. The two properties used everywhere are
additivity under concatenation and independence of subdivision and parametrisation. Both are local: they
need the chain rule for the path, not a chart-change law for the form.

**3.4 Periods.** For a loop `γ` and `ω ∈ V`, `∫_γ ω`; the **period pairing** `H₁(X,ℤ) × V → ℂ`. Its
adjoint is `H₁(X,ℤ) → V*`, whose image is `Λ` — equivalently the `ℤ`-span of the loop periods. *The
lattice is the image of the homology; it is not an extra object.* Choosing a basis of `V` and a basis of
`H₁` presents `Λ` as a period matrix; the matrix is a presentation of the lattice, not the lattice (§3.9).

**3.5 The Abel–Jacobi map and the criterion.** As in §1.1. `AJ` is well defined on divisor *chains* by
additivity, and on divisor *classes* exactly by forward Abel. The criterion is
`D ∈ Prin ⟺ AJ(D) = 0`; the uniformization says `AJ` is an isomorphism.

**3.6 Period datum.** A **period datum** on `X` is `(V, Λ)` with `V = H⁰(X,Ω¹)` and `Λ ⊂ V*` the period
lattice, together with the identification of `Λ` as the image of `H₁`. All six statements of §1.2 are
statements about period data.

**3.7 The schema.** Write

* **(C₀) forward Abel**: `AJ(div f) = 0` for `f ∈ F^×`;
* **(C₁) converse Abel**: `deg D = 0` and `AJ(D) = 0` imply `D` principal;
* **(C₂) lattice**: `Λ` is free of finite rank and `ℝ`-spans `V*`;
* **(C₃) surjectivity**: `AJ` is onto.

Then **(U)** is `(C₀)+(C₁)+(C₂)+(C₃)` and **(M)** adds the operator clause. The schema fixes *what* is
proved and leaves free (a) how `Λ` is presented — as the `ℤ`-span of a group action's periods or of the
homology — and (b) how `(C₁)` is proved — a third-kind form on `ℍ` with a multiplier, or a normalized
third-kind form on `X`. Those are the two spellings, and §4.3/§5.2 show they are the same step.

**3.8 Lattice algebra.** For `Λ ⊂ V*` free of rank `r`, `V` a `ℂ`-vector space:

```
(V*/Λ)[n] = (1/n)Λ/Λ ≅ Λ/nΛ ≅ (ℤ/n)^r ,      n·(V*/Λ) = V*/Λ ,
Λ discretely embedded  ⟺  ℝ-span(Λ) = V* .
```

This is the whole mathematical content of **(T)**, **(D)** and the discreteness half of **(C₂)**. They
are vocabulary because they mark where the analytic input ends.

**3.9 Presentations, not objects.** A `ℤ`-basis of `Λ`, a basis of `V`, a symplectic basis of `H₁`: these
are *presentations of one lattice*. The vocabulary says "the lattice" and "a basis of it", never "the
lattice in coordinates" as a second object. `(C₂)` is stated basis-free, and a `ℤ`-basis with
`ℝ`-independent image is derived from it.

**3.10 The modular refinement.** For `Γ ≤ SL₂(ℤ)` of finite index: `X_Γ = ℍ/Γ` compactified, `F₀` the
`q`-expansion function field, `F = ℂ·F₀`. The **segment period**

```
per(τ₀,τ₁)(f) = ∫_{τ₀}^{τ₁} f(τ) dτ       along the geodesic segment,
Λ_Γ = ⟨ per(I, γ·I) : γ ∈ Γ ⟩_ℤ .
```

Two facts make this a period datum in the sense of §3.6:

* at weight two, `f(γτ)d(γτ) = f(τ)dτ`, so `f ↦ f dτ` descends to a holomorphic `1`-form `Θ(f)` on
  `X_Γ`, cuspidality being exactly holomorphy at the cusps;
* the geodesic segment from `I` to `γ·I` projects to a loop `γ̄` at `pt(I)`, and
  `per(I, γ·I)(f) = ∫_{γ̄} Θ(f)`.

The second is the **segment-equals-loop identity**, and it is the chain rule plus the invariance of
`f dτ` — not a theorem about integrals. This is where the two developments meet: not in their lattices,
which are the same object, but in their carriers.

**3.11 Third kind, the bilinear relation, exponentiation.** For `D = Σ n_v[v]` of degree `0`, a
**third-kind form** `ω_D` is a meromorphic `1`-form, holomorphic off `supp D`, with simple poles and
`Res_v ω_D = n_v`. It exists, and is unique up to adding a holomorphic form, because the only obstruction
to prescribed residues is their sum, which is `deg D = 0`.

Fix a symplectic basis `A_1 … A_g, B_1 … B_g` of `H₁(X,ℤ)`, write `A_j(ω) = ∫_{A_j}ω`, `B_j(ω) = ∫_{B_j}ω`,
let `Ω(ω) = (A(ω), B(ω)) ∈ ℂ^{2g}`, and let `W = { Ω(ω′) : ω′ ∈ V }` be the space of period vectors of
holomorphic forms. Three facts.

* **Riemann bilinear relation.** For a third-kind `ω` with residue divisor `D` and any holomorphic `ω′`,
  the symplectic pairing `⟨(a,b),(c,d)⟩ = a·d − b·c` satisfies

  ```
  ⟨ Ω(ω), Ω(ω′) ⟩ = 2πi · AJ(D)(ω′) .
  ```

* **Riemann's relations.** `W` is a Lagrangian subspace of `(ℂ^{2g}, ⟨·,·⟩)`. It is isotropic by the
  first Riemann relation `Σ_j (A_j(ω′)B_j(ω″) − B_j(ω′)A_j(ω″)) = 0` for holomorphic `ω′, ω″`, and its
  real dimension is `2g` — half of `dim_ℝ ℂ^{2g}` — by positivity of `i⟨conj Ω(ω′), Ω(ω″)⟩`. Hence
  `W^⊥ = W`, and every vector symplectically orthogonal to every period vector is itself a period
  vector.

* **The lattice is the integral structure.** In the symplectic coordinates,
  `Λ = { ω′ ↦ ⟨w, Ω(ω′)⟩ : w ∈ ℤ^{2g} }` — the map `H₁(X,ℤ) → V*` read in a symplectic basis. So
  `AJ(D) ∈ Λ` is exactly the statement that `2πi·AJ(D)` is the symplectic pairing with a vector
  `v ∈ 2πiℤ^{2g}`.

Now the criterion in both directions.

* **Forward `(C₀)`.** Take `ω = dx/x`, the logarithmic derivative of a function with divisor `D`. Its
  periods lie in `2πiℤ`, because `log x` changes by multiples of `2πi` around a loop. Then
  `AJ(D)(ω′) = (1/2πi)⟨Ω(ω), Ω(ω′)⟩` is a `ℤ`-combination of the entries of `Ω(ω′)`, i.e. an element of
  `Λ`. (In the language of `x : X → ℙ¹`: `div x = x^*(0) − x^*(∞)`, the fibres are homologous, and the
  monodromy of a fibre around `0` is a period.)

* **Converse `(C₁)`.** Suppose `AJ(D) ∈ Λ`, say `2πi AJ(D) = ⟨v, Ω(·)⟩` with `v ∈ 2πiℤ^{2g}`. Take a
  third-kind `η` with residue divisor `D`. The bilinear relation reads `⟨Ω(η), Ω(ω′)⟩ = ⟨v, Ω(ω′)⟩` for
  every `ω′`, i.e. `Ω(η) − v ∈ W^⊥ = W`. So there is a holomorphic `ζ` with
  `Ω(η − ζ) = v ∈ 2πiℤ^{2g}`: **every period of `η − ζ` is an integral multiple of `2πi`**. Then
  `f = exp(2πi ∫(η − ζ))` is single-valued, with divisor `D`.

So the criterion rests on **one identity** (the bilinear relation), **one existence theorem** (third
kind, from the residue theorem and Riemann–Roch) and **one linear-algebra fact** (`W` Lagrangian, i.e.
Riemann's relations). The modular proof of `(C₁)` reaches the same conclusion by killing a *multiplier*
with a cusp form's periods instead of normalizing `η` by an integral vector; the two inputs — the
parabolic-functional duality of §4.3(iii) and Riemann's relations here — are the two faces of the same
Hodge duality, and this is the one place where the two developments appear to use different analysis for
one conclusion.

**3.12 The pairing.** As in §2.7. Vocabulary for the consumers, not for `(U)`.

**Excluded on purpose.** Charts as interface objects (they are how §5 proves things); the dissection
(likewise, and only for constructing `ω_D`); the residue theorem as a statement about `Pic⁰`; the genus
formula except where a consumer literally says `2g`; and any Hecke action on a non-modular curve — there
is none, and inventing one would be a mathematical error, not a generalization.

## 4. The trace on the modular side

Notation as in §2.1. Everything here is about `X_Γ`; `g` is not used.

### 4.1 The period datum

**(a) The integral.** `per(τ₀,τ₁)` is an explicit interval integral, additive in the endpoints.
*Ported*, with the integrand and the additivity (`ModularForms/EichlerShimura/PeriodOf.lean`).

**(b) The primitive.** Every `f ∈ S₂(Γ)` has an **admissible equivariant primitive**: `Φ` with `Φ′ = f`,
`Φ(γτ) − Φ(τ) = per(γ)(f)` for `γ ∈ Γ`, and controlled growth at the cusps; then
`per(τ₀,τ₁)(f) = Φ(τ₁) − Φ(τ₀)`. *Ported*.

Consequence: `Λ_Γ` is the image of the deck group `Γ` under the period pairing, and the segment from `I`
to `γ·I` is a loop of `X_Γ` based at `pt(I)`; that `Λ_Γ` is a full lattice of rank `2 dim V` is (c).

**(c) The lattice.** Three ported statements: the `ℤ`-span of the segment periods `per(I,τ)` over all
`τ` is all of `V*` (the image has an interior, via a frame at which the period map is a local
homeomorphism); `Λ_Γ` has a `ℤ`-basis whose image is `ℝ`-independent and `ℝ`-spans `V*` (hence free of
rank `2 dim V` and `V*/Λ_Γ` a torus); the real periods are non-degenerate. *Ported.*

**(d) The dictionary.** `Θ : S₂(Γ) → H⁰(X_Γ,Ω¹)` is a `ℂ`-linear isomorphism: injective since `f dτ = 0`
implies `f = 0`, surjective since `dim S₂(Γ) = g(X_Γ)`, one inequality from Riemann–Roch and one from the
differential side. *Ported at `Γ₁(M)`; at `Γ_H` the same statement for the group in between, with the
port's genus bookkeeping for `X_H` as input.*

### 4.2 Forward Abel `(C₀)`

Take `x ∈ F^×` with `div x = D`, and apply the bilinear relation of §3.11 on the quotient surface
`ℍ*/Γ` to `ω = dx/x` and the holomorphic form `Θ(f) = f dτ`. The periods of `dx/x` lie in `2πiℤ`, because
`x` is `Γ`-invariant, so `log x(γτ) − log x(τ) ∈ 2πiℤ`. Hence

```
Σ_τ c(τ) ∫_I^τ f dτ  =  AJ(D)(f)  ∈  ℤ·{ per(γ)(f) : γ ∈ Γ }  ⊂  Λ_Γ .
```

Two remarks. First, nothing here uses modular forms: the only property of `f dτ` used is that it is the
holomorphic form `Θ(f)`, so the argument is the same one the general side runs. Second, this is where the
`q`-expansion model of `F` enters — `x` is a ratio of integral `q`-expansions, and the identification of
`x` with a meromorphic function on `ℍ*/Γ` is the place dictionary.

*Not ported.* The pin reduces it to the necessity direction on the quotient surface `Γ\ℍ*`, and neither
that nor the assembly at `Γ_H` is in the tree, though the place dictionary and the transformation law
are.

### 4.3 Converse Abel `(C₁)`, and its engine

Three steps and a descent.

**(i) A third-kind form on `ℍ`.** For `D = Σ_τ c(τ) pt(τ)` of degree `0`, construct a weight-two form `ω`
on `ℍ`, invariant up to a character `χ` under slash, with exponential decay at every cusp and simple
poles of residue `c(τ)`. *Not ported* — it sits inside the pin's `ComplexPlaceDictionaryOf` block, whose
proof is a large one. Mathematically it is the existence theorem of §3.11 on the simply-connected `ℍ`:
the obstruction to prescribed residues is their sum, which vanishes; the work is the slash-invariance up
to a character, an orbit sum that converges at the cusps.

**(ii) Exponentiate.** `F₁ = exp(∫ω)` is meromorphic with multiplier `χ` and divisor `D`: exponentiating
a primitive of a form with simple poles gives zeros and poles of the prescribed multiplicities, and
`F₁(γτ) = χ(γ)F₁(τ)`. *Not ported.*

**(iii) Kill the multiplier with a cusp form.** The hypothesis
`Σ_τ c(τ) per(I,τ) ∈ Λ_Γ` says the period functional of `D` is a `ℤ`-combination of group periods; the
condition says precisely that there is `f ∈ S₂(Γ)` with

```
χ(γ)·exp( per(γ)(f) ) = 1     for all γ ∈ Γ .
```

Then `F = F₁·exp(Φ)`, `Φ` the admissible primitive of `f`, is `Γ`-invariant with the same divisor, since
`exp Φ` is analytic and nowhere zero. *Not ported.* The existence of `f` with the prescribed period
exponential is the **parabolic-functional duality**: an additive hom arising as a log-multiplier is a
period functional, and the period map from `S₂(Γ)` onto such functionals is the content of the port's
parabolic-hom basis theorem (*ported*: a basis of parabolic homs, the period map is one, the rank bound).

**(iv) Descend (GAGA for `X_Γ`).** A `Γ`-invariant meromorphic `F` on `ℍ` with controlled cusp behaviour is
the realisation of an element of `F`: invariance plus cusp growth gives a finite-tailed `q`-expansion,
which lies in the field by construction. *Not ported.*

### 4.4 Surjectivity `(C₃)` — and the lemma it shares with the general side

The pin does not use Jacobi inversion at `X_Γ`. It uses the ported spanning statement:

* every `φ ∈ V*` is a finite `ℤ`-combination `Σ_k n_k per(I,τ_k)`;
* `D = Σ_k n_k([τ_k] − [I])` has degree `0` and `AJ(D) = φ` modulo `Λ_Γ`;
* hence `AJ` is onto.

The abstract content is one lemma, and it is the same lemma the general side uses:

> **Period surjectivity.** Let `Φ` be the Abel–Jacobi map on degree-zero divisors of a complex curve.
> `Φ` is a homomorphism, so its image is an additive subgroup of `ℂ^g`. At a *frame* — `g` points at
> which the evaluation matrix of a basis of `V` is invertible — `Φ` is a local homeomorphism, so the
> image has an interior; an additive subgroup of a finite-dimensional real vector space with an interior
> is everything. Hence `Φ` is onto.

On the modular side the frame is a set of points of `ℍ` and the local homeomorphism is the spanning
statement; on the general side it is a set of points of `X` and the same statement. **This is one
theorem, already proved on the modular side.** It is not Jacobi inversion in the classical sense (every
class has an effective representative of degree `g`); that stronger statement is not used anywhere in
the pin's route to `(U)`.

### 4.5 The operator clause

The lattice is stable under the transposed `T_ℓ`, `U_q`, `⟨d⟩` (*ported*, unconditionally — three of the
pin's four hypotheses, discharged), and the period pairing intertwines the Hecke/diamond action on cusp
forms with its transpose on period functionals (*ported*). The fourth hypothesis, stability under the
conjugation pairing, has its two ingredients (*ported*): the `J`-law
`per(I,τ)(f) = −conj(per(I,Jτ)(conj f))` and the conjugation action on the places of `X_H`. The lattice
statement itself is not in the tree. Nor is the assembly of `(M)` — that the bijection is equivariant —
which is bookkeeping once the criterion holds.

### 4.6 What the modular side still owes

1. the third-kind form on `ℍ` with prescribed residue divisor and character;
2. its exponentiation;
3. the multiplier-killing cusp form (the parabolic-functional consequence);
4. GAGA for `X_Γ`;
5. forward Abel at `Γ_H`;
6. the assembly with the four functorialities, including the lattice's stability under the conjugation
   pairing — the one stability hypothesis the port does not have.

Items 1–4 are one block: the analytic content of "period ⟹ principal" at a modular curve. Item 5 is the
`q`-expansion transformation law. Item 6 is bookkeeping over a bijection that exists as a map of sets.

## 5. The trace on the general side

### 5.1 The period datum at an arbitrary complex curve

**(a) The surface.** `X` is a compact connected Riemann surface whose points are the places and whose
meromorphic functions are `F`, with the order dictionary. *Ported* (the charted structure; the chart at a
place is the one in which the reading of `f` has order `ord_v f`).

**(b) The integral.** The path integral as a primitive difference is *ported as a definition*, together
with the Abel–Jacobi vector and divisor and the path-period lattice. Its *calculus* — additivity,
independence of subdivision, "integral = sum of chart integrals" — is **not** ported, and is the first
piece of B's analysis (§3.3).

**(c) The lattice.** `Λ` free of rank `2g`, discretely embedded, `ℝ`-spanning `V*`. Here the proof is by
**Riemann's relations** (§3.11): the Hodge decomposition `H⁰(Ω¹) ⊕ conj H⁰(Ω¹) ≅ H¹`, `dim H¹ = 2g`, and
the Lagrangian property of the period space, which is what makes `Λ` discrete and full. *Not ported in
this form.* The function-field shadow — `dim V = g` — is ported. Note the statement is the *same* as
§4.1(c); only the proof differs (Riemann's relations here, the maximum modulus and the rank bound
there).

**(d) The dictionary.** Definitional: `V` *is* the space of holomorphic differentials. There is nothing to
prove — the asymmetry of §4.1(d).

### 5.2 The criterion

*Forward* `(C₀)`: the same bilinear relation as §4.2, with `ω = dx/x` and `x` a function on `X`. Its
periods are `2πiℤ`; the right-hand side is a `ℤ`-combination of the periods of `ω′`; hence
`AJ(div x) ∈ Λ`. In the fibre picture: `div x = x^*(0) − x^*(∞)`, the fibres of `x : X → ℙ¹` are
homologous, and the monodromy of a fibre around `0` is a period.

*Converse* `(C₁)`, in three steps mirroring §4.3:

1. a third-kind form `η` with residue divisor `D` (Riemann–Roch; §3.11);
2. **normalization**: `AJ(D) ∈ Λ` presents `2πi AJ(D)` as the symplectic pairing with an integral vector
   `v`; the bilinear relation then puts `Ω(η) − v ∈ W^⊥ = W`, so `Ω(η − ζ) = v` for some holomorphic
   `ζ`. Every period of `η − ζ` is then an integral multiple of `2πi`. This is the step that uses the
   lattice, and it is the general side's analogue of §4.3(iii)'s multiplier-killing;
3. **exponentiate**: `f = exp(2πi ∫(η − ζ))` is single-valued with divisor `D`.

The port has the *vocabulary* of step 1 — radial regions, loops, arcs, the boundary-integral reading of a
form — and neither the surface residue theorem in that language, nor the existence of a paired cell
family. So the honest shape of B's engine: one construction (third kind, normalize, exponentiate) whose
difficulty is entirely in the normalization, and whose language the port already speaks.

### 5.3 The universal clauses from `(U)`

`(T)`, `(D)`, `(F)` follow from §3.8; `(C)` from §5.4.

### 5.4 The change-of-variables identity

For a correspondence `(φ,ψ)` let `T = tr_φ ∘ ψ^* ∈ End_ℂ(V)`. Then

```
AJ( ψ_* φ^* D ) = T^*( AJ(D) )        in V*/Λ ,
```

the **change-of-variables identity for integrals along a correspondence**: the adjunction
`∫_{ψ(γ)} ω = ∫_γ ψ^*ω` plus the fact that `tr_φ` is the fibre-sum dual of `φ_*`. Then a word in
correspondences acts on `V*/Λ` by the `ℂ`-linear transpose of its action on `V`, and **(C)** is immediate:
killing `V` forces the `ℂ`-linear map to be zero, hence the action on the torus to be zero.

### 5.5 What the general side still owes

1. the path integral's calculus (§5.1(b));
2. the lattice: Riemann's bilinear relations (§5.1(c));
3. forward Abel (§5.2);
4. converse Abel: third-kind existence and its surface residue theorem, the normalization, the
   exponentiation (§5.2), and the existence of a dissection if that is how the construction is made;
5. the period surjectivity lemma at `X` (§4.4) — the same lemma as the ported modular one;
6. the change-of-variables identity for correspondences (§5.4).

Items 2 and 4 are the genuinely non-modular analysis; 1 is local; 5 is one lemma the port has in another
geometry; 3 and 6 have modular counterparts with different proofs.

## 6. The logic of the two routes

### 6.1 The table

`A` = the modular instance at `X_Γ`; `B` = the general instance at a complex curve. "Ported" means the
mathematics of that cell is in the tree.

| interface item | `A`'s proof terminal | `B`'s proof terminal | `A` ported? | `B` ported? |
|---|---|---|---|---|
| integral and additivity | segment integral, primitive differences | chart pieces, chain rule | **yes** | definition only |
| lattice `(C₂)` | span, basis, real non-degeneracy, rank bound | Riemann bilinear relations | **yes** | no |
| surjectivity `(C₃)` | period spanning (same lemma) | period surjectivity lemma | **yes** | no |
| forward Abel `(C₀)` | bilinear relation on `ℍ*/Γ`, plus the dictionary | bilinear relation on `X`, fibres of `x` | no | no |
| converse Abel `(C₁)` | third kind on `ℍ`, multiplier, GAGA | third kind on `X`, bilinear normalization, exp | no | no |
| correspondence identity | period-map Hecke compatibility | change of variables, Hurwitz | **yes** | no |
| operator clause `(M)` | lattice stability + assembly | — | three of four stabilities, no assembly | — |

Two readings of the table:

* **Only Abel's theorem (both directions) is new on both sides.** Everything else is ported on the
  modular side or is a second proof of a statement the port has.
* **Both directions of the criterion rest on one identity**, the bilinear relation, and both proofs of
  the converse use one construction, the third kind. So the analytic core of the subject is two
  statements, not two developments.
* **What the modular side does not have, and the general side needs, is**: the integral's calculus on a
  surface, the bilinear relation in its surface form, and the third-kind normalization by an integral
  vector. Everything else in B's body is vocabulary the port already speaks.

### 6.2 The implications that hold

```
(M)  ⟹  (U) at X_Γ   ⟹  (T),(D),(F),(C) at X_Γ
(U) at a curve  ⟹  (T),(D),(F),(C) at that curve
(D) + Weil reciprocity  ⟹  the pairing at that curve
```

### 6.3 The implications that do not hold

```
(M)  ⇏  (U)           (one curve cannot imply all curves)
(M)  ⇏  the operator clause from (U) alone
```

### 6.4 Where the routes actually differ

Not in the conclusion, and not in the difficulty of any one analytic item:

1. **Two spellings of one step.** Both engines do "third kind + remove the obstruction + exponentiate";
   `A` removes a multiplier using a cusp form's periods, `B` moves the period vector onto an integral one
   using the bilinear relation. Same step, two geometries, and the two inputs (parabolic-functional
   duality, Riemann's relations) are the two faces of Hodge duality. A merged vocabulary states the step
   once, with the input as a parameter.
2. **The quantifier.** The demand as measured contains the universal statements; satisfying it as
   computed requires the general instance. Removing the general instance from the demand means
   re-proving its consumers at modular curves, statement by statement.

### 6.5 What would settle the route, mathematically

One question, and it is finite: **for each universal statement in the demand, at which curves do its
demanded consumers pose it?** Each curve has one of three answers:

* **modular**: `(M)` carries it; the consumer can be re-proved against `(M)`;
* **elliptic**: the Weierstrass theory carries the torsion independently of both instances;
* **general**: neither instance helps; `(U)` at that curve is owed, i.e. items 1–6 of §5.5.

The partial evidence already in hand: the torsion-order hub's twelve consumers are all modular Jacobians;
the divisibility row's thirty-two consumers are the modular reduction/inertia/pairing rows together with
the general-curve toolkit (pairings, torsion bounds, glued counts), whose own consumers in the cone are
again about `J_H`, `J₀` and `J₁`; the elliptic rows are carried by the Weierstrass theory. On this reading
no consumer needs `(U)` at a curve that is neither modular nor elliptic, and the general instance would be
carried for the sake of the *statements* rather than their *instances*.

That reading is not proved here. Taking it is a statement-by-statement inventory of the demand, and it is
the one remaining mathematical task between this note and the route decision. This note's contribution to
it is the vocabulary: the inventory is taken over **curves**, and the only question per curve is "which
instance of the period datum proves `(U)` here". Everything else in the demand is the same clauses of
§3.7.

## 7. Checkable claims

1. **The modular mouth uses no classical inversion.** Read the fifteen premises of
   [`…pic0_complex_xH_quotient_periodLatticeOf`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf.lean):
   none is inversion; the surjectivity input is the period-spanning statement. Cheapest claim to falsify,
   most consequential.
2. **Three of the modular mouth's four hypotheses are theorems.** The lattice's stability under the
   three transposed Hecke/diamond operators is ported, so three of the pin's `hst*` hypotheses are not
   extra mathematics; the fourth (conjugation) is the one still to prove.
3. **The general side's six items are the whole of the new analysis.** Compare the premise list of
   [`exists_addEquiv_quotient_submodule_of_chartedSpace_complex`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AlgebraicCurve_Pic0_exists_addEquiv_quotient_submodule_complex.lean)
   with §5.5: the differences should be exactly items 1–6, plus the `0`-characteristic descent of
   constant fields, which is ported.
4. **The two Abel theorems are one schema.** The modular engine is a third-kind construction on `ℍ` with
   a multiplier; the general engine is a third-kind construction on `X` with normalized periods. Read the
   proof ideas of the two converse statements: the same three steps.
5. **The bridge is a definition; the isomorphism is a theorem.** The map `f ↦ f dτ` from `S₂(Γ)` to
   `Γ`-invariant forms on `ℍ` is the identity on functions, so the segment-equals-loop identity is the
   chain rule. That the induced map onto `H⁰(X_Γ,Ω¹)` is an isomorphism — `dim S₂(Γ) = g(X_Γ)` — is
   Riemann–Roch plus the differential side.
6. **The pairing needs only divisibility and reciprocity.** Read the premise list of
   [`Pic0.exists_antisymmWeilPairing`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AlgebraicCurve_Pic0_exists_antisymmWeilPairing.lean):
   no polarization, no ample class, no algebraic group.
7. **Surjectivity and inversion are one lemma.** Compare the spanning statement's proof (an additive
   subgroup with interior is everything) with the inversion statement's: both are that argument. If they
   differ, §4.4 and §6.4 must be revised.

Where this note is most likely to be wrong, in order: the reading of §6.5 (the inventory is partial); the
claim that the pin's modular mouth avoids classical inversion (a graph claim, checkable but not read line
by line); and the attribution of the multiplier step to parabolic-functional duality in §4.3(iii), which
I have read from the pin's proof idea rather than its proof.

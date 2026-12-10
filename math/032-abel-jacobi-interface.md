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
2. **All of them are consequences of one analytic package** — the canonical uniformization
   `AJ : Pic⁰ ≅ V*/Λ`, equivalently the lattice clauses together with Abel's criterion and
   surjectivity — plus lattice algebra and one change-of-variables identity. An abstract group
   isomorphism `Pic⁰ ≅ V*/L` alone supplies neither the criterion nor the functoriality. The modular
   statement is the canonical uniformization with an operator refinement. So "which route" is a
   question about *where* that package is proved, not about which of many unrelated theorems is
   wanted. What that package is *not* is the only route to the universal half: the arithmetic clauses
   also follow from the algebraic structure of `Pic⁰` alone, without any period (§6.6).
3. **The modular form of the theorem does not imply the general one**, and cannot: one is about a curve,
   the other about all curves.
4. **The trace lands, on the modular side, mostly on ported mathematics.** The interface's proof splits
   into six items: the integral and its additivity; the lattice (free, rank `2g`, spanning); the
   surjectivity of the Abel–Jacobi map; forward Abel; converse Abel; the functoriality of correspondences.
   On the modular side the integral, the lattice and the surjectivity lemma are already in the tree, and
   the correspondence identity is there in its period-map form. **New to the tree are Abel's theorem —
   both directions — and the divisor-level form of the correspondence identity**, of which only the
   converse is new *mathematics*; the assembly and one lattice-stability hypothesis (two lines, §2.1) are
   bookkeeping still owed.
5. **The trace lands on the general side on the same six items.** Four have ported modular counterparts:
   the integral (ported for segments), the lattice and the surjectivity lemma (ported; the surjectivity
   lemma uses the same proof pattern, the lattice's real-spanning half the same argument), and the correspondence
   identity (ported in its period-map form). Forward Abel is new to the tree on both sides and is *the
   same cheap argument* in both: the Abel–Jacobi functional of a fibre of a function is locally constant
   in the fibre parameter modulo periods, hence constant. The divisor-level form of the correspondence
   identity is the change-of-variables adjunction — pull the form back along the map, sum over the fibres —
   and is new to the tree on both sides too. The converse is where the two developments part, and each
   rests on one existence theorem and one identity — a third-kind form, and **Riemann's bilinear
   relation**, stated against a different pairing on each side. Counted by kind rather than by side, the
   list is four items:
   third-kind existence (algebraic on the general side — Riemann–Roch and the vanishing of the residue
   sum; analytic on the modular side, where it is the multiplier construction); positivity of the period
   pairing (analytic on both sides, and the same maximum-modulus argument); the bilinear relation
   (analytic on both sides, in two spellings — §3.14); and generation of the period lattice by loops
   (topological, general side only). So the analytic core is *two* statements — positivity and the
   bilinear relation — shared by both sides, plus one that is analytic on one side and algebraic on the
   other, not two developments (§3.13, §3.14).
6. **The sharpest finding of the trace**: the modular side's *surjectivity* result (the segment periods
   span the dual) and the general side's *Jacobi inversion* use **the same proof pattern** — a period
   map is a local homeomorphism, and an additive subgroup of a finite-dimensional real vector space
   with an interior is everything. The port already has the modular instance. The shared abstract
   statement and its two instantiations still have to be exhibited; the geometric inputs are not
   literally one already-ported lemma. Inversion is nevertheless one argument in the two geometries,
   not two unrelated analytic developments.
7. **Where they do differ is the quantifier.** The demand, as measured, contains the *universal*
   statements. A port that keeps them as stated must prove the uniformization for an arbitrary curve. A
   port may instead re-prove their consumers at modular curves, and then the general half is never
   wanted — but that is a statement-by-statement rewrite of consumers, whose price is the modular
   instances of the same mathematics. Both routes are mathematically available.
8. **The route question is a question about presentations, not about content.** The interface's
   statements split by what they are statements *about*. `(U)` and `(M)` are statements about the
   transcendental presentation `Pic⁰ ≅ V*/Λ`: `Λ` is the image of `H₁(X,ℤ)`, has no algebraic
   definition, and the uniformization is not an algebraic theorem. `(T)`, `(D)`, `(F)`, `(C)` and the
   pairing family are statements about `Pic⁰` as an algebraic group — a `g`-dimensional abelian variety
   — and each has an algebraic proof that mentions no period: `#A[n] = n^{2 dim A}`, divisibility of an
   abelian variety, the cotangent of `Pic⁰` being the dual of `H⁰(X,Ω¹)`, and the Weil pairing being
   the reciprocity law of the residue symbol. `g = dim H⁰(X,Ω¹)` is Riemann–Roch. So the analytic
   package is necessary for the *presentation* statements and avoidable for the *arithmetic* ones: what
   the consumers read decides which is wanted, and the A/B question is exactly that. `(Ab)` is the one
   clause outside the dichotomy: it *compares* the two descriptions, so it needs the analytic side
   whichever presentation the arithmetic rows are read in. §6.6, §3.13.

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
| `moduleFinite[_and_free]_padicInt_tateModule_j{H,One}` (327, 283) | **(T)** alone, or `T_p J ≅ Λ ⊗ ℤ_p` | finite-free Tate module |
| `Pic0.abelJacobiCard_genus` (113, fan-in 12) | **(T)** at `n = 1`, and **(D)** to bootstrap it | `#J[pⁿ] = p^{2gn}` at an arbitrary curve |
| `Place.exists_natCast_dvd_ord_sub_single_sub_single_complex` (126) | **(D)** as "the class of `P−Q` is `n`-divisible" | all downstream divisibility |
| `Pic0.finite_torsion_of_isAlgClosed_of_charZero` (95) | **(F)** | torsion finiteness |
| `Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero` (322) | **(C)** | injectivity of Hecke algebras into `End(S₂)` |
| `Pic0.exists_antisymmWeilPairing` and the pairing family (656) | **(D)** + Weil reciprocity | the divisorial Weil pairing |

Two of these are themselves *levers*: 95 reduces the torsion of an arbitrary curve to the case `K = ℂ`
by invariance under constant-field extension plus a descent, and 126 is the ℂ-case of `P − Q`
divisibility, whose general form feeds `exists_nsmul_eq` — the row 32 others use, the pairing family
being the largest block.

### 1.4 Two facts about the interface

**(i) It is not uniform in its quantification.** **(M)** is about one curve; **(T)**, **(D)**, **(F)**,
**(C)** are about all curves. A statement about one curve cannot imply a statement about all.

**(ii) The universal half is the canonical uniformization plus algebra.** Given **(U)** at a curve:
**(T)** is the torsion of a torus, `#(V*/Λ)[n] = n^{rank Λ}`; **(D)** is that a `ℂ`-vector space is
divisible; **(F)** follows from **(T)**; **(C)** is that a `ℂ`-linear endomorphism of a torus is
determined by its transpose, *plus* stability of `Λ` and the identity that a correspondence acts on
`Pic⁰` by that `ℂ`-linear map (the change-of-variables identity of §5.4). So the interface is **one
canonical uniformization and one identity about integrals**, stated at the curves where it is consumed,
with a modular refinement where operators are needed. This is one route to the universal half; §6.6
gives the other, and they do not meet.

### 1.5 What the segment must supply, and what it must not

**Must supply.** For each curve at which a consumer is posed: the period datum `(V, Λ)` with `Λ` the image
of `H₁` (§3.4, §3.6); the criterion `(Ab)` in both directions; the surjectivity `(C₃)`; and the
correspondence identity of §5.4 where operators appear. At `X_Γ`, `(M)` in addition.

**Must not supply.** Charts, dissections, residue theorems, fundamental domains, Poincaré series, theta
functions, polarizations, and any statement about the genus beyond what a consumer literally says. None
of these is asked for by the statements of §1.2, and each of them is a *means* in one of the two
proofs, not a claim at the interface. The one exception is instructive: the genus appears only in **(T)**,
where `2g` may equally be read as `rank Λ`, so even there the interface can avoid it.

**Not the segment's.** A consumer's proof may also need the following, and none of them is Abel–Jacobi
mathematics:

* the existence of the diamond automorphism of `X_H` at every `d` — and this one is *ported*: the port
  proves the whole input bundle, the Hecke data for every `ℓ` and the diamond automorphism for every `d`
  (`ModularCurve/XH/Inputs.lean`), so nothing is owed here;
* the descent from `ℂ` to an arbitrary algebraically closed field of characteristic `0`, and the
  invariance of `n`-torsion under constant-field extension — also *ported*
  (`AlgebraicCurve/Pic0/BaseChange.lean`, `AlgebraicCurve/Genus/ConstantFieldExtension.lean`), and this is
  what carries `(T)`, `(D)`, `(F)`, `(C)` from the complex instance to the pin's generality;
* what the reduction of the curve mod `ℓ` does to those operators — the congruence identifying the
  arithmetic Frobenius with the Hecke operator, and the inertia action on the torsion. *Not ported, and
  still owed*: a theory of reduction, not of Abel–Jacobi.

One item that looks as if it belonged here does not. That "the Hecke, diamond and conjugation
correspondences act on `V = S₂(Γ)` as `T_ℓ`, `U_q`, `⟨d⟩` and by the `J`-conjugation" is *not* a consumer's
premise: it is the segment's own §5.4 read at those correspondences, and it is owed with the rest of
§4.6. What *is* a consumer's premise, and ported, is only that those correspondences exist as
correspondences.

So the *interface* is fully enumerated by §§1–6 — nothing outside these items is a consumer's premise —
while what the segment itself still owes is the list of §4.6 and §5.5, and that list is entirely inside
Abel–Jacobi.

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

The mathematics is **(M)**. Besides the Hecke-input bundle, the pin has four stability hypotheses for
`Λ_Γ`: under the transposed Hecke operators `T_ℓ`, `U_q`, the diamonds `⟨d⟩`, and under the
conjugation pairing. The three Hecke/diamond ones are theorems in the port. The fourth is not stated there, but it is *two lines* from
what is. Here the pairing is `J = [[−1,0],[0,1]]`, `Jτ = −τ̄`, which conjugates `[[a,b],[c,d]]` to
`[[a,−b],[−c,d]]` and so preserves `Γ_H(M)`; the `J`-law `per(I,τ)(g) = −conj(per(I,Jτ)(f))` for
`g = conj(f∘J)`, read at `τ = γI` and at `JγI = (JγJ⁻¹)I`, gives `φ′(g) = per_{JγJ⁻¹}(g)` for
`φ = per_γ` — so the conjugation pairing carries a generator of `Λ_Γ` to a generator and a combination to
a combination, and `Λ_Γ` is stable.

### 2.2 The Tate module (327, 283)

`T_p J_H = lim_n J_H[pⁿ]`, `J_H = Pic⁰(ℚ̄, xHFunctionFieldBar)`. The row asserts finitely generated **and**
free over `ℤ_p`, no rank. Needed is **(T)** alone, in its cardinality form: `#J[pⁿ] = p^{2gn}` forces
`J[pⁿ] ≅ (ℤ/pⁿ)^{2g}`, and counting the kernel of `J[p^{n+1}] → J[pⁿ]` against that order makes the
transitions surjective — so **(D)** is not needed here — whence `T_p J ≅ ℤ_p^{2g}`. The stronger modular
replacement, `T_p J ≅ Λ ⊗_ℤ ℤ_p` Hecke-equivariantly, needs no genus, only that `Λ` is free of finite
rank.

### 2.3 The torsion order (hub, fan-in 12)

`#Pic⁰(K,F)[pⁿ] = p^{2gn}`, `g` computed from a canonical divisor. At the modular curve, `2g` may be read
as `rank Λ_Γ`: identifying `rank Λ_Γ = 2 dim S₂(Γ)` is the lattice's structure (ported), and
`dim S₂(Γ) = g(X_Γ)` is the differential dictionary (§4.1(d)) plus Riemann–Roch — ported at `Γ₁`, owed at
`Γ_H`.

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

A noncommutative `ℤ`-polynomial whose evaluation on `V` is zero evaluates to zero on `Pic⁰`. Word order
is essential: transpose reverses the order on `V`, while the pin uses the direct `FreeAlgebra.lift`
order on `Pic⁰`. Its use is the injectivity of the Hecke algebra acting on `J_H` into `End S₂(Γ)`.

### 2.7 The pairing family

For torsion classes of exponent dividing `n`, choose `g_i` with `div g_i = nD_i` and set

```
e_n(D₁, D₂) = g₁(D₂) / g₂(D₁) .
```

The `g_i` exist because `nD_i` is principal — that is what being `n`-torsion means. Weil reciprocity
`∏_v g₁(v)^{ord_v g₂} = ∏_v g₂(v)^{ord_v g₁}` makes the value independent of the choices of the `g_i` and
of the representatives of the classes, and **(D)** is what gives non-degeneracy: injectivity of the
character map `x ↦ e_n(x,·)` needs to split an `n`-torsion class and to move it off a prescribed finite set
of places, and the pin states it as divisibility at *every* curve of the same shape. What is *not* used:
no polarization, no ample divisor, no algebraic group. So the pairing family consumes **(D)** and Weil
reciprocity (the latter *ported*), and nothing else from the analytic layer.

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
additivity under concatenation and independence of subdivision and parametrisation. Both are the chain
rule and nothing more: additivity is the substitution rule along the path, and independence of
subdivision is the same rule applied to the comparison of two chart readings of one form, which differ
by the Jacobian factor. Neither needs Stokes, a cocycle, or a global chart-change law.

**3.4 Periods.** For a loop `γ` and `ω ∈ V`, `∫_γ ω`; the **period pairing** `H₁(X,ℤ) × V → ℂ`. Its
adjoint is `H₁(X,ℤ) → V*`, whose image is `Λ` — equivalently the `ℤ`-span of the loop periods. *The
lattice is the image of the homology; it is not an extra object.* Choosing a basis of `V` and a basis of
`H₁` presents `Λ` as a period matrix; the matrix is a presentation of the lattice, not the lattice (§3.9).

**3.5 The Abel–Jacobi map and the criterion.** As in §1.1. `AJ` is well defined on divisor *chains* by
additivity, and on divisor *classes* exactly by forward Abel. The criterion is
`D ∈ Prin ⟺ AJ(D) = 0`; the uniformization says `AJ` is an isomorphism.

**3.6 Period datum.** A **period datum** on `X` is `(V, Λ)` with `V = H⁰(X,Ω¹)` and `Λ ⊂ V*` the period
lattice, together with the identification of `Λ` as the image of `H₁`. All six statements of §0.1 — the
seven of §1.2 less the corollary **(F)** — are statements about period data.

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
Λ discretely embedded and r = dim_ℝ V*  ⟺  ℝ-span(Λ) = V* .
```

This is the whole mathematical content of **(T)**, **(D)** and the discreteness half of **(C₂)**. They
are vocabulary because they mark where the analytic input ends. The rank clause in the third line is not
decoration: with `r` smaller than `dim_ℝ V*` a discrete `Λ` need not `ℝ`-span (`ℤ ⊂ ℂ`), while a `ℤ`-lattice
that `ℝ`-spans automatically has `r = dim_ℝ V*` and is discrete.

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

Two facts are required for this to be a period datum in the sense of §3.6; both are obligations in the
quotient model, not facts supplied by the order-level place dictionary:

* at weight two, `f(γτ)d(γτ) = f(τ)dτ`, so `f ↦ f dτ` must descend to a holomorphic `1`-form `Θ(f)` on
  `X_Γ`, cuspidality being exactly holomorphy at the cusps;
* the geodesic segment from `I` to `γ·I` must project to a loop `γ̄` at `pt(I)`, with
  `per(I, γ·I)(f) = ∫_{γ̄} Θ(f)`.

The second is the **segment-equals-loop identity**. Its proof has two layers. Once the quotient surface
and the normalized differential dictionary are constructed, it is a primitive-difference/chain-rule
computation using the invariance of `f dτ`. But that computation presupposes exactly the analytic content
that is easy to omit: the projection of a segment to a genuine path on the algebraic place surface, the
chart reading of that segment, and the identification of the differential's value with the cusp form.
These are not supplied by the valuation-level place dictionary. So the bridge is not a definition, and
the identity is not free of integral content.

For the lattice identification it is important to have the **exact** projected-segment identity, without a
period correction. The weaker statement modulo `Λ_Γ` is already a consequence of segment compatibility,
but its correction ranges over the lattice whose generators must be produced; using it to prove the
reverse inclusion would be circular. Exactness is a sufficient normalization strategy, not a claim that
no other proof of lattice surjectivity exists. For the map-level compatibility one must also control
`LoopPeriods`: the periods of the normalized dictionary along loops of the place surface must lie in
`Λ_Γ`. This is where the two developments meet: not in their lattices alone, but in the maps and the
quotient uniformization that compares them.

The identity is per *point*, and it makes the two Abel–Jacobi maps agree, not only the two lattices. For
`c : ℍ →₀ ℤ` the curve's functional

```
ω ↦ Σ_τ c(τ) ∫_{I}^{τ} (Θ⁻¹ω)(z) dz
```

is `Σ_τ c(τ) per(I,τ)` read through `Θ`, and this is exactly the Abel–Jacobi value of the divisor
`Σ_τ c(τ) pt(τ)` (§3.5): the path from the base point to `pt τ` is the segment, integrated against
`Θ(f)`, and additivity in `c` gives the general divisor. So the bridge of §4 is one statement about
*maps*, with the lattice identity as its corollary — not a lattice dictionary with the maps left to be
matched separately. Every statement of §4.2–§4.5 that writes `Σ_τ c(τ) per(I,τ)` for the curve's
Abel–Jacobi value is this identity, not a second map.

**3.11 Third kind, the bilinear relation, exponentiation.** For `D = Σ n_v[v]` of degree `0`, a
**third-kind form** `ω_D` is a meromorphic `1`-form, holomorphic off `supp D`, with simple poles and
`Res_v ω_D = n_v`. It exists, and is unique up to adding a holomorphic form, because the only obstruction
to prescribed residues is their sum, which is `deg D = 0`.

Fix a symplectic basis `A_1 … A_g, B_1 … B_g` of `H₁(X,ℤ)`, write `A_j(ω) = ∫_{A_j}ω`, `B_j(ω) = ∫_{B_j}ω`,
let `Ω(ω) = (A(ω), B(ω)) ∈ ℂ^{2g}`, and let `W = { Ω(ω′) : ω′ ∈ V }` be the space of period vectors of
holomorphic forms. Three facts.

* **Riemann bilinear relation.** For a third-kind `ω` with residue divisor `D` and any holomorphic `ω′`,
  the symplectic pairing `⟨(a,b),(c,d)⟩ = b·c − a·d` satisfies

  ```
  ⟨ Ω(ω), Ω(ω′) ⟩ = 2πi · AJ(D)(ω′) .
  ```

  The orientation of the pairing is a convention — the pin's reciprocity law states the same identity with
  the other sign of `⟨·,·⟩` — and nothing below depends on which sign is chosen.

* **Riemann's relations.** `W` is a Lagrangian subspace of `(ℂ^{2g}, ⟨·,·⟩)`. It is isotropic — Riemann's
  first relation `Σ_j (B_j(ω′)A_j(ω″) − A_j(ω′)B_j(ω″)) = 0` for holomorphic `ω′, ω″`, which says
  `⟨Ω(ω′), Ω(ω″)⟩ = 0` — and its real dimension is `2g`, half of `dim_ℝ ℂ^{2g}`, because
  `i⟨conj Ω(ω), Ω(ω)⟩` is nonzero for every nonzero holomorphic `ω` (of one sign, the sign being the
  orientation convention fixed with `⟨·,·⟩`; only nonvanishing is used). This makes `ω ↦ Ω(ω)`
  injective. **That nonvanishing is an analytic input in its own right**: it is the positivity of the
  Hodge–Riemann form, i.e. the maximum modulus principle applied to the primitive of `Σ c_j b_j`
  (§5.1(c)), and it is *not* a consequence of isotropy, of the existence of third-kind forms, or of
  Riemann–Roch. Isotropy alone gives only `W ⊂ W^⊥`; positivity is what makes the inclusion an
  equality, and it is the second of the two irreducible analytic inputs, the other being the bilinear
  relation itself (§3.13). Hence `W^⊥ = W`, and every vector symplectically orthogonal to every period vector is
  itself a period vector.

* **The lattice is the integral structure.** In the symplectic coordinates,
  `Λ = { ω′ ↦ ⟨w, Ω(ω′)⟩ : w ∈ ℤ^{2g} }` — the map `H₁(X,ℤ) → V*` read in a symplectic basis. So
  `AJ(D) ∈ Λ` first gives `w ∈ ℤ^{2g}` with `AJ(D) = ⟨w, Ω(·)⟩`; setting `v = 2πi w` then presents
  `2πi·AJ(D)` as the symplectic pairing with `v ∈ 2πiℤ^{2g}`.

Now the criterion in both directions.

* **Forward `(C₀)`.** Take `ω = dx/x`, the logarithmic derivative of a function with divisor `D`. Its
  periods lie in `2πiℤ`, because `log x` changes by multiples of `2πi` around a loop. Then
  `AJ(D)(ω′) = (1/2πi)⟨Ω(ω), Ω(ω′)⟩` is a `ℤ`-combination of the entries of `Ω(ω′)`, i.e. an element of
  `Λ`. This is the long route; the short one is the fibre argument of §§4.2 and 5.2 — `div x = x^*(0) −
  x^*(∞)`, the fibres are homologous, and the monodromy of a fibre is a period — and it is the short one
  that both developments actually run.

* **Converse `(C₁)`.** Suppose `AJ(D) ∈ Λ`, choose `w ∈ ℤ^{2g}` with `AJ(D) = ⟨w, Ω(·)⟩`, and set
  `v = 2πi w`, so `2πi AJ(D) = ⟨v, Ω(·)⟩` with `v ∈ 2πiℤ^{2g}`. Take a third-kind `η` with residue
  divisor `D`. The bilinear relation reads `⟨Ω(η), Ω(ω′)⟩ = ⟨v, Ω(ω′)⟩` for
  every `ω′`, i.e. `Ω(η) − v ∈ W^⊥ = W`. So there is a holomorphic `ζ` with
  `Ω(η − ζ) = v ∈ 2πiℤ^{2g}`: **every period of `η − ζ` is an integral multiple of `2πi`** — the `A_j` and
  `B_j` generate `H₁(X,ℤ)`, so every loop period is an integral combination of these `2g`. Then
  `f = exp(∫(η − ζ))` is single-valued, with divisor `D`: the multiplier around a loop is `exp(2πi m)`.

So the converse rests on **one identity** (the bilinear relation), **one existence theorem** (third kind,
from the residue theorem and Riemann–Roch) and **one linear-algebra fact** (`W` Lagrangian, i.e. Riemann's
relations). The modular proof of `(C₁)` reaches the same conclusion by killing a *multiplier* with a cusp
form's periods instead of normalizing `η` by an integral vector. The two inputs — the parabolic-functional
duality of §4.3(iii) and the bilinear relation here — are the same statement in two geometries ("the
period map is an isomorphism of forms onto a full lattice of cocycles"), and that is as far as the
identification goes: they are not one theorem, and this is the one place where the two developments use
different analysis for one conclusion.

**3.12 The pairing.** As in §2.7. Vocabulary for the consumers, not for `(U)`.

**3.13 The analytic input, exactly.** For a finite `S` and a base point `P₀ ∉ S`, a **frame** at
`(P₀, S)` is `2g` loops `A_1 … A_g, B_1 … B_g` of `X`, all avoiding `S ∪ {P₀}`, such that

 1. every loop period of a holomorphic form is an integral combination of the `2g` frame periods;
 2. every loop avoiding `S` and every form holomorphic off `S` with at worst simple poles has its period
    given by *the same* integral combination of the frame periods **plus** `2πi` times the residues of
    the form in `S` — the integer coefficients being the same for all such forms;
 3. the frame's period vectors of holomorphic forms are isotropic (Riemann's first relation, §3.11);
 4. the bilinear relation of §3.11 holds at `P₀`, up to a period.

These are the four clauses the converse consumes, and none is redundant.

* Clauses 1 and 2 are what pass from the `2g` frame loops to an **arbitrary** loop; the normalization
  of §3.11 controls frame periods only, and the last step of the converse quantifies over every loop
  avoiding `supp D`. Clause 2 fails for a loop through a pole of the form — that is why the loops avoid
  `S` — and its residue term is the topological residue theorem for that loop; the coefficients must be
  independent of the form for the passage to an arbitrary third-kind form to be legitimate.
* Clauses 3 and 4 are Riemann's two relations. 3 alone does not give `W^⊥ = W`; positivity is needed
  (§3.11), and positivity is analytic. 4 is the only statement in the converse that compares the
  analytic periods with the algebraic divisor.
* Two facts of *logic* govern how the frame may be used, and both are mathematical.
  **Coordinates come from generation, not from finite generation.** The integral coordinates of `AJ(D)`
  follow from clause 1 by span induction along the definition of `Λ`; deriving them from a basis of a
  finitely generated `Λ` is circular, because finite generation of `Λ` in this development is itself a
  consequence of the converse. **The base point is part of the datum.** Clause 4 is stated at `P₀` and
  the loops avoid it. The universal statement follows only through
  `AJ_{P₀′}(D) − AJ_{P₀}(D) ∈ Λ` for `deg D = 0` — the integral's calculus plus degree zero — which is an
  adapter, not a weakening of clause 4.

The clauses divide by kind, and that division is what makes the route question a question about
presentations rather than about mathematics. Clause 1 and 2 are **topological**: the period lattice is
the image of `H₁(X,ℤ)` (§3.4), so generating it means generating the homology, and nothing about
divisors — which is all Riemann–Roch sees — can generate cycles. Clause 3 is **algebraic in content but analytic as a statement about periods**:
on a curve `Ω¹ ∧ Ω¹ = 0`, so isotropy is the shadow of a trivial algebraic identity, but the identity
about `∫` still needs cycles. Clause 4 and positivity are **analytic**, both proved by analysis of the
surface (a cut surface with Stokes, and a maximum modulus). The third-kind existence that clause 2
presupposes is **algebraic** (Riemann–Roch, plus the vanishing of the residue sum). In particular
Riemann–Roch reaches none of clauses 1–4: they are statements about the integral structure
`H₁(X,ℤ) → V*`, while Riemann–Roch is a statement about the cohomology of divisors. The only algebraic
road to them is the de Rham comparison together with Hodge theory, which needs the same positivity and
is strictly heavier than the analysis of the cut surface.

Written as a table, with the two sides of the subject side by side:

| input | general curve | modular curve |
|---|---|---|
| third-kind existence | algebraic: Riemann–Roch, the residue sum being the only obstruction | analytic: the multiplier construction on `ℍ` |
| positivity of the period pairing | analytic: maximum modulus | analytic: maximum modulus (the same argument) |
| bilinear relation | analytic: the reciprocity law on a cut surface | analytic: the same identity, as the Petersson–period pairing on the tiled fundamental domain (§3.14) |
| generation of `Λ` by loops | topological: a frame of loops | not wanted: the periods are segment integrals |

The table is the mathematical content of "the two routes are not two developments": three rows are shared
(two of them analytic, with the same argument on both sides, and the third algebraic on one side and
analytic on the other), and the one row that is general-side-only is the one no algebraic argument reaches.

**Excluded on purpose.** Charts as interface objects (they are how §5 proves things); the dissection
(likewise, and only for constructing `ω_D`); the residue theorem as a statement about `Pic⁰`; the genus
formula except where a consumer literally says `2g`; and any Hecke action on a non-modular curve — there
is none, and inventing one would be a mathematical error, not a generalization.

### 3.14 Correction (2026-12-08): the bilinear relation is on both sides

§3.13's table used to file the bilinear relation as *general-side only, absent on the modular side*,
because "the multiplier is killed by a cusp form's periods instead". **That classification is wrong, and
it is the one place this note misled the port.**

The two are one identity. On the general side it is §3.11's

```
⟨Ω(ω), Ω(ω′)⟩ = 2πi · AJ(D)(ω′)
```

— the reciprocity law of the pin, stated on a cut surface. On the modular side the same identity reads,
for `f` a cusp form of weight two and `g` a cusp form against which the Petersson integral is taken,

```
I · pet(f, g) = I/2 · Σ_q (conj periodOf Γ (γ_T q) f) · (edge integral of g on the ray −1/2 + iy)
               + 1/4 · Σ_q (conj periodOf Γ (γ_S q) f) · (edge integral of g on the arc)
```

i.e. the Petersson pairing of `f` is a `periodOf`-weighted sum of the boundary edges of the tiled
fundamental set. "Killing the multiplier with a cusp form's periods" *is* this: to exhibit the `f` whose
periods kill the multiplier one must first know that `f ↦ I·pet(f, ·)` lands in the period lattice's
dual exactly on the integral characters, and that statement is the displayed identity. There is no
second analytic input on the modular side; there is one input, spelled twice.

Three consequences, and they are why this correction matters rather than being a footnote.

1. **The analytic core is one development.** §0.5's count is unaffected in arithmetic — two statements,
   positivity and the bilinear relation — but they are now shared by both sides in the strong sense: the
   ported instance of the second is `AlgebraicCurve/AbelJacobi/Normalization.lean` (whose own docstring
   says it is "the one place where Riemann's bilinear relation enters"), and the modular instance is the
   displayed identity, which is not ported.
2. **The modular spelling is the same computation, not a chart comparison.** §4.3(iii) — the
   parabolic-functional duality — is the identity, and the part of §4.6 item 6 that `(C₁)` uses, the
   normalized reading of the differential along the boundary segments, is the same Stokes computation.
   Neither needs the geometric dictionary that §4.6 prices as expensive.
3. **The rest of item 6 is a different obligation.** §4.1(d)'s `Λ_Γ = Θ^*(Λ)` and the quotient charts are
   what `(U)` *at `X_Γ`* needs, i.e. what makes `(M)` an instance of `(U)`; `(C₁)` is proved from the
   identity and never compares the two lattices. The two must be priced separately, which is the
   distinction this correction exists to keep.

The ported half of the identity's input is real: Stokes on the modular domain `𝒟`, the coset tiling of
the fundamental set, the Petersson pairing's nondegeneracy, and the coset tiling of the Petersson
integral are all in the tree. What is missing is the boundary bookkeeping that turns them into the two
displayed lines.

## 4. The trace on the modular side

Notation as in §2.1. Everything here is about `X_Γ`; `g` is not used.

### 4.1 The period datum

**(a) The integral.** `per(τ₀,τ₁)` is an explicit interval integral, additive in the endpoints.
*Ported*: the integrand and the primitive-difference formula, of which additivity is the two-line
consequence (`ModularForms/EichlerShimura/PeriodOf.lean`).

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
differential side. *Ported at `Γ₁(M)`* (`ModularCurve/X1/RegularDifferentialsCuspForm.lean`), and in the
pin at `Γ₀(N)` too. *At `Γ_H(M)` it is **not** in the tree*: the case of the group in between is owed, and
it is the one place where the modular side must add to the dictionary.

### 4.2 Forward Abel `(C₀)`

Take `x ∈ F^×` with `div x = D`, so that `D = x^*(0) − x^*(∞)`, and let `x^*t` be the divisor of `x − t`.
For fixed `t`, `t′` the divisors `x^*t − x^*t′` are homologous — the fibres of `x` over a path between the
two values sweep an annulus — so the functional `AJ(x^*t) − AJ(x^*t′)` is a sum of loop integrals against
`Θ(f)`, i.e. lies in `Λ_Γ`. Hence `t ↦ AJ(x^*t)` is locally constant modulo `Λ_Γ` off the finite set of
critical values of `x`; the complement is connected, so it is constant there, and the limits at `t = 0` and
`t = ∞` — where the fibre becomes the divisor itself — give

```
Σ_τ c(τ) ∫_I^τ f dτ  =  AJ(D)(f)  ∈  ℤ·{ per(γ)(f) : γ ∈ Γ }  ⊂  Λ_Γ .
```

Two remarks. First, nothing here uses modular forms: the only property of `f dτ` used is that it is a
holomorphic form, so the argument is literally the one the general side runs (§5.2) — neither side uses
the bilinear relation for this direction, and the pin's proof of both is exactly this fibre argument.
Second, this is where the `q`-expansion model of `F` enters — `x` is a ratio of integral `q`-expansions,
and the identification of `x` with a meromorphic function on `ℍ*/Γ` is the place dictionary.

*Not ported.* The pin reduces it to this necessity statement on the quotient surface `Γ\ℍ*`, and neither
that nor the assembly at `Γ_H` is in the tree, though the place dictionary and the transformation law
are.

### 4.3 Converse Abel `(C₁)`, and its engine

Three steps and a descent.

**(i) A third-kind form on `ℍ`.** For `D = Σ_τ c(τ) pt(τ)` of degree `0`, construct a weight-two form `ω`
on `ℍ`, `Γ`-invariant under slash, with exponential decay at every cusp and simple poles whose residue at
`τ` is the push-forward coefficient `e_τ·c̃(pt τ)` (a pole only where that coefficient is nonzero). Note
that the character belongs to the next step, not to this one: `ω` is invariant. *Not ported*: in the pin it
is `ComplexPlaceDictionaryOf.exists_slashInvariant_residue_eq_of_degree_eq_zero_gammaH`, a construction with
a 300-node closure, and it is where the slash/`q`-expansion machinery of the modular dictionary is spent.
Mathematically it is the existence theorem of §3.11 on the simply-connected `ℍ`: the obstruction to
prescribed residues is their sum, which vanishes; the work is the slash-invariance, an orbit sum that
converges at the cusps.

**(ii) Exponentiate.** `F₁ = exp(∫ω)` is meromorphic with multiplier `χ(γ) = exp(∫_γω)` and divisor `D`:
exponentiating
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
period functional, and the period map from `S₂(Γ)` onto such functionals is the content of it. The port
has the lattice that duality rests on — a `ℤ`-basis of the parabolic homs, the fact that the period map of
a cusp form is one, and the rank bound (`ModularCurve/Period/ParabolicHomsBasis.lean`) — but not the step
from a parabolic hom to a cusp form realising it, which is where this item's work sits.

**That step is the bilinear relation (§3.14), not a separate input.** Realising a parabolic hom by the
periods of an actual cusp form is the displayed identity of §3.14: `I · pet(f, g)` as a `periodOf`-weighted
sum of the boundary edges of the tiled fundamental domain. So this item is not a third analytic
requirement on the modular side — it is the second one, and its proof is one Stokes computation on the
tiled fundamental domain, whose analytic inputs (Stokes on `𝒟`, the coset tiling, the Petersson
nondegeneracy) are ported.

**(iv) Descend (GAGA for `X_Γ`).** A `Γ`-invariant meromorphic `F` on `ℍ` with controlled cusp behaviour is
the realisation of an element of `F`: invariance plus cusp growth gives a finite-tailed `q`-expansion,
which lies in the field by construction. *Not ported.*

### 4.4 Surjectivity `(C₃)` — and the lemma it shares with the general side

The pin does not use Jacobi inversion at `X_Γ`. It uses the ported spanning statement:

* every `φ ∈ V*` is a finite `ℤ`-combination `Σ_k n_k per(I,τ_k)`;
* `D = Σ_k n_k([τ_k] − [I])` has degree `0` and `AJ(D) = φ` modulo `Λ_Γ`;
* hence `AJ` is onto.

The abstract content is a proposed common lemma, and the general side uses the same argument:

> **Period surjectivity.** Let `Φ` be the Abel–Jacobi map on degree-zero divisors of a complex curve.
> `Φ` is a homomorphism, so its image is an additive subgroup of `ℂ^g`. At a *frame* — `g` points at
> which the evaluation matrix of a basis of `V` is invertible — `Φ` is a local homeomorphism, so the
> image has an interior; an additive subgroup of a finite-dimensional real vector space with an interior
> is everything. Hence `Φ` is onto.

On the modular side the frame is a set of points of `ℍ` and the local-homeomorphism input is the
ported spanning development; on the general side it is a set of points of `X` and the corresponding
surface input. **The shared argument is clear; a single abstract theorem with both instantiations is
still owed.** The general statement is Jacobi inversion in its surjectivity form —
"every degree-`g` class has an effective representative" follows by the shift by `gP₀` — and the pin's
own `Jacobi inversion for complex algebraic function fields` proves it by exactly this argument, the
image being an additive subgroup of `ℂ^g` that contains a neighbourhood of `0`
(`AlgebraicCurve.exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice`). What the pin never
uses is the θ-divisor form of inversion: that `Sym^g X → Pic^g` is birational, or that every class of
degree `≥ 2g − 1` is effective. Surjectivity is the whole of what `(U)` and the divisibility row consume.

### 4.5 The operator clause

The four clauses of `(M)` are **one** statement applied four times: the identity of §5.4 with the
correspondence being `T_ℓ` (`ℓ ∤ M`), `U_q` (`q ∣ M`), the diamond `⟨d⟩`, or — in the anti-linear case of
§5.4 — the Galois action of complex conjugation. What the modular instance adds to §5.4 is the four
stabilities that make the transposed operators descend to `V*/Λ_Γ`, and the identification of each
*geometric* correspondence with the named operator on `V` — which is not a premise a consumer supplies but
§5.4 itself at that correspondence. The port has the stabilities:

* the lattice is stable under the transposed `T_ℓ`, `U_q`, `⟨d⟩` (*ported*, unconditionally, so the pin's
  three operator hypotheses are theorems, `ModularCurve/Period/HeckeStability.lean`);
* the period map is Hecke- and diamond-equivariant — `g = T f` gives `periodMapOf g = T ∘ periodMapOf f` —
  (*ported*, `ModularCurve/Period/PeriodMapHecke.lean`, in the coset form the correspondences actually
  take), and this is the `Γ`-side of the same coset computation the divisor-level identity performs on
  classes;
* the fourth stability is two lines from the ported `J`-law (§2.1): `φ′` of `per_γ` is `per_{JγJ⁻¹}`, and
  `JΓ_H(M)J⁻¹ = Γ_H(M)`. The statement is not in the tree; the mathematics of it is, done;
* the correspondences themselves exist with their finiteness and norm data (*ported*,
  `ModularCurve/XH/Inputs.lean`).

What is missing is the **divisor-level** form of the identity — the Abel–Jacobi value of the
pushed-forward Hecke divisor is the transposed operator applied to the Abel–Jacobi value. It is the pin's
premise `…exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf`, it is *not* ported, and it
is the modular instance of §5.4. Its absence is the one place where the modular mouth's operator clause
still leans on an unported statement, and it is also exactly what identifies the geometric correspondence
with the operator on `V`.

The pin states these clauses once per model of the function field: over `ℂ`, where the diamond enters
through a characterisation of its action on `q`-expansions, and over `ℚ̄`, where it enters as a chosen
automorphism of `ℚ̄·F₀` and the conjugation as the Galois action of `complexConjugation`. The difference is
which model carries the operators, not which theorem is being proved, so a port states them once.

The assembly of `(M)` — that the bijection is equivariant — is bookkeeping once the criterion holds and
the four stabilities are given; it is not ported either.

### 4.6 What the modular side still owes

1. the third-kind form on `ℍ` with prescribed residue divisor;
2. its exponentiation, and the multiplier's character;
3. the multiplier-killing cusp form (the parabolic-functional consequence);
4. GAGA for `X_Γ`;
5. forward Abel at `Γ_H`;
6. the **differential dictionary and quotient uniformization at `Γ_H`** — `S₂(Γ_H) ≅ H⁰(X_H,Ω¹)`
   with the normalized pullback reading, the projection of segments to actual paths of places, and the
   exact segment-equals-loop identity and the control of loop periods by path lifting, with
   `Λ_Γ = Θ^*(Λ)` as its lattice corollary (§4.1(d), §3.10) — without which the modular period datum is
   not the curve's period datum, so that `(M)` is not an instance of `(U)` at all;
7. the divisor-level form of §5.4 at each of the four correspondences, and the assembly — the
   equivariance of the bijection for them.

Items 1–4 are one block: the analytic content of "period ⟹ principal" at a modular curve. Item 5 is the
fibre argument of §4.2 read through the dictionary, and it is the cheap half. Item 6 is the bridge, an
analytic uniformization package rather than bookkeeping: the quotient charts, projected paths and
normalized differential reading are its content. Item 7 is one identity —
§5.4 — plus one bookkeeping step, over a bijection that exists as a map of sets.

**Two qualifications of that list (§3.14).** Inside items 1–4, item (iii) is not a separate requirement:
it is the second analytic input of §3.13 in its modular spelling, the identity
`I·pet(f,g) = Σ periodOf · (edge integrals)`, and its proof is that one Stokes computation. And item 6 is
what `(U)` *at `X_Γ`* would need, i.e. what makes `(M)` an instance of `(U)`; the criterion `(C₁)` does
not need it, because `(C₁)` is proved from the identity directly and never compares the two lattices. The
two must be priced separately: item 6 is `Λ_Γ = Θ^*(Λ)` plus the charts, and it is not on the `(C₁)` route.

## 5. The trace on the general side

### 5.1 The period datum at an arbitrary complex curve

**(a) The surface.** `X` is a compact connected Riemann surface whose points are the places and whose
meromorphic functions are `F`, with the order dictionary. *Ported* (the charted structure; the chart at a
place is the one in which the reading of `f` has order `ord_v f`).

This is a **theorem from the field datum, not a hypothesis of the interface**: over `ℂ` a separating
transcendental generator gives the topology and, at every place, a chart in which the reading of `f` has
order `ord_v f`, and with those charts the surface is compact and connected. The algebraic prerequisites
of the converse are theorems from the same datum as well — the curve axioms (finite-dimensional residue
fields, a rank-one module of differentials, principal divisors) over a perfect field, and with them a
canonical divisor. So the interface assumes nothing beyond `F` being a one-variable function field over
`ℂ`; in particular it carries no chart hypothesis, and the charted structure cannot be misused as an
extra input.

**(b) The integral.** The path integral as a primitive difference is *ported as a definition*, together
with the Abel–Jacobi vector and divisor and the path-period lattice. Its *calculus* — additivity,
independence of subdivision, "integral = sum of chart integrals" — is **not** ported, and is the first
piece of B's analysis (§3.3).

**(c) The lattice.** `Λ` free of rank `2g`, discretely embedded, `ℝ`-spanning `V*`. The pin proves the
three clauses separately. (i) *Real span*: a real-linear functional vanishing on every loop period gives
a nonzero combination `ξ = Σ c_i b_i` whose primitive has constant real part; the maximum modulus
principle at a point where the real part of the primitive is maximal makes `ξ` vanish, and independence of
the `b_i` kills `c`. That is the same statement by the same argument as the ported modular real
non-degeneracy of §4.1(c). (ii) *Discreteness*: at a general-position frame the evaluation matrix of a
basis of `V` is invertible, so the Abel–Jacobi map has open image, and its intersection with `Λ` is
trivial once the converse is applied at the frame — this half of the clause therefore rests on **(C₁)**,
not on separate analysis. (iii) *Rank*: `dim V = g`, ported. Riemann's relations reach this clause only
through (ii)'s use of the converse, and not through a Hodge decomposition or the Lagrangian property.
*Nothing of this is ported*, but the statement is the *same* as §4.1(c), (i) is the same proof, and (ii)
is the inverse function theorem.

**(d) The dictionary.** Definitional: `V` *is* the space of holomorphic differentials. There is nothing to
prove — the asymmetry of §4.1(d).

### 5.2 The criterion

*Forward* `(C₀)`: the fibre argument of §4.2, and no bilinear relation. `div x = x^*(0) − x^*(∞)`, the
fibres of `x : X → ℙ¹` over a path are homologous, so `t ↦ AJ(x^*t)` is locally constant modulo `Λ` off
the finitely many critical values, hence constant there, and the limits at `0` and `∞` give
`AJ(div x) ∈ Λ`. (The bilinear relation of §3.11 also proves this direction with `ω = dx/x`, whose
periods are `2πiℤ`, but that is a longer route to the same place and is not the pin's.)

*Converse* `(C₁)`, in three steps mirroring §4.3:

1. a third-kind form `η` with residue divisor `D` (Riemann–Roch; §3.11);
2. **normalization**: `AJ(D) ∈ Λ` gives `w ∈ ℤ^{2g}` with `AJ(D) = ⟨w, Ω(·)⟩`; put `v = 2πi w`. The
   bilinear relation then puts `Ω(η) − v ∈ W^⊥ = W`, so `Ω(η − ζ) = v` for some holomorphic
   `ζ`. Every period of `η − ζ` is then an integral multiple of `2πi`. This is the step that uses the
   lattice, and it is the general side's analogue of §4.3(iii)'s multiplier-killing;
3. **exponentiate**: `f = exp(∫(η − ζ))` is single-valued with divisor `D`.

The port has the *vocabulary* of step 1 — radial regions, loops, arcs, the boundary-integral reading of a
form — and neither the surface residue theorem in that language, nor the existence of a paired cell
family; of the algebraic half of step 1 it has prescribed orders for functions and Riemann–Roch, but not
the differential form of the residue prescription, which is the pin's
`exists_ordDifferential_ge_neg_one_and_evalAt_eq_of_degree_eq_zero`. So the honest shape of B's engine: one
construction (third kind, normalize, exponentiate) whose difficulty is mostly in the normalization, and
whose language the port already speaks.

### 5.3 The universal clauses from `(U)`

`(T)`, `(D)`, `(F)` follow from §3.8; `(C)` from §5.4.

### 5.4 The change-of-variables identity

For a correspondence `(φ,ψ)` let `T = tr_φ ∘ ψ^* ∈ End_ℂ(V)`. Then

```
AJ( ψ_* φ^* D ) = T^*( AJ(D) )        in V*/Λ ,
```

the **change-of-variables identity for integrals along a correspondence**: the adjunction
`∫_{ψ(γ)} ω = ∫_γ ψ^*ω` plus the fact that `tr_φ` is the fibre-sum dual of `φ_*`. The interface also
needs the conclusion `T^*Λ ⊂ Λ`, which is part of the pin's correspondence theorem: only then does
`T^*` descend to `V*/Λ`. With that stability, a word in correspondences acts on `V*/Λ` by the
`ℂ`-linear transpose of its action on `V`, and **(C)** follows: killing `V` forces the `ℂ`-linear map
to be zero, hence the action on the torus to be zero.

This is the **only** functoriality the interface needs. Three of the four operator clauses of `(M)` are it
with a `ℂ`-linear correspondence — `T_ℓ`, `U_q`, or the diamond — and with the correspondence's action on
`V` supplied as input (§4.5). The fourth, conjugation, is the *anti*-linear case: the operator on `V` is
`f ↦ conj(f ∘ J)` (`J = [[−1,0],[0,1]]`, so `Jτ = −τ̄`), which is `−conj` of the pull-back of a holomorphic
form along the anti-holomorphic involution `τ ↦ −τ̄` — the sign is the Jacobian `d(−τ̄) = −dτ̄`, and it is
the `−` in the pin's `φ′(g) = −conj(φ f)` — and the adjunction `∫_{ψγ}ω = ∫_γψ^*ω` holds with `conj`
carried through, so the transpose is again the map on period functionals, with the coefficient
conjugation on values. What is *not* the same in the two cases is only what the transposed operator must
preserve: `Λ` in either case, which for the three `ℂ`-linear operators is the ported stability theorems
and for conjugation is the two lines of §2.1. So the four clauses are one statement, not four; and the
divisor-level Hecke compatibility the pin proves at `X_Γ` is this identity at the Hecke correspondence,
not a second intertwining.

### 5.5 What the general side still owes

1. the path integral's calculus (§5.1(b));
2. the lattice (§5.1(c)): the maximum-modulus real-spanning lemma the port has in modular form, the
   inverse-function-theorem step at a frame, and the rank `dim V = g` — its discreteness step being item 4,
   so that nothing here is independent analysis;
3. forward Abel (§5.2) — the cheap half, the fibre argument, the same as §4.2;
4. converse Abel: third-kind existence and its surface residue theorem, the normalization by the
   bilinear relation, the exponentiation (§5.2);
5. the period surjectivity argument at `X` (§4.4) — the same proof pattern as the ported modular one;
6. the change-of-variables identity for correspondences (§5.4).

Item 4 is the genuinely non-modular analysis, with the third-kind construction and the bilinear relation in
it; item 2 is thin and its second step is item 4; 1 is local; 3 is one monodromy argument; 5 uses an
argument the port has in another geometry; 6 has a modular counterpart in period-map form.

## 6. The logic of the two routes

### 6.1 The table

`A` = the modular instance at `X_Γ`; `B` = the general instance at a complex curve. "Ported" means the
mathematics of that cell is in the tree.

| interface item | `A`'s proof terminal | `B`'s proof terminal | `A` ported? | `B` ported? |
|---|---|---|---|---|
| integral and additivity | segment integral, primitive differences | chart pieces, chain rule | **yes** | definition only |
| lattice `(C₂)` | span, basis, real non-degeneracy, rank bound | real span (same maximum modulus), local inversion + converse, rank | **yes** | no |
| surjectivity `(C₃)` | period spanning (shared proof pattern) | the same argument, over a product of balls | **yes** | no |
| forward Abel `(C₀)` | fibre sums on `ℍ*/Γ`, plus the dictionary | the same fibre argument on `X` | no | no |
| converse Abel `(C₁)` | third kind on `ℍ`, multiplier, GAGA | third kind on `X`, bilinear normalization, exp | no | no |
| correspondence identity (§5.4) | the period functional's Hecke/diamond equivariance (the `Γ`-side of the coset computation); the divisor-level form is the pin's premise | change of variables, Hurwitz | half: period map yes, divisor level no | no |
| operator clause `(M)` | §5.4 with four correspondences, plus their action on `V` | — | four stabilities (one in two lines, §2.1); assembly no | — |

Three readings of the table:

* **The general criterion and the divisor-level correspondence identity are new to the tree on both
  sides**, and only the converse is different mathematics. The modular bridge is an additional missing
  item: the `Γ_H` normalized differential dictionary and the exact projected-segment identity are not in
  the port. They are not definitional consequences of the segment integral.
* **The converse rests on one identity**, the bilinear relation, and both proofs of the converse use one
  construction, the third kind. So the analytic core of the subject is two statements, not two
  developments.
* **What the modular side does not have, and the general side needs, is**: the integral's calculus on a
  surface, one maximum-modulus lemma in its surface form, the inverse-function-theorem step at a frame,
  and the third-kind construction with the bilinear relation that normalizes it. Forward Abel is not on
  that list — both sides prove it by the same fibre argument — and everything else in B's body is
  vocabulary the port already speaks, the dissection included, which is a means to the third-kind
  construction and not a clause of the interface.

### 6.2 The implications that hold

```
(M)  ⟹  (U) at X_Γ                                      (through the map-level bridge of §3.10)
(U) at a curve  ⟹  (T),(D),(F) at that curve
(U) + stable change of variables  ⟹  (C) at that curve
(D) + Weil reciprocity  ⟹  the pairing at that curve
```

Here `(U)` is the canonical Abel–Jacobi uniformization, not an arbitrary group isomorphism.

### 6.3 The implications that do not hold

```
(M)  ⇏  (U)              (one curve cannot imply all curves)
(U) at X_Γ  ⇏  (M)      (a uniformization carries no Hecke action)
```

### 6.4 Where the routes actually differ

Not in the conclusion, and not in the difficulty of any one analytic item:

1. **Two spellings of one step.** Both engines do "third kind + remove the obstruction + exponentiate";
   `A` removes a multiplier using a cusp form's periods, `B` moves the period vector onto an integral one
   using the bilinear relation. Same three steps, two geometries. The two inputs are the same statement in
   the sense of §3.11 — the period map is an isomorphism of forms onto a full lattice of cocycles — and
   *not* one theorem: the identification is an analogy of shape, which is all a merged vocabulary needs
   and all it should claim. That vocabulary states the step once, with the input as a parameter.
2. **The quantifier.** The demand as measured contains the universal statements; satisfying it as
   computed requires the general instance. Removing the general instance from the demand means
   re-proving its consumers at modular curves, statement by statement.

### 6.5 What would settle the route, mathematically

One question, and it is finite: **for each universal statement in the demand, at which curves do its
demanded consumers pose it?** Each curve has one of three answers:

* **modular**: `(M)` carries it; the consumer can be re-proved against `(M)`;
* **elliptic**: the Weierstrass theory carries the torsion independently of both instances — not
  hypothetically, since the port already has the ℘-uniformization `ℂ/Λ ≅ E(ℂ)`
  (`Elliptic/PeriodPair/Uniformization.lean`);
* **general**: neither instance helps; `(U)` at that curve is owed, i.e. items 1–6 of §5.5.

The partial evidence already in hand: the torsion-order hub's twelve consumers are all modular Jacobians
(`J₀`, `J₁`, `J_H`) — that one is checked, not conjectured; the divisibility lemma's thirty-two consumers
are the modular reduction/inertia/pairing rows together with the general-curve toolkit (pairings, torsion
bounds, glued counts), whose own consumers in the cone are again about `J_H`, `J₀` and `J₁`; and the
elliptic rows are carried by the Weierstrass theory. On this reading no consumer needs `(U)` at a curve
that is neither modular nor elliptic, and the general instance would be carried for the sake of the
*statements* rather than their *instances*.

That reading is not proved here. Taking it is a statement-by-statement inventory of the demand, and it is
the one remaining mathematical task between this note and the route decision. This note's contribution to
it is the vocabulary: the inventory is taken over **curves**, and the only question per curve is "which
instance of the period datum proves `(U)` here". Everything else in the demand is the same clauses of
§3.7.

### 6.6 The two presentations of `Pic⁰`

Two descriptions of `Pic⁰` are in play, and they are not two proofs of one theorem.

* **Analytic**: `Pic⁰ ≅ V*/Λ`, with `V = H⁰(X,Ω¹)` and `Λ` the image of `H₁(X,ℤ)`. Transcendental — this
  is the uniformization, `Λ` has no algebraic definition, and the identification is the exponential
  sequence. `(U)` and `(M)` are statements in this description.
* **Algebraic**: `Pic⁰` as the group of degree-zero divisor classes, the identity component of the
  Picard group, a `g`-dimensional abelian variety, with cotangent space `H⁰(X,Ω¹)` by Serre duality and
  the Weil pairing provided by the reciprocity law of the residue symbol. `(T)`, `(D)`, `(F)`, `(C)` and
  the pairing family are statements in this description.

Each of the second group has an algebraic proof that mentions no period. For an abelian variety `A` of
dimension `g` over an algebraically closed field of characteristic `0`: `A[n] ≅ (ℤ/n)^{2g}`, giving
`(T)`; `A` is divisible, giving `(D)`; `(F)` follows from `(T)`; and `(C)` is Lie algebra: the cotangent
space of `Pic⁰` at the identity is `H⁰(X,Ω¹)`, a correspondence acts on `Pic⁰` by an endomorphism whose
tangent map is its action on that space, and an endomorphism of a connected group whose tangent map
vanishes is constant, hence zero. `g = dim V` is Riemann–Roch, hence algebraic. So the arithmetic interface does not
need the analytic package, and the analytic package does not need the arithmetic: the two descriptions
serve different rows, and the analytic one is a *presentation*, not a foundation.

Three limits of that statement, so that it is not read as more than it says.

* It does not make the analytic route avoidable for `(U)` and `(M)`: those are analytic statements. Their
  content is §3.13's four clauses — the integrality of period coordinates, positivity, and the two
  relations — together with the criterion `(Ab)` in both directions and surjectivity, since the
  isomorphism `Pic⁰ ≅ V*/Λ` asserts exactly the criterion plus that the period map is onto. No algebraic
  argument reproduces it, because `Λ` is not algebraically definable.
* It does not make the algebraic route cheap. That `Pic⁰` is a `g`-dimensional abelian variety, with
  its cotangent identified with `H⁰(Ω¹)`, its divisibility, its torsion and the Weil pairing, is a
  substantial theory — Riemann–Roch plus reciprocity is its beginning, not its end. Neither route is a
  shortcut for the other; they differ in kind, and both are deep.
* It leaves `(Ab)` where it was. The criterion is about `AJ`, in both directions, so it needs the
  analytic package whichever presentation the arithmetic rows are read in. `(Ab)` is the one place where
  the two descriptions must be compared, and the comparison is §3.13 clause 4.

## 7. Checkable claims

1. **The modular mouth uses no classical inversion.** Read its Hecke-input bundle and four stability
   hypotheses of
   [`…pic0_complex_xH_quotient_periodLatticeOf`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf.lean):
   none is inversion; the surjectivity input is the period-spanning statement. Cheapest claim to falsify,
   most consequential.
2. **All four of the modular mouth's stability hypotheses are theorems.** The lattice's stability under
   the three transposed Hecke/diamond operators is ported; the fourth, conjugation, is two lines from the ported
   `J`-law and `JΓ_H(M)J⁻¹ = Γ_H(M)` (§2.1). So no stability hypothesis is extra mathematics. (The
   fourth's *two lines* are not in the tree; they are the only unported mathematics in the four.)
3. **The general side's new analysis is what the mouth's proof calls beyond the ported algebra.** The
   charted-space mouth
   [`exists_addEquiv_quotient_submodule_of_chartedSpace_complex`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AlgebraicCurve_Pic0_exists_addEquiv_quotient_submodule_of_chartedSpace_complex.lean)
   itself has only curve, chart and canonical-divisor hypotheses. Its proof calls six pin rows:
   discreteness and real span, forward and converse Abel, surjectivity, and the two ported algebraic
   inputs `dim H⁰(Ω¹) = g` and essential finite type (plus a local `ℤ`-lattice freeness/rank step). The
   first four are items 2–5 of §5.5; items 1 and 6 are used inside their proofs and in `(C)`, rather
   than appearing as premises of the mouth.
4. **The two Abel theorems are one schema — for the converse.** The modular engine is a third-kind
   construction on `ℍ` with a multiplier; the general engine is a third-kind construction on `X` with
   normalized periods. Read the proof ideas of the two converse statements: the same three steps. Forward
   Abel is not part of that schema: it is the fibre argument on both sides (§§4.2, 5.2).
5. **The bridge has an analytic construction; the isomorphism is a further theorem.** The map
   `f ↦ f dτ` from `S₂(Γ)` to `Γ`-invariant forms on `ℍ` is tautological, but identifying its descent
   with the first-kind differentials of the algebraic place surface is not. One must construct the
   quotient charts, project a segment to an actual path, and normalize the differential's chart reading.
   Given those inputs, the exact segment-equals-loop identity is a primitive-difference computation. That
   the induced map onto `H⁰(X_Γ,Ω¹)` is an isomorphism — `dim S₂(Γ) = g(X_Γ)` — is Riemann–Roch plus
   the differential side.
6. **The pairing needs only divisibility and reciprocity** — and divisibility only for the
   non-degeneracy clause, the `g_i` of the definition existing because `nD_i` is principal. Read the
   premise list of
   [`Pic0.exists_antisymmWeilPairing`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AlgebraicCurve_Pic0_exists_antisymmWeilPairing.lean):
   no polarization, no ample class, no algebraic group.
7. **Surjectivity and inversion share one proof pattern.** Compare the spanning statement's proof (an
   additive subgroup with interior is everything) with
   [`exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AlgebraicCurve_exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice.lean):
   both use that argument, the second over a product of balls at a frame. This does not yet exhibit a
   single abstract theorem with both instantiations; if the arguments differ, §4.4 and §6.4 must be
   revised.

8. **The mouth's four clauses are one statement.** Read the mouth's signature — its Hecke-input bundle
   and four stability hypotheses — together with the two pin lemmas its proof imports: the divisor-level
   Hecke compatibility and the conjugation `J`-law. The `T_ℓ` and `U_q` clauses
   are §5.4 at the Hecke correspondences, and the diamond and conjugation clauses are §5.4 at the diamond
   correspondence and at the Galois action of conjugation (the anti-linear case, its operator on `V` being
   `f ↦ conj(f ∘ J)`), whose transpose statement is the `J`-law. With §2.1 the four stabilities follow, so a
   port that proves §5.4 once owes no separate diamond or conjugation mathematics — only that identity, and
   the identifications it states (§4.6 item 7).

Where this note is most likely to be wrong, in order: the reading of §6.5 (the inventory is partial, and
only its first branch is checked rather than inferred from a fan-in list); the attribution of the
`(C₀)` argument in §§4.2 and 5.2, which is read from the two proofs' scripts and would be the one thing a
different published argument could overturn; the ported/not-ported label on the real non-degeneracy of
§4.1(c), which is read from the module that carries it rather than from a line-by-line comparison with the
general side's maximum-modulus lemma; the outside list of §1.5, whose first two items turn on reading
"ported" as "proved in the named module" — which is what I checked — and whose third, the reduction mod
`ℓ`, I did not read at all. And §6.6, whose assertion that the arithmetic clauses have proofs mentioning
no period is a statement about a road this note does not walk: it presupposes the algebraic theory of
`Pic⁰` as an abelian variety (cotangent, divisibility, torsion, Weil pairing from reciprocity). If that
theory is taken as available, §6.6 is a theorem of the subject; if not, it is a claim about where the
mathematics lies, and its cost is not measured here.

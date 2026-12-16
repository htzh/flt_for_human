# Hecke equivariance by trace of pullback is not the `(C₁)` Abel-converse row

**Status: assessment, 2026-12-15.** Written while the final serial tail of
[WORKORDER-RBR-A-side](WORKORDER-RBR-A-side.md) §6.1 was in dispatch. This note records the
review of a proposed trace-of-pullback proof of Hecke equivariance of the Abel–Jacobi map, and
why it does not close the modular side without the A-side Riemann bilinear block. It proposes no
new porting work; the work order's dependency graph stands. For current row status see §4–§5 of
the work order.

Companions: [WORKORDER-RBR-A-side](WORKORDER-RBR-A-side.md) §1–§2 and §5–§6,
[TOPIC-modular-period-comparison](TOPIC-modular-period-comparison.md) §4,
[TOPIC-modular-period-bridge](TOPIC-modular-period-bridge.md),
[PLAN-consumers-clearance](PLAN-consumers-clearance.md) §5a and §5e.
Pin `anthropics/fermats-last-theorem@aa2d8b3`.

## 1. The two statements at issue

### 1.1 Hecke equivariance of `AJ` (the trace statement)

Let `X` be a compact Riemann surface and let

```text
X  ←π₁  Y  →π₂  X
```

be finite holomorphic branched coverings (the modular case is the Hecke correspondence from
`Γ_0(N,n)\ℍ*` to `Γ_0(N)\ℍ*`).  For a holomorphic 1-form `η` on `Y`, its trace along `π₁` is the
1-form on `X` whose value on a small disk `U` avoiding the branch locus is the sum of the
pullbacks along the local inverse branches `s₁, …, s_d : U → Y`:

```text
Tr_{π₁}(η)|_U = ∑_{i=1}^d s_i^* η.
```

The sheets permute under continuation, so the sum is independent of the ordering and gives a
global holomorphic 1-form on `X` (the possible poles at branch points are removable; see §2.1).
Define the Hecke operator on holomorphic 1-forms by

```text
T_n^* ω = Tr_{π₁}(π₂^* ω),
```

and let `(T_n)_* : Ω¹(X)^* → Ω¹(X)^*` be its dual.  The analytic Jacobian is
`J(X) = Ω¹(X)^* / Λ`, where `Λ` is the period lattice of `X`; the dual map preserves `Λ` (§2.3),
so it descends to an endomorphism of `J(X)`.  The trace statement is then

```text
(H)   AJ(T_n D) = (T_n)_* AJ(D)     for every D ∈ Div⁰(X),
```

where the Hecke operator on divisors is `T_n(P) = (π₂)_*(π₁^*(P))`.

This is a statement about **functoriality of `AJ` under a correspondence**.  It assumes `X`,
`Ω¹(X)`, the period lattice `Λ`, and `J(X)` are already in place, and produces an identity
between two points of the already-defined torus `J(X)`.  It says nothing about whether `AJ` is
injective, and nothing about which divisors are principal.

### 1.2 `(C₁)` at `X_H(M)` (the Abel-converse row)

The target of the modular order is the pin row
`ModularCurve.ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH`
(`133`; [pin source](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH.lean),
[wrapper](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH.lean)).
In the modular mouth module it is the statement

```text
theorem isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ComplexPlaceDictionaryOf (GammaH M H) (xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ)
    (hdeg : Divisor.degree (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) = 0)
    (hΛ : (c.sum fun τ n => n • periodAlongOf (GammaH M H) I τ) ∈ ΛH M H) :
    Divisor.IsPrincipal (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)).
```

This is the **converse direction of Abel's theorem at `X_H(M)`**: from a zero-degree divisor
and membership of its period functional in `ΛH`, one must produce a meromorphic function with
that divisor.  The conclusion is `Divisor.IsPrincipal`, not an equality in a Jacobian.  In the
pin's modular mouth this is the one analytic input still assumed, paired with the already
formal `(C₀)` direction
`ModularCurve.ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal`
in `ModularCurve/Period/CriterionC0XH.lean`.

## 2. What the trace argument establishes

The trace proof is a standard and correct proof of (H) in outline.

### 2.1 The trace is holomorphic across branch points

At a branch point of `π₁`, choose local coordinates `z` on `X` and `w` on `Y` with
`z = w^e`.  Write a holomorphic 1-form near the ramification point as `η = h(w) dw` with

```text
h(w) = ∑_{m ≥ 0} a_m w^m.
```

The local inverse branches are `s_j(z) = ζ_j z^{1/e}` with `ζ_j^e = 1`, so

```text
∑_j s_j^*(h(w) dw)
  = (1/e) ∑_j h(ζ_j z^{1/e}) ζ_j z^{1/e - 1} dz
  = (1/e) ∑_{m ≥ 0} a_m (∑_j ζ_j^{m+1}) z^{(m+1)/e - 1} dz.
```

The character sum `∑_j ζ_j^{m+1}` equals `e` when `e ∣ (m+1)` and `0` otherwise, so the trace is

```text
∑_{k ≥ 1} a_{ek - 1} z^{k-1} dz,
```

which is holomorphic at `z = 0`.  This is the local check only asserted as “coefficients remain
bounded” in the short proof; boundedness is of course enough for the removable-singularity
theorem, but the root-of-unity cancellation is what proves it.  For an unramified point the
trace is locally a sum of pullbacks along biholomorphic inverses, hence holomorphic.  Since the
branch locus is finite, the trace extends uniquely to a global holomorphic 1-form.

### 2.2 Path lifting and the integral identity

Let `P₀, P ∈ X \ B` and let `γ : [0,1] → X \ B` be a smooth path from `P₀` to `P`.  The
covering `Y \ π₁^{-1}(B) → X \ B` is unbranched of degree `d`, so `γ` lifts uniquely to `d`
paths `γ̃₁, …, γ̃_d` with initial points the `d` preimages `Q_{0,i}` of `P₀` and endpoints the
preimages `Q_i` of `P`.  Subdividing `γ` into disks on which the local branches `s_{i,j}` exist
gives

```text
∫_γ Tr_{π₁}(η) = ∑_i ∫_{γ̃_i} η
```

for every holomorphic 1-form `η` on `Y` (change of variables on each subinterval, summing over
all sheets removes the relabeling).

### 2.3 Preservation of the period lattice

If `P = P₀`, the lifts are not individually closed, but their endpoints are the starting fiber
again as a set (monodromy permutes the fiber), hence `∑_i γ̃_i` is a closed 1-cycle on `Y`.
Its pushforward `(π₂)_*(∑_i γ̃_i)` is a closed 1-cycle on `X`.  For any `ω ∈ Ω¹(X)`,

```text
((T_n)_* γ)(ω)
  = ∫_γ Tr_{π₁}(π₂^* ω)
  = ∑_i ∫_{γ̃_i} π₂^* ω
  = ∫_{(π₂)_*(∑_i γ̃_i)} ω ∈ Λ.
```

Thus `(T_n)_*(Λ) ⊆ Λ`, and `(T_n)_*` descends to `J(X)`.

### 2.4 Equivariance on divisors

Taking `η = π₂^* ω` and a path `γ` from `P₀` to `P` gives, for every `ω ∈ Ω¹(X)`,

```text
((T_n)_* AJ(P - P₀))(ω)
  = ∫_γ Tr_{π₁}(π₂^* ω)
  = ∑_i ∫_{γ̃_i} π₂^* ω
  = ∑_i ∫_{π₂ ∘ γ̃_i} ω,
```

which is the period functional of the degree-zero divisor
`T_n(P - P₀) = ∑_i (π₂(Q_i) - π₂(Q_{0,i}))`, modulo `Λ`.  Extending by linearity from the
generators `P - P₀`, and then by continuity from `X \ B` to all of `X` (the fibers and `T_n`
continue across branch points with ramification multiplicities), gives (H).

### 2.5 Review caveats

The argument is sound as a statement about compact Riemann surfaces, but a few points should be
made explicit in any formalization:

* **The `mod Λ` notation in the last step is shorthand.**  The correct conclusion is equality of
  cosets in `Ω¹(X)^* / Λ`, using the lattice preservation of §2.3; writing evaluation “modulo
  `Λ`” for each `ω` hides that `Λ` is a lattice in `Ω¹(X)^*`, not a scalar lattice.
* **Passage to branch points.**  The formula is proved on `X \ B`; extending it to all points
  needs continuity of `AJ`, of `(T_n)_*`, and of the divisor correspondence `P ↦ π₁^*(P)` with
  multiplicities at ramification points.  This is standard but not automatic.
* **The covering and trace infrastructure is not free in Lean.**  One needs finite branched
  coverings, path lifting in an unbranched covering, the trace of holomorphic 1-forms, the local
  `z = w^e` calculation, monodromy permutations of fibers, and pushforward of 1-cycles.  None of
  this is supplied by the already-ported Riemann bilinear block.

The reason the proof is clean is real: it avoids the Hodge star, the Laplacian, harmonic forms,
Cartier divisors, and representability of `Pic⁰`.  Those are simply not what the remaining port
needs.

## 3. Where the A-side RBR actually enters the port

The target `(C₁)` is not proved from the Hecke correspondence directly.  In the pin's modular
route it is the endpoint of the **multiplier/unitary chain**

```text
606 → 275 → 256 → 121 → 242 → 548 → 281 → 495 → 117 → 133.
```

The first premise of row `281`
(`multiplier_eq_one_of_norm_eq_one_of_abelJacobi_mem_periodLatticeOf_gammaH`) is supplied by
the RBR period-lattice row
`petersson_mem_periodLatticeOf_iff_re_periodOf_int_gammaH` (`124`), and that row sits behind the
A-side Riemann bilinear block (`80, 86, 194, 290, 391, 452, 596, 810, 1052`, together with the
landed tiled-boundary rows `267, 693`).  See
[WORKORDER-RBR-A-side](WORKORDER-RBR-A-side.md) §1 and §5.1 for the exact statements and homes.

The mathematical roles of the two blocks are different:

| block | role |
|---|---|
| A-side RBR (`596, 810, 1052, 452, 391, 124, 194, …`) | Riemann bilinear relation on the tiled fundamental set; period-lattice characterization of cusp-form periods; cocycle uniqueness; the `petersson_mem_periodLatticeOf_iff_re_periodOf_int_gammaH` input |
| multiplier/unitary chain (`606, …, 133`) | from period-lattice membership of the multiplier, triviality of the unitary multiplier, killing it by a cusp form, existence of the meromorphic function with the prescribed orders, and finally principality of the divisor `(C₁)` |

None of the RBR rows is a Hecke-equivariance statement about `AJ`.  Conversely, the trace proof
does not prove any of the RBR statements: it does not compute the tiled-boundary integrals, it
does not produce the period-lattice characterization of cusp-form periods, and it does not
construct the meromorphic function required by `(C₁)`.

In the current tree the Hecke-equivariance clauses of the modular mouth theorem are already
proved independently of the remaining cone: they use
`ModularCurve.heckeOperatorHAlong_eq`, `ModularCurve.PeriodMapHecke`-style period
compatibility (`exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf` in
`ModularCurve/Period/HeckeAbelJacobi.lean`), and
`ModularCurve.periodLatticeOf_gammaH_heckeDiamondStable`.  The trace proof could at most be an
alternative account of those already-landed Hecke clauses; it would not remove any of the rows
on the remaining frontier.

## 4. Why the trace argument cannot substitute for the RBR block

1. **Different conclusion type.**  The trace argument proves an equality in
   `Ω¹(X)^*/Λ`; `(C₁)` concludes `Divisor.IsPrincipal`, i.e. the existence of a meromorphic
   function whose divisor is the given divisor.  No step in the trace argument constructs such
   a function or proves injectivity of `AJ`.
2. **Different dependency.**  Row `281` still needs the period-lattice criterion
   `petersson_mem_periodLatticeOf_iff_re_periodOf_int_gammaH`; the trace argument does not
   prove it.  Even if the Hecke-equivariance clauses were reproven by trace, rows `281, 495,
   117, 133` and their RBR input remain.
3. **No bridge to the B-side.**  The B-side uniform `(C₁)` exists in the tree, but the work
   order's §0 absence test holds: no declaration identifies the B-side period lattice
   `AlgebraicCurve` with `ΛH` or with `periodAlongOf`.  The trace proof is about the analytic
   Jacobian of a compact Riemann surface; it neither supplies that identification nor the
   chart/value-level comparison needed to use B-side `(C₁)` at `X_H(M)`.

The only route currently known that would avoid the A-side RBR block is therefore the
comparison/bridge route of
[TOPIC-modular-period-comparison](TOPIC-modular-period-comparison.md) §4 (the value-level
quotient dictionary and the identification of period lattices), which is not measured and was
explicitly left unbuilt in [WORKORDER-RBR-A-side](WORKORDER-RBR-A-side.md) §2.1.  The
trace-of-pullback proof is not that route.

## 5. Disposition

* The trace argument is a clean conceptual proof of Hecke equivariance of the Abel–Jacobi map
  on a compact Riemann surface, and is worth keeping as a reference if an alternative proof of
  the Hecke-equivariance clauses is ever wanted.
* It does **not** remove the need for the A-side RBR block, does **not** prove `(C₁)`, and would
  not have closed the modular side without the multiplier/unitary chain and criterion
  assembly.
* The dependency order of [WORKORDER-RBR-A-side](WORKORDER-RBR-A-side.md) §5–§6 is unchanged:
  RBR → multiplier/unitary chain → `495`/`117`/`133`, then the modular mouth is closed.

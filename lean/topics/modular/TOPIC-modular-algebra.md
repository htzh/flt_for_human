# TOPIC — the pure algebraic layer for `Γ₀(N)`, `ℙ¹(ℤ/N)`, and Dedekind ψ

**Status (2026-12-23): landed.** The Dedekind-ψ/coset algebra of
`ModularCurve/{Defs/ProjectiveLine,Defs/PrimCosetReps,Gamma0Index}.lean` has been
moved into the pure `FLTForHuman/Modular/Algebra/` layer. The old modules remain
as thin compatibility shims, so the historical public names under `ModularCurve`
still resolve.

This file is the **public-API register** for that move and a distillation of the
main mathematical and structural ideas. It deliberately records one correction
to the naive primitive-coset/projective-line formula discussed in the original
working notes.

## 1. Module map and dependency direction

The dependency DAG stays one-way:

```text
NumberTheory/DedekindPsi.lean
            │
            ▼
FLTForHuman/Modular/Algebra/
  ProjectiveLine.lean
  SL2Lift.lean
  BorelQuotient.lean
  ProjectiveLineCount.lean
  PrimCosetReps.lean
  Gamma0Index.lean
            │
            ▼
FLTForHuman/ModularCurve/
  Defs/ProjectiveLine.lean      (export shim)
  Defs/PrimCosetReps.lean       (export shim + cosetConj/cosetTwoVarPoly)
  Gamma0Index.lean              (export shim)
            │
            ▼
  the rest of ModularCurve (geometry, function fields, modular equations, …)
```

The new `Modular/Algebra` files import **nothing** from `ModularCurve`. The old
`ModularCurve` files import the new ones and re-export declarations with `export`.
The `Modular.Algebra` namespace is new; the `ModularCurve` aliases preserve every
existing downstream signature.

Why this split matters: while `Modular/Algebra/*` is being edited, none of the
geometric or function-field `.olean`s are invalidated. Only the small algebraic
targets and (when a compatibility wrapper changes) their direct importers rebuild.

### Why `PrimCosetReps.lean` also needs a count module

`primCosetRepsEquivProjectiveLine` is built from the two independent count facts

* `(primCosetReps N).card = dedekindPsi N` (the `divisorsAntidiagonal` count), and
* `Nat.card (ProjectiveLine (ZMod N)) = dedekindPsi N` (the prime-power/CRT count).

Keeping the projective-line count in `ProjectiveLineCount.lean` avoids a cycle:
`PrimCosetReps` can import the count, while `Gamma0Index` imports both. This is
why the old single `Gamma0Index.lean` became `ProjectiveLineCount.lean` +
`PrimCosetReps.lean` + `Gamma0Index.lean`.

## 2. Public-API register

Every name below is available at its new `Modular.Algebra` path and, through the
compatibility shim, at its old `ModularCurve` path.

### 2.1 `Modular/Algebra/ProjectiveLine.lean`

Pure ring/matrix layer, no number theory:

* `IsUnimodularRow`, `isUnimodularRow_one_left`, `isUnimodularRow_one_right`,
  `IsUnimodularRow.map`
* `UnimodularRow`, `unimodularRowSetoid`, `ProjectiveLine`,
  `instFiniteProjectiveLine`
* `ProjectiveLine.map`, `ProjectiveLine.map_mk`, `ProjectiveLine.map_id`,
  `ProjectiveLine.map_comp`
* `ProjectiveLine.congr` (action of a ring equivalence)
* `projectiveLineProdEquiv`:
  `ProjectiveLine (R × S) ≃ ProjectiveLine R × ProjectiveLine S`
* `projectiveLineZModMulEquiv`:
  `ProjectiveLine (ZMod (M * N)) ≃ ProjectiveLine (ZMod M) × ProjectiveLine (ZMod N)`
  for `M.Coprime N`, obtained from `ZMod.chineseRemainder` and `ProjectiveLine.congr`.

Historical consumers importing
`FLTForHuman/ModularCurve/Defs/ProjectiveLine.lean` keep
`ModularCurve.ProjectiveLine`, `ModularCurve.UnimodularRow`,
`ModularCurve.IsUnimodularRow`, `ModularCurve.ProjectiveLine.map`, and the other
names above through the shim.

### 2.2 `Modular/Algebra/SL2Lift.lean`

The integer gcd/Bézout arithmetic for reduction modulo `N`:

* `exists_coprime_lift`
* `exists_sl2_int_lift`
* `sl2_surj` (surjectivity of `SL₂(ℤ) → SL₂(ℤ/N)`)

`exists_sl2_int_lift` was public in the old `Gamma0Index.lean`;
`exists_coprime_lift` and `sl2_surj` were private there and are promoted in the
new layer. The old compatibility shim exports all three under `ModularCurve`.

### 2.3 `Modular/Algebra/BorelQuotient.lean`

* `borel`, `mem_borel_iff`
* `isUnimodularRow_firstCol`, `firstColumnClass`, `firstColumnClass_eq_iff`
* `borelQuotientEquivProjectiveLine`:
  `(SL₂(R) ⧸ borel R) ≃ ProjectiveLine R`
* `borelQuotientEquivProjectiveLine_mk`
* `quotientComapEquiv` (explicit `Equiv` form of `index_comap_of_surjective`)
* `Gamma0_eq_comap_borel`
* `gamma0QuotientEquivProjectiveLine`:
  `(SL₂(ℤ) ⧸ Γ₀(N)) ≃ ProjectiveLine (ZMod N)`

The old `Defs/ProjectiveLine.lean` shim re-exports this whole interface (including
the `Γ₀` quotient bijection), so it is the natural drop-in replacement for
`Defs/ProjectiveLine.lean` when the `ModularCurve` tree is ready to depend on the
new layer directly.

### 2.4 `Modular/Algebra/ProjectiveLineCount.lean`

* `card_projectiveLine_prime_pow`:
  `Nat.card (ProjectiveLine (ZMod (p ^ k))) = p ^ k + p ^ (k - 1)`
* `card_projectiveLine_mul` (CRT multiplicativity of the cardinality)
* `card_projectiveLine_zmod`:
  `Nat.card (ProjectiveLine (ZMod N)) = dedekindPsi N` for `N ≠ 0`

The prime-power count classifies unimodular rows by whether the first coordinate
is a unit; the non-unit first-coordinate cases contribute `p ^ (k - 1)`. The
prime-power multiplicativity of `dedekindPsi` is imported from
`NumberTheory/DedekindPsi.lean`, not re-proved here.

### 2.5 `Modular/Algebra/PrimCosetReps.lean`

* `primCosetReps`, `mem_primCosetReps`
* `card_primCosetReps_eq_dedekindPsi` (the independent `divisorsAntidiagonal`
  count; its private helpers stay inside the `PrimCosetCount` namespace)
* `PrimCosetRep` (the Finset-as-type abbreviation)
* `primCosetRepsEquivProjectiveLine`:
  `PrimCosetRep N ≃ ProjectiveLine (ZMod N)`
* `card_primCosetReps_eq_card_projectiveLine`

The `q`-expansion definitions remain at the old location:

* `ModularCurve/Defs/PrimCosetReps.lean` defines `cosetConj`, `cosetConj_eq`,
  and `cosetTwoVarPoly` (they depend on `PhiGen`/`LaurentSeries`), and re-exports
  the pure `primCosetReps` API above.
* The old `ModularCurve.Gamma0_index`,
  `ModularCurve.card_projectiveLine_zmod`, and
  `ModularCurve.card_primCosetReps_eq_dedekindPsi` names all still resolve under
  `ModularCurve`.

### 2.6 `Modular/Algebra/Gamma0Index.lean`

* `Gamma0_index`: `(CongruenceSubgroup.Gamma0 N).index = dedekindPsi N`

The old `ModularCurve/Gamma0Index.lean` shim exports the lifting lemmas
`exists_coprime_lift`, `exists_sl2_int_lift`, `sl2_surj` and the prime-power/CRT
counts `card_projectiveLine_prime_pow`, `card_projectiveLine_mul`, and restates
`card_projectiveLine_zmod` and `Gamma0_index` with the historical
`ModularCurve.dedekindPsi` spelling of the right-hand side (the old theorems were
stated inside `namespace ModularCurve` after the `Defs/DedekindPsi.lean` shim came
into scope). The old `Defs/PrimCosetReps.lean` shim likewise restates
`card_primCosetReps_eq_dedekindPsi` with `ModularCurve.dedekindPsi`. This keeps
definitional compatibility for downstream files that rewrite with
`ModularCurve.dedekindPsi_prime` or `ModularCurve.Gamma0_index`.

### 2.7 Left unchanged

* `FLTForHuman/NumberTheory/DedekindPsi.lean` is still the upstream home of
  `dedekindPsi`, `dedekindPsi_prime_pow`, `dedekindPsi_mul_of_coprime`,
  `dedekindPsi_mul_prime`, `dedekindPsiFibre`, `card_fibre`, `Psi`,
  `isMultiplicative_Psi`, etc.
* `FLTForHuman/ModularCurve/Defs/DedekindPsi.lean` is still the `ModularCurve`
  namespaced shim for the pin's `dedekindPsi` spellings.

## 3. Distilled mathematics and structure

### 3.1 Ring-product and CRT splitting

For arbitrary commutative rings `R`, `S`,

`ProjectiveLine (R × S) ≃ ProjectiveLine R × ProjectiveLine S`.

The forward map is the pair of projections; the inverse glues two unimodular rows
by multiplying their Bézout witnesses componentwise. Any ring equivalence
`e : R ≃+* S` acts by `ProjectiveLine.congr e`, so the Chinese-remainder
isomorphism `ZMod (M * N) ≃+* ZMod M × ZMod N` immediately gives

`ProjectiveLine (ZMod (M * N)) ≃ ProjectiveLine (ZMod M) × ProjectiveLine (ZMod N)`

when `M` and `N` are coprime. The point is that CRT is a theorem about ring
products first, and a `ZMod` transport second.

### 3.2 Borel quotient, first column, and `Γ₀(N)`

`SL₂(R)` acts on unimodular rows by left multiplication on the first column, and
`firstColumnClass_eq_iff` says

`firstColumnClass A = firstColumnClass B ↔ A⁻¹ * B ∈ borel R`.

Hence `SL₂(R) ⧸ borel R ≃ ℙ¹(R)`. Since `Γ₀(N)` is the preimage of
`borel (ZMod N)` under reduction `SL₂(ℤ) → SL₂(ℤ/N)`, and that reduction is
surjective, `quotientComapEquiv` identifies the `Γ₀(N)` quotient with the Borel
quotient over `ZMod N`, yielding the explicit

`SL₂(ℤ) ⧸ Γ₀(N) ≃ ℙ¹(ℤ/N)`.

This is stronger than the old `Nat.card` proof: it packages the same bijection as
an `Equiv`, so the `SL₂`-orbit/stabilizer structure is available to later
function-field arguments.

### 3.3 Lifting integral matrices

The arithmetic engine is elementary Bézout over `ℤ`:

* first lift two prescribed residues modulo `N` to coprime integers
  (`exists_coprime_lift`);
* extend a determinant-one matrix modulo `N` to an integral determinant-one
  matrix (`exists_sl2_int_lift`);
* conclude surjectivity of `SL₂(ℤ) → SL₂(ℤ/N)` (`sl2_surj`).

No Borel or `Γ₀` machinery is imported by `SL2Lift.lean`; the lifting is pure
`ℤ`/`ZMod` arithmetic.

### 3.4 The two ψ counts

There are two genuinely independent counts, both ending at `dedekindPsi N`:

1. **Projective line over `ZMod N`.** For a prime power `p^k`, split a
   unimodular row by whether its first coordinate is a unit. The unit case gives
   `φ(p^k)` possibilities for the second coordinate after normalizing; the
   non-unit case gives `p^(k-1)` possibilities after normalizing by the second
   coordinate. The result is `p^k + p^(k-1)`. CRT multiplicativity and the
   prime-power formula for `dedekindPsi` then give `#ℙ¹(ℤ/N) = ψ(N)`.
2. **Primitive coset representatives.** The divisor-sum count over
   `N.divisorsAntidiagonal` counts the fibre over `(a, d)` as
   `(d / gcd a d) * φ(gcd a d)`, proving `#primCosetReps N = ψ(N)` directly,
   without passing through projective lines.

Keeping both proofs is deliberate: the second one is the pin-faithful
combinatorial count for the function-field index set, while the first one is the
structural count attached to the coset/projective-line bijection.

### 3.5 Correction: the naive `(-b, a)` formula is not a bijection

The working notes proposed mapping a Hermite triple `(a, b, d)` to the line
spanned by `(-b : ZMod N, a : ZMod N)`. That formula is **not well-defined** on
all valid triples.

Counterexample: take `N = 6` and `(a, b, d) = (3, 0, 2)`. This triple is in
`primCosetReps 6` since `3 * 2 = 6`, `0 < 2`, and
`gcd 3 (gcd 0 2) = 1`. But the proposed row is `(0, 3)` in `(ZMod 6)²`, and
`gcd (gcd 0 3) 6 = 3`, so the row is not unimodular. The failure also appears at
`(N, 0, 1)`, which would map to `(0, N) = (0, 0)`.

The conceptual reason: the rows of the upper-triangular matrix
`!![a, b; 0, d]` generate a cyclic sublattice of `ℤ²` of index `N`. Its image
modulo `N` is a cyclic line in `(ZMod N)²`, but `(-b, a)` is only a candidate
generator of the orthogonal-complement kernel over `ℤ`; after reduction modulo
`N` it may collapse to a non-primitive vector. For example at `(3, 0, 2)` the
kernel modulo `6` is generated by `(1, 4)` or `(2, 3)`, not by `(0, 3)`.

The correct structural description is:

* the row lattice `L = ℤ(a, b) + ℤ(0, d)` has index `N`;
* the image of `L` in `(ZMod N)²` is cyclic of order `N`, hence a point of
  `ℙ¹(ℤ/N)`;
* a generator is obtained from a Bézout combination of the rows, or from the
  Hermite normal form of a coset representative; it is **not** given by a single
  uniform linear expression in `(a, b, d)` independent of the divisibility
  pattern.

Because a constructive formula is exactly the remaining subtle point, the current
`primCosetRepsEquivProjectiveLine` is a **noncomputable cardinality transport**:
both sides are finite, the divisor-index count gives
`#primCosetReps N = ψ(N)`, the CRT/projective-line count gives
`#ℙ¹(ℤ/N) = ψ(N)`, and `Fintype.equivOfCardEq` supplies the equivalence. The
statement is correct and the API is stable; replacing it with an explicit
row-space/Hermite generator is a follow-up, not a prerequisite for the refactor.

### 3.6 Consequence for `cosetTwoVarPoly` and function-field generation

`cosetTwoVarPoly` remains in `ModularCurve/Defs/PrimCosetReps.lean` because it
uses `cosetSubst` from `PhiGen` and `LaurentSeries`. The pure index set moved, so
downstream files can still write

`(primCosetReps N).card`,

while the algebraic layer supplies both count theorems and the equivalence

`primCosetReps N ≃ ℙ¹(ℤ/N)`.

Thus the degree of the level-`N` modular polynomial, the index of `Γ₀(N)`, and
the Dedekind-ψ evaluation all rest on the same algebraic index set. The function
field generation arguments do not need a new `dedekindPsi` induction: they can
consume `card_primCosetReps_eq_dedekindPsi`, `card_projectiveLine_zmod`, and
`Gamma0_index` from the pure layer.

## 4. Follow-ups

1. Replace the cardinality-transport equivalence
   `primCosetRepsEquivProjectiveLine` with a constructive row-space/Hermite
   generator, and prove the resulting formula is independent of the chosen
   Bézout/Hermite representative.
2. Transport the `SL₂(ℤ)` action on `SL₂(ℤ) ⧸ Γ₀(N)` across
   `gamma0QuotientEquivProjectiveLine` to an action on `ProjectiveLine (ZMod N)`,
   and record the stabilizer/orbit lemmas needed by irreducibility/field-generation
   arguments.
3. If the Hermite normal form itself is needed outside the geometric tree, move
   `ModularCurve/RelIndex/Hermite.lean` (currently pure algebra modulo its imports)
   into `Modular/Algebra/` under the same wrapper pattern. It already imports only
   `LinearAlgebra/Matrix/SpecialLinearGroupHermite` and congruence subgroups.

## 5. Verification

Built with `LEAN_NUM_THREADS=3`:

```text
lake build \
  FLTForHuman.Modular.Algebra.ProjectiveLine \
  FLTForHuman.Modular.Algebra.SL2Lift \
  FLTForHuman.Modular.Algebra.BorelQuotient \
  FLTForHuman.Modular.Algebra.ProjectiveLineCount \
  FLTForHuman.Modular.Algebra.PrimCosetReps \
  FLTForHuman.Modular.Algebra.Gamma0Index \
  FLTForHuman.ModularCurve.Defs.ProjectiveLine \
  FLTForHuman.ModularCurve.Defs.PrimCosetReps \
  FLTForHuman.ModularCurve.Gamma0Index
```

All targets are green. The old `ModularCurve` names were additionally checked
with a temporary `#check` file importing the three compatibility modules; the
new `Modular.Algebra` names were checked from the same file.

No `sorry` was introduced in the new modules or in the compatibility shims.

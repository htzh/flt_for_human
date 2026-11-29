# What the grh-lean artifact shares with the D–S cone

**Status: a scoping read, not a plan (2026-11-25).** The question it answers: the Lean proof of GRH
at [github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean) is a fifth the size of the FLT
pin and is full of automorphic-form and Galois-representation mathematics; **does any of it overlap
the D–S cone, and can a top D–S result be had more compactly from it?** The answer, taken top down:
*no statement-level overlap at the top, no dependency* import *(though transcription from the
artifact or from its newer mathlib is always open — and measured, it carries nothing here), and three
background subjects where the artifact is a price check rather than a substitute* (§1, §4, §6). Every figure below is either
the artifact's own (read at `72fead1`, both editions) or this port's (§3's read).

Read with the shelf recipe of [TOPIC-scoping-a-ds-set.md](TOPIC-scoping-a-ds-set.md) §0; the
artifact is **not** a dependency of this project and must not become one (§5).

## 0. What was read

The artifact is two Lake projects with the same five theorems:

| edition | files | raw lines | its `Lib` | what it is |
|---|---|---|---|---|
| `grh/` (readable) | 11,543 incl. its mathlib | Lib 495 files / **284,994**; `New` 122,410 (its `INDEX.md`) | the reference text | statements + docstrings + references |
| `grh-compact/` (compact) | 796 under `src` | **≈113,000** total, `Lib` 573 / 77,850, `New` 219 / 34,948 | the same five theorems, 76,000 lines of code | the *price* is this edition's, the *content* is the readable one's |

Its five top statements (`src/Statements.lean`, `src/Main.lean`) are RH and GRH for all Dirichlet
L-functions. Everything else is a *means*: `Lib` is "background results classed as known in the
literature, in the form needed here", `New` is Levent Alpöge's argument. `Lib` imports nothing from
`New`, which is what makes it readable as a library.

`Lib` by subject (raw lines, compact / readable) — this is the table the comparison runs on:

| subject | compact | readable |
|---|---|---|
| `Weil` (theta, Weil rep, dual pairs) | 9,502 | 34,175 |
| `Shimura` (PEL, Hecke towers, Eichler–Shimura, uniformisation) | 8,489 | 29,422 |
| `General` | 8,382 | 28,299 |
| `Adelic` (reduction, adelic forms, trace formula, Hecke) | 7,171 | 27,345 |
| `Cohomology` (étale/Hodge, base change, Woods Hole) | 7,124 | 20,590 |
| `ClassField` (local + global CFT, Galois cohomology, Hecke L, Chebotarev) | 6,713 | 23,657 |
| `DiscreteSeries` (cusp kernels, Bessel, characters, Flensted-Jensen) | 6,047 | 24,620 |
| `PadicHodge` + `PadicComparison` (Kisin, crystalline, comparison) | 9,384 | 28,769 |
| `GaloisRep` (pseudocharacters, base change, Taylor–Wiles, local–global) | 4,321 | 19,133 |
| `Cyclotomic` (Voronoi, Stickelberger, Kolyvagin) | 875 | 3,760 |
| `Analytic` (Dirichlet L, PNT, zero-free region, Pólya–Vinogradov) | 702 | 3,545 |
| `SiegelWeil`, `CM`, `GLn`, `LocalGL` | 9,140 | 41,679 |

## 1. The verdict, in the order the question was asked

1. **The D–S target itself: no overlap.** The artifact's automorphic→Galois representation results
   are about *cohomological* forms on *definite unitary groups over a CM field*; the D–S target is
   *classical weight one over* `ℚ`. That is not a gap in the artifact, it is the boundary of the
   Harris–Taylor method: weight one is the one weight the cohomological machine cannot reach, which
   is why Deligne–Serre is a separate argument. §2 states both sides precisely.
2. **A stronger theorem that would subsume a D–S row: none found.** §4 takes the four
   overlapping-looking blocks one at a time: in two the artifact's theorem is strictly *weaker* than
   the row (Chebotarev without its density value; a Hecke functional equation in a special case), in
   one it is about a *different object*, and in the fourth — the biggest row — it is a *method* at
   1/27 of the volume, not a statement that replaces it. That last row is also the one place where the
   artifact changes the *plan* rather than the price: the 12,126 lines exist only as the pin's route
   to a 102-line row that asks for entireness alone, so the right move is to re-prove the 102 and let
   the 12k leave the cone (§4.1).
3. **Reuse as a dependency: impossible** (§6) — different Lean and mathlib pins.
4. **The landed half: no compaction either, and this too is measured** (§5). The port sits at
   **0.74×** of the pin's distinct `S_` lines in aggregate and **1.03×** module by module — the
   transcription already *is* the compaction, so there is no slack for a rewrite to recover, and each
   apparent 3–5× gap against the artifact is a difference of theorem, not of tightness. Two subjects
   are at parity or better (archimedean forms 0.90×, CFT/arithmetic L 0.95×); one cluster is 2.2× behind
   on the part that intersects, and §5.3 shows why taking that 4k is not worth 7.4k of rewrite.
5. **What is genuinely useful** (§7): the artifact is an **independent price check** on three of
   the demand's biggest subjects, and on the single biggest row one edition proves the same
   classical theorem in 444 lines where the pin spends 12,126. That is an argument to *rewrite* one row rather than transcribe it, not an
   argument to import anything.

## 2. The two sides, at the top

**The D–S target** (`DeligneSerre.exists_galoisRep_of_weightOne_qCoeff_hecke_eigen`, node 11405,
291 silo lines): `N ≠ 0`, `ε : DirichletCharacter ℂ N`, `f : CuspForm (Gamma1 N) 1` with
`qCoeff f 1 = 1` and the Hecke recursion at every `p ∤ N`; conclusion: a homomorphism
`ρ : Gal(ℚ̄/ℚ) → GL (Fin 2) ℂ` that **factors through a finite level**, whose `matrixRepresentation`
is irreducible, and whose Frobenius traces and determinants at every `p ∤ N` are `a_p` and
`ε(p)`. This is Théorème 4.1 of Deligne–Serre in Mathlib's classical vocabulary (`CuspForm`,
`Gamma1`, `ModularFormClass.qCoeff`).

**The artifact's strongest automorphic→Galois theorem** is
`GaloisRep.sphericalCompat_std`
([`Lib/GaloisRep/Main/AllRanks.lean#L455-L467`](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/Lib/GaloisRep/Main/AllRanks.lean#L455-L467),
in the 798-line file whose head is the theory overview; in the compact edition the same proof is the
88-line file `Lib/GaloisRep/Main/SphericalAllRanks.lean`):
for a CM field `E` with Weil data, every eigenform of **any weight** `κ` on the **definite** unitary
group `Gf E n` of rank `n ≥ 1` has an attached `ℓ`-adic `Gal(Ω/E) → GL_n(ℚ̄_ℓ)`, unramified or
crystalline at each place where the form is spherical, with the Hodge–Tate jumps of `κ`, and with
the Hecke polynomial killing geometric Frobenius at split places. Rank `n` is arbitrary: odd ranks
come from coherent cohomology of PEL Shimura varieties of signature `(1, n−1)`, then `ThetaLift` +
`AllRanks` get even ranks by lifting to rank `2n+1` and cancelling characters, and `KillingPolynomials`
cuts the seed back to rank `n`. Its own docstring names the trade: "A **weak analogue** of the Galois representations attached to
conjugate self-dual cohomological cuspidal representations of `GL_n` (Shin, Chenevier–Harris,
Barnet-Lamb–Gee–Geraghty–Taylor): forms on definite `U(n)`, given Weil data, with local
compatibility only at spherical places." It is a serious, compact, Harris–Taylor/Kisin/Shin-scale
result.

It does **not** state the D–S target, and cannot be instantiated to it:

- **the field is CM** (`[IsCMField E]`, `[CMType E]`, `[WeilData E]`); the D–S representation is
  over `Gal(ℚ̄/ℚ)`;
- **the forms are algebraic/cohomological** (weights `κ : (InfinitePlace E → ℕ → ℕ) × (InfinitePlace E → ℤ)`,
  eigenvalues of Hecke operators on `Gf E n`-valued functions, cohomology of a PEL variety with
  signature `(1, n−1)`); `CuspForm (Gamma1 N) 1` over `ℚ` is the *limit of discrete series* case and
  appears in no cohomology of a Shimura variety. This is exactly the case Deligne–Serre's mod-`ℓ`
  lifting exists to handle, and the artifact has no mod-`ℓ`-forms / Serre-conjecture / weight-one
  material at all (targeted `rg` for `weight one`, `Artin representation`, `Gamma1`, `Gamma0`,
  `CuspForm` over both editions: nothing but Mathlib's level-one `E₄` and `Δ` inside
  `Lib/CM/Sigma/Basic.lean`, used for the CM sigma function);
- **the conclusion is weaker in its local statement by design**: the artifact's own head says its
  results "replace base change to `GL_n` (Labesse), Galois representations with local–global
  compatibility (Shin, Chenevier–Harris, Barnet-Lamb–Gee–Geraghty–Taylor) and the local Langlands
  correspondence. **Local polynomials kill but need not be characteristic. No Weil–Deligne
  representation is built.**" That is the same trade this column makes everywhere (weaken the
  statement to what the proof needs), and it means a *port of its statements* would not even be
  stronger than the pin's.

The same verdict holds for the artifact's second route,
`New.Variety.Model.exists_galois_rep` ([`Lib/Shimura/Eigenspace.lean`](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/Lib/Shimura/Eigenspace.lean)):
"Galois representation cut out of cohomology by a Hecke eigensystem, and the Eichler–Shimura
relation" — coherent cohomology of a PEL Shimura variety again, `[CMBase E]`, signature data
`a d₀`. For the modular curve's own setting it would be `GU(1,1)`, whose Hodge bundle gives weight
`k ≥ 2`; weight one is still absent.

## 3. The D–S demand that would have to be replaced

The authoritative read (as of this note; `needed [F terminal]` **152 nodes / 81,338 lines**,
`needed [literal]` 165 / 85,038; cone 2,103 / 982,173; avoided `R` 140 / 74,620):

```bash
cd tools/deps
python3 frontier.py --ds --include-leaves --list          # the per-namespace split below
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json > build/shelf.json
```

| namespace | nodes | silo lines | largest row |
|---|---|---|---|
| `ModularCurve.` | 64 | 38,485 | `ord_census_qExpFunctionFieldC_gammaH_of_char_two` 1,357 |
| `AutomorphicForm.` | 56 | 18,018 | `RankinSelberg.exists_testData_sPartIntegral_self_analyticOnNhd_re_pos` 1,441 |
| `M4aTorus.` | 1 | **12,126** | `completedRayL_fe` (Hecke's functional equation) |
| `NumberField.` | 6 | 3,666 | `sub_mul_log_le_tsum_ncard_isArithFrobAt` 1,295 |
| `WeierstrassCurve.` | 4 | 2,460 | `bijOn_cyclicQuotientJ_isRoot_modularPolynomial_of_transcendental_j` 1,133 |
| `DeligneSerre.` | 7 | 2,297 | `isIrreducible_matrixRepresentation_of_tsum_norm_trace_sq_le_log_of_odd` 478 |
| `AlgebraicCurve.` | 6 | 1,596 | (Weil-pairing / local-parameter leaves) |
| `GaloisRep.` | 1 | 945 | `sub_mul_log_le_tsum_rpow_neg_of_frobenius_mem_of_surjective` (Chebotarev) |
| `TateCurve.` | 5 | 890 | |
| `CuspForm.` | 2 | 855 | `IsEigenformWith.exists_ringHom_rationalHeckeAlgebraOne_mul_eq` 536 |

So **46,583 of the 81,338 lines (57 %) sit in subjects the artifact does not have at all** —
modular curves, `Γ_H`/`qExpansion` function fields, diamond/Hecke double cosets, Weierstrass
reduction and division fields, Tate slots, and the weight-one lifting assembly. The overlapping
suspects are `AutomorphicForm` (18,018), `M4aTorus` (12,126), `NumberField` (3,666) and
`GaloisRep` (945): 34,755 lines, and §4 takes them one at a time.

## 4. Top down, candidate by candidate

### 4.1 `M4aTorus.completedRayL_fe` (12,126 silo) — the row, what the cone needs from it, and three routes

**The object** (pin `Definitions/Def_NumberField_CompletedRayL.lean`, which imports
`Mathlib.Analysis.SpecialFunctions.Gamma.Deligne` — so `Gammaℝ`/`Gammaℂ` are already at our pin):

```lean
rayZetaCoeff 𝔣 C n  = Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm I = n ∧
                                 I coprime to 𝔣 ∧ rayClass I = C}
rayZeta 𝔣 C s       = LSeries (rayZetaCoeff 𝔣 C) s      -- an ordinary Dirichlet series over ℕ
rayClassLSeries 𝔣 χ s = ∑' C, χ C * rayZeta 𝔣 C s       -- finite sum over the narrow ray class group
completedRayL 𝔣 χ S s = x^(s/2) * Gammaℝ s^(r₁−|S|) * Gammaℝ (s+1)^|S| * Gammaℂ s^r₂
                          * rayClassLSeries 𝔣 χ s
```

So the row is a **classical** Dirichlet-series problem stated over `ℕ`: no adelic objects, no Euler
product in the statement, and only the norms of ideals in the coefficients.

**What the cone needs from it: one half of one row, once.** The whole 12,126 lines enter the demand
as the pin's route to a 102-line row, and the consumed row is weaker than its source:

```lean
theorem NumberField.exists_differentiable_eq_rayClassLSeries_of_ne_one
    (𝔣 : Ideal (𝓞 K)) (h𝔣 : 𝔣 ≠ ⊥) (χ : NarrowRayClassGroup K 𝔣 →* ℂ) (hχ : χ ≠ 1)
    (S : Finset {w // w.IsReal}) (hpar : M4aP2.IsParity K 𝔣 χ S) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s, 1 < s.re → g s = M4aTorus.rayClassLSeries K 𝔣 χ s
```

No functional equation, no root number `(-i)^|S| τ(χ,y₀)/√(N𝔣)`, no `IsGaussDatum`, no `IsPrimitiveMod`,
no Gauss sum in the conclusion: **entireness for `χ ≠ 1`**, that is all. `exists_completedRayL_functionalEquation_of_primitive`
and `exists_completedRayL_functionalEquation_of_modulus_top` are *not* in the remaining demand (§3). So **the 12,126 lines are not an end in
themselves**: re-prove the 102-line row by any route and the whole row leaves the cone.

**What this tree already has — the decisive fact, and it is not in the artifact.**
`NumberTheory/NumberField/CompletedDedekindZeta/` (8,605 lines, 11 modules) is landed and it is the
ray-class row's architecture *at `𝔣 = 1, χ = 1`, with the class decomposition already done*:

| module | what is in it, for this purpose |
|---|---|
| `ThetaKernel.lean` 1,309 | `idealBasisK` (a ℤ-basis of a fractional ideal), `traceDualIdeal`, `bridgeMatZ`/`bridgeEquiv` — the bridge between the theta sum of `I` and of its trace dual — `heckeKernel_closed_functionalEquation`, the Gaussian domination and rapid-decay bounds, and **`heckeWeakFEPair : WeakFEPair ℂ`** |
| `Poisson.lean` 1,111, `Unfolding.lean` 1,230, `Mellin.lean` 1,267 | Poisson summation on the ideal lattice, the unfolding, and the Mellin↔`LSeries` identity |
| `CompletedZeta.lean` 591 | `constK`, `classRepr`/`covolRepr` of `ClassGroup (𝓞 K)`, **`completedDedekindZeta_classSum` as a finite sum of per-class completed partial zeta functions**, `gammaFactor`, **`perClass_functionalEquation_step`**, `perClass_identified`, `…_classSum_functionalEquation`, and `completedDedekindZeta_continuousExtension` (differentiable on all of `ℂ`) |
| `Hadamard.lean` 837, `Bounds.lean` 684 | the `AbstractFuncEq` consumer and the growth bounds |

Two consequences. First, the per-class **partial** zeta functional equation over a general number
field is already ported — that is the mathematical object of `rayZeta 𝔣 C` with no modulus. Second,
**Mathlib's `AbstractFuncEq` is already wired and exercised in this tree** (it is what
`heckeWeakFEPair` feeds): a weak FE-pair gives meromorphic continuation *and* its poles read off from
the constant terms, and a **strong** FE-pair gives **entireness directly**. That is the engine the
route below needs, at our pin, in-house.

**Three routes, priced.**

- **R-A, transcribe the pin — 8–12k.** The column's aggregate 0.74× (§5.1) comes from collapsing many
  pin files onto shared engines; this row is a **single self-contained file with 0 cited nodes**, so it
  gets no such discount. Transcription at parity is 12k; there is nothing to reuse.
- **R-B, weak inversion + `AbstractFuncEq` (the artifact's design) — 1.5–3k.** Build the ray-class theta
  for the modulus `𝔣`, prove its inversion **in absolute value only** (no root number), let
  `AbstractFuncEq` deliver the continuation with the poles read off the constant terms, and get
  entireness from `Σ_C χ(C) = 0` (for `χ ≠ 1`), which kills them. New mathematics: the congruence
  sublattice, the character twist, a Gauss sum appearing in the dual theta **without ever being
  evaluated**, and the constant-term vanishing. All of it is a delta on the landed per-class base.
- **R-C, the full functional equation with the exact root factor — 3–5k on the landed base.** This is
  what the pin does (its lemma families `gaussFT`, `gaussCore`, `rayInvDual`, `rayInvPolarCoeff` are the
  Gauss transform; `unitTorus`, `torusNorm`, `torusDensity`, `uWeight`, `unitCube` are the unit-torus/
  cone bookkeeping; `chiIdeal`, `chiFin`, `IsCoprimeGenerator` are the finite character and the
  congruence). Worth it only if a *consumer* of the root number appears.

**The one design decision to take from the artifact.** `Lib/Analytic/DirichletTheta.lean` proves the
inversion "in absolute value only, so no root number appears", and
`Lib/SiegelWeil/Tower/FunctionalEquation.lean` does the same over a general number field — "only real
arguments `x > -min μ` and absolute values are treated". That is exactly the choice that separates
R-B from R-C, and it is open to us **only because the consumed row asks for entireness**. The artifact
thereby prices the whole subject: 527 lines for the over-`ℚ` theta/Mellin/Poisson dictionary, 444 for a
general-`K` inversion, and `IdelicThetaSum` + `ContinuationAtOne` (1,404) for the general-`K` idelic
pipeline "θ ↔ finite-idèle integral = Euler product × volume, then analyticity at 1". Note also that
the artifact **does not use `AbstractFuncEq` at all** (`rg` = 0 hits in its `src`), so its 444 lines are
hand-rolled where we would lean on the wired engine.

**What the artifact does not give, and must not be expected to.** No narrow ray class group, no
finite-order character, no Gauss datum, no primitivity, no root number, and no entireness — its
continuation is at `s = 1` on the real line only, because that is all GRH's proof needs. Nothing in it
is a statement we can use; it is a design and a price.

### 4.1b The eight public statements, and one obligation behind them

The row serves **two consumers** and the clean delivery is to state the obligations once, in the pin's
vocabulary, and attach each consumer to the part it needs. Eight statements; all eight were
type-checked as `sorry`-bodied scaffolding in a scratch file at our pin (exit 0, 8 `sorry` declarations,
both consumers verbatim):

| # | statement | who needs it | status of the mathematics |
|---|---|---|---|
| A | `∃ P : WeakFEPair ℂ, P.k = [K:ℚ]/2 ∧ P.Λ = completedRayL (𝔣,χ,S)` on `re s > 1` | the whole row | **the one real obligation** (§4.1a's twisted theta, or route T below) |
| B | A with `IsStrongFEPair` (`f₀ = g₀ = 0`), for `χ ≠ 1` | C1 | A + constant-term vanishing |
| C | `gaussSumAt K 𝔣 χ h𝔣 S y₀ ≠ 0` | C2 | `|τ|² = N𝔣`, ~100–300 lines |
| C1 | `exists_differentiable_eq_rayClassLSeries_of_ne_one` (D–S cone, 102 pin lines) | **us** | B + divide by the Γ-factor |
| C2 | `exists_completedRayL_functionalEquation_of_primitive` (Artin-L column, 283 pin lines) | **them** | A + C + the `s(s−1)` bookkeeping; `W = P.ε` |
| S1 | `exists_completedRayL_functionalEquation_of_modulus_top` | C2's pin proof | the `𝔣 = ⊤` case of A |
| S2 | `exists_isGaussDatum` | C2 | CRT/approximation over `O_K`, ~100 lines |
| S3 | `exists_continuousOn_exp_eq_rayClassLSeries` (684 pin lines) | us | **a different subject**: Euler product + growth, not an FE |

**So one obligation (A) delivers both consumers**, C1 by a hundred lines and C2 by a few hundred — the
pin's own split, and the reason the 12,126 lines look monolithic is that the pin writes A, C, C1, C2 and
S3 as one file.

**The route for A (superseded: the experiment's verdict is Route 2, and Route T cannot locate
poles — see `ROUTE.md` §4 in the scratch tree):**

- **Route 2 (per-class theta delta) — the order.** The landed `heckeWeakFEPair`/`heckeKernel` is the
  required object in shape, for an arbitrary ideal, with the covolume normalisation; the delta is local
  (additive characters of `O_K/𝔣`, the `ψ`-twisted inversion, the Gauss sum) and preserves the common
  pole. See the bullet below on the adelic route for why it is *not* preferred.
- **Route T (adelic/Tate) — considered and rejected.** The port already landed the Tate zeta integral with its
  continuation and functional equation for an arbitrary continuous unitary idèle-class character
  (`NumberField/TateGlobal/ZetaIntegralContinuation`, 1,910 port lines from a 7,689-line pin row). A
  finite-order narrow ray class character *is* such a character, so A reduces to identifying
  `zetaIntegral ν f χ s` with the archimedean factor times `rayClassLSeries` for a suitable test
  function — the Euler-factor computation, which is exactly what the artifact's
  `IsHeckeOfType.integral_mul_finIdeleAbs_rpow_eq_eulerProd_mul` (the general-`K` form of "the finite-idèle
  integral is the partial L-function times a volume", `HeckeL/IdelicThetaSum` 447 +
  `ContinuationAtOne` 957) does. Landed inputs: `TateGlobal/PartialEulerProduct` (3,111),
  `TateGlobal/IdeleNormValues`, `EisensteinGeneral`'s local twisted integrals.
- **Route 2 (per-class theta delta)** — the fallback, and self-contained: the `ψ`-twisted
  `heckeKernel_one_div_eq` plus the finite Fourier expansion of the coset `1 + 𝔣` over `O_K/𝔣`.
- **Route 1 (transcribe)** — 8–12k, rejected.

**The obligation is stated **bare**, and that is what makes C1 free.** The landed
`partialDedekindZeta = constK⁻¹·covol^s·Λ(nK s/2)` is the L-series *without* Γ — `gammaFactor` is
adjoined only at the class-sum level — so the ray-class obligation is a **class-independent pole** per
class, and C1 follows from it *and nothing else*: `Σ_C χ(C)(g_C + pole) = Σ_C χ(C) g_C` because
`Σ_C χ(C) = 0`. That reduction is machine-checked at our pin (40 lines, axioms
`[propext, Classical.choice, Quot.sound]`, no `sorry`), and the congruence layer *preserves* the common
pole: the coset indicator `1_{α≡1 mod 𝔣}` is a sum `Σ_ψ` over additive characters, and only the trivial
`ψ` contributes a constant term, so `f₀ = g₀ = 1` survives the modulus.

**So: one order, two corollaries, one satellite, one independent row.** Order O is the ray-class
per-class theta (coset Fourier expansion + the `ψ`-twisted `heckeKernel_one_div_eq` + the Gauss sum),
1.5–2.5k; C1 is O alone; C2 is O + `gaussSumAt_ne_zero` + `Gammaℝ` reflection + root number, 300–500;
`exists_isGaussDatum` is a ~100-line satellite; S3 is a different subject and runs in parallel. Route T
is *not* the recommendation: what is landed there gives the Euler product's continuation, which locates
no poles, so it cannot deliver either consumer, and it would additionally need the ideal–idèle
reciprocity lift.

**Landed 2026-11-28.** The definition layer (1,105 pin lines) and the consumer statements are in the
tree: `NumberField/RayClass/{NarrowRayClassGroup,CharacterData}.lean` and
`NumberField/CompletedRayL/{Defs,FunctionalEquation}.lean`, **78** statement-checked declarations + 2
`own:`, 0 mismatch / 0 missing, silent builds but for one `sorry` in the delivery module (2026-11-29:
the out-of-cone C2 row and its Gauss-datum premise were moved, `sorry` and all and without a wire, to
`spec/RayClassArtinLConsumer.lean`). The first consumer's proof is the reduction of §4.1a applied to
`NumberField.HasCommonPole` — the single `sorry` *is* that obligation, and the reduction itself is
proved with axioms
`[propext, Classical.choice, Quot.sound]`. `needed [F terminal]` moved **152 / 81,338 → 150 / 69,110**
(−12,228 lines) and the `M4aTorus.` row left the shelf. The pin's block tokens were renamed out of the
names — `Deep.NTSupply` → `RayClass`, `M4aP2` → `RayClassCharacter`, `M4aTorus` → `RayClassLSeries` —
and the checker's normaliser now erases those pin qualifiers, as it already did for `ModularCurve.`
and `AlgebraicCurve.`; the statement corpus must be rebuilt after that change. Record:
[../../logs/ray-class-obligations.md](../../logs/ray-class-obligations.md); residual obligation:
[../../CARRY-FORWARD.md](../../CARRY-FORWARD.md).

**The experiment (§4.1a) settles pre-checks (1) and (3) and sharpens (2).**

### 4.1a The experiment: every joint of R-B compiles at our pin

A scratch probe (untracked, `lean/tmp/`; single-file `lake env lean`, no tree build) tests R-B joint by
joint. Reproduction: concatenate the pin's `Definitions/Def_NarrowRayClassGroup.lean` (986 lines) and
`Definitions/Def_NumberField_CompletedRayL.lean` (34) with their imports hoisted — **they compile
verbatim at `v4.34.0`/`5ed296525`, 8.1 s, warnings only** — then add the lemmas below; whole file
7.13 s, `#print axioms` = `[propext, Classical.choice, Quot.sound]` on each.

1. **The definition layer is free**: `NarrowRayClassGroup`, `coprimeToModulus`, `rayZetaCoeff`,
   `rayZeta = LSeries …`, `rayClassLSeries`, `completedRayL`, and the finiteness
   `Deep.NTSupply.finite (h𝔣 : 𝔣 ≠ ⊥) : Finite (NarrowRayClassGroup K 𝔣)`. (The pin's own idiom is
   needed for the instance: `@Fintype.ofFinite _ (finite K h𝔣)`, since `Finite → Fintype` is not an
   instance here and `Fintype.ofFinite` is `noncomputable`.)
2. **The orthogonality is 12 lines**: `∑ g, χ g = 0` for `χ ≠ 1` on a finite group.
3. **The class sum is a finite sum**: `(∑' C, f C) = ∑ C, f C`, from the definition layer's `finite`.
4. **The pole cancellation is pole-shape-independent**: for *any* function `pole : ℂ → ℂ`,
   `Differentiable ℂ (fun s => ∑ i, χ i * (g i s + pole s))` as soon as the `g i` are differentiable
   and `∑ i, χ i = 0`. Nothing is assumed about `pole` — not continuity, not the pole location.
5. **The bypass as an implication**: per-class decomposition `g_C + pole` off `{0,1}` plus `χ ≠ 1`
   gives an entire function agreeing with `rayClassLSeries` there.

And `#check`s on the landed tree (exit 0, 4.69 s) confirm the other side has exactly this shape:

- `perClass_functionalEquation_step` is stated for an **arbitrary fractional ideal `I`**, and its only
  arithmetic input is `covol (idealLattice K I)`: the per-class completed zeta is
  `(heckeWeakFEPair K I).Λ (nK·s/2)`. A congruence sublattice `𝔣·I` is therefore *data* (covolume
  scales by `N𝔣`), not a re-proof — pre-check (1) **yes**.
- `completedDedekindZeta_classSum_eq_sum` gives the class decomposition with `partialDedekindZeta K C`
  and `gammaFactor`, plus the FE off `{0,1}` — that is `hdecomp`'s input, already landed.
- `heckeWeakFEPair : … → WeakFEPair ℂ`, i.e. the per-class object *is* Mathlib's `WeakFEPair` at our
  pin; `WeakFEPair.differentiableAt_Λ` says the poles are exactly the constant terms (`Λ = Λ₀ - f₀/s -
  ε g₀/(k-s)`), and **`IsStrongFEPair.differentiable_Λ` turns `f₀ = g₀ = 0` into entireness in one
  step**. So pre-check (2) becomes a *single named obligation*: compute the twisted theta's constant
  term and show it is `∑_C χ(C)·(class constant)`, which the orthogonality above kills.

So every joint exists; the 1.5–3k of R-B buys one object: **the twisted ray-class theta and its
inversion** (a `WeakFEPair ℂ` whose `Λ` is `rayClassLSeries` times the Γ-factor, with `f₀ = g₀ = 0` for
`χ ≠ 1`). Explicitly *not* settled by the experiment: that `rayZetaCoeff`'s counts of ideals of norm
`n` are the theta's Mellin coefficients without new bookkeeping; that the parity set `S` splits the
Γ-factor the way `completedRayL` writes it; and that the narrow class sum equals the landed ordinary
class sum (the finiteness is free, the identity is not).

**The residue computation is exact, and it splits the row in two.** Reading the landed definitions
(`heckeWeakFEPair` has `f₀ = g₀ = 1`, `ε = covolume⁻¹`, `k = nK/2`; `completedDedekindZeta_classSum`
carries `covol^s`) shows the class *dependence* cancels: `covol^s·ε = covol^{s-1}` equals `1` at
`s = 1`, and `covol^s` equals `1` at `s = 0`, so every class contributes the *same* pole function and
the class-dependent remainder is a pair of divided differences `(covol^z − 1)/z` — entire. Two more
lemmas were proved to close that (`differentiable_dslope_zero` from Mathlib's removable-singularity
API, and `a^s/s = dslope (a^·) 0 s + 1/s`). Consequences, both verified in the probe:

- **for `𝔣` with no modulus** (ideal class characters), the bypass is *complete*: the landed per-class
  FE, the class sum, Mathlib's `Λ`-poles and the orthogonality give entireness with **no new theta at
  all**. The reason is the `covol^s` normalisation paired with `ε = covol⁻¹`, and it is the design that
  makes `differentiable_twisted_sum` (arbitrary pole) the whole engine;
- **for the pinned arbitrary `𝔣`** the obstruction is one object, not five thousand lines: the
  ray-class theta sums over the coset `1 + 𝔣`, which no `heckeWeakFEPair K J` can be; expanding the
  coset indicator over the additive characters of `O_K/𝔣` turns it into a finite sum of **additively
  twisted** thetas, whose whole theory is the `ψ`-twisted analogue of the landed
  `heckeKernel_one_div_eq` (theta of `I` at `1/x` = `covol⁻¹·x^{n/2}`·theta of the trace dual at `x`)
  with a Gauss sum on `O_K/𝔣`, and for `ψ ≠ 1` the constant terms vanish so
  `IsStrongFEPair.differentiable_Λ` applies directly.

So **R-B is right in shape but must be ordered as the twisted-theta identity, not as assembly**: the
12,126 lines cannot be dropped by assembling what is landed. What is settled is that the expensive-
looking half (continuation, pole cancellation, class decomposition, Γ-factor) is *already in the tree*
and the analytic glue is a handful of lemmas; what remains is the congruence transform and its Gauss
sum, at 500–2,500 lines by the artifact's two precedents (444, 527) — the low end plausible, the high
end the pin's own hard core. Order R-B with that scope and a R-C fallback; R-A (≥ 8k, not 0.74 × 12k)
stays the last resort.

**Correction, 2026-11-29: R-B as scoped does not deliver the obligation.** The coset `1 + 𝔣` constrains
no sign, and two coset elements generate the same ideal iff they differ by a unit `≡ 1 (mod 𝔣)` with no
positivity, so the image of the coset theta is the **wide** fiber of the ray class, of order
`{±1}^{r₁}/sign U_𝔣` (`RayClass/NarrowRayClassGroup.lean:131` requires the generator to be
totally positive), while `rayZeta 𝔣 C` is a narrow per-class zeta. Expanding the coset
indicator over `O_K/𝔣` therefore lands on the wide class sum, not on `HasCommonPole` — the
`ψ`-twisted `heckeKernel_one_div_eq` is not wrong, it is the wrong sum. The live route is the χ-side
theta (`IsParity` puts the sign on `χ`, leaving only the polynomial `∏_{v∈S} x_v` on the Gaussian), with
the row split at `S = ∅` (wide, reachable from the landed per-class theory) and `S ≠ ∅` (the pin's
`OddCoset`/`GaussBuild`/`RayBridge`). Prices and gates are in
[../../CARRY-FORWARD.md](../../CARRY-FORWARD.md). Separately, `HasCommonPole` was restated over
`1 < s.re` on 2026-11-29: the punctured-plane form is false, because `rayZeta` is an `LSeries` (`tsum`),
hence `0` off summability, which forces all per-class series to coincide (see
[../../logs/ray-class-obligations.md](../../logs/ray-class-obligations.md)).

### 4.2 Chebotarev (`GaloisRep.sub_mul_log_le_tsum_rpow_neg_…` 945 + `NumberField.sub_mul_log_le_tsum_ncard_isArithFrobAt` 1,295 + two cyclotomic specialisations 923/429) — the artifact's form is strictly weaker

Our rows state Chebotarev **with its density value**, in Dirichlet form:
`(|C|/|Q| − δ) · log (1/(s−1)) ≤ ∑_{p ∈ T} p^{-s}` for `s → 1+`, over a conjugation-stable `C`,
with the inertia/Frobenius predicates of the pin.

The artifact's is
[`Lib/ClassField/Global/Chebotarev.lean`](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/Lib/ClassField/Global/Chebotarev.lean),
109 lines: **"existence form (no density is given)"** — some prime of prime norm whose Frobenius
lies in a given nonempty open set, reduced to the cyclic case by the second inequality. It is
deliberately density-free, and the whole `GaloisRep` library is built on the measure-free filter
`mostFrobenii` ("a set containing all data at almost all places whose Frobenius lies in a smaller
nonempty open set") instead. The artifact therefore never needs the inequality our Gate 2 spends
~3,600 lines on.

This is a real design difference, and the honest reading is: **it does not transfer.** Gate 2's
hypothesis is an *upper density* bound on the set of Frobenius characteristic polynomials; a
density-free "most Frobenii" formulation cannot discharge it, and the pinned rows state the
quantitative form. Whether the D–S argument could be reformulated to need only density in the
topological sense is a mathematical question no one here has priced, and it is the reviewer's, not
this note's. What the artifact establishes is narrower and still useful: someone else, with the
same theorem in hand, got by without any density value at all — so the quantitative form is a
property of the pin's route, not of the mathematics.

### 4.3 The `AutomorphicForm` block (56 rows / 18,018) — analogous subject, no shared object, and no Whittaker at all

The block is `CuspidalConstituent.*` (isotypic cusp submodules, archimedean cuts, Casimir
eigenvalues, smoothness), `CuspidalSpectrum.*` (irreducible cusp subrepresentations, compact
operators) and the `Whittaker`/`RankinSelberg` rows, all over the pin's `AdelicGL2` over a number
field `K`, with `productionPinsOf`/`archCutSubmodule`/`centreCutSiegelSet` vocabulary.

The artifact has the *analogous* subject for adelic unitary groups over a CM field:
[`Lib/Adelic/AutomorphicForms`](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/Lib/Adelic/AutomorphicForms)
(5,086 readable lines, 9 files) proves exactly the shape we are porting — "forms of a cusp kernel
are cuspidal, decay faster than every power of the height, and those of a fixed level span a
finite-dimensional space", plus adelic reduction theory, Mahler–Godement, finite covolume
(`Lib/Adelic/Reduction`) — and `Lib/DiscreteSeries` (24,620 readable) has the archimedean side
(discrete series characters, Flensted–Jensen, cusp kernel, Casimir rigidity). But:

- different group, different level data, different definition of "form";
- **the Whittaker side does not exist there**: `rg -i whittaker` over `grh/src` gives one hit,
  in a theta-kernel comment. Our block's biggest rows are precisely
  `exists_norm_whittakerCoefficient_rightConv_diagOne_mul_le_…` (1,396) and its per-place
  variants — rapid decay of the archimedean Whittaker function of a smoothed cusp form in per-place
  currency. Nothing to borrow;
- `AutomorphicForm.RankinSelberg.*` (1,441 + 570 + 374 + 215 ≈ 2,600) has no counterpart either:
  the artifact's second moments (`New/Spanning/Unfolding/Moments`, `New/Spanning/SecondMoment`) are
  Rankin–Selberg-type moments **of theta lifts on `U(n)`**, a different object from the Rankin
  convolution of a weight-one newform with itself.

So: 18,018 lines with a 5,086-line *neighbour*, not a substitute. The neighbour is worth exactly
one thing — it is evidence that the "cusp kernel ⇒ cuspidal ⇒ rapid decay ⇒ finite level space"
chain, which is the bulk of the non-Whittaker rows, does not need to be expensive.

### 4.4 Disjoint, and it is 57 % of the remainder

Nothing in either edition touches: `ModularCurve`'s `Γ_H`/`qExpansion`/diamond/double-coset
function-field layer (38,485), `WeierstrassCurve` reduction and division fields (2,460), `TateCurve`
(890), `CuspForm`'s Hecke eigenform API (855), the `DeligneSerre` residual/lifting/assembly rows
(2,297), or the `AlgebraicCurve` leaves (1,596). The artifact's Shimura-variety work is PEL models,
Hecke towers and congruence relations at signature `(1, n−1)` — not `X_1(N)`, not `q`-expansions of
classical forms, not `Φ_N`, not Tate slots.

## 5. The already-ported half, priced the same way

The question reverses here: not what the artifact saves on the 81k still owed, but what it could save
on the ~470k already paid for. Two measurements come first, because they decide the answer.

### 5.1 What is landed, and how loose it is

**What is landed.** 721 of the port's 1,423 modules carry at least one `spec-pin:` source inside the
D–S cone, and they are **469,569 lines**. They cover **1,413 distinct cone nodes** whose pin `S_`
files total **637,350 lines**.

**How loose it is — the number that decides.** Against those distinct pin lines the port is
**0.74×**, but *per module the figure is not 0.74, it is 1.03* (median 1.03; quartiles 0.68 / 1.15;
58 modules over 1.5×, 30 over 2×). The aggregate gap comes only from the handful of modules that
collapse several pin files onto one engine — `TateGlobal/ZetaIntegralContinuation` (1,910 lines
against a 7,689-line pin row, 0.25×) and `PolyDecay` (3,816 against 3,747 pin lines but 240 pin
declarations) are the two extremes. Three consequences:

* transcription is where this column's compaction already happened, and it is worth **26 %, not 70 %**;
* per module there is **no slack at all**: the median module is exactly the size of the pin file it
  replaces, so no rewrite pays by writing the same proof tighter;
* a GRH-style saving therefore has to be *different mathematics* (fewer lemmas, weaker intermediate
  statements, a shorter route) and has to beat the 0.74× baseline, not a 3× one.

### 5.2 The overlapping subjects, measured

Port = whole directories, `wc -l`; artifact = the readable edition, §0's tables. The DS-wired
subset of `AutomorphicForm/` is 152,388 of its 177,777 lines.

| landed cluster | port | artifact counterpart | ratio | reading |
|---|---|---|---|---|
| `AutomorphicForm/` (whole) | 177,777 | `Adelic` 27,345 + `DiscreteSeries` 24,620 + `GLn` 8,353 + `LocalGL` 9,565 = 69,883 | 2.5 | not a compaction target; the three rows below say why |
| — its archimedean part (Iwasawa 5,721, Casimir, type cuts, `su2` strings) | 29,544 | `DiscreteSeries` 24,620 + `GLn` 8,353 = 32,973 | **0.90** | the port is already *smaller* than the artifact |
| — decay, cusp, Siegel cover | 68,311 | `Adelic/AutomorphicForms` 5,086 + `Reduction` 2,861 + `DiscreteSeries/Bruhat` 4,389 + `Bessel` 2,626 = 14,962 | 4.6 | different theorems, not slack: the pin's rows are **quantitative** windowed L² and `addChar`-decay estimates (`PolyDecay`: any order of decay in a norm, 240 declarations), the artifact's is *"forms decay faster than every power of the height"* — a qualitative statement about a cusp kernel on `U(V)` |
| — L-function, Whittaker, Rankin–Selberg | 31,849 (47,009 with `LanglandsTunnell`'s Rankin–Selberg modules) | `SiegelWeil/Tower` 4,679 + `ClassField/HeckeL` 2,025 + `Analytic` 3,545 = 10,249 | 3.1 | the only real gap; §5.3 |
| `NumberTheory/` (DS-wired) — `TateGlobal` 19,339, `CompletedDedekindZeta` 8,605, `LSeries` 1,401 | 29,268 | `ClassField` 23,657 + `Analytic` 3,545 + `Cyclotomic` 3,760 = 30,962 | **0.95** | parity; the port carries narrow ray class groups, completed `Γ`-factors, the D2 zeta integral |
| `GaloisRep/` + `RepTheory/` | 7,214 | `GaloisRep` 19,133 | **0.38** | we prove far less here (no Harris–Taylor, Kisin, Shimura) — the artifact's advantage, and §2's reason it is unusable |
| `WeierstrassCurve` 27,466, `ModularCurve` 72,953, `ModularForms` 36,191, `AlgebraicCurve` 72,782, `LanglandsTunnell` 18,752 | 228,144 | — | — | 49 % of the landed half, no counterpart at all (§4.4) |

### 5.3 The one gap, and why taking it does not pay

The gap is real and it is the analytic L-function layer. But its *intersection* with the artifact is
much smaller than the cluster: the only port modules whose statements the artifact's route covers are
`TateGlobal/ZetaIntegralContinuation` (1,910), `TateGlobal/PartialEulerProduct` (3,111) and
`EisensteinGeneral/PiecePartialEulerProduct` (2,384) — **7,405 lines** against the artifact's
`Tower` + `HeckeL` + `Analytic` core, **~3,400**. That is 2.2:1, not 3.1:1. Everything else in the
cluster is Rankin–Selberg for adelic `GL₂`, `LsXi` L² bounds on centre-cut Siegel windows, and
Whittaker diag-one continuation — none of which the artifact has (§4.3).

Against that 2.2:1 on 7.4k lines the costs are:

* **a rewrite pays twice.** The 7.4k is statement-checked, wired, and consumed; re-proving it leaves
  every statement and every wire identical, so the checker gate does not move and nothing new is
  shown. The credit is ~4k lines of source and no reduction in proof obligation;
* **no build-time credit can be claimed.** The column's gate is *silence* at the 200 k edit loop, and
  the playbook forbids measuring build times, so a shorter proof cannot be priced in elaboration;
* **the cascade is real.** Importers per module in this cluster run 0–8, but
  `AutomorphicForm/Adelic/WhittakerCoefficient.lean` has **43** — the layer is not leaf-shaped;
* **the successors would not inherit it.** The rows still owed (`RankinSelberg.exists_testData_…`,
  1,441 / 570 / 374 / 215) *are* the pin's Rankin–Selberg statements; a re-based Tate layer would have
  to re-express them anyway.

### 5.4 The verdict for the landed half, and what to do instead

**No compaction is available on what is already ported, and the reason is measured, not aesthetic:**
the port is at 1.03× of the pin module by module, so there is no transcription slack left, and where
the artifact is smaller by 2–5× it is because it proves a weaker or a different theorem. The one
place where it is genuinely smaller for the *same* mathematics — `TateGlobal`'s analytic core — is
worth at most ~4k lines against 7.4k of rewrite on a layer with a 43-importer hub. The decay/cusp
block's 4.6× is the largest ratio in the whole comparison and it is *not* a gap at all: the artifact
proves a qualitative "decays faster than every power", the port proves the pin's quantitative
windowed L² and `addChar`-integral estimates. A ratio that large is the signature of two different
theorems, and it is the trap this kind of comparison invites.

What to carry forward instead:

- **Do not re-base a landed layer on the artifact's architecture.** The one rewrite this column should
  consider is the *unported* 12,126-line row (§4.1), where nothing is sunk.
- **Use the artifact as the model for the successors, not the predecessors.** When the four
  `RankinSelberg` rows are cut, write them on the landed Tate base in the `Tower`/`HeckeL` style
  (global zeta integral, Euler product, continuation at the half-plane boundary) rather than
  transcribing the pin's route. They are the rows a GRH-style development *can* compact.
- **Carry 0.74× (per module 1.03×) as this column's compaction rate**, in the shape
  [TOPIC-scoping-a-ds-set.md](TOPIC-scoping-a-ds-set.md) §1 already asks for ("silo is not content"):
  the *silo* of a set is not what it will cost, and the measured factor for this cone is three
  quarters, not the 18–35 % that a set's own dedup pass reports.

## 6. Why nothing can be imported, whatever the mathematics says

Two hard blockers, both independent of §4:

1. **Toolchain: no *import* — but transcription is always open, and it is the normal route.** This
   port is `leanprover/lean4:v4.34.0` with mathlib `5ed296525`; the artifact is `v4.35.0` with mathlib
   `56a005855`. Adding it as a Lake dependency would mean bumping this project's Lean and mathlib,
   which would invalidate the statement-checked corpus built against `v4.34.0` (and the pin is
   `v4.33.1`). Reuse is therefore *transcription*, which is exactly what this project does with the
   pin — and the artifact's own mathlib is a public source like any other, so "it is only in 4.35" is
   never a reason to walk away from a declaration.
   Measured, however, **the 4.34 → 4.35 mathlib delta is empty in our subjects**: 8,529 → 8,624 files
   (124 added, 29 removed) and *none* of them in `NumberTheory/LSeries`,
   `NumberTheory/NumberField`, `NumberTheory/DirichletCharacter` or `Analysis/SpecialFunctions/Gamma`.
   `LSeries/HurwitzZeta.lean`, `HurwitzZetaEven`, `HurwitzZetaOdd`, `HurwitzZetaValues` and
   `AbstractFuncEq.lean` are 194 / 786 / 572 / 255 / 493 lines in **both** versions, and the
   `NumberTheory/NumberField` directory is file-for-file identical. The single new L-series file is
   `HardyZ.lean`. So there is nothing to transcribe from 4.35 for this cone: the enabling
   declarations — `AbstractFuncEq`, `MellinEqDirichlet`, `HurwitzZeta{,Even,Odd}`,
   `Gamma.Deligne` — are already at `5ed296525`, and the artifact's `Lib/Analytic` sits on exactly
   those. The transcription lever is real; for the D–S cone it currently has nothing to carry.
2. **Vocabulary and the wire.** The artifact's statements are in its own `New.*` definitions
   (`Space.IsForm`, `Gf E n`, `mostFrobenii`, `GaloisRep.Attached`, `ClosurePlace`); ours are pinned
   to the pin's and checked declaration-by-declaration by `spec/check_port.py` against `spec-pin:`
   wires. A statement from there can never *be* a port row; at best it proves one, which is the
   rewrite of §4.1 and is a new proof, not a reuse.

## 7. What to do with this read

- **Do not scope the artifact as a library.** Record the pin mismatch (§6.1) so the next reader
  does not re-open the question. It is a reference text, not a dependency.
- **Do not cut `M4aTorus.completedRayL_fe` at all: cut its consumer instead.** The row is 15 % of the
  remaining cone, it is one self-contained file with **0 cited nodes**, and it enters the demand only
  as the pin's route to the 102-line `exists_differentiable_eq_rayClassLSeries_of_ne_one`, which asks
  for **entireness alone** (§4.1). Re-proving *that* row leaves the 12,126 lines out of the cone
  entirely. The order should carry: the 102-line statement verbatim, the landed
  `CompletedDedekindZeta` per-class base (its `perClass_functionalEquation_step`, `classRepr`,
  `heckeWeakFEPair`) as the starting point, Mathlib's `AbstractFuncEq` as the continuation engine, the
  three pre-checks of §4.1, and `Lib/Analytic/DirichletTheta.lean` +
  `Lib/SiegelWeil/Tower/FunctionalEquation.lean` as the *design* reference (inversion in absolute
  value, no root number). Price 1.5–3k (R-B), fallback 3–5k (R-C); do **not** price the pin
  transcription at 0.74 × 12k — that factor comes from cross-file dedup this row cannot use, and a
  single-file transcription is ≥ 8k.
- **Do not cut a Chebotarev substitution** (§4.2): the artifact's theorem is the existence form.
  If Gate 2 is ever revisited for its own sake, the question to put to the reviewer is whether the
  *target* statement (finite image, `GaloisFactorsThroughFiniteLevel`) can be reached from a
  density-free hypothesis; that is a redesign of the gate, not a port of a row.
- **Do not re-base a landed layer on the artifact's architecture** (§5.4). The landed half is at
  1.03× of the pin module by module, so a rewrite there pays twice for at most 4k lines; the
  rewrite budget belongs to work not yet done.
- **Write the coming Rankin–Selberg rows on the artifact's model, not the pin's.** The four
  `AutomorphicForm.RankinSelberg.*` rows still owed (1,441 / 570 / 374 / 215) are the ones a
  GRH-style development can compact, because there the mathematics, not the transcription, is where
  the lines are (`Tower`/`HeckeL`: global zeta integral, Euler product, continuation at the
  half-plane boundary).
- **Keep the per-subject tables of §0 and §5.2** as the second opinion in the next §0 read of
  [TOPIC-scoping-a-ds-set.md](TOPIC-scoping-a-ds-set.md), and keep them apart: the *remaining* block
  prices are what a fresh cut pays (`AutomorphicForm` 18,018 vs the artifact's 5,086 neighbour,
  `Chebotarev` 3,592 vs 109, `M4aTorus` 12,126 vs 444), the *landed* ratios of §5.2 are what is
  already sunk (0.74× aggregate, 1.03× per module). A silo figure is the pin's development, and both
  tables are needed before believing either.

## 8. What would change this answer

- The artifact growing **classical** weight-one material (Γ₁(N), `q`-expansions, nebentypus, Serre's
  conjecture) — then §2's boundary moves and the 57 % of §4.4 stops being disjoint.
- The artifact being re-based on our mathlib pin (§6.1) — then a `Lib` dependency becomes thinkable
  and §4.3's "neighbour, not substitute" becomes a real cost saving.
- A density-free formulation of Gate 2 (§4.2) — then the artifact's `mostFrobenii` design becomes
  the *template* for a much smaller gate.
- The 102-line consumer being re-proved by route R-B (§4.1) — then `completedRayL_fe` leaves the
  demand and the shelf's 81k drops by 12k for 1.5–3k of work, the largest single movement available
  anywhere in this cone.

## 9. Residuals of this read

- I read **statements and docstrings**, not proofs, in both editions; I did not build the artifact
  (no `lake build` of an outside project, and none of this port's tree either).
- The pin's node statements come from `tools/deps/explore.py` (its Lean statements and the
  docs-site English), the artifact's from its own file heads; where the two vocabularies disagree I
  said so rather than guess at an equivalence.
- The landed-half figures of §5 come from the `spec-pin:` headers: a module counts as D–S-wired if
  any of its pinned sources is a node of the cone, so a module serving several columns counts once,
  and the per-module ratio uses only the *matched* nodes (a module wired mostly to `Definitions/`
  files therefore shows a misleadingly high ratio; `AlgebraicCurve/LocalResidue/Instance.lean`, 1,703
  port lines against 12 pin lines, is an instance block, not an over-development).
- The artifact's own figures are its READMEs' (`76,000` / `300,000` lines of code); the tables above
  are `wc -l` over `src/**/*.lean` at `72fead1`, which counts comments and blanks, so they are
  consistently larger than its "lines of code". Every comparison in §0 and §6 is between the
  artifact's `wc` figures and the pin's `silo` figures — different instruments, which is why §6
  says *re-price*, not *is cheaper*.
- One thing I did **not** check and that a reviewer might: whether the artifact's
  `Lib/Adelic/TraceFormula` (simple trace formula, Selberg principle, trace comparison) is closer
  than §4.3 allows to anything in the cone's already-landed `NumberField/TateGlobal` and
  `AutomorphicForm` layer. It did not appear in the remaining demand, so it cannot shorten this
  cone — but it may matter to a neighbouring column.

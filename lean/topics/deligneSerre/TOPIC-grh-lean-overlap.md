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

**Three routes, priced** (2026-11-25; R-B's price is superseded by the executed route of §4.1c — the
plan that was adopted, and its measured residue):

- **R-A, transcribe the pin.** The column's aggregate discount (§5.1) comes from collapsing many
  pin files onto shared engines; this row is a **single self-contained file with 0 cited nodes**, so it
  gets no such discount. Transcription at parity is 12k; there is nothing to reuse.
- **R-B, weak inversion + `AbstractFuncEq` (the artifact's design).** Build the ray-class theta
  for the modulus `𝔣`, prove its inversion **in absolute value only** (no root number), let
  `AbstractFuncEq` deliver the continuation with the poles read off the constant terms, and get
  entireness from `Σ_C χ(C) = 0` (for `χ ≠ 1`), which kills them. New mathematics: the congruence
  sublattice, the character twist, a Gauss sum appearing in the dual theta **without ever being
  evaluated**, and the constant-term vanishing. All of it is a delta on the landed per-class base.
- **R-C, the full functional equation with the exact root factor.** This is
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

### 4.1b The eight public statements of the row's two consumers

The row serves **two consumers**. Eight statements cover both; all eight were type-checked as
`sorry`-bodied scaffolding at our pin, and the live route now *builds* the first two (§4.1c) instead of
carrying them as one abstract obligation:

| # | statement | who needs it | status of the mathematics |
|---|---|---|---|
| A | `∃ P : WeakFEPair ℂ, P.k = [K:ℚ]/2 ∧ P.Λ = completedRayL (𝔣,χ,S)` on `re s > 1` | the whole row | **built as `RayKernel.lean` (§4.1c)**: the pair is `exists_rayPair`, its two halves are the χ-weighted θ-kernels |
| B | A with `IsStrongFEPair` (`f₀ = g₀ = 0`), for `χ ≠ 1` | C1 | the same pair; `f₀ = g₀ = 0` holds because the weight kills `x = 0` |
| C | `gaussSumAt K 𝔣 χ h𝔣 S y₀ ≠ 0` | C2 | `|τ|² = N𝔣`, ~100–300 lines |
| C1 | `exists_differentiable_eq_rayClassLSeries_of_ne_one` (D–S cone, 102 pin lines) | **us** | proof body complete (§4.1c) from B + `1/Γ` entire; see [../../logs/handover-ray-row.md](../../logs/handover-ray-row.md) |
| C2 | `exists_completedRayL_functionalEquation_of_primitive` (Artin-L column, 283 pin lines) | **them** | A + C + the `s(s−1)` bookkeeping; `W = P.ε` |
| S1 | `exists_completedRayL_functionalEquation_of_modulus_top` | C2's pin proof | the `𝔣 = ⊤` case of A |
| S2 | `exists_isGaussDatum` | C2 | CRT/approximation over `O_K`, ~100 lines |
| S3 | `exists_continuousOn_exp_eq_rayClassLSeries` (684 pin lines) | us | **a different subject**: Euler product + growth, not an FE |

**Landed 2026-11-28.** The definition layer (1,105 pin lines) and the consumer statements are in the
tree: `NumberField/RayClass/{NarrowRayClassGroup,CharacterData}.lean` and
`NumberField/CompletedRayL/{Defs,FunctionalEquation,RayTheta,RayKernel}.lean` — 78 statement-checked
declarations on the definition layer, 0 mismatch / 0 missing (2026-11-29: the out-of-cone C2 row and
its Gauss-datum premise were moved, `sorry` and all and without a wire, to
`spec/RayClassArtinLConsumer.lean`). The `own:` declarations of `RayTheta.lean` (the θ-layer of W2,
1,531 lines) and of `RayKernel.lean` (§4.1c) carry the live route; **`HasCommonPole` and its reduction
were deleted on 2026-11-29** — the coset route they served lands on the wide fiber (§4.1a), and the
χ-side route needs no per-class decomposition. `needed [F terminal]` moved **152 / 81,338 → 150 / 69,110**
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

So every joint exists, and what R-B still has to buy is one object: **the χ-side θ-kernel and its
inversion** (§4.1c). No figure is quoted here: the projections that stood in this section were wrong
about both the mathematics and its formalisation cost, and the residue is stated as mathematics in
[../../logs/handover-ray-row.md](../../logs/handover-ray-row.md). Explicitly *not* settled by the experiment: that `rayZetaCoeff`'s counts of ideals of norm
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

**Correction, 2026-11-29: R-B as scoped does not deliver the obligation.** The coset `1 + 𝔣` constrains
no sign, and two coset elements generate the same ideal iff they differ by a unit `≡ 1 (mod 𝔣)` with no
positivity, so the image of the coset theta is the **wide** fiber of the ray class, of order
`{±1}^{r₁}/sign U_𝔣` (`RayClass/NarrowRayClassGroup.lean:131` requires the generator to be
totally positive), while `rayZeta 𝔣 C` is a narrow per-class zeta. Expanding the coset indicator over
`O_K/𝔣` therefore lands on the wide class sum: the `ψ`-twisted `heckeKernel_one_div_eq` is not wrong, it
is the wrong sum. The live route is the **χ-side** theta, where `IsParity` puts the sign on `χ` and only
the polynomial `∏_{v∈S} x_v` sits on the Gaussian — harmless both under Mellin (a constant factor) and
under inversion (a derivative in the shift of the landed `PoissonLaw`).

### 4.1c The current route (2026-11-29): the χ-side θ-pair

`HasCommonPole` and its reduction are **deleted**; the row's proof body is written directly. The
vehicle is a small library in the language the completed Dedekind zeta already uses (`placeParam`,
`unitBox`, `mellin`, `traceDualIdeal`, `Gammaℝ`/`Gammaℂ`) — no torus vocabulary, and no bridge to a
second coordinate system. It is cut along the mathematics, not along the round that produced it:

| module | what it is |
|---|---|
| `RayClass/{NarrowRayClassGroup,CharacterData}` | the ray class group, `chiIdeal`/`chiFin`/`signAt`, parity and Gauss data |
| `CompletedRayL/Defs` | `rayZetaCoeff`, `rayZeta`, `rayClassLSeries`, `completedRayL` |
| `CompletedRayL/RayTheta` | the θ-series, the weight algebra, the coset partition, summability, the Gauss layer |
| `CompletedRayL/RayKernelDefs` | the kernels: `rayDualIdeal`, `rayParityWeight`, `rayTheta`, `rayKernel`, `rayDualTheta`, `rayDualKernel`, `rayGammaConst` |
| `CompletedRayL/RayAtom` | **the archimedean Mellin atom**: the per-place exponent, the S-shifted Γ-block, the sign/polynomial collapse, and the Gaussian Mellin integral `perElement_integral_eq_S`. No kernel, no ideal class |
| `CompletedRayL/RayFold` | **the shape-coordinate geometry**: `placeParam (1/t,-u) = placeParam (t,u)⁻¹`, periodicity under the unit lattice, and the `u ↦ -u` fold `setIntegral_rayFoldIntegrand_neg` |
| `CompletedRayL/RayCoefficients` | **the coefficient dictionary** `rayClassLSeries = ∑'_J chiIdeal J |N J|^{-s}` |
| ~~`CompletedRayL/RayGauss`~~ | **moved to `Reserve/NumberTheory/CompletedRayL/RayGauss.lean`, unwired**: a second development of the 1-D polynomial × Gaussian transform and its odd Poisson summation, whose subject `CompletedDedekindZeta/Poisson.lean` already owns as `poissonLaw_poly`/`poissonLaw_poly_shift`. Imported by nothing |
| `CompletedRayL/RayKernel` | the kernels' analysis — the lattice reindexing, the Gaussian tail, decay, continuity, the **Tonelli bound** `masterBound`, the box step and the fold (`rayMellin_unfold_eq`, with no convergence hypothesis), the pointwise inversion `rayTheta_poisson` and the strong pair, the per-orbit value, the archimedean block identity, and the Γ-factors |
| `CompletedRayL/ClassGroupLSeries` | **the class-group `L`-series entireness** for `χ₀ ≠ 1` (`dslope` against `∑_C χ₀ C = 0`); no modulus, no parity |
| `CompletedRayL/ClassGroupBranch` | **the class-character case**: `χ` read through the class group (the factorisation `χ = χ₀ ∘ ClassGroup.mk`, via the moving lemma), the Euler factor `∏_{p \| 𝔣}(1 - χ₀ p · (Np)^{-s})`, and the row assembled from them |
| `CompletedRayL/FunctionalEquation` | the row, and the two statements it splits into (`¬hpol`, `𝔣 = ⊤`) |

The atom, the fold, the dictionary and the class-group `L`-series are the four units that were merged
into one file during a round; they are now separate modules, and since 2026-11-29 they carry **no**
`spec-pin:` wire: only the headline module (`CompletedRayL/FunctionalEquation.lean`) is statement-checked,
and the silo's pins are parked in `Reserve/NumberTheory/CompletedRayL/PinRecord.lean`. What still
deserves a cut is `RayKernel` itself, now 3,910 lines; the natural seams are the ones the last rounds
named — `masterBound` (decay/Tonelli), `rayMellin_unfold_eq` (the fold), `rayTheta_poisson` (the
inversion), `rayTheta_coset_eq` (the per-coset instance), `rayOrbitIntegral_eq` (the per-orbit value) —
so splitting it is a matter of moving declarations across a named interface, not a rewrite.

**How this differs from the pin, and why it matters.** The pin's row proof is 102 lines *because* the
pin's own `M4aTorus.completedRayL_fe` hands it a package whose entireness component
`(χ ≠ 1 → Differentiable ℂ F ∧ Differentiable ℂ G)` is unconditional, while the functional equation in
that same package is stated only on the primitive locus (`IsGaussDatum` + `IsPrimitiveMod`). The pin has
no strong pair: its `F` is a meromorphic object differentiable off `{0, 1}`, and the entire `χ ≠ 1`
content is the cancellation of those two poles **across the class sum** — `WallConj`/`hole_T2`/`wallConj_of_T2`
in `P2M/Sol/S_M4aTorus_completedRayL_fe.lean:11386–11730` (pin commit `aa2d8b3`), where the pin *chooses*
the class weights `α_i` so that the polar term
`∑_i α_i(s) · ((∑_a chiFin a) · rayInvPolarCoeff_{𝔞_i})` vanishes after summing over classes. Two further
consequences. The pin's fold integral `rayFoldMellin` runs over a **compact** domain (`foldDomain` with
`torusHaar`, line 6066), which is why it needs no convergence hypothesis; the port's
`mellin (rayKernel ·)` integrates over `t ∈ (0, ∞)` and is a **different object**, which is exactly why
the port's unfold carries `hpol` (absolute convergence of its Mellin integral) and why the `¬hpol` case
had to be split off. And the pin's two portable pieces are the pointwise inversion **with its polar
term** (`rayFoldMellinIntegrand_inv_gen`, line 8739) and the fold (`rayFoldMellin_unfold`, line 9335);
its assembly is not portable without the torus integral.

**Why every piece is needed, in mathematics.** [Note 031](../../../math/031-why-the-ray-class-row-needs-everything.md)
is the companion account: for each ingredient of the route — the θ-series, the orbit average, the parity sign
and polynomial weight, the archimedean atom, the covolume-versus-discriminant scale, the trace dual and its correction by the trace pairing,
the polar term and the two exceptional cases, decay and continuity, the odd Gaussian transform and Wick's
theorem, the class-group factorisation — it says what breaks without it, and it records the two normalisation
defects and the representative-dependence as facts about the mathematics rather than about a formalisation.

**State: closed.** The row is proved, the silo has no `sorry`, and the headline is axiom-clean at
`[propext, Classical.choice, Quot.sound]`. The unfold needed no `hpol` (it is `rayMellin_unfold_eq` +
`rayOrbitIntegral_eq` + the orbit→ideal dictionary + `rayArchBlock_const`), and the unit modulus is an
instance with the constant Gauss layer (`exists_rayPair_top`). Proof: §13 of
[../../math/031-why-the-ray-class-row-needs-everything.md](../../math/031-why-the-ray-class-row-needs-everything.md). `rayTheta_poisson` is proved (the per-coset
instance `rayTheta_coset_eq` at `multiIdeaTheta_translate_poly`, the finite-`a`/`z`-tsum interchange,
the Gauss collapse `gaussSummand` by definition, and the constant chain `rayInvConst_mul_eq`), so
`rayKernel_functionalEquation` and `exists_rayPair` are **proved**, axiom-clean at
`[propext, Classical.choice, Quot.sound]`. The unfold's Tonelli bound is proved too (`masterBound`),
which makes the fold `rayMellin_unfold_eq` unconditional on `1 < s.re`; the orbit integrability is
derived rather than assumed (the unsigned fundamental-domain tiling plus the injectivity of the lattice
parametrisation of an orbit, which is the free unit action). The `¬hpol` branch is proved outright and
the dual side's Gaussian has been repaired for the trace pairing (see below).

The proved statements, and the two open ones **in the shape the mathematics and the pin give
them**, are in [../../logs/handover-ray-row.md](../../logs/handover-ray-row.md). The two open ones are
not "the unfold's class sum" and "the `⊤`, `S ≠ ∅` half": both of those shapes are artefacts of two
vehicle decisions — the `(0,∞)` Mellin integral instead of the folded integral, and the `z ≠ 0`-clipped
dual instead of one carrying its polar term. With the pin's vehicle there is one unfold (uniform in
`𝔣`, no `hpol`) and one entireness statement (uniform in `𝔣`, no `S = ∅` split).

Resume from [../../logs/handover-ray-row.md](../../logs/handover-ray-row.md): it carries the two
open statements' routes, the missing per-class orbit→ideal dictionary stated in full, and the
build/instance friction that the last rounds paid for.

**The row is then a computation and nothing else.** With `P_C` the strong pair of the class `C`,
`g s = (rayGammaFactor s)⁻¹ · ∑_C rayGammaConst_C · (P_C).Λ (nK s/2)` is entire (a finite sum of entire
functions times the entire `1/Γ`), and on `1 < s.re` the unfold plus `IsStrongFEPair.Λ_eq`
(`Λ = mellin f` globally for a strong pair) identify it with `rayClassLSeries`; the `¬hpol` branch is
served by `exists_differentiable_eq_rayClassLSeries_of_polarTerm_ne_zero`.

**A definition defect, found by the unfold agent and fixed in the same round.** `rayScale`
(`CompletedRayL/RayTheta.lean`) was missing the archimedean factor `2^{-2 r₂}`: it had
`c^{-nK} = |disc K|·N𝔣·N𝔞²`, while the pin's `c` and the atom both require
`c^{-nK} = |disc K|·N𝔣·N𝔞²·2^{-2 r₂}`. With the old value `completedRayL_eq_sum_mellin` was false by
`2^{s·r₂}` — explicitly, for `K = ℚ(i)`, `𝔣 = 1`, `S = ∅`, `s = 2` the two sides were
`8ζ_K(2)/π²` and `2ζ_K(2)/π²`. The mechanism: `perElement_integral_eq_S` produces the block
`(Γ_ℂ(s)·2^{s-1})^{r₂}` and `rayGammaConst` carries `2^{r₂}`, so `Γ_ℂ(s)^{r₂}` comes out only after the
`s`-dependent `2^{-r₂ s}`, which only the kernel scale can supply. The repair is a positive real scale,
so every kernel statement is unchanged and only the inversion's constant moves; it is the exact factor
that the wide case gets from the landed `covol_discr_cpow`.

**Proved on the way, and merged:** the sign/polynomial collapse
`signAt S a · rayPolyWeight S a = ∏_{v∈S} |v a|`; the archimedean block
`Γ_ℝ(s+1)^{|S|} Γ_ℝ(s)^{r₁-|S|} Γ_ℂ(s)^{r₂}`, i.e. the S-shifted per-place exponent
`mult·s/2 + [w ∈ S]/2` and `∑_w rayExp = (nK·s + |S|)/2`; the χ-weighted Mellin atom
`∫_{(0,∞)×logSpace} ∏_{v∈S}√(placeParam) · e^{−πc∑_w placeParam·(w a)²}`; the reciprocal-parameter
algebra and the shape periodicity of the θ-series under the unit lattice; the dual decay bound; the
continuity of both kernels; the coefficient dictionary; and the class-group `L`-series entireness (whose
route needs no trace-dual permutation: `heckeLambda_eq_completedPartialZeta` with `mk_classRepr`, the two
poles killed by `∑_C χ₀ C = 0` through `dslope`).

**A third defect, this one in a definition: the dual side's Gaussian.** `addChar K x = exp (2πi Tr x)`
forces the **trace** pairing, so the Poisson dual runs with `B = Algebra.traceForm` (correctly producing
the trace dual `rayDualIdeal`); in the orthonormal place coordinates the trace form is
`M = diag (1 on the real places, 2 on each complex coordinate)`, hence the dual Gaussian's matrix is
`M Λ⁻¹ M = diag (λ_v⁻¹, 4 λ_w⁻¹)`. The port's `rayDualTheta` carried `λ_w⁻¹` unweighted — the dual of the
*place-value* form, not of its own primal θ-series — so its inversion was false for `r₂ > 0`
(counterexample at `K = ℚ(i)`, `S = ∅`: `(ct)∑_{ℤ[i]} e^{-πct|u|²}` against `(ct)∑_{ℤ[i]} e^{-πct|u|²/4}`).
This is the port's own `covol(L)·4^{r₂}·covol(L*) = 1` (the pin's `mixedConjDil`). The repair is on the
**dual** side only — the primal exponent is load-bearing for the atom and the unfold constants, which
close exactly — so `rayDualTheta` gains `(mult w)²` and the two proofs that mention the exponent
(the reindexing and the dual decay) follow by domination rather than by new analysis.

**The two statement conditions, both discovered from proof attempts and both now in the statements.**
(i) `hpol` — the vanishing of the inversion's polar term — on `rayKernel_functionalEquation`,
`exists_rayPair` and `completedRayL_eq_sum_mellin`; without it the kernels only decay like `t^{-nK/2}` at
the origin, so the Mellin integral diverges on `1 < s.re` for `nK > 2`. (ii) `𝔣 ≠ ⊤` on
`rayKernel_functionalEquation`, `exists_rayPair` and the (private) pointwise inversion. At the unit
modulus the coset factorisation `uWeight (x₀ * α + m) = chiFin α * uWeight (x₀ * α)` degenerates
(`𝔣𝔞 = 𝔞`, and the weight is the Hecke weight `χ (z · 𝔞⁻¹) * signAt z`, whose translate is not a
character twist), so the series is not a shifted Gaussian sum and the statement's dual summand is the
wrong object there. The pin splits the same way: `fe_of_ne_bot` branches on `𝔣 = ⊤` and serves that
case by `hole_top`/`wallConj_top` (`P2M/Sol/S_M4aTorus_completedRayL_fe.lean:11386`, `:11713`). The row
therefore carries a `𝔣 = ⊤` branch, and `exists_differentiable_eq_rayClassLSeries_of_modulus_top` is its
statement. Note `hχ : χ ≠ 1` is *not* used by the inversion: neither side of the identity can see it,
which is why the unfold (which does not carry `hχ`) can consume it.

**The four remaining `sorry`s, measured.**

| # | `sorry` | state | price |
|---|---|---|---|
| 1 | `thetaInversion_holds` (`private`) — the pointwise coset–Poisson identity | reduced in scratch to **one** identity `rayTheta_poisson`: the coset partition, the `raySub ≃ 𝔣𝔞` bridge, the ideal-indexed form, the polar term, the root constant and the `hpol` step are all landed, and the missing input is only the shifted reciprocal-parameter Poisson evaluation of one translate — equivalently the polynomial × Gaussian Fourier transform (the pin's `oddGaussian`/`gaussFT`, which has no port counterpart) | 300–700 |
| 2 | `completedRayL_eq_sum_mellin` | the identification of the fold's summand with the atom's integrand (`rayMellinWeight = t^{nK s/2−1}·PW`), the Mellin ↔ box step, the per-orbit value, and the χ-collapse are **landed**; what remains is the χ-weighted `rankinSelberg_unfold` (the landed wide template is 179 lines) plus ~150 lines of reindexing/class sum/constants and the `hMaster` glue | 380–550 |
| 3 | ~~the Euler-factor identity~~ | **proved**: peel the primes dividing `𝔣` (`tsum_avoid_insert`), the finite induction (`tsum_avoid_eq_prod`), the two dictionaries (`sum_classSum_eq_tsum`, `rayClassLSeries_eq_tsum_avoid`), from the proved reindexing `tsum_dvd_eq` | — |
| 4 | `exists_differentiable_eq_rayClassLSeries_of_modulus_top_of_ne_empty` (the `𝔣 = ⊤`, `S ≠ ∅` half) | the `S = ∅` half is **proved** (at `⊤`, `IsParity` forces `χ` trivial on every principal ideal, and the Euler-factor identity plus `ClassGroupLSeries` finish it); the `S ≠ ∅` half is the Hecke-sign case and needs item 1 with the **constant** Gauss layer, because at `⊤` the Gauss summand degenerates to a constant that depends on a `Classical.choose` representative (it is `0` or `1`, so `gaussSummand` is the wrong object — a definitional artifact, not a falsehood) | 150–250 |

Total remaining: **~0.8–1.5k port lines, central ~1.15k** — the calibrated figure: the round's four
closures came in at ~0.9k against a forecast of 350–700, so the bands above are quoted at the width the
measurements justify rather than at their optimistic end; item 4 is new and its band is wide because
the pin's `hole_top` has no port-side counterpart yet. Landed on the way: the ~1.5k W2 θ-layer and
the ~1.3k of kernel layer merged into `RayKernel.lean` this round; that module now stands at 2,864 lines
against the pin's 12,126-line silo for the same subject. Dependency order is 1 → 2 (the unfold's
`hMaster` needs the inversion) and 3 in parallel; 1 is the analytic heart and the only high-variance
item, and it is indivisible: either the shifted Poisson evaluation lands or it does not.

**The record this route rests on.** What is *in the tree and proved*: the four closures above, in
`RayKernel.lean` (dual decay, continuity, dictionary) and `FunctionalEquation.lean` (class-group `L`
entireness), axioms `[propext, Classical.choice, Quot.sound]`; the archimedean atom
`perElement_integral_eq_S` and its exponent/Γ-block/collapse layer; the shape-periodicity and unit-fold
layer; `rayScale`'s repaired normalisation. What is *proved in scratch and deliberately not spliced*
(the module should not carry dead code): the unfold's five helpers plus the named fold identity
`rayMellin_unfold_eq` (with its two hypotheses), the inversion's coset decomposition
(`rayTheta_eq_tsum_coset`, `rayTheta_eq_tsum_coset_ideal`, the `raySub ≃ 𝔣𝔞` bridge, the polar term),
and the `¬hpol` preparation chain up to `chiIdeal_prinFI_eq_one_of_polarTerm`. The route records are
[../../logs/ray-class-obligations.md](../../logs/ray-class-obligations.md) (tracked, landing record) and
[../../CARRY-FORWARD.md](../../CARRY-FORWARD.md) (tracked, register of what is open). Untracked scratch
is not authoritative and is pruned once consolidated; every fact needed to resume is in this section, in
the two tracked records, and in the pin lines cited above (pin commit `aa2d8b3`).
C2 (`exists_completedRayL_functionalEquation_of_primitive`) stays out of cone in
`spec/RayClassArtinLConsumer.lean`; the pair above is what it would be assembled from.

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
  entirely. What is in the tree is §4.1c: one module in the port's own coordinates. Which of its statements
  are proved, and the two that are open in their corrected shapes, is
  [../../logs/handover-ray-row.md](../../logs/handover-ray-row.md) — not a tally here. Note what the pin actually does and the earlier text here got wrong: its
  entireness for `χ ≠ 1` is **not** a strong `WeakFEPair` argument but the cancellation of the two poles
  across the class sum (§4.1c), and its fold integral is compact. The port's strong-pair design is a
  deliberate change of object — it is what makes the `hpol` condition appear — not a transcription of the
  pin. The route figures of §4.1b, including any transcription-at-parity figure, were wrong and are
  withdrawn.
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
- The 102-line consumer being re-proved on the χ-side pair (§4.1c) — then `completedRayL_fe` leaves the
  demand and the shelf's 81k drops by 12k for well under 1k of work, the largest single movement
  available anywhere in this cone. **This is now in progress**: `RayKernel.lean` carries the pair and
  the row; the decay is proved, and four bodies plus one statement condition remain (§4.1c).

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

### 4.1d The inversion route (2026-11-29): the polynomial weight as a derivative in the shift

`rayTheta_poisson` is not sought on the pin's ambient route (a Schwartz/ambient-Gaussian Poisson
development). The identity it states is the *shift-derivative* of the Poisson law the port already owns.
Writing `thetaTerm`/`dualTerm`/`PoissonLaw` for the rank-`n` Gaussian Poisson law
(`NumberTheory/NumberField/CompletedDedekindZeta/{Lattice,Poisson}.lean`), the argument is:

* differentiating `PoissonLaw` once in the shift `b` along the direction `i • γ j` turns the primal
  moment `γ j ⬝ v` into the dual factor `-(i/t)(γ j ⬝ A⁻¹(w + i b))`; doing it once per place gives the
  product of the place functionals on both sides;
* the Wick contractions of a naive product formula are precisely the *mixed* second derivatives
  `γ j ⬝ A⁻¹ *ᵥ γ j'`, so they vanish because the real place functionals are orthonormal for the dual
  form — `placeFunctional_orthogonal` states exactly that (`δ_{jj'}/y_j`);
* the affine constants `w_v(s)` of a translate cancel the shift in `b := -t·Aσ`, which is why the dual
  integrand carries the polynomial in the dual point only, and the translate enters as the character
  `e^{2πi Tr(sz)}` — `addChar` of the coset representative.

Three statements carry the route, homed with the mathematics rather than with the ray row:

| statement | home | state |
|---|---|---|
| `poissonLaw_poly` — the polynomial-weighted Poisson law (moments), for pairwise `A⁻¹`-orthogonal functionals | `CompletedDedekindZeta/Poisson.lean` | statement fixed; every analytic obligation (domination families, exact norms, both derivative-under-`tsum` steps) proved in the port's scratch; assembly in progress |
| `poissonLaw_poly_shift` — the same with a translate, the translate appearing as the character | `CompletedDedekindZeta/Poisson.lean` | statement fixed; reduction to `poissonLaw_poly` by the affine-weight expansion |
| `multiIdealTheta_translate_poly` — the number-field refinement: per-place parameters, translate, parity polynomial, dual sum over `traceDualIdeal` with the `(mult w)²` form | `CompletedDedekindZeta/ThetaKernel.lean` (the trace-dual bridge section) | **proved**; generalises `multiIdealTheta_transformation` and the wide case's `heckeKernel_transformation_bridged` (`s = 0`, `T = ∅`); `sorryAx` only through `poissonLaw_poly_shift` |

`multiIdealTheta_translate_poly` also added the public API the assembly consumes: `idealLatticeSubEquiv`
(the `K`-side ↔ ambient lattice bridge, superseding the private `latEquivSub` in `RayKernel`) with its
`[simp]` coercion lemma, `placeFunctional_orthogonal`, `placeFunctional_dualForm` (the place functional
on the dual form, i.e. where `(mult w)²` and the `-i/y_v` weight come from),
`coordMatrixTranspose_inv_mulVec_eq_bridge` (Euclidean dual ↔ trace dual),
`coordMatrix_mul_scaledGram_inv_mul_transpose` and `quadForm_scaledGram_eq_sum_normAtPlace` (the
real-coordinate quadratic form, which is what allows a non-integral translate).

**Consequence for the vehicle.** Both Poisson statements are now proved and their module has no
`sorry`, so the shift-derivative route is *closed as mathematics* and `RayGauss` is dead weight: its
ℤ^ι/ambient layer (`RayGaussLattice`, `RayGaussLatticeTwo`, `PolyGaussLocSum`, `PolyGaussIntegrable`)
is the pin's *private* `tsum_intVec_eq_tsum_piFourier` reindexing, which this route does not use, and its
1-D odd-Gaussian chain (`oddGaussian`/`gaussFT`) is the one-variable shadow of `poissonLaw_poly` at a
single coordinate. Its 28 `own:` rows are therefore the marker registry's record of a *duplicate*
development, not of a delivery; nothing imports it. Removal is open (it would move no frontier figure:
`RayKernel` carries the same `spec-pin`).
The ray assembly itself (per coset of `rayTheta_eq_tsum_coset_ideal`, then `uWeight_add_mem` and
`gaussSummand` *by definition*, with the constant matching `rayInvConst`) is written out in
`lean/tmp/m4a-route/INVERSION-DESIGN.md` §6–§8 (scratch, not tracked).


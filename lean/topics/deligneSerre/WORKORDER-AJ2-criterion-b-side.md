# WORKORDER AJ2 — the criterion on the B side, and the mouth at `X_H`

**Status: plan, revised 2026-12-07.** This states the path from here to a `sorry`-free
[`Mouth.lean`](../../Reserve/AbelJacobi/Mouth.lean) and prices it in **new port lines**, the unit of
[AJ1](WORKORDER-AJ1-uniformization-closeout.md) §4. The B side is the port's Abel–Jacobi interface —
the six statements of [math/032](../../../math/032-abel-jacobi-interface.md) §1 in the one vocabulary
of its §3 — and the work is to prove those statements in the port, not to transcribe the pin's files.
The pin supplies the mathematics and the blueprint; the statements and the proofs are ours
(refactor.md, "Proof Practice").

The routes that were tried for `hC0` and rejected, and the measurements that rejected them, are in
[TOPIC-residue-theorem-routes](TOPIC-residue-theorem-routes.md). That note is the record of the price
paid; this order states only the path that survives.

Companions: [math/032](../../../math/032-abel-jacobi-interface.md) (the interface and its vocabulary),
[AJ1](WORKORDER-AJ1-uniformization-closeout.md) (the demand list and the costing unit),
[TOPIC-abel-jacobi-port-structure](../TOPIC-abel-jacobi-port-structure.md) §12,
[aj/PLAN-W3-honest-integral](../aj/PLAN-W3-honest-integral.md) §3 (how a scout reports),
[TOPIC-residue-theorem-routes](TOPIC-residue-theorem-routes.md) (rejected routes, measurements,
method). Pin `anthropics/fermats-last-theorem@aa2d8b3`. The standard is [refactor.md](../refactor.md).

## 0. The plan

1. **The mouth needs two rows**, `hC0` and `hC1` (§1).
2. **`hC0` is one hypothesis from closed.** It is `PrincipalPeriodSum` (§3.1), and the construction that
   yields it is the pin's two-level comparison: local constancy of the fibre sum modulo `ΛH`, global
   constancy on the regular locus, the two level-0 ends, and the inversion symmetry (§3.2). Everything is
   proved except one bookkeeping row and one analytic hypothesis, `hvan` (§3.3).
3. **`hvan` has two implementations and only one is priced** (§3.4): porting the pin's `ℍ` residue
   theorem, measured at ≈2,200–2,600 lines, or reaching it from the port's own residue theorem through
   four named bridges, of which one — the cusp form to differential map — does not exist at all.
4. **`hC1` is removed by the torsion dual** (§4). Its two inputs are the count at `X_H` and the
   dimension equality (§5, half landed).
5. **The B side is four rows in the port's vocabulary** (§2): forward Abel, converse Abel, Jacobi
   inversion, the uniformization. `(C₁)`'s exponentiation chain and the `hvan` question carry the cost;
   `(C₃)` and `(U)` are assembly over material the port has.

## 1. What the mouth assumes

```lean
hC0 : ∀ c : ℍ →₀ ℤ, Divisor.IsPrincipal (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) →
        periodSum c ∈ ΛH M H
hC1 : ∀ c : ℍ →₀ ℤ, Divisor.degree (Finsupp.mapDomain D.pt c) = 0 →
        periodSum c ∈ ΛH M H → Divisor.IsPrincipal (Finsupp.mapDomain D.pt c)
```

`hC0` is forward Abel in the mouth's spelling — a principal divisor's period sum is a period — and
`hC1` is its converse. Neither is a new statement: they are the criterion at `X_H`, read in the
mouth's three abbreviations, all of them definitional (`periodSum` is the port's `aj`, `segAt τ` is
`Φ M H τ = periodAlongOf Γ I τ`, `ΛH` is `periodLatticeOf Γ_H`). §2 states the same criterion for an
arbitrary curve; §3 proves `hC0` in the mouth's own spelling, and §4 removes `hC1`.

The mouth's cone is not `sorry`-free, and the reason is the import, not the proofs: its 37 `sorry`
lines are all in `Reserve/AbelJacobi/Uniformization.lean` (measured over the whole tree:
`Uniformization` 37, and 14 more in `Reserve/AbelJacobi/Interface.lean`, a standalone registry of pin
statements in no cone). §6 removes the mouth's 37 by giving its three abbreviations a port home.

## 2. The B side in the port's vocabulary

**2.1 The four rows.** The criterion at an arbitrary curve over `ℂ`, stated where the port states it:
`IsFunctionField ℂ F` as the only hypothesis, `abelJacobi`, `periodLattice`, `FirstKind`,
`IsThirdKind` as the vocabulary.

| row | statement (port vocabulary) | proof | state |
|---|---|---|---|
| `(C₀)` forward Abel | `f ∈ F^×` ⟹ `AJ (div f) ∈ Λ` (`abelJacobi_divisorOf_mem_periodLattice`) | the curve-level residue theorem plus the `AJ`/`periodLattice` bridge | **residue input proved** (place-level `(S)`, §3.5); the bridge is the dictionary, §3.4 |
| `(C₁)` converse Abel | `AJ D ∈ Λ`, `deg D = 0` ⟹ `D` principal (`isPrincipal_of_mem_periodLattice`) | third kind **proved**, normalise **proved**, exponentiate **owed** | the wall, §2.3 |
| `(C₃)` Jacobi inversion | every functional is `AJ D` with `deg D = 0`, mod `Λ` (`exists_degree_eq_zero_and_abelJacobi_sub_mem_periodLattice`) | the frame-and-interior argument, as in the ported `addSubgroupClosure_range_periodAlongOf_eq_top` | ≈870 |
| `(U)` | `Pic⁰ ≅ Dual ⧸ Λ` (`nonempty_pic0_equiv_quotient_periodLattice`) | the assembly over the ported frame and rank | ≈145 |

Each row is proved once, for an arbitrary `F`, and is then available at any curve by instantiation —
in particular at `F = XH M H`, which is where the count of §4.2 comes from.

**2.3 Converse Abel: two steps are already proved.** `(C₁)` is three steps — a third-kind form, its
normalisation by the lattice, its exponentiation — and the first two are in the tree:

* **third kind**: `exists_isThirdKind` (`AbelJacobi/ThirdKindExistence.lean`, 488 lines, no `sorry`),
  built on `exists_ordDifferential_ge_neg_one_and_evalAt_eq_of_degree_eq_zero` — the only obstruction
  to prescribed residues is their sum;
* **normalisation**: `exists_regular_sub_period_mem_two_pi_I_mul`
  (`AbelJacobi/Normalization.lean`), which corrects a third-kind form by a first-kind form once
  `AJ(D) ∈ Λ`. This is Riemann's bilinear relation, already ported.

What is owed is the **exponentiation chain**: from a third-kind form whose periods are integral
multiples of `2πi`, produce a function with the given divisor. Its blueprint is three pin rows —
`exists_meromorphicOrderAt_eq_of_forall_pathIntegral_eq_two_pi_I_mul` (1,129 lines), the
`IsPrimitiveAlong` chain rule (553) and the analytic-to-algebraic step (771) — behind a short
assembly and the headline. That chain is the order's other wall;
`Analysis/Complex/LogBranchAndPrimitiveRoot.lean` is already ported and is what should bring it in
under the blueprint's size.

**2.4 Jacobi inversion and the uniformization.** `(C₃)` is the same shape as the surjectivity step of
the mouth, which the port already proves: a period map is a local homeomorphism at a frame, its image
is an additive subgroup with an interior, hence everything. The ported modular instance is
`PeriodLatticeSpan.addSubgroupClosure_range_periodAlongOf_eq_top`; `(C₃)` is the general instance of
that pattern, ≈870 written. `(U)` is then the assembly of `(C₀)`, `(C₁)` and `(C₃)` into
`Pic⁰ ≅ Dual ⧸ Λ`, ≈145.

## 3. `hC0`: the current path

**3.1 The target.** `AbelJacobi.Mouth.PrincipalPeriodSum D` — for a nonzero function `x` of `X_H(M)`,
a divisor `Dx` with `Dx = div x`, and any choice of one `ℍ`-point over each place of its support,

```text
∑_{v ∈ Dx.support} Dx v • segAt (τ v)  ∈  ΛH M H
```

`periodSum`-independence of the lift is proved (`periodSum_sub_mem_of_mapDomain_eq`), and the passage
from `PrincipalPeriodSum` to the mouth's `hC0` is proved (canonical lift). So the whole of `hC0` is
this one row.

**3.2 The architecture.** Two levels, never one:

```text
PrincipalPeriodSum
  ⟸  PinLocalComparison            the fibre sum is locally constant mod ΛH
     + global constancy             the regular locus is path connected, chaining lemma
     + the two level-0 ends         zero part and pole part, weighted by place orders
     + the inversion symmetry       the fibre of x⁻¹ over t is the fibre of x over 1/t
  ⟸  the pin's comparison rows
     + hvan                         the weighted residue sum over a ball vanishes
```

The one-level alternative — "the collar integral is `π` times a period" — is not a lemma left unproved;
it is false, and the two refutations are in the topic note. The comparison is *between two levels*
because that is what makes the residue theorem unnecessary: the orbifold weight cancels inside the sum,
which is exactly what a one-level statement cannot do.

**3.3 What is proved, and what is left.** All rows are sorry-free with axioms
`[propext, Classical.choice, Quot.sound]`, verified file by file.

| piece | where | state |
|---|---|---|
| finite-level vocabulary, the reduction to a single level, `ΛH ≠ ⊤` | `ModularCurve/Period/PeriodSumDivisor.lean` | **landed** |
| fibre-sum vocabulary and the inversion relation | `ModularCurve/Period/AbelFibreSum.lean` | **landed** |
| the residue theorem at a function field, and the place-level residue sum of `ω/(x−t)` over the fibre | `AlgebraicCurve/ResidueTheorem/{FromFunctionField,ResidueDivSub}.lean` | **landed** |
| the pin's comparison, twenty rows: the two circle evaluations, stabiliser invariance, the orbit-stabiliser regrouping (hypothesis eliminated), the transversal row, the per-level assembly, the `2πi` cancellation, the `∀ᶠ` packaging, the orbit-gap row | scratch | proved |
| critical values finite, regular locus path connected, chaining, the punctured-neighbourhood link | scratch | proved — replaces the pin's 210-line properness argument |
| the orbifold weight collapse, the level-0 ends, the inversion symmetry (both halves) | scratch | proved |
| **the multi-place glue** (per place circles, the disjoint union over the zero sets, the recognition as the fibre sum) | — | **owed, ≈50–60** |
| **the assembly**: the `Finset`/`Int.toNat` split, the `1/t` join, `Assembly.lean` | — | **owed, ≈60–80** |
| **`hvan`** | — | **the one hypothesis**, §3.4 |

**3.4 `hvan`, and the two ways to buy it.** `hvan` is: for `t` in a ball around a base level, the
weighted sum of `∮_{C_i} f dz/(x − t)` vanishes. Two implementations, both priced against the pin:

* **the pin's `ℍ` residue theorem.** Measured by following the proof term, not the leaf files:
  ≈2,200–2,600 lines. The 435-line leaf's `solution` is one call into a 1,383-line node — explicit
  partition of unity on `𝔽_Γ`, a `dbarR` calculus, a 124-line Green unfolding, a strip computation, a
  165-line `main` — plus 344 for the instantiation. Two of that node's three analytic inputs are
  already ported; the missing one is 113 lines. The instantiation also needs `hsimple` (simple zeros
  only), which at `X_H` requires the finite set of values of `x` at elliptic points.
* **the port's own residue theorem.** Free at the place level (§3.5) and useless for `hvan` until four
  bridges exist: a value dictionary `v.evalAt y = realizeOf Γ y τ` (60–150); a fibre dictionary
  covering every place over `t` (100–250); a differential reading that makes
  `readDifferential (D.pt τ) θ` agree with the realised form near `τ`, hence gives `x'(σ)`
  (**250–500** — the value half of `SH ≃ₗ FirstKind`); and a map from cusp forms to Kähler
  differentials, which **does not exist in the port at all**. The dictionary is the same object `(C₀)`
  and `(U)` need for the full FLT project, so this money is not wasted — but it is the expensive way to
  buy `hvan`, and it should be entered from the far end, the cusp form to differential map, because
  nothing else can even be stated without it.

**3.5 What the place-level residue theorem already gives.** For a nonzero regular differential `ω`, a
function `x` and a value `t`, the residues of `ω/(x − t)` sum to zero over the places of the curve, and
the sum is carried by the fibre of `x` over `t`. That is the residue core of `(C₀)` and `(U)` at any
`F`, it retires the pin's 2,501-line curve-level residue-sum chain, and it is landed. What it does not
give is the ℍ value of a residue, which is what `hvan` needs and what §3.4's fourth bridge would supply.

## 4. `hC1`: the torsion dual

`(C₀)` alone already builds a *surjective* homomorphism — in `Mouth.exists_abelJacobi_bijective` the
two `let` blocks and `hker` use only `hC0`, surjectivity uses only `hC0` plus the ported
`addSubgroupClosure_range_periodAlongOf_eq_top`, and `hC1` occurs once, in `hzero`, which is
injectivity. So the mouth is "surjective, from `(C₀)`" plus "injective, from something else", and the
something else is a counting argument on the two tori.

**4.1 The profinite torsion dual.** It is *not* the `[n]`-cardinality: for a surjection `A ↠ B` with
kernel `K`, the snake sequence of `0 → K → A → B → 0` with `× n` gives
`#A[n] = #K[n] · #B[n] / #(K/nK)`, and `#K[n] = #(K/nK)` for **every** finite abelian `K`, so the
identity is vacuous; the witness is an isogeny — `× n` on a torus is surjective with kernel
`(ℤ/n)^{2g} ≠ 0` while both sides have `#X[m] = m^{2g}` for every `m`.

The *profinite* form works, and it is what the mouth needs. Put `T A := Hom (ℚ/ℤ) A`
(equivalently `lim_n A[n]`, the torsion dual). Then:

* `T A ≅ Ẑ ^ (2g)` when `A` is a real `2g`-torus, because `#A[n] = n ^ (2g)` for all `n` forces
  the torsion subgroup to be `(ℚ/ℤ) ^ (2g)`, and `Hom (ℚ/ℤ) (ℚ/ℤ) = Ẑ`;
* if `A ↠ B` has **finite** kernel `K`, then `T A ↠ T B` — for `b ∈ B[n]` lift to `A[n·#K]`,
  and surjectivity at every finite level passes to the inverse limit (compact Hausdorff,
  surjective transition maps);
* a surjection `Ẑ ^ (2g) ↠ Ẑ ^ (2g)` is injective: reduce mod each prime and use
  `⋂ p · Ẑ ^ (2g) = 0` (Krull).

Hence `T A ≅ T B`, so `T K = 0`, so `K = 0`: injectivity, with no `FirstKind`, no `H₁`, no segment
identity. Two inputs:

1. `#Pic0[n] = n ^ (2 * genus)` at `X_H` (§4.2);
2. the kernel is **finite**, i.e. `dim B = dim A`, i.e. `finrank ℤ ΛH = 2 * genus ℂ (X_H)`. Since
   `finrank ℤ ΛH = 2 * finrank ℂ (SH)` (a lattice in `Dual (SH)`; ported in
   `Period/PeriodLatticeBasis.lean`), this is the **dimension equality
   `finrank ℂ (CuspForm Γ_H 2) = genus ℂ (X_H)`** (§4.3).

**4.2 The count at `X_H`.** Apply `(U)` at `F = XH M H`: `(C₀)`, `(C₁)` and `(C₃)` of §2.1 give
`(U)` there, and `(U)` gives `#Pic0[n] = n ^ (2 * genus)`. `(C₃)` is therefore **required** on this
route, not optional: the count consumes `(U)`, and `(U)` consumes all three criterion rows.

**4.3 The dimension equality.** Its two halves:

* `genusFF ≤ finrank ℂ (CuspForm Γ_H 2)` — one node in the pin
  (`Thm_ModularCurve_genusFF_xHFunctionFieldBar_le_finrank_cuspForm_gammaH_two`, `S_` 399), proved
  by linear independence of `qExpL ∘ f` over a basis of `regularDifferentials`;
* `finrank ℂ (CuspForm Γ_H 2) ≤ genus` — the differential dictionary at `Γ_H`, owed: the pin has it
  at `Γ₁`, and at `Γ_H` the route is a `ℂ`-basis with rational `q`-coefficients (`S_` 347 raw) plus
  `diffQExp` injectivity (`S_` 72), plus a `ℂ`-level regularity step, which has landed (§5).

## 5. What exists for the dimension equality

`CuspFormDifferentialGammaH.lean` (542 lines) proves the `ℚ̄` regularity row
`ModularCurve.smul_D_mem_regularDifferentials_qExpFunctionFieldC_algebraicClosure_of_mul_thetaL_jqModC_eq`
with its engine (`exists_reg_F1`, `finite_incl`, `qE_injective`): no `sorry`, axioms
`[propext, Classical.choice, Quot.sound]`, `spec-pin:` wired to its two pin files (`S_` 583). It
supplies the `ℚ̄`-regular differential of an *integer*-`q`-coefficient cusp form.

One level up, `CuspFormRegularDifferentials.lean` (213 lines) gives `genus = genusFF` at `X_H` over
`ℂ` and over `ℚ̄`, `finrank ℚ̄ regularDifferentials = genusFF`, the reduction
`finrank ℂ S₂ ≤ finrank ℚ̄ regularDifferentials ⟹ finrank ℂ S₂ ≤ genus ℂ (X_H)`
(`finrank_cuspForm_le_genus_of_finrank_regularDifferentials_bar`, which takes the bound as a
*hypothesis*), the numerator row `exists_mul_thetaL_eq_of_qCoeff_intCast`, and
`ModularCurve.isFunctionField_XH` — which is the instance §6 needs. Axioms on the five headline
rows: `[propext, Classical.choice, Quot.sound]`.

Three gaps remain before the bound can be stated, and none is a transcription:

* the rational basis row (`S_` 347) is not landed. Its port is mechanical but the trace API fights:
  `coe_trC` needs `R q`'s implicits threaded by hand, `SlashAction.sum_slash` /
  `ModularForm.SL_smul_slash` do not fire as in the pin, and `coe_trC_sum_smul` times out at `whnf`.
  Budget a debugging session, not a transcription;
* the basis row and the two `ℕ → ℤ` rows do not connect: a rational `q`-coefficient form needs a
  *common denominator* to enter the regularity step or the numerator row, and none is guaranteed.
  Either (i) generalise both rows to `ℕ → ℚ` (mechanical: the pin's proof uses `a n` only through
  `(a n : ℚbar)` and `ι₀ (a n)`), or (ii) show the rational basis can be taken with *integer*
  coefficients. Option (i) is the cheap one; it is the first thing to do next;
* the dimension count itself — that the images of the basis span — which is assembly over the landed
  rows.

## 6. Hygiene first (W0)

**6.1 The three duplicates.** Mouth re-proves three rows its own import already has: `periodSum` is
`HeckeAbelJacobiH.aj` (with `periodSum_apply`/`periodSum_single` already port-side in
`PeriodSumDivisor.lean`), `isCurveOver_XH` is `HeckeAbelJacobiH.isCurveOver_xH`, and
`degree_mapDomain_pt` is `HeckeAbelJacobiH.degree_mapDomain_pt`. Delete the copies (refactor.md, one
home). A fourth row, `periodAlongOf_endpoints`, is a three-line consequence of
`periodAlongOf_eq_sub` — inline it or keep it as the one home for endpoint additivity.

**6.2 The import cut.** Mouth takes exactly three declarations from `Uniformization` — `XH`, `SH`,
`ΛH` (a fourth hit, `divisor`, is the `Correspondence` field). The three are one-line abbreviations
of port data (`↥(laurentBaseChange ℂ (xHFunctionField M H))`, `CuspForm (GammaH M H) 2`,
`periodLatticeOf (GammaH M H)`) and the port-side rows that consume them are already in
`PeriodSumDivisor.lean` and `AbelFibreSum.lean`. Give the three a port home and Mouth stops importing
the sorried interface; that alone removes all 41 `sorry` lines from its cone.

**6.3 The instance.** `IsFunctionField ℂ (XH M H)` is *proved* but not an instance:
`ModularCurve.isFunctionField_XH` (§5), one term from `HeckeAbelJacobiH.exists_transcendental_xH`,
in a module the mouth does not import. `Mouth.exists_jH_fin` gives the same class inside the mouth in
three lines. It is the *home* the mouth owes, and the gate to the whole criterion at `X_H` — the
surface, `Place`, `FirstKind`, `abelJacobi`, `periodLattice`, `exists_isThirdKind`, the
normalisation, and now also `criticalValues_finite`'s `HasCanonicalDivisor` instance. It lands first.

## 7. Waves

Order is dependency order; each wave ends green on a targeted build plus its axioms probe. The unit
is new port lines (AJ1 §4).

| wave | content | size |
|---|---|---|
| **W0** | §6: dedup, `XH`/`SH`/`ΛH` home + import cut, the instance | small; makes the cone sorry-free |
| **W1** | `hC0` (§3): the multi-place glue, the assembly, then `hvan` by whichever of §3.4's two routes is bought | **≈110–140** to close everything except `hvan`; `hvan` itself 2,200–2,600 (pin `ℍ`) or the four bridges of §3.4 |
| **W2** | `(C₃)`: the frame-and-interior argument (§2.4) | ≈870 |
| **W3** | `(C₁)`'s exponentiation chain (§2.3) — the wall | the chain, §2.3 |
| **W4** | the `(U)` assembly (§2.4, ≈145); then the count at `X_H` (§4.2), §5's three gaps, the torsion dual (§4.1), and the deletion of the mouth's two hypotheses | ≈145 + §5 + §4 |

The reserve shrinks in W4, it does not grow: the interface's `(C₀)`, `(C₁)` and the mouth's two
hypotheses are removed and the rows are stated where they are proved.

**Landing.** W1's scratch goes into the port tree, not into `Reserve/`: it is port-side mathematics
with no pin row, so it carries no `spec-pin:` and is tier 3, the status
`CuspFormRegularDifferentials.lean` has. It lands only when sorry-free. Four modules of it are already
landed (`PeriodSumDivisor`, `AbelFibreSum`, `ResidueTheorem/FromFunctionField`,
`ResidueTheorem/ResidueDivSub`); the comparison and the assembly land as one module beside them, with
the descriptive name decided at landing time and no "W1" anywhere in it.

## 8. Risks

**8.1 `hvan` — the only research risk left in W1.** Not a research risk in either implementation, but
the largest single block: 2,200–2,600 lines ported (with the 1,383-line analytic engine and the
`hsimple`/elliptic-value prerequisite) or four bridges through the dictionary, of which the cusp form
to differential map is the value half of `SH ≃ₗ FirstKind` and exists nowhere. The decision is not
"which is cheaper" but "which is needed anyway": the dictionary is what `(C₀)` and `(U)` need for the
full FLT project, so the bridge is the way the project eventually pays for it either way.

**8.2 The exponentiation chain** (§2.3) is the order's other wall. The blueprint is 2,453 raw lines;
the port's `LogBranchAndPrimitiveRoot.lean` and residue layer may bring it in under that, but this is
the place where a scout is worth more than an estimate.

**8.3 Instances and hearts at `X_H`** — the MM1 lesson: bind the `Algebraic.IsAlgebraic` witness
(`haveI := Algebra.IsAlgebraic.of_finite _ _`) rather than raising the cap. This is where the general
rows at `F = X_H` and A's vocabulary meet, so it is also where §6.3's instance must be in scope.

**8.4 Two port defects the wave found**, both worth a small repair independent of W1:
`Place.ordDifferential` of the zero differential is junk-valued outside the *scoped* `DCoordGenerates`
instances, so critical-value finiteness carries `dx ≠ 0`; and the inversion symmetry's residual is
`v.evalAt (x⁻¹) = (v.evalAt x)⁻¹` at a unit. A ~20-line global `DCoordGenerates` instance would
retire both.

## 9. Reproduce

```bash
cd tools/deps
python3 frontier.py --target AlgebraicCurve.abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal --top 6
python3 frontier.py --target AlgebraicCurve.Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice --top 6
python3 frontier.py --target AlgebraicCurve.exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice --top 6
python3 frontier.py --target ModularCurve.genusFF_xHFunctionFieldBar_le_finrank_cuspForm_gammaH_two --top 6
# the two implementations of `hvan`, priced from `lean/` (hence `../`):
python3 ../tools/deps/frontier.py --target UpperHalfPlane.levelOne_sum_residue_div_card_stabilizer_eq_zero --include-leaves
python3 ../tools/deps/frontier.py --target UpperHalfPlane.exists_residue_cuspForm_div_sub --include-leaves
```

and the three port-side facts that decide questions in a minute each:

```bash
grep -rn "readDifferential" lean/FLTForHuman/ModularCurve/    # 0: the chart never meets τ
grep -rn "CuspForm" lean/FLTForHuman/ | grep "Ω"              # 0: no differential dictionary
cd lean && lake env lean FLTForHuman/AlgebraicCurve/ResidueTheorem/ResidueDivSub.lean
```

# WORKORDER AJ2 — the criterion on the B side, and the mouth at `X_H`

**Status: plan, 2026-12-06.** This states what remains between the port and a `sorry`-free
[`Mouth.lean`](../../Reserve/AbelJacobi/Mouth.lean) and prices it in **new port lines**, the unit of
[AJ1](WORKORDER-AJ1-uniformization-closeout.md) §4. The B side is the port's Abel–Jacobi interface —
the six statements of [math/032](../../../math/032-abel-jacobi-interface.md) §1 in the one vocabulary
of its §3 — and the work is to prove those statements in the port, not to transcribe the pin's
files. The pin supplies the mathematics and the blueprint; the statements and the proofs are ours
(refactor.md, "Proof Practice").

Companions: [math/032](../../../math/032-abel-jacobi-interface.md) (the interface and its vocabulary),
[AJ1](WORKORDER-AJ1-uniformization-closeout.md) (the demand list and the costing unit),
[TOPIC-abel-jacobi-port-structure](../TOPIC-abel-jacobi-port-structure.md) §12,
[aj/PLAN-W3-honest-integral](../aj/PLAN-W3-honest-integral.md) §3 (how a scout reports).
Pin `anthropics/fermats-last-theorem@aa2d8b3`. The standard is [refactor.md](../refactor.md).

## 0. The plan

1. **The mouth needs two rows**, `hC0` and `hC1` (§1).
2. **`hC0` is the fibre lemma**, forward Abel at `X_H` in the mouth's spelling (§2.2): ≈300–600
   written.
3. **`hC1` is removed by the torsion dual** (§3.1). Its two inputs are the count at `X_H` (§3.2) and
   the dimension equality (§3.3, half landed, §4).
4. **The B side is four rows in the port's vocabulary** (§2.1): forward Abel, converse Abel, Jacobi
   inversion, the uniformization. Forward Abel is the fibre lemma; **two of converse Abel's three
   steps and its normalisation are already proved** (§2.3).
5. **One row is the wall**: converse Abel's exponentiation chain (§2.3). Everything else is cheap,
   landed, or shares a pattern with a ported proof.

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
`Φ M H τ = periodAlongOf Γ I τ`, `ΛH` is `periodLatticeOf Γ_H`). The port proves the same two facts
for an arbitrary curve in the interface's spelling (§2.1). Here, §2.2 proves `hC0` in the mouth's own
spelling, and §3.1 removes `hC1`.

The mouth is *not* sorry-free in practice, and the reason is the import, not the proofs: it imports
`Reserve.AbelJacobi.Uniformization`, whose cone carries 41 `sorry` lines, 37 of them in
`Uniformization` and four outside it (`CellDissection.PeriodsResidues`,
`RegularProlongationRetraction`, `Defs.QExpReductionModL`, `Defs.QExpandCharP`). Measured: 41
`sorry` lines in the mouth's cone, 747 modules. §5.2 removes all of them.

## 2. The B side in the port's vocabulary

**2.1 The four rows.** The criterion at an arbitrary curve over `ℂ`, stated where the port states it:
`IsFunctionField ℂ F` as the only hypothesis, `abelJacobi`, `periodLattice`, `FirstKind`,
`IsThirdKind` as the vocabulary.

| row | statement (port vocabulary) | proof | written |
|---|---|---|---|
| `(C₀)` forward Abel | `f ∈ F^×` ⟹ `AJ (div f) ∈ Λ` (`abelJacobi_divisorOf_mem_periodLattice`) | **the fibre lemma** plus its assembly, §2.2 | ≈300–600 |
| `(C₁)` converse Abel | `AJ D ∈ Λ`, `deg D = 0` ⟹ `D` principal (`isPrincipal_of_mem_periodLattice`) | third kind **proved**, normalise **proved**, exponentiate **owed** (§2.3) | the wall, §2.3 |
| `(C₃)` Jacobi inversion | every functional is `AJ D` with `deg D = 0`, mod `Λ` (`exists_degree_eq_zero_and_abelJacobi_sub_mem_periodLattice`) | the frame-and-interior argument, as in the ported `addSubgroupClosure_range_periodAlongOf_eq_top` | ≈870 |
| `(U)` | `Pic⁰ ≅ Dual ⧸ Λ` (`nonempty_pic0_equiv_quotient_periodLattice`) | the assembly over the ported frame and rank | ≈145 |

Each row is proved once, for an arbitrary `F`, and is then available at any curve by instantiation —
in particular at `F = XH M H`, which is where the count of §3.2 comes from.

**2.2 Forward Abel is the fibre lemma.** Take `x ∈ F^×`, `D = div x`. Then `D = x^*(0) − x^*(∞)`,
and for two values `t, t′` the fibres `x^*t`, `x^*t′` are the boundary of the sweep of a path between
them, so `AJ(x^*t) − AJ(x^*t′)` is a sum of loop periods, i.e. a lattice element. Hence
`t ↦ AJ(x^*t)` is locally constant modulo `Λ` off the critical values of `x`, and the limits at
`t = 0, ∞` read off `AJ(D)`. That is math/032 §4.2 (modular) and §5.2 (general): one argument, and
every ingredient of it is in the port.

* the ramification data at a point of `ℍ` is the place dictionary's `ramification` field with
  `meromorphicOrderAt_realizeOf` (`ComplexPlaceDictionaryOf.lean:114–127`);
* the contour integrals are `Analysis/Complex/{CircleIntegralResidue, MeromorphicResidue, Pompeiu,
  Dbar}` — the log-derivative expansion, the two circle-integral sums, and the residue theorem
  (note `MeromorphicResidue.integral_mul_logDeriv_mul_dbar_eq_neg_pi_mul_finsum`, the general
  "sum of residues = 0");
* the closed-chain step — a closed chain of segments has its period sum in `Λ` — is
  `PeriodLatticeBoundary.sum_periodAlongOf_mem_periodLatticeOf_of_boundary_eq_zero`;
* the jump identity `Φ(γτ) − Φ(τ) = periodOf γ` is `HeckeStability.Φ_smul_sub_Φ_mem`.

Budget **≈300–600**: ≈150–400 for the lemma, ≈150–250 for the assembly that turns it into `(C₀)`
(the limits at `t = 0, ∞`, and the redistribution of an exponent among the `τ` over one place, which
is the jump identity again). The scout (§7) fixes the count before W1.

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
assembly and the headline. That chain is the order's wall; `Analysis/Complex/LogBranchAndPrimitiveRoot.lean`
is already ported and is what should bring it in under the blueprint's size.

**2.4 Jacobi inversion and the uniformization.** `(C₃)` is the same shape as the surjectivity step of
the mouth, which the port already proves: a period map is a local homeomorphism at a frame, its image
is an additive subgroup with an interior, hence everything. The ported modular instance is
`PeriodLatticeSpan.addSubgroupClosure_range_periodAlongOf_eq_top`; `(C₃)` is the general instance of
that pattern, ≈870 written. `(U)` is then the assembly of `(C₀)`, `(C₁)` and `(C₃)` into
`Pic⁰ ≅ Dual ⧸ Λ`, ≈145.

## 3. `hC1`: the torsion dual

`(C₀)` alone already builds a *surjective* homomorphism — in `Mouth.exists_abelJacobi_bijective` the
two `let` blocks and `hker` use only `hC0`, surjectivity uses only `hC0` plus the ported
`addSubgroupClosure_range_periodAlongOf_eq_top`, and `hC1` occurs once, in `hzero`, which is
injectivity. So the mouth is "surjective, from `(C₀)`" plus "injective, from something else", and the
something else is a counting argument on the two tori.

**3.1 The profinite torsion dual.** It is *not* the `[n]`-cardinality: for a surjection `A ↠ B` with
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

1. `#Pic0[n] = n ^ (2 * genus)` at `X_H` (§3.2);
2. the kernel is **finite**, i.e. `dim B = dim A`, i.e. `finrank ℤ ΛH = 2 * genus ℂ (X_H)`. Since
   `finrank ℤ ΛH = 2 * finrank ℂ (SH)` (a lattice in `Dual (SH)`; ported in
   `Period/PeriodLatticeBasis.lean`), this is the **dimension equality
   `finrank ℂ (CuspForm Γ_H 2) = genus ℂ (X_H)`** (§3.3).

**3.2 The count at `X_H`.** Apply `(U)` at `F = XH M H`: `(C₀)`, `(C₁)` and `(C₃)` of §2.1 give
`(U)` there, and `(U)` gives `#Pic0[n] = n ^ (2 * genus)`. `(C₃)` is therefore **required** on this
route, not optional: the count consumes `(U)`, and `(U)` consumes all three criterion rows.

**3.3 The dimension equality.** Its two halves:

* `genusFF ≤ finrank ℂ (CuspForm Γ_H 2)` — one node in the pin
  (`Thm_ModularCurve_genusFF_xHFunctionFieldBar_le_finrank_cuspForm_gammaH_two`, `S_` 399), proved
  by linear independence of `qExpL ∘ f` over a basis of `regularDifferentials`;
* `finrank ℂ (CuspForm Γ_H 2) ≤ genus` — the differential dictionary at `Γ_H`, owed: the pin has it
  at `Γ₁`, and at `Γ_H` the route is a `ℂ`-basis with rational `q`-coefficients (`S_` 347 raw) plus
  `diffQExp` injectivity (`S_` 72), plus a `ℂ`-level regularity step, which has landed (§4).

## 4. What exists for the dimension equality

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
`ModularCurve.isFunctionField_XH` — which is the instance §5.3 needs. Axioms on the five headline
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

## 5. Hygiene first (W0)

**5.1 The three duplicates.** Mouth re-proves three rows its own import already has: `periodSum` is
`HeckeAbelJacobiH.aj`; `isCurveOver_XH` is `HeckeAbelJacobiH.isCurveOver_xH`; `degree_mapDomain_pt`
is `HeckeAbelJacobiH.degree_mapDomain_pt`. Delete the copies (refactor.md, one home). A fourth row,
`periodAlongOf_endpoints`, is a three-line consequence of `periodAlongOf_eq_sub` — inline it or keep
it as the one home for endpoint additivity.

**5.2 The import cut.** Mouth takes exactly three declarations from `Uniformization` — `XH`, `SH`,
`ΛH` (a fourth hit, `divisor`, is the `Correspondence` field). The three are one-line abbreviations
of port data (`↥(laurentBaseChange ℂ (xHFunctionField M H))`, `CuspForm (GammaH M H) 2`,
`periodLatticeOf (GammaH M H)`). Give them a port home and Mouth stops importing the sorried
interface; that alone removes all 41 `sorry` lines from its cone.

**5.3 The instance.** `IsFunctionField ℂ (XH M H)` is *proved* but not an instance:
`ModularCurve.isFunctionField_XH` (§4), one term from `HeckeAbelJacobiH.exists_transcendental_xH`,
in a module the mouth does not import. `Mouth.exists_jH_fin` gives the same class inside the mouth in
three lines. It is the *home* the mouth owes, and the gate to the whole criterion at `X_H` — the
surface, `Place`, `FirstKind`, `abelJacobi`, `periodLattice`, `exists_isThirdKind`, the
normalisation. It lands first.

## 6. Waves

Order is dependency order; each wave ends green on a targeted build plus its axioms probe. The unit
is new port lines (AJ1 §4).

| wave | content | size |
|---|---|---|
| **W0** | §5: dedup, `XH`/`SH`/`ΛH` home + import cut, instance | small; makes the cone sorry-free |
| **W1** | the fibre lemma at `X_H` (§2.2): `hC0` in the mouth's spelling | ≈300–600; **decides the price, so first** |
| **W2** | `(C₀)` in the interface's spelling (§2.2), `(C₃)` (§2.4), `(U)` | ≈1,000 + the lemma |
| **W3** | the wall: `(C₁)`'s exponentiation chain (§2.3) | the chain, §2.3 |
| **W4** | the count at `X_H` (§3.2); §4's three gaps; the torsion dual (§3.1); delete the mouth's two hypotheses | new, small, plus §4 |

The reserve shrinks in W4, it does not grow: the interface's `(C₀)`, `(C₁)` and the mouth's two
hypotheses are removed and the rows are stated where they are proved.

The arithmetic layer — `(T)`, `(D)`, `(F)`, `(C)`, the Tate module, the Weil pairing — is AJ1 §2 W3
and is not touched here; the general criterion above is exactly what that layer consumes.

## 7. Risks, and the scout

**7.1 The fibre lemma's assembly** is where §2.2's estimate can slip: the limits at `t = 0, ∞` need
the place dictionary's order law at the zeros and poles of the function, and the pin's cusp
hypothesis is what keeps the fibre off the cusps. The residue step is the other soft spot: the pin
calls a bespoke cusp-form-with-prescribed-residues row where the port has the general residue
theorem, and that re-expression must be checked, not assumed. If the limit is unavailable, the
fallback is the lemma for a *finite* set of levels `t` — all `(C₀)` needs — rather than an `∀ᶠ`
statement.

**7.2 The exponentiation chain** (§2.3) is the wall and the only genuinely unknown cost. The
blueprint is 2,453 raw lines; the port's `LogBranchAndPrimitiveRoot.lean` and residue layer may bring
it in under that, but this is the one place where a scout is worth more than an estimate.

**7.3 Instances and hearts at `X_H`** — the MM1 lesson: bind the `Algebra.IsAlgebraic` witness
(`haveI := Algebra.IsAlgebraic.of_finite _ _`) rather than raising the cap. This is where the general
rows at `F = X_H` and A's vocabulary meet, so it is also where §5.3's instance must be in scope.

**The scout** (`tmp/`, git-ignored, one session): (1) write the fibre lemma of §2.2 in the port's
vocabulary — `ramification` for the local data, the ported closed-chain lemma, the ported
circle-integral rows — and count what it takes; (2) state `(C₃)` and attempt the frame argument with
`addSubgroupClosure_range_periodAlongOf_eq_top` as the template. Report both counts before W1 is
committed.

## 8. Reproduce

```bash
cd tools/deps
python3 frontier.py --target AlgebraicCurve.abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal --top 6
python3 frontier.py --target AlgebraicCurve.Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice --top 6
python3 frontier.py --target AlgebraicCurve.exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice --top 6
python3 frontier.py --target ModularCurve.genusFF_xHFunctionFieldBar_le_finrank_cuspForm_gammaH_two --top 6
# the mouth's cone (41 sorries, 747 modules): a four-line import walk from Reserve.AbelJacobi.Mouth
```

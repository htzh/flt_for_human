# WORKORDER AJ2 — `C*` on the B side, and with it the modular mouth

**Status: scope decision, 2026-12-06; consistency pass, 2026-12-06.** This decides what remains
between the port and a `sorry`-free [`Mouth.lean`](../../Reserve/AbelJacobi/Mouth.lean), states the
route in one sentence, and prices it on the port's own assets. It supersedes
[WORKORDER-AJ1](WORKORDER-AJ1-uniformization-closeout.md) §2 W5 and W6 **for the two `C` rows**:
AJ1 closed them by transporting between two spellings along a bridge, and neither the bridge nor the
`Φ` that would carry it can be built in practice, so this order assumes neither and closes the two
rows where they live. It keeps AJ1 §3's deletion of A's engine as a route to the criterion and
extends it (§6, where W4's one exception is recorded), and replaces the "what remains owed" reading
of [PROPOSAL-modular-mouth-without-bridge](PROPOSAL-modular-mouth-without-bridge.md) §5 item 3.
Companions: [PRUNABLE-complex-analytic](PRUNABLE-complex-analytic.md),
[TOPIC-abel-jacobi-port-structure](../TOPIC-abel-jacobi-port-structure.md) §12,
[aj/PLAN-W3-honest-integral](../aj/PLAN-W3-honest-integral.md) §3 (how a scout reports),
[aj/TOPIC-translation-a-b](../aj/TOPIC-translation-a-b.md) §2 (the identifications a merged theory
would need — none of them is available here). Pin `anthropics/fermats-last-theorem@aa2d8b3`.
The standard is [refactor.md](../refactor.md).

## 0. The decision

1. **`C*` means `(C₀)` and `(C₁)` at `X_H`, and nothing else.** They are exactly the two
   hypotheses `Mouth.exists_abelJacobi_bijective` still carries. `(C₂)` and `(U)` are *not*
   hypotheses of the mouth and are not needed as rows: surjectivity is proved in the mouth from the
   ported `addSubgroupClosure_range_periodAlongOf_eq_top`, well-definedness needs only `(C₀)`,
   injectivity only `(C₁)` (Mouth's `periodSum_sub_mem_periodLattice_of_decomp` is the only
   consumer of `hC0`; `hC1` occurs once, in `hzero`). `(C₃)` is not a hypothesis either, but the
   route that removes `hC1` needs it (§3.1), so it is in scope.
2. **There is no bridge and no dictionary, and this order assumes neither.** The mouth's rows live
   in the `periodSum`/`ΛH` spelling on `ℍ`; `(C₀)`/`(C₁)` in their general form live in the curve's
   `abelJacobi`/`periodLattice` spelling, and the port has no map from one to the other — not at
   value level, not at lattice level (PROPOSAL §1) — nor does this order build one. A `Γ_H`
   differential dictionary would need a pullback normalisation with no precedent in the port, and a
   lattice identification whose missing half says the deck group generates `H₁ (X_H)`. AJ1's W5
   stopped on the first of those and W6 depends on W5, so the route is dead, not deferred. Nothing
   is transported here: `hC0` is closed where it lives, by A's row at `X_H` (§7.1, W4), and `hC1`
   is removed outright by the torsion dual (§3.1).
3. **The route is the B side.** The statements are the pin's *general* Abel–Jacobi rows
   `AlgebraicCurve.abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal` and
   `AlgebraicCurve.Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice`, and their
   proofs are written against the port's own integral — `IsPrimitiveAlong`, `pathIntegral` as
   the port states it, and the landed honest-integral layer
   `Analysis/Complex/{Dbar,Pompeiu,MeromorphicResidue,CircleIntegralResidue}` — **not** against
   the pin's `pathIntegral`-by-choice proofs. The checker keeps the pin's statements; the
   proofs are ours (refactor.md, "Proof Practice").
4. **A's engine is out of scope and stays deleted as a route to the criterion**: the third-kind
   form on `ℍ`, the exponentiation-with-multiplier, the `Petersson`/`dbar` period chain, the
   residue-sum and Abel-necessity rows. The 29 402 raw pin lines (5 254 + 24 148) that cone
   carries (§2) are the price of the route *not* taken. That they are no longer the price of the
   mouth is the whole content of the PROPOSAL, and this order is where the port collects it. W4's
   A row is the one exception — a *single* row, whose cone nonetheless contains five of the deleted
   rows — and §6 records it.
5. **Injectivity is not a transport.** `(C₀)` alone gives a *surjection*, and both sides have
   `#X[n] = n^{2g}` for every `n`, so the profinite torsion dual turns that surjection into an
   isomorphism (§3.1) — no dictionary, no `FirstKind`, no segment identity. What the argument needs
   is the count at `X_H` (B's `(C₀)`,`(C₁)`,`(C₃)`, §3.2), one new statement — the dimension
   equality `finrank ℂ (CuspForm Γ_H 2) = genus ℂ (X_H)`, whose hard half has since landed
   (§3.4) — and `(C₀)` itself, which A's row supplies at a measured 6 772 raw lines (§7.1).

## 1. What the mouth still assumes

```lean
hC0 : ∀ c : ℍ →₀ ℤ, Divisor.IsPrincipal (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) →
        periodSum c ∈ ΛH M H
hC1 : ∀ c : ℍ →₀ ℤ, Divisor.degree (Finsupp.mapDomain D.pt c) = 0 →
        periodSum c ∈ ΛH M H → Divisor.IsPrincipal (Finsupp.mapDomain D.pt c)
```

Two warnings about what these are, because both have misled a reader before.

*They are not the interface's general rows, and nothing here equates the two.* The general `(C₀)`,
`(C₁)` of `Uniformization.lean` §2 live in the curve's spelling — `abelJacobi P₀ (divisorOf f hf) ∈
periodLattice F` — one level down from these. No map between the spellings exists (§0.2), so this
order never tries to derive one from the other: §2 buys the general rows for the cardinality (§3.2),
and the mouth's rows are closed separately (`hC0` by A's row, `hC1` by the torsion dual).

*They are not new statements, only unproved ones.* `hC0` is A's row
`ModularCurve.ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal`
verbatim once `periodSum`/`segAt`/`ΛH` are unfolded (§7.1), and `hC1`'s content is what §3.1
replaces.

The mouth is *not* sorry-free in practice, and the reason is the import, not the proofs: it
imports `Reserve.AbelJacobi.Uniformization`, whose cone carries 41 `sorry` lines, 37 of them in
`Uniformization` and four outside it (`CellDissection.PeriodsResidues`, `RegularProlongationRetraction`,
`Defs.QExpReductionModL`, `Defs.QExpandCharP`), all dragged in by `Uniformization`'s own
imports. Measured: 41 `sorry` lines in the mouth's cone, 747 modules.

## 2. The B-side set, measured

The price of the B side is not the pin's A-side cone. `frontier` prices both, and the two
differ by a factor of five. These are the *general* rows of §0.3; their job here is §3.2's
cardinality at `X_H` (instantiated, not transported) together with W5's consumers:

| rows (pin) | raw pin lines | port state |
|---|---:|---|
| `AlgebraicCurve.abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal` | 245 | **to write** — the pilot |
| `AlgebraicCurve.eventually_abelJacobiDiv_fibre_sub_mem_pathPeriodLattice` | 1 115 | to write |
| `AlgebraicCurve.exists_ball_abelJacobiVec_sub_sub_mem_pathPeriodLattice` | 599 | to write |
| `AlgebraicCurve.sum_fibre_evalAt_eq_zero_of_smul_D_mem_regularDifferentials` | 323 | to write |
| `Complex.circleIntegral_mul_deriv_div_sub_eq_sum_analyticOrderNatAt` | 156 | to write; the engine is the ported `hasDerivAt_circleIntegral_mul_deriv_div_sub` |
| **`(C₀)` subtotal** | **2 438**, 5 nodes | |
| `AlgebraicCurve.Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice` | 193 | **to write** — the pilot |
| `AlgebraicCurve.Divisor.isPrincipal_of_forall_pathIntegral_eq_two_pi_I_mul` | 82 | to write; a 25-line assembly over the row below |
| `AlgebraicCurve.exists_meromorphicOrderAt_eq_of_forall_pathIntegral_eq_two_pi_I_mul` | 1 129 | to write |
| `AlgebraicCurve.isPrimitiveAlong_comp_extChartAt_of_hasDerivAt_readDifferential` | 553 | to write; the `IsPrimitiveAlong` chain rule |
| `AlgebraicCurve.exists_eventuallyEq_evalAt_of_meromorphicAt` | 771 | to write; analytic ⟹ algebraic |
| two `Manifold` rows of the same cone | 551 | to write |
| `AlgebraicCurve.exists_regular_pathIntegral_sub_eq_of_abelJacobiDiv_mem_pathPeriodLattice` | 677 | **already here** as `AlgebraicCurve.exists_regular_sub_period_mem_two_pi_I_mul` (basis-free form, `AbelJacobi/Normalization.lean:470`), but not yet registered |
| **`(C₁)` subtotal** | **3 279**, 7 nodes to write (the 677-row is the eighth) | |
| **`(C₀)` + `(C₁)`** | **5 717**, 12 nodes to write (13 counting the 677-row) | |
| `(C₃)`, `AlgebraicCurve.exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice` | 871 | 1 node, everything below it ported; **required** by the counting route (§3.1) |

The `(C₁)` subtotal excludes the 677-row because `Uniformization.exists_regular_sub_period_mem_two_pi_I_mul`
*proves* it (by delegation to `Normalization.lean`); what is missing is the registry entry, since
`Interface.lean`'s `pin_exists_regular_pathIntegral_sub_eq` still has a `sorry` body. Until that is
repointed, §8's commands print 6 394 for the pair instead of 5 717 — a bookkeeping task for W2, not
a port.

What sits *underneath* those rows is already the port's: the cone of the `(C₀)` row is 45 293
raw pin lines of which 42 855 are ported, and of the `(C₁)` row 118 739 of which 114 783. That
is why the demand is 5 717 and not 164 000 — the surface, the path calculus, the frame, the
normalization and the third-kind existence are the B side the port already has.

For comparison, the criterion *at* `X_H` on A's side costs 5 254 for the engine row
`abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer` and 24 148 for the
converse `ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH`; the
*statement* of `(C₀)` in the port's own vocabulary is a third row,
`ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal`, at 16 nodes /
6 772 (§7.1), and its cone contains the 5 254 one. AJ1 W1 priced its criterion rows "unknown"; the
measurement says the criterion is the *cheap* part of the whole subject, and that the normalization,
which AJ1 W1 row 4 needed, is already in.

Two consequences for how the work is done, not what it costs:

* the pin's rows are **statements** — the port's proof of `(C₁)` is the exponential of a
  third-kind form, and the two rows above it say exactly the two things that have to be
  computed: the primitive-difference chain rule (`isPrimitiveAlong_comp_extChartAt_…`) and the
  analytic-to-algebraic step (`exists_eventuallyEq_evalAt_of_meromorphicAt`). Both are written
  here against the port's `IsPrimitiveAlong` and the ported residue layer, which is why the
  pin's 1 900 lines for them are an upper bound, not an estimate;
* the pilot is the 245-line row, not the 1 129-line one: if
  `abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal` writes at ~250 port lines against the
  port's integral, the rest of the table is trustworthy; if it needs the pin's proof verbatim,
  the route is A's and this order is wrong. **Do W1 before committing W2.**

## 3. Closing `hC1` without a bridge: the torsion dual

There is no dictionary, so `hC1` is not moved anywhere: it is removed. `(C₀)` alone already builds a
*surjective* homomorphism — in `Mouth.exists_abelJacobi_bijective` the two `let` blocks and `hker`
use only `hC0`, surjectivity uses only `hC0` plus the ported
`addSubgroupClosure_range_periodAlongOf_eq_top`, and `hC1` occurs once, in `hzero`, which is
injectivity. So the mouth is "surjective, from `(C₀)`" plus "injective, from something else", and
the something else is a counting argument on the two tori.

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

Hence `T A ≅ T B`, so `T K = 0`, so `K = 0`. **Injectivity, with no dictionary, no `FirstKind`, no
`H₁`, no segment identity.**

Two inputs, and neither is a transport:

1. `#Pic0[n] = n ^ (2 * genus)` at `X_H` — free after W1: B's `(C₀)`, `(C₁)` **and `(C₃)`** at
   `F = X_H` give `(U)`, and `(U)` gives the count. `(C₃)` is therefore **required** on this
   route, not optional: 871 raw pin lines, one node, everything below it ported. Nothing of this
   is A-side, and instantiating a general row at `F = X_H` is not a transport;
2. the kernel is **finite**, i.e. `dim B = dim A`, i.e.
   `finrank ℤ ΛH = 2 * genus ℂ (X_H)`. Since `finrank ℤ ΛH = 2 * finrank ℂ (SH)` (a lattice in
   `Dual (SH)`; ported in `Period/PeriodLatticeBasis.lean`), this is the **dimension equality
   `finrank ℂ (CuspForm Γ_H 2) = genus ℂ (X_H)`** — a statement about `SH` and the genus alone.

**3.2 What the count costs, and what it forces.** `#Pic0[n] = n ^ (2 * genus)` has exactly two
sources in the pin, and the cheap one is B's:

* **B's `(U)` at `X_H`** — `(C₀)` 2 438 + `(C₁)` 3 279 + `(C₃)` 871 = **6 588** raw, and the
  cones under them are 95 % ported (45 293/42 855, 118 739/114 783). This is the source, and it
  **needs B's `(C₀)`, hence the B-side fibre row** `eventually_abelJacobiDiv_fibre_sub_mem_pathPeriodLattice`
  (1 115). A's `eventually_abelFibreSumOf_…` does *not* substitute: A's feeds A's `(C₀)` and so
  hC0, B's feeds B's `(C₀)` and so the cardinality. One theorem, two consumers — this is the
  duplication the counting route has to pay for;
* **the pin's own A-side count** `ModularCurve.natCard_torsion_pic0_xHFunctionFieldBar_eq_pow_two_mul_genusFF`
  — 142 raw lines at ℚ̄, imports only `Def_ModularCurve_XH` and `Def_AlgebraicCurve_Repartitions`,
  and *no* Abel–Jacobi. But its cone is **553 nodes / 136 113 raw lines**: it is the Čech
  cohomology / Jacobian-of-a-curve route (`TwoChartCech`, `ProjSpaceCech`, `GoodReductionJacobian`,
  `IsRegularLocalRing`), 20× dearer than B's `(U)`. Measured, not guessed.

So the price of the mouth is A's `(C₀)` row + **B's whole criterion** + the dimension equality; the
counting does not remove the B-side fibre row, it *requires* it.

**3.3 The dimension equality is not free — measured.** Its two halves:

* `genusFF ≤ finrank ℂ (CuspForm Γ_H 2)` — one node,
  `Theorems/Thm_ModularCurve_genusFF_xHFunctionFieldBar_le_finrank_cuspForm_gammaH_two.lean`
  (`S_` 399), proved by linear independence of `qExpL ∘ f` over a basis of
  `regularDifferentials`, i.e. an injection `Ω¹_reg ↪ S₂`;
* `finrank ℂ (CuspForm Γ_H 2) ≤ genus` — **absent from the pin** at `Γ_H` in every form it states.
  The nearest pinned row is the *integral* (ℤ q-expansion) `ℚ`-version
  `CuspForm.exists_kaehlerDifferential_diffQExp_eq_ofPowerSeries_and_forall_valuationSubring_of_isIntegralQExp`
  (`S_` 519; measured today at 10 nodes / 1 448, against 13 / 2 365 in the earlier pass — the
  number moves as the cone below it lands), which produces
  `η ∈ Ω[qExpFunctionFieldC ℚ Γ_H⁄ℚ]` regular at every valuation subring from an
  `IsIntegralQExp` form. Its conclusion is `ℚ`-level; the mouth needs `ℂ`.

Price of the bound, measured: **419 raw of transcription** — a `ℂ`-basis of `S_k (Γ_H)` with
*rational* q-coefficients (`CuspForm.exists_basis_gammaH_qCoeff_mem_range_ratCast`, `S_` 347, 45
of 46 cone nodes ported; this settles the rational-coefficient question that could have sunk the
cheap route) and `diffQExp` injectivity at `Γ_H` (`S_` 72, all below ported) — **plus one genuine
gap**: a `ℂ` (or `ℚ̄`) `Γ_H` regularity step. That gap was priced at ≈1 500–2 500 written and a
total of ≈2 000–3 000; it has since landed for less (§3.4), so the old total no longer applies.

One trap found while pricing this: `isIntegral_and_isIntegral_of_smul_D_mem_regularDifferentials_qExpFunctionFieldC`
(`X1/IntegralityDifferential.lean:282`) is a **pole-bound/integrality** result — it concludes that
`x ^ 6 · j ^ 4 · (j - 1728) ^ 3` is integral over `ℚ[j]` — not a regularity criterion. The
regularity step has to come from elsewhere.

The decisive, cheap question — one file read, not a port — was whether the pinned `ℚ` proof
(`P2M/Sol/S_CuspForm_exists_kaehlerDifferential_…_isIntegralQExp.lean`, 519 lines) is
*coefficient-agnostic*: its proof already performs a `ℚ → ℚ̄` base change internally, so
replacing `ℚ` by `ℂ`/`ℚ̄` and dropping `IsIntegralQExp` is a substitution. **It is**: the `ℚ̄` step
is in the tree as a 542-line module against the pin's 583 (§3.4), so this route landed at the
transcription price rather than doubling.

**3.4 Landing record, 2026-12-06.** The `ℚ̄` regularity step is **in the tree**:
`FLTForHuman/ModularCurve/Period/CuspFormDifferentialGammaH.lean` (542 lines),
`ModularCurve.smul_D_mem_regularDifferentials_qExpFunctionFieldC_algebraicClosure_of_mul_thetaL_jqModC_eq`
plus its engine (`exists_reg_F1`, `finite_incl`, `qE_injective`), no `sorry`, axioms
`[propext, Classical.choice, Quot.sound]`, targeted build green, `spec-pin:` wired to its two pin
files (`S_` 583). It supplies the `ℚ̄`-regular differential of an *integer*-`q`-coefficient cusp
form.

One level up, the dimension reduction is landed too: `CuspFormRegularDifferentials.lean` (213
lines) gives `genus = genusFF` at `X_H` over `ℂ` and over `ℚ̄`, `finrank ℚ̄ regularDifferentials =
genusFF`, and
`finrank ℂ S₂ ≤ finrank ℚ̄ regularDifferentials ⟹ finrank ℂ S₂ ≤ genus ℂ (X_H)`
(`finrank_cuspForm_le_genus_of_finrank_regularDifferentials_bar` — which takes that bound as a
*hypothesis*), plus the numerator row `exists_mul_thetaL_eq_of_qCoeff_intCast`. The mouth imports
neither module.

Three gaps remain before the bound `finrank ℂ (CuspForm Γ_H 2) ≤ genus ℂ (X_H)` can be stated, and
none is a transcription:

* the rational basis row (`CuspForm.exists_basis_gammaH_qCoeff_mem_range_ratCast`, `S_` 347) is not
  landed. Its port is mechanical but the trace API fights: `coe_trC` needs `R q`'s implicits
  threaded by hand, `SlashAction.sum_slash` / `ModularForm.SL_smul_slash` do not fire as in the
  pin, and `coe_trC_sum_smul` times out at `whnf`. The next worker should budget a debugging
  session, not a transcription;
* **more importantly**, the basis row does not connect: it gives a `ℂ`-basis with *rational*
  `q`-coefficients, while the two rows that consume cusp forms — the `ℚ̄` regularity step and the
  numerator row — are stated with `a : ℕ → ℤ`. A rational-coefficient form needs a *common
  denominator* to enter them, and none is guaranteed. So one design decision is owed: either
  (i) generalise both `ℕ → ℤ` rows to `ℕ → ℚ` (mechanical: the pin's proof only uses `a n` through
  `(a n : ℚbar)` and `ι₀ (a n)`), or (ii) prove that the rational basis can be chosen with
  *integer* coefficients (a stronger statement than the basis row). Option (i) is the cheap one and
  would feed the numerator row directly; it is the first thing to do next;
* the dimension count itself — that the images of the basis span, hence that the hypothesis of
  `finrank_cuspForm_le_genus_of_finrank_regularDifferentials_bar` is met — which is assembly over
  the landed rows, not new mathematics.

## 4. Mouth hygiene — first, and independent of §2/§3

**4.1 The three duplicates.** Mouth re-proves three rows its own import already has:
`periodSum` is `HeckeAbelJacobiH.aj` (both are `Finsupp.liftAddHom` of the same family
`HeckeStability.Φ = periodAlongOf Γ I ·`); `isCurveOver_XH` is `HeckeAbelJacobiH.isCurveOver_xH`;
`degree_mapDomain_pt` is `HeckeAbelJacobiH.degree_mapDomain_pt`. Delete the copies, refactor.md
one home. A fourth mouth row, `periodAlongOf_endpoints`, is not a duplicate but a three-line
consequence of the public `periodAlongOf_eq_sub` — inline it at its one call site or leave it
as the one home for endpoint additivity.

**4.2 The import cut.** Measured: Mouth takes exactly three declarations from `Uniformization` —
`XH`, `SH`, `ΛH` (a fourth hit, `divisor`, is the `Correspondence` field). The three are
one-line abbreviations of port data (`↥(laurentBaseChange ℂ (xHFunctionField M H))`,
`CuspForm (GammaH M H) 2`, `periodLatticeOf (GammaH M H)`). Give them a port home and Mouth
stops importing the sorried interface; that alone removes all 41 `sorry` lines from Mouth's
cone, including the four unrelated modules.

**4.3 The instance.** `IsFunctionField ℂ (XH M H)` is *proved* but not an instance: the landed glue
has it as `ModularCurve.isFunctionField_XH`, one term from
`HeckeAbelJacobiH.exists_transcendental_xH` (§9), in a module the mouth does not import.
`Mouth.exists_jH_fin`'s second and fourth conjuncts give the same class inside the mouth in three
lines (the class has one field, `∃ x, Transcendental ℂ x ∧ FiniteDimensional ℂ[x] F`), which is why
the row reads as trivial: it is the *home*, not the proof, that W0 owes. It is the gate to the
whole B side at `X_H` — the surface, `Place`, `FirstKind`, `abelJacobi`, `periodLattice`,
`exists_isThirdKind`, the normalization. It lands first.

## 5. Waves

Order is dependency order; each wave ends green on a targeted build plus its axioms probe.

| wave | content | size |
|---|---|---|
| **W0** | §4.1 dedup, §4.2 vocabulary + import cut, §4.3 instance | small; unblocks the rest and makes the cone sorry-free |
| **W1** | `(C₀)` B-side: the pilot row, the fibre row, the ball row, the residue-sum row, the circle-integral engine (§2), and `(C₃)` (871, needed for the count) | 2 438 + 871 raw |
| **W2** | `(C₁)` B-side: the two `IsPrimitiveAlong` rows, the analytic-to-algebraic row, the 82-line assembly, the 193-line row; plus the `Interface` registration of the 677-line row (§2) | 3 279 raw |
| **W3** | the mouth's injectivity from the torsion dual (§3.1); the count at `X_H` (§3.2); the dimension equality `finrank ℂ (SH) = genus ℂ (X_H)` (§3.3), i.e. §3.4's three remaining gaps | the counting lemma is the only new statement; the rest is assembly over the landed glue |
| **W4** | delete the mouth's two hypotheses and the interface's two rows; `(C₀)` at `X_H` from A's row (§7.1) — the one place §6's deletion does not reach | 6 772 as in §7.1 |
| **W5** | `(U)` for the interface's own consumers (the mouth's route derives the count at `X_H` without stating the general row) | ~145 |

The reserve shrinks in W4, it does not grow: the two rows' `sorry`s are removed from
`Uniformization.lean` and the rows are stated where they are proved.

## 6. Out of scope

* AJ1 §3's four A-engine rows stay deleted — `exists_slashInvariant_residue_eq`,
  `exists_meromorphic_mul_eq_of_thirdKind`, `exists_cuspForm_mul_exp_periodOf_eq_one`,
  `exists_realizeOf_eventuallyEq_of_meromorphic` — and the list is extended by the rows those
  four drag: the residue-sum chain (`UpperHalfPlane.sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant`,
  `…exists_residue_cuspForm_div_sub`, `…levelOne_sum_residue_div_card_stabilizer_eq_zero`), the
  winding/local-model chain, `exists_tendsto_realizeOf_smul_of_forall_ord_eq_zero`, the
  `Petersson`/`edgeIntegral` chain and `abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer`.
  **This is the list the B-side route avoids, and it is not a constraint on W4**: A's `(C₀)` row
  (§7.1) has a 16-node cone that *contains* five of the rows above — the three residue rows
  (2 162), `exists_tendsto_realizeOf_smul_of_forall_ord_eq_zero` (1 073) and
  `abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer` (415), ≈3 650 of its
  6 772 raw lines. A worker who reads this list as forbidding A's row will not find a proof of it.
  A header-only `Reserve/AbelJacobi/AEngineDropped.lean` recording their `spec-pin:` lines so
  `frontier.py` stops proposing them (the convention of
  `Reserve/ModularForms/HeckeCosetDecompositionDropped.lean`) is **owed and not yet in the tree**.
* **any transport between the two spellings.** The
  `periodSum`/`ΛH` side of the mouth and the `abelJacobi`/`periodLattice` side of the curve are not
  connected in the port, and this order does not try: no `Γ_H` differential dictionary, no `Φ`, no
  segment identity, no `LoopPeriods`. Nothing in the tree proves one either: the `Reserve` rows that
  assume it (`Bridge.lean`, `CriterionAtXH.lean`, `Uniformization.lean` §7) are conditional on an
  unproved dictionary, are **not** on any wave, and are not a starting point for a later worker —
  §3.1 needs none of them, and the two mouth rows are closed in the mouth's own vocabulary (§7.1,
  §3.1).
* generic `abelJacobi_correspondence` and the four operator clauses: the Hecke clause is
  proved at divisor level by MM1, the diamond and conjugation clauses are not on the mouth's
  path, and nothing here touches either.
* `(T)`, `(D)`, `(F)`, `(C)`, the Tate rows, the Weil pairing: `PLAN-W3` and AJ1's W3.
* the `pathIntegral` redefinition of `PLAN-W3` §4 (D1). The rows here are stated with the
  port's `pathIntegral` and proved through `IsPrimitiveAlong`; the redefinition is neither
  needed nor blocked on.

## 7. Risks, and the `(C₀)` row

**7.1 The `(C₀)` row, and the duplication it carries.**
`ModularCurve.ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal`
solves `(C₀)` at `X_H` outright: its statement is the mouth's `hC0` verbatim in the
`periodSum`/`ΛH` spelling, in the pin's own A vocabulary, with no `Φ`, no lattice identification and
no `Path`. Measured demand: **16 nodes / 6 772 raw lines**, of which the headline `S_` file is 313.
It is a transcription of a pin proof, and that is the whole risk. The alternative — re-deriving the
row from the ported residue layer with A's engine row
`abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer` (12 nodes / 5 254) as the
blueprint — both reverses §0.4's deletion and does not close the row by itself, since that engine row
is a *premise* of A's and not a substitute for it. So transcription is the route §6 leaves open, and
its price is the price of the cone below.

Three overlaps, one of them material — and two more rows that the deletion list of §6 claims:

* `ModularCurve.periodAlongOf_smul_sub_periodAlongOf_eq_periodOf` (98) is **byte-identical**
  to the port's `HeckeStability.Φ_smul_sub_Φ`; free, do not port;
* `ModularCurve.eventually_abelFibreSumOf_sub_mem_periodLatticeOf` (1 547) is **the same
  theorem as the B-side `AlgebraicCurve.eventually_abelJacobiDiv_fibre_sub_mem_pathPeriodLattice`
  (1 115)** that W1 needs: in both, for `x` with fibres `Z t = max (ord (x - t), 0)`, the map
  `t ↦ AJ (Z t)` is locally constant modulo the lattice — A's in `abelFibreSumOf` /
  `periodLatticeOf` on `ℍ`, B's in `abelJacobiDiv` / `pathPeriodLattice` on the place space.
  Porting both is two proofs of one theorem about one curve, which refactor.md forbids; the B-side
  copy is the one to keep, because the cardinality needs it anyway (§3.2);
* the residue rows (`sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant` 435,
  `exists_residue_cuspForm_div_sub` 344,
  `levelOne_sum_residue_div_card_stabilizer_eq_zero` 1 383) are the `ℍ`/fundamental-domain
  (orbifold) form of the residue theorem. The port's `Analysis/Complex/{MeromorphicResidue,
  Pompeiu,CircleIntegralResidue}` is the domain form; these statements carry
  `card_stabilizer`, so they are new statements over shared technology, not duplicates;
* two more rows of the cone are on §6's deletion list rather than overlapping anything:
  `exists_tendsto_realizeOf_smul_of_forall_ord_eq_zero` (1 073) and
  `abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer` — 415 of the cone's
  demanded lines, and a 4 739-line silo of its own. They come back with this row; §6 records why
  that is not a contradiction.

So the mouth's price is A's `(C₀)` row (6 772) + B's whole criterion, bought for the cardinality
(6 588) + the dimension equality (§3.3) — and the only thing the B side contributes to `hC0` is
nothing at all: `hC0` never sees `abelJacobi` or `periodLattice`.

**7.2 Instances and hearts at `X_H`** — the MM1 lesson: bind the `Algebra.IsAlgebraic` witness
(`haveI := Algebra.IsAlgebraic.of_finite _ _`) rather than raising the cap. This is where the B rows
at `F = X_H` and A's row meet the same `XH` vocabulary, so it is also where the §4.3 instance has to
be in scope.

**The scout** (`tmp/`, git-ignored, one session): write
`abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal` against `IsPrimitiveAlong` and count the lines
it still needs — this is the pilot, and it decides W1 (§2). Report that count before W1 is
committed.

## 8. Reproduce

```bash
cd tools/deps
python3 frontier.py --target AlgebraicCurve.abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal --top 12
python3 frontier.py --target AlgebraicCurve.Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice --top 12
python3 frontier.py --target AlgebraicCurve.exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice --top 12
# A's row for (C₀), the row §7.1 prices and W4 buys:
python3 frontier.py --target ModularCurve.ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal
# the A-side engine and converse rows, for §2's comparison only:
python3 frontier.py --target ModularCurve.abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer
python3 frontier.py --target ModularCurve.ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH
# the dimension equality's two rows, for §3.3/§3.4:
python3 frontier.py --target ModularCurve.genusFF_xHFunctionFieldBar_le_finrank_cuspForm_gammaH_two
python3 frontier.py --target CuspForm.exists_basis_gammaH_qCoeff_mem_range_ratCast
# the mouth's cone (41 sorries, 747 modules): a four-line import walk from Reserve.AbelJacobi.Mouth
```

## 9. Landed, and the standards pass

Two modules exist as of 2026-12-06; the glue imports the regularity module, nothing else imports
either, and the mouth itself is unchanged and imports neither.

| module | lines | content |
|---|---:|---|
| `FLTForHuman/ModularCurve/Period/CuspFormDifferentialGammaH.lean` | 542 | the pinned `ℚ̄` regularity row `smul_D_mem_regularDifferentials_qExpFunctionFieldC_algebraicClosure_of_mul_thetaL_jqModC_eq` (`S_` 583), transcribed (a pin node, `spec-pin:` wired) |
| `FLTForHuman/ModularCurve/Period/CuspFormRegularDifferentials.lean` | 213 | port-side glue: `IsFunctionField` at `X_H`/`ℚ̄`, `genus = genusFF` at both, `finrank regularDifferentials ℚ̄ = genusFF`, the reduction `finrank ℂ S₂ ≤ finrank ℚ̄ regularDifferentials` ⟹ `≤ genus ℂ (X_H)`, and the `ℤ`-coefficient numerator row `exists_mul_thetaL_eq_of_qCoeff_intCast` |

Axioms on the five headline rows: `[propext, Classical.choice, Quot.sound]`. Targeted builds
20 s and 14 s, no warnings from either module, no `sorry`.

The standards pass ([instructions.md](../instructions.md)) found and fixed five things, and left
one open:

1. **`spec-pin`** was missing on the ported node; wired to its two pin files. The glue module is
   port-side and carries none, as it should.
2. **One dead declaration**: the pin's headline was declared twice, once inside the working
   namespace and once as the public row; the inner copy had no consumer and is deleted.
3. **One cross-module duplicate**: `thetaL_eq_qEuler` was proved in both modules — an 11-line
   argument in the glue, and the two-line `OmegaGammaHCharZeroProof.thetaL_eq_qEuler` in the
   regularity module. The regularity module's is the pin's and is the home; the glue's copy is
   deleted and now calls it, and `dedup.py` reports 0 clusters.
4. **An instance-search defect, fixed rather than capped**: two `CharZero` instances were
   obtained through `FaithfulSMul.algebraMap_injective`, whose search does not terminate in
   `20000` heartbeats; `inferInstance` finds them instantly. With that, the module's bounds drop
   from `maxHeartbeats 8000000` / `synthInstance.maxHeartbeats 1600000` to `400000` / `100000`
   (20× and 16×). The residual bound is instance search, not proof search, and the header says so.
   One `whnf` step still needs 2× the port's standard cap.
5. **Two warnings** from `linter.unusedSectionVars` were fixed with `omit [NeZero M] in` rather
   than by muting the linter; the `haveI` style switch stays, as in `HeckeAbelJacobi`, because the
   ported blocks are the pin's.

**Statement fidelity.** `spec/check_port.py --force` on the ported node:
**41 ok / 0 mismatch / 0 missing / 1 own**. Two fixes were needed to get there: the public
headline's `hΓ₁` now uses the pin's spelling (`CongruenceSubgroup.Gamma1 M ≤ Γ`, the same term as
the port's `Gamma1 M`), and the one deliberate divergence — `finite_incl` drops the pin's four
proof-step premises (`j`, `x₁`, `hjx`, `hfd`), which the port's proof does not use — is registered
in `spec/decl_markers.tsv` as `own:`. The glue module carries no `spec-pin:` and the checker reports
it tier 3; that is its correct status, since it is port-side mathematics. The statement corpus was
stale/absent and was rebuilt (34 s, 60 478 files, 718 874 declarations, pin `aa2d8b3`).

One caveat on the dedup report: its remaining cluster pairs the two `genus` lemmas under the shape
`⊢ haveI`, which is a normalisation artefact of the `haveI := …` prefix — the two are stated over
different fields and are not duplicates.

`move_dead.py` reports **0 declarations** for both new modules *and* for the landed
`HeckeAbelJacobi.lean`, so it is not an instrument on this module family; dead-code screening was
done with `dedup.py` plus a read, which is how the duplicate headline was found.

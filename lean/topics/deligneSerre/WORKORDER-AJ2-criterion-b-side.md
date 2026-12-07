# WORKORDER AJ2 — `C*` on the B side, and with it the modular mouth

**Status: scope decision, 2026-12-06.** This decides what remains between the port and a
`sorry`-free [`Mouth.lean`](../../Reserve/AbelJacobi/Mouth.lean), states the route in one
sentence, and prices it on the port's own assets. It supersedes
[WORKORDER-AJ1](WORKORDER-AJ1-uniformization-closeout.md) §2 W5 and W6 **for the two `C` rows**
(AJ1's transport through the bridge no longer exists), keeps AJ1 §3's deletion of A's engine and
extends it (§6), and replaces the "what remains owed" reading of
[PROPOSAL-modular-mouth-without-bridge](PROPOSAL-modular-mouth-without-bridge.md) §5 item 3.
Companions: [PRUNABLE-complex-analytic](PRUNABLE-complex-analytic.md),
[TOPIC-abel-jacobi-port-structure](../TOPIC-abel-jacobi-port-structure.md) §12,
[aj/PLAN-W3-honest-integral](../aj/PLAN-W3-honest-integral.md) §3 (the pilot),
[aj/TOPIC-translation-a-b](../aj/TOPIC-translation-a-b.md) §2. Pin `anthropics/fermats-last-theorem@aa2d8b3`.
The standard is [refactor.md](../refactor.md).

## 0. The decision

1. **`C*` means `(C₀)` and `(C₁)` at `X_H`, and nothing else.** They are exactly the two
   hypotheses `Mouth.exists_abelJacobi_bijective` still carries. `(C₂)`, `(C₃)` and `(U)` are
   *not* on the mouth's path: surjectivity is proved in the mouth from the ported
   `addSubgroupClosure_range_periodAlongOf_eq_top`, well-definedness needs only `(C₀)`,
   injectivity only `(C₁)` (Mouth's `periodSum_sub_mem_periodLattice_of_decomp` is the only
   consumer of `hC0`; `hC1` occurs once).
2. **They are closed once, at an arbitrary curve** — the interface's own `(C₀)`, `(C₁)` — and
   then transported to `X_H` through the `Γ_H` dictionary. Nothing is proved about `X_H`
   directly; the mouth's two rows become corollaries (§3).
3. **The route is the B side.** The statements are the pin's *general* Abel–Jacobi rows
   `AlgebraicCurve.abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal` and
   `AlgebraicCurve.Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice`, and their
   proofs are written against the port's own integral — `IsPrimitiveAlong`, `pathIntegral` as
   the port states it, and the landed honest-integral layer
   `Analysis/Complex/{Dbar,Pompeiu,MeromorphicResidue,CircleIntegralResidue}` — **not** against
   the pin's `pathIntegral`-by-choice proofs. The checker keeps the pin's statements; the
   proofs are ours (refactor.md, "Proof Practice").
4. **A's engine is out of scope and stays deleted**: the third-kind form on `ℍ`, the
   exponentiation-with-multiplier, the `Petersson`/`dbar` period chain, the residue-sum and
   Abel-necessity rows. The 29 402 raw pin lines that cone carries (§2, last table) are the
   price of the route *not* taken. That they are no longer the price of the mouth is the whole
   content of the PROPOSAL, and this order is where the port collects it.
5. **`Φ` is not on the mouth's critical path.** Injectivity is not a transport: with `(C₀)`
   giving a *surjection*, and both sides having `#X[n] = n^{2g}` for every `n`, the profinite
   torsion dual turns the surjection into an isomorphism (§3.4) — no dictionary, no segment
   identity, no `LoopPeriods`. What that argument needs is one new statement, the dimension
   equality `finrank ℂ (CuspForm Γ_H 2) = genus ℂ (X_H)`, and `(C₀)` itself, which A's row
   supplies Φ-free at a measured 6 772 raw lines (§7.2).

## 1. What the mouth still assumes

```lean
hC0 : ∀ c : ℍ →₀ ℤ, Divisor.IsPrincipal (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) →
        periodSum c ∈ ΛH M H
hC1 : ∀ c : ℍ →₀ ℤ, Divisor.degree (Finsupp.mapDomain D.pt c) = 0 →
        periodSum c ∈ ΛH M H → Divisor.IsPrincipal (Finsupp.mapDomain D.pt c)
```

Those are verbatim the interface's `(C₀)`, `(C₁)` (`Uniformization.lean` §2) in the mouth's
three abbreviations — `periodSum` is the port's `aj` (`HeckeAbelJacobiH.aj`; the same
`Finsupp.liftAddHom` of the same family, `HeckeStability.Φ`, so `ext` closes it), `segAt τ` is
`Φ M H τ = periodAlongOf Γ I τ`, `ΛH` is `periodLatticeOf Γ_H`.

The mouth is *not* sorry-free in practice, and the reason is the import, not the proofs: it
imports `Reserve.AbelJacobi.Uniformization`, whose cone carries 41 `sorry` lines, 37 of them in
`Uniformization` and four outside it (`CellDissection.PeriodsResidues`, `RegularProlongationRetraction`,
`Defs.QExpReductionModL`, `Defs.QExpandCharP`), all dragged in by `Uniformization`'s own
imports. Measured: 41 `sorry` lines in the mouth's cone, 747 modules.

## 2. The B-side set, measured

The price of the B side is not the pin's A-side cone. `frontier` prices both, and the two
differ by a factor of five:

| rows (pin) | raw pin lines | port state |
|---|---:|---|
| `AlgebraicCurve.abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal` | 245 | **to write** — the pilot |
| `AlgebraicCurve.eventually_abelJacobiDiv_fibre_sub_mem_pathPeriodLattice` | 1 115 | to write |
| `AlgebraicCurve.exists_ball_abelJacobiVec_sub_sub_mem_pathPeriodLattice` | 599 | to write |
| `AlgebraicCurve.sum_fibre_evalAt_eq_zero_of_smul_D_mem_regularDifferentials` | 323 | to write |
| `Complex.circleIntegral_mul_deriv_div_sub_eq_sum_analyticOrderNatAt` | 156 | to write; the engine is the ported `hasDerivAt_circleIntegral_mul_deriv_div_sub` |
| **`(C₀)` subtotal** | **2 438** | |
| `AlgebraicCurve.Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice` | 193 | **to write** — the pilot |
| `AlgebraicCurve.Divisor.isPrincipal_of_forall_pathIntegral_eq_two_pi_I_mul` | 82 | to write; a 25-line assembly over the row below |
| `AlgebraicCurve.exists_meromorphicOrderAt_eq_of_forall_pathIntegral_eq_two_pi_I_mul` | 1 129 | to write |
| `AlgebraicCurve.isPrimitiveAlong_comp_extChartAt_of_hasDerivAt_readDifferential` | 553 | to write; the `IsPrimitiveAlong` chain rule |
| `AlgebraicCurve.exists_eventuallyEq_evalAt_of_meromorphicAt` | 771 | to write; analytic ⟹ algebraic |
| two `Manifold` rows of the same cone | 551 | to write |
| `AlgebraicCurve.exists_regular_pathIntegral_sub_eq_of_abelJacobiDiv_mem_pathPeriodLattice` | 677 | **already here** as `AlgebraicCurve.exists_regular_sub_period_mem_two_pi_I_mul` (basis-free spelling, `AbelJacobi/Normalization.lean:470`) |
| **`(C₁)` subtotal** | **3 279** | |
| **`(C₀)` + `(C₁)`** | **5 717**, 11 nodes | |
| `(C₃)`, `AlgebraicCurve.exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice` | 871 | 1 node, everything below it ported; **required** by the counting route (§3.4) |

What sits *underneath* those rows is already the port's: the cone of the `(C₀)` row is 45 293
raw pin lines of which 42 855 are ported, and of the `(C₁)` row 118 739 of which 114 783. That
is why the demand is 5 717 and not 164 000 — the surface, the path calculus, the frame, the
normalization and the third-kind existence are the B side the port already has.

For comparison, the *same two rows at `X_H`* on A's side are 5 254 (`(C₀)`) and 24 148
(`(C₁)`) raw pin lines — the engine AJ1 §3 deletes. AJ1 W1 priced its criterion rows
"unknown"; the measurement says the criterion is the *cheap* part of the whole subject, and
that the normalization, which AJ1 W1 row 4 needed, is already in.

Two consequences for how the work is done, not what it costs:

* the pin's rows are **statements** — the port's proof of `(C₁)` is the exponential of a
  third-kind form, and the two rows above it say exactly the two things that have to be
  computed: the primitive-difference chain rule (`isPrimitiveAlong_comp_extChartAt_…`) and the
  analytic-to-algebraic step (`exists_eventuallyEq_evalAt_of_meromorphicAt`). Both are written
  here against the port's `IsPrimitiveAlong` and the ported residue layer, which is why the
  pin's 1 900 lines for them are an upper bound, not an estimate;
* the pilot is the 245-line row, not the 1 129-line one (`PLAN-W3-honest-integral` §3): if
  `abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal` writes at ~250 port lines against the
  port's integral, the rest of the table is trustworthy; if it needs the pin's proof verbatim,
  the route is A's and this order is wrong. **Do W1 before committing W2.**

## 3. The translation at `Γ_H` — deferred, not on the mouth's critical path

**Read §3.4 first.** The transport below is what `(C₁)` at `X_H` needs if it is proved by
moving the hypothesis along a dictionary. It is *not* how the mouth is closed: injectivity comes
from the torsion dual of `(C₀)`'s surjection (§3.4), which needs no dictionary at all. What
follows is therefore the deferred route, kept for `FirstKind`-valued statements; it is priced
and scouted, not scheduled.

`(C₀)`/`(C₁)` are statements about `abelJacobi` and `periodLattice (X_H)`; the mouth's are about
`periodSum` and `ΛH`. The port has no map between the carriers — not a value-level one and not
a lattice-level one (PROPOSAL §1) — so the transport needs one construction and one
computation.

**3.1 `Φ : SH ≃ₗ FirstKind (X_H)`.** The `q`-expansion construction of PROPOSAL §6, in B's
carrier: pick `t ∈ X_H` non-constant, set `Φ f = (f / (dt/dτ)) • dt`. The inputs are in the
tree — `exists_smul_eq`/`lSpaceCanonicalEquivRegular` for the one-dimensionality of
`Ω[X_H⁄ℂ]`, `qEuler` for `dt/dτ`, `intFormRatiosC` and the `Δ^N` clearing for the weight
bookkeeping that makes `f/(dt/dτ) ∈ X_H`, and the *Γ-general* integrality criterion
`isIntegral_and_isIntegral_of_smul_D_mem_regularDifferentials_qExpFunctionFieldC`
(`X1/IntegralityDifferential.lean:282`) for regularity. Two sharpenings of §6 that shrink it:
`diffQExp` injectivity gives injectivity, and **no surjectivity is needed** — the transport
only ever evaluates `Φ` and `Φ.dualMap` and uses that `Φ.dualMap` is injective.

**3.2 The segment identity.** `abelJacobiPoint (pt I) (pt τ) ≡ Φ.dualMap (segAt τ)` modulo
`periodLattice`, i.e. the integral of `Φ f` along the chosen path is the `ℍ`-integral. It has
two inputs:

* *the pointwise reading*: `readDifferential (pt τ) (Φ f)` is `f τ` times the chart derivative.
  This is a computation from `Φ`'s definition (`Φ f = g • dt` with `g(pt τ) = f τ / (dt/dτ)`),
  the linearity of `readDifferential` in the form, and `realizeOf` of `g` at `τ`;
* *`pt` is continuous*. The place dictionary has no continuity field, and the bridge topic is
  right that the order law cannot give it — but the dictionary does, once `Φ` supplies values:
  `(pt τ).evalAt x = realizeOf Γ x τ` follows from `meromorphicOrderAt_realizeOf` (the order of
  `x - realizeOf x τ` at `pt τ` is positive) and `evalAt_eq_zero_of_ord_pos`; continuity of `pt`
  then follows from `chart v w = evalAt w (t v)` and the local analyticity of `realizeOf`
  (`realizeOf_eq_div`). Expected ~40 lines, and it is what turns the projected segment into a
  `Path` so that `IsPrimitiveAlong` plus the fundamental theorem of calculus finish the identity.

**3.3 The two lattice inclusions, and which row needs which.** `ΛH ⊆ Φ.dualMap (periodLattice)`
is 3.2 at `τ = γ • I` (`periodOf γ f` *is* the projected loop integral), so it is free once 3.2
is in. The reverse, `periodLattice ⊆ Φ.dualMap (ΛH)`, says every loop period is a deck-group
period — that the deck group generates `H₁ (X_H)`.

**These are not symmetric in cost, and the asymmetry decides the risk.** The *forward*
inclusion is all `(C₁)` needs: `periodSum c ∈ ΛH` ⟹ `Φ.dualMap (periodSum c) ∈ periodLattice`
⟹ (with 3.2) `abelJacobi (pt I) (mapDomain pt c) ∈ periodLattice` ⟹ B's `(C₁)` at `F = X_H`
⟹ principal. **`(C₁)` at `X_H` therefore needs no covering space, no `LoopPeriods`, no
`SegmentCompatible`** — only `Φ`, 3.2, and the forward inclusion. The *reverse* inclusion is
what `(C₀)` needs: from B's `(C₀)` one gets `Φ.dualMap (periodSum c) ∈ periodLattice`, and
`periodSum c ∈ ΛH` then follows only if every loop period is already a `Φ.dualMap` of a deck
period. So the hard inclusion is a `(C₀)`-row cost, not a `(C₁)`-row cost (§7.1).

**3.4 The injectivity route that does not need `Φ`: the torsion dual.** `(C₀)` alone builds a
*surjective* homomorphism — in `Mouth.exists_abelJacobi_bijective` the two `let` blocks and
`hker` use only `hC0`, surjectivity uses only `hC0` plus the ported
`addSubgroupClosure_range_periodAlongOf_eq_top`, and `hC1` occurs once, in `hzero`, which is
injectivity. So the mouth is "surjective, from `(C₀)`" plus "injective, from something else",
and the something else does not have to be a transport.

It is *not* the `[n]`-cardinality: for a surjection `A ↠ B` with kernel `K`, the snake sequence
of `0 → K → A → B → 0` with `× n` gives `#A[n] = #K[n] · #B[n] / #(K/nK)`, and `#K[n] =
#(K/nK)` for **every** finite abelian `K`, so the identity is vacuous; the witness is an
isogeny — `× n` on a torus is surjective with kernel `(ℤ/n)^{2g} ≠ 0` while both sides have
`#X[m] = m^{2g}` for every `m`.

The *profinite* form works, and it is what the mouth needs. Put `T A := Hom (ℚ/ℤ) A`
(equivalently `lim_n A[n]`, the torsion dual). Then:

* `T A ≅ Ẑ ^ (2g)` when `A` is a real `2g`-torus, because `#A[n] = n ^ (2g)` for all `n` forces
  the torsion subgroup to be `(ℚ/ℤ) ^ (2g)`, and `Hom (ℚ/ℤ) (ℚ/ℤ) = Ẑ`;
* if `A ↠ B` has **finite** kernel `K`, then `T A ↠ T B` — for `b ∈ B[n]` lift to `A[n·#K]`,
  and surjectivity at every finite level passes to the inverse limit (compact Hausdorff,
  surjective transition maps);
* a surjection `Ẑ ^ (2g) ↠ Ẑ ^ (2g)` is injective: reduce mod each prime and use
  `⋂ p · Ẑ ^ (2g) = 0` (Krull).

Hence `T A ≅ T B`, so `T K = 0`, so `K = 0`. **Injectivity, with no `Φ`, no segment identity,
no `LoopPeriods`, no `H₁`.**

Two inputs, and only one of them is new:

1. `#Pic0[n] = n ^ (2 * genus)` at `X_H` — free after W1: B's `(C₀)`, `(C₁)` **and `(C₃)`** at
   `F = X_H` give `(U)`, and `(U)` gives the count. `(C₃)` is therefore **required** on this
   route, not optional: 871 raw pin lines, one node, everything below it ported. Nothing of
   this is A-side;
2. the kernel is **finite**, i.e. `dim B = dim A`, i.e.
   `finrank ℤ ΛH = 2 * genus ℂ (X_H)`. Since `finrank ℤ ΛH = 2 * finrank ℂ (SH)` (a lattice in
   `Dual (SH)`), this is the **dimension equality `finrank ℂ (CuspForm Γ_H 2) = genus ℂ (X_H)`** —
   the dimension shadow of the dictionary, not the dictionary.

**3.5 What the cardinality costs, and what it forces.** `#Pic0[n] = n ^ (2 * genus)` has exactly
two sources in the pin, and the cheap one is B's:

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

So on the torsion-dual route the price of the mouth is `(C₀)` A-side + **B's whole criterion**
+ the dimension equality; the counting does not remove the B-side fibre row, it *requires* it.

**3.6 The dimension equality is not free — measured.** Its two halves:

* `genusFF ≤ finrank ℂ (CuspForm Γ_H 2)` — one node,
  `Theorems/Thm_ModularCurve_genusFF_xHFunctionFieldBar_le_finrank_cuspForm_gammaH_two.lean`
  (`S_` 399), proved by linear independence of `qExpL ∘ f` over a basis of
  `regularDifferentials`, i.e. an injection `Ω¹_reg ↪ S₂`;
* `finrank ℂ (CuspForm Γ_H 2) ≤ genus` — **absent from the pin** at `Γ_H` in every spelling.
  The nearest pinned row is the *integral* (ℤ q-expansion) `ℚ`-version
  `CuspForm.exists_kaehlerDifferential_diffQExp_eq_ofPowerSeries_and_forall_valuationSubring_of_isIntegralQExp`
  (`S_` 519, frontier 13 nodes / 2 365, everything below ported), which produces
  `η ∈ Ω[qExpFunctionFieldC ℚ Γ_H⁄ℚ]` regular at every valuation subring from an
  `IsIntegralQExp` form. Its conclusion is `ℚ`-level; the mouth needs `ℂ`.

Price of the injection, measured: **419 raw of transcription** — a `ℂ`-basis of `S_k (Γ_H)` with
*rational* q-coefficients (`CuspForm.exists_basis_gammaH_qCoeff_mem_range_ratCast`, `S_` 347, 45
of 46 cone nodes ported; this settles the rational-coefficient question that could have sunk the
cheap route) and `diffQExp` injectivity at `Γ_H` (`S_` 72, all below ported) — **plus one genuine
gap**: a `ℂ` (or `ℚ̄`) `Γ_H` regularity step, **≈1 500–2 500 written**. Total ≈2 000–3 000.

One correction to §6 of the PROPOSAL, found while pricing this: the row it cites there as "the
analytic-to-algebraic criterion at `Γ_H` generality"
(`isIntegral_and_isIntegral_of_smul_D_mem_regularDifferentials_qExpFunctionFieldC`,
`X1/IntegralityDifferential.lean:282`) is a **pole-bound/integrality** result — it concludes that
`x ^ 6 · j ^ 4 · (j - 1728) ^ 3` is integral over `ℚ[j]` — not a regularity criterion. The
regularity step has to come from elsewhere; the proposal is corrected in place.

The decisive, cheap question — one file read, not a port — is whether the pinned `ℚ` proof
(`P2M/Sol/S_CuspForm_exists_kaehlerDifferential_…_isIntegralQExp.lean`, 519 lines) is
*coefficient-agnostic*: its proof already performs a `ℚ → ℚ̄` base change internally, so
replacing `ℚ` by `ℂ`/`ℚ̄` and dropping `IsIntegralQExp` may be a substitution. If it is, (D)
becomes (S) and the module lands at the transcription price; if it is not, the construction is
new mathematics in the 2 000–2 500 range and the route's price roughly doubles.

**3.6bis Landing record, 2026-12-06.** The `ℚ̄` regularity step is **in the tree**:
`FLTForHuman/ModularCurve/Period/CuspFormDifferentialGammaH.lean` (554 lines),
`ModularCurve.smul_D_mem_regularDifferentials_qExpFunctionFieldC_algebraicClosure_of_mul_thetaL_jqModC_eq`
plus its engine (`exists_reg_F1`, `finite_incl`, `qE_injective`), no `sorry`, axioms
`[propext, Classical.choice, Quot.sound]`, targeted build green. It supplies the `ℚ̄`-regular
differential of an *integer*-`q`-coefficient cusp form.

Two gaps remain before the injection can be stated, and neither is a transcription:

* the rational basis row (item (c)) is not landed. Its port is mechanical but the trace API
  fights: `coe_trC` needs `R q`'s implicits threaded by hand, `SlashAction.sum_slash` /
  `ModularForm.SL_smul_slash` do not fire as in the pin, and `coe_trC_sum_smul` times out at
  `whnf`. The next worker should budget a debugging session, not a transcription;
* **more importantly**, (c) does not connect: it gives a `ℂ`-basis with *rational*
  `q`-coefficients, while (a)+(b) are stated with `a : ℕ → ℤ`. A rational-coefficient form needs
  a *common denominator* to enter (b), and none is guaranteed. So the injection needs one more
  design decision — either (i) generalise (a)/(b) from `ℕ → ℤ` to `ℕ → ℚ` (mechanical: the pin's
  proof only uses `a n` through `(a n : ℚbar)` and `ι₀ (a n)`), or (ii) prove that the rational
  basis can be chosen with *integer* coefficients (a stronger statement than (c)).
  Option (i) is the cheap one and would have let (b) be fed directly; it is the first thing to do
  next.

**3.7 What that does to the plan.** The two routes are now within noise on size and differ in
risk, and both need the *same* new piece — the injection `S₂ (Γ_H) ↪ regularDifferentials (X_H)`:

| | `Φ` route (§3.1–§3.3) | torsion-dual route (§3.4) |
|---|---|---|
| `(C₀)` at `X_H` | A's 6 772 | A's 6 772 |
| B's criterion | `(C₁)` only, 3 279 | `(C₀)`+`(C₁)`+`(C₃)`, 6 588 |
| dimension equality | follows from the injection + the 399-row | 399 + transport 26 |
| the open question | whether the pinned `ℚ` regularity proof is coefficient-agnostic (§3.6) | same |
| new mathematics | injective `Φ` (≈2–3 k, §3.6); segment identity | injective `Φ` (≈2–3 k, §3.6) |
| **total** | ≈10 900 raw pin + 2–3 k written + segment identity | ≈10 800 raw pin + 2–3 k written |

So the counting does not remove the dictionary, it *shrinks* it (iso → injection) and *adds*
B's `(C₀)`/`(C₃)` and the 399-line `Γ_H` row; the transport route instead needs the segment
identity. `Φ` stays out of the *statement* of the mouth either way, and in both cases the one
genuinely new mathematical input is the injection.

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

**4.3 The instance.** `IsFunctionField ℂ (XH M H)` is a three-line instance from
`exists_jH_fin` (the class has one field, `∃ x, Transcendental ℂ x ∧ FiniteDimensional ℂ[x] F`,
which is that theorem's second and fourth conjuncts). It is
the gate to the whole B side at `X_H` — the surface, `Place`, `FirstKind`, `abelJacobi`,
`periodLattice`, `exists_isThirdKind`, the normalization — and it lands first.

## 5. Waves

Order is dependency order; each wave ends green on a targeted build plus its axioms probe.

| wave | content | size |
|---|---|---|
| **W0** | §4.1 dedup, §4.2 vocabulary + import cut, §4.3 instance | small; unblocks the rest and makes the cone sorry-free |
| **W1** | `(C₀)` B-side: the pilot row, the fibre row, the ball row, the residue-sum row, the circle-integral engine (§2), and `(C₃)` (871, needed for the count) | 2 438 + 871 raw |
| **W2** | `(C₁)` B-side: the two `IsPrimitiveAlong` rows, the analytic-to-algebraic row, the 82-line assembly, the 193-line row | 3 279 raw |
| **W3** | split the mouth into surjective (`(C₀)`) and injective (torsion dual); the dimension equality `finrank ℂ (SH) = genus ℂ (X_H)` (§3.4); the profinite counting lemma | new, and the only new statement |
| **W4** | delete the mouth's two hypotheses and the interface's two rows; `(C₀)` at `X_H` from A's row (§7.2) | 6 772 as in §7.2 |
| **W5** | `(U)` for the interface's own consumers (the mouth's route gets its count without stating it) | ~145 |
| **deferred** | §3.1–§3.3: `Φ`, the segment identity, `pt` continuity, the two inclusions — for `FirstKind`-valued statements, no consumer in the D–S cone | ~600 |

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
  A header-only `Reserve/AbelJacobi/AEngineDropped.lean` records their `spec-pin:` lines so
  `frontier.py` stops proposing them (the convention of
  `Reserve/ModularForms/HeckeCosetDecompositionDropped.lean`).
* generic `abelJacobi_correspondence` and the four operator clauses: the Hecke clause is
  proved at divisor level by MM1, the diamond and conjugation clauses are not on the mouth's
  path, and nothing here touches either.
* `(T)`, `(D)`, `(F)`, `(C)`, the Tate rows, the Weil pairing: `PLAN-W3` and AJ1's W3.
* the `pathIntegral` redefinition of `PLAN-W3` §4 (D1). The rows here are stated with the
  port's `pathIntegral` and proved through `IsPrimitiveAlong`; the redefinition is neither
  needed nor blocked on.

## 7. Risks, and the scout

**7.1 The hard inclusion (§3.3) is the only genuine unknown, and it is a `(C₀)`-row cost.**
`periodLattice ⊆ Φ.dualMap (ΛH)` is the AJ1 W5 `LoopPeriods` half, and it is not a `q`-expansion
statement (PROPOSAL §2). `(C₁)` does not need it (§3.3), so the mouth's injectivity is cheap and
the whole risk sits on "a principal divisor's period sum is a deck period". Two routes, and the
scout decides between them:

* *covering space*: with `Φ`'s values, `pt` is a local homeomorphism onto its image; its fibres
  are `Γ_H`-orbits (`pt_eq_pt_iff_gammaH`) and it is onto the non-cuspidal places
  (`exists_pt_eq_of_mem`). Path lifting (`IsCoveringMap.existsUnique_continuousMap_lifts`, used
  in the port already) then writes a loop's period as `∫_σ^{γσ} f dτ = periodOf γ f` by
  Γ-invariance. The pieces are all present; the work is the local-homeomorphism statement and
  sliding the loop off the cusps;
* *fallback*: prove `(C₀)` at `X_H` in the `periodSum`/`ΛH` spelling from the ported
  `sum_periodAlongOf_mem_periodLatticeOf_of_boundary_eq_zero` plus the residue route, at the
  measured 5 254 raw pin lines. This is A's engine for one row; it closes the mouth but pays
  the price this order exists to avoid, and it is a decision for the manager, not a worker.

**7.2 The priced alternative for `(C₀)`: A's row, and the duplication it carries.**
`ModularCurve.ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal`
solves `(C₀)` at `X_H` outright: its statement is `(C₀)` verbatim in the `periodSum`/`ΛH`
spelling, in the pin's own A vocabulary, with no `Φ`, no inclusion and no `Path`. Measured
demand: **16 nodes / 6 772 raw lines**, of which the headline `S_` file is 313.

Three overlaps, one of them material:

* `ModularCurve.periodAlongOf_smul_sub_periodAlongOf_eq_periodOf` (98) is **byte-identical**
  to the port's `HeckeStability.Φ_smul_sub_Φ`; free, do not port;
* `ModularCurve.eventually_abelFibreSumOf_sub_mem_periodLatticeOf` (1 547) is **the same
  theorem as the B-side `AlgebraicCurve.eventually_abelJacobiDiv_fibre_sub_mem_pathPeriodLattice`
  (1 115)** that W1 needs: in both, for `x` with fibres `Z t = max (ord (x - t), 0)`, the map
  `t ↦ AJ (Z t)` is locally constant modulo the lattice — A's in `abelFibreSumOf` /
  `periodLatticeOf` on `ℍ`, B's in `abelJacobiDiv` / `pathPeriodLattice` on the place space.
  Porting both is two proofs of one theorem about one curve, which refactor.md forbids;
* the residue rows (`sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant` 435,
  `exists_residue_cuspForm_div_sub` 344,
  `levelOne_sum_residue_div_card_stabilizer_eq_zero` 1 383) are the `ℍ`/fundamental-domain
  (orbifold) form of the residue theorem. The port's `Analysis/Complex/{MeromorphicResidue,
  Pompeiu,CircleIntegralResidue}` is the domain form; these statements carry
  `card_stabilizer`, so they are new statements over shared technology, not duplicates.

So the two variants are:

| variant | `(C₀)` | `(C₁)` | both rows, without `Φ` |
|---|---|---|---|
| B side (§3) | B's 2 438 + the hard inclusion | B's 3 279 + the forward inclusion | 5 717 + the inclusion |
| A row for `(C₀)` | A's 6 772 (transcription) | B's 3 279 | **10 051** |

The A row is therefore the right buy as soon as the hard inclusion costs more than ≈4 300 raw
lines, which is plausible: the covering-space route needs the local-homeomorphism statement and
the loop-sliding, and the port has no `IsCoveringMap` for `pt`. **Choose one route for `(C₀)`,
not both**: taking A's row makes B's `(C₀)` unnecessary for the mouth (`(C₁)` uses only B's
`(C₁)`), and dropping B's `(C₀)` is what removes the duplicated fibre lemma — the price is that
the interface's own `(C₀)` and the `(T)`/`(U)` corollaries stay deferred. Neither variant
touches `Φ`: `(C₁)` needs it (§3.3) and there is no cheap A-side `(C₁)`.

**7.3 `Φ`'s weight bookkeeping** (§3.1) — the one argument with no precedent at `Γ_H`. The
PROPOSAL §6 argument is the blueprint: common-weight ratios, `Δ^N` to clear cuspidal poles,
`[A,B] = 0` only for constant `t`.

**7.4 `pt` continuity** — expected cheap through `evalAt`/`realizeOf`, but it may need
`realizeOf` ring lemmas at `Γ_H` generality (`realizeOf_sub`, `realizeOf` of constants) that
are currently only at `Γ₁`; if so they are added in the place-dictionary module, not here.

**7.5 Instances and hearts at `X_H`** — the MM1 lesson: bind the `Algebra.IsAlgebraic` witness
(`haveI := Algebra.IsAlgebraic.of_finite _ _`) rather than raising the cap.

**The scout** (`tmp/`, git-ignored, one session, three items, in this order): (1) write
`abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal` against `IsPrimitiveAlong` and count the
lines it still needs — this is the pilot; (2) write `(pt τ).evalAt x = realizeOf Γ x τ` and `pt`
continuity; (3) state and attempt `periodLattice ⊆ Φ.dualMap (ΛH)` on the covering-space route.
Report the three line counts before W1 is committed.

## 8. Reproduce

```bash
cd tools/deps
python3 frontier.py --target AlgebraicCurve.abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal --top 12
python3 frontier.py --target AlgebraicCurve.Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice --top 12
python3 frontier.py --target AlgebraicCurve.exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice --top 12
# the A-side contrast, for §2's last row only:
python3 frontier.py --target ModularCurve.abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer
python3 frontier.py --target ModularCurve.ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH
# the mouth's cone (41 sorries, 747 modules): a four-line import walk from Reserve.AbelJacobi.Mouth
```

## 9. Landed, and the standards pass

Two modules exist as of 2026-12-06; neither is consumed yet, and the mouth itself is unchanged.

| module | lines | content |
|---|---:|---|
| `FLTForHuman/ModularCurve/Period/CuspFormDifferentialGammaH.lean` | 541 | the pinned `ℚ̄` regularity row `smul_D_mem_regularDifferentials_qExpFunctionFieldC_algebraicClosure_of_mul_thetaL_jqModC_eq`, transcribed (a pin node, `spec-pin:` wired) |
| `FLTForHuman/ModularCurve/Period/CuspFormRegularDifferentials.lean` | 213 | port-side glue: `IsFunctionField` at `X_H`/`ℚ̄`, `genus = genusFF` at both, `finrank regularDifferentials ℚ̄ = genusFF`, the reduction `finrank ℂ S₂ ≤ finrank ℚ̄ regularDifferentials` ⟹ `≤ genus ℂ (X_H)`, and the `ℚ`-integral numerator row |

Axioms on the five headline rows: `[propext, Classical.choice, Quot.sound]`. Targeted builds
20 s and 14 s, no warnings from either module, no `sorry`.

The standards pass ([instructions.md](../instructions.md)) found and fixed five things, and left
one open:

1. **`spec-pin`** was missing on the ported node; wired to its two pin files. The glue module is
   port-side and carries none, as it should.
2. **One dead declaration**: the pin's headline was declared twice, once inside the working
   namespace and once as the public row; the inner copy had no consumer and is deleted.
3. **One cross-module duplicate**: `thetaL_eq_qEuler` was proved in both modules (11 and 3
   lines). The pin's 3-line row is the home (`OmegaGammaHCharZeroProof.thetaL_eq_qEuler`), the
   glue's copy is deleted, `dedup.py` now reports 0 clusters.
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

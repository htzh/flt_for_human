# WORKORDER AJ2 — the criterion on the B side, and the mouth at `X_H`

**Status: plan, revised 2026-12-07; §2's rows delivered the same day (see §2.1).** This states the path from here to a `sorry`-free
[`Mouth.lean`](../../Reserve/AbelJacobi/Mouth.lean) and prices it in **new port lines**, the unit of
[AJ1](WORKORDER-AJ1-uniformization-closeout.md) §4. The B side is the port's Abel–Jacobi interface —
the six statements of [math/032](../../../math/032-abel-jacobi-interface.md) §1 in the one vocabulary
of its §3 — and the work is to prove those statements in the port, not to transcribe the pin's files.
The pin supplies the mathematics and the blueprint; the statements and the proofs are ours
(refactor.md, "Proof Practice").

Companions: [PLAN-AJ-consumers](../aj/PLAN-consumers.md) (the D–S rows that consume this interface, and
the measured state of the dependency), [math/032](../../../math/032-abel-jacobi-interface.md) (the
interface and its vocabulary),
[AJ1](WORKORDER-AJ1-uniformization-closeout.md) (the demand list and the costing unit),
[TOPIC-abel-jacobi-port-structure](../TOPIC-abel-jacobi-port-structure.md) §12,
[aj/PLAN-W3-honest-integral](../aj/PLAN-W3-honest-integral.md) §3 (how a scout reports),
[TOPIC-residue-theorem-routes](TOPIC-residue-theorem-routes.md) (the measurements behind every figure
in this order, and the method). Pin `anthropics/fermats-last-theorem@aa2d8b3`. The standard is
[refactor.md](../refactor.md).

## 0. The plan

1. **The mouth needs two rows**, `hC0` and `hC1` (§1).
2. **`hC0` is built on the pin's row, not around it** (§3). The pin's
   `eventually_abelFibreSumOf_sub_mem_periodLatticeOf` is on the citation path to
   `fermat_last_theorem` and is the sole input of the pin's Abel theorem, so it is ported; the rows
   proved here are rows of it. Marginal cost ≈1,700 after reusing ≈600 lines already proved here.
3. **The residue theorem is the shared prerequisite and is being ported in a separate session**
   (§3.4). It is the pin's analytic input to that row too, so it is paid once.
4. **The ends-and-chaining layer is ours and stays** (§3.5): local constancy of the fibre sum is not
   `AJ(div x) = 0`, and the level-0 ends, the global constancy and the inversion symmetry are what turn
   one into the other. ≈155 lines remain there.
5. **`hC1` is removed by the torsion dual** (§4). Its two inputs are the count at `X_H` and the
   dimension equality (§5, half landed).
6. **The B side is four rows in the port's vocabulary** (§2): forward Abel, converse Abel, Jacobi
   inversion, the uniformization. `(C₁)`'s exponentiation chain carries the next wall; `(C₃)` and `(U)`
   are assembly over material the port has.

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
| `(C₀)` forward Abel | `f ∈ F^×` ⟹ `AJ (div f) ∈ Λ` (`abelJacobi_divisorOf_mem_periodLattice`) | the pin's fibre-sum route (`1115` ← `599`, `323`, `156`) transcribed | **delivered** in `AbelJacobi/ForwardAbel.lean` (+ `FibreSumConstancy`, `CircleIntegralOrderNat`) |
| `(C₁)` converse Abel | `AJ D ∈ Λ`, `deg D = 0` ⟹ `D` principal (`isPrincipal_of_mem_periodLattice`) | third kind + normalisation (both already in the tree) + the exponentiation chain `82` ← `1129` ← `553`, `771` ← `376` ← `175` | **delivered** in `AbelJacobi/ConverseAbel.lean` (+ `Exponentiation`, `Place/MeroAlgebraic`, `MeromorphicConstancy`); the coordinate `193` is at the port's bundle, §2.3 |
| `(C₃)` Jacobi inversion | every functional is `AJ D` with `deg D = 0`, mod `Λ` (`exists_degree_eq_zero_and_abelJacobi_sub_mem_periodLattice`) | transcribed the pin's 871, then the basis adapter | **delivered** in `AbelJacobi/JacobiInversion.lean` |
| `(U)` | `Pic⁰ ≅ Dual ⧸ Λ` (`nonempty_pic0_equiv_quotient_periodLattice`) | the assembly over the criterion's three rows, built directly (not through the pin's 159) | **delivered** in `AbelJacobi/Uniformization.lean`, with `abelJacobiClass` and its kernel row |

The rows are the pin's rows in the other spelling, not a second mathematics: `abelJacobiDiv_apply_basis`
(`FrameExistence`) and `map_coordinates_periodLattice` (`PeriodLatticeReal`) move a statement between the
two, so whichever spelling is transcribed, the other is a 15–30 line deduction. A row written here also
has a pin twin with a name and a line count —
[TOPIC-b-side-spellings](TOPIC-b-side-spellings.md) §3 tabulates the pairs — and the pin twin is what a
D–S consumer cites.

Each row is proved once, for an arbitrary `F`, and is then available at any curve by instantiation —
in particular at `F = XH M H`, which is where the count of §4.2 comes from — but that instantiation is
not the route that runs; see the correction below.

**Correction (2026-12-07): the instantiation at `X_H` is not the route that runs.** "Instantiation" needs
a comparison between `periodLattice (XH M H)` and `ΛH M H`, and the only construction that would supply one
is the differential dictionary — the bridge — which is out (§2 of
[PROPOSAL-modular-mouth-without-bridge.md](PROPOSAL-modular-mouth-without-bridge.md), and the retirement
recorded there). So the modular consumers are served by the pin's own **`ℍ`-engine** rows at `X_H`
(`ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal`, `…isPrincipal_of_…`),
assembled directly from the delivered modular engine, and the four rows above serve the **general-curve**
consumers
(`AlgebraicCurve.Pic0.*`). The two sets are independent, which is why
[PLAN-consumers-clearance](PLAN-consumers-clearance.md) dispatches them as separate waves.

**2.3 Converse Abel: two steps are already proved; the third landed 2026-12-07.** `(C₁)` is three steps — a third-kind form, its
normalisation by the lattice, its exponentiation — and the first two are in the tree:

* **third kind**: `exists_isThirdKind` — four lines, in the reserve
  (`Reserve/AbelJacobi/Uniformization.lean:254`), from the ported pin row
  `AlgebraicCurve.exists_ordDifferential_ge_neg_one_and_evalAt_eq_of_degree_eq_zero`
  (`AbelJacobi/ThirdKindExistence.lean`, 488 lines) — the only obstruction to prescribed residues is
  their sum. The 488-line module is the pin's row, not the port's predicate; the four-line row is the
  bridge between them;
* **normalisation**: `exists_regular_sub_period_mem_two_pi_I_mul`
  (`AbelJacobi/Normalization.lean`), which corrects a third-kind form by a first-kind form once
  `AJ(D) ∈ Λ`. This is Riemann's bilinear relation, already ported.

What is owed is the **exponentiation chain**: from a third-kind form whose periods are integral
multiples of `2πi`, produce a function with the given divisor. Its blueprint is three pin rows —
`exists_meromorphicOrderAt_eq_of_forall_pathIntegral_eq_two_pi_I_mul` (1,129 lines), the
`IsPrimitiveAlong` chain rule (553) and the analytic-to-algebraic step (771) — behind a short
assembly and the headline (`isPrincipal_of_forall_pathIntegral_eq_two_pi_I_mul`, 82). The chain is
transcribable: none of the three reaches A's route, and **every** premise of the 1,129-line row is in
the tree except `isPrimitiveAlong_comp_extChartAt_of_hasDerivAt_readDifferential` (553), so the chain
is `A`: 82 + 1,129 + 553 + 771 + 376 + 175 = 3,086 raw lines, ≈2,470 port lines — **all six transcribed
2026-12-07** (`Exponentiation`, `PrimitiveChartRule`, `Place/MeroAlgebraic`, `MeromorphicConstancy`,
`ConverseAbel`). The circle-integral leaf
`Complex.circleIntegral_mul_deriv_div_sub_eq_sum_analyticOrderNatAt` (156) is **not** on this chain: it
is a leaf of `1115` (row 6) and of `1340` (the correspondence). That chain is the
order's other wall; `Analysis/Complex/LogBranchAndPrimitiveRoot.lean` is already ported and is what
should bring it in under the blueprint's size. The reserve's own statement of the wall is `isPrincipal_of_isThirdKind_period`; the criterion's `(C₁)`
is delivered through `82` instead (§2.1), so that row stays a reserve row with no consumer.

**2.3a The bundle the pin states `193` at.** The pin's `193` takes the abstract instance bundle
(`[TopologicalSpace (Place ℂ F)] [ChartedSpace …] [IsManifold …] …`), where the uniform vocabulary is not
even expressible and the only normalization available at that bundle is the pin's `677` (recorded as
`.stated` in `Interface.lean:184`). The tree's normalization bakes in the surface's
`@instTopologicalSpace`, so at a free topology it produces `hper` at the wrong `Path` instance (both
mismatches reproduced). The port therefore keeps the pin-bundle rows whose cone is ported there (`82`,
`871`, `1129`, `771`) and states `193` at the port's bundle; a pin-bundle `193` would need `677`
transcribed, which no consumer needs.

**2.4 Jacobi inversion and the uniformization.** `(C₃)` is the same shape as the surjectivity step of
the mouth, which the port already proves: a period map is a local homeomorphism at a frame, its image
is an additive subgroup with an interior, hence everything. The ported modular instance is
`PeriodLatticeSpan.addSubgroupClosure_range_periodAlongOf_eq_top`; `(C₃)` is the general instance of
that pattern — but the pin has the general row already
(`exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice`, 871 lines, all five premises
ported), so the work order's price is the **transcription** (`A`, ≈696) plus the basis adapter (≈30),
not a rewrite in the dual at unknown cost. `(U)` is then the assembly of `(C₀)`, `(C₁)` and `(C₃)`
into `Pic⁰ ≅ Dual ⧸ Λ` — the pin's own assembly is 159 lines with 2/6 premises ported, so `(U)` is
`A` ≈127 there, or `C` over the port's spelling once the criterion closes.

## 3. `hC0`: port the pin's row, then close with the ends

**3.1 The decision.** `hC0` is obtained from the pin's
`ModularCurve.eventually_abelFibreSumOf_sub_mem_periodLatticeOf` — local constancy of the Abel fibre
sum modulo `ΛH` — which is **ported**, not bypassed. The reason is a fact about the pin, not a
preference: that row is cited by exactly one theorem, the pin's Abel theorem
`abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer`, and it lies on the shortest
citation path from `fermat_last_theorem` back down. The port's `hC0` is the same Abel theorem's input
in the mouth's spelling, so the row is owed either way; building a substitute would leave it owed.

The rows already proved here are rows *of* that comparison, so the port reuses them (§3.3); what this
order used to call "our packaging" — a finite-level comparison stated with `hvan` as an interface
hypothesis — is retired in favour of the pin's row, and the ends-and-chaining layer above it (§3.5)
is kept.

**3.2 The architecture.**

```text
hC0  ⟸  PrincipalPeriodSum                    the place-weighted divisor sum is a period
        ⟸  local constancy (the pin's row)     ∀ᶠ t in 𝓝 t₀, S t − S t₀ ∈ ΛH
            + global constancy                 the regular locus is path connected, chaining
            + the two level-0 ends              zero part and pole part, weighted by place orders
            + the inversion symmetry            the fibre of x⁻¹ over t is the fibre of x over 1/t
```

The first line is the pin's row; the other three are the port's own and are proved. Neither the
`Path` vocabulary nor a residue theorem enters the mouth's signature.

**3.3 Cost, from the frontier measurement.** `frontier.py --include-leaves` on the pin's row gives a
cone of 21 nodes / 6,647 lines, of which **11 nodes / 1,908 lines are ported** and **10 nodes /
4,739 lines are needed**. Of the ten, four (2,388 lines) are the residue theorem and are being ported
elsewhere (§3.4), and one (86) is ported here in substance under the pin's other spelling. The
remaining five are:

| node | lines | note |
|---|---|---|
| `eventually_abelFibreSumOf_sub_mem_periodLatticeOf` itself | 1,547 | ≈600 of it is already proved here as its own rows |
| `finite_image_orbitRel_meromorphicOrderAt_sub_ne_zero_of_finiteIndex` | 210 | used by this row only |
| `eventually_forall_exists_smul_mem_of_meromorphicOrderAt_pos` | 297 | used only inside the fibre-sum family |
| `periodAlongOf_smul_sub_periodAlongOf_eq_periodOf` | 98 | four uses, three outside this family — **land it first, it is free** |
| one leaf | 113 | in the row's own proof |

So the marginal cost is **≈1,700**, and the dependency audit behind that number (which premise is
ported, which has other consumers, which one our own theory makes unnecessary) is
[TOPIC-residue-theorem-routes](TOPIC-residue-theorem-routes.md) §12.

**State of the cone (measured, same command).** The residue theorem of §3.4 has landed, and all five
rows above are ported, so the frontier now reads **0 needed nodes / 0 lines — "target is ported"**
over the same 21-node / 6,647-line cone. The five:

| row | port home | pin → port lines |
|---|---|---|
| `eventually_abelFibreSumOf_sub_mem_periodLatticeOf` itself | `ModularCurve/Period/AbelFibreConstancy.lean` | 1,547 → 1,570 |
| `finite_image_orbitRel_meromorphicOrderAt_sub_ne_zero_of_finiteIndex` | `ModularCurve/Period/FibreFiniteness.lean` | 210 → 236 |
| `eventually_forall_exists_smul_mem_of_meromorphicOrderAt_pos` | `ModularCurve/Period/OrbitNeighbourhood.lean` | 297 → 259 |
| `periodAlongOf_smul_sub_periodAlongOf_eq_periodOf` | `ModularForms/EichlerShimura/ExistsEquivariantPrimitive.lean` | 98 → 19 |
| the leaf | `ModularCurve.periodAlongOf_eq_sub`, with its three helpers, where the period vocabulary lives; recorded in `Reserve/ModularCurve/Period/PinRecord.lean` | 86 → 0 |

Two rows come in under the pin by reusing the port rather than transcribing — the period row and the
orbit neighbourhood, whose `mob`/`num`/`denom` transport API is already in
`ModularForms/Analytic/LevelOneResidue.lean` (the pin writes it a second time there) — the leaf is
retired entirely, and the node's own `fsub`, `ord`, `ord_smul`, `eventually_ord_eq_zero`,
`finite_inter_of_isCompact`, published by `FibreFiniteness.lean`, are reused instead of repeated in
its 1,570 lines. Statement checker on the four modules: `152 ok, 0 mismatch, 0 missing, 2 own`; axioms
`[propext, Classical.choice, Quot.sound]`; the record, with the traps, is
[logs/aj2-w1-fibre-constancy.md](../../logs/aj2-w1-fibre-constancy.md).

The residue theorem is no longer a *hypothesis* of this row. The earlier scratch carried a `hvan` —
the vanishing of the weighted circle sum — and the pin discharges it from
`exists_residue_cuspForm_div_sub`, which is now ported, so the port proves it; nothing of the
scratch's `hvan` shape survives. One wart is recorded rather than fixed: the Bridge rows need the
pin's `Matrix.SpecialLinearGroup.mem_sup_zpowers_neg_one_iff`, which the port homes only under the
pin-labelled `P2MKcLEVEL` namespace of `ModularForms/CohCarrier/TorsionOrbit.lean`, so the node
imports a 775-line CohCarrier module for two generic group facts (logs §4).

**3.4 The shared prerequisite: the residue theorem.** The pin discharges the row's analytic input
through `exists_residue_cuspForm_div_sub` (344 lines) over
`sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant` (435) and its 1,383-line level-one node,
with one missing leaf of 226 — 2,388 lines across four nodes at distance 1–3. That work **has landed**
(`ModularForms/Analytic/{CuspFormResidue,LevelOneResidue,PeriodicVanishing,SlashInvariantResidueSum}.lean`)
and was paid in its own session, not here. It is the same object for the general curve, so it is paid
once for both `hC0` and `(C₀)`.

**3.5 The layer the pin does not provide, and that this wave does.** Local constancy is *not*
`AJ(div x) = 0`; the passage between them is the port's, and it is what the four modules and the
scratch rows below deliver.

| piece | where | state |
|---|---|---|
| finite-level vocabulary, the reduction to a single level, `ΛH ≠ ⊤` | `ModularCurve/Period/PeriodSumDivisor.lean` | **landed** |
| fibre-sum vocabulary and the inversion relation | `ModularCurve/Period/AbelFibreSum.lean` | **landed** |
| the residue theorem at a function field over `ℂ` | `AlgebraicCurve/ResidueTheorem/FromFunctionField.lean` | **landed** |
| critical values finite, regular locus path connected, chaining, the punctured-neighbourhood link | scratch | proved — the port's own route to finiteness (the divisor of `dx`, `Module.rank ℝ ℂ = 2`), which the chaining consumes; the pin's 210-line properness row is ported separately for its own `∀ᶠ` statement (§3.3) |
| the orbifold weight collapse `ramification = orbifoldIndexOf`, and the level-0 ends | scratch | proved |
| the inversion symmetry: `d(1/x) = −x⁻² dx`, hence `ord_v d(1/x) = ord_v dx` at a unit, and `v.evalAt (x⁻¹) = (v.evalAt x)⁻¹` | scratch | proved |
| the passage from `PrincipalPeriodSum` to the mouth's `hC0` | scratch | proved |
| **the multi-place glue**, the `Finset`/`Int.toNat` split, the `1/t` join, `Assembly.lean` | — | **owed, ≈155** |

**3.6 What the place-level residue theorem already gives.** For a nonzero regular differential `ω`, a
function `x` and a value `t`, the residues of `ω/(x − t)` sum to zero over the places of the curve, and
the sum is carried by the fibre of `x` over `t`
(`AlgebraicCurve/ResidueTheorem/ResidueDivSub.lean`). That is the residue core of `(C₀)` and `(U)` at
any `F`, and it retires the pin's curve-level residue-sum chain for that purpose. It does not replace
the ℍ residue theorem of §3.4: the dictionary that would identify a `Place`-level residue with its `ℍ`
value is the object §3.4's fourth bridge names, and it does not exist in the port.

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

**State: W0 is done.** The mouth is now `FLTForHuman/ModularCurve/Period/AbelJacobiMap.lean`
(`sorry`-free, its cone free of `Reserve.AbelJacobi.Uniformization`), and `Reserve/AbelJacobi/Mouth.lean`
is gone. What each item became:

* **6.1** — the three duplicates are deleted rather than moved: `periodSum`, `periodSum_apply` and
  `periodSum_single` are `PeriodSum.*` in `PeriodSumDivisor.lean`; `isCurveOver_XH` and
  `hasPrincipalDivisors_XH` are the tree's; `degree_mapDomain_pt` is
  `ModularCurve.degree_mapDomain_pt`. `periodAlongOf_endpoints` and `periodAlongOf_self` are generic
  in `Γ`, so they are homed with `periodAlongOf` in `EichlerShimura/ExistsEquivariantPrimitive.lean`,
  next to the period rows that need an equivariant primitive (the reason they cannot sit in
  `PeriodOf.lean`: their proof is `exists_hasEquivariantPrimitiveOf`, which imports it).
* **6.2** — `XH`, `SH`, `ΛH` are `ModularCurve.XH`/`SH`/`ΛH` in `ModularCurve/XH/Curve.lean`, together
  with `isFunctionField_XH`, `isCurveOver_XH`, `hasPrincipalDivisors_XH`, `deg_eq_one_XH` and
  `degree_mapDomain_pt`. The Reserve interface's three abbreviations are now one-line aliases of
  them, so there is one definition. The module imports `HeckeAbelJacobi`, `PeriodOf` and `Surface`,
  and no `Reserve` module.
* **6.3** — `IsFunctionField ℂ (XH M H)` is an instance in that module (moved out of
  `CuspFormRegularDifferentials.lean`, where it was a theorem). `IsCurveOver` and
  `HasPrincipalDivisors` stay theorems: they are used with `haveI`, and making them global instances
  would put the whole `Surface.lean` stack in instance search wherever `XH M H` appears.

Two more things W0 owed, found while doing it. The pin's `Matrix.SpecialLinearGroup.mem_sup_zpowers_neg_one_iff`
node had no home in `Matrix` at all — it lived inside the pin-labelled `P2MKcLEVEL` namespace of the
cohomology carrier module, so the fibre-constancy node imported a 775-line CohCarrier module for two
generic group facts; it is now `LinearAlgebra/Matrix/SpecialLinearGroupSign.lean` under
`Matrix.SpecialLinearGroup`, with `zpow_eq_or_of_sq`, `pmSubgroup`, `mem_zpowers_neg_one_SL` and the
`Normal ⟨-1⟩` instance beside it. And the two modules' pin-labelled namespaces
(`P2MKcLEVEL`, `P2MKcXHCount`) are `CohCarrier.LevelTorsion` and `CohCarrier.TorsionOrbitCount`.

## 7. Waves

Order is dependency order; each wave ends green on a targeted build plus its axioms probe. The unit
is new port lines (AJ1 §4).

| wave | content | size |
|---|---|---|
| **W0** | §6: dedup, `XH`/`SH`/`ΛH` home + import cut, the instance | **done**: the mouth's cone is `Uniformization`-free, and the sign facts are homed under `Matrix.SpecialLinearGroup` |
| **W1** | `hC0` (§3): land `periodAlongOf_smul_sub_periodAlongOf_eq_periodOf`; port the pin's row reusing the rows proved here; then the ends-and-chaining layer's remaining ≈155 | **≈1,700**, of which ≈600 is already done; the residue theorem (§3.4) is counted in the separate session |
| **W1a** | the four rows below the pin's row (§3.3, state table) | **done**: 514 port lines, `0 mismatch / 0 missing`, axioms clean |
| **W1b** | the pin's row itself (§3, the node) | **done**: 1,570 lines, `117 ok / 0 mismatch / 0 missing`, axioms clean; the frontier reads 0 needed nodes |
| **W2** | `(C₃)`: transcribe the pin's 871 and take the basis adapter (§2.4) — **not** a rewrite in the dual; then `(C₀)` from the pin's 245 ← 1115, or the log-derivative route (§3.6) | ≈696 + ≈30 (+ the `(C₀)` route) |
| **W3** | `(C₁)`'s exponentiation chain (§2.3) — the wall, `A` and transcribable: 82 ← 1129 ← 553, 771 ← 376 ← 175, then the `C` assembly `193` | ≈2,470 |
| **W4** | the `(U)` assembly (§2.4, ≈127 as the pin's 159, or `C` over the port's spelling); then the count at `X_H` (§4.2), §5's three gaps, the torsion dual (§4.1), and the deletion of the mouth's two hypotheses | ≈127 + §5 + §4 |

The B side is stated twice and the two spellings are one adapter apart; the per-row mapping, the pin
twins' premise fractions and the ordinary port debt below them are
[TOPIC-b-side-spellings](TOPIC-b-side-spellings.md) §3. Read W2/W3's prices there, not off a frontier
read: a port-vocabulary row has no pin node, and the delivered 677 reads as unported.

The reserve shrinks in W4, it does not grow: the interface's `(C₀)`, `(C₁)` and the mouth's two
hypotheses are removed and the rows are stated where they are proved.

**Landing.** W1's scratch goes into the port tree, not into `Reserve/`: it is port-side mathematics
with no pin row, so it carries no `spec-pin:` and is tier 3, the status
`CuspFormRegularDifferentials.lean` has. It lands only when sorry-free. Four modules of it are already
landed (`PeriodSumDivisor`, `AbelFibreSum`, `ResidueTheorem/FromFunctionField`,
`ResidueTheorem/ResidueDivSub`); the port of the pin's row lands beside them with its `spec-pin:`
wire, and the ends-and-chaining layer lands as one descriptive-named module, with no "W1" anywhere in
it.

## 8. Risks

**8.1 The residue theorem** (§3.4) is in another session's hands and is the only large block with an
unknown finish date. It is shared with `(C₀)`, so it is on the critical path twice; if it slips, W1 is
gated on it while everything else in §3 can proceed.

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
python3 frontier.py --target ModularCurve.eventually_abelFibreSumOf_sub_mem_periodLatticeOf --include-leaves --top 14
python3 explore.py ModularCurve.eventually_abelFibreSumOf_sub_mem_periodLatticeOf   # premises, uses, path to the root
python3 frontier.py --target AlgebraicCurve.abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal --top 6
python3 frontier.py --target AlgebraicCurve.exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice --top 6
python3 frontier.py --target ModularCurve.genusFF_xHFunctionFieldBar_le_finrank_cuspForm_gammaH_two --top 6
```

and the three port-side facts that decide questions in a minute each:

```bash
grep -rn "readDifferential" lean/FLTForHuman/ModularCurve/     # 0: the chart never meets tau
grep -rn "CuspForm" lean/FLTForHuman/ | grep "Ω"              # 0: no differential dictionary
cd lean && lake env lean FLTForHuman/AlgebraicCurve/ResidueTheorem/ResidueDivSub.lean
```

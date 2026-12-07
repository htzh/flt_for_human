# WORKORDER AJ1 — closing `Reserve/AbelJacobi/Uniformization.lean`

**Status: execution plan, 2026-12-04; revised 2026-12-05; superseded in part 2026-12-06.** §2 W5 and W6
exist only while the bridge does: the bridge's dictionary is absent, so the two `C` rows are closed on the B
side instead — see [WORKORDER-AJ2](WORKORDER-AJ2-criterion-b-side.md), which also keeps and extends §3's
deletions. The reviewer's correction to W5 — that the
pointwise derivative identity is not yet `SegmentCompatible` — is **adopted and merged into §2 W5**, and that
reviewer entry is retired (§7). The unit is **a row, where its proof comes from, and what it costs**; there is
no node or line accounting, because what a worker needs is the ordering and the source, and what a manager
needs is a price per wave (§4).

Target: [Uniformization.lean](../../Reserve/AbelJacobi/Uniformization.lean), the interface's 45 `sorry`
rows, with its ledger [Interface.lean](../../Reserve/AbelJacobi/Interface.lean) as the index of pin names
and dispositions. Pin `anthropics/fermats-last-theorem@aa2d8b3`, local clone
`~/proj/fermats-last-theorem`; the port's mathlib is `v4.34.0`.

The mathematics is [math/032-abel-jacobi-interface.md](../../../math/032-abel-jacobi-interface.md) and the
design is one vocabulary: the interface is stated and proved **once**, for an arbitrary curve over `ℂ`, and
the modular curve is an instance of it through the differential dictionary. That is the whole reason the
modular side owes no construction (§0.4). Companions:
[../TOPIC-abel-jacobi-port-structure.md](../TOPIC-abel-jacobi-port-structure.md) (the subject) and
[TOPIC-remainder-top-down.md](TOPIC-remainder-top-down.md) (the demand and the two gates). The standard is
[../refactor.md](../refactor.md).

**Status 2026-12-07: the bridge is out, W1/W2 are partly landed, W6 is restated and W5 is retired.**
This order remains the reference for *what a row costs and where its proof comes from* (§1, §4) and for the
rows to delete rather than prove (§3). The state of the rows:

* **Landed.** §2 W1 row 1 (`exists_isThirdKind`, `AbelJacobi/ThirdKindExistence.lean`), the normalization
  (`Normalization.lean`), the `ℍ`-level residue theorem
  (`ModularForms/Analytic/{CuspFormResidue,LevelOneResidue,PeriodicVanishing,SlashInvariantResidueSum}.lean`),
  the fibre-sum constancy node `eventually_abelFibreSumOf_sub_mem_periodLatticeOf`
  (`ModularCurve/Period/AbelFibreConstancy.lean`), the Hecke divisor row `exists_mapDomain_eq_heckeDivHBar_…`
  (`ModularCurve/Period/HeckeAbelJacobi.lean`) — which is W7's own input — and **W7's mouth on the modular
  side**, `ModularCurve/Period/AbelJacobiMap.lean`: `Pic⁰(X_H) ≅ Dual ⧸ Λ` with `(C₀)`/`(C₁)` as
  hypotheses. Row 33 is therefore done modulo those two inputs.
* **Retired: W5, W6 as stated, and rows 26–27.** There is no bridge. The differential dictionary, its
  segment compatibility and the lattice identification are not needed by any live route; the modules
  (`Reserve/AbelJacobi/Bridge.lean`, `CriterionAtXH.lean`, `CurveCriterion.lean`) and §7 of
  `Uniformization.lean` are **kept as the record**, with their headers saying they are retired. W6's rows
  survive but are assembled *directly* from the delivered modular engine — they are the pin's
  `ComplexPlaceDictionaryOf.*` rows, i.e. rows 313 and 133 of
  [PLAN-consumers-clearance](PLAN-consumers-clearance.md) §3 — not transported through `Φ`.
* **To write from this order.** W1 rows 2–5 (the general-curve `(C₀)`, `(C₁)`, `(C₃)`: three of the four
  rows of [WORKORDER-AJ2](WORKORDER-AJ2-criterion-b-side.md) §2.1), W2 (the lattice and `(U)`), W3 (the
  arithmetic rows 11–21), W4 (the correspondence rows 22–25) and W7 rows 34–37. These are **rows to write
  over delivered material**, which is what §1's costing unit already says (`A` transcribe, `B` write from
  math/032, `C` cite the port); §4's projection stands for them and loses W5's ≈550 measured plus its one
  unknown. Which of them each D–S consumer needs, and in what order, is
  [PLAN-consumers-clearance](PLAN-consumers-clearance.md).
* **§3's deletions stand**, and they are why the modular consumers are served by the pin's `ℍ`-engine rows:
  the interface's A-route rows at `X_H` are not the port's route.
* **Correction, 2026-12-07 — W1's `B` labels, and the vocabulary the reserve is written in.** The five
  criterion rows are stated in the reserve's own vocabulary (one datum `IsFunctionField ℂ F`, basis-free
  `abelJacobi`/`periodLattice`), and that vocabulary has **no pin node** — so `frontier.py` can neither
  place those rows nor price their premises, and §4's projection does not cover them. Each of them has a
  pin twin in the pin's coordinate spelling, and the twos are one adapter apart
  (`abelJacobiDiv_apply_basis`, `map_coordinates_periodLattice`), so the `B`/unknown label is not the only
  reading: `(C₃)`'s twin is 871 lines with 5/5 premises ported (**A**, ≈696 + adapter); `(C₁)`'s 677 is
  already delivered as `Normalization.exists_regular_sub_period_mem_two_pi_I_mul` (**C**, ≈20);
  `(C₁)`'s 193 is a three-call assembly in its own pin proof (**C**, ≈60); `(C₀)`'s twin is 245 ← 1115
  (**A**, or the log-derivative route); `(U)`'s is 159 (**A**, ≈127). The exponentiation chain
  (W1 row 2) is `A`, not `B`: 1,129 ← 553, 771 ← 376, transcribable, ≈2,500.
  [TOPIC-b-side-spellings](TOPIC-b-side-spellings.md) has the mapping and the measurements, and
  [PLAN-consumers-clearance](PLAN-consumers-clearance.md) §3 the row set.
  W1 row 1 (`exists_isThirdKind`) is delivered, but in the reserve
  (`Reserve/AbelJacobi/Uniformization.lean:254`, four lines), from the pin row in
  `AbelJacobi/ThirdKindExistence.lean` — not in that module.

## 0. The architecture in five lines

1. The hypothesis is one datum, `IsFunctionField ℂ F`; the surface, its charts, the order dictionary and
   the curve axioms are theorems from it, not assumptions.
2. The port already supplies the analytic content **up to the Riemann frame**: the frame exists
   (`exists_riemannFrameData`, from the ported reciprocity), and the normalization theorem follows from it
   (`exists_regular_sub_period_mem_two_pi_I_mul`).
3. What the criterion still needs on top of that: a third-kind form for a divisor of degree zero
   (Riemann–Roch, plus the vanishing of the residue sum), an exponentiation, and two cheap arguments
   (the fibre argument, the inversion argument). math/032 §5.2, §5.5.
4. The modular side contributes **no construction**: `(C₀)`, `(C₁)`, `(C₃)` at `X_H` are the general three
   read through the dictionary, and `IsFunctionField ℂ (XH M H)` is a hypothesis the consumer supplies.
   So no form on `ℍ`, no multiplier, no `dbar`/Petersson, no GAGA.
5. `(T)`, `(D)`, `(F)`, `(C)` are lattice algebra and the correspondence identity; their consumers need no
   period at all once `(U)` and the criterion are in.

## 1. Where a proof comes from, and how it is costed

Every row carries one of three labels, and a cost in **new port lines**.

**A — transcribe the pin.** The statement is the pin's and the pin's proof is already at the interface's
level. Read `P2M/Sol/S_<the qualified name, every . replaced by _>.lean` in the clone and rewrite it in the
reserve's vocabulary. **Cost = 0.8 × the pin `S_` file's lines.** The factor is measured, not chosen: on the
last wave of this kind (W5 of the A–J delivery) 6,256 raw `S_` lines became 5,021 net port lines after
duplicates and already-ported lemmas were taken out. When one statement is written once and instantiated at
a second field, the second instance is charged its marginal only.

**B — write it from math/032.** Either the statement has no pin row, or the pin's proof reaches for A's own
route (a form on `ℍ`, the multiplier, `dbar`/Petersson, GAGA, the place-dictionary order computations). Do
**not** transcribe that route. The math note is the specification; the pin's `S_` file is at most a
reference for the shape of the statement and for a lemma that is route-free. **Cost = unknown.** A number
here would be a guess about a proof nobody has written; the row's cost is measured when it is written and
reported under §5, gate 5.

**C — cite the port.** A reference, a one-line deduction, or a corollary of rows already closed. **Cost =
the small number given**, justified in the row.

Two hard rules, both already in [../refactor.md](../refactor.md): no translation (the reserve's statement is
the target; the pin's `_complex`/`_jH`/`_gammaH` twins are instances), and no proof-step premises (a row's
hypotheses are its data and the mathematics, never a lemma a proof happens to need).

## 2. The waves

Order is dependency order. Each wave ends green (targeted build, axioms probe) before the next starts; W1,
W4 and W5 may run **in parallel** from day one, W2/W3 wait on W1, W6 waits on W1 and W5, W7 is last.

### W1 — the criterion on a curve (`Uniformization.lean` §4 then §2)

Order inside the wave is the order listed: the third-kind form and the exponentiation are the two new
pieces, and the three criterion rows are the assembly.

| # | reserve row | source | cost | what the proof is / where to look | needs |
|---|---|---|---|---|---|
| 1 | `exists_isThirdKind` | **B** | unknown | math/032 §5.2 step 1 and §3.11: prescribed residues on a divisor of degree zero, sum zero, then Riemann–Roch. No pin row — the pin builds such a form inside each of its two Abel proofs. The algebraic half the port has (RR, prescribed orders for functions); the missing piece is the *differential* form of the residue prescription, the pin's `exists_ordDifferential_ge_neg_one_and_evalAt_eq_of_degree_eq_zero` — read it for the statement, prove it as a lemma here | RiemannRoch, the residue sum |
| 2 | `isPrincipal_of_isThirdKind_period` | **B** | unknown | math/032 §5.2 step 3: exponentiate. Engine is the circle integral, the pin's `Complex.circleIntegral_mul_deriv_div_sub_eq_sum_analyticOrderNatAt` — a mathlib-adjacent computation, write it locally. The pin's `Divisor.isPrincipal_of_forall_pathIntegral_eq_two_pi_I_mul` row is short and route-free: use it as the shape | row 1, `pathIntegral` |
| 3 | `abelJacobi_divisorOf_mem_periodLattice` (C₀) | **B** | unknown | math/032 §5.2 forward: `div x = x^*(0) − x^*(∞)`, the fibres over a path are homologous, so `t ↦ AJ(x^*t)` is locally constant mod `Λ` off the finitely many critical values. The pin's row is the same argument; its surface lemmas are the pin's means, not this row's statements | `abelJacobi`, the place/ord vocabulary |
| 4 | `isPrincipal_of_mem_periodLattice` (C₁) | **B** | unknown | math/032 §5.2: row 1 + the **ported** normalization + row 2. The pin's row is a different route (its own third-kind construction and bilinear relation); read it only for the statement | rows 1–2, the normalization |
| 5 | `exists_degree_eq_zero_and_abelJacobi_sub_mem_periodLattice` (C₃) | **B** | unknown | math/032 §4.4 / §5.5 item 5: a period map is a local homeomorphism and an additive subgroup of a finite-dimensional real vector space with an interior is everything. The port has this pattern at a modular curve (`addSubgroupClosure_range_periodAlongOf_eq_top`), but the general-side inputs are not literally that lemma, so the cost is unknown | `periodLattice_realSpan`, `span_dual` |
| 6 | `abelJacobiClass_eq_zero_iff` | **C** | ≈25 | corollary of rows 3–4 through `Submodule.mkQ` | rows 3, 4 |

### W2 — the lattice and the mouth on a curve (`Uniformization.lean` §2)

| # | reserve row | source | cost | what the proof is | needs |
|---|---|---|---|---|---|
| 7 | `periodLattice_free` | **C** | ≈20 | the frame's finite span makes `Λ` a finitely generated torsion-free `ℤ`-module, hence free | frame |
| 8 | `periodLattice_finite` | **C** | ≈40 | finite generation from the frame's finite span | frame |
| 9 | `periodLattice_finrank` | **C** | ≈60 | `finrank ℤ Λ = 2 * genus`; `finite_and_finrank_regularDifferentials_eq_genus` reads `2g` as `2 * dim V`, the frame's index gives the other side | rows 7–8, RR genus |
| 10 | `nonempty_pic0_equiv_quotient_periodLattice` (U) | **A** | ≈25 | assemble: degree-zero divisors modulo principal; row 3 well-definedness, row 4 injectivity, row 5 surjectivity. The pin's file is 33 lines — transcribe it and read every premise through the rows above | rows 3–5 |

### W3 — the arithmetic off the uniformization (`Uniformization.lean` §3 and §8)

| # | reserve row | source | cost | what the proof is | needs |
|---|---|---|---|---|---|
| 11 | `natCard_torsion_quotient_eq_pow_finrank` | **A** | ≈85 | `#(V/Λ)[n] = n ^ rank Λ`, pin `S_Submodule_natCard_torsionBy_quotient_eq_pow_finrank` (109 raw); lattice algebra, route-free | nothing |
| 12 | `natCard_torsion_eq_pow_genus` (T) | **A** | ≈90 | the hub, pin `S_…abelJacobiCard_genus` (113 raw): `(U)` + row 11 + row 9 | 9, 10, 11 |
| 13 | `exists_nsmul_eq_of_uniformization` (D) | **A** | ≈100 | pin `S_…exists_nsmul_eq` (130 raw): a complex torus is divisible | 10 |
| 14 | `finite_torsion` (F) | **A** | ≈75 | pin `S_…finite_torsion_of_isAlgClosed_of_charZero` (95 raw) | 12 |
| 15 | `abelJacobiCard_of_uniformization` | **A** | ≈30 | the same statement as row 12 at an arbitrary closed field — write once, instance the second field; marginal only | 12, ported descent |
| 16 | `exists_natCast_dvd_ord_of_uniformization` | **A** | ≈210 | pin `S_…exists_natCast_dvd_ord_sub_single_sub_single` (267 raw) | 13 |
| 17 | `exists_nsmul_eq_of_isAlgClosed` | **A** | ≈15 | row 13's second field; marginal | 13, descent |
| 18 | `finite_torsion_of_uniformization` | **A** | ≈15 | row 14's second field; marginal | 14, descent |
| 19 | `moduleFinite_and_free_padicInt_tateModule` | **A** | ≈150 | one statement, two instances (the pin's `jH`/`jOne` pair, 327 + 283 raw, but those are consumers): finite and free from `(T)` plus lattice algebra. **The anchor is not the pin's file size** — the estimate is lattice algebra, and the row must not re-open the Tate module | 12 |
| 20 | `exists_natCast_dvd_ord_complex_of_uniformization` | **A** | ≈100 | pin `S_…_complex` (126 raw) | 16 |
| 21 | `natCard_torsion_prime_of_uniformization` | **A** | ≈50 | pin `S_…natCard_torsion_prime_eq_pow_genus_complex` (61 raw) | 12 |

### W4 — the correspondence layer (`Uniformization.lean` §5)

Independent of W1–W3; start it immediately.

| # | reserve row | source | cost | what the proof is | needs |
|---|---|---|---|---|---|
| 22 | `Correspondence.divisor_mem_degZero` | **C** | ≈10 | degree of a pushforward/pullback of a degree-zero divisor | ported `Divisor.*Along` |
| 23 | `Correspondence.isPrincipal_divisor` | **C** | ≈25 | the pullback of a principal divisor is principal; the pushforward is the norm | same |
| 24 | `abelJacobi_correspondence` | **A** | ≈480 | math/032 §5.4: `AJ(ψ_* φ^* D) = T^*(AJ(D))` in `V*/Λ`, adjunction plus the fibre-sum dual; pin `S_…abelJacobiDiv_correspondence_sub_vecMul_…` (605 raw) is the divisor-level form and route-free. State it with the lattice-stability clause | 22–23 |
| 25 | `correspondenceAction_eq_zero_of_firstKind_action_eq_zero` (C) | **A** | ≈260 | pin `S_…freeAlgebra_lift_correspondence_…_complex` (323 raw); write it once at `[IsAlgClosed 𝕂] [CharZero 𝕂]` | 24 |

### W5 — the bridge (`Uniformization.lean` §7)

The hinge of the plan: without it the modular mouth is not an instance of the general statement. It is **not
one existence theorem**. The row's hypothesis is the path-level `SegmentCompatible`, and that splits into
three packages, of which only the first is analytic:

| package | content | source |
|---|---|---|
| **A** — the dictionary | the `Γ_H(M)` differential equivalence `S₂(Γ_H) ≃ H⁰(X_H, Ω¹)` | math/032 §3.10, §4.1(d); the port has only a `Γ₁` **tensor-level** `X₁` equivalence, so this is new mathematics |
| **B** — the comparison | `ChosenPathComparison`: for the chosen path from the place over `I` to the place over `τ`, the integral of `Φ f` is the segment functional `∫_I^τ f` modulo a period; and `LoopPeriods`: the periods of `Φ` along loops at `pt τ` lie in `Λ_H` | the pointwise derivative dictionary at `pt τ` (package A), then path lifting |
| **C** — the transport | `Φ^*(Λ) = Λ_H`, and the two membership moves it induces | A + B |

**The packages are tight, and that is a theorem, not a design taste.** An arbitrary path between two places
over `ℍ` is the chosen path composed with a loop; `pathIntegral` is additive along `Path.trans` and negates
under `Path.symm`, and both are already ported (`AbelJacobi/Surface`, `CellPeriods`). Hence

```text
SegmentCompatible Φ D  ⟺  ChosenPathComparison Φ D  ∧  LoopPeriods Φ D
```

The reviewer's "path lifting, identification of the lifted endpoint by the deck transformation, comparison of
the lifted path with the chosen segment" is the **loop half** of B — a condition on loops at the places
`pt τ`, not a lift-and-deck development. No global chart-change cocycle appears, and the primitive comparison
is the ported `periodAlongOf_eq_sub` together with `exists_hasEquivariantPrimitiveOf`.

**What is free, measured.** The `⊆` half of `Φ^*(Λ) ⊆ Λ_H` needs **no** dictionary property at all:
loop periods are invariant under conjugation by a path, so `LoopPeriods` at the loops over `pt τ`
(`∫_{c·γ·c⁻¹} = ∫_γ` by `pathIntegral_trans` twice and `pathIntegral_symm`) covers loops at *every*
place. In particular `pt` need not be onto the places — and it is not:
`ComplexPlaceDictionaryOf.exists_pt_eq_of_mem` assumes `0 ≤ P.ord x` for the `j`-function `x`, so the
cuspidal places are excluded, and they cannot all be included because `x` is transcendental. The
`⊆` half costs five lines on top of that observation (`Submodule.map_le_iff_le_comap` + `span_le`).

**What is not free, measured.** Two things, and only the first is analytic:

1. **The dictionary is absent at the level a path integral reads.** The port mentions no first-kind
   differential of a modular curve at all. The `Γ_H` Eichler–Shimura it does have
   (`CohCarrier.exists_eichlerShimura_H1_gammaH`) is the period map into parabolic cohomology, not
   `H⁰(X_H, Ω¹)`; `X1/RegularDifferentialsCuspForm` is `Γ₁` and tensor level; `LevelN/Differentials` is an
   injection at full level and the opposite direction. Nor can the chart be recovered from the dictionary's
   own data: `mem_pt_iff` and `meromorphicOrderAt_realizeOf` are order and valuation data, which fix a chart
   reading only up to a unit, while `pathIntegral` is computed from the *value* (`Place.readDifferential`).
2. **The `⊇` half needs the segment identity *without* a correction**, and that identity is no longer the
   unknown: it is proved from three named dictionary properties, listed below. What remains unknown is the
   dictionary that satisfies them.

The exact form is the **chosen normalisation strategy**, not a necessity theorem. State it as
`SegmentPathsProjected`: every segment `τ₀ → τ₁` of `ℍ` projects to a path `σ` of the place space with
`∫_σ Φ f = ∫_{τ₀}^{τ₁} f` exactly; then `Λ_H ≤ Φ^*(Λ)` follows by `span_le` on the generators `periodOf γ`
(`pt (γ•I) = pt I` makes the projected segment a loop), and the loop half gives the reverse inclusion. The
weaker comparison **modulo `Λ_H`** — the exact period corrected by a correction `l ∈ Λ_H` — is what
`SegmentCompatible` already gives, and it does not give the inclusion: `l` ranges over the very lattice whose
generators have to be produced. Choosing `l = 0` is the strategy; it is not a claim that no other supplier
could exist.

The segment identity reduces to three properties of the dictionary, each a named obligation, and all three
are about *values*, not orders:

| obligation | content |
|---|---|
| `PlacePathOfSegments` | the places of a straight segment form a `Path` of the place space |
| `ChartsReadSegments` | at a place over `τ(t₀)`, the chart reads a neighbouring place over `τ(t)` as `τ(t)` |
| `ReadDifferentialNormalized` | in the chart at the place over `τ`, `Φ f` reads as `f` — i.e. `Φ f = pt^*(f dτ)` |

With them, `segmentPathsProjected_of_dictionary` is the local computation the reviewer anticipated: `t ↦
F (segmentPath τ₀ τ₁ t)`, for `F` an equivariant primitive of `f`, is a primitive of `Φ f` along the
projected path (`IsPrimitiveAlong`), so the integral is the endpoint difference and the fundamental theorem
of calculus finishes. No global chart-change cocycle appears. Measured: 59 lines.

So W5 has **one** obligation left, the dictionary's pullback normalisation, and it is not provable from the
port — a `Γ_H` Hodge-side Eichler–Shimura isomorphism with `ℍ`-coordinate charts is new mathematics, and the
pin has no statement to transcribe. Measured sizes: row 27 ≈110 lines and closed; the split and the `⊆` half
≈140; the dictionary-to-segment computation and the assembly ≈120.

Rows:

| # | reserve row | source | cost | what the proof is | needs |
|---|---|---|---|---|---|
| 26 | `exists_segmentCompatible_dual_map_periodLattice_eq` — packages A, B, C | **B** | unknown (the dictionary only) | **Open.** Proved from `ExactBridge` = (a dictionary with the three obligations above) + `LoopPeriods`; the row is the single theorem `exists_segmentCompatible_dual_map_periodLattice_eq_of_exact`. The port's part is done; the dictionary it quantifies over is not | ported `periodAlongOf`/`periodLatticeOf`, `CellPeriods`, `exists_hasEquivariantPrimitiveOf` |
| 27 | `abelJacobi_mapDomain_eq` | **C** | ≈110 measured | the map-level form, and it is **bookkeeping**: `mapDomain` as the finset sum of point divisors, `abelJacobi` on a single, and the `τ`-sum of the chosen-path corrections. Closed, and unconditional | — |

The split itself is **not a reserve row** and carries no row number: it is ≈140 lines of the ported path
calculus (`pathIntegral_trans`, `pathIntegral_symm`, `periodAlongOf_self`, `periodAlongOf_eq_sub`) plus the
path decomposition, and it is what makes row 27 unconditional and row 26 a single conditional theorem.

**Where this lives.** Row 27, the split, the `⊆` half, the three obligations and the conditional row 26 are
in `Reserve/AbelJacobi/Bridge.lean` (546 lines, no `sorry`, and every theorem there is
`[propext, Classical.choice, Quot.sound]`-clean). Row 26 itself stays in
`Reserve/AbelJacobi/Uniformization.lean` as the interface's statement until the dictionary is ported; the
ledger `Reserve/AbelJacobi/Interface.lean` points its `stated` dispositions at the two new modules.

### W6 — the criterion at `X_H` and (M) (`Uniformization.lean` §6)

**No new analysis may enter this wave.** Every row is a transport through W5. They are proved in
`Reserve/AbelJacobi/CriterionAtXH.lean` (255 lines, no `sorry`), which also carries the one computation of
the wave, row 32.

| # | reserve row | source | cost | what the proof is | needs |
|---|---|---|---|---|---|
| 28 | `abelJacobi_mem_periodLatticeOf_of_isPrincipal` (C₀ at `X_H`) | **C** | ≈40 | W1 row 3, read through `Φ` and row 27 | 3, 26, 27 |
| 29 | `isPrincipal_of_periodAlongOf_mem_periodLatticeOf` (C₁ at `X_H`) | **C** | ≈40 | W1 row 4, read through `Φ` and row 27 | 4, 26, 27 |
| 30 | `exists_periodAlongOf_sub_mem_periodLatticeOf` | **C** | ≈30 | the ported `addSubgroupClosure_range_periodAlongOf_eq_top` read in the `c`-language (the period sums are the range of one additive map), then the degree-one correction at `I`: add `single I (-deg)`, which fixes the degree and adds `(-deg) • ∫_I^I = 0` because `periodAlongOf Γ τ τ = 0` | ported |
| 31 | `nonempty_pic0_equiv_quotient_periodLatticeOf` (M) | **C** | ≈40 | W2 row 10 at `X_H`, with `Φ` identifying the lattices | 10, 26 |
| 32 | `mem_periodLatticeOf_of_forall_eq_neg_conj` | **C** | ≈75 measured | math/032 §2.1, and **every input is ported**: the conjugate cusp form `CuspForm.ConjInvolution.conjOf` with `conjOf_apply` (so a `Module.Dual` can be pinned on all of `S₂(Γ_H)`, which is the only subtlety), the reflection lemmas `J_smul_sl_smul`/`J_smul_I`, the `J`-involution of `Γ_H` (`CohCarrier.jConjSL_mem_GammaH`), the period law `periodAlongOf_eq_neg_conj_periodAlongOf_J_smul` and its Γ_H form `CohCarrier.EichlerShimuraGammaH.periodOf_jConj`. Those were scattered across `PrimitiveFormExistence` and `WeightTwoCohomology` (two of them `private` there) and are now promoted to one home, `ModularForms/ConjInvolution` (12 ok / 0 mismatch on the statement checker), which the reserve imports. What has to be written is only the span induction `u ∈ Λ_H ↦ ∃ v ∈ Λ_H, ∀ g, v g = -conj (u (conjOf g))` and the determinacy of `u'`. No form on `ℍ`, no multiplier, no GAGA | ported `ConjInvolution`, `periodOf`, `jConjSL_mem_GammaH` |

**Statement correction at `X_H`.** Rows 28, 29, 30 and 31 carry `IsFunctionField ℂ (XH M H)`, the one datum
the interface is stated from (§0.4): rows 28 and 29 because they go through row 27, row 30 because the degree
correction uses that a place of a curve over `ℂ` has degree one, and row 31 because `(U)` is stated from it.
The interface wrote them without it only because their bodies were `sorry`. Row 32 is lattice algebra on
`Λ_H` alone and carries nothing.

If any row here needs a form on `ℍ`, a multiplier, or GAGA, **stop and report**: the bridge (W5) is
under-stated, and that is the finding, not a licence to write A's route.

### W7 — the mouth and its operators (`Uniformization.lean` §6, arithmetic model)

The pin's mouth proof assembles the three interface rows and the ported Hecke inputs; transcribe it with
its premises replaced by W1/W5/W6. If it reaches for the place-dictionary order rows
(`two_mul_ramification`, `heckeDivHBar_single_pt`, `realizeOf_deriv`), **stop and report**: the mouth's own
content is the four operator clauses, and that material belongs to the dictionary's subject.

| # | reserve row | source | cost | what the proof is | needs |
|---|---|---|---|---|---|
| 33 | `exists_equivariant_pic0_quotient_periodLatticeOf` | **A** | ≈650 | pin `S_ModularCurve_exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf` (817 raw): one bijection carrying all four operator clauses, the clauses as the four `def`s already in the reserve, each an instance of row 24 at its correspondence | 24, 31, 32 |
| 34 | `exists_injective_addMonoidHom_pic0_quotient_periodLatticeOf` | **C** | 0 | the injective half of row 33; the pin has no ℂ-level injective row. If it is a proof step of 33 rather than a statement anything reads, inline it into 33 and delete it — that is the "no proof-step premises" rule | 33 |
| 35 | `exists_injective_addMonoidHom_JH_quotient_periodLattice` | **A** | ≈240 | pin `S_…_jH_quotient_periodLatticeOf` (302 raw): the ℚ̄ form; the descent is ported | 34 |
| 36 | `exists_heckeEquivariant_tateModule_tensor_periodLattice_JH` | **A** | ≈520 | pin `S_…_linearEquiv_tateModule_jH_padicInt_tensor_periodLatticeOf` (653 raw): the Tate module against the lattice, Hecke-equivariantly, in the pin's period-functional coordinates | 35 |
| 37 | `…_JH_charInvolution` | **A** | ≈200 | the same with the complex-conjugation clause; `complexConjugation` is ported. Marginal to 36 | 36 |

## 3. Rows to delete, not to prove

| row | why not |
|---|---|
| `exists_slashInvariant_residue_eq` | A's route: the third-kind form on `ℍ`. The criterion at `X_H` is W6 |
| `exists_meromorphic_mul_eq_of_thirdKind` | A's route: the exponentiation with a multiplier |
| `exists_cuspForm_mul_exp_periodOf_eq_one` | A's route: the multiplier-killing cusp form |
| `exists_realizeOf_eventuallyEq_of_meromorphic` | A's route: GAGA for `X_H` |
| `nonempty_torsion_equiv_zmod` | the `(ℤ/n)^{2g}` packaging; no consumer |
| `finite_torsion_xH`, `natCard_torsion_xH` | no demand row reaches them; the count's pin proof is the Riemann form |
| `exists_weilPairing_of_divisible` | the pairing subject, not Abel–Jacobi; its premises are `DivisorialWeilPairingData` rows |

## 4. Cost projection

**The unit is new port lines.** The supplied base is not counted: `AlgebraicCurve/AbelJacobi/*` (5,942
lines), `ModularCurve/Period/*` (6,369), `ModularCurve/ComplexPlaceDictionary*` (2,136) and the ported
`XH/*`, `Pic0/*`, `WeilExchange/*` machinery are cited, not rewritten.

| wave | rows | ported (est.) | developed | note |
|---|---:|---:|---|---|
| W1 criterion | 6 | ≈25 | **5 unknown** | the third-kind form, the exponentiation, C₀, C₁, C₃ |
| W2 lattice + `(U)` | 4 | ≈145 | — | off the ported frame and rank |
| W3 arithmetic | 11 | ≈920 | — | pin transcriptions, route-free |
| W4 correspondence | 4 | ≈775 | — | one identity plus its faithfulness consequence |
| W5 bridge | 2 | ≈550 measured | **1 unknown** | no pin row. Row 27 closed; the split and the `⊆` half ≈140; the dictionary-to-segment computation and the assembly ≈120; the unknown is the pullback-normalised `Γ_H` dictionary, i.e. the three named obligations of §2 W5 |
| W6 criterion at `X_H` + (M) | 5 | ≈255 measured | — | four transports through W5, plus the conjugation computation of row 32 (≈75 measured) |
| W7 mouth | 5 | ≈1,610 | — | the pin's 817/302/653 transcriptions |
| **total** | **37** | **≈4,280** | **6 unknown** | plus the 8 rows of §3 deleted |

Reading of the projection:

* **≈4,280 new port lines in six of the seven waves**, with W3 + W4 + W7 carrying 90 % of it (≈3,305).
  The estimate is 0.8 × the pin file for each A row and an explicit marginal for the second-field
  instances; if the factor is 20 % off the ported total moves by ≈730, and W3/W4/W7 are where to
  re-measure first.
* **Six rows are unknown, and they are the whole of the risk**: W1's five (the criterion on a curve) and
  W5's one (the `Γ_H` dictionary; W5's other row is bookkeeping, §2 W5). They are also the two waves with no
  pin counterpart at the interface's level, which is why they cannot be priced from the pin — the pin's
  route to them is A's route.
* **The first delivery is cheap on this scale**: W1 + W2 is ≈170 ported lines over five developed proofs,
  and it unblocks W3, at the end of which the four arithmetic consumers (126, 327, 283, 95) land. W5 is
  the single item to schedule earliest, because W6 and W7 both wait on it and neither can start without it.
* One row (19) is charged ≈150 rather than by its pin anchors (327 + 283), because the pin's two rows are
  consumers of the interface and the port's proof is lattice algebra; the estimate says so.

## 5. Per-wave gates

1. the wave's rows are stated at the reserve's statement, proved, and `#print axioms` is
   `[propext, Classical.choice, Quot.sound]`;
2. the reserve's copy of each row is **deleted** in the same touch — the reserve shrinks, it never grows;
3. a new module either carries its own `spec-pin:` wire (for an A-row: the pin's two files) or it is the
   reserve; a delivered consumer in an unwired module is a defect;
4. targeted build only, one module at a time, no tree build; `dedup.py` on the touched directory reads
   0 clusters;
5. report, per wave, which rows closed, which are blocked, and on what — and for an unknown row, the
   measured size once it is written.

## 6. Reading list, by wave

| wave | math | port (cite, do not re-prove) |
|---|---|---|
| W1 | §5.2 (the criterion), §4.4 (the shared inversion argument), §5.1(b) | `AbelJacobi/{Surface,PathIntegralCalculus,PrimitiveAlong,Normalization,PeriodLatticeReal}` |
| W2 | §5.1(c), §5.3 | `AbelJacobi/{Frame,FrameExistence,PeriodLatticeSpan}`, `Genus/` (genus = `dim V`) |
| W3 | §3.8, §5.3, §6.6 | `Pic0/{Torsion,BaseChange,BaseChangeDescent}`, `Genus/ConstantFieldExtension` |
| W4 | §5.4 | `Differential/{CorrespondenceRegular,PushPull}` |
| W5 | §3.10, §4.1(d), §4.5 | `AbelJacobi/{Surface,PrimitiveAlong}` (the path calculus the reduction uses), `ModularCurve/Period/*`, `ComplexPlaceDictionary*`, `ComplexPlaceDictionaryPoint` (`exists_pt_eq`, the cusp gap in §2 W5), `X1/RegularDifferentialsCuspForm` (the `Γ₁` tensor equivalence, not the dictionary) |
| W6 | §4.2, §4.3, §2.1 | `XH/Inputs`, `XH/Operators`, `Period/ParabolicHoms*`, `EichlerShimura/PeriodOf` (the conjugation law), `ModularForms/ConjInvolution` (the conjugate form, its reflection lemmas and the Γ_H period law — promoted there for this row), `CohCarrier.jConjSL_mem_GammaH` |
| W7 | §2.1 (the mouth), §5.4 at the four correspondences | `XH/{FunctionField,Inputs,Operators}`, `GaloisRep/Defs/ComplexConjugation` |

The ledger ([Interface.lean](../../Reserve/AbelJacobi/Interface.lean)) carries the pin name, the pin's `S_`
file and the disposition for each pruned-set obligation. This plan supersedes the ledger's dispositions
where they differ: its `route` entries are either replaced by our own proofs (W1, W5) or deleted outright
(§3). A worker who finds a disagreement reports it rather than following the ledger silently.

## 7. Reviewer feedback — corrections required before execution

The provenance-first structure is the right one, and the central conclusion stands: **A's analytic engine
need not be ported once the general criterion and a genuine `Γ_H` bridge are available.** The schedule still
has three dependency defects and two acceptance gaps. Do not execute it unchanged.

The former 7.1 — that W5 does not yet contain the whole bridge proof — is **adopted and merged into §2 W5**,
which now carries the three packages, the reduction `SegmentCompatible ⟺ ChosenPathComparison ∧ LoopPeriods`,
the segment identity proved from the three dictionary obligations, and the measured obstruction. It is
retired here so that it is not read twice.

A follow-up review of W5 narrowed the target further: the residual is the dictionary's pullback
normalisation, and the exact segment identity is the chosen normalisation strategy rather than a necessity.
§2 W5 is written in that language. Its conclusions are **not** merged as closed — the reserve row is open —
so nothing is retired on their strength.

### 7.1 W7 needs an operator-dictionary wave

Rows 24, 31 and 32 do not close the modular mouth. The pinned Hecke proof uses
`ComplexPlaceDictionaryOf.exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf`, whose
proof invokes `heckeDivHBar_single_pt` — precisely the order-dictionary dependency the work order's stop
rule already names.

The general `abelJacobi_correspondence` does not, by itself, identify:

* the correspondence's divisor action `C.divisor` with `heckeDivHBar`;
* its differential action with the concrete Hecke operator.

Conjugation is semilinear and is not an instance of the `ℂ`-linear `Correspondence` interface either.

Add a separate operator-dictionary wave covering:

1. the Hecke divisor equality;
2. identification of the correspondence's differential action with the named Hecke operator;
3. semilinear conjugation transport;
4. all four lattice-stability arguments (Hecke/diamond already ported, conjugation as the new computation).

W7 depends on that wave and on W6. The mouth should then be assembly over a proved bijection, not a new
operator construction.

### 7.2 W3's divisibility and Tate dependencies are in the wrong order

The pin proves complex `ord` divisibility directly from `(C₁)` and `(C₃)`, descends to the general `ord`
row, and then consumes that general `ord` row in general `Pic0.exists_nsmul_eq`. Therefore:

```text
row 20 (complex ord) → row 16 (general ord) → row 17 (general Pic0 divisibility)
```

Row 13 may precede row 20, but row 16 cannot be a transcription needing only row 13, and row 17 is not a
trivial second-field instance of row 13.

Row 19 must depend on the **general** `abelJacobiCard_of_uniformization` (row 15), not only on the
complex torsion count (row 12). Revise the dependency column and the wave gate accordingly; the
0.8-line estimates are secondary to this ordering.

### 7.3 The `ℚ̄` conjugation supplier is missing

The named pin proof for the 302-line arithmetic model contains the Hecke and diamond clauses only. The
reserve also requires `complexConjEquivariant_JH`, so row 35 needs the separate pin row

`ModularCurve.exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf_complexConjugation`.

Row 37 must use the pin's char-involution proof, which imports that conjugation supplier, rather than
being presented as a marginal consequence of row 36 alone. Update the reading list and dependency graph.

### 7.4 Deletion and acceptance gates

* The four A-engine deletions in §3 are justified **only after** the corrected W5/W6 route is complete.
  Until then they conceal, rather than retire, the modular analytic obligation.
* `exists_weilPairing_of_divisible` should be **relocated to its consumer work order**, not simply
  deleted: math/032 still lists the pairing family as a demand consumer, with divisibility supplied by
  AJ-3 and the pairing data by the pairing subject.
* `Interface.lean:430-445` still has `stated` dispositions pointing to the multiplier/GAGA rows that §3
  deletes. Rewrite those dispositions to the general-criterion route, and check reverse importers before
  deleting the corresponding reserve rows.
* Acceptance must include a dependency check that each deleted obligation has a named replacement proof
  and a consumer work order, not only a clean build of the files that remain.

With these corrections, the work order's central simplification is preserved: no `ℍ` third-kind form, no
multiplier, no `dbar`/Petersson development and no GAGA are needed. The two places where that reduction
has a real cost are the full path-level `Γ_H` bridge and the operator/conjugation dictionary, and they
must be scheduled explicitly.

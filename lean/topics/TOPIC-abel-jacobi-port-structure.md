# Two uniformizations of one Jacobian — the port structure of the complex-analytic Jacobian layer

**Status: the single view (2026-11-30).** This note states the current understanding once; revise it in
place, do not append dated revisions. Every figure is the pin's (`anthropics/fermats-last-theorem@aa2d8b3`)
read through `tools/deps` on the port's `mathlib v4.34.0` tree.

## 0. What the subject is

The complex-analytic Jacobian layer: the uniformization `Pic⁰ ℂ F ≃+ (Fin g → ℂ) ⧸ L` of a curve `F/ℂ`,
the Abel–Jacobi map onto it, and the arithmetic that reads torsion off it. The pin proves it **twice**,
for two classes of curves, in two developments that share nothing above their prelude:

| | **A**, the modular route | **B**, the Riemann-surface route |
|---|---|---|
| the curve | a modular curve `X_H` / `X₁(N)` | any curve with a charted space |
| the object | periods of cusp forms over the `Γ_H`-quotient | periods of holomorphic differentials over dissected loops |
| the mouth | `…exists_injective_…_jH_quotient_periodLatticeOf` (302, 5 proof premises); the `ℂ` assembly has `hinC` plus four stability hypotheses | `…exists_addEquiv_quotient_submodule_complex` (33 lines, fan-in 1, two proof premises: charts and the charted-space mouth) |
| the body | ≈57k unported (127 nodes) | ≈44k unported (61 nodes) |

Both are **wide bodies with narrow mouths**: one statement to enter, 40k+ lines behind it. The payout —
what is reachable only through the subject — is 210 nodes / 116,825 lines, of which 197 / 106,462 are
unported; inside the D–S cone it is 44 nodes / 30,570 (`ds_prunable.py`).

## 1. The two developments

**B.** Dissect a compact Riemann surface into radial cells (`CellDissection`), integrate holomorphic
differentials over the loops (`pathIntegral`, residue identities), record the periods in
`pathPeriodLattice`, and conclude: there is a free `ℤ`-lattice `L` of rank `2g` with
`Pic⁰ ℂ F ≃+ (Fin g → ℂ) ⧸ L`. The wrapper is 33 lines with two proof premises and one direct citer. Behind it:
B0 (complex prelude), B1 (dissection — `exists_pairedCellFamily` alone is 4,730 lines), B2 (the
Abel–Jacobi divisor/vector), and the arithmetic hub `abelJacobiCard_genus` (113 lines, fan-in 12).

**A.** For `Γ ∈ {Γ₀(N), Γ_H}`, build the same uniformization out of cusp forms: `periodAlongOf`
integrates a cusp form along a geodesic in the fundamental domain, `periodLatticeOf` collects the
periods, `isParabolicHom` is the period functional, `ComplexPlaceDictionary{,Of}` carries the
order-level curve dictionary (12.6k of A's 52k), and the assembly states `Pic⁰ ≃ … ⧸ periodLatticeOf`,
Hecke-equivariantly. Its usable top is `…_jH_quotient_periodLatticeOf` (302, 5 premises), feeding
`…tateModule_jH_padicInt_tensor_periodLatticeOf` (653) — the Tate module ≅ lattice ⊗ `ℤ_[p]`,
Hecke-equivariantly — `ModularCurve.finite_torsion_jOne` (80, all premises in A) and a rational-Hecke
independence lemma.

**Weight 2 is not a convention.** At weight `k` the invariant object is `f (dτ)^(k/2)`; only `k = 2`
gives a 1-form to integrate over a 1-cycle, and only then does a primitive satisfy `F ∘ γ = F + c(γ)`,
which is what makes `periodOf` additive and `periodLatticeOf` the image of `Γ`. A's route exists at
weight 2 only, and there `V ≅ S₂(Γ)` is the one weight at which its carrier and B's `H⁰(Ω¹)` are the
same space ([aj/TOPIC-translation-a-b.md](aj/TOPIC-translation-a-b.md) §2).

**The conclusions are not the same theorem, and generality is not comparable.** B is more general in
the curve and far weaker in the conclusion: it names no cusp form, no Hecke operator, no Tate module.
A carries the Hecke action, contains all torsion (`∀ y, IsOfFinAddOrder y → y ∈ u.range`), and
identifies the Tate module with the lattice. Getting A's statement from B would need three comparisons
that exist nowhere in the pin: (i) B's `L` equals `periodLatticeOf` — the periods of the Abel–Jacobi
map are the integrals of the holomorphic differentials, i.e. the cusp forms; (ii) the Hecke action on
`periodLatticeOf`, Hecke-equivariantly; (iii) `TateModule ≅ periodLatticeOf ⊗ ℤ_[p]`. A develops
exactly those three as its content; B develops none of them. That is why they are two developments —
and it is the whole of §3's question whether a port should still state them as one.

**Who consumes what.** A's Tate identification has five citers, all weight: the p-adic Galois module
`CuspForm.exists_padicGaloisModule_heckeRingH_two_frobenius_relation` (859, the object the D–S
construction is built on), the parabolic-homs duality, the characteristic-polynomial comparison, the
`tateGenOpH` monic relation, and the `twoCuspGenMod` endomorphism. B's are the arithmetic hub (fan-in 12)
and, outside the cone, `DrinfeldCurve.abelJacobiCard_drinfeldFunctionField` (288). The two developments
meet in the arithmetic facts they both prove.

## 2. What the D–S column needs, door by door

The column does **not** need B's general uniformization. A proves the torsion finiteness and the Tate
identification, and the pinned pair `moduleFinite[_and_free]_padicInt_tateModule_j{One,jH}` reaches B only
through the hub — which A's 653 identification replaces at the pair's consumers,
statement-compatibly: both give `Module.Finite ∧ Module.Free` of the Tate module.

What the column **does** need from B is one 126-line statement. B enters the D–S demand through **two
doors**, and there is no third (measured on the 859's own demand, 546 nodes / 211,511 lines):

* the **arithmetic door**: the 327 row → `abelJacobiCard_genus` (113 lines standing for 298 nodes /
  163,214, i.e. B's whole body). Closing it is the swap above.
* the **analytic door**: `AlgebraicCurve.Place.exists_natCast_dvd_ord_sub_single_sub_single_complex`
  (126) → `Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice` (193) → the reciprocity and
  dissection chain down to `exists_pairedCellFamily` (4,730). **The pin has no A-side restatement of
  this one Place statement**; closing it is P2 work (§7).

Together the doors carry 77 nodes / 48,625 lines: closing the arithmetic door leaves 75 B nodes /
43,259 still demanded, closing both leaves 18 / 1,496. In the cone the prunable 44 / 30,570 decompose as
29 / 24,391 of B, 9 / 3,228 of A's own Abel theorem (cut only because the `abelJacobi` pattern cannot
tell the two theorems apart) and 6 / 2,951 of the hub and the `abelJacobiDiv` correspondence.

So "is B needed for D–S?" has one honest answer: **not its general theory, but its dissection — unless
that one `Place` statement is proved against `periodLatticeOf`.** That is the cone's sufficiency
question: the remaining prune-held rows include 126 and 95, whose only in-pin proofs go through B's
core, and 322 until its consumer step is rewired onto the differentials ↔ cusp-forms transport
([deligneSerre/TOPIC-remainder-top-down.md](deligneSerre/TOPIC-remainder-top-down.md) §3.3).

## 3. The standard: one vocabulary

The subject is one mathematics stated twice. The port's standard is **one definition per object, one
proof per statement**: where the pin states the same object in two spellings to suit two proofs, the
port states it once and derives the case; where it states genuinely different mathematics, that is
stated once too, in its own vocabulary. This is not a line-count standard. A route that writes *more*
lines to avoid a second definition of the uniformization is the one the standard asks for; what a port
must not do is carry two parallel developments over one subject because the pin did.

§4 lists the four places where the pin states one object twice; §5 is the hard part — Abel's theorem
itself; §6 is the floor both halves stand on, and the one factoring worth building across the boundary.

## 4. The four duplications

| # | one notion, two definitions | which one should live | what goes | what the bridge costs |
|---|---|---|---|---|
| 1 | **the path integral**: `periodAlongOf` (interval integral along the geodesic) vs `pathIntegral` (`if ∃ g, IsPrimitiveAlong ω γ g then g 1 − g 0 else 0`) | one general integral interface with a modular presentation; replacing B's integral wholesale is **not** settled | the pin's separate primitive/jump/cotree/Kirchhoff and residue developments only after a proved replacement | the pointwise derivative/segment dictionary; no global chart-change cocycle |
| 2 | **the period lattice**: `periodLatticeOf Γ : Submodule ℤ (Dual ℂ (CuspForm Γ 2))` vs `pathPeriodLattice b : Submodule ℤ (Fin n → ℂ)` | the general basis-free `periodLattice` in `Reserve/AbelJacobi/Uniformization.lean`, with `periodMatrix` and `periodLatticeOf` as presentations | B's coordinate lattice as a second object | `CuspForm Γ 2 ≅ FirstKind` plus **segment compatibility of the maps**; lattice equality is a corollary, not the bridge |
| 3 | **the reciprocity / H₁ generation family**: A's ≈4,025 (winding pairing, Petersson) vs B's ≈3,628 (loops, cycle decomposition) | a shared construction schema with its duality input as a parameter; the two inputs are **not one theorem** | no deletion of A's input is established | 2's map-level bridge, plus a proved relation between parabolic-functional duality and the bilinear relation |
| 4 | **the genus**: the rank node (80) counts `2g` on the torus and against the algebraic cardinality | the `IsCurveOver`/RR route (17–28 lines per field) | the counting argument (81 + 144) and the coupling that keeps both routes alive | `dim S₂ = g` written once: one inequality from RR, the other from the differential side |

Items 1–3 share one bridge, which is why they fall together: the `Γ_H` cusp-form ↔ first-kind
differential identification and the path-level `SegmentCompatible` statement in the corrected reserve
interface. The pointwise derivative dictionary is required; a global honest-integral/chart-cocycle
rewrite is not. Item 4 is independent and short.

Two things that are **not** duplications, however similar they look: the order-level dictionary
(`realizeOf`, `mem_pt_iff`, `meromorphicOrderAt_realizeOf`) and B0's manifold-level `∃ ChartedSpace …`
answer different questions — orders versus integrals; and the `jq` column's ψ(N)/relative-index/Φ_N
machinery has no RR route at all. Neither is a subject duplication.

The duplication is an artefact of how the pin was written, not of the mathematics. B's body is 44k
rather than 34k because `pathIntegral` is a choice-form definition, and A's re-derivations are the pin
writing the same field a second time. Nothing in the mathematics forced either.

## 5. The hard part: Abel, two fillings of one field

Both halves state `principal ⟺ AJ ∈ L` in the same three-statement arrangement — a forward implication,
a converse, and a third statement that is the *engine* of the converse and is cited by nothing else.
The shape is identical; **every object inside is different**:

| | A, at `Γ_H` / `xHFunctionField M H` with `D : ComplexPlaceDictionaryOf Γ_H _` | B, at an arbitrary curve `F / ℂ` |
|---|---|---|
| `L` | `periodLatticeOf Γ`, spanned by `periodOf γ = periodAlongOf Γ I (γ • I)` for `γ ∈ Γ` — no basis, no `n`, no genus | `pathPeriodLattice b`, spanned by `pathIntegral (b i) γ` over all loops at all base points; `b : Fin n → Ω[F⁄ℂ]` |
| the summand | an interval integral `∫₀¹ f (segmentPath τ₀ τ₁ t) · (τ₁ − τ₀)`; evaluation is `rfl` | a choice over an existence, `if ∃ g, IsPrimitiveAlong ω γ g then g 1 − g 0 else 0` |
| AJ | a functional, `∑_τ c τ • periodAlongOf Γ I τ`, with `c : ℍ →₀ ℤ` upstairs | coordinates, `∑_v (D v) • (fun i => pathIntegral (b i) (some path P₀ → v))`, with `D` downstairs |
| the engine | names the witness (meromorphic, `Γ`-invariant, bounded at the cusps, prescribed orders) — a *strengthening* of the converse | constructs a third-kind differential with prescribed residues — an *engine* |

A bridge therefore pays, in order: the divisor transport (cheap — `hdeg` follows from degree 0 and
`Place.deg_eq_one_of_isAlgClosed`, 13 lines, ported); the base-point bookkeeping (`pt_smul` closes the
geodesic); the **map-level integral identification**, which has no node in the pin and is prior to any
lattice comparison. In the reserve vocabulary this is `SegmentCompatible`: every projected segment's
path integral agrees with the modular segment integral modulo a period. The induced lattice equality
comes next. The pin's separate `A ⊆ B` and `B ⊆ A` spanning work (A's
810 + 1,052 + 596 + 874 + 693 ≈ 4,025 of row-2 machinery plus the 267-line basis theorem) is a cost
of the two developments, not a substitute for the map-level bridge.

Two conclusions. (a) **No Abel statement needs a rank**: B's converse quantifies over any
`b : Module.Basis (Fin n) ℂ regularDifferentials`, so `n = g` is discharged by the ported
`finite_and_finrank_regularDifferentials_eq_genus` (220); rank is wanted only for B's *mouth*, which
asserts `finrank ℤ L = 2 * g`. (b) Deriving one development from the other is a *deletion at one
modular curve*, not an implication between them: it keeps one canonical period lattice and map instead
of two at `Γ₀(N)`. Item 4 and the pin's two-route rank count become lattice algebra; item 3 is **not**
deleted without a separate common duality theorem. The two Abel fillings remain different statements.

Under §3's standard the question is narrower and better posed: can the port state the **field** — the
neutral core of "principal iff the Abel–Jacobi value is a period" — once, with A's dictionary and B's
dissection as two fillings and A's `periodLatticeOf` an instance of the quotient? The translation
note's answer is that the identifications are pointwise (a derivative dictionary at `pt τ`), needing
neither the honest-integral decision nor a chart-change cocycle, and that the result must be split into
a neutral core and a modular refinement, with Abel as a field rather than a biconditional at one curve
([aj/TOPIC-translation-a-b.md](aj/TOPIC-translation-a-b.md) §5, §9). That is the target the pin does not
contain; the study priced in the decision note is what decides whether the port can reach it.

## 6. The floor, and the one cross-route factoring

The halves' closures intersect in 113 nodes but only **19 unported / 1,118 lines**, and none of it is
either half's subject: the `Place`/`Divisor`/`RiemannRoch`/`regularDifferentials` tops, the shared
prelude, and two `Complex` residue lemmas. The intersection's own top is 19 nodes, 10 of them already
ported. Port those and *everything* the two halves have in common is in the port; between the floor and
the endpoints the bodies are disjoint, and they meet again as *supplies* at exactly one node — the 859
— which is where §2's two doors hang.

One possible factoring across the route boundary is the analysis both halves hand-rolled:
A's `dbar`/Stokes family on the modular fundamental domain (2,313 unported lines of its 9 `Complex.*`
nodes / 2,624) and B0's circle-integral family (2,080) are two copies of "Stokes on a bounded domain",
≈1–1.5k to write once. It is useful to B's surface calculus, but is **not** a prerequisite for the
translation bridge: the pointwise segment dictionary does not require a global chart-change cocycle.

**Why the subject looks like two developments: three foundations.** The pin builds the same curve three
times over — the abstract function-field/RR theory (`Place`, `Divisor`, `RationalFunctionField`,
`RiemannRoch`), the `jq`/q-expansion theory (`FunctionFieldGeneration`, `Jq*`, `PhiGen*`), and the
uniformization layer — from foundations that share no theorems above the `Place`/`Divisor` floor. A's
cone and B's cone use twelve of the same fourteen RR nodes, so the RR pillar is *shared* and porting it
is not porting B; the `jq` column is genuinely independent (it imports nothing from the ported
`AlgebraicCurve.*` modules); and the only crossings the pin makes between foundations are `q`-series
substitutions that transport **orders**, never periods. The three arrows that would join the
foundations are exactly §1's three comparisons, so the foundation-level comparison is no cheaper than
the statement-level one: the gap is the pin's writing order, which is why §3's standard has to be
imposed rather than inherited.

## 7. Port structures

| | scope | content | dispatches (≈1.5k) | buys | leaves |
|---|---|---:|---:|---|---|
| **P1** A-only + the two general lemmas the deletions need | A + support + the `Complex`/`Place` leaves A uses | ≈40k | ≈28 | the modular period lattice, the Tate identification, `finite_torsion_*`, the rational-Hecke independence | B: the general uniformization, the hub, Drinfeld |
| **P2** full programme, one vocabulary | A + B | ≈61k after §4's deletions | ≈41 | both fillings of one field | nothing |
| **P3** B-first | B only | ≈21k after §4's deletions | ≈14 | the Abel–Jacobi theorem for general curves, the hub, Drinfeld | A: the modular lattice and the Tate identification |
| **P4** conditional spine | the two mouths as structures | ≈400 | 1 | the arithmetic layer now, axiom-free | the two proofs; a frozen spine to retire |

P1 is the choice while the D–S column is the consumer, and its contract is sharper than the dispatch
count suggests: enter at the 653, the first column node it satisfies on its own is the 859, and the only
B it then inherits is the analytic door (§2), not the hub. B follows on its own merits — the hub's
fan-out, Drinfeld — and a port that builds one half and later the other must keep §3's standard in view:
the second half is then the *general case* the first instantiates, with the bridge (§4 item 1, §6)
written either way. **P4** is the interface contract, not a shortcut: the canonical mouths as named
hypotheses, the arithmetic chain derived from them, worth a day only if the arithmetic layer wants to
move before the subject does.

**What P4 now looks like.** `Reserve/AbelJacobi/Uniformization.lean` states that shared interface and
`Reserve/AbelJacobi/Interface.lean` records the 44 obligations with `stated`/`route` dispositions. Both
are corrected, targeted-build-green **statement sketches**: every proof is `sorry`, no consumer row is
proved, and no demand figure changes. P4's remaining work is to discharge those statements and the six
consumer derivations, not to write another vocabulary module.

## 8. Module layout

```
AlgebraicCurve/
  AbelJacobi/            -- B2: the Abel-Jacobi divisor/vector, path periods, the period lattice
    Basic.lean           --   defs: AbelJacobiDiv/Vec, pathPeriodLattice, the correspondence
    Periods.lean         --   the path-integral period lemmas and the lattice's discreteness
    Uniformization.lean  --   the canonical mouth; the wrapper has two proof premises
  CellDissection/        -- B1: the existing phase-3 plan (RadialRegion landed under Reserve/)
  Analysis/Complex/      -- B0: circleIntegral/dbar/residue supplements to mathlib
ModularCurve/
  Period/                -- A: periodAlongOf, periodLatticeOf, isParabolicHom, the multiplier lemmas
    Basic.lean           --   the definitions (pin Def_ModularCurve_PeriodOf.lean)
    PlaceDictionary.lean --   ComplexPlaceDictionary{,Of}
    Assembly.lean        --   the Hecke-equivariant Pic0 ≃ … ⧸ periodLatticeOf  (A's mouth)
Reserve/AbelJacobi/
  Uniformization.lean    -- P4: canonical interface, including stability and SegmentCompatible
  Interface.lean         -- the 44-obligation ledger (all proofs still sorry)
```

Homing: B0's `Complex.*` lemmas are mathlib-adjacent general analysis and belong in `Complex/` as
supplements, not inside `AlgebraicCurve/`; the period lattice is a *definition* of the modular curve's
Jacobian and belongs with `Period/`; the landed `RadialRegion` modules stay under `Reserve/`
([algebraicCurve/TOPIC-cell-dissection.md](algebraicCurve/TOPIC-cell-dissection.md)).

## 9. Mathlib

Mathlib **has** `circleIntegral` and the Cauchy/residue circle-integral API, `MeromorphicOn` /
`meromorphicOrderAt`, `ChartedSpace`/`IsManifold`, `AddCircle`, `Complex.exp`/`log`,
`Submodule.torsionBy`, `Module.finrank`, and (unused by the port so far) the curve integral
(`MeasureTheory/Integral/CurveIntegral/`). It **does not have** an analytic Jacobian or `Pic⁰`
uniformization, a period-lattice construction, the Abel–Jacobi map, `dbar`/Stokes on a Riemann surface,
or a cell decomposition of a surface. Both halves are built, not adopted.

The pin's route is the cheap one *for the pin's development*: B dissects combinatorially and reduces the
analysis to one-dimensional integrals along arcs; A's integrals are one-dimensional along geodesics in
the fundamental domain and its surface theory is the place dictionary. A's *analysis* is the smaller of
the two for the uniformization it proves (2.6k against B's 10.1k), although its *body* is the larger.

The pin's `S_` files carry long `attribute [-instance]` walls (charted-space instances); the port drops
them and must not add them back.

## 10. Risks

1. **Charted-space instance walls.** Both halves instantiate `MeasurableSpace`/`BorelSpace`/
   `ChartedSpace` on function spaces; the pin's `attribute [-instance]` lists are proof-engineering. A
   port that keeps them is unmaintainable; one that drops them may face unification blow-ups. The low
   heartbeat cap is the detector.
2. **`exists_pairedCellFamily` is a 4,730-line silo** with one consumer chain. Port B1 only behind it.
3. **A's mouth has a narrow signature and a wide proof base.** The arithmetic model has five proof
   premises; the `ℂ` assembly has `hinC` plus four stability hypotheses. Neither the old “15 premises”
   shorthand nor a dispatch count is the interface.
4. **The hub is fan-in 12 and it is part of this subject**, the algebraic packaging of the analytic
   route. It stays with the subject; a D–S read that shows the pair as one node relies on the modular
   supply (§2), not on an omission.

## 11. Verification and advice

Each **ported** module carries its own `spec-pin:` wire to the pin's `S_` file (or to the `Theorems/`
wrapper where the node's statement is the wrapper's); `check_port` at `0 mismatch / 0 missing`; one
`spec/` consumer zone per mouth; `#print axioms` clean on both mouths and on the spine. The two reserve
interface modules deliberately carry no `spec-pin:` wire and all their proofs are `sorry`, so their
successful targeted builds are elaboration checks, not port-completion or axiom-freeness evidence.

**Price with both instruments.** `frontier` prices the demand and does **not** dedup — a general form
and its instance are two nodes. `tools/deps/port_advise.py` is the dedup instrument: read its three
counts (substitutions / port once / generalise) before any budget, and read the substitution tier by
hand, because it normalises instance arguments and so cannot see an added typeclass hypothesis.
`--ds` is **not** a scoping instrument: the prune's `abelJacobi` pattern cuts A's own dictionary too
(§2), so a wave's price is taken on the plain reading.

## 12. First moves

1. **The corrected interface is already stated.** Use `Reserve/AbelJacobi/Uniformization.lean` and its
   ledger; do not create a second P4 vocabulary.
2. **The rank/freeness premise** (the 80-line node and the 267-line basis theorem) before A's injectivity
   silo; the basic `ComplexPlaceDictionaryOf` and `pt_smul_of_mem` layer is ported, but the
   differential/segment compatibility bridge is still owed.
3. **B's definition layer** when its turn comes; do not open `CellDissection/` before
   `exists_pairedCellFamily`'s chain is scheduled. The generic chart construction is already at
   `AlgebraicCurve/Place/ChartedSpace.lean`.
4. **Prove P4 on request** from the arithmetic side: its statements and ledger exist, its proofs and six
   consumer derivations do not.

## 13. Links

* the translation layer — the seven identifications and their status:
  [aj/TOPIC-translation-a-b.md](aj/TOPIC-translation-a-b.md)
* the prune, its narrowing and the residual:
  [deligneSerre/PRUNABLE-complex-analytic.md](deligneSerre/PRUNABLE-complex-analytic.md)
* the cell-dissection / radial-region plan:
  [algebraicCurve/TOPIC-cell-dissection.md](algebraicCurve/TOPIC-cell-dissection.md)
* the pair that surfaced the subject:
  [modularCurve/TOPIC-padic-tate-module.md](modularCurve/TOPIC-padic-tate-module.md)
* the RR column: [PORTING-RR.md](PORTING-RR.md)
* the wave plans and contracts (W1 Stokes, W2 parabolic homs, W3 honest integral, W3b
  Hecke-equivariance, W4 rank basis, W5 JH injectivity): `aj/PLAN-W*.md`, `aj/WORKORDER-W*.md`

## 14. What this view rests on

* the pin's docs-site graph through `tools/deps` (`frontier.py`, `ds_prunable.py`, `port_advise.py`);
* the statement-level reads in [aj/TOPIC-translation-a-b.md](aj/TOPIC-translation-a-b.md) §2/§5/§9, and
  the four earlier reads this note replaces (the B-carries-A audit, the duplication read, the
  sharing-end read, the foundation stratification) — folded into §§1–6 rather than kept as separate
  studies;
* three corrections from those reads, kept because they are easy to get wrong again: the prune's
  `abelJacobi` pattern cuts A as well as B (9 nodes / 3,228 inside the cone); "B is not needed for
  D–S" is true only of B's *general theory*, because the analytic door (§2) puts the dissection on the
  column's path; and the duplications are the pin's writing order, not the mathematics.

# WORKORDER AJ1 — closing `Reserve/AbelJacobi/Uniformization.lean`

**Status: execution plan, 2026-12-04.** It replaces the earlier scoping draft. The unit is **a row, where
its proof comes from, and what it costs**; there is no node or line accounting, because what a worker needs
is the ordering and the source, and what a manager needs is a price per wave (§4).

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

The one item that is neither analytic nor bookkeeping, and the hinge of the plan: without it the modular
mouth is not an instance of the general statement.

| # | reserve row | source | cost | what the proof is | needs |
|---|---|---|---|---|---|
| 26 | `exists_segmentCompatible_dual_map_periodLattice_eq` | **B** | unknown | math/032 §3.10 and §4.1(d): `S₂(Γ_H) ≅ H⁰(X_H, Ω¹)` with the **segment-equals-loop** identity for the two Abel–Jacobi maps, `Λ_H = Φ^*(Λ)` as the corollary. Pointwise through the derivative dictionary at `pt τ`; no global chart-change cocycle. The pin has no row for it, so there is nothing to measure | ported `periodAlongOf`/`periodLatticeOf`, `FirstKind` |
| 27 | `abelJacobi_mapDomain_eq` | **B** | unknown | the map-level form: for a segment-compatible `Φ`, the curve's `AJ` of `Σ τ ↦ c τ` is the segment functional modulo a period | 26 |

### W6 — the criterion at `X_H` and (M) (`Uniformization.lean` §6)

**No new analysis may enter this wave.** Every row is a transport through W5.

| # | reserve row | source | cost | what the proof is | needs |
|---|---|---|---|---|---|
| 28 | `abelJacobi_mem_periodLatticeOf_of_isPrincipal` (C₀ at `X_H`) | **C** | ≈40 | W1 row 3, read through `Φ` and row 27 | 3, 26, 27 |
| 29 | `isPrincipal_of_periodAlongOf_mem_periodLatticeOf` (C₁ at `X_H`) | **C** | ≈40 | W1 row 4, read through `Φ` and row 27 | 4, 26, 27 |
| 30 | `exists_periodAlongOf_sub_mem_periodLatticeOf` | **C** | ≈20 | the ported `addSubgroupClosure_range_periodAlongOf_eq_top`, one deduction | ported |
| 31 | `nonempty_pic0_equiv_quotient_periodLatticeOf` (M) | **C** | ≈40 | W2 row 10 at `X_H`, with `Φ` identifying the lattices | 10, 26 |
| 32 | `mem_periodLatticeOf_of_forall_eq_neg_conj` | **B** | ≈50 | math/032 §2.1: the conjugation of segment periods is a period — a computation on `periodAlongOf` and `UpperHalfPlane.J`, not a development | ported `periodAlongOf` |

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
| W5 bridge | 2 | — | **2 unknown** | no pin row; math/032 is the only specification |
| W6 criterion at `X_H` + (M) | 5 | ≈190 | — | transports through W5, plus one conjugation computation |
| W7 mouth | 5 | ≈1,610 | — | the pin's 817/302/653 transcriptions |
| **total** | **37** | **≈3,665** | **7 unknown** | plus the 8 rows of §3 deleted |

Reading of the projection:

* **≈3,665 new port lines in six of the seven waves**, with W3 + W4 + W7 carrying 90 % of it (≈3,305).
  The estimate is 0.8 × the pin file for each A row and an explicit marginal for the second-field
  instances; if the factor is 20 % off the ported total moves by ≈730, and W3/W4/W7 are where to
  re-measure first.
* **Seven rows are unknown, and they are the whole of the risk**: W1's five (the criterion on a curve) and
  W5's two (the bridge). They are also the two waves with no pin counterpart at the interface's level,
  which is why they cannot be priced from the pin — the pin's route to them is A's route.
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
| W5 | §3.10, §4.1(d), §4.5 | `ModularCurve/Period/*`, `ComplexPlaceDictionary*`, `X1/RegularDifferentialsCuspForm` |
| W6 | §4.2, §4.3, §2.1 | `XH/Inputs`, `XH/Operators`, `Period/ParabolicHoms*` |
| W7 | §2.1 (the mouth), §5.4 at the four correspondences | `XH/{FunctionField,Inputs,Operators}`, `GaloisRep/Defs/ComplexConjugation` |

The ledger ([Interface.lean](../../Reserve/AbelJacobi/Interface.lean)) carries the pin name, the pin's `S_`
file and the disposition for each pruned-set obligation. This plan supersedes the ledger's dispositions
where they differ: its `route` entries are either replaced by our own proofs (W1, W5) or deleted outright
(§3). A worker who finds a disagreement reports it rather than following the ledger silently.

## 7. Reviewer feedback — corrections required before execution

The provenance-first structure is the right one, and the central conclusion stands: **A's analytic engine
need not be ported once the general criterion and a genuine `Γ_H` bridge are available.** The present
schedule nevertheless has four dependency defects and two acceptance gaps. Do not execute it unchanged.

### 7.1 W5 does not yet contain the whole bridge proof

The pointwise derivative identity at `pt τ` is not sufficient for `SegmentCompatible`. The reserve
(`Uniformization.lean:802-810`) quantifies over **arbitrary paths** between arbitrary endpoints, so W5
needs all of the following, in order:

1. the actual `Γ_H` differential equivalence `SH ≃ₗ FirstKind`;
2. the pointwise derivative dictionary at `pt τ`;
3. path lifting, and identification of the lifted endpoint by the deck transformation;
4. comparison of an arbitrary lifted path with the chosen segment, proving that the primitive difference
   is a period;
5. only then the lattice identification and the Abel–Jacobi transport.

`X1/RegularDifferentialsCuspForm` supplies a `Γ₁` tensor-level equivalence, not the required `Γ_H`
dictionary. Split W5 into a differential-dictionary package, a path/primitive-comparison package, and a
transport package. Its cost remains unknown, but its work is now explicit rather than hidden in one
existence theorem.

### 7.2 W7 needs an operator-dictionary wave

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

### 7.3 W3's divisibility and Tate dependencies are in the wrong order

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

### 7.4 The `ℚ̄` conjugation supplier is missing

The named pin proof for the 302-line arithmetic model contains the Hecke and diamond clauses only. The
reserve also requires `complexConjEquivariant_JH`, so row 35 needs the separate pin row

`ModularCurve.exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf_complexConjugation`.

Row 37 must use the pin's char-involution proof, which imports that conjugation supplier, rather than
being presented as a marginal consequence of row 36 alone. Update the reading list and dependency graph.

### 7.5 Deletion and acceptance gates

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

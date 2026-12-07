# The residue theorem for Abel–Jacobi: the routes that failed, and the one that is left

**Status: assessment, 2026-12-07; resolved by the port of the pin's own route.** W1 of
[WORKORDER-AJ2](WORKORDER-AJ2-criterion-b-side.md) is the forward direction of Abel's theorem at `X_H(M)`
— the mouth's `hC0`, equivalently `PrincipalPeriodSum`.

**Resolution.** The negative results below stand, and the route they leave open was taken: the `ℍ`-level
residue theorem is ported (`ModularForms/Analytic/CuspFormResidue.lean`, `LevelOneResidue.lean`,
`PeriodicVanishing.lean`, `SlashInvariantResidueSum.lean`, waves HS1–HS3), and the fibre-sum constancy
row that consumes it — `eventually_abelFibreSumOf_sub_mem_periodLatticeOf` — is ported `sorry`-free with
its `hvan` discharged rather than assumed ([`logs/aj2-w1-fibre-constancy.md`](../../logs/aj2-w1-fibre-constancy.md)). The single analytic
hypothesis this note reduced `hC0` to is therefore proved, and what remains of the forward direction is
the 415-line assembly
`ModularCurve.abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer`, every premise of
which is now in the tree ([PLAN-AJ-consumers.md](../aj/PLAN-consumers.md) wave A1). It was planned as a *written* `ℍ`-side residue theorem ("Route A, ≈180–270 lines
left, no research risk"). This note records that Route A's **statement is false**, that the two
alternative routes were measured and are not affordable, and what the probing did produce: four
modules landed in `FLTForHuman/`, the whole of `hC0` reduced to a single named analytic hypothesis, and
a set of measurements that replace estimates in the work order by facts.

The negative results are the content. Four of them are twenty-line arguments, one is a two-line
counterexample at a level the dossier had not considered, and two are line counts of the pin taken by
following the proof term rather than the leaf file.

Companions: [WORKORDER-AJ2](WORKORDER-AJ2-criterion-b-side.md) (the order this wave belongs to),
[math/032](../../../math/032-abel-jacobi-interface.md) (the interface and its vocabulary),
[TOPIC-modular-period-bridge](TOPIC-modular-period-bridge.md) §0 (why the mouth is stated in places and
segment functionals), [refactor.md](../refactor.md). Pin `anthropics/fermats-last-theorem@aa2d8b3`.
Scratch proof reports are summarized here rather than cited from tracked prose.

## 0. What the residue theorem had to do

The mouth assumes two rows, `hC0` and `hC1`, and `hC0` is the one that needs a residue theorem:

```text
hC0 : ∀ c : ℍ →₀ ℤ, Divisor.IsPrincipal (Finsupp.mapDomain D.pt c) → periodSum c ∈ ΛH M H
```

In divisor form this is `AJ(div x) = 0` for every nonzero `x` of `X_H(M)`: the sum
`∑_v (v.ord x) • ∫_I^{τ v}` over the places of `div x`, weighted by **place** orders, lies in the
period lattice. Two statements have been considered as the analytic input:

* **(B), the collar identity.** For every admissible cutoff `h`, `∫ E·(x'/x)·∂̄h` is `π` times an
  integer combination of `periodOf`s. This is what "Route A" was to prove.
* **(S)/`hvan`, the vanishing of the residue sum.** `∑_σ f(σ)/x'(σ) = 0` over the fibre of `x` over a
  regular value, in circle-integral form: the weighted sum of `∮_{C_i} f dz/(x − t)` vanishes for `t`
  in a ball. This is the pin's input, and it is what the two-level architecture needs.

The wave's history is the discovery that **(B) is false at every level**, that **(S) is the only sound
input**, and that **(S) is expensive in both of the forms the port can consume**.

## 1. The measurements, in one table

| route | verdict | what settled it |
|---|---|---|
| Route A, the `ℍ`-side collar (Pompeu + side pairing) | **dead** | the statement is false; two refutations, §2 |
| Route A, repaired to `h ≡ 1` on `div x` | **dead** | implies a residual already refuted; §2.2 |
| the point-order vs place-order weight | **a real wall** | non-vacuous at `M = 17, H = ⊤`; §3 |
| port the pin's `ℍ` `(S)` | **2,162 pin lines**, not 779 | following the proof term; §4 |
| the port's curve-level residue theorem | **free**, but four bridges away | §5 |
| Route B, the curve-lattice row + bridge | **the same wall elsewhere** | the transport needs the dictionary; §6 |
| the two-level architecture | **the plan** | one hypothesis left: `hvan`; §7 |

## 2. Route A: dead, and the refutations are short

### 2.1 The cutoff is not tied to the divisor

`ModularCurve.AdmissibleCutoff` requires `h` to be `C¹`, compactly supported in the upper half plane,
and to vanish off a compact piece of the fundamental domain. Nothing requires `h` to be `1` anywhere,
and nothing relates `h` to `div x`. Take `x` with `div x = [z₀] − [z₁]` and a bump `h` equal to `1` at
`z₀` and vanishing at `z₁`. The ported Pompeu identity
([`integral_mul_logDeriv_mul_dbar_eq_neg_pi_mul_finsum`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_Complex_integral_mul_logDeriv_mul_dbar_eq_neg_pi_mul_finsum.lean))
collapses its right-hand side to `−π · E z₀`, so (B) would assert `Φ(z₀) ∈ ΛH` — the Abel class of a
degree-one divisor, i.e. that every point of the curve is a base-point translate. False as soon as
`ΛH ≠ ⊤`. This is machine-checked: the collapse is a lemma, `pompeu_single_point`, and
`ΛH ≠ ⊤` is `periodLatticeOf_ne_top`, now in the tree.

### 2.2 The repair does not save it

Suppose the identity held with `h ≡ 1` on a region containing `div x` — so the degree-zero cancellation
that the dossier relies on is available — and the collar avoids `div x`, which is what the coefficient's
integrality needs. Apply it to `x − t` for a **regular** value `t`, all fibre points simple and
unramified: Pompeu's right side is `−π · S(t)` with `S(t) = ∑_σ Φ(σ)`, so `S(t) ∈ Λ`. But `S` is
locally constant on the regular locus, because `dS/dt = ∑_σ f(σ)/x'(σ)` is the residue sum of the
holomorphic form `f dz / (x − t)` on a compact curve and therefore vanishes; and the regular locus is
connected. So `S` is constant, and `t → 0` gives the **zero part** of `AJ(div x)` in `Λ` — the residual
that the dossier itself refutes on a genus-one curve (take `T` of infinite order and
`div x = P + Q − R − S` with `AJ(P + Q) = 3T ≠ 0`).

Hence no one-level statement of the form "the collar integral is `π` times a period" can hold, at any
level, regular or not. The collar is not assembly that was left undone; it is a false target.

### 2.3 What the collar did buy

Everything *around* it, which is why the deletion is cheap to justify: the `∂̄` chain rule, the
invariance factorisation `(x'/x)(γ z)·γ'(z) = (x'/x)(z)`, the degree integrality (a `2πi`-normalised
integral of `φ'/φ` is an integer, proved without a covering-space lift), the conformal area
substitution, and the `Γ`-fundamental domain from a left-coset transversal. Those are correct
mathematics with no consumer left; they are held in scratch, not landed.

## 3. The weight wall: point orders versus place orders

The second failure is subtler and would have cost a session on its own. Pompeu sums **point** orders
on `ℍ`: at a point over a place `v` the order of the realised function is `e_v · n_v`, where `e_v` is
the dictionary's `ramification`. The target sum is weighted by **place** orders `n_v`. The two agree
exactly where `e_v = 1`.

* This is not confined to small levels. At `M = 17, H = ⊤` we have `Γ_H(17) = Γ₀(17)`, genus 1, and
  `[[4,−1],[17,−4]]` is of order 4 with `c ≡ 0 (17)`, so its fixed point is elliptic with
  `ramification = 2`. `hC0` quantifies over that level.
* The signed level-0 statement with point weights is **false**, not merely unproved: it forces the
  elliptic point's segment functional into `Λ` for suitable `x`.
* The pin's answer is analytic, and it is the correct one: its fibre-sum weight is
  `valueMultiplicity / orbifoldIndexOf`, and the dictionary makes that the place order. At a *regular*
  level every fibre point has order one and trivial stabiliser, so point weights and place weights
  coincide there — which is exactly why the sound architecture compares regular levels and handles the
  critical ends separately.

The port now has the identification as a proved row: the dictionary's `ramification` equals the pin's
`orbifoldIndexOf`, from `2·ramification = Nat.card (stabilizer (pm Γ) τ)`, so the weight collapse is
`valueMultiplicity/orbifoldIndex = (pt τ).ord x`.

## 4. Porting the pin's `ℍ` `(S)`: 2,162 lines, not 779

The dossier priced the `ℍ` residue theorem at 779 pin lines: `exists_residue_cuspForm_div_sub` (344)
over `sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant` (435). Following the proof term instead
of the leaf files gives a third node in between: the 435-line file's `solution` is one call to
`levelOne_sum_residue_div_card_stabilizer_eq_zero`, **1,383 lines**, which is the analytic engine:

* roughly 330 lines of explicit partition of unity on the fundamental domain (`st`, `pOne`, `pTwo`,
  `bump`, `box`, `recip`, `gcut`, `cover`, `pu`, about forty declarations, ending in
  `∑_i pu (mob γ z) = 1`);
* a `dbarR` calculus;
* `integral_unfold_eq_zero`, 124 lines — the largest single row;
* a strip computation;
* `main`, 165 lines.

Two of that node's three analytic inputs are already in the port (the Pompeu identity with residues, and
`locallyIntegrableOn_of_simplePoles`). The third,
`integral_mul_eq_zero_of_periodic_of_tendsto_atImInfty`, is 113 lines plus one dependency and is the only
genuinely new analysis. So a faithful port is **≈2,200–2,600 lines** — the same order as the 4,739 the
work order prices for porting the pin's whole side, which was the comparison that made Route A look
cheap in the first place.

There is also a hypothesis the port cannot state today: the instantiation needs
`hsimple : ∀ τ, meromorphicOrderAt (F − t) τ ≤ 1`, i.e. simple zeros only. At `X_H` that fails at every
elliptic point of the fibre, so the port needs the **elliptic-value set** — the values of `x` at
elliptic points — defined and shown finite before the row is even statable. The pin gets this for free
from its own `ord` calculus at generic `t`.

## 5. The curve-level residue theorem: free, and not enough

The port's residue theorem over an algebraically closed field is proved
([`residueTheorem_of_isAlgClosed`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_AlgebraicCurve_residueTheorem_of_isAlgClosed.lean)),
and at a function field over `ℂ` it costs four lines: every instance it asks for follows from
`IsFunctionField ℂ F` except `DCoordGenerates`, which the port had as a theorem rather than an
instance. That row, and the evaluated form "the residue sum of `ω·f` over the places vanishes", are now
in the tree as `AlgebraicCurve/ResidueTheorem/FromFunctionField.lean`.

From it, **(S) at the place level is cheap and is now proved**:

```text
ω : Ω[F⁄ℂ],  ω ≠ 0 regular,  x : F,  t : ℂ
  ⇒  ∑_{v : ord_v (x − t) ≠ 0} Tr_{κ(v)/ℂ} Res_v (ω / (x − t)) = 0
```

That is `AlgebraicCurve/ResidueTheorem/ResidueDivSub.lean`, four rows, and it **retires the 2,501-line
curve-level residue-sum chain** in the dossier's porting comparison: the chain is now four lines plus
about two hundred of translation, and the translation is done. Off the fibre the summand vanishes
because `x − t` is a unit and the coefficient of a regular differential is integral; the fibre needs no
finiteness hypothesis, being `Place.finite_setOf_ord_ne_zero`.

What it does **not** give is `hvan`, and the reason is precise. Three layers exist and never meet:

* the **algebraic** residue, which *is* a point value — `Tr (Res_v f) = v.evalAt (v.uniformizer * f)`,
  and the trace-residue row goes through at any rational place;
* the **analytic chart**, in which the port already states the residue coefficient as a point value, but
  in an abstract chart whose coordinate is a `Classical.choose` of `Place.exists_ord_eq_one`;
* the **`ℍ` dictionary** `ComplexPlaceDictionaryOf`, which carries `pt`, `ramification`, invariance,
  `mem_pt_iff` and the order law — that is, order and integrality, and **no evaluation and no
  derivative**.

The bridges, with measured prices: a value dictionary `v.evalAt y = realizeOf Γ y τ` (60–150); a fibre
dictionary covering every place over `t` (100–250); a differential reading that makes
`readDifferential (D.pt τ) θ` agree with the realised form near `τ`, hence gives `x'(σ)` (**250–500**,
and this is the value half of the equivalence `SH ≃ₗ FirstKind`); and a map from cusp forms to Kähler
differentials, which **does not exist in the port at all** — not linear, not injective, at no level,
over `ℂ` or `ℚ̄`. The only related material is the `q`-expansion numerator `xBar`, in a different field,
and one membership row over `ℚ̄`. The port says so itself in the header of its dimension-bound module:
the cusp-form-to-differential direction is pinned only at `ℚ̄`, and the base change is not in the tree.

So the residue theory is not the gap: `weilOfKaehler` is a genuine place-by-place sum, computable on
single adeles, and never used only through its vanishing. The gap is the dictionary, and it is the same
gap that makes `(C₀)` and `(U)` hard for the full FLT project.

## 6. Route B: the same wall in another place

The other sound-looking route proves the criterion at the *curve* level and transports it to the mouth's
vocabulary. Its residue input is now affordable (§5), and its two remaining obstructions were already
recorded: primitive data for `X_H`, and the edge-to-loop step that converts the machine's complex
coefficients into integral combinations of loop periods. But the transport needs a segment-compatible
dictionary — `exists_segmentCompatible_dual_map_periodLattice_eq` is one of the interface registry's
`sorry`s — and that dictionary is the same object §5 shows the port has never had. Route B is not a
cheaper Route A; it is the same wall with the price paid at the other end. The route is recorded as a
parked module in `Reserve/AbelJacobi/CurveCriterion.lean` (a `CurveLatticeRow` statement with its two
obstructions, and the conditional comparison), where it belongs: it is the general `(C₀)` and `(U)` for
the full FLT project, not the mouth.

## 7. What is being done now: two levels, one hypothesis

The architecture that survives is the pin's, and it is sound because it never asks for a value at a
single level:

```text
hC0  ⟸  PrincipalPeriodSum
          ⟸  PinLocalComparison        (the pin's local comparison, a difference of two levels)
             + global constancy          (regular locus path connected, chaining lemma)
             + the two level-0 ends       (zero part and pole part, place-weighted)
             + the inversion symmetry     (fibre of x⁻¹ over t is the fibre of x over 1/t)
          ⟸  the pin's comparison rows + hvan
```

Status of each line:

| line | status |
|---|---|
| finite-level vocabulary, reduction to a single level, `ΛH ≠ ⊤` | **landed** (`ModularCurve/Period/PeriodSumDivisor.lean`) |
| fibre-sum vocabulary and the inversion relation | **landed** (`ModularCurve/Period/AbelFibreSum.lean`) |
| residue theorem at a function field, and the place-level (S) | **landed** (`AlgebraicCurve/ResidueTheorem/{FromFunctionField,ResidueDivSub}.lean`) |
| the pin's comparison rows | proved in scratch: the two circle evaluations, the stabiliser invariance, the orbit-stabiliser regrouping with its hypothesis eliminated, the transversal row, and the `∀ᶠ` packaging |
| critical values finite, regular locus path connected, chaining | proved in scratch, on the divisor of `dx` and the fact that `ℂ` has real rank 2 — **this replaces the pin's 210-line properness argument** |
| the weight collapse and the level-0 ends | proved in scratch: `orbifoldIndex = ramification`, the `Int.toNat` weight identity, and the level-0 congruence for arbitrary representatives |
| the inversion symmetry | proved in scratch as a Kähler chain rule `d(1/x) = −x⁻² dx`, hence `ord_v d(1/x) = ord_v dx` at a unit; the *naive* critical-value correspondence is false and the corrected form excludes `0` |
| **`hvan`** | **the hypothesis**: the weighted residue sum over a ball vanishes |

So `hC0` is one hypothesis from proved. The pin's side of the comparison is **complete**: every row of
its `abelFibreSumOf` comparison is ported and proved, modulo one bookkeeping row (the multi-place sum,
~50–60 lines, no new mathematics) and `hvan`, which is carried as the single hypothesis of the whole
construction. The hypothesis is the one whose two implementations are priced in §4 and §5; the plan is
to take the cheap one: reach `hvan` from the port's surface residue theorem, which needs the four
bridges of §5 in order, G4 (cusp form to differential) first because nothing else can be stated without
it.

### 7.1 One exact identity that had to be weakened

The pin's `sum_periodAlong_eq` is an *exact* equality between the two sides of the comparison, and
reproducing it exactly costs more than the comparison itself. The reason is a transversal choice: the
regrouping row produces representatives of the **stabiliser** orbits of the base point, while the
recognition row produces representatives of the **`Γ`**-orbits. Both are legitimate, the two
representative sets consist of different points of the same orbits, and the segment functionals of two
points in one orbit differ by a period. So the sums agree only modulo the lattice, and the honest
statement of the row is the comparison:

```text
hvan  ⇒  ∀ᶠ t in 𝓝 t₀,  abelFibreSumOf Γ F t − abelFibreSumOf Γ F t₀ ∈ periodLatticeOf Γ
```

which is also exactly the interface the assembly consumes. The exact form would additionally need the
orbit-difference row applied across the two transversals — work with no consumer. This is the same shape
of economy as §2: the invariant statement is the congruence, and asking for the equality is asking for
a choice to be canonical.


## 8. What the probing produced anyway

The fruit, in one list:

* **Four tree modules**, each verified by targeted elaboration with clean axiom probes: the finite-level
  period vocabulary and its reduction rows; the fibre-sum vocabulary with the inversion relation; the
  residue theorem at any function field over `ℂ`; and the place-level residue sum of `ω/(x−t)` over the
  fibre.
* **A measured replacement for the pin's properness argument.** Critical values of `x` are finite
  because `dx` has a divisor, and the regular locus is path connected because `Module.rank ℝ ℂ = 2`;
  the chaining lemma follows. 182 lines, no `G1`.
* **The orbifold weight identified as a real wall and then collapsed** by the dictionary identity
  `ramification = orbifoldIndexOf`, so that the pin's weights become place orders — the step that makes
  the two-level comparison usable.
* **A machine-checked obstruction** to the plan of record, so that no future worker re-attempts the
  collar.
* **Two port defects named**: `Place.ordDifferential` of the zero differential is junk-valued outside
  the *scoped* `DCoordGenerates` instances, so critical-value finiteness carries `dx ≠ 0`; and the
  inversion seam's residual is `v.evalAt (x⁻¹) = (v.evalAt x)⁻¹` at a unit. Both are small repairs with
  value outside this wave.

## 9. Method: what the probing bought

Six habits earned their keep this wave, and they are the transferable part.

1. **Disprove the statement before porting the proof.** Both fatal findings are twenty-line arguments,
   not porting failures. The dossier had (B) as "assembly, not a new argument"; the bump argument and
   the regular-level argument took less time than reading the proof would have.
2. **Price a port by following the proof term, not the leaf file.** 779 became 2,162 by opening the one
   node the leaf's `solution` calls; 2,501 became four lines plus translation once the port's own
   residue theorem was identified. Both numbers changed the decision.
3. **Look for the invariant at a level where it is non-vacuous.** The weight question is invisible at
   generic levels and false at the level `M = 17` where `hC0` still quantifies. Finding that level took
   two lines of trace and determinant.
4. **A clean axiom probe is meaningless without a clean elaboration.** Lean substitutes `sorryAx` for a
   declaration whose proof *errored*, so `#print axioms` can report `sorryAx` with no `sorry` in the
   file. Every verification now checks the elaboration output for `error` first, then the axioms.
5. **Ask the port whether the object exists before pricing its use.** `grep -c readDifferential` in the
   modular-curve directory, and the absence of any cusp-form-to-differential map, are cheaper than any
   estimate — and they are what turned "the residue theorem is free" into "the residue theorem is free
   and useless here".
6. **One home per declaration is a proof obligation, not hygiene.** Three scratch files each declared
   the same four fibre-sum definitions; the copies are different constants, so proofs do not transport
   between them even when the statements agree, and a module importing two of the three does not
   elaborate. The sharper fact, found when the deduplication was finally done: *definitional equality
   does not help*, because Lean rejects the second declaration of the name before any proof is
   attempted. So "they unfold to the same term, bridge with `rfl`" is not an available repair, and once
   a tree home exists, nothing that imports it may import the older module that carries the copies —
   the record module stays buildable on its own, and a row of it needed at a consumer is copied as a
   statement rather than imported. The tree modules are the home now. The same lesson appears once in
   the tree itself: the Wirtinger `∂̄` of the collar route could not be declared as `Complex.dbar`,
   because `Analysis/Complex/Dbar.lean` already had exactly that definition — the duplicate was
   definitionally identical and still had to yield.

A seventh is small but cost real time: `Finset.ncard` does not exist (`.card` for a `Finset`,
`Set.ncard` for a set); `omega` does not see through `Nat.div`; `Subgroup.eq_of_le_of_card_ge` exists
and `eq_of_le_of_card_le` does not (the latter is the `Multiset` lemma); `-1 ≠ 1` in `SL(2, ℤ)` was in
neither the port nor the pin and is needed by every orbit-size argument; and `map_one_eq_zero` on a
Kähler derivation blows the heartbeat budget, so `D 1 = 0` comes from Leibniz at `1`.

## 10. Reproduce

The pin side, at the pinned commit:

* [`S_UpperHalfPlane_sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant.lean`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_UpperHalfPlane_sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant.lean)
  — 435 lines, and its `solution` calls the 1,383-line level-one node;
* [`S_UpperHalfPlane_levelOne_sum_residue_div_card_stabilizer_eq_zero.lean`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_UpperHalfPlane_levelOne_sum_residue_div_card_stabilizer_eq_zero.lean)
  — the partition of unity, the `dbarR` calculus, the Green unfolding, the strip computation, `main`;
* [`S_UpperHalfPlane_exists_residue_cuspForm_div_sub.lean`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_UpperHalfPlane_exists_residue_cuspForm_div_sub.lean)
  — 344 lines, the instantiation, and where `hsimple` enters;
* [`S_ModularCurve_eventually_abelFibreSumOf_sub_mem_periodLatticeOf.lean`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_eventually_abelFibreSumOf_sub_mem_periodLatticeOf.lean)
  — the two-level comparison the surviving architecture ports.

On the port side, the three facts that decide questions in a minute each:

```text
#check @AlgebraicCurve.ResidueTheorem                      -- is the residue theorem a closed Prop?
grep -rn "readDifferential" FLTForHuman/ModularCurve/      -- 0: the chart never meets τ
grep -rn "CuspForm" FLTForHuman/ | grep "Ω"                -- 0: no differential dictionary
```

and the four landed modules can be checked one file at a time, with `lake env lean <file>` from `lean/`,
since none of them needs the whole tree to elaborate.

## 11. Cost accounting, measured

Code lines, comments and docstrings stripped, counted over the W1 modules; "physical" is roughly 1.6×
these. The previous session contributed 978 of them across 15 passes; this session 1,766 across 13
rounds and five agents.

| item | code lines |
|---|---|
| landed in `FLTForHuman/` (four modules) | 359 |
| scratch, rows on the current path | 1,758 |
| scratch, dead ends (collar, Route B, arg lift, area substitution) | 627 |
| **spent to date** | **2,744** |
| remaining assembly (multi-place glue, the `Finset` split, the `1/t` join, `Assembly.lean`) | ≈155 |
| `hvan` — port of 2,162 pin lines | 2,200–2,600 |
| **total to close W1** | **≈5,100–5,500** |

Plus about 5,200 lines of prose records (the 2,933-line scratch report and this session's notes), which
are not a port cost.

**Against porting the pin's side.** That route is 4,739 frontier lines, of which 2,501 is the residue
chain and 2,238 the rest (fibre lemma 1,547, jump row 98, four leaves 619). Two readings matter:

* **like for like**, comparing only what ends in the tree: ours is 359 landed plus ≈1,700 of scratch
  that lands, so ≈2,060 for the non-residue part against their 2,238, and our residue part is a port of
  2,162 against their 2,501 of frontier demand (a port is usually 1.1–1.3× the demand, so theirs is
  ≈2,700–3,200 ported). On that reading we are at or slightly ahead;
* **gross spend including the price of the refutations**: 2,744 already spent, of which 627 is the dead
  end, plus ≈5,200 of prose. On that reading we are ≈12% over, and the overrun is exactly the cost of
  finding out that the cheap route was false.

The dominant term is the same object in both accounts: the `ℍ` residue theorem is route-independent, and
it is 40–50% of the total. That is the one conclusion the accounting supports unconditionally.

**The asymmetric bet.** Our route has a cheaper upside that has not been measured. If `hvan` is bought
through the four bridges of §5 instead of by porting the `ℍ` engine — the cusp form to differential map
first, then the value dictionary, the fibre dictionary and the differential reading — the total falls to
≈3,900 provided the four together cost ≤1,000 lines. Their measured individual prices (60–150, 100–250,
250–500, absent) make that plausible but not certain, and the fourth is the one nobody has priced. That
question, not the choice between two equal accounts, is what §8.1 of the work order now records.

## 12. Dependency audit of the pin's row — and why the FLT version wins

`ModularCurve.eventually_abelFibreSumOf_sub_mem_periodLatticeOf` is on the **shortest citation path to
`fermat_last_theorem`**: it is cited by exactly one theorem, the pin's Abel theorem
`abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer`, which leads to
`ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal`, the Hecke-equivariant
bijectivity of the Abel–Jacobi map, and so to the main theorem. Our `hC0` is the *port's own* input to
the same bijectivity, so the two are substitutes for one another at the top — and this is what decides
the question.

`frontier.py --include-leaves` gives the cone exactly: **21 nodes / 6,647 lines**, of which **11 nodes /
1,908 lines are ported** and **10 nodes / 4,739 lines are needed** — the 4,739 is the figure the work
order used to call "porting A's side", so that number *is* this row's frontier. Auditing the ten
premises one at a time:

| premise | lines | ported | other uses in the project | ours provides |
|---|---|---|---|---|
| `Complex.circleIntegral_eq_sum_residue_of_simplePole` | 142 | **yes** | 5, including the general-curve fibre lemma and two `Complex` rows | different form |
| `Complex.hasDerivAt_circleIntegral_mul_deriv_div_sub` | 169 | **yes** | 4, including the general-curve local lift | different form |
| `UpperHalfPlane.natCard_stabilizer_dvd_two_mul_of_meromorphicOrderAt_eq` | 243 | **yes** | 4, two of them the pin counterparts of our landed ramification rows | yes |
| `Matrix.SpecialLinearGroup.mem_sup_zpowers_neg_one_iff` | 71 | **yes** | 8, including the `FullLevel` degree bounds | yes (`mem_pm_iff`) |
| `ModularCurve.periodAlongOf_apply_eq_sub_of_hasDerivAt` | 86 | **yes** (as `periodAlongOf_eq_sub`) | 3 | yes |
| `exists_hasEquivariantPrimitiveOf` | — | **yes** | 28 | — |
| `ModularCurve.periodAlongOf_smul_sub_periodAlongOf_eq_periodOf` | 98 | **no** | 4: Hecke conjugation transport, multiplier untwisting, the pin's Abel theorem, this row | yes, but only as an *unlanded* scratch row |
| `UpperHalfPlane.eventually_forall_exists_smul_mem_…` (the transversal-selection row) | 297 | no | **2, both inside the fibre-sum family** | yes, replaced by explicit discs |
| `ModularCurve.finite_image_orbitRel_…` (the fibre-finiteness row) | 210 | no | **1, this row only** | yes, unnecessary at finite level |
| `UpperHalfPlane.exists_residue_cuspForm_div_sub` (with its subtree: 435, 1,383, 226) | 2,388 | in hand elsewhere | the residue theorem, shared with the general curve | — |

So the test the work order proposed — *does a dependency have uses the project needs and our theory
cannot supply* — comes out close to empty. Five of the ten are ported; one more we have in substance and
should land anyway (98 lines, four uses); two are used **only** inside the fibre-sum family, which is
precisely where our finite-level packaging replaces them; and the residue theorem is being ported
separately. What our theory cannot supply is nothing that has another consumer.

**The argument for the FLT version is therefore not its dependencies but the row itself, and it is
decisive.** T1 is the sole input of the pin's Abel theorem and sits on the citation path to the main
theorem; our `hC0` is a substitute for that input. The two accounts also turn out to be **complementary
rather than competing**:

* our ported rows (`circle_value`, `circle_value₀`, `sum_Zf_eq` with its hypothesis eliminated, the
  transversal recognition, the `∀ᶠ` packaging — about 600 lines) *are* rows of the pin's T1, so they are
  reusable rather than wasted;
* our machinery (`CritValues`, `ZeroPartIdent`, `InversionSeam`, the chaining lemma — about 520 lines)
  is what T1 does **not** provide: local constancy of the fibre sum is not `AJ(div x) = 0`, and the ends,
  the chaining and the `1/t` symmetry are what turn one into the other;
* the only piece that porting T1 would make redundant is our own packaging of the comparison, about
  200 lines.

**Recommendation.** Port the FLT row. Marginal cost ≈1,700 (T1's remaining glue after reusing our rows,
plus the two family-only rows at 210 and 297 and the 113-line leaf), against ≈2,350 if it is paid later,
and the result is the row the project's citation path actually uses. Keep every one of our rows and keep
the ends-and-chaining layer: they are the layer above T1 that `hC0` needs either way. Land
`periodAlongOf_smul_sub_periodAlongOf_eq_periodOf` immediately, since it is free and has four uses.

## 13. The `ℍ` engine, started from the top: wave HS1

The chain of §4 is three nodes deep, and the port enters it at the shallow end:
`exists_residue_cuspForm_div_sub` (344) → `sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant`
(435) → `levelOne_sum_residue_div_card_stabilizer_eq_zero` (1,383, plus the 113-line boundary row it
consumes). Each node is a pin file and is ported whole, and each lands with the *next* one down as its
single named hypothesis, so the three waves compose to the unconditional theorem with no rework:

* **HS1** — the top node, `FLTForHuman/ModularForms/Analytic/CuspFormResidue.lean`, eleven public
  engine rows and the headline; its hypothesis is the middle node at its pin statement. It is the row that *produces*
  the residue function: local expansions of `f/(F − t)` at a simple zero, their uniqueness and
  transport along an analytic map, the invariance of the residue under the group, its support on the
  zeros of `F − t`, and the exponential decay of each slash at the cusps.
* **HS2** — the middle node: the Möbius arithmetic, the orbit/stabilizer regrouping, and the
  symmetrisation that turns the general-`Γ` residue sum into the `SL(2,ℤ)` one; hypothesis, the
  level-one row. Its `loc_slash` is HS1's `residue_transport` at `mob`, so the two nodes share one
  engine rather than the pin's two copies.
* **HS3** — the level-one row and the boundary row: the explicit partition of unity, the `dbarR`
  calculus, the Green unfolding and the strip computation; the only genuinely new analytic input is
  `integral_mul_eq_zero_of_periodic_of_tendsto_atImInfty`.

The split is dependency order, not size order: HS1 states the residue data that HS2 and HS3 consume,
and its public rows are exactly the prelude the other two would otherwise re-prove. The cost reading
of §11 is unchanged by starting here: the pin's 2,162 raw lines are ≈2,200–2,600 written, and HS1 is
344 raw of that.

**Measured before dispatch.** The headline statement and the hypothesis statement both elaborate
against the port's mathlib (`v4.34.0`), so the node's shape is not at risk: `CuspForm Γ 2` for
`Γ : Subgroup SL(2, ℤ)` coerces, and the three statements the proof leans on —
`UpperHalfPlane.deriv_smul` (ℂ-valued), `CuspForm.coe_translate` (now at `SL(2, ℤ)`),
`UpperHalfPlane.IsZeroAtImInfty.exp_decay_atImInfty` (period `h`, exponent `-2π/h`) — are present.
`port_advise` finds exactly one substitution in the node
(`cfad_dslope_analytic` ≡ `CellDissection.LocalCalculus.analyticAt_dslope`, three lines of trivia,
re-derived rather than imported for a cross-area import's sake).

**HS1, measured — and a scope correction.** `FLTForHuman/ModularForms/Analytic/CuspFormResidue.lean`,
382 lines: the node's *engine*, 11 of its 15 declarations, each at the pin's statement and each diffed.
The first landing of this wave also stated the node's headline *conditional on the unported sibling
row*, registered as an `own:` row; that is withdrawn, and the reason is the record's point.

**The scope error.** "Port `UpperHalfPlane.exists_residue_cuspForm_div_sub`" is the cone of
`frontier.py --target … --include-leaves`: **five nodes / 2,501 pin lines**, not the 344-line leaf
alone. The leaf's own proof ends in a call into the node below it, so a port of the leaf that does not
port the rows below is not a port of the leaf — and a conditional statement of it, blessed as `own:`,
is a checker *bypass*, not a verification (`own:` is for a statement that is ours; a weakening of the
pin's is not). The check passed for exactly that reason. The conditional proof body is kept untracked
in `lean/tmp/hs1/`; the headline is stated at the pin's text, with no added hypothesis, when the rows
below are ported.

| gate | result (the engine, as landed) |
|---|---|
| edit loop, `-DmaxHeartbeats=200000` | silent, exit 0; the cap was never raised and never approached |
| per-module `lake build` under `flock` | `3087 jobs`, green |
| `spec/check_port.py` | **7 ok / 0 mismatch / 0 missing / 4 own / 0 kw**; `--strict-markers` clean |
| `#print axioms`, 11 public declarations | `[propext, Classical.choice, Quot.sound]`, no `sorryAx` |
| `p2m_`/`cfad_`/`sorry`/`set_option`/line comments | 0 each |

**The engine is public, and no mathematics is duplicated.** Eleven declarations: seven diff `ok`
against the pin, and four carry a row in the central `spec/decl_markers.tsv` — the pin's private
`cfad_mob` is promoted at the prefix-stripped name `mob`, so those four statements differ from the
pin's by those occurrences alone and the rows say exactly that. No in-source `-- pin:` / `-- own:`
comment anywhere: the wire is the header's `spec-pin:` lines (three of them — the node's wrapper and
`S_` file, plus the sibling file, whose copy of `residue_unique` the port transcribes, so that public
row is diffed rather than exempted). The point of keeping the engine public is the next two waves: HS2
and HS3 import `mob`, `mob_coe`, `analyticAt_mob`, `deriv_mob_ne_zero`, `residue_unique`,
`residue_transport` instead of re-proving them, and the heart's `loc_slash` becomes one instantiation
of `residue_transport`.

Seven drift items were hit and fixed in proofs only: `SL_slash`/`SL_slash_apply` spelled in the
`ModularForm` namespace; `slash_action_eqn_SL''` at `Γ` replacing the pin's `map`-image
`slash_action_eqn` (which collapses the pin's two-step automorphy calc in both slash lemmas);
`IsZeroAtImInfty.boundedAtFilter` → `.isBoundedAtImInfty`; `ModularGroup.coe_T_zpow_smul_eq` →
`modular_T_zpow_smul`; `CuspForm.coe_translate` now at `SL(2, ℤ)`; the pin's redundant
`haveI : Finite (SL(2,ℤ) ⧸ Γ)` dropped (`[Γ.FiniteIndex]` supplies it, and the `haveI` trips a
linter the zero-warning gate forbids); and the pin's five-lemma `denom (T ^ m) = 1` chain re-based on
`coe_T_zpow` + `coe_GL_coe_matrix` + `map_apply_coe`, because the `SL → GL` coercion is
`toGL ∘ map (Int.castRingHom ℝ)` and not `mapGL ℝ`.

**HS2 landed, measured.** `PeriodicVanishing.lean` (441 lines; the two boundary nodes) and
`LevelOneResidue.lean` (1,656 lines; the level-one node). Both unconditional, both silent under the low
cap, both green per module.

| gate | `PeriodicVanishing` | `LevelOneResidue` |
|---|---|---|
| `spec/check_port.py` | `9 ok / 0 mismatch / 0 missing / 0 own` | `112 ok / 0 mismatch / 0 missing / 0 own` |
| edit loop, `-DmaxHeartbeats=200000` | silent | silent |
| `#print axioms` (all public) | clean | clean |

**The reconciliation the review forced, and why it is the rule working.** The heart's pin text writes
`mob` as the quotient `num γ z / denom γ z` — a total function — while the landed `mob` was the action
spelling, which is junk off `ℍ`. That mismatch made the worker state `mob_sub_mob` and `mob_one` as
private half-plane weakenings and carry a bridge to the quotient, registered with an `own:` row. Two
things follow, and both are the standard, not a matter of taste: a *function* is written once, so the
port has one `mob` (the quotient, in `CuspFormResidue`) and the action spelling is derived from it on
the upper half plane, where the two agree on an open set; and a pin statement is stated at the pin's
text, so `mob_sub_mob` and `mob_one` are back at their pin statements and diff `ok`, with the bridge and
its row deleted. Module A's own duplicated adapter (`vadd_ofComplex` against `ofComplex_add_one`) is a
one-line derivation now. One defect in a landed module surfaced with it: `PointStabilizer`'s stabilizer
instance was `scoped`, and a scoped instance that cannot be activated from another module is not an
instance at all — it is plain now (and it states something different from B's top-group
`finite_stabilizer`, which stays B's own pin row).

The only central rows anywhere in this chain are `CuspFormResidue`'s four, each recording that the pin
states the declaration at its private `cfad_mob`, promoted as `mob`.

**The cone closed, measured.** `frontier.py --target UpperHalfPlane.exists_residue_cuspForm_div_sub
--include-leaves` now reports **needed 0 nodes / 0 lines**, `target hops to F = 0` — the `ℍ` residue
theorem is ported. Five pin nodes, 2,501 lines, four modules:

| node(s) | pin lines | module | checker |
|---|---|---|---|
| `intervalIntegral…` (226) + `integral_mul…` (113) | 339 | `PeriodicVanishing.lean` | `9 ok / 0 own / 0 missing` |
| `levelOne_sum_residue_div_card_stabilizer_eq_zero` | 1,383 | `LevelOneResidue.lean` | `112 ok / 0 own / 0 missing` |
| `sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant` | 435 | `SlashInvariantResidueSum.lean` | `16 ok / 0 own / 0 missing` |
| `exists_residue_cuspForm_div_sub` (engine) | 344 | `CuspFormResidue.lean` | `7 ok / 4 own / 0 missing` |

The headline itself is stated in `SlashInvariantResidueSum.lean` (the module that consumes it: the pin's
import order puts the top node above the sibling, and the engine below), at the wrapper's statement,
unconditional. The only `own` rows in the whole cone are the four in `CuspFormResidue`, each recording
one fact — the pin states that declaration at its private `cfad_mob`, which the port promotes as `mob`.
Everything else is diffed, and every public declaration of the four modules (148 of them) carries axioms
`[propext, Classical.choice, Quot.sound]` and no `sorryAx`.

Two facts about the chain worth carrying forward. `residue_smul` exists twice in the pin — the
level-one node's full-group statement and the sibling's Γ-restricted one — and the port keeps both,
the general above and the special case below, because the import order is the pin's and neither is
derivable in place; the checker matched the renamed copy at its content tier, so the rename cost no
marker. And a `scoped` instance that cannot be activated from another module is not an instance: the
stabiliser finiteness in `PointStabilizer` was one, is plain now, and is what makes
`Nat.card (stabilizer Γ σ)` meaningful for the subgroups `Γ` of this chain without a local instance.

**The rest of the cone, and who ports it.** HS2 (`WORKORDER-HS2`) takes the three middle nodes in
dependency order — the two boundary rows (226 + 113, `PeriodicVanishing.lean`) and the level-one row
(1,383, `LevelOneResidue.lean`, the explicit partition of unity, the `dbarR` calculus, the Green
unfolding and the strip computation) — and HS3 takes the sibling (435) and then states the headline
unconditionally. HS2 imports the engine landed here rather than re-proving it: `residue_unique` (whose
landed spelling is the sibling's, i.e. the heart's), `residue_transport` (so the heart's `loc_slash` is
one instantiation at `mob`, not a re-proof), `mob` with `mob_coe`, `analyticAt_mob`,
`deriv_mob_ne_zero`, and the private `analyticAt_dslope`. The Möbius `num`/`denom` arithmetic
(`num_mul_denom_sub`, `mob_sub_mob`, `tendsto_mob`) lands with HS2, where the pin's second copy of it
lives.

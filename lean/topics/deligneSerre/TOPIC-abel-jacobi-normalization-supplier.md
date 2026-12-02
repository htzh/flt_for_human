# The normalization supplier: a B-side frame, not a shared route decision

This note records the recommendation for implementing the normalization step of converse Abel in the
current reserve interface. It is about the boundary between a route-neutral theorem and the analytic data
used by its general Riemann-surface proof.

Parent: [TOPIC-remainder-top-down.md](TOPIC-remainder-top-down.md) §§3.4, 3.6. The mathematical
interface is `math/032-abel-jacobi-interface.md`, and the statement artifacts are
`Reserve/AbelJacobi/Uniformization.lean` and `Reserve/AbelJacobi/Interface.lean`. Pin references are
`anthropics/fermats-last-theorem@aa2d8b3`.

## 0. Recommendation

**Expose the analytic frame deficit in the Reserve interface, and commit to B1/cell dissection for its
supplier. Keep the public normalization theorem basis-free and route-neutral, and derive the strong
convenience fields rather than making them primitive.**

The practical reason for commitment is that the only currently known supplier is the pin's cell-dissection
reciprocity route. Requiring a non-dissection proof before starting B1 would turn an open research
alternative into a blocker. Commitment to B1 is therefore a commitment to the **proof of the supplier**, not
to a second public normalization theorem or to making the modular converse depend on B.

The public obligation remains the basis-free theorem
`AbelJacobi.exists_regular_sub_period_mem_two_pi_I_mul`: a third-kind form for a degree-zero divisor whose
Abel–Jacobi value is a period can be corrected by a first-kind form so that every relevant loop period is
an integral multiple of `2πi`.

The general Riemann-surface proof will implement that theorem from a frame of loops and Riemann's bilinear
relations. The modular converse does not use such a frame: it uses the third-kind construction on `ℍ`,
multiplier killing through parabolic-functional duality, and GAGA. The reserve should state the frame's
analytic existence separately from the normalization theorem, so that the deficit is visible without
changing the consumer-facing statement. The modular side must not acquire a dependency on that frame.

This is a statement-and-sequencing recommendation. The reserve proofs remain `sorry`; exposing a frame
existence statement does not prove it, and choosing B1 does not complete any D–S consumer or change the
measured demand. The strong `RiemannFrame S` used by the scaffold is a legitimate long-term target, but
its extra fields must be derived from the weaker frame data by the non-circular arguments of §3, not
silently assumed.

## 1. What the frame is good for

For the general proof, the useful analytic package is:

1. loops avoiding the support of the divisor and the chosen base point;
2. generation of first-kind periods by those loops;
3. generation of third-kind periods, with a `2πi`-residue correction;
4. isotropy of the period vectors of holomorphic forms;
5. the bilinear relation expressing the pairing with a third-kind form through the Abel–Jacobi value, up
   to a period;
6. real nondegeneracy of the period lattice.

From these, the normalization argument is mostly linear algebra and bookkeeping:

* write the lattice-corrected Abel–Jacobi value in integral frame coordinates;
* use isotropy, nondegeneracy and the dimension count to put the corrected third-kind period vector in the
  period space;
* choose a first-kind correction form;
* apply generation to arbitrary loops avoiding the divisor, with the residue correction cancelling
  correctly.

That is a useful interface because it isolates the deep surface analysis from the algebraic proof. It is
not a claim that the two converse proofs have the same analytic engine.

## 2. What the pin actually supplies

The pin's
[`exists_loops_pathIntegral_reciprocity`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AlgebraicCurve_exists_loops_pathIntegral_reciprocity.lean)
packages the canonical loops, isotropy, generation and the bilinear relation. Its raw form
[`exists_loops_pathIntegral_reciprocity_raw`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AlgebraicCurve_exists_loops_pathIntegral_reciprocity_raw.lean)
produces an alternating unimodular intersection matrix, and the normalized statement applies the
symplectic normal form.

The raw proof goes through cell dissection: polygon words, tree–cotree decomposition, primitive jumps,
cycle generation, and residue/Stokes calculations. That is the **pin's construction**, not a logical
necessity imposed by the abstract frame. A different supplier of the same analytic data would avoid that
implementation. Conversely, choosing the frame as the implementation boundary leaves the possibility
open, while choosing to prove it by the pin's raw theorem commits that implementation to B's cell/path
analysis.

The important distinction is therefore:

* **the frame interface does not itself prove that dissection is necessary;**
* **using the pin's reciprocity theorem as its supplier does make that particular proof B-dependent.**

The modular side's parabolic-functional duality and the general side's bilinear relation are analogous
inputs to a shared construction schema, not one theorem. Neither should be deleted merely because the
other is available.

## 3. Do not over-strengthen the supplier

A frame that includes all of the following is stronger than the pin's reciprocity output:

```text
mem_periodLattice : lattice membership iff integral combination of the frame periods
span_dual       : the frame periods complex-span the dual of the first-kind differentials
```

Those are not automatically delivered by the pin's reciprocity theorem.

The pin's normalization proof derives lattice coordinates from loop generation by span induction over the
period lattice. It proves injectivity of the period map using the real-spanning/nondegeneracy theorem
`span_real_pathPeriodLattice_eq_top`. Those arguments should remain visible, or be factored as separate
mathematical lemmas, rather than being hidden as extra frame fields.

There is also a dependency hazard: the pin's
`exists_finset_card_le_span_eq_pathPeriodLattice` proof uses converse Abel, whose normalization is the
present target. A frame existence proof that invokes that finite-generation theorem can therefore become
circular. Check the proof dependency, not merely the logical truth of the desired fields.

The correct discipline is to state the **weakest analytic inputs that support the argument** and derive
coordinates and injectivity from them. Do not package desired downstream conclusions as if they were
primitive properties of the loops.

## 4. The basepoint must be fixed

The pin's loops are constructed relative to a fixed base point `P₀` and finite set `S`, and avoid both.
The bilinear relation is then stated for `abelJacobiDiv … P₀`.

A frame whose bilinear field quantifies over every `P₀` without recording this relationship is not a
faithful direct packaging of the pinned supplier. The implementing agent should either:

* parameterize the frame by `P₀` and record avoidance of `P₀`; or
* prove a separate basepoint-change adapter and use it where needed.

The latter is additional mathematics, not free bookkeeping. Do not silently turn an existential fixed
basepoint statement into a universal one.

## 5. Suggested minimal B-side interface

The exact Lean names are open, but the mathematical boundary should have this shape:

```text
RiemannFrameData (P₀) (S)
  loops A_j, B_j
  loops avoid S and P₀
  every first-kind loop period is an integral combination of the A/B periods
  every third-kind loop period avoiding S has the same frame combination
      plus 2πi times the residues in S
  isotropy on first-kind forms
  bilinear relation at P₀, up to a period
```

Keep real nondegeneracy of the period lattice as an explicit input, and derive:

```text
lattice coordinates from first-kind generation by span induction;
period-map injectivity from generation plus real nondegeneracy;
the Lagrangian/orthogonal statement from isotropy, injectivity and dimensions.
```

Then prove the reserve's basis-free normalization theorem from that package. The frame and its proof should
live in a B-side implementation module, not in the shared reserve vocabulary. The shared consumer interface
continues to know only the normalization statement.

One obligation this list leaves implicit, and which the interface must not: the **ambient surface** the frame
is quantified over. It is constructed from the algebraic data, not assumed — see *What the frame is stated
on* below, where the current bundle's defect and its repair are recorded.

## 6. Consequences for the A/B decision

This recommendation does not settle the A/B route or `XMult`, and it does not alter the demand figures of
58 rows / 32,895 lines, the 44-obligation in-cone subject, or the six-consumer accounting.

It does clarify the implementation boundary:

* **B may use a symplectic frame and the bilinear relation.**
* **A must remain free to use multiplier killing, parabolic-functional duality and GAGA.**
* **The shared interface is the canonical basis-free normalization theorem, not the frame.**
* **A supplier built from the pin's cell-dissection reciprocity theorem is a B-specific proof, not a
  route-neutral foundation.**

If the implementing agent wants to explore a non-dissection supplier, that is a separate investigation:
show how to supply the frame's analytic data without the pin's raw reciprocity route. Until then, record
any proof based on that theorem as B-dependent rather than claiming that the frame itself avoids B.

## 6.1 Recommended sequencing

**Commit to B1 now, but in layers, with the analytic deficit visible in Reserve.** The following order
keeps the useful completed algebra, makes the missing analysis explicit, and avoids proving a strong frame
by an unexamined or circular route.

### Step 1: state the deficit before proving it

Add to the reserve interface a separate statement of the fixed-basepoint analytic package, conceptually
`RiemannFrameData P₀ S` or an equivalent theorem, containing only:

* loops avoiding `S` and `P₀`;
* first-kind generation for every loop;
* third-kind generation avoiding `S`, with the residue correction;
* isotropy;
* the bilinear relation at `P₀`, with an explicit period correction.

State real nondegeneracy of the period lattice separately as an input. If convenient, the reserve may also
state the strong `RiemannFrame S` existence target, but its proof must be an assembly of the minimal data
and derived lemmas. The existing basis-free normalization theorem remains unchanged.

This Reserve statement is a declaration of missing mathematics, not a ported theorem. It may be an
explicit hypothesis of the B-side normalization proof, but it is not an additional premise of the
public consumer theorem. Its `sorry` must not be used to mark a pin row as ported.

### Step 2: prove the small prerequisites independently

Before opening the full cell-dissection proof, land:

1. path existence between places, and path connectedness after removing a finite set;
2. the inverse-path and basepoint-change identities for `abelJacobi` needed by the adapter;
3. the non-circular coordinate lemma: first-kind generation gives lattice coordinates by span induction;
4. period-map injectivity (or `span_dual`) from generation and real nondegeneracy.

These are useful independently of the particular frame supplier. They also decide whether the strong
`RiemannFrame S` package is attainable without circularity. If the universal-basepoint form is wanted,
prove its adapter here rather than embedding it in the analytic supplier.

### Step 3: build the B1 supplier

Use the pin's cell-dissection route as the committed construction, in five layers: the integral's
calculus and the lattice's real nondegeneracy; the cell family; the dissection identities (polygon
words, tree–cotree decomposition, primitive jumps, residue/Stokes); the raw and the symplectically
normalised reciprocity; then the conversion of the pinned existential into `RiemannFrameData`.

This is the point at which the implementation is genuinely B-dependent. Record that fact in the module,
but do not export it into the route-neutral normalization API. Do not pause B1 to search for a
non-dissection supplier: such a supplier is an optional later replacement with the same interface.

The pin inventory, the dependency order, the module targets, the sizing and the gates are in
[WORKORDER-abel-jacobi-normalization-supplier.md](WORKORDER-abel-jacobi-normalization-supplier.md).

### Step 4: derive the strong convenience package

Assemble the strong `RiemannFrame S` from the B1 data and the Step 2 lemmas. The frame's
`mem_periodLattice` and `span_dual` are then theorems with visible, non-circular proofs. The
fixed-basepoint bilinear relation remains at `P₀`; the universal-basepoint version is available only if
the adapter was proved.

The normalization proof already closed in the scaffold can then be reused, changing only its supplier
construction and any calls to the derived fields. The Lagrangian algebra and signs need not be reopened
unless the field statements change.

### Step 5: consumer assembly and verification

Finish the normalization theorem, then exponentiation and converse Abel, and only then the affected D–S
consumer rows. The ledger should continue to classify the dissection/reciprocity statements as `route`
where their exact statements are not reproduced, while recording that their mathematical content is owed
at proof level. The six-consumer and demand figures change only when those consumers are actually proved.


### Status: steps 1 and 2 are landed

**Step 1 — the deficit is stated.** `Reserve/AbelJacobi/Normalization.lean` carries
`RiemannFrameData P₀ S` in the weak fixed-basepoint form of §5: loops avoiding `S` and `P₀`, first-kind
generation, third-kind generation with the `2πi` residue correction, isotropy, and the bilinear relation
at `P₀` up to a period. It carries neither `mem_periodLattice` nor `span_dual`, and its only `sorry` is
the supplier `exists_riemannFrameData`. The shared consumer interface is unchanged, and the ledger
records the content while keeping the reciprocity row `route`.

**Step 2 — the prerequisites are proved.** The frame's vocabulary is homed with the port, and the
following are `sorry`-free:

* `FLTForHuman/AlgebraicCurve/Place/PathConnected.lean` — path connectedness of the places
  (`pathConnectedSpace`, `nonempty_path`) and of the punctured surface (`isPathConnected_compl_finset`,
  with `joinedIn_compl_finset` and `exists_path_avoiding`); the proof derives `Infinite (Place ℂ F)` and
  follows the pin's own topology route.
* `FLTForHuman/AlgebraicCurve/AbelJacobi/Periods.lean` — `Loop`, `loopPeriod`, `residue`,
  `IsThirdKindOff`, `symplecticPair` (the reversal identity it used to carry is now the shared
  `CellPeriods.pathIntegral_symm`, in `AbelJacobi/PathPrimitive.lean`; see below).
* `Reserve/AbelJacobi/Normalization.lean` — `RiemannFrameData.mem_periodLattice` (span induction from
  first-kind generation, with no use of the circular finite-generation row), `int_coordinates`,
  `span_dual` (from generation plus `periodLattice_realSpan`), `periodMap_injective`, and the basepoint
  adapter `abelJacobi_sub_basepoint`.

Both port modules are `sorry`-free, warning-free, and `#print axioms` clean
(`[propext, Classical.choice, Quot.sound]`). The reserve's five proved facts inherit `sorryAx` only
through the reserve's stated calculus (`pathIntegral_add`, `pathIntegral_smul`, `pathIntegral_trans`,
`ordDifferential_nonneg_of_mem_regularDifferentials`, `periodLattice_realSpan`), which is the plan's own
obligation and the first layer of Step 3. All of it is now proved in the tree; the rows are still `sorry`
because three of them are under-hypothesised, which is an interface decision rather than owed analysis.
That is the finding recorded in *What the frame is stated on* below.

Two implementation notes: the punctured statement as literally written needs `Infinite (Place ℂ F)`
(derived from the charts, not assumed), and the three public topology theorems use `omit [IsManifold …]`
— the linter's suggestion for an unused instance implicit, hence slightly stronger statements with the
mathematics unchanged.

### Step 3 — the supplier is ported

The B1 supplier is in the tree. The wave's 43 rows / 35,599 lines are ported as 27 modules under
`FLTForHuman/AlgebraicCurve/{Place,AbelJacobi,CellDissection,Genus}/`, `FLTForHuman/LinearAlgebra/Symplectic.lean`
and `FLTForHuman/Topology/Covering/Sheet.lean`; `frontier.py --target
AlgebraicCurve.exists_loops_pathIntegral_reciprocity` now reads **0 nodes / 0 lines**, and
`AlgebraicCurve.exists_loops_pathIntegral_reciprocity` — the top target, the normalised reciprocity — is proved
with `#print axioms` = `[propext, Classical.choice, Quot.sound]`.

Faithfulness was front-loaded: every statement was transcribed from the pin's `Theorems/` wrapper *before* any
proof was written, so each set's job was bodies. `spec/check_port.py --force` over the wave reads **782 rows,
0 mismatch / 0 missing** (one documented `own`: the pin declares `AssemblyData.cellOf` by equations, and the
checker's chunk for it runs past the declaration over `p2m_reactivate` lines the port does not carry). The
floor (19 rows / 6,513 lines) landed as five sets and the rest as sixteen more (the last two being the
reciprocity itself and the Kirchhoff/word formula it cites), with the cell family's gate row
(`exists_dissectionScaleData`, 2,429) and its paired-family row (`exists_pairedCellFamily`, 4,730) each as one
unsplit node — the largest single file is `CellDissection/CellFamily.lean` at 4,794 lines.

What this changes. §7's gate 1 (`exists_riemannFrameData` has no `sorry`) is now reachable **without further
porting**: the frame's five fields are read off `_reciprocity`'s five clauses (the work order's step E), and
with that the reserve's derived facts (`mem_periodLattice`, `span_dual`, `periodMap_injective`) stop inheriting
`sorryAx`, while `Reserve/AbelJacobi/Uniformization.lean`'s `periodLattice_realSpan` becomes a proof from the
ported `span_real_pathPeriodLattice_eq_top`. Steps 4–5 — the normalization derivation and the six consumers —
are unchanged and are the next work.

Two things the wave did **not** do, and they are deliberate: it did not state the reciprocity at the shared
interface (the ledger's `route` disposition stands), and it did not touch `Reserve/`, so the reserve's own
`sorries` are still there until step E is written.

The dedup pass is **done**. The pin repeats one arc/edge prelude in every `S_` file, and the sets each stayed
inside their own module, so the family carried it two or three times: 49 duplicate clusters / 412 lines in
`CellDissection` and 3 / 35 in `AbelJacobi` before it. It now reads **20 / 117** and **0 / 0**, where the 117
lines are two things and nothing else — 76 lines of `Assembly ↔ CellFamily` that are *not* duplication (two
different carriers: `IdxC`/`cellOf` are `def`s of the concrete `AssemblyData` in one, fields of the paired
family in the other, so sharing a body would re-parent a public structure and change every row that mentions
it; both headers now say so), and 41 lines of one-or-two-line local adaptations plus a `p.1`/`p.2` false
positive. Real mathematics carried twice: none. The pin family's one home for the shared prelude is
`CellDissection/Prelude.lean`, and moving rows there kept every public qualified name — the sets that import
them needed no repair beyond an import line.

### What the frame is stated on: the surface, and `CurveData`

The interval-path calculus that the frame's steps consume was carried two to four times across four modules
(≈690 lines) and now has one home, `AbelJacobi/PathPrimitive.lean`: 53 declarations / 674 lines deleted,
`check_port` 60 rows with 0 mismatch / 0 missing, axioms clean. That is a dedup fact, and its record and
numbers are [TOPIC-path-calculus-one-home.md](TOPIC-path-calculus-one-home.md). What belongs *here* is the
interface fact the same work exposed.

**The bundle.** Every statement of the reserve's Abel–Jacobi mouth — the frame (`Normalization:49`), the
calculus rows, the lattice, the modular block (`Uniformization:904`) — is stated under eight instance premises:
`[TopologicalSpace]`, `[ChartedSpace]`, `[IsManifold]`, `[CompactSpace]`, `[T2Space]`, `[ConnectedSpace]`,
`[CurveData]`, `[HasCurveCharts]`, plus `[Field]`/`[Algebra]`. Only `CurveData` is an input to anything. The
other seven are a construction wearing the clothes of a hypothesis, and nothing in `Reserve/` supplies them.

**`HasCurveCharts` is not a hypothesis, it is a term.** The class is declared once (`Uniformization:143`) and
used fourteen times, every one of them as a hypothesis; there is no producer in `Reserve/`, and even the
modular instantiation at `XH M H` (`:904`) threads it. What the port has instead is
`RiemannSurfaceGlue.ParamData` (`Place/ChartedSpace.lean:85`): `topology`, `charted`, `isManifold`, `t2Space`
and `orderClause` are its projection theorems, `compactSpace` and `connectedSpace` are too given `hfg`, and
`nonempty_paramData hfg` inhabits it from `hfg` + `[IsCurveOver ℂ F]` alone. The reserve's seven surface
premises are one `ParamData` spread out as premises.

**A consumer cannot supply them.** To obtain the chart reading it has to unpack that existential and pin
`letI` to the chosen topology and charted structure — after which the theorems, which quantify over an
*arbitrary* `[ChartedSpace]` plus a separate compatibility axiom, are no longer instantiable at it. A premise
whose only discharge route destroys the generality it is quantified over is not an interface boundary but a
gap: this is the goto-style API of [refactor.md](refactor.md), with the main context threaded through every
statement and owned by nobody.

**The same defect one level down.** `CurveData` (`Uniformization:130`) takes `[TopologicalSpace]` and
`[ChartedSpace]` as *class parameters*, although none of its three fields mentions a topology
(`IsFunctionField`, `IsCurveOver`, `HasCanonicalDivisor` are algebraic). So `CurveData F` is really
`CurveData topo charted F`: the algebraic input is indexed by the surface it is supposed to produce. That is
why it cannot be supplied before the surface exists, and it is what makes the repair circular until those two
parameters go.

**The repair.** Construct the surface once, in the reserve, from the ported data —
`surface F := Classical.choice (nonempty_paramData (F := F) CurveData.hfg)` — and read the topology, charted
structure, manifold, compactness, Hausdorffness, connectedness and chart reading off it. Drop all seven
premises from the reserve's statements; `HasCurveCharts` becomes a `def`, or disappears. That also simplifies
`exists_riemannFrameData` (`Normalization:49`), which threads the same bundle. Then the consumer supplies
`CurveData` and nothing else, and the interface reads as the mathematics does: *for a one-variable function
field over `ℂ` that is a curve with canonical divisors, the surface, its period lattice and its Abel–Jacobi
map.* Two of the three fields are already proved for the ℂ-side modular function field
(`ModularCurve/XH/JHDescent.lean:219, 228`); `HasCanonicalDivisor` is owed, and it is a pin-level hypothesis as
well
([`Def_AlgebraicCurve_CanonicalDivisor.lean:14`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Definitions/Def_AlgebraicCurve_CanonicalDivisor.lean#L14)).

**The calculus rows are the symptom.** `Uniformization:159, 164, 358` state `pathIntegral_add`,
`pathIntegral_smul` and `pathIntegral_trans` from regularity alone, without `[HasCurveCharts F]` — the class is
declared at `:143` but is not a section variable of that section, which carries `[CurveData F]` only. The
ported laws need the chart reading, so those three rows are under-hypothesised rather than unproved: they are
where the bundle's inconsistency becomes visible, and they close as corollaries once the chart datum is in
scope. The fourth row needs no interface change at all —
`ordDifferential_nonneg_of_mem_regular_differentials` (`:169`) exists verbatim at `ReciprocityRaw:362`.

**What this changes in the note.** §5's minimal interface is right about the loops and silent about the ambient
surface; the surface belongs in the interface as one construction, not as seven premises. §7 gains gate 7.
Step E's frame statement is not settled until this is decided; the routes are ranked in §4.4 and §4.4.1 of the
calculus note — construct (recommended), fold the chart clause into `CurveData` (stopgap), add it to the three
rows (rejected: it puts a premise no consumer can discharge onto the calculus itself). `periodLattice_realSpan`
is a separate shape mismatch — the ported row is in basis coordinates, the reserve's is basis-free — and the
bridge between them is step 5 work.

## 7. Verification expected from an implementation

For a B-side implementation, the useful gates are:

1. the frame statement fixes `P₀` and records avoidance;
2. lattice coordinates and period-map injectivity are derived, not assumed as stronger frame fields;
3. the coordinate and injectivity proofs do not cite converse Abel or normalization through the
   finite-generation input; the full B-side normalization proof may of course cite the analytic frame;
4. the public normalization theorem remains basis-free and has the reserve's statement;
5. no modular file imports the frame merely to prove its own converse;
6. targeted module builds pass within the two-minute command cap, with no tree-wide `lake build` without
   user permission;
7. the frame's hypothesis bundle is the honest one: a single `CurveData` hypothesis and the surface
   constructed from the ported `ParamData`, not seven premises threaded through every statement (see
   *What the frame is stated on* above).

These are proof and interface checks, not evidence that the frame's deep analytic supplier has already
been ported.

## 8. Implementation test-close: what a scaffold showed

A scratch scaffold was written in the reserve's vocabulary: the basis-free target
`AbelJacobi.exists_regular_sub_period_mem_two_pi_I_mul`, a frame in the shape of §5, nine obligations
filling in the proof, and the assembly. It elaborated with ten `sorry`s; a separate agent then attempted
to close them, under the rule that no statement may change.

Result: **nine of ten closed, all statements unchanged**; the only remaining `sorry` is the frame's
existence. Three of the nine are `sorryAx`-free (the two residue lemmas and the third-kind regularity
lemma); the rest depend on the reserve's stated calculus (`pathIntegral_add`, `pathIntegral_smul`,
`ordDifferential_nonneg_of_mem_regularDifferentials`) and, for the assembly, on the frame. The frame is
therefore the whole of the missing analysis: *given a Riemann frame, the normalization theorem is a
complete proof.* The Lagrangian step of §5 is available in Mathlib
(`LinearMap.BilinForm.orthogonal_orthogonal`, `finrank_orthogonal`); the sign conventions of the frame,
the pairing and the bilinear relation were checked to be mutually consistent.

Two findings of the attempt that are not in this note:

1. **The frame's first missing input is more elementary than the reciprocity.** From the interface's
   hypotheses (`T2Space`, `CompactSpace`, `ConnectedSpace`, `ChartedSpace ℂ`, `IsManifold`) the port
   cannot produce even `Nonempty (Path P Q)` for places, hence not one loop, let alone two families
   avoiding a finite set. Path connectedness of the compact surface, and of its form punctured at a
   finite set, is owed before the loops of §5 can be stated at all. It is cheap mathematics, but it is on
   the critical path for every general-side statement whose definitions mention loops, not only for the
   frame.
2. **The pin's finite-generation row is circular for this purpose.** The pin's
   [`exists_finset_card_le_span_eq_pathPeriodLattice`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_AlgebraicCurve_exists_finset_card_le_span_eq_pathPeriodLattice.lean#L241)
   applies converse Abel, whose normalization is the present target. So §3's discipline is not merely
   advisable: the obvious route from "the lattice is finitely generated of rank `2g`" to the coordinate
   step is exactly the circular one. Coordinates must come from first-kind generation by span induction.

The frame's supply therefore decomposes as: path connectedness, a symplectic basis of `H₁`, and Stokes on
the cut surface for isotropy and the bilinear relation. §2's reading of the pin's reciprocity as one
supplier of the last two — a B-specific one — stands.

## 9. Answer to the critique

**§3, do not over-strengthen: agreed, and the scaffold was over-strong in both fields named.** It carried
`mem_periodLattice` (lattice membership iff an integral combination of the frame periods) and
`span_dual` (the frame periods complex-span the dual) as frame fields. Both are downstream conclusions,
not properties of the loops:

* coordinates follow from first-kind generation by span induction — the argument §3 asks to keep visible,
  and the one that must not be replaced by the finite-generation route of the previous section;
* `span_dual` follows from real nondegeneracy (`span_real_pathPeriodLattice_eq_top`) together with
  generation. That derivation is non-circular: the real-spanning proof is the maximum-modulus argument and
  does not use converse Abel.

The corrected frame is the shape of §5: loops avoiding `S` and `P₀`, first-kind generation, third-kind
generation with the `2πi` residue correction, isotropy, the bilinear relation at `P₀` up to a period, and
real nondegeneracy explicit. Coordinates and the Lagrangian step are derived from those inputs.

**§4, the basepoint: agreed, and the scaffold is not faithful here either.** Its bilinear field quantified
over every `P₀` while its avoidance clause named only `S`. The pin's supplier is fixed-basepoint. The bridge
that would justify the universal form is real but not free: moving the base point changes the Abel–Jacobi
functional by a lattice element, and the relation's period correction absorbs it, so
`AJ(P₀′) − AJ(P₀) ∈ Λ` supplies the adapter. That is additional mathematics and must be a stated step; the
`P₀`-parameterized frame of §5 is the safer boundary.

**§2, route neutrality: the distinction is confirmed, and it corrects a phrasing of mine.** The frame does
not prove that the pin's cell dissection is necessary, and one should not say that the normalization "needs
the dissection". What the test-close shows is: the pin's reciprocity is a supplier of the frame, that
supplier goes through the cell dissection, and any non-dissection supplier must still produce Riemann's two
relations — for which the known elementary proofs cut the surface and apply Stokes, Hodge theory being a
heavier alternative. The record is: *the frame is route-neutral; the pin's reciprocity route is B-specific;
a non-dissection supplier is a separate investigation, not a consequence of the frame.*

**§1 and §5, what the frame is for and its minimal shape.** The six items of §1 are the right list. The
scaffold used five of them and left real nondegeneracy to the reserve's `.stated` real-span row; §5's
shape, with nondegeneracy explicit, is the one to implement. The derivation list of §5 was verified in the
test-close up to the two missing steps above: the residue and order lemmas, the path integral's additivity,
and the linear-algebra step closed as written, and the assembly closed with consistent signs.

**§6 and §7, boundary and gates.** Agreed, and the repository now reflects it. The frame is not stated in
the reserve: the public interface remains the basis-free normalization theorem. The ledger's prose was
corrected — the dissection's *statements* are not restated but its *content* is owed at proof level, and the
reciprocity's replacement content (the frame) is named together with the three developments it needs; its
disposition remains `route` because no statement is added. Of §7's gates, 1–3 are the corrections above and
the non-circular coordinate derivation; 4 holds (the scaffold's target is the reserve's statement verbatim);
5 holds trivially (nothing modular imports the frame); 6 held (per-file elaboration and the targeted reserve
build only, no tree-wide build).

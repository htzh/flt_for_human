# One home for the path-integral calculus

**Status: finding + proposal (2026-12-04).** Prerequisite of step E of
[TOPIC-abel-jacobi-normalization-supplier.md](TOPIC-abel-jacobi-normalization-supplier.md) §6.1:
the reserve's frame proof will consume loops, primitives and periods, so the calculus they rest on
must have one home before the frame is written, not after.

Pin references are `anthropics/fermats-last-theorem@aa2d8b3`. All line counts are port lines unless
marked *pin*.

## 0. Summary

`Residue.pathIntegral_eq_of_isPrimitiveAlong` and
`PathIntegralCalculus.pathIntegral_eq_endpoint_of_isPrimitiveAlong` are not two lemmas that happen to
look alike: they are **one proposition carried twice**, in the same namespace
(`AlgebraicCurve.CellPeriods`), differing only in the name. And they are the visible pair of a
family of **22 declarations carried 2–4 times across four modules** — the pin's whole interval-path
calculus (`IsPrimitiveAlong`, primitive uniqueness, reversal, concatenation, and the endpoint law):

| carrier | lines | visibility |
|---|---:|---|
| `CellDissection/Residue.lean` 651–862 (`section Prim`, 22 decls) | 212 | public |
| `AbelJacobi/PathIntegralCalculus.lean` 183–229 + 447–634 (20 decls) | 235 | 1 public, 19 `private` |
| `AbelJacobi/PeriodLatticeSpan.lean` 238–432 (`section PathCalculus`, 11 decls) | 195 | 2 public, 9 `private` |
| `AbelJacobi/Periods.lean` 71–90 (`pathIntegral_symm`) | 20 | public |
| `CellDissection/PeriodsResidues.lean` 967–982 (`pathIntegral_sum`) | 16 | public, adapter |
| `Reserve/AbelJacobi/Uniformization.lean` 156–166, 353–358 | 14 | public, **`sorry`** |

≈ **690 lines shipped for ≈ 225 lines of law.** Nothing here is a statement shape the port needs
twice; see §4.2 for the one law whose *proposition* is genuinely two (`pathIntegral_symm`
conditional vs unconditional) and §4.4 for the reserve rows, which are stronger forms of the same
three laws, are the only copies still carrying `sorryAx`, and need one interface decision before they
can be proved (§4.4).

The proposal is §5: **one new leaf module, `AbelJacobi/PathPrimitive.lean`, at the pin's names in
namespace `CellPeriods`, in the weakest instance context; every other copy deleted; the reserve's
three rows proved from it.** That is the playbook's "one engine, public — not `private`, and no
shell module" (§2.4 / §4) applied to the block this family kept re-deriving, plus the `Prelude.lean`
precedent for a home wired to the *union* of the pin files its rows come from.

## 1. Why it survived three instruments

Three separate shields, each of which is a real property of the tree and none of which is a reason:

1. **`private`.** Three of the four copies are `private` (PathIntegralCalculus's 19, PeriodLatticeSpan's
   9). `check_port.py` skips them outright (`if priv: continue`, line 473), so the statement checker
   never compared them; and `private` names cannot clash, so the kernel never forced the issue either.
2. **The namespace.** The pin writes the block in *three* namespaces for the same laws — `CellPeriods`
   (the `S_*_CellDissection_*` files), `LoopRealisation` (the `S_*_exists_path_forall_*` file), and
   `SpanRealProof.IsPrimitiveAlong.{symm,trans}` (the `S_*_span_real_*` file, where the pin mangles
   them as `private theorem _root_.…`; the port dropped the `private`, §4.1). The port copied each
   spelling into the module that ported that file, so no two copies are ever the *same qualified
   name* and nothing has to be resolved.
3. **The dedup granularity.** The family straddles two directories. The B1 dedup pass measured
   `topics/deligneSerre/TOPIC-abel-jacobi-normalization-supplier.md` §6.1's "20 / 117 and 0 / 0"
   **per directory**, so a pair in `CellDissection/` and `AbelJacobi/` was outside every run it made.
   Re-run today over both directories in one invocation:

   ```bash
   python3 tools/deps/dedup.py AlgebraicCurve/AbelJacobi AlgebraicCurve/CellDissection \
       --limit 0 --cross
   # 1169 declarations in 18 modules; 41 clusters; 349 removable lines
   ```

   of which the calculus family is 19 clusters / ≈ 185 lines. Run per directory, the same instrument
   reads **9 / 85** for `CellDissection` and **0 / 0** for `AbelJacobi` — the family is 0 % visible
   either way.

A fourth, subtler point: `dedup.py` **misses the `SpanRealProof` copies even in one run.** They are
in no cluster at all, because `IsPrimitiveAlong.symm`'s statement is spelled
`g ∘ unitInterval.symm` there and `fun t => g (unitInterval.symm t)` in the other three — same
proposition, and `port_advise.shape_of` does not normalise `comp` against a lambda. So the 349 is a
**lower bound**: `SpanRealProof.IsPrimitiveAlong.symm` (12 L), `.trans` (79 L),
`SpanRealProof.pathIntegral_symm` (11 L) and `pathIntegral_trans` (12 L) are 114 more lines of the
same laws that no tier reports. `check_port` also *passes* them: `PeriodLatticeSpan.lean` reads
`3 ok, 0 mismatch, 0 missing`, because its two public dotted rows are matched by name against the
pin's dotted rows.

**Consequence for the process, independent of this family:** a dedup gate scoped to a set or a
directory is not a gate. The pin's `S_` files are self-contained, so *every* pin prelude is a
cross-file family, and the port's module boundaries do not coincide with the pin's file boundaries.
Any future pass must run over the whole cone (or at least over directory pairs), and `dedup.py`'s
comp-vs-lambda blind spot is worth a tools note.

## 2. The family, law by law

Statements compared by hand; "same" means the same proposition up to binder names.

| law | copies |
|---|---|
| primitive uniqueness / constancy (`sub_eq_sub_of_isPrimitiveAlong`) | `Residue:656` (public, 33 L) · `PathIntegralCalculus:449` `eventually_sub_eq` (private) · `PeriodLatticeSpan:244` `eventually_eq_add_of_hasDerivAt` (private) · `PeriodLatticeSpan:261` `IsPrimitiveAlong.sub_eq_sub` (private) — **4 spellings, 1 law** |
| endpoint law (`pathIntegral_eq_of_isPrimitiveAlong`) | `Residue:685` (public) · `PathIntegralCalculus:196` `..._endpoint_...` (public, same name-space) |
| reversal of a primitive (`isPrimitiveAlong_symm`) | `Residue:722` · `PathIntegralCalculus:485` · `PeriodLatticeSpan:285` `SpanRealProof.IsPrimitiveAlong.symm` (pin-`private`, port-public — §4.1) |
| reversal of the integral (`pathIntegral_symm`) | `Residue:733` (conditional) · `PathIntegralCalculus:497` (conditional) · `PeriodLatticeSpan:308` (**unconditional**) · `Periods:72` (**unconditional, public**) |
| reflexivity (`isPrimitiveAlong_const_refl`, `pathIntegral_refl`) | `Residue:707,717` · `PathIntegralCalculus:464,475` |
| concatenation of primitives (`isPrimitiveAlong_trans`) | `Residue:775` (61 L) · `PathIntegralCalculus:544` (64 L) · `PeriodLatticeSpan:340` `IsPrimitiveAlong.trans` (79 L) — three different proofs of one law |
| concatenation of the integral (`pathIntegral_trans`) | `Residue:836` · `PathIntegralCalculus:608` · `PeriodLatticeSpan:421` |
| the interval glue (`dbl`, `dbl'`, `continuous_dbl`, `continuous_dbl'`, `trans_apply_of_le`, `trans_apply_of_not_le`, `dbl_zero`, `dbl'_one`, `dbl_half`, `dbl'_half`, `transPrim`) | `Residue:740–773` (12 public pin rows) · `PathIntegralCalculus:508–542` (private twins) · `PeriodLatticeSpan:320–334` `transPrimitive*` (a *different* glue, `Set.IccExtend` instead of `projIcc`) |
| existence closure (`exists_isPrimitiveAlong_trans`, `_symm`) | `Residue:850,857` · `PathIntegralCalculus:624,631` |
| reversed-existence iff | `PeriodLatticeSpan:299` (only copy) |

Consumers outside the carriers: `PeriodsResidues:2699`, `ReciprocityRaw:1081,1181,1259`,
`PeriodLatticeSpan`'s own maximum-modulus proof, `Periods:78,81,83`, and
`Reserve/AbelJacobi/Normalization.lean:261,263,267,269`.

## 3. What is *not* duplication in the same report

Recorded so the next pass does not re-litigate:

* **`Assembly` ↔ `CellFamily`, 76 lines** (`sideOf_bij`, `orient_pair_of_not`, `endPt*`, `IdxE`,
  `IdxV`, `VertSet`): the two carriers differ (`IdxC`/`cellOf` are `def`s of the concrete
  `AssemblyData` in one and fields of the paired family in the other), so sharing a body would
  re-parent a public structure. Both headers already say so; the shape tier cannot see it.
* **`PeriodsResidues.pathIntegral_sum`** (16 L) is an *adapter*: it keeps the pin's `hregsum` binder
  that the port's headline `AlgebraicCurve.pathIntegral_finset_sum_smul` dropped, and its body is
  one line. A deliberate shape difference, correctly localised — the pattern the playbook calls the
  adapter rule. (It must stay, but its docstring should stop claiming to be a re-proof.)
* **`pathIntegral_eq_endpoint_of_isPrimitiveAlong`'s `omit`** of the curve instances: a legitimate
  strengthening, verified harmless by `check_port` (it matches the pin's row by content:
  `ok -> P2M/…S_pathIntegral_finset_sum_smul.lean:288 [pin name …pathIntegral_eq_of_isPrimitiveAlong]`).
  The *name* is the defect, not the context.

## 4. The deeper duplications

### 4.1 The same law public under two namespaces, and one over-export

`CellPeriods.isPrimitiveAlong_symm` / `CellPeriods.isPrimitiveAlong_trans` (Residue) and
`SpanRealProof.IsPrimitiveAlong.symm` / `.trans` (PeriodLatticeSpan) are **public homonyms** — four
public declarations, two propositions. This is the endpoint-law defect again, one layer down, and it
comes with a faithfulness defect: **the pin's two are `private`**

```lean
-- pin S_AlgebraicCurve_span_real_pathPeriodLattice_eq_top.lean:579, 630
private theorem _root_.AlgebraicCurve.SpanRealProof.IsPrimitiveAlong.symm …
private theorem _root_.AlgebraicCurve.SpanRealProof.IsPrimitiveAlong.trans …
```

while `PeriodLatticeSpan`'s header asserts they "are the pin's two exported helpers and are public".
They are not exported by the pin; the port added that surface, which is why `check_port` diffs them
(`3 ok` on that module, two of them these rows) and why the pair reads as pin-faithful. Deleting
them (§5.2) therefore *tightens* the port toward the pin, and PeriodLatticeSpan keeps one public
declaration (`span_real_pathPeriodLattice_eq_top`); Periods' single dotted call site
(`SpanRealProof.IsPrimitiveAlong.symm`, line 78) reads the shared one.

### 4.2 Conditional vs unconditional: the one law that is genuinely two

`pathIntegral_symm` is stated *conditionally* (`h : ∃ g, IsPrimitiveAlong θ γ g`) in two modules
(`Residue`, `PathIntegralCalculus`) and *unconditionally* in two (`PeriodLatticeSpan`, `Periods`) —
see §4.5 for which one is the declaration. Same for `pathIntegral_refl`. These are not renames: the
unconditional form is strictly stronger and is the one the reserve consumes. The rule that follows:
the **strongest pin statement** becomes the declaration (the `span_real` copy is unconditional, so
that is a pin statement, not the port's invention), and the conditional form is not kept — a site
with a witness instantiates the unconditional law at no cost.

### 4.3 `differentialCoeff_mem` and its neighbours

Three `private` copies of the `0 ≤ ordDifferential` form
(`PathIntegralCalculus:107`, `LocalCalculus:175`, `PeriodsResidues:179`) while the *public* home
`PrimitiveAlongProof.differentialCoeff_mem` states the `regularDifferentials` form — a different
proposition, so this is not a merge, it is a missing second home: the `ordDifferential` form belongs
next to the primitive calculus (it is what a primitive's chart coefficient integrality needs) and
should be public once. Same for `eventually_mem_toValuationSubring` (2 copies) and, lower priority,
`dCoordFn_mem` (2 private), `isRational`/`place_isRational` (3 private), `periodic_apply_arg` (2
public — a real duplicate, `Prelude` was supposed to be the home), `cell_bdry_periodic` /
`bdry_add_two_pi` (2 public), `nxt_bijective` (2 public), `wordMatrix_of_not_mem` (2 public),
`image_finset_eq_range` / `…'`. Each of the public ones is a candidate of the same "one law, two
names" class; each needs its own statement check (the shape tier's instance-context false positive
is common in this cone).

### 4.4 The reserve's calculus is the port's calculus

This is the substantive one, and it is what step E actually needs.
`Reserve/AbelJacobi/Uniformization.lean` assumes four rows of this calculus as `sorry`:

```text
pathIntegral_add    (156)   pathIntegral_smul   (162)
pathIntegral_trans  (355)   ordDifferential_nonneg_of_mem_regularDifferentials (168)
```

All four are now **proved in the tree**: `CellPeriods.pathIntegral_add`/`pathIntegral_smul`
(`PathIntegralCalculus:269,285`), the transport law in §2, and
`CellPeriods.ordDifferential_nonneg_of_mem_regularDifferentials` (`ReciprocityRaw:362`).
The reserve's shapes are *premise-free* by design (§"no proof-step premises" in that file's header):
they drop the `∃ primitive` hypothesis that every port copy carries. That is a strictly stronger
proposition, and it is *derivable* — `CurveData` supplies `hfg`/`IsCurveOver`, `HasCurveCharts` **is**
the port's chart hypothesis `hF` field for field, the section supplies `IsManifold`/`T2Space`, and
`AlgebraicCurve.exists_isPrimitiveAlong_of_forall_ordDifferential_nonneg` (`PrimitiveAlong:765`)
turns regularity into exactly the existence (and uniqueness) the port's laws take. So each reserve
row is a three-to-five-line corollary, not an obligation.

**Caveat, found while planning the edit.** The three rows are stated *without* `[HasCurveCharts F]`.
The class is declared at `Uniformization:143`, but it is **not** a section variable there (the
section carries `[CurveData F]` only), and every later statement that needs the chart datum carries
`[HasCurveCharts F]` explicitly (`:190, 205, 213, …`). Without it the port's proofs do not apply:
`pathIntegral_add` needs the chart reading of `u + w` to be the sum of the two readings, which is
`HasCurveCharts`. So the three rows are not merely *unproved*: they are under-hypothesised.

**Who supplies `HasCurveCharts`? Nobody — it is not a hypothesis, it is a term.** The class has one
declaration site (`Uniformization:143`) and thirteen use sites, all of them hypotheses; `Reserve/`
contains no producer, and even the modular block (`Uniformization:904`, `XH M H`) takes it as a
hypothesis. What the port has is better than a producer: `RiemannSurfaceGlue.ParamData F`
(`Place/ChartedSpace.lean:85`) *is* the reserve's bundle, with `topology`, `charted`, `isManifold`,
`t2Space`, `orderClause` and (given `hfg`) `compactSpace`, `connectedSpace` as projection theorems
(`:237, 240, 260, 350, 386, 404, 285`), and `nonempty_paramData hfg` inhabits it from `hfg` +
`[IsCurveOver ℂ F]` alone. So the reserve's seven surface premises

```text
[TopologicalSpace] [ChartedSpace] [IsManifold] [CompactSpace] [T2Space] [ConnectedSpace] [HasCurveCharts]
```

are one `ParamData` spread out as premises, while the honest input is only `[CurveData F]`
(hfg + IsCurveOver + HasCanonicalDivisor). A consumer at a concrete curve therefore *cannot* supply
them: the only way it gets them is the existential, and then it can no longer instantiate statements
that quantify over an arbitrary `[ChartedSpace]` plus a separate compatibility axiom.

Three routes, ranked by who ends up supplying:

* **C (recommended): build the surface once, in the reserve.**
  ```text
  noncomputable def surface (F) [Field F] [Algebra ℂ F] [CurveData F] : ParamData F :=
    Classical.choice (nonempty_paramData (F := F) CurveData.hfg)
  noncomputable instance [CurveData F] : TopologicalSpace (Place ℂ F) := (surface F).topology
  noncomputable instance [CurveData F] : ChartedSpace ℂ (Place ℂ F) := (surface F).charted
  ```
  Then `IsManifold`, `CompactSpace`, `T2Space`, `ConnectedSpace` and the chart-reading clause are
  `(surface F).…` *proofs*, the seven premises leave every reserve statement, `HasCurveCharts`
  becomes a `def` (or disappears), and the four `sorry`s above close from the port's laws with
  `hF := (surface F).orderClause`. Consumers supply the algebra and nothing else; the interface
  becomes a statement about *the* surface rather than about any compatible charted structure, which
  is what its own header already claims. Diamond check: `CurveData` occurs in exactly three files
  (`Uniformization`, `Interface`, `Normalization`) and no other `Reserve` module assumes it, so the
  preconditioned instances cannot compete with the general `[ChartedSpace]` hypotheses of
  `Reserve/AlgebraicCurve/ChartIntegral.lean` or `Reserve/Analysis/Complex/ChartedCurveIntegral.lean`.
* **A (stopgap):** fold the chart clause into `CurveData` as a field. Cheap (no construction sites to
  update), but it changes nothing about *who supplies it* — it only stops the inconsistency where
  thirteen statements carry the datum and three do not.
* **B (reject):** add `[HasCurveCharts F]` to the three rows. It puts a premise no consumer can
  discharge onto the calculus itself, which is the worst of the three.

That is an interface decision, not a dedup one. It is recorded here rather than taken: step E must
settle it first, because `exists_riemannFrameData` (`Normalization:49`) carries the same eight-premise
bundle, so route C simplifies the frame's statement as well.

#### 4.4.1 Where the regress stops

Route C moves the question down one level — who supplies `CurveData F`? — so it has to have an
answer. It does, but only after a declaration fix.

`CurveData` is declared (`Uniformization:130`) with the two *topological* instances as class
parameters:

```lean
class CurveData (F) [Field F] [Algebra ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] : Prop where
  hfg : IsFunctionField ℂ F
  isCurveOver : IsCurveOver ℂ F
  hasCanonicalDivisor : HasCanonicalDivisor (K := ℂ) (F := F)
```

None of the three fields mentions a topology — `IsFunctionField` is the transcendental/finite-dimension
datum, `IsCurveOver` extends `HasPrincipalDivisors` and adds residue-field finiteness and a rank-one
Kähler module (`Defs/IsCurveOver.lean:23`), `HasCanonicalDivisor` is about divisors of differentials
(`Defs/CanonicalDivisor.lean:136`) — so `CurveData F` is really `CurveData topo charted F`: the
algebraic input is *indexed by the surface it is supposed to produce*. That is why it cannot be
supplied before the surface exists, and it would make route C circular (the canonical topology is a
different parameter tuple). **Drop the two parameters.**

Then the chain terminates:

| datum | who supplies | status in the tree |
|---|---|---|
| `[Field F] [Algebra ℂ F]` | the consumer | trivial |
| `CurveData F` — hfg + IsCurveOver + HasCanonicalDivisor | the consumer: real mathematics about `F` | 2 of 3 for the modular curve (below); `HasCanonicalDivisor` owed |
| `ParamData F` — topology, charts, manifold, compact, T2, connected, chart reading | the reserve, by construction (`nonempty_paramData`) | ported and proved |
| the calculus, the frame, Abel–Jacobi | follows | ported / step E |

The three fields are not equally available:

* `hfg` and `IsCurveOver` **are already proved for the ℂ-side modular function field**:
  `ModularCurve/XH/JHDescent.lean:219` (`hfgC`) and `:228` (`isCurveOverC`, local notation
  `FC F₀ = laurentBaseChange ℂ F₀` at `:121`), both under `[Fact (HFG ℂ F₀)]`. Since
  `XH M H = ↥(laurentBaseChange ℂ (xHFunctionField M H))` (`Uniformization:540`), the reserve's
  modular mouth is `F₀ := xHFunctionField M H` away from a `CurveData` instance — they are registered
  `[local instance]` only inside `JHDescent`.
* `hasCanonicalDivisor` is **owed**, and it is a pin-level hypothesis too
  (`Definitions/Def_AlgebraicCurve_CanonicalDivisor.lean:14` in the pin has the same class), so it is
  a known obligation rather than something the reserve invented. It looks cheap — finite support of
  `v ↦ v.ordDifferential ω` from `HasPrincipalDivisors` plus the rank-one Kähler module — but it is
  not in the tree.

So the answer to "who supplies it" is: **the consumer supplies `CurveData` (two thirds already proved
for the modular curve, the third owed), the reserve supplies the surface, and nothing else is
supplied by anyone** — which is the shape `refactor.md` asks for ("if the argument can be made in one
place don't split it"). The interface's eight-premise bundle is then one hypothesis plus one
construction.

Why it matters beyond tidiness: the topic's own status note (§6.1, "steps 1 and 2 are landed") says
the reserve's five proved facts "inherit `sorryAx` only through the reserve's stated calculus … which
is the plan's own obligation and the first layer of Step 3". Step 3 is ported. Until the reserve's
rows are derived from the port's, `exists_riemannFrameData`'s frame fields cannot be written without
carrying `sorryAx` through the calculus — i.e. **step E is blocked on this**, and no amount of frame
work fixes it.

One row is *not* a derivation but a restatement: `periodLattice_realSpan` (reserve, `sorry`) is the
basis-free `periodLattice` statement, while the ported `span_real_pathPeriodLattice_eq_top`
(`PeriodLatticeSpan:929`) is stated in a basis `b : Fin n → ↥(regularDifferentials ℂ F)` with
coordinates. That needs a bridge lemma (`periodLattice = pathPeriodLattice`-style), which is step 5
work and is flagged in the topic already. It is the same phenomenon — one law, two shapes, no bridge
— not a separate problem.

### 4.5 Which copy is the law

For each row, the survivor must be pinned to a *pin* statement, not to the port's convenience:

| law | survivor's shape | pin copy that fixes it |
|---|---|---|
| endpoint law | conditional on the primitive (as is) | the same statement in every pin file carrying the block, e.g. `S_*_exists_loop_…:504` |
| `pathIntegral_symm` | **unconditional**, binders `(θ) {P Q} (γ)` | `S_*_span_real_…:601` (unconditional) — *not* the port's `(γ) (η)` order |
| `pathIntegral_refl` | conditional (pin's shape); `public`, since `PathIntegralCalculus`'s LoopRealisation block calls it | `S_*_exists_path_forall_…:82` |
| `isPrimitiveAlong_symm` / `_trans` | `fun t => g (unitInterval.symm t)` spelling, `{g g'}` | `S_*_exists_loop_…:540,591` |
| glue (`dbl` … `transPrim`) | `projIcc`, not `Set.IccExtend` | `S_*_exists_loop_…:556–588` |

The `IccExtend` variant is the pin's *other* glue for the same object; the port keeps one.

## 5. Proposal

**Principle.** One law, one statement, one proof. A second *statement* is allowed only when the
proposition genuinely differs (a strictly stronger or a specialised form), only at the consumer that
needs it, and only as a one-application corollary; a second *proof* is never allowed.

### 5.1 The home (new module)

`FLTForHuman/AlgebraicCurve/AbelJacobi/PathPrimitive.lean`

* **imports:** `Defs/ComplexLineIntegral` plus Mathlib (`Topology.Path`, `LocallyConstant`,
  `MeanValue`, `Normed.Module.Convex`). Nothing else — that is the whole dependency of the calculus,
  and it is why a leaf module is possible.
* **context:** `[Field F] [Algebra ℂ F] [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]`
  — Residue's `section Prim` context, the weakest. Verified harmless: `check_port` already accepts
  the `omit`-strengthened endpoint law by content, so the strengthenings are free.
* **namespace:** root `CellPeriods`, not `AlgebraicCurve.CellPeriods` — the tree carries *both*, and
  the block's base text (Residue's `section Prim`) is at root (§7.1). The port's other half of the
  path-integral vocabulary (`pathIntegral_add`, `pathIntegral_smul`, `pathIntegral_sum`,
  `IsPrimitiveAlong.add'/smul'`) is in the *nested* `AlgebraicCurve.CellPeriods`, so the two must not
  be confused: the home's names are `CellPeriods.*`, unqualified at the four bare call sites in
  `PeriodsResidues` and `ReciprocityRaw`, and qualified as `CellPeriods.` from the `AbelJacobi`
  consumers.
* **contents:** Residue's `section Prim` (22 declarations; the pin's are public there, so they stay
  public), with two changes: `pathIntegral_symm` takes the unconditional `span_real` shape
  (§4.5), and `eventually_sub_eq` is the *one* constancy lemma, replacing the pin's
  `IsPrimitiveAlong.sub_eq_sub` / `eventually_eq_add_of_hasDerivAt` spellings (§2, row 1).
  `isPrimitiveAlong_const_refl` drops to `private` (its only consumer is `pathIntegral_refl`, which
  stays public: `PathIntegralCalculus`'s `LoopRealisation` block calls it with an existence witness).
  Add
  `differentialCoeff_mem` in the `0 ≤ ordDifferential` form (§4.3) if the frame proof needs it.
* **wire:** `spec-pin:` for the union of the pin files whose rows it holds —
  `S_*_CellDissection_exists_loop_pathIntegral_eq_sum_cycle_mul_edgeInt` (the `CellPeriods`
  spelling of the whole block),
  `S_*_exists_path_forall_pathIntegral_eq_sum_mul` (the `LoopRealisation` block, same names), and
  `S_*_span_real_pathPeriodLattice_eq_top` (the unconditional `pathIntegral_symm`). Three lines.
  The pin's dotted `SpanRealProof.IsPrimitiveAlong.{symm,trans}` are **`private`** (pin 579, 630), so
  they need no wire and no home: they are the pin's internal spelling of `isPrimitiveAlong_symm` /
  `_trans`. This is `CellDissection/Prelude.lean`'s established pattern, and it is the *only* way a
  home can hold rows that the pin states in three files.

`PathPrimitive` is a leaf, so no import graph inverts: `CellDissection → AbelJacobi` is already the
direction (Residue imports `AbelJacobi.PrimitiveAlong`), and `PathIntegralCalculus`,
`PeriodLatticeSpan`, `Periods` all import the new home instead of carrying the block.

### 5.2 The edit list

| module | delete | replace with |
|---|---:|---|
| `CellDissection/Residue.lean` | 651–862 (212 L) | `import …AbelJacobi.PathPrimitive` |
| `AbelJacobi/PathIntegralCalculus.lean` | 183–229 (47 L), 447–634 (188 L) | import; its own calculus (`pathIntegral_add/smul/sum`, `readDifferential_*`) stays, its 6 call sites of `…_endpoint_…` renamed |
| `AbelJacobi/PeriodLatticeSpan.lean` | 238–432 (195 L) | import; `trans` becomes the home's `isPrimitiveAlong_trans`, `pathIntegral_symm` the home's unconditional one, `pathIntegral_of_not_exists` a one-line `private` unfold if still wanted, `exists_isPrimitiveAlong_symm_iff` stays (only copy); the two over-exported public rows `SpanRealProof.IsPrimitiveAlong.{symm,trans}` go (§4.1), leaving one public declaration |
| `AbelJacobi/Periods.lean` | 71–90 (20 L) | import; its `open`/call sites unchanged |
| `CellDissection/PeriodsResidues.lean` | — | keep the `pathIntegral_sum` adapter; rewrite its docstring to say it is an adapter |
| `Reserve/AbelJacobi/Uniformization.lean` | the four `sorry`s at 159, 164, 169, 358 | **deferred on the §4.4 caveat**: the rows need the chart datum in scope first. Once settled, each becomes a corollary of the home + `exists_isPrimitiveAlong_of_forall_ordDifferential_nonneg` (`import …AbelJacobi.PathPrimitive`) |
| `Reserve/AbelJacobi/Normalization.lean` | — | 2 binder orders at 263, 269 |
| `Reserve/AbelJacobi/Interface.lean` | — | §prose at line 75 references `pathIntegral_trans`; one line |

Net ≈ **690 → ≈ 225 lines**, and four reserve `sorry`s gone.

### 5.3 Naming decision to record

The pin spends **three namespaces** on one block (`CellPeriods`, `LoopRealisation`,
`SpanRealProof.IsPrimitiveAlong`). The port keeps **one**, root `CellPeriods`, and each retired module
says so in its header — the same sentence `Residue`/`Prelude` already carry for the loop rows ("two
identical statements in two namespaces make every unqualified use site ambiguous, so the rows live
once, as `CellPeriods.*`"). Retiring `LoopRealisation` also retires the port-only name
`pathIntegral_eq_endpoint_of_isPrimitiveAlong`: the law is `CellPeriods.pathIntegral_eq_of_isPrimitiveAlong`,
which is the pin's name *and* the pin's spelling of the file the port already wires.

### 5.4 How to close it

1. `python3 spec/check_port.py --force` on the four port modules: expect `0 mismatch / 0 missing`
   with the `ok` count dropping by the deleted rows (the checker is port-side only — a deleted
   declaration can never create a `missing`; verified against `check_port.py:452-505`).
2. `timeout 115 lake build <module>` per module, importee first, no tree build.
3. `#print axioms` unchanged (`[propext, Classical.choice, Quot.sound]`) on
   `AlgebraicCurve.exists_loops_pathIntegral_reciprocity`,
   `AlgebraicCurve.pathIntegral_finset_sum_smul`, `Complex.integral_radial_loop_eq_two_pi_I_mul_sum_residue`,
   and, once the §4.4 caveat is settled, on the reserve's `pathIntegral_add`/`_smul`/`_trans`.
4. `dedup.py AlgebraicCurve/AbelJacobi AlgebraicCurve/CellDissection --limit 0 --cross`: the 19
   calculus clusters gone; expect ≈ 22 clusters / ≈ 160 lines left, all in §3's "not duplication" or
   §4.3's second tier.
5. `frontier.py --target AlgebraicCurve.exists_loops_pathIntegral_reciprocity` stays 0/0.

### 5.5 Ordering against step E

Do §5.1–§5.2 **before** step E (the frame's `exists_riemannFrameData`), and §5.2's reserve rows
**with** step E: the frame's five fields are read off the reciprocity's five clauses, and step E's
frame vocabulary (loops, primitive existence, third-kind generation) is exactly this calculus. Doing
step E first means writing the frame against a calculus that is about to be replaced, and leaving the
`sorryAx` the topic promised to remove.

No gate conflicts. The work order's gate 6 forbids changing
`Reserve/AbelJacobi/Uniformization.lean`'s *statements*: every row here keeps its statement and only
loses its `sorry`, which is what gates 1 and 5 (`sorry`-free) are asking for. Gate 4's
`0 mismatch / 0 missing` is unaffected for the reasons in §5.4, item 1. The one thing to *not* do is to
restate the reserve's rows in the port's premise-carrying shape: that would be a second proposition
and would change the interface.

## 6. Risks and non-goals

* **Do not merge `Assembly` ↔ `CellFamily`.** Recorded in §3; two carriers, one shape.
* **Do not "fix" the second tier by the report.** `shape` clusters in this cone include
  instance-context false positives; each of §4.3's public pairs needs its own statement read before
  an edit.
* **The wider sweep is a separate pass.** `dedup.py AlgebraicCurve --limit 0 --cross` reads
  **189 clusters / 3167 removable lines** over 226 modules. That number mixes four classes and
  should not be quoted as a budget: (i) families of this kind (`exists_grid_geometry` 236 L,
  `exists_adapted` 116 L, `eq_ord_of_addHom_of_nonneg_iff` 83 L); (ii) pin-faithful twins where the
  pin itself ships two near-identical files (`P1/PerfectResidue` ↔ `P1/TraceEngine`, same row, the
  pin's own duplication, correctly transcribed); (iii) in-flight engine extractions
  (`RadialRegion/Engine/*` ↔ `RadialRegion/*`); (iv) keys the report truncates to a `⊢ letI` prefix
  (an 18-copy cluster over 5 modules) — plausibly a normalisation artifact, to be read before it is
  acted on. A cone-wide pass needs that classification first.
* **Not claimed:** that this is the only duplicated prelude in the B1 wave. It is the one step E
  stands on, it is now measured, and the instrument that should have caught it was scoped too
  narrowly (§1) — which is the reason to run the wider sweep in the refactor round rather than to
  conclude there is nothing else.

## 7. Outcome (2026-12-04)

Executed: §5.1, §5.2 rows 1–5, and the two `Normalization` call sites.

**Landed.** `FLTForHuman/AlgebraicCurve/AbelJacobi/PathPrimitive.lean`, 266 lines, 22 declarations
(21 public; `isPrimitiveAlong_const_refl` private), in the weak context of §5.1, with the
unconditional `pathIntegral_symm (θ) {P Q} (γ)` and the six-file wire. Deleted **53 declarations /
674 lines**: `Residue` 22, `PathIntegralCalculus` 20, `PeriodLatticeSpan` 10, `Periods` 1.
`exists_isPrimitiveAlong_symm_iff` stayed (rewritten on the home's `isPrimitiveAlong_symm`);
`pathIntegral_of_not_exists` was dropped, since the unconditional reversal absorbs its only use. File
sizes: `Residue` 1430→1207, `PathIntegralCalculus` 985→741, `PeriodLatticeSpan` 982→804,
`Periods` 92→58.

**Verified independently of the implementing agent** (re-run, not taken on report):
`check_port --force` reads `PathPrimitive` 21 ok, `Residue` 27, `PathIntegralCalculus` 11,
`PeriodLatticeSpan` 1 — 60 rows, 0 mismatch / 0 missing; `#print axioms` on
`exists_loops_pathIntegral_reciprocity`, `pathIntegral_finset_sum_smul`,
`integral_radial_loop_eq_two_pi_I_mul_sum_residue` and on the home's `pathIntegral_symm` /
`pathIntegral_trans` is `[propext, Classical.choice, Quot.sound]`; every module of the downstream
cone builds (also `PeriodsResidues` 40 s, `ReciprocityRaw` 22 s, `Reciprocity` 5 s); `dedup.py` over
both directories drops **41 clusters / 349 lines → 23 / 177**, with no calculus row left.

**Deviations, registered.**

1. **Namespace = root `CellPeriods`, not `AlgebraicCurve.CellPeriods`** (correcting §5.1/§5.3). The
   pin's `CellPeriods` block sits at root in the `CellDissection` files, and so do the four bare call
   sites in `PeriodsResidues` and `ReciprocityRaw`; homing it at root preserved all 22 fully
   qualified names and needed no call-site edits in those two modules. The cost is that the family is
   now split across two namespaces (§7.1).
2. **`pathIntegral_refl` stays conditional** while `pathIntegral_symm` is unconditional — the pin's
   shape for the former, the only statement in the tree for the latter. Asymmetric but both are pin
   rows; the unconditional reflexivity is a three-line consequence should a consumer ever want it.
3. **The `/-! ### Paths, edges and walks` paragraph went with the block.** It described the moved
   calculus and cross-referenced `PathIntegralCalculus`, which `refactor.md` forbids; the blocks that
   remain in `Residue` (`arcPath`/`edgePath`, the walk induction, the cycle bookkeeping) keep their
   own `/-! ### … -/` headings.

A note on one proof whose shape is load-bearing: `Residue`'s walk induction now rewrites with
`pathIntegral_symm θ` and *not* `pathIntegral_symm θ q`; the goal at that point carries the path
`((edgePath 𝒟 e).cast h1 h2).symm`, so the path must stay implicit. (Attempted the explicit form;
it fails to rewrite.)

### 7.1 Still open

* **The two `CellPeriods` namespaces are the deeper leftover, and the reason this family could hide.**
  Root `CellPeriods`: the home, `Residue`, `Jumps`, `ArcValues`, `PeriodsResidues`, `ReciprocityRaw`.
  Nested `AlgebraicCurve.CellPeriods`: `pathIntegral_add`/`_smul`/`_sum`, `IsPrimitiveAlong.add'`/`_smul'`,
  `ordDifferential_nonneg_{add,smul,zero,finset_sum}`. One law can therefore still be stated once per
  namespace and no tool complains — a `dedup.py`/`check_port` sweep must treat the pair as one
  namespace or this family reads as clean again. Unifying them is a cross-cutting rename (~30 call
  sites in six files): a pass of its own, and the first item for a follow-up.
* **`Uniformization`'s four `sorry`s** — the §4.4 / §4.4.1 decision, unchanged and still the reason
  `exists_riemannFrameData` carries `sorryAx` (now through `Uniformization.pathIntegral_trans` and
  `ordDifferential_nonneg_of_mem_regular_differentials`, both dischargeable; the chart datum is the
  actual decision). The implementing agent's independent reading agrees: fold the chart clause into
  `CurveData`, and the fourth row needs no interface change at all because
  `ordDifferential_nonneg_of_mem_regularDifferentials` already exists at `ReciprocityRaw:362` with the
  identical statement under `[IsCurveOver] [Algebra.EssFiniteType]`.
* **§4.3's second tier** (`differentialCoeff_mem`, `dCoordFn_mem`, `eventually_mem_toValuationSubring`,
  `isRational`/`place_isRational`, `periodic_apply_arg`, `cell_bdry_periodic`/`bdry_add_two_pi`,
  `nxt_bijective`, `wordMatrix_of_not_mem`, `image_finset_eq_range`) — 177 lines in the remaining 23
  clusters, minus the deliberate `Assembly`↔`CellFamily` pairs and the `pathIntegral_sum` adapter.
* **`Periods` keeps three imports it no longer uses** (`PathIntegralCalculus`, `PathPrimitive`,
  `PeriodLatticeSpan`). Deliberate: `Normalization` imports `Periods` rather than the home, so the
  imports are what keep `CellPeriods.pathIntegral_symm` reachable there. Trimming them means giving
  `Normalization` the direct import first.
* **`PeriodsResidues`' `pathIntegral_sum` docstring** still describes itself as a re-proof; §3 says it
  should say adapter (out of scope for this pass).

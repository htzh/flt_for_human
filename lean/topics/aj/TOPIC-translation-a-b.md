# The translation layer — what a merged A–B theory has to identify

Scoping note, 2026-10-26; **status updated 2026-12-07: there is no translation layer, by decision.** Parent:
[../TOPIC-abel-jacobi-port-structure.md](../TOPIC-abel-jacobi-port-structure.md) (§1, §5, §12). Pin
`anthropics/fermats-last-theorem@aa2d8b3`.

The canonical schema this note priced exists as the port's Abel–Jacobi interface: one field datum, the
surface constructed from it, the integral's calculus, the frame and the normalization.

**The translation layer itself is out.** The two sides — A, the modular development
(`ModularCurve/*`), and B, the generic-curve one (`AlgebraicCurve/*`) — stay separate: no cusp-form ↔
first-kind dictionary is built, no `SegmentCompatible`/`LatticeIdentified` comparison is owed, and the two
period lattices are never identified. That was decided when the modular mouth was proved `Path`-free
([deligneSerre/PROPOSAL-modular-mouth-without-bridge.md](../deligneSerre/PROPOSAL-modular-mouth-without-bridge.md)),
and it is recorded in [deligneSerre/PLAN-consumers-clearance.md](../deligneSerre/PLAN-consumers-clearance.md)
§0 with what each side delivers. So the table below is now a **map of what the two sides would have had to
identify**, kept as the record of why they do not need to: fields 3, 5 and 6 are the dictionary, and they
are retired rather than owed. The operator clauses (field 7's consumers) are delivered, on each side in
its own vocabulary.

**Why this note.** The subject's goal is one canonical uniformization. Parent §3 says the way to get there is
simplicity — one definition per object. But the two halves do not share their *objects*: A's are cusp
forms on `ℍ`, functionals on them, and an order-faithful series dictionary; B's are Kähler differentials,
places with charts, and coordinate lattices. Deleting a duplicated definition therefore does not merge
them; a **translation layer** does, and its content is a finite, enumerable list of identifications. This
note is that list, with the status of each, plus the one architectural finding from the W3 scouts that
makes it cheaper than the pin's two-bridge development priced it.

## 1. The two vocabularies

| object | A (modular) | B (Riemann surface) |
|---|---|---|
| the curve | `ℍ / Γ`; function field `xHFunctionField M H` | `Place ℂ F`, `F` arbitrary with `IsCurveOver` |
| the structure | none — series realization, no charts | `[ChartedSpace ℂ (Place ℂ F)] [IsManifold 𝓘(ℂ,ℂ) ω …]`, from B0 |
| the forms | `CuspForm Γ 2` (mathlib) | `Ω[F⁄ℂ]`, `readDifferential v ω` per chart |
| the integral | `periodAlongOf Γ τ₀ τ₁ f`, an explicit interval integral in `ℍ` | `pathIntegral ω γ`, a choice over `IsPrimitiveAlong` |
| the periods | `periodOf Γ γ f = periodAlongOf Γ I (γ • I) f` | `abelJacobiVec b P₀ v` against a basis of `regularDifferentials` |
| the lattice | `periodLatticeOf Γ : Submodule ℤ (Dual ℂ (CuspForm Γ 2))` — basis-free | `pathPeriodLattice b : Submodule ℤ (Fin n → ℂ)` — coordinates |
| the AJ map | `abelFibreSumOf` (upstairs `c : ℍ →₀ ℤ`, pushed down) | `abelJacobiDiv` (downstairs `Divisor ℂ F`) |
| extra structure | Hecke `T/U`, diamond, Tate, `parabolicHoms` | **none** (parent §1: no Hecke action on a general curve) |

## 2. The seven identifications a merged theory needs

| # | identification | device | status |
|---|---|---|---|
| 1 | the curve/field | A's field `xHFunctionField M H` is a curve: `IsCurveOver` + transcendental generator | **have** |
| 2 | the complex structure on `Place ℂ F` | B0's chart construction, **generic in `F`**: `chart v w = evalAt w (t v)`, `t v` a local parameter | **ported** at `AlgebraicCurve/Place/ChartedSpace.lean`; it covers A's field with no second copy |
| 3 | cusp forms ↔ differentials | `CuspForm Γ 2 ≃ regularDifferentials(X_Γ)`, ℂ-linearly | ported at **Γ₀(N)**, and at `Γ_H` by `exists_linearEquiv_tensor_regularDifferentials_x1FunctionFieldBar_cuspForm`; not needed as a *translation*, since each side uses its own |
| 4 | geodesics ↔ paths | `pt` of the geodesic from `I` to `τ`, closed by `pt_smul_of_mem` | **base layer ported** in `ComplexPlaceDictionaryOf.lean`; its analytic Abel consequences are assembled from the delivered modular engine |
| 5 | the integrals | A's explicit interval integral = the primitive difference of the image form, modulo periods | **retired** — stated as `SegmentCompatible` in the Reserve interface and kept there as the record; no live route uses it |
| 6 | the lattices | `periodLatticeOf Γ` = the image of the general `periodLattice` under 3 | **retired** with field 5: the two lattices are not identified, so there is nothing to prove |
| 7 | the divisors | `Finsupp.mapDomain D.pt c` + ramification weights; `Place.deg_eq_one_of_isAlgClosed` (13, **ported**) | in A's `pt`; the weight/degree bookkeeping is A's |

Fields 1, 2, and the base data of 4 and 7 are **ported**; 3 and 5 are the **work**; 6 is a **corollary
of the map-level bridge**. The divisor-level Abel consequences of 4 and 7 remain owed.

**The weight is not a variable.** Every identification above is stated at `CuspForm Γ 2`, and the `2` is
load-bearing rather than conventional. At weight `k` the invariant object is `f (dτ)^(k/2)` — a
`k/2`-tensor — so only `k = 2` gives a 1-form, i.e. something to integrate over a real 1-cycle; and only
at `k = 2` does a primitive satisfy `F ∘ γ = F + c(γ)`, because `d/dτ F(γτ) = f(γτ)(cτ+d)⁻² = f(τ)`. That
constant-difference property is what makes `periodOf` additive, hence `L` the image of `Γ`, hence
`periodLatticeOf` a lattice at all rather than a set of unrelated integrals. So fields 3 and 5 have no
general-weight form: `V ≅ S₂(Γ)` is the one weight at which A's carrier and B's carrier are the same
space, and C3's Hecke/Tate clauses inherit the restriction (`k = 2` is the weight of a Galois
representation with `det = χ_p`, which is what the column needs and why it needs no other weight).

## 3. The finding: translate pointwise, not globally

Parent §5 identifies field 5 as "the integral identification — the gate with no node in the pin", and the W3
scouts ([PLAN-W3-honest-integral.md](PLAN-W3-honest-integral.md) §4c) found that the *global* version of
it is expensive: a chart-invariant honest integral on a charted surface needs a chart-change law for
`readDifferential`, and that law is a Kähler dictionary absent from both the pin and the port.

**It is not needed.** A's integral is *explicitly parametrized* in `ℍ`; B's is a primitive difference, and
both notions are chart-free. So the translation never compares two chart expressions of one form. What it
needs is the **pointwise derivative dictionary**:

  `readDifferential (pt τ) ω` at the charted image of `pt τ` `= f τ · (the derivative of τ ↦ pt τ)`,

i.e. *the form's chart reading at the image point is the cusp form times the map's Jacobian*. That is the
order-level dictionary A already has (`meromorphicOrderAt_realizeOf`: the `q`-expansion realization is
order-faithful), differentiated once — one point at a time, no charts compared, no cocycle.

Two consequences, and they are the reason this note exists:

* **The merged theory does not require the honest-integral question to be settled.** Fields 3 and 5 use
  `IsPrimitiveAlong` (local primitives at the moving point), which is exactly the notion both sides
  already have. The landed W3 modules are a *supplement* — the natural home of the derivative facts on B's
  side — not the translator.
* **Field 3 and field 5 are two faces of one lemma.** "The cusp form `f` is the differential `ω` read at
  `pt τ` up to the Jacobian" *is* both the value-level identification and the derivative-level one; a port
  that writes one without the other will write it twice.

## 4. The asymmetry, and the shape it forces

Three asymmetries decide the architecture; none of them is symmetric and none should be forced to be.

1. **Extra structure is A's.** Hecke, diamond, Tate, `parabolicHoms` live only on A's side (parent §1).
   A merged theory is therefore a neutral uniformization interface **plus A's refinements layered on
   top** — never B carrying Hecke, for which a general curve has no such action.
2. **The charted structure is B's, and it is generic.** B0's construction is uniform in `F`, so A's curve
   gets its charts from B, once. That is the merged theory's single complex structure, not a second one.
3. **The lattice is basis-free; B's coordinates are a presentation.** The reserve interface uses the
   general `periodLattice` on `Module.Dual ℂ (FirstKind ℂ F)`, with `periodMatrix` and `periodLatticeOf`
   as presentations. Merging keeps one lattice with two presentations, not two independent objects.

So the merged statement is a **quotient with two coordinate systems**: one `(Fin g → ℂ) ⧸ L` under field 3,
with `L` simultaneously the periods of a basis of holomorphic differentials and `periodLatticeOf Γ` — and
one uniformization map, Hecke-equivariant because A's action transports.

## 5. How to land it before both instances exist

The playbook's conditional-capstone device (§2.3), which the parent's P4 already sketches for the two
mouths separately, applies cleanly here *at the level of the translation layer* — but the structure has
to be **split**, or it is fillable by one side only.

The fields divide into a **neutral core**, fillable by any presentation of the curve, and a **modular
refinement**, fillable only where there is an `ℍ`:

* **core** — the charted structure (field 2); the carrier `V` with its identification to the holomorphic
  differentials (field 3, which for B is definitional, `V := Ω[F⁄ℂ]`, and for A is the theorem); a basis
  of `V` (field 6); and **Abel's theorem together with inversion** — `IsPrincipal D ↔ abelJacobi D ∈ L`
  plus surjectivity of `abelJacobi` onto `V*/L`, where `abelJacobi` is whichever side's map the instance
  supplies (`abelFibreSumOf` on A, `abelJacobiDiv` on B);
* **refinement** — the geodesic map `pt` (field 4) and the pointwise derivative identity
  `readDifferential (pt τ) ω = f τ · J(τ)` (field 5), which together say that A's `CuspForm Γ 2` is the
  core's `V`;
* the merged canonical uniformization statement derived **from** the core, without additional axioms
  once the core's fields have been proved;
* then two instances: B's general curve (core only) and A's `Γ_H` (core + refinement, field 3 written,
  field 4 from `pt`). Their maps are identified by `SegmentCompatible`; this is the one required
  comparison, and lattice transport alone does not supply it.

**Current statement artifact.** `Reserve/AbelJacobi/Uniformization.lean` now states the general period
datum, the canonical `(C₀)`–`(C₃)` package, the operator refinements and this bridge.
`Reserve/AbelJacobi/Interface.lean` records the 44 D–S obligations. Both are entirely `sorry` at proof
level: they are the conditional statement skeleton, not a completed capstone or a newly ported theorem.

Three points about this list.

1. **Fields 4–5 cannot be in the core.** They mention `ℍ` twice over, and B's curve has neither `ℍ` nor a
   uniformization, so a structure containing them has exactly one fillable instance and says nothing
   about B's input. Splitting it is the same asymmetry §4 states: a neutral interface plus A's
   refinements, never one structure both sides are expected to feed.
2. **The core does not imply the conclusion on fields 2, 3, 6 alone.** Charts, a `g`-dimensional `V`, a
   basis and a derivative identity give the period pairing and the lattice; they do not give
   `Pic⁰ ≅ V*/L`. Abel's theorem (both directions) and Jacobi inversion are what make that equivalence
   true, so they are a field. With the field added the derivation is short and classical —
   well-definedness mod `L` by Abel, openness of the map from the nondegeneracy of the period matrix,
   surjectivity by properness, injectivity by the converse of Abel — and that short derivation, not the
   two analytic bodies, is the reusable skeleton.
3. **The field is filled twice, and the two fillings are not the same theorem.** A pays 563 lines
   (313 + 133 + 117, parent §5: the multiplier/cusp-form witness) and B pays 1,115 (245 + 193 + 677: the
   third-kind differential engine). The same fact holds from the other end: the merged theory
   shares the *statement* of Abel's theorem, not its proof.

The virtue is that the *list* becomes the interface: each instance fills the same canonical statement
rather than duplicating the uniformization schema. This does **not** mean the two instances need never
be compared: at `Γ_H`, `SegmentCompatible` is exactly the map-level comparison that makes the modular
instance an instance of the general one. Once that comparison is proved, the shared derivation is short
and the two analytic fillings need not be unified. The virtue is about statements rather than about
proofs.

## 6. What this says to the wave plan

* The merged theory does **not** wait on the honest-integral decision (§4b/§4c of the W3 plan), and it does
  not need the chart-change cocycle.
* Its own first work is **fields 3 + 5 at `Γ_H`** — the differential dictionary — because it is (a)
  missing everywhere, (b) the one item the merged theory cannot do without: without it A's mouth is not
  an instance of (C), so C1 and C2 are not available at `Γ_H` (§5), and (c) one lemma seen on two faces
  (§3). B's instance does not consume 3–5 at all, since its `V` is `Ω¹` by construction.
* The generic chart structure (2) and the base `ComplexPlaceDictionaryOf`/`pt_smul_of_mem` data (4) are
  already ported; the divisor-level analytic consequences of 4 and 7 remain work. Field 6 follows from
  the map-level bridge; the pin's separate ≈4k spanning development is not an alternative bridge
  hypothesis.

## 7. What the combined theory is, mathematically

Fix the setting: `X` a smooth projective curve over `ℂ` of genus `g`, `V = H⁰(X, Ω¹)` (a `g`-dimensional
`ℂ`-space), `V*` its dual. Both halves prove the same classical statement at two levels of structure:

* **B** chooses a basis `ω₁ … ω_g` of `V`, forms the period vectors `(∫_γ ω_i)_i ∈ ℂ^g` over loops `γ`,
  and concludes `Pic⁰(X) ≅+ ℂ^g ⧸ L`, `L` the `ℤ`-span of those vectors.
* **A** at `X = X_Γ` identifies `V ≅ S₂(Γ)` (`CuspForm Γ 2`), writes `L = periodLatticeOf Γ ⊂ (S₂)*`
  basis-free, and concludes `Pic⁰(X) ≅+ (S₂)* ⧸ L` — with Hecke acting on everything.

So the combined theorem is one statement, for a curve equipped with a form space and an identification of
it with the holomorphic differentials:

> **(C)** there is a free `ℤ`-lattice `L ⊂ V*` of rank `2g`, discrete, with
> `Pic⁰(X) ≅+ V* ⧸ L`,

plus three derived clauses that are *clauses of the same theorem*, not of a second one:

| clause | content | comes from |
|---|---|---|
| **C1** | `L` is free of rank `2g` and discrete (hence `V*/L` is a complex torus) | the period pairing is nondegenerate: the basis theorem, A's 267 / B's mouth's `finrank ℤ L = 2g` |
| **C2** | `#(Pic⁰[n]) = n^{2g}` | **pure lattice algebra**: `Pic⁰[n] = (1/n)L ⧸ L ≅ (ℤ/n)^{2g}` — no Frobenius, no `isAlgebraic` |
| **C3** | modular case only: the canonical map intertwines Hecke `T/U`, diamonds and complex conjugation with their actions on `V*/L`, including lattice stability | A's operator layer, layered on top |

The compatible Tate identification `T_p(Pic⁰) ≅ ℤ_p ⊗ L` is a **further consumer theorem**, not part of
the four mouth clauses. It has its own operator statement and must not be conflated with C3.

B's mouth is **(C)** with `V = H⁰(Ω¹)` and a chosen basis (coordinates on `V*`); A's mouth is **(C)** with
`V = S₂(Γ)`, basis-free, plus **C3**. The *only* new mathematics is the identification `V ≅ H⁰(X, Ω¹)` at
`Γ_H` together with the pointwise derivative dictionary of §3; everything else the two developments share
is the *statement* of (C), and each fills Abel's field in its own vocabulary (§5). The mouths are therefore
two instances of one schema, not two presentations of one proof: at a curve with no `ℍ`-instance A's mouth
is unavailable, and at a curve with no `Ω¹`-instance neither is B's.

Two consequences are worth stating because they are what the combination is *for*:

* **C1 and C2 become local.** In the separated development the rank is *borrowed*: A's
  `finrank_periodLattice_eq_two_mul_genusFF` (80) takes a premise from each side, pairing A's torus
  cardinality with the *algebraic* count (`natCard_torsion_prime_eq_pow_two_mul_genusFF_of_forall_pow_eq_self`,
  144) — the earlier two-route rank coupling. In (C) both facts are consequences of `L`'s own freeness, discreteness and
  rank, so the coupling disappears and the algebraic count is no longer on the path.
* **The uniformization is the same canonical statement**, so at `X_H` the D-S column's reading of the two
  routes (A's 653 versus B's 327) becomes a choice of presentation once the bridge and consumer
  derivations are proved. Away from the
  modular curves the substitution is not available — `V = Ω¹` has no `S₂` companion to present it
  differently — which is the generality mismatch of parent §1, and the reason the two bodies stay
  separate projects.

## 8. Consumer demands, and which clause meets each

| consumer | what it needs | met by | status |
|---|---|---|---|
| `CuspForm.exists_padicGaloisModule_heckeRingH_two_frobenius_relation` (859, the D-S column) | A's (C) at `Γ_H` + Hecke + the Tate identification | **C3 plus the compatible Tate identification** | the one node that needs both halves today; under (C) it needs the canonical package, its operator clause, and the separate Tate comparison |
| `ModularCurve.finite_torsion_jOne` (80) | `Finite (Pic0.torsion … n)` | **C1+C2**: finite index ⇒ finite torsion | already A-only; (C) gives it from the lattice alone |
| `ModularCurve.moduleFinite_and_free_padicInt_tateModule_jH` (327) | `Module.Finite ∧ Module.Free (TateModule …)` | **C1+C3**, or B's hub via C2 | today it reaches B's hub; under (C) it reaches C1 |
| `AlgebraicCurve.Pic0.abelJacobiCard_genus` (113, **fan-in 12**) | `#(Pic⁰.torsion n) = n^{2g}` | **C2** | the biggest arithmetic hub in the subject, and (C) proves it by lattice algebra instead of by the analytic+Frobenius route — the clearest cost win |
| `DrinfeldCurve.abelJacobiCard_drinfeldFunctionField` (288) | the same cardinality for another curve | **C2** at that curve's instance | served by the general (B-shaped) instance of (C) |
| the char-`p` / `q`-expansion column (`abelJacobiCard_genusFF_qExpFunctionFieldC`, 478) | the cardinality for a `q`-expansion function field over an algebraically closed field of any characteristic | **not served** — (C) is analytic over `ℂ` | a real limitation: this consumer keeps the algebraic route, and that route must be ported for it |
| A's own Hecke/Tate column (390, 705, 650, 634) | `V*/L` with Hecke, the char-poly comparison | **C3** | unchanged in scope; only its foundation is now (C) rather than a separate development |

## 9. Assessment — clarity first, cost second, and the cost reduction is modest

**Clarity: a real gain, and it is the main argument.**

1. **One theorem instead of two.** `Pic⁰ ≅ V*/L` with clauses C1–C3 replaces A's mouth, B's mouth, and the
   pair's proof. The subject currently needs an argument (parent §§1, 3, 7) *that the two are separate
   projects*; under (C) they are two instances of one statement, so that argument moves from the
   theorems to the instances. It does not become an implication: (C) is a canonical schema, each instance sits at
   its own curve (§5), and neither mouth follows from the other where its instance is absent.
2. **The arithmetic becomes lattice algebra.** C2 is three lines of group theory
   (`(1/n)L/L ≅ (ℤ/n)^{2g}`) where the pin has a route through Frobenius/`isAlgebraic`. This is the one
   place where the combination is *conceptually* cheaper, not just tidier, because it removes a
   cross-foundation dependency rather than relocating it.
3. **The two-route rank coupling dies** (§7, C1), which was the only node in the earlier coupling that
   takes a premise from each side.
4. **The A-vs-B question stops being load-bearing.** The D-S prune's substitution (A's 653 for B's 327) and
   the earlier "could B carry A" question both presuppose two developments; under (C) they are one
  statement with two
   fillings of `V` — at `X_H` literally the same `V`, elsewhere `V` is `Ω¹` and A has no instance. So the
   substitution is a re-presentation at `X_H` only, which is the curve the column is at, while for the
   consumers that want only the cardinality it is a deletion of B's hub.

**What the combination is not.** It is a dictionary with one map-level bridge, not an implication
between the developments, and the three things it does not do have to be on the record because they are
what the new differential/segment work does *not* buy.

* **It carries no theorem between the halves.** `A_mouth ⊬ B_mouth` — the premise that would close the
  gap is uniformization *plus* a generalisation of A's ambient group from `Subgroup SL(2, ℤ)` to an
  arbitrary Fuchsian group, and A's curve side (`xHFunctionField`, `pt`) is built at a fixed level
  (the generality mismatch of parent §1). `B_mouth ⊬ A_mouth` for the reasons of parent §1 and §7. The
  only formal
  equivalence the merged theory has is a biconditional at one modular curve: (C) + refinement gives
  `Pic⁰ ≅ V*/L` with C1–C2 at `X_Γ`; C3 adds all four operator clauses, including conjugation, and the
  Tate comparison is a separate compatible identification.
* **It does not make Abel's theorem shared.** Its two fillings are 563 and 1,115 lines and are not the
  same statement (parent §5); the structure shares the field, not its proof (§5 point 3). What the
  merged theory deletes is the *statement* work — duplications 3 and 4 of parent §4, plus the earlier
  two-route rank count.
* **It does not generalise in the weight.** Fields 3 and 5 exist at weight 2 only (§2), so the merged `V`
  is A's `V` at one weight, not a family of coefficient systems.

The inversion worth remembering when the plan is priced: the parts that *look* like intuition — the
cusp-form ↔ differential dictionary, the interval-integral ↔ loop-period identity — are exactly the
formal work (fields 3 and 5, ≈500–750 lines); the part that is intuition ("these are one theorem") is
the part that is not formal.

**Cost: no reliable net reduction is established; the reason to merge is coherence, not line count.**

*Spend:* the cusp-form ↔ differential identification at `Γ_H` plus the pointwise derivative dictionary —
the only piece in neither half. The pin has the identification at `Γ₀(N)` in 323 lines
(`exists_linearEquiv_tensor_regularDifferentialsBar_cuspForm`); `Γ_H` needs its own, and the dictionary is
new. Estimate **≈500–750 written**, and it is the one item that must exist before A's instance is filled.
*Not an established saving:* A's row-2 reciprocity (≈4,025, parent §4 item 3) and B's bilinear relation
are analogous inputs to a shared construction schema, **not one theorem**. Deleting A's input would need
a proved common duality statement and its instantiation, not just the bridge. The borrowed-rank route
(80 + 144 and the coupling) is replaceable by C1 once the canonical package is proved.
*Not saved:* parent §4 item 1's ≈8,869. That rewrite needed to replace `pathIntegral`, and the cocycle
scout killed it (§4c of the W3 plan). The combined theory neither needs nor produces that saving — which is
also why it is *robust*: it rests on the pointwise dictionary (§3), not on the unbounded chart-change law.
*Risk:* (C) front-loads the one missing mathematical item, and it is not a transcription — the only such
item on the whole plan. The conditional-capstone route (§5) is what makes that safe: the structure is
written first, the merged statement derived from it without additional axioms after its fields are
proved, and the two instances filled when their fields land. The structure must be split into core and
refinement, and Abel must be a field of it, or the
artifact is a restatement of A's mouth rather than a shared statement (§5).

**Verdict.** Worth doing, for coherence and for C2's cross-foundation removal, not for line count. On
structure it turns "two uniformizations with a translation layer" into "one canonical uniformization
with a modular clause", which is what the subject was for. The claim it supports is narrow and should be
stated narrowly: both mouths become instances of one canonical statement, and nothing is transported
across the curve divide. A's converse duality input is not thereby deleted, and the merged theory cannot
make either Abel theorem, or either development's scope, do the other's work.

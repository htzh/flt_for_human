# WORKORDER HS1 — the residue data of a weight-two cusp form on `ℍ`

**Status: superseded by [WORKORDER-HS2](WORKORDER-HS2-level-one-residue.md) and HS3; the node is not
ported yet.** One node, taken whole: the pin's
`P2M/Sol/S_UpperHalfPlane_exists_residue_cuspForm_div_sub.lean` (344 lines, 15 declarations), whose
wrapper is `Theorems/Thm_UpperHalfPlane_exists_residue_cuspForm_div_sub.lean`. The node is the outer
row of the pin's `ℍ` residue theorem — the row that produces the residue function `c` and hands it to
the residue-sum row below it — and it is the top of the cone
`frontier.py --target UpperHalfPlane.exists_residue_cuspForm_div_sub --include-leaves`: five nodes /
2,501 pin lines. **Porting the target means porting that cone.** Every statement in this node is
mathlib; there is no pin-definition layer in scope.

**What landed, and the correction.** `FLTForHuman/ModularForms/Analytic/CuspFormResidue.lean`, 382
lines, holds the node's engine: 11 of its 15 declarations, **all public and all statement-checked** —
`7 ok / 0 mismatch / 0 missing / 4 own / 0 kw`. The four `own` rows are the only rows this module has,
in the central `spec/decl_markers.tsv`: the pin states those four at its private def `cfad_mob`, which
the port promotes at the prefix-stripped name `mob`, so the statements differ by those occurrences
alone and the rows say so. No in-source `-- pin:` / `-- own:` comment anywhere; the wire is the
header's three `spec-pin:` lines (the node's wrapper and `S_` file, and the sibling file, whose copy of
`residue_unique` the port transcribes and is therefore diffed rather than exempted). No marker is used
to pass anything that is not the pin's statement.

The engine is public on purpose: HS2 and HS3 import `mob`, `mob_coe`, `analyticAt_mob`,
`deriv_mob_ne_zero`, `residue_unique` and `residue_transport` rather than re-proving them, and the
heart's `loc_slash` is one instantiation of `residue_transport`. Nothing here is duplicated below it.

The same run first landed the headline *conditional on the unported sibling row*, registered with an
`own:` row. **That was wrong on two counts and has been withdrawn:** the scope is the cone, not the top
node, and an `own:` row on a weakened statement is a checker bypass, not a verification — it is how a
conditional copy of a pin theorem "passed". The conditional proof body is kept untracked in
`lean/tmp/hs1/` for the final step, and the headline is now stated at the pin's text with no added
hypothesis, beside the residue-sum row it consumes (the rows below it — the two boundary rows, the
level-one row and the sibling — are all ported; the cone's frontier is `needed 0 / 0`).

The remaining deviation is proof-only: the pin's `cfad_omega_rel`/`cfad_slashinv` automorphy steps are
one `slash_action_eqn_SL''` in place of the pin's two. The landed numbers and the seven drift items are
in [TOPIC-residue-theorem-routes](TOPIC-residue-theorem-routes.md) §13.

Companions: [WORKORDER-AJ2](WORKORDER-AJ2-criterion-b-side.md) §3.4 (what the block buys and why the
port buys it), [TOPIC-residue-theorem-routes](TOPIC-residue-theorem-routes.md) §4 (the measured shape
of the three-node chain), [refactor.md](../refactor.md) (the code standard). Pin
`anthropics/fermats-last-theorem@aa2d8b3`, port mathlib `v4.34.0`.

## 1. Scope

**In scope.** The pin file above, whole: every declaration it makes is made in the port, at the
pin's statement, in the pin's proof structure. One module.

**The one out-of-scope premise.** The pin's proof ends with a call to the *next* node down,
`UpperHalfPlane.sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant` (435 lines), which is not
ported and is not this order's work. It enters the port as **one explicit hypothesis on the
headline**, at the pin's own statement of that row (quoted in §2.2). That is the whole deviation:
when the sibling node lands, its theorem is that binder's value and the port's proof is the pin's
last line. Do not weaken it, do not re-spell it, and do not take a special case of it as the binder —
the hypothesis is the general row, quantified over its own `Γ`.

**Not this order.** The sibling row itself; the level-one row
`UpperHalfPlane.levelOne_sum_residue_div_card_stabilizer_eq_zero` (1,383 lines) and the boundary
row `UpperHalfPlane.integral_mul_eq_zero_of_periodic_of_tendsto_atImInfty` (113 lines) that it
consumes; the cusp form → differential dictionary; the pin's `circle_value`/`sum_Zf_eq` rows; the
AJ2 assembly. Nothing in this order invents mathematics: if a step looks like it needs a new
argument, it is a misreading of the pin — report it, do not write it.

## 2. Source

### 2.1 Files

| role | pinned path (`aa2d8b3`) | lines |
|---|---|---|
| the node | [`P2M/Sol/S_UpperHalfPlane_exists_residue_cuspForm_div_sub.lean`](https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/P2M/Sol/S_UpperHalfPlane_exists_residue_cuspForm_div_sub.lean) | 344 |
| its wrapper (the statement the checker diffs) | [`Theorems/Thm_UpperHalfPlane_exists_residue_cuspForm_div_sub.lean`](https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/Theorems/Thm_UpperHalfPlane_exists_residue_cuspForm_div_sub.lean) | 24 |
| the hypothesis's wrapper | [`Theorems/Thm_UpperHalfPlane_sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant.lean`](https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/Theorems/Thm_UpperHalfPlane_sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant.lean) | 17 |

A local clone is at `~/proj/fermats-last-theorem`, and copies of the three `S_` files of the chain
are in `lean/tmp/aj2-w1/pin/`. Read the clone; never edit it.

### 2.2 The headline, verbatim

From the wrapper (the statement the checker diffs), with the one added hypothesis at the end:

```lean
theorem UpperHalfPlane.exists_residue_cuspForm_div_sub (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (f : CuspForm Γ 2) (F : ℍ → ℂ)
    (hF : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ))
    (hΓ : ∀ γ ∈ Γ, ∀ τ : ℍ, F (γ • τ) = F τ) (t : ℂ)
    (hsimple : ∀ τ : ℍ, meromorphicOrderAt (fun z : ℂ => F (ofComplex z) - t) (τ : ℂ) ≤ 1)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ t ∧
      Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L))
    -- the unported sibling row, at its pin statement; the port's only hypothesis not in the pin
    (hres : ∀ (Γ' : Subgroup SL(2, ℤ)) [Γ'.FiniteIndex] (ω : ℍ → ℂ) (c : ℍ → ℂ) (S : Finset ℍ),
      (∀ γ ∈ Γ', ω ∣[(2 : ℤ)] γ = ω) →
      (∀ σ : SL(2, ℤ), ∃ δ : ℝ, 0 < δ ∧
        (ω ∣[(2 : ℤ)] σ) =O[atImInfty] fun τ : ℍ => Real.exp (-δ * τ.im)) →
      (∀ τ : ℍ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
        ∀ᶠ z in 𝓝[≠] (τ : ℂ), ω (ofComplex z) = c τ / (z - τ) + g z) →
      (∀ τ : ℍ, c τ ≠ 0 → ∃ σ ∈ S, ∃ γ ∈ Γ', γ • σ = τ) →
      (∀ σ ∈ S, ∀ σ' ∈ S, ∀ γ ∈ Γ', γ • σ = σ' → σ = σ') →
      ∑ σ ∈ S, c σ / Nat.card (MulAction.stabilizer Γ' σ) = 0) :
    ∃ c : ℍ → ℂ,
      (∀ τ : ℍ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
        ∀ᶠ z in 𝓝[≠] (τ : ℂ),
          f (ofComplex z) / (F (ofComplex z) - t) = c τ / (z - τ) + g z) ∧
      (∀ γ ∈ Γ, ∀ τ : ℍ, c (γ • τ) = c τ) ∧
      (∀ τ : ℍ, c τ ≠ 0 →
        0 < meromorphicOrderAt (fun z : ℂ => F (ofComplex z) - t) (τ : ℂ)) ∧
      ∀ S : Finset ℍ, (∀ τ : ℍ, c τ ≠ 0 → ∃ σ ∈ S, ∃ γ ∈ Γ, γ • σ = τ) →
        (∀ σ ∈ S, ∀ σ' ∈ S, ∀ γ ∈ Γ, γ • σ = σ' → σ = σ') →
        ∑ σ ∈ S, c σ / Nat.card (MulAction.stabilizer Γ σ) = 0
```

The rest of the file is the pin's `private` prelude (§3); the headline's proof is the pin's, with
`hres Γ (fun v => f v / (F v - t)) (fun τ => (p τ).1) S …` as its last line.

### 2.3 The header wire

```
spec-pin: Theorems/Thm_UpperHalfPlane_exists_residue_cuspForm_div_sub.lean
spec-pin: P2M/Sol/S_UpperHalfPlane_exists_residue_cuspForm_div_sub.lean
```

The first is the wrapper whose statement text the headline transcribes; the second makes the pin's
`private` prelude visible to the checker's content tier (see §4.4). **Retired:** the `own:` row below
registered the first landing's *conditional* headline and is gone — a pin theorem is stated at the
pin's text with no added hypothesis, or not stated. The row is kept here only as the record of what
was withdrawn:

```
FLTForHuman/ModularForms/Analytic/CuspFormResidue.lean	UpperHalfPlane.exists_residue_cuspForm_div_sub	own: conditional on the unported pin row UpperHalfPlane.sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant, carried as the binder hres at its pin statement; discharged by one application when that node lands
```

## 3. Deliverable

**Module** `FLTForHuman/ModularForms/Analytic/CuspFormResidue.lean`, engine namespace
`UpperHalfPlane.CuspFormResidue` (pin pipeline namespace dropped), headline in `UpperHalfPlane`.
The `ModularForms/Analytic` home is the `ℍ`-analysis theory, beside
`PointStabilizer.lean` (orders at elliptic points) and `CuspBoundedness.lean`; the node's consumer is
the period side, which already imports `ModularForms`. Imports: specific mathlib modules only —
`Mathlib.NumberTheory.ModularForms.Basic`, `…ModularForms.QExpansion`,
`Mathlib.Analysis.Meromorphic.Order`, `Mathlib.Analysis.Complex.UpperHalfPlane.Manifold`,
`Mathlib.GroupTheory.GroupAction.Quotient` (or whatever the pin's `Finite.exists_ne_map_eq_of_infinite`
needs). No `import Mathlib`.

**Declarations.** Pin line ranges in the second column; the port's names are the third (no `cfad_`
tokens — that prefix is a pipeline label). The last column is the visibility decision: the engine is
**public** where it is real mathematics that the sibling node and the level-one heart will import
(§5), `private` only for glue.

| pin | lines | port name | visible |
|---|---|---|---|
| `cfad_resUnique` | 12–31 | `residue_unique` | public |
| `cfad_dslope_analytic` | 33–36 | `analyticAt_dslope` | private |
| `cfad_resTransport` | 38–77 | `residue_transport` | public |
| `cfad_exists_expansion` | 79–118 | `exists_principalPart_of_meromorphicOrderAt_le_one` | public |
| `cfad_det_one`, `cfad_det_pos` | 120–128 | `det_mapGL`, `det_mapGL_pos` | private |
| `cfad_mob`, `cfad_mob_coe` | 130–134 | `mob`, `mob_coe` | public |
| `cfad_mob_analyticAt`, `cfad_mob_deriv_ne` | 136–140 | `analyticAt_mob`, `deriv_mob_ne_zero` | public |
| `cfad_omega_rel` | 142–168 | `slash_invariant_div_sub_apply` | public |
| `cfad_slashinv` | 170–181 | `slash_invariant_div_sub` | public |
| `cfad_decay` | 183–281 | `isBigO_exp_slash_div_sub` | public |
| `cfad_fhat_analytic` | 283–288 | `analyticAt_ofComplex_cuspForm` | public |
| `solution` | 290–344 | `exists_residue_cuspForm_div_sub` | public, pin name |

Statements are transcribed verbatim (the checker diffs them); `mob` is the pin's
`fun w => ((Matrix.SpecialLinearGroup.mapGL ℝ γ • ofComplex w : ℍ) : ℂ)`, the action spelling, not
the `num`/`denom` spelling — the sibling node owns that spelling and its arithmetic lemmas, and will
import this `mob` when it lands. `residue_unique` is stated in the **sibling file's** spelling (its
pin text at `S_…_of_slashInvariant.lean:165`), because it is the same lemma and that copy is the one
the next node imports.

## 4. Route

### 4.1 Everything is mathlib

`probe run by the manager before dispatch`: the headline statement and the `hres` statement both
elaborate in the port's mathlib with the imports above (a `sorry`-bodied `example`), and these three
facts are confirmed in `v4.34.0`:

* `UpperHalfPlane.deriv_smul {g : GL (Fin 2) ℝ} (hg : 0 < g.val.det) (τ : ℍ) :
  deriv (fun z => ↑(g • ofComplex z)) τ = g.val.det / denom g τ ^ 2` — **ℂ-valued**, so the pin's
  `hderiv` transcribes after `cfad_det_one` casts the `ℝ` determinant;
* `CuspForm.coe_translate` now takes `(g : SL(2, ℤ))`, not a `GL (Fin 2) ℝ` cast (the pin writes the
  cast);
* `UpperHalfPlane.IsZeroAtImInfty.exp_decay_atImInfty` gives `f =O[atImInfty] exp (-2 * π * τ.im / h)`
  at period `h`; the pin's `cfad_decay` sets `δ := 2 * π / m`;
* `open scoped Manifold` is required for the `𝓘(ℂ)` notation wherever `MDifferentiable` appears.

### 4.2 The drift to expect

`SlashInvariantForm.slash_action_eqn''`/`slash_action_eqn_SL''` replace the pin's
`slash_action_eqn (F := CuspForm (Subgroup.map (mapGL ℝ) Γ) 2) f (mapGL γ) (mem_map_of_mem hγ)`
in `cfad_omega_rel`/`cfad_slashinv` — use `slash_action_eqn_SL'' f hγ z` directly at `Γ : Subgroup
SL(2,ℤ)`. `QuotientGroup`, `dslope`, `meromorphicOrderAt_eq_int_iff`, `Finite.exists_ne_map_eq_of_infinite`,
`Function.Periodic`, `Subgroup.finite_quotient_of_finiteIndex`, `Finset.analyticAt_fun_sum`,
`MulAction.Quotient.coe_smul_out`, `zpow_add₀`, `denom_ne_zero` are all present under the pin's
names; check each with `#check` before transcribing a proof block rather than after.

### 4.3 Reuse audit

`port_advise.py --target S_UpperHalfPlane_exists_residue_cuspForm_div_sub` reports exactly one
substitution: `cfad_dslope_analytic` ≡ `AlgebraicCurve.CellDissection.LocalCalculus.analyticAt_dslope`
(5 lines, binder spelling). **Do not import it** — a cross-area import for a three-line `dslope` fact
is the wrong homing; keep the local `private` helper. No other declaration of the node has a copy in
the port, and no declaration of it is duplicated in another pin file of the target set.

### 4.4 The dedup for the next node

The pin writes the same three blocks twice (`…cuspForm_div_sub` and
`…sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant`): residue uniqueness, the transport of a
principal part along an analytic map, and the Möbius `num`/`denom` arithmetic. Only the first two are
in this node, and they are written here **once, in the general form** (the pin's own `residue_transport`
is already general in `M`; the sibling's `loc_slash` is its instantiation at `mob`). The Möbius
arithmetic belongs to the sibling. When the sibling lands it imports `residue_unique`,
`residue_transport`, `analyticAt_dslope`, `analyticAt_mob`, `mob`, `mob_coe` from here and proves
`loc_slash` in one term; if the two preludes turn out to need a third home, that is the manager's edit,
not yours.

### 4.5 Stop-early risks

* **A pin lemma that no longer exists under its name.** Report at first belief (`#check` is enough),
  do not re-derive around it: `-- pin: ...` was retired, the wire is the header.
* **`cfad_decay`** (183–281, 99 lines) is the largest proof in the node and the only one with real
  bookkeeping (`Finite.exists_ne_map_eq_of_infinite` on the coset space, the periodicity of
  `f ∣[2] σ` under `T ^ m`, then `exp_decay_atImInfty`). It is a transcription: if it will not go
  through, say which lemma's statement differs, do not restructure the mathematics.
* **A statement that will not elaborate** is a defect to report immediately with the failing binder —
  the manager settled the headline's statement with the port's mathlib before dispatch, so a failure
  there is drift, not shape.
* **An edit needed to an existing module** is the manager's, always: report it, do not touch it.

## 5. Build discipline

Edit loop `timeout 110 lake env lean -DautoImplicit=false -DmaxHeartbeats=200000 <file>` —
the cap is **low on purpose**: a declaration that exceeds it has an
instance-inference defect, and the low cap is what finds it. Never raise
`maxHeartbeats`, never add a module `set_option maxHeartbeats`, and never measure a
blow-up: the cap aborts it, the two `sorry`-stubs attribute it, and the fix is in the
inference. **No command outlives two minutes, under any condition** — every `lake`
and Lean invocation carries `timeout 110`, including the per-file `lake build`, which
is serialized with `flock .lake/flt_build.lock`. **One module per command**: several modules are several
invocations, one after another — never a loop of builds in one shell command, never
several folded into one background job, and never a larger bound for one module than
another. The cap is absolute because agents work in parallel: every second a command
holds `flock` is a second the others cannot build. **Never a whole-tree
`lake build`**: it does not fit the cap, so it is the user's action, not the agent's.

Log every build's output under `lean/tmp/hs1/` and read the log, not the live stream. Scratch files
go in `lean/Scratch*.lean` (git-ignored) or `lean/tmp/hs1/`, and are deleted at the end.

## 6. Verification

1. `timeout 110 lake env lean -DautoImplicit=false -DmaxHeartbeats=200000` on the module: silent, no
   warnings, no `sorry`.
2. `timeout 110 flock .lake/flt_build.lock lake build FLTForHuman.ModularForms.Analytic.CuspFormResidue`:
   green.
3. `python3 spec/check_port.py FLTForHuman/ModularForms/Analytic/CuspFormResidue.lean`:
   **0 mismatch / 0 missing**, the headline counted as `own:` via the §2.3 row. Report the counts
   verbatim.
4. `#print axioms` on the headline and on each public engine declaration:
   `[propext, Classical.choice, Quot.sound]`, no `sorryAx`.
5. `grep -c` for anything not written: the pin's `p2m_*` lines (0) and any declaration of the pin
   file with no port counterpart (0).
6. No `set_option` in the module beyond `autoImplicit false`; no `-- pin:` / `-- own:` comments; no
   inline comments (docstrings carry the mathematics); no cross-references to notes or to this order
   in the source.

## 7. Report

Write the report beside the log, `lean/tmp/hs1/REPORT.md`: the module, the declaration table with
lines written, the three build/checker/axiom outputs verbatim, the drift actually hit (one row per
API change, with what the pin wrote and what the port needed), and — separately — any place where the
pin's proof was not transcribed verbatim and why. A blocker is a four-line message at first belief,
not a section of the report.

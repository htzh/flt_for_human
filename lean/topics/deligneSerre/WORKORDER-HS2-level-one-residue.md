# WORKORDER HS2 — the level-one `ℍ` residue theorem, and the two boundary rows under it

**Status: landed, 2026-12-07.** This order carries the three nodes of the cone
`frontier.py --target UpperHalfPlane.exists_residue_cuspForm_div_sub --include-leaves` that lie
*under* the node already started, in dependency order:

| node | pin lines | this order |
|---|---|---|
| `UpperHalfPlane.intervalIntegral_eq_zero_of_periodic_of_tendsto_atImInfty` | 226 | §3, module A |
| `UpperHalfPlane.integral_mul_eq_zero_of_periodic_of_tendsto_atImInfty` | 113 | §3, module A (consumes the first) |
| `UpperHalfPlane.levelOne_sum_residue_div_card_stabilizer_eq_zero` | 1,383 | §3, module B |

**The wave's goal is the unconditional theorem.** The cone is five nodes / 2,501 pin lines
(`exists_residue_cuspForm_div_sub` 344, `sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant`
435, the level-one row 1,383, and the two boundary rows 226 + 113). The top node's *engine* is landed
(`FLTForHuman/ModularForms/Analytic/CuspFormResidue.lean`, 11 of its 15 declarations, all diffed);
its headline is deliberately **not** stated there, because its last conjunct needs the two rows below
and a pin statement is never stated conditionally. This order lands the three rows under it; HS3
then ports the sibling (435) and states the top node's headline at the pin's text, with no added
hypothesis. **No module of this order may add a hypothesis to a pin statement.**

**Landed as two modules, both unconditional and both marker-free.**
`FLTForHuman/ModularForms/Analytic/PeriodicVanishing.lean` (441 lines, the two boundary nodes):
`9 ok / 0 mismatch / 0 missing / 0 own`. `FLTForHuman/ModularForms/Analytic/LevelOneResidue.lean`
(1,656 lines, the level-one node): `112 ok / 0 mismatch / 0 missing / 0 own`. Both silent under the
low cap, both green on a per-module build, `#print axioms` clean on all 121 public declarations.
No in-source marker and no central row was needed: every public declaration of both modules hashes to
a pin declaration.

**Reconciliation done at review, and the dedup it forced.** The worker's `mob` was the action
spelling (junk off `ℍ`), so it had to state `mob_sub_mob` and `mob_one` privately at half-plane
hypotheses and carry an `own:`-registered bridge to the quotient. That is a weakened pin statement and
a second spelling of one function; both are gone. `UpperHalfPlane.mob` is now defined once, in
`CuspFormResidue`, as the total quotient `num γ z / denom γ z`; `mob_coe`, `analyticAt_mob`,
`deriv_mob_ne_zero` are derived from it on `ℍ` (the two agree on an open set), and module B states
`mob_sub_mob` (pin:43) and `mob_one` (pin:818) at the pin's own statements — both diff `ok` — with the
bridge and its `own:` row deleted. The one duplicated adapter inside module A
(`vadd_ofComplex` vs `ofComplex_add_one`) is now a one-line derivation. `PointStabilizer`'s stabilizer
instance was `scoped` and could not be activated from another module; it is plain now (it is a
different statement from B's top-group `finite_stabilizer`, which stays B's own pin row).

## 1. Scope

**In scope.** The three pin files, each taken whole: every declaration they make is made in the port,
at the pin's statement. Two new modules (§3).

**Not this order.** The sibling node
`UpperHalfPlane.sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant` (435) and the top node's
headline — HS3. The cusp-form prelude of the top node — landed. The pin's `P2M/Util` prelude: read it
for the statements of the two analytic inputs it re-exports, do not port it.

**No new mathematics.** This is a transcription of proved text against mathlib. If a step looks like
it needs an argument the pin does not have, it is a misreading — report it, do not write it.

## 2. Source

### 2.1 Files

| role | pinned path (`aa2d8b3`) |
|---|---|
| module A, node 1 | [`P2M/Sol/S_UpperHalfPlane_intervalIntegral_eq_zero_of_periodic_of_tendsto_atImInfty.lean`](https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/P2M/Sol/S_UpperHalfPlane_intervalIntegral_eq_zero_of_periodic_of_tendsto_atImInfty.lean) (226) |
| its wrapper | [`Theorems/Thm_UpperHalfPlane_intervalIntegral_eq_zero_of_periodic_of_tendsto_atImInfty.lean`](https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/Theorems/Thm_UpperHalfPlane_intervalIntegral_eq_zero_of_periodic_of_tendsto_atImInfty.lean) |
| module A, node 2 | [`P2M/Sol/S_UpperHalfPlane_integral_mul_eq_zero_of_periodic_of_tendsto_atImInfty.lean`](https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/P2M/Sol/S_UpperHalfPlane_integral_mul_eq_zero_of_periodic_of_tendsto_atImInfty.lean) (113) |
| its wrapper | [`Theorems/Thm_UpperHalfPlane_integral_mul_eq_zero_of_periodic_of_tendsto_atImInfty.lean`](https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/Theorems/Thm_UpperHalfPlane_integral_mul_eq_zero_of_periodic_of_tendsto_atImInfty.lean) |
| module B | [`P2M/Sol/S_UpperHalfPlane_levelOne_sum_residue_div_card_stabilizer_eq_zero.lean`](https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/P2M/Sol/S_UpperHalfPlane_levelOne_sum_residue_div_card_stabilizer_eq_zero.lean) (1,383) |
| its wrapper | [`Theorems/Thm_UpperHalfPlane_levelOne_sum_residue_div_card_stabilizer_eq_zero.lean`](https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/Theorems/Thm_UpperHalfPlane_levelOne_sum_residue_div_card_stabilizer_eq_zero.lean) |

Local clones: `~/proj/fermats-last-theorem` (read-only) and copies of the four `S_` files of the
chain in `lean/tmp/aj2-w1/pin/`. Do not edit the pin.

### 2.2 The three statements, verbatim (from the wrappers, which is what the checker diffs)

```lean
theorem UpperHalfPlane.intervalIntegral_eq_zero_of_periodic_of_tendsto_atImInfty
    (ω : ℍ → ℂ) (Y : ℝ) (hY : 0 ≤ Y) (hper : ∀ τ : ℍ, ω ((1 : ℝ) +ᵥ τ) = ω τ)
    (hcusp : Tendsto ω atImInfty (𝓝 0))
    (hhol : ∀ τ : ℍ, Y < τ.im → ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (τ : ℂ), ω (ofComplex z) = g z)
    (y : ℝ) (hy : Y < y) :
    ∫ x in (0 : ℝ)..1, ω (ofComplex (x + y * Complex.I)) = 0

theorem UpperHalfPlane.integral_mul_eq_zero_of_periodic_of_tendsto_atImInfty
    (ω : ℍ → ℂ) (Y : ℝ) (hY : 0 ≤ Y) (hper : ∀ τ : ℍ, ω ((1 : ℝ) +ᵥ τ) = ω τ)
    (hcusp : Tendsto ω atImInfty (𝓝 0))
    (hhol : ∀ τ : ℍ, Y < τ.im → ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (τ : ℂ), ω (ofComplex z) = g z)
    (p ρ : ℝ → ℝ) (hp : Function.support p ⊆ Ioo (-1) 1)
    (hp1 : ∀ x ∈ Icc (0 : ℝ) 1, p (x - 1) + p x = 1) (hρ : Function.support ρ ⊆ Ioi Y)
    (hint : Integrable fun z : ℂ => ω (ofComplex z) * (p z.re * ρ z.im : ℝ)) :
    ∫ z : ℂ, ω (ofComplex z) * (p z.re * ρ z.im : ℝ) = 0

theorem UpperHalfPlane.levelOne_sum_residue_div_card_stabilizer_eq_zero
    (ω : ℍ → ℂ) (c : ℍ → ℂ) (S : Finset ℍ) (hΓ : ∀ γ : SL(2, ℤ), ω ∣[(2 : ℤ)] γ = ω)
    (hcusp : ∃ δ : ℝ, 0 < δ ∧ ω =O[atImInfty] fun τ : ℍ => Real.exp (-δ * τ.im))
    (hloc : ∀ τ : ℍ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (τ : ℂ), ω (ofComplex z) = c τ / (z - τ) + g z)
    (hS : ∀ τ : ℍ, c τ ≠ 0 → ∃ σ ∈ S, ∃ γ : SL(2, ℤ), γ • σ = τ)
    (hinj : ∀ σ ∈ S, ∀ σ' ∈ S, ∀ γ : SL(2, ℤ), γ • σ = σ' → σ = σ') :
    ∑ σ ∈ S, c σ / Nat.card (MulAction.stabilizer SL(2, ℤ) σ) = 0
```

### 2.3 The wires

Module A: one `spec-pin:` line per wrapper and per `S_` file it transcribes (four lines total).
Module B: the wrapper and the `S_` file (two lines). Both modules also carry, in their headers, the
pinned `raw.githubusercontent.com/.../aa2d8b3/...` provenance URLs of their files, as
`CuspFormResidue.lean` does.

## 3. Deliverable

### 3.1 Module A — `FLTForHuman/ModularForms/Analytic/PeriodicVanishing.lean`

Both boundary nodes in one module (they are one subject — the vanishing of a periodic holomorphic
function's integral over a period — and the second consumes the first). Engine namespaces the pin's:
`UpperHalfPlane.ConstantTermVanishing` (node 1) and `UpperHalfPlane.StripUnfolding` (node 2);
headlines at the pin names in `UpperHalfPlane`.

* `reg` (the removable-singularity value `limUnder (𝓝[≠] z) f`, i.e. the `reg` of the pin's node 1)
  and `reg_spec`; `ofComplex_add_one`; `finite_inter_of_locally_subsingleton`; `main` — that is
  node 1's whole declaration list, and `main` is the row's own proof of the headline.
* `vadd_ofComplex`, `section_eq_zero` — node 2; its `solution` is the headline.
* Public: `reg`, `reg_spec`, `ofComplex_add_one`, the headline rows, and the pin's `main`/`section_eq_zero`
  (they are the mathematics, and the refactor may keep them as the body of the headline).
  `private` for pure glue; `dbarR`-style helper trivia stays private.

### 3.2 Module B — `FLTForHuman/ModularForms/Analytic/LevelOneResidue.lean`

One module; the headline at the pin name `UpperHalfPlane.levelOne_sum_residue_div_card_stabilizer_eq_zero`.
Two namespaces:

* **`UpperHalfPlane.ResidueTrace`** — the ℍ-residue engine this node shares with HS3: the
  `num`/`denom` Möbius arithmetic the action spelling does not give (`num_mul_denom_sub`, `denom_eq`,
  `num_eq`, `analyticAt_denom`, `analyticAt_num`, `eventually_im_pos`, `tendsto_mob`), the bridge
  `mob_eq_num_div_denom_of_im_pos` from the landed `mob`, `loc_slash`, `residue_smul`, `finite_stabilizer`.
  **Public** — HS3 imports every one of them.
* **`UpperHalfPlane.LevelOneResidue`** — the analytic core: the fundamental-domain geometry
  (`im_smul_le_inv`, `im_smul_of_c_eq_zero`, `im_smul_le_max`, `exists_smul_nice`); the explicit
  partition of unity (`pOne`, `pTwo`, `bump`, `box`, `recip`, `gcut`, `cover`, `pu`); the fibre and
  stabiliser multiplicities (`eventually_residue_zero`, `finite_poles`, `finsum_mob_eq_card_mul_sum`,
  `finsum_residue_mul_eq`); the `dbarR` calculus; the defect cancellation; and the three big rows
  `integral_unfold_eq_zero` (pin 973–1096, the Green/Pompej unfolding), the strip computation
  (pin 1097–1208) and `main` (pin 1209–1373).
  **Public**: the partition of unity and the fundamental-domain geometry (real mathematics, and a
  reader will want them); **private**: the unfolding, the strip computation and the defect
  cancellation — they are proof steps of `main` (refactor.md), and nothing outside the module uses
  them. `main` stays public at the pin's name; the wrapper theorem is stated at the wrapper's name.

**Do not re-prove the engine that is already landed.** The heart's pin prelude repeats, verbatim,
three rows that `FLTForHuman/ModularForms/Analytic/CuspFormResidue.lean` already has:
`residue_unique` (pin 106, identical statement), `mob` (pin 38, the `num`/`denom` spelling of the
landed action spelling), and `loc_slash` (pin 75, which is the landed `residue_transport` applied to
`M := mob σ` plus the derivative identification `deriv (mob σ) ↑τ = denom σ τ ^ (-2)`, the same fact
`CuspFormResidue.slash_invariant_div_sub_apply` uses). So module B **imports**
`FLTForHuman.ModularForms.Analytic.CuspFormResidue` and:

1. uses `residue_unique` as it is (its statement is the heart's, up to binder names — the landed copy
   is in exactly the pin's sibling spelling, and the heart's is the same lemma);
2. proves `mob_eq_num_div_denom_of_im_pos (hz : 0 < z.im) : mob γ z = num γ z / denom γ z` once —
   the bridge needs the upper half plane, because `ofComplex` is junk off it — and states its
   arithmetic at that one `mob`;
3. derives `loc_slash` from `residue_transport` at `M := mob σ`, with `analyticAt_mob` and
   `deriv_mob_ne_zero` from the landed module and the `deriv` computation above;
4. keeps the rest of its prelude (`finite_stabilizer`, the geometry, the partition of unity) as its
   own.

If a landed statement turns out to be too weak or too strong for the heart's use, that is a blocker
to report — the landed module is not reopened by this order.

## 4. Route

### 4.1 Everything is mathlib (and the statements elaborate)

`probe run by the manager before dispatch`: all three headline statements elaborate against the port's
mathlib under
`import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold`,
`Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty`,
`Mathlib.Analysis.Meromorphic.Order`, `Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic`
(note the `.Basic` — the old `…IntervalIntegral` module path no longer resolves),
`Mathlib.NumberTheory.ModularForms.Basic`, `Mathlib.NumberTheory.Modular`, with the pin's context
`open UpperHalfPlane Filter Complex MeasureTheory Set` (add `MulAction` where `stabilizer` is named
bare), `open scoped Topology MatrixGroups ModularForm Manifold Real`.

`st` in the heart is `Real.smoothTransition` (a `local notation` in the pin, not a pin definition), and the whole API the heart uses is in `v4.34.0` under
the pin's names — `smoothTransition.contDiff`, `.zero_of_nonpos`, `.one_of_one_le`, `.monotone`,
`.nonneg`, `.le_one`, `.pos_of_pos`, `.zero`, `.one`, `expNegInvGlue.pos_of_pos`. `dbarR` is defined
in the heart itself (pin 740). The pin's `import Mathlib` is replaced by specific imports.

The three analytic inputs, two of them landed:
`Complex.integral_mul_dbar_eq_neg_pi_mul_finsum_residue` is
`FLTForHuman.Analysis.Complex.Pompeiu.integral_mul_dbar_eq_neg_pi_mul_finsum_residue`
(`Pompeiu.lean:840`), `Complex.locallyIntegrableOn_of_simplePoles` is
`FLTForHuman.Analysis.Complex.Pompeiu.locallyIntegrableOn_of_simplePoles` (`Pompeiu.lean:89`), and the
third is module A's own headline.

### 4.2 The drift to expect

`ModularForm.SL_slash`/`SL_slash_apply` are in the `ModularForm` namespace (spell them at the use
site; the modules `open UpperHalfPlane Filter`, not `ModularForm`); `SlashInvariantForm.slash_action_eqn_SL''`
replaces the pin's map-image `slash_action_eqn`; `CuspForm.coe_translate` takes `SL(2, ℤ)`;
`IsZeroAtImInfty.boundedAtFilter` is now `isBoundedAtImInfty`; the `SL → GL` coercion is
`toGL ∘ map (Int.castRingHom ℝ)` and not `mapGL ℝ`, which is what breaks the pin's
`denom (T ^ m) = 1` chain (fix as `CuspFormResidue.lean` does: `coe_T_zpow`, `coe_GL_coe_matrix`,
`map_apply_coe`). In module A expect `MeasureTheory`/`intervalIntegral` drift: the pin uses
`Integrable`, `intervalIntegral.integral_eq_integral_of_support_subset`,
`integral_add_adjacent_intervals`, `integral_comp_sub_right`, `integral_const_mul`,
`Complex.measurableEquivRealProd`, `Complex.volume_preserving_equiv_real_prod`,
`MeasurePreserving.integrable_comp_emb`, `Tendsto.limUnder_eq`, `IsOpen.analyticAt`,
`isOpen_analyticAt` — `#check` each before transcribing its block.

### 4.3 Where the cost is (module B)

The pin's block sizes, from the measured note: partition of unity ≈330 lines over ~40 declarations;
`integral_unfold_eq_zero` 124; the strip computation 112; `main` 165. The bookkeeping to expect
trouble with is (i) `∑ᵢ pu (mob γ z) = 1` over a `Finset` of `SL(2, ℤ)`-translates of the box — the
`Finset` is the pin's own `cover` support, and `pu_eq_of_mem_strip` is what collapses it;
(ii) `HasCompactSupport`/`tsupport` of `bump` and its `ContDiff ℝ 1` (both from `smoothTransition`
and `pOne`/`pTwo`); (iii) the `∀ᶠ`-statements `eventually_residue_zero` and `finite_poles`, which
need the pin's `finite_moving`/`residue_unique`; (iv) the Green unfolding's `fderiv` algebra over
`dbarR`.

### 4.4 Stop-early risks

* a lemma of the pin's prelude that no longer exists under its name (report at first belief, with
  `#check` output);
* a statement that will not elaborate (report the failing binder — the manager settled the three
  headlines against the port's mathlib; a failure is drift, not shape);
* an edit needed to an existing module — always the manager's, never yours;
* anything that would need a hypothesis on a pin statement — that is a scope violation, report it.

## 5. Build discipline

Edit loop `timeout 110 lake env lean -DautoImplicit=false -DmaxHeartbeats=200000 <file>` —
the cap is **low on purpose**: a declaration that exceeds it has an
instance-inference defect, and the low cap is what finds it. Never raise
`maxHeartbeats`, never add a module `set_option maxHeartbeats`, and never measure a
blow-up: the cap aborts it, the two `sorry`-stubs attribute it, and the fix is in the
inference. **No command outlives two minutes, under any condition** — every `lake`
and Lean invocation carries `timeout 110`, including the per-file `lake build`, which
is serialized with `flock .lake/flt_build.lock`. **One module per command**: several
modules are several invocations, one after another — never a loop of builds in one
shell command, never several folded into one background job, and never a larger bound
for one module than another. **Never a whole-tree `lake build`.**

Log builds under `lean/tmp/hs2/` and read the log, not the live stream. Scratch files go in
`lean/Scratch*.lean` (git-ignored) or `lean/tmp/hs2/`, and are removed at the end.

## 6. Verification (per module, both)

1. Edit loop silent, exit 0, zero warnings, no `sorry`, no `set_option`.
2. `timeout 110 flock .lake/flt_build.lock lake build <module>` green.
3. `python3 spec/check_port.py <module>`: **0 mismatch / 0 missing**; report the counts verbatim, and
   the `ok` list. **No marker rows**: no in-source `-- pin:`/`-- own:` comment (forbidden outright),
   and the central `spec/decl_markers.tsv` only if a *public* declaration genuinely cannot be matched
   any other way — report any row you add with its reason. A pin-private helper whose statement
   mentions a port-renamed def is made `private` in the port, as in the pin; it is never marked, and
   it is never the way to pass a weakened statement.
4. `#print axioms` on every public declaration: `[propext, Classical.choice, Quot.sound]`, no
   `sorryAx`.
5. `grep -c` of the pin's `p2m_` lines (0) and of pin declarations with no port counterpart (0).
6. No `-- pin:`/`-- own:` comments, no inline comments, no cross-references to notes or orders in the
   sources; docstrings carry the mathematics.

## 7. Report

Write `lean/tmp/hs2/REPORT.md`: the two modules, the declaration tables with lines written, the
build/checker/axioms outputs verbatim, the drift actually hit (pin text → port text, per item), the
places where the proof is not the pin's text and why, and the measured per-block line counts of
module B against the pin's. A blocker is a four-line message at first belief, not a section of the
report.

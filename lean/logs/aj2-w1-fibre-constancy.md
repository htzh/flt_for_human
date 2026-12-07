# AJ2-W1 — constancy of the Abel fibre sum, and the three rows below it

Work order: [WORKORDER-AJ2-w1-fibre-constancy.md](../topics/deligneSerre/WORKORDER-AJ2-w1-fibre-constancy.md),
which is §3 of [WORKORDER-AJ2](../topics/deligneSerre/WORKORDER-AJ2-criterion-b-side.md). Pin
`aa2d8b3`, mathlib `v4.34.0`.

**Result.** The pin node `ModularCurve.eventually_abelFibreSumOf_sub_mem_periodLatticeOf` and the
four rows below it are ported. Three new modules and three edited; 2,065 new port lines plus 35
changed; 5 pin nodes, 2,238 pin lines. `frontier.py --include-leaves` on the target now reads
**0 needed nodes / 0 lines**, "target is ported", over a 21-node / 6,647-line cone. Statement
checker on the four modules: `152 ok, 0 mismatch, 0 missing, 2 own`. Axiom probes on the headline,
`sum_circleIntegral_deriv_eq_zero`, `sub_mem_of_good`, `main`, `exists_radius` and
`abelFibreSum_eq`: `[propext, Classical.choice, Quot.sound]` each. Build: 15 s for the node, zero
warnings.

## 1. What landed

| pin node | port home | pin → port lines |
|---|---|---|
| `periodAlongOf_smul_sub_periodAlongOf_eq_periodOf` | `ModularForms/EichlerShimura/ExistsEquivariantPrimitive.lean` (row added) | 98 → 19 |
| `finite_image_orbitRel_meromorphicOrderAt_sub_ne_zero_of_finiteIndex` | `ModularCurve/Period/FibreFiniteness.lean` (new) | 210 → 236 |
| `eventually_forall_exists_smul_mem_of_meromorphicOrderAt_pos` | `ModularCurve/Period/OrbitNeighbourhood.lean` (new) | 297 → 259 |
| `periodAlongOf_apply_eq_sub_of_hasDerivAt` (the leaf) | already `ModularCurve.periodAlongOf_eq_sub`; recorded in `Reserve/ModularCurve/Period/PinRecord.lean` | 86 → 0 |
| `eventually_abelFibreSumOf_sub_mem_periodLatticeOf` | `ModularCurve/Period/AbelFibreConstancy.lean` (new) | 1,547 → 1,570 |

## 2. What came in under the pin, and why

* **The residue theorem.** The pin's row discharges its analytic input — the vanishing `hvan` of the
  weighted circle sum — from `exists_residue_cuspForm_div_sub`. That row landed since the previous
  session, so `sum_circleIntegral_deriv_eq_zero` proves `hvan` here instead of assuming it. The
  earlier scratch (`tmp/aj2-w1/PinAsm8.lean`) carries the `hvan` hypothesis; no part of that shape
  survives in the port.
* **The stabiliser algebra.** `Bridge`'s `card_stabilizer_sup_eq_two` / `natCard_stabilizer_eq_k`
  rest on `UpperHalfPlane.natCard_stabilizer_dvd_two_mul_of_meromorphicOrderAt_eq`, already ported in
  `ModularForms/Analytic/PointStabilizer.lean`.
* **`mob`/`num`/`denom`.** The pin's `fibre finiteness` node writes the Möbius transport API again;
  `UpperHalfPlane.ResidueTrace` in `ModularForms/Analytic/LevelOneResidue.lean` already carries it,
  so `OrbitNeighbourhood` imports it instead of copying 70 lines.
* **The node's own adapters.** `fsub`, `ord`, `ord_smul`, `eventually_ord_eq_zero`,
  `finite_inter_of_isCompact`, `map_coe_nhdsNE`, `tendsto_coe_nhdsNE`, `det_pos` are public in
  `FibreFiniteness.lean`; the node `open`s it and reuses them rather than declaring them again.
* **The three nodes below it.** Called, not reproved.

## 3. Decisions taken at review

* **`orbifoldIndex` → `orbifoldIndexOf`.** `AbelFibreSum.lean` had shortened the pin's name, which
  made three statements of the node unfaithful to the pin (`orbifoldIndexOf_pos`, `sum_periodAlong_eq`,
  `abelFibreSum_eq₀`) and forced a `show … from rfl` in a proof. Renaming the definition back to the
  pin's name fixes all four at the source. `CANONICAL_NAMES` in `spec/lean_parser.py` is the
  exemption for *forced* renames; this was not one. The pin's `orbifoldIndexOf_def` row was restored
  with it, and the node now uses it where it had the `rfl` workaround.
* **`det_pos` homed in `FibreFinite`.** It was public at `ModularCurve.det_pos`, a generic name in a
  shared namespace; the pin has it in the fibre-finiteness namespace, and that is where it lives now.
* **The pin's `solution` tail dropped.** The node ended with `headline → solution → main`, three
  names for one statement. The headline now calls `FibreConstOf.main`; the pin's `S_` tail has no
  consumer, so it does not need a third name.
* **`AbelFibreSum.lean` wired and brought to the pin's spelling.** It was unchecked (no `spec-pin:`)
  and wrote every `Γ`-binder explicitly where the pin uses a section variable, so four of its rows
  could not be diffed. It is now wired to its three pin sources and reads
  `11 ok, 0 mismatch, 2 own`; the two `own:` entries are the port's own factoring `phiSeg` and its
  second spelling `abelFibreSumOf_inv'`, both recorded in `spec/decl_markers.tsv`. Its
  `abelFibreSumOf_def` now states the pin's `periodAlongOf` summand rather than the factored
  `phiSeg`, which also retired the last `rfl` in the node's `abelFibreSum_eq`.

## 4. The one wart left, with its cost

`Bridge.mem_zpowers_negOne_iff` and `exists_mem_smul_eq` need the pin's
`Matrix.SpecialLinearGroup.mem_sup_zpowers_neg_one_iff`. The port has it only inside the pin-labelled
`P2MKcLEVEL` namespace of `ModularForms/CohCarrier/TorsionOrbit.lean`, so the node imports a 775-line
CohCarrier module for two generic group facts about `Γ ⊔ ⟨-1⟩`, and the token shows in its source.
The homing fix is a promotion to `Matrix.SpecialLinearGroup` with the three call sites
(`TorsionOrbit`, `ZModDictionary`, the node) following it; that is a hub edit of a module wired to
four pin files, so it wants its own pass rather than a wave's review.

## 5. Traps paid for

1. **This checkout's mathlib is partially built.** `import Mathlib` costs 3.5 min and
   `import Mathlib.Tactic.Omega` fails outright (`Omega.olean` absent) even though the `omega` tactic
   is available through the already-imported modules. Never import a tactic module by name; probe.
2. `Mathlib.Analysis.Complex.UpperHalfPlane.Metric` is not in the period modules' import chain, so
   `UpperHalfPlane.image_coe_{closedBall,ball,sphere}` is unknown until it is imported.
3. `open scoped MatrixGroups` does not survive the `end` of a `namespace` block, and without it
   `SL(2, ℤ)` fails to *parse*, hundreds of lines later.
4. `rw` closes its residual goals at reducible transparency only: a goal that needs an opaque `def`
   (`orbifoldIndexOf`, `phiSeg`, `Sf`, `eC`) unfolded needs its own `rfl` or `simp only [def]`. Five
   of the node's nine proof failures were this.
5. `linter.style.haveILetI` wants a local `Finite` instance as `have`, not `haveI`; the pin's
   file-wide `linter.unusedSectionVars false` is needed for `periodAlong_eq_sub`.
6. Mathlib names that moved: `AnalyticAt.analyticOrderAt_eq_natCast` (namespaced),
   `Order.one_le_iff_ne_zero`, `ENat.map_natCast`, `Set.mem_ofPred_eq`, `dite_eq_left`.
7. The scratch dossier is a library: `PinAsm*`/`PinRoute*` import each other by bare module name, so
   compiling one needs the `tmp/aj2-w1/ol` olean directory on `LEAN_PATH`. The node's port
   needed none of it — the pin's proofs went through after item 4 — but the command is what makes the
   dossier usable at all.

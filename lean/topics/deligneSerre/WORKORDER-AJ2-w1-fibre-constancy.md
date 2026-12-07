# WORKORDER AJ2-W2 — the port of `eventually_abelFibreSumOf_sub_mem_periodLatticeOf`

**Scope.** Port one pin node, whole, into one new module:

* pin node: `P2M/Sol/S_ModularCurve_eventually_abelFibreSumOf_sub_mem_periodLatticeOf.lean` (1,547
  lines) and its wrapper `Theorems/Thm_ModularCurve_eventually_abelFibreSumOf_sub_mem_periodLatticeOf.lean`,
* pin revision: `aa2d8b3`, local clone at `/home/haitao/proj/fermats-last-theorem`,
* new module: `lean/FLTForHuman/ModularCurve/Period/AbelFibreConstancy.lean`,
* headline: `ModularCurve.eventually_abelFibreSumOf_sub_mem_periodLatticeOf`.

The pin is the authority for *statements*; the proofs are rewritten in the port's vocabulary. The
result must be `sorry`-free, `axiom`-free beyond `[propext, Classical.choice, Quot.sound]`, and green
under `lake build` for that one module.

## 1. What the node says

For `Γ ≤ SL(2, ℤ)` of finite index, a `Γ`-invariant meromorphic `F : ℍ → ℂ` whose every level
`F - t` is not locally zero, a level `t₀` and the cusp hypothesis
`hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ t₀ ∧ Tendsto (fun τ => F (σ • τ)) atImInfty (𝓝 L)`:

```lean
∀ᶠ t in 𝓝 t₀, abelFibreSumOf Γ F t - abelFibreSumOf Γ F t₀ ∈ periodLatticeOf Γ
```

The proof is the pin's: the fibre sum is a finite sum of segment functionals weighted by
`valueMultiplicity / orbifoldIndex`, its difference between two nearby levels is a contour integral
of a logarithmic derivative around the fibre, that contour integral is `2πi` times a residue sum over
the fibre, and the residue sum vanishes by the ℍ-level residue theorem. Everything is local in `t`:
the finite set of orbits carrying a zero at `t₀` is separated by a radius `ρ`, and a neighbourhood of
`t₀` is cut down so that every level in it has its zeros in the same discs, simply.

## 2. What already exists in the port — reuse, do not redeclare

All of the following are compiled, `spec-pin`-wired, no `sorry`. Import them; each row keeps its
name, so an `open` of the namespace is enough to make the pin's spellings resolve unchanged.

| declaration(s) | module |
|---|---|
| `ModularCurve.FibreSum.abelFibreSumOf`, `abelFibreSumOf_def`, `phiSeg`, `valueMultiplicity`, `valueMultiplicity_def`, `valueMultiplicity_of_eq_top`, `valueMultiplicity_of_eq_coe`, `orbifoldIndex`, `abelFibreSumOf_inv` | `FLTForHuman.ModularCurve.Period.AbelFibreSum` |
| `ModularCurve.FibreFinite.map_coe_nhdsNE`, `tendsto_coe_nhdsNE`, `fsub`, `ord`, `ord_smul`, `exists_height`, `eventually_ord_eq_zero`, `finite_inter_of_isCompact`, `finite_image` | `FLTForHuman.ModularCurve.Period.FibreFiniteness` |
| `ModularCurve.finite_image_orbitRel_meromorphicOrderAt_sub_ne_zero_of_finiteIndex` | same |
| `UpperHalfPlane.OrbitNeighbourhood.tendsto_transport`, `Lim`, `lim_iff_order_pos`, `bounded_below_of_not_lim`, `eventually_not_lim`, `cusp_step`, `box`, `isCompact_box`, `mem_box_of_mem_fd`, `cosetRep`, `reduce`, `main` | `FLTForHuman.ModularCurve.Period.OrbitNeighbourhood` |
| `UpperHalfPlane.eventually_forall_exists_smul_mem_of_meromorphicOrderAt_pos` | same |
| `ModularCurve.periodAlongOf`, `periodAlongOf_apply`, `periodOf`, `periodLatticeOf`, `periodOf_mem_periodLatticeOf`, `periodAlongOf_eq_sub`, `periodOf_apply_eq_sub_of_hasEquivariantPrimitiveOf`, `HasEquivariantPrimitiveOf` | `FLTForHuman.ModularForms.EichlerShimura.PeriodOf` |
| `ModularCurve.periodAlongOf_smul_sub_periodAlongOf_eq_periodOf`, `exists_hasEquivariantPrimitiveOf` | `FLTForHuman.ModularForms.EichlerShimura.ExistsEquivariantPrimitive` |
| `UpperHalfPlane.exists_residue_cuspForm_div_sub`, `sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant` | `FLTForHuman.ModularForms.Analytic.SlashInvariantResidueSum` |
| `Complex.circleIntegral_eq_sum_residue_of_simplePole`, `Complex.hasDerivAt_circleIntegral_mul_deriv_div_sub` | `FLTForHuman.Analysis.Complex.CircleIntegralResidue` |
| `UpperHalfPlane.natCard_stabilizer_dvd_two_mul_of_meromorphicOrderAt_eq` | `FLTForHuman.ModularForms.Analytic.PointStabilizer` |
| `meromorphicOrderAt_comp_smul`, `tendsto_cobounded_iff_meromorphicOrderAt_neg`, `tendsto_zero_of_meromorphicOrderAt_pos`, `meromorphicOrderAt_ne_top_iff_eventually_ne_zero`, `tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero`, `tendsto_norm_atTop_iff_cobounded`, `toMeromorphicNFOn` | mathlib |

Two consequences for the port, and they are the main saving:

* the pin's `Orders` section (`fsub`, `ord`, `ord_smul`), its `map_coe_nhdsNE`/`tendsto_coe_nhdsNE`
  and its `det_pos` are **the same declarations** as `ModularCurve.FibreFinite.*` — reuse them,
  do not redeclare;
* the pin's `finite_image_orbitRel_meromorphicOrderAt_sub_ne_zero_of_finiteIndex`,
  `eventually_forall_exists_smul_mem_of_meromorphicOrderAt_pos` and
  `periodAlongOf_smul_sub_periodAlongOf_eq_periodOf` are imported nodes, already ported — call them,
  do not reprove them.

## 3. The one hypothesis the old scratch carried is now proved

The previous session's scratch (`lean/tmp/aj2-w1/PinAsm8.lean`) states the constancy engine with a
hypothesis `hvan` — "the weighted sum of `∮ f/(Φ - t)` over the discs vanishes". In the pin, `hvan`
is discharged inside `sum_circleIntegral_deriv_eq_zero` from
`UpperHalfPlane.exists_residue_cuspForm_div_sub`, which **is now ported**
(`ModularForms/Analytic/SlashInvariantResidueSum.lean`, axioms clean). So the port must prove
`sum_circleIntegral_deriv_eq_zero` and must **not** carry `hvan` as a hypothesis anywhere.

## 4. Rows to port, in the pin's order

Sections of the pin file, by the declaration names that must appear (all public unless marked
private). Namespace: `ModularCurve.FibreConstOf` for the helpers (the pin's `Ws49` layer is dropped —
no random tokens), `ModularCurve` for the headline. The pin's `Bridge` helpers live in
`ModularCurve.FibreConstOf.Bridge` and are used across sections: keep that sub-namespace.

| pin lines | content |
|---|---|
| 25–190 | `Bridge`: `negOne_mem_sup`, `mem_sup_of_mem`, `negOne_smul`, `neg_smul_eq`, `exists_mem_smul_eq`, `forall_mem_sup`, `exists_mem_smul_eq_of_sup`, `mem_zpowers_negOne_iff`, `finite_setOf_smul_eq`, `two_le_card_stabilizer_sup`, `orbifoldIndexOf_pos`, `card_stabilizer_sup_eq_two`, `eq_one_or_eq_negOne_of_smul_eq`, `natCard_stabilizer_eq_k`, `k_pos` |
| 203–230 | `smul_eq_coe_smul`, `dist_smul_smul`, `toSLsub`, `toSLsub_smul` (private adapters) |
| 234–345 | `Φ`, `U`, `merAt_fsub`, `isOpen_U`, `coe_mem_U`, `merOn`, `Φ_eventuallyEq`, `Φ_NF`, `Φ_merAt`, `ord_Φ`, `Φ_analyticAt`, `ord_eq_map`, `pos_map_iff`, `ord_pos_iff`, `ord_eq_one`, `ord_eq_coe_of_pos_of_ne_top` |
| 350–450 | `Local`: `eventually_closedBall_subset`, `analyticAt_mem_nhds`, `eventually_ne_and_deriv_ne`, `punctured_mem_nhds`, `stab_mem_nhds`, `eventually_separated` |
| 448–462 | `Stabilizers`: `neg_one_smul`, `neg_smul'`, `neg_one_mem_sup`, `inv_sup`, `two_le_card_stabilizer` |
| 465–510 | `card_stabilizer_eq_two`, `card_stabilizer_eq_k`, `period_eq_zero_of_smul_eq`, `periodAlong_smul_of_smul_eq`, `periodAlong_smul_sub_mem` |
| 505–545 | `periodAlong_out_sub_mem`, `periodAlong_eq_sub` |
| 547–690 | `Regroup`: `logDeriv_expansion`, `subgroup_smul_def`, `card_stabilizer_subgroup_eq_two`, `sum_eq_card_mul_sum_image` |
| 694–765 | `Discs`: `eC`, `eR`, `eR_pos`, `forall_closedBall`, `forall_sphere`, `coe_mem_ball`, `cuspForm_analyticAt`, `coe_ofComplex`, `primitive_hasDerivAt`, `primitive_analyticAt`, `primitive_deriv` |
| 768–832 | `CircleEval`: `circleIntegral_mul_logDeriv_eq`, `sum_circleIntegral_eq_of_deriv_eq_zero` |
| 835–852 | `eventually_sphere_ne` |
| 855–1090 | `Main` vocabulary: `Zf`, `rep`, `Sf`, `rep_spec`, `rep_smul`, `rep_rep`, `mem_Sf`, `rep_eq_self_of_mem_Sf`, `analyticOrderAt_eq_of_map_eq`, `GoodRadius`, `GoodParam`, `analyticOrderAt_eq_of_ord_eq`, `finite_Zset`, `mem_Zf`, `mem_Zf_iff_ord_pos`, `smul_mem_Zf`, `rep_mem_Zf`, `Sf_subset_Zf`, `fibre_finite`, `ord_out`, `exists_radius`, `eventually_fibre_near`, `eventually_ne_cuspValue` |
| 1094–1490 | `Good`: `Φ_center`, `zero_near`, `Zf_ball`, `Zf_ne_center`, `Zf_ord`, `ord_eq_one_of_pos`, `ord_le_one`, `card_eq_two_of_pos`, `card_eq_k_of_pos`, `Sf_inj`, `exists_mem_Sf`, `sum_Zf_eq`, `circle_residue`, `sum_circleIntegral_deriv_eq_zero`, `circle_value`, `circle_value₀`, `ord_pos_of_valueMultiplicity_ne_zero`, `sum_periodAlong_eq`, `abelFibreSum_eq₀`, `abelFibreSum_eq`, `sub_mem_of_good` |
| 1491–1547 | `main`, `solution` (the headline) |

`GoodRadius` and `GoodParam` are the pin's two `structure`s; transcribe them as they are.

## 5. Material in the previous session's scratch

`lean/tmp/aj2-w1/` holds *proved* versions of many rows of this node, written against the tree's
modules. They are **not** importable as a library of statements — their hypotheses are destructured
relative to the pin's (`circle_value` takes `ρ`, `t`, `Zt` explicitly where the pin destructures
`GoodRadius`/`GoodParam`), and they were never landed. Use them as a source of proof bodies, not of
statements. In particular:

| scratch file | rows it proves |
|---|---|
| `Contour.lean` | `exists_localExpansion`, `circleIntegral_mul_logDeriv_eq`, `sum_circleIntegral_eq_of_deriv_eq_zero` — **note its `hvan` hypothesis; the port proves `hvan` instead** |
| `PinAsm1.lean` | `circle_value`, `circle_value₀`, `circle_value₀_valueMultiplicity` |
| `PinAsm2.lean` | `period_eq_zero_of_smul_eq`, `periodAlong_smul_of_smul_eq`, `primitive_smul_sub_eq_of_smul_eq` |
| `PinAsm4.lean`, `PinAsm5.lean`, `PinAsm6.lean` | the `Γ ⊔ zpowers (-1)` stabiliser algebra and `sum_Zf_eq` |
| `PinAsm7.lean` | `abelFibreSumOf_apply_eq_sum`, `circle_sum₀_eq` |
| `PinAsm8.lean` | `circle_value_weighted`, `circle_value_weighted_orb`, `abelFibreSumOf_eq_of_circle` |
| `PinAsm9.lean` | `phiSeg_sub_mem_of_orbEq`, `sub_mem_of_forall_apply_eq` |
| `PinRoute2.lean` | `fibreWeight`, `abelFibreSumOf_eq_sum`, `abelFibreSumOf_sub_eq_sum` |

To read one of them usefully, compile it: `cd lean && lake env lean tmp/aj2-w1/Contour.lean`.
They print their own `#print axioms`.

## 6. Build discipline

* Edit **only** `FLTForHuman/ModularCurve/Period/AbelFibreConstancy.lean` (create it) and files under
  `lean/tmp/`. If a needed port declaration is missing or has the wrong shape, **report a blocker and
  keep working on the rest** — do not edit another module, do not work around it locally.
* Build with `cd lean && lake build FLTForHuman.ModularCurve.Period.AbelFibreConstancy`
  (≈30 s when the module elaborates). **Never** run a whole-tree `lake build`.
* Every command must finish inside 2 minutes. Split long elaborations rather than raising any limit.
  Log long runs to `lean/tmp/aj2-w1/w2-build.log`.
* While writing, `lake env lean FLTForHuman/ModularCurve/Period/AbelFibreConstancy.lean` is the fast
  check (it does not write an olean); `lake build` writes the olean and is the gate.
* Watch the 2-minute cap on *elaboration*: if one declaration takes more than a minute, the cause is
  almost always instance inference on `ℍ`/`SL(2, ℤ)`; bind the instance with a `haveI` rather than
  raising the heartbeat cap (the lakefile already sets `maxHeartbeats` to 4,000,000).
* No `sorry`, `admit`, `axiom`, `native_decide`.
* The last line of the module's docstring block must carry the two `spec-pin:` lines:
  ```
  spec-pin: Theorems/Thm_ModularCurve_eventually_abelFibreSumOf_sub_mem_periodLatticeOf.lean
  spec-pin: P2M/Sol/S_ModularCurve_eventually_abelFibreSumOf_sub_mem_periodLatticeOf.lean   -- comparable copy
  ```
* Then verify the axioms:
  ```
  cd lean && cat > tmp/aj2-w1/w2probe.lean <<'EOF'
  import FLTForHuman.ModularCurve.Period.AbelFibreConstancy
  #print axioms ModularCurve.eventually_abelFibreSumOf_sub_mem_periodLatticeOf
  EOF
  lake env lean tmp/aj2-w1/w2probe.lean
  ```
  It must print `[propext, Classical.choice, Quot.sound]` and nothing else.

## 7. Style (the port's standard)

* Module docstring: what the node says, why the proof is local in `t`, and the two `spec-pin:` lines.
  No inline comments in the body; docstrings on the public declarations. No cross-references to other
  documents or modules (`refactor.md` forbids them: they cause gratuitous rebuilds).
* `set_option autoImplicit false` at the top, `noncomputable section`, then the namespaces.
* Keep the pin's declaration **names** (consumers arrive by them) and the pin's statement spellings;
  `Ws49` is the only name that must go.
* `calc` in a main line rather than a `rw` stack; `have` for a step used once, a lemma for a step used
  at a distance.
* `open scoped MatrixGroups` is required for the notation `SL(2, ℤ)`; an `open scoped` inside a
  `namespace … end` block **does not survive the `end`**, so repeat the `open`s after a namespace
  block (this costs a compile to discover otherwise).

## 8. Deliverables

1. `FLTForHuman/ModularCurve/Period/AbelFibreConstancy.lean`, `lake build`-green, no `sorry`.
2. The axiom probe output.
3. A short report: line count, the list of pin declarations that are **not** declared in the module
   because they were reused (expected: the `Orders` adapters, the three imported nodes), every
   statement you had to respell and why, every place the pin's proof did not go through in the port
   and what replaced it, and the traps you paid for.

# SET-AF119 — the cusp subcarrier's operators: convolution, compactness, `L²`, and the slab bound

**Status: landed (2026-11-29).** The next set of the AF column in the D–S cone, scoped per
[../deligneSerre/TOPIC-scoping-a-ds-set.md](../deligneSerre/TOPIC-scoping-a-ds-set.md) with
`--include-leaves`. SET-AF118's landing left a ready shelf of **12 rows / 15,329 silo**; **seven** of them
are the consumer rows it made ready, and this set cuts **all seven, 2,529 silo**, in three orders over one
wave. After it, the AF ready shelf holds only the 11,465-silo `_ample` row — priced and planned as its own
project in [TOPIC-ample-window.md](TOPIC-ample-window.md) — and the four definition-layer deferrals.

| # | order | rows | silo | lines to write | module |
|---|---|---:|---:|---|
| A | the convolution operator preserves the isotypic-and-arch-cut intersection | 1 | 1,231 | ≈1,130 | `AutomorphicForm/Adelic/Cusp/ConvOpIsotypicCut.lean` (new) |
| B | right convolution is `L²` on a centre-cut Siegel window | 1 | 786 | ≈760 | `AutomorphicForm/Adelic/Siegel/RightConvLpTwoBound.lean` (new) |
| C | the compact operator on the cusp subcarrier, and its API | 5 | 512 | ≈500 | `AutomorphicForm/Adelic/Cusp/CompactOperatorAPI.lean` (new) |
| **total** | | **7** | **2,529** | ≈2,390 | 3 new modules, no insertions |

**One wave, three disjoint new files, no promotions, no insertions.**

## 0. The read

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json > build/shelf19.json
```

| figure | value |
|---|---:|
| `needed [F terminal]` | **160 / 95,332** |
| frontier (union) | 2,281 / 1,037,287 |
| ready rows, all namespaces | **12 / 15,329** |
| leaves, all namespaces | **5 / 13,761** |
| withheld by the FR-0044 guard | 6 / 1,970 |
| cone / avoided | 2,103 / 982,173 · 140 / 74,620 |

**The delta is the previous cut** (170 / 98,962 → 160 / 95,332: ten nodes, 3,630 lines), and **seven of the
twelve ready rows are SET-AF118's promotions**. `--selfcheck` is the same twenty false markers of
SET-AF109 and changes no row.

**The ready shelf, quoted whole:**

| row (prefixes dropped) | silo | prem | what it is |
|---|---:|---:|---|
| `AutomorphicForm.exists_setLIntegral_sub_sum_translate_sq_lt_of_agreesAwayFromFinite_of_coversModCentre_ample` | 11,465 | 42 | deferred — **its own project**, [TOPIC-ample-window.md](TOPIC-ample-window.md) |
| `AutomorphicForm.convOp_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_isUnitFactorizableAboveOfType` | 1,231 | 5 | **A** |
| `WeierstrassCurve.bijOn_cyclicQuotientJ_isRoot_modularPolynomial_of_transcendental_j` | 1,133 | 20 | deferred (false ready, MD-005) |
| `AutomorphicForm.memLp_two_rightConv_restrict_of_isCuspAutomorphicFnAt_of_coversModCentre_of_pos` | 786 | 4 | **B** |
| `AutomorphicForm.CuspidalSpectrum.isCuspSubrep_cuspKFiniteSubmodule_inf_map_subtype_comap_toCuspSubcarrier_of_isClosedCuspSubrep` | 182 | 7 | **C** |
| `TateCurve.lineCoeff_eq_zero` | 142 | 3 | deferred (definition layer) |
| `AutomorphicForm.CuspidalSpectrum.exists_isCompactOperator_isSymmetric_lift_rightConv` | 114 | 4 | **C** |
| `AutomorphicForm.exists_forall_norm_rightConv_le_of_ideleNorm_det_mem_Icc` | 105 | 3 | **C** |
| `AutomorphicForm.finiteDimensional_of_forall_mem_rightConv_eq_smul` | 68 | 1 | **C** |
| `AutomorphicForm.CuspidalSpectrum.exists_isCuspLift_rightConv_isCompactOperator` | 43 | 4 | **C** |
| `ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` | 36 | 2 | deferred (false ready, shadow premise) |
| `ModularCurve.rep_tateModule_jOne_comm` | 24 | 1 | deferred (definition layer) |

**Silo is not content.** Pre-scaffold `port_advise` + `port_plan` price the seven rows at **2,529 raw →
1,644 net new** (685 lines already in the port, 200 boilerplate) — **0.65×**, a consumer set like
SET-AF117's 0.53×, not a transcription set like SET-AF118's 0.88×. One row has an engine: `convOp…` carries
**64 declarations, 30 of them new (615 lines)**; the other six are single proof bodies.

## 1. The stories

### A — the convolution operator preserves the isotypic-and-arch-cut intersection (1,231)

For a unit factorizable test function `f` above a type family `tys` and a cusp form at level whose window
is ample, `convOp f` maps `isotypicCuspSubmodule ⊓ archCutSubmodule tys` into itself. It is the operator
form of SET-AF118's order A (whose headline is the *existence* form of the same intersection) and it
consumes SET-AF118's `Siegel/RightConvWindowBound.lean` for the window estimate.

The pin's engine is its own 64-declaration block: the archimedean factorizability of the kernel
(`isUnitFactorizableAboveOfType`), the transport of `rightConv` across the isotypic eigenvalue, and the
boundedness of the result.

### B — right convolution is `L²` on a centre-cut Siegel window (786)

`MemLp (rightConv K φ f) 2 (adelicGLHaar … .restrict W)` for a cusp form at level whose window covers the
centre — the L² half of the compact-operator argument whose uniform-sup half SET-AF118's order C wrote.
The proof decomposes the window into a finite union of central slabs and bounds each; its three premises
are the window bound, the regularity row and the central slab covering, plus
`NumberField.TateGlobal.exists_continuous_monoidHom_ideleNorm_apply_eq…` for the centre-cut volume.

### C — the compact operator's API (512)

Five rows: the lifted right convolution is **compact and symmetric** (114) and its cusp-lift form (43); the
`K`-finite part of a closed cuspidal subrepresentation intersected along the subcarrier's subtype map (182);
a uniform `rightConv` bound on the determinant-norm slab `[α, β]` (105); and the `•`-eigenvalue form of
SET-AF118's `finiteDimensional_of_forall_mem_rightConv_eq_self` (68).

## 2. The scaffolds

| order | module | statements | scaffold `check_port` |
|---|---|---|---:|
| A | `Cusp/ConvOpIsotypicCut.lean` | 1 | **1 ok** |
| B | `Siegel/RightConvLpTwoBound.lean` | 1 | **1 ok** |
| C | `Cusp/CompactOperatorAPI.lean` | 5 | **5 ok** |

Generator `lean/tmp/af119/gen.py`; all three elaborate at the 200 k edit-loop cap and `check_port` reads
**7 ok / 0 mismatch / 0 missing**. Each module carries its own `spec-pin:` wire (wrapper **and** `S_`).

## 3. Homes

| row | premises' homes | why this home |
|---|---|---|
| A | `TestFnTop`, `RightConvRegularity`, `RightConvolution`, `RightConvStructurePreservation`, `RightConvNeZero`, and SET-AF118's `Siegel/RightConvWindowBound` | new, `Cusp/`: the subject is the isotypic-and-arch-cut intersection *of the cuspidal spectrum*, and `IsotypicCuspSpace.lean` (which holds the vocabulary) is imported, not edited — it is a hub with many dependents |
| B | `RightConvRegularity`, SET-AF118's `Siegel/RightConvWindowBound`, `Siegel/{SlabCovering,SlabCoveringTheorems}`, `NumberField/TateGlobalNormSection` | new, `Siegel/`: the statement is about `MemLp` over a **Siegel window**, so it belongs beside the window's own modules (`RightConvWindowBound`, `WindowCriterion`, `SlabCovering`), not in `Cusp/` |
| C | `Cusp/{SpectrumLift,SpectrumConvAction,SpectrumSubrep}`, SET-AF118's `Cusp/RightConvSubmoduleStability`, `Siegel/{FiniteCover,RightConvWindowBound,SlabCovering}` | new, `Cusp/`: five rows about one operator on one object (the cusp subcarrier); their natural homes are three hub modules, so one new module above all of them keeps the story in one place and is cascade-free |

All three are checked for the import direction (each imports only premise modules) and for the wire (§2).

## 4. Ground prep — the definition layer, and why there are no promotions

**The def layer is complete** (`lean/tmp/af119/recon.json`): all premises of the seven rows are public, and
the four `Definitions/Def_*` modules behind them are ported (§0's recon reads `ok`/`part`, the `part` rows
being the pins' structure fields; the decisive test is that all seven statements elaborate and check `ok`).
Nothing to write there.

**No promotions are needed**: no declaration the seven rows consume is held `private` in the port. The one
in-port block of interest is SET-AF118's own — the seven rows are its first consumers, which is what makes
this a consumer set.

## 5. What is not cut, and why

* **`exists_setLIntegral_sub_sum_translate_sq_lt_…_ample` (11,465)** — **its own project**, planned in
  [TOPIC-ample-window.md](TOPIC-ample-window.md): 578 pin declarations, **9,682 new lines**, 42 premises,
  six orders over three subject modules. It is not cut here because a partial cut of a single node leaves a
  scaffold with `sorry`s and no set delta; it needs its own wave plan.
* **The four definition-layer deferrals** (§0) — unchanged from SET-AF116–118.
* **The five leaves** (13,761 silo) — definition-layer gates.
* **The withheld block** (6 rows, 1,970) — the prunable subject's work.

## 6. Traps

1. **A carries the set's only engine** (64 declarations, 30 new). Its pin block is the archimedean
   factorizability of the kernel; the other 34 rows are in-port (import them, `port_advise`'s table for
   this row is in `lean/tmp/af119/`). Where a `def` row is matched by name, read both bodies first
   (**FR-0356**: a tier-1 `def` substitution can be a different function of the same type).
2. **B's `MemLp` is over a window restriction**, not the whole space: the measure is
   `(adelicGLHaar (Fin 2) (𝓞 K) K).restrict W` and the window is the finite central covering — do not
   replace it by the slab measure.
3. **C's five rows are independent**; the 68-line one is a one-liner if SET-AF118's `…_eq_self` is applied
   at `λ = 1` (read its statement first — the `•`-form is not the `eq_self` form).
4. **The declaration tables undercount** (FR-0354) and **`port_advise` prices a scaffold as ported**
   (FR-0355): the figures in §0 are the pre-scaffold run; do not re-price after the scaffolds exist.
5. **The pin's label namespaces carry tokens** (`CT6` in SET-AF118's B): every namespace in these modules
   must be a subject name.

## 7. Gates

Per order: `check_port --force` **0 mismatch / 0 missing**, every added public declaration `ok`; the
module's own `lake build` under `flock`/`timeout`, **silent**; `#print axioms` → `[propext,
Classical.choice, Quot.sound]`; `dedup.py` / `move_dead.py`; no `sorry`, no marker rows without the
manager, no `maxHeartbeats` override. No tree build.

## 8. Reproduce

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json > build/shelf19.json
python3 port_advise.py --nodes <the seven rows> --with-defs --json build/set19_advise.json   # BEFORE scaffolding
python3 port_plan.py --json build/set19_advise.json
cd ../../lean && python3 tmp/af119/recon.py $(cat tmp/af119/rows.txt) --json tmp/af119/recon.json
```

Order files: `lean/tmp/af119/WO-{PREAMBLE,A,B,C}.md`.

## 9. The landing, measured

**Status: landed (2026-11-29). Three orders, one wave, seven rows, three new modules.**

| order | module | lines | declarations | `check_port` |
|---|---|---:|---|---|
| A | `Cusp/ConvOpIsotypicCut.lean` (new) | **865** (scaffold 91) | 1 public + 44 `private` | **1 ok** |
| B | `Siegel/RightConvLpTwoBound.lean` (new) | **835** (scaffold 74) | 52 public (1 headline + 51 pin-public helpers) | **52 ok** |
| C | `Cusp/CompactOperatorAPI.lean` (new) | **405** (scaffold 97) | 12 public (5 headlines + 7 helpers) | **12 ok** |
| — | `spec/SetAF119Consumer.lean` (2 zones) | 105 | consumer, not wired | **silent**, axioms clean |

**65 ok / 0 mismatch / 0 missing / 0 own** across the three modules. Every module is silent at the 200 k
edit loop, its own `lake build` exit 0 under `flock`, no `sorry`, no `maxHeartbeats` override;
`#print axioms` on all **seven headlines** is exactly `[propext, Classical.choice, Quot.sound]`
(manager-verified). `dedup --within`: A and C **0 clusters**; B **1 cluster / 21 lines** — the pin's own
`solution`→`private window` delegation, kept with its reason. `move_dead` **0 declarations** in all three.

**Silo is not content:** 2,529 silo bought ≈1,840 lines (A 774, B 761, C 308) = **0.73×**, between the
engine ratio (0.53) and the transcription ratio (0.88) — this row is one small engine plus six one-body
proofs, which is exactly the mix the per-row pricing predicted (2,529 → 1,644).

**Three calls.**

* **B's 51 pin-public helpers are public, not `private`** (52 `ok` rather than 1). The order's first draft
  had them private (the "one headline, 1 ok" target); the pin states them `public`, the checker diffs them
  all `ok`, and the §5 surface gate of the scoping note says a pin-public statement belongs public. The
  switch was measured by the order before it reported and applied by the manager (one keyword per
  declaration; the module still builds silently and reads **52 ok / 0 mismatch**).
* **C's `ιc` is not ported** — the pin's `def` at `114:38` is used by none of the five rows' proofs and
  nothing here consumes it; transcribe-ready if a later row wants it.
* **A's 45 declarations are 44 `private` + 1 public**: 25 of the pin's 71 declarations were already public
  in the port (the whole pin `Q09`/`Q09RowIso` blocks via `ArchApproxIdentity` / `ArchEntryBall`), so they
  are imported, not restated — the module is 865 lines against the pin's 1,231.

**The consumer zone** (two zones, no `#check`s). (1) **A with the carrier API**: the convolution of an
isotypic arch-cut vector is isotypic, arch-cut **and** a cusp member. (2) **B with SET-AF118's window
bound**: `rightConv` is bounded in *both* norms on the same centre-cut Siegel window — the two halves of
the compactness input. Both axiom-clean.

**One instrument finding** (FR-0357, minor): the `𝓞 K` binder needs parentheses when it is an argument
(`Ideal (𝓞 K)`, not `Ideal 𝓞 K`), and `𝓞[K]` is not that notation at all — a trap that only fires when a
wrapper's binders are copied into a consumer zone. FR-0354 fired again too: A's row has **71** pin
declarations, not the drag table's 64.

## 10. After the landing — the shelf re-read

| figure | before | after |
|---|---:|---:|
| `needed [F terminal]` | 160 / 95,332 | **153 / 92,803** |
| frontier (union) | 2,281 / 1,037,287 | 2,288 / 1,039,816 |
| ready rows | 12 / 15,329 | **13 / 14,461** |
| withheld (FR-0044) | 6 / 1,970 | 6 / 1,970 |
| leaves | 5 / 13,761 | 5 / 13,761 |

**The set consumed exactly its cut**: seven nodes and **2,529 lines**.

**Eight rows became ready — 1,661 silo**, again all consumers of the three sets' engines:

| row | silo |
|---|---:|
| `AutomorphicForm.CuspidalSpectrum.exists_slice_sub_mem_eigenspace_orthogonal` | 364 |
| `AutomorphicForm.finiteDimensional_inf_levelInvariantSubmodule_inf_archCutSubmodule_of_isCuspConstituent` | 240 |
| `AutomorphicForm.exists_norm_rightConv_le_mul_max_ideleNorm_det_pow` | 227 |
| `AutomorphicForm.integrableOn_norm_rightConv_sq_mul_archHeight_pow_mul_ideleNorm_rpow_inter_centreCutSiegelSet` | 220 |
| `AutomorphicForm.CuspidalSpectrum.exists_le_iSup_rightConv_eq_smul_of_finiteDimensional` | 188 |
| `AutomorphicForm.CuspidalConstituent.rightConv_mem_isotypicCuspSubmodule_inf_archCutSubmodule` | 181 |
| `AutomorphicForm.CuspidalSpectrum.finiteDimensional_of_le_cuspKFiniteSubmodule_of_toCuspSubcarrier_mem_of_isIrreducibleCuspSubrep` | 172 |
| `AutomorphicForm.CuspidalSpectrum.exists_isArchBiFinite_flat_isCompactOperator_lift_rightConv_apply_ne_zero` | 69 |

**The consumer work of the column is now closed out.** The ready shelf holds the `_ample` project row
(11,465, planned in [TOPIC-ample-window.md](TOPIC-ample-window.md)), these eight consumers (1,661, one or
two orders), and the four long-standing definition-layer deferrals. The next set is therefore a choice, not
a read: either the eight consumers (a small set like this one), or the `_ample` project (six orders).


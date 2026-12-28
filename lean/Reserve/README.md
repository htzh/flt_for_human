# Reserve

Verified modules kept out of the critical-path port — superseded routes,
deferred API, and the halves of a ported development that nothing reaches. They
may import `FLTForHuman`; `FLTForHuman` must never import them. Built by default
(`lake build`), so they stay green; a module that declares no `spec-pin:` wire is
built but not statement-checked (`spec/check_port.py` walks `Reserve` and diffs
only wired modules).

## What is here

| module | what it is |
|---|---|
| `Reserve/ModularForms/PortOwnedSpecPins.lean` | **not a module**: a header-only file carrying the `spec-pin:` lines of pin sources whose statements the port owns rather than diffs — declared nothing, imported nothing, read only so those pins stay *ported* for `frontier.py`. The departures are registered in [`topics/TOPIC-interface-changes.md`](../topics/TOPIC-interface-changes.md) |
| `Reserve/Modular/RetirementPins.lean` | **not a module**: the header-only aggregator of the modular refactor's retired `spec-pin:` wires. It records the two pins of the deleted `ModularCurve/Gamma0DedekindPsi.lean` (whose bound was merged into `FLTForHuman/Modular/Algebra/Gamma0Index.lean`) and the pin of `WeierstrassCurve/Velu/CyclicSubgroupCount.lean` (whose count now uses the root `dedekindPsi` spelling); declaring nothing and importing nothing, it keeps `frontier.py` counting those pins as ported so they are not proposed for a second port |
| `Reserve/ModularForms/EichlerShimuraPeterssonPins.lean` | **not a module**: the header-only record of the retired `FLTForHuman/ModularForms/EichlerShimura/Petersson.lean`. That module defined the fundamental-domain Petersson integrals `CuspForm.petersson`/`peterssonOf`, was imported by no `FLTForHuman` module, and its only consumer (`spec/ModularCurveLeavesDefConsumer.lean`) was deleted with it; the weight-two rebuild uses `cellPair`. Declares nothing and imports nothing; carries the retired `spec-pin:` lines so `frontier.py` does not propose those pins again |
| `Reserve/ModularForms/HeckeCosetDecompositionDropped.lean` | **not a module**: the header-only record of the pin source `P2M/Sol/S_ModularForm_heckeU_slash_eq_self_of_mem_GammaH.lean`, whose live module (`FLTForHuman/ModularForms/HeckeCosetDecomposition.lean`) was deleted when the `Γ_H` coset decomposition moved into `HeckeCosetGammaH` in the double-coset language. Declares nothing; it only keeps the pin counted as ported for `frontier.py` |
| `Reserve/ModularCurve/ModularPolynomial{Squarefree,Irreducible,LevelTwo,Properties,Assembly,Uniqueness}.lean` | **a shelf, six modules over 724 lines**: what the FFG Phi refactor took out of the live composite-level theory. `Squarefree` is the squarefree/biresultant existence (425 lines) and `Irreducible` its prime-data route; `LevelTwo`, `Properties`, `Assembly` and `Uniqueness` are the retired constructions they feed. `Composite` below is their pin record. `ModularPolynomialResultant` sat here too and is now live, at [`FLTForHuman/ModularCurve/ModularPolynomialResultant.lean`](../FLTForHuman/ModularCurve/ModularPolynomialResultant.lean) — its only consumer is the cyclic-quotient row, so it moved when that row landed |
| `Reserve/ModularCurve/ModularPolynomialComposite.lean` | **not a module**: the header-only record of the composite-level statements the FFG Phi refactor retired. `ModularPolynomialData.eq_all` and `evalSymm_of_prime` live elsewhere (wired by their own modules); `phiIrreducible_all`, `phiIrreducible_of_prime` and `exists_phiIrreducible` are **retired** — the first is the corollary `data.toAdjoin = minpoly …` of `toAdjoin_eq_minpoly_all`, and the datum's existence is `nonempty_modularPolynomialData` — so no declaration is expected and the pins stay here only so `frontier.py` does not re-suggest them |
| `Reserve/ModularCurve/PhiGenIntegralityImage.lean` | T9's module in its image-theory form: the `𝒪`-lift `jqZ`/`jqO`, the unit lift `zetaUnit` of `ζ ^ e`, the conjugates `conjO` and their product `phiProdO`, and `map_phiProdO`, which identifies `phiProdO`'s image with the conjugate product. Strictly more than integrality needs (membership in `𝒪` suffices), and superseded by the membership proof in the live module; kept because the image statement is the reusable half |
| `Reserve/HeckeCosetCalculus/` | **a shelf, not a module**: whole-file snapshots of the **arguments** the double-coset calculus replaces in the classical Hecke layer — eight modules (`Defs/HeckeRepresentatives`, `Defs/Gamma1HeckeOperators`, `HeckeInvariance`, `HeckeCosetDecomposition`, `HeckeULevel`, `HeckeDiagDegeneracy`, `HeckeFricke`, `HeckeFrickeTrace`; 3,409 lines), taken before the retarget so the superseded coset computations stay readable and it is visible which argument each new lemma displaced. Structures stay live and are imported from `FLTForHuman`; each archived proof imports the archived copy of an argument it calls. The `spec-pin:` wires are commented out so the copy is not double-checked. Argument index and import rule: [`HeckeCosetCalculus/README.md`](HeckeCosetCalculus/README.md) |
| `Reserve/ModularForms/GammaHMembership.lean` | **deferred API, on the arch shelf**: `CohCarrier.Γ_H` is defined in the live `ModularForms/Defs/GammaH.lean` as `(H.comap (gamma0Units M)).map (Gamma0 M).subtype` (the pin's verbatim), which makes the lattice lemmas one-liners but leaves a dependent witness in its membership statement. This module states the two missing readings — `mem_GammaH_iff_entry`, membership on the matrix entry with no witness, and `GammaH_subgroupOf`, the round trip saying that inside `Γ₀` the definition *is* the comap — and keeps `GammaH'`/`GammaH'_eq`, the set-builder definition and its proof of agreement, as the measured alternative for the open question of whether `Γ_H` should be defined the other way round and bridged. Purely additive: it changes nothing in the live module |
| `Reserve/ModularForms/CuspFormNorm.lean` | the norm of a cusp form — the pre-Sturm route to cusp-form vanishing, kept as an alternative |
| `Reserve/ModularForms/LevelTwoCuspVanishing.lean` | the norm route to $`S_2(\Gamma_0(2)) = 0`$ and the level-one analogue |
| `Reserve/ModularForms/PrimitiveFormExistence.lean` | the primitive-form-existence rows `CuspForm.exists_isPrimitiveForm_of_hasNebentypus_qCoeff_hecke_eigen` and `CuspForm.exists_isPrimitiveForm_of_qCoeff_hecke_eigen`, moved out of `FLTForHuman` after row 455 switched to its private weight-two specialization and the module had no live `FLTForHuman` consumer; the impacted `spec/ModularFormsSetAF66BConsumer.lean` was pruned |
| `Reserve/ModularForms/{PrimitiveFormBasis,PrimitiveFormLevelReduction,PrimitiveFormSlash,NewformDecomposition,NebentypusEigenbasis}.lean`, `Reserve/ModularForms/Analytic/{HeckeEigenvalueConj,PeterssonHeckeTheorems,PeterssonHecke,PeterssonCoset,Petersson,NormSqLt,NormSqPow}.lean` | the legacy newform/Petersson analytic stack, moved out of `FLTForHuman` after the two stale `LanglandsTunnell` imports of `PrimitiveFormBasis` (`WeightOneLiftNebentypusExists`) and `NormSqPow` (`WeightOneLiftCentralScalar`) were cut; the impacted `spec/ModularFormsSetAF{63B,65A,66A,67A,68A}Consumer.lean` probes were pruned and the legacy `PORT_FILES`/marker paths updated |
| `Reserve/ModularCurve/{Period/ParabolicHomsDual,TateModule/DiamondMulCoordDet,TateModule/NonemptyBasisFinTwo,X1/RationalRankTwoNebentypus,X1/GaloisRepAdicCharpoly}.lean` | the retired mechanical 727 chain (pin rows 390/420/816/773/727), moved to `Reserve` after the alternate minimal-level 727 proof landed live; the live `FLTForHuman` tree no longer imports any of them |
| `Reserve/ModularCurve/Analytic/LevelTauBridge.lean` | the bridge from the analytic $`\tau`$-model to the torsion/level data |
| `Reserve/ModularCurve/FunctionFieldGeneration/BaseChange.lean` | the base-change degree dictionary for the level fields: `[κ'⟮jq, jq^d⟯ : κ'⟮jq⟯] = [κ⟮jq, jq^d⟯ : κ⟮jq⟯]` (the any-field supplement's (5.2)) with the `LinearDisjoint`/`relfinrank` machinery it needs. Proved and green, and **not needed**: the slot product's hypothesis is the *source* package, so the port never asks the question, and every statement it cites is available without the dictionary. It is what the optional one-field *formulation* (not any current theorem) would consume: [`topics/TOPIC-modular-equation.md`](../topics/TOPIC-modular-equation.md) §3 |
| `Reserve/AutomorphicForm/Adelic/FactorizableTestFnArchSmoothDead.lean` | the real-place factorizable-test-function chart's **left**-derivative half — the FTF1 headline's unreachable 25 declarations plus the 43 private premises they need, copied out so the port's module holds only the proof |
| `Reserve/AutomorphicForm/Adelic/FactorizableTestFnArchSmoothComplexDead.lean` | its complex mirror (24 declarations + 43 premises) |
| `Reserve/AutomorphicForm/Adelic/BigCellExpansionDead.lean` | the 5,176-line big-cell expansion node's unreachable **12 declarations / 150 lines** plus the 118 private premises they need — the real-place Fourier/Poisson route the pin abandoned for the archimedean `K`-finiteness engine the headline uses instead, and the definitional API of four of the node's own objects (AF7) |
| `Reserve/NumberTheory/CompletedRayL/PinRecord.lean` | **not a module**: the `spec-pin:` lines of the narrow ray class L-function's definition layer and of its 12,126-line θ-kernel silo, so `frontier.py` keeps counting them as ported while no `FLTForHuman` module is diffed against them. The port writes the subject in one uniform vocabulary (`placeParam`, `unitBox`, `mellin`, `traceDualIdeal`) and the pin writes it in torus coordinates, so below the row there is no statement to diff; the row itself is checked at `CompletedRayL/FunctionalEquation.lean` |
| `Reserve/NumberTheory/CompletedRayL/RayGauss.lean` | **a shelf of 731 lines**: the one-dimensional polynomial × Gaussian transform and its odd Poisson summation (the pin's `oddGaussian`/`gaussFT`), which the ray-class inversion does **not** use — its subject is `CompletedDedekindZeta/Poisson.lean`'s `poissonLaw_poly`/`poissonLaw_poly_shift`, and it is imported by nothing. Kept out of `FLTForHuman` so the ray-class row's live cost counts only what the row consumes; it carries no `spec-pin:` wire: the pin it was ported from is counted once, by `PinRecord.lean` |
| `Reserve/Analysis/Complex/ChartedCurveIntegral.lean` | the honest line integral of a 1-form on a complex charted space, the charted piece (`Path.map'`), and the exact-form value theorem — mathlib's `curveIntegral` adopted, not rebuilt. **Held, not superseded:** whether the port keeps it depends on the open question of whether an honest integral can replace the pin's choice-based `pathIntegral` ([`topics/aj/PLAN-W3-honest-integral.md`](../topics/aj/PLAN-W3-honest-integral.md) §4b–§4c) |
| `Reserve/AlgebraicCurve/ChartIntegral.lean` | its curve-side seam: `placeCurveIntegral` and `pathIntegral_eq_sub_of_isPrimitiveAlong`, which makes the pin's `pathIntegral` computable — any primitive's endpoint difference, with no path regularity used. Worth keeping whichever way the decision goes |
| `Reserve/Example/FactPrimeNeZero.lean` | **an illustration, not a shelf of dead code**: the `have : Fact (Nat.Prime p) := ⟨hp⟩` / `NeZero (M * p ^ a)` instance chain that `hall_all` depends on, in both directions, with three `fail_if_success` guards that fail if a future mathlib makes the port's `have` lines redundant. Why it exists and how to debug the shape: [`topics/refactor.md`](../topics/refactor.md) §Hygiene |
| `Reserve/AbelJacobi/Uniformization.lean` | **a statement sketch, not a port**: the Abel–Jacobi mathematics in one vocabulary — the period datum (`periodLattice` as the `ℤ`-span of loop periods), the Abel–Jacobi map, the criterion in both directions, the uniformization, the arithmetic clauses, the correspondence identity, the `ℂ` and `ℚ̄` instances of the modular mouth, and the bridge. Every proof `sorry`; no `spec-pin:` wire, nothing imports it. Names are the port's own, with the pin row named in the docstring |
| `Reserve/AbelJacobi/Interface.lean` | **the interface ledger**: every pruned-set obligation the D–S cone consumes (44 nodes / 30,570 on this tree) restated in the vocabulary of `Uniformization.lean` where it can be, each with a `Disposition` (`stated` / `owed` / `route`), plus the six consumer rows identified but not restated — their statements stay as the pin's. Names are prefixed `pin_` so `frontier.py`'s name scan reads only the pin's own rows. Mathematics and the verbal track: [`math/032`](../../math/032-abel-jacobi-interface.md), [`topics/deligneSerre/TOPIC-remainder-top-down.md`](../topics/deligneSerre/TOPIC-remainder-top-down.md) §3.6 |
| `Reserve/ModularConverseAbel/ModularCurve/{Analytic,Period}/…`, `Reserve/ModularConverseAbel/ModularForms/EichlerShimura/{CoeffCocyclesSL2Z,RiemannBilinearPairing,RiemannBilinearGammaH}.lean`, `Reserve/ModularConverseAbel/Analysis/Complex/LocalModelPairing.lean` | **a live shelf, thirty-five modules, clustered under `Reserve/ModularConverseAbel/`**: the modular converse-Abel route — the tiled-boundary Riemann bilinear block (`RiemannBilinear*`, `CoeffCocyclesSL2Z`, `WindingPairing`, `InvariantLocalModel`, …), the multiplier/Petersson chain (`CuspFormMultiplier` → … → `CriterionC1XH`), and the final `CriterionC1XH` proof of `isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH`. The umbrella preserves the shelf's relative `ModularCurve/`, `ModularForms/`, and `Analysis/` structure (imports read `Reserve.ModularConverseAbel.…`). Moved out of `FLTForHuman` when the bridge proof through the period-normalized dictionary became the tree's canonical `(C₁)` theorem; kept as live, checked, `sorry`-free mathematics (the modules import `FLTForHuman` and one another under `Reserve`, never the reverse). The tree's canonical row is in `FLTForHuman/ModularCurve/Period/PeriodDictionary.lean` |
| `Reserve/AlgebraicCurve/Place/ApproximationDead.lean` | one unreachable helper of the weak-approximation node — the order at `w` of a unit of `v`'s valuation subring (`Place.ord_coe_unit_eq_zero_of_le`); its only pin consumer is the `S_` file's own separation lemma, which the port carries publicly in `Place/OrdCalculus.lean` with a different proof |

`Reserve/Example/` is the one non-shelf directory: it holds re-runnable illustrations of
Lean behaviour the port keeps tripping over, kept out of the library because nothing
should import them. Each is written so that a wrong claim fails the build rather than
sitting in a comment (`fail_if_success` guards).

The `…Dead.lean` shelves are the first `--copy` outcome of
`tools/deps/move_dead.py`: written in one run from the live modules, they import
only the port's public API and never the module they came from, and their
declarations stay `private` as in the pin. How a module gets here — and what
belongs in the bin instead — is [porting-playbook.md](../porting-playbook.md)
§3.8.

## Candidates (not yet ported)

- **Route B — the weight-2 Eichler–Shimura map.** The pin's standalone
  `P2M/Sol/S_CuspForm_moduleFinite_heckeAlgebra_two.lean` (4,308 lines, graph
  closure 1) is a self-contained worked instance of the period construction: the
  weight-2 period map and its injectivity, plus a finiteness statement that C′'s
  integral structure already implies in every weight. It is not on the critical
  path — the full Eichler–Shimura isomorphism supersedes it for coverage — so it
  belongs here as a pedagogical unit if it is ported at all. Mathematics:
  [`math/015-weight-two-hecke-periods.md`](../../math/015-weight-two-hecke-periods.md);
  decision:
  [`studies/eichler-shimura-scout.md`](../../studies/eichler-shimura-scout.md) §1.3.

## The CL4 island (shelved 2026-11-06, closed 2026-11-08)

The `C`-layer twin of the `ℚ` slot product and the socket-route degree formula it feeds
(`package_of_socket`, the pin's prelude of the char-`p` route: `→
modularFunctionFieldC_eq_modularFunctionFieldFullC_of_charP_pos → … → mazurStepThree… →
fermat_last_theorem`). Nothing in the tree reached it — the port's frontier stops three
nodes above `_of_socket`, and the `ℚ` `hall_all` route supplies the degree facts — so it sat as a
consumerless prelude that duplicated the whole `ℚ` slot product.

**Not a re-port target.** On resumption the files went back by `git mv` (imports and `spec-pin:`
wires travelled) instead of the pin's `S_` files being ported a second time: `Reserve` is a shelf
and `FLTForHuman` must never import it.

**Disposition (2026-11-08).**

| shelf file | fate |
|---|---|
| `ModularCurve/FunctionFieldGeneration/MffCMulPrime.lean` | → `FLTForHuman/…/FunctionFieldGeneration/CharP/PrimeStep.lean` (renamed to the C layer's role name; mirrors `Generic/PrimeStep.lean`) |
| `ModularCurve/FunctionFieldGeneration/PrimePowerStepAnyField.lean` | → `FLTForHuman/…/FunctionFieldGeneration/CharP/PrimePowerStep.lean` (the socket's `Pkg` package and the prime-power degree step) |
| `ModularCurve/Degree/FinrankAdjoinJqNModCDead.lean` | → `FLTForHuman/…/Degree/FinrankAdjoinJqNModC.lean` (the socket-route degree development; the pin's `finrank_adjoin_jqNModC` family). The Tate `c₄`/`c₆`/`j` half that held that name moved to `Degree/TateInvariants.lean`, so the name now matches its content. Wired by the four `spec-pin:` lines it now carries |
| `ModularCurve/FunctionFieldGeneration/SlotProductAnyField.lean` | **deleted**: both of its public headlines (`minpoly_jqNModC_map_eq_prod_slots`, `jqNModC_prime_not_mem_fullC`) are live in `CharP/SlotProduct.lean` and `CharP/Nonmembership.lean`, wired to the same pin files and statement-checked; everything else in it was the retired inline `C`-layer induction |

The CL4 island is therefore empty. Nothing on this shelf needs to be re-ported.

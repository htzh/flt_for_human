# SET-AF128 — the Tate curve's canonical model, and `q`-expansion integrality at `Γ₀`/`Γ₁`

**Status: landed (2026-11-30) — the Tate canonical model, the whole `ModularForm` twin column, and the
six `Γ₀`/`Γ₁` rows it was cut for: eighteen rows over ten new modules, every gate green.** The G8 cluster turned out to
stand on a *twin*: `ModularForm.exists_basis_gamma1_qCoeff_mem_range_ratCast`'s two premises exist in
the port only as `CuspForm` twins (the pin keeps a parallel `ModularForm` column of six nodes /
3,778 lines, and `frontier.py`'s last-name tier reads it as ported). The map is corrected in
[../deligneSerre/TOPIC-remainder-top-down.md](../deligneSerre/TOPIC-remainder-top-down.md) §2/§8.8;
the column is now this set's work, and the rows follow it. The first set cut
**top-down** off [../deligneSerre/TOPIC-remainder-top-down.md](../deligneSerre/TOPIC-remainder-top-down.md)
rather than off the ready shelf: with the AF block closed, the shelf's AF-shaped rows are gone, and the
remainder is a ladder of branches. This set takes the two definition-clean clusters of **branch C (the
satellites)** — the note's §2 G7's gap-free half and G8, plus the one unported premise G8 stands on
(§6.2's shadow) — because they are the only two clusters of the remainder that need **no definition
work** and both are closed under their own premises.

| # | order | rows / nodes | pin lines | modules |
|---|---|---:|---:|---|
| A | the Tate curve's canonical model | 4 rows | 1,604 | `TateCurve/Equation.lean` + `ModularCurve/TateCanonicalModel.lean` (both new) |
| D1 | the `ModularForm` twin column, first half | 3 nodes | 1,000 + 1,524 = 2,524 | `ModularForms/WeightOne/ModularFormMulE4E6.lean`, `…/ModularFormSpanFrickeRational.lean`, `…/ModularFormAdjoinExp.lean` (all new) |
| D2 | the `ModularForm` twin column, second half | 2 nodes | 1,254 | `ModularForms/WeightOne/ModularFormAlgEquivApply.lean` (new) |
| — | *(deferred to SET-AF129)* the six `Γ₀`/`Γ₁` rows | 6 rows | 1,761 | `ModularFormIntegralBasis.lean` (gate row) + `QExpansionIntegralityGamma1.lean` + `QExpansionIntegrality.lean` |
| **total** | | **9 nodes** | **5,382** | 6 new modules (3 of them scaffolded and waiting) |

## 0. Why these, and not the shelf

The ready shelf after SET-AF127 is 4 rows / 386 silo, none of them in an AF-shaped story
(`DeligneSerre.exists_tsum_norm_qCoeff_…` 271, two ModularCurve rows 63 + 36, one TateCurve row 16).
The top-down note replaces the shelf with a **ladder**: 89 rows / 49,487 silo, 78 of them one citation
edge above the ported frontier, in three branches. The two facts that decide a cut:

* **Branch B (the analytic tail, 8 rows / 5,270) is the highest-value branch but it carries a
  definition gate**: 37 absent declarations over `Def_NumberField_NormResidueCharacter` (29) and
  `Def_LanglandsTunnell_NormClass` (8), and its two *leaves* (`exists_continuousOn_exp_eq_rayClassLSeries`
  684, `ncard_primesOver_eq_finrank_…` 233) are unreachable — as graph leaves — from any `--ready`
  read. That is the next set's subject, and it opens with a definition wave.
* **Branch C's satellites need no definition work at all**: the note's §6 lists "G7's gap-free five"
  and "one row of G8" among the 19 rows with **no absent `Definitions` declaration anywhere in their
  closure**, and §2 gives G8 "none of its own".

So this set is the note's §7 branch C, cut at its two definition-clean clusters — and because a
*cluster* is the unit (not a ready node), it takes **whole subjects**, including the rows that are only
reachable behind a sibling (`nonToricPoint_equation` behind `tateUniv_equation`) and the one premise
the `Γ₁` chain stands on that the port holds only in its *cusp-form* form.

## 1. The clusters, measured

**The Tate canonical model (G7 gap-free).** `tateUniv` is presented by a Weierstrass equation whose
coefficients are `q`-expansions; every non-toric point satisfies it; the base change at a non-toric
point is the same statement. Premises: 17 ported declarations over `SlotCoeff`, `CoefficientFormulas`,
`Convergence`, `SeriesIdentities` — and `TateCurve.equation_pointX_pointY` (16 pin lines, the only
unported premise). Closure: **exactly these four rows** (`tmp/af128/premcheck.py`).

| row | `S_` lines | audit wire / by closure |
|---|---:|---|
| `ModularCurve.tateUniv_equation` | 1,114 | 137 / 74 |
| `ModularCurve.nonToricPoint_equation` | 297 | — |
| `ModularCurve.equation_tateBase_nonToricPoint` | 177 | — |
| `TateCurve.equation_pointX_pointY` | 16 | 2 / 0 (complete) |

**`q`-expansion integrality at `Γ₀` (G8).** The `k`-th power of the level slash of a `Γ₀`-form is
integral; the Fricke slash of an integral form is integral with a non-zero coefficient; the `Γ₁`
coefficient span is the `Γ₀` one. A linear chain of six rows, closed on itself, whose bottom stands on
`ModularForm.exists_basis_gamma1_qCoeff_mem_range_ratCast` — **the registered shadow** (SET-AF102):
the port holds the *cusp-form* twin (`CuspForm.exists_basis_gamma1_qCoeff_mem_range_ratCast`,
`ModularForms/WeightOne/Gamma1IntegralBasis.lean`) but not the modular-form one, and the cusp-form
statement is strictly narrower, so it does not discharge it. This set ports the missing twin (261 lines,
a real transcription: it carries its own `zetaN`/`kN`/`qCoeffLin`/`ratForms`/`mem_span_ratForms`
engine, 7 public declarations) as **an explicit member of the set**, in its own wired module — the only
way the chain's bottom two rows become provable, and the honest fix for a shadow that has been
registered as a false ready for three sets.

| row | `S_` lines | note |
|---|---:|---|
| `ModularCurve.exists_isIntegralQExp_level_pow_smul_slash_of_mem_Gamma0` | 83 | needs the next |
| `ModularCurve.exists_isIntegral_level_pow_mul_qExpansion_slash_coeff` | 709 | needs the next |
| `ModularCurve.exists_isIntegral_level_pow_mul_qExpansion_slash_fricke_coeff` | 628 | needs the next |
| `ModularCurve.exists_ne_zero_isIntegral_mul_qExpansion_slash_fricke_coeff` | 225 | needs the next |
| `ModularCurve.exists_sum_smul_eq_of_qExpansion_coeff_mem` | 80 | needs the next |
| `ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` | 36 | the shadow (above) |
| `ModularForm.exists_basis_gamma1_qCoeff_mem_range_ratCast` | 261 | **the gate**, ported here |

## 2. The homes

| row | home | why |
|---|---|---|
| `equation_pointX_pointY` | `TateCurve/Equation.lean` (new) | the Tate point's own equation; above `QShift`/`SeriesIdentities`, below the canonical-model module |
| the three canonical-model rows | `ModularCurve/TateCanonicalModel.lean` (new) | above the slot engine (`SlotCoeff`, `CoefficientFormulas`, `Convergence`), `SeriesIdentities` and `TateCurve/Equation` |
| the module-form basis gate | `ModularForms/WeightOne/ModularFormIntegralBasis.lean` (new) | its subject is the rational basis; above `Gamma1Basis` and `Gamma1IntegralBasis` (the cusp twin), and **wired**, which the cusp twin's own module is not (`Gamma1IntegralBasis.lean` carries no `spec-pin:` line) |
| the `Γ₁` bottom two rows | `ModularCurve/QExpansionIntegralityGamma1.lean` (new) | above the basis modules |
| the `Γ₀` four rows | `ModularCurve/QExpansionIntegrality.lean` (new) | above `QExpansionIntegralityGamma1`, `QExpansionSlashCoeff`, `FrickeSlash`, `PeakedAuxiliary`, `DiamondAut`, `QExpansionOrder` |

All five are new modules, so the set edits **no existing module**; each carries its own `spec-pin:` wire.

## 3. What is not cut, and why

* **G7's other two rows** (`toricPoint_add_{toric,nonToric}Point_of_charZero`, 1,623 silo) and the two
  `TateCurve.point_mul_*` rows: the `XMult` keystone body — 269 absent declarations over 11 pin modules
  plus 17 theorem nodes / 22,049 lines reachable only through a `Definitions` import (note §4a). That
  is a column, not an order, and this column's brief has avoided the `point_mul` pair since SET-AF124.
* **The rest of branch C**: G10 (2 rows / 1,035, `Def_Compat_Mathlib430` — API drift, not mathematics),
  G12 (1 / 656, two unported definition modules) and G11 (5 / 940, the prunable contact) are all
  single-row gaps with their own gates; none is a cluster.
* **Branch B** (8 rows / 5,270) and **branch A** (56 rows / 32,786): the next sets, in that order
  (branch B opens with the 37-declaration definition wave).

## 4. The orders

| order | module(s) | rows | pin lines | dispatch |
|---|---|---|---:|---|
| A | `TateCurve/Equation.lean` + `ModularCurve/TateCanonicalModel.lean` | 4 | 1,604 | worker |
| B | `ModularForms/WeightOne/ModularFormIntegralBasis.lean` + `ModularCurve/QExpansionIntegralityGamma1.lean` | 3 | 377 | worker |
| C | `ModularCurve/QExpansionIntegrality.lean` | 4 | 1,645 | worker |

A's four rows are one chain. D1 and D2 are the pin's parallel `ModularForm` column, whose measured
order is `mul_E4_pow_mul_E6_pow_eq_iff` (D1a) → `span_frickeRational_E4_pow_E6_pow_eq_top` (D1c) →
`exists_basis_gamma1_qCoeff_mem_adjoin_exp{,_of_even}` (D1b) → `exists_gamma1_qCoeff_eq_algEquiv_apply{,_of_even}`
(D2), each node the next one's premise; the three Γ-row scaffolds stay in the tree, wired and checked,
as SET-AF129's starting point. Work orders are `lean/tmp/af128/WO-{PREAMBLE,A,B,C}.md` (B and C now
carry the D1/D2 re-scope in their headers).

## 5. Landing, as it is measured

| order | module | lines | `check_port` | axioms | build |
|---|---|---:|---|---|---|
| A | `TateCurve/Equation.lean` | 36 | **1 ok / 0 / 0** | clean | ✔ silent |
| A | `ModularCurve/TateCanonicalModel.lean` | 815 | **59 ok / 0 / 0** | clean (60 public) | ✔ silent |
| D1a | `ModularForms/WeightOne/ModularFormMulE4E6.lean` | 461 | **32 ok / 0 / 0** | clean | ✔ silent |
| D1c | `ModularForms/WeightOne/ModularFormSpanFrickeRational.lean` | 1,296 | **124 ok / 0 / 0** | clean | ✔ silent |
| — | `ModularForms/WeightOne/WeightLoweringPrelude.lean` | 301 | tier-3 (unwired) | — | ✔ silent |
| D2b | `ModularForms/WeightOne/ModularFormAlgEquivApply.lean` | 1,868 | **48 ok / 0 / 0** | clean (48) | ✔ silent |
| C | `ModularCurve/QExpansionIntegrality.lean` | 1,569 | **151 ok / 0 / 0** | clean (151) | ✔ silent |
| B-old | `ModularCurve/QExpansionIntegralityGamma1.lean` | 148 | **7 ok / 0 / 0** | clean | ✔ silent |
| D1b | `ModularForms/WeightOne/ModularFormAdjoinExp.lean` | 582 | **6 ok / 0 / 0** | clean | ✔ silent |
| gate | `ModularForms/WeightOne/ModularFormIntegralBasis.lean` | 294 | **14 ok / 0 / 0** | clean | ✔ silent |

**Total: 7,370 port lines over ten new modules, eighteen rows / column nodes, `check_port`
442 ok / 0 mismatch / 0 missing / 0 own / 0 kw, all 445 public declarations axiom-clean
(`[propext, Classical.choice, Quot.sound]`, no `sorryAx`), 0 `sorry`, 0 warnings in one `flock`ed build
(`Build completed successfully (4416 jobs)`), `scaffold_audit` `complete` on all ten, and the consumer
zone elaborating.** `dedup` records six pin-faithful clusters, deliberately kept: the pin's
`nonToricPoint_equation`/`equation_tateBase_nonToricPoint` `[Field K]`/`[CommRing K]` pair (`shape`
tier), `one_mem_strictPeriods` (declared in two pin `S_` files), a `private ds` argument-order bridge,
and two more of the same kind in `ModularFormAdjoinExp` and `ModularFormAlgEquivApply`.

**The `WeightLoweringPrelude` is deliberately tier-3.** It re-hosts the port's own `private`
`WLightS11` prelude (≈260 lines, needed by five `ModularForm` nodes) as public declarations; it is
therefore *not* a transcription of any pin file and has no wire to diff. Given a span-file wire it
read `28 ok / 22 mismatch / 1 missing`, every mismatch a section-variable spelling difference — a
permanently red module. So it is the playbook's registered shape (§4 tier 3), its declarations are
checked where they *are* pin rows (inside D1c), and the cuspidal twins' `private` copies in
`Gamma1Basis.lean` are left untouched (a rebase of a frozen cuspidal module is not this set's job).

**The set's own measurement, and the reason the column was mispriced for three sets.** The pin's
`ModularForm` and `CuspForm` columns are *one text*: a normalised diff of the `_of_even` pair leaves
only the namespace and one line (the `IsZeroAtImInfty ↔ IsBoundedAtImInfty` family). That is why the
six nodes came in cheap — and why they were invisible: `frontier.py`'s last-name tier reads
`CuspForm.exists_basis_gamma1_qCoeff_mem_range_ratCast` as satisfying
`ModularForm.exists_basis_gamma1_qCoeff_mem_range_ratCast`, and no instrument but `premcheck.py`'s
statement comparison can tell a twin from a theorem. The map is corrected at
[../deligneSerre/TOPIC-remainder-top-down.md](../deligneSerre/TOPIC-remainder-top-down.md) §0a, §2
(G8), §6, §7 and §8.8.

**Written once, and written twice, and why.** The two columns are the *same proof scheme over two
different carriers*, not one theorem twice: `CuspForm (Γ₁ N) k` is a submodule of
`ModularForm (Γ₁ N) k`, and the pair is "a basis of the subspace" versus "a basis of the space"
(a basis of `S_k` does not give one of `M_k`, and a basis of `M_k` need not lie in `S_k`; the bridge
`M_k = S_k ⊕ E_k` is not in mathlib and the pin does not use it). So the port carries **two theorems**,
each diffed against its own pin file (`check_port` 1 ok each), and the rule "math is ported once" is
applied to what *is* the same mathematics: the `WLightS11` engine (the `Idx`/`vm`/`cw`/`gen`/`Tw`/`𝕄`/
`fricke_eq`/`sigmaTransport` prelude) is written **once**, publicly, in `WeightLoweringPrelude.lean`, and
both columns import it; `dedup` confirms the two rows are not a cluster (the carrier differs), while it
does cluster the pin's genuine aliases. **The parallel share is measured**: 3,020 of the column's 3,751
content lines are line-identical to existing cuspidal text (80.5 %; 5–10 % divergent by aligned diff on
the four cleanly-aligned modules), so the refactor candidate is the *second copy of the proof text*
(≈2,900 lines) and it is recorded, with its trigger and its price, as **R1 of
[../TOPIC-dedup-refactoring.md](../TOPIC-dedup-refactoring.md) §11**. The duplicate *proof text* of the two columns is the pin's
design; a generic `Submodule`-parameterized `mem_span_ratForms`/`main` is possible and not worth it now
(two different consumer sets, and the interface would be larger than the copies).

**Two residuals for SET-AF129** (both recorded by the orders, neither a defect):

* `WLight.isBoundedAtImInfty_iff_qExpansion_coeff_lt` (pin 325) is a **fourth absent twin**; D2b
  carries it as a `private` 60-line assembly from the ported `WLightCusp` bricks. It wants a shared
  home beside `LevelOneHauptmodul.lean`.
* The pin's `sigmaTransport` `S_` file declares seven ambient public helpers (`mem_SL`, `E₆_smul`,
  `tendsto_E{,₄,₆}`, `bdd_of_mul_tendsto_one`, `bdd_pow`) it never uses in that file; the audit
  demands them and they are declared, so they are the set's only unreached public surface.
* No `CARRY-FORWARD` entry is needed: nothing was deferred, and the one module with no wire is
  `WeightLoweringPrelude.lean`, registered tier-3 by construction (FR-0378), not deferred.

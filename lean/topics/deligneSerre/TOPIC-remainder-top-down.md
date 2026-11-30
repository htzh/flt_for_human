# The remainder, top-down — what the D–S port still owes, and where it sits

**Status: a map, read from the root down (2026-11-30).** The column has been cut bottom-up off the
ready shelf for eight sets; the shelf is now nearly empty (4 ready rows, 4 in the leaf block, 6
withheld) and the *demand* is 89 rows — which, once the definition layer and the keystone body behind
it are counted, is **106 theorem nodes + 719 declarations / 73,449 pin lines** (§0a). This note turns the view around: it starts at
`DeligneSerre.exists_galoisRep_of_weightOne_qCoeff_hecke_eigen` and asks, at each step down, which
premises are missing — so that the answer is a short list of mathematical *gaps*, not a ranked
shelf. Companions: [../PORTING-DeligneSerre.md](../PORTING-DeligneSerre.md) §2/§7 (the frontier and
the two gates), [TOPIC-scoping-a-ds-set.md](TOPIC-scoping-a-ds-set.md) (how to read the shelf once a
gap is opened), [PRUNABLE-complex-analytic.md](PRUNABLE-complex-analytic.md) (the excluded subject)
and [../TOPIC-abel-jacobi-port-structure.md](../TOPIC-abel-jacobi-port-structure.md) (that subject's
own port structure).

Every figure is the pin's (`anthropics/fermats-last-theorem@aa2d8b3`) read through `tools/deps` on
the port's `mathlib v4.34.0` tree. §8 lists what the instruments do **not** see; three of those
caveats decided the shape of this note.

## 0. The read, and the four numbers

```bash
cd tools/deps
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json > build/shelf.json
python3 frontier.py --ds --list --top 0 --json > build/names.json      # the 89, by name
python3 frontier.py --target DeligneSerre.exists_galoisRep_of_weightOne_qCoeff_hecke_eigen \
        --include-leaves --rank-by silo --top 0 --json                 # the same read WITHOUT --ds
```

| quantity | pruned (`--ds`) | unpruned |
|---|---:|---:|
| target cone (`S_` lines of the whole closure) | 2,103 nodes / 982,173 | 2,308 / 1,089,430 |
| ported frontier `F` (union) | 2,356 / 1,083,543 | — |
| the avoided subject `R_DS` | 140 / 74,620 (Fermat cone), 44 / 30,570 (D–S cone) | — |
| **needed** (`F` terminal) | **89 nodes / 49,487** | **259 / 134,928** |
| needed, literal closure-minus-ported | 102 / 53,187 | — |

The pruned figure is the work figure; the unpruned one is the price of retiring the prune (§5). Of
the 89, **78 sit one citation edge above the ported frontier, 7 two edges, and 4 are graph leaves**
with no premises at all — so the remainder is a *ladder*, not a wall: at every row the mathematics
underneath is already in the tree. The concentration is purely in what sits *above*.

By namespace (`needed_by_namespace`):

| namespace | rows | silo lines | silo per row | share |
|---|---:|---:|---:|---:|
| `ModularCurve` | 63 | 38,461 | 610 | 77.7 % |
| `NumberField` | 5 | 3,564 | 713 | 7.2 % |
| `DeligneSerre` | 7 | 2,297 | 328 | 4.6 % |
| `AlgebraicCurve` | 6 | 1,596 | 266 | 3.2 % |
| `WeierstrassCurve` | 2 | 1,035 | 518 | 2.1 % |
| `GaloisRep` | 1 | 945 | 945 | 1.9 % |
| `CuspForm` | 2 | 855 | 428 | 1.7 % |
| `TateCurve` | 3 | 734 | 245 | 1.5 % |

`ModularCurve` alone is 78 % of it; with `NumberField` and `DeligneSerre` it is 90 %. The interesting
question is not *that* but *why*, and the answer is a proof, not a bookkeeping fact: §3.

## 0a. The bottom line

`needed` prices theorem nodes only, and (§4a) three layers sit outside it. Adding them up:

| layer | how it is read | nodes / declarations | pin lines |
|---|---|---:|---:|
| theorem nodes in the pruned cone — "the 89" | `frontier.py --ds` | 89 | 49,487 |
| theorem nodes **outside** the cone, reachable only through a `Definitions` import | the rows' `Definitions` closure, walked through the `Thm_` files it imports | 17 | 22,049 |
| theorem nodes outside the cone, reachable only through a **same-last-name twin** in another namespace (§8.8) | `premcheck.py` on the row's premises, then the twin's own premises | 6 | 3,778 |
| declarations the port does not have, over the whole 146-file `Definitions` closure (41,176 pin lines) | absent by last name, span from `statement_db` | 719 | 1,913 |
| **total** | | **112 nodes + 719 decls** | **77,227** |

Read the columns: 1,913 is the *code* size of the missing definitions (of the 719, 337 are theorems
and 240 lemmas — mostly one-to-five-line lemmas inside `Def_*.lean`, so the definition layer is wide
and thin; 23 of the 719 are the `Def_Compat_Mathlib430` shims, which are drift work rather than port
work, §8.4, and renames across the mathlib line inflate the count a little); 22,049
is proof mass, 49,487 is the ladder of §2, and the third block is the `ModularForm` twin column (§2,
G8): 3,778 lines of theorem proofs that the port reads as *ported* because it holds the `CuspForm`
twins under the same last names. So **the frontier's figure is 64 % of the real one**, and the missing
third is two clusters — the four `XMult`-gated rows (22,049 lines, 442 of the 719 declarations) and the
twin column (3,778 lines, six nodes).

Two contingencies, not included above:

| branch | delta | what it is |
|---|---:|---|
| the prune honoured along the *modular* supply | +9 nodes / +3,228 | the `ComplexPlaceDictionary` half (§5), which the rewired proofs would need |
| the prune retired | +170 nodes / +85,441 | the whole `R_DS` subject; total 276 nodes / 156,977 lines |

At the playbook's 1,300–1,600 silo per order, 73,449 raw lines is **≈49 orders**; the net line count is
lower (the raw → net gap measured on earlier sets is 18 % and larger where a set reuses a promoted
engine), so a realistic dispatch budget is **35–45 orders**, not the 33 the bare 49,487 suggests.

One residual is not priced anywhere in the table: the pin's `P2M.Util` hub, which every `S_` file
imports and which imports the whole keystone development. Every closure in this note refuses to enter
it (§8.7), because counting it would attribute all 22,049 lines to every row; whether a given proof
*uses* it is a per-row reading, not a graph measurement.

## 1. The head, and the spine under it

The target is a **291-line wrapper over seven premises**, two of them ported:

| premise | status | silo |
|---|---|---:|
| `DeligneSerre.exists_galoisRep_complex_trace_frobenius_eq_of_forall_residual` | ported | 463 |
| `CuspForm.slash_eq_dirichlet_smul_of_qCoeff_hecke_eigen` | ported | 436 |
| `DeligneSerre.isIrreducible_matrixRepresentation_of_tsum_norm_trace_sq_le_log_of_odd` | **needed** | 478 |
| `DeligneSerre.exists_natCard_range_le_of_charpoly_frobenius_mem_of_upperDensity_le` | **needed** | 283 |
| `DeligneSerre.exists_tsum_norm_qCoeff_sq_mul_rpow_le_log_of_weightOne_hecke_eigen` | **needed** | 271 |
| `DeligneSerre.exists_residual_galoisRep_charpoly_frobenius_eq_of_weightOne_hecke_eigen` | **needed** | 271 |
| `DeligneSerre.exists_finset_qCoeff_mem_of_upperDensity_le_of_weightOne_hecke_eigen` | **needed** | 248 |

Beneath one of those five — the weight-one residual row — runs a straight line of assembly wrappers,
each with exactly one unported premise:

```
DeligneSerre.exists_galoisRep_of_weightOne_qCoeff_hecke_eigen                      291
  exists_residual_galoisRep_charpoly_frobenius_eq_of_weightOne_hecke_eigen        271
    exists_residual_galoisRep_charpoly_frobenius_eq_of_weightTwo_hecke_eigen      455
      CuspForm.IsEigenformWith.exists_galoisRepAdic_charpoly_frobenius_eq_…       319
        ModularCurve.exists_galoisRepAdic_charpoly_frobenius_of_heckeDiamondChar  727   → demand 39,862
```

**Those five wrappers are 2,063 lines — 4 % of the demand — and 39,862 lines (80.6 %) hang under the
last of them.** The other 9,625 lines are not under it: the analytic tail (G1, 4,509 — the two gates
of [../PORTING-DeligneSerre.md](../PORTING-DeligneSerre.md) §7, now six rows), the endgame's own rows
(G2, 2,297), the two `CuspForm` rows (G3, 855), and 1,964 lines in the satellites. That single ratio
is the top-down answer to "where is the port": *at the automorphic gate, and under it at the
modular-curve assembly.*

## 2. The gaps

Grouping the 89 rows by their own subject — the pin `Definitions/Def_*.lean` modules their statements
name, cross-checked against their proofs — gives twelve gaps. `hops` is the citation distance above the
ported frontier; `def gate` is the number of pin declarations absent from the port **anywhere in the
row's `Definitions` closure** (§8.2: an over-count).

| gap | rows | silo | hops 1/2/leaf | def gate |
|---|---:|---:|---|---|
| **G1** analytic tail (`NumberField` 5, `GaloisRep` 1) | 6 | 4,509 | 3/1/2 | `LanglandsTunnell_NormClass` 9/9, `NumberField_NormResidueCharacter` 30/33 |
| **G2** endgame (`DeligneSerre`) | 7 | 2,297 | 6/1/0 | none |
| **G3** automorphic gate (`CuspForm`) | 2 | 855 | 2/0/0 | `HeckeGalois_EichlerShimura` 26/28, `X1HeckeOperator` 4/27, `Gamma1HeckeOperators` 4/70 |
| **G4** Hecke algebra / Tate module | 12 | 6,289 | 11/1/0 | `PeriodLattice` 27/49, `EichlerShimura` 26/28, `XH` 5/25, `XHHeckeOperator` 4/27, `X1HeckeOperator` 4/27, `XHOperators` 2/16 |
| **G5** reduction mod `ℓ` | 7 | 3,133 | 7/0/0 | `FrobeniusModL` 33/39, `ValuationSubring_ReduceAt` 23/23, `FreyPackage_GaloisRep` 3/3 |
| **G6** `X_H` `q`-expansion function field | 30 | 20,973 | 30/0/0 | `XH` 5/25, `QAdicPlaceMod` 33/33, `DivisorPushPull` 2/71 |
| **G7** Tate slots / canonical model | 8 | 6,305 | 6/2/0 | `TateSlots`, `PhiGen` … all ported; **`TateCurve_XMult*` 269** on 2 of the 8 |
| **G8** integrality / Fricke (`X1`) | 6 | 1,761 | 5/1/0 | none of its own (`AbelJacobiCard` by import only, §8.2) — but **six theorem nodes / 3,778 lines** of the `ModularForm` twin column (§8.8) |
| **G9** Tate curve | 3 | 734 | 1/0/2 | **`TateCurve_XMult*` 269** on 2 of the 3 |
| **G10** Weierstrass canonical model | 2 | 1,035 | 2/0/0 | `Compat_Mathlib430` 23/44 (a vendored mathlib shim, §8.4) |
| **G11** prunable contact | 5 | 940 | 4/1/0 | none |
| **G12** Weil pairing | 1 | 656 | 1/0/0 | `JacobianH1Autoduality` 39/51, `FunctionFieldWeilPairingDivisorial` 24/68 |

What each gap *is*, in one line of mathematics and one of bookkeeping:

- **G1 — the analytic tail.** One 945-line hub,
  `GaloisRep.sub_mul_log_le_tsum_rpow_neg_of_frobenius_mem_of_surjective`, feeds **both** endgame
  consumers; under it sits a 3,564-line `NumberField` chain ending in two *leaves* (no premises at
  all): the ray-class `L`-series continuation `exists_continuousOn_exp_eq_rayClassLSeries` (684) and
  the cyclotomic prime-counting `ncard_primesOver_eq_finrank_…` (233). Because they are leaves they
  never appear on a plain `--ready` read (§8.1) — this gap looks bigger on the shelf than it is.
- **G2 — the endgame.** Seven rows, no definition gap, and a two-consumer structure: the Rankin-type
  bound (`exists_tsum_norm…`, 271, **ready**) and the upper-density row (`exists_finset_qCoeff_mem…`,
  248) are the only statements left before the head is unconditional.
- **G3 — the automorphic gate.** Two `CuspForm` rows: `exists_galoisRepAdic_charpoly_frobenius_eq_and_isUnramifiedAt`
  (319) and `exists_ringHom_rationalHeckeAlgebraOne_mul_eq` (536). Both stand on the Eichler–Shimura
  dictionary — the 26 absent declarations of `Def_HeckeGalois_EichlerShimura` are exactly the
  Tate-module ↔ Hecke-algebra bridge — and both take `moduleFinite_padicInt_tateModule_jOne` (283)
  from G4, which is one of the six rows the prune withholds (§5).
- **G4 — the Hecke algebra / Tate module.** The `J_H`/`J₁` Tate module, its Hecke and diamond action,
  the period-lattice comparison, and the `ℚ_ℓ`-rational two-dimensional families: 12 rows, including
  the 875-line nebentypus family, the 817-line Hecke-equivariant quotient by the period lattice, and
  the 727-line assembly row of §1. This is the gap the two "automorphic gates" of
  PORTING-DeligneSerre §7 were *about*; what is left of them is these 12 rows and G3.
- **G5 — reduction mod `ℓ`.** The `q`-expansion reduction of the Hecke operator to characteristic
  `ℓ`, the Frobenius quadratic relation, and the diamond–Frobenius similitude pairing. It sits on two
  large **ported** engines (`exists_frickeAlgEquiv_xHFunctionFieldBar` 1,105,
  `exists_constantReduction_pic0Map_eq_reductionQExpModL` 953) and needs one small module,
  `Def_ModularCurve_FrobeniusModL` (33 absent of 39).
- **G6 — the `X_H` `q`-expansion function field.** 30 rows, the largest gap: the `algHom`
  dictionaries out of `qExpFunctionFieldC` (the transcendental-`j` statement of each), the `ord`
  census in characteristics 2 and 3, the `genusFF`/`finrank` inequalities for `ℓ ∤ N`, the
  `doubleCoset`/orbit counts, the `diamondPullbackModL` identification on places, and the integrality/
  Fricke tail. Every row stands one edge above a **ported** engine (the biggest ported premises are
  1,288, 1,236, 1,123 and 1,095 lines) — the `q`-expansion rationality/degree head of the MC column
  continued to its last statements, the same subject as
  [../modularCurve/TOPIC-relIndex-relrank.md](../modularCurve/TOPIC-relIndex-relrank.md) and
  [../modularCurve/TOPIC-ANb-analytic-order-bound.md](../modularCurve/TOPIC-ANb-analytic-order-bound.md).
- **G7 — Tate slots / canonical model.** Five of the eight rows are gap-free on the definition side
  (`tateUniv_equation` 1,114, `exists_point_tateBase_qTwist_eq_add…` 1,091,
  `exists_point_tateLaurent_nsmul…` 822, `nonToricPoint_equation` 297, `equation_tateBase_nonToricPoint`
  177 — 3,501 silo): the Tate curve's canonical model and its torsion points of order `M`, from the
  already-ported slot engine. A sixth is the `qTwist`-slot identification (1,181, a 6-declaration
  tail). The last two — `toricPoint_add_toricPoint_of_charZero` and
  `toricPoint_add_nonToricPoint_of_charZero`, 1,623 silo together — carry the 269-declaration gate
  (§4).
- **G8 — integrality / Fricke.** `Γ₀`-level `q`-expansion integrality and Fricke slashes; six small
  rows, no definition gap — and **the heaviest theorem-node gate outside `XMult`**: the chain's bottom
  row stands on `ModularForm.exists_basis_gamma1_qCoeff_mem_range_ratCast`, whose two premises the port
  holds only as `CuspForm` twins, so the six nodes of the pin's parallel **`ModularForm` column**
  (3,778 pin lines: `mul_E4_pow_mul_E6_pow_eq_iff` 424, `span_frickeRational_E4_pow_E6_pow_eq_top`
  1,524, `exists_basis_gamma1_qCoeff_mem_adjoin_exp{,_of_even}` 448 + 128,
  `exists_gamma1_qCoeff_eq_algEquiv_apply{,_of_even}` 341 + 913) must be ported before any of the six
  rows can be transcribed. They are mechanical twins of the ported cuspidal files (≈2,850 port lines
  whose deltas are `IsZeroAtImInfty ↔ IsBoundedAtImInfty` and the `CuspForm.→ModularForm.` renames) —
  transcription, not mathematics, but six nodes of it, and invisible to every instrument the shelf is
  read with (§8.8). Measured order (each node is the next one's premise):
  `mul_E4_pow_mul_E6_pow_eq_iff` → `span_frickeRational_E4_pow_E6_pow_eq_top` →
  `exists_basis_gamma1_qCoeff_mem_adjoin_exp_of_even` → `…_adjoin_exp` →
  `exists_gamma1_qCoeff_eq_algEquiv_apply_of_even` → `…_algEquiv_apply`; the G8 chain's bottom row then
  consumes the last two.
- **G9 — the Tate curve.** Three rows, 734 silo, and the heaviest gate in the whole remainder (§4).
- **G10 — the Weierstrass canonical model.** Two 500-line rows stating that an elliptic curve with
  the `j`-invariant of a transcendental `j(q)` is isomorphic (up to twist / `n`-division) to the
  canonical model. One of them carries `Def_Compat_Mathlib430`, the pin's *vendored* mathlib-4.30
  block — a gate made of API drift, not mathematics (§8.4).
- **G11/G12** — the prunable contact (§5) and the antisymmetric Weil pairing, which is one row on two
  unported definition modules (`JacobianH1Autoduality`, `FunctionFieldWeilPairingDivisorial`).

## 3. Why `ModularCurve` — four measured reasons

The 63 rows are not diffuse. In order of what they explain:

1. **The theorem's own conclusion is a modular-curve statement.** The pin writes the
   automorphic → Galois bridge as `ModularCurve` mathematics: the ℓ-adic representation *is* the one
   on the Tate module of the Jacobian of `X_H`, and its Frobenius charpoly is read off the Hecke
   operator on `q`-expansions reduced mod `ℓ`. The single row
   `exists_galoisRepAdic_charpoly_frobenius_of_heckeDiamondChar` (727 lines) carries 39,862 of the
   demand's 49,487. Nothing about the column boundary changes that: the D–S proof *uses* the
   `ModularCurve` layer, and 63 of its 89 missing rows are that layer.
2. **The remainder is a ladder of five layers, each on a ported engine.** `X_H`
   `q`-expansion/diamond (G6, 30 rows) → reduction mod `ℓ` (G5, 7) → Hecke algebra & Tate module (G4,
   12, four of which are the 727 row's own premises) → the assembly row (727) → the two `CuspForm`
   rows (G3). Bottom-up cutting has already consumed the *base* of each layer; what is left are the
   last statements, which is why 78 of the 89 read as hops = 1.
3. **They are large-per-row because they are dictionaries, not lemmas.** `ModularCurve` averages 610
   silo lines per row against 328 for `DeligneSerre`; its ten largest are all ≥ 1,000 lines. A row like
   `exists_algHom_qExpFunctionFieldC_gammaH_eq_slot_and_diamondPullbackModL_eq_qTwist` (1,181) states
   an *identification* of two constructions on places and has to unfold both.
4. **The definition layer is comparatively cheap** (the counter-intuitive part): 42 of the 89 rows
   (21,897 silo) have ≤ 8 absent declarations in their `Definitions` closure, and the recurring
   "6" is one module's deferred tail (`tateEnd`/`tateGaloisRep`/`JHC` in `Def_ModularCurve_XH`,
   recorded in the port's own docstring at `FLTForHuman/ModularCurve/XH/FunctionField.lean`), not a
   per-row need. So `ModularCurve` concentration is **proof mass, not vocabulary mass**. The one
   exception is `Def_HeckeGalois_EichlerShimura` (26 of 28 declarations absent), which is *the*
   dictionary the whole gap G3/G4 is about — a 228-line module that unlocks 6,869 silo.

## 4. `TateCurve`, and what "gated behind `Defs`" costs

`TateCurve` contributes only 3 rows / 734 silo to the demand, yet it is the most expensive thing in
the remainder per line — and it is not alone: the same body gates two `ModularCurve` rows.

| row | silo | pin `Definitions` closure | absent declarations |
|---|---:|---:|---:|
| `TateCurve.point_mul_eq_add_of_norm_le_one` | 471 | 17 modules / 9,763 lines | **269** |
| `TateCurve.point_mul_eq_add_of_norm_eq_one` | 247 | 17 / 9,763 | **269** |
| `ModularCurve.toricPoint_add_toricPoint_of_charZero` | 704 | 17 / 9,763 | **269** |
| `ModularCurve.toricPoint_add_nonToricPoint_of_charZero` | 919 | 17 / 9,763 | **269** |
| `TateCurve.equation_pointX_pointY` | 16 | 4 / 674 | 0 |

The four rows carry **the same 269 names**, spread over 11 pin modules (6,031 pin lines):
`TateCurve_XMultDistinctRouteB` 51, `XMultStructure` 57, `TorsionParametrization` 42, `TateParameter`
30, `NetPairing_Basic` 19, `XMultIdentities` 19, `TateFiltrationPrep` 16, `KeystoneVocab` 13,
`XMultAlignment` 11, `WeierstrassCurve_AddFormula` 9, `TateCurve_QShift` 2. The vocabulary is the
pin's *keystone-17* development — `SymAddHyps`, `DiffHyp`, `OffLattice`, `addDefectSum`,
`netPairing`, the `q`-shift defect lines — i.e. the unconditional theory of the Tate parametrization's
addition law. The `TateCurve` column's own set record ([../tateCurve/SET-AF124.md](../tateCurve/SET-AF124.md))
measured the same object from
the proof side: **37,929 lines / 1,469 absent declarations over 53 modules** for the `point_mul` pair.

So the answer to "why is `TateCurve` gated": its two big rows are *one-line statements about points*
whose proofs consume a closed 6,000–38,000-line theory body that the port has never homed.
`SET-AF124` already established that this is a column, not a row — the difference from that note is
that the body now also holds two `ModularCurve` Tate-slot rows (§2, G7), so one column would close
four rows of the demand rather than two.

### 4a. That body is **not** in the 49,487 — it is additional to it

The demand counts raw `S_` lines of *theorem nodes*; a `Definitions/Def_*.lean` module is not a node
and nothing inside it is counted. Behind the four `XMult`-gated rows sit two further layers, both
outside every figure in §0:

| layer | measured | counted in the 89? |
|---|---|---|
| `Definitions/` modules of the four rows' closure | 32 files / 16,642 raw lines / 1,457 declarations, **442 absent** from the port — 269 of them the `XMult` block (11 modules / 6,031 lines) | no — not graph nodes |
| theorem nodes those `Definitions` modules **import** | **17 nodes / 22,049 raw `S_` lines, every one outside the D–S cone and unported** | no — outside the cone |

The second layer is the pin's keystone development proper. `Def_TateCurve_TorsionParametrization` (a
definition module) imports three theorem rows — `Thm_TateCurve_symAddHyps_unconditional`,
`…_diffHyp_unconditional`, `…_eq_zero_or_eq_tateParam_unconditional` — and those sit above
`TateCurve.symAdd_sum_regional` (3,093) and the seven `TateCurve.ks17_*_exports` (16,399 lines
together: A 2,709, B 2,619, C1 2,770, C2 1,900, C3 1,622, D2 1,986, D3 2,793). They are ordinary
theorem nodes, yet the citation graph has **no edge to them from the head**, because every path runs
through a `Definitions` import — the blindness of §8.7. So porting this body would open work that
neither `needed` nor the avoided set prices, and `--port` on the four rows cannot model it.

**The blast radius is those four rows and nothing else.** Of the 89, exactly four have `Definitions`
modules that reach the 17 nodes — the two `point_mul` rows and the two `toricPoint_add` rows. The
other four rows of the cluster (`tateUniv_equation`, `nonToricPoint_equation`,
`equation_tateBase_nonToricPoint`, `equation_pointX_pointY`) have a fully ported `Definitions`
closure and reach none of it, which is what makes them genuinely the cheap half of G7. And
`TateCurve.point_mul_eq_add_of_norm_*` read on the graph as **leaves with zero premises** — the wall
is invisible from the frontier's side, which is why SET-AF124 found it only by opening the file.

The two `ModularCurve` rows are a mixed case: their statements and proofs (1,623 silo) *are* inside
the 49,487, but their `Definitions` and the 17-node body are additional in exactly the same way.

## 5. The prunable set, and the deferred Abel–Jacobi question

The prune (`--ds`) assumes the D–S column does not use the complex-analytic / Abel–Jacobi subject:
`R_DS` is 140 nodes / 74,620 lines in the Fermat cone. Inside the D–S cone it is 44 / 30,570, by
`ds_prunable.PATTERNS` first match: `CellDissection` 11 / 12,787, `abelJacobi` 19 / 9,849 (13 of the
40 pattern nodes match more than one pattern), `pathIntegral` 7 / 5,814, `pathPeriodLattice` 3 /
1,544, the four exact `Pic0.*complex` names 4 / 576. Retiring the assumption entirely costs
**+170 nodes / +85,441 lines**
(259 / 134,928 unpruned against 89 / 49,487). What is not decided is *how much of it the pin's own
proofs actually cite* — and that is now a small, closed question:

**Six rows of the 89 cite `R_DS` directly** (1,970 silo, 4.0 % of the demand). They are the entire
interface between the D–S column and the subject:

| row | silo | pruned premise |
|---|---:|---|
| `ModularCurve.moduleFinite_padicInt_tateModule_jOne` | 283 | `Pic0.abelJacobiCard_genus` |
| `ModularCurve.moduleFinite_and_free_padicInt_tateModule_jH` | 327 | `Pic0.abelJacobiCard_genus` |
| `ModularCurve.exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf` | 817 | three `ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_*` lemmas |
| `AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero` | 322 | its own `_complex` twin |
| `AlgebraicCurve.Place.exists_natCast_dvd_ord_sub_single_sub_single_complex` | 126 | `isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice` + one |
| `AlgebraicCurve.Pic0.finite_torsion_of_isAlgClosed_of_charZero` | 95 | `natCard_torsion_prime_eq_pow_genus_complex` |

Three of the six are `Pic0`/`Place` rows whose complex twins are the analytic route; but **the first
two are on the main spine**: `moduleFinite_padicInt_tateModule_jOne` is a premise of the automorphic
gate row (319) *and* of the 727-line assembly row, and `…_jH` is a premise of
`nonempty_basis_fin_two_rationalTateModule_jH` (816). So the prune is not a satellite assumption: it
is load-bearing at §1's spine, and it is the one thing in this note that is a *decision* rather than
work.

What the deferred question now reduces to, measured:

- **`CellDissection` is not on the D–S path at all** — 11 nodes / 12,787 lines in the D–S cone, and
  none of the six rows above cites it. That part of the subject is the general-curve uniformization
  ([../TOPIC-abel-jacobi-port-structure.md](../TOPIC-abel-jacobi-port-structure.md) §0, its B1 row)
  and belongs to the RR/AC column's phase 3.
- **The analytic content the D–S route might need is the *modular* half (A)**: the period-lattice /
  Abel–Jacobi dictionary `ComplexPlaceDictionary{,Of}` — 9 nodes / 3,228 lines inside the D–S cone
  (19 / 5,981 in the Fermat cone, `PRUNABLE` §7). That is the whole of the analytic question as far
  as this column is concerned: ≈3,200 lines, not 74,620.
- **Two ways to pay it, both already priced:** (a) *honour the prune* — rewrite the six rows'
  proofs; for the two spine rows the pin has a modular supply
  (`ModularCurve.finite_torsion_jOne`, 80 lines, no pruned premise) but it drags the 817-row's
  period-lattice block, i.e. the A half; (b) *retire the prune* — port `R_DS` as its own column
  (+170 / +85,441 here, and the structure note's 210 / 116,825 payout), which also buys the
  general-case Jacobian uniformization the RR column wants. `PRUNABLE` §7 rejected narrowing the
  pattern (`abelJacobiCard_genus` is algebraic, `abelJacobi` also names it) because the prune is a
  *route* assumption, not a pricing convention: honour it or retire it.

A cheap, honest third move — not a decision, a measurement — is to re-read this section after G3/G4
are cut: the two spine rows are the only ones whose alternative proof exists in the pin, and whether
that alternative avoids the period lattice entirely can be settled by reading its 80-line proof, not
by graph geometry.

## 6. What is cheap, and what is actually ready

- **6 rows are ready now** — four on the shelf and two that are graph leaves, which a plain `--ready`
  hides:
  `DeligneSerre.exists_tsum_norm…` (271), `ModularCurve.exists_equiv_algHom_modularFunctionFieldFullC…`
  (63), `ModularCurve.exists_sum_smul_eq_of_isIntegralQExp_gamma1` (36),
  `TateCurve.equation_pointX_pointY` (16), plus the two `NumberField` leaves (684, 233) — 1,303 silo.
- **19 rows (10,385 silo) have no absent `Definitions` declaration anywhere in their closure** — all
  of G2 (7), G7's gap-free five, four of G1's six, one row each of G8 (628), G10 (590) and G9
  (`equation_pointX_pointY`, 16) — they can be written against the tree as it stands, statement and
  proof. **Except G8**: "no definition gap" is not "no gate", and G8's six rows sit on the twin column
  of §8.8. The other eighteen are as priced.
- **The four `AlgebraicCurve`/`Pic0` rows of G11 cost 940 silo together** and are the cheapest gap
  in the note after G2 — but three of the six withheld rows live there (§5).
- Nothing in the remainder is *unstatable*: measured over the pin's `Definitions` closure, every one
  of the 89 statements uses only vocabulary the port already declares (§8.2, §8.4).

## 7. How it cuts, top-down

Cutting is bottom-up inside a branch and parallel across branches. There are three branches, and the
DAG (not the shelf) puts them in this order:

| branch | gaps, bottom-up | rows | silo | what must land first |
|---|---|---:|---:|---|
| **A — the automorphic spine** | G6 → G5 → G4 → G3 → G2's other five → the head | 56 | 32,786 | G6 first: it is the base of every other gap in the branch |
| **B — the analytic tail** | G1 → the two G2 consumers (`isIrreducible…` 478, `natCard_range…` 283) | 8 | 5,270 | nothing: independent of branch A, and it is what makes the head *unconditional* rather than merely residual |
| **C — the satellites** | G8, G10, G12, G11, G7's low half, `equation_pointX_pointY` | 21 | 9,090 | nothing on the *Definitions* side; G8 additionally needs the `ModularForm` twin column (6 nodes / 3,778, §8.8); G11 is the prune's (§5) |
| — | G7+G9 behind `XMult` | 4 | 2,341 | **decision**: the 269-declaration column, or defer — and it is **not** priced by the silo: §4a adds 16,642 definition lines and 17 out-of-cone nodes / 22,049 lines |
| — | G8 behind the `ModularForm` twin column | 6 | 1,761 | **not a decision**: port the column (6 nodes / 3,778 lines, §8.8) — mechanical twins, and the six G8 rows are then small |
| | **total** | **89** | **49,487** | |

The two decisions of §4 and §5 are the only items here that are not work: the `XMult` column (4 rows,
2,341 silo of statements over ≈6,000 pin lines of definition) and the prune (6 rows / 1,970 silo, of
which 1,427 sit in branch A: `moduleFinite_padicInt_tateModule_jOne` 283,
`moduleFinite_and_free_padicInt_tateModule_jH` 327 and the 817-line period-lattice quotient row).
Everything else is transcription and proof.

At the playbook's 1,300–1,600 silo per order (§5 of the scoping note) the remainder is **≈33 orders**
plus the two columns that the silo does not price — the `XMult` one (§4a) and the `ModularForm` twin
column (§8.8), each a set of its own — of which ~14 are G6 and ~4 are G7. Two manager-level moves are worth taking before any of them is cut:

1. **Home the definition layer as one definition-wave order.** Outside the `XMult` block and the
   `Compat` shim the whole remainder's definition layer is **277 absent declarations over 19 pin
   modules**, and it is bottom-heavy: `JacobianH1Autoduality` 39, `FrobeniusModL` 33, `QAdicPlaceMod`
   33, `NormResidueCharacter` 30, `PeriodLattice` 27, `EichlerShimura` 26,
   `FunctionFieldWeilPairingDivisorial` 24, `ReduceAt` 23, then twelve modules at ≤ 9. One order on
   those turns every "def gate" column of §2 to zero except G7/G9's `XMult` and G10's `Compat`.
2. **Decide §5 once**, because two of G4's twelve rows (and, through them, G3 and the head) cannot be
   transcribed either way until it is decided.

## 8. What the instruments do not see

1. **Leaves.** `--ready` drops graph leaves. Two of the six ready rows are leaves
   (`NumberField.exists_continuousOn_exp_eq_rayClassLSeries` 684 and
   `ncard_primesOver_eq_finrank_…` 233), and the leaf block also carries the two
   `TateCurve.point_mul_…` rows, which have no unported premise but are gated on the definition side
   (§4). Always pair `--ready` with `--include-leaves`.
2. **The `Definitions` closure is module-granular, and it over-counts.** A row inherits every absent
   declaration of every `Def_*` module its proof imports. Two measured consequences: `AbelJacobiCard`
   is *one* absent declaration that sits in the closure of 63 of the 89 rows (35,160 silo) because
   `Def_AlgebraicCurve_DivisorClassGroup` imports it; and the recurring 6–8 in G6 is the deferred tail
   of one module, not a per-row need. Read the `absent` column as "declarations to home", never as
   "declarations this row needs".
3. **`frontier.py`'s name tier cannot see `class`.** Its own `DECL_RE` covers
   `def|theorem|lemma|abbrev|structure|instance` and omits `class`/`inductive`/`opaque`/`axiom`
   (`port_graph.py`'s regex is the fuller one). This does not move a *node* — a node's port copy is a
   theorem — but it made this note's first statability pass report 6 rows "not statable" for
   `IsCurveOver`/`HasPrincipalDivisors`, both of which are ported classes. The statability reading in
   §6 uses `port_graph.DECL_RE`.
4. **API drift is not measured here.** The pin is Lean `v4.33.1` / mathlib `db584cd6`; the port is
   `v4.34.0`. G10's `Def_Compat_Mathlib430` (23 of 44 declarations absent) is the pin's own vendored
   4.30 block, and a row whose proof opens on it may need a port-side spelling rather than a port of
   the module. The checklist is [../TOPIC-mathlib-drift.md](../TOPIC-mathlib-drift.md), and it is
   re-read per row, not per set.
5. **Silo is not content.** `silo_lines` is the raw `S_` line total of a row's whole demand; the
   scoping note's measured raw → net gap was 18 % on SET 3 and larger where a set reuses a promoted
   engine. The 89 rows / 49,487 silo here are a ceiling on the work and a ranking key, not a budget:
   several rows in G6 are already priced at "51 silo over a 1,236-line ported engine"
   (`exists_transcendental_and_reductionInputs…`), and the opposite error is just as available.
6. **A row's silo can hide a rewrite.** The row that is 51 silo of statement on a 1,236-line ported
   engine is cheap; the row that is 283 silo *citing a pruned premise* is not, whatever its size
   (§5). `--ready` now withholds such rows (`ready_rank.withheld`, 6 here) — quote that block next to
   the shelf.
7. **The name tier is namespace-blind, so a twin in another namespace reads as ported.** `frontier.py`
   resolves a premise by *last name*; `CuspForm.exists_basis_gamma1_qCoeff_mem_range_ratCast` (ported,
   `ModularForms/WeightOne/Gamma1IntegralBasis.lean`) therefore satisfies
   `ModularForm.exists_basis_gamma1_qCoeff_mem_range_ratCast` (unported) — and the cuspidal statement is
   *strictly narrower*, so it does not discharge it. The pin keeps a **parallel `ModularForm` column**
   of six nodes / 3,778 lines behind that one premise, and it is invisible in `--ready`, in `needed`, in
   `--port` and in the shelf's silo: G8 read as "six small rows, no gate" for three sets. The only
   instrument that sees it is `tmp/af11*/premcheck.py`'s statement comparison, and only if it is run.
   So: **run `premcheck` on a cluster's premises before pricing it, not only on a single row's**, and
   read a `SHADOW` line as "a twin exists; the twin is not the theorem".

   **What "twin" means here, precisely**: the two columns are the *same proof scheme over two different
   carriers*, not one theorem twice. `CuspForm (Γ₁ N) k` is a submodule of
   `ModularForm (Γ₁ N) k`, and the two rows are `∃ b : Basis (Fin n) ℂ (CuspForm …), …` versus
   `∃ b : Basis (Fin n) ℂ (ModularForm …), …`: a basis of the subspace versus a basis of the space.
   Neither follows from the other without `M_k = S_k ⊕ E_k`, which mathlib does not have and the pin
   does not use — it proves the scheme twice instead (the port's `mem_span_ratForms` pair differs by
   the carrier and nothing else). So porting both is porting **two theorems**, and the rule "math is
   ported once" bites on the **engine**: the shared `WLightS11` prelude (`Idx`, `vm`, `cw`, `gen`,
   `Tw`, `𝕄`, `fricke_eq`, `sigmaTransport`) is written once, publicly, and both columns import it.
   The duplicate *proof text* of the two columns is the pin's design, not a port choice; a generic
   `Submodule`-parameterized version of the `mem_span_ratForms`/`main` blocks is possible in principle
   and is not worth it now (different consumers, and a large interface to invent); it is measured and
   recorded as **R1 of [../TOPIC-dedup-refactoring.md](../TOPIC-dedup-refactoring.md) §11**, whose
   trigger is a third carrier of the same scheme. The same check is what
   found `FrobeniusDensity.tailSum_le` (branch B) — there the port's twin is `private` and its
   statement differs only in binders, so the row is a `private` re-derivation, not a node.

8. **The graph is definition-blind.** A theorem node reached only through a `Definitions` import has
   no citation edge from the target, so it is not in the cone at all — `needed` cannot count it, the
   avoided set does not carry it, and `--port` on its consumer cannot forecast it. Measured
   consequence: the 17 nodes / 22,049 lines behind G7/G9's `XMult` rows (§4a), and the fact that two
   of them read as graph leaves with zero premises. A row can be `needed = 1` *and* stand on an
   unported 20,000-line body; the `Definitions` closure is the only instrument that sees it, and it
   is the one this note reads the gate from (§8.2).

## 9. Reproducing this note

```bash
cd tools/deps
# 0. the four numbers
python3 frontier.py --ds --ready --include-leaves --rank-by silo --top 0
python3 frontier.py --ds --list --top 0 --json | python3 -c 'import json,sys; d=json.load(sys.stdin); print(d["needed"]["nodes"], d["needed"]["lines"]); print("\n".join(d["needed"]["names"]))'
python3 frontier.py --target DeligneSerre.exists_galoisRep_of_weightOne_qCoeff_hecke_eigen --include-leaves --top 0
python3 ds_prunable.py                       # R_DS and its payout
# 1-2. the gaps: group the list by these prefixes, then read each row's premises with
python3 frontier.py --target <row> --one-hop --top 0
# 4. the definition gate: for one row, the pin Definitions modules its statement/proof name
python3 explore.py <row> --full              # statement, premises, and the Def_ modules it uses
# 5. the node gate the graph cannot see (§8.8): premise by *statement*, not by last name
cd ../lean && python3 tmp/af11*/premcheck.py <row> [<row> …]   # ported / SHADOW / PRIVATE-ONLY / MISSING
```

`premcheck` is the only instrument that separates a ported premise from a *twin in another namespace*
(§8.8) and from a `private` copy that cannot be imported; its `SHADOW`/`PRIVATE-ONLY` lines are the
gates this note's §2 table now carries. Run it per **cluster**, not per row.

The grouping of §2 is a reading of `sd`/`pd` (the docs shard's statement/proof definition modules)
plus the row's name; it is a first cut, and a reviewer who disagrees with it is the authority. What
is **not** in this note: the net line count of each gap (it needs `port_advise` per set), the module
homes for G6's 30 rows (the import-direction rule of the scoping note §4 decides them per order), and
any cut of the prunable set — §5 states the decision, it does not take it.

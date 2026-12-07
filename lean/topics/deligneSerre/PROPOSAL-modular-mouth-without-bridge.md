# The modular mouth without the bridge: proposal and evidence

**Status: proposal + interface analysis, 2026-12-03; closed 2026-12-07.** This note proposes replacing the
reserve's `Path`-facing bridge (`SegmentCompatible`, `Φ`, `LatticeIdentified`) by the pin's own route to
the modular mouth, and records the evidence, the cost, and the one construction that survives from the
bridge side.

**Outcome.** The proposal was taken, and the mouth is landed: `ModularCurve/Period/AbelJacobiMap.lean`
(`sorry`-free, axioms `[propext, Classical.choice, Quot.sound]`, no `Reserve.AbelJacobi.Uniformization`
in its cone) proves the assembly of `Pic⁰(X_H) ≅ Dual ⧸ Λ` with Abel's theorem at `X_H` in the two
directions kept as hypotheses, together with the `ℓ`-Hecke row on divisors. The `Path`-facing bridge is
not needed by it: it is retired in place (`Reserve/AbelJacobi/Bridge.lean` and its two dependants, kept as
the record with their headers saying so), and `Reserve/AbelJacobi/Mouth.lean` — the `Path`-free layer this
note proposed — is superseded by the tree module, its mathematics being contained in it. What the mouth still lacks is the two directions of Abel at `X_H`; the plan
for those, and for the D–S rows that consume them, is
[PLAN-AJ-consumers.md](../aj/PLAN-consumers.md). It refines §0 of [TOPIC-modular-period-bridge.md](TOPIC-modular-period-bridge.md), which reads the
remaining work as a value-level uniformization dictionary at `Γ_H`; the finding here is that the pin
never needs that dictionary for the mouth, so the obligation is removable rather than closable.

Companions: [WORKORDER-AJ1-uniformization-closeout.md](WORKORDER-AJ1-uniformization-closeout.md) §2,
`Reserve/AbelJacobi/Interface.lean` §§9–10, `Reserve/AbelJacobi/Uniformization.lean` §6. Pin
`anthropics/fermats-last-theorem@aa2d8b3`.

**Update, 2026-12-03: the mouth is closed and ported.** The `Path`-free assembly of §3 now exists in
the tree, proved from `(C₀)`/`(C₁)` as explicit hypotheses and from nothing else. §7 records what
closed, the exact shape of the one open row, and the consequences for §5.

**Update, 2026-12-06: the one open row is ported.**
`ComplexPlaceDictionaryOf.exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf`
is now [WORKORDER-MM1](WORKORDER-MM1-hecke-divisor-period-row.md) /
`FLTForHuman/ModularCurve/Period/HeckeAbelJacobi.lean` (359 lines, 21 declarations; checker
`21 ok / 0 mismatch / 0 missing / 0 own`, axioms `[propext, Classical.choice, Quot.sound]`).
Measured — and the estimate it replaces was widely off, because a pin-line count of the row's own
two modules (1,899) does not see its transitive cone. **The true cost was over 5,000 lines at the
time**: the `heckeDivHBar_single_pt` set ([SET-HDH](SET-HDH.md), 22 nodes / 5,008 raw lines / 16
modules) had to land first, and this row is its 367-line tail.

* the 684-line node is **two blocks**, and 25 of its 47 declarations (≈393 lines) were
  *already in the port, byte-identical*, as the public `ModularCurve.HeckePeriod` engine of
  `ModularCurve/Period/HeckeStability.lean` — `port_advise` lists them one by one, and none is
  restated;
* the divisor-level tail that was genuinely owed is **21 rows / 359 port lines**;
* the one row that is neither new nor importable-as-is is `sum_slash_heckeTFamilyH`: the pin
  declares it in **both** `S_` files (`S_…diamondStable:348` and `S_…heckeDivHBar…:356`), and
  the port had it once, `private`, in `HeckeStability.lean`. It is **promoted there** rather
  than copied — one home, at the pin's text, with the row registered `own:` in
  `spec/decl_markers.tsv` because the pin spells `CuspForm.gammaLift`/`CuspForm.unitOfPrimeNotDvd`
  where the port homes that block under `CohCarrier`;
* `Reserve/AbelJacobi/Mouth.lean`'s last `sorry` (`exists_mapDomain_heckeDivHBar`) is closed
  from it: the three abbreviations the mouth works in are the pin's terms up to definitional
  equality (`periodSum` is the pin's `aj`, `segAt τ` is `periodAlongOf Γ I τ`, `ΛH` is
  `periodLatticeOf Γ_H(M)`), so the proof is four lines. `#print axioms` on it is now
  `[propext, Classical.choice, Quot.sound]` — it had `sorryAx`;
* `Interface.lean`'s disposition for the pin row moves `.route` → `.stated`, and the note
  "a decision rather than a derivation" is retracted in place: the pin derives the
  identification of `heckeDivHBar` with the Hecke correspondence (the coset computation), and
  no `Path`, `FirstKind` or `periodLattice (XH)` occurs in its proof.

One cost worth recording: the pin carries `synthInstance.maxHeartbeats 1600000` and
`maxHeartbeats 3200000` on `isCurveOver_xH`. Neither is transcribed — the row's real problem was
*not* hearts but instance search (`Algebra.IsAlgebraic` on the adjoin), fixed by binding the
witness (`haveI := Algebra.IsAlgebraic.of_finite _ _`), and the module is silent at the port's
200 000 cap.

## 0. The proposal

Three claims, each with its evidence below.

1. **`Φ` does not exist.** The only cusp-form/differential dictionary in the tree is the `X₁` one, in
   tensor form over `ℚ̄`, and it cannot be transported to `Γ_H`/`ℂ` by any lemma in the tree (§1). But
   a cheap `q`-expansion construction exists (§6), so this is a gap of a few hundred lines, not an
   analytic one.
2. **`LatticeIdentified` cannot be proved from `q`-expansions.** It compares a path-defined lattice
   (`periodLattice (XH M H)`) with a deck-group-defined one (`ΛH`); `q`-expansions see neither `π₁(X_H)`
   nor `Path`. By `latticeIdentified_iff` it is the projected-segment identity in one statement (§2).
   Keeping it keeps the analysis.
3. **Neither `Φ` nor `LatticeIdentified` is needed for the consumers.** The pin's mouth is
   `abelJacobi : Pic0 ℂ 𝔽 →+ (Dual ℂ (CuspForm Γ_H 2) ⧸ periodLatticeOf Γ_H)`, built from the place
   dictionary plus the segment functional, with no `Path`, `FirstKind`, `regularDifferentials` or
   `periodLattice (XH)` in its proof (§3). The port already states that theorem in this form, and
   already has every lattice-stability and dictionary piece it needs (§4).

The proposal: delete the `Path`-facing bridge, port the pin's `abelJacobi` assembly, and use the pin's
divisor-level operator compatibility in place of `Φ`/`LatticeIdentified` (§5). Build `Φ` separately
only for `FirstKind`-valued statements (§6).

## 1. `Φ` : what exists, and why it is the wrong shape

The only theorem of the required kind is

`ModularCurve.exists_linearEquiv_tensor_regularDifferentials_x1FunctionFieldBar_cuspForm`
(`FLTForHuman/ModularCurve/X1/RegularDifferentialsCuspForm.lean:404`):

```
∃ e : ℂ ⊗[AlgebraicClosure ℚ] ↥(regularDifferentials (AlgebraicClosure ℚ) (x1FunctionFieldBar M))
      ≃ₗ[ℂ] CuspForm (CongruenceSubgroup.Gamma1 M) 2,
  ∀ ω, coeffMap ι₀ (diffQExp (ω : Ω)) = ofPowerSeries (qExpansion 1 (e (1 ⊗ₜ ω)))
```

Three mismatches with `DictEquiv M H = SH M H ≃ₗ[ℂ] FirstKind (XH M H)`:

1. **level** — `Γ₁ M`, not `Γ_H M H` (and `Γ_H ⊥ = Γ₁`, `Γ_H ⊤ = Γ₀`, so `Γ_H` is a strict
   intermediate family);
2. **field** — `x1FunctionFieldBar M`, not `XH M H = ↥(laurentBaseChange ℂ (xHFunctionField M H))`;
3. **shape** — `ℂ ⊗[ℚ̄] Ω[x1FunctionFieldBar⁄ℚ̄]`, not `Ω[XH⁄ℂ]`. The base-change identification
   `ℂ ⊗[ℚ̄] Ω[F̄⁄ℚ̄] ≅ Ω[F̄ ⊗ ℂ⁄ℂ]` for regular differentials is **not** in the tree.

What is present at the right generality, so that an `X_H` copy can be built:

| piece | where |
|---|---|
| `diffQExp : Ω[F⁄L] →ₗ[F] LaurentSeries L` for any `F : IntermediateField L (LaurentSeries L)` | `ModularCurve/Defs/HeckeDifferential.lean:156` |
| injectivity of `diffQExp` on `x1FunctionFieldBar` | `X1/Structure.lean:121` |
| cusp form from a differential, and conversely, with the `q`-expansion law | `X1/IntegralityDifferential.lean:629`, `X1/GenusBound.lean:1344`, `QExpansionDifferentialLift.lean:622` |
| Hecke/diamond differential–`q`-expansion compatibility | `X1/HeckeCorrespondence.lean:114,140,702`, `X1/DiamondCorrespondence.lean:758` |
| the Hecke algebra on `CuspForm (Γ_H) 2` (`T_ℓ`, `U_q`, diamond) | `ModularForms/Defs/GammaH.lean:434,487,395` |
| Hecke action on the modular period lattice (`Γ₀`) | `ModularCurve/Period/CuspHeckeRep.lean:158` |

## 2. `LatticeIdentified` is not a `q`-expansion statement

* `periodLattice (XH M H) = Submodule.span ℤ (Set.range fun γ : (Σ P, Path P P) => periodAlong γ.2)`
  — `AlgebraicCurve/AbelJacobi/Surface.lean:180`, with `periodAlong` (`:172`) the loop integral of a
  first-kind differential along a topological path on the curve.
* `ΛH M H = periodLatticeOf (Γ_H) = Submodule.span ℤ (Set.range (periodOf ·))` —
  `Reserve/AbelJacobi/Uniformization.lean:444`, `ModularForms/EichlerShimura/PeriodOf.lean:222`.

`LatticeIdentified Φ` (`Bridge.lean:97`) is the equality of these two ℤ-submodules of
`Dual ℂ (SH M H)`. Nothing on the left has `q`-expansion content: `Φ.dualMap` moves functionals, not
loop classes, so comparing `Φ.dualMap (periodLattice XH)` with `ΛH` requires matching loops on `X_H`
with deck elements of `Γ_H` — i.e. a place/path dictionary. This is not an artefact of the phrasing:
`latticeIdentified_iff` (`Bridge.lean:310`) with `map_periodLattice_le` (`Bridge.lean:295`, needs
`LoopPeriods`) and `latticeSurjective_of_segmentLoops` (`Bridge.lean:353`, needs
`SegmentPathsProjected`) shows the lattice identification is exactly the path-level dictionary
statement, projected.

Consequently `LatticeIdentified` is a genuinely smaller hypothesis than `SegmentCompatible` — one
lattice equality instead of a point-level comparison for every pair of places — but it is not a
`q`-expansion one, and it keeps one foot on the `Path` side.

## 3. The pin's mouth: the correspondence route, already `Path`-free

[`ModularCurve.exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf.lean)
(proof 817 lines) states

```
∃ v : Pic0 ℂ ↥(laurentBaseChange ℂ (xHFunctionField M H))
      →+ (Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2) ⧸ periodLatticeOf (GammaH M H)),
  Bijective v ∧ heckeT-clause ∧ heckeU-clause ∧ diamond-clause ∧ conjugation-clause
```

with hypotheses `hinC` (`HeckeInputsHAlong` for every prime) and **four `ΛH`-stability clauses** — all
four statements about `periodLatticeOf` alone, none about the curve.

That no curve topology enters is a grep fact about the proof: all occurrences of `Path` are
`ModularCurve.segmentPath` (the geodesic in `ℍ`), and there is no occurrence of `pathIntegral`,
`FirstKind`, `regularDifferentials` or `periodLattice (XH)`.

The proof skeleton, with line numbers in
[`P2M/Sol/S_…xH_quotient_periodLatticeOf.lean`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf.lean):

1. `aj : (ℍ →₀ ℤ) →+ Dual ℂ (CuspForm Γ 2)`, `aj c = Σ n • periodAlongOf Γ I τ` (`:197`);
2. `aj_mapDomain_smul_apply` (`:225`): for `Σ c = 0`, `aj (mapDomain (γ • ·) c) f = aj c (f ∣[2] γ)` —
   the modular-symbol identity that replaces every operator computation;
3. `exists_pt_eq` (`:291`): every place with `j_H` integral is `D.pt τ`;
4. `exists_finset_cusps` (`:300`) + `exists_forall_ord_eq` ⟹ `exists_decomp` (`:310`):
   `E = ord x + mapDomain D.pt c`;
5. `ajClass` (`:415`) descends to `Pic0` by `QuotientAddGroup.lift` (`:461`);
6. injectivity from `(C₁)`, surjectivity from `addSubgroupClosure_range_periodAlongOf_eq_top`;
7. the Hecke clause from [`exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf`](https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf.lean):
   for degree-zero `c` there is `c'` with `mapDomain D.pt c' = heckeDivHBar (mapDomain D.pt c)`, whose
   segment functional differs from `heckeTLinH.dualMap` (or `heckeULinH.dualMap`) of that of `c` by an
   element of `ΛH` — stated entirely in cusp-form/`ΛH` vocabulary.

Two consequences worth recording. First, the quotient is `Dual(SH) ⧸ ΛH` from the outset: the quotient
`Dual(SH) ⧸ Φ.dualMap (periodLattice)` never appears, so there is nothing to rewrite. Second,
`abelJacobi_correspondence` (`Uniformization.lean:373`) is **not** used here — the operator clause is
proved on the divisor level in cusp-form coordinates, so `FirstKind (XH)` and `periodLattice (XH)` never
appear. That row stays owed only for the generic consumer (cotangent faithfulness).

## 4. What the port already has

| pin input | port status |
|---|---|
| the whole mouth, `Path`-free statement | **stated**, `Uniformization.lean:588` (`exists_equivariant_pic0_quotient_periodLatticeOf`) |
| `exists_pt_eq_of_mem` | **ported**, `ModularCurve/ComplexPlaceDictionaryPoint.lean:449` |
| `Place.exists_forall_ord_eq` | **ported**, `AlgebraicCurve/Place/Approximation.lean:319` |
| `addSubgroupClosure_range_periodAlongOf_eq_top` | **ported**, `ModularCurve/Period/PeriodLatticeSpan.lean:256` |
| `heckeOperatorHAlong` (= `Pic0.correspondence` of the `Γ_H` Hecke pair) + `HeckeInputsHAlong` | **ported**, `ModularCurve/XH/HeckeOperator.lean:200,190` |
| `heckeTLinH`, `heckeULinH`, `diamondLinH` | **ported**, `ModularForms/Defs/GammaH.lean:487,434,395` |
| `hstT`, `hstU`, `hstD` (lattice stability) | **proved**, `ModularCurve/Period/HeckeStability.lean:562` (`periodLatticeOf_gammaH_heckeDiamondStable`, 0 `sorry`) |
| `hstC` (conjugation stability) | **proved**, `Reserve/AbelJacobi/CriterionAtXH.lean:242` |
| `(C₀)`, `(C₁)` at `X_H` | **owed**, `Uniformization.lean:459,475,487,499` (the `ℍ` engine, `sorry`); the new mouth module consumes them as explicit hypotheses |
| `exists_mapDomain_eq_heckeDivHBar_…` | **owed**, `Interface.lean:418` (`.route`); the pin splits it into two modules, 1,215 + 684 lines — see §7 |
| the `abelJacobi` assembly (`exists_decomp` … `QuotientGroup.lift`) | **proved and ported**, see §7 |

Note that `Uniformization.lean:588` silently drops the pin's four stability hypotheses. That is now
legitimate, because `HeckeStability.lean` and `CriterionAtXH.lean:242` are real; had they not been, the
row would have been an overclaim. Any port of the mouth should keep the four clauses as the pin states
them, and discharge them from those two modules.

## 5. The proposal

**Decision 2026-12-07: retire in place, do not delete.** The three modules below and §7 of
`Uniformization.lean` stay in `Reserve/AbelJacobi/` — they are mathematics that a later consumer of both
spellings may want — with their headers marked retired, and no live route uses them. The list is what is
*out*, not what is to be removed:

* `Reserve/AbelJacobi/Bridge.lean` — all of it: the `SegmentCompatible` plumbing,
  `ChosenPathComparison`, `LoopPeriods`, `LatticeIdentified`, `SegmentPathsProjected`,
  `SegmentLoopsRealize`, `PlacePathOfSegments`, `ChartsReadSegments`, `ReadDifferentialNormalized`,
  `ExactBridge`, `abelJacobi_mapDomain_eq`;
* `Reserve/AbelJacobi/CriterionAtXH.lean` rows 1–4 (keep
  `mem_periodLatticeOf_of_forall_eq_neg_conj`, which is `hstC`);
* `Uniformization.lean` §7-bridge (`SegmentCompatible`, `exists_segmentCompatible_dual_map_periodLattice_eq`).

Replace by the pin's route: the `abelJacobi` assembly, `(C₀)` and `(C₁)` from the `ℍ` engine, and the
Hecke divisor compatibility. The statements `abelJacobi_mem_periodLatticeOf_of_isPrincipal`,
`isPrincipal_of_periodAlongOf_mem_periodLatticeOf`, `nonempty_pic0_equiv_quotient_periodLatticeOf`
(`CriterionAtXH.lean:134,146,189`) keep their exact shape and their consumers, but their proofs no
longer go through `Path`.

What remains owed, honestly:

1. generic (`Interface` §§2, 3, 7): `(C₀)`, `(C₁)`, `(C₂)`, `(U)` for an arbitrary curve — where the
   analysis and `Path` still legitimately live; unchanged;
2. generic `abelJacobi_correspondence` — for cotangent faithfulness only;
3. `(C₀)`, `(C₁)` at `X_H` — the `ℍ` engine (third-kind form, exponentiation, multiplier, GAGA);
4. the Hecke divisor compatibility row;
5. the `abelJacobi` assembly.

Nothing on this list needs a Riemann surface, a cell dissection, or a place-path dictionary with
charts. The `Path` vocabulary is not *wrong*; it is on the other side of the wall, and the modular mouth
never crosses it.

## 6. The `q`-expansion construction of `Φ` (kept for `FirstKind`-valued statements)

`XH M H` is built from `q`-expansions, so a dictionary into `FirstKind (XH M H)` needs no GAGA: choose
non-constant `t ∈ XH M H`, and set `Φ f = (f / (dt/dτ)) · dt`. Two refinements make this cheap.

**No dimension count is needed.** `Ω[XH⁄ℂ]` is one-dimensional over `XH` with generator any nonzero
differential: `RegularDifferentialsFinrank.exists_smul_eq`
(`AlgebraicCurve/Canonical/RegularDifferentialsFinrank.lean:51`, proved), in unique form
`KaehlerDifferential.exists_unique_smul_D_of_transcendental` (already used this way at
`X1/GenusBound.lean:1370`). So `κ : XH →ₗ Ω[XH⁄ℂ]`, `g ↦ g • Dt`, is a linear equivalence for `Dt ≠ 0`,
and the port's own shape is `lSpaceCanonicalEquivRegular` (`:94`):
`LSpace (canonicalDivisorOf Dt) ≃ₗ regularDifferentials`, `h ↦ h • Dt`. Hence `Φ` is that equivalence
composed with

```
Ψ : SH M H ≃ₗ LSpace (canonicalDivisorOf (D t)),   f ↦ f / (dt/dτ),
```

and `Ψ` is the entire content. In particular no `finrank (FirstKind) = genus`, no `finrank SH = genus`
(that equality is not in the tree) and no Riemann–Roch is used.

**`f / (dt/dτ)` really is in `XH`, by weight bookkeeping.** `xHFunctionFieldC` is
`IntermediateField.adjoin K (intFormRatiosC K Γ_H)`, and `intFormRatiosC` (`X1/Defs.lean:91`) consists of
ratios of integral `q`-expansions of forms **of a common weight** — so the field contains exactly the
weight-0 elements, and the bookkeeping is the point:

* take `t = A/B` with `A`, `B` forms of common weight `k` and integral `q`-expansions (e.g. `j`);
* `q dt/dq = (qA'B − A qB') / B²` with `' = q d/dq = qEuler`, and `qA'B − A qB' = θ(A)B − Aθ(B)` is a
  holomorphic form of weight `2k+2` (the Serre-derivative `E₂` terms cancel — the first Rankin–Cohen
  bracket), so its `q`-expansion is integral;
* hence `dt/dτ ∈ XH` is the ratio `[A,B] / B²`, of weights `2k+2` and `2k`;
* then `f / (dt/dτ) = f·B² / [A,B]`, whose numerator `f·B²` has weight `2+2k`, **equal** to the
  denominator's `2k+2`. That is a legal `intFormRatiosC` element.

The degenerate case is `[A,B] = 0`, i.e. `t` constant. `[A,B]` may be only meromorphic at the cusps,
which is fixed by multiplying through with `Δ^N` (weights `2+2k+12N` and `2k+2+12N`, still equal, and
`Δ` kills the cuspidal poles). The operator is already available: `qEuler` is a derivation on
`LaurentSeries` (`ModularCurve/Defs/HeckeDifferential.lean:71`).

**The precedent is in the tree.** Both directions of `Ψ` are proved at `Γ₁` by this pattern, and the
analytic-to-algebraic step is already at `Γ_H` generality:

* regular + matching `q`-expansion ⟹ a cusp form's differential:
  `mem_regularDifferentials_x1FunctionFieldBar_of_coeffMap_diffQExp_eq_qExpansion`
  (`X1/GenusBound.lean:1344`);
* a regular differential's `q`-expansion is a weight-two cusp form's:
  `exists_cuspForm_coeffMap_diffQExp_x1FunctionFieldBar_eq_qExpansion_of_mem_regularDifferentials`
  (`X1/IntegralityDifferential.lean:629`);
* **correction, 2026-12-06.** This line used to cite
  `isIntegral_and_isIntegral_of_smul_D_mem_regularDifferentials_qExpFunctionFieldC`
  (`X1/IntegralityDifferential.lean:282`) as "the analytic-to-algebraic criterion at `Γ_H`
  generality". It is not a regularity criterion: its conclusion is that
  `x ^ 6 · j ^ 4 · (j - 1728) ^ 3` and `x ^ (2ψ) · j ^ (ψ+1) · (j - 1728) ^ ψ` are integral over
  `ℚ[j]` and `ℚ[j⁻¹]`, i.e. it is a **pole-bound/integrality** result. The regularity step below
  has to come from somewhere else.

So the `X_H` dictionary is "generalize two `Γ₁` lemmas to `Γ_H`" — a few hundred mechanical lines.

**Why it still does not shorten the mouth.** Given `Φ`, `Φ (T_ℓ f) = C_ℓ.onFirstKind (Φ f)` is cheap
(`diffQExp` injectivity; `diffQExp (g • Dt) = g · qEuler t`; `diffQExp_pullbackAlong`,
`X1/HeckeCorrespondence.lean:114`; the `T_ℓ`/`U_q`/diamond `q`-expansion). But the mouth then needs

1. `LatticeIdentified`, which by §2 is the projected-segment identity in one statement, and
2. generic `abelJacobi_correspondence` (`Uniformization.lean:373`, `sorry`; the pin's ball-local period
   deformation, ~3,000 pin lines across four rows),

whereas the pin's mouth proves the same operator clause at `X_H` in `q`-expansion coordinates, in two
modules (1,215 + 684 lines, neither mentioning `Path` — §7). So: build `Φ` for the `onFirstKind` side,
where it is the cheapest possible dictionary; keep the Tate-module pairing on the pin's route, where it
wants `Dual(SH) ⧸ ΛH` directly.

## 7. Progress: the mouth closes

The `Path`-free assembly of §3 was test-closed as a scaffold and then ported, so the central claim of
this note is no longer an argument about what the pin must be doing: the mouth exists in the tree,
proved, as `Reserve/AbelJacobi/Mouth.lean` (module `Reserve.AbelJacobi.Mouth`, namespace
`AbelJacobi.Mouth`, 20 declarations). **Update 2026-12-07.** The mouth is now in the tree as `ModularCurve/Period/AbelJacobiMap.lean`
(`sorry`-free, axioms clean, no `Path`, no bridge, no `Reserve` import), and it *is* consumed: it is the
`(U)`-at-`X_H` row of the pin's capstone. §5's retirement decision has been taken the way §5 asked for it,
except that the modules stay in `Reserve/` marked retired rather than deleted, and `Reserve/AbelJacobi/Mouth.lean`
is superseded by the tree module (its mathematics is contained in it). What the mouth still assumes is
exactly `(C₀)` and `(C₁)` at `X_H`; the plan for those and for the D–S rows that need them is
[PLAN-consumers-clearance](PLAN-consumers-clearance.md).

**Closed, `sorry`-free, from `(C₀)`/`(C₁)` as explicit hypotheses and from nothing else.** The
module imports `Uniformization` only — no `Bridge`, no `CriterionAtXH`, no `FirstKind`, no
`SegmentCompatible`, no `LatticeIdentified`, no `Path`. What it proves is the whole assembly below the
two Abel inputs: the `j`-coordinate; the finite cusp set; the decomposition `E = div x + mapDomain pt c`
for an arbitrary divisor `E`; the degree formula `deg (mapDomain pt c) = Σ c`; the well-definedness of
the divisor class modulo `ΛH` (from `(C₀)`, via `ord (x/y)`); and the bijection

`Pic⁰(X_H(M)) ≅ Dual(SH) ⧸ ΛH`,

with injectivity from `(C₁)` and surjectivity from `addSubgroupClosure_range_periodAlongOf_eq_top`
together with `segAt I = 0` to kill the degree. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

Three inputs the port did not have, all now supplied rather than assumed, and all consequences of the
`j`-generator (`j = E₄³/Δ` is a ratio of integral `q`-expansions of common weight twelve):

* `HasPrincipalDivisors ℂ (XH M H)`, from curve structure at the transcendental generator;
* `deg = 1` at every place of `X_H`;
* "a divisor supported off the cusps is a `mapDomain pt c`" — the divisor-level converse of
  `exists_pt_eq_of_mem`.

**The one open row, in the shape it actually has.** The operator row does not fail for the reason a
first attempt suggests. The attempt reduces it to "the Hecke correspondence `β_* α^*` keeps a divisor
supported off the cusps off the cusps", which reads as a geometric input about the tower
`X_H(M·ℓ) → X_H(M)`. It is not: the pin proves a stronger, constructive statement, in its own module,

* `ComplexPlaceDictionaryOf.heckeDivHBar_single_pt`: the Hecke divisor of a point is an explicit finite
  sum of points,
  `Σ_{j<ℓ} single (pt (heckeMatrix ℓ j • τ)) + single (pt ((ρ · heckeDiagMatrix ℓ) • τ))`,

so the coefficient family `c'` is exhibited and the support condition has nothing left to prove. That
module is 1,215 pin lines and contains no `Path` token at all. The remaining piece — the period
identity `periodSum c' − T_ℓ^∨ (periodSum c) ∈ ΛH` — is the pin's
`exists_mapDomain_eq_heckeDivHBar_…` (684 lines), whose only `Path` matches are `segmentPath`, the
geodesic in `ℍ`; and its analytic engine (`IsPrimitive`, the segment functional, `dualMap_period_eq`,
`dualMap_period_mem`) the port already holds `sorry`-free as the `private` block of
`ModularCurve/Period/HeckeStability.lean`, which is where `periodLatticeOf_gammaH_heckeDiamondStable`
comes from.

So the residual work is a port of a proved coset computation plus a thin assembly. Upper bound: the
pin's 1,899 lines. Lower bound: the few hundred that the port's existing `heckeMatrix`,
`card_stabilizer`, `heckeTFamilyH` and `cocycle_inf` may already cover. It is a porting job with a
blueprint, not an open question in mathematics.

**Correction, 2026-12-06 — those two numbers are not a cost.** 1,899 is the *pin-line count of the
two modules*, which ignores the transitive cone: closing this row actually took over 5,000 lines,
because the prerequisites had to land first (the `heckeDivHBar_single_pt` set, 22 nodes / 5,008 raw
lines, [SET-HDH](SET-HDH.md)) and only then the 367-line tail. Read the update at the top of this
file for the measured split; the lesson is the one the porting playbook states as its cost model —
expense is the route's distance, and a pin-line count of the row itself does not see it.

**Consequences for §5.** Point 5 of the owed list is done, and point 4 is the row just described. Point
3 is sharper than it reads: `CriterionAtXH` currently proves `(C₀)` and `(C₁)` *through the bridge*, so
retiring the bridge means re-proving those two rows from the `ℍ` engine of `Uniformization.lean` §6 —
they cannot simply be re-plumbed, and the new module deliberately takes them as hypotheses so that the
dependency is visible.

**One correction to a companion ledger.** `Interface.lean:418–430` calls the identification of
`heckeDivHBar` with the Hecke correspondence "a decision rather than a derivation". The pin derives the
compatibility; what is a decision is which correspondence carries the name Hecke. The `.route`
disposition remains right, but its reason should be the coset computation, not a choice.

**What was not done, and remains §6.** No `Φ` was built; the `q`-expansion construction of §6 is still
the deferred route for `FirstKind`-valued statements, and the test run settled nothing about it beyond
what §6 already argues.

## 8. The remaining scope — and a correction to §6

**Scope, revised 2026-12-07.** What the mouth still assumes is exactly `(C₀)` and `(C₁)` at `X_H`.

*Superseded:* the 2026-12-06 scope closed them once at an arbitrary curve and transported them through the
`Γ_H` dictionary. That transport *is* the bridge, and it is out. The two are therefore proved directly in
the modular vocabulary, from the pin's `ℍ` engine, and the ℍ side of that engine is already in the tree
(the residue theorem, the third kind, the normalisation, the fibre-sum constancy node). Rows 313 and 133 of
[PLAN-consumers-clearance](PLAN-consumers-clearance.md) are the work; §6's `Φ` is not needed for it. Measured: the B-side criterion is **11 pin rows / 5 717 raw
lines** (of which the 677-line normalization is already in the port under the interface's basis-free
spelling), where the same two rows at `X_H` on A's side are **5 254 + 24 148**. A's engine therefore stays
deleted (AJ1 §3), and the only new construction is §6's `Φ`.

**§6's "why it still does not shorten the mouth" has one leg left, and it is now cheap.** The argument had
two: (1) the mouth would then need `LatticeIdentified`, and (2) it would need generic
`abelJacobi_correspondence`. Leg (2) was removed when MM1 landed — the Hecke clause is proved at divisor
level in cusp-form coordinates, and no `FirstKind` occurs in it. Leg (1) survives but changes character:
once `Φ` is built by the §6 construction, the dictionary carries *values*, so `pt` is continuous
(`(pt τ).evalAt x = realizeOf x τ` from the order law) and `LatticeIdentified`'s `ΛH ⊆ Φ.dualMap (periodLattice)` half is the
projected-segment identity, i.e. a computation in the ported path calculus. What §2 says is unreachable from
*q*-expansions alone is still unreachable; what it is reachable from is `Φ`.

The one risk, and the fallback, are priced in AJ2 §7: the reverse inclusion `periodLattice ⊆ Φ.dualMap (ΛH)` says
the deck group generates `H₁(X_H)`, and if it does not fall out of the port's place-dictionary theory the
fallback is A's `(C₀)` residue chain for that single row, at a measured 5 254 raw lines.

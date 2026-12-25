# TOPIC — the pure algebraic layer for `Γ₀(N)`, `ℙ¹(ℤ/N)`, and Dedekind ψ

**Status (2026-12-24): landed, with the Hermite follow-up and the second-wave
matrix-silo extractions completed.** The
Dedekind-ψ/coset algebra of
`ModularCurve/{Defs/ProjectiveLine,Defs/PrimCosetReps,Gamma0Index}.lean` lives
in the pure `FLTForHuman/Modular/Algebra/` layer. The Hermite normal form
machinery (`ModularCurve/RelIndex/Hermite.lean` and
`LinearAlgebra/Matrix/SpecialLinearGroupHermite.lean`) has also moved into that
layer. The old modules remain thin compatibility shims, so the historical public
names under `ModularCurve` still resolve.

The primitive-coset/projective-line bijection is now **constructive** (via the
Hermite normal form), not a cardinality transport. Consequently the old
`PrimCosetCount` / `divisorsAntidiagonal` proof has been eliminated, and
`ProjectiveLineCount.lean` has been folded back into `Gamma0Index.lean`; there
is no longer an import-cycle reason to keep the projective-line count in a
separate module.

Follow-up 4.2 (the left `SL₂`-action on `ProjectiveLine`, its equivariance with
the Borel/`Γ₀` quotient, transitivity, and the stabilizer identifications) has
also landed. The feasibility of using that action for the function-field
generation (`ffg`) argument is scoped separately in
[TOPIC-ffg-action-feasibility.md](TOPIC-ffg-action-feasibility.md).
The weight-2 versus `k ≠ 2` boundary and the consolidated `WeightTwo*`/`Hecke/`
shelf are tracked in
[TOPIC-weight-two-vs-other-weights.md](TOPIC-weight-two-vs-other-weights.md).

### Second wave (2026-12-24): the remaining 2 × 2 matrix silos

The next three shelf modules are now in place, and the old `ModularCurve`
modules that carried the proofs are thin importers/re-export shims:

* `Modular/Algebra/CongruenceFactorization.lean` — the `Γ₁(N)` / `Γ_H(N)`
  Bézout factorizations (`exists_isCoprime_add_mul`, `exists_delta`,
  `exists_mul_eq_of_mem_Gamma1`, `exists_mul_eq_of_mem_GammaH`,
  `relIndex_le_relIndex_infH`) that were the private `XHLDGroups` block of
  `ModularCurve/HeckeCompositum.lean`.  `exists_isCoprime_add_mul` is now
  derived from `SL2Lift.exists_coprime_residue`, so there is one prime-selection
  proof for the coprime-residue arithmetic.
* `Modular/Algebra/HeckeDoubleCosets.lean` — the diagonal-Hecke / diamond
  double-coset arithmetic: `heckeDiagMatrix_mul_eq`,
  `exists_sl2_heckeDiagMatrix_smul_eq`, the coprime lift
  `exists_coprime_lift` and `exists_gammas`, the `Γ_H` cocycle `cocycle`, and
  `conj_hyp_top`.
* `Modular/Algebra/CuspStabilizers.lean` — the pure `SL₂(ℤ)` cusp/coset and
  stabilizer calculations: the `Γ₀(ℓ)`-coset permutation
  `exists_perm_gamma0_cosetReps`, the doubled group `pm Γ = Γ ⊔ ⟨-1⟩` with its
  membership lemmas, finiteness of point stabilizers, `negOne`/`neg_one`-order,
  and the elliptic-point count `card_stabilizer_twoI` (`#stab(2i) = 2`).

The generic orbit-stabilizer engine itself stays in
`ModularCurve/OrbitStabilizer.lean` for now; moving it down into
`AlgebraicCurve` (so `ModularCurve` only instantiates it) is the next,
independent wave.

### Tier boundary (2026-12-24): pure algebra below the analytic/form layers

`Modular/Algebra/` is the **pure Tier-1 shelf**.  Every file in it imports only
Mathlib, `NumberTheory/` supplements, or other `Modular/Algebra/` files — never
`Modular.Analysis`, `Modular.Interface`, `ModularCurve`, `Hecke`, or
`ModularForms`.  Concretely, the Tier-1 files are:

```text
ProjectiveLine.lean  SL2Lift.lean  SpecialLinearGroupHermite.lean
Hermite.lean  BorelQuotient.lean  PrimCosetReps.lean  Gamma0Index.lean
Gamma0Units.lean  Gamma1Group.lean  GammaH.lean
CongruenceFactorization.lean  HeckeDoubleCosets.lean  CuspStabilizers.lean
HeckeMatrix.lean  BinaryForm.lean  CoeffCohomology.lean
```

`GammaH.lean` now imports `Gamma0Units.lean` directly (not `Diamond.lean`), and
`HeckeDoubleCosets.lean` uses the pure `HeckeMatrix.lean` rather than
`ModularForms/Defs/HeckeOperator.lean`.  This keeps the group/matrix foundation
importable by `Modular/Analysis`, `Modular/Interface`, `ModularCurve`, and
`ModularForms` without a cycle.

The modular-form/analytic algebra that previously sat in `Modular/Algebra/` has
moved up to its proper tier:

```text
FLTForHuman/Modular/Forms/
  CuspFormHecke.lean      (was Modular/Algebra/CuspFormHecke.lean)
  Diamond.lean            (was Modular/Algebra/Diamond.lean)
  LevelLowering.lean      (was Modular/Algebra/LevelLowering.lean)
FLTForHuman/Modular/Series/
  QExpCalculus.lean       (was Modular/Algebra/QExpCalculus.lean)
```

The Tier-1 files carry no holomorphic/slash/q-expansion imports; anything that
does depends on Mathlib modular forms or the project's analytic layers and
therefore belongs in `Modular/Forms/` or `Modular/Series/`, not in
`Modular/Algebra/`.

### Compatibility and spec-consumer policy

* Old paths under `ModularCurve/` and `ModularForms/` may stay as thin
  import/`export` shims while downstream builds catch up.  If a moved module has
  no consumers left, delete the old module instead of keeping a dead shim.
* `lean/spec/` consumer files are **not maintained** across these refactors.  If
  a change invalidates an affected spec consumer, delete that consumer file
  rather than updating it; spec consumers are audit artefacts, not library
  targets.  (No spec consumer was affected by the second wave: the old public
  names remain available through the shims.)
* When a module is genuinely dead (zero remaining importers) and is deleted,
  preserve its `spec-pin:` header lines in a header-only module under
  `lean/Reserve/` so the same port is not repeated by a future pass.  The
  Reserve stub carries provenance only, not proofs or declarations.

This file is the **public-API register** for the move and a distillation of the
main mathematical and structural ideas. It also records why the naive formula
`(a, b, d) ↦ ⟦(-b, a)⟧` is invalid, and how the Hermite construction replaces
it.

## 1. Module map and dependency direction

The dependency DAG stays one-way:

```text
NumberTheory/DedekindPsi.lean
            │
            ▼
FLTForHuman/Modular/Algebra/          (Tier 1: pure, imports no project
  ProjectiveLine.lean                  analysis / forms / ModularCurve)
  SL2Lift.lean
  SpecialLinearGroupHermite.lean
  Hermite.lean
  BorelQuotient.lean
  PrimCosetReps.lean
  Gamma0Index.lean
  Gamma0Units.lean
  Gamma1Group.lean
  GammaH.lean
  HeckeMatrix.lean
  CongruenceFactorization.lean
  HeckeDoubleCosets.lean
  CuspStabilizers.lean
            │
            ├──────────────────────────────┐
            ▼                              ▼
FLTForHuman/Modular/Forms/       FLTForHuman/Modular/Series/
  CuspFormHecke.lean               QExpCalculus.lean
  Diamond.lean
  LevelLowering.lean
            │
            ▼
FLTForHuman/ModularCurve/
  Defs/ProjectiveLine.lean      (export shim)
  Defs/PrimCosetReps.lean       (export shim + cosetConj/cosetTwoVarPoly)
  Gamma0Index.lean              (export shim)
  RelIndex/Hermite.lean         (export shim)
  XH/DiamondLiftPrelude.lean    (import shim for the double-coset lemmas)
  XH/DiamondLift.lean           (import shim for `cocycle`)
  X1/QExpandStretch.lean        (import shim for `heckeDiagMatrix_mul_eq`)
  HeckeCompositum.lean          (imports the factorization/double-coset shelf)
  Analytic/Gamma0Cosets.lean    (import shim + `Δ`-ratio analytic lemma)
  RamificationEqCardStabilizer.lean (imports the stabilizer shelf)
            │
            ▼
  the rest of ModularCurve (geometry, function fields, modular equations, …)
```

The new Tier-1 `Modular/Algebra` files import **nothing** from
`ModularForms`, `Modular.Analysis`, `Modular.Interface`, `ModularCurve`, or
`Hecke`.  The old `ModularCurve` files import the new ones and re-export
declarations with `export` (or, for the Hermite modules, keep the root `Matrix` /
old `ModularCurve.RelIndex` names available through a wrapper import).  The
`Modular.Algebra` namespace is new; the `ModularCurve` aliases preserve every
existing downstream signature.

Why this split matters: while `Modular/Algebra/*` is being edited, none of the
geometric or function-field `.olean`s are invalidated. Only the small algebraic
targets and (when a compatibility wrapper changes) their direct importers rebuild.

### Why one count is now enough

`PrimCosetReps.lean` sits purely in the `Equiv` layer alongside
`BorelQuotient.lean`:

```text
PrimCosetRep N
   ≃  (SL₂(ℤ) ⧸ Γ₀(N))      [Hermite normal form]
   ≃  ℙ¹(ℤ/N)                [Borel/first-column quotient]
```

`PrimCosetReps.lean` therefore does not import `NumberTheory/DedekindPsi.lean`
and does not contain any cardinality argument. `Gamma0Index.lean` imports
`PrimCosetReps.lean` and proves:

* `card_projectiveLine_zmod` (the only genuine count),
* `Gamma0_index` from the explicit `Γ₀` quotient equivalence,
* `card_primCosetReps_eq_dedekindPsi` as a one-line corollary of the
  constructive bijection and `card_projectiveLine_zmod`.

The former independent divisor-sum count is gone from `Modular/Algebra`; the
generic `NumberTheory/DedekindPsi.lean` retains its own `dedekindPsiFibre` /
`card_fibre` API for unrelated consumers.

## 2. Public-API register

Every name below is available at its new `Modular.Algebra` path and, through the
compatibility shim, at its old `ModularCurve` path (or old root `Matrix` path for
the Hermite file).

### 2.1 `Modular/Algebra/ProjectiveLine.lean`

Pure ring/matrix layer, no number theory:

* `IsUnimodularRow`, `isUnimodularRow_one_left`, `isUnimodularRow_one_right`,
  `IsUnimodularRow.map`
* `UnimodularRow`, `unimodularRowSetoid`, `ProjectiveLine`,
  `instFiniteProjectiveLine`
* `ProjectiveLine.map`, `ProjectiveLine.map_mk`, `ProjectiveLine.map_id`,
  `ProjectiveLine.map_comp`
* `ProjectiveLine.congr` (action of a ring equivalence)
* `isUnimodularRow_mulVec`, `UnimodularRow.smul`,
  `instMulActionProjectiveLine`: the left `SL₂(R)`-action on `ProjectiveLine R`
* `ProjectiveLine.smul_mk`, `ProjectiveLine.map_smul` (naturality in the ring)
* `projectiveLineProdEquiv`:
  `ProjectiveLine (R × S) ≃ ProjectiveLine R × ProjectiveLine S`
* `projectiveLineZModMulEquiv`:
  `ProjectiveLine (ZMod (M * N)) ≃ ProjectiveLine (ZMod M) × ProjectiveLine (ZMod N)`
  for `M.Coprime N`, obtained from `ZMod.chineseRemainder` and `ProjectiveLine.congr`.

Historical consumers importing
`FLTForHuman/ModularCurve/Defs/ProjectiveLine.lean` keep
`ModularCurve.ProjectiveLine`, `ModularCurve.UnimodularRow`,
`ModularCurve.IsUnimodularRow`, `ModularCurve.ProjectiveLine.map`, and the other
names above through the shim.

### 2.2 `Modular/Algebra/SL2Lift.lean`

The integer gcd/Bézout arithmetic for reduction modulo `N`:

* `exists_coprime_lift`
* `exists_coprime_residue`: in a residue class modulo `m`, choose an integer
  coprime to `d`, provided no prime divides all of `b`, `d`, `m`
* `exists_sl2_int_lift`
* `sl2_surj` (surjectivity of `SL₂(ℤ) → SL₂(ℤ/N)`)

`exists_coprime_residue` is the arithmetic step used by the Hermite
triple-to-coset construction, and is also the sole prime-selection proof behind
`CongruenceFactorization.exists_isCoprime_add_mul`. `exists_sl2_int_lift` was
public in the old `Gamma0Index.lean`; `exists_coprime_lift` and `sl2_surj` were
private there and are promoted in the new layer. The old compatibility shim
exports them under `ModularCurve`.

### 2.3 `Modular/Algebra/SpecialLinearGroupHermite.lean` and `Hermite.lean`

The integral Hermite normal form layer:

* `Matrix.S06W2.exists_specialLinearGroup_mul_upperTriangular`
* `Matrix.exists_specialLinearGroup_mul_upperTriangular`
* `dMul`, `det_dMul`, `dMul_eq`, `exists_hermite`
* `hδ`, `hA`, `hB`, `hD`, `hermite_spec`, `hA_pos`, `hB_nonneg`, `hB_lt`,
  `hD_pos`, `hA_mul_hD`, `dMul_eq_hermite`
* `nA`, `nB`, `nD`, `nA_cast`, `nB_cast`, `nD_cast`, `nA_ne_zero`,
  `nD_ne_zero`, `nB_lt_nD`, `nA_mul_nD`
* `mul_inv_mem_Gamma0_of_hermite_eq`
* `hermite_unique`: two upper-triangular Hermite decompositions of the same
  integral matrix are equal
* `hermite_triple_mul_mem_Gamma0`: left multiplication by `Γ₀(N)` leaves the
  Hermite triple unchanged

The old root-`Matrix` path
`FLTForHuman/LinearAlgebra/Matrix/SpecialLinearGroupHermite.lean` is now an
import shim, and `FLTForHuman/ModularCurve/RelIndex/Hermite.lean` re-exports the
`Modular.Algebra` declarations under `ModularCurve.RelIndex`. The latter keeps
`dMul`, `nA`, `nB`, `nD`, `hA`, `hB`, `hD`, `mul_inv_mem_Gamma0_of_hermite_eq`,
and the other old names available to `LevelRaise`/`LeRelrank`.

### 2.4 `Modular/Algebra/BorelQuotient.lean`

* `borel`, `mem_borel_iff`
* `isUnimodularRow_firstCol`, `firstColumnClass`, `firstColumnClass_eq_iff`
* `borelQuotientEquivProjectiveLine`:
  `(SL₂(R) ⧸ borel R) ≃ ProjectiveLine R`
* `borelQuotientEquivProjectiveLine_mk`
* `quotientComapEquiv` (explicit `Equiv` form of `index_comap_of_surjective`)
* `Gamma0_eq_comap_borel`
* `gamma0QuotientEquivProjectiveLine`:
  `(SL₂(ℤ) ⧸ Γ₀(N)) ≃ ProjectiveLine (ZMod N)`
* `borelQuotientEquivProjectiveLine_smul`,
  `gamma0QuotientEquivProjectiveLine_smul` (equivariance)
* `instIsPretransitiveProjectiveLine`,
  `instIsPretransitiveSL2IntProjectiveLine` (transitivity)
* `stabilizer_pointInf` (`= borel R`) and `stabilizer_pointInf_int`
  (`= Γ₀(N)`)
* `instMulActionSL2IntProjectiveLine` (the reduction-induced `SL₂(ℤ)`-action),
  `quotientEquivOfEq_smul`, `quotientComapEquiv_smul`

The old `Defs/ProjectiveLine.lean` shim re-exports this whole interface (including
the `Γ₀` quotient bijection and the action/equivariance/stabilizer lemmas), so it
is the natural drop-in replacement for `Defs/ProjectiveLine.lean` when the
`ModularCurve` tree is ready to depend on the new layer directly.

### 2.5 `Modular/Algebra/PrimCosetReps.lean`

* `primCosetReps`, `mem_primCosetReps`, `PrimCosetRep` (the Finset-as-type
  abbreviation)
* `nA_gcd_nB_nD`: the Hermite triple of any `γ ∈ SL₂(ℤ)` is primitive
* `hermiteTriple_mem`: the Hermite triple lies in `primCosetReps N`
* `exists_sl2_of_mem_primCosetReps`: every primitive triple is the Hermite
  triple of some `γ ∈ SL₂(ℤ)`
* `primCosetRepsEquivGamma0Quotient`:
  `PrimCosetRep N ≃ (SL₂(ℤ) ⧸ Γ₀(N))`
* `primCosetRepsEquivProjectiveLine`:
  `PrimCosetRep N ≃ ProjectiveLine (ZMod N)`
* `card_primCosetReps_eq_card_projectiveLine` (a `Nat.card_congr` corollary)
* `instMulActionPrimCosetRep`: the transported left `SL₂(ℤ)`-action on
  `PrimCosetRep N`
* `primCosetRepsEquivGamma0Quotient_smul` and
  `primCosetRepsEquivProjectiveLine_smul`: equivariance of the two explicit
  equivalences for that action

There is no `PrimCosetCount` namespace and no `divisorsAntidiagonal` count. The
`q`-expansion definitions remain at the old location:

* `ModularCurve/Defs/PrimCosetReps.lean` defines `cosetConj`, `cosetConj_eq`,
  and `cosetTwoVarPoly` (they depend on `PhiGen`/`LaurentSeries`), re-exports
  the pure `primCosetReps` API above, and restates
  `card_primCosetReps_eq_dedekindPsi` with the historical
  `ModularCurve.dedekindPsi` right-hand side.
* The old `ModularCurve.Gamma0_index`,
  `ModularCurve.card_projectiveLine_zmod`, and
  `ModularCurve.card_primCosetReps_eq_dedekindPsi` names all still resolve under
  `ModularCurve`.

### 2.6 `Modular/Algebra/Gamma0Index.lean`

This module now contains the sole Dedekind-ψ count and its corollaries:

* `card_projectiveLine_prime_pow`:
  `Nat.card (ProjectiveLine (ZMod (p ^ k))) = p ^ k + p ^ (k - 1)`
* `card_projectiveLine_mul` (CRT multiplicativity of the cardinality)
* `card_projectiveLine_zmod`:
  `Nat.card (ProjectiveLine (ZMod N)) = dedekindPsi N` for `N ≠ 0`
* `Gamma0_index`: `(CongruenceSubgroup.Gamma0 N).index = dedekindPsi N`
* `card_primCosetReps_eq_dedekindPsi`:
  `(primCosetReps N).card = dedekindPsi N`, derived from
  `primCosetRepsEquivProjectiveLine` and `card_projectiveLine_zmod`
* `card_quotient_gamma0_le_dedekindPsi`: the quotient-cardinality bound
  `Nat.card (𝒮ℒ ⧸ Γ₀(N)) ≤ dedekindPsi N`, merged here from the retired
  `ModularCurve/Gamma0DedekindPsi.lean` (see §6.1)

The old `ModularCurve/Gamma0Index.lean` shim exports the lifting lemmas
`exists_coprime_lift`, `exists_sl2_int_lift`, `sl2_surj` and the prime-power/CRT
counts, and restates `card_projectiveLine_zmod` and `Gamma0_index` with the
historical `ModularCurve.dedekindPsi` spelling of the right-hand side (the old
theorems were stated inside `namespace ModularCurve` after the
`Defs/DedekindPsi.lean` shim came into scope). This keeps definitional
compatibility for downstream files that rewrite with
`ModularCurve.dedekindPsi_prime` or `ModularCurve.Gamma0_index`.

### 2.7 `Modular/Algebra/CongruenceFactorization.lean`

Pure `Γ₁(N)` / `Γ_H(N)` congruence factorization:

* `mem_Gamma0_iff_dvd`, `T_mem_Gamma1`, `T_mem_Gamma0`,
  `T_zpow_mem_Gamma1`, `T_zpow_mem_Gamma0`, `T_mem_GammaH`, `T_mem_infH`
* `Gamma0_mul_inf_Gamma0_mul`: for coprime `ℓ, ℓ'`,
  `Γ₀(Mℓ) ⊓ Γ₀(Mℓ') = Γ₀(Mℓℓ')`
* `exists_isCoprime_add_mul`: in `d + j c` with `gcd c d = 1`, choose `j` with
  `gcd K (d + j c) = 1` (derived from `SL2Lift.exists_coprime_residue`)
* `exists_mul_eq_of_mem_Gamma1`: factor `g ∈ Γ₁(M)` through
  `Γ₁(M) ⊓ Γ₀(Mℓ)` and `Γ₁(M) ⊓ Γ₀(Mℓ')`
* `exists_delta`: for `g ∈ Γ₀(M)`, find `δ ∈ Γ₀(MK)` with the same `(1,1)`
  entry modulo `M` and `g δ⁻¹ ∈ Γ₁(M)`
* `exists_mul_eq_of_mem_GammaH`: the `Γ_H(M)` analogue of the `Γ₁`
  factorization
* `relIndex_le_relIndex_infH`: the relative-index inequality
  `[(Γ_H ⊓ Γ₀(Mℓ')) : Γ_H] ≤ [(Γ_H ⊓ Γ₀(Mℓ')) : (Γ_H ⊓ Γ₀(Mℓ))]`

`ModularCurve/HeckeCompositum.lean` deleted its private `XHLDGroups` block and
imports this module directly.

### 2.8 `Modular/Algebra/HeckeDoubleCosets.lean`

The diagonal-Hecke / diamond double-coset arithmetic:

* `Gamma0_mul_le`, `neZero_mul`
* `heckeDiagMatrix_mul_eq`: the diagonal Hecke matrix relation for a cocycle
  pair `γ, γ₁` (moved from `ModularCurve/X1/QExpandStretch.lean`)
* `exists_sl2_heckeDiagMatrix_smul_eq`: pushing a `Γ₀(N)` element through
  `heckeDiagMatrix N`, with the denominator matching (moved from
  `ModularCurve/Analytic/Gamma0Cosets.lean`)
* `exists_coprime_lift`: lift `d` coprime to `M` to `d'` coprime to `M ℓ`
  with `d' ≡ d (mod M)`
* `exists_gammas`: the pair `γ ∈ Γ₀(Mℓ)`, `γ' ∈ Γ₀(M)` with matching
  top-left entry and `diag(ℓ) γ = γ' diag(ℓ)`
* `cocycle`: the `Γ_H(M)` cocycle for `Γ_H(M) ⊓ Γ₀(Mℓ)` (old
  `DiamondLift.XH.cocycle`)
* `conj_hyp_top`: the conjugate of `γ ∈ Γ' ≤ Γ₀(t)` by `diag(t, 1)`

`ModularCurve/XH/DiamondLiftPrelude.lean`, `XH/DiamondLift.lean` and
`X1/QExpandStretch.lean` keep their historical public names as compatibility
aliases; `HeckeCompositum.lean` imports `cocycle`/`conj_hyp_top` from here.

### 2.9 `Modular/Algebra/CuspStabilizers.lean`

The pure `SL₂(ℤ)` cusp/coset and stabilizer calculations:

* `exists_perm_gamma0_cosetReps`: the `Γ₀(ℓ)`-coset permutation of the
  `ℓ + 1` representatives `1`, `S * T ^ b`
* `pm`: `Γ ⊔ ⟨-1⟩`, with `le_pm`, `neg_one_mem_pm`, `mem_zpowers_neg_one_iff`,
  `mem_pm_iff`, and the normal/finite-index instances
* `finite_stabilizer_SL`, `finite_stabilizer_sub`: finiteness of point
  stabilizers in `SL₂(ℤ)` and its subgroups
* `negOne`, `orderOf_negOne`, `two_dvd_card_stabilizer`,
  `two_le_card_stabilizer`: the central involution in a point stabilizer
* `twoI`, `twoI_mem_fd`, `card_stabilizer_twoI`: the elliptic-point count
  `#stab_{SL₂(ℤ)}(2i) = 2`

`ModularCurve/Analytic/Gamma0Cosets.lean` is now an import shim plus the
analytic `discriminant_div_discriminant_heckeDiagMatrix_smul`;
`ModularCurve/RamificationEqCardStabilizer.lean` imports the moved stabilizer
facts from this module and keeps only the analytic ramification argument.

### 2.10 `Modular/Algebra/HeckeMatrix.lean`

The pure matrix-definition layer carved out of
`ModularForms/Defs/HeckeOperator.lean` (which now imports it):

* `upperTriangularGL`, `val_upperTriangularGL`
* `heckeMatrix`, `heckeDiagMatrix`, `val_heckeMatrix`, `val_heckeDiagMatrix`,
  `heckeMatrix_zero`, `heckeDiagMatrix_zero`
* `det_heckeMatrix`, `det_heckeDiagMatrix`, `det_heckeMatrix_pos`,
  `det_heckeDiagMatrix_pos`
* `denom_heckeMatrix`, `denom_heckeDiagMatrix`
* `coe_heckeMatrix_smul`, `coe_heckeDiagMatrix_smul`

Keeping these definitions in `Modular/Algebra/` is what lets
`HeckeDoubleCosets.lean` avoid importing the `ModularForms` tree; the historical
`ModularForm.*` names are unchanged.

### 2.11 Left unchanged

* `FLTForHuman/NumberTheory/DedekindPsi.lean` is still the upstream home of
  `dedekindPsi`, `dedekindPsi_prime_pow`, `dedekindPsi_mul_of_coprime`,
  `dedekindPsi_mul_prime`, `dedekindPsiFibre`, `card_fibre`, `Psi`,
  `isMultiplicative_Psi`, etc. The `Modular/Algebra` layer imports from it but
  no longer needs `dedekindPsiFibre`/`card_fibre` for the primitive-coset count.
* `FLTForHuman/ModularCurve/Defs/DedekindPsi.lean` is still the `ModularCurve`
  namespaced shim for the pin's `dedekindPsi` spellings.

## 3. Distilled mathematics and structure

### 3.1 Ring-product and CRT splitting

For arbitrary commutative rings `R`, `S`,

`ProjectiveLine (R × S) ≃ ProjectiveLine R × ProjectiveLine S`.

The forward map is the pair of projections; the inverse glues two unimodular rows
by multiplying their Bézout witnesses componentwise. Any ring equivalence
`e : R ≃+* S` acts by `ProjectiveLine.congr e`, so the Chinese-remainder
isomorphism `ZMod (M * N) ≃+* ZMod M × ZMod N` immediately gives

`ProjectiveLine (ZMod (M * N)) ≃ ProjectiveLine (ZMod M) × ProjectiveLine (ZMod N)`

when `M` and `N` are coprime. The point is that CRT is a theorem about ring
products first, and a `ZMod` transport second.

### 3.2 Borel quotient, first column, and `Γ₀(N)`

`SL₂(R)` acts on unimodular rows by left multiplication on the first column, and
`firstColumnClass_eq_iff` says

`firstColumnClass A = firstColumnClass B ↔ A⁻¹ * B ∈ borel R`.

Hence `SL₂(R) ⧸ borel R ≃ ℙ¹(R)`. Since `Γ₀(N)` is the preimage of
`borel (ZMod N)` under reduction `SL₂(ℤ) → SL₂(ℤ/N)`, and that reduction is
surjective, `quotientComapEquiv` identifies the `Γ₀(N)` quotient with the Borel
quotient over `ZMod N`, yielding the explicit

`SL₂(ℤ) ⧸ Γ₀(N) ≃ ℙ¹(ℤ/N)`.

This is stronger than a `Nat.card` proof: it packages the bijection as an
`Equiv`, so the `SL₂`-orbit/stabilizer structure is available to later
function-field arguments.

### 3.3 Lifting integral matrices

The arithmetic engine is elementary Bézout over `ℤ`:

* lift two prescribed residues modulo `N` to coprime integers
  (`exists_coprime_lift`);
* lift a determinant-one matrix modulo `N` to an integral determinant-one
  matrix (`exists_sl2_int_lift`);
* conclude surjectivity of `SL₂(ℤ) → SL₂(ℤ/N)` (`sl2_surj`);
* choose a residue coprime to `d` in a prescribed class modulo `m`
  (`exists_coprime_residue`).

No Borel or `Γ₀` machinery is imported by `SL2Lift.lean`; the lifting is pure
`ℤ`/`ZMod` arithmetic.

### 3.4 One ψ count and its corollaries

The **only** genuine count now is the projective line over `ZMod N`. For a prime
power `p^k`, split a unimodular row by whether its first coordinate is a unit.
The unit case gives `φ(p^k)` possibilities for the second coordinate after
normalizing; the non-unit case gives `p^(k-1)` possibilities after normalizing by
the second coordinate. The result is `p^k + p^(k-1)`. CRT multiplicativity and the
prime-power formula for `dedekindPsi` then give `#ℙ¹(ℤ/N) = ψ(N)`.

Everything else follows without a second count:

* `Gamma0_index` uses the explicit `Equiv`
  `SL₂(ℤ) ⧸ Γ₀(N) ≃ ℙ¹(ℤ/N)`.
* `card_primCosetReps_eq_dedekindPsi` uses the constructive `Equiv`
  `PrimCosetRep N ≃ ℙ¹(ℤ/N)` and `card_projectiveLine_zmod`.
* The old divisor-sum proof over `N.divisorsAntidiagonal`
  (`PrimCosetCount`) has been deleted from the algebraic layer.

### 3.5 The explicit Hermite bijection (and the invalid naive formula)

The working notes proposed mapping a Hermite triple `(a, b, d)` to the line
spanned by `(-b : ZMod N, a : ZMod N)`. That formula is **not well-defined** on
all valid triples.

Counterexample: take `N = 6` and `(a, b, d) = (3, 0, 2)`. This triple is in
`primCosetReps 6` since `3 * 2 = 6`, `0 < 2`, and
`gcd 3 (gcd 0 2) = 1`. But the proposed row is `(0, 3)` in `(ZMod 6)²`, and
`gcd (gcd 0 3) 6 = 3`, so the row is not unimodular. The failure also appears at
`(N, 0, 1)`, which would map to `(0, N) = (0, 0)`.

The conceptual reason: the rows of the upper-triangular matrix
`!![a, b; 0, d]` generate a cyclic sublattice of `ℤ²` of index `N`, and its image
modulo `N` is a cyclic line in `(ZMod N)²`. The vector `(-b, a)` is only a
candidate generator of the orthogonal-complement kernel over `ℤ`; after
reduction modulo `N` it may collapse to a non-primitive vector. For example at
`(3, 0, 2)` the kernel modulo `6` is generated by `(1, 4)` or `(2, 3)`, not by
`(0, 3)`.

The Hermite construction avoids this by working with the normal form itself:

1. For `γ ∈ SL₂(ℤ)`, let `φ(γ) = (nA N γ, nB N γ, nD N γ)` be the Hermite
   triple of `dMul N γ = !![N, 0; 0, 1] * γ`.
2. `hermiteTriple_mem` proves
   `φ(γ) ∈ primCosetReps N`. The only non-obvious part is the primitivity
   `gcd (nA) (gcd (nB) (nD)) = 1`: a common prime `p` would divide every entry
   of the upper-triangular factor, hence every entry of `dMul N γ`, hence the
   bottom row of `γ`; then `det γ` would be divisible by `p`, contradicting
   `det γ = 1`.
3. `hermite_triple_mul_mem_Gamma0` proves `φ(h γ) = φ(γ)` for `h ∈ Γ₀(N)`:
   writing `h = !![α, β; N c, δ]`, one has
   `diag(N, 1) * h = B * diag(N, 1)` with
   `B = !![α, N β; c, δ] ∈ SL₂(ℤ)`, and `hermite_unique` identifies the two
   Hermite decompositions.
4. `mul_inv_mem_Gamma0_of_hermite_eq` gives injectivity on the relevant cosets:
   equal Hermite triples force `γ₂ γ₁⁻¹ ∈ Γ₀(N)`.

Surjectivity onto `primCosetReps N` is constructive. Given `(a, b, d)` with
`a d = N`, `b < d` and primitive gcd, choose `y ≡ -b (mod a)` with
`gcd(y, d) = 1` (`exists_coprime_residue`). Since `(d, y)` is coprime, extend it
to a top row of `δ ∈ SL₂(ℤ)` with `δ 0 0 = d`, `δ 0 1 = y`
(`IsCoprime.exists_SL2_row`). Write `b + y = a m` and set

`γ = !![1, m; r a, r b + s d]`, where `!![r, s]` is the bottom row of `δ`.

Then `det γ = 1` and `dMul N γ = δ * !![a, b; 0, d]`; `hermite_unique` shows
that `φ(γ) = (a, b, d)`. This realizes the matrix identity
`δ * !![a, b; 0, d] = !![N, 0; 0, 1] * γ` from the working notes.

Finally, the standard left quotient `SL₂(ℤ) ⧸ Γ₀(N)` is matched by
`φ(γ⁻¹)`: right multiplication invariance of `φ` becomes well-definedness on
left cosets after the inversion. Composing

`PrimCosetRep N ≃ (SL₂(ℤ) ⧸ Γ₀(N)) ≃ ProjectiveLine (ZMod N)`

gives `primCosetRepsEquivProjectiveLine` without `Fintype.equivOfCardEq` and
without any cardinality input.

### 3.6 Consequence for `cosetTwoVarPoly` and function-field generation

`cosetTwoVarPoly` remains in `ModularCurve/Defs/PrimCosetReps.lean` because it
uses `cosetSubst` from `PhiGen` and `LaurentSeries`. The pure index set moved, so
downstream files can still write

`(primCosetReps N).card`,

while the algebraic layer supplies the count and the explicit equivalence

`primCosetReps N ≃ ℙ¹(ℤ/N)`.

Thus the degree of the level-`N` modular polynomial, the index of `Γ₀(N)`, and
the Dedekind-ψ evaluation all rest on the same algebraic index set. The function
field generation arguments do not need a new `dedekindPsi` induction: they can
consume `card_primCosetReps_eq_dedekindPsi`, `card_projectiveLine_zmod`, and
`Gamma0_index` from the pure layer.

## 4. Follow-ups

1. **Done (Follow-up 4.2):** the left `SL₂(R)`-action on `ProjectiveLine R`,
   equivalences/transitivity/stabilizers over `R`, and the induced `SL₂(ℤ)`-action
   on `ProjectiveLine (ZMod N)` with equivariance and stabilizer `Γ₀(N)` are in
   `ProjectiveLine.lean` and `BorelQuotient.lean`.
2. Optionally make the inverse of `primCosetRepsEquivGamma0Quotient` choice-free by
   exposing the Hermite reduction algorithm explicitly (the current inverse uses
   `Classical.choose` from `exists_sl2_of_mem_primCosetReps`).
3. If a direct row-space formula for the line attached to `(a, b, d)` is wanted in
   downstream geometry, derive it from the Hermite representative `γ` above rather
   than from the invalid uniform `(-b, a)` formula.
4. The feasibility of using the `ℙ¹` action for the function-field generation
   argument is scoped in
   `topics/modular/TOPIC-ffg-action-feasibility.md`. The short verdict: the
   index-set/transitivity/stabilizer half is landed, while the algebraic
   root-action bridge needed for irreducibility of `cosetTwoVarPoly` is still
   missing. Any ffg work remains an in-place refactor; no ffg module was moved.

## 5. Verification

The new action/equivariance/stabilizer API is warning-free without linter
suppressions. Built with `LEAN_NUM_THREADS=3`:

```text
lake build \
  FLTForHuman.Modular.Algebra.ProjectiveLine \
  FLTForHuman.Modular.Algebra.SL2Lift \
  FLTForHuman.Modular.Algebra.SpecialLinearGroupHermite \
  FLTForHuman.Modular.Algebra.Hermite \
  FLTForHuman.Modular.Algebra.BorelQuotient \
  FLTForHuman.Modular.Algebra.PrimCosetReps \
  FLTForHuman.Modular.Algebra.Gamma0Index \
  FLTForHuman.ModularCurve.Defs.ProjectiveLine \
  FLTForHuman.ModularCurve.Defs.PrimCosetReps \
  FLTForHuman.ModularCurve.Gamma0Index \
  FLTForHuman.ModularCurve.RelIndex.Hermite \
  FLTForHuman.LinearAlgebra.Matrix.SpecialLinearGroupHermite
```

All targets are green. Representative downstream consumers were also rebuilt:

```text
lake build \
  FLTForHuman.ModularForms.Gamma0TwoIndex \
  FLTForHuman.Elliptic.PeriodPair.PrimCosetReps \
  FLTForHuman.ModularCurve.RelIndex.LevelRaise
```

The old `ModularCurve` names were checked with a temporary `#check` file importing
the compatibility modules; the new `Modular.Algebra` names were checked from the
same file. No `sorry` was introduced in the new modules or in the compatibility
shims.

### Second-wave verification (2026-12-24)

Built green with `LEAN_NUM_THREADS=3`:

```text
lake build \
  FLTForHuman.Modular.Algebra.CongruenceFactorization \
  FLTForHuman.Modular.Algebra.HeckeDoubleCosets \
  FLTForHuman.Modular.Algebra.CuspStabilizers \
  FLTForHuman.ModularCurve.HeckeCompositum \
  FLTForHuman.ModularCurve.XH.DiamondLiftPrelude \
  FLTForHuman.ModularCurve.XH.DiamondLift \
  FLTForHuman.ModularCurve.X1.QExpandStretch \
  FLTForHuman.ModularCurve.X1.DiamondLift \
  FLTForHuman.ModularCurve.Analytic.Gamma0Cosets \
  FLTForHuman.ModularCurve.RamificationEqCardStabilizer \
  FLTForHuman.ModularCurve.RamificationGammaH \
  FLTForHuman.ModularCurve.CardStabilizerRamification \
  FLTForHuman.ModularCurve.Analytic.Gamma0InvariantCore \
  FLTForHuman.ModularCurve.Analytic.FrickeAut \
  FLTForHuman.ModularCurve.Analytic.FrickeInvariance \
  FLTForHuman.ModularCurve.HeckeDivHBarSinglePt
```

No `sorry` was introduced.  The old `ModularCurve` public names are preserved by
aliases/`export`, so no `lean/spec/` consumer needed deletion in this wave.

### Tier-boundary verification (2026-12-24)

The pure-matrix split was built green with `LEAN_NUM_THREADS=3`:

```text
lake build \
  FLTForHuman.Modular.Algebra.HeckeMatrix \
  FLTForHuman.Modular.Algebra.GammaH \
  FLTForHuman.Modular.Algebra.CongruenceFactorization \
  FLTForHuman.Modular.Algebra.HeckeDoubleCosets \
  FLTForHuman.ModularForms.Defs.HeckeOperator \
  FLTForHuman.Modular.Forms.CuspFormHecke \
  FLTForHuman.Modular.Forms.Diamond \
  FLTForHuman.Modular.Forms.LevelLowering \
  FLTForHuman.Modular.Series.QExpCalculus \
  FLTForHuman.Modular.Interface.CuspOrder \
  FLTForHuman.ModularCurve.XH.DiamondLift
```

The import check

```text
rg '^import FLTForHuman\.(ModularForms|Modular\.Analysis|Modular\.Interface|ModularCurve|Hecke)' \
  FLTForHuman/Modular/Algebra
```

returns no hits.  `GammaH.lean` now depends on `Gamma0Units.lean` rather than
`Diamond.lean`, and `HeckeDoubleCosets.lean` depends on `HeckeMatrix.lean` rather
than on the `ModularForms` tree.

## 6. Cross-layer foundation extractions (2026-12-24)

The misplaced-foundation pass moves generic algebra/analysis modules out of
`ModularCurve/` and `ModularForms/` before touching the flat folders.  No
compatibility shims were left; the few live importers were rewritten in place,
and affected `spec/` consumers were deleted.

### 6.1 Landed cuts

| module | new home | notes |
|---|---|---|
| `ModularCurve/OrbitStabilizer.lean` | `AlgebraicCurve/OrbitStabilizer.lean` | Generic orbit-stabiliser engine; namespace is `AlgebraicCurve.OrbitStabilizer`, and the headline is `AlgebraicCurve.card_stabilizer_sup_zpowers_negOne_mul_card_inf_eq_two_mul_card_stabilizer`. `RamificationEqCardStabilizer` and `HeckeDivHBarSinglePt` were updated; `spec/SetHDHConsumer.lean` was deleted. |
| `ModularForms/ModularGroup.lean` | `GroupTheory/ModularGroup/Parabolic.lean` | Pure `SL(2, ℤ)` parabolic classification; namespace `ModularGroup` is unchanged. This also removes the backwards `GroupTheory/FreeProductCrossed -> ModularForms` import. Importers in `GroupTheory/`, `ModularCurve/Period/`, and `ModularForms/EichlerShimura/` were updated; `spec/EichlerShimuraConsumer.lean` was deleted. |
| `ModularForms/JacobiThetaTripleProduct.lean` | `Analysis/Theta/JacobiThetaTripleProduct.lean` | Mathlib-only theta q-product identity (`jacobiTheta_two_eq_tprod`, `JTPEngine`, `JTPTannery`, `JTPDEngine`); the single importer `ModularCurve/SiegelUnit/Basic.lean` was updated. |
| `ModularForms/HeckeTGL.lean` matrix/slash block | `Modular/Algebra/HeckeMatrix.lean` | `tGL`, `val_tGL`, `det_tGL`, `det_tGL_pos`, `tGL_add`, `tGL_zero`, `tGL_neg_mul`, `tGL_inv`, `tGL_smul`, `slash_tGL_apply` now live in `HeckeMatrix` under the existing `CuspForm.HeckeTGL` namespace; `HeckeTGL` keeps the q-expansion sum (`one_mem_strictPeriods` through `sum_slash_tGL`) and imports `HeckeMatrix`. |
| `ModularForms/Gamma0TwoIndex.lean` | `Modular/Algebra/Gamma0Index.lean` | `Gamma0_two_index_eq_three` moved into the pure arithmetic layer as `Modular.Algebra.Gamma0_two_index_eq_three`; the old module was deleted, importers in `FullLevelTGLObstruction`, `SturmBound`, and `Reserve/ModularForms/LevelTwoCuspVanishing` were updated, and `spec/LevelTwoCuspConsumer.lean` was deleted. |
| `ModularCurve/Gamma0DedekindPsi.lean` | `Modular/Algebra/Gamma0Index.lean` | The Γ₀ quotient-cardinality bound `card_quotient_gamma0_le_dedekindPsi` merged into the pure algebraic capstone as `Modular.Algebra.card_quotient_gamma0_le_dedekindPsi` (using the root `dedekindPsi` spelling rather than the historical `ModularCurve` shim); the old module was deleted, its only live importer `FullLevelFunctionField` was updated, `spec/SetAF106Consumer.lean` was deleted, and the retired `spec-pin:` wires live in `Reserve/Modular/RetirementPins.lean`. |
| `ModularForms/EichlerShimura/{BinaryForm,CoeffCohomology}.lean` | `Modular/Algebra/{BinaryForm,CoeffCohomology}.lean` | Pure Tier-1 foundations: the `SL(2, ℤ)`-representation on classical binary forms and generic group coefficient cohomology/parabolic `H¹`. Neither has modular-form content. Importers `EichlerIntegral`, `PeriodMap`, and `Reserve/ModularConverseAbel/.../CoeffCocyclesSL2Z` were updated; no shim was left. |

### 6.2 Checked but left in place

* `ModularCurve/PlaceDegree.lean`: mostly modular (`laurentBaseChange` and
  `qExpFunctionFieldC` statements); its one generic helper is
  `AlgebraicCurve.InertiaOne.inertiaDegAlong_eq_one_of_deg_target_eq_one`.  Left
  as is until a second generic consumer justifies extracting that helper.
* `ModularCurve/RestrictAlongPt.lean`: modular-specific (`ComplexPlaceDictionary`,
  q-expansion realisations, and `HeckeTGL`); not a foundation cut.
* The remaining `ModularForms/` and `ModularCurve/` files still contain
  generic-looking pieces (for example `ModularForms/ModularGroup.lean` was the
  clearest pure-mathlib one already cut above), but no further move was made in
  this pass.

### 6.3 Verification

Each moved or edited module was checked directly with `LEAN_NUM_THREADS=3` and
`-DmaxHeartbeats=4000000`; all exited `0` with no diagnostic output:

```text
FLTForHuman/AlgebraicCurve/OrbitStabilizer.lean
FLTForHuman/GroupTheory/ModularGroup/Parabolic.lean
FLTForHuman/GroupTheory/ModularGroup/FreeProduct.lean
FLTForHuman/GroupTheory/FreeProductCrossed.lean
FLTForHuman/Analysis/Theta/JacobiThetaTripleProduct.lean
FLTForHuman/Modular/Algebra/HeckeMatrix.lean
FLTForHuman/Modular/Algebra/BinaryForm.lean
FLTForHuman/Modular/Algebra/CoeffCohomology.lean
FLTForHuman/ModularForms/HeckeTGL.lean
FLTForHuman/ModularForms/EichlerShimura/EichlerIntegral.lean
FLTForHuman/ModularForms/EichlerShimura/PeriodMap.lean
Reserve/ModularConverseAbel/ModularForms/EichlerShimura/CoeffCocyclesSL2Z.lean
FLTForHuman/ModularCurve/RamificationEqCardStabilizer.lean
FLTForHuman/ModularCurve/HeckeDivHBarSinglePt.lean
FLTForHuman/Modular/Algebra/Gamma0Index.lean
FLTForHuman/Modular/Interface/FullLevelTGLObstruction.lean
FLTForHuman/ModularForms/SturmBound.lean
Reserve/ModularForms/LevelTwoCuspVanishing.lean
FLTForHuman/ModularCurve/Period/ParabolicHoms.lean
FLTForHuman/ModularCurve/Period/ParabolicHomsDetermination.lean
FLTForHuman/ModularForms/EichlerShimura/PeriodHomParabolic.lean
FLTForHuman/ModularCurve/SiegelUnit/Basic.lean
```

The only stale-path strings left in the tree are historical comments; no
`FLTForHuman` module imports the old paths.

### 6.4 Frontier invariance (`--ds`)

The canonical Deligne–Serre reading was run on the working tree and on the
closure snapshot of the last pre-refactor porting effort (`0ecde41`, the commit
just before the modular-refactor sequence):

```text
python3 tools/deps/frontier.py --ds --ready --include-leaves --rank-by silo --top 0 --json
```

Both readings are identical (JSON byte-for-byte equal; only `--port-root` differed):

| reading | frontier | frontier in cone | needed | literal |
|---|---:|---:|---:|---:|
| closure `0ecde41` | 2581 / 1,191,972 | 2048 / 951,086 | 45 / 28,228 | 55 / 31,087 |
| after extractions | 2581 / 1,191,972 | 2048 / 951,086 | 45 / 28,228 | 55 / 31,087 |

The closure ready shelf is two rows (`exists_diamondFrobeniusSimilitudePairing_rationalTateModule_jH`,
926 lines; `exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf`,
302 lines), and the leaves shelf is two `TateCurve` rows (`point_mul_eq_add_of_norm_le_one`,
471 lines; `point_mul_eq_add_of_norm_eq_one`, 247 lines). The `needed` split by namespace is
`ModularCurve.` 36 / 24,603, `DeligneSerre.` 3 / 1,017, `CuspForm.` 2 / 855,
`TateCurve.` 2 / 718, `WeierstrassCurve.` 2 / 1,035. So the refactor has not moved the
`--ds` frontier.

**2026-12-08 — SET-DS2 landed the 926-line ready row**
`ModularCurve.exists_diamondFrobeniusSimilitudePairing_rationalTateModule_jH`
([../deligneSerre/SET-DS2.md](../deligneSerre/SET-DS2.md)): the current `--ds` demand reads
44 rows / 27,302 and its ready shelf is now two rows
(`diamond_mul_coordDet_eq_of_basis_rationalTateModule_jH`, 420;
`exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf`, 302).

### 6.5 `Gamma0DedekindPsi` merge (2026-12-24)

`ModularCurve/Gamma0DedekindPsi.lean` was absorbed into the pure algebraic capstone
`FLTForHuman/Modular/Algebra/Gamma0Index.lean`: the quotient-cardinality bound is now
`Modular.Algebra.card_quotient_gamma0_le_dedekindPsi` (with the root `dedekindPsi`
spelling; the private `card_quotient_gamma0_eq_index` bridge moved with it). The old
module was deleted rather than kept as a shim.

* The sole live importer, `ModularCurve/FullLevelFunctionField.lean`, now imports
  `FLTForHuman.Modular.Algebra.Gamma0Index` and calls the `Modular.Algebra` name. It
  also gained explicit imports for two dependencies it had been getting only
  transitively through the deleted module: `FLTForHuman.Modular.Series.QExpCalculus`
  (whose `IntermediateField` algebra instances the `FullLevelRoot` block relies on) and
  `Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra` (the scoped
  `algebraAdjoinAdjoin` instances and `restrictScalars` lemmas).
* `spec/SetAF106Consumer.lean` was deleted with the old path rather than repaired.
* The deleted module's two `spec-pin:` wires are retired in the header-only aggregator
  `Reserve/Modular/RetirementPins.lean`, which declares and imports nothing.

Verification (`LEAN_NUM_THREADS=3`):

```text
lake build FLTForHuman.Modular.Algebra.Gamma0Index \
  FLTForHuman.ModularCurve.FullLevelFunctionField Reserve.Modular.RetirementPins
```

all green; `spec/check_port.py` reads
`Reserve/Modular/RetirementPins.lean` `[ok] 0 ok / 0 mismatch / 0 missing` and
`FullLevelFunctionField.lean` `60 ok / 0 mismatch / 0 missing`. The `--ds` frontier
reading before and after the merge is byte-for-byte identical.


### 6.6 Cyclic-subgroup algebra move (2026-12-24)

The pure `ZMod`/`ProjectiveLine` half of the cyclic-kernel count moved out of
`WeierstrassCurve/Velu/CyclicCount.lean` into the new Tier-1 module
`FLTForHuman/Modular/Algebra/CyclicSubgroups.lean`:

* `isUnimodularRow_iff_addOrderOf_eq`, `projectiveLineEquivCyclicAddSubgroup`
  and `card_cyclicAddSubgroup_eq_dedekindPsi` are now public in namespace
  `Modular.Algebra`; the module also carries
  `ZMod.natCard_isAddCyclic_addSubgroup_prod_eq_dedekindPsi` with the root
  `dedekindPsi` spelling.
* `CyclicCount.lean` keeps only the `AddCommGroup` torsion transport and the
  Weierstrass-curve cyclic-kernel enumeration (188 lines, down from 476) and
  imports `FLTForHuman.Modular.Algebra.CyclicSubgroups` and
  `FLTForHuman.NumberTheory.DedekindPsi` instead of `ModularCurve.Gamma0Index`.
  `WeierstrassCurve/Velu/` now has no `ModularCurve/` dependency.
* `CyclicSubgroupCount.lean` states its count with the root `dedekindPsi`; its
  retired `spec-pin:` wire was moved to `Reserve/Modular/RetirementPins.lean`.
* The live consumer `ModularCurve/ModularPolynomialCyclicQuotient.lean` was
  adjusted for the root-spelling rewrite; the invalidated spec consumers
  `spec/WeierstrassCurveConsumer.lean` and `spec/TranscendentalJConsumer.lean`
  were deleted.

Verification (`LEAN_NUM_THREADS=3`): `Modular.Algebra.CyclicSubgroups`,
`WeierstrassCurve.Velu.CyclicCount`, `WeierstrassCurve.Velu.CyclicSubgroupCount`,
`ModularCurve.ModularPolynomialVelu`, and
`ModularCurve.ModularPolynomialCyclicQuotient` build green, as does the
Reserve pin record. The main `--ds` frontier (`frontier`, `frontier_in_cone`,
`needed`, `literal`) is unchanged; `frontier_tier3` gains the moved `ZMod`
theorem because the new pure module is tier 3 (unwired), while its pin stays
registered and is not re-proposed for porting.

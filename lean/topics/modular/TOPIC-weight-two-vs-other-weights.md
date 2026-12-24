# TOPIC — weight 2 vs the other weights (`k ≠ 2`, including `k = 1`): the WeightTwo/Hecke shelf and the R/S-stack boundary

**Status (2026-12-24): the `WeightTwo*` family is consolidated under
`FLTForHuman/Hecke/`, and the weight-2 boundary is recorded here.** This file is
the tracker for the split between weight-two modules (specialised to the
first-kind differential carrier) and every other weight `k ≠ 2` — both `k = 1`
and higher weights `k > 2`. It does not propose moving any general-weight module.

**Parent:** [TOPIC-modular-algebra.md](TOPIC-modular-algebra.md).  
**Weight-two history:** [../hecke/TOPIC-rebuild-3-weight-two-switch.md](../hecke/TOPIC-rebuild-3-weight-two-switch.md)
(the path references there are pre-consolidation history).

## 1. The boundary: why this is not reducible to the current R/S stack

The current Riemann-surface (`RiemannSurface/`) stack supplies the carrier
`FirstKind (XH M H)` / regular differentials and the `cellPair` Hermitian
pairing. That carrier is the weight-2 object: the dictionary identifies weight-2
`Γ_H(M)` cusp forms with first-kind differentials, and the weight-2 Hecke
operators act on that carrier (`Hecke/AlgHeckeCorrespondence.lean`,
`Hecke/HeckeSpectral.lean`, `Hecke/PeriodLatticeStability.lean`,
`Hecke/WeightTwoNewforms.lean`, `Hecke/WeightTwoNormBounds.lean`,
`Hecke/WeightTwoNormSqPow.lean`).

For `k ≠ 2` — including `k = 1`, not only higher weights `k > 2` — there is no
corresponding `FirstKind`-style carrier in the current R/S stack. The general-weight modules instead use the `BinaryForm` /
coefficient-cohomology / period-map vocabulary
(`Modular/Algebra/{BinaryForm,CoeffCohomology}.lean` and
`ModularForms/EichlerShimura/{EichlerIntegral,PeriodMap}.lean`)
and the generic `CuspForm Γ k` / slash / `q`-expansion API. Consequently:

* weight 2 can be rebuilt on the current Riemann-surface + `cellPair` stack;
* every other weight `k ≠ 2` (both `k = 1` and `k > 2`) cannot be reduced to that
  stack, and the R/S stack supplies no reduction between weight 2 and any other
  weight;
* the common layer is only the generic modular-form/slash/`q`-expansion API
  (`CuspForm`, `ModularForm`, `ModularFormClass.qCoeff`, slash actions), not an
  analytic carrier.

In particular, the weight-2 `Hecke` modules must keep their explicit `2`/`FirstKind`
specialisation rather than being replaced by a generic `k` theorem from the
legacy `ModularForms` stack.

## 2. Weight-2 shelf: all `WeightTwo*` modules now under `FLTForHuman/Hecke/`

The complete `WeightTwo*` family is:

```text
FLTForHuman/Hecke/
  WeightTwoNebentypus.lean
  WeightTwoNewformDecomposition.lean
  WeightTwoNewforms.lean
  WeightTwoNormBounds.lean
  WeightTwoNormSqPow.lean
  WeightTwoPrimitiveBasis.lean
  WeightTwoPrimitiveSlash.lean
  WeightTwoSMO.lean
  WeightTwoMultiplicityOne.lean   (moved from ModularForms/)
  WeightTwoCohomology.lean        (moved from ModularForms/EichlerShimura/)
```

### 2.1 Moves in this pass

* `FLTForHuman/ModularForms/WeightTwoMultiplicityOne.lean` →
  `FLTForHuman/Hecke/WeightTwoMultiplicityOne.lean`.
  It already consumed `Hecke.WeightTwoPrimitiveBasis` and `Hecke.WeightTwoSMO`.
  Its `Datum`/headline names and namespace (`WeightTwoEigenformSpace`) are
  unchanged.
* `FLTForHuman/ModularForms/EichlerShimura/WeightTwoCohomology.lean` →
  `FLTForHuman/Hecke/WeightTwoCohomology.lean`.
  Its only import edit is
  `FLTForHuman.ModularForms.WeightTwoMultiplicityOne` →
  `FLTForHuman.Hecke.WeightTwoMultiplicityOne`; its namespace
  (`CohCarrier.EichlerShimuraGammaH`) and headline statements are unchanged.

No compatibility shims were added: the old paths are removed, and every live
direct importer was updated or deleted.

### 2.2 Spec consumers retired

Per the refactor policy (`spec/` consumers are deleted rather than repaired when
a move invalidates them):

* `spec/ModularFormsSetAF68BConsumer.lean` — imported the old
  `ModularForms.WeightTwoMultiplicityOne` path.
* `spec/ModularFormsSetAF70BConsumer.lean` — imported the old
  `ModularForms.EichlerShimura.WeightTwoCohomology` path.

No other live file imported either moved module.

### 2.3 What remains weight-2 but is intentionally not moved

The following support the weight-2 shelf but belong to other layers by the
tier-boundary decision:

* `FLTForHuman/Modular/Algebra/*` and `FLTForHuman/Modular/Interface/*` — the
  pure algebraic/interface layer, including `CellPairing`, `PeriodDictionary`,
  `CuspOrder`, and `HeckeWitness`.
* `FLTForHuman/Modular/Forms/{CuspFormHecke,Diamond,LevelLowering}.lean` and
  `FLTForHuman/Modular/Series/QExpCalculus.lean` — the weight-two modular-form
  algebra and q-expansion layers outside the Hecke directory.
* `FLTForHuman/ModularCurve/Period/*` — the modular-curve period/Abel–Jacobi
  geometry (including `AlgHeckeCommute`, `HeckeStability`, `Pic0Equivariance`)
  that consumes `Hecke/` but stays under `ModularCurve/Period`.
* `FLTForHuman/ModularForms/ConjInvolution.lean` — general-`k` `conjOf` API with a
  weight-2 period law; it is not a `WeightTwo*` module.

## 3. Other-weight / `k ≠ 2` modules left outside `Hecke/` (including `k = 1`)

These stay on their existing shelves; the new topic does not migrate them:

* **Generic modular-form / Hecke stack:** `ModularForms/PrimitiveFormBasis.lean`,
  `PrimitiveFormLevelReduction.lean`, `PrimitiveFormSlash.lean`,
  `NewformDecomposition.lean`, `NebentypusEigenbasis.lean`,
  `NebentypusDirectSum.lean`, `NebentypusSeparation.lean`,
  `AtkinLehnerLowering.lean`, `HeckeDiagDegeneracy.lean`, `HeckeULevel.lean`,
  `HeckePrelude.lean`, `HeckeQCoeff.lean`, `Analytic/{Petersson*,NormSqLt,NormSqPow}.lean`,
  and the rest of `ModularForms/`.
* **General-weight Eichler–Shimura vocabulary:**
  `Modular/Algebra/{BinaryForm,CoeffCohomology}.lean` (the Tier-1 binary-form
  representation and coefficient cohomology) and
  `ModularForms/EichlerShimura/{EichlerIntegral,PeriodMap}.lean`.
* **Weight 1 and higher-weight automorphic/converse work:**
  `ModularForms/WeightOne/*`, `LanglandsTunnell/WeightOneLift*.lean`, and the
  `LanglandsTunnell` analytic stacks.

The dependency direction stays one-way: `Hecke/WeightTwo*` may consume
`Modular.Interface`, `Modular.Forms`, `Modular.Series`, and `ModularCurve`
pieces, but none of these general-weight modules is moved into the weight-two
shelf.

## 4. Verification

Run from `lean/` with `LEAN_NUM_THREADS=3`. Both moved modules typecheck with no
diagnostic output (exit 0):

```text
LEAN_NUM_THREADS=3 timeout 100 lake env lean \
  FLTForHuman/Hecke/WeightTwoMultiplicityOne.lean

LEAN_NUM_THREADS=3 timeout 100 lake env lean -DmaxHeartbeats=4000000 \
  FLTForHuman/Hecke/WeightTwoCohomology.lean
```

`WeightTwoCohomology.lean` keeps its documented scoped
`linter.unusedVariables false` (pinned dead statement binders); no other warning
suppression was added. No `sorry` was introduced and no old-path import remains
in `FLTForHuman/`, `Reserve/`, or `spec/`.

## 5. Follow-ups

1. The historical notes under `topics/hecke/` still spell the two moved modules
   with their old paths; treat those spellings as history rather than current
   locations.
2. Any future general-weight `Hecke` work should state explicitly which carrier it
   uses; it cannot reuse the weight-2 `FirstKind`/`cellPair` carrier without a new
   bridge, and the current R/S stack supplies none.

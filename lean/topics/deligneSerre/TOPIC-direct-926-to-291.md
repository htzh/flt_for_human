# The direct route from row 926 to the Deligne–Serre head (291)

**Scoping note, 2026-12-08.** The [remainder note](TOPIC-remainder-top-down.md) reads the head
`DeligneSerre.exists_galoisRep_of_weightOne_qCoeff_hecke_eigen` (291) as the top of a five-rung
ladder whose rung `ModularCurve.exists_galoisRepAdic_charpoly_frobenius_of_heckeDiamondChar`
(727) descends into the `XMult` column through the Tate-curve rows. That column is ~22,000 lines
of body behind two `TateCurve` statements, and the `XMult` decision has been open since the note
was written. With row 926 now landed, we take the other route:

> **Decision.** Bypass the `TateCurve`/`XMult` column. Prove 727 directly from the pairing of
> [SET-DS2](SET-DS2.md) (926), then close the ladder 319 → 455 → 271 → 291 over the assets
> already in the tree. Neither the 36 `XMult`-held rows nor any Petersson integral is in scope.

This file tracks the plan, names the assets already present, prices the genuinely new
mathematics, and records the one dependency fork (row 536 and its 302/875 premises) that a scratch
scout has now examined (§10). The scout's two findings are incorporated in §3 and §6.1.

## 0. Where the tree stands

Measured after SET-DS2 landed 926:

| quantity | current reading |
|---|---:|
| D–S demand (`frontier --ds`) | **44 rows / 27,302 lines** |
| ready shelf | 2 rows: `ModularCurve.diamond_mul_coordDet_eq_of_basis_rationalTateModule_jH` (420) and `ModularCurve.exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf` (302) |
| leaves block | the two `TateCurve` rows (471 / 247), still outside the route |
| landed 926 | `ModularCurve/TateModule/SimilitudePairing.lean`, 926 lines, `sorry`-free |

The three ladder headlines and their pin prerequisites that are **not** in the tree:

```
727  ModularCurve.exists_galoisRepAdic_charpoly_frobenius_of_heckeDiamondChar        727 pin lines
319  CuspForm.IsEigenformWith.exists_galoisRepAdic_charpoly_frobenius_eq_and_isUnramifiedAt  319
455  DeligneSerre.exists_residual_galoisRep_charpoly_frobenius_eq_of_weightTwo_hecke_eigen   455
271  DeligneSerre.exists_residual_galoisRep_charpoly_frobenius_eq_of_weightOne_hecke_eigen   271
291  DeligneSerre.exists_galoisRep_of_weightOne_qCoeff_hecke_eigen                    291
```

The definition modules these rows import are already ported (`GaloisRep/Defs/{Adic,Residual,
MatrixRepresentation}.lean`, `ModularCurve/X1/HeckeModule.lean`,
`ModularForms/Defs/{PrimitiveFormGamma1,GammaHHecke}.lean`,
`ModularForms/EichlerShimura/PeriodOf.lean`, `ModularCurve/XH/Operators.lean`,
`GaloisRep/Defs/FrobeniusTrace.lean`). As with 926, each new module still runs the definition
gate before dispatch; no definition wave is priced here.

## 1. What 926 gives us

`ModularCurve/TateModule/SimilitudePairing.lean` proves, for `JH M H` and a prime `p`, the
existence of a nondegenerate alternating form `B` on
`TensorProduct ℤ_[p] ℚ_[p] (TateModule p (JH M H))` with:

* self-adjointness for every Hecke operator `T_ℓ` and every diamond operator `⟨d⟩`;
* the Frobenius similitude law `B (⟨ℓ⟩ σ x) (σ y) = ℓ · B x y` at an `ℓ`-Frobenius `σ`.

The `J₁(M)` specialization is already in the tree as a compatibility package:
`ModularCurve/X1/Pic0Correspondence.lean` has the additive isomorphism
`JOne M ≃+ JH M ⊥` intertwining `T_ℓ`, diamonds and the Galois action
(`pic0Congr_jOne_jH_bot_compat`), and `ModularCurve/XH/Inputs.lean` /
`ModularCurve/X1/Inputs.lean` prove the two input bundles unconditionally
(`heckeDiamondInputsHAll`, `heckeDiamondInputsAll`). The rational Tate-module
vocabulary (`RationalTateModule`, `rationalHeckeRepOne`, `rationalHeckeAlgebraOne`,
`rationalHeckeOne`, `rationalDiamondOne`, `RationalRankTwoNebentypusOf`) and the
adjacent facts (`rep_tateModule_jOne_comm`, `heckeDiamondCommuteBar`,
`moduleFinite_padicInt_tateModule_jOne`,
`JOne.exists_finiteDimensional_smul_eq_self_of_torsion`) are ported in
`ModularCurve/X1/{JZeroTateModule,HeckeModule,TorsionDefinedOver}.lean`,
`ModularCurve/{HeckeDiamondCommute,TateModuleFiniteness}.lean`.

So the new work is not the pairing; it is the **Eichler–Shimura congruence**, the
**weight-two eigenpacket dimension**, and the **assembly of 727**.

## 2. The five work packages

The estimates are the plan's scoping numbers; the *asset-adjusted* column records where the port
already carries a large part and the number should be re-measured by the dispatch's
`port_advise`/scout rather than reserved blindly.

| WP | target | plan estimate | asset-adjusted note | biggest risk |
|---|---|---:|---|---|
| 1 | good-reduction Eichler–Shimura congruence on `V_p(J₁(M))` | 350–500 | the Kummer/Hensel engine is **already ported**; the missing part is the `ConstantReduction` wrapper rows and the ordinary-support/connected–étale argument (raw pin rows 1,329 lines; re-price) | moving divisors off cusps and supersingular `j ∈ 𝔽_{ℓ²}` / connected–étale split |
| 2 | minimal-level multiplicity one + Weight-2 Hodge / `dim_K W₀ = 2` | 250–350 | **substantially pre-paid**: newform decomposition, multiplicity one, Weight-2 cohomology and the Hecke-diamond algebra are already ported (see §3) | packaging `V_p(J₁) ⊗ ℂ ≅ S₂ ⊕ conj S₂` and the Rosati/non-degeneracy bridge |
| 3 | assemble 727 from 926 + `W₀` | 200–250 | charpoly engine `LinearMap.charpoly_eq_of_quadratic_of_det` already ported; 926 supplies the pairing | the arbitrary-character statement of 727, not just an eigenform |
| 4 | 319 + 455 + 271 | 550–650 | **substantially pre-paid**: Lifting, semisimple criterion, complete-DVR integral closure and coefficient-ring rows are ported (see §4); 319's pin prerequisite 536 is the fork | row 536 / 302 / 875 if the direct eigenvalue-character route fails |
| 5 | 291 | 150–250 | all non-residual premises already ported (`QCoeffDensity`, `QCoeffGrowth`, `NatCardRange`, `Assembly`, `Irreducibility`, `slash_eq_dirichlet_smul`, `finite_range_of_factorsThroughFiniteLevel`) | only the assembly and small helpers remain |
| | **total new Lean after 926** | **~1,500–2,000** | plan upper bound; §3–§4 move several rows from "new" to "re-use" | |

## 3. WP1 — Good-reduction Eichler–Shimura congruence on `V_p(J₁(M))`

**Mathematical statement to build.** For a prime `ℓ ∤ M`, `p ≠ ℓ`, there is a reduction
identification of the `p`-power torsion of `J₁(M)` over `ℚ̄` with that of its reduction over
`𝔽̄_ℓ`, equivariant for `T_ℓ`, `⟨ℓ⟩` and `σ = Frob_ℓ`, and the inertia at `ℓ` acts trivially
(unramifiedness). On the rational Tate module this yields

`T_ℓ = ⟨ℓ⟩ σ + ℓ σ^{-1}`

(or equivalently the quadratic relation `σ² - (⟨ℓ⟩^{-1} T_ℓ) σ + ⟨ℓ⟩^{-1} ℓ = 0` in the form the
later modules consume). The geometric heart is to represent any `p^n`-torsion class by a degree-0
divisor supported on the ordinary locus (away from cusps and the supersingular `j ∈ 𝔽_{ℓ²}`), and
to split the `ℓ + 1` cyclic subgroups of the lifted `ℓ`-torsion of the elliptic curve into the one
connected kernel (`Frob_ℓ`) and the `ℓ` étale kernels (`⟨ℓ⟩ Frob_ℓ^{-1}`).

**Already in the tree**

* reduction of the `q`-expansion function field at a valuation `A ∣ ℓ`:
  `ModularCurve/Defs/QExpReductionModL.lean` (`ReductionInputsQExpModL`,
  `reductionQExpModL`), `ModularCurve/ConstantReductionQExp.lean`
  (`exists_constantReduction_pic0Map_eq_reductionQExpModL`),
  `ModularCurve/Reduction/QExpModL.lean`
  (`reductionInputsQExpModL_of_finrank_le_of_genusFF_eq`);
* Frobenius/inertia compatibility of reduction on `J_H`: `ModularCurve/Reduction/JHGalois.lean`
  (`reductionQExpModL_gammaH_smul_of_isFrobeniusAt`,
  `reductionQExpModL_gammaH_smul_eq_self_of_mem_inertiaSubgroupIn`, rows 441 and 182) — this is
  stated for `J_H` on `q`-expansion reduction and is the closest existing form of the needed
  Frobenius/inertia clause;
* `q`-expansion Frobenius machinery: `ModularCurve/Frobenius/{Defs,ModL,QExpModL}.lean`;
* constant/place reduction of curves and divisors: `AlgebraicCurve/ConstantReduction.lean`,
  `AlgebraicCurve/ConstantReductionCorrespondence.lean`,
  `AlgebraicCurve/DivisorPlaceReduction.lean`,
  `AlgebraicCurve/RegularProlongationRetraction.lean`,
  `AlgebraicCurve/Genus/PlaceReductionRiemannRoch.lean` (Riemann–Roch dimension does not grow
  under a place reduction — the base of the moving-divisor argument);
* elliptic-curve reduction and torsion: `WeierstrassCurve/Reduction/*`
  (`ReduceHomSurjective.lean`, `InertiaReduction.lean`, `Point.lean`, `ZeroComponent.lean`),
  `Elliptic/TorsionZMod.lean`;
* finite torsion is defined over a number field: `ModularCurve/X1/TorsionDefinedOver.lean`
  (row 254), which supplies the input for unramifiedness outside finitely many primes;
* the `J₁ = J_H(⊥)` dictionary: `ModularCurve/X1/Pic0Correspondence.lean`; inputs:
  `ModularCurve/XH/Inputs.lean`, `ModularCurve/X1/Inputs.lean`.

**New, not in the tree**

1. A **torsion-specialization / injectivity theorem** for reduction of `J_H(M)` (and `J₁(M)`
   via transport) at `ℓ ∤ M` on prime-to-`ℓ` torsion. The port has `ConstantReduction` and
   `ConstantReduction.pic0Map` (`AlgebraicCurve/ConstantReduction.lean`), but no torsion or
   injectivity theorem there. **The Kummer/Hensel engine is already ported**: the scout found
   `RegularProlongation.exists_pow_eq_of_residue_eq_pow_of_finrank_eq_of_krullDimLE_one`
   (`AlgebraicCurve/Genus/ResiduePowerKrullDim.lean`) plus `ConstantReduction.toRegularProlongation`
   and `Pic0.exists_nsmul_eq`; no new Hensel/completion/Kummer-cover lemma is needed. What is
   missing is the wrapper row: the three `ConstantReduction` residue helpers
   (`exists_transcendental_residue` 142, `finiteDimensional_and_finrank_adjoin_residue_le` 200,
   `exists_transcendental_residue_finrank_adjoin_eq_of_isGood` 607 in the pin's `S_` lines), the
   injectivity theorem
   `ConstantReduction.eq_zero_of_nsmul_eq_zero_of_pic0Map_eq_zero_of_isAlgClosed` (189), and the
   companion `exists_nsmul_eq_zero_and_pic0Map_eq_of_nsmul_eq_zero` (191, which also needs
   positive-characteristic/cardinality rows not under those names in the port). The injectivity
   row needs extra port-side hypotheses `[CharZero L]` and `[Ring.KrullDimLE 1 A]` on top of the
   pin's `[IsAlgClosed L]`; both hold for `L = AlgebraicClosure ℚ`
   (`ValuationSubring.krullDimLE_one_of_isAlgebraic_rat`). `IsAlgClosed (ResidueField A)` is a
   theorem (`ValuationSubring.isAlgClosed_residueField`), not a global instance — supply it with
   `haveI`. In the `q`-expansion application `R.IsGood` comes from the `hgen` input to
   `reductionInputsQExpModL_of_finrank_le_of_genusFF_eq`, and `p ≠ ℓ` enters as
   `(p : ResidueField A) ≠ 0`.
   *Direction warning:* `PlaceReductionRiemannRoch` has the right-looking upper row
   `exists_finset_finrank_riemannRochSpace_mapDomain_placeReduction_le`, but its exceptional
   finite set `S` depends on the divisor `D`, so it is not a fixed-`ℓ` injectivity theorem; the
   `finrank_riemannRochSpace_le_finrank_riemannRochSpace_mapDomain_placeReduction` row is
   `original ≤ reduced` and is vacuous (`0 ≤ ...`) for a non-principal degree-zero divisor. The
   pin injectivity proof uses neither; do not base the order on that `H⁰` inequality.
2. the **ordinary-support divisor representation** (moving a degree-0 divisor off the cusps and
   off the supersingular `j ∈ 𝔽_{ℓ²}`), built from the ported Riemann–Roch/place-reduction and
   constant-field-extension layers;
3. the **connected–étale split** of the `ℓ`-isogeny correspondence on the lifted `ℓ`-torsion and
   its identification with `Frob_ℓ` and `⟨ℓ⟩ Frob_ℓ^{-1}`;
4. the **`T_ℓ = ⟨ℓ⟩ σ + ℓ σ^{-1}`** theorem and its corollary `IsUnramifiedAt ℓ` on the rational
   Tate module (or on the `J₁` representation used by 319/727).

**Risk.** This is the main new *math* step in the plan, but it is not scheme-flavoured: no Neron
model or `IgusaScheme` is needed. Use the existing constant/`q`-expansion language
(`ReductionInputsQExpModL` / `ConstantReduction` / `RegularProlongation`) and divisor/place
language. The raw pin line count for the missing `ConstantReduction` rows is 1,329 lines
(1,138 for the injectivity path without the companion), so the roadmap's 350–500 line estimate
is not the porting cost of those rows as written; the dispatch must re-price them against the
already-ported Kummer engine and helpers rather than assuming a small wrapper. The same WP is
where a direct proof needs `ℓ ≠ p` (`p` is the Tate-module prime) and `ℓ ∤ M`; both belong in
the statement from the start.

## 4. WP2 — Minimal-level multiplicity one and the weight-two eigenpacket

**Mathematical statement to build.** Given a ring homomorphism
`Λ : rationalHeckeAlgebraOne p (J₁ M) →+* K` satisfying the integrality/compatibility
hypothesis of 727, let `W_K` be the `m_Λ`-eigenspace (generalized or actual) in
`V_p(J₁(M)) ⊗_{ℚ_p} K`. After dropping to the minimal divisor `M₀ ∣ M` where the eigensystem
occurs in `S₂(Γ₁(M₀))`:

* `dim_ℂ S₂(Γ₁(M₀))[m_{Λ₀}] = 1` (the elementary `U_q` shift-average/multiplicity-one
  argument, or the ported strong-multiplicity-one theorem);
* weight-two Hodge:
  `V_p(J₁(M₀)) ⊗_{ℚ_p} ℂ ≅ S₂(Γ₁(M₀)) ⊕ \overline{S₂(Γ₁(M₀))}`;
* Rosati semisimplicity plus non-degeneracy of `B |_{W₀}` gives `dim_K W₀ = 2`.

**Already in the tree — this is the surprise of the scoping**

* newform decomposition, primitive multiplicity one, and eigenpacket level-lowering:
  `ModularForms/NewformDecomposition.lean`,
  `Hecke/WeightTwoNewformDecomposition.lean`,
  `ModularForms/PrimitiveFormLevelReduction.lean`,
  `Hecke/WeightTwoSMO.lean`,
  `ModularForms/Defs/PrimitiveFormGamma1.lean` (`IsEigenformWith`, `IsPrimitiveForm`,
  `EigenpacketOccursAt`), `ModularForms/PrimitiveFormExistence.lean`,
  `ModularForms/PrimitiveFormBasis.lean`, `Hecke/WeightTwoPrimitiveBasis.lean`;
* the joint-eigenspace multiplicity-one theorem for weight two:
  `CuspForm.nonempty_basis_fin_one_gammaH_and_finrank_eigenspace_eq_one`
  (`Hecke/WeightTwoMultiplicityOne.lean`), and `CuspForm.eq_smul_of_isPrimitiveForm_of_qCoeff_hecke_eigen`
  (`ModularForms/NewformDecomposition.lean`);
* the weight-two Eichler–Shimura and dimension-two eigenspace rows:
  `CohCarrier.exists_eichlerShimura_H1_gammaH` and
  `CohCarrier.nonempty_basis_fin_two_parabolicHoms_gammaH_and_finrank_eigenspace_eq_two`
  (`Hecke/WeightTwoCohomology.lean`);
* the Hecke–diamond algebra on `S₂(Γ₁(M))` and its injectivity:
  `ModularCurve/X1/HeckeDiamondCuspForm.lean`
  (`exists_injective_ringHom_adjoin_heckeDiamondGenBar_cuspForm`, row 767);
* the period-lattice / differential dictionary:
  `ModularCurve/Period/PeriodLatticeBasis.lean`
  (`finrank_periodLatticeOf_eq_two_mul_finrank_cuspForm`,
  `exists_basis_periodLatticeOf_linearIndependent_real_span_eq_top_of_isCongruenceSubgroup`),
  `ModularCurve/Period/CuspFormDifferentialGammaH.lean`,
  `ModularForms/EichlerShimura/*`, `ModularCurve/Period/PeriodMapHecke.lean`;
* the rational Tate module and Hecke algebra:
  `ModularCurve/X1/JZeroTateModule.lean`, `ModularCurve/X1/HeckeModule.lean`,
  `ModularCurve/X1/Pic0Correspondence.lean`, `ModularCurve/TateModuleFiniteness.lean`.

**New, not in the tree**

1. the **minimal-level extraction** `M₀ ∣ M` for an arbitrary `Λ` (the port has primitive
   forms/newform decomposition and `EigenpacketOccursAt`; the exact "drop to the minimal level
   where the eigensystem occurs" statement for the rational Hecke algebra must be assembled);
2. a packaged **`V_p(J₁) ⊗ ℂ ≅ S₂ ⊕ conj S₂`** (the port has the complex Eichler–Shimura map
   and the period dictionary, but not this `p`-adic-to-complex eigenpacket bridge);
3. **Rosati semisimplicity** of the Hecke action on `W₀` and the **non-degeneracy of
   `B |_{W₀}`** (926 gives non-degeneracy on the whole rational Tate module; restricting to the
   `m_Λ`-eigenspace is the new linear algebra);
4. the **`dim_K W₀ = 2`** theorem for the arbitrary `Λ` of 727's statement.

Because items 2–4 are genuinely new, do not assume the whole WP is free; re-price it with a
scout. But the multiplicity-one and Hodge theorems already landed, so the plan's 250–350-line
estimate is conservative rather than optimistic.

## 5. WP3 — Assemble 727 from 926 + `W₀`

**Statement of record.** `ModularCurve.exists_galoisRepAdic_charpoly_frobenius_of_heckeDiamondChar`:
for `M p`, `O` a DVR, `K = Frac O`, `i₀ : ℤ_[p] →+* O` with `p` in the maximal ideal, and
`Λ : rationalHeckeAlgebraOne p (J₁ M) →+* K` compatible with `i₀`, there is an adic Galois
representation `ρ : GaloisRepAdic O` whose Frobenius characteristic polynomial at every
`ℓ ∤ M p` is `X² - (d a) X + d ℓ`, and which is unramified at every `ℓ ∤ M p`.

**Already in the tree**

* 926's `SimilitudePairing.core` and its `adjoint_T`, `adjoint_dia`, `simil`, `twist_data`
  (this is the input replacing the pin's `rationalRankTwoNebentypus_family` and
  `frobeniusQuadratic_tateModule_jOne`);
* `LinearMap.charpoly_eq_of_quadratic_of_det` (`Algebra/CharpolyOfQuadratic.lean`);
* `GaloisRepAdic`, its residual/base-change API (`GaloisRep/Defs/Adic.lean`), and
  `GaloisRep/AdicCharpoly.lean`;
* `ModularCurve/X1/HeckeModule.lean` (`rationalHeckeAlgebraOne`, `rationalHeckeOne`,
  `rationalDiamondOne`, `rep_tateModule_jOne_comm`), `ModularCurve/HeckeDiamondCommute.lean`,
  `ModularCurve/TateModuleFiniteness.lean`, `ModularCurve/X1/TorsionDefinedOver.lean`;
* `ModularCurve/X1/Pic0Correspondence.lean` and the two `Inputs` bundles for transferring the
  `J_H` pairing to `J₁` (and the `H = ⊥` specialization).

**New** — the 727 module itself (the charpoly/Frobenius/unramified assembly over 926 and `W₀`),
including the O-lattice construction (`GaloisRepAdic` requires a free finite `O`-module with a
continuous Galois action; the pin builds it from a Galois-stable lattice inside a two-dimensional
`K`-space). The statement quantifies over an arbitrary compatible `Λ`, so the `W₀` of WP2 is the
eigenspace for that `Λ`, not merely the one produced by a weight-two form. The 926 pairing supplies
the self-adjointness and similitude; WP1 supplies the Frobenius relation/unramifiedness; WP2
supplies the two-dimensionality.

## 6. WP4 — 319, 455, 271

### 6.1 Row 319 and the row-536 fork

Row 319 (`CuspForm.IsEigenformWith.exists_galoisRepAdic_charpoly_frobenius_eq_and_isUnramifiedAt`)
in the pin uses `CuspForm.IsEigenformWith.exists_ringHom_rationalHeckeAlgebraOne_mul_eq` (row
536, 536 pin lines, **unported**) to read off a character `Λ` of the rational Hecke algebra from
a weight-two eigenform. That row in turn cites two unported rows:

```
536  CuspForm.IsEigenformWith.exists_ringHom_rationalHeckeAlgebraOne_mul_eq   (536)
  ├─ 302  ModularCurve.exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf (302; ready shelf)
  └─ 875  ModularCurve.linearIndependent_rationalHeckeRepOne_of_linearIndependent (875)
```

Porting the pin's 319 proof as written therefore costs 302 + 875 + 536 = **1,713 lines** before
row 319, over the plan's 600–900-line post-727 budget. **Scout verdict (§10): no direct bypass
from the current tree was found.**
`ModularCurve.rationalHeckeAlgebraOne p (JOne M)` is definitionally
`Algebra.adjoin ℚ_[p] (Set.range (rationalHeckeRepOne p J))` in
`Module.End ℚ_[p] (RationalTateModule p J)`; there is **no** packaged isomorphism to
`T_ℚ ⊗[ℚ] ℚ_p`, no `T_ℚ`, and no faithfulness theorem. The pin 536 proof splits into:

* `hrel_jOne`: polynomial relations of the integral Hecke/diamond operators on `J₁(M)` agree
  with the eigenform eigenvalues — available from the ported row 767
  (`exists_injective_ringHom_adjoin_heckeDiamondGenBar_cuspForm`) and the
  `IsEigenformWith`/`q`-expansion API;
* `hfaith`: the faithfulness/linear-independence half — this **is** pin row 875, whose current
  proof needs the unported algebraic uniformization row 302. The ported complex row 817
  (`exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf`)
  is for `Pic0 ℂ`, not `JH M H` over `ℚ̄`, and has no algebraic-to-complex comparison in the
  port; it cannot substitute for 302 as the tree stands.

WP2/WP3's `W₀`/`m_Λ` construction does **not** remove this: 727's statement still takes a ring
hom on `rationalHeckeAlgebraOne`, and constructing one from an eigenpacket would itself need
the missing faithfulness. The smallest new statement is therefore 875 (or its single-generator
kernel form `ker (rationalHeckeRepOne ...) = Ann`, equivalently the base-change isomorphism on
`rationalHeckeAlgebraOne`), and then 536. The direct 319 order must either port 302 + 875 + 536
(1,713 lines, with 302 already on the ready shelf) or prove a genuinely new, shorter
faithfulness/base-change theorem; no such shortcut is currently in the tree. A scout for that
shorter proof is the first step of the 319 order.

**Other assets for 319 already in the tree**

* `ModularForms/Defs/PrimitiveFormGamma1.lean` (`IsEigenformWith`, Hecke/diamond eigenvalue
  consequences), `ModularForms/CoefficientRing.lean` (`fg_adjoin_qCoeff`),
  `ModularForms/HeckePrelude.lean`, `ModularForms/QCoeff.lean`;
* the commutative-algebra prerequisites of the pin `main`:
  `RingTheory/IntegralClosure/CompleteDVR.lean`
  (`integralClosure.finite_and_isDiscreteValuationRing_and_isAdicComplete_maximalIdeal`),
  `FieldTheory/AdjoinExtension.lean`
  (`RingHom.finiteDimensional_adjoin_range_of_finite_of_forall_mem_range`),
  `NumberTheory/NumberField/IntegralAdeles.lean`
  (`isAdicComplete_adicCompletionIntegers`), `Algebra/FiniteAlgebraComplete.lean`,
  `NumberTheory/AdelicHaar/Local.lean` / `NumberTheory/NumberField/Completion/Finite.lean`
  (`finite_residueField_adicCompletionIntegers`);
* the adic Galois representation API: `GaloisRep/Defs/Adic.lean`, `Elliptic/TateModule.lean`
  (`padicIntToRing`, `isLocalHom_padicIntToRing`; the pin's `padicIntToRing_injective` is not in
  the tree under that name and is a small new helper);
* 727 (WP3), `moduleFinite_padicInt_tateModule_jOne`, `heckeDiamondInputsAll`,
  `heckeDiamondCommuteBar`.

**New** — row 319 itself and its local helpers (`coefficientRing`, `padicIntToRing_injective`,
`exists_pow_eq_one`, `isUnit_map_of_pow_eq_one`), expected small once 727 and the `Λ` construction
are available; plus the `Λ` construction (direct or via 536).

### 6.2 Row 455

Row 455 (`DeligneSerre.exists_residual_galoisRep_charpoly_frobenius_eq_of_weightTwo_hecke_eigen`)
is the residual representation attached to a weight-two eigenform. Its pin premises are already
ported:

* `CuspForm.exists_isPrimitiveForm_of_hasNebentypus_qCoeff_hecke_eigen`
  (`ModularForms/PrimitiveFormExistence.lean`);
* `CuspForm.IsEigenformWith.fg_adjoin_qCoeff` (`ModularForms/CoefficientRing.lean`);
* `GaloisRep.exists_isSemisimpleRepresentation_charpoly_map_eq_of_trace_det_frobenius_mem_range`
  (`GaloisRep/SemisimpleCriterion.lean`);
* `isAdicComplete_adicCompletionIntegers`, `finite_residueField_adicCompletionIntegers`,
  `GaloisRep` residual/matrix representation API (`GaloisRep/Defs/Residual.lean`,
  `GaloisRep/Defs/MatrixRepresentation.lean`, `GaloisRep/RepLift.lean`).

**New** — the 455 statement and its local algebra (`exists_coefficientRing`,
`exists_matrixRep_of_galoisRepAdic`, `isIntegral_dirichlet`, `solution'`), expected close to the
plan's ~150 lines once 319 is available.

### 6.3 Row 271

Row 271 (`DeligneSerre.exists_residual_galoisRep_charpoly_frobenius_eq_of_weightOne_hecke_eigen`)
is the weight-one residual row. Its pin proof is *much* thinner over the port than its line count
suggests, because the weight-one → weight-two lifting row is already ported:

* `DeligneSerre.exists_weightTwo_hecke_eigen_reduction_eq_of_weightOne_hecke_eigen`
  (`DeligneSerre/Lifting.lean`, 1,113 lines already landed; it contains the weight-one Eisenstein
  series construction, the `ℓ = 2`/odd branches and the relèvement engine);
* `CuspForm.exists_gamma1_qCoeff_eq_ite_coprime` (`ModularForms/AtkinLehnerLowering.lean`);
* 455 (previous WP) and the residual/quotient API.

**New** — the 271 statement, its local depletion/change-level/q-coefficient helpers (pin
`qCoeff_zero_eq_zero`, `qCoeff_mem_of_coprime`, `changeLevel_mem`, `depleted_*`) and the final
assembly. The plan's mention of constructing `E_{1,ω^{-1}}` and a DVR lifting lemma is already
inside the ported `Lifting` row for the general finite residue field `κ`, so do not rebuild it;
reuse `exists_weightTwo_hecke_eigen_reduction_eq_of_weightOne_hecke_eigen`. (The existing
`ModularForms/WeightOne/EisensteinChiNegThree.lean` remains the pattern for weight-one Eisenstein
series if a specialized statement is ever needed, not a new dependency.)

## 7. WP5 — Row 291

**Statement.** `DeligneSerre.exists_galoisRep_of_weightOne_qCoeff_hecke_eigen` (291) is the
complex `GL₂` representation attached to a normalized weight-one Hecke eigenform `f`: finite-level
factorisation, irreducibility, and Frobenius trace/det at every `p ∤ N`.

**Already in the tree — every non-residual premise**

* `DeligneSerre.exists_finset_qCoeff_mem_of_upperDensity_le_of_weightOne_hecke_eigen`
  (`DeligneSerre/QCoeffDensity.lean`);
* `DeligneSerre.exists_tsum_norm_qCoeff_sq_mul_rpow_le_log_of_weightOne_hecke_eigen`
  (`DeligneSerre/QCoeffGrowth.lean`);
* `DeligneSerre.exists_subalgebra_qCoeff_mem_forall_ringHom_exists_qCoeff_eq_of_weightOne_hecke_eigen`
  (`DeligneSerre/CoefficientRing.lean`);
* `DeligneSerre.exists_natCard_range_le_of_charpoly_frobenius_mem_of_upperDensity_le`
  (`DeligneSerre/NatCardRange.lean`);
* `DeligneSerre.exists_galoisRep_complex_trace_frobenius_eq_of_forall_residual`
  (`DeligneSerre/Assembly.lean`);
* `DeligneSerre.isIrreducible_matrixRepresentation_of_tsum_norm_trace_sq_le_log_of_odd`
  (`DeligneSerre/Irreducibility.lean`);
* `CuspForm.slash_eq_dirichlet_smul_of_qCoeff_hecke_eigen`
  (`ModularForms/HeckeEigenNebentypus.lean`);
* `finite_range_of_factorsThroughFiniteLevel` (`GaloisRep/Prelude.lean`);
* `ModularForms/WeightOne/Gamma1Basis.lean` (the `Γ₁` integral/slash/`f^σ` packages behind the
  weight-one coefficient analysis).

**New** — row 291 itself, the residual weight-one row 271 as its only missing premise, and the
small local helpers of the pin's `S_` file (`apply_neg_one_eq`, `exists_finite_adjoin_root`,
`mem_of_pow_eq_one`, `dirichlet_mem`) which are not present in the tree under those names. The
plan's 150–250 lines is the right order of magnitude; this is mainly an assembly.

## 8. Cross-cutting assets and pitfalls

**Use, do not redo**

* `ModularCurve/Period/ModularUniformization.lean` already proves the complex uniformization row
  817 (`exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf`);
  `ModularCurve/Period/{ModularUniformizationBase,Pic0Equivariance,PeriodLatticeComparison,
  PeriodDictionary}.lean` supply the complex Pic⁰/period dictionary. They are the complex
  counterpart of the algebraic `JH` map used by 302; do not confuse `Pic0 ℂ (XH M H)` with
  `JH M H = Pic0 ℚ̄ (xHFunctionFieldBar M H)` when building the `V_p(J₁)` bridge.
* `Hecke/WeightTwoCohomology.lean` and `Hecke/WeightTwoMultiplicityOne.lean` already carry the
  hard multiplicity/Hodge statements of WP2; import them rather than re-proving the
  `U_q`-divisor string or the Eichler–Shimura map.
* `DeligneSerre/Lifting.lean`, `DeligneSerre/CoefficientRing.lean`,
  `DeligneSerre/QCoeffGrowth.lean`, `DeligneSerre/QCoeffDensity.lean`, `DeligneSerre/Assembly.lean`,
  `DeligneSerre/Irreducibility.lean`, `DeligneSerre/NatCardRange.lean` are landed and wired.
* The `J₁ ≃ J_H(⊥)` transfer, both Inputs bundles, `heckeDiamondCommuteBar`,
  `rep_tateModule_jOne_comm`, `moduleFinite_padicInt_tateModule_jOne` and
  `JOne.exists_finiteDimensional_smul_eq_self_of_torsion` are landed; the 727 order should be a
  new module above these, not an edit of them.

**Pitfalls**

1. **The arbitrary `Λ` in 727.** 727 quantifies over every compatible `Λ`, not only characters
   coming from a weight-two eigenform. WP2's `dim_K W₀ = 2` must be proved for the `m_Λ`-eigenspace
   of an arbitrary `Λ` (with minimal-level reduction `M₀ ∣ M` doing the work).
2. **The 319/536 fork.** The pin's 319 proof needs row 536, which needs ready row 302 and
   unported row 875. The scout found no direct bypass from current assets: no `T_ℚ`, no
   `T_ℚ ⊗ ℚ_p ≅ rationalHeckeAlgebraOne` iso, no faithfulness theorem, and row 817 is complex
   `Pic0 ℂ`, not algebraic row 302. Porting 302 + 875 + 536 is 1,713 lines; a shorter new
   faithfulness proof is the alternative and must be scouted. Do not silently let 319 pull in
   1,713 lines or claim `rationalHeckeAlgebraOne` is already a base change.
3. **Good reduction without a Neron model.** The port's good-reduction assets are
   constant/`q`-expansion reduction and divisor/place reduction; the Kummer/Hensel engine
   (`RegularProlongation.exists_pow_eq_of_residue_eq_pow_of_finrank_eq_of_krullDimLE_one`) is
   already ported. Keep WP1 at the `ReductionInputsQExpModL` / `ConstantReduction` /
   `RegularProlongation` level; do not add a Neron model or use the vacuous
   `H⁰`-semicontinuity direction.
4. **Do not import Petersson.** The weight-two multiplicity-one and cohomology rows are already
   ported without it; the plan's "zero Petersson" constraint is consistent with reusing them.
5. **No `maxHeartbeats` transcription.** Existing modules such as
   `ModularCurve/Period/PeriodMapHecke.lean` carry legacy high caps; new modules follow the
   project edit-loop discipline (200,000, no `set_option maxHeartbeats`), carving private helpers
   if needed.
6. **Statement checker/gates.** Each new module still needs `spec-pin:` wiring, `check_port`,
   `scaffold_audit`, `#print axioms`, `dedup`, `move_dead`, and a locked per-module build. The
   definition gate must read 0 missing before each dispatch.

## 9. Suggested dispatch order and gates

1. **WP4 decision (2026-12-25): mechanical port, no faithfulness fork.** Port 302 → 875 → 536
   mechanically; do not spend WP4 on a new shorter 319 faithfulness proof. The negative-EV
   analysis and the already-settled `V_p(J₁) ⊗ ℂ ≅ S₂ ⊕ conj S₂` bridge are recorded in §28.
2. **WP1** — port the `ConstantReduction` residue helpers and prime-to-`ℓ` injectivity first
   (using the ported Kummer engine and `[CharZero L] [Ring.KrullDimLE 1 A]`), then the
   ordinary-support/connected–étale proof of `T_ℓ = ⟨ℓ⟩ σ + ℓ σ^{-1}` and unramifiedness.
3. **WP2** — minimal-level/eigenpacket module(s), reusing the ported Weight-2 assets.
4. **WP3** — 727 module, above 926 + WP1 + WP2.
5. **WP4** — 319 (via the decided `Λ` route), then 455, then 271 (reusing `DeligneSerre/Lifting.lean`).
6. **WP5** — 291 assembly over 271 + the already-ported non-residual premises.

The gates are the ones the landed sets use: `0 mismatched / 0 missing` in `check_port`,
`scaffold_audit` complete, clean `#print axioms`, no `sorry`, zero-warning module build under
`LEAN_NUM_THREADS=3 timeout 110 flock /tmp/flt.lock lake build <module>`, and a short note in this
file (and in `TOPIC-remainder-top-down.md`) at each landing with the measured numbers. The
`TateCurve` leaves and the `XMult` column stay untouched throughout; the route is done when 291
lands with no new `TateCurve` or Petersson import.

## 10. Scout findings (direct 319 prerequisites)

The scratch scout (untracked; its report is not cited here) settled the two questions:

**A. Prime-to-`ℓ` torsion injectivity.** Missing in the port: `ConstantReduction` has the
structure and `pic0Map`, but no torsion/injectivity theorem; the pin has the exact row
`ConstantReduction.eq_zero_of_nsmul_eq_zero_of_pic0Map_eq_zero_of_isAlgClosed` (189 lines) and
the companion surjectivity row (191 lines). The Hensel/Kummer-cover lemma is **not** new — it is
already `RegularProlongation.exists_pow_eq_of_residue_eq_pow_of_finrank_eq_of_krullDimLE_one`
(`AlgebraicCurve/Genus/ResiduePowerKrullDim.lean`). The missing work is the three
`ConstantReduction` residue helpers (142 + 200 + 607 pin lines) and the wrappers. The ported
`Ring.KrullDimLE 1` and `CharZero` hypotheses are available for `AlgebraicClosure ℚ`. The
`H⁰`-Riemann–Roch inequality is not the route: the reduced≤original row has a `D`-dependent
exceptional set, and the original≤reduced row is vacuous for non-principal degree-zero divisors.
State the injectivity on `JH M H` and transport to `JOne M` (or directly at `H = ⊥`); `p ≠ ℓ`
appears as `(p : ResidueField A) ≠ 0`.

**B. `rationalHeckeAlgebraOne` base change / direct 319 character.** `rationalHeckeAlgebraOne`
is definitionally `Algebra.adjoin ℚ_[p] (range rationalHeckeRepOne)` in
`End_{ℚ_p}(V_p(J₁(M)))`; there is no `T_ℚ`, no base-change isomorphism, no faithfulness, and no
ℚ-homology representation compared to `JOne`. Pin 536 splits into available `hrel` (row 767 +
eigenform API) and missing `hfaith` = row 875; row 875's current proof needs unported row 302,
and the ported complex row 817 is `Pic0 ℂ`, not `JH` over `ℚ̄`, with no algebraic-to-complex
comparison. So no direct 319 bypass from current WeightTwo/Period assets was found; the route is
to port 302 + 875 + 536, or prove a new shorter faithfulness/base-change theorem (the next
scout). The proposed injectivity, companion, 875 and 536 statements were typechecked in the
scratch probe with port names; only `sorry`-probe warnings were emitted.

The two corrections to the roadmap are therefore: (i) WP1's new work is the
`ConstantReduction` wrappers plus the ordinary-support/connected–étale argument, not a new
Hensel/Kummer engine; (ii) the direct 319 character is not currently constructible from the
landed assets alone, and the 302/875/536 fork is now a priced decision (§6.1).

## 11. WP1 reduction engine — landed

The prime-to-`ℓ` torsion reduction engine of WP1 has landed as
`FLTForHuman/AlgebraicCurve/Genus/ConstantReductionTorsion.lean` (995 lines), above the ported
Kummer/Hensel root-lifting engine; no new Hensel/completion lemma was needed.

| item | reading |
|---|---|
| module | `AlgebraicCurve/Genus/ConstantReductionTorsion.lean`, 995 lines |
| declarations | 5 public helper rows (`linearIndependent_of_linearIndependent_residue'`, `exists_not_mem_place`, `transcendental_of_not_mem_place`, `exists_transcendental_residue'`, `finiteDimensional_and_finrank_adjoin_residue_le'`) + the 4 public headlines (`exists_transcendental_residue`, `finiteDimensional_and_finrank_adjoin_residue_le`, `exists_transcendental_residue_finrank_adjoin_eq_of_isGood`, `eq_zero_of_nsmul_eq_zero_of_pic0Map_eq_zero_of_isAlgClosed`) + private pin blocks |
| injectivity shape | the pin declaration with `[CharZero L]` and `[Ring.KrullDimLE 1 A]` added (port's `_of_krullDimLE_one` engine); both hold at `L = AlgebraicClosure ℚ`. Pin source parked in `Reserve/ModularForms/PortOwnedSpecPins.lean`, `own:` marker in `spec/decl_markers.tsv`, Entry 12 in [../TOPIC-interface-changes.md](../TOPIC-interface-changes.md) |
| `check_port --force` | **8 ok, 0 mismatch, 0 missing, 1 own, 0 kw** |
| `scaffold_audit` | **complete** — 22 pin public declarations, 30 port declarations, 10 satisfied by import closure |
| `#print axioms` | four headlines + five public helpers: `[propext, Classical.choice, Quot.sound]` only |
| `dedup` / `move_dead` | 0 duplicate clusters / 0 declarations, 0 lines |
| module build | locked `LEAN_NUM_THREADS=3 timeout 110 flock /tmp/flt.lock lake build FLTForHuman.AlgebraicCurve.Genus.ConstantReductionTorsion` — exit 0, target built, no warnings from this module; edit loop silent |

The three residue helper rows keep the pin's statements (three wired `Theorems/`+`S_` pairs stay
in the module header); the injectivity row's pin sources are the only parked wire. The proof of
the 607-line residue helper replaces the pin's two unported genus/riemannRoch premises with the
ported `riemannRoch_and_constantsAreBase` + `genus_eq_genusFF` route (no blocker). WP1's remaining
work is now the ordinary-support divisor representation, the connected–étale split and the
`T_ℓ = ⟨ℓ⟩ σ + ℓ σ⁻¹` theorem/unramifiedness on top of this engine.

## 12. WP1 congruence blocker — the missing genus-equality cluster

The next WP1 module (`EichlerShimuraCongruence`, the two pin headlines
`rep_tateModule_jOne_eq_self_of_mem_inertiaSubgroupIn` and
`frobeniusQuadratic_tateModule_jOne`) was scoped and started but stopped at a genuine port blocker.
Eight independent public helper rows were implemented and typechecked in the scratch draft
(`ModularCurve.conjAlgHom`, `conjAlgHom_apply`,
`arithmeticRingAut_comm_of_isBaseChangeAutOf`,
`arithmeticGalois_mul_ofAlgAut_baseChangeAut`, `smul_diamondOneBar`,
`reductionQExpModL_smul_eq_of_eq`, `D2_gamma1`, `map_quadratic_eq_zero`); nothing was landed.

The blocked rows are:

* `ModularCurve.exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd`
  (S 51 lines), whose proof needs
  `ModularCurve.genusFF_gammaH_residueField_eq_of_not_dvd` (S 57 lines), which in turn needs
  `ModularCurve.genusFF_xHFunctionFieldC_eq_genusFF_xHFunctionFieldBar_of_not_dvd` (S 267)
  and `ModularCurve.genusFF_xHFunctionFieldBar_le_genusFF_xHFunctionFieldC_of_not_dvd` (S 689);
* `ModularCurve.reductionQExpModL_gammaH_heckeOperatorHAlong` (S 566) and its `Γ₁` corollary
  `ModularCurve.reductionQExpModL_gamma1_heckeOperatorOneBar`.

These block `reductionInputsQExpModL_of_eq`, `eq_zero_of_reductionQExpModL_eq_zero_of_eq`,
`smul_eq_self_of_nsmul_eq_zero_of_eq`, `D1_gamma1`, `D4_gamma1`, `torsion_key`, and both
headlines. In particular the landed `ConstantReductionTorsion` injectivity theorem still needs
`R.IsGood`, which for the q-exp reduction is supplied by the missing genus equality.

**Why we do not port them.** `frontier.py --target` on the missing genus equality reads **24
needed nodes / 18,661 lines**, including
`WeierstrassCurve.exists_algEquiv_map_eq_of_addOrderOf_eq_of_transcendental_j`,
`ModularCurve.exists_orbitMap_torsionOrbit_places_qExpFunctionFieldC_gammaH`, the
`isGalois_ord_dvd_{six,twelve}`, `ord_census`, `two_mul_index_le_sum_ordDiff_D_add_natCard_doubleCoset`
and the other `TateCurve`/`WeierstrassCurve`-linked rows; the Hecke reduction row reads **27 needed
nodes / 19,335 lines**. Porting them re-opens exactly the `XMult`/`TateCurve` block this route is
bypassing. The decision is therefore: **leave these pin rows parked**; do not spend WP1 on the
Igusa/genus cluster.

**Consequences for the route.** WP1's reduction engine is in the tree, but the inertia and
Frobenius-quadratic headlines are now parked until either (a) a genuinely shorter direct proof of
the characteristic-`ℓ` genus equality/good-reduction input is found from existing port assets, or
(b) the route accepts the 18k–19k-line genus/census cluster (not recommended). The independent
helper draft is preserved in the worker scratch directory so the next attempt does not re-do it.
The direct route's remaining independent work packages (WP2's weight-two eigenpacket,
the coefficient-ring/lifting side of WP4, and WP5's 291 assembly) are not blocked by this cluster
and can proceed while the genus-equality question is scoped separately.

## 13. WP1 re-scope (2026-12-25): the six rows split, and no short genus bypass

Re-reading the six missing pin rows against the port's signatures (`ModularCurve/X1/TorsionDefinedOver.lean`,
`ModularCurve/Frobenius/QExpModL.lean`, `ModularCurve/Reduction/QExpModL.lean`,
`ModularCurve/Reduction/JHGalois.lean`) splits them into three genuinely different classes. Only
one class is the genus cluster; the two Hecke reduction rows are independent of it.

| missing row | pin S | what it actually needs |
|---|---:|---|
| `exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd` | 51 | the genus equality, plus already-ported `reductionInputsQExpModL_of_finrank_le_of_genusFF_eq`, `finrank_gammaH_le_finrank_gammaH_residueField_of_not_dvd` and `exists_transcendental_finiteDimensional_qExpFunctionFieldC_residueField`; ~15 lines once the equality exists |
| `genusFF_gammaH_residueField_eq_of_not_dvd` | 57 | specialization of `genusFF_xHFunctionFieldC_eq_genusFF_xHFunctionFieldBar_of_not_dvd` at `k = ResidueField A`, plus `ValuationSubring.isAlgClosed_residueField` and the ported char-`ℓ` residue-field lemma; ~10 lines |
| `genusFF_xHFunctionFieldC_eq_genusFF_xHFunctionFieldBar_of_not_dvd` | 267 | `le_antisymm` of the easy `special ≤ generic` direction (already available from `exists_regularProlongation_laurentBaseChange_qExpFunctionFieldC`, `RegularProlongation.sum_genusFF_le_of_sum_finrank_eq_of_krullDimLE_one`, `finrank_gammaH_le_finrank_gammaH_residueField_of_not_dvd`) and the hard `generic ≤ special` row |
| `genusFF_xHFunctionFieldBar_le_genusFF_xHFunctionFieldC_of_not_dvd` | 689 | **the hard Igusa inequality** (see below) |
| `reductionQExpModL_gammaH_heckeOperatorHAlong` | 566 | **not** the genus equality: the pin only took the `.1` transcendental component of the producer, which the port already has at `exists_transcendental_finiteDimensional_qExpFunctionFieldC_residueField`; the heavy `qExpand_norm_heckeBetaHBar`, `principal_le_closure_divisor_laurentIntegral_diamondAutHBar`, `qExpFrobeniusInputsModL_and_finrankAlong_of_transcendental`, `exists_qExpFrobeniusModL_eq_pow`, `pullbackAlong_apply_eq_ord`, `eq_of_agree` are all ported |
| `reductionQExpModL_gamma1_heckeOperatorOneBar` | 470 | transport of the `H = ⊥` row along `CohCarrier.GammaH_bot` and the public `pic0Congr_jOne_jH_bot_compat`; the pin's `ES1Sol` HEq helpers are already in the port (private in `X1/Pic0Correspondence.lean`) |

### 13.1 The suggested `PlaceReductionRiemannRoch` shortcut does not give the hard inequality

In the port `xHFunctionFieldBar M H` is the `AlgebraicClosure ℚ` base change of the `q`-expansion
field (the generic field), while `xHFunctionFieldC k M H` is `qExpFunctionFieldC k (GammaH M H)`
(the mod-`ℓ` special field). So the target row
`genusFF_xHFunctionFieldBar_le_genusFF_xHFunctionFieldC_of_not_dvd` reads

`g(generic) ≤ g(special)`.

The general place-reduction inequality already in the tree,
`RegularProlongation.sum_genusFF_le_of_sum_finrank_eq_of_krullDimLE_one`, gives the opposite
direction `g(special) ≤ g(generic)`, and that is exactly the easy half of the equality row. The
suggested argument from `PlaceReductionRiemannRoch` has two obstructions:

* Its field `K` is required to be `[CharZero K] [IsAlgClosed K]` with an algebra map `K → E`, and
  in its own proof `K` is identified with the residue field of a valuation subring of `E`. It is a
  characteristic-`0` constant-extension/place-reduction statement and cannot be instantiated at
  `K = IsLocalRing.ResidueField A` of characteristic `ℓ`. (There is no ring map from a
  characteristic-`0` field to a characteristic-`ℓ` field.)
* Even formally, the row whose inequality matches `dim L(D) ≤ dim L(D̄)` is the one carrying a
  divisor-dependent finite exceptional set `S` (`exists_finset_finrank_riemannRochSpace_mapDomain_placeReduction_le`).
  Choosing a large-degree divisor `D` does not remove `S(D)`, so it does not yield a uniform
  genus inequality. The row without an exceptional set goes the already-known direction and in any
  case still has `[CharZero K]`.

The genuine `g(generic) ≤ g(special)` inequality is Igusa's genus lower bound for the special
fibre. The pin proof does not use a general Riemann–Roch inequality: it computes both genera by a
Riemann–Hurwitz count for the `j`-map (the ported
`two_mul_genusFF_add_card_fibres_le_finrank_add_two_of_gamma1_le` and
`natCard_doubleCoset_le_card_fibres_of_finrank_eq_index`) and bounds the special fibre's fibres
over `j = 0, 1728, ∞` by double cosets. The characteristic-`ℓ` fibre count and the wild
characteristic-2/3 census are the missing inputs.

### 13.2 Exact missing closure of the hard row, and what is already ported

The pin transitive closure of
`genusFF_xHFunctionFieldBar_le_genusFF_xHFunctionFieldC_of_not_dvd` (checked against the port,
`Theorems/` imports only) is **23 missing `S_` files, 18,394 lines**. The largest pieces are
`ord_census...char_two` (1357), `exists_injective_doubleCoset...ord_pos` (1305),
`exists_point_tateBase_qTwist_eq_add_of_isPrimitiveRoot` (1091),
`exists_algHom_qExpFunctionFieldC_gammaH_bot_comp_eq_iff...` (1071),
`ord_census...char_three` (1004), `...gamma1_comp_eq_of_map_eq_or_eq_neg` (950),
`exists_isGalois_ord_dvd_twelve...char_two` (933), `toricPoint_add_nonToricPoint_of_charZero`
(919), `exists_natural_diamond_algHom...` (861), `exists_point_tateLaurent_nsmul_eq_toricPoint...`
(822), `card_fibres_jqModC_qExpFunctionFieldC_gammaH_le_natCard_doubleCoset` (798),
`two_mul_index_le_sum_ordDiff_D_add_natCard_doubleCoset_of_lt_five` (789), `..._bot...` (812),
`exists_natural_algHom...gamma1...` (724), `toricPoint_add_toricPoint_of_charZero` (704),
`genusFF_xHFunctionFieldBar_le...` (689), `exists_isGalois_ord_dvd_six...char_three` (658),
`exists_equiv_algHom...gammaH...` (642), `exists_algEquiv_map_eq_smul_and_map_eq_smul_add...`
(590), `exists_orbitMap_torsionOrbit_places...` (512),
`TateCurve.point_mul_eq_add_of_norm_le_one` (471),
`exists_algEquiv_map_eq_of_addOrderOf_eq_of_transcendental_j` (445),
`TateCurve.point_mul_eq_add_of_norm_eq_one` (247). The ℓ≥5 branch alone still has closure ~10.1k
lines (`card_fibres...` plus the `ord_pos`/natural-diamond/`qTwist` chain); the ℓ=2,3 census is the
other ~8k.

The port is **not** missing the whole TateCurve library: `WeierstrassCurve/Automorphism/TorsionBasis.lean`
(order-three/order-four `j = 0, 1728` torsion-basis rows),
`ModularCurve/Reduction/EquivariantTorsion.lean`
(`exists_equivariant_torsion_reduction_ofJ`), `XH/OrdNegInjection.lean` (the cusp/ord-neg
injection), `X1/GenusBound.lean`, `LevelN/GenusFF.lean` (the characteristic-0 double-coset
bounds), `XH/ResidueFieldFinrank.lean`, `XH/ResidueFieldIndex.lean`,
`AlgebraicCurve/Genus/GenusFFKrullDim.lean`, `X1/QExpRegularProlongation.lean`, `XH/QExpandNorm.lean`,
`XH/PrincipalClosure.lean`, `TateSlots/*` and `TateCurve/{PointSeries,QShift,Defect,...}.lean` are
present and sorry-free. What is missing is the specific 23-file closure above, whose root is the
p-adic point-addition pair `TateCurve.point_mul_eq_add_of_norm_le_one` /
`...norm_eq_one` (718 lines; the pin's only *definitions* prerequisite,
`TateCurve/PointSeries.lean`, is already ported, but the two `S_` proofs are not) and its modular
naturality consequences. No 300–600-line direct proof from the current port assets is visible;
the two plausible shorter routes (a new proof of good reduction/Igusa's inequality, or a new
proof of the char-`ℓ` fibre count) are original mathematical work, not wrapper assembly.

### 13.3 The ℓ = 2, 3 caveat is real

Both WP1 headlines quantify over every prime `ℓ ∤ M * p`. The pin's Igusa proof splits at
`charZero_bound` versus `charL_bound_of_five_le` / `charL_bound_of_lt_five`; the `ℓ < 5` branch
needs precisely the char-2/3 `ord_census` and `isGalois_ord_dvd_{twelve,six}` rows. So excluding
`ℓ = 2, 3` would save roughly the 8k-line wild-census subtree, but it would not remove the ~10k
`ℓ ≥ 5` chain, and it would leave a gap in the frozen 727/291 statements unless a separate
argument handles 2 and 3. The `genusFF_gammaH_residueField_eq_of_not_dvd` producer needed by the
reduction inputs is required for every `ℓ ∤ M`, including 2 and 3.

### 13.4 Suggested order

1. **Land the two Hecke reduction rows now** (independent of the genus cluster):
   `reductionQExpModL_gammaH_heckeOperatorHAlong` (port-side estimate ~500–700 lines: the pin's
   `agree_on_generator`, `divisor_identity`, and assembly over the ported
   `qExpFrobeniusInputsModL_and_finrankAlong_of_transcendental`; add the small missing port
   helpers `pushforwardAlong_apply_eq_ord`, `norm_frobenius_eq`,
   `coe_eq_coeffMap_frobenius_of_eq_pow`, `unexpand`/`qExpand_unexpand`,
   `map_residue_zetaUnit`) and `reductionQExpModL_gamma1_heckeOperatorOneBar` (~50–100 lines:
   rewrite along `GammaH_bot` and `pic0Congr_jOne_jH_bot_compat`). This removes two rows from the
   blocked list without touching the genus equality.
2. **Do not spend a WP on a short genus proof.** The only pin route is the 18,394-line closure;
   if the route will not accept that, park the genus-dependent inertia/Frobenius headlines and
   the reduction-input producer.
3. **Proceed with the independent packages** (WP2 weight-two eigenpacket, WP4 coefficient
   ring/lifting, WP5 291 assembly) as in §12, and revisit WP1 only after deciding whether the
   TateCurve point-addition row and the 23-file census are in scope.

## 14. Why `R.IsGood` is load-bearing, and why the 23-file closure is three fibre facts

### 14.1 The `IsGood` hypothesis cannot be dropped

In `ConstantReductionTorsion.lean` the prime-to-`ℓ` torsion injectivity theorem
`eq_zero_of_nsmul_eq_zero_of_pic0Map_eq_zero_of_isAlgClosed` takes
`hR : R.IsGood`, which is by definition `genusFF (ResidueField A) Fbar = genusFF L F`
(`AlgebraicCurve/ConstantReduction.lean`). The Kummer/root-lifting step
`RegularProlongation.exists_pow_eq_of_residue_eq_pow_of_finrank_eq_of_krullDimLE_one` needs the
equal `j`-degrees that the genus equality gives; `IsGood` is what rules out a positive-dimensional
kernel of `pic0Map`.

The statement is false without it. The Legendre family `y^2 = x(x - 1)(x - ℓ)` over `L`, with
`A` a valuation subring lying over the rational prime `ℓ`, has smooth generic fibre of genus 1,
while modulo `ℓ` its special fibre is the nodal cubic `y^2 = x^2(x - 1)`, whose normalization has
genus 0. The special function field therefore has `g_spec = 0 < 1 = g_gen`, and in the
function-field model its `Pic0` is trivial, so `R.pic0Map` kills all prime-to-`ℓ` torsion. This is
the counterexample where the residual inequality `p - 1 ≤ p (g_gen - g_spec)` holds whenever
`g_spec < g_gen` (with `p` the residue characteristic): the genus drop is not a harmless boundary
case but precisely produces torsion in the kernel. This is the reason the reduction inputs for
`X_H` must supply `R.IsGood` (the missing genus equality of §13), not merely a constant reduction.

### 14.2 The 23-file closure as one Riemann–Hurwitz comparison in three regions

The files listed in §13.2 are not a self-contained p-adic theory. Read together, they prove one
Riemann–Hurwitz bound on the mod-`ℓ` cover `\overline{X}_H → P^1_{\bar j}`, comparing its
ramification degree with the characteristic-0 cover `X_H → P^1_j`, and split by the three regions
of the base:

1. **The unramified/tame locus `\bar j ∉ {0, 1728, ∞}`.** The generic and special covers have the
   same Galois group/index and no ramification there, because for `ℓ ∤ M` the automorphism group
   of `E[M]` at a non-elliptic `j` is `{±1}` in every characteristic. This is the content of the
   naturality rows `exists_algHom_qExpFunctionFieldC_gammaH_bot_comp_eq_iff...`,
   `exists_equiv_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j` and
   `WeierstrassCurve.exists_algEquiv_map_eq_of_addOrderOf_eq_of_transcendental_j`.

2. **The cusp fibre `\bar j = ∞`.** In characteristic 0 the ramification widths are given by the
   double cosets `Γ_H \ SL_2(ℤ) / ⟨T⟩`. In characteristic `ℓ` the pin uses
   `TateCurve.point_mul_eq_add_of_norm_le_one` / `...norm_eq_one` and
   `exists_point_tateBase_qTwist_eq_add_of_isPrimitiveRoot` **only** to verify that the
   `q^{1/M}`-expansion places over `∞` have the same ramification indices (no wild ramification
   since `ℓ ∤ M`) and the same fibre cardinality (`card_fibres_jqModC_qExpFunctionFieldC_gammaH_le_natCard_doubleCoset`,
   `exists_injective_doubleCoset...ord_pos`). This is where the p-adic Tate curve actually enters
   the closure, and why the `TateCurve` point-addition rows cannot simply be ignored if one keeps
   the pin proof of the fibre count.

3. **The elliptic fibres `\bar j = 0, 1728`.**
   * For `ℓ ≥ 5`, `0` and `1728` remain distinct and are tamely ramified with orders dividing
     `3` and `2`, matching characteristic 0; the already-ported
     `WeierstrassCurve/Automorphism/TorsionBasis.lean` supplies the fixed curves and torsion
     bases.
   * For `ℓ = 2, 3`, `1728 = 0`, so the two elliptic fibres collide; the fibre is supersingular
     and `Aut(E)` has order 24 in characteristic 2 and 12 in characteristic 3. The
     `ord_census...char_two` (1357 lines) and `...char_three` (1004 lines) rows compute the
     resulting ramification by Riemann–Hurwitz
     (`two_mul_index_le_sum_ordDiff_D_add_natCard_doubleCoset_of_lt_five`), while the
     `isGalois_ord_dvd_{twelve,six}` rows supply the Galois closure with order dividing 12 or 6.

So if the route decides to tackle the closure directly, it can keep it isolated as the final gate:
the target is one Riemann–Hurwitz comparison, whose expensive inputs are the cusp-fibre
cardinality (with its p-adic Tate-curve point-addition engine) and the wild characteristic-2/3
census. Nothing else in WP2/WP4/WP5 depends on those rows; conversely, no part of the current
route other than the `IsGood`/genus-equality gate needs the TateCurve point-addition block.

## 15. What the 23-file closure actually consumes from the two TateCurve leaves

A check of the 23-file closure shows that the two leaves
`TateCurve.point_mul_eq_add_of_norm_le_one` and `..._of_norm_eq_one` are mentioned only in two
files, each exactly once:

* `S_ModularCurve_toricPoint_add_toricPoint_of_charZero` (`:626`) calls
  `point_mul_eq_add_of_norm_eq_one` with `qH = single (1 : ℚ) 1`, `v = ι (HahnSeries.C c)`,
  `w = ι (HahnSeries.C d)` (constants of norm one in the Hahn-series field; `c, d` are
  arbitrary units of the coefficient field, not yet specialized to roots of unity).
* `S_ModularCurve_toricPoint_add_nonToricPoint_of_charZero` (`:606`, in the helper
  `add_of_emb`, used by clauses 1 and 2) calls `point_mul_eq_add_of_norm_le_one` with
  `qH = single M 1` and `v = ι (C c * tt^i)`, `w = ι (C d * tt^j)` — again single monomials,
  with `0 ≤ i, j < M` (clause 1 has `i = 0`; clause 2 has `0 < i, j` and `i + j < M`).
  Clause 3 does not use the norm lemma; it uses `point_inv_eq_neg`.

Neither file uses `qTwist`. The final consumers
`exists_point_tateLaurent_nsmul_eq_toricPoint_of_isPrimitiveRoot` and
`exists_point_tateBase_qTwist_eq_add_of_isPrimitiveRoot` only instantiate the
`toricPoint_add_*` rows at `cX (ζ) a` / roots of unity and `1`, but the intermediate rows are
stated for arbitrary constants `c, d`. A **monomial point-addition lemma** for
`q = tt^N`, `u = C c * tt^i`, `v = C d * tt^j` would therefore cover both use sites and keep the
statements of the two `toricPoint_add_*` rows unchanged. The general norm-`≤ 1` / norm-`= 1`
uniformization, `SymAddHyps`, `DiffHyp`, `eq_or_mul_eq_one_of_pointX_eq` and the keystone packs
are not mathematically needed for those inputs.

Already ported and directly usable for such a proof: `TateCurve/{PointSeries,SeriesIdentities}.lean`
(including `pointX_q_mul`, `pointY_zpow_mul`), `TateSlots/{Convergence,CoefficientFormulas,SlotCoeff,ToricPointDictionary}.lean`
(the `toricPoint` / `nonToricPoint` coefficient formulas and the `qTwist_nonToricPoint_of_pow_eq_one`
row), `TateCanonicalModel.lean` (`tie_toricPoint_fst/snd`, `tie_nonToricPoint_fst/snd`,
`nonToricPoint_equation`, `equation_tateBase_nonToricPoint`, `coeffMap_nonToricPoint`), and
`Algebra/LaurentSeriesXAdic.lean` (`norm_X_lt_one`, `nnnorm_X_pow_lt_one`, `charZero`). Not in
the port: the general `XMult*` vocabulary and the heavy
`symAddHyps_unconditional`/`diffHyp_unconditional`/`point_mul_eq_add_of_symAddHyps_of_diffHyp`
stack, together with `nonsingular_point`, `offLattice_of_norm_eq_one`,
`ne_zero_of_norm_eq_one`, `point_inv_eq_neg` and the 108-module import closure. A direct monomial
proof would need small local `OffLattice`/nonsingularity/inverse facts for monomials (or a port
of those few declarations), but not the general `SymAddHyps`/`DiffHyp` engine.

This is the first concrete bypass to scout: prove the monomial specializations from the ported
`TateSlots`/`TateCanonicalModel` coefficient identities (the easiest starting case is
`toricPoint_add_toricPoint`, two constants with `q = single 1 1`), then rewrite the two
`toricPoint_add_*` proofs to use them. If that succeeds, the two `TateCurve.point_mul...` leaves
leave the 23-file closure: the graph-visible cone drops by those two rows (718 lines, from
44 rows / 27,302 to 42 rows / 26,584) and, more importantly, the entire 37,929-line /
1,469-declaration hidden XMult closure is removed. `qTwist` is not part of that hidden block.

### 15.1 Call-site audit and the existing `TateSlots` interface

A global grep over the pin confirms the two norm leaves have **no other theorem-graph call
sites**. In particular `ord_pos`, `orbitMap` and `natural_diamond_algHom` do not invoke
`point_mul_eq_add` at an arbitrary non-cuspidal valued-field point: they consume the two
`toricPoint_add_*` rows, which consume the norm leaves only at the constant/monomial inputs of
§15.

The rest of the chain therefore has a single interface to satisfy: the statements of
`toricPoint_add_toricPoint_of_charZero` and `toricPoint_add_nonToricPoint_of_charZero` (plus the
`TateCanonicalModel` point dictionary they use). `TateSlots` already carries the coefficient
formulas for `toricPoint`/`nonToricPoint`, the equations, and the `tateLaurent`/`tateBase` data,
but it does **not** currently contain a group-law/addition row; that is exactly the missing
monomial lemma.

For the formal-to-complex verification route the needed complex assets are also already in the
tree:

* `PeriodPair.Uniformization` proves `L.toPoint` is additive on `ℂ / L.lattice`, i.e. the
  Weierstrass ℘-addition law on a period lattice;
* `WLight.weierstrassP_qExpansion_package` expands `℘` at every torsion point
  `(a₁ τ + a₂)/N` as the principal term plus the double series over `ℕ+ × ℕ+`;
* `PeriodPair.InvariantsTorsion` packages those `℘`-torsion values as `Γ(N)`/`Γ₁(M)` modular
  forms with their q-expansion coefficients, matching the divisor-sum formulas in
  `TateSlots/CoefficientFormulas.lean`.

The bridge not yet in the port is the normalisation comparison between the formal Tate curve
`tateLaurent`/`tateBase` and the complex lattice curve `PeriodPair.ofTau τ` (the
`X = (2πi)⁻² ℘ − 1/12` and `a₄`/`a₆`-versus-`g₂`/`g₃` conversion), together with the
coefficient comparison for non-toric torsion parameters. That bridge is finite and analytic
(`g₂_ofTau`/`g₃_ofTau`, `qExpansion_c₄`/`qExpansion_c₆`, `tateLaurent` c₄/c₆, and the
`WLight` expansion), not the valued-field `XMult` theory. The direct formal-series route through
the landed `Defect`/`DefectLines`/`QShift`/`SeriesIdentities` layer is the alternative and may be
shorter if the required chord identity can be extracted from those coefficient identities.

### 15.2 Audit of the two proof routes for the monomial addition lemma

**Route 1 — `Defect`/`DefectLines`/`QShift`/`SeriesIdentities`.**
All four landed modules are stated for a general
`NontriviallyNormedField K [IsUltrametricDist K] [CompleteSpace K]` (and `[CharZero K]` where
needed), so they are not tied to a particular valued field and can be read as formal-series
theorems. `LaurentSeries.XAdic` supplies the scoped normed-field/ultrametric instances for
`LaurentSeries F` in the port; the `HahnSeries ℚ K` normed-field instance used by the pin's
`toricPoint_add_*` files is **not** ported (it is declared inside the unported
`S_ModularCurve_toricPoint_add_toricPoint_of_charZero`), so a formal proof should either work over
`LaurentSeries F` or add that small instance.

What those modules actually prove is the **point-equation defect**: `defectCoeff u N = 0`
(`TateCurve.defectCoeff_eq_zero`), hence `equation_pointX_pointY`, together with the
`pointX`/`pointY` normal forms and q-expansions (`pointX_normalForm`, `pointY_normalForm`,
`pointX_qExpansion`, `pointY_qExpansion`) and `pointX_q_mul`/`pointY_zpow_mul`. They do **not**
prove the **addition/collinearity defect**: the identities `SymAddHyps.sum`,
`SymAddHyps.prod`, `SymAddHyps.dbl` and `DiffHyp` (equivalently the vanishing of
`addDefectSumCoeff` / `addDefectProdCoeff`) live in the unported `XMult`/`keystone` stack
(`Def_TateCurve_XMultAlignment`, `..._XMultSeparation`, `..._XMultDistinctRouteB`,
`S_TateCurve_ks17_*_exports`, `S_TateCurve_symAdd_sum_regional`,
`S_TateCurve_diffHyp_unconditional`). `DivisorConvolution` supplies the Besge/Weight-6 identities
feeding the defect-line engine; it is not an addition law either.

So Route 1 is **not** a drop-in: one would still have to prove the monomial-specialized
`SymAddHyps`/`DiffHyp` identities from the landed coefficient machinery. That is new formal-series
work, but it is much narrower than the general keystone packs (only `u = C c * tt^i`,
`v = C d * tt^j`, `q = single N 1` are needed).

**Route 2 — complex ℘ via torsion specialization.**
The torsion trick works: for fixed monomial exponents `i, j`, after clearing denominators the
addition identity has coefficients that are Laurent polynomials in `c^{±1}, d^{±1}`. Setting
`c = ζ_N^{a₁}`, `d = ζ_N^{a₂}` gives the points `z₁ = a₁/N + (i/M)τ` and
`z₂ = a₂/N + (j/M)τ`, which are `(MN)`-torsion points of `ℂ/(ℤτ + ℤ)`; hence
`WLight.weierstrassP_qExpansion_package` (stated for every torsion point `(a₁τ + a₂)/N`) and
`PeriodPair.Uniformization` cover them. Vanishing of the polynomial at infinitely many root-of-unity
pairs transfers the identity to arbitrary `c, d` in characteristic 0; the `c = d` and `c d = 1`
boundary cases follow after clearing denominators (or directly from the ℘-addition law at equal
points). The remaining work is the formal-to-complex normalisation bridge of §15.1, not the
`SymAddHyps`/`DiffHyp` keystone packs. Route 2 therefore avoids the unported addition-defect
theory entirely, at the cost of building that normalisation bridge.

## 16. WP1 Route 2 implementation — landed modules and pause point

The Route-2 bypass has been partially implemented. Five new modules are in the port
(no pin source; all locked target builds are green, zero warnings, no `sorry`, clean axioms):

* `ModularCurve/TateXBridge.lean` (1007 lines) — x-bridges:
  `qExpansion_wpNorm_eq_nonToricPoint`, `qExpansion_one_wpNorm_zero`,
  `qExpansion_wpNorm_eq_toric_series`, `wpNorm_hasSum_slotCoeff`, plus the
  `slotCoeff`/`zetaUnit` helpers;
* `TateCurve/AdditionAlgebra.lean` (648) — algebraic core: the `addX_*` chord identities,
  `Δ_ne_zero`/`isElliptic`, `symSumNum`/`symProdNum`, `OffLattice`, `AddParams`,
  `pointX_inv`/`pointY_inv`, `nonsingular_point`, `point_inv_eq_neg`, `SymAddHyps`/`DiffHyp`,
  and `point_mul_eq_add_of_symAddHyps_of_diffHyp`;
* `ModularCurve/TateXAdd.lean` (339) — `eisenstein6_eq_tateA`, and the level-`M`
  q-expansions `qExpansion_a4` / `qExpansion_a6` of the analytic Tate coefficients
  `a4_t = (1 - E₄)/48`, `a6_t = (1 - 3E₄ + 2E₆)/1728` matching `tateA4`/`tateA6`;
* `ModularCurve/TateXComplex.lean` (165) — the complex x-only identities `complex_x_sum`,
  `complex_x_prod`, `complex_x_dbl` (from `PeriodPair.toPoint_add`) and
  `derivWeierstrassP_ne_zero_of_two_mul_notMem`;
* `ModularCurve/TateXAnalytic.lean` (305) — normalization `wpAt`/`xAt`/`a4an`/`a6an`,
  `wpNorm_eq_wpAt`, `g2_cov`/`g3_cov`, and the analytic x-only identities
  `analytic_x_sum`/`analytic_x_prod`/`analytic_x_dbl` in Tate coordinates (landed from the
  compiled scratch `StageB2.lean`).

The exact statements and the next-step API names are in `lean/tmp/wp1-route2/REPORT.md`
(scratch; the earlier `Probe.lean` / `NodalIdentity.lean` there are compiled checks).

Still open:

1. `wpNorm` index-addition/periodicity and the formal x-only `SymAddHyps.sum`/`.prod`/`.dbl`
   identities (apply `qExpansion M` to the analytic identities and use the `TateXAdd` /
   `TateXBridge` coefficient matches);
2. the `DiffHyp`/doubling sign step (`A² = B²` in the Laurent-series domain plus the `q = 0`
   nodal sign from `NodalIdentity.lean`);
3. the specialized `toricPoint_add_toricPoint_of_charZero` and
   `toricPoint_add_nonToricPoint_of_charZero` rows (root-of-unity/monomial call sites), caller
   adaptation, and cyclotomic transport to arbitrary characteristic-0 fields with a primitive
   `M`-th root;
4. the downstream `exists_point_tateLaurent_nsmul_eq_toricPoint_of_isPrimitiveRoot` and
   `exists_point_tateBase_qTwist_eq_add_of_isPrimitiveRoot` rows.

Beyond those, the WP1 blockers of §13–§14 are unchanged: the hard genus inequality and its
23-file closure (18,394 pin lines), `reductionQExpModL_gammaH_heckeOperatorHAlong` (566) and
its `Γ₁` corollary (470), the reduction-inputs producer, and the two headlines. The general
`XMult` definition stack is not needed and remains unported.


## 17. Route 2 session handoff: universal coefficient ring and evaluation/vanishing layer

This session started the formal-series extraction for the four open Route-2 items of
§16.  Two new untracked modules are in the tree (both locked target builds are
green, zero warnings, no `sorry`):

* `FLTForHuman/ModularCurve/TateXAlgebra.lean` (292 lines) — the universal
  coefficient ring and universal point series:
  - `LPoly2 = LaurentPolynomial (LaurentPolynomial ℤ)` with variables
    `varC`, `varD`, and the denominator product
    `denom = C * D * (1-C) * (1-D) * (1-CD) * (D-C) * (1-C²) * (1-D²)`;
  - `URing = Localization.Away denom`, nested Laurent evaluation `evalR`,
    localization evaluation `evalL`, and the algebra `xfunU`/`yfunU`/
    `xCoeffU`/`yCoeffU` with universal series `XSeries`, `YSeries`,
    `a4Series`, `a6Series`;
  - one-variable Laurent-polynomial vanishing on an infinite set of nonzero
    field elements: `laurent_eval_eq_zero_of_infinite`.
* `FLTForHuman/ModularCurve/TateXVanishing.lean` (405 lines) — transfer from
  complex analytic identities to universal identities:
  - `mapOuter`, `coeff_mapOuter`, and the two-variable vanishing lemma
    `laurent2_eval_eq_zero_of_infinite`;
  - two disjoint open unit-circle arcs `arc1` (`e^{iθ}`, `0 < θ < π/2`) and
    `arc2` (`e^{iθ}`, `π < θ < 3π/2`), both infinite, with all `denom`
    factors nonzero (`arc_denom_conditions`);
  - the evaluation hom `evalArc : URing →+* ℂ` and the universal-ring
    vanishing test `URing_eq_zero_of_evalArc_eq_zero`: a coefficient in
    `URing` that vanishes under `evalArc` for every pair in
    `arc1 × arc2` is zero.

Scratch progress in `lean/tmp/wp1-route2/` (untracked, not landed):

* `lean/tmp/AnalyticSeries.lean` (~251 lines) contains the generalized
  grouping/summability lemmas for complex double sums with a
  polynomial/exponential majorant
  (`tsum_succ_prod_eq_tsum_divisors_of_bound`,
  `summable_succ_prod_of_bound`), and the bridge
  `weierstrassP_periodPairOfTau_eq_double` identifying
  `PeriodPair.weierstrassP (periodPairOfTau τ) z` with the iterated
  `ℤ × ℤ` lattice sum used by
  `WLight.weierstrassP_qExpansion_package`.  It currently still carries a
  temporary high `maxHeartbeats` setting and one unused-tactic warning from
  the bridge proof; it must be cleaned (default edit-loop cap) before being
  moved into a tracked module.

The planned extraction is now pinned as follows:

1. from the package third conjunct and the bridge above, prove the
   `q`-expansion `HasQCoeffWith` certificate of
   `τ ↦ xAt (periodPairOfTau τ) z` for real noninteger `z` with coefficients
   `xSeriesCoeff (cexp (2πiz))`;
2. use `analytic_x_sum`/`prod`/`dbl` from `TateXAnalytic.lean` and the
   `qExpansion` algebra to obtain the complex formal `SymAddHyps`
   sum/prod/dbl identities on `arc1 × arc2`;
3. pull them back to `XSeries`/`YSeries`/`a4Series`/`a6Series` over `URing`
   using `URing_eq_zero_of_evalArc_eq_zero`;
4. prove the universal curve equation for `YSeries`, the squared `DiffHyp`
   identity, and fix the sign at `q = 0` with the nodal identity; then close
   the two specialized `toricPoint_add_*` rows and the two downstream
   `exists_point_*` rows.

The remaining work is therefore the analytic certificate in item 1 and the
finite algebraic assembly of items 2–4; no new conceptual input from the
unported `XMult` stack is needed.

## 18. Route 2 scratch checkpoint (paused before analytic certificate lands)

Status after the next working pass:

* The two landed modules of §17 are unchanged and remain green:
  `FLTForHuman/ModularCurve/TateXAlgebra.lean` (292 lines) and
  `FLTForHuman/ModularCurve/TateXVanishing.lean` (405 lines).
* `lean/tmp/AnalyticSeries.lean` now additionally contains:
  - the complex summability/grouping lemmas
    `summable_xDivTerm_mul_pow`, `summable_xCoeff_mul_pow`;
  - the lattice-sum bridge `weierstrassP_periodPairOfTau_eq_double`;
  - a draft `hasSum_xSeriesCoeff_xAt` assembling the package third conjunct,
    the grouping theorem and `xAt`, currently **not compiling** (remaining
    errors are in the real-power/summability helper bounds and a couple of
    `simp`/`linarith` details, not in the strategy).
* The scratch file still carries the temporary global `maxHeartbeats`
  setting and one unused-tactic warning from the bridge; these must be
  removed before any part is moved into `FLTForHuman/`.

Next session should first repair and land `hasSum_xSeriesCoeff_xAt`
(use the already proven `nat_le_pow_div` bound to avoid the `C - 1 > 0`
syntactic failures, and replace the `Summable.mul_left` call with the
correct `Summable` scaling form), then run the `SymAddHyps`/`DiffHyp`
extraction plan of §17. No tracked files were changed in this pass.

## 19. Route 2 clean-compile checkpoint: universal identities landed in-tree

Status at the clean compile: the Route-2 formal-series engine and the transfer
foundation are in the tree and all three new modules are clean under the locked
build (`LEAN_NUM_THREADS=3 flock /tmp/flt.lock lake build <module>`), with no
warnings and no `sorry`.  The two leaf theorems themselves are **not yet wired**
and the final `spec-pin:` module is **not yet landed**.

New modules (untracked in the working tree at this checkpoint):

* `FLTForHuman/ModularCurve/TateXSeriesCoeff.lean` — the complex `q`-series
  certificate `hasSum_xSeriesCoeff_xAt` (analytic `xAt` at real
  non-integer arguments), with the double-sum regrouping and summability
  helpers.  Built green.
* `FLTForHuman/ModularCurve/TateXUniversal.lean` — the Route-2 universal
  identities.  It contains:
  - the intrinsic universal ring `URing0` (denominators
    `C, D, 1-C, 1-D, 1-CD, D-C`), `evalL0`, `evalArc0`, and a general
    two-parameter Laurent vanishing test over an arbitrary characteristic-zero
    field;
  - the `a4an`/`a6an` `HasSum` certificates and `qExpansion` matches;
  - `QPower`/`QSeriesGen` algebra and the complex identities
    `complex_sum_QPower`, `complex_prod_QPower`, `complex_dbl_QPower`
    (from `analytic_x_sum`, `analytic_x_prod`, `analytic_x_dbl`);
  - universal identities `USumLeft = USumRight`, `UProdLeft = UProdRight`;
  - coefficient dictionaries
    `xSeriesCoeff_eq_xCoeffFull`, `ySeriesCoeff_eq_yCoeffFull`,
    `a4Series_coeff_eq_a4Coeff`, `a6Series_coeff_eq_a6Coeff`,
    `curveSeries_coeff_eq_defectCoeff`;
  - the universal curve equation `UCurveDefect_eq_zero` and
    `UCurveDefectD_eq_zero`, proved by evaluating the defect coefficient at
    the `ℚ_[2]` natural-number sets and using `TateCurve.defectCoeff_eq_zero`;
  - the universal `DiffHyp` identity `UDiffLeft = UDiffRight`, via
    `diff_sq_identity`, the domain structure on `PowerSeries URing0`, the nodal
    `q = 0` constant-term identity `nodal_xfunU_diff`, and the numeric
    nonvanishing check at `C = 2, D = 3`;
  - the one-variable ring `URingSq` and universal doubling identity
    `UDblLeft = UDblRight` from `complex_dbl_QPower`.
  Built green.
* `FLTForHuman/ModularCurve/TateXTransfer.lean` — the transfer foundation over
  an arbitrary complete ultrametric characteristic-zero field `K`:
  - `KQ`/`KPower` presentations with absolute summability, closed under
    addition, subtraction, scalar multiplication and Cauchy product;
  - `KQ_pointX`, `KQ_pointY` from `pointX_qExpansion` / `pointY_qExpansion`;
  - the `a₄`/`a₆` coefficient expansions `a4_eq_tsum_K`, `a6_eq_tsum_K`
    (ported grouping/summability helper) and `KQ_a4`, `KQ_a6`.
  Built green.

Immediate next work (not yet done):

1. prove the map/evaluation lemmas from `USumLeft`, `UProdLeft`,
   `UDiffLeft`, `UDblLeft` under `evalL0 K u v` into `KPower` presentations,
   giving the annulus transfer of `SymAddHyps.sum`, `DiffHyp`, and
   `SymAddHyps.dbl` to the actual `pointX q u`/`pointY q u` values;
2. prove the annulus-specialized point-addition theorem (the derivative pair
   `(v*w, v⁻¹)` can be moved into the annulus by `q⁻¹`-shift when
   `‖v^2 w‖ ≤ ‖q‖`, and the `‖w‖ < 1` extra hypothesis on the
   `norm_le_one` leaf avoids the remaining boundary case);
3. port the pin leaf helpers (`eq_or_mul_eq_one_of_pointX_eq`,
   `two_nsmul_point_ne_zero`, `exists_pow_eq_one_forall_ne`,
   `pointX_ne_of_norm_one`, `point_some_congr`) and assemble the two leaves
   with the allowed statement deviation (`norm_le_one` carries an extra
   `‖w‖ < 1` hypothesis; `norm_eq_one` is unchanged);
4. add the final module's `spec-pin:` wiring, `check_port`,
   `scaffold_audit`, `#print axioms`, `dedup`, `move_dead`, and locked builds.


## 20. Route 2 leaves landed: both TateCurve point-addition theorems

Status: both leaves are in the tree and their builds are clean (locked
`LEAN_NUM_THREADS=3 flock /tmp/flt.lock lake build <module>`, zero warnings,
no `sorry`, no linter suppressions in the new or touched files).  Axioms of
both headlines are the standard `[propext, Classical.choice, Quot.sound]`.

New modules:

* `FLTForHuman/ModularCurve/TateXSeriesTransfer.lean` — generic `evalL0`/`evalLSq`
  maps from the universal rings to `K`, `KPower` presentations of
  `pointX`/`pointY`/`a₄`/`a₆`, and the transfers of the universal sum, difference
  and doubling identities to the numeric `pointX`/`pointY` identities.
* `FLTForHuman/TateCurve/PointSeparation.lean` — the pin's `pointX`-separation
  factorization (`eq_or_mul_eq_one_of_pointX_eq`, `eq_or_of_pointX_eq`,
  `pointX_ne_of_norm_one`), the norm-window forms of `OffLattice`, the roots-of-unity
  perturbation `exists_pow_eq_one_forall_ne`, the Bézout identity for the
  division polynomials, and the two-torsion nonvanishing criterion
  (`two_nsmul_point_ne_zero` and its local `_of_dbl_at` form).
* `FLTForHuman/TateCurve/PointAddAnnulus.lean` — the band `QBand q a`
  (`‖q‖ < ‖a‖ < ‖q‖⁻¹`), the local sum/difference/doubling identities on the band,
  and `point_mul_eq_add_of_qband`, which shifts the derivative pair by `q⁻¹`
  when `‖a² b‖ ≤ ‖q‖`; also the unit-circle generic
  `point_mul_eq_add_of_norm_one`.
* `FLTForHuman/TateCurve/PointMulEqAddNormEqOne.lean` — the unit-circle leaf
  `TateCurve.point_mul_eq_add_of_norm_eq_one` at the pin statement.  Both its pin
  sources are wired in the module header; `check_port` reports
  `1 ok / 0 mismatch / 0 missing`.
* `FLTForHuman/TateCurve/PointMulEqAddNormLeOne.lean` — the norm-at-most-one leaf
  `TateCurve.point_mul_eq_add_of_norm_le_one` with the recorded statement deviation:
  the extra hypothesis `(hwlt : ‖w‖ < 1)` after `(hw : ‖w‖ ≤ 1)`.  The module is
  unpinned and both pin wires are parked in
  `Reserve/ModularForms/PortOwnedSpecPins.lean`, registered as Entry 13 of
  `topics/TOPIC-interface-changes.md`.  The strict hypothesis is satisfied at the WP1
  call sites and rules out the remaining boundary case of the derivative-pair
  `q⁻¹`-shift when the smaller-norm argument has norm exactly `1`.

`TateCurve/AdditionAlgebra.lean` was adjusted (not its pin-wired surface): the
local identity theorem is parameterized as `point_mul_eq_add_of_sum_of_diff` /
`point_mul_eq_add_or_neg_of_sum_of_diff` (the existing `SymAddHyps`/`DiffHyp`
statements now delegate to them), `point_some_congr` is public, and the linter
suppressions were removed in favour of explicit `omit` annotations.

Remaining work is unchanged from §19 for the WP1 chain: the `toricPoint_add_*`
rows and their chain call sites still need to be ported/adapted to these leaves,
followed by the genus/Hecke reduction blockers.  The leaves themselves are no
longer on the shelf.


## 21. WP1 closure wave 1: toric and non-toric point addition landed

The first wave of the 23-file closure is in the tree (three new untracked modules under
`FLTForHuman/ModularCurve/TateCurve/`), all locked builds green and silent with zero warnings,
no `sorry`, no linter suppression, standard axioms, and `check_port` clean:

* `HahnRationalValuation.lean` (383 lines) — shared rational Hahn valuation / `laurentEmb`
  prelude for the two addition rows (`HahnSeries.XAdicRat`, `LaurentSeries.XAdic.norm_C_le_one` /
  `norm_C_eq_one`), deduplicating the pin's `XAdicRatToric` / `XAdicRatSlot` copies and reusing
  `DorgePuiseux.IsBallChain` / `pseudoLimit`.  `check_port`: 37 ok.
* `ToricPointAdd.lean` (232) — `ModularCurve.toricPoint_add_toricPoint_of_charZero` at the pin
  statement; `check_port`: 1 ok.  Uses `TateCurve.point_mul_eq_add_of_norm_eq_one`.
* `NonToricPointAdd.lean` (480) — `ModularCurve.toricPoint_add_nonToricPoint_of_charZero` at the
  pin statement; `check_port`: 1 ok.  The private helper `add_of_emb` carries the Entry-13 extra
  `‖w‖ < 1` hypothesis of `TateCurve.point_mul_eq_add_of_norm_le_one`; both clause call sites
  supply it from the positive `tt`-exponent, and the public theorem statement is unchanged.

`dedup`/`move_dead` report 0 clusters / 0 dead declarations.  Wave 2 (work order
`lean/tmp/wo-wp1-closure/WO-wave2-point-construction.md`) targets the two downstream
`exists_point_*` rows: `exists_point_tateLaurent_nsmul_eq_toricPoint_of_isPrimitiveRoot` (822)
and `exists_point_tateBase_qTwist_eq_add_of_isPrimitiveRoot` (1091).


## 22. WP1 closure wave 2: the two torsion-point construction rows

Wave 2 is in the tree (three new untracked modules under
`FLTForHuman/ModularCurve/TateCurve/`), all locked builds green and silent, zero warnings, no
`sorry`, no linter suppression, standard axioms, dedup/move_dead 0, and `check_port` clean:

* `PrimitiveRootPrelude.lean` (455 lines; 54 public declarations, 0 private) — shared
  `ModularCurve.PrimitiveRoot` prelude: `tateLaurent_map`, coefficient maps of toric points,
  point relations `negRel`/`chordRel`/`dblRel` and their maps, `FieldRelations`, `mapPt*`, the
  localization ring `ev`/`pz`/`Rz`/`Fz` and generalized power `cX K hζ0 n`; deduplicates the
  pin's `P2MToricLevel`/`P2MTateInertia` copies.  `check_port`: 44 ok.
* `TateLaurentPrimitiveRoot.lean` (419) — `ModularCurve.exists_point_tateLaurent_nsmul_eq_toricPoint_of_isPrimitiveRoot`
  at the pin statement, with 16 private helpers; `check_port`: 1 ok.
* `TateBaseQTwistPrimitiveRoot.lean` (655) — `ModularCurve.exists_point_tateBase_qTwist_eq_add_of_isPrimitiveRoot`
  at the pin statement, with 13 private helpers; `check_port`: 1 ok.

Wave 3 (work order `lean/tmp/wo-wp1-closure/WO-wave3-weierstrass-algEquiv.md`) targets the two
Weierstrass algebraic-equivalence rows (`exists_algEquiv_map_eq_smul_and_map_eq_smul_add_of_transcendental_j`,
590 lines, and `exists_algEquiv_map_eq_of_addOrderOf_eq_of_transcendental_j`, 445 lines), which
are the next premises for the naturality part of the closure.


## 23. WP1 closure wave 3: Weierstrass algebraic-equivalence rows

Wave 3 is in the tree (three new untracked modules under
`FLTForHuman/WeierstrassCurve/Monodromy/`), all locked builds green and silent, zero warnings, no
`sorry`, no linter suppression, standard axioms, dedup/move_dead 0, and `check_port` clean:

* `Prelude.lean` (265 lines; 15 public declarations) — shared `WeierstrassCurve.Monodromy` prelude,
  deduplicating the two pin S-file preludes; reuses wave-2 `mapPtFun`/`mapPtFun_add`/`mapPt` and
  adds the pin-variant `mapPt_some` plus `mapPt_zero`/`mapPt_injective`.  `check_port`: 15 ok.
* `TorsionBasis.lean` (321) — `WeierstrassCurve.exists_algEquiv_map_eq_smul_and_map_eq_smul_add_of_transcendental_j`
  at the pin statement; `check_port`: 1 ok.
* `TorsionOrbit.lean` (411) — `WeierstrassCurve.exists_algEquiv_map_eq_of_addOrderOf_eq_of_transcendental_j`
  at the pin statement plus 19 public helper declarations; `check_port`: 20 ok.

The private copies of `exists_eq_of_nsmul_eq_zero` and `natCard_torsion_of_isAlgClosed` in tracked
`ModularCurve/ModularPolynomialCyclicQuotient.lean` remain for a separate refactor wave; the new
public home is `WeierstrassCurve.Monodromy.Prelude`, and the carry-forward item is recorded in
`CARRY-FORWARD.md`.

Wave 4 (work order `lean/tmp/wo-wp1-closure/WO-wave4-naturality-rows.md`) targets the two
`q`-expansion naturality rows consuming wave 2 and wave 3:
`exists_algHom_qExpFunctionFieldC_gammaH_bot_comp_eq_iff_and_comp_diamondPullbackModL_of_transcendental_j`
(1071) and `exists_algHom_qExpFunctionFieldC_gamma1_comp_eq_of_map_eq_or_eq_neg` (950).


## 24. WP1 closure wave 4: q-expansion naturality rows (pause checkpoint)

Wave 4 is in the tree (three new untracked modules under
`FLTForHuman/ModularCurve/QExpNaturality/`), all new-module builds green and silent, zero
warnings, no `sorry`, no linter suppression, standard axioms, dedup/move_dead 0, and `check_port`
clean:

* `Prelude.lean` (341 lines; 29 public declarations) — shared prelude for both naturality rows.
  Reuses `WeierstrassCurve.Monodromy.*`, `CohCarrier.TorsionOrbitCount.*`,
  `ModularCurve.SeparabilityCharP.T_mem_Gamma1`, `CohCarrier.GammaH_bot` and
  `CohCarrier.translation_mem_GammaH`; writes the remaining shared prelude once.
  `check_port`: 29 ok.
* `Gamma1.lean` (480); 2 public declarations: `ModularCurve.Gamma1_one_eq_top` and
  `ModularCurve.exists_algHom_qExpFunctionFieldC_gamma1_comp_eq_of_map_eq_or_eq_neg`;
  `check_port`: 2 ok.
* `GammaH.lean` (606); 3 public declarations:
  `ModularCurve.rho_apply_eq_of_coe_eq_jqModC`, `ModularCurve.not_dvd_val_of_unit`, and
  `ModularCurve.exists_algHom_qExpFunctionFieldC_gammaH_bot_comp_eq_iff_and_comp_diamondPullbackModL_of_transcendental_j`;
  `check_port`: 3 ok.

Total `check_port`: 34 ok / 0 mismatch / 0 missing.  Proof-level adaptations only (expanded local
`Fb` notation, port namespace aliases, `have`/`let` normalization, `IsIntegral.of_finite` instead
of the pin's instance path, `ite_eq_*` and `Set.mem_ofPred_eq` updates, explicit `omit`).

**Pause checkpoint after wave 4.**  The leaves bypass is validated, and waves 1–4 have closed the
Tate point-addition, torsion-construction, Weierstrass monodromy and naturality rows of the
23-file closure.  Remaining closure work is not started: the cusp-fibre/cardinality rows,
`exists_natural_diamond_algHom_*` / `exists_equiv_algHom_*` / orbit-map rows, the char-2/3
`ord_census` and `isGalois_ord_dvd_*` rows, and the genus/Igusa inequality itself.  Optional
cleanup noted by wave 4: exposing the omitted pin-name prelude aliases and promoting
`tateLaurent_a₁/a₂/a₃` from private in `TateLaurentPrimitiveRoot`; none is needed by the two
landed naturality targets.

## 25. WP2 route probe (2026-12-25)

**Verdict.** The WP2 route is feasible and the two suggested edge-case fixes are available in
the port, but four points need correcting before it is implemented.

### 25.1 Port price of `302 → 653`

Neither `302` nor `653` is landed. The frontier readings are:

| row | frontier `needed` |
|---|---|
| `ModularCurve.exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf` (302) | 1 node / **302 lines** (all premises ported) |
| `ModularCurve.exists_heckeEquivariant_linearEquiv_tateModule_jH_padicInt_tensor_periodLatticeOf` (653) | 2 nodes / **955 lines** (302 + 653) |

The pin `727` proof's `rationalRankTwoNebentypus_family` (773) sits above six unported rows
(3,354 lines): 302, 390, 420, 653, 816, 773. Thus **transcribing pin 727 as-is still costs the
whole rank-two chain**, including 390/420/816/773 (~2,400 lines beyond 302+653). The WP2 saving
is realized only if WP3 is a new assembly from 926 + the WP2 eigenspace, replacing the pin's
global-basis `rationalRankTwoNebentypus_family` input; `main_charpoly` in the pin 727 `S_` file
assumes a global `Module.Basis (Fin 2) (rationalHeckeAlgebraOne p J) (RationalTateModule p J)`.

### 25.2 What 727 actually quantifies over

* `O`, `K`, `i₀` are **fixed inputs**: `[IsDiscreteValuationRing O]`, `[Field K]`,
  `[Algebra O K] [IsFractionRing O K]`, `i₀ : ℤ_[p] →+* O`, `hpO : (p : O) ∈ maximalIdeal O`.
  The output is `GaloisRepAdic O`; there is no field extension `K'/K` available in the statement.
* `Λ` is a ring hom on `rationalHeckeAlgebraOne p (JOne M)`, compatible with `i₀` only on
  constants. The algebra is `Algebra.adjoin ℚ_[p] (range (rationalHeckeRepOne p J))` where
  `HeckeAlgOne = MvPolynomial (Nat.Primes ⊕ ℕ) ℤ`; hence **every prime** `ℓ` (including `p` and
  the primes dividing `M`) and every `diamondGen d` occurs as a polynomial generator. For
  `¬ Nat.Coprime d M`, `diamondOneBar M d` is the identity. The conclusion of 727 only tests
  the generators with `ℓ ∤ M * p`; the values of `Λ` at the other generators are not geometric
  and play no role in the conclusion.
* In particular, for `q ∣ M` the `heckeGenOne q` generator is the `U_q` operator (`genV_U` in the
  pin `rationalRankTwoNebentypus_family`), not the good `T_q` at a lower level. The good values
  used by WP2 are the `ℓ ∤ M` values; the minimal-level character `Λ₀` must extend these to a
  `K`-valued character of `rationalHeckeAlgebraOne p (JOne M₀)`.

### 25.3 Path A vs Path B: the port already has a Path C

The pin `302` statement does **not** expose an intersection pairing `Q`, a complex structure `J`,
or positivity `Q(x, Jx) > 0`: it is only an injective Hecke-equivariant additive
`JH M H → Dual ℂ S₂ / periodLattice` whose range contains all torsion. So Path A is not
available from 302.

Path B is also unnecessary. The port already has the Petersson-free cell Hermitian machinery:

* `RiemannSurface.cellPair` and its positivity (`CellHermitianPairing.lean`), specialized to
  `ModularCurve.xhHermitianPair` (`Modular/Interface/CellPairing.lean`);
* `ModularCurve.Hecke.hermitianCore`/`hermitianInnerProductSpace` and the spectral theorem
  results in `Hecke/HeckeSpectral.lean`: `heckeTOpV_isStarNormal`, `diamondOpV_isStarNormal`,
  `exists_orthonormalBasis_goodHecke`, `goodHeckeAlgebra_diagonalizable`, and
  **`goodHeckeAlgebra_isReduced`**;
* the resulting eigenbasis on `S₂(Γ₁(N))`
  (`CuspForm.weightTwo_exists_basis_hasNebentypus_qCoeff_hecke_eigen`,
  `Hecke/WeightTwoNebentypus.lean`).

Thus the normal-operator spectral theorem needed for the good operators (`T_ℓ`, `ℓ ∤ M₀`, and
diamonds) is already proved, with no `Petersson` import and no new integral. The only remaining
bridge is `302 + 653` (955 lines) to transport `V_p(J₁(M₀)) ⊗ ℂ ≅ S₂ ⊕ \overline{S₂}` with the
Hecke/diamond action.

### 25.4 The semisimplicity caveat: the full algebra is not reduced by the ported theorem

`rationalHeckeAlgebraOne` contains the bad generators `U_q` (`q ∣ M₀`) as well as the good
`T_ℓ` and diamonds. The ported `CuspForm.nonempty_basis_fin_one_gammaH_and_finrank_eigenspace_eq_one`
(`Hecke/WeightTwoMultiplicityOne.lean`) gives a rank-one `A`-basis and one-dimensional joint
eigenspaces, but that does **not** prove `A` is reduced or that every generator is
diagonalizable: `A = ℂ[ε]/(ε²)` acting on itself also has a rank-one free basis and a
one-dimensional joint eigenspace for its unique character. `goodHeckeAlgebra_isReduced` covers
only the good `T_ℓ` and diamonds, not `U_q`.

The clean fix is to use the minimal-level reduction, not full reducedness of `A₁(M₀)`. At the
minimal level `M₀` the `Λ₀`-packet is the single primitive newform of level `M₀`: on that packet
the bad `U_q` (`q ∣ M₀`) act by scalars (primitive-form eigenform property), and the diamonds act
by the nebentypus character. Hence all of `A₁(M₀)` acts scalarly on the `1 ⊕ 1` packet, so
`W_gen = W_0` there (no Jordan enlargement to lose `B`-nondegeneracy). Combined with 926's
alternating pairing and self-adjointness, distinct generalized eigenspaces are `B`-orthogonal;
restricting to this packet gives a nondegenerate `B |_{W_0}`. No global Rosati semisimplicity or
global reducedness of `A₁(M₀)` is needed.

### 25.5 Non-real characters: the involution is already in the tree

The required `f ↦ \overline{f(-\bar z)}` involution is already
`ConjFormGamma1.conjForm` (`ModularForms/PrimitiveFormSlash.lean`, also duplicated in
`Hecke/WeightTwoPrimitiveSlash.lean`), with
`qCoeff_conjForm : qCoeff (conjForm g) n = conj (qCoeff g n)` and
`CuspForm.isPrimitiveForm_inv_of_qCoeff_eq_conj`: if `g` is primitive with character `ε`, then
`conjForm g` is primitive with character `ε⁻¹ = \bar{ε}`. Therefore the `conj S₂`-copy contributes
via `\overline{\tilde f}` (with `\tilde f = conjForm f`), so
`dim_ℂ (S₂ ⊕ \overline{S₂})[m_{Λ₀}] = 1 + 1 = 2` also for non-real `Λ₀`. No new involution
needs to be built.

### 25.6 Minimal level and oldforms: the literal SMO statement needs one correction

The statement as phrased — any `w ∈ S₂(Γ₁(M₀))` with `a_n(w) = 0` for all `(n,M)=1` is old from
a proper divisor of `M₀`, hence zero — is false without the minimality/new-part hypothesis:
for level `1` form `f` (e.g. `Δ`), `w = f(2z) ∈ S₂(Γ₁(2))` has `a_n(w)=0` for all odd `n`, i.e.
for all `(n,2)=1`, and is a nonzero oldform from level `1`. The correct use is: at the
**minimal** level `M₀` of the eigensystem, oldforms from proper divisors are excluded by
minimality, and on the newform packet the ported strong multiplicity one / coprime-vanishing
theorems kill the packet. Available inputs are
`CuspForm.qCoeff_eq_zero_of_coprime_level_of_forall_coprime_qCoeff_eq_zero`,
`CuspForm.exists_hasNebentypus_qCoeff_eq_sum_primeFactors_of_forall_coprime_qCoeff_eq_zero`,
the primitive-form basis theorem, and
`CuspForm.IsPrimitiveForm.weightTwo_level_eq_and_qCoeff_eq_of_forall_prime_notMem_qCoeff_eq`
(`Hecke/WeightTwoSMO.lean`). They still need to be assembled into the exact packaged statement
`dim_ℂ S₂(Γ₁(M₀))[m_Λ] = 1` from the `ℓ ∤ M` values alone; it is not a single existing theorem.

The final `K`-scalar step also needs a short linear-algebra lemma rather than just
`dim_ℂ = 1`: the eigenspace equations for the `ℓ ∤ M` good eigenvalues have coefficients in the
number field `E = ℚ(λ_ℓ : ℓ ∤ M) ⊂ K`; nullity is invariant under base change from `E` to `ℂ`
and to `K`. Hence the one-dimensional `K`-eigenspace is defined over `E`, and any `Q`-rational
Hecke operator `T_q` (`q ∣ M`, `q ∤ M₀`) commuting with it acts by a scalar in `E ⊂ K`. This is
the precise reason no extension `K'/K` is needed. Once `Λ₀` is constructed as a `K`-valued
character of `rationalHeckeAlgebraOne p (J₁(M₀))`, proving 727 at level `M₀` implies 727 at the
given level `M` for `Λ`, because `M₀ ∣ M` and 727's conclusion only tests `ℓ ∤ M * p`.

### 25.7 What is actually left for WP2

* port 302 and 653: **955 pin lines** (both ready; all premises ported);
* minimal-level extraction and the `K`-valued character `Λ₀` (including the diamond/nebentypus
  part), with the SMO assembly above (the literal `w`-statement corrected by minimality);
* the `1 + 1` eigenspace count using `conjForm` and the ported non-real character involution;
* transfer of `302 + 653` to the `V_p(J₁)` eigenspace and the `B |_{W_0}` nondegeneracy argument
  using 926, with the scalar/bad-generator step of §25.4.

If WP3 instead ports pin `727`'s `main_charpoly` verbatim, WP2 does not replace
`rationalRankTwoNebentypus_family` and the six-row/3,354-line chain above remains; the savings
are only in a new `926 + W_0` assembly for 727.

## 26. Rows 302 and 653 — landed (2026-12-25)

Both period-lattice rows are transcribed at the pin statements, with all pin helper blocks
kept `private` and only the headline public.

| row | module | declaration | `check_port --force` | locked target build |
|---|---|---|---|---|
| 302 | `ModularCurve/Period/JHPeriodLatticeQuotient.lean` | `ModularCurve.exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf` | 1 ok, 0 mismatch, 0 missing, 0 own, 0 kw | exit 0, no warnings from the module |
| 653 | `ModularCurve/Period/TatePeriodLatticeEquiv.lean` | `ModularCurve.exists_heckeEquivariant_linearEquiv_tateModule_jH_padicInt_tensor_periodLatticeOf` | 1 ok, 0 mismatch, 0 missing, 0 own, 0 kw | exit 0, no warnings from the module |

Row 302 reuses the ported `JHDescent` and `ModularUniformization` headlines for its
`J_H ↪ Pic⁰(ℂ ⊗ F₀)` and `Pic⁰(ℂ) ≅ Dual/Λ` halves, the `J`-conjugation lemma
`CuspForm.ConjInvolution.periodOf_jConj` (with `conjOf`) for the partner-stability input
`hstC`, and `ModularCurve.heckeInputsHAlong` / `HeckeDiamondInputsHAll` for the input
bundles.  Row 653 transcribes the torsion `divLevel`/`psi`/`phi2` engine, the period-side
`perHom`/`TΛ` dictionary and the assembly over the 302 headline and the period-lattice basis
theorem; the pin's `CuspForm.gammaLift` spellings are the port's `CohCarrier.gammaLift`
(and `CohCarrier.unitOfPrimeNotDvd`/`gammaLift_apply_11`).

## 27. WP2/WP3 minimal-level architecture — partial landing (2026-12-25)

### 27.1 Operator matching at `H = ⊥`

`FLTForHuman/ModularCurve/X1/JHOperatorMatching.lean` ports the pin's
`genV_T`/`genV_U`/`genV_dia`/`adjoin_genV_eq` templates against the ported
`pic0Congr_jOne_jH_bot_compat`:

| declaration | statement |
|---|---|
| `ModularCurve.pic0CongrJOneJH` | the additive equivalence `JOne M ≃+ JH M ⊥` induced by `x1FunctionFieldBar M = xHFunctionFieldBar M ⊥` |
| `ModularCurve.tateEquivPic0Bot`, `ModularCurve.rationalTateEquivPic0Bot` | the induced `ℤ_[p]`-linear and `ℚ_[p]`-linear Tate-module equivalences |
| `ModularCurve.pic0CongrJOneJH_heckeOperatorOneAlong`, `_diamondOneBar`, `_galois_smul` | `e` intertwines `heckeOperatorOneAlong`/`heckeOperatorOneBar` with `heckeOperatorHAlong`, `diamondOneBar d` with `diamondHBar ⊥ (unitOfCoprime d hd)`, and the Galois action |
| `ModularCurve.tateHeckeRepOne_heckeGenOne`, `_diamondGen` | the rational Hecke generator `heckeGenOne ⟨ℓ, hℓ⟩`/`diamondGen d` is `TateModule.rep` of `heckeOperatorOneAlong`/`diamondOneBar` |
| `ModularCurve.rationalTateEquivPic0Bot_heckeGenOne` (`_U`) | `rationalTateEquivPic0Bot` intertwines `rationalHeckeRepOne` of `heckeGenOne` with `(tateGenOpH M ⊥ S p (.T …)).baseChange` (resp. `.U`) |
| `ModularCurve.rationalTateEquivPic0Bot_diamondGen` | the same for `diamondGen d` and `Gen.dia (unitOfCoprime d hd)` |

`check_port --force`: 0 mismatch, 0 missing, 13 own; locked target build exit 0.

### 27.2 WP2 minimal-level eigenpacket

`FLTForHuman/Hecke/WeightTwoEigenpacket.lean` lands the base-change half of WP2:

* `ModularCurve.Hecke.PeriodLatticeOfBot`, `QPeriodLatticeOfBot`,
  `goodOps`, `goodHeckeSubalgebra` — the rational period lattice `ℚ ⊗[ℤ] Λ_per(N)`
  and the good `ℚ`-subalgebra `T_Q^(M)` generated by `T_ℓ` (`ℓ ∤ M`) and the
  diamonds at level `N`, using the ported
  `ModularCurve.periodLatticeOf_gammaH_heckeDiamondStable`;
* `ModularCurve.Hecke.finrank_ker_baseChange`,
  `finrank_finiteEigenspace_baseChange`,
  `finrank_eigenspaceOf_baseChange` — base-change invariance of kernel/eigenspace
  dimensions under a field extension;
* `ModularCurve.Hecke.eigenspacePeriod` and
  `ModularCurve.Hecke.finrank_eigenspacePeriod_eq_two` — for the number field
  `E = T_Q^(M)/m ↪ K` and any embedding `E ↪ ℂ`, if the `m`-eigenspace on
  `ℂ ⊗[ℤ] Λ_per(N)` has complex dimension 2 then the `m`-eigenspace on
  `K ⊗[ℤ] Λ_per(N)` has `K`-dimension 2.

`check_port --force`: 0 mismatch, 0 missing, 13 own; locked target build exit 0;
`#print axioms` of the headline: `[propext, Classical.choice, Quot.sound]`.

**Remaining premise (blocker for unconditional WP2).** The theorem takes as an
explicit hypothesis `hℂ : finrank ℂ (eigenspacePeriod M N hMN ℂ mℂ) = 2`. Not yet
in the tree are (i) the minimal-level strong-multiplicity-one count
`dim_ℂ S₂(Γ₁(N))[m] = 1` from the `ℓ ∤ M` eigenvalues alone, (ii) the packaged
period-lattice complexification `ℂ ⊗_ℤ Λ_per(N) ≅ S₂(Γ₁(N)) ⊕ conj S₂(Γ₁(N))`
with the diamond/Hecke action, and (iii) `IsReduced (goodHeckeSubalgebra M N hMN)`
(and the resulting actual = generalized eigenspace / pairing-nondegeneracy step).
The module does not assume or prove `U_q` semisimplicity.

### 27.3 WP3 minimal-level rank-two assembly intermediate module

`FLTForHuman/ModularCurve/X1/JOneSimilitudePairing.lean` transports the row-926 pairing
to the `X₁(M)` rational Tate module:

* `ModularCurve.pairingJOne` — the pairing `RationalTateModule p (JOne M) →ₗ →ₗ ℚ_[p]`
  obtained from `ModularCurve.exists_diamondFrobeniusSimilitudePairing_rationalTateModule_jH`
  through `ModularCurve.rationalTateEquivPic0Bot`;
* `ModularCurve.pairingJOne_self` (alternating) and
  `ModularCurve.pairingJOne_nondegenerate`;
* `ModularCurve.rationalTateEquivPic0Bot_galois` — Galois compatibility of the
  rational Tate-module identification.

`check_port --force`: 0 mismatch, 0 missing, 5 own; locked target build exit 0;
`#print axioms` of the pairing headlines: `[propext, Classical.choice, Quot.sound]`.

**Blocker for the rank-two Frobenius headline (pin row 727).** The remaining inputs are not in the tree:
the WP1 Frobenius quadratic row `ModularCurve.frobeniusQuadratic_tateModule_jOne`
and inertia triviality row
`ModularCurve.rep_tateModule_jOne_eq_self_of_mem_inertiaSubgroupIn` (parked with
the genus-equality cluster, §12–§13); the minimal-level extraction of the lifted
character `Λ₀` on `rationalHeckeAlgebraOne p (JOne M₀)` from `Λ`; the
`T_Q^(M)`-reducedness/pairing-nondegeneracy step on `W₀`; and the
Galois-stable lattice construction `GaloisRepAdic O` inside the two-dimensional
eigenspace. The transported self-adjointness/Frobenius-similitude statements were
not landed here: their direct proofs hit the 200 000-beat edit cap unfolding the
`pairingJH`/`tateGenOpH` definitions, and need restructuring (not a
`maxHeartbeats` bump).

## 28. WP4 decision (2026-12-25): mechanical port, do not take the 536 fork

**Decision.** WP4 (319 + 455 + 271) will be a mechanical port of 302 → 875 → 536 (then 319),
not a new faithfulness/base-change proof. Row 302 landed in §26, so the remaining mechanical
chain is 875 → 536 → 319.

**Why the fork has negative expected value.**

* **Payoff at best:** inventing a new faithfulness proof via 767 + `WeightTwoCohomology` saves
  roughly 1,200 lines (1,713 pin lines of 302 + 875 + 536 minus about 500 lines of new glue).
* **Why the risk is poor:**
  1. The scout already checked the tree (§10): there is no `T_ℚ`, no `T_ℚ ⊗ ℚ_p ≅
     rationalHeckeAlgebraOne` isomorphism, and 817 (`Pic0 ℂ`) has no algebraic-to-complex
     comparison that could substitute for 302 (`JH` over `ℚ̄`).
  2. Meanwhile 302 is already landed (§26), and 302 → 875 → 536 (1,713 pin lines) is a 100%
     deterministic mechanical port — and 302 also feeds 653 for WP2, so it was already paid for.

Therefore WP4 takes no 319/536 fork: port 875 and 536 mechanically, then 319, 455, 271. The
WP2/WP3 eigenspace work does not remove the need for this character construction; it is kept
separate and the `V_p(J₁) ⊗ ℂ ≅ S₂ ⊕ conj S₂` bridge is already the routed input.

## 29. WP1 closure wave 5: tame naturality rows — landed (2026-12-25)

Wave 5 is in the tree as six new modules under `FLTForHuman/ModularCurve/QExpNaturality/`.
All four headlines are at their exact pin statements under their pin names, and every new
module builds green, silent from the new module, with no `sorry`, `axiom`, `native_decide`,
`maxHeartbeats`, or linter suppression.

| module | lines | public decls | `check_port --force` |
|---|---|---|---|
| `NaturalityPrelude.lean` | 270 | 12 | 12 ok, 0 mismatch, 0 missing |
| `Descent.lean` | 386 | 34 | 34 ok, 0 mismatch, 0 missing |
| `Gamma1Natural.lean` (724) | 398 | 1 | 1 ok, 0 mismatch, 0 missing |
| `GammaHDiamondBot.lean` (812) | 444 | 1 | 1 ok, 0 mismatch, 0 missing |
| `GammaHDiamond.lean` (861) | 329 | 9 | 9 ok, 0 mismatch, 0 missing |
| `GammaHEquiv.lean` (642) | 110 | 1 | 1 ok, 0 mismatch, 0 missing |

Total `check_port`: 58 ok / 0 mismatch / 0 missing. The four headlines are
`ModularCurve.exists_equiv_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j`,
`ModularCurve.exists_natural_algHom_qExpFunctionFieldC_gamma1_of_transcendental_j`,
`ModularCurve.exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_bot_of_transcendental_j`,
and `ModularCurve.exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j`.
`#print axioms` on each headline is `[propext, Classical.choice, Quot.sound]`; all public
declarations were also checked. `dedup` (within and cross) reports 0 clusters and
`move_dead` reports 0 dead declarations for every new module.

**Shared preludes and reuse.** `NaturalityPrelude.lean` collects the common prelude of rows
724/812 (`mem_range_of_fixed`, `isSeparable_of_eq`, `sprd` and its `sprd_spec`/`stab_apply`/
`sprd_self`/`sprd_stab`/`sprd_natural`/`sprd_neg`/`sprd_apply_of_eq`/`sprd_eq_imp`/`sprd_dia`
lemmas); `Descent.lean` collects the common prelude of rows 642/861 (orbit, diagonal
representatives, the fixed-point torsor, and the `PhiFun`/`GH` descent along a diamond
pullback). Both preludes import the already-ported `WeierstrassCurve.Monodromy.Prelude`
(`u_sq_eq_one_and_r_eq_zero_of_smul_eq`, `exists_pointEquiv_of_smul_eq`,
`exists_eq_of_nsmul_eq_zero`, `natCard_torsion_of_isAlgClosed`, `ne_of_transcendental`,
`c₄`/`c₆`), `QExpNaturality.Prelude` (`eqLocus`, `apply_eq_of_mem_adjoin`, the cardinality
bounds, `mem_or_neg_mem_of_mem_sup`), `CohCarrier.TorsionOrbitCount` (`orb`, `XH`, the
`ZMod M`-nsmul and orbit lemmas), and `DiamondPullbackBotCriterion` (`Fb`, `FH`, `FH_le`,
`intSeriesC_C_mul`, `one_mem_strictPeriods_H`); the pin's duplicated copies are not restated.
`GammaHDiamond.lean` keeps the pin's `Unique` helpers (`slash_eq_self`, `liftForm`,
`coe_liftForm`, `exists_isIntegralQExp_pow_smul_slash`, `exists_intCast_smul`, `div_mem`,
`symm_incl_eq`, `rho_incl_eq`).

**Proof-level adaptations only.** `have`/`let` instead of `haveI`/`letI`, explicit `omit` for
the pin's suppressed unused section variables, `dite_eq_left` for the deprecated `dif_pos`,
`AlgEquiv.coe_toAlgHom`, `Set.mem_ofPred_eq`, an explicit reference to the unused premise
`hfull` in the two naturality headlines, expansion of the pin's local `Fb` notation in
`GammaHDiamondBot.lean`, and dropping the redundant `hneg` argument from `PhiFun_injective`
(it is not used by the injectivity proof). `GammaHDiamond.lean` drops the pin's duplicate
`one_mem_strictPeriods` and `intSeriesC_C_mul` in favour of the already-ported declarations.

**Continuation scouting after wave 5 (not landed).**

* **TRACK 3 (WP2).** The unconditional `finrank_eigenspacePeriod_eq_two` is not landed;
  `Hecke/WeightTwoEigenpacket.lean` still takes `hℂ`. Three inputs are genuinely
  missing as packaged statements: (i) a Hecke/diamond-equivariant complexification
  `ℂ ⊗[ℤ] Λ_per(N) ≅ S₂(Γ₁(N)) ⊕ \overline{S₂(Γ₁(N))}` (the tree has the real-span
  period-lattice basis, the Eichler–Shimura `H¹`/cusp-form equivalence, and the
  rank `finrank_periodLatticeOf_eq_two_mul_finrank_cuspForm`, but no such tensor
  equivalence); (ii) the minimal-level good-subalgebra count
  `dim_ℂ S₂(Γ₁(N))[m] = 1` from the `ℓ ∤ M` eigenvalues (the tree has the full-algebra
  rank-one/joint-eigenspace theorem and the SMO/primitive-form inputs separately, not
  this good-subalgebra assembly); (iii) `IsReduced (goodHeckeSubalgebra M N hMN)` and
  the actual = generalized eigenspace / pairing-nondegeneracy step
  (`goodHeckeAlgebra_isReduced` is for the cusp-form good algebra, not this rational
  period-lattice subalgebra).
* **TRACK 1 (WP4).** Rows 875 and 536 are not started; 302 is landed (§26). All
  `Theorems` imports of the pin 875/536 files appear ported except that the pin's
  `synthInstance.maxHeartbeats` blocks need restructuring without a bump. Row 319 is
  additionally blocked on the missing premise
  `ModularCurve.exists_galoisRepAdic_charpoly_frobenius_of_heckeDiamondChar`
  (pin S 727 lines; used at pin `S_CuspForm_IsEigenformWith_exists_galoisRepAdic_charpoly_frobenius_eq_and_isUnramifiedAt.lean:228`),
  the WP3 rank-two Frobenius headline.

## 30. WP1 closure wave 6 — partial landing, paused (2026-12-25)

Wave 6 was stopped on purpose at this checkpoint. Two of the three Wave 6 rows are landed; the third
is not started, and no commit or push was made.

| module | lines | public decls | `check_port --force` |
|---|---|---|---|
| `FibrePrelude.lean` | 81 | 6 | 6 ok, 0 mismatch, 0 missing |
| `OrbitMap.lean` | 395 | 14 | 14 ok, 0 mismatch, 0 missing |
| `DoubleCosetOrdPos.lean` | 1230 | 78 | 78 ok, 0 mismatch, 0 missing |

Total `check_port`: 98 ok / 0 mismatch / 0 missing. The two landed headlines are
`ModularCurve.exists_orbitMap_torsionOrbit_places_qExpFunctionFieldC_gammaH` (pin 512) and
`ModularCurve.exists_injective_doubleCoset_forall_diamondPullbackModL_smul_place_eq_of_ord_pos`
(pin 1305), both with `#print axioms = [propext, Classical.choice, Quot.sound]`. Every new
module builds green under the locked target command with no warnings from the new modules;
`DoubleCosetOrdPos.lean` compiles at `-DmaxHeartbeats=200000` with no `set_option maxHeartbeats`
(the heavy `dia_Ψ` tail of `main_at` was split into the private helper `smulRestrictAlongEq`).
No `sorry`, `axiom`, `native_decide`, `maxHeartbeats`, or linter suppression; `dedup` reports 0
clusters/0 removable lines and `move_dead` reports 0 dead declarations for all three modules.
Logs are under `lean/tmp/wave6/`.

**Remaining Wave 6 row (not started):**
`ModularCurve.card_fibres_jqModC_qExpFunctionFieldC_gammaH_le_natCard_doubleCoset` (pin S 798).
Its scoped prerequisites are present: `QExpAutBaseChange`/
`existsUnique_algEquiv_qExpFunctionFieldC_coe_apply_eq_coeffMap`,
`exists_monoidHom_gamma0_algEquiv_qExpFunctionFieldC_zmod` (`X1/CoeffMap.lean`,
`XH/ZModDictionary.lean`), `exists_injective_..._of_ord_neg` (`XH/OrdNegInjection.lean`), and
the newly landed `exists_injective_..._of_ord_pos` (`DoubleCosetOrdPos.lean`). It still needs
its own `BaseChange`/`DiamondK`/`DoubleCoset`/`Engine`/`Main` prelude.

**Remaining WP1 map after this checkpoint.** Wave 7a (char-2/3 wild census and the genus
equality: `ord_census...char_two`, `ord_census...char_three`, `isGalois_ord_dvd_{twelve,six}`,
`two_mul_index...of_lt_five`, then the four genus-equality rows
`genusFF_xHFunctionFieldBar_le_genusFF_xHFunctionFieldC_of_not_dvd` (689) →
`genusFF_xHFunctionFieldC_eq_genusFF_xHFunctionFieldBar_of_not_dvd` (267) →
`genusFF_gammaH_residueField_eq_of_not_dvd` (57) →
`exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd` (51)), Wave 7b
(`reductionQExpModL_gammaH_heckeOperatorHAlong` (566) →
`reductionQExpModL_gamma1_heckeOperatorOneBar` (470)), and the two WP1 headlines
(`rep_tateModule_jOne_eq_self_of_mem_inertiaSubgroupIn`,
`frobeniusQuadratic_tateModule_jOne`) assembled from `lean/tmp/wp1-congruence/Draft.lean`.
The rest of the route remains as recorded in §25–§29: WP2 is conditional only on `hℂ`, WP3 on
the two WP1 headlines plus WP2, and WP4 on the mechanical `875 → 536 → 319` chain.

## 31. WP1 closure wave 6 completed — third row landed (2026-12-27)

`FLTForHuman/ModularCurve/QExpNaturality/FibreCount.lean` is complete (723 lines, 70
declarations, 63 public) and lands the remaining Wave 6 headline
`ModularCurve.card_fibres_jqModC_qExpFunctionFieldC_gammaH_le_natCard_doubleCoset` (pin `S_` 798).
The 18 BaseChange/DiamondK prelude rows promoted to public from the partial draft, the
DoubleCosets block, the Engine block and `main` are all at the pin's statements under the
`FibreCount` namespace; the `FullK`/`jFull`/`incl`/`Fix`/`psi`/`exists_smul_eq_of_comap_eq`
chain is reused from the landed `ModularCurve/XH/OrdNegInjection.lean` (`XHCuspLoc`) rather than
re-proved; `exists_smul_eq_of_restr_eq` is a short wrapper around
`XHCuspLoc.exists_smul_eq_of_comap_eq`, and `Fix` is an `abbrev` so the `FixedPoints.isIntegral`
instance search stays inside the project's synthInstance budget (no `maxHeartbeats`).

| gate | reading |
|---|---|
| module | `QExpNaturality/FibreCount.lean`, 723 lines, 70 declarations / 63 public |
| `check_port --force` | **63 ok, 0 mismatch, 0 missing, 0 own, 0 kw** ([log](../../tmp/wave6/FibreCount-check.log)) |
| `scaffold_audit` | **complete** — 72 pin public wire rows, 64 port declarations, 9 satisfied by import closure ([log](../../tmp/wave6/FibreCount-scaffold.log)) |
| `#print axioms` | headline, `main`, `card_le_natCard`, `exists_smul_eq_of_restr_eq`, `incl_isIntegral`, `rhoK_pullback`: `[propext, Classical.choice, Quot.sound]` only ([log](../../tmp/wave6/FibreCount-axioms.log)) |
| `dedup` (within / cross) | 0 duplicate clusters / 0 removable lines ([within](../../tmp/wave6/FibreCount-dedup-within.log), [cross](../../tmp/wave6/FibreCount-dedup-cross.log)) |
| `move_dead` | 0 dead declarations / 0 lines ([log](../../tmp/wave6/FibreCount-movedead.log)) |
| locked target build | `LEAN_NUM_THREADS=3 timeout 110 flock /tmp/flt.lock lake build FLTForHuman.ModularCurve.QExpNaturality.FibreCount`: exit 0, built, no warnings from this module ([log](../../tmp/wave6/FibreCount-build5.log)) |

No `sorry`, `axiom`, `native_decide`, `maxHeartbeats`, or linter suppression. Logs are under
`lean/tmp/wave6/`. Wave 7 (census/isGalois/wild index bound, genus equality chain, Hecke
reduction rows and the two WP1 headlines) remains as mapped in §30.

## 32. WP1 closure wave 7 and the two WP1 headlines — landed (2026-12-27)

The whole WP1 closure map of §30 is in the tree, together with the one unlisted prerequisite the
headline files consume (`eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero`). No
existing tracked module was edited; the only tracked edits in this wave are this note and the
remainder note. No new `TateCurve`, `XMult`, or Petersson import was added.

| module | lines | public decls | `check_port --force` |
|---|---:|---:|---|
| `QExpNaturality/CensusCharTwo.lean` (pin 1357) | 1288 | 121 (+6 scoped instances) | 121 ok, 0 mismatch, 0 missing |
| `QExpNaturality/CensusCharThree.lean` (pin 1004) | 757 | 56 | 56 ok, 0 mismatch, 0 missing |
| `QExpNaturality/IsGaloisOrdCharTwo.lean` (pin 933) | 864 | 60 (+5 scoped instances) | 60 ok, 0 mismatch, 0 missing |
| `QExpNaturality/IsGaloisOrdCharThree.lean` (pin 658) | 643 | 51 | 51 ok, 0 mismatch, 0 missing |
| `QExpNaturality/WildIndexBound.lean` (pin 789) | 781 | 39 | 39 ok, 0 mismatch, 0 missing |
| `QExpNaturality/GenusBoundHard.lean` (pin 689) | 435 | 16 | 16 ok, 0 mismatch, 0 missing |
| `QExpNaturality/GenusEquality.lean` (pins 267/57/51) | 327 | 10 | 10 ok, 0 mismatch, 0 missing |
| `Reduction/HeckeReductionPrelude.lean` (pin 566, S-file prelude/engine) | 463 | 18 | 18 ok, 0 mismatch, 0 missing |
| `Reduction/Gamma1ReductionPrelude.lean` (pin 470, S-file prelude/engine) | 418 | 45 | 45 ok, 0 mismatch, 0 missing |
| `Reduction/HeckeReduction.lean` (two Hecke-reduction headlines) | 122 | 2 | 2 ok, 0 mismatch, 0 missing |
| `Reduction/QExpTorsionInjective.lean` (pin 308, prerequisite) | 313 | 14 | 14 ok, 0 mismatch, 0 missing |
| `Reduction/EichlerShimuraCongruence.lean` (two WP1 headlines) | 302 | 16 | 16 ok, 0 mismatch, 0 missing |

Total `check_port`: **448 ok / 0 mismatch / 0 missing / 0 own / 0 kw** across the twelve modules
(`FibreCount` in §31 remains 63 ok separately). `scaffold_audit` is complete for every one of the
twelve modules (the pin's `solution` rows folded into the headlines; the census / isGalois modules
import the remaining pin public surface from the landed port closure). `#print axioms` for every
public declaration of all twelve modules contains only `propext`, `Classical.choice`, `Quot.sound`
(no `sorryAx`, no custom axiom); the probe logs are the `*-axioms.log` files under
`lean/tmp/wave7/`. `dedup --within` and `--cross` report **0 duplicate clusters / 0 removable
lines** for each module, and `move_dead --select dead --dry-run` reports **0 declarations / 0
lines** for each; logs are under `lean/tmp/wave7/`. Every module has a locked target build
(`LEAN_NUM_THREADS=3 timeout 110 flock /tmp/flt.lock lake build <module>`) with exit 0 and no
warnings from the new module; the final top-of-chain rebuild
`FLTForHuman.ModularCurve.Reduction.EichlerShimuraCongruence` is green in
`lean/tmp/wave7/final-top-build.log` (all 12 modules are in its import closure).

**Headline names landed.** `ModularCurve.ord_census_qExpFunctionFieldC_gammaH_of_char_two`,
`…char_three`, `ModularCurve.exists_isGalois_ord_dvd_twelve_qExpFunctionFieldC_gammaH_of_char_two`,
`…_six…char_three`, `ModularCurve.two_mul_index_le_sum_ordDiff_D_add_natCard_doubleCoset_of_lt_five`,
`ModularCurve.genusFF_xHFunctionFieldBar_le_genusFF_xHFunctionFieldC_of_not_dvd`,
`ModularCurve.genusFF_xHFunctionFieldC_eq_genusFF_xHFunctionFieldBar_of_not_dvd`,
`ModularCurve.genusFF_gammaH_residueField_eq_of_not_dvd`,
`ModularCurve.exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd`,
`ModularCurve.reductionQExpModL_gammaH_heckeOperatorHAlong`,
`ModularCurve.reductionQExpModL_gamma1_heckeOperatorOneBar`,
`ModularCurve.rep_tateModule_jOne_eq_self_of_mem_inertiaSubgroupIn`,
`ModularCurve.frobeniusQuadratic_tateModule_jOne`, and
`ModularCurve.eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero`.

**Reuse and adaptations.** The two census modules import the landed `QExpNaturality/OrbitMap.lean`
headline, `LevelN/TorsionOrbit.lean`, `WeierstrassCurve/Automorphism/{Basic,CharTwo,CharThree,
TorsionBasis}.lean`, `CohCarrier/TorsionOrbit.lean`, the orbit-census/count modules and the
torsion-coordinate dictionary, transcribing only the pin's remaining prelude; the two isGalois
modules reuse the naturality rows, `AlgebraicCurve.Place.ord_restrictAlong_eq_natCard_algHom_of_isGalois`,
`Reduction/EquivariantTorsion.lean` and the Weierstrass reduction/vcInvFun APIs. `WildIndexBound`
reuses `AlgebraicCurve` differential/Hurwitz and genus-bound assets and the landed census/isGalois
rows; `GenusBoundHard` reuses `X1/GenusBound.lean`, `X1/FunctionFieldResidue.lean`,
`XH/ResidueFieldIndex.lean` and `WildIndexBound`; `GenusEquality` reuses `GenusBoundHard` and the
regular-prolongation constant-reduction row. `HeckeReductionPrelude` and `Gamma1ReductionPrelude`
reuse `Defs/QExpReductionModL.lean`, `Reduction/JHGalois.lean`, `XH/HeckeOperator.lean`,
`X1/HeckeOperator.lean` and `X1/HeckeCorrespondence.lean`; their headline module reuses
`GenusEquality`. `QExpTorsionInjective` reuses the generic `ConstantReductionTorsion` /
`ResiduePowerKrullDim` engine, `ConstantReductionQExp.lean` and `XH/TranscendentalFinrank.lean`;
`EichlerShimuraCongruence` reuses the independent draft (`lean/tmp/wo-wp1-congruence/Draft.lean`,
untracked scratch, the eight helpers are transcribed into the tracked module), `HeckeReduction`,
`QExpTorsionInjective` and `GenusEquality`.

Only two non-pin spellings were needed to keep the mechanical gates clean: `Fix` in `FibreCount` is
an `abbrev` (so the `FixedPoints.isIntegral` instance search stays inside the default synthInstance
budget), and `QExpTorsionInjective.main` / `of_finrank_eq` are `abbrev` rather than `theorem`
(kind-equivalent under `check_port`; avoids the intra-module shape false positive against the
headline and `prime_case`). No `set_option maxHeartbeats`, no linter suppression, no `sorry`, no
new `axiom`, no `native_decide`; the pin's `set_option maxHeartbeats`/`synthInstance.maxHeartbeats`
caps are not transcribed wherever they occurred (the heavy `GenusEquality` finrank instances are
handled by the `finrank_pos_intermediate` / `finiteDimensional_of_finrank_pos_intermediate`
restructuring). All wave-7 logs are under `lean/tmp/wave7/`.

## 33. WP4 mechanical chain — rows 875 and 536 landed (2026-12-27)

Two new modules land the first two independent rungs of the WP4 mechanical chain (the
`875 → 536 → 319` order of §28). No existing tracked module was edited; no new
`TateCurve`, `XMult`, or Petersson import was added.

| module | pin row | lines | public decls | `check_port --force` |
|---|---|---:|---:|---|
| `ModularCurve/X1/RationalHeckeFaithfulness.lean` (875) | `ModularCurve.linearIndependent_rationalHeckeRepOne_of_linearIndependent` | 887 | 8 | 8 ok, 0 mismatch, 0 missing, 0 own, 0 kw |
| `ModularForms/RationalHeckeCharacter.lean` (536) | `CuspForm.IsEigenformWith.exists_ringHom_rationalHeckeAlgebraOne_mul_eq` | 571 | 2 | 2 ok, 0 mismatch, 0 missing, 0 own, 0 kw |

Row 875 is the pin's `FC3B` engine (`tateMap`/`divLevel`/`ψ`/`φ₂`, the rational
Hecke matrix model, annihilator injectivity and the `J₁ ≃ J_H(⊥)` instance), with
the pin's public helper rows `tateMap_comp_apply`, `divLevel_zero`, `M_apply`,
`Mp_apply`, `isDiamondAut_congr`, `diamondAut_congr`, `diamondOneBar_congr` kept
public and the remaining engine helpers `private`. Row 536 is the pin's
`H2G1TR` engine (integral-extension character engine, the eigenform `hrel_jOne`
compatibility via row 767 and the weight-two conjugation law, and the final
`Λ`-construction); only the headline and the pin's public helper
`dirichlet_ne_zero` are public, the rest is `private`. Both modules drop the pin's
`attribute [-instance]`/`attribute [-simp]` preludes and `set_option maxHeartbeats`
caps. Proof restructurings needed for the 200,000-beat edit loop: row 875's
`main` uses `pic0CongrJOneJH` and the `JHOperatorMatching` generator lemmas
directly (avoiding the let-bound `e` of `pic0Congr_jOne_jH_bot_compat`), and
`diamondAut_congr` pins the `DivisionRing.toRatAlgebra` instance locally to match
the instance frozen in `IsDiamondAut`; row 536's `hρX` and `h3` avoid rewriting
inside `Φ` by explicit `congrArg`/`calc`, and `MvPolynomial.coeff` is the
mathlib-v4.34 `p.coeff` spelling.

Gates: `scaffold_audit` complete for both modules (875: 97 pin public declarations,
95 port declarations, 2 satisfied by the import closure; 536: 32 pin public
declarations, 36 port declarations, 1 satisfied by the import closure).
`#print axioms` for every public declaration of both modules is
`[propext, Classical.choice, Quot.sound]` only (probe logs
`lean/tmp/wave8/{875,536}-axioms.log`); no `sorry`, `axiom`, `native_decide`,
`maxHeartbeats`, or linter suppression. `dedup --within` and `--cross` report
0 duplicate clusters / 0 removable lines for both modules; `move_dead --select
dead --dry-run` reports 0 declarations / 0 lines for both. Every locked target
build is exit 0 with no warnings from the new module:
`LEAN_NUM_THREADS=3 timeout 110 flock /tmp/flt.lock lake build
FLTForHuman.ModularCurve.X1.RationalHeckeFaithfulness` (`lean/tmp/wave8/875-build-final.log`)
and `... FLTForHuman.ModularForms.RationalHeckeCharacter`
(`lean/tmp/wave8/536-build.log`). All other logs are under `lean/tmp/wave8/`.

**Remaining status after 875/536.** WP4's remaining rows `319 → 455 → 271` still
wait on the WP3 headline 727; 319's pin proof is ready once 727 exists, and 455/271
are assemblies over 319 and the already-ported residual/Lifting assets. WP5's 291
waits on 271. WP2's unconditional `finrank_eigenspacePeriod_eq_two` still lacks its
four named inputs (minimal-level extraction `M₀ ∣ M` and the `K`-valued character
`Λ₀` including diamonds; the minimal-level strong-multiplicity-one count
`dim_ℂ S₂(Γ₁(N))[m] = 1` from the `ℓ ∤ M` eigenvalues; the packaged Hecke/diamond
complexification `ℂ ⊗[ℤ] Λ_per(N) ≅ S₂(Γ₁(N)) ⊕ conj S₂(Γ₁(N))`; and
`IsReduced`/pairing-nondegeneracy for `goodHeckeSubalgebra`), and WP3's 727 still
needs the arbitrary-`Λ` `W₀` assembly (the pin's `main_charpoly` consumes the
global basis `rationalRankTwoNebentypus_family`, which is not in the tree) together
with the Galois-stable `O`-lattice inside the two-dimensional `W₀`; the two WP1
headlines it also consumed are now landed (§32).

**2026-12-27 — WP2 partial landing: packaged complexification and conditional eigenpacket dimension.**
Two new construction modules landed green; logs under `lean/tmp/wave9/`.
`FLTForHuman/Hecke/WeightTwoPeriodComplexification.lean` (653 lines, 8 public
declarations) constructs the integral period-lattice Hecke operators
`heckeTLambda`/`diamondLambda`, the equivalence
`periodComplexEquiv N : ℂ ⊗[ℤ] Λ_per(N) ≃ₗ[ℂ] Dual ℂ (S₂(Γ_H(N, ⊥)) × S₂(Γ_H(N, ⊥)))`
(the packaged `ℂ ⊗ Λ_per(N) ≅ S₂ ⊕ S₂` complexification), and the Hecke/diamond
intertwining statements `periodComplexEquiv_heckeTLambda` and
`periodComplexEquiv_diamondLambda` via `diagDualEnd`.
`FLTForHuman/Hecke/WeightTwoEigenpacketDimension.lean` (1229 lines, 29 public
declarations) proves the complex good algebra `goodS2Alg M N hMN` is reduced and
Artinian, supplies the character projector `exists_eigenProjector`, the joint
eigenspace characterization `mem_eigenspaceOf_iff`, the transfer of complex
eigenspaces through the complexification `G`, and the conditional headline
`ModularCurve.Hecke.finrank_eigenspacePeriod_eq_two_of_S2`: if a character `χ`
of `goodS2Alg M N hMN` has complex eigenspace dimension `1` on
`S₂(Γ_H(N, ⊥))`, and a character `m` of `goodHeckeSubalgebra M N hMN` agrees
with `χ` on the Hecke and diamond generators, then the `m`-eigenspace of the
complexified period lattice has dimension `2`. Both modules: `check_port --force`
0 mismatch / 0 missing (no `spec-pin`, tier 3), `scaffold_audit` not applicable
(not pin-wired), 37 checked `#print axioms` all `[propext, Classical.choice,
Quot.sound]`, no `sorry`/`axiom`/`native_decide`/`maxHeartbeats`/linter
suppression, `dedup` 0 clusters and `move_dead` 0 dead declarations, and exit-0
locked target builds with no new-module warnings.
Still open for WP2: minimal-level extraction `M₀ ∣ M` and the character `Λ₀`
including diamonds; the minimal-level SMO count `dim_ℂ S₂(Γ₁(N))[m] = 1` from
the `ℓ ∤ M` eigenvalues; hence the unconditional
`finrank_eigenspacePeriod_eq_two`. WP3's 727 and the WP4/WP5 rows remain open.

## 34. WP2/WP3 p-adic period-lattice dictionary — partial landing (2026-12-27)

Three new modules and one additive edit landed green; logs under `lean/tmp/wave10/`.
No tree build was run; the incomplete complexification draft stays under `lean/tmp/wave10/`.

| module | lines | public content | gates |
|---|---:|---|---|
| `ModularCurve/X1/JOneSimilitudePairing.lean` (modified, additive) | 308 | `pairingJOne_heckeGenOne_selfAdjoint`, `pairingJOne_diamondGen_selfAdjoint`, `pairingJOne_frobenius_similitude` transported from private `pairingJH_spec` | target build exit 0; `check_port --force` 0 mismatch / 0 missing / 8 own (3 new `own:` rows in `spec/decl_markers.tsv`); `dedup` 0 clusters; `move_dead` 0 dead |
| `ModularCurve/X1/JOnePeriodDictionary.lean` (new) | 571 | `periodTateEquiv : RationalTateModule p (JOne M) ≃ₗ[ℚ_[p]] ℚ_[p] ⊗[ℚ] QPeriodLatticeOfBot M`, `heckeTLambdaRat`, `diamondLambdaRat`, `periodTateEquiv_rationalHeckeOne`, `periodTateEquiv_diamondGen` | target build exit 0 warning-free; tier 3 `check_port` 0/0; `dedup` 0 clusters; `move_dead` 0 dead; `#print axioms` clean |
| `Hecke/WeightTwoGoodCharacter.lean` (new) | 345 | `isMulCommutative_rationalHeckeAlgebraOne`, `commRing_rationalHeckeAlgebraOne`, `goodPsiAlg`, `goodPsiOnSub`, `charZero_of_Λ`, `goodCharRing`, `goodCharOfΛ : goodHeckeSubalgebra M M dvd_rfl →ₐ[ℚ] K`, and generator values `goodCharOfΛ_heckeGenA`/`goodCharOfΛ_diamondGenA` | target build exit 0 warning-free; tier 3 `check_port` 0/0; `dedup` 0 clusters; `move_dead` 0 dead; 15 checked `#print axioms` all `[propext, Classical.choice, Quot.sound]` |
| `Hecke/WeightTwoComplexify.lean` (new, partial) | 318 | `goodS2AlgAlgebraQ`, `s2ImageAlg : goodHeckeSubalgebra M N hMN →ₐ[ℚ] goodS2Alg M N hMN`, `s2ImageAlg_injective`, `s2ImageAlg_heckeGen`, `s2ImageAlg_diamondGen` | target build exit 0 warning-free; tier 3 `check_port` 0/0; `dedup` 0 clusters; `move_dead` 0 dead; `#print axioms` clean |

Measured status. `JOnePeriodDictionary` proves the row-653 operator intertwining by separating
period-lattice coordinate functionals (`psiP`/`coordP`, using the chosen parabolic hom and the
period-lattice basis) and a `baseChange_baseChange` tower lemma; it removes the need to unfold
the private `perL`/`perHom` of `TatePeriodLatticeEquiv`. `WeightTwoGoodCharacter` defines the
good rational character `m_M` from `Λ` via the conjugation `goodPsiAlg`, proving the rational
constants extension through `IsFractionRing.lift` and `charZero_of_Λ`; the `commRing` instance
for `rationalHeckeAlgebraOne` is public there. `WeightTwoComplexify` lands the injective
`ℚ`-algebra map `s2ImageA` and its generator values; the remaining step (proving the
`ℂ`-algebra map `goodHeckeSubalgebra ⊗[ℚ] ℂ → goodS2Alg` is an isomorphism in order to extend
arbitrary `m_ℂ` characters to `goodS2Alg`) is drafted in `lean/tmp/wave10/WeightTwoComplexify.draft.lean`
but hit the 200,000-beat cap in the base-change-of-endomorphisms basis proof and is not landed.

**Remaining WP2/WP3 work.** (1) Finish the `complexMap` isomorphism (or an equivalent
kernel-containment proof) to extend a `ℚ`-character `m_M : goodHeckeSubalgebra M M →ₐ[ℚ] K`
to a complex character of `goodS2Alg`, then obtain a nonzero level-`M` eigenform and run the
minimal-level extraction `M₀ ∣ M` via `weightTwo_exists_qCoeff_eq_sum_isPrimitiveForm_of_hasNebentypus`
and strong multiplicity one, proving `dim_ℂ S₂(Γ₁(M₀))[m₀] = 1` and applying
`finrank_eigenspacePeriod_eq_two_of_S2` at `(M, M₀)`. (2) WP3 still lacks the rank-two
`O`-lattice `V_O = L_O ∩ W₀`, the `W₀` nondegeneracy/orthogonality step, the Frobenius
quadratic/determinant computation over `O`, and the `GaloisRepAdic` construction with
`isAdicContinuous` (the two WP1 Frobenius/inertia headlines are already landed in
`ModularCurve/Reduction/EichlerShimuraCongruence.lean`). Row 727 is not yet landed.

## 35. Mechanical WP2/WP3 chain — row 390 landed (2026-12-27)

`FLTForHuman/ModularCurve/Period/ParabolicHomsDual.lean` (new, 425 lines) transcribes pin row
390, `ModularCurve.exists_heckeEquivariant_parabolicHoms_to_dual_tateModule_jH`, at the pin
statement, with all pin `Stable`/`OpStable`/`Engine` helpers kept `private` and the pin
`solution` folded into the wrapper headline. Gates: `check_port --force` 1 ok / 0 mismatch /
0 missing / 0 own; `scaffold_audit.py` complete (29 pin public declarations, 0 import-closure
satisfied, `solution` folded); locked target build exit 0 with no new-module warnings;
`#print axioms` `[propext, Classical.choice, Quot.sound]`; `dedup --within` 0 clusters;
`move_dead --select dead` 0 dead. Logs under `lean/tmp/wave11/` (build-390, check-390,
scaffold-390, axioms-390). No Petersson import was added.

## 36. Mechanical WP2/WP3 chain — row 420 landed (2026-12-27)

`FLTForHuman/ModularCurve/TateModule/DiamondMulCoordDet.lean` (new, 442 lines) transcribes
pin row 420, `ModularCurve.diamond_mul_coordDet_eq_of_basis_rationalTateModule_jH`, at the
pin statement, with all `WeilDetPkg`/`WeilDetJH` helpers kept `private` and the pin `solution`
folded into the wrapper headline. Gates: `check_port --force` 1 ok / 0 mismatch / 0 missing /
0 own; `scaffold_audit.py` complete (38 pin public declarations, 1 satisfied by the import
closure); locked target build exit 0 with no new-module warnings; `#print axioms`
`[propext, Classical.choice, Quot.sound]`; `dedup --within` 0 clusters. `move_dead --select
dead` reports 2 retained pin helper declarations (`bc_apply`, `lam_neg`, 5 lines), kept in
place for whole-node transcription (scratch copy in `lean/tmp/wave11/dead-420.lean`). Logs
under `lean/tmp/wave11/` (build-420, check-420, scaffold-420, axioms-420). No Petersson
import was added.

## 37. Mechanical WP2/WP3 chain — row 816 landed (2026-12-27)

`FLTForHuman/ModularCurve/TateModule/NonemptyBasisFinTwo.lean` (new, 847 lines) transcribes
pin row 816, `ModularCurve.nonempty_basis_fin_two_rationalTateModule_jH`, at the pin
statement, with all pin `RTJH` helper blocks kept `private` and the pin `solution` folded into
the wrapper headline. The pin's `set_option maxHeartbeats 8000000` and attribute preludes are
dropped; the proof compiles at the default heartbeat cap. Gates: `check_port --force` 1 ok /
0 mismatch / 0 missing / 0 own; `scaffold_audit.py` complete (74 pin public declarations, 0
import-closure satisfied, `solution` folded); locked target build exit 0 with no new-module
warnings; `#print axioms` `[propext, Classical.choice, Quot.sound]`; `dedup --within` 0
clusters. `move_dead --select dead` reports 5 retained pin helper declarations (33 lines),
kept in place for whole-node transcription. Logs under `lean/tmp/wave11/` (build-816,
check-816, scaffold-816, axioms-816). No Petersson import was added.

## 38. Mechanical WP2/WP3 chain — row 773 landed (2026-12-27)

`FLTForHuman/ModularCurve/X1/RationalRankTwoNebentypus.lean` (new, 801 lines) transcribes
pin row 773, `ModularCurve.rationalRankTwoNebentypus_family`, at the pin statement, with
all pin helper blocks (`PrivateSupply`, `Diamond`, `Motive`, `InputsOne`, `Unique`,
`OneSpelling`, `Identify`, `Assembly`) kept `private`, the pin `set_option
synthInstance.maxHeartbeats` and attribute preludes dropped, and the pin `solution` folded
into the wrapper headline. One scoped `set_option linter.unusedVariables false in` is
retained for the wrapper's dead `(hM : 0 < M)` binder (the pin statement cannot spend it
and the checker hashes the binder text; same measured reason as `WeightTwoCohomology`).
Gates: `check_port --force` 1 ok / 0 mismatch / 0 missing / 0 own; `scaffold_audit.py`
complete (67 pin public declarations, 2 satisfied by the import closure); locked target
build exit 0 with no new-module warnings; `#print axioms` `[propext, Classical.choice,
Quot.sound]`; `dedup --within` 0 clusters. `move_dead --select dead` reports 2 retained
pin helper declarations (4 lines), kept for whole-node transcription. Logs under
`lean/tmp/wave11/` (build-773, check-773, scaffold-773, axioms-773). No Petersson import
was added.

## 39. Mechanical WP2/WP3 chain — row 727 landed (2026-12-27)

`FLTForHuman/ModularCurve/X1/GaloisRepAdicCharpoly.lean` (new, 768 lines) transcribes
pin row 727, `ModularCurve.exists_galoisRepAdic_charpoly_frobenius_of_heckeDiamondChar`,
at the pin statement, with all pin `E1G1ES` helper blocks (including the local scoped
instances) kept `private`, the pin `set_option synthInstance.maxHeartbeats` and
`linter.unusedSectionVars` preludes dropped, and the pin `solution` folded into the
wrapper headline. It consumes the newly landed rows 390/420/816/773, the landed WP1
headlines `frobeniusQuadratic_tateModule_jOne` and
`rep_tateModule_jOne_eq_self_of_mem_inertiaSubgroupIn`, the Tate-module finiteness,
`rep_tateModule_jOne_comm`, `moduleFinite_padicInt_tateModule_jOne`,
`JOne.exists_finiteDimensional_smul_eq_self_of_torsion`, and the promoted
`LinearMap.charpoly_eq_of_quadratic_of_det`. Gates: `check_port --force` 1 ok / 0
mismatch / 0 missing / 0 own; `scaffold_audit.py` complete (61 pin public declarations,
1 satisfied by the import closure); locked target build exit 0 with no new-module
warnings; `#print axioms` `[propext, Classical.choice, Quot.sound]`; `dedup --within` 0
clusters; `move_dead --select dead` 0 dead. Logs under `lean/tmp/wave11/` (build-727,
check-727, scaffold-727, axioms-727). No Petersson import was added.

**Wire collision resolution (727/773).** The two deferred shortcut modules
`Hecke/WeightTwoEigenpacket.lean` and `ModularCurve/X1/JOneSimilitudePairing.lean`
carried stale `spec-pin:` headers to the 727/773 `S_` files, which made `frontier.py`
report those rows as ported before the real mechanical declarations existed (their
declarations were all port-authored `own:` rows in `spec/decl_markers.tsv`). Once the
real rows landed, the false `spec-pin:` lines were removed from those two modules and
their now-orphan `own:` rows (13 and 8 rows) were removed from `spec/decl_markers.tsv`;
both shortcut modules remain in the tree and their locked target builds exit 0 (tier 3
unwired). `frontier.py --target ModularCurve.exists_galoisRepAdic_charpoly_frobenius_of_heckeDiamondChar`
now reports `needed 0 / target is ported`, and `--unport` on the five names reports
exactly the five pin rows 390/420/816/773/727 (5 nodes / 3,126 raw lines); logs
`lean/tmp/wave11/build-shortcut-eigenpacket.log` and
`build-shortcut-pairing.log`. Cross-module `dedup --tier name,shape --cross` over the
five new modules reports 3 clusters / 44 lines, exactly the three pin-shared prelude
helpers `heckeT_apply_eq_sum`, `trace_conjUpperMat`, `trace_sq_conj_pow` kept `private`
in both row 390 and row 816 (the pin's own two `S_` files carry both copies); each
module's `--within` dedup is 0 clusters.

## 40. Final mechanical ladder — row 319 landed (2026-12-27)

`FLTForHuman/ModularForms/AdicGaloisRep.lean` (new, 326 lines) transcribes pin row 319,
`CuspForm.IsEigenformWith.exists_galoisRepAdic_charpoly_frobenius_eq_and_isUnramifiedAt`,
at the wrapper statement. The pin helper block `E1G1` (`padicIntToRing_injective`,
`coefficientRing`, `exists_pow_eq_one`, `isUnit_map_of_pow_eq_one`, its two local scoped
instances and `main`) is kept `private`; the pin `solution` is folded into the headline.
The pin's `set_option maxHeartbeats 16000000`, attribute preludes and `haveI`/`letI`
spellings are dropped (local instances use `have`/`let`), and the sole change to the
instance proof is the v4.34 `Commute` shape used by row 727. Gates: `check_port
--force` 1 ok / 0 mismatch / 0 missing / 0 own; `scaffold_audit` complete (7 pin public
declarations on the wire, 6 port declarations, 1 import closure); locked target build
exit 0 with no new-module warnings; `#print axioms` `[propext, Classical.choice,
Quot.sound]`; no `sorry`/`axiom`/`native_decide`/`maxHeartbeats`/linter suppression;
`dedup --within` reports the pin's own single `main ↔ headline` statement pair
(27 lines; the deliberate wrapper-over-engine collapse of `solution` into the
headline, kept and recorded); `move_dead --select dead` 0 dead. Logs under
`lean/tmp/wave13/` (`advise-319`, `plan-319`, `build-319`, `check-319`,
`scaffold-319`, `axioms-319`, `dedup-319`, `dead-319`). No new `TateCurve`, `XMult`,
or Petersson import was added. Remaining ladder: 455 → 271 → 291.

## 41. Alternate WP2 complexification and minimal-level eigenpacket — landed (2026-12-27)

Two new/modified construction modules landed green, all under the locked target build
(`LEAN_NUM_THREADS=3 timeout ... flock lean/tmp/flt.lock lake build <module>`), with logs
under `lean/tmp/wave12/`.

* `FLTForHuman/Hecke/WeightTwoComplexify.lean` (modified, additive): completes the
  complexification isomorphism for the good rational Hecke algebra. The domain is
  `ℂ ⊗[ℚ] goodHeckeSubalgebra M N hMN` (equivalent to `A ⊗[ℚ] ℂ`; this avoids the
  `rightAlgebra`-defeq blowup), and the base change of endomorphisms is handled by
  `IsBaseChange.end` (`Mathlib.RingTheory.TensorProduct.IsBaseChangeHom`) instead of the
  stalled basis computation. New public declarations: `extendCharToGoodS2` and
  `extendCharToGoodS2_pullCharacter` (`pullCharacter (extendCharToGoodS2 m) = m`). The
  proof compiles within the default 200,000-beat cap with no `maxHeartbeats` or linter
  suppression. Gates: locked target build exit 0, no new-module warnings; `check_port
  --force` tier 3 0/0; `dedup --within` 0 clusters; `move_dead --select dead` 0 dead;
  public `#print axioms` all `[propext, Classical.choice, Quot.sound]`.
* `FLTForHuman/Hecke/WeightTwoMinimalLevel.lean` (new): WP2 minimal-level extraction over
  the primitive-form basis datum (`WeightTwoPrimitiveBasis.lean`) and SMO
  (`WeightTwoSMO.lean`). It proves
  `isGoodS2Eigenvector_iff_generators`, `exists_eigenvector_of_char` (every character of
  `goodS2Alg` is realised by a nonzero simultaneous eigenvector),
  `charOfEigenvector`, the matching-basis decomposition of the common eigenspace and
  `finrank_eigenspace_eq_card_matching`; strong multiplicity one gives uniqueness of the
  matching primitive form and `finrank_eigenspace_eq_one_at_primitiveLevel`. Headlines:
  `finrank_eigenspacePeriod_eq_two_of_primitiveForm` (unconditional period-lattice
  dimension 2 at `(M, M₀)` from a primitive newform of level `M₀ ∣ M`, with the complex
  character and its diamond values),
  `exists_primitiveForm_matching_char`, `exists_primitiveForm_matching_rationalChar`, and
  `exists_primitiveForm_matching_fieldChar` (extension along `φ : K →ₐ[ℚ] ℂ` of a
  `K`-valued character at level `N`, followed by minimal-level extraction). Gates:
  locked target build exit 0, no new-module warnings; `check_port --force` tier 3 0/0;
  `dedup --within` 0 clusters; `move_dead --select dead` 0 dead; public `#print axioms`
  all `[propext, Classical.choice, Quot.sound]`.

Remaining alternate WP3 work (not in this landing): the rank-two eigenspace
nondegeneracy/orthogonality argument for the extracted `W₀`, the Galois-stable
`O`-lattice `V_O = L_O ∩ W₀`, the Frobenius quadratic/determinant computation over `O`
and adic continuity toward the alternate row-727 assembly (the mechanical row 727 and
319 have been landed separately by the concurrent chain; no mechanical module was edited
here). The stalled draft `lean/tmp/wave10/WeightTwoComplexify.draft.lean` is superseded
by the landed module and remains only as untracked scratch.

## 42. Final mechanical ladder — row 455 landed (2026-12-27)

`FLTForHuman/DeligneSerre/ResidualWeightTwo.lean` (new, 697 lines) transcribes pin row 455,
`DeligneSerre.exists_residual_galoisRep_charpoly_frobenius_eq_of_weightTwo_hecke_eigen`,
at the wrapper statement, with the pin `DSW2` helper block private and `solution'` folded
into the headline. **Import-collision deviation:** the pin premise
`ModularForms/PrimitiveFormExistence.lean` pulls the legacy
`ModularForms/NewformDecomposition.lean`, which redeclares `ALLiDecomposition.PrimData.g`
and collides with the landed row-875/536/319 chain through
`Hecke/WeightTwoNewformDecomposition.lean`; importing both fails at environment
construction. To leave all tracked modules untouched, the module does **not** import
`PrimitiveFormExistence`; it carries a private weight-two specialization of its
`PrimitiveFormOfEigenvector` proof (`exists_isPrimitiveForm_weightTwo`, the pin's
`heckeSeq`/`stretchSeq`/`exists_packet_eq` helpers) over
`CuspForm.weightTwo_exists_qCoeff_eq_sum_isPrimitiveForm_of_hasNebentypus` and
`CuspForm.IsEigenformWith.hecke_of_not_dvd`. The pin's `heckeSeq` is `noncomputable`,
`dif_pos` is spelled `dite_eq_left`, and `haveI`/`letI` are avoided; attribute preludes
are dropped. Gates: `check_port --force` 1 ok / 0 mismatch / 0 missing / 0 own;
`scaffold_audit` complete (19 pin public declarations on the wire, 28 port declarations,
1 import closure); locked target build exit 0 with no new-module warnings; `#print axioms`
`[propext, Classical.choice, Quot.sound]`; no
`sorry`/`axiom`/`native_decide`/`maxHeartbeats`/linter suppression; `dedup --within` 0
clusters; `move_dead --select dead` reports 1 retained pin helper (23 lines, kept for
whole-node transcription). Logs under `lean/tmp/wave13/` (`advise-455`, `plan-455`,
`build-455`, `check-455`, `scaffold-455`, `axioms-455`, `dedup-455`, `dead-455`). No new
`TateCurve`, `XMult`, or Petersson import was added. Remaining ladder: 271 → 291.

## 43. Final mechanical ladder — row 271 landed (2026-12-27)

`FLTForHuman/DeligneSerre/ResidualWeightOne.lean` (new, 270 lines) transcribes pin row
271, `DeligneSerre.exists_residual_galoisRep_charpoly_frobenius_eq_of_weightOne_hecke_eigen`,
at the wrapper statement, with the pin `DeligneSerre67W2` helper block private and
`solution` folded into the headline. The proof reuses the landed
`DeligneSerre.exists_weightTwo_hecke_eigen_reduction_eq_of_weightOne_hecke_eigen`
(`DeligneSerre/Lifting.lean`), `CuspForm.exists_gamma1_qCoeff_eq_ite_coprime`, the newly
landed row 455, and the depletion/change-level/q-coefficient helpers; the pin's
`if_pos`/`if_neg` are spelled `ite_eq_left`/`ite_eq_right` and `haveI`/`letI` are
avoided. The headline keeps the wrapper's `Γℚ` local notation, which the statement
checker diffs literally. Gates: `check_port --force` 1 ok / 0 mismatch / 0 missing /
0 own; `scaffold_audit` complete (12 pin public declarations on the wire, 11 port
declarations, 0 closure, `solution` folded); locked target build exit 0 with no
new-module warnings; `#print axioms` `[propext, Classical.choice, Quot.sound]`; no
`sorry`/`axiom`/`native_decide`/`maxHeartbeats`/linter suppression; `dedup --within`
0 clusters; `move_dead --select dead` 0 dead. Logs under `lean/tmp/wave13/`
(`advise-271`, `plan-271`, `build-271`, `check-271`, `scaffold-271`, `axioms-271`,
`dedup-271`, `dead-271`). No new `TateCurve`, `XMult`, or Petersson import was added.
Remaining ladder: 291.

## 44. Final mechanical ladder — row 291 landed; direct route complete (2026-12-27)

`FLTForHuman/DeligneSerre/WeightOneGaloisRep.lean` (new, 244 lines) transcribes pin row
291, `DeligneSerre.exists_galoisRep_of_weightOne_qCoeff_hecke_eigen`, at the wrapper
statement, with the pin `DeligneSerre41` helper block (`apply_neg_one_eq`,
`exists_finite_adjoin_root`, `mem_of_pow_eq_one`, `dirichlet_mem`) private and `solution`
folded into the headline. The proof assembles the landed density/growth/coefficient-ring
/range/assembly/irreducibility rows, the slash-dirichlet law, the newly landed row 271,
and the shared `GaloisRep.finite_range_of_factorsThroughFiniteLevel` (the pin's local
copy is not re-proved). **Prerequisite import fix:** `DeligneSerre/QCoeffDensity.lean`
lacked a direct import of `Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings`
(its use of `NumberField.Embeddings.finite_of_norm_le` and the `Fintype (K →+* ℂ)`
instance had been supplied by a removed transitive path); one import line was added, no
statement or proof changed, and its `check_port --force` (6 ok / 0 mismatch / 0 missing
/ 0 own) and `scaffold_audit` (complete) were re-run green. `dif_pos` is spelled
`dite_eq_left`, `haveI`/`letI` are avoided and attribute preludes are dropped. Gates for
291: `check_port --force` 1 ok / 0 mismatch / 0 missing / 0 own; `scaffold_audit`
complete (7 pin public declarations on the wire, 5 port declarations, 1 import closure,
`solution` folded); locked target build exit 0 with no new-module warnings; `#print
axioms` `[propext, Classical.choice, Quot.sound]`; no
`sorry`/`axiom`/`native_decide`/`maxHeartbeats`/linter suppression; `dedup --within` 0
clusters; `move_dead --select dead` 0 dead. Logs under `lean/tmp/wave13/`
(`advise-291`, `plan-291`, `build-291`, `check-291`, `scaffold-291`, `axioms-291`,
`dedup-291`, `dead-291`; `check-QCoeffDensity-after-import`,
`scaffold-QCoeffDensity-after-import`). No new `TateCurve`, `XMult`, or Petersson
import was added. The direct route 319 → 455 → 271 → 291 is complete: all four rows
landed green with full gates, and no deferred alternate WP2/WP3 or mechanical 727 chain
module was edited.

## 45. Alternate WP3 assembly skeleton and field-transport interface — landed (2026-12-27)

Three new modules landed green under the shared lock; logs under `lean/tmp/wave12/`.
No mechanical-port module was edited and no `spec-pin:` wire was added.

* `ModularCurve/X1/AlternateRankTwoAssembly.lean` — reusable alternate-WP3 assembly
  lemmas, independent of `rationalRankTwoNebentypus_family`: the `O`-lattice
  `V_O = L_O ∩ W₀` (`latticeOf`, `periodLattice`) is finite/free of rank
  `finrank K W₀` (`periodLattice_finite`, `periodLattice_free`,
  `periodLattice_finrank`) and Galois-stable (`latticeOf_galois_stable`,
  `periodLattice_galois_stable`, `restrictGaloisO`); adic continuity is reduced to a
  torsion/`ContHyp` input (`periodLattice_isAdicContinuous`); a nondegenerate
  alternating form on a 2-dimensional space scales determinants by its similitude
  factor (`det_eq_of_alternating_similitude`); lattice determinant and quadratic
  relations descend from `K` to `O` (`algebraMap_det_eq_det_of_lattice`,
  `lattice_quadratic_of_K`) and package the Frobenius charpoly
  (`charpoly_eq_of_lattice_data`, using `LinearMap.charpoly_eq_of_quadratic_of_det`).
  Gates: locked target build exit 0 warning-free; tier-3 `check_port` 0/0;
  `dedup --within` 0; `move_dead` 0 dead; headline `#print axioms` clean.
* `Hecke/WeightTwoNumberField.lean` — for a finite-dimensional rational algebra `A`
  and character `m : A →ₐ[ℚ] K` into a field `K`, constructs the number field
  `rangeField m = image(m) ⊂ K`, the restricted character `rangeChar`, its finiteness
  and algebraicity, and an embedding `rangeField m →ₐ[ℚ] ℂ` (`IsAlgClosed.lift`).
  Gates: locked target build exit 0 warning-free; tier-3 `check_port` 0/0; `dedup`
  0; `move_dead` 0; axioms clean.
* `Hecke/WeightTwoFieldCharacter.lean` — abstract field-transport
  `exists_KCharacter_of_subrange`: given a number field `E` with embeddings
  `φ : E →ₐ[ℚ] ℂ` and `ψ : E →ₐ[ℚ] K`, a complex minimal-level character `m₀ℂ` whose
  values lie in `φ '' E`, and `finrank ℂ eigenspacePeriod = 2`, descends to
  `m₀ : goodHeckeSubalgebra M M₀ →ₐ[ℚ] E` and base-changes the period-lattice
  eigenspace dimension to `K` via the existing `finrank_eigenspacePeriod_eq_two`.
  Gates: locked target build exit 0 warning-free; tier-3 `check_port` 0/0; `dedup`
  0; `move_dead` 0; axiom clean.

**Concrete remaining blocker for instantiating the field transport from `rangeField m`.**
`IntermediateField` types in this tree carry a leaked high-priority private
`Algebra ℚ ↥A` instance (`ModularCurve.algebra_canon`, declared in
`Modular/Interface/PeriodDictionary.lean` and siblings), which clashes with the
canonical `SubfieldClass.instSMulRat` instance when forming `IsScalarTower ℚ ↥E ℂ`;
that is why the landed transport theorem is stated for an abstract field `E` with
explicit embeddings `φ, ψ` rather than directly for `rangeField m`.  Remaining
alternate-WP3 work: (1) package the range field (or otherwise bypass the
`IntermediateField` instance diamond) and prove the `hsub` range-containment for the
minimal-level complex character (including the diamond/unit-lift step); (2) transfer
`eigenspacePeriod` at level `M₀` through `periodTateEquiv` to a Galois-stable
rank-two `W₀ ⊂ K ⊗ V_p(J₁ M₀)` (needs the `ℚ_[p]`-algebra structure on `K` extracted from
the `Λ` constant compatibility), then instantiate `AlternateRankTwoAssembly` with the
WP1 Frobenius/inertia rows and `pairingJOne_frobenius_similitude`; (3) house the
alternate conclusion under a new theorem name (the mechanical agent already owns
`ModularCurve.exists_galoisRepAdic_charpoly_frobenius_of_heckeDiamondChar` and its
`spec-pin` wiring).

## 46. Global `algebra_canon` collision fix and alternate WP2/WP3 field/Tate transport — landed (2026-12-27)

**Instance collision fix.** The five `Modular/...` files
(`Interface/PeriodDictionary.lean`, `Interface/CellPairing.lean`,
`Interface/HeckeWitness.lean`, `Interface/DiamondDictionary.lean`,
`Analysis/DiamondHelpers.lean`) now declare their high-priority canonical
`Algebra`/`Semiring` instances as `private local instance` instead of `private
instance`.  This keeps the canonical instance active inside each file while
preventing its instance attribute from leaking globally and clashing with
Mathlib's `SubfieldClass.instSMulRat` in `IsScalarTower ℚ ↥E ℂ`.  The linter
suppressions in these five edited files were removed and the six `haveI` uses
in `Interface/CellPairing.lean` were rewritten as `have`; all five modules
build warning-free.  Locked target builds of the five modules and of the
downstream set `GammaHDiagDictionary`, `GammaHNormalizer`,
`QExpCorrespondence`, `HeckeSpectral`, `PeriodLatticeStability`,
`WeightTwoNormBounds` exit 0 (logs under `lean/tmp/wave14/`), and `check_port
--force` reports tier-3 0 mismatch / 0 missing for all nine touched modules.
The range-field instantiation of the abstract field transport now elaborates
directly (probe `lean/tmp/wave14/collision_test.lean` exit 0).

**New alternate-WP2/WP3 modules** (all tier 3, no `spec-pin` wires invented;
locked target builds exit 0 warning-free; `check_port --force` 0/0; `dedup
--within` 0 clusters; `move_dead --select dead` 0 dead; all listed public
`#print axioms` are `[propext, Classical.choice, Quot.sound]`; logs under
`lean/tmp/wave14/`):

* `FLTForHuman/Hecke/WeightTwoMinimalLevelExtraction.lean` (new): packages the
  range containment `hsub` for the minimal-level complex character using the
  unit-surjectivity lift `ZMod.unitsMap_surjective` and the diamond/unit-lift
  step, and proves `exists_minimalLevel_KCharacter`: from a `K`-valued good
  character `m` at level `M`, extracts `M₀ ∣ M`, a primitive newform, and a
  `K`-valued minimal-level good character `m₀` with `K`-dimension two
  period-lattice eigenspace and matching good Hecke and diamond values (with
  the explicit `NeZero M₀` instance returned to avoid the existential instance
  diamond).
* `FLTForHuman/Hecke/WeightTwoMinimalLevelPadic.lean` (new):
  `exists_padicAlgebra_of_compatible` constructs the fraction-field
  `ℚ_[p]`-algebra structure on `K` from the constant compatibility of `Λ`
  (via injectivity of `ℤ_[p] → K` and `IsFractionRing.lift`);
  `rationalDiamondOne_congr` proves periodicity of the rational diamond
  generator; `exists_minimalLevel_KCharacter_of_Λ` combines the above with
  `goodCharOfΛ` to obtain the minimal-level `K`-character matching `Λ` on the
  good Hecke generators `T_ℓ` and rational diamonds `D_ℓ` (including the
  diamond-unit lift).
* `FLTForHuman/Hecke/WeightTwoMinimalLevelTate.lean` (new):
  `periodTateEquivK : K ⊗[ℤ] Λ_per(N) ≃ₗ[K] K ⊗[ℚ_[p]] RationalTateModule p
  (J₁ N)`; `eigenspaceW` and `finrank_eigenspaceW` transfer the minimal-level
  period-lattice eigenspace to the rational Tate module;
  `mem_eigenspaceW_iff` identifies it with the joint eigenspace of the good
  Hecke action `goodActionK`; `goodPsiAlg_mem_rationalHeckeAlgebraOne_of_mem`
  and `rationalGaloisRep_comm_rationalHeckeAlgebraOne` establish the
  good-Hecke/Galois commutation; `galoisRepK` and
  `galois_stable_eigenspaceW` transport the rational Galois action to `K` and
  prove the minimal-level two-dimensional eigenspace is Galois-stable.
* `FLTForHuman/Hecke/WeightTwoFieldCharacter.lean` (modified additively):
  adds `exists_KCharacter_of_subrange_agree`, exposing the agreement
  `φ.comp m₀ = m₀ℂ` alongside the base-changed dimension-two eigenspace; the
  original `exists_KCharacter_of_subrange` is derived from it.

**Measured remaining alternate-WP3 items (not landed).** (1) Construct the
`K`-bilinear alternating pairing on `eigenspaceW` by base change from
`pairingJOne` and prove its nondegeneracy on `W₀` (needs the minimal-level
eigenspace/generalized-eigenspace orthogonality or an idempotent/reducedness
argument), together with the self-adjoint and Frobenius-similitude laws and the
determinant computation. (2) Form the `O`-lattice `V_O = W₀ ∩ L_O` using
`AlternateRankTwoAssembly`, package Frobenius quadratic/determinant data via
`charpoly_eq_of_lattice_data` and the WP1 Frobenius/inertia rows, prove adic
continuity from `JOne.exists_finiteDimensional_smul_eq_self_of_torsion`, and
assemble `GaloisRepAdic O` with the new theorem name.  No mechanical/final-ladder
module or `spec-pin` wire was touched.

## 47. Alternate WP3 pairing base-change and self-adjointness toolkit — landed (2026-12-27)

`FLTForHuman/ModularCurve/X1/TatePairingEigenspace.lean` (new, tier 3) lands the
pairing/algebra toolkit for the alternate WP3 route, independent of the
mechanical rank-two port.  The module name deliberately avoids encoding the
proof strategy (the existing `AlternateRankTwoAssembly.lean` name was left
unchanged for now).  Contents:

* good Hecke algebra structure: `isMulCommutative_goodHeckeSubalgebra`,
  `commRing_goodHeckeSubalgebra`, `isReduced_goodHeckeSubalgebra`;
* reducedness under scalar extension of a finite field extension
  (`isReduced_baseChange_field`), the field-level eigenprojector
  (`exists_eigenProjector_field`) and the semisimple-ring ideal idempotent
  (`exists_idempotent_ideal_of_isReduced`);
* generic bilinear-form base-change lemmas: skew/alternation
  (`bilin_baseChange_self`), self-adjointness transport
  (`bilin_baseChange_selfAdjoint`), nondegeneracy transport
  (`bilin_baseChange_nondegenerate`), and similitude transport
  (`bilin_baseChange_sim`);
* concrete `pairingJOne` base change at level `N`:
  `pairingJOneK`, alternation, nondegeneracy, self-adjointness for the good
  Hecke and diamond generators, and Frobenius similitude
  (`pairingJOne_baseChange_frobenius_similitude`);
* the `K`-algebra action `goodActionK_algHom` / `actionKAlgHom`, the scalar map
  `baseChange_goodPsiAlg_algebraMap`, and self-adjointness of the full good
  Hecke action (`pairingJOne_baseChange_goodPsiAlg_selfAdjoint`,
  `pairingJOne_baseChange_actionK_selfAdjoint`).

Gates: locked target build exit 0 with no warnings from the new module
(`lean/tmp/wave15/build-pairing.log`); `check_port --force` tier-3 unwired
0/0 (`check-pairing.log`); `dedup --within` 0 duplicate clusters
(`dedup-pairing.log`); `move_dead --select dead` 0 dead
(`dead-pairing.log`); `#print axioms` on the public headlines all
`[propext, Classical.choice, Quot.sound]` (`ax.log`).  No mechanical/final-ladder
module, `Reserve` module or `spec-pin` wire was touched.

**Remaining alternate-WP3 items (not landed).**  The eigenspace nondegeneracy
proof (manager's idempotent-splitting shortcut) and the rank-two assembly are
not landed.  Two scratch drafts are kept under `lean/tmp/wave15/`
(`Alt2.lean`, `Alt2b.lean`): they contain the abstract splitting lemma
`nondegenerate_restrict_of_split` and the algebraic construction (kernel
idempotent `e₀` of `m = ker m₀`, image field `E = m₀.range`, tensor character
`χ : K ⊗ E → K`, eigenprojector `ε`, linear right inverse `sA` of
`m₀.rangeRestrict`, and the `ker (rangeTensorMap)` annihilation of the
`e₀`-kernel) feeding the nondegeneracy.  The concrete blocker in those drafts is
Lean elaboration/typeclass cost (200,000-beat deterministic timeouts at
`isDefEq`/`whnf`) in the lemmas involving `K ⊗[ℚ] m₀.range` / the image
subalgebra `m₀.range` and in `exists_rightInverse_of_surjective`; the drafts
must be restructured (or the image-field type replaced by a lower-cost
construction) before they can compile under the low beat cap.  Still to do
after that: the `O`-lattice `V_O = W₀ ∩ L_O` via `AlternateRankTwoAssembly`,
adic continuity from `JOne.exists_finiteDimensional_smul_eq_self_of_torsion`,
the charpoly/determinant packaging with `pairingJOne_baseChange_frobenius_similitude`
and `charpoly_eq_of_lattice_data`, and the fresh-named alternate 727 theorem
for compatible `Λ` (manager's note allows using the existing mechanical
headline name after moving the mechanical module to `Reserve/`; no move/swap
was performed in this landing, and the mechanical
`exists_galoisRepAdic_charpoly_frobenius_of_heckeDiamondChar` remains the only
declaration of that name).


**Landing update (eigenspace nondegeneracy, alternate WP2/WP3).**  The
eigenspace nondegeneracy step is now landed as the new tier-3 (unwired) module
`lean/FLTForHuman/ModularCurve/X1/TateEigenspaceNondegenerate.lean`.  It
replaces the stalled image-subalgebra/tensor construction in `Alt2`/`Alt2b` by
the manager's squarefree/commuting-semisimple-operator route: the abstract
lemmas `isCompl_ker_range_of_isSemisimple`, `listKer`/`listRange` splitting
`isCompl_listKer_listRange_aux` for a list of commuting semisimple
endomorphisms, and `bilinear_orthogonal_listRange`; the reducedness inputs
`minpoly_squarefree_of_isReduced`, `actionK_isSemisimple`,
`actionOp_isSemisimple`; the basis-span comparison
`eigenspaceW_eq_listKer`; and the headline statement
`ModularCurve.eigenspaceW_pairing_nondegenerate`, which shows that the
base-changed pairing `pairingJOneK N p K` restricted to
`ModularCurve.Hecke.eigenspaceW M N p hMN K m₀` is nondegenerate.  Gates:
locked target `FLTForHuman.ModularCurve.X1.TateEigenspaceNondegenerate` build
exit 0 with no new-module warnings; `check_port --force` tier-3 0/0; `dedup
--within` 0 clusters; `move_dead --select dead` 0 dead; `#print axioms` for
`eigenspaceW_pairing_nondegenerate` is
`[propext, Classical.choice, Quot.sound]`; logs under `lean/tmp/wave15/`
(`build-eigennondeg.log`, `check-eigennondeg.log`, `dedup-eigennondeg.log`,
`dead-eigennondeg.log`, `ax-eigennondeg.log`).  No mechanical/final-ladder or
`Reserve` module or `spec-pin` wire was touched, and the mechanical
`exists_galoisRepAdic_charpoly_frobenius_of_heckeDiamondChar` remains the only
declaration of that name.  Remaining alternate-WP3 items: assemble the rank-two
data using `AlternateRankTwoAssembly` (the `O`-lattice `V_O = W₀ ∩ L_O`,
rank/free finiteness, Galois stability, adic continuity from
`JOne.exists_finiteDimensional_smul_eq_self_of_torsion`, the quadratic relation
from `frobeniusQuadratic_tateModule_jOne`, and the charpoly/determinant
packaging with `pairingJOne_baseChange_frobenius_similitude` and
`charpoly_eq_of_lattice_data`), then derive the fresh-named alternate 727
theorem for compatible `Λ` (`exists_minimalLevel_KCharacter_of_Λ` plus
level-transport); the manager's optional `Reserve/` swap for the mechanical
headline has not been performed.

## 48. Alternate WP3 rank-two assembly and fresh-named 727 theorem — landed (2026-12-27)

`FLTForHuman/ModularCurve/X1/MinimalLevelGaloisRep.lean` (new tier-3 module,
1057 lines) completes the alternate rank-two assembly for arbitrary compatible
`Λ : rationalHeckeAlgebraOne p (J₁ M) →+* K`.  Public headline:

`ModularCurve.exists_galoisRepAdic_charpoly_frobenius_of_compatible`

with the same statement shape as the mechanical row 727 (including the
`letI := heckeModuleOneBar M` target) and fresh name; it constructs a
`GaloisRepAdic O` from the minimal-level eigenspace `eigenspaceW` of
`exists_minimalLevel_KCharacter_of_Λ`, proves the Frobenius charpoly
`X² - d a X + d ℓ` for all `ℓ ∤ M p` and unramifiedness at every such `ℓ`.
The module uses `eigenspaceW_pairing_nondegenerate` for nondegeneracy on `W₀`,
`tateEmbedAdd`/`span_tateEmbedAdd_eq_top` for the integral Tate module in
`K ⊗ V_p`, `periodLattice_isLattice/free/finrank` for the Galois-stable
`O`-lattice `minimalLevelVO = periodLattice W₀ ι` (free rank 2),
`periodLattice_isAdicContinuous` with
`JOne.exists_finiteDimensional_smul_eq_self_of_torsion` for adic continuity,
`frobeniusQuadratic_tateModule_jOne` plus `goodPsiAlg` generator matching for
the quadratic relation on `W₀`, `pairingJOne_baseChange_frobenius_similitude`
plus `det_eq_of_alternating_similitude` for `det = d ℓ`, and
`charpoly_eq_of_lattice_data` for the charpoly.  Gates: locked target build
exit 0 with no new-module warnings (`lean/tmp/wave16/build-minimal.log`);
tier-3 `check_port --force` 0 mismatch / 0 missing / 0 own
(`check-minimal.log`); `dedup --within` 0 clusters (`dedup-minimal.log`);
`move_dead --select dead` 0 dead (`dead-minimal.log`); `#print axioms` on the
headline is `[propext, Classical.choice, Quot.sound]` (`ax-minimal.log`).
No mechanical/final-ladder module, `Reserve` module, `AlternateRankTwoAssembly`
module name, or `spec-pin` wire was touched; the manager's headline swap /
mechanical retirement to `Reserve/` and module-name rectification remain for
the manager.

**2026-12-28 — alternate 727 headline swap, mechanical retirement, and name rectification.**
`FLTForHuman/ModularCurve/X1/MinimalLevelGaloisRep.lean` now carries the live
headline `ModularCurve.exists_galoisRepAdic_charpoly_frobenius_of_heckeDiamondChar`
with the pin `spec-pin:` wires; the four alternate helper declarations
(`tateEmbedAdd`, `tateEmbedAdd_smul`, `tateEmbedAdd_galois`,
`span_tateEmbedAdd_eq_top`) were made `private`, and `check_port --force` is
`1 ok / 0 mismatch / 0 missing / 0 own` for the live module. The mechanical row
727 module and its four mechanical prerequisites (`Period/ParabolicHomsDual`,
`TateModule/DiamondMulCoordDet`, `TateModule/NonemptyBasisFinTwo`,
`X1/RationalRankTwoNebentypus`, `X1/GaloisRepAdicCharpoly`) were moved to
`Reserve/ModularCurve/...`, with internal imports retargeted; all five remain
`check_port` green (`5 ok / 0 mismatch / 0 missing / 0 own`) and the Reserve
target builds green. `FLTForHuman/ModularForms/AdicGaloisRep.lean` now imports
the live `MinimalLevelGaloisRep`; its build and `WeightOneGaloisRep` are green.
`ModularCurve/X1/AlternateRankTwoAssembly.lean` was renamed to
`ModularCurve/X1/RankTwoEigenspaceAssembly.lean` (no proof-strategy name) and
the import in `MinimalLevelGaloisRep` updated. No `FLTForHuman` module imports
`Reserve`.

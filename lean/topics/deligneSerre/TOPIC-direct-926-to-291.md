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
mathematics, and records the one dependency fork (row 536 and its 302/875 premises) that has to be
settled before dispatching the 319 order.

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
| 1 | good-reduction Eichler–Shimura congruence on `V_p(J₁(M))` | 350–500 | mostly new; reduction machinery exists but the Jacobian torsion-specialization statement does not | smooth-proper reduction / moving divisors off cusps and supersingular `j ∈ 𝔽_{ℓ²}` |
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

1. A **torsion-specialization / injectivity theorem** for reduction of `J₁(M)` at `ℓ ∤ M` on
   prime-to-`ℓ` torsion (the port has the `q`-expansion reduction and the elliptic `reduceHom`,
   not the Jacobian statement);
2. the **ordinary-support divisor representation** (moving a degree-0 divisor off the cusps and
   off the supersingular `j ∈ 𝔽_{ℓ²}`), built from the ported Riemann–Roch/place-reduction and
   constant-field-extension layers;
3. the **connected–étale split** of the `ℓ`-isogeny correspondence on the lifted `ℓ`-torsion and
   its identification with `Frob_ℓ` and `⟨ℓ⟩ Frob_ℓ^{-1}`;
4. the **`T_ℓ = ⟨ℓ⟩ σ + ℓ σ^{-1}`** theorem and its corollary `IsUnramifiedAt ℓ` on the rational
   Tate module (or on the `J₁` representation used by 319/727).

**Risk.** This is the only genuinely scheme-flavoured step in the plan. The tree has no
scheme-theoretic `IgusaScheme` / Neron model / `GoodReductionJacobian` module (the names in the
pin's attribute walls are not ported). The route should therefore be written in the port's
existing **constant/`q`-expansion reduction** language (`ReductionInputsQExpModL` /
`ConstantReduction`) and **divisor/place** language, not as a new Neron-model development. If a
smooth-proper-model theorem is unavoidable, scout it in a gitignored `Scratch.lean` before
committing to the full 350–500-line estimate. The same WP is also where a direct proof may need
`ℓ ≠ p` (`p` is the Tate-module prime) and `ℓ ∤ M`; both belong in the statement from the start.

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
row 319, over the plan's 600–900-line post-727 budget. The direct plan instead takes the
eigenvalue character directly from the `W₀`/`W_K` construction of WP2/WP3 (or from the ported
`CuspForm.IsEigenformWith` Hecke-eigenvalue API) and does not need 536's period-lattice
linear-independence route. **This is the main fork to settle before dispatching 319**: if the
direct construction of `Λ` is not available from the `m_Λ` eigenspace, the fallback is to take
the ready row 302 and rows 875/536, which adds ~1.7k lines and changes the total estimate to the
~2.5k–3.5k range. A scout in `Scratch.lean` on the direct `Λ` construction is the first step of
the 319 order.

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
2. **The 319/536 fork.** The pin's 319 proof needs row 536, which needs ready row 302 and unported
   row 875. Settle the direct eigenvalue-character construction first; do not silently let 319
   pull in 1,713 lines. Record the decision in this file before dispatch.
3. **Good reduction without a Neron model.** The port's good-reduction assets are
   constant/`q`-expansion reduction and divisor/place reduction; a smooth-proper-scheme route
   would be new. Keep WP1 at the `ReductionInputsQExpModL` / `ConstantReduction` level where
   possible.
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

1. **Scout (gitignored `Scratch.lean`, no module):** test the direct 319 eigenvalue-character
   construction from WP2/WP3 and the `V_p(J₁) ⊗ ℂ ≅ S₂ ⊕ conj S₂` bridge; decide the 536 fork.
2. **WP1** — good-reduction/Eichler–Shimura module. This is the first risk; if the
   constant-reduction route needs a new smooth-proper statement, split out and report it before
   writing the 350–500-line body.
3. **WP2** — minimal-level/eigenpacket module(s), reusing the ported Weight-2 assets.
4. **WP3** — 727 module, above 926 + WP1 + WP2.
5. **WP4** — 319 (direct), then 455, then 271 (reusing `DeligneSerre/Lifting.lean`).
6. **WP5** — 291 assembly over 271 + the already-ported non-residual premises.

The gates are the ones the landed sets use: `0 mismatched / 0 missing` in `check_port`,
`scaffold_audit` complete, clean `#print axioms`, no `sorry`, zero-warning module build under
`LEAN_NUM_THREADS=3 timeout 110 flock /tmp/flt.lock lake build <module>`, and a short note in this
file (and in `TOPIC-remainder-top-down.md`) at each landing with the measured numbers. The
`TateCurve` leaves and the `XMult` column stay untouched throughout; the route is done when 291
lands with no new `TateCurve` or Petersson import.

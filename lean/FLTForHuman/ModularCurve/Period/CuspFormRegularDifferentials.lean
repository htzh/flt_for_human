/-
# The dimension bound for weight-two cusp forms

`Module.finrank ℂ (CuspForm (CohCarrier.GammaH M H) 2) ≤ AlgebraicCurve.genus ℂ (XH M H)` is the
missing half of `finrank ℂ S₂ = genus`; the other half is pinned at `Γ_H(M)`.

**The bound is proved on the `ℚ̄` side and transported by `genus`, not by a differential map.**
The cusp form → regular differential direction is pinned only at `ℚ̄`, and a
`ℚ̄ → ℂ` base change of regular differentials is not in the tree. It is not needed: a
`ℂ`-basis of the cusp forms with rational `q`-coefficients is `ℚ̄`-independent, so the `ℚ̄`-dimension
of its `ℚ̄`-span is the `ℂ`-dimension of the whole space; `regularDifferentials ℚ̄` has `ℚ̄`-dimension
`genusFF ℚ̄`, and that is the `ℂ` genus of `X_H(M)` (`genus_XH_eq_genusFF_bar`). So a `ℚ̄`-linear
injection of the cusp forms is enough, and no base change of differentials is used.

Everything below is glue: the two field data, the `genus`/`genusFF` dictionaries at `ℂ` and `ℚ̄`,
and the comparison of the two. The mathematics is the pin's; this module states where the
spellings meet. Its proof blocks mirror the pin's, so the `haveI` style switch is kept.
-/
import FLTForHuman.ModularCurve.Period.CuspFormDifferentialGammaH
import FLTForHuman.ModularCurve.Period.HeckeAbelJacobi
import FLTForHuman.ModularCurve.Period.QExpansionDerivative
import FLTForHuman.ModularCurve.QExpansionDifferentialLift
import FLTForHuman.ModularCurve.X1.GenusBound
import FLTForHuman.ModularCurve.X1.FunctionFieldConstExt
import FLTForHuman.ModularCurve.XH.FunctionField
import FLTForHuman.AlgebraicCurve.AbelJacobi.Surface
import FLTForHuman.AlgebraicCurve.Canonical.RegularDifferentialsFinrank
import FLTForHuman.AlgebraicCurve.ResidueTheorem.RRAssembly

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open AlgebraicCurve

namespace ModularCurve

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

local notation "KK" => ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)
local notation "FF" =>
  ModularCurve.qExpFunctionFieldC (AlgebraicClosure ℚ) (CohCarrier.GammaH M H)

/-- The complex function field of `X_H(M)` is a one-variable function field over `ℂ`. -/
theorem isFunctionField_XH : IsFunctionField ℂ ↥KK :=
  ⟨HeckeAbelJacobiH.exists_transcendental_xH M H⟩

/-- Its `ℚ̄` counterpart, in the pin's spelling. -/
theorem isFunctionField_qExpFunctionFieldC_bar :
    IsFunctionField (AlgebraicClosure ℚ) ↥FF := by
  obtain ⟨x, -, hx, hfin⟩ :=
    exists_transcendental_finiteDimensional_qExpFunctionFieldC_of_isAlgClosed
      (AlgebraicClosure ℚ) (CohCarrier.GammaH M H) (CohCarrier.translation_mem_GammaH M H)
  exact ⟨x, hx, hfin⟩

omit [NeZero M] in
/-- `xHFunctionFieldBar` is the `ℚ̄`-base change of the `ℚ` field. -/
theorem xHFunctionFieldBar_eq : ModularCurve.xHFunctionFieldBar M H = FF :=
  laurentBaseChange_qExpFunctionFieldC_eq (AlgebraicClosure ℚ) (CohCarrier.GammaH M H)

omit [NeZero M] in
/-- `X_H(M)`'s complex field is `qExpFunctionFieldC ℂ Γ_H`. -/
theorem laurentBaseChange_XH_eq :
    (KK : IntermediateField ℂ (LaurentSeries ℂ)) =
      ModularCurve.qExpFunctionFieldC ℂ (CohCarrier.GammaH M H) :=
  laurentBaseChange_qExpFunctionFieldC_eq ℂ (CohCarrier.GammaH M H)

/-- The cohomological genus is a `q`-expansion invariant, hence the same over `ℂ` and `ℚ̄`. -/
theorem genusFF_XH_eq :
    genusFF ℂ ↥KK = genusFF (AlgebraicClosure ℚ) ↥FF := by
  rw [laurentBaseChange_XH_eq M H]
  exact genusFF_qExpFunctionFieldC_eq_of_ringHom (K₀ := AlgebraicClosure ℚ) (K := ℂ)
    (IsAlgClosed.lift (R := ℚ) (M := ℂ) (S := AlgebraicClosure ℚ)).toRingHom
    (CohCarrier.GammaH M H) (isFunctionField_qExpFunctionFieldC_bar M H).exists_transcendental

/-- **`genus = genusFF` at `X_H(M)` over `ℂ`.** -/
theorem genus_XH_eq_genusFF :
    haveI := isFunctionField_XH M H
    genus ℂ ↥KK = genusFF ℂ ↥KK := by
  haveI := isFunctionField_XH M H
  obtain ⟨x, hx, hfin⟩ := HeckeAbelJacobiH.exists_transcendental_xH M H
  haveI := hfin
  haveI : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ ({x} : Set ↥KK)) ↥KK :=
    Algebra.IsAlgebraic.of_finite _ _
  have hsep : Algebra.IsSeparable (IntermediateField.adjoin ℂ ({x} : Set ↥KK)) ↥KK :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : ∀ v : Place ℂ ↥KK, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  obtain ⟨hRR, hC⟩ := RiemannHurwitzCount.riemannRoch_and_constantsAreBase_pkg ℂ x hx hfin hsep
  have hSG : StichtenothGenusExists ℂ ↥KK := stichtenothGenusExists_of_isCurveOver hC
  have hWDA : WeilDualityAdelic ℂ ↥KK :=
    weilDualityAdelic_of_functionFieldRiemannRoch_of_stichtenothGenusExists hRR hSG
  exact genus_eq_genusFF hRR hWDA hC

/-- `genus = genusFF` over `ℚ̄`; stated with the canonical-divisor instance supplied. -/
theorem genus_bar_eq_genusFF [HasCanonicalDivisor (K := AlgebraicClosure ℚ) (F := ↥FF)] :
    genus (AlgebraicClosure ℚ) ↥FF = genusFF (AlgebraicClosure ℚ) ↥FF := by
  haveI := isFunctionField_qExpFunctionFieldC_bar M H
  obtain ⟨x, hx, hfin⟩ := (isFunctionField_qExpFunctionFieldC_bar M H).exists_transcendental
  haveI := hfin
  haveI : Algebra.IsAlgebraic
      (IntermediateField.adjoin (AlgebraicClosure ℚ) ({x} : Set ↥FF)) ↥FF :=
    Algebra.IsAlgebraic.of_finite _ _
  have hsep :
      Algebra.IsSeparable (IntermediateField.adjoin (AlgebraicClosure ℚ) ({x} : Set ↥FF)) ↥FF :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : IsCurveOver (AlgebraicClosure ℚ) ↥FF :=
    isCurveOver_of_transcendental_of_perfectField hx hfin
  haveI : Algebra.EssFiniteType (AlgebraicClosure ℚ) ↥FF :=
    essFiniteType_of_transcendental_of_finiteDimensional hx hfin
  haveI : ∀ v : Place (AlgebraicClosure ℚ) ↥FF, v.DCoordGenerates :=
    dCoordGenerates_of_isCurveOver
  obtain ⟨hRR, hC⟩ :=
    RiemannHurwitzCount.riemannRoch_and_constantsAreBase_pkg (AlgebraicClosure ℚ) x hx hfin hsep
  have hSG : StichtenothGenusExists (AlgebraicClosure ℚ) ↥FF :=
    stichtenothGenusExists_of_isCurveOver hC
  have hWDA : WeilDualityAdelic (AlgebraicClosure ℚ) ↥FF :=
    weilDualityAdelic_of_functionFieldRiemannRoch_of_stichtenothGenusExists hRR hSG
  exact genus_eq_genusFF hRR hWDA hC

/-- **The two genuses coincide**: the `ℂ` genus of `X_H(M)` is the pin's
`genusFF ℚ̄ (xHFunctionFieldBar)`. This is the statement that lets a `ℚ̄`-dimension bound be read
as a `ℂ`-dimension bound. -/
theorem genus_XH_eq_genusFF_bar :
    haveI := isFunctionField_XH M H
    genus ℂ ↥KK = genusFF (AlgebraicClosure ℚ) ↥(ModularCurve.xHFunctionFieldBar M H) := by
  haveI := isFunctionField_XH M H
  rw [genus_XH_eq_genusFF M H, genusFF_XH_eq M H, xHFunctionFieldBar_eq M H]

/-- **The `ℚ̄` dimension of the regular differentials is `genusFF`.** Stated without `genus`, so
that no canonical-divisor instance has to be in scope at a use site. -/
theorem finrank_regularDifferentials_bar_eq_genusFF :
    Module.finrank (AlgebraicClosure ℚ) ↥(regularDifferentials (AlgebraicClosure ℚ) ↥FF) =
      genusFF (AlgebraicClosure ℚ) ↥FF := by
  haveI hQ := isFunctionField_qExpFunctionFieldC_bar M H
  obtain ⟨x, hx, hfin⟩ := hQ.exists_transcendental
  haveI := hfin
  haveI : IsCurveOver (AlgebraicClosure ℚ) ↥FF :=
    isCurveOver_of_transcendental_of_perfectField hx hfin
  haveI : Algebra.EssFiniteType (AlgebraicClosure ℚ) ↥FF :=
    essFiniteType_of_transcendental_of_finiteDimensional hx hfin
  haveI : HasCanonicalDivisor (K := AlgebraicClosure ℚ) (F := ↥FF) :=
    hasCanonicalDivisor_of_isCurveOver (K := AlgebraicClosure ℚ) (F := ↥FF)
  rw [← genus_bar_eq_genusFF M H]
  exact (finite_and_finrank_regularDifferentials_eq_genus
    (K := AlgebraicClosure ℚ) (F := ↥FF)).2

/-- **The reduction.** A `ℚ̄`-dimension bound on the space of cusp forms — obtained from a
`ℚ̄`-linear injection of a spanning set with rational `q`-coefficients — is a `ℂ`-dimension bound
for the genus of `X_H(M)`. No base change of differentials is used, and the `ℚ̄` cusp-form space
and the `ℂ` one have the same dimension. -/
theorem finrank_cuspForm_le_genus_of_finrank_regularDifferentials_bar
    (h : Module.finrank ℂ (CuspForm (CohCarrier.GammaH M H) 2) ≤
      Module.finrank (AlgebraicClosure ℚ) ↥(regularDifferentials (AlgebraicClosure ℚ) ↥FF)) :
    haveI := isFunctionField_XH M H
    Module.finrank ℂ (CuspForm (CohCarrier.GammaH M H) 2) ≤ genus ℂ ↥KK := by
  haveI := isFunctionField_XH M H
  rw [genus_XH_eq_genusFF_bar M H, xHFunctionFieldBar_eq M H,
    ← finrank_regularDifferentials_bar_eq_genusFF M H]
  exact h

/-! ### The cuspidal-regularity hypothesis

`ModularCurve.smul_D_mem_regularDifferentials_qExpFunctionFieldC_algebraicClosure_of_mul_thetaL_jqModC_eq`
(the pinned `ℚ̄` regularity step, `S_` 583) takes a numerator `x` with
`x * thetaL jqModC = ofPowerSeries (a n)`, `a : ℕ → ℤ`. The two rows below supply that
hypothesis: `thetaL` is the `q`-Euler derivation, and `xBar` (the ported cusp-form
differential numerator) satisfies the equation with `jBar` for `jqModC`. -/

section CuspidalHypothesis

open QExpansionLift

/-- **The hypothesis of the `ℚ̄` regularity step, supplied from the ported cusp-form
differential.** For a weight-two cusp form of level `Γ_H(M)` whose `q`-coefficients are integers
`a n`, the numerator `xBar` of the ported `q`-expansion differential satisfies
`x * thetaL (jqModC) = ofPowerSeries (a n)`, with `jBar` standing for `jqModC`. -/
theorem exists_mul_thetaL_eq_of_qCoeff_intCast (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (ι₀ : AlgebraicClosure ℚ →+* ℂ)
    (f : CuspForm (CohCarrier.GammaH M H : Subgroup (GL (Fin 2) ℝ)) 2) (a : ℕ → ℤ)
    (ha : ∀ n : ℕ, ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) n = (a n : ℂ)) :
    ∃ x j : ↥(qExpFunctionFieldC (AlgebraicClosure ℚ) (CohCarrier.GammaH M H)),
      (j : LaurentSeries (AlgebraicClosure ℚ)) = jqModC (AlgebraicClosure ℚ) ∧
      (x : LaurentSeries (AlgebraicClosure ℚ)) *
          thetaL (AlgebraicClosure ℚ) (jqModC (AlgebraicClosure ℚ)) =
        HahnSeries.ofPowerSeries ℤ (AlgebraicClosure ℚ)
          (PowerSeries.mk fun n => (a n : AlgebraicClosure ℚ)) := by
  classical
  have hf : ∀ n : ℕ,
      ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) n ∈ ι₀.range := fun n =>
    ⟨(a n : AlgebraicClosure ℚ), by rw [map_intCast, ha n]⟩
  have hmem : Fbar (CohCarrier.GammaH M H)
      = qExpFunctionFieldC (AlgebraicClosure ℚ) (CohCarrier.GammaH M H) :=
    laurentBaseChange_qExpFunctionFieldC (AlgebraicClosure ℚ) (CohCarrier.GammaH M H)
  have hjbar : (jBar : LaurentSeries (AlgebraicClosure ℚ)) = jqModC (AlgebraicClosure ℚ) := by
    rw [jBar, ← jqModC_rat, coeffEmb]
    exact map_jqModC (algebraMap ℚ (AlgebraicClosure ℚ))
  have hPS : fBarPS (CohCarrier.GammaH M H) ι₀ f hf
      = PowerSeries.mk fun n => (a n : AlgebraicClosure ℚ) := by
    apply PowerSeries.map_injective (f := ι₀) ι₀.injective
    rw [map_fBarPS]
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    exact (ha n).trans (map_intCast ι₀ (a n)).symm
  refine ⟨⟨xBar _ ι₀ f hf, hmem ▸ xBar_mem M H ι₀ f hf⟩,
    ⟨jBar, hmem ▸ jBar_mem (CohCarrier.GammaH M H)⟩, hjbar, ?_⟩
  show xBar (CohCarrier.GammaH M H) ι₀ f hf *
      thetaL (AlgebraicClosure ℚ) (jqModC (AlgebraicClosure ℚ)) = _
  rw [OmegaGammaHCharZeroProof.thetaL_eq_qEuler, ← hjbar, xBar_mul_qEuler_jBar, fBar, hPS]

end CuspidalHypothesis

end ModularCurve

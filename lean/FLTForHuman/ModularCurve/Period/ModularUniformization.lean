/-
# Modular uniformization: the Hecke-equivariant `Pic⁰` presentation of `X_H(M)`

The pin's modular mouth

`ModularCurve.exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf`

is assembled here from the Hecke-independent Abel–Jacobi layer
(`ModularUniformizationBase`) and the algebraic Pic⁰ Hecke/diamond equivariance
(`Pic0Equivariance`).  The Hecke `T_ℓ`/`U_q`/diamond clauses are transported from
`algebraicAbelJacobi_modularCurveBridgeData_equivariant`, together with its
identification with the modular Abel–Jacobi map; complex-conjugation equivariance
is `abelJacobi_conj` from the base layer.  No divisor-level `HeckeAbelJacobi`
row is needed.

spec-pin: Theorems/Thm_ModularCurve_exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf.lean
spec-pin: P2M/Sol/S_ModularCurve_exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf.lean
-/
import FLTForHuman.ModularCurve.Period.ModularUniformizationBase
import FLTForHuman.ModularCurve.Period.Pic0Equivariance

set_option autoImplicit false

noncomputable section

open UpperHalfPlane AlgebraicCurve Filter
open scoped MatrixGroups Topology ModularForm

namespace ModularCurve

namespace ModularUniformization

section FinalTheorem

/-- The closed modular Abel–Jacobi theorem for `X_H(M)` over `ℂ`.

The map
`abelJacobi : Pic⁰(X_H(M)) → Dual ℂ (S₂(Γ_H(M))) ⧸ Λ_H`
is bijective and intertwines the algebraic Hecke operators with the transpose
`T_ℓ`, `U_q`, diamond and complex-conjugation operators on cusp forms.

This is the analytic-uniformization interface supplying the complex
`Pic⁰` presentation of `X_H(M)` to:
* `ModularCurve.exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf`
* `ModularCurve.exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf_complexConjugation`

The former is the consumer on the Deligne–Serre weight-one modularity-lifting
cone (at `H = ⊥`). The Hecke-input and period-lattice stability hypotheses are
no longer assumptions of this statement: they are supplied by
`ModularCurve.heckeInputsHAlong`, `ModularCurve.periodLatticeOf_gammaH_heckeDiamondStable`
and the private conjugation-stability lemma above (copied from
`Reserve/AbelJacobi/CriterionAtXH.lean` so that this module does not import the
retired bridge interface, which contains unproved statements). -/
theorem exists_abelJacobiUniformization
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    ∃ v : XHAbelJacobiMap M H, IsAbelJacobiUniformization M H v := by
  obtain ⟨D⟩ := ModularCurve.exists_complexPlaceDictionaryOf (CohCarrier.GammaH M H)
    (CohCarrier.translation_mem_GammaH M H) (ModularCurve.xHFunctionField M H) rfl
  have heq : ModularCurve.Hecke.algebraicAbelJacobi M H
      (modularCurveBridgeData (M := M) (H := H)) (D.pt UpperHalfPlane.I) = abelJacobi D :=
    ModularCurve.Hecke.algebraicAbelJacobi_modularCurveBridgeData_eq M H D
  obtain ⟨hT, hU, hD⟩ :=
    ModularCurve.Hecke.algebraicAbelJacobi_modularCurveBridgeData_equivariant M H D
  refine ⟨abelJacobi D, ?_⟩
  unfold IsAbelJacobiUniformization
  refine ⟨⟨abelJacobi_injective D, abelJacobi_surjective D⟩, ?_, ?_, ?_, ?_⟩
  · unfold IsAbelJacobiHeckeTEquivariant
    intro ℓ hℓ hℓM z φ hz
    have hz' : ModularCurve.Hecke.algebraicAbelJacobi M H
        (modularCurveBridgeData (M := M) (H := H)) (D.pt UpperHalfPlane.I) z =
          Submodule.Quotient.mk φ := by
      rw [heq]; exact hz
    have h := hT ℓ hℓ hℓM z φ hz'
    simpa [heq] using h
  · unfold IsAbelJacobiHeckeUEquivariant
    intro q hq hqM z φ hz
    have hz' : ModularCurve.Hecke.algebraicAbelJacobi M H
        (modularCurveBridgeData (M := M) (H := H)) (D.pt UpperHalfPlane.I) z =
          Submodule.Quotient.mk φ := by
      rw [heq]; exact hz
    have h := hU q hq hqM z φ hz'
    simpa [heq] using h
  · unfold IsAbelJacobiDiamondEquivariant
    intro d σ hσ z φ hz
    have hz' : ModularCurve.Hecke.algebraicAbelJacobi M H
        (modularCurveBridgeData (M := M) (H := H)) (D.pt UpperHalfPlane.I) z =
          Submodule.Quotient.mk φ := by
      rw [heq]; exact hz
    have h := hD d σ hσ z φ hz'
    simpa [heq] using h
  · unfold IsAbelJacobiConjEquivariant
    intro z φ φ' hφ hz
    exact abelJacobi_conj D z φ φ' hφ hz

end FinalTheorem

end ModularUniformization

export ModularUniformization (exists_abelJacobiUniformization)

/-- The pin's exact modular mouth statement, with the Hecke-input and
period-lattice-stability hypotheses kept explicit.  It follows from the closed
form `ModularUniformization.exists_abelJacobiUniformization` by unfolding the
named predicates. -/
theorem exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (hinC : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩;
      ModularCurve.HeckeInputsHAlong ℂ M H ℓ)
    (hstT : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M), ∀ v ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H),
      (CuspForm.heckeTLinH 2 hℓ hℓM).dualMap v ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H))
    (hstU : ∀ (q : ℕ), q.Prime → q ∣ M → ∀ v ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H),
      (CuspForm.heckeULinH 2 q).dualMap v ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H))
    (hstD : ∀ (d : (ZMod M)ˣ), ∀ v ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H),
      (CuspForm.diamondLinH 2 d).dualMap v ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H))
    (hstC : ∀ (φ φ' : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2)),
      (∀ f g : CuspForm (CohCarrier.GammaH M H) 2,
        (∀ τ : UpperHalfPlane, g τ = (starRingEnd ℂ) (f (UpperHalfPlane.J • τ))) →
          φ' g = -(starRingEnd ℂ) (φ f)) →
      φ ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H) →
        φ' ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H)) :
    ∃ v : AlgebraicCurve.Pic0 ℂ ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)) →+
        (Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2) ⧸ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H)),
      Function.Bijective v ∧
      (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
          (z : AlgebraicCurve.Pic0 ℂ ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)))
          (φ : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2)),
        v z = Submodule.Quotient.mk φ →
        v ((haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩; ModularCurve.heckeOperatorHAlong ℂ M H ℓ) z) =
          Submodule.Quotient.mk ((CuspForm.heckeTLinH 2 hℓ hℓM).dualMap φ)) ∧
      (∀ (q : ℕ) (hq : q.Prime), q ∣ M →
          ∀ (z : AlgebraicCurve.Pic0 ℂ ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)))
          (φ : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2)),
        v z = Submodule.Quotient.mk φ →
        v ((haveI : NeZero q := ⟨hq.ne_zero⟩; ModularCurve.heckeOperatorHAlong ℂ M H q) z) =
          Submodule.Quotient.mk ((CuspForm.heckeULinH 2 q).dualMap φ)) ∧
      (∀ (d : (ZMod M)ˣ)
          (σ : ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)) ≃ₐ[ℂ]
            ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H))),
        (∀ (k : ℤ) (f g : ModularForm (CohCarrier.GammaH M H : Subgroup (GL (Fin 2) ℝ)) k)
            (pf pg : PowerSeries ℤ) (hf : ModularCurve.IsIntegralQExp f pf) (hg : ModularCurve.IsIntegralQExp g pg)
            (hg0 : ModularCurve.intSeriesC ℚ pg ≠ 0) (γ : SL(2, ℤ)),
            γ ∈ CongruenceSubgroup.Gamma0 M → ((γ 0 0 : ℤ) : ZMod M) = (d : ZMod M) →
            ((σ ⟨ModularCurve.coeffEmb ℂ (ModularCurve.intSeriesC ℚ pf / ModularCurve.intSeriesC ℚ pg),
                  ModularCurve.coeffEmb_mem_laurentBaseChange ℂ
                    (ModularCurve.div_mem_qExpFunctionFieldC f g hf hg hg0)⟩ :
                ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H))) : LaurentSeries ℂ) *
                HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 (⇑g ∣[k] (γ : GL (Fin 2) ℝ))) =
              HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 (⇑f ∣[k] (γ : GL (Fin 2) ℝ)))) →
        ∀ (z : AlgebraicCurve.Pic0 ℂ ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)))
          (φ : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2)),
          v z = Submodule.Quotient.mk φ →
          v (AlgebraicCurve.SemilinearAut.ofAlgAut σ • z) =
            Submodule.Quotient.mk ((CuspForm.diamondLinH 2 d).dualMap φ)) ∧
      ∀ (z : AlgebraicCurve.Pic0 ℂ ↥(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)))
        (φ φ' : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M H) 2)),
        (∀ f g : CuspForm (CohCarrier.GammaH M H) 2,
          (∀ τ : UpperHalfPlane, g τ = (starRingEnd ℂ) (f (UpperHalfPlane.J • τ))) →
            φ' g = -(starRingEnd ℂ) (φ f)) →
        v z = Submodule.Quotient.mk φ →
        v (complexConjAlgEquiv • z) = Submodule.Quotient.mk φ' := by
  have _ := hinC
  have _ := hstT
  have _ := hstU
  have _ := hstD
  have _ := hstC
  obtain ⟨v, hv⟩ := ModularUniformization.exists_abelJacobiUniformization M H
  refine ⟨v, ?_⟩
  simpa only [IsAbelJacobiUniformization, IsAbelJacobiHeckeTEquivariant,
    IsAbelJacobiHeckeUEquivariant, IsAbelJacobiDiamondEquivariant,
    IsAbelJacobiConjEquivariant, IsConjPartner, IsDiamondAutXH] using hv

end ModularCurve

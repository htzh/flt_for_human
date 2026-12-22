/-
Layer 3 — commutation laws for the `Γ_H(M)` diamond and `T_ℓ` operators.

The five laws formerly sealed as fields of `ModularCurveBridgeData` are proved here
from the q-expansion data exposed by the interface:

* `diamondOp_one`, `diamondOp_mul`, `diamondOp_comm` follow from
  `B.diamondOp_qExpansion` and equality of cusp forms from all q-coefficients;
* `heckeT_comm_diamond` and `heckeT_comm_heckeT` first identify an arbitrary
  operator with the diamond-twisted q-expansion law as `CuspForm.heckeTLinH`
  (`qCoeff_heckeTLinH`), and then use the classical `Γ_H` commutation theorem.

**Temporary dependency (Phase 1 hole).** The three diamond laws have a clean
q-expansion proof with no legacy imports.  The two `T_ℓ` commutation laws still
consume `CuspForm.heckeTLinH_heckeULinH_diamondLinH_comm` from
`ModularForms/PrimitiveFormBasis.lean`; replacing that with the double-coset
conjugation proof of `Γ_H(M) D Γ_H(M)` is the remaining Layer 3 cleanup.
-/
import FLTForHuman.ModularCurve.ModularCurveBridgeInterface
import FLTForHuman.Hecke.CuspFormHecke
import FLTForHuman.ModularForms.PrimitiveFormBasis

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicCurve
open scoped MatrixGroups ModularForm

namespace ModularCurve

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

/-- `(1 : ℝ)` is a strict period for `Γ_H(M)`. -/
private theorem one_mem_strictPeriods_GammaH' :
    (1 : ℝ) ∈ ((CohCarrier.GammaH M H : Subgroup SL(2, ℤ)) :
      Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  have hT : ModularGroup.T ∈ CohCarrier.GammaH M H :=
    CohCarrier.translation_mem_GammaH M H
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem hT]
  exact AddSubgroup.mem_zmultiples 1

/-- Equality of `Γ_H(M)` cusp forms from equality of their `q`-expansions. -/
private theorem eq_of_qExpansion_eq {f g : SH M H}
    (h : UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ) =
      UpperHalfPlane.qExpansion 1 (⇑g : UpperHalfPlane → ℂ)) : f = g := by
  apply ModularFormClass.eq_of_forall_qCoeff_eq one_mem_strictPeriods_GammaH'
  intro n
  exact congrArg (fun s => s.coeff n) h

/-- Slash by the chosen lift of a unit is `CuspForm.diamondLinH`. -/
private lemma coe_diamondLinH_slash (d : (ZMod M)ˣ) (f : SH M H) :
    (⇑(CuspForm.diamondLinH (H := H) 2 d f) : UpperHalfPlane → ℂ) =
      (⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        ((Matrix.SpecialLinearGroup.mapGL ℝ
          (CohCarrier.gammaLift M d : SL(2, ℤ)) : GL (Fin 2) ℝ)) :=
  CuspForm.coe_diamondLinH_apply 2 (CuspForm.stableD M H 2) d f

/-- Two slashes by `Γ₀(M)` lifts with the same lower-right unit agree on a
`Γ_H(M)`-form. -/
private lemma slash_gammaLift_eq (f : SH M H) (d : (ZMod M)ˣ)
    (σ : CongruenceSubgroup.Gamma0 M)
    (hσ : CohCarrier.gamma0Units M σ = d) :
    (⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        ((Matrix.SpecialLinearGroup.mapGL ℝ (σ : SL(2, ℤ)) : GL (Fin 2) ℝ)) =
      (⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        ((Matrix.SpecialLinearGroup.mapGL ℝ
          (CohCarrier.gammaLift M d : SL(2, ℤ)) : GL (Fin 2) ℝ)) := by
  have h := CohCarrier.slash_mapGL_eq_of_gamma0Units_eq (k := 2)
    (H := H)
    (fun γ hγ => SlashInvariantFormClass.slash_action_eq f γ hγ)
    σ (CohCarrier.gammaLift M d)
    (hσ.trans (CohCarrier.gamma0Units_gammaLift d).symm) 1
  simpa using h

/-- `B.diamondOp` is the classical `Γ_H(M)` diamond operator. -/
theorem diamondOp_eq_diamondLinH (B : ModularCurveBridgeData M H)
    (d : (ZMod M)ˣ) :
    B.diamondOp d = CuspForm.diamondLinH (H := H) 2 d := by
  apply LinearMap.ext
  intro f
  apply eq_of_qExpansion_eq
  rw [B.diamondOp_qExpansion d f, coe_diamondLinH_slash d f]

/-- The diamond operator at `1` is the identity. -/
theorem ModularCurveBridgeData.diamondOp_one (B : ModularCurveBridgeData M H) :
    B.diamondOp 1 = (LinearMap.id : SH M H →ₗ[ℂ] SH M H) := by
  apply LinearMap.ext
  intro f
  apply eq_of_qExpansion_eq
  rw [B.diamondOp_qExpansion 1 f]
  have hmem : (CohCarrier.gammaLift M (1 : (ZMod M)ˣ) : SL(2, ℤ)) ∈
      CohCarrier.GammaH M H := by
    rw [CohCarrier.mem_GammaH_iff]
    refine ⟨(CohCarrier.gammaLift M 1).2, ?_⟩
    rw [CohCarrier.gamma0Units_gammaLift]
    exact one_mem H
  have hinv := SlashInvariantFormClass.slash_action_eq f
    ((Matrix.SpecialLinearGroup.mapGL ℝ
      (CohCarrier.gammaLift M (1 : (ZMod M)ˣ) : SL(2, ℤ)) : GL (Fin 2) ℝ))
    (Subgroup.mem_map_of_mem _ hmem)
  have hinv' : (⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
      ((Matrix.SpecialLinearGroup.mapGL ℝ
        (CohCarrier.gammaLift M (1 : (ZMod M)ˣ) : SL(2, ℤ)) : GL (Fin 2) ℝ)) = ⇑f := hinv
  rw [hinv']
  rfl

/-- The diamond operators multiply. -/
theorem ModularCurveBridgeData.diamondOp_mul (B : ModularCurveBridgeData M H)
    (d d' : (ZMod M)ˣ) :
    B.diamondOp (d * d') = (B.diamondOp d).comp (B.diamondOp d') := by
  apply LinearMap.ext
  intro f
  apply eq_of_qExpansion_eq
  rw [LinearMap.comp_apply, diamondOp_eq_diamondLinH B (d * d'),
    diamondOp_eq_diamondLinH B d, diamondOp_eq_diamondLinH B d']
  rw [coe_diamondLinH_slash (d * d') f,
    coe_diamondLinH_slash d (CuspForm.diamondLinH 2 d' f),
    coe_diamondLinH_slash d' f]
  -- `(f | γ_{d'}) | γ_d = f | (γ_{d'} * γ_d)`, and the products agree modulo `Γ_H`.
  rw [← SlashAction.slash_mul]
  have hprod :
      (Matrix.SpecialLinearGroup.mapGL ℝ
          (CohCarrier.gammaLift M d' : SL(2, ℤ)) : GL (Fin 2) ℝ) *
        (Matrix.SpecialLinearGroup.mapGL ℝ
          (CohCarrier.gammaLift M d : SL(2, ℤ)) : GL (Fin 2) ℝ) =
      (Matrix.SpecialLinearGroup.mapGL ℝ
          ((CohCarrier.gammaLift M d' * CohCarrier.gammaLift M d : CongruenceSubgroup.Gamma0 M) :
            SL(2, ℤ)) : GL (Fin 2) ℝ) := by
    rw [← map_mul]
    rfl
  rw [hprod]
  have hunit : CohCarrier.gamma0Units M
      (CohCarrier.gammaLift M d' * CohCarrier.gammaLift M d) = d * d' := by
    rw [map_mul, CohCarrier.gamma0Units_gammaLift, CohCarrier.gamma0Units_gammaLift,
      mul_comm]
  exact congrArg (UpperHalfPlane.qExpansion 1)
    (slash_gammaLift_eq f (d * d')
      (CohCarrier.gammaLift M d' * CohCarrier.gammaLift M d) hunit).symm

/-- The diamond operators commute pairwise. -/
theorem ModularCurveBridgeData.diamondOp_comm (B : ModularCurveBridgeData M H)
    (d d' : (ZMod M)ˣ) :
    (B.diamondOp d).comp (B.diamondOp d') =
      (B.diamondOp d').comp (B.diamondOp d) := by
  rw [← ModularCurveBridgeData.diamondOp_mul B d d',
    ← ModularCurveBridgeData.diamondOp_mul B d' d, mul_comm d d']

/-- An operator with the diamond-twisted `q`-expansion law of `T_ℓ` is
`CuspForm.heckeTLinH`. -/
theorem heckeTLinH_eq_of_qExpLaw (B : ModularCurveBridgeData M H)
    {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (T : SH M H →ₗ[ℂ] SH M H)
    (hTlaw : ∀ (f : SH M H) (n : ℕ),
      (UpperHalfPlane.qExpansion 1 (⇑(T f) : UpperHalfPlane → ℂ)).coeff n =
        (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * ℓ) +
          (ℓ : ℂ) *
            (if ℓ ∣ n then
              (UpperHalfPlane.qExpansion 1
                (⇑(B.diamondOp (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) :
                  UpperHalfPlane → ℂ)).coeff (n / ℓ)
            else 0)) :
    T = CuspForm.heckeTLinH (H := H) 2 hℓ hℓM := by
  apply LinearMap.ext
  intro f
  apply eq_of_qExpansion_eq
  ext n
  change (UpperHalfPlane.qExpansion 1 (⇑(T f) : UpperHalfPlane → ℂ)).coeff n =
    (UpperHalfPlane.qExpansion 1
      (⇑(CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f) : UpperHalfPlane → ℂ)).coeff n
  rw [hTlaw f n]
  have hlaw := Hecke.qCoeff_heckeTLinH M H hℓ hℓM f n
  change (UpperHalfPlane.qExpansion 1
      (⇑(CuspForm.heckeTLinH 2 hℓ hℓM f) : UpperHalfPlane → ℂ)).coeff n =
    ((UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * ℓ) +
      (ℓ : ℂ) *
        (if ℓ ∣ n then
          (UpperHalfPlane.qExpansion 1
            (⇑(CuspForm.diamondLinH 2
              (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) : UpperHalfPlane → ℂ)).coeff
            (n / ℓ)
        else 0)) at hlaw
  have hdiag :
      (UpperHalfPlane.qExpansion 1
        (⇑(B.diamondOp (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) :
          UpperHalfPlane → ℂ)).coeff (n / ℓ) =
      ModularFormClass.qCoeff
        (⇑(CuspForm.diamondLinH 2 (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f)) (n / ℓ) := by
    change (UpperHalfPlane.qExpansion 1
        (⇑(B.diamondOp (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) :
          UpperHalfPlane → ℂ)).coeff (n / ℓ) =
      (UpperHalfPlane.qExpansion 1
        (⇑(CuspForm.diamondLinH (H := H) 2
          (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) : UpperHalfPlane → ℂ)).coeff (n / ℓ)
    rw [← diamondOp_eq_diamondLinH B (CohCarrier.unitOfPrimeNotDvd hℓ hℓM)]
  rw [hlaw]
  change (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * ℓ) +
      (ℓ : ℂ) *
        (if ℓ ∣ n then
          (UpperHalfPlane.qExpansion 1
            (⇑(B.diamondOp (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) :
              UpperHalfPlane → ℂ)).coeff (n / ℓ)
        else 0) =
    (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * ℓ) +
      (ℓ : ℂ) *
        (if ℓ ∣ n then
          ModularFormClass.qCoeff
            (⇑(CuspForm.diamondLinH 2 (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f)) (n / ℓ)
        else 0)
  rw [hdiag]

/-- A `T_ℓ` operator (characterised by its diamond-twisted q-expansion law)
commutes with every diamond operator. -/
theorem ModularCurveBridgeData.heckeT_comm_diamond
    (B : ModularCurveBridgeData M H)
    (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (T : SH M H →ₗ[ℂ] SH M H)
    (hTlaw : ∀ (f : SH M H) (n : ℕ),
      (UpperHalfPlane.qExpansion 1 (⇑(T f) : UpperHalfPlane → ℂ)).coeff n =
        (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * ℓ) +
          (ℓ : ℂ) *
            (if ℓ ∣ n then
              (UpperHalfPlane.qExpansion 1
                (⇑(B.diamondOp (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) :
                  UpperHalfPlane → ℂ)).coeff (n / ℓ)
            else 0))
    (d : (ZMod M)ˣ) :
    T.comp (B.diamondOp d) = (B.diamondOp d).comp T := by
  rw [heckeTLinH_eq_of_qExpLaw B hℓ hℓM T hTlaw,
    diamondOp_eq_diamondLinH B d]
  apply LinearMap.ext
  intro f
  exact ((CuspForm.heckeTLinH_heckeULinH_diamondLinH_comm M H 2).2.2.1
    ℓ hℓ hℓM d f)

/-- Two `T_ℓ` operators, characterised by their diamond-twisted q-expansion
laws, commute with each other. -/
theorem ModularCurveBridgeData.heckeT_comm_heckeT
    (B : ModularCurveBridgeData M H)
    (ℓ m : ℕ) [NeZero ℓ] [NeZero m] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (hm : m.Prime) (hmM : ¬ m ∣ M)
    (T₁ T₂ : SH M H →ₗ[ℂ] SH M H)
    (h₁ : ∀ (f : SH M H) (n : ℕ),
      (UpperHalfPlane.qExpansion 1 (⇑(T₁ f) : UpperHalfPlane → ℂ)).coeff n =
        (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * ℓ) +
          (ℓ : ℂ) *
            (if ℓ ∣ n then
              (UpperHalfPlane.qExpansion 1
                (⇑(B.diamondOp (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) :
                  UpperHalfPlane → ℂ)).coeff (n / ℓ)
            else 0))
    (h₂ : ∀ (f : SH M H) (n : ℕ),
      (UpperHalfPlane.qExpansion 1 (⇑(T₂ f) : UpperHalfPlane → ℂ)).coeff n =
        (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * m) +
          (m : ℂ) *
            (if m ∣ n then
              (UpperHalfPlane.qExpansion 1
                (⇑(B.diamondOp (CohCarrier.unitOfPrimeNotDvd hm hmM) f) :
                  UpperHalfPlane → ℂ)).coeff (n / m)
            else 0)) :
    T₁.comp T₂ = T₂.comp T₁ := by
  rw [heckeTLinH_eq_of_qExpLaw B hℓ hℓM T₁ h₁,
    heckeTLinH_eq_of_qExpLaw B hm hmM T₂ h₂]
  apply LinearMap.ext
  intro f
  simpa [LinearMap.comp_apply] using
    ((CuspForm.heckeTLinH_heckeULinH_diamondLinH_comm M H 2).1
      ℓ m hℓ hℓM hm hmM f)

end ModularCurve

end

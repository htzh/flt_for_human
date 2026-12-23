/-
# Public cell Hermitian pairing on `X_H(M)`

The concrete cell-area Hermitian pairing `xhHermitianPair` on
`FirstKind (X_H(M))`, its Hermitian axioms, diamond unitarity, and the `T_ℓ`
adjoint law.  All are proved from `RiemannSurface.cellPair` and
`RiemannSurface/CellFunctoriality.lean`; there is no bundled bridge parameter.
-/
import FLTForHuman.Modular.Interface.CuspOrder
import FLTForHuman.Modular.Interface.PeriodDictionary
import FLTForHuman.Modular.Interface.DiamondDictionary
import FLTForHuman.Modular.Interface.HeckeWitness
import FLTForHuman.RiemannSurface.CellFunctoriality
import FLTForHuman.AlgebraicCurve.CellDissection.Assembly
import FLTForHuman.AlgebraicCurve.Differential.AutTrace
import FLTForHuman.Hecke.AlgHeckeCorrespondence
import FLTForHuman.ModularCurve.XH.Inputs
import FLTForHuman.ModularCurve.XH.QExpandNorm
import FLTForHuman.ModularCurve.XH.CuspExpansionSlash
import FLTForHuman.ModularCurve.HeckeDiamondCommute
import FLTForHuman.ModularForms.Defs.GammaHHecke
import FLTForHuman.Modular.Algebra.CuspFormHecke

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open AlgebraicCurve
open RiemannSurface
open scoped Manifold ContDiff Topology MatrixGroups ModularForm ComplexConjugate InnerProductSpace

namespace ModularCurve

/-- Canonical high-priority `Algebra K ↥A` instance (see
`Modular/Analysis/DiamondHelpers.lean`); needed for the moved `laurentBaseChange`
proofs. -/
private instance (priority := 10000) algebra_canon {K L : Type*} [Field K] [Field L]
    [Algebra K L] (A : IntermediateField K L) : Algebra K ↥A :=
  @SubalgebraClass.toAlgebra (IntermediateField K L) K L _ _ _ _ _ _ A

/-- The matching canonical `Semiring ↥A` instance for `algebra_canon`. -/
private instance (priority := 10000) semiring_canon {K L : Type*} [Field K] [Field L]
    [Algebra K L] (A : IntermediateField K L) : Semiring ↥A :=
  @CommSemiring.toSemiring ↥A
    (@SubsemiringClass.toCommSemiring (IntermediateField K L) A L _ _ _)

private theorem finrankAlong_algEquiv_one {F : Type} [Field F] [Algebra ℂ F]
    (σ : F ≃ₐ[ℂ] F) :
    AlgebraicCurve.finrankAlong ℂ (σ : F →ₐ[ℂ] F) = 1 := by
  have hcomp : ((σ.symm : F →ₐ[ℂ] F).comp (σ : F →ₐ[ℂ] F)) = AlgHom.id ℂ F := by
    ext x
    simp
  have h := AlgebraicCurve.finrankAlong_comp (K := ℂ)
    (φ := (σ : F →ₐ[ℂ] F)) (χ := (σ.symm : F →ₐ[ℂ] F))
  rw [hcomp, AlgebraicCurve.finrankAlong_id] at h
  have hdvd : AlgebraicCurve.finrankAlong ℂ (σ : F →ₐ[ℂ] F) ∣ 1 :=
    ⟨AlgebraicCurve.finrankAlong ℂ (σ.symm : F →ₐ[ℂ] F), h⟩
  exact Nat.dvd_one.mp hdvd

private theorem cellPair_pullbackAlong_algEquiv {F : Type} [Field F] [Algebra ℂ F]
    [IsFunctionField ℂ F] [CharZero F] (𝒟 : CellDissection F) (σ : F ≃ₐ[ℂ] F)
    (θ₁ θ₂ : FirstKind F) :
    RiemannSurface.cellPair 𝒟
      ⟨Differential.pullbackAlong (σ : F →ₐ[ℂ] F) (θ₁ : Ω[F⁄ℂ]),
        Differential.CorrespondenceRegular.pullbackAlong_mem (σ : F →ₐ[ℂ] F)
          (RingHom.isIntegral_of_surjective _ σ.surjective)
          (finiteAlong_of_surjective _ σ.surjective)
          (IsFunctionField.exists_transcendental (K := ℂ) (F := F)) θ₁.2⟩
      ⟨Differential.pullbackAlong (σ : F →ₐ[ℂ] F) (θ₂ : Ω[F⁄ℂ]),
        Differential.CorrespondenceRegular.pullbackAlong_mem (σ : F →ₐ[ℂ] F)
          (RingHom.isIntegral_of_surjective _ σ.surjective)
          (finiteAlong_of_surjective _ σ.surjective)
          (IsFunctionField.exists_transcendental (K := ℂ) (F := F)) θ₂.2⟩ =
      RiemannSurface.cellPair 𝒟 θ₁ θ₂ := by
  have hfg := IsFunctionField.exists_transcendental (K := ℂ) (F := F)
  have hF := AlgebraicCurve.chartsRead F
  have hint : (σ : F →ₐ[ℂ] F).toRingHom.IsIntegral :=
    RingHom.isIntegral_of_surjective _ σ.surjective
  have hfin : AlgebraicCurve.FiniteAlong ℂ (σ : F →ₐ[ℂ] F) :=
    finiteAlong_of_surjective _ σ.surjective
  have hsep : AlgebraicCurve.SeparableAlong ℂ (σ : F →ₐ[ℂ] F) :=
    AlgebraicCurve.separableAlong_of_charZero _ hint
  have hdeg : AlgebraicCurve.finrankAlong ℂ (σ : F →ₐ[ℂ] F) = 1 :=
    finrankAlong_algEquiv_one σ
  have h := RiemannSurface.cellPair_pullbackAlong (F := F) (F' := F)
    hfg hF hfg hF (σ : F →ₐ[ℂ] F) hint hfin hsep 𝒟 𝒟 θ₁ θ₂
  rw [hdeg] at h
  simpa using h

/-- A chosen base place on `X_H(M)`. -/
private noncomputable def xhBasePlace (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    Place ℂ (XH M H) :=
  Classical.choice (inferInstance : Nonempty (Place ℂ (XH M H)))

/-- A chosen cell dissection of `X_H(M)`. -/
private noncomputable def xhCellDissection (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    CellDissection (XH M H) :=
  Classical.choose
    (AlgebraicCurve.exists_cellDissection (XH M H)
      (IsFunctionField.exists_transcendental (K := ℂ) (F := XH M H))
      (AlgebraicCurve.chartsRead (XH M H)) (xhBasePlace M H) ∅)

/-- The degree of an automorphism of a function field is `1`. -/
theorem finrankAlong_algEquiv_eq_one {F : Type} [Field F] [Algebra ℂ F]
    (σ : F ≃ₐ[ℂ] F) :
    AlgebraicCurve.finrankAlong ℂ (σ : F →ₐ[ℂ] F) = 1 :=
  finrankAlong_algEquiv_one σ

/-- The degree of an isomorphism between two function fields is `1`. -/
theorem finrankAlong_algEquiv_eq_one_of_equiv {F F' : Type*} [Field F] [Field F']
    [Algebra ℂ F] [Algebra ℂ F'] (σ : F ≃ₐ[ℂ] F') :
    AlgebraicCurve.finrankAlong ℂ (σ : F →ₐ[ℂ] F') = 1 := by
  have hcomp : ((σ.symm : F' →ₐ[ℂ] F).comp (σ : F →ₐ[ℂ] F')) = AlgHom.id ℂ F := by
    ext x
    simp
  have h := AlgebraicCurve.finrankAlong_comp (K := ℂ)
    (φ := (σ : F →ₐ[ℂ] F')) (χ := (σ.symm : F' →ₐ[ℂ] F))
  rw [hcomp, AlgebraicCurve.finrankAlong_id] at h
  have hdvd : AlgebraicCurve.finrankAlong ℂ (σ : F →ₐ[ℂ] F') ∣ 1 :=
    ⟨AlgebraicCurve.finrankAlong ℂ (σ.symm : F' →ₐ[ℂ] F), h⟩
  exact Nat.dvd_one.mp hdvd

/-- The cell Hermitian pairing on first-kind differentials of `X_H(M)`. -/
noncomputable def xhHermitianPair (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    FirstKind (XH M H) → FirstKind (XH M H) → ℂ :=
  fun θ₁ θ₂ => RiemannSurface.cellPair (xhCellDissection M H) θ₁ θ₂


/-- Additivity of the cell Hermitian pairing in the first argument. -/
theorem xhHermitianPair_add_left (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (θ₁ θ₁' θ₂ : FirstKind (XH M H)) :
    xhHermitianPair M H (θ₁ + θ₁') θ₂ =
      xhHermitianPair M H θ₁ θ₂ + xhHermitianPair M H θ₁' θ₂ :=
  RiemannSurface.cellPair_add_left
    (IsFunctionField.exists_transcendental (K := ℂ) (F := XH M H))
    (AlgebraicCurve.chartsRead (XH M H)) (xhCellDissection M H) θ₁ θ₁' θ₂

/-- `ℂ`-linearity of the cell Hermitian pairing in the first argument. -/
theorem xhHermitianPair_smul_left (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (c : ℂ) (θ₁ θ₂ : FirstKind (XH M H)) :
    xhHermitianPair M H (c • θ₁) θ₂ = c * xhHermitianPair M H θ₁ θ₂ :=
  RiemannSurface.cellPair_smul_left
    (IsFunctionField.exists_transcendental (K := ℂ) (F := XH M H))
    (AlgebraicCurve.chartsRead (XH M H)) (xhCellDissection M H) c θ₁ θ₂

/-- Conjugate symmetry of the cell Hermitian pairing. -/
theorem xhHermitianPair_conj_symm (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (θ₁ θ₂ : FirstKind (XH M H)) :
    xhHermitianPair M H θ₂ θ₁ = conj (xhHermitianPair M H θ₁ θ₂) :=
  RiemannSurface.cellPair_conj_symm (xhCellDissection M H) θ₁ θ₂

/-- Nonnegativity of the self-pairing. -/
theorem xhHermitianPair_self_nonneg (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (θ : FirstKind (XH M H)) :
    0 ≤ (xhHermitianPair M H θ θ).re ∧ (xhHermitianPair M H θ θ).im = 0 :=
  RiemannSurface.cellPair_self_nonneg (xhCellDissection M H) θ

/-- Strict positivity (definiteness) of the self-pairing. -/
theorem xhHermitianPair_eq_zero_of_self_eq_zero (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (θ : FirstKind (XH M H))
    (hzero : xhHermitianPair M H θ θ = 0) : θ = 0 :=
  RiemannSurface.eq_zero_of_cellPair_self_eq_zero
    (IsFunctionField.exists_transcendental (K := ℂ) (F := XH M H))
    (AlgebraicCurve.chartsRead (XH M H)) (xhCellDissection M H) θ hzero


/-- Unitarity of the diamond operators for the cell pairing. -/
theorem xhHermitianPair_diamond_unitary (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (d : (ZMod M)ˣ) (f₁ f₂ : SH M H) :
    xhHermitianPair M H (periodNormalizedEquiv M H (CuspForm.diamondLinH 2 d f₁))
        (periodNormalizedEquiv M H (CuspForm.diamondLinH 2 d f₂)) =
      xhHermitianPair M H (periodNormalizedEquiv M H f₁)
        (periodNormalizedEquiv M H f₂) := by
  classical
  let E : SH M H ≃ₗ[ℂ] FirstKind (XH M H) := periodNormalizedEquiv M H
  let hfgXH := IsFunctionField.exists_transcendental (K := ℂ) (F := XH M H)
  let 𝒟 : CellDissection (XH M H) := xhCellDissection M H
  haveI hchar : CharZero (XH M H) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (XH M H)).injective
  let σ : XH M H ≃ₐ[ℂ] XH M H := diamondAutXH M H d
  let pb : FirstKind (XH M H) → FirstKind (XH M H) := fun θ =>
    ⟨Differential.pullbackAlong σ.toAlgHom (θ : Ω[XH M H⁄ℂ]),
      Differential.CorrespondenceRegular.pullbackAlong_mem σ.toAlgHom
        (RingHom.isIntegral_of_surjective _ σ.surjective)
        (finiteAlong_of_surjective _ σ.surjective)
        hfgXH θ.2⟩
  have h1 : E (CuspForm.diamondLinH 2 d f₁) = pb (E f₁) := by
    apply Subtype.ext
    exact diffEquiv_diamond M H d f₁
  have h2 : E (CuspForm.diamondLinH 2 d f₂) = pb (E f₂) := by
    apply Subtype.ext
    exact diffEquiv_diamond M H d f₂
  change RiemannSurface.cellPair 𝒟 (E (CuspForm.diamondLinH 2 d f₁))
      (E (CuspForm.diamondLinH 2 d f₂)) =
    RiemannSurface.cellPair 𝒟 (E f₁) (E f₂)
  rw [h1, h2]
  have hscale := cellPair_pullbackAlong_algEquiv (F := XH M H) 𝒟 σ (E f₁) (E f₂)
  convert hscale using 2

/-- Pull-back scaling for a finite separable morphism between two `X_H` curves. -/
theorem xhHermitianPair_pullbackAlong_eq_finrankAlong
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (M' : ℕ) [NeZero M'] (H' : Subgroup (ZMod M')ˣ)
    (φ : XH M H →ₐ[ℂ] XH M' H')
    (hint : φ.toRingHom.IsIntegral)
    (hfin : AlgebraicCurve.FiniteAlong ℂ φ)
    (hsep : AlgebraicCurve.SeparableAlong ℂ φ)
    (θ₁ θ₂ : FirstKind (XH M H)) :
    xhHermitianPair M' H'
      ⟨Differential.pullbackAlong φ (θ₁ : Ω[XH M H⁄ℂ]),
        Differential.CorrespondenceRegular.pullbackAlong_mem φ hint hfin
          (IsFunctionField.exists_transcendental (K := ℂ) (F := XH M H)) θ₁.2⟩
      ⟨Differential.pullbackAlong φ (θ₂ : Ω[XH M H⁄ℂ]),
        Differential.CorrespondenceRegular.pullbackAlong_mem φ hint hfin
          (IsFunctionField.exists_transcendental (K := ℂ) (F := XH M H)) θ₂.2⟩ =
    (AlgebraicCurve.finrankAlong ℂ φ : ℂ) * xhHermitianPair M H θ₁ θ₂ := by
  classical
  have hfg := IsFunctionField.exists_transcendental (K := ℂ) (F := XH M H)
  have hfg' := IsFunctionField.exists_transcendental (K := ℂ) (F := XH M' H')
  have hF := AlgebraicCurve.chartsRead (XH M H)
  have hF' := AlgebraicCurve.chartsRead (XH M' H')
  exact RiemannSurface.cellPair_pullbackAlong (F := XH M H) (F' := XH M' H')
    hfg hF hfg' hF' φ hint hfin hsep
    (xhCellDissection M H) (xhCellDissection M' H') θ₁ θ₂

/-- Unitarity of the cell pairing under pull-back along any `ℂ`-automorphism of `X_H(M)`. -/
theorem xhHermitianPair_pullbackAlongFirstKind_algEquiv (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (σ : XH M H ≃ₐ[ℂ] XH M H)
    (θ₁ θ₂ : FirstKind (XH M H)) :
    xhHermitianPair M H (Hecke.pullbackAlongFirstKind M H σ θ₁)
        (Hecke.pullbackAlongFirstKind M H σ θ₂) =
      xhHermitianPair M H θ₁ θ₂ := by
  classical
  haveI : CharZero (XH M H) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (XH M H)).injective
  let pb : FirstKind (XH M H) → FirstKind (XH M H) := fun θ =>
    ⟨Differential.pullbackAlong σ.toAlgHom (θ : Ω[XH M H⁄ℂ]),
      Differential.CorrespondenceRegular.pullbackAlong_mem σ.toAlgHom
        (RingHom.isIntegral_of_surjective _ σ.surjective)
        (finiteAlong_of_surjective _ σ.surjective)
        (IsFunctionField.exists_transcendental (K := ℂ) (F := XH M H)) θ.2⟩
  have hp : ∀ θ : FirstKind (XH M H),
      Hecke.pullbackAlongFirstKind M H σ θ = pb θ := fun _ => Subtype.ext rfl
  rw [hp θ₁, hp θ₂]
  change RiemannSurface.cellPair (xhCellDissection M H) (pb θ₁) (pb θ₂) =
    RiemannSurface.cellPair (xhCellDissection M H) θ₁ θ₂
  have hscale := cellPair_pullbackAlong_algEquiv (F := XH M H)
    (xhCellDissection M H) σ θ₁ θ₂
  convert hscale using 2


private abbrev GammaHGL (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    Subgroup (GL (Fin 2) ℝ) :=
  (CohCarrier.GammaH M H : Subgroup (GL (Fin 2) ℝ))

private theorem one_mem_strictPeriods_GammaH (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) :
    (1 : ℝ) ∈ (GammaHGL M H).strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem
    (CohCarrier.translation_mem_GammaH M H)]
  exact AddSubgroup.mem_zmultiples _

private theorem heckeTLinH_eq_of_qExpLaw_local
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (T : SH M H →ₗ[ℂ] SH M H)
    (hTlaw : ∀ (f : SH M H) (n : ℕ),
      (UpperHalfPlane.qExpansion 1 (⇑(T f) : UpperHalfPlane → ℂ)).coeff n =
        (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * ℓ) +
          (ℓ : ℂ) *
            (if ℓ ∣ n then
              (UpperHalfPlane.qExpansion 1
                (⇑(CuspForm.diamondLinH (H := H) 2
                  (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) :
                  UpperHalfPlane → ℂ)).coeff (n / ℓ)
            else 0)) :
    T = CuspForm.heckeTLinH (H := H) 2 hℓ hℓM := by
  apply LinearMap.ext
  intro f
  apply ModularFormClass.eq_of_forall_qCoeff_eq (one_mem_strictPeriods_GammaH M H)
  intro n
  change (UpperHalfPlane.qExpansion 1 (⇑(T f) : UpperHalfPlane → ℂ)).coeff n =
    (UpperHalfPlane.qExpansion 1
      (⇑(CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f) : UpperHalfPlane → ℂ)).coeff n
  rw [hTlaw f n]
  have hlaw := ModularCurve.Hecke.qCoeff_heckeTLinH M H hℓ hℓM f n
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
  rw [hlaw]

private theorem diffEquiv_heckeT_comm_standard (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) (f : SH M H) :
    (periodNormalizedEquiv M H (CuspForm.heckeTLinH 2 hℓ hℓM f) : Ω[XH M H⁄ℂ]) =
      Differential.traceAlong (ModularCurve.heckeBetaHBar ℂ M H ℓ)
        (Differential.pullbackAlong (ModularCurve.heckeAlphaHBar ℂ M H ℓ)
          (periodNormalizedEquiv M H f : Ω[XH M H⁄ℂ])) := by
  let E : SH M H ≃ₗ[ℂ] FirstKind (XH M H) := periodNormalizedEquiv M H
  change (E (CuspForm.heckeTLinH 2 hℓ hℓM f) : Ω[XH M H⁄ℂ]) =
    Differential.traceAlong (ModularCurve.heckeBetaHBar ℂ M H ℓ)
      (Differential.pullbackAlong (ModularCurve.heckeAlphaHBar ℂ M H ℓ)
        (E f : Ω[XH M H⁄ℂ]))
  apply diffQExp_injective_all M H
  ext n
  let d : (ZMod M)ˣ := CohCarrier.unitOfPrimeNotDvd hℓ hℓM
  let w := heckeLevelWitness_standard M H ℓ hℓ hℓM
  have hd : w.diamond = diamondAutXH M H d := rfl
  have hleft := coeff_diffQExp_periodNormalizedEquiv M H
    (CuspForm.heckeTLinH 2 hℓ hℓM f) n
  have hterm1 := coeff_diffQExp_periodNormalizedEquiv M H f (n * ℓ)
  have hterm2 : (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
      (Differential.pullbackAlong (diamondAutXH M H d).toAlgHom
        (E f : Ω[XH M H⁄ℂ]))).coeff (n / ℓ) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (if 0 ≤ n / ℓ then
          ModularFormClass.qCoeff
            (⇑(CuspForm.diamondLinH 2 d f) : UpperHalfPlane → ℂ)
            (n / ℓ).toNat else 0) := by
    rw [← diffEquiv_diamond M H d f]
    exact coeff_diffQExp_periodNormalizedEquiv M H
      (CuspForm.diamondLinH 2 d f) (n / ℓ)
  have hc := w.coeff_identity (E f : Ω[XH M H⁄ℂ]) n
  rw [hd] at hc
  rw [hleft]
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (if 0 ≤ n then
        ModularFormClass.qCoeff
          (⇑(CuspForm.heckeTLinH 2 hℓ hℓM f) : UpperHalfPlane → ℂ)
          n.toNat else 0) =
    (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
      (Differential.correspondence (ModularCurve.heckeBetaHBar ℂ M H ℓ)
        (ModularCurve.heckeAlphaHBar ℂ M H ℓ)
        (E f : Ω[XH M H⁄ℂ]))).coeff n
  rw [hc, hterm1, hterm2]
  by_cases hn : 0 ≤ n
  · have hℓposZ : (0 : ℤ) < (ℓ : ℤ) := by exact_mod_cast hℓ.pos
    have hprod_nonneg : 0 ≤ n * (ℓ : ℤ) := mul_nonneg hn hℓposZ.le
    have hnat : n = ((n.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hn).symm
    have htoNat_mul : (n * (ℓ : ℤ)).toNat = n.toNat * ℓ := by
      conv_lhs => rw [hnat]
      rfl
    rw [ite_eq_left hn, ite_eq_left hprod_nonneg]
    by_cases hdiv : (ℓ : ℤ) ∣ n
    · have hdiv_nat : ℓ ∣ n.toNat := by
        have hdiv' : (ℓ : ℤ) ∣ ((n.toNat : ℕ) : ℤ) := by
          rw [← hnat]
          exact hdiv
        exact Int.natCast_dvd_natCast.mp hdiv'
      have hquot_nonneg : 0 ≤ n / (ℓ : ℤ) := by
        obtain ⟨k, hk⟩ := hdiv
        rw [Int.ediv_eq_of_eq_mul_right (by exact_mod_cast (NeZero.ne ℓ)) hk]
        have hk_nonneg : 0 ≤ k := by
          have hprod_nonneg : 0 ≤ (ℓ : ℤ) * k := by rw [← hk]; exact hn
          exact nonneg_of_mul_nonneg_right hprod_nonneg hℓposZ
        exact hk_nonneg
      have hquot_cast : n / (ℓ : ℤ) = ((n.toNat / ℓ : ℕ) : ℤ) := by
        conv_lhs => rw [hnat]
        exact (Int.natCast_div n.toNat ℓ).symm
      rw [ite_eq_left hdiv, ite_eq_left hquot_nonneg, htoNat_mul, hquot_cast,
        Int.toNat_natCast]
      have hq := ModularCurve.Hecke.qCoeff_heckeTLinH M H hℓ hℓM f n.toNat
      rw [ite_eq_left hdiv_nat] at hq
      rw [hq]
      ring
    · have hdiv_nat : ¬ ℓ ∣ n.toNat := by
        intro h
        apply hdiv
        rw [hnat]
        exact Int.natCast_dvd_natCast.mpr h
      rw [ite_eq_right hdiv]
      have hq := ModularCurve.Hecke.qCoeff_heckeTLinH M H hℓ hℓM f n.toNat
      rw [ite_eq_right hdiv_nat] at hq
      rw [htoNat_mul]
      rw [hq]
      ring
  · have hneg : n < 0 := lt_of_not_ge hn
    have hℓposZ : (0 : ℤ) < (ℓ : ℤ) := by exact_mod_cast hℓ.pos
    have hprod_neg : n * (ℓ : ℤ) < 0 := by nlinarith
    have hquot_neg : n / (ℓ : ℤ) < 0 := by
      change n.ediv (ℓ : ℤ) < 0
      rw [Int.ediv_of_neg_of_pos hneg hℓposZ]
      have hnonneg : 0 ≤ (-n - 1) / (ℓ : ℤ) :=
        Int.ediv_nonneg (by omega) hℓposZ.le
      omega
    have hnot : ¬ 0 ≤ n / (ℓ : ℤ) := not_le.mpr hquot_neg
    rw [ite_eq_right hn, ite_eq_right (not_le.mpr hprod_neg)]
    by_cases hdiv : (ℓ : ℤ) ∣ n
    · rw [ite_eq_left hdiv, ite_eq_right hnot]
      simp
    · rw [ite_eq_right hdiv]
      simp

/-- **Adjoint compatibility of the `T_ℓ` correspondence** (`ℓ ∤ M`) against the
cell Hermitian pairing.  Any linear operator satisfying the diamond-twisted
`q`-expansion law of `T_ℓ` obeys the Hecke adjoint law. -/
theorem xhHermitianPair_heckeT_adjoint (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    ∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
      (T : SH M H →ₗ[ℂ] SH M H),
      (∀ (f : SH M H) (n : ℕ),
        (UpperHalfPlane.qExpansion 1 (⇑(T f) : UpperHalfPlane → ℂ)).coeff n =
          (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * ℓ) +
            (ℓ : ℂ) *
              (if ℓ ∣ n then
                (UpperHalfPlane.qExpansion 1
                  (⇑(CuspForm.diamondLinH (H := H) 2
                    (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) :
                    UpperHalfPlane → ℂ)).coeff (n / ℓ)
              else 0)) →
      ∀ (f₁ f₂ : SH M H),
        xhHermitianPair M H (periodNormalizedEquiv M H (T f₁))
            (periodNormalizedEquiv M H f₂) =
          xhHermitianPair M H (periodNormalizedEquiv M H f₁)
            (periodNormalizedEquiv M H
              (T (CuspForm.diamondLinH (H := H) 2
                (CohCarrier.unitOfPrimeNotDvd hℓ hℓM)⁻¹ f₂))) := by
  intro ℓ _ hℓ hℓM T hTlaw f₁ f₂
  classical
  let hfgXH := IsFunctionField.exists_transcendental (K := ℂ) (F := XH M H)
  let hFXH := AlgebraicCurve.chartsRead (XH M H)
  let 𝒟 : CellDissection (XH M H) := xhCellDissection M H
  have hTeq : T = CuspForm.heckeTLinH (H := H) 2 hℓ hℓM :=
    heckeTLinH_eq_of_qExpLaw_local M H hℓ hℓM T hTlaw
  rw [hTeq]
  let d : (ZMod M)ˣ := CohCarrier.unitOfPrimeNotDvd hℓ hℓM
  let α : XH M H →ₐ[ℂ] XHTop M H (M * ℓ) := ModularCurve.heckeAlphaHBar ℂ M H ℓ
  let β : XH M H →ₐ[ℂ] XHTop M H (M * ℓ) := ModularCurve.heckeBetaHBar ℂ M H ℓ
  let w := heckeLevelWitness_standard M H ℓ hℓ hℓM
  have hd : w.diamond = diamondAutXH M H d := rfl
  obtain ⟨h0, hαint, hβint, hP, hfinα, hFI, hN⟩ :=
    ModularCurve.heckeInputsHAlong ℂ M H ℓ
  have hαint' : α.toRingHom.IsIntegral := hαint
  have hfinα' : AlgebraicCurve.FiniteAlong ℂ α := hfinα
  haveI htopFF : IsFunctionField ℂ (XHTop M H (M * ℓ)) :=
    ⟨ModularCurve.exists_transcendental_XHTop M H ℓ⟩
  haveI htopChar : CharZero (XHTop M H (M * ℓ)) :=
    charZero_of_injective_algebraMap
      (algebraMap ℂ (XHTop M H (M * ℓ))).injective
  have hfgTop := IsFunctionField.exists_transcendental (K := ℂ)
    (F := XHTop M H (M * ℓ))
  have hFTop := AlgebraicCurve.chartsRead (XHTop M H (M * ℓ))
  let P₁ : Place ℂ (XHTop M H (M * ℓ)) :=
    Classical.choice (inferInstance : Nonempty (Place ℂ (XHTop M H (M * ℓ))))
  let 𝒟' : CellDissection (XHTop M H (M * ℓ)) :=
    Classical.choose
      (AlgebraicCurve.exists_cellDissection (XHTop M H (M * ℓ)) hfgTop hFTop P₁ ∅)
  let pbα : FirstKind (XH M H) → FirstKind (XHTop M H (M * ℓ)) := fun θ =>
    ⟨Differential.pullbackAlong α (θ : Ω[XH M H⁄ℂ]),
      Differential.CorrespondenceRegular.pullbackAlong_mem α hαint' hfinα' hfgXH θ.2⟩
  let pbβ : FirstKind (XH M H) → FirstKind (XHTop M H (M * ℓ)) := fun θ =>
    ⟨Differential.pullbackAlong β (θ : Ω[XH M H⁄ℂ]),
      Differential.CorrespondenceRegular.pullbackAlong_mem β
        w.beta_integral w.beta_finite hfgXH θ.2⟩
  let trβ : FirstKind (XHTop M H (M * ℓ)) → FirstKind (XH M H) := fun v =>
    ⟨Differential.traceAlong β (v : Ω[XHTop M H (M * ℓ)⁄ℂ]),
      Differential.CorrespondenceRegular.traceAlong_mem β
        w.beta_integral hfgTop v.2⟩
  let Dinv : XH M H ≃ₐ[ℂ] XH M H := (diamondAutXH M H d).symm
  let pbDinv : FirstKind (XH M H) → FirstKind (XH M H) := fun θ =>
    ⟨Differential.pullbackAlong (Dinv : XH M H →ₐ[ℂ] XH M H) (θ : Ω[XH M H⁄ℂ]),
      Differential.CorrespondenceRegular.pullbackAlong_mem (Dinv : XH M H →ₐ[ℂ] XH M H)
        (RingHom.isIntegral_of_surjective _ Dinv.surjective)
        (finiteAlong_of_surjective _ Dinv.surjective)
        hfgXH θ.2⟩
  let W : XHTop M H (M * ℓ) ≃ₐ[ℂ] XHTop M H (M * ℓ) := w.W
  let pbW : FirstKind (XHTop M H (M * ℓ)) → FirstKind (XHTop M H (M * ℓ)) := fun v =>
    ⟨Differential.pullbackAlong (W.symm : XHTop M H (M * ℓ) →ₐ[ℂ] XHTop M H (M * ℓ))
        (v : Ω[XHTop M H (M * ℓ)⁄ℂ]),
      Differential.CorrespondenceRegular.pullbackAlong_mem
        (W.symm : XHTop M H (M * ℓ) →ₐ[ℂ] XHTop M H (M * ℓ))
        (RingHom.isIntegral_of_surjective _ W.symm.surjective)
        (finiteAlong_of_surjective _ W.symm.surjective)
        hfgTop v.2⟩
  have htr_adj : ∀ (v : FirstKind (XHTop M H (M * ℓ))) (θ : FirstKind (XH M H)),
      RiemannSurface.cellPair 𝒟 (trβ v) θ =
        RiemannSurface.cellPair 𝒟' v (pbβ θ) := by
    intro v θ
    convert RiemannSurface.cellPair_traceAlong_left hfgXH hFXH hfgTop hFTop
      β w.beta_integral w.beta_finite w.beta_separable 𝒟 𝒟' v θ using 2
  have hW_unit : ∀ v₁ v₂ : FirstKind (XHTop M H (M * ℓ)),
      RiemannSurface.cellPair 𝒟' (pbW v₁) (pbW v₂) =
        RiemannSurface.cellPair 𝒟' v₁ v₂ := by
    intro v₁ v₂
    convert cellPair_pullbackAlong_algEquiv (F := XHTop M H (M * ℓ))
      𝒟' W.symm v₁ v₂ using 2
  have hWα : (W.symm : XHTop M H (M * ℓ) →ₐ[ℂ] XHTop M H (M * ℓ)).comp α = β := by
    apply AlgHom.ext
    intro x
    change W.symm (α x) = β x
    rw [← w.W_beta x, AlgEquiv.symm_apply_apply]
  have hWβ : (W.symm : XHTop M H (M * ℓ) →ₐ[ℂ] XHTop M H (M * ℓ)).comp β =
      α.comp Dinv.toAlgHom := by
    apply AlgHom.ext
    intro x
    change W.symm (β x) = α (Dinv x)
    have h := w.W_alpha (Dinv x)
    rw [hd] at h
    have hD : diamondAutXH M H d (Dinv x) = x :=
      (diamondAutXH M H d).apply_symm_apply x
    rw [hD] at h
    rw [← h, AlgEquiv.symm_apply_apply]
  have hpbWα : ∀ θ : FirstKind (XH M H), pbW (pbα θ) = pbβ θ := by
    intro θ
    apply Subtype.ext
    change Differential.pullbackAlong
        (W.symm : XHTop M H (M * ℓ) →ₐ[ℂ] XHTop M H (M * ℓ))
        (Differential.pullbackAlong α (θ : Ω[XH M H⁄ℂ])) =
      Differential.pullbackAlong β (θ : Ω[XH M H⁄ℂ])
    rw [AlgebraicCurve.TraceAtPoints.pullbackAlong_pullbackAlong
      α (W.symm : XHTop M H (M * ℓ) →ₐ[ℂ] XHTop M H (M * ℓ)), hWα]
  have hpbWβ : ∀ θ : FirstKind (XH M H),
      pbW (pbβ θ) = pbα (pbDinv θ) := by
    intro θ
    apply Subtype.ext
    change Differential.pullbackAlong
        (W.symm : XHTop M H (M * ℓ) →ₐ[ℂ] XHTop M H (M * ℓ))
        (Differential.pullbackAlong β (θ : Ω[XH M H⁄ℂ])) =
      Differential.pullbackAlong α
        (Differential.pullbackAlong (Dinv : XH M H →ₐ[ℂ] XH M H)
          (θ : Ω[XH M H⁄ℂ]))
    rw [AlgebraicCurve.TraceAtPoints.pullbackAlong_pullbackAlong
        β (W.symm : XHTop M H (M * ℓ) →ₐ[ℂ] XHTop M H (M * ℓ)),
      AlgebraicCurve.TraceAtPoints.pullbackAlong_pullbackAlong
        (Dinv : XH M H →ₐ[ℂ] XH M H) α]
    rw [hWβ]
  have hEdinv : (periodNormalizedEquiv M H) (CuspForm.diamondLinH 2 d⁻¹ f₂) =
      pbDinv ((periodNormalizedEquiv M H) f₂) := by
    apply Subtype.ext
    have h := diffEquiv_diamond M H d⁻¹ f₂
    rw [diamondAutXH_inv M H d] at h
    exact h
  let θ₁ : FirstKind (XH M H) := (periodNormalizedEquiv M H) f₁
  let θ₂ : FirstKind (XH M H) := (periodNormalizedEquiv M H) f₂
  have hE1 : (periodNormalizedEquiv M H) (CuspForm.heckeTLinH 2 hℓ hℓM f₁) = trβ (pbα θ₁) := by
    apply Subtype.ext
    change ((periodNormalizedEquiv M H) (CuspForm.heckeTLinH 2 hℓ hℓM f₁) : Ω[XH M H⁄ℂ]) =
      Differential.traceAlong β
        (Differential.pullbackAlong α ((periodNormalizedEquiv M H) f₁ : Ω[XH M H⁄ℂ]))
    exact diffEquiv_heckeT_comm_standard M H hℓ hℓM f₁
  have hE2 : (periodNormalizedEquiv M H) (CuspForm.heckeTLinH 2 hℓ hℓM
        (CuspForm.diamondLinH 2 d⁻¹ f₂)) =
      trβ (pbα (pbDinv θ₂)) := by
    apply Subtype.ext
    change ((periodNormalizedEquiv M H) (CuspForm.heckeTLinH 2 hℓ hℓM
        (CuspForm.diamondLinH 2 d⁻¹ f₂)) : Ω[XH M H⁄ℂ]) =
      Differential.traceAlong β
        (Differential.pullbackAlong α
          (Differential.pullbackAlong (Dinv : XH M H →ₐ[ℂ] XH M H)
            ((periodNormalizedEquiv M H) f₂ : Ω[XH M H⁄ℂ])))
    rw [diffEquiv_heckeT_comm_standard M H hℓ hℓM (CuspForm.diamondLinH 2 d⁻¹ f₂)]
    have h2 := congrArg
      (fun x : FirstKind (XH M H) => (x : Ω[XH M H⁄ℂ])) hEdinv
    rw [h2]
  change (xhHermitianPair M H) ((periodNormalizedEquiv M H) (CuspForm.heckeTLinH 2 hℓ hℓM f₁)) ((periodNormalizedEquiv M H) f₂) =
    (xhHermitianPair M H) ((periodNormalizedEquiv M H) f₁) ((periodNormalizedEquiv M H) (CuspForm.heckeTLinH 2 hℓ hℓM
      (CuspForm.diamondLinH 2 d⁻¹ f₂)))
  rw [hE1, hE2]
  change RiemannSurface.cellPair 𝒟 (trβ (pbα θ₁)) θ₂ =
    RiemannSurface.cellPair 𝒟 θ₁ (trβ (pbα (pbDinv θ₂)))
  have hB :
      RiemannSurface.cellPair 𝒟' (pbα θ₁) (pbβ θ₂) =
        RiemannSurface.cellPair 𝒟' (pbβ θ₁) (pbα (pbDinv θ₂)) := by
    have h := hW_unit (pbα θ₁) (pbβ θ₂)
    rw [hpbWα θ₁, hpbWβ θ₂] at h
    exact h.symm
  have hC :
      RiemannSurface.cellPair 𝒟' (pbβ θ₁) (pbα (pbDinv θ₂)) =
        RiemannSurface.cellPair 𝒟 θ₁ (trβ (pbα (pbDinv θ₂))) := by
    let v : FirstKind (XHTop M H (M * ℓ)) := pbα (pbDinv θ₂)
    calc
      RiemannSurface.cellPair 𝒟' (pbβ θ₁) v =
          starRingEnd ℂ (RiemannSurface.cellPair 𝒟' v (pbβ θ₁)) :=
        RiemannSurface.cellPair_conj_symm 𝒟' v (pbβ θ₁)
      _ = starRingEnd ℂ (RiemannSurface.cellPair 𝒟 (trβ v) θ₁) := by
        rw [htr_adj v θ₁]
      _ = RiemannSurface.cellPair 𝒟 θ₁ (trβ v) :=
        (RiemannSurface.cellPair_conj_symm 𝒟 (trβ v) θ₁).symm
  have hstep1 := htr_adj (pbα θ₁) θ₂
  exact hstep1.trans (hB.trans hC)

/-- The transpose correspondence `tr_α ∘ β^*` of the bad-prime Hecke
correspondence `U_q` (`q ∣ M`) on first-kind differentials. -/
noncomputable def heckeUTransposeFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (q : ℕ) [NeZero q]
    (hq : q.Prime) (hqM : q ∣ M) :
    FirstKind (XH M H) →ₗ[ℂ] FirstKind (XH M H) := by
  let h := ModularCurve.heckeInputsHAlong ℂ M H q
  let w := ModularCurve.heckeLevelWitnessDvd_standard M H q hq hqM
  exact Differential.correspondenceFirstKind
    (ModularCurve.heckeAlphaHBar ℂ M H q)
    (ModularCurve.heckeBetaHBar ℂ M H q)
    h.snd.fst w.beta_integral w.beta_finite
    (IsFunctionField.exists_transcendental (K := ℂ) (F := XH M H))

/-- **Adjointness of `U_q` (`q ∣ M`) for the cell Hermitian pairing**: the
cell-pair adjoint of `ModularCurve.Hecke.heckeCorrespondenceFirstKind M H q` is the transpose
correspondence `tr_α ∘ β^*`. -/
theorem xhHermitianPair_heckeU_adjoint (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) :
    ∀ (q : ℕ) [NeZero q] (hq : q.Prime) (hqM : q ∣ M)
      (x y : FirstKind (XH M H)),
      xhHermitianPair M H (ModularCurve.Hecke.heckeCorrespondenceFirstKind M H q x) y =
        xhHermitianPair M H x
          (heckeUTransposeFirstKind M H q hq hqM y) := by
  classical
  intro q _ hq hqM x y
  let hfgXH := IsFunctionField.exists_transcendental (K := ℂ) (F := XH M H)
  let hFXH := AlgebraicCurve.chartsRead (XH M H)
  let 𝒟 : CellDissection (XH M H) := xhCellDissection M H
  obtain ⟨h0, hαint, hβintHecke, hP, hfinα, hFI, hN⟩ :=
    ModularCurve.heckeInputsHAlong ℂ M H q
  let w := ModularCurve.heckeLevelWitnessDvd_standard M H q hq hqM
  have hβint : (ModularCurve.heckeBetaHBar ℂ M H q).toRingHom.IsIntegral :=
    w.beta_integral
  have hfinβ : AlgebraicCurve.FiniteAlong ℂ
      (ModularCurve.heckeBetaHBar ℂ M H q) := w.beta_finite
  have hsepβ : AlgebraicCurve.SeparableAlong ℂ
      (ModularCurve.heckeBetaHBar ℂ M H q) := w.beta_separable
  have hsepα : AlgebraicCurve.SeparableAlong ℂ
      (ModularCurve.heckeAlphaHBar ℂ M H q) :=
    AlgebraicCurve.separableAlong_of_charZero _ hαint
  haveI htopFF : IsFunctionField ℂ (XHTop M H (M * q)) :=
    ⟨ModularCurve.exists_transcendental_XHTop M H q⟩
  haveI htopChar : CharZero (XHTop M H (M * q)) :=
    charZero_of_injective_algebraMap
      (algebraMap ℂ (XHTop M H (M * q))).injective
  have hfgTop := IsFunctionField.exists_transcendental (K := ℂ)
    (F := XHTop M H (M * q))
  have hFTop := AlgebraicCurve.chartsRead (XHTop M H (M * q))
  let P₁ : Place ℂ (XHTop M H (M * q)) :=
    Classical.choice (inferInstance : Nonempty (Place ℂ (XHTop M H (M * q))))
  let 𝒟' : CellDissection (XHTop M H (M * q)) :=
    Classical.choose
      (AlgebraicCurve.exists_cellDissection (XHTop M H (M * q)) hfgTop hFTop P₁ ∅)
  let α : XH M H →ₐ[ℂ] XHTop M H (M * q) :=
    ModularCurve.heckeAlphaHBar ℂ M H q
  let β : XH M H →ₐ[ℂ] XHTop M H (M * q) :=
    ModularCurve.heckeBetaHBar ℂ M H q
  let pbα : FirstKind (XH M H) → FirstKind (XHTop M H (M * q)) := fun θ =>
    ⟨Differential.pullbackAlong α (θ : Ω[XH M H⁄ℂ]),
      Differential.CorrespondenceRegular.pullbackAlong_mem α hαint hfinα hfgXH θ.2⟩
  let pbβ : FirstKind (XH M H) → FirstKind (XHTop M H (M * q)) := fun θ =>
    ⟨Differential.pullbackAlong β (θ : Ω[XH M H⁄ℂ]),
      Differential.CorrespondenceRegular.pullbackAlong_mem β hβint hfinβ hfgXH θ.2⟩
  let trα : FirstKind (XHTop M H (M * q)) → FirstKind (XH M H) := fun v =>
    ⟨Differential.traceAlong α (v : Ω[XHTop M H (M * q)⁄ℂ]),
      Differential.CorrespondenceRegular.traceAlong_mem α hαint hfgTop v.2⟩
  let trβ : FirstKind (XHTop M H (M * q)) → FirstKind (XH M H) := fun v =>
    ⟨Differential.traceAlong β (v : Ω[XHTop M H (M * q)⁄ℂ]),
      Differential.CorrespondenceRegular.traceAlong_mem β hβint hfgTop v.2⟩
  have htrα : ∀ (v : FirstKind (XHTop M H (M * q)))
      (θ : FirstKind (XH M H)),
      RiemannSurface.cellPair 𝒟 (trα v) θ =
        RiemannSurface.cellPair 𝒟' v (pbα θ) := by
    intro v θ
    convert RiemannSurface.cellPair_traceAlong_left hfgXH hFXH hfgTop hFTop
      α hαint hfinα hsepα 𝒟 𝒟' v θ using 2
  have htrβ : ∀ (v : FirstKind (XHTop M H (M * q)))
      (θ : FirstKind (XH M H)),
      RiemannSurface.cellPair 𝒟 (trβ v) θ =
        RiemannSurface.cellPair 𝒟' v (pbβ θ) := by
    intro v θ
    convert RiemannSurface.cellPair_traceAlong_left hfgXH hFXH hfgTop hFTop
      β hβint hfinβ hsepβ 𝒟 𝒟' v θ using 2
  have hU : ModularCurve.Hecke.heckeCorrespondenceFirstKind M H q x = trβ (pbα x) := by
    apply Subtype.ext
    change Differential.correspondence β α (x : Ω[XH M H⁄ℂ]) =
      Differential.traceAlong β
        (Differential.pullbackAlong α (x : Ω[XH M H⁄ℂ]))
    rfl
  have hT : heckeUTransposeFirstKind M H q hq hqM y = trα (pbβ y) := by
    apply Subtype.ext
    change Differential.correspondence α β (y : Ω[XH M H⁄ℂ]) =
      Differential.traceAlong α
        (Differential.pullbackAlong β (y : Ω[XH M H⁄ℂ]))
    rfl
  change xhHermitianPair M H (ModularCurve.Hecke.heckeCorrespondenceFirstKind M H q x) y =
    xhHermitianPair M H x (heckeUTransposeFirstKind M H q hq hqM y)
  rw [hU, hT]
  change RiemannSurface.cellPair 𝒟 (trβ (pbα x)) y =
    RiemannSurface.cellPair 𝒟 x (trα (pbβ y))
  calc
    RiemannSurface.cellPair 𝒟 (trβ (pbα x)) y =
        RiemannSurface.cellPair 𝒟' (pbα x) (pbβ y) :=
      htrβ (pbα x) y
    _ = starRingEnd ℂ (RiemannSurface.cellPair 𝒟' (pbβ y) (pbα x)) :=
      RiemannSurface.cellPair_conj_symm 𝒟' (pbβ y) (pbα x)
    _ = starRingEnd ℂ (RiemannSurface.cellPair 𝒟 (trα (pbβ y)) x) := by
      rw [htrα (pbβ y) x]
    _ = RiemannSurface.cellPair 𝒟 x (trα (pbβ y)) :=
      (RiemannSurface.cellPair_conj_symm 𝒟 (trα (pbβ y)) x).symm

end ModularCurve

end

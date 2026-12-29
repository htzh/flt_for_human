/-
The algebraic Hecke correspondence on first-kind differentials of `X_H(M)`, and
its period-lattice stability.

`heckeCorrespondenceFirstKind` is the regular restriction of
`trace_β ∘ pullback_α` for the two degeneracy maps of `X_H(M) → X_H(M) ∩ X_0(Mℓ)`.
The stability theorem is the basis-free period-lattice theorem
`AlgebraicCurve.periodLattice_correspondence_stable` instantiated at the modular
correspondence.
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.CorrespondencePeriodLattice
public import FLTForHuman.AlgebraicCurve.Differential.AutTrace
public import FLTForHuman.ModularCurve.XH.Curve
public import FLTForHuman.ModularCurve.XH.HeckeInputs

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve

namespace ModularCurve

namespace Hecke

/-- The pull-back of first-kind differentials along a `ℂ`-automorphism of `X_H(M)`. -/
noncomputable def pullbackAlongFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (σ : XH M H ≃ₐ[ℂ] XH M H) :
    FirstKind (XH M H) →ₗ[ℂ] FirstKind (XH M H) :=
  ((Differential.pullbackAlong (σ : XH M H →ₐ[ℂ] XH M H)).comp
      (regularDifferentials ℂ (XH M H)).subtype).codRestrict
    (regularDifferentials ℂ (XH M H))
    (fun η =>
      Differential.CorrespondenceRegular.pullbackAlong_mem
        (σ : XH M H →ₐ[ℂ] XH M H)
        (RingHom.isIntegral_of_surjective _ σ.surjective)
        (finiteAlong_of_surjective _ σ.surjective)
        (exists_transcendental_xH M H) η.2)

@[simp]
theorem coe_pullbackAlongFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (σ : XH M H ≃ₐ[ℂ] XH M H) (η : FirstKind (XH M H)) :
    ((pullbackAlongFirstKind M H σ η : FirstKind (XH M H)) : Ω[XH M H⁄ℂ]) =
      Differential.pullbackAlong (σ : XH M H →ₐ[ℂ] XH M H)
        (η : Ω[XH M H⁄ℂ]) :=
  rfl

/-- Trace along the identity is the identity, so `correspondence id σ` is
`pullbackAlong σ`. -/
private theorem correspondence_id_algEquiv {F : Type*} [Field F] [Algebra ℂ F]
    [CharZero F] (σ : F ≃ₐ[ℂ] F) (η : Ω[F⁄ℂ]) :
    Differential.correspondence (AlgHom.id ℂ F) (σ : F →ₐ[ℂ] F) η =
      Differential.pullbackAlong (σ : F →ₐ[ℂ] F) η := by
  rw [Differential.correspondence_apply]
  have htr : Differential.traceAlong (AlgHom.id ℂ F) = LinearMap.id := by
    apply LinearMap.ext
    intro η
    have h := Differential.traceAlong_algEquiv
      (K := ℂ) (F := F) (AlgEquiv.refl : F ≃ₐ[ℂ] F) η
    have hrefl : ((AlgEquiv.refl : F ≃ₐ[ℂ] F) : F →ₐ[ℂ] F) = AlgHom.id ℂ F := by
      ext x; rfl
    have hsymm : (((AlgEquiv.refl : F ≃ₐ[ℂ] F).symm) : F →ₐ[ℂ] F) = AlgHom.id ℂ F := by
      ext x; rfl
    simpa [hrefl, hsymm, Differential.pullbackAlong_id F η] using h
  rw [htr]
  rfl

/-- **Period-lattice stability of an automorphism pull-back** on `X_H(M)`. -/
theorem pullbackAlongFirstKind_periodLattice_stable
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (σ : XH M H ≃ₐ[ℂ] XH M H) :
    ∀ u ∈ AlgebraicCurve.periodLattice (XH M H),
      (pullbackAlongFirstKind M H σ).dualMap u ∈
        AlgebraicCurve.periodLattice (XH M H) := by
  classical
  let hfg : ∃ x : XH M H, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set (XH M H))) (XH M H) :=
    IsFunctionField.exists_transcendental (K := ℂ) (F := XH M H)
  let T : FirstKind (XH M H) →ₗ[ℂ] FirstKind (XH M H) :=
    Differential.correspondenceFirstKind (AlgHom.id ℂ (XH M H))
      (σ : XH M H →ₐ[ℂ] XH M H)
      (RingHom.isIntegral_of_surjective _ Function.surjective_id)
      (RingHom.isIntegral_of_surjective _ σ.surjective)
      (finiteAlong_of_surjective _ σ.surjective) hfg
  have hT : T = pullbackAlongFirstKind M H σ := by
    apply LinearMap.ext
    intro η
    apply Subtype.ext
    change Differential.correspondenceFirstKind (AlgHom.id ℂ (XH M H))
      (σ : XH M H →ₐ[ℂ] XH M H)
      (RingHom.isIntegral_of_surjective _ Function.surjective_id)
      (RingHom.isIntegral_of_surjective _ σ.surjective)
      (finiteAlong_of_surjective _ σ.surjective) hfg η =
      (pullbackAlongFirstKind M H σ η : Ω[XH M H⁄ℂ])
    rw [Differential.coe_correspondenceFirstKind, coe_pullbackAlongFirstKind]
    exact correspondence_id_algEquiv σ (η : Ω[XH M H⁄ℂ])
  rw [← hT]
  exact periodLattice_correspondence_stable
    (F := XH M H) (F' := XH M H)
    (AlgHom.id ℂ (XH M H)) (σ : XH M H →ₐ[ℂ] XH M H)
    (RingHom.isIntegral_of_surjective _ Function.surjective_id)
    (RingHom.isIntegral_of_surjective _ σ.surjective)
    (finiteAlong_of_surjective _ σ.surjective)

/-- The algebraic Hecke correspondence `trace_β ∘ pullback_α` on first-kind
differentials of `X_H(M)`. -/
noncomputable def heckeCorrespondenceFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [NeZero ℓ] :
    FirstKind (XH M H) →ₗ[ℂ] FirstKind (XH M H) := by
  let h := ModularCurve.heckeInputsHAlong ℂ M H ℓ
  exact Differential.correspondenceFirstKind
    (heckeBetaHBar ℂ M H ℓ) (heckeAlphaHBar ℂ M H ℓ)
    h.snd.snd.fst h.snd.fst h.snd.snd.snd.snd.fst
    (exists_transcendental_xH M H)

/-- **Period-lattice stability of the algebraic Hecke correspondence.** -/
theorem heckeCorrespondenceFirstKind_periodLattice_stable
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [NeZero ℓ] :
    ∀ u ∈ AlgebraicCurve.periodLattice (XH M H),
      (heckeCorrespondenceFirstKind M H ℓ).dualMap u ∈
        AlgebraicCurve.periodLattice (XH M H) := by
  classical
  obtain ⟨h0, hα, hβ, hP, hfin, hFI, hN⟩ :=
    ModularCurve.heckeInputsHAlong ℂ M H ℓ
  exact periodLattice_correspondence_stable
    (F := XH M H) (F' := XHTop M H (M * ℓ))
    (heckeBetaHBar ℂ M H ℓ) (heckeAlphaHBar ℂ M H ℓ) hβ hα hfin

end Hecke

end ModularCurve

end

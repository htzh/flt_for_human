/-
The algebraic Hecke correspondence on first-kind differentials of `X_H(M)`, and
its period-lattice stability.

`heckeCorrespondenceFirstKind` is the regular restriction of
`trace_β ∘ pullback_α` for the two degeneracy maps of `X_H(M) → X_H(M) ∩ X_0(Mℓ)`.
The stability theorem is the basis-free period-lattice theorem
`AlgebraicCurve.periodLattice_correspondence_stable` instantiated at the modular
correspondence.
-/
import FLTForHuman.AlgebraicCurve.AbelJacobi.CorrespondencePeriodLattice
import FLTForHuman.ModularCurve.XH.Curve
import FLTForHuman.ModularCurve.XH.HeckeInputs

set_option autoImplicit false

noncomputable section

open AlgebraicCurve

namespace ModularCurve

namespace Hecke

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

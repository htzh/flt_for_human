/-
Milestone M1: the transported Hecke operator on `SH M H` and its period-lattice
stability, from `B.latticeEq` and the algebraic correspondence theorem.
-/
import FLTForHuman.Hecke.AlgHeckeCorrespondence
import FLTForHuman.ModularCurve.ModularCurveBridgeInterface

set_option autoImplicit false

noncomputable section

open AlgebraicCurve

namespace ModularCurve

namespace Hecke

/-- The Hecke operator on `SH M H` transported from the algebraic correspondence via
`B.diffEquiv`. -/
noncomputable def transportedHeckeOperator (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [NeZero ℓ]
    (B : ModularCurveBridgeData M H) :
    SH M H →ₗ[ℂ] SH M H :=
  B.diffEquiv.symm.toLinearMap.comp
    ((heckeCorrespondenceFirstKind M H ℓ).comp B.diffEquiv.toLinearMap)

/-- Conjugating a linear endomorphism by a linear equivalence conjugates its dual. -/
private theorem dualMap_conj_apply
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) (T : W →ₗ[ℂ] W) (u : Module.Dual ℂ W) :
    (e.symm.toLinearMap.comp (T.comp e.toLinearMap)).dualMap (e.dualMap u) =
      e.dualMap (T.dualMap u) := by
  apply LinearMap.ext
  intro v
  simp [LinearMap.dualMap_apply, LinearEquiv.dualMap_apply]

/-- **Period-lattice stability of the transported Hecke operator (M1).** -/
theorem transportedHeckeOperator_dualMap_mem_lattice
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [NeZero ℓ]
    (B : ModularCurveBridgeData M H) :
    ∀ w ∈ ΛH M H,
      (transportedHeckeOperator M H ℓ B).dualMap w ∈ ΛH M H := by
  intro w hw
  have hw' : w ∈ Submodule.map
      (B.diffEquiv.dualMap.toLinearMap.restrictScalars ℤ)
      (AlgebraicCurve.periodLattice (XH M H)) := by
    rwa [B.latticeEq]
  obtain ⟨u, hu, huw⟩ := Submodule.mem_map.mp hw'
  have hdual : (transportedHeckeOperator M H ℓ B).dualMap w =
      B.diffEquiv.dualMap ((heckeCorrespondenceFirstKind M H ℓ).dualMap u) := by
    rw [← huw]
    exact dualMap_conj_apply B.diffEquiv (heckeCorrespondenceFirstKind M H ℓ) u
  rw [hdual]
  have hstab := heckeCorrespondenceFirstKind_periodLattice_stable M H ℓ u hu
  have hmem : B.diffEquiv.dualMap ((heckeCorrespondenceFirstKind M H ℓ).dualMap u) ∈
      Submodule.map (B.diffEquiv.dualMap.toLinearMap.restrictScalars ℤ)
        (AlgebraicCurve.periodLattice (XH M H)) :=
    Submodule.mem_map_of_mem hstab
  rwa [B.latticeEq] at hmem

end Hecke

end ModularCurve

end

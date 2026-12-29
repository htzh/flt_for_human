/-
Period-lattice stability for an algebraic correspondence, basis-free.

`CorrespondenceVec.abelJacobiDiv_correspondence_sub_vecMul_mem_pathPeriodLattice`
proves stability of the coordinate period lattice `pathPeriodLattice b` under the
matrix of a correspondence on a basis `b` of the first-kind differentials.
`PeriodLatticeReal.map_coordinates_periodLattice` identifies that coordinate
lattice with the basis-free `periodLattice F`.  This module composes the two:
for an integral pair `φ ψ : F →ₐ[ℂ] F'` with `ψ` finite, the dual of the
regularized correspondence preserves `periodLattice F`.

The theorem is Hecke-free and is meant to be instantiated by both the modular
`X_H(M)` Hecke correspondence and later correspondence rows (diamond, `U_q`).
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.CorrespondenceVec
public import FLTForHuman.AlgebraicCurve.AbelJacobi.PeriodLatticeReal

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve Set
open scoped Manifold ContDiff Topology

namespace AlgebraicCurve

namespace Differential

/-- The correspondence restricted to first-kind differentials. -/
noncomputable def correspondenceFirstKind
    {F F' : Type*} [Field F] [Field F'] [Algebra ℂ F] [Algebra ℂ F']
    [IsCurveOver ℂ F] [IsCurveOver ℂ F'] (φ ψ : F →ₐ[ℂ] F')
    (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hfin : FiniteAlong ℂ ψ)
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F) :
    FirstKind F →ₗ[ℂ] FirstKind F :=
  ((correspondence φ ψ).comp (regularDifferentials ℂ F).subtype).codRestrict
    (regularDifferentials ℂ F)
    (fun η => correspondence_mem_regularDifferentials ℂ F F' hfg φ ψ hφ hψ hfin η.2)

@[simp]
theorem coe_correspondenceFirstKind
    {F F' : Type*} [Field F] [Field F'] [Algebra ℂ F] [Algebra ℂ F']
    [IsCurveOver ℂ F] [IsCurveOver ℂ F'] (φ ψ : F →ₐ[ℂ] F')
    (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hfin : FiniteAlong ℂ ψ)
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (η : FirstKind F) :
    (correspondenceFirstKind φ ψ hφ hψ hfin hfg η : Ω[F⁄ℂ]) =
      correspondence φ ψ (η : Ω[F⁄ℂ]) :=
  rfl

end Differential

/-- The coordinate map of a basis is injective on the dual. -/
private theorem coordinatesOfBasis_injective
    {F : Type*} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (FirstKind F)) :
    Function.Injective (coordinatesOfBasis b) := by
  intro u v h
  have huv : u - v = 0 := by
    refine Module.Basis.ext b (f₁ := u - v) (f₂ := 0) fun i => ?_
    have hi := congrFun h i
    simpa [coordinatesOfBasis, sub_eq_zero] using hi
  exact sub_eq_zero.mp huv

/-- **Period-lattice stability for an algebraic correspondence, basis-free.**
If `φ ψ : F →ₐ[ℂ] F'` are integral with `ψ` finite and `F, F'` are curves over
`ℂ` (with `F'` carrying principal divisors), then the dual of
`trace_φ ∘ pullback_ψ` on first-kind differentials preserves
`AlgebraicCurve.periodLattice F`. -/
theorem periodLattice_correspondence_stable
    {F F' : Type*} [Field F] [Field F'] [Algebra ℂ F] [Algebra ℂ F']
    [IsFunctionField ℂ F] [IsCurveOver ℂ F']
    (φ ψ : F →ₐ[ℂ] F')
    (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hfin : FiniteAlong ℂ ψ) :
    ∀ u ∈ periodLattice F,
      (Differential.correspondenceFirstKind φ ψ hφ hψ hfin
          (IsFunctionField.exists_transcendental (K := ℂ) (F := F))).dualMap u ∈
        periodLattice F := by
  classical
  let hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F :=
    IsFunctionField.exists_transcendental (K := ℂ) (F := F)
  let T : FirstKind F →ₗ[ℂ] FirstKind F :=
    Differential.correspondenceFirstKind φ ψ hφ hψ hfin hfg
  let n : ℕ := Module.finrank ℂ (FirstKind F)
  let b : Module.Basis (Fin n) ℂ (FirstKind F) := Module.finBasis ℂ (FirstKind F)
  let bΩ : Fin n → Ω[F⁄ℂ] := fun i => (b i : Ω[F⁄ℂ])
  let S : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b b T
  have hS : ∀ j : Fin n,
      Differential.correspondence φ ψ (bΩ j) = ∑ k : Fin n, S k j • bΩ k := by
    intro j
    have hrepr := congrArg (fun x : FirstKind F => (x : Ω[F⁄ℂ])) (b.sum_repr (T (b j)))
    have hreprΩ : (T (b j) : Ω[F⁄ℂ]) =
        ∑ k : Fin n, b.repr (T (b j)) k • (b k : Ω[F⁄ℂ]) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using hrepr.symm
    rw [show Differential.correspondence φ ψ (bΩ j) = (T (b j) : Ω[F⁄ℂ]) from rfl, hreprΩ]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show S k j = b.repr (T (b j)) k from LinearMap.toMatrix_apply b b T k j]
  have hstable :=
    abelJacobiDiv_correspondence_sub_vecMul_mem_pathPeriodLattice
      F hfg (chartsRead F) F' φ ψ hφ hψ hfin b
      (Classical.choice (inferInstance : Nonempty (Place ℂ F))) S hS
  intro u hu
  let coord := coordinatesOfBasis b
  have hcoord : coord u ∈ pathPeriodLattice bΩ := by
    rw [← map_coordinates_periodLattice b]
    exact Submodule.mem_map_of_mem hu
  have hcoordT : coord (T.dualMap u) ∈ pathPeriodLattice bΩ := by
    have hvec : coord (T.dualMap u) = Matrix.vecMul (coord u) S := by
      funext j
      have hTbj : T (b j) = ∑ k : Fin n, S k j • b k := by
        rw [← b.sum_repr (T (b j))]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show S k j = b.repr (T (b j)) k from LinearMap.toMatrix_apply b b T k j]
      have hsum : (T.dualMap u) (b j) = ∑ k : Fin n, S k j * u (b k) := by
        rw [LinearMap.dualMap_apply, hTbj, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul]
      change (T.dualMap u) (b j) = (Matrix.vecMul (fun i => u (b i)) S) j
      rw [hsum, Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hvec]
    exact hstable.1 (coord u) hcoord
  have hmem : coord (T.dualMap u) ∈
      Submodule.map (coordinatesOfBasis b) (periodLattice F) := by
    rw [map_coordinates_periodLattice b]
    exact hcoordT
  obtain ⟨v, hv, hve⟩ := Submodule.mem_map.mp hmem
  have hvu : v = T.dualMap u := coordinatesOfBasis_injective b hve
  rwa [hvu] at hv

end AlgebraicCurve

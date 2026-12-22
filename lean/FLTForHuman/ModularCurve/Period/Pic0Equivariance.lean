/-
Algebraic Pic⁰ Hecke/diamond equivariance from the sealed bridge.

The curve Abel–Jacobi map (modulo the algebraic period lattice) and the sealed
dictionary `B.diffEquiv` assemble an additive map
`Pic⁰(X_H(M)) → Dual(S₂(Γ_H)) ⧸ Λ_H`.  `CorrespondenceVec` gives the
compatibility of the curve Abel–Jacobi map with any regular correspondence;
transporting through `B.latticeEq` and `diffEquiv_hecke_comm` /
`diffEquiv_heckeU_comm` yields the Hecke equivariance of the induced map.
-/
import FLTForHuman.Hecke.PeriodLatticeStability
import FLTForHuman.Hecke.InstanceWiring
import FLTForHuman.AlgebraicCurve.AbelJacobi.Uniformization
import FLTForHuman.AlgebraicCurve.AbelJacobi.CorrespondenceVec
import FLTForHuman.ModularCurve.Period.ModularUniformizationBase
import FLTForHuman.ModularCurve.Period.PeriodLatticeComparison

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.overlappingInstances false

noncomputable section

open AlgebraicCurve
open scoped MatrixGroups

namespace ModularCurve

namespace Hecke

/-- The curve Abel–Jacobi map descended to `Pic⁰` and valued modulo the algebraic
period lattice of `X_H(M)`. -/
noncomputable def curveAJ (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (P₀ : Place ℂ (XH M H)) :
    Pic0 ℂ (XH M H) →+
      (Module.Dual ℂ (FirstKind (XH M H)) ⧸
        AlgebraicCurve.periodLattice (XH M H)) :=
  let Hsub := Divisor.principal.addSubgroupOf
    (Divisor.degZero (K := ℂ) (F := XH M H))
  let φ := (AlgebraicCurve.abelJacobiClass P₀).comp
    (Divisor.degZero (K := ℂ) (F := XH M H)).subtype
  have hker : Hsub ≤ φ.ker := by
    intro E hE
    rw [AddSubgroup.mem_addSubgroupOf] at hE
    exact (AlgebraicCurve.abelJacobiClass_eq_zero_iff P₀ E).mpr
      (Divisor.mem_principal.mp hE)
  QuotientAddGroup.lift Hsub φ hker

@[simp] theorem curveAJ_mk (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (P₀ : Place ℂ (XH M H))
    (E : Divisor.degZero (K := ℂ) (F := XH M H)) :
    curveAJ M H P₀ (Pic0.mk E) =
      Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H))
        (AlgebraicCurve.abelJacobi P₀ (E : Divisor ℂ (XH M H))) :=
  rfl

/-- The correspondence compatibility of the curve Abel–Jacobi map, converted
from the coordinate `pathPeriodLattice` form of `CorrespondenceVec` to the
basis-free `periodLattice`. -/
theorem curveAJ_correspondence_sub_mem
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {F' : Type*} [Field F'] [Algebra ℂ F'] [IsCurveOver ℂ F']
    (φ ψ : XH M H →ₐ[ℂ] F') (hφ : φ.toRingHom.IsIntegral)
    (hψ : ψ.toRingHom.IsIntegral) (hfin : FiniteAlong ℂ ψ)
    (P₀ : Place ℂ (XH M H)) (E : Divisor ℂ (XH M H))
    (hE : Divisor.degree E = 0) :
    AlgebraicCurve.abelJacobi P₀
        (Divisor.correspondence φ ψ hφ hψ E) -
      (Differential.correspondenceFirstKind φ ψ hφ hψ hfin
          (exists_transcendental_xH M H)).dualMap
        (AlgebraicCurve.abelJacobi P₀ E) ∈
      AlgebraicCurve.periodLattice (XH M H) := by
  classical
  let F := XH M H
  let hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F :=
    exists_transcendental_xH M H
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
    have hTbj : (T (b j) : Ω[F⁄ℂ]) = Differential.correspondence φ ψ (bΩ j) := by
      rw [Differential.coe_correspondenceFirstKind]
    rw [← hTbj, hreprΩ]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show S k j = b.repr (T (b j)) k from LinearMap.toMatrix_apply b b T k j]
  have hstable :=
    AlgebraicCurve.abelJacobiDiv_correspondence_sub_vecMul_mem_pathPeriodLattice
      F hfg (chartsRead F) F' φ ψ hφ hψ hfin b P₀ S hS
  let u : Module.Dual ℂ (FirstKind F) :=
    AlgebraicCurve.abelJacobi P₀ E
  let coord := AlgebraicCurve.coordinatesOfBasis b
  have hdivE : AlgebraicCurve.abelJacobiDiv
        (fun k => (b k : Ω[F⁄ℂ])) P₀ E = fun j => u (b j) := by
    funext j
    rw [AlgebraicCurve.abelJacobiDiv_apply_basis]
  have hcoordTi : ∀ i : Fin n, (T.dualMap u) (b i) =
      Matrix.vecMul (AlgebraicCurve.abelJacobiDiv
        (fun j => (b j : Ω[F⁄ℂ])) P₀ E) S i := by
    intro i
    have hTbi : T (b i) = ∑ k : Fin n, S k i • b k := by
      rw [← b.sum_repr (T (b i))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show S k i = b.repr (T (b i)) k from LinearMap.toMatrix_apply b b T k i]
    have hsum : (T.dualMap u) (b i) = ∑ k : Fin n, S k i * u (b k) := by
      rw [LinearMap.dualMap_apply, hTbi, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul]
    rw [hdivE]
    change (T.dualMap u) (b i) = Matrix.vecMul (fun k => u (b k)) S i
    rw [hsum, Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hcoord : coord (AlgebraicCurve.abelJacobi P₀
        (Divisor.correspondence φ ψ hφ hψ E) - T.dualMap u) ∈
      AlgebraicCurve.pathPeriodLattice (fun i => (b i : Ω[F⁄ℂ])) := by
    have hvec : coord (AlgebraicCurve.abelJacobi P₀
          (Divisor.correspondence φ ψ hφ hψ E) - T.dualMap u) =
        AlgebraicCurve.abelJacobiDiv (fun i => (b i : Ω[F⁄ℂ])) P₀
            (Divisor.correspondence φ ψ hφ hψ E) -
          Matrix.vecMul (AlgebraicCurve.abelJacobiDiv
            (fun i => (b i : Ω[F⁄ℂ])) P₀ E) S := by
      funext i
      change (AlgebraicCurve.abelJacobi P₀
          (Divisor.correspondence φ ψ hφ hψ E) - T.dualMap u) (b i) =
        AlgebraicCurve.abelJacobiDiv (fun j => (b j : Ω[F⁄ℂ])) P₀
            (Divisor.correspondence φ ψ hφ hψ E) i -
          Matrix.vecMul (AlgebraicCurve.abelJacobiDiv
            (fun j => (b j : Ω[F⁄ℂ])) P₀ E) S i
      rw [LinearMap.sub_apply, AlgebraicCurve.abelJacobiDiv_apply_basis,
        hcoordTi i, hdivE]
    rw [hvec]
    exact (hstable.2 E hE)
  have hmem : coord (AlgebraicCurve.abelJacobi P₀
        (Divisor.correspondence φ ψ hφ hψ E) - T.dualMap u) ∈
      Submodule.map (AlgebraicCurve.coordinatesOfBasis b)
        (AlgebraicCurve.periodLattice F) := by
    rw [AlgebraicCurve.map_coordinates_periodLattice b]
    exact hcoord
  obtain ⟨v, hv, hve⟩ := Submodule.mem_map.mp hmem
  have hinj : Function.Injective (AlgebraicCurve.coordinatesOfBasis b) := by
    intro x y hxy
    have hsub : x - y = 0 := by
      refine Module.Basis.ext b (f₁ := x - y) (f₂ := 0) fun i => ?_
      have hi := congrFun hxy i
      simpa [AlgebraicCurve.coordinatesOfBasis, sub_eq_zero] using hi
    exact sub_eq_zero.mp hsub
  have hvu : v = AlgebraicCurve.abelJacobi P₀
        (Divisor.correspondence φ ψ hφ hψ E) - T.dualMap u :=
    hinj hve
  rwa [hvu] at hv

/-- The quotient equivalence on duals induced by the sealed dictionary `B`. -/
noncomputable def dualQuotEquiv (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (B : ModularCurveBridgeData M H) :
    (Module.Dual ℂ (FirstKind (XH M H)) ⧸
        AlgebraicCurve.periodLattice (XH M H)) ≃+
      (Module.Dual ℂ (SH M H) ⧸ ΛH M H) :=
  let e : Module.Dual ℂ (FirstKind (XH M H)) ≃ₗ[ℤ] Module.Dual ℂ (SH M H) :=
    B.diffEquiv.dualMap.restrictScalars ℤ
  let q : (Module.Dual ℂ (FirstKind (XH M H)) ⧸
        AlgebraicCurve.periodLattice (XH M H)) ≃ₗ[ℤ]
      (Module.Dual ℂ (SH M H) ⧸ ΛH M H) :=
    Submodule.Quotient.equiv (AlgebraicCurve.periodLattice (XH M H)) (ΛH M H) e
      (by simpa [e] using B.latticeEq)
  q.toAddEquiv

@[simp] theorem dualQuotEquiv_mk (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (B : ModularCurveBridgeData M H)
    (u : Module.Dual ℂ (FirstKind (XH M H))) :
    dualQuotEquiv M H B (Submodule.Quotient.mk
        (p := AlgebraicCurve.periodLattice (XH M H)) u) =
      Submodule.Quotient.mk (p := ΛH M H) (B.diffEquiv.dualMap u) := rfl

/-- The algebraic Abel–Jacobi map `Pic⁰(X_H(M)) → Dual(S₂(Γ_H)) ⧸ Λ_H`
assembled from the curve Abel–Jacobi map and the sealed bridge. -/
noncomputable def algebraicAbelJacobi (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (B : ModularCurveBridgeData M H)
    (P₀ : Place ℂ (XH M H)) : XHAbelJacobiMap M H :=
  (dualQuotEquiv M H B).toAddMonoidHom.comp (curveAJ M H P₀)

@[simp] theorem algebraicAbelJacobi_mk (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (B : ModularCurveBridgeData M H)
    (P₀ : Place ℂ (XH M H))
    (E : Divisor.degZero (K := ℂ) (F := XH M H)) :
    algebraicAbelJacobi M H B P₀ (Pic0.mk E) =
      Submodule.Quotient.mk (p := ΛH M H)
        (B.diffEquiv.dualMap
          (AlgebraicCurve.abelJacobi P₀ (E : Divisor ℂ (XH M H)))) := by
  simp [algebraicAbelJacobi, curveAJ_mk]

/-- Transport an equality in the curve period-lattice quotient through
`dualQuotEquiv`. -/
private theorem dualQuotEquiv_congr_of_sub_mem {M : ℕ} [NeZero M]
    {H : Subgroup (ZMod M)ˣ} (B : ModularCurveBridgeData M H)
    {u v : Module.Dual ℂ (FirstKind (XH M H))}
    (h : u - v ∈ AlgebraicCurve.periodLattice (XH M H)) :
    dualQuotEquiv M H B
        (Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H)) u) =
      dualQuotEquiv M H B
        (Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H)) v) := by
  have hq : Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H)) u =
      Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H)) v :=
    (Submodule.Quotient.eq (AlgebraicCurve.periodLattice (XH M H))).mpr h
  exact congrArg (dualQuotEquiv M H B) hq

/-- The dualized form of `diffEquiv_hecke_comm`. -/
private theorem diffEquiv_dualMap_heckeT
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) (B : ModularCurveBridgeData M H)
    (u : Module.Dual ℂ (FirstKind (XH M H))) :
    B.diffEquiv.dualMap
        ((heckeCorrespondenceFirstKind M H ℓ).dualMap u) =
      (CuspForm.heckeTLinH 2 hℓ hℓM).dualMap (B.diffEquiv.dualMap u) := by
  ext f
  simp only [LinearMap.dualMap_apply, LinearEquiv.dualMap_apply]
  exact congrArg u (diffEquiv_hecke_comm M H hℓ hℓM B f).symm

/-- The dualized form of `diffEquiv_heckeU_comm`. -/
private theorem diffEquiv_dualMap_heckeU
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {q : ℕ} [NeZero q]
    (hq : q.Prime) (hqM : q ∣ M) (B : ModularCurveBridgeData M H)
    (u : Module.Dual ℂ (FirstKind (XH M H))) :
    B.diffEquiv.dualMap
        ((heckeCorrespondenceFirstKind M H q).dualMap u) =
      (CuspForm.heckeULinH 2 q).dualMap (B.diffEquiv.dualMap u) := by
  ext f
  simp only [LinearMap.dualMap_apply, LinearEquiv.dualMap_apply]
  exact congrArg u (diffEquiv_heckeU_comm M H hq hqM B f).symm

/-- **Hecke `T_ℓ` equivariance of the algebraic Abel–Jacobi map.** -/
theorem algebraicAbelJacobi_heckeT_equivariant
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (B : ModularCurveBridgeData M H)
    (P₀ : Place ℂ (XH M H)) :
    ModularUniformization.IsAbelJacobiHeckeTEquivariant M H
      (algebraicAbelJacobi M H B P₀) := by
  classical
  intro ℓ hℓ hℓM z φ hz
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨E, rfl⟩ := Pic0.mk_surjective z
  obtain ⟨h0, hα, hβ, hP, hfin, hFI, hN⟩ :=
    ModularCurve.heckeInputsHAlong ℂ M H ℓ
  haveI : HasPrincipalDivisors ℂ (XHTop M H (M * ℓ)) := hP
  have hT_eq : heckeCorrespondenceFirstKind M H ℓ =
      Differential.correspondenceFirstKind (heckeBetaHBar ℂ M H ℓ)
        (heckeAlphaHBar ℂ M H ℓ) hβ hα hfin
        (exists_transcendental_xH M H) := rfl
  have hcorr := curveAJ_correspondence_sub_mem M H
    (heckeBetaHBar ℂ M H ℓ) (heckeAlphaHBar ℂ M H ℓ) hβ hα hfin
    P₀ (E : Divisor ℂ (XH M H)) (Divisor.mem_degZero.mp E.2)
  -- evaluate hz
  have hz' : Submodule.Quotient.mk (p := ΛH M H)
        (B.diffEquiv.dualMap
          (AlgebraicCurve.abelJacobi P₀ (E : Divisor ℂ (XH M H)))) =
      Submodule.Quotient.mk (p := ΛH M H) φ := by
    simpa [algebraicAbelJacobi_mk] using hz
  -- action on Pic0 is the divisor correspondence
  show algebraicAbelJacobi M H B P₀
      (ModularCurve.heckeOperatorHAlong ℂ M H ℓ (Pic0.mk E)) =
    Submodule.Quotient.mk (p := ΛH M H)
      ((CuspForm.heckeTLinH 2 hℓ hℓM).dualMap φ)
  rw [ModularCurve.heckeOperatorHAlong_eq h0 hα hβ hFI hfin hN]
  erw [ModularCurve.heckePic0HBar, Pic0.correspondence_mk]
  -- use the curve compatibility and transport through the quotient
  let u : Module.Dual ℂ (FirstKind (XH M H)) :=
    AlgebraicCurve.abelJacobi P₀ (E : Divisor ℂ (XH M H))
  have hstep : algebraicAbelJacobi M H B P₀
        (Pic0.mk (Pic0.degZeroCorrespondence
          (heckeBetaHBar ℂ M H ℓ) (heckeAlphaHBar ℂ M H ℓ)
          hβ hα hFI E)) =
      dualQuotEquiv M H B
        (Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H))
          ((heckeCorrespondenceFirstKind M H ℓ).dualMap u)) := by
    have hmem : AlgebraicCurve.abelJacobi P₀
          (Divisor.correspondence (heckeBetaHBar ℂ M H ℓ)
            (heckeAlphaHBar ℂ M H ℓ) hβ hα (E : Divisor ℂ (XH M H))) -
        (heckeCorrespondenceFirstKind M H ℓ).dualMap u ∈
        AlgebraicCurve.periodLattice (XH M H) := by
      rw [hT_eq]
      exact hcorr
    have hq : Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H))
          (AlgebraicCurve.abelJacobi P₀
            (Divisor.correspondence (heckeBetaHBar ℂ M H ℓ)
              (heckeAlphaHBar ℂ M H ℓ) hβ hα (E : Divisor ℂ (XH M H)))) =
        Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H))
          ((heckeCorrespondenceFirstKind M H ℓ).dualMap u) :=
      (Submodule.Quotient.eq (AlgebraicCurve.periodLattice (XH M H))).mpr hmem
    calc
      algebraicAbelJacobi M H B P₀
          (Pic0.mk (Pic0.degZeroCorrespondence
            (heckeBetaHBar ℂ M H ℓ) (heckeAlphaHBar ℂ M H ℓ)
            hβ hα hFI E)) =
          dualQuotEquiv M H B
            (Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H))
              (AlgebraicCurve.abelJacobi P₀
                (Divisor.correspondence (heckeBetaHBar ℂ M H ℓ)
                  (heckeAlphaHBar ℂ M H ℓ) hβ hα
                  (E : Divisor ℂ (XH M H))))) := by
        rw [algebraicAbelJacobi_mk, dualQuotEquiv_mk]
        congr 1
      _ = _ := by rw [hq]
  rw [hstep]
  -- simplify the dual map equality
  have hdual := diffEquiv_dualMap_heckeT M H hℓ hℓM B u
  -- rewrite the quotient via hduality and the assumption hz'
  have hh : dualQuotEquiv M H B
        (Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H))
          ((heckeCorrespondenceFirstKind M H ℓ).dualMap u)) =
      Submodule.Quotient.mk (p := ΛH M H)
        ((CuspForm.heckeTLinH 2 hℓ hℓM).dualMap
          (B.diffEquiv.dualMap u)) := by
    rw [dualQuotEquiv_mk]
    exact congrArg (Submodule.Quotient.mk (p := ΛH M H)) hdual
  rw [hh]
  have hdiff : B.diffEquiv.dualMap u - φ ∈ ΛH M H :=
    (Submodule.Quotient.eq (ΛH M H)).mp hz'
  have hst := hecke_dualMap_mem_lattice M H hℓ hℓM B
  rw [Submodule.Quotient.eq]
  have hmem' : (CuspForm.heckeTLinH 2 hℓ hℓM).dualMap
        (B.diffEquiv.dualMap u) -
      (CuspForm.heckeTLinH 2 hℓ hℓM).dualMap φ ∈ ΛH M H := by
    rw [← map_sub]
    exact hst _ hdiff
  exact hmem'


/-- **Hecke `U_q` equivariance of the algebraic Abel–Jacobi map.** -/
theorem algebraicAbelJacobi_heckeU_equivariant
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (B : ModularCurveBridgeData M H)
    (P₀ : Place ℂ (XH M H)) :
    ModularUniformization.IsAbelJacobiHeckeUEquivariant M H
      (algebraicAbelJacobi M H B P₀) := by
  classical
  intro q hq hqM z φ hz
  haveI : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨E, rfl⟩ := Pic0.mk_surjective z
  obtain ⟨h0, hα, hβ, hP, hfin, hFI, hN⟩ :=
    ModularCurve.heckeInputsHAlong ℂ M H q
  haveI : HasPrincipalDivisors ℂ (XHTop M H (M * q)) := hP
  have hT_eq : heckeCorrespondenceFirstKind M H q =
      Differential.correspondenceFirstKind (heckeBetaHBar ℂ M H q)
        (heckeAlphaHBar ℂ M H q) hβ hα hfin
        (exists_transcendental_xH M H) := rfl
  have hcorr := curveAJ_correspondence_sub_mem M H
    (heckeBetaHBar ℂ M H q) (heckeAlphaHBar ℂ M H q) hβ hα hfin
    P₀ (E : Divisor ℂ (XH M H)) (Divisor.mem_degZero.mp E.2)
  -- evaluate hz
  have hz' : Submodule.Quotient.mk (p := ΛH M H)
        (B.diffEquiv.dualMap
          (AlgebraicCurve.abelJacobi P₀ (E : Divisor ℂ (XH M H)))) =
      Submodule.Quotient.mk (p := ΛH M H) φ := by
    simpa [algebraicAbelJacobi_mk] using hz
  -- action on Pic0 is the divisor correspondence
  show algebraicAbelJacobi M H B P₀
      (ModularCurve.heckeOperatorHAlong ℂ M H q (Pic0.mk E)) =
    Submodule.Quotient.mk (p := ΛH M H)
      ((CuspForm.heckeULinH 2 q).dualMap φ)
  rw [ModularCurve.heckeOperatorHAlong_eq h0 hα hβ hFI hfin hN]
  erw [ModularCurve.heckePic0HBar, Pic0.correspondence_mk]
  -- use the curve compatibility and transport through the quotient
  let u : Module.Dual ℂ (FirstKind (XH M H)) :=
    AlgebraicCurve.abelJacobi P₀ (E : Divisor ℂ (XH M H))
  have hstep : algebraicAbelJacobi M H B P₀
        (Pic0.mk (Pic0.degZeroCorrespondence
          (heckeBetaHBar ℂ M H q) (heckeAlphaHBar ℂ M H q)
          hβ hα hFI E)) =
      dualQuotEquiv M H B
        (Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H))
          ((heckeCorrespondenceFirstKind M H q).dualMap u)) := by
    have hmem : AlgebraicCurve.abelJacobi P₀
          (Divisor.correspondence (heckeBetaHBar ℂ M H q)
            (heckeAlphaHBar ℂ M H q) hβ hα (E : Divisor ℂ (XH M H))) -
        (heckeCorrespondenceFirstKind M H q).dualMap u ∈
        AlgebraicCurve.periodLattice (XH M H) := by
      rw [hT_eq]
      exact hcorr
    have hq : Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H))
          (AlgebraicCurve.abelJacobi P₀
            (Divisor.correspondence (heckeBetaHBar ℂ M H q)
              (heckeAlphaHBar ℂ M H q) hβ hα (E : Divisor ℂ (XH M H)))) =
        Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H))
          ((heckeCorrespondenceFirstKind M H q).dualMap u) :=
      (Submodule.Quotient.eq (AlgebraicCurve.periodLattice (XH M H))).mpr hmem
    calc
      algebraicAbelJacobi M H B P₀
          (Pic0.mk (Pic0.degZeroCorrespondence
            (heckeBetaHBar ℂ M H q) (heckeAlphaHBar ℂ M H q)
            hβ hα hFI E)) =
          dualQuotEquiv M H B
            (Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H))
              (AlgebraicCurve.abelJacobi P₀
                (Divisor.correspondence (heckeBetaHBar ℂ M H q)
                  (heckeAlphaHBar ℂ M H q) hβ hα
                  (E : Divisor ℂ (XH M H))))) := by
        rw [algebraicAbelJacobi_mk, dualQuotEquiv_mk]
        congr 1
      _ = _ := by rw [hq]
  rw [hstep]
  -- simplify the dual map equality
  have hdual := diffEquiv_dualMap_heckeU M H hq hqM B u
  -- rewrite the quotient via hduality and the assumption hz'
  have hh : dualQuotEquiv M H B
        (Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H))
          ((heckeCorrespondenceFirstKind M H q).dualMap u)) =
      Submodule.Quotient.mk (p := ΛH M H)
        ((CuspForm.heckeULinH 2 q).dualMap
          (B.diffEquiv.dualMap u)) := by
    rw [dualQuotEquiv_mk]
    exact congrArg (Submodule.Quotient.mk (p := ΛH M H)) hdual
  rw [hh]
  have hdiff : B.diffEquiv.dualMap u - φ ∈ ΛH M H :=
    (Submodule.Quotient.eq (ΛH M H)).mp hz'
  have hst := heckeULinH_dualMap_mem_lattice M H hq hqM B
  rw [Submodule.Quotient.eq]
  have hmem' : (CuspForm.heckeULinH 2 q).dualMap
        (B.diffEquiv.dualMap u) -
      (CuspForm.heckeULinH 2 q).dualMap φ ∈ ΛH M H := by
    rw [← map_sub]
    exact hst _ hdiff
  exact hmem'

/-- Injectivity of the comparison map between the modular and curve period tori. -/
private theorem comparisonMap_injective
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H)) :
    Function.Injective (PeriodLatticeComparison.comparisonMap (M := M) (H := H) D) := by
  classical
  intro a b hab
  obtain ⟨wa, rfl⟩ := Submodule.Quotient.mk_surjective
    (p := ΛH M H) a
  obtain ⟨wb, rfl⟩ := Submodule.Quotient.mk_surjective
    (p := ΛH M H) b
  rw [PeriodLatticeComparison.comparisonMap_mk,
    PeriodLatticeComparison.comparisonMap_mk, Submodule.Quotient.eq] at hab
  rw [Submodule.Quotient.eq]
  let Φ := PeriodDictionary.periodNormalizedEquiv M H
  have hmem : Φ.dualMap.toLinearMap.restrictScalars ℤ
        (Φ.dualMap.symm wa - Φ.dualMap.symm wb) ∈ ΛH M H := by
    rw [← PeriodLatticeComparison.periodNormalizedEquiv_map_periodLattice_eq D]
    exact Submodule.mem_map_of_mem hab
  have hEq : Φ.dualMap (Φ.dualMap.symm wa - Φ.dualMap.symm wb) = wa - wb := by
    rw [map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hmem' : wa - wb ∈ ΛH M H := by
    rw [← hEq]
    exact hmem
  exact hmem' 

/-- The concrete algebraic Abel–Jacobi map agrees with the modular Abel–Jacobi
map for the chosen complex-place dictionary. -/
theorem algebraicAbelJacobi_modularCurveBridgeData_eq
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H)) :
    algebraicAbelJacobi M H (modularCurveBridgeData (M := M) (H := H))
        (D.pt UpperHalfPlane.I) =
      ModularUniformization.abelJacobi D := by
  classical
  apply AddMonoidHom.ext
  intro z
  apply comparisonMap_injective M H D
  rw [PeriodLatticeComparison.comparisonMap_abelJacobi D z]
  obtain ⟨E, rfl⟩ := Pic0.mk_surjective z
  rw [algebraicAbelJacobi_mk, PeriodLatticeComparison.comparisonMap_mk]
  have hdiff : (modularCurveBridgeData (M := M) (H := H)).diffEquiv =
      PeriodDictionary.periodNormalizedEquiv M H := rfl
  rw [hdiff]
  change Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H))
      ((PeriodDictionary.periodNormalizedEquiv M H).dualMap.symm
        ((PeriodDictionary.periodNormalizedEquiv M H).dualMap
          (AlgebraicCurve.abelJacobi (D.pt UpperHalfPlane.I)
            (E : Divisor ℂ (XH M H))))) =
    Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H))
      (AlgebraicCurve.abelJacobi (D.pt UpperHalfPlane.I)
        (E : Divisor ℂ (XH M H)))
  rw [(PeriodDictionary.periodNormalizedEquiv M H).dualMap.symm_apply_apply]

/-- **Diamond equivariance** of the concrete algebraic Abel–Jacobi map. -/
theorem algebraicAbelJacobi_diamond_equivariant
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H)) :
    ModularUniformization.IsAbelJacobiDiamondEquivariant M H
      (algebraicAbelJacobi M H (modularCurveBridgeData (M := M) (H := H))
        (D.pt UpperHalfPlane.I)) := by
  classical
  intro d σ hσ z φ hz
  have hstD : ∀ (d : (ZMod M)ˣ), ∀ v ∈ ΛH M H,
      (CuspForm.diamondLinH 2 d).dualMap v ∈ ΛH M H := by
    intro d v hv
    have h := diamondOp_dualMap_mem_lattice M H
      (modularCurveBridgeData (M := M) (H := H)) d v hv
    have hdop : (modularCurveBridgeData (M := M) (H := H)).diamondOp d =
        CuspForm.diamondLinH 2 d := rfl
    simpa [hdop] using h
  have hv := algebraicAbelJacobi_modularCurveBridgeData_eq M H D
  have hz' : ModularUniformization.abelJacobi D z =
      Submodule.Quotient.mk (p := ΛH M H) φ := by
    rw [← hv]
    exact hz
  rw [hv]
  exact ModularUniformization.abelJacobi_diamond D hstD d σ hσ z φ hz'

/-- The three equivariance clauses for the concrete algebraic Abel–Jacobi map. -/
theorem algebraicAbelJacobi_modularCurveBridgeData_equivariant
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H)) :
    ModularUniformization.IsAbelJacobiHeckeTEquivariant M H
        (algebraicAbelJacobi M H (modularCurveBridgeData (M := M) (H := H))
          (D.pt UpperHalfPlane.I)) ∧
      ModularUniformization.IsAbelJacobiHeckeUEquivariant M H
        (algebraicAbelJacobi M H (modularCurveBridgeData (M := M) (H := H))
          (D.pt UpperHalfPlane.I)) ∧
      ModularUniformization.IsAbelJacobiDiamondEquivariant M H
        (algebraicAbelJacobi M H (modularCurveBridgeData (M := M) (H := H))
          (D.pt UpperHalfPlane.I)) :=
  ⟨algebraicAbelJacobi_heckeT_equivariant M H _ _,
    algebraicAbelJacobi_heckeU_equivariant M H _ _,
    algebraicAbelJacobi_diamond_equivariant M H D⟩

end Hecke

end ModularCurve

end

/-
# Comparison of the curve and modular period lattices

For the period-normalized cusp-form dictionary `periodNormalizedEquiv M H`, the curve's
period lattice `AlgebraicCurve.periodLattice (XH M H)` and the modular period lattice
`ModularCurve.ΛH M H` are identified by `Φ.dualMap`.

The proof avoids path lifting.  Both Abel–Jacobi uniformizations are already available:
the generic one on `Pic⁰(X_H(M))` (from the general curve theory) and the modular one
from `ModularAJBijection`, whose value on a divisor presented by an exponent of `ℍ`
is the period sum.  The inverse of `Φ.dualMap` induces a homomorphism
`Dual(SH) / ΛH → Dual(FirstKind) / periodLattice` because `ΛH` lies in the image of
`Φ.dualMap` on the curve lattice (the projected-segment identity).  On divisors presented
by exponents of `ℍ`, this homomorphism turns the modular Abel–Jacobi map into the curve
Abel–Jacobi map: the projected segment from `I` to `τ` has exactly the modular segment
period, and any other path differs from it by a loop period.  Since both Abel–Jacobi maps
are bijective, the induced homomorphism is injective; its kernel is the quotient of the
image of the curve lattice by `ΛH`.  Hence the two lattices agree.
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.Uniformization
public import FLTForHuman.ModularCurve.Period.ModularAJBijection
public import FLTForHuman.ModularCurve.Period.PeriodDictionary

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

noncomputable section

open AlgebraicCurve UpperHalfPlane Filter
open scoped Manifold ContDiff MatrixGroups ModularForm Topology TensorProduct

namespace ModularCurve
namespace PeriodLatticeComparison

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

local notation "Γ" => CohCarrier.GammaH M H
local notation "SH" => ModularCurve.SH M H

section CurveAbelJacobi

/-- The curve's Abel–Jacobi map descended to `Pic⁰`, valued in the dual of the first-kind
differentials modulo the curve period lattice. -/
noncomputable def curveAJ (P₀ : Place ℂ (XH M H)) :
    Pic0 ℂ (XH M H) →+ (Module.Dual ℂ (FirstKind (XH M H)) ⧸ AlgebraicCurve.periodLattice (XH M H)) :=
  let Hsub := Divisor.principal.addSubgroupOf (Divisor.degZero (K := ℂ) (F := (XH M H)))
  let φ := (AlgebraicCurve.abelJacobiClass P₀).comp
    (Divisor.degZero (K := ℂ) (F := (XH M H))).subtype
  have hker : Hsub ≤ φ.ker := by
    intro E hE
    rw [AddSubgroup.mem_addSubgroupOf] at hE
    exact (AlgebraicCurve.abelJacobiClass_eq_zero_iff P₀ E).mpr
      (Divisor.mem_principal.mp hE)
  QuotientAddGroup.lift Hsub φ hker

theorem curveAJ_mk (P₀ : Place ℂ (XH M H)) (E : Divisor.degZero (K := ℂ) (F := (XH M H))) :
    curveAJ P₀ (Pic0.mk E) =
      Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H))
        (AlgebraicCurve.abelJacobi P₀ (E : Divisor ℂ (XH M H))) := by
  unfold curveAJ
  change (AlgebraicCurve.abelJacobiClass P₀) E = _
  rfl

theorem curveAJ_bijective (P₀ : Place ℂ (XH M H)) :
    Function.Bijective (curveAJ (M := M) (H := H) P₀) := by
  classical
  have hzero : ∀ z : Pic0 ℂ (XH M H), curveAJ P₀ z = 0 → z = 0 := by
    intro z hz
    obtain ⟨E, rfl⟩ := Pic0.mk_surjective z
    have hab : AlgebraicCurve.abelJacobi P₀ (E : Divisor ℂ (XH M H)) ∈ AlgebraicCurve.periodLattice (XH M H) := by
      rw [curveAJ_mk] at hz
      exact (Submodule.Quotient.mk_eq_zero (p := AlgebraicCurve.periodLattice (XH M H))).mp hz
    have hpr : Divisor.IsPrincipal (E : Divisor ℂ (XH M H)) :=
      AlgebraicCurve.isPrincipal_of_mem_periodLattice P₀ (E : Divisor ℂ (XH M H)) E.2 hab
    have hmem : E ∈ Divisor.principal.addSubgroupOf
        (Divisor.degZero (K := ℂ) (F := (XH M H))) :=
      AddSubgroup.mem_addSubgroupOf.mpr (Divisor.mem_principal.mpr hpr)
    show QuotientAddGroup.mk E = (0 : Pic0 ℂ (XH M H))
    rw [show (0 : Pic0 ℂ (XH M H)) =
        QuotientAddGroup.mk (0 : Divisor.degZero (K := ℂ) (F := (XH M H))) from rfl,
      QuotientAddGroup.eq]
    simpa using neg_mem hmem
  have hinj : Function.Injective (curveAJ (M := M) (H := H) P₀) := by
    intro z w hzw
    have hsub : z - w = 0 := by
      apply hzero
      rw [map_sub, hzw, sub_self]
    exact sub_eq_zero.mp hsub
  have hsurj : Function.Surjective (curveAJ (M := M) (H := H) P₀) := by
    intro u
    obtain ⟨u₀, rfl⟩ := Submodule.Quotient.mk_surjective (p := AlgebraicCurve.periodLattice (XH M H)) u
    obtain ⟨D, hD0, hDmem⟩ :=
      AlgebraicCurve.exists_degree_eq_zero_and_abelJacobi_sub_mem_periodLattice P₀ u₀
    refine ⟨Pic0.mk ⟨D, hD0⟩, ?_⟩
    rw [curveAJ_mk]
    exact (Submodule.Quotient.eq (AlgebraicCurve.periodLattice (XH M H))).mpr hDmem
  exact ⟨hinj, hsurj⟩

end CurveAbelJacobi

section Comparison

/-- The inverse of `Φ.dualMap` maps `ΛH` into the curve period lattice. -/
theorem inverse_mem_periodLattice
    (D : ComplexPlaceDictionaryOf Γ (xHFunctionField M H))
    {w : Module.Dual ℂ SH} (hw : w ∈ ΛH M H) :
    (PeriodDictionary.periodNormalizedEquiv M H).dualMap.symm w ∈
      AlgebraicCurve.periodLattice (XH M H) := by
  classical
  let Φ : SH ≃ₗ[ℂ] FirstKind (XH M H) := PeriodDictionary.periodNormalizedEquiv M H
  have hsurj : ΛH M H ≤
      Submodule.map (Φ.dualMap.toLinearMap.restrictScalars ℤ)
        (AlgebraicCurve.periodLattice (XH M H)) :=
    PeriodDictionary.latticeSurjective_periodDictionary M H D
  rcases Submodule.mem_map.mp (hsurj hw) with ⟨u, hu, hwu⟩
  have hwu' : Φ.dualMap u = w := by simpa using hwu
  have hinv : Φ.dualMap.symm w = u := by
    rw [← hwu']
    exact Φ.dualMap.symm_apply_apply u
  change Φ.dualMap.symm w ∈ AlgebraicCurve.periodLattice (XH M H)
  rw [hinv]
  exact hu

/-- The comparison homomorphism between the two period tori. -/
noncomputable def comparisonMap
    (D : ComplexPlaceDictionaryOf Γ (xHFunctionField M H)) :
    (Module.Dual ℂ SH ⧸ ΛH M H) →+
      (Module.Dual ℂ (FirstKind (XH M H)) ⧸ AlgebraicCurve.periodLattice (XH M H)) := by
  classical
  let Φ : SH ≃ₗ[ℂ] FirstKind (XH M H) := PeriodDictionary.periodNormalizedEquiv M H
  let T : Module.Dual ℂ SH →ₗ[ℂ] Module.Dual ℂ (FirstKind (XH M H)) :=
    Φ.dualMap.symm.toLinearMap
  have hle : ΛH M H ≤ (AlgebraicCurve.periodLattice (XH M H)).comap (T.restrictScalars ℤ) := by
    intro w hw
    exact inverse_mem_periodLattice (M := M) (H := H) D hw
  exact (Submodule.mapQ (ΛH M H) (AlgebraicCurve.periodLattice (XH M H)) (T.restrictScalars ℤ) hle).toAddMonoidHom

theorem comparisonMap_mk
    (D : ComplexPlaceDictionaryOf Γ (xHFunctionField M H))
    (w : Module.Dual ℂ SH) :
    comparisonMap (M := M) (H := H) D (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk
        ((PeriodDictionary.periodNormalizedEquiv M H).dualMap.symm w) := by
  classical
  simp [comparisonMap, Submodule.mapQ_apply]

/-- A chosen projected segment from `I` to `τ` for the period-normalized dictionary. -/
private noncomputable def projectedPath
    (D : ComplexPlaceDictionaryOf Γ (xHFunctionField M H)) (τ : ℍ) :
    Path (D.pt UpperHalfPlane.I) (D.pt τ) :=
  Classical.choose (PeriodDictionary.segmentPathsProjected_periodDictionary M H D
    UpperHalfPlane.I τ)

private theorem projectedPath_spec
    (D : ComplexPlaceDictionaryOf Γ (xHFunctionField M H)) (τ : ℍ) (f : SH) :
    pathIntegral ((PeriodDictionary.periodNormalizedEquiv M H) f : Ω[(XH M H)⁄ℂ])
        (projectedPath D τ) =
      ModularCurve.periodAlongOf Γ UpperHalfPlane.I τ f :=
  Classical.choose_spec (PeriodDictionary.segmentPathsProjected_periodDictionary M H D
    UpperHalfPlane.I τ) f

private theorem inverse_periodSum_eq
    (D : ComplexPlaceDictionaryOf Γ (xHFunctionField M H)) (c : ℍ →₀ ℤ) :
    (PeriodDictionary.periodNormalizedEquiv M H).dualMap.symm
        (ModularCurve.PeriodSum.periodSum c) =
      c.sum fun τ n => n • AlgebraicCurve.periodAlong (projectedPath D τ) := by
  classical
  let Φ : SH ≃ₗ[ℂ] FirstKind (XH M H) := PeriodDictionary.periodNormalizedEquiv M H
  have hTseg : ∀ τ : ℍ,
      Φ.dualMap.symm (ModularCurve.periodAlongOf Γ UpperHalfPlane.I τ) =
        AlgebraicCurve.periodAlong (projectedPath D τ) := by
    intro τ
    apply Φ.dualMap.injective
    change Φ.dualMap (Φ.dualMap.symm
        (ModularCurve.periodAlongOf Γ UpperHalfPlane.I τ)) =
      Φ.dualMap (AlgebraicCurve.periodAlong (projectedPath D τ))
    rw [LinearEquiv.apply_symm_apply]
    ext f
    exact (projectedPath_spec D τ f).symm
  rw [ModularCurve.PeriodSum.periodSum_apply (M := M) (H := H) c]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_zsmul, hTseg τ]

theorem quotient_periodSum_eq_abelJacobi_mapDomain
    (D : ComplexPlaceDictionaryOf Γ (xHFunctionField M H)) (c : ℍ →₀ ℤ) :
    Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H))
        ((PeriodDictionary.periodNormalizedEquiv M H).dualMap.symm
          (ModularCurve.PeriodSum.periodSum c)) =
      Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H))
        (AlgebraicCurve.abelJacobi (D.pt UpperHalfPlane.I)
          (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H))) := by
  classical
  let P₀ : Place ℂ (XH M H) := D.pt UpperHalfPlane.I
  have hcurve : AlgebraicCurve.abelJacobi P₀
        (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) =
      c.sum fun τ n => n • AlgebraicCurve.abelJacobiPoint P₀ (D.pt τ) :=
    PeriodDictionary.abelJacobi_mapDomain_apply D P₀ c
  have hdiff : ∀ τ : ℍ, AlgebraicCurve.periodAlong (projectedPath D τ) -
        AlgebraicCurve.abelJacobiPoint P₀ (D.pt τ) ∈ AlgebraicCurve.periodLattice (XH M H) :=
    fun τ => PeriodDictionary.periodAlong_sub_abelJacobiPoint_mem (projectedPath D τ)
  rw [Submodule.Quotient.eq]
  rw [inverse_periodSum_eq D c, hcurve]
  rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [← smul_sub]
  exact Submodule.smul_mem _ (c τ) (hdiff τ)

/-- The key comparison on a divisor presented by an exponent of `ℍ`. -/
private theorem comparisonMap_modAj_mapDomain
    (D : ComplexPlaceDictionaryOf Γ (xHFunctionField M H))
    (v : Pic0 ℂ (XH M H) →+ (Module.Dual ℂ SH ⧸ ΛH M H))
    (hvmap : ∀ (c : ℍ →₀ ℤ)
      (hdeg : Divisor.degree (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) = 0),
      v (Pic0.mk ⟨Finsupp.mapDomain D.pt c, hdeg⟩) =
        Submodule.Quotient.mk (p := ΛH M H)
          (ModularCurve.PeriodSum.periodSum c))
    (c : ℍ →₀ ℤ)
    (hdeg : Divisor.degree (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) = 0) :
    comparisonMap (M := M) (H := H) D
        (v (Pic0.mk ⟨Finsupp.mapDomain D.pt c, hdeg⟩)) =
      curveAJ (M := M) (H := H) (D.pt UpperHalfPlane.I)
        (Pic0.mk ⟨Finsupp.mapDomain D.pt c, hdeg⟩) := by
  calc
    comparisonMap (M := M) (H := H) D
        (v (Pic0.mk ⟨Finsupp.mapDomain D.pt c, hdeg⟩))
        = comparisonMap (M := M) (H := H) D
            (Submodule.Quotient.mk (p := ΛH M H)
              (ModularCurve.PeriodSum.periodSum c)) := by rw [hvmap c hdeg]
    _ = Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H))
          ((PeriodDictionary.periodNormalizedEquiv M H).dualMap.symm
            (ModularCurve.PeriodSum.periodSum c)) :=
        comparisonMap_mk (M := M) (H := H) D _
    _ = Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H))
          (AlgebraicCurve.abelJacobi (D.pt UpperHalfPlane.I)
            (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H))) :=
        quotient_periodSum_eq_abelJacobi_mapDomain D c
    _ = curveAJ (M := M) (H := H) (D.pt UpperHalfPlane.I)
          (Pic0.mk ⟨Finsupp.mapDomain D.pt c, hdeg⟩) :=
        (curveAJ_mk (M := M) (H := H) (D.pt UpperHalfPlane.I)
          ⟨Finsupp.mapDomain D.pt c, hdeg⟩).symm

/-- The modular Abel–Jacobi map and the curve Abel–Jacobi map agree under the
comparison map, for every complex-place dictionary `D`. -/
theorem comparisonMap_abelJacobi
    (D : ComplexPlaceDictionaryOf Γ (xHFunctionField M H))
    (z : Pic0 ℂ (XH M H)) :
    comparisonMap (M := M) (H := H) D
        (ModularCurve.ModularUniformization.abelJacobi D z) =
      curveAJ (M := M) (H := H) (D.pt UpperHalfPlane.I) z := by
  classical
  obtain ⟨E, rfl⟩ := Pic0.mk_surjective z
  obtain ⟨jH, hjq, -, -⟩ := ModularCurve.AbelJacobiMap.exists_jH_fin M H
  obtain ⟨x, c, hx, hdecomp⟩ :=
    ModularCurve.AbelJacobiMap.exists_decomp M H D jH hjq (E : Divisor ℂ (XH M H))
  have hDxdeg : Divisor.degree (divisorOf x hx) = 0 := by
    unfold divisorOf
    exact (HasPrincipalDivisors.exists_divisor x hx).choose_spec.2
  have hEeq : (E : Divisor ℂ (XH M H)) = divisorOf x hx +
      (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) := by
    ext w
    rw [Finsupp.coe_add, Pi.add_apply, divisorOf_apply, hdecomp w]
  have hEcdeg : Divisor.degree (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) = 0 := by
    have h := congrArg (Divisor.degree (K := ℂ) (F := (XH M H))) hEeq
    rw [map_add, hDxdeg, E.2, zero_add] at h
    exact h.symm
  let Ec : Divisor.degZero (K := ℂ) (F := (XH M H)) :=
    ⟨Finsupp.mapDomain D.pt c, hEcdeg⟩
  have hmk : Pic0.mk E = Pic0.mk Ec := by
    have hzero : Pic0.mk (E - Ec) = 0 := by
      rw [show Pic0.mk (E - Ec) = QuotientAddGroup.mk (E - Ec) from rfl,
        QuotientAddGroup.eq_zero_iff]
      rw [AddSubgroup.mem_addSubgroupOf, Divisor.mem_principal]
      refine ⟨x, hx, fun w => ?_⟩
      change ((E : Divisor ℂ (XH M H)) - (Ec : Divisor ℂ (XH M H))) w = w.ord x
      change ((E : Divisor ℂ (XH M H)) -
        (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H))) w = w.ord x
      have hEw : (E : Divisor ℂ (XH M H)) w =
          (divisorOf x hx) w + (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) w := by
        rw [hEeq, Finsupp.coe_add, Pi.add_apply]
      rw [Finsupp.sub_apply, hEw, divisorOf_apply]
      ring
    have hsub : Pic0.mk E - Pic0.mk Ec = 0 := by
      change QuotientAddGroup.mk E - QuotientAddGroup.mk Ec = 0
      rw [← QuotientAddGroup.mk_sub]
      exact hzero
    exact sub_eq_zero.mp hsub
  rw [hmk, ModularCurve.ModularUniformization.abelJacobi_mk,
    ModularCurve.ModularUniformization.ajClass_mapDomain,
    comparisonMap_mk]
  -- compare the two sides
  have hdeg := hEcdeg
  calc
    Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H))
        ((PeriodDictionary.periodNormalizedEquiv M H).dualMap.symm
          (ModularCurve.PeriodSum.periodSum c)) =
        Submodule.Quotient.mk (p := AlgebraicCurve.periodLattice (XH M H))
          (AlgebraicCurve.abelJacobi (D.pt UpperHalfPlane.I)
            (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H))) :=
      quotient_periodSum_eq_abelJacobi_mapDomain D c
    _ = curveAJ (M := M) (H := H) (D.pt UpperHalfPlane.I)
          (Pic0.mk Ec) :=
      (curveAJ_mk (M := M) (H := H) (D.pt UpperHalfPlane.I) Ec).symm

/-- **The curve and modular period lattices agree** for the period-normalized dictionary. -/
theorem periodNormalizedEquiv_map_periodLattice_eq
    (D : ComplexPlaceDictionaryOf Γ (xHFunctionField M H)) :
    Submodule.map
        ((PeriodDictionary.periodNormalizedEquiv M H).dualMap.toLinearMap.restrictScalars ℤ)
        (AlgebraicCurve.periodLattice (XH M H)) = ΛH M H := by
  classical
  let Φ : SH ≃ₗ[ℂ] FirstKind (XH M H) := PeriodDictionary.periodNormalizedEquiv M H
  obtain ⟨v, hvBij, hvMap⟩ :=
    ModularCurve.ModularUniformization.exists_abelJacobi_bijective_mapDomain M H D
  let P₀ : Place ℂ (XH M H) := D.pt UpperHalfPlane.I
  have hEq : ∀ z : Pic0 ℂ (XH M H),
      comparisonMap (M := M) (H := H) D (v z) = curveAJ P₀ z := by
    intro z
    obtain ⟨E, rfl⟩ := Pic0.mk_surjective z
    obtain ⟨jH, hjq, -, -⟩ := ModularCurve.AbelJacobiMap.exists_jH_fin M H
    obtain ⟨x, c, hx, hdecomp⟩ :=
      ModularCurve.AbelJacobiMap.exists_decomp M H D jH hjq (E : Divisor ℂ (XH M H))
    have hDxdeg : Divisor.degree (divisorOf x hx) = 0 := by
      unfold divisorOf
      exact (HasPrincipalDivisors.exists_divisor x hx).choose_spec.2
    have hEeq : (E : Divisor ℂ (XH M H)) = divisorOf x hx +
        (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) := by
      ext w
      rw [Finsupp.coe_add, Pi.add_apply, divisorOf_apply, hdecomp w]
    have hEcdeg : Divisor.degree (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) = 0 := by
      have h := congrArg (Divisor.degree (K := ℂ) (F := (XH M H))) hEeq
      rw [map_add, hDxdeg, E.2, zero_add] at h
      exact h.symm
    let Ec : Divisor.degZero (K := ℂ) (F := (XH M H)) :=
      ⟨Finsupp.mapDomain D.pt c, hEcdeg⟩
    have hmk : Pic0.mk E = Pic0.mk Ec := by
      have hzero : Pic0.mk (E - Ec) = 0 := by
        rw [show Pic0.mk (E - Ec) = QuotientAddGroup.mk (E - Ec) from rfl,
          QuotientAddGroup.eq_zero_iff]
        rw [AddSubgroup.mem_addSubgroupOf, Divisor.mem_principal]
        refine ⟨x, hx, fun w => ?_⟩
        change ((E : Divisor ℂ (XH M H)) - (Ec : Divisor ℂ (XH M H))) w = w.ord x
        change ((E : Divisor ℂ (XH M H)) - (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H))) w = w.ord x
        have hEw : (E : Divisor ℂ (XH M H)) w =
            (divisorOf x hx) w + (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) w := by
          rw [hEeq, Finsupp.coe_add, Pi.add_apply]
        rw [Finsupp.sub_apply, hEw, divisorOf_apply]
        ring
      have hsub : Pic0.mk E - Pic0.mk Ec = 0 := by
        change QuotientAddGroup.mk E - QuotientAddGroup.mk Ec = 0
        rw [← QuotientAddGroup.mk_sub]
        exact hzero
      exact sub_eq_zero.mp hsub
    rw [hmk]
    exact comparisonMap_modAj_mapDomain (M := M) (H := H) D v hvMap c hEcdeg
  have hGinj : Function.Injective (comparisonMap (M := M) (H := H) D) := by
    intro a b hab
    obtain ⟨za, rfl⟩ := hvBij.2 a
    obtain ⟨zb, rfl⟩ := hvBij.2 b
    have hca : curveAJ P₀ za = curveAJ P₀ zb := by
      rw [← hEq za, ← hEq zb, hab]
    have hz : za = zb := (curveAJ_bijective (M := M) (H := H) P₀).1 hca
    rw [hz]
  apply le_antisymm
  · intro w hw
    rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
    have hT : Φ.dualMap.symm (Φ.dualMap u) = u :=
      Φ.dualMap.symm_apply_apply u
    have hz : comparisonMap (M := M) (H := H) D
        (Submodule.Quotient.mk (p := ΛH M H) (Φ.dualMap u)) = 0 := by
      rw [comparisonMap_mk]
      rw [show (PeriodDictionary.periodNormalizedEquiv M H).dualMap.symm
          (Φ.dualMap u) = u from hT]
      exact (Submodule.Quotient.mk_eq_zero (p := AlgebraicCurve.periodLattice (XH M H))).mpr hu
    have hmk : (Submodule.Quotient.mk (p := ΛH M H) (Φ.dualMap u) :
        Module.Dual ℂ SH ⧸ ΛH M H) = 0 :=
      hGinj (by rw [hz, map_zero])
    exact (Submodule.Quotient.mk_eq_zero (p := ΛH M H)).mp hmk
  · exact PeriodDictionary.latticeSurjective_periodDictionary M H D

end Comparison

end PeriodLatticeComparison
end ModularCurve

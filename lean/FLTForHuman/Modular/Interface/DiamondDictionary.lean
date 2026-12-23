/-
# Public diamond dictionary on `X_H(M)`

The concrete diamond automorphism `diamondAutXH` and its compatibility with the
period dictionary and `q`-expansion.  The analytic/`ℍ`-side construction lives in
`FLTForHuman/Modular/Analysis/DiamondHelpers.lean` and is re-exported here.
-/
import FLTForHuman.Modular.Analysis.DiamondHelpers
import FLTForHuman.Modular.Interface.CuspOrder
import FLTForHuman.Modular.Interface.PeriodDictionary
import FLTForHuman.ModularForms.Defs.GammaHHecke
import FLTForHuman.ModularCurve.Period.CuspFormFirstKind
import FLTForHuman.ModularCurve.XH.CuspExpansionSlash
import FLTForHuman.ModularCurve.HeckeDiamondCommute
import FLTForHuman.Modular.Algebra.CuspFormHecke

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open AlgebraicCurve
open RiemannSurface.MeroField
open RiemannSurface.AnalyticOD
open RiemannSurface.LineBundle
open Complex
open scoped Manifold ContDiff Topology ComplexConjugate MatrixGroups ModularForm

namespace ModularCurve

open scoped JHDescent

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

/-- The diamond dictionary: `periodNormalizedEquiv` intertwines the classical
diamond operator `CuspForm.diamondLinH` and pull-back along `diamondAutXH`. -/
theorem diffEquiv_diamond (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (d : (ZMod M)ˣ) (f : SH M H) :
    (periodNormalizedEquiv M H (CuspForm.diamondLinH 2 d f) : Ω[XH M H⁄ℂ]) =
      Differential.pullbackAlong (diamondAutXH M H d).toAlgHom
        (periodNormalizedEquiv M H f : Ω[XH M H⁄ℂ]) := by
  let E : SH M H ≃ₗ[ℂ] FirstKind (XH M H) := periodNormalizedEquiv M H
  classical
  obtain ⟨n, T, a, ha, hspan⟩ := CuspFormFirstKind.exists_spanning_qCoeff_intCast M H
  let incl : FirstKind (XH M H) →ₗ[ℂ] Ω[XH M H⁄ℂ] :=
    (AlgebraicCurve.regularDifferentials ℂ (XH M H)).subtype
  let L : SH M H →ₗ[ℂ] Ω[XH M H⁄ℂ] :=
    incl.comp (E.toLinearMap.comp (CuspForm.diamondLinH 2 d))
  let R : SH M H →ₗ[ℂ] Ω[XH M H⁄ℂ] :=
    (Differential.pullbackAlong (diamondAutXH M H d).toAlgHom).comp
      (incl.comp E.toLinearMap)
  change L f = R f
  have hLR : L = R := by
    apply LinearMap.ext
    intro g
    have hg : g ∈ Submodule.span ℂ (Set.range T) := by rw [hspan]; trivial
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      let pf : PowerSeries ℤ := PowerSeries.mk (a i)
      have hfint : IsIntegralQExp
          (ModularFormClass.modularForm (T i) : UpperHalfPlane → ℂ) pf := by
        rw [IsIntegralQExp]
        ext m
        rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, eq_intCast]
        change ((a i m : ℤ) : ℂ) =
          ModularFormClass.qCoeff (⇑(T i) : UpperHalfPlane → ℂ) m
        exact (ha i m).symm
      exact diffEquiv_diamond_of_integral M H d (T i) pf hfint
    | zero => simp [L, R]
    | add x y hx hy ihx ihy => simp [L, R, map_add, ihx, ihy]
    | smul c x hx ih => simp [L, R, map_smul, ih]
  exact congrArg (fun φ => φ f) hLR

/-- The `q`-expansion identity of the diamond automorphism, in the form used by the
dictionary: on the one-dimensional differential `f • Dj`, pull-back along
`diamondAutXH d` acts on `f` and leaves the `j(q)` differential fixed. -/
theorem diffQExp_diamondAut (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (d : (ZMod M)ˣ) (f : XH M H) :
    diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
        (Differential.pullbackAlong (diamondAutXH M H d).toAlgHom
          (f • KaehlerDifferential.D ℂ (XH M H) (cuspJqXH M H))) =
      ((diamondAutXH M H d f : XH M H) : LaurentSeries ℂ) *
        qEuler ℂ (cuspJqXH M H : LaurentSeries ℂ) := by
  rw [Differential.pullbackAlong_smul, Differential.pullbackAlong_D]
  change diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
      (diamondAutXH M H d f • KaehlerDifferential.D ℂ (XH M H)
        (diamondAutXH M H d (cuspJqXH M H))) = _
  rw [diamondAutXH_fixes_cuspJq M H d, diffQExp_smul_D]

end ModularCurve

end

/-
  m2 — `frickeInvolutionBar`, `cuspZeroBar`, the cuspidal divisor and its class.

  FLT provenance, pinned `aa2d8b3`:
  `Definitions/Def_ModularCurve_CuspidalClass.lean` (55 lines).
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Definitions/Def_ModularCurve_CuspidalClass.lean

  `degree_cuspidalDivisor`'s pin proof uses the pin's `Place.deg_smul` for the
  `F ≃ₐ[K] F`-action; the port expresses it through the ported
  `SemilinearAut.deg_smul` (the action is `AtkinLehner.lean`'s
  `SMul (F ≃ₐ[K] F) (Place K F)`).
-/
module

public import FLTForHuman.ModularCurve.Defs.AtkinLehner
public import FLTForHuman.ModularCurve.Defs.GeometricBaseChange

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve

namespace ModularCurve

variable (N : ℕ) [NeZero N]

def frickeInvolutionBar :
    modularFunctionFieldBar N ≃ₐ[AlgebraicClosure ℚ] modularFunctionFieldBar N :=
  geomAut (AlgebraicClosure ℚ) (modularFunctionFieldFull N) (frickeInvolutionFull N)

theorem frickeInvolutionBar_def :
    frickeInvolutionBar N =
      geomAut (AlgebraicClosure ℚ) (modularFunctionFieldFull N) (frickeInvolutionFull N) :=
  rfl

def cuspZeroBar : Place (AlgebraicClosure ℚ) (modularFunctionFieldBar N) :=
  frickeInvolutionBar N • cuspInftyBar N

theorem cuspZeroBar_def : cuspZeroBar N = frickeInvolutionBar N • cuspInftyBar N := rfl

def cuspidalDivisor : Divisor (AlgebraicClosure ℚ) (modularFunctionFieldBar N) :=
  Finsupp.single (cuspZeroBar N) 1 - Finsupp.single (cuspInftyBar N) 1

theorem cuspidalDivisor_def :
    cuspidalDivisor N = Finsupp.single (cuspZeroBar N) 1 - Finsupp.single (cuspInftyBar N) 1 :=
  rfl

theorem degree_cuspidalDivisor : Divisor.degree (cuspidalDivisor N) = 0 := by
  rw [cuspidalDivisor_def, map_sub, Divisor.degree_single, Divisor.degree_single, cuspZeroBar_def]
  have hdeg : (frickeInvolutionBar N • cuspInftyBar N).deg = (cuspInftyBar N).deg :=
    SemilinearAut.deg_smul (SemilinearAut.ofAlgAut (frickeInvolutionBar N)) (cuspInftyBar N)
  rw [hdeg, sub_self]

def cuspidalDivisor₀ :
    Divisor.degZero (K := AlgebraicClosure ℚ) (F := modularFunctionFieldBar N) :=
  ⟨cuspidalDivisor N, Divisor.mem_degZero.mpr (degree_cuspidalDivisor N)⟩

@[simp]
theorem coe_cuspidalDivisor₀ :
    (cuspidalDivisor₀ N : Divisor (AlgebraicClosure ℚ) (modularFunctionFieldBar N)) =
      cuspidalDivisor N :=
  rfl

def cuspidalClass : JZero N := Pic0.mk (cuspidalDivisor₀ N)

theorem cuspidalClass_def : cuspidalClass N = Pic0.mk (cuspidalDivisor₀ N) := rfl

end ModularCurve

end

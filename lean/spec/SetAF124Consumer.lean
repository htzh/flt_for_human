/-
SET-AF124's consumer zone: the set's four modules composed with each other and with the ported
modules they were homed above.  Not wired (no `spec-pin:`); it is elaborated by hand:

  cd lean && lake env lean spec/SetAF124Consumer.lean     -- exit 0, no output

Zones: (1) the defect-line vanishing (order C) + the interior normal form (order B) give the
"the point lies on the Tate curve" equation of the q-series layer; (2) the same composition as a
plain vanishing statement at `N = 4`; (3) the padic row (order D's module) in the `Function.Commute`
form a consumer of the `J₁(M)` Hecke module wants; (4) the two divisor-convolution certificates
(order A) instantiated at a concrete `N`.
-/
import FLTForHuman.NumberTheory.DivisorConvolution
import FLTForHuman.TateCurve.DefectLines
import FLTForHuman.TateCurve.QShift
import FLTForHuman.Elliptic.TateModule
import FLTForHuman.ModularCurve.X1.JZeroTateModule
import FLTForHuman.ModularCurve.X1.HeckeModule

set_option autoImplicit false

open scoped NNReal
open Finset

namespace SetAF124Consumer

open TateCurve

/-- Zone 1 — `TateCurve.lineCoeff_eq_zero` (QShift) feeds
`TateCurve.defectCoeff_eq_zero_of_lineCoeff_eq_zero` (DefectLines), which is exactly the hypothesis of
`TateCurve.equation_of_defectCoeff_eq_zero` (`TateCurve/SeriesIdentities.lean`): a `u` whose shifted
defect series has vanishing line coefficients has its q-free point on the Tate curve. -/
example {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] {q u : K} (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) (hu0 : u ≠ 0)
    (hu : ∀ n : ℤ, q ^ n * u ≠ 1) (hqu : ‖q * u‖₊ < 1) (hqu' : ‖q * u⁻¹‖₊ < 1) :
    pointY q u ^ 2 + pointX q u * pointY q u
      = pointX q u ^ 3 + a₄ q * pointX q u + a₆ q := by
  have hu1 : u ≠ 1 := by simpa using hu 0
  refine TateCurve.equation_of_defectCoeff_eq_zero hq0 hq hu0 hu hqu hqu' fun N hN => ?_
  exact TateCurve.defectCoeff_eq_zero_of_lineCoeff_eq_zero hu0 hu1 hN fun k hk =>
    TateCurve.lineCoeff_eq_zero N k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2

/-- Zone 2 — the same composition read as a vanishing statement at `N = 4`, the first `N` the
low-range bound `defectCoeff_eq_zero_of_le_four` does not already cover for every `u`. -/
example {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] {u : K} (hu0 : u ≠ 0) (hu1 : u ≠ 1) : TateCurve.defectCoeff u 4 = 0 :=
  TateCurve.defectCoeff_eq_zero_of_lineCoeff_eq_zero hu0 hu1 (by norm_num) fun k hk =>
    TateCurve.lineCoeff_eq_zero 4 k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2

/-- Zone 3 — `ModularCurve.rep_tateModule_jOne_comm` in the `Function.Commute` form: the Galois action
on `J₁(M)` and every `T : HeckeAlgOne` commute as endomorphisms of the `p`-adic Tate module. -/
example (M p : ℕ) [NeZero M] [Fact p.Prime] (hcomm : ModularCurve.HeckeDiamondCommuteBar M)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (T : ModularCurve.HeckeAlgOne) :
    letI := ModularCurve.heckeModuleOneBar M
    Function.Commute
      (TateModule.rep p (ModularCurve.JOne M) (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ)
      (TateModule.rep p (ModularCurve.JOne M) ModularCurve.HeckeAlgOne T) :=
  fun x => ModularCurve.rep_tateModule_jOne_comm M p hcomm σ T x

/-- Zone 4 — the two divisor-convolution certificates at a concrete `N`: the `Sols`/slice machinery
of `FLT.DivisorConvolution.{Besge,Weight6}Certificate` produces the classical identities. -/
example : FLT.DivisorConvolution.BesgeIdentity 7 :=
  FLT.DivisorConvolution.BesgeCertificate.besgeIdentity 7

example : FLT.DivisorConvolution.Weight6Identity 7 :=
  FLT.DivisorConvolution.Weight6Certificate.weight6Identity 7

end SetAF124Consumer

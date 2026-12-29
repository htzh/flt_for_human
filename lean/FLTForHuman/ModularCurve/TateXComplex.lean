/-
  Complex analytic `x`-only chord identities for the period-pair curve.

  Route-2 (complex `℘`) auxiliary module, no pin source: from `PeriodPair`'s
  uniformization `toPoint_add` and the algebraic chord formulas in
  `FLTForHuman.TateCurve.AdditionAlgebra`, we derive the x-only sum, product
  and doubling identities for the complex curve `L.weierstrassCurve`:
  `complex_x_sum`, `complex_x_prod`, `complex_x_dbl`, together with the
  nonvanishing `derivWeierstrassP_ne_zero_of_two_mul_notMem` needed for the
  doubling branch.

  Assumes `PeriodPair` uniformization and separation
  (`FLTForHuman.Elliptic.PeriodPair.*`).
-/
module

public import FLTForHuman.Elliptic.PeriodPair.Uniformization
public import FLTForHuman.Elliptic.PeriodPair.Discriminant
public import FLTForHuman.TateCurve.AdditionAlgebra

@[expose] public section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Complex Real Filter
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open UpperHalfPlane hiding I
open PeriodPair

namespace ModularCurve.TateXComplex

lemma discriminantNeZero (L : PeriodPair) : L.DiscriminantNeZero :=
  PeriodPair.discriminant_ne_zero L

/-- x-coordinate equality for `z + w` from the uniformization group law. -/
lemma weierstrassP_add_eq_addX_of_ne {L : PeriodPair} {z w : ℂ}
    (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (hzw : z + w ∉ L.lattice)
    (hne : L.weierstrassP z ≠ L.weierstrassP w) :
    L.weierstrassP (z + w) =
      L.weierstrassCurve.toAffine.addX (L.weierstrassP z) (L.weierstrassP w)
        (L.weierstrassCurve.toAffine.slope (L.weierstrassP z) (L.weierstrassP w)
          (L.derivWeierstrassP z / 2) (L.derivWeierstrassP w / 2)) := by
  have hD := discriminantNeZero L
  have h := L.toPoint_add hD z w
  rw [L.toPoint_of_notMem hD hzw, L.toPoint_of_notMem hD hz, L.toPoint_of_notMem hD hw,
    WeierstrassCurve.Affine.Point.add_of_X_ne hne] at h
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at h
  exact h.1

/-- x-coordinate equality for `z - w` from the uniformization group law. -/
lemma weierstrassP_sub_eq_addX_negY_of_ne {L : PeriodPair} {z w : ℂ}
    (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (hzmw : z - w ∉ L.lattice)
    (hne : L.weierstrassP z ≠ L.weierstrassP w) :
    L.weierstrassP (z - w) =
      L.weierstrassCurve.toAffine.addX (L.weierstrassP z) (L.weierstrassP w)
        (L.weierstrassCurve.toAffine.slope (L.weierstrassP z) (L.weierstrassP w)
          (L.derivWeierstrassP z / 2)
          (L.weierstrassCurve.toAffine.negY (L.weierstrassP w) (L.derivWeierstrassP w / 2))) := by
  have hD := discriminantNeZero L
  have h := L.toPoint_add hD z (-w)
  rw [show z + -w = z - w by ring, L.toPoint_neg hD w] at h
  rw [L.toPoint_of_notMem hD hzmw, L.toPoint_of_notMem hD hz, L.toPoint_of_notMem hD hw,
    WeierstrassCurve.Affine.Point.neg_some,
    WeierstrassCurve.Affine.Point.add_of_X_ne hne] at h
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at h
  exact h.1

/-- Complex x-only sum identity for the period-pair curve. -/
theorem complex_x_sum {L : PeriodPair} {z w : ℂ}
    (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hzw : z + w ∉ L.lattice) (hzmw : z - w ∉ L.lattice)
    (hne : L.weierstrassP z ≠ L.weierstrassP w) :
    (L.weierstrassP (z + w) + L.weierstrassP (z - w)) *
        (L.weierstrassP z - L.weierstrassP w) ^ 2 =
      2 * (L.weierstrassP z * L.weierstrassP w) *
          (L.weierstrassP z + L.weierstrassP w) +
        (-L.g₂ / 2) * (L.weierstrassP z + L.weierstrassP w) + (-L.g₃) := by
  have hD := discriminantNeZero L
  have h1 := L.equation_weierstrassP hz
  have h2 := L.equation_weierstrassP hw
  have hx3 := weierstrassP_add_eq_addX_of_ne hz hw hzw hne
  have hx4 := weierstrassP_sub_eq_addX_negY_of_ne hz hw hzmw hne
  have hchord := WeierstrassCurve.Affine.addX_add_addX_negY_mul_sq
    (W := L.weierstrassCurve.toAffine) h1 h2 hne
  rw [← hx3, ← hx4] at hchord
  rw [hchord]
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    L.weierstrassCurve_a₁, L.weierstrassCurve_a₂,
    L.weierstrassCurve_a₃, L.weierstrassCurve_a₄, L.weierstrassCurve_a₆]
  ring

/-- Complex x-only product identity for the period-pair curve. -/
theorem complex_x_prod {L : PeriodPair} {z w : ℂ}
    (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hzw : z + w ∉ L.lattice) (hzmw : z - w ∉ L.lattice)
    (hne : L.weierstrassP z ≠ L.weierstrassP w) :
    L.weierstrassP (z + w) * L.weierstrassP (z - w) *
        (L.weierstrassP z - L.weierstrassP w) ^ 2 =
      (L.weierstrassP z * L.weierstrassP w) ^ 2 +
        (L.g₂ / 2) * (L.weierstrassP z * L.weierstrassP w) +
        L.g₃ * (L.weierstrassP z + L.weierstrassP w) +
        L.g₂ ^ 2 / 16 := by
  have hD := discriminantNeZero L
  have h1 := L.equation_weierstrassP hz
  have h2 := L.equation_weierstrassP hw
  have hx3 := weierstrassP_add_eq_addX_of_ne hz hw hzw hne
  have hx4 := weierstrassP_sub_eq_addX_negY_of_ne hz hw hzmw hne
  have hchord := WeierstrassCurve.Affine.addX_mul_addX_negY_mul_sq
    (W := L.weierstrassCurve.toAffine) h1 h2 hne
  rw [← hx3, ← hx4] at hchord
  rw [hchord]
  simp only [WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    L.weierstrassCurve_a₁, L.weierstrassCurve_a₂,
    L.weierstrassCurve_a₃, L.weierstrassCurve_a₄, L.weierstrassCurve_a₆]
  ring

/-- A non-lattice point has nonzero derivative when its double is not in the lattice. -/
lemma derivWeierstrassP_ne_zero_of_two_mul_notMem {L : PeriodPair} {z : ℂ}
    (hz : z ∉ L.lattice) (h2z : 2 * z ∉ L.lattice) :
    L.derivWeierstrassP z ≠ 0 := by
  intro h0
  have hD := discriminantNeZero L
  have h := L.toPoint_add hD z z
  rw [show z + z = 2 * z by ring] at h
  have hneg : L.derivWeierstrassP z / 2 =
      L.weierstrassCurve.toAffine.negY (L.weierstrassP z) (L.derivWeierstrassP z / 2) := by
    rw [show L.weierstrassCurve.toAffine.negY (L.weierstrassP z) (L.derivWeierstrassP z / 2)
        = -(L.derivWeierstrassP z / 2) by
      simp [WeierstrassCurve.Affine.negY]]
    rw [h0]; ring
  have hself : L.toPoint hD z + L.toPoint hD z = 0 := by
    rw [L.toPoint_of_notMem hD hz]
    exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq hneg
  rw [hself, L.toPoint_of_notMem hD h2z] at h
  exact (WeierstrassCurve.Affine.Point.some_ne_zero _) h

/-- Complex x-only doubling identity for the period-pair curve. -/
theorem complex_x_dbl {L : PeriodPair} {z : ℂ}
    (hz : z ∉ L.lattice) (h2z : 2 * z ∉ L.lattice) :
    L.weierstrassP (2 * z) *
        Polynomial.eval (L.weierstrassP z)
          (WeierstrassCurve.Ψ₂Sq L.weierstrassCurve) =
      Polynomial.eval (L.weierstrassP z)
        (WeierstrassCurve.Φ L.weierstrassCurve 2) := by
  have hD := discriminantNeZero L
  have h1 := L.equation_weierstrassP hz
  have hderiv := derivWeierstrassP_ne_zero_of_two_mul_notMem hz h2z
  have hy : L.derivWeierstrassP z / 2 ≠
      L.weierstrassCurve.toAffine.negY (L.weierstrassP z) (L.derivWeierstrassP z / 2) := by
    rw [show L.weierstrassCurve.toAffine.negY (L.weierstrassP z) (L.derivWeierstrassP z / 2)
        = -(L.derivWeierstrassP z / 2) by
      simp [WeierstrassCurve.Affine.negY]]
    intro h
    exact hderiv (by linear_combination h)
  have h := L.toPoint_add hD z z
  rw [show z + z = 2 * z by ring, L.toPoint_of_notMem hD h2z,
    L.toPoint_of_notMem hD hz, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy] at h
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at h
  have hx := h.1
  have hchord := WeierstrassCurve.Affine.addX_self_mul_Ψ₂Sq
    (W := L.weierstrassCurve.toAffine) h1 hy
  rw [← hx] at hchord
  exact hchord

end ModularCurve.TateXComplex

/-
Iterating the archimedean weight operators on the cut.

Two rows, one development. The archimedean lowering and raising operators

`lower x = archDerivAt w .H x - I • (archDerivAt w .E x + archDerivAt w .Fm x)`,
`raise x = archDerivAt w .H x + I • (archDerivAt w .E x + archDerivAt w .Fm x)`

at a real infinite place `w` move a cut vector along the archimedean weight: every iterate stays in the
constituent `V` and in the level-invariant part, the archimedean weight at `w` drops (resp. rises) by
`2` per iteration, and the weights at the other places are unchanged. The second row states the same for
a constituent whose archimedean cut is presented by a character family (`ArchTypeFamily.ofChar`), where
the family of characters must be shifted with the iterate; the first states it for a vector whose
weights are given by `HasArchCharacterAt₀` hypotheses.

* `AutomorphicForm.CuspidalConstituent.exists_iterate_lower_mem_cut_and_iterate_raise_mem_cut_of_hasArchCharacterAt` — 1,416 pin `S_` lines.
* `AutomorphicForm.CuspidalConstituent.iterate_lower_mem_cut_ofChar_and_iterate_raise_mem_cut_ofChar` — 929 pin `S_` lines.

The two pin files are one development: 77 of their declarations are proved in both, and the second
row's proof is the first's with the character bookkeeping pushed into `ArchTypeFamily.ofChar`. The
module therefore writes the shared engine once and the two statements on top of it.

## The engine

The engine is the archimedean one-parameter flow at the real place `w` and its calculus:

* the matrix curve `t ↦ c * diag(e^t, e^{-t}) · c'` through `1` and its tangent, together with the
  derivative of a translate `y ↦ α (archRealLiftAt hw (c t) * y)` of a tensor factorized test function
  along it (`hasDerivAt_lift_curve`, `leftDeriv_eq`);
* the twist of that curve by a row-isometry `k` at `w` (`twistedCurve`, `hasDerivAt_twistedCurve`) and
  the covariance of the flow against `rowIsometryInclAt₀` (`archFlowAt_mul_rowIsometryInclAt₀`);
* the two real `2 × 2` matrices `realRowIsometry k` and its inverse in the `a, b` chart
  (`realRowIsometry_coe`, `realRowIsometry_inv_coe`) and the weight-character arithmetic
  (`archWeightOneAt_mk`, `archWeightCharAt_coe`, `weight_shift`);
* the weight-`s` combination `flowWeight s α = ∂_H α + s (∂_E α + ∂_Fm α)` of left flow derivatives, its
  transformation law against a left row-isometry at `w` (`flowWeight_left_at`) and its plain
  left/right laws away from `w` (`flowWeight_left_law`, `flowWeight_right_law`);
* the one-step lemma `step`: if `y` sits in the constituent, at level `N`, in the cut of a family
  refined at the real places by a character `χ`, then `∂_H y + s (∂_E y + ∂_Fm y)` sits in the
  constituent, at level `N`, in the cut of the refined family for `χ'`, and its weights at the real
  places are `χ'`. The proof recovers `y` as a right convolution (`exists_eq_rightConv_of_mem_cut`),
  differentiates the convolution kernel along the flow, and re-enters the cut: at `w` through
  `flowWeight_left_at`, at the other real places through `flowWeight_left_law`, and at the complex
  places through the finite-dimensionality of a span of right translates
  (`left_piece_mem_archTypeSubmodule`, `right_piece_mem_archDualTypeSubmodule`).

The lifting lemmas of the pin's `g5` layer (`g5Theta`, `g5single`, `g5AddHom`, `g5Lin`, the matrix
multipliers and the curve `g5Curve`) are the port's `IsFactorizableTestFn.lift*` layer, imported here
rather than restated.

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_iterate_lower_mem_cut_and_iterate_raise_mem_cut_of_hasArchCharacterAt.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalConstituent_iterate_lower_mem_cut_ofChar_and_iterate_raise_mem_cut_ofChar.lean>

spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_iterate_lower_mem_cut_and_iterate_raise_mem_cut_of_hasArchCharacterAt.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_iterate_lower_mem_cut_and_iterate_raise_mem_cut_of_hasArchCharacterAt.lean
spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_iterate_lower_mem_cut_ofChar_and_iterate_raise_mem_cut_ofChar.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_iterate_lower_mem_cut_ofChar_and_iterate_raise_mem_cut_ofChar.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.ArchApproximation
public import FLTForHuman.AutomorphicForm.Adelic.ArchDerivCasimir
public import FLTForHuman.AutomorphicForm.Adelic.ArchDerivRightConv
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentCutFiniteness
public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.RightConvolution
public import FLTForHuman.AutomorphicForm.Adelic.TestFnTop

@[expose] public section

set_option autoImplicit false
-- the rows' statements bind `letI`/instances for the adelic measures
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory Matrix AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open NumberField.AdelicHaar NumberField.TateGlobal AutomorphicForm.CuspidalConstituent
open scoped Classical ENNReal NNReal BigOperators ComplexConjugate InnerProductSpace

attribute [local instance] NumberField.AdelicHaar.glBorel NumberField.AdelicHaar.borelSpace_glBorel

namespace AutomorphicForm.CuspidalConstituent.ArchFlow

open NumberField.InfinitePlace.Completion (ringEquivRealOfIsReal isometryEquivRealOfIsReal)
open AutomorphicForm.IsFactorizableTestFn (ArchEntry liftCurve liftDir liftLD liftCD
  lift_leftDeriv_eq lift_factor_lift_mul lift_archFlowAt_eq_lift lift_curve_det
  lift_hasDerivAt_curve_neg)


/-! ### The derivative of a translate along the archimedean flow -/

/-- The derivative at `0` of a translate `y ↦ α (archRealLiftAt hw (c t) * y)` of a tensor factorized
test function along a curve `c` through `1` in the archimedean chart. -/
private theorem hasDerivAt_lift_curve {K : Type} [Field K] [NumberField K] {w : InfinitePlace K}
    (hw : w.IsReal) {α : AdelicGL2 (𝓞 K) K → ℂ}
    {fa : GL (Fin 2) (InfiniteAdeleRing K) → ℂ}
    {ff : GL (Fin 2) (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) → ℂ}
    {Φ : IsFactorizableTestFn.liftEntry K → ℂ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hfa : ∀ z, fa z = Φ (archEntries K z))
    (hα : ∀ g, α g = fa (glArch (𝓞 K) K g) * ff (glFin (𝓞 K) K g))
    {c : ℝ → ArchEntry} {c' : ArchEntry} (hc : HasDerivAt c c' 0)
    (hdet : ∀ t, (Matrix.of (c t)).det ≠ 0) (y : AdelicGL2 (𝓞 K) K) :
    HasDerivAt (fun t : ℝ => α (archRealLiftAt hw (c t) * y))
      ((fderiv ℝ Φ (liftCD w y + liftLD hw y (c 0))) (liftLD hw y c') *
        ff (glFin (𝓞 K) K y)) 0 := by
  have hfun : (fun t : ℝ => α (archRealLiftAt hw (c t) * y)) =
      fun t => Φ (liftCD w y + liftLD hw y (c t)) * ff (glFin (𝓞 K) K y) := by
    funext t
    rw [lift_factor_lift_mul hw hfa hα (hdet t) y]
    rfl
  rw [hfun]
  have hinner : HasDerivAt (fun t : ℝ => liftCD w y + liftLD hw y (c t)) (liftLD hw y c') 0 :=
    ((liftLD hw y).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc).const_add _
  have hdiff : DifferentiableAt ℝ Φ (liftCD w y + liftLD hw y (c 0)) :=
    (hΦ.differentiable (by simp)).differentiableAt
  exact (hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hinner).mul_const _

/-- The left flow derivative of a tensor factorized test function, in the chart: the derivative of `Φ`
at `liftCD` in the direction `liftDir`. -/
private theorem leftDeriv_eq {K : Type} [Field K] [NumberField K] {w : InfinitePlace K}
    (hw : w.IsReal) {α : AdelicGL2 (𝓞 K) K → ℂ}
    {fa : GL (Fin 2) (InfiniteAdeleRing K) → ℂ}
    {ff : GL (Fin 2) (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) → ℂ}
    {Φ : IsFactorizableTestFn.liftEntry K → ℂ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hfa : ∀ z, fa z = Φ (archEntries K z))
    (hα : ∀ g, α g = fa (glArch (𝓞 K) K g) * ff (glFin (𝓞 K) K g)) (d : ArchDir)
    (y : AdelicGL2 (𝓞 K) K) :
    deriv (fun t : ℝ => α (archFlowAt hw d (-t) * y)) 0 =
      (fderiv ℝ Φ (liftCD w y + liftLD hw y (Matrix.of.symm 1))) (liftLD hw y (liftDir d)) *
        ff (glFin (𝓞 K) K y) := by
  have h := hasDerivAt_lift_curve hw hΦ hfa hα (lift_hasDerivAt_curve_neg d)
    (fun t => lift_curve_det d (-t)) y
  have hfun : (fun t : ℝ => α (archFlowAt hw d (-t) * y)) =
      fun t => α (archRealLiftAt hw (liftCurve d (-t)) * y) := by
    funext t; rw [lift_archFlowAt_eq_lift]
  have h0 : liftCurve d (-0) = Matrix.of.symm 1 := by
    rw [neg_zero, liftCurve, archFlowMatrix_zero]
    simp
  rw [hfun, h.deriv, h0]

/-! ### The twist of the flow by a row-isometry -/

/-- The image of a row-isometry `k` at `w` in `GL₂(ℝ)` under the identification `w.Completion ≃+* ℝ`. -/
private noncomputable def realRowIsometry {K : Type} [Field K] [NumberField K] {w : InfinitePlace K}
    (hw : w.IsReal) (k : rowIsometrySubgroup₀ w.Completion) : GL (Fin 2) ℝ :=
  glEquivOfRingEquiv (ringEquivRealOfIsReal hw) (k : GL (Fin 2) w.Completion)

private theorem realRowIsometry_mem {K : Type} [Field K] [NumberField K] {w : InfinitePlace K}
    (hw : w.IsReal) (k : rowIsometrySubgroup₀ w.Completion) :
    realRowIsometry hw k ∈ rowIsometrySubgroup₀ ℝ :=
  (rowIsometrySubgroup₀Map (ringEquivRealOfIsReal hw) (norm_ringEquivRealOfIsReal hw) k).2

private theorem glEquivOfRingEquiv_symm {K L : Type*} [NormedField K] [NormedField L]
    (e : K ≃+* L) : (glEquivOfRingEquiv e).symm = glEquivOfRingEquiv e.symm := by
  refine MulEquiv.ext fun k => Units.ext (Matrix.ext fun i j => ?_)
  rw [glEquivOfRingEquiv_apply_entry]
  rfl

private theorem rowIsometryInclAt₀_eq_archRealGLAt {K : Type} [Field K] [NumberField K]
    {w : InfinitePlace K} (hw : w.IsReal) (k : rowIsometrySubgroup₀ w.Completion) :
    rowIsometryInclAt₀ K w k = archRealGLAt hw (realRowIsometry hw k) := by
  have h : archRealGLAt hw (realRowIsometry hw k) = rowIsometryInclAt₀ K w k := by
    rw [rowIsometryInclAt₀_apply]
    show adelicArchGLInclAt K w ((glEquivOfRingEquiv (ringEquivRealOfIsReal hw).symm)
      (realRowIsometry hw k)) = _
    unfold realRowIsometry
    rw [show (glEquivOfRingEquiv (ringEquivRealOfIsReal hw).symm)
        = (glEquivOfRingEquiv (ringEquivRealOfIsReal hw)).symm from
      glEquivOfRingEquiv_symm (ringEquivRealOfIsReal hw)]
    rw [MulEquiv.symm_apply_apply]
  exact h.symm

private theorem archWeightOneAt_eq {K : Type} [Field K] [NumberField K] {w : InfinitePlace K}
    (hw : w.IsReal) (k : rowIsometrySubgroup₀ w.Completion) :
    ((archWeightOneAt hw k : ℂˣ) : ℂ) =
      ⟨((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0,
        ((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1⟩ :=
  rfl

/-- The flow conjugated by a row-isometry: `t ↦ k⁻¹ diag(e^{-t}, e^t) k` in the archimedean chart. -/
private noncomputable def twistedCurve {K : Type} [Field K] [NumberField K] {w : InfinitePlace K}
    (hw : w.IsReal) (k : rowIsometrySubgroup₀ w.Completion) (d : ArchDir) (t : ℝ) : ArchEntry :=
  Matrix.of.symm (((realRowIsometry hw k)⁻¹ : GL (Fin 2) ℝ) *
    (archFlowMatrix d (-t) : Matrix (Fin 2) (Fin 2) ℝ) *
    ((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))

private theorem twistedCurve_det {K : Type} [Field K] [NumberField K] {w : InfinitePlace K}
    (hw : w.IsReal) (k : rowIsometrySubgroup₀ w.Completion) (d : ArchDir) (t : ℝ) :
    (Matrix.of (twistedCurve hw k d t)).det ≠ 0 := by
  rw [twistedCurve, Equiv.apply_symm_apply, Matrix.det_mul, Matrix.det_mul]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact ((Matrix.isUnit_iff_isUnit_det _).1 ((realRowIsometry hw k)⁻¹).isUnit).ne_zero
  · exact ((Matrix.isUnit_iff_isUnit_det _).1 (archFlowMatrix d (-t)).isUnit).ne_zero
  · exact ((Matrix.isUnit_iff_isUnit_det _).1 (realRowIsometry hw k).isUnit).ne_zero

private theorem twistedCurve_zero {K : Type} [Field K] [NumberField K] {w : InfinitePlace K}
    (hw : w.IsReal) (k : rowIsometrySubgroup₀ w.Completion) (d : ArchDir) :
    twistedCurve hw k d 0 = Matrix.of.symm 1 := by
  rw [twistedCurve, neg_zero, archFlowMatrix_zero]
  simp

/-- Conjugation of the archimedean chart by a fixed `2 × 2` matrix on the left and on the right. -/
private noncomputable def conjCLM (A B : Matrix (Fin 2) (Fin 2) ℝ) : ArchEntry →L[ℝ] ArchEntry :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e => Matrix.of.symm (A * Matrix.of e * B)
      map_add' := fun e e' => by
        show Matrix.of.symm (A * (Matrix.of e + Matrix.of e') * B) =
          Matrix.of.symm (A * Matrix.of e * B) + Matrix.of.symm (A * Matrix.of e' * B)
        rw [Matrix.mul_add, Matrix.add_mul]; rfl
      map_smul' := fun c e => by
        show Matrix.of.symm (A * (c • Matrix.of e) * B) = c • Matrix.of.symm (A * Matrix.of e * B)
        rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }

private theorem conjCLM_apply (A B : Matrix (Fin 2) (Fin 2) ℝ) (e : ArchEntry) :
    conjCLM A B e = Matrix.of.symm (A * Matrix.of e * B) := rfl

private theorem hasDerivAt_twistedCurve {K : Type} [Field K] [NumberField K] {w : InfinitePlace K}
    (hw : w.IsReal) (k : rowIsometrySubgroup₀ w.Completion) (d : ArchDir) :
    HasDerivAt (twistedCurve hw k d)
      (Matrix.of.symm (-(((realRowIsometry hw k)⁻¹ : GL (Fin 2) ℝ) *
        (archDirMatrix d : Matrix (Fin 2) (Fin 2) ℝ) *
        ((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)))) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => Matrix.of.symm ((archFlowMatrix d (-t) : Matrix (Fin 2) (Fin 2) ℝ)))
      (Matrix.of.symm (-archDirMatrix d)) 0 := by
    have h := hasDerivAt_of_symm_mul_archFlowMatrix (Matrix.of.symm (1 : Matrix (Fin 2) (Fin 2) ℝ)) d
    simp only [Equiv.apply_symm_apply, one_mul] at h
    rw [← neg_zero] at h
    have h' := h.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    convert h' using 1 <;> first | rfl | (rw [neg_one_smul]; rfl)
  have h2 := (conjCLM (((realRowIsometry hw k)⁻¹ : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ)
    ((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) h1
  have hfun : twistedCurve hw k d = (conjCLM (((realRowIsometry hw k)⁻¹ : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) ((realRowIsometry hw k : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ)) ∘ fun t : ℝ =>
        Matrix.of.symm ((archFlowMatrix d (-t) : Matrix (Fin 2) (Fin 2) ℝ)) := by
    funext t
    rfl
  rw [hfun]
  convert h2 using 1
  first | rfl | rw [conjCLM_apply, Equiv.apply_symm_apply, Matrix.mul_neg, Matrix.neg_mul]

/-- The flow at `w` commutes with the row-isometry `k` up to the twisted curve: the covariance of the
one-parameter flow against left multiplication by `rowIsometryInclAt₀`. -/
private theorem archFlowAt_mul_rowIsometryInclAt₀ {K : Type} [Field K] [NumberField K]
    {w : InfinitePlace K} (hw : w.IsReal) (k : rowIsometrySubgroup₀ w.Completion) (d : ArchDir)
    (t : ℝ) :
    (archFlowAt hw d (-t) : AdelicGL2 (𝓞 K) K) * rowIsometryInclAt₀ K w k =
      rowIsometryInclAt₀ K w k * archRealLiftAt hw (twistedCurve hw k d t) := by
  rw [rowIsometryInclAt₀_eq_archRealGLAt hw k, archRealLiftAt_of_det_ne_zero hw (twistedCurve_det hw k d t),
    archFlowAt, ← map_mul, ← map_mul]
  congr 1
  have hmk : Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of (twistedCurve hw k d t))
      (twistedCurve_det hw k d t) = (realRowIsometry hw k)⁻¹ * archFlowMatrix d (-t) * realRowIsometry hw k := by
    apply Units.ext
    show Matrix.of (twistedCurve hw k d t) = _
    rw [twistedCurve, Equiv.apply_symm_apply, Units.val_mul, Units.val_mul]
  rw [hmk, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

/-! ### The `a, b` chart of a row-isometry and the weight-character arithmetic -/

/-- The tangent at `0` of the twisted curve. -/
private noncomputable def twistedDir {K : Type} [Field K] [NumberField K] {w : InfinitePlace K}
    (hw : w.IsReal) (k : rowIsometrySubgroup₀ w.Completion) (d : ArchDir) : ArchEntry :=
  Matrix.of.symm (-(((realRowIsometry hw k)⁻¹ : GL (Fin 2) ℝ) *
    (archDirMatrix d : Matrix (Fin 2) (Fin 2) ℝ) *
    ((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)))

private theorem liftDir_eq (d : ArchDir) : liftDir d = Matrix.of.symm (-archDirMatrix d) := by
  rw [liftDir]
  simp only [Equiv.apply_symm_apply, one_mul, neg_smul, one_smul]
  rfl

private theorem realRowIsometry_coe {K : Type} [Field K] [NumberField K] {w : InfinitePlace K}
    (hw : w.IsReal) (k : rowIsometrySubgroup₀ w.Completion) :
    ((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0,
        ((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1;
        -((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1,
        ((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0] := by
  obtain ⟨h10, h11, -⟩ := entries_of_mem_rowIsometrySubgroup₀ (realRowIsometry_mem hw k)
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact h10 | exact h11

private theorem realRowIsometry_inv_coe {K : Type} [Field K] [NumberField K] {w : InfinitePlace K}
    (hw : w.IsReal) (k : rowIsometrySubgroup₀ w.Completion) :
    (((realRowIsometry hw k)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0,
        -((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1;
        ((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1,
        ((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0] := by
  obtain ⟨-, -, hab⟩ := entries_of_mem_rowIsometrySubgroup₀ (realRowIsometry_mem hw k)
  rw [Matrix.coe_units_inv]
  refine Matrix.inv_eq_left_inv ?_
  conv_lhs => rw [realRowIsometry_coe hw k]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hab]

private theorem twistedDir_eq {K : Type} [Field K] [NumberField K] {w : InfinitePlace K}
    (hw : w.IsReal) (k : rowIsometrySubgroup₀ w.Completion) :
    twistedDir hw k .H = ((((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ^ 2 -
          (((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1) ^ 2) • liftDir .H +
        (2 * (((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) *
          (((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1)) •
          (liftDir .E + liftDir .Fm) ∧
      twistedDir hw k .E = (-((((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) *
          (((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1))) • liftDir .H +
        ((((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ^ 2) • liftDir .E +
          (-((((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1) ^ 2)) • liftDir .Fm ∧
      twistedDir hw k .Fm = (-((((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) *
          (((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1))) • liftDir .H +
        (-((((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1) ^ 2)) • liftDir .E +
          ((((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ^ 2) • liftDir .Fm := by
  set a := ((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 with ha
  set b := ((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 with hb
  have hk : ((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![a, b; -b, a] :=
    realRowIsometry_coe hw k
  have hki : (((realRowIsometry hw k)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![a, -b; b, a] :=
    realRowIsometry_inv_coe hw k
  simp only [twistedDir, liftDir_eq, hki, hk]
  refine ⟨?_, ?_, ?_⟩ <;>
  · funext i j
    fin_cases i <;> fin_cases j <;>
      simp [archDirMatrix] <;> ring

private theorem archWeightOneAt_mk {K : Type} [Field K] [NumberField K] {w : InfinitePlace K}
    (hw : w.IsReal) (k : rowIsometrySubgroup₀ w.Completion) :
    ((archWeightOneAt hw k : ℂˣ) : ℂ) =
      (((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) +
        (((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ) * Complex.I := by
  rw [archWeightOneAt_eq, Complex.mk_eq_add_mul_I]

private theorem archWeightOneAt_normSq {K : Type} [Field K] [NumberField K] {w : InfinitePlace K}
    (hw : w.IsReal) (k : rowIsometrySubgroup₀ w.Completion) :
    (((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ^ 2 +
        (((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1) ^ 2 = 1 :=
  (entries_of_mem_rowIsometrySubgroup₀ (realRowIsometry_mem hw k)).2.2

private theorem archWeightCharAt_coe {K : Type} [Field K] [NumberField K] {w : InfinitePlace K}
    (hw : w.IsReal) (m : ℤ) (k : rowIsometrySubgroup₀ w.Completion) :
    ((archWeightCharAt hw m k : ℂˣ) : ℂ) = ((archWeightOneAt hw k : ℂˣ) : ℂ) ^ m := by
  show (((zpowGroupHom m) (archWeightOneAt hw k) : ℂˣ) : ℂ) = _
  rw [zpowGroupHom_apply, Units.val_zpow_eq_zpow_val]

/-! ### The weight-`s` operator and its transformation law -/

section LeftLaw

open AutomorphicForm.LeftCasimirReal (Ld)

variable {K : Type} [Field K] [NumberField K] {w : InfinitePlace K}

/-- The weight-`s` combination of the left flow derivatives: `∂_H α + s (∂_E α + ∂_Fm α)`. At
`s = -I` it is the lowering operator, at `s = I` the raising operator. -/
private noncomputable def flowWeight (hw : w.IsReal) (s : ℂ) (α : AdelicGL2 (𝓞 K) K → ℂ) :
    AdelicGL2 (𝓞 K) K → ℂ :=
  fun y => Ld hw .H α y + s * (Ld hw .E α y + Ld hw .Fm α y)

/-- The transformation law of `flowWeight s` under a left row-isometry at the place `w`: the
character value at `k⁻¹` times the `a² - b² - 2abs` factor coming from the conjugation of the flow. -/
private theorem flowWeight_left_at (hw : w.IsReal) {α : AdelicGL2 (𝓞 K) K → ℂ}
    {fa : GL (Fin 2) (InfiniteAdeleRing K) → ℂ}
    {ff : GL (Fin 2) (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) → ℂ}
    {Φ : IsFactorizableTestFn.liftEntry K → ℂ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hfa : ∀ z, fa z = Φ (archEntries K z))
    (hα : ∀ g, α g = fa (glArch (𝓞 K) K g) * ff (glFin (𝓞 K) K g))
    {cχ : rowIsometrySubgroup₀ w.Completion → ℂ}
    (hαL : ∀ (k : rowIsometrySubgroup₀ w.Completion) (z : AdelicGL2 (𝓞 K) K),
      α (rowIsometryInclAt₀ K w k * z) = cχ k * α z)
    {s : ℂ} (hs : s ^ 2 = -1) (k : rowIsometrySubgroup₀ w.Completion) (y : AdelicGL2 (𝓞 K) K) :
    flowWeight hw s α (rowIsometryInclAt₀ K w k * y) =
      cχ k * (((((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) ^ 2 -
          (((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ) ^ 2) -
        2 * (((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) *
          (((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ) * s) *
        flowWeight hw s α y := by
  set a := ((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 with ha
  set b := ((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 with hb
  set q : IsFactorizableTestFn.liftEntry K := liftCD w y + liftLD hw y (Matrix.of.symm 1) with hq
  set Λ : ArchEntry → ℂ := fun e => (fderiv ℝ Φ q) (liftLD hw y e) * ff (glFin (𝓞 K) K y) with hΛ
  have hΛ_add : ∀ e e', Λ (e + e') = Λ e + Λ e' := fun e e' => by
    simp only [hΛ, map_add, add_mul]
  have hΛ_smul : ∀ (r : ℝ) e, Λ (r • e) = (r : ℂ) * Λ e := fun r e => by
    simp only [hΛ, map_smul, Complex.real_smul, mul_assoc]
  have hL : ∀ d, Ld hw d α y = Λ (liftDir d) := fun d => by
    show deriv (fun t : ℝ => α (archFlowAt hw d (-t) * y)) 0 = _
    exact leftDeriv_eq hw hΦ hfa hα d y
  have hT : ∀ d, Ld hw d α (rowIsometryInclAt₀ K w k * y) = cχ k * Λ (twistedDir hw k d) := by
    intro d
    have hfun : (fun t : ℝ => α (archFlowAt hw d (-t) * (rowIsometryInclAt₀ K w k * y))) =
        fun t => cχ k * α (archRealLiftAt hw (twistedCurve hw k d t) * y) := by
      funext t
      rw [← mul_assoc, archFlowAt_mul_rowIsometryInclAt₀, mul_assoc, hαL]
    have hd := ((hasDerivAt_lift_curve hw hΦ hfa hα (hasDerivAt_twistedCurve hw k d)
      (twistedCurve_det hw k d) y).const_mul (cχ k)).deriv
    show deriv (fun t : ℝ => α (archFlowAt hw d (-t) * (rowIsometryInclAt₀ K w k * y))) 0 = _
    rw [hfun, hd, twistedCurve_zero]
    rfl
  obtain ⟨eH, eE, eF⟩ := twistedDir_eq hw k
  have hβ1 : flowWeight hw s α (rowIsometryInclAt₀ K w k * y) =
      cχ k * Λ (twistedDir hw k .H) +
        s * (cχ k * Λ (twistedDir hw k .E) + cχ k * Λ (twistedDir hw k .Fm)) := by
    simp only [flowWeight, hT]
  have hβ0 : flowWeight hw s α y = Λ (liftDir .H) + s * (Λ (liftDir .E) + Λ (liftDir .Fm)) := by
    simp only [flowWeight, hL]
  rw [hβ1, hβ0, eH, eE, eF]
  simp only [hΛ_add, hΛ_smul]
  push_cast
  linear_combination (cχ k * 2 * (a : ℂ) * (b : ℂ) * (Λ (liftDir .E) + Λ (liftDir .Fm))) * hs

end LeftLaw

section StepLaws

open AutomorphicForm.LeftCasimirReal (Ld)

variable {K : Type} [Field K] [NumberField K] {w : InfinitePlace K} (hw : w.IsReal)

/-- The left flow derivative `Ld` is multiplicative under a right translate with a scalar factor. -/
private theorem Ld_right_law {γ : AdelicGL2 (𝓞 K) K → ℂ} {g₀ : AdelicGL2 (𝓞 K) K} {cc : ℂ}
    (h : ∀ g, γ (g * g₀) = cc * γ g) (d : ArchDir) (g : AdelicGL2 (𝓞 K) K) :
    Ld hw d γ (g * g₀) = cc * Ld hw d γ g := by
  show deriv (fun t : ℝ => γ (archFlowAt hw d (-t) * (g * g₀))) 0 =
    cc * deriv (fun t : ℝ => γ (archFlowAt hw d (-t) * g)) 0
  have hfun : (fun t : ℝ => γ (archFlowAt hw d (-t) * (g * g₀))) =
      fun t => cc * γ (archFlowAt hw d (-t) * g) := by
    funext t; rw [← mul_assoc, h]
  rw [hfun]
  exact deriv_const_mul_field cc

/-- The left flow derivative `Ld` is multiplicative under a left translate commuting with the flow. -/
private theorem Ld_left_law {γ : AdelicGL2 (𝓞 K) K → ℂ} {g₀ : AdelicGL2 (𝓞 K) K} {cc : ℂ}
    (hcomm : ∀ (d : ArchDir) (t : ℝ), archFlowAt hw d t * g₀ = g₀ * archFlowAt hw d t)
    (h : ∀ z, γ (g₀ * z) = cc * γ z) (d : ArchDir) (y : AdelicGL2 (𝓞 K) K) :
    Ld hw d γ (g₀ * y) = cc * Ld hw d γ y := by
  show deriv (fun t : ℝ => γ (archFlowAt hw d (-t) * (g₀ * y))) 0 =
    cc * deriv (fun t : ℝ => γ (archFlowAt hw d (-t) * y)) 0
  have hfun : (fun t : ℝ => γ (archFlowAt hw d (-t) * (g₀ * y))) =
      fun t => cc * γ (archFlowAt hw d (-t) * y) := by
    funext t; rw [← mul_assoc, hcomm, mul_assoc, h]
  rw [hfun]
  exact deriv_const_mul_field cc

private theorem flowWeight_right_law (s : ℂ) {γ : AdelicGL2 (𝓞 K) K → ℂ} {g₀ : AdelicGL2 (𝓞 K) K}
    {cc : ℂ} (h : ∀ g, γ (g * g₀) = cc * γ g) (g : AdelicGL2 (𝓞 K) K) :
    flowWeight hw s γ (g * g₀) = cc * flowWeight hw s γ g := by
  simp only [flowWeight, Ld_right_law hw h]
  ring

private theorem flowWeight_left_law (s : ℂ) {γ : AdelicGL2 (𝓞 K) K → ℂ} {g₀ : AdelicGL2 (𝓞 K) K}
    {cc : ℂ} (hcomm : ∀ (d : ArchDir) (t : ℝ), archFlowAt hw d t * g₀ = g₀ * archFlowAt hw d t)
    (h : ∀ z, γ (g₀ * z) = cc * γ z) (y : AdelicGL2 (𝓞 K) K) :
    flowWeight hw s γ (g₀ * y) = cc * flowWeight hw s γ y := by
  simp only [flowWeight, Ld_left_law hw hcomm h]
  ring

/-- The flow at `w` commutes with a row-isometry of a *different* place. -/
private theorem archFlowAt_comm_of_ne {v : InfinitePlace K} (hvw : v ≠ w)
    (k : rowIsometrySubgroup₀ v.Completion) (d : ArchDir) (t : ℝ) :
    archFlowAt hw d t * rowIsometryInclAt₀ K v k = rowIsometryInclAt₀ K v k * archFlowAt hw d t := by
  rw [rowIsometryInclAt₀_apply]
  exact ((commute_adelicArchGLInclAt_of_ne K hvw (k : GL (Fin 2) v.Completion) _).eq).symm

/-- The flow at `w` commutes with a finite-level translation. -/
private theorem archFlowAt_comm_of_glArch {k : AdelicGL2 (𝓞 K) K} (hk : glArch (𝓞 K) K k = 1)
    (d : ArchDir) (t : ℝ) : archFlowAt hw d t * k = k * archFlowAt hw d t :=
  archFlowAt_mul_comm_of_glArch_eq_one hw d t hk

/-- The weight character at `w` shifts by `σ` under multiplication by the row-isometry `k⁻¹`, the
factor being the `s`-weighted `a² - b² - 2abs` of the `a, b` chart of `k`. -/
private theorem weight_shift (n σ : ℤ) (s : ℂ)
    (hsσ : (s = -Complex.I ∧ σ = -2) ∨ (s = Complex.I ∧ σ = 2))
    (k : rowIsometrySubgroup₀ w.Completion) :
    ((archWeightCharAt hw (n + σ) k⁻¹ : ℂˣ) : ℂ) =
      ((archWeightCharAt hw n k⁻¹ : ℂˣ) : ℂ) *
        (((((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) ^ 2 -
          (((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ) ^ 2) -
          2 * (((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) *
            (((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ) * s) := by
  set a := ((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 with ha
  set b := ((realRowIsometry hw k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 with hb
  set uu : ℂ := ((archWeightOneAt hw k : ℂˣ) : ℂ) with huu
  have hu : uu = (a : ℂ) + (b : ℂ) * Complex.I := archWeightOneAt_mk hw k
  have hab : a ^ 2 + b ^ 2 = 1 := archWeightOneAt_normSq hw k
  have hinv1 : uu * ((a : ℂ) - (b : ℂ) * Complex.I) = 1 := by
    rw [hu]
    have : ((a : ℂ) + (b : ℂ) * Complex.I) * ((a : ℂ) - (b : ℂ) * Complex.I) =
        (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [this]; exact_mod_cast hab
  have hu0 : uu ≠ 0 := left_ne_zero_of_mul_eq_one hinv1
  have huinv : uu⁻¹ = (a : ℂ) - (b : ℂ) * Complex.I := inv_eq_of_mul_eq_one_right hinv1
  have hval : ((archWeightOneAt hw k⁻¹ : ℂˣ) : ℂ) = uu⁻¹ := by
    rw [map_inv, Units.val_inv_eq_inv_val]
  rw [archWeightCharAt_coe, archWeightCharAt_coe, hval, zpow_add₀ (inv_ne_zero hu0)]
  congr 1
  rcases hsσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [_root_.zpow_neg, _root_.zpow_ofNat, inv_pow, inv_inv, hu]
    ring_nf; rw [Complex.I_sq]; ring
  · rw [_root_.zpow_ofNat, huinv]
    ring_nf; rw [Complex.I_sq]; ring

end StepLaws

/-! ### Finite-dimensionality transport along a right-equivariant family -/

section Engine

open AutomorphicForm.LeftCasimirShared (rT rT_apply rT_mul rT_mem_span_range_rT)

variable {H G : Type*} [Group H] [Group G]

/-- A submodule of functions on `G` stable under the right action of `H` along `ι`. -/
private def RightStable (ι : H →* G) (E : Submodule ℂ (G → ℂ)) : Prop :=
  ∀ k : H, ∀ f ∈ E, rT ι k f ∈ E

/-- A member of a supremum of type submodules lies in a finite-dimensional right-stable submodule. -/
private theorem exists_finiteDimensional_rightStable_of_mem_iSup {ι₀ : Type*} {W : ι₀ → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] [∀ i, FiniteDimensional ℂ (W i)]
    (ι : H →* G) (ρ : ∀ i, Representation ℂ H (W i)) {f : G → ℂ}
    (hf : f ∈ ⨆ i, typeSubmodule ι (ρ i)) :
    ∃ E : Submodule ℂ (G → ℂ), FiniteDimensional ℂ E ∧ RightStable ι E ∧ f ∈ E := by
  have hP : ∀ i, ∀ f ∈ typeSubmodule ι (ρ i),
      ∃ E : Submodule ℂ (G → ℂ), FiniteDimensional ℂ E ∧ RightStable ι E ∧ f ∈ E := by
    intro i f hf
    refine Submodule.span_induction (p := fun f _ =>
      ∃ E : Submodule ℂ (G → ℂ), FiniteDimensional ℂ E ∧ RightStable ι E ∧ f ∈ E) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨T, hT, v, rfl⟩
      refine ⟨LinearMap.range T, inferInstance, fun k g hg => ?_, LinearMap.mem_range_self T v⟩
      obtain ⟨u, rfl⟩ := LinearMap.mem_range.1 hg
      refine LinearMap.mem_range.2 ⟨ρ i k u, funext fun x => ?_⟩
      rw [hT k u x]
      rfl
    · exact ⟨⊥, inferInstance, fun k g hg => by rw [(Submodule.mem_bot ℂ).1 hg]; exact Submodule.zero_mem _,
        Submodule.zero_mem _⟩
    · rintro f g - - ⟨E₁, hE₁, hs₁, hf₁⟩ ⟨E₂, hE₂, hs₂, hg₂⟩
      haveI := hE₁; haveI := hE₂
      refine ⟨E₁ ⊔ E₂, Submodule.finiteDimensional_sup E₁ E₂, fun k u hu => ?_,
        Submodule.add_mem_sup hf₁ hg₂⟩
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 hu
      rw [map_add]
      exact Submodule.add_mem_sup (hs₁ k u₁ hu₁) (hs₂ k u₂ hu₂)
    · rintro c f - ⟨E, hE, hs, hfE⟩
      exact ⟨E, hE, hs, E.smul_mem c hfE⟩
  refine Submodule.iSup_induction _ (motive := fun f =>
    ∃ E : Submodule ℂ (G → ℂ), FiniteDimensional ℂ E ∧ RightStable ι E ∧ f ∈ E) hf hP ?_ ?_
  · exact ⟨⊥, inferInstance, fun k g hg => by rw [(Submodule.mem_bot ℂ).1 hg]; exact Submodule.zero_mem _,
      Submodule.zero_mem _⟩
  · rintro f g ⟨E₁, hE₁, hs₁, hf₁⟩ ⟨E₂, hE₂, hs₂, hg₂⟩
    haveI := hE₁; haveI := hE₂
    refine ⟨E₁ ⊔ E₂, Submodule.finiteDimensional_sup E₁ E₂, fun k u hu => ?_, Submodule.add_mem_sup hf₁ hg₂⟩
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 hu
    rw [map_add]
    exact Submodule.add_mem_sup (hs₁ k u₁ hu₁) (hs₂ k u₂ hu₂)

/-- The span of the right translates of `f` along `ι`. -/
private def rightSpan (ι : H →* G) (f : G → ℂ) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ (Set.range fun k : H => rT ι k f)

private theorem self_mem_rightSpan (ι : H →* G) (f : G → ℂ) : f ∈ rightSpan ι f := by
  refine Submodule.subset_span ⟨1, ?_⟩
  funext x; simp [rT_apply]

private theorem rightSpan_stable (ι : H →* G) (f : G → ℂ) : RightStable ι (rightSpan ι f) := by
  intro k g hg
  refine Submodule.span_induction (p := fun g _ => rT ι k g ∈ rightSpan ι f) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨k', rfl⟩
    rw [rT_mul]
    exact Submodule.subset_span ⟨k * k', rfl⟩
  · show rT ι k 0 ∈ rightSpan ι f
    rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    show rT ι k (a + b) ∈ rightSpan ι f
    rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    show rT ι k (c • a) ∈ rightSpan ι f
    rw [map_smul]; exact Submodule.smul_mem _ c ha

private theorem rightSpan_le_of_stable (ι : H →* G) {f : G → ℂ} {E : Submodule ℂ (G → ℂ)}
    (hs : RightStable ι E) (hf : f ∈ E) : rightSpan ι f ≤ E :=
  Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hs k f hf)

private theorem rightSpan_induction (ι : H →* G) (f : G → ℂ) {p : (G → ℂ) → Prop}
    (hgen : ∀ k : H, p (rT ι k f)) (h0 : p 0) (hadd : ∀ a b, p a → p b → p (a + b))
    (hsmul : ∀ (c : ℂ) a, p a → p (c • a)) {g : G → ℂ} (hg : g ∈ rightSpan ι f) : p g := by
  refine Submodule.span_induction (p := fun g _ => p g) ?_ h0 (fun a b _ _ => hadd a b) (fun c a _ => hsmul c a) hg
  rintro _ ⟨k, rfl⟩; exact hgen k

/-- The right regular representation of `H` on a right-stable submodule. -/
private noncomputable def rightStableRep (ι : H →* G) (E : Submodule ℂ (G → ℂ))
    (hs : RightStable ι E) : Representation ℂ H E :=
  Representation.subrepresentation
    ({ toFun := fun k => rT ι k
       map_one' := by apply LinearMap.ext; intro f; funext x; simp [rT_apply]
       map_mul' := fun a b => by apply LinearMap.ext; intro f; funext x; simp [rT_apply, mul_assoc] } :
      Representation ℂ H (G → ℂ)) E (fun k f hf => hs k f hf)

private theorem rightStableRep_apply (ι : H →* G) (E : Submodule ℂ (G → ℂ)) (hs : RightStable ι E)
    (k : H) (u : E) : ((rightStableRep ι E hs k u : E) : G → ℂ) = rT ι k (u : G → ℂ) := rfl

private theorem mem_typeSubmodule_of_equivariant_of_equiv (ι : H →* G)
    {E E' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
    (σ : Representation ℂ H E) (σ' : Representation ℂ H E') (e : E ≃ₗ[ℂ] E')
    (he : ∀ (k : H) (u : E), e (σ k u) = σ' k (e u))
    (S : E →ₗ[ℂ] (G → ℂ)) (hS : ∀ (k : H) (u : E) (x : G), S (σ k u) x = S u (x * ι k)) (u : E) :
    S u ∈ typeSubmodule ι σ' := by
  have hT : IsRightEquivariant ι σ' (S ∘ₗ e.symm.toLinearMap) := by
    intro k v x
    show S (e.symm (σ' k v)) x = S (e.symm v) (x * ι k)
    have hv : σ' k v = e (σ k (e.symm v)) := by rw [he, LinearEquiv.apply_symm_apply]
    rw [hv, LinearEquiv.symm_apply_apply, hS]
  have hu : S u = (S ∘ₗ e.symm.toLinearMap) (e u) := by
    show S u = S (e.symm (e u)); rw [LinearEquiv.symm_apply_apply]
  rw [hu]
  exact mem_typeSubmodule_of_isRightEquivariant hT (e u)

private def conjRep {E E' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
    (σ : Representation ℂ H E) (e : E ≃ₗ[ℂ] E') : Representation ℂ H E' where
  toFun k := e.toLinearMap ∘ₗ σ k ∘ₗ e.symm.toLinearMap
  map_one' := by
    apply LinearMap.ext; intro v
    simp
  map_mul' a b := by
    apply LinearMap.ext; intro v
    simp

private theorem conjRep_apply {E E' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup E']
    [Module ℂ E'] (σ : Representation ℂ H E) (e : E ≃ₗ[ℂ] E') (k : H) (v : E') :
    conjRep σ e k v = e (σ k (e.symm v)) := rfl

private theorem conjRep_intertwines {E E' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup E']
    [Module ℂ E'] (σ : Representation ℂ H E) (e : E ≃ₗ[ℂ] E') (k : H) (u : E) :
    e (σ k u) = conjRep σ e k (e u) := by
  rw [conjRep_apply, LinearEquiv.symm_apply_apply]

private theorem exists_fin_rep_of_fd (ι : H →* G) {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (σ : Representation ℂ H E) :
    ∃ (n : ℕ) (π : Representation ℂ H (Fin n → ℂ)),
      ∀ (S : E →ₗ[ℂ] (G → ℂ)), (∀ (k : H) (u : E) (x : G), S (σ k u) x = S u (x * ι k)) →
        ∀ u : E, S u ∈ typeSubmodule ι π := by
  let e : E ≃ₗ[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := (Module.finBasis ℂ E).equivFun
  exact ⟨Module.finrank ℂ E, conjRep σ e, fun S hS u =>
    mem_typeSubmodule_of_equivariant_of_equiv ι σ (conjRep σ e) e (conjRep_intertwines σ e) S hS u⟩

private theorem exists_fin_rep_dual_of_fd (ι : H →* G) {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (σ : Representation ℂ H E) :
    ∃ (n : ℕ) (π : Representation ℂ H (Fin n → ℂ)),
      ∀ (S : E →ₗ[ℂ] (G → ℂ)), (∀ (k : H) (u : E) (x : G), S (σ k u) x = S u (x * ι k)) →
        ∀ u : E, S u ∈ typeSubmodule ι π.dual := by
  let e' : Module.Dual ℂ E ≃ₗ[ℂ] (Fin (Module.finrank ℂ (Module.Dual ℂ E)) → ℂ) :=
    (Module.finBasis ℂ (Module.Dual ℂ E)).equivFun
  let π : Representation ℂ H (Fin (Module.finrank ℂ (Module.Dual ℂ E)) → ℂ) := conjRep σ.dual e'
  refine ⟨_, π, fun S hS u => ?_⟩
  let ev : E ≃ₗ[ℂ] Module.Dual ℂ (Module.Dual ℂ E) := Module.evalEquiv ℂ E
  let d : Module.Dual ℂ (Module.Dual ℂ E) ≃ₗ[ℂ]
    Module.Dual ℂ (Fin (Module.finrank ℂ (Module.Dual ℂ E)) → ℂ) := e'.symm.dualMap
  refine mem_typeSubmodule_of_equivariant_of_equiv ι σ π.dual (ev.trans d) (fun k v => ?_) S hS u
  apply LinearMap.ext
  intro x
  simp only [ev, d, π, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply, Module.evalEquiv_apply,
    Module.Dual.eval_apply, Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    conjRep_apply, LinearEquiv.symm_apply_apply, inv_inv]

end Engine

/-! ### Linearity of `flowWeight` in the function -/

section CompLaws

open AutomorphicForm.LeftCasimirReal (Ld)

variable {K : Type} [Field K] [NumberField K] {w : InfinitePlace K} (hw : w.IsReal)

private theorem flowWeight_comp_left (s : ℂ) {g₀ : AdelicGL2 (𝓞 K) K}
    (hcomm : ∀ (d : ArchDir) (t : ℝ), archFlowAt hw d t * g₀ = g₀ * archFlowAt hw d t)
    (γ : AdelicGL2 (𝓞 K) K → ℂ) (y : AdelicGL2 (𝓞 K) K) :
    flowWeight hw s (fun z => γ (g₀ * z)) y = flowWeight hw s γ (g₀ * y) := by
  have hL : ∀ d, Ld hw d (fun z => γ (g₀ * z)) y = Ld hw d γ (g₀ * y) := by
    intro d
    show deriv (fun t : ℝ => γ (g₀ * (archFlowAt hw d (-t) * y))) 0 =
      deriv (fun t : ℝ => γ (archFlowAt hw d (-t) * (g₀ * y))) 0
    congr 1
    funext t
    rw [← mul_assoc, ← hcomm, mul_assoc]
  simp only [flowWeight, hL]

private theorem flowWeight_comp_right (s : ℂ) (g₀ : AdelicGL2 (𝓞 K) K)
    (γ : AdelicGL2 (𝓞 K) K → ℂ) (y : AdelicGL2 (𝓞 K) K) :
    flowWeight hw s (fun z => γ (z * g₀)) y = flowWeight hw s γ (y * g₀) := by
  have hL : ∀ d, Ld hw d (fun z => γ (z * g₀)) y = Ld hw d γ (y * g₀) := by
    intro d
    show deriv (fun t : ℝ => γ (archFlowAt hw d (-t) * y * g₀)) 0 =
      deriv (fun t : ℝ => γ (archFlowAt hw d (-t) * (y * g₀))) 0
    simp only [mul_assoc]
  simp only [flowWeight, hL]

private theorem flowWeight_add (s : ℂ) {γ₁ γ₂ : AdelicGL2 (𝓞 K) K → ℂ} {y : AdelicGL2 (𝓞 K) K}
    (h₁ : ∀ d : ArchDir, DifferentiableAt ℝ (fun t : ℝ => γ₁ (archFlowAt hw d (-t) * y)) 0)
    (h₂ : ∀ d : ArchDir, DifferentiableAt ℝ (fun t : ℝ => γ₂ (archFlowAt hw d (-t) * y)) 0) :
    flowWeight hw s (fun z => γ₁ z + γ₂ z) y = flowWeight hw s γ₁ y + flowWeight hw s γ₂ y := by
  have hL : ∀ d, Ld hw d (fun z => γ₁ z + γ₂ z) y = Ld hw d γ₁ y + Ld hw d γ₂ y := by
    intro d
    show deriv (fun t : ℝ => γ₁ (archFlowAt hw d (-t) * y) + γ₂ (archFlowAt hw d (-t) * y)) 0 = _
    exact deriv_add (h₁ d) (h₂ d)
  simp only [flowWeight, hL]
  ring

private theorem flowWeight_smul (s c : ℂ) (γ : AdelicGL2 (𝓞 K) K → ℂ) (y : AdelicGL2 (𝓞 K) K) :
    flowWeight hw s (fun z => c * γ z) y = c * flowWeight hw s γ y := by
  have hL : ∀ d, Ld hw d (fun z => c * γ z) y = c * Ld hw d γ y := fun d => deriv_const_mul_field c
  simp only [flowWeight, hL]
  ring

end CompLaws

/-! ### The two cut memberships at a complex place -/

section Pieces

open AutomorphicForm.LeftCasimirReal (Ld)
open AutomorphicForm.LeftCasimirShared (rT rT_apply rT_mul)

private theorem differentiableAt_leftFlow {K : Type} [Field K] [NumberField K] {w : InfinitePlace K}
    (hw : w.IsReal) {α : AdelicGL2 (𝓞 K) K → ℂ}
    {fa : GL (Fin 2) (InfiniteAdeleRing K) → ℂ}
    {ff : GL (Fin 2) (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) → ℂ}
    {Φ : IsFactorizableTestFn.liftEntry K → ℂ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hfa : ∀ z, fa z = Φ (archEntries K z))
    (hα : ∀ g, α g = fa (glArch (𝓞 K) K g) * ff (glFin (𝓞 K) K g)) (d : ArchDir)
    (z : AdelicGL2 (𝓞 K) K) :
    DifferentiableAt ℝ (fun t : ℝ => α (archFlowAt hw d (-t) * z)) 0 := by
  have h := hasDerivAt_lift_curve hw hΦ hfa hα (lift_hasDerivAt_curve_neg d)
    (fun t => lift_curve_det d (-t)) z
  have hfun : (fun t : ℝ => α (archFlowAt hw d (-t) * z)) =
      fun t => α (archRealLiftAt hw (liftCurve d (-t)) * z) := by
    funext t; rw [lift_archFlowAt_eq_lift]
  rw [hfun]
  exact h.differentiableAt

/-- At a complex place `v`, the weight-`s` operator sends a vector whose inverse-transform lies in a
supremum of type submodules into a *single* type submodule: the derivative along the flow is taken
over a finite-dimensional space of right translates. -/
private theorem left_piece_mem_archTypeSubmodule {K : Type} [Field K] [NumberField K]
    {w : InfinitePlace K} (hw : w.IsReal) {v : InfinitePlace K} (hvw : v ≠ w)
    {α : AdelicGL2 (𝓞 K) K → ℂ} {fa : GL (Fin 2) (InfiniteAdeleRing K) → ℂ}
    {ff : GL (Fin 2) (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) → ℂ}
    {Φ : IsFactorizableTestFn.liftEntry K → ℂ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hfa : ∀ z, fa z = Φ (archEntries K z))
    (hα : ∀ g, α g = fa (glArch (𝓞 K) K g) * ff (glFin (𝓞 K) K g)) (s : ℂ)
    {c : ℕ} (τ : Fin c → ArchRepAt K v)
    (hmem : (fun x => α x⁻¹) ∈ ⨆ i, archTypeSubmoduleAt K v (τ i)) :
    ∃ (n : ℕ) (π : Representation ℂ (rowIsometrySubgroup₀ v.Completion) (Fin n → ℂ)),
      (fun x => flowWeight hw s α x⁻¹) ∈ archTypeSubmoduleAt K v ⟨n, π⟩ := by
  set h : AdelicGL2 (𝓞 K) K → ℂ := fun x => α x⁻¹ with hh
  obtain ⟨E, hE, hEs, hhE⟩ :=
    exists_finiteDimensional_rightStable_of_mem_iSup (rowIsometryInclAt₀ K v) (fun i => (τ i).ρ)
      (f := h) hmem
  haveI := hE
  haveI hfd : FiniteDimensional ℂ (rightSpan (rowIsometryInclAt₀ K v) h) :=
    Submodule.finiteDimensional_of_le (rightSpan_le_of_stable (rowIsometryInclAt₀ K v) hEs hhE)
  have hdiff : ∀ u ∈ rightSpan (rowIsometryInclAt₀ K v) h, ∀ (d : ArchDir) (y : AdelicGL2 (𝓞 K) K),
      DifferentiableAt ℝ (fun t : ℝ => u (archFlowAt hw d (-t) * y)⁻¹) 0 := by
    intro u hu d y
    refine rightSpan_induction (rowIsometryInclAt₀ K v) h
      (p := fun u => DifferentiableAt ℝ (fun t : ℝ => u (archFlowAt hw d (-t) * y)⁻¹) 0)
      ?_ ?_ ?_ ?_ hu
    · intro k
      have hfun : (fun t : ℝ => rT (rowIsometryInclAt₀ K v) k h (archFlowAt hw d (-t) * y)⁻¹) =
          fun t => α (archFlowAt hw d (-t) * ((rowIsometryInclAt₀ K v) k⁻¹ * y)) := by
        funext t
        show α ((archFlowAt hw d (-t) * y)⁻¹ * (rowIsometryInclAt₀ K v) k)⁻¹ = _
        rw [_root_.mul_inv_rev, inv_inv, ← map_inv, ← mul_assoc, ← archFlowAt_comm_of_ne hw hvw, mul_assoc]
      rw [hfun]
      exact differentiableAt_leftFlow hw hΦ hfa hα d _
    · exact differentiableAt_const (0 : ℂ)
    · intro a b ha hb; exact ha.add hb
    · intro c' a ha; exact ha.const_smul c'
  let Φop : rightSpan (rowIsometryInclAt₀ K v) h →ₗ[ℂ] (AdelicGL2 (𝓞 K) K → ℂ) :=
    { toFun := fun u => fun x => flowWeight hw s (fun z => (u : AdelicGL2 (𝓞 K) K → ℂ) z⁻¹) x⁻¹
      map_add' := fun u₁ u₂ => by
        funext x
        exact flowWeight_add hw s (fun d => hdiff u₁ u₁.2 d x⁻¹) (fun d => hdiff u₂ u₂.2 d x⁻¹)
      map_smul' := fun c' u => by
        funext x
        exact flowWeight_smul hw s c' (fun z => (u : AdelicGL2 (𝓞 K) K → ℂ) z⁻¹) x⁻¹ }
  have hΦeq : ∀ (k : rowIsometrySubgroup₀ v.Completion)
      (u : rightSpan (rowIsometryInclAt₀ K v) h) (x : AdelicGL2 (𝓞 K) K),
      Φop (rightStableRep (rowIsometryInclAt₀ K v) (rightSpan (rowIsometryInclAt₀ K v) h)
        (rightSpan_stable (rowIsometryInclAt₀ K v) h) k u) x = Φop u (x * (rowIsometryInclAt₀ K v) k) := by
    intro k u x
    show flowWeight hw s (fun z => (rT (rowIsometryInclAt₀ K v) k
      (u : AdelicGL2 (𝓞 K) K → ℂ)) z⁻¹) x⁻¹ =
      flowWeight hw s (fun z => (u : AdelicGL2 (𝓞 K) K → ℂ) z⁻¹) (x * (rowIsometryInclAt₀ K v) k)⁻¹
    have hfun : (fun z => (rT (rowIsometryInclAt₀ K v) k (u : AdelicGL2 (𝓞 K) K → ℂ)) z⁻¹) =
        fun z => (fun z => (u : AdelicGL2 (𝓞 K) K → ℂ) z⁻¹) ((rowIsometryInclAt₀ K v) k⁻¹ * z) := by
      funext z
      show (u : AdelicGL2 (𝓞 K) K → ℂ) (z⁻¹ * (rowIsometryInclAt₀ K v) k) =
        (u : AdelicGL2 (𝓞 K) K → ℂ) ((rowIsometryInclAt₀ K v) k⁻¹ * z)⁻¹
      rw [_root_.mul_inv_rev, map_inv, inv_inv]
    rw [hfun]
    refine (flowWeight_comp_left hw s (fun d t => archFlowAt_comm_of_ne hw hvw k⁻¹ d t)
      (fun z => (u : AdelicGL2 (𝓞 K) K → ℂ) z⁻¹) x⁻¹).trans ?_
    rw [_root_.mul_inv_rev, ← map_inv]
  obtain ⟨n, π, hπ⟩ := exists_fin_rep_of_fd (rowIsometryInclAt₀ K v)
    (rightStableRep (rowIsometryInclAt₀ K v) (rightSpan (rowIsometryInclAt₀ K v) h)
      (rightSpan_stable (rowIsometryInclAt₀ K v) h))
  refine ⟨n, π, ?_⟩
  have key := hπ Φop hΦeq ⟨h, self_mem_rightSpan (rowIsometryInclAt₀ K v) h⟩
  have hh' : (fun z => h z⁻¹) = α := by funext z; simp [hh]
  change (fun x => flowWeight hw s (fun z => h z⁻¹) x⁻¹) ∈ typeSubmodule (rowIsometryInclAt₀ K v) π at key
  rw [hh'] at key
  exact key

/-- The dual statement of `left_piece_mem_archTypeSubmodule`: at a complex place `v`, the weight-`s`
operator sends a vector lying in a supremum of dual type submodules into a *single* dual type
submodule. -/
private theorem right_piece_mem_archDualTypeSubmodule {K : Type} [Field K] [NumberField K]
    {w : InfinitePlace K} (hw : w.IsReal) {v : InfinitePlace K}
    {α : AdelicGL2 (𝓞 K) K → ℂ} {fa : GL (Fin 2) (InfiniteAdeleRing K) → ℂ}
    {ff : GL (Fin 2) (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) → ℂ}
    {Φ : IsFactorizableTestFn.liftEntry K → ℂ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hfa : ∀ z, fa z = Φ (archEntries K z))
    (hα : ∀ g, α g = fa (glArch (𝓞 K) K g) * ff (glFin (𝓞 K) K g)) (s : ℂ)
    {c : ℕ} (τ : Fin c → ArchRepAt K v)
    (hmem : α ∈ ⨆ i, archDualTypeSubmoduleAt K v (τ i)) :
    ∃ (n : ℕ) (π : Representation ℂ (rowIsometrySubgroup₀ v.Completion) (Fin n → ℂ)),
      flowWeight hw s α ∈ archDualTypeSubmoduleAt K v ⟨n, π⟩ := by
  obtain ⟨E, hE, hEs, hαE⟩ :=
    exists_finiteDimensional_rightStable_of_mem_iSup (rowIsometryInclAt₀ K v)
      (fun i => (τ i).ρ.dual) (f := α) hmem
  haveI := hE
  haveI hfd : FiniteDimensional ℂ (rightSpan (rowIsometryInclAt₀ K v) α) :=
    Submodule.finiteDimensional_of_le (rightSpan_le_of_stable (rowIsometryInclAt₀ K v) hEs hαE)
  have hdiff : ∀ u ∈ rightSpan (rowIsometryInclAt₀ K v) α, ∀ (d : ArchDir) (y : AdelicGL2 (𝓞 K) K),
      DifferentiableAt ℝ (fun t : ℝ => u (archFlowAt hw d (-t) * y)) 0 := by
    intro u hu d y
    refine rightSpan_induction (rowIsometryInclAt₀ K v) α
      (p := fun u => DifferentiableAt ℝ (fun t : ℝ => u (archFlowAt hw d (-t) * y)) 0) ?_ ?_ ?_ ?_ hu
    · intro k
      have hfun : (fun t : ℝ => rT (rowIsometryInclAt₀ K v) k α (archFlowAt hw d (-t) * y)) =
          fun t => α (archFlowAt hw d (-t) * (y * (rowIsometryInclAt₀ K v) k)) := by
        funext t
        show α (archFlowAt hw d (-t) * y * (rowIsometryInclAt₀ K v) k) = _
        rw [mul_assoc]
      rw [hfun]
      exact differentiableAt_leftFlow hw hΦ hfa hα d _
    · exact differentiableAt_const (0 : ℂ)
    · intro a b ha hb; exact ha.add hb
    · intro c' a ha; exact ha.const_smul c'
  let Φop : rightSpan (rowIsometryInclAt₀ K v) α →ₗ[ℂ] (AdelicGL2 (𝓞 K) K → ℂ) :=
    { toFun := fun u => flowWeight hw s (u : AdelicGL2 (𝓞 K) K → ℂ)
      map_add' := fun u₁ u₂ => by
        funext x
        exact flowWeight_add hw s (fun d => hdiff u₁ u₁.2 d x) (fun d => hdiff u₂ u₂.2 d x)
      map_smul' := fun c' u => by
        funext x
        exact flowWeight_smul hw s c' (u : AdelicGL2 (𝓞 K) K → ℂ) x }
  have hΦeq : ∀ (k : rowIsometrySubgroup₀ v.Completion)
      (u : rightSpan (rowIsometryInclAt₀ K v) α) (x : AdelicGL2 (𝓞 K) K),
      Φop (rightStableRep (rowIsometryInclAt₀ K v) (rightSpan (rowIsometryInclAt₀ K v) α)
        (rightSpan_stable (rowIsometryInclAt₀ K v) α) k u) x = Φop u (x * (rowIsometryInclAt₀ K v) k) := by
    intro k u x
    exact flowWeight_comp_right hw s ((rowIsometryInclAt₀ K v) k)
      (u : AdelicGL2 (𝓞 K) K → ℂ) x
  obtain ⟨n, π, hπ⟩ := exists_fin_rep_dual_of_fd (rowIsometryInclAt₀ K v)
    (rightStableRep (rowIsometryInclAt₀ K v) (rightSpan (rowIsometryInclAt₀ K v) α)
      (rightSpan_stable (rowIsometryInclAt₀ K v) α))
  exact ⟨n, π, hπ Φop hΦeq ⟨α, self_mem_rightSpan (rowIsometryInclAt₀ K v) α⟩⟩

end Pieces

/-! ### Character-refined archimedean type families -/

section Refine

/-- The family `tys` with its real places replaced by the character reps of `χ`. -/
private noncomputable def refineFam {K : Type} [Field K] [NumberField K] (tys : ArchTypeFamily K)
    (χ : ∀ v : InfinitePlace K, rowIsometrySubgroup₀ v.Completion →* ℂˣ) : ArchTypeFamily K :=
  ⟨tys.card, fun v i => if v.IsReal then ArchRepAt.ofChar K (χ v) else tys.rep v i⟩

private theorem mem_archCutSubmodule_refineFam {K : Type} [Field K] [NumberField K]
    {tys : ArchTypeFamily K}
    {χ : ∀ v : InfinitePlace K, rowIsometrySubgroup₀ v.Completion →* ℂˣ}
    {φ : AdelicGL2 (𝓞 K) K → ℂ} (hφ : φ ∈ archCutSubmodule K tys)
    (hχ : ∀ v : InfinitePlace K, v.IsReal → HasArchCharacterAt₀ K v (χ v) φ) :
    φ ∈ archCutSubmodule K (refineFam tys χ) := by
  rw [mem_archCutSubmodule_iff] at hφ ⊢
  intro v
  show φ ∈ ⨆ i : Fin (tys.card v),
    archTypeSubmoduleAt K v (if v.IsReal then ArchRepAt.ofChar K (χ v) else tys.rep v i)
  by_cases hv : v.IsReal
  · simp only [ite_eq_left hv]
    rcases Nat.eq_zero_or_pos (tys.card v) with h0 | hpos
    · have hφ0 : φ = 0 := by
        have h := hφ v
        haveI : IsEmpty (Fin (tys.card v)) := ⟨fun i => absurd i.2 (by omega)⟩
        rwa [iSup_of_empty, Submodule.mem_bot] at h
      rw [hφ0]
      exact Submodule.zero_mem _
    · exact Submodule.mem_iSup_of_mem (⟨0, hpos⟩ : Fin (tys.card v))
        ((mem_archTypeSubmoduleAt_ofChar_iff K v (χ v) φ).mpr (hχ v hv))
  · simp only [ite_eq_right hv]
    exact hφ v

/-- The two character laws of a bi-finite vector in the refined family, at a real place. -/
private theorem laws_of_refineFam {K : Type} [Field K] [NumberField K] {tys : ArchTypeFamily K}
    {χ : ∀ v : InfinitePlace K, rowIsometrySubgroup₀ v.Completion →* ℂˣ}
    {α : AdelicGL2 (𝓞 K) K → ℂ} (h : IsArchBiFinite K (refineFam tys χ) α)
    (v : InfinitePlace K) (hv : v.IsReal) :
    (∀ (k : rowIsometrySubgroup₀ v.Completion) (z : AdelicGL2 (𝓞 K) K),
        α (rowIsometryInclAt₀ K v k * z) = ((χ v k⁻¹ : ℂˣ) : ℂ) * α z) ∧
    (∀ (k : rowIsometrySubgroup₀ v.Completion) (g : AdelicGL2 (𝓞 K) K),
        α (g * rowIsometryInclAt₀ K v k) = ((χ v k⁻¹ : ℂˣ) : ℂ) * α g) := by
  have h1 := (mem_archCutSubmodule_iff K _ _).1 h.1 v
  have h2 := (mem_archDualCutSubmodule_iff K _ _).1 h.2 v
  change (fun x => α x⁻¹) ∈ ⨆ i : Fin (tys.card v),
    archTypeSubmoduleAt K v (if v.IsReal then ArchRepAt.ofChar K (χ v) else tys.rep v i) at h1
  change α ∈ ⨆ i : Fin (tys.card v),
    archDualTypeSubmoduleAt K v (if v.IsReal then ArchRepAt.ofChar K (χ v) else tys.rep v i) at h2
  simp only [ite_eq_left hv] at h1 h2
  have hle1 : (⨆ _ : Fin (tys.card v), archTypeSubmoduleAt K v (ArchRepAt.ofChar K (χ v))) ≤
      archTypeSubmoduleAt K v (ArchRepAt.ofChar K (χ v)) := iSup_le fun _ => le_rfl
  have hle2 : (⨆ _ : Fin (tys.card v), archDualTypeSubmoduleAt K v (ArchRepAt.ofChar K (χ v))) ≤
      archDualTypeSubmoduleAt K v (ArchRepAt.ofChar K (χ v)) := iSup_le fun _ => le_rfl
  exact ⟨(comp_inv_mem_archTypeSubmoduleAt_ofChar_iff K v (χ v) α).mp (hle1 h1),
    (mem_archDualTypeSubmoduleAt_ofChar_iff K v (χ v) α).mp (hle2 h2)⟩

/-- At a complex place the refined family agrees with `tys`. -/
private theorem complex_mem_of_refineFam {K : Type} [Field K] [NumberField K]
    {tys : ArchTypeFamily K}
    {χ : ∀ v : InfinitePlace K, rowIsometrySubgroup₀ v.Completion →* ℂˣ}
    {α : AdelicGL2 (𝓞 K) K → ℂ} (h : IsArchBiFinite K (refineFam tys χ) α)
    (v : InfinitePlace K) (hv : ¬ v.IsReal) :
    (fun x => α x⁻¹) ∈ ⨆ i : Fin (tys.card v), archTypeSubmoduleAt K v (tys.rep v i) ∧
    α ∈ ⨆ i : Fin (tys.card v), archDualTypeSubmoduleAt K v (tys.rep v i) := by
  have h1 := (mem_archCutSubmodule_iff K _ _).1 h.1 v
  have h2 := (mem_archDualCutSubmodule_iff K _ _).1 h.2 v
  change (fun x => α x⁻¹) ∈ ⨆ i : Fin (tys.card v),
    archTypeSubmoduleAt K v (if v.IsReal then ArchRepAt.ofChar K (χ v) else tys.rep v i) at h1
  change α ∈ ⨆ i : Fin (tys.card v),
    archDualTypeSubmoduleAt K v (if v.IsReal then ArchRepAt.ofChar K (χ v) else tys.rep v i) at h2
  simp only [ite_eq_right hv] at h1 h2
  exact ⟨h1, h2⟩

/-- A family carrying the two characters `χa`, `χb` at the real places and the given reps at the
complex places. -/
private noncomputable def mixFam {K : Type} [Field K] [NumberField K]
    (χa χb : ∀ v : InfinitePlace K, rowIsometrySubgroup₀ v.Completion →* ℂˣ)
    (τ₁ τ₂ : ∀ v : InfinitePlace K, ¬ v.IsReal → ArchRepAt K v) : ArchTypeFamily K :=
  ⟨fun _ => 2, fun v => if hv : v.IsReal then ![ArchRepAt.ofChar K (χa v), ArchRepAt.ofChar K (χb v)]
    else ![τ₁ v hv, τ₂ v hv]⟩

end Refine

/-! ### The one-step operator lemma -/

section Step

open AutomorphicForm.LeftCasimirReal (Ld)

/-- **The one-step lemma.** If `y` lies in the constituent `V`, at level `N`, and in the archimedean
cut of the family `tys` refined at the real places by the characters `χ`, and if `χ w` is the weight
character of weight `n`, then `∂_H y + s (∂_E y + ∂_Fm y)` lies in `V`, at level `N`, in the cut of the
refined family for `χ'`, and its weights at the real places are the `χ'`. -/
private theorem step {K : Type} [Field K] [NumberField K] {w : InfinitePlace K} (hw : w.IsReal)
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (tys : ArchTypeFamily K)
    (χ χ' : ∀ v : InfinitePlace K, rowIsometrySubgroup₀ v.Completion →* ℂˣ) (n σ : ℤ) (s : ℂ)
    (hsσ : (s = -Complex.I ∧ σ = -2) ∨ (s = Complex.I ∧ σ = 2))
    (hχw : χ w = archWeightCharAt hw n) (hχ' : ∀ v : InfinitePlace K, v ≠ w → χ' v = χ v)
    (hχ'w : χ' w = archWeightCharAt hw (n + σ))
    (y : AdelicGL2 (𝓞 K) K → ℂ)
    (hy : y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys)
    (hyχ : ∀ v : InfinitePlace K, v.IsReal → HasArchCharacterAt₀ K v (χ v) y) :
    (∃ tys' : ArchTypeFamily K,
      archDerivAt hw .H y + s • (archDerivAt hw .E y + archDerivAt hw .Fm y) ∈
        V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
          (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
          (adelicBox K)) N ⊓ archCutSubmodule K tys') ∧
    ∀ v : InfinitePlace K, v.IsReal →
      HasArchCharacterAt₀ K v (χ' v) (archDerivAt hw .H y + s • (archDerivAt hw .E y + archDerivAt hw .Fm y)) := by
  have hs2 : s ^ 2 = -1 := by
    rcases hsσ with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [neg_sq, Complex.I_sq]
    · exact Complex.I_sq
  have hyR : y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K (refineFam tys χ) :=
    ⟨hy.1, mem_archCutSubmodule_refineFam hy.2 hyχ⟩
  obtain ⟨y', hy', α, hαf, hαb, hαU, hyeq⟩ :=
    exists_eq_rightConv_of_mem_cut K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN
      (refineFam tys χ) y hyR
  have hy'V : y' ∈ V := (Submodule.mem_inf.mp (Submodule.mem_inf.mp hy').1).1
  have hy'c : Continuous y' :=
    AutomorphicForm.CuspidalConstituent.TSMain.continuous_of_mem_cuspKFiniteSubmodule K (hV.1.le hy'V)
  obtain ⟨fa, ff, hfaT, hff, hαeq⟩ := hαf
  obtain ⟨⟨Φ, hΦ, hfa⟩, hsupp⟩ := hfaT
  have hαf' : IsFactorizableTestFn K α := ⟨fa, ff, ⟨⟨Φ, hΦ, hfa⟩, hsupp⟩, hff, hαeq⟩
  have hD : ∀ d, archDerivAt hw d y = rightConv K y' (Ld hw d α) := fun d => by
    rw [hyeq]
    exact ((archDerivAt_rightConv_eq_rightConv_deriv_of_isFactorizableTestFn K hw d).1 y' α hy'c hαf').2
  have hT : ∀ d, ∃ fa' : GL (Fin 2) (InfiniteAdeleRing K) → ℂ, IsArchTestFactor K fa' ∧
      ∀ z, Ld hw d α z = fa' (glArch (𝓞 K) K z) * ff (glFin (𝓞 K) K z) := by
    intro d
    obtain ⟨fa', hfa', heq⟩ :=
      (archDerivAt_rightConv_eq_rightConv_deriv_of_isFactorizableTestFn K hw d).2.1 fa ff ⟨⟨Φ, hΦ, hfa⟩, hsupp⟩
    refine ⟨fa', hfa', fun z => ?_⟩
    have hfun : (fun t : ℝ => α (archFlowAt hw d (-t) * z)) =
        fun t : ℝ => fa (glArch (𝓞 K) K (archFlowAt hw d (-t) * z)) * ff (glFin (𝓞 K) K (archFlowAt hw d (-t) * z)) := by
      funext t; exact hαeq _
    show deriv (fun t : ℝ => α (archFlowAt hw d (-t) * z)) 0 = _
    rw [hfun]
    exact congrFun heq z
  obtain ⟨faH, ⟨⟨ΦH, hΦH, hfaH⟩, hsH⟩, hH⟩ := hT .H
  obtain ⟨faE, ⟨⟨ΦE, hΦE, hfaE⟩, hsE⟩, hE⟩ := hT .E
  obtain ⟨faF, ⟨⟨ΦF, hΦF, hfaF⟩, hsF⟩, hF⟩ := hT .Fm
  have hfac : ∀ d, IsFactorizableTestFn K (Ld hw d α) := fun d =>
    LeftCasimirReal.isFactorizableTestFn_Ld hw hαf' d
  set β : AdelicGL2 (𝓞 K) K → ℂ := flowWeight hw s α with hβ
  have hβeq : ∀ z, β z = (fun x => faH x + s * (faE x + faF x)) (glArch (𝓞 K) K z) * ff (glFin (𝓞 K) K z) := by
    intro z
    show Ld hw .H α z + s * (Ld hw .E α z + Ld hw .Fm α z) = _
    rw [hH, hE, hF]; ring
  have hβf : IsFactorizableTestFn K β := by
    refine ⟨fun x => faH x + s * (faE x + faF x), ff,
      ⟨⟨fun m => ΦH m + s * (ΦE m + ΦF m), ?_, fun x => ?_⟩, ?_⟩, hff, hβeq⟩
    · exact hΦH.add (contDiff_const.mul (hΦE.add hΦF))
    · show faH x + s * (faE x + faF x) = _; rw [hfaH, hfaE, hfaF]
    · exact hsH.add (hsE.add hsF).mul_left
  have hop : archDerivAt hw .H y + s • (archDerivAt hw .E y + archDerivAt hw .Fm y) =
      rightConv K y' β := by
    letI := AdelicHaar.glBorel (Fin 2) (𝓞 K) K
    haveI := AdelicHaar.borelSpace_glBorel (Fin 2) (𝓞 K) K
    haveI := AdelicHaar.isHaarMeasure_adelicGLHaar (Fin 2) (𝓞 K) K
    have hint : ∀ d (g : AdelicGL2 (𝓞 K) K),
        Integrable (fun z => y' (g * z) * Ld hw d α z) (AdelicHaar.adelicGLHaar (Fin 2) (𝓞 K) K) := by
      intro d g
      obtain ⟨hc', hs'⟩ := continuous_and_hasCompactSupport_of_isFactorizableTestFn K _ (hfac d)
      exact ((hy'c.comp (continuous_const.mul continuous_id)).mul hc').integrable_of_hasCompactSupport hs'.mul_left
    funext g
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hD]
    rw [rightConv_apply, rightConv_apply, rightConv_apply, rightConv_apply]
    have hfun : (fun z => y' (g * z) * β z) =
        fun z => y' (g * z) * Ld hw .H α z + s * (y' (g * z) * Ld hw .E α z + y' (g * z) * Ld hw .Fm α z) := by
      funext z
      show y' (g * z) * (Ld hw .H α z + s * (Ld hw .E α z + Ld hw .Fm α z)) = _
      ring
    have hEF : Integrable (fun z => y' (g * z) * Ld hw .E α z + y' (g * z) * Ld hw .Fm α z)
        (AdelicHaar.adelicGLHaar (Fin 2) (𝓞 K) K) := (hint .E g).add (hint .Fm g)
    have hB : Integrable (fun z => s * (y' (g * z) * Ld hw .E α z + y' (g * z) * Ld hw .Fm α z))
        (AdelicHaar.adelicGLHaar (Fin 2) (𝓞 K) K) := hEF.const_mul s
    rw [hfun, integral_add (hint .H g) hB, integral_const_mul, integral_add (hint .E g) (hint .Fm g)]
  have hαL : ∀ (v : InfinitePlace K), v.IsReal → ∀ (k : rowIsometrySubgroup₀ v.Completion) (z : AdelicGL2 (𝓞 K) K),
      α (rowIsometryInclAt₀ K v k * z) = ((χ v k⁻¹ : ℂˣ) : ℂ) * α z :=
    fun v hv => (laws_of_refineFam (h := hαb) v hv).1
  have hαR : ∀ (v : InfinitePlace K), v.IsReal → ∀ (k : rowIsometrySubgroup₀ v.Completion) (g : AdelicGL2 (𝓞 K) K),
      α (g * rowIsometryInclAt₀ K v k) = ((χ v k⁻¹ : ℂˣ) : ℂ) * α g :=
    fun v hv => (laws_of_refineFam (h := hαb) v hv).2
  have hβR : ∀ (v : InfinitePlace K), v.IsReal → ∀ (k : rowIsometrySubgroup₀ v.Completion) (g : AdelicGL2 (𝓞 K) K),
      β (g * rowIsometryInclAt₀ K v k) = ((χ v k⁻¹ : ℂˣ) : ℂ) * β g :=
    fun v hv k g => flowWeight_right_law hw s (hαR v hv k) g
  have hβL : ∀ (v : InfinitePlace K), v.IsReal → ∀ (k : rowIsometrySubgroup₀ v.Completion) (z : AdelicGL2 (𝓞 K) K),
      β (rowIsometryInclAt₀ K v k * z) = ((χ' v k⁻¹ : ℂˣ) : ℂ) * β z := by
    intro v hv k z
    by_cases hvw : v = w
    · subst hvw
      rw [hβ, flowWeight_left_at hw hΦ hfa hαeq (hαL v hv) hs2 k z, hχ'w, hχw, weight_shift hw n σ s hsσ k]
    · rw [hχ' v hvw]
      exact flowWeight_left_law hw s (archFlowAt_comm_of_ne hw hvw k) (hαL v hv k) z
  have hβU : ∀ k ∈ (levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K), ∀ z : AdelicGL2 (𝓞 K) K, β (k * z) = β z := by
    intro k hk z
    have hk1 : glArch (𝓞 K) K k = 1 := (mem_finiteAdelicGL2Subgroup_iff K k).mp (Subgroup.mem_inf.mp hk).2
    have h := flowWeight_left_law hw s (archFlowAt_comm_of_glArch hw hk1) (cc := 1)
      (fun z => by rw [one_mul]; exact (hαU z k hk).1) z
    rwa [one_mul] at h
  have hCL : ∀ (v : InfinitePlace K) (hv : ¬ v.IsReal), ∃ (nn : ℕ) (π : Representation ℂ (rowIsometrySubgroup₀ v.Completion) (Fin nn → ℂ)),
      (fun x => β x⁻¹) ∈ archTypeSubmoduleAt K v ⟨nn, π⟩ := by
    intro v hv
    have hvw : v ≠ w := fun h => hv (h ▸ hw)
    exact left_piece_mem_archTypeSubmodule hw hvw hΦ hfa hαeq s (tys.rep v)
      (complex_mem_of_refineFam hαb v hv).1
  have hCR : ∀ (v : InfinitePlace K) (hv : ¬ v.IsReal), ∃ (nn : ℕ) (π : Representation ℂ (rowIsometrySubgroup₀ v.Completion) (Fin nn → ℂ)),
      β ∈ archDualTypeSubmoduleAt K v ⟨nn, π⟩ := by
    intro v hv
    exact right_piece_mem_archDualTypeSubmodule hw hΦ hfa hαeq s (tys.rep v)
      (complex_mem_of_refineFam hαb v hv).2
  choose n₁ π₁ hπ₁ using hCL
  choose n₂ π₂ hπ₂ using hCR
  let tysβ : ArchTypeFamily K := mixFam χ' χ (fun v hv => ⟨n₁ v hv, π₁ v hv⟩) (fun v hv => ⟨n₂ v hv, π₂ v hv⟩)
  have hβLmem : ∀ (v : InfinitePlace K), v.IsReal →
      (fun x => β x⁻¹) ∈ archTypeSubmoduleAt K v (ArchRepAt.ofChar K (χ' v)) :=
    fun v hv => (comp_inv_mem_archTypeSubmoduleAt_ofChar_iff K v (χ' v) β).mpr (hβL v hv)
  have hβb : IsArchBiFinite K tysβ β := by
    refine ⟨(mem_archCutSubmodule_iff K tysβ _).mpr fun v => ?_,
      (mem_archDualCutSubmodule_iff K tysβ _).mpr fun v => ?_⟩
    · show (fun x => β x⁻¹) ∈ ⨆ i : Fin 2, archTypeSubmoduleAt K v
        ((if hv : v.IsReal then ![ArchRepAt.ofChar K (χ' v), ArchRepAt.ofChar K (χ v)]
          else ![(⟨n₁ v hv, π₁ v hv⟩ : ArchRepAt K v), ⟨n₂ v hv, π₂ v hv⟩]) i)
      by_cases hv : v.IsReal
      · rw [dite_eq_left hv]
        exact Submodule.mem_iSup_of_mem (0 : Fin 2) (by simpa using hβLmem v hv)
      · rw [dite_eq_right hv]
        exact Submodule.mem_iSup_of_mem (0 : Fin 2) (by simpa using hπ₁ v hv)
    · show β ∈ ⨆ i : Fin 2, archDualTypeSubmoduleAt K v
        ((if hv : v.IsReal then ![ArchRepAt.ofChar K (χ' v), ArchRepAt.ofChar K (χ v)]
          else ![(⟨n₁ v hv, π₁ v hv⟩ : ArchRepAt K v), ⟨n₂ v hv, π₂ v hv⟩]) i)
      by_cases hv : v.IsReal
      · rw [dite_eq_left hv]
        exact Submodule.mem_iSup_of_mem (1 : Fin 2)
          (by simpa using (mem_archDualTypeSubmoduleAt_ofChar_iff K v (χ v) β).mpr (hβR v hv))
      · rw [dite_eq_right hv]
        exact Submodule.mem_iSup_of_mem (1 : Fin 2) (by simpa using hπ₂ v hv)
  rw [hop]
  have hmemV : rightConv K y' β ∈ V := hV.1.rightConv_mem β tysβ hβf hβb y' hy'V
  have hlev : rightConv K y' β ∈ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
      (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K)) N := by
    intro g k hk
    rw [rightConv_apply_mul_eq_rightConv_comp_inv_mul_apply]
    have hfun : (fun z => β (k⁻¹ * z)) = β := funext fun z => hβU k⁻¹ (Subgroup.inv_mem _ hk) z
    rw [hfun]
  refine ⟨⟨tysβ, Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨hmemV, hlev⟩,
    rightConv_mem_archCutSubmodule_of_isArchBiFinite K tysβ y' hy'c β hβf hβb⟩⟩, fun v hv => ?_⟩
  exact hasArchCharacterAt₀_rightConv K v (χ' v) y' β (hβL v hv)

end Step

end AutomorphicForm.CuspidalConstituent.ArchFlow

open AutomorphicForm.CuspidalConstituent.ArchFlow

-- AutomorphicForm.CuspidalConstituent.exists_iterate_lower_mem_cut_and_iterate_raise_mem_cut_of_hasArchCharacterAt
theorem AutomorphicForm.CuspidalConstituent.exists_iterate_lower_mem_cut_and_iterate_raise_mem_cut_of_hasArchCharacterAt
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (tys : AutomorphicForm.ArchTypeFamily K)
    (w : InfinitePlace K) (hw : w.IsReal)
    (y : AdelicGL2 (𝓞 K) K → ℂ)
    (hy : y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys)
    (hpure : ∀ (v : InfinitePlace K) (hv : v.IsReal), ∃ m : ℤ, HasArchCharacterAt₀ K v (archWeightCharAt hv m) y)
    (n : ℤ) (hyn : HasArchCharacterAt₀ K w (archWeightCharAt hw n) y) :
    let lower : (AdelicGL2 (𝓞 K) K → ℂ) → (AdelicGL2 (𝓞 K) K → ℂ) :=
      fun x => archDerivAt hw .H x - Complex.I • (archDerivAt hw .E x + archDerivAt hw .Fm x)
    let raise : (AdelicGL2 (𝓞 K) K → ℂ) → (AdelicGL2 (𝓞 K) K → ℂ) :=
      fun x => archDerivAt hw .H x + Complex.I • (archDerivAt hw .E x + archDerivAt hw .Fm x)
    (∀ j : ℕ,
      (∃ tys' : AutomorphicForm.ArchTypeFamily K,
        lower^[j] y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
          (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
          (adelicBox K)) N ⊓ archCutSubmodule K tys') ∧
      (∀ (v : InfinitePlace K) (hv : v.IsReal) (m : ℤ), v ≠ w →
        HasArchCharacterAt₀ K v (archWeightCharAt hv m) y → HasArchCharacterAt₀ K v (archWeightCharAt hv m) (lower^[j] y)) ∧
      HasArchCharacterAt₀ K w (archWeightCharAt hw (n - 2 * j)) (lower^[j] y)) ∧
    (∀ j : ℕ,
      (∃ tys' : AutomorphicForm.ArchTypeFamily K,
        raise^[j] y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
          (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
          (adelicBox K)) N ⊓ archCutSubmodule K tys') ∧
      (∀ (v : InfinitePlace K) (hv : v.IsReal) (m : ℤ), v ≠ w →
        HasArchCharacterAt₀ K v (archWeightCharAt hv m) y → HasArchCharacterAt₀ K v (archWeightCharAt hv m) (raise^[j] y)) ∧
      HasArchCharacterAt₀ K w (archWeightCharAt hw (n + 2 * j)) (raise^[j] y))
  := by
  intro lower raise
  classical
  choose nv hnv using hpure
  let χf : ℤ → ∀ v : InfinitePlace K, rowIsometrySubgroup₀ v.Completion →* ℂˣ :=
    fun m v => if hv : v.IsReal then archWeightCharAt hv (if v = w then m else nv v hv) else 1
  have hχf_w : ∀ m : ℤ, χf m w = archWeightCharAt hw m := by
    intro m
    show (if hv : w.IsReal then archWeightCharAt hv (if w = w then m else nv w hv) else 1) =
      archWeightCharAt hw m
    rw [dite_eq_left hw, ite_eq_left rfl]
  have hχf_ne : ∀ (m m' : ℤ) (v : InfinitePlace K), v ≠ w → χf m v = χf m' v := by
    intro m m' v hvw; simp only [χf, ite_eq_right hvw]
  have hχf_real : ∀ (m : ℤ) (v : InfinitePlace K) (hv : v.IsReal), v ≠ w →
      χf m v = archWeightCharAt hv (nv v hv) := by
    intro m v hv hvw
    simp only [χf, dite_eq_left hv, ite_eq_right hvw]
  have base : ∀ v : InfinitePlace K, v.IsReal → HasArchCharacterAt₀ K v (χf n v) y := by
    intro v hv
    by_cases hvw : v = w
    · subst hvw; rw [hχf_w]; exact hyn
    · rw [hχf_real n v hv hvw]; exact hnv v hv
  have hlow : ∀ x : AdelicGL2 (𝓞 K) K → ℂ, lower x =
      archDerivAt hw .H x + (-Complex.I) • (archDerivAt hw .E x + archDerivAt hw .Fm x) := fun x => by
    show archDerivAt hw .H x - Complex.I • (archDerivAt hw .E x + archDerivAt hw .Fm x) = _
    rw [sub_eq_add_neg, neg_smul]
  have iterL : ∀ j : ℕ,
      (∃ tys' : ArchTypeFamily K,
        lower^[j] y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
          (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
          (adelicBox K)) N ⊓ archCutSubmodule K tys') ∧
      ∀ v : InfinitePlace K, v.IsReal → HasArchCharacterAt₀ K v (χf (n - 2 * j) v) (lower^[j] y) := by
    intro j
    induction j with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Nat.cast_zero, mul_zero, sub_zero]
      exact ⟨⟨tys, hy⟩, base⟩
    | succ j ih =>
      obtain ⟨⟨tysj, hyj⟩, hχj⟩ := ih
      rw [Function.iterate_succ_apply', hlow]
      exact step hw c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tysj (χf (n - 2 * (j : ℤ)))
        (χf (n - 2 * ((j + 1 : ℕ) : ℤ))) (n - 2 * (j : ℤ)) (-2) (-Complex.I) (Or.inl ⟨rfl, rfl⟩)
        (hχf_w _) (fun v hvw => hχf_ne _ _ v hvw) (by rw [hχf_w]; congr 1; push_cast; ring) _ hyj hχj
  have iterR : ∀ j : ℕ,
      (∃ tys' : ArchTypeFamily K,
        raise^[j] y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
          (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
          (adelicBox K)) N ⊓ archCutSubmodule K tys') ∧
      ∀ v : InfinitePlace K, v.IsReal → HasArchCharacterAt₀ K v (χf (n + 2 * j) v) (raise^[j] y) := by
    intro j
    induction j with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Nat.cast_zero, mul_zero, add_zero]
      exact ⟨⟨tys, hy⟩, base⟩
    | succ j ih =>
      obtain ⟨⟨tysj, hyj⟩, hχj⟩ := ih
      rw [Function.iterate_succ_apply']
      exact step hw c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tysj (χf (n + 2 * (j : ℤ)))
        (χf (n + 2 * ((j + 1 : ℕ) : ℤ))) (n + 2 * (j : ℤ)) 2 Complex.I (Or.inr ⟨rfl, rfl⟩)
        (hχf_w _) (fun v hvw => hχf_ne _ _ v hvw) (by rw [hχf_w]; congr 1; push_cast; ring) _ hyj hχj
  have hzero : ∀ op : (AdelicGL2 (𝓞 K) K → ℂ) → (AdelicGL2 (𝓞 K) K → ℂ),
      (∀ x, op x = archDerivAt hw .H x + (-Complex.I) • (archDerivAt hw .E x + archDerivAt hw .Fm x)) ∨
      (∀ x, op x = archDerivAt hw .H x + Complex.I • (archDerivAt hw .E x + archDerivAt hw .Fm x)) →
      ∀ j : ℕ, op^[j] (0 : AdelicGL2 (𝓞 K) K → ℂ) = 0 := by
    intro op hop j
    have hD0 : ∀ d, archDerivAt hw d (0 : AdelicGL2 (𝓞 K) K → ℂ) = 0 := by
      intro d; funext g
      show deriv (fun t : ℝ => (0 : AdelicGL2 (𝓞 K) K → ℂ) (g * archFlowAt hw d t)) 0 = 0
      exact deriv_const 0 0
    have h1 : op 0 = 0 := by
      rcases hop with h | h <;> rw [h, hD0, hD0, hD0] <;> simp
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, h1]
  have transfer : ∀ (z : AdelicGL2 (𝓞 K) K → ℂ) (m₀ : ℤ), (y = 0 → z = 0) →
      (∀ v : InfinitePlace K, v.IsReal → HasArchCharacterAt₀ K v (χf m₀ v) z) →
      ∀ (v : InfinitePlace K) (hv : v.IsReal) (m : ℤ), v ≠ w →
        HasArchCharacterAt₀ K v (archWeightCharAt hv m) y → HasArchCharacterAt₀ K v (archWeightCharAt hv m) z := by
    intro z m₀ hz hχz v hv m hvw hm
    by_cases hy0 : y = 0
    · rw [hz hy0]; intro k g; simp
    · obtain ⟨g₁, hg₁⟩ : ∃ g, y g ≠ 0 := by
        by_contra h
        push Not at h
        exact hy0 (funext h)
      have heq : archWeightCharAt hv m = archWeightCharAt hv (nv v hv) := by
        apply MonoidHom.ext
        intro k
        apply Units.ext
        have h1 := hm k g₁
        have h2 := hnv v hv k g₁
        rw [h1] at h2
        exact mul_right_cancel₀ hg₁ h2
      have h := hχz v hv
      rw [hχf_real m₀ v hv hvw] at h
      rw [heq]; exact h
  refine ⟨fun j => ⟨(iterL j).1, transfer _ _ (fun h0 => by subst h0; exact hzero lower (Or.inl hlow) j) (iterL j).2, ?_⟩,
    fun j => ⟨(iterR j).1, transfer _ _ (fun h0 => by subst h0; exact hzero raise (Or.inr fun x => rfl) j) (iterR j).2, ?_⟩⟩
  · have h := (iterL j).2 w hw; rwa [hχf_w] at h
  · have h := (iterR j).2 w hw; rwa [hχf_w] at h

-- AutomorphicForm.CuspidalConstituent.iterate_lower_mem_cut_ofChar_and_iterate_raise_mem_cut_ofChar
theorem AutomorphicForm.CuspidalConstituent.iterate_lower_mem_cut_ofChar_and_iterate_raise_mem_cut_ofChar
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V)
    (hreal : ∀ v : InfinitePlace K, v.IsReal)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (χ : ∀ v : InfinitePlace K, rowIsometrySubgroup₀ v.Completion →* ℂˣ)
    (w : InfinitePlace K) (hw : w.IsReal) (n : ℤ) (hχ : χ w = archWeightCharAt hw n)
    (χ' : ℤ → ∀ v : InfinitePlace K, rowIsometrySubgroup₀ v.Completion →* ℂˣ)
    (hχ' : ∀ (m : ℤ) (v : InfinitePlace K), v ≠ w → χ' m v = χ v)
    (hχ'w : ∀ m : ℤ, χ' m w = archWeightCharAt hw m)
    (y : AdelicGL2 (𝓞 K) K → ℂ)
    (hy : y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K (ArchTypeFamily.ofChar K χ)) :
    let lower : (AdelicGL2 (𝓞 K) K → ℂ) → (AdelicGL2 (𝓞 K) K → ℂ) :=
      fun x => archDerivAt hw .H x - Complex.I • (archDerivAt hw .E x + archDerivAt hw .Fm x)
    let raise : (AdelicGL2 (𝓞 K) K → ℂ) → (AdelicGL2 (𝓞 K) K → ℂ) :=
      fun x => archDerivAt hw .H x + Complex.I • (archDerivAt hw .E x + archDerivAt hw .Fm x)
    (∀ j : ℕ, lower^[j] y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K (ArchTypeFamily.ofChar K (χ' (n - 2 * j)))) ∧
    (∀ j : ℕ, raise^[j] y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K (ArchTypeFamily.ofChar K (χ' (n + 2 * j))))
  := by
  intro lower raise
  have hχn : χ' n = χ := by
    funext v
    by_cases hvw : v = w
    · subst hvw; rw [hχ'w, hχ]
    · exact hχ' n v hvw
  have hlow : ∀ x : AdelicGL2 (𝓞 K) K → ℂ, lower x =
      archDerivAt hw .H x + (-Complex.I) • (archDerivAt hw .E x + archDerivAt hw .Fm x) := fun x => by
    show archDerivAt hw .H x - Complex.I • (archDerivAt hw .E x + archDerivAt hw .Fm x) = _
    rw [sub_eq_add_neg, neg_smul]
  have hyχ : ∀ v : InfinitePlace K, HasArchCharacterAt₀ K v (χ v) y :=
    (mem_archCutSubmodule_ofChar_iff K χ y).mp hy.2
  have iterL : ∀ j : ℕ,
      (∃ tys' : ArchTypeFamily K,
        lower^[j] y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
          (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
          (adelicBox K)) N ⊓ archCutSubmodule K tys') ∧
      ∀ v : InfinitePlace K, v.IsReal →
        HasArchCharacterAt₀ K v (χ' (n - 2 * j) v) (lower^[j] y) := by
    intro j
    induction j with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Nat.cast_zero, mul_zero, sub_zero]
      refine ⟨⟨ArchTypeFamily.ofChar K χ, ?_⟩, fun v _ => ?_⟩
      · exact ⟨hy.1, hy.2⟩
      · rw [hχn]; exact hyχ v
    | succ j ih =>
      obtain ⟨⟨tysj, hyj⟩, hχj⟩ := ih
      rw [Function.iterate_succ_apply', hlow]
      exact step hw c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tysj (χ' (n - 2 * (j : ℤ)))
        (χ' (n - 2 * ((j + 1 : ℕ) : ℤ))) (n - 2 * (j : ℤ)) (-2) (-Complex.I) (Or.inl ⟨rfl, rfl⟩)
        (hχ'w _) (fun v hvw => by rw [hχ' _ v hvw, hχ' _ v hvw]) (by rw [hχ'w]; congr 1; push_cast; ring) _
        hyj hχj
  have iterR : ∀ j : ℕ,
      (∃ tys' : ArchTypeFamily K,
        raise^[j] y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
          (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
          (adelicBox K)) N ⊓ archCutSubmodule K tys') ∧
      ∀ v : InfinitePlace K, v.IsReal →
        HasArchCharacterAt₀ K v (χ' (n + 2 * j) v) (raise^[j] y) := by
    intro j
    induction j with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Nat.cast_zero, mul_zero, add_zero]
      refine ⟨⟨ArchTypeFamily.ofChar K χ, ?_⟩, fun v _ => ?_⟩
      · exact ⟨hy.1, hy.2⟩
      · rw [hχn]; exact hyχ v
    | succ j ih =>
      obtain ⟨⟨tysj, hyj⟩, hχj⟩ := ih
      rw [Function.iterate_succ_apply']
      exact step hw c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tysj (χ' (n + 2 * (j : ℤ)))
        (χ' (n + 2 * ((j + 1 : ℕ) : ℤ))) (n + 2 * (j : ℤ)) 2 Complex.I (Or.inr ⟨rfl, rfl⟩)
        (hχ'w _) (fun v hvw => by rw [hχ' _ v hvw, hχ' _ v hvw]) (by rw [hχ'w]; congr 1; push_cast; ring) _
        hyj hχj
  refine ⟨fun j => ?_, fun j => ?_⟩
  · obtain ⟨⟨tysj, hyj⟩, hχj⟩ := iterL j
    exact ⟨hyj.1, (mem_archCutSubmodule_ofChar_iff K (χ' (n - 2 * j)) _).mpr
      (fun v => hχj v (hreal v))⟩
  · obtain ⟨⟨tysj, hyj⟩, hχj⟩ := iterR j
    exact ⟨hyj.1, (mem_archCutSubmodule_ofChar_iff K (χ' (n + 2 * j)) _).mpr
      (fun v => hχj v (hreal v))⟩




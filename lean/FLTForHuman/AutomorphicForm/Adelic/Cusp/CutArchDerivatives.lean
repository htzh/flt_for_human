/-
The archimedean cut and its derivatives: smoothness, derivative bounds, and height growth.

Seven rows that turn membership in `archCutSubmodule tys` into the analytic properties the
archimedean argument runs on:

* `CuspidalConstituent.exists_norm_le_mul_ideleNorm_det_rpow_of_isCuspConstituent` — a member of a cusp
  constituent is bounded by a fixed power of the determinant norm.
* `CuspidalConstituent.isArchSmoothAt_and_continuous_foldr_archDerivAt_of_mem_cut` and its complex
  companion — a cut member is archimedean-smooth and its iterated archimedean derivatives (folded, real
  or complex places) are continuous.
* `CuspidalConstituent.exists_forall_norm_foldr_archDerivAtComplex_le_of_mem_cut` — the iterated
  complex-place derivatives are bounded uniformly by the determinant norm to a fixed power.
* `CuspidalConstituent.isArchSmoothAt_and_continuous_archDerivAt_and_archCasimirAt_mem_of_mem_cut`
  (and its `_ofChar` variant, and the complex-place variant) — the derivative and Casimir images of a
  cut member stay in the cut.

## The rows

* `AutomorphicForm.CuspidalConstituent.exists_norm_le_mul_ideleNorm_det_rpow_of_isCuspConstituent` — 148 pin `S_` lines.
* `AutomorphicForm.CuspidalConstituent.exists_forall_norm_foldr_archDerivAtComplex_le_of_mem_cut` — 110 pin `S_` lines.
* `AutomorphicForm.CuspidalConstituent.isArchSmoothAt_and_continuous_foldr_archDerivAt_of_mem_cut` — 87 pin `S_` lines.
* `AutomorphicForm.CuspidalConstituent.isArchSmoothAtComplex_and_continuous_foldr_archDerivAtComplex_of_mem_cut` — 87 pin `S_` lines.
* `AutomorphicForm.CuspidalConstituent.isArchSmoothAtComplex_and_continuous_archDerivAtComplex_and_archCasimirAtComplex_mem_of_mem_cut` — 60 pin `S_` lines.
* `AutomorphicForm.CuspidalConstituent.isArchSmoothAt_and_continuous_archDerivAt_and_archCasimirAt_mem_of_mem_cut_ofChar` — 56 pin `S_` lines.
* `AutomorphicForm.CuspidalConstituent.isArchSmoothAt_and_continuous_archDerivAt_and_archCasimirAt_mem_of_mem_cut` — 55 pin `S_` lines.

The subject is one thing: the cut is stable under the archimedean differential operators, and its
members are smooth with derivative growth controlled by the height. The seven rows are the real and the
complex place versions of the same three statements (smoothness, derivative bound, stability).

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_norm_le_mul_ideleNorm_det_rpow_of_isCuspConstituent.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_forall_norm_foldr_archDerivAtComplex_le_of_mem_cut.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalConstituent_isArchSmoothAt_and_continuous_foldr_archDerivAt_of_mem_cut.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalConstituent_isArchSmoothAtComplex_and_continuous_foldr_archDerivAtComplex_of_mem_cut.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalConstituent_isArchSmoothAtComplex_and_continuous_archDerivAtComplex_and_archCasimirAtComplex_mem_of_mem_cut.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalConstituent_isArchSmoothAt_and_continuous_archDerivAt_and_archCasimirAt_mem_of_mem_cut_ofChar.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalConstituent_isArchSmoothAt_and_continuous_archDerivAt_and_archCasimirAt_mem_of_mem_cut.lean>

spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_norm_le_mul_ideleNorm_det_rpow_of_isCuspConstituent.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_norm_le_mul_ideleNorm_det_rpow_of_isCuspConstituent.lean
spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_forall_norm_foldr_archDerivAtComplex_le_of_mem_cut.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_forall_norm_foldr_archDerivAtComplex_le_of_mem_cut.lean
spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_isArchSmoothAt_and_continuous_foldr_archDerivAt_of_mem_cut.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_isArchSmoothAt_and_continuous_foldr_archDerivAt_of_mem_cut.lean
spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_isArchSmoothAtComplex_and_continuous_foldr_archDerivAtComplex_of_mem_cut.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_isArchSmoothAtComplex_and_continuous_foldr_archDerivAtComplex_of_mem_cut.lean
spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_isArchSmoothAtComplex_and_continuous_archDerivAtComplex_and_archCasimirAtComplex_mem_of_mem_cut.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_isArchSmoothAtComplex_and_continuous_archDerivAtComplex_and_archCasimirAtComplex_mem_of_mem_cut.lean
spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_isArchSmoothAt_and_continuous_archDerivAt_and_archCasimirAt_mem_of_mem_cut_ofChar.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_isArchSmoothAt_and_continuous_archDerivAt_and_archCasimirAt_mem_of_mem_cut_ofChar.lean
spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_isArchSmoothAt_and_continuous_archDerivAt_and_archCasimirAt_mem_of_mem_cut.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_isArchSmoothAt_and_continuous_archDerivAt_and_archCasimirAt_mem_of_mem_cut.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.ArchDerivCasimir
public import FLTForHuman.AutomorphicForm.Adelic.ArchDerivCasimirComplex
public import FLTForHuman.AutomorphicForm.Adelic.ArchDerivRightConv
public import FLTForHuman.AutomorphicForm.Adelic.ArchDerivRightConvComplex
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CompactOperatorAPI
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentCutFiniteness
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentRightConv
public import FLTForHuman.AutomorphicForm.Adelic.LeftCasimirTestFn
public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.RightConvRegularity
public import FLTForHuman.NumberTheory.NumberField.TateGlobalNormSection

@[expose] public section

set_option autoImplicit false
-- the rows' statements bind `letI`/instances for the adelic measures
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory Matrix AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open NumberField.AdelicHaar NumberField.TateGlobal
open AutomorphicForm.CuspidalConstituent
open scoped Classical ENNReal NNReal BigOperators ComplexConjugate InnerProductSpace

attribute [local instance] NumberField.AdelicHaar.glBorel NumberField.AdelicHaar.borelSpace_glBorel

/-! ## The engine

The real and the complex place carry the same two facts, spelled once each at
`archFlowAt`/`archDerivAt` and once at `archFlowAtComplex`/`archDerivAtComplex`: the left
derivative a factorizable test function defines is again factorizable, so the iterated
archimedean derivative of a right convolution is a right convolution by a factorizable test
function. The remaining ingredients are the continuity of a cusp `K`-finite function, the
determinant of a central scalar, and the central-scalar normalisation that turns a cusp
constituent member into a bounded function. -/

namespace AutomorphicForm

namespace CutArchDerivatives

variable (K : Type) [Field K] [NumberField K]

/-- The determinant of a central scalar is the square of the idele. -/
private theorem det_centralScalar (z : (AdeleRing (𝓞 K) K)ˣ) :
    Matrix.GeneralLinearGroup.det (centralScalar (𝓞 K) K z) = z * z := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  change (Matrix.scalar (Fin 2) (z : AdeleRing (𝓞 K) K)).det = _
  rw [Matrix.det_fin_two]
  simp

/-- A function in the span of the cusp `K`-finite test functions is continuous: that span
is generated by functions that are continuous by definition. -/
private theorem continuous_of_mem_cuspKFiniteSubmodule {pins : CarrierPins K} {ξ : ↥pins.Z →* ℂˣ}
    {x : AdelicGL2 (𝓞 K) K → ℂ} (hx : x ∈ cuspKFiniteSubmodule K pins ξ) : Continuous x := by
  refine Submodule.span_induction (p := fun φ _ => Continuous φ) ?_ ?_ ?_ ?_ hx
  · rintro φ ⟨-, hφc, -⟩
    exact hφc
  · exact continuous_zero
  · intro u v _ _ hu hv
    exact hu.add hv
  · intro r u _ hu
    exact hu.const_smul r

namespace RealPlace

/-- Differentiation in a real-place archimedean direction preserves factorizability: it
changes only the archimedean factor, and the archimedean test factors are closed under the
left derivative they define. -/
private theorem isFactorizableTestFn_leftDeriv {w : InfinitePlace K} (hw : w.IsReal) (d : ArchDir)
    (α : AdelicGL2 (𝓞 K) K → ℂ) (hα : IsFactorizableTestFn K α) :
    IsFactorizableTestFn K (fun y => deriv (fun t : ℝ => α (archFlowAt hw d (-t) * y)) 0) := by
  obtain ⟨fa, ff, hfa, hff, hαeq⟩ := hα
  obtain ⟨fa', hfa', heq⟩ :=
    (AutomorphicForm.archDerivAt_rightConv_eq_rightConv_deriv_of_isFactorizableTestFn K hw d).2.1
      fa ff hfa
  refine ⟨fa', ff, hfa', hff, fun y => ?_⟩
  have h1 : (fun t : ℝ => α (archFlowAt hw d (-t) * y)) =
      fun t : ℝ => fa (glArch (𝓞 K) K (archFlowAt hw d (-t) * y)) *
        ff (glFin (𝓞 K) K (archFlowAt hw d (-t) * y)) := by
    funext t
    exact hαeq _
  show deriv (fun t : ℝ => α (archFlowAt hw d (-t) * y)) 0 = _
  rw [h1]
  exact congrFun heq y

/-- The iterated real-place archimedean derivatives of a right convolution are a right
convolution by a factorizable test function. -/
private theorem exists_foldr_eq_rightConv {w : InfinitePlace K} (hw : w.IsReal)
    (x' α : AdelicGL2 (𝓞 K) K → ℂ) (hcont : Continuous x') (hα : IsFactorizableTestFn K α)
    (l : List ArchDir) :
    ∃ γ : AdelicGL2 (𝓞 K) K → ℂ, IsFactorizableTestFn K γ ∧
      l.foldr (archDerivAt hw) (rightConv K x' α) = rightConv K x' γ := by
  induction l with
  | nil => exact ⟨α, hα, rfl⟩
  | cons d l ih =>
    obtain ⟨γ, hγ, hfold⟩ := ih
    refine ⟨fun y => deriv (fun t : ℝ => γ (archFlowAt hw d (-t) * y)) 0,
      isFactorizableTestFn_leftDeriv K hw d γ hγ, ?_⟩
    rw [List.foldr_cons, hfold]
    exact ((AutomorphicForm.archDerivAt_rightConv_eq_rightConv_deriv_of_isFactorizableTestFn K hw
      d).1 x' γ hcont hγ).2

end RealPlace

namespace ComplexPlace

/-- Differentiation in a complex-place archimedean direction preserves factorizability: it
changes only the archimedean factor, and the archimedean test factors are closed under the
left derivative they define. -/
theorem isFactorizableTestFn_leftDeriv {w : InfinitePlace K} (hw : w.IsComplex) (d : ArchDirComplex)
    (α : AdelicGL2 (𝓞 K) K → ℂ) (hα : IsFactorizableTestFn K α) :
    IsFactorizableTestFn K (fun y => deriv (fun t : ℝ => α (archFlowAtComplex hw d (-t) * y)) 0) := by
  obtain ⟨fa, ff, hfa, hff, hαeq⟩ := hα
  obtain ⟨fa', hfa', heq⟩ :=
    (AutomorphicForm.archDerivAtComplex_rightConv_eq_rightConv_deriv_of_isFactorizableTestFn K hw
      d).2.1 fa ff hfa
  refine ⟨fa', ff, hfa', hff, fun y => ?_⟩
  have h1 : (fun t : ℝ => α (archFlowAtComplex hw d (-t) * y)) =
      fun t : ℝ => fa (glArch (𝓞 K) K (archFlowAtComplex hw d (-t) * y)) *
        ff (glFin (𝓞 K) K (archFlowAtComplex hw d (-t) * y)) := by
    funext t
    exact hαeq _
  show deriv (fun t : ℝ => α (archFlowAtComplex hw d (-t) * y)) 0 = _
  rw [h1]
  exact congrFun heq y

/-- The iterated complex-place archimedean derivatives of a right convolution are a right
convolution by a factorizable test function. -/
theorem exists_foldr_eq_rightConv {w : InfinitePlace K} (hw : w.IsComplex)
    (x' α : AdelicGL2 (𝓞 K) K → ℂ) (hcont : Continuous x') (hα : IsFactorizableTestFn K α)
    (l : List ArchDirComplex) :
    ∃ γ : AdelicGL2 (𝓞 K) K → ℂ, IsFactorizableTestFn K γ ∧
      l.foldr (archDerivAtComplex hw) (rightConv K x' α) = rightConv K x' γ := by
  induction l with
  | nil => exact ⟨α, hα, rfl⟩
  | cons d l ih =>
    obtain ⟨γ, hγ, hfold⟩ := ih
    refine ⟨fun y => deriv (fun t : ℝ => γ (archFlowAtComplex hw d (-t) * y)) 0,
      isFactorizableTestFn_leftDeriv K hw d γ hγ, ?_⟩
    rw [List.foldr_cons, hfold]
    exact ((AutomorphicForm.archDerivAtComplex_rightConv_eq_rightConv_deriv_of_isFactorizableTestFn K
      hw d).1 x' γ hcont hγ).2

/-- The six archimedean directions at a complex place: the three directions of the place and
the three of its conjugate. -/
def dirs : List ArchDirComplex := [.H, .E, .Fm, .iH, .iE, .iFm]

/-- Every complex-place archimedean direction is one of the six of `dirs`. -/
theorem mem_dirs (d : ArchDirComplex) : d ∈ dirs := by
  cases d <;> simp [dirs]

end ComplexPlace

end CutArchDerivatives

end AutomorphicForm

-- AutomorphicForm.CuspidalConstituent.exists_norm_le_mul_ideleNorm_det_rpow_of_isCuspConstituent
theorem AutomorphicForm.CuspidalConstituent.exists_norm_le_mul_ideleNorm_det_rpow_of_isCuspConstituent
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥)
    (tys : AutomorphicForm.ArchTypeFamily K)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V)
    (y : AdelicGL2 (𝓞 K) K → ℂ)
    (hy : y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys)
    (w₀ : ℝ)
    (hξ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀) :
    ∃ M : ℝ, ∀ g : AdelicGL2 (𝓞 K) K,
      ‖y g‖ ≤ M * NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (w₀ / 2)
  := by
  classical
  obtain ⟨x', hx', α, hα, -, -, hyeq⟩ :=
    exists_eq_rightConv_of_mem_cut K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys y hy
  have hx'V : x' ∈ V := (Submodule.mem_inf.mp (Submodule.mem_inf.mp hx').1).1
  obtain ⟨hx'cont, hx'sm⟩ :=
    continuous_and_isSmoothCuspAutomorphicFnAt_rightTranslate_of_mem_cuspKFiniteSubmodule K _ _ _ ξ
      x' (hV.1.le hx'V)
  have hx'cusp := (hx'sm 1).1
  rw [rightTranslate_one'] at hx'cusp
  obtain ⟨M, hM⟩ :=
    exists_forall_norm_rightConv_le_of_ideleNorm_det_mem_Icc K c u d₁ d₂ T hd hcov ξ x' hx'cusp
      hx'cont α hα 1 1 one_pos
  have hyV : y ∈ V := (Submodule.mem_inf.mp (Submodule.mem_inf.mp hy).1).1
  obtain ⟨-, hysm⟩ :=
    continuous_and_isSmoothCuspAutomorphicFnAt_rightTranslate_of_mem_cuspKFiniteSubmodule K _ _ _ ξ
      y (hV.1.le hyV)
  have hycusp := (hysm 1).1
  rw [rightTranslate_one'] at hycusp
  letI : MeasurableSpace (AdelicGL2 (𝓞 K) K) := NumberField.AdelicHaar.glBorel (Fin 2) (𝓞 K) K
  have hls := ((lsXiMemberAt_iff (𝓞 K) K _ _ ξ _ y).mp hycusp.1).1
  have hcent : ∀ (z : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K),
      y (centralScalar (𝓞 K) K z * g) = ((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ) * y g :=
    fun z g => hls.central_transform ⟨z, Subgroup.mem_top z⟩ g
  obtain ⟨sec, -, hsec, -⟩ := NumberField.TateGlobal.exists_continuous_monoidHom_ideleNorm_apply_eq K
  refine ⟨M, fun g => ?_⟩
  set r : ℝ := ideleNorm K (Matrix.GeneralLinearGroup.det g) with hr_def
  have hr : 0 < r := ideleNorm_pos _
  have hρpos : 0 < r ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hr _
  have hρne : (⟨r ^ (-(1 / 2 : ℝ)), hρpos.le⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have h' := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    exact hρpos.ne' h'
  set ρ : ℝ≥0ˣ := Units.mk0 (⟨r ^ (-(1 / 2 : ℝ)), hρpos.le⟩ : ℝ≥0) hρne with hρ
  set z : (AdeleRing (𝓞 K) K)ˣ := sec ρ with hz_def
  have hz : ideleNorm K z = r ^ (-(1 / 2 : ℝ)) := by
    rw [hz_def, hsec]
    rfl
  have hdet : ideleNorm K (Matrix.GeneralLinearGroup.det (centralScalar (𝓞 K) K z * g)) = 1 := by
    rw [map_mul, CutArchDerivatives.det_centralScalar, ideleNorm_mul, ideleNorm_mul, hz, ← hr_def,
      ← Real.rpow_add hr, show (-(1 / 2 : ℝ)) + -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one,
      inv_mul_cancel₀ hr.ne']
  have hb := hM (centralScalar (𝓞 K) K z * g) ⟨le_of_eq hdet.symm, le_of_eq hdet⟩
  rw [← hyeq, hcent z g, norm_mul, hξ z, hz] at hb
  have hpow : ((r ^ (-(1 / 2 : ℝ))) ^ w₀ : ℝ) = (r ^ (w₀ / 2))⁻¹ := by
    rw [← Real.rpow_mul hr.le, ← Real.rpow_neg hr.le]
    congr 1
    ring
  have hpos : 0 < r ^ (w₀ / 2) := Real.rpow_pos_of_pos hr _
  rw [hpow] at hb
  calc ‖y g‖ = r ^ (w₀ / 2) * ((r ^ (w₀ / 2))⁻¹ * ‖y g‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    _ ≤ r ^ (w₀ / 2) * M := mul_le_mul_of_nonneg_left hb hpos.le
    _ = M * r ^ (w₀ / 2) := mul_comm _ _

-- AutomorphicForm.CuspidalConstituent.exists_forall_norm_foldr_archDerivAtComplex_le_of_mem_cut
-- the frozen statement binds `he : e₁ < e₂`, which the bound does not use
set_option linter.unusedVariables false in
theorem AutomorphicForm.CuspidalConstituent.exists_forall_norm_foldr_archDerivAtComplex_le_of_mem_cut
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
    (w₀ : ℝ)
    (hξ : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      ‖((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K z ^ w₀)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (tys : AutomorphicForm.ArchTypeFamily K)
    (x : AdelicGL2 (𝓞 K) K → ℂ) (hx : x ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys)
    (w : InfinitePlace K) (hw : w.IsComplex)
    (e₁ e₂ : ℝ) (he₁ : 0 < e₁) (he : e₁ < e₂) (l : List ArchDirComplex) :
    ∃ B : ℝ, ∀ g : AdelicGL2 (𝓞 K) K,
      NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc e₁ e₂ →
      ‖(l.foldr (archDerivAtComplex hw) x) g‖ ≤ B
  := by
  classical
  obtain ⟨x', hx', α, hα, -, -, hxeq⟩ :=
    exists_eq_rightConv_of_mem_cut K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys x hx
  have hx'V : x' ∈ V := (Submodule.mem_inf.mp (Submodule.mem_inf.mp hx').1).1
  obtain ⟨hx'cont, hx'sm⟩ :=
    continuous_and_isSmoothCuspAutomorphicFnAt_rightTranslate_of_mem_cuspKFiniteSubmodule K _ _ _ ξ
      x' (hV.1.le hx'V)
  have hx'cusp := (hx'sm 1).1
  rw [rightTranslate_one'] at hx'cusp
  obtain ⟨γ, hγ, hfold⟩ :=
    CutArchDerivatives.ComplexPlace.exists_foldr_eq_rightConv K hw x' α hx'cont hα l
  obtain ⟨M, hM⟩ :=
    exists_forall_norm_rightConv_le_of_ideleNorm_det_mem_Icc K c u d₁ d₂ T hd hcov ξ x' hx'cusp
      hx'cont γ hγ e₁ e₂ he₁
  refine ⟨M, fun g hg => ?_⟩
  rw [hxeq, hfold]
  exact hM g hg

-- AutomorphicForm.CuspidalConstituent.isArchSmoothAt_and_continuous_foldr_archDerivAt_of_mem_cut
theorem AutomorphicForm.CuspidalConstituent.isArchSmoothAt_and_continuous_foldr_archDerivAt_of_mem_cut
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
    (x : AdelicGL2 (𝓞 K) K → ℂ) (hx : x ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys)
    (w : InfinitePlace K) (hw : w.IsReal) (l : List ArchDir) :
    IsArchSmoothAt hw (l.foldr (archDerivAt hw) x) ∧ Continuous (l.foldr (archDerivAt hw) x)
  := by
  classical
  obtain ⟨x', hx', α, hα, -, -, hxeq⟩ :=
    exists_eq_rightConv_of_mem_cut K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys x hx
  have hcont : Continuous x' :=
    CutArchDerivatives.continuous_of_mem_cuspKFiniteSubmodule K (hV.1.le hx'.1.1)
  rw [hxeq]
  obtain ⟨γ, hγ, hfold⟩ :=
    CutArchDerivatives.RealPlace.exists_foldr_eq_rightConv K hw x' α hcont hα l
  rw [hfold]
  exact ⟨((archDerivAt_rightConv_eq_rightConv_deriv_of_isFactorizableTestFn K hw ArchDir.H).1 x' γ
      hcont hγ).1,
    (continuous_rightConv_and_contDiff_of_isFactorizableTestFn K x' hcont γ hγ).1⟩

-- AutomorphicForm.CuspidalConstituent.isArchSmoothAtComplex_and_continuous_foldr_archDerivAtComplex_of_mem_cut
theorem AutomorphicForm.CuspidalConstituent.isArchSmoothAtComplex_and_continuous_foldr_archDerivAtComplex_of_mem_cut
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
    (x : AdelicGL2 (𝓞 K) K → ℂ) (hx : x ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys)
    (w : InfinitePlace K) (hw : w.IsComplex) (l : List ArchDirComplex) :
    IsArchSmoothAtComplex hw (l.foldr (archDerivAtComplex hw) x) ∧ Continuous (l.foldr (archDerivAtComplex hw) x)
  := by
  classical
  obtain ⟨x', hx', α, hα, -, -, hxeq⟩ :=
    exists_eq_rightConv_of_mem_cut K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys x hx
  have hcont : Continuous x' :=
    CutArchDerivatives.continuous_of_mem_cuspKFiniteSubmodule K (hV.1.le hx'.1.1)
  rw [hxeq]
  obtain ⟨γ, hγ, hfold⟩ :=
    CutArchDerivatives.ComplexPlace.exists_foldr_eq_rightConv K hw x' α hcont hα l
  rw [hfold]
  exact ⟨((archDerivAtComplex_rightConv_eq_rightConv_deriv_of_isFactorizableTestFn K hw
      ArchDirComplex.H).1 x' γ hcont hγ).1,
    (continuous_rightConv_and_contDiff_of_isFactorizableTestFn K x' hcont γ hγ).1⟩

-- AutomorphicForm.CuspidalConstituent.isArchSmoothAtComplex_and_continuous_archDerivAtComplex_and_archCasimirAtComplex_mem_of_mem_cut
theorem AutomorphicForm.CuspidalConstituent.isArchSmoothAtComplex_and_continuous_archDerivAtComplex_and_archCasimirAtComplex_mem_of_mem_cut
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
    (w : InfinitePlace K) (hw : w.IsComplex)
    (x : AdelicGL2 (𝓞 K) K → ℂ) (hx : x ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys) :
    IsArchSmoothAtComplex hw x ∧ (∀ d : ArchDirComplex, Continuous (archDerivAtComplex hw d x)) ∧
      (∀ d d' : ArchDirComplex, Continuous (archDerivAtComplex hw d (archDerivAtComplex hw d' x))) ∧
      archCasimirAtComplex hw x ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys ∧
      archCasimirBarAtComplex hw x ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys
  := by
  classical
  obtain ⟨x', hx', α, hαf, hαb, hαU, hxeq⟩ :=
    exists_eq_rightConv_of_mem_cut K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys x hx
  have hcont : Continuous x' :=
    CutArchDerivatives.continuous_of_mem_cuspKFiniteSubmodule K (hV.1.le hx'.1.1)
  obtain ⟨hs, h1, h2, ⟨β, hβf, hβb, hβeq⟩, ⟨βb, hβbf, hβbb, hβbeq⟩, hmem, hmemb⟩ :=
    isArchSmoothAtComplex_rightConv_and_exists_archCasimirAtComplex_rightConv_eq_of_isArchBiFinite
      K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂) w hw N tys x' hcont hx'.1.2 hx'.2 α
      hαf hαb hαU
  rw [hxeq]
  refine ⟨hs, h1, h2, ⟨⟨?_, hmem.1⟩, hmem.2⟩, ⟨⟨?_, hmemb.1⟩, hmemb.2⟩⟩
  · rw [hβeq]
    exact hV.1.rightConv_mem β tys hβf hβb x' hx'.1.1
  · rw [hβbeq]
    exact hV.1.rightConv_mem βb tys hβbf hβbb x' hx'.1.1

-- AutomorphicForm.CuspidalConstituent.isArchSmoothAt_and_continuous_archDerivAt_and_archCasimirAt_mem_of_mem_cut_ofChar
theorem AutomorphicForm.CuspidalConstituent.isArchSmoothAt_and_continuous_archDerivAt_and_archCasimirAt_mem_of_mem_cut_ofChar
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
    (w : InfinitePlace K) (hw : w.IsReal)
    (x : AdelicGL2 (𝓞 K) K → ℂ) (hx : x ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K (ArchTypeFamily.ofChar K χ)) :
    IsArchSmoothAt hw x ∧ (∀ d : ArchDir, Continuous (archDerivAt hw d x)) ∧
      (∀ d d' : ArchDir, Continuous (archDerivAt hw d (archDerivAt hw d' x))) ∧
      archCasimirAt hw x ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K (ArchTypeFamily.ofChar K χ)
  := by
  classical
  obtain ⟨x', hx', α, hαf, hαb, hαU, hxeq⟩ :=
    exists_eq_rightConv_of_mem_cut K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN
      (ArchTypeFamily.ofChar K χ) x hx
  have hcont : Continuous x' :=
    CutArchDerivatives.continuous_of_mem_cuspKFiniteSubmodule K (hV.1.le hx'.1.1)
  obtain ⟨hs, h1, h2, ⟨β, hβf, hβb, hβeq⟩, hmem⟩ :=
    isArchSmoothAt_rightConv_and_exists_archCasimirAt_rightConv_eq_of_isArchBiFinite_ofChar
      K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂) w hw hreal N χ x' hcont hx'.1.2 hx'.2 α
      hαf hαb hαU
  rw [hxeq]
  refine ⟨hs, h1, h2, ⟨⟨?_, hmem.1⟩, hmem.2⟩⟩
  rw [hβeq]
  exact hV.1.rightConv_mem β (ArchTypeFamily.ofChar K χ) hβf hβb x' hx'.1.1

-- AutomorphicForm.CuspidalConstituent.isArchSmoothAt_and_continuous_archDerivAt_and_archCasimirAt_mem_of_mem_cut
theorem AutomorphicForm.CuspidalConstituent.isArchSmoothAt_and_continuous_archDerivAt_and_archCasimirAt_mem_of_mem_cut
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
    (x : AdelicGL2 (𝓞 K) K → ℂ) (hx : x ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys) :
    IsArchSmoothAt hw x ∧ (∀ d : ArchDir, Continuous (archDerivAt hw d x)) ∧
      (∀ d d' : ArchDir, Continuous (archDerivAt hw d (archDerivAt hw d' x))) ∧
      archCasimirAt hw x ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys
  := by
  classical
  obtain ⟨x', hx', α, hαf, hαb, hαU, hxeq⟩ :=
    exists_eq_rightConv_of_mem_cut K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys x hx
  have hcont : Continuous x' :=
    CutArchDerivatives.continuous_of_mem_cuspKFiniteSubmodule K (hV.1.le hx'.1.1)
  obtain ⟨hs, h1, h2, ⟨β, hβf, hβb, hβeq⟩, hmem⟩ :=
    isArchSmoothAt_rightConv_and_exists_archCasimirAt_rightConv_eq_of_isArchBiFinite
      K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂) w hw N tys x' hcont hx'.1.2 hx'.2 α
      hαf hαb hαU
  rw [hxeq]
  refine ⟨hs, h1, h2, ⟨⟨?_, hmem.1⟩, hmem.2⟩⟩
  rw [hβeq]
  exact hV.1.rightConv_mem β tys hβf hβb x' hx'.1.1

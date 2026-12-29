/-
Derivative bounds from the cut, and three consequences.

Four rows:

* `CuspidalConstituent.exists_forall_norm_archDerivAt_le_of_mem_cut_ofChar_of_forall_isReal` and
  `…_of_forall_hasArchCharacterAt` — on a cut vector whose archimedean character is fixed, every
  archimedean derivative is bounded at every place by a constant times a fixed power of the local height;
  the two rows are the `ArchTypeFamily.ofChar` presentation and the `HasArchCharacterAt₀` presentation of
  the same bound.
* `CuspidalConstituent.mem_iSup_isCuspConstituent_of_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_rightConv_eq_smul`
  — a vector of the isotypic-and-arch-cut intersection that is an eigenvector of right convolution lies in
  the supremum of the cusp constituents. The eigenvector criterion for the constituent decomposition.
* `CuspidalConstituent.exists_norm_whittakerCoefficient_le_mul_ideleNorm_det_rpow_of_isCuspConstituent` —
  the Whittaker coefficient of a cusp-constituent member is bounded by a constant times a power of the
  determinant norm.

## The rows

* `AutomorphicForm.CuspidalConstituent.exists_forall_norm_archDerivAt_le_of_mem_cut_ofChar_of_forall_isReal` — 316 pin `S_` lines.
* `AutomorphicForm.CuspidalConstituent.exists_forall_norm_archDerivAt_le_of_mem_cut_of_forall_hasArchCharacterAt` — 308 pin `S_` lines.
* `AutomorphicForm.CuspidalConstituent.mem_iSup_isCuspConstituent_of_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_rightConv_eq_smul` — 273 pin `S_` lines.
* `AutomorphicForm.CuspidalConstituent.exists_norm_whittakerCoefficient_le_mul_ideleNorm_det_rpow_of_isCuspConstituent` — 123 pin `S_` lines.

The first two are the same bound in two presentations (write the development once); the last two are the
two consumers the bound feeds — the eigenvector criterion and the Whittaker growth estimate.

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_forall_norm_archDerivAt_le_of_mem_cut_ofChar_of_forall_isReal.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_forall_norm_archDerivAt_le_of_mem_cut_of_forall_hasArchCharacterAt.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalConstituent_mem_iSup_isCuspConstituent_of_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_rightConv_eq_smul.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_norm_whittakerCoefficient_le_mul_ideleNorm_det_rpow_of_isCuspConstituent.lean>

spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_forall_norm_archDerivAt_le_of_mem_cut_ofChar_of_forall_isReal.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_forall_norm_archDerivAt_le_of_mem_cut_ofChar_of_forall_isReal.lean
spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_forall_norm_archDerivAt_le_of_mem_cut_of_forall_hasArchCharacterAt.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_forall_norm_archDerivAt_le_of_mem_cut_of_forall_hasArchCharacterAt.lean
spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_mem_iSup_isCuspConstituent_of_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_rightConv_eq_smul.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_mem_iSup_isCuspConstituent_of_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_rightConv_eq_smul.lean
spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_norm_whittakerCoefficient_le_mul_ideleNorm_det_rpow_of_isCuspConstituent.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_norm_whittakerCoefficient_le_mul_ideleNorm_det_rpow_of_isCuspConstituent.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.ArchApproximation
public import FLTForHuman.AutomorphicForm.Adelic.ArchCasimir
public import FLTForHuman.AutomorphicForm.Adelic.ArchDerivCasimir
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CarrierWindowMonotonicity
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CompactOperatorAPI
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentDetermination
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentRightConv
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutArchDerivatives
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutWeightIterate
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.IrreducibleSpine
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.IsotypicVanishing
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.RightConvSubmoduleStability
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumCarrierAPI
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.SpectrumConstituentClosure
public import FLTForHuman.AutomorphicForm.Adelic.IsotypicArchType
public import FLTForHuman.AutomorphicForm.Adelic.LeftCasimirTestFn
public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.WindowCriterion
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerCoefficient

@[expose] public section

set_option autoImplicit false
-- the rows' statements bind `letI`/instances for the adelic measures
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory Matrix AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open NumberField.AdelicHaar NumberField.TateGlobal AutomorphicForm.CuspidalConstituent
open AutomorphicForm.CuspidalSpectrum
open scoped Classical ENNReal NNReal BigOperators ComplexConjugate InnerProductSpace

attribute [local instance] NumberField.AdelicHaar.glBorel NumberField.AdelicHaar.borelSpace_glBorel

/-- `cutPins` is the production carrier of the centre-cut rows below: the pins of the window
`⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂`, level one at `N`, and the adèlic box. -/
private noncomputable abbrev cutPins (F : Type) [Field F] [NumberField F] (c u d₁ d₂ : ℝ)
    (T : Finset (AdelicGL2 (𝓞 F) F)) :=
  productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
    (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v) (adelicBox F)

/-! ## Boundedness on a determinant slab

`BoundedOnDetSlab e₁ e₂ f` says that `f` is bounded on the slab `e₁ ≤ ‖det g‖ ≤ e₂`; it is the form
in which the rows below consume every vector of the cut.  The two conjugated derivatives
`H ∓ I(E + F⁻)` are the port's `AutomorphicForm.OsAlg.lower`/`raise`; the three identities below
express each archimedean derivative through them and the character value `m`, so a bound on a cut
vector together with a bound on its two conjugates bounds all of its derivatives. -/

namespace CutDerivBound

/-- `f` is bounded on the determinant slab `e₁ ≤ ‖det g‖ ≤ e₂`. -/
private def BoundedOnDetSlab {K : Type} [Field K] [NumberField K] (e₁ e₂ : ℝ)
    (f : AdelicGL2 (𝓞 K) K → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ g : AdelicGL2 (𝓞 K) K,
    NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc e₁ e₂ → ‖f g‖ ≤ C

private theorem bdd_add {K : Type} [Field K] [NumberField K] {e₁ e₂ : ℝ}
    {f₁ f₂ : AdelicGL2 (𝓞 K) K → ℂ} (h₁ : BoundedOnDetSlab e₁ e₂ f₁)
    (h₂ : BoundedOnDetSlab e₁ e₂ f₂) : BoundedOnDetSlab e₁ e₂ (f₁ + f₂) := by
  obtain ⟨C₁, hC₁, h₁⟩ := h₁
  obtain ⟨C₂, hC₂, h₂⟩ := h₂
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun g hg => ?_⟩
  rw [Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (h₁ g hg) (h₂ g hg))

private theorem bdd_smul {K : Type} [Field K] [NumberField K] {e₁ e₂ : ℝ}
    {f : AdelicGL2 (𝓞 K) K → ℂ} (h : BoundedOnDetSlab e₁ e₂ f) (a : ℂ) :
    BoundedOnDetSlab e₁ e₂ (a • f) := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨‖a‖ * C, mul_nonneg (norm_nonneg _) hC, fun g hg => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (h g hg) (norm_nonneg _)

private theorem bdd_sub {K : Type} [Field K] [NumberField K] {e₁ e₂ : ℝ}
    {f₁ f₂ : AdelicGL2 (𝓞 K) K → ℂ} (h₁ : BoundedOnDetSlab e₁ e₂ f₁)
    (h₂ : BoundedOnDetSlab e₁ e₂ f₂) : BoundedOnDetSlab e₁ e₂ (f₁ - f₂) := by
  have h : f₁ - f₂ = f₁ + (-1 : ℂ) • f₂ := by
    funext g; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h]
  exact bdd_add h₁ (bdd_smul h₂ _)

private theorem bdd_of_rpow {K : Type} [Field K] [NumberField K] {e₁ e₂ : ℝ} (he₁ : 0 < e₁)
    {z : AdelicGL2 (𝓞 K) K → ℂ} {a : ℝ}
    (h : ∃ M : ℝ, ∀ g : AdelicGL2 (𝓞 K) K,
      ‖z g‖ ≤ M * NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ a) :
    BoundedOnDetSlab e₁ e₂ z := by
  obtain ⟨M, hM⟩ := h
  refine ⟨|M| * max (e₁ ^ a) (e₂ ^ a), mul_nonneg (abs_nonneg _)
    ((Real.rpow_nonneg he₁.le a).trans (le_max_left _ _)), fun g hg => (hM g).trans ?_⟩
  set t := NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) with ht
  have ht0 : 0 ≤ t ^ a := Real.rpow_nonneg (he₁.le.trans hg.1) a
  have hta : t ^ a ≤ max (e₁ ^ a) (e₂ ^ a) := by
    rcases le_or_gt 0 a with ha | ha
    · exact (Real.rpow_le_rpow (he₁.le.trans hg.1) hg.2 ha).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos he₁ hg.1 ha.le).trans (le_max_left _ _)
  exact (mul_le_mul_of_nonneg_right (le_abs_self M) ht0).trans
    (mul_le_mul_of_nonneg_left hta (abs_nonneg _))

private theorem two_mul_I_ne_zero : (2 * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero two_ne_zero Complex.I_ne_zero

private theorem archDerivAt_H_eq_lower_raise {K : Type} [Field K] [NumberField K]
    {w : InfinitePlace K} (hw : w.IsReal) (x : AdelicGL2 (𝓞 K) K → ℂ) :
    archDerivAt hw .H x =
      (1 / 2 : ℂ) • (AutomorphicForm.OsAlg.lower hw x + AutomorphicForm.OsAlg.raise hw x) := by
  funext g
  simp only [AutomorphicForm.OsAlg.lower, AutomorphicForm.OsAlg.raise, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

private theorem archDerivAt_E_eq_lower_raise {K : Type} [Field K] [NumberField K]
    {w : InfinitePlace K} (hw : w.IsReal) (m : ℤ) (x : AdelicGL2 (𝓞 K) K → ℂ)
    (hxs : IsArchSmoothAt hw x) (hxm : HasArchCharacterAt₀ K w (archWeightCharAt hw m) x) :
    archDerivAt hw .E x =
      ((2 * Complex.I)⁻¹ / 2 : ℂ) •
          (AutomorphicForm.OsAlg.raise hw x - AutomorphicForm.OsAlg.lower hw x) +
        (Complex.I * m / 2 : ℂ) • x := by
  have hW :=
    AutomorphicForm.archDerivAt_E_sub_archDerivAt_Fm_eq_smul_of_hasArchCharacterAt K w hw m x hxs hxm
  have hκ : ((2 * Complex.I)⁻¹ : ℂ) * (2 * Complex.I) = 1 := inv_mul_cancel₀ two_mul_I_ne_zero
  funext g
  have hWg := congrFun hW g
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hWg
  simp only [AutomorphicForm.OsAlg.lower, AutomorphicForm.OsAlg.raise, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination (-(archDerivAt hw .E x g + archDerivAt hw .Fm x g) / 2) * hκ + (1 / 2 : ℂ) * hWg

private theorem archDerivAt_Fm_eq_lower_raise {K : Type} [Field K] [NumberField K]
    {w : InfinitePlace K} (hw : w.IsReal) (m : ℤ) (x : AdelicGL2 (𝓞 K) K → ℂ)
    (hxs : IsArchSmoothAt hw x) (hxm : HasArchCharacterAt₀ K w (archWeightCharAt hw m) x) :
    archDerivAt hw .Fm x =
      ((2 * Complex.I)⁻¹ / 2 : ℂ) •
          (AutomorphicForm.OsAlg.raise hw x - AutomorphicForm.OsAlg.lower hw x) -
        (Complex.I * m / 2 : ℂ) • x := by
  have hW :=
    AutomorphicForm.archDerivAt_E_sub_archDerivAt_Fm_eq_smul_of_hasArchCharacterAt K w hw m x hxs hxm
  have hκ : ((2 * Complex.I)⁻¹ : ℂ) * (2 * Complex.I) = 1 := inv_mul_cancel₀ two_mul_I_ne_zero
  funext g
  have hWg := congrFun hW g
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hWg
  simp only [AutomorphicForm.OsAlg.lower, AutomorphicForm.OsAlg.raise, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination (-(archDerivAt hw .E x g + archDerivAt hw .Fm x g) / 2) * hκ - (1 / 2 : ℂ) * hWg

private theorem bdd_archDerivAt {K : Type} [Field K] [NumberField K] {e₁ e₂ : ℝ}
    {w : InfinitePlace K} (hw : w.IsReal) (m : ℤ) {x : AdelicGL2 (𝓞 K) K → ℂ}
    (hxs : IsArchSmoothAt hw x) (hxm : HasArchCharacterAt₀ K w (archWeightCharAt hw m) x)
    (h0 : BoundedOnDetSlab e₁ e₂ x) (hL : BoundedOnDetSlab e₁ e₂ (AutomorphicForm.OsAlg.lower hw x))
    (hR : BoundedOnDetSlab e₁ e₂ (AutomorphicForm.OsAlg.raise hw x)) (d : ArchDir) :
    BoundedOnDetSlab e₁ e₂ (archDerivAt hw d x) := by
  cases d
  · rw [archDerivAt_H_eq_lower_raise hw x]
    exact bdd_smul (bdd_add hL hR) _
  · rw [archDerivAt_E_eq_lower_raise hw m x hxs hxm]
    exact bdd_add (bdd_smul (bdd_sub hR hL) _) (bdd_smul h0 _)
  · rw [archDerivAt_Fm_eq_lower_raise hw m x hxs hxm]
    exact bdd_sub (bdd_smul (bdd_sub hR hL) _) (bdd_smul h0 _)

private theorem bdd_archDerivAt_two {K : Type} [Field K] [NumberField K] {e₁ e₂ : ℝ}
    {w : InfinitePlace K} (hw : w.IsReal) (m : ℤ) {x : AdelicGL2 (𝓞 K) K → ℂ}
    (hxs : IsArchSmoothAt hw x) (hxm : HasArchCharacterAt₀ K w (archWeightCharAt hw m) x)
    (hLs : IsArchSmoothAt hw (AutomorphicForm.OsAlg.lower hw x))
    (hRs : IsArchSmoothAt hw (AutomorphicForm.OsAlg.raise hw x))
    (d d' : ArchDir) (h0 : BoundedOnDetSlab e₁ e₂ (archDerivAt hw d x))
    (hL : BoundedOnDetSlab e₁ e₂ (archDerivAt hw d (AutomorphicForm.OsAlg.lower hw x)))
    (hR : BoundedOnDetSlab e₁ e₂ (archDerivAt hw d (AutomorphicForm.OsAlg.raise hw x))) :
    BoundedOnDetSlab e₁ e₂ (archDerivAt hw d (archDerivAt hw d' x)) := by
  cases d'
  · rw [archDerivAt_H_eq_lower_raise hw x, archDerivAt_smul, archDerivAt_add hLs hRs]
    exact bdd_smul (bdd_add hL hR) _
  · rw [archDerivAt_E_eq_lower_raise hw m x hxs hxm,
      archDerivAt_add ((hRs.sub hLs).smul _) (hxs.smul _), archDerivAt_smul, archDerivAt_smul,
      AutomorphicForm.OsAlg.archDerivAt_sub' hw hRs hLs]
    exact bdd_add (bdd_smul (bdd_sub hR hL) _) (bdd_smul h0 _)
  · rw [archDerivAt_Fm_eq_lower_raise hw m x hxs hxm]
    have h1 : ((2 * Complex.I)⁻¹ / 2 : ℂ) •
          (AutomorphicForm.OsAlg.raise hw x - AutomorphicForm.OsAlg.lower hw x) -
        (Complex.I * m / 2 : ℂ) • x =
        ((2 * Complex.I)⁻¹ / 2 : ℂ) •
          (AutomorphicForm.OsAlg.raise hw x - AutomorphicForm.OsAlg.lower hw x) +
          (-(Complex.I * m / 2) : ℂ) • x := by
      funext g; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, archDerivAt_add ((hRs.sub hLs).smul _) (hxs.smul _), archDerivAt_smul, archDerivAt_smul,
      AutomorphicForm.OsAlg.archDerivAt_sub' hw hRs hLs]
    exact bdd_add (bdd_smul (bdd_sub hR hL) _) (bdd_smul h0 _)

private theorem main_ofChar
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
    (hreal : ∀ v : InfinitePlace K, v.IsReal)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (χ : ∀ v : InfinitePlace K, rowIsometrySubgroup₀ v.Completion →* ℂˣ)
    (w : InfinitePlace K) (hw : w.IsReal) (n : ℤ) (hχ : χ w = archWeightCharAt hw n)
    (y : AdelicGL2 (𝓞 K) K → ℂ)
    (hy : y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K (ArchTypeFamily.ofChar K χ))
    (e₁ e₂ : ℝ) (he₁ : 0 < e₁) (_he : e₁ < e₂) :
    ∃ B : ℝ, ∀ g : AdelicGL2 (𝓞 K) K,
      NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc e₁ e₂ →
      ‖y g‖ ≤ B ∧ (∀ d : ArchDir, ‖archDerivAt hw d y g‖ ≤ B) ∧
        (∀ d d' : ArchDir, ‖archDerivAt hw d (archDerivAt hw d' y) g‖ ≤ B) := by
  classical

  let χ' : ℤ → ∀ v : InfinitePlace K, rowIsometrySubgroup₀ v.Completion →* ℂˣ :=
    fun m => Function.update χ w (archWeightCharAt hw m)
  have hχ' : ∀ (m : ℤ) (v : InfinitePlace K), v ≠ w → χ' m v = χ v :=
    fun m v hv => Function.update_of_ne hv _ _
  have hχ'w : ∀ m : ℤ, χ' m w = archWeightCharAt hw m := fun m => Function.update_self _ _ _
  have hχ'χ' : ∀ (m₀ m : ℤ) (v : InfinitePlace K), v ≠ w → χ' m v = χ' m₀ v :=
    fun m₀ m v hv => by rw [hχ' m v hv, hχ' m₀ v hv]

  let cut : AutomorphicForm.ArchTypeFamily K → Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ) :=
    fun tys => V ⊓ levelInvariantSubmodule K (cutPins K c u d₁ d₂ T) N ⊓ archCutSubmodule K tys

  have bdd_of_cut : ∀ (tys : AutomorphicForm.ArchTypeFamily K) (z : AdelicGL2 (𝓞 K) K → ℂ),
      z ∈ cut tys → BoundedOnDetSlab e₁ e₂ z := fun tys z hz =>
    bdd_of_rpow he₁ (AutomorphicForm.CuspidalConstituent.exists_norm_le_mul_ideleNorm_det_rpow_of_isCuspConstituent
      K c u d₁ d₂ T hc hd₁ hd hcov ξ N hN tys V hV z hz w₀ hξ)
  have smooth_of_cut : ∀ (tys : AutomorphicForm.ArchTypeFamily K) (z : AdelicGL2 (𝓞 K) K → ℂ),
      z ∈ cut tys → IsArchSmoothAt hw z := fun tys z hz =>
    (AutomorphicForm.CuspidalConstituent.isArchSmoothAt_and_continuous_foldr_archDerivAt_of_mem_cut
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys z hz w hw []).1
  have weight_of_cut : ∀ (χ₁ : ∀ v : InfinitePlace K, rowIsometrySubgroup₀ v.Completion →* ℂˣ) (m : ℤ)
      (hm : χ₁ w = archWeightCharAt hw m) (z : AdelicGL2 (𝓞 K) K → ℂ),
      z ∈ cut (ArchTypeFamily.ofChar K χ₁) →
      HasArchCharacterAt₀ K w (archWeightCharAt hw m) z := fun χ₁ m hm z hz => by
    have h := (AutomorphicForm.mem_archCutSubmodule_ofChar_iff K χ₁ z).mp (Submodule.mem_inf.mp hz).2 w
    rwa [hm] at h

  have step : ∀ (m : ℤ) (z : AdelicGL2 (𝓞 K) K → ℂ), z ∈ cut (ArchTypeFamily.ofChar K (χ' m)) →
      AutomorphicForm.OsAlg.lower hw z ∈ cut (ArchTypeFamily.ofChar K (χ' (m - 2))) ∧
      AutomorphicForm.OsAlg.raise hw z ∈ cut (ArchTypeFamily.ofChar K (χ' (m + 2))) := by
    intro m z hz
    have hG := AutomorphicForm.CuspidalConstituent.iterate_lower_mem_cut_ofChar_and_iterate_raise_mem_cut_ofChar
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV hreal N hN (χ' m) w hw m (hχ'w m) χ' (hχ'χ' m) hχ'w z hz
    refine ⟨?_, ?_⟩
    · have h := hG.1 1
      simp only [Function.iterate_one, Nat.cast_one, mul_one] at h
      exact h
    · have h := hG.2 1
      simp only [Function.iterate_one, Nat.cast_one, mul_one] at h
      exact h

  have hχ'n : χ' n = χ := by
    funext v
    by_cases hv : v = w
    · subst hv; rw [hχ'w, hχ]
    · exact hχ' n v hv
  have hy' : y ∈ cut (ArchTypeFamily.ofChar K (χ' n)) := by rw [hχ'n]; exact hy

  obtain ⟨hLy, hRy⟩ := step n y hy'
  obtain ⟨hLLy, hRLy⟩ := step (n - 2) (AutomorphicForm.OsAlg.lower hw y) hLy
  obtain ⟨hLRy, hRRy⟩ := step (n + 2) (AutomorphicForm.OsAlg.raise hw y) hRy

  have sy := smooth_of_cut _ y hy'
  have sLy := smooth_of_cut _ _ hLy
  have sRy := smooth_of_cut _ _ hRy
  have wy := weight_of_cut (χ' n) n (hχ'w n) y hy'
  have wLy := weight_of_cut (χ' (n - 2)) (n - 2) (hχ'w (n - 2)) _ hLy
  have wRy := weight_of_cut (χ' (n + 2)) (n + 2) (hχ'w (n + 2)) _ hRy

  have by0 := bdd_of_cut _ y hy'
  have bLy := bdd_of_cut _ _ hLy
  have bRy := bdd_of_cut _ _ hRy
  have bLLy := bdd_of_cut _ _ hLLy
  have bRLy := bdd_of_cut _ _ hRLy
  have bLRy := bdd_of_cut _ _ hLRy
  have bRRy := bdd_of_cut _ _ hRRy

  have b1 : ∀ d, BoundedOnDetSlab e₁ e₂ (archDerivAt hw d y) :=
    bdd_archDerivAt hw n sy wy by0 bLy bRy
  have b1L : ∀ d, BoundedOnDetSlab e₁ e₂ (archDerivAt hw d (AutomorphicForm.OsAlg.lower hw y)) :=
    bdd_archDerivAt hw (n - 2) sLy wLy bLy bLLy bRLy
  have b1R : ∀ d, BoundedOnDetSlab e₁ e₂ (archDerivAt hw d (AutomorphicForm.OsAlg.raise hw y)) :=
    bdd_archDerivAt hw (n + 2) sRy wRy bRy bLRy bRRy

  have b2 : ∀ d d', BoundedOnDetSlab e₁ e₂ (archDerivAt hw d (archDerivAt hw d' y)) := fun d d' =>
    bdd_archDerivAt_two hw n sy wy sLy sRy d d' (b1 d) (b1L d) (b1R d)

  obtain ⟨C₀, hC₀, h₀⟩ := by0
  choose C₁ hC₁ h₁ using b1
  choose C₂ hC₂ h₂ using b2
  refine ⟨C₀ + (C₁ .H + C₁ .E + C₁ .Fm) +
    (C₂ .H .H + C₂ .H .E + C₂ .H .Fm + C₂ .E .H + C₂ .E .E + C₂ .E .Fm +
      C₂ .Fm .H + C₂ .Fm .E + C₂ .Fm .Fm),
    fun g hg => ⟨?_, fun d => ?_, fun d d' => ?_⟩⟩
  · have := h₀ g hg
    have := hC₁ .H; have := hC₁ .E; have := hC₁ .Fm
    have := hC₂ .H .H; have := hC₂ .H .E; have := hC₂ .H .Fm
    have := hC₂ .E .H; have := hC₂ .E .E; have := hC₂ .E .Fm
    have := hC₂ .Fm .H; have := hC₂ .Fm .E; have := hC₂ .Fm .Fm
    linarith
  · have := h₁ d g hg
    have := hC₁ .H; have := hC₁ .E; have := hC₁ .Fm
    have := hC₂ .H .H; have := hC₂ .H .E; have := hC₂ .H .Fm
    have := hC₂ .E .H; have := hC₂ .E .E; have := hC₂ .E .Fm
    have := hC₂ .Fm .H; have := hC₂ .Fm .E; have := hC₂ .Fm .Fm
    cases d <;> linarith
  · have := h₂ d d' g hg
    have := hC₁ .H; have := hC₁ .E; have := hC₁ .Fm
    have := hC₂ .H .H; have := hC₂ .H .E; have := hC₂ .H .Fm
    have := hC₂ .E .H; have := hC₂ .E .E; have := hC₂ .E .Fm
    have := hC₂ .Fm .H; have := hC₂ .Fm .E; have := hC₂ .Fm .Fm
    cases d <;> cases d' <;> linarith

private theorem main_hasArchCharacterAt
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
    (w : InfinitePlace K) (hw : w.IsReal)
    (y : AdelicGL2 (𝓞 K) K → ℂ)
    (hy : y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys)
    (hpure : ∀ (v : InfinitePlace K) (hv : v.IsReal), ∃ m : ℤ, HasArchCharacterAt₀ K v (archWeightCharAt hv m) y)
    (n : ℤ) (hyn : HasArchCharacterAt₀ K w (archWeightCharAt hw n) y)
    (e₁ e₂ : ℝ) (he₁ : 0 < e₁) (_he : e₁ < e₂) :
    ∃ B : ℝ, ∀ g : AdelicGL2 (𝓞 K) K,
      NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc e₁ e₂ →
      ‖y g‖ ≤ B ∧ (∀ d : ArchDir, ‖archDerivAt hw d y g‖ ≤ B) ∧
        (∀ d d' : ArchDir, ‖archDerivAt hw d (archDerivAt hw d' y) g‖ ≤ B) := by
  classical

  let cut : AutomorphicForm.ArchTypeFamily K → Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ) :=
    fun tys => V ⊓ levelInvariantSubmodule K (cutPins K c u d₁ d₂ T) N ⊓ archCutSubmodule K tys

  have bdd_of_cut : ∀ (tys : AutomorphicForm.ArchTypeFamily K) (z : AdelicGL2 (𝓞 K) K → ℂ),
      z ∈ cut tys → BoundedOnDetSlab e₁ e₂ z := fun tys z hz =>
    bdd_of_rpow he₁ (AutomorphicForm.CuspidalConstituent.exists_norm_le_mul_ideleNorm_det_rpow_of_isCuspConstituent
      K c u d₁ d₂ T hc hd₁ hd hcov ξ N hN tys V hV z hz w₀ hξ)
  have smooth_of_cut : ∀ (tys : AutomorphicForm.ArchTypeFamily K) (z : AdelicGL2 (𝓞 K) K → ℂ),
      z ∈ cut tys → IsArchSmoothAt hw z := fun tys z hz =>
    (AutomorphicForm.CuspidalConstituent.isArchSmoothAt_and_continuous_foldr_archDerivAt_of_mem_cut
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys z hz w hw []).1

  have step : ∀ (tys : AutomorphicForm.ArchTypeFamily K) (z : AdelicGL2 (𝓞 K) K → ℂ), z ∈ cut tys →
      (∀ (v : InfinitePlace K) (hv : v.IsReal), ∃ m : ℤ, HasArchCharacterAt₀ K v (archWeightCharAt hv m) z) →
      ∀ m : ℤ, HasArchCharacterAt₀ K w (archWeightCharAt hw m) z →
      ((∃ tys' : AutomorphicForm.ArchTypeFamily K, AutomorphicForm.OsAlg.lower hw z ∈ cut tys') ∧
        (∀ (v : InfinitePlace K) (hv : v.IsReal), ∃ m' : ℤ,
          HasArchCharacterAt₀ K v (archWeightCharAt hv m') (AutomorphicForm.OsAlg.lower hw z)) ∧
        HasArchCharacterAt₀ K w (archWeightCharAt hw (m - 2)) (AutomorphicForm.OsAlg.lower hw z)) ∧
      ((∃ tys' : AutomorphicForm.ArchTypeFamily K, AutomorphicForm.OsAlg.raise hw z ∈ cut tys') ∧
        (∀ (v : InfinitePlace K) (hv : v.IsReal), ∃ m' : ℤ,
          HasArchCharacterAt₀ K v (archWeightCharAt hv m') (AutomorphicForm.OsAlg.raise hw z)) ∧
        HasArchCharacterAt₀ K w (archWeightCharAt hw (m + 2)) (AutomorphicForm.OsAlg.raise hw z)) := by
    intro tys z hz hzp m hzm
    have hG :=
      AutomorphicForm.CuspidalConstituent.exists_iterate_lower_mem_cut_and_iterate_raise_mem_cut_of_hasArchCharacterAt
        K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys w hw z hz hzp m hzm
    obtain ⟨hGL, hGR⟩ := hG
    obtain ⟨hL1, hL2, hL3⟩ := hGL 1
    obtain ⟨hR1, hR2, hR3⟩ := hGR 1
    simp only [Function.iterate_one, Nat.cast_one, mul_one] at hL1 hL2 hL3 hR1 hR2 hR3
    refine ⟨⟨hL1, fun v hv => ?_, hL3⟩, ⟨hR1, fun v hv => ?_, hR3⟩⟩
    · by_cases hvw : v = w
      · subst hvw; exact ⟨m - 2, hL3⟩
      · obtain ⟨m', hm'⟩ := hzp v hv
        exact ⟨m', hL2 v hv m' hvw hm'⟩
    · by_cases hvw : v = w
      · subst hvw; exact ⟨m + 2, hR3⟩
      · obtain ⟨m', hm'⟩ := hzp v hv
        exact ⟨m', hR2 v hv m' hvw hm'⟩

  obtain ⟨⟨⟨tL, hLy⟩, pLy, wLy⟩, ⟨⟨tR, hRy⟩, pRy, wRy⟩⟩ := step tys y hy hpure n hyn
  obtain ⟨⟨⟨tLL, hLLy⟩, -, -⟩, ⟨⟨tRL, hRLy⟩, -, -⟩⟩ :=
    step tL (AutomorphicForm.OsAlg.lower hw y) hLy pLy (n - 2) wLy
  obtain ⟨⟨⟨tLR, hLRy⟩, -, -⟩, ⟨⟨tRR, hRRy⟩, -, -⟩⟩ :=
    step tR (AutomorphicForm.OsAlg.raise hw y) hRy pRy (n + 2) wRy

  have sy := smooth_of_cut _ y hy
  have sLy := smooth_of_cut _ _ hLy
  have sRy := smooth_of_cut _ _ hRy
  have wy := hyn

  have by0 := bdd_of_cut _ y hy
  have bLy := bdd_of_cut _ _ hLy
  have bRy := bdd_of_cut _ _ hRy
  have bLLy := bdd_of_cut _ _ hLLy
  have bRLy := bdd_of_cut _ _ hRLy
  have bLRy := bdd_of_cut _ _ hLRy
  have bRRy := bdd_of_cut _ _ hRRy

  have b1 : ∀ d, BoundedOnDetSlab e₁ e₂ (archDerivAt hw d y) :=
    bdd_archDerivAt hw n sy wy by0 bLy bRy
  have b1L : ∀ d, BoundedOnDetSlab e₁ e₂ (archDerivAt hw d (AutomorphicForm.OsAlg.lower hw y)) :=
    bdd_archDerivAt hw (n - 2) sLy wLy bLy bLLy bRLy
  have b1R : ∀ d, BoundedOnDetSlab e₁ e₂ (archDerivAt hw d (AutomorphicForm.OsAlg.raise hw y)) :=
    bdd_archDerivAt hw (n + 2) sRy wRy bRy bLRy bRRy

  have b2 : ∀ d d', BoundedOnDetSlab e₁ e₂ (archDerivAt hw d (archDerivAt hw d' y)) := fun d d' =>
    bdd_archDerivAt_two hw n sy wy sLy sRy d d' (b1 d) (b1L d) (b1R d)

  obtain ⟨C₀, hC₀, h₀⟩ := by0
  choose C₁ hC₁ h₁ using b1
  choose C₂ hC₂ h₂ using b2
  refine ⟨C₀ + (C₁ .H + C₁ .E + C₁ .Fm) +
    (C₂ .H .H + C₂ .H .E + C₂ .H .Fm + C₂ .E .H + C₂ .E .E + C₂ .E .Fm +
      C₂ .Fm .H + C₂ .Fm .E + C₂ .Fm .Fm),
    fun g hg => ⟨?_, fun d => ?_, fun d d' => ?_⟩⟩
  · have := h₀ g hg
    have := hC₁ .H; have := hC₁ .E; have := hC₁ .Fm
    have := hC₂ .H .H; have := hC₂ .H .E; have := hC₂ .H .Fm
    have := hC₂ .E .H; have := hC₂ .E .E; have := hC₂ .E .Fm
    have := hC₂ .Fm .H; have := hC₂ .Fm .E; have := hC₂ .Fm .Fm
    linarith
  · have := h₁ d g hg
    have := hC₁ .H; have := hC₁ .E; have := hC₁ .Fm
    have := hC₂ .H .H; have := hC₂ .H .E; have := hC₂ .H .Fm
    have := hC₂ .E .H; have := hC₂ .E .E; have := hC₂ .E .Fm
    have := hC₂ .Fm .H; have := hC₂ .Fm .E; have := hC₂ .Fm .Fm
    cases d <;> linarith
  · have := h₂ d d' g hg
    have := hC₁ .H; have := hC₁ .E; have := hC₁ .Fm
    have := hC₂ .H .H; have := hC₂ .H .E; have := hC₂ .H .Fm
    have := hC₂ .E .H; have := hC₂ .E .E; have := hC₂ .E .Fm
    have := hC₂ .Fm .H; have := hC₂ .Fm .E; have := hC₂ .Fm .Fm
    cases d <;> cases d' <;> linarith

end CutDerivBound

-- AutomorphicForm.CuspidalConstituent.exists_forall_norm_archDerivAt_le_of_mem_cut_ofChar_of_forall_isReal
theorem AutomorphicForm.CuspidalConstituent.exists_forall_norm_archDerivAt_le_of_mem_cut_ofChar_of_forall_isReal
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
    (hreal : ∀ v : InfinitePlace K, v.IsReal)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (χ : ∀ v : InfinitePlace K, rowIsometrySubgroup₀ v.Completion →* ℂˣ)
    (w : InfinitePlace K) (hw : w.IsReal) (n : ℤ) (hχ : χ w = archWeightCharAt hw n)
    (y : AdelicGL2 (𝓞 K) K → ℂ)
    (hy : y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K (ArchTypeFamily.ofChar K χ))
    (e₁ e₂ : ℝ) (he₁ : 0 < e₁) (he : e₁ < e₂) :
    ∃ B : ℝ, ∀ g : AdelicGL2 (𝓞 K) K,
      NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc e₁ e₂ →
      ‖y g‖ ≤ B ∧ (∀ d : ArchDir, ‖archDerivAt hw d y g‖ ≤ B) ∧
        (∀ d d' : ArchDir, ‖archDerivAt hw d (archDerivAt hw d' y) g‖ ≤ B)
  :=
  CutDerivBound.main_ofChar K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV w₀ hξ hreal N hN χ w hw n hχ y hy
    e₁ e₂ he₁ he

-- AutomorphicForm.CuspidalConstituent.exists_forall_norm_archDerivAt_le_of_mem_cut_of_forall_hasArchCharacterAt
theorem AutomorphicForm.CuspidalConstituent.exists_forall_norm_archDerivAt_le_of_mem_cut_of_forall_hasArchCharacterAt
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
    (w : InfinitePlace K) (hw : w.IsReal)
    (y : AdelicGL2 (𝓞 K) K → ℂ)
    (hy : y ∈ V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys)
    (hpure : ∀ (v : InfinitePlace K) (hv : v.IsReal), ∃ m : ℤ, HasArchCharacterAt₀ K v (archWeightCharAt hv m) y)
    (n : ℤ) (hyn : HasArchCharacterAt₀ K w (archWeightCharAt hw n) y)
    (e₁ e₂ : ℝ) (he₁ : 0 < e₁) (he : e₁ < e₂) :
    ∃ B : ℝ, ∀ g : AdelicGL2 (𝓞 K) K,
      NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc e₁ e₂ →
      ‖y g‖ ≤ B ∧ (∀ d : ArchDir, ‖archDerivAt hw d y g‖ ≤ B) ∧
        (∀ d d' : ArchDir, ‖archDerivAt hw d (archDerivAt hw d' y) g‖ ≤ B)
  :=
  CutDerivBound.main_hasArchCharacterAt K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV w₀ hξ N hN tys w hw y hy
    hpure n hyn e₁ e₂ he₁ he

/-! ## The eigenvector criterion: the window monotonicity behind it

A vector of the isotypic-and-arch-cut intersection that is a right-convolution eigenvector is a sum
of constituent vectors: the pin's argument decomposes the projection to the cuspidal carrier into
irreducible cuspidal subrepresentations, writes `φ` as the sum of its components, and shows that
each non-zero component meets its constituent.  The window monotonicity lemmas below let the
argument run at a window whose lower cut bound is positive. -/

namespace CutWindow

private theorem isIsotypicCuspFormAt_mono (F : Type) [Field F] [NumberField F]
    {D D' : Set (AdelicGL2 (𝓞 F) F)} (hsub : D' ⊆ D)
    (ξ : (⊤ : Subgroup (NumberField.AdeleRing (𝓞 F) F)ˣ) →* ℂˣ) (N : Ideal (𝓞 F))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (Ψ : HeckeEigensystem F ℂ)
    {φ : AdelicGL2 (𝓞 F) F → ℂ}
    (h : IsIsotypicCuspFormAt F (productionPinsOf F D
      (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
      (adelicBox F)) ξ N S Ψ φ) :
    IsIsotypicCuspFormAt F (productionPinsOf F D'
      (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
      (adelicBox F)) ξ N S Ψ φ :=
  ⟨AutomorphicForm.CuspidalConstituent.Mono.isSmoothCuspAutomorphicFnAt_mono hsub (adelicBox F)
      h.smoothCusp,
    h.continuous, h.level_invariant, h.hecke_eigen, h.central_eigen⟩

private theorem isotypicCuspSubmodule_mono (F : Type) [Field F] [NumberField F]
    {D D' : Set (AdelicGL2 (𝓞 F) F)} (hsub : D' ⊆ D)
    (ξ : (⊤ : Subgroup (NumberField.AdeleRing (𝓞 F) F)ˣ) →* ℂˣ) (N : Ideal (𝓞 F))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (Ψ : HeckeEigensystem F ℂ) :
    isotypicCuspSubmodule F (productionPinsOf F D
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ ≤
      isotypicCuspSubmodule F (productionPinsOf F D'
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ := by
  unfold isotypicCuspSubmodule
  exact Submodule.span_mono fun φ hφ => isIsotypicCuspFormAt_mono F hsub ξ N S Ψ hφ

private theorem isCuspSubrep_of_eq (F : Type) [Field F] [NumberField F]
    {D D' : Set (AdelicGL2 (𝓞 F) F)}
    (ξ : (⊤ : Subgroup (NumberField.AdeleRing (𝓞 F) F)ˣ) →* ℂˣ)
    (heq : cuspKFiniteSubmodule F (productionPinsOf F D
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ =
      cuspKFiniteSubmodule F (productionPinsOf F D'
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ)
    {V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ)}
    (h : IsCuspSubrep F (productionPinsOf F D
      (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
      (adelicBox F)) ξ V) :
    IsCuspSubrep F (productionPinsOf F D'
      (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
      (adelicBox F)) ξ V :=
  ⟨heq ▸ h.le, h.rightTranslate_fin_mem, h.rightTranslate_arch_mem, h.rightConv_mem⟩

private theorem isCuspConstituent_of_eq (F : Type) [Field F] [NumberField F]
    {D D' : Set (AdelicGL2 (𝓞 F) F)}
    (ξ : (⊤ : Subgroup (NumberField.AdeleRing (𝓞 F) F)ˣ) →* ℂˣ)
    (heq : cuspKFiniteSubmodule F (productionPinsOf F D
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ =
      cuspKFiniteSubmodule F (productionPinsOf F D'
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ)
    {V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ)}
    (h : IsCuspConstituent F (productionPinsOf F D
      (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
      (adelicBox F)) ξ V) :
    IsCuspConstituent F (productionPinsOf F D'
      (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
      (adelicBox F)) ξ V :=
  ⟨isCuspSubrep_of_eq F ξ heq h.1, h.2.1,
    fun W hW hWV => h.2.2 W (isCuspSubrep_of_eq F ξ heq.symm hW) hWV⟩

/-- Enlarging the lower cut bound shrinks the centre-cut covering. -/
private theorem window_mono (F : Type) [Field F] [NumberField F] (c u d₁ d₂ d₁' : ℝ)
    (T : Finset (AdelicGL2 (𝓞 F) F)) (hle : d₁ ≤ d₁') :
    (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁' d₂) ⊆
      ⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂ :=
  AutomorphicForm.CuspidalConstituent.CutWindow.window_mono_left hle T

private theorem cuspConstituentMeets_of_le (F : Type) [Field F] [NumberField F]
    {D D' : Set (AdelicGL2 (𝓞 F) F)}
    (ξ : (⊤ : Subgroup (NumberField.AdeleRing (𝓞 F) F)ˣ) →* ℂˣ) (N : Ideal (𝓞 F))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (Ψ : HeckeEigensystem F ℂ)
    {V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ)}
    (hle : V ≤ cuspKFiniteSubmodule F (productionPinsOf F D'
      (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
      (adelicBox F)) ξ)
    (h : CuspConstituentMeets F (productionPinsOf F D
      (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
      (adelicBox F)) ξ N S Ψ V) :
    CuspConstituentMeets F (productionPinsOf F D'
      (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
      (adelicBox F)) ξ N S Ψ V := by
  obtain ⟨ψ, hψV, hψ0, hI⟩ := h
  have hsc := (AutomorphicForm.CuspidalConstituent.continuous_and_isSmoothCuspAutomorphicFnAt_rightTranslate_of_mem_cuspKFiniteSubmodule
    F D' _ _ ξ ψ (hle hψV)).2 1
  have e1 : rightTranslate F 1 ψ = ψ := by funext x; rw [rightTranslate_apply, mul_one]
  rw [e1] at hsc
  exact ⟨ψ, hψV, hψ0, ⟨hsc, hI.continuous, hI.level_invariant, hI.hecke_eigen, hI.central_eigen⟩⟩

private theorem false_of_coversModCentre_of_nonpos (F : Type) [Field F] [NumberField F]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F)) (hd₂ : d₂ ≤ 0)
    (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)) : False := by
  obtain ⟨γ, z, hmem⟩ := hcov 1
  simp only [Set.mem_iUnion, Set.mem_image] at hmem
  obtain ⟨x, -, g, hg, -⟩ := hmem
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  have h := ((mem_centreCutSiegelSet_iff.mp hg).2.2.2 v₀).2
  exact absurd (h.trans hd₂) (not_le.mpr (NumberField.AdelicVolume.archDetNorm_pos v₀ g))

/-- **The eigenvector criterion, in the cut's language.** A vector of the isotypic-and-arch-cut
intersection that is an eigenvector of right convolution by a factorizable test function lies in the
supremum of the cusp constituents. This is the pin's 130-line engine, public because the next consumer
of the criterion (the sum decomposition of the same space) cites it. -/
theorem core
    (F : Type) [Field F] [NumberField F] (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hc : 0 < c) (hd₁ : 0 < d₁)
    (hd : d₁ < d₂) (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).Z →* ℂˣ)
    (N : Ideal (𝓞 F)) (_hN : N ≠ ⊥) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (tys : AutomorphicForm.ArchTypeFamily F) (Ψ : HeckeEigensystem F ℂ)
    (f : AdelicGL2 (𝓞 F) F → ℂ) (hf : IsFactorizableTestFn F f) (lam : ℂ) (hlam : lam ≠ 0)
    (φ : AdelicGL2 (𝓞 F) F → ℂ)
    (hφ : φ ∈ isotypicCuspSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ ⊓ archCutSubmodule F tys)
    (heig : rightConv F φ f = lam • φ) :
    φ ∈ ⨆ (V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ))
        (_ : IsCuspConstituent F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ V ∧ CuspConstituentMeets F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ V ∧
              V ⊓ archCutSubmodule F tys ≠ ⊥), V := by
  classical
  by_cases hφ0 : φ = 0
  · rw [hφ0]; exact Submodule.zero_mem _

  have hφI : IsIsotypicCuspFormAt F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
      (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
      (adelicBox F)) ξ N S Ψ φ :=
    AutomorphicForm.isIsotypicCuspFormAt_of_mem_isotypicCuspSubmodule F _ _ _ ξ N S Ψ φ hφ.1 hφ0
  have hφc : Continuous φ := hφI.continuous

  obtain ⟨f', hf', hft', heig'⟩ :=
    AutomorphicForm.exists_isFactorizableTestFn_isArchBiFinite_rightConv_eq_smul_of_rightConv_eq_smul
      F tys φ hφc hφ.2 f hf lam heig

  have hφK :=
    AutomorphicForm.mem_cuspKFiniteSubmodule_of_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_rightConv_eq_smul
      F c u d₁ d₂ T hc hd₁ hd hcov ξ N S Ψ tys f' hf' lam hlam φ hφ heig'
  obtain ⟨α, β, Φ₀, hΦ₀⟩ := AutomorphicForm.CuspidalSpectrum.exists_isSlabFundamentalDomain F
  have hKle := AutomorphicForm.CuspidalSpectrum.cuspKFiniteSubmodule_le_cuspMemberSubmodule
    F c u d₁ d₂ T hc hd₁ hd hcov ξ hΦ₀
  have hφm : φ ∈ cuspMemberSubmodule F Φ₀ ξ := hKle hφK

  obtain ⟨σ, hσ⟩ :=
    AutomorphicForm.CuspidalSpectrum.exists_hasModulus_of_isAutomorphicFnAt_of_continuous F
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂) ξ φ hφI.smoothCusp.1.1 hφc hφ0

  obtain ⟨Tc, hTc, hcpt⟩ :=
    AutomorphicForm.CuspidalSpectrum.exists_isCuspLift_rightConv_isCompactOperator F hΦ₀ σ ξ hσ f' hf'
  have hconvm : rightConv F φ f' ∈ cuspMemberSubmodule F Φ₀ ξ := by
    rw [heig']; exact Submodule.smul_mem _ _ hφm
  have hv : Tc (toCuspSubcarrier F hΦ₀ σ ξ ⟨φ, hφm⟩) = lam • toCuspSubcarrier F hΦ₀ σ ξ ⟨φ, hφm⟩ := by
    rw [hTc ⟨φ, hφm⟩ hconvm]
    have e : (⟨rightConv F φ f', hconvm⟩ : ↥(cuspMemberSubmodule F Φ₀ ξ)) = lam • ⟨φ, hφm⟩ :=
      Subtype.ext heig'
    rw [e, map_smul]

  obtain ⟨n, Mi, vs, hirr, horth, heigen, hsum⟩ :=
    AutomorphicForm.CuspidalSpectrum.exists_orthogonal_isIrreducibleCuspSubrep_sum_eq_of_apply_eq_smul
      F hΦ₀ σ ξ hσ f' hf' tys hft' Tc hTc hcpt lam hlam _ hv

  have hrep : ∀ i : Fin n, ∃ (ψ : AdelicGL2 (𝓞 F) F → ℂ) (hψ : ψ ∈ cuspMemberSubmodule F Φ₀ ξ),
      toCuspSubcarrier F hΦ₀ σ ξ ⟨ψ, hψ⟩ = vs i ∧ rightConv F ψ f' = lam • ψ := fun i =>
    AutomorphicForm.CuspidalSpectrum.exists_mem_cuspMemberSubmodule_toCuspSubcarrier_eq_rightConv_eq_smul
      F hΦ₀ σ ξ hσ f' hf' Tc hTc lam hlam (vs i) (heigen i).2
  choose ψs hψm hψcl hψeig using hrep
  have hψK : ∀ i, ψs i ∈ cuspKFiniteSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
      (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
      (adelicBox F)) ξ := fun i =>
    AutomorphicForm.CuspidalSpectrum.mem_cuspKFiniteSubmodule_of_mem_cuspMemberSubmodule_of_rightConv_eq_smul
      F c u d₁ d₂ T hc hd₁ hd hcov ξ hΦ₀ tys f' hf' hft' lam hlam (ψs i) (hψm i) (hψeig i)
  have hV : ∀ i, ∃ V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ),
      IsCuspConstituent F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ V ∧
      ∀ ψ, ψ ∈ V ↔ ψ ∈ cuspKFiniteSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
          (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
          (adelicBox F)) ξ ∧
        ∃ h : ψ ∈ cuspMemberSubmodule F Φ₀ ξ, toCuspSubcarrier F hΦ₀ σ ξ ⟨ψ, h⟩ ∈ Mi i := fun i =>
    AutomorphicForm.CuspidalSpectrum.exists_isCuspConstituent_forall_mem_iff_toCuspSubcarrier_mem_of_isIrreducibleCuspSubrep
      F c u d₁ d₂ T hc hd₁ hd hcov ξ σ hσ hΦ₀ (Mi i) (hirr i)
  choose Vs hVc hVmem using hV
  have hψMi : ∀ i, toCuspSubcarrier F hΦ₀ σ ξ ⟨ψs i, hψm i⟩ ∈ Mi i := fun i => by
    rw [hψcl i]; exact (heigen i).1
  have hψV : ∀ i, ψs i ∈ Vs i := fun i => (hVmem i (ψs i)).mpr ⟨hψK i, hψm i, hψMi i⟩

  have hperp : ∀ i, toCuspSubcarrier F hΦ₀ σ ξ ⟨φ, hφm⟩ -
      toCuspSubcarrier F hΦ₀ σ ξ ⟨ψs i, hψm i⟩ ∈ (Mi i)ᗮ := by
    intro i
    have e : toCuspSubcarrier F hΦ₀ σ ξ ⟨φ, hφm⟩ - toCuspSubcarrier F hΦ₀ σ ξ ⟨ψs i, hψm i⟩ =
        ∑ j ∈ Finset.univ.erase i, vs j := by
      rw [hψcl i, hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
    rw [e]
    refine Submodule.sum_mem _ (fun j hj => ?_)
    have hne : i ≠ j := fun h => (Finset.ne_of_mem_erase hj) h.symm
    exact (horth hne).symm.le (heigen j).1

  have hmeets : ∀ i, IsIsotypicCuspFormAt F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
      (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
      (adelicBox F)) ξ N S Ψ (ψs i) := fun i =>
    AutomorphicForm.CuspidalSpectrum.isIsotypicCuspFormAt_of_mem_of_sub_mem_orthogonal
      F c u d₁ d₂ T hc hd₁ hd hcov ξ σ hσ hΦ₀ N S Ψ (Mi i) (hirr i).isClosedCuspSubrep
      φ hφI hφm (ψs i) (hψK i) (hψm i) (hψMi i) (hperp i)

  have hφsum : φ = ∑ i, ψs i := by
    have hSm : (∑ i, ψs i) ∈ cuspMemberSubmodule F Φ₀ ξ := Submodule.sum_mem _ (fun i _ => hψm i)
    have hsub : φ - ∑ i, ψs i ∈ contMemberSubmodule F Φ₀ ξ :=
      ⟨(memberSubmodule F Φ₀ ξ).sub_mem hφm.1.1.1 hSm.1.1.1, hφc.sub hSm.2⟩
    have hcl : toCuspSubcarrier F hΦ₀ σ ξ ⟨∑ i, ψs i, hSm⟩ =
        ∑ i, toCuspSubcarrier F hΦ₀ σ ξ ⟨ψs i, hψm i⟩ := by
      have e : (⟨∑ i, ψs i, hSm⟩ : ↥(cuspMemberSubmodule F Φ₀ ξ)) =
          ∑ i, (⟨ψs i, hψm i⟩ : ↥(cuspMemberSubmodule F Φ₀ ξ)) := by
        apply Subtype.ext; simp
      rw [e, map_sum]
    have h0 : toCarrier F hΦ₀ σ ξ ⟨φ - ∑ i, ψs i, hsub.1⟩ = 0 := by
      have e1 : (⟨φ - ∑ i, ψs i, hsub.1⟩ : ↥(memberSubmodule F Φ₀ ξ)) =
          ⟨φ, hφm.1.1.1⟩ - ⟨∑ i, ψs i, hSm.1.1.1⟩ := rfl
      have e2 : (toCuspSubcarrier F hΦ₀ σ ξ ⟨φ, hφm⟩ : Carrier F Φ₀ σ) =
          toCarrier F hΦ₀ σ ξ ⟨φ, hφm.1.1.1⟩ := rfl
      have e3 : (toCuspSubcarrier F hΦ₀ σ ξ ⟨∑ i, ψs i, hSm⟩ : Carrier F Φ₀ σ) =
          toCarrier F hΦ₀ σ ξ ⟨∑ i, ψs i, hSm.1.1.1⟩ := rfl
      have e4 : toCuspSubcarrier F hΦ₀ σ ξ ⟨φ, hφm⟩ =
          toCuspSubcarrier F hΦ₀ σ ξ ⟨∑ i, ψs i, hSm⟩ := by
        rw [hcl, hsum]; exact Finset.sum_congr rfl (fun i _ => (hψcl i).symm)
      rw [e1, map_sub, ← e2, ← e3, e4, sub_self]
    have := AutomorphicForm.CuspidalSpectrum.eq_zero_of_toCarrier_eq_zero F hΦ₀ σ ξ
      (φ - ∑ i, ψs i) hsub h0
    rwa [sub_eq_zero] at this

  rw [hφsum]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  by_cases hψ0 : ψs i = 0
  · rw [hψ0]; exact Submodule.zero_mem _
  have hψt : ψs i ∈ archCutSubmodule F tys := by
    have e : ψs i = lam⁻¹ • rightConv F (ψs i) f' := by
      rw [hψeig i, smul_smul, inv_mul_cancel₀ hlam, one_smul]
    rw [e]
    exact Submodule.smul_mem _ _
      (AutomorphicForm.rightConv_mem_archCutSubmodule_of_isArchBiFinite F tys (ψs i) (hψm i).2 f' hf' hft')
  have hcut : Vs i ⊓ archCutSubmodule F tys ≠ ⊥ := by
    intro h
    have : ψs i ∈ Vs i ⊓ archCutSubmodule F tys := Submodule.mem_inf.mpr ⟨hψV i, hψt⟩
    rw [h] at this
    exact hψ0 ((Submodule.mem_bot ℂ).mp this)
  exact Submodule.mem_iSup_of_mem (Vs i)
    (Submodule.mem_iSup_of_mem ⟨hVc i, ⟨ψs i, hψV i, hψ0, hmeets i⟩, hcut⟩ (hψV i))

end CutWindow

-- AutomorphicForm.CuspidalConstituent.mem_iSup_isCuspConstituent_of_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_rightConv_eq_smul
set_option linter.unusedVariables false in
theorem AutomorphicForm.CuspidalConstituent.mem_iSup_isCuspConstituent_of_mem_isotypicCuspSubmodule_inf_archCutSubmodule_of_rightConv_eq_smul
    (F : Type) [Field F] [NumberField F] (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 F) F))
    (hd : d₁ < d₂) (hcov : CoversModCentre F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂))
    (ξ : (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)).Z →* ℂˣ)
    (N : Ideal (𝓞 F)) (hN : N ≠ ⊥) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (tys : AutomorphicForm.ArchTypeFamily F) (Ψ : HeckeEigensystem F ℂ)
    (f : AdelicGL2 (𝓞 F) F → ℂ) (hf : IsFactorizableTestFn F f) (lam : ℂ) (hlam : lam ≠ 0)
    (φ : AdelicGL2 (𝓞 F) F → ℂ)
    (hφ : φ ∈ isotypicCuspSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ ⊓ archCutSubmodule F tys)
    (heig : rightConv F φ f = lam • φ) :
    φ ∈ ⨆ (V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ))
        (_ : IsCuspConstituent F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ V ∧ CuspConstituentMeets F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂)
        (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v)
        (adelicBox F)) ξ N S Ψ V ∧
              V ⊓ archCutSubmodule F tys ≠ ⊥), V
  := by
  classical
  by_cases hφ0 : φ = 0
  · rw [hφ0]; exact Submodule.zero_mem _

  by_cases hcpos : 0 < c
  swap
  · exfalso
    have hbot := AutomorphicForm.isotypicCuspSubmodule_eq_bot_of_nonpos F c u d₁ d₂ T
      (not_lt.mp hcpos) hd hcov ξ N S Ψ
    have : φ ∈ (⊥ : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ)) := hbot ▸ hφ.1
    exact hφ0 ((Submodule.mem_bot ℂ).mp this)
  by_cases hd₁pos : 0 < d₁
  · exact CutWindow.core F c u d₁ d₂ T hcpos hd₁pos hd hcov ξ N hN S tys Ψ f hf lam hlam φ hφ heig

  have hd₂ : 0 < d₂ := by
    by_contra hle
    exact CutWindow.false_of_coversModCentre_of_nonpos F c u d₁ d₂ T (not_lt.mp hle) hcov
  set d₁' : ℝ := d₂ / 2 with hd₁'def
  have hle : d₁ ≤ d₁' := by rw [hd₁'def]; linarith [not_lt.mp hd₁pos]
  have hd₁' : 0 < d₁' := by rw [hd₁'def]; linarith
  have hlt : d₁' < d₂ := by rw [hd₁'def]; linarith
  have hcov' := AutomorphicForm.coversModCentre_of_le_of_lt_of_coversModCentre F c u d₁ d₂ d₁' T hle hlt hcov
  have hsub := CutWindow.window_mono F c u d₁ d₂ d₁' T hle

  have hφ' : φ ∈ isotypicCuspSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁' d₂) (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v) (adelicBox F)) ξ N S Ψ ⊓ archCutSubmodule F tys :=
    Submodule.mem_inf.mpr ⟨CutWindow.isotypicCuspSubmodule_mono F hsub ξ N S Ψ hφ.1, hφ.2⟩
  have hcore := CutWindow.core F c u d₁' d₂ T hcpos hd₁' hlt hcov' ξ N hN S tys Ψ f hf lam hlam φ hφ' heig

  have hφI : IsIsotypicCuspFormAt F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂) (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v) (adelicBox F)) ξ N S Ψ φ := AutomorphicForm.isIsotypicCuspFormAt_of_mem_isotypicCuspSubmodule F _ _ _ ξ N S Ψ φ hφ.1 hφ0
  have heq : cuspKFiniteSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁' d₂) (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v) (adelicBox F)) ξ = cuspKFiniteSubmodule F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂) (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v) (adelicBox F)) ξ :=
    le_antisymm
      (AutomorphicForm.CuspidalConstituent.cuspKFiniteSubmodule_le_cuspKFiniteSubmodule_of_le_of_exists_ne_zero F c u d₁ d₂ d₁' T hcpos hle hd₁' hlt hcov ξ ⟨φ, hφI.smoothCusp.1.1, hφI.continuous, hφ0⟩)
      (AutomorphicForm.CuspidalConstituent.Mono.cuspKFiniteSubmodule_antitone hsub (adelicBox F) ξ)

  have hmono : (⨆ (V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ))
        (_ : IsCuspConstituent F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁' d₂) (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v) (adelicBox F)) ξ V ∧ CuspConstituentMeets F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁' d₂) (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v) (adelicBox F)) ξ N S Ψ V ∧
              V ⊓ archCutSubmodule F tys ≠ ⊥), V) ≤
      ⨆ (V : Submodule ℂ (AdelicGL2 (𝓞 F) F → ℂ))
        (_ : IsCuspConstituent F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂) (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v) (adelicBox F)) ξ V ∧ CuspConstituentMeets F (productionPinsOf F (⋃ x ∈ T, (· * x) '' centreCutSiegelSet F c u d₁ d₂) (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F) (fun v => heckeGen (𝓞 F) F v) (adelicBox F)) ξ N S Ψ V ∧
              V ⊓ archCutSubmodule F tys ≠ ⊥), V :=
    iSup₂_mono' fun V hV =>
      ⟨V, ⟨CutWindow.isCuspConstituent_of_eq F ξ heq hV.1,
        CutWindow.cuspConstituentMeets_of_le F ξ N S Ψ (hV.1.1.le.trans heq.le) hV.2.1, hV.2.2⟩, le_rfl⟩
  exact hmono hcore

/-! ## The Whittaker growth

The Whittaker coefficient of a member of the cut is the integral of the member against the additive
character over the adèlic box, normalised by the box's measure; the derivative bound makes the
integrand bounded on the box, so the coefficient is bounded by the measure and the determinant power
that the cut already carries. -/

namespace WhittakerGrowth

/-- The unipotent radical has determinant one. -/
private theorem det_unipotentGL2_eq_one {A : Type*} [CommRing A] (x : A) :
    Matrix.GeneralLinearGroup.det (unipotentGL2 x) = 1 := by
  refine Units.ext ?_
  rw [Matrix.GeneralLinearGroup.val_det_apply, unipotentGL2_coe, Matrix.det_fin_two_of]
  simp

end WhittakerGrowth

-- AutomorphicForm.CuspidalConstituent.exists_norm_whittakerCoefficient_le_mul_ideleNorm_det_rpow_of_isCuspConstituent
theorem AutomorphicForm.CuspidalConstituent.exists_norm_whittakerCoefficient_le_mul_ideleNorm_det_rpow_of_isCuspConstituent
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
      ‖whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) y 1 g‖ ≤
        M * NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (w₀ / 2)
  := by
  classical
  obtain ⟨M, hM⟩ :=
    AutomorphicForm.CuspidalConstituent.exists_norm_le_mul_ideleNorm_det_rpow_of_isCuspConstituent
      K c u d₁ d₂ T hc hd₁ hd hcov ξ N hN tys V hV y hy w₀ hξ
  letI := adeleBorel (𝓞 K) K
  haveI := borelSpace_adeleBorel (𝓞 K) K
  set μ : Measure (AdeleRing (𝓞 K) K) := adelicAddHaar (𝓞 K) K with hμ
  set B : Set (AdeleRing (𝓞 K) K) := adelicBox K with hB
  set ψ := NumberField.StandardAddChar.stdAddChar K with hψ

  obtain ⟨C, hCc, hBC⟩ := exists_isCompact_adelicBox_subset K
  have hψc : Continuous fun x : AdeleRing (𝓞 K) K =>
      ψ (-(algebraMap K (AdeleRing (𝓞 K) K) 1 * x)) :=
    (NumberField.StandardAddChar.adelicTraceData K).isGlobalAddChar_psiK.continuous.comp
      ((continuous_const.mul continuous_id).neg)
  obtain ⟨Cψ, hCψ⟩ := hCc.exists_bound_of_continuousOn
    (f := fun x => ψ (-(algebraMap K (AdeleRing (𝓞 K) K) 1 * x))) hψc.continuousOn
  have hCψ0 : 0 ≤ max Cψ 0 := le_max_right _ _
  have hBfin : μ B < ⊤ := adelicAddHaar_adelicBox_lt_top K
  refine ⟨M * max Cψ 0, fun g => ?_⟩
  set D : ℝ := NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ^ (w₀ / 2) with hD
  have hMD : 0 ≤ M * D := (norm_nonneg _).trans (hM g)

  have hW : whittakerCoefficient K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) (NumberField.StandardAddChar.stdAddChar K) y 1 g =
      ((μ B)⁻¹).toReal •
        ∫ x in B, y (unipotentGL2 x * g) * ψ (-(algebraMap K (AdeleRing (𝓞 K) K) 1 * x)) ∂μ := by
    unfold whittakerCoefficient
    dsimp only [productionPinsOf]
    exact integral_smul_measure _ _

  have hpt : ∀ x ∈ B,
      ‖y (unipotentGL2 x * g) * ψ (-(algebraMap K (AdeleRing (𝓞 K) K) 1 * x))‖ ≤
        M * D * max Cψ 0 := by
    intro x hx
    rw [norm_mul]
    refine mul_le_mul ?_ ((hCψ x (hBC hx)).trans (le_max_left _ _)) (norm_nonneg _) hMD
    have h := hM (unipotentGL2 x * g)
    rwa [map_mul, WhittakerGrowth.det_unipotentGL2_eq_one, one_mul] at h
  have hint := norm_setIntegral_le_of_norm_le_const hBfin hpt
  rw [hW, norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  calc (μ B)⁻¹.toReal * ‖∫ x in B, y (unipotentGL2 x * g) *
        ψ (-(algebraMap K (AdeleRing (𝓞 K) K) 1 * x)) ∂μ‖
      ≤ (μ B)⁻¹.toReal * (M * D * max Cψ 0 * (μ B).toReal) :=
        mul_le_mul_of_nonneg_left hint ENNReal.toReal_nonneg
    _ = ((μ B)⁻¹.toReal * (μ B).toReal) * (M * max Cψ 0 * D) := by ring
    _ ≤ 1 * (M * max Cψ 0 * D) := by
        apply mul_le_mul_of_nonneg_right _ (by nlinarith [hMD, hCψ0])
        rw [ENNReal.toReal_inv]
        by_cases h0 : (μ B).toReal = 0
        · rw [h0, mul_zero]; exact zero_le_one
        · rw [inv_mul_cancel₀ h0]
    _ = M * max Cψ 0 * D := one_mul _

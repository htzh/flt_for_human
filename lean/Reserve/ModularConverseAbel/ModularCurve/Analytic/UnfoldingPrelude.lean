/-
  Shared analytic prelude for the invariant-local-model and winding-pairing rows.

  The declarations here are the common Möbius/slash transport, finite-moving and
  `∂̄`-calculus helpers of the pin's row
  `ModularCurve.exists_invariant_localModel_dbarLogDeriv_eq_sum_finsum_translate_of_finiteIndex`;
  they are factored out once so the invariant local-model, side-pairing and winding-pairing
  modules import them rather than re-declaring private copies.  The statements are the pin's
  own, under the pin's `ModularCurve.DivisorFunctionOf` namespace.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_invariant_localModel_dbarLogDeriv_eq_sum_finsum_translate_of_finiteIndex.lean

  spec-pin: Theorems/Thm_ModularCurve_exists_invariant_localModel_dbarLogDeriv_eq_sum_finsum_translate_of_finiteIndex.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_invariant_localModel_dbarLogDeriv_eq_sum_finsum_translate_of_finiteIndex.lean
-/
module

public import FLTForHuman.ModularForms.Analytic.LevelOneResidue

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open UpperHalfPlane hiding I
open MeasureTheory Filter Complex Set Metric
open scoped MatrixGroups Topology Real ComplexConjugate ModularForm

namespace ModularCurve
namespace DivisorFunctionOf

local notation "𝕌" => UpperHalfPlane.upperHalfPlaneSet

theorem coe_ofComplex {z : ℂ} (hz : 0 < z.im) : ((ofComplex z : ℍ) : ℂ) = z := by
  rw [ofComplex_apply_of_im_pos hz]

theorem ofComplex_coe (τ : ℍ) : ofComplex (τ : ℂ) = τ := ofComplex_apply τ

def sm (σ : SL(2, ℤ)) (z : ℂ) : ℂ := ((σ • ofComplex z : ℍ) : ℂ)

theorem sm_coe (σ : SL(2, ℤ)) (τ : ℍ) : sm σ τ = ((σ • τ : ℍ) : ℂ) := by simp [sm]

theorem im_sm_pos (σ : SL(2, ℤ)) (z : ℂ) : 0 < (sm σ z).im := (σ • ofComplex z).im_pos

theorem sm_neg (σ : SL(2, ℤ)) (z : ℂ) : sm (-σ) z = sm σ z := by
  simp only [sm, ModularGroup.SL_neg_smul]

theorem det_coe' (σ : SL(2, ℤ)) : ((σ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) σ).det_coe

theorem det_pos (σ : SL(2, ℤ)) : 0 < ((σ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
  rw [det_coe']; exact one_pos

def dsm (σ : SL(2, ℤ)) (z : ℂ) : ℂ := 1 / denom (σ : GL (Fin 2) ℝ) (ofComplex z) ^ 2

theorem dsm_coe (σ : SL(2, ℤ)) (τ : ℍ) : dsm σ τ = 1 / denom (σ : GL (Fin 2) ℝ) τ ^ 2 := by
  simp [dsm]

theorem dsm_neg (σ : SL(2, ℤ)) (z : ℂ) : dsm (-σ) z = dsm σ z := by
  simp only [dsm, ModularGroup.denom_apply]
  have h1 : (((-σ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) = -((σ 1 0 : ℤ) : ℂ) := by simp
  have h2 : (((-σ : SL(2, ℤ)) 1 1 : ℤ) : ℂ) = -((σ 1 1 : ℤ) : ℂ) := by simp
  rw [h1, h2]; ring

theorem dsm_ne_zero (σ : SL(2, ℤ)) (z : ℂ) : dsm σ z ≠ 0 :=
  div_ne_zero one_ne_zero (pow_ne_zero _ (denom_ne_zero _ _))

theorem hasDerivAt_sm (σ : SL(2, ℤ)) (τ : ℍ) : HasDerivAt (sm σ) (dsm σ τ) τ := by
  have h := (UpperHalfPlane.hasStrictDerivAt_smul (g := (σ : GL (Fin 2) ℝ)) (det_pos σ) τ).hasDerivAt
  rw [det_coe'] at h
  rw [dsm_coe]
  exact h

theorem analyticAt_sm (σ : SL(2, ℤ)) (τ : ℍ) : AnalyticAt ℂ (sm σ) τ :=
  UpperHalfPlane.analyticAt_smul (det_pos σ) τ

theorem hasFDerivAt_sm (σ : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    HasFDerivAt (sm σ) (dsm σ z • (1 : ℂ →L[ℝ] ℂ)) z :=
  (hasDerivAt_sm σ ⟨z, hz⟩).complexToReal_fderiv

theorem continuousAt_sm (σ : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) : ContinuousAt (sm σ) z :=
  (hasFDerivAt_sm σ hz).continuousAt

theorem sm_mul (σ σ' : SL(2, ℤ)) (z : ℂ) : sm (σ * σ') z = sm σ (sm σ' z) := by
  simp only [sm]; rw [ofComplex_coe, mul_smul]

theorem sm_one {z : ℂ} (hz : 0 < z.im) : sm 1 z = z := by simp [sm, coe_ofComplex hz]

theorem sm_inv_sm (σ : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) : sm σ⁻¹ (sm σ z) = z := by
  rw [← sm_mul, inv_mul_cancel, sm_one hz]

theorem sm_inj (σ : SL(2, ℤ)) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (h : sm σ z = sm σ w) :
    z = w := by
  have : sm σ⁻¹ (sm σ z) = sm σ⁻¹ (sm σ w) := by rw [h]
  rwa [sm_inv_sm σ hz, sm_inv_sm σ hw] at this

theorem im_smul_le_max (σ : SL(2, ℤ)) (τ : ℍ) : (σ • τ).im ≤ max τ.im τ.im⁻¹ := by
  rw [ModularGroup.im_smul_eq_div_normSq]
  have hy : 0 < τ.im := τ.im_pos
  by_cases hc : (σ 1 0 : ℤ) = 0
  · have hd : (σ 1 1 : ℤ) ^ 2 = 1 := by
      have := σ.det_coe; rw [Matrix.det_fin_two] at this
      rw [hc] at this
      have h1 : (σ 0 0 : ℤ) * σ 1 1 = 1 := by linarith
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1 with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
    have : Complex.normSq (denom (σ : GL (Fin 2) ℝ) τ) = 1 := by
      rw [ModularGroup.denom_apply, hc, Int.cast_zero, zero_mul, zero_add, Complex.normSq_intCast,
        ← sq]
      exact_mod_cast hd
    rw [this, div_one]; exact le_max_left _ _
  · have hc2 : (1 : ℝ) ≤ ((σ 1 0 : ℤ) : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ (σ 1 0 : ℤ) ^ 2 := by
        have := Int.one_le_abs hc; nlinarith [sq_abs (σ 1 0 : ℤ)]
      exact_mod_cast this
    have hns : τ.im ^ 2 ≤ Complex.normSq (denom (σ : GL (Fin 2) ℝ) τ) := by
      rw [ModularGroup.denom_apply, Complex.normSq_apply]
      have him : (((σ 1 0 : ℤ) : ℂ) * τ + ((σ 1 1 : ℤ) : ℂ)).im = ((σ 1 0 : ℤ) : ℝ) * τ.im := by
        simp
      have hre := mul_self_nonneg ((((σ 1 0 : ℤ) : ℂ) * τ + ((σ 1 1 : ℤ) : ℂ)).re)
      rw [him]
      nlinarith [sq_nonneg τ.im, mul_nonneg (sub_nonneg.2 hc2) (sq_nonneg τ.im)]
    calc τ.im / Complex.normSq (denom (σ : GL (Fin 2) ℝ) τ) ≤ τ.im / τ.im ^ 2 :=
          div_le_div_of_nonneg_left hy.le (pow_pos hy 2) hns
      _ = τ.im⁻¹ := by field_simp
      _ ≤ max τ.im τ.im⁻¹ := le_max_right _ _

theorem im_le_of_sm_mem {K : Set ℂ} {ε B : ℝ} (hε : 0 < ε) (hK : ∀ w ∈ K, ε ≤ w.im ∧ w.im ≤ B)
    (γ : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) (h : sm γ z ∈ K) : z.im ≤ max B ε⁻¹ := by
  obtain ⟨h1, h2⟩ := hK _ h
  have hw : 0 < (sm γ z).im := im_sm_pos γ z
  have := im_smul_le_max γ⁻¹ ⟨sm γ z, hw⟩
  have heq : ((γ⁻¹ • (⟨sm γ z, hw⟩ : ℍ) : ℍ) : ℂ) = z := by
    have : (⟨sm γ z, hw⟩ : ℍ) = γ • ofComplex z := by
      apply UpperHalfPlane.ext; rfl
    rw [this, inv_smul_smul, coe_ofComplex hz]
  have him : (γ⁻¹ • (⟨sm γ z, hw⟩ : ℍ)).im = z.im := by
    rw [← UpperHalfPlane.coe_im, heq]
  rw [him] at this
  refine this.trans (max_le_max h2 ?_)
  show (sm γ z).im⁻¹ ≤ ε⁻¹
  exact inv_anti₀ hε h1

theorem finite_moving (K L : Set ℍ) (hK : IsCompact K) (hL : IsCompact L) :
    {γ : SL(2, ℤ) | ((fun τ : ℍ => γ • τ) '' K ∩ L).Nonempty}.Finite := by
  have h := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := 𝒮ℒ) (T := ℍ) hK hL
  set φ : SL(2, ℤ) →* GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ with hφ
  have hinj : Function.Injective φ := by
    intro a b hab
    ext i j
    have := congrArg (fun g : GL (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ) i j) hab
    simpa [hφ] using this
  refine Finite.of_finite_image ?_ hinj.injOn
  refine (h.image Subtype.val).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨⟨φ g, ⟨g, rfl⟩⟩, hg, rfl⟩

theorem isCompact_coe_preimage {K : Set ℂ} (hK : IsCompact K) (hK' : K ⊆ 𝕌) :
    IsCompact (((↑) : ℍ → ℂ) ⁻¹' K) := by
  refine isEmbedding_coe.isCompact_iff.2 ?_
  rw [image_preimage_eq_of_subset]
  · exact hK
  · intro z hz; exact ⟨⟨z, hK' hz⟩, rfl⟩

theorem finite_moving' {K L : Set ℂ} (hK : IsCompact K) (hK' : K ⊆ 𝕌) (hL : IsCompact L)
    (hL' : L ⊆ 𝕌) : {γ : SL(2, ℤ) | ∃ z ∈ K, sm γ z ∈ L}.Finite := by
  refine (finite_moving _ _ (isCompact_coe_preimage hK hK') (isCompact_coe_preimage hL hL')).subset ?_
  rintro γ ⟨z, hz, hγz⟩
  refine ⟨(γ • (⟨z, hK' hz⟩ : ℍ) : ℍ), ⟨⟨z, hK' hz⟩, hz, rfl⟩, ?_⟩
  show ((γ • (⟨z, hK' hz⟩ : ℍ) : ℍ) : ℂ) ∈ L
  have : (⟨z, hK' hz⟩ : ℍ) = ofComplex z := (ofComplex_apply_of_im_pos (hK' hz)).symm
  rw [this]; exact hγz

/-- `SL(2, ℤ)` is countable (as a subtype of `Matrix (Fin 2) (Fin 2) ℤ`). -/
scoped instance countable_SL2Z : Countable SL(2, ℤ) := by
  have : Function.Injective (fun γ : SL(2, ℤ) => fun i j => (γ : Matrix (Fin 2) (Fin 2) ℤ) i j) := by
    intro a b h
    ext i j
    exact congrFun (congrFun h i) j
  exact this.countable

def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I) / 2

def dbarL (T : ℂ →L[ℝ] ℂ) : ℂ := (T 1 + Complex.I * T Complex.I) / 2

theorem dbar_eq_dbarL (f : ℂ → ℂ) (z : ℂ) : dbar f z = dbarL (fderiv ℝ f z) := rfl

theorem dbarL_add (T T' : ℂ →L[ℝ] ℂ) : dbarL (T + T') = dbarL T + dbarL T' := by
  simp only [dbarL, add_apply]; ring

theorem dbarL_smul (c : ℂ) (T : ℂ →L[ℝ] ℂ) : dbarL (c • T) = c * dbarL T := by
  simp only [dbarL, smul_apply, smul_eq_mul]; ring

theorem dbarL_comp_smul (T : ℂ →L[ℝ] ℂ) (d : ℂ) :
    dbarL (T.comp (d • (1 : ℂ →L[ℝ] ℂ))) = conj d * dbarL T := by
  have hlin : ∀ w : ℂ, T w = (w.re : ℂ) * T 1 + (w.im : ℂ) * T Complex.I := by
    intro w
    conv_lhs => rw [← Complex.re_add_im w]
    rw [map_add]
    have h1 : T (w.re : ℂ) = (w.re : ℂ) * T 1 := by
      rw [show ((w.re : ℂ)) = (w.re : ℝ) • (1 : ℂ) by simp, T.map_smul]; simp
    have h2 : T ((w.im : ℂ) * Complex.I) = (w.im : ℂ) * T Complex.I := by
      rw [show ((w.im : ℂ) * Complex.I) = (w.im : ℝ) • Complex.I by simp, T.map_smul]; simp
    rw [h1, h2]
  simp only [dbarL, ContinuousLinearMap.comp_apply, smul_apply,
    one_apply_eq_self, smul_eq_mul, mul_one]
  rw [hlin d, hlin (d * Complex.I)]
  apply Complex.ext <;> simp <;> ring

theorem dbar_comp_sm (σ : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) {f : ℂ → ℂ}
    (hf : DifferentiableAt ℝ f (sm σ z)) :
    dbar (fun u => f (sm σ u)) z = conj (dsm σ z) * dbar f (sm σ z) := by
  have h : HasFDerivAt (fun u => f (sm σ u)) ((fderiv ℝ f (sm σ z)).comp (dsm σ z • (1 : ℂ →L[ℝ] ℂ))) z :=
    hf.hasFDerivAt.comp z (hasFDerivAt_sm σ hz)
  rw [dbar_eq_dbarL, h.fderiv, dbarL_comp_smul, dbar_eq_dbarL]

theorem dbar_zpow_div {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (h0 : f z ≠ 0) (m : ℤ) :
    dbar (fun u => f u ^ m) z / f z ^ m = m * (dbar f z / f z) := by
  have h : HasFDerivAt (fun u => f u ^ m) (((m : ℂ) * f z ^ (m - 1)) • fderiv ℝ f z) z :=
    (hasDerivAt_zpow m (f z) (Or.inl h0)).comp_hasFDerivAt z hf.hasFDerivAt
  rw [dbar_eq_dbarL, h.fderiv, dbarL_smul, ← dbar_eq_dbarL]
  have : f z ^ m ≠ 0 := zpow_ne_zero _ h0
  have h1 : f z ^ (m - 1) = f z ^ m / f z := by
    rw [zpow_sub_one₀ h0]; ring
  rw [h1]; field_simp

theorem dbar_mul_div {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hf0 : f z ≠ 0) (hg0 : g z ≠ 0) :
    dbar (fun u => f u * g u) z / (f z * g z) = dbar f z / f z + dbar g z / g z := by
  rw [dbar_eq_dbarL, fderiv_fun_mul hf hg, dbarL_add, dbarL_smul, dbarL_smul, ← dbar_eq_dbarL,
    ← dbar_eq_dbarL]
  field_simp; ring

theorem dbar_prod_div {ι : Type*} (P : Finset ι) (f : ι → ℂ → ℂ) (z : ℂ)
    (hf : ∀ i ∈ P, DifferentiableAt ℝ (f i) z) (h0 : ∀ i ∈ P, f i z ≠ 0) :
    dbar (fun u => ∏ i ∈ P, f i u) z / (∏ i ∈ P, f i z) = ∑ i ∈ P, dbar (f i) z / f i z := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [dbar]
  | insert a P ha ih =>
    have hf' := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h0' := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    have hd : DifferentiableAt ℝ (fun u => ∏ i ∈ P, f i u) z :=
      (HasFDerivAt.finsetProd (fun i hi => (hf' i hi).hasFDerivAt)).differentiableAt
    rw [dbar_mul_div (g := fun u => ∏ i ∈ P, f i u) (hf a (Finset.mem_insert_self a P)) hd
      (h0 a (Finset.mem_insert_self a P)) (Finset.prod_ne_zero_iff.2 h0'), ← ih hf' h0']

theorem dbar_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : dbar f z = dbar g z := by
  simp only [dbar, h.fderiv_eq]

end DivisorFunctionOf
end ModularCurve

/-
  The Möbius action engine and the order calculus of `meromorphicOrderAt` under it.

  For `γ : SL(2, ℤ)`, `mob γ z = (γ₀₀ z + γ₀₁) / (γ₁₀ z + γ₁₁)` is the action on the upper
  half plane extended to `ℂ`, and `J γ z = γ₁₀ z + γ₁₁` its denominator.  This module
  collects the shared analytic facts: `mob` is analytic and its derivative does not
  vanish, the `meromorphicOrderAt` of `F ∘ ofComplex` is invariant under the action, and
  a nonzero multiplier does not change the order.  The declarations are the common engine
  of the order, orbit and divisor rows.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_meromorphicOrderAt_smul_eq_and_card_stabilizer_dvd_of_multiplier_eq_exp_periodOf.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_finset_orbitReps_of_meromorphicOrderAt_ne_zero_of_finiteIndex.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_sum_meromorphicOrderAt_div_card_stabilizer_eq_zero_of_multiplier_eq_exp_periodOf.lean

  **Wiring.**

  spec-pin: P2M/Sol/S_ModularCurve_meromorphicOrderAt_smul_eq_and_card_stabilizer_dvd_of_multiplier_eq_exp_periodOf.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_finset_orbitReps_of_meromorphicOrderAt_ne_zero_of_finiteIndex.lean
  spec-pin: P2M/Sol/S_ModularCurve_sum_meromorphicOrderAt_div_card_stabilizer_eq_zero_of_multiplier_eq_exp_periodOf.lean
-/
module

public import FLTForHuman.ModularForms.Analytic.LevelOneResidue
public import FLTForHuman.ModularForms.EichlerShimura.PeriodOf

@[expose] public section

set_option autoImplicit false

noncomputable section

open UpperHalfPlane Filter
open scoped MatrixGroups Topology

namespace ModularCurve
namespace SlashOrder

def J (γ : SL(2, ℤ)) (z : ℂ) : ℂ := denom (γ : GL (Fin 2) ℝ) z

abbrev mob (γ : SL(2, ℤ)) (z : ℂ) : ℂ := UpperHalfPlane.CuspFormResidue.mob γ z

theorem J_apply (γ : SL(2, ℤ)) (z : ℂ) :
    J γ z = ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) := by
  simp [J, denom]

theorem num_apply (γ : SL(2, ℤ)) (z : ℂ) :
    num (γ : GL (Fin 2) ℝ) z = ((γ 0 0 : ℤ) : ℂ) * z + ((γ 0 1 : ℤ) : ℂ) := by
  simp [num]

theorem mob_apply (γ : SL(2, ℤ)) (z : ℂ) :
    mob γ z = (((γ 0 0 : ℤ) : ℂ) * z + ((γ 0 1 : ℤ) : ℂ)) / J γ z := by
  change (num (γ : GL (Fin 2) ℝ) z / denom (γ : GL (Fin 2) ℝ) z) = _
  rw [num_apply]; rfl

theorem det_one (γ : SL(2, ℤ)) :
    ((γ 0 0 : ℤ) : ℂ) * (γ 1 1 : ℤ) - (γ 0 1 : ℤ) * (γ 1 0 : ℤ) = 1 := by
  have := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two] at this
  exact_mod_cast this

theorem J_ne_zero (γ : SL(2, ℤ)) {z : ℂ} (hz : z.im ≠ 0) : J γ z ≠ 0 :=
  denom_ne_zero_of_im _ hz

theorem J_coe_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) : J γ τ ≠ 0 :=
  J_ne_zero γ τ.im_ne_zero

theorem coe_smul_eq_mob (γ : SL(2, ℤ)) (τ : ℍ) : ((γ • τ : ℍ) : ℂ) = mob γ τ :=
  (UpperHalfPlane.CuspFormResidue.mob_coe γ τ).symm

theorem mob_sub_mob (γ : SL(2, ℤ)) {z w : ℂ} (hz : J γ z ≠ 0) (hw : J γ w ≠ 0) :
    mob γ z - mob γ w = (z - w) / (J γ z * J γ w) := by
  rw [mob_apply, mob_apply, div_sub_div _ _ hz hw]
  congr 1
  rw [J_apply, J_apply]
  linear_combination (z - w) * det_one γ

theorem continuousAt_J (γ : SL(2, ℤ)) (z : ℂ) : ContinuousAt (J γ) z := by
  have : Continuous (J γ) := by
    simp only [funext (J_apply γ)]
    fun_prop
  exact this.continuousAt

theorem analyticAt_J (γ : SL(2, ℤ)) (z : ℂ) : AnalyticAt ℂ (J γ) z := by
  simp only [funext (J_apply γ)]
  fun_prop

theorem analyticAt_mob (γ : SL(2, ℤ)) {z : ℂ} (hz : J γ z ≠ 0) : AnalyticAt ℂ (mob γ) z := by
  have hbody : mob γ = fun w => num (γ : GL (Fin 2) ℝ) w / denom (γ : GL (Fin 2) ℝ) w := rfl
  rw [hbody]
  have hd : denom (γ : GL (Fin 2) ℝ) z ≠ 0 := hz
  exact (UpperHalfPlane.ResidueTrace.analyticAt_num γ z).div
    (UpperHalfPlane.ResidueTrace.analyticAt_denom γ z) hd

theorem continuousAt_mob (γ : SL(2, ℤ)) {z : ℂ} (hz : J γ z ≠ 0) : ContinuousAt (mob γ) z :=
  (analyticAt_mob γ hz).continuousAt

theorem hasDerivAt_mob (γ : SL(2, ℤ)) {z : ℂ} (hz : J γ z ≠ 0) :
    HasDerivAt (mob γ) (J γ z ^ 2)⁻¹ z := by
  have h1 : HasDerivAt (fun w : ℂ => ((γ 0 0 : ℤ) : ℂ) * w + ((γ 0 1 : ℤ) : ℂ))
      ((γ 0 0 : ℤ) : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul ((γ 0 0 : ℤ) : ℂ)).add_const ((γ 0 1 : ℤ) : ℂ)
  have h2 : HasDerivAt (J γ) ((γ 1 0 : ℤ) : ℂ) z := by
    rw [funext (J_apply γ)]
    simpa using ((hasDerivAt_id z).const_mul ((γ 1 0 : ℤ) : ℂ)).add_const ((γ 1 1 : ℤ) : ℂ)
  have h3 := h1.div h2 hz
  have hmob : mob γ = fun w => (((γ 0 0 : ℤ) : ℂ) * w + ((γ 0 1 : ℤ) : ℂ)) / J γ w :=
    funext (mob_apply γ)
  rw [hmob]
  refine h3.congr_deriv (Eq.symm ?_)
  have hd := det_one γ
  rw [J_apply] at hz ⊢
  field_simp
  linear_combination (-1) * hd

theorem deriv_mob_ne_zero (γ : SL(2, ℤ)) {z : ℂ} (hz : J γ z ≠ 0) : deriv (mob γ) z ≠ 0 := by
  rw [(hasDerivAt_mob γ hz).deriv]
  exact inv_ne_zero (pow_ne_zero _ hz)

theorem meromorphicOrderAt_comp_mob (f : ℂ → ℂ) (γ : SL(2, ℤ)) {z : ℂ} (hz : J γ z ≠ 0) :
    meromorphicOrderAt (f ∘ mob γ) z = meromorphicOrderAt f (mob γ z) :=
  meromorphicOrderAt_comp_of_deriv_ne_zero (analyticAt_mob γ hz) (deriv_mob_ne_zero γ hz)

theorem eventually_comp_mob (F : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    ∀ᶠ z in 𝓝 (τ : ℂ), F (ofComplex (mob γ z)) = F (γ • ofComplex z) := by
  have hpos : ∀ᶠ z in 𝓝 (τ : ℂ), 0 < z.im :=
    Complex.continuous_im.continuousAt.eventually (lt_mem_nhds τ.im_pos)
  filter_upwards [hpos] with z hz
  have h1 : ofComplex z = ⟨z, hz⟩ := ofComplex_apply_of_im_pos hz
  rw [h1]
  have h2 : mob γ z = ((γ • (⟨z, hz⟩ : ℍ) : ℍ) : ℂ) := (coe_smul_eq_mob γ ⟨z, hz⟩).symm
  rw [h2, ofComplex_apply]

theorem meromorphicOrderAt_smul (F : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) ((γ • τ : ℍ) : ℂ) =
      meromorphicOrderAt (fun z : ℂ => F (γ • ofComplex z)) (τ : ℂ) := by
  rw [coe_smul_eq_mob, ← meromorphicOrderAt_comp_mob _ γ (J_coe_ne_zero γ τ)]
  apply meromorphicOrderAt_congr
  exact eventually_nhdsWithin_of_eventually_nhds (eventually_comp_mob F γ τ)

theorem meromorphicAt_smul (F : ℍ → ℂ)
    (hF : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ))
    (γ : SL(2, ℤ)) (τ : ℍ) :
    MeromorphicAt (fun z : ℂ => F (γ • ofComplex z)) (τ : ℂ) := by
  have h1 : MeromorphicAt ((fun z : ℂ => F (ofComplex z)) ∘ mob γ) (τ : ℂ) := by
    apply MeromorphicAt.comp_analyticAt _ (analyticAt_mob γ (J_coe_ne_zero γ τ))
    rw [← coe_smul_eq_mob]
    exact hF _
  exact h1.congr (eventually_nhdsWithin_of_eventually_nhds (eventually_comp_mob F γ τ))

theorem meromorphicOrderAt_smul_of_mul (F : ℍ → ℂ) (γ : SL(2, ℤ)) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ w : ℍ, F (γ • w) = c * F w) (τ : ℍ) :
    meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) ((γ • τ : ℍ) : ℂ) =
      meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) := by
  rw [meromorphicOrderAt_smul]
  simp only [h]
  exact meromorphicOrderAt_mul_of_ne_zero (f := fun z : ℂ => F (ofComplex z))
    (g := fun _ => c) analyticAt_const hc

section Period

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]

omit [Γ.FiniteIndex] in
theorem period_eq_sub (k : CuspForm Γ 2) {Φ : ℍ → ℂ}
    (hΦ : ModularCurve.HasEquivariantPrimitiveOf Γ k Φ) (γ : Γ) (τ : ℍ) :
    ModularCurve.periodOf Γ γ k = Φ ((γ : SL(2, ℤ)) • τ) - Φ τ := by
  rw [ModularCurve.periodOf_apply_eq_sub_of_hasEquivariantPrimitiveOf Γ k hΦ γ]
  have hequiv : ModularCurve.Period.IsEquivariantPrimitive Γ Φ := hΦ.2.2.1
  rw [hequiv.sub_eq_period γ UpperHalfPlane.I, ← hequiv.sub_eq_period γ τ]

end Period

end SlashOrder
end ModularCurve

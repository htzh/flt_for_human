/-
# The `tGL` dictionary compatibility on `Γ_H`

For a subgroup `Γ = Γ_H(N, H)` normalized by `tGL q u`, this module identifies the
period dictionary transport along `normalizerEquivXH` with the root-of-unity twist
`qTwist` on `q`-expansions, and records the resulting dictionary compatibility
`diffEquiv_tGLSlashCusp`.
-/
module

public import FLTForHuman.Modular.Interface.GammaHNormalizer
public import FLTForHuman.Modular.Series.QExpCalculus
public import FLTForHuman.ModularForms.HeckeQCoeff

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

noncomputable section

open AlgebraicCurve
open Matrix CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane ModularForm
open scoped MatrixGroups ModularForm Pointwise ConjAct
open ConjAct

namespace ModularCurve.FullLevel

private noncomputable def cuspToForm {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (f : CuspForm Γ k) : ModularForm Γ k :=
  ModularFormClass.modularForm f

@[simp] private theorem coe_cuspToForm {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (f : CuspForm Γ k) : (⇑(cuspToForm f) : ℍ → ℂ) = ⇑f := rfl

/-- The primitive `q`-th root of unity attached to the translate `tGL q u`. -/
noncomputable def tGLUnit (q : ℕ) [NeZero q] (u : ℤ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) / q))
    (Complex.exp_ne_zero _)

@[simp] theorem val_tGLUnit (q : ℕ) [NeZero q] (u : ℤ) :
    (tGLUnit q u : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) / q) := rfl

private theorem qParam_tGL_smul_int (q : ℕ) [NeZero q] (u : ℤ) (τ : ℍ) :
    Function.Periodic.qParam 1 ((CuspForm.HeckeTGL.tGL q u • τ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (τ : ℂ) * (tGLUnit q u : ℂ) := by
  rw [CuspForm.HeckeTGL.tGL_smul, coe_vadd, Function.Periodic.qParam,
    Function.Periodic.qParam, tGLUnit]
  simp only [Units.val_mk0, ← Complex.exp_add]
  congr 1
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  push_cast
  field_simp
  ring

private theorem qEuler_qTwist (u : ℂˣ) (x : LaurentSeries ℂ) :
    ModularCurve.qEuler ℂ (ModularCurve.qTwist u x) =
      ModularCurve.qTwist u (ModularCurve.qEuler ℂ x) := by
  ext n
  simp only [ModularCurve.qEuler_coeff, ModularCurve.qTwist_coeff,
    Units.val_zpow_eq_zpow_val]
  ring

private theorem qTwist_C (u : ℂˣ) (c : ℂ) :
    ModularCurve.qTwist u (HahnSeries.C c) = HahnSeries.C c := by
  rw [HahnSeries.C_apply, ModularCurve.qTwist_single, zpow_zero, Units.val_one, one_mul]

private theorem hasQCoeffWith_slash_tGL (N : ℕ) [NeZero N]
    (H : Subgroup (ZMod N)ˣ) (q : ℕ) [NeZero q] (u : ℤ) {k : ℤ}
    (f : ModularForm (CohCarrier.GammaH N H) k) :
    HasQCoeffWith (fun τ : ℍ => (⇑f : ℍ → ℂ) (CuspForm.HeckeTGL.tGL q u • τ))
      (fun n : ℕ => ((tGLUnit q u : ℂ) ^ n) *
        ModularFormClass.qCoeff (⇑f : ℍ → ℂ) n) := by
  intro τ
  have hΓ := RatioFieldOfGroup.one_mem_strictPeriods
    (CohCarrier.translation_mem_GammaH N H)
  have h := ModularFormClass.hasSum_qCoeff f hΓ (CuspForm.HeckeTGL.tGL q u • τ)
  refine h.congr_fun fun n => ?_
  rw [qParam_tGL_smul_int, mul_pow]
  simp only [smul_eq_mul]
  ring

private theorem qCoeff_slash_tGL (N : ℕ) [NeZero N]
    (H : Subgroup (ZMod N)ˣ) (q : ℕ) [NeZero q] (u : ℤ) {k : ℤ}
    (f : ModularForm (CohCarrier.GammaH N H) k)
    (hg : CohCarrier.GammaH N H ≤
      CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) (CuspForm.HeckeTGL.tGL q u))
    (n : ℕ) :
    ModularFormClass.qCoeff
        (⇑(modularFormSlashNormalizer N H (CuspForm.HeckeTGL.tGL q u) hg f) :
          ℍ → ℂ) n =
      ((tGLUnit q u : ℂ) ^ n) * ModularFormClass.qCoeff (⇑f : ℍ → ℂ) n := by
  have hPres := hasQCoeffWith_slash_tGL N H q u f
  have hfun : (⇑(modularFormSlashNormalizer N H (CuspForm.HeckeTGL.tGL q u) hg f) :
        ℍ → ℂ) =
      fun τ : ℍ => (⇑f : ℍ → ℂ) (CuspForm.HeckeTGL.tGL q u • τ) := by
    funext τ
    rw [coe_modularFormSlashNormalizer]
    exact CuspForm.HeckeTGL.slash_tGL_apply q u k (⇑f) τ
  have hPres' : HasQCoeffWith
      (⇑(modularFormSlashNormalizer N H (CuspForm.HeckeTGL.tGL q u) hg f) :
        ℍ → ℂ)
      (fun n : ℕ => ((tGLUnit q u : ℂ) ^ n) *
        ModularFormClass.qCoeff (⇑f : ℍ → ℂ) n) := by
    rw [hfun]
    exact hPres
  exact qCoeff_eq_of_hasSum hPres' n

/-- The `q`-expansion of a `tGL q u` slash is the root-of-unity twist. -/
theorem qL_slash_tGL (N : ℕ) [NeZero N]
    (H : Subgroup (ZMod N)ˣ) (q : ℕ) [NeZero q] (u : ℤ) {k : ℤ}
    (f : ModularForm (CohCarrier.GammaH N H) k)
    (hg : CohCarrier.GammaH N H ≤
      CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) (CuspForm.HeckeTGL.tGL q u)) :
    RatioFieldOfGroup.qL
        (modularFormSlashNormalizer N H (CuspForm.HeckeTGL.tGL q u) hg f) =
      ModularCurve.qTwist (tGLUnit q u) (RatioFieldOfGroup.qL f) := by
  change ((UpperHalfPlane.qExpansion 1
      (⇑(modularFormSlashNormalizer N H (CuspForm.HeckeTGL.tGL q u) hg f) :
        ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) =
    ModularCurve.qTwist (tGLUnit q u)
      (((UpperHalfPlane.qExpansion 1 (⇑f : ℍ → ℂ) : PowerSeries ℂ) :
        LaurentSeries ℂ))
  ext n
  rw [ModularCurve.qTwist_coeff]
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    simp [Int.natAbs_natCast]
    change ModularFormClass.qCoeff
        (⇑(modularFormSlashNormalizer N H (CuspForm.HeckeTGL.tGL q u) hg f) :
          ℍ → ℂ) m =
      ((tGLUnit q u ^ (m : ℤ) : ℂˣ) : ℂ) *
        ModularFormClass.qCoeff (⇑f : ℍ → ℂ) m
    rw [qCoeff_slash_tGL, zpow_natCast, Units.val_pow_eq_pow_val]
  · have h1 : (((UpperHalfPlane.qExpansion 1
        (⇑(modularFormSlashNormalizer N H (CuspForm.HeckeTGL.tGL q u) hg f) :
          ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ)).coeff n = 0 := by
      rw [PowerSeries.coeff_coe, ite_eq_left (lt_of_not_ge hn)]
    have h2 : (((UpperHalfPlane.qExpansion 1 (⇑f : ℍ → ℂ) : PowerSeries ℂ) :
        LaurentSeries ℂ)).coeff n = 0 := by
      rw [PowerSeries.coeff_coe, ite_eq_left (lt_of_not_ge hn)]
    rw [h1, h2, mul_zero]

/-- **The `tGL` dictionary compatibility**: under `periodNormalizedEquiv`, the
`tGL q u` slash corresponds to pull-back along the normalizer automorphism. -/
theorem diffEquiv_tGLSlashCusp (N : ℕ) [NeZero N]
    (H : Subgroup (ZMod N)ˣ) (q : ℕ) [NeZero q] (u : ℤ)
    (hg : CohCarrier.GammaH N H ≤
      CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) (CuspForm.HeckeTGL.tGL q u))
    (hg_inv : CohCarrier.GammaH N H ≤
      CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) (CuspForm.HeckeTGL.tGL q u)⁻¹)
    (f : CuspForm (CohCarrier.GammaH N H) 2) :
    (ModularCurve.periodNormalizedEquiv N H
        (cuspFormSlashNormalizer N H (CuspForm.HeckeTGL.tGL q u) hg f) :
          Ω[XH N H⁄ℂ]) =
      Differential.pullbackAlong
        (normalizerEquivXH N H (CuspForm.HeckeTGL.tGL q u)
          (CuspForm.HeckeTGL.det_tGL_pos q u) hg hg_inv).toAlgHom
        (ModularCurve.periodNormalizedEquiv N H f : Ω[XH N H⁄ℂ]) := by
  let E := ModularCurve.laurentBaseChange ℂ
    (ModularCurve.xHFunctionField N H)
  let σ := normalizerEquivXH N H (CuspForm.HeckeTGL.tGL q u)
    (CuspForm.HeckeTGL.det_tGL_pos q u) hg hg_inv
  let θ : Ω[XH N H⁄ℂ] :=
    (ModularCurve.periodNormalizedEquiv N H f : Ω[XH N H⁄ℂ])
  have hφ : ∀ x : ↥E, ((σ.toAlgHom x : XH N H) : LaurentSeries ℂ) =
      ModularCurve.qTwist (tGLUnit q u) (x : LaurentSeries ℂ) := by
    intro x
    exact coe_normalizerEquivXH_apply_eq_of_qL_slash N H
      (CuspForm.HeckeTGL.tGL q u) (CuspForm.HeckeTGL.det_tGL_pos q u) hg hg_inv
      (ModularCurve.qTwist (tGLUnit q u))
      (fun {k} f => qL_slash_tGL N H q u f hg) x
  have hρ : ∀ y : LaurentSeries ℂ,
      ModularCurve.qEuler ℂ (ModularCurve.qTwist (tGLUnit q u) y) =
        HahnSeries.C (1 : ℂ) *
          ModularCurve.qTwist (tGLUnit q u) (ModularCurve.qEuler ℂ y) := by
    intro y
    rw [qEuler_qTwist, map_one]
    simp
  have hdiff := ModularCurve.diffQExp_pullbackAlong
    (L := ℂ) E E (σ.toAlgHom) (ModularCurve.qTwist (tGLUnit q u)) (1 : ℂ)
    hφ hρ θ
  have hLHS : ModularCurve.diffQExp E
      ((ModularCurve.periodNormalizedEquiv N H
        (cuspFormSlashNormalizer N H (CuspForm.HeckeTGL.tGL q u) hg f) :
          FirstKind (XH N H)) :
            Ω[XH N H⁄ℂ]) =
      HahnSeries.C PeriodDictionary.periodNormalization *
        RatioFieldOfGroup.qL (Γ := CohCarrier.GammaH N H)
          (cuspToForm (cuspFormSlashNormalizer N H
            (CuspForm.HeckeTGL.tGL q u) hg f)) := by
    rw [ModularCurve.diffQExp_periodNormalizedEquiv]
    rw [← HahnSeries.C_mul_eq_smul]
    rfl
  have hθ : ModularCurve.diffQExp E θ =
      HahnSeries.C PeriodDictionary.periodNormalization *
        RatioFieldOfGroup.qL (Γ := CohCarrier.GammaH N H)
          (cuspToForm (f : CuspForm (CohCarrier.GammaH N H) 2)) := by
    change ModularCurve.diffQExp E
      ((ModularCurve.periodNormalizedEquiv N H f : FirstKind (XH N H)) :
        Ω[XH N H⁄ℂ]) = _
    rw [ModularCurve.diffQExp_periodNormalizedEquiv]
    rw [← HahnSeries.C_mul_eq_smul]
    rfl
  have hRHS : ModularCurve.diffQExp E
      (Differential.pullbackAlong σ.toAlgHom θ) =
      HahnSeries.C PeriodDictionary.periodNormalization *
        RatioFieldOfGroup.qL (Γ := CohCarrier.GammaH N H)
          (cuspToForm (cuspFormSlashNormalizer N H
            (CuspForm.HeckeTGL.tGL q u) hg f)) := by
    rw [hdiff]
    change HahnSeries.C (1 : ℂ) * ModularCurve.qTwist (tGLUnit q u)
        (ModularCurve.diffQExp E θ) = _
    rw [hθ, map_mul, qTwist_C]
    have hslash_cusp : cuspToForm (cuspFormSlashNormalizer N H
        (CuspForm.HeckeTGL.tGL q u) hg f) =
        modularFormSlashNormalizer N H (CuspForm.HeckeTGL.tGL q u) hg
          (cuspToForm f) := by
      apply DFunLike.ext'
      simp [coe_modularFormSlashNormalizer, coe_cuspFormSlashNormalizer]
    rw [← qL_slash_tGL N H q u (cuspToForm f) hg, ← hslash_cusp]
    simp
  apply CuspFormFirstKind.diffQExp_FX_injective N H
  exact hLHS.trans hRHS.symm

/-- The `diagKernel` specialisation of `diffEquiv_tGLSlashCusp`. -/
theorem diffEquiv_tGLSlashCusp_diagKernel (M q : ℕ) [NeZero M] [NeZero q]
    (hqM : q ∣ M) (u : ℤ)
    (f : CuspForm (CohCarrier.GammaH (M * q) (diagKernel M q)) 2) :
    (ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
        (cuspFormSlashNormalizer (M * q) (diagKernel M q)
          (CuspForm.HeckeTGL.tGL q u) (gammaH_le_conjGL_tGL_of_dvd M q hqM u) f) :
          Ω[XH (M * q) (diagKernel M q)⁄ℂ]) =
      Differential.pullbackAlong (tGLAutXH M q hqM u).toAlgHom
        (ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q) f :
          Ω[XH (M * q) (diagKernel M q)⁄ℂ]) :=
  diffEquiv_tGLSlashCusp (M * q) (diagKernel M q) q u
    (gammaH_le_conjGL_tGL_of_dvd M q hqM u)
    (gammaH_le_conjGL_tGL_inv_of_dvd M q hqM u) f

end ModularCurve.FullLevel

/-
The `q`-expansion law of the legacy `Γ_H(M)` Hecke operator `CuspForm.heckeTLinH`.

For a general `f : SH M H` the law is diamond-twisted:
`a_n(T_ℓ f) = a_{nℓ}(f) + ℓ * a_{n/ℓ}(diamond_d f)` (with the second term present
only when `ℓ ∣ n`), where `d = unitOfPrimeNotDvd hℓ hℓM`.  The scalar `χ(ℓ)` form
is the specialization to a nebentypus component.
-/
module

public import FLTForHuman.ModularForms.Defs.GammaHHecke
public import FLTForHuman.ModularForms.HeckeQCoeff
public import FLTForHuman.ModularForms.QCoeffClass

@[expose] public section

set_option autoImplicit false

noncomputable section

open UpperHalfPlane CongruenceSubgroup ModularForm ModularFormClass
open scoped MatrixGroups ModularForm

namespace ModularCurve

namespace Hecke

/-- A diagonal slash acts on `q`-coefficients by dilation. -/
private lemma qCoeff_slash_heckeDiagMatrix {k : ℤ} {p : ℕ} (hp : p ≠ 0)
    {g : UpperHalfPlane → ℂ} (hg : HasQCoeff g) (n : ℕ) :
    ModularFormClass.qCoeff (g ∣[k] ModularForm.heckeDiagMatrix p) n =
      (p : ℂ) ^ (k - 1) *
        (if p ∣ n then ModularFormClass.qCoeff g (n / p) else 0) := by
  have hDG : g ∣[k] ModularForm.heckeDiagMatrix p =
      ((p : ℂ) ^ (k - 1)) • fun τ => g (ModularForm.heckeDiagMatrix p • τ) := by
    funext τ
    rw [slash_heckeDiagMatrix_apply k hp, Pi.smul_apply, smul_eq_mul]
  rw [hDG]
  have hcomp : HasQCoeff (fun τ => g (ModularForm.heckeDiagMatrix p • τ)) :=
    hasSum_qCoeff_comp_heckeDiagMatrix_smul hp hg
  rw [ModularFormClass.qCoeff_const_smul_of_hasSum hcomp]
  rw [UpperHalfPlane.qCoeff_comp_heckeDiagMatrix_smul hg hp n]

/-- **The `q`-expansion law of `CuspForm.heckeTLinH` (diamond-twisted form).** -/
theorem qCoeff_heckeTLinH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (f : CuspForm (CohCarrier.GammaH M H) 2) (n : ℕ) :
    ModularFormClass.qCoeff (CuspForm.heckeTLinH 2 hℓ hℓM f) n =
      ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) (n * ℓ) +
        (ℓ : ℂ) *
          (if ℓ ∣ n then
            ModularFormClass.qCoeff
              (⇑(CuspForm.diamondLinH 2 (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) :
                UpperHalfPlane → ℂ)
              (n / ℓ)
          else 0) := by
  classical
  have hΓ : (1 : ℝ) ∈ ((CohCarrier.GammaH M H : Subgroup SL(2, ℤ)) :
      Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem
      (CohCarrier.translation_mem_GammaH M H)]
    exact AddSubgroup.mem_zmultiples _
  set d : (ZMod M)ˣ := CohCarrier.unitOfPrimeNotDvd hℓ hℓM
  have hTL := CuspForm.coe_heckeTLinH_apply 2 hℓ hℓM
    (CuspForm.stableT M H 2 hℓ hℓM) f
  have hslash : (⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
      ((Matrix.SpecialLinearGroup.mapGL ℝ
          (CohCarrier.gammaLift M d : SL(2, ℤ)) : GL (Fin 2) ℝ) *
        ModularForm.heckeDiagMatrix ℓ) =
      (⇑(CuspForm.diamondLinH 2 d f) : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        ModularForm.heckeDiagMatrix ℓ := by
    rw [SlashAction.slash_mul]
    exact congrArg (fun g => g ∣[(2 : ℤ)] ModularForm.heckeDiagMatrix ℓ)
      (CuspForm.coe_diamondLinH_apply 2 (CuspForm.stableD M H 2) d f).symm
  have hQf : HasQCoeff (⇑f : UpperHalfPlane → ℂ) := fun τ =>
    ModularFormClass.hasSum_qCoeff f hΓ τ
  have hQU : HasQCoeff (ModularForm.heckeU 2 ℓ (⇑f : UpperHalfPlane → ℂ)) :=
    hasSum_qCoeff_heckeU hℓ.ne_zero hQf 2
  have hQd : HasQCoeff
      (⇑(CuspForm.diamondLinH 2 d f) : UpperHalfPlane → ℂ) := fun τ =>
    ModularFormClass.hasSum_qCoeff (CuspForm.diamondLinH 2 d f) hΓ τ
  have hQD : HasQCoeff
      ((⇑(CuspForm.diamondLinH 2 d f) : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        ModularForm.heckeDiagMatrix ℓ) :=
    hasSum_qCoeff_slash_heckeDiagMatrix hℓ.ne_zero hQd
  rw [hTL, hslash]
  rw [ModularFormClass.qCoeff_add_of_hasSum hQU hQD n]
  rw [UpperHalfPlane.qCoeff_heckeU hQf 2 hℓ.ne_zero n,
    ModularForm.coeffHeckeU_apply,
    qCoeff_slash_heckeDiagMatrix hℓ.ne_zero hQd n]
  norm_num

/-- **The `q`-expansion law of `CuspForm.heckeULinH` at `q ∣ M`.** -/
theorem qCoeff_heckeULinH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {q : ℕ} (hq : q.Prime) (hqM : q ∣ M)
    (f : CuspForm (CohCarrier.GammaH M H) 2) (n : ℕ) :
    ModularFormClass.qCoeff (CuspForm.heckeULinH 2 q f) n =
      ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) (n * q) := by
  classical
  have hΓ : (1 : ℝ) ∈ ((CohCarrier.GammaH M H : Subgroup SL(2, ℤ)) :
      Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem
      (CohCarrier.translation_mem_GammaH M H)]
    exact AddSubgroup.mem_zmultiples _
  have hU := CuspForm.coe_heckeULinH_apply 2 (CuspForm.stableU M H 2 hq hqM) f
  have hQf : HasQCoeff (⇑f : UpperHalfPlane → ℂ) := fun τ =>
    ModularFormClass.hasSum_qCoeff f hΓ τ
  rw [hU]
  rw [UpperHalfPlane.qCoeff_heckeU hQf 2 hq.ne_zero n,
    ModularForm.coeffHeckeU_apply]

end Hecke

end ModularCurve

end

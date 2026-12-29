/-
# The lower-unipotent normalizer `γ_k = !![1, 0; M k, 1]` on `Γ_H(M q, diagKernel M q)`

For `q ∣ M`, the lower-unipotent matrix `γ_k = !![1, 0; M k, 1]` normalizes
`Γ_H(M q, diagKernel M q)`.  This module proves both conjugation containments,
constructs the induced `ℂ`-algebra automorphism `lowerUnipotentAutXH` of
`XH (M q) (diagKernel M q)`, proves its compatibility with the period dictionary
(`diffEquiv_lowerUnipotentSlashCusp`) and records unitarity of its first-kind
pullback for `xhHermitianPair`.
-/
module

public import FLTForHuman.Modular.Interface.GammaHNormalizer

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

local notation "ΓH(" N "," H ")" => CohCarrier.GammaH N H

/-! ## The lower-unipotent matrices -/

/-- The lower unipotent matrix `!![1, 0; M k, 1]` as an element of `SL(2, ℤ)`. -/
def lowerUnipotentSL (M : ℕ) (k : ℤ) : SL(2, ℤ) :=
  ⟨!![(1 : ℤ), 0; (M : ℤ) * k, 1], by
    rw [Matrix.det_fin_two_of]; ring⟩

/-- The lower unipotent matrix `!![1, 0; M k, 1]` in `GL(2, ℝ)`. -/
def lowerUnipotentGL (M : ℕ) (k : ℤ) : GL (Fin 2) ℝ :=
  (Matrix.SpecialLinearGroup.mapGL ℝ (lowerUnipotentSL M k) : GL (Fin 2) ℝ)

@[simp] theorem val_lowerUnipotentSL (M : ℕ) (k : ℤ) :
    (lowerUnipotentSL M k : Matrix (Fin 2) (Fin 2) ℤ) =
      !![(1 : ℤ), 0; (M : ℤ) * k, 1] := rfl

private theorem val_mapGL_real (g : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) =
      !![((((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ)) : ℝ),
          ((((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ)) : ℝ);
          ((((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ)) : ℝ),
          ((((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ)) : ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp] theorem val_lowerUnipotentGL (M : ℕ) (k : ℤ) :
    ((lowerUnipotentGL M k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(1 : ℝ), 0; (M : ℝ) * k, 1] := by
  rw [lowerUnipotentGL, val_mapGL_real]
  simp [lowerUnipotentSL]

theorem lowerUnipotentGL_mul_neg (M : ℕ) (k : ℤ) :
    lowerUnipotentGL M k * lowerUnipotentGL M (-k) = 1 := by
  apply Units.ext
  rw [Units.val_mul, val_lowerUnipotentGL, val_lowerUnipotentGL]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem lowerUnipotentGL_inv (M : ℕ) (k : ℤ) :
    (lowerUnipotentGL M k)⁻¹ = lowerUnipotentGL M (-k) :=
  inv_eq_of_mul_eq_one_right (lowerUnipotentGL_mul_neg M k)

theorem det_lowerUnipotentGL_pos (M : ℕ) (k : ℤ) :
    0 < ((lowerUnipotentGL M k).det : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, val_lowerUnipotentGL, Matrix.det_fin_two_of]
  simp

/-! ## Normalization of `Γ_H(M q, diagKernel M q)` for `q ∣ M` -/

private theorem gammaH_diagKernel_dvd_diff (M q : ℕ) [NeZero M] [NeZero q]
    (A : SL(2, ℤ)) (hA : A ∈ ΓH(M * q, diagKernel M q)) :
    (M : ℤ) ∣ ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) -
      ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) := by
  obtain ⟨h10, h11⟩ := (mem_gammaH_diagKernel_iff M q A).mp hA
  obtain ⟨c0, hc0⟩ := h10
  have hdet : ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) *
      ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) -
      ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ) *
      ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) = 1 := by
    have := A.det_coe
    rw [Matrix.det_fin_two] at this
    exact this
  have hcM : (M : ℤ) ∣ ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) := by
    refine ⟨(q : ℤ) * c0, ?_⟩
    rw [hc0]; push_cast; ring
  have hcmod : (((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ZMod M) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr hcM
  have hdiff : (((((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) -
      ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ℤ)) : ZMod M) = 0 := by
    have hdetz := congrArg (fun z : ℤ => (z : ZMod M)) hdet
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_one] at hdetz
    rw [h11, hcmod] at hdetz
    have ha : (((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod M) = 1 := by
      simpa using hdetz
    rw [Int.cast_sub, h11, ha, sub_self]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hdiff

/-- For `q ∣ M`, `γ_k = !![1, 0; M k, 1]` normalizes `Γ_H(M q, diagKernel M q)`. -/
theorem gammaH_le_conjGL_lowerUnipotent_of_dvd (M q : ℕ) [NeZero M] [NeZero q]
    (hqM : q ∣ M) (k : ℤ) :
    ΓH(M * q, diagKernel M q) ≤
      CongruenceSubgroup.conjGL (ΓH(M * q, diagKernel M q)) (lowerUnipotentGL M k) := by
  intro A hA
  rw [CongruenceSubgroup.mem_conjGL]
  obtain ⟨h10, h11⟩ := (mem_gammaH_diagKernel_iff M q A).mp hA
  obtain ⟨c0, hc0⟩ := h10
  obtain ⟨e, he⟩ := gammaH_diagKernel_dvd_diff M q A hA
  have hM : (M : ℤ) = ((M / q : ℕ) : ℤ) * (q : ℤ) := by
    have h := Nat.div_mul_cancel hqM
    have h' : (((M / q : ℕ) : ℤ) * (q : ℤ)) = (M : ℤ) := by exact_mod_cast h
    exact h'.symm
  let m : ℤ := ((M / q : ℕ) : ℤ)
  let a : ℤ := (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  let b : ℤ := (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  let c : ℤ := (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  let d : ℤ := (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  let ymat : Matrix (Fin 2) (Fin 2) ℤ :=
    !![a - (M : ℤ) * k * b, b;
       (M : ℤ) * k * (a - d) + c - (M : ℤ) * (M : ℤ) * k * k * b,
       (M : ℤ) * k * b + d]
  have hdetA : a * d - b * c = 1 := by
    have h := A.det_coe
    rw [Matrix.det_fin_two] at h
    exact h
  have hc : c = ((M * q : ℕ) : ℤ) * c0 := hc0
  have hdetY : ymat.det = 1 := by
    rw [show ymat = !![a - (M : ℤ) * k * b, b;
       (M : ℤ) * k * (a - d) + c - (M : ℤ) * (M : ℤ) * k * k * b,
       (M : ℤ) * k * b + d] from rfl, Matrix.det_fin_two_of]
    linear_combination hdetA
  let y : SL(2, ℤ) := ⟨ymat, by simpa using hdetY⟩
  have hy00 : (y : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = a - (M : ℤ) * k * b := rfl
  have hy10 : (y : Matrix (Fin 2) (Fin 2) ℤ) 1 0 =
      (M : ℤ) * k * (a - d) + c -
        (M : ℤ) * (M : ℤ) * k * k * b := rfl
  have hy11 : (y : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = (M : ℤ) * k * b + d := rfl
  have hyH : y ∈ ΓH(M * q, diagKernel M q) := by
    rw [mem_gammaH_diagKernel_iff]
    refine ⟨?_, ?_⟩
    · rw [hy10]
      have hre : (M : ℤ) * k * (a - d) = -((M : ℤ) * (q : ℤ)) * (m * k * e) := by
        have hda : a - d = -((M : ℤ) * e) := by
          have : d - a = (M : ℤ) * e := he
          linarith
        rw [hda, hM]
        simp only [m]
        ring
      have hquad : (M : ℤ) * (M : ℤ) * k * k * b =
          (M : ℤ) * (q : ℤ) * (m * k * k * b) := by
        rw [hM]
        simp only [m]
        ring
      rw [hre, hquad]
      refine ⟨-(m * k * e) + c0 - m * k * k * b, ?_⟩
      rw [hc]
      push_cast
      simp only [m]
      ring
    · rw [hy11]
      have hd : ((d : ℤ) : ZMod M) = 1 := by
        change (((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod M) = 1
        exact h11
      have hMb : (((M : ℤ) * k * b : ℤ) : ZMod M) = 0 := by
        rw [Int.cast_mul, Int.cast_mul, show ((M : ℤ) : ZMod M) = 0 by simp]
        simp
      rw [Int.cast_add, hMb, hd, zero_add]
  refine ⟨y, hyH, ?_⟩
  apply Units.ext
  change ((Matrix.SpecialLinearGroup.mapGL ℝ y : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) =
    ((lowerUnipotentGL M k *
      (Matrix.SpecialLinearGroup.mapGL ℝ A : GL (Fin 2) ℝ) *
      (lowerUnipotentGL M k)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
  rw [lowerUnipotentGL_inv]
  rw [Units.val_mul, Units.val_mul]
  rw [val_mapGL_real, val_mapGL_real, val_lowerUnipotentGL, val_lowerUnipotentGL]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [y, ymat, a, b, c, d]
  all_goals ring

/-- The inverse conjugation direction for `γ_k`. -/
theorem gammaH_le_conjGL_lowerUnipotent_inv_of_dvd (M q : ℕ) [NeZero M] [NeZero q]
    (hqM : q ∣ M) (k : ℤ) :
    ΓH(M * q, diagKernel M q) ≤
      CongruenceSubgroup.conjGL (ΓH(M * q, diagKernel M q))
        (lowerUnipotentGL M k)⁻¹ := by
  rw [lowerUnipotentGL_inv]
  exact gammaH_le_conjGL_lowerUnipotent_of_dvd M q hqM (-k)

/-- The lower-unipotent normalizer automorphism of `XH (M q) (diagKernel M q)`. -/
noncomputable def lowerUnipotentAutXH (M q : ℕ) [NeZero M] [NeZero q]
    (hqM : q ∣ M) (k : ℤ) :
    XH (M * q) (diagKernel M q) ≃ₐ[ℂ] XH (M * q) (diagKernel M q) :=
  normalizerEquivXH (M * q) (diagKernel M q) (lowerUnipotentGL M k)
    (det_lowerUnipotentGL_pos M k)
    (gammaH_le_conjGL_lowerUnipotent_of_dvd M q hqM k)
    (gammaH_le_conjGL_lowerUnipotent_inv_of_dvd M q hqM k)

/-- Unitarity of the lower-unipotent pullback for the cell pairing. -/
theorem xhHermitianPair_lowerUnipotent_unitary (M q : ℕ) [NeZero M] [NeZero q]
    (hqM : q ∣ M) (k : ℤ)
    (ω₁ ω₂ : FirstKind (XH (M * q) (diagKernel M q))) :
    xhHermitianPair (M * q) (diagKernel M q)
      (Hecke.pullbackAlongFirstKind (M * q) (diagKernel M q)
        (lowerUnipotentAutXH M q hqM k) ω₁)
      (Hecke.pullbackAlongFirstKind (M * q) (diagKernel M q)
        (lowerUnipotentAutXH M q hqM k) ω₂) =
    xhHermitianPair (M * q) (diagKernel M q) ω₁ ω₂ :=
  xhHermitianPair_pullbackAlongFirstKind_algEquiv (M * q) (diagKernel M q)
    (lowerUnipotentAutXH M q hqM k) ω₁ ω₂

/-! ## Dictionary compatibility for the lower-unipotent slash -/

private noncomputable def cuspToForm {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (f : CuspForm Γ k) : ModularForm Γ k :=
  ModularFormClass.modularForm f

@[simp] private theorem coe_cuspToForm {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (f : CuspForm Γ k) : (⇑(cuspToForm f) : ℍ → ℂ) = ⇑f := rfl

private noncomputable def e4Restr (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    ModularForm (ΓH(N,H)) 4 :=
  ModularCurve.IsIntegralAdjoinCoeffEmbJqInv.restrictSL (ΓH(N,H)) ModularForm.E₄

private noncomputable def e6Restr (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    ModularForm (ΓH(N,H)) 6 :=
  ModularCurve.IsIntegralAdjoinCoeffEmbJqInv.restrictSL (ΓH(N,H)) ModularForm.E₆

private noncomputable def deltaRestr (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    ModularForm (ΓH(N,H)) 12 :=
  ModularCurve.IsIntegralAdjoinCoeffEmbJqInv.restrictSL (ΓH(N,H))
    (CuspForm.discriminant : ModularForm 𝒮ℒ 12)

private theorem slash_restrictSL (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    {k : ℤ} (F : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) :
    (⇑(ModularCurve.IsIntegralAdjoinCoeffEmbJqInv.restrictSL (ΓH(N,H)) F) : ℍ → ℂ) ∣[k]
        (γ : GL (Fin 2) ℝ) =
      ⇑(ModularCurve.IsIntegralAdjoinCoeffEmbJqInv.restrictSL (ΓH(N,H)) F) := by
  rw [show (⇑(ModularCurve.IsIntegralAdjoinCoeffEmbJqInv.restrictSL (ΓH(N,H)) F) : ℍ → ℂ) =
    ⇑F from ModularCurve.IsIntegralAdjoinCoeffEmbJqInv.coe_restrictSL _ F]
  rw [← ModularForm.SL_slash]
  exact SlashInvariantFormClass.slash_action_eq F _ ⟨γ, rfl⟩

private theorem slash_e4Restr (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (γ : SL(2, ℤ)) :
    (⇑(e4Restr N H) : ℍ → ℂ) ∣[(4 : ℤ)] (γ : GL (Fin 2) ℝ) = ⇑(e4Restr N H) :=
  slash_restrictSL N H ModularForm.E₄ γ

private theorem slash_e6Restr (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (γ : SL(2, ℤ)) :
    (⇑(e6Restr N H) : ℍ → ℂ) ∣[(6 : ℤ)] (γ : GL (Fin 2) ℝ) = ⇑(e6Restr N H) :=
  slash_restrictSL N H ModularForm.E₆ γ

private theorem slash_deltaRestr (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (γ : SL(2, ℤ)) :
    (⇑(deltaRestr N H) : ℍ → ℂ) ∣[(12 : ℤ)] (γ : GL (Fin 2) ℝ) = ⇑(deltaRestr N H) :=
  slash_restrictSL N H (CuspForm.discriminant : ModularForm 𝒮ℒ 12) γ

private theorem thetaL_jq_mul_deltaRestr (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    ModularCurve.thetaL ℂ (ModularCurve.jqModC ℂ) *
        RatioFieldOfGroup.qL (Γ := ΓH(N,H)) (deltaRestr N H) =
      - (RatioFieldOfGroup.qL (Γ := ΓH(N,H)) (e4Restr N H) ^ 2 *
        RatioFieldOfGroup.qL (Γ := ΓH(N,H)) (e6Restr N H)) := by
  rw [ThetaLJqModCGlue.jqModC_complex_eq_coeffEmb_jq]
  have h := ModularCurve.IsIntegralAdjoinCoeffEmbJqInv.thetaL_coeffEmb_jq_mul
  change ModularCurve.thetaL ℂ (ModularCurve.coeffEmb ℂ ModularCurve.jq) *
      ModularCurve.IsIntegralAdjoinCoeffEmbJqInv.qL ModularForm.discriminant =
    - (ModularCurve.IsIntegralAdjoinCoeffEmbJqInv.qL ⇑ModularForm.E₄ ^ 2 *
       ModularCurve.IsIntegralAdjoinCoeffEmbJqInv.qL ⇑ModularForm.E₆)
  exact h

private noncomputable def hForm (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    ModularForm (ΓH(N,H)) 14 :=
  ((((e4Restr N H).mul (e4Restr N H)).mul (e6Restr N H))).mcast (by norm_num)

private noncomputable def fForm (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (f : CuspForm (ΓH(N,H)) 2) : ModularForm (ΓH(N,H)) 14 :=
  ((cuspToForm f).mul (deltaRestr N H)).mcast (by norm_num)

private theorem slash_hForm (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (γ : SL(2, ℤ)) :
    (⇑(hForm N H) : ℍ → ℂ) ∣[(14 : ℤ)] (γ : GL (Fin 2) ℝ) = ⇑(hForm N H) := by
  change (((⇑(e4Restr N H) : ℍ → ℂ) * ⇑(e4Restr N H)) * ⇑(e6Restr N H)) ∣[(14 : ℤ)]
      (γ : GL (Fin 2) ℝ) = ((⇑(e4Restr N H) : ℍ → ℂ) * ⇑(e4Restr N H)) * ⇑(e6Restr N H)
  have hpow : (((⇑(e4Restr N H) : ℍ → ℂ) * ⇑(e4Restr N H))) ∣[(8 : ℤ)] (γ : GL (Fin 2) ℝ) =
      ((⇑(e4Restr N H) : ℍ → ℂ) * ⇑(e4Restr N H)) := by
    have h2 : ((⇑(e4Restr N H) : ℍ → ℂ) * ⇑(e4Restr N H)) ∣[(8 : ℤ)]
        (γ : GL (Fin 2) ℝ) =
        (⇑(e4Restr N H) ∣[(4 : ℤ)] (γ : GL (Fin 2) ℝ)) *
          (⇑(e4Restr N H) ∣[(4 : ℤ)] (γ : GL (Fin 2) ℝ)) := by
      rw [← ModularForm.SL_slash]
      exact ModularForm.mul_slash_SL2 4 4 γ _ _
    simpa [pow_two, slash_e4Restr N H γ] using h2
  have hmul : ((((⇑(e4Restr N H) : ℍ → ℂ) * ⇑(e4Restr N H)) * ⇑(e6Restr N H)) : ℍ → ℂ) ∣[(14 : ℤ)]
      (γ : GL (Fin 2) ℝ) =
      (((⇑(e4Restr N H) : ℍ → ℂ) * ⇑(e4Restr N H)) ∣[(8 : ℤ)] (γ : GL (Fin 2) ℝ)) *
        (⇑(e6Restr N H) ∣[(6 : ℤ)] (γ : GL (Fin 2) ℝ)) := by
    rw [← ModularForm.SL_slash]
    exact ModularForm.mul_slash_SL2 8 6 γ _ _
  rw [hmul, hpow, slash_e6Restr N H γ]

private theorem slash_fForm (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (f : CuspForm (ΓH(N,H)) 2) (γ : SL(2, ℤ)) :
    (⇑(fForm N H f) : ℍ → ℂ) ∣[(14 : ℤ)] (γ : GL (Fin 2) ℝ) =
      ((⇑(cuspToForm f) : ℍ → ℂ) ∣[(2 : ℤ)] (γ : GL (Fin 2) ℝ)) *
        (⇑(deltaRestr N H) : ℍ → ℂ) := by
  change ((⇑(cuspToForm f) * ⇑(deltaRestr N H)) : ℍ → ℂ) ∣[(14 : ℤ)]
      (γ : GL (Fin 2) ℝ) = _
  rw [← ModularForm.SL_slash]
  have h := ModularForm.mul_slash_SL2 (2 : ℤ) 12 γ
    (⇑(cuspToForm f) : ℍ → ℂ) (⇑(deltaRestr N H) : ℍ → ℂ)
  rw [show (2 : ℤ) + 12 = 14 by norm_num] at h
  refine h.trans ?_
  simp only [ModularForm.SL_slash, slash_deltaRestr N H]

private theorem qL_neg (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    {k : ℤ} (f : ModularForm (ΓH(N,H)) k) :
    RatioFieldOfGroup.qL (Γ := ΓH(N,H)) (-f) =
      - RatioFieldOfGroup.qL (Γ := ΓH(N,H)) f := by
  have hT := CohCarrier.translation_mem_GammaH N H
  simp only [RatioFieldOfGroup.qL, FunLike.coe_neg]
  rw [ModularForm.qExpansion_neg one_pos (RatioFieldOfGroup.one_mem_strictPeriods hT) f]
  simp

private theorem qL_mul (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    {a b : ℤ} (f : ModularForm (ΓH(N,H)) a) (g : ModularForm (ΓH(N,H)) b) :
    RatioFieldOfGroup.qL (Γ := ΓH(N,H)) (f.mul g) =
      RatioFieldOfGroup.qL (Γ := ΓH(N,H)) f * RatioFieldOfGroup.qL (Γ := ΓH(N,H)) g :=
  RatioFieldOfGroup.qL_mul (CohCarrier.translation_mem_GammaH N H) f g

private theorem qL_hForm (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    RatioFieldOfGroup.qL (Γ := ΓH(N,H)) (hForm N H) =
      RatioFieldOfGroup.qL (Γ := ΓH(N,H)) (e4Restr N H) ^ 2 *
        RatioFieldOfGroup.qL (Γ := ΓH(N,H)) (e6Restr N H) := by
  have h : RatioFieldOfGroup.qL (Γ := ΓH(N,H)) (hForm N H) =
      RatioFieldOfGroup.qL (Γ := ΓH(N,H))
        (((e4Restr N H).mul (e4Restr N H)).mul (e6Restr N H)) := rfl
  rw [h, qL_mul N H, qL_mul N H]
  ring

private theorem qL_congr (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    {k : ℤ} {f g : ModularForm (ΓH(N,H)) k}
    (h : (⇑f : ℍ → ℂ) = ⇑g) :
    RatioFieldOfGroup.qL (Γ := ΓH(N,H)) f =
      RatioFieldOfGroup.qL (Γ := ΓH(N,H)) g := by
  simp only [RatioFieldOfGroup.qL, h]

private theorem qL_e4Restr_ne_zero (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    RatioFieldOfGroup.qL (Γ := ΓH(N,H)) (e4Restr N H) ≠ 0 := by
  change ModularCurve.IsIntegralAdjoinCoeffEmbJqInv.qL
    (ModularForm.E₄ : ℍ → ℂ) ≠ 0
  exact ModularCurve.IsIntegralAdjoinCoeffEmbJqInv.qL_E4_ne_zero

private theorem qL_e6Restr_ne_zero (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    RatioFieldOfGroup.qL (Γ := ΓH(N,H)) (e6Restr N H) ≠ 0 := by
  change ModularCurve.IsIntegralAdjoinCoeffEmbJqInv.qL
    (ModularForm.E₆ : ℍ → ℂ) ≠ 0
  exact ModularCurve.IsIntegralAdjoinCoeffEmbJqInv.qL_E6_ne_zero

private theorem qL_deltaRestr_ne_zero (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    RatioFieldOfGroup.qL (Γ := ΓH(N,H)) (deltaRestr N H) ≠ 0 := by
  change ModularCurve.IsIntegralAdjoinCoeffEmbJqInv.qL
    (CuspForm.discriminant : ℍ → ℂ) ≠ 0
  exact ModularCurve.IsIntegralAdjoinCoeffEmbJqInv.qL_Δ_ne_zero

private theorem qL_hForm_ne_zero (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    RatioFieldOfGroup.qL (Γ := ΓH(N,H)) (hForm N H) ≠ 0 := by
  rw [qL_hForm N H]
  exact mul_ne_zero (pow_ne_zero 2 (qL_e4Restr_ne_zero N H)) (qL_e6Restr_ne_zero N H)

private theorem hForm_ne_zero (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    hForm N H ≠ 0 := by
  intro h0
  apply qL_hForm_ne_zero N H
  rw [h0]
  simp only [RatioFieldOfGroup.qL, FunLike.coe_zero]
  rw [UpperHalfPlane.qExpansion_zero (1 : ℝ)]
  simp

private theorem slash_ComplexPlace_H (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (γ : SL(2, ℤ)) :
    (⇑(ModularCurve.ComplexPlaceDictionaryOf.H (ΓH(N,H))) : ℍ → ℂ) ∣[(12 : ℤ)]
        (γ : GL (Fin 2) ℝ) =
      ⇑(ModularCurve.ComplexPlaceDictionaryOf.H (ΓH(N,H))) := by
  change (⇑(ModularCurve.IsIntegralAdjoinCoeffEmbJqInv.restrictSL (ΓH(N,H))
    (CuspForm.discriminant : ModularForm 𝒮ℒ 12)) : ℍ → ℂ) ∣[(12 : ℤ)]
      (γ : GL (Fin 2) ℝ) = _
  rw [show (⇑(ModularCurve.IsIntegralAdjoinCoeffEmbJqInv.restrictSL (ΓH(N,H))
    (CuspForm.discriminant : ModularForm 𝒮ℒ 12)) : ℍ → ℂ) =
      ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) from
        ModularCurve.IsIntegralAdjoinCoeffEmbJqInv.coe_restrictSL _ _]
  rw [← ModularForm.SL_slash]
  exact SlashInvariantFormClass.slash_action_eq (CuspForm.discriminant : ModularForm 𝒮ℒ 12) _ ⟨γ, rfl⟩

private theorem slash_ComplexPlace_G (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (γ : SL(2, ℤ)) :
    (⇑(ModularCurve.ComplexPlaceDictionaryOf.G (ΓH(N,H))) : ℍ → ℂ) ∣[(12 : ℤ)]
        (γ : GL (Fin 2) ℝ) =
      ⇑(ModularCurve.ComplexPlaceDictionaryOf.G (ΓH(N,H))) := by
  have hG : (⇑(ModularCurve.ComplexPlaceDictionaryOf.G (ΓH(N,H))) : ℍ → ℂ) =
      ⇑((ModularForm.E₄.pow 3 : ModularForm 𝒮ℒ (3 * 4))) :=
    ModularCurve.ComplexPlaceDictionaryOf.coe_G (ΓH(N,H))
  rw [hG]
  have h := slash_restrictSL (N := N) (H := H)
    (ModularForm.E₄.pow 3 : ModularForm 𝒮ℒ (3 * 4)) γ
  rw [show (⇑(ModularCurve.IsIntegralAdjoinCoeffEmbJqInv.restrictSL (ΓH(N,H))
      (ModularForm.E₄.pow 3 : ModularForm 𝒮ℒ (3 * 4))) : ℍ → ℂ) =
      ⇑(ModularForm.E₄.pow 3 : ModularForm 𝒮ℒ (3 * 4)) from
        ModularCurve.IsIntegralAdjoinCoeffEmbJqInv.coe_restrictSL _ _] at h
  exact h

private theorem qL_ComplexPlace_H_eq (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    RatioFieldOfGroup.qL (Γ := ΓH(N,H))
        (ModularCurve.ComplexPlaceDictionaryOf.H (ΓH(N,H))) =
      ModularCurve.ComplexPlaceDictionaryOf.qL (ΓH(N,H))
        (ModularCurve.ComplexPlaceDictionaryOf.H (ΓH(N,H))) := rfl

private theorem qL_ComplexPlace_G_eq (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    RatioFieldOfGroup.qL (Γ := ΓH(N,H))
        (ModularCurve.ComplexPlaceDictionaryOf.G (ΓH(N,H))) =
      ModularCurve.ComplexPlaceDictionaryOf.qL (ΓH(N,H))
        (ModularCurve.ComplexPlaceDictionaryOf.G (ΓH(N,H))) := rfl

/-- The lower-unipotent automorphism fixes the `j`-invariant. -/
theorem lowerUnipotentAutXH_fixes_jX (M q : ℕ) [NeZero M] [NeZero q]
    (hqM : q ∣ M) (k : ℤ) :
    lowerUnipotentAutXH M q hqM k (CuspFormFirstKind.jX (M * q) (diagKernel M q)) =
      CuspFormFirstKind.jX (M * q) (diagKernel M q) := by
  let N : ℕ := M * q
  let Hk : Subgroup (ZMod N)ˣ := diagKernel M q
  let Γ : Subgroup SL(2, ℤ) := ΓH(N,Hk)
  let g : GL (Fin 2) ℝ := lowerUnipotentGL M k
  let L : SL(2, ℤ) := lowerUnipotentSL M k
  haveI : Fact (ModularGroup.T ∈ Γ) := ⟨CohCarrier.translation_mem_GammaH N Hk⟩
  have hg : Γ ≤ CongruenceSubgroup.conjGL Γ g :=
    gammaH_le_conjGL_lowerUnipotent_of_dvd M q hqM k
  have hg_inv : Γ ≤ CongruenceSubgroup.conjGL Γ g⁻¹ :=
    gammaH_le_conjGL_lowerUnipotent_inv_of_dvd M q hqM k
  have hgL : g = (L : GL (Fin 2) ℝ) := rfl
  let y : qExpFunctionFieldC ℂ Γ :=
    ⟨(CuspFormFirstKind.jX N Hk : LaurentSeries ℂ), by
      rw [← ModularCurve.laurentBaseChange_qExpFunctionFieldC_eq ℂ Γ]
      exact (CuspFormFirstKind.jX N Hk).2⟩
  have hy_val : (y : LaurentSeries ℂ) = ModularCurve.jqModC ℂ := rfl
  have hGH : (y : LaurentSeries ℂ) *
      RatioFieldOfGroup.qL (Γ := Γ)
        (ModularCurve.ComplexPlaceDictionaryOf.H Γ) =
      RatioFieldOfGroup.qL (Γ := Γ)
        (ModularCurve.ComplexPlaceDictionaryOf.G Γ) := by
    rw [hy_val, qL_ComplexPlace_G_eq, qL_ComplexPlace_H_eq]
    exact ModularCurve.ComplexPlaceDictionaryOf.jqModC_mul_qL_H Γ
  have hHne : ModularCurve.ComplexPlaceDictionaryOf.H Γ ≠ 0 :=
    ModularCurve.ComplexPlaceDictionaryOf.H_ne_zero Γ
  have hslashH : RatioFieldOfGroup.qL (Γ := Γ)
      (modularFormSlashNormalizer N Hk g hg (ModularCurve.ComplexPlaceDictionaryOf.H Γ)) =
      RatioFieldOfGroup.qL (Γ := Γ) (ModularCurve.ComplexPlaceDictionaryOf.H Γ) := by
    change ((qExpansion 1 ((⇑(ModularCurve.ComplexPlaceDictionaryOf.H Γ) : ℍ → ℂ) ∣[(12 : ℤ)] g) :
      PowerSeries ℂ) : LaurentSeries ℂ) = _
    rw [show (⇑(ModularCurve.ComplexPlaceDictionaryOf.H Γ) : ℍ → ℂ) ∣[(12 : ℤ)] g =
      ⇑(ModularCurve.ComplexPlaceDictionaryOf.H Γ) from by
        rw [hgL]
        exact slash_ComplexPlace_H N Hk L]
  have hslashG : RatioFieldOfGroup.qL (Γ := Γ)
      (modularFormSlashNormalizer N Hk g hg (ModularCurve.ComplexPlaceDictionaryOf.G Γ)) =
      RatioFieldOfGroup.qL (Γ := Γ) (ModularCurve.ComplexPlaceDictionaryOf.G Γ) := by
    change ((qExpansion 1 ((⇑(ModularCurve.ComplexPlaceDictionaryOf.G Γ) : ℍ → ℂ) ∣[(12 : ℤ)] g) :
      PowerSeries ℂ) : LaurentSeries ℂ) = _
    rw [show (⇑(ModularCurve.ComplexPlaceDictionaryOf.G Γ) : ℍ → ℂ) ∣[(12 : ℤ)] g =
      ⇑(ModularCurve.ComplexPlaceDictionaryOf.G Γ) from by
        rw [hgL]
        exact slash_ComplexPlace_G N Hk L]
  have hpull : NormalizerRatio.pull N Hk g hg y =
      RatioFieldOfGroup.qL (modularFormSlashNormalizer N Hk g hg
        (ModularCurve.ComplexPlaceDictionaryOf.G Γ)) /
      RatioFieldOfGroup.qL (modularFormSlashNormalizer N Hk g hg
        (ModularCurve.ComplexPlaceDictionaryOf.H Γ)) :=
    NormalizerRatio.pull_eq N Hk g hg y
      (ModularCurve.ComplexPlaceDictionaryOf.G Γ)
      (ModularCurve.ComplexPlaceDictionaryOf.H Γ) hHne hGH
  apply Subtype.ext
  change ((lowerUnipotentAutXH M q hqM k (CuspFormFirstKind.jX N Hk) : XH N Hk) :
      LaurentSeries ℂ) = (CuspFormFirstKind.jX N Hk : LaurentSeries ℂ)
  change ((normalizerEquivXH N Hk g (det_lowerUnipotentGL_pos M k) hg hg_inv
      (CuspFormFirstKind.jX N Hk) : XH N Hk) : LaurentSeries ℂ) =
    (CuspFormFirstKind.jX N Hk : LaurentSeries ℂ)
  rw [coe_normalizerEquivXH_apply]
  change NormalizerRatio.pull N Hk g hg y = _
  rw [hpull, hslashH, hslashG]
  have hGne : RatioFieldOfGroup.qL (Γ := Γ)
      (ModularCurve.ComplexPlaceDictionaryOf.H Γ) ≠ 0 := by
    rw [qL_ComplexPlace_H_eq]
    exact ModularCurve.ComplexPlaceDictionaryOf.qL_ne_zero Γ _ hHne
  rw [← hGH, mul_div_cancel_right₀ _ hGne]

/-- **The lower-unipotent dictionary compatibility**: under `periodNormalizedEquiv`,
the slash by `γ_k` corresponds to pull-back along `lowerUnipotentAutXH`. -/
theorem diffEquiv_lowerUnipotentSlashCusp (M q : ℕ) [NeZero M] [NeZero q]
    (hqM : q ∣ M) (k : ℤ)
    (f : CuspForm (CohCarrier.GammaH (M * q) (diagKernel M q)) 2) :
    (ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
        (cuspFormSlashNormalizer (M * q) (diagKernel M q)
          (lowerUnipotentGL M k) (gammaH_le_conjGL_lowerUnipotent_of_dvd M q hqM k) f) :
          Ω[XH (M * q) (diagKernel M q)⁄ℂ]) =
      Differential.pullbackAlong (lowerUnipotentAutXH M q hqM k).toAlgHom
        (ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q) f :
          Ω[XH (M * q) (diagKernel M q)⁄ℂ]) := by
  let N : ℕ := M * q
  let Hk : Subgroup (ZMod N)ˣ := diagKernel M q
  let Γ : Subgroup SL(2, ℤ) := ΓH(N,Hk)
  let g : GL (Fin 2) ℝ := lowerUnipotentGL M k
  let L : SL(2, ℤ) := lowerUnipotentSL M k
  have hg : Γ ≤ CongruenceSubgroup.conjGL Γ g :=
    gammaH_le_conjGL_lowerUnipotent_of_dvd M q hqM k
  have hg_inv : Γ ≤ CongruenceSubgroup.conjGL Γ g⁻¹ :=
    gammaH_le_conjGL_lowerUnipotent_inv_of_dvd M q hqM k
  let σ : XH N Hk ≃ₐ[ℂ] XH N Hk := lowerUnipotentAutXH M q hqM k
  have hgL : g = (L : GL (Fin 2) ℝ) := rfl
  obtain ⟨x, hxD, hxq⟩ :=
    CuspFormFirstKind.cuspFormFirstKindEquiv_eq_smul_D_j N Hk f
  have hxq' : (x : LaurentSeries ℂ) * ModularCurve.thetaL ℂ (ModularCurve.jqModC ℂ) =
      RatioFieldOfGroup.qL (Γ := Γ) (cuspToForm f) := by
    simpa [RatioFieldOfGroup.qL, coe_cuspToForm] using hxq
  let y : qExpFunctionFieldC ℂ Γ :=
    ⟨(x : LaurentSeries ℂ), by
      rw [← ModularCurve.laurentBaseChange_qExpFunctionFieldC_eq ℂ Γ]
      exact x.2⟩
  have hy_val : (y : LaurentSeries ℂ) = (x : LaurentSeries ℂ) := rfl
  let hform : ModularForm (ΓH(N,Hk)) 14 := hForm N Hk
  let fform : ModularForm (ΓH(N,Hk)) 14 := fForm N Hk f
  have htheta : ModularCurve.thetaL ℂ (ModularCurve.jqModC ℂ) *
      RatioFieldOfGroup.qL (Γ := Γ) (deltaRestr N Hk) =
      - RatioFieldOfGroup.qL (Γ := Γ) hform := by
    rw [show RatioFieldOfGroup.qL (Γ := Γ) hform =
      RatioFieldOfGroup.qL (Γ := Γ) (e4Restr N Hk) ^ 2 *
        RatioFieldOfGroup.qL (Γ := Γ) (e6Restr N Hk) from qL_hForm N Hk]
    exact thetaL_jq_mul_deltaRestr N Hk
  have hHq : RatioFieldOfGroup.qL (Γ := Γ) hform =
      -(ModularCurve.thetaL ℂ (ModularCurve.jqModC ℂ) *
        RatioFieldOfGroup.qL (Γ := Γ) (deltaRestr N Hk)) := by
    linear_combination htheta
  have hfform_qL : RatioFieldOfGroup.qL (Γ := Γ) fform =
      RatioFieldOfGroup.qL (Γ := Γ) (cuspToForm f) *
        RatioFieldOfGroup.qL (Γ := Γ) (deltaRestr N Hk) := by
    have h1 : RatioFieldOfGroup.qL (Γ := Γ) fform =
        RatioFieldOfGroup.qL (Γ := Γ) ((cuspToForm f).mul (deltaRestr N Hk)) := rfl
    rw [h1, qL_mul N Hk]
  have hGH : (y : LaurentSeries ℂ) * RatioFieldOfGroup.qL (Γ := Γ) hform =
      RatioFieldOfGroup.qL (Γ := Γ) (-fform) := by
    rw [qL_neg N Hk, hfform_qL, hHq]
    rw [hy_val]
    calc
      (x : LaurentSeries ℂ) * -(ModularCurve.thetaL ℂ (ModularCurve.jqModC ℂ) *
          RatioFieldOfGroup.qL (Γ := Γ) (deltaRestr N Hk)) =
          -((x : LaurentSeries ℂ) * ModularCurve.thetaL ℂ (ModularCurve.jqModC ℂ)) *
            RatioFieldOfGroup.qL (Γ := Γ) (deltaRestr N Hk) := by ring
      _ = -(RatioFieldOfGroup.qL (Γ := Γ) (cuspToForm f) *
            RatioFieldOfGroup.qL (Γ := Γ) (deltaRestr N Hk)) := by
            rw [hxq']; ring
  have hhform_ne : hform ≠ 0 := hForm_ne_zero N Hk
  have hpull_eq : NormalizerRatio.pull N Hk g hg y =
      RatioFieldOfGroup.qL (modularFormSlashNormalizer N Hk g hg (-fform)) /
        RatioFieldOfGroup.qL (modularFormSlashNormalizer N Hk g hg hform) :=
    NormalizerRatio.pull_eq N Hk g hg y (-fform) hform hhform_ne hGH
  have hslash_h : RatioFieldOfGroup.qL (Γ := Γ)
      (modularFormSlashNormalizer N Hk g hg hform) =
      RatioFieldOfGroup.qL (Γ := Γ) hform := by
    change ((qExpansion 1 ((⇑hform : ℍ → ℂ) ∣[(14 : ℤ)] g) : PowerSeries ℂ) :
      LaurentSeries ℂ) = _
    rw [show (⇑hform : ℍ → ℂ) ∣[(14 : ℤ)] g = ⇑hform from by
      rw [hgL]
      exact slash_hForm N Hk L]
  have hcuspEq : cuspToForm (cuspFormSlashNormalizer N Hk g hg f) =
      modularFormSlashNormalizer N Hk g hg (cuspToForm f) := by
    apply DFunLike.ext'
    simp [coe_modularFormSlashNormalizer, coe_cuspFormSlashNormalizer]
  have hslash_f : RatioFieldOfGroup.qL (Γ := Γ)
      (modularFormSlashNormalizer N Hk g hg fform) =
      RatioFieldOfGroup.qL (Γ := Γ)
        (cuspToForm (cuspFormSlashNormalizer N Hk g hg f)) *
        RatioFieldOfGroup.qL (Γ := Γ) (deltaRestr N Hk) := by
    have hfun : (⇑(modularFormSlashNormalizer N Hk g hg fform) : ℍ → ℂ) =
        (⇑(modularFormSlashNormalizer N Hk g hg (cuspToForm f)) : ℍ → ℂ) *
          ⇑(deltaRestr N Hk) := by
      rw [coe_modularFormSlashNormalizer, coe_modularFormSlashNormalizer, hgL]
      exact slash_fForm N Hk f L
    have hmid : RatioFieldOfGroup.qL (Γ := Γ)
        (modularFormSlashNormalizer N Hk g hg fform) =
        RatioFieldOfGroup.qL (Γ := Γ)
          ((modularFormSlashNormalizer N Hk g hg (cuspToForm f)).mul
            (deltaRestr N Hk)) := by
      apply qL_congr N Hk
      rw [hfun, ModularForm.coe_mul, coe_modularFormSlashNormalizer]
    rw [hmid, qL_mul N Hk]
    congr 1
  have hslash_neg : RatioFieldOfGroup.qL (Γ := Γ)
      (modularFormSlashNormalizer N Hk g hg (-fform)) =
      - RatioFieldOfGroup.qL (Γ := Γ)
        (modularFormSlashNormalizer N Hk g hg fform) := by
    have hfun : (⇑(modularFormSlashNormalizer N Hk g hg (-fform)) : ℍ → ℂ) =
        -((⇑(modularFormSlashNormalizer N Hk g hg fform) : ℍ → ℂ)) := by
      rw [coe_modularFormSlashNormalizer, coe_modularFormSlashNormalizer]
      have hneg : (⇑(-fform) : ℍ → ℂ) = -⇑fform := rfl
      rw [hneg, SlashAction.neg_slash]
    have hmid : RatioFieldOfGroup.qL (Γ := Γ)
        (modularFormSlashNormalizer N Hk g hg (-fform)) =
        RatioFieldOfGroup.qL (Γ := Γ) (-(modularFormSlashNormalizer N Hk g hg fform)) := by
      apply qL_congr N Hk
      rw [hfun]
      rfl
    rw [hmid, qL_neg N Hk]
  have hnew : NormalizerRatio.pull N Hk g hg y *
      ModularCurve.thetaL ℂ (ModularCurve.jqModC ℂ) =
      RatioFieldOfGroup.qL (Γ := Γ)
        (cuspToForm (cuspFormSlashNormalizer N Hk g hg f)) := by
    rw [hpull_eq, hslash_neg, hslash_f, hslash_h, hHq]
    have hth : ModularCurve.thetaL ℂ (ModularCurve.jqModC ℂ) ≠ 0 :=
      ModularCurve.OmegaGammaHCharZeroProof.thetaL_jqModC_ne_zero
    have hDq := qL_deltaRestr_ne_zero N Hk
    have hden : -(ModularCurve.thetaL ℂ (ModularCurve.jqModC ℂ) *
        RatioFieldOfGroup.qL (Γ := Γ) (deltaRestr N Hk)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero hth hDq)
    rw [div_mul_eq_mul_div]
    field_simp [hden]
  have hσx : ((σ x : XH N Hk) : LaurentSeries ℂ) =
      NormalizerRatio.pull N Hk g hg y := by
    have h := ModularCurve.FullLevel.coe_normalizerEquivXH_apply N Hk g
      (det_lowerUnipotentGL_pos M k) hg hg_inv x
    change ((lowerUnipotentAutXH M q hqM k x : XH N Hk) : LaurentSeries ℂ) = _
    exact h
  have hσx_theta : ((σ x : XH N Hk) : LaurentSeries ℂ) *
      ModularCurve.thetaL ℂ (ModularCurve.jqModC ℂ) =
      RatioFieldOfGroup.qL (Γ := Γ)
        (cuspToForm (cuspFormSlashNormalizer N Hk g hg f)) := by
    rw [hσx]
    exact hnew
  have hfix : σ (CuspFormFirstKind.jX N Hk) = CuspFormFirstKind.jX N Hk :=
    lowerUnipotentAutXH_fixes_jX M q hqM k
  have hEf : ((ModularCurve.periodNormalizedEquiv N Hk f : FirstKind (XH N Hk)) :
      Ω[XH N Hk⁄ℂ]) =
      PeriodDictionary.periodNormalization •
        (x • KaehlerDifferential.D ℂ (XH N Hk) (CuspFormFirstKind.jX N Hk)) := by
    have hE : ((ModularCurve.periodNormalizedEquiv N Hk f : FirstKind (XH N Hk)) :
        Ω[XH N Hk⁄ℂ]) =
        PeriodDictionary.periodNormalization •
          (CuspFormFirstKind.cuspFormFirstKindEquiv N Hk f : Ω[XH N Hk⁄ℂ]) := by
      exact congrArg
        (fun y : FirstKind (XH N Hk) => (y : Ω[XH N Hk⁄ℂ]))
        (ModularCurve.periodNormalizedEquiv_apply N Hk f)
    rw [hE, hxD]
  let S : IntermediateField ℂ (LaurentSeries ℂ) :=
    ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField N Hk)
  have hpull : Differential.pullbackAlong σ.toAlgHom
      ((ModularCurve.periodNormalizedEquiv N Hk f : FirstKind (XH N Hk)) :
        Ω[XH N Hk⁄ℂ]) =
      PeriodDictionary.periodNormalization •
        ((σ x : XH N Hk) •
          KaehlerDifferential.D ℂ (XH N Hk) (CuspFormFirstKind.jX N Hk)) := by
    rw [hEf]
    rw [map_smul]
    refine congrArg (fun z : Ω[XH N Hk⁄ℂ] =>
      PeriodDictionary.periodNormalization • z) ?_
    rw [Differential.pullbackAlong_smul, Differential.pullbackAlong_D]
    have hfix' : σ.toAlgHom (CuspFormFirstKind.jX N Hk) =
        CuspFormFirstKind.jX N Hk := hfix
    rw [hfix']
    rfl
  have hLHS : ModularCurve.diffQExp S
      ((ModularCurve.periodNormalizedEquiv N Hk
        (cuspFormSlashNormalizer N Hk g hg f) : FirstKind (XH N Hk)) :
          Ω[XH N Hk⁄ℂ]) =
      HahnSeries.C PeriodDictionary.periodNormalization *
        RatioFieldOfGroup.qL (Γ := Γ)
          (cuspToForm (cuspFormSlashNormalizer N Hk g hg f)) := by
    rw [ModularCurve.diffQExp_periodNormalizedEquiv]
    rw [← HahnSeries.C_mul_eq_smul]
    rfl
  have hRHS : ModularCurve.diffQExp S
      (Differential.pullbackAlong σ.toAlgHom
        ((ModularCurve.periodNormalizedEquiv N Hk f : FirstKind (XH N Hk)) :
          Ω[XH N Hk⁄ℂ])) =
      HahnSeries.C PeriodDictionary.periodNormalization *
        RatioFieldOfGroup.qL (Γ := Γ)
          (cuspToForm (cuspFormSlashNormalizer N Hk g hg f)) := by
    rw [hpull]
    rw [← IsScalarTower.algebraMap_smul (R := ℂ) (A := S)
      PeriodDictionary.periodNormalization
      ((σ x : XH N Hk) •
        KaehlerDifferential.D ℂ (XH N Hk) (CuspFormFirstKind.jX N Hk))]
    rw [ModularCurve.diffQExp_smul S
      (algebraMap ℂ S PeriodDictionary.periodNormalization)
      ((σ x : XH N Hk) •
        KaehlerDifferential.D ℂ (XH N Hk) (CuspFormFirstKind.jX N Hk))]
    rw [ModularCurve.diffQExp_smul_D]
    have hthetaL : ModularCurve.qEuler ℂ
        (CuspFormFirstKind.jX N Hk : LaurentSeries ℂ) =
        ModularCurve.thetaL ℂ (ModularCurve.jqModC ℂ) := by
      rw [ModularCurve.qEuler_eq_thetaL]
      rfl
    rw [hthetaL, hσx_theta]
    rw [IntermediateField.coe_algebraMap_apply,
      ModularCurve.algebraMap_laurentSeries_eq_single, ← HahnSeries.C_apply]
  apply CuspFormFirstKind.diffQExp_FX_injective N Hk
  exact hLHS.trans hRHS.symm

end ModularCurve.FullLevel

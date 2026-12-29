/-
# The lower cocycle `δ(w, k) = t_w γ_k t_{w'}^{-1}`

This module records the sound matrix and slash layer toward the character-orthogonality
step for the weight-two norm computation.  For `q ∣ M`, `γ_k = !![1, 0; M k, 1]` and
`t_w = tGL q w`, the product `δ = t_w γ_k t_{w'}^{-1}` lies in `Γ₀(M)` when its
upper-right entry is integral, and its lower-right entry is congruent to
`(1 + w k (M/q))⁻¹` modulo `M`.  The corresponding slash relation for a form with
nebentypus is also recorded.

The summation/orthogonality argument and the final norm identity `‖a_q‖² = q` are not
proved here; see `topics/hecke/TOPIC-rebuild-3-weight-two-switch.md` §6.13.
-/
module

public import FLTForHuman.Modular.Interface.GammaHLowerUnipotent

@[expose] public section

open AlgebraicCurve
open Matrix CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane ModularForm
open scoped MatrixGroups ModularForm Pointwise ConjAct

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
noncomputable section

namespace ModularCurve.FullLevel

private theorem val_mapGL_real' (g : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) =
      !![((((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ)) : ℝ),
          ((((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ)) : ℝ);
          ((((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ)) : ℝ),
          ((((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ)) : ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- For `q ∣ M` and `δ = t_w γ_k t_{w'}^{-1}`, the matrix `δ` lies in `Γ₀(M)`
when its upper-right entry is integral, equivalently when
`q ∣ w - w' - w * w' * k * (M / q)`. -/
theorem exists_lowerCocycle (M q : ℕ) [NeZero M] [NeZero q] (hqM : q ∣ M)
    (k w w' : ℤ)
    (hdiv : (q : ℤ) ∣ w - w' - w * w' * k * ((M / q : ℕ) : ℤ)) :
    ∃ γ' : SL(2, ℤ), γ' ∈ CongruenceSubgroup.Gamma0 M ∧
      γ' 1 1 = 1 - k * ((M / q : ℕ) : ℤ) * w' ∧
      CuspForm.HeckeTGL.tGL q w * lowerUnipotentGL M k *
        (CuspForm.HeckeTGL.tGL q w')⁻¹ =
      (Matrix.SpecialLinearGroup.mapGL ℝ γ' : GL (Fin 2) ℝ) := by
  set m : ℤ := ((M / q : ℕ) : ℤ) with hm_def
  obtain ⟨b', hb'⟩ := hdiv
  have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hMZ : (M : ℤ) = m * (q : ℤ) := by
    have h := Nat.div_mul_cancel hqM
    have h' : (((M / q : ℕ) : ℤ) * (q : ℤ)) = (M : ℤ) := by exact_mod_cast h
    exact h'.symm
  let ymat : Matrix (Fin 2) (Fin 2) ℤ :=
    !![1 + w * k * m, b'; (M : ℤ) * k, 1 - m * k * w']
  have hdet : ymat.det = 1 := by
    rw [show ymat = !![1 + w * k * m, b'; (M : ℤ) * k, 1 - m * k * w'] from rfl,
      Matrix.det_fin_two_of]
    rw [hMZ]
    have hb'' : w - w' - w * w' * k * m = (q : ℤ) * b' := hb'
    linear_combination (k * m) * hb''  
  let γ' : SL(2, ℤ) := ⟨ymat, by simpa using hdet⟩
  have hγ'11 : (γ' : SL(2, ℤ)) 1 1 = 1 - m * k * w' := rfl
  have hγ'10 : (γ' : SL(2, ℤ)) 1 0 = (M : ℤ) * k := rfl
  have hγ'00 : (γ' : SL(2, ℤ)) 0 0 = 1 + w * k * m := rfl
  have hγ'01 : (γ' : SL(2, ℤ)) 0 1 = b' := rfl
  have hGamma0 : γ' ∈ CongruenceSubgroup.Gamma0 M := by
    rw [CongruenceSubgroup.Gamma0_mem]
    change (((M : ℤ) * k : ℤ) : ZMod M) = 0
    rw [Int.cast_mul, Int.cast_natCast]
    simp
  have hb'R : (w : ℝ) - (w' : ℝ) - (w : ℝ) * (w' : ℝ) * (k : ℝ) * (m : ℝ) =
      (q : ℝ) * (b' : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hb'
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using h
  have hMR : (M : ℝ) = (m : ℝ) * (q : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hMZ
    simpa only [Int.cast_mul, Int.cast_natCast] using h
  refine ⟨γ', hGamma0, ?_, ?_⟩
  · show (γ' : SL(2, ℤ)) 1 1 = _
    rw [hγ'11]
    ring
  · apply Units.ext
    change ((CuspForm.HeckeTGL.tGL q w * lowerUnipotentGL M k *
        (CuspForm.HeckeTGL.tGL q w')⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      ((Matrix.SpecialLinearGroup.mapGL ℝ γ' : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
    rw [Units.val_mul, Units.val_mul, CuspForm.HeckeTGL.tGL_inv,
      CuspForm.HeckeTGL.val_tGL, CuspForm.HeckeTGL.val_tGL,
      val_lowerUnipotentGL, val_mapGL_real']
    simp only [hγ'00, hγ'01, hγ'10, hγ'11]
    simp only [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    all_goals
      field_simp [hqR]
      rw [hMR]
      ring_nf
    all_goals
      linear_combination (q : ℝ) * hb'R


/-- The diagonal congruence for the lower cocycle: the product of `1 + w k m`
with the lower-right entry is `1` modulo `M`. -/
theorem lowerCocycle_product_congruence (M q : ℕ) [NeZero M] [NeZero q] (hqM : q ∣ M)
    (k w w' : ℤ) (γ' : SL(2, ℤ))
    (h11 : (γ' : SL(2, ℤ)) 1 1 = 1 - k * ((M / q : ℕ) : ℤ) * w')
    (hdiv : (q : ℤ) ∣ w - w' - w * w' * k * ((M / q : ℕ) : ℤ)) :
    (M : ℤ) ∣ (1 + w * k * ((M / q : ℕ) : ℤ)) * ((γ' : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) - 1 := by
  obtain ⟨b', hb'⟩ := hdiv
  have hMZ : (M : ℤ) = ((M / q : ℕ) : ℤ) * (q : ℤ) := by
    have h := Nat.div_mul_cancel hqM
    have h' : (((M / q : ℕ) : ℤ) * (q : ℤ)) = (M : ℤ) := by exact_mod_cast h
    exact h'.symm
  refine ⟨k * b', ?_⟩
  rw [h11]
  have hb'' : w - w' - w * w' * k * ((M / q : ℕ) : ℤ) = (q : ℤ) * b' := hb'
  rw [show (1 + w * k * ((M / q : ℕ) : ℤ)) *
      (1 - k * ((M / q : ℕ) : ℤ) * w') - 1 =
      k * ((M / q : ℕ) : ℤ) * (w - w' - w * w' * k * ((M / q : ℕ) : ℤ)) by ring]
  rw [hb'', hMZ]
  ring

/-- The lower-right entry of the lower cocycle is the inverse of `1 + w k m`
modulo `M`. -/
theorem lowerCocycle_d_eq_inv (M q : ℕ) [NeZero M] [NeZero q] (hqM : q ∣ M)
    (k w w' : ℤ) (γ' : SL(2, ℤ))
    (h11 : (γ' : SL(2, ℤ)) 1 1 = 1 - k * ((M / q : ℕ) : ℤ) * w')
    (hdiv : (q : ℤ) ∣ w - w' - w * w' * k * ((M / q : ℕ) : ℤ)) :
    (((γ' : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod M) =
      (1 + (w : ZMod M) * (k : ZMod M) * ((M / q : ℕ) : ZMod M))⁻¹ := by
  have hdivM := lowerCocycle_product_congruence M q hqM k w w' γ' h11 hdiv
  have hcast : (1 + (w : ZMod M) * (k : ZMod M) * ((M / q : ℕ) : ZMod M)) *
      (((γ' : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod M) = 1 := by
    rw [← sub_eq_zero]
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd
      ((1 + w * k * ((M / q : ℕ) : ℤ)) *
        ((γ' : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) - 1) M).mpr hdivM
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast] using h
  exact (ZMod.inv_eq_of_mul_eq_one M _ _ hcast).symm

/-- The `γ_k` slash on a `Γ₁(M)`-form with nebentypus is trivial. -/
theorem slash_lowerUnipotent_eq_of_hasNebentypus {M : ℕ} [NeZero M] {k : ℤ}
    {ε : DirichletCharacter ℂ M}
    {F : CuspForm (CongruenceSubgroup.Gamma1 M) k}
    (hF : CuspForm.HasNebentypus ε F) (k0 : ℤ) :
    (⇑F : ℍ → ℂ) ∣[k] lowerUnipotentGL M k0 = ⇑F := by
  have hmem : lowerUnipotentSL M k0 ∈ CongruenceSubgroup.Gamma0 M := by
    rw [CongruenceSubgroup.Gamma0_mem]
    simp [val_lowerUnipotentSL]
  have h := (CuspForm.hasNebentypus_iff ε F).mp hF (lowerUnipotentSL M k0) hmem
  have hdd : ModularForm.Level.dd (N := M) (lowerUnipotentSL M k0) = 1 := by
    change (((lowerUnipotentSL M k0 : SL(2, ℤ)) 1 1 : ℤ) : ZMod M) = 1
    simp [val_lowerUnipotentSL]
  rw [show (lowerUnipotentGL M k0) =
      (Matrix.SpecialLinearGroup.mapGL ℝ (lowerUnipotentSL M k0) : GL (Fin 2) ℝ) from rfl,
    h, hdd, map_one, one_smul]

/-- The lower-cocycle slash relation for a form with nebentypus. -/
theorem slash_lowerCocycle_of_hasNebentypus {M : ℕ} [NeZero M] {k : ℤ}
    {ε : DirichletCharacter ℂ M}
    {F : CuspForm (CongruenceSubgroup.Gamma1 M) k}
    (hF : CuspForm.HasNebentypus ε F)
    (q : ℕ) [NeZero q] (k0 w w' : ℤ) (γ' : SL(2, ℤ))
    (hγ0 : γ' ∈ CongruenceSubgroup.Gamma0 M)
    (hfac : CuspForm.HeckeTGL.tGL q w * lowerUnipotentGL M k0 *
        (CuspForm.HeckeTGL.tGL q w')⁻¹ =
      (Matrix.SpecialLinearGroup.mapGL ℝ γ' : GL (Fin 2) ℝ)) :
    ((⇑F : ℍ → ℂ) ∣[k] CuspForm.HeckeTGL.tGL q w) ∣[k]
        lowerUnipotentGL M k0 =
      ε (ModularForm.Level.dd (N := M) γ') •
        ((⇑F : ℍ → ℂ) ∣[k] CuspForm.HeckeTGL.tGL q w') := by
  have hmul : CuspForm.HeckeTGL.tGL q w * lowerUnipotentGL M k0 =
      (Matrix.SpecialLinearGroup.mapGL ℝ γ' : GL (Fin 2) ℝ) *
        CuspForm.HeckeTGL.tGL q w' := by
    rw [← hfac]
    group
  have hFγ : (⇑F : ℍ → ℂ) ∣[k]
      (Matrix.SpecialLinearGroup.mapGL ℝ γ' : GL (Fin 2) ℝ) =
      ε (ModularForm.Level.dd (N := M) γ') • ⇑F :=
    (CuspForm.hasNebentypus_iff ε F).mp hF γ' hγ0
  have hσ : UpperHalfPlane.σ (CuspForm.HeckeTGL.tGL q w') = .refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left (CuspForm.HeckeTGL.det_tGL_pos q w')]
  rw [← SlashAction.slash_mul, hmul, SlashAction.slash_mul, hFγ, ModularForm.smul_slash, hσ]
  rfl

end ModularCurve.FullLevel

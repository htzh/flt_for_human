/-
# Weight-two `NormSqPow` via the cell pairing on `X_H(M q, ker)`

This module assembles the algebraic/cell-pair proof of the weight-two norm identity
`‖a_q‖² = q` for a `Γ₁(M)`-cusp form with nebentypus `ε` not factoring through
`M / q`, assuming the `U_q` q-coefficient law `qCoeff g (q * n) = a * qCoeff g n`.
It uses only the normalizer/period-dictionary package and the cell pairing
`xhHermitianPair`; no `Petersson` integral is involved.
-/
module

public import FLTForHuman.Modular.Interface.GammaHDiagKernel
public import FLTForHuman.Modular.Interface.GammaHNormalizer
public import FLTForHuman.Modular.Interface.GammaHTGLDictionary
public import FLTForHuman.Modular.Interface.GammaHDiagDictionary
public import FLTForHuman.Modular.Interface.GammaHLowerUnipotent
public import FLTForHuman.Modular.Interface.LowerUnipotentCocycle
public import FLTForHuman.ModularForms.HeckeTGL
public import FLTForHuman.ModularCurve.XH.HeckeDegree
public import FLTForHuman.Modular.Series.QExpCalculus
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 100000

noncomputable section

open AlgebraicCurve
open Matrix CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane ModularForm
open scoped MatrixGroups ModularForm Pointwise ConjAct ComplexConjugate
open ConjAct

namespace ModularCurve.FullLevel

/-! ## Conversion between `Γ₁(M)`-forms and `Γ_H(M, ⊥)`-forms -/

/-- A `Γ_H(M, ⊥)`-form is a `Γ₁(M)`-form with the same underlying function. -/
noncomputable def cuspGamma1OfBot (M : ℕ) [NeZero M] (F : ModularCurve.SH M ⊥) :
    CuspForm (CongruenceSubgroup.Gamma1 M) 2 :=
  ModularCurve.OmegaGammaHCharZeroProof.restrictCusp
    (by
      have hle : ((CongruenceSubgroup.Gamma1 M : Subgroup SL(2, ℤ)) :
          Subgroup (GL (Fin 2) ℝ)) ≤
          ((CohCarrier.GammaH M ⊥ : Subgroup SL(2, ℤ)) :
            Subgroup (GL (Fin 2) ℝ)) := by
        rw [CohCarrier.GammaH_bot]
      exact hle) F

@[simp] theorem coe_cuspGamma1OfBot (M : ℕ) [NeZero M] (F : ModularCurve.SH M ⊥) :
    (⇑(cuspGamma1OfBot M F) : ℍ → ℂ) = ⇑F := rfl

/-- A `Γ₁(M)`-form is a `Γ_H(M, ⊥)`-form with the same underlying function. -/
noncomputable def cuspBotOfGamma1 (M : ℕ) [NeZero M]
    (F : CuspForm (CongruenceSubgroup.Gamma1 M) 2) :
    ModularCurve.SH M ⊥ :=
  ModularCurve.OmegaGammaHCharZeroProof.restrictCusp
    (by
      have hle : ((CohCarrier.GammaH M ⊥ : Subgroup SL(2, ℤ)) :
          Subgroup (GL (Fin 2) ℝ)) ≤
          ((CongruenceSubgroup.Gamma1 M : Subgroup SL(2, ℤ)) :
            Subgroup (GL (Fin 2) ℝ)) := by
        rw [CohCarrier.GammaH_bot]
      exact hle) F

@[simp] theorem coe_cuspBotOfGamma1 (M : ℕ) [NeZero M]
    (F : CuspForm (CongruenceSubgroup.Gamma1 M) 2) :
    (⇑(cuspBotOfGamma1 M F) : ℍ → ℂ) = ⇑F := rfl

/-! ## Periodicity of the `tGL` translates -/

/-- The matrix identity `tGL q (q * j) = T^j`. -/
theorem tGL_eq_mapGL_T_zpow (q : ℕ) (hq : q ≠ 0) (j : ℤ) :
    CuspForm.HeckeTGL.tGL q ((q : ℤ) * j) =
      (Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ j) : GL (Fin 2) ℝ) := by
  apply Units.ext
  rw [CuspForm.HeckeTGL.val_tGL]
  have hmap : ((Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ j) :
      GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(1 : ℝ), (j : ℝ); 0, 1] := by
    change ((algebraMap ℤ ℝ).mapMatrix
      ((ModularGroup.T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) =
        !![(1 : ℝ), (j : ℝ); 0, 1]
    rw [ModularGroup.coe_T_zpow j]
    ext i i'
    fin_cases i <;> fin_cases i' <;> simp
  rw [hmap]
  ext i i'
  fin_cases i <;> fin_cases i' <;> simp
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  field_simp

/-- Slashing a `Γ₁(M)`-form by `tGL q m` depends only on `m` modulo `q`. -/
theorem slash_tGL_eq_of_emod {M : ℕ} [NeZero M] {q : ℕ} [NeZero q] {k : ℤ}
    (F : CuspForm (CongruenceSubgroup.Gamma1 M) k) {m n : ℤ}
    (h : (q : ℤ) ∣ m - n) :
    (⇑F : ℍ → ℂ) ∣[k] CuspForm.HeckeTGL.tGL q m =
      (⇑F : ℍ → ℂ) ∣[k] CuspForm.HeckeTGL.tGL q n := by
  obtain ⟨j, hj⟩ := h
  have hm : m = (q : ℤ) * j + n := by linarith
  rw [hm, ← CuspForm.HeckeTGL.tGL_add, tGL_eq_mapGL_T_zpow q (NeZero.ne q),
    SlashAction.slash_mul]
  have hTj : ModularGroup.T ^ j ∈ CongruenceSubgroup.Gamma1 M := by
    have hT : ModularGroup.T ∈ CongruenceSubgroup.Gamma1 M := by
      rw [CongruenceSubgroup.Gamma1_mem]
      simp [ModularGroup.T]
    exact zpow_mem hT j
  have hinv : (⇑F : ℍ → ℂ) ∣[k]
      (Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ j) : GL (Fin 2) ℝ) = ⇑F :=
    SlashInvariantFormClass.slash_action_eq F _ (Subgroup.mem_map_of_mem _ hTj)
  rw [hinv]

/-- The `tGLSlashCusp` forms depend only on the translate parameter modulo `q`. -/
theorem tGLSlashCusp_eq_of_dvd (M q : ℕ) [NeZero M] [NeZero q]
    (hqM : q ∣ M) {m n : ℤ} (h : (q : ℤ) ∣ m - n)
    (F : CuspForm (CongruenceSubgroup.Gamma1 M) 2) :
    tGLSlashCusp M q hqM m F = tGLSlashCusp M q hqM n F := by
  apply DFunLike.ext'
  rw [coe_tGLSlashCusp, coe_tGLSlashCusp]
  exact slash_tGL_eq_of_emod F h

/-! ## The translates and their pairings -/

/-- The `tGL q u` translate of a `Γ₁(M)`-form on `FirstKind (XH (M q, ker))`. -/
noncomputable def tGLOmega (M q : ℕ) [NeZero M] [NeZero q] (hqM : q ∣ M)
    (u : ℤ) (F : CuspForm (CongruenceSubgroup.Gamma1 M) 2) :
    FirstKind (XH (M * q) (diagKernel M q)) :=
  periodNormalizedEquiv (M * q) (diagKernel M q) (tGLSlashCusp M q hqM u F)

/-- The translate pairing `Φ(u) = ⟨ω u, ω 0⟩`. -/
noncomputable def tGLPhi (M q : ℕ) [NeZero M] [NeZero q] (hqM : q ∣ M)
    (u : ℤ) (F : CuspForm (CongruenceSubgroup.Gamma1 M) 2) : ℂ :=
  xhHermitianPair (M * q) (diagKernel M q) (tGLOmega M q hqM u F)
    (tGLOmega M q hqM 0 F)

theorem tGLOmega_eq_of_dvd (M q : ℕ) [NeZero M] [NeZero q]
    (hqM : q ∣ M) {m n : ℤ} (h : (q : ℤ) ∣ m - n)
    (F : CuspForm (CongruenceSubgroup.Gamma1 M) 2) :
    tGLOmega M q hqM m F = tGLOmega M q hqM n F := by
  unfold tGLOmega
  rw [tGLSlashCusp_eq_of_dvd M q hqM h F]

/-- Multiplying `tGL q u` on the right by `tGL q v` shifts the translate. -/
theorem tGLOmega_eq_pullback (M q : ℕ) [NeZero M] [NeZero q]
    (hqM : q ∣ M) (u v : ℤ) (F : CuspForm (CongruenceSubgroup.Gamma1 M) 2) :
    tGLOmega M q hqM u F =
      Hecke.pullbackAlongFirstKind (M * q) (diagKernel M q)
        (tGLAutXH M q hqM v) (tGLOmega M q hqM (u - v) F) := by
  apply Subtype.ext
  rw [Hecke.coe_pullbackAlongFirstKind]
  unfold tGLOmega
  have hslash : cuspFormSlashNormalizer (M * q) (diagKernel M q)
      (CuspForm.HeckeTGL.tGL q v) (gammaH_le_conjGL_tGL_of_dvd M q hqM v)
      (tGLSlashCusp M q hqM (u - v) F) = tGLSlashCusp M q hqM u F := by
    apply DFunLike.ext'
    rw [coe_cuspFormSlashNormalizer, coe_tGLSlashCusp, coe_tGLSlashCusp,
      ← SlashAction.slash_mul, CuspForm.HeckeTGL.tGL_add, sub_add_cancel]
  have hdiff := diffEquiv_tGLSlashCusp_diagKernel M q hqM v
    (tGLSlashCusp M q hqM (u - v) F)
  rw [hslash] at hdiff
  exact hdiff

/-- Translation invariance of the pairing: `⟨ω u, ω v⟩ = Φ (u - v)`. -/
theorem tGLPhi_sub (M q : ℕ) [NeZero M] [NeZero q] (hqM : q ∣ M)
    (u v : ℤ) (F : CuspForm (CongruenceSubgroup.Gamma1 M) 2) :
    xhHermitianPair (M * q) (diagKernel M q)
      (tGLOmega M q hqM u F) (tGLOmega M q hqM v F) =
      tGLPhi M q hqM (u - v) F := by
  have hu := tGLOmega_eq_pullback M q hqM u v F
  have hv := tGLOmega_eq_pullback M q hqM v v F
  have hv0 : v - v = (0 : ℤ) := sub_self v
  rw [hv0] at hv
  unfold tGLPhi
  rw [hu, hv]
  exact xhHermitianPair_tGL_unitary M q hqM v (tGLOmega M q hqM (u - v) F)
    (tGLOmega M q hqM 0 F)


/-! ## Algebraic properties of the cell pairing -/

theorem xhHermitianPair_add_right (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (θ θ₁ θ₂ : FirstKind (XH M H)) :
    xhHermitianPair M H θ (θ₁ + θ₂) =
      xhHermitianPair M H θ θ₁ + xhHermitianPair M H θ θ₂ := by
  have h1 := xhHermitianPair_conj_symm M H (θ₁ + θ₂) θ
  rw [xhHermitianPair_add_left, map_add] at h1
  rw [h1]
  congr 1
  · rw [xhHermitianPair_conj_symm M H θ θ₁]
    simp
  · rw [xhHermitianPair_conj_symm M H θ θ₂]
    simp

theorem xhHermitianPair_smul_right (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (c : ℂ) (θ θ' : FirstKind (XH M H)) :
    xhHermitianPair M H θ (c • θ') = conj c * xhHermitianPair M H θ θ' := by
  calc
    xhHermitianPair M H θ (c • θ')
        = conj (xhHermitianPair M H (c • θ') θ) := by
          have h := congrArg conj (xhHermitianPair_conj_symm M H θ (c • θ'))
          simpa using h.symm
    _ = conj (c * xhHermitianPair M H θ' θ) := by
          rw [xhHermitianPair_smul_left]
    _ = conj c * xhHermitianPair M H θ θ' := by
          rw [map_mul, xhHermitianPair_conj_symm M H θ θ']
          simp

theorem xhHermitianPair_zero_left (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (θ : FirstKind (XH M H)) : xhHermitianPair M H 0 θ = 0 := by
  simpa using xhHermitianPair_smul_left M H 0 (0 : FirstKind (XH M H)) θ

theorem xhHermitianPair_zero_right (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (θ : FirstKind (XH M H)) : xhHermitianPair M H θ 0 = 0 := by
  simpa using xhHermitianPair_smul_right M H 0 θ (0 : FirstKind (XH M H))

theorem xhHermitianPair_sum_left (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {ι : Type*} (s : Finset ι) (f : ι → FirstKind (XH M H))
    (θ : FirstKind (XH M H)) :
    xhHermitianPair M H (∑ i ∈ s, f i) θ =
      ∑ i ∈ s, xhHermitianPair M H (f i) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [xhHermitianPair_zero_left]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, xhHermitianPair_add_left, ih]

theorem xhHermitianPair_sum_right (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {ι : Type*} (s : Finset ι) (f : ι → FirstKind (XH M H))
    (θ : FirstKind (XH M H)) :
    xhHermitianPair M H θ (∑ i ∈ s, f i) =
      ∑ i ∈ s, xhHermitianPair M H θ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [xhHermitianPair_zero_right]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, xhHermitianPair_add_right, ih]

/-! ## Reduction of integer range sums modulo `q` -/

theorem sum_range_eq_sum_zmod {q : ℕ} [NeZero q] {X : Type*} [AddCommMonoid X] (f : ℤ → X) :
    ∑ u ∈ Finset.range q, f (u : ℤ) = ∑ w : ZMod q, f (w.val : ℤ) := by
  refine Finset.sum_nbij' (fun u : ℕ => (u : ZMod q)) (fun w : ZMod q => w.val)
    (fun _ _ => Finset.mem_univ _)
    (fun w _ => Finset.mem_range.mpr (ZMod.val_lt w))
    (fun u hu => ZMod.val_cast_of_lt (Finset.mem_range.mp hu))
    (fun w _ => ZMod.natCast_zmod_val w) (fun u hu => ?_)
  rw [ZMod.val_cast_of_lt (Finset.mem_range.mp hu)]

/-! ## Character arithmetic -/

/-- If `ε` does not factor through `M / q`, there is a unit `x mod M` with
`x ≡ 1 (mod M / q)` and `ε x ≠ 1`. -/
theorem exists_unit_of_not_factorsThrough {M : ℕ} [NeZero M] {q : ℕ} (hqM : q ∣ M)
    {ε : DirichletCharacter ℂ M} (hε : ¬ ε.FactorsThrough (M / q)) :
    ∃ x : (ZMod M)ˣ, (((x : ZMod M).val : ℤ) : ZMod (M / q)) = 1 ∧ ε (x : ZMod M) ≠ 1 := by
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (Nat.div_dvd_of_dvd hqM)] at hε
  obtain ⟨x, hx1, hx2⟩ := Set.not_subset.mp hε
  refine ⟨x, ?_, ?_⟩
  · have h : ZMod.unitsMap (Nat.div_dvd_of_dvd hqM) x = 1 := hx1
    rw [ZMod.unitsMap_def] at h
    have h' := congrArg (fun u : (ZMod (M / q))ˣ => (u : ZMod (M / q))) h
    simp only [Units.coe_map, MonoidHom.coe_coe, ZMod.castHom_apply, Units.val_one] at h'
    rw [Int.cast_natCast, ← ZMod.cast_eq_val, h']
  · intro h1
    apply hx2
    change x ∈ (MulChar.toUnitHom ε).ker
    rw [MonoidHom.mem_ker]
    apply Units.ext
    rw [MulChar.coe_toUnitHom, Units.val_one]
    exact h1

/-- Arithmetic step choosing the lower-cocycle parameter `c₀` for a unit `w mod q`. -/
theorem charStep_arith {M q : ℕ} [NeZero q] [Fact q.Prime] {d₀ m₀ : ℤ}
    (hd₀ : d₀ = 1 + ((M / q : ℕ) : ℤ) * m₀)
    (hd₀q : (d₀ : ZMod q) ≠ 0) {w : ZMod q} (hw : w ≠ 0) :
    ∃ c₀ : ℤ, (q : ℤ) ∣ c₀ * (((w * (d₀ : ZMod q)).val : ℕ) : ℤ) + m₀ ∧
      (q : ℤ) ∣ (w.val : ℤ) -
        (1 + (w.val : ℤ) * c₀ * ((M / q : ℕ) : ℤ)) *
          (((w * (d₀ : ZMod q)).val : ℕ) : ℤ) := by
  set L : ℕ := M / q with hLdef
  set u' : ZMod q := w * (d₀ : ZMod q) with hu'
  have hu'0 : u' ≠ 0 := mul_ne_zero hw hd₀q
  refine ⟨((-(m₀ : ZMod q) * u'⁻¹).val : ℤ), ?_, ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [mul_assoc, inv_mul_cancel₀ hu'0, mul_one, neg_add_cancel]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_one,
      Int.cast_natCast, ZMod.natCast_zmod_val]
    have hL : (L : ZMod q) * (m₀ : ZMod q) = (d₀ : ZMod q) - 1 := by
      have := congrArg (Int.cast : ℤ → ZMod q) hd₀
      simp only [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_natCast] at this
      rw [this]; ring
    have key : (1 + (w : ZMod q) * (-(m₀ : ZMod q) * u'⁻¹) * (L : ZMod q)) * u' = w := by
      have e1 : (w : ZMod q) * (-(m₀ : ZMod q) * u'⁻¹) * (L : ZMod q) * u'
          = -(w * ((L : ZMod q) * (m₀ : ZMod q))) := by
        field_simp
      rw [add_mul, one_mul, e1, hL, hu']
      ring
    rw [key, sub_self]


/-! ## Restriction dictionary and norm scaling for the inclusion `X₁(M) → X_H(Mq, ker)` -/

private noncomputable def cuspToFormW2 {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (f : CuspForm Γ k) : ModularForm Γ k :=
  ModularFormClass.modularForm f

@[simp] private theorem coe_cuspToFormW2 {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (f : CuspForm Γ k) : (⇑(cuspToFormW2 f) : ℍ → ℂ) = ⇑f := rfl

/-- The inclusion map `X₁(M) → X_H(Mq, ker)` expressed as the `α`-degeneracy map
transported across the top/bottom identification. -/
noncomputable def restrictPullback (M q : ℕ) [NeZero M] [NeZero q] :
    XH M ⊥ →ₐ[ℂ] XH (M * q) (diagKernel M q) :=
  (xHTopEquivXH M q).toAlgHom.comp (ModularCurve.heckeAlphaHBar ℂ M ⊥ q)

@[simp] theorem coe_restrictPullback (M q : ℕ) [NeZero M] [NeZero q] (x : XH M ⊥) :
    (restrictPullback M q x : LaurentSeries ℂ) = (x : LaurentSeries ℂ) := by
  change ((xHTopEquivXH M q (ModularCurve.heckeAlphaHBar ℂ M ⊥ q x) :
    XH (M * q) (diagKernel M q)) : LaurentSeries ℂ) = _
  rw [coe_xHTopEquivXH, ModularCurve.coe_heckeAlphaHBar]

/-- **Restriction dictionary compatibility**: under `periodNormalizedEquiv`, restricting
a `Γ₁(M)`-form to `Γ_H(Mq, ker)` corresponds to pull-back along `restrictPullback`. -/
theorem diffEquiv_restrictToGammaH (M q : ℕ) [NeZero M] [NeZero q]
    (F : CuspForm (CongruenceSubgroup.Gamma1 M) 2) (F0 : ModularCurve.SH M ⊥)
    (hcoe : (⇑F : ℍ → ℂ) = ⇑F0) :
    (ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
        (restrictToGammaH M q F) :
          Ω[XH (M * q) (diagKernel M q)⁄ℂ]) =
      Differential.pullbackAlong (restrictPullback M q)
        (ModularCurve.periodNormalizedEquiv M ⊥ F0 : Ω[XH M ⊥⁄ℂ]) := by
  let E₁ := ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M ⊥)
  let E₂ := ModularCurve.laurentBaseChange ℂ
    (ModularCurve.xHFunctionField (M * q) (diagKernel M q))
  let θ : Ω[XH M ⊥⁄ℂ] :=
    (ModularCurve.periodNormalizedEquiv M ⊥ F0 : Ω[XH M ⊥⁄ℂ])
  have hdiff := ModularCurve.diffQExp_pullbackAlong
    (L := ℂ) E₁ E₂ (restrictPullback M q) (RingHom.id (LaurentSeries ℂ)) (1 : ℂ)
    (fun x => coe_restrictPullback M q x)
    (fun y => by simp)
    θ
  have hθ : ModularCurve.diffQExp E₁ θ =
      HahnSeries.C PeriodDictionary.periodNormalization *
        RatioFieldOfGroup.qL (Γ := CohCarrier.GammaH M ⊥) (cuspToFormW2 F0) := by
    change ModularCurve.diffQExp (ModularCurve.laurentBaseChange ℂ
      (ModularCurve.xHFunctionField M ⊥))
      ((ModularCurve.periodNormalizedEquiv M ⊥ F0 : FirstKind (XH M ⊥)) :
        Ω[XH M ⊥⁄ℂ]) = _
    rw [ModularCurve.diffQExp_periodNormalizedEquiv]
    rw [← HahnSeries.C_mul_eq_smul]
    rfl
  have hLHS : ModularCurve.diffQExp E₂
      ((ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
        (restrictToGammaH M q F) :
          FirstKind (XH (M * q) (diagKernel M q))) :
            Ω[XH (M * q) (diagKernel M q)⁄ℂ]) =
      HahnSeries.C PeriodDictionary.periodNormalization *
        RatioFieldOfGroup.qL (Γ := CohCarrier.GammaH (M * q) (diagKernel M q))
          (cuspToFormW2 (restrictToGammaH M q F)) := by
    rw [ModularCurve.diffQExp_periodNormalizedEquiv]
    rw [← HahnSeries.C_mul_eq_smul]
    rfl
  have hqL : RatioFieldOfGroup.qL (Γ := CohCarrier.GammaH (M * q) (diagKernel M q))
      (cuspToFormW2 (restrictToGammaH M q F)) =
      RatioFieldOfGroup.qL (Γ := CohCarrier.GammaH M ⊥) (cuspToFormW2 F0) := by
    simp only [RatioFieldOfGroup.qL, coe_cuspToFormW2, coe_restrictToGammaH, hcoe]
  have hRHS : ModularCurve.diffQExp E₂
      (Differential.pullbackAlong (restrictPullback M q) θ) =
      HahnSeries.C PeriodDictionary.periodNormalization *
        RatioFieldOfGroup.qL (Γ := CohCarrier.GammaH (M * q) (diagKernel M q))
          (cuspToFormW2 (restrictToGammaH M q F)) := by
    rw [hdiff]
    change HahnSeries.C (1 : ℂ) * (RingHom.id (LaurentSeries ℂ))
        (ModularCurve.diffQExp E₁ θ) = _
    rw [hθ, RingHom.id_apply]
    simp only [map_one, one_mul]
    rw [hqL]
  apply CuspFormFirstKind.diffQExp_FX_injective (M * q) (diagKernel M q)
  exact hLHS.trans hRHS.symm

/-- Weight-two norm scaling for the inclusion `X₁(M) → X_H(Mq, ker)`:
the restricted form's pairing is `q` times its `X₁(M)`-pairing. -/
theorem xhHermitianPair_restrictToGammaH (M q : ℕ) [NeZero M] [NeZero q]
    (hqM : q ∣ M) (F : CuspForm (CongruenceSubgroup.Gamma1 M) 2)
    (F0 : ModularCurve.SH M ⊥) (hcoe : (⇑F : ℍ → ℂ) = ⇑F0) :
    ModularCurve.xhHermitianPair (M * q) (diagKernel M q)
      (ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
        (restrictToGammaH M q F))
      (ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
        (restrictToGammaH M q F)) =
    (q : ℂ) * ModularCurve.xhHermitianPair M ⊥
      (ModularCurve.periodNormalizedEquiv M ⊥ F0)
      (ModularCurve.periodNormalizedEquiv M ⊥ F0) := by
  have hfinα : AlgebraicCurve.FiniteAlong ℂ (ModularCurve.heckeAlphaHBar ℂ M ⊥ q) :=
    ModularCurve.HeckeInputsHAll.finiteAlong_of_hom ℂ M ⊥ q _
  have hfin_e : AlgebraicCurve.FiniteAlong ℂ (xHTopEquivXH M q).toAlgHom :=
    AlgebraicCurve.finiteAlong_of_surjective (xHTopEquivXH M q).toAlgHom
      (xHTopEquivXH M q).surjective
  have hfin : AlgebraicCurve.FiniteAlong ℂ (restrictPullback M q) := by
    change AlgebraicCurve.FiniteAlong ℂ
      ((xHTopEquivXH M q).toAlgHom.comp (ModularCurve.heckeAlphaHBar ℂ M ⊥ q))
    exact AlgebraicCurve.finiteAlong_comp _ _ hfinα hfin_e
  have hint : (restrictPullback M q).toRingHom.IsIntegral :=
    ModularCurve.HeckeInputsHAll.isIntegral_of_finiteAlong _ hfin
  haveI : CharZero (XH M ⊥) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (XH M ⊥)).injective
  have hsep : AlgebraicCurve.SeparableAlong ℂ (restrictPullback M q) :=
    AlgebraicCurve.separableAlong_of_charZero _ hint
  have hdeg_e : AlgebraicCurve.finrankAlong ℂ
      (xHTopEquivXH M q).toAlgHom = 1 :=
    finrankAlong_algEquiv_eq_one_of_equiv (xHTopEquivXH M q)
  have hdegα : AlgebraicCurve.finrankAlong ℂ
      (ModularCurve.heckeAlphaHBar ℂ M ⊥ q) = q :=
    ModularCurve.finrankAlong_heckeAlphaHBar_of_dvd ℂ M ⊥ q hqM
  have hdeg : AlgebraicCurve.finrankAlong ℂ (restrictPullback M q) = q := by
    change AlgebraicCurve.finrankAlong ℂ
      ((xHTopEquivXH M q).toAlgHom.comp
        (ModularCurve.heckeAlphaHBar ℂ M ⊥ q)) = q
    rw [AlgebraicCurve.finrankAlong_comp, hdegα, hdeg_e, mul_one]
  set eta : FirstKind (XH M ⊥) := ModularCurve.periodNormalizedEquiv M ⊥ F0 with heta
  let pb : FirstKind (XH M ⊥) → FirstKind (XH (M * q) (diagKernel M q)) := fun θ =>
    ⟨Differential.pullbackAlong (restrictPullback M q) (θ : Ω[XH M ⊥⁄ℂ]),
      Differential.CorrespondenceRegular.pullbackAlong_mem (restrictPullback M q)
        hint hfin
        (IsFunctionField.exists_transcendental (K := ℂ) (F := XH M ⊥)) θ.2⟩
  have hF : ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
      (restrictToGammaH M q F) = pb eta := by
    apply Subtype.ext
    exact diffEquiv_restrictToGammaH M q F F0 hcoe
  rw [hF]
  have hpb := ModularCurve.xhHermitianPair_pullbackAlong_eq_finrankAlong M ⊥
    (M * q) (diagKernel M q) (restrictPullback M q) hint hfin hsep eta eta
  rw [hdeg] at hpb
  exact hpb

/-- Weight-two diagonal norm scaling for a `Γ₁(M)`-form whose underlying function is
that of `F0`, via the `diagPullback` dictionary. -/
theorem xhHermitianPair_diagSlashCusp_of_coe (M q : ℕ) [NeZero M] [NeZero q]
    [Fact q.Prime] (hqM : q ∣ M) (F : CuspForm (CongruenceSubgroup.Gamma1 M) 2)
    (F0 : ModularCurve.SH M ⊥) (hcoe : (⇑F : ℍ → ℂ) = ⇑F0) :
    ModularCurve.xhHermitianPair (M * q) (diagKernel M q)
      (ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
        (diagSlashCusp M q F))
      (ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
        (diagSlashCusp M q F)) =
    (q : ℂ) * ModularCurve.xhHermitianPair M ⊥
      (ModularCurve.periodNormalizedEquiv M ⊥ F0)
      (ModularCurve.periodNormalizedEquiv M ⊥ F0) := by
  have h := xhHermitianPair_diagSlashCusp M q hqM F0 F0
  convert h using 2
  all_goals
    apply congrArg (fun G : ModularCurve.SH (M * q) (diagKernel M q) =>
      ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q) G)
    apply DFunLike.ext'
    simp only [coe_diagSlashCusp]
    rw [hcoe]
    rfl


/-! ## The lower-cocycle recurrence for `Φ` -/

/-- The `tGL 0` translate is the restricted form itself. -/
theorem tGLSlashCusp_zero (M q : ℕ) [NeZero M] [NeZero q] (hqM : q ∣ M)
    (F : CuspForm (CongruenceSubgroup.Gamma1 M) 2) :
    tGLSlashCusp M q hqM 0 F = restrictToGammaH M q F := by
  apply DFunLike.ext'
  rw [coe_tGLSlashCusp, coe_restrictToGammaH, CuspForm.HeckeTGL.tGL_zero,
    SlashAction.slash_one]

/-- `ω 0` is the restricted form's period-normalized differential. -/
theorem tGLOmega_zero_eq_restrict (M q : ℕ) [NeZero M] [NeZero q] (hqM : q ∣ M)
    (F : CuspForm (CongruenceSubgroup.Gamma1 M) 2) :
    tGLOmega M q hqM 0 F =
      ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
        (restrictToGammaH M q F) := by
  unfold tGLOmega
  rw [tGLSlashCusp_zero]

/-- The lower-unipotent pullback fixes `ω 0` for a nebentypus form. -/
theorem tGLOmega_zero_lowerUnipotent_fixed (M q : ℕ) [NeZero M] [NeZero q]
    (hqM : q ∣ M) {ε : DirichletCharacter ℂ M}
    {F : CuspForm (CongruenceSubgroup.Gamma1 M) 2}
    (hF : CuspForm.HasNebentypus ε F) (k : ℤ) :
    Hecke.pullbackAlongFirstKind (M * q) (diagKernel M q)
      (lowerUnipotentAutXH M q hqM k) (tGLOmega M q hqM 0 F) =
      tGLOmega M q hqM 0 F := by
  apply Subtype.ext
  rw [Hecke.coe_pullbackAlongFirstKind]
  unfold tGLOmega
  have hslash : cuspFormSlashNormalizer (M * q) (diagKernel M q)
      (lowerUnipotentGL M k) (gammaH_le_conjGL_lowerUnipotent_of_dvd M q hqM k)
      (tGLSlashCusp M q hqM 0 F) = tGLSlashCusp M q hqM 0 F := by
    apply DFunLike.ext'
    rw [coe_cuspFormSlashNormalizer, coe_tGLSlashCusp]
    simp only [CuspForm.HeckeTGL.tGL_zero, SlashAction.slash_one]
    exact slash_lowerUnipotent_eq_of_hasNebentypus hF k
  have hdiff := diffEquiv_lowerUnipotentSlashCusp M q hqM k
    (tGLSlashCusp M q hqM 0 F)
  rw [hslash] at hdiff
  exact hdiff.symm

/-- The lower-cocycle slash relation gives the recurrence
`Φ(w) = ε(dd γ') * Φ(w')`. -/
theorem tGLPhi_recurrence (M q : ℕ) [NeZero M] [NeZero q]
    (hqM : q ∣ M) {ε : DirichletCharacter ℂ M}
    {F : CuspForm (CongruenceSubgroup.Gamma1 M) 2}
    (hF : CuspForm.HasNebentypus ε F)
    (k w w' : ℤ) (γ' : SL(2, ℤ))
    (hγ0 : γ' ∈ CongruenceSubgroup.Gamma0 M)
    (hfac : CuspForm.HeckeTGL.tGL q w * lowerUnipotentGL M k *
        (CuspForm.HeckeTGL.tGL q w')⁻¹ =
      (Matrix.SpecialLinearGroup.mapGL ℝ γ' : GL (Fin 2) ℝ)) :
    tGLPhi M q hqM w F =
      ε (ModularForm.Level.dd (N := M) γ') * tGLPhi M q hqM w' F := by
  have hslashForm : cuspFormSlashNormalizer (M * q) (diagKernel M q)
      (lowerUnipotentGL M k) (gammaH_le_conjGL_lowerUnipotent_of_dvd M q hqM k)
      (tGLSlashCusp M q hqM w F) =
      ε (ModularForm.Level.dd (N := M) γ') • tGLSlashCusp M q hqM w' F := by
    apply DFunLike.ext'
    rw [coe_cuspFormSlashNormalizer, coe_tGLSlashCusp,
      FunLike.coe_smul]
    exact slash_lowerCocycle_of_hasNebentypus hF q k w w' γ' hγ0 hfac
  have hpull : Hecke.pullbackAlongFirstKind (M * q) (diagKernel M q)
      (lowerUnipotentAutXH M q hqM k) (tGLOmega M q hqM w F) =
      ε (ModularForm.Level.dd (N := M) γ') • tGLOmega M q hqM w' F := by
    have hFirst : ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
        (ε (ModularForm.Level.dd (N := M) γ') • tGLSlashCusp M q hqM w' F) =
        ε (ModularForm.Level.dd (N := M) γ') • tGLOmega M q hqM w' F := by
      unfold tGLOmega
      exact map_smul _ _ _
    apply Subtype.ext
    rw [Hecke.coe_pullbackAlongFirstKind, ← hFirst]
    unfold tGLOmega
    have hdiff := diffEquiv_lowerUnipotentSlashCusp M q hqM k
      (tGLSlashCusp M q hqM w F)
    rw [hslashForm] at hdiff
    exact hdiff.symm
  have hunit := xhHermitianPair_lowerUnipotent_unitary M q hqM k
    (tGLOmega M q hqM w F) (tGLOmega M q hqM 0 F)
  rw [hpull, tGLOmega_zero_lowerUnipotent_fixed M q hqM hF k] at hunit
  rw [xhHermitianPair_smul_left] at hunit
  unfold tGLPhi
  exact hunit.symm

/-- Arithmetic form of the recurrence: for every nonzero `w mod q`,
`Φ(w) = ε(d₀) * Φ(w * d₀)`. -/
theorem tGLPhi_recurrence_of_ne (M q : ℕ) [NeZero M] [NeZero q] [Fact q.Prime]
    (hqM : q ∣ M) {ε : DirichletCharacter ℂ M}
    {F : CuspForm (CongruenceSubgroup.Gamma1 M) 2}
    (hF : CuspForm.HasNebentypus ε F)
    {d₀ m₀ : ℤ} (hd₀ : d₀ = 1 + ((M / q : ℕ) : ℤ) * m₀)
    (hd₀q : (d₀ : ZMod q) ≠ 0) {w : ZMod q} (hw : w ≠ 0) :
    tGLPhi M q hqM (w.val : ℤ) F =
      ε (d₀ : ZMod M) *
        tGLPhi M q hqM (((w * (d₀ : ZMod q)).val : ℕ) : ℤ) F := by
  set u : ℤ := (w.val : ℤ) with hu
  set u' : ℤ := (((w * (d₀ : ZMod q)).val : ℕ) : ℤ) with hu'
  obtain ⟨c₀, h1, h2⟩ := charStep_arith (M := M) (q := q) (d₀ := d₀) (m₀ := m₀)
    hd₀ hd₀q hw
  have hdiv : (q : ℤ) ∣ u - u' - u * u' * c₀ * ((M / q : ℕ) : ℤ) := by
    rw [hu, hu']
    convert h2 using 1
    ring
  obtain ⟨γ', hγ0, hγ'11, hfac⟩ := exists_lowerCocycle M q hqM c₀ u u' hdiv
  have hrec := tGLPhi_recurrence M q hqM hF c₀ u u' γ' hγ0 hfac
  have hchar : ε (ModularForm.Level.dd (N := M) γ') = ε (d₀ : ZMod M) := by
    congr 1
    have hγ11 : (((γ' : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ)) =
        1 - c₀ * u' * ((M / q : ℕ) : ℤ) := by
      rw [hγ'11]
      ring
    rw [ModularForm.Level.dd, hγ11, ZMod.intCast_eq_intCast_iff_dvd_sub, hd₀]
    obtain ⟨t, ht⟩ := h1
    have hcalc : (1 : ℤ) + ((M / q : ℕ) : ℤ) * m₀ -
        (1 - c₀ * u' * ((M / q : ℕ) : ℤ)) =
        ((M / q : ℕ) : ℤ) * (c₀ * u' + m₀) := by ring
    rw [hcalc, ht, ← mul_assoc]
    refine Dvd.dvd.mul_right ?_ _
    exact ⟨1, by rw [mul_one]; exact_mod_cast Nat.div_mul_cancel hqM⟩
  rw [hrec, hchar]


private theorem intCast_eq_one_iff_zmod (N : ℕ) (a : ℤ) :
    (a : ZMod N) = 1 ↔ (N : ℤ) ∣ a - 1 := by
  rw [show (1 : ZMod N) = ((1 : ℤ) : ZMod N) by norm_cast,
    ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]

/-- **Weight-two `NormSqPow` identity via the cell pairing.**  For a nonzero
`Γ₁(M)`-cusp form `g` with nebentypus `ε` not factoring through `M / q`, prime
`q ∣ M`, and the `U_q` q-coefficient law `qCoeff g (q * n) = a * qCoeff g n`,
one has `‖a‖ ^ 2 = q`. -/
theorem weightTwo_norm_sq_eq_of_qCoeff_mul_eq_of_not_factorsThrough
    (M : ℕ) [NeZero M] (q : ℕ) [NeZero q] [Fact q.Prime] (hqM : q ∣ M)
    (ε : DirichletCharacter ℂ M) (hε : ¬ ε.FactorsThrough (M / q))
    (g : CuspForm (CongruenceSubgroup.Gamma1 M) 2) (hg0 : g ≠ 0)
    (hg : CuspForm.HasNebentypus ε g) (a : ℂ)
    (ha : ∀ n : ℕ, ModularFormClass.qCoeff g (q * n) = a * ModularFormClass.qCoeff g n) :
    ‖a‖ ^ 2 = (q : ℝ) := by
  have hq : q.Prime := Fact.out
  let η0 : FirstKind (XH M ⊥) :=
    ModularCurve.periodNormalizedEquiv M ⊥ (cuspBotOfGamma1 M g)
  let P0 : ℂ := ModularCurve.xhHermitianPair M ⊥ η0 η0
  have hP0_ne : P0 ≠ 0 := by
    intro h0
    have hη0 : ModularCurve.periodNormalizedEquiv M ⊥ (cuspBotOfGamma1 M g) = 0 :=
      ModularCurve.xhHermitianPair_eq_zero_of_self_eq_zero M ⊥ η0 h0
    have hF0zero : cuspBotOfGamma1 M g = 0 := by
      apply (ModularCurve.periodNormalizedEquiv M ⊥).injective
      rw [hη0, map_zero]
    apply hg0
    apply DFunLike.ext'
    rw [← coe_cuspBotOfGamma1 M g, hF0zero]
    rfl
  obtain ⟨x, hx1, hx2⟩ := exists_unit_of_not_factorsThrough hqM hε
  set d₀ : ℤ := ((x : ZMod M).val : ℤ) with hd₀def
  have hd₀M : (d₀ : ZMod M) = (x : ZMod M) := by
    rw [hd₀def, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hε1 : ε (d₀ : ZMod M) ≠ 1 := by
    rw [hd₀M]; exact hx2
  obtain ⟨m₀, hm₀⟩ : ((M / q : ℕ) : ℤ) ∣ d₀ - 1 := by
    have hx1' : (d₀ : ZMod (M / q)) = 1 := by
      rw [hd₀def]
      exact hx1
    exact (intCast_eq_one_iff_zmod (M / q) d₀).mp hx1'
  have hd₀ : d₀ = 1 + ((M / q : ℕ) : ℤ) * m₀ := by linarith
  have hd₀q : (d₀ : ZMod q) ≠ 0 := by
    intro h
    rw [hd₀def, Int.cast_natCast, ZMod.natCast_eq_zero_iff] at h
    have hcop := ZMod.val_coe_unit_coprime x
    have hqeq : q = 1 := Nat.eq_one_of_dvd_coprimes hcop h hqM
    exact hq.one_lt.ne' hqeq
  -- Vanishing of the sum over the nonzero residue classes.
  let f : ZMod q → ℂ := fun w => tGLPhi M q hqM (w.val : ℤ) g
  have hPhi_mul : ∀ w : ZMod q, w ≠ 0 → f w = ε (d₀ : ZMod M) * f (w * (d₀ : ZMod q)) :=
    fun w hw => tGLPhi_recurrence_of_ne M q hqM hg hd₀ hd₀q hw
  have hS0 : ∑ w ∈ Finset.univ.erase (0 : ZMod q), f w = 0 := by
    have hd : (d₀ : ZMod q) ≠ 0 := hd₀q
    have hbij : ∑ w ∈ Finset.univ.erase (0 : ZMod q), f (w * (d₀ : ZMod q)) =
        ∑ w ∈ Finset.univ.erase (0 : ZMod q), f w := by
      refine Finset.sum_nbij' (fun w => w * (d₀ : ZMod q))
        (fun w => w * (d₀ : ZMod q)⁻¹) ?_ ?_ ?_ ?_ ?_
      · intro w hw
        exact Finset.mem_erase.mpr
          ⟨mul_ne_zero (Finset.mem_erase.mp hw).1 hd, Finset.mem_univ _⟩
      · intro w hw
        exact Finset.mem_erase.mpr
          ⟨mul_ne_zero (Finset.mem_erase.mp hw).1 (inv_ne_zero hd), Finset.mem_univ _⟩
      · intro w _; simp only [mul_assoc, mul_inv_cancel₀ hd, mul_one]
      · intro w _; simp only [mul_assoc, inv_mul_cancel₀ hd, mul_one]
      · intro w _; rfl
    have hsum : ∑ w ∈ Finset.univ.erase (0 : ZMod q), f w =
        ε (d₀ : ZMod M) * ∑ w ∈ Finset.univ.erase (0 : ZMod q), f w := by
      have hS : ∑ w ∈ Finset.univ.erase (0 : ZMod q), f w =
          ε (d₀ : ZMod M) *
            ∑ w ∈ Finset.univ.erase (0 : ZMod q), f (w * (d₀ : ZMod q)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w hw =>
          hPhi_mul w (Finset.mem_erase.mp hw).1
      exact hS.trans (congrArg (fun t => ε (d₀ : ZMod M) * t) hbij)
    have hzero : (1 - ε (d₀ : ZMod M)) *
        ∑ w ∈ Finset.univ.erase (0 : ZMod q), f w = 0 := by
      rw [sub_mul, one_mul]
      nth_rewrite 1 [hsum]
      exact sub_self _
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hε1.symm)
  have hSall : ∑ w : ZMod q, f w = tGLPhi M q hqM 0 g := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)), hS0, add_zero]
    simp [f]
  -- The translate-sum identity on `Γ_H(Mq, ker)`.
  have hsum_slash : ∑ u ∈ Finset.range q, tGLSlashCusp M q hqM (u : ℤ) g =
      a • diagSlashCusp M q g := by
    apply DFunLike.ext'
    rw [show (⇑(∑ u ∈ Finset.range q, tGLSlashCusp M q hqM (u : ℤ) g) : ℍ → ℂ) =
        ∑ u ∈ Finset.range q, ⇑(tGLSlashCusp M q hqM (u : ℤ) g) from
      FunLike.coe_sum (Finset.range q) _]
    rw [FunLike.coe_smul, coe_diagSlashCusp]
    calc
      ∑ u ∈ Finset.range q, (⇑(tGLSlashCusp M q hqM (u : ℤ) g) : ℍ → ℂ)
          = ∑ u ∈ Finset.range q,
              ((⇑g : ℍ → ℂ) ∣[(2 : ℤ)] CuspForm.HeckeTGL.tGL q (u : ℤ)) := by
              exact Finset.sum_congr rfl fun u _ => coe_tGLSlashCusp M q hqM (u : ℤ) g
      _ = a • ((⇑g : ℍ → ℂ) ∣[(2 : ℤ)] ModularForm.heckeDiagMatrix q) := by
              have h := CuspForm.HeckeTGL.sum_slash_tGL (M := M) (k := (2 : ℤ))
                (ℓ := q) hq.ne_zero g a ha
              simpa using h
  have homega_sum : ∑ u ∈ Finset.range q, tGLOmega M q hqM (u : ℤ) g =
      a • ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
        (diagSlashCusp M q g) := by
    have h := congrArg (fun F : ModularCurve.SH (M * q) (diagKernel M q) =>
      ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q) F) hsum_slash
    rw [map_sum, map_smul] at h
    simpa [tGLOmega] using h
  -- Pairing of the left-hand side.
  have hpair_sub : ∀ u v : ℤ,
      ModularCurve.xhHermitianPair (M * q) (diagKernel M q)
        (tGLOmega M q hqM u g) (tGLOmega M q hqM v g) =
        tGLPhi M q hqM (u - v) g :=
    fun u v => tGLPhi_sub M q hqM u v g
  have hPhi_mod : ∀ {m n : ℤ}, (q : ℤ) ∣ m - n →
      tGLPhi M q hqM m g = tGLPhi M q hqM n g := by
    intro m n hmn
    unfold tGLPhi
    rw [tGLOmega_eq_of_dvd M q hqM hmn g]
  have hLHS1 : ModularCurve.xhHermitianPair (M * q) (diagKernel M q)
      (∑ u ∈ Finset.range q, tGLOmega M q hqM (u : ℤ) g)
      (∑ u ∈ Finset.range q, tGLOmega M q hqM (u : ℤ) g) =
      ∑ u ∈ Finset.range q, ∑ v ∈ Finset.range q,
        tGLPhi M q hqM ((u : ℤ) - (v : ℤ)) g := by
    rw [xhHermitianPair_sum_left]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [xhHermitianPair_sum_right]
    exact Finset.sum_congr rfl fun v _ => hpair_sub (u : ℤ) (v : ℤ)
  have hdouble : ∑ u ∈ Finset.range q, ∑ v ∈ Finset.range q,
        tGLPhi M q hqM ((u : ℤ) - (v : ℤ)) g =
      ∑ w : ZMod q, ∑ w' : ZMod q,
        tGLPhi M q hqM (((w - w').val : ℕ) : ℤ) g := by
    rw [sum_range_eq_sum_zmod (q := q) (fun u : ℤ =>
        ∑ v ∈ Finset.range q, tGLPhi M q hqM (u - (v : ℤ)) g)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [sum_range_eq_sum_zmod (q := q) (fun v : ℤ =>
        tGLPhi M q hqM ((w.val : ℤ) - v) g)]
    refine Finset.sum_congr rfl fun w' _ => ?_
    apply hPhi_mod
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp
  have hstep3 : ∑ w : ZMod q, ∑ w' : ZMod q,
        tGLPhi M q hqM (((w - w').val : ℕ) : ℤ) g =
      (q : ℂ) * tGLPhi M q hqM 0 g := by
    have hswap : ∑ w : ZMod q, ∑ w' : ZMod q,
        tGLPhi M q hqM (((w - w').val : ℕ) : ℤ) g =
        ∑ w' : ZMod q, ∑ v : ZMod q, f v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w' _ => ?_
      exact Fintype.sum_equiv (Equiv.subRight w') _ _ fun _ => rfl
    rw [hswap, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hSall]
  have hLHS : ModularCurve.xhHermitianPair (M * q) (diagKernel M q)
      (∑ u ∈ Finset.range q, tGLOmega M q hqM (u : ℤ) g)
      (∑ u ∈ Finset.range q, tGLOmega M q hqM (u : ℤ) g) =
      (q : ℂ) * tGLPhi M q hqM 0 g := by
    rw [hLHS1, hdouble, hstep3]
  -- Pairing of the right-hand side.
  have hdiag := xhHermitianPair_diagSlashCusp_of_coe M q hqM g
    (cuspBotOfGamma1 M g) (coe_cuspBotOfGamma1 M g).symm
  have hRHS : ModularCurve.xhHermitianPair (M * q) (diagKernel M q)
      (a • ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
        (diagSlashCusp M q g))
      (a • ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
        (diagSlashCusp M q g)) =
      (a * conj a) * ((q : ℂ) * P0) := by
    calc
      ModularCurve.xhHermitianPair (M * q) (diagKernel M q)
          (a • ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
            (diagSlashCusp M q g))
          (a • ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
            (diagSlashCusp M q g))
          = (a * conj a) * ModularCurve.xhHermitianPair (M * q) (diagKernel M q)
              (ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
                (diagSlashCusp M q g))
              (ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
                (diagSlashCusp M q g)) := by
              rw [xhHermitianPair_smul_left, xhHermitianPair_smul_right, ← mul_assoc]
      _ = (a * conj a) * ((q : ℂ) * P0) := by
              rw [hdiag]
  -- Identification of `Φ 0` with `q * P0` via the restriction scaling.
  have hrestrict := xhHermitianPair_restrictToGammaH M q hqM g
    (cuspBotOfGamma1 M g) (coe_cuspBotOfGamma1 M g).symm
  have hPhi0 : tGLPhi M q hqM 0 g = (q : ℂ) * P0 := by
    unfold tGLPhi
    rw [tGLOmega_zero_eq_restrict M q hqM g]
    -- Both arguments are now the restricted form's differential.
    have hrestrict' : ModularCurve.xhHermitianPair (M * q) (diagKernel M q)
        (ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
          (restrictToGammaH M q g))
        (ModularCurve.periodNormalizedEquiv (M * q) (diagKernel M q)
          (restrictToGammaH M q g)) =
        (q : ℂ) * P0 := hrestrict
    exact hrestrict'
  -- Compare the two pairings and cancel the nonzero diagonal factor.
  have hpair_eq : (q : ℂ) * ((q : ℂ) * P0) = (a * conj a) * ((q : ℂ) * P0) := by
    have h1 := congrArg (fun θ : FirstKind (XH (M * q) (diagKernel M q)) =>
      ModularCurve.xhHermitianPair (M * q) (diagKernel M q) θ θ) homega_sum
    rw [hLHS, hRHS] at h1
    rw [hPhi0] at h1
    exact h1
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hqP0_ne : (q : ℂ) * P0 ≠ 0 := mul_ne_zero hqC hP0_ne
  have hkey : (q : ℂ) = a * conj a :=
    mul_right_cancel₀ hqP0_ne hpair_eq
  have hnormC : (q : ℂ) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [hkey, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnormR : (q : ℝ) = ‖a‖ ^ 2 := by
    apply Complex.ofReal_injective
    simpa using hnormC
  exact hnormR.symm

end ModularCurve.FullLevel


/-- Weight-two `NormSqPow` headline in the analytic theorem's surface shape. -/
theorem CuspForm.weightTwo_norm_sq_eq_of_qCoeff_mul_eq_of_not_factorsThrough
    (M : ℕ) [NeZero M] (ε : DirichletCharacter ℂ M) {q : ℕ} (hq : q.Prime) (hqM : q ∣ M)
    (hε : ¬ ε.FactorsThrough (M / q))
    (g : CuspForm (CongruenceSubgroup.Gamma1 M) 2) (hg0 : g ≠ 0)
    (hg : CuspForm.HasNebentypus ε g) (a : ℂ)
    (ha : ∀ n : ℕ, ModularFormClass.qCoeff g (q * n) = a * ModularFormClass.qCoeff g n) :
    ‖a‖ ^ 2 = (q : ℝ) := by
  haveI : NeZero q := ⟨hq.ne_zero⟩
  haveI : Fact q.Prime := ⟨hq⟩
  exact ModularCurve.FullLevel.weightTwo_norm_sq_eq_of_qCoeff_mul_eq_of_not_factorsThrough
    M q hqM ε hε g hg0 hg a ha

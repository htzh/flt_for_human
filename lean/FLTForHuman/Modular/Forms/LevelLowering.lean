/-
  Weight-two level-lowering and oldform algebra for `Γ₁` and `Γ_H`.

  This module is the pure `SL₂(ℤ)` / `CuspForm`-slash part of the weight-two
  Atkin--Lehner layer.  It contains no Petersson product and no analytic
  integral:

  * `raiseLevel`, `raiseLevelGamma1`: the degeneracy raising maps
   `B_d f (τ) = f (d τ)`, with their `q`-expansion laws;
  * `exists_eq_raiseLevel_prime_of_qCoeff_eq_zero`: the one-prime descent
    lemma.  If a weight-two `Γ₁(M)` cusp form has coefficients supported on
    the multiples of a prime `p ∣ M`, it is `B_p g` for a `Γ₁(M / p)`-form
    `g(τ) = f(τ / p)`;
  * `atkinLehner_oldform_of_qCoeff_coprime_eq_zero`: the multi-prime
    Atkin--Lehner--Li decomposition for `Γ₁`;
  * `atkinLehner_oldform_gammaH_of_qCoeff_coprime_eq_zero`: its `Γ_H`
    version, obtained by averaging over `H`.

  All ingredients are algebraic/group-theoretic.  In particular the legacy
  lowering module imported below (`ModularForms.AtkinLehnerLowering`) has no
  `Petersson*` in its import cone.
-/
module

public import FLTForHuman.Modular.Algebra.Gamma1Group
public import FLTForHuman.Modular.Algebra.GammaH
public import FLTForHuman.Modular.Forms.Diamond
public import FLTForHuman.ModularForms.HeckeDiagDegeneracy
public import FLTForHuman.ModularForms.AtkinLehnerLowering
public import FLTForHuman.ModularForms.CuspFormSlashHecke
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularForm ModularFormClass
open scoped MatrixGroups ModularForm

namespace CuspForm

local notation "Γ₁ℝ" M => ((CongruenceSubgroup.Gamma1 M : Subgroup SL(2, ℤ)) :
  Subgroup (GL (Fin 2) ℝ))

/-! ## Basic helpers -/

/-- `(1 : ℝ)` is a strict period of `Γ_H(M)`, since `T ∈ Γ_H(M)`. -/
theorem one_mem_strictPeriods_GammaH_levelLowering (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) :
    (1 : ℝ) ∈ ((CohCarrier.GammaH M H : Subgroup SL(2, ℤ)) :
      Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  have hT : ModularGroup.T ∈ CohCarrier.GammaH M H :=
    CohCarrier.translation_mem_GammaH M H
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem hT]
  exact AddSubgroup.mem_zmultiples 1

/-- `(1 : ℝ)` is a strict period of `Γ₁(M)`. -/
theorem one_mem_strictPeriods_Gamma1_levelLowering (M : ℕ) :
    (1 : ℝ) ∈ (Γ₁ℝ M).strictPeriods := by
  rw [CongruenceSubgroup.strictPeriods_Gamma1]
  exact AddSubgroup.mem_zmultiples 1

/-- The upper-half-plane point `τ / p`, as the action of `diag(1, p)`. -/
abbrev divUpperHalfPlane (p : ℕ) (hp : p ≠ 0) (τ : UpperHalfPlane) : UpperHalfPlane :=
  CuspForm.SupportVanishing.lowGL p hp • τ

/-- `diag(p, 1)` is the inverse action of `diag(1, p)` on `ℍ`. -/
theorem heckeDiagMatrix_smul_divUpperHalfPlane {p : ℕ} (hp : p ≠ 0)
    (τ : UpperHalfPlane) :
    ModularForm.heckeDiagMatrix p • divUpperHalfPlane p hp τ = τ := by
  apply UpperHalfPlane.ext
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have hdet1 : (0 : ℝ) < (ModularForm.heckeDiagMatrix p).det :=
    ModularForm.det_heckeDiagMatrix_pos p
  have hdet2 : (0 : ℝ) < (CuspForm.SupportVanishing.lowGL p hp).det := by
    rw [CuspForm.SupportVanishing.det_lowGL]
    exact_mod_cast Nat.pos_of_ne_zero hp
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet1,
    UpperHalfPlane.coe_smul_of_det_pos hdet2]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom,
    CuspForm.SupportVanishing.val_lowGL, ModularForm.val_heckeDiagMatrix hp]
  field_simp [hp']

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

/-! ## Degeneracy raising maps -/

/-- Compatibility of the unit subgroups at levels `L = M / d` and `M`:
the reduction modulo `M / d` of every unit in `H` lies in `H'`. -/
def UnitCompatible {L M : ℕ} (H : Subgroup (ZMod M)ˣ) (H' : Subgroup (ZMod L)ˣ)
    (hL : L ∣ M) : Prop :=
  ∀ u : (ZMod M)ˣ, u ∈ H → ZMod.unitsMap hL u ∈ H'

/-- The unnormalised raising slash `g ∣[k] diag(d, 1)` for `Γ_H`. -/
def raiseLevelHSlash {M d : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    {H' : Subgroup (ZMod (M / d))ˣ} (hd : d ∣ M)
    (hcomp : UnitCompatible H H' (Nat.div_dvd_of_dvd hd))
    (k : ℤ) (g : CuspForm (CohCarrier.GammaH (M / d) H') k) :
    CuspForm (CohCarrier.GammaH M H) k := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact (NeZero.ne M) (Nat.eq_zero_of_zero_dvd hd)
  have hdMN : d * (M / d) ∣ M := by
    refine ⟨1, ?_⟩
    rw [Nat.mul_div_cancel' hd, mul_one]
  have hLpos : 0 < M / d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) hd)
      (Nat.pos_of_ne_zero hd0)
  have : NeZero (M / d) := ⟨hLpos.ne'⟩
  refine
    { toFun := (⇑g : UpperHalfPlane → ℂ) ∣[k] ModularForm.heckeDiagMatrix d
      slash_action_eq' := ?_
      holo' := CuspFormClass.holo g |> fun h => h.slash k _
      zero_at_cusps' := ?_ }
  · intro A hA
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hA
    obtain ⟨hγ0, hγH⟩ := CohCarrier.mem_GammaH_iff.mp hγ
    obtain ⟨γ', hγ'0, hconj, h00, h11, -⟩ :=
      CuspForm.DegeneracyGamma1.exists_cocycle (M := M / d) (N := M) hd0 hdMN hγ0
    have hγ'H' : γ' ∈ CohCarrier.GammaH (M / d) H' := by
      rw [CohCarrier.mem_GammaH_iff]
      refine ⟨hγ'0, ?_⟩
      have hred : CohCarrier.gamma0Units (M / d) ⟨γ', hγ'0⟩ =
          ZMod.unitsMap (Nat.div_dvd_of_dvd hd)
            (CohCarrier.gamma0Units M ⟨γ, hγ0⟩) := by
        apply Units.ext
        rw [CohCarrier.val_gamma0Units, ZMod.unitsMap_val, CohCarrier.val_gamma0Units]
        change ((γ' 1 1 : ℤ) : ZMod (M / d)) =
          ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (M / d))
            (((γ 1 1 : ℤ) : ZMod M))
        rw [h11]
        simp
      rw [hred]
      exact hcomp _ hγH
    rw [← SlashAction.slash_mul,
      CuspForm.DegeneracyGamma1.heckeDiagMatrix_mul_eq hd0 hconj,
      SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq g _ (Subgroup.mem_map_of_mem _ hγ'H')]
  · intro c hc
    have hcSL : IsCusp c 𝒮ℒ := by
      rwa [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    refine (OnePoint.IsZeroAt.smul_iff (c := c) (f := ⇑g) (k := k)
      (g := ModularForm.heckeDiagMatrix d)).mp ?_
    refine CuspFormClass.zero_at_cusps g ?_
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z]
    exact ModularCurve.isCusp_heckeDiagMatrix_smul hd0 hcSL

lemma raiseLevelHSlash_apply {M d : ℕ} [NeZero M]
    {H : Subgroup (ZMod M)ˣ} {H' : Subgroup (ZMod (M / d))ˣ} (hd : d ∣ M)
    (hcomp : UnitCompatible H H' (Nat.div_dvd_of_dvd hd)) (k : ℤ)
    (g : CuspForm (CohCarrier.GammaH (M / d) H') k) (τ : UpperHalfPlane) :
    raiseLevelHSlash hd hcomp k g τ =
      ((⇑g : UpperHalfPlane → ℂ) ∣[k] ModularForm.heckeDiagMatrix d) τ := rfl

lemma raiseLevelHSlash_add {M d : ℕ} [NeZero M]
    {H : Subgroup (ZMod M)ˣ} {H' : Subgroup (ZMod (M / d))ˣ} (hd : d ∣ M)
    (hcomp : UnitCompatible H H' (Nat.div_dvd_of_dvd hd)) (k : ℤ)
    (g₁ g₂ : CuspForm (CohCarrier.GammaH (M / d) H') k) :
    raiseLevelHSlash hd hcomp k (g₁ + g₂) =
      raiseLevelHSlash hd hcomp k g₁ + raiseLevelHSlash hd hcomp k g₂ := by
  apply CuspForm.ext
  intro τ
  simp only [raiseLevelHSlash_apply, FunLike.coe_add, Pi.add_apply,
    SlashAction.add_slash]

lemma raiseLevelHSlash_smul {M d : ℕ} [NeZero M]
    {H : Subgroup (ZMod M)ˣ} {H' : Subgroup (ZMod (M / d))ˣ} (hd : d ∣ M)
    (hcomp : UnitCompatible H H' (Nat.div_dvd_of_dvd hd)) (k : ℤ)
    (c : ℂ) (g : CuspForm (CohCarrier.GammaH (M / d) H') k) :
    raiseLevelHSlash hd hcomp k (c • g) =
      c • raiseLevelHSlash hd hcomp k g := by
  apply CuspForm.ext
  intro τ
  simp only [raiseLevelHSlash_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [ModularForm.smul_slash, ModularForm.σ_heckeDiagMatrix]
  rfl

/-- The degeneracy raising map `B_d : S_k(Γ_{H'}(M / d)) → S_k(Γ_H(M))`,
`(B_d g)(τ) = g(d τ)`. -/
def raiseLevel {M d : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    {H' : Subgroup (ZMod (M / d))ˣ} (hd : d ∣ M)
    (hcomp : UnitCompatible H H' (Nat.div_dvd_of_dvd hd)) (k : ℤ) :
    CuspForm (CohCarrier.GammaH (M / d) H') k →ₗ[ℂ]
      CuspForm (CohCarrier.GammaH M H) k where
  toFun g :=
    let hd0 : d ≠ 0 := by
      rintro rfl
      exact (NeZero.ne M) (Nat.eq_zero_of_zero_dvd hd)
    ((d : ℂ) ^ (k - 1))⁻¹ • raiseLevelHSlash hd hcomp k g
  map_add' g₁ g₂ := by
    apply CuspForm.ext
    intro τ
    show (((d : ℂ) ^ (k - 1))⁻¹ •
      raiseLevelHSlash hd hcomp k (g₁ + g₂)) τ = _
    rw [raiseLevelHSlash_add]
    simp [smul_add]
  map_smul' c g := by
    apply CuspForm.ext
    intro τ
    show (((d : ℂ) ^ (k - 1))⁻¹ •
      raiseLevelHSlash hd hcomp k (c • g)) τ = _
    rw [raiseLevelHSlash_smul]
    simp [smul_smul, mul_comm]

/-- The raising map `B_d` written with the subgroup `H' = H.map (unitsMap)`. -/
def raiseLevelMap (M d : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (hd : d ∣ M)
    (k : ℤ) :
    CuspForm (CohCarrier.GammaH (M / d)
      (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd)))) k →ₗ[ℂ]
      CuspForm (CohCarrier.GammaH M H) k :=
  raiseLevel hd (fun _ hu => Subgroup.mem_map_of_mem _ hu) k

/-- The function of `B_d g` is `g (d τ)`. -/
theorem raiseLevel_apply {M d : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    {H' : Subgroup (ZMod (M / d))ˣ} (hd : d ∣ M)
    (hcomp : UnitCompatible H H' (Nat.div_dvd_of_dvd hd)) (k : ℤ)
    (g : CuspForm (CohCarrier.GammaH (M / d) H') k) (τ : UpperHalfPlane) :
    raiseLevel hd hcomp k g τ =
      g (ModularForm.heckeDiagMatrix d • τ) := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact (NeZero.ne M) (Nat.eq_zero_of_zero_dvd hd)
  have hpk : ((d : ℂ) ^ (k - 1)) ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr hd0)
  change ((((d : ℂ) ^ (k - 1))⁻¹ •
      raiseLevelHSlash hd hcomp k g : CuspForm (CohCarrier.GammaH M H) k)) τ = _
  rw [show ((((d : ℂ) ^ (k - 1))⁻¹ •
      raiseLevelHSlash hd hcomp k g : CuspForm (CohCarrier.GammaH M H) k)) τ =
      ((d : ℂ) ^ (k - 1))⁻¹ * (raiseLevelHSlash hd hcomp k g τ) from rfl]
  rw [raiseLevelHSlash_apply, slash_heckeDiagMatrix_apply k hd0]
  field_simp [hpk]

/-- The `q`-expansion law of the raising map `B_d`. -/
theorem qCoeff_raiseLevel {M d : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    {H' : Subgroup (ZMod (M / d))ˣ} (hd : d ∣ M)
    (hcomp : UnitCompatible H H' (Nat.div_dvd_of_dvd hd)) (k : ℤ)
    (g : CuspForm (CohCarrier.GammaH (M / d) H') k) (n : ℕ) :
    ModularFormClass.qCoeff (raiseLevel hd hcomp k g) n =
      if d ∣ n then ModularFormClass.qCoeff g (n / d) else 0 := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact (NeZero.ne M) (Nat.eq_zero_of_zero_dvd hd)
  have hcoe : (⇑(raiseLevel hd hcomp k g) : UpperHalfPlane → ℂ) =
      fun τ => g (ModularForm.heckeDiagMatrix d • τ) :=
    funext (raiseLevel_apply hd hcomp k g)
  rw [hcoe]
  have hd0' : d ≠ 0 := hd0
  have hLpos : 0 < M / d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) hd)
      (Nat.pos_of_ne_zero hd0')
  have : NeZero (M / d) := ⟨hLpos.ne'⟩
  have hg : HasQCoeff (⇑g : UpperHalfPlane → ℂ) := fun τ =>
    ModularFormClass.hasSum_qCoeff g
      (one_mem_strictPeriods_GammaH_levelLowering (M / d) H') τ
  exact UpperHalfPlane.qCoeff_comp_heckeDiagMatrix_smul hg hd0 n

/-- The `Γ₁`-level raising map `B_d : S_k(Γ₁(M / d)) → S_k(Γ₁(M))`. -/
def raiseLevelGamma1 {M d : ℕ} [NeZero M] (hd : d ∣ M) (k : ℤ) :
    CuspForm (CongruenceSubgroup.Gamma1 (M / d)) k →ₗ[ℂ]
      CuspForm (CongruenceSubgroup.Gamma1 M) k where
  toFun g := by
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact (NeZero.ne M) (Nat.eq_zero_of_zero_dvd hd)
    have hdMN : d * (M / d) ∣ M := by
      refine ⟨1, ?_⟩
      rw [Nat.mul_div_cancel' hd, mul_one]
    exact CuspForm.DegeneracyGamma1.stretch hd0 hdMN g
  map_add' g₁ g₂ := by
    apply CuspForm.ext
    intro τ
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact (NeZero.ne M) (Nat.eq_zero_of_zero_dvd hd)
    have hdMN : d * (M / d) ∣ M := by
      refine ⟨1, ?_⟩
      rw [Nat.mul_div_cancel' hd, mul_one]
    simp [CuspForm.DegeneracyGamma1.stretch_apply]
  map_smul' c g := by
    apply CuspForm.ext
    intro τ
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact (NeZero.ne M) (Nat.eq_zero_of_zero_dvd hd)
    have hdMN : d * (M / d) ∣ M := by
      refine ⟨1, ?_⟩
      rw [Nat.mul_div_cancel' hd, mul_one]
    simp [CuspForm.DegeneracyGamma1.stretch_apply, smul_eq_mul]

/-- The function of `raiseLevelGamma1` is `g (d τ)`. -/
theorem raiseLevelGamma1_apply {M d : ℕ} [NeZero M] (hd : d ∣ M) (k : ℤ)
    (g : CuspForm (CongruenceSubgroup.Gamma1 (M / d)) k) (τ : UpperHalfPlane) :
    raiseLevelGamma1 (M := M) (d := d) hd k g τ =
      g (ModularForm.heckeDiagMatrix d • τ) := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact (NeZero.ne M) (Nat.eq_zero_of_zero_dvd hd)
  have hdMN : d * (M / d) ∣ M := by
    refine ⟨1, ?_⟩
    rw [Nat.mul_div_cancel' hd, mul_one]
  exact CuspForm.DegeneracyGamma1.stretch_apply hd0 hdMN g τ

/-- The `q`-expansion law of `raiseLevelGamma1`. -/
theorem qCoeff_raiseLevelGamma1 {M d : ℕ} [NeZero M] (hd : d ∣ M) (k : ℤ)
    (g : CuspForm (CongruenceSubgroup.Gamma1 (M / d)) k) (n : ℕ) :
    ModularFormClass.qCoeff (raiseLevelGamma1 (M := M) (d := d) hd k g) n =
      if d ∣ n then ModularFormClass.qCoeff g (n / d) else 0 := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact (NeZero.ne M) (Nat.eq_zero_of_zero_dvd hd)
  have hdMN : d * (M / d) ∣ M := by
    refine ⟨1, ?_⟩
    rw [Nat.mul_div_cancel' hd, mul_one]
  exact CuspForm.DegeneracyGamma1.qCoeff_stretch hd0 hdMN g n

/-! ## Level-inclusion (identity) degeneracy maps -/

/-- `Γ₁(N)` is contained in `Γ₁(M)` when `M ∣ N`. -/
private lemma Gamma1_le_of_dvd {M d : ℕ} (hd : d ∣ M) :
    CongruenceSubgroup.Gamma1 M ≤ CongruenceSubgroup.Gamma1 (M / d) := by
  intro γ hγ
  rw [CongruenceSubgroup.Gamma1_mem] at hγ ⊢
  obtain ⟨h00, h11, h10⟩ := hγ
  have h00' : ((γ 0 0 : ℤ) : ZMod (M / d)) = 1 := by
    have h := congrArg (ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (M / d))) h00
    rw [map_one] at h
    simpa only [ZMod.castHom_apply, ZMod.cast_intCast (Nat.div_dvd_of_dvd hd)] using h
  have h11' : ((γ 1 1 : ℤ) : ZMod (M / d)) = 1 := by
    have h := congrArg (ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (M / d))) h11
    rw [map_one] at h
    simpa only [ZMod.castHom_apply, ZMod.cast_intCast (Nat.div_dvd_of_dvd hd)] using h
  have h10' : ((γ 1 0 : ℤ) : ZMod (M / d)) = 0 := by
    have h := congrArg (ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (M / d))) h10
    rw [map_zero] at h
    simpa only [ZMod.castHom_apply, ZMod.cast_intCast (Nat.div_dvd_of_dvd hd)] using h
  exact ⟨h00', h11', h10'⟩

/-- The inclusion (identity) degeneracy map `S_k(Γ₁(M / d)) → S_k(Γ₁(M))`. -/
def includeLevelGamma1 {M d : ℕ} [NeZero M] (hd : d ∣ M) (k : ℤ) :
    CuspForm (CongruenceSubgroup.Gamma1 (M / d)) k →ₗ[ℂ]
      CuspForm (CongruenceSubgroup.Gamma1 M) k where
  toFun g :=
    { toFun := ⇑g
      slash_action_eq' := by
        intro γ hγ
        obtain ⟨γ0, hγ0, rfl⟩ := Subgroup.mem_map.mp hγ
        exact SlashInvariantFormClass.slash_action_eq g _
          (Subgroup.mem_map_of_mem _ (Gamma1_le_of_dvd hd hγ0))
      holo' := CuspFormClass.holo g
      zero_at_cusps' := by
        intro c hc
        have : NeZero (M / d) := by
          have hd0 : d ≠ 0 := by
            rintro rfl
            exact NeZero.ne M (Nat.eq_zero_of_zero_dvd hd)
          exact ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) hd)
            (Nat.pos_of_ne_zero hd0)).ne'⟩
        have hcSL : IsCusp c 𝒮ℒ :=
          (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
            (CongruenceSubgroup.Gamma1 M)).mp hc
        exact CuspFormClass.zero_at_cusps g
          ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
            (CongruenceSubgroup.Gamma1 (M / d))).mpr hcSL) }
  map_add' f g := DFunLike.coe_injective <| by
    change (⇑(f + g) : UpperHalfPlane → ℂ) = ⇑f + ⇑g
    rw [FunLike.coe_add]
  map_smul' c f := DFunLike.coe_injective <| by
    change (⇑(c • f) : UpperHalfPlane → ℂ) = c • ⇑f
    rw [FunLike.coe_smul]

/-- The `Γ₁`-level inclusion map has the same underlying function. -/
@[simp] theorem coe_includeLevelGamma1 {M d : ℕ} [NeZero M] (hd : d ∣ M) (k : ℤ)
    (g : CuspForm (CongruenceSubgroup.Gamma1 (M / d)) k) :
    (⇑(includeLevelGamma1 (M := M) (d := d) hd k g) : UpperHalfPlane → ℂ) = ⇑g :=
  rfl

/-- The inclusion map preserves `q`-coefficients. -/
theorem qCoeff_includeLevelGamma1 {M d : ℕ} [NeZero M] (hd : d ∣ M) (k : ℤ)
    (g : CuspForm (CongruenceSubgroup.Gamma1 (M / d)) k) (n : ℕ) :
    ModularFormClass.qCoeff (includeLevelGamma1 (M := M) (d := d) hd k g) n =
      ModularFormClass.qCoeff g n :=
  rfl

/-- The inclusion (identity) degeneracy map for compatible `Γ_H` subgroups. -/
def includeLevel {M d : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    {H' : Subgroup (ZMod (M / d))ˣ} (hd : d ∣ M)
    (hcomp : UnitCompatible H H' (Nat.div_dvd_of_dvd hd)) (k : ℤ) :
    CuspForm (CohCarrier.GammaH (M / d) H') k →ₗ[ℂ]
      CuspForm (CohCarrier.GammaH M H) k where
  toFun g :=
    { toFun := ⇑g
      slash_action_eq' := by
        intro γ hγ
        obtain ⟨γ0, hγ0, rfl⟩ := Subgroup.mem_map.mp hγ
        obtain ⟨hγ0M, hγH⟩ := CohCarrier.mem_GammaH_iff.mp hγ0
        have hγ0L : γ0 ∈ CongruenceSubgroup.Gamma0 (M / d) := by
          rw [CongruenceSubgroup.Gamma0_mem] at hγ0M ⊢
          have := congrArg (ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (M / d))) hγ0M
          simpa using this
        have hγ' : γ0 ∈ CohCarrier.GammaH (M / d) H' := by
          rw [CohCarrier.mem_GammaH_iff]
          refine ⟨hγ0L, ?_⟩
          have hunit : CohCarrier.gamma0Units (M / d) ⟨γ0, hγ0L⟩ =
              ZMod.unitsMap (Nat.div_dvd_of_dvd hd)
                (CohCarrier.gamma0Units M ⟨γ0, hγ0M⟩) := by
            apply Units.ext
            rw [CohCarrier.val_gamma0Units, ZMod.unitsMap_val, CohCarrier.val_gamma0Units]
            change ((γ0 1 1 : ℤ) : ZMod (M / d)) =
              ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (M / d))
                ((γ0 1 1 : ℤ) : ZMod M)
            simp
          rw [hunit]
          exact hcomp _ hγH
        exact SlashInvariantFormClass.slash_action_eq g _
          (Subgroup.mem_map_of_mem _ hγ')
      holo' := CuspFormClass.holo g
      zero_at_cusps' := by
        intro c hc
        have : NeZero (M / d) := by
          have hd0 : d ≠ 0 := by
            rintro rfl
            exact NeZero.ne M (Nat.eq_zero_of_zero_dvd hd)
          exact ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) hd)
            (Nat.pos_of_ne_zero hd0)).ne'⟩
        have hcSL : IsCusp c 𝒮ℒ :=
          (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
            (CohCarrier.GammaH M H)).mp hc
        exact CuspFormClass.zero_at_cusps g
          ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
            (CohCarrier.GammaH (M / d) H')).mpr hcSL) }
  map_add' f g := DFunLike.coe_injective <| by
    change (⇑(f + g) : UpperHalfPlane → ℂ) = ⇑f + ⇑g
    rw [FunLike.coe_add]
  map_smul' c f := DFunLike.coe_injective <| by
    change (⇑(c • f) : UpperHalfPlane → ℂ) = c • ⇑f
    rw [FunLike.coe_smul]

/-- The inclusion map for the projected subgroups `H.map (unitsMap)`. -/
def includeLevelMap (M d : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (hd : d ∣ M) (k : ℤ) :
    CuspForm (CohCarrier.GammaH (M / d)
      (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd)))) k →ₗ[ℂ]
      CuspForm (CohCarrier.GammaH M H) k :=
  includeLevel hd (fun _ hu => Subgroup.mem_map_of_mem _ hu) k

/-- The `Γ_H` inclusion map has the same underlying function. -/
@[simp] theorem coe_includeLevel {M d : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    {H' : Subgroup (ZMod (M / d))ˣ} (hd : d ∣ M)
    (hcomp : UnitCompatible H H' (Nat.div_dvd_of_dvd hd)) (k : ℤ)
    (g : CuspForm (CohCarrier.GammaH (M / d) H') k) :
    (⇑(includeLevel hd hcomp k g) : UpperHalfPlane → ℂ) = ⇑g :=
  rfl

/-- The `Γ_H` inclusion map preserves `q`-coefficients. -/
theorem qCoeff_includeLevel {M d : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    {H' : Subgroup (ZMod (M / d))ˣ} (hd : d ∣ M)
    (hcomp : UnitCompatible H H' (Nat.div_dvd_of_dvd hd)) (k : ℤ)
    (g : CuspForm (CohCarrier.GammaH (M / d) H') k) (n : ℕ) :
    ModularFormClass.qCoeff (includeLevel hd hcomp k g) n =
      ModularFormClass.qCoeff g n :=
  rfl

@[simp] theorem coe_includeLevelMap (M d : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (hd : d ∣ M) (k : ℤ)
    (g : CuspForm (CohCarrier.GammaH (M / d)
      (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd)))) k) :
    (⇑(includeLevelMap M d H hd k g) : UpperHalfPlane → ℂ) = ⇑g :=
  rfl

theorem qCoeff_includeLevelMap (M d : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (hd : d ∣ M) (k : ℤ)
    (g : CuspForm (CohCarrier.GammaH (M / d)
      (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd)))) k) (n : ℕ) :
    ModularFormClass.qCoeff (includeLevelMap M d H hd k g) n =
      ModularFormClass.qCoeff g n :=
  rfl

/-! ## `Γ₁`/`Γ_H` restriction helpers -/

/-- Restrict a `Γ_H(M)`-cusp form to a `Γ₁(M)`-cusp form (same function). -/
def restrictToGamma1 {M : ℕ} [NeZero M] {k : ℤ} (H : Subgroup (ZMod M)ˣ)
    (f : CuspForm (CohCarrier.GammaH M H) k) :
    CuspForm (CongruenceSubgroup.Gamma1 M) k where
  toFun := f
  slash_action_eq' := by
    intro γ hγ
    obtain ⟨γ0, hγ0, rfl⟩ := Subgroup.mem_map.mp hγ
    exact SlashInvariantFormClass.slash_action_eq f _
      (Subgroup.mem_map_of_mem _ (CohCarrier.Gamma1_le_GammaH M H hγ0))
  holo' := CuspFormClass.holo f
  zero_at_cusps' := by
    intro c hc
    have hcSL : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
        (CongruenceSubgroup.Gamma1 M)).mp hc
    exact CuspFormClass.zero_at_cusps f
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
        (CohCarrier.GammaH M H)).mpr hcSL)

/-- A `Γ₁(M)`-cusp form invariant under `Γ_H(M)` is a `Γ_H(M)`-cusp form. -/
def cuspFormGammaHOfInvariant {M : ℕ} [NeZero M] {k : ℤ}
    (H : Subgroup (ZMod M)ˣ) (g : CuspForm (CongruenceSubgroup.Gamma1 M) k)
    (hg : ∀ γ : SL(2, ℤ), γ ∈ CohCarrier.GammaH M H →
      (⇑g : UpperHalfPlane → ℂ) ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ γ :
        GL (Fin 2) ℝ) = ⇑g) :
    CuspForm (CohCarrier.GammaH M H) k where
  toFun := g
  slash_action_eq' := by
    intro γ hγ
    obtain ⟨γ0, hγ0, rfl⟩ := Subgroup.mem_map.mp hγ
    exact hg γ0 hγ0
  holo' := CuspFormClass.holo g
  zero_at_cusps' := by
    intro c hc
    have hcSL : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
        (CohCarrier.GammaH M H)).mp hc
    exact CuspFormClass.zero_at_cusps g
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
        (CongruenceSubgroup.Gamma1 M)).mpr hcSL)

/-- A `Γ₁(M)`-cusp form whose function is invariant under `Γ₁(L)` is a
`Γ₁(L)`-cusp form. -/
def cuspFormGamma1OfInvariant {L M : ℕ} [NeZero L] [NeZero M] {k : ℤ}
    (f : CuspForm (CongruenceSubgroup.Gamma1 M) k)
    (hf : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma1 L →
      (⇑f : UpperHalfPlane → ℂ) ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ γ :
        GL (Fin 2) ℝ) = ⇑f) :
    CuspForm (CongruenceSubgroup.Gamma1 L) k where
  toFun := f
  slash_action_eq' := by
    intro γ hγ
    obtain ⟨γ0, hγ0, rfl⟩ := Subgroup.mem_map.mp hγ
    exact hf γ0 hγ0
  holo' := CuspFormClass.holo f
  zero_at_cusps' := by
    intro c hc
    have hcSL : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
        (CongruenceSubgroup.Gamma1 L)).mp hc
    exact CuspFormClass.zero_at_cusps f
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
        (CongruenceSubgroup.Gamma1 M)).mpr hcSL)

/-! ## Diamond operators on `Γ₁` -/

/-- The diamond action by a unit `u` on `Γ₁(M)`-forms, using the chosen lift
`gammaLift M u`. -/
def diamondUnit (M : ℕ) [NeZero M] (k : ℤ) (u : (ZMod M)ˣ) :
    CuspForm (CongruenceSubgroup.Gamma1 M) k →ₗ[ℂ]
      CuspForm (CongruenceSubgroup.Gamma1 M) k :=
  ModularForm.Level.slashLinOfMemGamma0 M k
    (γ := (CohCarrier.gammaLift M u : SL(2, ℤ))) (CohCarrier.gammaLift M u).2

/-- The function of `diamondUnit` is the slash by the chosen lift. -/
theorem coe_diamondUnit_apply (M : ℕ) [NeZero M] (k : ℤ) (u : (ZMod M)ˣ)
    (f : CuspForm (CongruenceSubgroup.Gamma1 M) k) :
    (⇑(diamondUnit M k u f) : UpperHalfPlane → ℂ) =
      (⇑f : UpperHalfPlane → ℂ) ∣[k]
        (Matrix.SpecialLinearGroup.mapGL ℝ
          (CohCarrier.gammaLift M u : SL(2, ℤ)) : GL (Fin 2) ℝ) := rfl

/-- The diamond operators multiply. -/
theorem diamondUnit_mul (M : ℕ) [NeZero M] (k : ℤ) (u v : (ZMod M)ˣ) :
    diamondUnit M k (u * v) = (diamondUnit M k u).comp (diamondUnit M k v) := by
  apply LinearMap.ext
  intro f
  apply CuspForm.ext
  intro τ
  rw [LinearMap.comp_apply]
  rw [coe_diamondUnit_apply M k (u * v) f,
    coe_diamondUnit_apply M k u (diamondUnit M k v f),
    coe_diamondUnit_apply M k v f]
  have hfinv : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma1 M →
      (⇑f : UpperHalfPlane → ℂ) ∣[k]
        (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) = ⇑f :=
    fun γ hγ => SlashInvariantFormClass.slash_action_eq f _
      (Subgroup.mem_map_of_mem _ hγ)
  have hfH : ∀ γ ∈ (CohCarrier.GammaH M ⊥ : Subgroup (GL (Fin 2) ℝ)),
      (⇑f : UpperHalfPlane → ℂ) ∣[k] γ = ⇑f := by
    intro γ hγ
    have hγ' : γ ∈ (CongruenceSubgroup.Gamma1 M : Subgroup (GL (Fin 2) ℝ)) := by
      rwa [CohCarrier.GammaH_bot M] at hγ
    exact SlashInvariantFormClass.slash_action_eq f γ hγ'
  let ρ : CongruenceSubgroup.Gamma0 M := CohCarrier.gammaLift M (u * v)
  let σ : CongruenceSubgroup.Gamma0 M :=
    CohCarrier.gammaLift M v * CohCarrier.gammaLift M u
  have hunits : CohCarrier.gamma0Units M ρ = CohCarrier.gamma0Units M σ := by
    simp only [ρ, σ, map_mul, CohCarrier.gamma0Units_gammaLift]
    exact mul_comm u v
  have hslash := CohCarrier.slash_mapGL_eq_of_gamma0Units_eq (k := k) (H := ⊥)
    hfH ρ σ hunits 1
  -- `hslash` is the equality of the two slashes (after stripping the trailing `* 1`).
  have hfun : ((⇑f : UpperHalfPlane → ℂ) ∣[k]
        (Matrix.SpecialLinearGroup.mapGL ℝ (ρ : SL(2, ℤ)) : GL (Fin 2) ℝ)) =
      ((⇑f : UpperHalfPlane → ℂ) ∣[k]
        (Matrix.SpecialLinearGroup.mapGL ℝ (σ : SL(2, ℤ)) : GL (Fin 2) ℝ)) := by
    simpa using hslash
  have hσ : (Matrix.SpecialLinearGroup.mapGL ℝ (σ : SL(2, ℤ)) : GL (Fin 2) ℝ) =
      (Matrix.SpecialLinearGroup.mapGL ℝ
          (CohCarrier.gammaLift M v : SL(2, ℤ)) : GL (Fin 2) ℝ) *
        (Matrix.SpecialLinearGroup.mapGL ℝ
          (CohCarrier.gammaLift M u : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
    simp [σ, map_mul]
  -- Rewrite the iterated slash on the right as a single slash by `σ`, then use
  -- `hfun` to identify it with the slash by `ρ = gammaLift (u * v)`.
  rw [← SlashAction.slash_mul, ← hσ]
  exact congrFun hfun τ

/-! ## One-prime descent -/

/-- The `slash`-stabilizer of a function as a subgroup of `SL(2, ℤ)`. -/
private def slashStabilizer (k : ℤ) (f : UpperHalfPlane → ℂ) : Subgroup SL(2, ℤ) where
  carrier := {γ | (f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ)) = f}
  one_mem' := by
    change f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ (1 : SL(2, ℤ)) : GL (Fin 2) ℝ) = f
    rw [map_one, SlashAction.slash_one]
  mul_mem' := by
    intro a b ha hb
    change f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ (a * b) : GL (Fin 2) ℝ) = f
    rw [map_mul, SlashAction.slash_mul, ha, hb]
  inv_mem' := by
    intro a ha
    have hinv : (f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ a : GL (Fin 2) ℝ)) ∣[k]
        (Matrix.SpecialLinearGroup.mapGL ℝ a⁻¹ : GL (Fin 2) ℝ) =
        f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ a⁻¹ : GL (Fin 2) ℝ) := by rw [ha]
    have hcancel : (f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ a : GL (Fin 2) ℝ)) ∣[k]
        (Matrix.SpecialLinearGroup.mapGL ℝ a⁻¹ : GL (Fin 2) ℝ) = f := by
      rw [← SlashAction.slash_mul, ← map_mul, mul_inv_cancel, map_one,
        SlashAction.slash_one]
    rw [hcancel] at hinv
    exact hinv.symm

private lemma mem_slashStabilizer_iff (k : ℤ) (f : UpperHalfPlane → ℂ) (γ : SL(2, ℤ)) :
    γ ∈ slashStabilizer k f ↔
      (f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ)) = f := Iff.rfl

private lemma lowGL_mul_lowU (M p L : ℕ) (hp : p ≠ 0) (hM : p * L = M) :
    CuspForm.SupportVanishing.lowGL p hp *
        (Matrix.SpecialLinearGroup.mapGL ℝ
          (AtkinLehnerMain.lowU (L : ℤ)) : GL (Fin 2) ℝ) =
      (Matrix.SpecialLinearGroup.mapGL ℝ
          (AtkinLehnerMain.lowU (M : ℤ)) : GL (Fin 2) ℝ) *
        CuspForm.SupportVanishing.lowGL p hp := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, CuspForm.SupportVanishing.val_lowGL,
    AtkinLehnerMain.val_mapGL_eq, AtkinLehnerMain.val_mapGL_eq]
  have hM' : (M : ℝ) = (p : ℝ) * (L : ℝ) := by exact_mod_cast hM.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, AtkinLehnerMain.lowU_apply, hM']

private lemma lowU_mem_Gamma1 (M : ℕ) :
    AtkinLehnerMain.lowU (M : ℤ) ∈ CongruenceSubgroup.Gamma1 M := by
  rw [CongruenceSubgroup.Gamma1_mem]
  simp [AtkinLehnerMain.lowU_apply]

/-- The one-prime Atkin--Lehner descent lemma.  A `Γ₁(M)`-form of weight two
whose coefficients vanish away from the multiples of a prime `p ∣ M` is the
`B_p`-lift of a `Γ₁(M / p)`-form `g(τ) = f(τ / p)`. -/
theorem exists_eq_raiseLevel_prime_of_qCoeff_eq_zero
    {M p : ℕ} [NeZero M] (hp : p.Prime) (hpM : p ∣ M)
    (f : CuspForm (CongruenceSubgroup.Gamma1 M) 2)
    (hf : ∀ n : ℕ, ¬ p ∣ n → ModularFormClass.qCoeff f n = 0) :
    ∃ g : CuspForm (CongruenceSubgroup.Gamma1 (M / p)) 2,
      (∀ τ : UpperHalfPlane, g τ =
        f (divUpperHalfPlane p hp.ne_zero τ)) ∧
      (∀ n : ℕ, ModularFormClass.qCoeff g n =
        ModularFormClass.qCoeff f (p * n)) ∧
      raiseLevelGamma1 (M := M) (d := p) (k := 2) hpM g = f := by
  classical
  have hp0 : p ≠ 0 := hp.ne_zero
  let L : ℕ := M / p
  have hL0 : L ≠ 0 := by
    have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    exact (Nat.div_pos (Nat.le_of_dvd hMpos hpM) hp.pos).ne'
  have : NeZero L := ⟨hL0⟩
  -- The stretched form `h = f ∣[(2 : ℤ)] lowGL p`, whose translate by `diag p` is `f`.
  let h : CuspForm (CongruenceSubgroup.Gamma1 M) 2 :=
    CuspForm.SupportVanishing.lowForm (N := M) hp f hf
  have hcoe : (⇑h : UpperHalfPlane → ℂ) =
      (⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] CuspForm.SupportVanishing.lowGL p hp0 :=
    CuspForm.SupportVanishing.coe_lowForm (N := M) hp f hf
  have hdiag : (⇑h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
      ModularForm.heckeDiagMatrix p = (⇑f : UpperHalfPlane → ℂ) := by
    rw [hcoe, CuspForm.SupportVanishing.slash_lowGL_slash_heckeDiagMatrix hp0]
    simp
  -- `h` is invariant under the lower unipotent `lowU L`.
  have hbeta : (⇑h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
      (Matrix.SpecialLinearGroup.mapGL ℝ
        (AtkinLehnerMain.lowU (L : ℤ)) : GL (Fin 2) ℝ) = (⇑h : UpperHalfPlane → ℂ) := by
    have hML : p * L = M := (Nat.mul_div_cancel' hpM).symm.trans (by rw [mul_comm]) |>.symm
    have hML' : p * L = M := by
      simpa [L, mul_comm] using (Nat.mul_div_cancel' hpM)
    rw [hcoe, ← SlashAction.slash_mul,
      lowGL_mul_lowU M p L hp0 hML', SlashAction.slash_mul]
    have hlowUM : (Matrix.SpecialLinearGroup.mapGL ℝ
        (AtkinLehnerMain.lowU (M : ℤ)) : GL (Fin 2) ℝ) ∈
        (Γ₁ℝ M) :=
      Subgroup.mem_map_of_mem _ (lowU_mem_Gamma1 M)
    rw [SlashInvariantFormClass.slash_action_eq f _ hlowUM]
  -- The stabilizer of `h` contains `Γ(M/p)`.
  let S := slashStabilizer 2 (⇑h : UpperHalfPlane → ℂ)
  have hΓ1M : CongruenceSubgroup.Gamma1 M ≤ S := by
    intro γ hγ
    change (⇑h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
      (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) = (⇑h : UpperHalfPlane → ℂ)
    exact SlashInvariantFormClass.slash_action_eq h _
      (Subgroup.mem_map_of_mem _ hγ)
  have hβS : AtkinLehnerMain.lowU (L : ℤ) ∈ S := by
    change (⇑h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
      (Matrix.SpecialLinearGroup.mapGL ℝ (AtkinLehnerMain.lowU (L : ℤ)) : GL (Fin 2) ℝ) =
        (⇑h : UpperHalfPlane → ℂ)
    exact hbeta
  have hΓL : CongruenceSubgroup.Gamma L ≤ S := by
    refine (CongruenceSubgroup.Gamma_div_le_gamma1_inf_Gamma_sup_zpowers M p hp hpM).trans ?_
    refine sup_le (inf_le_left.trans hΓ1M) ?_
    rw [Subgroup.zpowers_le]
    simpa [AtkinLehnerMain.lowU, L] using hβS
  -- Combine with the translation `T` to get `Γ₁(M/p)`-invariance.
  have hslashL : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma1 L →
      (⇑h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) = (⇑h : UpperHalfPlane → ℂ) := by
    intro m hm
    have hT : ModularGroup.T ^ (m 0 1) ∈ S := by
      exact hΓ1M (Gamma1Group.T_zpow_mem_Gamma1 M (m 0 1))
    have hK : ModularGroup.T ^ (-(m 0 1)) * m ∈ S :=
      hΓL (Gamma1Group.T_zpow_neg_mul_mem_Gamma hm)
    have hprod : ModularGroup.T ^ (m 0 1) * (ModularGroup.T ^ (-(m 0 1)) * m) = m := by
      rw [← mul_assoc, ← _root_.zpow_add, add_neg_cancel, zpow_zero, one_mul]
    have hmS : m ∈ S := by
      rw [← hprod]
      exact S.mul_mem hT hK
    exact hmS
  -- Scale `h` by `p` to obtain `g₀(τ) = f(τ / p)` as a `Γ₁(M)`-form.
  let g₀ : CuspForm (CongruenceSubgroup.Gamma1 M) 2 := (p : ℂ) • h
  have hg₀slash : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma1 L →
      (⇑g₀ : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) = (⇑g₀ : UpperHalfPlane → ℂ) := by
    intro γ hγ
    have hscal : (⇑g₀ : UpperHalfPlane → ℂ) =
        (p : ℂ) • (⇑h : UpperHalfPlane → ℂ) := by
      simp [g₀, FunLike.coe_smul]
    rw [hscal, ModularForm.smul_slash]
    have hσ : UpperHalfPlane.σ
        (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) (p : ℂ) = (p : ℂ) := by
      rw [UpperHalfPlane.σ, ite_eq_left (by simp)]
      rfl
    rw [hσ, hslashL γ hγ]
  let g : CuspForm (CongruenceSubgroup.Gamma1 L) 2 :=
    cuspFormGamma1OfInvariant g₀ hg₀slash
  have hgcoe : (⇑g : UpperHalfPlane → ℂ) = (⇑g₀ : UpperHalfPlane → ℂ) := rfl
  have hgq : ∀ n : ℕ, ModularFormClass.qCoeff g n =
      ModularFormClass.qCoeff f (p * n) := by
    intro n
    have hΓM : (1 : ℝ) ∈ (Γ₁ℝ M).strictPeriods :=
      one_mem_strictPeriods_Gamma1_levelLowering M
    have hQg0 : (⇑g₀ : UpperHalfPlane → ℂ) = (p : ℂ) • (⇑h : UpperHalfPlane → ℂ) := by
      simp [g₀, FunLike.coe_smul]
    have hq1 : ModularFormClass.qCoeff g n =
        ModularFormClass.qCoeff ((p : ℂ) • (⇑h : UpperHalfPlane → ℂ)) n := by
      rw [hgcoe, hQg0]
    rw [hq1, ModularFormClass.qCoeff_const_smul' hΓM h (p : ℂ) n]
    have hfq : ModularFormClass.qCoeff ((⇑h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        ModularForm.heckeDiagMatrix p) (p * n) =
        ModularFormClass.qCoeff f (p * n) := by rw [hdiag]
    have hQh : HasQCoeff (⇑h : UpperHalfPlane → ℂ) := fun τ =>
      ModularFormClass.hasSum_qCoeff h hΓM τ
    have hslashq := qCoeff_slash_heckeDiagMatrix (k := (2 : ℤ)) hp0 hQh (p * n)
    have hpdvd : p ∣ p * n := dvd_mul_right p n
    rw [ite_eq_left hpdvd, Nat.mul_div_cancel_left n hp.pos] at hslashq
    simp only [show (2 : ℤ) - 1 = 1 by norm_num, zpow_one] at hslashq
    -- hslashq relates `qCoeff (h|diag p) (p*n)` to `p * qCoeff h n`.
    rw [← hfq, hslashq]
  have hraise : raiseLevelGamma1 (M := M) (d := p) (k := 2) hpM g = f := by
    apply ModularFormClass.eq_of_forall_qCoeff_eq
      (one_mem_strictPeriods_Gamma1_levelLowering M)
    intro n
    rw [qCoeff_raiseLevelGamma1 hpM 2 g n]
    by_cases hpn : p ∣ n
    · rw [ite_eq_left hpn, hgq (n / p), Nat.mul_div_cancel' hpn]
    · rw [ite_eq_right hpn, hf n hpn]
  refine ⟨g, ?_, hgq, hraise⟩
  intro τ
  -- Evaluate `raiseLevelGamma1 g = f` at `diag(1, p) • τ`.
  have hfun := congrFun (congrArg (fun F : CuspForm (CongruenceSubgroup.Gamma1 M) 2 =>
    (⇑F : UpperHalfPlane → ℂ)) hraise) (divUpperHalfPlane p hp0 τ)
  rw [raiseLevelGamma1_apply hpM 2 g (divUpperHalfPlane p hp0 τ),
    heckeDiagMatrix_smul_divUpperHalfPlane hp0 τ] at hfun
  exact hfun

/-! ## Oldform spaces and multi-prime decomposition -/

/-- The weight-two oldform space for `Γ₁(M)`: the span of the images of both
degeneracy maps (`V_d` = `raiseLevelGamma1` and the level inclusion) from all
proper divisor levels `d ∣ M`, `d > 1`. -/
def oldformSpaceGamma1 (M : ℕ) [NeZero M] :
    Submodule ℂ (CuspForm (CongruenceSubgroup.Gamma1 M) 2) :=
  Submodule.span ℂ {v | ∃ (d : ℕ) (hd : d ∣ M), d ≠ 1 ∧
    ((∃ g : CuspForm (CongruenceSubgroup.Gamma1 (M / d)) 2,
        v = raiseLevelGamma1 (M := M) (d := d) (k := 2) hd g) ∨
      (∃ g : CuspForm (CongruenceSubgroup.Gamma1 (M / d)) 2,
        v = includeLevelGamma1 (M := M) (d := d) (k := 2) hd g))}

/-- The weight-two oldform space for `Γ_H(M)`: the span of the images of both
degeneracy maps (`V_d` = `raiseLevelMap` and the level inclusion) from the
projected unit groups at proper divisor levels.  In particular it includes the
`d = 1`/inclusion component of lower-level forms viewed at level `M`. -/
def oldformSpaceGammaH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    Submodule ℂ (CuspForm (CohCarrier.GammaH M H) 2) :=
  Submodule.span ℂ {v | ∃ (d : ℕ) (hd : d ∣ M), d ≠ 1 ∧
    ((∃ g : CuspForm (CohCarrier.GammaH (M / d)
        (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd)))) 2,
        v = raiseLevelMap M d H hd 2 g) ∨
      (∃ g : CuspForm (CohCarrier.GammaH (M / d)
        (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd)))) 2,
        v = includeLevelMap M d H hd 2 g))}

private lemma qCoeff_add_Gamma1 {M : ℕ} [NeZero M]
    (f g : CuspForm (CongruenceSubgroup.Gamma1 M) 2) (n : ℕ) :
    ModularFormClass.qCoeff (⇑(f + g) : UpperHalfPlane → ℂ) n =
      ModularFormClass.qCoeff (⇑f) n + ModularFormClass.qCoeff (⇑g) n := by
  simpa [FunLike.coe_add] using
    ModularFormClass.qCoeff_add' (one_mem_strictPeriods_Gamma1_levelLowering M) f g n

private lemma qCoeff_sum_Gamma1 {M : ℕ} [NeZero M] {ι : Type*} (s : Finset ι)
    (F : ι → CuspForm (CongruenceSubgroup.Gamma1 M) 2) (n : ℕ) :
    ModularFormClass.qCoeff (⇑(∑ i ∈ s, F i) : UpperHalfPlane → ℂ) n =
      ∑ i ∈ s, ModularFormClass.qCoeff (F i) n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [ModularFormClass.qCoeff, UpperHalfPlane.qExpansion_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, qCoeff_add_Gamma1, ih, Finset.sum_insert ha]

private theorem exists_sum_raiseLevelGamma1_eq
    {M : ℕ} [NeZero M] (f : CuspForm (CongruenceSubgroup.Gamma1 M) 2)
    (hf : ∀ n : ℕ, Nat.Coprime n M → ModularFormClass.qCoeff f n = 0) :
    ∃ g : (p : ℕ) → CuspForm (CongruenceSubgroup.Gamma1 (M / p)) 2,
      f = ∑ p ∈ M.primeFactors,
        if hp : p ∈ M.primeFactors then
          raiseLevelGamma1 (M := M) (d := p) (k := 2)
            (Nat.dvd_of_mem_primeFactors hp) (g p)
        else 0 := by
  classical
  obtain ⟨g, hg⟩ :=
    CuspForm.exists_qCoeff_eq_sum_primeFactors_of_forall_coprime_qCoeff_eq_zero
      M 2 M (NeZero.ne M) f hf
  refine ⟨g, ?_⟩
  apply ModularFormClass.eq_of_forall_qCoeff_eq
    (one_mem_strictPeriods_Gamma1_levelLowering M)
  intro n
  rw [hg n, qCoeff_sum_Gamma1 M.primeFactors _ n]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [dite_eq_left hp, qCoeff_raiseLevelGamma1 (Nat.dvd_of_mem_primeFactors hp) 2 (g p) n]

/-- **Multi-prime Atkin--Lehner--Li lemma for `Γ₁`**: a weight-two `Γ₁(M)`
cusp form with vanishing coefficients at all indices coprime to `M` is a sum
of prime-level raising maps from the levels `Γ₁(M / p)`. -/
theorem atkinLehner_oldform_of_qCoeff_coprime_eq_zero
    {M : ℕ} [NeZero M] (f : CuspForm (CongruenceSubgroup.Gamma1 M) 2)
    (hf : ∀ n : ℕ, Nat.Coprime n M → ModularFormClass.qCoeff f n = 0) :
    f ∈ oldformSpaceGamma1 M := by
  classical
  obtain ⟨g, hsum⟩ := exists_sum_raiseLevelGamma1_eq f hf
  rw [hsum]
  refine Submodule.sum_mem _ fun p hp => ?_
  rw [dite_eq_left hp]
  refine Submodule.subset_span ⟨p, Nat.dvd_of_mem_primeFactors hp,
    (Nat.prime_of_mem_primeFactors hp).ne_one, Or.inl ⟨g p, rfl⟩⟩

private lemma coe_raiseLevelGamma1 {M d : ℕ} [NeZero M] (hd : d ∣ M) (k : ℤ)
    (g : CuspForm (CongruenceSubgroup.Gamma1 (M / d)) k) :
    (⇑(raiseLevelGamma1 (M := M) (d := d) hd k g) : UpperHalfPlane → ℂ) =
      ((d : ℂ) ^ (k - 1))⁻¹ •
        ((⇑g : UpperHalfPlane → ℂ) ∣[k] ModularForm.heckeDiagMatrix d) := by
  rfl

private lemma raiseLevelMap_apply {M d : ℕ} [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (hd : d ∣ M) (k : ℤ)
    (g : CuspForm (CohCarrier.GammaH (M / d)
      (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd)))) k) (τ : UpperHalfPlane) :
    raiseLevelMap M d H hd k g τ = g (ModularForm.heckeDiagMatrix d • τ) :=
  raiseLevel_apply hd (fun _ hu => Subgroup.mem_map_of_mem _ hu) k g τ

private lemma diamondUnit_fixed_of_mem {M : ℕ} [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (f : CuspForm (CohCarrier.GammaH M H) 2)
    (u : (ZMod M)ˣ) (hu : u ∈ H) :
    diamondUnit M 2 u (restrictToGamma1 H f) = restrictToGamma1 H f := by
  apply CuspForm.ext
  intro τ
  rw [coe_diamondUnit_apply]
  have hmem : (CohCarrier.gammaLift M u : SL(2, ℤ)) ∈ CohCarrier.GammaH M H := by
    rw [CohCarrier.mem_GammaH_iff]
    refine ⟨(CohCarrier.gammaLift M u).2, ?_⟩
    rw [CohCarrier.gamma0Units_gammaLift]
    exact hu
  have hfix := SlashInvariantFormClass.slash_action_eq f _
    (Subgroup.mem_map_of_mem _ hmem)
  exact congrFun hfix τ

private lemma diamondUnit_eq_of_gammaH_mem {L : ℕ} [NeZero L]
    (H' : Subgroup (ZMod L)ˣ) (h : CuspForm (CongruenceSubgroup.Gamma1 L) 2)
    (hinv : ∀ w : (ZMod L)ˣ, w ∈ H' → diamondUnit L 2 w h = h)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CohCarrier.GammaH L H') :
    (⇑h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
      (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) = ⇑h := by
  obtain ⟨hγ0, hγH⟩ := CohCarrier.mem_GammaH_iff.mp hγ
  let σ : CongruenceSubgroup.Gamma0 L := ⟨γ, hγ0⟩
  let w : (ZMod L)ˣ := CohCarrier.gamma0Units L σ
  have hw : w ∈ H' := by
    simpa [w, σ] using hγH
  have hslash := hinv w hw
  -- Unfold `diamondUnit` to get invariance under slash by `gammaLift L w`.
  let ρ : CongruenceSubgroup.Gamma0 L := CohCarrier.gammaLift L w
  have hrho : (⇑h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
      (Matrix.SpecialLinearGroup.mapGL ℝ (ρ : SL(2, ℤ)) : GL (Fin 2) ℝ) = ⇑h := by
    have hw' : (⇑(diamondUnit L 2 w h) : UpperHalfPlane → ℂ) = ⇑h := by rw [hslash]
    rw [coe_diamondUnit_apply] at hw'
    simpa [w, ρ] using hw'
  have hfinv : ∀ δ : SL(2, ℤ), δ ∈ CongruenceSubgroup.Gamma1 L →
      (⇑h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        (Matrix.SpecialLinearGroup.mapGL ℝ δ : GL (Fin 2) ℝ) = ⇑h :=
    fun δ hδ => SlashInvariantFormClass.slash_action_eq h _
      (Subgroup.mem_map_of_mem _ hδ)
  have hmem : γ * ((CohCarrier.gammaLift L w : SL(2, ℤ))⁻¹) ∈
      CongruenceSubgroup.Gamma1 L := by
    have h := CohCarrier.mul_inv_mem_GammaH_of_gamma0Units_eq (H := ⊥)
      (CohCarrier.gammaLift L w) σ (by
        apply Units.ext
        simp [CohCarrier.val_gamma0Units, w, σ, CohCarrier.gamma0Units_gammaLift])
    have h2 := inv_mem h
    rw [CohCarrier.GammaH_bot L] at h2
    have heq : ((CohCarrier.gammaLift L w : CongruenceSubgroup.Gamma0 L) *
          (σ : SL(2, ℤ))⁻¹)⁻¹ =
        γ * ((CohCarrier.gammaLift L w : CongruenceSubgroup.Gamma0 L) : SL(2, ℤ))⁻¹ := by
      rw [_root_.mul_inv_rev, inv_inv]
    rw [heq] at h2
    exact h2
  have hprod : γ = (γ * (ρ : SL(2, ℤ))⁻¹) * (ρ : SL(2, ℤ)) := by group
  rw [hprod, map_mul, SlashAction.slash_mul, hfinv _ hmem, hrho]

private lemma raiseLevelGamma1_diamond {M p : ℕ} [NeZero M] [NeZero (M / p)]
    (hp : p.Prime) (hpM : p ∣ M)
    (u : (ZMod M)ˣ) (g : CuspForm (CongruenceSubgroup.Gamma1 (M / p)) 2) :
    diamondUnit M 2 u (raiseLevelGamma1 (M := M) (d := p) (k := 2) hpM g) =
      raiseLevelGamma1 (M := M) (d := p) (k := 2) hpM
        (diamondUnit (M / p) 2 (ZMod.unitsMap (Nat.div_dvd_of_dvd hpM) u) g) := by
  classical
  have hp0 : p ≠ 0 := hp.ne_zero
  let L : ℕ := M / p
  have hL0 : L ≠ 0 := by
    have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    exact (Nat.div_pos (Nat.le_of_dvd hMpos hpM) hp.pos).ne'
  have hd0 : p ≠ 0 := hp0
  have hdMN : p * L ∣ M := by
    refine ⟨1, ?_⟩
    rw [show p * L = M by simpa [L, mul_comm] using (Nat.mul_div_cancel' hpM),
      mul_one]
  -- The cocycle relating the chosen lifts at levels `M` and `L`.
  obtain ⟨γ', hγ'0, hconj, h00, h11, -⟩ :=
    CuspForm.DegeneracyGamma1.exists_cocycle (M := L) (N := M) hd0 hdMN
      (CohCarrier.gammaLift M u).2
  have hred : CohCarrier.gamma0Units L ⟨γ', hγ'0⟩ =
      ZMod.unitsMap (Nat.div_dvd_of_dvd hpM)
        (CohCarrier.gamma0Units M (CohCarrier.gammaLift M u)) := by
    apply Units.ext
    rw [CohCarrier.val_gamma0Units, ZMod.unitsMap_val, CohCarrier.val_gamma0Units]
    change (((γ' 1 1 : ℤ) : ZMod L)) =
      ZMod.castHom (Nat.div_dvd_of_dvd hpM) (ZMod L)
        (((CohCarrier.gammaLift M u : SL(2, ℤ)) 1 1 : ℤ) : ZMod M)
    rw [h11]
    simp
  have hγ'unit : CohCarrier.gamma0Units L ⟨γ', hγ'0⟩ =
      ZMod.unitsMap (Nat.div_dvd_of_dvd hpM) u := by
    rw [hred, CohCarrier.gamma0Units_gammaLift]
  -- Equality of the two source slashes on the `Γ₁(L)`-form `g`.
  have hslash_eq : ((⇑g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        (Matrix.SpecialLinearGroup.mapGL ℝ γ' : GL (Fin 2) ℝ)) =
      ((⇑g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        (Matrix.SpecialLinearGroup.mapGL ℝ
          (CohCarrier.gammaLift L (ZMod.unitsMap (Nat.div_dvd_of_dvd hpM) u) :
            SL(2, ℤ)) : GL (Fin 2) ℝ)) := by
    have hgH : ∀ γ ∈ (CohCarrier.GammaH L ⊥ : Subgroup (GL (Fin 2) ℝ)),
        (⇑g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] γ = ⇑g := by
      intro γ hγ
      have hγ' : γ ∈ (CongruenceSubgroup.Gamma1 L : Subgroup (GL (Fin 2) ℝ)) := by
        rwa [CohCarrier.GammaH_bot L] at hγ
      exact SlashInvariantFormClass.slash_action_eq g γ hγ'
    have h := CohCarrier.slash_mapGL_eq_of_gamma0Units_eq (k := (2 : ℤ)) (H := ⊥) hgH
      ⟨γ', hγ'0⟩ (CohCarrier.gammaLift L (ZMod.unitsMap (Nat.div_dvd_of_dvd hpM) u))
      (by
        rw [hγ'unit, CohCarrier.gamma0Units_gammaLift])
      1
    simpa using h
  let γu : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ
    (CohCarrier.gammaLift M u : SL(2, ℤ))
  let v : (ZMod L)ˣ := ZMod.unitsMap (Nat.div_dvd_of_dvd hpM) u
  let γv : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ
    (CohCarrier.gammaLift L v : SL(2, ℤ))
  have hDmul : ModularForm.heckeDiagMatrix p * γu =
      (Matrix.SpecialLinearGroup.mapGL ℝ γ' : GL (Fin 2) ℝ) *
        ModularForm.heckeDiagMatrix p := by
    simpa [γu] using CuspForm.DegeneracyGamma1.heckeDiagMatrix_mul_eq hd0 hconj
  have hσu : UpperHalfPlane.σ γu (p : ℂ)⁻¹ = (p : ℂ)⁻¹ := by
    rw [UpperHalfPlane.σ, ite_eq_left (by simp [γu])]
    rfl
  have hLfun : (⇑(diamondUnit M 2 u (raiseLevelGamma1 (M := M) (d := p) (k := 2) hpM g)) :
        UpperHalfPlane → ℂ) =
      (p : ℂ)⁻¹ • (((⇑g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        ModularForm.heckeDiagMatrix p) ∣[(2 : ℤ)] γu) := by
    rw [coe_diamondUnit_apply, coe_raiseLevelGamma1]
    norm_num
    rw [ModularForm.smul_slash, hσu]
  have hRfun : (⇑(raiseLevelGamma1 (M := M) (d := p) (k := 2) hpM
        (diamondUnit L 2 v g)) : UpperHalfPlane → ℂ) =
      (p : ℂ)⁻¹ • (((⇑g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] γv) ∣[(2 : ℤ)]
        ModularForm.heckeDiagMatrix p) := by
    rw [coe_raiseLevelGamma1]
    norm_num
    rw [coe_diamondUnit_apply]
  have hinner : ((⇑g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        ModularForm.heckeDiagMatrix p) ∣[(2 : ℤ)] γu =
      ((⇑g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] γv) ∣[(2 : ℤ)]
        ModularForm.heckeDiagMatrix p := by
    rw [← SlashAction.slash_mul, hDmul, SlashAction.slash_mul]
    exact congrArg (fun F : UpperHalfPlane → ℂ =>
      F ∣[(2 : ℤ)] ModularForm.heckeDiagMatrix p) hslash_eq
  have hceq : (⇑(diamondUnit M 2 u
        (raiseLevelGamma1 (M := M) (d := p) (k := 2) hpM g)) : UpperHalfPlane → ℂ) =
      (⇑(raiseLevelGamma1 (M := M) (d := p) (k := 2) hpM
        (diamondUnit L 2 v g)) : UpperHalfPlane → ℂ) := by
    rw [hLfun, hRfun]
    exact congrArg (fun F : UpperHalfPlane → ℂ => (p : ℂ)⁻¹ • F) hinner
  exact CuspForm.ext (fun τ => congrFun hceq τ)

/-! ## The `Γ_H` multi-prime lemma -/

private lemma qCoeff_raiseLevel_Gamma1_to_GammaH
    {M d : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ} (hd : d ∣ M)
    {H' : Subgroup (ZMod (M / d))ˣ}
    (hcomp : UnitCompatible H H' (Nat.div_dvd_of_dvd hd)) (k : ℤ)
    (g : CuspForm (CohCarrier.GammaH (M / d) H') k) (n : ℕ) :
    ModularFormClass.qCoeff (raiseLevel hd hcomp k g) n =
      if d ∣ n then ModularFormClass.qCoeff g (n / d) else 0 :=
  qCoeff_raiseLevel hd hcomp k g n

/-- The `Γ_H(M)` version of the multi-prime Atkin--Lehner--Li lemma: after
averaging over `H`, the oldform decomposition of a `Γ₁`-form descends to the
projected levels `Γ_{π(H)}(M / p)`. -/
theorem atkinLehner_oldform_gammaH_of_qCoeff_coprime_eq_zero
    {M : ℕ} [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (f : CuspForm (CohCarrier.GammaH M H) 2)
    (hf : ∀ n : ℕ, Nat.Coprime n M → ModularFormClass.qCoeff f n = 0) :
    f ∈ oldformSpaceGammaH M H := by
  classical
  let f₁ : CuspForm (CongruenceSubgroup.Gamma1 M) 2 := restrictToGamma1 H f
  have hf₁ : ∀ n : ℕ, Nat.Coprime n M → ModularFormClass.qCoeff f₁ n = 0 :=
    fun n hn => hf n hn
  obtain ⟨g, hsum⟩ := exists_sum_raiseLevelGamma1_eq f₁ hf₁
  let : Fintype H := Fintype.ofFinite H
  have hcard : (Fintype.card H : ℂ) ≠ 0 := by
    have hpos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
    exact_mod_cast hpos.ne'
  have hL0 : ∀ p ∈ M.primeFactors, M / p ≠ 0 := by
    intro p hp
    have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    exact (Nat.div_pos (Nat.le_of_dvd hMpos (Nat.dvd_of_mem_primeFactors hp))
      (Nat.prime_of_mem_primeFactors hp).pos).ne'
  let avgFun : (p : ℕ) → (hp : p ∈ M.primeFactors) →
      CuspForm (CongruenceSubgroup.Gamma1 (M / p)) 2 := by
    intro p hp
    have : NeZero (M / p) := ⟨hL0 p hp⟩
    exact (Fintype.card H : ℂ)⁻¹ • ∑ u : H,
      diamondUnit (M / p) 2
        (ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp))
          (u : (ZMod M)ˣ)) (g p)
  have havg_fixed : ∀ (p : ℕ) (hp : p ∈ M.primeFactors) (w : (ZMod (M / p))ˣ),
      w ∈ H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp))) →
      @diamondUnit (M / p) (⟨hL0 p hp⟩) 2 w (avgFun p hp) = avgFun p hp := by
    intro p hp w hw
    have hLdvd : M / p ∣ M := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    have : NeZero (M / p) := ⟨hL0 p hp⟩
    let v : (ZMod M)ˣ →* (ZMod (M / p))ˣ := ZMod.unitsMap hLdvd
    obtain ⟨u0, hu0H, hu0w⟩ := Subgroup.mem_map.mp hw
    have hwu : v u0 = w := hu0w
    let u0H : H := ⟨u0, hu0H⟩
    have hterm : ∀ u : H, w * v (u : (ZMod M)ˣ) =
        v (((u0H * u : H) : (ZMod M)ˣ)) := by
      intro u
      rw [← hwu]
      have : ((u0H * u : H) : (ZMod M)ˣ) = u0 * (u : (ZMod M)ˣ) := rfl
      rw [this, map_mul]
    have hsum_reindex :
        (∑ u : H, diamondUnit (M / p) 2 (w * v (u : (ZMod M)ˣ)) (g p)) =
          (∑ u : H, diamondUnit (M / p) 2 (v (u : (ZMod M)ˣ)) (g p)) := by
      calc
        (∑ u : H, diamondUnit (M / p) 2 (w * v (u : (ZMod M)ˣ)) (g p))
            = (∑ u : H, diamondUnit (M / p) 2 (v (((u0H * u : H) : (ZMod M)ˣ)))
                (g p)) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [hterm u]
        _ = (∑ u : H, diamondUnit (M / p) 2 (v (u : (ZMod M)ˣ)) (g p)) :=
              Equiv.sum_comp (Equiv.mulLeft u0H)
                (fun u : H => diamondUnit (M / p) 2 (v (u : (ZMod M)ˣ)) (g p))
    calc
      diamondUnit (M / p) 2 w (avgFun p hp)
          = (Fintype.card H : ℂ)⁻¹ •
              diamondUnit (M / p) 2 w
                (∑ u : H, diamondUnit (M / p) 2 (v (u : (ZMod M)ˣ)) (g p)) := by
            simp only [avgFun, map_smul, v]
      _ = (Fintype.card H : ℂ)⁻¹ •
              ∑ u : H, diamondUnit (M / p) 2 (w * v (u : (ZMod M)ˣ)) (g p) := by
            rw [map_sum]
            congr 1
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← LinearMap.comp_apply, ← diamondUnit_mul]
      _ = avgFun p hp := by
            rw [hsum_reindex]
  have havg_inv : ∀ (p : ℕ) (hp : p ∈ M.primeFactors),
      ∀ γ : SL(2, ℤ), γ ∈ CohCarrier.GammaH (M / p)
        (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)))) →
      (⇑(avgFun p hp) : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) = ⇑(avgFun p hp) := by
    intro p hp γ hγ
    have : NeZero (M / p) := ⟨hL0 p hp⟩
    exact diamondUnit_eq_of_gammaH_mem
      (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp))))
      (avgFun p hp) (fun w hw => havg_fixed p hp w hw) γ hγ
  have hex : ∀ (p : ℕ) (hp : p ∈ M.primeFactors),
      ∃ gH : CuspForm (CohCarrier.GammaH (M / p)
        (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp))))) 2,
        (⇑gH : UpperHalfPlane → ℂ) = ⇑(avgFun p hp) := by
    intro p hp
    have : NeZero (M / p) := ⟨hL0 p hp⟩
    exact ⟨cuspFormGammaHOfInvariant _ (avgFun p hp) (havg_inv p hp), rfl⟩
  let gHfun : (p : ℕ) → (hp : p ∈ M.primeFactors) →
      CuspForm (CohCarrier.GammaH (M / p)
        (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp))))) 2 :=
    fun p hp => Classical.choose (hex p hp)
  have hgHfun : ∀ (p : ℕ) (hp : p ∈ M.primeFactors),
      (⇑(gHfun p hp) : UpperHalfPlane → ℂ) = ⇑(avgFun p hp) :=
    fun p hp => Classical.choose_spec (hex p hp)
  have hfixD : ∀ u : H, diamondUnit M 2 (u : (ZMod M)ˣ) f₁ = f₁ :=
    fun u => diamondUnit_fixed_of_mem H f (u : (ZMod M)ˣ) u.2
  have hsumfix : (∑ u : H, diamondUnit M 2 (u : (ZMod M)ˣ) f₁) =
      (Fintype.card H : ℂ) • f₁ := by
    rw [Finset.sum_congr rfl fun u _ => hfixD u, Finset.sum_const, Finset.card_univ]
    exact (Nat.cast_smul_eq_nsmul ℂ (Fintype.card H) f₁).symm
  have havg_f1 : (Fintype.card H : ℂ)⁻¹ •
      (∑ u : H, diamondUnit M 2 (u : (ZMod M)ˣ) f₁) = f₁ := by
    rw [hsumfix, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  have hkey : f₁ = ∑ p ∈ M.primeFactors,
      if hp : p ∈ M.primeFactors then
        raiseLevelGamma1 (M := M) (d := p) (k := 2)
          (Nat.dvd_of_mem_primeFactors hp) (avgFun p hp)
      else 0 := by
    rw [← havg_f1, hsum]
    simp_rw [map_sum]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have : NeZero (M / p) := ⟨hL0 p hp⟩
    simp only [dite_eq_left hp]
    have hstep : ∀ (u : H),
        diamondUnit M 2 (u : (ZMod M)ˣ)
          (raiseLevelGamma1 (M := M) (d := p) (k := 2)
            (Nat.dvd_of_mem_primeFactors hp) (g p)) =
        raiseLevelGamma1 (M := M) (d := p) (k := 2)
          (Nat.dvd_of_mem_primeFactors hp)
          (diamondUnit (M / p) 2
            (ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp))
              (u : (ZMod M)ˣ)) (g p)) :=
      fun u => raiseLevelGamma1_diamond (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp) (u : (ZMod M)ˣ) (g p)
    simp_rw [hstep]
    rw [← map_sum, ← map_smul]
  have hterm : ∀ (p : ℕ) (hp : p ∈ M.primeFactors),
      (⇑(raiseLevelMap M p H (Nat.dvd_of_mem_primeFactors hp) 2 (gHfun p hp)) :
        UpperHalfPlane → ℂ) =
      (⇑(raiseLevelGamma1 (M := M) (d := p) (k := 2)
        (Nat.dvd_of_mem_primeFactors hp) (avgFun p hp)) : UpperHalfPlane → ℂ) := by
    intro p hp
    funext τ
    rw [raiseLevelMap_apply, hgHfun p hp, raiseLevelGamma1_apply]
  let GH : CuspForm (CohCarrier.GammaH M H) 2 :=
    ∑ p ∈ M.primeFactors,
      if hp : p ∈ M.primeFactors then
        raiseLevelMap M p H (Nat.dvd_of_mem_primeFactors hp) 2 (gHfun p hp)
      else 0
  have hsum_fun : (⇑GH : UpperHalfPlane → ℂ) =
      ⇑(∑ p ∈ M.primeFactors,
        if hp : p ∈ M.primeFactors then
          raiseLevelGamma1 (M := M) (d := p) (k := 2)
            (Nat.dvd_of_mem_primeFactors hp) (avgFun p hp)
        else 0) := by
    funext τ
    simp only [GH, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [dite_eq_left hp, dite_eq_left hp]
    exact congrFun (hterm p hp) τ
  have htarget : f = GH := by
    apply CuspForm.ext
    intro τ
    have hf_coe : (⇑f : UpperHalfPlane → ℂ) = ⇑f₁ := rfl
    have hkey_fun : (⇑f₁ : UpperHalfPlane → ℂ) =
        ⇑(∑ p ∈ M.primeFactors,
          if hp : p ∈ M.primeFactors then
            raiseLevelGamma1 (M := M) (d := p) (k := 2)
              (Nat.dvd_of_mem_primeFactors hp) (avgFun p hp)
          else 0) := congrArg (fun F : CuspForm (CongruenceSubgroup.Gamma1 M) 2 =>
            (⇑F : UpperHalfPlane → ℂ)) hkey
    have hfunEq : (⇑f : UpperHalfPlane → ℂ) = ⇑GH :=
      hf_coe.trans (hkey_fun.trans hsum_fun.symm)
    exact congrFun hfunEq τ
  rw [htarget]
  change (∑ p ∈ M.primeFactors,
      if hp : p ∈ M.primeFactors then
        raiseLevelMap M p H (Nat.dvd_of_mem_primeFactors hp) 2 (gHfun p hp)
      else 0) ∈ oldformSpaceGammaH M H
  refine Submodule.sum_mem _ fun p hp => ?_
  rw [dite_eq_left hp]
  refine Submodule.subset_span ⟨p, Nat.dvd_of_mem_primeFactors hp,
    (Nat.prime_of_mem_primeFactors hp).ne_one, Or.inl ⟨gHfun p hp, rfl⟩⟩


end CuspForm

end

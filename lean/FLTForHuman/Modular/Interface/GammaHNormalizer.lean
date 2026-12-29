/-
# The normalizer slash action on `X_H(N)` and the `tGL` automorphisms

For a normalizer `g : GL (Fin 2) ℝ` of `Γ = Γ_H(N, H)` with `0 < det g`, this module
constructs the induced `ℂ`-algebra endomorphism of `XH N H` by slashing modular forms
for `Γ` and transporting the ratio-field pullback to the `ℂ`-q-expansion field.  When
both `Γ ≤ conjGL Γ g` and `Γ ≤ conjGL Γ g⁻¹`, it upgrades to a `ℂ`-algebra
automorphism.  Specialising to `g = tGL q u` gives the `tGL` automorphism on
`XH (M * q) (diagKernel M q)` and its unitarity for the cell pairing.
-/
module

public import FLTForHuman.Modular.Interface.GammaHDiagKernel
public import FLTForHuman.Modular.Interface.CellPairing
public import FLTForHuman.ModularCurve.X1.CoeffMap
public import FLTForHuman.ModularCurve.X1.QExpansionDiv

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 4000000

noncomputable section

open AlgebraicCurve
open Matrix CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane ModularForm
open scoped MatrixGroups ModularForm Pointwise ConjAct
open ConjAct

namespace ModularCurve.FullLevel

/-! ## Slashing forms for an arbitrary normalizer -/

/-- Slash by a normalizer `g : GL (Fin 2) ℝ` of `Γ_H(N, H)`, landing in the same
`Γ_H(N, H)`-space of modular forms. -/
noncomputable def modularFormSlashNormalizer (N : ℕ) [NeZero N]
    (H : Subgroup (ZMod N)ˣ) (g : GL (Fin 2) ℝ)
    (hg : CohCarrier.GammaH N H ≤
      CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) g) {k : ℤ}
    (f : ModularForm (CohCarrier.GammaH N H) k) :
    ModularForm (CohCarrier.GammaH N H) k :=
  restrictForm (coe_le_conj_of_le_conjGL_local hg) (ModularForm.translate f g)

@[simp] theorem coe_modularFormSlashNormalizer (N : ℕ) [NeZero N]
    (H : Subgroup (ZMod N)ˣ) (g : GL (Fin 2) ℝ)
    (hg : CohCarrier.GammaH N H ≤
      CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) g) {k : ℤ}
    (f : ModularForm (CohCarrier.GammaH N H) k) :
    (⇑(modularFormSlashNormalizer N H g hg f) : ℍ → ℂ) =
      (⇑f : ℍ → ℂ) ∣[k] g := rfl

/-- The same slash on cusp forms. -/
noncomputable def cuspFormSlashNormalizer (N : ℕ) [NeZero N]
    (H : Subgroup (ZMod N)ˣ) (g : GL (Fin 2) ℝ)
    (hg : CohCarrier.GammaH N H ≤
      CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) g) {k : ℤ}
    (f : CuspForm (CohCarrier.GammaH N H) k) :
    CuspForm (CohCarrier.GammaH N H) k :=
  ModularCurve.OmegaGammaHCharZeroProof.restrictCusp
    (coe_le_conj_of_le_conjGL_local hg) (CuspForm.translate f g)

@[simp] theorem coe_cuspFormSlashNormalizer (N : ℕ) [NeZero N]
    (H : Subgroup (ZMod N)ˣ) (g : GL (Fin 2) ℝ)
    (hg : CohCarrier.GammaH N H ≤
      CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) g) {k : ℤ}
    (f : CuspForm (CohCarrier.GammaH N H) k) :
    (⇑(cuspFormSlashNormalizer N H g hg f) : ℍ → ℂ) =
      (⇑f : ℍ → ℂ) ∣[k] g := rfl

private theorem modularFormSlashNormalizer_ne_zero (N : ℕ) [NeZero N]
    (H : Subgroup (ZMod N)ˣ) (g : GL (Fin 2) ℝ)
    (hg : CohCarrier.GammaH N H ≤
      CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) g) {k : ℤ}
    {f : ModularForm (CohCarrier.GammaH N H) k} (hf : f ≠ 0) :
    modularFormSlashNormalizer N H g hg f ≠ 0 := by
  intro h
  apply hf
  have hfun : ((⇑f : ℍ → ℂ) ∣[k] g) = 0 := by
    simpa using congrArg
      (fun F : ModularForm (CohCarrier.GammaH N H) k => (⇑F : ℍ → ℂ)) h
  have hf0 : (⇑f : ℍ → ℂ) = 0 :=
    (SlashAction.slash_eq_zero_iff k g (⇑f)).mp hfun
  exact DFunLike.ext' (hf0.trans FunLike.coe_zero.symm)

private theorem cuspFormSlashNormalizer_ne_zero (N : ℕ) [NeZero N]
    (H : Subgroup (ZMod N)ˣ) (g : GL (Fin 2) ℝ)
    (hg : CohCarrier.GammaH N H ≤
      CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) g) {k : ℤ}
    {f : CuspForm (CohCarrier.GammaH N H) k} (hf : f ≠ 0) :
    cuspFormSlashNormalizer N H g hg f ≠ 0 := by
  intro h
  apply hf
  have hfun : ((⇑f : ℍ → ℂ) ∣[k] g) = 0 := by
    simpa [CuspForm.coe_translate] using congrArg
      (fun F : CuspForm (CohCarrier.GammaH N H) k => (⇑F : ℍ → ℂ)) h
  have hf0 : (⇑f : ℍ → ℂ) = 0 :=
    (SlashAction.slash_eq_zero_iff k g (⇑f)).mp hfun
  exact DFunLike.ext' (hf0.trans FunLike.coe_zero.symm)

/-! ## The pullback of the ratio field -/

namespace NormalizerRatio

open ModularCurve.RatioFieldOfGroup

local notation "ΓH(" N "," H ")" => CohCarrier.GammaH N H

private theorem qL_injective {N : ℕ} [NeZero N] (H : Subgroup (ZMod N)ˣ) {k : ℤ}
    {f g : ModularForm (ΓH(N,H)) k} (h : qL f = qL g) : f = g := by
  have hq : UpperHalfPlane.qExpansion 1 (⇑f : ℍ → ℂ) =
      UpperHalfPlane.qExpansion 1 (⇑g : ℍ → ℂ) :=
    HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ) h
  apply ModularFormClass.eq_of_forall_qCoeff_eq
    (one_mem_strictPeriods (CohCarrier.translation_mem_GammaH N H))
  intro n
  simpa [ModularFormClass.qCoeff] using
    congrArg (fun p : PowerSeries ℂ => p.coeff n) hq

private theorem qL_zero {N : ℕ} [NeZero N] (H : Subgroup (ZMod N)ˣ) {k : ℤ} :
    qL (0 : ModularForm (ΓH(N,H)) k) = 0 := by
  rw [qL, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero (1 : ℝ), map_zero]

private theorem qL_smul {N : ℕ} [NeZero N] (H : Subgroup (ZMod N)ˣ) {k : ℤ}
    (c : ℂ) (f : ModularForm (ΓH(N,H)) k) :
    qL (c • f) = HahnSeries.C c * qL f := by
  simp only [qL, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos
      (one_mem_strictPeriods (CohCarrier.translation_mem_GammaH N H)),
    PowerSeries.smul_eq_C_mul, map_mul, HahnSeries.ofPowerSeries_C]

private theorem slashNormalizer_zero {N : ℕ} [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (g : GL (Fin 2) ℝ)
    (hg : ΓH(N,H) ≤ CongruenceSubgroup.conjGL (ΓH(N,H)) g) {k : ℤ} :
    modularFormSlashNormalizer N H g hg (0 : ModularForm (ΓH(N,H)) k) = 0 := by
  apply DFunLike.ext'
  simp [coe_modularFormSlashNormalizer]

private theorem qL_congr {N : ℕ} [NeZero N] (H : Subgroup (ZMod N)ˣ) {k : ℤ}
    {f g : ModularForm (ΓH(N,H)) k} (h : (⇑f : ℍ → ℂ) = ⇑g) : qL f = qL g := by
  simp only [qL, h]

noncomputable def slashDet (g : GL (Fin 2) ℝ) : ℂ :=
  ((|(g.det : ℝ)| : ℝ) : ℂ)

private theorem slashDet_ne_zero {g : GL (Fin 2) ℝ} : slashDet g ≠ 0 := by
  rw [slashDet]
  exact_mod_cast (abs_ne_zero.mpr (Units.ne_zero g.det))

private theorem qL_slash_add (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (g : GL (Fin 2) ℝ)
    (hg : ΓH(N,H) ≤ CongruenceSubgroup.conjGL (ΓH(N,H)) g) {k : ℤ}
    (f h : ModularForm (ΓH(N,H)) k) :
    qL (modularFormSlashNormalizer N H g hg (f + h)) =
      qL (modularFormSlashNormalizer N H g hg f) +
        qL (modularFormSlashNormalizer N H g hg h) := by
  rw [← qL_add (CohCarrier.translation_mem_GammaH N H)]
  apply qL_congr
  rw [FunLike.coe_add, coe_modularFormSlashNormalizer]
  simp only [coe_modularFormSlashNormalizer, FunLike.coe_add]
  rw [SlashAction.add_slash]

private theorem qL_slash_mul (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (g : GL (Fin 2) ℝ)
    (hg : ΓH(N,H) ≤ CongruenceSubgroup.conjGL (ΓH(N,H)) g) {a b : ℤ}
    (u : ModularForm (ΓH(N,H)) a) (v : ModularForm (ΓH(N,H)) b) :
    qL (modularFormSlashNormalizer N H g hg (u.mul v)) =
      HahnSeries.C (slashDet g) *
        (qL (modularFormSlashNormalizer N H g hg u) *
          qL (modularFormSlashNormalizer N H g hg v)) := by
  have hform : qL (modularFormSlashNormalizer N H g hg (u.mul v)) =
      qL (slashDet g • ((modularFormSlashNormalizer N H g hg u).mul
        (modularFormSlashNormalizer N H g hg v))) := by
    apply qL_congr
    rw [FunLike.coe_smul, ModularForm.coe_mul]
    simp only [coe_modularFormSlashNormalizer]
    rw [ModularForm.coe_mul, ModularForm.mul_slash]
    ext τ
    simp [slashDet, RCLike.real_smul_eq_coe_mul]
  rw [hform, qL_smul, qL_mul (CohCarrier.translation_mem_GammaH N H)]

private theorem slash_ne_zero (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (g : GL (Fin 2) ℝ)
    (hg : ΓH(N,H) ≤ CongruenceSubgroup.conjGL (ΓH(N,H)) g) {k : ℤ}
    {h : ModularForm (ΓH(N,H)) k} (hh : h ≠ 0) :
    qL (modularFormSlashNormalizer N H g hg h) ≠ 0 :=
  qL_ne_zero (CohCarrier.translation_mem_GammaH N H)
    (modularFormSlashNormalizer N H g hg h)
    (modularFormSlashNormalizer_ne_zero N H g hg hh)

structure RatioRepresentation (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (x : qExpFunctionFieldC ℂ (ΓH(N,H))) where
  k : ℤ
  f : ModularForm (ΓH(N,H)) k
  h : ModularForm (ΓH(N,H)) k
  hh : h ≠ 0
  hx : x * qL h = qL f

theorem exists_ratioRepresentation (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (x : qExpFunctionFieldC ℂ (ΓH(N,H))) : Nonempty (RatioRepresentation N H x) := by
  have hx : (x : LaurentSeries ℂ) ∈
      laurentBaseChange ℂ (qExpFunctionFieldC ℚ (ΓH(N,H))) := by
    rw [laurentBaseChange_qExpFunctionFieldC_eq ℂ (ΓH(N,H))]
    exact x.2
  obtain ⟨k, f, h, hh, hx'⟩ :=
    RatioFieldOfGroup.isRatio_of_mem
      (CohCarrier.translation_mem_GammaH N H) hx
  exact ⟨⟨k, f, h, hh, hx'⟩⟩

noncomputable def ratioRepresentation (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (x : qExpFunctionFieldC ℂ (ΓH(N,H))) : RatioRepresentation N H x :=
  Classical.choice (exists_ratioRepresentation N H x)

theorem cross_normalizer (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (g : GL (Fin 2) ℝ)
    (hg : ΓH(N,H) ≤ CongruenceSubgroup.conjGL (ΓH(N,H)) g)
    (x : qExpFunctionFieldC ℂ (ΓH(N,H))) {k k' : ℤ}
    (f h : ModularForm (ΓH(N,H)) k) (f' h' : ModularForm (ΓH(N,H)) k')
    (hh : h ≠ 0) (hh' : h' ≠ 0)
    (hx : x * qL h = qL f) (hx' : x * qL h' = qL f') :
    qL (modularFormSlashNormalizer N H g hg f) /
        qL (modularFormSlashNormalizer N H g hg h) =
      qL (modularFormSlashNormalizer N H g hg f') /
        qL (modularFormSlashNormalizer N H g hg h') := by
  have hT := CohCarrier.translation_mem_GammaH N H
  have hmul : qL f * qL h' = qL h * qL f' := by
    calc
      qL f * qL h' = (x * qL h) * qL h' := by rw [hx]
      _ = x * qL h' * qL h := by ring
      _ = qL f' * qL h := by rw [hx']
      _ = qL h * qL f' := by ring
  have hqforms : f.mul h' = h.mul f' := by
    apply qL_injective H
    rw [qL_mul hT, qL_mul hT]
    exact hmul
  have hfun : (⇑f * ⇑h' : ℍ → ℂ) = ⇑h * ⇑f' := by
    rw [← ModularForm.coe_mul, ← ModularForm.coe_mul, hqforms]
  have hslash := congrArg (fun F : ℍ → ℂ => F ∣[k + k'] g) hfun
  rw [ModularForm.mul_slash, ModularForm.mul_slash] at hslash
  have hdet_ne : (|(g.det : ℝ)| : ℝ) ≠ 0 :=
    abs_ne_zero.mpr (Units.ne_zero g.det)
  have hprod : ((⇑f : ℍ → ℂ) ∣[k] g) * ((⇑h' : ℍ → ℂ) ∣[k'] g) =
      ((⇑h : ℍ → ℂ) ∣[k] g) * ((⇑f' : ℍ → ℂ) ∣[k'] g) :=
    smul_right_injective (M := ℍ → ℂ) hdet_ne hslash
  have hprod_forms : (modularFormSlashNormalizer N H g hg f).mul
      (modularFormSlashNormalizer N H g hg h') =
      (modularFormSlashNormalizer N H g hg h).mul
        (modularFormSlashNormalizer N H g hg f') := by
    apply DFunLike.ext'
    rw [ModularForm.coe_mul, ModularForm.coe_mul]
    simp only [coe_modularFormSlashNormalizer]
    exact hprod
  have hqprod' : qL (modularFormSlashNormalizer N H g hg f) *
      qL (modularFormSlashNormalizer N H g hg h') =
      qL (modularFormSlashNormalizer N H g hg f') *
        qL (modularFormSlashNormalizer N H g hg h) := by
    rw [← qL_mul hT, hprod_forms, qL_mul hT, mul_comm]
  exact (div_eq_div_iff (slash_ne_zero N H g hg hh)
    (slash_ne_zero N H g hg hh')).mpr hqprod'

noncomputable def pull (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (g : GL (Fin 2) ℝ)
    (hg : ΓH(N,H) ≤ CongruenceSubgroup.conjGL (ΓH(N,H)) g)
    (x : qExpFunctionFieldC ℂ (ΓH(N,H))) : LaurentSeries ℂ :=
  let R := ratioRepresentation N H x
  qL (modularFormSlashNormalizer N H g hg R.f) /
    qL (modularFormSlashNormalizer N H g hg R.h)

theorem pull_eq (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (g : GL (Fin 2) ℝ)
    (hg : ΓH(N,H) ≤ CongruenceSubgroup.conjGL (ΓH(N,H)) g)
    (x : qExpFunctionFieldC ℂ (ΓH(N,H))) {k : ℤ}
    (f h : ModularForm (ΓH(N,H)) k) (hh : h ≠ 0)
    (hx : x * qL h = qL f) :
    pull N H g hg x =
      qL (modularFormSlashNormalizer N H g hg f) /
        qL (modularFormSlashNormalizer N H g hg h) :=
  cross_normalizer N H g hg x (ratioRepresentation N H x).f (ratioRepresentation N H x).h f h
    (ratioRepresentation N H x).hh hh (ratioRepresentation N H x).hx hx

theorem pull_mem (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (g : GL (Fin 2) ℝ)
    (hg : ΓH(N,H) ≤ CongruenceSubgroup.conjGL (ΓH(N,H)) g)
    (x : qExpFunctionFieldC ℂ (ΓH(N,H))) :
    pull N H g hg x ∈ qExpFunctionFieldC ℂ (ΓH(N,H)) := by
  let R := ratioRepresentation N H x
  rw [pull_eq N H g hg x R.f R.h R.hh R.hx]
  have hne : modularFormSlashNormalizer N H g hg R.h ≠ 0 :=
    modularFormSlashNormalizer_ne_zero N H g hg R.hh
  have hmem := qExpansion_div_mem_laurentBaseChange_xHFunctionField N H
    (modularFormSlashNormalizer N H g hg R.f)
    (modularFormSlashNormalizer N H g hg R.h) hne
  have hEq : laurentBaseChange ℂ (xHFunctionField N H) =
      qExpFunctionFieldC ℂ (ΓH(N,H)) :=
    laurentBaseChange_qExpFunctionFieldC_eq ℂ (ΓH(N,H))
  rwa [hEq] at hmem

theorem pull_zero (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (g : GL (Fin 2) ℝ)
    (hg : ΓH(N,H) ≤ CongruenceSubgroup.conjGL (ΓH(N,H)) g) :
    pull N H g hg 0 = 0 := by
  have hT := CohCarrier.translation_mem_GammaH N H
  have hx : (0 : qExpFunctionFieldC ℂ (ΓH(N,H))) *
      qL (1 : ModularForm (ΓH(N,H)) 0) = qL (0 : ModularForm (ΓH(N,H)) 0) := by
    simp [qL_zero]
  rw [pull_eq N H g hg 0 (0 : ModularForm (ΓH(N,H)) 0) 1 one_ne_zero' hx]
  have hzero : qL (modularFormSlashNormalizer N H g hg
      (0 : ModularForm (ΓH(N,H)) 0)) = 0 := by
    rw [slashNormalizer_zero, qL_zero]
  rw [hzero, zero_div]

theorem pull_one (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (g : GL (Fin 2) ℝ)
    (hg : ΓH(N,H) ≤ CongruenceSubgroup.conjGL (ΓH(N,H)) g) :
    pull N H g hg 1 = 1 := by
  have hT := CohCarrier.translation_mem_GammaH N H
  have hx : (1 : qExpFunctionFieldC ℂ (ΓH(N,H))) *
      qL (1 : ModularForm (ΓH(N,H)) 0) = qL (1 : ModularForm (ΓH(N,H)) 0) := by
    rw [qL_one]
    simp
  rw [pull_eq N H g hg 1 (1 : ModularForm (ΓH(N,H)) 0) 1 one_ne_zero' hx]
  exact div_self (slash_ne_zero N H g hg one_ne_zero')

theorem pull_add (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (g : GL (Fin 2) ℝ)
    (hg : ΓH(N,H) ≤ CongruenceSubgroup.conjGL (ΓH(N,H)) g)
    (x y : qExpFunctionFieldC ℂ (ΓH(N,H))) :
    pull N H g hg (x + y) = pull N H g hg x + pull N H g hg y := by
  let R := ratioRepresentation N H x
  let S := ratioRepresentation N H y
  have hT := CohCarrier.translation_mem_GammaH N H
  have hxy : (x + y) * qL (R.h.mul S.h) =
      qL (R.f.mul S.h + R.h.mul S.f) := by
    rw [qL_add hT, qL_mul hT, qL_mul hT, qL_mul hT]
    calc
      (↑x + ↑y) * (qL R.h * qL S.h) =
          (x * qL R.h) * qL S.h + (y * qL S.h) * qL R.h := by ring
      _ = qL R.f * qL S.h + qL S.f * qL R.h := by rw [R.hx, S.hx]
      _ = qL R.f * qL S.h + qL R.h * qL S.f := by ring
  rw [pull_eq N H g hg (x + y) (R.f.mul S.h + R.h.mul S.f) (R.h.mul S.h)
      (mul_ne_zero' hT R.h S.h R.hh S.hh) hxy,
    pull_eq N H g hg x R.f R.h R.hh R.hx,
    pull_eq N H g hg y S.f S.h S.hh S.hx]
  have hneB : qL (modularFormSlashNormalizer N H g hg R.h) ≠ 0 := slash_ne_zero N H g hg R.hh
  have hneD : qL (modularFormSlashNormalizer N H g hg S.h) ≠ 0 := slash_ne_zero N H g hg S.hh
  have hnum : qL (modularFormSlashNormalizer N H g hg
      (R.f.mul S.h + R.h.mul S.f)) =
      HahnSeries.C (slashDet g) *
        (qL (modularFormSlashNormalizer N H g hg R.f) *
            qL (modularFormSlashNormalizer N H g hg S.h) +
          qL (modularFormSlashNormalizer N H g hg R.h) *
            qL (modularFormSlashNormalizer N H g hg S.f)) := by
    rw [qL_slash_add, qL_slash_mul, qL_slash_mul, mul_add]
  have hden : qL (modularFormSlashNormalizer N H g hg (R.h.mul S.h)) =
      HahnSeries.C (slashDet g) * (qL (modularFormSlashNormalizer N H g hg R.h) *
        qL (modularFormSlashNormalizer N H g hg S.h)) := by
    rw [qL_slash_mul]
  rw [hnum, hden, mul_div_mul_left _ _ (HahnSeries.C_ne_zero slashDet_ne_zero), add_div]
  field_simp [hneB, hneD]

theorem pull_mul (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (g : GL (Fin 2) ℝ)
    (hg : ΓH(N,H) ≤ CongruenceSubgroup.conjGL (ΓH(N,H)) g)
    (x y : qExpFunctionFieldC ℂ (ΓH(N,H))) :
    pull N H g hg (x * y) = pull N H g hg x * pull N H g hg y := by
  let R := ratioRepresentation N H x
  let S := ratioRepresentation N H y
  have hT := CohCarrier.translation_mem_GammaH N H
  have hxy : (x * y) * qL (R.h.mul S.h) = qL (R.f.mul S.f) := by
    rw [qL_mul hT, qL_mul hT]
    calc
      ↑x * ↑y * (qL R.h * qL S.h) = (x * qL R.h) * (y * qL S.h) := by ring
      _ = qL R.f * qL S.f := by rw [R.hx, S.hx]
  rw [pull_eq N H g hg (x * y) (R.f.mul S.f) (R.h.mul S.h)
      (mul_ne_zero' hT R.h S.h R.hh S.hh) hxy,
    pull_eq N H g hg x R.f R.h R.hh R.hx,
    pull_eq N H g hg y S.f S.h S.hh S.hx]
  have hnum : qL (modularFormSlashNormalizer N H g hg (R.f.mul S.f)) =
      HahnSeries.C (slashDet g) * (qL (modularFormSlashNormalizer N H g hg R.f) *
        qL (modularFormSlashNormalizer N H g hg S.f)) := by
    rw [qL_slash_mul]
  have hden : qL (modularFormSlashNormalizer N H g hg (R.h.mul S.h)) =
      HahnSeries.C (slashDet g) * (qL (modularFormSlashNormalizer N H g hg R.h) *
        qL (modularFormSlashNormalizer N H g hg S.h)) := by
    rw [qL_slash_mul]
  rw [hnum, hden, mul_div_mul_left _ _ (HahnSeries.C_ne_zero slashDet_ne_zero)]
  field_simp [slash_ne_zero N H g hg R.hh, slash_ne_zero N H g hg S.hh]

theorem pull_algebraMap (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (g : GL (Fin 2) ℝ)
    (hg : ΓH(N,H) ≤ CongruenceSubgroup.conjGL (ΓH(N,H)) g)
    (hg_det : 0 < (g.det : ℝ)) (c : ℂ) :
    pull N H g hg (algebraMap ℂ (qExpFunctionFieldC ℂ (ΓH(N,H))) c) =
      algebraMap ℂ (LaurentSeries ℂ) c := by
  have hT := CohCarrier.translation_mem_GammaH N H
  have hx : (algebraMap ℂ (qExpFunctionFieldC ℂ (ΓH(N,H))) c) *
      qL (1 : ModularForm (ΓH(N,H)) 0) = qL (c • (1 : ModularForm (ΓH(N,H)) 0)) := by
    rw [qL_one, mul_one, qL_const hT, IntermediateField.coe_algebraMap_apply]
  rw [pull_eq N H g hg _ (c • (1 : ModularForm (ΓH(N,H)) 0)) 1 one_ne_zero' hx]
  have hden : qL (modularFormSlashNormalizer N H g hg (1 : ModularForm (ΓH(N,H)) 0)) ≠ 0 :=
    slash_ne_zero N H g hg one_ne_zero'
  have hσ : UpperHalfPlane.σ g c = c := by
    rw [UpperHalfPlane.σ, ite_eq_left hg_det]
    rfl
  have hnum : qL (modularFormSlashNormalizer N H g hg
      (c • (1 : ModularForm (ΓH(N,H)) 0))) =
      HahnSeries.C c * qL (modularFormSlashNormalizer N H g hg
        (1 : ModularForm (ΓH(N,H)) 0)) := by
    have hform : modularFormSlashNormalizer N H g hg
        (c • (1 : ModularForm (ΓH(N,H)) 0)) =
        c • modularFormSlashNormalizer N H g hg (1 : ModularForm (ΓH(N,H)) 0) := by
      apply DFunLike.ext'
      rw [FunLike.coe_smul]
      simp only [coe_modularFormSlashNormalizer]
      rw [FunLike.coe_smul, ModularForm.smul_slash, hσ]
    rw [hform, qL_smul]
  rw [hnum]
  change (HahnSeries.C c * qL (modularFormSlashNormalizer N H g hg
      (1 : ModularForm (ΓH(N,H)) 0))) /
      qL (modularFormSlashNormalizer N H g hg (1 : ModularForm (ΓH(N,H)) 0)) =
    algebraMap ℂ (LaurentSeries ℂ) c
  rw [mul_div_cancel_right₀ _ hden]
  rw [ModularCurve.algebraMap_laurentSeries_eq_single, HahnSeries.C_apply]

noncomputable def pullField (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (g : GL (Fin 2) ℝ)
    (hg : ΓH(N,H) ≤ CongruenceSubgroup.conjGL (ΓH(N,H)) g)
    (x : qExpFunctionFieldC ℂ (ΓH(N,H))) : qExpFunctionFieldC ℂ (ΓH(N,H)) :=
  ⟨pull N H g hg x, pull_mem N H g hg x⟩

@[simp] theorem coe_pullField (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (g : GL (Fin 2) ℝ)
    (hg : ΓH(N,H) ≤ CongruenceSubgroup.conjGL (ΓH(N,H)) g)
    (x : qExpFunctionFieldC ℂ (ΓH(N,H))) :
    (pullField N H g hg x : LaurentSeries ℂ) = pull N H g hg x := rfl

noncomputable def homRing (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (g : GL (Fin 2) ℝ)
    (hg : ΓH(N,H) ≤ CongruenceSubgroup.conjGL (ΓH(N,H)) g) :
    qExpFunctionFieldC ℂ (ΓH(N,H)) →+* qExpFunctionFieldC ℂ (ΓH(N,H)) where
  toFun x := pullField N H g hg x
  map_one' := Subtype.ext (pull_one N H g hg)
  map_mul' x y := Subtype.ext (pull_mul N H g hg x y)
  map_zero' := Subtype.ext (pull_zero N H g hg)
  map_add' x y := Subtype.ext (pull_add N H g hg x y)

noncomputable def homAlg (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (g : GL (Fin 2) ℝ)
    (hg : ΓH(N,H) ≤ CongruenceSubgroup.conjGL (ΓH(N,H)) g)
    (hg_det : 0 < (g.det : ℝ)) :
    qExpFunctionFieldC ℂ (ΓH(N,H)) →ₐ[ℂ] qExpFunctionFieldC ℂ (ΓH(N,H)) :=
  { homRing N H g hg with
    commutes' := fun c => Subtype.ext (pull_algebraMap N H g hg hg_det c) }

end NormalizerRatio

/-! ## The normalizer action transported to `X_H(N)` -/

/-- The `ℂ`-algebra endomorphism of `XH N H` induced by a normalizer
`g : GL (Fin 2) ℝ` of `Γ_H(N, H)`. -/
noncomputable def normalizerHomXH (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (g : GL (Fin 2) ℝ)
    (hg : CohCarrier.GammaH N H ≤
      CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) g)
    (hg_det : 0 < (g.det : ℝ)) :
    XH N H →ₐ[ℂ] XH N H :=
  let e : XH N H ≃ₐ[ℂ] qExpFunctionFieldC ℂ (CohCarrier.GammaH N H) :=
    IntermediateField.equivOfEq (ModularCurve.laurentBaseChange_XH_eq N H)
  (e.symm : qExpFunctionFieldC ℂ (CohCarrier.GammaH N H) →ₐ[ℂ] XH N H).comp
    ((NormalizerRatio.homAlg N H g hg hg_det).comp
      (e : XH N H →ₐ[ℂ] qExpFunctionFieldC ℂ (CohCarrier.GammaH N H)))

private theorem pull_pull_inv_aux (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (a b : GL (Fin 2) ℝ)
    (ha : CohCarrier.GammaH N H ≤
      CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) a)
    (hb : CohCarrier.GammaH N H ≤
      CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) b)
    (hab : a * b = 1)
    (x : qExpFunctionFieldC ℂ (CohCarrier.GammaH N H)) :
    NormalizerRatio.pullField N H b hb
      (NormalizerRatio.pullField N H a ha x) = x := by
  let R := NormalizerRatio.ratioRepresentation N H x
  have hT := CohCarrier.translation_mem_GammaH N H
  have hden : RatioFieldOfGroup.qL R.h ≠ 0 :=
    RatioFieldOfGroup.qL_ne_zero hT R.h R.hh
  have hxdiv : (x : LaurentSeries ℂ) =
      RatioFieldOfGroup.qL R.f / RatioFieldOfGroup.qL R.h := by
    rw [eq_div_iff hden]
    exact R.hx
  set F := modularFormSlashNormalizer N H a ha R.f
  set Hf := modularFormSlashNormalizer N H a ha R.h
  have hy_eq : NormalizerRatio.pull N H a ha x =
      RatioFieldOfGroup.qL F / RatioFieldOfGroup.qL Hf :=
    NormalizerRatio.pull_eq N H a ha x R.f R.h R.hh R.hx
  have hHf_ne : RatioFieldOfGroup.qL Hf ≠ 0 :=
    NormalizerRatio.slash_ne_zero N H a ha R.hh
  have hy_rep : NormalizerRatio.pullField N H a ha x * RatioFieldOfGroup.qL Hf =
      RatioFieldOfGroup.qL F := by
    rw [show (NormalizerRatio.pullField N H a ha x : LaurentSeries ℂ) =
      NormalizerRatio.pull N H a ha x from rfl, hy_eq]
    field_simp [hHf_ne]
  have hstep := NormalizerRatio.pull_eq N H b hb
    (NormalizerRatio.pullField N H a ha x) F Hf
    (modularFormSlashNormalizer_ne_zero N H a ha R.hh) hy_rep
  apply Subtype.ext
  change NormalizerRatio.pull N H b hb
    (NormalizerRatio.pullField N H a ha x) = (x : LaurentSeries ℂ)
  rw [hstep]
  have hslash_gf : modularFormSlashNormalizer N H b hb F = R.f := by
    apply DFunLike.ext'
    simp only [coe_modularFormSlashNormalizer]
    change ((⇑R.f : ℍ → ℂ) ∣[R.k] a) ∣[R.k] b = ⇑R.f
    rw [← SlashAction.slash_mul, hab, SlashAction.slash_one]
  have hslash_gh : modularFormSlashNormalizer N H b hb Hf = R.h := by
    apply DFunLike.ext'
    simp only [coe_modularFormSlashNormalizer]
    change ((⇑R.h : ℍ → ℂ) ∣[R.k] a) ∣[R.k] b = ⇑R.h
    rw [← SlashAction.slash_mul, hab, SlashAction.slash_one]
  rw [hslash_gf, hslash_gh]
  exact hxdiv.symm

theorem pull_pull_inv (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (g : GL (Fin 2) ℝ)
    (hg : CohCarrier.GammaH N H ≤
      CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) g)
    (hg_inv : CohCarrier.GammaH N H ≤
      CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) g⁻¹)
    (x : qExpFunctionFieldC ℂ (CohCarrier.GammaH N H)) :
    NormalizerRatio.pullField N H g⁻¹ hg_inv
      (NormalizerRatio.pullField N H g hg x) = x :=
  pull_pull_inv_aux N H g g⁻¹ hg hg_inv (mul_inv_cancel g) x

theorem pull_pull_inv' (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (g : GL (Fin 2) ℝ)
    (hg : CohCarrier.GammaH N H ≤
      CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) g)
    (hg_inv : CohCarrier.GammaH N H ≤
      CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) g⁻¹)
    (x : qExpFunctionFieldC ℂ (CohCarrier.GammaH N H)) :
    NormalizerRatio.pullField N H g hg
      (NormalizerRatio.pullField N H g⁻¹ hg_inv x) = x :=
  pull_pull_inv_aux N H g⁻¹ g hg_inv hg (inv_mul_cancel g) x

/-- The normalizer pullback as a `ℂ`-algebra automorphism when `g` and `g⁻¹` both
normalize `Γ_H(N, H)`. -/
noncomputable def normalizerEquivXH (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (g : GL (Fin 2) ℝ) (hg_det : 0 < (g.det : ℝ))
    (hg : CohCarrier.GammaH N H ≤ CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) g)
    (hg_inv : CohCarrier.GammaH N H ≤
      CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) g⁻¹) :
    XH N H ≃ₐ[ℂ] XH N H := by
  have hinv_det : 0 < ((g⁻¹).det : ℝ) := by
    simpa using inv_pos.mpr hg_det
  let e : XH N H ≃ₐ[ℂ] qExpFunctionFieldC ℂ (CohCarrier.GammaH N H) :=
    IntermediateField.equivOfEq (ModularCurve.laurentBaseChange_XH_eq N H)
  let φ : qExpFunctionFieldC ℂ (CohCarrier.GammaH N H) ≃ₐ[ℂ]
      qExpFunctionFieldC ℂ (CohCarrier.GammaH N H) :=
    AlgEquiv.ofAlgHom
      (NormalizerRatio.homAlg N H g hg hg_det)
      (NormalizerRatio.homAlg N H g⁻¹ hg_inv hinv_det)
      (AlgHom.ext fun x => pull_pull_inv' N H g hg hg_inv x)
      (AlgHom.ext fun x => pull_pull_inv N H g hg hg_inv x)
  exact e.trans (φ.trans e.symm)

/-- The underlying Laurent series of `normalizerEquivXH` is the ratio-field pullback. -/
theorem coe_normalizerEquivXH_apply (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (g : GL (Fin 2) ℝ) (hg_det : 0 < (g.det : ℝ))
    (hg : CohCarrier.GammaH N H ≤ CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) g)
    (hg_inv : CohCarrier.GammaH N H ≤
      CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) g⁻¹) (x : XH N H) :
    ((normalizerEquivXH N H g hg_det hg hg_inv x : XH N H) : LaurentSeries ℂ) =
      NormalizerRatio.pull N H g hg
        ⟨(x : LaurentSeries ℂ), by
          rw [← ModularCurve.laurentBaseChange_qExpFunctionFieldC_eq ℂ
            (CohCarrier.GammaH N H)]
          exact x.2⟩ := by
  rfl

/-- When a ring endomorphism `ρ` of the Laurent series matches the slash by `g` on
`q`-expansions of forms, it agrees with `normalizerEquivXH` on the function field. -/
theorem coe_normalizerEquivXH_apply_eq_of_qL_slash (N : ℕ) [NeZero N]
    (H : Subgroup (ZMod N)ˣ) (g : GL (Fin 2) ℝ) (hg_det : 0 < (g.det : ℝ))
    (hg : CohCarrier.GammaH N H ≤ CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) g)
    (hg_inv : CohCarrier.GammaH N H ≤
      CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) g⁻¹)
    (ρ : LaurentSeries ℂ →+* LaurentSeries ℂ)
    (hslash : ∀ {k : ℤ} (f : ModularForm (CohCarrier.GammaH N H) k),
      RatioFieldOfGroup.qL (modularFormSlashNormalizer N H g hg f) =
        ρ (RatioFieldOfGroup.qL f))
    (x : XH N H) :
    ((normalizerEquivXH N H g hg_det hg hg_inv x : XH N H) : LaurentSeries ℂ) =
      ρ (x : LaurentSeries ℂ) := by
  let X : qExpFunctionFieldC ℂ (CohCarrier.GammaH N H) :=
    ⟨(x : LaurentSeries ℂ), by
      rw [← ModularCurve.laurentBaseChange_qExpFunctionFieldC_eq ℂ
        (CohCarrier.GammaH N H)]
      exact x.2⟩
  have hX : (X : LaurentSeries ℂ) = (x : LaurentSeries ℂ) := rfl
  let R := NormalizerRatio.ratioRepresentation N H X
  have hT := CohCarrier.translation_mem_GammaH N H
  have hden : RatioFieldOfGroup.qL R.h ≠ 0 :=
    RatioFieldOfGroup.qL_ne_zero hT R.h R.hh
  have hXdiv : (X : LaurentSeries ℂ) =
      RatioFieldOfGroup.qL R.f / RatioFieldOfGroup.qL R.h := by
    rw [eq_div_iff hden]
    exact R.hx
  have hpull : NormalizerRatio.pull N H g hg X =
      RatioFieldOfGroup.qL (modularFormSlashNormalizer N H g hg R.f) /
        RatioFieldOfGroup.qL (modularFormSlashNormalizer N H g hg R.h) :=
    NormalizerRatio.pull_eq N H g hg X R.f R.h R.hh R.hx
  have hρden : ρ (RatioFieldOfGroup.qL R.h) ≠ 0 := by
    rw [← hslash R.h]
    exact NormalizerRatio.slash_ne_zero N H g hg R.hh
  calc
    ((normalizerEquivXH N H g hg_det hg hg_inv x : XH N H) : LaurentSeries ℂ)
        = NormalizerRatio.pull N H g hg X :=
          coe_normalizerEquivXH_apply N H g hg_det hg hg_inv x
    _ = RatioFieldOfGroup.qL
          (modularFormSlashNormalizer N H g hg R.f) /
        RatioFieldOfGroup.qL
          (modularFormSlashNormalizer N H g hg R.h) := hpull
    _ = ρ (RatioFieldOfGroup.qL R.f) / ρ (RatioFieldOfGroup.qL R.h) := by
          rw [hslash R.f, hslash R.h]
    _ = ρ (RatioFieldOfGroup.qL R.f / RatioFieldOfGroup.qL R.h) := by
          rw [map_div₀]
    _ = ρ (X : LaurentSeries ℂ) := by rw [hXdiv]
    _ = ρ (x : LaurentSeries ℂ) := by rw [hX]

theorem normalizerHomXH_eq_normalizerEquivXH (N : ℕ) [NeZero N]
    (H : Subgroup (ZMod N)ˣ) (g : GL (Fin 2) ℝ) (hg_det : 0 < (g.det : ℝ))
    (hg : CohCarrier.GammaH N H ≤ CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) g)
    (hg_inv : CohCarrier.GammaH N H ≤
      CongruenceSubgroup.conjGL (CohCarrier.GammaH N H) g⁻¹) :
    normalizerHomXH N H g hg hg_det =
      (normalizerEquivXH N H g hg_det hg hg_inv).toAlgHom := by
  rfl

/-! ## The `tGL` automorphism and unitarity -/

/-- The `tGL q u` automorphism of `XH (M * q) (diagKernel M q)` for `q ∣ M`. -/
noncomputable def tGLAutXH (M q : ℕ) [NeZero M] [NeZero q] (hqM : q ∣ M) (u : ℤ) :
    XH (M * q) (diagKernel M q) ≃ₐ[ℂ] XH (M * q) (diagKernel M q) :=
  normalizerEquivXH (M * q) (diagKernel M q) (CuspForm.HeckeTGL.tGL q u)
    (CuspForm.HeckeTGL.det_tGL_pos q u)
    (gammaH_le_conjGL_tGL_of_dvd M q hqM u)
    (gammaH_le_conjGL_tGL_inv_of_dvd M q hqM u)

/-- Unitarity of the `tGL q u` pullback for the cell pairing on
`XH (M * q) (diagKernel M q)`. -/
theorem xhHermitianPair_tGL_unitary (M q : ℕ) [NeZero M] [NeZero q]
    (hqM : q ∣ M) (u : ℤ)
    (ω₁ ω₂ : FirstKind (XH (M * q) (diagKernel M q))) :
    xhHermitianPair (M * q) (diagKernel M q)
      (Hecke.pullbackAlongFirstKind (M * q) (diagKernel M q)
        (tGLAutXH M q hqM u) ω₁)
      (Hecke.pullbackAlongFirstKind (M * q) (diagKernel M q)
        (tGLAutXH M q hqM u) ω₂) =
    xhHermitianPair (M * q) (diagKernel M q) ω₁ ω₂ :=
  xhHermitianPair_pullbackAlongFirstKind_algEquiv (M * q) (diagKernel M q)
    (tGLAutXH M q hqM u) ω₁ ω₂

end ModularCurve.FullLevel

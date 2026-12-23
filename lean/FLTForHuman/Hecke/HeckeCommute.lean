/-
Layer 3 — commutation laws for the `Γ_H(M)` diamond and `T_ℓ` operators.

The five laws formerly sealed as fields of the bridge structure are now stated
directly for the classical cusp-form operators (`CuspForm.diamondLinH`,
`CuspForm.heckeTLinH`) and proved from `q`-expansion data:

* `diamondLinH_one`, `diamondLinH_mul`, `diamondLinH_comm` follow from
  `CuspForm.coe_diamondLinH_apply` and equality of cusp forms from all q-coefficients;
* `heckeT_comm_diamond` and `heckeT_comm_heckeT` first identify an arbitrary
  operator with the diamond-twisted q-expansion law as `CuspForm.heckeTLinH`
  (`qCoeff_heckeTLinH`), and then use the direct `Γ_H` commutation theorems
  `CuspForm.heckeTLinH_comm_diamond` and `CuspForm.heckeTLinH_comm_heckeTLinH`.

No bridge parameter `B` appears here.
-/
import FLTForHuman.Modular.Algebra.CuspFormHecke
import FLTForHuman.ModularCurve.XH.Curve
import FLTForHuman.ModularForms.GammaHDictionary
import FLTForHuman.ModularForms.HeckeTLinOneQCoeff

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicCurve
open scoped MatrixGroups ModularForm

namespace ModularCurve

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

private theorem one_mem_strictPeriods_GammaH' :
    (1 : ℝ) ∈ ((CohCarrier.GammaH M H : Subgroup SL(2, ℤ)) :
      Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  have hT : ModularGroup.T ∈ CohCarrier.GammaH M H :=
    CohCarrier.translation_mem_GammaH M H
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem hT]
  exact AddSubgroup.mem_zmultiples 1

/-- Equality of `Γ_H(M)` cusp forms from equality of their `q`-expansions. -/
private theorem eq_of_qExpansion_eq {f g : SH M H}
    (h : UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ) =
      UpperHalfPlane.qExpansion 1 (⇑g : UpperHalfPlane → ℂ)) : f = g := by
  apply ModularFormClass.eq_of_forall_qCoeff_eq one_mem_strictPeriods_GammaH'
  intro n
  exact congrArg (fun s => s.coeff n) h

/-- Slash by the chosen lift of a unit is `CuspForm.diamondLinH`. -/
private lemma coe_diamondLinH_slash (d : (ZMod M)ˣ) (f : SH M H) :
    (⇑(CuspForm.diamondLinH (H := H) 2 d f) : UpperHalfPlane → ℂ) =
      (⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        ((Matrix.SpecialLinearGroup.mapGL ℝ
          (CohCarrier.gammaLift M d : SL(2, ℤ)) : GL (Fin 2) ℝ)) :=
  CuspForm.coe_diamondLinH_apply 2 (CuspForm.stableD M H 2) d f

/-- Two slashes by `Γ₀(M)` lifts with the same lower-right unit agree on a
`Γ_H(M)`-form. -/
private lemma slash_gammaLift_eq (f : SH M H) (d : (ZMod M)ˣ)
    (σ : CongruenceSubgroup.Gamma0 M)
    (hσ : CohCarrier.gamma0Units M σ = d) :
    (⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        ((Matrix.SpecialLinearGroup.mapGL ℝ (σ : SL(2, ℤ)) : GL (Fin 2) ℝ)) =
      (⇑f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        ((Matrix.SpecialLinearGroup.mapGL ℝ
          (CohCarrier.gammaLift M d : SL(2, ℤ)) : GL (Fin 2) ℝ)) := by
  have h := CohCarrier.slash_mapGL_eq_of_gamma0Units_eq (k := 2)
    (H := H)
    (fun γ hγ => SlashInvariantFormClass.slash_action_eq f γ hγ)
    σ (CohCarrier.gammaLift M d)
    (hσ.trans (CohCarrier.gamma0Units_gammaLift d).symm) 1
  simpa using h


/-- The diamond operator at `1` is the identity. -/
theorem CuspForm.diamondLinH_one (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    CuspForm.diamondLinH (H := H) 2 (1 : (ZMod M)ˣ) =
      (LinearMap.id : SH M H →ₗ[ℂ] SH M H) := by
  apply LinearMap.ext
  intro f
  apply eq_of_qExpansion_eq
  rw [coe_diamondLinH_slash (1 : (ZMod M)ˣ) f]
  have hmem : (CohCarrier.gammaLift M (1 : (ZMod M)ˣ) : SL(2, ℤ)) ∈
      CohCarrier.GammaH M H := by
    rw [CohCarrier.mem_GammaH_iff]
    refine ⟨(CohCarrier.gammaLift M 1).2, ?_⟩
    rw [CohCarrier.gamma0Units_gammaLift]
    exact one_mem H
  have hinv := SlashInvariantFormClass.slash_action_eq f
    ((Matrix.SpecialLinearGroup.mapGL ℝ
      (CohCarrier.gammaLift M (1 : (ZMod M)ˣ) : SL(2, ℤ)) : GL (Fin 2) ℝ))
    (Subgroup.mem_map_of_mem _ hmem)
  rw [hinv]
  rfl

/-- The diamond operators multiply. -/
theorem CuspForm.diamondLinH_mul (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (d d' : (ZMod M)ˣ) :
    CuspForm.diamondLinH (H := H) 2 (d * d') =
      (CuspForm.diamondLinH 2 d).comp (CuspForm.diamondLinH 2 d') := by
  apply LinearMap.ext
  intro f
  apply eq_of_qExpansion_eq
  rw [LinearMap.comp_apply, coe_diamondLinH_slash (d * d') f,
    coe_diamondLinH_slash d (CuspForm.diamondLinH 2 d' f),
    coe_diamondLinH_slash d' f]
  rw [← SlashAction.slash_mul]
  have hprod :
      (Matrix.SpecialLinearGroup.mapGL ℝ
          (CohCarrier.gammaLift M d' : SL(2, ℤ)) : GL (Fin 2) ℝ) *
        (Matrix.SpecialLinearGroup.mapGL ℝ
          (CohCarrier.gammaLift M d : SL(2, ℤ)) : GL (Fin 2) ℝ) =
      (Matrix.SpecialLinearGroup.mapGL ℝ
          ((CohCarrier.gammaLift M d' * CohCarrier.gammaLift M d :
              CongruenceSubgroup.Gamma0 M) : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
    rw [← map_mul]
    rfl
  rw [hprod]
  have hunit : CohCarrier.gamma0Units M
      (CohCarrier.gammaLift M d' * CohCarrier.gammaLift M d) = d * d' := by
    rw [map_mul, CohCarrier.gamma0Units_gammaLift, CohCarrier.gamma0Units_gammaLift,
      mul_comm]
  exact congrArg (UpperHalfPlane.qExpansion 1)
    (slash_gammaLift_eq f (d * d')
      (CohCarrier.gammaLift M d' * CohCarrier.gammaLift M d) hunit).symm

/-- The diamond operators commute pairwise. -/
theorem CuspForm.diamondLinH_comm (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (d d' : (ZMod M)ˣ) :
    (CuspForm.diamondLinH (H := H) 2 d).comp (CuspForm.diamondLinH 2 d') =
      (CuspForm.diamondLinH 2 d').comp (CuspForm.diamondLinH 2 d) := by
  rw [← CuspForm.diamondLinH_mul M H d d', ← CuspForm.diamondLinH_mul M H d' d, mul_comm d' d]

/-- An operator with the diamond-twisted `q`-expansion law of `T_ℓ` is
`CuspForm.heckeTLinH`. -/
theorem heckeTLinH_eq_of_qExpLaw (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (T : SH M H →ₗ[ℂ] SH M H)
    (hTlaw : ∀ (f : SH M H) (n : ℕ),
      (UpperHalfPlane.qExpansion 1 (⇑(T f) : UpperHalfPlane → ℂ)).coeff n =
        (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * ℓ) +
          (ℓ : ℂ) *
            (if ℓ ∣ n then
              (UpperHalfPlane.qExpansion 1
                (⇑(CuspForm.diamondLinH (H := H) 2
                  (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) :
                  UpperHalfPlane → ℂ)).coeff (n / ℓ)
            else 0)) :
    T = CuspForm.heckeTLinH (H := H) 2 hℓ hℓM := by
  apply LinearMap.ext
  intro f
  apply eq_of_qExpansion_eq
  ext n
  change (UpperHalfPlane.qExpansion 1 (⇑(T f) : UpperHalfPlane → ℂ)).coeff n =
    (UpperHalfPlane.qExpansion 1
      (⇑(CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f) : UpperHalfPlane → ℂ)).coeff n
  rw [hTlaw f n]
  have hlaw := Hecke.qCoeff_heckeTLinH M H hℓ hℓM f n
  change (UpperHalfPlane.qExpansion 1
      (⇑(CuspForm.heckeTLinH 2 hℓ hℓM f) : UpperHalfPlane → ℂ)).coeff n =
    ((UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * ℓ) +
      (ℓ : ℂ) *
        (if ℓ ∣ n then
          (UpperHalfPlane.qExpansion 1
            (⇑(CuspForm.diamondLinH 2
              (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) : UpperHalfPlane → ℂ)).coeff
            (n / ℓ)
        else 0)) at hlaw
  rw [hlaw]

private theorem coe_heckeTLinH_eq_heckeTLinOne
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (k : ℤ)
    {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (f : CuspForm (CohCarrier.GammaH M H) k) (g : CuspForm (CongruenceSubgroup.Gamma1 M) k)
    (hfg : (⇑g : UpperHalfPlane → ℂ) = ⇑f) :
    (⇑(CuspForm.heckeTLinH k hℓ hℓM f) : UpperHalfPlane → ℂ) =
      ⇑(CuspForm.heckeTLinOne k hℓ hℓM g) := by
  classical
  obtain ⟨σ, hσ⟩ := ModularForm.Level.exists_isDiamondLift_of_coprime (M := M)
    ((Nat.Prime.coprime_iff_not_dvd hℓ).2 hℓM)
  have hslash : (⇑f : UpperHalfPlane → ℂ) ∣[k]
      (Matrix.SpecialLinearGroup.mapGL ℝ
        ((CohCarrier.gammaLift M (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) :
            CongruenceSubgroup.Gamma0 M) : SL(2, ℤ)) : GL (Fin 2) ℝ) =
      (⇑f : UpperHalfPlane → ℂ) ∣[k]
        (Matrix.SpecialLinearGroup.mapGL ℝ σ : GL (Fin 2) ℝ) := by
    have hσunit : CohCarrier.gamma0Units M ⟨σ, hσ.1⟩ =
        CohCarrier.unitOfPrimeNotDvd hℓ hℓM := by
      apply Units.ext
      rw [CohCarrier.val_gamma0Units]
      simpa [CohCarrier.unitOfPrimeNotDvd, CongruenceSubgroup.Gamma0Map,
        ModularForm.Level.dd] using hσ.2
    have hunit :
        CohCarrier.gamma0Units M
            (CohCarrier.gammaLift M (CohCarrier.unitOfPrimeNotDvd hℓ hℓM)) =
          CohCarrier.gamma0Units M ⟨σ, hσ.1⟩ := by
      rw [CohCarrier.gamma0Units_gammaLift, hσunit]
    have h := CohCarrier.slash_mapGL_eq_of_gamma0Units_eq (k := k) (H := H)
      (fun γ hγ => SlashInvariantFormClass.slash_action_eq f γ hγ)
      (CohCarrier.gammaLift M (CohCarrier.unitOfPrimeNotDvd hℓ hℓM))
      ⟨σ, hσ.1⟩ hunit 1
    simpa using h
  rw [CuspForm.coe_heckeTLinH_apply k hℓ hℓM (CuspForm.stableT M H k hℓ hℓM) f,
    CuspForm.coe_heckeTLinOne_apply_of_isDiamondLift k hℓ hℓM hσ g, hfg]
  rw [SlashAction.slash_mul, hslash]

/-- The diamond operators on `Γ_H(M)` commute pairwise. -/
private theorem diamondLinH_commH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (d d' : (ZMod M)ˣ) (f : SH M H) :
    CuspForm.diamondLinH 2 d (CuspForm.diamondLinH 2 d' f) =
      CuspForm.diamondLinH 2 d' (CuspForm.diamondLinH 2 d f) := by
  apply eq_of_qExpansion_eq
  rw [coe_diamondLinH_slash d (CuspForm.diamondLinH 2 d' f),
    coe_diamondLinH_slash d' f,
    coe_diamondLinH_slash d' (CuspForm.diamondLinH 2 d f),
    coe_diamondLinH_slash d f]
  rw [← SlashAction.slash_mul, ← SlashAction.slash_mul,
    ← map_mul, ← map_mul]
  have h := CohCarrier.slash_mapGL_eq_of_gamma0Units_eq (k := 2) (H := H)
    (fun γ hγ => SlashInvariantFormClass.slash_action_eq f γ hγ)
    (CohCarrier.gammaLift M d' * CohCarrier.gammaLift M d)
    (CohCarrier.gammaLift M d * CohCarrier.gammaLift M d')
    (by
      rw [map_mul, map_mul, CohCarrier.gamma0Units_gammaLift,
        CohCarrier.gamma0Units_gammaLift, mul_comm]) 1
  simpa using congrArg (UpperHalfPlane.qExpansion 1) h

/-- `T_ℓ` commutes with every diamond operator on `Γ_H(M)`-cusp forms. -/
theorem CuspForm.heckeTLinH_comm_diamond
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (k : ℤ)
    {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (d : (ZMod M)ˣ) (f : CuspForm (CohCarrier.GammaH M H) k) :
    CuspForm.heckeTLinH k hℓ hℓM (CuspForm.diamondLinH k d f) =
      CuspForm.diamondLinH k d (CuspForm.heckeTLinH k hℓ hℓM f) := by
  classical
  obtain ⟨g, hg⟩ := CuspForm.exists_gamma1_coe_eq_of_gammaH M H k f
  apply DFunLike.coe_injective
  have hDg : (⇑(CuspForm.diamondLinH k d f) : UpperHalfPlane → ℂ) =
      ⇑(CuspForm.slashOfMemGamma0 M k (CohCarrier.gammaLift M d).2 g) := by
    rw [CuspForm.coe_diamondLinH_apply k (CuspForm.stableD M H k) d f,
      ModularForm.Level.coe_slashOfMemGamma0, ← hg]
  change (⇑(CuspForm.heckeTLinH k hℓ hℓM
      (CuspForm.diamondLinH k d f)) : UpperHalfPlane → ℂ) =
    ⇑(CuspForm.diamondLinH k d (CuspForm.heckeTLinH k hℓ hℓM f))
  rw [coe_heckeTLinH_eq_heckeTLinOne M H k hℓ hℓM
      (CuspForm.diamondLinH k d f)
      (CuspForm.slashOfMemGamma0 M k (CohCarrier.gammaLift M d).2 g) hDg.symm,
    CuspForm.coe_diamondLinH_apply k (CuspForm.stableD M H k) d
      (CuspForm.heckeTLinH k hℓ hℓM f),
    coe_heckeTLinH_eq_heckeTLinOne M H k hℓ hℓM f g hg,
    ← ModularForm.Level.coe_slashOfMemGamma0 M k (CohCarrier.gammaLift M d).2
      (CuspForm.heckeTLinOne k hℓ hℓM g)]
  exact congrArg
    (fun x : CuspForm (CongruenceSubgroup.Gamma1 M) k =>
      (⇑x : UpperHalfPlane → ℂ))
    (CuspForm.heckeTLinOne_slashOfMemGamma0 k hℓ hℓM
      (CohCarrier.gammaLift M d).2 g)

/-- Two `Γ_H(M)` Hecke operators `T_ℓ` and `T_m` commute. -/
theorem CuspForm.heckeTLinH_comm_heckeTLinH
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {ℓ m : ℕ} [NeZero ℓ] [NeZero m] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (hm : m.Prime) (hmM : ¬ m ∣ M) (f : SH M H) :
    CuspForm.heckeTLinH 2 hℓ hℓM (CuspForm.heckeTLinH 2 hm hmM f) =
      CuspForm.heckeTLinH 2 hm hmM (CuspForm.heckeTLinH 2 hℓ hℓM f) := by
  by_cases hsame : ℓ = m
  · subst m
    rfl
  have hcop : Nat.Coprime ℓ m := (Nat.coprime_primes hℓ hm).2 hsame
  let dℓ : (ZMod M)ˣ := CohCarrier.unitOfPrimeNotDvd hℓ hℓM
  let dm : (ZMod M)ˣ := CohCarrier.unitOfPrimeNotDvd hm hmM
  apply eq_of_qExpansion_eq
  ext n
  change ModularFormClass.qCoeff
      (⇑(CuspForm.heckeTLinH 2 hℓ hℓM (CuspForm.heckeTLinH 2 hm hmM f)) :
        UpperHalfPlane → ℂ) n =
    ModularFormClass.qCoeff
      (⇑(CuspForm.heckeTLinH 2 hm hmM (CuspForm.heckeTLinH 2 hℓ hℓM f)) :
        UpperHalfPlane → ℂ) n
  have hL1 := ModularCurve.Hecke.qCoeff_heckeTLinH M H hℓ hℓM
    (CuspForm.heckeTLinH 2 hm hmM f) n
  have hL2 := ModularCurve.Hecke.qCoeff_heckeTLinH M H hm hmM f (n * ℓ)
  have hL3 := ModularCurve.Hecke.qCoeff_heckeTLinH M H hm hmM
    (CuspForm.diamondLinH 2 dℓ f) (n / ℓ)
  have hR1 := ModularCurve.Hecke.qCoeff_heckeTLinH M H hm hmM
    (CuspForm.heckeTLinH 2 hℓ hℓM f) n
  have hR2 := ModularCurve.Hecke.qCoeff_heckeTLinH M H hℓ hℓM f (n * m)
  have hR3 := ModularCurve.Hecke.qCoeff_heckeTLinH M H hℓ hℓM
    (CuspForm.diamondLinH 2 dm f) (n / m)
  have hcommL : CuspForm.diamondLinH 2 dℓ (CuspForm.heckeTLinH 2 hm hmM f) =
      CuspForm.heckeTLinH 2 hm hmM (CuspForm.diamondLinH 2 dℓ f) :=
    (CuspForm.heckeTLinH_comm_diamond M H 2 hm hmM dℓ f).symm
  have hcommR : CuspForm.diamondLinH 2 dm (CuspForm.heckeTLinH 2 hℓ hℓM f) =
      CuspForm.heckeTLinH 2 hℓ hℓM (CuspForm.diamondLinH 2 dm f) :=
    (CuspForm.heckeTLinH_comm_diamond M H 2 hℓ hℓM dm f).symm
  rw [hL1, hL2, hcommL, hL3, hR1, hcommR, hR2, hR3,
    diamondLinH_commH M H dℓ dm f]
  have h1 : (m ∣ n * ℓ ↔ m ∣ n) := hcop.symm.dvd_mul_right
  have h2 : (ℓ ∣ n * m ↔ ℓ ∣ n) := hcop.dvd_mul_right
  have e1 : n * ℓ * m = n * m * ℓ := by ring
  simp only [h1, h2, e1]
  by_cases hℓn : ℓ ∣ n <;> by_cases hmn : m ∣ n
  · have h3 : (m ∣ n / ℓ ↔ ℓ * m ∣ n) := Nat.dvd_div_iff_mul_dvd hℓn
    have h4 : (ℓ ∣ n / m ↔ ℓ * m ∣ n) := by
      rw [Nat.dvd_div_iff_mul_dvd hmn, mul_comm]
    have e2 : n * ℓ / m = ℓ * (n / m) := by
      rw [mul_comm]; exact Nat.mul_div_assoc ℓ hmn
    have e3 : n * m / ℓ = m * (n / ℓ) := by
      rw [mul_comm]; exact Nat.mul_div_assoc m hℓn
    have e4 : n / ℓ * m = m * (n / ℓ) := by rw [mul_comm]
    have e5 : n / m * ℓ = ℓ * (n / m) := by rw [mul_comm]
    have e6 : n / ℓ / m = n / m / ℓ := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
    simp only [hℓn, hmn, h3, h4, e2, e3, e4, e5, e6, ite_true]
    split_ifs <;> ring
  · have h3 : ¬ m ∣ n / ℓ := fun h => hmn (h.trans (Nat.div_dvd_of_dvd hℓn))
    have e3 : n * m / ℓ = m * (n / ℓ) := by
      rw [mul_comm]; exact Nat.mul_div_assoc m hℓn
    have e4 : n / ℓ * m = m * (n / ℓ) := by rw [mul_comm]
    simp only [hℓn, hmn, h3, e3, e4, ite_true, ite_false]
    ring
  · have h4 : ¬ ℓ ∣ n / m := fun h => hℓn (h.trans (Nat.div_dvd_of_dvd hmn))
    have e2 : n * ℓ / m = ℓ * (n / m) := by
      rw [mul_comm]; exact Nat.mul_div_assoc ℓ hmn
    have e5 : n / m * ℓ = ℓ * (n / m) := by rw [mul_comm]
    simp only [hℓn, hmn, h4, e2, e5, ite_true, ite_false]
    ring
  · simp only [hℓn, hmn, ite_false]
    ring

/-- A `T_ℓ` operator (characterised by its diamond-twisted q-expansion law)
commutes with every diamond operator. -/
theorem heckeT_comm_diamond (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (T : SH M H →ₗ[ℂ] SH M H)
    (hTlaw : ∀ (f : SH M H) (n : ℕ),
      (UpperHalfPlane.qExpansion 1 (⇑(T f) : UpperHalfPlane → ℂ)).coeff n =
        (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * ℓ) +
          (ℓ : ℂ) *
            (if ℓ ∣ n then
              (UpperHalfPlane.qExpansion 1
                (⇑(CuspForm.diamondLinH (H := H) 2
                  (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) :
                  UpperHalfPlane → ℂ)).coeff (n / ℓ)
            else 0))
    (d : (ZMod M)ˣ) :
    T.comp (CuspForm.diamondLinH (H := H) 2 d) =
      (CuspForm.diamondLinH (H := H) 2 d).comp T := by
  rw [heckeTLinH_eq_of_qExpLaw M H hℓ hℓM T hTlaw]
  apply LinearMap.ext
  intro f
  exact CuspForm.heckeTLinH_comm_diamond M H 2 hℓ hℓM d f

/-- Two `T_ℓ` operators, characterised by their diamond-twisted q-expansion
laws, commute with each other. -/
theorem heckeT_comm_heckeT (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (ℓ m : ℕ) [NeZero ℓ] [NeZero m] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (hm : m.Prime) (hmM : ¬ m ∣ M)
    (T₁ T₂ : SH M H →ₗ[ℂ] SH M H)
    (h₁ : ∀ (f : SH M H) (n : ℕ),
      (UpperHalfPlane.qExpansion 1 (⇑(T₁ f) : UpperHalfPlane → ℂ)).coeff n =
        (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * ℓ) +
          (ℓ : ℂ) *
            (if ℓ ∣ n then
              (UpperHalfPlane.qExpansion 1
                (⇑(CuspForm.diamondLinH (H := H) 2
                  (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) :
                  UpperHalfPlane → ℂ)).coeff (n / ℓ)
            else 0))
    (h₂ : ∀ (f : SH M H) (n : ℕ),
      (UpperHalfPlane.qExpansion 1 (⇑(T₂ f) : UpperHalfPlane → ℂ)).coeff n =
        (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * m) +
          (m : ℂ) *
            (if m ∣ n then
              (UpperHalfPlane.qExpansion 1
                (⇑(CuspForm.diamondLinH (H := H) 2
                  (CohCarrier.unitOfPrimeNotDvd hm hmM) f) :
                  UpperHalfPlane → ℂ)).coeff (n / m)
            else 0)) :
    T₁.comp T₂ = T₂.comp T₁ := by
  rw [heckeTLinH_eq_of_qExpLaw M H hℓ hℓM T₁ h₁,
    heckeTLinH_eq_of_qExpLaw M H hm hmM T₂ h₂]
  apply LinearMap.ext
  intro f
  simpa [LinearMap.comp_apply] using
    CuspForm.heckeTLinH_comm_heckeTLinH M H hℓ hℓM hm hmM f

end ModularCurve

end

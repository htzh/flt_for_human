/-
Weight-two oldform and newform spaces on `X_H(M)`, and invariance under the good
Hecke algebra.

The oldform space `oldformSpaceGammaH M H ⊆ S₂(Γ_H(M))` from
`Modular.Algebra.LevelLowering` is transported through the period-normalized
dictionary `periodNormalizedEquiv M H` to `FirstKind (XH M H)`, and its orthogonal
complement with respect to the cell Hermitian inner product of `HeckeSpectral` is
the newform space.

The main results are that the good Hecke operators `T_ℓ` (`ℓ ∤ M`) and the diamond
operators preserve both the transported oldform space and its orthogonal complement.
The proof on the cusp-form side uses the `q`-expansion laws `qCoeff_heckeTLinH` and
`qCoeff_raiseLevel`, together with the compatibility of diamonds with the raising
maps.  Transporting through `periodNormalizedEquiv` and using the adjoint formula
`heckeTOpV_star_eq` gives the same invariance on the newform complement.
-/
module

public import FLTForHuman.Hecke.HeckeSpectral
public import FLTForHuman.Hecke.PeriodLatticeStability
public import FLTForHuman.Modular.Forms.LevelLowering
public import FLTForHuman.Modular.Forms.CuspFormHecke
public import FLTForHuman.ModularForms.HeckeDiagDegeneracy

@[expose] public section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open AlgebraicCurve
open ModularForm
open scoped MatrixGroups InnerProductSpace

namespace ModularCurve

namespace Hecke

/-! ## Compatibility of diamonds with the level-raising maps -/

/-- The function underlying a level-raising map is the normalized diagonal
slash. -/
private lemma coe_raiseLevelMap (M e : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (he : e ∣ M) (k : ℤ)
    (g : CuspForm (CohCarrier.GammaH (M / e)
      (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd he)))) k) :
    (⇑(CuspForm.raiseLevelMap M e H he k g) : UpperHalfPlane → ℂ) =
      ((e : ℂ) ^ (k - 1))⁻¹ •
        ((⇑g : UpperHalfPlane → ℂ) ∣[k] ModularForm.heckeDiagMatrix e) :=
  rfl

/-- The `q`-coefficient law of the level-raising map `raiseLevelMap`. -/
theorem qCoeff_raiseLevelMap (M e : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (he : e ∣ M) (k : ℤ)
    (g : CuspForm (CohCarrier.GammaH (M / e)
      (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd he)))) k) (n : ℕ) :
    ModularFormClass.qCoeff (CuspForm.raiseLevelMap M e H he k g) n =
      if e ∣ n then ModularFormClass.qCoeff g (n / e) else 0 :=
  CuspForm.qCoeff_raiseLevel he (fun _ hu => Subgroup.mem_map_of_mem _ hu) k g n

/-- Diamond operators commute with the level-raising maps, with the diamond
parameter reduced modulo `M / e`. -/
theorem diamond_raiseLevelMap (M e : ℕ) [NeZero M] [NeZero (M / e)]
    (H : Subgroup (ZMod M)ˣ) (he : e ∣ M)
    (g : CuspForm (CohCarrier.GammaH (M / e)
      (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd he)))) 2)
    (u : (ZMod M)ˣ) :
    CuspForm.diamondLinH (H := H) 2 u (CuspForm.raiseLevelMap M e H he 2 g) =
      CuspForm.raiseLevelMap M e H he 2
        (CuspForm.diamondLinH
          (H := H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd he))) 2
          (ZMod.unitsMap (Nat.div_dvd_of_dvd he) u) g) := by
  classical
  have he0 : e ≠ 0 := by
    rintro rfl
    exact NeZero.ne M (Nat.eq_zero_of_zero_dvd he)
  let L : ℕ := M / e
  have hdMN : e * L ∣ M := by
    refine ⟨1, ?_⟩
    rw [show e * L = M by simpa [L, mul_comm] using (Nat.mul_div_cancel' he), mul_one]
  let H' : Subgroup (ZMod L)ˣ := H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd he))
  let v : (ZMod L)ˣ := ZMod.unitsMap (Nat.div_dvd_of_dvd he) u
  obtain ⟨γ', hγ'0, hconj, h00, h11, -⟩ :=
    CuspForm.DegeneracyGamma1.exists_cocycle (M := L) (N := M) he0 hdMN
      (CohCarrier.gammaLift M u).2
  have hγ'unit : CohCarrier.gamma0Units L ⟨γ', hγ'0⟩ = v := by
    apply Units.ext
    rw [CohCarrier.val_gamma0Units, ZMod.unitsMap_val]
    change (((γ' 1 1 : ℤ) : ZMod L)) = ((u : ZMod M).cast : ZMod L)
    rw [h11]
    have hu : (((CohCarrier.gammaLift M u : SL(2, ℤ)) 1 1 : ℤ) : ZMod M) =
        (u : ZMod M) := by
      have h := congrArg (fun a : (ZMod M)ˣ => (a : ZMod M))
        (CohCarrier.gamma0Units_gammaLift (M := M) u)
      simpa [CohCarrier.val_gamma0Units, CongruenceSubgroup.Gamma0Map] using h
    rw [← hu]
    exact (ZMod.cast_intCast (Nat.div_dvd_of_dvd he) _).symm
  have hslash_eq : ((⇑g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        (Matrix.SpecialLinearGroup.mapGL ℝ γ' : GL (Fin 2) ℝ)) =
      ((⇑g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        (Matrix.SpecialLinearGroup.mapGL ℝ
          (CohCarrier.gammaLift L v : SL(2, ℤ)) : GL (Fin 2) ℝ)) := by
    have hgH : ∀ γ ∈ (CohCarrier.GammaH L H' : Subgroup (GL (Fin 2) ℝ)),
        (⇑g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] γ = ⇑g :=
      fun γ hγ => SlashInvariantFormClass.slash_action_eq g γ hγ
    have h := CohCarrier.slash_mapGL_eq_of_gamma0Units_eq (k := (2 : ℤ))
      (H := H') hgH ⟨γ', hγ'0⟩ (CohCarrier.gammaLift L v)
      (by rw [hγ'unit, CohCarrier.gamma0Units_gammaLift]) 1
    simpa using h
  let γu : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ
    (CohCarrier.gammaLift M u : SL(2, ℤ))
  let γv : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ
    (CohCarrier.gammaLift L v : SL(2, ℤ))
  have hDmul : ModularForm.heckeDiagMatrix e * γu =
      (Matrix.SpecialLinearGroup.mapGL ℝ γ' : GL (Fin 2) ℝ) *
        ModularForm.heckeDiagMatrix e := by
    simpa [γu] using CuspForm.DegeneracyGamma1.heckeDiagMatrix_mul_eq he0 hconj
  have hσu : UpperHalfPlane.σ γu (e : ℂ)⁻¹ = (e : ℂ)⁻¹ := by
    rw [UpperHalfPlane.σ, ite_eq_left (by simp [γu])]
    rfl
  have hLfun : (⇑(CuspForm.diamondLinH (H := H) 2 u
        (CuspForm.raiseLevelMap M e H he 2 g)) : UpperHalfPlane → ℂ) =
      (e : ℂ)⁻¹ • (((⇑g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        ModularForm.heckeDiagMatrix e) ∣[(2 : ℤ)] γu) := by
    rw [CuspForm.coe_diamondLinH_apply 2 (CuspForm.stableD M H 2)]
    change (⇑(CuspForm.raiseLevelMap M e H he 2 g) : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] γu = _
    rw [coe_raiseLevelMap M e H he 2 g]
    norm_num
    rw [ModularForm.smul_slash, hσu]
  have hRfun : (⇑(CuspForm.raiseLevelMap M e H he 2
        (CuspForm.diamondLinH (H := H') 2 v g)) : UpperHalfPlane → ℂ) =
      (e : ℂ)⁻¹ • (((⇑g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] γv) ∣[(2 : ℤ)]
        ModularForm.heckeDiagMatrix e) := by
    rw [coe_raiseLevelMap M e H he 2]
    norm_num
    rw [CuspForm.coe_diamondLinH_apply 2 (CuspForm.stableD L H' 2)]
  have hinner : ((⇑g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        ModularForm.heckeDiagMatrix e) ∣[(2 : ℤ)] γu =
      ((⇑g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] γv) ∣[(2 : ℤ)]
        ModularForm.heckeDiagMatrix e := by
    rw [← SlashAction.slash_mul, hDmul, SlashAction.slash_mul]
    exact congrArg (fun F : UpperHalfPlane → ℂ =>
      F ∣[(2 : ℤ)] ModularForm.heckeDiagMatrix e) hslash_eq
  apply CuspForm.ext
  intro τ
  have hfun : (⇑(CuspForm.diamondLinH (H := H) 2 u
        (CuspForm.raiseLevelMap M e H he 2 g)) : UpperHalfPlane → ℂ) =
      (⇑(CuspForm.raiseLevelMap M e H he 2
        (CuspForm.diamondLinH (H := H') 2 v g)) : UpperHalfPlane → ℂ) := by
    rw [hLfun, hRfun]
    exact congrArg (fun F : UpperHalfPlane → ℂ => (e : ℂ)⁻¹ • F) hinner
  exact congrFun hfun τ

/-- Diamond operators commute with the level-inclusion maps, with the diamond
parameter reduced modulo `M / e`. -/
theorem diamond_includeLevelMap (M e : ℕ) [NeZero M] [NeZero (M / e)]
    (H : Subgroup (ZMod M)ˣ) (he : e ∣ M)
    (g : CuspForm (CohCarrier.GammaH (M / e)
      (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd he)))) 2)
    (u : (ZMod M)ˣ) :
    CuspForm.diamondLinH (H := H) 2 u (CuspForm.includeLevelMap M e H he 2 g) =
      CuspForm.includeLevelMap M e H he 2
        (CuspForm.diamondLinH
          (H := H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd he))) 2
          (ZMod.unitsMap (Nat.div_dvd_of_dvd he) u) g) := by
  classical
  let L : ℕ := M / e
  let H' : Subgroup (ZMod L)ˣ := H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd he))
  let v : (ZMod L)ˣ := ZMod.unitsMap (Nat.div_dvd_of_dvd he) u
  have hgInv : ∀ γ ∈ (CohCarrier.GammaH L H' : Subgroup (GL (Fin 2) ℝ)),
      (⇑g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] γ = ⇑g :=
    fun γ hγ => SlashInvariantFormClass.slash_action_eq g γ hγ
  have hγM0 : (CohCarrier.gammaLift M u : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 L := by
    have hM0 : (CohCarrier.gammaLift M u : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 M :=
      (CohCarrier.gammaLift M u).2
    rw [CongruenceSubgroup.Gamma0_mem] at hM0 ⊢
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      ((Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd he)).trans
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hM0))
  let ρM : CongruenceSubgroup.Gamma0 L :=
    ⟨(CohCarrier.gammaLift M u : SL(2, ℤ)), hγM0⟩
  have hunit : CohCarrier.gamma0Units L ρM =
      CohCarrier.gamma0Units L (CohCarrier.gammaLift L v) := by
    rw [CohCarrier.gamma0Units_gammaLift]
    apply Units.ext
    rw [CohCarrier.val_gamma0Units]
    change ((CohCarrier.gammaLift M u : SL(2, ℤ)) 1 1 : ℤ) = (v : ZMod L)
    rw [show (v : ZMod L) = (ZMod.unitsMap (Nat.div_dvd_of_dvd he) u : ZMod L) from rfl,
      ZMod.unitsMap_val]
    have hu : (u : ZMod M) =
        (((CohCarrier.gammaLift M u : SL(2, ℤ)) 1 1 : ℤ) : ZMod M) := by
      have h := congrArg (fun w : (ZMod M)ˣ => (w : ZMod M))
        (CohCarrier.gamma0Units_gammaLift (M := M) u)
      exact h.symm
    rw [hu, ZMod.cast_intCast (Nat.div_dvd_of_dvd he)]
  have hslash := CohCarrier.slash_mapGL_eq_of_gamma0Units_eq (k := (2 : ℤ)) (H := H')
    hgInv ρM (CohCarrier.gammaLift L v) hunit 1
  have hslash' : (⇑g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        ((Matrix.SpecialLinearGroup.mapGL ℝ (ρM : SL(2, ℤ)) : GL (Fin 2) ℝ)) =
      (⇑g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        ((Matrix.SpecialLinearGroup.mapGL ℝ
          (CohCarrier.gammaLift L v : SL(2, ℤ)) : GL (Fin 2) ℝ)) := by
    simpa using hslash
  apply CuspForm.ext
  intro τ
  have hL : (⇑(CuspForm.diamondLinH (H := H) 2 u
        (CuspForm.includeLevelMap M e H he 2 g)) : UpperHalfPlane → ℂ) =
      (⇑g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        ((Matrix.SpecialLinearGroup.mapGL ℝ (ρM : SL(2, ℤ)) : GL (Fin 2) ℝ)) := by
    rw [CuspForm.coe_diamondLinH_apply 2 (CuspForm.stableD M H 2) u,
      CuspForm.coe_includeLevelMap M e H he 2 g]
  have hR : (⇑(CuspForm.includeLevelMap M e H he 2
        (CuspForm.diamondLinH (H := H') 2 v g)) : UpperHalfPlane → ℂ) =
      (⇑g : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
        ((Matrix.SpecialLinearGroup.mapGL ℝ
          (CohCarrier.gammaLift L v : SL(2, ℤ)) : GL (Fin 2) ℝ)) := by
    rw [CuspForm.coe_includeLevelMap M e H he 2,
      CuspForm.coe_diamondLinH_apply 2 (CuspForm.stableD L H' 2) v g]
  exact congrFun (hL.trans (hslash'.trans hR.symm)) τ

/-- The `T_ℓ` q-expansion law is compatible with level inclusion. -/
private lemma heckeTLinH_includeLevelMap (M e : ℕ) [NeZero M] [NeZero (M / e)]
    (H : Subgroup (ZMod M)ˣ) (he : e ∣ M)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (g : CuspForm (CohCarrier.GammaH (M / e)
      (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd he)))) 2) :
    CuspForm.heckeTLinH (H := H) 2 hℓ hℓM (CuspForm.includeLevelMap M e H he 2 g) =
      CuspForm.includeLevelMap M e H he 2
        (CuspForm.heckeTLinH
          (H := H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd he))) 2 hℓ
          (fun hdiv => hℓM (dvd_trans hdiv (Nat.div_dvd_of_dvd he))) g) := by
  classical
  let L : ℕ := M / e
  let H' : Subgroup (ZMod L)ˣ := H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd he))
  let dM : (ZMod M)ˣ := CohCarrier.unitOfPrimeNotDvd hℓ hℓM
  have hℓL : ¬ ℓ ∣ L :=
    fun hdiv => hℓM (dvd_trans hdiv (Nat.div_dvd_of_dvd he))
  let dL : (ZMod L)ˣ := CohCarrier.unitOfPrimeNotDvd hℓ hℓL
  have hunit : ZMod.unitsMap (Nat.div_dvd_of_dvd he) dM = dL := by
    apply Units.ext
    rw [ZMod.unitsMap_val]
    simp [dM, dL, CohCarrier.unitOfPrimeNotDvd]
    exact ZMod.cast_natCast (Nat.div_dvd_of_dvd he) ℓ
  apply ModularFormClass.eq_of_forall_qCoeff_eq
    (CuspForm.one_mem_strictPeriods_GammaH_levelLowering M H)
  intro n
  rw [qCoeff_heckeTLinH M H hℓ hℓM (CuspForm.includeLevelMap M e H he 2 g) n,
    CuspForm.qCoeff_includeLevelMap M e H he 2 g (n * ℓ)]
  by_cases hℓn : ℓ ∣ n
  · rw [ite_eq_left hℓn]
    have hd := diamond_includeLevelMap M e H he g dM
    rw [hunit] at hd
    have hcoeff : ModularFormClass.qCoeff
        (⇑(CuspForm.diamondLinH (H := H) 2 dM
          (CuspForm.includeLevelMap M e H he 2 g)) : UpperHalfPlane → ℂ) (n / ℓ) =
        ModularFormClass.qCoeff
          (⇑(CuspForm.diamondLinH (H := H') 2 dL g) : UpperHalfPlane → ℂ) (n / ℓ) := by
      rw [hd]
      exact CuspForm.qCoeff_includeLevelMap M e H he 2
        (CuspForm.diamondLinH (H := H') 2 dL g) (n / ℓ)
    rw [hcoeff,
      CuspForm.qCoeff_includeLevelMap M e H he 2
        (CuspForm.heckeTLinH (H := H') 2 hℓ (fun hdiv => hℓM (dvd_trans hdiv (Nat.div_dvd_of_dvd he))) g) n,
      qCoeff_heckeTLinH L H' hℓ hℓL g n, ite_eq_left hℓn]
  · rw [ite_eq_right hℓn, mul_zero, add_zero,
      CuspForm.qCoeff_includeLevelMap M e H he 2
        (CuspForm.heckeTLinH (H := H') 2 hℓ (fun hdiv => hℓM (dvd_trans hdiv (Nat.div_dvd_of_dvd he))) g) n,
      qCoeff_heckeTLinH L H' hℓ hℓL g n, ite_eq_right hℓn]
    simp

/-! ## Good-Hecke and diamond invariance on the oldform space -/

/-- The `T_ℓ` q-expansion law is compatible with level raising. -/
private lemma heckeTLinH_raiseLevelMap (M e : ℕ) [NeZero M] [NeZero (M / e)]
    (H : Subgroup (ZMod M)ˣ) (he : e ∣ M)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (g : CuspForm (CohCarrier.GammaH (M / e)
      (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd he)))) 2) :
    CuspForm.heckeTLinH (H := H) 2 hℓ hℓM (CuspForm.raiseLevelMap M e H he 2 g) =
      CuspForm.raiseLevelMap M e H he 2
        (CuspForm.heckeTLinH
          (H := H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd he))) 2 hℓ
          (fun hdiv => hℓM (dvd_trans hdiv (Nat.div_dvd_of_dvd he))) g) := by
  classical
  have he0 : e ≠ 0 := by
    rintro rfl
    exact NeZero.ne M (Nat.eq_zero_of_zero_dvd he)
  have hℓL : ¬ ℓ ∣ M / e :=
    fun hdiv => hℓM (dvd_trans hdiv (Nat.div_dvd_of_dvd he))
  have heℓ : ¬ ℓ ∣ e := fun hdiv => hℓM (dvd_trans hdiv he)
  have hcop : Nat.Coprime e ℓ := (hℓ.coprime_iff_not_dvd.mpr heℓ).symm
  let L : ℕ := M / e
  let H' : Subgroup (ZMod L)ˣ := H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd he))
  let dM : (ZMod M)ˣ := CohCarrier.unitOfPrimeNotDvd hℓ hℓM
  let dL : (ZMod L)ˣ := CohCarrier.unitOfPrimeNotDvd hℓ hℓL
  have hunit : ZMod.unitsMap (Nat.div_dvd_of_dvd he) dM = dL := by
    apply Units.ext
    rw [ZMod.unitsMap_val]
    simp [dM, dL, CohCarrier.unitOfPrimeNotDvd]
    exact ZMod.cast_natCast (Nat.div_dvd_of_dvd he) ℓ
  have hdiv_mul : ∀ {n : ℕ}, e ∣ n → n * ℓ / e = (n / e) * ℓ := by
    intro n hen
    obtain ⟨k, rfl⟩ := hen
    rw [Nat.mul_assoc]
    rw [Nat.mul_div_cancel_left (k * ℓ) (Nat.pos_of_ne_zero he0)]
    rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero he0)]
  have hdivdiv : ∀ n : ℕ, (n / ℓ) / e = (n / e) / ℓ := by
    intro n
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm ℓ e]
  have hℓn_iff : ∀ n : ℕ, e ∣ n → (ℓ ∣ n ↔ ℓ ∣ n / e) := by
    intro n hen
    constructor
    · intro hℓn
      have hmul : e * (n / e) = n := Nat.mul_div_cancel' hen
      have hdvd : ℓ ∣ e * (n / e) := by rwa [hmul]
      exact hcop.symm.dvd_of_dvd_mul_left hdvd
    · intro hℓ
      have hmul : e * (n / e) = n := Nat.mul_div_cancel' hen
      have hdvd : ℓ ∣ e * (n / e) := dvd_mul_of_dvd_right hℓ e
      rwa [hmul] at hdvd
  apply ModularFormClass.eq_of_forall_qCoeff_eq
    (CuspForm.one_mem_strictPeriods_GammaH_levelLowering M H)
  intro n
  have hQ1 := qCoeff_heckeTLinH M H hℓ hℓM
    (CuspForm.raiseLevelMap M e H he 2 g) n
  have hQ2 := qCoeff_heckeTLinH L H' hℓ hℓL g (n / e)
  rw [diamond_raiseLevelMap M e H he g dM, hunit] at hQ1
  rw [qCoeff_raiseLevelMap M e H he 2 g (n * ℓ)] at hQ1
  rw [qCoeff_raiseLevelMap M e H he 2
    (CuspForm.diamondLinH (H := H') 2 dL g) (n / ℓ)] at hQ1
  rw [hQ1, qCoeff_raiseLevelMap M e H he 2
    (CuspForm.heckeTLinH (H := H') 2 hℓ hℓL g) n, hQ2]
  by_cases hen : e ∣ n
  · have he_mul : e ∣ n * ℓ := by
      obtain ⟨k, hk⟩ := hen
      exact ⟨k * ℓ, by rw [hk, Nat.mul_assoc]⟩
    rw [ite_eq_left he_mul, ite_eq_left hen, hdiv_mul hen]
    have hℓn_iff_n : ℓ ∣ n ↔ ℓ ∣ n / e := hℓn_iff n hen
    by_cases hℓn : ℓ ∣ n
    · have hℓquot : ℓ ∣ n / e := hℓn_iff_n.mp hℓn
      have hEdvd : e ∣ n / ℓ := by
        have hmul : e * (n / e) = n := Nat.mul_div_cancel' hen
        have hn_eq : n = e * (n / e) := hmul.symm
        have hdiv_eq : n / ℓ = e * ((n / e) / ℓ) := by
          conv_lhs => rw [hn_eq]
          rw [Nat.mul_div_assoc e hℓquot]
        exact ⟨(n / e) / ℓ, hdiv_eq⟩
      rw [ite_eq_left hℓn, ite_eq_left hEdvd, ite_eq_left hℓquot, hdivdiv n]
    · have hℓquot : ¬ ℓ ∣ n / e := fun h => hℓn (hℓn_iff_n.mpr h)
      rw [ite_eq_right hℓn, ite_eq_right hℓquot]
  · have he_mul : ¬ e ∣ n * ℓ := fun h => hen ((hcop.dvd_mul_right).mp h)
    have hℓn_imp : ∀ hℓn : ℓ ∣ n, ¬ e ∣ n / ℓ := by
      intro hℓn hdiv
      apply hen
      have hmul : ℓ * (n / ℓ) = n := Nat.mul_div_cancel' hℓn
      have hdvd : e ∣ ℓ * (n / ℓ) := dvd_mul_of_dvd_right hdiv ℓ
      rwa [hmul] at hdvd
    rw [ite_eq_right he_mul, ite_eq_right hen]
    by_cases hℓn : ℓ ∣ n
    · rw [ite_eq_left hℓn, ite_eq_right (hℓn_imp hℓn)]
      simp
    · rw [ite_eq_right hℓn]
      simp

/-- `T_ℓ` preserves the `Γ_H(M)` oldform space. -/
theorem heckeTLinH_oldformSpaceGammaH (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    ∀ f ∈ CuspForm.oldformSpaceGammaH M H,
      CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f ∈
        CuspForm.oldformSpaceGammaH M H := by
  classical
  intro f hf
  refine Submodule.span_induction
    (p := fun f _ => CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f ∈
      CuspForm.oldformSpaceGammaH M H)
    ?_ ?_ ?_ ?_ hf
  · intro v hv
    obtain ⟨e, he, hne, hgen⟩ := hv
    have he0 : e ≠ 0 := by
      rintro rfl
      exact NeZero.ne M (Nat.eq_zero_of_zero_dvd he)
    have hL0 : M / e ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) he)
        (Nat.pos_of_ne_zero he0)).ne'
    have : NeZero (M / e) := ⟨hL0⟩
    have hℓL : ¬ ℓ ∣ M / e :=
      fun hdiv => hℓM (dvd_trans hdiv (Nat.div_dvd_of_dvd he))
    rcases hgen with ⟨g, rfl⟩ | ⟨g, rfl⟩
    · rw [heckeTLinH_raiseLevelMap M e H he hℓ hℓM g]
      exact Submodule.subset_span
        ⟨e, he, hne, Or.inl ⟨
          CuspForm.heckeTLinH
            (H := H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd he))) 2 hℓ hℓL g, rfl⟩⟩
    · rw [heckeTLinH_includeLevelMap M e H he hℓ hℓM g]
      exact Submodule.subset_span
        ⟨e, he, hne, Or.inr ⟨
          CuspForm.heckeTLinH
            (H := H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd he))) 2 hℓ hℓL g, rfl⟩⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _hx _hy ihx ihy
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  · intro c x _hx ih
    rw [map_smul]
    exact Submodule.smul_mem _ c ih

/-- Diamond operators preserve the `Γ_H(M)` oldform space. -/
theorem diamondLinH_oldformSpaceGammaH (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (d : (ZMod M)ˣ) :
    ∀ f ∈ CuspForm.oldformSpaceGammaH M H,
      CuspForm.diamondLinH (H := H) 2 d f ∈
        CuspForm.oldformSpaceGammaH M H := by
  classical
  intro f hf
  refine Submodule.span_induction
    (p := fun f _ => CuspForm.diamondLinH (H := H) 2 d f ∈
      CuspForm.oldformSpaceGammaH M H)
    ?_ ?_ ?_ ?_ hf
  · intro v hv
    obtain ⟨e, he, hne, hgen⟩ := hv
    have he0 : e ≠ 0 := by
      rintro rfl
      exact NeZero.ne M (Nat.eq_zero_of_zero_dvd he)
    have hL0 : M / e ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) he)
        (Nat.pos_of_ne_zero he0)).ne'
    have : NeZero (M / e) := ⟨hL0⟩
    rcases hgen with ⟨g, rfl⟩ | ⟨g, rfl⟩
    · rw [diamond_raiseLevelMap M e H he g d]
      exact Submodule.subset_span
        ⟨e, he, hne, Or.inl ⟨
          CuspForm.diamondLinH
            (H := H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd he))) 2
            (ZMod.unitsMap (Nat.div_dvd_of_dvd he) d) g, rfl⟩⟩
    · rw [diamond_includeLevelMap M e H he g d]
      exact Submodule.subset_span
        ⟨e, he, hne, Or.inr ⟨
          CuspForm.diamondLinH
            (H := H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd he))) 2
            (ZMod.unitsMap (Nat.div_dvd_of_dvd he) d) g, rfl⟩⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _hx _hy ihx ihy
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  · intro c x _hx ih
    rw [map_smul]
    exact Submodule.smul_mem _ c ih

/-! ## The transported oldform and newform spaces -/

/-- The image of the `Γ_H(M)` oldform space in `FirstKind (XH M H)` under the
period-normalized dictionary. -/
noncomputable def oldformFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) :
    Submodule ℂ (FirstKind (XH M H)) :=
  Submodule.map (periodNormalizedEquiv M H).toLinearMap
    (CuspForm.oldformSpaceGammaH M H)

/-- The newform space: the orthogonal complement of the transported oldform space
in the cell Hermitian inner product. -/
noncomputable def newformFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) :
    Submodule ℂ (FirstKind (XH M H)) :=
  (oldformFirstKind M H)ᗮ

/-- Membership in the transported oldform space, read back through the dictionary. -/
theorem mem_oldformFirstKind_iff (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (x : FirstKind (XH M H)) :
    x ∈ oldformFirstKind M H ↔
      (periodNormalizedEquiv M H).symm x ∈ CuspForm.oldformSpaceGammaH M H := by
  constructor
  · intro hx
    obtain ⟨f, hf, hfx⟩ := Submodule.mem_map.mp hx
    have : (periodNormalizedEquiv M H).symm x = f := by
      apply (periodNormalizedEquiv M H).injective
      simpa using hfx.symm
    rwa [this]
  · intro hx
    exact Submodule.mem_map.mpr
      ⟨(periodNormalizedEquiv M H).symm x, hx,
        (periodNormalizedEquiv M H).apply_symm_apply x⟩

/-- The algebraic diamond operator is the dictionary transport of the classical
diamond operator. -/
@[simp] theorem diamondOpV_periodNormalizedEquiv (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (d : (ZMod M)ˣ) (f : SH M H) :
    diamondOpV (M := M) (H := H) d
        ((periodNormalizedEquiv M H).toLinearMap f) =
      (periodNormalizedEquiv M H).toLinearMap
        (CuspForm.diamondLinH (H := H) 2 d f) := by
  apply Subtype.ext
  change Differential.pullbackAlong (diamondAutXH M H d).toAlgHom
      ((periodNormalizedEquiv M H f : FirstKind (XH M H)) : Ω[XH M H⁄ℂ]) =
    ((periodNormalizedEquiv M H (CuspForm.diamondLinH (H := H) 2 d f) :
      FirstKind (XH M H)) : Ω[XH M H⁄ℂ])
  exact (diffEquiv_diamond M H d f).symm

/-- Plain-application form of `diamondOpV_periodNormalizedEquiv`. -/
@[simp] theorem diamondOpV_periodNormalizedEquiv_apply (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (d : (ZMod M)ˣ) (f : SH M H) :
    diamondOpV (M := M) (H := H) d (periodNormalizedEquiv M H f) =
      periodNormalizedEquiv M H (CuspForm.diamondLinH (H := H) 2 d f) :=
  diamondOpV_periodNormalizedEquiv M H d f

/-- `T_ℓ` preserves the transported oldform space. -/
theorem heckeTOpV_oldformFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    ∀ x ∈ oldformFirstKind M H,
      heckeTOpV (M := M) (H := H) ℓ x ∈ oldformFirstKind M H := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hx
  change heckeCorrespondenceFirstKind M H ℓ (periodNormalizedEquiv M H f) ∈
    oldformFirstKind M H
  rw [← diffEquiv_hecke_comm M H hℓ hℓM f]
  exact Submodule.mem_map.mpr
    ⟨CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f,
      heckeTLinH_oldformSpaceGammaH M H hℓ hℓM f hf, rfl⟩

/-- Diamond operators preserve the transported oldform space. -/
theorem diamondOpV_oldformFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (d : (ZMod M)ˣ) :
    ∀ x ∈ oldformFirstKind M H,
      diamondOpV (M := M) (H := H) d x ∈ oldformFirstKind M H := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hx
  rw [diamondOpV_periodNormalizedEquiv]
  exact Submodule.mem_map.mpr
    ⟨CuspForm.diamondLinH (H := H) 2 d f,
      diamondLinH_oldformSpaceGammaH M H d f hf, rfl⟩

/-- The adjoint `T_ℓ^* = T_ℓ ∘ ⟨d_ℓ⟩⁻¹` preserves the transported oldform space. -/
theorem heckeTOpV_adjoint_oldformFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    ∀ x ∈ oldformFirstKind M H,
      (heckeTOpV (M := M) (H := H) ℓ).adjoint x ∈ oldformFirstKind M H := by
  intro x hx
  rw [← LinearMap.star_eq_adjoint, heckeTOpV_star_eq (M := M) (H := H) hℓ hℓM]
  change heckeTOpV (M := M) (H := H) ℓ
      (diamondOpV (M := M) (H := H)
        (CohCarrier.unitOfPrimeNotDvd hℓ hℓM)⁻¹ x) ∈ oldformFirstKind M H
  exact heckeTOpV_oldformFirstKind M H hℓ hℓM _
    (diamondOpV_oldformFirstKind M H _ x hx)

/-- The star (adjoint) of `T_ℓ` preserves the transported oldform space. -/
theorem heckeTOpV_star_oldformFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    ∀ x ∈ oldformFirstKind M H,
      star (heckeTOpV (M := M) (H := H) ℓ) x ∈ oldformFirstKind M H := by
  intro x hx
  rw [heckeTOpV_star_eq (M := M) (H := H) hℓ hℓM]
  change heckeTOpV (M := M) (H := H) ℓ
      (diamondOpV (M := M) (H := H)
        (CohCarrier.unitOfPrimeNotDvd hℓ hℓM)⁻¹ x) ∈ oldformFirstKind M H
  exact heckeTOpV_oldformFirstKind M H hℓ hℓM _
    (diamondOpV_oldformFirstKind M H _ x hx)

/-- The adjoint of a diamond operator also preserves the transported oldform
space. -/
theorem diamondOpV_adjoint_oldformFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (d : (ZMod M)ˣ) :
    ∀ x ∈ oldformFirstKind M H,
      (diamondOpV (M := M) (H := H) d).adjoint x ∈ oldformFirstKind M H := by
  intro x hx
  rw [diamondOpV_adjoint_eq (M := M) (H := H) d]
  exact diamondOpV_oldformFirstKind M H d⁻¹ x hx

/-- The star of a diamond operator also preserves the transported oldform space. -/
theorem diamondOpV_star_oldformFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (d : (ZMod M)ˣ) :
    ∀ x ∈ oldformFirstKind M H,
      star (diamondOpV (M := M) (H := H) d) x ∈ oldformFirstKind M H := by
  intro x hx
  rw [diamondOpV_star_eq (M := M) (H := H) d]
  exact diamondOpV_oldformFirstKind M H d⁻¹ x hx

/-- If an operator and its adjoint preserve a subspace, then the operator preserves
its orthogonal complement. -/
private theorem orthogonal_preserved_of_adjoint_preserved
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    {U : Submodule ℂ E} {A : E →ₗ[ℂ] E}
    (_hA : ∀ x ∈ U, A x ∈ U)
    (hAadj : ∀ x ∈ U, A.adjoint x ∈ U) :
    ∀ x ∈ Uᗮ, A x ∈ Uᗮ := by
  intro x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro u hu
  rw [← LinearMap.adjoint_inner_left A x u]
  exact hx (A.adjoint u) (hAadj u hu)

/-- `T_ℓ` preserves the newform space. -/
theorem heckeTOpV_newformFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    ∀ x ∈ newformFirstKind M H,
      heckeTOpV (M := M) (H := H) ℓ x ∈ newformFirstKind M H := by
  intro x hx
  exact orthogonal_preserved_of_adjoint_preserved
    (heckeTOpV_oldformFirstKind M H hℓ hℓM)
    (heckeTOpV_adjoint_oldformFirstKind M H hℓ hℓM) x hx

/-- Diamond operators preserve the newform space. -/
theorem diamondOpV_newformFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (d : (ZMod M)ˣ) :
    ∀ x ∈ newformFirstKind M H,
      diamondOpV (M := M) (H := H) d x ∈ newformFirstKind M H := by
  intro x hx
  exact orthogonal_preserved_of_adjoint_preserved
    (diamondOpV_oldformFirstKind M H d)
    (diamondOpV_adjoint_oldformFirstKind M H d) x hx


/-! ## The cusp-form newform subspace and first-coefficient nonvanishing -/

/-- The preimage in `S₂(Γ_H(M))` of `newformFirstKind M H` under the period
dictionary. -/
noncomputable def newformSpaceGammaH (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) : Submodule ℂ (SH M H) :=
  (newformFirstKind M H).comap (periodNormalizedEquiv M H).toLinearMap

@[simp] theorem mem_newformSpaceGammaH_iff (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (f : SH M H) :
    f ∈ newformSpaceGammaH M H ↔
      periodNormalizedEquiv M H f ∈ newformFirstKind M H :=
  Iff.rfl

/-- The oldform and newform subspaces inside `S₂(Γ_H(M))` intersect trivially. -/
theorem oldformSpaceGammaH_inf_newformSpaceGammaH_eq_bot
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    CuspForm.oldformSpaceGammaH M H ⊓ newformSpaceGammaH M H = ⊥ := by
  apply le_antisymm
  · intro f hf
    obtain ⟨hf_old, hf_new⟩ := Submodule.mem_inf.mp hf
    have hx_old : periodNormalizedEquiv M H f ∈ oldformFirstKind M H :=
      Submodule.mem_map.mpr ⟨f, hf_old, rfl⟩
    have hx_new : periodNormalizedEquiv M H f ∈ (oldformFirstKind M H)ᗮ := hf_new
    have hx_inf : periodNormalizedEquiv M H f ∈
        oldformFirstKind M H ⊓ (oldformFirstKind M H)ᗮ :=
      Submodule.mem_inf.mpr ⟨hx_old, hx_new⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hx_inf
    have hf0 : f = 0 := by
      apply (periodNormalizedEquiv M H).injective
      simpa using hx_inf
    simp [hf0]
  · exact bot_le

private lemma qCoeff_sub_SH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (f g : SH M H) (n : ℕ) :
    ModularFormClass.qCoeff (⇑(f - g) : UpperHalfPlane → ℂ) n =
      ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) n -
        ModularFormClass.qCoeff (⇑g : UpperHalfPlane → ℂ) n := by
  simpa [FunLike.coe_sub] using
    ModularFormClass.qCoeff_sub'
      (CuspForm.one_mem_strictPeriods_GammaH_levelLowering M H) f g n

private lemma qCoeff_smul_SH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (c : ℂ) (f : SH M H) (n : ℕ) :
    ModularFormClass.qCoeff (⇑(c • f) : UpperHalfPlane → ℂ) n =
      c * ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) n := by
  simpa [FunLike.coe_smul] using
    ModularFormClass.qCoeff_const_smul'
      (CuspForm.one_mem_strictPeriods_GammaH_levelLowering M H) f c n

/-- On a cusp form which is a simultaneous eigenform for the good Hecke operators
and the diamonds, vanishing of `a₁` forces all coefficients at indices coprime to
`M` to vanish. -/
theorem qCoeff_coprime_eq_zero_of_goodHecke_eigenform_a1_eq_zero
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (f : SH M H)
    (lam : GoodPrime M → ℂ) (eps : (ZMod M)ˣ → ℂ)
    (hT : ∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
      CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f = lam ⟨ℓ, hℓ, hℓM⟩ • f)
    (hD : ∀ d : (ZMod M)ˣ,
      CuspForm.diamondLinH (H := H) 2 d f = eps d • f)
    (h1 : ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) 1 = 0) :
    ∀ n : ℕ, Nat.Coprime n M →
      ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) n = 0 := by
  classical
  have hΓ : (1 : ℝ) ∈
      ((CohCarrier.GammaH M H : Subgroup SL(2, ℤ)) :
        Subgroup (GL (Fin 2) ℝ)).strictPeriods :=
    CuspForm.one_mem_strictPeriods_GammaH_levelLowering M H
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn0 : n = 0
    · subst n
      change (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff 0 = 0
      exact CuspFormClass.qExpansion_coeff_zero (f := f) one_pos hΓ
    · by_cases hn1 : n = 1
      · subst n
        exact h1
      · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hn1
        have hpM : ¬ p ∣ M := by
          have hpcop : Nat.Coprime p M :=
            Nat.Coprime.coprime_dvd_left hpdvd hn
          exact (hp.coprime_iff_not_dvd).mp hpcop
        obtain ⟨m, hm⟩ := hpdvd
        have hmpos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with hm0 | hpos
          · subst m
            rw [mul_zero] at hm
            exact (hn0 hm).elim
          · exact hpos
        have hmlt : m < n := by
          rw [hm]
          exact lt_mul_of_one_lt_left hmpos hp.one_lt
        have hmdvd : m ∣ n := ⟨p, by rw [hm, mul_comm]⟩
        have hmcop : Nat.Coprime m M :=
          Nat.Coprime.coprime_dvd_left hmdvd hn
        have hcoeff_m : ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) m = 0 :=
          ih m hmlt hmcop
        have hzero_all : ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) n = 0 := by
          have : NeZero p := ⟨hp.ne_zero⟩
          have heig : ModularFormClass.qCoeff
              (⇑(CuspForm.heckeTLinH (H := H) 2 hp hpM f) : UpperHalfPlane → ℂ) m =
              lam ⟨p, hp, hpM⟩ *
                ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) m := by
            have h := congrArg (fun g : SH M H =>
              ModularFormClass.qCoeff (⇑g : UpperHalfPlane → ℂ) m) (hT p hp hpM)
            rw [qCoeff_smul_SH M H (lam ⟨p, hp, hpM⟩) f m] at h
            exact h
          rw [qCoeff_heckeTLinH M H hp hpM f m, hcoeff_m, mul_zero] at heig
          have hsecond : (p : ℂ) *
              (if p ∣ m then
                ModularFormClass.qCoeff
                  (⇑(CuspForm.diamondLinH (H := H) 2
                    (CohCarrier.unitOfPrimeNotDvd hp hpM) f) :
                    UpperHalfPlane → ℂ) (m / p)
              else 0) = 0 := by
            by_cases hpm : p ∣ m
            · rw [ite_eq_left hpm]
              have hDq : ModularFormClass.qCoeff
                  (⇑(CuspForm.diamondLinH (H := H) 2
                    (CohCarrier.unitOfPrimeNotDvd hp hpM) f) :
                    UpperHalfPlane → ℂ) (m / p) =
                  eps (CohCarrier.unitOfPrimeNotDvd hp hpM) *
                    ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) (m / p) := by
                have h := congrArg (fun g : SH M H =>
                  ModularFormClass.qCoeff (⇑g : UpperHalfPlane → ℂ) (m / p))
                  (hD (CohCarrier.unitOfPrimeNotDvd hp hpM))
                rw [qCoeff_smul_SH M H (eps (CohCarrier.unitOfPrimeNotDvd hp hpM)) f (m / p)] at h
                exact h
              have hdivcop : Nat.Coprime (m / p) M :=
                Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hpm) hmcop
              have hdivlt : m / p < n :=
                lt_of_le_of_lt (Nat.div_le_self m p) hmlt
              have hcoeff_div : ModularFormClass.qCoeff
                  (⇑f : UpperHalfPlane → ℂ) (m / p) = 0 :=
                ih (m / p) hdivlt hdivcop
              rw [hDq, hcoeff_div, mul_zero, mul_zero]
            · rw [ite_eq_right hpm, mul_zero]
          rw [hsecond, add_zero] at heig
          have hmp : m * p = n := by
            rw [mul_comm, ← hm]
          rwa [hmp] at heig
        exact hzero_all

/-- A nonzero simultaneous good-Hecke eigenform in the newform subspace has
nonzero first coefficient. -/
theorem qCoeff_one_ne_zero_of_eigenform_newform
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (f : SH M H)
    (hf_new : f ∈ newformSpaceGammaH M H)
    (lam : GoodPrime M → ℂ) (eps : (ZMod M)ˣ → ℂ)
    (hT : ∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
      CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f = lam ⟨ℓ, hℓ, hℓM⟩ • f)
    (hD : ∀ d : (ZMod M)ˣ,
      CuspForm.diamondLinH (H := H) 2 d f = eps d • f)
    (hf0 : f ≠ 0) :
    ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) 1 ≠ 0 := by
  intro h1
  have hzero := qCoeff_coprime_eq_zero_of_goodHecke_eigenform_a1_eq_zero
    M H f lam eps hT hD h1
  have hfold := CuspForm.atkinLehner_oldform_gammaH_of_qCoeff_coprime_eq_zero H f hzero
  have hx_old : periodNormalizedEquiv M H f ∈ oldformFirstKind M H :=
    Submodule.mem_map.mpr ⟨f, hfold, rfl⟩
  have hx_new : periodNormalizedEquiv M H f ∈ newformFirstKind M H := hf_new
  have hx_inf : periodNormalizedEquiv M H f ∈
      oldformFirstKind M H ⊓ (oldformFirstKind M H)ᗮ :=
    Submodule.mem_inf.mpr ⟨hx_old, hx_new⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hx_inf
  have hfzero : f = 0 := by
    apply (periodNormalizedEquiv M H).injective
    simpa using hx_inf
  exact hf0 hfzero

/-- Two simultaneous good-Hecke eigenforms in the newform subspace with the same
eigenvalues are scalar multiples of each other. -/
theorem eq_smul_of_eigenform_newform
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (f g : SH M H)
    (hf_new : f ∈ newformSpaceGammaH M H)
    (hg_new : g ∈ newformSpaceGammaH M H)
    (lam : GoodPrime M → ℂ) (eps : (ZMod M)ˣ → ℂ)
    (hfT : ∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
      CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f = lam ⟨ℓ, hℓ, hℓM⟩ • f)
    (hfD : ∀ d : (ZMod M)ˣ,
      CuspForm.diamondLinH (H := H) 2 d f = eps d • f)
    (hgT : ∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
      CuspForm.heckeTLinH (H := H) 2 hℓ hℓM g = lam ⟨ℓ, hℓ, hℓM⟩ • g)
    (hgD : ∀ d : (ZMod M)ˣ,
      CuspForm.diamondLinH (H := H) 2 d g = eps d • g)
    (hf0 : f ≠ 0) :
    ∃ c : ℂ, g = c • f := by
  classical
  have hΓ : (1 : ℝ) ∈
      ((CohCarrier.GammaH M H : Subgroup SL(2, ℤ)) :
        Subgroup (GL (Fin 2) ℝ)).strictPeriods :=
    CuspForm.one_mem_strictPeriods_GammaH_levelLowering M H
  have hf1 : ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) 1 ≠ 0 :=
    qCoeff_one_ne_zero_of_eigenform_newform M H f hf_new lam eps hfT hfD hf0
  let c : ℂ := ModularFormClass.qCoeff (⇑g : UpperHalfPlane → ℂ) 1 /
    ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) 1
  have hh_new : g - c • f ∈ newformSpaceGammaH M H :=
    Submodule.sub_mem _ hg_new (Submodule.smul_mem _ c hf_new)
  have hhT : ∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
      CuspForm.heckeTLinH (H := H) 2 hℓ hℓM (g - c • f) =
        lam ⟨ℓ, hℓ, hℓM⟩ • (g - c • f) := by
    intro ℓ _ hℓ hℓM
    calc
      CuspForm.heckeTLinH (H := H) 2 hℓ hℓM (g - c • f)
          = CuspForm.heckeTLinH (H := H) 2 hℓ hℓM g -
              c • CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f := by
            rw [map_sub, map_smul]
      _ = lam ⟨ℓ, hℓ, hℓM⟩ • g - c • (lam ⟨ℓ, hℓ, hℓM⟩ • f) := by
            rw [hgT ℓ hℓ hℓM, hfT ℓ hℓ hℓM]
      _ = lam ⟨ℓ, hℓ, hℓM⟩ • (g - c • f) := by
            rw [smul_sub, smul_smul, smul_smul, mul_comm]
  have hhD : ∀ d : (ZMod M)ˣ,
      CuspForm.diamondLinH (H := H) 2 d (g - c • f) =
        eps d • (g - c • f) := by
    intro d
    calc
      CuspForm.diamondLinH (H := H) 2 d (g - c • f)
          = CuspForm.diamondLinH (H := H) 2 d g -
              c • CuspForm.diamondLinH (H := H) 2 d f := by
            rw [map_sub, map_smul]
      _ = eps d • g - c • (eps d • f) := by
            rw [hgD d, hfD d]
      _ = eps d • (g - c • f) := by
            rw [smul_sub, smul_smul, smul_smul, mul_comm]
  have hh_a1 : ModularFormClass.qCoeff (⇑(g - c • f) : UpperHalfPlane → ℂ) 1 = 0 := by
    rw [qCoeff_sub_SH M H g (c • f) 1, qCoeff_smul_SH M H c f 1]
    have hcf : c * ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) 1 =
        ModularFormClass.qCoeff (⇑g : UpperHalfPlane → ℂ) 1 := by
      dsimp [c]
      field_simp [hf1]
    rw [hcf, sub_self]
  have hhzero : g - c • f = 0 := by
    by_contra hhne
    have h := qCoeff_one_ne_zero_of_eigenform_newform M H (g - c • f)
      hh_new lam eps hhT hhD hhne
    exact h hh_a1
  refine ⟨c, ?_⟩
  exact sub_eq_zero.mp hhzero

/-- Normalized eigenforms in the newform subspace are unique. -/
theorem eq_of_eigenform_newform_qCoeff_one_eq_one
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (f g : SH M H)
    (hf_new : f ∈ newformSpaceGammaH M H)
    (hg_new : g ∈ newformSpaceGammaH M H)
    (lam : GoodPrime M → ℂ) (eps : (ZMod M)ˣ → ℂ)
    (hfT : ∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
      CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f = lam ⟨ℓ, hℓ, hℓM⟩ • f)
    (hfD : ∀ d : (ZMod M)ˣ,
      CuspForm.diamondLinH (H := H) 2 d f = eps d • f)
    (hgT : ∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
      CuspForm.heckeTLinH (H := H) 2 hℓ hℓM g = lam ⟨ℓ, hℓ, hℓM⟩ • g)
    (hgD : ∀ d : (ZMod M)ˣ,
      CuspForm.diamondLinH (H := H) 2 d g = eps d • g)
    (hf0 : f ≠ 0)
    (hf1 : ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) 1 = 1)
    (hg1 : ModularFormClass.qCoeff (⇑g : UpperHalfPlane → ℂ) 1 = 1) :
    f = g := by
  classical
  have hΓ : (1 : ℝ) ∈
      ((CohCarrier.GammaH M H : Subgroup SL(2, ℤ)) :
        Subgroup (GL (Fin 2) ℝ)).strictPeriods :=
    CuspForm.one_mem_strictPeriods_GammaH_levelLowering M H
  obtain ⟨c, hc⟩ := eq_smul_of_eigenform_newform M H f g hf_new hg_new
    lam eps hfT hfD hgT hgD hf0
  have hc1 : c = 1 := by
    have hq := congrArg (fun h : SH M H =>
      ModularFormClass.qCoeff (⇑h : UpperHalfPlane → ℂ) 1) hc
    rw [qCoeff_smul_SH M H c f 1, hf1, hg1] at hq
    simpa using hq.symm
  rw [hc, hc1, one_smul]

/-- `U_q f` for a newform eigenform `f` is again a newform eigenform with the
same good-Hecke eigenvalues, provided it remains in the newform subspace. -/
theorem heckeULinH_eigenform_of_newform
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (f : SH M H)
    (lam : GoodPrime M → ℂ) (eps : (ZMod M)ˣ → ℂ)
    (hfT : ∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
      CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f = lam ⟨ℓ, hℓ, hℓM⟩ • f)
    (hfD : ∀ d : (ZMod M)ˣ,
      CuspForm.diamondLinH (H := H) 2 d f = eps d • f)
    {q : ℕ} (hq : q.Prime) (hqM : q ∣ M) :
    (∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
      CuspForm.heckeTLinH (H := H) 2 hℓ hℓM
          (CuspForm.heckeULinH (H := H) 2 q f) =
        lam ⟨ℓ, hℓ, hℓM⟩ • CuspForm.heckeULinH (H := H) 2 q f) ∧
    (∀ d : (ZMod M)ˣ,
      CuspForm.diamondLinH (H := H) 2 d
          (CuspForm.heckeULinH (H := H) 2 q f) =
        eps d • CuspForm.heckeULinH (H := H) 2 q f) := by
  constructor
  · intro ℓ _ hℓ hℓM
    calc
      CuspForm.heckeTLinH (H := H) 2 hℓ hℓM
          (CuspForm.heckeULinH (H := H) 2 q f)
          = CuspForm.heckeULinH (H := H) 2 q
              (CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f) :=
            CuspForm.heckeU_comm_heckeT M H hℓ hℓM hq hqM f
      _ = CuspForm.heckeULinH (H := H) 2 q (lam ⟨ℓ, hℓ, hℓM⟩ • f) := by
            rw [hfT ℓ hℓ hℓM]
      _ = lam ⟨ℓ, hℓ, hℓM⟩ • CuspForm.heckeULinH (H := H) 2 q f := by
            rw [map_smul]
  · intro d
    calc
      CuspForm.diamondLinH (H := H) 2 d
          (CuspForm.heckeULinH (H := H) 2 q f)
          = CuspForm.heckeULinH (H := H) 2 q
              (CuspForm.diamondLinH (H := H) 2 d f) :=
            (CuspForm.heckeU_comm_diamond M H 2 hq hqM d f).symm
      _ = CuspForm.heckeULinH (H := H) 2 q (eps d • f) := by
            rw [hfD d]
      _ = eps d • CuspForm.heckeULinH (H := H) 2 q f := by
            rw [map_smul]

/-- The adjoint of the restriction of an operator to an invariant subspace is
the restriction of the ambient adjoint. -/
private lemma restrict_adjoint_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    {W : Submodule ℂ E} {A : E →ₗ[ℂ] E}
    (hA : ∀ x ∈ W, A x ∈ W) (hAadj : ∀ x ∈ W, A.adjoint x ∈ W) :
    (A.restrict hA).adjoint = A.adjoint.restrict hAadj := by
  symm
  apply (LinearMap.eq_adjoint_iff (A.adjoint.restrict hAadj) (A.restrict hA)).mpr
  intro x y
  change (⟪(A.adjoint (x : E) : E), (y : E)⟫_ℂ) =
    (⟪(x : E), (A (y : E) : E)⟫_ℂ)
  exact LinearMap.adjoint_inner_left A (y : E) (x : E)

private lemma diamondOpV_comm (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (d e : (ZMod M)ˣ) :
    (diamondOpV (M := M) (H := H) d).comp
        (diamondOpV (M := M) (H := H) e) =
      (diamondOpV (M := M) (H := H) e).comp
        (diamondOpV (M := M) (H := H) d) := by
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := (periodNormalizedEquiv M H).surjective x
  simp only [LinearMap.comp_apply, diamondOpV_periodNormalizedEquiv_apply]
  have h := LinearMap.congr_fun (CuspForm.diamondLinH_comm M H d e) f
  change periodNormalizedEquiv M H
      (CuspForm.diamondLinH (H := H) 2 d
        (CuspForm.diamondLinH (H := H) 2 e f)) =
    periodNormalizedEquiv M H
      (CuspForm.diamondLinH (H := H) 2 e
        (CuspForm.diamondLinH (H := H) 2 d f))
  exact congrArg (periodNormalizedEquiv M H) (by simpa [LinearMap.comp_apply] using h)

private lemma heckeTOpV_comm_diamond (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) (d : (ZMod M)ˣ) :
    (heckeTOpV (M := M) (H := H) ℓ).comp
        (diamondOpV (M := M) (H := H) d) =
      (diamondOpV (M := M) (H := H) d).comp
        (heckeTOpV (M := M) (H := H) ℓ) := by
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := (periodNormalizedEquiv M H).surjective x
  simp only [LinearMap.comp_apply]
  rw [diamondOpV_periodNormalizedEquiv_apply]
  have hf : heckeTOpV (M := M) (H := H) ℓ
      (periodNormalizedEquiv M H (CuspForm.diamondLinH (H := H) 2 d f)) =
      periodNormalizedEquiv M H
        (CuspForm.heckeTLinH (H := H) 2 hℓ hℓM
          (CuspForm.diamondLinH (H := H) 2 d f)) :=
    (diffEquiv_hecke_comm M H hℓ hℓM
      (CuspForm.diamondLinH (H := H) 2 d f)).symm
  have hf' : heckeTOpV (M := M) (H := H) ℓ (periodNormalizedEquiv M H f) =
      periodNormalizedEquiv M H
        (CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f) :=
    (diffEquiv_hecke_comm M H hℓ hℓM f).symm
  rw [hf]
  change periodNormalizedEquiv M H
      (CuspForm.heckeTLinH (H := H) 2 hℓ hℓM
        (CuspForm.diamondLinH (H := H) 2 d f)) =
    diamondOpV (M := M) (H := H) d
      (heckeTOpV (M := M) (H := H) ℓ (periodNormalizedEquiv M H f))
  rw [hf', diamondOpV_periodNormalizedEquiv_apply]
  exact congrArg (periodNormalizedEquiv M H)
    (CuspForm.heckeTLinH_comm_diamond M H 2 hℓ hℓM d f)

private lemma heckeTOpV_comm_heckeTOpV (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) {ℓ m : ℕ} [NeZero ℓ] [NeZero m]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) (hm : m.Prime) (hmM : ¬ m ∣ M) :
    (heckeTOpV (M := M) (H := H) ℓ).comp
        (heckeTOpV (M := M) (H := H) m) =
      (heckeTOpV (M := M) (H := H) m).comp
        (heckeTOpV (M := M) (H := H) ℓ) := by
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := (periodNormalizedEquiv M H).surjective x
  simp only [LinearMap.comp_apply]
  have hℓf : heckeTOpV (M := M) (H := H) ℓ (periodNormalizedEquiv M H f) =
      periodNormalizedEquiv M H
        (CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f) :=
    (diffEquiv_hecke_comm M H hℓ hℓM f).symm
  have hmf : heckeTOpV (M := M) (H := H) m (periodNormalizedEquiv M H f) =
      periodNormalizedEquiv M H
        (CuspForm.heckeTLinH (H := H) 2 hm hmM f) :=
    (diffEquiv_hecke_comm M H hm hmM f).symm
  rw [hmf]
  have hL : heckeTOpV (M := M) (H := H) ℓ
      (periodNormalizedEquiv M H (CuspForm.heckeTLinH (H := H) 2 hm hmM f)) =
      periodNormalizedEquiv M H
        (CuspForm.heckeTLinH (H := H) 2 hℓ hℓM
          (CuspForm.heckeTLinH (H := H) 2 hm hmM f)) :=
    (diffEquiv_hecke_comm M H hℓ hℓM
      (CuspForm.heckeTLinH (H := H) 2 hm hmM f)).symm
  rw [hℓf]
  have hR : heckeTOpV (M := M) (H := H) m
      (periodNormalizedEquiv M H (CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f)) =
      periodNormalizedEquiv M H
        (CuspForm.heckeTLinH (H := H) 2 hm hmM
          (CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f)) :=
    (diffEquiv_hecke_comm M H hm hmM
      (CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f)).symm
  rw [hL, hR]
  exact congrArg (periodNormalizedEquiv M H).toLinearMap
    (CuspForm.heckeTLinH_comm_heckeTLinH M H hℓ hℓM hm hmM f)

private lemma genOp_comm_eq (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (g h : GenIdx M) :
    (genOp (M := M) (H := H) g).comp (genOp (M := M) (H := H) h) =
      (genOp (M := M) (H := H) h).comp (genOp (M := M) (H := H) g) := by
  rcases g with ⟨ℓ, hℓ⟩ | d <;> rcases h with ⟨m, hm⟩ | e
  · have : NeZero ℓ := ⟨hℓ.1.ne_zero⟩
    have : NeZero m := ⟨hm.1.ne_zero⟩
    simpa [genOp] using heckeTOpV_comm_heckeTOpV M H hℓ.1 hℓ.2 hm.1 hm.2
  · have : NeZero ℓ := ⟨hℓ.1.ne_zero⟩
    simpa [genOp] using heckeTOpV_comm_diamond M H hℓ.1 hℓ.2 e
  · have : NeZero m := ⟨hm.1.ne_zero⟩
    simpa [genOp] using (heckeTOpV_comm_diamond M H hm.1 hm.2 d).symm
  · simpa [genOp] using diamondOpV_comm M H d e

private lemma genOp_star_comm_eq (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (g h : GenIdx M) :
    (star (genOp (M := M) (H := H) g)).comp (genOp (M := M) (H := H) h) =
      (genOp (M := M) (H := H) h).comp
        (star (genOp (M := M) (H := H) g)) := by
  rcases g with ⟨ℓ, hℓ⟩ | d
  · have hstar : star (genOp (M := M) (H := H) (Sum.inl ⟨ℓ, hℓ⟩)) =
        (genOp (M := M) (H := H) (Sum.inl ⟨ℓ, hℓ⟩)).comp
          (genOp (M := M) (H := H)
            (Sum.inr (CohCarrier.unitOfPrimeNotDvd hℓ.1 hℓ.2)⁻¹)) := by
      have : NeZero ℓ := ⟨hℓ.1.ne_zero⟩
      simpa [genOp] using heckeTOpV_star_eq (M := M) (H := H) hℓ.1 hℓ.2
    rw [hstar]
    have hcommA := genOp_comm_eq M H (Sum.inl ⟨ℓ, hℓ⟩) h
    have hcommB := genOp_comm_eq M H
      (Sum.inr (CohCarrier.unitOfPrimeNotDvd hℓ.1 hℓ.2)⁻¹) h
    calc
      ((genOp (M := M) (H := H) (Sum.inl ⟨ℓ, hℓ⟩)).comp
          (genOp (M := M) (H := H)
            (Sum.inr (CohCarrier.unitOfPrimeNotDvd hℓ.1 hℓ.2)⁻¹))).comp
            (genOp (M := M) (H := H) h)
          = (genOp (M := M) (H := H) (Sum.inl ⟨ℓ, hℓ⟩)).comp
              ((genOp (M := M) (H := H)
                (Sum.inr (CohCarrier.unitOfPrimeNotDvd hℓ.1 hℓ.2)⁻¹)).comp
                (genOp (M := M) (H := H) h)) := by
            rw [LinearMap.comp_assoc]
      _ = (genOp (M := M) (H := H) (Sum.inl ⟨ℓ, hℓ⟩)).comp
            ((genOp (M := M) (H := H) h).comp
              (genOp (M := M) (H := H)
                (Sum.inr (CohCarrier.unitOfPrimeNotDvd hℓ.1 hℓ.2)⁻¹))) := by
            rw [hcommB]
      _ = ((genOp (M := M) (H := H) (Sum.inl ⟨ℓ, hℓ⟩)).comp
            (genOp (M := M) (H := H) h)).comp
              (genOp (M := M) (H := H)
                (Sum.inr (CohCarrier.unitOfPrimeNotDvd hℓ.1 hℓ.2)⁻¹)) := by
            rw [LinearMap.comp_assoc]
      _ = ((genOp (M := M) (H := H) h).comp
            (genOp (M := M) (H := H) (Sum.inl ⟨ℓ, hℓ⟩))).comp
              (genOp (M := M) (H := H)
                (Sum.inr (CohCarrier.unitOfPrimeNotDvd hℓ.1 hℓ.2)⁻¹)) := by
            rw [hcommA]
      _ = (genOp (M := M) (H := H) h).comp
            ((genOp (M := M) (H := H) (Sum.inl ⟨ℓ, hℓ⟩)).comp
              (genOp (M := M) (H := H)
                (Sum.inr (CohCarrier.unitOfPrimeNotDvd hℓ.1 hℓ.2)⁻¹))) := by
            rw [LinearMap.comp_assoc]
  · have hstar : star (genOp (M := M) (H := H) (Sum.inr d)) =
        genOp (M := M) (H := H) (Sum.inr d⁻¹) := by
      simpa [genOp] using diamondOpV_star_eq (M := M) (H := H) d
    rw [hstar]
    simpa [genOp] using genOp_comm_eq M H (Sum.inr d⁻¹) h

theorem genOp_newformFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (g : GenIdx M) :
    ∀ x ∈ newformFirstKind M H,
      genOp (M := M) (H := H) g x ∈ newformFirstKind M H := by
  rcases g with ⟨ℓ, hℓ⟩ | d
  · have : NeZero ℓ := ⟨hℓ.1.ne_zero⟩
    exact heckeTOpV_newformFirstKind M H hℓ.1 hℓ.2
  · exact diamondOpV_newformFirstKind M H d

private theorem genOp_star_newformFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (g : GenIdx M) :
    ∀ x ∈ newformFirstKind M H,
      star (genOp (M := M) (H := H) g) x ∈ newformFirstKind M H := by
  intro x hx
  rcases g with ⟨ℓ, hℓ⟩ | d
  · have : NeZero ℓ := ⟨hℓ.1.ne_zero⟩
    change star (heckeTOpV (M := M) (H := H) ℓ) x ∈ newformFirstKind M H
    rw [heckeTOpV_star_eq (M := M) (H := H) hℓ.1 hℓ.2]
    change heckeTOpV (M := M) (H := H) ℓ
      (diamondOpV (M := M) (H := H)
        (CohCarrier.unitOfPrimeNotDvd hℓ.1 hℓ.2)⁻¹ x) ∈ newformFirstKind M H
    exact heckeTOpV_newformFirstKind M H hℓ.1 hℓ.2 _
      (diamondOpV_newformFirstKind M H _ x hx)
  · change star (diamondOpV (M := M) (H := H) d) x ∈ newformFirstKind M H
    rw [diamondOpV_star_eq (M := M) (H := H) d]
    exact diamondOpV_newformFirstKind M H d⁻¹ x hx

private theorem genOp_adjoint_newformFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (g : GenIdx M) :
    ∀ x ∈ newformFirstKind M H,
      (genOp (M := M) (H := H) g).adjoint x ∈ newformFirstKind M H := by
  intro x hx
  rw [← LinearMap.star_eq_adjoint]
  exact genOp_star_newformFirstKind M H g x hx

/-- The restriction of the good Hecke/diamond operator to `newformFirstKind`. -/
noncomputable def newformGenOp (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (g : GenIdx M) :
    newformFirstKind M H →ₗ[ℂ] newformFirstKind M H :=
  (genOp (M := M) (H := H) g).restrict (genOp_newformFirstKind M H g)

private lemma newformGenOp_commute (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (g h : GenIdx M) :
    Commute (newformGenOp M H g) (newformGenOp M H h) := by
  rw [Commute]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change genOp (M := M) (H := H) g
      (genOp (M := M) (H := H) h (x : FirstKind (XH M H))) =
    genOp (M := M) (H := H) h
      (genOp (M := M) (H := H) g (x : FirstKind (XH M H)))
  exact congrArg
    (fun L : FirstKind (XH M H) →ₗ[ℂ] FirstKind (XH M H) =>
      L (x : FirstKind (XH M H)))
    (genOp_comm_eq M H g h)

private lemma newformGenOp_star_commute (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (g h : GenIdx M) :
    Commute (star (newformGenOp M H g)) (newformGenOp M H h) := by
  have hstar_eq : star (newformGenOp M H g) =
      (star (genOp (M := M) (H := H) g)).restrict
        (genOp_star_newformFirstKind M H g) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (star ((genOp (M := M) (H := H) g).restrict
        (genOp_newformFirstKind M H g))) x =
      (star (genOp (M := M) (H := H) g)) (x : FirstKind (XH M H))
    rw [LinearMap.star_eq_adjoint]
    change (LinearMap.adjoint ((genOp (M := M) (H := H) g).restrict
        (genOp_newformFirstKind M H g))) x =
      (star (genOp (M := M) (H := H) g)) (x : FirstKind (XH M H))
    have hadj := LinearMap.congr_fun
      (restrict_adjoint_eq (genOp_newformFirstKind M H g)
        (genOp_adjoint_newformFirstKind M H g)) x
    rw [hadj]
    change ((genOp (M := M) (H := H) g).adjoint)
        (x : FirstKind (XH M H)) =
      (star (genOp (M := M) (H := H) g)) (x : FirstKind (XH M H))
    rw [LinearMap.star_eq_adjoint]
  rw [hstar_eq, Commute]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (star (genOp (M := M) (H := H) g))
      (genOp (M := M) (H := H) h (x : FirstKind (XH M H))) =
    genOp (M := M) (H := H) h
      ((star (genOp (M := M) (H := H) g)) (x : FirstKind (XH M H)))
  exact congrArg
    (fun L : FirstKind (XH M H) →ₗ[ℂ] FirstKind (XH M H) =>
      L (x : FirstKind (XH M H)))
    (genOp_star_comm_eq M H g h)

/-- A simultaneous orthonormal eigenbasis of the good Hecke and diamond operators
on the newform subspace. -/
theorem exists_orthonormalBasis_newformFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) :
    ∃ (b : OrthonormalBasis
        (Fin (Module.finrank ℂ (newformFirstKind M H))) ℂ
        (newformFirstKind M H))
      (χ : GenIdx M → Fin (Module.finrank ℂ (newformFirstKind M H)) → ℂ),
      ∀ (g : GenIdx M) (j : Fin (Module.finrank ℂ (newformFirstKind M H))),
        newformGenOp M H g (b j) = χ g j • b j := by
  classical
  exact exists_orthonormalBasis_common_eigen
    (T := newformGenOp M H)
    (fun g h _ => newformGenOp_commute M H g h)
    (fun g h => newformGenOp_star_commute M H g h)

/-- A simultaneous eigenvector of the good Hecke/diamond correspondence operators
in `newformFirstKind` pulls back to a simultaneous eigenform in `S₂^new`. -/
theorem eigenform_of_genOp_eigenvector_newformFirstKind
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (f : SH M H) (x : FirstKind (XH M H))
    (hEf : periodNormalizedEquiv M H f = x)
    (hx : x ∈ newformFirstKind M H)
    (χ : GenIdx M → ℂ)
    (hxE : ∀ g : GenIdx M,
      genOp (M := M) (H := H) g x = χ g • x) :
    f ∈ newformSpaceGammaH M H ∧
      (∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
        CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f =
          χ (Sum.inl ⟨ℓ, hℓ, hℓM⟩) • f) ∧
      (∀ d : (ZMod M)ˣ,
        CuspForm.diamondLinH (H := H) 2 d f = χ (Sum.inr d) • f) := by
  classical
  have hf_new : f ∈ newformSpaceGammaH M H := by
    rw [mem_newformSpaceGammaH_iff, hEf]
    exact hx
  refine ⟨hf_new, ?_, ?_⟩
  · intro ℓ _ hℓ hℓM
    apply (periodNormalizedEquiv M H).injective
    rw [map_smul]
    change periodNormalizedEquiv M H
        (CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f) =
      χ (Sum.inl ⟨ℓ, hℓ, hℓM⟩) • periodNormalizedEquiv M H f
    rw [diffEquiv_hecke_comm M H hℓ hℓM f]
    change heckeTOpV (M := M) (H := H) ℓ (periodNormalizedEquiv M H f) =
      χ (Sum.inl ⟨ℓ, hℓ, hℓM⟩) • periodNormalizedEquiv M H f
    rw [hEf]
    have h := hxE (Sum.inl ⟨ℓ, hℓ, hℓM⟩)
    change heckeTOpV (M := M) (H := H) ℓ x =
      χ (Sum.inl ⟨ℓ, hℓ, hℓM⟩) • x at h
    exact h
  · intro d
    apply (periodNormalizedEquiv M H).injective
    rw [map_smul]
    change periodNormalizedEquiv M H
        (CuspForm.diamondLinH (H := H) 2 d f) =
      χ (Sum.inr d) • periodNormalizedEquiv M H f
    rw [← diamondOpV_periodNormalizedEquiv_apply M H d f, hEf]
    have h := hxE (Sum.inr d)
    change diamondOpV (M := M) (H := H) d x = χ (Sum.inr d) • x at h
    exact h

/-- Multiplicity one on `newformFirstKind`: two simultaneous eigenvectors with the
same character are proportional. -/
theorem eq_smul_of_eigenvector_newformFirstKind
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (x y : FirstKind (XH M H))
    (hx : x ∈ newformFirstKind M H)
    (hy : y ∈ newformFirstKind M H)
    (χ : GenIdx M → ℂ)
    (hxE : ∀ g : GenIdx M,
      genOp (M := M) (H := H) g x = χ g • x)
    (hyE : ∀ g : GenIdx M,
      genOp (M := M) (H := H) g y = χ g • y)
    (hx0 : x ≠ 0) :
    ∃ c : ℂ, y = c • x := by
  classical
  let f : SH M H := (periodNormalizedEquiv M H).symm x
  let g : SH M H := (periodNormalizedEquiv M H).symm y
  have hEf : periodNormalizedEquiv M H f = x := by
    dsimp [f]
    exact (periodNormalizedEquiv M H).apply_symm_apply x
  have hEg : periodNormalizedEquiv M H g = y := by
    dsimp [g]
    exact (periodNormalizedEquiv M H).apply_symm_apply y
  have hf0 : f ≠ 0 := by
    intro hf
    apply hx0
    rw [← hEf, hf, map_zero]
  have hfe := eigenform_of_genOp_eigenvector_newformFirstKind M H f x hEf hx χ hxE
  have hge := eigenform_of_genOp_eigenvector_newformFirstKind M H g y hEg hy χ hyE
  obtain ⟨hf_new, hfT, hfD⟩ := hfe
  obtain ⟨hg_new, hgT, hgD⟩ := hge
  let lam : GoodPrime M → ℂ := fun ℓ => χ (Sum.inl ℓ)
  let eps : (ZMod M)ˣ → ℂ := fun d => χ (Sum.inr d)
  obtain ⟨c, hc⟩ := eq_smul_of_eigenform_newform M H f g hf_new hg_new
    lam eps hfT hfD hgT hgD hf0
  refine ⟨c, ?_⟩
  calc
    y = periodNormalizedEquiv M H g := hEg.symm
    _ = periodNormalizedEquiv M H (c • f) := by rw [hc]
    _ = c • periodNormalizedEquiv M H f := by rw [map_smul]
    _ = c • x := by rw [hEf]

/-- The span of the normalized newform vectors in `S₂(Γ_H(M))`. -/
noncomputable def normalizedNewformSpan (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) : Submodule ℂ (SH M H) :=
  Submodule.span ℂ {g : SH M H | g ∈ newformSpaceGammaH M H ∧
    ModularFormClass.qCoeff (⇑g : UpperHalfPlane → ℂ) 1 = 1}

/-- The normalized newform vectors span the newform subspace. -/
theorem normalizedNewformSpan_eq_newformSpaceGammaH (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) :
    normalizedNewformSpan M H = newformSpaceGammaH M H := by
  classical
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    intro g hg
    exact hg.1
  · intro f hf
    obtain ⟨b, χ, hχ⟩ := exists_orthonormalBasis_newformFirstKind M H
    let x : newformFirstKind M H := ⟨periodNormalizedEquiv M H f, hf⟩
    let fj : Fin (Module.finrank ℂ (newformFirstKind M H)) → SH M H :=
      fun j => (periodNormalizedEquiv M H).symm (b j : FirstKind (XH M H))
    have hfj_prop : ∀ j : Fin (Module.finrank ℂ (newformFirstKind M H)),
        fj j ∈ newformSpaceGammaH M H ∧
          (∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
            CuspForm.heckeTLinH (H := H) 2 hℓ hℓM (fj j) =
              χ (Sum.inl ⟨ℓ, hℓ, hℓM⟩) j • fj j) ∧
          (∀ d : (ZMod M)ˣ,
            CuspForm.diamondLinH (H := H) 2 d (fj j) =
              χ (Sum.inr d) j • fj j) := by
      intro j
      have hEfj : periodNormalizedEquiv M H (fj j) =
          (b j : FirstKind (XH M H)) := by
        dsimp [fj]
        exact (periodNormalizedEquiv M H).apply_symm_apply _
      have hEj : ∀ g : GenIdx M,
          genOp (M := M) (H := H) g (b j : FirstKind (XH M H)) =
            χ g j • (b j : FirstKind (XH M H)) := by
        intro g
        have h := congrArg
          (fun w : newformFirstKind M H => (w : FirstKind (XH M H))) (hχ g j)
        simpa [newformGenOp] using h
      exact eigenform_of_genOp_eigenvector_newformFirstKind M H (fj j)
        (b j : FirstKind (XH M H)) hEfj (b j).2 (fun g => χ g j) hEj
    have hfj0 : ∀ j : Fin (Module.finrank ℂ (newformFirstKind M H)),
        fj j ≠ 0 := by
      intro j hj0
      have hEfj : periodNormalizedEquiv M H (fj j) =
          (b j : FirstKind (XH M H)) := by
        dsimp [fj]
        exact (periodNormalizedEquiv M H).apply_symm_apply _
      have hbj0 : (b j : FirstKind (XH M H)) = 0 := by
        rw [← hEfj, hj0, map_zero]
      have hnorm := b.orthonormal.1 j
      have hbj0_sub : b j = 0 := Subtype.ext hbj0
      rw [hbj0_sub] at hnorm
      simp at hnorm
    let a1 : Fin (Module.finrank ℂ (newformFirstKind M H)) → ℂ :=
      fun j => ModularFormClass.qCoeff (⇑(fj j) : UpperHalfPlane → ℂ) 1
    have ha1 : ∀ j : Fin (Module.finrank ℂ (newformFirstKind M H)), a1 j ≠ 0 := by
      intro j
      obtain ⟨hnew, hT, hD⟩ := hfj_prop j
      exact qCoeff_one_ne_zero_of_eigenform_newform M H (fj j) hnew
        (fun p => χ (Sum.inl p) j) (fun d => χ (Sum.inr d) j)
        hT hD (hfj0 j)
    let norm : Fin (Module.finrank ℂ (newformFirstKind M H)) → SH M H :=
      fun j => (a1 j)⁻¹ • fj j
    have hnorm_mem : ∀ j : Fin (Module.finrank ℂ (newformFirstKind M H)),
        norm j ∈ normalizedNewformSpan M H := by
      intro j
      refine Submodule.subset_span ?_
      constructor
      · exact Submodule.smul_mem _ _ (hfj_prop j).1
      · rw [qCoeff_smul_SH M H (a1 j)⁻¹ (fj j) 1]
        dsimp [a1]
        exact inv_mul_cancel₀ (ha1 j)
    have hsum : f = ∑ j, (b.repr x j * a1 j) • norm j := by
      apply (periodNormalizedEquiv M H).injective
      rw [map_sum]
      have hxsum : (∑ j, b.repr x j • (b j : FirstKind (XH M H))) =
          periodNormalizedEquiv M H f := by
        have h := congrArg
          (fun w : newformFirstKind M H => (w : FirstKind (XH M H)))
          (b.sum_repr x)
        simpa [x] using h
      rw [hxsum.symm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      have hEnorm : periodNormalizedEquiv M H (norm j) =
          (a1 j)⁻¹ • (b j : FirstKind (XH M H)) := by
        dsimp [norm, fj]
        rw [map_smul]
        have hEfj : periodNormalizedEquiv M H
            ((periodNormalizedEquiv M H).symm (b j : FirstKind (XH M H))) =
            (b j : FirstKind (XH M H)) :=
          (periodNormalizedEquiv M H).apply_symm_apply _
        rw [hEfj]
      rw [hEnorm, smul_smul, mul_assoc, mul_inv_cancel₀ (ha1 j), mul_one]
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hnorm_mem j)

/-- The oldform and newform subspaces of `S₂(Γ_H(M))` span the whole space. -/
theorem sup_oldformSpace_newformSpace_eq_top (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) :
    CuspForm.oldformSpaceGammaH M H ⊔ newformSpaceGammaH M H = ⊤ := by
  classical
  have hmap : Submodule.map (periodNormalizedEquiv M H).toLinearMap
      (CuspForm.oldformSpaceGammaH M H ⊔ newformSpaceGammaH M H) = ⊤ := by
    rw [Submodule.map_sup]
    have hold : Submodule.map (periodNormalizedEquiv M H).toLinearMap
        (CuspForm.oldformSpaceGammaH M H) = oldformFirstKind M H := rfl
    have hnew : Submodule.map (periodNormalizedEquiv M H).toLinearMap
        (newformSpaceGammaH M H) = newformFirstKind M H := by
      apply le_antisymm
      · rintro _ ⟨f, hf, rfl⟩
        exact hf
      · intro x hx
        refine ⟨(periodNormalizedEquiv M H).symm x, ?_, ?_⟩
        · exact (mem_newformSpaceGammaH_iff M H
            ((periodNormalizedEquiv M H).symm x)).mpr (by simpa using hx)
        · exact (periodNormalizedEquiv M H).apply_symm_apply x
    rw [hold, hnew]
    exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
  apply le_antisymm le_top
  intro f _
  have h : periodNormalizedEquiv M H f ∈
      Submodule.map (periodNormalizedEquiv M H).toLinearMap
        (CuspForm.oldformSpaceGammaH M H ⊔ newformSpaceGammaH M H) := by
    rw [hmap]
    trivial
  rcases Submodule.mem_map.mp h with ⟨s, hs, hsf⟩
  have hfs : f = s := ((periodNormalizedEquiv M H).injective hsf).symm
  rwa [hfs]

/-- The space spanned by normalized newforms raised or included from all proper
divisors of the level, together with normalized newforms at the current level. -/
noncomputable def raisedNewformSpan (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) : Submodule ℂ (SH M H) :=
  (normalizedNewformSpan M H ⊔
    ⨆ (d : {d : ℕ // d ∣ M ∧ d ≠ 1}),
      let hL : NeZero (M / d.1) := ⟨fun h0 => by
        have hmul : d.1 * (M / d.1) = M := Nat.mul_div_cancel' d.2.1
        rw [h0, mul_zero] at hmul
        exact NeZero.ne M hmul.symm⟩
      Submodule.map (CuspForm.raiseLevelMap M d.1 H d.2.1 2)
        (@raisedNewformSpan (M / d.1) hL
          (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd d.2.1))))) ⊔
    ⨆ (d : {d : ℕ // d ∣ M ∧ d ≠ 1}),
      let hL : NeZero (M / d.1) := ⟨fun h0 => by
        have hmul : d.1 * (M / d.1) = M := Nat.mul_div_cancel' d.2.1
        rw [h0, mul_zero] at hmul
        exact NeZero.ne M hmul.symm⟩
      Submodule.map (CuspForm.includeLevelMap M d.1 H d.2.1 2)
        (@raisedNewformSpan (M / d.1) hL
          (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd d.2.1))))
termination_by M
decreasing_by
  all_goals
    have hd0 : d.1 ≠ 0 := by
      intro h0
      have hdvd : d.1 ∣ M := d.2.1
      rw [h0] at hdvd
      exact NeZero.ne M (Nat.eq_zero_of_zero_dvd hdvd)
    have hd1 : 1 < d.1 :=
      Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hd0, d.2.2⟩
    exact Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne M)) hd1

/-- Strong-induction auxiliary for the primitive-form decomposition. -/
theorem raisedNewformSpan_eq_top_aux :
    ∀ (M : ℕ) (hM : M ≠ 0) (H : Subgroup (ZMod M)ˣ),
      @raisedNewformSpan M ⟨hM⟩ H = ⊤ := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM H
    classical
    have : NeZero M := ⟨hM⟩
    apply le_antisymm le_top
    intro f _
    have hsup := sup_oldformSpace_newformSpace_eq_top M H
    have hf_sup : f ∈ CuspForm.oldformSpaceGammaH M H ⊔ newformSpaceGammaH M H := by
      rw [hsup]
      trivial
    rcases Submodule.mem_sup.mp hf_sup with ⟨fo, hfo, fn, hfn, hsum⟩
    have hnew_le : normalizedNewformSpan M H ≤ raisedNewformSpan M H := by
      rw [raisedNewformSpan]
      intro x hx
      exact Submodule.mem_sup_left (Submodule.mem_sup_left hx)
    have hnorm_eq : normalizedNewformSpan M H = newformSpaceGammaH M H :=
      normalizedNewformSpan_eq_newformSpaceGammaH M H
    have hfn_raised : fn ∈ raisedNewformSpan M H :=
      hnew_le (by rwa [hnorm_eq])
    have hfo_raised : fo ∈ raisedNewformSpan M H := by
      refine Submodule.span_induction
        (p := fun v _ => v ∈ raisedNewformSpan M H) ?_ ?_ ?_ ?_ hfo
      · intro v hv
        obtain ⟨d, hd, hne, hgen⟩ := hv
        have hd0 : d ≠ 0 := by
          intro h0
          rw [h0] at hd
          exact NeZero.ne M (Nat.eq_zero_of_zero_dvd hd)
        have hd1 : 1 < d := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hd0, hne⟩
        have hlt : M / d < M :=
          Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne M)) hd1
        have hL0 : M / d ≠ 0 := by
          have hmul : d * (M / d) = M := Nat.mul_div_cancel' hd
          intro h0
          rw [h0, mul_zero] at hmul
          exact NeZero.ne M hmul.symm
        rcases hgen with ⟨g, rfl⟩ | ⟨g, rfl⟩
        · have hg : g ∈ @raisedNewformSpan (M / d) ⟨hL0⟩
              (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd))) := by
            rw [ih (M / d) hlt hL0]
            trivial
          rw [raisedNewformSpan]
          refine Submodule.mem_sup_left (Submodule.mem_sup_right ?_)
          refine Submodule.mem_iSup_of_mem ⟨d, hd, hne⟩ ?_
          dsimp only
          refine Submodule.mem_map.mpr ⟨g, hg, rfl⟩
        · have hg : g ∈ @raisedNewformSpan (M / d) ⟨hL0⟩
              (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd))) := by
            rw [ih (M / d) hlt hL0]
            trivial
          rw [raisedNewformSpan]
          refine Submodule.mem_sup_right ?_
          refine Submodule.mem_iSup_of_mem ⟨d, hd, hne⟩ ?_
          dsimp only
          refine Submodule.mem_map.mpr ⟨g, hg, rfl⟩
      · rw [raisedNewformSpan]
        exact Submodule.zero_mem _
      · intro x y _hx _hy ihx ihy
        exact Submodule.add_mem _ ihx ihy
      · intro c x _hx ihx
        exact Submodule.smul_mem _ c ihx
    have hsum_mem : fo + fn ∈ raisedNewformSpan M H :=
      Submodule.add_mem _ hfo_raised hfn_raised
    rw [← hsum]
    exact hsum_mem

/-! ## Good-Hecke eigencharacters and invariance of the oldform space -/

/-- A cusp form which is a simultaneous eigenvector for all good Hecke operators
and diamond operators. -/
private def IsGoodEigenCusp (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (f : SH M H) (χ : GenIdx M → ℂ) : Prop :=
  (∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
      CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f =
        χ (Sum.inl ⟨ℓ, hℓ, hℓM⟩) • f) ∧
    (∀ d : (ZMod M)ˣ,
      CuspForm.diamondLinH (H := H) 2 d f = χ (Sum.inr d) • f)

/-- A first-kind differential which is a simultaneous eigenvector for all good
Hecke operators and diamond operators. -/
private def IsGoodEigenFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (x : FirstKind (XH M H))
    (χ : GenIdx M → ℂ) : Prop :=
  ∀ g : GenIdx M, genOp (M := M) (H := H) g x = χ g • x

/-- A simultaneous eigenvector of the good Hecke/diamond correspondences pulls
back to a simultaneous eigenform, without any newform-space hypothesis. -/
private theorem eigenform_of_genOp_eigenvector_all
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (f : SH M H) (x : FirstKind (XH M H))
    (hEf : periodNormalizedEquiv M H f = x)
    (χ : GenIdx M → ℂ)
    (hxE : IsGoodEigenFirstKind M H x χ) :
    IsGoodEigenCusp M H f χ := by
  constructor
  · intro ℓ _ hℓ hℓM
    apply (periodNormalizedEquiv M H).injective
    rw [map_smul]
    change periodNormalizedEquiv M H
        (CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f) =
      χ (Sum.inl ⟨ℓ, hℓ, hℓM⟩) • periodNormalizedEquiv M H f
    rw [diffEquiv_hecke_comm M H hℓ hℓM f]
    change heckeTOpV (M := M) (H := H) ℓ (periodNormalizedEquiv M H f) =
      χ (Sum.inl ⟨ℓ, hℓ, hℓM⟩) • periodNormalizedEquiv M H f
    rw [hEf]
    simpa [genOp] using hxE (Sum.inl ⟨ℓ, hℓ, hℓM⟩)
  · intro d
    apply (periodNormalizedEquiv M H).injective
    rw [map_smul]
    change periodNormalizedEquiv M H
        (CuspForm.diamondLinH (H := H) 2 d f) =
      χ (Sum.inr d) • periodNormalizedEquiv M H f
    rw [← diamondOpV_periodNormalizedEquiv_apply M H d f]
    rw [hEf]
    simpa [genOp] using hxE (Sum.inr d)

/-- Conversely, a simultaneous good-Hecke/diamond eigenform pulls forward to a
simultaneous eigenvector in `FirstKind`. -/
private theorem isGoodEigen_periodNormalizedEquiv
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (f : SH M H) (χ : GenIdx M → ℂ)
    (hf : IsGoodEigenCusp M H f χ) :
    IsGoodEigenFirstKind M H (periodNormalizedEquiv M H f) χ := by
  rintro (⟨ℓ, hℓ⟩ | d)
  · have hℓ0 : NeZero ℓ := ⟨hℓ.1.ne_zero⟩
    change heckeCorrespondenceFirstKind M H ℓ (periodNormalizedEquiv M H f) =
      χ (Sum.inl ⟨ℓ, hℓ.1, hℓ.2⟩) • periodNormalizedEquiv M H f
    rw [← diffEquiv_hecke_comm M H hℓ.1 hℓ.2 f]
    change periodNormalizedEquiv M H
        (CuspForm.heckeTLinH (H := H) 2 hℓ.1 hℓ.2 f) =
      χ (Sum.inl ⟨ℓ, hℓ.1, hℓ.2⟩) • periodNormalizedEquiv M H f
    rw [hf.1 ℓ hℓ.1 hℓ.2, map_smul]
  · change diamondOpV (M := M) (H := H) d (periodNormalizedEquiv M H f) =
      χ (Sum.inr d) • periodNormalizedEquiv M H f
    rw [diamondOpV_periodNormalizedEquiv_apply, hf.2 d, map_smul]

/-- The character obtained by restricting a level-`M` character to the source
level `M / d` (and transporting diamond characters along `unitsMap`). -/
private noncomputable def liftChar {M d : ℕ} [NeZero M] [NeZero (M / d)]
    (hd : d ∣ M) (χ : GenIdx (M / d) → ℂ) : GenIdx M → ℂ
  | Sum.inl ℓ =>
      χ (Sum.inl ⟨ℓ.1, ℓ.2.1,
        fun hdiv => ℓ.2.2 (dvd_trans hdiv (Nat.div_dvd_of_dvd hd))⟩)
  | Sum.inr u => χ (Sum.inr (ZMod.unitsMap (Nat.div_dvd_of_dvd hd) u))

private theorem raiseLevelMap_isGoodEigenCusp (M d : ℕ) [NeZero M] [NeZero (M / d)]
    (H : Subgroup (ZMod M)ˣ) (hd : d ∣ M)
    (f : SH (M / d) (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd))))
    (χ : GenIdx (M / d) → ℂ)
    (hf : IsGoodEigenCusp (M / d)
      (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd))) f χ) :
    IsGoodEigenCusp M H (CuspForm.raiseLevelMap M d H hd 2 f)
      (liftChar hd χ) := by
  let H' : Subgroup (ZMod (M / d))ˣ := H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd))
  constructor
  · intro ℓ _ hℓ hℓM
    have hℓL : ¬ ℓ ∣ M / d :=
      fun hdiv => hℓM (dvd_trans hdiv (Nat.div_dvd_of_dvd hd))
    rw [heckeTLinH_raiseLevelMap M d H hd hℓ hℓM f]
    rw [show (liftChar hd χ) (Sum.inl ⟨ℓ, hℓ, hℓM⟩) =
        χ (Sum.inl ⟨ℓ, hℓ, hℓL⟩) from rfl]
    rw [hf.1 ℓ hℓ hℓL, map_smul]
  · intro u
    rw [diamond_raiseLevelMap M d H hd f u]
    rw [show (liftChar hd χ) (Sum.inr u) =
        χ (Sum.inr (ZMod.unitsMap (Nat.div_dvd_of_dvd hd) u)) from rfl]
    rw [hf.2 (ZMod.unitsMap (Nat.div_dvd_of_dvd hd) u), map_smul]

private theorem includeLevelMap_isGoodEigenCusp (M d : ℕ) [NeZero M] [NeZero (M / d)]
    (H : Subgroup (ZMod M)ˣ) (hd : d ∣ M)
    (f : SH (M / d) (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd))))
    (χ : GenIdx (M / d) → ℂ)
    (hf : IsGoodEigenCusp (M / d)
      (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd))) f χ) :
    IsGoodEigenCusp M H (CuspForm.includeLevelMap M d H hd 2 f)
      (liftChar hd χ) := by
  let H' : Subgroup (ZMod (M / d))ˣ := H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd))
  constructor
  · intro ℓ _ hℓ hℓM
    have hℓL : ¬ ℓ ∣ M / d :=
      fun hdiv => hℓM (dvd_trans hdiv (Nat.div_dvd_of_dvd hd))
    rw [heckeTLinH_includeLevelMap M d H hd hℓ hℓM f]
    rw [show (liftChar hd χ) (Sum.inl ⟨ℓ, hℓ, hℓM⟩) =
        χ (Sum.inl ⟨ℓ, hℓ, hℓL⟩) from rfl]
    rw [hf.1 ℓ hℓ hℓL, map_smul]
  · intro u
    rw [diamond_includeLevelMap M d H hd f u]
    rw [show (liftChar hd χ) (Sum.inr u) =
        χ (Sum.inr (ZMod.unitsMap (Nat.div_dvd_of_dvd hd) u)) from rfl]
    rw [hf.2 (ZMod.unitsMap (Nat.div_dvd_of_dvd hd) u), map_smul]

private lemma neZero_div_of_dvd_ne_one {M d : ℕ} [NeZero M]
    (hd : d ∣ M) (_hne : d ≠ 1) : NeZero (M / d) := by
  have hd0 : d ≠ 0 := by
    intro h0
    exact NeZero.ne M (Nat.eq_zero_of_zero_dvd (h0 ▸ hd))
  exact ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) hd)
    (Nat.pos_of_ne_zero hd0)).ne'⟩

/-- The set of good-Hecke/diamond eigenvectors obtained by raising or including
a good-Hecke/diamond eigenform from a proper divisor level. -/
private noncomputable def oldEigenGenerators (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) : Set (FirstKind (XH M H)) :=
  {z | ∃ (d : ℕ) (hd : d ∣ M) (hne : d ≠ 1),
    letI : NeZero (M / d) := neZero_div_of_dvd_ne_one hd hne
    ∃ (g : SH (M / d) (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd))))
      (ψ : GenIdx (M / d) → ℂ),
      IsGoodEigenCusp (M / d)
        (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd))) g ψ ∧
      (z = periodNormalizedEquiv M H
          (CuspForm.raiseLevelMap M d H hd 2 g) ∨
       z = periodNormalizedEquiv M H
          (CuspForm.includeLevelMap M d H hd 2 g))}

private theorem oldEigenGenerators_spec (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) {z : FirstKind (XH M H)}
    (hz : z ∈ oldEigenGenerators M H) :
    ∃ ψ : GenIdx M → ℂ, IsGoodEigenFirstKind M H z ψ := by
  obtain ⟨d, hd, hne, g, ψ, hg, hz | hz⟩ := hz
  all_goals haveI : NeZero (M / d) := neZero_div_of_dvd_ne_one hd hne
  · refine ⟨liftChar hd ψ, ?_⟩
    rw [hz]
    exact isGoodEigen_periodNormalizedEquiv M H _ (liftChar hd ψ)
      (raiseLevelMap_isGoodEigenCusp M d H hd g ψ hg)
  · refine ⟨liftChar hd ψ, ?_⟩
    rw [hz]
    exact isGoodEigen_periodNormalizedEquiv M H _ (liftChar hd ψ)
      (includeLevelMap_isGoodEigenCusp M d H hd g ψ hg)

/-- A degenerate old eigenform image lies in the span of the eigen-generators. -/
private theorem degenerate_mem_span_oldEigenGenerators
    (M d : ℕ) [NeZero M] [NeZero (M / d)]
    (H : Subgroup (ZMod M)ˣ) (hd : d ∣ M) (_hne : d ≠ 1)
    (D : SH (M / d) (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd))) →ₗ[ℂ] SH M H)
    (hD : ∀ (f : SH (M / d) (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd))))
      (ψ : GenIdx (M / d) → ℂ),
      IsGoodEigenCusp (M / d)
        (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd))) f ψ →
      periodNormalizedEquiv M H (D f) ∈ oldEigenGenerators M H) :
    ∀ g : SH (M / d) (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd))),
      periodNormalizedEquiv M H (D g) ∈
        Submodule.span ℂ (oldEigenGenerators M H) := by
  classical
  intro g
  let H' : Subgroup (ZMod (M / d))ˣ :=
    H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd))
  obtain ⟨b, χb, hχb⟩ := exists_orthonormalBasis_goodHecke (M := M / d) (H := H')
  let f : Fin (Module.finrank ℂ (FirstKind (XH (M / d) H'))) →
      SH (M / d) H' := fun j =>
    (periodNormalizedEquiv (M / d) H').symm (b j : FirstKind (XH (M / d) H'))
  have hEf : ∀ j, periodNormalizedEquiv (M / d) H' (f j) =
      (b j : FirstKind (XH (M / d) H')) := fun j =>
    (periodNormalizedEquiv (M / d) H').apply_symm_apply _
  have hg_eq : g = ∑ j, b.repr (periodNormalizedEquiv (M / d) H' g) j • f j := by
    apply (periodNormalizedEquiv (M / d) H').injective
    rw [map_sum]
    calc
      periodNormalizedEquiv (M / d) H' g =
          ∑ j, b.repr (periodNormalizedEquiv (M / d) H' g) j •
            (b j : FirstKind (XH (M / d) H')) := (b.sum_repr _).symm
      _ = ∑ j, periodNormalizedEquiv (M / d) H'
            (b.repr (periodNormalizedEquiv (M / d) H' g) j • f j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul, hEf j]
  have hDg : D g = ∑ j, b.repr (periodNormalizedEquiv (M / d) H' g) j • D (f j) := by
    conv_lhs => rw [hg_eq]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul D _ (f j)
  rw [hDg, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  have hfEig : IsGoodEigenCusp (M / d) H' (f j) (fun g' => χb g' j) := by
    apply eigenform_of_genOp_eigenvector_all (M := M / d) (H := H') (f j)
      (b j : FirstKind (XH (M / d) H')) (hEf j) (fun g' => χb g' j)
    intro g'
    exact hχb g' j
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    (hD (f j) (fun g' => χb g' j) hfEig))

private theorem raise_mem_span_oldEigenGenerators
    (M d : ℕ) [NeZero M] [NeZero (M / d)]
    (H : Subgroup (ZMod M)ˣ) (hd : d ∣ M) (hne : d ≠ 1)
    (g : SH (M / d) (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd)))) :
    periodNormalizedEquiv M H (CuspForm.raiseLevelMap M d H hd 2 g) ∈
      Submodule.span ℂ (oldEigenGenerators M H) := by
  refine degenerate_mem_span_oldEigenGenerators M d H hd hne
    (CuspForm.raiseLevelMap M d H hd 2) ?_ g
  intro f ψ hf
  exact show periodNormalizedEquiv M H
    (CuspForm.raiseLevelMap M d H hd 2 f) ∈ oldEigenGenerators M H from
      ⟨d, hd, hne, f, ψ, hf, Or.inl rfl⟩

private theorem include_mem_span_oldEigenGenerators
    (M d : ℕ) [NeZero M] [NeZero (M / d)]
    (H : Subgroup (ZMod M)ˣ) (hd : d ∣ M) (hne : d ≠ 1)
    (g : SH (M / d) (H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd)))) :
    periodNormalizedEquiv M H (CuspForm.includeLevelMap M d H hd 2 g) ∈
      Submodule.span ℂ (oldEigenGenerators M H) := by
  refine degenerate_mem_span_oldEigenGenerators M d H hd hne
    (CuspForm.includeLevelMap M d H hd 2) ?_ g
  intro f ψ hf
  exact show periodNormalizedEquiv M H
    (CuspForm.includeLevelMap M d H hd 2 f) ∈ oldEigenGenerators M H from
      ⟨d, hd, hne, f, ψ, hf, Or.inr rfl⟩

private theorem oldformFirstKind_le_span_oldEigenGenerators
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    oldformFirstKind M H ≤ Submodule.span ℂ (oldEigenGenerators M H) := by
  classical
  intro x hx
  have hw : (periodNormalizedEquiv M H).symm x ∈
      CuspForm.oldformSpaceGammaH M H := (mem_oldformFirstKind_iff M H x).mp hx
  have hEx : periodNormalizedEquiv M H ((periodNormalizedEquiv M H).symm x) = x :=
    (periodNormalizedEquiv M H).apply_symm_apply x
  rw [← hEx]
  refine Submodule.span_induction
    (p := fun f _ => periodNormalizedEquiv M H f ∈
      Submodule.span ℂ (oldEigenGenerators M H))
    ?_ ?_ ?_ ?_ hw
  · intro v hv
    obtain ⟨d, hd, hne, hgen⟩ := hv
    haveI : NeZero (M / d) := neZero_div_of_dvd_ne_one hd hne
    rcases hgen with ⟨g, rfl⟩ | ⟨g, rfl⟩
    · exact raise_mem_span_oldEigenGenerators M d H hd hne g
    · exact include_mem_span_oldEigenGenerators M d H hd hne g
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro a b _ _ iha ihb
    rw [map_add]
    exact Submodule.add_mem _ iha ihb
  · intro c a _ iha
    rw [map_smul]
    exact Submodule.smul_mem _ c iha

/-- In an orthonormal eigenbasis of the good Hecke algebra, the coefficients of
an eigenvector with character `ψ` vanish on basis vectors with another
character. -/
private theorem eigen_repr_eq_zero_of_ne
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (b : OrthonormalBasis (Fin (Module.finrank ℂ (FirstKind (XH M H)))) ℂ
      (FirstKind (XH M H)))
    (χb : GenIdx M → Fin (Module.finrank ℂ (FirstKind (XH M H))) → ℂ)
    (hχb : ∀ (g : GenIdx M) (j : Fin (Module.finrank ℂ (FirstKind (XH M H)))),
      genOp (M := M) (H := H) g (b j) = χb g j • b j)
    {y : FirstKind (XH M H)} {ψ : GenIdx M → ℂ}
    (hy : IsGoodEigenFirstKind M H y ψ)
    {j : Fin (Module.finrank ℂ (FirstKind (XH M H)))}
    (hne : ∃ g : GenIdx M, ψ g ≠ χb g j) :
    b.repr y j = 0 := by
  classical
  obtain ⟨g, hg⟩ := hne
  have hsum := b.sum_repr y
  have heq : (∑ k, (ψ g * b.repr y k) • b k) =
      ∑ k, (b.repr y k * χb g k) • b k := by
    calc
      (∑ k, (ψ g * b.repr y k) • b k) =
          ψ g • (∑ k, b.repr y k • b k) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [smul_smul]
      _ = ψ g • y := by rw [hsum]
      _ = genOp (M := M) (H := H) g y := (hy g).symm
      _ = genOp (M := M) (H := H) g (∑ k, b.repr y k • b k) := by rw [hsum]
      _ = ∑ k, b.repr y k • (χb g k • b k) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_smul, hχb g k]
      _ = ∑ k, (b.repr y k * χb g k) • b k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [smul_smul]
  have hdiff : (∑ k, ((ψ g * b.repr y k) -
        (b.repr y k * χb g k)) • b k) = 0 := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, heq, sub_self]
  have hlin := (Fintype.linearIndependent_iff.mp b.toBasis.linearIndependent)
    (fun k => (ψ g * b.repr y k) - (b.repr y k * χb g k)) hdiff j
  by_contra hcj
  apply hg
  have hmul : (ψ g - χb g j) * b.repr y j = 0 := by
    linear_combination hlin
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hcj)

/-- If a nonzero eigenvector with character `χ` lies in the span of a set of
eigenvectors, then some *nonzero* vector in that set has character `χ`. -/
private theorem exists_nonzero_eigen_mem_span
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {x : FirstKind (XH M H)} {χ : GenIdx M → ℂ}
    (hx : IsGoodEigenFirstKind M H x χ) (hx0 : x ≠ 0)
    (S : Set (FirstKind (XH M H)))
    (hS : ∀ z ∈ S, ∃ ψ : GenIdx M → ℂ, IsGoodEigenFirstKind M H z ψ)
    (hxspan : x ∈ Submodule.span ℂ S) :
    ∃ z ∈ S, z ≠ 0 ∧ IsGoodEigenFirstKind M H z χ := by
  classical
  obtain ⟨b, χb, hχb⟩ := exists_orthonormalBasis_goodHecke (M := M) (H := H)
  by_contra h
  push Not at h
  have hS_support : ∀ z ∈ S, ∀ j, (fun g => χb g j) = χ →
      b.repr z j = 0 := by
    intro z hz j hχj
    by_cases hz0 : z = 0
    · subst hz0
      simp
    · obtain ⟨ψ, hψ⟩ := hS z hz
      have hne : ∃ g : GenIdx M, ψ g ≠ χb g j := by
        by_contra hnone
        push Not at hnone
        have hψχ : ψ = χ := by
          funext g
          rw [← congrFun hχj g]
          exact hnone g
        exact h z hz hz0 (hψχ ▸ hψ)
      exact eigen_repr_eq_zero_of_ne M H b χb hχb hψ hne
  let K : Submodule ℂ (FirstKind (XH M H)) :=
    { carrier := {v | ∀ j, (fun g => χb g j) = χ → b.repr v j = 0}
      zero_mem' := by intro j _; simp
      add_mem' := by
        intro u v hu hv j hj
        rw [OrthonormalBasis.repr_apply_apply, inner_add_right,
          ← OrthonormalBasis.repr_apply_apply, ← OrthonormalBasis.repr_apply_apply,
          hu j hj, hv j hj, add_zero]
      smul_mem' := by
        intro c u hu j hj
        rw [OrthonormalBasis.repr_apply_apply, inner_smul_right,
          ← OrthonormalBasis.repr_apply_apply, hu j hj, mul_zero] }
  have hSle : S ⊆ (K : Set (FirstKind (XH M H))) := fun z hz j hj =>
    hS_support z hz j hj
  have hxK : x ∈ K := Submodule.span_le.mpr hSle hxspan
  have hzero_repr : b.repr x = 0 := by
    ext j
    by_cases hj : (fun g => χb g j) = χ
    · exact hxK j hj
    · have hne : ∃ g : GenIdx M, χ g ≠ χb g j :=
        Function.ne_iff.mp (Ne.symm hj)
      exact eigen_repr_eq_zero_of_ne M H b χb hχb hx hne
  exact hx0 (b.repr.injective (by simpa using hzero_repr))

private theorem isGoodEigenCusp_sub_smul (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) {f g : SH M H} {χ : GenIdx M → ℂ}
    (hf : IsGoodEigenCusp M H f χ) (hg : IsGoodEigenCusp M H g χ)
    (c : ℂ) : IsGoodEigenCusp M H (f - c • g) χ := by
  constructor
  · intro ℓ _ hℓ hℓM
    rw [map_sub, map_smul, hf.1 ℓ hℓ hℓM, hg.1 ℓ hℓ hℓM,
      smul_sub, smul_smul, smul_smul, mul_comm c]
  · intro d
    rw [map_sub, map_smul, hf.2 d, hg.2 d,
      smul_sub, smul_smul, smul_smul, mul_comm c]

/-- Every oldform eigenvector has an oldform eigenvector with the same character
and nonzero first `q`-coefficient; proved by strong induction on the level. -/
private theorem exists_old_eigen_cusp_a1_ne_zero_aux :
    ∀ (M : ℕ) (hM : M ≠ 0),
      letI : NeZero M := ⟨hM⟩
      ∀ (H : Subgroup (ZMod M)ˣ)
        (x : FirstKind (XH M H)) (χ : GenIdx M → ℂ),
        x ∈ oldformFirstKind M H →
        IsGoodEigenFirstKind M H x χ → x ≠ 0 →
        ∃ y : SH M H, y ∈ CuspForm.oldformSpaceGammaH M H ∧
          IsGoodEigenCusp M H y χ ∧
          ModularFormClass.qCoeff (⇑y : UpperHalfPlane → ℂ) 1 ≠ 0 := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM
    letI : NeZero M := ⟨hM⟩
    intro H x χ hx_old hx_eig hx_ne
    classical
    have hxspan : x ∈ Submodule.span ℂ (oldEigenGenerators M H) :=
      oldformFirstKind_le_span_oldEigenGenerators M H hx_old
    obtain ⟨z, hzS, hz0, hzEig⟩ :=
      exists_nonzero_eigen_mem_span M H hx_eig hx_ne (oldEigenGenerators M H)
        (fun z hz => oldEigenGenerators_spec M H hz) hxspan
    obtain ⟨d, hd, hne, g, ψ, hg, hzform⟩ := hzS
    haveI : NeZero (M / d) := neZero_div_of_dvd_ne_one hd hne
    let H' : Subgroup (ZMod (M / d))ˣ :=
      H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hd))
    have hlift : liftChar hd ψ = χ := by
      funext g'
      have h2 : IsGoodEigenFirstKind M H z (liftChar hd ψ) := by
        rcases hzform with hz | hz
        · rw [hz]
          exact isGoodEigen_periodNormalizedEquiv M H _
            (liftChar hd ψ)
            (raiseLevelMap_isGoodEigenCusp M d H hd g ψ hg)
        · rw [hz]
          exact isGoodEigen_periodNormalizedEquiv M H _
            (liftChar hd ψ)
            (includeLevelMap_isGoodEigenCusp M d H hd g ψ hg)
      have hsub : (liftChar hd ψ g' - χ g') • z = 0 := by
        rw [sub_smul, ← h2 g', ← hzEig g', sub_self]
      by_contra hval
      apply hz0
      exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hval)
    have hg0 : g ≠ 0 := by
      intro hzero
      apply hz0
      rcases hzform with hz | hz
      · rw [hz, hzero]
        simp
      · rw [hz, hzero]
        simp
    by_cases ha1 : ModularFormClass.qCoeff (⇑g : UpperHalfPlane → ℂ) 1 = 0
    · have hg_old : g ∈ CuspForm.oldformSpaceGammaH (M / d) H' := by
        apply CuspForm.atkinLehner_oldform_gammaH_of_qCoeff_coprime_eq_zero H' g
        intro n hn
        exact qCoeff_coprime_eq_zero_of_goodHecke_eigenform_a1_eq_zero
          (M / d) H' g (fun p => ψ (Sum.inl p)) (fun u => ψ (Sum.inr u))
          hg.1 hg.2 ha1 n hn
      have hg_first_old : periodNormalizedEquiv (M / d) H' g ∈
          oldformFirstKind (M / d) H' :=
        Submodule.mem_map.mpr ⟨g, hg_old, rfl⟩
      have hg_first_eig : IsGoodEigenFirstKind (M / d) H'
          (periodNormalizedEquiv (M / d) H' g) ψ :=
        isGoodEigen_periodNormalizedEquiv (M / d) H' g ψ hg
      have hg_ne : periodNormalizedEquiv (M / d) H' g ≠ 0 := by
        intro hzero
        apply hg0
        apply (periodNormalizedEquiv (M / d) H').injective
        rw [hzero, map_zero]
      have hd0 : d ≠ 0 := by
        intro h0
        exact NeZero.ne M (Nat.eq_zero_of_zero_dvd (h0 ▸ hd))
      have hd1 : 1 < d := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hd0, hne⟩
      have hL_lt : M / d < M :=
        Nat.div_lt_self (Nat.pos_of_ne_zero hM) hd1
      have hL0 : M / d ≠ 0 := NeZero.ne (M / d)
      obtain ⟨yL, hyL_old, hyL_eig, hyL_a1⟩ :=
        ih (M / d) hL_lt hL0 H' (periodNormalizedEquiv (M / d) H' g) ψ
          hg_first_old hg_first_eig hg_ne
      refine ⟨CuspForm.includeLevelMap M d H hd 2 yL, ?_, ?_, ?_⟩
      · exact Submodule.subset_span
          ⟨d, hd, hne, Or.inr ⟨yL, rfl⟩⟩
      · have hinc := includeLevelMap_isGoodEigenCusp M d H hd yL ψ hyL_eig
        simpa [hlift] using hinc
      · simpa [CuspForm.coe_includeLevelMap] using hyL_a1
    · refine ⟨CuspForm.includeLevelMap M d H hd 2 g, ?_, ?_, ?_⟩
      · exact Submodule.subset_span
          ⟨d, hd, hne, Or.inr ⟨g, rfl⟩⟩
      · have hinc := includeLevelMap_isGoodEigenCusp M d H hd g ψ hg
        simpa [hlift] using hinc
      · simpa [CuspForm.coe_includeLevelMap] using ha1

private theorem genOp_oldformFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (g : GenIdx M) :
    ∀ x ∈ oldformFirstKind M H, genOp (M := M) (H := H) g x ∈ oldformFirstKind M H := by
  rcases g with ⟨ℓ, hℓ⟩ | d
  · have : NeZero ℓ := ⟨hℓ.1.ne_zero⟩
    simpa [genOp] using heckeTOpV_oldformFirstKind M H hℓ.1 hℓ.2
  · simpa [genOp] using diamondOpV_oldformFirstKind M H d

private theorem genOp_star_oldformFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (g : GenIdx M) :
    ∀ x ∈ oldformFirstKind M H,
      star (genOp (M := M) (H := H) g) x ∈ oldformFirstKind M H := by
  intro x hx
  rcases g with ⟨ℓ, hℓ⟩ | d
  · have : NeZero ℓ := ⟨hℓ.1.ne_zero⟩
    change star (heckeTOpV (M := M) (H := H) ℓ) x ∈ oldformFirstKind M H
    exact heckeTOpV_star_oldformFirstKind M H hℓ.1 hℓ.2 x hx
  · change star (diamondOpV (M := M) (H := H) d) x ∈ oldformFirstKind M H
    exact diamondOpV_star_oldformFirstKind M H d x hx

private theorem genOp_adjoint_oldformFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (g : GenIdx M) :
    ∀ x ∈ oldformFirstKind M H,
      (genOp (M := M) (H := H) g).adjoint x ∈ oldformFirstKind M H := by
  intro x hx
  rw [← LinearMap.star_eq_adjoint]
  exact genOp_star_oldformFirstKind M H g x hx

private noncomputable def oldformGenOp (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (g : GenIdx M) :
    oldformFirstKind M H →ₗ[ℂ] oldformFirstKind M H :=
  (genOp (M := M) (H := H) g).restrict (genOp_oldformFirstKind M H g)

private lemma oldformGenOp_commute (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (g h : GenIdx M) :
    Commute (oldformGenOp M H g) (oldformGenOp M H h) := by
  rw [Commute]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change genOp (M := M) (H := H) g
      (genOp (M := M) (H := H) h (x : FirstKind (XH M H))) =
    genOp (M := M) (H := H) h
      (genOp (M := M) (H := H) g (x : FirstKind (XH M H)))
  exact congrArg
    (fun L : FirstKind (XH M H) →ₗ[ℂ] FirstKind (XH M H) =>
      L (x : FirstKind (XH M H)))
    (genOp_comm_eq M H g h)

private lemma oldformGenOp_star_commute (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (g h : GenIdx M) :
    Commute (star (oldformGenOp M H g)) (oldformGenOp M H h) := by
  have hstar_eq : star (oldformGenOp M H g) =
      (star (genOp (M := M) (H := H) g)).restrict
        (genOp_star_oldformFirstKind M H g) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (star ((genOp (M := M) (H := H) g).restrict
        (genOp_oldformFirstKind M H g))) x =
      (star (genOp (M := M) (H := H) g)) (x : FirstKind (XH M H))
    rw [LinearMap.star_eq_adjoint]
    change (LinearMap.adjoint ((genOp (M := M) (H := H) g).restrict
        (genOp_oldformFirstKind M H g))) x =
      (star (genOp (M := M) (H := H) g)) (x : FirstKind (XH M H))
    have hadj := LinearMap.congr_fun
      (restrict_adjoint_eq (genOp_oldformFirstKind M H g)
        (genOp_adjoint_oldformFirstKind M H g)) x
    rw [hadj]
    change ((genOp (M := M) (H := H) g).adjoint)
        (x : FirstKind (XH M H)) =
      (star (genOp (M := M) (H := H) g)) (x : FirstKind (XH M H))
    rw [LinearMap.star_eq_adjoint]
  rw [hstar_eq, Commute]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (star (genOp (M := M) (H := H) g))
      (genOp (M := M) (H := H) h (x : FirstKind (XH M H))) =
    genOp (M := M) (H := H) h
      ((star (genOp (M := M) (H := H) g)) (x : FirstKind (XH M H)))
  exact congrArg
    (fun L : FirstKind (XH M H) →ₗ[ℂ] FirstKind (XH M H) =>
      L (x : FirstKind (XH M H)))
    (genOp_star_comm_eq M H g h)

private theorem exists_orthonormalBasis_oldformFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) :
    ∃ (b : OrthonormalBasis
        (Fin (Module.finrank ℂ (oldformFirstKind M H))) ℂ
        (oldformFirstKind M H))
      (χ : GenIdx M → Fin (Module.finrank ℂ (oldformFirstKind M H)) → ℂ),
      ∀ (g : GenIdx M) (j : Fin (Module.finrank ℂ (oldformFirstKind M H))),
        oldformGenOp M H g (b j) = χ g j • b j := by
  classical
  exact exists_orthonormalBasis_common_eigen
    (T := oldformGenOp M H)
    (fun g h _ => oldformGenOp_commute M H g h)
    (fun g h => oldformGenOp_star_commute M H g h)

/-- The bad-prime Hecke correspondence `U_q` on first-kind differentials. -/
noncomputable def heckeUOpV (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (q : ℕ) [NeZero q] : FirstKind (XH M H) →ₗ[ℂ] FirstKind (XH M H) :=
  heckeCorrespondenceFirstKind M H q

private theorem heckeUOpV_comm_genOp (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) {q : ℕ} [NeZero q]
    (hq : q.Prime) (hqM : q ∣ M) :
    ∀ g : GenIdx M,
      (heckeUOpV M H q).comp (genOp (M := M) (H := H) g) =
        (genOp (M := M) (H := H) g).comp (heckeUOpV M H q) := by
  intro g
  rcases g with ⟨ℓ, hℓ⟩ | d
  · have hℓ0 : NeZero ℓ := ⟨hℓ.1.ne_zero⟩
    apply LinearMap.ext
    intro x
    obtain ⟨f, rfl⟩ := (periodNormalizedEquiv M H).surjective x
    change heckeCorrespondenceFirstKind M H q
        (heckeCorrespondenceFirstKind M H ℓ (periodNormalizedEquiv M H f)) =
      heckeCorrespondenceFirstKind M H ℓ
        (heckeCorrespondenceFirstKind M H q (periodNormalizedEquiv M H f))
    rw [← diffEquiv_hecke_comm M H hℓ.1 hℓ.2 f,
      ← diffEquiv_heckeU_comm M H hq hqM
        (CuspForm.heckeTLinH (H := H) 2 hℓ.1 hℓ.2 f),
      ← diffEquiv_heckeU_comm M H hq hqM f,
      ← diffEquiv_hecke_comm M H hℓ.1 hℓ.2
        (CuspForm.heckeULinH (H := H) 2 q f),
      CuspForm.heckeU_comm_heckeT M H hℓ.1 hℓ.2 hq hqM f]
  · apply LinearMap.ext
    intro x
    obtain ⟨f, rfl⟩ := (periodNormalizedEquiv M H).surjective x
    change heckeCorrespondenceFirstKind M H q
        (diamondOpV (M := M) (H := H) d (periodNormalizedEquiv M H f)) =
      diamondOpV (M := M) (H := H) d
        (heckeCorrespondenceFirstKind M H q (periodNormalizedEquiv M H f))
    rw [diamondOpV_periodNormalizedEquiv_apply M H d f,
      ← diffEquiv_heckeU_comm M H hq hqM
        (CuspForm.diamondLinH (H := H) 2 d f),
      ← diffEquiv_heckeU_comm M H hq hqM f,
      diamondOpV_periodNormalizedEquiv_apply M H d
        (CuspForm.heckeULinH (H := H) 2 q f),
      CuspForm.heckeU_comm_diamond M H 2 hq hqM d f]

private theorem heckeUTransposeFirstKind_eq_adjoint (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) {q : ℕ} [NeZero q]
    (hq : q.Prime) (hqM : q ∣ M) :
    heckeUTransposeFirstKind M H q hq hqM = (heckeUOpV M H q).adjoint := by
  apply (LinearMap.eq_adjoint_iff
    (heckeUTransposeFirstKind M H q hq hqM) (heckeUOpV M H q)).mpr
  intro x y
  change xhHermitianPair M H y
      (heckeUTransposeFirstKind M H q hq hqM x) =
    xhHermitianPair M H (heckeUOpV M H q y) x
  have h := xhHermitianPair_heckeU_adjoint M H q hq hqM y x
  change xhHermitianPair M H (heckeUOpV M H q y) x =
    xhHermitianPair M H y (heckeUTransposeFirstKind M H q hq hqM x) at h
  exact h.symm

private theorem heckeUOpV_comm_star_genOp (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) {q : ℕ} [NeZero q]
    (hq : q.Prime) (hqM : q ∣ M) (g : GenIdx M) :
    (heckeUOpV M H q).comp (star (genOp (M := M) (H := H) g)) =
      (star (genOp (M := M) (H := H) g)).comp (heckeUOpV M H q) := by
  rcases g with ⟨ℓ, hℓ⟩ | d
  · have hstar : star (genOp (M := M) (H := H) (Sum.inl ⟨ℓ, hℓ⟩)) =
        (genOp (M := M) (H := H) (Sum.inl ⟨ℓ, hℓ⟩)).comp
          (genOp (M := M) (H := H)
            (Sum.inr (CohCarrier.unitOfPrimeNotDvd hℓ.1 hℓ.2)⁻¹)) := by
      have : NeZero ℓ := ⟨hℓ.1.ne_zero⟩
      simpa [genOp] using heckeTOpV_star_eq (M := M) (H := H) hℓ.1 hℓ.2
    rw [hstar]
    have hA := heckeUOpV_comm_genOp M H hq hqM (Sum.inl ⟨ℓ, hℓ⟩)
    have hC := heckeUOpV_comm_genOp M H hq hqM
      (Sum.inr (CohCarrier.unitOfPrimeNotDvd hℓ.1 hℓ.2)⁻¹)
    calc
      (heckeUOpV M H q).comp
          ((genOp (M := M) (H := H) (Sum.inl ⟨ℓ, hℓ⟩)).comp
            (genOp (M := M) (H := H)
              (Sum.inr (CohCarrier.unitOfPrimeNotDvd hℓ.1 hℓ.2)⁻¹)))
          = ((heckeUOpV M H q).comp
              (genOp (M := M) (H := H) (Sum.inl ⟨ℓ, hℓ⟩))).comp
              (genOp (M := M) (H := H)
                (Sum.inr (CohCarrier.unitOfPrimeNotDvd hℓ.1 hℓ.2)⁻¹)) := by
            rw [LinearMap.comp_assoc]
      _ = ((genOp (M := M) (H := H) (Sum.inl ⟨ℓ, hℓ⟩)).comp
              (heckeUOpV M H q)).comp
              (genOp (M := M) (H := H)
                (Sum.inr (CohCarrier.unitOfPrimeNotDvd hℓ.1 hℓ.2)⁻¹)) := by
            rw [hA]
      _ = (genOp (M := M) (H := H) (Sum.inl ⟨ℓ, hℓ⟩)).comp
              ((heckeUOpV M H q).comp
                (genOp (M := M) (H := H)
                  (Sum.inr (CohCarrier.unitOfPrimeNotDvd hℓ.1 hℓ.2)⁻¹))) := by
            rw [LinearMap.comp_assoc]
      _ = (genOp (M := M) (H := H) (Sum.inl ⟨ℓ, hℓ⟩)).comp
              ((genOp (M := M) (H := H)
                (Sum.inr (CohCarrier.unitOfPrimeNotDvd hℓ.1 hℓ.2)⁻¹)).comp
                (heckeUOpV M H q)) := by
            rw [hC]
      _ = ((genOp (M := M) (H := H) (Sum.inl ⟨ℓ, hℓ⟩)).comp
              (genOp (M := M) (H := H)
                (Sum.inr (CohCarrier.unitOfPrimeNotDvd hℓ.1 hℓ.2)⁻¹))).comp
              (heckeUOpV M H q) := by
            rw [LinearMap.comp_assoc]
  · have hstar : star (genOp (M := M) (H := H) (Sum.inr d)) =
        genOp (M := M) (H := H) (Sum.inr d⁻¹) := by
      simpa [genOp] using diamondOpV_star_eq (M := M) (H := H) d
    rw [hstar]
    exact heckeUOpV_comm_genOp M H hq hqM (Sum.inr d⁻¹)

private theorem heckeUTransposeFirstKind_comm_genOp (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) {q : ℕ} [NeZero q]
    (hq : q.Prime) (hqM : q ∣ M) (g : GenIdx M) :
    (heckeUTransposeFirstKind M H q hq hqM).comp (genOp (M := M) (H := H) g) =
      (genOp (M := M) (H := H) g).comp
        (heckeUTransposeFirstKind M H q hq hqM) := by
  have hUB := heckeUOpV_comm_star_genOp M H hq hqM g
  have hTake := congrArg LinearMap.adjoint hUB
  rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp] at hTake
  have hBad : (star (genOp (M := M) (H := H) g)).adjoint =
      genOp (M := M) (H := H) g := by
    rw [← LinearMap.star_eq_adjoint]
    simp
  have hUad : (heckeUOpV M H q).adjoint =
      heckeUTransposeFirstKind M H q hq hqM :=
    (heckeUTransposeFirstKind_eq_adjoint M H hq hqM).symm
  rw [hBad, hUad] at hTake
  exact hTake.symm

private theorem heckeUTransposeFirstKind_oldformFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) {q : ℕ} [NeZero q]
    (hq : q.Prime) (hqM : q ∣ M) :
    ∀ x ∈ oldformFirstKind M H,
      heckeUTransposeFirstKind M H q hq hqM x ∈ oldformFirstKind M H := by
  classical
  let T := heckeUTransposeFirstKind M H q hq hqM
  have hT_eig : ∀ (x : FirstKind (XH M H)) (χ : GenIdx M → ℂ),
      IsGoodEigenFirstKind M H x χ →
        IsGoodEigenFirstKind M H (T x) χ := by
    intro x χ hx g
    calc
      genOp (M := M) (H := H) g (T x) =
          T (genOp (M := M) (H := H) g x) :=
        (LinearMap.congr_fun
          (heckeUTransposeFirstKind_comm_genOp M H hq hqM g) x).symm
      _ = T (χ g • x) := by rw [hx g]
      _ = χ g • T x := by rw [map_smul]
  obtain ⟨b, χb, hχb⟩ := exists_orthonormalBasis_oldformFirstKind M H
  have hTbj : ∀ j, T (b j : FirstKind (XH M H)) ∈ oldformFirstKind M H := by
    intro j
    let x : FirstKind (XH M H) := b j
    have hx_old : x ∈ oldformFirstKind M H := (b j).2
    have hx_eig : IsGoodEigenFirstKind M H x (fun g => χb g j) := by
      intro g
      have h := congrArg
        (fun y : oldformFirstKind M H => (y : FirstKind (XH M H))) (hχb g j)
      simpa [oldformGenOp, x] using h
    have hx_ne : x ≠ 0 := by
      intro hzero
      have hnorm := b.orthonormal.1 j
      have hbj : b j = 0 := Subtype.ext hzero
      rw [hbj] at hnorm
      simp at hnorm
    obtain ⟨y, hy_old, hy_eig, hy_a1⟩ :=
      exists_old_eigen_cusp_a1_ne_zero_aux M (NeZero.ne M) H x
        (fun g => χb g j) hx_old hx_eig hx_ne
    let Tx : FirstKind (XH M H) := T x
    let Tx_cusp : SH M H := (periodNormalizedEquiv M H).symm Tx
    have hETx : periodNormalizedEquiv M H Tx_cusp = Tx :=
      (periodNormalizedEquiv M H).apply_symm_apply Tx
    have hTx_eig_first : IsGoodEigenFirstKind M H Tx (fun g => χb g j) :=
      hT_eig x (fun g => χb g j) hx_eig
    have hTx_cusp_eig : IsGoodEigenCusp M H Tx_cusp (fun g => χb g j) :=
      eigenform_of_genOp_eigenvector_all M H Tx_cusp Tx hETx _ hTx_eig_first
    let c : ℂ := ModularFormClass.qCoeff (⇑Tx_cusp : UpperHalfPlane → ℂ) 1 /
      ModularFormClass.qCoeff (⇑y : UpperHalfPlane → ℂ) 1
    let Hform : SH M H := Tx_cusp - c • y
    have hH_eig : IsGoodEigenCusp M H Hform (fun g => χb g j) :=
      isGoodEigenCusp_sub_smul M H hTx_cusp_eig hy_eig c
    have hH_a1 : ModularFormClass.qCoeff
        (⇑Hform : UpperHalfPlane → ℂ) 1 = 0 := by
      dsimp [Hform]
      rw [qCoeff_sub_SH, qCoeff_smul_SH]
      dsimp [c]
      field_simp [hy_a1]
      ring
    have hH_old : Hform ∈ CuspForm.oldformSpaceGammaH M H := by
      apply CuspForm.atkinLehner_oldform_gammaH_of_qCoeff_coprime_eq_zero H Hform
      intro n hn
      exact qCoeff_coprime_eq_zero_of_goodHecke_eigenform_a1_eq_zero M H Hform
        (fun p => χb (Sum.inl p) j) (fun d => χb (Sum.inr d) j)
        hH_eig.1 hH_eig.2 hH_a1 n hn
    have hTx_eq : Tx = periodNormalizedEquiv M H (Hform + c • y) := by
      have h1 : periodNormalizedEquiv M H Hform =
          Tx - c • periodNormalizedEquiv M H y := by
        dsimp [Hform, Tx_cusp]
        rw [map_sub, map_smul, (periodNormalizedEquiv M H).apply_symm_apply Tx]
      rw [map_add, h1, map_smul]
      exact (sub_add_cancel Tx (c • periodNormalizedEquiv M H y)).symm
    have hTx_mem : Tx ∈ oldformFirstKind M H := by
      rw [hTx_eq]
      exact Submodule.mem_map.mpr
        ⟨Hform + c • y,
          Submodule.add_mem _ hH_old (Submodule.smul_mem _ c hy_old), rfl⟩
    change Tx ∈ oldformFirstKind M H
    exact hTx_mem
  intro x hx
  have hxrepr : x = ∑ j, b.repr ⟨x, hx⟩ j • (b j : FirstKind (XH M H)) := by
    have h := congrArg
      (fun y : oldformFirstKind M H => (y : FirstKind (XH M H)))
      (b.sum_repr ⟨x, hx⟩)
    simpa using h.symm
  rw [hxrepr, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (hTbj j)

private theorem heckeUOpV_adjoint_oldformFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) {q : ℕ} [NeZero q]
    (hq : q.Prime) (hqM : q ∣ M) :
    ∀ x ∈ oldformFirstKind M H,
      (heckeUOpV M H q).adjoint x ∈ oldformFirstKind M H := by
  intro x hx
  rw [← heckeUTransposeFirstKind_eq_adjoint M H hq hqM]
  exact heckeUTransposeFirstKind_oldformFirstKind M H hq hqM x hx

/-- `U_q` (`q ∣ M`) preserves the newform subspace. -/
theorem heckeUOpV_newformFirstKind (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) {q : ℕ} [NeZero q]
    (hq : q.Prime) (hqM : q ∣ M) :
    ∀ x ∈ newformFirstKind M H,
      heckeUOpV M H q x ∈ newformFirstKind M H := by
  intro x hx
  change x ∈ (oldformFirstKind M H)ᗮ at hx
  change heckeUOpV M H q x ∈ (oldformFirstKind M H)ᗮ
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro u hu
  rw [← LinearMap.adjoint_inner_left (heckeUOpV M H q) x u]
  exact hx ((heckeUOpV M H q).adjoint u)
    (heckeUOpV_adjoint_oldformFirstKind M H hq hqM u hu)

/-- `U_q` (`q ∣ M`) preserves `newformSpaceGammaH`. -/
theorem heckeULinH_mem_newformSpaceGammaH (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) {q : ℕ} [NeZero q]
    (hq : q.Prime) (hqM : q ∣ M) :
    ∀ f ∈ newformSpaceGammaH M H,
      CuspForm.heckeULinH (H := H) 2 q f ∈ newformSpaceGammaH M H := by
  intro f hf
  have hx : periodNormalizedEquiv M H f ∈ newformFirstKind M H :=
    (mem_newformSpaceGammaH_iff M H f).mp hf
  rw [mem_newformSpaceGammaH_iff]
  rw [diffEquiv_heckeU_comm M H hq hqM f]
  change heckeUOpV M H q (periodNormalizedEquiv M H f) ∈ newformFirstKind M H
  exact heckeUOpV_newformFirstKind M H hq hqM _ hx

/-- On a normalized newform eigenform, `U_q f = a_q(f) f`. -/
theorem heckeULinH_apply_eq_qCoeff_smul_of_newform
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (f : SH M H)
    (hf_new : f ∈ newformSpaceGammaH M H)
    (lam : GoodPrime M → ℂ) (eps : (ZMod M)ˣ → ℂ)
    (hfT : ∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
      CuspForm.heckeTLinH (H := H) 2 hℓ hℓM f = lam ⟨ℓ, hℓ, hℓM⟩ • f)
    (hfD : ∀ d : (ZMod M)ˣ,
      CuspForm.diamondLinH (H := H) 2 d f = eps d • f)
    (hf0 : f ≠ 0)
    (hf1 : ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) 1 = 1)
    {q : ℕ} (hq : q.Prime) (hqM : q ∣ M) :
    CuspForm.heckeULinH (H := H) 2 q f =
      ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) q • f := by
  classical
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have hU_mem : CuspForm.heckeULinH (H := H) 2 q f ∈ newformSpaceGammaH M H :=
    heckeULinH_mem_newformSpaceGammaH M H hq hqM f hf_new
  obtain ⟨hUT, hUD⟩ := heckeULinH_eigenform_of_newform M H f lam eps hfT hfD hq hqM
  obtain ⟨c, hc⟩ := eq_smul_of_eigenform_newform M H f
    (CuspForm.heckeULinH (H := H) 2 q f) hf_new hU_mem lam eps
    hfT hfD hUT hUD hf0
  have hcval : c = ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) q := by
    -- Compare the first coefficients of `U_q f = c • f`.
    have hq1 : ModularFormClass.qCoeff
        (⇑(CuspForm.heckeULinH (H := H) 2 q f) : UpperHalfPlane → ℂ) 1 = c := by
      have := congrArg (fun h : SH M H =>
        ModularFormClass.qCoeff (⇑h : UpperHalfPlane → ℂ) 1) hc
      rw [qCoeff_smul_SH M H c f 1, hf1] at this
      simpa using this
    rw [← hq1]
    simpa using qCoeff_heckeULinH M H hq hqM f 1
  rw [hc, hcval]

/-- **Primitive-form decomposition.**  Every weight-two cusp form on `Γ_H(M)` is
a linear combination of normalized newforms raised from divisors of the level. -/
theorem raisedNewformSpan_eq_top (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) :
    raisedNewformSpan M H = ⊤ :=
  raisedNewformSpan_eq_top_aux M (NeZero.ne M) H

end Hecke

end ModularCurve

end

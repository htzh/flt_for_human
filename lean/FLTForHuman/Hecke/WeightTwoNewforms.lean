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
import FLTForHuman.Hecke.HeckeSpectral
import FLTForHuman.Hecke.PeriodLatticeStability
import FLTForHuman.Modular.Algebra.LevelLowering
import FLTForHuman.Modular.Algebra.CuspFormHecke
import FLTForHuman.ModularForms.HeckeDiagDegeneracy

set_option autoImplicit false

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
    obtain ⟨e, he, hne, g, rfl⟩ := hv
    have he0 : e ≠ 0 := by
      rintro rfl
      exact NeZero.ne M (Nat.eq_zero_of_zero_dvd he)
    have hL0 : M / e ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) he)
        (Nat.pos_of_ne_zero he0)).ne'
    have : NeZero (M / e) := ⟨hL0⟩
    have hℓL : ¬ ℓ ∣ M / e :=
      fun hdiv => hℓM (dvd_trans hdiv (Nat.div_dvd_of_dvd he))
    rw [heckeTLinH_raiseLevelMap M e H he hℓ hℓM g]
    exact Submodule.subset_span
      ⟨e, he, hne,
        CuspForm.heckeTLinH
          (H := H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd he))) 2 hℓ hℓL g, rfl⟩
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
    obtain ⟨e, he, hne, g, rfl⟩ := hv
    have he0 : e ≠ 0 := by
      rintro rfl
      exact NeZero.ne M (Nat.eq_zero_of_zero_dvd he)
    have hL0 : M / e ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) he)
        (Nat.pos_of_ne_zero he0)).ne'
    have : NeZero (M / e) := ⟨hL0⟩
    rw [diamond_raiseLevelMap M e H he g d]
    exact Submodule.subset_span
      ⟨e, he, hne,
        CuspForm.diamondLinH
          (H := H.map (ZMod.unitsMap (Nat.div_dvd_of_dvd he))) 2
          (ZMod.unitsMap (Nat.div_dvd_of_dvd he) d) g, rfl⟩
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

end Hecke

end ModularCurve

end

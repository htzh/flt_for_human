/-
The `p`-adic period-lattice dictionary for `J₁(M)`.

This module connects the rational Hecke action on the `p`-adic Tate module
`RationalTateModule p (JOne M)` with the action of the good Hecke/diamond
subalgebra `goodHeckeSubalgebra M M h` on the rational period lattice
`QPeriodLatticeOfBot M`.

It composes the `J₁(M) ≃⁺ J_H(M, ⊥)` operator dictionary
(`ModularCurve/X1/JHOperatorMatching.lean`) with the `p`-adic period-lattice
comparison `exists_heckeEquivariant_linearEquiv_tateModule_jH_padicInt_tensor_periodLatticeOf`
(`ModularCurve/Period/TatePeriodLatticeEquiv.lean`) and the period-lattice
Hecke operators `heckeTLambda`/`diamondLambda` of
`Hecke/WeightTwoPeriodComplexification.lean`.

The main declarations are the linear equivalences
`periodTateEquiv` and the generator intertwining lemmas
`periodTateEquiv_rationalHeckeOne` and `periodTateEquiv_diamondGen`.

There is no single pin row for this glue; it is a new construction module over
the ported period-lattice and Tate-module assets.
-/
module

public import FLTForHuman.ModularCurve.Period.TatePeriodLatticeEquiv
public import FLTForHuman.ModularCurve.Period.JHPeriodLatticeQuotient
public import FLTForHuman.ModularCurve.Period.PeriodLatticeBasis
public import FLTForHuman.ModularCurve.X1.JHOperatorMatching
public import FLTForHuman.ModularCurve.X1.HeckeModule
public import FLTForHuman.ModularCurve.HeckeDiamondCommute
public import FLTForHuman.Hecke.WeightTwoPeriodComplexification
public import FLTForHuman.Hecke.WeightTwoEigenpacket

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped TensorProduct
open CongruenceSubgroup

namespace ModularCurve

namespace PeriodDictionary

attribute [local instance] ModularCurve.heckeModuleOneBar

private theorem gamma_bot_congruence (M : ℕ) [NeZero M] :
    CongruenceSubgroup.IsCongruenceSubgroup (CohCarrier.GammaH M ⊥) :=
  CongruenceSubgroup.isCongruenceSubgroup_trans _ _
    (CohCarrier.Gamma1_le_GammaH M ⊥) (CongruenceSubgroup.Gamma1_is_congruence M)

abbrev periodLatticeBot (M : ℕ) [NeZero M] :=
  ModularCurve.Hecke.PeriodLatticeOfBot M

private def perL (M : ℕ) [NeZero M] (δ : ↥(CohCarrier.GammaH M ⊥)) : periodLatticeBot M :=
  ⟨ModularCurve.periodOf (CohCarrier.GammaH M ⊥) δ,
    ModularCurve.periodOf_mem_periodLatticeOf (CohCarrier.GammaH M ⊥) δ⟩

/-- The chosen parabolic hom `Γ_H(M, ⊥) → Dual ℂ S₂(Γ_H(M, ⊥))` whose value on `δ`
is `periodOf δ`. -/
private noncomputable def periodPhi (M : ℕ) [NeZero M] :
    Additive ↥(CohCarrier.GammaH M ⊥) →+
      Module.Dual ℂ (CuspForm (CohCarrier.GammaH M ⊥) 2) :=
  Classical.choose
    (ModularCurve.PeriodRealStructureOf.exists_isParabolicHom_apply_eq_periodOf
      (Γ := CohCarrier.GammaH M ⊥))

private theorem periodPhi_ofMul (M : ℕ) [NeZero M] (δ : ↥(CohCarrier.GammaH M ⊥)) :
    periodPhi M (Additive.ofMul δ) =
      ModularCurve.periodOf (CohCarrier.GammaH M ⊥) δ :=
  (Classical.choose_spec
    (ModularCurve.PeriodRealStructureOf.exists_isParabolicHom_apply_eq_periodOf
      (Γ := CohCarrier.GammaH M ⊥))).2 δ

/-- An additive homomorphism `Γ_H(M, ⊥) → Λ_per(M)` sending `δ` to the period
vector `periodOf δ`. -/
private noncomputable def perHom (M : ℕ) [NeZero M] :
    CohCarrier.H1 M ⊥ (periodLatticeBot M) where
  toFun a :=
    ⟨periodPhi M a, by
      have ha : a = Additive.ofMul (Additive.toMul a) := rfl
      rw [ha, periodPhi_ofMul]
      exact ModularCurve.periodOf_mem_periodLatticeOf _ _⟩
  map_zero' := Subtype.ext (map_zero (periodPhi M))
  map_add' a b := Subtype.ext (map_add (periodPhi M) a b)

private theorem perHom_apply (M : ℕ) [NeZero M] (δ : ↥(CohCarrier.GammaH M ⊥)) :
    perHom M (Additive.ofMul δ) = perL M δ := by
  apply Subtype.ext
  exact periodPhi_ofMul M δ

noncomputable def eJHPeriod (M p : ℕ) [NeZero M] [Fact p.Prime] :
    TateModule p (JH M ⊥) ≃ₗ[ℤ_[p]] ℤ_[p] ⊗[ℤ] periodLatticeBot M :=
  Classical.choose
    (exists_heckeEquivariant_linearEquiv_tateModule_jH_padicInt_tensor_periodLatticeOf
      M p ⊥ ∅ (heckeDiamondInputsHAll M ⊥))

private theorem eJHPeriod_spec (M p : ℕ) [NeZero M] [Fact p.Prime] :
    ∀ (g : CohCarrier.Gen M ∅) (ψ : CohCarrier.H1 M ⊥ ℤ_[p]),
      ψ ∈ ModularCurve.Period.parabolicHoms ℤ_[p] (CohCarrier.GammaH M ⊥) ℤ_[p] →
      ∀ (χ χ' : ↥(periodLatticeBot M) →ₗ[ℤ] ℤ_[p]),
        (∀ δ : ↥(CohCarrier.GammaH M ⊥),
          χ (perL M δ) = ψ (Additive.ofMul δ)) →
        (∀ δ : ↥(CohCarrier.GammaH M ⊥),
          χ' (perL M δ) = CohCarrier.opFamily M ⊥ ∅ ℤ_[p] g ψ (Additive.ofMul δ)) →
        ∀ x : TateModule p (JH M ⊥),
          χ'.liftBaseChange ℤ_[p] (eJHPeriod M p x) =
            χ.liftBaseChange ℤ_[p] (eJHPeriod M p (tateGenOpH M ⊥ ∅ p g x)) :=
  Classical.choose_spec
    (exists_heckeEquivariant_linearEquiv_tateModule_jH_padicInt_tensor_periodLatticeOf
      M p ⊥ ∅ (heckeDiamondInputsHAll M ⊥))

private theorem heckeT_apply_sum (M : ℕ) [NeZero M] {ℓ : ℕ} [NeZero ℓ]
    {C : Type*} [AddCommGroup C] (ψ : CohCarrier.H1 M ⊥ C)
    (u : ↥(CohCarrier.GammaH M ⊥))
    [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers u)
      (↥(CohCarrier.GammaH M ⊥) ⧸ CohCarrier.GammaHUpper M ⊥ ℓ)))] :
    CohCarrier.heckeT M ⊥ ℓ C ψ (Additive.ofMul u) =
      ∑ O : Quotient (MulAction.orbitRel (Subgroup.zpowers u)
          (↥(CohCarrier.GammaH M ⊥) ⧸ CohCarrier.GammaHUpper M ⊥ ℓ)),
        ψ (Additive.ofMul (CohCarrier.conjL M ⊥ ℓ
          ⟨O.out.out⁻¹ * u ^ Function.minimalPeriod (u • ·) O.out * O.out.out,
            QuotientGroup.out_conj_pow_minimalPeriod_mem _ u O.out⟩)) := by
  classical
  change Multiplicative.toAdd (MonoidHom.transfer
    ((AddMonoidHom.toMultiplicativeRight ψ).comp (CohCarrier.conjL M ⊥ ℓ)) u) = _
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot, toAdd_prod]
  rfl

private theorem heckeT_comp' (M : ℕ) [NeZero M] {ℓ : ℕ} [NeZero ℓ]
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] (h : A →+ B)
    (φ : CohCarrier.H1 M ⊥ A) :
    CohCarrier.heckeT M ⊥ ℓ B (h.comp φ) =
      h.comp (CohCarrier.heckeT M ⊥ ℓ A φ) := by
  refine AddMonoidHom.ext fun a => ?_
  set u := Additive.toMul a with hu
  have ha : a = Additive.ofMul u := rfl
  have : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers u)
      (↥(CohCarrier.GammaH M ⊥) ⧸ CohCarrier.GammaHUpper M ⊥ ℓ))) :=
    Fintype.ofFinite _
  rw [ha, AddMonoidHom.comp_apply, heckeT_apply_sum M (h.comp φ) u,
    heckeT_apply_sum M φ u, map_sum]
  rfl

private theorem diamondRaw_comp' (M : ℕ) [NeZero M] (σ : CongruenceSubgroup.Gamma0 M)
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] (h : A →+ B)
    (φ : CohCarrier.H1 M ⊥ A) :
    CohCarrier.diamondRaw M ⊥ B σ (h.comp φ) =
      h.comp (CohCarrier.diamondRaw M ⊥ A σ φ) :=
  AddMonoidHom.ext fun _ => rfl

variable (p : ℕ) [Fact p.Prime]

/-- The additive hom `evalAt f : Λ →+ ℂ` evaluating a period vector at the cusp form `f`. -/
private def evalAt (M : ℕ) [NeZero M] (f : CuspForm (CohCarrier.GammaH M ⊥) 2) :
    periodLatticeBot M →+ ℂ where
  toFun l := (l : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M ⊥) 2)) f
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem evalAt_perHom (M : ℕ) [NeZero M] (f : CuspForm (CohCarrier.GammaH M ⊥) 2) :
    (evalAt M f).comp (perHom M) =
      ModularCurve.periodMapOf (CohCarrier.GammaH M ⊥) f := by
  refine AddMonoidHom.ext fun a => ?_
  induction a using Additive.rec with
  | ofMul γ =>
    change (evalAt M f) (perHom M (Additive.ofMul γ)) =
      ModularCurve.periodMapOf (CohCarrier.GammaH M ⊥) f (Additive.ofMul γ)
    rw [perHom_apply]
    change (perL M γ : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M ⊥) 2)) f =
      ModularCurve.periodMapOf (CohCarrier.GammaH M ⊥) f (Additive.ofMul γ)
    rw [ModularCurve.periodMapOf_apply_eq_periodOf]
    rfl

private theorem heckeTLambda_perL (M : ℕ) [NeZero M] {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) (δ : ↥(CohCarrier.GammaH M ⊥)) :
    ModularCurve.Hecke.heckeTLambda M hℓ hℓM (perL M δ) =
      (CohCarrier.heckeT M ⊥ ℓ (periodLatticeBot M) (perHom M) (Additive.ofMul δ) : periodLatticeBot M) := by
  apply Subtype.ext
  change (CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM).dualMap
      (ModularCurve.periodOf (CohCarrier.GammaH M ⊥) δ) =
    (CohCarrier.heckeT M ⊥ ℓ (periodLatticeBot M) (perHom M) (Additive.ofMul δ) :
      Module.Dual ℂ (CuspForm (CohCarrier.GammaH M ⊥) 2))
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.dualMap_apply]
  rw [← ModularCurve.periodMapOf_apply_eq_periodOf (CohCarrier.GammaH M ⊥)
    ((CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM) f) δ]
  have hper := ModularCurve.periodMapOf_gammaH_eq_heckeT_of_coe_eq_heckeU_add_slash
    M ⊥ hℓ hℓM (CohCarrier.gammaLift M (CohCarrier.unitOfPrimeNotDvd hℓ hℓM))
    (CohCarrier.gammaLift_apply_11 hℓ hℓM) f
    ((CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM) f)
    (CuspForm.coe_heckeTLinH_apply 2 hℓ hℓM (CuspForm.stableT M ⊥ 2 hℓ hℓM) f)
  have h1 : (evalAt M f)
      ((CohCarrier.heckeT M ⊥ ℓ (periodLatticeBot M) (perHom M) (Additive.ofMul δ) : periodLatticeBot M)) =
      (CohCarrier.heckeT M ⊥ ℓ ℂ
        (ModularCurve.periodMapOf (CohCarrier.GammaH M ⊥) f)) (Additive.ofMul δ) := by
    rw [← evalAt_perHom M f]
    exact (congrArg (fun T : CohCarrier.H1 M ⊥ ℂ => T (Additive.ofMul δ))
      (heckeT_comp' M (ℓ := ℓ) (evalAt M f) (perHom M))).symm
  change (ModularCurve.periodMapOf (CohCarrier.GammaH M ⊥)
      ((CuspForm.heckeTLinH (H := ⊥) 2 hℓ hℓM) f)) (Additive.ofMul δ) =
    (evalAt M f) ((CohCarrier.heckeT M ⊥ ℓ (periodLatticeBot M) (perHom M)
      (Additive.ofMul δ) : periodLatticeBot M))
  rw [h1]
  exact congrArg (fun T : CohCarrier.H1 M ⊥ ℂ => T (Additive.ofMul δ)) hper

private theorem diamondLambda_perL (M : ℕ) [NeZero M] (u : (ZMod M)ˣ)
    (δ : ↥(CohCarrier.GammaH M ⊥)) :
    ModularCurve.Hecke.diamondLambda M u (perL M δ) =
      (CohCarrier.diamondRaw M ⊥ (periodLatticeBot M) (CohCarrier.gammaLift M u) (perHom M)
        (Additive.ofMul δ) : periodLatticeBot M) := by
  apply Subtype.ext
  change (CuspForm.diamondLinH (H := ⊥) 2 u).dualMap
      (ModularCurve.periodOf (CohCarrier.GammaH M ⊥) δ) =
    (CohCarrier.diamondRaw M ⊥ (periodLatticeBot M) (CohCarrier.gammaLift M u) (perHom M)
      (Additive.ofMul δ) : Module.Dual ℂ (CuspForm (CohCarrier.GammaH M ⊥) 2))
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.dualMap_apply]
  rw [← ModularCurve.periodMapOf_apply_eq_periodOf (CohCarrier.GammaH M ⊥)
    ((CuspForm.diamondLinH (H := ⊥) 2 u) f) δ]
  have hper := ModularCurve.periodMapOf_gammaH_eq_diamondRaw_of_coe_eq_slash M ⊥
    (CohCarrier.gammaLift M u) f ((CuspForm.diamondLinH (H := ⊥) 2 u) f)
    (CuspForm.coe_diamondLinH_apply 2 (CuspForm.stableD M ⊥ 2) u f)
  have h1 : (evalAt M f)
      ((CohCarrier.diamondRaw M ⊥ (periodLatticeBot M) (CohCarrier.gammaLift M u) (perHom M)
        (Additive.ofMul δ) : periodLatticeBot M)) =
      (CohCarrier.diamondRaw M ⊥ ℂ (CohCarrier.gammaLift M u)
        (ModularCurve.periodMapOf (CohCarrier.GammaH M ⊥) f)) (Additive.ofMul δ) := by
    rw [← evalAt_perHom M f]
    exact (congrArg (fun T : CohCarrier.H1 M ⊥ ℂ => T (Additive.ofMul δ))
      (diamondRaw_comp' M (CohCarrier.gammaLift M u) (evalAt M f) (perHom M))).symm
  change (ModularCurve.periodMapOf (CohCarrier.GammaH M ⊥)
      ((CuspForm.diamondLinH (H := ⊥) 2 u) f)) (Additive.ofMul δ) =
    (evalAt M f) ((CohCarrier.diamondRaw M ⊥ (periodLatticeBot M) (CohCarrier.gammaLift M u)
      (perHom M) (Additive.ofMul δ) : periodLatticeBot M))
  rw [h1]
  exact congrArg (fun T : CohCarrier.H1 M ⊥ ℂ => T (Additive.ofMul δ)) hper

/-- A functional matching a cohomology class on periods commutes with `heckeTLambda`. -/
private theorem chi_heckeTLambda_perL (M : ℕ) [NeZero M] {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) (ψ : CohCarrier.H1 M ⊥ ℤ_[p])
    (χ : ↥(periodLatticeBot M) →ₗ[ℤ] ℤ_[p])
    (hχ : ∀ δ : ↥(CohCarrier.GammaH M ⊥),
      χ (perL M δ) = ψ (Additive.ofMul δ))
    (δ : ↥(CohCarrier.GammaH M ⊥)) :
    χ (ModularCurve.Hecke.heckeTLambda M hℓ hℓM (perL M δ)) =
      CohCarrier.opFamily M ⊥ ∅ ℤ_[p]
        (.T ℓ hℓ (by simp) hℓM) ψ (Additive.ofMul δ) := by
  rw [heckeTLambda_perL M hℓ hℓM δ]
  rw [CohCarrier.opFamily, CohCarrier.heckeTL_apply]
  let χa : periodLatticeBot M →+ ℤ_[p] := χ.toAddMonoidHom
  have hcomp : χa.comp (perHom M) = ψ := by
    refine AddMonoidHom.ext fun a => ?_
    induction a using Additive.rec with
    | ofMul γ =>
      change χ (perHom M (Additive.ofMul γ)) = ψ (Additive.ofMul γ)
      rw [perHom_apply, hχ]
  calc
    χ ((CohCarrier.heckeT M ⊥ ℓ (periodLatticeBot M) (perHom M) (Additive.ofMul δ) : periodLatticeBot M))
        = (χa.comp (CohCarrier.heckeT M ⊥ ℓ (periodLatticeBot M) (perHom M))) (Additive.ofMul δ) := rfl
    _ = CohCarrier.heckeT M ⊥ ℓ ℤ_[p] (χa.comp (perHom M)) (Additive.ofMul δ) :=
          congrArg (fun f : CohCarrier.H1 M ⊥ ℤ_[p] => f (Additive.ofMul δ))
            (heckeT_comp' M (ℓ := ℓ) χa (perHom M)).symm
    _ = CohCarrier.heckeT M ⊥ ℓ ℤ_[p] ψ (Additive.ofMul δ) := by rw [hcomp]

/-- A functional matching a cohomology class on periods commutes with `diamondLambda`. -/
private theorem chi_diamondLambda_perL (M : ℕ) [NeZero M] (u : (ZMod M)ˣ)
    (ψ : CohCarrier.H1 M ⊥ ℤ_[p])
    (χ : ↥(periodLatticeBot M) →ₗ[ℤ] ℤ_[p])
    (hχ : ∀ δ : ↥(CohCarrier.GammaH M ⊥),
      χ (perL M δ) = ψ (Additive.ofMul δ))
    (δ : ↥(CohCarrier.GammaH M ⊥)) :
    χ (ModularCurve.Hecke.diamondLambda M u (perL M δ)) =
      CohCarrier.opFamily M ⊥ ∅ ℤ_[p] (.dia u) ψ (Additive.ofMul δ) := by
  rw [diamondLambda_perL M u δ]
  rw [CohCarrier.opFamily,
    CohCarrier.diamondL_eq_diamondRaw M ⊥ ℤ_[p] u (CohCarrier.gammaLift M u)
      (CohCarrier.gamma0Units_gammaLift u)]
  let χa : periodLatticeBot M →+ ℤ_[p] := χ.toAddMonoidHom
  have hcomp : χa.comp (perHom M) = ψ := by
    refine AddMonoidHom.ext fun a => ?_
    induction a using Additive.rec with
    | ofMul γ =>
      change χ (perHom M (Additive.ofMul γ)) = ψ (Additive.ofMul γ)
      rw [perHom_apply, hχ]
  calc
    χ ((CohCarrier.diamondRaw M ⊥ (periodLatticeBot M) (CohCarrier.gammaLift M u) (perHom M)
        (Additive.ofMul δ) : periodLatticeBot M))
        = (χa.comp (CohCarrier.diamondRaw M ⊥ (periodLatticeBot M) (CohCarrier.gammaLift M u)
            (perHom M))) (Additive.ofMul δ) := rfl
    _ = CohCarrier.diamondRaw M ⊥ ℤ_[p] (CohCarrier.gammaLift M u)
          (χa.comp (perHom M)) (Additive.ofMul δ) :=
          congrArg (fun f : CohCarrier.H1 M ⊥ ℤ_[p] => f (Additive.ofMul δ))
            (diamondRaw_comp' M (CohCarrier.gammaLift M u) χa (perHom M)).symm
    _ = CohCarrier.diamondRaw M ⊥ ℤ_[p] (CohCarrier.gammaLift M u) ψ
          (Additive.ofMul δ) := by rw [hcomp]

/-! ## Coordinate functionals and separation -/

private noncomputable def latDim (M : ℕ) [NeZero M] : ℕ :=
  Classical.choose
    (ModularCurve.exists_basis_periodLatticeOf_linearIndependent_real_span_eq_top_of_isCongruenceSubgroup
      (CohCarrier.GammaH M ⊥) (gamma_bot_congruence M))

private noncomputable def latBasis (M : ℕ) [NeZero M] :
    Module.Basis (Fin (latDim M)) ℤ (periodLatticeBot M) :=
  Classical.choose (Classical.choose_spec
    (ModularCurve.exists_basis_periodLatticeOf_linearIndependent_real_span_eq_top_of_isCongruenceSubgroup
      (CohCarrier.GammaH M ⊥) (gamma_bot_congruence M)))

private noncomputable def castZLin (p : ℕ) [Fact p.Prime] : ℤ →ₗ[ℤ] ℤ_[p] where
  toFun n := (n : ℤ_[p])
  map_add' a b := by push_cast; rfl
  map_smul' r a := by
    simp [zsmul_eq_mul, Int.cast_mul]

private noncomputable def coordZ (M : ℕ) [NeZero M] (i : Fin (latDim M)) :
    periodLatticeBot M →ₗ[ℤ] ℤ :=
  (latBasis M).coord i

private noncomputable def coordP (p : ℕ) [Fact p.Prime] (M : ℕ) [NeZero M]
    (i : Fin (latDim M)) : periodLatticeBot M →ₗ[ℤ] ℤ_[p] :=
  (castZLin p).comp (coordZ M i)

private noncomputable def EV (M : ℕ) [NeZero M] :
    ModularCurve.Period.parabolicHoms ℤ (CohCarrier.GammaH M ⊥) ℤ ≃ₗ[ℤ]
      Module.Dual ℤ (periodLatticeBot M) :=
  Classical.choose
    (ModularCurve.exists_linearEquiv_parabolicHoms_dual_periodLatticeOf_apply_periodOf_of_isCongruenceSubgroup
      (CohCarrier.GammaH M ⊥) (gamma_bot_congruence M))

private theorem EV_period (M : ℕ) [NeZero M]
    (ψ : ModularCurve.Period.parabolicHoms ℤ (CohCarrier.GammaH M ⊥) ℤ)
    (δ : ↥(CohCarrier.GammaH M ⊥)) :
    EV M ψ (perL M δ) = (ψ : Additive ↥(CohCarrier.GammaH M ⊥) →+ ℤ) (Additive.ofMul δ) :=
  (Classical.choose_spec
    (ModularCurve.exists_linearEquiv_parabolicHoms_dual_periodLatticeOf_apply_periodOf_of_isCongruenceSubgroup
      (CohCarrier.GammaH M ⊥) (gamma_bot_congruence M))) ψ δ

private noncomputable def psiZ (M : ℕ) [NeZero M] (i : Fin (latDim M)) :
    ModularCurve.Period.parabolicHoms ℤ (CohCarrier.GammaH M ⊥) ℤ :=
  (EV M).symm (coordZ M i)

private noncomputable def psiP (p : ℕ) [Fact p.Prime] (M : ℕ) [NeZero M]
    (i : Fin (latDim M)) : CohCarrier.H1 M ⊥ ℤ_[p] :=
  (Int.castRingHom ℤ_[p]).toAddMonoidHom.comp
    (psiZ M i : Additive ↥(CohCarrier.GammaH M ⊥) →+ ℤ)

private theorem psiP_mem (p : ℕ) [Fact p.Prime] (M : ℕ) [NeZero M]
    (i : Fin (latDim M)) :
    psiP p M i ∈ ModularCurve.Period.parabolicHoms ℤ_[p]
      (CohCarrier.GammaH M ⊥) ℤ_[p] := by
  have hmem : ModularCurve.Period.IsParabolicHom (CohCarrier.GammaH M ⊥)
      (psiZ M i : Additive ↥(CohCarrier.GammaH M ⊥) →+ ℤ) :=
    (ModularCurve.Period.mem_parabolicHoms_iff).mp (psiZ M i).2
  change ModularCurve.Period.IsParabolicHom (CohCarrier.GammaH M ⊥) (psiP p M i)
  intro γ hγ
  change ((psiZ M i : Additive ↥(CohCarrier.GammaH M ⊥) →+ ℤ) (Additive.ofMul γ) : ℤ_[p]) = 0
  rw [hmem γ hγ]
  simp

private theorem coordP_perL (p : ℕ) [Fact p.Prime] (M : ℕ) [NeZero M]
    (i : Fin (latDim M)) (δ : ↥(CohCarrier.GammaH M ⊥)) :
    coordP p M i (perL M δ) = psiP p M i (Additive.ofMul δ) := by
  have h := EV_period M (psiZ M i) δ
  have hsymm : EV M (psiZ M i) = coordZ M i := (EV M).apply_symm_apply (coordZ M i)
  rw [hsymm] at h
  change ((coordZ M i (perL M δ) : ℤ) : ℤ_[p]) =
    (((psiZ M i : Additive ↥(CohCarrier.GammaH M ⊥) →+ ℤ) (Additive.ofMul δ) : ℤ) : ℤ_[p])
  rw [h]

private theorem liftBaseChange_comp_eq (p : ℕ) [Fact p.Prime] (M : ℕ) [NeZero M]
    (χ : ↥(periodLatticeBot M) →ₗ[ℤ] ℤ_[p]) (T : Module.End ℤ (periodLatticeBot M))
    (z : ℤ_[p] ⊗[ℤ] periodLatticeBot M) :
    (χ.comp T).liftBaseChange ℤ_[p] z =
      χ.liftBaseChange ℤ_[p] ((LinearMap.baseChange ℤ_[p] T) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a l =>
    simp only [LinearMap.comp_apply, LinearMap.liftBaseChange_tmul, LinearMap.baseChange_tmul]
  | add z w hz hw => simp only [map_add, hz, hw]

private theorem basis_repr_eq_coordP (p : ℕ) [Fact p.Prime] (M : ℕ) [NeZero M]
    (i : Fin (latDim M)) (z : ℤ_[p] ⊗[ℤ] periodLatticeBot M) :
    ((latBasis M).baseChange ℤ_[p]).repr z i =
      (coordP p M i).liftBaseChange ℤ_[p] z := by
  induction z using TensorProduct.inductionOn with
  | tmul a y =>
    rw [Module.Basis.baseChange_repr_tmul, LinearMap.liftBaseChange_tmul]
    change (latBasis M).repr y i • a = a • ((latBasis M).coord i y : ℤ_[p])
    rw [Module.Basis.coord_apply]
    rw [← Int.cast_smul_eq_zsmul ℤ_[p]]
    simp [mul_comm]
  | add z w hz hw => simp [map_add, hz, hw]

/-- Intertwining of `tateGenOpH (.T ℓ ...)` with the period-lattice operator
`heckeTLambda`. -/
private theorem eJHPeriod_tateGenOpH_T (M p : ℕ) [NeZero M] [Fact p.Prime]
    {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (x : TateModule p (JH M ⊥)) :
    eJHPeriod M p (tateGenOpH M ⊥ ∅ p (.T ℓ hℓ (by simp) hℓM) x) =
      (LinearMap.baseChange ℤ_[p] (ModularCurve.Hecke.heckeTLambda M hℓ hℓM))
        (eJHPeriod M p x) := by
  set z1 := eJHPeriod M p (tateGenOpH M ⊥ ∅ p (.T ℓ hℓ (by simp) hℓM) x)
  set z2 := (LinearMap.baseChange ℤ_[p]
    (ModularCurve.Hecke.heckeTLambda M hℓ hℓM)) (eJHPeriod M p x)
  have hrepr : ((latBasis M).baseChange ℤ_[p]).repr z1 =
      ((latBasis M).baseChange ℤ_[p]).repr z2 := by
    apply Finsupp.ext
    intro i
    rw [basis_repr_eq_coordP p M i z1, basis_repr_eq_coordP p M i z2]
    have hspec := eJHPeriod_spec M p (.T ℓ hℓ (by simp) hℓM) (psiP p M i)
      (psiP_mem p M i) (coordP p M i)
      ((coordP p M i).comp (ModularCurve.Hecke.heckeTLambda M hℓ hℓM))
      (coordP_perL p M i)
      (fun δ => by
        rw [LinearMap.comp_apply]
        exact chi_heckeTLambda_perL (p := p) (M := M) (hℓ := hℓ) (hℓM := hℓM)
          (ψ := psiP p M i) (χ := coordP p M i)
          (hχ := coordP_perL p M i) (δ := δ)) x
    rw [liftBaseChange_comp_eq] at hspec
    exact hspec.symm
  exact (latBasis M).baseChange ℤ_[p] |>.repr.injective hrepr

/-- Intertwining of `tateGenOpH (.dia u)` with the period-lattice operator
`diamondLambda`. -/
private theorem eJHPeriod_tateGenOpH_dia (M p : ℕ) [NeZero M] [Fact p.Prime]
    (u : (ZMod M)ˣ) (x : TateModule p (JH M ⊥)) :
    eJHPeriod M p (tateGenOpH M ⊥ ∅ p (.dia u) x) =
      (LinearMap.baseChange ℤ_[p] (ModularCurve.Hecke.diamondLambda M u))
        (eJHPeriod M p x) := by
  set z1 := eJHPeriod M p (tateGenOpH M ⊥ ∅ p (.dia u) x)
  set z2 := (LinearMap.baseChange ℤ_[p]
    (ModularCurve.Hecke.diamondLambda M u)) (eJHPeriod M p x)
  have hrepr : ((latBasis M).baseChange ℤ_[p]).repr z1 =
      ((latBasis M).baseChange ℤ_[p]).repr z2 := by
    apply Finsupp.ext
    intro i
    rw [basis_repr_eq_coordP p M i z1, basis_repr_eq_coordP p M i z2]
    have hspec := eJHPeriod_spec M p (.dia u) (psiP p M i)
      (psiP_mem p M i) (coordP p M i)
      ((coordP p M i).comp (ModularCurve.Hecke.diamondLambda M u))
      (coordP_perL p M i)
      (fun δ => by
        rw [LinearMap.comp_apply]
        exact chi_diamondLambda_perL (p := p) (M := M) (u := u)
          (ψ := psiP p M i) (χ := coordP p M i)
          (hχ := coordP_perL p M i) (δ := δ)) x
    rw [liftBaseChange_comp_eq] at hspec
    exact hspec.symm
  exact (latBasis M).baseChange ℤ_[p] |>.repr.injective hrepr

noncomputable def eisensteinJHPeriodComplex (M p : ℕ) [NeZero M] [Fact p.Prime] :
    RationalTateModule p (JH M ⊥) ≃ₗ[ℚ_[p]] ℚ_[p] ⊗[ℤ_[p]] (ℤ_[p] ⊗[ℤ] periodLatticeBot M) :=
  (eJHPeriod M p).baseChange ℤ_[p] ℚ_[p] (TateModule p (JH M ⊥))
    (ℤ_[p] ⊗[ℤ] periodLatticeBot M)

noncomputable abbrev cancelIntegralTensor (M p : ℕ) [NeZero M] [Fact p.Prime] :
    ℚ_[p] ⊗[ℤ_[p]] (ℤ_[p] ⊗[ℤ] periodLatticeBot M) ≃ₗ[ℚ_[p]] ℚ_[p] ⊗[ℤ] periodLatticeBot M :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℤ_[p] ℚ_[p] ℚ_[p] (periodLatticeBot M)

noncomputable abbrev cancelRationalTensor (M p : ℕ) [NeZero M] [Fact p.Prime] :
    ℚ_[p] ⊗[ℚ] ModularCurve.Hecke.QPeriodLatticeOfBot M ≃ₗ[ℚ_[p]]
      ℚ_[p] ⊗[ℤ] periodLatticeBot M :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℚ_[p] ℚ_[p] (periodLatticeBot M)

/-- The `ℚ_[p]`-rational period-lattice equivalence for `J₁(M)`. -/
noncomputable def periodTateEquiv (M p : ℕ) [NeZero M] [Fact p.Prime] :
    RationalTateModule p (JOne M) ≃ₗ[ℚ_[p]]
      ℚ_[p] ⊗[ℚ] ModularCurve.Hecke.QPeriodLatticeOfBot M :=
  (rationalTateEquivPic0Bot M p).trans
    ((eisensteinJHPeriodComplex M p).trans ((cancelIntegralTensor M p).trans (cancelRationalTensor M p).symm))

private theorem linearEquiv_baseChange_naturality {R A M N : Type*}
    [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (f : Module.End R M) (g : Module.End R N)
    (h : ∀ m, e (f m) = g (e m)) (x : A ⊗[R] M) :
    e.baseChange R A M N ((LinearMap.baseChange A f) x) =
      (LinearMap.baseChange A g) (e.baseChange R A M N x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    simp only [LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul, h m]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem cancel_tower_end (M p : ℕ) [NeZero M] [Fact p.Prime]
    (T : Module.End ℤ (periodLatticeBot M))
    (z : ℚ_[p] ⊗[ℤ_[p]] (ℤ_[p] ⊗[ℤ] periodLatticeBot M)) :
    (cancelRationalTensor M p).symm ((cancelIntegralTensor M p)
        (((LinearMap.baseChange ℤ_[p] T).baseChange ℚ_[p]) z)) =
      (LinearMap.baseChange ℚ_[p] (LinearMap.baseChange ℚ T))
        ((cancelRationalTensor M p).symm ((cancelIntegralTensor M p) z)) := by
  have hZ : ((LinearMap.baseChange ℤ_[p] T).baseChange ℚ_[p]) =
      (cancelIntegralTensor M p).symm.toLinearMap.comp
        ((LinearMap.baseChange ℚ_[p] T).comp (cancelIntegralTensor M p).toLinearMap) :=
    LinearMap.baseChange_baseChange (R := ℤ) (A := ℤ_[p]) (B := ℚ_[p]) (f := T)
  have hQ : ((LinearMap.baseChange ℚ_[p] (LinearMap.baseChange ℚ T))) =
      (cancelRationalTensor M p).symm.toLinearMap.comp
        ((LinearMap.baseChange ℚ_[p] T).comp (cancelRationalTensor M p).toLinearMap) :=
    LinearMap.baseChange_baseChange (R := ℤ) (A := ℚ) (B := ℚ_[p]) (f := T)
  rw [hZ, hQ]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]

/-- The rational `ℚ_[p]`-linear operator induced by `heckeTLambda` on
`ℚ_[p] ⊗[ℚ] QPeriodLatticeOfBot M`. -/
noncomputable def heckeTLambdaRat (M p : ℕ) [NeZero M] [Fact p.Prime]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    Module.End ℚ_[p] (ℚ_[p] ⊗[ℚ] ModularCurve.Hecke.QPeriodLatticeOfBot M) :=
  LinearMap.baseChange ℚ_[p]
    (LinearMap.baseChange ℚ (ModularCurve.Hecke.heckeTLambda M hℓ hℓM))

/-- The rational `ℚ_[p]`-linear operator induced by `diamondLambda` on
`ℚ_[p] ⊗[ℚ] QPeriodLatticeOfBot M`. -/
noncomputable def diamondLambdaRat (M p : ℕ) [NeZero M] [Fact p.Prime]
    (u : (ZMod M)ˣ) :
    Module.End ℚ_[p] (ℚ_[p] ⊗[ℚ] ModularCurve.Hecke.QPeriodLatticeOfBot M) :=
  LinearMap.baseChange ℚ_[p]
    (LinearMap.baseChange ℚ (ModularCurve.Hecke.diamondLambda M u))

/-- Intertwining of the rational Hecke operator `T_ℓ` at level `M` with the
period-lattice operator `heckeTLambda`. -/
theorem periodTateEquiv_rationalHeckeOne (M p : ℕ) [NeZero M] [Fact p.Prime]
    (hcomm : ModularCurve.HeckeDiamondCommuteBar M)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (x : RationalTateModule p (JOne M)) :
    periodTateEquiv M p
        (rationalHeckeRepOne p (JOne M) (heckeGenOne ⟨ℓ, hℓ⟩) x) =
      heckeTLambdaRat M p hℓ hℓM (periodTateEquiv M p x) := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have h1 := rationalTateEquivPic0Bot_heckeGenOne M p hcomm ∅ ℓ hℓ (by simp) hℓM x
  have h2 : ∀ y, eisensteinJHPeriodComplex M p
      ((tateGenOpH M ⊥ ∅ p (.T ℓ hℓ (by simp) hℓM)).baseChange ℚ_[p] y) =
      ((LinearMap.baseChange ℤ_[p] (ModularCurve.Hecke.heckeTLambda M hℓ hℓM)).baseChange
        ℚ_[p]) (eisensteinJHPeriodComplex M p y) := by
    intro y
    exact linearEquiv_baseChange_naturality (R := ℤ_[p]) (A := ℚ_[p])
      (eJHPeriod M p)
      (tateGenOpH M ⊥ ∅ p (.T ℓ hℓ (by simp) hℓM))
      (LinearMap.baseChange ℤ_[p] (ModularCurve.Hecke.heckeTLambda M hℓ hℓM))
      (fun z => eJHPeriod_tateGenOpH_T M p hℓ hℓM z) y
  simp only [periodTateEquiv, LinearEquiv.trans_apply]
  rw [h1, h2]
  exact cancel_tower_end M p (ModularCurve.Hecke.heckeTLambda M hℓ hℓM) _

/-- Intertwining of the rational diamond operator `D_d` (`d` coprime to `M`) at level
`M` with the period-lattice operator `diamondLambda`. -/
theorem periodTateEquiv_diamondGen (M p : ℕ) [NeZero M] [Fact p.Prime]
    (hcomm : ModularCurve.HeckeDiamondCommuteBar M)
    (d : ℕ) (hd : d.Coprime M)
    (x : RationalTateModule p (JOne M)) :
    periodTateEquiv M p
        (rationalHeckeRepOne p (JOne M) (diamondGen d) x) =
      diamondLambdaRat M p (ZMod.unitOfCoprime d hd) (periodTateEquiv M p x) := by
  have h1 := rationalTateEquivPic0Bot_diamondGen M p hcomm ∅ d hd x
  have h2 : ∀ y, eisensteinJHPeriodComplex M p
      ((tateGenOpH M ⊥ ∅ p (.dia (ZMod.unitOfCoprime d hd))).baseChange ℚ_[p] y) =
      ((LinearMap.baseChange ℤ_[p] (ModularCurve.Hecke.diamondLambda M
        (ZMod.unitOfCoprime d hd))).baseChange ℚ_[p]) (eisensteinJHPeriodComplex M p y) := by
    intro y
    exact linearEquiv_baseChange_naturality (R := ℤ_[p]) (A := ℚ_[p])
      (eJHPeriod M p)
      (tateGenOpH M ⊥ ∅ p (.dia (ZMod.unitOfCoprime d hd)))
      (LinearMap.baseChange ℤ_[p] (ModularCurve.Hecke.diamondLambda M
        (ZMod.unitOfCoprime d hd)))
      (fun z => eJHPeriod_tateGenOpH_dia M p (ZMod.unitOfCoprime d hd) z) y
  simp only [periodTateEquiv, LinearEquiv.trans_apply]
  rw [h1, h2]
  exact cancel_tower_end M p (ModularCurve.Hecke.diamondLambda M
    (ZMod.unitOfCoprime d hd)) _

end PeriodDictionary

end ModularCurve

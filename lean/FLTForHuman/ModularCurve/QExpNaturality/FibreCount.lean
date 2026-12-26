/-
  Fibre-count bound for the `j`-map on the `q`-expansion function field at
  level `Γ_H(M)`:
  `ModularCurve.card_fibres_jqModC_qExpFunctionFieldC_gammaH_le_natCard_doubleCoset`.

  Transcribed from the pinned FLT `aa2d8b3`
  `Theorems/Thm_ModularCurve_card_fibres_jqModC_qExpFunctionFieldC_gammaH_le_natCard_doubleCoset.lean`
  and
  `P2M/Sol/S_ModularCurve_card_fibres_jqModC_qExpFunctionFieldC_gammaH_le_natCard_doubleCoset.lean`.
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_card_fibres_jqModC_qExpFunctionFieldC_gammaH_le_natCard_doubleCoset.lean>
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_card_fibres_jqModC_qExpFunctionFieldC_gammaH_le_natCard_doubleCoset.lean>

  Reuses the base-change dictionary `QExpAutBaseChange` and
  `existsUnique_algEquiv_qExpFunctionFieldC_coe_apply_eq_coeffMap`
  (`ModularCurve/X1/CoeffMap.lean`), the mod-`ℓ` diamond system
  `exists_monoidHom_gamma0_algEquiv_qExpFunctionFieldC_zmod`
  (`ModularCurve/XH/ZModDictionary.lean`), the full-level inclusion
  `coe_mem_modularFunctionFieldFullC_of_forall_diamondPullbackModL_apply_eq`
  (`ModularCurve/FullLevelFunctionField.lean`), and both double-coset injections
  `exists_injective_doubleCoset_forall_diamondPullbackModL_smul_place_eq_of_ord_pos`
  (`QExpNaturality/DoubleCosetOrdPos.lean`) and
  `..._of_ord_neg` (`ModularCurve/XH/OrdNegInjection.lean`).

  spec-pin: Theorems/Thm_ModularCurve_card_fibres_jqModC_qExpFunctionFieldC_gammaH_le_natCard_doubleCoset.lean
  spec-pin: P2M/Sol/S_ModularCurve_card_fibres_jqModC_qExpFunctionFieldC_gammaH_le_natCard_doubleCoset.lean
-/
import FLTForHuman.ModularCurve.X1.CoeffMap
import FLTForHuman.ModularCurve.XH.ZModDictionary
import FLTForHuman.ModularCurve.FullLevelFunctionField
import FLTForHuman.ModularCurve.XH.OrdNegInjection
import FLTForHuman.ModularCurve.QExpNaturality.DoubleCosetOrdPos
import FLTForHuman.AlgebraicCurve.WeilExchange.GaloisRamification
import FLTForHuman.ModularCurve.Defs.XHDiamondModL
import FLTForHuman.Modular.Algebra.GammaH
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open ModularCurve IntermediateField HahnSeries CongruenceSubgroup CohCarrier AlgebraicCurve
open scoped MatrixGroups ModularForm

namespace FibreCount

open ModularCurve.QExpAutBaseChange (coeffMap_intSeriesC intSeriesC_ne_zero_iff
  intFormRatiosC_eq_image coeffMap_mem iota coe_iota)

section BaseChange

variable {K₀ K : Type*} [Field K₀] [Field K] (φ : K₀ →+* K) (Γ : Subgroup SL(2, ℤ))

private theorem coeffMap_injective : Function.Injective (coeffMap φ) :=
  ModularCurve.coeffMap_injective φ φ.injective

private def liftAut (σ₀ : qExpFunctionFieldC K₀ Γ ≃ₐ[K₀] qExpFunctionFieldC K₀ Γ) :
    qExpFunctionFieldC K Γ ≃ₐ[K] qExpFunctionFieldC K Γ :=
  (ModularCurve.existsUnique_algEquiv_qExpFunctionFieldC_coe_apply_eq_coeffMap φ Γ σ₀).choose

private theorem liftAut_iota (σ₀ : qExpFunctionFieldC K₀ Γ ≃ₐ[K₀] qExpFunctionFieldC K₀ Γ)
    (x₀ : qExpFunctionFieldC K₀ Γ) :
    liftAut φ Γ σ₀ (iota φ Γ x₀) = iota φ Γ (σ₀ x₀) :=
  Subtype.ext ((ModularCurve.existsUnique_algEquiv_qExpFunctionFieldC_coe_apply_eq_coeffMap
    φ Γ σ₀).choose_spec.1 x₀ (iota φ Γ x₀) rfl)

private theorem liftAut_unique (σ₀ : qExpFunctionFieldC K₀ Γ ≃ₐ[K₀] qExpFunctionFieldC K₀ Γ)
    (τ : qExpFunctionFieldC K Γ ≃ₐ[K] qExpFunctionFieldC K Γ)
    (hτ : ∀ x₀ : qExpFunctionFieldC K₀ Γ, τ (iota φ Γ x₀) = iota φ Γ (σ₀ x₀)) :
    τ = liftAut φ Γ σ₀ := by
  refine (ModularCurve.existsUnique_algEquiv_qExpFunctionFieldC_coe_apply_eq_coeffMap
    φ Γ σ₀).choose_spec.2 τ ?_
  intro x₀ x hx
  have : x = iota φ Γ x₀ := Subtype.ext hx
  rw [this, hτ]
  rfl

private theorem liftAut_one : liftAut φ Γ (1 : qExpFunctionFieldC K₀ Γ ≃ₐ[K₀] qExpFunctionFieldC K₀ Γ) = 1 :=
  (liftAut_unique φ Γ 1 1 fun x₀ => rfl).symm

private theorem liftAut_mul (σ₀ τ₀ : qExpFunctionFieldC K₀ Γ ≃ₐ[K₀] qExpFunctionFieldC K₀ Γ) :
    liftAut φ Γ (σ₀ * τ₀) = liftAut φ Γ σ₀ * liftAut φ Γ τ₀ := by
  refine (liftAut_unique φ Γ (σ₀ * τ₀) _ fun x₀ => ?_).symm
  rw [AlgEquiv.mul_apply, liftAut_iota, liftAut_iota, AlgEquiv.mul_apply]

private def liftHom : (qExpFunctionFieldC K₀ Γ ≃ₐ[K₀] qExpFunctionFieldC K₀ Γ) →*
    (qExpFunctionFieldC K Γ ≃ₐ[K] qExpFunctionFieldC K Γ) where
  toFun := liftAut φ Γ
  map_one' := liftAut_one φ Γ
  map_mul' := liftAut_mul φ Γ

@[scoped simp] private theorem liftHom_apply (σ₀ : qExpFunctionFieldC K₀ Γ ≃ₐ[K₀] qExpFunctionFieldC K₀ Γ) :
    liftHom φ Γ σ₀ = liftAut φ Γ σ₀ := rfl

private theorem exists_iota_eq_of_coe_eq_div (x : qExpFunctionFieldC K Γ) (a b : PowerSeries ℤ)
    (hx : (x : LaurentSeries K) = intSeriesC K a / intSeriesC K b)
    (hmem : intSeriesC K₀ a / intSeriesC K₀ b ∈ qExpFunctionFieldC K₀ Γ) :
    ∃ x₀ : qExpFunctionFieldC K₀ Γ, (x₀ : LaurentSeries K₀) = intSeriesC K₀ a / intSeriesC K₀ b ∧
      iota φ Γ x₀ = x := by
  refine ⟨⟨_, hmem⟩, rfl, Subtype.ext ?_⟩
  rw [coe_iota, hx]
  change coeffMap φ (intSeriesC K₀ a / intSeriesC K₀ b) = _
  rw [map_div₀, coeffMap_intSeriesC, coeffMap_intSeriesC]

end BaseChange

section DiamondK

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [Fact ℓ.Prime]
  (K : Type*) [Field K] [CharP K ℓ]

private abbrev FbK : Type _ := ↥(qExpFunctionFieldC K (GammaH M H))

private def phiK : ZMod ℓ →+* K := ZMod.castHom (dvd_refl ℓ) K

variable {M H ℓ K}

private def rhoF (hℓM : ¬ ℓ ∣ M) : Gamma0 M →* (FbK M H (ZMod ℓ) ≃ₐ[ZMod ℓ] FbK M H (ZMod ℓ)) :=
  (ModularCurve.exists_monoidHom_gamma0_algEquiv_qExpFunctionFieldC_zmod ℓ M hℓM H).choose

variable (K) in

private def rhoK (hℓM : ¬ ℓ ∣ M) : Gamma0 M →* (FbK M H K ≃ₐ[K] FbK M H K) :=
  (liftHom (phiK ℓ K) (GammaH M H)).comp (rhoF (H := H) hℓM)

private theorem rhoK_apply (hℓM : ¬ ℓ ∣ M) (γ : Gamma0 M) :
    rhoK (H := H) K hℓM γ = liftAut (phiK ℓ K) (GammaH M H) (rhoF (H := H) hℓM γ) := rfl

private theorem rhoK_iota (hℓM : ¬ ℓ ∣ M) (γ : Gamma0 M) (x₀ : FbK M H (ZMod ℓ)) :
    rhoK (H := H) K hℓM γ (iota (phiK ℓ K) (GammaH M H) x₀) =
      iota (phiK ℓ K) (GammaH M H) (rhoF (H := H) hℓM γ x₀) := by
  rw [rhoK_apply, liftAut_iota]

private theorem rhoK_pullback (hℓM : ¬ ℓ ∣ M) : IsDiamondPullbackModL K M H (rhoK (H := H) K hℓM) := by
  intro γ k f g f₁ g₁ pf pg pf₁ pg₁ hf hg hf₁ hg₁ hfs hgs hpg x hx
  obtain ⟨_, h2, -, -, -⟩ :=
    (ModularCurve.exists_monoidHom_gamma0_algEquiv_qExpFunctionFieldC_zmod ℓ M hℓM H).choose_spec
  have hpg0 : intSeriesC (ZMod ℓ) pg ≠ 0 := (intSeriesC_ne_zero_iff (phiK ℓ K) pg).mp hpg

  have hmem : intSeriesC (ZMod ℓ) pf₁ / intSeriesC (ZMod ℓ) pg₁ ∈
      qExpFunctionFieldC (ZMod ℓ) (GammaH M H) := by
    by_cases h0 : intSeriesC (ZMod ℓ) pg₁ = 0
    · rw [h0, div_zero]; exact zero_mem _
    · exact div_mem_qExpFunctionFieldC f₁ g₁ hf₁ hg₁ h0
  obtain ⟨x₀, hx₀, rfl⟩ := exists_iota_eq_of_coe_eq_div (phiK ℓ K) (GammaH M H) x pf₁ pg₁ hx hmem
  rw [rhoK_iota, coe_iota,
    show ((rhoF (H := H) hℓM γ x₀ : FbK M H (ZMod ℓ)) : LaurentSeries (ZMod ℓ)) = _ from
      h2 γ k f g f₁ g₁ pf pg pf₁ pg₁ hf hg hf₁ hg₁ hfs hgs hpg0 x₀ hx₀,
    map_div₀, coeffMap_intSeriesC, coeffMap_intSeriesC]

private theorem rhoK_eq_one_of_mem_sup (hℓM : ¬ ℓ ∣ M) (γ : Gamma0 M)
    (hγ : (γ : SL(2, ℤ)) ∈ GammaH M (H ⊔ Subgroup.zpowers (-1))) : rhoK (H := H) K hℓM γ = 1 := by
  obtain ⟨-, -, h3, -, -⟩ :=
    (ModularCurve.exists_monoidHom_gamma0_algEquiv_qExpFunctionFieldC_zmod ℓ M hℓM H).choose_spec
  rw [rhoK_apply, show rhoF (H := H) hℓM γ = 1 from h3 γ hγ, liftAut_one]

private theorem rhoK_eq_one_of_mem (hℓM : ¬ ℓ ∣ M) (γ : Gamma0 M)
    (hγ : (γ : SL(2, ℤ)) ∈ GammaH M H) : rhoK (H := H) K hℓM γ = 1 :=
  rhoK_eq_one_of_mem_sup hℓM γ (GammaH_mono le_sup_left hγ)

private theorem full_le (hℓM : ¬ ℓ ∣ M) :
    modularFunctionFieldFullC K M ≤ qExpFunctionFieldC K (GammaH M H) := by
  obtain ⟨-, -, -, h4, -⟩ :=
    (ModularCurve.exists_monoidHom_gamma0_algEquiv_qExpFunctionFieldC_zmod ℓ M hℓM H).choose_spec
  rw [modularFunctionFieldFullC, adjoin_le_iff]
  rintro y ⟨d, hne, hd, rfl⟩
  haveI := hne
  have h0 : qExpand (ZMod ℓ) d (jqModC (ZMod ℓ)) ∈ qExpFunctionFieldC (ZMod ℓ) (GammaH M H) :=
    h4 (jqModCd_mem_full (ZMod ℓ) M hd)
  have := coeffMap_mem (phiK ℓ K) (GammaH M H) h0
  rwa [coeffMap_qExpand, coeffMap_jqModC] at this

private theorem rhoK_apply_eq_self_of_mem_full (hℓM : ¬ ℓ ∣ M) (γ : Gamma0 M) (x : FbK M H K)
    (hx : (x : LaurentSeries K) ∈ modularFunctionFieldFullC K M) : rhoK (H := H) K hℓM γ x = x := by
  obtain ⟨-, -, -, h4, h5⟩ :=
    (ModularCurve.exists_monoidHom_gamma0_algEquiv_qExpFunctionFieldC_zmod ℓ M hℓM H).choose_spec

  let E : IntermediateField K (FbK M H K) :=
    { carrier := {y | rhoK (H := H) K hℓM γ y = y}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul] at *; rw [ha, hb]
      one_mem' := map_one _
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *; rw [ha, hb]
      zero_mem' := map_zero _
      algebraMap_mem' := fun c => (rhoK (H := H) K hℓM γ).commutes c
      inv_mem' := fun x hx => by
        simp only [Set.mem_ofPred_eq, map_inv₀] at *; rw [hx] }
  have hE : ∀ z : FbK M H K, z ∈ E ↔ rhoK (H := H) K hℓM γ z = z := fun z => Iff.rfl
  suffices hle : modularFunctionFieldFullC K M ≤ IntermediateField.lift E by
    have := hle hx
    exact (hE x).mp ((mem_lift x).mp this)
  rw [modularFunctionFieldFullC, adjoin_le_iff]
  rintro y ⟨d, hne, hd, rfl⟩
  haveI := hne
  have h0 : qExpand (ZMod ℓ) d (jqModC (ZMod ℓ)) ∈ qExpFunctionFieldC (ZMod ℓ) (GammaH M H) :=
    h4 (jqModCd_mem_full (ZMod ℓ) M hd)
  have hfix0 : rhoF (H := H) hℓM γ ⟨_, h0⟩ = ⟨_, h0⟩ := h5 γ ⟨_, h0⟩ (jqModCd_mem_full (ZMod ℓ) M hd)
  have hmemK : qExpand K d (jqModC K) ∈ qExpFunctionFieldC K (GammaH M H) := by
    have := coeffMap_mem (phiK ℓ K) (GammaH M H) h0
    rwa [coeffMap_qExpand, coeffMap_jqModC] at this
  have heq : (⟨_, hmemK⟩ : FbK M H K) = iota (phiK ℓ K) (GammaH M H) ⟨_, h0⟩ := by
    refine Subtype.ext ?_
    rw [coe_iota]
    change qExpand K d (jqModC K) = coeffMap (phiK ℓ K) (qExpand (ZMod ℓ) d (jqModC (ZMod ℓ)))
    rw [coeffMap_qExpand, coeffMap_jqModC]
  have hfixK : rhoK (H := H) K hℓM γ ⟨_, hmemK⟩ = ⟨_, hmemK⟩ := by
    rw [heq, rhoK_iota, hfix0]
  exact (mem_lift (⟨_, hmemK⟩ : FbK M H K)).mpr ((hE _).mpr hfixK)

private theorem finite_range (hℓM : ¬ ℓ ∣ M) : Finite (rhoK (H := H) K hℓM).range := by

  have hker : (GammaH M H).subgroupOf (Gamma0 M) ≤ (rhoK (H := H) K hℓM).ker := by
    intro γ hγ
    rw [MonoidHom.mem_ker]
    exact rhoK_eq_one_of_mem hℓM γ (Subgroup.mem_subgroupOf.mp hγ)
  haveI : (GammaH M H).FiniteIndex := by
    refine @Subgroup.finiteIndex_of_le _ _ (Gamma1 M) _ ?_ (Gamma1_le_GammaH M H)
    infer_instance
  haveI : ((GammaH M H).subgroupOf (Gamma0 M)).FiniteIndex := by
    refine ⟨fun h0 => ?_⟩
    have := Subgroup.relIndex_mul_index (GammaH_le_Gamma0 (M := M) H)
    rw [Subgroup.relIndex, h0, zero_mul] at this
    exact Subgroup.FiniteIndex.index_ne_zero this.symm
  haveI : (rhoK (H := H) K hℓM).ker.FiniteIndex := Subgroup.finiteIndex_of_le hker
  have e := QuotientGroup.quotientKerEquivRange (rhoK (H := H) K hℓM)
  haveI : Finite (Gamma0 M ⧸ (rhoK (H := H) K hℓM).ker) := Subgroup.finite_quotient_of_finiteIndex
  exact Finite.of_equiv _ e.toEquiv

end DiamondK

end FibreCount

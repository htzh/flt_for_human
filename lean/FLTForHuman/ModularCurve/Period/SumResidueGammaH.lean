/-
  # The residue sum vanishes for a slash-invariant `ω` at `X_H(M)`

  Let `D` be the complex-place dictionary at `Γ_H(M)`, `ω : ℍ → ℂ` invariant under the weight-two
  slash action of `Γ_H(M)` and exponentially small at every cusp, with simple-pole residues
  `(D.ramification τ) * r (D.pt τ)` at the points of `ℍ` and a finite residue support carried by
  `r : Place →₀ ℂ`.  Then `∑ v, r v = 0`.

  The proof is the pin's.  Enlarge `Γ_H(M)` by `-1` — the slash action and the place family are
  both insensitive to it (`slash_two_neg`, `pt_smul_of_mem` applied to the two cases of
  `mem_sup_zpowers_neg_one_iff`) — pick a lift of every place of the support to `ℍ`, and apply
  the tree's residue theorem on `ℍ`,
  `UpperHalfPlane.sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant`
  (`ModularForms/Analytic/SlashInvariantResidueSum.lean`).  Its weighted sum transports back to
  `∑ v, r v / 2` because twice the ramification index is the stabiliser order
  (`RamificationGammaH.two_mul_ramification_eq_card_stabilizer_gammaH`), and `2 ≠ 0` in `ℂ` turns
  the vanishing of the halved sum into the vanishing of the sum.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_sum_residue_eq_zero_of_slashInvariant_gammaH.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_sum_residue_eq_zero_of_slashInvariant_gammaH.lean

  **Wiring.**

  spec-pin: Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_sum_residue_eq_zero_of_slashInvariant_gammaH.lean
  spec-pin: P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_sum_residue_eq_zero_of_slashInvariant_gammaH.lean
-/
module

public import FLTForHuman.ModularCurve.ComplexPlaceDictionaryOrbit
public import FLTForHuman.ModularCurve.RamificationGammaH
public import FLTForHuman.ModularForms.Analytic.SlashInvariantResidueSum

@[expose] public section

set_option autoImplicit false

noncomputable section

open UpperHalfPlane Filter
open scoped MatrixGroups Topology ModularForm

namespace UpperHalfPlane

end UpperHalfPlane

open UpperHalfPlane
open scoped MatrixGroups Topology ModularForm

namespace ModularCurve
namespace ComplexPlaceDictionaryOf
namespace SumResH

private theorem mem_sup_zpowers_neg_one_iff (Γ : Subgroup SL(2, ℤ)) (γ : SL(2, ℤ)) :
    γ ∈ Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) ↔ γ ∈ Γ ∨ -γ ∈ Γ := by
  have : (Subgroup.zpowers (-1 : SL(2, ℤ))).Normal := by
    refine ⟨fun a ha g => ?_⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    have hc : g * (-1 : SL(2, ℤ)) ^ k * g⁻¹ = (-1) ^ k := by
      rw [((Commute.neg_one_right g).zpow_right k).eq, mul_assoc, mul_inv_cancel, mul_one]
    rw [hc]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) k
  have hz : ∀ a : SL(2, ℤ), a ∈ Subgroup.zpowers (-1 : SL(2, ℤ)) ↔ a = 1 ∨ a = -1 := by
    intro a
    constructor
    · intro ha
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
      rcases Int.even_or_odd k with hk | hk
      · left; rw [hk.neg_one_zpow]
      · right; rw [hk.neg_one_zpow]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
  constructor
  · intro h
    have h' : γ ∈ ((Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) : Set SL(2, ℤ)) := h
    rw [Subgroup.mul_normal] at h'
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp h'
    rcases (hz b).mp hb with rfl | rfl
    · left; simpa using ha
    · right; simpa using ha
  · rintro (h | h)
    · exact Subgroup.mem_sup_left h
    · have : γ = -γ * (-1) := by simp
      rw [this]
      exact mul_mem (Subgroup.mem_sup_left h) (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))

private theorem slash_two_neg (ω : ℍ → ℂ) (γ : SL(2, ℤ)) : ω ∣[(2 : ℤ)] (-γ) = ω ∣[(2 : ℤ)] γ := by
  funext τ
  rw [ModularForm.SL_slash_apply, ModularForm.SL_slash_apply, ModularGroup.SL_neg_smul]
  congr 1
  have hden : denom ((-γ : SL(2, ℤ)) : GL (Fin 2) ℝ) τ = -denom ((γ : SL(2, ℤ)) : GL (Fin 2) ℝ) τ := by
    rw [ModularGroup.denom_apply, ModularGroup.denom_apply]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]
    ring
  rw [hden, Even.neg_zpow (by decide : Even (-2 : ℤ))]

end ModularCurve.ComplexPlaceDictionaryOf.SumResH

open ModularCurve.ComplexPlaceDictionaryOf.SumResH in
theorem ModularCurve.ComplexPlaceDictionaryOf.sum_residue_eq_zero_of_slashInvariant_gammaH
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (ModularCurve.xHFunctionField M H))
    (ω : ℍ → ℂ) (r : AlgebraicCurve.Place ℂ (ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)) →₀ ℂ)
    (hΓ : ∀ γ ∈ CohCarrier.GammaH M H, ω ∣[(2 : ℤ)] γ = ω)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ δ : ℝ, 0 < δ ∧
        (ω ∣[(2 : ℤ)] σ) =O[atImInfty] fun τ : ℍ => Real.exp (-δ * τ.im))
    (hsupp : ∀ P ∈ r.support, ∃ τ : ℍ, D.pt τ = P)
    (hloc : ∀ τ : ℍ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
        ∀ᶠ z in 𝓝[≠] (τ : ℂ), ω (ofComplex z) =
          (D.ramification τ : ℂ) * r (D.pt τ) / (z - τ) + g z) :
    r.sum (fun _ a => a) = 0 := by
  classical
  set Γ : Subgroup SL(2, ℤ) := CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) with hΓdef
  have : (CohCarrier.GammaH M H).FiniteIndex :=
    (CongruenceSubgroup.isCongruenceSubgroup_trans _ _ (CohCarrier.Gamma1_le_GammaH M H)
      (CongruenceSubgroup.Gamma1_is_congruence M)).finiteIndex
  have : Γ.FiniteIndex := Subgroup.finiteIndex_of_le (K := Γ) (H := CohCarrier.GammaH M H) le_sup_left

  have hΓ' : ∀ γ ∈ Γ, ω ∣[(2 : ℤ)] γ = ω := by
    intro γ hγ
    rcases (mem_sup_zpowers_neg_one_iff _ γ).mp hγ with h | h
    · exact hΓ γ h
    · rw [← neg_neg γ, slash_two_neg]
      exact hΓ (-γ) h
  have hpt : ∀ γ ∈ Γ, ∀ τ : ℍ, D.pt (γ • τ) = D.pt τ := by
    intro γ hγ τ
    rcases (mem_sup_zpowers_neg_one_iff _ γ).mp hγ with h | h
    · exact D.pt_smul_of_mem h τ
    · have hγ' : γ = (-1 : SL(2, ℤ)) * (-γ) := by simp
      rw [hγ', mul_smul, ModularGroup.SL_neg_smul, one_smul]
      exact D.pt_smul_of_mem h τ

  choose! lift hlift using hsupp
  set c : ℍ → ℂ := fun τ => (D.ramification τ : ℂ) * r (D.pt τ) with hc
  set S : Finset ℍ := r.support.image lift with hS_def
  have hloc' : ∀ τ : ℍ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (τ : ℂ), ω (ofComplex z) = c τ / (z - τ) + g z := by
    intro τ
    obtain ⟨g, hg, hω⟩ := hloc τ
    exact ⟨g, hg, hω⟩
  have hS : ∀ τ : ℍ, c τ ≠ 0 → ∃ σ ∈ S, ∃ γ ∈ Γ, γ • σ = τ := by
    intro τ hτ
    have hr : r (D.pt τ) ≠ 0 := by
      intro h
      exact hτ (by simp [hc, h])
    have hmem : D.pt τ ∈ r.support := Finsupp.mem_support_iff.2 hr
    refine ⟨lift (D.pt τ), Finset.mem_image_of_mem _ hmem, ?_⟩
    have hptl : D.pt (lift (D.pt τ)) = D.pt τ := hlift _ hmem
    obtain ⟨γ, hγ, hγe⟩ :=
      (ModularCurve.ComplexPlaceDictionaryOf.pt_eq_pt_iff_gammaH M H D (lift (D.pt τ)) τ).1 hptl
    exact ⟨γ, Subgroup.mem_sup_left hγ, hγe⟩
  have hinj : ∀ σ ∈ S, ∀ σ' ∈ S, ∀ γ ∈ Γ, γ • σ = σ' → σ = σ' := by
    intro σ hσ σ' hσ' γ hγ hγσ
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hσ
    obtain ⟨P', hP', rfl⟩ := Finset.mem_image.1 hσ'
    have h1 : D.pt (γ • lift P) = D.pt (lift P) := hpt γ hγ (lift P)
    rw [hγσ, hlift P' hP', hlift P hP] at h1
    rw [h1]
  have key := UpperHalfPlane.sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant
    Γ ω c S hΓ' hcusp hloc' hS hinj
  have hlift_inj : Set.InjOn lift (r.support : Set _) := by
    intro P hP P' hP' h
    have := congrArg D.pt h
    rwa [hlift P hP, hlift P' hP'] at this
  rw [hS_def, Finset.sum_image hlift_inj] at key
  have hterm : ∀ P ∈ r.support,
      c (lift P) / (Nat.card (MulAction.stabilizer Γ (lift P)) : ℂ) = r P / 2 := by
    intro P hP
    have hcard := ModularCurve.ComplexPlaceDictionaryOf.two_mul_ramification_eq_card_stabilizer_gammaH
      M H D (lift P)
    have he : (D.ramification (lift P) : ℂ) ≠ 0 := by
      exact_mod_cast (D.ramification_pos (lift P)).ne'
    rw [hΓdef, ← hcard, hc]
    simp only [hlift P hP]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div] at key
  have hsum : ∑ P ∈ r.support, r P = 0 := by
    rcases div_eq_zero_iff.1 key with h | h
    · exact h
    · norm_num at h
  simpa [Finsupp.sum] using hsum

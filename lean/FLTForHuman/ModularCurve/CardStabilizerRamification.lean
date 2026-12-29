/-
  The stabiliser order divides twice the ramification index.

  If `π` is a uniformiser at the place `D.pt τ` and `x ∈ laurentBaseChange ℂ F₀` has
  order `1` there, then the order law
  `meromorphicOrderAt (realizeOf Γ x ∘ ofComplex) τ = ram ↑ · ord_{D.pt τ} x`
  reads `meromorphicOrderAt … τ = ↑(D.ramification τ)`.  The realisation `realizeOf Γ x`
  is invariant under `Γ ⊔ ⟨-1⟩` (that is `sup_le_invariantSubgroup`, from the slash
  action law at `T ∈ Γ` and `(-1) • τ = τ`), so the elliptic-point theorem
  `UpperHalfPlane.natCard_stabilizer_dvd_two_mul_of_meromorphicOrderAt_eq` — the
  order of a meromorphic function at an elliptic point is a multiple of half the
  stabiliser order — gives
  `#stab_{Γ ⊔ ⟨-1⟩}(τ) ∣ 2 * D.ramification τ`.

  This is the pin node
  `ModularCurve.ComplexPlaceDictionaryOf.card_stabilizer_dvd_two_mul_ramification`
  (`P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_card_stabilizer_dvd_two_mul_ramification.lean`,
  119 lines, 9 declarations), taken whole: every declaration the pin's `S_` file makes
  is made here at the pin's name, in the pin's engine namespace
  `ModularCurve.ComplexPlaceDictionaryOf.CardStabilizerDvd`.

  The only adaptation is the port's `realizeOf` API (`realizeOf_eq_div`,
  `realizeOf_of_not`, `meromorphicOrderAt_realizeOf`, all in
  `ModularCurve/ComplexPlaceDictionaryOf.lean`), which is the pin's.  The pin's
  `p2m_open`/`p2m_export` plumbing is not transcribed.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_card_stabilizer_dvd_two_mul_ramification.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_card_stabilizer_dvd_two_mul_ramification.lean

  **Wiring.**

  spec-pin: Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_card_stabilizer_dvd_two_mul_ramification.lean
  spec-pin: P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_card_stabilizer_dvd_two_mul_ramification.lean
-/
module

public import FLTForHuman.ModularCurve.ComplexPlaceDictionaryOf
public import FLTForHuman.ModularForms.Analytic.PointStabilizer
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

@[expose] public section

set_option autoImplicit false

noncomputable section

open UpperHalfPlane
open scoped MatrixGroups Topology

namespace ModularCurve

namespace ComplexPlaceDictionaryOf

namespace CardStabilizerDvd

theorem realizeOf_smul (Γ : Subgroup SL(2, ℤ)) (hT : ModularGroup.T ∈ Γ) (x : LaurentSeries ℂ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (τ : ℍ) :
    realizeOf Γ x (γ • τ) = realizeOf Γ x τ := by
  classical
  have key : ∀ {k : ℤ} (h : ModularForm Γ k),
      (h : ℍ → ℂ) (γ • τ) = denom (γ : GL (Fin 2) ℝ) τ ^ k * h τ := fun h =>
    SlashInvariantForm.slash_action_eqn_SL'' h hγ τ
  by_cases H : ∃ p : (k : ℤ) × (ModularForm Γ k × ModularForm Γ k),
        (p.2.2 : ℍ → ℂ) τ ≠ 0 ∧
          x * ((qExpansion 1 (p.2.2 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) =
            ((qExpansion 1 (p.2.1 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ)
  · obtain ⟨⟨k, g, h⟩, hne, heq⟩ := H
    have hd : (denom (γ : GL (Fin 2) ℝ) τ : ℂ) ^ k ≠ 0 := zpow_ne_zero _ (denom_ne_zero _ _)
    have hne' : (h : ℍ → ℂ) (γ • τ) ≠ 0 := by rw [key h]; exact mul_ne_zero hd hne
    rw [realizeOf_eq_div Γ hT g h x heq _ hne', realizeOf_eq_div Γ hT g h x heq _ hne, key g, key h,
      mul_div_mul_left _ _ hd]
  · have H' : ¬ ∃ p : (k : ℤ) × (ModularForm Γ k × ModularForm Γ k),
        (p.2.2 : ℍ → ℂ) (γ • τ) ≠ 0 ∧
          x * ((qExpansion 1 (p.2.2 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) =
            ((qExpansion 1 (p.2.1 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) := by
      rintro ⟨⟨k, g, h⟩, hne, heq⟩
      refine H ⟨⟨k, g, h⟩, ?_, heq⟩
      intro h0
      apply hne
      show (h : ℍ → ℂ) (γ • τ) = 0
      rw [key h, show (h : ℍ → ℂ) τ = 0 from h0, mul_zero]
    rw [realizeOf_of_not Γ x _ H, realizeOf_of_not Γ x _ H']

theorem realizeOf_neg_one_smul (Γ : Subgroup SL(2, ℤ)) (x : LaurentSeries ℂ) (τ : ℍ) :
    realizeOf Γ x ((-1 : SL(2, ℤ)) • τ) = realizeOf Γ x τ := by
  rw [ModularGroup.SL_neg_smul, one_smul]

def invariantSubgroup (F : ℍ → ℂ) : Subgroup SL(2, ℤ) where
  carrier := {γ | ∀ τ : ℍ, F (γ • τ) = F τ}
  mul_mem' := by
    intro a b ha hb τ
    rw [mul_smul, ha, hb]
  one_mem' := by
    intro τ
    rw [one_smul]
  inv_mem' := by
    intro a ha τ
    rw [← ha (a⁻¹ • τ), smul_inv_smul]

theorem mem_invariantSubgroup_iff (F : ℍ → ℂ) (γ : SL(2, ℤ)) :
    γ ∈ invariantSubgroup F ↔ ∀ τ : ℍ, F (γ • τ) = F τ :=
  Iff.rfl

theorem sup_le_invariantSubgroup (Γ : Subgroup SL(2, ℤ)) (hT : ModularGroup.T ∈ Γ)
    (x : LaurentSeries ℂ) :
    Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) ≤ invariantSubgroup (realizeOf Γ x) := by
  refine sup_le ?_ ?_
  · intro γ hγ
    rw [mem_invariantSubgroup_iff]
    intro τ
    exact realizeOf_smul Γ hT x hγ τ
  · rw [Subgroup.zpowers_le, mem_invariantSubgroup_iff]
    intro τ
    exact realizeOf_neg_one_smul Γ x τ

theorem realizeOf_smul_of_mem_sup (Γ : Subgroup SL(2, ℤ)) (hT : ModularGroup.T ∈ Γ)
    (x : LaurentSeries ℂ) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))) (τ : ℍ) :
    realizeOf Γ x (γ • τ) = realizeOf Γ x τ :=
  (mem_invariantSubgroup_iff _ _).mp (sup_le_invariantSubgroup Γ hT x hγ) τ

variable {Γ : Subgroup SL(2, ℤ)} {F₀ : IntermediateField ℚ (LaurentSeries ℚ)}

theorem exists_ord_eq_one (D : ComplexPlaceDictionaryOf Γ F₀) (τ : ℍ) :
    ∃ x : laurentBaseChange ℂ F₀, x ≠ 0 ∧ (D.pt τ).ord x = 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (D.pt τ).toValuationSubring
  refine ⟨π, ?_, (D.pt τ).ord_coe_irreducible hπ⟩
  intro h
  apply hπ.ne_zero
  exact_mod_cast h

theorem card_dvd_two_mul_ram (hT : ModularGroup.T ∈ Γ) (D : ComplexPlaceDictionaryOf Γ F₀) (τ : ℍ) :
    Nat.card (MulAction.stabilizer (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) τ) ∣
      2 * D.ramification τ := by
  obtain ⟨x, hx, hord⟩ := exists_ord_eq_one D τ
  have h := D.meromorphicOrderAt_realizeOf τ x hx
  rw [hord, mul_one] at h
  have := UpperHalfPlane.natCard_stabilizer_dvd_two_mul_of_meromorphicOrderAt_eq
    (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))) (fun z => realizeOf Γ (x : LaurentSeries ℂ) z)
    (fun γ hγ z => realizeOf_smul_of_mem_sup Γ hT (x : LaurentSeries ℂ) hγ z) τ _ h
  exact_mod_cast this

end CardStabilizerDvd

/-- **The stabiliser divides twice the ramification index.** Statement verbatim from
`Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_card_stabilizer_dvd_two_mul_ramification.lean`. -/
theorem card_stabilizer_dvd_two_mul_ramification
    (Γ : Subgroup SL(2, ℤ)) (hT : ModularGroup.T ∈ Γ)
    (F₀ : IntermediateField ℚ (LaurentSeries ℚ))
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (τ : UpperHalfPlane) :
    Nat.card (MulAction.stabilizer (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) τ) ∣
      2 * D.ramification τ :=
  CardStabilizerDvd.card_dvd_two_mul_ram hT D τ

end ComplexPlaceDictionaryOf

end ModularCurve

end

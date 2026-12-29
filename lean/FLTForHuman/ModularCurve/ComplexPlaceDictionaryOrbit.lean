/-
The dictionary is injective on points: `D.pt τ = D.pt τ'` exactly when `τ` and `τ'` are
`Γ_H(M)`-conjugate.

`ModularCurve/ComplexPlaceDictionaryOf.lean` attaches to every `τ : ℍ` a place `D.pt τ` of
`laurentBaseChange ℂ (xHFunctionField M H)` and describes its valuation ring by the
boundedness of the realisation `realizeOf` near `τ`.  This module proves the converse
direction: two points that are *not* `Γ_H(M)`-conjugate give two *different* places.  It is
not formal — the separating element is a ratio `g / h` of two modular forms of one weight
with `g τ · h τ' ≠ g τ' · h τ`
(`ModularForm.exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne`, wave HDH4), and the ratio
is rational for `Γ_H(M)` (`qExpansion_div_mem_laurentBaseChange_xHFunctionField`), so it is
an element of the function field whose realisation is bounded at `τ` and unbounded at `τ'`.

The headline is `ModularCurve.ComplexPlaceDictionaryOf.pt_eq_pt_iff_gammaH`.

Pin provenance (commit `aa2d8b3`):
  spec-pin: Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_pt_eq_pt_iff_gammaH.lean
  spec-pin: P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_pt_eq_pt_iff_gammaH.lean

Port notes (order HDH6, module 1 of 2).

* **Namespace.**  The pin's engine namespace is `ModularCurve.ComplexPlaceDictionaryOfOrbitH`
  and it is kept.  The engine rows must *not* be re-declared in
  `ModularCurve.ComplexPlaceDictionaryOf`: `ComplexPlaceDictionaryPoint.lean` already
  declares its own `qL`, `continuous_coe`, `one_mem_strictPeriods` and `qL_ne_zero` there
  (at a `GL (Fin 2) ℝ` carrier), and a second public copy of a last name in a co-imported
  module is an `already declared` error.
* **Rows imported rather than transcribed** (six of the pin's sixteen).  The pin re-derives
  the `q`-expansion block a third time; the port already owns it at the *same statements*,
  so the rows are the port's and are not re-declared:
  * `qL`, `one_mem_strictPeriods`, `qL_ne_zero` —
    `ModularCurve.RatioFieldOfGroup.{qL,one_mem_strictPeriods,qL_ne_zero}`
    (`ModularCurve/X1/CoeffMap.lean`), the one home for the `q`-expansion algebra; the pin's
    carrier here is `Subgroup SL(2, ℤ)`, exactly the `RatioFieldOfGroup` spine (the
    `ComplexPlaceDictionaryPoint` copies take the `GL (Fin 2) ℝ` carrier instead and are a
    different statement).
  * `map_coe_nhdsNE`, `coe_eq_zero_iff`, `eventually_ne_zero` —
    `ModularCurve.PlaceDictionaryAction.*` (`ComplexPlaceDictionaryAction.lean`), byte-equal.
* **Rows transcribed** (the other ten): `continuous_coe` (the port's copies are `private`),
  `ne_zero_of_apply_ne_zero`, `exists_normalised_pair`, `quot`, `quot_mul_eq`,
  `realizeOf_quot_eq`, `isBoundedUnder_realizeOf_quot`, `not_isBoundedUnder_realizeOf_quot`,
  `pt_ne_pt_of_forall_smul_ne` and the headline.
* **Not transcribed.**  The pin's `attribute [-simp]` wall, its `p2m_open` / `p2m_export` /
  `p2m_reactivate` plumbing and its `scoped instance nhdsNE_neBot` (mathlib `v4.34` already
  carries the punctured-neighbourhood `NeBot` instance) are pin plumbing, not mathematics.
-/
module

public import FLTForHuman.ModularCurve.X1.CoeffMap
public import FLTForHuman.ModularCurve.ComplexPlaceDictionaryAction
public import FLTForHuman.ModularCurve.X1.QExpansionDiv
public import FLTForHuman.ModularForms.GammaHSeparation

@[expose] public section

set_option autoImplicit false

noncomputable section

open UpperHalfPlane Filter

open scoped MatrixGroups Topology

namespace ModularCurve

namespace ComplexPlaceDictionaryOfOrbitH

open ModularCurve.RatioFieldOfGroup ModularCurve.PlaceDictionaryAction

variable {Γ : Subgroup SL(2, ℤ)}

theorem continuous_coe {k : ℤ} (f : ModularForm Γ k) : Continuous (f : ℍ → ℂ) :=
  (ModularFormClass.holo f).continuous

theorem ne_zero_of_apply_ne_zero {k : ℤ} (f : ModularForm Γ k) {τ : ℍ} (h : (f : ℍ → ℂ) τ ≠ 0) :
    f ≠ 0 := by
  rintro rfl
  exact h rfl

theorem exists_normalised_pair {k : ℤ} (g h : ModularForm Γ k) {τ τ' : ℍ}
    (hdet : (g : ℍ → ℂ) τ * (h : ℍ → ℂ) τ' ≠ (g : ℍ → ℂ) τ' * (h : ℍ → ℂ) τ) :
    ∃ g₁ h₁ : ModularForm Γ k,
      (h₁ : ℍ → ℂ) τ ≠ 0 ∧ (h₁ : ℍ → ℂ) τ' = 0 ∧ (g₁ : ℍ → ℂ) τ' ≠ 0 := by
  set h₁ : ModularForm Γ k := ((h : ℍ → ℂ) τ') • g - ((g : ℍ → ℂ) τ') • h with hh₁
  have hval : ∀ z : ℍ, (h₁ : ℍ → ℂ) z =
      (h : ℍ → ℂ) τ' * (g : ℍ → ℂ) z - (g : ℍ → ℂ) τ' * (h : ℍ → ℂ) z := by
    intro z
    simp [hh₁, smul_eq_mul]
  have h₁τ : (h₁ : ℍ → ℂ) τ ≠ 0 := by
    rw [hval]
    intro h0
    apply hdet
    have := sub_eq_zero.mp h0
    calc (g : ℍ → ℂ) τ * (h : ℍ → ℂ) τ' = (h : ℍ → ℂ) τ' * (g : ℍ → ℂ) τ := by ring
      _ = (g : ℍ → ℂ) τ' * (h : ℍ → ℂ) τ := this
  have h₁τ' : (h₁ : ℍ → ℂ) τ' = 0 := by
    rw [hval]; ring
  by_cases hg : (g : ℍ → ℂ) τ' = 0
  · refine ⟨h, h₁, h₁τ, h₁τ', ?_⟩
    intro hh0
    apply hdet
    rw [hg, hh0, mul_zero, zero_mul]
  · exact ⟨g, h₁, h₁τ, h₁τ', hg⟩

section Local

variable (hT : ModularGroup.T ∈ Γ) {k : ℤ} (g₁ h₁ : ModularForm Γ k)

def quot : LaurentSeries ℂ := qL g₁ / qL h₁

include hT in
theorem quot_mul_eq (hh₁ : h₁ ≠ 0) : quot g₁ h₁ * qL h₁ = qL g₁ :=
  div_mul_cancel₀ _ (qL_ne_zero hT h₁ hh₁)

include hT in
theorem realizeOf_quot_eq (hh₁ : h₁ ≠ 0) {z : ℍ} (hz : (h₁ : ℍ → ℂ) z ≠ 0) :
    realizeOf Γ (quot g₁ h₁) z = (g₁ : ℍ → ℂ) z / (h₁ : ℍ → ℂ) z :=
  ModularCurve.realizeOf_eq_div Γ hT g₁ h₁ (quot g₁ h₁) (quot_mul_eq hT g₁ h₁ hh₁) z hz

include hT in

theorem isBoundedUnder_realizeOf_quot {τ : ℍ} (hτ : (h₁ : ℍ → ℂ) τ ≠ 0) :
    IsBoundedUnder (· ≤ ·) (𝓝[≠] τ) (fun z : ℍ => ‖realizeOf Γ (quot g₁ h₁) z‖) := by
  have hh₁ : h₁ ≠ 0 := ne_zero_of_apply_ne_zero h₁ hτ
  have hcont : ContinuousAt (fun z : ℍ => (g₁ : ℍ → ℂ) z / (h₁ : ℍ → ℂ) z) τ :=
    ((continuous_coe g₁).continuousAt).div ((continuous_coe h₁).continuousAt) hτ
  have hbd : IsBoundedUnder (· ≤ ·) (𝓝 τ)
      (fun z : ℍ => ‖(g₁ : ℍ → ℂ) z / (h₁ : ℍ → ℂ) z‖) :=
    (hcont.norm.tendsto).isBoundedUnder_le
  obtain ⟨b, hb⟩ := hbd
  rw [Filter.eventually_map] at hb
  have hne : ∀ᶠ z in 𝓝 τ, (h₁ : ℍ → ℂ) z ≠ 0 :=
    ((continuous_coe h₁).continuousAt).eventually_ne hτ
  refine ⟨b, ?_⟩
  rw [Filter.eventually_map]
  filter_upwards [nhdsWithin_le_nhds hb, nhdsWithin_le_nhds hne] with z hz hz'
  rwa [realizeOf_quot_eq hT g₁ h₁ hh₁ hz']

include hT in

theorem not_isBoundedUnder_realizeOf_quot {τ' : ℍ} (hh₁ : h₁ ≠ 0)
    (hτ' : (h₁ : ℍ → ℂ) τ' = 0) (hg : (g₁ : ℍ → ℂ) τ' ≠ 0) :
    ¬ IsBoundedUnder (· ≤ ·) (𝓝[≠] τ') (fun z : ℍ => ‖realizeOf Γ (quot g₁ h₁) z‖) := by
  have hne : ∀ᶠ z in 𝓝[≠] τ', (h₁ : ℍ → ℂ) z ≠ 0 := eventually_ne_zero h₁ hh₁ τ'

  have hh0 : Tendsto (fun z : ℍ => ‖(h₁ : ℍ → ℂ) z‖) (𝓝[≠] τ') (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have := (((continuous_coe h₁).continuousAt (x := τ')).norm).tendsto
      rw [hτ', norm_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [hne] with z hz
      exact norm_pos_iff.mpr hz
  have hinv : Tendsto (fun z : ℍ => ‖(h₁ : ℍ → ℂ) z‖⁻¹) (𝓝[≠] τ') atTop :=
    tendsto_inv_nhdsGT_zero.comp hh0
  have hgt : Tendsto (fun z : ℍ => ‖(g₁ : ℍ → ℂ) z‖) (𝓝[≠] τ') (𝓝 ‖(g₁ : ℍ → ℂ) τ'‖) :=
    (((continuous_coe g₁).continuousAt (x := τ')).norm).tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun z : ℍ => ‖(g₁ : ℍ → ℂ) z‖ * ‖(h₁ : ℍ → ℂ) z‖⁻¹) (𝓝[≠] τ')
      atTop :=
    Filter.Tendsto.pos_mul_atTop (norm_pos_iff.mpr hg) hgt hinv
  have hquot : Tendsto (fun z : ℍ => ‖realizeOf Γ (quot g₁ h₁) z‖) (𝓝[≠] τ') atTop := by
    refine hprod.congr' ?_
    filter_upwards [hne] with z hz
    rw [realizeOf_quot_eq hT g₁ h₁ hh₁ hz, norm_div, div_eq_mul_inv]
  exact not_isBoundedUnder_of_tendsto_atTop hquot

end Local

theorem pt_ne_pt_of_forall_smul_ne {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H))
    (τ τ' : ℍ) (hτ : ∀ γ ∈ CohCarrier.GammaH M H, γ • τ ≠ τ') :
    D.pt τ ≠ D.pt τ' := by
  intro hpt
  obtain ⟨k, g, h, hdet⟩ :=
    ModularForm.exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne M H τ τ' hτ
  obtain ⟨g₁, h₁, h₁τ, h₁τ', g₁τ'⟩ := exists_normalised_pair g h hdet
  have hh₁ : h₁ ≠ 0 := ne_zero_of_apply_ne_zero h₁ h₁τ

  have hmem : quot g₁ h₁ ∈ laurentBaseChange ℂ (xHFunctionField M H) :=
    ModularCurve.qExpansion_div_mem_laurentBaseChange_xHFunctionField M H g₁ h₁ hh₁
  set x : laurentBaseChange ℂ (xHFunctionField M H) := ⟨quot g₁ h₁, hmem⟩ with hx
  have hxcoe : (x : LaurentSeries ℂ) = quot g₁ h₁ := rfl
  have hT : ModularGroup.T ∈ CohCarrier.GammaH M H := CohCarrier.translation_mem_GammaH M H

  have hreg : x ∈ (D.pt τ).toValuationSubring := by
    rw [D.mem_pt_iff τ x, hxcoe]
    exact isBoundedUnder_realizeOf_quot hT g₁ h₁ h₁τ

  rw [hpt, D.mem_pt_iff τ' x, hxcoe] at hreg
  exact not_isBoundedUnder_realizeOf_quot hT g₁ h₁ hh₁ h₁τ' g₁τ' hreg

end ComplexPlaceDictionaryOfOrbitH

end ModularCurve

open ModularCurve.ComplexPlaceDictionaryOfOrbitH in
open scoped MatrixGroups in
/-- Pin `solution` of `S_ModularCurve_ComplexPlaceDictionaryOf_pt_eq_pt_iff_gammaH`;
published as `ModularCurve.ComplexPlaceDictionaryOf.pt_eq_pt_iff_gammaH`: two points of `ℍ`
give the same place of the dictionary exactly when they are `Γ_H(M)`-conjugate. -/
theorem ModularCurve.ComplexPlaceDictionaryOf.pt_eq_pt_iff_gammaH (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ)
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H))
    (τ τ' : UpperHalfPlane) :
    D.pt τ = D.pt τ' ↔ ∃ γ ∈ CohCarrier.GammaH M H, γ • τ = τ' := by
  constructor
  · intro hpt
    by_contra hne
    push Not at hne
    exact pt_ne_pt_of_forall_smul_ne D τ τ' hne hpt
  · rintro ⟨γ, hγ, rfl⟩
    exact (D.pt_smul_of_mem hγ τ).symm

end

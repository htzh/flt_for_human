/-
  # `(C₀)` at `X_H(M)`: a principal divisor has a period sum

  Forward Abel's theorem at the modular curve, in the mouth's spelling: a principal divisor whose
  exponents live on `ℍ` has a period sum lying in `ΛH`.  The proof is the `ℍ` engine assembled:

  * `realizeOf Γ x` is meromorphic because it is locally a ratio of two modular forms of common
    weight (`meromorphicAt_realizeOf`), and `Γ`-invariant because the ratio's `aut`-factor cancels
    (`realizeOf_smul`);
  * its limit at every cusp is nonzero, since `x` is integral at every place at which `j` is not
    (`exists_tendsto_realizeOf_smul_of_forall_ord_eq_zero`, the tree's
    `RealizeTendsto`), so Abel's necessity applies;
  * the order hypothesis is the dictionary's order law (`meromorphicOrderAt_realizeOf`), the
    divisor identity `mapDomain D.pt c = div x`, the fibre computation `pushforward_eq`, and
    twice the ramification index being the stabiliser order (`ramification_eq`, the tree's
    `RamificationGammaH`).

  The statement is the pin's
  `ModularCurve.ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal`.
  The three rows it cites are the tree's `AbelFibrePrinciple`,
  `exists_modularForm_mul_qExpansion_eq_of_mem_laurentBaseChange_qExpFunctionFieldC`
  (`X1/CoeffMap`) and `RealizeTendsto`; the prelude rows that have a public home
  (`qL`, `map_coe_nhdsNE`, `eventually_nhdsNE_coe_iff`, `le_SL`, `restrict`,
  `realizeOf_smul`) are bound to it, and only the rows whose statements differ are
  restated privately, so that the module has exactly one public declaration.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal.lean

  **Wiring.**

  spec-pin: Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal.lean
  spec-pin: P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal.lean
-/
module

public import FLTForHuman.ModularCurve.Period.AbelFibrePrinciple
public import FLTForHuman.ModularCurve.Period.RealizeTendsto
public import FLTForHuman.ModularCurve.RamificationGammaH
public import FLTForHuman.ModularCurve.ComplexPlaceDictionaryOf
public import FLTForHuman.ModularCurve.ComplexPlaceDictionaryOrbit
public import FLTForHuman.ModularCurve.XH.FunctionField
public import FLTForHuman.ModularCurve.X1.CoeffMap
public import FLTForHuman.ModularCurve.JqIntegralRatios

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open UpperHalfPlane Filter
open ModularCurve.RatioFieldOfGroup
open scoped MatrixGroups Topology ModularForm

namespace ModularCurve
namespace AbelNecessityHAssembly

variable {Γ : Subgroup SL(2, ℤ)}

private theorem one_mem_strictPeriods (hT : ModularGroup.T ∈ Γ) :
    (1 : ℝ) ∈ (Γ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem hT]
  exact AddSubgroup.mem_zmultiples _

private theorem qL_ne_zero (hT : ModularGroup.T ∈ Γ) {k : ℤ} (f : ModularForm Γ k) (hf : f ≠ 0) :
    qL f ≠ 0 := by
  intro h
  apply hf
  rw [← ModularForm.qExpansion_eq_zero_iff one_pos (one_mem_strictPeriods hT)]
  apply (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ))
  simpa [qL] using h

private theorem realizeOf_eventuallyEq (hT : ModularGroup.T ∈ Γ) {x : LaurentSeries ℂ} {k : ℤ}
    (g h : ModularForm Γ k) (hh : h ≠ 0) (heq : x * qL h = qL g) (τ : ℍ) :
    (fun z : ℂ => realizeOf Γ x (ofComplex z)) =ᶠ[𝓝[≠] (τ : ℂ)]
      fun z : ℂ => (g : ℍ → ℂ) (ofComplex z) / (h : ℍ → ℂ) (ofComplex z) := by
  filter_upwards [PlaceDictionaryAction.eventually_ne_zero_ofComplex h hh τ] with z hz
  exact realizeOf_eq_div Γ hT g h x heq (ofComplex z) hz

private theorem meromorphicAt_realizeOf (hT : ModularGroup.T ∈ Γ) {x : LaurentSeries ℂ} {k : ℤ}
    (g h : ModularForm Γ k) (hh : h ≠ 0) (heq : x * qL h = qL g) (τ : ℍ) :
    MeromorphicAt (fun z : ℂ => realizeOf Γ x (ofComplex z)) (τ : ℂ) :=
  ((PlaceDictionaryAction.analyticAt_comp_ofComplex g τ).meromorphicAt.div
    (PlaceDictionaryAction.analyticAt_comp_ofComplex h τ).meromorphicAt).congr
      (realizeOf_eventuallyEq hT g h hh heq τ).symm

section JRegular

variable (Γ)

@[simp] private theorem coe_restrict {F : Type*} [FunLike F ℍ ℂ]
    {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℝ)} (hle : Γ₂ ≤ Γ₁) {k : ℤ} (f : F)
    [ModularFormClass F Γ₁ k] :
    ((UnramifiedGamma.restrict hle f : ModularForm Γ₂ k) : ℍ → ℂ) = f := rfl

private def G : ModularForm Γ 12 :=
  UnramifiedGamma.restrict (UnramifiedGamma.le_SL (Γ := Γ))
    (ModularForm.mcast (by decide) (ModularForm.E₄.pow 3))

private def HΔ : ModularForm Γ 12 :=
  UnramifiedGamma.restrict (UnramifiedGamma.le_SL (Γ := Γ)) CuspForm.discriminant

private theorem coe_G : ((G Γ : ModularForm _ 12) : ℍ → ℂ) =
    ((ModularForm.E₄.pow 3 : ModularForm 𝒮ℒ (3 * 4)) : ℍ → ℂ) := rfl

private theorem coe_HΔ : ((HΔ Γ : ModularForm _ 12) : ℍ → ℂ) = CuspForm.discriminant := rfl

private theorem HΔ_apply_ne_zero (z : ℍ) : (HΔ Γ : ℍ → ℂ) z ≠ 0 := by
  rw [coe_HΔ]
  exact ModularForm.discriminant_ne_zero z

private theorem qL_G : qL (G Γ) =
    ((qExpansion 1 (ModularForm.E₄ : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) ^ 3 := by
  have h : qExpansion 1 ((G Γ : ModularForm _ 12) : ℍ → ℂ) =
      (qExpansion 1 (ModularForm.E₄ : ℍ → ℂ)) ^ 3 := by
    rw [coe_G, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  rw [qL, h, PowerSeries.coe_pow]

private theorem jqModC_mul_qL_HΔ (hT : ModularGroup.T ∈ Γ) :
    jqModC ℂ * qL (HΔ Γ) = qL (G Γ) := by
  rw [jqModC_eq_qExpansion_E4_cube_div_discriminant, qL_G Γ]
  have hH : HΔ Γ ≠ 0 := by
    intro h
    have := congrArg (fun f : ModularForm Γ 12 => (f : ℍ → ℂ) I) h
    exact HΔ_apply_ne_zero Γ I (by simpa using this)
  exact div_mul_cancel₀ _ (qL_ne_zero hT (HΔ Γ) hH)

private theorem realizeOf_jqModC (hT : ModularGroup.T ∈ Γ) (z : ℍ) :
    realizeOf Γ (jqModC ℂ) z = (G Γ : ℍ → ℂ) z / (HΔ Γ : ℍ → ℂ) z :=
  realizeOf_eq_div Γ hT (G Γ) (HΔ Γ) (jqModC ℂ) (jqModC_mul_qL_HΔ Γ hT) z
    (HΔ_apply_ne_zero Γ z)

private theorem isBoundedUnder_realizeOf_jqModC (hT : ModularGroup.T ∈ Γ) (τ : ℍ) :
    IsBoundedUnder (· ≤ ·) (𝓝[≠] τ) (fun z : ℍ => ‖realizeOf Γ (jqModC ℂ) z‖) := by
  have hcont : Continuous (fun z : ℍ => (G Γ : ℍ → ℂ) z / (HΔ Γ : ℍ → ℂ) z) :=
    (ModularFormClass.holo (G Γ)).continuous.div (ModularFormClass.holo (HΔ Γ)).continuous
      (HΔ_apply_ne_zero Γ)
  have hbd : IsBoundedUnder (· ≤ ·) (𝓝 τ)
      (fun z : ℍ => ‖(G Γ : ℍ → ℂ) z / (HΔ Γ : ℍ → ℂ) z‖) :=
    (hcont.continuousAt.norm.tendsto).isBoundedUnder_le
  have hfun : (fun z : ℍ => ‖realizeOf Γ (jqModC ℂ) z‖) =
      fun z : ℍ => ‖(G Γ : ℍ → ℂ) z / (HΔ Γ : ℍ → ℂ) z‖ :=
    funext fun z => by rw [realizeOf_jqModC Γ hT]
  rw [hfun]
  exact hbd.mono nhdsWithin_le_nhds

end JRegular

section GammaH

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

local notation "𝔽" => (laurentBaseChange ℂ (xHFunctionField M H))
local notation "ΓH" => (CohCarrier.GammaH M H)

private def jH : laurentBaseChange ℂ (xHFunctionField M H) :=
  ⟨coeffEmb ℂ (jqModC ℚ),
    coeffEmb_mem_laurentBaseChange ℂ
      (intFormRatiosC_subset ℚ (CohCarrier.GammaH M H)
        (jqModC_mem_intFormRatiosC ℚ (CohCarrier.GammaH M H)))⟩

private theorem coe_jH : ((jH M H : 𝔽) : LaurentSeries ℂ) = jqModC ℂ := by
  show coeffEmb ℂ (jqModC ℚ) = _
  exact map_jqModC (algebraMap ℚ ℂ)

variable {M H}

private theorem jH_mem_pt (D : ComplexPlaceDictionaryOf ΓH (xHFunctionField M H)) (τ : ℍ) :
    jH M H ∈ (D.pt τ).toValuationSubring := by
  rw [D.mem_pt_iff τ (jH M H), coe_jH]
  exact isBoundedUnder_realizeOf_jqModC ΓH (CohCarrier.translation_mem_GammaH M H) τ

private theorem ord_eq_zero_of_cuspidal (D : ComplexPlaceDictionaryOf ΓH (xHFunctionField M H))
    (c : ℍ →₀ ℤ) {x : 𝔽} (hx : ∀ v, Finsupp.mapDomain D.pt c v = v.ord x)
    (v : AlgebraicCurve.Place ℂ 𝔽) (hv : jH M H ∉ v.toValuationSubring) : v.ord x = 0 := by
  have hvr : v ∉ Set.range D.pt := by
    rintro ⟨τ, rfl⟩
    exact hv (jH_mem_pt D τ)
  rw [← hx v, Finsupp.mapDomain_of_notMem_range _ _ hvr]

private theorem mapDomain_apply_eq_sum {α β : Type*} [DecidableEq β] (f : α → β) (c : α →₀ ℤ)
    (a : α) :
    Finsupp.mapDomain f c (f a) = c.sum fun σ n => if f σ = f a then n else 0 := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun σ _ => ?_
  rw [Finsupp.single_apply]

private theorem fibre_iff (D : ComplexPlaceDictionaryOf ΓH (xHFunctionField M H)) (σ τ : ℍ) :
    D.pt σ = D.pt τ ↔
      Quotient.mk (MulAction.orbitRel ΓH ℍ) σ = Quotient.mk (MulAction.orbitRel ΓH ℍ) τ := by
  rw [ComplexPlaceDictionaryOf.pt_eq_pt_iff_gammaH M H D σ τ, Quotient.eq, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨γ, hγ, hγσ⟩
    refine ⟨⟨γ, hγ⟩⁻¹, ?_⟩
    rw [← hγσ]
    show ((⟨γ, hγ⟩⁻¹ : ΓH) : SL(2, ℤ)) • (γ • σ) = σ
    rw [Subgroup.coe_inv, inv_smul_smul]
  · rintro ⟨γ, hγ⟩
    refine ⟨((γ⁻¹ : ΓH) : SL(2, ℤ)), (γ⁻¹).2, ?_⟩
    rw [← hγ]
    show ((γ⁻¹ : ΓH) : SL(2, ℤ)) • ((γ : SL(2, ℤ)) • τ) = τ
    rw [Subgroup.coe_inv, inv_smul_smul]

private theorem pushforward_eq (D : ComplexPlaceDictionaryOf ΓH (xHFunctionField M H))
    (c : ℍ →₀ ℤ) (τ : ℍ) :
    Finsupp.mapDomain D.pt c (D.pt τ) =
      Finsupp.mapDomain (Quotient.mk (MulAction.orbitRel ΓH ℍ)) c
        (Quotient.mk (MulAction.orbitRel ΓH ℍ) τ) := by
  classical
  rw [mapDomain_apply_eq_sum, mapDomain_apply_eq_sum]
  refine Finsupp.sum_congr fun σ _ => ?_
  exact if_congr (fibre_iff D σ τ) rfl rfl

private theorem ramification_eq (D : ComplexPlaceDictionaryOf ΓH (xHFunctionField M H)) (τ : ℍ) :
    D.ramification τ =
      Nat.card (MulAction.stabilizer
        (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) τ) / 2 := by
  rw [← ComplexPlaceDictionaryOf.two_mul_ramification_eq_card_stabilizer_gammaH M H D τ,
    Nat.mul_div_cancel_left _ (by norm_num)]

end GammaH

end AbelNecessityHAssembly

end ModularCurve

open UpperHalfPlane in
/-- **`(C₀)` at `X_H(M)`.** A principal divisor with exponents on `ℍ` has its period sum in the
period lattice of `Γ_H(M)`. -/
theorem ModularCurve.ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ)
    (hc : AlgebraicCurve.Divisor.IsPrincipal (Finsupp.mapDomain D.pt c)) :
    (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) ∈
      ModularCurve.periodLatticeOf (CohCarrier.GammaH M H) := by
  obtain ⟨x, hx0, hx⟩ := hc
  have hT : ModularGroup.T ∈ CohCarrier.GammaH M H := CohCarrier.translation_mem_GammaH M H
  have hfi : (CohCarrier.GammaH M H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (CohCarrier.Gamma1_le_GammaH M H)
  obtain ⟨k, g, h, hh, heq⟩ :=
    ModularCurve.exists_modularForm_mul_qExpansion_eq_of_mem_laurentBaseChange_qExpFunctionFieldC
      (CohCarrier.GammaH M H) hT (x : LaurentSeries ℂ) x.2
  refine ModularCurve.abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer
    (CohCarrier.GammaH M H) c (ModularCurve.realizeOf (CohCarrier.GammaH M H) (x : LaurentSeries ℂ))
    (fun τ => ModularCurve.AbelNecessityHAssembly.meromorphicAt_realizeOf hT g h hh heq τ)
    (fun γ hγ τ => ModularCurve.ComplexPlaceDictionaryOf.CardStabilizerDvd.realizeOf_smul
      (CohCarrier.GammaH M H) hT (x : LaurentSeries ℂ) hγ τ)
    ?_ ?_
  · intro σ
    exact ModularCurve.exists_tendsto_realizeOf_smul_of_forall_ord_eq_zero
      (CohCarrier.GammaH M H) hT (ModularCurve.xHFunctionField M H) rfl x hx0
      (ModularCurve.AbelNecessityHAssembly.jH M H) (ModularCurve.AbelNecessityHAssembly.coe_jH M H)
      (fun v hv => ModularCurve.AbelNecessityHAssembly.ord_eq_zero_of_cuspidal D c hx v hv) σ
  · intro τ
    rw [D.meromorphicOrderAt_realizeOf τ x hx0, ← hx (D.pt τ),
      ModularCurve.AbelNecessityHAssembly.ramification_eq D τ,
      ModularCurve.AbelNecessityHAssembly.pushforward_eq D c τ]

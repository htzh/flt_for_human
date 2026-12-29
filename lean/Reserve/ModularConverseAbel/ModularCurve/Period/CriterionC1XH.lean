/-
  # `(C₁)` at `X_H(M)`: a divisor with period sum in `ΛH` is principal

  Converse Abel's theorem at the modular curve in the mouth's spelling: a finitely supported
  integer divisor `c` on `ℍ` with
  `∑ τ, c τ · periodAlongOf Γ_H(M) I τ ∈ periodLatticeOf Γ_H(M)` and degree zero has
  `Finsupp.mapDomain D.pt c` principal on `X_H(M)`.

  The proof is the pin's final assembly.  `AbelSufficiency` (row `117`) produces the
  `Γ_H(M)`-invariant meromorphic function `F` with the prescribed orders; GAGA
  (`exists_realizeOf_eventuallyEq_of_meromorphic_gammaH`, `ModularCurve/XH/GAGA.lean`)
  realizes `F` locally as `realizeOf Γ x` for some `x` in the function field of `X_H(M)`;
  `x ≠ 0` because its order at `I` is finite; the dictionary order law
  (`meromorphicOrderAt_realizeOf`) identifies `div x` with `Finsupp.mapDomain D.pt c` at the
  places in the image of `D.pt`, and `OrdZeroOfRealize` (row `219`) shows it vanishes at the
  remaining cuspidal places.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH.lean

  **Wiring.**

  spec-pin: Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH.lean
  spec-pin: P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH.lean
-/
module

public import Reserve.ModularConverseAbel.ModularCurve.Period.AbelSufficiency
public import FLTForHuman.ModularCurve.Period.OrdZeroOfRealize
public import FLTForHuman.ModularCurve.XH.GAGA
public import FLTForHuman.ModularCurve.ComplexPlaceDictionaryPoint
public import FLTForHuman.ModularCurve.JqIntegralRatios
public import FLTForHuman.ModularCurve.X1.FunctionFieldFinrankIsAlgClosed

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open UpperHalfPlane Filter Complex
open scoped MatrixGroups Topology

namespace ModularCurve
namespace AbelConverseGlueH

theorem realizeOf_zero {Γ : Subgroup SL(2, ℤ)} (hT : ModularGroup.T ∈ Γ) (τ : ℍ) :
    ModularCurve.realizeOf Γ 0 τ = 0 := by
  rw [ModularCurve.realizeOf_def]
  split_ifs with H
  · obtain ⟨-, hx⟩ := H.choose_spec
    rw [zero_mul] at hx
    have h1 : (1 : ℝ) ∈ (Γ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
      rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem hT]
      exact AddSubgroup.mem_zmultiples _
    have hg : H.choose.2.1 = 0 := by
      rw [← ModularForm.qExpansion_eq_zero_iff one_pos h1]
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
      simpa using hx.symm
    simp [hg]
  · rfl

theorem isBigO_of_tendsto {F : ℍ → ℂ}
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L)) :
    ∀ σ : SL(2, ℤ), ∃ C : ℝ,
      Asymptotics.IsBigO atImInfty (fun τ : ℍ => F (σ • τ)) fun τ : ℍ => Real.exp (C * τ.im) := by
  intro σ
  obtain ⟨L, -, hL⟩ := hcusp σ
  refine ⟨0, ?_⟩
  simpa only [zero_mul, Real.exp_zero] using hL.isBigO_one ℝ

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

scoped instance finiteIndex_gammaH : (CohCarrier.GammaH M H).FiniteIndex :=
  Subgroup.finiteIndex_of_le (CohCarrier.Gamma1_le_GammaH M H)

theorem isCongruenceSubgroup_gammaH :
    CongruenceSubgroup.IsCongruenceSubgroup (CohCarrier.GammaH M H) :=
  CongruenceSubgroup.isCongruenceSubgroup_trans _ _ (CohCarrier.Gamma1_le_GammaH M H)
    (CongruenceSubgroup.Gamma1_is_congruence M)

end ModularCurve.AbelConverseGlueH

open UpperHalfPlane ModularCurve.AbelConverseGlueH in
open scoped MatrixGroups Topology in
theorem ModularCurve.ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (ModularCurve.xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ)
    (hdeg : AlgebraicCurve.Divisor.degree (Finsupp.mapDomain D.pt c) = 0)
    (hΛ : (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) ∈
      ModularCurve.periodLatticeOf (CohCarrier.GammaH M H)) :
    AlgebraicCurve.Divisor.IsPrincipal (Finsupp.mapDomain D.pt c) := by
  have hT : ModularGroup.T ∈ CohCarrier.GammaH M H := CohCarrier.translation_mem_GammaH M H

  obtain ⟨F, hmer, hinv, hcusp, hord⟩ :=
    ModularCurve.ComplexPlaceDictionaryOf.exists_meromorphic_meromorphicOrderAt_eq_of_abelJacobi_mem_periodLatticeOf_gammaH
      M H D c hdeg hΛ

  obtain ⟨x₀, hx₀, hFx⟩ := ModularCurve.exists_realizeOf_eventuallyEq_of_meromorphic_gammaH M H F hmer hinv
    (isBigO_of_tendsto hcusp)
  set x : ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H) := ⟨x₀, hx₀⟩
  have hFx' : ∀ τ : ℍ, (fun z : ℂ => F (ofComplex z)) =ᶠ[𝓝[≠] (τ : ℂ)]
      fun z : ℂ => ModularCurve.realizeOf (CohCarrier.GammaH M H) (x : LaurentSeries ℂ) (ofComplex z) := hFx

  have hx0 : x ≠ 0 := by
    intro h0
    have hz : (x : LaurentSeries ℂ) = 0 := by simp [h0]
    have h2 : meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (UpperHalfPlane.I : ℂ) = ⊤ := by
      rw [meromorphicOrderAt_eq_top_iff]
      filter_upwards [hFx' UpperHalfPlane.I] with z hz'
      rw [hz', hz, realizeOf_zero hT]
    have h1 := hord UpperHalfPlane.I
    rw [h2] at h1
    exact WithTop.top_ne_coe h1

  set y : ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H) :=
    ⟨ModularCurve.jqModC ℂ,
      ModularCurve.DegKDeuring.jqModC_mem_laurentBaseChange ℂ (CohCarrier.GammaH M H)⟩ with hy_def
  have hy : (y : LaurentSeries ℂ) = ModularCurve.jqModC ℂ := rfl
  refine ⟨x, hx0, fun v => ?_⟩
  by_cases hv : v ∈ Set.range D.pt
  ·
    obtain ⟨τ, rfl⟩ := hv
    have h1 := D.meromorphicOrderAt_realizeOf τ x hx0
    rw [← meromorphicOrderAt_congr (hFx' τ), hord τ] at h1
    have hr : (D.ramification τ : ℤ) ≠ 0 := by exact_mod_cast (D.ramification_pos τ).ne'
    exact mul_left_cancel₀ hr (WithTop.coe_injective h1)
  ·
    rw [Finsupp.mapDomain_of_notMem_range _ _ hv]
    refine (ModularCurve.ord_eq_zero_of_not_mem_of_realizeOf_tendsto (CohCarrier.GammaH M H) hT
      (isCongruenceSubgroup_gammaH M H) (ModularCurve.xHFunctionField M H) rfl x F hFx' hcusp v y hy
      fun hj => hv ?_).symm
    obtain ⟨τ, hτ⟩ := ModularCurve.ComplexPlaceDictionaryOf.exists_pt_eq_of_mem (CohCarrier.GammaH M H) hT
      (ModularCurve.xHFunctionField M H) rfl D v y hy hj
    exact ⟨τ, hτ⟩

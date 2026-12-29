/-
  # The place of a cuspidal limit is not the `j`-line: the order of `x` vanishes

  Let `Γ` be a congruence subgroup with `T ∈ Γ`, `x` a nonzero element of the function field of
  `X(Γ)`, `F` a representative of `realizeOf Γ x` whose every conjugate has a nonzero limit at
  the cusp, and `y` the `j`-line.  At a place `v` at which `y` is not a unit, `v.ord x = 0`.

  The engine is the level-`N` dictionary.  Passing to `K = Frac(LevelN.ring M)` for a level
  `M` with `Γ(M) ≤ Γ` (`LevelN.exists_monoidHom_algEquiv_fixedField_eq_adjoin`), the `q`-expansion
  embedding `E` (`LevelN.exists_algHom_laurentSeries_qExpansion`) and the comparison embedding
  `Ψ` (`LevelN.exists_algHom_laurentBaseChange_apply_eq_qExpand`), the conjugates of `z = Ψ x`
  and of `z⁻¹` are integral (`LevelN.valuation_apply_smul_le_one_of_tendsto_div_smul`, from the
  nonzero cuspidal limits of the two rational functions `g ∘ σ / h ∘ σ` and its inverse,
  `exists_tendsto_div_smul_of_eventuallyEq_realizeOf_of_tendsto`).  Each therefore satisfies a
  monic relation with coefficients over `j⁻¹`
  (`LevelN.exists_monic_eval_eq_zero_coeff_eq_aeval_inv_div_of_forall_valuation_le_one`), which
  is pulled back along `Ψ` (`exists_monic_pullback`) and fed to the place-level vanishing
  `AlgebraicCurve.Place.ord_eq_zero_of_not_mem_of_eval_monic_eq_zero_of_coeff_eq_aeval_inv_div`.

  The statement is the pin's `ModularCurve.ord_eq_zero_of_not_mem_of_realizeOf_tendsto`, the last
  premise of row 5's consumer in the criterion chain.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_ord_eq_zero_of_not_mem_of_realizeOf_tendsto.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_ord_eq_zero_of_not_mem_of_realizeOf_tendsto.lean

  **Wiring.**

  spec-pin: Theorems/Thm_ModularCurve_ord_eq_zero_of_not_mem_of_realizeOf_tendsto.lean
  spec-pin: P2M/Sol/S_ModularCurve_ord_eq_zero_of_not_mem_of_realizeOf_tendsto.lean
-/
module

public import FLTForHuman.ModularCurve.Period.TendstoDivSmul
public import FLTForHuman.ModularCurve.LevelN.AlgHomQExpand
public import FLTForHuman.ModularCurve.LevelN.MonicEvalInvDiv
public import FLTForHuman.ModularCurve.LevelN.FieldGalois
public import FLTForHuman.ModularCurve.LevelN.Places
public import FLTForHuman.AlgebraicCurve.Place.MonicEvalOrd
public import FLTForHuman.ModularCurve.X1.CoeffMap

@[expose] public section

set_option autoImplicit false

noncomputable section

open UpperHalfPlane Filter Polynomial
open scoped MatrixGroups Topology

namespace ModularCurve
namespace RealizeTendsto
namespace OrdZeroGlue

/-- A monic relation over `ℂ(Ψ y)` pulls back along `Ψ` to one over `ℂ(y)`. -/
private theorem exists_monic_pullback {F K : Type*} [Field F] [Field K] [Algebra ℂ F] [Algebra ℂ K]
    (Ψ : F →ₐ[ℂ] K) (y : F) (z : F) (P : K[X]) (hP : P.Monic) (hz : P.eval (Ψ z) = 0)
    (hPc : ∀ i, ∃ p q : ℂ[X], q.coeff 0 ≠ 0 ∧
      P.coeff i = aeval (Ψ y)⁻¹ p / aeval (Ψ y)⁻¹ q) :
    ∃ P₀ : F[X], P₀.Monic ∧ P₀.eval z = 0 ∧
      ∀ i, ∃ p q : ℂ[X], q.coeff 0 ≠ 0 ∧ P₀.coeff i = aeval y⁻¹ p / aeval y⁻¹ q := by
  classical
  have hinj : Function.Injective Ψ := Ψ.toRingHom.injective
  choose p q hq hPq using hPc
  set c₀ : ℕ → F := fun i => aeval y⁻¹ (p i) / aeval y⁻¹ (q i) with hc₀
  have hΨc : ∀ i, Ψ (c₀ i) = P.coeff i := by
    intro i
    rw [hPq i, hc₀]
    simp only [map_div₀, ← Polynomial.aeval_algHom_apply, map_inv₀]
  set P₀ : F[X] := ∑ i ∈ Finset.range (P.natDegree + 1), C (c₀ i) * X ^ i with hP₀
  have hcoeff : ∀ i, P₀.coeff i = if i < P.natDegree + 1 then c₀ i else 0 := by
    intro i
    rw [hP₀, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range (P.natDegree + 1)) i c₀]
    simp only [Finset.mem_range]
  have hmap : P₀.map (Ψ : F →+* K) = P := by
    ext i
    rw [Polynomial.coeff_map, hcoeff]
    split_ifs with hi
    · exact hΨc i
    · rw [map_zero, eq_comm]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨P₀, ?_, ?_, ?_⟩
  · exact Polynomial.monic_of_injective (Ψ : F →+* K).injective (by rw [hmap]; exact hP)
  · apply (Ψ : F →+* K).injective
    rw [map_zero, ← Polynomial.eval₂_hom, ← Polynomial.eval_map, hmap]
    exact hz
  · intro i
    rw [hcoeff]
    split_ifs
    · exact ⟨p i, q i, hq i, rfl⟩
    · exact ⟨0, 1, by simp, by simp⟩

/-- **The order of `x` vanishes at the places of the cusp.** -/
private theorem ord_eq_zero_aux
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ)
    (M : ℕ) [NeZero M] (hΓM : CongruenceSubgroup.Gamma M ≤ Γ)
    (K : Type*) [Field K] [Algebra ℂ K] [Algebra (ModularCurve.LevelN.ring M) K]
    [IsScalarTower ℂ (ModularCurve.LevelN.ring M) K]
    [IsFractionRing (ModularCurve.LevelN.ring M) K]
    (x : ModularCurve.laurentBaseChange ℂ (ModularCurve.qExpFunctionFieldC ℚ Γ))
    (F : ℍ → ℂ)
    (hFx : ∀ τ : ℍ, (fun z : ℂ => F (ofComplex z)) =ᶠ[𝓝[≠] (τ : ℂ)]
      fun z : ℂ => ModularCurve.realizeOf Γ (x : LaurentSeries ℂ) (ofComplex z))
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L))
    (v : AlgebraicCurve.Place ℂ
      (ModularCurve.laurentBaseChange ℂ (ModularCurve.qExpFunctionFieldC ℚ Γ)))
    (y : ModularCurve.laurentBaseChange ℂ (ModularCurve.qExpFunctionFieldC ℚ Γ))
    (hy : (y : LaurentSeries ℂ) = ModularCurve.jqModC ℂ)
    (hv : y ∉ v.toValuationSubring) :
    v.ord x = 0 := by
  classical
  obtain ⟨hst, σ, hσ, hker, hfixed, htr, hfin, -, hgal⟩ :=
    ModularCurve.LevelN.exists_monoidHom_algEquiv_fixedField_eq_adjoin M K
  obtain ⟨E, hEj, hEq⟩ := ModularCurve.LevelN.exists_algHom_laurentSeries_qExpansion M K
  have hEinj : Function.Injective E := E.toRingHom.injective
  obtain ⟨Ψ, hΨ⟩ := ModularCurve.LevelN.exists_algHom_laurentBaseChange_apply_eq_qExpand M K σ hker
    hfixed E hEj Γ hΓM hT
  have hΨy : Ψ y = algebraMap (ModularCurve.LevelN.ring M) K (ModularCurve.LevelN.jGen M) := by
    apply hEinj
    rw [hΨ, hy, hEj]
  obtain ⟨k, g, h, hh, hxgh⟩ :=
    ModularCurve.exists_modularForm_mul_qExpansion_eq_of_mem_laurentBaseChange_qExpFunctionFieldC_of_T_mem
      Γ hT (x : LaurentSeries ℂ) x.2
  have hlim : ∀ γ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun τ : ℍ => (g : ℍ → ℂ) (γ • τ) / (h : ℍ → ℂ) (γ • τ)) atImInfty (𝓝 L) :=
    ModularCurve.exists_tendsto_div_smul_of_eventuallyEq_realizeOf_of_tendsto Γ hT g h hh
      (x : LaurentSeries ℂ) hxgh F hFx hcusp
  set z : K := Ψ x with hzdef
  set qg : LaurentSeries ℂ := ModularCurve.qExpand ℂ M
    ((UpperHalfPlane.qExpansion 1 (g : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) with hqg
  set qh : LaurentSeries ℂ := ModularCurve.qExpand ℂ M
    ((UpperHalfPlane.qExpansion 1 (h : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) with hqh
  have hz : E z * qh = qg := by
    rw [hzdef, hΨ, hqh, hqg, ← map_mul, hxgh]
  have hstrict : (1 : ℝ) ∈ (Γ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem hT]
    exact AddSubgroup.mem_zmultiples _
  have hEz : E z ≠ 0 := by
    intro h0
    have hqg0 : qg = 0 := by rw [← hz, h0, zero_mul]
    have hg0 : (UpperHalfPlane.qExpansion 1 (g : ℍ → ℂ) : PowerSeries ℂ) = 0 := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
      apply (ModularCurve.qExpand ℂ M).injective
      rw [map_zero, map_zero]; exact hqg0
    have hg : g = 0 := (ModularForm.qExpansion_eq_zero_iff one_pos hstrict g).mp hg0
    obtain ⟨L, hL, hL'⟩ := hlim 1
    have hzero : Filter.Tendsto
        (fun τ : ℍ => (g : ℍ → ℂ) ((1 : SL(2, ℤ)) • τ) /
          (h : ℍ → ℂ) ((1 : SL(2, ℤ)) • τ)) atImInfty (𝓝 0) := by
      simp only [hg, FunLike.coe_zero, Pi.zero_apply, zero_div]
      exact tendsto_const_nhds
    exact hL (tendsto_nhds_unique hL' hzero)
  have hz' : E z⁻¹ * qg = qh := by
    rw [map_inv₀, ← hz, inv_mul_cancel_left₀ hEz]
  have hpole : ∀ γ : SL(2, ℤ), Valued.v (E (σ γ z)) ≤ 1 := by
    intro γ
    obtain ⟨L, hL, hlimγ⟩ := hlim γ⁻¹
    exact ModularCurve.LevelN.valuation_apply_smul_le_one_of_tendsto_div_smul M K hst σ hσ E hEj hEq
      Γ hΓM hT g h hh z hz γ L hL hlimγ
  have hg : g ≠ 0 := by
    intro hg0
    apply hEz
    have hqg0 : qg = 0 := by
      rw [hqg, hg0]
      rw [show UpperHalfPlane.qExpansion 1
        ((0 : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) : ℍ → ℂ) = 0 from
        (ModularForm.qExpansion_eq_zero_iff one_pos hstrict _).mpr rfl]
      rw [map_zero, map_zero]
    have hqh0 : qh ≠ 0 := by
      intro hqh0
      have hh0 : (UpperHalfPlane.qExpansion 1 (h : ℍ → ℂ) : PowerSeries ℂ) = 0 := by
        apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
        apply (ModularCurve.qExpand ℂ M).injective
        rw [map_zero, map_zero]; exact hqh0
      exact hh ((ModularForm.qExpansion_eq_zero_iff one_pos hstrict h).mp hh0)
    have hzz : E z * qh = 0 := by rw [hz, hqg0]
    exact (mul_eq_zero.mp hzz).resolve_right hqh0
  have hpole' : ∀ γ : SL(2, ℤ), Valued.v (E (σ γ z⁻¹)) ≤ 1 := by
    intro γ
    obtain ⟨L, hL, hlimγ⟩ := hlim γ⁻¹
    have hlim' : Filter.Tendsto
        (fun τ : ℍ => (h : ℍ → ℂ) (γ⁻¹ • τ) / (g : ℍ → ℂ) (γ⁻¹ • τ)) atImInfty (𝓝 L⁻¹) := by
      have := hlimγ.inv₀ hL
      simpa only [inv_div] using this
    exact ModularCurve.LevelN.valuation_apply_smul_le_one_of_tendsto_div_smul M K hst σ hσ E hEj hEq
      Γ hΓM hT h g hg z⁻¹ hz' γ L⁻¹ (inv_ne_zero hL) hlim'
  obtain ⟨P, hPm, hPz, hPc⟩ :=
    ModularCurve.LevelN.exists_monic_eval_eq_zero_coeff_eq_aeval_inv_div_of_forall_valuation_le_one
      M K σ hker hfixed E hEj z hpole
  obtain ⟨Q, hQm, hQz, hQc⟩ :=
    ModularCurve.LevelN.exists_monic_eval_eq_zero_coeff_eq_aeval_inv_div_of_forall_valuation_le_one
      M K σ hker hfixed E hEj z⁻¹ hpole'
  rw [← hΨy] at hPc hQc
  obtain ⟨P₀, hP₀m, hP₀x, hP₀c⟩ := exists_monic_pullback Ψ y x P hPm (by rw [← hzdef]; exact hPz) hPc
  obtain ⟨Q₀, hQ₀m, hQ₀x, hQ₀c⟩ :=
    exists_monic_pullback Ψ y x⁻¹ Q hQm (by rw [map_inv₀, ← hzdef]; exact hQz) hQc
  exact AlgebraicCurve.Place.ord_eq_zero_of_not_mem_of_eval_monic_eq_zero_of_coeff_eq_aeval_inv_div
    v hv hP₀m hQ₀m hP₀c hQ₀c hP₀x hQ₀x

end OrdZeroGlue
end RealizeTendsto

/-- **Row 5's headline: the order of `x` vanishes at a place where the `j`-line is not a unit.** -/
theorem ord_eq_zero_of_not_mem_of_realizeOf_tendsto
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ)
    (hΓ : CongruenceSubgroup.IsCongruenceSubgroup Γ)
    (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) (hF : F₀ = ModularCurve.qExpFunctionFieldC ℚ Γ)
    (x : ModularCurve.laurentBaseChange ℂ F₀)
    (F : ℍ → ℂ)
    (hFx : ∀ τ : ℍ, (fun z : ℂ => F (ofComplex z)) =ᶠ[𝓝[≠] (τ : ℂ)]
      fun z : ℂ => ModularCurve.realizeOf Γ (x : LaurentSeries ℂ) (ofComplex z))
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L))
    (v : AlgebraicCurve.Place ℂ (ModularCurve.laurentBaseChange ℂ F₀))
    (y : ModularCurve.laurentBaseChange ℂ F₀) (hy : (y : LaurentSeries ℂ) = ModularCurve.jqModC ℂ)
    (hv : y ∉ v.toValuationSubring) :
    v.ord x = 0 := by
  subst hF
  obtain ⟨M, hM0, hΓM⟩ := hΓ
  have hMne : NeZero M := ⟨hM0⟩
  have hdom : IsDomain (ModularCurve.LevelN.ring M) := ModularCurve.LevelN.isDomain_ring M
  exact RealizeTendsto.OrdZeroGlue.ord_eq_zero_aux Γ hT M hΓM
    (FractionRing (ModularCurve.LevelN.ring M)) x F hFx hcusp v y hy hv

end ModularCurve

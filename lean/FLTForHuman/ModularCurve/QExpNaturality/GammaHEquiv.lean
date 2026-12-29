/-
  Equivalence between the `Γ_H(M) ⊔ ⟨-1⟩`-orbits of order-`M` torsion points
  on a transcendental-`j` elliptic curve over an algebraically closed extension
  `Ω/k` and the algebraic homomorphisms from the `q`-expansion function field
  at level `Γ_H(M)` to `Ω` over `j(E)`, natural in `Ω ≃ₐ[k] Ω`.

  Transcribed from the pinned FLT `aa2d8b3`
  `Theorems/Thm_ModularCurve_exists_equiv_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.lean`
  and
  `P2M/Sol/S_ModularCurve_exists_equiv_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.lean`.
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_exists_equiv_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.lean>
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_equiv_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.lean>

  spec-pin: Theorems/Thm_ModularCurve_exists_equiv_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_equiv_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.lean
-/
module

public import FLTForHuman.ModularCurve.QExpNaturality.Descent
public import FLTForHuman.ModularCurve.QExpNaturality.GammaHDiamondBot
public import FLTForHuman.ModularCurve.XH.DiamondPullbackBotCriterion
public import FLTForHuman.ModularCurve.X1.FunctionFieldIndex
public import FLTForHuman.WeierstrassCurve.Torsion.NatCardStructure
public import FLTForHuman.ModularForms.CohCarrier.TorsionOrbit
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine ModularCurve AlgebraicCurve
open ModularCurve.QExpNaturality
open CohCarrier.TorsionOrbitCount
open DiamondPullbackBotCriterion (Fb FH)
open scoped MatrixGroups

namespace ModularCurve

universe u v

theorem exists_equiv_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j
    (K : Type u) [Field K] [IsAlgClosed K] (M : ℕ) [NeZero M] (hM : (M : K) ≠ 0)
    (H : Subgroup (ZMod M)ˣ)
    (x : qExpFunctionFieldC K (CohCarrier.GammaH M H)) (hx : (x : LaurentSeries K) = jqModC K)
    (k Ω : Type v) [Field k] [Field Ω] [DecidableEq Ω] [Algebra K k] [Algebra K Ω] [Algebra k Ω]
    [IsScalarTower K k Ω] (E : WeierstrassCurve k) [E.IsElliptic]
    (hE : Transcendental K E.j)
    (hfull : Nat.card {P : (E.baseChange Ω).toAffine.Point // M • P = 0} = M ^ 2) :
    ∃ Φ : {s : Set (E.baseChange Ω).toAffine.Point // ∃ P : (E.baseChange Ω).toAffine.Point,
            addOrderOf P = M ∧
            s = {T | ∃ u : (ZMod M)ˣ, u ∈ H ⊔ Subgroup.zpowers (-1) ∧ T = (u : ZMod M).val • P}} ≃
        {ψ : qExpFunctionFieldC K (CohCarrier.GammaH M H) →ₐ[K] Ω // ψ x = algebraMap k Ω E.j},
      ∀ (σ : Ω ≃ₐ[k] Ω)
        (s s' : {s : Set (E.baseChange Ω).toAffine.Point // ∃ P : (E.baseChange Ω).toAffine.Point,
            addOrderOf P = M ∧
            s = {T | ∃ u : (ZMod M)ˣ, u ∈ H ⊔ Subgroup.zpowers (-1) ∧ T = (u : ZMod M).val • P}}),
        s'.1 = (WeierstrassCurve.Affine.Point.map (σ : Ω →ₐ[k] Ω)) '' s.1 →
          ((Φ s').1 : qExpFunctionFieldC K (CohCarrier.GammaH M H) →ₐ[K] Ω) =
            ((σ : Ω →ₐ[k] Ω).restrictScalars K).comp (Φ s).1 := by
  classical

  have hMk : (M : k) ≠ 0 := fun h => hM <| (algebraMap K k).injective (by
    rw [map_natCast, map_zero]; exact h)

  have hxb : ((xb H x : Fb K M) : LaurentSeries K) = jqModC K :=
    (Subtype.coe_mk _ _).trans hx

  obtain ⟨Ψ, hnat, hdia, hneg, hfib⟩ :=
    ModularCurve.exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_bot_of_transcendental_j
      K M hM (xb H x) hxb k Ω E hE hfull

  obtain ⟨ρ, hρ, hρfix⟩ :=
    ModularCurve.exists_isDiamondPullbackModL_bot_forall_coe_mem_gammaH_iff K M hM
  have hρbot : ∀ γ : CongruenceSubgroup.Gamma0 M,
      (γ : SL(2, ℤ)) ∈ CohCarrier.GammaH M ⊥ → ρ γ = 1 := fun γ hγ =>
    AlgEquiv.ext fun y => (hρfix ⊥ y).mp y.2 γ hγ
  have hρH := hρfix H
  have hdia' := hdia ρ hρ

  have hinj := PhiFun_injective H x (algebraMap k Ω E.j) ρ Ψ hρH hdia' hfib hρbot

  obtain ⟨hfd, hdeg⟩ :=
    ModularCurve.finiteDimensional_and_finrank_adjoin_jqModC_qExpFunctionFieldC_le_index K
      (CohCarrier.GammaH M H) (CohCarrier.translation_mem_GammaH M H)
      (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1)) le_sup_left
      (fun γ hγ => mem_or_neg_mem_of_mem_sup _ γ hγ) x hx
  have := hfd
  obtain ⟨hfinNE, hcardNE⟩ :=
    finite_and_natCard_normalised_le (K := K) x (algebraMap k Ω E.j)
  obtain ⟨e⟩ := WeierstrassCurve.nonempty_torsionBy_addEquiv_zmod_prod_of_natCard_torsion_eq_sq
    E M hMk hfull
  have hcardX := AddCommGroup.natCard_torsionOrbit_gammaH_eq_index M H e
  have : (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1)).FiniteIndex :=
    Subgroup.finiteIndex_of_le le_sup_left
  have hidx : (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1)).index ≠ 0 :=
    Subgroup.FiniteIndex.index_ne_zero
  have : Finite (XH (E.baseChange Ω).toAffine.Point M H) :=
    Nat.finite_of_card_ne_zero (by rw [hcardX]; exact hidx)
  have : Finite {φ : FH K M H →ₐ[K] Ω // φ x = algebraMap k Ω E.j} := hfinNE
  have hle : Nat.card {φ : FH K M H →ₐ[K] Ω // φ x = algebraMap k Ω E.j} ≤
      Nat.card (XH (E.baseChange Ω).toAffine.Point M H) := by
    rw [hcardX]
    exact hcardNE.trans hdeg
  have hbij := hinj.bijective_of_nat_card_le hle
  refine ⟨Equiv.ofBijective _ hbij, fun σ s s' hs => ?_⟩
  exact PhiFun_natural H x (algebraMap k Ω E.j) ρ Ψ hρH hdia' hneg
    (WeierstrassCurve.Affine.Point.map (σ : Ω →ₐ[k] Ω))
    (WeierstrassCurve.Affine.Point.map_injective (σ : Ω →ₐ[k] Ω))
    ((σ : Ω →ₐ[k] Ω).restrictScalars K) (hnat σ) s s' hs


end ModularCurve

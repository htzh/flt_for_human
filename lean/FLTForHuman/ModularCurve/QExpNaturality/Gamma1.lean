/-
  Existence of an algebraic homomorphism from the `q`-expansion function field
  at level `Γ₁(M)` to an algebraically closed extension `Ω/k`, with a torsion
  point `P₀` of exact order `M` such that every `σ ∈ Ω ≃ₐ[k] Ω` fixing or
  negating `P₀` fixes the homomorphism:
  `ModularCurve.exists_algHom_qExpFunctionFieldC_gamma1_comp_eq_of_map_eq_or_eq_neg`.

  Transcribed from the pinned FLT `aa2d8b3`
  `Theorems/Thm_ModularCurve_exists_algHom_qExpFunctionFieldC_gamma1_comp_eq_of_map_eq_or_eq_neg.lean`
  and
  `P2M/Sol/S_ModularCurve_exists_algHom_qExpFunctionFieldC_gamma1_comp_eq_of_map_eq_or_eq_neg.lean`.
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_exists_algHom_qExpFunctionFieldC_gamma1_comp_eq_of_map_eq_or_eq_neg.lean>
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_algHom_qExpFunctionFieldC_gamma1_comp_eq_of_map_eq_or_eq_neg.lean>

  The shared prelude is in `QExpNaturality/Prelude.lean`; the `Γ₁`-specific helper
  `Gamma1_one_eq_top` is kept here. The pin's `tateLaurent_a₁/a₂/a₃` are proved
  inline in the proof below rather than restated.

  spec-pin: Theorems/Thm_ModularCurve_exists_algHom_qExpFunctionFieldC_gamma1_comp_eq_of_map_eq_or_eq_neg.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_algHom_qExpFunctionFieldC_gamma1_comp_eq_of_map_eq_or_eq_neg.lean
-/
module

public import FLTForHuman.ModularCurve.QExpNaturality.Prelude
public import FLTForHuman.ModularCurve.TateCurve.TateLaurentPrimitiveRoot
public import FLTForHuman.ModularCurve.TateSlots.ToricPointDictionary
public import FLTForHuman.WeierstrassCurve.Monodromy.TorsionOrbit
public import FLTForHuman.ModularCurve.X1.FunctionFieldIndex
public import FLTForHuman.ModularCurve.Degree.TateInvariants
public import FLTForHuman.ModularCurve.Degree.PhiDegree
public import FLTForHuman.Modular.Algebra.GammaH
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open ModularCurve.QExpNaturality WeierstrassCurve.Monodromy
open scoped MatrixGroups

attribute [local instance] embAction clsAction ptAction

namespace ModularCurve

universe u v

theorem Gamma1_one_eq_top : CongruenceSubgroup.Gamma1 1 = ⊤ := by
  refine eq_top_iff.2 fun A _ => ?_
  rw [CongruenceSubgroup.Gamma1_mem]
  exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

theorem exists_algHom_qExpFunctionFieldC_gamma1_comp_eq_of_map_eq_or_eq_neg
    (K : Type u) [Field K] [IsAlgClosed K] (M : ℕ) [NeZero M] (hM : (M : K) ≠ 0)
    (x : qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M))
    (hx : (x : LaurentSeries K) = jqModC K)
    (k Ω : Type v) [Field k] [Field Ω] [DecidableEq Ω] [Algebra K k] [Algebra K Ω] [Algebra k Ω]
    [IsScalarTower K k Ω] [IsAlgClosure k Ω] (E : WeierstrassCurve k) [E.IsElliptic]
    (hE : Transcendental K E.j) (hgen : IntermediateField.adjoin K ({E.j} : Set k) = ⊤) :
    ∃ (P₀ : (E.baseChange Ω).toAffine.Point)
      (ψ₀ : qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M) →ₐ[K] Ω),
      addOrderOf P₀ = M ∧ ψ₀ x = algebraMap k Ω E.j ∧
      ∀ σ : Ω ≃ₐ[k] Ω,
        (WeierstrassCurve.Affine.Point.map (σ : Ω →ₐ[k] Ω) P₀ = P₀ ∨
          WeierstrassCurve.Affine.Point.map (σ : Ω →ₐ[k] Ω) P₀ = -P₀) →
        ((σ : Ω →ₐ[k] Ω).restrictScalars K).comp ψ₀ = ψ₀ := by
  classical

  let F : Type u := LaurentSeries K
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  have : Algebra.IsAlgebraic k Ω := IsAlgClosure.isAlgebraic
  have hMΩ : (M : Ω) ≠ 0 := fun h =>
    hM ((algebraMap K Ω).injective (by rw [map_natCast, map_zero]; exact h))
  have hyt : Transcendental K (jqModC K) := transcendental_jqModC K
  obtain ⟨ι, hιj⟩ := exists_algHom_apply_eq E.j hE hgen (jqModC K : F) hyt
  let L := AlgebraicClosure F
  let ιL : k →+* L := (algebraMap F L).comp (ι : k →+* F)
  let : Algebra k L := ιL.toAlgebra
  have hιL : ∀ z : k, algebraMap k L z = algebraMap F L (ι z) := fun z => rfl
  have : IsScalarTower K k L := IsScalarTower.of_algebraMap_eq fun c => by
    rw [hιL, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have hML : (M : L) ≠ 0 := fun h =>
    hM ((algebraMap K L).injective (by rw [map_natCast, map_zero]; exact h))

  let ιΩ : Ω →ₐ[k] L := IsAlgClosed.lift
  let ιΩK : Ω →ₐ[K] L := ιΩ.restrictScalars K
  have hιΩK : ∀ z, ιΩK z = ιΩ z := fun z => rfl
  have hιΩKinj : Function.Injective ιΩK := ιΩ.toRingHom.injective

  let θ : (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M)) →ₐ[K] L := (IsScalarTower.toAlgHom K F L).comp (IntermediateField.val (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M)))
  have hθ : ∀ g : (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M)), θ g = algebraMap F L (g : F) := fun g => rfl
  have hθx : θ x = ιΩK (algebraMap k Ω E.j) := by
    rw [hθ, hx, hιΩK, AlgHom.commutes, hιL, hιj]

  set Kx := IntermediateField.adjoin K ({x} : Set (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M))) with hKx
  obtain ⟨hfinU, hdegU⟩ :=
    ModularCurve.finiteDimensional_and_finrank_adjoin_jqModC_qExpFunctionFieldC_le_index K
      (CongruenceSubgroup.Gamma1 M) (SeparabilityCharP.T_mem_Gamma1 M)
      (CohCarrier.GammaH M ⊥ ⊔ Subgroup.zpowers (-1))
      (by rw [CohCarrier.GammaH_bot]; exact le_sup_left)
      (fun γ hγ => by
        have := mem_or_neg_mem_of_mem_sup (CohCarrier.GammaH M ⊥) γ hγ
        rwa [CohCarrier.GammaH_bot] at this)
      x hx
  have := hfinU
  have hrangeθ : ∀ f : (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M)), θ f ∈ ιΩK.range := by
    intro f
    have hint : IsIntegral Kx f := IsIntegral.of_finite Kx f
    let φ : Kx →+* L := θ.toRingHom.comp (algebraMap Kx (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M)))
    have hφroot : ((minpoly Kx f).map φ).eval (θ f) = 0 := by
      rw [Polynomial.eval_map]
      change Polynomial.eval₂ (θ.toRingHom.comp (algebraMap Kx (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M)))) (θ.toRingHom f) (minpoly Kx f) = 0
      rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]

    have hφΩ : ∀ z : Kx, φ z ∈ Set.range ιΩK := by
      let T : IntermediateField K (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M)) := IntermediateField.comap θ ιΩK.fieldRange
      have hle : Kx ≤ T := by
        rw [hKx, IntermediateField.adjoin_le_iff]
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy]
        change θ x ∈ ιΩK.fieldRange
        rw [hθx]
        exact ⟨_, rfl⟩
      intro z
      have hz : (z : (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M))) ∈ T := hle z.2
      change θ z ∈ ιΩK.fieldRange at hz
      obtain ⟨w, hw⟩ := AlgHom.mem_fieldRange.1 hz
      exact ⟨w, hw⟩
    have hlift : (minpoly Kx f).map φ ∈ Polynomial.lifts (ιΩK : Ω →+* L) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact hφΩ _
    obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 hlift
    have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hq
      exact (Polynomial.map_ne_zero (minpoly.ne_zero hint)) hq.symm
    have hqroot : q.eval₂ (ιΩK : Ω →+* L) (θ f) = 0 := by
      rw [← Polynomial.eval_map, hq]; exact hφroot
    obtain ⟨z, hz⟩ := mem_range_of_eval₂_eq_zero (ιΩK : Ω →+* L) q hq0 (θ f) hqroot
    exact ⟨z, hz⟩

  let eΩ : Ω ≃ₐ[K] ιΩK.range := AlgEquiv.ofInjective ιΩK hιΩKinj
  have heΩ : ∀ z : ιΩK.range, ιΩK (eΩ.symm z) = (z : L) := fun z => by
    rw [← AlgEquiv.ofInjective_apply ιΩK hιΩKinj]; simp [eΩ]
  let ψ₀ : (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M)) →ₐ[K] Ω := (eΩ.symm : ιΩK.range →ₐ[K] Ω).comp (θ.codRestrict ιΩK.range hrangeθ)
  have hψ₀ : ∀ f : (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M)), ιΩK (ψ₀ f) = θ f := by
    intro f
    change ιΩK (eΩ.symm _) = _
    rw [heΩ]
    rfl
  have hψ₀x : ψ₀ x = algebraMap k Ω E.j := by
    apply hιΩKinj
    rw [hψ₀, hθx]

  set G := (Ω ≃ₐ[k] Ω) with hGdef
  have hstabψ : ∀ σ : Ω ≃ₐ[k] Ω,
      σ ∈ MulAction.stabilizer (Ω ≃ₐ[k] Ω) ψ₀ ↔ ((σ : Ω →ₐ[k] Ω).restrictScalars K).comp ψ₀ = ψ₀ :=
    fun σ => Iff.rfl

  have horb_sub : MulAction.orbit (Ω ≃ₐ[k] Ω) ψ₀ ⊆ {ψ : (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M)) →ₐ[K] Ω | ψ x = algebraMap k Ω E.j} := by
    rintro ψ ⟨σ, rfl⟩
    show (σ • ψ₀) x = algebraMap k Ω E.j
    rw [emb_smul_apply, hψ₀x, AlgEquiv.commutes]
  obtain ⟨hfinNE, hcardNE⟩ := finite_and_natCard_normalised_le (K := K) (Ω := Ω) x (algebraMap k Ω E.j)
  have hNEfin : ({ψ : (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M)) →ₐ[K] Ω | ψ x = algebraMap k Ω E.j} : Set ((qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M)) →ₐ[K] Ω)).Finite :=
    Set.finite_coe_iff.1 hfinNE
  have horbfin : (MulAction.orbit (Ω ≃ₐ[k] Ω) ψ₀).Finite := hNEfin.subset horb_sub
  have hidxψ_le : (MulAction.stabilizer (Ω ≃ₐ[k] Ω) ψ₀).index ≤
      (CohCarrier.GammaH M ⊥ ⊔ Subgroup.zpowers (-1)).index := by
    rw [MulAction.index_stabilizer]
    calc (MulAction.orbit (Ω ≃ₐ[k] Ω) ψ₀).ncard
        ≤ ({ψ : (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M)) →ₐ[K] Ω | ψ x = algebraMap k Ω E.j} : Set ((qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M)) →ₐ[K] Ω)).ncard :=
          Set.ncard_le_ncard horb_sub hNEfin
      _ = Nat.card {ψ : (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M)) →ₐ[K] Ω // ψ x = algebraMap k Ω E.j} := by
          rw [← Nat.card_coe_set_eq]; rfl
      _ ≤ _ := hcardNE.trans hdegU
  have hidxψ_ne : (MulAction.stabilizer (Ω ≃ₐ[k] Ω) ψ₀).index ≠ 0 := by
    rw [MulAction.index_stabilizer]
    exact ((Set.ncard_pos horbfin).2 ⟨ψ₀, MulAction.mem_orbit_self ψ₀⟩).ne'

  by_cases hM1 : M = 1
  · subst hM1
    refine ⟨0, ψ₀, addOrderOf_zero, hψ₀x, fun σ _ => ?_⟩
    have htop : CohCarrier.GammaH 1 ⊥ ⊔ Subgroup.zpowers (-1) = ⊤ := by
      refine eq_top_iff.2 (le_trans ?_ le_sup_left)
      rw [CohCarrier.GammaH_bot, Gamma1_one_eq_top]
    rw [htop, Subgroup.index_top] at hidxψ_le
    have h1 : (MulAction.stabilizer (Ω ≃ₐ[k] Ω) ψ₀).index = 1 := by omega
    rw [Subgroup.index_eq_one] at h1
    have hσ : σ ∈ MulAction.stabilizer (Ω ≃ₐ[k] Ω) ψ₀ := by rw [h1]; exact Subgroup.mem_top σ
    exact (hstabψ σ).1 hσ

  have hM2 : 2 ≤ M := by
    have := NeZero.ne M
    omega
  have : NeZero (M : K) := ⟨hM⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K M
  let T : WeierstrassCurve F := tateLaurent K
  let TL : WeierstrassCurve L := T.baseChange L
  let EL : WeierstrassCurve L := E.baseChange L
  have : TL.IsElliptic := show (T.map _).IsElliptic from inferInstance
  have : EL.IsElliptic := show (E.map _).IsElliptic from inferInstance
  have hTLj : TL.j = algebraMap F L (jqModC K) := by
    change (T.map (algebraMap F L)).j = _
    rw [WeierstrassCurve.map_j, ModularCurve.j_tateLaurent]
  have hELj : EL.j = algebraMap F L (jqModC K) := by
    change (E.map (algebraMap k L)).j = _
    rw [WeierstrassCurve.map_j, hιL, hιj]
  have hTLtr : Transcendental K TL.j := by
    rw [hTLj]
    exact (transcendental_algebraMap_iff (algebraMap F L).injective).2 hyt
  have hELtr : Transcendental K EL.j := by
    rw [hELj]
    exact (transcendental_algebraMap_iff (algebraMap F L).injective).2 hyt
  have hTc₄ : TL.c₄ ≠ 0 := c₄_ne_zero_of_transcendental_j TL hTLtr
  have hTc₆ : TL.c₆ ≠ 0 := c₆_ne_zero_of_transcendental_j TL hTLtr
  have hEc₄ : EL.c₄ ≠ 0 := c₄_ne_zero_of_transcendental_j EL hELtr
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq (E := TL) (E' := EL)
    (hTLj.trans hELj.symm)
  obtain ⟨e, he⟩ := exists_pointEquiv_of_smul_eq C TL EL hC

  obtain ⟨PT, hPTord, hPTlaw⟩ :=
    ModularCurve.exists_point_tateLaurent_nsmul_eq_toricPoint_of_isPrimitiveRoot K M ζ L hM2 hζ
  have hPT0 : M • PT = 0 := (hPTord M).2 (dvd_refl M)
  have hPTM : addOrderOf PT = M := by
    refine Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.2 hPT0) ?_
    exact (hPTord _).1 (addOrderOf_nsmul_eq_zero PT)
  have hM1dvd : ¬ M ∣ 1 := fun h => hM1 (Nat.dvd_one.1 h)
  obtain ⟨hns1, hPT1⟩ := hPTlaw 1 hM1dvd
  rw [one_nsmul] at hPT1
  set Xs : F := (toricPoint K 1 ζ).1 with hXs
  set XL : L := algebraMap F L (toricPoint K 1 (ζ ^ 1)).1 with hXL
  set YL : L := algebraMap F L (toricPoint K 1 (ζ ^ 1)).2 with hYL
  have hXLs : XL = algebraMap F L Xs := by rw [hXL, hXs, pow_one]

  set PE : EL.toAffine.Point := e.symm PT with hPE
  have hPEM : addOrderOf PE = M := by rw [hPE, AddEquiv.addOrderOf_eq, hPTM]
  have hePE : e PE = PT := by rw [hPE, AddEquiv.apply_symm_apply]

  obtain ⟨xE, yE, hxyE, hPExy⟩ : ∃ (xE yE : L) (h : EL.toAffine.Nonsingular xE yE),
      PE = .some xE yE h := by
    refine exists_eq_some_of_ne_zero PE fun h0 => ?_
    rw [h0, addOrderOf_zero] at hPEM
    exact hM1 hPEM.symm
  have hXrel : (C.u : L) ^ 2 * xE + C.r = XL := by
    obtain ⟨h', he'⟩ := he xE yE hxyE
    have h1 : e PE = .some XL YL hns1 := by rw [hePE, hPT1]
    rw [hPExy, he'] at h1
    exact (Point.some.inj h1).1

  have hta₁ : (tateLaurent K).a₁ = 1 := by
    rw [tateLaurent, WeierstrassCurve.map_a₁, tatePowerSeries_a₁, map_one]
  have hTa₁ : TL.a₁ = 1 := by
    change (T.map (algebraMap F L)).a₁ = 1
    rw [WeierstrassCurve.map_a₁]; change algebraMap F L (tateLaurent K).a₁ = 1
    rw [hta₁, map_one]
  have hta₂ : (tateLaurent K).a₂ = 0 := by
    rw [tateLaurent, WeierstrassCurve.map_a₂, tatePowerSeries_a₂, map_zero]
  have hTa₂ : TL.a₂ = 0 := by
    change (T.map (algebraMap F L)).a₂ = 0
    rw [WeierstrassCurve.map_a₂]; change algebraMap F L (tateLaurent K).a₂ = 0
    rw [hta₂, map_zero]
  have hta₃ : (tateLaurent K).a₃ = 0 := by
    rw [tateLaurent, WeierstrassCurve.map_a₃, tatePowerSeries_a₃, map_zero]
  have hTa₃ : TL.a₃ = 0 := by
    change (T.map (algebraMap F L)).a₃ = 0
    rw [WeierstrassCurve.map_a₃]; change algebraMap F L (tateLaurent K).a₃ = 0
    rw [hta₃, map_zero]
  have hTb₂ : TL.b₂ = 1 := by
    simp only [WeierstrassCurve.b₂, hTa₁, hTa₂]; ring
  have hTb₄ : TL.b₄ = 2 * TL.a₄ := by
    simp only [WeierstrassCurve.b₄, hTa₁, hTa₃]; ring
  have hTa₄ : TL.a₄ = algebraMap F L T.a₄ := by
    change (T.map (algebraMap F L)).a₄ = _
    rw [WeierstrassCurve.map_a₄]
  have hTc₄' : TL.c₄ = algebraMap F L T.c₄ := by
    change (T.map (algebraMap F L)).c₄ = _
    rw [WeierstrassCurve.map_c₄]
  have hTc₆' : TL.c₆ = algebraMap F L T.c₆ := by
    change (T.map (algebraMap F L)).c₆ = _
    rw [WeierstrassCurve.map_c₆]

  set uu : L := (C.u : L) with huu
  set vv : L := ((C.u⁻¹ : Lˣ) : L) with hvv
  have hvu : vv * uu = 1 := by
    rw [hvv, huu, Units.val_inv_eq_inv_val]; exact inv_mul_cancel₀ C.u.ne_zero
  have hEb₂ : EL.b₂ = vv ^ 2 * (1 + 12 * C.r) := by
    rw [← hC, variableChange_b₂, hTb₂]
  have hEb₄ : EL.b₄ = vv ^ 4 * (2 * TL.a₄ + C.r + 6 * C.r ^ 2) := by
    rw [← hC, variableChange_b₄, hTb₂, hTb₄]; ring
  have hEc₄' : EL.c₄ = vv ^ 4 * TL.c₄ := by rw [← hC, variableChange_c₄]
  have hEc₆' : EL.c₆ = vv ^ 6 * TL.c₆ := by rw [← hC, variableChange_c₆]
  have hvv0 : vv ≠ 0 := by rw [hvv]; exact (C.u⁻¹).ne_zero

  have hI1 : 12 * xE + EL.b₂ = vv ^ 2 * (1 + 12 * XL) := by
    rw [hEb₂, ← hXrel]
    linear_combination (-(12 * xE * (vv * uu + 1))) * hvu

  have hI2 : 6 * xE ^ 2 + EL.b₂ * xE + EL.b₄ = vv ^ 4 * (XL + 6 * XL ^ 2 + 2 * TL.a₄) := by
    rw [hEb₂, hEb₄, ← hXrel]
    have hvu2 : vv ^ 2 * uu ^ 2 = 1 := by
      calc vv ^ 2 * uu ^ 2 = (vv * uu) ^ 2 := by ring
        _ = 1 := by rw [hvu, one_pow]
    have hvu4 : vv ^ 4 * uu ^ 4 = 1 := by
      calc vv ^ 4 * uu ^ 4 = (vv * uu) ^ 4 := by ring
        _ = 1 := by rw [hvu, one_pow]
    linear_combination (-(6 * xE ^ 2)) * hvu4 + (-(vv ^ 2 * xE) - 12 * vv ^ 2 * C.r * xE) * hvu2

  obtain ⟨hg₁, hg₂⟩ :=
    ModularCurve.c4_mul_toricPoint_fst_div_c6_mem_qExpFunctionFieldC_gamma1 K M hM2 ζ hζ
  set g₁ : (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M)) := ⟨T.c₄ * (1 + 12 * Xs) / T.c₆, hg₁⟩ with hg₁def
  set g₂ : (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M)) := ⟨(Xs + 6 * Xs ^ 2 + 2 * T.a₄) / T.c₄, hg₂⟩ with hg₂def
  have hθg₁ : θ g₁ = TL.c₄ * (1 + 12 * XL) / TL.c₆ := by
    rw [hθ, hTc₄', hTc₆', hXLs]
    change algebraMap F L (T.c₄ * (1 + 12 * Xs) / T.c₆) = _
    simp only [map_div₀, map_mul, map_add, map_one, map_ofNat]
  have hθg₂ : θ g₂ = (XL + 6 * XL ^ 2 + 2 * TL.a₄) / TL.c₄ := by
    rw [hθ, hTc₄', hTa₄, hXLs]
    change algebraMap F L ((Xs + 6 * Xs ^ 2 + 2 * T.a₄) / T.c₄) = _
    simp only [map_div₀, map_mul, map_add, map_pow, map_ofNat]

  have hv2 : vv ^ 2 = EL.c₆ * TL.c₄ / (EL.c₄ * TL.c₆) := by
    rw [hEc₄', hEc₆', eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hvv0) hTc₄) hTc₆)]
    ring
  have hJ1 : 12 * xE + EL.b₂ = EL.c₆ / EL.c₄ * θ g₁ := by
    rw [hI1, hv2, hθg₁, div_mul_eq_mul_div, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hEc₄ hTc₆) (mul_ne_zero hEc₄ hTc₆)]
    ring
  have hJ2 : 6 * xE ^ 2 + EL.b₂ * xE + EL.b₄ = EL.c₄ * θ g₂ := by
    rw [hI2, hθg₂, hEc₄', ← mul_div_assoc, eq_div_iff hTc₄]
    ring

  set S : IntermediateField K L := θ.fieldRange with hSdef
  have hSθ : ∀ g : (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M)), θ g ∈ S := fun g => ⟨g, rfl⟩
  have hSk : ∀ z : k, algebraMap k L z ∈ S := by
    intro z
    let ιKL : k →ₐ[K] L := (IsScalarTower.toAlgHom K F L).comp ι
    have hιKL : ∀ z, ιKL z = algebraMap k L z := fun z => rfl
    have hz : z ∈ (⊤ : IntermediateField K k) := IntermediateField.mem_top
    rw [← hgen] at hz
    have hmap : (IntermediateField.adjoin K ({E.j} : Set k)).map ιKL ≤ S := by
      rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy, hιKL, hιL, hιj]
      have : θ x = algebraMap F L (jqModC K) := by rw [hθ, hx]
      rw [← this]
      exact hSθ x
    rw [← hιKL]
    exact hmap ⟨z, hz, rfl⟩
  have hSa : ∀ w : k, algebraMap k L w ∈ S := hSk
  have hSb₂ : EL.b₂ ∈ S := by
    have : EL.b₂ = algebraMap k L E.b₂ := by
      change (E.map (algebraMap k L)).b₂ = _; rw [WeierstrassCurve.map_b₂]
    rw [this]; exact hSa _
  have hSb₄ : EL.b₄ ∈ S := by
    have : EL.b₄ = algebraMap k L E.b₄ := by
      change (E.map (algebraMap k L)).b₄ = _; rw [WeierstrassCurve.map_b₄]
    rw [this]; exact hSa _
  have hSc₄ : EL.c₄ ∈ S := by
    have : EL.c₄ = algebraMap k L E.c₄ := by
      change (E.map (algebraMap k L)).c₄ = _; rw [WeierstrassCurve.map_c₄]
    rw [this]; exact hSa _
  have hSc₆ : EL.c₆ ∈ S := by
    have : EL.c₆ = algebraMap k L E.c₆ := by
      change (E.map (algebraMap k L)).c₆ = _; rw [WeierstrassCurve.map_c₆]
    rw [this]; exact hSa _

  have hxES : xE ∈ S := by
    by_cases h6 : (6 : K) = 0
    ·
      have h6L : (6 : L) = 0 := by
        have := congrArg (algebraMap K L) h6
        rwa [map_ofNat, map_zero] at this
      have h24L : (24 : L) = 0 := by
        have : (24 : L) = 4 * 6 := by norm_num
        rw [this, h6L, mul_zero]
      have hc₄b : EL.c₄ = EL.b₂ ^ 2 := by
        have : EL.c₄ = EL.b₂ ^ 2 - 24 * EL.b₄ := rfl
        rw [this, h24L, zero_mul, sub_zero]
      have hb₂0 : EL.b₂ ≠ 0 := by
        intro h0
        apply hEc₄
        rw [hc₄b, h0, zero_pow two_ne_zero]
      have hlin : EL.b₂ * xE = EL.c₄ * θ g₂ - EL.b₄ := by
        have := hJ2
        rw [show (6 : L) * xE ^ 2 = 0 by rw [h6L, zero_mul], zero_add] at this
        linear_combination this
      have hxeq : xE = (EL.c₄ * θ g₂ - EL.b₄) * EL.b₂⁻¹ := by
        rw [← hlin, mul_comm EL.b₂ xE, mul_assoc, mul_inv_cancel₀ hb₂0, mul_one]
      rw [hxeq]
      exact mul_mem (sub_mem (mul_mem hSc₄ (hSθ g₂)) hSb₄) (inv_mem hSb₂)
    ·
      have h2 : (2 : K) ≠ 0 := by
        intro h2
        apply h6
        rw [show (6 : K) = 2 * 3 by norm_num, h2, zero_mul]
      have h12 : (12 : K) ≠ 0 := by
        rw [show (12 : K) = 2 * 6 by norm_num]
        exact mul_ne_zero h2 h6
      have h12L : (12 : L) ≠ 0 := by
        intro h0
        apply h12
        apply (algebraMap K L).injective
        rw [map_ofNat, map_zero, h0]
      have hxeq : xE = (EL.c₆ / EL.c₄ * θ g₁ - EL.b₂) * (12 : L)⁻¹ := by
        rw [← hJ1, add_sub_cancel_right, mul_comm (12 : L) xE, mul_assoc, mul_inv_cancel₀ h12L,
          mul_one]
      rw [hxeq]
      refine mul_mem (sub_mem (mul_mem (div_mem hSc₆ hSc₄) (hSθ g₁)) hSb₂) (inv_mem ?_)
      exact IntermediateField.natCast_mem S 12
  obtain ⟨w, hw⟩ : ∃ w : (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M)), θ w = xE := AlgHom.mem_fieldRange.1 hxES

  let ιp : (E.baseChange Ω).toAffine.Point →+ EL.toAffine.Point := Point.map ιΩ
  have hιp : Function.Injective ιp := Point.map_injective ιΩ
  have htorΩ : Nat.card {Q : (E.baseChange Ω).toAffine.Point // M • Q = 0} = M ^ 2 :=
    natCard_torsion_of_isAlgClosed (Ω := Ω) E M hMΩ
  have htorL : Nat.card {Q : EL.toAffine.Point // M • Q = 0} = M ^ 2 :=
    natCard_torsion_of_isAlgClosed (Ω := L) E M hML
  have hPE0 : M • PE = 0 := CohCarrier.TorsionOrbitCount.nsmul_of_addOrderOf_eq hPEM
  obtain ⟨P₀, -, hP₀⟩ := exists_eq_of_nsmul_eq_zero ιp hιp M htorΩ htorL PE hPE0
  have hP₀M : addOrderOf P₀ = M := by
    have := addOrderOf_injective ιp hιp P₀
    rw [hP₀, hPEM] at this
    exact this.symm

  obtain ⟨x₀, y₀, hxy₀, hP₀xy⟩ : ∃ (x₀ y₀ : Ω) (h : (E.baseChange Ω).toAffine.Nonsingular x₀ y₀),
      P₀ = .some x₀ y₀ h := by
    refine exists_eq_some_of_ne_zero P₀ fun h0 => ?_
    rw [h0, addOrderOf_zero] at hP₀M
    exact hM1 hP₀M.symm
  have hx₀ : ιΩ x₀ = xE := by
    have h1 : ιp P₀ = .some xE yE hxyE := by rw [hP₀, hPExy]
    rw [hP₀xy] at h1
    exact (Point.some.inj h1).1
  have hψ₀w : ψ₀ w = x₀ := by
    apply hιΩKinj
    rw [hψ₀, hw, hιΩK, hx₀]

  let s₀ : Cls (E.baseChange Ω).toAffine.Point M := ⟨orbb M P₀, P₀, hP₀M, rfl⟩
  have hstab_s₀ : ∀ σ : Ω ≃ₐ[k] Ω, σ ∈ MulAction.stabilizer (Ω ≃ₐ[k] Ω) s₀ ↔
      Point.map (σ : Ω →ₐ[k] Ω) P₀ = P₀ ∨ Point.map (σ : Ω →ₐ[k] Ω) P₀ = -P₀ := by
    intro σ
    rw [MulAction.mem_stabilizer_iff]
    exact smul_cls_eq_iff M σ s₀ hP₀M rfl

  have htrans : ∀ P P' : (E.baseChange Ω).toAffine.Point, addOrderOf P = M → addOrderOf P' = M →
      ∃ σ : Ω ≃ₐ[k] Ω, P' = σ • P := fun P P' hP hP' =>
    WeierstrassCurve.exists_algEquiv_map_eq_of_addOrderOf_eq_of_transcendental_j K M hM k Ω E hE hgen
      P P' hP hP'
  obtain ⟨eM⟩ := E.nonempty_torsionBy_addEquiv_zmod_prod_of_isAlgClosed (K := Ω) hMΩ
  have hcls : Nat.card (Cls (E.baseChange Ω).toAffine.Point M) =
      (CohCarrier.GammaH M ⊥ ⊔ Subgroup.zpowers (-1)).index :=
    AddCommGroup.natCard_torsionOrbit_gammaH_eq_index M ⊥ eM
  have hidxH : (MulAction.stabilizer (Ω ≃ₐ[k] Ω) s₀).index =
      (CohCarrier.GammaH M ⊥ ⊔ Subgroup.zpowers (-1)).index := by
    rw [index_stabilizer_cls M htrans s₀, hcls]

  have hle : MulAction.stabilizer (Ω ≃ₐ[k] Ω) ψ₀ ≤ MulAction.stabilizer (Ω ≃ₐ[k] Ω) s₀ := by
    intro σ hσ
    rw [hstab_s₀]
    have hσψ : ((σ : Ω →ₐ[k] Ω).restrictScalars K).comp ψ₀ = ψ₀ := (hstabψ σ).1 hσ
    have hσx₀ : σ x₀ = x₀ := by
      have := congrArg (fun φ : (qExpFunctionFieldC K (CongruenceSubgroup.Gamma1 M)) →ₐ[K] Ω => φ w) hσψ
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at this
      rw [hψ₀w] at this
      exact this
    rw [hP₀xy, Point.map_some]
    exact (Point.X_eq_iff (h₁ := _) (h₂ := hxy₀)).1 hσx₀

  have hge : MulAction.stabilizer (Ω ≃ₐ[k] Ω) s₀ ≤ MulAction.stabilizer (Ω ≃ₐ[k] Ω) ψ₀ :=
    le_of_index_le hle (by rw [hidxH]; exact hidxψ_le) hidxψ_ne

  refine ⟨P₀, ψ₀, hP₀M, hψ₀x, fun σ hσ => ?_⟩
  exact (hstabψ σ).1 (hge ((hstab_s₀ σ).2 hσ))

end ModularCurve

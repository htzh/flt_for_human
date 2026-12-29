/-
  Naturality of the family of algebraic homomorphisms from the `q`-expansion
  function field at level `Γ_H(M)` to an algebraically closed extension `Ω/k`
  of a transcendental-`j` elliptic curve, together with the descent from level
  `Γ_H(M, ⊥)` along a diamond-pullback system and the classification of its
  fibres by the `Γ_H(M) ⊔ ⟨-1⟩`-orbits of order-`M` torsion points.

  Transcribed from the pinned FLT `aa2d8b3`
  `Theorems/Thm_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.lean`
  and
  `P2M/Sol/S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.lean`.
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.lean>
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.lean>

  spec-pin: Theorems/Thm_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.lean
-/
module

public import FLTForHuman.ModularCurve.QExpNaturality.Descent
public import FLTForHuman.ModularCurve.QExpNaturality.GammaHDiamondBot
public import FLTForHuman.ModularCurve.QExpansionIntegrality
public import FLTForHuman.ModularCurve.Defs.XHDiamondModL
public import FLTForHuman.ModularCurve.X1.FunctionFieldIndex
public import FLTForHuman.WeierstrassCurve.Torsion.NatCardStructure
public import FLTForHuman.ModularForms.CohCarrier.TorsionOrbit
public import FLTForHuman.ModularCurve.XH.DiamondPullbackBotCriterion
public import Mathlib.Tactic
public import FLTForHuman.ModularForms.CuspFormSlashHecke

@[expose] public section

set_option autoImplicit false

noncomputable section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine ModularCurve AlgebraicCurve
open WeierstrassCurve.Monodromy
open ModularCurve.QExpNaturality
open CohCarrier.TorsionOrbitCount
open DiamondPullbackBotCriterion (Fb FH)
open scoped MatrixGroups ModularForm

namespace ModularCurve.QExpNaturality

section Unique

open UpperHalfPlane

variable {K : Type*} [Field K] {M : ℕ} [NeZero M] (H : Subgroup (ZMod M)ˣ)

local notation "Γᴳ(" M ", " H ")" =>
  ((CohCarrier.GammaH M H : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

local notation "Γ¹ᴳ(" M ")" =>
  ((CongruenceSubgroup.Gamma1 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

omit [NeZero M] in
theorem slash_eq_self {k : ℤ} (a : ModularForm Γᴳ(M, H) k) {ε : SL(2, ℤ)}
    (hε : ε ∈ CohCarrier.GammaH M H) : (⇑a : ℍ → ℂ) ∣[k] ε = ⇑a := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantFormClass.slash_action_eq a _ (Subgroup.mem_map_of_mem _ hε)

def liftForm {k : ℤ} (F : ModularForm Γ¹ᴳ(M) k)
    (hinv : ∀ δ ∈ CohCarrier.GammaH M H, (⇑F : ℍ → ℂ) ∣[k] δ = ⇑F) : ModularForm Γᴳ(M, H) k where
  toFun := F
  slash_action_eq' A hA := by
    obtain ⟨δ, hδ, rfl⟩ := hA
    have h := hinv δ hδ
    rw [ModularForm.SL_slash] at h
    exact h
  holo' := F.holo'
  bdd_at_cusps' {c} hc := F.bdd_at_cusps'
    ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc))

@[scoped simp] theorem coe_liftForm {k : ℤ} (F : ModularForm Γ¹ᴳ(M) k)
    (hinv : ∀ δ ∈ CohCarrier.GammaH M H, (⇑F : ℍ → ℂ) ∣[k] δ = ⇑F) :
    (⇑(liftForm H F hinv) : ℍ → ℂ) = ⇑F := rfl

theorem exists_isIntegralQExp_pow_smul_slash {k : ℤ} (a : ModularForm Γᴳ(M, H) k) {pa : PowerSeries ℤ}
    (ha : IsIntegralQExp a pa) (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 M) :
    ∃ (n : ℕ) (f₁ : ModularForm Γᴳ(M, H) k) (p₁ : PowerSeries ℤ), IsIntegralQExp f₁ p₁ ∧
      (⇑f₁ : ℍ → ℂ) = ((M : ℂ) ^ n) • ((⇑a : ℍ → ℂ) ∣[k] γ) := by
  let a₁ : ModularForm Γ¹ᴳ(M) k := restrictForm (Subgroup.map_mono (CohCarrier.Gamma1_le_GammaH M H)) a
  obtain ⟨n, F, p₁, hF, hFeq⟩ :=
    ModularCurve.exists_isIntegralQExp_level_pow_smul_slash_of_mem_Gamma0 M a₁ ha γ hγ
  have hinv : ∀ δ ∈ CohCarrier.GammaH M H, (⇑F : ℍ → ℂ) ∣[k] δ = ⇑F := by
    intro δ hδ
    have hε : γ * δ * γ⁻¹ ∈ CohCarrier.GammaH M H := CohCarrier.conj_mem_GammaH M H ⟨γ, hγ⟩ ⟨δ, hδ⟩
    rw [hFeq, ModularForm.SL_smul_slash, coe_restrictForm, ← SlashAction.slash_mul,
      show γ * δ = (γ * δ * γ⁻¹) * γ by group, SlashAction.slash_mul, slash_eq_self H a hε]
  exact ⟨n, liftForm H F hinv, p₁, hF, hFeq⟩

omit [NeZero M] in
theorem exists_intCast_smul {k : ℤ} (f : ModularForm Γᴳ(M, H) k) {p : PowerSeries ℤ}
    (hf : IsIntegralQExp f p) (c : ℤ) :
    ∃ f' : ModularForm Γᴳ(M, H) k, IsIntegralQExp f' (PowerSeries.C c * p) ∧
      (⇑f' : ℍ → ℂ) = (c : ℂ) • (⇑f : ℍ → ℂ) := by
  refine ⟨(c : ℝ) • f, ?_, ?_⟩
  · have h1 : (⇑((c : ℝ) • f) : ℍ → ℂ) = ((c : ℝ) : ℂ) • (⇑f : ℍ → ℂ) := by
      rw [FunLike.coe_smul]
      funext τ
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [IsIntegralQExp, h1, ModularForm.qExpansion_smul one_pos (DiamondPullbackBotCriterion.one_mem_strictPeriods_H M H) ((c : ℝ) : ℂ) f,
      ← hf, map_mul, PowerSeries.map_C, eq_intCast, PowerSeries.smul_eq_C_mul, Complex.ofReal_intCast]
  · rw [FunLike.coe_smul]
    funext τ
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_intCast]

omit [NeZero M] in
theorem div_mem {k : ℤ} (f g : ModularForm Γᴳ(M, H) k) {pf pg : PowerSeries ℤ}
    (hf : IsIntegralQExp f pf) (hg : IsIntegralQExp g pg) :
    intSeriesC K pf / intSeriesC K pg ∈ qExpFunctionFieldC K (CohCarrier.GammaH M H) := by
  by_cases h0 : intSeriesC K pg = 0
  · rw [h0, div_zero]; exact zero_mem _
  · exact div_mem_qExpFunctionFieldC f g hf hg h0

theorem symm_incl_eq (hMK : (M : K) ≠ 0)
    (ρH : CongruenceSubgroup.Gamma0 M →* (FH K M H ≃ₐ[K] FH K M H)) (hρH : IsDiamondPullbackModL K M H ρH)
    (ρ : CongruenceSubgroup.Gamma0 M →* (Fb K M ≃ₐ[K] Fb K M)) (hρ : IsDiamondPullbackModL K M ⊥ ρ)
    (γ : CongruenceSubgroup.Gamma0 M) (w : FH K M H) :
    (ρ γ).symm (incl H w) = incl H ((ρH γ).symm w) := by

  let E : IntermediateField K (FH K M H) :=
    { carrier := {y | (ρ γ).symm (incl H y) = incl H ((ρH γ).symm y)}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul] at *; rw [ha, hb]
      one_mem' := by simp only [Set.mem_ofPred_eq, map_one]
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *; rw [ha, hb]
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]
      algebraMap_mem' := fun r => by
        simp only [Set.mem_ofPred_eq, AlgHom.commutes, AlgEquiv.commutes]
      inv_mem' := fun a ha => by
        simp only [Set.mem_ofPred_eq, map_inv₀] at *; rw [ha] }
  suffices hgen : intFormRatiosC K (CohCarrier.GammaH M H) ⊆
      (IntermediateField.lift E : Set (LaurentSeries K)) by
    have hle : FH K M H ≤ IntermediateField.lift E := IntermediateField.adjoin_le_iff.mpr hgen
    exact (IntermediateField.mem_lift w).mp (hle w.2)
  rintro z hz
  have hzH : z ∈ FH K M H := IntermediateField.subset_adjoin K _ hz
  obtain ⟨κ, a, b, pa, pb, ha, hb, hb0, rfl⟩ := hz
  refine (IntermediateField.mem_lift (⟨_, hzH⟩ : FH K M H)).mpr ?_
  change (ρ γ).symm (incl H ⟨_, hzH⟩) = incl H ((ρH γ).symm ⟨_, hzH⟩)

  obtain ⟨n₁, f₁, p₁, hf₁, hf₁eq⟩ := exists_isIntegralQExp_pow_smul_slash H a ha γ γ.2
  obtain ⟨n₂, g₁, p₂, hg₁, hg₁eq⟩ := exists_isIntegralQExp_pow_smul_slash H b hb γ γ.2
  set N : ℕ := n₁ + n₂ with hN
  obtain ⟨f₁', hf₁', hf₁'eq⟩ := exists_intCast_smul H f₁ hf₁ ((M : ℤ) ^ n₂)
  obtain ⟨g₁', hg₁', hg₁'eq⟩ := exists_intCast_smul H g₁ hg₁ ((M : ℤ) ^ n₁)
  obtain ⟨f, hf, hfeq⟩ := exists_intCast_smul H a ha ((M : ℤ) ^ N)
  obtain ⟨g, hg, hgeq⟩ := exists_intCast_smul H b hb ((M : ℤ) ^ N)
  have hMN : ∀ m₁ m₂ : ℕ, ((((M : ℤ) ^ m₁ : ℤ) : ℂ) • ((M : ℂ) ^ m₂ • ((⇑a : ℍ → ℂ) ∣[κ] (γ : SL(2, ℤ)))) : ℍ → ℂ) =
      ((((M : ℤ) ^ (m₂ + m₁) : ℤ) : ℂ) • (⇑a : ℍ → ℂ)) ∣[κ] (γ : SL(2, ℤ)) := by
    intro m₁ m₂
    rw [ModularForm.SL_smul_slash, smul_smul, Int.cast_pow, Int.cast_pow, Int.cast_natCast, ← pow_add, add_comm]
  have hfs : (⇑f₁' : ℍ → ℂ) = (⇑f : ℍ → ℂ) ∣[κ] (γ : SL(2, ℤ)) := by
    rw [hf₁'eq, hf₁eq, hfeq, hN]; exact hMN n₂ n₁
  have hgs : (⇑g₁' : ℍ → ℂ) = (⇑g : ℍ → ℂ) ∣[κ] (γ : SL(2, ℤ)) := by
    have hMN' : ∀ m₁ m₂ : ℕ, ((((M : ℤ) ^ m₁ : ℤ) : ℂ) • ((M : ℂ) ^ m₂ • ((⇑b : ℍ → ℂ) ∣[κ] (γ : SL(2, ℤ)))) : ℍ → ℂ) =
        ((((M : ℤ) ^ (m₂ + m₁) : ℤ) : ℂ) • (⇑b : ℍ → ℂ)) ∣[κ] (γ : SL(2, ℤ)) := by
      intro m₁ m₂
      rw [ModularForm.SL_smul_slash, smul_smul, Int.cast_pow, Int.cast_pow, Int.cast_natCast, ← pow_add, add_comm]
    rw [hg₁'eq, hg₁eq, hgeq, hN, add_comm n₁ n₂]; exact hMN' n₁ n₂

  have hMK' : (HahnSeries.C (((M : ℤ) ^ N : ℤ) : K) : LaurentSeries K) ≠ 0 := by
    apply HahnSeries.C_ne_zero
    rw [Int.cast_pow, Int.cast_natCast]
    exact pow_ne_zero N hMK
  have hpg : intSeriesC K (PowerSeries.C ((M : ℤ) ^ N) * pb) ≠ 0 := by
    rw [DiamondPullbackBotCriterion.intSeriesC_C_mul K]; exact mul_ne_zero hMK' hb0
  have hratio : intSeriesC K (PowerSeries.C ((M : ℤ) ^ N) * pa) / intSeriesC K (PowerSeries.C ((M : ℤ) ^ N) * pb) =
      intSeriesC K pa / intSeriesC K pb := by
    rw [DiamondPullbackBotCriterion.intSeriesC_C_mul K, DiamondPullbackBotCriterion.intSeriesC_C_mul K, mul_div_mul_left _ _ hMK']

  set x₁ : FH K M H := ⟨_, div_mem H f₁' g₁' hf₁' hg₁'⟩ with hx₁

  have hH : ρH γ x₁ = ⟨_, hzH⟩ :=
    Subtype.ext ((hρH γ κ f g f₁' g₁' _ _ _ _ hf hg hf₁' hg₁' hfs hgs hpg x₁ rfl).trans hratio)

  have hle : ((CohCarrier.GammaH M ⊥ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ≤ Γᴳ(M, H) :=
    Subgroup.map_mono (CohCarrier.GammaH_mono bot_le)
  have hB : ρ γ (incl H x₁) = incl H ⟨_, hzH⟩ := by
    apply Subtype.ext
    refine (hρ γ κ (restrictForm hle f) (restrictForm hle g) (restrictForm hle f₁') (restrictForm hle g₁')
      _ _ _ _ hf hg hf₁' hg₁' hfs hgs hpg (incl H x₁) (coe_incl H x₁)).trans ?_
    rw [coe_incl]
    exact hratio
  rw [← hB, ← hH, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]

theorem rho_incl_eq (hMK : (M : K) ≠ 0)
    (ρH : CongruenceSubgroup.Gamma0 M →* (FH K M H ≃ₐ[K] FH K M H)) (hρH : IsDiamondPullbackModL K M H ρH)
    (ρ : CongruenceSubgroup.Gamma0 M →* (Fb K M ≃ₐ[K] Fb K M)) (hρ : IsDiamondPullbackModL K M ⊥ ρ)
    (γ : CongruenceSubgroup.Gamma0 M) (y : FH K M H) :
    ρ γ (incl H y) = incl H (ρH γ y) := by
  have h := symm_incl_eq H hMK ρH hρH ρ hρ γ (ρH γ y)
  rw [AlgEquiv.symm_apply_apply] at h
  rw [← h, AlgEquiv.apply_symm_apply]

end Unique

end ModularCurve.QExpNaturality

namespace ModularCurve

universe u v

theorem exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j
    (K : Type u) [Field K] [IsAlgClosed K] (M : ℕ) [NeZero M] (hM : (M : K) ≠ 0)
    (H : Subgroup (ZMod M)ˣ)
    (x : qExpFunctionFieldC K (CohCarrier.GammaH M H)) (hx : (x : LaurentSeries K) = jqModC K)
    (k Ω : Type v) [Field k] [Field Ω] [DecidableEq Ω] [Algebra K k] [Algebra K Ω] [Algebra k Ω]
    [IsScalarTower K k Ω] (E : WeierstrassCurve k) [E.IsElliptic]
    (hE : Transcendental K E.j)
    (hfull : Nat.card {P : (E.baseChange Ω).toAffine.Point // M • P = 0} = M ^ 2) :
    ∃ Ψ : {P : (E.baseChange Ω).toAffine.Point // addOrderOf P = M} →
        {ψ : qExpFunctionFieldC K (CohCarrier.GammaH M H) →ₐ[K] Ω // ψ x = algebraMap k Ω E.j},
      (∀ (σ : Ω ≃ₐ[k] Ω) (P P' : {P : (E.baseChange Ω).toAffine.Point // addOrderOf P = M}),
        P'.1 = WeierstrassCurve.Affine.Point.map (σ : Ω →ₐ[k] Ω) P.1 →
          ((Ψ P').1 : qExpFunctionFieldC K (CohCarrier.GammaH M H) →ₐ[K] Ω) =
            ((σ : Ω →ₐ[k] Ω).restrictScalars K).comp (Ψ P).1) ∧
      (∀ (ρ : CongruenceSubgroup.Gamma0 M →*
          (qExpFunctionFieldC K (CohCarrier.GammaH M H) ≃ₐ[K]
            qExpFunctionFieldC K (CohCarrier.GammaH M H))),
        IsDiamondPullbackModL K M H ρ →
        ∀ (γ : CongruenceSubgroup.Gamma0 M)
          (P P' : {P : (E.baseChange Ω).toAffine.Point // addOrderOf P = M}),
          P'.1 = ((((γ : SL(2, ℤ)) 0 0 : ℤ) : ZMod M).val) • P.1 →
            ((Ψ P').1 : qExpFunctionFieldC K (CohCarrier.GammaH M H) →ₐ[K] Ω) =
              ((Ψ P).1 : qExpFunctionFieldC K (CohCarrier.GammaH M H) →ₐ[K] Ω).comp
                (ρ γ : qExpFunctionFieldC K (CohCarrier.GammaH M H) →ₐ[K]
                  qExpFunctionFieldC K (CohCarrier.GammaH M H))) ∧
      (∀ (u : (ZMod M)ˣ) (P P' : {P : (E.baseChange Ω).toAffine.Point // addOrderOf P = M}),
        u ∈ H ⊔ Subgroup.zpowers (-1) → P'.1 = (u : ZMod M).val • P.1 → Ψ P' = Ψ P) ∧
      (∀ P P' : {P : (E.baseChange Ω).toAffine.Point // addOrderOf P = M},
        Ψ P' = Ψ P → ∃ u : (ZMod M)ˣ, u ∈ H ⊔ Subgroup.zpowers (-1) ∧
          P'.1 = (u : ZMod M).val • P.1) ∧
      (∀ ψ : qExpFunctionFieldC K (CohCarrier.GammaH M H) →ₐ[K] Ω,
        ψ x = algebraMap k Ω E.j →
          ∃ P : {P : (E.baseChange Ω).toAffine.Point // addOrderOf P = M},
            ((Ψ P).1 : qExpFunctionFieldC K (CohCarrier.GammaH M H) →ₐ[K] Ω) = ψ) := by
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

  let cls : {P : (E.baseChange Ω).toAffine.Point // addOrderOf P = M} →
      XH (E.baseChange Ω).toAffine.Point M H :=
    fun R => ⟨orb H R.1, R.1, R.2, rfl⟩
  have hcls : ∀ R, (PhiFun H x (algebraMap k Ω E.j) Ψ (cls R)).1 = res H (Ψ R).1 :=
    fun R => PhiFun_spec H x (algebraMap k Ω E.j) ρ Ψ hρH hdia' hneg R (cls R) rfl

  let ΨH : {P : (E.baseChange Ω).toAffine.Point // addOrderOf P = M} →
      {ψ : qExpFunctionFieldC K (CohCarrier.GammaH M H) →ₐ[K] Ω // ψ x = (algebraMap k Ω E.j)} :=
    fun R => ⟨res H (Ψ R).1, (Ψ R).2⟩
  have hΨH : ∀ R, (ΨH R).1 = res H (Ψ R).1 := fun R => rfl
  refine ⟨ΨH, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro σ R R' h
    apply AlgHom.ext
    intro y
    show (Ψ R').1 (incl H y) = σ ((Ψ R).1 (incl H y))
    rw [hnat σ R R' h]
    rfl
  ·
    intro ρH hρH' γ R R' h
    apply AlgHom.ext
    intro y
    show (Ψ R').1 (incl H y) = (Ψ R).1 (incl H (ρH γ y))
    rw [hdia' γ R R' h, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    exact congrArg ((Ψ R).1 : Fb K M →ₐ[K] Ω) (rho_incl_eq H hM ρH hρH' ρ hρ γ y)
  ·
    intro u R R' hu h
    exact Subtype.ext (res_eq_of_mem_orb H x (algebraMap k Ω E.j) ρ Ψ hρH hdia' hneg R R' ⟨u, hu, h⟩)
  ·
    intro R R' h
    have h1 : PhiFun H x (algebraMap k Ω E.j) Ψ (cls R') = PhiFun H x (algebraMap k Ω E.j) Ψ (cls R) := by
      apply Subtype.ext
      rw [hcls, hcls, ← hΨH, ← hΨH, h]
    have h2 : (cls R').1 = (cls R).1 := congrArg Subtype.val (hinj h1)
    have h3 : R'.1 ∈ orb H R.1 := by
      change R'.1 ∈ (cls R).1
      rw [← h2]
      exact mem_orb_self H (nsmul_of_addOrderOf_eq R'.2)
    obtain ⟨u, hu, hu'⟩ := h3
    exact ⟨u, hu, hu'⟩
  ·
    intro ψ hψ
    obtain ⟨hfd, hdeg⟩ :=
      ModularCurve.finiteDimensional_and_finrank_adjoin_jqModC_qExpFunctionFieldC_le_index K
        (CohCarrier.GammaH M H) (CohCarrier.translation_mem_GammaH M H)
        (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1)) le_sup_left
        (fun γ hγ => mem_or_neg_mem_of_mem_sup _ γ hγ) x hx
    have := hfd
    obtain ⟨hfinNE, hcardNE⟩ := finite_and_natCard_normalised_le (K := K) x (algebraMap k Ω E.j)
    obtain ⟨e⟩ := WeierstrassCurve.nonempty_torsionBy_addEquiv_zmod_prod_of_natCard_torsion_eq_sq
      E M hMk hfull
    have hcardX := AddCommGroup.natCard_torsionOrbit_gammaH_eq_index M H e
    have : (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1)).FiniteIndex :=
      Subgroup.finiteIndex_of_le le_sup_left
    have hidx : (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1)).index ≠ 0 :=
      Subgroup.FiniteIndex.index_ne_zero
    have : Finite (XH (E.baseChange Ω).toAffine.Point M H) :=
      Nat.finite_of_card_ne_zero (by rw [hcardX]; exact hidx)
    have : Finite {φ : FH K M H →ₐ[K] Ω // φ x = (algebraMap k Ω E.j)} := hfinNE
    have hle : Nat.card {φ : FH K M H →ₐ[K] Ω // φ x = (algebraMap k Ω E.j)} ≤
        Nat.card (XH (E.baseChange Ω).toAffine.Point M H) := by
      rw [hcardX]
      exact hcardNE.trans hdeg
    have hbij := hinj.bijective_of_nat_card_le hle
    obtain ⟨s, hs⟩ := hbij.2 ⟨ψ, hψ⟩
    refine ⟨pt H s, ?_⟩
    rw [hΨH, ← PhiFun_val, hs]


end ModularCurve

/-
  Orders of a meromorphic function with a period multiplier at an elliptic point.

  Let `Γ ≤ SL(2, ℤ)` have finite index, contain `-1`, and let `F : ℍ → ℂ` be meromorphic
  everywhere on `ℍ`, transforming under `Γ` by the multiplier
  `χ γ = exp (2πi Re (periodOf Γ γ k))` attached to a weight-two cusp form `k`.  Then the
  meromorphic order of `F ∘ ofComplex` is invariant under `Γ`, and at every point `τ` the
  order `n` is a multiple of half the order of the stabiliser of `τ` in `Γ`:
  `card (stabilizer Γ τ) ∣ 2 * n`.

  The proof imports the shared `SlashOrder` engine (`J`, `mob`, the order calculus), the
  tree's `PointStabilizer` cyclic-stabiliser and divisibility engine, and the period
  algebra of `PeriodOf`; only the row's own multiplier reduction and assembly are private.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_meromorphicOrderAt_smul_eq_and_card_stabilizer_dvd_of_multiplier_eq_exp_periodOf.lean

  **Wiring.**

  spec-pin: Theorems/Thm_ModularCurve_meromorphicOrderAt_smul_eq_and_card_stabilizer_dvd_of_multiplier_eq_exp_periodOf.lean
  spec-pin: P2M/Sol/S_ModularCurve_meromorphicOrderAt_smul_eq_and_card_stabilizer_dvd_of_multiplier_eq_exp_periodOf.lean
-/
module

public import Reserve.ModularConverseAbel.ModularCurve.Period.SlashOrder
public import FLTForHuman.ModularForms.EichlerShimura.ExistsEquivariantPrimitive

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open UpperHalfPlane Filter
open scoped MatrixGroups Topology

namespace ModularCurve
namespace EllipticOrderProofOf

open ModularCurve.SlashOrder
open UpperHalfPlane.StabilizerDvdTwoMulOrder

private theorem tendsto_mob_nhdsNE (γ : SL(2, ℤ)) {τ : ℂ} (hτ : J γ τ ≠ 0)
    (hfix : mob γ τ = τ) : Tendsto (mob γ) (𝓝[≠] τ) (𝓝[≠] τ) := by
  have hc : ContinuousAt (mob γ) τ := continuousAt_mob γ hτ
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have := hc.tendsto
    rw [hfix] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have hJ : ∀ᶠ z in 𝓝[≠] τ, J γ z ≠ 0 :=
      eventually_nhdsWithin_of_eventually_nhds ((continuousAt_J γ τ).eventually_ne hτ)
    have hne : ∀ᶠ z in 𝓝[≠] τ, z ≠ τ := eventually_nhdsWithin_of_forall fun z hz => hz
    filter_upwards [hJ, hne] with z hJz hz
    change mob γ z ≠ τ
    intro h
    have := mob_sub_mob γ hJz hτ
    rw [hfix, h, sub_self] at this
    have h2 : (z - τ) / (J γ z * J γ τ) ≠ 0 :=
      div_ne_zero (sub_ne_zero.2 hz) (mul_ne_zero hJz hτ)
    exact h2 this.symm

private theorem J_sq_zpow_eq_one {f : ℂ → ℂ} {τ : ℂ} (γ : SL(2, ℤ)) (hτ : J γ τ ≠ 0)
    (hfix : mob γ τ = τ) (hinv : ∀ᶠ z in 𝓝[≠] τ, f (mob γ z) = f z)
    (hf : MeromorphicAt f τ) {n : ℤ} (hn : meromorphicOrderAt f τ = n) :
    (J γ τ * J γ τ) ^ n = 1 := by
  obtain ⟨g, hg, hg0, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hn
  have hmt := tendsto_mob_nhdsNE γ hτ hfix
  have hfg' : ∀ᶠ z in 𝓝[≠] τ, f (mob γ z) = (mob γ z - τ) ^ n • g (mob γ z) :=
    hmt.eventually hfg
  have hJ : ∀ᶠ z in 𝓝[≠] τ, J γ z ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds ((continuousAt_J γ τ).eventually_ne hτ)
  have hne : ∀ᶠ z in 𝓝[≠] τ, z ≠ τ := eventually_nhdsWithin_of_forall fun z hz => hz
  have hcmp : ∀ᶠ z in 𝓝[≠] τ, g z = ((J γ z * J γ τ)⁻¹) ^ n * g (mob γ z) := by
    filter_upwards [hfg, hfg', hinv, hJ, hne] with z h1 h2 h3 hJz hz
    have hsub : mob γ z - τ = (z - τ) / (J γ z * J γ τ) := by
      rw [← mob_sub_mob γ hJz hτ, hfix]
    rw [h3, h1, hsub, smul_eq_mul, smul_eq_mul, div_eq_mul_inv, mul_zpow, mul_assoc] at h2
    have hzn : (z - τ) ^ n ≠ 0 := zpow_ne_zero n (sub_ne_zero.2 hz)
    exact mul_left_cancel₀ hzn h2
  have hL : Tendsto g (𝓝[≠] τ) (𝓝 (g τ)) := hg.continuousAt.continuousWithinAt.tendsto
  have hR : Tendsto (fun z => ((J γ z * J γ τ)⁻¹) ^ n * g (mob γ z)) (𝓝[≠] τ)
      (𝓝 (((J γ τ * J γ τ)⁻¹) ^ n * g τ)) := by
    have h1 : ContinuousAt (fun z => ((J γ z * J γ τ)⁻¹) ^ n) τ := by
      refine ContinuousAt.zpow₀ ?_ n (Or.inl (inv_ne_zero (mul_ne_zero hτ hτ)))
      exact ((continuousAt_J γ τ).mul continuousAt_const).inv₀ (mul_ne_zero hτ hτ)
    have h2 : ContinuousAt (fun z => g (mob γ z)) τ := by
      have hgc : ContinuousAt g (mob γ τ) := by rw [hfix]; exact hg.continuousAt
      exact ContinuousAt.comp hgc (continuousAt_mob γ hτ)
    have h3 : ContinuousAt (fun z => ((J γ z * J γ τ)⁻¹) ^ n * g (mob γ z)) τ := h1.mul h2
    have := h3.tendsto
    simp only [hfix] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim := tendsto_nhds_unique (hR.congr' (hcmp.mono fun z hz => hz.symm)) hL
  have h1 : ((J γ τ * J γ τ)⁻¹) ^ n = 1 := by
    have := mul_right_cancel₀ hg0 (hlim.trans (one_mul (g τ)).symm)
    exact this
  rwa [inv_zpow, inv_eq_one] at h1

section Group

variable {Γ : Subgroup SL(2, ℤ)}

private theorem finite_setOf_smul_eq (τ : ℍ) : {g : SL(2, ℤ) | g • τ = τ}.Finite := by
  have h := ProperlyDiscontinuousSMul.finite_stabilizer' (↥𝒮ℒ) τ
  let φ : SL(2, ℤ) → ↥𝒮ℒ := (Matrix.SpecialLinearGroup.mapGL ℝ).rangeRestrict
  have hφ : Function.Injective φ := by
    intro a b hab
    have := congrArg Subtype.val hab
    simpa [φ] using this
  have hset : {g : SL(2, ℤ) | g • τ = τ} = φ ⁻¹' {s : ↥𝒮ℒ | s • τ = τ} := by
    ext g
    rfl
  rw [hset]
  exact h.preimage hφ.injOn

private theorem smul_eq_of_mem_stabilizer {γ : Γ} {τ : ℍ}
    (h : γ ∈ MulAction.stabilizer (Γ) τ) : (γ : SL(2, ℤ)) • τ = τ := h

private theorem mob_eq_of_mem_stabilizer {γ : Γ} {τ : ℍ}
    (h : γ ∈ MulAction.stabilizer (Γ) τ) : mob (γ : SL(2, ℤ)) τ = τ := by
  rw [← coe_smul_eq_mob, smul_eq_of_mem_stabilizer h]

private theorem card_stabilizer_dvd {τ : ℍ} {n : ℤ}
    (h : ∀ γ : MulAction.stabilizer (Γ) τ,
      (J ((γ : Γ) : SL(2, ℤ)) τ * J ((γ : Γ) : SL(2, ℤ)) τ) ^ n = 1) :
    (Nat.card (MulAction.stabilizer (Γ) τ) : ℤ) ∣ 2 * n := by
  refine UpperHalfPlane.StabilizerDvdTwoMulOrder.card_dvd_of_forall_chi_zpow_eq_one Γ τ n
    fun γ => ?_
  rw [UpperHalfPlane.StabilizerDvdTwoMulOrder.chi_apply]
  change J ((γ : Γ) : SL(2, ℤ)) τ ^ (2 * n) = 1
  rw [zpow_mul, zpow_two]
  simpa [sq] using h γ

end Group

section Multiplier

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]

private theorem period_eq_zero_of_isOfFinOrder (k : CuspForm Γ 2) {γ : Γ}
    (hγ : IsOfFinOrder γ) : ModularCurve.periodOf Γ γ k = 0 := by
  obtain ⟨Φ, hΦ⟩ := ModularCurve.exists_hasEquivariantPrimitiveOf Γ k
  have hadd : ∀ a b : Γ, ModularCurve.periodOf Γ (a * b) k =
      ModularCurve.periodOf Γ a k + ModularCurve.periodOf Γ b k := by
    intro a b
    rw [period_eq_sub k hΦ (a * b) UpperHalfPlane.I,
      period_eq_sub k hΦ a ((b : SL(2, ℤ)) • UpperHalfPlane.I),
      period_eq_sub k hΦ b UpperHalfPlane.I, Subgroup.coe_mul, mul_smul]
    ring
  have hpow : ∀ n : ℕ, ModularCurve.periodOf Γ (γ ^ n) k = n * ModularCurve.periodOf Γ γ k := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, period_eq_sub k hΦ 1 UpperHalfPlane.I, Subgroup.coe_one, one_smul]
      simp
    | succ n ih => rw [pow_succ, hadd, ih]; push_cast; ring
  obtain ⟨n, hn, hγn⟩ := hγ.exists_pow_eq_one
  have h := hpow n
  rw [hγn, period_eq_sub k hΦ 1 UpperHalfPlane.I, Subgroup.coe_one, one_smul, sub_self] at h
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  exact (mul_eq_zero.mp h.symm).resolve_left hn'

private theorem isOfFinOrder_of_mem_stabilizer {γ : Γ} {τ : ℍ}
    (h : γ ∈ MulAction.stabilizer Γ τ) : IsOfFinOrder γ := by
  have : IsOfFinOrder (⟨γ, h⟩ : MulAction.stabilizer Γ τ) := isOfFinOrder_of_finite _
  exact (MulAction.stabilizer Γ τ).subtype.isOfFinOrder this

private theorem apply_smul_eq_of_mem_stabilizer (F : ℍ → ℂ) (k : CuspForm Γ 2)
    (hχ : ∀ (γ : Γ) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) =
      Complex.exp (2 * Real.pi * Complex.I * ((ModularCurve.periodOf Γ γ k).re : ℂ)) * F τ)
    {γ : Γ} {τ₀ : ℍ} (h : γ ∈ MulAction.stabilizer Γ τ₀) (τ : ℍ) :
    F ((γ : SL(2, ℤ)) • τ) = F τ := by
  rw [hχ γ τ, period_eq_zero_of_isOfFinOrder k (isOfFinOrder_of_mem_stabilizer h)]
  simp

end Multiplier

section Assembly

variable {Γ : Subgroup SL(2, ℤ)}

private theorem eventually_comp_mob_eq (F : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ)
    (hinv : ∀ w : ℍ, F (γ • w) = F w) :
    ∀ᶠ z in 𝓝[≠] (τ : ℂ), F (ofComplex (mob γ z)) = F (ofComplex z) := by
  have him : ∀ᶠ z in 𝓝 (τ : ℂ), 0 < z.im :=
    Complex.continuous_im.continuousAt.eventually (lt_mem_nhds τ.im_pos)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds him] with z hz
  have h1 : mob γ z = ((γ • (⟨z, hz⟩ : ℍ) : ℍ) : ℂ) := (coe_smul_eq_mob γ ⟨z, hz⟩).symm
  rw [h1, ofComplex_apply, hinv, ofComplex_apply_of_im_pos hz]

private theorem card_stabilizer_dvd_of_invariant (F : ℍ → ℂ) (τ : ℍ)
    (hF : MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ)) {n : ℤ}
    (hn : meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) = n)
    (hinv : ∀ γ ∈ MulAction.stabilizer (Γ) τ,
      ∀ w : ℍ, F ((γ : SL(2, ℤ)) • w) = F w) :
    (Nat.card (MulAction.stabilizer (Γ) τ) : ℤ) ∣ 2 * n := by
  refine card_stabilizer_dvd (Γ := Γ) (τ := τ) (n := n) fun γ => ?_
  exact J_sq_zpow_eq_one (f := fun z : ℂ => F (ofComplex z)) _ (J_coe_ne_zero _ τ)
    (mob_eq_of_mem_stabilizer γ.prop) (eventually_comp_mob_eq F _ τ (hinv _ γ.prop)) hF hn

end Assembly

end EllipticOrderProofOf
end ModularCurve

open UpperHalfPlane
open scoped MatrixGroups Topology

theorem ModularCurve.meromorphicOrderAt_smul_eq_and_card_stabilizer_dvd_of_multiplier_eq_exp_periodOf
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hneg : (-1 : SL(2, ℤ)) ∈ Γ)
    (F : ℍ → ℂ) (k : CuspForm (Γ) 2)
    (hF : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ))
    (hχ : ∀ (γ : Γ) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) =
      Complex.exp (2 * Real.pi * Complex.I * ((ModularCurve.periodOf Γ γ k).re : ℂ)) * F τ) :
    (∀ (γ : Γ) (τ : ℍ),
      meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (((γ : SL(2, ℤ)) • τ : ℍ) : ℂ) =
        meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ)) ∧
    (∀ (τ : ℍ) (n : ℤ),
      meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) = (n : WithTop ℤ) →
        (Nat.card (MulAction.stabilizer (Γ) τ) : ℤ) ∣ 2 * n) := by
  refine ⟨fun γ τ => ?_, fun τ n hn => ?_⟩
  · exact ModularCurve.SlashOrder.meromorphicOrderAt_smul_of_mul F (γ : SL(2, ℤ))
      (Complex.exp_ne_zero _) (hχ γ) τ
  · exact ModularCurve.EllipticOrderProofOf.card_stabilizer_dvd_of_invariant F τ (hF τ) hn
      fun γ hγ w =>
        ModularCurve.EllipticOrderProofOf.apply_smul_eq_of_mem_stabilizer F k hχ hγ w

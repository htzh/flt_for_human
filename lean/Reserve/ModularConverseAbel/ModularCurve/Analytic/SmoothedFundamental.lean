/-
  The smoothed fundamental-domain partition of unity.

  For a finite-index subgroup `Γ ≤ SL(2, ℤ)` and a parameter `T`, the function
  `ModularCurve.smoothedFundamental Γ T` is the sum over the cosets of `Γ` of the smooth
  partition-of-unity pieces `puCut T (mob (q.out) z)`.  It is nonnegative, smooth of all
  orders, compactly supported in the upper half plane, subordinated to the translates of the
  `T`-box, sums to at most `1` over every `Γ`-orbit, sums to `1` for points with
  `max im im⁻¹ ≤ T`, and only finitely many translates meet its support.

  This module adds the missing definition-layer fragment (`puCut`,
  `smoothedFundamental`, `smoothedFundamental_nonneg`, `smoothedFundamental_eq_sum`)
  over the tree's `UpperHalfPlane.LevelOneResidue` cutoff engine (`pOne`, `pTwo`, `bump`,
  `box`, `recip`, `gcut`, `cover`, `pu`), and ports the pin's
  `ModularCurve.contDiff_and_finsum_smoothedFundamental_eq_one`.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Definitions/Def_ModularCurve_SmoothedFundamental.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_contDiff_and_finsum_smoothedFundamental_eq_one.lean

  **Wiring.**

  spec-pin: Definitions/Def_ModularCurve_SmoothedFundamental.lean
  spec-pin: Theorems/Thm_ModularCurve_contDiff_and_finsum_smoothedFundamental_eq_one.lean
  spec-pin: P2M/Sol/S_ModularCurve_contDiff_and_finsum_smoothedFundamental_eq_one.lean
-/
module

public import FLTForHuman.ModularForms.Analytic.LevelOneResidue

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open UpperHalfPlane Filter Complex MulAction Set
open scoped MatrixGroups Topology ContDiff Pointwise

namespace ModularCurve
namespace SmoothedFundamental

open UpperHalfPlane.LevelOneResidue

/-- The Möbius transformation of `ℂ` attached to `γ`. -/
abbrev mob (γ : SL(2, ℤ)) (z : ℂ) : ℂ := UpperHalfPlane.CuspFormResidue.mob γ z

private theorem recip_nonneg' {t : ℝ} (ht : 0 ≤ t) : 0 ≤ recip t :=
  div_nonneg (Real.smoothTransition.nonneg _) ht

private theorem mul_recip_le_one' (t : ℝ) : t * recip t ≤ 1 := by
  unfold recip
  by_cases ht : t = 0
  · simp [ht]
  · rw [mul_div_cancel₀ _ ht]
    exact Real.smoothTransition.le_one _

private theorem gcut_nonneg' (T : ℝ) (z : ℂ) : 0 ≤ gcut T z :=
  sub_nonneg.2 (Real.smoothTransition.le_one _)

private theorem gcut_le_one' (T : ℝ) (z : ℂ) : gcut T z ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

private theorem pu_nonneg' (T : ℝ) (z : ℂ) : 0 ≤ pu T z :=
  mul_nonneg (bump_nonneg _ _) (recip_nonneg' (cover_nonneg _ _))

/-- The cutoff piece of the smoothed fundamental-domain partition. -/
def puCut (T : ℝ) (z : ℂ) : ℝ := pu T z * gcut T z

theorem puCut_nonneg (T : ℝ) (z : ℂ) : 0 ≤ puCut T z :=
  mul_nonneg (pu_nonneg' _ _) (gcut_nonneg' _ _)

theorem puCut_le_pu (T : ℝ) (z : ℂ) : puCut T z ≤ pu T z :=
  mul_le_of_le_one_right (pu_nonneg' _ _) (gcut_le_one' _ _)

theorem support_puCut_subset (T : ℝ) : Function.support (puCut T) ⊆ box T :=
  fun _ hz => support_bump_subset T (support_pu_subset T (left_ne_zero_of_mul hz))

theorem tsupport_puCut_subset (T : ℝ) : tsupport (puCut T) ⊆ box T :=
  closure_minimal (support_puCut_subset T) (isClosed_box T)

theorem puCut_eq_pu_of_im_le {T : ℝ} {z : ℂ} (h : z.im ≤ T) : puCut T z = pu T z := by
  rw [puCut, gcut_eq_one h, mul_one]

end SmoothedFundamental
end ModularCurve

def ModularCurve.smoothedFundamental (Γ : Subgroup SL(2, ℤ)) (T : ℝ) (z : ℂ) : ℝ :=
  ∑ᶠ q : SL(2, ℤ) ⧸ Γ,
    ModularCurve.SmoothedFundamental.puCut T (ModularCurve.SmoothedFundamental.mob (Quotient.out q) z)

namespace ModularCurve
namespace SmoothedFundamental

theorem smoothedFundamental_nonneg (Γ : Subgroup SL(2, ℤ)) (T : ℝ) (z : ℂ) :
    0 ≤ ModularCurve.smoothedFundamental Γ T z :=
  finsum_nonneg fun _ => puCut_nonneg _ _

theorem smoothedFundamental_eq_sum (Γ : Subgroup SL(2, ℤ)) [Fintype (SL(2, ℤ) ⧸ Γ)] (T : ℝ)
    (z : ℂ) : ModularCurve.smoothedFundamental Γ T z =
      ∑ q : SL(2, ℤ) ⧸ Γ, puCut T (mob (Quotient.out q) z) :=
  finsum_eq_sum_of_fintype _

end SmoothedFundamental
end ModularCurve

namespace ModularCurve
namespace SmoothedFundamentalProof

open ModularCurve.SmoothedFundamental
open UpperHalfPlane.LevelOneResidue UpperHalfPlane.ResidueTrace

local notation "𝕌" => UpperHalfPlane.upperHalfPlaneSet

private theorem im_mob (γ : SL(2, ℤ)) (z : ℂ) :
    (mob γ z).im = z.im / Complex.normSq (denom γ z) := by
  have hdetR : ((γ 0 0 : ℤ) : ℝ) * γ 1 1 - ((γ 0 1 : ℤ) : ℝ) * γ 1 0 = 1 := by
    have := γ.det_coe; rw [Matrix.det_fin_two] at this; exact_mod_cast this
  change (num (γ : GL (Fin 2) ℝ) z / denom (γ : GL (Fin 2) ℝ) z).im = _
  rw [Complex.div_im, num_eq, denom_eq]
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul,
    sub_zero, Complex.add_im, Complex.mul_im, add_zero]
  rw [← sub_div]
  congr 1
  · linear_combination z.im * hdetR

private theorem im_pos_of_im_mob_pos (γ : SL(2, ℤ)) {z : ℂ} (h : 0 < (mob γ z).im) :
    0 < z.im := by
  rw [im_mob] at h
  by_contra hz
  push Not at hz
  have : z.im / Complex.normSq (denom γ z) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hz (Complex.normSq_nonneg _)
  linarith

private theorem analyticAt_mob_all (γ : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (mob γ) z := by
  have hbody : mob γ = fun w => num (γ : GL (Fin 2) ℝ) w / denom (γ : GL (Fin 2) ℝ) w := rfl
  rw [hbody]
  exact (analyticAt_num γ z).div (analyticAt_denom γ z) (denom_ne_zero' γ hz)

private theorem mob_contDiffAt_all (γ : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) (n : ℕ∞) :
    ContDiffAt ℝ n (mob γ) z :=
  ((analyticAt_mob_all γ hz).contDiffAt (n := n)).restrict_scalars ℝ

private theorem hasFiniteSupport_puCut_mob (T : ℝ) (τ : ℍ) :
    Function.HasFiniteSupport fun γ : SL(2, ℤ) => puCut T (mob γ τ) :=
  (hasFiniteSupport_bump_mob T τ).subset fun _ hγ =>
    support_pu_subset T (left_ne_zero_of_mul hγ)

private theorem finsum_pu_mob_le_one (T : ℝ) (τ : ℍ) :
    ∑ᶠ γ : SL(2, ℤ), pu T (mob γ τ) ≤ 1 := by
  unfold pu
  simp_rw [cover_mob]
  rw [← finsum_mul]
  exact mul_recip_le_one' _

private theorem pOne_contDiff (n : ℕ∞) : ContDiff ℝ n pOne :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff

private theorem pTwo_contDiff (T : ℝ) (n : ℕ∞) : ContDiff ℝ n (pTwo T) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

private theorem bump_contDiff' (T : ℝ) (n : ℕ∞) : ContDiff ℝ n (bump T) :=
  ((pOne_contDiff n).comp Complex.reCLM.contDiff).mul
    ((pTwo_contDiff T n).comp Complex.imCLM.contDiff)

private theorem recip_contDiff (n : ℕ∞) : ContDiff ℝ n recip := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases lt_or_ge (1 / 8 : ℝ) t with h | h
  · exact ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt).div contDiffAt_id
      (by positivity)
  · have : recip =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (show t < 1 / 4 by linarith)] with s hs
      simp [recip, Real.smoothTransition.zero_of_nonpos (by linarith [hs.out] : 4 * s - 1 ≤ 0)]
    exact contDiffAt_const.congr_of_eventuallyEq this

private theorem gcut_contDiff (T : ℝ) (n : ℕ∞) : ContDiff ℝ n (gcut T) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (Complex.imCLM.contDiff.sub
    contDiff_const))

private theorem cover_contDiffAt (T : ℝ) {z : ℂ} (hz : 0 < z.im) (n : ℕ∞) :
    ContDiffAt ℝ n (cover T) z := by
  obtain ⟨s, hs⟩ := cover_eventuallyEq_sum T hz
  refine ContDiffAt.congr_of_eventuallyEq ?_ hs
  exact ContDiffAt.sum fun γ _ =>
    (bump_contDiff' T n).contDiffAt.comp z (mob_contDiffAt_all γ hz n)

private theorem pu_contDiff' (T : ℝ) (n : ℕ∞) : ContDiff ℝ n (pu T) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases lt_or_ge 0 z.im with hz | hz
  · exact (bump_contDiff' T n).contDiffAt.mul ((recip_contDiff n).contDiffAt.comp z
      (cover_contDiffAt T hz n))
  · have : pu T =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(Complex.continuous_im.isOpen_preimage _ isOpen_Iio).mem_nhds
        (show z ∈ Complex.im ⁻¹' Iio (5 / 8 : ℝ) by
          simp only [mem_preimage, mem_Iio]; linarith)] with w hw
      have hb : bump T w = 0 := by
        by_contra hb
        have := (mem_of_bump_ne_zero hb).2.1
        simp only [mem_preimage, mem_Iio] at hw; linarith
      simp [pu, hb]
    exact contDiffAt_const.congr_of_eventuallyEq this

private theorem puCut_contDiff (T : ℝ) (n : ℕ∞) : ContDiff ℝ n (puCut T) :=
  (pu_contDiff' T n).mul (gcut_contDiff T n)

section Coset

variable {G : Type*} [Group G] (Γ : Subgroup G)

private def cosetEquiv : (G ⧸ Γ) × Γ ≃ G where
  toFun p := p.1.out * p.2
  invFun g := ((g : G ⧸ Γ), ⟨(Quotient.out (g : G ⧸ Γ))⁻¹ * g,
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : G ⧸ Γ))⟩)
  left_inv p := by
    obtain ⟨q, γ⟩ := p
    have hq : ((q.out * (γ : G) : G) : G ⧸ Γ) = q := by
      rw [QuotientGroup.mk_mul_of_mem _ γ.2, QuotientGroup.out_eq']
    ext
    · exact hq
    · simp only
      rw [hq, inv_mul_cancel_left]
  right_inv g := by
    simp only
    rw [mul_inv_cancel_left]

private theorem cosetEquiv_apply (p : (G ⧸ Γ) × Γ) : cosetEquiv Γ p = p.1.out * p.2 := rfl

private theorem finsum_sum_coset [Fintype (G ⧸ Γ)] {M : Type*} [AddCommMonoid M] (f : G → M)
    (hf : Function.HasFiniteSupport f) :
    ∑ᶠ γ : Γ, ∑ q : G ⧸ Γ, f (q.out * γ) = ∑ᶠ g : G, f g := by
  have hinj : ∀ q : G ⧸ Γ, Function.HasFiniteSupport fun γ : Γ => f (q.out * γ) := by
    intro q
    refine (hf.preimage (f := fun γ : Γ => q.out * (γ : G)) ?_)
    exact (fun a _ b _ h => Subtype.ext (mul_left_cancel h))
  rw [finsum_sum_comm _ (fun (γ : Γ) (q : G ⧸ Γ) => f (q.out * γ)) fun q _ => hinj q]
  have hF : Function.HasFiniteSupport fun p : (G ⧸ Γ) × Γ => f (cosetEquiv Γ p) :=
    hf.preimage (cosetEquiv Γ).injective.injOn
  rw [← finsum_comp_equiv (cosetEquiv Γ) (f := f), finsum_curry _ hF, finsum_eq_sum_of_fintype]
  rfl

end Coset

section Support

variable (Γ : Subgroup SL(2, ℤ)) (T : ℝ)

private instance continuousConstSMulSL : ContinuousConstSMul SL(2, ℤ) ℍ where
  continuous_const_smul γ := by
    have h : (fun z : ℍ => γ • z) =
        fun z : ℍ => (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) • z := by
      funext z
      exact MulAction.compHom_smul_def (Matrix.SpecialLinearGroup.mapGL ℝ) γ z
    rw [h]
    exact continuous_const_smul _

private theorem im_pos_of_puCut_mob_ne_zero {T : ℝ} {σ : SL(2, ℤ)} {z : ℂ}
    (h : puCut T (mob σ z) ≠ 0) : 0 < z.im :=
  im_pos_of_im_mob_pos σ (im_pos_of_bump_ne_zero (support_pu_subset T (left_ne_zero_of_mul h)))

private def piece (T : ℝ) (σ : SL(2, ℤ)) : Set ℂ := ((↑) : ℍ → ℂ) '' (σ⁻¹ • boxH T)

private theorem isCompact_piece (σ : SL(2, ℤ)) : IsCompact (piece T σ) :=
  ((isCompact_boxH T).smul σ⁻¹).image continuous_coe

private theorem piece_subset (σ : SL(2, ℤ)) : piece T σ ⊆ 𝕌 := by
  rintro _ ⟨τ, -, rfl⟩; exact τ.im_pos

private theorem mem_piece_of_ne_zero {T : ℝ} {σ : SL(2, ℤ)} {z : ℂ}
    (h : puCut T (mob σ z) ≠ 0) : z ∈ piece T σ := by
  have hz := im_pos_of_puCut_mob_ne_zero h
  refine ⟨⟨z, hz⟩, ?_, rfl⟩
  rw [Set.mem_inv_smul_set_iff]
  show ((σ • (⟨z, hz⟩ : ℍ) : ℍ) : ℂ) ∈ box T
  rw [← UpperHalfPlane.CuspFormResidue.mob_coe σ (⟨z, hz⟩ : ℍ)]
  exact support_puCut_subset T h

private theorem puCut_mob_contDiff (σ : SL(2, ℤ)) (n : ℕ∞) :
    ContDiff ℝ n fun z => puCut T (mob σ z) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases lt_or_ge 0 z.im with hz | hz
  · exact (puCut_contDiff T n).contDiffAt.comp z (mob_contDiffAt_all σ hz n)
  · have hzK : z ∉ piece T σ := fun h => absurd (piece_subset T σ h) (not_lt.2 hz)
    have hev : (fun w => puCut T (mob σ w)) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isCompact_piece T σ).isClosed.isOpen_compl.mem_nhds hzK] with w hw
      by_contra h
      exact hw (mem_piece_of_ne_zero h)
    exact contDiffAt_const.congr_of_eventuallyEq hev

variable [Γ.FiniteIndex]

private scoped instance : Fintype (SL(2, ℤ) ⧸ Γ) := Fintype.ofFinite _

private def carrier : Set ℂ := ⋃ q : SL(2, ℤ) ⧸ Γ, piece T (Quotient.out q)

private theorem isCompact_carrier : IsCompact (carrier Γ T) :=
  isCompact_iUnion fun _ => isCompact_piece T _

private theorem carrier_subset : carrier Γ T ⊆ 𝕌 :=
  Set.iUnion_subset fun _ => piece_subset T _

private theorem mem_carrier_of_ne_zero {z : ℂ} (h : ModularCurve.smoothedFundamental Γ T z ≠ 0) :
    z ∈ carrier Γ T := by
  rw [smoothedFundamental_eq_sum] at h
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact Set.mem_iUnion.2 ⟨q, mem_piece_of_ne_zero hq⟩

private theorem eq_zero_of_notMem_carrier {z : ℂ} (h : z ∉ carrier Γ T) :
    ModularCurve.smoothedFundamental Γ T z = 0 := by
  by_contra h'; exact h (mem_carrier_of_ne_zero Γ T h')

private theorem hasCompactSupport : HasCompactSupport (ModularCurve.smoothedFundamental Γ T) :=
  HasCompactSupport.intro (isCompact_carrier Γ T) fun _ hz => eq_zero_of_notMem_carrier Γ T hz

private theorem tsupport_subset : tsupport (ModularCurve.smoothedFundamental Γ T) ⊆ 𝕌 :=
  (closure_minimal (fun _ hz => mem_carrier_of_ne_zero Γ T hz)
    (isCompact_carrier Γ T).isClosed).trans (carrier_subset Γ T)

private theorem contDiff (n : ℕ∞) : ContDiff ℝ n (ModularCurve.smoothedFundamental Γ T) := by
  have : ModularCurve.smoothedFundamental Γ T =
      fun z => ∑ q : SL(2, ℤ) ⧸ Γ, puCut T (mob (Quotient.out q) z) :=
    funext (smoothedFundamental_eq_sum Γ T)
  rw [this]
  exact ContDiff.sum fun q _ => puCut_mob_contDiff T _ n

end Support

section Sums

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (T : ℝ)

private theorem finsum_smul_eq (τ : ℍ) :
    ∑ᶠ γ : Γ, ModularCurve.smoothedFundamental Γ T (((γ : SL(2, ℤ)) • τ : ℍ) : ℂ) =
      ∑ᶠ δ : SL(2, ℤ), puCut T (mob δ τ) := by
  have h1 : ∀ γ : Γ, ModularCurve.smoothedFundamental Γ T (((γ : SL(2, ℤ)) • τ : ℍ) : ℂ) =
      ∑ q : SL(2, ℤ) ⧸ Γ, puCut T (mob (Quotient.out q * (γ : SL(2, ℤ))) τ) := by
    intro γ
    rw [smoothedFundamental_eq_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← UpperHalfPlane.CuspFormResidue.mob_coe (γ : SL(2, ℤ)) τ]
    change puCut T (UpperHalfPlane.CuspFormResidue.mob (Quotient.out q)
        (UpperHalfPlane.CuspFormResidue.mob (γ : SL(2, ℤ)) τ)) =
      puCut T (UpperHalfPlane.CuspFormResidue.mob ((Quotient.out q) * (γ : SL(2, ℤ))) τ)
    rw [mob_mob]
  simp_rw [h1]
  exact finsum_sum_coset Γ (fun δ => puCut T (mob δ τ)) (hasFiniteSupport_puCut_mob T τ)

private def carrierH : Set ℍ := ((↑) : ℍ → ℂ) ⁻¹' carrier Γ T

private theorem isCompact_carrierH : IsCompact (carrierH Γ T) :=
  isCompact_coe_preimage (isCompact_carrier Γ T) (carrier_subset Γ T)

private theorem finite_support_smul (τ : ℍ) :
    (Function.support fun γ : Γ =>
      ModularCurve.smoothedFundamental Γ T (((γ : SL(2, ℤ)) • τ : ℍ) : ℂ)).Finite := by
  have hfin := finite_moving {τ} (carrierH Γ T) isCompact_singleton (isCompact_carrierH Γ T)
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  intro γ hγ
  refine ⟨(γ : SL(2, ℤ)) • τ, ⟨τ, rfl, rfl⟩, ?_⟩
  exact mem_carrier_of_ne_zero Γ T hγ

private theorem finsum_smul_le_one (τ : ℍ) :
    ∑ᶠ γ : Γ, ModularCurve.smoothedFundamental Γ T (((γ : SL(2, ℤ)) • τ : ℍ) : ℂ) ≤ 1 := by
  rw [finsum_smul_eq]
  refine le_trans ?_ (finsum_pu_mob_le_one T τ)
  have hf := hasFiniteSupport_puCut_mob T τ
  have hg := hasFiniteSupport_pu_mob T τ
  have hsub1 : Function.support (fun γ : SL(2, ℤ) => puCut T (mob γ τ)) ⊆
      ↑(hf.toFinset ∪ hg.toFinset) := by
    intro γ hγ
    exact Finset.mem_coe.2 (Finset.mem_union.2 (Or.inl ((Set.Finite.mem_toFinset hf).2 hγ)))
  have hsub2 : Function.support (fun γ : SL(2, ℤ) => pu T (mob γ τ)) ⊆
      ↑(hf.toFinset ∪ hg.toFinset) := by
    intro γ hγ
    exact Finset.mem_coe.2 (Finset.mem_union.2 (Or.inr ((Set.Finite.mem_toFinset hg).2 hγ)))
  rw [finsum_eq_sum_of_support_subset _ hsub1,
    finsum_eq_sum_of_support_subset _ hsub2]
  exact Finset.sum_le_sum fun γ _ => puCut_le_pu T _

private theorem finsum_smul_eq_one {τ : ℍ} (hτ : max τ.im τ.im⁻¹ ≤ T) :
    ∑ᶠ γ : Γ, ModularCurve.smoothedFundamental Γ T (((γ : SL(2, ℤ)) • τ : ℍ) : ℂ) = 1 := by
  rw [finsum_smul_eq]
  have h1 : τ.im ≤ T + 3 := by linarith [le_max_left τ.im τ.im⁻¹]
  have h2 : τ.im⁻¹ ≤ T + 3 := by linarith [le_max_right τ.im τ.im⁻¹]
  rw [← finsum_pu_mob τ (half_le_cover τ h1 h2)]
  refine finsum_congr fun δ => puCut_eq_pu_of_im_le ?_
  change (UpperHalfPlane.CuspFormResidue.mob δ (τ : ℂ)).im ≤ T
  rw [UpperHalfPlane.CuspFormResidue.mob_coe δ τ, UpperHalfPlane.coe_im]
  exact (im_smul_le_max δ τ).trans hτ

private theorem exists_finset_disjoint :
    ∃ G : Finset SL(2, ℤ), ∀ δ : SL(2, ℤ), δ ∉ G → ∀ τ : ℍ,
      ModularCurve.smoothedFundamental Γ T τ ≠ 0 →
        ModularCurve.smoothedFundamental Γ T ((δ • τ : ℍ) : ℂ) = 0 := by
  have hfin := finite_moving (carrierH Γ T) (carrierH Γ T) (isCompact_carrierH Γ T)
    (isCompact_carrierH Γ T)
  refine ⟨hfin.toFinset, fun δ hδ τ hτ => ?_⟩
  by_contra h
  refine hδ (hfin.mem_toFinset.2 ⟨δ • τ, ⟨τ, ?_, rfl⟩, ?_⟩)
  · exact mem_carrier_of_ne_zero Γ T hτ
  · exact mem_carrier_of_ne_zero Γ T h

end Sums

end SmoothedFundamentalProof

end ModularCurve

open UpperHalfPlane
open scoped MatrixGroups Topology

theorem ModularCurve.contDiff_and_finsum_smoothedFundamental_eq_one
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (T : ℝ) :
    (∀ n : ℕ∞, ContDiff ℝ n (ModularCurve.smoothedFundamental Γ T)) ∧
    HasCompactSupport (ModularCurve.smoothedFundamental Γ T) ∧
    tsupport (ModularCurve.smoothedFundamental Γ T) ⊆ {z : ℂ | 0 < z.im} ∧
    (∀ z : ℂ, 0 ≤ ModularCurve.smoothedFundamental Γ T z) ∧
    (∀ τ : ℍ, (Function.support fun γ : Γ =>
        ModularCurve.smoothedFundamental Γ T (((γ : SL(2, ℤ)) • τ : ℍ) : ℂ)).Finite) ∧
    (∀ τ : ℍ,
      ∑ᶠ γ : Γ, ModularCurve.smoothedFundamental Γ T (((γ : SL(2, ℤ)) • τ : ℍ) : ℂ) ≤ 1) ∧
    (∀ τ : ℍ, max τ.im τ.im⁻¹ ≤ T →
      ∑ᶠ γ : Γ, ModularCurve.smoothedFundamental Γ T (((γ : SL(2, ℤ)) • τ : ℍ) : ℂ) = 1) ∧
    (∃ G : Finset SL(2, ℤ), ∀ δ : SL(2, ℤ), δ ∉ G → ∀ τ : ℍ,
      ModularCurve.smoothedFundamental Γ T τ ≠ 0 →
        ModularCurve.smoothedFundamental Γ T ((δ • τ : ℍ) : ℂ) = 0) :=
  ⟨ModularCurve.SmoothedFundamentalProof.contDiff Γ T,
    ModularCurve.SmoothedFundamentalProof.hasCompactSupport Γ T,
    ModularCurve.SmoothedFundamentalProof.tsupport_subset Γ T,
    ModularCurve.SmoothedFundamental.smoothedFundamental_nonneg Γ T,
    ModularCurve.SmoothedFundamentalProof.finite_support_smul Γ T,
    ModularCurve.SmoothedFundamentalProof.finsum_smul_le_one Γ T,
    fun _ hτ => ModularCurve.SmoothedFundamentalProof.finsum_smul_eq_one Γ T hτ,
    ModularCurve.SmoothedFundamentalProof.exists_finset_disjoint Γ T⟩

/-
  The period-plus-Petersson membership for a meromorphic function with a period multiplier.

  Let `Γ ≤ SL(2, ℤ)` have finite index and contain `-1`, `k ∈ S₂(Γ)` a weight-two cusp
  form, and `F : ℍ → ℂ` meromorphic with multiplier
  `exp (2πi Re (periodOf Γ γ k))` under `Γ` and a nonzero limit at every cusp.  For a
  finite set `S` of orbit representatives of the non-vanishing divisor points of `F`,
  with prescribed orders `n`, there is `Λ ∈ periodLatticeOf Γ` such that for every
  `g ∈ S₂(Γ)`
  `∑ s ∈ S, 2 n s / card (stabilizer Γ s) · periodAlongOf Γ I s g
  + I · ∫ petersson 2 k g + Λ g = 0`.

  The proof is the pin's: the invariant untwisted `Φ` from `UntwistInvariant` and the
  winding-pairing limit from `WindingPairing` give the limit of the smoothed integral
  `I/π · ∫ Eg/Φ · (∂Φ ∂̄hT - ∂̄Φ ∂hT) + 2 ∑ᶠ ord(a) Eg(a) hT(a)`; the height identity
  computes the same expression via `Complex.integral_mul_logDeriv_mul_dbar_eq_neg_pi_mul_finsum`
  and integration by parts as `-2 I · ∫ petersson · y⁻² hT`; and
  `FLT.Gamma0FundamentalSet.tendsto_integral_mul_smoothedFundamental` evaluates that
  limit as `-I · ∫ petersson`.  The `Γ`-invariance of the order sum is `EllipticOrder`,
  its vanishing `DegreeZero`, and `OrbitReps` is not needed here because the divisor data
  is supplied directly.

  The unique engine of this row is the height identity and its integration-by-parts
  step `integral_Eg_mul_conj_mul_del`.  The small primitives `Eg`, `kC`, `hT` and their
  continuity/derivative lemmas are not copied from the pin: they are the public
  `ModularCurve.DivisorTerm.Eg` and `ModularCurve.WindingReciprocity.{kC,hasDerivAt_Eg,
  differentiableOn_Eg,differentiableOn_kC,continuousOn_kC,hT,hT_props,hT_eq_zero_of_notMem,
  smoothedFundamental_eq_zero_of_notMem}` promoted from `WindingPairing.lean` (private →
  public, no marker needed).  The `∂̄` operator is the tree's `Complex.dbar`; only `del`
  and the compact-support package are local.  `SmoothedReciprocityOf.integrableOn_petersson`
  is the public copy promoted in `PeterssonBoundaryUnfolding.lean`; the later multiplier rows
  reuse it.

  FLT provenance, pinned `aa2d8b3`:
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_mem_periodLatticeOf_sum_periodAlongOf_add_petersson_eq_of_multiplier_eq_exp.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_exists_mem_periodLatticeOf_sum_periodAlongOf_add_petersson_eq_of_multiplier_eq_exp.lean

  **Wiring.**

  spec-pin: Theorems/Thm_ModularCurve_exists_mem_periodLatticeOf_sum_periodAlongOf_add_petersson_eq_of_multiplier_eq_exp.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_mem_periodLatticeOf_sum_periodAlongOf_add_petersson_eq_of_multiplier_eq_exp.lean
-/
module

public import Reserve.ModularConverseAbel.ModularCurve.Analytic.WindingPairing
public import Reserve.ModularConverseAbel.ModularCurve.Analytic.SmoothedFundamental
public import Reserve.ModularConverseAbel.ModularCurve.Analytic.SmoothedFundamentalIntegral
public import Reserve.ModularConverseAbel.ModularCurve.Period.UntwistInvariant
public import Reserve.ModularConverseAbel.ModularCurve.Period.MeromorphicOrder
public import Reserve.ModularConverseAbel.ModularCurve.Period.EllipticOrder
public import Reserve.ModularConverseAbel.ModularCurve.Period.DegreeZero
public import FLTForHuman.ModularForms.EichlerShimura.ExistsEquivariantPrimitive
public import FLTForHuman.ModularForms.EichlerShimura.PeriodOf
public import FLTForHuman.Analysis.Complex.Dbar
public import FLTForHuman.Analysis.Complex.Pompeiu
public import FLTForHuman.Analysis.Complex.MeromorphicResidue
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.NumberTheory.ModularForms.Bounds
public import Mathlib.NumberTheory.ModularForms.Petersson

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open UpperHalfPlane hiding I
open MeasureTheory Filter Set
open Complex
open scoped MatrixGroups Topology Real ComplexConjugate ModularForm

namespace ModularCurve
namespace SmoothedReciprocityOf

open ModularCurve.DivisorTerm ModularCurve.WindingReciprocity

local notation "𝕌" => UpperHalfPlane.upperHalfPlaneSet

section Primitives

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]

private theorem hasDerivAt_kC (g : CuspForm Γ 2) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (kC Γ g) (deriv (kC Γ g) z) z :=
  ((differentiableOn_kC Γ g).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasDerivAt

private theorem continuousOn_deriv_kC (g : CuspForm Γ 2) : ContinuousOn (deriv (kC Γ g)) 𝕌 :=
  ((differentiableOn_kC Γ g).analyticOnNhd isOpen_upperHalfPlaneSet).deriv.continuousOn

end Primitives

section TestFunctions

private def del (ψ : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ ψ z 1 - I * fderiv ℝ ψ z I) / 2

private theorem del_eq_zero_of_fderiv_eq_zero {ψ : ℂ → ℂ} {z : ℂ} (h : fderiv ℝ ψ z = 0) :
    del ψ z = 0 := by simp [del, h]

private theorem mul_eq_of_tsupport_subset {f f' ψ : ℂ → ℂ} (hψV : tsupport ψ ⊆ 𝕌)
    (hff' : ∀ z ∈ 𝕌, f z = f' z) (z : ℂ) : f z * ψ z = f' z * ψ z := by
  by_cases hz : z ∈ 𝕌
  · rw [hff' z hz]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hz (hψV h), mul_zero, mul_zero]

private theorem dbar_del_props {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ)
    (hψV : tsupport ψ ⊆ 𝕌) :
    (Continuous (Complex.dbar ψ) ∧ HasCompactSupport (Complex.dbar ψ) ∧
        tsupport (Complex.dbar ψ) ⊆ 𝕌) ∧
    (Continuous (del ψ) ∧ HasCompactSupport (del ψ) ∧ tsupport (del ψ) ⊆ 𝕌) := by
  have hzero : ∀ z, z ∉ tsupport ψ → fderiv ℝ ψ z = 0 := fun z hz =>
    fderiv_of_notMem_tsupport ℝ hz
  have hd : ∀ v : ℂ, Continuous fun z => fderiv ℝ ψ z v := fun v =>
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine ⟨⟨Complex.dbar_continuous hψ, Complex.dbar_hasCompactSupport hψs, ?_⟩,
    ⟨?_, ?_, ?_⟩⟩
  · refine (closure_minimal (fun z hz => ?_) (isClosed_tsupport _)).trans hψV
    by_contra h
    exact hz (Complex.dbar_eq_zero_of_notMem_tsupport h)
  · exact ((hd 1).sub (continuous_const.mul (hd I))).div_const _
  · exact HasCompactSupport.intro hψs fun z hz => del_eq_zero_of_fderiv_eq_zero (hzero z hz)
  · refine (closure_minimal (fun z hz => ?_) (isClosed_tsupport _)).trans hψV
    by_contra h
    exact hz (del_eq_zero_of_fderiv_eq_zero (hzero z h))

end TestFunctions

section ByParts

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]

private theorem hasFDerivAt_Eg_mul_conj (g k : CuspForm Γ 2) {z : ℂ} (hz : 0 < z.im) :
    HasFDerivAt (fun w => Eg Γ g w * conj (kC Γ k w))
      (Eg Γ g z • ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (deriv (kC Γ k) z • (1 : ℂ →L[ℝ] ℂ))) +
        conj (kC Γ k z) • (kC Γ g z • (1 : ℂ →L[ℝ] ℂ))) z := by
  have h1 : HasFDerivAt (Eg Γ g) (kC Γ g z • (1 : ℂ →L[ℝ] ℂ)) z :=
    (hasDerivAt_Eg Γ g hz).complexToReal_fderiv
  have h2 : HasFDerivAt (kC Γ k) (deriv (kC Γ k) z • (1 : ℂ →L[ℝ] ℂ)) z :=
    (hasDerivAt_kC Γ k hz).complexToReal_fderiv
  have h3 : HasFDerivAt (fun w => conj (kC Γ k w))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (deriv (kC Γ k) z • (1 : ℂ →L[ℝ] ℂ))) z :=
    (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).hasFDerivAt.comp z h2
  exact h1.mul h3

private theorem fderiv_Eg_mul_conj_apply (g k : CuspForm Γ 2) {z : ℂ} (hz : 0 < z.im) (v : ℂ) :
    fderiv ℝ (fun w => Eg Γ g w * conj (kC Γ k w)) z v =
      Eg Γ g z * conj (deriv (kC Γ k) z * v) + conj (kC Γ k z) * (kC Γ g z * v) := by
  rw [(hasFDerivAt_Eg_mul_conj Γ g k hz).fderiv]
  simp [smul_eq_mul]

private theorem integral_Eg_mul_conj_mul_del (g k : CuspForm Γ 2) (ψ : ℂ → ℂ)
    (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ 𝕌) :
    ∫ z, Eg Γ g z * conj (kC Γ k z) * del ψ z =
      -∫ z, kC Γ g z * conj (kC Γ k z) * ψ z := by
  set G : ℂ → ℂ := fun w => Eg Γ g w * conj (kC Γ k w) with hG
  have hEc : ContinuousOn (Eg Γ g) 𝕌 := (differentiableOn_Eg Γ g).continuousOn
  have hkc : ContinuousOn (kC Γ k) 𝕌 := (differentiableOn_kC Γ k).continuousOn
  have hgc : ContinuousOn (kC Γ g) 𝕌 := (differentiableOn_kC Γ g).continuousOn
  have hGc : ContinuousOn G 𝕌 := hEc.mul (Complex.continuous_conj.comp_continuousOn hkc)
  have hψd : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  have hdψ : ∀ v : ℂ, Continuous fun z => fderiv ℝ ψ z v := fun v =>
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdψ_supp : ∀ v : ℂ, HasCompactSupport fun z => fderiv ℝ ψ z v := fun v =>
    hψs.fderiv_apply ℝ v
  have hdψ_tsupp : ∀ v : ℂ, tsupport (fun z => fderiv ℝ ψ z v) ⊆ 𝕌 := fun v =>
    (tsupport_fderiv_apply_subset ℝ v).trans hψV
  set D : ℂ → ℂ → ℂ := fun v w =>
    Eg Γ g w * conj (deriv (kC Γ k) w * v) + conj (kC Γ k w) * (kC Γ g w * v) with hD
  have hDc : ∀ v, ContinuousOn (D v) 𝕌 := fun v =>
    (hEc.mul (Complex.continuous_conj.comp_continuousOn
      ((continuousOn_deriv_kC Γ k).mul continuousOn_const))).add
      ((Complex.continuous_conj.comp_continuousOn hkc).mul (hgc.mul continuousOn_const))
  have hDeq : ∀ v, ∀ w ∈ 𝕌, fderiv ℝ G w v = D v w := fun v w hw =>
    fderiv_Eg_mul_conj_apply Γ g k hw v
  have hibp : ∀ v : ℂ, ∫ z, G z * fderiv ℝ ψ z v = -∫ z, D v z * ψ z := by
    intro v
    have hfg : (fun z => fderiv ℝ G z v * ψ z) = fun z => D v z * ψ z :=
      funext fun z => mul_eq_of_tsupport_subset hψV (hDeq v) z
    rw [← hfg]
    apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    · rw [hfg]
      exact Complex.integrable_mul_of_tsupport_subset isOpen_upperHalfPlaneSet (hDc v)
        hψ.continuous hψs hψV
    · exact Complex.integrable_mul_of_tsupport_subset isOpen_upperHalfPlaneSet hGc (hdψ v)
        (hdψ_supp v) (hdψ_tsupp v)
    · exact Complex.integrable_mul_of_tsupport_subset isOpen_upperHalfPlaneSet hGc
        hψ.continuous hψs hψV
    · intro x hx
      exact (hasFDerivAt_Eg_mul_conj Γ g k (hψV hx)).differentiableAt
    · intro x _
      exact hψd x
  have hI1 : Integrable fun z => G z * fderiv ℝ ψ z 1 :=
    Complex.integrable_mul_of_tsupport_subset isOpen_upperHalfPlaneSet hGc (hdψ 1)
      (hdψ_supp 1) (hdψ_tsupp 1)
  have hI2 : Integrable fun z => G z * fderiv ℝ ψ z I :=
    Complex.integrable_mul_of_tsupport_subset isOpen_upperHalfPlaneSet hGc (hdψ I)
      (hdψ_supp I) (hdψ_tsupp I)
  have hJ1 : Integrable fun z => D 1 z * ψ z :=
    Complex.integrable_mul_of_tsupport_subset isOpen_upperHalfPlaneSet (hDc 1)
      hψ.continuous hψs hψV
  have hJ2 : Integrable fun z => D I z * ψ z :=
    Complex.integrable_mul_of_tsupport_subset isOpen_upperHalfPlaneSet (hDc I)
      hψ.continuous hψs hψV
  have hpt : ∀ z, -(1 / 2 : ℂ) * (D 1 z * ψ z) + I / 2 * (D I z * ψ z) =
      -(kC Γ g z * conj (kC Γ k z) * ψ z) := by
    intro z
    simp only [hD, map_mul, Complex.conj_I, mul_one, map_one]
    linear_combination (1 / 2 : ℂ) * ψ z *
      (conj (kC Γ k z) * kC Γ g z - Eg Γ g z * conj (deriv (kC Γ k) z)) * Complex.I_sq
  calc ∫ z, G z * del ψ z
      = ∫ z, ((1 / 2 : ℂ) * (G z * fderiv ℝ ψ z 1) -
          I / 2 * (G z * fderiv ℝ ψ z I)) := by
        congr 1
        funext z
        simp only [del]
        ring
    _ = (1 / 2 : ℂ) * (∫ z, G z * fderiv ℝ ψ z 1) -
          I / 2 * (∫ z, G z * fderiv ℝ ψ z I) := by
        rw [integral_sub (hI1.const_mul _) (hI2.const_mul _), integral_const_mul,
          integral_const_mul]
    _ = ∫ z, (-(1 / 2 : ℂ) * (D 1 z * ψ z) + I / 2 * (D I z * ψ z)) := by
        rw [hibp 1, hibp I, integral_add (hJ1.const_mul _) (hJ2.const_mul _),
          integral_const_mul, integral_const_mul]
        ring
    _ = ∫ z, -(kC Γ g z * conj (kC Γ k z) * ψ z) := by
        congr 1
        funext z
        exact hpt z
    _ = -∫ z, kC Γ g z * conj (kC Γ k z) * ψ z := integral_neg _

end ByParts

private theorem pointwise_identity {E Φ w kz kr ki Φx Φy hx hy : ℂ} (hΦ : Φ ≠ 0)
    (hk : kz = kr + ki * I) (hkc : conj kz = kr - ki * I)
    (hΦx : Φx = Φ * (w - 2 * π * I * kr)) (hΦy : Φy = Φ * (I * w + 2 * π * I * ki)) :
    E * w * ((hx + I * hy) / 2) =
      I / 2 * (E / Φ * (Φx * hy - Φy * hx)) + π * I * (E * kz * ((hx + I * hy) / 2)) -
        π * I * (E * conj kz * ((hx - I * hy) / 2)) := by
  rw [hkc, hk, hΦx, hΦy]
  have h1 : E / Φ * (Φ * (w - 2 * π * I * kr) * hy - Φ * (I * w + 2 * π * I * ki) * hx) =
      E * ((w - 2 * π * I * kr) * hy - (I * w + 2 * π * I * ki) * hx) := by
    field_simp
  rw [h1]
  linear_combination (E * hx * w / 2) * Complex.I_sq

section Main

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]

private theorem fderiv_hT_eq_zero_of_notMem {T : ℝ} {z : ℂ} (hz : z ∉ 𝕌) :
    fderiv ℝ (hT Γ T) z = 0 :=
  fderiv_of_notMem_tsupport ℝ fun h => hz ((hT_props Γ T).2.2 h)

theorem petersson_smul (k g : CuspForm Γ 2) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (τ : ℍ) :
    UpperHalfPlane.petersson 2 k g (γ • τ) = UpperHalfPlane.petersson 2 k g τ := by
  have hmem : (γ : GL (Fin 2) ℝ) ∈ ((Γ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) :=
    ⟨γ, hγ, rfl⟩
  rw [← UpperHalfPlane.petersson_slash_SL 2 k g γ τ, ModularForm.SL_slash, ModularForm.SL_slash,
    SlashInvariantForm.slash_action_eqn k _ hmem, SlashInvariantForm.slash_action_eqn g _ hmem]

private theorem petersson_pointwise (k g : CuspForm Γ 2) (T : ℝ) (z : ℂ) :
    kC Γ g z * conj (kC Γ k z) * hT Γ T z =
      UpperHalfPlane.petersson 2 k g (ofComplex z) *
        (((z.im ^ 2)⁻¹ * ModularCurve.smoothedFundamental Γ T z : ℝ) : ℂ) := by
  by_cases hz : 0 < z.im
  · have him : (ofComplex z).im = z.im := by rw [ofComplex_apply_of_im_pos hz]; rfl
    have hz0 : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz.ne'
    simp only [UpperHalfPlane.petersson, kC, hT, him, zpow_ofNat]
    push_cast
    field_simp
  · have hz' : z ∉ 𝕌 := hz
    rw [hT_eq_zero_of_notMem Γ hz', smoothedFundamental_eq_zero_of_notMem Γ hz']
    simp

private theorem height_identity (F : ℍ → ℂ) (k : CuspForm Γ 2)
    (hF : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ))
    (hfin : ∀ τ : ℍ, ∃ m : ℤ,
      meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) = (m : WithTop ℤ))
    (g : CuspForm Γ 2) (T : ℝ) (Φ : ℂ → ℂ)
    (hae : ∀ᵐ z : ℂ, 0 < z.im → Φ z ≠ 0 ∧ DifferentiableAt ℝ Φ z ∧
        fderiv ℝ Φ z 1 = Φ z *
          (deriv (fun w : ℂ => F (ofComplex w)) z / F (ofComplex z) -
            2 * Real.pi * Complex.I * ((k (ofComplex z)).re : ℂ)) ∧
        fderiv ℝ Φ z Complex.I = Φ z *
          (Complex.I * (deriv (fun w : ℂ => F (ofComplex w)) z / F (ofComplex z)) +
            2 * Real.pi * Complex.I * ((k (ofComplex z)).im : ℂ)))
    (hWint : Integrable fun z : ℂ => Eg Γ g z / Φ z *
        (fderiv ℝ Φ z 1 * fderiv ℝ (hT Γ T) z Complex.I -
          fderiv ℝ Φ z Complex.I * fderiv ℝ (hT Γ T) z 1)) :
    Complex.I / Real.pi * (∫ z : ℂ, Eg Γ g z / Φ z *
        (fderiv ℝ Φ z 1 * fderiv ℝ (hT Γ T) z Complex.I -
          fderiv ℝ Φ z Complex.I * fderiv ℝ (hT Γ T) z 1)) +
      2 * ∑ᶠ a : ℂ, (((meromorphicOrderAt (fun w : ℂ => F (ofComplex w))
          ((ofComplex a : ℍ) : ℂ)).untop₀ : ℤ) : ℂ) * Eg Γ g a * hT Γ T a =
    -2 * I * ∫ z : ℂ, UpperHalfPlane.petersson 2 k g (ofComplex z) *
      (((z.im ^ 2)⁻¹ * ModularCurve.smoothedFundamental Γ T z : ℝ) : ℂ) := by
  obtain ⟨hh2, hhs, hhU⟩ := hT_props Γ T
  have hh1 : ContDiff ℝ 1 (hT Γ T) := hh2.of_le (by norm_num)
  have hU : IsOpen 𝕌 := isOpen_upperHalfPlaneSet
  have hX1 := Complex.integral_mul_logDeriv_mul_dbar_eq_neg_pi_mul_finsum 𝕌 hU
    (fun z => F (ofComplex z)) (fun z hz => hF ⟨z, hz⟩)
    (fun z hz => by
      obtain ⟨m, hm⟩ := hfin ⟨z, hz⟩
      intro htop
      exact WithTop.coe_ne_top (hm.symm.trans htop))
    (Eg Γ g) (differentiableOn_Eg Γ g) (hT Γ T) hh1 hhs hhU
  beta_reduce at hX1
  have hfs : ∑ᶠ a : ℂ, (((meromorphicOrderAt (fun w : ℂ => F (ofComplex w)) a).untop₀ : ℤ) : ℂ) *
        Eg Γ g a * hT Γ T a =
      ∑ᶠ a : ℂ, (((meromorphicOrderAt (fun w : ℂ => F (ofComplex w))
          ((ofComplex a : ℍ) : ℂ)).untop₀ : ℤ) : ℂ) * Eg Γ g a * hT Γ T a := by
    refine finsum_congr fun a => ?_
    by_cases ha : 0 < a.im
    · rw [ofComplex_apply_of_im_pos ha]
    · rw [hT_eq_zero_of_notMem Γ (show a ∉ 𝕌 from ha), mul_zero, mul_zero]
  obtain ⟨⟨hdbar_c, hdbar_supp, hdbar_tsupp⟩, ⟨hdel_c, hdel_supp, hdel_tsupp⟩⟩ :=
    dbar_del_props hh1 hhs hhU
  have hX1d : ∫ z, Eg Γ g z * (deriv (fun w : ℂ => F (ofComplex w)) z / F (ofComplex z)) *
      Complex.dbar (hT Γ T) z = -π * ∑ᶠ a : ℂ,
        (((meromorphicOrderAt (fun w : ℂ => F (ofComplex w)) a).untop₀ : ℤ) : ℂ) *
          Eg Γ g a * hT Γ T a := hX1
  have hEc : ContinuousOn (Eg Γ g) 𝕌 := (differentiableOn_Eg Γ g).continuousOn
  have hkc : ContinuousOn (kC Γ k) 𝕌 := (differentiableOn_kC Γ k).continuousOn
  have hgc : ContinuousOn (kC Γ g) 𝕌 := (differentiableOn_kC Γ g).continuousOn
  have hae' : ∀ᵐ z : ℂ,
      Eg Γ g z * (deriv (fun w : ℂ => F (ofComplex w)) z / F (ofComplex z)) *
          Complex.dbar (hT Γ T) z =
        I / 2 * (Eg Γ g z / Φ z *
          (fderiv ℝ Φ z 1 * fderiv ℝ (hT Γ T) z Complex.I -
            fderiv ℝ Φ z Complex.I * fderiv ℝ (hT Γ T) z 1)) +
        π * I * (Eg Γ g z * kC Γ k z * Complex.dbar (hT Γ T) z) -
        π * I * (Eg Γ g z * conj (kC Γ k z) * del (hT Γ T) z) := by
    filter_upwards [hae] with z hz
    by_cases him : 0 < z.im
    · obtain ⟨hΦ0, -, hx, hy⟩ := hz him
      have hkc' : conj (kC Γ k z) = ((kC Γ k z).re : ℂ) - ((kC Γ k z).im : ℂ) * I := by
        apply Complex.ext <;> simp
      simp only [Complex.dbar_apply, del]
      exact pointwise_identity hΦ0 (Complex.re_add_im _).symm hkc' hx hy
    · have h0 : fderiv ℝ (hT Γ T) z = 0 := fderiv_hT_eq_zero_of_notMem him
      simp [Complex.dbar, del, h0]
  have hT1 : Integrable fun z => I / 2 * (Eg Γ g z / Φ z *
      (fderiv ℝ Φ z 1 * fderiv ℝ (hT Γ T) z Complex.I -
        fderiv ℝ Φ z Complex.I * fderiv ℝ (hT Γ T) z 1)) := hWint.const_mul _
  have hT2 : Integrable fun z => π * I * (Eg Γ g z * kC Γ k z * Complex.dbar (hT Γ T) z) :=
    (Complex.integrable_mul_of_tsupport_subset hU (hEc.mul hkc) hdbar_c hdbar_supp
      hdbar_tsupp).const_mul _
  have hT3 : Integrable fun z => π * I * (Eg Γ g z * conj (kC Γ k z) * del (hT Γ T) z) :=
    (Complex.integrable_mul_of_tsupport_subset hU
      (hEc.mul (Complex.continuous_conj.comp_continuousOn hkc)) hdel_c hdel_supp
      hdel_tsupp).const_mul _
  have hint_eq : ∫ z, Eg Γ g z * (deriv (fun w : ℂ => F (ofComplex w)) z / F (ofComplex z)) *
        Complex.dbar (hT Γ T) z =
      I / 2 * (∫ z, Eg Γ g z / Φ z *
          (fderiv ℝ Φ z 1 * fderiv ℝ (hT Γ T) z Complex.I -
            fderiv ℝ Φ z Complex.I * fderiv ℝ (hT Γ T) z 1)) +
        π * I * (∫ z, Eg Γ g z * kC Γ k z * Complex.dbar (hT Γ T) z) -
        π * I * (∫ z, Eg Γ g z * conj (kC Γ k z) * del (hT Γ T) z) := by
    have h12 : Integrable fun z => I / 2 * (Eg Γ g z / Φ z *
        (fderiv ℝ Φ z 1 * fderiv ℝ (hT Γ T) z Complex.I -
          fderiv ℝ Φ z Complex.I * fderiv ℝ (hT Γ T) z 1)) +
        π * I * (Eg Γ g z * kC Γ k z * Complex.dbar (hT Γ T) z) := hT1.add hT2
    rw [integral_congr_ae hae', integral_sub h12 hT3, integral_add hT1 hT2,
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hZ : ∫ z, Eg Γ g z * kC Γ k z * Complex.dbar (hT Γ T) z = 0 :=
    Complex.integral_mul_dbar_eq_zero_of_differentiableOn 𝕌 hU
      (fun z => Eg Γ g z * kC Γ k z)
      ((differentiableOn_Eg Γ g).mul (differentiableOn_kC Γ k)) (hT Γ T) hh1 hhs hhU
  have hIBP : ∫ z, Eg Γ g z * conj (kC Γ k z) * del (hT Γ T) z =
      -∫ z, kC Γ g z * conj (kC Γ k z) * hT Γ T z :=
    integral_Eg_mul_conj_mul_del Γ g k (hT Γ T) hh1 hhs hhU
  have hpet : ∫ z, kC Γ g z * conj (kC Γ k z) * hT Γ T z =
      ∫ z : ℂ, UpperHalfPlane.petersson 2 k g (ofComplex z) *
        (((z.im ^ 2)⁻¹ * ModularCurve.smoothedFundamental Γ T z : ℝ) : ℂ) :=
    integral_congr_ae (Eventually.of_forall fun z => petersson_pointwise k g T z)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [hZ, hIBP, hpet] at hint_eq
  have hX1' : (2 : ℂ) * ∑ᶠ a : ℂ,
      (((meromorphicOrderAt (fun w : ℂ => F (ofComplex w)) a).untop₀ : ℤ) : ℂ) *
        Eg Γ g a * hT Γ T a =
      -(2 / π) * ∫ z, Eg Γ g z * (deriv (fun w : ℂ => F (ofComplex w)) z / F (ofComplex z)) *
        Complex.dbar (hT Γ T) z := by
    rw [hX1d]; field_simp
  have hint' : (2 / π : ℂ) * ∫ z, Eg Γ g z *
        (deriv (fun w : ℂ => F (ofComplex w)) z / F (ofComplex z)) *
          Complex.dbar (hT Γ T) z =
      I / π * (∫ z, Eg Γ g z / Φ z *
          (fderiv ℝ Φ z 1 * fderiv ℝ (hT Γ T) z Complex.I -
            fderiv ℝ Φ z Complex.I * fderiv ℝ (hT Γ T) z 1)) +
        2 * I * ∫ z : ℂ, UpperHalfPlane.petersson 2 k g (ofComplex z) *
          (((z.im ^ 2)⁻¹ * ModularCurve.smoothedFundamental Γ T z : ℝ) : ℂ) := by
    rw [hint_eq]; field_simp; ring
  rw [← hfs]
  linear_combination hX1' - hint'

private theorem main (hneg : (-1 : SL(2, ℤ)) ∈ Γ) (F : ℍ → ℂ) (k : CuspForm Γ 2)
    (hF : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ))
    (hχ : ∀ (γ : Γ) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) =
      Complex.exp (2 * Real.pi * Complex.I * ((ModularCurve.periodOf Γ γ k).re : ℂ)) * F τ)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L))
    (S : Finset ℍ) (n : ℍ → ℤ)
    (hn : ∀ s ∈ S, meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (s : ℂ) = (n s : WithTop ℤ))
    (hinj : ∀ s ∈ S, ∀ t ∈ S, (∃ γ : Γ, (γ : SL(2, ℤ)) • s = t) → s = t)
    (hcov : ∀ τ : ℍ, meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) ≠ 0 →
      ∃ s ∈ S, ∃ γ : Γ, (γ : SL(2, ℤ)) • s = τ) :
    ∃ Λ ∈ ModularCurve.periodLatticeOf Γ,
      ∀ g : CuspForm Γ 2,
        (∑ s ∈ S, (2 * (n s : ℂ) / (Nat.card (MulAction.stabilizer Γ s) : ℂ)) *
              ModularCurve.periodAlongOf Γ UpperHalfPlane.I s g) +
          Complex.I * (∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ,
            UpperHalfPlane.petersson 2 k g τ) +
          Λ g = 0 := by
  classical
  have hfin := ModularCurve.exists_meromorphicOrderAt_eq_coe_of_tendsto_atImInfty F hF hcusp
  let nn : ℍ → ℤ := fun τ => (meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ)).untop₀
  have hnn_eq : ∀ τ : ℍ,
      meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) = (nn τ : WithTop ℤ) := by
    intro τ; obtain ⟨m, hm⟩ := hfin τ; simp [nn, hm]
  have hnnS : ∀ s ∈ S, nn s = n s := by
    intro s hs
    have := (hnn_eq s).symm.trans (hn s hs)
    exact_mod_cast this
  obtain ⟨hordinv, hdvd⟩ :=
    ModularCurve.meromorphicOrderAt_smul_eq_and_card_stabilizer_dvd_of_multiplier_eq_exp_periodOf
      Γ hneg F k hF hχ
  have hnninv : ∀ (γ : Γ) (τ : ℍ), nn ((γ : SL(2, ℤ)) • τ) = nn τ := by
    intro γ τ; simp only [nn, hordinv γ τ]
  have hnncov : ∀ τ : ℍ, nn τ ≠ 0 → ∃ s ∈ S, ∃ γ : Γ, (γ : SL(2, ℤ)) • s = τ := by
    intro τ hτ
    refine hcov τ fun h0 => hτ ?_
    simp [nn, h0]
  have hnndvd : ∀ s ∈ S, (Nat.card (MulAction.stabilizer Γ s) : ℤ) ∣ 2 * nn s :=
    fun s _ => hdvd s (nn s) (hnn_eq s)
  have hdeg := ModularCurve.sum_meromorphicOrderAt_div_card_stabilizer_eq_zero_of_multiplier_eq_exp_periodOf
    Γ hneg F k hF hχ hcusp S nn (fun s _ => hnn_eq s) hinj hcov
  obtain ⟨Φ, hloc, hinv, hcuspΦ, hdecay, hae⟩ :=
    ModularCurve.exists_invariant_untwist_of_multiplier_eq_exp_periodOf Γ F k hF hχ hcusp
  obtain ⟨hWint, Λ, hΛ, hlim⟩ :=
    ModularCurve.exists_mem_periodLatticeOf_tendsto_windingPairing_smoothedFundamental
      Γ hneg Φ S nn hloc hinv hcuspΦ hdecay hnninv hnncov hinj hnndvd hdeg
      (hT Γ) (fun T z => rfl) (Eg Γ) (fun g z => rfl)
  refine ⟨Λ, hΛ, fun g => ?_⟩
  have hX2 := FLT.Gamma0FundamentalSet.tendsto_integral_mul_smoothedFundamental
    (Γ := Γ) hneg (UpperHalfPlane.petersson 2 k g)
    (fun γ hγ τ => petersson_smul k g hγ τ)
    (UpperHalfPlane.petersson_continuous 2 (CuspFormClass.holo k).continuous
      (CuspFormClass.holo g).continuous).aestronglyMeasurable
    (integrableOn_petersson k g)
  have hid : ∀ T : ℝ,
      Complex.I / Real.pi * (∫ z : ℂ, Eg Γ g z / Φ z *
          (fderiv ℝ Φ z 1 * fderiv ℝ (hT Γ T) z Complex.I -
            fderiv ℝ Φ z Complex.I * fderiv ℝ (hT Γ T) z 1)) +
        2 * ∑ᶠ a : ℂ, ((nn (ofComplex a) : ℤ) : ℂ) * Eg Γ g a * hT Γ T a =
      -2 * I * ∫ z : ℂ, UpperHalfPlane.petersson 2 k g (ofComplex z) *
        (((z.im ^ 2)⁻¹ * ModularCurve.smoothedFundamental Γ T z : ℝ) : ℂ) := by
    intro T
    exact height_identity F k hF hfin g T Φ hae (hWint T g)
  have hlim1 : Tendsto (fun T : ℝ =>
      Complex.I / Real.pi * (∫ z : ℂ, Eg Γ g z / Φ z *
          (fderiv ℝ Φ z 1 * fderiv ℝ (hT Γ T) z Complex.I -
            fderiv ℝ Φ z Complex.I * fderiv ℝ (hT Γ T) z 1)) +
        2 * ∑ᶠ a : ℂ, ((nn (ofComplex a) : ℤ) : ℂ) * Eg Γ g a * hT Γ T a) atTop
      (𝓝 (-2 * I * ((1 / 2 : ℂ) * ∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ,
        UpperHalfPlane.petersson 2 k g τ))) := by
    refine (hX2.const_mul (-2 * I)).congr fun T => (hid T).symm
  have heq := tendsto_nhds_unique (hlim g) hlim1
  have hsum : ∑ s ∈ S, 2 * (nn s : ℂ) / (Nat.card (MulAction.stabilizer Γ s) : ℂ) *
        ModularCurve.periodAlongOf Γ UpperHalfPlane.I s g =
      ∑ s ∈ S, 2 * (n s : ℂ) / (Nat.card (MulAction.stabilizer Γ s) : ℂ) *
        ModularCurve.periodAlongOf Γ UpperHalfPlane.I s g :=
    Finset.sum_congr rfl fun s hs => by rw [hnnS s hs]
  rw [hsum] at heq
  linear_combination heq

end Main

end SmoothedReciprocityOf
end ModularCurve

open UpperHalfPlane MeasureTheory
open scoped MatrixGroups Topology

theorem ModularCurve.exists_mem_periodLatticeOf_sum_periodAlongOf_add_petersson_eq_of_multiplier_eq_exp
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hneg : (-1 : SL(2, ℤ)) ∈ Γ)
    (F : ℍ → ℂ) (k : CuspForm (Γ) 2)
    (hF : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ))
    (hχ : ∀ (γ : Γ) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) =
      Complex.exp (2 * Real.pi * Complex.I * ((ModularCurve.periodOf Γ γ k).re : ℂ)) * F τ)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L))
    (S : Finset ℍ) (n : ℍ → ℤ)
    (hn : ∀ s ∈ S, meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (s : ℂ) = (n s : WithTop ℤ))
    (hinj : ∀ s ∈ S, ∀ t ∈ S,
      (∃ γ : Γ, (γ : SL(2, ℤ)) • s = t) → s = t)
    (hcov : ∀ τ : ℍ, meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) ≠ 0 →
      ∃ s ∈ S, ∃ γ : Γ, (γ : SL(2, ℤ)) • s = τ) :
    ∃ Λ ∈ ModularCurve.periodLatticeOf Γ,
      ∀ g : CuspForm (Γ) 2,
        (∑ s ∈ S, (2 * (n s : ℂ) /
            (Nat.card (MulAction.stabilizer (Γ) s) : ℂ)) *
              ModularCurve.periodAlongOf Γ UpperHalfPlane.I s g) +
          Complex.I * (∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet
            (Γ), UpperHalfPlane.petersson 2 k g τ) +
          Λ g = 0 :=
  ModularCurve.SmoothedReciprocityOf.main hneg F k hF hχ hcusp S n hn hinj hcov

end

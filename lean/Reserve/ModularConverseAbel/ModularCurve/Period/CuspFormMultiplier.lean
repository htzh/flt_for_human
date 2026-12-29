/-
  The multiplier of a meromorphic function satisfying the elliptic order condition is
  the exponential of the real period of a weight-two cusp form.

  Let `Γ ≤ SL(2, ℤ)` have finite index, contain `-1`, and be a congruence subgroup.  Let
  `F : ℍ → ℂ` be meromorphic with a unitary multiplier `χ : Γ → ℂ`, nonzero limits at
  every cusp, and prescribed orders: `meromorphicOrderAt (F ∘ ofComplex) τ = n` with
  `2 n = card (stabilizer Γ τ) · c.sum (…)` for a finitely supported integer divisor `c`.
  Then there is `k ∈ S₂(Γ)` with `χ γ = exp (2πi Re (periodOf Γ γ k))` for all `γ`.

  The proof splits into the two kinds of elements whose matrix trace squares to `≤ 4`:
  for an elliptic `γ` (trace squared `< 4`) a fixed point `τ₀ ∈ ℍ` makes `F` locally
  `(z - τ₀)^n · g(z)` with `g(τ₀) ≠ 0`; comparing the multiplier through the Möbius
  action at `τ₀` gives `χ γ = (denom γ τ₀ · denom γ τ₀)^(-n)`, and the order condition
  together with the finite order of `denom γ τ₀` in the stabiliser makes this `1`.  For
  a parabolic `γ` (trace squared `4`), the classification
  `ModularGroup.exists_eq_conj_T_zpow_of_trace_sq_eq_four` transports `γ` to a power of a
  translate `T ^ n`, where the two cusp limits of `F` force `χ γ = 1`.  Thus `χ` is trivial
  on all trace-squared-`≤ 4` elements, and
  `exists_addMonoidHom_exp_eq_of_norm_eq_one_of_trace_sq_le_four_of_finiteIndex`
  writes `χ = exp (2πi φ)` with `φ` a parabolic hom; then
  `exists_cuspForm_re_period_eq` realizes `φ` as the real periods of a cusp form `k`.

  Ported from
  `P2M/Sol/S_ModularCurve_exists_cuspForm_multiplier_eq_exp_periodOf_of_norm_eq_one.lean`
  (pinned `aa2d8b3`, 604 lines); the statement is the `Theorems/` wrapper's.  The pin's
  duplicated preamble is not transcribed: the Möbius and stabiliser engine comes from
  `ModularForms/Analytic/PointStabilizer.lean`, the parabolic classification from
  `ModularForms/ModularGroup.lean`, the character factorization from
  `ModularCurve/Period/ParabolicCharExpansion.lean`, and the cusp-form realization from
  `ModularForms/EichlerShimura/PeterssonPeriodPairing.lean`.  The general multiplier helpers
  `exists_apply_ne_zero`, `multiplier_one`, `multiplier_mul` and
  `multiplier_eq_one_of_trace_sq` are public and shared; the remaining helpers are `private`,
  so the checker diffs only the headline and those helpers.

  **Wiring.**

  spec-pin: Theorems/Thm_ModularCurve_exists_cuspForm_multiplier_eq_exp_periodOf_of_norm_eq_one.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_cuspForm_multiplier_eq_exp_periodOf_of_norm_eq_one.lean
-/
module

public import Reserve.ModularConverseAbel.ModularCurve.Period.ParabolicCharExpansion
public import FLTForHuman.ModularCurve.Period.ParabolicHoms
public import Reserve.ModularConverseAbel.ModularCurve.Period.RealParabolicRank
public import FLTForHuman.ModularForms.Analytic.PointStabilizer
public import Reserve.HeckeRefactor.PeterssonPeriodPairing
public import Mathlib.Analysis.Meromorphic.Order

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open scoped MatrixGroups Topology
open UpperHalfPlane Filter

namespace ModularCurve
namespace KbMultiplierExpOf

open ModularCurve.Period
open UpperHalfPlane.StabilizerDvdTwoMulOrder

private theorem det_entries (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have := γ.det_coe
  rwa [Matrix.det_fin_two] at this

section Multiplier

variable {Γ : Subgroup SL(2, ℤ)} {F : ℍ → ℂ} {χ : Γ → ℂ}

theorem exists_apply_ne_zero
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L)) :
    ∃ τ : ℍ, F τ ≠ 0 := by
  obtain ⟨L, hL, hlim⟩ := hcusp 1
  obtain ⟨τ, hτ⟩ := (hlim.eventually_ne hL).exists
  exact ⟨τ, by simpa only [one_smul] using hτ⟩

theorem multiplier_one
    (hχ : ∀ (γ : Γ) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) = χ γ * F τ)
    {τ₀ : ℍ} (h0 : F τ₀ ≠ 0) : χ 1 = 1 := by
  have h := hχ 1 τ₀
  rw [OneMemClass.coe_one, one_smul] at h
  exact (mul_right_cancel₀ h0 ((one_mul _).trans h)).symm

theorem multiplier_mul
    (hχ : ∀ (γ : Γ) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) = χ γ * F τ)
    {τ₀ : ℍ} (h0 : F τ₀ ≠ 0) (γ δ : Γ) : χ (γ * δ) = χ γ * χ δ := by
  have h1 := hχ (γ * δ) τ₀
  have h2 : F (((γ * δ : Γ) : SL(2, ℤ)) • τ₀) = χ γ * (χ δ * F τ₀) := by
    rw [show ((γ * δ : Γ) : SL(2, ℤ)) • τ₀ = (γ : SL(2, ℤ)) • ((δ : SL(2, ℤ)) • τ₀) by
      rw [← mul_smul]; rfl, hχ, hχ]
  exact mul_right_cancel₀ h0 ((h1.symm.trans h2).trans (mul_assoc _ _ _).symm)

private theorem conj_T_zpow_smul (δ ε : SL(2, ℤ)) (n : ℤ) (hε : ε = 1 ∨ ε = -1) (w : ℍ) :
    (ε * (δ * ModularGroup.T ^ n * δ⁻¹)) • ((δ : SL(2, ℤ)) • w)
      = δ • (((n : ℤ) : ℝ) +ᵥ w) := by
  have hcentral : (ε * (δ * ModularGroup.T ^ n * δ⁻¹)) • ((δ : SL(2, ℤ)) • w)
      = (δ * ModularGroup.T ^ n * δ⁻¹) • ((δ : SL(2, ℤ)) • w) := by
    rcases hε with hε | hε
    · rw [hε, one_mul]
    · rw [hε, neg_one_mul]
      exact ModularGroup.SL_neg_smul _ _
  rw [hcentral, ← mul_smul, ← UpperHalfPlane.modular_T_zpow_smul, ← mul_smul]
  congr 1
  group

theorem multiplier_eq_one_of_trace_sq
    (hχ : ∀ (γ : Γ) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) = χ γ * F τ)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L))
    (γ : Γ) (hγ : ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 = 4) : χ γ = 1 := by
  obtain ⟨ε, δ, n, hε, hγeq⟩ :=
    ModularGroup.exists_eq_conj_T_zpow_of_trace_sq_eq_four (γ : SL(2, ℤ)) hγ
  obtain ⟨L, hL0, hlim⟩ := hcusp δ
  have hlim1 : Tendsto (fun w : ℍ => F ((γ : SL(2, ℤ)) • ((δ : SL(2, ℤ)) • w)))
      atImInfty (𝓝 L) := by
    have hfun : (fun w : ℍ => F ((γ : SL(2, ℤ)) • ((δ : SL(2, ℤ)) • w)))
        = (fun w : ℍ => F (δ • w)) ∘ fun w : ℍ => ((n : ℤ) : ℝ) +ᵥ w := by
      funext w
      rw [Function.comp_apply, hγeq, conj_T_zpow_smul δ ε n hε w]
    rw [hfun]
    exact hlim.comp (ModularCurve.PeriodMapParabolicOf.tendsto_vadd_atImInfty ((n : ℤ) : ℝ))
  have hlim2 : Tendsto (fun w : ℍ => F ((γ : SL(2, ℤ)) • ((δ : SL(2, ℤ)) • w)))
      atImInfty (𝓝 (χ γ * L)) := by
    have hfun : (fun w : ℍ => F ((γ : SL(2, ℤ)) • ((δ : SL(2, ℤ)) • w)))
        = fun w : ℍ => χ γ * F (δ • w) := funext fun w => hχ γ _
    rw [hfun]
    exact hlim.const_mul _
  have h : χ γ * L = L := tendsto_nhds_unique hlim2 hlim1
  have h' : (χ γ - 1) * L = 0 := by rw [sub_mul, one_mul, h, sub_self]
  rcases mul_eq_zero.mp h' with h1 | h1
  · exact sub_eq_zero.mp h1
  · exact absurd h1 hL0

end Multiplier

private theorem exists_smul_eq_self_of_trace_sq_lt_four (γ : SL(2, ℤ))
    (h : ((γ : Matrix (Fin 2) (Fin 2) ℤ).trace) ^ 2 < 4) : ∃ τ : ℍ, γ • τ = τ := by
  have hdet := det_entries γ
  rw [Matrix.trace_fin_two] at h
  have hc : γ 1 0 ≠ 0 := by
    intro hc
    rw [hc, mul_zero, sub_zero] at hdet
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with ha | ha
    · rw [ha, one_mul] at hdet
      rw [ha, hdet] at h
      norm_num at h
    · rw [ha, neg_one_mul, neg_eq_iff_eq_neg] at hdet
      rw [ha, hdet] at h
      norm_num at h

  obtain ⟨a, ha⟩ : ∃ a : ℝ, ((γ 0 0 : ℤ) : ℝ) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ((γ 0 1 : ℤ) : ℝ) = b := ⟨_, rfl⟩
  obtain ⟨c, hc'⟩ : ∃ c : ℝ, ((γ 1 0 : ℤ) : ℝ) = c := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, ((γ 1 1 : ℤ) : ℝ) = d := ⟨_, rfl⟩
  have hdetR : a * d - b * c = 1 := by
    rw [← ha, ← hb, ← hc', ← hd]; exact_mod_cast hdet
  have htrR : (a + d) ^ 2 < 4 := by
    rw [← ha, ← hd]; exact_mod_cast h
  have hcR : c ≠ 0 := by
    rw [← hc']; exact_mod_cast hc
  obtain ⟨D, hD⟩ : ∃ D : ℝ, 4 - (a + d) ^ 2 = D := ⟨_, rfl⟩
  have hDpos : 0 < D := by rw [← hD]; linarith
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, (a - d) / (2 * c) = x := ⟨_, rfl⟩
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, Real.sqrt D / (2 * |c|) = y := ⟨_, rfl⟩
  have hypos : 0 < y := by
    rw [← hydef]
    exact div_pos (Real.sqrt_pos.mpr hDpos) (by positivity)
  have hx : 2 * c * x = a - d := by
    rw [← hxdef]; field_simp
  have hy2 : 4 * c ^ 2 * y ^ 2 = 4 - (a + d) ^ 2 := by
    rw [← hydef, div_pow, Real.sq_sqrt hDpos.le, mul_pow, sq_abs, hD]
    field_simp
    ring
  refine ⟨⟨⟨x, y⟩, hypos⟩, ?_⟩
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  simp only [eq_intCast]
  rw [ha, hb, hc', hd]
  have hden : (c : ℂ) * ⟨x, y⟩ + d ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.zero_im] at him
    exact mul_ne_zero hcR hypos.ne' him
  rw [div_eq_iff hden]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero, Complex.add_im, Complex.mul_im]
    have key : 4 * c * (a * x + b - (x * (c * x + d) - y * (c * y))) = 0 := by
      linear_combination (a - d - 2 * c * x) * hx + hy2 - 4 * hdetR
    rcases mul_eq_zero.mp key with h4 | he
    · exact absurd h4 (by positivity)
    · linarith
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.add_re, Complex.mul_re, sub_zero]
    linear_combination (-y) * hx

private theorem multiplier_eq_denom_zpow (F : ℍ → ℂ) (γ₀ : SL(2, ℤ)) (cst : ℂ)
    (hF : ∀ τ : ℍ, F (γ₀ • τ) = cst * F τ) (τ : ℍ) (hfix : γ₀ • τ = τ) (n : ℤ)
    (g : ℂ → ℂ) (hg : AnalyticAt ℂ g τ) (hg0 : g τ ≠ 0)
    (hfg : ∀ᶠ z in 𝓝[≠] (τ : ℂ), F (ofComplex z) = (z - τ) ^ n • g z) :
    cst = (denom (γ₀ : GL (Fin 2) ℝ) τ * denom (γ₀ : GL (Fin 2) ℝ) τ) ^ (-n) := by
  have hdτ : denom (γ₀ : GL (Fin 2) ℝ) τ ≠ 0 := denom_ne_zero _ τ
  have hmoebτ : moeb γ₀ τ = τ := by rw [← coe_smul_eq_moeb, hfix]

  have him : ∀ᶠ z in 𝓝[≠] (τ : ℂ), 0 < z.im :=
    eventually_nhdsWithin_of_eventually_nhds
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ.im_pos)

  have hmt : Tendsto (moeb γ₀) (𝓝[≠] (τ : ℂ)) (𝓝[≠] (τ : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h := (continuousAt_moeb γ₀ τ).tendsto
      rw [hmoebτ] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [him, self_mem_nhdsWithin] with z hz hne
      have hdz : denom (γ₀ : GL (Fin 2) ℝ) z ≠ 0 := denom_ne_zero_of_im _ hz.ne'
      intro (habs : moeb γ₀ z = τ)
      have := moeb_sub γ₀ τ hfix z hdz
      rw [habs, sub_self, eq_comm, div_eq_zero_iff] at this
      rcases this with h | h
      · exact hne (sub_eq_zero.mp h)
      · exact mul_ne_zero hdz hdτ h

  have hkey : ∀ᶠ z in 𝓝[≠] (τ : ℂ),
      cst * g z = (denom (γ₀ : GL (Fin 2) ℝ) z * denom (γ₀ : GL (Fin 2) ℝ) τ) ^ (-n) *
        g (moeb γ₀ z) := by
    filter_upwards [hfg, hmt.eventually hfg, him, self_mem_nhdsWithin] with z hz hmz hzi hne
    have hdz : denom (γ₀ : GL (Fin 2) ℝ) z ≠ 0 := denom_ne_zero_of_im _ hzi.ne'
    have hzτ : (z : ℂ) - τ ≠ 0 := sub_ne_zero.mpr hne

    have hinv : F (ofComplex (moeb γ₀ z)) = cst * F (ofComplex z) := by
      have h1 : ofComplex z = (⟨z, hzi⟩ : ℍ) := by
        ext; exact congrArg _ (ofComplex_apply_of_im_pos hzi)
      have h2 : moeb γ₀ z = ((γ₀ • (⟨z, hzi⟩ : ℍ) : ℍ) : ℂ) := by
        rw [coe_smul_eq_moeb]
      rw [h2, ofComplex_apply, h1]
      exact hF _
    rw [hmz, hz, moeb_sub γ₀ τ hfix z hdz, smul_eq_mul, smul_eq_mul, div_zpow,
      div_mul_eq_mul_div, div_eq_iff (zpow_ne_zero _ (mul_ne_zero hdz hdτ))] at hinv
    rw [zpow_neg, eq_inv_mul_iff_mul_eq₀ (zpow_ne_zero _ (mul_ne_zero hdz hdτ))]
    refine mul_left_cancel₀ (zpow_ne_zero n hzτ) ?_
    rw [hinv]
    ring

  have hlim1 : Tendsto (fun z => cst * g z) (𝓝[≠] (τ : ℂ)) (𝓝 (cst * g τ)) :=
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul cst
  have hlim2 : Tendsto (fun z => (denom (γ₀ : GL (Fin 2) ℝ) z * denom (γ₀ : GL (Fin 2) ℝ) τ)
        ^ (-n) * g (moeb γ₀ z)) (𝓝[≠] (τ : ℂ))
      (𝓝 ((denom (γ₀ : GL (Fin 2) ℝ) τ * denom (γ₀ : GL (Fin 2) ℝ) τ) ^ (-n) * g τ)) := by
    apply Tendsto.mul
    · have hc : ContinuousAt (fun z => (denom (γ₀ : GL (Fin 2) ℝ) z *
          denom (γ₀ : GL (Fin 2) ℝ) τ) ^ (-n)) τ := by
        apply ContinuousAt.zpow₀
        · exact ((continuous_denom _).mul continuous_const).continuousAt
        · exact Or.inl (mul_ne_zero hdτ hdτ)
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    · have hm : Tendsto (moeb γ₀) (𝓝[≠] (τ : ℂ)) (𝓝 (τ : ℂ)) := by
        have h := (continuousAt_moeb γ₀ τ).tendsto
        rw [hmoebτ] at h
        exact h.mono_left nhdsWithin_le_nhds
      exact hg.continuousAt.tendsto.comp hm
  have heq := tendsto_nhds_unique (hlim1.congr' hkey) hlim2
  exact mul_right_cancel₀ hg0 heq

private theorem denom_pow_natCard_eq_one (Γ : Subgroup SL(2, ℤ)) (τ : ℍ)
    (γ : MulAction.stabilizer Γ τ) :
    denom (((γ : Γ) : SL(2, ℤ)) : GL (Fin 2) ℝ) τ ^ Nat.card (MulAction.stabilizer Γ τ) = 1 := by
  rw [← chi_apply, ← map_pow, pow_card_eq_one', map_one]

open Classical in
private theorem multiplier_eq_one_of_trace_sq_lt {Γ : Subgroup SL(2, ℤ)} {F : ℍ → ℂ} {χ : Γ → ℂ}
    (c : ℍ →₀ ℤ)
    (hF : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ))
    (hχ : ∀ (γ : Γ) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) = χ γ * F τ)
    (hord : ∀ τ : ℍ, ∃ n : ℤ,
      meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) = (n : WithTop ℤ) ∧
        2 * n = (Nat.card (MulAction.stabilizer Γ τ) : ℤ) *
          c.sum (fun τ' m => if ∃ γ : Γ, (γ : SL(2, ℤ)) • τ' = τ then m else 0))
    (γ : Γ) (hγ : ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 < 4) : χ γ = 1 := by
  obtain ⟨τ₀, hfix⟩ := exists_smul_eq_self_of_trace_sq_lt_four (γ : SL(2, ℤ)) hγ
  obtain ⟨n, hn, h2n⟩ := hord τ₀
  obtain ⟨g, hg, hg0, hfg⟩ := (meromorphicOrderAt_eq_int_iff (hF τ₀)).mp hn
  have hχγ := multiplier_eq_denom_zpow F (γ : SL(2, ℤ)) (χ γ) (hχ γ) τ₀ hfix n g hg hg0 hfg
  have hγstab : γ ∈ MulAction.stabilizer Γ τ₀ := hfix
  have hpow : denom (((γ : Γ) : SL(2, ℤ)) : GL (Fin 2) ℝ) τ₀ ^
      Nat.card (MulAction.stabilizer Γ τ₀) = 1 :=
    denom_pow_natCard_eq_one Γ τ₀ ⟨γ, hγstab⟩
  have hj : denom (((γ : Γ) : SL(2, ℤ)) : GL (Fin 2) ℝ) τ₀ ≠ 0 := denom_ne_zero _ _
  rw [hχγ, zpow_neg, inv_eq_one, mul_zpow, ← zpow_add₀ hj, ← two_mul, h2n, zpow_mul,
    zpow_natCast, hpow, one_zpow]

section Main

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]

open Classical in
private theorem main (hneg : (-1 : SL(2, ℤ)) ∈ Γ) (hΓ : CongruenceSubgroup.IsCongruenceSubgroup Γ)
    (c : ℍ →₀ ℤ) (F : ℍ → ℂ) (χ : Γ → ℂ)
    (hF : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ))
    (hχ : ∀ (γ : Γ) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) = χ γ * F τ)
    (hunit : ∀ γ : Γ, ‖χ γ‖ = 1)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L))
    (hord : ∀ τ : ℍ, ∃ n : ℤ,
      meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) = (n : WithTop ℤ) ∧
        2 * n = (Nat.card (MulAction.stabilizer Γ τ) : ℤ) *
          c.sum (fun τ' m => if ∃ γ : Γ, (γ : SL(2, ℤ)) • τ' = τ then m else 0)) :
    ∃ k : CuspForm Γ 2, ∀ γ : Γ,
      χ γ = Complex.exp (2 * Real.pi * Complex.I * ((ModularCurve.periodOf Γ γ k).re : ℂ)) := by
  obtain ⟨τ₁, hτ₁⟩ := exists_apply_ne_zero hcusp
  have hmul : ∀ γ δ : Γ, χ (γ * δ) = χ γ * χ δ := multiplier_mul hχ hτ₁

  have htriv : ∀ γ : Γ,
      ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 ≤ 4 → χ γ = 1 := by
    intro γ hγ
    rcases hγ.lt_or_eq with hlt | heq
    · exact multiplier_eq_one_of_trace_sq_lt c hF hχ hord γ hlt
    · exact multiplier_eq_one_of_trace_sq hχ hcusp γ heq

  obtain ⟨φ, hφ0, hφ⟩ :=
    ModularCurve.exists_addMonoidHom_exp_eq_of_norm_eq_one_of_trace_sq_le_four_of_finiteIndex
      Γ χ hmul hunit htriv
  have hpar : IsParabolicHom Γ φ := fun γ hγ => hφ0 γ hγ.le

  obtain ⟨k, hk⟩ := exists_cuspForm_re_period_eq Γ hΓ φ hpar
  exact ⟨k, fun γ => by rw [hk γ]; exact hφ γ⟩

end Main

end KbMultiplierExpOf
end ModularCurve

open UpperHalfPlane
open scoped MatrixGroups Topology
open Classical in

theorem ModularCurve.exists_cuspForm_multiplier_eq_exp_periodOf_of_norm_eq_one
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hneg : (-1 : SL(2, ℤ)) ∈ Γ)
    (hΓ : CongruenceSubgroup.IsCongruenceSubgroup Γ) (c : UpperHalfPlane →₀ ℤ)
    (F : ℍ → ℂ) (χ : Γ → ℂ)
    (hF : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ))
    (hχ : ∀ (γ : Γ) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) = χ γ * F τ)
    (hunit : ∀ γ : Γ, ‖χ γ‖ = 1)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L))
    (hord : ∀ τ : ℍ, ∃ n : ℤ,
      meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) = (n : WithTop ℤ) ∧
        2 * n = (Nat.card (MulAction.stabilizer Γ τ) : ℤ) *
          c.sum (fun τ' m =>
            if ∃ γ : Γ, (γ : SL(2, ℤ)) • τ' = τ then m else 0)) :
    ∃ k : CuspForm Γ 2, ∀ γ : Γ,
      χ γ = Complex.exp (2 * Real.pi * Complex.I * ((ModularCurve.periodOf Γ γ k).re : ℂ)) :=
  ModularCurve.KbMultiplierExpOf.main hneg hΓ c F χ hF hχ hunit hcusp hord

end

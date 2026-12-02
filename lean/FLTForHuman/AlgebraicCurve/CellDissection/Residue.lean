/-
The residue theorem for a radial loop: the boundary integral of a form with finitely many poles is `2 pi i` times the sum of the residues.

The statements are transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof bodies are
the port's. Pin source for each headline is wired below.

The pin's `S_` file is a self-contained development: the loop `γ = c + r φ e^{iφ}`
and its velocity `γ'`, the arc-wise integrability of `h ∘ γ · γ'`, the winding
number `wi q = γ'/(γ - q)` and its two facts (it is `2πi` at every pole inside the
region, by the argument principle), and finally the removal of the singularities
(`Ft`, the polar part `R = Σ res p / (z - p)` subtracted).  The headline then
splits the loop integral into `Ft ∘ γ · γ'` — killed by the landed Green identity
`Complex.integral_radial_loop_eq_two_mul_I_mul_setIntegral` with zero right-hand
side — plus `Σ p, res p · wi p`, and evaluates the sum by `winding_eq`.

Two further headlines are appended after the landed `end`, each taken whole from its own
pin `S_` file: `intervalIntegral_bdryIntegrand_neg_eq_neg_edgeInt` (over the `false` side of
an edge the boundary integrand's interval integral is minus the edge integral — the
orientation convention the Stokes step needs) and
`exists_loop_pathIntegral_eq_sum_cycle_mul_edgeInt` (every loop of the dissection realises
the cycle matrix `Z` as the integer combination `Σ e, Z j e • edgeInt e`). Their helper
blocks sit below that `end`, in their own `CellPeriods` namespace, and reuse the landed loop
and `LocalCalculus`'s chart laws instead of re-deriving them.

The pin family's shared arc/edge prelude lives in `CellDissection/Prelude.lean` — the loop
`γ`/`γ'` and its arc-wise regularity, `Cell.U`/`hKU`/`hUt`, `arcOf`/`edgeInt`/`arcInt`, the
boundary integrand `gθ` and the chart weight.  This module imports it (the names stay in the root
`CellPeriods` namespace, so no consumer changes) and keeps only what the residue node itself
needs: `wi`, the winding number, the polar part `R`/`Ft`, and the three headlines.  This is the
`dedup 'AlgebraicCurve/CellDissection'` pass: the loop rows were carried a second time here, and
the pin's own names (`γ`, `γ'`, `γd`, `γ'_eq_γd`, `continuous_γ`, `continuous_γd`,
`hasDerivAt_γ`, `γ_mem_K`, `γ_sub_c`) now have one body, in `Prelude.lean`.  The pin's two public
loop rows of this node (`RadialResidue.norm_γ_sub_c`, `RadialResidue.r_arg_γ`) are *not* kept as
same-named copies of Prelude's `CellPeriods` rows: two identical statements in two namespaces make
every unqualified use site ambiguous, so the rows live once, as `CellPeriods.norm_γ_sub_c` /
`CellPeriods.r_arg_γ` in `Prelude.lean` (both are pin rows of this node's wire too, and
`check_port` still reads 0 mismatch / 0 missing).

One declaration-level deviation from the pin, forced by the landed `RadialGreen` block:

* the pin's `rd` (the clamped derivative `derivWithin r (Icc a b) ∘ projIcc`) is **not**
  redefined: it is `RadialGreen.radialDeriv`, promoted in place out of
  `CellDissection/RadialLoop.lean`, and the pin's `continuous_rd`/`hasDerivAt_rd` are the two
  public `CellPeriods` rows about it in `Prelude.lean` — this module carries no second copy.

The pin's `deriv_eventuallyEq_rd` is not ported: it has no consumer anywhere in the pin (`grep`
over the pin tree: this file only), so it is dead code, not API.

spec-pin: Theorems/Thm_Complex_integral_radial_loop_eq_two_pi_I_mul_sum_residue.lean
spec-pin: P2M/Sol/S_Complex_integral_radial_loop_eq_two_pi_I_mul_sum_residue.lean
spec-pin: Theorems/Thm_AlgebraicCurve_CellDissection_intervalIntegral_bdryIntegrand_neg_eq_neg_edgeInt.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_CellDissection_intervalIntegral_bdryIntegrand_neg_eq_neg_edgeInt.lean
spec-pin: Theorems/Thm_AlgebraicCurve_CellDissection_exists_loop_pathIntegral_eq_sum_cycle_mul_edgeInt.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_CellDissection_exists_loop_pathIntegral_eq_sum_cycle_mul_edgeInt.lean
-/

import FLTForHuman.AlgebraicCurve.AbelJacobi.PrimitiveAlong
import FLTForHuman.AlgebraicCurve.CellDissection.Combinatorics
import FLTForHuman.AlgebraicCurve.CellDissection.LocalCalculus
import FLTForHuman.AlgebraicCurve.CellDissection.Prelude
import FLTForHuman.AlgebraicCurve.CellDissection.RadialLoop
import FLTForHuman.AlgebraicCurve.Defs.CellDissection
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

set_option autoImplicit false

noncomputable section

namespace RadialResidue

open CellPeriods Complex MeasureTheory Set Filter intervalIntegral
open scoped Real Topology Interval

private theorem exp_mul_I_ne_zero (φ : ℝ) : exp (φ * I) ≠ 0 := exp_ne_zero _

section Loop

variable {c : ℂ} {r : ℝ → ℝ}
  (hcont : Continuous r) (hper : Function.Periodic r (2 * π)) (hpos : ∀ φ, 0 < r φ)

include hper hpos in
private theorem γ_ne_segment {p : ℂ} (hp : ‖p - c‖ < r (arg (p - c))) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (φ : ℝ) : γ c r φ ≠ c + (t : ℂ) * (p - c) := by
  intro h
  have h1 : γ c r φ - c = (t : ℂ) * (p - c) := by rw [h]; ring
  rcases ht0.eq_or_lt with rfl | ht0'
  · rw [ofReal_zero, zero_mul, γ_sub_c] at h1
    exact (mul_ne_zero (ofReal_ne_zero.2 (hpos φ).ne') (exp_mul_I_ne_zero φ)) h1
  · have hn : r φ = t * ‖p - c‖ := by
      rw [← CellPeriods.norm_γ_sub_c (c := c) hpos φ, h1, norm_mul, Complex.norm_of_nonneg ht0]
    have ha : r (arg (p - c)) = r φ := by
      rw [← CellPeriods.r_arg_γ (c := c) hper hpos φ, h1, arg_real_mul _ ht0']
    have : t * ‖p - c‖ ≤ ‖p - c‖ := by
      calc t * ‖p - c‖ ≤ 1 * ‖p - c‖ := by gcongr
        _ = ‖p - c‖ := one_mul _
    linarith

private theorem measurable_γ' (hcont : Continuous r) : Measurable (γ' r) := by
  unfold γ'
  exact ((measurable_ofReal.comp (measurable_deriv r)).add
    ((measurable_ofReal.comp hcont.measurable).mul measurable_const)).mul (by fun_prop)

include hcont in
private theorem γ'_continuousAt {a b : ℝ} (hab : a < b) (hC : ContDiffOn ℝ 2 r (Icc a b))
    {φ : ℝ} (hφ : φ ∈ Ioo a b) : ContinuousAt (γ' r) φ := by
  refine ((continuous_γd hcont hab hC).continuousAt (x := φ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hφ.1 hφ.2] with ψ hψ
  exact γ'_eq_γd hab hC hψ

include hcont in
private theorem intervalIntegrable_loop {h : ℂ → ℂ} (hh : ∀ φ, ContinuousAt h (γ c r φ))
    (N : ℕ) (φs : Fin (N + 1) → ℝ) (hφ0 : φs 0 = 0) (hφN : φs (Fin.last N) = 2 * π)
    (hmono : StrictMono φs)
    (hC2 : ∀ i : Fin N, ContDiffOn ℝ 2 r (Icc (φs i.castSucc) (φs i.succ))) :
    IntervalIntegrable (fun φ => h (γ c r φ) * γ' r φ) volume 0 (2 * π) := by
  have hhγ : Continuous fun φ => h (γ c r φ) :=
    continuous_iff_continuousAt.2 fun φ => (hh φ).comp (continuous_γ hcont).continuousAt
  set aN : ℕ → ℝ := fun k => if hk : k < N + 1 then φs ⟨k, hk⟩ else 2 * π with haN
  have haN0 : aN 0 = 0 := by
    have h0 : 0 < N + 1 := Nat.succ_pos N
    have : aN 0 = φs ⟨0, h0⟩ := by simp only [haN, dite_eq_left h0]
    rw [this, show (⟨0, h0⟩ : Fin (N + 1)) = 0 from rfl, hφ0]
  have haNN : aN N = 2 * π := by
    have hN : N < N + 1 := Nat.lt_succ_self N
    have : aN N = φs ⟨N, hN⟩ := by simp only [haN, dite_eq_left hN]
    rw [this, show (⟨N, hN⟩ : Fin (N + 1)) = Fin.last N from rfl, hφN]
  have hk1 : ∀ k (hk : k < N), aN k = φs (⟨k, hk⟩ : Fin N).castSucc := by
    intro k hk
    have h : k < N + 1 := by omega
    simp only [haN, dite_eq_left h]; rfl
  have hk2 : ∀ k (hk : k < N), aN (k + 1) = φs (⟨k, hk⟩ : Fin N).succ := by
    intro k hk
    have h : k + 1 < N + 1 := by omega
    simp only [haN, dite_eq_left h]; rfl
  rw [← haN0, ← haNN]
  refine IntervalIntegrable.trans_iterate fun k hk => ?_
  have hlt : aN k < aN (k + 1) := by
    rw [hk1 k hk, hk2 k hk]; exact hmono Fin.castSucc_lt_succ
  have hCk : ContDiffOn ℝ 2 r (Icc (aN k) (aN (k + 1))) := by
    rw [hk1 k hk, hk2 k hk]; exact hC2 _
  have hcts : Continuous fun φ => h (γ c r φ) * γd r (aN k) (aN (k + 1)) hlt.le φ :=
    hhγ.mul (continuous_γd hcont hlt hCk)
  rw [intervalIntegrable_iff]
  refine (intervalIntegrable_iff.1 (hcts.intervalIntegrable (aN k) (aN (k + 1)))).congr ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
  have hb : ∀ᵐ φ ∂(volume : Measure ℝ), φ ∉ ({aN (k + 1)} : Set ℝ) :=
    compl_mem_ae_iff.2 (measure_singleton _)
  filter_upwards [hb] with φ hφb hφI
  rw [uIoc_of_le hlt.le] at hφI
  rw [γ'_eq_γd hlt hCk ⟨hφI.1, lt_of_le_of_ne hφI.2 hφb⟩]

end Loop

section Winding

variable {c : ℂ} {r : ℝ → ℝ}
  (hcont : Continuous r) (hper : Function.Periodic r (2 * π)) (hpos : ∀ φ, 0 < r φ)
  (N : ℕ) (φs : Fin (N + 1) → ℝ) (hφ0 : φs 0 = 0) (hφN : φs (Fin.last N) = 2 * π)
  (hmono : StrictMono φs)
  (hC2 : ∀ i : Fin N, ContDiffOn ℝ 2 r (Icc (φs i.castSucc) (φs i.succ)))

private noncomputable def wi (c : ℂ) (r : ℝ → ℝ) (q : ℂ) (φ : ℝ) : ℂ := γ' r φ / (γ c r φ - q)

private theorem wi_eq (q : ℂ) (φ : ℝ) :
    wi c r q φ = (fun z => (z - q)⁻¹) (γ c r φ) * γ' r φ := by
  simp only [wi, div_eq_mul_inv, mul_comm]

include hcont hφ0 hφN hmono hC2 in
private theorem intervalIntegrable_wi {q : ℂ} (hq : ∀ φ, γ c r φ ≠ q) :
    IntervalIntegrable (wi c r q) volume 0 (2 * π) := by
  have : wi c r q = fun φ => (fun z => (z - q)⁻¹) (γ c r φ) * γ' r φ := funext (wi_eq q)
  rw [this]
  refine intervalIntegrable_loop hcont (h := fun z => (z - q)⁻¹) (fun φ => ?_) N φs hφ0 hφN hmono hC2
  exact ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.2 (hq φ)))

include hcont hper hφ0 hφN hmono hC2 in
private theorem exp_winding_eq_one {q : ℂ} (hq : ∀ φ, γ c r φ ≠ q) :
    exp (∫ φ in (0 : ℝ)..(2 * π), wi c r q φ) = 1 := by
  have hint := intervalIntegrable_wi hcont N φs hφ0 hφN hmono hC2 hq
  set Φ : ℝ → ℂ := fun x => ∫ φ in (0 : ℝ)..x, wi c r q φ with hΦ
  set E : ℝ → ℂ := fun x => exp (-Φ x) * (γ c r x - q) with hE
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hΦc : ContinuousOn Φ (Icc 0 (2 * π)) := by
    have hIO : IntegrableOn (wi c r q) (uIcc 0 (2 * π)) volume := by
      rw [uIcc_of_le h2π, integrableOn_Icc_iff_integrableOn_Ioc]
      exact hint.1
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) hIO
    rwa [uIcc_of_le h2π] at h
  have hEc : ContinuousOn E (Icc 0 (2 * π)) :=
    (hΦc.neg.cexp).mul ((continuous_γ hcont).continuousOn.sub continuousOn_const)
  set aN : ℕ → ℝ := fun k => if hk : k < N + 1 then φs ⟨k, hk⟩ else 2 * π with haN
  have haN0 : aN 0 = 0 := by
    have h0 : 0 < N + 1 := Nat.succ_pos N
    have : aN 0 = φs ⟨0, h0⟩ := by simp only [haN, dite_eq_left h0]
    rw [this, show (⟨0, h0⟩ : Fin (N + 1)) = 0 from rfl, hφ0]
  have haNN : aN N = 2 * π := by
    have hN : N < N + 1 := Nat.lt_succ_self N
    have : aN N = φs ⟨N, hN⟩ := by simp only [haN, dite_eq_left hN]
    rw [this, show (⟨N, hN⟩ : Fin (N + 1)) = Fin.last N from rfl, hφN]
  have hk1 : ∀ k (hk : k < N), aN k = φs (⟨k, hk⟩ : Fin N).castSucc := by
    intro k hk
    have h : k < N + 1 := by omega
    simp only [haN, dite_eq_left h]; rfl
  have hk2 : ∀ k (hk : k < N), aN (k + 1) = φs (⟨k, hk⟩ : Fin N).succ := by
    intro k hk
    have h : k + 1 < N + 1 := by omega
    simp only [haN, dite_eq_left h]; rfl
  have hmonoN : ∀ k, k ≤ N → aN k ∈ Icc 0 (2 * π) := by
    intro k hk
    have h : k < N + 1 := by omega
    have h' : aN k = φs ⟨k, h⟩ := by simp only [haN, dite_eq_left h]
    rw [h', ← hφ0, ← hφN]
    exact ⟨hmono.monotone (Fin.zero_le _), hmono.monotone (Fin.le_last _)⟩
  have hstep : ∀ k, k < N → E (aN (k + 1)) = E (aN k) := by
    intro k hk
    have hlt : aN k < aN (k + 1) := by
      rw [hk1 k hk, hk2 k hk]; exact hmono Fin.castSucc_lt_succ
    have hCk : ContDiffOn ℝ 2 r (Icc (aN k) (aN (k + 1))) := by
      rw [hk1 k hk, hk2 k hk]; exact hC2 _
    have hsub : Icc (aN k) (aN (k + 1)) ⊆ Icc 0 (2 * π) :=
      Icc_subset_Icc (hmonoN k hk.le).1 (hmonoN (k + 1) hk).2
    have hderiv : ∀ x ∈ Ioo (aN k) (aN (k + 1)), HasDerivAt E 0 x := by
      intro x hx
      have hx' : x ∈ Ioo 0 (2 * π) :=
        ⟨(hmonoN k hk.le).1.trans_lt hx.1, hx.2.trans_le (hmonoN (k + 1) hk).2⟩
      have hΦ' : HasDerivAt Φ (wi c r q x) x := by
        refine intervalIntegral.integral_hasDerivAt_right (hint.mono_set ?_) ?_ ?_
        · rw [uIcc_of_le h2π, uIcc_of_le hx'.1.le]; exact Icc_subset_Icc le_rfl hx'.2.le
        · exact ((measurable_γ' hcont).div ((continuous_γ hcont).measurable.sub
            measurable_const)).stronglyMeasurable.stronglyMeasurableAtFilter
        · exact (γ'_continuousAt hcont hlt hCk hx).div
            ((continuous_γ hcont).continuousAt.sub continuousAt_const) (sub_ne_zero.2 (hq x))
      have hγ := hasDerivAt_γ (c := c) hlt hCk hx
      have := ((hΦ'.neg.cexp).mul (hγ.sub_const q))
      refine this.congr_deriv ?_
      have hne : γ c r x - q ≠ 0 := sub_ne_zero.2 (hq x)
      rw [wi]
      field_simp
      ring
    have hftc := integral_eq_sub_of_hasDerivAt_of_le hlt.le (hEc.mono hsub) hderiv
      (_root_.intervalIntegrable_const (c := (0 : ℂ)))
    simp only [intervalIntegral.integral_zero] at hftc
    exact (sub_eq_zero.1 hftc.symm)
  have hchain : ∀ k, k ≤ N → E (aN k) = E (aN 0) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => rw [hstep k (by omega), ih (by omega)]
  have hEN := hchain N le_rfl
  rw [haNN, haN0] at hEN
  have hΦ0 : Φ 0 = 0 := by simp [hΦ]
  have hγ2π : γ c r (2 * π) = γ c r 0 := by
    have := γ_add_two_pi (c := c) hper 0
    rwa [zero_add] at this
  simp only [hE, hΦ0, neg_zero, exp_zero, one_mul, hγ2π] at hEN
  have hne : γ c r 0 - q ≠ 0 := sub_ne_zero.2 (hq 0)
  have hexp : exp (-Φ (2 * π)) = 1 := by
    have := mul_right_cancel₀ hne (hEN.trans (one_mul _).symm)
    exact this
  rw [exp_neg, inv_eq_one] at hexp
  exact hexp

include hcont hper hpos hφ0 hφN hmono hC2 in
private theorem continuous_winding_segment {p : ℂ} (hp : ‖p - c‖ < r (arg (p - c))) :
    Continuous fun t : Icc (0 : ℝ) 1 =>
      ∫ φ in (0 : ℝ)..(2 * π), wi c r (c + ((t : ℝ) : ℂ) * (p - c)) φ := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * π)) :=
    isCompact_Icc.prod isCompact_Icc
  have hdc : Continuous fun z : ℝ × ℝ =>
      ‖γ c r z.2 - (c + ((z.1 : ℝ) : ℂ) * (p - c))‖ := by
    have := continuous_γ (c := c) hcont
    fun_prop
  obtain ⟨z₀, hz₀, hmin⟩ := hcomp.exists_isMinOn (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * π))
    ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by positivity⟩⟩⟩ hdc.continuousOn
  set δ := ‖γ c r z₀.2 - (c + ((z₀.1 : ℝ) : ℂ) * (p - c))‖ with hδ
  have hδ0 : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2
    (γ_ne_segment hper hpos hp (mem_prod.1 hz₀).1.1 (mem_prod.1 hz₀).1.2 _))
  have hlow : ∀ t ∈ Icc (0 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * π),
      δ ≤ ‖γ c r φ - (c + ((t : ℝ) : ℂ) * (p - c))‖ :=
    fun t ht φ hφ => hmin (show (t, φ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * π) from ⟨ht, hφ⟩)
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hγ'int : IntervalIntegrable (γ' r) volume 0 (2 * π) := by
    have := intervalIntegrable_loop (c := c) hcont (h := fun _ => (1 : ℂ))
      (fun φ => continuousAt_const) N φs hφ0 hφN hmono hC2
    simpa using this
  refine intervalIntegral.continuous_of_dominated_interval
    (F := fun (t : Icc (0 : ℝ) 1) φ => wi c r (c + ((t : ℝ) : ℂ) * (p - c)) φ)
    (bound := fun φ => ‖γ' r φ‖ / δ) (fun t => ?_) (fun t => ?_) ?_ ?_
  · exact ((measurable_γ' hcont).div ((continuous_γ hcont).measurable.sub
      measurable_const)).aestronglyMeasurable
  · refine Eventually.of_forall fun φ hφ => ?_
    rw [uIoc_of_le h2π] at hφ
    simp only [wi, norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδ0 (hlow t t.2 φ ⟨hφ.1.le, hφ.2⟩)
  · exact hγ'int.norm.div_const δ
  · refine Eventually.of_forall fun φ _ => ?_
    have hne : ∀ t : Icc (0 : ℝ) 1, γ c r φ - (c + ((t : ℝ) : ℂ) * (p - c)) ≠ 0 := fun t =>
      sub_ne_zero.2 (γ_ne_segment hper hpos hp t.2.1 t.2.2 φ)
    simp only [wi]
    exact continuous_const.div (by fun_prop) hne

include hcont hper hpos hφ0 hφN hmono hC2 in
private theorem winding_centre : (∫ φ in (0 : ℝ)..(2 * π), wi c r c φ) = 2 * π * I := by
  have hwi : ∀ φ, wi c r c φ = ((deriv r φ / r φ : ℝ) : ℂ) + I := by
    intro φ
    have hr : (r φ : ℂ) ≠ 0 := ofReal_ne_zero.2 (hpos φ).ne'
    rw [wi, γ', γ, add_sub_cancel_left]
    push_cast
    field_simp
  simp_rw [hwi]
  set aN : ℕ → ℝ := fun k => if hk : k < N + 1 then φs ⟨k, hk⟩ else 2 * π with haN
  have haN0 : aN 0 = 0 := by
    have h0 : 0 < N + 1 := Nat.succ_pos N
    have : aN 0 = φs ⟨0, h0⟩ := by simp only [haN, dite_eq_left h0]
    rw [this, show (⟨0, h0⟩ : Fin (N + 1)) = 0 from rfl, hφ0]
  have haNN : aN N = 2 * π := by
    have hN : N < N + 1 := Nat.lt_succ_self N
    have : aN N = φs ⟨N, hN⟩ := by simp only [haN, dite_eq_left hN]
    rw [this, show (⟨N, hN⟩ : Fin (N + 1)) = Fin.last N from rfl, hφN]
  have hk1 : ∀ k (hk : k < N), aN k = φs (⟨k, hk⟩ : Fin N).castSucc := by
    intro k hk
    have h : k < N + 1 := by omega
    simp only [haN, dite_eq_left h]; rfl
  have hk2 : ∀ k (hk : k < N), aN (k + 1) = φs (⟨k, hk⟩ : Fin N).succ := by
    intro k hk
    have h : k + 1 < N + 1 := by omega
    simp only [haN, dite_eq_left h]; rfl
  have harc : ∀ k, k < N →
      (∫ φ in aN k..aN (k + 1), (((deriv r φ / r φ : ℝ) : ℂ) + I)) =
        (((Real.log (r (aN (k + 1))) - Real.log (r (aN k)) : ℝ) : ℂ) +
          (((aN (k + 1) - aN k : ℝ) : ℂ)) * I) ∧
      IntervalIntegrable (fun φ => ((deriv r φ / r φ : ℝ) : ℂ) + I) volume (aN k) (aN (k + 1)) := by
    intro k hk
    have hlt : aN k < aN (k + 1) := by
      rw [hk1 k hk, hk2 k hk]; exact hmono Fin.castSucc_lt_succ
    have hCk : ContDiffOn ℝ 2 r (Icc (aN k) (aN (k + 1))) := by
      rw [hk1 k hk, hk2 k hk]; exact hC2 _
    set a := aN k
    set b := aN (k + 1)
    have hq : Continuous fun φ => RadialGreen.radialDeriv r a b hlt.le φ / r φ :=
      ((continuous_rd hlt hCk)).div hcont fun φ => (hpos φ).ne'
    have hqc' : Continuous fun φ => ((RadialGreen.radialDeriv r a b hlt.le φ / r φ : ℝ) : ℂ) :=
      continuous_ofReal.comp hq
    have hqc : Continuous fun φ => ((RadialGreen.radialDeriv r a b hlt.le φ / r φ : ℝ) : ℂ) + I := by
      fun_prop
    have hae : ∀ᵐ φ ∂(volume : Measure ℝ), φ ∈ Ι a b →
        (((deriv r φ / r φ : ℝ) : ℂ) + I) =
          ((RadialGreen.radialDeriv r a b hlt.le φ / r φ : ℝ) : ℂ) + I := by
      have hb : ∀ᵐ φ ∂(volume : Measure ℝ), φ ∉ ({b} : Set ℝ) :=
        compl_mem_ae_iff.2 (measure_singleton _)
      filter_upwards [hb] with φ hφb hφI
      rw [uIoc_of_le hlt.le] at hφI
      rw [((hasDerivAt_rd hlt hCk ⟨hφI.1, lt_of_le_of_ne hφI.2 hφb⟩)).deriv]
    refine ⟨?_, ?_⟩
    · rw [intervalIntegral.integral_congr_ae hae,
        intervalIntegral.integral_add (hqc'.intervalIntegrable _ _)
          _root_.intervalIntegrable_const,
        intervalIntegral.integral_const, intervalIntegral.integral_ofReal]
      have hlog : (∫ φ in a..b, RadialGreen.radialDeriv r a b hlt.le φ / r φ) =
          Real.log (r b) - Real.log (r a) := by
        refine integral_eq_sub_of_hasDerivAt_of_le (f := fun φ => Real.log (r φ)) hlt.le
          ((Real.continuousOn_log.comp hcont.continuousOn fun φ _ => (hpos φ).ne'))
          (fun φ hφ => ?_) (hq.intervalIntegrable _ _)
        have := (Real.hasDerivAt_log (hpos φ).ne').comp φ (hasDerivAt_rd hlt hCk hφ)
        refine this.congr_deriv ?_
        rw [div_eq_inv_mul]
      rw [hlog, real_smul]
    · rw [intervalIntegrable_iff]
      refine (intervalIntegrable_iff.1 (hqc.intervalIntegrable a b)).congr ?_
      exact (ae_restrict_iff' measurableSet_uIoc).2 (hae.mono fun φ hφ hφI => (hφ hφI).symm)
  have key : (∫ φ in aN 0..aN N, (((deriv r φ / r φ : ℝ) : ℂ) + I)) = 2 * π * I := by
    rw [← sum_integral_adjacent_intervals (a := aN) (n := N) fun k hk => (harc k hk).2,
      Finset.sum_congr rfl fun k hk => (harc k (Finset.mem_range.1 hk)).1,
      Finset.sum_add_distrib, ← Finset.sum_mul]
    have h1 : ∑ k ∈ Finset.range N,
        (((Real.log (r (aN (k + 1))) - Real.log (r (aN k)) : ℝ) : ℂ)) = 0 := by
      have htel : ∑ k ∈ Finset.range N, (Real.log (r (aN (k + 1))) - Real.log (r (aN k))) =
          Real.log (r (aN N)) - Real.log (r (aN 0)) :=
        Finset.sum_range_sub (fun k => Real.log (r (aN k))) N
      rw [← ofReal_sum, htel, haNN, haN0]
      have : r (2 * π) = r 0 := by have := hper 0; rwa [zero_add] at this
      rw [this, sub_self, ofReal_zero]
    have h2 : ∑ k ∈ Finset.range N, (((aN (k + 1) - aN k : ℝ) : ℂ)) = 2 * π := by
      have htel : ∑ k ∈ Finset.range N, (aN (k + 1) - aN k) = aN N - aN 0 :=
        Finset.sum_range_sub (fun k => aN k) N
      rw [← ofReal_sum, htel, haNN, haN0]
      push_cast; ring
    rw [h1, h2, zero_add]
  rw [haN0, haNN] at key
  exact key

include hcont hper hpos hφ0 hφN hmono hC2 in
private theorem winding_eq {p : ℂ} (hp : ‖p - c‖ < r (arg (p - c))) :
    (∫ φ in (0 : ℝ)..(2 * π), wi c r p φ) = 2 * π * I := by
  set W : Icc (0 : ℝ) 1 → ℂ := fun t =>
    ∫ φ in (0 : ℝ)..(2 * π), wi c r (c + ((t : ℝ) : ℂ) * (p - c)) φ with hW
  have hWc : Continuous W := continuous_winding_segment hcont hper hpos N φs hφ0 hφN hmono hC2 hp
  have hoff : ∀ t : Icc (0 : ℝ) 1, ∀ φ, γ c r φ ≠ c + ((t : ℝ) : ℂ) * (p - c) := fun t φ =>
    γ_ne_segment hper hpos hp t.2.1 t.2.2 φ
  have hex : ∀ t : Icc (0 : ℝ) 1, ∃ n : ℤ, W t = n * (2 * π * I) := fun t =>
    exp_eq_one_iff.1 (exp_winding_eq_one hcont hper N φs hφ0 hφN hmono hC2 (hoff t))
  choose n hn using hex
  have hnc : Continuous n := by
    refine continuous_iff_continuousAt.2 fun t₀ => ?_
    have hev : ∀ᶠ t in 𝓝 t₀, dist (W t) (W t₀) < 2 * π :=
      (Metric.tendsto_nhds.1 hWc.continuousAt) (2 * π) (by positivity)
    have hev' : ∀ᶠ t in 𝓝 t₀, n t = n t₀ := by
      filter_upwards [hev] with t ht
      have h2 : ‖(2 * π * I : ℂ)‖ = 2 * π := by
        rw [show (2 * π * I : ℂ) = ((2 * π : ℝ) : ℂ) * I by push_cast; ring, norm_mul, norm_I,
          mul_one, Complex.norm_of_nonneg (by positivity)]
      have hdiff : (((n t - n t₀ : ℤ) : ℝ) : ℂ) * (2 * π * I) = W t - W t₀ := by
        rw [hn t, hn t₀]; push_cast; ring
      have hlt : ‖(((n t - n t₀ : ℤ) : ℝ) : ℂ)‖ * (2 * π) < 2 * π := by
        have h' : ‖(((n t - n t₀ : ℤ) : ℝ) : ℂ) * (2 * π * I)‖ < 2 * π := by
          rw [hdiff, ← dist_eq_norm]; exact ht
        rwa [norm_mul, h2] at h'
      have h1 : ‖(((n t - n t₀ : ℤ) : ℝ) : ℂ)‖ < 1 :=
        (mul_lt_iff_lt_one_left (by positivity)).1 hlt
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      have h4 : |(n t - n t₀ : ℤ)| < 1 := by exact_mod_cast h1
      have h5 := Int.abs_lt_one_iff.1 h4
      omega
    exact continuousAt_const.congr_of_eventuallyEq hev'
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hconst := IsPreconnected.constant isPreconnected_univ hnc.continuousOn
    (x := ⟨1, zero_le_one, le_rfl⟩) (y := ⟨0, le_rfl, zero_le_one⟩) (mem_univ _) (mem_univ _)
  have h1 : W ⟨1, zero_le_one, le_rfl⟩ = W ⟨0, le_rfl, zero_le_one⟩ := by
    rw [hn, hn, hconst]
  have hW1 : W ⟨1, zero_le_one, le_rfl⟩ = ∫ φ in (0 : ℝ)..(2 * π), wi c r p φ := by
    simp [hW]
  have hW0 : W ⟨0, le_rfl, zero_le_one⟩ = ∫ φ in (0 : ℝ)..(2 * π), wi c r c φ := by
    simp [hW]
  rw [← hW1, h1, hW0]
  exact winding_centre hcont hper hpos N φs hφ0 hφN hmono hC2

end Winding

section Principal

variable (f : ℂ → ℂ) (P : Finset ℂ) (res : ℂ → ℂ)

private noncomputable def R (z : ℂ) : ℂ := ∑ p ∈ P, res p / (z - p)

open Classical in
private noncomputable def Ft (z : ℂ) : ℂ :=
  if z ∈ P then limUnder (𝓝[≠] z) (fun w => f w - R P res w) else f z - R P res z

private theorem eventually_notMem (P : Finset ℂ) {z : ℂ} (hz : z ∉ P) : ∀ᶠ w in 𝓝 z, w ∉ P := by
  have : ∀ᶠ w in 𝓝 z, ∀ p ∈ P, w ≠ p := by
    rw [eventually_all_finset]
    intro p hp
    exact isOpen_ne.mem_nhds fun h => hz (h ▸ hp)
  exact this.mono fun w hw hwP => hw w hwP rfl

private theorem eventually_notMem_punctured (P : Finset ℂ) (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, w ∉ P := by
  have h1 : ∀ᶠ w in 𝓝[≠] z, w ∉ P.erase z :=
    (eventually_notMem (P.erase z) (P.notMem_erase z)).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ w in 𝓝[≠] z, w ≠ z := eventually_nhdsWithin_of_forall fun w hw => hw
  filter_upwards [h1, h2] with w hw1 hw2 hwP
  exact hw1 (Finset.mem_erase.2 ⟨hw2, hwP⟩)

private theorem analyticAt_R {z : ℂ} (hz : ∀ p ∈ P, z ≠ p) : AnalyticAt ℂ (R P res) z := by
  unfold R
  refine Finset.analyticAt_fun_sum P fun p hp => ?_
  exact analyticAt_const.fun_div (analyticAt_id.fun_sub analyticAt_const) (sub_ne_zero.2 (hz p hp))

private theorem analyticAt_Ft_of_notMem {z : ℂ} (hz : z ∉ P) (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (Ft f P res) z := by
  have hR : AnalyticAt ℂ (R P res) z := analyticAt_R P res fun p hp h => hz (h ▸ hp)
  refine (hf.sub hR).congr ?_
  filter_upwards [eventually_notMem P hz] with w hw
  simp only [Ft, ite_eq_right hw, Pi.sub_apply]

private theorem analyticAt_Ft_of_mem {p : ℂ} (hp : p ∈ P) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g p)
    (hloc : ∀ᶠ z in 𝓝[≠] p, f z = res p / (z - p) + g z) : AnalyticAt ℂ (Ft f P res) p := by
  set R' : ℂ → ℂ := fun z => ∑ q ∈ P.erase p, res q / (z - q) with hR'
  have hR'an : AnalyticAt ℂ R' p := by
    refine Finset.analyticAt_fun_sum _ fun q hq => ?_
    exact analyticAt_const.fun_div (analyticAt_id.fun_sub analyticAt_const)
      (sub_ne_zero.2 (Finset.ne_of_mem_erase hq).symm)
  have hsplit : ∀ z, R P res z = res p / (z - p) + R' z := by
    intro z
    simp only [R, hR']
    rw [← Finset.add_sum_erase P _ hp]
  set h : ℂ → ℂ := fun z => g z - R' z with hh
  have hhan : AnalyticAt ℂ h p := hg.sub hR'an
  have hev : ∀ᶠ z in 𝓝[≠] p, f z - R P res z = h z := by
    filter_upwards [hloc] with z hz
    rw [hz, hsplit]; ring
  have hlim : limUnder (𝓝[≠] p) (fun w => f w - R P res w) = h p := by
    rw [show limUnder (𝓝[≠] p) (fun w => f w - R P res w) = limUnder (𝓝[≠] p) h from
      congrArg lim (Filter.map_congr hev)]
    exact (hhan.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have hFp : Ft f P res p = h p := by simp only [Ft, ite_eq_left hp, hlim]
  have hev' : ∀ᶠ z in 𝓝[≠] p, Ft f P res z = h z := by
    filter_upwards [hev, eventually_notMem_punctured P p] with z hz hzP
    simp only [Ft, ite_eq_right hzP, hz]
  refine hhan.congr ?_
  rw [eventuallyEq_iff_exists_mem]
  obtain ⟨s, hs, hsub⟩ := hev'.exists_mem
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hs
  obtain ⟨t, ht, hts⟩ := hs
  refine ⟨t, ht, fun z hz => ?_⟩
  by_cases hzp : z = p
  · rw [hzp, hFp]
  · exact (hsub z (hts ⟨hz, hzp⟩)).symm

private theorem Ft_of_notMem {z : ℂ} (hz : z ∉ P) : Ft f P res z = f z - R P res z := by
  simp only [Ft, ite_eq_right hz]

end Principal

end RadialResidue

open RadialResidue CellPeriods Complex MeasureTheory Set Filter in
theorem Complex.integral_radial_loop_eq_two_pi_I_mul_sum_residue
    (c : ℂ) (r : ℝ → ℝ) (hcont : Continuous r) (hper : Function.Periodic r (2 * Real.pi))
    (hpos : ∀ φ, 0 < r φ)
    (N : ℕ) (φs : Fin (N + 1) → ℝ) (hφ0 : φs 0 = 0) (hφN : φs (Fin.last N) = 2 * Real.pi)
    (hmono : StrictMono φs)
    (hC2 : ∀ i : Fin N, ContDiffOn ℝ 2 r (Set.Icc (φs i.castSucc) (φs i.succ)))
    (f : ℂ → ℂ) (P : Finset ℂ) (res : ℂ → ℂ)
    (hint : ∀ p ∈ P, ‖p - c‖ < r (arg (p - c)))
    (han : ∀ z : ℂ, ‖z - c‖ ≤ r (arg (z - c)) → z ∉ P → AnalyticAt ℂ f z)
    (hpole : ∀ p ∈ P, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ z in nhdsWithin p {p}ᶜ, f z = res p / (z - p) + g z) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
        f (c + r φ * exp (φ * I)) * ((((deriv r φ : ℝ) : ℂ) + r φ * I) * exp (φ * I)) =
      2 * Real.pi * I * ∑ p ∈ P, res p := by
  have hFan : ∀ z : ℂ, ‖z - c‖ ≤ r (arg (z - c)) → AnalyticAt ℂ (Ft f P res) z := by
    intro z hz
    by_cases hzP : z ∈ P
    · obtain ⟨g, hg, hloc⟩ := hpole z hzP
      exact analyticAt_Ft_of_mem f P res hzP hg hloc
    · exact analyticAt_Ft_of_notMem f P res hzP (han z hz hzP)
  set F : ℂ → ℂ := Ft f P res with hF
  have hUo : IsOpen {z : ℂ | AnalyticAt ℂ F z} := isOpen_analyticAt ℂ F
  have hKU : ∀ z : ℂ, ‖z - c‖ ≤ r (arg (z - c)) → z ∈ {z : ℂ | AnalyticAt ℂ F z} :=
    fun z hz => hFan z hz
  have hAn : AnalyticOnNhd ℂ F {z : ℂ | AnalyticAt ℂ F z} := fun z hz => hz
  have hFC1 : ContDiffOn ℝ 1 F {z : ℂ | AnalyticAt ℂ F z} :=
    (hAn.contDiffOn_of_completeSpace (n := 1)).restrict_scalars ℝ
  have hG := Complex.integral_radial_loop_eq_two_mul_I_mul_setIntegral c r hcont hper hpos N φs
    hφ0 hφN hmono hC2 F (fun _ => 0) {z : ℂ | AnalyticAt ℂ F z} hUo hKU hFC1 contDiffOn_const
  have hRHS : (∫ z in {z : ℂ | ‖z - c‖ ≤ r (arg (z - c))},
      ((fderiv ℝ F z 1 + I * fderiv ℝ F z I) / 2 -
        (fderiv ℝ (fun _ : ℂ => (0 : ℂ)) z 1 - I * fderiv ℝ (fun _ : ℂ => (0 : ℂ)) z I) / 2)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
    have hd : DifferentiableAt ℂ F z := (hFan z hz).differentiableAt
    rw [hd.fderiv_restrictScalars ℝ]
    simp only [fderiv_const_apply, zero_apply, sub_zero, mul_zero, zero_div,
      ContinuousLinearMap.coe_restrictScalars']
    have : fderiv ℂ F z I = I * fderiv ℂ F z 1 := by
      rw [show (I : ℂ) = I • (1 : ℂ) by simp, map_smul, smul_eq_mul]; simp
    rw [this, ← mul_assoc, I_mul_I]
    ring
  rw [hRHS, mul_zero] at hG
  simp only [zero_mul, add_zero] at hG
  have hloop : ∀ φ, c + (r φ : ℂ) * exp (φ * I) ∉ P := by
    intro φ hφP
    have h1 := hint _ hφP
    rw [show c + (r φ : ℂ) * exp (φ * I) = γ c r φ from rfl, CellPeriods.norm_γ_sub_c hpos,
      CellPeriods.r_arg_γ hper hpos] at h1
    exact lt_irrefl _ h1
  have hdecomp : ∀ φ, f (c + (r φ : ℂ) * exp (φ * I)) * ((((deriv r φ : ℝ) : ℂ) + r φ * I) *
      exp (φ * I)) = F (γ c r φ) * γ' r φ + ∑ p ∈ P, res p * wi c r p φ := by
    intro φ
    have hF' : F (γ c r φ) = f (γ c r φ) - R P res (γ c r φ) := Ft_of_notMem f P res (hloop φ)
    have hsum : ∑ p ∈ P, res p * wi c r p φ = R P res (γ c r φ) * γ' r φ := by
      simp only [wi, R, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [hsum, hF', sub_mul, sub_add_cancel]
    rfl
  simp_rw [hdecomp]
  have hFint : IntervalIntegrable (fun φ => F (γ c r φ) * γ' r φ) volume 0 (2 * Real.pi) :=
    intervalIntegrable_loop hcont (fun φ => (hFan _ (γ_mem_K hper hpos φ)).continuousAt)
      N φs hφ0 hφN hmono hC2
  have hpoles : ∀ p ∈ P, ∀ φ, γ c r φ ≠ p := fun p hp φ h => hloop φ (by rw [γ] at h; exact h ▸ hp)
  have hWint : ∀ p ∈ P, IntervalIntegrable (fun φ => res p * wi c r p φ) volume 0 (2 * Real.pi) :=
    fun p hp => (intervalIntegrable_wi hcont N φs hφ0 hφN hmono hC2 (hpoles p hp)).const_mul _
  have hWint' : IntervalIntegrable (fun φ => ∑ p ∈ P, res p * wi c r p φ) volume 0 (2 * Real.pi) := by
    have h := IntervalIntegrable.sum P hWint
    have : (∑ p ∈ P, fun φ => res p * wi c r p φ) = fun φ => ∑ p ∈ P, res p * wi c r p φ := by
      ext φ; simp only [Finset.sum_apply]
    rwa [this] at h
  have hG' : (∫ φ in (0 : ℝ)..(2 * Real.pi), F (γ c r φ) * γ' r φ) = 0 := hG
  rw [intervalIntegral.integral_add hFint hWint', hG', zero_add,
    intervalIntegral.integral_finsetSum hWint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [intervalIntegral.integral_const_mul,
    winding_eq hcont hper hpos N φs hφ0 hφN hmono hC2 (hint p hp)]
  ring

open scoped Manifold ContDiff Topology Real
open AlgebraicCurve Complex Set

universe u v

/-! ## The two dissection identities

The two headlines below are the pin's `S_AlgebraicCurve_CellDissection_*` rows
(`exists_loop_pathIntegral_eq_sum_cycle_mul_edgeInt`, `1,240` lines, and
`intervalIntegral_bdryIntegrand_neg_eq_neg_edgeInt`, `858` lines), ported whole.  The
pin's files share a preamble: the chart-coordinate helpers (`Cell.U`, the
`coeffIn`-reads-the-differential law, `coeff_apply_self`, `coeff_mul_deriv`), the loop
`γ = c + r φ e^{iφ}` with its velocity and its arc-wise regularity, and the arc bookkeeping
(`gθ`/`gθd`, `arc_twin`).  The pin's other rows already landed those analytic facts here
and in `LocalCalculus.lean`; this block keeps the pin's names but reuses the landed
statements:

* the loop helpers are the landed `RadialResidue` ones (`γ`, `γ'`, `γd`, `γ'_eq_γd`,
  `continuous_γ`, `continuous_γd`, `hasDerivAt_γ`, `γ_mem_K`) — same file, so no copies;
* `coeffIn`'s local calculus is `LocalCalculus.lean`'s `local_inverse` and `coeff_eq_near`,
  promoted out of `CellCoeffProof` (they are this pin file's own `CellCoeff` block);
* the pin's `rd` is `RadialGreen.radialDeriv`, and the pin's `ψd` (`edge_pair`'s clamped
  derivative of the reversal `ψ`) is the same function, taken with `ContDiffOn ℝ 1` and
  inlined in `edge_pair` rather than carried as a second name;
* `evalAt_zero'` is the landed `Place.evalAt_zero`.

Every other name, statement and proof step is the pin's; in particular no binder in the
pin's two files is named `π` (they use `π` only as the term `Real.pi`), so the work order's
`π → pi` rule finds no site in this set. -/

/-! ### Paths, edges and walks

The pin's `Part_loops` and `Part_cycles`: the primitive calculus along paths (the pin's
`CellPeriods.Prim` block, carried here rather than borrowed because
`AbelJacobi/PathIntegralCalculus.lean` keeps its own copy `private` and outside this
module), the edge paths `arcPath`/`edgePath` of the dissection with the edge integral as
their path integral, the walk induction that realises any `ReflTransGen` walk of the
edge tree by a path on the skeleton with an integer edge multiplicities vector, and the
cycle bookkeeping (`Flow`, `flow_eq_of_chain`) that identifies the pin's `Z j` with
`δ_j + c`. -/

namespace CellPeriods

open Complex MeasureTheory Set Filter intervalIntegral
open scoped Real Topology Interval Manifold ContDiff

section Prim

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

theorem sub_eq_sub_of_isPrimitiveAlong {θ : Ω[F⁄ℂ]} {P Q : Place ℂ F} {γ : Path P Q}
    {g g' : unitInterval → ℂ} (hg : IsPrimitiveAlong θ γ g) (hg' : IsPrimitiveAlong θ γ g')
    (t : unitInterval) : g t - g' t = g 0 - g' 0 := by
  have hloc : IsLocallyConstant (fun s => g s - g' s) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
    obtain ⟨Φ, hΦ, hgΦ⟩ := hg t₀
    obtain ⟨Φ', hΦ', hgΦ'⟩ := hg' t₀
    set z₀ : ℂ := extChartAt 𝓘(ℂ, ℂ) (γ t₀) (γ t₀) with hz₀
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΦ.and hΦ')
    have hconst : ∀ z ∈ Metric.ball z₀ r, Φ z - Φ' z = Φ z₀ - Φ' z₀ := by
      intro z hz
      have hd : ∀ w ∈ Metric.ball z₀ r, HasDerivAt (fun u => Φ u - Φ' u) 0 w := by
        intro w hw
        have h__af := (hball w hw).1.sub (hball w hw).2
        simp at h__af
        exact h__af
      exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected
        (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => (hd w hw).deriv) hz (Metric.mem_ball_self hr)
    have hcont : ContinuousAt (fun s : unitInterval => extChartAt 𝓘(ℂ, ℂ) (γ t₀) (γ s)) t₀ :=
      (continuousAt_extChartAt (I := 𝓘(ℂ, ℂ)) (γ t₀)).comp γ.continuous.continuousAt
    have hin : ∀ᶠ s in 𝓝 t₀, extChartAt 𝓘(ℂ, ℂ) (γ t₀) (γ s) ∈ Metric.ball z₀ r :=
      hcont (Metric.ball_mem_nhds z₀ hr)
    filter_upwards [hin, hgΦ, hgΦ'] with s hs hs1 hs2
    have h0 : g t₀ - g' t₀ = Φ z₀ - Φ' z₀ := by
      rw [hgΦ.self_of_nhds, hgΦ'.self_of_nhds]
    rw [hs1, hs2, hconst _ hs, h0]
  exact hloc.apply_eq_of_preconnectedSpace (x := t) (y := 0)

theorem pathIntegral_eq_of_isPrimitiveAlong {θ : Ω[F⁄ℂ]} {P Q : Place ℂ F} {γ : Path P Q}
    {g : unitInterval → ℂ} (hg : IsPrimitiveAlong θ γ g) : pathIntegral θ γ = g 1 - g 0 := by
  classical
  have h : ∃ g, IsPrimitiveAlong θ γ g := ⟨g, hg⟩
  rw [pathIntegral_def, dite_eq_left h]
  have := sub_eq_sub_of_isPrimitiveAlong h.choose_spec hg 1
  linear_combination this

theorem eventually_sub_eq {Φ₁ Φ₂ f : ℂ → ℂ} {z₀ : ℂ}
    (h₁ : ∀ᶠ z in 𝓝 z₀, HasDerivAt Φ₁ (f z) z)
    (h₂ : ∀ᶠ z in 𝓝 z₀, HasDerivAt Φ₂ (f z) z) :
    ∀ᶠ z in 𝓝 z₀, Φ₂ z - Φ₁ z = Φ₂ z₀ - Φ₁ z₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h₁.and h₂)
  have hd : ∀ w ∈ Metric.ball z₀ r, HasDerivAt (fun u => Φ₂ u - Φ₁ u) 0 w := fun w hw => by
    have h__af := (hball w hw).2.sub (hball w hw).1
    simp at h__af
    exact h__af
  filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hz (Metric.mem_ball_self hr)

theorem isPrimitiveAlong_const_refl {θ : Ω[F⁄ℂ]} {P : Place ℂ F} {g : unitInterval → ℂ}
    (hg : IsPrimitiveAlong θ (Path.refl P) g) (c : ℂ) :
    IsPrimitiveAlong θ (Path.refl P) (fun _ => c) := by
  intro t₀
  obtain ⟨Φ, hΦ, -⟩ := hg t₀
  refine ⟨fun z => Φ z - Φ (extChartAt 𝓘(ℂ, ℂ) P P) + c, ?_, ?_⟩
  · filter_upwards [hΦ] with z hz
    simpa using (hz.sub_const (Φ (extChartAt 𝓘(ℂ, ℂ) P P))).add_const c
  · exact Filter.Eventually.of_forall fun t => by simp

theorem pathIntegral_refl {θ : Ω[F⁄ℂ]} {P : Place ℂ F}
    (h : ∃ g, IsPrimitiveAlong θ (Path.refl P) g) : pathIntegral θ (Path.refl P) = 0 := by
  obtain ⟨g, hg⟩ := h
  rw [pathIntegral_eq_of_isPrimitiveAlong (isPrimitiveAlong_const_refl hg 0), sub_self]

theorem isPrimitiveAlong_symm {θ : Ω[F⁄ℂ]} {P Q : Place ℂ F} {γ : Path P Q}
    {g : unitInterval → ℂ} (hg : IsPrimitiveAlong θ γ g) :
    IsPrimitiveAlong θ γ.symm (fun t => g (unitInterval.symm t)) := by
  intro t₀
  obtain ⟨Φ, hΦ, hgΦ⟩ := hg (unitInterval.symm t₀)
  refine ⟨Φ, hΦ, ?_⟩
  have hc : Tendsto (fun t : unitInterval => unitInterval.symm t) (𝓝 t₀)
      (𝓝 (unitInterval.symm t₀)) :=
    unitInterval.continuous_symm.continuousAt
  exact hc.eventually hgΦ

theorem pathIntegral_symm {θ : Ω[F⁄ℂ]} {P Q : Place ℂ F} {γ : Path P Q}
    (h : ∃ g, IsPrimitiveAlong θ γ g) : pathIntegral θ γ.symm = -pathIntegral θ γ := by
  obtain ⟨g, hg⟩ := h
  rw [pathIntegral_eq_of_isPrimitiveAlong (isPrimitiveAlong_symm hg),
    pathIntegral_eq_of_isPrimitiveAlong hg, unitInterval.symm_one, unitInterval.symm_zero]
  ring

noncomputable def dbl (t : unitInterval) : unitInterval := projIcc 0 1 zero_le_one (2 * t)

noncomputable def dbl' (t : unitInterval) : unitInterval := projIcc 0 1 zero_le_one (2 * t - 1)

theorem continuous_dbl : Continuous (dbl : unitInterval → unitInterval) :=
  continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)

theorem continuous_dbl' : Continuous (dbl' : unitInterval → unitInterval) :=
  continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)

omit [ChartedSpace ℂ (Place ℂ F)] in
theorem trans_apply_of_le {P Q R : Place ℂ F} (γ : Path P Q) (γ' : Path Q R) (t : unitInterval)
    (ht : (t : ℝ) ≤ 1 / 2) : (γ.trans γ') t = γ (dbl t) := by
  rw [Path.trans_apply, dite_eq_left ht, dbl, projIcc_of_mem]

omit [ChartedSpace ℂ (Place ℂ F)] in
theorem trans_apply_of_not_le {P Q R : Place ℂ F} (γ : Path P Q) (γ' : Path Q R)
    (t : unitInterval) (ht : ¬ (t : ℝ) ≤ 1 / 2) : (γ.trans γ') t = γ' (dbl' t) := by
  rw [Path.trans_apply, dite_eq_right ht, dbl', projIcc_of_mem]

theorem dbl_zero : dbl 0 = 0 := by
  apply Subtype.ext; simp [dbl]

theorem dbl'_one : dbl' 1 = 1 := by
  apply Subtype.ext; norm_num [dbl']

theorem dbl_half (t : unitInterval) (ht : (t : ℝ) = 1 / 2) : dbl t = 1 := by
  apply Subtype.ext; rw [dbl, ht]; norm_num

theorem dbl'_half (t : unitInterval) (ht : (t : ℝ) = 1 / 2) : dbl' t = 0 := by
  apply Subtype.ext; rw [dbl', ht]; norm_num

noncomputable def transPrim (g g' : unitInterval → ℂ) (t : unitInterval) : ℂ :=
  if (t : ℝ) ≤ 1 / 2 then g (dbl t) else g 1 - g' 0 + g' (dbl' t)

theorem isPrimitiveAlong_trans {θ : Ω[F⁄ℂ]} {P Q R : Place ℂ F} {γ : Path P Q} {γ' : Path Q R}
    {g g' : unitInterval → ℂ} (hg : IsPrimitiveAlong θ γ g) (hg' : IsPrimitiveAlong θ γ' g') :
    IsPrimitiveAlong θ (γ.trans γ') (transPrim g g') := by
  intro t₀
  rcases lt_trichotomy (t₀ : ℝ) (1 / 2) with hlt | heq | hgt
  ·
    obtain ⟨Φ, hΦ, hgΦ⟩ := hg (dbl t₀)
    refine ⟨Φ, by rw [trans_apply_of_le γ γ' t₀ hlt.le]; exact hΦ, ?_⟩
    have E1 : ∀ᶠ t : unitInterval in 𝓝 t₀, (t : ℝ) < 1 / 2 :=
      (isOpen_lt continuous_subtype_val continuous_const).mem_nhds hlt
    have E2 := (continuous_dbl.continuousAt (x := t₀)).eventually hgΦ
    filter_upwards [E1, E2] with t h1 h2
    rw [trans_apply_of_le γ γ' t₀ hlt.le, trans_apply_of_le γ γ' t h1.le, transPrim, ite_eq_left h1.le]
    exact h2
  ·
    have ht₀ : (γ.trans γ') t₀ = Q := by
      rw [trans_apply_of_le γ γ' t₀ heq.le, dbl_half t₀ heq, γ.target]
    obtain ⟨Φ₁, hΦ₁, hg₁⟩ := hg 1
    obtain ⟨Φ₂, hΦ₂, hg₂⟩ := hg' 0
    rw [γ.target] at hΦ₁ hg₁
    rw [γ'.source] at hΦ₂ hg₂
    set z₀ := extChartAt 𝓘(ℂ, ℂ) Q Q with hz₀
    have hc := eventually_sub_eq hΦ₁ hΦ₂
    have hv₁ : g 1 = Φ₁ z₀ := by rw [hg₁.self_of_nhds, γ.target]
    have hv₂ : g' 0 = Φ₂ z₀ := by rw [hg₂.self_of_nhds, γ'.source]
    refine ⟨Φ₁, by rw [ht₀]; exact hΦ₁, ?_⟩
    rw [ht₀]
    have hd : Tendsto (dbl : unitInterval → unitInterval) (𝓝 t₀) (𝓝 1) := by
      have h := continuous_dbl.continuousAt (x := t₀)
      rwa [ContinuousAt, dbl_half t₀ heq] at h
    have hd' : Tendsto (dbl' : unitInterval → unitInterval) (𝓝 t₀) (𝓝 0) := by
      have h := continuous_dbl'.continuousAt (x := t₀)
      rwa [ContinuousAt, dbl'_half t₀ heq] at h
    have E1 := hd.eventually hg₁
    have E2 := hd'.eventually hg₂
    have hw : Tendsto (fun t : unitInterval => extChartAt 𝓘(ℂ, ℂ) Q (γ' (dbl' t))) (𝓝 t₀) (𝓝 z₀) := by
      have h1 : Tendsto (fun s : unitInterval => γ' s) (𝓝 0) (𝓝 Q) := by
        have h := γ'.continuous.continuousAt (x := 0)
        rwa [ContinuousAt, γ'.source] at h
      exact ((continuousAt_extChartAt (I := 𝓘(ℂ, ℂ)) Q).tendsto.comp (h1.comp hd'))
    have E3 := hw.eventually hc
    filter_upwards [E1, E2, E3] with t e1 e2 e3
    by_cases hle : (t : ℝ) ≤ 1 / 2
    · rw [trans_apply_of_le γ γ' t hle, transPrim, ite_eq_left hle]
      exact e1
    · rw [trans_apply_of_not_le γ γ' t hle, transPrim, ite_eq_right hle, e2, hv₁, hv₂]
      linear_combination e3
  ·
    have hnot : ¬ (t₀ : ℝ) ≤ 1 / 2 := not_le.2 hgt
    obtain ⟨Φ, hΦ, hgΦ⟩ := hg' (dbl' t₀)
    refine ⟨fun z => g 1 - g' 0 + Φ z, ?_, ?_⟩
    · rw [trans_apply_of_not_le γ γ' t₀ hnot]
      filter_upwards [hΦ] with z hz
      exact hz.const_add _
    · have E1 : ∀ᶠ t : unitInterval in 𝓝 t₀, (1 / 2 : ℝ) < t :=
        (isOpen_lt continuous_const continuous_subtype_val).mem_nhds hgt
      have E2 := (continuous_dbl'.continuousAt (x := t₀)).eventually hgΦ
      filter_upwards [E1, E2] with t h1 h2
      rw [trans_apply_of_not_le γ γ' t₀ hnot, trans_apply_of_not_le γ γ' t (not_le.2 h1),
        transPrim, ite_eq_right (not_le.2 h1), h2]

theorem pathIntegral_trans {θ : Ω[F⁄ℂ]} {P Q R : Place ℂ F} {γ : Path P Q} {γ' : Path Q R}
    (h : ∃ g, IsPrimitiveAlong θ γ g) (h' : ∃ g', IsPrimitiveAlong θ γ' g') :
    pathIntegral θ (γ.trans γ') = pathIntegral θ γ + pathIntegral θ γ' := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  rw [pathIntegral_eq_of_isPrimitiveAlong (isPrimitiveAlong_trans hg hg'),
    pathIntegral_eq_of_isPrimitiveAlong hg, pathIntegral_eq_of_isPrimitiveAlong hg']
  have h0 : transPrim g g' 0 = g 0 := by
    rw [transPrim, ite_eq_left (by norm_num), dbl_zero]
  have h1 : transPrim g g' 1 = g 1 - g' 0 + g' 1 := by
    rw [transPrim, ite_eq_right (by norm_num), dbl'_one]
  rw [h0, h1]
  ring

theorem exists_isPrimitiveAlong_trans {θ : Ω[F⁄ℂ]} {P Q R : Place ℂ F} {γ : Path P Q}
    {γ' : Path Q R} (h : ∃ g, IsPrimitiveAlong θ γ g) (h' : ∃ g', IsPrimitiveAlong θ γ' g') :
    ∃ G, IsPrimitiveAlong θ (γ.trans γ') G := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  exact ⟨_, isPrimitiveAlong_trans hg hg'⟩

theorem exists_isPrimitiveAlong_symm {θ : Ω[F⁄ℂ]} {P Q : Place ℂ F} {γ : Path P Q}
    (h : ∃ g, IsPrimitiveAlong θ γ g) : ∃ G, IsPrimitiveAlong θ γ.symm G := by
  obtain ⟨g, hg⟩ := h
  exact ⟨_, isPrimitiveAlong_symm hg⟩

end Prim

/-! ### The edge path of a dissection arc -/

section EdgePath

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

theorem continuous_bdry (C : AlgebraicCurve.Cell F) : Continuous C.bdry :=
  C.ζ.continuousOn_symm.comp_continuous (continuous_γ C.R.hcont)
    fun s => C.hUt (C.hKU (loop_mem_K C.R s))

noncomputable def arcParam (R : AlgebraicCurve.RadialRegion) (k : Fin R.N) (t : ℝ) : ℝ :=
  R.φs k.castSucc + t * (R.φs k.succ - R.φs k.castSucc)

theorem arcParam_mem (R : AlgebraicCurve.RadialRegion) (k : Fin R.N) (t : unitInterval) :
    arcParam R k t ∈ R.arcIcc k := by
  have hab := arc_lt R k
  obtain ⟨ht0, ht1⟩ := t.2
  simp only [arcParam, AlgebraicCurve.RadialRegion.arcIcc, mem_Icc]
  constructor <;> nlinarith

theorem arcParam_mem_Ioo (R : AlgebraicCurve.RadialRegion) (k : Fin R.N) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : arcParam R k t ∈ Ioo (R.φs k.castSucc) (R.φs k.succ) := by
  have hab := arc_lt R k
  simp only [arcParam, mem_Ioo]
  constructor <;> nlinarith [ht.1, ht.2]

theorem hasDerivAt_arcParam (R : AlgebraicCurve.RadialRegion) (k : Fin R.N) (t : ℝ) :
    HasDerivAt (arcParam R k) (R.φs k.succ - R.φs k.castSucc) t := by
  unfold arcParam
  simpa using ((hasDerivAt_id t).mul_const (R.φs k.succ - R.φs k.castSucc)).const_add
    (R.φs k.castSucc)

noncomputable def arcPath (C : AlgebraicCurve.Cell F) (k : Fin C.R.N) :
    Path (C.bdry (C.R.φs k.castSucc)) (C.bdry (C.R.φs k.succ)) where
  toFun t := C.bdry (arcParam C.R k t)
  continuous_toFun := by
    refine (continuous_bdry _).comp ?_
    unfold arcParam
    fun_prop
  source' := by simp [arcParam]
  target' := by simp [arcParam]

theorem arcPath_mem_arc (C : AlgebraicCurve.Cell F) (k : Fin C.R.N) (t : unitInterval) :
    arcPath C k t ∈ C.arc k :=
  ⟨_, ⟨_, arcParam_mem C.R k t, rfl⟩, rfl⟩

theorem vert_fst_eq (𝒟 : AlgebraicCurve.CellDissection F) (e : 𝒟.ιE) :
    𝒟.vert (𝒟.ends e).1 = (𝒟.cell (arcOf 𝒟 (e, true)).1).bdry
      ((𝒟.cell (arcOf 𝒟 (e, true)).1).R.φs (arcOf 𝒟 (e, true)).2.castSucc) := by
  have h := (𝒟.arc_ends (arcOf 𝒟 (e, true)).1 (arcOf 𝒟 (e, true)).2).1
  rw [side_arcOf] at h
  simp only [ite_true] at h
  exact h.symm

theorem vert_snd_eq (𝒟 : AlgebraicCurve.CellDissection F) (e : 𝒟.ιE) :
    𝒟.vert (𝒟.ends e).2 = (𝒟.cell (arcOf 𝒟 (e, true)).1).bdry
      ((𝒟.cell (arcOf 𝒟 (e, true)).1).R.φs (arcOf 𝒟 (e, true)).2.succ) := by
  have h := (𝒟.arc_ends (arcOf 𝒟 (e, true)).1 (arcOf 𝒟 (e, true)).2).2
  rw [side_arcOf] at h
  simp only [ite_true] at h
  exact h.symm

noncomputable def edgePath (𝒟 : AlgebraicCurve.CellDissection F) (e : 𝒟.ιE) :
    Path (𝒟.vert (𝒟.ends e).1) (𝒟.vert (𝒟.ends e).2) :=
  (arcPath (𝒟.cell (arcOf 𝒟 (e, true)).1) (arcOf 𝒟 (e, true)).2).cast (vert_fst_eq 𝒟 e)
    (vert_snd_eq 𝒟 e)

theorem edgePath_mem_arc (𝒟 : AlgebraicCurve.CellDissection F) (e : 𝒟.ιE) (t : unitInterval) :
    edgePath 𝒟 e t ∈ (𝒟.cell (arcOf 𝒟 (e, true)).1).arc (arcOf 𝒟 (e, true)).2 :=
  arcPath_mem_arc _ _ t

end EdgePath

/-! ### The path integral along an arc is the edge integral -/

section EdgeIntegral

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

variable
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
theorem IsPrimitiveAlong.continuousAt' {θ : Ω[F⁄ℂ]} {P Q : Place ℂ F} {γ : Path P Q}
    {g : unitInterval → ℂ} (hg : IsPrimitiveAlong θ γ g) (t₀ : unitInterval) :
    ContinuousAt g t₀ := by
  obtain ⟨Φ, hΦ, hgΦ⟩ := hg t₀
  have h2 : ContinuousAt (fun t => extChartAt 𝓘(ℂ, ℂ) (γ t₀) (γ t)) t₀ :=
    (continuousAt_extChartAt (I := 𝓘(ℂ, ℂ)) (γ t₀)).comp γ.continuous.continuousAt
  have h1 : ContinuousAt (fun t => Φ (extChartAt 𝓘(ℂ, ℂ) (γ t₀) (γ t))) t₀ :=
    ContinuousAt.comp (g := Φ) (hΦ.self_of_nhds.continuousAt) h2
  exact h1.congr_of_eventuallyEq hgΦ

include hfg hF in
theorem pathIntegral_arcPath (C : AlgebraicCurve.Cell F) (k : Fin C.R.N) {θ : Ω[F⁄ℂ]}
    (hθ : ∀ s ∈ C.R.arcIcc k, 0 ≤ (C.bdry s).ordDifferential θ) :
    (∃ g, IsPrimitiveAlong θ (arcPath C k) g) ∧
      pathIntegral θ (arcPath C k) = ∫ s in (C.R.φs k.castSucc)..(C.R.φs k.succ), gθ C θ s := by
  have hab : C.R.φs k.castSucc < C.R.φs k.succ := arc_lt C.R k

  have hreg : ∀ t : unitInterval, 0 ≤ ((arcPath C k) t).ordDifferential θ :=
    fun t => hθ _ (arcParam_mem C.R k t)
  obtain ⟨⟨g, hg⟩, -⟩ :=
    AlgebraicCurve.exists_isPrimitiveAlong_of_forall_ordDifferential_nonneg F hfg hF θ
      (arcPath C k) hreg
  refine ⟨⟨g, hg⟩, ?_⟩
  rw [pathIntegral_eq_of_isPrimitiveAlong hg]

  set G : ℝ → ℂ := fun t => g (projIcc 0 1 zero_le_one t) with hG
  have hGc : ContinuousOn G (Icc 0 1) := by
    refine Continuous.continuousOn ?_
    exact (continuous_iff_continuousAt.2 fun t => IsPrimitiveAlong.continuousAt' hg t).comp
      continuous_projIcc

  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt G
      (gθd C k θ (arcParam C.R k t) * (((C.R.φs k.succ - C.R.φs k.castSucc : ℝ) : ℂ))) t := by
    intro t ht
    set tI : unitInterval := ⟨t, ht.1.le, ht.2.le⟩ with htI
    have hs₀I : arcParam C.R k t ∈ Ioo (C.R.φs k.castSucc) (C.R.φs k.succ) :=
      arcParam_mem_Ioo C.R k ht
    obtain ⟨Φ, hΦ, hgΦ⟩ := hg tI
    have hQt : (arcPath C k) tI = C.bdry (arcParam C.R k t) := rfl
    rw [hQt] at hΦ
    obtain ⟨hQs, hζQ⟩ := bdry_mem C (arcParam C.R k t)

    have hz : HasDerivAt (fun u : ℝ => C.R.loop (arcParam C.R k u))
        (C.R.loop' (arcParam C.R k t) * (((C.R.φs k.succ - C.R.φs k.castSucc : ℝ) : ℂ))) t := by
      have h1 : HasDerivAt C.R.loop (C.R.loop' (arcParam C.R k t)) (arcParam C.R k t) := by
        rw [loop_eq, loop'_eq]; exact hasDerivAt_γ hab (C.R.hC2 k) hs₀I
      refine (h1.scomp t (hasDerivAt_arcParam C.R k t)).congr_deriv ?_
      rw [Complex.real_smul, mul_comm]
    obtain ⟨hW, hW'⟩ := coeff_mul_deriv C.ζ hQs (C.analytic _ hQs) (C.deriv_ne _ hQs) θ hz
      hζQ.symm

    have hproj : Tendsto (fun u : ℝ => projIcc 0 1 zero_le_one u) (𝓝 t) (𝓝 tI) := by
      have := continuous_projIcc (h := zero_le_one (α := ℝ)) |>.continuousAt (x := t)
      rwa [ContinuousAt, projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2.le⟩] at this
    have hnear : ∀ᶠ u in 𝓝 t, G u =
        Φ ((extChartAt 𝓘(ℂ, ℂ) (C.bdry (arcParam C.R k t)) ∘ C.ζ.symm ∘
          fun u : ℝ => C.R.loop (arcParam C.R k u)) u) := by
      filter_upwards [hproj.eventually hgΦ, Ioo_mem_nhds ht.1 ht.2] with u hu huI
      have hu' : g (projIcc 0 1 zero_le_one u) = Φ (extChartAt 𝓘(ℂ, ℂ) ((arcPath C k) tI)
          (arcPath C k (projIcc 0 1 zero_le_one u))) := hu
      rw [hG]
      show g (projIcc 0 1 zero_le_one u) = _
      rw [hu', projIcc_of_mem zero_le_one ⟨huI.1.le, huI.2.le⟩]
      rfl
    have hΦ' : HasDerivAt Φ ((C.bdry (arcParam C.R k t)).readDifferential θ
        (extChartAt 𝓘(ℂ, ℂ) (C.bdry (arcParam C.R k t)) (C.bdry (arcParam C.R k t))))
        ((extChartAt 𝓘(ℂ, ℂ) (C.bdry (arcParam C.R k t)) ∘ C.ζ.symm ∘
          fun u : ℝ => C.R.loop (arcParam C.R k u)) t) :=
      hΦ.self_of_nhds
    have hcomp := hΦ'.comp t hW
    refine (hcomp.congr_of_eventuallyEq hnear).congr_deriv ?_
    have hgθ : gθd C k θ (arcParam C.R k t) =
        coeffIn C.ζ θ (C.R.loop (arcParam C.R k t)) * C.R.loop' (arcParam C.R k t) := by
      rw [← gθ_eq_gθd C k θ hs₀I]; rfl
    rw [hgθ, mul_assoc, hW']

  have hcont' : ContinuousOn (fun t => gθd C k θ (arcParam C.R k t) *
      (((C.R.φs k.succ - C.R.φs k.castSucc : ℝ) : ℂ))) (Icc 0 1) := by
    have h1 : ContinuousOn (gθd C k θ) (Icc (C.R.φs k.castSucc) (C.R.φs k.succ)) :=
      continuousOn_gθd hfg hF C k hθ
    refine (h1.comp (by unfold arcParam; fun_prop) fun t ht => ?_).mul continuousOn_const
    exact arcParam_mem C.R k ⟨t, ht⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hGc hderiv
    ((hcont'.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable)
  have hG0 : G 0 = g 0 := by
    simp only [hG, projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)]; rfl
  have hG1 : G 1 = g 1 := by
    simp only [hG, projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one)]; rfl
  rw [← hG0, ← hG1, ← hftc]

  have hsub : (∫ t in (0 : ℝ)..1, gθd C k θ (arcParam C.R k t) *
      (((C.R.φs k.succ - C.R.φs k.castSucc : ℝ) : ℂ))) =
      ∫ s in (C.R.φs k.castSucc)..(C.R.φs k.succ), gθd C k θ s := by
    have h1 : (∫ t in (0 : ℝ)..1, gθd C k θ (arcParam C.R k t) *
        (((C.R.φs k.succ - C.R.φs k.castSucc : ℝ) : ℂ))) =
        (((C.R.φs k.succ - C.R.φs k.castSucc : ℝ) : ℂ)) * ∫ t in (0 : ℝ)..1,
          gθd C k θ ((C.R.φs k.succ - C.R.φs k.castSucc) * t + C.R.φs k.castSucc) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [arcParam]
      ring_nf
    rw [h1, intervalIntegral.integral_comp_mul_add (fun s => gθd C k θ s) (sub_ne_zero.2 hab.ne')]
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, Complex.real_smul, ofReal_inv]
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast sub_ne_zero.2 hab.ne'), one_mul]
  rw [hsub]
  obtain ⟨-, hI⟩ := arc_twin hab (continuousOn_gθd hfg hF C k hθ) (H := gθ C θ)
    fun s hs => gθ_eq_gθd C k θ hs
  exact hI.symm

include hfg hF in
theorem pathIntegral_edgePath (𝒟 : AlgebraicCurve.CellDissection F) (e : 𝒟.ιE) {θ : Ω[F⁄ℂ]}
    (hθ : ∀ s ∈ (𝒟.cell (arcOf 𝒟 (e, true)).1).R.arcIcc (arcOf 𝒟 (e, true)).2,
      0 ≤ ((𝒟.cell (arcOf 𝒟 (e, true)).1).bdry s).ordDifferential θ) :
    (∃ g, IsPrimitiveAlong θ (edgePath 𝒟 e) g) ∧
      pathIntegral θ (edgePath 𝒟 e) = edgeInt 𝒟 θ e := by
  obtain ⟨⟨g, hg⟩, h2⟩ := pathIntegral_arcPath hfg hF (𝒟.cell (arcOf 𝒟 (e, true)).1)
    (arcOf 𝒟 (e, true)).2 hθ
  exact ⟨⟨g, hg⟩, h2⟩

end EdgeIntegral

/-! ### Realising a walk of the tree by a path on the skeleton -/

section Walks

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

variable
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))

abbrev _root_.CellPeriods.skeleton (𝒟 : AlgebraicCurve.CellDissection F) :
    Set (Place ℂ F) := 𝒟.skeleton

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
theorem edgePath_mem_skeleton (𝒟 : AlgebraicCurve.CellDissection F) (e : 𝒟.ιE) (t : unitInterval) :
    edgePath 𝒟 e t ∈ skeleton 𝒟 :=
  mem_iUnion.2 ⟨arcOf 𝒟 (e, true), edgePath_mem_arc 𝒟 e t⟩

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
theorem vert_mem_skeleton (𝒟 : AlgebraicCurve.CellDissection F) (e : 𝒟.ιE) :
    𝒟.vert (𝒟.ends e).1 ∈ skeleton 𝒟 ∧ 𝒟.vert (𝒟.ends e).2 ∈ skeleton 𝒟 := by
  constructor
  · rw [← (edgePath 𝒟 e).source]; exact edgePath_mem_skeleton 𝒟 e 0
  · rw [← (edgePath 𝒟 e).target]; exact edgePath_mem_skeleton 𝒟 e 1

def RegOnSkeleton (𝒟 : AlgebraicCurve.CellDissection F) (θ : Ω[F⁄ℂ]) : Prop :=
  ∀ x ∈ skeleton 𝒟, 0 ≤ x.ordDifferential θ

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
theorem pathIntegral_cast {θ : Ω[F⁄ℂ]} {P Q P' Q' : Place ℂ F} (γ : Path P Q) (hP : P' = P)
    (hQ : Q' = Q) : pathIntegral θ (γ.cast hP hQ) = pathIntegral θ γ := by
  subst hP; subst hQ; rfl

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
theorem exists_isPrimitiveAlong_cast {θ : Ω[F⁄ℂ]} {P Q P' Q' : Place ℂ F} (γ : Path P Q)
    (hP : P' = P) (hQ : Q' = Q) (h : ∃ g, IsPrimitiveAlong θ γ g) :
    ∃ g, IsPrimitiveAlong θ (γ.cast hP hQ) g := by
  subst hP; subst hQ; exact h

include hfg hF in
theorem exists_path_of_walk (𝒟 : AlgebraicCurve.CellDissection F) (𝒯 : Finset 𝒟.ιE)
    {u v : 𝒟.ιV} (hu : 𝒟.vert u ∈ skeleton 𝒟)
    (h : Relation.ReflTransGen
      (fun a b : 𝒟.ιV => ∃ e ∈ 𝒯, 𝒟.ends e = (a, b) ∨ 𝒟.ends e = (b, a)) u v) :
    ∃ (p : Path (𝒟.vert u) (𝒟.vert v)) (c : 𝒟.ιE → ℤ),
      (∀ t, p t ∈ skeleton 𝒟) ∧ (∀ e ∉ 𝒯, c e = 0) ∧
      (∀ w : 𝒟.ιV, (∑ e with (𝒟.ends e).2 = w, c e) - (∑ e with (𝒟.ends e).1 = w, c e) =
        (if w = v then 1 else 0) - (if w = u then 1 else 0)) ∧
      ∀ θ : Ω[F⁄ℂ], RegOnSkeleton 𝒟 θ →
        (∃ g, IsPrimitiveAlong θ p g) ∧
          pathIntegral θ p = ∑ e, (c e : ℂ) * edgeInt 𝒟 θ e := by
  classical
  induction h with
  | refl =>
    refine ⟨Path.refl _, 0, fun t => hu, fun e _ => rfl, fun w => by simp, fun θ hθ => ?_⟩
    have hprim : ∃ g, IsPrimitiveAlong θ (Path.refl (𝒟.vert u)) g :=
      (AlgebraicCurve.exists_isPrimitiveAlong_of_forall_ordDifferential_nonneg F hfg hF θ
        (Path.refl (𝒟.vert u)) fun _ => hθ _ hu).1
    refine ⟨hprim, ?_⟩
    rw [pathIntegral_refl hprim]
    simp
  | @tail b w _ hbw ih =>
    obtain ⟨p, c, hps, hcT, hbd, hint⟩ := ih
    obtain ⟨e, he𝒯, he⟩ := hbw

    have hedge : ∀ θ : Ω[F⁄ℂ], RegOnSkeleton 𝒟 θ →
        (∃ g, IsPrimitiveAlong θ (edgePath 𝒟 e) g) ∧
          pathIntegral θ (edgePath 𝒟 e) = edgeInt 𝒟 θ e := fun θ hθ =>
      pathIntegral_edgePath hfg hF 𝒟 e fun s hs => hθ _
        (mem_iUnion.2 ⟨arcOf 𝒟 (e, true), _, ⟨s, hs, rfl⟩, rfl⟩)
    rcases he with he | he
    ·
      have h1 : 𝒟.vert b = 𝒟.vert (𝒟.ends e).1 := by rw [he]
      have h2 : 𝒟.vert w = 𝒟.vert (𝒟.ends e).2 := by rw [he]
      set q : Path (𝒟.vert b) (𝒟.vert w) := (edgePath 𝒟 e).cast h1 h2 with hq
      refine ⟨p.trans q, fun f => c f + (if f = e then 1 else 0), ?_, ?_, ?_, ?_⟩
      · intro t
        have ht : (p.trans q) t ∈ range (p.trans q) := mem_range_self t
        rw [Path.trans_range] at ht
        rcases ht with ⟨t', ht'⟩ | ⟨t', ht'⟩
        · rw [← ht']; exact hps t'
        · rw [← ht']; exact edgePath_mem_skeleton 𝒟 e t'
      · intro f hf
        show c f + (if f = e then 1 else 0) = 0
        rw [hcT f hf, ite_eq_right (fun h => hf (by rw [h]; exact he𝒯)), add_zero]
      · intro x
        have hb := hbd x
        have hhd : (𝒟.ends e).2 = w := by rw [he]
        have htl : (𝒟.ends e).1 = b := by rw [he]
        have h1 : (∑ f with (𝒟.ends f).2 = x, (c f + if f = e then (1 : ℤ) else 0)) =
            (∑ f with (𝒟.ends f).2 = x, c f) + if w = x then 1 else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhd]
        have h2 : (∑ f with (𝒟.ends f).1 = x, (c f + if f = e then (1 : ℤ) else 0)) =
            (∑ f with (𝒟.ends f).1 = x, c f) + if b = x then 1 else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, htl]
        show (∑ f with (𝒟.ends f).2 = x, (c f + if f = e then (1 : ℤ) else 0)) -
          (∑ f with (𝒟.ends f).1 = x, (c f + if f = e then (1 : ℤ) else 0)) = _
        simp only [@eq_comm _ w x] at h1
        simp only [@eq_comm _ b x] at h2
        rw [h1, h2]
        split_ifs at hb ⊢ <;> linarith
      · intro θ hθ
        obtain ⟨hp1, hp2⟩ := hint θ hθ
        obtain ⟨hq1, hq2⟩ := hedge θ hθ
        have hq1' : ∃ g, IsPrimitiveAlong θ q g := exists_isPrimitiveAlong_cast _ h1 h2 hq1
        refine ⟨exists_isPrimitiveAlong_trans hp1 hq1', ?_⟩
        rw [pathIntegral_trans hp1 hq1', hp2, hq, pathIntegral_cast, hq2]
        have : ∀ f, (((c f + if f = e then (1 : ℤ) else 0 : ℤ) : ℂ)) * edgeInt 𝒟 θ f =
            (c f : ℂ) * edgeInt 𝒟 θ f + if f = e then edgeInt 𝒟 θ f else 0 := by
          intro f; split_ifs <;> push_cast <;> ring
        simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ·
      have h1 : 𝒟.vert w = 𝒟.vert (𝒟.ends e).1 := by rw [he]
      have h2 : 𝒟.vert b = 𝒟.vert (𝒟.ends e).2 := by rw [he]
      set q : Path (𝒟.vert b) (𝒟.vert w) := ((edgePath 𝒟 e).cast h1 h2).symm with hq
      refine ⟨p.trans q, fun f => c f - (if f = e then 1 else 0), ?_, ?_, ?_, ?_⟩
      · intro t
        have ht : (p.trans q) t ∈ range (p.trans q) := mem_range_self t
        rw [Path.trans_range] at ht
        rcases ht with ⟨t', ht'⟩ | ⟨t', ht'⟩
        · rw [← ht']; exact hps t'
        · rw [← ht', hq]
          have : ((edgePath 𝒟 e).cast h1 h2).symm t' ∈ range ((edgePath 𝒟 e).cast h1 h2).symm :=
            mem_range_self t'
          rw [Path.symm_range] at this
          obtain ⟨t'', ht''⟩ := this
          rw [← ht'']
          exact edgePath_mem_skeleton 𝒟 e t''
      · intro f hf
        show c f - (if f = e then 1 else 0) = 0
        rw [hcT f hf, ite_eq_right (fun h => hf (by rw [h]; exact he𝒯)), sub_zero]
      · intro x
        have hb := hbd x
        have hhd : (𝒟.ends e).2 = b := by rw [he]
        have htl : (𝒟.ends e).1 = w := by rw [he]
        have h1 : (∑ f with (𝒟.ends f).2 = x, (c f - if f = e then (1 : ℤ) else 0)) =
            (∑ f with (𝒟.ends f).2 = x, c f) - if b = x then 1 else 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhd]
        have h2 : (∑ f with (𝒟.ends f).1 = x, (c f - if f = e then (1 : ℤ) else 0)) =
            (∑ f with (𝒟.ends f).1 = x, c f) - if w = x then 1 else 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, htl]
        show (∑ f with (𝒟.ends f).2 = x, (c f - if f = e then (1 : ℤ) else 0)) -
          (∑ f with (𝒟.ends f).1 = x, (c f - if f = e then (1 : ℤ) else 0)) = _
        simp only [@eq_comm _ b x] at h1
        simp only [@eq_comm _ w x] at h2
        rw [h1, h2]
        split_ifs at hb ⊢ <;> linarith
      · intro θ hθ
        obtain ⟨hp1, hp2⟩ := hint θ hθ
        obtain ⟨hq1, hq2⟩ := hedge θ hθ
        have hq1' : ∃ g, IsPrimitiveAlong θ ((edgePath 𝒟 e).cast h1 h2) g :=
          exists_isPrimitiveAlong_cast _ h1 h2 hq1
        have hq1'' : ∃ g, IsPrimitiveAlong θ q g := exists_isPrimitiveAlong_symm hq1'
        refine ⟨exists_isPrimitiveAlong_trans hp1 hq1'', ?_⟩
        rw [pathIntegral_trans hp1 hq1'', hp2, hq, pathIntegral_symm hq1', pathIntegral_cast, hq2]
        have : ∀ f, (((c f - if f = e then (1 : ℤ) else 0 : ℤ) : ℂ)) * edgeInt 𝒟 θ f =
            (c f : ℂ) * edgeInt 𝒟 θ f - if f = e then edgeInt 𝒟 θ f else 0 := by
          intro f; split_ifs <;> push_cast <;> ring
        simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring

end Walks

/-! ### The cycle matrix and the loop reduction -/

section Cycles

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

variable
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))

/-- The pin's `Flow`: an integer edge matrix that is a circulation (Kirchhoff), is the
identity on the cotree, and vanishes on the tree. -/
structure Flow (𝒟 : AlgebraicCurve.CellDissection F) (𝒯 : Finset 𝒟.ιE)
    (Z : 𝒟.ιE → 𝒟.ιE → ℤ) : Prop where
  kirchhoff : ∀ j w, (∑ e with (𝒟.ends e).2 = w, Z j e) = ∑ e with (𝒟.ends e).1 = w, Z j e
  delta : ∀ j ∈ 𝒯ᶜ, ∀ j' ∈ 𝒯ᶜ, Z j j' = if j = j' then 1 else 0
  zero : ∀ j ∈ 𝒯, Z j = 0

omit [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F] [T2Space (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
theorem flow_eq_of_chain {𝒟 : AlgebraicCurve.CellDissection F} {𝒯 : Finset 𝒟.ιE}
    {Z : 𝒟.ιE → 𝒟.ιE → ℤ} (hZ : Flow 𝒟 𝒯 Z)
    (h𝒯path : ∀ u v : 𝒟.ιV, ∃! c : 𝒟.ιE → ℤ, (∀ e ∉ 𝒯, c e = 0) ∧
      ∀ w, (∑ e with (𝒟.ends e).2 = w, c e) - (∑ e with (𝒟.ends e).1 = w, c e) =
        (if w = v then (1 : ℤ) else 0) - (if w = u then 1 else 0))
    {j : 𝒟.ιE} (hj : j ∉ 𝒯) {c : 𝒟.ιE → ℤ} (hcT : ∀ e ∉ 𝒯, c e = 0)
    (hbd : ∀ w, (∑ e with (𝒟.ends e).2 = w, c e) - (∑ e with (𝒟.ends e).1 = w, c e) =
      (if w = (𝒟.ends j).1 then (1 : ℤ) else 0) - (if w = (𝒟.ends j).2 then 1 else 0)) :
    Z j = fun e => (if e = j then 1 else 0) + c e := by
  classical

  obtain ⟨c₀, -, huniq⟩ := h𝒯path (𝒟.ends j).1 (𝒟.ends j).1
  have h0 : (0 : 𝒟.ιE → ℤ) = c₀ := huniq 0 ⟨fun _ _ => rfl, fun w => by simp⟩
  have hd : (fun e => Z j e - ((if e = j then 1 else 0) + c e)) = c₀ := by
    refine huniq _ ⟨fun e he => ?_, fun w => ?_⟩
    · show Z j e - ((if e = j then 1 else 0) + c e) = 0
      rw [hZ.delta j (Finset.mem_compl.2 hj) e (Finset.mem_compl.2 he), hcT e he, add_zero]
      by_cases h : e = j
      · subst h; simp
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, sub_zero]
    · have hK := hZ.kirchhoff j w
      have hb := hbd w
      have h1 : (∑ e with (𝒟.ends e).2 = w, (Z j e - ((if e = j then (1 : ℤ) else 0) + c e))) =
          (∑ e with (𝒟.ends e).2 = w, Z j e) - ((if (𝒟.ends j).2 = w then 1 else 0) +
            ∑ e with (𝒟.ends e).2 = w, c e) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h2 : (∑ e with (𝒟.ends e).1 = w, (Z j e - ((if e = j then (1 : ℤ) else 0) + c e))) =
          (∑ e with (𝒟.ends e).1 = w, Z j e) - ((if (𝒟.ends j).1 = w then 1 else 0) +
            ∑ e with (𝒟.ends e).1 = w, c e) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      show (∑ e with (𝒟.ends e).2 = w, (Z j e - ((if e = j then (1 : ℤ) else 0) + c e))) -
        (∑ e with (𝒟.ends e).1 = w, (Z j e - ((if e = j then (1 : ℤ) else 0) + c e))) = _
      rw [h1, h2]
      simp only [@eq_comm _ ((𝒟.ends j).2) w, @eq_comm _ ((𝒟.ends j).1) w]
      split_ifs at hb ⊢ <;> linarith
  funext e
  have := congrFun (hd.trans h0.symm) e
  simp only [Pi.zero_apply] at this
  linarith

include hfg hF in
theorem exists_loop (𝒟 : AlgebraicCurve.CellDissection F) {𝒯 : Finset 𝒟.ιE}
    {Z : 𝒟.ιE → 𝒟.ιE → ℤ} (hZ : Flow 𝒟 𝒯 Z)
    (h𝒯path : ∀ u v : 𝒟.ιV, ∃! c : 𝒟.ιE → ℤ, (∀ e ∉ 𝒯, c e = 0) ∧
      ∀ w, (∑ e with (𝒟.ends e).2 = w, c e) - (∑ e with (𝒟.ends e).1 = w, c e) =
        (if w = v then (1 : ℤ) else 0) - (if w = u then 1 else 0))
    (hwalk : ∀ u v : 𝒟.ιV, Relation.ReflTransGen
      (fun a b : 𝒟.ιV => ∃ e ∈ 𝒯, 𝒟.ends e = (a, b) ∨ 𝒟.ends e = (b, a)) u v)
    {j : 𝒟.ιE} (hj : j ∉ 𝒯) :
    ∃ γ : Path (𝒟.vert (𝒟.ends j).1) (𝒟.vert (𝒟.ends j).1),
      (∀ t, γ t ∈ skeleton 𝒟) ∧
      ∀ θ : Ω[F⁄ℂ], RegOnSkeleton 𝒟 θ →
        (∃ g, IsPrimitiveAlong θ γ g) ∧
          pathIntegral θ γ = ∑ e, (Z j e : ℂ) * edgeInt 𝒟 θ e := by
  classical
  obtain ⟨p, c, hps, hcT, hbd, hint⟩ := exists_path_of_walk hfg hF 𝒟 𝒯
    (vert_mem_skeleton 𝒟 j).2 (hwalk (𝒟.ends j).2 (𝒟.ends j).1)
  have hZj := flow_eq_of_chain hZ h𝒯path hj hcT hbd
  refine ⟨(edgePath 𝒟 j).trans p, fun t => ?_, fun θ hθ => ?_⟩
  · have ht : ((edgePath 𝒟 j).trans p) t ∈ range ((edgePath 𝒟 j).trans p) := mem_range_self t
    rw [Path.trans_range] at ht
    rcases ht with ⟨t', ht'⟩ | ⟨t', ht'⟩
    · rw [← ht']; exact edgePath_mem_skeleton 𝒟 j t'
    · rw [← ht']; exact hps t'
  · obtain ⟨he1, he2⟩ := pathIntegral_edgePath hfg hF 𝒟 j (θ := θ) fun s hs => hθ _
      (mem_iUnion.2 ⟨arcOf 𝒟 (j, true), _, ⟨s, hs, rfl⟩, rfl⟩)
    obtain ⟨hp1, hp2⟩ := hint θ hθ
    refine ⟨exists_isPrimitiveAlong_trans he1 hp1, ?_⟩
    rw [pathIntegral_trans he1 hp1, he2, hp2, hZj]
    have : ∀ e, ((((if e = j then 1 else 0) + c e : ℤ) : ℂ)) * edgeInt 𝒟 θ e =
        (if e = j then edgeInt 𝒟 θ e else 0) + (c e : ℂ) * edgeInt 𝒟 θ e := by
      intro e; split_ifs <;> push_cast <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Cycles

end CellPeriods

theorem AlgebraicCurve.CellDissection.exists_loop_pathIntegral_eq_sum_cycle_mul_edgeInt
    (F : Type u) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (𝒟 : CellDissection F) (𝒯 : Finset 𝒟.ιE) (Z : 𝒟.ιE → 𝒟.ιE → ℤ)
    (hZk : ∀ j w, (∑ e with (𝒟.ends e).2 = w, Z j e) = ∑ e with (𝒟.ends e).1 = w, Z j e)
    (hZd : ∀ j ∈ 𝒯ᶜ, ∀ j' ∈ 𝒯ᶜ, Z j j' = if j = j' then 1 else 0)
    (hZ0 : ∀ j ∈ 𝒯, Z j = 0)
    (h𝒯path : ∀ u v : 𝒟.ιV, ∃! c : 𝒟.ιE → ℤ, (∀ e ∉ 𝒯, c e = 0) ∧
      ∀ w, (∑ e with (𝒟.ends e).2 = w, c e) - (∑ e with (𝒟.ends e).1 = w, c e) =
        (if w = v then (1 : ℤ) else 0) - (if w = u then 1 else 0))
    (hwalk : ∀ u v : 𝒟.ιV, Relation.ReflTransGen
      (fun a b : 𝒟.ιV => ∃ e ∈ 𝒯, 𝒟.ends e = (a, b) ∨ 𝒟.ends e = (b, a)) u v)
    (j : 𝒟.ιE) :
    ∃ γ : Path (𝒟.vert (𝒟.ends j).1) (𝒟.vert (𝒟.ends j).1),
      (∀ t, γ t ∈ 𝒟.skeleton) ∧
      ∀ θ : Ω[F⁄ℂ], (∀ x ∈ 𝒟.skeleton, 0 ≤ x.ordDifferential θ) →
        (∃ g, IsPrimitiveAlong θ γ g) ∧
          pathIntegral θ γ = ∑ e, (Z j e : ℂ) * 𝒟.edgeInt θ e := by
  classical
  by_cases hj : j ∈ 𝒯
  ·
    refine ⟨Path.refl _, fun _ => (CellPeriods.vert_mem_skeleton 𝒟 j).1, fun θ hθ => ?_⟩
    have hprim : ∃ g, IsPrimitiveAlong θ (Path.refl (𝒟.vert (𝒟.ends j).1)) g :=
      (AlgebraicCurve.exists_isPrimitiveAlong_of_forall_ordDifferential_nonneg F hfg hF θ
        (Path.refl (𝒟.vert (𝒟.ends j).1)) fun _ =>
          hθ _ (CellPeriods.vert_mem_skeleton 𝒟 j).1).1
    refine ⟨hprim, ?_⟩
    rw [CellPeriods.pathIntegral_refl hprim]
    symm
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [hZ0 j hj, Pi.zero_apply, Int.cast_zero, zero_mul]
  · exact CellPeriods.exists_loop hfg hF 𝒟 ⟨hZk, hZd, hZ0⟩ h𝒯path hwalk hj

theorem AlgebraicCurve.CellDissection.intervalIntegral_bdryIntegrand_neg_eq_neg_edgeInt
    (F : Type u) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (𝒟 : CellDissection F) (θ : Ω[F⁄ℂ]) (e : 𝒟.ιE)
    (hθ : ∀ s ∈ Icc ((𝒟.cell (𝒟.arcOf (e, true)).1).R.φs (𝒟.arcOf (e, true)).2.castSucc)
        ((𝒟.cell (𝒟.arcOf (e, true)).1).R.φs (𝒟.arcOf (e, true)).2.succ),
      0 ≤ ((𝒟.cell (𝒟.arcOf (e, true)).1).bdry s).ordDifferential θ) :
    ∫ t in ((𝒟.cell (𝒟.arcOf (e, false)).1).R.φs (𝒟.arcOf (e, false)).2.castSucc)..
        ((𝒟.cell (𝒟.arcOf (e, false)).1).R.φs (𝒟.arcOf (e, false)).2.succ),
      (𝒟.cell (𝒟.arcOf (e, false)).1).bdryIntegrand θ t = -𝒟.edgeInt θ e := by
  exact CellPeriods.minusArc_integral hfg hF 𝒟 e hθ

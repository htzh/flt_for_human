/-
# Čech–Montel finiteness for `O_X` on a compact complex manifold

This module ports the Forster §14.9 functional-analysis route to finite-dimensionality of
Čech `H¹` for `O_X`, avoiding any Dolbeault comparison.  Per the design decisions in
`RiemannExistence.md` §5 and §8:

* the working finite cover is the **inner** cover `𝒟.innerFiniteCover`; the outer disks
  provide relatively compact extension domains,
* restriction from outer to inner disks is compact by the scalar Montel theorem,
* the abstract Forster/Forster–Schwartz reduction (`finiteDimensional_h1_of_leray_compact`)
  turns compact restriction plus the Leray surjectivity into finite-dimensionality of `H¹`.

What is proved unconditionally here:

* the abstract Schwartz finite-cokernel lemma for a compact perturbation of a surjective
  bounded operator between Banach spaces;
* the scalar Banach space `BddHol U` of bounded holomorphic functions on a planar open set,
  with its sup norm and completeness;
* the scalar Montel compactness theorem: restriction `BddHol U → (K →ᵇ ℂ)` to a compact
  convex `K ⋐ U` is a compact operator;
* the abstract Forster reduction `finiteDimensional_h1_of_leray_compact`;
* the `H⁰` comparison and the maximum-principle theorem `Γ(X, O_X) ≅ ℂ` on a compact
  connected complex manifold.

The remaining analytic input — the Leray/disk-acyclicity witness together with the
comparison between the project's concrete `CechH1` and the bounded-holomorphic sup-norm
model — is kept in the explicit `LerayCechModel` interface below.  It is not hidden behind
an axiom: `finiteDimensional_cechH1_of_lerayModel` takes such a model as a hypothesis.
-/
module

public import FLTForHuman.RiemannSurface.AnalyticOD -- shake: keep
public import FLTForHuman.RiemannSurface.EulerCharacteristic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Module.RieszLemma
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Geometry.Manifold.Complex
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import FLTForHuman.RiemannSurface.ChartDiskCover
public import Mathlib.Algebra.Order.Ring.Star

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open TopologicalSpace Filter Metric

namespace RiemannSurface.CechMontel

open RiemannSurface.Sheaf
open RiemannSurface.SixTerm
open RiemannSurface.AnalyticOD

/-! ## Abstract Schwartz finiteness (Forster 14.8) -/

section SchwartzFiniteness

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Successive-approximation surjectivity: a continuous linear map admitting approximate
preimages within half the target norm and with linear norm bound is surjective. -/
theorem surjective_of_approx {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (g : E →L[ℂ] G) {C : ℝ}
    (h : ∀ y : G, ∃ x : E, dist (g x) y ≤ 1 / 2 * ‖y‖ ∧ ‖x‖ ≤ C * ‖y‖) :
    Function.Surjective g := by
  choose f hdist hnorm using h
  intro y
  set r : G → G := fun y => y - g (f y)
  have hrle : ∀ z, ‖r z‖ ≤ 1 / 2 * ‖z‖ := by
    intro z
    show ‖z - g (f z)‖ ≤ 1 / 2 * ‖z‖
    rw [← dist_eq_norm, dist_comm]
    exact hdist z
  have hrnle : ∀ n : ℕ, ‖r^[n] y‖ ≤ (1 / 2) ^ n * ‖y‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n IH =>
      rw [Function.iterate_succ']
      calc ‖r (r^[n] y)‖ ≤ 1 / 2 * ‖r^[n] y‖ := hrle _
        _ ≤ 1 / 2 * ((1 / 2) ^ n * ‖y‖) := by gcongr
        _ = (1 / 2) ^ (n + 1) * ‖y‖ := by ring
  set u : ℕ → E := fun n => f (r^[n] y)
  have hunorm : ∀ n, ‖u n‖ ≤ (|C| * ‖y‖) * (1 / 2) ^ n := by
    intro n
    calc ‖u n‖ ≤ C * ‖r^[n] y‖ := hnorm _
      _ ≤ |C| * ‖r^[n] y‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
      _ ≤ |C| * ((1 / 2) ^ n * ‖y‖) := by gcongr; exact hrnle n
      _ = (|C| * ‖y‖) * (1 / 2) ^ n := by ring
  have hcauchy : CauchySeq (fun n => ∑ k ∈ Finset.range (n + 1), u k) :=
    NormedAddCommGroup.cauchy_series_of_le_geometric' (by norm_num : (1:ℝ)/2 < 1) hunorm
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x, ?_⟩
  have hgu : ∀ k, g (u k) = r^[k] y - r^[k + 1] y := by
    intro k
    show g (f (r^[k] y)) = r^[k] y - r^[k + 1] y
    rw [Function.iterate_succ']
    show g (f (r^[k] y)) = r^[k] y - (r^[k] y - g (f (r^[k] y)))
    abel
  have hpartial : ∀ n, g (∑ k ∈ Finset.range (n + 1), u k) = y - r^[n + 1] y := by
    intro n
    rw [map_sum, Finset.sum_congr rfl (fun k _ => hgu k)]
    rw [Finset.sum_range_sub' (fun k => r^[k] y) (n + 1)]
    simp
  have hlim1 : Tendsto (fun n => g (∑ k ∈ Finset.range (n + 1), u k)) atTop (nhds (g x)) :=
    (g.continuous.tendsto x).comp hx
  have hr0 : Tendsto (fun n => r^[n + 1] y) atTop (nhds 0) := by
    have htend : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * ‖y‖) atTop (nhds 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1:ℝ)/2 < 1)).comp (tendsto_add_atTop_nat 1)
      simpa using this.mul_const ‖y‖
    exact squeeze_zero_norm (fun n => hrnle (n + 1)) htend
  have hlim2 : Tendsto (fun n => y - r^[n + 1] y) atTop (nhds (y - 0)) :=
    tendsto_const_nhds.sub hr0
  rw [sub_zero] at hlim2
  apply tendsto_nhds_unique hlim1
  simpa only [hpartial] using hlim2

omit [CompleteSpace E] [CompleteSpace F] in
/-- A compact operator admits a finite-dimensional subspace approximating its unit-ball
image up to any positive `δ`. -/
theorem exists_finiteDim_approx
    (K : E →L[ℂ] F) (hK : IsCompactOperator K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Submodule ℂ F, FiniteDimensional ℂ S ∧
      ∀ x : E, ‖x‖ ≤ 1 → infDist (K x) (S : Set F) ≤ δ := by
  have hcompact : IsCompact (closure (K '' closedBall 0 1)) :=
    hK.isCompact_closure_image_closedBall 1
  obtain ⟨t, _ht_sub, ht_fin, ht_cover⟩ :=
    exists_finite_cover_balls_of_isCompact_closure hcompact hδ
  refine ⟨Submodule.span ℂ t, FiniteDimensional.span_of_finite ℂ ht_fin, ?_⟩
  intro x hx
  have hKx : K x ∈ K '' closedBall 0 1 := ⟨x, by simpa using hx, rfl⟩
  obtain ⟨y, hy_mem, hy_dist⟩ := Set.mem_iUnion₂.mp (ht_cover hKx)
  calc infDist (K x) (Submodule.span ℂ t : Set F)
      ≤ dist (K x) y := infDist_le_dist_of_mem (Submodule.subset_span hy_mem)
    _ ≤ δ := (mem_ball.mp hy_dist).le

/-- **Schwartz finiteness (Forster 14.8).** A compact perturbation of a surjective
continuous linear map between Banach spaces has finite-codimensional range. -/
theorem finiteDimensional_quotient_range_add_compact
    (A : E →L[ℂ] F) (hA : Function.Surjective A)
    (K : E →L[ℂ] F) (hK : IsCompactOperator K) :
    FiniteDimensional ℂ (F ⧸ LinearMap.range (A + K).toLinearMap) := by
  obtain ⟨C, hCpos, hAC⟩ := ContinuousLinearMap.exists_preimage_norm_le A hA
  set δ : ℝ := 1 / (4 * C)
  have hδpos : 0 < δ := by positivity
  obtain ⟨S, hSfin, hSnet⟩ := exists_finiteDim_approx K hK hδpos
  haveI : FiniteDimensional ℂ S := hSfin
  haveI hSclosed : IsClosed (S : Set F) := S.closed_of_finiteDimensional
  set q : F →L[ℂ] (F ⧸ S) := S.mkQ.mkContinuous 1 (fun w => by
    simpa using (Submodule.Quotient.norm_mk_le S w))
  have hqmk : ∀ z : F, q z = Submodule.Quotient.mk z := fun _ => rfl
  have hqnorm : ∀ z : F, ‖q z‖ = infDist z (S : Set F) := fun z =>
    QuotientAddGroup.norm_mk (S := S.toAddSubgroup) z
  have hqKbound : ∀ x : E, ‖q (K x)‖ ≤ δ * ‖x‖ := by
    set qK : E →L[ℂ] (F ⧸ S) := q.comp K
    have hqKnorm : ‖qK‖ ≤ δ := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm hδpos.le
      intro x hx
      rw [show ‖qK x‖ = infDist (K x) (S : Set F) from hqnorm (K x)]
      exact hSnet x hx.le
    intro x
    simpa [qK] using qK.le_of_opNorm_le hqKnorm x
  have hsurj : Function.Surjective (q.comp (A + K)) := by
    refine surjective_of_approx (C := 2 * C) (q.comp (A + K)) ?_
    intro w
    rcases eq_or_ne w 0 with hzero | hne
    · exact ⟨0, by simp [hzero], by simp [hzero]⟩
    · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hne
      obtain ⟨y, hy_mk, hy_norm⟩ := Submodule.Quotient.norm_mk_lt w hwpos
      have hqy : q y = w := by rw [hqmk]; exact hy_mk
      have hy_norm' : ‖y‖ < 2 * ‖w‖ := by linarith
      obtain ⟨x, hAx, hx_norm⟩ := hAC y
      refine ⟨x, ?_, ?_⟩
      · have hcompute : (q.comp (A + K)) x = w + q (K x) := by
          simp only [ContinuousLinearMap.comp_apply, add_apply]
          rw [map_add, hAx, hqy]
        rw [hcompute, dist_eq_norm, show w + q (K x) - w = q (K x) from by abel]
        calc ‖q (K x)‖ ≤ δ * ‖x‖ := hqKbound x
          _ ≤ δ * (C * ‖y‖) := by
              apply mul_le_mul_of_nonneg_left hx_norm
              rw [show δ = 1 / (4 * C) by rfl]; positivity
          _ ≤ δ * (C * (2 * ‖w‖)) := by
              apply mul_le_mul_of_nonneg_left _ (by rw [show δ = 1 / (4 * C) by rfl]; positivity)
              exact mul_le_mul_of_nonneg_left hy_norm'.le hCpos.le
          _ = 1 / 2 * ‖w‖ := by
              rw [show δ = 1 / (4 * C) by rfl]; field_simp; ring
      · calc ‖x‖ ≤ C * ‖y‖ := hx_norm
          _ ≤ C * (2 * ‖w‖) := mul_le_mul_of_nonneg_left hy_norm'.le hCpos.le
          _ = 2 * C * ‖w‖ := by ring
  set T := (A + K).toLinearMap
  have hrange_top : LinearMap.range (S.mkQ.comp T) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w
    obtain ⟨x, hx⟩ := hsurj w
    refine ⟨x, ?_⟩
    rw [LinearMap.comp_apply, show S.mkQ (T x) = q (T x) from (hqmk (T x)).symm]
    exact hx
  have hmap : Submodule.map S.mkQ (LinearMap.range T) = ⊤ := by
    rw [← LinearMap.range_comp]; exact hrange_top
  have hsup : S ⊔ LinearMap.range T = ⊤ := (Submodule.map_mkQ_eq_top S _).mp hmap
  have hsup' : LinearMap.range T ⊔ S = ⊤ := by rw [sup_comm]; exact hsup
  have hrange2 : LinearMap.range ((LinearMap.range T).mkQ.comp S.subtype) = ⊤ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    exact (Submodule.map_mkQ_eq_top _ _).mpr hsup'
  exact FiniteDimensional.of_surjective ((LinearMap.range T).mkQ.comp S.subtype)
    (LinearMap.range_eq_top.mp hrange2)

end SchwartzFiniteness

/-! ## Abstract Forster reduction -/

section AbstractLeray

/-- **Abstract finiteness reduction (Forster 14.9 core).** If `δ : C0 →L Z1V` is the
coboundary, `ρ : Z1U →L Z1V` is a compact restriction, and the combined map
`(η, ξ) ↦ δη + ρξ` is surjective (the Leray condition), then
`Z1V ⧸ range δ` is finite-dimensional. -/
theorem finiteDimensional_h1_of_leray_compact
    {C0 Z1U Z1V : Type*}
    [NormedAddCommGroup C0] [NormedSpace ℂ C0] [CompleteSpace C0]
    [NormedAddCommGroup Z1U] [NormedSpace ℂ Z1U] [CompleteSpace Z1U]
    [NormedAddCommGroup Z1V] [NormedSpace ℂ Z1V] [CompleteSpace Z1V]
    (δ : C0 →L[ℂ] Z1V) (ρ : Z1U →L[ℂ] Z1V)
    (hsurj : Function.Surjective (fun p : C0 × Z1U => δ p.1 + ρ p.2))
    (hρ : IsCompactOperator ρ) :
    FiniteDimensional ℂ (Z1V ⧸ LinearMap.range δ.toLinearMap) := by
  set A : (C0 × Z1U) →L[ℂ] Z1V := δ.comp (ContinuousLinearMap.fst ℂ C0 Z1U) + ρ.comp (ContinuousLinearMap.snd ℂ C0 Z1U)
  set K : (C0 × Z1U) →L[ℂ] Z1V := -(ρ.comp (ContinuousLinearMap.snd ℂ C0 Z1U))
  have hAsurj : Function.Surjective A := by
    intro y
    obtain ⟨p, hp⟩ := hsurj y
    refine ⟨p, ?_⟩
    simpa [A] using hp
  have hKcompact : IsCompactOperator K := (hρ.comp_clm (ContinuousLinearMap.snd ℂ C0 Z1U)).neg
  have hfd := finiteDimensional_quotient_range_add_compact A hAsurj K hKcompact
  have hAK : A + K = δ.comp (ContinuousLinearMap.fst ℂ C0 Z1U) := by
    apply ContinuousLinearMap.ext
    intro p
    simp [A, K]
  rw [hAK] at hfd
  have hrange : LinearMap.range (δ.comp (ContinuousLinearMap.fst ℂ C0 Z1U)).toLinearMap
      = LinearMap.range δ.toLinearMap := by
    apply le_antisymm
    · rintro z ⟨p, rfl⟩
      exact ⟨p.1, rfl⟩
    · rintro z ⟨x, rfl⟩
      exact ⟨(x, 0), rfl⟩
  rwa [hrange] at hfd

/-- A finite product of compact operators between complex normed spaces is compact. -/
theorem isCompactOperator_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {E F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    (K : ∀ i, E i →L[ℂ] F i) (hK : ∀ i, IsCompactOperator (K i)) :
    IsCompactOperator (ContinuousLinearMap.pi (fun i => (K i).comp (ContinuousLinearMap.proj i)) :
      (∀ i, E i) →L[ℂ] (∀ i, F i)) := by
  have hsum : (ContinuousLinearMap.pi (fun i => (K i).comp (ContinuousLinearMap.proj i)) :
        (∀ i, E i) →L[ℂ] (∀ i, F i))
      = ∑ i : ι, (ContinuousLinearMap.single ℂ F i).comp
          ((K i).comp (ContinuousLinearMap.proj i)) := by
    ext x j
    simp [ContinuousLinearMap.pi_apply, sum_apply,
      ContinuousLinearMap.single_apply, Finset.sum_apply]
  rw [hsum, FunLike.coe_sum]
  refine Finset.sum_induction _ IsCompactOperator (fun _ _ ha hb => ha.add hb)
    isCompactOperator_zero (fun i _ => ?_)
  exact ((hK i).comp_clm (ContinuousLinearMap.proj i)).clm_comp
    (ContinuousLinearMap.single ℂ F i)

/-- A compact operator into a closed subspace is compact when its inclusion is compact. -/
theorem isCompactOperator_of_subtypeL_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {p : Submodule ℂ F} (hp : IsClosed (p : Set F)) (g : E →L[ℂ] p)
    (h : IsCompactOperator (p.subtypeL.comp g)) : IsCompactOperator g := by
  rw [isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image] at h ⊢
  obtain ⟨V, hV, hcpt⟩ := h
  refine ⟨V, hV, ?_⟩
  have hind : Topology.IsInducing (Subtype.val : p → F) :=
    Topology.IsEmbedding.subtypeVal.isInducing
  have hrange : IsClosed (Set.range (Subtype.val : p → F)) := by
    rw [Subtype.range_coe_subtype]; exact hp
  have key : (⇑(p.subtypeL.comp g)) '' V = Subtype.val '' (g '' V) := by
    simp only [ContinuousLinearMap.coe_comp, Submodule.coe_subtypeL, Submodule.coe_subtype,
      Set.image_comp]
  have hcpt' : IsCompact ((Subtype.val : p → F) ⁻¹' closure (Subtype.val '' (g '' V))) := by
    rw [← key]; exact hind.isCompact_preimage hrange hcpt
  apply hcpt'.of_isClosed_subset isClosed_closure
  apply closure_minimal _ (isClosed_closure.preimage continuous_subtype_val)
  intro y hy
  exact subset_closure ⟨y, hy, rfl⟩

end AbstractLeray

/-- Locally uniform limits of analytic functions on an open planar set are analytic. -/
theorem analyticOn_of_tendstoLocallyUniformlyOn
    {ι : Type*} {U : Set ℂ} {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    {φ : Filter ι} [φ.NeBot]
    (hU : IsOpen U)
    (hlim : TendstoLocallyUniformlyOn F f φ U)
    (hF : ∀ᶠ n in φ, AnalyticOn ℂ (F n) U) :
    AnalyticOn ℂ f U := by
  have h_diff : DifferentiableOn ℂ f U :=
    TendstoLocallyUniformlyOn.differentiableOn hlim
      (by filter_upwards [hF] with n hn using hn.differentiableOn) hU
  exact h_diff.analyticOn hU

/-! ## Bounded holomorphic functions on planar open sets -/

section BddHolSpace

/-- Carrier submodule of bounded holomorphic functions on an open `U ⊆ ℂ`, vanishing off `U`.
The vanishing-off-`U` clause is a normal form making the sup-`U` norm definite. -/
def BddHolCarrier (U : Set ℂ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {g | AnalyticOn ℂ g U ∧ (∀ z ∉ U, g z = 0) ∧ ∃ C, ∀ z ∈ U, ‖g z‖ ≤ C}
  add_mem' := by
    rintro f g ⟨hfa, hf0, Cf, hfb⟩ ⟨hga, hg0, Cg, hgb⟩
    refine ⟨hfa.add hga, fun z hz => ?_, Cf + Cg, fun z hz => ?_⟩
    · rw [Pi.add_apply, hf0 z hz, hg0 z hz, add_zero]
    · calc ‖(f + g) z‖ = ‖f z + g z‖ := rfl
        _ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
        _ ≤ Cf + Cg := add_le_add (hfb z hz) (hgb z hz)
  zero_mem' := ⟨analyticOn_const, fun _ _ => rfl, 0, fun z _ => by simp⟩
  smul_mem' := by
    rintro c f ⟨hfa, hf0, Cf, hfb⟩
    refine ⟨?_, fun z hz => ?_, ‖c‖ * Cf, fun z hz => ?_⟩
    · exact (analyticOn_const (v := c)).smul hfa
    · rw [Pi.smul_apply, hf0 z hz, smul_zero]
    · calc ‖(c • f) z‖ = ‖c‖ * ‖f z‖ := by rw [Pi.smul_apply, norm_smul]
        _ ≤ ‖c‖ * Cf := by gcongr; exact hfb z hz

/-- The Banach space of bounded holomorphic functions on the open set `U ⊆ ℂ`. -/
def BddHol (U : Set ℂ) : Type := ↥(BddHolCarrier U)

namespace BddHol

variable {U : Set ℂ}

noncomputable instance : AddCommGroup (BddHol U) :=
  inferInstanceAs (AddCommGroup ↥(BddHolCarrier U))
noncomputable instance : Module ℂ (BddHol U) :=
  inferInstanceAs (Module ℂ ↥(BddHolCarrier U))

/-- Reinterpret `f : BddHol U` as the underlying subtype element. -/
def toCarrier (f : BddHol U) : ↥(BddHolCarrier U) := f

@[simp] theorem toCarrier_add (f g : BddHol U) :
    (f + g).toCarrier = f.toCarrier + g.toCarrier := rfl

@[simp] theorem toCarrier_smul (c : ℂ) (f : BddHol U) :
    (c • f).toCarrier = c • f.toCarrier := rfl

/-- The underlying function `ℂ → ℂ` of an element of `BddHol U`. -/
def toFun (f : BddHol U) : ℂ → ℂ := (f.toCarrier : ℂ → ℂ)

@[simp] theorem toFun_coe (f : BddHol U) : f.toFun = (f.toCarrier : ℂ → ℂ) := rfl

theorem analyticOn (f : BddHol U) : AnalyticOn ℂ f.toFun U := f.toCarrier.2.1

theorem zero_off (f : BddHol U) : ∀ z ∉ U, f.toFun z = 0 := f.toCarrier.2.2.1

theorem bddOn (f : BddHol U) : ∃ C, ∀ z ∈ U, ‖f.toFun z‖ ≤ C := f.toCarrier.2.2.2

@[simp] theorem toFun_add (f g : BddHol U) : (f + g).toFun = f.toFun + g.toFun := rfl

@[simp] theorem toFun_smul (c : ℂ) (f : BddHol U) : (c • f).toFun = c • f.toFun := rfl

@[simp] theorem toFun_zero : (0 : BddHol U).toFun = 0 := rfl

theorem toFun_injective : Function.Injective (toFun : BddHol U → (ℂ → ℂ)) :=
  fun _ _ h => Subtype.ext h

/-- Restriction of `f : BddHol U` to the subtype `↥U`, as a bounded continuous function. -/
noncomputable def toBcf (f : BddHol U) : ↥U →ᵇ ℂ :=
  ⟨⟨fun z => f.toFun z.1, f.analyticOn.continuousOn.domRestrict⟩,
    2 * f.bddOn.choose, fun x y => by
      have hC := f.bddOn.choose_spec
      calc dist (f.toFun x.1) (f.toFun y.1)
            ≤ ‖f.toFun x.1‖ + ‖f.toFun y.1‖ := dist_le_norm_add_norm _ _
        _ ≤ f.bddOn.choose + f.bddOn.choose := add_le_add (hC x.1 x.2) (hC y.1 y.2)
        _ = 2 * f.bddOn.choose := by ring⟩

@[simp] theorem toBcf_apply (f : BddHol U) (z : ↥U) : f.toBcf z = f.toFun z.1 := rfl

/-- The bounded-continuous embedding as a `ℂ`-linear map. -/
noncomputable def toBcfₗ : BddHol U →ₗ[ℂ] (↥U →ᵇ ℂ) where
  toFun := toBcf
  map_add' f g := by
    ext z
    show (f + g).toFun z.1 = f.toFun z.1 + g.toFun z.1
    rw [toFun_add]; rfl
  map_smul' c f := by
    ext z
    show (c • f).toFun z.1 = c • f.toFun z.1
    rw [toFun_smul]; rfl

@[simp] theorem toBcfₗ_apply (f : BddHol U) : toBcfₗ f = f.toBcf := rfl

theorem toBcf_injective : Function.Injective (toBcf : BddHol U → (↥U →ᵇ ℂ)) := by
  intro f g h
  apply toFun_injective
  funext z
  by_cases hz : z ∈ U
  · have := congrArg (fun φ => φ (⟨z, hz⟩ : ↥U)) h
    simpa [toBcf_apply] using this
  · rw [f.zero_off z hz, g.zero_off z hz]

noncomputable instance : NormedAddCommGroup (BddHol U) :=
  NormedAddCommGroup.induced (BddHol U) (↥U →ᵇ ℂ) toBcfₗ toBcf_injective

noncomputable instance : NormedSpace ℂ (BddHol U) :=
  NormedSpace.induced ℂ (BddHol U) (↥U →ᵇ ℂ) toBcfₗ

theorem norm_def (f : BddHol U) : ‖f‖ = ‖f.toBcf‖ := rfl

theorem norm_eq_iSup (f : BddHol U) : ‖f‖ = ⨆ z : ↥U, ‖f.toFun z.1‖ := by
  rw [norm_def, BoundedContinuousFunction.norm_eq_iSup_norm]
  rfl

theorem toBcf_sub (f g : BddHol U) : (f - g).toBcf = f.toBcf - g.toBcf :=
  map_sub toBcfₗ f g

theorem isometry_toBcf : Isometry (toBcf : BddHol U → (↥U →ᵇ ℂ)) := by
  rw [isometry_iff_dist_eq]
  intro f g
  rw [dist_eq_norm, dist_eq_norm, norm_def, ← toBcf_sub]

theorem isUniformInducing_toBcf : IsUniformInducing (toBcf : BddHol U → (↥U →ᵇ ℂ)) :=
  isometry_toBcf.isUniformInducing

open Classical in
/-- Extend a bounded continuous function on `↥U` by zero off `U`. -/
noncomputable def extend (φ : ↥U →ᵇ ℂ) : ℂ → ℂ := fun z => if hz : z ∈ U then φ ⟨z, hz⟩ else 0

theorem extend_mem (φ : ↥U →ᵇ ℂ) {z : ℂ} (hz : z ∈ U) : extend φ z = φ ⟨z, hz⟩ := by
  rw [extend]; exact dite_eq_left hz

theorem extend_notMem (φ : ↥U →ᵇ ℂ) {z : ℂ} (hz : z ∉ U) : extend φ z = 0 := by
  rw [extend]; exact dite_eq_right hz

theorem extend_comp_coe (φ : ↥U →ᵇ ℂ) : extend φ ∘ (Subtype.val : ↥U → ℂ) = ⇑φ := by
  funext z; exact extend_mem φ z.2

theorem analyticOn_extend_of_tendsto (hU : IsOpen U) {ι : Type*} {p : Filter ι} [p.NeBot]
    (g : ι → BddHol U) (φ : ↥U →ᵇ ℂ)
    (hφ : Filter.Tendsto (fun n => (g n).toBcf) p (nhds φ)) :
    AnalyticOn ℂ (extend φ) U := by
  have hunif : TendstoUniformly (fun n => ⇑((g n).toBcf)) (⇑φ) p :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hφ
  have huon : TendstoUniformlyOn (fun n => (g n).toFun) (extend φ) p U := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    rw [extend_comp_coe]
    exact hunif
  exact analyticOn_of_tendstoLocallyUniformlyOn hU huon.tendstoLocallyUniformlyOn
    (Filter.Eventually.of_forall fun n => (g n).analyticOn)

theorem norm_extend_le (φ : ↥U →ᵇ ℂ) {z : ℂ} (hz : z ∈ U) : ‖extend φ z‖ ≤ ‖φ‖ := by
  rw [extend_mem φ hz]
  exact φ.norm_coe_le_norm ⟨z, hz⟩

theorem mem_range_toBcf_of_tendsto (hU : IsOpen U) {ι : Type*} {p : Filter ι} [p.NeBot]
    (g : ι → BddHol U) (φ : ↥U →ᵇ ℂ)
    (hφ : Filter.Tendsto (fun n => (g n).toBcf) p (nhds φ)) :
    φ ∈ Set.range (toBcf : BddHol U → (↥U →ᵇ ℂ)) := by
  have hmem : extend φ ∈ BddHolCarrier U :=
    ⟨analyticOn_extend_of_tendsto hU g φ hφ, fun z hz => extend_notMem φ hz,
      ‖φ‖, fun z hz => norm_extend_le φ hz⟩
  refine ⟨(⟨extend φ, hmem⟩ : ↥(BddHolCarrier U)), ?_⟩
  ext z
  show extend φ z.1 = φ z
  rw [extend_mem φ z.2]

theorem isClosed_range_toBcf (hU : IsOpen U) :
    IsClosed (Set.range (toBcf : BddHol U → (↥U →ᵇ ℂ))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro xs φ hxs hlim
  choose g hg using hxs
  refine mem_range_toBcf_of_tendsto (p := Filter.atTop) hU g φ ?_
  simpa only [hg] using hlim

theorem isComplete_range_toBcf (hU : IsOpen U) :
    IsComplete (Set.range (toBcf : BddHol U → (↥U →ᵇ ℂ))) :=
  (isClosed_range_toBcf hU).isComplete

theorem completeSpace (hU : IsOpen U) : CompleteSpace (BddHol U) :=
  isUniformInducing_toBcf.completeSpace (isComplete_range_toBcf hU)

theorem norm_toFun_le (f : BddHol U) {z : ℂ} (hz : z ∈ U) : ‖f.toFun z‖ ≤ ‖f‖ := by
  rw [norm_def]
  exact f.toBcf.norm_coe_le_norm ⟨z, hz⟩

/-! ### Restriction and precomposition of bounded holomorphic functions -/

variable {K : Set ℂ} [CompactSpace K]

/-- Restriction of `f : BddHol U` to a compact `K ⊆ U`. -/
noncomputable def restrict (hKU : K ⊆ U) (f : BddHol U) : K →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨K.domRestrict f.toFun, (f.analyticOn.continuousOn.mono hKU).domRestrict⟩

@[simp] theorem restrict_apply (hKU : K ⊆ U) (f : BddHol U) (z : K) :
    restrict hKU f z = f.toFun z.1 := rfl

noncomputable def restrictₗ (hKU : K ⊆ U) : BddHol U →ₗ[ℂ] (K →ᵇ ℂ) where
  toFun := restrict hKU
  map_add' f g := by
    ext z
    show (f + g).toFun z.1 = f.toFun z.1 + g.toFun z.1
    rw [toFun_add]; rfl
  map_smul' c f := by
    ext z
    show (c • f).toFun z.1 = c • f.toFun z.1
    rw [toFun_smul]; rfl

@[simp] theorem restrictₗ_apply (hKU : K ⊆ U) (f : BddHol U) :
    restrictₗ hKU f = restrict hKU f := rfl

/-- Restriction as a continuous linear map of operator norm `≤ 1`. -/
noncomputable def restrictCLM (hKU : K ⊆ U) : BddHol U →L[ℂ] (K →ᵇ ℂ) :=
  (restrictₗ hKU).mkContinuous 1 fun f => by
    rw [one_mul]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun z => ?_
    show ‖f.toFun z.1‖ ≤ ‖f‖
    exact f.norm_toFun_le (hKU z.2)

@[simp] theorem restrictCLM_apply (hKU : K ⊆ U) (f : BddHol U) :
    restrictCLM hKU f = restrict hKU f := rfl

theorem norm_restrictCLM_le (hKU : K ⊆ U) : ‖restrictCLM hKU‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Precomposition with a continuous reindexing `τ : K → U`. -/
noncomputable def precompBcf {τ : ℂ → ℂ} (hτcont : ContinuousOn τ K)
    (hτmaps : Set.MapsTo τ K U) (g : BddHol U) : K →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun z => g.toFun (τ z.1), by
    exact g.analyticOn.continuousOn.comp_continuous hτcont.domRestrict (fun z => hτmaps z.2)⟩

@[simp] theorem precompBcf_apply {τ : ℂ → ℂ} (hτcont : ContinuousOn τ K)
    (hτmaps : Set.MapsTo τ K U) (g : BddHol U) (z : K) :
    precompBcf hτcont hτmaps g z = g.toFun (τ z.1) := rfl

noncomputable def precompₗ {τ : ℂ → ℂ} (hτcont : ContinuousOn τ K)
    (hτmaps : Set.MapsTo τ K U) : BddHol U →ₗ[ℂ] (K →ᵇ ℂ) where
  toFun := precompBcf hτcont hτmaps
  map_add' f g := by
    ext z; show (f + g).toFun (τ z.1) = f.toFun (τ z.1) + g.toFun (τ z.1)
    rw [toFun_add]; rfl
  map_smul' c f := by
    ext z; show (c • f).toFun (τ z.1) = c • f.toFun (τ z.1)
    rw [toFun_smul]; rfl

@[simp] theorem precompₗ_apply {τ : ℂ → ℂ} (hτcont : ContinuousOn τ K)
    (hτmaps : Set.MapsTo τ K U) (g : BddHol U) :
    precompₗ hτcont hτmaps g = precompBcf hτcont hτmaps g := rfl

/-- Precomposition continuous linear map of operator norm `≤ 1`. -/
noncomputable def precompCLM {τ : ℂ → ℂ} (hτcont : ContinuousOn τ K)
    (hτmaps : Set.MapsTo τ K U) : BddHol U →L[ℂ] (K →ᵇ ℂ) :=
  (precompₗ hτcont hτmaps).mkContinuous 1 fun g => by
    rw [one_mul]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr fun z => ?_
    show ‖g.toFun (τ z.1)‖ ≤ ‖g‖
    exact g.norm_toFun_le (hτmaps z.2)

@[simp] theorem precompCLM_apply {τ : ℂ → ℂ} (hτcont : ContinuousOn τ K)
    (hτmaps : Set.MapsTo τ K U) (g : BddHol U) :
    precompCLM hτcont hτmaps g = precompBcf hτcont hτmaps g := rfl

theorem norm_precompCLM_le {τ : ℂ → ℂ} (hτcont : ContinuousOn τ K)
    (hτmaps : Set.MapsTo τ K U) :
    ‖precompCLM hτcont hτmaps‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end BddHol

end BddHolSpace

/-! ## Scalar Montel compactness -/

section Montel

/-- Cauchy estimate on a compact subset of an open planar set: the derivative of a
bounded analytic function is bounded uniformly on `K` with a constant depending only on
`K ⋐ U`. -/
theorem exists_cauchy_deriv_bound
    {U K : Set ℂ} (hU : IsOpen U) (hKcpt : IsCompact K) (hKU : K ⊆ U) :
    ∃ L : ℝ, 0 < L ∧ ∀ (f : ℂ → ℂ), AnalyticOn ℂ f U → ∀ C : ℝ,
      (∀ z ∈ U, ‖f z‖ ≤ C) → ∀ z ∈ K, ‖deriv f z‖ ≤ L * C := by
  obtain ⟨δ, hδpos, hδsub⟩ := hKcpt.exists_cthickening_subset_open hU hKU
  refine ⟨1 / δ, by positivity, fun f hf C hfb z hz => ?_⟩
  have hclosedBall : Metric.closedBall z δ ⊆ U := by
    have h1 : Metric.closedBall z δ ⊆ Metric.cthickening δ K := by
      intro w hw
      rw [hKcpt.cthickening_eq_biUnion_closedBall hδpos.le]
      exact Set.mem_biUnion hz hw
    exact h1.trans hδsub
  have hAnalBall : AnalyticOn ℂ f (Metric.closedBall z δ) := hf.mono hclosedBall
  have hdcoc : DiffContOnCl ℂ f (Metric.ball z δ) :=
    ⟨(hAnalBall.mono Metric.ball_subset_closedBall).differentiableOn,
     by rw [closure_ball z hδpos.ne']; exact hAnalBall.continuousOn⟩
  have hsphere : ∀ w ∈ Metric.sphere z δ, ‖f w‖ ≤ C := fun w hw =>
    hfb w (hclosedBall (Metric.sphere_subset_closedBall hw))
  have hcd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδpos hdcoc hsphere
  calc ‖deriv f z‖ ≤ C / δ := hcd
    _ = 1 / δ * C := by ring

/-- Uniform Lipschitz bound for a bounded analytic family on a compact convex `K ⋐ U`. -/
theorem exists_cauchy_lipschitz_bound
    {U K : Set ℂ} (hU : IsOpen U) (hKcpt : IsCompact K) (hKU : K ⊆ U)
    (hKconv : Convex ℝ K) :
    ∃ L : ℝ, 0 < L ∧ ∀ (f : ℂ → ℂ), AnalyticOn ℂ f U → ∀ C : ℝ,
      (∀ z ∈ U, ‖f z‖ ≤ C) → ∀ z ∈ K, ∀ w ∈ K,
        ‖f z - f w‖ ≤ L * C * ‖z - w‖ := by
  obtain ⟨L, hLpos, hLbd⟩ := exists_cauchy_deriv_bound hU hKcpt hKU
  refine ⟨L, hLpos, fun f hf C hfb z hz w hw => ?_⟩
  have hderBnd : ∀ x ∈ K, ‖deriv f x‖ ≤ L * C := hLbd f hf C hfb
  have hhasDer : ∀ x ∈ K, HasDerivWithinAt f (deriv f x) K x := by
    intro x hx
    have hx_in_U : x ∈ U := hKU hx
    have hdiff : DifferentiableAt ℂ f x :=
      (hf.differentiableOn x hx_in_U).differentiableAt (hU.mem_nhds hx_in_U)
    exact hdiff.hasDerivAt.hasDerivWithinAt
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hhasDer hderBnd hKconv hw hz

/-- A uniformly bounded analytic family on an open planar set is uniformly equicontinuous
on any compact convex subset. -/
theorem uniformEquicontinuousOn_of_bounded_analyticOn
    {ι : Type*} {U K : Set ℂ} {f : ι → ℂ → ℂ} {C : ℝ}
    (hU : IsOpen U) (hKcpt : IsCompact K) (hKU : K ⊆ U) (hKconv : Convex ℝ K)
    (hCnn : 0 ≤ C)
    (hf : ∀ i, AnalyticOn ℂ (f i) U)
    (hfb : ∀ i, ∀ z ∈ U, ‖f i z‖ ≤ C) :
    UniformEquicontinuousOn f K := by
  obtain ⟨L, hLpos, hLip⟩ := exists_cauchy_lipschitz_bound hU hKcpt hKU hKconv
  have hLC_nn : 0 ≤ L * C := mul_nonneg hLpos.le hCnn
  refine LipschitzOnWith.uniformEquicontinuousOn f (L * C).toNNReal ?_
  intro i
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro z hz w hw
  rw [Real.coe_toNNReal _ hLC_nn, dist_eq_norm, dist_eq_norm]
  exact hLip (f i) (hf i) C (hfb i) z hz w hw

/-- **Scalar Montel atom (convex compact form).** A sup-`M`-bounded family of functions
analytic on an open `U ⊆ ℂ`, restricted to a compact convex `K ⋐ U`, is relatively compact
in `K →ᵇ ℂ`. -/
theorem isCompact_closure_restrict_bddHolo
    {U K : Set ℂ} (hU : IsOpen U) (hKcpt : IsCompact K) (hKU : K ⊆ U)
    (hKconv : Convex ℝ K) {M : ℝ} (hMnn : 0 ≤ M)
    {S : Type*} (g : S → ℂ → ℂ)
    (hg_an : ∀ s, AnalyticOn ℂ (g s) U) (hg_bd : ∀ s, ∀ z ∈ U, ‖g s z‖ ≤ M)
    (hg_cont : ∀ s, ContinuousOn (g s) U) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hKcpt
    IsCompact (closure (Set.range (fun s : S =>
      BoundedContinuousFunction.mkOfCompact
        ⟨K.domRestrict (g s), ((hg_cont s).mono hKU).domRestrict⟩))) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hKcpt
  apply BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) M) (isCompact_closedBall _ _)
  · rintro f y ⟨s, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, BoundedContinuousFunction.mkOfCompact_apply]
    exact hg_bd s y.1 (hKU y.2)
  · classical
    set F_bcf : S → (K →ᵇ ℂ) :=
      fun s => BoundedContinuousFunction.mkOfCompact
        ⟨K.domRestrict (g s), ((hg_cont s).mono hKU).domRestrict⟩
    have hequi_on : UniformEquicontinuousOn g K :=
      uniformEquicontinuousOn_of_bounded_analyticOn hU hKcpt hKU hKconv hMnn hg_an hg_bd
    have hFbcf_fn : Equicontinuous (fun s : S => (⇑(F_bcf s) : K → ℂ)) :=
      (equicontinuous_restrict_iff g).mpr hequi_on.equicontinuousOn
    let u : ↥(Set.range F_bcf) → S := fun x => Classical.choose x.2
    have hu_spec : ∀ x : ↥(Set.range F_bcf), F_bcf (u x) = x.val :=
      fun x => Classical.choose_spec x.2
    have hcomp : (fun x : ↥(Set.range F_bcf) => (⇑x.val : K → ℂ)) =
        (fun s : S => (⇑(F_bcf s) : K → ℂ)) ∘ u := by
      funext x y; simp only [Function.comp]; rw [hu_spec x]
    have hrange : Equicontinuous (fun x : ↥(Set.range F_bcf) => (⇑x.val : K → ℂ)) := by
      rw [hcomp]; exact hFbcf_fn.comp u
    exact hrange

/-- Uniform equicontinuity of a bounded analytic family on an arbitrary compact subset
(no convexity assumption), via thickening `K` and a local mean-value bound. -/
theorem uniformEquicontinuousOn_of_bounded_analyticOn_of_compact
    {ι : Type*} {U K : Set ℂ} {f : ι → ℂ → ℂ} {C : ℝ}
    (hU : IsOpen U) (hKcpt : IsCompact K) (hKU : K ⊆ U) (hCnn : 0 ≤ C)
    (hf : ∀ i, AnalyticOn ℂ (f i) U)
    (hfb : ∀ i, ∀ z ∈ U, ‖f i z‖ ≤ C) :
    UniformEquicontinuousOn f K := by
  obtain ⟨δ, hδpos, hδsub⟩ := hKcpt.exists_cthickening_subset_open hU hKU
  set K' := Metric.cthickening (δ / 2) K
  have hK'cpt : IsCompact K' := hKcpt.cthickening
  have hK'U : K' ⊆ U := (Metric.cthickening_mono (by linarith) K).trans hδsub
  obtain ⟨L, hLpos, hLbd⟩ := exists_cauchy_deriv_bound hU hK'cpt hK'U
  have hmvt : ∀ i, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ / 2 →
      ‖f i x - f i y‖ ≤ L * C * dist x y := by
    intro i x hx y hy hxy
    set s := Metric.closedBall x (δ / 2)
    have hsK' : s ⊆ K' := Metric.closedBall_subset_cthickening hx (δ / 2)
    have hsU : s ⊆ U := hsK'.trans hK'U
    have hxs : x ∈ s := Metric.mem_closedBall_self (by linarith)
    have hys : y ∈ s := by rw [Metric.mem_closedBall, dist_comm]; linarith
    have hconv : Convex ℝ s := convex_closedBall x (δ / 2)
    have hderBnd : ∀ z ∈ s, ‖deriv (f i) z‖ ≤ L * C := fun z hz =>
      hLbd (f i) (hf i) C (hfb i) z (hsK' hz)
    have hhasDer : ∀ z ∈ s, HasDerivWithinAt (f i) (deriv (f i) z) s z := by
      intro z hz
      have hz_in_U : z ∈ U := hsU hz
      have hdiff : DifferentiableAt ℂ (f i) z :=
        ((hf i).differentiableOn z hz_in_U).differentiableAt (hU.mem_nhds hz_in_U)
      exact hdiff.hasDerivAt.hasDerivWithinAt
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hhasDer hderBnd hconv hxs hys
    calc ‖f i x - f i y‖ = ‖f i y - f i x‖ := norm_sub_rev _ _
      _ ≤ L * C * ‖y - x‖ := hmv
      _ = L * C * dist x y := by rw [← dist_eq_norm, dist_comm]
  rw [← uniformEquicontinuous_restrict_iff, Metric.uniformEquicontinuous_iff]
  intro ε hε
  refine ⟨min (δ / 2) (ε / (L * C + 1)), lt_min (by linarith) (by positivity), ?_⟩
  intro x y hxy i
  have hxy2 : dist (x : ℂ) (y : ℂ) < δ / 2 :=
    lt_of_lt_of_le (by rwa [Subtype.dist_eq] at hxy) (min_le_left _ _)
  have hxyε : dist (x : ℂ) (y : ℂ) < ε / (L * C + 1) :=
    lt_of_lt_of_le (by rwa [Subtype.dist_eq] at hxy) (min_le_right _ _)
  have hbd := hmvt i x.1 x.2 y.1 y.2 hxy2
  show dist (f i x.1) (f i y.1) < ε
  rw [dist_eq_norm]
  have hpos1 : (0 : ℝ) < L * C + 1 := by positivity
  calc ‖f i x.1 - f i y.1‖ ≤ L * C * dist (x : ℂ) (y : ℂ) := hbd
    _ ≤ (L * C + 1) * dist (x : ℂ) (y : ℂ) := by gcongr; linarith
    _ < (L * C + 1) * (ε / (L * C + 1)) := mul_lt_mul_of_pos_left hxyε hpos1
    _ = ε := by field_simp

/-- **Scalar Montel atom (non-convex compact form).** -/
theorem isCompact_closure_restrict_bddHolo_of_compact
    {U K : Set ℂ} (hU : IsOpen U) (hKcpt : IsCompact K) (hKU : K ⊆ U)
    {M : ℝ} (hMnn : 0 ≤ M)
    {S : Type*} (g : S → ℂ → ℂ)
    (hg_an : ∀ s, AnalyticOn ℂ (g s) U) (hg_bd : ∀ s, ∀ z ∈ U, ‖g s z‖ ≤ M)
    (hg_cont : ∀ s, ContinuousOn (g s) U) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hKcpt
    IsCompact (closure (Set.range (fun s : S =>
      BoundedContinuousFunction.mkOfCompact
        ⟨K.domRestrict (g s), ((hg_cont s).mono hKU).domRestrict⟩))) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hKcpt
  apply BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) M) (isCompact_closedBall _ _)
  · rintro f y ⟨s, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, BoundedContinuousFunction.mkOfCompact_apply]
    exact hg_bd s y.1 (hKU y.2)
  · classical
    set F_bcf : S → (K →ᵇ ℂ) :=
      fun s => BoundedContinuousFunction.mkOfCompact
        ⟨K.domRestrict (g s), ((hg_cont s).mono hKU).domRestrict⟩
    have hequi_on : UniformEquicontinuousOn g K :=
      uniformEquicontinuousOn_of_bounded_analyticOn_of_compact hU hKcpt hKU hMnn hg_an hg_bd
    have hFbcf_fn : Equicontinuous (fun s : S => (⇑(F_bcf s) : K → ℂ)) :=
      (equicontinuous_restrict_iff g).mpr hequi_on.equicontinuousOn
    let u : ↥(Set.range F_bcf) → S := fun x => Classical.choose x.2
    have hu_spec : ∀ x : ↥(Set.range F_bcf), F_bcf (u x) = x.val :=
      fun x => Classical.choose_spec x.2
    have hcomp : (fun x : ↥(Set.range F_bcf) => (⇑x.val : K → ℂ)) =
        (fun s : S => (⇑(F_bcf s) : K → ℂ)) ∘ u := by
      funext x y; simp only [Function.comp]; rw [hu_spec x]
    have hrange : Equicontinuous (fun x : ↥(Set.range F_bcf) => (⇑x.val : K → ℂ)) := by
      rw [hcomp]; exact hFbcf_fn.comp u
    exact hrange

end Montel

namespace BddHol

variable {U : Set ℂ} {K : Set ℂ} [CompactSpace K]

/-- Restriction `BddHol U → (K →ᵇ ℂ)` is a compact operator when `K` is compact convex
and `K ⊆ U` (Montel). -/
theorem isCompactOperator_restrictCLM (hU : IsOpen U) (hKcpt : IsCompact K) (hKU : K ⊆ U)
    (hKconv : Convex ℝ K) :
    IsCompactOperator (restrictCLM (U := U) hKU) := by
  show IsCompactOperator (⇑(restrictCLM (U := U) hKU).toLinearMap)
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall
    (restrictCLM (U := U) hKU).toLinearMap one_pos]
  have hatom := isCompact_closure_restrict_bddHolo hU hKcpt hKU hKconv
    (M := (1 : ℝ)) zero_le_one
    (S := ↥(closedBall (0 : BddHol U) 1))
    (g := fun s => (s : BddHol U).toFun)
    (hg_an := fun s => (s : BddHol U).analyticOn)
    (hg_bd := fun s z hz => by
      have hs : ‖(s : BddHol U)‖ ≤ 1 := by
        have := s.2
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      exact le_trans ((s : BddHol U).norm_toFun_le hz) hs)
    (hg_cont := fun s => (s : BddHol U).analyticOn.continuousOn)
  convert hatom using 3
  ext φ
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, by rwa [Metric.mem_closedBall, dist_zero_right]⟩, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨(s : BddHol U), by
      have := s.2; rwa [Metric.mem_closedBall, dist_zero_right] at this, rfl⟩

/-- Restriction `BddHol U → (K →ᵇ ℂ)` is a compact operator for any compact `K ⊆ U`
(no convexity assumption). -/
theorem isCompactOperator_restrictCLM_of_compact {U K : Set ℂ} [CompactSpace K]
    (hU : IsOpen U) (hKcpt : IsCompact K) (hKU : K ⊆ U) :
    IsCompactOperator (restrictCLM (U := U) hKU) := by
  show IsCompactOperator (⇑(restrictCLM (U := U) hKU).toLinearMap)
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall
    (restrictCLM (U := U) hKU).toLinearMap one_pos]
  have hatom := isCompact_closure_restrict_bddHolo_of_compact hU hKcpt hKU
    (M := (1 : ℝ)) zero_le_one
    (S := ↥(closedBall (0 : BddHol U) 1))
    (g := fun s => (s : BddHol U).toFun)
    (hg_an := fun s => (s : BddHol U).analyticOn)
    (hg_bd := fun s z hz => by
      have hs : ‖(s : BddHol U)‖ ≤ 1 := by
        have := s.2
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      exact le_trans ((s : BddHol U).norm_toFun_le hz) hs)
    (hg_cont := fun s => (s : BddHol U).analyticOn.continuousOn)
  convert hatom using 3
  ext φ
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, by rwa [Metric.mem_closedBall, dist_zero_right]⟩, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨(s : BddHol U), by
      have := s.2; rwa [Metric.mem_closedBall, dist_zero_right] at this, rfl⟩

end BddHol

/-! ## Complex-linear sheaf structures and the `H⁰ ≅ ℂ` theorem -/

section H0Constant

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-- `holomorphicSheaf` is a complex-linear sheaf. -/
noncomputable instance linearSheaf_holomorphicSheaf :
    RiemannSurface.EulerCharacteristic.LinearSheaf (holomorphicSheaf (X := X)) where
  module U := (inferInstance : Module ℂ (Holo (X := X) U))
  res_smul := by
    intro U V h c s
    apply Subtype.ext
    funext x
    rfl

lemma holoRes_smul {U V : Opens X} (h : V ≤ U) (c : ℂ) (f : Holo (X := X) U) :
    holoRes (X := X) h (c • f) = c • holoRes (X := X) h f := by
  apply Subtype.ext
  funext x
  rfl

/-- A holomorphic function on a compact connected complex manifold is constant. -/
theorem holo_eq_const_of_compactSpace [CompactSpace X] [ConnectedSpace X]
    (s : Holo (X := X) (⊤ : Opens X)) (x y : X) :
    s.1 ⟨x, trivial⟩ = s.1 ⟨y, trivial⟩ := by
  let f : X → ℂ := fun z => s.1 ⟨z, trivial⟩
  have hs : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : (⊤ : Opens X) => s.1 z) := s.2
  have hfOn : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (⊤ : Set X) :=
    (mdifferentiableOn_iff_subtype (⊤ : Opens X) f).mpr (by simpa [f] using hs)
  have hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
    intro z
    exact (hfOn z trivial).mdifferentiableAt (isOpen_univ.mem_nhds trivial)
  have hconst := hf.apply_eq_of_compactSpace (I := 𝓘(ℂ)) x y
  simpa [f] using hconst

/-- The module structure on `Holo (⊤ : Opens X)` used by the Čech complex of
`holomorphicSheaf` (the `LinearSheaf` instance is definitionally the standard one). -/
@[instance_reducible] noncomputable def holoTopModuleLinear :
    Module ℂ (Holo (X := X) (⊤ : Opens X)) :=
  RiemannSurface.EulerCharacteristic.linearSheafModule (holomorphicSheaf (X := X)) (⊤ : Opens X)

attribute [local instance] holoTopModuleLinear

/-- Evaluation at a chosen point gives a complex-linear equivalence
`Γ(X, O_X) ≃ₗ[ℂ] ℂ` on a compact connected complex manifold. -/
noncomputable def holoTopLinearEquivAt [CompactSpace X] [ConnectedSpace X] (x0 : X) :
    Holo (X := X) (⊤ : Opens X) ≃ₗ[ℂ] ℂ where
  toFun s := s.1 ⟨x0, trivial⟩
  invFun c := ⟨fun _ => c, mdifferentiable_const⟩
  map_add' s t := rfl
  map_smul' c s := rfl
  left_inv s := by
    apply Subtype.ext
    funext x
    have h := holo_eq_const_of_compactSpace (X := X) s x x0
    change s.1 ⟨x0, trivial⟩ = s.1 x
    exact h.symm
  right_inv c := rfl

/-- Canonical complex-linear equivalence `Γ(X, O_X) ≃ₗ[ℂ] ℂ`. -/
noncomputable def holoTopLinearEquiv [CompactSpace X] [ConnectedSpace X] :
    Holo (X := X) (⊤ : Opens X) ≃ₗ[ℂ] ℂ :=
  holoTopLinearEquivAt (X := X) (Classical.arbitrary X)

/-- `Γ(X, O_X)` is one-dimensional over `ℂ`. -/
lemma finrank_holoTop [CompactSpace X] [ConnectedSpace X] :
    Module.finrank ℂ (Holo (X := X) (⊤ : Opens X)) = 1 := by
  rw [(holoTopLinearEquiv (X := X)).finrank_eq]
  simp

/-- `Čech H⁰` of `O_X` on any finite cover is `≃ₗ[ℂ] ℂ`. -/
noncomputable def cechH0HoloLinearEquiv [CompactSpace X] [ConnectedSpace X]
    (𝒰 : FiniteCover X) (x0 : X) :
    CechH0 (holomorphicSheaf (X := X)) 𝒰 ≃ₗ[ℂ] ℂ :=
  (RiemannSurface.EulerCharacteristic.cechH0LinearEquiv
    (ℱ := holomorphicSheaf (X := X)) 𝒰).trans
    (holoTopLinearEquivAt (X := X) x0)

lemma finrank_cechH0Holo [CompactSpace X] [ConnectedSpace X]
    (𝒰 : FiniteCover X) (x0 : X) :
    Module.finrank ℂ (CechH0 (holomorphicSheaf (X := X)) 𝒰) = 1 := by
  rw [(cechH0HoloLinearEquiv 𝒰 x0).finrank_eq]
  simp

end H0Constant

/-! ## The abstract sup-norm Čech model and the Leray interface -/

section DiskOverlapModel

/-- Geometric data for a bounded-holomorphic sup-norm Čech cochain model: a finite index
`J` of overlaps, on each overlap an open planar set `Uov p` (the cover side) and a compact
shrinking `Kov p ⋐ Uov p`. -/
structure DiskOverlapData where
  /-- The finite index of overlaps. -/
  J : Type
  [fintypeJ : Fintype J]
  [decEqJ : DecidableEq J]
  /-- Chart-image of each overlap on the cover. -/
  Uov : J → Set ℂ
  hUov : ∀ p, IsOpen (Uov p)
  /-- Relatively compact shrinking of each overlap. -/
  Kov : J → Set ℂ
  hKcpt : ∀ p, IsCompact (Kov p)
  hKU : ∀ p, Kov p ⊆ Uov p

attribute [instance] DiskOverlapData.fintypeJ DiskOverlapData.decEqJ

namespace DiskOverlapData

variable (d : DiskOverlapData)

noncomputable instance compactSpace (p : d.J) : CompactSpace (d.Kov p) :=
  isCompact_iff_compactSpace.mp (d.hKcpt p)

/-- Cover-side 1-cochains: bounded holomorphic functions on each overlap. -/
abbrev Ccov : Type := ∀ p : d.J, BddHol (d.Uov p)

/-- Shrinking-side 1-cochains: bounded continuous functions on each compact shrinking. -/
abbrev Cshr : Type := ∀ p : d.J, (d.Kov p →ᵇ ℂ)

noncomputable instance : NormedAddCommGroup d.Ccov := inferInstance
noncomputable instance : NormedSpace ℂ d.Ccov := inferInstance
noncomputable instance : NormedAddCommGroup d.Cshr := inferInstance
noncomputable instance : NormedSpace ℂ d.Cshr := inferInstance

noncomputable instance : CompleteSpace d.Ccov := by
  haveI : ∀ p, CompleteSpace (BddHol (d.Uov p)) := fun p => BddHol.completeSpace (d.hUov p)
  infer_instance

noncomputable instance : CompleteSpace d.Cshr := inferInstance

/-- Componentwise restriction of cover 1-cochains to the shrinkings. -/
noncomputable def rhoRaw : d.Ccov →L[ℂ] d.Cshr :=
  ContinuousLinearMap.pi (fun p => (BddHol.restrictCLM (d.hKU p)).comp
    (ContinuousLinearMap.proj p))

@[simp] theorem rhoRaw_apply (f : d.Ccov) (p : d.J) :
    d.rhoRaw f p = BddHol.restrictCLM (d.hKU p) (f p) := by
  simp [rhoRaw, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]

/-- The restriction `rhoRaw` is compact by the scalar Montel theorem and finite products
of compact operators. -/
theorem rhoRaw_compact : IsCompactOperator d.rhoRaw := by
  apply isCompactOperator_pi (fun p => BddHol.restrictCLM (d.hKU p))
  intro p
  exact BddHol.isCompactOperator_restrictCLM_of_compact (d.hUov p) (d.hKcpt p) (d.hKU p)

end DiskOverlapData

/-- The bounded sup-norm Čech differential data on a `DiskOverlapData`.  The field
`leray` is the genuine analytic disk-acyclicity/Leray surjectivity witness; the field
`comparison` is supplied separately by `CechH1LerayModel` below. -/
structure Coboundaries (d : DiskOverlapData) where
  /-- 0-cochain Banach space on the shrinking. -/
  C0 : Type
  [ng0 : NormedAddCommGroup C0]
  [ns0 : NormedSpace ℂ C0]
  [cs0 : CompleteSpace C0]
  /-- 2-cochain Banach space on the shrinking. -/
  C2 : Type
  [ng2 : NormedAddCommGroup C2]
  [ns2 : NormedSpace ℂ C2]
  /-- 2-cochain Banach space on the cover. -/
  C2cov : Type
  [ng2c : NormedAddCommGroup C2cov]
  [ns2c : NormedSpace ℂ C2cov]
  /-- The shrinking-side `δ⁰`. -/
  δ0 : C0 →L[ℂ] d.Cshr
  /-- The shrinking-side `δ¹`. -/
  δ1 : d.Cshr →L[ℂ] C2
  /-- The cover-side `δ¹`. -/
  δ1cov : d.Ccov →L[ℂ] C2cov
  /-- `δ¹ ∘ δ⁰ = 0`. -/
  hδδ : δ1.comp δ0 = 0
  /-- Restriction carries cover cocycles to shrinking cocycles. -/
  hcomm : ∀ x : d.Ccov, δ1cov x = 0 → δ1 (d.rhoRaw x) = 0
  /-- **Leray surjectivity / disk acyclicity.** Every shrinking cocycle is a shrinking
  coboundary plus the restriction of a cover cocycle. -/
  leray : ∀ s : d.Cshr, δ1 s = 0 →
    ∃ (η : C0) (x : d.Ccov), δ1cov x = 0 ∧ s = δ0 η + d.rhoRaw x

attribute [instance] Coboundaries.ng0 Coboundaries.ns0 Coboundaries.cs0
  Coboundaries.ng2 Coboundaries.ns2 Coboundaries.ng2c Coboundaries.ns2c

namespace Coboundaries

variable {d : DiskOverlapData} (c : Coboundaries d)

/-- Cover-side cocycles `Z¹(cover)`. -/
noncomputable def Z1cov : Submodule ℂ d.Ccov := LinearMap.ker c.δ1cov.toLinearMap

/-- Shrinking-side cocycles `Z¹(shrinking)`. -/
noncomputable def Z1shr : Submodule ℂ d.Cshr := LinearMap.ker c.δ1.toLinearMap

theorem isClosed_Z1cov : IsClosed (c.Z1cov : Set d.Ccov) := c.δ1cov.isClosed_ker

theorem isClosed_Z1shr : IsClosed (c.Z1shr : Set d.Cshr) := c.δ1.isClosed_ker

noncomputable instance : CompleteSpace c.Z1cov := c.δ1cov.isClosed_ker.completeSpace_coe
noncomputable instance : CompleteSpace c.Z1shr := c.δ1.isClosed_ker.completeSpace_coe

/-- The coboundary `C⁰ → Z¹(shrinking)`. -/
noncomputable def δ : c.C0 →L[ℂ] c.Z1shr :=
  c.δ0.codRestrict c.Z1shr fun x => by
    show c.δ1 (c.δ0 x) = 0
    have := congrArg (fun T => T x) c.hδδ
    simpa using this

/-- The restriction `Z¹(cover) → Z¹(shrinking)`. -/
noncomputable def ρ : c.Z1cov →L[ℂ] c.Z1shr :=
  (d.rhoRaw.comp c.Z1cov.subtypeL).codRestrict c.Z1shr fun x => c.hcomm x.1 x.2

theorem subtypeL_comp_ρ :
    c.Z1shr.subtypeL.comp c.ρ = d.rhoRaw.comp c.Z1cov.subtypeL := by
  ext x; rfl

theorem ρ_compact : IsCompactOperator c.ρ := by
  apply isCompactOperator_of_subtypeL_comp c.isClosed_Z1shr c.ρ
  rw [c.subtypeL_comp_ρ]
  exact d.rhoRaw_compact.comp_clm c.Z1cov.subtypeL

/-- The sup-norm `H¹` of the shrinking model: `Z¹(shrinking) / B¹`. -/
abbrev supH1 : Type := c.Z1shr ⧸ LinearMap.range c.δ.toLinearMap

/-- Finiteness of the sup-norm `H¹` from Leray surjectivity and compact restriction. -/
theorem finiteDimensional_supH1
    (hsurj : Function.Surjective (fun p : c.C0 × c.Z1cov => c.δ p.1 + c.ρ p.2)) :
    FiniteDimensional ℂ c.supH1 :=
  finiteDimensional_h1_of_leray_compact c.δ c.ρ hsurj c.ρ_compact

end Coboundaries

/-- Leray surjectivity is equivalent to the `leray` field of the model. -/
theorem leray_surjective (d : DiskOverlapData) (c : Coboundaries d) :
    Function.Surjective (fun p : c.C0 × c.Z1cov => c.δ p.1 + c.ρ p.2) := by
  intro t
  have ht : c.δ1 t.1 = 0 := t.2
  obtain ⟨η, x, hx, heq⟩ := c.leray t.1 ht
  refine ⟨(η, ⟨x, hx⟩), ?_⟩
  apply Subtype.ext
  show c.δ0 η + d.rhoRaw x = t.1
  exact heq.symm

/-- A complete bounded-holomorphic Leray model for the concrete Čech `H¹` of
`holomorphicSheaf` on a finite cover.  The last field is the comparison between the
concrete finite-cover Čech `H¹` and the sup-norm `H¹`; this is where the
`refinement`/germ-to-bounded-holomorphic comparison enters. -/
structure CechH1LerayModel (X : Type) [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (𝒰 : FiniteCover X) where
  /-- The geometric overlap data of the model. -/
  data : DiskOverlapData
  /-- The sup-norm Čech differential data, including Leray/disk acyclicity. -/
  cob : Coboundaries data
  /-- The comparison `Čech H¹(O_X) ≃ₗ[ℂ] supH1` of the model. -/
  comparison :
    CechH1 (holomorphicSheaf (X := X)) 𝒰 ≃ₗ[ℂ] cob.supH1

/-- **Finite-dimensionality of Čech `H¹` from a Leray model.** Given a
`CechH1LerayModel` for `holomorphicSheaf` on `𝒰`, the concrete Čech `H¹` is
finite-dimensional.  The analytic Leray/disk-acyclicity content and the comparison are
explicit fields of the model; all functional-analysis content is proved above. -/
theorem finiteDimensional_cechH1_of_lerayModel
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {𝒰 : FiniteCover X}
    (M : CechH1LerayModel X 𝒰) :
    FiniteDimensional ℂ (CechH1 (holomorphicSheaf (X := X)) 𝒰) := by
  haveI : FiniteDimensional ℂ M.cob.supH1 :=
    M.cob.finiteDimensional_supH1 (leray_surjective M.data M.cob)
  exact M.comparison.symm.finiteDimensional

/-- The same finiteness statement phrased directly for a model's data/coboundaries. -/
theorem finiteDimensional_cechH1_of_model
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {𝒰 : FiniteCover X}
    (M : CechH1LerayModel X 𝒰) :
    FiniteDimensional ℂ (CechH1 (holomorphicSheaf (X := X)) 𝒰) :=
  finiteDimensional_cechH1_of_lerayModel M

end DiskOverlapModel

namespace DiskOverlapModel

/-- A Leray model specifically attached to the inner cover of a `ChartDiskCover`. -/
abbrev ChartDiskLerayModel {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (𝒟 : ChartDiskCover X) :
    Type _ :=
  CechH1LerayModel X 𝒟.innerFiniteCover

/-- Main finiteness theorem for `O_X` on the inner cover of a `ChartDiskCover`, from a
Leray model. -/
theorem finiteDimensional_cechH1_chartDisk
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (𝒟 : ChartDiskCover X)
    (M : ChartDiskLerayModel 𝒟) :
    FiniteDimensional ℂ (CechH1 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover) :=
  finiteDimensional_cechH1_of_lerayModel M

/-- Shorter alias for the finiteness theorem. -/
theorem finiteDimensional_cechH1
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {𝒰 : FiniteCover X}
    (M : CechH1LerayModel X 𝒰) :
    FiniteDimensional ℂ (CechH1 (holomorphicSheaf (X := X)) 𝒰) :=
  finiteDimensional_cechH1_of_lerayModel M

/-- The genus attached to the sup-norm `H¹` of a Leray model. -/
noncomputable def genusOfLerayModel
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {𝒰 : FiniteCover X}
    (M : CechH1LerayModel X 𝒰) : ℕ :=
  Module.finrank ℂ M.cob.supH1

lemma genusOfLerayModel_eq_cechH1_finrank
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {𝒰 : FiniteCover X}
    (M : CechH1LerayModel X 𝒰) :
    genusOfLerayModel M =
      Module.finrank ℂ (CechH1 (holomorphicSheaf (X := X)) 𝒰) := by
  rw [M.comparison.finrank_eq]
  rfl

/-- Conditional cover independence: if two chart-disk covers carry Leray models whose
sup-norm `H¹` dimensions agree (the common sheaf-cohomology value), then their concrete
Čech `H¹` dimensions agree. -/
theorem finrank_cechH1_eq_of_lerayModels
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {𝒰 𝒱 : FiniteCover X}
    (M𝒰 : CechH1LerayModel X 𝒰) (M𝒱 : CechH1LerayModel X 𝒱)
    (h : Module.finrank ℂ M𝒰.cob.supH1 = Module.finrank ℂ M𝒱.cob.supH1) :
    Module.finrank ℂ (CechH1 (holomorphicSheaf (X := X)) 𝒰) =
      Module.finrank ℂ (CechH1 (holomorphicSheaf (X := X)) 𝒱) := by
  haveI : FiniteDimensional ℂ M𝒰.cob.supH1 :=
    M𝒰.cob.finiteDimensional_supH1 (leray_surjective M𝒰.data M𝒰.cob)
  haveI : FiniteDimensional ℂ M𝒱.cob.supH1 :=
    M𝒱.cob.finiteDimensional_supH1 (leray_surjective M𝒱.data M𝒱.cob)
  rw [M𝒰.comparison.finrank_eq, M𝒱.comparison.finrank_eq]
  exact h

end DiskOverlapModel

/-- A Leray model attached to a `ChartDiskCover` (its inner cover). -/
abbrev ChartDiskLerayModel {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (𝒟 : ChartDiskCover X) :
    Type _ :=
  CechH1LerayModel X 𝒟.innerFiniteCover

/-- **Main finiteness theorem for `O_X`.** On the inner cover of a `ChartDiskCover`,
given a Leray model, the concrete Čech `H¹` of `O_X` is finite-dimensional. -/
theorem finiteDimensional_cechH1_chartDisk
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (𝒟 : ChartDiskCover X)
    (M : ChartDiskLerayModel 𝒟) :
    FiniteDimensional ℂ (CechH1 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover) :=
  finiteDimensional_cechH1_of_lerayModel M

/-- **Finiteness of Čech `H¹` for `O_X`** from a Leray model on an arbitrary finite
cover. -/
theorem finiteDimensional_cechH1
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {𝒰 : FiniteCover X}
    (M : CechH1LerayModel X 𝒰) :
    FiniteDimensional ℂ (CechH1 (holomorphicSheaf (X := X)) 𝒰) :=
  finiteDimensional_cechH1_of_lerayModel M

/-- The genus attached to the sup-norm `H¹` of a Leray model. -/
noncomputable def genusOfLerayModel
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {𝒰 : FiniteCover X}
    (M : CechH1LerayModel X 𝒰) : ℕ :=
  DiskOverlapModel.genusOfLerayModel M

lemma genusOfLerayModel_eq_cechH1_finrank
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {𝒰 : FiniteCover X}
    (M : CechH1LerayModel X 𝒰) :
    genusOfLerayModel M =
      Module.finrank ℂ (CechH1 (holomorphicSheaf (X := X)) 𝒰) :=
  DiskOverlapModel.genusOfLerayModel_eq_cechH1_finrank M

/-- Conditional cover independence of `dim H¹(O_X)` from two Leray models whose
sup-norm `H¹` dimensions agree. -/
theorem finrank_cechH1_eq_of_lerayModels
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {𝒰 𝒱 : FiniteCover X}
    (M𝒰 : CechH1LerayModel X 𝒰)
    (M𝒱 : CechH1LerayModel X 𝒱)
    (h : Module.finrank ℂ M𝒰.cob.supH1 = Module.finrank ℂ M𝒱.cob.supH1) :
    Module.finrank ℂ (CechH1 (holomorphicSheaf (X := X)) 𝒰) =
      Module.finrank ℂ (CechH1 (holomorphicSheaf (X := X)) 𝒱) :=
  DiskOverlapModel.finrank_cechH1_eq_of_lerayModels M𝒰 M𝒱 h


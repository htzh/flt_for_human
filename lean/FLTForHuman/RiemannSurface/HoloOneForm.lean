/-
# Fixed-cover holomorphic 1-forms and the algebraic genus bound

This module implements Layer 1 of `SerreDuality.md`: holomorphic 1-forms on the
fixed chart-disk cover `𝒟.innerFiniteCover`, the algebraic upper bound
`finrank ℂ (HoloOneForm 𝒟) ≤ AlgebraicCurve.genus ℂ (MeroField X)`, and the
differential-order bridge to `canonicalDivisorOf`.
-/

import FLTForHuman.RiemannSurface.ChartDiskCover
import FLTForHuman.RiemannSurface.MeroFieldBridge
import FLTForHuman.AlgebraicCurve.Canonical.RegularDifferentialsFinrank
import FLTForHuman.AlgebraicCurve.AbelJacobi.PrimitiveAlong

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped Manifold ContDiff Topology
open TopologicalSpace Filter
open AlgebraicCurve
open RiemannSurface.AnalyticOD

namespace RiemannSurface

open RiemannSurface.MeroField

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The image in `ℂ` of an inner chart disk of `𝒟`. -/
noncomputable def chartTarget (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) : Set ℂ :=
  (extChartAt 𝓘(ℂ) (𝒟.center i)) '' ((𝒟.innerDisk i : Opens X) : Set X)

/-- The chart transition `τ_ij = ψ_j ∘ ψ_i⁻¹` on the overlap of two inner chart disks. -/
noncomputable def chartTransition (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n) (z : ℂ) : ℂ :=
  extChartAt 𝓘(ℂ) (𝒟.center j) ((extChartAt 𝓘(ℂ) (𝒟.center i)).symm z)

/-- The overlap of two inner chart disks, read in the chart `i`: coordinates in the target
of the chart at `center i` whose back-image lies in both inner disks. -/
noncomputable def chartOverlap (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n) : Set ℂ :=
  { z | z ∈ chartTarget 𝒟 i ∧
    (extChartAt 𝓘(ℂ) (𝒟.center i)).symm z ∈ ((𝒟.innerDisk j : Opens X) : Set X) }

/-- Holomorphic 1-forms on the fixed chart-disk cover, as coefficient families satisfying
holomorphicity on each inner chart target and the cotangent transition law. -/
noncomputable def holoOneFormSubmodule (𝒟 : ChartDiskCover X) :
    Submodule ℂ (∀ i : Fin 𝒟.n, ℂ → ℂ) where
  carrier := { h |
    (∀ (i : Fin 𝒟.n) (z : ℂ), z ∈ chartTarget 𝒟 i → AnalyticAt ℂ (h i) z) ∧
    (∀ (i j : Fin 𝒟.n) (z : ℂ), z ∈ chartOverlap 𝒟 i j →
      h i z = h j (chartTransition 𝒟 i j z) * deriv (chartTransition 𝒟 i j) z) ∧
    (∀ (i : Fin 𝒟.n) (z : ℂ), z ∉ chartTarget 𝒟 i → h i z = 0) }
  zero_mem' := by
    refine ⟨?_, ?_, ?_⟩
    · intro i z _
      exact analyticAt_const (v := (0 : ℂ))
    · intro i j z _; simp
    · intro i z _; rfl
  add_mem' := by
    rintro f g ⟨hf_an, hf_tr, hf_off⟩ ⟨hg_an, hg_tr, hg_off⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i z hz
      simpa [Pi.add_apply] using (hf_an i z hz).add (hg_an i z hz)
    · intro i j z hz
      have hf := hf_tr i j z hz
      have hg := hg_tr i j z hz
      simp only [Pi.add_apply, hf, hg]
      ring
    · intro i z hz
      simp [Pi.add_apply, hf_off i z hz, hg_off i z hz]
  smul_mem' := by
    rintro c f ⟨hf_an, hf_tr, hf_off⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i z hz
      exact (hf_an i z hz).const_smul (c := c)
    · intro i j z hz
      have hf := hf_tr i j z hz
      simp only [Pi.smul_apply, smul_eq_mul, hf]
      ring
    · intro i z hz
      simp [Pi.smul_apply, hf_off i z hz]

/-- The complex vector space of holomorphic 1-forms on the fixed chart-disk cover `𝒟`. -/
abbrev HoloOneForm (𝒟 : ChartDiskCover X) : Type _ := holoOneFormSubmodule 𝒟

namespace HoloOneForm

variable {𝒟 : ChartDiskCover X}

/-- The chart coefficient of a holomorphic 1-form in the chart `i`. -/
def coeff (η : HoloOneForm 𝒟) (i : Fin 𝒟.n) : ℂ → ℂ := η.1 i

lemma coeff_apply (η : HoloOneForm 𝒟) (i : Fin 𝒟.n) (z : ℂ) :
    coeff η i z = (η : ∀ i : Fin 𝒟.n, ℂ → ℂ) i z := rfl

lemma coeff_analytic (η : HoloOneForm 𝒟) (i : Fin 𝒟.n) {z : ℂ}
    (hz : z ∈ chartTarget 𝒟 i) : AnalyticAt ℂ (coeff η i) z :=
  η.2.1 i z hz

lemma coeff_transition (η : HoloOneForm 𝒟) {i j : Fin 𝒟.n} {z : ℂ}
    (hz : z ∈ chartOverlap 𝒟 i j) :
    coeff η i z = coeff η j (chartTransition 𝒟 i j z) *
      deriv (chartTransition 𝒟 i j) z :=
  η.2.2.1 i j z hz

lemma coeff_eq_zero_of_not_mem (η : HoloOneForm 𝒟) (i : Fin 𝒟.n) {z : ℂ}
    (hz : z ∉ chartTarget 𝒟 i) : coeff η i z = 0 :=
  η.2.2.2 i z hz

@[simp] lemma coeff_zero (i : Fin 𝒟.n) : coeff (0 : HoloOneForm 𝒟) i = 0 := rfl

@[simp] lemma coeff_add (η ξ : HoloOneForm 𝒟) (i : Fin 𝒟.n) :
    coeff (η + ξ) i = coeff η i + coeff ξ i := rfl

@[simp] lemma coeff_smul (c : ℂ) (η : HoloOneForm 𝒟) (i : Fin 𝒟.n) :
    coeff (c • η) i = c • coeff η i := rfl

@[ext] lemma ext {η ξ : HoloOneForm 𝒟}
    (h : ∀ i : Fin 𝒟.n, coeff η i = coeff ξ i) : η = ξ := by
  apply Subtype.ext
  funext i
  exact h i

/-- Evaluation of the chart coefficient of `η` at a coordinate `z` in chart `i`. -/
def evalAt (η : HoloOneForm 𝒟) (i : Fin 𝒟.n) (z : ℂ) : ℂ := coeff η i z

/-- Evaluation of the chart coefficient at the image of a point `P` of the chart disk. -/
noncomputable def evalAtPoint (η : HoloOneForm 𝒟) (i : Fin 𝒟.n) (P : X) : ℂ :=
  coeff η i (extChartAt 𝓘(ℂ) (𝒟.center i) P)

@[simp] lemma evalAt_apply (η : HoloOneForm 𝒟) (i : Fin 𝒟.n) (z : ℂ) :
    evalAt η i z = coeff η i z := rfl

@[simp] lemma evalAtPoint_apply (η : HoloOneForm 𝒟) (i : Fin 𝒟.n) (P : X) :
    evalAtPoint η i P = coeff η i (extChartAt 𝓘(ℂ) (𝒟.center i) P) := rfl

/-- Restriction of a chart coefficient to a subset of the chart target. -/
def restrictCoeff (η : HoloOneForm 𝒟) (i : Fin 𝒟.n) (U : Set ℂ) : U → ℂ :=
  fun z => coeff η i z.1

lemma restrictCoeff_apply (η : HoloOneForm 𝒟) (i : Fin 𝒟.n) (U : Set ℂ) (z : U) :
    restrictCoeff η i U z = coeff η i z.1 := rfl

end HoloOneForm


/-! ## Elementary chart and meromorphy helpers -/

section ChartHelpers

variable {𝒟 : ChartDiskCover X}

lemma mem_chartTarget_iff (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) {z : ℂ} :
    z ∈ chartTarget 𝒟 i ↔
      z ∈ Metric.ball (extChartAt 𝓘(ℂ) (𝒟.center i) (𝒟.center i)) (𝒟.innerRadius i) := by
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact (𝒟.mem_innerDisk_iff.mp hP).2
  · intro hz
    let e := extChartAt 𝓘(ℂ) (𝒟.center i)
    have hzt : z ∈ e.target :=
      𝒟.closedBall_inner_subset_target i (Metric.ball_subset_closedBall hz)
    refine ⟨e.symm z, ?_, ?_⟩
    · rw [𝒟.mem_innerDisk_iff]
      exact ⟨e.map_target hzt, by rw [e.right_inv hzt]; exact hz⟩
    · exact e.right_inv hzt

lemma chartTarget_subset_target (i : Fin 𝒟.n) :
    chartTarget 𝒟 i ⊆ (extChartAt 𝓘(ℂ) (𝒟.center i)).target := by
  intro z hz
  exact 𝒟.closedBall_inner_subset_target i
    (Metric.ball_subset_closedBall ((mem_chartTarget_iff 𝒟 i).mp hz))

lemma extChartAt_symm_mem_innerDisk_of_mem_chartTarget (i : Fin 𝒟.n) {z : ℂ}
    (hz : z ∈ chartTarget 𝒟 i) :
    (extChartAt 𝓘(ℂ) (𝒟.center i)).symm z ∈ (𝒟.innerDisk i : Set X) := by
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  have hzt : z ∈ e.target := chartTarget_subset_target i hz
  rw [𝒟.mem_innerDisk_iff]
  refine ⟨e.map_target hzt, ?_⟩
  rw [e.right_inv hzt]
  exact (mem_chartTarget_iff 𝒟 i).mp hz

lemma mem_chartOverlap_iff {i j : Fin 𝒟.n} {z : ℂ} :
    z ∈ chartOverlap 𝒟 i j ↔
      z ∈ chartTarget 𝒟 i ∧
        (extChartAt 𝓘(ℂ) (𝒟.center i)).symm z ∈ (𝒟.innerDisk j : Set X) := by
  rfl

lemma chartOverlap_mem_chartTarget_left {i j : Fin 𝒟.n} {z : ℂ}
    (hz : z ∈ chartOverlap 𝒟 i j) : z ∈ chartTarget 𝒟 i := hz.1

lemma chartOverlap_symm_mem_innerDisk_left {i j : Fin 𝒟.n} {z : ℂ}
    (hz : z ∈ chartOverlap 𝒟 i j) :
    (extChartAt 𝓘(ℂ) (𝒟.center i)).symm z ∈ (𝒟.innerDisk i : Set X) :=
  extChartAt_symm_mem_innerDisk_of_mem_chartTarget i hz.1

lemma chartOverlap_symm_mem_innerDisk_right {i j : Fin 𝒟.n} {z : ℂ}
    (hz : z ∈ chartOverlap 𝒟 i j) :
    (extChartAt 𝓘(ℂ) (𝒟.center i)).symm z ∈ (𝒟.innerDisk j : Set X) :=
  (mem_chartOverlap_iff).mp hz |>.2

lemma chartTransition_mem_chartTarget (i j : Fin 𝒟.n) {z : ℂ}
    (hz : z ∈ chartOverlap 𝒟 i j) :
    chartTransition 𝒟 i j z ∈ chartTarget 𝒟 j := by
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  let Q := e.symm z
  have hzt : z ∈ e.target := chartTarget_subset_target i hz.1
  have hQj : Q ∈ (𝒟.innerDisk j : Set X) := (mem_chartOverlap_iff).mp hz |>.2
  refine ⟨Q, hQj, ?_⟩
  simp only [chartTransition, Q]
  rfl

lemma chartOverlap_mem_chartTarget_right (i j : Fin 𝒟.n) {z : ℂ}
    (hz : z ∈ chartOverlap 𝒟 i j) :
    chartTransition 𝒟 i j z ∈ chartTarget 𝒟 j :=
  chartTransition_mem_chartTarget i j hz

lemma eventually_mem_chartOverlap {i j : Fin 𝒟.n} {z : ℂ}
    (hz : z ∈ chartOverlap 𝒟 i j) :
    ∀ᶠ w in 𝓝 z, w ∈ chartOverlap 𝒟 i j := by
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  let Q := e.symm z
  have hzT : z ∈ chartTarget 𝒟 i := hz.1
  have hzt : z ∈ e.target := chartTarget_subset_target i hzT
  have hQj : Q ∈ (𝒟.innerDisk j : Set X) := (mem_chartOverlap_iff).mp hz |>.2
  have hcont : Tendsto e.symm (𝓝 z) (𝓝 Q) := by
    have h := (continuousAt_extChartAt_symm'' hzt).tendsto
    simpa [e, Q, ctr, φ, extChartAt] using h
  have hVj : ∀ᶠ w in 𝓝 z, e.symm w ∈ (𝒟.innerDisk j : Set X) :=
    hcont.eventually ((𝒟.innerDisk j).isOpen.mem_nhds hQj)
  have hball : ∀ᶠ w in 𝓝 z,
      w ∈ Metric.ball (e (𝒟.center i)) (𝒟.innerRadius i) :=
    (Metric.isOpen_ball).mem_nhds ((mem_chartTarget_iff 𝒟 i).mp hzT)
  filter_upwards [hVj, hball] with w hwj hwb
  exact ⟨(mem_chartTarget_iff 𝒟 i).mpr hwb, hwj⟩

/-- Analyticity of the transition between canonical charts at arbitrary points of overlap. -/
private lemma analyticAt_chartTransition_aux (P Q : X) {w : ℂ}
    (hw : w ∈ (extChartAt 𝓘(ℂ) Q).target)
    (hx : (extChartAt 𝓘(ℂ) Q).symm w ∈ (extChartAt 𝓘(ℂ) P).source) :
    AnalyticAt ℂ (extChartAt 𝓘(ℂ) P ∘ (extChartAt 𝓘(ℂ) Q).symm) w := by
  have hcd := contDiffOn_ext_coord_change (I := 𝓘(ℂ)) (n := ω) P Q
  have hsrc : ((extChartAt 𝓘(ℂ) Q).symm ≫ extChartAt 𝓘(ℂ) P).source ∈ 𝓝 w := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    refine Filter.inter_mem (extChartAt_target_mem_nhds' hw) ?_
    exact (continuousAt_extChartAt_symm'' hw).preimage_mem_nhds
      (extChartAt_source_mem_nhds' hx)
  exact (hcd.contDiffAt hsrc).analyticAt

/-- The derivative of a canonical chart transition is a unit. -/
private lemma deriv_chartTransition_aux_ne_zero (P Q : X) {w : ℂ}
    (hw : w ∈ (extChartAt 𝓘(ℂ) Q).target)
    (hx : (extChartAt 𝓘(ℂ) Q).symm w ∈ (extChartAt 𝓘(ℂ) P).source) :
    deriv (extChartAt 𝓘(ℂ) P ∘ (extChartAt 𝓘(ℂ) Q).symm) w ≠ 0 := by
  let φP := extChartAt 𝓘(ℂ) P
  let φQ := extChartAt 𝓘(ℂ) Q
  let τ : ℂ → ℂ := φP ∘ φQ.symm
  let σ : ℂ → ℂ := φQ ∘ φP.symm
  have hxQsrc : φQ.symm w ∈ φQ.source := φQ.map_target hw
  have hτw_tgt : τ w ∈ φP.target := φP.map_source hx
  have hτw_inv : φP.symm (τ w) = φQ.symm w := φP.left_inv hx
  have hτa : AnalyticAt ℂ τ w := analyticAt_chartTransition_aux P Q hw hx
  have hσa : AnalyticAt ℂ σ (τ w) := by
    refine analyticAt_chartTransition_aux Q P hτw_tgt ?_
    rw [hτw_inv]
    exact hxQsrc
  have hid : (σ ∘ τ) =ᶠ[𝓝 w] id := by
    have h1 : ∀ᶠ z in 𝓝 w, z ∈ φQ.target :=
      (isOpen_extChartAt_target (I := 𝓘(ℂ)) Q).mem_nhds hw
    have h2 : ∀ᶠ z in 𝓝 w, φQ.symm z ∈ φP.source := by
      refine (continuousAt_extChartAt_symm'' hw).preimage_mem_nhds ?_
      exact (isOpen_extChartAt_source (I := 𝓘(ℂ)) P).mem_nhds hx
    filter_upwards [h1, h2] with z hz1 hz2
    simp only [σ, τ, Function.comp_apply, id_eq]
    rw [φP.left_inv hz2, φQ.right_inv hz1]
  have hcomp : HasDerivAt (σ ∘ τ) (deriv σ (τ w) * deriv τ w) w := by
    have hτder : HasDerivAt τ (deriv τ w) w := hτa.differentiableAt.hasDerivAt
    have hσder : HasDerivAt σ (deriv σ (τ w)) (τ w) := hσa.differentiableAt.hasDerivAt
    exact HasDerivAt.comp (h := τ) (x := w) hσder hτder
  have hone : deriv σ (τ w) * deriv τ w = 1 := by
    rw [← hcomp.deriv]
    rw [hid.deriv_eq]
    exact deriv_id w
  intro h0
  rw [h0, mul_zero] at hone
  exact zero_ne_one hone

lemma analyticAt_chartTransition (i j : Fin 𝒟.n) {z : ℂ}
    (hz : z ∈ chartOverlap 𝒟 i j) :
    AnalyticAt ℂ (chartTransition 𝒟 i j) z := by
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  have hzt : z ∈ e.target := chartTarget_subset_target i (chartOverlap_mem_chartTarget_left hz)
  have hQj : e.symm z ∈ (𝒟.innerDisk j : Set X) :=
    chartOverlap_symm_mem_innerDisk_right hz
  have hx : e.symm z ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).source :=
    𝒟.inner_subset_chart_source j hQj
  exact analyticAt_chartTransition_aux (𝒟.center j) (𝒟.center i) hzt hx

lemma deriv_chartTransition_ne_zero (i j : Fin 𝒟.n) {z : ℂ}
    (hz : z ∈ chartOverlap 𝒟 i j) :
    deriv (chartTransition 𝒟 i j) z ≠ 0 := by
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  have hzt : z ∈ e.target := chartTarget_subset_target i (chartOverlap_mem_chartTarget_left hz)
  have hQj : e.symm z ∈ (𝒟.innerDisk j : Set X) :=
    chartOverlap_symm_mem_innerDisk_right hz
  have hx : e.symm z ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).source :=
    𝒟.inner_subset_chart_source j hQj
  exact deriv_chartTransition_aux_ne_zero (𝒟.center j) (𝒟.center i) hzt hx

end ChartHelpers

/-! ## Comparing `evalAtPoint` with the canonical chart reading -/

section EvalPointHelpers

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- A meromorphic function is analytic at every point of a punctured neighborhood of its
base point. -/
private lemma meromorphicAt_eventually_analyticAt_off_center {H : ℂ → ℂ} {c : ℂ}
    (hM : MeromorphicAt H c) :
    ∀ᶠ z in 𝓝[≠] c, AnalyticAt ℂ H z := by
  obtain ⟨n, hAn⟩ := hM
  have hga : ∀ᶠ z in 𝓝 c,
      AnalyticAt ℂ (fun w : ℂ => (w - c) ^ n • H w) z := hAn.eventually_analyticAt
  filter_upwards [hga.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (a := c) (s := ({c} : Set ℂ)ᶜ)] with z hzAn hzne
  have hzc : z - c ≠ 0 := by
    intro h0
    apply hzne
    simpa [sub_eq_zero] using h0
  have hpow : AnalyticAt ℂ (fun w : ℂ => (w - c) ^ (-(n : ℤ))) z := by
    have hsub : AnalyticAt ℂ (fun w : ℂ => w - c) z :=
      analyticAt_id.sub analyticAt_const
    exact hsub.zpow (by simpa using hzc)
  have hprod : AnalyticAt ℂ
      (fun w : ℂ => (w - c) ^ (-(n : ℤ)) * ((w - c) ^ n • H w)) z :=
    hpow.mul hzAn
  refine hprod.congr ?_
  have hzc' : z ≠ c := sub_ne_zero.mp hzc
  filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hzc')] with w hw
  have hwc : w - c ≠ 0 := sub_ne_zero.mpr (by simpa using hw)
  rw [smul_eq_mul]
  calc
    (w - c) ^ (-(n : ℤ)) * ((w - c) ^ n * H w)
        = ((w - c) ^ n)⁻¹ * ((w - c) ^ n * H w) := by
          rw [zpow_neg, zpow_natCast]
    _ = H w := by rw [inv_mul_cancel_left₀ (pow_ne_zero n hwc)]

private lemma rd_eq_comp_local {g : X → ℂ} {P Q : X} {w : ℂ}
    (h : (φ Q).symm w ∈ (φ P).source) :
    rd g Q w = rd g P (φ P ((φ Q).symm w)) := by
  simp only [rd]
  rw [(φ P).left_inv h]

/-- Near a point, the analytic value of a meromorphic class agrees with the pointwise value
of any representative. -/
lemma evalAtPoint_mk_near (P : X) (m : MeroFun X) :
    ∀ᶠ z in 𝓝[≠] (ctr P),
      evalAtPoint ((φ P).symm z) (mk X m) = m.toFun ((φ P).symm z) := by
  classical
  let c := ctr P
  let H : ℂ → ℂ := rd m.toFun P
  have hM : MeromorphicAt H c := m.meromorphic P
  have hAnH : ∀ᶠ z in 𝓝[≠] c, AnalyticAt ℂ H z :=
    meromorphicAt_eventually_analyticAt_off_center hM
  filter_upwards [hAnH,
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (extChartAt_target_mem_nhds (I := 𝓘(ℂ)) P)]
    with z hzAn hzt
  let Q : X := (φ P).symm z
  have hQsrc : Q ∈ (φ P).source := (φ P).map_target hzt
  let T : ℂ → ℂ := fun w => φ P ((φ Q).symm w)
  have hT_center : T (ctr Q) = z := by
    show φ P ((φ Q).symm (ctr Q)) = z
    rw [extChartAt_to_inv (I := 𝓘(ℂ)) Q]
    exact (φ P).right_inv hzt
  have hTAn : AnalyticAt ℂ T (ctr Q) := by
    apply analyticAt_chartTransition_aux P Q (mem_extChartAt_target Q)
    rw [extChartAt_to_inv (I := 𝓘(ℂ)) Q]
    exact hQsrc
  have hHAn_z : AnalyticAt ℂ (H ∘ T) (ctr Q) := by
    have hzAn' : AnalyticAt ℂ H (T (ctr Q)) := by
      rw [hT_center]
      exact hzAn
    have hcomp := hzAn'.comp hTAn
    simpa [Function.comp_def] using hcomp
  have hEq_rd : rd m.toFun Q =ᶠ[𝓝 (ctr Q)] H ∘ T := by
    have hcont_symm : Tendsto (fun w : ℂ => (φ Q).symm w) (𝓝 (ctr Q)) (𝓝 Q) := by
      have h := (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) Q).tendsto
      rw [extChartAt_to_inv (I := 𝓘(ℂ)) Q] at h
      exact h
    have hsrc_event : ∀ᶠ w in 𝓝 (ctr Q), (φ Q).symm w ∈ (φ P).source :=
      hcont_symm.eventually
        ((isOpen_extChartAt_source (I := 𝓘(ℂ)) P).mem_nhds hQsrc)
    filter_upwards [hsrc_event] with w hw
    exact rd_eq_comp_local (g := m.toFun) hw
  have hrdAn : AnalyticAt ℂ (rd m.toFun Q) (ctr Q) :=
    hHAn_z.congr hEq_rd.symm
  have hval : evalAtPoint Q (mk X m) = m.toFun Q :=
    evalAtPoint_mk_eq_of_analyticAt Q m hrdAn
  simpa [Q] using hval

lemma meromorphicAt_evalAtPoint_chart (P : X) (f : MeroField X) :
    MeromorphicAt (fun z : ℂ => evalAtPoint ((φ P).symm z) f) (ctr P) := by
  classical
  let m : MeroFun X := Quotient.out f
  have hmk : mk X m = f := Quotient.out_eq f
  have hnear := evalAtPoint_mk_near P m
  have hnear' : (fun z : ℂ => evalAtPoint ((φ P).symm z) f) =ᶠ[𝓝[≠] (ctr P)]
      rd m.toFun P := by
    rw [← hmk]
    filter_upwards [hnear] with z hz
    change evalAtPoint ((φ P).symm z) (mk X m) = rd m.toFun P z
    rw [hz]
  exact (MeromorphicAt.meromorphicAt_congr hnear').mpr (m.meromorphic P)

lemma meromorphicOrderAt_evalAtPoint_chart (P : X) (f : MeroField X) :
    meromorphicOrderAt (fun z : ℂ => evalAtPoint ((φ P).symm z) f) (ctr P) = orderAt P f := by
  classical
  let m : MeroFun X := Quotient.out f
  have hmk : mk X m = f := Quotient.out_eq f
  have hnear := evalAtPoint_mk_near P m
  have hnear' : (fun z : ℂ => evalAtPoint ((φ P).symm z) f) =ᶠ[𝓝[≠] (ctr P)]
      rd m.toFun P := by
    rw [← hmk]
    filter_upwards [hnear] with z hz
    change evalAtPoint ((φ P).symm z) (mk X m) = rd m.toFun P z
    rw [hz]
  rw [meromorphicOrderAt_congr hnear']
  rw [← hmk]
  rfl

end EvalPointHelpers

/-! ## Algebraic chart coefficients -/

section AlgebraicChartCoeff

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- The chart coefficient of a global meromorphic function in the inner chart `i`,
using the analytic value `evalAtPoint`. -/
noncomputable def algChartCoeff (𝒟 : ChartDiskCover X) (f : MeroField X)
    (i : Fin 𝒟.n) : ℂ → ℂ :=
  fun z => evalAtPoint ((extChartAt 𝓘(ℂ) (𝒟.center i)).symm z) f

lemma meromorphicAt_algChartCoeff (𝒟 : ChartDiskCover X) (f : MeroField X)
    (i : Fin 𝒟.n) {z : ℂ} (hz : z ∈ chartTarget 𝒟 i) :
    MeromorphicAt (algChartCoeff 𝒟 f i) z := by
  classical
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  let Q := e.symm z
  have hzt : z ∈ e.target := chartTarget_subset_target i hz
  have hσ : AnalyticAt ℂ (fun z' => (φ Q) (e.symm z')) z := by
    have hx : e.symm z ∈ (φ Q).source := by
      change Q ∈ (extChartAt 𝓘(ℂ) Q).source
      exact mem_extChartAt_source Q
    exact analyticAt_chartTransition_aux Q (𝒟.center i) hzt hx
  have hM : MeromorphicAt (fun w : ℂ => evalAtPoint ((φ Q).symm w) f) (ctr Q) :=
    meromorphicAt_evalAtPoint_chart Q f
  have hcomp : MeromorphicAt
      (fun z' : ℂ => evalAtPoint ((φ Q).symm ((φ Q) (e.symm z'))) f) z := by
    have h0 := hM.comp_analyticAt (x := z)
      (g := fun z' : ℂ => (φ Q) (e.symm z')) hσ
    simpa only [Function.comp_def] using h0
  have hcont : Tendsto (fun z' : ℂ => e.symm z') (𝓝 z) (𝓝 Q) := by
    have h := (continuousAt_extChartAt_symm'' hzt).tendsto
    simpa [e, Q, ctr, φ, extChartAt] using h
  have hsrc : ∀ᶠ z' in 𝓝 z, e.symm z' ∈ (φ Q).source :=
    hcont.eventually ((isOpen_extChartAt_source (I := 𝓘(ℂ)) Q).mem_nhds
      (mem_extChartAt_source Q))
  have hev : (fun z' : ℂ => evalAtPoint ((φ Q).symm ((φ Q) (e.symm z'))) f) =ᶠ[𝓝 z]
      algChartCoeff 𝒟 f i := by
    filter_upwards [hsrc] with z' hz'
    simp only [algChartCoeff]
    rw [(φ Q).left_inv hz']
  exact (MeromorphicAt.meromorphicAt_congr (hev.filter_mono nhdsWithin_le_nhds)).mp hcomp

lemma algChartCoeff_transition (𝒟 : ChartDiskCover X) (f : MeroField X) {i j : Fin 𝒟.n}
    {z : ℂ} (hz : z ∈ chartOverlap 𝒟 i j) :
    algChartCoeff 𝒟 f i z =
      algChartCoeff 𝒟 f j (chartTransition 𝒟 i j z) := by
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  let Q := e.symm z
  have hzt : z ∈ e.target := chartTarget_subset_target i hz.1
  have hQj : Q ∈ (𝒟.innerDisk j : Set X) := (mem_chartOverlap_iff).mp hz |>.2
  have hQjsrc : Q ∈ (extChartAt 𝓘(ℂ) (𝒟.center j)).source :=
    𝒟.inner_subset_chart_source j hQj
  have hτ : chartTransition 𝒟 i j z = extChartAt 𝓘(ℂ) (𝒟.center j) Q := rfl
  simp only [algChartCoeff, hτ, Q]
  rw [(extChartAt 𝓘(ℂ) (𝒟.center j)).left_inv hQjsrc]

lemma algChartCoeff_analytic_of_regular (𝒟 : ChartDiskCover X) (f : MeroField X)
    (i : Fin 𝒟.n) {z : ℂ} (hz : z ∈ chartTarget 𝒟 i)
    (hord : (0 : WithTop ℤ) ≤ orderAt ((extChartAt 𝓘(ℂ) (𝒟.center i)).symm z) f) :
    AnalyticAt ℂ (algChartCoeff 𝒟 f i) z := by
  classical
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  let Q := e.symm z
  have hzt : z ∈ e.target := chartTarget_subset_target i hz
  obtain ⟨W, G, hWopen, hQW, hGAn, _hGord, hval⟩ :=
    exists_open_evalAtPoint_eq_analytic Q (f := f) hord
  have hσ : AnalyticAt ℂ (fun z' => (φ Q) (e.symm z')) z := by
    have hx : e.symm z ∈ (φ Q).source := by
      change Q ∈ (extChartAt 𝓘(ℂ) Q).source
      exact mem_extChartAt_source Q
    exact analyticAt_chartTransition_aux Q (𝒟.center i) hzt hx
  have hσval : (fun z' => (φ Q) (e.symm z')) z = ctr Q := by
    show (φ Q) Q = ctr Q
    rfl
  have hcomp : AnalyticAt ℂ (fun z' => G ((φ Q) (e.symm z'))) z := by
    have hG' : AnalyticAt ℂ G (ctr Q) := hGAn
    have h0 := hG'.comp (f := fun z' : ℂ => (φ Q) (e.symm z')) (x := z) hσ
    simpa only [Function.comp_def] using h0
  refine hcomp.congr ?_
  have hcont : Tendsto (fun z' : ℂ => e.symm z') (𝓝 z) (𝓝 Q) := by
    have h := (continuousAt_extChartAt_symm'' hzt).tendsto
    simpa [e, Q, ctr, φ, extChartAt] using h
  have hW : ∀ᶠ z' in 𝓝 z, e.symm z' ∈ W :=
    hcont.eventually (hWopen.mem_nhds hQW)
  filter_upwards [hW] with z' hzW
  simp only [algChartCoeff]
  exact (hval (e.symm z') hzW).symm

lemma deriv_algChartCoeff_transition_of_regular (𝒟 : ChartDiskCover X) (f : MeroField X)
    {i j : Fin 𝒟.n} {z : ℂ} (hz : z ∈ chartOverlap 𝒟 i j)
    (hreg : (0 : WithTop ℤ) ≤
      orderAt ((extChartAt 𝓘(ℂ) (𝒟.center i)).symm z) f) :
    deriv (algChartCoeff 𝒟 f i) z =
      deriv (algChartCoeff 𝒟 f j) (chartTransition 𝒟 i j z) *
        deriv (chartTransition 𝒟 i j) z := by
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  let Q := e.symm z
  have hzt : z ∈ e.target := chartTarget_subset_target i hz.1
  have hQj : Q ∈ (𝒟.innerDisk j : Set X) := (mem_chartOverlap_iff).mp hz |>.2
  have hτz : chartTransition 𝒟 i j z = extChartAt 𝓘(ℂ) (𝒟.center j) Q := rfl
  have hsymmτ : (extChartAt 𝓘(ℂ) (𝒟.center j)).symm (chartTransition 𝒟 i j z) = Q := by
    rw [hτz]
    exact (extChartAt 𝓘(ℂ) (𝒟.center j)).left_inv (𝒟.inner_subset_chart_source j hQj)
  have hAn_i : AnalyticAt ℂ (algChartCoeff 𝒟 f i) z :=
    algChartCoeff_analytic_of_regular 𝒟 f i hz.1 (by simpa [e, Q] using hreg)
  have hAn_j : AnalyticAt ℂ (algChartCoeff 𝒟 f j) (chartTransition 𝒟 i j z) := by
    refine algChartCoeff_analytic_of_regular 𝒟 f j
      (chartTransition_mem_chartTarget i j hz) ?_
    have hordQ : (0 : WithTop ℤ) ≤ orderAt Q f := by simpa [e, Q] using hreg
    rw [hτz]
    rw [(extChartAt 𝓘(ℂ) (𝒟.center j)).left_inv (𝒟.inner_subset_chart_source j hQj)]
    exact hordQ
  have hτAn : AnalyticAt ℂ (chartTransition 𝒟 i j) z :=
    analyticAt_chartTransition i j hz
  have hev : algChartCoeff 𝒟 f i =ᶠ[𝓝 z]
      algChartCoeff 𝒟 f j ∘ chartTransition 𝒟 i j := by
    filter_upwards [eventually_mem_chartOverlap hz] with w hw
    exact algChartCoeff_transition 𝒟 f hw
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (algChartCoeff 𝒟 f j)
      (deriv (algChartCoeff 𝒟 f j) (chartTransition 𝒟 i j z))
      (chartTransition 𝒟 i j z) := hAn_j.differentiableAt.hasDerivAt
  have h2 : HasDerivAt (chartTransition 𝒟 i j) (deriv (chartTransition 𝒟 i j) z) z :=
    hτAn.differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (algChartCoeff 𝒟 f j ∘ chartTransition 𝒟 i j)
      (deriv (algChartCoeff 𝒟 f j) (chartTransition 𝒟 i j z) *
        deriv (chartTransition 𝒟 i j) z) z := HasDerivAt.comp (h := chartTransition 𝒟 i j) (x := z) h1 h2
  exact hcomp.deriv

end AlgebraicChartCoeff

/-! ## Chart coefficients of an algebraic differential -/

section AlgebraicDifferentialCoeff

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- The analytic chart coefficient of the algebraic differential `c₀ • D t`, expressed
through a global coefficient `c₀` and a transcendental coordinate `t`. -/
noncomputable def algDifferentialCoeff (𝒟 : ChartDiskCover X)
    (c₀ t : MeroField X) (i : Fin 𝒟.n) : ℂ → ℂ :=
  fun z => algChartCoeff 𝒟 c₀ i z * deriv (algChartCoeff 𝒟 t i) z

lemma algDifferentialCoeff_meromorphicAt (𝒟 : ChartDiskCover X)
    (c₀ t : MeroField X) (i : Fin 𝒟.n) {z : ℂ} (hz : z ∈ chartTarget 𝒟 i) :
    MeromorphicAt (algDifferentialCoeff 𝒟 c₀ t i) z := by
  exact (meromorphicAt_algChartCoeff 𝒟 c₀ i hz).mul
    ((meromorphicAt_algChartCoeff 𝒟 t i hz).deriv)

lemma algDifferentialCoeff_transition_eventually (𝒟 : ChartDiskCover X)
    (c₀ t : MeroField X)
    {i j : Fin 𝒟.n} {z : ℂ} (hz : z ∈ chartOverlap 𝒟 i j) :
    algDifferentialCoeff 𝒟 c₀ t i =ᶠ[𝓝[≠] z]
      fun w => algDifferentialCoeff 𝒟 c₀ t j (chartTransition 𝒟 i j w) *
        deriv (chartTransition 𝒟 i j) w := by
  classical
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  let Q := e.symm z
  have hzt : z ∈ e.target := chartTarget_subset_target i hz.1
  have hQcont : Tendsto e.symm (𝓝 z) (𝓝 Q) := by
    have h := (continuousAt_extChartAt_symm'' hzt).tendsto
    simpa [e, Q, ctr, φ, extChartAt] using h
  let Poles : Set X := {P : X | orderAt P t < 0}
  have hfin : Poles.Finite := MeroField.finite_poles t
  have hfin' : (Poles \ {Q}).Finite := hfin.subset Set.diff_subset
  have hnoterase : ∀ᶠ w in 𝓝 z, e.symm w ∉ Poles \ {Q} :=
    hQcont.eventually (hfin'.isClosed.isOpen_compl.mem_nhds (by simp [Set.mem_diff]))
  filter_upwards [(eventually_mem_chartOverlap hz).filter_mono nhdsWithin_le_nhds,
    hnoterase.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hwov hnoter hne
  have hw : w ∈ chartOverlap 𝒟 i j := hwov
  have hwt : w ∈ e.target := chartTarget_subset_target i hw.1
  have hQw_ne : e.symm w ≠ Q := by
    intro h
    apply hne
    have h1 : e (e.symm w) = e (e.symm z) := congrArg e h
    rw [e.right_inv hwt, e.right_inv hzt] at h1
    exact h1
  have hQw_not : e.symm w ∉ Poles := by
    intro hp
    exact hnoter ⟨hp, hQw_ne⟩
  have hreg : (0 : WithTop ℤ) ≤ orderAt (e.symm w) t := le_of_not_gt hQw_not
  have htrans := algChartCoeff_transition 𝒟 c₀ hw
  have hder := deriv_algChartCoeff_transition_of_regular 𝒟 t hw hreg
  simp only [algDifferentialCoeff]
  rw [htrans, hder]
  ring

end AlgebraicDifferentialCoeff


/-! ## The place-chart derivation identity -/

section PlaceChartDerivation

open AlgebraicCurve KaehlerDifferential
open AlgebraicCurve.PrimitiveAlongProof
  (chartRead_mul chartRead_add chartRead_algebraMap chartRead_one)

variable {F : Type*} [Field F] [Algebra ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

private noncomputable abbrev placeCtr (w : Place ℂ F) : ℂ := extChartAt 𝓘(ℂ, ℂ) w w

private noncomputable abbrev placePf (w : Place ℂ F) : Filter ℂ := 𝓝[≠] (placeCtr w)

private lemma eventually_eventually_of_punctured_holo {c : ℂ} {P : ℂ → Prop}
    (h : ∀ᶠ z in 𝓝[≠] c, P z) : ∀ᶠ z in 𝓝[≠] c, ∀ᶠ z' in 𝓝 z, P z' := by
  rw [eventually_nhdsWithin_iff] at h ⊢
  filter_upwards [h.eventually_nhds] with z hz hne
  have hne' : ∀ᶠ z' in 𝓝 z, z' ≠ c := isOpen_compl_singleton.mem_nhds hne
  filter_upwards [hz, hne'] with z' h1 h2
  exact h1 h2

private lemma meromorphicAt_eventually_analyticAt_off_center_holo {H : ℂ → ℂ} {c : ℂ}
    (hM : MeromorphicAt H c) :
    ∀ᶠ z in 𝓝[≠] c, AnalyticAt ℂ H z := by
  obtain ⟨n, hAn⟩ := hM
  have hga : ∀ᶠ z in 𝓝 c,
      AnalyticAt ℂ (fun w : ℂ => (w - c) ^ n • H w) z := hAn.eventually_analyticAt
  filter_upwards [hga.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (a := c) (s := ({c} : Set ℂ)ᶜ)] with z hzAn hzne
  have hzc : z - c ≠ 0 := by
    intro h0
    apply hzne
    simpa [sub_eq_zero] using h0
  have hpow : AnalyticAt ℂ (fun w : ℂ => (w - c) ^ (-(n : ℤ))) z := by
    have hsub : AnalyticAt ℂ (fun w : ℂ => w - c) z :=
      analyticAt_id.sub analyticAt_const
    exact hsub.zpow (by simpa using hzc)
  have hprod : AnalyticAt ℂ
      (fun w : ℂ => (w - c) ^ (-(n : ℤ)) * ((w - c) ^ n • H w)) z :=
    hpow.mul hzAn
  refine hprod.congr ?_
  have hzc' : z ≠ c := sub_ne_zero.mp hzc
  filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hzc')] with w hw
  have hwc : w - c ≠ 0 := sub_ne_zero.mpr (by simpa using hw)
  rw [smul_eq_mul]
  calc
    (w - c) ^ (-(n : ℤ)) * ((w - c) ^ n * H w)
        = ((w - c) ^ n)⁻¹ * ((w - c) ^ n * H w) := by
          rw [zpow_neg, zpow_natCast]
    _ = H w := by rw [inv_mul_cancel_left₀ (pow_ne_zero n hwc)]

private lemma chartRead_zero_gen (w : Place ℂ F) : w.chartRead (0 : F) = 0 := by
  funext z
  simp only [AlgebraicCurve.Place.chartRead_apply]
  exact Place.evalAt_zero _

private lemma chartRead_zero_eventually (w : Place ℂ F) :
    w.chartRead (0 : F) =ᶠ[placePf w] fun _ => (0 : ℂ) :=
  Filter.Eventually.of_forall fun z => by simp [chartRead_zero_gen]

variable [IsCurveOver ℂ F] [T2Space (Place ℂ F)]

omit [IsCurveOver ℂ F] [T2Space (Place ℂ F)] in
private lemma eventually_target_place (w : Place ℂ F) :
    ∀ᶠ z in placePf w, z ∈ (extChartAt 𝓘(ℂ, ℂ) w).target :=
  mem_nhdsWithin_of_mem_nhds (extChartAt_target_mem_nhds w)

private lemma eventually_differentiableAt_chartRead
    (hF : AlgebraicCurve.PrimitiveAlongProof.ChartCompatible F)
    (w : Place ℂ F) (f : F) :
    ∀ᶠ z in placePf w, DifferentiableAt ℂ (w.chartRead f) z := by
  by_cases hf0 : f = 0
  · subst f
    rw [chartRead_zero_gen w]
    filter_upwards with z
    exact differentiableAt_const 0
  · have hM : MeromorphicAt (w.chartRead f) (placeCtr w) :=
      (hF f hf0 w).1
    filter_upwards [meromorphicAt_eventually_analyticAt_off_center_holo hM] with z hz
    exact hz.differentiableAt

private lemma deriv_chartRead_add_gen
    (hF : AlgebraicCurve.PrimitiveAlongProof.ChartCompatible F)
    (w : Place ℂ F) (f g : F) :
    deriv (w.chartRead (f + g)) =ᶠ[placePf w]
      deriv (w.chartRead f) + deriv (w.chartRead g) := by
  filter_upwards [eventually_eventually_of_punctured_holo (chartRead_add w f g),
    eventually_differentiableAt_chartRead hF w f,
    eventually_differentiableAt_chartRead hF w g] with z heq hf hg
  rw [Filter.EventuallyEq.deriv_eq heq, Pi.add_apply]
  exact deriv_add hf hg

private lemma deriv_chartRead_mul_gen
    (hF : AlgebraicCurve.PrimitiveAlongProof.ChartCompatible F)
    (w : Place ℂ F) (f g : F) :
    deriv (w.chartRead (f * g)) =ᶠ[placePf w]
      deriv (w.chartRead f) * w.chartRead g + w.chartRead f * deriv (w.chartRead g) := by
  filter_upwards [eventually_eventually_of_punctured_holo (chartRead_mul w f g),
    eventually_differentiableAt_chartRead hF w f,
    eventually_differentiableAt_chartRead hF w g] with z heq hf hg
  rw [Filter.EventuallyEq.deriv_eq heq, Pi.add_apply, Pi.mul_apply, Pi.mul_apply]
  exact deriv_mul hf hg

private lemma deriv_chartRead_smul_gen
    (hF : AlgebraicCurve.PrimitiveAlongProof.ChartCompatible F)
    (w : Place ℂ F) (a : ℂ) (f : F) :
    deriv (w.chartRead (a • f)) =ᶠ[placePf w] a • deriv (w.chartRead f) := by
  rw [Algebra.smul_def]
  filter_upwards [deriv_chartRead_mul_gen hF w (algebraMap ℂ F a) f] with z hz
  rw [hz, chartRead_algebraMap]
  simp

private lemma deriv_chartRead_one_gen (w : Place ℂ F) :
    deriv (w.chartRead (1 : F)) = 0 := by
  rw [chartRead_one]
  funext z
  exact deriv_const z 1

private noncomputable def readHomHolo (w : Place ℂ F) : F →+* Germ (placePf w) ℂ where
  toFun f := ((w.chartRead f : ℂ → ℂ) : Germ (placePf w) ℂ)
  map_one' := by rw [chartRead_one, Germ.coe_one]
  map_mul' f g := by
    rw [← Germ.coe_mul]
    exact Germ.coe_eq.2 (chartRead_mul w f g)
  map_zero' := by rw [chartRead_zero_gen, Germ.coe_zero]
  map_add' f g := by
    rw [← Germ.coe_add]
    exact Germ.coe_eq.2 (chartRead_add w f g)

private lemma readHomHolo_apply (w : Place ℂ F) (f : F) :
    readHomHolo w f = ((w.chartRead f : ℂ → ℂ) : Germ (placePf w) ℂ) := rfl

private noncomputable instance germAlgebraHolo (w : Place ℂ F) : Algebra F (Germ (placePf w) ℂ) :=
  (readHomHolo w).toAlgebra

private lemma smul_def_holo (w : Place ℂ F) (f : F) (m : Germ (placePf w) ℂ) :
    f • m = readHomHolo w f * m := rfl

private noncomputable instance isScalarTower_germHolo (w : Place ℂ F) :
    IsScalarTower ℂ F (Germ (placePf w) ℂ) :=
  IsScalarTower.of_algebraMap_smul fun a m => Germ.inductionOn m fun x => by
    rw [smul_def_holo, readHomHolo_apply, chartRead_algebraMap, ← Germ.coe_mul,
      ← Germ.coe_smul]
    exact Germ.coe_eq.2 (Filter.Eventually.of_forall fun z => by simp [smul_eq_mul])

private noncomputable def readDerivHolo
    (hF : AlgebraicCurve.PrimitiveAlongProof.ChartCompatible F)
    (w : Place ℂ F) : Derivation ℂ F (Germ (placePf w) ℂ) where
  toFun f := ((deriv (w.chartRead f) : ℂ → ℂ) : Germ (placePf w) ℂ)
  map_add' f g := by
    rw [← Germ.coe_add]
    exact Germ.coe_eq.2 (deriv_chartRead_add_gen hF w f g)
  map_smul' a f := by
    rw [RingHom.id_apply, ← Germ.coe_smul]
    exact Germ.coe_eq.2 (deriv_chartRead_smul_gen hF w a f)
  map_one_eq_zero' := by
    show ((deriv (w.chartRead (1 : F)) : ℂ → ℂ) : Germ (placePf w) ℂ) = 0
    rw [deriv_chartRead_one_gen, Germ.coe_zero]
  leibniz' f g := by
    show ((deriv (w.chartRead (f * g)) : ℂ → ℂ) : Germ (placePf w) ℂ) =
      f • ((deriv (w.chartRead g) : ℂ → ℂ) : Germ (placePf w) ℂ) +
        g • ((deriv (w.chartRead f) : ℂ → ℂ) : Germ (placePf w) ℂ)
    rw [smul_def_holo, smul_def_holo, readHomHolo_apply, readHomHolo_apply,
      ← Germ.coe_mul, ← Germ.coe_mul, ← Germ.coe_add]
    refine Germ.coe_eq.2 ?_
    filter_upwards [deriv_chartRead_mul_gen hF w f g] with z hz
    rw [hz]
    simp only [Pi.add_apply, Pi.mul_apply]
    ring

private lemma readDerivHolo_apply
    (hF : AlgebraicCurve.PrimitiveAlongProof.ChartCompatible F)
    (w : Place ℂ F) (f : F) :
    readDerivHolo hF w f = ((deriv (w.chartRead f) : ℂ → ℂ) : Germ (placePf w) ℂ) := rfl

private lemma lift_smul_D_holo
    (hF : AlgebraicCurve.PrimitiveAlongProof.ChartCompatible F)
    (w : Place ℂ F) (h g : F) :
    (readDerivHolo hF w).liftKaehlerDifferential (h • D ℂ F g) =
      ((w.chartRead h * deriv (w.chartRead g) : ℂ → ℂ) : Germ (placePf w) ℂ) := by
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, readDerivHolo_apply,
    smul_def_holo, readHomHolo_apply, Germ.coe_mul]

private lemma deriv_chartRead_eq_readDifferential_punctured
    (hF : AlgebraicCurve.PrimitiveAlongProof.ChartCompatible F)
    (w : Place ℂ F) [w.DCoordGenerates] (u : F) :
    deriv (w.chartRead u) =ᶠ[placePf w]
      w.readDifferential (D ℂ F u) := by
  let R := readDerivHolo hF w
  have h1 : R.liftKaehlerDifferential (D ℂ F u) =
      ((deriv (w.chartRead u) : ℂ → ℂ) : Germ (placePf w) ℂ) := by
    rw [Derivation.liftKaehlerDifferential_comp_D, readDerivHolo_apply]
  have hD : D ℂ F u =
      w.differentialCoeff (D ℂ F u) • D ℂ F w.dCoordFn := by
    rw [← Place.dCoord_eq_D_dCoordFn]
    exact (w.differentialCoeff_smul_dCoord _).symm
  have h2 : R.liftKaehlerDifferential (D ℂ F u) =
      ((w.readDifferential (D ℂ F u) : ℂ → ℂ) : Germ (placePf w) ℂ) := by
    rw [hD, lift_smul_D_holo hF w (w.differentialCoeff (D ℂ F u)) w.dCoordFn]
    apply congrArg (fun g : ℂ → ℂ => (g : Germ (placePf w) ℂ))
    funext z
    simp only [AlgebraicCurve.Place.readDifferential_apply]
    rw [w.differentialCoeff_smul]
    have hcoeff1 : w.differentialCoeff (D ℂ F w.dCoordFn) = 1 := by
      rw [← Place.dCoord_eq_D_dCoordFn]
      exact w.differentialCoeff_dCoord
    rw [hcoeff1, mul_one]
    rfl
  have hg : ((deriv (w.chartRead u) : ℂ → ℂ) : Germ (placePf w) ℂ) =
      ((w.readDifferential (D ℂ F u) : ℂ → ℂ) : Germ (placePf w) ℂ) :=
    h1.symm.trans h2
  exact Germ.coe_eq.1 hg

end PlaceChartDerivation


/-! ## Order of a differential at a place -/

section PlaceOrder

open AlgebraicCurve KaehlerDifferential

variable {F : Type*} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]

private lemma meromorphicOrderAt_readDifferential_eq_ordDifferential
    (hF : AlgebraicCurve.PrimitiveAlongProof.ChartCompatible F)
    (w : Place ℂ F) [w.DCoordGenerates] {η : Ω[F⁄ℂ]}
    (hη : w.differentialCoeff η ≠ 0) :
    meromorphicOrderAt (w.readDifferential η) (extChartAt 𝓘(ℂ, ℂ) w w) =
      ((w.ordDifferential η : ℤ) : WithTop ℤ) := by
  let c := w.differentialCoeff η
  have hc : c ≠ 0 := hη
  have hπmem : w.dCoordFn ∈ w.toValuationSubring :=
    AlgebraicCurve.PrimitiveAlongProof.dCoordFn_mem w
  have hπord : w.ord w.dCoordFn = 1 := Place.ord_dCoordFn w
  have hπne : w.dCoordFn ≠ 0 := by
    intro h0
    rw [h0, Place.ord_zero] at hπord
    exact zero_ne_one hπord
  have hAnπ : AnalyticAt ℂ (w.chartRead w.dCoordFn) (extChartAt 𝓘(ℂ, ℂ) w w) :=
    Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF w hπmem
  have hordπ : meromorphicOrderAt (w.chartRead w.dCoordFn) (extChartAt 𝓘(ℂ, ℂ) w w) = 1 := by
    have h := (hF w.dCoordFn hπne w).2
    rw [hπord] at h
    exact h
  have hderπ_ne : deriv (w.chartRead w.dCoordFn) (extChartAt 𝓘(ℂ, ℂ) w w) ≠ 0 :=
    deriv_ne_zero_of_analyticAt_meromorphicOrderAt_one hAnπ hordπ
  have hAnDerπ : AnalyticAt ℂ (deriv (w.chartRead w.dCoordFn)) (extChartAt 𝓘(ℂ, ℂ) w w) :=
    hAnπ.deriv
  have hordDerπ : meromorphicOrderAt (deriv (w.chartRead w.dCoordFn))
      (extChartAt 𝓘(ℂ, ℂ) w w) = 0 := by
    have hzero : analyticOrderAt (deriv (w.chartRead w.dCoordFn))
        (extChartAt 𝓘(ℂ, ℂ) w w) = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr hderπ_ne)
    rw [hAnDerπ.meromorphicOrderAt_eq, hzero]
    simp
  have hcMer : MeromorphicAt (w.chartRead c) (extChartAt 𝓘(ℂ, ℂ) w w) :=
    (hF c hc w).1
  have hordC : meromorphicOrderAt (w.chartRead c) (extChartAt 𝓘(ℂ, ℂ) w w) =
      (w.ord c : WithTop ℤ) :=
    (hF c hc w).2
  have hread : w.readDifferential η =
      fun z => w.chartRead c z * deriv (w.chartRead w.dCoordFn) z := rfl
  rw [hread]
  change meromorphicOrderAt ((w.chartRead c) * deriv (w.chartRead w.dCoordFn))
      (extChartAt 𝓘(ℂ, ℂ) w w) = _
  rw [meromorphicOrderAt_mul hcMer hAnDerπ.meromorphicAt, hordC, hordDerπ, add_zero]
  rfl

end PlaceOrder


/-! ## The differential-order bridge on the surface -/

section XOrderBridge

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- The place chart of the chosen surface structure. -/
private noncomputable abbrev placeChartOf (v : Place ℂ (MeroField X)) :
    PartialEquiv (Place ℂ (MeroField X)) ℂ :=
  (surface (MeroField X)).chart v

private lemma extChartAt_place_eq_placeChart (v : Place ℂ (MeroField X)) :
    extChartAt 𝓘(ℂ, ℂ) v = placeChartOf v := by
  apply PartialEquiv.ext
  · intro x
    rfl
  · intro z
    exact (surface (MeroField X)).extChartAt_symm_apply v z
  · rw [extChartAt_source]
    rfl

private lemma isOpen_placeChart_source (v : Place ℂ (MeroField X)) :
    IsOpen (placeChartOf v).source := by
  rw [← extChartAt_place_eq_placeChart]
  exact isOpen_extChartAt_source (I := 𝓘(ℂ, ℂ)) v

/-- The canonical chart coefficient of a global meromorphic function equals, off the centre,
the place-chart reading composed with the comparison chart transition. -/
private lemma evalAtPoint_chart_eventuallyEq_place_chartRead (P : X) (f : MeroField X) :
    (fun z : ℂ => evalAtPoint ((φ P).symm z) f) =ᶠ[𝓝[≠] (ctr P)]
      fun z => (placeAt P).chartRead f
        (placeChartOf (placeAt P) (toPlace ((φ P).symm z))) := by
  classical
  let v := placeAt P
  let Q : ℂ → X := fun z => (φ P).symm z
  have hcontQ : Tendsto Q (𝓝 (ctr P)) (𝓝 P) := by
    have h := (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) P).tendsto
    rw [extChartAt_to_inv (I := 𝓘(ℂ)) P] at h
    simpa [Q, ctr, φ, extChartAt] using h
  have hcont_toPlace : Tendsto (fun z => toPlace (Q z)) (𝓝 (ctr P)) (𝓝 v) := by
    have h := ((continuous_toPlace (X := X)).tendsto P).comp hcontQ
    simpa [Q, Function.comp_def] using h
  let Poles : Set X := {R : X | orderAt R f < 0}
  have hfin : Poles.Finite := MeroField.finite_poles f
  have hQ_ne : ∀ᶠ z in 𝓝[≠] (ctr P), Q z ≠ P := by
    have htgt : ∀ᶠ z in 𝓝[≠] (ctr P), z ∈ (φ P).target :=
      eventually_nhdsWithin_of_eventually_nhds
        ((isOpen_extChartAt_target (I := 𝓘(ℂ)) P).mem_nhds (mem_extChartAt_target P))
    filter_upwards [htgt, self_mem_nhdsWithin] with z hzt hne
    intro hQ
    apply hne
    calc z = (φ P) (Q z) := ((φ P).right_inv hzt).symm
      _ = (φ P) P := by rw [hQ]
      _ = ctr P := rfl
  have hno_other : ∀ᶠ z in 𝓝 (ctr P), Q z ∉ Poles \ {P} := by
    have hfin' : (Poles \ {P}).Finite := hfin.subset Set.diff_subset
    exact hcontQ.eventually (hfin'.isClosed.isOpen_compl.mem_nhds (by simp [Set.mem_diff]))
  have hQ_not_pole : ∀ᶠ z in 𝓝[≠] (ctr P), (0 : WithTop ℤ) ≤ orderAt (Q z) f := by
    filter_upwards [hno_other.filter_mono nhdsWithin_le_nhds, hQ_ne] with z hnz hne
    have hnotmem : Q z ∉ Poles := by
      intro hp
      exact hnz ⟨hp, hne⟩
    exact le_of_not_gt hnotmem
  have hto_src : ∀ᶠ z in 𝓝[≠] (ctr P),
      toPlace (Q z) ∈ (placeChartOf v).source := by
    have hopen : IsOpen (placeChartOf v).source := isOpen_placeChart_source v
    have hmem : v ∈ (placeChartOf v).source := (surface (MeroField X)).mem_chart_source v
    exact (hcont_toPlace.eventually (hopen.mem_nhds hmem)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hQ_not_pole, hto_src] with z hord hsrc
  let R : X := Q z
  have hto_eq : toPlace R = placeAt R := rfl
  have hleft : (placeChartOf v).symm (placeChartOf v (toPlace R)) = toPlace R :=
    (placeChartOf v).left_inv hsrc
  have hchartRead : (v.chartRead f) (placeChartOf v (toPlace R)) = (placeAt R).evalAt f := by
    simp only [AlgebraicCurve.Place.chartRead_apply]
    rw [extChartAt_place_eq_placeChart]
    rw [hleft]
    rw [hto_eq]
  calc evalAtPoint ((φ P).symm z) f = evalAtPoint R f := rfl
    _ = (placeAt R).evalAt f := (placeAt_evalAt_eq_evalAtPoint R hord).symm
    _ = (v.chartRead f) (placeChartOf v (toPlace R)) := hchartRead.symm

/-- Derivative of a chart coefficient in an arbitrary chart, expressed in the canonical
chart at the underlying point off the centre. -/
private lemma deriv_algChartCoeff_eventuallyEq_canonical (𝒟 : ChartDiskCover X)
    (f : MeroField X) (i : Fin 𝒟.n) {P : X}
    (hP : P ∈ (𝒟.innerDisk i : Set X)) :
    deriv (algChartCoeff 𝒟 f i) =ᶠ[𝓝[≠] (extChartAt 𝓘(ℂ) (𝒟.center i) P)]
      fun z => deriv (fun w : ℂ => evalAtPoint ((φ P).symm w) f)
          ((φ P) ((extChartAt 𝓘(ℂ) (𝒟.center i)).symm z)) *
        deriv (fun z' : ℂ =>
          (φ P) ((extChartAt 𝓘(ℂ) (𝒟.center i)).symm z')) z := by
  classical
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  let z0 := e P
  let σ : ℂ → ℂ := fun z => (φ P) (e.symm z)
  let G : ℂ → ℂ := fun w => evalAtPoint ((φ P).symm w) f
  have hPsrc : P ∈ e.source := 𝒟.inner_subset_chart_source i hP
  have hzt : z0 ∈ e.target := e.map_source hPsrc
  have hsymm : e.symm z0 = P := e.left_inv hPsrc
  have hcomp : algChartCoeff 𝒟 f i =ᶠ[𝓝 z0] G ∘ σ := by
    have hcont : Tendsto e.symm (𝓝 z0) (𝓝 P) := by
      have h := (continuousAt_extChartAt_symm'' hzt).tendsto
      have h' : Tendsto (fun z' : ℂ => e.symm z') (𝓝 z0) (𝓝 (e.symm z0)) := by
        simpa [e, ctr, φ, extChartAt] using h
      simpa [hsymm] using h'

    have hsrc : ∀ᶠ z in 𝓝 z0, e.symm z ∈ (φ P).source :=
      hcont.eventually
        ((isOpen_extChartAt_source (I := 𝓘(ℂ)) P).mem_nhds (mem_extChartAt_source P))
    filter_upwards [hsrc] with z hz
    simp only [algChartCoeff, σ, G, Function.comp_apply]
    rw [(φ P).left_inv hz]
  have hσ0 : AnalyticAt ℂ σ z0 := analyticAt_chartTransition_aux P (𝒟.center i) hzt
    (by rw [hsymm]; exact mem_extChartAt_source P)
  have hσ0deriv : deriv σ z0 ≠ 0 := deriv_chartTransition_aux_ne_zero P (𝒟.center i) hzt
    (by rw [hsymm]; exact mem_extChartAt_source P)
  have hσval : σ z0 = ctr P := by
    simp only [σ, hsymm]
  have htarget_ev : ∀ᶠ z in 𝓝 z0, z ∈ (extChartAt 𝓘(ℂ) (𝒟.center i)).target :=
    (isOpen_extChartAt_target (I := 𝓘(ℂ)) (𝒟.center i)).mem_nhds hzt
  have hsrc_ev : ∀ᶠ z in 𝓝 z0, e.symm z ∈ (φ P).source := by
    have hcont : Tendsto e.symm (𝓝 z0) (𝓝 P) := by
      have h := (continuousAt_extChartAt_symm'' hzt).tendsto
      have h' : Tendsto (fun z' : ℂ => e.symm z') (𝓝 z0) (𝓝 (e.symm z0)) := by
        simpa [e, ctr, φ, extChartAt] using h
      simpa [hsymm] using h'

    exact hcont.eventually
      ((isOpen_extChartAt_source (I := 𝓘(ℂ)) P).mem_nhds (mem_extChartAt_source P))
  have hAnσ_ev : ∀ᶠ z in 𝓝 z0, AnalyticAt ℂ σ z := by
    filter_upwards [htarget_ev, hsrc_ev] with z hztz hsrcz
    exact analyticAt_chartTransition_aux P (𝒟.center i) hztz hsrcz
  have hG_mer : MeromorphicAt G (ctr P) := meromorphicAt_evalAtPoint_chart P f
  have hG_analytic_off_nhds : ∀ᶠ w in 𝓝 (ctr P), w ≠ ctr P → AnalyticAt ℂ G w := by
    have h := meromorphicAt_eventually_analyticAt_off_center hG_mer
    rw [eventually_nhdsWithin_iff] at h
    exact h
  have hσcont : Tendsto σ (𝓝 z0) (𝓝 (ctr P)) := by
    simpa [hσval] using hσ0.continuousAt.tendsto
  have hG_pull : ∀ᶠ z in 𝓝 z0, σ z ≠ ctr P → AnalyticAt ℂ G (σ z) :=
    hσcont.eventually hG_analytic_off_nhds
  have hσ_ne_ctr : ∀ᶠ z in 𝓝[≠] z0, σ z ≠ ctr P := by
    filter_upwards [htarget_ev.filter_mono nhdsWithin_le_nhds,
      hsrc_ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hztz hsrcz hne
    intro heq
    have hleftQ := (φ P).left_inv hsrcz
    have hleftP := (φ P).left_inv (mem_extChartAt_source P)
    have hsymm_eq : e.symm z = P := by
      calc e.symm z = (φ P).symm ((φ P) (e.symm z)) := hleftQ.symm
        _ = (φ P).symm (ctr P) := by
              rw [show (φ P) (e.symm z) = σ z from rfl, heq]
        _ = P := hleftP
    have hzeq : z = z0 := by
      calc z = e (e.symm z) := (e.right_inv hztz).symm
        _ = e P := by rw [hsymm_eq]
        _ = z0 := rfl
    exact hne hzeq
  have hloc : ∀ᶠ z in 𝓝 z0, algChartCoeff 𝒟 f i =ᶠ[𝓝 z] G ∘ σ :=
    hcomp.eventually_nhds
  filter_upwards [hloc.filter_mono nhdsWithin_le_nhds,
    hAnσ_ev.filter_mono nhdsWithin_le_nhds,
    hG_pull.filter_mono nhdsWithin_le_nhds,
    hσ_ne_ctr, self_mem_nhdsWithin] with z hlocz hAnσz hGpull hσne hne
  have hAnGσ : AnalyticAt ℂ G (σ z) := hGpull hσne
  rw [hlocz.deriv_eq]
  have h1 : HasDerivAt G (deriv G (σ z)) (σ z) := hAnGσ.differentiableAt.hasDerivAt
  have h2 : HasDerivAt σ (deriv σ z) z := hAnσz.differentiableAt.hasDerivAt
  exact (HasDerivAt.comp (h := σ) (x := z) h1 h2).deriv

/-- Order of the derivative of the canonical chart reading equals the algebraic
differential order at the corresponding place. -/
private lemma meromorphicOrderAt_deriv_evalAtPoint_chart_eq_ordDifferential
    (P : X) {t : MeroField X} (ht : Transcendental ℂ t) :
    meromorphicOrderAt (deriv (fun w : ℂ => evalAtPoint ((φ P).symm w) t)) (ctr P) =
      (((placeAt P).ordDifferential (KaehlerDifferential.D ℂ (MeroField X) t) : ℤ) :
        WithTop ℤ) := by
  classical
  let v := placeAt P
  let τ : ℂ → ℂ := fun w => placeChartOf v (toPlace ((φ P).symm w))
  let G : ℂ → ℂ := fun w => evalAtPoint ((φ P).symm w) t
  let H : ℂ → ℂ := v.chartRead t
  have hF : AlgebraicCurve.PrimitiveAlongProof.ChartCompatible (MeroField X) :=
    AlgebraicCurve.chartsRead (MeroField X)
  have htoPlace_chart := toPlace_chart_analyticAt (X := X) P
  have hτAn : AnalyticAt ℂ τ (ctr P) := by
    change AnalyticAt ℂ (fun w : ℂ => placeChartOf (placeAt P)
      (toPlace ((φ P).symm w))) (ctr P)
    exact htoPlace_chart.1
  have hτderiv : deriv τ (ctr P) ≠ 0 := by
    change deriv (fun w : ℂ => placeChartOf (placeAt P)
      (toPlace ((φ P).symm w))) (ctr P) ≠ 0
    exact htoPlace_chart.2
  have hτval : τ (ctr P) = extChartAt 𝓘(ℂ, ℂ) v v := by
    have hQ : (φ P).symm (ctr P) = P := extChartAt_to_inv (I := 𝓘(ℂ)) P
    simp only [τ, v, extChartAt_place_eq_placeChart]
    rw [hQ]
    rfl
  have hDt_ne : KaehlerDifferential.D ℂ (MeroField X) t ≠ 0 :=
    AlgebraicCurve.D_ne_zero_of_transcendental (K := ℂ) (F := MeroField X)
      (AlgebraicCurve.IsFunctionField.exists_transcendental (K := ℂ) (F := MeroField X)) ht
  haveI hDC : v.DCoordGenerates :=
    AlgebraicCurve.dCoordGenerates_of_isCurveOver (K := ℂ) (F := MeroField X) v
  have ht_ne : t ≠ 0 := by
    intro h0
    apply ht
    rw [h0]
    exact isAlgebraic_zero
  -- comparison off the centre
  have hQcont : Tendsto (fun z : ℂ => (φ P).symm z) (𝓝 (ctr P)) (𝓝 P) := by
    have h := (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) P).tendsto
    rw [extChartAt_to_inv (I := 𝓘(ℂ)) P] at h
    exact h
  have htoPlace_cont : Tendsto (fun z : ℂ => toPlace ((φ P).symm z)) (𝓝 (ctr P)) (𝓝 v) := by
    have h := ((continuous_toPlace (X := X)).tendsto P).comp hQcont
    simpa [v, Function.comp_def, toPlace] using h
  have hto_src : ∀ᶠ z in 𝓝 (ctr P),
      toPlace ((φ P).symm z) ∈ (placeChartOf v).source := by
    have hmem : v ∈ (placeChartOf v).source :=
      (surface (MeroField X)).mem_chart_source v
    exact htoPlace_cont.eventually ((isOpen_placeChart_source v).mem_nhds hmem)
  have hQ_ne_P : ∀ᶠ z in 𝓝[≠] (ctr P), (φ P).symm z ≠ P := by
    have htgt : ∀ᶠ z in 𝓝[≠] (ctr P), z ∈ (φ P).target :=
      eventually_nhdsWithin_of_eventually_nhds
        ((isOpen_extChartAt_target (I := 𝓘(ℂ)) P).mem_nhds (mem_extChartAt_target P))
    filter_upwards [htgt, self_mem_nhdsWithin] with z hzt hne hQ
    apply hne
    calc z = (φ P) ((φ P).symm z) := ((φ P).right_inv hzt).symm
      _ = (φ P) P := by rw [hQ]
      _ = ctr P := rfl
  let Poles : Set X := {R : X | orderAt R t < 0}
  have hfin : Poles.Finite := MeroField.finite_poles t
  have hno_other : ∀ᶠ z in 𝓝 (ctr P),
      (φ P).symm z ∉ Poles \ {P} := by
    have hfin' : (Poles \ {P}).Finite := hfin.subset Set.diff_subset
    exact hQcont.eventually (hfin'.isClosed.isOpen_compl.mem_nhds (by simp [Set.mem_diff]))
  have hQ_not_pole : ∀ᶠ z in 𝓝[≠] (ctr P),
      (0 : WithTop ℤ) ≤ orderAt ((φ P).symm z) t := by
    filter_upwards [hno_other.filter_mono nhdsWithin_le_nhds, hQ_ne_P] with z hnz hne
    have hnot : (φ P).symm z ∉ Poles := by
      intro hp
      exact hnz ⟨hp, hne⟩
    exact le_of_not_gt hnot
  have hev : G =ᶠ[𝓝[≠] (ctr P)] H ∘ τ := by
    filter_upwards [hQ_not_pole, hto_src.filter_mono nhdsWithin_le_nhds] with z hord hsrc
    let R : X := (φ P).symm z
    have hleft : (placeChartOf v).symm (placeChartOf v (toPlace R)) = toPlace R :=
      (placeChartOf v).left_inv hsrc
    have hchartRead : H (τ z) = (placeAt R).evalAt t := by
      simp only [H, τ, R, AlgebraicCurve.Place.chartRead_apply]
      rw [extChartAt_place_eq_placeChart]
      rw [hleft]
      rfl
    calc G z = evalAtPoint R t := rfl
      _ = (placeAt R).evalAt t := (placeAt_evalAt_eq_evalAtPoint R hord).symm
      _ = H (τ z) := hchartRead.symm
  have hloc : ∀ᶠ z in 𝓝[≠] (ctr P), G =ᶠ[𝓝 z] H ∘ τ := by
    change ∀ᶠ z in 𝓝[≠] (ctr P), G z = (H ∘ τ) z at hev
    rw [eventually_nhdsWithin_iff] at hev
    have h1 : ∀ᶠ z in 𝓝 (ctr P), ∀ᶠ w in 𝓝 z, w ≠ ctr P → G w = (H ∘ τ) w :=
      Filter.Eventually.eventually_nhds hev
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hne
    have hne_event : ∀ᶠ w in 𝓝 z, w ≠ ctr P :=
      isOpen_compl_singleton.mem_nhds (by simpa using hne)
    filter_upwards [hz, hne_event] with w hw hwne
    exact hw hwne
  have hAnτ : ∀ᶠ z in 𝓝[≠] (ctr P), AnalyticAt ℂ τ z :=
    hτAn.eventually_analyticAt.filter_mono nhdsWithin_le_nhds
  have hH_mer : MeromorphicAt H (extChartAt 𝓘(ℂ, ℂ) v v) :=
    (hF t ht_ne v).1
  have hH_analytic_off : ∀ᶠ w in 𝓝 (extChartAt 𝓘(ℂ, ℂ) v v),
      w ≠ extChartAt 𝓘(ℂ, ℂ) v v → AnalyticAt ℂ H w := by
    have h := meromorphicAt_eventually_analyticAt_off_center hH_mer
    rw [eventually_nhdsWithin_iff] at h
    exact h
  have hH_pull : ∀ᶠ z in 𝓝 (ctr P), τ z ≠ extChartAt 𝓘(ℂ, ℂ) v v →
      AnalyticAt ℂ H (τ z) := by
    have hτcont : Tendsto τ (𝓝 (ctr P)) (𝓝 (extChartAt 𝓘(ℂ, ℂ) v v)) := by
      simpa [hτval] using hτAn.continuousAt.tendsto
    exact hτcont.eventually hH_analytic_off
  have hτ_ne_ctr : ∀ᶠ z in 𝓝[≠] (ctr P), τ z ≠ extChartAt 𝓘(ℂ, ℂ) v v := by
    have htgt_ev : ∀ᶠ z in 𝓝 (ctr P), z ∈ (φ P).target :=
      (isOpen_extChartAt_target (I := 𝓘(ℂ)) P).mem_nhds (mem_extChartAt_target P)
    filter_upwards [hto_src.filter_mono nhdsWithin_le_nhds,
      htgt_ev.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hsrc hzt hne
    intro heq
    have hleftR : (placeChartOf v).symm
        (placeChartOf v (toPlace ((φ P).symm z))) = toPlace ((φ P).symm z) :=
      (placeChartOf v).left_inv hsrc
    have hleftP : (placeChartOf v).symm (placeChartOf v v) = v :=
      (placeChartOf v).left_inv ((surface (MeroField X)).mem_chart_source v)
    have hto_eq : toPlace ((φ P).symm z) = placeAt P := by
      calc toPlace ((φ P).symm z)
          = (placeChartOf v).symm (placeChartOf v (toPlace ((φ P).symm z))) := hleftR.symm
        _ = (placeChartOf v).symm (extChartAt 𝓘(ℂ, ℂ) v v) := by
              rw [extChartAt_place_eq_placeChart]; exact congrArg (placeChartOf v).symm heq
        _ = (placeChartOf v).symm (placeChartOf v v) := by
              rw [extChartAt_place_eq_placeChart]
        _ = v := hleftP
    have hQeq : (φ P).symm z = P := by
      apply MeroField.toPlace_injective (X := X)
      rw [hto_eq]
      rfl
    apply hne
    calc z = (φ P) ((φ P).symm z) := ((φ P).right_inv hzt).symm
      _ = (φ P) P := by rw [hQeq]
      _ = ctr P := rfl
  have hderiv_ev : deriv G =ᶠ[𝓝[≠] (ctr P)]
      fun z => deriv H (τ z) * deriv τ z := by
    filter_upwards [hloc, hAnτ, hH_pull.filter_mono nhdsWithin_le_nhds,
      hτ_ne_ctr] with z hz hzτ hHpull hτne
    have hAnHτ : AnalyticAt ℂ H (τ z) := hHpull hτne
    rw [hz.deriv_eq]
    have h1 : HasDerivAt H (deriv H (τ z)) (τ z) := hAnHτ.differentiableAt.hasDerivAt
    have h2 : HasDerivAt τ (deriv τ z) z := hzτ.differentiableAt.hasDerivAt
    exact (HasDerivAt.comp (h := τ) (x := z) h1 h2).deriv
  -- order of `deriv H ∘ τ` and of `deriv τ`
  have hDerH_mer : MeromorphicAt (deriv H) (extChartAt 𝓘(ℂ, ℂ) v v) := hH_mer.deriv
  have hDerH_comp_mer : MeromorphicAt (deriv H ∘ τ) (ctr P) := by
    have hM : MeromorphicAt (deriv H) (τ (ctr P)) := by
      rw [hτval]
      exact hDerH_mer
    have h := hM.comp_analyticAt (x := ctr P) (g := τ) hτAn
    simpa only [Function.comp_def] using h
  have hDerτ_mer : MeromorphicAt (deriv τ) (ctr P) := hτAn.deriv.meromorphicAt
  have hordDerτ : meromorphicOrderAt (deriv τ) (ctr P) = 0 := by
    have hzero : analyticOrderAt (deriv τ) (ctr P) = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr hτderiv)
    rw [hτAn.deriv.meromorphicOrderAt_eq, hzero]
    simp
  have hord_comp : meromorphicOrderAt (deriv H ∘ τ) (ctr P) =
      meromorphicOrderAt (deriv H) (extChartAt 𝓘(ℂ, ℂ) v v) := by
    have h := meromorphicOrderAt_comp_of_deriv_ne_zero (f := deriv H) (g := τ)
      hτAn hτderiv
    simpa [hτval] using h
  have hord_derH : meromorphicOrderAt (deriv H) (extChartAt 𝓘(ℂ, ℂ) v v) =
      meromorphicOrderAt (v.readDifferential (KaehlerDifferential.D ℂ (MeroField X) t))
        (extChartAt 𝓘(ℂ, ℂ) v v) :=
    meromorphicOrderAt_congr
      (deriv_chartRead_eq_readDifferential_punctured hF v t)
  have hord_read : meromorphicOrderAt (v.readDifferential (KaehlerDifferential.D ℂ (MeroField X) t))
      (extChartAt 𝓘(ℂ, ℂ) v v) =
      (((v.ordDifferential (KaehlerDifferential.D ℂ (MeroField X) t)) : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_readDifferential_eq_ordDifferential hF v
      (Place.differentialCoeff_ne_zero (K := ℂ) (F := MeroField X) (v := v) hDt_ne)
  have horder_prod :
      meromorphicOrderAt (fun z => deriv H (τ z) * deriv τ z) (ctr P) =
        meromorphicOrderAt (deriv H ∘ τ) (ctr P) + meromorphicOrderAt (deriv τ) (ctr P) := by
    rw [← meromorphicOrderAt_mul hDerH_comp_mer hDerτ_mer]
    rfl
  rw [meromorphicOrderAt_congr hderiv_ev, horder_prod, hord_comp, hordDerτ, add_zero,
    hord_derH, hord_read]

/-- **Differential-order bridge.**  At every point of every inner chart, the order of the
derivative of the chart coefficient of the transcendental coordinate `t` is the algebraic
differential order `ordDifferential (D t)` at the corresponding place. -/
theorem meromorphicOrderAt_deriv_algChartCoeff_eq_ordDifferential
    (𝒟 : ChartDiskCover X) {t : MeroField X} (ht : Transcendental ℂ t)
    (i : Fin 𝒟.n) {P : X} (hP : P ∈ (𝒟.innerDisk i : Set X)) :
    meromorphicOrderAt (deriv (algChartCoeff 𝒟 t i))
        (extChartAt 𝓘(ℂ) (𝒟.center i) P) =
      (((placeAt P).ordDifferential (KaehlerDifferential.D ℂ (MeroField X) t) : ℤ) :
        WithTop ℤ) := by
  classical
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  let z0 := e P
  let σ : ℂ → ℂ := fun z => (φ P) (e.symm z)
  let G : ℂ → ℂ := fun w => evalAtPoint ((φ P).symm w) t
  have hPsrc : P ∈ e.source := 𝒟.inner_subset_chart_source i hP
  have hzt : z0 ∈ e.target := e.map_source hPsrc
  have hsymm : e.symm z0 = P := e.left_inv hPsrc
  have hσ0 : AnalyticAt ℂ σ z0 := analyticAt_chartTransition_aux P (𝒟.center i) hzt
    (by rw [hsymm]; exact mem_extChartAt_source P)
  have hσ0deriv : deriv σ z0 ≠ 0 := deriv_chartTransition_aux_ne_zero P (𝒟.center i) hzt
    (by rw [hsymm]; exact mem_extChartAt_source P)
  have hσval : σ z0 = ctr P := by
    simp only [σ, hsymm]
  have hder_eq := deriv_algChartCoeff_eventuallyEq_canonical 𝒟 t i hP
  -- derivative of the canonical chart reading
  have hG_bridge := meromorphicOrderAt_deriv_evalAtPoint_chart_eq_ordDifferential P ht
  -- meromorphy of `deriv G ∘ σ` and order of `deriv σ`
  have hG_mer : MeromorphicAt G (ctr P) := meromorphicAt_evalAtPoint_chart P t
  have hDerG_mer : MeromorphicAt (deriv G) (ctr P) := hG_mer.deriv
  have hDerG_comp_mer : MeromorphicAt (deriv G ∘ σ) z0 := by
    have hM : MeromorphicAt (deriv G) (σ z0) := by
      rw [hσval]
      exact hDerG_mer
    have h := hM.comp_analyticAt (x := z0) (g := σ) hσ0
    simpa only [Function.comp_def] using h
  have hDerσ_mer : MeromorphicAt (deriv σ) z0 := hσ0.deriv.meromorphicAt
  have hordDerσ : meromorphicOrderAt (deriv σ) z0 = 0 := by
    have hzero : analyticOrderAt (deriv σ) z0 = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr hσ0deriv)
    rw [hσ0.deriv.meromorphicOrderAt_eq, hzero]
    simp
  have hord_comp : meromorphicOrderAt (deriv G ∘ σ) z0 =
      meromorphicOrderAt (deriv G) (ctr P) := by
    have h := meromorphicOrderAt_comp_of_deriv_ne_zero (f := deriv G) (g := σ)
      hσ0 hσ0deriv
    simpa [hσval] using h
  have horder_prod :
      meromorphicOrderAt (fun z => deriv G (σ z) * deriv σ z) z0 =
        meromorphicOrderAt (deriv G ∘ σ) z0 + meromorphicOrderAt (deriv σ) z0 := by
    rw [← meromorphicOrderAt_mul hDerG_comp_mer hDerσ_mer]
    rfl
  rw [meromorphicOrderAt_congr hder_eq, horder_prod, hord_comp, hordDerσ, add_zero,
    hG_bridge]

end XOrderBridge


/-! ## The quotient map to a Riemann--Roch space and the algebraic bound -/

section AlgebraicBound

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- Order of a chart coefficient of a global meromorphic function in an inner chart. -/
lemma meromorphicOrderAt_algChartCoeff_eq_orderAt (𝒟 : ChartDiskCover X)
    (f : MeroField X) (i : Fin 𝒟.n) {P : X}
    (hP : P ∈ (𝒟.innerDisk i : Set X)) :
    meromorphicOrderAt (algChartCoeff 𝒟 f i)
        (extChartAt 𝓘(ℂ) (𝒟.center i) P) = orderAt P f := by
  classical
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  let z0 := e P
  let σ : ℂ → ℂ := fun z => (φ P) (e.symm z)
  let G : ℂ → ℂ := fun w => evalAtPoint ((φ P).symm w) f
  have hPsrc : P ∈ e.source := 𝒟.inner_subset_chart_source i hP
  have hzt : z0 ∈ e.target := e.map_source hPsrc
  have hsymm : e.symm z0 = P := e.left_inv hPsrc
  have hcomp : algChartCoeff 𝒟 f i =ᶠ[𝓝 z0] G ∘ σ := by
    have hcont : Tendsto e.symm (𝓝 z0) (𝓝 P) := by
      have h := (continuousAt_extChartAt_symm'' hzt).tendsto
      have h' : Tendsto (fun z' : ℂ => e.symm z') (𝓝 z0) (𝓝 (e.symm z0)) := by
        simpa [e, ctr, φ, extChartAt] using h
      simpa [hsymm] using h'

    have hsrc : ∀ᶠ z in 𝓝 z0, e.symm z ∈ (φ P).source :=
      hcont.eventually
        ((isOpen_extChartAt_source (I := 𝓘(ℂ)) P).mem_nhds (mem_extChartAt_source P))
    filter_upwards [hsrc] with z hz
    simp only [algChartCoeff, σ, G, Function.comp_apply]
    rw [(φ P).left_inv hz]
  have hσ0 : AnalyticAt ℂ σ z0 := analyticAt_chartTransition_aux P (𝒟.center i) hzt
    (by rw [hsymm]; exact mem_extChartAt_source P)
  have hσ0deriv : deriv σ z0 ≠ 0 := deriv_chartTransition_aux_ne_zero P (𝒟.center i) hzt
    (by rw [hsymm]; exact mem_extChartAt_source P)
  have hσval : σ z0 = ctr P := by
    simp only [σ, hsymm]
  have hcomp_order : meromorphicOrderAt (G ∘ σ) z0 = meromorphicOrderAt G (ctr P) := by
    have h := meromorphicOrderAt_comp_of_deriv_ne_zero (f := G) (g := σ) hσ0 hσ0deriv
    simpa [hσval] using h
  calc meromorphicOrderAt (algChartCoeff 𝒟 f i) z0
      = meromorphicOrderAt (G ∘ σ) z0 :=
        meromorphicOrderAt_congr (hcomp.filter_mono nhdsWithin_le_nhds)
    _ = meromorphicOrderAt G (ctr P) := hcomp_order
    _ = orderAt P f := meromorphicOrderAt_evalAtPoint_chart P f

/-- Order of the chart coefficient of the algebraic differential `c₀ • D t`. -/
lemma meromorphicOrderAt_algDifferentialCoeff_eq_ordDifferential (𝒟 : ChartDiskCover X)
    (c₀ t : MeroField X) {ω₀ : Ω[MeroField X⁄ℂ]} (hω₀ : ω₀ ≠ 0)
    (hc₀ : c₀ • KaehlerDifferential.D ℂ (MeroField X) t = ω₀)
    (ht : Transcendental ℂ t) (i : Fin 𝒟.n) {P : X}
    (hP : P ∈ (𝒟.innerDisk i : Set X)) :
    meromorphicOrderAt (algDifferentialCoeff 𝒟 c₀ t i)
        (extChartAt 𝓘(ℂ) (𝒟.center i) P) =
      (((placeAt P).ordDifferential ω₀ : ℤ) : WithTop ℤ) := by
  classical
  let v := placeAt P
  let z0 := extChartAt 𝓘(ℂ) (𝒟.center i) P
  have hz0 : z0 ∈ chartTarget 𝒟 i := ⟨P, hP, rfl⟩
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    apply hω₀
    rw [← hc₀, h0, zero_smul]
  have hDt_ne : KaehlerDifferential.D ℂ (MeroField X) t ≠ 0 :=
    AlgebraicCurve.D_ne_zero_of_transcendental (K := ℂ) (F := MeroField X)
      (AlgebraicCurve.IsFunctionField.exists_transcendental (K := ℂ) (F := MeroField X)) ht
  haveI hDC : v.DCoordGenerates :=
    AlgebraicCurve.dCoordGenerates_of_isCurveOver (K := ℂ) (F := MeroField X) v
  have hc_mer : MeromorphicAt (algChartCoeff 𝒟 c₀ i) z0 :=
    meromorphicAt_algChartCoeff 𝒟 c₀ i hz0
  have ht_mer : MeromorphicAt (algChartCoeff 𝒟 t i) z0 :=
    meromorphicAt_algChartCoeff 𝒟 t i hz0
  have hd_mer : MeromorphicAt (deriv (algChartCoeff 𝒟 t i)) z0 := ht_mer.deriv
  have hord_c : meromorphicOrderAt (algChartCoeff 𝒟 c₀ i) z0 =
      (((placeAt P).ord c₀ : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_algChartCoeff_eq_orderAt 𝒟 c₀ i hP,
      orderAt_eq_placeAt_ord P hc₀_ne]
  have hord_d : meromorphicOrderAt (deriv (algChartCoeff 𝒟 t i)) z0 =
      (((placeAt P).ordDifferential (KaehlerDifferential.D ℂ (MeroField X) t) : ℤ) :
        WithTop ℤ) :=
    meromorphicOrderAt_deriv_algChartCoeff_eq_ordDifferential 𝒟 ht i hP
  have h_ord_int : v.ordDifferential ω₀ =
      v.ord c₀ + v.ordDifferential (KaehlerDifferential.D ℂ (MeroField X) t) := by
    have hcoeff : v.differentialCoeff ω₀ =
        c₀ * v.differentialCoeff (KaehlerDifferential.D ℂ (MeroField X) t) := by
      rw [← hc₀, v.differentialCoeff_smul]
    have hDtcoeff_ne :
        v.differentialCoeff (KaehlerDifferential.D ℂ (MeroField X) t) ≠ 0 :=
      Place.differentialCoeff_ne_zero (K := ℂ) (F := MeroField X) (v := v) hDt_ne
    unfold Place.ordDifferential
    rw [hcoeff, v.ord_mul hc₀_ne hDtcoeff_ne]
  have h_cast :
      (((v.ordDifferential ω₀ : ℤ) : WithTop ℤ)) =
        (((v.ord c₀ : ℤ) : WithTop ℤ)) +
          (((v.ordDifferential (KaehlerDifferential.D ℂ (MeroField X) t) : ℤ) :
            WithTop ℤ)) := by
    rw [h_ord_int]
    push_cast
    ring
  calc meromorphicOrderAt (algDifferentialCoeff 𝒟 c₀ t i) z0
      = meromorphicOrderAt (algChartCoeff 𝒟 c₀ i) z0 +
          meromorphicOrderAt (deriv (algChartCoeff 𝒟 t i)) z0 := by
        change meromorphicOrderAt
          ((algChartCoeff 𝒟 c₀ i) * deriv (algChartCoeff 𝒟 t i)) z0 = _
        rw [meromorphicOrderAt_mul hc_mer hd_mer]
    _ = (((v.ord c₀ : ℤ) : WithTop ℤ)) +
          (((v.ordDifferential (KaehlerDifferential.D ℂ (MeroField X) t) : ℤ) :
            WithTop ℤ)) := by
        rw [hord_c, hord_d]
    _ = (((v.ordDifferential ω₀ : ℤ) : WithTop ℤ)) := h_cast.symm

/-- Order of the chart coefficient of an algebraic differential, with the canonical divisor
`K_alg = canonicalDivisorOf hω₀` on the right. -/
lemma meromorphicOrderAt_algDifferentialCoeff_eq_canonicalDivisor (𝒟 : ChartDiskCover X)
    (c₀ t : MeroField X) {ω₀ : Ω[MeroField X⁄ℂ]} (hω₀ : ω₀ ≠ 0)
    (hc₀ : c₀ • KaehlerDifferential.D ℂ (MeroField X) t = ω₀)
    (ht : Transcendental ℂ t) (i : Fin 𝒟.n) {P : X}
    (hP : P ∈ (𝒟.innerDisk i : Set X)) :
    meromorphicOrderAt (algDifferentialCoeff 𝒟 c₀ t i)
        (extChartAt 𝓘(ℂ) (𝒟.center i) P) =
      (((canonicalDivisorOf hω₀ (placeAt P)) : ℤ) : WithTop ℤ) := by
  rw [meromorphicOrderAt_algDifferentialCoeff_eq_ordDifferential 𝒟 c₀ t hω₀ hc₀ ht i hP,
    canonicalDivisorOf_apply hω₀]

/-- Local quotient coefficient `h_i / g_i`, where `g_i` is the chart coefficient of
`c₀ • D t`. -/
noncomputable def ratioCoeff (𝒟 : ChartDiskCover X) (c₀ t : MeroField X)
    (η : HoloOneForm 𝒟) (i : Fin 𝒟.n) : ℂ → ℂ :=
  fun z => η.coeff i z * (algDifferentialCoeff 𝒟 c₀ t i z)⁻¹

/-- The quotient coefficients agree at regular overlap points. -/
private lemma ratioCoeff_eq_on_overlap_of_regular (𝒟 : ChartDiskCover X)
    (c₀ t : MeroField X) (η : HoloOneForm 𝒟) {i j : Fin 𝒟.n} {z : ℂ}
    (hz : z ∈ chartOverlap 𝒟 i j)
    (hreg : (0 : WithTop ℤ) ≤ orderAt ((extChartAt 𝓘(ℂ) (𝒟.center i)).symm z) t) :
    ratioCoeff 𝒟 c₀ t η i z =
      ratioCoeff 𝒟 c₀ t η j (chartTransition 𝒟 i j z) := by
  let d := deriv (chartTransition 𝒟 i j) z
  have hd : d ≠ 0 := deriv_chartTransition_ne_zero i j hz
  have hh := η.coeff_transition hz
  have hc := algChartCoeff_transition 𝒟 c₀ hz
  have ht := deriv_algChartCoeff_transition_of_regular 𝒟 t hz hreg
  have hg : algDifferentialCoeff 𝒟 c₀ t i z =
      algDifferentialCoeff 𝒟 c₀ t j (chartTransition 𝒟 i j z) * d := by
    simp only [algDifferentialCoeff, hc, ht, d]
    ring
  have hj_eq : algDifferentialCoeff 𝒟 c₀ t j (chartTransition 𝒟 i j z) = 0 →
      algDifferentialCoeff 𝒟 c₀ t i z = 0 := by
    intro h0
    rw [hg, h0, zero_mul]
  simp only [ratioCoeff]
  rw [hh, hg]
  by_cases h0 : algDifferentialCoeff 𝒟 c₀ t j (chartTransition 𝒟 i j z) = 0
  · simp [h0, hj_eq h0]
  · have hprod : algDifferentialCoeff 𝒟 c₀ t j (chartTransition 𝒟 i j z) * d ≠ 0 :=
      mul_ne_zero h0 hd
    field_simp [h0, hprod]
    rfl

/-- A fixed chart index containing a point. -/
noncomputable def chartIndex (𝒟 : ChartDiskCover X) (P : X) : Fin 𝒟.n :=
  Classical.choose (𝒟.exists_mem_innerDisk P)

lemma mem_chartIndex (𝒟 : ChartDiskCover X) (P : X) :
    P ∈ (𝒟.innerDisk (chartIndex 𝒟 P) : Set X) :=
  Classical.choose_spec (𝒟.exists_mem_innerDisk P)

/-- Pointwise total function representing the quotient `η / (c₀ • D t)`. -/
noncomputable def ratioTotal (𝒟 : ChartDiskCover X) (c₀ t : MeroField X)
    (η : HoloOneForm 𝒟) (P : X) : ℂ :=
  ratioCoeff 𝒟 c₀ t η (chartIndex 𝒟 P)
    (extChartAt 𝓘(ℂ) (𝒟.center (chartIndex 𝒟 P)) P)

/-- The total quotient function agrees with any chart coefficient of the quotient off the
centre. -/
private lemma ratioTotal_eventuallyEq_chart (𝒟 : ChartDiskCover X) (c₀ t : MeroField X)
    (η : HoloOneForm 𝒟) (i : Fin 𝒟.n) {P : X}
    (hP : P ∈ (𝒟.innerDisk i : Set X)) :
    (fun z : ℂ => ratioTotal 𝒟 c₀ t η ((φ P).symm z)) =ᶠ[𝓝[≠] (ctr P)]
      fun z : ℂ => ratioCoeff 𝒟 c₀ t η i
        (extChartAt 𝓘(ℂ) (𝒟.center i) ((φ P).symm z)) := by
  classical
  let Q : ℂ → X := fun z => (φ P).symm z
  have hcontQ : Tendsto Q (𝓝 (ctr P)) (𝓝 P) := by
    have h := (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) P).tendsto
    rw [extChartAt_to_inv (I := 𝓘(ℂ)) P] at h
    simpa [Q, ctr, φ, extChartAt] using h
  have hQ_ne : ∀ᶠ z in 𝓝[≠] (ctr P), Q z ≠ P := by
    have htgt : ∀ᶠ z in 𝓝[≠] (ctr P), z ∈ (φ P).target :=
      eventually_nhdsWithin_of_eventually_nhds
        ((isOpen_extChartAt_target (I := 𝓘(ℂ)) P).mem_nhds (mem_extChartAt_target P))
    filter_upwards [htgt, self_mem_nhdsWithin] with z hzt hne hQ
    apply hne
    calc z = (φ P) (Q z) := ((φ P).right_inv hzt).symm
      _ = (φ P) P := by rw [hQ]
      _ = ctr P := rfl
  have hQi : ∀ᶠ z in 𝓝[≠] (ctr P), Q z ∈ (𝒟.innerDisk i : Set X) := by
    have hopen : IsOpen ((𝒟.innerDisk i : Opens X) : Set X) := (𝒟.innerDisk i).isOpen
    exact (hcontQ.eventually (hopen.mem_nhds hP)).filter_mono nhdsWithin_le_nhds
  let Poles : Set X := {R : X | orderAt R t < 0}
  have hfin : Poles.Finite := MeroField.finite_poles t
  have hno_other : ∀ᶠ z in 𝓝 (ctr P), Q z ∉ Poles \ {P} := by
    have hfin' : (Poles \ {P}).Finite := hfin.subset Set.diff_subset
    exact hcontQ.eventually (hfin'.isClosed.isOpen_compl.mem_nhds (by simp [Set.mem_diff]))
  have hQ_not_pole : ∀ᶠ z in 𝓝[≠] (ctr P), (0 : WithTop ℤ) ≤ orderAt (Q z) t := by
    filter_upwards [hno_other.filter_mono nhdsWithin_le_nhds, hQ_ne] with z hnz hne
    have hnot : Q z ∉ Poles := by
      intro hp
      exact hnz ⟨hp, hne⟩
    exact le_of_not_gt hnot
  filter_upwards [hQi, hQ_not_pole] with z hQzi hreg
  let j := chartIndex 𝒟 (Q z)
  have hQj : Q z ∈ (𝒟.innerDisk j : Set X) := mem_chartIndex 𝒟 (Q z)
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  let zi := e (Q z)
  have hsymm : e.symm zi = Q z := e.left_inv (𝒟.inner_subset_chart_source i hQzi)
  have hzov : zi ∈ chartOverlap 𝒟 i j := by
    refine ⟨?_, ?_⟩
    · exact ⟨Q z, hQzi, rfl⟩
    · change e.symm zi ∈ (𝒟.innerDisk j : Set X)
      rw [hsymm]
      exact hQj
  have hreg' : (0 : WithTop ℤ) ≤ orderAt (e.symm zi) t := by
    rw [hsymm]
    exact hreg
  have heq := ratioCoeff_eq_on_overlap_of_regular 𝒟 c₀ t η hzov hreg'
  have hτ : chartTransition 𝒟 i j zi =
      extChartAt 𝓘(ℂ) (𝒟.center j) (Q z) := by
    simp only [chartTransition, zi]
    rw [hsymm]
  have hratio_j : ratioCoeff 𝒟 c₀ t η j
      (extChartAt 𝓘(ℂ) (𝒟.center j) (Q z)) =
      ratioCoeff 𝒟 c₀ t η i (e (Q z)) := by
    rw [← hτ]
    exact heq.symm
  simpa [ratioTotal, chartIndex, Q, e, zi, j] using hratio_j

/-- The quotient as a global meromorphic function. -/
noncomputable def ratioMeroFun (𝒟 : ChartDiskCover X) (c₀ t : MeroField X)
    (η : HoloOneForm 𝒟) : MeroFun X where
  toFun := ratioTotal 𝒟 c₀ t η
  meromorphic := by
    classical
    intro P
    let i := chartIndex 𝒟 P
    have hP : P ∈ (𝒟.innerDisk i : Set X) := mem_chartIndex 𝒟 P
    let e := extChartAt 𝓘(ℂ) (𝒟.center i)
    let σ : ℂ → ℂ := fun z => e ((φ P).symm z)
    have hσ : AnalyticAt ℂ σ (ctr P) := by
      refine analyticAt_chartTransition_aux (𝒟.center i) P
        (mem_extChartAt_target P) ?_
      have hQ : (φ P).symm (ctr P) = P := extChartAt_to_inv (I := 𝓘(ℂ)) P
      rw [hQ]
      exact 𝒟.inner_subset_chart_source i hP
    have hz0 : e P ∈ chartTarget 𝒟 i := ⟨P, hP, rfl⟩
    have hratio_mer : MeromorphicAt (ratioCoeff 𝒟 c₀ t η i) (e P) :=
      ((HoloOneForm.coeff_analytic η i hz0).meromorphicAt).mul
        (algDifferentialCoeff_meromorphicAt 𝒟 c₀ t i hz0).inv
    have hcomp_mer : MeromorphicAt (fun z : ℂ => ratioCoeff 𝒟 c₀ t η i (σ z)) (ctr P) := by
      have hval : σ (ctr P) = e P := by
        simp only [σ]
        rw [extChartAt_to_inv (I := 𝓘(ℂ)) P]
      have hM : MeromorphicAt (ratioCoeff 𝒟 c₀ t η i) (σ (ctr P)) := by
        rw [hval]
        exact hratio_mer
      have h := hM.comp_analyticAt (x := ctr P) (g := σ) hσ
      simpa only [Function.comp_def] using h
    have hev := ratioTotal_eventuallyEq_chart 𝒟 c₀ t η i hP
    exact (MeromorphicAt.meromorphicAt_congr hev).mpr hcomp_mer

/-- The quotient `η / (c₀ • D t)` as an element of the meromorphic function field. -/
noncomputable def ratioMeroField (𝒟 : ChartDiskCover X) (c₀ t : MeroField X)
    (η : HoloOneForm 𝒟) : MeroField X :=
  mk X (ratioMeroFun 𝒟 c₀ t η)

lemma ratioMeroField_add (𝒟 : ChartDiskCover X) (c₀ t : MeroField X)
    (η ξ : HoloOneForm 𝒟) :
    ratioMeroField 𝒟 c₀ t (η + ξ) = ratioMeroField 𝒟 c₀ t η + ratioMeroField 𝒟 c₀ t ξ := by
  classical
  have hfun : (ratioMeroFun 𝒟 c₀ t (η + ξ)).toFun =
      (MeroFun.addFun (ratioMeroFun 𝒟 c₀ t η) (ratioMeroFun 𝒟 c₀ t ξ)).toFun := by
    funext P
    change ratioTotal 𝒟 c₀ t (η + ξ) P =
      ratioTotal 𝒟 c₀ t η P + ratioTotal 𝒟 c₀ t ξ P
    simp only [ratioTotal, ratioCoeff, HoloOneForm.coeff_add, Pi.add_apply, add_mul]
  rw [ratioMeroField, ratioMeroField, ratioMeroField,
    show ratioMeroFun 𝒟 c₀ t (η + ξ) =
        MeroFun.addFun (ratioMeroFun 𝒟 c₀ t η) (ratioMeroFun 𝒟 c₀ t ξ) from
      MeroFun.ext hfun, mk_add]

lemma ratioMeroField_smul (𝒟 : ChartDiskCover X) (c₀ t : MeroField X) (c : ℂ)
    (η : HoloOneForm 𝒟) :
    ratioMeroField 𝒟 c₀ t (c • η) = c • ratioMeroField 𝒟 c₀ t η := by
  classical
  have hfun : (ratioMeroFun 𝒟 c₀ t (c • η)).toFun =
      (MeroFun.smulFun c (ratioMeroFun 𝒟 c₀ t η)).toFun := by
    funext P
    change ratioTotal 𝒟 c₀ t (c • η) P = c * ratioTotal 𝒟 c₀ t η P
    simp only [ratioTotal, ratioCoeff, HoloOneForm.coeff_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [ratioMeroField, ratioMeroField,
    show ratioMeroFun 𝒟 c₀ t (c • η) =
        MeroFun.smulFun c (ratioMeroFun 𝒟 c₀ t η) from MeroFun.ext hfun,
    mk_smul]

/-- Order of the quotient at a point, computed in any chart containing it. -/
private lemma orderAt_ratioMeroField_eq (𝒟 : ChartDiskCover X) (c₀ t : MeroField X)
    (η : HoloOneForm 𝒟) (i : Fin 𝒟.n) {P : X}
    (hP : P ∈ (𝒟.innerDisk i : Set X)) :
    orderAt P (ratioMeroField 𝒟 c₀ t η) =
      meromorphicOrderAt (ratioCoeff 𝒟 c₀ t η i)
        (extChartAt 𝓘(ℂ) (𝒟.center i) P) := by
  classical
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  let σ : ℂ → ℂ := fun z => e ((φ P).symm z)
  have h1 : orderAt P (ratioMeroField 𝒟 c₀ t η) =
      meromorphicOrderAt (fun z : ℂ => ratioTotal 𝒟 c₀ t η ((φ P).symm z)) (ctr P) := by
    change orderAt P (mk X (ratioMeroFun 𝒟 c₀ t η)) = _
    rw [orderAt_mk]
    rfl
  have hev := ratioTotal_eventuallyEq_chart 𝒟 c₀ t η i hP (P := P)
  have h2 : meromorphicOrderAt (fun z : ℂ => ratioTotal 𝒟 c₀ t η ((φ P).symm z)) (ctr P) =
      meromorphicOrderAt (fun z : ℂ => ratioCoeff 𝒟 c₀ t η i (σ z)) (ctr P) :=
    meromorphicOrderAt_congr hev
  have hσ : AnalyticAt ℂ σ (ctr P) := by
    refine analyticAt_chartTransition_aux (𝒟.center i) P
      (mem_extChartAt_target P) ?_
    have hQ : (φ P).symm (ctr P) = P := extChartAt_to_inv (I := 𝓘(ℂ)) P
    rw [hQ]
    exact 𝒟.inner_subset_chart_source i hP
  have hσderiv : deriv σ (ctr P) ≠ 0 := by
    refine deriv_chartTransition_aux_ne_zero (𝒟.center i) P
      (mem_extChartAt_target P) ?_
    have hQ : (φ P).symm (ctr P) = P := extChartAt_to_inv (I := 𝓘(ℂ)) P
    rw [hQ]
    exact 𝒟.inner_subset_chart_source i hP
  have hσval : σ (ctr P) = e P := by
    simp only [σ]
    rw [extChartAt_to_inv (I := 𝓘(ℂ)) P]
  have h3 : meromorphicOrderAt (fun z : ℂ => ratioCoeff 𝒟 c₀ t η i (σ z)) (ctr P) =
      meromorphicOrderAt (ratioCoeff 𝒟 c₀ t η i) (e P) := by
    have h := meromorphicOrderAt_comp_of_deriv_ne_zero (f := ratioCoeff 𝒟 c₀ t η i) (g := σ)
      hσ hσderiv
    simpa [hσval, Function.comp_def] using h
  calc orderAt P (ratioMeroField 𝒟 c₀ t η)
      = meromorphicOrderAt (fun z : ℂ => ratioTotal 𝒟 c₀ t η ((φ P).symm z)) (ctr P) := h1
    _ = meromorphicOrderAt (fun z : ℂ => ratioCoeff 𝒟 c₀ t η i (σ z)) (ctr P) := h2
    _ = meromorphicOrderAt (ratioCoeff 𝒟 c₀ t η i) (e P) := h3

/-- Order of the quotient coefficient in terms of the holomorphic coefficient and the
canonical divisor. -/
private lemma meromorphicOrderAt_ratioCoeff_eq (𝒟 : ChartDiskCover X)
    (c₀ t : MeroField X) {ω₀ : Ω[MeroField X⁄ℂ]} (hω₀ : ω₀ ≠ 0)
    (hc₀ : c₀ • KaehlerDifferential.D ℂ (MeroField X) t = ω₀)
    (ht : Transcendental ℂ t) (η : HoloOneForm 𝒟) (i : Fin 𝒟.n) {P : X}
    (hP : P ∈ (𝒟.innerDisk i : Set X)) :
    meromorphicOrderAt (ratioCoeff 𝒟 c₀ t η i)
        (extChartAt 𝓘(ℂ) (𝒟.center i) P) =
      meromorphicOrderAt (η.coeff i) (extChartAt 𝓘(ℂ) (𝒟.center i) P) -
        (((placeAt P).ordDifferential ω₀ : ℤ) : WithTop ℤ) := by
  let z0 := extChartAt 𝓘(ℂ) (𝒟.center i) P
  have hz0 : z0 ∈ chartTarget 𝒟 i := ⟨P, hP, rfl⟩
  have hg_mer : MeromorphicAt (algDifferentialCoeff 𝒟 c₀ t i) z0 :=
    algDifferentialCoeff_meromorphicAt 𝒟 c₀ t i hz0
  have hh_mer : MeromorphicAt (η.coeff i) z0 :=
    (HoloOneForm.coeff_analytic η i hz0).meromorphicAt
  have hg_ord : meromorphicOrderAt (algDifferentialCoeff 𝒟 c₀ t i) z0 =
      (((placeAt P).ordDifferential ω₀ : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_algDifferentialCoeff_eq_ordDifferential 𝒟 c₀ t hω₀ hc₀ ht i hP
  change meromorphicOrderAt (η.coeff i * (algDifferentialCoeff 𝒟 c₀ t i)⁻¹) z0 = _
  rw [meromorphicOrderAt_mul hh_mer hg_mer.inv, meromorphicOrderAt_inv, hg_ord]
  rw [sub_eq_add_neg]

/-- Membership of the quotient in the Riemann--Roch space of the canonical divisor. -/
private lemma ratioMeroField_mem (𝒟 : ChartDiskCover X) (c₀ t : MeroField X)
    {ω₀ : Ω[MeroField X⁄ℂ]} (hω₀ : ω₀ ≠ 0)
    (hc₀ : c₀ • KaehlerDifferential.D ℂ (MeroField X) t = ω₀)
    (ht : Transcendental ℂ t) (η : HoloOneForm 𝒟) :
    ratioMeroField 𝒟 c₀ t η ∈ riemannRochSpace (canonicalDivisorOf hω₀) := by
  classical
  rw [mem_riemannRochSpace_iff]
  intro w
  obtain ⟨P, hPw⟩ := toPlace_surjective (X := X) w
  subst hPw
  let f := ratioMeroField 𝒟 c₀ t η
  let v := placeAt P
  change f = 0 ∨ -canonicalDivisorOf hω₀ v ≤ v.ord f
  by_cases hf0 : f = 0
  · exact Or.inl hf0
  · right
    let i := chartIndex 𝒟 P
    have hPi : P ∈ (𝒟.innerDisk i : Set X) := mem_chartIndex 𝒟 P
    let z0 := extChartAt 𝓘(ℂ) (𝒟.center i) P
    have hz0 : z0 ∈ chartTarget 𝒟 i := ⟨P, hPi, rfl⟩
    have hord_eq : orderAt P f =
        meromorphicOrderAt (ratioCoeff 𝒟 c₀ t η i) z0 :=
      orderAt_ratioMeroField_eq 𝒟 c₀ t η i hPi
    have hratio_eq : meromorphicOrderAt (ratioCoeff 𝒟 c₀ t η i) z0 =
        meromorphicOrderAt (η.coeff i) z0 - ((v.ordDifferential ω₀ : ℤ) : WithTop ℤ) :=
      meromorphicOrderAt_ratioCoeff_eq 𝒟 c₀ t hω₀ hc₀ ht η i hPi
    have hh_ne_top : meromorphicOrderAt (η.coeff i) z0 ≠ ⊤ := by
      intro htop
      have hratio_top : meromorphicOrderAt (ratioCoeff 𝒟 c₀ t η i) z0 = ⊤ := by
        rw [hratio_eq, htop]
        simp
      have horder_top : orderAt P f = ⊤ := by
        rw [hord_eq, hratio_top]
      exact hf0 ((orderAt_eq_top_iff_zero P f).mp horder_top)
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hh_ne_top
    have hm_nonneg : 0 ≤ m := by
      have h0 : (0 : WithTop ℤ) ≤ meromorphicOrderAt (η.coeff i) z0 :=
        (HoloOneForm.coeff_analytic η i hz0).meromorphicOrderAt_nonneg
      rw [← hm] at h0
      exact WithTop.coe_le_coe.mp (by simpa using h0)
    have hord_formula : orderAt P f = ((m - v.ordDifferential ω₀ : ℤ) : WithTop ℤ) := by
      calc orderAt P f = meromorphicOrderAt (ratioCoeff 𝒟 c₀ t η i) z0 := hord_eq
        _ = meromorphicOrderAt (η.coeff i) z0 -
              ((v.ordDifferential ω₀ : ℤ) : WithTop ℤ) := hratio_eq
        _ = ((m : ℤ) : WithTop ℤ) -
              ((v.ordDifferential ω₀ : ℤ) : WithTop ℤ) := by rw [hm]
        _ = ((m - v.ordDifferential ω₀ : ℤ) : WithTop ℤ) :=
              (WithTop.LinearOrderedAddCommGroup.coe_sub m ((placeAt P).ordDifferential ω₀)).symm
    have hordInt : orderAtInt P f = m - v.ordDifferential ω₀ := by
      have hne := orderAt_ne_top_of_ne_zero P hf0
      have hcoe := orderAtInt_coe P f hne
      have hceq : (orderAtInt P f : WithTop ℤ) =
          ((m - v.ordDifferential ω₀ : ℤ) : WithTop ℤ) := by
        rw [hcoe, hord_formula]
      exact WithTop.coe_inj.mp hceq
    have hplace_ord : v.ord f = m - v.ordDifferential ω₀ := by
      rw [← orderAtInt_eq_placeAt_ord P hf0, hordInt]
    rw [canonicalDivisorOf_apply hω₀ v, hplace_ord]
    linarith

/-- **Algebraic upper bound for holomorphic 1-forms on a fixed chart-disk cover.** -/
theorem HoloOneForm.finrank_le_genus (𝒟 : ChartDiskCover X) :
    Module.finrank ℂ (HoloOneForm 𝒟) ≤ AlgebraicCurve.genus ℂ (MeroField X) := by
  classical
  obtain ⟨t, ht, _⟩ :=
    AlgebraicCurve.IsFunctionField.exists_transcendental (K := ℂ) (F := MeroField X)
  obtain ⟨ω₀, hω₀⟩ := exists_ne (0 : Ω[MeroField X⁄ℂ])
  let K := canonicalDivisorOf hω₀
  have hDt_ne : KaehlerDifferential.D ℂ (MeroField X) t ≠ 0 :=
    AlgebraicCurve.D_ne_zero_of_transcendental (K := ℂ) (F := MeroField X)
      (AlgebraicCurve.IsFunctionField.exists_transcendental (K := ℂ) (F := MeroField X)) ht
  obtain ⟨c₀, hc₀⟩ :=
    AlgebraicCurve.RegularDifferentialsFinrank.exists_smul_eq
      (K := ℂ) (F := MeroField X)
      (ω₀ := KaehlerDifferential.D ℂ (MeroField X) t) hDt_ne ω₀
  let Φ : HoloOneForm 𝒟 →ₗ[ℂ] riemannRochSpace K :=
    { toFun := fun η => ⟨ratioMeroField 𝒟 c₀ t η,
        ratioMeroField_mem 𝒟 c₀ t hω₀ hc₀ ht η⟩
      map_add' := fun η ξ => Subtype.ext (ratioMeroField_add 𝒟 c₀ t η ξ)
      map_smul' := fun c η => Subtype.ext (ratioMeroField_smul 𝒟 c₀ t c η) }
  have hker : ∀ η : HoloOneForm 𝒟, Φ η = 0 → η = 0 := by
    intro η hη
    have hf0 : ratioMeroField 𝒟 c₀ t η = 0 := by
      have hval := congrArg Subtype.val hη
      simpa [Φ] using hval
    apply HoloOneForm.ext
    intro i
    funext z
    by_cases hz : z ∈ chartTarget 𝒟 i
    · let P := (extChartAt 𝓘(ℂ) (𝒟.center i)).symm z
      have hP : P ∈ (𝒟.innerDisk i : Set X) :=
        extChartAt_symm_mem_innerDisk_of_mem_chartTarget i hz
      have hz_eq : extChartAt 𝓘(ℂ) (𝒟.center i) P = z :=
        (extChartAt 𝓘(ℂ) (𝒟.center i)).right_inv (chartTarget_subset_target i hz)
      have htop_order : orderAt P (ratioMeroField 𝒟 c₀ t η) = ⊤ := by
        rw [hf0, orderAt_zero]
      have hord_eq := orderAt_ratioMeroField_eq 𝒟 c₀ t η i hP
      have hratio_eq := meromorphicOrderAt_ratioCoeff_eq 𝒟 c₀ t hω₀ hc₀ ht η i hP
      have htop_ratio : meromorphicOrderAt (ratioCoeff 𝒟 c₀ t η i)
          (extChartAt 𝓘(ℂ) (𝒟.center i) P) = ⊤ := by
        rw [← hord_eq, htop_order]
      have htop_h : meromorphicOrderAt (η.coeff i)
          (extChartAt 𝓘(ℂ) (𝒟.center i) P) = ⊤ := by
        rw [hratio_eq] at htop_ratio
        by_contra hne
        obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
        rw [← hm] at htop_ratio
        rw [(WithTop.LinearOrderedAddCommGroup.coe_sub m ((placeAt P).ordDifferential ω₀)).symm] at htop_ratio
        simp at htop_ratio
      have hzero_ev : ∀ᶠ w in 𝓝[≠] (extChartAt 𝓘(ℂ) (𝒟.center i) P),
          η.coeff i w = 0 :=
        meromorphicOrderAt_eq_top_iff.mp htop_h
      have hval : η.coeff i (extChartAt 𝓘(ℂ) (𝒟.center i) P) = 0 := by
        have hcont : Tendsto (η.coeff i) (𝓝 (extChartAt 𝓘(ℂ) (𝒟.center i) P))
            (𝓝 (η.coeff i (extChartAt 𝓘(ℂ) (𝒟.center i) P))) :=
          (HoloOneForm.coeff_analytic η i (⟨P, hP, rfl⟩ : extChartAt 𝓘(ℂ) (𝒟.center i) P ∈ chartTarget 𝒟 i)).continuousAt.tendsto
        have htend : Tendsto (η.coeff i) (𝓝[≠] (extChartAt 𝓘(ℂ) (𝒟.center i) P))
            (𝓝 0) :=
          tendsto_const_nhds.congr' (hzero_ev.mono fun w hw => hw.symm)
        exact tendsto_nhds_unique (hcont.mono_left nhdsWithin_le_nhds) htend
      rw [← hz_eq]
      exact hval
    · exact HoloOneForm.coeff_eq_zero_of_not_mem η i hz
  have hinj : Function.Injective Φ := by
    intro η ξ h
    have hsub : Φ (η - ξ) = 0 := by rw [map_sub, h, sub_self]
    have h0 : η - ξ = 0 := hker (η - ξ) hsub
    exact sub_eq_zero.mp h0
  haveI : Nonempty (Place ℂ (MeroField X)) :=
    ⟨placeAt (Classical.arbitrary X)⟩
  have hpair : FunctionFieldRiemannRoch ℂ (MeroField X) ∧
      ConstantsAreBase ℂ (MeroField X) :=
    riemannRoch_and_constantsAreBase (K := ℂ) (F := MeroField X)
  haveI hL0 : FiniteDimensional ℂ (LSpace (0 : Divisor ℂ (MeroField X))) := by
    have h : LSpace (0 : Divisor ℂ (MeroField X)) =
        LinearMap.range (Algebra.linearMap ℂ (MeroField X)) := hpair.2
    rw [h]
    infer_instance
  haveI hfinK : FiniteDimensional ℂ (riemannRochSpace K) :=
    AlgebraicCurve.finiteDimensional_lSpace (K := ℂ) (F := MeroField X) K
  have hle := LinearMap.finrank_le_finrank_of_injective (f := Φ) hinj
  have hell : ell K = AlgebraicCurve.genus ℂ (MeroField X) :=
    AlgebraicCurve.RegularDifferentialsFinrank.ell_canonical_eq_genus
      (K := ℂ) (F := MeroField X) hpair.1 hpair.2 hω₀
  calc Module.finrank ℂ (HoloOneForm 𝒟)
      ≤ Module.finrank ℂ (riemannRochSpace K) := hle
    _ = ell K := rfl
    _ = AlgebraicCurve.genus ℂ (MeroField X) := hell

/-- The algebraic upper bound, without the namespace qualification on `HoloOneForm`. -/
theorem HoloOneForm_finrank_le_genus (𝒟 : ChartDiskCover X) :
    Module.finrank ℂ (HoloOneForm 𝒟) ≤ AlgebraicCurve.genus ℂ (MeroField X) :=
  HoloOneForm.finrank_le_genus 𝒟

/-- The genus-zero case: a genus-zero curve has no nonzero holomorphic `1`-forms. -/
theorem HoloOneForm.finrank_eq_zero_of_genus_eq_zero (𝒟 : ChartDiskCover X)
    (hg : AlgebraicCurve.genus ℂ (MeroField X) = 0) :
    Module.finrank ℂ (HoloOneForm 𝒟) = 0 := by
  have h := HoloOneForm.finrank_le_genus 𝒟
  rw [hg] at h
  exact Nat.le_zero.mp h

end AlgebraicBound

end RiemannSurface

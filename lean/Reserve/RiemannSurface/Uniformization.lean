/-
# Uniformization of compact Riemann surfaces: the genus-zero case

This module begins Part 1 of the Uniformization Theorem for compact connected Riemann
surfaces.

* Given a compact connected simply connected Riemann surface `X`, every holomorphic `1`-form
  `ω` has a global holomorphic primitive `F : X → ℂ`, obtained by gluing local chart
  primitives along a chart-disk cover with `LocallyConstantAddCocycle.exists_splitting`.
* Since `X` is compact and connected, `F` is constant, hence `ω = 0`.
* The unconditional analytic Serre duality identifies `finrank ℂ (HoloOneForm 𝒟)` with the
  algebraic genus, so `genus ℂ (MeroField X) = 0`.

The second part (the degree-one map `X → OnePoint ℂ`) is developed in the final section.
-/

import FLTForHuman.RiemannSurface.HoloOneForm
import FLTForHuman.RiemannSurface.AnalyticSerreDuality
import FLTForHuman.RiemannSurface.AnalyticRR
import FLTForHuman.RiemannSurface.MeroFieldBridge
import FLTForHuman.RiemannSurface.CechMontel
import Reserve.RiemannSurface.LocallyConstantCech
import Reserve.RiemannSurface.DegreeOneHolo
import FLTForHuman.RiemannSurface.Weierstrass
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Topology.LocallyConstant.Basic

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open scoped Topology Manifold ContDiff
open Filter Complex Metric Real Set TopologicalSpace
open RiemannSurface.Sheaf
open RiemannSurface.MeroField
open RiemannSurface.AnalyticOD
open AlgebraicCurve

noncomputable section

namespace RiemannSurface

/-! ## Locally constant functions are holomorphic -/

/-- A locally constant function from a complex manifold to `ℂ` is holomorphic. -/
lemma isLocallyConstant_mdifferentiable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {f : X → ℂ} (hf : IsLocallyConstant f) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  intro x
  have hconst : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun _ : X => f x) x := mdifferentiableAt_const
  have hL : f =ᶠ[𝓝 x] (fun _ : X => f x) := hf.eventually_eq x
  exact hconst.congr_of_eventuallyEq hL


/-! ## Holomorphic `1`-forms on simply connected compact surfaces -/

/-- On a compact connected simply connected Riemann surface, every holomorphic `1`-form on a
chart-disk cover vanishes. -/
theorem holoOneForm_eq_zero_of_simplyConnected
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [SimplyConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (𝒟 : ChartDiskCover X) (η : HoloOneForm 𝒟) : η = 0 := by
  classical
  haveI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  haveI : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let U : Fin 𝒟.n → Set X := fun i => (𝒟.innerDisk i : Set X)
  have hUopen : ∀ i, IsOpen (U i) := fun i => (𝒟.innerDisk i).isOpen
  have hUcover : (⋃ i, U i) = Set.univ := by
    have h := congrArg (fun V : Opens X => (V : Set X)) 𝒟.inner_covers
    simpa [U, Opens.coe_iSup] using h
  let e : Fin 𝒟.n → PartialEquiv X ℂ := fun i => extChartAt 𝓘(ℂ) (𝒟.center i)
  let c : Fin 𝒟.n → ℂ := fun i => e i (𝒟.center i)
  have hcoeff_diff : ∀ i, DifferentiableOn ℂ (HoloOneForm.coeff η i)
      (Metric.ball (c i) (𝒟.innerRadius i)) := by
    intro i z hz
    have hzT : z ∈ chartTarget 𝒟 i := (mem_chartTarget_iff 𝒟 i).mpr hz
    exact (HoloOneForm.coeff_analytic η i hzT).differentiableAt.differentiableWithinAt
  have hprim_exists : ∀ i, ∃ G : ℂ → ℂ,
      ∀ z ∈ Metric.ball (c i) (𝒟.innerRadius i),
        HasDerivAt G (HoloOneForm.coeff η i z) z :=
    fun i => (hcoeff_diff i).isExactOn_ball
  choose G hG using hprim_exists
  let Fi : ∀ i, ↥(𝒟.innerDisk i) → ℂ :=
    fun i P => G i (e i P.1)
  have hFi_md : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Fi i) := by
    intro i
    have hExt : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ)
        (fun P : X => G i (e i P)) (𝒟.innerDisk i : Set X) := by
      intro P hP
      have hxsrc : P ∈ (e i).source := 𝒟.inner_subset_chart_source i hP
      have hxsrc' : P ∈ (chartAt ℂ (𝒟.center i)).source := by
        have h := hxsrc
        rw [show e i = extChartAt 𝓘(ℂ) (𝒟.center i) from rfl,
          extChartAt_eq_chartAt_toPartialEquiv'] at h
        exact h
      have h_ei : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e i) P :=
        mdifferentiableAt_extChartAt (I := 𝓘(ℂ)) hxsrc'
      have hPball : e i P ∈ Metric.ball (c i) (𝒟.innerRadius i) :=
        (𝒟.mem_innerDisk_iff.mp hP).2
      have hG_at : DifferentiableAt ℂ (G i) (e i P) :=
        (hG i (e i P) hPball).differentiableAt
      have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G i ∘ e i) P :=
        hG_at.comp_mdifferentiableAt h_ei
      simpa [Function.comp_def] using hcomp.mdifferentiableWithinAt
    have h := (mdifferentiableOn_iff_subtype (𝒟.innerDisk i)
      (fun P : X => G i (e i P))).mp hExt
    exact h
  let H : Fin 𝒟.n → X → ℂ := fun i => extendByZero (𝒟.innerDisk i) (Fi i)
  have hH_mdAt : ∀ i {P : X}, P ∈ U i → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (H i) P :=
    fun i P hP => mdifferentiableAt_extendByZero (𝒟.innerDisk i) (hFi_md i) hP
  let coc : LocallyConstantAddCocycle U ℂ :=
    { c := fun i j x => H j x - H i x
      isLocallyConstant := by
        intro i j
        rw [IsLocallyConstant.iff_eventually_eq]
        intro x
        let P : X := x.1
        have hxi : P ∈ U i := x.2.1
        have hxj : P ∈ U j := x.2.2
        let ei := e i
        let ej := e j
        let z0 : ℂ := ei P
        have hz0_ov : z0 ∈ chartOverlap 𝒟 i j := by
          refine ⟨⟨P, hxi, rfl⟩, ?_⟩
          have hleft : ei.symm (ei P) = P :=
            ei.left_inv (𝒟.inner_subset_chart_source i hxi)
          rw [hleft]
          exact hxj
        have hopen_ov : IsOpen (chartOverlap 𝒟 i j) := by
          rw [isOpen_iff_mem_nhds]
          intro z hz
          exact eventually_mem_chartOverlap hz
        let φ : ℂ → ℂ := fun z => G j (chartTransition 𝒟 i j z) - G i z
        have hφ_deriv0 : ∀ z ∈ chartOverlap 𝒟 i j, HasDerivAt φ 0 z := by
          intro z hz
          have hzTi : z ∈ chartTarget 𝒟 i := hz.1
          have hzTj : chartTransition 𝒟 i j z ∈ chartTarget 𝒟 j :=
            chartTransition_mem_chartTarget i j hz
          have hi : z ∈ Metric.ball (c i) (𝒟.innerRadius i) :=
            (mem_chartTarget_iff 𝒟 i).mp hzTi
          have hj : chartTransition 𝒟 i j z ∈ Metric.ball (c j) (𝒟.innerRadius j) :=
            (mem_chartTarget_iff 𝒟 j).mp hzTj
          have hτ : HasDerivAt (chartTransition 𝒟 i j)
              (deriv (chartTransition 𝒟 i j) z) z :=
            (analyticAt_chartTransition i j hz).differentiableAt.hasDerivAt
          have h1 : HasDerivAt (fun z => G j (chartTransition 𝒟 i j z))
              (HoloOneForm.coeff η j (chartTransition 𝒟 i j z) *
                deriv (chartTransition 𝒟 i j) z) z :=
            HasDerivAt.comp (h := chartTransition 𝒟 i j) (x := z) (hG j _ hj) hτ
          have h2 : HasDerivAt (fun z => G i z) (HoloOneForm.coeff η i z) z :=
            hG i z hi
          have hsub := h1.sub h2
          have hzero : HoloOneForm.coeff η j (chartTransition 𝒟 i j z) *
              deriv (chartTransition 𝒟 i j) z - HoloOneForm.coeff η i z = 0 := by
            rw [HoloOneForm.coeff_transition η hz, sub_self]
          rwa [hzero] at hsub
        obtain ⟨R, hRpos, hRball⟩ := Metric.isOpen_iff.mp hopen_ov z0 hz0_ov
        have hφ_diff_ball : DifferentiableOn ℂ φ (Metric.ball z0 R) := by
          intro z hz
          exact (hφ_deriv0 z (hRball hz)).differentiableAt.differentiableWithinAt
        have hφ_deriv_zero_ball : Set.EqOn (deriv φ) 0 (Metric.ball z0 R) := by
          intro z hz
          exact (hφ_deriv0 z (hRball hz)).deriv
        have hφ_const : ∀ z ∈ Metric.ball z0 R, φ z = φ z0 := by
          intro z hz
          exact Metric.isOpen_ball.is_const_of_deriv_eq_zero Metric.isPreconnected_ball
            hφ_diff_ball hφ_deriv_zero_ball hz (Metric.mem_ball_self hRpos)
        have hcont_ei : ContinuousAt (fun y : ↥(U i ∩ U j) => ei y.1) x := by
          have h1 : ContinuousAt (fun y : ↥(U i ∩ U j) => y.1) x :=
            continuous_subtype_val.continuousAt
          have hxsrc : P ∈ ei.source := 𝒟.inner_subset_chart_source i hxi
          exact (continuousAt_extChartAt' (I := 𝓘(ℂ)) hxsrc).comp h1
        filter_upwards [hcont_ei.preimage_mem_nhds
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hRpos))] with y hy
        have hyi : y.1 ∈ U i := y.2.1
        have hyj : y.1 ∈ U j := y.2.2
        have hyi_src : y.1 ∈ ei.source := 𝒟.inner_subset_chart_source i hyi
        have hHi_y : H i y.1 = Fi i ⟨y.1, hyi⟩ := by
          unfold H extendByZero
          change (if hy : y.1 ∈ U i then Fi i ⟨y.1, hy⟩ else 0) = Fi i ⟨y.1, hyi⟩
          rw [dif_pos hyi]
        have hHj_y : H j y.1 = Fi j ⟨y.1, hyj⟩ := by
          unfold H extendByZero
          change (if hy : y.1 ∈ U j then Fi j ⟨y.1, hy⟩ else 0) = Fi j ⟨y.1, hyj⟩
          rw [dif_pos hyj]
        have hHi_x : H i x.1 = Fi i ⟨x.1, hxi⟩ := by
          unfold H extendByZero
          change (if hy : x.1 ∈ U i then Fi i ⟨x.1, hy⟩ else 0) = Fi i ⟨x.1, hxi⟩
          rw [dif_pos hxi]
        have hHj_x : H j x.1 = Fi j ⟨x.1, hxj⟩ := by
          unfold H extendByZero
          change (if hy : x.1 ∈ U j then Fi j ⟨x.1, hy⟩ else 0) = Fi j ⟨x.1, hxj⟩
          rw [dif_pos hxj]
        have hτ_y : chartTransition 𝒟 i j (ei y.1) = ej y.1 := by
          unfold chartTransition
          rw [ei.left_inv hyi_src]
        have hφ_y : φ (ei y.1) = H j y.1 - H i y.1 := by
          change G j (chartTransition 𝒟 i j (ei y.1)) - G i (ei y.1) = H j y.1 - H i y.1
          rw [hτ_y, hHj_y, hHi_y]
        have hτ_x : chartTransition 𝒟 i j (ei P) = ej P := by
          unfold chartTransition
          rw [ei.left_inv (𝒟.inner_subset_chart_source i hxi)]
        have hφ_x : φ z0 = H j x.1 - H i x.1 := by
          change G j (chartTransition 𝒟 i j (ei P)) - G i (ei P) = H j x.1 - H i x.1
          rw [hτ_x, hHj_x, hHi_x]
        have hφ_val := hφ_const (ei y.1) hy
        change H j y.1 - H i y.1 = H j x.1 - H i x.1
        rw [← hφ_y, hφ_val, hφ_x]
      cocycle := by
        intro i j k x hi hj hk
        change (H j x - H i x) + (H k x - H j x) = H k x - H i x
        ring }
  obtain ⟨a, ha_lc, ha_split⟩ := LocallyConstantAddCocycle.exists_splitting
    (Ω := X) (U := U) hUopen hUcover coc
  have hA_md : ∀ i : Fin 𝒟.n,
      letI : ChartedSpace ℂ ↥(U i) :=
        TopologicalSpace.Opens.instChartedSpace (H := ℂ) (𝒟.innerDisk i)
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (a i) := by
    intro i
    letI : ChartedSpace ℂ ↥(U i) :=
      TopologicalSpace.Opens.instChartedSpace (H := ℂ) (𝒟.innerDisk i)
    exact isLocallyConstant_mdifferentiable (f := a i)
      (show IsLocallyConstant (a i) from ha_lc i)
  let s : ∀ i, Holo (X := X) (𝒟.innerDisk i) :=
    fun i => ⟨fun P => Fi i P - a i P, (hFi_md i).sub (hA_md i)⟩
  have hcompat : ∀ i j,
      holoRes (X := X) (inf_le_left : 𝒟.innerDisk i ⊓ 𝒟.innerDisk j ≤ 𝒟.innerDisk i) (s i) =
      holoRes (X := X) (inf_le_right : 𝒟.innerDisk i ⊓ 𝒟.innerDisk j ≤ 𝒟.innerDisk j) (s j) := by
    intro i j
    apply Subtype.ext
    funext x
    have hxi : x.1 ∈ (𝒟.innerDisk i : Set X) := x.2.1
    have hxj : x.1 ∈ (𝒟.innerDisk j : Set X) := x.2.2
    change Fi i ⟨x.1, hxi⟩ - a i ⟨x.1, hxi⟩ =
      Fi j ⟨x.1, hxj⟩ - a j ⟨x.1, hxj⟩
    have hHj : H j x.1 = Fi j ⟨x.1, hxj⟩ := by
      unfold H extendByZero
      change (if hy : x.1 ∈ U j then Fi j ⟨x.1, hy⟩ else 0) = Fi j ⟨x.1, hxj⟩
      rw [dif_pos hxj]
    have hHi : H i x.1 = Fi i ⟨x.1, hxi⟩ := by
      unfold H extendByZero
      change (if hy : x.1 ∈ U i then Fi i ⟨x.1, hy⟩ else 0) = Fi i ⟨x.1, hxi⟩
      rw [dif_pos hxi]
    have hrel := ha_split i j x.1 hxi hxj
    change H j x.1 - H i x.1 = -a i ⟨x.1, hxi⟩ + a j ⟨x.1, hxj⟩ at hrel
    rw [hHj, hHi] at hrel
    have hdiff : (Fi i ⟨x.1, hxi⟩ - a i ⟨x.1, hxi⟩) -
        (Fi j ⟨x.1, hxj⟩ - a j ⟨x.1, hxj⟩) = 0 := by
      linear_combination -hrel
    exact sub_eq_zero.mp hdiff
  obtain ⟨t, ht⟩ := holo_glue (X := X) (fun i => 𝒟.innerDisk i) 𝒟.inner_covers s hcompat
  let F : X → ℂ := fun x => t.1 ⟨x, trivial⟩
  let x0 : X := Classical.arbitrary X
  let cst : ℂ := F x0
  have hF_const : ∀ x, F x = cst := by
    intro x
    have h := RiemannSurface.CechMontel.holo_eq_const_of_compactSpace t x0 x
    simpa [F, cst] using h.symm
  have hF_on_disk : ∀ i (P : ↥(𝒟.innerDisk i)),
      F P.1 = Fi i P - a i P := by
    intro i P
    have hh := congrFun (congrArg
      (fun f : Holo (X := X) (𝒟.innerDisk i) => (f : ↥(𝒟.innerDisk i) → ℂ))
      (ht i)) P
    simpa [F, holoRes, s] using hh
  have hcoeff_zero : ∀ i (z : ℂ), z ∈ chartTarget 𝒟 i → HoloOneForm.coeff η i z = 0 := by
    intro i z hz
    let P : X := (e i).symm z
    have hPmem : P ∈ U i :=
      extChartAt_symm_mem_innerDisk_of_mem_chartTarget i hz
    have hzball : z ∈ Metric.ball (c i) (𝒟.innerRadius i) :=
      (mem_chartTarget_iff 𝒟 i).mp hz
    have hleft : e i P = z := (e i).right_inv (chartTarget_subset_target i hz)
    have hG_deriv_zero : deriv (G i) z = 0 := by
      have hEventConstG : (G i) =ᶠ[𝓝 z] (fun _ : ℂ => G i z) := by
        obtain ⟨W, hWopen_sub, hPW, hWconst⟩ :=
          (IsLocallyConstant.iff_exists_open (a i)).mp
            (show IsLocallyConstant (a i) from ha_lc i) ⟨P, hPmem⟩
        rcases isOpen_induced_iff.mp hWopen_sub with ⟨O, hOopen, hOeq⟩
        let T : Set X := O ∩ U i
        have hTopen : IsOpen T := hOopen.inter (hUopen i)
        have hPT : P ∈ T := by
          refine ⟨?_, hPmem⟩
          have hmem : (⟨P, hPmem⟩ : ↥(U i)) ∈ Subtype.val ⁻¹' O := by
            rw [hOeq]
            exact hPW
          exact hmem
        have hTsub : T ⊆ (chartAt ℂ (𝒟.center i)).source := by
          intro Q hQ
          have hQsrc : Q ∈ (e i).source := 𝒟.inner_subset_chart_source i hQ.2
          have hEq : e i = (chartAt ℂ (𝒟.center i)).toPartialEquiv :=
            extChartAt_eq_chartAt_toPartialEquiv' (𝒟.center i)
          rwa [hEq] at hQsrc
        have hImgOpen : IsOpen ((chartAt ℂ (𝒟.center i)) '' T) :=
          (chartAt ℂ (𝒟.center i)).isOpen_image_of_subset_source hTopen hTsub
        have hzImg : z ∈ (chartAt ℂ (𝒟.center i)) '' T := by
          refine ⟨P, hPT, ?_⟩
          have hEq : e i P = (chartAt ℂ (𝒟.center i)) P := by
            simp [e, extChartAt_eq_chartAt_toPartialEquiv']
          rw [← hEq, hleft]
        filter_upwards [hImgOpen.mem_nhds hzImg] with w hw
        rcases hw with ⟨Q, hQT, rfl⟩
        have hQmem : Q ∈ U i := hQT.2
        have hQsub : (⟨Q, hQmem⟩ : ↥(U i)) ∈ W := by
          have hQO : Q ∈ O := hQT.1
          have hmem : (⟨Q, hQmem⟩ : ↥(U i)) ∈ Subtype.val ⁻¹' O := hQO
          rw [hOeq] at hmem
          exact hmem
        have hQeq : (chartAt ℂ (𝒟.center i)) Q = e i Q := by
          simp [e, extChartAt_eq_chartAt_toPartialEquiv']
        have hFQ : F Q = Fi i ⟨Q, hQmem⟩ - a i ⟨Q, hQmem⟩ :=
          hF_on_disk i ⟨Q, hQmem⟩
        have hFP : F P = Fi i ⟨P, hPmem⟩ - a i ⟨P, hPmem⟩ :=
          hF_on_disk i ⟨P, hPmem⟩
        have ha_eq : a i ⟨Q, hQmem⟩ = a i ⟨P, hPmem⟩ := hWconst _ hQsub
        have hFconstQ := hF_const Q
        have hFPconst := hF_const P
        have hGQ : G i ((chartAt ℂ (𝒟.center i)) Q) = G i z := by
          calc G i ((chartAt ℂ (𝒟.center i)) Q)
              = G i (e i Q) := by rw [hQeq]
            _ = Fi i ⟨Q, hQmem⟩ := rfl
            _ = F Q + a i ⟨Q, hQmem⟩ := by rw [hFQ]; ring
            _ = cst + a i ⟨P, hPmem⟩ := by rw [hFconstQ, ha_eq]
            _ = F P + a i ⟨P, hPmem⟩ := by rw [hFPconst]
            _ = Fi i ⟨P, hPmem⟩ := by rw [hFP]; ring
            _ = G i (e i P) := rfl
            _ = G i z := by rw [hleft]
        simpa [hQeq] using hGQ
      rw [hEventConstG.deriv_eq, deriv_const]
    have hderiv_coeff : deriv (G i) z = HoloOneForm.coeff η i z :=
      (hG i z hzball).deriv
    rw [← hderiv_coeff, hG_deriv_zero]
  apply HoloOneForm.ext
  intro i
  funext z
  by_cases hz : z ∈ chartTarget 𝒟 i
  · exact hcoeff_zero i z hz
  · exact HoloOneForm.coeff_eq_zero_of_not_mem η i hz

/-- **Genus zero for compact simply connected Riemann surfaces.** -/
theorem genus_eq_zero_of_simplyConnected
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [SimplyConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] :
    AlgebraicCurve.genus ℂ (MeroField X) = 0 := by
  classical
  obtain ⟨𝒟⟩ := exists_chartDiskCover (X := X)
  haveI : Subsingleton (HoloOneForm 𝒟) :=
    ⟨fun a b => by
      rw [holoOneForm_eq_zero_of_simplyConnected 𝒟 a,
        holoOneForm_eq_zero_of_simplyConnected 𝒟 b]⟩
  have hfin0 : Module.finrank ℂ (HoloOneForm 𝒟) = 0 :=
    Module.finrank_zero_of_subsingleton
  have heq := RiemannSurface.AnalyticSerreDuality.finrank_holoOneForm_eq_genus (X := X) 𝒟
  rw [hfin0] at heq
  exact heq.symm


/-! ## A meromorphic function with one simple pole in genus zero -/

/-- In genus zero, `L(P)` has dimension two. -/
lemma ell_mapDivisor_pointDivisor_eq_two
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (P : X)
    (hg : AlgebraicCurve.genus ℂ (MeroField X) = 0) :
    ell (Finsupp.single (placeAt P) (1 : ℤ)) = 2 := by
  classical
  obtain ⟨heta, heta_ne⟩ := exists_ne (0 : Ω[MeroField X⁄ℂ])
  have hpair : FunctionFieldRiemannRoch ℂ (MeroField X) ∧
      ConstantsAreBase ℂ (MeroField X) :=
    riemannRoch_and_constantsAreBase (K := ℂ) (F := MeroField X)
  have hdegK : Divisor.degree (canonicalDivisorOf heta_ne) =
      2 * (AlgebraicCurve.genus ℂ (MeroField X) : ℤ) - 2 :=
    degree_canonicalDivisor_eq_of_riemannRoch hpair.1 hpair.2 heta_ne
  have hmap : mapDivisor (pointDivisor P) =
      Finsupp.single (placeAt P) (1 : ℤ) := mapDivisor_pointDivisor P
  have hdegD : Divisor.degree (mapDivisor (pointDivisor P)) = 1 := by
    rw [hmap]
    rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed (placeAt P)]
    simp
  have hneg : Divisor.degree (canonicalDivisorOf heta_ne -
      mapDivisor (pointDivisor P)) < 0 := by
    rw [map_sub, hdegK, hdegD, hg]
    norm_num
  have hellK : ell (canonicalDivisorOf heta_ne - mapDivisor (pointDivisor P)) = 0 :=
    ell_eq_zero_of_degree_neg hneg
  have hRR := RiemannSurface.MeroField.riemannRoch_mapDivisor (X := X)
    (pointDivisor P) (eta := heta) heta_ne
  rw [hellK, hdegD, hg] at hRR
  -- `hRR : (ell (L(P)) : ℤ) - 0 = 1 + 1 - 0`
  rw [hmap] at hRR
  have hnat : (ell (Finsupp.single (placeAt P) (1 : ℤ)) : ℤ) = (2 : ℤ) := by
    norm_num at hRR
    exact hRR
  exact_mod_cast hnat

/-- In genus zero, every point is a pole of exact order one for some global meromorphic
function with no other poles. -/
lemma isAnalyticPoleOrder_one_of_genus_eq_zero
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (P : X)
    (hg : AlgebraicCurve.genus ℂ (MeroField X) = 0) :
    IsAnalyticPoleOrder P 1 := by
  classical
  rw [← RiemannSurface.MeroField.mem_analyticWeierstrassSemigroup_iff P 1]
  change (1 : ℕ) ∈ RiemannSurface.Weierstrass.weierstrassSemigroup (MeroField X) (placeAt P)
  rw [RiemannSurface.Weierstrass.mem_weierstrassSemigroup_iff_ell_step (F := MeroField X)
    1 (le_refl 1) (placeAt P)]
  have h1 : (1 : ℕ) • RiemannSurface.SixTerm.pointDivisor (placeAt P) =
      Finsupp.single (placeAt P) (1 : ℤ) := by
    simp [RiemannSurface.SixTerm.pointDivisor]
  have h0 : ((1 - 1 : ℕ) • RiemannSurface.SixTerm.pointDivisor (placeAt P)) = 0 := by
    simp
  rw [h1, h0]
  have hell1 : ell (Finsupp.single (placeAt P) (1 : ℤ)) = 2 :=
    ell_mapDivisor_pointDivisor_eq_two P hg
  have hell0 : ell (0 : Divisor ℂ (MeroField X)) = 1 :=
    RiemannSurface.Weierstrass.ell_zero_eq_one_of_functionField
  rw [hell1, hell0]
  norm_num


/-! ### Remaining Part 1 gap (clearly marked)

The results above establish, for a compact connected simply connected Riemann surface `X`:

* `genus ℂ (MeroField X) = 0`;
* `ell (pointDivisor P) = 2` at every `P : X`;
* `IsAnalyticPoleOrder P 1`: there is a global meromorphic function with a single simple
  pole at `P` and no other poles.

The final assembly `X ≃ₜ OnePoint ℂ` still requires endowing `OnePoint ℂ` with its standard
complex-manifold atlas (two charts, identity near finite points and inversion near `∞`), then
packaging the above meromorphic function as a proper holomorphic map `X → OnePoint ℂ`,
verifying its unique preimage of `∞` and nonzero derivative there, and applying
`biholomorph_of_isProperMap_of_unique_preimage`.  Mathlib currently has no complex manifold
structure on `OnePoint ℂ`, so this prerequisite is left as the marked later-part gap.
-/

end RiemannSurface

/-
The forward Abel chain, level two: the local lift of the Abel–Jacobi map along an integral map of
function fields.

For an integral `ψ : F →ₐ[ℂ] F'` and a family of regular differentials on `F`, the Abel–Jacobi
vector of `w.restrictAlong ψ` is, on a ball in the chart at a place `W` of `F'`, the value at `W`
plus a vector of primitives of the pulled-back forms, up to a period.  This is the second local
row of the correspondence chain: it compares the Abel–Jacobi maps of two curves through the
places of the correspondence, and it is what the fibre-sum argument feeds on.

Reused, not re-proved: `exists_ball_abelJacobiVec_sub_sub_mem_pathPeriodLattice` (`AbelJacobi/
FibreSumConstancy.lean`), the chart-reading prelude `FibreSumProof.chartRead_center`,
`FibreSumProof.enat_map_eq_coe`, `FibreSumProof.analyticOrderAt_chartRead_sub`
(`AbelJacobi/ChartReading.lean`), `Place.continuous_restrictAlong`,
`ContinuousRestrictProof.evalAt_restrictAlong` (`Place/RestrictAlongContinuity.lean`),
`Place.analyticAt_evalAt_extChartAt_symm_of_mem` (`Place/ChartAnalytic.lean`),
`Place.readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv` (`Place/ReadDifferential.lean`),
`Place.mem_restrictAlong_iff`, `Place.ord_restrictAlong` (`Defs/RestrictAlongAPI.lean`,
`Defs/Correspondence.lean`), `Place.mem_of_ord_nonneg` (`Defs/PushPull.lean`),
`Place.evalAt_eq_zero_of_ord_pos`, `Place.ne_zero_of_ord_eq_one`,
`Place.isRational_of_isCurveOver` (`Place/OrdCalculus.lean`), `Place.mem_restrictAlong_iff`,
`PrimitiveAlongProof.ChartCompatible`, `PrimitiveAlongProof.differentialCoeff_mem`
(`AbelJacobi/PrimitiveAlong.lean`), `dCoordGenerates_of_isCurveOver`
(`Canonical/DCoordGenerates.lean`), `essFiniteType_of_transcendental_of_finiteDimensional`
(`IsCurveOver/EssFiniteType.lean`).

The statements are transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof body is the port's.

FLT provenance, pinned `aa2d8b3`:
https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AlgebraicCurve_exists_ball_abelJacobiVec_restrictAlong_sub_sub_mem_pathPeriodLattice.lean
https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_AlgebraicCurve_exists_ball_abelJacobiVec_restrictAlong_sub_sub_mem_pathPeriodLattice.lean

spec-pin: Theorems/Thm_AlgebraicCurve_exists_ball_abelJacobiVec_restrictAlong_sub_sub_mem_pathPeriodLattice.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_exists_ball_abelJacobiVec_restrictAlong_sub_sub_mem_pathPeriodLattice.lean
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.FibreSumConstancy
public import FLTForHuman.AlgebraicCurve.AbelJacobi.PrimitiveAlong
public import FLTForHuman.AlgebraicCurve.Canonical.DCoordGenerates
public import FLTForHuman.AlgebraicCurve.Defs.RestrictAlongAPI
public import FLTForHuman.AlgebraicCurve.Differential.PushPull
public import FLTForHuman.AlgebraicCurve.IsCurveOver.EssFiniteType
public import FLTForHuman.AlgebraicCurve.Place.OrdCalculus
public import FLTForHuman.AlgebraicCurve.Place.ReadDifferential
public import FLTForHuman.AlgebraicCurve.Place.RestrictAlongContinuity
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicCurve Filter Metric Set KaehlerDifferential
open scoped Manifold ContDiff Topology

namespace AlgebraicCurve

namespace CorrespondenceBallProof

section Chart

variable {F : Type*} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

theorem chartRead_dCoordFn (hF : PrimitiveAlongProof.ChartCompatible F) (v : Place ℂ F) :
    AnalyticAt ℂ (v.chartRead v.dCoordFn) (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      v.chartRead v.dCoordFn (extChartAt 𝓘(ℂ, ℂ) v v) = 0 ∧
      deriv (v.chartRead v.dCoordFn) (extChartAt 𝓘(ℂ, ℂ) v v) ≠ 0 := by
  have hmem : v.dCoordFn ∈ v.toValuationSubring :=
    Place.mem_of_ord_nonneg v (Place.ne_zero_of_ord_eq_one v v.ord_dCoordFn)
      (by rw [Place.ord_dCoordFn]; norm_num)
  have hA : AnalyticAt ℂ (v.chartRead v.dCoordFn) (extChartAt 𝓘(ℂ, ℂ) v v) :=
    Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF v hmem
  have hval : v.chartRead v.dCoordFn (extChartAt 𝓘(ℂ, ℂ) v v) = 0 := by
    rw [FibreSumProof.chartRead_center]
    exact Place.evalAt_eq_zero_of_ord_pos v (Place.ne_zero_of_ord_eq_one v v.ord_dCoordFn)
      (by rw [Place.ord_dCoordFn]; exact one_pos)
  have hne : v.dCoordFn - algebraMap ℂ F 0 ≠ 0 := by
    rw [map_zero, sub_zero]
    exact Place.ne_zero_of_ord_eq_one v v.ord_dCoordFn
  have hord := FibreSumProof.analyticOrderAt_chartRead_sub hF v hmem 0 hne
  rw [map_zero, sub_zero, Place.ord_dCoordFn] at hord
  obtain ⟨htop, hk⟩ := FibreSumProof.enat_map_eq_coe hord
  have h1 : analyticOrderAt (fun z => v.chartRead v.dCoordFn z - 0)
      (extChartAt 𝓘(ℂ, ℂ) v v) = (1 : ℕ) := by
    rw [← ENat.natCast_toNat htop]
    congr 1
    exact_mod_cast hk
  have hA0 : AnalyticAt ℂ (fun z => v.chartRead v.dCoordFn z - 0)
      (extChartAt 𝓘(ℂ, ℂ) v v) := hA.sub analyticAt_const
  obtain ⟨q, hqa, hq0, hfac⟩ := hA0.analyticOrderAt_eq_natCast.1 h1
  set c := extChartAt 𝓘(ℂ, ℂ) v v with hc
  have hfun : (fun z => v.chartRead v.dCoordFn z - 0) =ᶠ[𝓝 c] fun z => (z - c) * q z :=
    hfac.mono fun z hz => by simpa only [pow_one, smul_eq_mul] using hz
  have hd : HasDerivAt (fun z => (z - c) * q z) (1 * q c + (c - c) * deriv q c) c :=
    ((hasDerivAt_id c).sub_const c).mul hqa.differentiableAt.hasDerivAt
  have h2 : deriv (fun z => v.chartRead v.dCoordFn z - 0) c = q c := by
    rw [hfun.deriv_eq, hd.deriv]
    ring
  refine ⟨hA, hval, ?_⟩
  rw [show deriv (v.chartRead v.dCoordFn) c =
      deriv (fun z => v.chartRead v.dCoordFn z - 0) c by simp, h2]
  exact hq0

end Chart

end CorrespondenceBallProof

open CorrespondenceBallProof in

theorem exists_ball_abelJacobiVec_restrictAlong_sub_sub_mem_pathPeriodLattice
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (F' : Type*) [Field F'] [Algebra ℂ F']
    (hfg' : ∃ y : F', Transcendental ℂ y ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({y} : Set F')) F')
    [IsCurveOver ℂ F']
    [TopologicalSpace (Place ℂ F')] [ChartedSpace ℂ (Place ℂ F')] [T2Space (Place ℂ F')]
    (hF' : ∀ f : F', f ≠ 0 → ∀ w : Place ℂ F',
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) w).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) w w) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) w).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) w w) = (w.ord f : WithTop ℤ))
    (ψ : F →ₐ[ℂ] F') (hψ : ψ.toRingHom.IsIntegral)
    {n : ℕ} (b : Fin n → Ω[F⁄ℂ]) (hb : ∀ i, b i ∈ regularDifferentials ℂ F)
    (P₀ : Place ℂ F) (W : Place ℂ F') :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (extChartAt 𝓘(ℂ, ℂ) W W) r ⊆ (extChartAt 𝓘(ℂ, ℂ) W).target ∧
      ∃ Ψ : Fin n → ℂ → ℂ,
        (∀ i, ∀ u ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) W W) r,
          HasDerivAt (Ψ i) (W.readDifferential (Differential.pullbackAlong ψ (b i)) u) u) ∧
        ∀ u ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) W W) r,
          abelJacobiVec b P₀ (((extChartAt 𝓘(ℂ, ℂ) W).symm u).restrictAlong ψ hψ) -
              abelJacobiVec b P₀ (W.restrictAlong ψ hψ) -
              (fun i => Ψ i u - Ψ i (extChartAt 𝓘(ℂ, ℂ) W W)) ∈ pathPeriodLattice b := by
  have : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler (K := ℂ) (F := F)
  have hgen : ∀ v : Place ℂ F, v.DCoordGenerates := by
    obtain ⟨x, hx, hfd⟩ := hfg
    have hEff : Algebra.EssFiniteType ℂ F :=
      essFiniteType_of_transcendental_of_finiteDimensional hx hfd
    exact dCoordGenerates_of_isCurveOver
  have hFc : PrimitiveAlongProof.ChartCompatible F := hF
  have hrat : ∀ v : Place ℂ F, v.IsRational := fun v => Place.isRational_of_isCurveOver v
  have hrat' : ∀ w : Place ℂ F', w.IsRational := fun w => Place.isRational_of_isCurveOver w
  set cW := extChartAt 𝓘(ℂ, ℂ) W W with hcW
  set σW := (extChartAt 𝓘(ℂ, ℂ) W).symm with hσW

  set RW : Place ℂ F := W.restrictAlong ψ hψ with hRW
  set πW : F := RW.dCoordFn with hπW
  set ξ : ℂ := extChartAt 𝓘(ℂ, ℂ) RW RW with hξ
  set Rr : ℂ → ℂ := RW.chartRead πW with hRr
  have : RW.DCoordGenerates := hgen RW
  have hπW0 : πW ≠ 0 := by
    rw [hπW]
    exact Place.ne_zero_of_ord_eq_one RW RW.ord_dCoordFn
  have hπWmem : πW ∈ RW.toValuationSubring :=
    Place.mem_of_ord_nonneg RW hπW0 (by rw [hπW, Place.ord_dCoordFn]; norm_num)
  have hψπW : ψ πW ∈ W.toValuationSubring := (Place.mem_restrictAlong_iff ψ hψ W πW).1 hπWmem
  set h : Fin n → F := fun i => RW.differentialCoeff (b i) with hh
  have hhmem : ∀ i, h i ∈ RW.toValuationSubring := fun i =>
    PrimitiveAlongProof.differentialCoeff_mem (hb i) RW
  have hψh : ∀ i, ψ (h i) ∈ W.toValuationSubring := fun i =>
    (Place.mem_restrictAlong_iff ψ hψ W (h i)).1 (hhmem i)
  have hbi : ∀ i, b i = h i • KaehlerDifferential.D ℂ F πW := fun i => by
    rw [hπW, ← RW.dCoord_eq_D_dCoordFn, hh, RW.differentialCoeff_smul_dCoord]
  have hpullψ : ∀ i, Differential.pullbackAlong ψ (b i) =
      ψ (h i) • KaehlerDifferential.D ℂ F' (ψ πW) := fun i => by
    rw [hbi i, Differential.pullbackAlong_smul, Differential.pullbackAlong_D]
  obtain ⟨hRran, hRrξ, hRrd⟩ := chartRead_dCoordFn hFc RW
  have hRrξ' : Rr ξ = 0 := hRrξ
  have hS : HasStrictDerivAt Rr (deriv Rr ξ) ξ := hRran.hasStrictDerivAt
  set L : ℂ → ℂ := hS.localInverse Rr (deriv Rr ξ) ξ hRrd with hL
  have hLan : AnalyticAt ℂ L (Rr ξ) := hRran.analyticAt_localInverse hRrd
  have hleft : ∀ᶠ x in 𝓝 ξ, L (Rr x) = x := hS.eventually_left_inverse hRrd

  obtain ⟨rR, hrR, htarR, Φ, hΦd, hΦAJ⟩ :=
    exists_ball_abelJacobiVec_sub_sub_mem_pathPeriodLattice F hfg hF b hb P₀ RW
  obtain ⟨s, hs, hsball⟩ : ∃ s > 0, ∀ x ∈ Metric.ball ξ s,
      x ∈ Metric.ball ξ rR ∧ L (Rr x) = x ∧ AnalyticAt ℂ Rr x :=
    Metric.eventually_nhds_iff_ball.1
      ((show ∀ᶠ x in 𝓝 ξ, x ∈ Metric.ball ξ rR from Metric.ball_mem_nhds ξ hrR).and
        (hleft.and hRran.eventually_analyticAt))

  have hcontψ : Continuous fun w : Place ℂ F' => w.restrictAlong ψ hψ :=
    Place.continuous_restrictAlong F F' hF hF' ψ hψ
  set Qψ : ℂ → Place ℂ F := fun u => (σW u).restrictAlong ψ hψ with hQψ
  have hσWc : σW cW = W := by rw [hσW, hcW, extChartAt_to_inv]
  have hQψc : Qψ cW = RW := by simp only [hQψ, hσWc, hRW]
  have hQψcont : ContinuousAt Qψ cW :=
    hcontψ.continuousAt.comp (continuousAt_extChartAt_symm (I := 𝓘(ℂ, ℂ)) W)
  set Ξ : ℂ → ℂ := fun u => extChartAt 𝓘(ℂ, ℂ) RW (Qψ u) with hΞ
  set qW : ℂ → ℂ := W.chartRead (ψ πW) with hqW
  have hqWan : AnalyticAt ℂ qW cW :=
    Place.analyticAt_evalAt_extChartAt_symm_of_mem F' hF' W hψπW
  have hqWc : qW cW = 0 := by
    rw [hqW, hcW, FibreSumProof.chartRead_center,
      ← ContinuousRestrictProof.evalAt_restrictAlong ψ hψ W (hrat' W) (hrat _) πW]
    exact Place.evalAt_eq_zero_of_ord_pos RW hπW0 (by rw [Place.ord_dCoordFn]; exact one_pos)

  have e1 : ∀ᶠ u in 𝓝 cW, u ∈ (extChartAt 𝓘(ℂ, ℂ) W).target := extChartAt_target_mem_nhds W
  have e4 : ∀ᶠ u in 𝓝 cW, Qψ u ∈ (extChartAt 𝓘(ℂ, ℂ) RW).source ∩
      extChartAt 𝓘(ℂ, ℂ) RW ⁻¹' Metric.ball ξ s := by
    refine hQψcont.preimage_mem_nhds ?_
    rw [hQψc]
    exact (isOpen_extChartAt_preimage' (I := 𝓘(ℂ, ℂ)) RW Metric.isOpen_ball).mem_nhds
      ⟨mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) RW, Metric.mem_ball_self hs⟩
  have hkeyσ : ∀ u, Qψ u ∈ (extChartAt 𝓘(ℂ, ℂ) RW).source →
      (extChartAt 𝓘(ℂ, ℂ) RW).symm (Ξ u) = Qψ u := fun u hu =>
    (extChartAt 𝓘(ℂ, ℂ) RW).left_inv hu
  have hkeyread : ∀ u, Qψ u ∈ (extChartAt 𝓘(ℂ, ℂ) RW).source → ∀ f : F,
      RW.chartRead f (Ξ u) = W.chartRead (ψ f) u := by
    intro u hu f
    rw [Place.chartRead_apply, hkeyσ u hu, hQψ]
    exact ContinuousRestrictProof.evalAt_restrictAlong ψ hψ (σW u) (hrat' _) (hrat _) f
  have e6 : ∀ᶠ u in 𝓝 cW, Ξ u = L (qW u) := by
    filter_upwards [e4] with u hu
    obtain ⟨hsrc, hΞs⟩ := hu
    have h1 := (hsball (Ξ u) hΞs).2.1
    rw [← h1, hRr, hkeyread u hsrc πW]
  have e5 : AnalyticAt ℂ (L ∘ qW) cW :=
    hLan.comp_of_eq hqWan (by rw [hqWc, hRrξ'])
  have e7 : ∀ᶠ u in 𝓝 cW, AnalyticAt ℂ Ξ u := by
    filter_upwards [e6.eventually_nhds, e5.eventually_analyticAt] with u hu han
    exact han.congr (hu.mono fun y hy => by rw [Function.comp_apply, hy])
  have e8 : ∀ᶠ u in 𝓝 cW, ∀ i,
      W.readDifferential (Differential.pullbackAlong ψ (b i)) u =
        W.chartRead (ψ (h i)) u * deriv qW u := by
    refine Filter.eventually_all.2 fun i => ?_
    have h1 := (AlgebraicCurve.Place.readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv
      F' hfg' hF' W hψπW (ψ (h i))).2 (hψh i)
    rw [← hpullψ i] at h1
    exact h1

  obtain ⟨ρ, hρ, hall⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e4.and (e7.and e8)))
  set Ψ : Fin n → ℂ → ℂ := fun i u => Φ i (Ξ u) with hΨ
  have hΞc : Ξ cW = ξ := by simp only [hΞ, hQψc, hξ]
  have hΞs : ∀ u ∈ Metric.ball cW ρ, Ξ u ∈ Metric.ball ξ s := fun u hu => (hall u hu).2.1.2
  have hΞr : ∀ u ∈ Metric.ball cW ρ, Ξ u ∈ Metric.ball ξ rR := fun u hu =>
    (hsball _ (hΞs u hu)).1
  have hsrcR : ∀ u ∈ Metric.ball cW ρ, Qψ u ∈ (extChartAt 𝓘(ℂ, ℂ) RW).source := fun u hu =>
    (hall u hu).2.1.1
  have hRrΞ : ∀ u ∈ Metric.ball cW ρ, Rr (Ξ u) = qW u := fun u hu => by
    rw [hRr, hkeyread u (hsrcR u hu) πW]
  refine ⟨ρ, hρ, fun u hu => (hall u hu).1, Ψ, ?_, ?_⟩
  · intro i u hu
    have hΞan : AnalyticAt ℂ Ξ u := (hall u hu).2.2.1
    have hΞd : HasDerivAt Ξ (deriv Ξ u) u := hΞan.differentiableAt.hasDerivAt
    have hΦ' : HasDerivAt (Φ i) (RW.readDifferential (b i) (Ξ u)) (Ξ u) :=
      hΦd i (Ξ u) (hΞr u hu)
    have hcomp : HasDerivAt (Φ i ∘ Ξ) (RW.readDifferential (b i) (Ξ u) * deriv Ξ u) u :=
      hΦ'.comp u hΞd
    have hRrd' : HasDerivAt qW (deriv Rr (Ξ u) * deriv Ξ u) u := by
      have h1 : HasDerivAt (Rr ∘ Ξ) (deriv Rr (Ξ u) * deriv Ξ u) u :=
        (hsball _ (hΞs u hu)).2.2.differentiableAt.hasDerivAt.comp u hΞd
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with y hy
      rw [Function.comp_apply, hRrΞ y hy]
    have hprod : RW.readDifferential (b i) (Ξ u) * deriv Ξ u =
        W.readDifferential (Differential.pullbackAlong ψ (b i)) u := by
      rw [Place.readDifferential_apply, hkeyread u (hsrcR u hu) (RW.differentialCoeff (b i)),
        mul_assoc, ← hRrd'.deriv, ← (hall u hu).2.2.2 i]
    rw [hprod] at hcomp
    exact hcomp
  · intro u hu
    have h1 := hΦAJ (Ξ u) (hΞr u hu)
    rw [hkeyσ u (hsrcR u hu)] at h1
    have h2 : (fun i => Ψ i u - Ψ i cW) = fun i => Φ i (Ξ u) - Φ i ξ := by
      funext i
      simp only [hΨ, hΞc]
    rw [h2]
    exact h1


end AlgebraicCurve

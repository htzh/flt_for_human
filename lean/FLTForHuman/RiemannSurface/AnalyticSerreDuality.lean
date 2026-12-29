/-
# Analytic Serre duality assembly

This module implements Layer 4 of `SerreDuality.md`: assembly of the injection
`(Ȟ¹(O_X))^* ↪ H⁰(X, Ω¹_X)` and the resulting analytic genus upper bound.
-/
module

public import FLTForHuman.RiemannSurface.HoloOneForm
public import FLTForHuman.RiemannSurface.CechDolbeaultLocal
public import FLTForHuman.RiemannSurface.AnalyticRR
public import FLTForHuman.RiemannSurface.AnalyticGenusSupport
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.RingTheory.Complex
public import FLTForHuman.RiemannSurface.PlanarWeyl

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped Manifold ContDiff Topology
open TopologicalSpace Filter
open MeasureTheory

namespace RiemannSurface.AnalyticSerreDuality

open RiemannSurface
open RiemannSurface.Sheaf
open RiemannSurface.CechDolbeaultLocal
open RiemannSurface.CechBound
open RiemannSurface.CechMontel
open RiemannSurface.BddHoloSpace

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-! ## The local functionals and planar Weyl representation -/

/-- The local functional `T_i` attached to a functional on the fixed-cover Čech `H¹`. -/
noncomputable def localFunctional (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n)
    (lam : RiemannSurface.Sheaf.CechH1
      (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ) :
    (ℂ → ℂ) →ₗ[ℂ] ℂ :=
  CechDolbeaultLocal.localFunctionalVecCech 𝒟 i lam

lemma localFunctional_apply_localData (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n)
    (lam : RiemannSurface.Sheaf.CechH1
      (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ)
    (g : LocalData 𝒟 i) :
    localFunctional 𝒟 i lam g.toFun = lam (RiemannSurface.CechBound.jBdd 𝒟 (localClass 𝒟 i g)) := by
  simpa [localFunctional] using
    CechDolbeaultLocal.localFunctionalVecCech_apply_localData 𝒟 i lam g

lemma localFunctional_bound [CompactSpace X] (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n)
    (lam : RiemannSurface.Sheaf.CechH1
      (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ)
    (K : Set ℂ) (hK : IsCompact K) (hKsub : K ⊆ chartTarget 𝒟 i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g →
      HasCompactSupport g → tsupport g ⊆ K →
      ‖localFunctional 𝒟 i lam g‖ ≤ C * PlanarDbarBounded.supNorm g :=
  CechDolbeaultLocal.localFunctionalVecCech_bound 𝒟 i lam K hK hKsub

lemma localFunctional_annihilates_dbar [CompactSpace X] (𝒟 : ChartDiskCover X)
    (i : Fin 𝒟.n)
    (lam : RiemannSurface.Sheaf.CechH1
      (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ)
    (φ : ℂ → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ chartTarget 𝒟 i) :
    localFunctional 𝒟 i lam (PlanarDbarDisk.dbar φ) = 0 := by
  simpa [localFunctional] using
    CechDolbeaultLocal.localFunctionalVecCech_annihilates_dbar 𝒟 i lam φ hφ hφc hφs

/-- A smooth compactly supported test function whose topological support lies in a bounded
chart target is compactly supported. -/
lemma hasCompactSupport_of_tsupport_subset_chartTarget (𝒟 : ChartDiskCover X)
    (i : Fin 𝒟.n) {φ : ℂ → ℂ} (h : tsupport φ ⊆ chartTarget 𝒟 i) :
    HasCompactSupport φ := by
  have hball : RiemannSurface.chartTarget 𝒟 i =
      Metric.ball (extChartAt 𝓘(ℂ) (𝒟.center i) (𝒟.center i)) (𝒟.innerRadius i) :=
    CechDolbeaultLocal.chartTarget_eq_ball 𝒟 i
  rw [hball] at h
  refine HasCompactSupport.intro
    (K := Metric.closedBall (extChartAt 𝓘(ℂ) (𝒟.center i) (𝒟.center i))
      (𝒟.innerRadius i)) (isCompact_closedBall _ _) ?_
  intro x hx
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  exact hx (Metric.ball_subset_closedBall (h hmem))

/-- The holomorphic coefficient function on the chart target `i`, obtained from the planar Weyl
lemma applied to the local functional `T_i`. -/
noncomputable def weylFunction [CompactSpace X] (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n)
    (lam : RiemannSurface.Sheaf.CechH1
      (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ) :
    ℂ → ℂ :=
  Classical.choose (PlanarWeyl.planar_weyl
    (isOpen_chartTarget 𝒟 i) (localFunctional 𝒟 i lam)
    (by
      intro K hKsub hK
      obtain ⟨C, hCnonneg, hC⟩ := localFunctional_bound 𝒟 i lam K hK hKsub
      refine ⟨C, fun g hg hgK => ?_⟩
      have hgc : HasCompactSupport g :=
        HasCompactSupport.intro hK (fun x hx => by
          by_contra hne
          exact hx (hgK (subset_tsupport g hne)))
      have h := hC g hg hgc hgK
      simpa [PlanarWeyl.supNorm, PlanarDbarBounded.supNorm] using h)
    (by
      intro φ hφ hφD
      exact localFunctional_annihilates_dbar 𝒟 i lam φ hφ
        (hasCompactSupport_of_tsupport_subset_chartTarget 𝒟 i hφD) hφD))

lemma weylFunction_differentiableOn [CompactSpace X] (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n)
    (lam : RiemannSurface.Sheaf.CechH1
      (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ) :
    DifferentiableOn ℂ (weylFunction 𝒟 i lam) (chartTarget 𝒟 i) :=
  (Classical.choose_spec (PlanarWeyl.planar_weyl
    (isOpen_chartTarget 𝒟 i) (localFunctional 𝒟 i lam)
    (by
      intro K hKsub hK
      obtain ⟨C, hCnonneg, hC⟩ := localFunctional_bound 𝒟 i lam K hK hKsub
      refine ⟨C, fun g hg hgK => ?_⟩
      have hgc : HasCompactSupport g :=
        HasCompactSupport.intro hK (fun x hx => by
          by_contra hne
          exact hx (hgK (subset_tsupport g hne)))
      have h := hC g hg hgc hgK
      simpa [PlanarWeyl.supNorm, PlanarDbarBounded.supNorm] using h)
    (by
      intro φ hφ hφD
      exact localFunctional_annihilates_dbar 𝒟 i lam φ hφ
        (hasCompactSupport_of_tsupport_subset_chartTarget 𝒟 i hφD) hφD))).1

lemma weylFunction_rep [CompactSpace X] (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n)
    (lam : RiemannSurface.Sheaf.CechH1
      (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ)
    (g : ℂ → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ chartTarget 𝒟 i) :
    localFunctional 𝒟 i lam g = ∫ z in chartTarget 𝒟 i, weylFunction 𝒟 i lam z * g z :=
  (Classical.choose_spec (PlanarWeyl.planar_weyl
    (isOpen_chartTarget 𝒟 i) (localFunctional 𝒟 i lam)
    (by
      intro K hKsub hK
      obtain ⟨C, hCnonneg, hC⟩ := localFunctional_bound 𝒟 i lam K hK hKsub
      refine ⟨C, fun g hg hgK => ?_⟩
      have hgc : HasCompactSupport g :=
        HasCompactSupport.intro hK (fun x hx => by
          by_contra hne
          exact hx (hgK (subset_tsupport g hne)))
      have h := hC g hg hgc hgK
      simpa [PlanarWeyl.supNorm, PlanarDbarBounded.supNorm] using h)
    (by
      intro φ hφ hφD
      exact localFunctional_annihilates_dbar 𝒟 i lam φ hφ
        (hasCompactSupport_of_tsupport_subset_chartTarget 𝒟 i hφD) hφD))).2 g hg hgc hgs

/-! ## Chart coefficients and local class comparison -/

section ChartCoefficientComparisons

local notation "ct" => CechDolbeaultLocal.chartTransition
local notation "cTgt" => CechDolbeaultLocal.chartTarget
local notation "cOvl" => CechDolbeaultLocal.chartOverlap

lemma rawCoeff_apply_of_mem (𝒟 : ChartDiskCover X) (k l : Fin 𝒟.n) (f : ℂ → ℂ) {z : ℂ}
    (hz : z ∈ (extChartAt 𝓘(ℂ) (𝒟.center l)).target)
    (hx : (extChartAt 𝓘(ℂ) (𝒟.center l)).symm z ∈
      (extChartAt 𝓘(ℂ) (𝒟.center k)).source) :
    CechDolbeaultLocal.rawCoeff 𝒟 k l f z =
      f (ct 𝒟 l k z) * starRingEnd ℂ (deriv (ct 𝒟 l k) z) := by
  classical
  unfold CechDolbeaultLocal.rawCoeff
  rw [if_pos ⟨hz, hx⟩]

lemma rawCoeff_apply_of_notMem_source (𝒟 : ChartDiskCover X) (k l : Fin 𝒟.n) (f : ℂ → ℂ)
    {z : ℂ} (hx : (extChartAt 𝓘(ℂ) (𝒟.center l)).symm z ∉
      (extChartAt 𝓘(ℂ) (𝒟.center k)).source) :
    CechDolbeaultLocal.rawCoeff 𝒟 k l f z = 0 := by
  classical
  unfold CechDolbeaultLocal.rawCoeff
  rw [if_neg (fun h => hx h.2)]

lemma chartCoeff_apply_of_mem_chartTarget (𝒟 : ChartDiskCover X) (k l : Fin 𝒟.n)
    (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ cTgt 𝒟 l) :
    CechDolbeaultLocal.chartCoeff 𝒟 k l f z =
      CechDolbeaultLocal.rawCoeff 𝒟 k l f z := by
  unfold CechDolbeaultLocal.chartCoeff
  rw [CechDolbeaultLocal.cutoff_eq_one_on_chartTarget 𝒟 l hz, one_mul]

lemma chartCoeff_chartCoeff_apply (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n)
    (g : LocalData 𝒟 i) (hgsupp : tsupport g.toFun ⊆ cOvl 𝒟 i j)
    (l : Fin 𝒟.n) {z : ℂ} (hz : z ∈ cTgt 𝒟 l) :
    CechDolbeaultLocal.rawCoeff 𝒟 j l (CechDolbeaultLocal.chartCoeff 𝒟 i j g.toFun) z =
      CechDolbeaultLocal.rawCoeff 𝒟 i l g.toFun z := by
  classical
  let ei := extChartAt 𝓘(ℂ) (𝒟.center i)
  let ej := extChartAt 𝓘(ℂ) (𝒟.center j)
  let el := extChartAt 𝓘(ℂ) (𝒟.center l)
  let x := el.symm z
  have hzTl : z ∈ el.target := CechDolbeaultLocal.chartTarget_subset_target l hz
  have hxinner : x ∈ ((𝒟.innerDisk l : Opens X) : Set X) :=
    CechDolbeaultLocal.extChartAt_symm_mem_innerDisk_of_mem_chartTarget l hz
  by_cases hxi : x ∈ ei.source
  · by_cases hxj : x ∈ ej.source
    · -- both charts are defined at `x`
      have hleft := rawCoeff_apply_of_mem 𝒟 i l g.toFun hzTl hxi
      have hright := rawCoeff_apply_of_mem 𝒟 j l
        (CechDolbeaultLocal.chartCoeff 𝒟 i j g.toFun) hzTl hxj
      rw [hleft, hright]
      have hτli : ct 𝒟 l i z = ei x := rfl
      have hτlj : ct 𝒟 l j z = ej x := rfl
      rw [hτli, hτlj]
      by_cases hg : g.toFun (ei x) = 0
      · have hg'0 : CechDolbeaultLocal.chartCoeff 𝒟 i j g.toFun (ej x) = 0 := by
          by_contra hne
          have hraw_ne : CechDolbeaultLocal.rawCoeff 𝒟 i j g.toFun (ej x) ≠ 0 := by
            intro h0
            apply hne
            unfold CechDolbeaultLocal.chartCoeff
            rw [h0, mul_zero]
          have hbr : ej x ∈ ej.target ∧ ej.symm (ej x) ∈ ei.source := by
            by_contra hnot
            exact hraw_ne (by
              unfold CechDolbeaultLocal.rawCoeff
              rw [if_neg hnot])
          have hval := rawCoeff_apply_of_mem 𝒟 i j g.toFun hbr.1 hbr.2
          rw [hval] at hraw_ne
          have hprod := mul_ne_zero_iff.mp hraw_ne
          have hτ : ct 𝒟 j i (ej x) = ei x := by
            change CechDolbeaultLocal.chartTransition 𝒟 j i (ej x) = ei x
            simp only [CechDolbeaultLocal.chartTransition]
            rw [ej.left_inv hxj]
          rw [hτ] at hprod
          exact hprod.1 hg
        rw [hg, hg'0, zero_mul, zero_mul]
      · -- nonzero value, so `x` lies in the inner disk `j`
        have hmem_supp : ei x ∈ tsupport g.toFun := subset_tsupport g.toFun hg
        have hov := hgsupp hmem_supp
        have hxsrc_i : ei.symm (ei x) = x := ei.left_inv hxi
        have hxj_inner : x ∈ ((𝒟.innerDisk j : Opens X) : Set X) := by
          have h2 : ei.symm (ei x) ∈ ((𝒟.innerDisk j : Opens X) : Set X) := hov.2
          rwa [hxsrc_i] at h2
        have hwTj : ej x ∈ cTgt 𝒟 j := ⟨x, hxj_inner, rfl⟩
        have hcutj : CechDolbeaultLocal.cutoff 𝒟 j (ej x) = 1 :=
          CechDolbeaultLocal.cutoff_eq_one_on_chartTarget 𝒟 j hwTj
        have hraw_ij : CechDolbeaultLocal.rawCoeff 𝒟 i j g.toFun (ej x) =
            g.toFun (ei x) *
              starRingEnd ℂ (deriv (ct 𝒟 j i) (ej x)) := by
          have h := rawCoeff_apply_of_mem 𝒟 i j g.toFun
            (CechDolbeaultLocal.chartTarget_subset_target j hwTj)
            (by
              have hxback : ej.symm (ej x) = x := ej.left_inv hxj
              rwa [hxback])
          have hτ : ct 𝒟 j i (ej x) = ei x := by
            change CechDolbeaultLocal.chartTransition 𝒟 j i (ej x) = ei x
            simp only [CechDolbeaultLocal.chartTransition]
            rw [ej.left_inv hxj]
          rwa [hτ] at h
        have hg'val : CechDolbeaultLocal.chartCoeff 𝒟 i j g.toFun (ej x) =
            g.toFun (ei x) *
              starRingEnd ℂ (deriv (ct 𝒟 j i) (ej x)) := by
          unfold CechDolbeaultLocal.chartCoeff
          rw [hcutj, one_mul, hraw_ij]
        rw [hg'val]
        have hzlj : z ∈ cOvl 𝒟 l j := by
          refine ⟨hz, ?_⟩
          have hxb : el.symm z = x := rfl
          rwa [hxb]
        have hder := CechDolbeaultLocal.deriv_chartTransition_comp (𝒟 := 𝒟)
          (i := l) (j := j) (k := i) hzlj (by
            have hxb : el.symm z = x := rfl
            rwa [hxb])
        have hτljx : ct 𝒟 l j z = ej x := rfl
        rw [hτljx] at hder
        rw [hder, map_mul]
        ring
    · -- `x` is a source point of `i` but not of `j`
      have hleft := rawCoeff_apply_of_mem 𝒟 i l g.toFun hzTl hxi
      have hτli : ct 𝒟 l i z = ei x := rfl
      rw [hleft, hτli, rawCoeff_apply_of_notMem_source 𝒟 j l
        (CechDolbeaultLocal.chartCoeff 𝒟 i j g.toFun) hxj]
      have hg0 : g.toFun (ei x) = 0 := by
        by_contra hne
        have hmem_supp : ei x ∈ tsupport g.toFun := subset_tsupport g.toFun hne
        have hov := hgsupp hmem_supp
        have hxsrc_i : ei.symm (ei x) = x := ei.left_inv hxi
        have h2 : ei.symm (ei x) ∈ ((𝒟.innerDisk j : Opens X) : Set X) := hov.2
        rw [hxsrc_i] at h2
        exact hxj (𝒟.inner_subset_chart_source j h2)
      rw [hg0, zero_mul]
  · -- `x` is not a source point of `i`
    rw [rawCoeff_apply_of_notMem_source 𝒟 i l g.toFun hxi]
    by_cases hxj : x ∈ ej.source
    · have hright := rawCoeff_apply_of_mem 𝒟 j l
        (CechDolbeaultLocal.chartCoeff 𝒟 i j g.toFun) hzTl hxj
      have hτlj : ct 𝒟 l j z = ej x := rfl
      rw [hright, hτlj]
      have hg'0 : CechDolbeaultLocal.chartCoeff 𝒟 i j g.toFun (ej x) = 0 := by
        by_contra hne
        have hraw_ne : CechDolbeaultLocal.rawCoeff 𝒟 i j g.toFun (ej x) ≠ 0 := by
          intro h0
          apply hne
          unfold CechDolbeaultLocal.chartCoeff
          rw [h0, mul_zero]
        by_cases hbr1 : ej x ∈ ej.target
        · have hbr : ej x ∈ ej.target ∧ ej.symm (ej x) ∈ ei.source := by
            by_contra hnot
            exact hraw_ne (by
              unfold CechDolbeaultLocal.rawCoeff
              rw [if_neg hnot])
          have hxback : ej.symm (ej x) = x := ej.left_inv hxj
          rw [hxback] at hbr
          exact hxi hbr.2
        · exact hraw_ne (by
            unfold CechDolbeaultLocal.rawCoeff
            rw [if_neg (fun h => hbr1 h.1)])
      rw [hg'0, zero_mul]
    · rw [rawCoeff_apply_of_notMem_source 𝒟 j l
        (CechDolbeaultLocal.chartCoeff 𝒟 i j g.toFun) hxj]

lemma chartCoeff_tsupport_subset_chartTarget_of_support_overlap (𝒟 : ChartDiskCover X)
    (i j : Fin 𝒟.n) (g : LocalData 𝒟 i) (hgsupp : tsupport g.toFun ⊆ cOvl 𝒟 i j) :
    tsupport (CechDolbeaultLocal.chartCoeff 𝒟 i j g.toFun) ⊆ cTgt 𝒟 j := by
  classical
  let ei := extChartAt 𝓘(ℂ) (𝒟.center i)
  let ej := extChartAt 𝓘(ℂ) (𝒟.center j)
  let K : Set X := ei.symm '' tsupport g.toFun
  have hsupp_sub_target : tsupport g.toFun ⊆ ei.target := by
    intro z hz
    exact CechDolbeaultLocal.chartTarget_subset_target i
      (CechDolbeaultLocal.chartOverlap_mem_chartTarget_left (hgsupp hz))
  have hKcompact : IsCompact K :=
    (g.toFun_mem.2.1.isCompact).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := 𝓘(ℂ)) (𝒟.center i)).mono hsupp_sub_target)
  have hKinner : K ⊆ ((𝒟.innerDisk j : Opens X) : Set X) := by
    rintro x ⟨z, hz, rfl⟩
    exact (CechDolbeaultLocal.chartOverlap_symm_mem_innerDisk_right (hgsupp hz))
  let K' : Set ℂ := ej '' K
  have hK'subset : K' ⊆ cTgt 𝒟 j := by
    rintro w ⟨x, hxK, rfl⟩
    exact ⟨x, hKinner hxK, rfl⟩
  have hK'compact : IsCompact K' := by
    refine hKcompact.image_of_continuousOn ?_
    exact (continuousOn_extChartAt (I := 𝓘(ℂ)) (𝒟.center j)).mono
      ((hKinner.trans (fun x hx => 𝒟.inner_subset_chart_source j hx)))
  have hsupp_sub_K' : Function.support (CechDolbeaultLocal.chartCoeff 𝒟 i j g.toFun) ⊆ K' := by
    intro w hw
    have hraw_ne : CechDolbeaultLocal.rawCoeff 𝒟 i j g.toFun w ≠ 0 := by
      intro h0
      apply hw
      unfold CechDolbeaultLocal.chartCoeff
      rw [h0, mul_zero]
    have hcond : w ∈ ej.target ∧ ej.symm w ∈ ei.source := by
      by_contra hnot
      exact hraw_ne (by
        unfold CechDolbeaultLocal.rawCoeff
        rw [if_neg hnot])
    have hval := rawCoeff_apply_of_mem 𝒟 i j g.toFun hcond.1 hcond.2
    rw [hval] at hraw_ne
    have hgz : g.toFun (ct 𝒟 j i w) ≠ 0 := (mul_ne_zero_iff.mp hraw_ne).1
    let x := ej.symm w
    have hxK : x ∈ K := by
      refine ⟨ct 𝒟 j i w, subset_tsupport g.toFun hgz, ?_⟩
      change ei.symm (ct 𝒟 j i w) = x
      have hzc : ct 𝒟 j i w = ei x := rfl
      rw [hzc, ei.left_inv hcond.2]
    refine ⟨x, hxK, ?_⟩
    exact ej.right_inv hcond.1
  exact (closure_minimal hsupp_sub_K' hK'compact.isClosed).trans hK'subset

/-- Transport a local datum supported in the overlap of chart `i` and chart `j` to a local
datum in chart `j`. -/
noncomputable def chartCoeffData (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n)
    (g : LocalData 𝒟 i) (hgsupp : tsupport g.toFun ⊆ cOvl 𝒟 i j) : LocalData 𝒟 j :=
  LocalData.ofFun 𝒟 j
    (CechDolbeaultLocal.chartCoeff_contDiff g.toFun_mem.1 g.toFun_mem.2.2)
    (CechDolbeaultLocal.chartCoeff_hasCompactSupport g.toFun_mem.1 g.toFun_mem.2.2)
    (chartCoeff_tsupport_subset_chartTarget_of_support_overlap 𝒟 i j g hgsupp)

@[simp] lemma chartCoeffData_toFun (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n)
    (g : LocalData 𝒟 i) (hgsupp : tsupport g.toFun ⊆ cOvl 𝒟 i j) :
    (chartCoeffData 𝒟 i j g hgsupp).toFun =
      CechDolbeaultLocal.chartCoeff 𝒟 i j g.toFun := rfl

private lemma ofPlanar_apply_value (p : X) {U : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source)
    (g : BddHol (chartImage p U)) (x : U) :
    ((ofPlanar (X := X) p hU g).1.1 x) =
      g.toFun (extChartAt 𝓘(ℂ) p x) := rfl

/-- The planar difference of the local `∂̄`-solutions of a datum and its transported chart
coefficient, extended by zero outside the chart target. -/
noncomputable def diffPlanar (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n)
    (g : LocalData 𝒟 i) (hgsupp : tsupport g.toFun ⊆ cOvl 𝒟 i j) (l : Fin 𝒟.n) : ℂ → ℂ := by
  classical
  exact fun z => if z ∈ cTgt 𝒟 l then
    CechDolbeaultLocal.localSolution 𝒟 i l g z -
      CechDolbeaultLocal.localSolution 𝒟 j l (chartCoeffData 𝒟 i j g hgsupp) z
    else 0

lemma diffPlanar_analyticOn (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n)
    (g : LocalData 𝒟 i) (hgsupp : tsupport g.toFun ⊆ cOvl 𝒟 i j) (l : Fin 𝒟.n) :
    AnalyticOn ℂ (diffPlanar 𝒟 i j g hgsupp l)
      (chartImage (𝒟.center l) (𝒟.innerDisk l)) := by
  classical
  let g' : LocalData 𝒟 j := chartCoeffData 𝒟 i j g hgsupp
  have hdiff_on : DifferentiableOn ℂ (diffPlanar 𝒟 i j g hgsupp l) (cTgt 𝒟 l) := by
    intro z hz
    have hev : diffPlanar 𝒟 i j g hgsupp l =ᶠ[𝓝 z]
        fun w => CechDolbeaultLocal.localSolution 𝒟 i l g w -
          CechDolbeaultLocal.localSolution 𝒟 j l g' w := by
      filter_upwards [(CechDolbeaultLocal.isOpen_chartTarget 𝒟 l).mem_nhds hz] with w hw
      simp [diffPlanar, hw]
      rfl
    have hreal : DifferentiableAt ℝ
        (fun w => CechDolbeaultLocal.localSolution 𝒟 i l g w -
          CechDolbeaultLocal.localSolution 𝒟 j l g' w) z :=
      (CechDolbeaultLocal.localSolution_differentiableAt_real 𝒟 i l g z).sub
        (CechDolbeaultLocal.localSolution_differentiableAt_real 𝒟 j l g' z)
    have hdbar : PlanarDbarDisk.dbar
        (fun w => CechDolbeaultLocal.localSolution 𝒟 i l g w -
          CechDolbeaultLocal.localSolution 𝒟 j l g' w) z = 0 := by
      have hsub := PlanarDbarOpenDisk.dbar_sub
        (CechDolbeaultLocal.localSolution_differentiableAt_real 𝒟 i l g z)
        (CechDolbeaultLocal.localSolution_differentiableAt_real 𝒟 j l g' z)
      rw [hsub, CechDolbeaultLocal.localSolution_dbar,
        CechDolbeaultLocal.localSolution_dbar]
      have h1 := chartCoeff_apply_of_mem_chartTarget 𝒟 i l g.toFun hz
      have h2 := chartCoeff_apply_of_mem_chartTarget 𝒟 j l g'.toFun hz
      have h3 : CechDolbeaultLocal.rawCoeff 𝒟 j l g'.toFun z =
          CechDolbeaultLocal.rawCoeff 𝒟 i l g.toFun z := by
        change CechDolbeaultLocal.rawCoeff 𝒟 j l
          (CechDolbeaultLocal.chartCoeff 𝒟 i j g.toFun) z =
            CechDolbeaultLocal.rawCoeff 𝒟 i l g.toFun z
        exact chartCoeff_chartCoeff_apply 𝒟 i j g hgsupp l hz
      rw [h1, h2, h3, sub_self]
    have hdiff : DifferentiableAt ℂ
        (fun w => CechDolbeaultLocal.localSolution 𝒟 i l g w -
          CechDolbeaultLocal.localSolution 𝒟 j l g' w) z :=
      PlanarCousin.differentiableAt_of_dbar_eq_zero_local hreal hdbar
    exact (hdiff.congr_of_eventuallyEq hev).differentiableWithinAt
  have himg : chartImage (𝒟.center l) (𝒟.innerDisk l) = cTgt 𝒟 l :=
    CechDolbeaultLocal.chartImage_innerDisk_eq_chartTarget 𝒟 l
  rw [himg]
  exact hdiff_on.analyticOn (CechDolbeaultLocal.isOpen_chartTarget 𝒟 l)

noncomputable def diffLocalSolutionBddHol (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n)
    (g : LocalData 𝒟 i) (hgsupp : tsupport g.toFun ⊆ cOvl 𝒟 i j) (l : Fin 𝒟.n) :
    BddHol (chartImage (𝒟.center l) (𝒟.innerDisk l)) := by
  classical
  let g' : LocalData 𝒟 j := chartCoeffData 𝒟 i j g hgsupp
  refine ⟨diffPlanar 𝒟 i j g hgsupp l,
    diffPlanar_analyticOn 𝒟 i j g hgsupp l, ?_, ?_⟩
  · intro z hz
    have hz' : z ∉ cTgt 𝒟 l := by
      intro h
      apply hz
      rw [CechDolbeaultLocal.chartImage_innerDisk_eq_chartTarget]
      exact h
    simp [diffPlanar, hz']
  · obtain ⟨C1, hC1⟩ := CechDolbeaultLocal.localSolution_bdd 𝒟 i l g
    obtain ⟨C2, hC2⟩ := CechDolbeaultLocal.localSolution_bdd 𝒟 j l g'
    refine ⟨C1 + C2, fun z hz => ?_⟩
    have hz' : z ∈ cTgt 𝒟 l := by
      rw [← CechDolbeaultLocal.chartImage_innerDisk_eq_chartTarget]
      exact hz
    have hFz : diffPlanar 𝒟 i j g hgsupp l z =
        CechDolbeaultLocal.localSolution 𝒟 i l g z -
          CechDolbeaultLocal.localSolution 𝒟 j l g' z := by
      simp [diffPlanar, hz']
      rfl
    rw [hFz]
    calc ‖CechDolbeaultLocal.localSolution 𝒟 i l g z -
          CechDolbeaultLocal.localSolution 𝒟 j l g' z‖
        ≤ ‖CechDolbeaultLocal.localSolution 𝒟 i l g z‖ +
            ‖CechDolbeaultLocal.localSolution 𝒟 j l g' z‖ := norm_sub_le _ _
      _ ≤ C1 + C2 := add_le_add (hC1 z) (hC2 z)

lemma diffLocalSolutionBddHol_apply (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n)
    (g : LocalData 𝒟 i) (hgsupp : tsupport g.toFun ⊆ cOvl 𝒟 i j) (l : Fin 𝒟.n)
    (z : ℂ) (hz : z ∈ chartImage (𝒟.center l) (𝒟.innerDisk l)) :
    (diffLocalSolutionBddHol 𝒟 i j g hgsupp l).toFun z =
      CechDolbeaultLocal.localSolution 𝒟 i l g z -
        CechDolbeaultLocal.localSolution 𝒟 j l (chartCoeffData 𝒟 i j g hgsupp) z := by
  classical
  have hz' : z ∈ cTgt 𝒟 l := by
    rw [← CechDolbeaultLocal.chartImage_innerDisk_eq_chartTarget]
    exact hz
  change (if z ∈ cTgt 𝒟 l then _ else 0) = _
  rw [if_pos hz']

noncomputable def diffLocalSolutionBddHolo (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n)
    (g : LocalData 𝒟 i) (hgsupp : tsupport g.toFun ⊆ cOvl 𝒟 i j) (l : Fin 𝒟.n) :
    BddHolo (X := X) (𝒟.innerDisk l) :=
  ofPlanar (X := X) (𝒟.center l) (𝒟.inner_subset_chart_source l)
    (diffLocalSolutionBddHol 𝒟 i j g hgsupp l)

lemma diffLocalSolutionBddHolo_apply (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n)
    (g : LocalData 𝒟 i) (hgsupp : tsupport g.toFun ⊆ cOvl 𝒟 i j) (l : Fin 𝒟.n)
    (x : (𝒟.innerDisk l : Opens X)) :
    ((diffLocalSolutionBddHolo 𝒟 i j g hgsupp l).1.1 x) =
      CechDolbeaultLocal.localSolution 𝒟 i l g (extChartAt 𝓘(ℂ) (𝒟.center l) x) -
        CechDolbeaultLocal.localSolution 𝒟 j l (chartCoeffData 𝒟 i j g hgsupp)
          (extChartAt 𝓘(ℂ) (𝒟.center l) x) := by
  classical
  rw [diffLocalSolutionBddHolo]
  rw [ofPlanar_apply_value]
  exact diffLocalSolutionBddHol_apply 𝒟 i j g hgsupp l
    (extChartAt 𝓘(ℂ) (𝒟.center l) x) ⟨x, x.2, rfl⟩

/-- The local class of a datum supported in an overlap is unchanged when the datum is read in
the other chart. -/
lemma localClass_eq_chartCoeffData (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n)
    (g : LocalData 𝒟 i) (hgsupp : tsupport g.toFun ⊆ cOvl 𝒟 i j) :
    localClass 𝒟 i g = localClass 𝒟 j (chartCoeffData 𝒟 i j g hgsupp) := by
  classical
  let g' : LocalData 𝒟 j := chartCoeffData 𝒟 i j g hgsupp
  let u : BddCochain0 𝒟 := fun l => diffLocalSolutionBddHolo 𝒟 i j g hgsupp l
  have hu : ∀ (l : Fin 𝒟.n) (y : (𝒟.innerDisk l : Opens X)),
      (u l).1.1 y =
        CechDolbeaultLocal.localSolution 𝒟 i l g (extChartAt 𝓘(ℂ) (𝒟.center l) y) -
          CechDolbeaultLocal.localSolution 𝒟 j l g' (extChartAt 𝓘(ℂ) (𝒟.center l) y) := by
    intro l y
    exact diffLocalSolutionBddHolo_apply 𝒟 i j g hgsupp l y
  have hdelta : localCocycle 𝒟 i g - localCocycle 𝒟 j g' = deltaBdd 𝒟 u := by
    apply Subtype.ext
    change ((localCocycle 𝒟 i g).1 - (localCocycle 𝒟 j g').1) = (deltaBdd 𝒟 u).1
    funext a b
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change (((localCocycle 𝒟 i g).1 a b) - ((localCocycle 𝒟 j g').1 a b)).1.1 x =
      ((deltaBdd 𝒟 u).1 a b).1.1 x
    rw [CechDolbeaultLocal.bddHolo_value_sub]
    change (cocycleComponent 𝒟 i a b g).1.1 x -
      (cocycleComponent 𝒟 j a b g').1.1 x = (delta0 𝒟 u a b).1.1 x
    rw [CechBound.delta0_apply]
    rw [CechDolbeaultLocal.bddHolo_value_sub]
    simp only [CechDolbeaultLocal.bddHolo_restrict_apply_value]
    rw [CechDolbeaultLocal.cocycleComponent_apply_sub,
      CechDolbeaultLocal.cocycleComponent_apply_sub]
    rw [hu b ⟨(x : X), (Opens.mem_inf.mp x.2).2⟩,
      hu a ⟨(x : X), (Opens.mem_inf.mp x.2).1⟩]
    ring
  have hzero : h1BddMk 𝒟 (deltaBdd 𝒟 u) = 0 := by
    rw [h1BddMk_eq]
    exact (Submodule.Quotient.mk_eq_zero
      (p := LinearMap.range (deltaBdd 𝒟).toLinearMap)).mpr ⟨u, rfl⟩
  have hclass : h1BddMk 𝒟 (localCocycle 𝒟 i g) - h1BddMk 𝒟 (localCocycle 𝒟 j g') = 0 := by
    rw [← CechDolbeaultLocal.h1BddMk_sub, hdelta, hzero]
  exact sub_eq_zero.mp hclass

/-! ## Overlap comparisons and the cotangent transition law -/

section OverlapComparison

lemma chartTransition_image_chartOverlap (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n) :
    ct 𝒟 i j '' cOvl 𝒟 i j = cOvl 𝒟 j i := by
  classical
  let ei := extChartAt 𝓘(ℂ) (𝒟.center i)
  let ej := extChartAt 𝓘(ℂ) (𝒟.center j)
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hx_i : ei.symm z ∈ ((𝒟.innerDisk i : Opens X) : Set X) :=
      CechDolbeaultLocal.chartOverlap_symm_mem_innerDisk_left hz
    have hx_j : ei.symm z ∈ ((𝒟.innerDisk j : Opens X) : Set X) :=
      CechDolbeaultLocal.chartOverlap_symm_mem_innerDisk_right hz
    refine ⟨⟨ei.symm z, hx_j, rfl⟩, ?_⟩
    have hxsrc_j := 𝒟.inner_subset_chart_source j hx_j
    have hleft : ej.symm (ct 𝒟 i j z) = ei.symm z := by
      simp only [CechDolbeaultLocal.chartTransition]
      exact ej.left_inv hxsrc_j
    rw [hleft]
    exact hx_i
  · rintro ⟨hwT, hw_inner_i⟩
    let x := ej.symm w
    have hwTj : w ∈ ej.target := CechDolbeaultLocal.chartTarget_subset_target j hwT
    have hxsrc_i := 𝒟.inner_subset_chart_source i hw_inner_i
    have hxsym : ei.symm (ct 𝒟 j i w) = x := by
      simp only [CechDolbeaultLocal.chartTransition]
      exact ei.left_inv hxsrc_i
    refine ⟨ct 𝒟 j i w, ⟨⟨x, hw_inner_i, rfl⟩, ?_⟩, ?_⟩
    · rw [hxsym]
      exact CechDolbeaultLocal.extChartAt_symm_mem_innerDisk_of_mem_chartTarget j hwT
    · simp only [CechDolbeaultLocal.chartTransition]
      rw [ei.left_inv hxsrc_i]
      exact ej.right_inv hwTj

lemma chartTransition_injOn_chartOverlap (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n) :
    Set.InjOn (ct 𝒟 i j) (cOvl 𝒟 i j) := by
  classical
  let ei := extChartAt 𝓘(ℂ) (𝒟.center i)
  let ej := extChartAt 𝓘(ℂ) (𝒟.center j)
  intro z₁ hz₁ z₂ hz₂ heq
  have hsrc_j : ei.symm z₁ ∈ ej.source :=
    𝒟.inner_subset_chart_source j
      (CechDolbeaultLocal.chartOverlap_symm_mem_innerDisk_right hz₁)
  have hleft₁ : ej.symm (ct 𝒟 i j z₁) = ei.symm z₁ := by
    simp only [CechDolbeaultLocal.chartTransition]
    exact ej.left_inv hsrc_j
  have hleft₂ : ej.symm (ct 𝒟 i j z₂) = ei.symm z₂ := by
    have hsrc_j₂ : ei.symm z₂ ∈ ej.source :=
      𝒟.inner_subset_chart_source j
        (CechDolbeaultLocal.chartOverlap_symm_mem_innerDisk_right hz₂)
    simp only [CechDolbeaultLocal.chartTransition]
    exact ej.left_inv hsrc_j₂
  have hsymm : ei.symm z₁ = ei.symm z₂ := by
    rw [← hleft₁, ← hleft₂, heq]
  have hzT₁ : z₁ ∈ ei.target := CechDolbeaultLocal.chartTarget_subset_target i hz₁.1
  have hzT₂ : z₂ ∈ ei.target := CechDolbeaultLocal.chartTarget_subset_target i hz₂.1
  calc z₁ = ei (ei.symm z₁) := (ei.right_inv hzT₁).symm
    _ = ei (ei.symm z₂) := by rw [hsymm]
    _ = z₂ := ei.right_inv hzT₂

lemma chartCoeffData_tsupport_subset_image_overlap (𝒟 : ChartDiskCover X)
    (i j : Fin 𝒟.n) (g : LocalData 𝒟 i) (hgsupp : tsupport g.toFun ⊆ cOvl 𝒟 i j) :
    tsupport (chartCoeffData 𝒟 i j g hgsupp).toFun ⊆ ct 𝒟 i j '' cOvl 𝒟 i j := by
  classical
  let ei := extChartAt 𝓘(ℂ) (𝒟.center i)
  let ej := extChartAt 𝓘(ℂ) (𝒟.center j)
  let K : Set X := ei.symm '' tsupport g.toFun
  have hsupp_sub_target : tsupport g.toFun ⊆ ei.target := by
    intro z hz
    exact CechDolbeaultLocal.chartTarget_subset_target i
      (CechDolbeaultLocal.chartOverlap_mem_chartTarget_left (hgsupp hz))
  have hKcompact : IsCompact K :=
    (g.toFun_mem.2.1.isCompact).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := 𝓘(ℂ)) (𝒟.center i)).mono hsupp_sub_target)
  have hKinner : K ⊆ ((𝒟.innerDisk j : Opens X) : Set X) := by
    rintro x ⟨z, hz, rfl⟩
    exact (CechDolbeaultLocal.chartOverlap_symm_mem_innerDisk_right (hgsupp hz))
  let K' : Set ℂ := ej '' K
  have hK'compact : IsCompact K' := by
    refine hKcompact.image_of_continuousOn ?_
    exact (continuousOn_extChartAt (I := 𝓘(ℂ)) (𝒟.center j)).mono
      ((hKinner.trans (fun x hx => 𝒟.inner_subset_chart_source j hx)))
  have hK'image : K' ⊆ ct 𝒟 i j '' cOvl 𝒟 i j := by
    rintro w ⟨x, hxK, rfl⟩
    rcases hxK with ⟨z, hz, rfl⟩
    exact ⟨z, hgsupp hz, rfl⟩
  have hsupp_sub_K' : Function.support (chartCoeffData 𝒟 i j g hgsupp).toFun ⊆ K' := by
    intro w hw
    have hraw_ne : CechDolbeaultLocal.rawCoeff 𝒟 i j g.toFun w ≠ 0 := by
      intro h0
      apply hw
      rw [chartCoeffData_toFun]
      unfold CechDolbeaultLocal.chartCoeff
      rw [h0, mul_zero]
    have hcond : w ∈ ej.target ∧ ej.symm w ∈ ei.source := by
      by_contra hnot
      exact hraw_ne (by
        unfold CechDolbeaultLocal.rawCoeff
        rw [if_neg hnot])
    have hval := rawCoeff_apply_of_mem 𝒟 i j g.toFun hcond.1 hcond.2
    rw [hval] at hraw_ne
    have hgz : g.toFun (ct 𝒟 j i w) ≠ 0 := (mul_ne_zero_iff.mp hraw_ne).1
    let x := ej.symm w
    have hxK : x ∈ K := by
      refine ⟨ct 𝒟 j i w, subset_tsupport g.toFun hgz, ?_⟩
      have hzc : ct 𝒟 j i w = ei x := rfl
      rw [hzc, ei.left_inv hcond.2]
    refine ⟨x, hxK, ?_⟩
    exact ej.right_inv hcond.1
  exact (closure_minimal hsupp_sub_K' hK'compact.isClosed).trans hK'image

lemma chartCoeffData_apply_chartTransition (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n)
    (g : LocalData 𝒟 i) (hgsupp : tsupport g.toFun ⊆ cOvl 𝒟 i j) {w : ℂ}
    (hw : w ∈ cOvl 𝒟 i j) :
    (chartCoeffData 𝒟 i j g hgsupp).toFun (ct 𝒟 i j w) =
      g.toFun w / starRingEnd ℂ (deriv (ct 𝒟 i j) w) := by
  classical
  let ei := extChartAt 𝓘(ℂ) (𝒟.center i)
  let ej := extChartAt 𝓘(ℂ) (𝒟.center j)
  have hwTi : w ∈ ei.target := CechDolbeaultLocal.chartTarget_subset_target i hw.1
  have hxinner_j : ei.symm w ∈ ((𝒟.innerDisk j : Opens X) : Set X) :=
    CechDolbeaultLocal.chartOverlap_symm_mem_innerDisk_right hw
  have hxsrc_j := 𝒟.inner_subset_chart_source j hxinner_j
  have hxsrc_i : ei.symm w ∈ ei.source := ei.map_target hwTi
  have hzTj : ct 𝒟 i j w ∈ cTgt 𝒟 j :=
    CechDolbeaultLocal.chartTransition_mem_chartTarget i j hw
  have hzT : ct 𝒟 i j w ∈ ej.target :=
    CechDolbeaultLocal.chartTarget_subset_target j hzTj
  have hcond2 : ej.symm (ct 𝒟 i j w) ∈ ei.source := by
    have hsym : ej.symm (ct 𝒟 i j w) = ei.symm w := by
      simp only [CechDolbeaultLocal.chartTransition]
      exact ej.left_inv hxsrc_j
    rw [hsym]
    exact hxsrc_i
  have hτji : ct 𝒟 j i (ct 𝒟 i j w) = w := by
    simp only [CechDolbeaultLocal.chartTransition]
    rw [ej.left_inv hxsrc_j]
    exact ei.right_inv hwTi
  have hprod : deriv (ct 𝒟 j i) (ct 𝒟 i j w) * deriv (ct 𝒟 i j) w = 1 := by
    have h := CechDolbeaultLocal.deriv_chartTransition_comp (𝒟 := 𝒟)
      (i := i) (j := j) (k := i) hw hxsrc_i
    rw [CechDolbeaultLocal.deriv_chartTransition_self 𝒟 i hwTi] at h
    exact h.symm
  have hinv : deriv (ct 𝒟 j i) (ct 𝒟 i j w) = (deriv (ct 𝒟 i j) w)⁻¹ :=
    eq_inv_of_mul_eq_one_left hprod
  have hstar_inv : starRingEnd ℂ (deriv (ct 𝒟 j i) (ct 𝒟 i j w)) =
      (starRingEnd ℂ (deriv (ct 𝒟 i j) w))⁻¹ := by
    rw [hinv]
    exact map_inv₀ (starRingEnd ℂ) (deriv (ct 𝒟 i j) w)
  rw [chartCoeffData_toFun,
    chartCoeff_apply_of_mem_chartTarget 𝒟 i j g.toFun hzTj]
  have hraw := rawCoeff_apply_of_mem 𝒟 i j g.toFun hzT hcond2
  rw [hraw, hτji, hstar_inv, div_eq_mul_inv]

lemma chartTransition_analyticAt_overlap (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n)
    {w : ℂ} (hw : w ∈ cOvl 𝒟 i j) :
    AnalyticAt ℂ (ct 𝒟 i j) w :=
  CechDolbeaultLocal.analyticAt_chartTransition i j hw

lemma chartTransition_deriv_ne_zero_overlap (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n)
    {w : ℂ} (hw : w ∈ cOvl 𝒟 i j) :
    deriv (ct 𝒟 i j) w ≠ 0 :=
  CechDolbeaultLocal.deriv_chartTransition_ne_zero i j hw

private lemma det_smul_one_complex (a : ℂ) :
    ((a • (1 : ℂ →L[ℝ] ℂ)).det) = Complex.normSq a := by
  rw [← Complex.restrictScalars_toSpanSingleton a]
  change LinearMap.det
    ((ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ a) : ℂ →L[ℝ] ℂ) :
      ℂ →ₗ[ℝ] ℂ) = Complex.normSq a
  rw [show ((ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ a) : ℂ →L[ℝ] ℂ) :
      ℂ →ₗ[ℝ] ℂ) =
      ((ContinuousLinearMap.toSpanSingleton ℂ a : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ from rfl]
  rw [LinearMap.det_restrictScalars]
  have hdetC : ((ContinuousLinearMap.toSpanSingleton ℂ a : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).det = a := by
    change (ContinuousLinearMap.toSpanSingleton ℂ a : ℂ →L[ℂ] ℂ).det = a
    exact ContinuousLinearMap.det_toSpanSingleton a
  rw [hdetC, Algebra.norm_complex_apply]

private lemma starRingEnd_mul_self_normSq (z : ℂ) :
    starRingEnd ℂ z * z = ((Complex.normSq z : ℝ) : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self]

private lemma abs_det_fderiv_complex (f : ℂ → ℂ) {x : ℂ} (hf : DifferentiableAt ℂ f x) :
    |(fderiv ℝ f x).det| = ‖deriv f x‖ ^ 2 := by
  have hderiv : HasDerivAt f (deriv f x) x := hf.hasDerivAt
  have hfd : HasFDerivAt f ((deriv f x) • (1 : ℂ →L[ℝ] ℂ)) x :=
    hderiv.complexToReal_fderiv
  rw [hfd.fderiv, det_smul_one_complex, Complex.normSq_eq_norm_sq]
  exact abs_of_nonneg (sq_nonneg _)

/-- Change of variables along a chart transition, with the Jacobian weight. -/
lemma integral_chartTransition (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n) (φ : ℂ → ℂ)
    (hφ : tsupport φ ⊆ ct 𝒟 i j '' cOvl 𝒟 i j) :
    ∫ w in cTgt 𝒟 j, φ w =
      ∫ w in cOvl 𝒟 i j,
        |(fderiv ℝ (ct 𝒟 i j) w).det| • φ (ct 𝒟 i j w) := by
  classical
  let D := cOvl 𝒟 i j
  let f := ct 𝒟 i j
  have hDopen : IsOpen D := CechDolbeaultLocal.isOpen_chartOverlap 𝒟 i j
  have hsub : f '' D ⊆ cTgt 𝒟 j := by
    intro w hw
    have hw' : w ∈ cOvl 𝒟 j i := by
      rw [← chartTransition_image_chartOverlap 𝒟 i j]
      exact hw
    exact hw'.1
  have hzero : ∀ x ∈ cTgt 𝒟 j \ f '' D, φ x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact hx.2 (hφ hmem)
  have h1 : ∫ w in cTgt 𝒟 j, φ w = ∫ w in f '' D, φ w :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      ((CechDolbeaultLocal.isOpen_chartTarget 𝒟 j).measurableSet) hsub hzero
  rw [h1]
  refine MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) (f := f) (f' := fun w => fderiv ℝ f w) (s := D)
    hDopen.measurableSet ?_ ?_ φ
  · intro w hw
    have hdiff : DifferentiableAt ℝ f w :=
      ((chartTransition_analyticAt_overlap 𝒟 i j hw).differentiableAt).restrictScalars ℝ
    exact hdiff.hasFDerivAt.hasFDerivWithinAt
  · exact chartTransition_injOn_chartOverlap 𝒟 i j

lemma localFunctional_chartCoeffData [CompactSpace X] (𝒟 : ChartDiskCover X)
    (i j : Fin 𝒟.n)
    (lam : RiemannSurface.Sheaf.CechH1
      (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ)
    (g : LocalData 𝒟 i) (hgsupp : tsupport g.toFun ⊆ cOvl 𝒟 i j) :
    localFunctional 𝒟 i lam g.toFun =
      localFunctional 𝒟 j lam (chartCoeffData 𝒟 i j g hgsupp).toFun := by
  rw [localFunctional_apply_localData, localFunctional_apply_localData]
  rw [localClass_eq_chartCoeffData 𝒟 i j g hgsupp]

private lemma cotangent_algebra (a z g : ℂ) (hz : z ≠ 0) :
    ((Complex.normSq z : ℝ) : ℂ) * (a * (g / starRingEnd ℂ z)) = (a * z) * g := by
  have hstar : starRingEnd ℂ z ≠ 0 := by
    intro h0
    apply hz
    have h := congrArg (starRingEnd ℂ) h0
    simpa using h
  rw [Complex.normSq_eq_conj_mul_self]
  field_simp [hstar]

/-- On an overlap, the local Weyl representatives of the two chart readings satisfy the
cotangent transition law. -/
lemma weylFunction_transition_eqOn [CompactSpace X] (𝒟 : ChartDiskCover X)
    (lam : RiemannSurface.Sheaf.CechH1
      (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ)
    (i j : Fin 𝒟.n) :
    Set.EqOn (weylFunction 𝒟 i lam)
      (fun w => weylFunction 𝒟 j lam (ct 𝒟 i j w) * deriv (ct 𝒟 i j) w)
      (cOvl 𝒟 i j) := by
  classical
  let D := cOvl 𝒟 i j
  have hDopen : IsOpen D := CechDolbeaultLocal.isOpen_chartOverlap 𝒟 i j
  have hFholo : DifferentiableOn ℂ (weylFunction 𝒟 i lam) D :=
    (weylFunction_differentiableOn 𝒟 i lam).mono (fun w hw => hw.1)
  have hGholo : DifferentiableOn ℂ
      (fun w => weylFunction 𝒟 j lam (ct 𝒟 i j w) * deriv (ct 𝒟 i j) w) D := by
    intro w hw
    have hτ : DifferentiableAt ℂ (ct 𝒟 i j) w :=
      (chartTransition_analyticAt_overlap 𝒟 i j hw).differentiableAt
    have hτ_mem : ct 𝒟 i j w ∈ cTgt 𝒟 j :=
      CechDolbeaultLocal.chartTransition_mem_chartTarget i j hw
    have hwj : DifferentiableAt ℂ (weylFunction 𝒟 j lam) (ct 𝒟 i j w) :=
      (weylFunction_differentiableOn 𝒟 j lam).differentiableAt
        ((CechDolbeaultLocal.isOpen_chartTarget 𝒟 j).mem_nhds hτ_mem)
    have hderiv : DifferentiableAt ℂ (deriv (ct 𝒟 i j)) w :=
      (chartTransition_analyticAt_overlap 𝒟 i j hw).deriv.differentiableAt
    exact ((hwj.comp w hτ).mul hderiv).differentiableWithinAt
  apply PlanarWeyl.holo_eq_of_integral_eq hDopen hFholo hGholo
  intro g hg hgc hgD
  have hgT : tsupport g ⊆ cTgt 𝒟 i := hgD.trans (fun w hw => hw.1)
  let gData : LocalData 𝒟 i := LocalData.ofFun 𝒟 i hg hgc hgT
  have hgData_toFun : gData.toFun = g := rfl
  have hleft_eq : ∫ z in D, weylFunction 𝒟 i lam z * g z =
      localFunctional 𝒟 i lam g := by
    have hrep := weylFunction_rep 𝒟 i lam g hg hgc hgT
    have hciD : ∫ z in cTgt 𝒟 i, weylFunction 𝒟 i lam z * g z =
        ∫ z in D, weylFunction 𝒟 i lam z * g z := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        ((CechDolbeaultLocal.isOpen_chartTarget 𝒟 i).measurableSet)
        (fun z hz => hz.1) ?_
      intro z hz
      have hgz : g z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        exact hz.2 (hgD hmem)
      simp [hgz]
    rw [← hciD]
    exact hrep.symm
  let g' : LocalData 𝒟 j := chartCoeffData 𝒟 i j gData hgD
  have hfun_eq : localFunctional 𝒟 j lam g'.toFun =
      localFunctional 𝒟 i lam g := by
    have h := localFunctional_chartCoeffData 𝒟 i j lam gData hgD
    simpa [g', hgData_toFun] using h.symm
  have hrepj := weylFunction_rep 𝒟 j lam g'.toFun
    g'.toFun_mem.1 g'.toFun_mem.2.1 g'.toFun_mem.2.2
  have hφsupp : tsupport (fun w => weylFunction 𝒟 j lam w * g'.toFun w) ⊆
      ct 𝒟 i j '' D := by
    have h1 : tsupport (fun w => weylFunction 𝒟 j lam w * g'.toFun w) ⊆
        tsupport g'.toFun := tsupport_mul_subset_right
    exact h1.trans (chartCoeffData_tsupport_subset_image_overlap 𝒟 i j gData hgD)
  have hint := integral_chartTransition 𝒟 i j
    (fun w => weylFunction 𝒟 j lam w * g'.toFun w) hφsupp
  have hpoint : ∀ w ∈ D,
      |(fderiv ℝ (ct 𝒟 i j) w).det| •
          (weylFunction 𝒟 j lam (ct 𝒟 i j w) * g'.toFun (ct 𝒟 i j w)) =
        (weylFunction 𝒟 j lam (ct 𝒟 i j w) * deriv (ct 𝒟 i j) w) * g w := by
    intro w hw
    have hdet := abs_det_fderiv_complex (ct 𝒟 i j)
      (chartTransition_analyticAt_overlap 𝒟 i j hw).differentiableAt
    have hg'val := chartCoeffData_apply_chartTransition 𝒟 i j gData hgD hw
    have hg'val' : g'.toFun (ct 𝒟 i j w) =
        g w / starRingEnd ℂ (deriv (ct 𝒟 i j) w) := by
      simpa [g', hgData_toFun] using hg'val
    have hnz := chartTransition_deriv_ne_zero_overlap 𝒟 i j hw
    have hstar_ne : starRingEnd ℂ (deriv (ct 𝒟 i j) w) ≠ 0 := by
      intro h0
      apply hnz
      have h := congrArg (starRingEnd ℂ) h0
      simpa using h
    rw [hdet, hg'val']
    rw [← Complex.normSq_eq_norm_sq, RCLike.real_smul_eq_coe_mul]
    exact cotangent_algebra (weylFunction 𝒟 j lam (ct 𝒟 i j w))
      (deriv (ct 𝒟 i j) w) (g w) hnz
  have hright : ∫ z in D,
        (weylFunction 𝒟 j lam (ct 𝒟 i j z) * deriv (ct 𝒟 i j) z) * g z =
      localFunctional 𝒟 j lam g'.toFun := by
    have hcongr : ∫ z in D,
          (weylFunction 𝒟 j lam (ct 𝒟 i j z) * deriv (ct 𝒟 i j) z) * g z =
        ∫ z in D, |(fderiv ℝ (ct 𝒟 i j) z).det| •
          (weylFunction 𝒟 j lam (ct 𝒟 i j z) * g'.toFun (ct 𝒟 i j z)) := by
      apply setIntegral_congr_fun hDopen.measurableSet
      intro z hz
      exact (hpoint z hz).symm
    rw [hcongr, ← hint]
    exact hrepj.symm
  rw [hleft_eq, hright, hfun_eq]

private lemma continuous_mul_of_differentiableOn {D : Set ℂ} (hD : IsOpen D)
    {h g : ℂ → ℂ} (hh : DifferentiableOn ℂ h D) (hg : Continuous g)
    (hgs : tsupport g ⊆ D) :
    Continuous (fun z => h z * g z) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport g
  · have hxmem : x ∈ D := hgs hx
    exact (hh.continuousOn.continuousAt (hD.mem_nhds hxmem)).mul hg.continuousAt
  · have hmem : (tsupport g)ᶜ ∈ 𝓝 x :=
      (isClosed_tsupport g).isOpen_compl.mem_nhds hx
    have hev : (fun z => h z * g z) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [hmem] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
    have hconst : ContinuousAt (fun _ : ℂ => (0 : ℂ)) x := continuousAt_const
    exact hconst.congr_of_eventuallyEq hev

private lemma integrable_mul_of_differentiableOn {D : Set ℂ} (hD : IsOpen D)
    {h g : ℂ → ℂ} (hh : DifferentiableOn ℂ h D)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ D) :
    Integrable (fun z => h z * g z) volume := by
  have hcont : Continuous (fun z => h z * g z) :=
    continuous_mul_of_differentiableOn hD hh hg.continuous hgs
  have hcomp : HasCompactSupport (fun z => h z * g z) :=
    HasCompactSupport.intro (K := tsupport g) hgc (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx])
  exact hcont.integrable_of_hasCompactSupport hcomp

lemma eq_weylFunction_on_chartTarget [CompactSpace X] (𝒟 : ChartDiskCover X)
    (i : Fin 𝒟.n)
    (lam : RiemannSurface.Sheaf.CechH1
      (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (chartTarget 𝒟 i))
    (hrep : ∀ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ chartTarget 𝒟 i →
      localFunctional 𝒟 i lam g = ∫ z in chartTarget 𝒟 i, h z * g z) :
    Set.EqOn h (weylFunction 𝒟 i lam) (chartTarget 𝒟 i) := by
  have hDopen : IsOpen (chartTarget 𝒟 i) :=
    CechDolbeaultLocal.isOpen_chartTarget 𝒟 i
  apply PlanarWeyl.holo_eq_of_integral_eq hDopen hh
    (weylFunction_differentiableOn 𝒟 i lam)
  intro g hg hgc hgD
  rw [← hrep g hg hgc hgD, weylFunction_rep 𝒟 i lam g hg hgc hgD]

lemma weylFunction_add_eqOn [CompactSpace X] (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n)
    (lam mu : RiemannSurface.Sheaf.CechH1
      (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ) :
    Set.EqOn (fun z => weylFunction 𝒟 i lam z + weylFunction 𝒟 i mu z)
      (weylFunction 𝒟 i (lam + mu)) (chartTarget 𝒟 i) := by
  classical
  apply eq_weylFunction_on_chartTarget 𝒟 i (lam + mu)
  · exact (weylFunction_differentiableOn 𝒟 i lam).add
      (weylFunction_differentiableOn 𝒟 i mu)
  · intro g hg hgc hgs
    let gData : LocalData 𝒟 i := LocalData.ofFun 𝒟 i hg hgc hgs
    have h1 : localFunctional 𝒟 i (lam + mu) g =
        (lam + mu) (RiemannSurface.CechBound.jBdd 𝒟 (localClass 𝒟 i gData)) := by
      exact localFunctional_apply_localData 𝒟 i (lam + mu) gData
    have h2 : localFunctional 𝒟 i lam g =
        lam (RiemannSurface.CechBound.jBdd 𝒟 (localClass 𝒟 i gData)) := by
      exact localFunctional_apply_localData 𝒟 i lam gData
    have h3 : localFunctional 𝒟 i mu g =
        mu (RiemannSurface.CechBound.jBdd 𝒟 (localClass 𝒟 i gData)) := by
      exact localFunctional_apply_localData 𝒟 i mu gData
    have hsum : localFunctional 𝒟 i (lam + mu) g =
        localFunctional 𝒟 i lam g + localFunctional 𝒟 i mu g := by
      rw [h1, h2, h3, LinearMap.add_apply]
    rw [hsum, weylFunction_rep 𝒟 i lam g hg hgc hgs,
      weylFunction_rep 𝒟 i mu g hg hgc hgs]
    have hint1 : IntegrableOn (fun z => weylFunction 𝒟 i lam z * g z)
        (chartTarget 𝒟 i) volume :=
      (integrable_mul_of_differentiableOn (CechDolbeaultLocal.isOpen_chartTarget 𝒟 i)
        (weylFunction_differentiableOn 𝒟 i lam) hg hgc hgs).integrableOn
    have hint2 : IntegrableOn (fun z => weylFunction 𝒟 i mu z * g z)
        (chartTarget 𝒟 i) volume :=
      (integrable_mul_of_differentiableOn (CechDolbeaultLocal.isOpen_chartTarget 𝒟 i)
        (weylFunction_differentiableOn 𝒟 i mu) hg hgc hgs).integrableOn
    rw [← integral_add hint1 hint2]
    congr 1
    funext z
    ring

lemma weylFunction_smul_eqOn [CompactSpace X] (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n)
    (c : ℂ)
    (lam : RiemannSurface.Sheaf.CechH1
      (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ) :
    Set.EqOn (fun z => c * weylFunction 𝒟 i lam z)
      (weylFunction 𝒟 i (c • lam)) (chartTarget 𝒟 i) := by
  classical
  apply eq_weylFunction_on_chartTarget 𝒟 i (c • lam)
  · exact (differentiableOn_const (c := c)).mul (weylFunction_differentiableOn 𝒟 i lam)
  · intro g hg hgc hgs
    let gData : LocalData 𝒟 i := LocalData.ofFun 𝒟 i hg hgc hgs
    have h1 : localFunctional 𝒟 i (c • lam) g =
        (c • lam) (RiemannSurface.CechBound.jBdd 𝒟 (localClass 𝒟 i gData)) := by
      exact localFunctional_apply_localData 𝒟 i (c • lam) gData
    have h2 : localFunctional 𝒟 i lam g =
        lam (RiemannSurface.CechBound.jBdd 𝒟 (localClass 𝒟 i gData)) := by
      exact localFunctional_apply_localData 𝒟 i lam gData
    have hsmul : localFunctional 𝒟 i (c • lam) g =
        c * localFunctional 𝒟 i lam g := by
      rw [h1, h2, LinearMap.smul_apply, smul_eq_mul]
    rw [hsmul, weylFunction_rep 𝒟 i lam g hg hgc hgs]
    rw [← integral_const_mul c (fun z => weylFunction 𝒟 i lam z * g z)]
    congr 1
    funext z
    simp [mul_assoc]

end OverlapComparison
/-! ## The injection `(Ȟ¹(O_X))^* → H⁰(X, Ω¹_X)` -/

section DualToHolo

/-- The chart coefficient function on the chart target `i`, extended by zero off the target. -/
noncomputable def holoCoeff [CompactSpace X] (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n)
    (lam : RiemannSurface.Sheaf.CechH1
      (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ) :
    ℂ → ℂ := by
  classical
  exact fun z => if z ∈ RiemannSurface.chartTarget 𝒟 i then weylFunction 𝒟 i lam z else 0

lemma holoCoeff_apply_of_mem [CompactSpace X] (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n)
    (lam : RiemannSurface.Sheaf.CechH1
      (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ)
    {z : ℂ} (hz : z ∈ RiemannSurface.chartTarget 𝒟 i) :
    holoCoeff 𝒟 i lam z = weylFunction 𝒟 i lam z := by
  classical
  simp [holoCoeff, hz]

lemma holoCoeff_apply_of_notMem [CompactSpace X] (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n)
    (lam : RiemannSurface.Sheaf.CechH1
      (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ)
    {z : ℂ} (hz : z ∉ RiemannSurface.chartTarget 𝒟 i) :
    holoCoeff 𝒟 i lam z = 0 := by
  classical
  simp [holoCoeff, hz]

/-- The holomorphic `1`-form associated with a functional on the fixed-cover Čech `H¹`. -/
noncomputable def holoOneFormOf [CompactSpace X] (𝒟 : ChartDiskCover X)
    (lam : RiemannSurface.Sheaf.CechH1
      (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ) :
    HoloOneForm 𝒟 := by
  classical
  refine ⟨fun i => holoCoeff 𝒟 i lam, ?_, ?_, ?_⟩
  · intro i z hz
    have hopen : IsOpen (RiemannSurface.chartTarget 𝒟 i) :=
      CechDolbeaultLocal.isOpen_chartTarget 𝒟 i
    have hdiff : DifferentiableOn ℂ (weylFunction 𝒟 i lam)
        (RiemannSurface.chartTarget 𝒟 i) :=
      weylFunction_differentiableOn 𝒟 i lam
    have hanalytic : AnalyticAt ℂ (weylFunction 𝒟 i lam) z :=
      hdiff.analyticAt (hopen.mem_nhds hz)
    have hev : holoCoeff 𝒟 i lam =ᶠ[𝓝 z] weylFunction 𝒟 i lam := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact holoCoeff_apply_of_mem 𝒟 i lam hw
    exact hanalytic.congr hev.symm
  · intro i j z hz
    have hz' : z ∈ cOvl 𝒟 i j := hz
    have hzT : z ∈ RiemannSurface.chartTarget 𝒟 i := hz.1
    have hτT : RiemannSurface.chartTransition 𝒟 i j z ∈
        RiemannSurface.chartTarget 𝒟 j :=
      CechDolbeaultLocal.chartTransition_mem_chartTarget i j hz'
    change holoCoeff 𝒟 i lam z =
      holoCoeff 𝒟 j lam (RiemannSurface.chartTransition 𝒟 i j z) *
        deriv (RiemannSurface.chartTransition 𝒟 i j) z
    rw [holoCoeff_apply_of_mem 𝒟 i lam hzT,
      holoCoeff_apply_of_mem 𝒟 j lam hτT]
    exact weylFunction_transition_eqOn 𝒟 lam i j hz'
  · intro i z hz
    exact holoCoeff_apply_of_notMem 𝒟 i lam hz

lemma coeff_holoOneFormOf [CompactSpace X] (𝒟 : ChartDiskCover X)
    (lam : RiemannSurface.Sheaf.CechH1
      (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ)
    (i : Fin 𝒟.n) :
    HoloOneForm.coeff (holoOneFormOf 𝒟 lam) i = holoCoeff 𝒟 i lam := rfl

/-- The linear map from the dual of the fixed-cover holomorphic Čech `H¹` into the space of
holomorphic `1`-forms. -/
noncomputable def dualToHolo [CompactSpace X] (𝒟 : ChartDiskCover X) :
    (RiemannSurface.Sheaf.CechH1
      (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover →ₗ[ℂ] ℂ) →ₗ[ℂ]
      HoloOneForm 𝒟 where
  toFun := holoOneFormOf 𝒟
  map_add' lam mu := by
    apply HoloOneForm.ext
    intro i
    funext z
    rw [HoloOneForm.coeff_add, coeff_holoOneFormOf, coeff_holoOneFormOf,
      coeff_holoOneFormOf]
    change holoCoeff 𝒟 i (lam + mu) z =
      holoCoeff 𝒟 i lam z + holoCoeff 𝒟 i mu z
    by_cases hz : z ∈ RiemannSurface.chartTarget 𝒟 i
    · rw [holoCoeff_apply_of_mem 𝒟 i lam hz,
        holoCoeff_apply_of_mem 𝒟 i mu hz,
        holoCoeff_apply_of_mem 𝒟 i (lam + mu) hz]
      exact (weylFunction_add_eqOn 𝒟 i lam mu hz).symm
    · rw [holoCoeff_apply_of_notMem 𝒟 i lam hz,
        holoCoeff_apply_of_notMem 𝒟 i mu hz,
        holoCoeff_apply_of_notMem 𝒟 i (lam + mu) hz]
      simp
  map_smul' c lam := by
    apply HoloOneForm.ext
    intro i
    funext z
    rw [HoloOneForm.coeff_smul, coeff_holoOneFormOf, coeff_holoOneFormOf]
    change holoCoeff 𝒟 i (c • lam) z = c * holoCoeff 𝒟 i lam z
    by_cases hz : z ∈ RiemannSurface.chartTarget 𝒟 i
    · rw [holoCoeff_apply_of_mem 𝒟 i lam hz,
        holoCoeff_apply_of_mem 𝒟 i (c • lam) hz]
      exact (weylFunction_smul_eqOn 𝒟 i c lam hz).symm
    · rw [holoCoeff_apply_of_notMem 𝒟 i lam hz,
        holoCoeff_apply_of_notMem 𝒟 i (c • lam) hz]
      simp

theorem dualToHolo_injective [CompactSpace X] (𝒟 : ChartDiskCover X) :
    Function.Injective (dualToHolo 𝒟) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro lam hlam
  have hcoeff : ∀ i : Fin 𝒟.n, holoCoeff 𝒟 i lam = 0 := by
    intro i
    have h := congrArg (fun η : HoloOneForm 𝒟 => HoloOneForm.coeff η i) hlam
    simpa [dualToHolo, coeff_holoOneFormOf] using h
  have hweyl_zero : ∀ (i : Fin 𝒟.n) (z : ℂ),
      z ∈ RiemannSurface.chartTarget 𝒟 i → weylFunction 𝒟 i lam z = 0 := by
    intro i z hz
    have h0 : holoCoeff 𝒟 i lam z = 0 := by
      have := congrFun (hcoeff i) z
      simpa using this
    rwa [holoCoeff_apply_of_mem 𝒟 i lam hz] at h0
  have hlam_local : ∀ (i : Fin 𝒟.n) (g : LocalData 𝒟 i),
      lam (RiemannSurface.CechBound.jBdd 𝒟 (localClass 𝒟 i g)) = 0 := by
    intro i g
    rw [← localFunctional_apply_localData 𝒟 i lam g]
    rw [weylFunction_rep 𝒟 i lam g.toFun g.toFun_mem.1 g.toFun_mem.2.1
      (show tsupport g.toFun ⊆ RiemannSurface.chartTarget 𝒟 i from g.toFun_mem.2.2)]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro z hz
    rw [hweyl_zero i z hz, zero_mul]
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy⟩ := RiemannSurface.CechBound.jBdd_surjective 𝒟 x
  rw [← hy]
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective
    (p := LinearMap.range (deltaBdd 𝒟).toLinearMap) y
  rw [← hc]
  change lam (RiemannSurface.CechBound.jBdd 𝒟 (h1BddMk 𝒟 c)) = 0
  obtain ⟨ρ, hspan⟩ := CechDolbeaultLocal.exists_localClass_spanning 𝒟 c
  calc
    lam (RiemannSurface.CechBound.jBdd 𝒟 (h1BddMk 𝒟 c))
        = lam (RiemannSurface.CechBound.jBdd 𝒟
            (∑ k : Fin 𝒟.n, localClass 𝒟 k (CechDolbeaultLocal.spanDataLocal 𝒟 ρ c k))) := by
          rw [hspan]
    _ = lam (∑ k : Fin 𝒟.n,
          RiemannSurface.CechBound.jBdd 𝒟
            (localClass 𝒟 k (CechDolbeaultLocal.spanDataLocal 𝒟 ρ c k))) := by
          rw [map_sum]
    _ = ∑ k : Fin 𝒟.n, lam (RiemannSurface.CechBound.jBdd 𝒟
          (localClass 𝒟 k (CechDolbeaultLocal.spanDataLocal 𝒟 ρ c k))) := by
          rw [map_sum]
    _ = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          exact hlam_local k (CechDolbeaultLocal.spanDataLocal 𝒟 ρ c k)

end DualToHolo
end ChartCoefficientComparisons

/-! ## Finite-dimensionality of the space of holomorphic `1`-forms -/

section AlgebraicFiniteness

open RiemannSurface.MeroField
open AlgebraicCurve

variable [CompactSpace X] [ConnectedSpace X]

private lemma sd_deriv_chartTransition_aux_ne_zero (P Q : X) {w : ℂ}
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
  have hτa : AnalyticAt ℂ τ w :=
    CechDolbeaultLocal.analyticAt_chartTransition_aux P Q hw hx
  have hσa : AnalyticAt ℂ σ (τ w) := by
    refine CechDolbeaultLocal.analyticAt_chartTransition_aux Q P hτw_tgt ?_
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

private lemma sd_ratioCoeff_eq_on_overlap_of_regular (𝒟 : ChartDiskCover X)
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


private lemma sd_ratioTotal_eventuallyEq_chart (𝒟 : ChartDiskCover X) (c₀ t : MeroField X)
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
  have heq := sd_ratioCoeff_eq_on_overlap_of_regular 𝒟 c₀ t η hzov hreg'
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


private lemma sd_orderAt_ratioMeroField_eq (𝒟 : ChartDiskCover X) (c₀ t : MeroField X)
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
  have hev := sd_ratioTotal_eventuallyEq_chart 𝒟 c₀ t η i hP (P := P)
  have h2 : meromorphicOrderAt (fun z : ℂ => ratioTotal 𝒟 c₀ t η ((φ P).symm z)) (ctr P) =
      meromorphicOrderAt (fun z : ℂ => ratioCoeff 𝒟 c₀ t η i (σ z)) (ctr P) :=
    meromorphicOrderAt_congr hev
  have hσ : AnalyticAt ℂ σ (ctr P) := by
    refine CechDolbeaultLocal.analyticAt_chartTransition_aux (𝒟.center i) P
      (mem_extChartAt_target P) ?_
    have hQ : (φ P).symm (ctr P) = P := extChartAt_to_inv (I := 𝓘(ℂ)) P
    rw [hQ]
    exact 𝒟.inner_subset_chart_source i hP
  have hσderiv : deriv σ (ctr P) ≠ 0 := by
    refine sd_deriv_chartTransition_aux_ne_zero (𝒟.center i) P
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

private lemma sd_meromorphicOrderAt_ratioCoeff_eq (𝒟 : ChartDiskCover X)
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


lemma ratioMeroField_mem (𝒟 : ChartDiskCover X) (c₀ t : MeroField X)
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
      sd_orderAt_ratioMeroField_eq 𝒟 c₀ t η i hPi
    have hratio_eq : meromorphicOrderAt (ratioCoeff 𝒟 c₀ t η i) z0 =
        meromorphicOrderAt (η.coeff i) z0 - ((v.ordDifferential ω₀ : ℤ) : WithTop ℤ) :=
      sd_meromorphicOrderAt_ratioCoeff_eq 𝒟 c₀ t hω₀ hc₀ ht η i hPi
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


noncomputable def sdRatioMap (𝒟 : ChartDiskCover X) (c₀ t : MeroField X)
    {ω₀ : Ω[MeroField X⁄ℂ]} (hω₀ : ω₀ ≠ 0)
    (hc₀ : c₀ • KaehlerDifferential.D ℂ (MeroField X) t = ω₀)
    (ht : Transcendental ℂ t) :
    HoloOneForm 𝒟 →ₗ[ℂ] riemannRochSpace (canonicalDivisorOf hω₀) where
  toFun η := ⟨ratioMeroField 𝒟 c₀ t η,
    ratioMeroField_mem 𝒟 c₀ t hω₀ hc₀ ht η⟩
  map_add' η ξ := Subtype.ext (ratioMeroField_add 𝒟 c₀ t η ξ)
  map_smul' c η := Subtype.ext (ratioMeroField_smul 𝒟 c₀ t c η)

theorem finiteDimensional_holoOneForm (𝒟 : ChartDiskCover X) :
    FiniteDimensional ℂ (HoloOneForm 𝒟) := by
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
  let Φ := sdRatioMap 𝒟 c₀ t hω₀ hc₀ ht
  have hker : ∀ η : HoloOneForm 𝒟, Φ η = 0 → η = 0 := by
    intro η hη
    have hf0 : ratioMeroField 𝒟 c₀ t η = 0 := by
      have hval := congrArg Subtype.val hη
      simpa [Φ, sdRatioMap] using hval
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
      have hord_eq := sd_orderAt_ratioMeroField_eq 𝒟 c₀ t η i hP
      have hratio_eq := sd_meromorphicOrderAt_ratioCoeff_eq 𝒟 c₀ t hω₀ hc₀ ht η i hP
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
  exact FiniteDimensional.of_injective Φ hinj

end AlgebraicFiniteness


/-! ## Main theorems: the analytic genus upper bound and its consequences -/

section MainTheorems

open RiemannSurface.MeroField
open RiemannSurface.AnalyticOD
open AlgebraicCurve

variable [CompactSpace X] [ConnectedSpace X]

/-- **Dimension upper bound for the fixed-cover holomorphic Čech `H¹`.**  The injection
`(Ȟ¹(O_X))^* ↪ H⁰(X, Ω¹_X)` and the algebraic bound for `H⁰(X, Ω¹_X)` give
`dim Ȟ¹(O_X) ≤ g_alg`. -/
theorem finrank_cechH1_le_genus (𝒟 : ChartDiskCover X) :
    Module.finrank ℂ
        (RiemannSurface.Sheaf.CechH1
          (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover) ≤
      AlgebraicCurve.genus ℂ (MeroField X) := by
  classical
  haveI : FiniteDimensional ℂ
      (RiemannSurface.Sheaf.CechH1
        (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover) :=
    RiemannSurface.CechBound.finiteDimensional_cechH1_holomorphic 𝒟
  haveI : FiniteDimensional ℂ (HoloOneForm 𝒟) := finiteDimensional_holoOneForm 𝒟
  haveI : FiniteDimensional ℂ
      (Module.Dual ℂ (RiemannSurface.Sheaf.CechH1
        (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover)) :=
    inferInstance
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := dualToHolo 𝒟) (dualToHolo_injective 𝒟)
  rw [Subspace.dual_finrank_eq] at hle
  exact hle.trans (HoloOneForm.finrank_le_genus 𝒟)

/-- The analytic genus is bounded above by the algebraic genus. -/
theorem analyticGenus_le_genus :
    RiemannSurface.AnalyticOD.analyticGenus (X := X) ≤
      AlgebraicCurve.genus ℂ (MeroField X) := by
  unfold RiemannSurface.AnalyticOD.analyticGenus
  rw [← RiemannSurface.CechBound.finrank_cechH1_eq_finrank_H1Bdd
    (X := X) (RiemannSurface.AnalyticOD.fixedChartDiskCover (X := X))]
  exact finrank_cechH1_le_genus (RiemannSurface.AnalyticOD.fixedChartDiskCover (X := X))

/-- **Unconditional genus identification** `analyticGenus X = genus`. -/
theorem analyticGenus_eq_genus :
    RiemannSurface.AnalyticOD.analyticGenus (X := X) =
      AlgebraicCurve.genus ℂ (MeroField X) :=
  RiemannSurface.MeroField.analyticGenus_eq_genus_of_le
    (X := X) (analyticGenus_le_genus (X := X))

/-- **Unconditional analytic Riemann--Roch** with the analytic genus, obtained by discharging
the genus-identification hypothesis of
`RiemannSurface.MeroField.analytic_riemannRoch_analyticGenus`. -/
theorem analytic_riemannRoch_analyticGenus
    (D : AnalyticDivisor X) {eta : Ω[MeroField X⁄ℂ]} (heta : eta ≠ 0) :
    (Module.finrank ℂ (ODSection D (⊤ : Opens X)) : ℤ) -
        (ell (canonicalDivisorOf heta - mapDivisor D) : ℤ)
      = analyticDegree D + 1 - (RiemannSurface.AnalyticOD.analyticGenus (X := X) : ℤ) :=
  RiemannSurface.MeroField.analytic_riemannRoch_analyticGenus
    (X := X) (analyticGenus_eq_genus (X := X)) D heta

/-- **Unconditional Weierstrass gap count** in terms of the analytic genus. -/
theorem analyticWeierstrassGaps_card_eq_analyticGenus (P : X) :
    (RiemannSurface.MeroField.analyticWeierstrassGaps (X := X) P).card =
      RiemannSurface.AnalyticOD.analyticGenus (X := X) :=
  RiemannSurface.MeroField.analyticWeierstrassGaps_card_eq_analyticGenus
    (X := X) (analyticGenus_eq_genus (X := X)) P

/-- After genus equality, the injection identifies the dimension of `H⁰(X, Ω¹_X)` with the
genus, for every chart-disk cover. -/
theorem finrank_holoOneForm_eq_genus (𝒟 : ChartDiskCover X) :
    Module.finrank ℂ (HoloOneForm 𝒟) =
      AlgebraicCurve.genus ℂ (MeroField X) := by
  classical
  haveI : FiniteDimensional ℂ (HoloOneForm 𝒟) := finiteDimensional_holoOneForm 𝒟
  haveI : FiniteDimensional ℂ
      (RiemannSurface.Sheaf.CechH1
        (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover) :=
    RiemannSurface.CechBound.finiteDimensional_cechH1_holomorphic 𝒟
  have hgen : Module.finrank ℂ
        (RiemannSurface.Sheaf.CechH1
          (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover) =
      AlgebraicCurve.genus ℂ (MeroField X) := by
    have hz := RiemannSurface.AnalyticGenusSupport.analyticGenus_eq_finrank_cechH1_ODZero_of_chartDiskCover
      (X := X) 𝒟
    have hlin : Module.finrank ℂ
          (RiemannSurface.Sheaf.CechH1
            (RiemannSurface.AnalyticOD.analyticODSheaf (0 : AnalyticDivisor X))
            𝒟.innerFiniteCover) =
        Module.finrank ℂ
          (RiemannSurface.Sheaf.CechH1
            (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover) :=
      (RiemannSurface.AnalyticOD.cechH1ODZeroLinearEquiv
        (X := X) (𝒰 := 𝒟.innerFiniteCover)).finrank_eq
    calc
      Module.finrank ℂ
          (RiemannSurface.Sheaf.CechH1
            (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover)
          = Module.finrank ℂ
              (RiemannSurface.Sheaf.CechH1
                (RiemannSurface.AnalyticOD.analyticODSheaf (0 : AnalyticDivisor X))
                𝒟.innerFiniteCover) := hlin.symm
      _ = RiemannSurface.AnalyticOD.analyticGenus (X := X) := hz
      _ = AlgebraicCurve.genus ℂ (MeroField X) := analyticGenus_eq_genus (X := X)
  have hlow : AlgebraicCurve.genus ℂ (MeroField X) ≤
      Module.finrank ℂ (HoloOneForm 𝒟) := by
    haveI : FiniteDimensional ℂ
        (Module.Dual ℂ (RiemannSurface.Sheaf.CechH1
          (RiemannSurface.Sheaf.holomorphicSheaf (X := X)) 𝒟.innerFiniteCover)) :=
      inferInstance
    have hle := LinearMap.finrank_le_finrank_of_injective
      (f := dualToHolo 𝒟) (dualToHolo_injective 𝒟)
    rw [Subspace.dual_finrank_eq] at hle
    rw [hgen] at hle
    exact hle
  exact le_antisymm (HoloOneForm.finrank_le_genus 𝒟) hlow

end MainTheorems


end RiemannSurface.AnalyticSerreDuality

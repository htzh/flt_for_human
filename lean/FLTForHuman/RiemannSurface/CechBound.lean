/-
# Concrete bounded holomorphic Čech cohomology on a chart-disk cover

This module implements the bounded-Čech layer of `RiemannExistence.md` §5 on the **inner**
chart-disk cover `𝒟.innerFiniteCover` of a `ChartDiskCover 𝒟`.

What is built here:

* the intrinsic complex `BddCochain0/1/2`, the differentials `delta0/delta1`, the cocycle
  space `Z1Bdd`, and `H1Bdd 𝒟 := Z1Bdd 𝒟 ⧸ range (delta0)` (all bounded holomorphic on
  intersections of inner disks);
* the outer bounded cocycle space `Z1BddOuter` on the outer disks, its restriction
  `rhoCochain / rhoBddOuter` to the inner cover, and compactness of that restriction by
  Montel (using the intrinsic compactness theorem from `BddHolo.lean`);
* the abstract Forster/Schwartz finiteness theorem specialised to `H1Bdd`: it is
  finite-dimensional as soon as one has a compact operator into `Z1Bdd` satisfying the
  Leray surjectivity `BddLeraySurj`;
* the natural map `j_𝒟 : H1Bdd 𝒟 → CechH1 (holomorphicSheaf) 𝒟.innerFiniteCover`, with the
  finiteness/dimension bound on its image;
* the bounded refinement pullback for a refinement of chart-disk covers, together with the
  conditional upper bound `finrank H1Bdd(fine) ≤ finrank H1Bdd(base)`.

The bounded Leray surjectivity witness `BddLeraySurj` is now proved for every chart-disk
cover via `CoverBound.unified_bdd_refinement_extension` and the outer-radius enlargement
`exists_outerRadius_closedBall_subset_target`.  The same unified lemma gives surjectivity
of `refineH1Bdd` for every `BddRefinement` of chart-disk covers, and the unbounded version
in `CoverBound` gives surjectivity (and together with a boundary argument, injectivity) of
`jBdd`; thus the bounded and ordinary holomorphic Čech `H¹` on a chart-disk cover are
isomorphic.  No Dolbeault/Kirov import or abstract sheaf cohomology comparison is used.
-/
module

public import FLTForHuman.RiemannSurface.BddHolo
public import FLTForHuman.RiemannSurface.PlanarCousin
public import FLTForHuman.RiemannSurface.CoverBound

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open TopologicalSpace Filter Metric

namespace RiemannSurface.CechBound

open RiemannSurface.Sheaf
open RiemannSurface.AnalyticOD
open RiemannSurface.CechMontel
open RiemannSurface.BddHoloSpace

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-! ## Completeness of bounded holomorphic spaces on inner overlaps -/

lemma completeSpace_innerDisk (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) :
    CompleteSpace (BddHolo (X := X) (𝒟.innerDisk i)) :=
  BddHolo.completeSpace (X := X) (p := 𝒟.center i) (𝒟.inner_subset_chart_source i)

lemma completeSpace_innerInter (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n) :
    CompleteSpace (BddHolo (X := X) (𝒟.innerDisk i ⊓ 𝒟.innerDisk j)) := by
  refine BddHolo.completeSpace (X := X) (p := 𝒟.center i) ?_
  exact (Set.inter_subset_left).trans (𝒟.inner_subset_chart_source i)

lemma completeSpace_innerTriple (𝒟 : ChartDiskCover X) (i j k : Fin 𝒟.n) :
    CompleteSpace (BddHolo (X := X)
      (((𝒟.innerDisk i ⊓ 𝒟.innerDisk j) ⊓ 𝒟.innerDisk k))) := by
  refine BddHolo.completeSpace (X := X) (p := 𝒟.center i) ?_
  exact ((Set.inter_subset_left.trans Set.inter_subset_left)).trans
    (𝒟.inner_subset_chart_source i)

/-! ## Intrinsic bounded Čech cochains, differentials and `Ȟ¹_bdd` -/

/-- Bounded holomorphic Čech 0-cochains on the inner cover. -/
abbrev BddCochain0 (𝒟 : ChartDiskCover X) : Type :=
  ∀ i : Fin 𝒟.n, BddHolo (X := X) (𝒟.innerDisk i)

/-- Bounded holomorphic Čech 1-cochains on the inner cover. -/
abbrev BddCochain1 (𝒟 : ChartDiskCover X) : Type :=
  ∀ i j : Fin 𝒟.n, BddHolo (X := X) (𝒟.innerDisk i ⊓ 𝒟.innerDisk j)

/-- Bounded holomorphic Čech 2-cochains on the inner cover. -/
abbrev BddCochain2 (𝒟 : ChartDiskCover X) : Type :=
  ∀ i j k : Fin 𝒟.n,
    BddHolo (X := X) ((𝒟.innerDisk i ⊓ 𝒟.innerDisk j) ⊓ 𝒟.innerDisk k)

noncomputable instance cochain0NormedAddCommGroup (𝒟 : ChartDiskCover X) :
    NormedAddCommGroup (BddCochain0 𝒟) := inferInstance
noncomputable instance cochain0NormedSpace (𝒟 : ChartDiskCover X) :
    NormedSpace ℂ (BddCochain0 𝒟) := inferInstance
noncomputable instance cochain1NormedAddCommGroup (𝒟 : ChartDiskCover X) :
    NormedAddCommGroup (BddCochain1 𝒟) := inferInstance
noncomputable instance cochain1NormedSpace (𝒟 : ChartDiskCover X) :
    NormedSpace ℂ (BddCochain1 𝒟) := inferInstance
noncomputable instance cochain2NormedAddCommGroup (𝒟 : ChartDiskCover X) :
    NormedAddCommGroup (BddCochain2 𝒟) := inferInstance
noncomputable instance cochain2NormedSpace (𝒟 : ChartDiskCover X) :
    NormedSpace ℂ (BddCochain2 𝒟) := inferInstance

noncomputable instance cochain0CompleteSpace (𝒟 : ChartDiskCover X) :
    CompleteSpace (BddCochain0 𝒟) := by
  haveI : ∀ i, CompleteSpace (BddHolo (X := X) (𝒟.innerDisk i)) :=
    fun i => completeSpace_innerDisk 𝒟 i
  infer_instance

noncomputable instance cochain1CompleteSpace (𝒟 : ChartDiskCover X) :
    CompleteSpace (BddCochain1 𝒟) := by
  haveI : ∀ i j, CompleteSpace (BddHolo (X := X)
      (𝒟.innerDisk i ⊓ 𝒟.innerDisk j)) :=
    fun i j => completeSpace_innerInter 𝒟 i j
  infer_instance

noncomputable instance cochain2CompleteSpace (𝒟 : ChartDiskCover X) :
    CompleteSpace (BddCochain2 𝒟) := by
  haveI : ∀ i j k, CompleteSpace (BddHolo (X := X)
      ((𝒟.innerDisk i ⊓ 𝒟.innerDisk j) ⊓ 𝒟.innerDisk k)) :=
    fun i j k => completeSpace_innerTriple 𝒟 i j k
  infer_instance

/-- The bounded Čech `δ⁰` for a finite family of opens. -/
noncomputable def bddDelta0 {n : ℕ} (U : Fin n → Opens X) :
    (∀ i, BddHolo (X := X) (U i)) →L[ℂ]
      (∀ i j, BddHolo (X := X) (U i ⊓ U j)) :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.pi fun j =>
      (BddHolo.restrictCLM (X := X)
          (inf_le_right : U i ⊓ U j ≤ U j)).comp
        (ContinuousLinearMap.proj
          (φ := fun k : Fin n => BddHolo (X := X) (U k)) j)
      - (BddHolo.restrictCLM (X := X)
          (inf_le_left : U i ⊓ U j ≤ U i)).comp
        (ContinuousLinearMap.proj
          (φ := fun k : Fin n => BddHolo (X := X) (U k)) i)

/-- The bounded Čech `δ¹` for a finite family of opens. -/
noncomputable def bddDelta1 {n : ℕ} (U : Fin n → Opens X) :
    (∀ i j, BddHolo (X := X) (U i ⊓ U j)) →L[ℂ]
      (∀ i j k, BddHolo (X := X) ((U i ⊓ U j) ⊓ U k)) :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.pi fun j =>
      ContinuousLinearMap.pi fun k =>
        (BddHolo.restrictCLM (X := X)
            (le_inf
              ((inf_le_left : (U i ⊓ U j) ⊓ U k ≤ U i ⊓ U j).trans inf_le_right)
              inf_le_right)).comp
          ((ContinuousLinearMap.proj
              (φ := fun b : Fin n => BddHolo (X := X) (U j ⊓ U b)) k).comp
            (ContinuousLinearMap.proj
              (φ := fun a : Fin n => ∀ b : Fin n, BddHolo (X := X) (U a ⊓ U b)) j))
        - (BddHolo.restrictCLM (X := X)
            (le_inf
              ((inf_le_left : (U i ⊓ U j) ⊓ U k ≤ U i ⊓ U j).trans inf_le_left)
              inf_le_right)).comp
          ((ContinuousLinearMap.proj
              (φ := fun b : Fin n => BddHolo (X := X) (U i ⊓ U b)) k).comp
            (ContinuousLinearMap.proj
              (φ := fun a : Fin n => ∀ b : Fin n, BddHolo (X := X) (U a ⊓ U b)) i))
        + (BddHolo.restrictCLM (X := X)
            (inf_le_left : (U i ⊓ U j) ⊓ U k ≤ U i ⊓ U j)).comp
          ((ContinuousLinearMap.proj
              (φ := fun b : Fin n => BddHolo (X := X) (U i ⊓ U b)) j).comp
            (ContinuousLinearMap.proj
              (φ := fun a : Fin n => ∀ b : Fin n, BddHolo (X := X) (U a ⊓ U b)) i))

/-- `δ⁰` on the inner cover of a `ChartDiskCover`. -/
noncomputable def delta0 (𝒟 : ChartDiskCover X) :
    BddCochain0 𝒟 →L[ℂ] BddCochain1 𝒟 :=
  bddDelta0 𝒟.innerDisk

/-- `δ¹` on the inner cover of a `ChartDiskCover`. -/
noncomputable def delta1 (𝒟 : ChartDiskCover X) :
    BddCochain1 𝒟 →L[ℂ] BddCochain2 𝒟 :=
  bddDelta1 𝒟.innerDisk

@[simp] theorem delta0_apply (𝒟 : ChartDiskCover X) (c : BddCochain0 𝒟)
    (i j : Fin 𝒟.n) :
    delta0 𝒟 c i j =
      BddHolo.restrict (X := X)
          (inf_le_right : 𝒟.innerDisk i ⊓ 𝒟.innerDisk j ≤ 𝒟.innerDisk j) (c j)
        - BddHolo.restrict (X := X)
          (inf_le_left : 𝒟.innerDisk i ⊓ 𝒟.innerDisk j ≤ 𝒟.innerDisk i) (c i) := rfl

@[simp] theorem delta1_apply (𝒟 : ChartDiskCover X) (s : BddCochain1 𝒟)
    (i j k : Fin 𝒟.n) :
    delta1 𝒟 s i j k =
      BddHolo.restrict (X := X)
          (le_inf
            ((inf_le_left : (𝒟.innerDisk i ⊓ 𝒟.innerDisk j) ⊓ 𝒟.innerDisk k
              ≤ 𝒟.innerDisk i ⊓ 𝒟.innerDisk j).trans inf_le_right)
            inf_le_right) (s j k)
        - BddHolo.restrict (X := X)
          (le_inf
            ((inf_le_left : (𝒟.innerDisk i ⊓ 𝒟.innerDisk j) ⊓ 𝒟.innerDisk k
              ≤ 𝒟.innerDisk i ⊓ 𝒟.innerDisk j).trans inf_le_left)
            inf_le_right) (s i k)
        + BddHolo.restrict (X := X) inf_le_left (s i j) := rfl

/-- `δ¹ ∘ δ⁰ = 0` on the inner cover. -/
theorem delta1_comp_delta0 (𝒟 : ChartDiskCover X) :
    (delta1 𝒟).comp (delta0 𝒟) = 0 := by
  ext c i j k
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply,
    Pi.zero_apply, delta0_apply, delta1_apply, map_sub, map_add,
    BddHolo.restrict_add, BddHolo.restrict_sub, BddHolo.restrict_restrict]
  abel

/-- Bounded holomorphic 1-cocycles on the inner cover. -/
noncomputable def Z1Bdd (𝒟 : ChartDiskCover X) : Submodule ℂ (BddCochain1 𝒟) :=
  LinearMap.ker (delta1 𝒟).toLinearMap

noncomputable instance z1BddCompleteSpace (𝒟 : ChartDiskCover X) : CompleteSpace (Z1Bdd 𝒟) :=
  (delta1 𝒟).isClosed_ker.completeSpace_coe

/-- The bounded coboundary `δ⁰ : C⁰_bdd → Z¹_bdd`. -/
noncomputable def deltaBdd (𝒟 : ChartDiskCover X) :
    BddCochain0 𝒟 →L[ℂ] Z1Bdd 𝒟 :=
  (delta0 𝒟).codRestrict (Z1Bdd 𝒟) fun c => by
    show delta1 𝒟 (delta0 𝒟 c) = 0
    have := congrArg (fun T => T c) (delta1_comp_delta0 𝒟)
    simpa using this

/-- Bounded holomorphic Čech `H¹` of the inner cover. -/
abbrev H1Bdd (𝒟 : ChartDiskCover X) : Type :=
  Z1Bdd 𝒟 ⧸ LinearMap.range (deltaBdd 𝒟).toLinearMap

noncomputable instance h1BddModule (𝒟 : ChartDiskCover X) : Module ℂ (H1Bdd 𝒟) :=
  inferInstance

/-- The natural projection `Z¹_bdd → Ȟ¹_bdd`. -/
noncomputable def h1BddMk (𝒟 : ChartDiskCover X) (z : Z1Bdd 𝒟) : H1Bdd 𝒟 :=
  Submodule.Quotient.mk z

@[simp] theorem h1BddMk_eq (𝒟 : ChartDiskCover X) (z : Z1Bdd 𝒟) :
    h1BddMk 𝒟 z = Submodule.Quotient.mk z := rfl

/-! ## The outer bounded cocycle space and compact restriction -/

/-- Bounded holomorphic 1-cochains on the outer cover. -/
abbrev BddCochain1Outer (𝒟 : ChartDiskCover X) : Type :=
  ∀ i j : Fin 𝒟.n, BddHolo (X := X) (𝒟.U i ⊓ 𝒟.U j)

noncomputable instance cochain1OuterNormedAddCommGroup (𝒟 : ChartDiskCover X) :
    NormedAddCommGroup (BddCochain1Outer 𝒟) := inferInstance
noncomputable instance cochain1OuterNormedSpace (𝒟 : ChartDiskCover X) :
    NormedSpace ℂ (BddCochain1Outer 𝒟) := inferInstance

lemma completeSpace_outerInter (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n) :
    CompleteSpace (BddHolo (X := X) (𝒟.U i ⊓ 𝒟.U j)) := by
  refine BddHolo.completeSpace (X := X) (p := 𝒟.center i) ?_
  exact (Set.inter_subset_left).trans (𝒟.subset_chart_source i)

noncomputable instance cochain1OuterCompleteSpace (𝒟 : ChartDiskCover X) :
    CompleteSpace (BddCochain1Outer 𝒟) := by
  haveI : ∀ i j, CompleteSpace (BddHolo (X := X) (𝒟.U i ⊓ 𝒟.U j)) :=
    fun i j => completeSpace_outerInter 𝒟 i j
  infer_instance

/-- `δ¹` on the outer cover. -/
noncomputable def delta1Outer (𝒟 : ChartDiskCover X) :
    BddCochain1Outer 𝒟 →L[ℂ]
      (∀ i j k : Fin 𝒟.n,
        BddHolo (X := X) ((𝒟.U i ⊓ 𝒟.U j) ⊓ 𝒟.U k)) :=
  bddDelta1 𝒟.U

/-- Bounded holomorphic 1-cocycles on the outer cover. -/
noncomputable def Z1BddOuter (𝒟 : ChartDiskCover X) :
    Submodule ℂ (BddCochain1Outer 𝒟) :=
  LinearMap.ker (delta1Outer 𝒟).toLinearMap

/-- Inner and outer overlaps: `V_i ∩ V_j ≤ U_i ∩ U_j`. -/
lemma innerInter_le_outerInter (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n) :
    (𝒟.innerDisk i ⊓ 𝒟.innerDisk j : Opens X) ≤ (𝒟.U i ⊓ 𝒟.U j : Opens X) :=
  inf_le_inf (𝒟.inner_subset_outer i) (𝒟.inner_subset_outer j)

/-- Componentwise restriction of outer 1-cochains to inner 1-cochains. -/
noncomputable def rhoInnerMap (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) :
    (∀ j, BddHolo (X := X) (𝒟.U i ⊓ 𝒟.U j)) →L[ℂ]
      (∀ j, BddHolo (X := X) (𝒟.innerDisk i ⊓ 𝒟.innerDisk j)) :=
  ContinuousLinearMap.pi fun j =>
    (BddHolo.restrictCLM (X := X) (innerInter_le_outerInter 𝒟 i j)).comp
      (ContinuousLinearMap.proj
        (φ := fun b : Fin 𝒟.n => BddHolo (X := X) (𝒟.U i ⊓ 𝒟.U b)) j)

noncomputable def rhoCochain (𝒟 : ChartDiskCover X) :
    BddCochain1Outer 𝒟 →L[ℂ] BddCochain1 𝒟 :=
  ContinuousLinearMap.pi fun i =>
    (rhoInnerMap 𝒟 i).comp
      (ContinuousLinearMap.proj
        (φ := fun a : Fin 𝒟.n =>
          ∀ b : Fin 𝒟.n, BddHolo (X := X) (𝒟.U a ⊓ 𝒟.U b)) i)

@[simp] theorem rhoCochain_apply (𝒟 : ChartDiskCover X)
    (s : BddCochain1Outer 𝒟) (i j : Fin 𝒟.n) :
    rhoCochain 𝒟 s i j =
      BddHolo.restrict (X := X) (innerInter_le_outerInter 𝒟 i j) (s i j) := rfl

/-- Restriction carries outer cocycles to inner cocycles. -/
theorem rhoCochain_mem_Z1Bdd (𝒟 : ChartDiskCover X)
    (s : BddCochain1Outer 𝒟) (hs : delta1Outer 𝒟 s = 0) :
    rhoCochain 𝒟 s ∈ Z1Bdd 𝒟 := by
  show delta1 𝒟 (rhoCochain 𝒟 s) = 0
  ext i j k
  have houter := congrFun (congrFun (congrFun hs i) j) k
  simp only [Pi.zero_apply] at houter
  -- Restrict the outer cocycle identity to the inner triple.
  let htri : ((𝒟.innerDisk i ⊓ 𝒟.innerDisk j) ⊓ 𝒟.innerDisk k : Opens X)
      ≤ ((𝒟.U i ⊓ 𝒟.U j) ⊓ 𝒟.U k : Opens X) :=
    inf_le_inf (innerInter_le_outerInter 𝒟 i j) (𝒟.inner_subset_outer k)
  have hres := congrArg (BddHolo.restrict (X := X) htri) houter
  -- `δ¹` on the inner cover after restriction equals the restriction of `δ¹` outer.
  have hcomm : BddHolo.restrict (X := X) htri (delta1Outer 𝒟 s i j k) =
      delta1 𝒟 (rhoCochain 𝒟 s) i j k := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    rfl
  rw [hcomm] at hres
  simpa using hres


/-! ## Closures of the concentric inner disks -/

lemma closure_innerDisk_subset_outer (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) :
    closure ((𝒟.innerDisk i : Opens X) : Set X) ⊆ (𝒟.U i : Set X) := by
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  let c := e (𝒟.center i)
  let r := 𝒟.innerRadius i
  let R := 𝒟.outerRadius i
  let Kset : Set X := e.source ∩ e ⁻¹' Metric.closedBall c r
  have hcd : Metric.closedBall c r ⊆ e.target :=
    𝒟.closedBall_inner_subset_target i
  have hKsub : Kset = e.symm '' Metric.closedBall c r := by
    ext x
    constructor
    · rintro ⟨hxs, hxb⟩
      exact ⟨e x, hxb, e.left_inv hxs⟩
    · rintro ⟨z, hz, rfl⟩
      have hzt : z ∈ e.target := hcd hz
      exact ⟨e.map_target hzt, by
        show e (e.symm z) ∈ Metric.closedBall c r
        rwa [e.right_inv hzt]⟩
  have hKcompact : IsCompact Kset := by
    rw [hKsub]
    exact IsCompact.image_of_continuousOn (isCompact_closedBall c r)
      ((continuousOn_extChartAt_symm (I := 𝓘(ℂ)) (𝒟.center i)).mono hcd)
  have hinner_subset_K : ((𝒟.innerDisk i : Opens X) : Set X) ⊆ Kset := by
    intro x hx
    rw [𝒟.coe_innerDisk] at hx
    exact ⟨hx.1, Metric.ball_subset_closedBall hx.2⟩
  have hclsubK : closure ((𝒟.innerDisk i : Opens X) : Set X) ⊆ Kset :=
    closure_minimal hinner_subset_K hKcompact.isClosed
  refine hclsubK.trans ?_
  intro x hx
  rw [𝒟.mem_U_iff]
  refine ⟨hx.1, ?_⟩
  exact Metric.closedBall_subset_ball (𝒟.innerRadius_lt_outerRadius i) hx.2

lemma isCompact_closure_innerDisk (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) :
    IsCompact (closure ((𝒟.innerDisk i : Opens X) : Set X)) := by
  let e := extChartAt 𝓘(ℂ) (𝒟.center i)
  let c := e (𝒟.center i)
  let r := 𝒟.innerRadius i
  let Kset : Set X := e.source ∩ e ⁻¹' Metric.closedBall c r
  have hcd : Metric.closedBall c r ⊆ e.target :=
    𝒟.closedBall_inner_subset_target i
  have hKsub : Kset = e.symm '' Metric.closedBall c r := by
    ext x
    constructor
    · rintro ⟨hxs, hxb⟩
      exact ⟨e x, hxb, e.left_inv hxs⟩
    · rintro ⟨z, hz, rfl⟩
      have hzt : z ∈ e.target := hcd hz
      exact ⟨e.map_target hzt, by
        show e (e.symm z) ∈ Metric.closedBall c r
        rwa [e.right_inv hzt]⟩
  have hKcompact : IsCompact Kset := by
    rw [hKsub]
    exact IsCompact.image_of_continuousOn (isCompact_closedBall c r)
      ((continuousOn_extChartAt_symm (I := 𝓘(ℂ)) (𝒟.center i)).mono hcd)
  have hinner_subset_K : ((𝒟.innerDisk i : Opens X) : Set X) ⊆ Kset := by
    intro x hx
    rw [𝒟.coe_innerDisk] at hx
    exact ⟨hx.1, Metric.ball_subset_closedBall hx.2⟩
  exact hKcompact.of_isClosed_subset isClosed_closure
    (closure_minimal hinner_subset_K hKcompact.isClosed)

lemma closure_innerInter_subset_outerInter (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n) :
    closure ((𝒟.innerDisk i ⊓ 𝒟.innerDisk j : Opens X) : Set X) ⊆
      (𝒟.U i ⊓ 𝒟.U j : Opens X) := by
  have h1 : closure ((𝒟.innerDisk i ⊓ 𝒟.innerDisk j : Opens X) : Set X) ⊆
      closure ((𝒟.innerDisk i : Opens X) : Set X) :=
    closure_mono Set.inter_subset_left
  have h2 : closure ((𝒟.innerDisk i ⊓ 𝒟.innerDisk j : Opens X) : Set X) ⊆
      closure ((𝒟.innerDisk j : Opens X) : Set X) :=
    closure_mono Set.inter_subset_right
  exact Set.subset_inter
    (h1.trans (closure_innerDisk_subset_outer 𝒟 i))
    (h2.trans (closure_innerDisk_subset_outer 𝒟 j))

lemma isCompact_closure_innerInter (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n) :
    IsCompact (closure ((𝒟.innerDisk i ⊓ 𝒟.innerDisk j : Opens X) : Set X)) := by
  have h1 : closure ((𝒟.innerDisk i ⊓ 𝒟.innerDisk j : Opens X) : Set X) ⊆
      closure ((𝒟.innerDisk i : Opens X) : Set X) :=
    closure_mono Set.inter_subset_left
  exact (isCompact_closure_innerDisk 𝒟 i).of_isClosed_subset isClosed_closure h1

/-! ## Restriction on cocycles and its compactness -/

/-- Restriction `Z¹_bdd(outer) →L Z¹_bdd(inner)`. -/
noncomputable def rhoBddOuter (𝒟 : ChartDiskCover X) :
    Z1BddOuter 𝒟 →L[ℂ] Z1Bdd 𝒟 :=
  ((rhoCochain 𝒟).comp (Z1BddOuter 𝒟).subtypeL).codRestrict (Z1Bdd 𝒟)
    fun s => rhoCochain_mem_Z1Bdd 𝒟 s.1 s.2

@[simp] theorem rhoBddOuter_apply_coe (𝒟 : ChartDiskCover X)
    (s : Z1BddOuter 𝒟) :
    (rhoBddOuter 𝒟 s : BddCochain1 𝒟) = rhoCochain 𝒟 s.1 := rfl

noncomputable instance z1BddOuterCompleteSpace (𝒟 : ChartDiskCover X) :
    CompleteSpace (Z1BddOuter 𝒟) :=
  (delta1Outer 𝒟).isClosed_ker.completeSpace_coe

/-- Compactness of the outer-to-inner cocycle restriction: each component is Montel-compact
on the relatively compact inclusion `V_i ∩ V_j ⋐ U_i ∩ U_j`, and a finite product of compact
operators is compact. -/
theorem rhoBddOuter_compact (𝒟 : ChartDiskCover X) :
    IsCompactOperator (rhoBddOuter 𝒟) := by
  have hComp : ∀ i j : Fin 𝒟.n, IsCompactOperator
      (BddHolo.restrictCLM (X := X) (innerInter_le_outerInter 𝒟 i j)) := by
    intro i j
    exact BddHolo.restrictCLM_isCompactOperator (X := X) (p := 𝒟.center i)
      (U := 𝒟.U i ⊓ 𝒟.U j) (V := 𝒟.innerDisk i ⊓ 𝒟.innerDisk j)
      ((Set.inter_subset_left).trans (𝒟.subset_chart_source i))
      (innerInter_le_outerInter 𝒟 i j)
      (isCompact_closure_innerInter 𝒟 i j)
      (closure_innerInter_subset_outerInter 𝒟 i j)
  have hInner : ∀ i : Fin 𝒟.n, IsCompactOperator (rhoInnerMap 𝒟 i) := by
    intro i
    exact isCompactOperator_pi (fun j : Fin 𝒟.n =>
      (BddHolo.restrictCLM (X := X) (innerInter_le_outerInter 𝒟 i j)))
      (fun j => hComp i j)
  have hRho : IsCompactOperator (rhoCochain 𝒟) :=
    isCompactOperator_pi (fun i : Fin 𝒟.n => rhoInnerMap 𝒟 i) hInner
  have hsub : (Z1Bdd 𝒟).subtypeL.comp (rhoBddOuter 𝒟) =
      (rhoCochain 𝒟).comp (Z1BddOuter 𝒟).subtypeL := by
    ext s
    rfl
  have hcomp : IsCompactOperator
      ((Z1Bdd 𝒟).subtypeL.comp (rhoBddOuter 𝒟)) := by
    rw [hsub]
    exact hRho.comp_clm (Z1BddOuter 𝒟).subtypeL
  exact isCompactOperator_of_subtypeL_comp (delta1 𝒟).isClosed_ker (rhoBddOuter 𝒟) hcomp


/-! ## Finiteness of `Ȟ¹_bdd` from a Leray surjectivity witness -/

/-- The bounded Leray surjectivity for the inner cover of a chart-disk cover: every bounded
inner cocycle is a bounded inner coboundary plus the restriction of a bounded outer cocycle. -/
def BddLeraySurj (𝒟 : ChartDiskCover X) : Prop :=
  Function.Surjective fun p : BddCochain0 𝒟 × Z1BddOuter 𝒟 =>
    deltaBdd 𝒟 p.1 + rhoBddOuter 𝒟 p.2

/-- **Finiteness of `Ȟ¹_bdd`** from the bounded Leray surjectivity and compactness of the
outer-to-inner restriction (Forster §14.9 / Schwartz). -/
theorem finiteDimensional_H1Bdd_of_leray (𝒟 : ChartDiskCover X)
    (hL : BddLeraySurj 𝒟) :
    FiniteDimensional ℂ (H1Bdd 𝒟) :=
  finiteDimensional_h1_of_leray_compact (deltaBdd 𝒟) (rhoBddOuter 𝒟) hL
    (rhoBddOuter_compact 𝒟)

/-! ## The natural map `j : Ȟ¹_bdd → Čech H¹(𝒪_X)` -/

/-- Inclusion of bounded holomorphic functions into all holomorphic functions. -/
noncomputable def bddToHolo {U : Opens X} :
    BddHolo (X := X) U →ₗ[ℂ] Holo (X := X) U where
  toFun f := f.toHolo
  map_add' f g := by
    ext x
    rfl
  map_smul' c f := by
    ext x
    rfl

@[simp] theorem bddToHolo_apply {U : Opens X} (f : BddHolo (X := X) U) :
    bddToHolo f = f.toHolo := rfl

lemma bddToHolo_restrict {U V : Opens X} (h : V ≤ U) (f : BddHolo (X := X) U) :
    bddToHolo (BddHolo.restrict (X := X) h f) =
      holoRes (X := X) h (bddToHolo f) :=
  BddHolo.restrict_toHolo (X := X) h f

/-- Bounded 0-cochains map to ordinary holomorphic 0-cochains. -/
noncomputable def bddCochain0ToHolo (𝒟 : ChartDiskCover X) :
    BddCochain0 𝒟 →ₗ[ℂ]
      Cochain0 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover where
  toFun c i := bddToHolo (c i)
  map_add' c d := by
    ext i x
    rfl
  map_smul' a c := by
    ext i x
    rfl

/-- Bounded 1-cochains map to ordinary holomorphic 1-cochains. -/
noncomputable def bddCochain1ToHolo (𝒟 : ChartDiskCover X) :
    BddCochain1 𝒟 →ₗ[ℂ]
      Cochain1 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover where
  toFun s i j := bddToHolo (s i j)
  map_add' s t := by
    ext i j x
    rfl
  map_smul' a s := by
    ext i j x
    rfl

/-- Bounded 2-cochains map to ordinary holomorphic 2-cochains. -/
noncomputable def bddCochain2ToHolo (𝒟 : ChartDiskCover X) :
    BddCochain2 𝒟 →ₗ[ℂ]
      Cochain2 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover where
  toFun s i j k := bddToHolo (s i j k)
  map_add' s t := by
    ext i j k x
    rfl
  map_smul' a s := by
    ext i j k x
    rfl

/-- The inclusion of bounded cochains commutes with `δ⁰`. -/
theorem bddCochain1ToHolo_delta0 (𝒟 : ChartDiskCover X)
    (c : BddCochain0 𝒟) :
    bddCochain1ToHolo 𝒟 (delta0 𝒟 c) =
      cechDelta0 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover
        (bddCochain0ToHolo 𝒟 c) := by
  ext i j x
  simp only [bddCochain1ToHolo, LinearMap.coe_mk, AddHom.coe_mk, delta0_apply,
    bddCochain0ToHolo, cechDelta0, AddMonoidHom.coe_mk,
    map_sub, bddToHolo_restrict]
  rfl

/-- The inclusion of bounded cochains commutes with `δ¹`. -/
theorem bddCochain2ToHolo_delta1 (𝒟 : ChartDiskCover X)
    (s : BddCochain1 𝒟) :
    bddCochain2ToHolo 𝒟 (delta1 𝒟 s) =
      cechDelta1 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover
        (bddCochain1ToHolo 𝒟 s) := by
  ext i j k x
  simp only [bddCochain2ToHolo, LinearMap.coe_mk, AddHom.coe_mk, delta1_apply,
    bddCochain1ToHolo, cechDelta1, AddMonoidHom.coe_mk,
    map_sub, map_add, bddToHolo_restrict]
  rfl

/-- The natural map on bounded 1-cocycles into the ordinary Čech `1`-cocycles. -/
noncomputable def bddZ1ToCechZ1 (𝒟 : ChartDiskCover X) :
    Z1Bdd 𝒟 →ₗ[ℂ]
      LinearMap.ker (RiemannSurface.EulerCharacteristic.cechDelta1Linear
        (ℱ := holomorphicSheaf (X := X)) 𝒟.innerFiniteCover) := by
  refine ((bddCochain1ToHolo 𝒟).domRestrict (Z1Bdd 𝒟)).codRestrict
    (LinearMap.ker (RiemannSurface.EulerCharacteristic.cechDelta1Linear
      (ℱ := holomorphicSheaf (X := X)) 𝒟.innerFiniteCover)) ?_
  intro z
  have hz : delta1 𝒟 z.1 = 0 := z.2
  change cechDelta1 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover
    (bddCochain1ToHolo 𝒟 z.1) = 0
  rw [← bddCochain2ToHolo_delta1 𝒟 z.1, hz, map_zero]

/-- The natural map `j_𝒟 : Ȟ¹_bdd(𝒟) → Čech H¹(𝒟, O_X)` induced by the inclusion of
bounded cocycles into ordinary holomorphic cocycles. -/
noncomputable def jBdd (𝒟 : ChartDiskCover X) :
    H1Bdd 𝒟 →ₗ[ℂ]
      CechH1 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover := by
  refine Submodule.mapQ (LinearMap.range (deltaBdd 𝒟).toLinearMap)
    (RiemannSurface.EulerCharacteristic.coboundarySubmodule
      (ℱ := holomorphicSheaf (X := X)) 𝒟.innerFiniteCover)
    (bddZ1ToCechZ1 𝒟) ?_
  rintro z ⟨c, rfl⟩
  rw [Submodule.mem_comap]
  change ∃ c0 : Cochain0 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover,
    cechDelta0 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover c0 =
      (bddZ1ToCechZ1 𝒟 (deltaBdd 𝒟 c)).1
  refine ⟨bddCochain0ToHolo 𝒟 c, ?_⟩
  change cechDelta0 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover
      (bddCochain0ToHolo 𝒟 c) =
    bddCochain1ToHolo 𝒟 (delta0 𝒟 c)
  rw [bddCochain1ToHolo_delta0]


@[simp] theorem bddZ1ToCechZ1_apply_coe (𝒟 : ChartDiskCover X) (z : Z1Bdd 𝒟) :
    ((bddZ1ToCechZ1 𝒟 z) :
      Cochain1 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover) =
      bddCochain1ToHolo 𝒟 z.1 := rfl

@[simp] theorem jBdd_mk (𝒟 : ChartDiskCover X) (z : Z1Bdd 𝒟) :
    jBdd 𝒟 (h1BddMk 𝒟 z) =
      QuotientAddGroup.mk (bddZ1ToCechZ1 𝒟 z) := rfl

/-- Every ordinary cocycle class represented by a bounded cocycle lies in the image of `j`. -/
theorem class_mem_range_jBdd_of_bounded_cocycle (𝒟 : ChartDiskCover X)
    (z : BddCochain1 𝒟) (hz : delta1 𝒟 z = 0) :
    (QuotientAddGroup.mk
        (⟨bddCochain1ToHolo 𝒟 z, by
          change cechDelta1 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover
            (bddCochain1ToHolo 𝒟 z) = 0
          rw [← bddCochain2ToHolo_delta1 𝒟 z, hz, map_zero]⟩ :
        (cechDelta1 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover).ker)
      : CechH1 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover) ∈
        LinearMap.range (jBdd 𝒟) := by
  refine ⟨h1BddMk 𝒟 ⟨z, hz⟩, ?_⟩
  rw [jBdd_mk]
  congr 1

/-- The image of `j` is finite-dimensional whenever `Ȟ¹_bdd` is. -/
theorem finiteDimensional_range_jBdd (𝒟 : ChartDiskCover X)
    [FiniteDimensional ℂ (H1Bdd 𝒟)] :
    FiniteDimensional ℂ (LinearMap.range (jBdd 𝒟)) := by
  infer_instance

/-- The rank bound `dim range(j) ≤ dim Ȟ¹_bdd`. -/
theorem finrank_range_jBdd_le (𝒟 : ChartDiskCover X)
    [FiniteDimensional ℂ (H1Bdd 𝒟)] :
    Module.finrank ℂ (LinearMap.range (jBdd 𝒟)) ≤ Module.finrank ℂ (H1Bdd 𝒟) :=
  LinearMap.finrank_range_le (jBdd 𝒟)

/-- **Connecting cocycles with a bounded representative lie in `range j`.**  If a connecting
cocycle of a short exact sequence on the inner cover has each component equal (as a holomorphic
function) to the image of a bounded cocycle `z`, then its Čech class is `j` of the bounded class
of `z`.  This is the interface used for the isolated-chart connecting cocycles: it suffices to
exhibit a bounded holomorphic representative of the connecting cocycle. -/
theorem connectingClassOfLift_eq_jBdd_of_bounded_rep
    (𝒟 : ChartDiskCover X) (S : Finset X)
    {ℱ : AbSheaf X}
    {ι : RiemannSurface.SixTerm.SheafHom (holomorphicSheaf (X := X)) ℱ}
    {π : RiemannSurface.SixTerm.SheafHom ℱ (multiSkyscraperSheaf (X := X) S)}
    (hSes : RiemannSurface.SixTerm.ShortExactOnCover
      𝒟.innerFiniteCover ι π)
    {h : CechH0 (multiSkyscraperSheaf (X := X) S) 𝒟.innerFiniteCover}
    (c : Cochain0 ℱ 𝒟.innerFiniteCover)
    (hc : RiemannSurface.SixTerm.cochain0Map π 𝒟.innerFiniteCover c = h.1)
    (z : BddCochain1 𝒟) (hz : delta1 𝒟 z = 0)
    (hrep : ∀ i j : Fin 𝒟.n,
      (RiemannSurface.SixTerm.connectingCocycleOfLift
        𝒟.innerFiniteCover ι π hSes c hc).1 i j =
        bddToHolo (X := X) (z i j)) :
    RiemannSurface.SixTerm.connectingClassOfLift
        𝒟.innerFiniteCover ι π hSes c hc =
      jBdd 𝒟 (h1BddMk 𝒟 ⟨z, hz⟩) := by
  rw [jBdd_mk]
  unfold RiemannSurface.SixTerm.connectingClassOfLift
  congr 1
  apply Subtype.ext
  funext i j
  rw [hrep i j]
  rfl


/-! ## Bounded refinement pullback and the refinement upper bound -/

/-- A refinement between chart-disk covers, with the containment of the working inner disks. -/
structure BddRefinement (𝒟₀ 𝒟₁ : ChartDiskCover X) where
  /-- Index map from fine charts to coarse charts. -/
  r : Fin 𝒟₁.n → Fin 𝒟₀.n
  /-- Each fine inner disk lies in the corresponding coarse inner disk. -/
  hsub : ∀ j : Fin 𝒟₁.n, 𝒟₁.innerDisk j ≤ 𝒟₀.innerDisk (r j)

namespace BddRefinement

variable {𝒟₀ 𝒟₁ : ChartDiskCover X} (ρ : BddRefinement 𝒟₀ 𝒟₁)

/-- Pullback of bounded 0-cochains along a refinement. -/
noncomputable def refineCochain0 :
    BddCochain0 𝒟₀ →ₗ[ℂ] BddCochain0 𝒟₁ where
  toFun c j := BddHolo.restrict (X := X) (ρ.hsub j) (c (ρ.r j))
  map_add' c d := by
    ext j
    simp only [Pi.add_apply, BddHolo.restrict_add]
  map_smul' a c := by
    ext j
    simp only [Pi.smul_apply, BddHolo.restrict_smul, RingHom.id_apply]

/-- Pullback of bounded 1-cochains along a refinement. -/
noncomputable def refineCochain1 :
    BddCochain1 𝒟₀ →ₗ[ℂ] BddCochain1 𝒟₁ where
  toFun x j k :=
    BddHolo.restrict (X := X)
      (inf_le_inf (ρ.hsub j) (ρ.hsub k)) (x (ρ.r j) (ρ.r k))
  map_add' x y := by
    ext j k
    simp only [Pi.add_apply, BddHolo.restrict_add]
  map_smul' a x := by
    ext j k
    simp only [Pi.smul_apply, BddHolo.restrict_smul, RingHom.id_apply]

@[simp] theorem refineCochain0_apply (c : BddCochain0 𝒟₀) (j : Fin 𝒟₁.n) :
    ρ.refineCochain0 c j =
      BddHolo.restrict (X := X) (ρ.hsub j) (c (ρ.r j)) := rfl

@[simp] theorem refineCochain1_apply (x : BddCochain1 𝒟₀)
    (j k : Fin 𝒟₁.n) :
    ρ.refineCochain1 x j k =
      BddHolo.restrict (X := X)
        (inf_le_inf (ρ.hsub j) (ρ.hsub k)) (x (ρ.r j) (ρ.r k)) := rfl

/-- Refinement pullback preserves bounded cocycles. -/
theorem refineCochain1_mem_Z1Bdd (x : BddCochain1 𝒟₀)
    (hx : delta1 𝒟₀ x = 0) :
    ρ.refineCochain1 x ∈ Z1Bdd 𝒟₁ := by
  show delta1 𝒟₁ (ρ.refineCochain1 x) = 0
  ext i j k
  let htri : ((𝒟₁.innerDisk i ⊓ 𝒟₁.innerDisk j) ⊓ 𝒟₁.innerDisk k : Opens X)
      ≤ ((𝒟₀.innerDisk (ρ.r i) ⊓ 𝒟₀.innerDisk (ρ.r j)) ⊓
          𝒟₀.innerDisk (ρ.r k) : Opens X) :=
    inf_le_inf (inf_le_inf (ρ.hsub i) (ρ.hsub j)) (ρ.hsub k)
  have hbase := congrFun (congrFun (congrFun hx (ρ.r i)) (ρ.r j)) (ρ.r k)
  simp only [Pi.zero_apply] at hbase
  have hres := congrArg (BddHolo.restrict (X := X) htri) hbase
  have hcomm : BddHolo.restrict (X := X) htri
        (delta1 𝒟₀ x (ρ.r i) (ρ.r j) (ρ.r k)) =
      delta1 𝒟₁ (ρ.refineCochain1 x) i j k := by
    apply Subtype.ext
    apply Subtype.ext
    funext z
    rfl
  rw [hcomm] at hres
  simpa using hres

/-- Refinement pullback commutes with `δ⁰`. -/
theorem refineCochain1_delta0 (c : BddCochain0 𝒟₀) :
    ρ.refineCochain1 (delta0 𝒟₀ c) =
      delta0 𝒟₁ (ρ.refineCochain0 c) := by
  ext j k
  simp only [refineCochain1_apply, delta0_apply, refineCochain0_apply,
    map_sub, BddHolo.restrict_restrict]
  -- the remaining two sides differ only by proof-irrelevant inclusions
  rfl

/-- Pullback on bounded cocycles. -/
noncomputable def refineZ1Bdd : Z1Bdd 𝒟₀ →ₗ[ℂ] Z1Bdd 𝒟₁ :=
  ((ρ.refineCochain1).domRestrict (Z1Bdd 𝒟₀)).codRestrict (Z1Bdd 𝒟₁)
    fun x => ρ.refineCochain1_mem_Z1Bdd x.1 x.2

@[simp] theorem refineZ1Bdd_coe (x : Z1Bdd 𝒟₀) :
    (ρ.refineZ1Bdd x : BddCochain1 𝒟₁) = ρ.refineCochain1 x.1 := rfl

/-- Pullback on bounded Čech cohomology. -/
noncomputable def refineH1Bdd : H1Bdd 𝒟₀ →ₗ[ℂ] H1Bdd 𝒟₁ := by
  refine Submodule.mapQ (LinearMap.range (deltaBdd 𝒟₀).toLinearMap)
    (LinearMap.range (deltaBdd 𝒟₁).toLinearMap) ρ.refineZ1Bdd ?_
  rintro z ⟨c, rfl⟩
  refine ⟨ρ.refineCochain0 c, ?_⟩
  apply Subtype.ext
  change ρ.refineCochain1 (delta0 𝒟₀ c) = delta0 𝒟₁ (ρ.refineCochain0 c)
  exact ρ.refineCochain1_delta0 c

@[simp] theorem refineH1Bdd_mk (z : Z1Bdd 𝒟₀) :
    ρ.refineH1Bdd (h1BddMk 𝒟₀ z) =
      h1BddMk 𝒟₁ (ρ.refineZ1Bdd z) := rfl

end BddRefinement

/-- **Refinement upper bound.**  If the bounded refinement pullback
`Ȟ¹_bdd(𝒟₀) → Ȟ¹_bdd(𝒟₁)` is surjective and the coarse bounded cohomology is
finite-dimensional, then `finrank Ȟ¹_bdd(𝒟₁) ≤ finrank Ȟ¹_bdd(𝒟₀)`.

Surjectivity is the only direction needed for the rank argument; no general injectivity of
refinement pullbacks is asserted. -/
theorem finrank_H1Bdd_le_of_refinement_surjective
    {𝒟₀ 𝒟₁ : ChartDiskCover X} (ρ : BddRefinement 𝒟₀ 𝒟₁)
    [FiniteDimensional ℂ (H1Bdd 𝒟₀)]
    (hsurj : Function.Surjective ρ.refineH1Bdd) :
    Module.finrank ℂ (H1Bdd 𝒟₁) ≤ Module.finrank ℂ (H1Bdd 𝒟₀) := by
  haveI : FiniteDimensional ℂ (H1Bdd 𝒟₁) :=
    FiniteDimensional.of_surjective ρ.refineH1Bdd hsurj
  exact LinearMap.finrank_le_finrank_of_surjective hsurj


/-! ## Single-disk planar vanishing on a chart disk of the cover -/

lemma chartImage_outerDisk (𝒟 : ChartDiskCover X) (k : Fin 𝒟.n) :
    chartImage (𝒟.center k) (𝒟.U k) =
      Metric.ball (extChartAt 𝓘(ℂ) (𝒟.center k) (𝒟.center k))
        (𝒟.outerRadius k) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (𝒟.mem_U_iff.mp hx).2
  · intro hz
    let e := extChartAt 𝓘(ℂ) (𝒟.center k)
    have hzt : z ∈ e.target :=
      𝒟.closedBall_outer_subset_target k (Metric.ball_subset_closedBall hz)
    refine ⟨e.symm z, ?_, e.right_inv hzt⟩
    rw [𝒟.mem_U_iff]
    refine ⟨e.map_target hzt, ?_⟩
    rw [e.right_inv hzt]
    exact hz

lemma chartImage_innerDisk (𝒟 : ChartDiskCover X) (k : Fin 𝒟.n) :
    chartImage (𝒟.center k) (𝒟.innerDisk k) =
      Metric.ball (extChartAt 𝓘(ℂ) (𝒟.center k) (𝒟.center k))
        (𝒟.innerRadius k) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (𝒟.mem_innerDisk_iff.mp hx).2
  · intro hz
    let e := extChartAt 𝓘(ℂ) (𝒟.center k)
    have hzt : z ∈ e.target :=
      𝒟.closedBall_inner_subset_target k (Metric.ball_subset_closedBall hz)
    refine ⟨e.symm z, ?_, e.right_inv hzt⟩
    rw [𝒟.mem_innerDisk_iff]
    refine ⟨e.map_target hzt, ?_⟩
    rw [e.right_inv hzt]
    exact hz

lemma chartImage_innerInter_eq (𝒟 : ChartDiskCover X) (k i : Fin 𝒟.n) :
    chartImage (𝒟.center k) (𝒟.innerDisk i ⊓ 𝒟.innerDisk k) =
      chartImage (𝒟.center k) (𝒟.innerDisk i ⊓ 𝒟.U k) ∩
        Metric.ball (extChartAt 𝓘(ℂ) (𝒟.center k) (𝒟.center k))
          (𝒟.innerRadius k) := by
  ext z
  constructor
  · rintro ⟨x, ⟨hxi, hxk⟩, rfl⟩
    refine ⟨⟨x, ⟨hxi, 𝒟.inner_subset_outer k hxk⟩, rfl⟩, ?_⟩
    exact (𝒟.mem_innerDisk_iff.mp hxk).2
  · rintro ⟨⟨x, ⟨hxi, hxU⟩, rfl⟩, hzbal⟩
    refine ⟨x, ⟨hxi, ?_⟩, rfl⟩
    rw [𝒟.mem_innerDisk_iff]
    exact ⟨(𝒟.mem_U_iff.mp hxU).1, hzbal⟩

/-- **Single-disk planar vanishing (`PlanarCousin.planar_cousin_split`).**  Around an inner
chart disk `V_k` of a `ChartDiskCover`, a holomorphic cocycle on the cover by `V_i ∩ U_k`
splits holomorphically on the induced inner cover `V_i ∩ V_k`.  This is the disk-acyclicity
input used in the eventual Leray/refinement argument. -/
theorem planar_cousin_on_innerDisk (𝒟 : ChartDiskCover X) (k : Fin 𝒟.n)
    (z : Fin 𝒟.n → Fin 𝒟.n → ℂ → ℂ)
    (hz_holo : ∀ i j : Fin 𝒟.n, DifferentiableOn ℂ (z i j)
      (chartImage (𝒟.center k) (𝒟.innerDisk i ⊓ 𝒟.U k) ∩
        chartImage (𝒟.center k) (𝒟.innerDisk j ⊓ 𝒟.U k)))
    (hz_cocycle : ∀ i j l : Fin 𝒟.n, ∀ x ∈
      chartImage (𝒟.center k) (𝒟.innerDisk i ⊓ 𝒟.U k) ∩
        chartImage (𝒟.center k) (𝒟.innerDisk j ⊓ 𝒟.U k) ∩
          chartImage (𝒟.center k) (𝒟.innerDisk l ⊓ 𝒟.U k),
      z j l x - z i l x + z i j x = 0) :
    ∃ u : Fin 𝒟.n → ℂ → ℂ,
      (∀ i : Fin 𝒟.n, DifferentiableOn ℂ (u i)
        (chartImage (𝒟.center k) (𝒟.innerDisk i ⊓ 𝒟.innerDisk k))) ∧
      ∀ i j : Fin 𝒟.n, ∀ x ∈
        chartImage (𝒟.center k) (𝒟.innerDisk i ⊓ 𝒟.innerDisk k) ∩
          chartImage (𝒟.center k) (𝒟.innerDisk j ⊓ 𝒟.innerDisk k),
        z i j x = u j x - u i x := by
  classical
  let Ω : Fin 𝒟.n → Set ℂ := fun i =>
    chartImage (𝒟.center k) (𝒟.innerDisk i ⊓ 𝒟.innerDisk k)
  let Ωplus : Fin 𝒟.n → Set ℂ := fun i =>
    chartImage (𝒟.center k) (𝒟.innerDisk i ⊓ 𝒟.U k)
  have hΩ_open : ∀ i, IsOpen (Ω i) := by
    intro i
    refine isOpen_chartImage (𝒟.center k) ?_
    exact (Set.inter_subset_right).trans (𝒟.inner_subset_chart_source k)
  have hΩplus_open : ∀ i, IsOpen (Ωplus i) := by
    intro i
    refine isOpen_chartImage (𝒟.center k) ?_
    exact (Set.inter_subset_right).trans (𝒟.subset_chart_source k)
  have hΩ_eq : ∀ i, Ω i = Ωplus i ∩
      Metric.ball (extChartAt 𝓘(ℂ) (𝒟.center k) (𝒟.center k))
        (𝒟.innerRadius k) :=
    fun i => chartImage_innerInter_eq 𝒟 k i
  have hcover_plus : Metric.ball (extChartAt 𝓘(ℂ) (𝒟.center k) (𝒟.center k))
      (𝒟.outerRadius k) ⊆ ⋃ i, Ωplus i := by
    rw [← chartImage_outerDisk 𝒟 k]
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨i, hxi⟩ := 𝒟.exists_mem_innerDisk x
    exact Set.mem_iUnion.mpr ⟨i, x, ⟨hxi, hx⟩, rfl⟩
  exact RiemannSurface.PlanarCousin.planar_cousin_split
    (extChartAt 𝓘(ℂ) (𝒟.center k) (𝒟.center k))
    (𝒟.innerRadius_pos k) (𝒟.innerRadius_lt_outerRadius k)
    Ω Ωplus hΩ_open hΩplus_open hΩ_eq hcover_plus z hz_holo hz_cocycle


/-- **Isolating refinements as bounded-Čech refinements.**  Feeding the inner cover of `𝒰₀`
to `exists_isolatingWithin` produces an isolating chart-disk cover `𝒟` whose outer disks lie
inside the inner disks of `𝒰₀`, hence a `BddRefinement 𝒰₀ 𝒟` on the working inner covers. -/
theorem exists_bddRefinement_isolatingWithin [CompactSpace X]
    (𝒰₀ : ChartDiskCover X) (S : Finset X) (W : X → Set X)
    (hWopen : ∀ P : S, IsOpen (W (P : X)))
    (hWP : ∀ P : S, (P : X) ∈ W (P : X)) :
    ∃ (𝒟 : ChartDiskCover X) (idx : S → Fin 𝒟.n)
      (ρ : BddRefinement 𝒰₀ 𝒟),
      Function.Injective idx ∧
      (∀ P : S, 𝒟.center (idx P) = (P : X)) ∧
      (∀ i : Fin 𝒟.n,
        ((𝒟.U i : Opens X) : Set X) ⊆
          ((𝒰₀.innerDisk (ρ.r i) : Opens X) : Set X)) ∧
      (∀ P : S,
        ((𝒟.U (idx P) : Opens X) : Set X) ⊆ W (P : X)) ∧
      (∀ P Q : S, P ≠ Q →
        Disjoint ((𝒟.U (idx P) : Opens X) : Set X)
                 ((𝒟.U (idx Q) : Opens X) : Set X)) ∧
      (∀ P Q : S, P ≠ Q →
        Disjoint ((𝒟.innerDisk (idx P) : Opens X) : Set X)
                 ((𝒟.innerDisk (idx Q) : Opens X) : Set X)) ∧
      (∀ i : Fin 𝒟.n, i ∉ Set.range idx →
        ∀ P : S, (P : X) ∉ ((𝒟.U i : Opens X) : Set X)) ∧
      (⨆ i, 𝒟.innerDisk i) = ⊤ := by
  classical
  obtain ⟨𝒟, idx, ref, hidx, hcenter, hUsub, hwithin, hUdisj, hVdisj, hnonimage,
    hinner⟩ :=
    RiemannSurface.exists_isolatingWithin (X := X) 𝒰₀.innerFiniteCover S W hWopen hWP
  have hsub : ∀ i : Fin 𝒟.n, 𝒟.innerDisk i ≤ 𝒰₀.innerDisk (ref i) := by
    intro i
    have h1 : ((𝒟.innerDisk i : Opens X) : Set X) ⊆ ((𝒟.U i : Opens X) : Set X) :=
      opens_le_to_set (𝒟.inner_subset_outer i)
    have h2 : ((𝒟.U i : Opens X) : Set X) ⊆
        ((𝒰₀.innerFiniteCover.U (ref i) : Opens X) : Set X) := hUsub i
    have h3 : ((𝒰₀.innerFiniteCover.U (ref i) : Opens X) : Set X) =
        ((𝒰₀.innerDisk (ref i) : Opens X) : Set X) := rfl
    have h4 : ((𝒟.innerDisk i : Opens X) : Set X) ⊆
        ((𝒰₀.innerDisk (ref i) : Opens X) : Set X) := by
      simpa [h3] using h1.trans h2
    exact h4
  let ρ : BddRefinement 𝒰₀ 𝒟 := ⟨ref, hsub⟩
  refine ⟨𝒟, idx, ρ, hidx, hcenter, ?_, hwithin, hUdisj, hVdisj, hnonimage, hinner⟩
  intro i
  exact hUsub i


/-- **Finite-dimensionality of the refined bounded cohomology** from the coarse Leray
surjectivity and surjectivity of the bounded refinement pullback. -/
theorem finiteDimensional_H1Bdd_of_refinement_of_leray
    {𝒟₀ 𝒟₁ : ChartDiskCover X} (ρ : BddRefinement 𝒟₀ 𝒟₁)
    (hL : BddLeraySurj 𝒟₀)
    (hsurj : Function.Surjective ρ.refineH1Bdd) :
    FiniteDimensional ℂ (H1Bdd 𝒟₁) := by
  haveI : FiniteDimensional ℂ (H1Bdd 𝒟₀) := finiteDimensional_H1Bdd_of_leray 𝒟₀ hL
  exact FiniteDimensional.of_surjective ρ.refineH1Bdd hsurj

/-- **Refinement upper bound** using only the coarse Leray witness and surjectivity of the
bounded refinement pullback (the exact shape needed for the isolating refinement). -/
theorem finrank_H1Bdd_le_of_leray_and_refinement_surjective
    {𝒟₀ 𝒟₁ : ChartDiskCover X} (ρ : BddRefinement 𝒟₀ 𝒟₁)
    (hL : BddLeraySurj 𝒟₀)
    (hsurj : Function.Surjective ρ.refineH1Bdd) :
    Module.finrank ℂ (H1Bdd 𝒟₁) ≤ Module.finrank ℂ (H1Bdd 𝒟₀) := by
  haveI : FiniteDimensional ℂ (H1Bdd 𝒟₀) := finiteDimensional_H1Bdd_of_leray 𝒟₀ hL
  exact finrank_H1Bdd_le_of_refinement_surjective ρ hsurj


/-! ## Bridging to the unified refinement–extension lemma -/

section RefinementExtensionApplications

open RiemannSurface.CoverBound

/-- Pointwise evaluation of the bounded Čech differential `δ¹`. -/
lemma bddDelta1_eval {n : ℕ} (U : Fin n → Opens X)
    (s : ∀ i j, BddHolo (X := X) (U i ⊓ U j)) (i j k : Fin n)
    {x : X} (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    (bddDelta1 U s i j k).1.1
        ⟨x, mem_inf_mk (mem_inf_mk hi hj) hk⟩ =
      (s j k).1.1 ⟨x, mem_inf_mk hj hk⟩ -
        (s i k).1.1 ⟨x, mem_inf_mk hi hk⟩ +
        (s i j).1.1 ⟨x, mem_inf_mk hi hj⟩ := by
  rfl

/-- Pointwise evaluation of `δ¹` at a point of the triple intersection. -/
lemma bddDelta1_eval_at {n : ℕ} (U : Fin n → Opens X)
    (s : ∀ i j, BddHolo (X := X) (U i ⊓ U j)) (i j k : Fin n)
    (x : ↥((U i ⊓ U j) ⊓ U k)) :
    (bddDelta1 U s i j k).1.1 x =
      (s j k).1.1 ⟨x.1, mem_inf_mk (mem_inf_right (mem_inf_left x.2)) (mem_inf_right x.2)⟩ -
        (s i k).1.1 ⟨x.1, mem_inf_mk (mem_inf_left (mem_inf_left x.2)) (mem_inf_right x.2)⟩ +
        (s i j).1.1 ⟨x.1, mem_inf_mk (mem_inf_left (mem_inf_left x.2))
          (mem_inf_right (mem_inf_left x.2))⟩ := by
  rfl

/-- The pointwise cocycle predicate agrees with `δ¹ = 0`. -/
theorem isBddCocycle_iff_delta1_eq_zero {n : ℕ} (U : Fin n → Opens X)
    (s : ∀ i j, BddHolo (X := X) (U i ⊓ U j)) :
    IsBddCocycle U s ↔ bddDelta1 U s = 0 := by
  constructor
  · intro hs
    ext i j k
    apply Subtype.ext
    apply Subtype.ext
    funext x
    have hi : x.1 ∈ U i := mem_inf_left (mem_inf_left x.2)
    have hj : x.1 ∈ U j := mem_inf_right (mem_inf_left x.2)
    have hk : x.1 ∈ U k := mem_inf_right x.2
    have h := hs i j k x.1 hi hj hk
    change (bddDelta1 U s i j k).1.1 x = 0
    rw [bddDelta1_eval_at]
    simpa using h
  · intro hs i j k x hi hj hk
    have hsijk : bddDelta1 U s i j k = 0 := by
      simpa using congrFun (congrFun (congrFun hs i) j) k
    have hval := congrArg
      (fun f : BddHolo (X := X) ((U i ⊓ U j) ⊓ U k) =>
        f.1.1 ⟨x, mem_inf_mk (mem_inf_mk hi hj) hk⟩) hsijk
    have hzero : (0 : BddHolo (X := X) ((U i ⊓ U j) ⊓ U k)).1.1
        ⟨x, mem_inf_mk (mem_inf_mk hi hj) hk⟩ = 0 := rfl
    rw [hzero] at hval
    simpa [bddDelta1_eval_at] using hval


/-- **Bounded Leray surjectivity for every chart-disk cover.**  Enlarge the outer
radii using `exists_outerRadius_closedBall_subset_target` and apply the unified lemma
on the three concentric levels `inner ⋐ outer ⋐ enlarged outer`. -/
theorem bddLeraySurj_of_chartDiskCover [CompactSpace X] (𝒟 : ChartDiskCover X) :
    BddLeraySurj 𝒟 := by
  classical
  have hRext : ∀ k : Fin 𝒟.n, ∃ R', 𝒟.outerRadius k < R' ∧
      Metric.closedBall (extChartAt 𝓘(ℂ) (𝒟.center k) (𝒟.center k)) R' ⊆
        (extChartAt 𝓘(ℂ) (𝒟.center k)).target := by
    intro k
    exact exists_outerRadius_closedBall_subset_target (𝒟.center k)
      (𝒟.outerRadius_pos k) (𝒟.closedBall_outer_subset_target k)
  choose Rext hRext_gt hRext_target using hRext
  let D : ChartDiskThreeLevel X :=
    { n := 𝒟.n
      center := 𝒟.center
      midRadius := 𝒟.outerRadius
      outerRadius := Rext
      mid_pos := 𝒟.outerRadius_pos
      mid_lt_outer := hRext_gt
      outer_closedBall_subset_target := hRext_target }
  have hDmid : ∀ k : Fin 𝒟.n, D.midDisk k = 𝒟.U k := by
    intro k
    exact (𝒟.outerDisk_eq k).symm
  have hWsub : ∀ α : Fin 𝒟.n, 𝒟.innerDisk α ≤ D.midDisk α := by
    intro α
    rw [hDmid α]
    exact 𝒟.inner_subset_outer α
  intro z
  have hzc : IsBddCocycle (fun α => 𝒟.innerDisk α) z.1 :=
    (isBddCocycle_iff_delta1_eq_zero (fun α => 𝒟.innerDisk α) z.1).mpr z.2
  obtain ⟨u, w, hw, hdecomp⟩ :=
    unified_bdd_refinement_extension (X := X) (m := 𝒟.n)
      (W := fun α => 𝒟.innerDisk α) (D := D) (τ := fun α => α)
      𝒟.inner_covers hWsub (fun α => isCompact_closure_innerDisk 𝒟 α) z.1 hzc
  -- Transport `w` from the chart-disk description to the outer cover of `𝒟`.
  let wO : BddCochain1Outer 𝒟 := fun i j =>
    BddHolo.congr (by rw [hDmid i, hDmid j]) (w i j)
  have hwO_cocycle : IsBddCocycle (fun i => 𝒟.U i) wO := by
    intro i j k x hxi hxj hxk
    have hxiD : x ∈ D.midDisk i := by rw [hDmid i]; exact hxi
    have hxjD : x ∈ D.midDisk j := by rw [hDmid j]; exact hxj
    have hxkD : x ∈ D.midDisk k := by rw [hDmid k]; exact hxk
    have hwi := hw i j k x hxiD hxjD hxkD
    have hjk : (wO j k).1.1 ⟨x, mem_inf_mk hxj hxk⟩ =
        (w j k).1.1 ⟨x, mem_inf_mk hxjD hxkD⟩ := by
      dsimp [wO]
      rw [BddHolo.congr_apply]
    have hik : (wO i k).1.1 ⟨x, mem_inf_mk hxi hxk⟩ =
        (w i k).1.1 ⟨x, mem_inf_mk hxiD hxkD⟩ := by
      dsimp [wO]
      rw [BddHolo.congr_apply]
    have hij : (wO i j).1.1 ⟨x, mem_inf_mk hxi hxj⟩ =
        (w i j).1.1 ⟨x, mem_inf_mk hxiD hxjD⟩ := by
      dsimp [wO]
      rw [BddHolo.congr_apply]
    rw [hjk, hik, hij]
    exact hwi
  let s : Z1BddOuter 𝒟 :=
    ⟨wO, (isBddCocycle_iff_delta1_eq_zero (fun i => 𝒟.U i) wO).mp hwO_cocycle⟩
  refine ⟨(u, s), ?_⟩
  apply Subtype.ext
  funext i j
  apply Subtype.ext
  apply holo_ext_pointwise
  intro x hx
  -- Evaluate both sides at `x ∈ innerDisk i ⊓ innerDisk j`.
  have hdec := congrArg
    (fun f : BddHolo (X := X) (𝒟.innerDisk i ⊓ 𝒟.innerDisk j) =>
      f.1.1 ⟨x, hx⟩) (hdecomp i j)
  -- Pointwise evaluation of the left-hand side.
  have hLval : ((deltaBdd 𝒟 u + rhoBddOuter 𝒟 s).1 i j).1.1 ⟨x, hx⟩ =
      (BddHolo.restrict (X := X) inf_le_right (u j)).1.1 ⟨x, hx⟩ -
      (BddHolo.restrict (X := X) inf_le_left (u i)).1.1 ⟨x, hx⟩ +
      (BddHolo.restrict (X := X)
        (innerInter_le_outerInter 𝒟 i j) (wO i j)).1.1 ⟨x, hx⟩ := rfl
  -- The transported outer cocycle agrees with the chart-disk cocycle on inner overlaps.
  have hw_eq : (BddHolo.restrict (X := X)
        (innerInter_le_outerInter 𝒟 i j) (wO i j)).1.1 ⟨x, hx⟩ =
      (BddHolo.restrict (X := X)
        (inf_le_inf (hWsub i) (hWsub j)) (w i j)).1.1 ⟨x, hx⟩ := by
    dsimp [wO]
    rw [BddHolo.congr_apply]
  have hdec' : (z.1 i j).1.1 ⟨x, hx⟩ =
      (BddHolo.restrict (X := X) inf_le_right (u j)).1.1 ⟨x, hx⟩ -
      (BddHolo.restrict (X := X) inf_le_left (u i)).1.1 ⟨x, hx⟩ +
      (BddHolo.restrict (X := X)
        (inf_le_inf (hWsub i) (hWsub j)) (w i j)).1.1 ⟨x, hx⟩ := by
    have h := hdec
    change (z.1 i j).1.1 ⟨x, hx⟩ =
      (BddHolo.restrict (X := X) inf_le_right (u j)).1.1 ⟨x, hx⟩ -
      (BddHolo.restrict (X := X) inf_le_left (u i)).1.1 ⟨x, hx⟩ +
      (BddHolo.restrict (X := X)
        (inf_le_inf (hWsub i) (hWsub j)) (w i j)).1.1 ⟨x, hx⟩ at h
    exact h
  rw [hLval, hw_eq]
  exact hdec'.symm


/-- **Refinement–extension for bounded Čech cohomology.**  For any refinement
`ρ : 𝒟₀ ← 𝒟₁` of chart-disk covers, the bounded pullback
`Ȟ¹_bdd(𝒟₀) → Ȟ¹_bdd(𝒟₁)` is surjective.  This is the unified lemma with the refining
cover `W` = inner cover of `𝒟₁`, the middle level = inner cover of `𝒟₀`, and the outer
level = outer cover of `𝒟₀`. -/
theorem surjective_refineH1Bdd [CompactSpace X]
    {𝒟₀ 𝒟₁ : ChartDiskCover X} (ρ : BddRefinement 𝒟₀ 𝒟₁) :
    Function.Surjective ρ.refineH1Bdd := by
  classical
  let D : ChartDiskThreeLevel X :=
    { n := 𝒟₀.n
      center := 𝒟₀.center
      midRadius := 𝒟₀.innerRadius
      outerRadius := 𝒟₀.outerRadius
      mid_pos := 𝒟₀.innerRadius_pos
      mid_lt_outer := 𝒟₀.innerRadius_lt_outerRadius
      outer_closedBall_subset_target := 𝒟₀.closedBall_outer_subset_target }
  have hDmid : ∀ k : Fin 𝒟₀.n, D.midDisk k = 𝒟₀.innerDisk k := by
    intro k
    exact (𝒟₀.innerDisk_eq k).symm
  have hWsub : ∀ α : Fin 𝒟₁.n, 𝒟₁.innerDisk α ≤ D.midDisk (ρ.r α) := by
    intro α
    rw [hDmid (ρ.r α)]
    exact ρ.hsub α
  intro q
  induction q using QuotientAddGroup.induction_on with
  | H z =>
    have hzc : IsBddCocycle (fun α => 𝒟₁.innerDisk α) z.1 :=
      (isBddCocycle_iff_delta1_eq_zero (fun α => 𝒟₁.innerDisk α) z.1).mpr z.2
    obtain ⟨u, w, hw, hdecomp⟩ :=
      unified_bdd_refinement_extension (X := X) (m := 𝒟₁.n)
        (W := fun α => 𝒟₁.innerDisk α) (D := D) (τ := ρ.r)
        𝒟₁.inner_covers hWsub (fun α => isCompact_closure_innerDisk 𝒟₁ α) z.1 hzc
    -- Transport the middle-level cocycle to the inner cover of `𝒟₀`.
    let wBase : ∀ i j,
        BddHolo (X := X) (𝒟₀.innerDisk i ⊓ 𝒟₀.innerDisk j) :=
      fun i j => BddHolo.congr (by rw [hDmid i, hDmid j]) (w i j)
    have hwBase_cocycle : IsBddCocycle (fun i => 𝒟₀.innerDisk i) wBase := by
      intro i j k x hxi hxj hxk
      have hxiD : x ∈ D.midDisk i := by rw [hDmid i]; exact hxi
      have hxjD : x ∈ D.midDisk j := by rw [hDmid j]; exact hxj
      have hxkD : x ∈ D.midDisk k := by rw [hDmid k]; exact hxk
      have hwi := hw i j k x hxiD hxjD hxkD
      have hjk : (wBase j k).1.1 ⟨x, mem_inf_mk hxj hxk⟩ =
          (w j k).1.1 ⟨x, mem_inf_mk hxjD hxkD⟩ := by
        dsimp [wBase]
        rw [BddHolo.congr_apply]
      have hik : (wBase i k).1.1 ⟨x, mem_inf_mk hxi hxk⟩ =
          (w i k).1.1 ⟨x, mem_inf_mk hxiD hxkD⟩ := by
        dsimp [wBase]
        rw [BddHolo.congr_apply]
      have hij : (wBase i j).1.1 ⟨x, mem_inf_mk hxi hxj⟩ =
          (w i j).1.1 ⟨x, mem_inf_mk hxiD hxjD⟩ := by
        dsimp [wBase]
        rw [BddHolo.congr_apply]
      rw [hjk, hik, hij]
      exact hwi
    let wZ : Z1Bdd 𝒟₀ :=
      ⟨wBase, (isBddCocycle_iff_delta1_eq_zero (fun i => 𝒟₀.innerDisk i) wBase).mp hwBase_cocycle⟩
    -- The unified decomposition says `z = δ⁰ u + refine(wZ)`.
    have hz_eq : z = deltaBdd 𝒟₁ u + ρ.refineZ1Bdd wZ := by
      apply Subtype.ext
      funext α β
      have hdec := hdecomp α β
      -- Compare the restricted `w` term with `refine(wZ)` pointwise on `W_α ∩ W_β`.
      have hw_restrict :
          BddHolo.restrict (X := X)
              (inf_le_inf (hWsub α) (hWsub β)) (w (ρ.r α) (ρ.r β)) =
            BddHolo.restrict (X := X)
              (inf_le_inf (ρ.hsub α) (ρ.hsub β))
              (wBase (ρ.r α) (ρ.r β)) := by
        apply Subtype.ext
        apply holo_ext_pointwise
        intro x hx
        dsimp [wBase]
        rw [BddHolo.congr_apply]
      rw [hdec, hw_restrict]
      rfl
    refine ⟨h1BddMk 𝒟₀ wZ, ?_⟩
    rw [BddRefinement.refineH1Bdd_mk]
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    refine ⟨-u, ?_⟩
    -- `refine(wZ) - z = δ⁰ (-u)` in `Z1Bdd 𝒟₁`.
    have hsub : z - ρ.refineZ1Bdd wZ = deltaBdd 𝒟₁ u := by
      rw [hz_eq]
      abel
    rw [map_neg]
    have hneg : ρ.refineZ1Bdd wZ - z = -deltaBdd 𝒟₁ u := by
      rw [← hsub]
      abel
    exact hneg.symm


/-- Pointwise cocycle condition for an ordinary holomorphic `1`-cocycle on the inner cover. -/
lemma isHoloCocycle_of_cechDelta1_eq_zero (𝒟 : ChartDiskCover X)
    (z : Cochain1 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover)
    (hz : cechDelta1 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover z = 0) :
    IsHoloCocycle (fun α => 𝒟.innerDisk α) (fun α β => z α β) := by
  intro α β γ x hxα hxβ hxγ
  have h := congrFun (congrFun (congrFun hz α) β) γ
  have hval := congrArg
    (fun f : Holo (X := X)
      ((((𝒟.innerFiniteCover.U α ⊓ 𝒟.innerFiniteCover.U β) ⊓
        𝒟.innerFiniteCover.U γ) : Opens X)) => f.1
      ⟨x, mem_inf_mk (mem_inf_mk hxα hxβ) hxγ⟩) h
  change (holoRes (X := X)
        (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (z β γ)).1
        ⟨x, mem_inf_mk (mem_inf_mk hxα hxβ) hxγ⟩ -
      (holoRes (X := X)
        (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (z α γ)).1
        ⟨x, mem_inf_mk (mem_inf_mk hxα hxβ) hxγ⟩ +
      (holoRes (X := X) inf_le_left (z α β)).1
        ⟨x, mem_inf_mk (mem_inf_mk hxα hxβ) hxγ⟩ = 0 at hval
  change (z β γ).1 ⟨x, mem_inf_mk hxβ hxγ⟩ -
      (z α γ).1 ⟨x, mem_inf_mk hxα hxγ⟩ +
      (z α β).1 ⟨x, mem_inf_mk hxα hxβ⟩ = 0 at hval
  exact hval

/-- **Surjectivity of `jBdd`.**  Every ordinary holomorphic Čech cocycle class on the
inner cover is represented by a bounded cocycle.  Use the unbounded unified lemma with
the three concentric levels `inner ⋐ outer ⋐ enlarged outer` to split the cocycle into
an ordinary coboundary plus a cocycle bounded on the inner cover. -/
theorem jBdd_surjective [CompactSpace X] (𝒟 : ChartDiskCover X) :
    Function.Surjective (jBdd 𝒟) := by
  classical
  have hRext : ∀ k : Fin 𝒟.n, ∃ R', 𝒟.outerRadius k < R' ∧
      Metric.closedBall (extChartAt 𝓘(ℂ) (𝒟.center k) (𝒟.center k)) R' ⊆
        (extChartAt 𝓘(ℂ) (𝒟.center k)).target := by
    intro k
    exact exists_outerRadius_closedBall_subset_target (𝒟.center k)
      (𝒟.outerRadius_pos k) (𝒟.closedBall_outer_subset_target k)
  choose Rext hRext_gt hRext_target using hRext
  let D : ChartDiskThreeLevel X :=
    { n := 𝒟.n
      center := 𝒟.center
      midRadius := 𝒟.outerRadius
      outerRadius := Rext
      mid_pos := 𝒟.outerRadius_pos
      mid_lt_outer := hRext_gt
      outer_closedBall_subset_target := hRext_target }
  have hDmid : ∀ k : Fin 𝒟.n, D.midDisk k = 𝒟.U k := by
    intro k
    exact (𝒟.outerDisk_eq k).symm
  have hWsub : ∀ α : Fin 𝒟.n, 𝒟.innerDisk α ≤ D.midDisk α := by
    intro α
    rw [hDmid α]
    exact 𝒟.inner_subset_outer α
  intro q
  induction q using QuotientAddGroup.induction_on with
  | H z =>
    have hzHolo : IsHoloCocycle (fun α => 𝒟.innerDisk α)
        (fun α β => z.1 α β) :=
      isHoloCocycle_of_cechDelta1_eq_zero 𝒟 z.1 z.2
    obtain ⟨u, w, hw, hdecomp⟩ :=
      unified_holo_refinement_extension (X := X) (m := 𝒟.n)
        (W := fun α => 𝒟.innerDisk α) (D := D) (τ := fun α => α)
        𝒟.inner_covers hWsub (fun α β => z.1 α β) hzHolo
    -- Transport the outer cocycle to the outer cover of `𝒟`.
    let wO : BddCochain1Outer 𝒟 := fun i j =>
      BddHolo.congr (by rw [hDmid i, hDmid j]) (w i j)
    have hwO_cocycle : IsBddCocycle (fun i => 𝒟.U i) wO := by
      intro i j k x hxi hxj hxk
      have hxiD : x ∈ D.midDisk i := by rw [hDmid i]; exact hxi
      have hxjD : x ∈ D.midDisk j := by rw [hDmid j]; exact hxj
      have hxkD : x ∈ D.midDisk k := by rw [hDmid k]; exact hxk
      have hwi := hw i j k x hxiD hxjD hxkD
      have hjk : (wO j k).1.1 ⟨x, mem_inf_mk hxj hxk⟩ =
          (w j k).1.1 ⟨x, mem_inf_mk hxjD hxkD⟩ := by
        dsimp [wO]
        rw [BddHolo.congr_apply]
      have hik : (wO i k).1.1 ⟨x, mem_inf_mk hxi hxk⟩ =
          (w i k).1.1 ⟨x, mem_inf_mk hxiD hxkD⟩ := by
        dsimp [wO]
        rw [BddHolo.congr_apply]
      have hij : (wO i j).1.1 ⟨x, mem_inf_mk hxi hxj⟩ =
          (w i j).1.1 ⟨x, mem_inf_mk hxiD hxjD⟩ := by
        dsimp [wO]
        rw [BddHolo.congr_apply]
      rw [hjk, hik, hij]
      exact hwi
    let s : Z1BddOuter 𝒟 :=
      ⟨wO, (isBddCocycle_iff_delta1_eq_zero (fun i => 𝒟.U i) wO).mp hwO_cocycle⟩
    let wInnerZ : Z1Bdd 𝒟 := rhoBddOuter 𝒟 s
    refine ⟨h1BddMk 𝒟 wInnerZ, ?_⟩
    rw [jBdd_mk]
    -- Move `z` to the Euler-characteristic kernel type (definitionally the same).
    let zE : ↥(RiemannSurface.EulerCharacteristic.cechDelta1Linear
        (ℱ := holomorphicSheaf (X := X)) 𝒟.innerFiniteCover).ker := ⟨z.1, z.2⟩
    have hz_mk : (QuotientAddGroup.mk z : CechH1
        (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover) =
        QuotientAddGroup.mk zE := rfl
    rw [hz_mk]
    -- Show the ordinary cocycle class of `z` equals that of the bounded inner cocycle.
    apply (Submodule.Quotient.eq
      (p := RiemannSurface.EulerCharacteristic.coboundarySubmodule
        (ℱ := holomorphicSheaf (X := X)) 𝒟.innerFiniteCover)).mpr
    change ∃ c : Cochain0 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover,
      cechDelta0 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover c =
        (bddZ1ToCechZ1 𝒟 wInnerZ - zE).1
    refine ⟨fun α => -u α, ?_⟩
    -- Decomposition of the ordinary cocycle: `z = δ⁰ u + rho(wO)`.
    have hz_decomp : z.1 =
        cechDelta0 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover
          (fun α => u α) +
        bddCochain1ToHolo 𝒟 (rhoCochain 𝒟 wO) := by
      funext α β
      have hterm : ∀ α β,
          holoRes (X := X) (inf_le_inf (hWsub α) (hWsub β)) (w α β).toHolo =
            bddCochain1ToHolo 𝒟 (rhoCochain 𝒟 wO) α β := by
        intro α β
        apply Subtype.ext
        funext x
        change (holoRes (X := X)
            (inf_le_inf (hWsub α) (hWsub β)) (w α β).toHolo).1 x =
          (bddCochain1ToHolo 𝒟 (rhoCochain 𝒟 wO) α β).1 x
        rw [holoRes_apply_value]
        change (w α β).1.1 ⟨x.1, _⟩ =
          (rhoCochain 𝒟 wO α β).toHolo.1 x
        rw [rhoCochain_apply]
        change (w α β).1.1 ⟨x.1, _⟩ =
          (BddHolo.restrict (X := X) (innerInter_le_outerInter 𝒟 α β)
            (wO α β)).1.1 x
        rw [BddHolo.restrict_apply]
        dsimp [wO]
        rw [BddHolo.congr_apply]
      have h := hdecomp α β
      rw [h, hterm α β]
      rfl
    -- Finish the quotient comparison.
    have hsubC : (bddZ1ToCechZ1 𝒟 wInnerZ - zE).1 =
        -(cechDelta0 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover
          (fun α => u α)) := by
      change (bddCochain1ToHolo 𝒟
        (rhoCochain 𝒟 wO)) - z.1 = _
      rw [hz_decomp]
      abel
    rw [hsubC]
    change cechDelta0 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover
        (-(fun α => u α)) =
      -(cechDelta0 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover
        (fun α => u α))
    exact map_neg (cechDelta0 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover)
      (fun α => u α)


/-- **Injectivity of `jBdd`.**  A bounded cocycle which is an ordinary coboundary is a
bounded coboundary: its ordinary primitive is a holomorphic `0`-cochain with bounded
differences, hence is bounded by the finite-cover boundary argument. -/
theorem jBdd_injective [CompactSpace X] (𝒟 : ChartDiskCover X) :
    Function.Injective (jBdd 𝒟) := by
  classical
  have hker : ∀ y : H1Bdd 𝒟, jBdd 𝒟 y = 0 → y = 0 := by
    intro y hy0
    induction y using Submodule.Quotient.induction_on with
    | _ z =>
      have hz0 : jBdd 𝒟 (h1BddMk 𝒟 z) = 0 := hy0
      rw [jBdd_mk] at hz0
      -- Extract an ordinary holomorphic primitive `c` of the bounded cocycle `z`.
      have hzE : (QuotientAddGroup.mk (bddZ1ToCechZ1 𝒟 z) : CechH1
          (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover) = 0 := hz0
      have hmem : (bddZ1ToCechZ1 𝒟 z) ∈
          RiemannSurface.EulerCharacteristic.coboundarySubmodule
            (ℱ := holomorphicSheaf (X := X)) 𝒟.innerFiniteCover := by
        have hzE' : (Submodule.Quotient.mk
            (p := RiemannSurface.EulerCharacteristic.coboundarySubmodule
              (ℱ := holomorphicSheaf (X := X)) 𝒟.innerFiniteCover)
            (bddZ1ToCechZ1 𝒟 z)) = 0 := hzE
        exact (Submodule.Quotient.mk_eq_zero (p :=
          RiemannSurface.EulerCharacteristic.coboundarySubmodule
            (ℱ := holomorphicSheaf (X := X)) 𝒟.innerFiniteCover)).mp hzE' 
      rcases hmem with ⟨c, hc⟩
      -- The ordinary primitive `c` has bounded differences (equal to `z`), hence is bounded.
      let uHolo : ∀ α : Fin 𝒟.n, Holo (X := X) (𝒟.innerDisk α) := fun α => c α
      have hdelta : ∀ α β,
          cechDelta0 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover c α β =
            bddToHolo (X := X) (z.1 α β) := by
        intro α β
        have h := congrFun (congrFun hc α) β
        change cechDelta0 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover c α β =
          bddToHolo (X := X) (z.1 α β) at h
        exact h
      have hdiff : ∀ α β : Fin 𝒟.n, ∃ C,
          ∀ x (hxα : x ∈ 𝒟.innerDisk α) (hxβ : x ∈ 𝒟.innerDisk β),
            ‖(uHolo β).1 ⟨x, hxβ⟩ - (uHolo α).1 ⟨x, hxα⟩‖ ≤ C := by
        intro α β
        refine ⟨‖z.1 α β‖, ?_⟩
        intro x hxα hxβ
        have hpt := congrArg
          (fun f : Holo (X := X) (𝒟.innerDisk α ⊓ 𝒟.innerDisk β) =>
            f.1 ⟨x, mem_inf_mk hxα hxβ⟩) (hdelta α β)
        have hpt' : (uHolo β).1 ⟨x, hxβ⟩ - (uHolo α).1 ⟨x, hxα⟩ =
            (z.1 α β).1.1 ⟨x, mem_inf_mk hxα hxβ⟩ := by
          change (uHolo β).1 ⟨x, hxβ⟩ - (uHolo α).1 ⟨x, hxα⟩ =
            (bddToHolo (X := X) (z.1 α β)).1 ⟨x, mem_inf_mk hxα hxβ⟩ at hpt
          exact hpt
        rw [hpt']
        exact BddHolo.norm_toFun_le (z.1 α β) ⟨x, mem_inf_mk hxα hxβ⟩
      have hbdd_u := bounded_of_bounded_differences (fun α => 𝒟.innerDisk α)
        𝒟.inner_covers (fun α => isCompact_closure_innerDisk 𝒟 α) uHolo hdiff
      choose Cu hCu using hbdd_u
      let uBdd : BddCochain0 𝒟 := fun α =>
        bddHoloOfHoloBounded (uHolo α) ⟨Cu α, fun x => hCu α x.1 x.2⟩
      -- `z = δ⁰ uBdd`, so the class of `z` is zero.
      have hz_delta : z = deltaBdd 𝒟 uBdd := by
        apply Subtype.ext
        funext α β
        apply Subtype.ext
        have h := hdelta α β
        change bddToHolo (X := X) (z.1 α β) =
          cechDelta0 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover c α β
        exact h.symm
      have hzclass : (h1BddMk 𝒟 z : H1Bdd 𝒟) = 0 := by
        rw [h1BddMk_eq]
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨uBdd, hz_delta.symm⟩
      exact hzclass
  intro y₁ y₂ hy
  exact sub_eq_zero.mp (hker (y₁ - y₂) (by rw [map_sub, hy, sub_self]))

/-- Finiteness of bounded Čech cohomology on every chart-disk cover. -/
theorem finiteDimensional_H1Bdd_chartDisk [CompactSpace X] (𝒟 : ChartDiskCover X) :
    FiniteDimensional ℂ (H1Bdd 𝒟) :=
  finiteDimensional_H1Bdd_of_leray 𝒟 (bddLeraySurj_of_chartDiskCover 𝒟)

/-- Finiteness of ordinary holomorphic Čech cohomology on every chart-disk cover. -/
theorem finiteDimensional_cechH1_holomorphic [CompactSpace X] (𝒟 : ChartDiskCover X) :
    FiniteDimensional ℂ (CechH1 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover) := by
  haveI := finiteDimensional_H1Bdd_chartDisk 𝒟
  exact FiniteDimensional.of_surjective (jBdd 𝒟) (jBdd_surjective 𝒟)

/-- The natural map `jBdd` identifies bounded and ordinary holomorphic Čech `H¹` for every
chart-disk cover. -/
theorem jBdd_bijective [CompactSpace X] (𝒟 : ChartDiskCover X) :
    Function.Bijective (jBdd 𝒟) :=
  ⟨jBdd_injective 𝒟, jBdd_surjective 𝒟⟩

/-- The dimension of ordinary holomorphic Čech `H¹` equals that of bounded Čech `H¹`. -/
theorem finrank_cechH1_eq_finrank_H1Bdd [CompactSpace X] (𝒟 : ChartDiskCover X) :
    Module.finrank ℂ (CechH1 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover) =
      Module.finrank ℂ (H1Bdd 𝒟) := by
  haveI := finiteDimensional_H1Bdd_chartDisk 𝒟
  haveI := finiteDimensional_cechH1_holomorphic 𝒟
  exact (LinearEquiv.ofBijective (jBdd 𝒟) (jBdd_bijective 𝒟)).symm.finrank_eq

/-- Refinement upper bound for bounded Čech cohomology of any chart-disk refinement. -/
theorem finrank_H1Bdd_le_of_refinement [CompactSpace X]
    {𝒟₀ 𝒟₁ : ChartDiskCover X} (ρ : BddRefinement 𝒟₀ 𝒟₁) :
    Module.finrank ℂ (H1Bdd 𝒟₁) ≤ Module.finrank ℂ (H1Bdd 𝒟₀) :=
  finrank_H1Bdd_le_of_leray_and_refinement_surjective ρ
    (bddLeraySurj_of_chartDiskCover 𝒟₀) (surjective_refineH1Bdd ρ)

end RefinementExtensionApplications

/-! ## Closed range of the bounded coboundary and normed `H1Bdd`

Following `SerreDuality.md` §6.3: finite-dimensionality of `H1Bdd` gives a finite-dimensional
algebraic complement `W` to the coboundary range `M`.  Quotienting the cochain space by the
kernel of `δ⁰` makes `(δ⁰, inclusion of W)` a continuous linear bijection onto `Z1Bdd 𝒟`;
the Banach open mapping theorem then identifies `M` as the image of a closed subspace under a
homeomorphism, hence `M` is closed. -/

/-- The range of the bounded coboundary is closed on a compact chart-disk cover. -/
theorem isClosed_range_deltaBdd [CompactSpace X] (𝒟 : ChartDiskCover X) :
    IsClosed (LinearMap.range (deltaBdd 𝒟).toLinearMap : Set (Z1Bdd 𝒟)) := by
  set M : Submodule ℂ (Z1Bdd 𝒟) := LinearMap.range (deltaBdd 𝒟).toLinearMap
  haveI : FiniteDimensional ℂ (H1Bdd 𝒟) := finiteDimensional_H1Bdd_chartDisk 𝒟
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl M
  haveI : FiniteDimensional ℂ W :=
    (Submodule.quotientEquivOfIsCompl M W hW).finiteDimensional
  set K : Submodule ℂ (BddCochain0 𝒟) := (deltaBdd 𝒟).ker
  have hKclosed : IsClosed (K : Set (BddCochain0 𝒟)) := (deltaBdd 𝒟).isClosed_ker
  haveI : CompleteSpace (BddCochain0 𝒟 ⧸ K) := inferInstance
  have hWclosed : IsClosed (W : Set (Z1Bdd 𝒟)) := W.closed_of_finiteDimensional
  haveI : CompleteSpace W := hWclosed.completeSpace_coe
  let δbar : (BddCochain0 𝒟 ⧸ K) →L[ℂ] Z1Bdd 𝒟 :=
    K.liftQL (deltaBdd 𝒟) (le_rfl)
  have hδbar_range : δbar.range = M := by
    change LinearMap.range (K.liftQ (deltaBdd 𝒟).toLinearMap le_rfl) = M
    rw [Submodule.range_liftQ]
  have hδbar_ker : δbar.ker = ⊥ := by
    change LinearMap.ker (K.liftQ (deltaBdd 𝒟).toLinearMap le_rfl) = ⊥
    rw [Submodule.ker_liftQ]
    have hKker : K = LinearMap.ker (deltaBdd 𝒟).toLinearMap := rfl
    rw [← hKker]
    exact Submodule.mkQ_map_self K
  let T : (BddCochain0 𝒟 ⧸ K) × W →L[ℂ] Z1Bdd 𝒟 :=
    δbar.coprod W.subtypeL
  have hT_range : T.range = ⊤ := by
    change (δbar.coprod W.subtypeL).range = ⊤
    rw [ContinuousLinearMap.range_coprod, hδbar_range]
    have hWrange : W.subtypeL.range = W := by
      change W.subtype.range = W
      exact Submodule.range_subtype W
    rw [hWrange, hW.sup_eq_top]
  have hT_ker : T.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨q, w⟩ hq
    have hzero : δbar q + (w : Z1Bdd 𝒟) = 0 := by
      simpa [T, Submodule.liftQL_apply] using hq
    have hwM : (w : Z1Bdd 𝒟) ∈ M := by
      have hneg : -(w : Z1Bdd 𝒟) ∈ M := by
        rw [← hδbar_range]
        refine ⟨q, ?_⟩
        exact eq_neg_of_add_eq_zero_left hzero
      simpa using M.neg_mem hneg
    have hw0 : w = 0 := by
      have hwbot : (w : Z1Bdd 𝒟) ∈ (⊥ : Submodule ℂ (Z1Bdd 𝒟)) := by
        rw [← hW.disjoint.eq_bot]
        exact ⟨hwM, w.2⟩
      exact Subtype.ext (by simpa using hwbot)
    subst hw0
    have hq0 : δbar q = 0 := by simpa using hzero
    have hqbot : q ∈ (⊥ : Submodule ℂ (BddCochain0 𝒟 ⧸ K)) := by
      rw [← hδbar_ker]
      exact hq0
    have hqzero : q = 0 := by simpa using hqbot
    exact Prod.ext hqzero rfl
  have hT_inj : Function.Injective T := by
    intro x y hxy
    have hmem : x - y ∈ T.ker := by
      change T (x - y) = 0
      rw [show T (x - y) = T x - T y from
        (T : (BddCochain0 𝒟 ⧸ K) × W →ₗ[ℂ] Z1Bdd 𝒟).map_sub x y, hxy, sub_self]
    rw [hT_ker] at hmem
    have hsub : x - y = 0 := by simpa using hmem
    exact sub_eq_zero.mp hsub
  have hT_surj : Function.Surjective T := by
    intro y
    have hy : y ∈ T.range := by
      rw [hT_range]
      trivial
    rcases hy with ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  have hT_open : IsOpenMap T := by
    have h := ContinuousLinearMap.isOpenMap (𝕜 := ℂ) (𝕜' := ℂ)
      (σ := RingHom.id ℂ) (σ' := RingHom.id ℂ)
      (E := (BddCochain0 𝒟 ⧸ K) × W) (F := Z1Bdd 𝒟)
      (f := T) hT_surj
    simpa using h
  let S : Set ((BddCochain0 𝒟 ⧸ K) × W) := Set.univ ×ˢ ({0} : Set W)
  have hSclosed : IsClosed S := isClosed_univ.prod isClosed_singleton
  have hImage : T '' S = (M : Set (Z1Bdd 𝒟)) := by
    ext x
    constructor
    · rintro ⟨⟨q, w⟩, ⟨-, hw⟩, rfl⟩
      have hw0 : w = 0 := Set.mem_singleton_iff.mp hw
      subst hw0
      have heq : T (q, (0 : W)) = δbar q := by
        simp [T]
      rw [heq, ← hδbar_range]
      exact ⟨q, rfl⟩
    · intro hx
      rw [← hδbar_range] at hx
      rcases hx with ⟨q, hq⟩
      refine ⟨(q, 0), ⟨Set.mem_univ _, rfl⟩, ?_⟩
      have heq : T (q, (0 : W)) = δbar q := by
        simp [T]
      rw [heq]
      simpa using hq
  have hcompl : (T '' S)ᶜ = T '' Sᶜ := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, rfl⟩ := hT_surj x
      refine ⟨y, ?_, rfl⟩
      intro hy
      exact hx ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩ hx
      rcases hx with ⟨z, hz, hzy⟩
      have hzy' : z = y := hT_inj hzy
      subst hzy'
      exact hy hz
  have hImage_closed : IsClosed (T '' S) := by
    rw [← isOpen_compl_iff, hcompl]
    exact hT_open Sᶜ (isOpen_compl_iff.mpr hSclosed)
  simpa [hImage, M] using hImage_closed

/-- The quotient normed group structure on bounded Čech `H¹`. -/
noncomputable instance h1BddNormedAddCommGroup [CompactSpace X] (𝒟 : ChartDiskCover X) :
    NormedAddCommGroup (H1Bdd 𝒟) := by
  haveI : IsClosed (LinearMap.range (deltaBdd 𝒟).toLinearMap : Set (Z1Bdd 𝒟)) :=
    isClosed_range_deltaBdd 𝒟
  exact Submodule.Quotient.normedAddCommGroup (M := Z1Bdd 𝒟)
    (S := LinearMap.range (deltaBdd 𝒟).toLinearMap)

/-- The quotient normed space structure on bounded Čech `H¹`. -/
noncomputable instance h1BddNormedSpace [CompactSpace X] (𝒟 : ChartDiskCover X) :
    NormedSpace ℂ (H1Bdd 𝒟) := by
  haveI : IsClosed (LinearMap.range (deltaBdd 𝒟).toLinearMap : Set (Z1Bdd 𝒟)) :=
    isClosed_range_deltaBdd 𝒟
  exact Submodule.Quotient.normedSpace (𝕜 := ℂ) (M := Z1Bdd 𝒟)
    (S := LinearMap.range (deltaBdd 𝒟).toLinearMap)

end RiemannSurface.CechBound

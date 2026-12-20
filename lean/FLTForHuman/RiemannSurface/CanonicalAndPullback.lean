import FLTForHuman.RiemannSurface.LineBundleGeometry
import FLTForHuman.RiemannSurface.HoloOneForm

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open TopologicalSpace

namespace RiemannSurface.LineBundle

open RiemannSurface.Sheaf

/-! ## Pullback of holomorphic line bundles and sections -/

section Pullback

variable {X Y : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Pullback of a finite open cover along a continuous map `φ : Y → X`. -/
noncomputable def pullbackCover (φ : Y → X) (hφ : Continuous φ) (𝒰 : FiniteCover X) :
    FiniteCover Y where
  n := 𝒰.n
  U i := ⟨φ ⁻¹' (𝒰.U i : Set X), hφ.isOpen_preimage _ (𝒰.U i).isOpen⟩
  covers := by
    apply le_antisymm le_top
    intro y _
    have hy : φ y ∈ (⨆ i, 𝒰.U i) := by rw [𝒰.covers]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy
    exact Opens.mem_iSup.mpr ⟨i, hi⟩

@[simp]
lemma pullbackCover_n (φ : Y → X) (hφ : Continuous φ) (𝒰 : FiniteCover X) :
    (pullbackCover φ hφ 𝒰).n = 𝒰.n := rfl

@[simp]
lemma pullbackCover_U (φ : Y → X) (hφ : Continuous φ) (𝒰 : FiniteCover X) (i : Fin 𝒰.n) :
    ((pullbackCover φ hφ 𝒰).U i : Set Y) = φ ⁻¹' (𝒰.U i : Set X) := rfl

/-- Pullback of a holomorphic function `f ∈ O_X(U)` along a holomorphic map `φ : Y → X`. -/
noncomputable def holoPullback (φ : Y → X) (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (U : Opens X) (f : Holo (X := X) U) :
    Holo (X := Y) ⟨φ ⁻¹' (U : Set X), hφ.continuous.isOpen_preimage _ U.isOpen⟩ :=
  let U' : Opens Y := ⟨φ ⁻¹' (U : Set X), hφ.continuous.isOpen_preimage _ U.isOpen⟩
  ⟨fun y : U' => f.1 ⟨φ y.1, y.2⟩, by
    intro y
    have hmd_ext : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (extendByZero U f.1) (φ y.1) :=
      mdifferentiableAt_extendByZero (X := X) U f.2 y.2
    have hφ_val : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : U' => φ z.1) y :=
      MDifferentiableAt.comp (f := Subtype.val) y (g := φ)
        (hφ y.1) (mdifferentiable_subtype_val (X := Y) U' y)
    have hmd_comp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun z : U' => extendByZero U f.1 (φ z.1)) y :=
      MDifferentiableAt.comp (f := fun z : U' => φ z.1) y
        (g := extendByZero U f.1) hmd_ext hφ_val
    refine hmd_comp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [extendByZero]
    have hmem : φ z.1 ∈ U := z.2
    rw [dite_eq_left hmem]⟩

@[simp]
lemma holoPullback_apply (φ : Y → X) (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (U : Opens X) (f : Holo (X := X) U)
    (y : (⟨φ ⁻¹' (U : Set X), hφ.continuous.isOpen_preimage _ U.isOpen⟩ : Opens Y)) :
    (holoPullback φ hφ U f).1 y = f.1 ⟨φ y.1, y.2⟩ := rfl

/-- Pullback of a unit holomorphic function `g ∈ O_X^*(U)` along `φ : Y → X`. -/
noncomputable def unitHoloPullback (φ : Y → X) (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (U : Opens X) (g : UnitHolo (X := X) U) :
    UnitHolo (X := Y) ⟨φ ⁻¹' (U : Set X), hφ.continuous.isOpen_preimage _ U.isOpen⟩ :=
  let gHolo : Holo (X := X) U := ⟨fun x => (g.toMul.1 x : ℂ), g.toMul.2⟩
  let gPull := holoPullback φ hφ U gHolo
  Additive.ofMul ⟨fun y => Units.mk0 (gPull.1 y) (Units.ne_zero _), by
    change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun y => gPull.1 y)
    exact gPull.2⟩

@[simp]
lemma unitHoloPullback_toMul_apply (φ : Y → X) (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (U : Opens X) (g : UnitHolo (X := X) U)
    (y : (⟨φ ⁻¹' (U : Set X), hφ.continuous.isOpen_preimage _ U.isOpen⟩ : Opens Y)) :
    ((unitHoloPullback φ hφ U g).toMul.1 y : ℂ) = (g.toMul.1 ⟨φ y.1, y.2⟩ : ℂ) := rfl

private lemma unitHolo_extY {U : Opens Y} {g h : UnitHolo (X := Y) U}
    (H : ∀ y : U, (g.toMul.1 y : ℂ) = (h.toMul.1 y : ℂ)) : g = h := by
  apply Additive.ext
  apply Subtype.ext
  funext y
  exact Units.ext (H y)

/-- Pullback `φ^* L` of a bundled holomorphic line bundle along `φ : Y → X`. -/
noncomputable def pullback (φ : Y → X) (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (L : HoloLineBundle X) : HoloLineBundle Y :=
  let 𝒰' := pullbackCover φ hφ.continuous L.cover
  ⟨𝒰',
    { g := fun i j =>
        unitHoloPullback φ hφ (L.cover.U i ⊓ L.cover.U j) (L.bundle.transition i j)
      cocycle := by
        funext i j k
        have hcoc := L.bundle.cocycle_mul i j k
        apply unitHolo_extY
        intro y
        have hyX : φ y.1 ∈ (L.cover.U i ⊓ L.cover.U j) ⊓ L.cover.U k :=
          ⟨⟨y.2.1.1, y.2.1.2⟩, y.2.2⟩
        have hcoc_y := congrArg
          (fun u : ↥(unitHoloSubgroup (X := X) _) => (u.1 ⟨φ y.1, hyX⟩ : ℂ)) hcoc
        have hcoc_eval :
            ((L.bundle.transition j k).toMul.1 ⟨φ y.1, y.2.1.2, y.2.2⟩ : ℂ) *
              ((L.bundle.transition i k).toMul.1 ⟨φ y.1, y.2.1.1, y.2.2⟩ : ℂ)⁻¹ *
              ((L.bundle.transition i j).toMul.1 ⟨φ y.1, y.2.1.1, y.2.1.2⟩ : ℂ) = 1 := by
          simpa [unitHoloResMonoid_apply] using hcoc_y
        change ((unitHoloRes (X := Y) _ _ - unitHoloRes (X := Y) _ _ +
          unitHoloRes (X := Y) _ _ : UnitHolo (X := Y) _).toMul.1 y : ℂ) = 1
        have hadd : ∀ (a b : UnitHolo (X := Y) ((𝒰'.U i ⊓ 𝒰'.U j) ⊓ 𝒰'.U k)) (z),
            ((a + b).toMul.1 z : ℂ) = (a.toMul.1 z : ℂ) * (b.toMul.1 z : ℂ) := by
          intro a b z; simp [toMul_add]
        have hsub : ∀ (a b : UnitHolo (X := Y) ((𝒰'.U i ⊓ 𝒰'.U j) ⊓ 𝒰'.U k)) (z),
            ((a - b).toMul.1 z : ℂ) = (a.toMul.1 z : ℂ) * ((b.toMul.1 z : ℂ))⁻¹ := by
          intro a b z; simp [sub_eq_add_neg, toMul_add, toMul_neg]
        rw [hadd, hsub]
        change ((L.bundle.transition j k).toMul.1 ⟨φ y.1, y.2.1.2, y.2.2⟩ : ℂ) *
            (((L.bundle.transition i k).toMul.1 ⟨φ y.1, y.2.1.1, y.2.2⟩ : ℂ))⁻¹ *
            ((L.bundle.transition i j).toMul.1 ⟨φ y.1, y.2.1.1, y.2.1.2⟩ : ℂ) = 1
        exact hcoc_eval }⟩

/-- Pullback linear map on global sections `H⁰(X, L) →ₗ[ℂ] H⁰(Y, φ^* L)`. -/
noncomputable def pullbackSection (φ : Y → X) (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (L : HoloLineBundle X) :
    H0 L →ₗ[ℂ] H0 (pullback φ hφ L) where
  toFun s :=
    ⟨fun i => holoPullback φ hφ (L.cover.U i) (s.1 i),
     by
      intro i j
      ext y
      have hs := congrFun (congrArg Subtype.val (s.2 i j)) ⟨φ y.1, y.2.1, y.2.2⟩
      change (s.1 i).1 ⟨φ y.1, y.2.1⟩ =
        ((L.bundle.transition i j).toMul.1 ⟨φ y.1, y.2.1, y.2.2⟩ : ℂ) *
          (s.1 j).1 ⟨φ y.1, y.2.2⟩ at hs
      change (s.1 i).1 ⟨φ y.1, y.2.1⟩ =
        ((unitHoloPullback φ hφ (L.cover.U i ⊓ L.cover.U j)
          (L.bundle.transition i j)).toMul.1 y : ℂ) *
          (s.1 j).1 ⟨φ y.1, y.2.2⟩
      have htrans : ((unitHoloPullback φ hφ (L.cover.U i ⊓ L.cover.U j)
          (L.bundle.transition i j)).toMul.1 y : ℂ) =
          ((L.bundle.transition i j).toMul.1 ⟨φ y.1, y.2.1, y.2.2⟩ : ℂ) := rfl
      rw [htrans]
      exact hs⟩
  map_add' s t := by
    apply Subtype.ext; funext i; ext y; rfl
  map_smul' c s := by
    apply Subtype.ext; funext i; ext y; rfl

@[simp]
lemma pullbackSection_apply (φ : Y → X) (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (L : HoloLineBundle X) (s : H0 L) (i : Fin L.cover.n)
    (y : (pullback φ hφ L).cover.U i) :
    ((pullbackSection φ hφ L s).1 i).1 y = (s.1 i).1 ⟨φ y.1, y.2⟩ := rfl

end Pullback

/-! ## Canonical bundle `K_X` and equivalence `H⁰(K_X) ≃ₗ[ℂ] HoloOneForm 𝒟` -/

section CanonicalBundle

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

attribute [local instance] Classical.propDecidable

/-- Finite cover by inner disks of a `ChartDiskCover`, preserving `n` and `innerDisk` definitionally. -/
noncomputable def innerCover (𝒟 : ChartDiskCover X) : FiniteCover X where
  n := 𝒟.n
  U := 𝒟.innerDisk
  covers := by
    apply le_antisymm le_top
    intro x _
    obtain ⟨i, hi⟩ := 𝒟.exists_mem_innerDisk x
    exact Opens.mem_iSup.mpr ⟨i, hi⟩

@[simp] lemma innerCover_n (𝒟 : ChartDiskCover X) : (innerCover 𝒟).n = 𝒟.n := rfl
@[simp] lemma innerCover_U (𝒟 : ChartDiskCover X) (i : Fin 𝒟.n) :
    (innerCover 𝒟).U i = 𝒟.innerDisk i := rfl

private lemma mem_chartOverlap_of_mem_inter {𝒟 : ChartDiskCover X} {i j : Fin 𝒟.n} {P : X}
    (hP : P ∈ (𝒟.innerDisk i ⊓ 𝒟.innerDisk j : Opens X)) :
    extChartAt 𝓘(ℂ) (𝒟.center i) P ∈ chartOverlap 𝒟 i j := by
  refine ⟨⟨P, hP.1, rfl⟩, ?_⟩
  rw [(extChartAt 𝓘(ℂ) (𝒟.center i)).left_inv (𝒟.inner_subset_chart_source i hP.1)]
  exact hP.2

/-- Local coordinate transition derivative `P ↦ deriv (chartTransition 𝒟 i j) (e_i P)` on
`innerDisk i ⊓ innerDisk j`. -/
private lemma holoRes_eval {U V : Opens X} (h : V ≤ U) (f : Holo (X := X) U) (x : V) :
    (holoRes (X := X) h f).1 x = f.1 ⟨x.1, h x.2⟩ := rfl

private noncomputable def canonicalTransFun (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n)
    (P : (𝒟.innerDisk i ⊓ 𝒟.innerDisk j : Opens X)) : ℂ :=
  deriv (chartTransition 𝒟 i j) (extChartAt 𝓘(ℂ) (𝒟.center i) P.1)

private lemma canonicalTransFun_mdiff (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (canonicalTransFun 𝒟 i j) := by
  intro P
  have hP_ov : extChartAt 𝓘(ℂ) (𝒟.center i) P.1 ∈ chartOverlap 𝒟 i j :=
    mem_chartOverlap_of_mem_inter P.2
  have hAn : AnalyticAt ℂ (chartTransition 𝒟 i j) (extChartAt 𝓘(ℂ) (𝒟.center i) P.1) :=
    analyticAt_chartTransition i j hP_ov
  have hDeriv_at : DifferentiableAt ℂ (deriv (chartTransition 𝒟 i j))
      (extChartAt 𝓘(ℂ) (𝒟.center i) P.1) :=
    hAn.deriv.differentiableAt
  have hP_src : P.1 ∈ (chartAt ℂ (𝒟.center i)).source := by
    rw [← extChartAt_source (I := 𝓘(ℂ))]
    exact 𝒟.inner_subset_chart_source i P.2.1
  have h_ei : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (extChartAt 𝓘(ℂ) (𝒟.center i)) P.1 :=
    mdifferentiableAt_extChartAt (I := 𝓘(ℂ)) hP_src
  have hDeriv_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (deriv (chartTransition 𝒟 i j))
      (extChartAt 𝓘(ℂ) (𝒟.center i) P.1) :=
    hDeriv_at.mdifferentiableAt
  have hVal_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun Q : (𝒟.innerDisk i ⊓ 𝒟.innerDisk j : Opens X) =>
        extChartAt 𝓘(ℂ) (𝒟.center i) Q.1) P :=
    MDifferentiableAt.comp (f := Subtype.val) P
      (g := extChartAt 𝓘(ℂ) (𝒟.center i)) h_ei
      (mdifferentiable_subtype_val (X := X) (𝒟.innerDisk i ⊓ 𝒟.innerDisk j) P)
  exact MDifferentiableAt.comp
    (f := fun Q : (𝒟.innerDisk i ⊓ 𝒟.innerDisk j : Opens X) =>
      extChartAt 𝓘(ℂ) (𝒟.center i) Q.1) P
    (g := deriv (chartTransition 𝒟 i j)) hDeriv_md hVal_md

private lemma canonicalTransFun_ne_zero (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n)
    (P : (𝒟.innerDisk i ⊓ 𝒟.innerDisk j : Opens X)) :
    canonicalTransFun 𝒟 i j P ≠ 0 :=
  deriv_chartTransition_ne_zero i j (mem_chartOverlap_of_mem_inter P.2)

/-- Chain-rule cocycle identity for `chartTransition` derivatives on triple overlaps. -/
private lemma canonicalTrans_cocycle (𝒟 : ChartDiskCover X) (i j k : Fin 𝒟.n)
    {P : X} (hP : P ∈ ((𝒟.innerDisk i ⊓ 𝒟.innerDisk j) ⊓ 𝒟.innerDisk k : Opens X)) :
    deriv (chartTransition 𝒟 i k) (extChartAt 𝓘(ℂ) (𝒟.center i) P) =
      deriv (chartTransition 𝒟 j k) (extChartAt 𝓘(ℂ) (𝒟.center j) P) *
        deriv (chartTransition 𝒟 i j) (extChartAt 𝓘(ℂ) (𝒟.center i) P) := by
  let ei := extChartAt 𝓘(ℂ) (𝒟.center i)
  let ej := extChartAt 𝓘(ℂ) (𝒟.center j)
  let ek := extChartAt 𝓘(ℂ) (𝒟.center k)
  let z₀ : ℂ := ei P
  have hz_ij : z₀ ∈ chartOverlap 𝒟 i j := mem_chartOverlap_of_mem_inter hP.1
  have hz_jk : ej P ∈ chartOverlap 𝒟 j k := mem_chartOverlap_of_mem_inter ⟨hP.1.2, hP.2⟩
  have htrans_val : chartTransition 𝒟 i j z₀ = ej P := by
    change ej (ei.symm (ei P)) = ej P
    rw [ei.left_inv (𝒟.inner_subset_chart_source i hP.1.1)]
  have hcomp_ev :
      (fun w => chartTransition 𝒟 j k (chartTransition 𝒟 i j w)) =ᶠ[𝓝 z₀]
        chartTransition 𝒟 i k := by
    filter_upwards [eventually_mem_chartOverlap hz_ij] with w hw
    have hw_symm_j : ei.symm w ∈ (𝒟.innerDisk j : Set X) := hw.2
    have hw_src_j : ei.symm w ∈ ej.source := 𝒟.inner_subset_chart_source j hw_symm_j
    change ek (ej.symm (ej (ei.symm w))) = ek (ei.symm w)
    rw [ej.left_inv hw_src_j]
  have hAn_ij : AnalyticAt ℂ (chartTransition 𝒟 i j) z₀ :=
    analyticAt_chartTransition i j hz_ij
  have hAn_jk : AnalyticAt ℂ (chartTransition 𝒟 j k) (chartTransition 𝒟 i j z₀) := by
    rw [htrans_val]
    exact analyticAt_chartTransition j k hz_jk
  have hderiv : deriv (fun w => chartTransition 𝒟 j k (chartTransition 𝒟 i j w)) z₀ =
      deriv (chartTransition 𝒟 j k) (ej P) * deriv (chartTransition 𝒟 i j) z₀ := by
    have h1 := hAn_jk.differentiableAt.hasDerivAt
    have hcomp := HasDerivAt.comp (h := chartTransition 𝒟 i j) (x := z₀) h1
      hAn_ij.differentiableAt.hasDerivAt
    simpa [Function.comp_def, htrans_val] using hcomp.deriv
  rw [← hcomp_ev.deriv_eq, hderiv]

private lemma unitHolo_extX {U : Opens X} {g h : UnitHolo (X := X) U}
    (H : ∀ x : U, (g.toMul.1 x : ℂ) = (h.toMul.1 x : ℂ)) : g = h := by
  apply Additive.ext; apply Subtype.ext; funext x; exact Units.ext (H x)

/-- The canonical holomorphic line bundle `K_X = Ω¹_X` on `innerCover 𝒟`. -/
noncomputable def canonicalBundle (𝒟 : ChartDiskCover X) : HoloLineBundle X :=
  ⟨innerCover 𝒟,
    { g := fun i j =>
        Additive.ofMul ⟨fun P => Units.mk0 (canonicalTransFun 𝒟 i j P)
          (canonicalTransFun_ne_zero 𝒟 i j P), canonicalTransFun_mdiff 𝒟 i j⟩
      cocycle := by
        funext i j k
        apply unitHolo_extX
        intro P
        let U : Opens X :=
          ((innerCover 𝒟).U i ⊓ (innerCover 𝒟).U j) ⊓ (innerCover 𝒟).U k
        have hadd : ∀ (a b : UnitHolo (X := X) U) (z : U),
            ((a + b).toMul.1 z : ℂ) = (a.toMul.1 z : ℂ) * (b.toMul.1 z : ℂ) := by
          intro a b z; simp [toMul_add]
        have hsub : ∀ (a b : UnitHolo (X := X) U) (z : U),
            ((a - b).toMul.1 z : ℂ) = (a.toMul.1 z : ℂ) * ((b.toMul.1 z : ℂ))⁻¹ := by
          intro a b z; simp [sub_eq_add_neg, toMul_add, toMul_neg]
        change ((unitHoloRes (X := X) _ _ - unitHoloRes (X := X) _ _ +
          unitHoloRes (X := X) _ _ : UnitHolo (X := X) U).toMul.1 P : ℂ) = 1
        rw [hadd, hsub]
        have hchain := canonicalTrans_cocycle 𝒟 i j k P.2
        have hik_ne : deriv (chartTransition 𝒟 i k) (extChartAt 𝓘(ℂ) (𝒟.center i) P.1) ≠ 0 :=
          canonicalTransFun_ne_zero 𝒟 i k ⟨P.1, P.2.1.1, P.2.2⟩
        change deriv (chartTransition 𝒟 j k) (extChartAt 𝓘(ℂ) (𝒟.center j) P.1) *
            (deriv (chartTransition 𝒟 i k) (extChartAt 𝓘(ℂ) (𝒟.center i) P.1))⁻¹ *
            deriv (chartTransition 𝒟 i j) (extChartAt 𝓘(ℂ) (𝒟.center i) P.1) = 1
        rw [mul_right_comm, hchain.symm]
        exact mul_inv_cancel₀ hik_ne }⟩

private lemma canonicalBundle_transition_apply (𝒟 : ChartDiskCover X) (i j : Fin 𝒟.n)
    (P : (𝒟.innerDisk i ⊓ 𝒟.innerDisk j : Opens X)) :
    (((canonicalBundle 𝒟).bundle.transition i j).toMul.1 P : ℂ) =
      deriv (chartTransition 𝒟 i j) (extChartAt 𝓘(ℂ) (𝒟.center i) P.1) := rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- `H⁰(X, K_X) ≃ₗ[ℂ] HoloOneForm 𝒟`. -/
noncomputable def canonicalH0Equiv (𝒟 : ChartDiskCover X) :
    H0 (canonicalBundle 𝒟) ≃ₗ[ℂ] HoloOneForm 𝒟 where
  toFun s :=
    ⟨fun i z =>
      if hz : z ∈ chartTarget 𝒟 i then
        (s.1 i).1 ⟨(extChartAt 𝓘(ℂ) (𝒟.center i)).symm z,
          extChartAt_symm_mem_innerDisk_of_mem_chartTarget i hz⟩
      else 0,
     by
      refine ⟨?_, ?_, ?_⟩
      · -- Analytic on `chartTarget 𝒟 i`
        intro i z hz
        let ei := extChartAt 𝓘(ℂ) (𝒟.center i)
        have hball : z ∈ Metric.ball (ei (𝒟.center i)) (𝒟.innerRadius i) :=
          (mem_chartTarget_iff 𝒟 i).mp hz
        have hopen_ball : IsOpen (Metric.ball (ei (𝒟.center i)) (𝒟.innerRadius i)) :=
          Metric.isOpen_ball
        have hdiffOn : DifferentiableOn ℂ
            (fun w => if hw : w ∈ chartTarget 𝒟 i then
              (s.1 i).1 ⟨ei.symm w, extChartAt_symm_mem_innerDisk_of_mem_chartTarget i hw⟩
              else 0)
            (Metric.ball (ei (𝒟.center i)) (𝒟.innerRadius i)) := by
          intro w hw
          have hwT : w ∈ chartTarget 𝒟 i := (mem_chartTarget_iff 𝒟 i).mpr hw
          have hw_disk : ei.symm w ∈ (𝒟.innerDisk i : Set X) :=
            extChartAt_symm_mem_innerDisk_of_mem_chartTarget i hwT
          have hmd_ext : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
              (extendByZero (𝒟.innerDisk i) (s.1 i).1) (ei.symm w) :=
            mdifferentiableAt_extendByZero (X := X) (𝒟.innerDisk i) (s.1 i).2 hw_disk
          have hw_tgt : w ∈ (extChartAt 𝓘(ℂ) (𝒟.center i)).target := by
            simpa [extChartAt_target] using chartTarget_subset_target i hwT
          have hsymm_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ei.symm w := by
            have hsymmC : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) (ω : ℕ∞ω) ei.symm ei.target :=
              contMDiffOn_extChartAt_symm (I := 𝓘(ℂ)) (𝒟.center i)
            have hsymmAt : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) (ω : ℕ∞ω) ei.symm w :=
              hsymmC.contMDiffAt
                ((isOpen_extChartAt_target (I := 𝓘(ℂ)) (𝒟.center i)).mem_nhds hw_tgt)
            exact hsymmAt.mdifferentiableAt (by simp)
          have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
              (fun u : ℂ => extendByZero (𝒟.innerDisk i) (s.1 i).1 (ei.symm u)) w :=
            hmd_ext.comp w hsymm_md
          have hEq : (fun u : ℂ => if hu : u ∈ chartTarget 𝒟 i then
              (s.1 i).1 ⟨ei.symm u, extChartAt_symm_mem_innerDisk_of_mem_chartTarget i hu⟩
              else 0) =ᶠ[𝓝 w]
              (fun u : ℂ => extendByZero (𝒟.innerDisk i) (s.1 i).1 (ei.symm u)) := by
            filter_upwards [hopen_ball.mem_nhds hw] with u hu
            have huT : u ∈ chartTarget 𝒟 i := (mem_chartTarget_iff 𝒟 i).mpr hu
            have hu_disk : ei.symm u ∈ 𝒟.innerDisk i :=
              extChartAt_symm_mem_innerDisk_of_mem_chartTarget i huT
            dsimp only [extendByZero]
            rw [dite_eq_left huT, dite_eq_left hu_disk]
            congr 1
          exact (hcomp.congr_of_eventuallyEq hEq).differentiableAt.differentiableWithinAt
        exact (hdiffOn.analyticOnNhd hopen_ball) z hball
      · -- Transition law on `chartOverlap 𝒟 i j`
        intro i j z hz
        have hzi : z ∈ chartTarget 𝒟 i := chartOverlap_mem_chartTarget_left hz
        have hzj : chartTransition 𝒟 i j z ∈ chartTarget 𝒟 j :=
          chartTransition_mem_chartTarget i j hz
        have hPi : (extChartAt 𝓘(ℂ) (𝒟.center i)).symm z ∈ (𝒟.innerDisk i : Set X) :=
          chartOverlap_symm_mem_innerDisk_left hz
        have hPj : (extChartAt 𝓘(ℂ) (𝒟.center i)).symm z ∈ (𝒟.innerDisk j : Set X) :=
          chartOverlap_symm_mem_innerDisk_right hz
        let xij : ((canonicalBundle 𝒟).cover.U i ⊓ (canonicalBundle 𝒟).cover.U j : Opens X) :=
          ⟨(extChartAt 𝓘(ℂ) (𝒟.center i)).symm z, hPi, hPj⟩
        have hs := congrFun (congrArg Subtype.val (s.2 i j)) xij
        have hright_i : extChartAt 𝓘(ℂ) (𝒟.center i)
            ((extChartAt 𝓘(ℂ) (𝒟.center i)).symm z) = z :=
          (extChartAt 𝓘(ℂ) (𝒟.center i)).right_inv (chartTarget_subset_target i hzi)
        have hxi : (⟨xij.1, (inf_le_left :
            ((canonicalBundle 𝒟).cover.U i ⊓ (canonicalBundle 𝒟).cover.U j : Opens X) ≤
              (canonicalBundle 𝒟).cover.U i) xij.2⟩ :
              (canonicalBundle 𝒟).cover.U i) =
            ⟨(extChartAt 𝓘(ℂ) (𝒟.center i)).symm z, hPi⟩ := Subtype.ext rfl
        have hxj : (⟨xij.1, (inf_le_right :
            ((canonicalBundle 𝒟).cover.U i ⊓ (canonicalBundle 𝒟).cover.U j : Opens X) ≤
              (canonicalBundle 𝒟).cover.U j) xij.2⟩ :
              (canonicalBundle 𝒟).cover.U j) =
            ⟨(extChartAt 𝓘(ℂ) (𝒟.center i)).symm z, hPj⟩ := Subtype.ext rfl
        have hT : (((canonicalBundle 𝒟).bundle.transition i j).toMul.1 xij : ℂ) =
            deriv (chartTransition 𝒟 i j)
              (extChartAt 𝓘(ℂ) (𝒟.center i)
                ((extChartAt 𝓘(ℂ) (𝒟.center i)).symm z)) := rfl
        have hs' : (s.1 i).1 ⟨(extChartAt 𝓘(ℂ) (𝒟.center i)).symm z, hPi⟩ =
            (s.1 j).1 ⟨(extChartAt 𝓘(ℂ) (𝒟.center i)).symm z, hPj⟩ *
              deriv (chartTransition 𝒟 i j) z := by
          simp only [unitHoloMul_apply, holoRes_eval] at hs
          rw [hxi, hxj, hT] at hs
          rw [hright_i, mul_comm] at hs
          exact hs
        have hsymm_j : (extChartAt 𝓘(ℂ) (𝒟.center j)).symm (chartTransition 𝒟 i j z) =
            (extChartAt 𝓘(ℂ) (𝒟.center i)).symm z := by
          change (extChartAt 𝓘(ℂ) (𝒟.center j)).symm
              (extChartAt 𝓘(ℂ) (𝒟.center j)
                ((extChartAt 𝓘(ℂ) (𝒟.center i)).symm z)) =
            (extChartAt 𝓘(ℂ) (𝒟.center i)).symm z
          exact (extChartAt 𝓘(ℂ) (𝒟.center j)).left_inv
            (𝒟.inner_subset_chart_source j hPj)
        simp only [dite_eq_left hzi, dite_eq_left hzj]
        rw [hs']
        exact congrArg (fun P : (𝒟.innerDisk j : Opens X) =>
          (s.1 j).1 P * deriv (chartTransition 𝒟 i j) z)
          (Subtype.ext hsymm_j.symm)
      · -- Vanishes outside `chartTarget 𝒟 i`
        intro i z hz
        simp [hz]⟩
  invFun η :=
    ⟨fun i => ⟨fun P => HoloOneForm.coeff η i (extChartAt 𝓘(ℂ) (𝒟.center i) P.1), by
      intro P
      have hT : extChartAt 𝓘(ℂ) (𝒟.center i) P.1 ∈ chartTarget 𝒟 i :=
        ⟨P.1, P.2, rfl⟩
      have hAn : AnalyticAt ℂ (HoloOneForm.coeff η i) (extChartAt 𝓘(ℂ) (𝒟.center i) P.1) :=
        HoloOneForm.coeff_analytic η i hT
      have hP_src : P.1 ∈ (chartAt ℂ (𝒟.center i)).source := by
        rw [← extChartAt_source (I := 𝓘(ℂ))]
        exact 𝒟.inner_subset_chart_source i P.2
      have h_ei : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (extChartAt 𝓘(ℂ) (𝒟.center i)) P.1 :=
        mdifferentiableAt_extChartAt (I := 𝓘(ℂ)) hP_src
      have hVal_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (fun Q : (𝒟.innerDisk i : Opens X) =>
            extChartAt 𝓘(ℂ) (𝒟.center i) Q.1) P :=
        MDifferentiableAt.comp (f := Subtype.val) P
          (g := extChartAt 𝓘(ℂ) (𝒟.center i)) h_ei
          (mdifferentiable_subtype_val (X := X) (𝒟.innerDisk i) P)
      exact MDifferentiableAt.comp
        (f := fun Q : (𝒟.innerDisk i : Opens X) =>
          extChartAt 𝓘(ℂ) (𝒟.center i) Q.1) P
        (g := HoloOneForm.coeff η i) hAn.differentiableAt.mdifferentiableAt hVal_md⟩,
     by
      intro i j
      ext P
      have hov : extChartAt 𝓘(ℂ) (𝒟.center i) P.1 ∈ chartOverlap 𝒟 i j :=
        mem_chartOverlap_of_mem_inter P.2
      have htr := HoloOneForm.coeff_transition η hov
      have hct : chartTransition 𝒟 i j (extChartAt 𝓘(ℂ) (𝒟.center i) P.1) =
          extChartAt 𝓘(ℂ) (𝒟.center j) P.1 := by
        change (extChartAt 𝓘(ℂ) (𝒟.center j))
            ((extChartAt 𝓘(ℂ) (𝒟.center i)).symm
              (extChartAt 𝓘(ℂ) (𝒟.center i) P.1)) =
          extChartAt 𝓘(ℂ) (𝒟.center j) P.1
        rw [(extChartAt 𝓘(ℂ) (𝒟.center i)).left_inv
          (𝒟.inner_subset_chart_source i P.2.1)]
      rw [hct] at htr
      change HoloOneForm.coeff η i (extChartAt 𝓘(ℂ) (𝒟.center i) P.1) =
        deriv (chartTransition 𝒟 i j) (extChartAt 𝓘(ℂ) (𝒟.center i) P.1) *
          HoloOneForm.coeff η j (extChartAt 𝓘(ℂ) (𝒟.center j) P.1)
      rw [htr, mul_comm]⟩
  map_add' s t := by
    apply HoloOneForm.ext; intro i; funext z
    change (if hz : z ∈ chartTarget 𝒟 i then _ else 0) =
      HoloOneForm.coeff _ i z + HoloOneForm.coeff _ i z
    by_cases hz : z ∈ chartTarget 𝒟 i
    · simp only [hz, dite_true, HoloOneForm.coeff_apply]
      rfl
    · simp only [hz, dite_false, HoloOneForm.coeff_apply]
      rw [add_zero]
  map_smul' c s := by
    apply HoloOneForm.ext; intro i; funext z
    by_cases hz : z ∈ chartTarget 𝒟 i
    · simp only [hz, dite_true, HoloOneForm.coeff_apply, RingHom.id_apply,
        Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    · simp only [hz, dite_false, HoloOneForm.coeff_apply, RingHom.id_apply,
        Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_zero]
  left_inv s := by
    apply Subtype.ext; funext i; ext P
    have hT : extChartAt 𝓘(ℂ) (𝒟.center i) P.1 ∈ chartTarget 𝒟 i := ⟨P.1, P.2, rfl⟩
    have hleft : (extChartAt 𝓘(ℂ) (𝒟.center i)).symm
        (extChartAt 𝓘(ℂ) (𝒟.center i) P.1) = P.1 :=
      (extChartAt 𝓘(ℂ) (𝒟.center i)).left_inv (𝒟.inner_subset_chart_source i P.2)
    change (if hz : extChartAt 𝓘(ℂ) (𝒟.center i) P.1 ∈ chartTarget 𝒟 i then
        (s.1 i).1 ⟨(extChartAt 𝓘(ℂ) (𝒟.center i)).symm
          (extChartAt 𝓘(ℂ) (𝒟.center i) P.1), _⟩ else 0) = (s.1 i).1 P
    rw [dite_eq_left hT]
    exact congrArg (s.1 i).1 (Subtype.ext hleft)
  right_inv η := by
    apply HoloOneForm.ext; intro i; funext z
    by_cases hz : z ∈ chartTarget 𝒟 i
    · have hright : extChartAt 𝓘(ℂ) (𝒟.center i)
          ((extChartAt 𝓘(ℂ) (𝒟.center i)).symm z) = z :=
        (extChartAt 𝓘(ℂ) (𝒟.center i)).right_inv (chartTarget_subset_target i hz)
      change (if h : z ∈ chartTarget 𝒟 i then
        HoloOneForm.coeff η i (extChartAt 𝓘(ℂ) (𝒟.center i)
          ((extChartAt 𝓘(ℂ) (𝒟.center i)).symm z)) else 0) = HoloOneForm.coeff η i z
      rw [dite_eq_left hz, hright]
    · change (if h : z ∈ chartTarget 𝒟 i then _ else 0) = HoloOneForm.coeff η i z
      rw [dite_eq_right hz]
      exact (HoloOneForm.coeff_eq_zero_of_not_mem η i hz).symm

end CanonicalBundle

end RiemannSurface.LineBundle

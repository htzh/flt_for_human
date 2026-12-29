module

public import FLTForHuman.RiemannSurface.LineBundles
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open TopologicalSpace

namespace RiemannSurface.LineBundle

open RiemannSurface.Sheaf

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-! ## `UnitHolo` & `Holo` helpers for arbitrary `X` -/

private lemma unitHolo_ext {U : Opens X} {g h : UnitHolo (X := X) U}
    (H : ∀ x : U, (g.toMul.1 x : ℂ) = (h.toMul.1 x : ℂ)) : g = h := by
  apply Additive.ext
  apply Subtype.ext
  funext x
  exact Units.ext (H x)

@[simp]
private lemma unitHolo_add_apply {U : Opens X} (a b : UnitHolo (X := X) U) (x : U) :
    ((a + b).toMul.1 x : ℂ) = (a.toMul.1 x : ℂ) * (b.toMul.1 x : ℂ) := by
  simp [toMul_add]

@[simp]
private lemma unitHolo_neg_apply {U : Opens X} (a : UnitHolo (X := X) U) (x : U) :
    ((-a).toMul.1 x : ℂ) = ((a.toMul.1 x : ℂ))⁻¹ := by
  simp [toMul_neg]

@[simp]
private lemma unitHolo_sub_apply {U : Opens X} (a b : UnitHolo (X := X) U) (x : U) :
    ((a - b).toMul.1 x : ℂ) = (a.toMul.1 x : ℂ) * ((b.toMul.1 x : ℂ))⁻¹ := by
  rw [sub_eq_add_neg, unitHolo_add_apply, unitHolo_neg_apply]

@[simp]
private lemma unitHolo_zero_apply {U : Opens X} (x : U) :
    ((0 : UnitHolo (X := X) U).toMul.1 x : ℂ) = 1 := rfl

/-! ## Cover-independent bundled line bundles -/

/-- A holomorphic line bundle on `X` together with its finite trivialising cover. -/
structure HoloLineBundle (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] where
  cover : FiniteCover X
  bundle : HolomorphicLineBundle X cover

/-- Global holomorphic sections `H⁰(X, L)` of a bundled line bundle. -/
abbrev H0 (L : HoloLineBundle X) : Type :=
  SectionSpace L.cover L.bundle

/-- A trivial one-open cover `Fin 1 → Opens X`. -/
noncomputable def trivialCover (X : Type) [TopologicalSpace X] : FiniteCover X where
  n := 1
  U _ := ⊤
  covers := by simp

/-- The trivial bundled line bundle `O_X`. -/
noncomputable def trivialHoloLineBundle (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] : HoloLineBundle X :=
  ⟨trivialCover X, trivialLineBundle (trivialCover X)⟩

/-- Dual bundled line bundle `L⁻¹`. -/
noncomputable def dual (L : HoloLineBundle X) : HoloLineBundle X :=
  ⟨L.cover, dualBundle L.bundle⟩

/-- Tensor power `L^{\otimes k}` on the same cover (`k : ℤ`). -/
noncomputable def zpow (L : HoloLineBundle X) (k : ℤ) : HoloLineBundle X :=
  ⟨L.cover,
    { g := k • L.bundle.g
      cocycle := by rw [map_zsmul, L.bundle.cocycle, smul_zero] }⟩

/-- Nonnegative tensor power `L^{\otimes k}` (`k : ℕ`). -/
noncomputable def pow (L : HoloLineBundle X) (k : ℕ) : HoloLineBundle X :=
  zpow L (k : ℤ)

/-! ## Product of two finite covers and tensor product `L₁ ⊗ L₂` -/

/-- Common refinement of two finite covers via intersections `U₁ i ⊓ U₂ j`. -/
noncomputable def prodCover (𝒰₁ 𝒰₂ : FiniteCover X) : FiniteCover X where
  n := 𝒰₁.n * 𝒰₂.n
  U idx :=
    let p := finProdFinEquiv.symm idx
    𝒰₁.U p.1 ⊓ 𝒰₂.U p.2
  covers := by
    apply le_antisymm le_top
    intro x _
    have hx₁ : x ∈ (⨆ i, 𝒰₁.U i) := by rw [𝒰₁.covers]; trivial
    have hx₂ : x ∈ (⨆ j, 𝒰₂.U j) := by rw [𝒰₂.covers]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx₁
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx₂
    refine Opens.mem_iSup.mpr ⟨finProdFinEquiv (i, j), ?_⟩
    simpa [finProdFinEquiv.symm_apply_apply] using And.intro hi hj

@[simp]
lemma prodCover_n (𝒰₁ 𝒰₂ : FiniteCover X) : (prodCover 𝒰₁ 𝒰₂).n = 𝒰₁.n * 𝒰₂.n := rfl

@[simp]
lemma prodCover_U (𝒰₁ 𝒰₂ : FiniteCover X) (idx : Fin (𝒰₁.n * 𝒰₂.n)) :
    (prodCover 𝒰₁ 𝒰₂).U idx =
      𝒰₁.U (finProdFinEquiv.symm idx).1 ⊓ 𝒰₂.U (finProdFinEquiv.symm idx).2 := rfl

/-- Tensor product of two bundled line bundles on arbitrary covers. -/
noncomputable def tensor (L₁ L₂ : HoloLineBundle X) : HoloLineBundle X :=
  ⟨prodCover L₁.cover L₂.cover,
    { g := fun idx₁ idx₂ =>
        let p₁ := finProdFinEquiv.symm idx₁
        let p₂ := finProdFinEquiv.symm idx₂
        unitHoloRes (X := X)
            (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
            (L₁.bundle.transition p₁.1 p₂.1) +
          unitHoloRes (X := X)
            (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
            (L₂.bundle.transition p₁.2 p₂.2)
      cocycle := by
        funext a b c
        let pa := finProdFinEquiv.symm a
        let pb := finProdFinEquiv.symm b
        let pc := finProdFinEquiv.symm c
        have h₁ := L₁.bundle.cocycle_mul pa.1 pb.1 pc.1
        have h₂ := L₂.bundle.cocycle_mul pa.2 pb.2 pc.2
        apply unitHolo_ext
        intro x
        have hx1 : x.1 ∈ (L₁.cover.U pa.1 ⊓ L₁.cover.U pb.1) ⊓ L₁.cover.U pc.1 :=
          ⟨⟨x.2.1.1.1, x.2.1.2.1⟩, x.2.2.1⟩
        have hx2 : x.1 ∈ (L₂.cover.U pa.2 ⊓ L₂.cover.U pb.2) ⊓ L₂.cover.U pc.2 :=
          ⟨⟨x.2.1.1.2, x.2.1.2.2⟩, x.2.2.2⟩
        have h₁x :
            ((L₁.bundle.transition pb.1 pc.1).toMul.1 ⟨x.1, x.2.1.2.1, x.2.2.1⟩ : ℂ) *
              ((L₁.bundle.transition pa.1 pc.1).toMul.1 ⟨x.1, x.2.1.1.1, x.2.2.1⟩ : ℂ)⁻¹ *
              ((L₁.bundle.transition pa.1 pb.1).toMul.1 ⟨x.1, x.2.1.1.1, x.2.1.2.1⟩ : ℂ) = 1 := by
          have := congrArg
            (fun u : ↥(unitHoloSubgroup (X := X) _) => (u.1 ⟨x.1, hx1⟩ : ℂ)) h₁
          simpa [unitHoloResMonoid_apply] using this
        have h₂x :
            ((L₂.bundle.transition pb.2 pc.2).toMul.1 ⟨x.1, x.2.1.2.2, x.2.2.2⟩ : ℂ) *
              ((L₂.bundle.transition pa.2 pc.2).toMul.1 ⟨x.1, x.2.1.1.2, x.2.2.2⟩ : ℂ)⁻¹ *
              ((L₂.bundle.transition pa.2 pb.2).toMul.1 ⟨x.1, x.2.1.1.2, x.2.1.2.2⟩ : ℂ) = 1 := by
          have := congrArg
            (fun u : ↥(unitHoloSubgroup (X := X) _) => (u.1 ⟨x.1, hx2⟩ : ℂ)) h₂
          simpa [unitHoloResMonoid_apply] using this
        change
          ((unitHoloRes (X := X) _ _ - unitHoloRes (X := X) _ _ +
            unitHoloRes (X := X) _ _ : UnitHolo (X := X) _).toMul.1 x : ℂ) = 1
        simp only [unitHolo_add_apply, unitHolo_sub_apply]
        calc
          (((L₁.bundle.transition pb.1 pc.1).toMul.1 ⟨x.1, x.2.1.2.1, x.2.2.1⟩ : ℂ) *
              ((L₂.bundle.transition pb.2 pc.2).toMul.1 ⟨x.1, x.2.1.2.2, x.2.2.2⟩ : ℂ)) *
            (((L₁.bundle.transition pa.1 pc.1).toMul.1 ⟨x.1, x.2.1.1.1, x.2.2.1⟩ : ℂ) *
              ((L₂.bundle.transition pa.2 pc.2).toMul.1 ⟨x.1, x.2.1.1.2, x.2.2.2⟩ : ℂ))⁻¹ *
            (((L₁.bundle.transition pa.1 pb.1).toMul.1 ⟨x.1, x.2.1.1.1, x.2.1.2.1⟩ : ℂ) *
              ((L₂.bundle.transition pa.2 pb.2).toMul.1 ⟨x.1, x.2.1.1.2, x.2.1.2.2⟩ : ℂ))
              = (((L₁.bundle.transition pb.1 pc.1).toMul.1 ⟨x.1, x.2.1.2.1, x.2.2.1⟩ : ℂ) *
                  ((L₁.bundle.transition pa.1 pc.1).toMul.1 ⟨x.1, x.2.1.1.1, x.2.2.1⟩ : ℂ)⁻¹ *
                  ((L₁.bundle.transition pa.1 pb.1).toMul.1 ⟨x.1, x.2.1.1.1, x.2.1.2.1⟩ : ℂ)) *
                (((L₂.bundle.transition pb.2 pc.2).toMul.1 ⟨x.1, x.2.1.2.2, x.2.2.2⟩ : ℂ) *
                  ((L₂.bundle.transition pa.2 pc.2).toMul.1 ⟨x.1, x.2.1.1.2, x.2.2.2⟩ : ℂ)⁻¹ *
                  ((L₂.bundle.transition pa.2 pb.2).toMul.1 ⟨x.1, x.2.1.1.2, x.2.1.2.2⟩ : ℂ)) := by
            rw [mul_inv]; ring
          _ = 1 * 1 := by rw [h₁x, h₂x]
          _ = 1 := one_mul 1 }⟩

/-! ## Multiplication of holomorphic sections: `H⁰(L₁) →ₗ H⁰(L₂) →ₗ H⁰(L₁ ⊗ L₂)` -/

/-- Pointwise product of two holomorphic functions on the same open set. -/
noncomputable def holoMul {U : Opens X} (f g : Holo (X := X) U) : Holo (X := X) U :=
  ⟨fun x => f.1 x * g.1 x, f.2.mul g.2⟩

@[simp] lemma holoMul_apply {U : Opens X} (f g : Holo (X := X) U) (x : U) :
    (holoMul f g : U → ℂ) x = f.1 x * g.1 x := rfl

noncomputable def sectionMultiplication (L₁ L₂ : HoloLineBundle X) (s₁ : H0 L₁) (s₂ : H0 L₂) :
    H0 (tensor L₁ L₂) :=
  ⟨fun idx =>
    holoMul
      (holoRes (X := X) (inf_le_left : L₁.cover.U (finProdFinEquiv.symm idx).1 ⊓
        L₂.cover.U (finProdFinEquiv.symm idx).2 ≤ L₁.cover.U (finProdFinEquiv.symm idx).1)
        (s₁.1 (finProdFinEquiv.symm idx).1))
      (holoRes (X := X) (inf_le_right : L₁.cover.U (finProdFinEquiv.symm idx).1 ⊓
        L₂.cover.U (finProdFinEquiv.symm idx).2 ≤ L₂.cover.U (finProdFinEquiv.symm idx).2)
        (s₂.1 (finProdFinEquiv.symm idx).2)),
   by
    intro a b
    ext x
    let pa := finProdFinEquiv.symm a
    let pb := finProdFinEquiv.symm b
    have hs₁ := congrFun (congrArg Subtype.val (s₁.2 pa.1 pb.1)) ⟨x.1, x.2.1.1, x.2.2.1⟩
    have hs₂ := congrFun (congrArg Subtype.val (s₂.2 pa.2 pb.2)) ⟨x.1, x.2.1.2, x.2.2.2⟩
    change (s₁.1 pa.1).1 ⟨x.1, x.2.1.1⟩ =
      ((L₁.bundle.transition pa.1 pb.1).toMul.1 ⟨x.1, x.2.1.1, x.2.2.1⟩ : ℂ) *
        (s₁.1 pb.1).1 ⟨x.1, x.2.2.1⟩ at hs₁
    change (s₂.1 pa.2).1 ⟨x.1, x.2.1.2⟩ =
      ((L₂.bundle.transition pa.2 pb.2).toMul.1 ⟨x.1, x.2.1.2, x.2.2.2⟩ : ℂ) *
        (s₂.1 pb.2).1 ⟨x.1, x.2.2.2⟩ at hs₂
    change (s₁.1 pa.1).1 ⟨x.1, x.2.1.1⟩ * (s₂.1 pa.2).1 ⟨x.1, x.2.1.2⟩ =
      (((tensor L₁ L₂).bundle.transition a b).toMul.1 x : ℂ) *
        ((s₁.1 pb.1).1 ⟨x.1, x.2.2.1⟩ * (s₂.1 pb.2).1 ⟨x.1, x.2.2.2⟩)
    have htr : (((tensor L₁ L₂).bundle.transition a b).toMul.1 x : ℂ) =
        ((L₁.bundle.transition pa.1 pb.1).toMul.1 ⟨x.1, x.2.1.1, x.2.2.1⟩ : ℂ) *
          ((L₂.bundle.transition pa.2 pb.2).toMul.1 ⟨x.1, x.2.1.2, x.2.2.2⟩ : ℂ) := by
      change (((unitHoloRes (X := X)
          (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
          (L₁.bundle.transition pa.1 pb.1) +
        unitHoloRes (X := X)
          (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
          (L₂.bundle.transition pa.2 pb.2) : UnitHolo (X := X) _).toMul.1 x : ℂ)) = _
      erw [unitHolo_add_apply]
      rfl
    rw [htr, hs₁, hs₂]
    ring⟩

/-- Bilinear multiplication map on global sections `H⁰(L₁) →ₗ[ℂ] H⁰(L₂) →ₗ[ℂ] H⁰(L₁ ⊗ L₂)`. -/
noncomputable def sectionMul (L₁ L₂ : HoloLineBundle X) :
    H0 L₁ →ₗ[ℂ] H0 L₂ →ₗ[ℂ] H0 (tensor L₁ L₂) where
  toFun s₁ :=
    { toFun := sectionMultiplication L₁ L₂ s₁
      map_add' := fun s₂ t₂ => by
        apply Subtype.ext; funext idx; ext x
        change (s₁.1 (finProdFinEquiv.symm idx).1).1 ⟨x.1, x.2.1⟩ *
            ((s₂.1 (finProdFinEquiv.symm idx).2).1 ⟨x.1, x.2.2⟩ +
              (t₂.1 (finProdFinEquiv.symm idx).2).1 ⟨x.1, x.2.2⟩) =
          (s₁.1 (finProdFinEquiv.symm idx).1).1 ⟨x.1, x.2.1⟩ *
              (s₂.1 (finProdFinEquiv.symm idx).2).1 ⟨x.1, x.2.2⟩ +
            (s₁.1 (finProdFinEquiv.symm idx).1).1 ⟨x.1, x.2.1⟩ *
              (t₂.1 (finProdFinEquiv.symm idx).2).1 ⟨x.1, x.2.2⟩
        ring
      map_smul' := fun c s₂ => by
        apply Subtype.ext; funext idx; ext x
        change (s₁.1 (finProdFinEquiv.symm idx).1).1 ⟨x.1, x.2.1⟩ *
            (c * (s₂.1 (finProdFinEquiv.symm idx).2).1 ⟨x.1, x.2.2⟩) =
          c * ((s₁.1 (finProdFinEquiv.symm idx).1).1 ⟨x.1, x.2.1⟩ *
            (s₂.1 (finProdFinEquiv.symm idx).2).1 ⟨x.1, x.2.2⟩)
        ring }
  map_add' s₁ t₁ := by
    ext s₂ idx x
    change ((s₁.1 (finProdFinEquiv.symm idx).1).1 ⟨x.1, x.2.1⟩ +
          (t₁.1 (finProdFinEquiv.symm idx).1).1 ⟨x.1, x.2.1⟩) *
        (s₂.1 (finProdFinEquiv.symm idx).2).1 ⟨x.1, x.2.2⟩ =
      (s₁.1 (finProdFinEquiv.symm idx).1).1 ⟨x.1, x.2.1⟩ *
          (s₂.1 (finProdFinEquiv.symm idx).2).1 ⟨x.1, x.2.2⟩ +
        (t₁.1 (finProdFinEquiv.symm idx).1).1 ⟨x.1, x.2.1⟩ *
          (s₂.1 (finProdFinEquiv.symm idx).2).1 ⟨x.1, x.2.2⟩
    ring
  map_smul' c s₁ := by
    ext s₂ idx x
    change (c * (s₁.1 (finProdFinEquiv.symm idx).1).1 ⟨x.1, x.2.1⟩) *
        (s₂.1 (finProdFinEquiv.symm idx).2).1 ⟨x.1, x.2.2⟩ =
      c * ((s₁.1 (finProdFinEquiv.symm idx).1).1 ⟨x.1, x.2.1⟩ *
        (s₂.1 (finProdFinEquiv.symm idx).2).1 ⟨x.1, x.2.2⟩)
    ring

/-! ## Cross-cover bundle equivalence `BundleEquiv L₁ L₂` -/

/-- An isomorphism between two bundled line bundles on possibly different covers. -/
structure BundleEquiv (L₁ L₂ : HoloLineBundle X) where
  ψ : ∀ (i : Fin L₁.cover.n) (j : Fin L₂.cover.n),
    UnitHolo (X := X) (L₁.cover.U i ⊓ L₂.cover.U j)
  compat_left : ∀ (i i' : Fin L₁.cover.n) (j : Fin L₂.cover.n)
    (x : ↥((L₁.cover.U i ⊓ L₁.cover.U i') ⊓ L₂.cover.U j)),
    ((ψ i j).toMul.1 ⟨x.1, x.2.1.1, x.2.2⟩ : ℂ) =
      ((L₁.bundle.transition i i').toMul.1 ⟨x.1, x.2.1⟩ : ℂ) *
        ((ψ i' j).toMul.1 ⟨x.1, x.2.1.2, x.2.2⟩ : ℂ)
  compat_right : ∀ (i : Fin L₁.cover.n) (j j' : Fin L₂.cover.n)
    (x : ↥(L₁.cover.U i ⊓ (L₂.cover.U j ⊓ L₂.cover.U j'))),
    ((ψ i j).toMul.1 ⟨x.1, x.2.1, x.2.2.1⟩ : ℂ) *
        ((L₂.bundle.transition j j').toMul.1 ⟨x.1, x.2.2⟩ : ℂ) =
      ((ψ i j').toMul.1 ⟨x.1, x.2.1, x.2.2.2⟩ : ℂ)

/-- Choose a cover index containing `P`. -/
noncomputable def localCoverIndex (𝒰 : FiniteCover X) (P : X) : Fin 𝒰.n :=
  Classical.choose (Opens.mem_iSup.mp (by rw [𝒰.covers]; trivial : P ∈ ⨆ i, 𝒰.U i))

lemma localCoverIndex_mem (𝒰 : FiniteCover X) (P : X) : P ∈ 𝒰.U (localCoverIndex 𝒰 P) :=
  Classical.choose_spec (Opens.mem_iSup.mp (by rw [𝒰.covers]; trivial : P ∈ ⨆ i, 𝒰.U i))

/-- Inverse of a `BundleEquiv`: `ψ⁻¹ j i = (ψ i j)⁻¹`. -/
noncomputable def BundleEquiv.symm {L₁ L₂ : HoloLineBundle X} (e : BundleEquiv L₁ L₂) :
    BundleEquiv L₂ L₁ :=
  { ψ := fun j i => -(unitHoloRes (X := X) (le_inf inf_le_right inf_le_left) (e.ψ i j))
    compat_left := fun j j' i x => by
      simp only [unitHolo_neg_apply, unitHoloRes_toMul_apply]
      have hr := e.compat_right i j j' ⟨x.1, x.2.2, x.2.1⟩
      rw [← hr, mul_inv, mul_left_comm, mul_inv_cancel₀ (Units.ne_zero _), mul_one]
    compat_right := fun j i i' x => by
      simp only [unitHolo_neg_apply, unitHoloRes_toMul_apply]
      have hl := e.compat_left i i' j ⟨x.1, x.2.2, x.2.1⟩
      rw [hl, mul_inv, mul_right_comm, inv_mul_cancel₀ (Units.ne_zero _), one_mul] }

@[simp]
lemma BundleEquiv.symm_ψ_apply {L₁ L₂ : HoloLineBundle X} (e : BundleEquiv L₁ L₂)
    (j : Fin L₂.cover.n) (i : Fin L₁.cover.n) (x : ↥(L₂.cover.U j ⊓ L₁.cover.U i)) :
    ((e.symm.ψ j i).toMul.1 x : ℂ) = ((e.ψ i j).toMul.1 ⟨x.1, x.2.2, x.2.1⟩ : ℂ)⁻¹ := by
  simp [BundleEquiv.symm]

noncomputable def bundleEquivMapFunction {L₁ L₂ : HoloLineBundle X} (e : BundleEquiv L₁ L₂)
    (s : H0 L₂) (i : Fin L₁.cover.n) (x : L₁.cover.U i) : ℂ :=
  let j := localCoverIndex L₂.cover x.1
  ((e.ψ i j).toMul.1 ⟨x.1, x.2, localCoverIndex_mem L₂.cover x.1⟩ : ℂ) *
    (s.1 j).1 ⟨x.1, localCoverIndex_mem L₂.cover x.1⟩

lemma bundleEquivMapFunction_eq {L₁ L₂ : HoloLineBundle X} (e : BundleEquiv L₁ L₂)
    (s : H0 L₂) (i : Fin L₁.cover.n) (j : Fin L₂.cover.n)
    (x : L₁.cover.U i) (hxj : x.1 ∈ L₂.cover.U j) :
    bundleEquivMapFunction e s i x =
      ((e.ψ i j).toMul.1 ⟨x.1, x.2, hxj⟩ : ℂ) * (s.1 j).1 ⟨x.1, hxj⟩ := by
  dsimp [bundleEquivMapFunction]
  let j₀ := localCoverIndex L₂.cover x.1
  have hx0 : x.1 ∈ L₂.cover.U j₀ := localCoverIndex_mem L₂.cover x.1
  have hs := congrFun (congrArg Subtype.val (s.2 j₀ j)) ⟨x.1, hx0, hxj⟩
  change (s.1 j₀).1 ⟨x.1, hx0⟩ =
    ((L₂.bundle.transition j₀ j).toMul.1 ⟨x.1, hx0, hxj⟩ : ℂ) * (s.1 j).1 ⟨x.1, hxj⟩ at hs
  rw [hs, ← mul_assoc, e.compat_right i j₀ j ⟨x.1, x.2, hx0, hxj⟩]

lemma bundleEquivMapFunction_mdiff {L₁ L₂ : HoloLineBundle X} (e : BundleEquiv L₁ L₂)
    (s : H0 L₂) (i : Fin L₁.cover.n) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (bundleEquivMapFunction e s i) := by
  intro x
  let j := localCoverIndex L₂.cover x.1
  have hxj : x.1 ∈ L₂.cover.U j := localCoverIndex_mem L₂.cover x.1
  let V : Opens X := L₁.cover.U i ⊓ L₂.cover.U j
  let loc : Holo (X := X) V :=
    unitHoloMul (e.ψ i j) (holoRes (X := X) (inf_le_right : V ≤ L₂.cover.U j) (s.1 j))
  have hmd_ext : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (extendByZero V loc.1) x.1 :=
    mdifferentiableAt_extendByZero (X := X) V loc.2 ⟨x.2, hxj⟩
  have hmd_comp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun y : L₁.cover.U i => extendByZero V loc.1 y.1) x :=
    hmd_ext.comp x (mdifferentiable_subtype_val (X := X) (L₁.cover.U i) x)
  have hpre_open : IsOpen {y : L₁.cover.U i | y.1 ∈ (L₂.cover.U j : Set X)} :=
    (L₂.cover.U j).isOpen.preimage continuous_subtype_val
  refine hmd_comp.congr_of_eventuallyEq ?_
  filter_upwards [hpre_open.mem_nhds hxj] with y hyj
  rw [bundleEquivMapFunction_eq e s i j y hyj]
  have hyV : y.1 ∈ V := ⟨y.2, hyj⟩
  dsimp only [extendByZero]
  rw [dite_eq_left hyV]
  rfl

/-- Linear map `H⁰(L₂) →ₗ[ℂ] H⁰(L₁)` induced by `e : BundleEquiv L₁ L₂`. -/
noncomputable def BundleEquiv.toLinearMap {L₁ L₂ : HoloLineBundle X} (e : BundleEquiv L₁ L₂) :
    H0 L₂ →ₗ[ℂ] H0 L₁ where
  toFun s :=
    ⟨fun i => ⟨bundleEquivMapFunction e s i, bundleEquivMapFunction_mdiff e s i⟩,
     by
      intro i i'
      ext x
      let j := localCoverIndex L₂.cover x.1
      have hxj : x.1 ∈ L₂.cover.U j := localCoverIndex_mem L₂.cover x.1
      change bundleEquivMapFunction e s i ⟨x.1, x.2.1⟩ =
        ((L₁.bundle.transition i i').toMul.1 x : ℂ) *
          bundleEquivMapFunction e s i' ⟨x.1, x.2.2⟩
      rw [bundleEquivMapFunction_eq e s i j ⟨x.1, x.2.1⟩ hxj,
        bundleEquivMapFunction_eq e s i' j ⟨x.1, x.2.2⟩ hxj, ← mul_assoc]
      have hl := e.compat_left i i' j ⟨x.1, x.2, hxj⟩
      rw [← hl]⟩
  map_add' s t := by
    apply Subtype.ext; funext i; ext x
    simp [bundleEquivMapFunction, mul_add]
  map_smul' c s := by
    apply Subtype.ext; funext i; ext x
    simp [bundleEquivMapFunction]; ring

/-- Linear equivalence `H⁰(L₁) ≃ₗ[ℂ] H⁰(L₂)` induced by `e : BundleEquiv L₁ L₂`. -/
noncomputable def BundleEquiv.h0Equiv {L₁ L₂ : HoloLineBundle X} (e : BundleEquiv L₁ L₂) :
    H0 L₁ ≃ₗ[ℂ] H0 L₂ where
  toFun := e.symm.toLinearMap
  invFun := e.toLinearMap
  map_add' := e.symm.toLinearMap.map_add
  map_smul' := e.symm.toLinearMap.map_smul
  left_inv s := by
    apply Subtype.ext; funext i; ext x
    let j := localCoverIndex L₂.cover x.1
    have hxj : x.1 ∈ L₂.cover.U j := localCoverIndex_mem L₂.cover x.1
    change bundleEquivMapFunction e (e.symm.toLinearMap s) i x = (s.1 i).1 x
    rw [bundleEquivMapFunction_eq e (e.symm.toLinearMap s) i j x hxj]
    change ((e.ψ i j).toMul.1 ⟨x.1, x.2, hxj⟩ : ℂ) *
        bundleEquivMapFunction e.symm s j ⟨x.1, hxj⟩ = (s.1 i).1 x
    rw [bundleEquivMapFunction_eq e.symm s j i ⟨x.1, hxj⟩ x.2]
    rw [e.symm_ψ_apply]
    have hne : ((e.ψ i j).toMul.1 ⟨x.1, x.2, hxj⟩ : ℂ) ≠ 0 := Units.ne_zero _
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  right_inv s := by
    apply Subtype.ext; funext j; ext x
    let i := localCoverIndex L₁.cover x.1
    have hxi : x.1 ∈ L₁.cover.U i := localCoverIndex_mem L₁.cover x.1
    change bundleEquivMapFunction e.symm (e.toLinearMap s) j x = (s.1 j).1 x
    rw [bundleEquivMapFunction_eq e.symm (e.toLinearMap s) j i x hxi]
    rw [e.symm_ψ_apply]
    change ((e.ψ i j).toMul.1 ⟨x.1, hxi, x.2⟩ : ℂ)⁻¹ *
        bundleEquivMapFunction e s i ⟨x.1, hxi⟩ = (s.1 j).1 x
    rw [bundleEquivMapFunction_eq e s i j ⟨x.1, hxi⟩ x.2]
    have hne : ((e.ψ i j).toMul.1 ⟨x.1, hxi, x.2⟩ : ℂ) ≠ 0 := Units.ne_zero _
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-! ## Point vanishing, evaluation linear map, and basepoint-freeness -/

/-- A section `s ∈ H⁰(L)` vanishes at `P` if all local chart representatives covering `P`
vanish at `P`. -/
def vanishesAt (L : HoloLineBundle X) (s : H0 L) (P : X) : Prop :=
  ∀ i : Fin L.cover.n, ∀ hP : P ∈ L.cover.U i, (s.1 i).1 ⟨P, hP⟩ = 0

/-- Vanishing in one chart containing `P` implies vanishing in all charts containing `P`,
because transition functions take values in `ℂˣ`. -/
lemma vanishesAt_iff_mem (L : HoloLineBundle X) (s : H0 L) {P : X}
    (i : Fin L.cover.n) (hP : P ∈ L.cover.U i) :
    vanishesAt L s P ↔ (s.1 i).1 ⟨P, hP⟩ = 0 := by
  refine ⟨fun h => h i hP, fun hi j hj => ?_⟩
  have hji := congrFun (congrArg Subtype.val (s.2 j i)) ⟨P, hj, hP⟩
  change (s.1 j).1 ⟨P, hj⟩ =
    ((L.bundle.transition j i).toMul.1 ⟨P, hj, hP⟩ : ℂ) * (s.1 i).1 ⟨P, hP⟩ at hji
  rw [hji, hi, mul_zero]

/-- Linear evaluation map `H⁰(L) →ₗ[ℂ] ℂ` in a chosen chart around `P`. -/
noncomputable def evalAtPointLinear (L : HoloLineBundle X) (P : X) : H0 L →ₗ[ℂ] ℂ where
  toFun s := (s.1 (localCoverIndex L.cover P)).1 ⟨P, localCoverIndex_mem L.cover P⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The submodule of sections vanishing at `P`. -/
noncomputable def vanishingSubmodule (L : HoloLineBundle X) (P : X) : Submodule ℂ (H0 L) where
  carrier := {s | vanishesAt L s P}
  zero_mem' _ _ := rfl
  add_mem' ha hb i hP := by simp [ha i hP, hb i hP]
  smul_mem' c a ha i hP := by simp [ha i hP]

lemma mem_vanishingSubmodule_iff (L : HoloLineBundle X) (P : X) (s : H0 L) :
    s ∈ vanishingSubmodule L P ↔ evalAtPointLinear L P s = 0 :=
  vanishesAt_iff_mem L s (localCoverIndex L.cover P) (localCoverIndex_mem L.cover P)

/-- A line bundle `L` is basepoint-free if at every point `P` some section does not vanish. -/
def IsBasepointFree (L : HoloLineBundle X) : Prop :=
  ∀ P : X, ∃ s : H0 L, ¬ vanishesAt L s P

/-- On a basepoint-free bundle, `H⁰(L(-P))` (= `vanishingSubmodule L P`) has codimension
exactly `1` inside `H⁰(L)`. -/
theorem finrank_vanishingSubmodule_add_one (L : HoloLineBundle X)
    [FiniteDimensional ℂ (H0 L)] (hL : IsBasepointFree L) (P : X) :
    Module.finrank ℂ (vanishingSubmodule L P) + 1 = Module.finrank ℂ (H0 L) := by
  obtain ⟨s₀, hs₀⟩ := hL P
  have hval : evalAtPointLinear L P s₀ ≠ 0 := by
    intro h0
    apply hs₀
    exact (vanishesAt_iff_mem L s₀ (localCoverIndex L.cover P) (localCoverIndex_mem L.cover P)).mpr h0
  let s : H0 L := (evalAtPointLinear L P s₀)⁻¹ • s₀
  have hs_eval : evalAtPointLinear L P s = 1 := by
    simp [s, map_smul, inv_mul_cancel₀ hval]
  let e : H0 L ≃ₗ[ℂ] vanishingSubmodule L P × ℂ :=
    { toFun := fun x =>
        (⟨x + (-(evalAtPointLinear L P x)) • s, by
            rw [mem_vanishingSubmodule_iff, map_add, map_smul, smul_eq_mul, hs_eval,
              mul_one, add_neg_cancel]⟩,
         evalAtPointLinear L P x)
      invFun := fun p => p.1.1 + p.2 • s
      map_add' := fun x y => by
        apply Prod.ext
        · apply Subtype.ext
          change x + y + (-(evalAtPointLinear L P (x + y))) • s =
            (x + (-(evalAtPointLinear L P x)) • s) + (y + (-(evalAtPointLinear L P y)) • s)
          rw [map_add, neg_add, add_smul, add_assoc, add_left_comm y, ← add_assoc]
        · simp [map_add]
      map_smul' := fun c x => by
        apply Prod.ext
        · apply Subtype.ext
          change c • x + (-(evalAtPointLinear L P (c • x))) • s =
            c • (x + (-(evalAtPointLinear L P x)) • s)
          rw [map_smul, smul_eq_mul, smul_add]
          congr 1
          dsimp only [s]
          rw [smul_smul, smul_smul, smul_smul]
          congr 1
          ring
        · simp [map_smul]
      left_inv := fun x => by
        change (x + (-(evalAtPointLinear L P x)) • s) + (evalAtPointLinear L P x) • s = x
        rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
      right_inv := fun p => by
        apply Prod.ext
        · apply Subtype.ext
          have hp : evalAtPointLinear L P p.1.1 = 0 :=
            (mem_vanishingSubmodule_iff L P p.1.1).mp p.1.2
          change (p.1.1 + p.2 • s) + (-(evalAtPointLinear L P (p.1.1 + p.2 • s))) • s = p.1.1
          rw [map_add, map_smul, smul_eq_mul, hp, hs_eval, mul_one, zero_add, add_assoc,
            ← add_smul, add_neg_cancel, zero_smul, add_zero]
        · have hp : evalAtPointLinear L P p.1.1 = 0 :=
            (mem_vanishingSubmodule_iff L P p.1.1).mp p.1.2
          simp [map_add, map_smul, hp, hs_eval] }
  let : AddCommGroup ↥(vanishingSubmodule L P) := Module.addCommMonoidToAddCommGroup ℂ
  have : Module.Free ℂ ↥(vanishingSubmodule L P) := Module.Free.of_divisionRing ℂ _
  have : Module.Finite ℂ ↥(vanishingSubmodule L P) :=
    Module.Finite.of_surjective ((LinearMap.fst ℂ ↥(vanishingSubmodule L P) ℂ).comp e.toLinearMap)
      (Prod.fst_surjective.comp e.surjective)
  have hdim := e.finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at hdim
  exact hdim.symm

end RiemannSurface.LineBundle

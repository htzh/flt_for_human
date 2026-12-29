/-
# A concrete sheaf layer for Riemann surfaces

This file introduces the first, deliberate definition layer of the Riemann-surface
theory: sheaves of abelian groups on a topological space, finite-cover Čech complexes,
and the two basic analytic sheaves `O_X` and `O_X^*`.

The design is intentionally concrete:

* `AbSheaf X` is a sheaf of abelian groups on `X` with additive sections; it does not
  go through Mathlib's universe-polymorphic category-theoretic sheaf API.
* The Čech complex is written for a fixed `FiniteCover X`, following the finite-cover
  pattern already used by the Kirov–Dolbeault development.
* `O_X^*` is represented as `Additive` of the multiplicative group of nonzero
  holomorphic functions, so line-bundle cocycles can reuse the same additive Čech
  quotient as every other sheaf.
* `Holo` and `UnitHolo` are genuine functions on the open submanifolds, with restriction
  given by precomposition with the open inclusion. Gluing is the usual pointwise
  gluing, proved locally using `MDifferentiableOn` and the charted-space structure on
  open subsets.
-/
module

public import Mathlib.Topology.Sets.Opens
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open TopologicalSpace

namespace RiemannSurface.Sheaf

/-! ## Sheaves of abelian groups -/

/-- A concrete sheaf of abelian groups on a topological space `X`.

The section types are in `Type` (for `X : Type`), so the later cohomology API does not
carry universe parameters. The family `Opens X → Type` and the structure itself live one
universe up, but this is hidden from consumers. -/
structure AbSheaf (X : Type) [TopologicalSpace X] where
  /-- Sections over an open set. -/
  sections : Opens X → Type
  /-- The additive group structure on sections over each open set. -/
  addCommGroup : ∀ U, AddCommGroup (sections U)
  /-- Restriction of sections along an inclusion of open sets. -/
  res : ∀ {U V : Opens X}, V ≤ U → sections U →+ sections V
  /-- Restriction along the identity is the identity. -/
  res_id : ∀ (U : Opens X) (s : sections U), res le_rfl s = s
  /-- Restrictions compose. -/
  res_comp : ∀ {U V W : Opens X} (hWV : W ≤ V) (hVU : V ≤ U) (s : sections U),
    res hWV (res hVU s) = res (hWV.trans hVU) s
  /-- Two sections agreeing on a cover are equal. -/
  locality : ∀ {U : Opens X} {ι : Type} (V : ι → Opens X)
    (hU : (⨆ i, V i) = U) (s t : sections U),
    (∀ i, res (hU ▸ le_iSup V i) s = res (hU ▸ le_iSup V i) t) → s = t
  /-- A compatible family on a cover glues to a section on the union. -/
  gluing : ∀ {U : Opens X} {ι : Type} (V : ι → Opens X)
    (hU : (⨆ i, V i) = U) (s : ∀ i, sections (V i)),
    (∀ i j,
      res (inf_le_left : V i ⊓ V j ≤ V i) (s i) =
      res (inf_le_right : V i ⊓ V j ≤ V j) (s j)) →
    ∃ t : sections U, ∀ i, res (hU ▸ le_iSup V i) t = s i

attribute [instance] AbSheaf.addCommGroup

/-- A finite open cover of `X`, indexed by `Fin n`. -/
structure FiniteCover (X : Type) [TopologicalSpace X] where
  n : ℕ
  U : Fin n → Opens X
  covers : (⨆ i, U i) = ⊤

variable {X : Type} [TopologicalSpace X]

/-! ## Čech cochains and cohomology for a finite cover -/

/-- Degree-zero Čech cochains on a finite cover. -/
abbrev Cochain0 (ℱ : AbSheaf X) (𝒰 : FiniteCover X) : Type :=
  ∀ i : Fin 𝒰.n, ℱ.sections (𝒰.U i)

/-- Degree-one Čech cochains on a finite cover. -/
abbrev Cochain1 (ℱ : AbSheaf X) (𝒰 : FiniteCover X) : Type :=
  ∀ i j : Fin 𝒰.n, ℱ.sections (𝒰.U i ⊓ 𝒰.U j)

/-- Degree-two Čech cochains on a finite cover. -/
abbrev Cochain2 (ℱ : AbSheaf X) (𝒰 : FiniteCover X) : Type :=
  ∀ i j k : Fin 𝒰.n, ℱ.sections ((𝒰.U i ⊓ 𝒰.U j) ⊓ 𝒰.U k)

/-- The Čech differential
`(δ⁰ c) i j = c j|_{U_i ∩ U_j} - c i|_{U_i ∩ U_j}`. -/
def cechDelta0 (ℱ : AbSheaf X) (𝒰 : FiniteCover X) :
    Cochain0 ℱ 𝒰 →+ Cochain1 ℱ 𝒰 where
  toFun c i j := ℱ.res inf_le_right (c j) - ℱ.res inf_le_left (c i)
  map_zero' := by ext i j; simp
  map_add' a b := by ext i j; simp [sub_add_sub_comm]

/-- The Čech differential
`(δ¹ c) i j k = c j k - c i k + c i j` on `U_i ∩ U_j ∩ U_k`. -/
def cechDelta1 (ℱ : AbSheaf X) (𝒰 : FiniteCover X) :
    Cochain1 ℱ 𝒰 →+ Cochain2 ℱ 𝒰 where
  toFun c i j k :=
    ℱ.res (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (c j k)
      - ℱ.res (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (c i k)
      + ℱ.res inf_le_left (c i j)
  map_zero' := by ext i j k; simp
  map_add' a b := by ext i j k; simp only [Pi.add_apply, map_add]; abel

/-- The Čech differential squares to zero. -/
theorem cechDelta1_comp_cechDelta0 (ℱ : AbSheaf X) (𝒰 : FiniteCover X) :
    (cechDelta1 ℱ 𝒰).comp (cechDelta0 ℱ 𝒰) = 0 := by
  ext c i j k
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, cechDelta1, cechDelta0]
  simp [ℱ.res_comp]

/-- Čech `H⁰` of a finite cover: the kernel of `δ⁰`. -/
abbrev CechH0 (ℱ : AbSheaf X) (𝒰 : FiniteCover X) : Type :=
  (cechDelta0 ℱ 𝒰).ker

/-- Čech `H¹` of a finite cover: `Z¹ / B¹`. -/
abbrev CechH1 (ℱ : AbSheaf X) (𝒰 : FiniteCover X) : Type :=
  (cechDelta1 ℱ 𝒰).ker ⧸
    ((cechDelta0 ℱ 𝒰).range.comap (cechDelta1 ℱ 𝒰).ker.subtype)

/-- A global section restricts to a `0`-cocycle on any finite cover. -/
noncomputable def cechH0OfSections (ℱ : AbSheaf X) (𝒰 : FiniteCover X)
    (s : ℱ.sections ⊤) : CechH0 ℱ 𝒰 :=
  ⟨fun i => ℱ.res (le_top : 𝒰.U i ≤ ⊤) s, by
    ext i j
    simp [cechDelta0, ℱ.res_comp]
  ⟩

/-- A `0`-cocycle glues to a global section. -/
noncomputable def cechH0ToSections (ℱ : AbSheaf X) (𝒰 : FiniteCover X)
    (h : CechH0 ℱ 𝒰) : ℱ.sections ⊤ :=
  Classical.choose (ℱ.gluing (fun i => 𝒰.U i) 𝒰.covers (fun i => h.1 i) (by
    intro i j
    have hz := congrFun (congrFun h.2 i) j
    simp only [Pi.zero_apply, cechDelta0] at hz
    exact (sub_eq_zero.mp hz).symm))

/-- The chosen glued section restricts back to the cocycle. -/
lemma cechH0ToSections_restrict (ℱ : AbSheaf X) (𝒰 : FiniteCover X)
    (h : CechH0 ℱ 𝒰) (i : Fin 𝒰.n) :
    ℱ.res (𝒰.covers ▸ le_iSup 𝒰.U i) (cechH0ToSections ℱ 𝒰 h) = h.1 i :=
  Classical.choose_spec (ℱ.gluing (fun i => 𝒰.U i) 𝒰.covers (fun i => h.1 i) (by
    intro i j
    have hz := congrFun (congrFun h.2 i) j
    simp only [Pi.zero_apply, cechDelta0] at hz
    exact (sub_eq_zero.mp hz).symm)) i

/-- Gluing of `0`-cocycles is additive. -/
lemma cechH0ToSections_add (ℱ : AbSheaf X) (𝒰 : FiniteCover X)
    (h k : CechH0 ℱ 𝒰) :
    cechH0ToSections ℱ 𝒰 (h + k) =
      cechH0ToSections ℱ 𝒰 h + cechH0ToSections ℱ 𝒰 k := by
  apply ℱ.locality (fun i : Fin 𝒰.n => 𝒰.U i) 𝒰.covers
  intro i
  rw [map_add, cechH0ToSections_restrict, cechH0ToSections_restrict,
    cechH0ToSections_restrict]
  rfl

/-- The round trip from a `0`-cocycle to a global section and back is the identity. -/
lemma cechH0ToSections_left_inv (ℱ : AbSheaf X) (𝒰 : FiniteCover X)
    (h : CechH0 ℱ 𝒰) :
    cechH0OfSections ℱ 𝒰 (cechH0ToSections ℱ 𝒰 h) = h := by
  apply Subtype.ext
  funext i
  have hres := cechH0ToSections_restrict ℱ 𝒰 h i
  simpa [cechH0OfSections] using hres

/-- The round trip from a global section to a `0`-cocycle and back is the identity. -/
lemma cechH0ToSections_right_inv (ℱ : AbSheaf X) (𝒰 : FiniteCover X)
    (s : ℱ.sections ⊤) :
    cechH0ToSections ℱ 𝒰 (cechH0OfSections ℱ 𝒰 s) = s := by
  apply ℱ.locality (fun i : Fin 𝒰.n => 𝒰.U i) 𝒰.covers
  intro i
  rw [cechH0ToSections_restrict]
  rfl

/-- For a finite cover, Čech `H⁰` is the global sections:
`H⁰(𝒰, ℱ) ≃+ Γ(X, ℱ)`. -/
noncomputable def cechH0Equiv (ℱ : AbSheaf X) (𝒰 : FiniteCover X) :
    CechH0 ℱ 𝒰 ≃+ ℱ.sections ⊤ where
  toFun := cechH0ToSections ℱ 𝒰
  invFun := cechH0OfSections ℱ 𝒰
  left_inv := cechH0ToSections_left_inv ℱ 𝒰
  right_inv := cechH0ToSections_right_inv ℱ 𝒰
  map_add' := cechH0ToSections_add ℱ 𝒰

/-! ## The sheaves `O_X` and `O_X^*` -/

section Holomorphic

variable [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- On an open set, differentiability within the set is the same as differentiability
on the open submanifold. -/
lemma mdifferentiableOn_iff_subtype (s : Opens X) (f : X → ℂ) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (s : Set X) ↔
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : s => f x) := by
  constructor
  · intro hf x
    have hx : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x.1 :=
      (hf x.1 x.2).mdifferentiableAt (s.isOpen.mem_nhds x.2)
    have hcomp :=
      (differentiableWithinAt_localInvariantProp (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)))
        |>.liftPropAt_iff_comp_subtype_val (U := s) f x
    have hx' : ChartedSpace.LiftPropAt
        (DifferentiableWithinAtProp 𝓘(ℂ) 𝓘(ℂ)) f x.1 := hx
    have hcomp' : ChartedSpace.LiftPropAt
        (DifferentiableWithinAtProp 𝓘(ℂ) 𝓘(ℂ)) (fun y : s => f y) x :=
      hcomp.mp hx'
    exact hcomp'
  · intro hf x hx
    have hx' : ChartedSpace.LiftPropAt
        (DifferentiableWithinAtProp 𝓘(ℂ) 𝓘(ℂ)) (fun y : s => f y) ⟨x, hx⟩ :=
      hf ⟨x, hx⟩
    have hcomp :=
      (differentiableWithinAt_localInvariantProp (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)))
        |>.liftPropAt_iff_comp_subtype_val (U := s) f ⟨x, hx⟩
    have hAt : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := hcomp.mpr hx'
    exact hAt.mdifferentiableWithinAt

/-- Extend a function on an open set by zero outside it. -/
noncomputable def extendByZero (s : Opens X) (f : s → ℂ) : X → ℂ := by
  classical
  exact fun y => if hy : y ∈ s then f ⟨y, hy⟩ else 0

/-- The zero extension of a holomorphic function is holomorphic at every point of its
original open domain. -/
lemma mdifferentiableAt_extendByZero (s : Opens X) {f : s → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {x : X} (hx : x ∈ s) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (extendByZero s f) x := by
  have hFsub : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (fun y : s => extendByZero s f y) := by
    simpa [extendByZero] using hf
  have hFs : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (extendByZero s f) (s : Set X) :=
    (mdifferentiableOn_iff_subtype s (extendByZero s f)).mpr hFsub
  exact (hFs x hx).mdifferentiableAt (s.isOpen.mem_nhds hx)

/-- The inclusion of an open subset into the ambient manifold is holomorphic. -/
lemma mdifferentiable_subtype_val (U : Opens X) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → X) := by
  intro x
  exact
    (differentiableWithinAt_localInvariantProp (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)))
      |>.liftProp_subtype_val (fun y => differentiableWithinAt_id) U x

/-- Holomorphic functions on an open set form a complex submodule of all functions. -/
def holoSubmodule (U : Opens X) : Submodule ℂ (U → ℂ) where
  carrier := { f | MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f }
  zero_mem' := mdifferentiable_const
  add_mem' := fun hf hg => hf.add hg
  smul_mem' := fun c f hf => by
    change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : U => c * f x)
    exact (mdifferentiable_const (c := c)).mul hf

/-- The complex vector space of holomorphic functions on an open set. -/
abbrev Holo (U : Opens X) : Type := ↥(holoSubmodule (X := X) U)

/-- Restriction of holomorphic functions along an inclusion of open sets. -/
noncomputable def holoRes {U V : Opens X} (h : V ≤ U) :
    Holo (X := X) U →+ Holo (X := X) V where
  toFun f := ⟨fun x => f.1 (Opens.inclusion h x), by
    have hinc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Opens.inclusion h : V → U) :=
      (contMDiff_inclusion (I := 𝓘(ℂ)) (n := ω) h).mdifferentiable (by simp)
    change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x => f.1 (Opens.inclusion h x))
    simpa [Function.comp_def] using f.2.comp hinc
  ⟩
  map_zero' := by ext x; rfl
  map_add' := by intro f g; ext x; rfl

/-- Separation for holomorphic functions on a cover. -/
lemma holo_locality {U : Opens X} {ι : Type} (V : ι → Opens X)
    (hU : (⨆ i, V i) = U) (s t : Holo (X := X) U)
    (h : ∀ i, holoRes (X := X) (hU ▸ le_iSup V i) s =
      holoRes (X := X) (hU ▸ le_iSup V i) t) : s = t := by
  ext x
  have hx : (x : X) ∈ (⨆ i, V i) := by rw [hU]; exact x.2
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hx
  have hloc := congrFun (congrArg (fun f : Holo (X := X) (V i) => (f : V i → ℂ)) (h i)) ⟨x, hxi⟩
  simpa [holoRes] using hloc

/-- Gluing for holomorphic functions on a cover. -/
lemma holo_glue {U : Opens X} {ι : Type} (V : ι → Opens X)
    (hU : (⨆ i, V i) = U) (s : ∀ i, Holo (X := X) (V i))
    (hcompat : ∀ i j,
      holoRes (X := X) (inf_le_left : V i ⊓ V j ≤ V i) (s i) =
      holoRes (X := X) (inf_le_right : V i ⊓ V j ≤ V j) (s j)) :
    ∃ t : Holo (X := X) U, ∀ i, holoRes (X := X) (hU ▸ le_iSup V i) t = s i := by
  classical
  have hcompat_eval : ∀ (i j : ι) {x : X} (hi : x ∈ V i) (hj : x ∈ V j),
      (s i).1 ⟨x, hi⟩ = (s j).1 ⟨x, hj⟩ := by
    intro i j x hi hj
    let y : ↥(V i ⊓ V j) := ⟨x, hi, hj⟩
    have h := congrFun (congrArg
      (fun f : Holo (X := X) (V i ⊓ V j) => (f : ↥(V i ⊓ V j) → ℂ))
      (hcompat i j)) y
    simpa [holoRes] using h
  have hcov : ∀ x : U, ∃ i, (x : X) ∈ V i := by
    intro x
    have hx : (x : X) ∈ (⨆ i, V i) := by rw [hU]; exact x.2
    exact Opens.mem_iSup.mp hx
  let idx : U → ι := fun x => Classical.choose (hcov x)
  have hmem : ∀ x : U, (x : X) ∈ V (idx x) := fun x => Classical.choose_spec (hcov x)
  let tVal : U → ℂ := fun x => (s (idx x)).1 ⟨x.1, hmem x⟩
  have htMD : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) tVal := by
    intro x
    let i := idx x
    let Fi : X → ℂ := extendByZero (V i) (s i : V i → ℂ)
    have hFi : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Fi x.1 :=
      mdifferentiableAt_extendByZero (V i) (s i).2 (hmem x)
    have hgi : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y : U => Fi y.1) x :=
      MDifferentiableAt.comp (f := Subtype.val) x (g := Fi) hFi
        (mdifferentiable_subtype_val (X := X) U x)
    have hev : ∀ᶠ y : U in 𝓝 x, (y : X) ∈ V i :=
      (continuous_subtype_val.continuousAt.preimage_mem_nhds
        ((V i).isOpen.mem_nhds (hmem x)))
    have heq : tVal =ᶠ[𝓝 x] (fun y : U => Fi y.1) := by
      filter_upwards [hev] with y hy
      have hty : tVal y = (s i).1 ⟨y.1, hy⟩ := by
        dsimp [tVal]
        exact hcompat_eval (idx y) i (hmem y) hy
      have hFi' : Fi y.1 = (s i).1 ⟨y.1, hy⟩ := by
        dsimp [Fi, extendByZero]
        rw [dite_eq_left hy]
      rw [hty, hFi']
    exact hgi.congr_of_eventuallyEq heq
  refine ⟨⟨tVal, htMD⟩, ?_⟩
  intro i
  ext x
  change tVal ⟨x.1, (hU ▸ le_iSup V i) x.2⟩ = (s i).1 x
  dsimp [tVal]
  exact hcompat_eval (idx ⟨x.1, (hU ▸ le_iSup V i) x.2⟩) i
    (hmem ⟨x.1, (hU ▸ le_iSup V i) x.2⟩) x.2

/-- The sheaf `O_X` of holomorphic functions on `X`. -/
noncomputable def holomorphicSheaf : AbSheaf X where
  sections U := Holo (X := X) U
  addCommGroup U := inferInstance
  res h := holoRes (X := X) h
  res_id := by intro U s; ext x; rfl
  res_comp := by intro U V W hWV hVU s; ext x; rfl
  locality := holo_locality (X := X)
  gluing := holo_glue (X := X)

/-- Nonzero holomorphic functions on an open set form a multiplicative subgroup of
`U → ℂˣ`. -/
def unitHoloSubgroup (U : Opens X) : Subgroup (U → ℂˣ) where
  carrier := { f | MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : U => (f x : ℂ)) }
  one_mem' := by
    show MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : U => (((1 : U → ℂˣ) x : ℂˣ) : ℂ))
    simpa using
      (mdifferentiable_const (c := (1 : ℂ)) :
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun _ : U => (1 : ℂ)))
  mul_mem' := by
    intro f g hf hg
    show MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : U => (((f * g) x : ℂˣ) : ℂ))
    have h : (fun x : U => (((f * g) x : ℂˣ) : ℂ)) =
        (fun x : U => (f x : ℂ) * (g x : ℂ)) := by
      ext x
      simp
    rw [h]
    exact hf.mul hg
  inv_mem' := by
    intro f hf
    show MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : U => (((f⁻¹) x : ℂˣ) : ℂ))
    have h : (fun x : U => (((f⁻¹) x : ℂˣ) : ℂ)) =
        (fun x : U => ((f x : ℂ))⁻¹) := by
      ext x
      simp
    rw [h]
    exact hf.inv (fun x => (f x).ne_zero)

/-- The additive group of nonzero holomorphic functions on an open set, written
additively so it reuses the additive Čech layer. -/
abbrev UnitHolo (U : Opens X) : Type := Additive ↥(unitHoloSubgroup (X := X) U)

/-- Restriction of nonzero holomorphic functions, first as a multiplicative hom. -/
noncomputable def unitHoloResMonoid {U V : Opens X} (h : V ≤ U) :
    ↥(unitHoloSubgroup (X := X) U) →* ↥(unitHoloSubgroup (X := X) V) where
  toFun f := ⟨fun x => f.1 (Opens.inclusion h x), by
    have hinc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Opens.inclusion h : V → U) :=
      (contMDiff_inclusion (I := 𝓘(ℂ)) (n := ω) h).mdifferentiable (by simp)
    have hcomp : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun y : U => (f.1 y : ℂ)) := f.2
    change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : V => (f.1 (Opens.inclusion h x) : ℂ))
    simpa [Function.comp_def] using hcomp.comp hinc
  ⟩
  map_one' := by ext x; rfl
  map_mul' := by intro f g; ext x; rfl

/-- Restriction of nonzero holomorphic functions, in additive notation. -/
noncomputable def unitHoloRes {U V : Opens X} (h : V ≤ U) :
    UnitHolo (X := X) U →+ UnitHolo (X := X) V :=
  MonoidHom.toAdditive (unitHoloResMonoid (X := X) h)

/-- Forget the unit and remember only the underlying holomorphic function. -/
noncomputable def unitHoloToHolo (U : Opens X) (s : UnitHolo (X := X) U) :
    Holo (X := X) U :=
  ⟨fun x => (s.toMul.1 x : ℂ), s.toMul.2⟩

/-- Forgetting units is injective. -/
lemma unitHoloToHolo_injective (U : Opens X) :
    Function.Injective (unitHoloToHolo (X := X) U) := by
  intro a b h
  apply Additive.ext
  apply Subtype.ext
  funext x
  apply Units.ext
  have hx := congrFun (congrArg (fun f : Holo (X := X) U => (f : U → ℂ)) h) x
  simpa [unitHoloToHolo] using hx

/-- Forgetting units commutes with restriction. -/
lemma unitHoloToHolo_res {U V : Opens X} (h : V ≤ U) (s : UnitHolo (X := X) U) :
    unitHoloToHolo (X := X) V (unitHoloRes (X := X) h s) =
      holoRes (X := X) h (unitHoloToHolo (X := X) U s) := by
  rfl

/-- The sheaf `O_X^*` of nonzero holomorphic functions on `X`, written additively. -/
noncomputable def unitHolomorphicSheaf : AbSheaf X where
  sections U := UnitHolo (X := X) U
  addCommGroup U := inferInstance
  res h := unitHoloRes (X := X) h
  res_id := by
    intro U s
    apply Additive.ext
    apply Subtype.ext
    rfl
  res_comp := by
    intro U V W hWV hVU s
    apply Additive.ext
    apply Subtype.ext
    rfl
  locality := by
    intro U ι V hU s t h
    apply unitHoloToHolo_injective (X := X) U
    apply holo_locality (X := X) V hU
      (unitHoloToHolo (X := X) U s) (unitHoloToHolo (X := X) U t)
    intro i
    rw [← unitHoloToHolo_res, ← unitHoloToHolo_res]
    exact congrArg (unitHoloToHolo (X := X) (V i)) (h i)
  gluing := by
    intro U ι V hU s hcompat
    classical
    let f : ∀ i, Holo (X := X) (V i) := fun i => unitHoloToHolo (X := X) (V i) (s i)
    have hcompat_holo : ∀ i j,
        holoRes (X := X) (inf_le_left : V i ⊓ V j ≤ V i) (f i) =
          holoRes (X := X) (inf_le_right : V i ⊓ V j ≤ V j) (f j) := by
      intro i j
      rw [← unitHoloToHolo_res, ← unitHoloToHolo_res]
      exact congrArg (unitHoloToHolo (X := X) (V i ⊓ V j)) (hcompat i j)
    obtain ⟨t, ht⟩ := holo_glue (X := X) V hU f hcompat_holo
    have ht_ne : ∀ x : U, t.1 x ≠ 0 := by
      intro x
      have hx : (x : X) ∈ (⨆ i, V i) := by rw [hU]; exact x.2
      obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hx
      have hti := congrFun (congrArg
        (fun g : Holo (X := X) (V i) => (g : V i → ℂ)) (ht i)) ⟨x, hxi⟩
      have hxeq : t.1 x = (s i).toMul.1 ⟨x, hxi⟩ := by
        simpa [f, unitHoloToHolo, holoRes] using hti
      rw [hxeq]
      exact (s i).toMul.1 ⟨x, hxi⟩ |>.ne_zero
    let tUnitFn : U → ℂˣ := fun x => Units.mk0 (t.1 x) (ht_ne x)
    have htUnitHolo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
        (fun x : U => (tUnitFn x : ℂ)) := by
      change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) t.1
      exact t.2
    let tUnit : UnitHolo (X := X) U := Additive.ofMul ⟨tUnitFn, htUnitHolo⟩
    refine ⟨tUnit, ?_⟩
    intro i
    apply unitHoloToHolo_injective (X := X) (V i)
    rw [unitHoloToHolo_res]
    exact ht i

end Holomorphic

end RiemannSurface.Sheaf

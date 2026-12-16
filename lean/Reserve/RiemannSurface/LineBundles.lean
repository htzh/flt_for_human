/-
# Holomorphic line bundles on a fixed finite cover

This file builds the first, concrete layer of the theory of holomorphic line bundles
on a complex manifold `X`, relative to a fixed finite open cover `𝒰 : FiniteCover X`.

The conventions are those of `Reserve/RiemannSurface/Sheaves.lean`:

* `UnitHolo U` is `Additive` of the multiplicative group of nonzero holomorphic
  functions on `U`, so Čech cocycles can be written additively using the generic
  `AbSheaf` machinery.
* A holomorphic line bundle on `𝒰` is a `1`-cocycle `g` with values in `O_X^*`.
  Additively this is `cechDelta1 g = 0`; multiplicatively it says
  `g j k * (g i k)⁻¹ * g i j = 1` on `U i ⊓ U j ⊓ U k`.
* `LineBundleClass` is the Čech `H¹` of `O_X^*`; addition is tensor product and `0`
  is the class of the trivial bundle.
* A holomorphic section of a bundle `L` is a tuple of local holomorphic functions
  `s i ∈ O(U i)` satisfying `s i = g i j * s j` on `U i ⊓ U j`.
* `SectionSpace` is the complex vector space of such tuples, i.e. `H⁰(X, L)`.

Nothing here depends on a choice of global trivialisation, and we do not attempt to
identify the constructions for different covers: the cover `𝒰` is fixed throughout.

The module also contains algebraic operations on bundles over a fixed cover:
`tensorBundle`, `dualBundle`, `coboundaryBundle`, and the equivalence
`sectionSpaceCoboundaryEquiv` showing that twisting by a coboundary preserves `H⁰`
(and hence its dimension and its dependence only on the class in `LineBundleClass`).
It also records a divisor-bundle construction on `Place ℂ F` from local defining
data (`DivisorBundleData`, `bundleOfDivisor`) and the ℂ-linear comparison map
`riemannRochSpaceToSectionSpace : L(D) → H⁰(X, O(D))`. The comparison map is not
yet an equivalence: gluing local components to a global meromorphic function and
identifying global meromorphic functions with `F` (the GAGA step) remain open.

The `Place ℂ F` specialization works for `F : Type` (universe `0`), matching the
universe of the concrete `Holo`/`UnitHolo` layer; the abstract line-bundle layer is
similarly written for `X : Type`.

The module lives in the namespace `RiemannSurface.LineBundle`; the sheaf layer is
opened from `RiemannSurface.Sheaf`.
-/

import Reserve.RiemannSurface.Sheaves
import FLTForHuman.AlgebraicCurve.AbelJacobi.Surface
import FLTForHuman.AlgebraicCurve.Place.ChartAnalytic
import FLTForHuman.AlgebraicCurve.Defs.Repartitions

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open TopologicalSpace

namespace RiemannSurface.LineBundle

open RiemannSurface.Sheaf

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-! ## The line-bundle cocycle and its class in `H¹` -/

/-- A holomorphic line bundle on the fixed finite cover `𝒰`.

The transition functions are a Čech `1`-cochain `g` with values in `O_X^*` whose
additive Čech differential vanishes. Multiplicatively, `g` satisfies the cocycle
condition `g j k * (g i k)⁻¹ * g i j = 1` on every triple overlap; see
`HolomorphicLineBundle.cocycle_mul`. -/
structure HolomorphicLineBundle (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (𝒰 : FiniteCover X) where
  /-- The transition functions `g i j` on `U i ⊓ U j`. -/
  g : Cochain1 (unitHolomorphicSheaf (X := X)) 𝒰
  /-- The Čech cocycle condition, written additively in `UnitHolo`. -/
  cocycle : cechDelta1 (unitHolomorphicSheaf (X := X)) 𝒰 g = 0

/-- The transition function `g i j`, viewed with its concrete type as a nowhere-zero
holomorphic function on `U i ⊓ U j`. -/
def HolomorphicLineBundle.transition {𝒰 : FiniteCover X} (L : HolomorphicLineBundle X 𝒰)
    (i j : Fin 𝒰.n) : UnitHolo (X := X) (𝒰.U i ⊓ 𝒰.U j) := L.g i j

/-- Forgetting the additive notation in a restriction agrees with the multiplicative
restriction of units. -/
lemma toMul_unitHoloRes {U V : Opens X} (h : V ≤ U) (s : UnitHolo (X := X) U) :
    (unitHoloRes (X := X) h s).toMul = unitHoloResMonoid (X := X) h s.toMul := rfl

@[simp]
lemma unitHoloRes_toMul_apply {U V : Opens X} (h : V ≤ U) (s : UnitHolo (X := X) U)
    (x : V) :
    ((unitHoloRes (X := X) h s).toMul.1 x : ℂ) =
      (s.toMul.1 ⟨x.1, h x.2⟩ : ℂ) := rfl

lemma unitHoloResMonoid_apply {U V : Opens X} (h : V ≤ U)
    (s : ↥(unitHoloSubgroup (X := X) U)) (x : V) :
    (unitHoloResMonoid (X := X) h s).1 x = s.1 ⟨x.1, h x.2⟩ := rfl

/-- The Čech cohomology class of a line bundle, an element of
`H¹(𝒰, O_X^*) = H¹(X, O_X^*)` for the fixed cover. The inherited abelian group
structure is tensor product of line bundles, with `0` the trivial bundle class. -/
abbrev LineBundleClass (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (𝒰 : FiniteCover X) : Type :=
  CechH1 (unitHolomorphicSheaf (X := X)) 𝒰

/-- The multiplicative cocycle condition, extracted from the additive definition.
On the triple overlap `(U i ⊓ U j) ⊓ U k` it reads
`g j k * (g i k)⁻¹ * g i j = 1`. -/
lemma HolomorphicLineBundle.cocycle_mul {𝒰 : FiniteCover X}
    (L : HolomorphicLineBundle X 𝒰) (i j k : Fin 𝒰.n) :
    unitHoloResMonoid (X := X)
        (le_inf (inf_le_left.trans inf_le_right) inf_le_right : ((𝒰.U i ⊓ 𝒰.U j) ⊓ 𝒰.U k) ≤
          𝒰.U j ⊓ 𝒰.U k) (L.transition j k).toMul *
      (unitHoloResMonoid (X := X)
        (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
          ((𝒰.U i ⊓ 𝒰.U j) ⊓ 𝒰.U k) ≤ 𝒰.U i ⊓ 𝒰.U k) (L.transition i k).toMul)⁻¹ *
      unitHoloResMonoid (X := X)
        (inf_le_left : ((𝒰.U i ⊓ 𝒰.U j) ⊓ 𝒰.U k) ≤ 𝒰.U i ⊓ 𝒰.U j)
        (L.transition i j).toMul = 1 := by
  have h : ∀ i j k : Fin 𝒰.n,
      unitHoloRes (X := X)
          (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
            ((𝒰.U i ⊓ 𝒰.U j) ⊓ 𝒰.U k) ≤ 𝒰.U j ⊓ 𝒰.U k) (L.transition j k)
        - unitHoloRes (X := X)
          (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
            ((𝒰.U i ⊓ 𝒰.U j) ⊓ 𝒰.U k) ≤ 𝒰.U i ⊓ 𝒰.U k) (L.transition i k)
        + unitHoloRes (X := X)
          (inf_le_left : ((𝒰.U i ⊓ 𝒰.U j) ⊓ 𝒰.U k) ≤ 𝒰.U i ⊓ 𝒰.U j) (L.transition i j) = 0 := by
    intro i j k
    have hi := congrFun (congrFun (congrFun L.cocycle i) j) k
    dsimp only [cechDelta1, unitHolomorphicSheaf, HolomorphicLineBundle.transition] at hi
    exact hi
  have h0 := h i j k
  have hm := congrArg (fun x : UnitHolo (X := X) ((𝒰.U i ⊓ 𝒰.U j) ⊓ 𝒰.U k) => x.toMul) h0
  simpa [toMul_unitHoloRes, div_eq_mul_inv] using hm

/-- The trivial line bundle on the fixed cover, whose transition functions are all `1`
(additively, `0`). -/
noncomputable def trivialLineBundle (𝒰 : FiniteCover X) : HolomorphicLineBundle X 𝒰 where
  g := 0
  cocycle := map_zero _

/-- Tensor product of two line bundles on the fixed cover: transition functions
multiply, written additively as `L₁.g + L₂.g`. The cocycle condition follows from
additivity of `cechDelta1`. -/
noncomputable def tensorBundle {𝒰 : FiniteCover X}
    (L₁ L₂ : HolomorphicLineBundle X 𝒰) : HolomorphicLineBundle X 𝒰 where
  g := L₁.g + L₂.g
  cocycle := by
    rw [map_add, L₁.cocycle, L₂.cocycle, add_zero]

/-- The dual line bundle on the fixed cover: transition functions are inverted,
written additively as `-L.g`. -/
noncomputable def dualBundle {𝒰 : FiniteCover X}
    (L : HolomorphicLineBundle X 𝒰) : HolomorphicLineBundle X 𝒰 where
  g := -L.g
  cocycle := by
    rw [map_neg, L.cocycle, neg_zero]

/-- The coboundary line bundle attached to a `0`-cochain `u`: its transition functions
are `cechDelta0 u`, i.e. multiplicatively `u_j * (u_i)⁻¹` on `U i ⊓ U j`. Its cocycle
condition is `cechDelta1_comp_cechDelta0`. -/
noncomputable def coboundaryBundle {𝒰 : FiniteCover X}
    (u : Cochain0 (unitHolomorphicSheaf (X := X)) 𝒰) :
    HolomorphicLineBundle X 𝒰 where
  g := cechDelta0 (unitHolomorphicSheaf (X := X)) 𝒰 u
  cocycle := by
    have h := congrArg
      (fun φ : Cochain0 (unitHolomorphicSheaf (X := X)) 𝒰 →+
          Cochain2 (unitHolomorphicSheaf (X := X)) 𝒰 => φ u)
      (cechDelta1_comp_cechDelta0 (unitHolomorphicSheaf (X := X)) 𝒰)
    simpa using h

@[simp]
lemma tensorBundle_transition {𝒰 : FiniteCover X}
    (L₁ L₂ : HolomorphicLineBundle X 𝒰) (i j : Fin 𝒰.n) :
    (tensorBundle L₁ L₂).transition i j = L₁.transition i j + L₂.transition i j :=
  rfl

/-- The `i`-th component of a `0`-cochain, with its concrete type as a `UnitHolo`
section rather than the projection type of the sheaf. -/
def cochain0Unit {𝒰 : FiniteCover X}
    (u : Cochain0 (unitHolomorphicSheaf (X := X)) 𝒰) (i : Fin 𝒰.n) :
    UnitHolo (X := X) (𝒰.U i) := u i

@[simp]
lemma coboundaryBundle_transition {𝒰 : FiniteCover X}
    (u : Cochain0 (unitHolomorphicSheaf (X := X)) 𝒰) (i j : Fin 𝒰.n) :
    (coboundaryBundle u).transition i j =
      unitHoloRes (X := X) (inf_le_right : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U j) (cochain0Unit u j) -
        unitHoloRes (X := X) (inf_le_left : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U i) (cochain0Unit u i) := by
  dsimp [coboundaryBundle, HolomorphicLineBundle.transition, cechDelta0, unitHolomorphicSheaf,
    cochain0Unit]
  rfl

/-! ## Multiplication of a holomorphic function by a unit -/

/-- Multiply a holomorphic function by a nowhere-zero holomorphic function, pointwise.
This is the concrete operation through which transition functions act on local
sections. -/
noncomputable def unitHoloMul {U : Opens X} (g : UnitHolo (X := X) U)
    (f : Holo (X := X) U) : Holo (X := X) U :=
  ⟨fun x => (g.toMul.1 x : ℂ) * f.1 x, g.toMul.2.mul f.2⟩

@[simp]
lemma unitHoloMul_apply {U : Opens X} (g : UnitHolo (X := X) U)
    (f : Holo (X := X) U) (x : U) :
    (unitHoloMul g f : U → ℂ) x = (g.toMul.1 x : ℂ) * f.1 x := rfl

lemma unitHoloMul_add {U : Opens X} (g : UnitHolo (X := X) U)
    (f h : Holo (X := X) U) :
    unitHoloMul g (f + h) = unitHoloMul g f + unitHoloMul g h := by
  ext x
  simp [unitHoloMul, mul_add]

lemma unitHoloMul_smul {U : Opens X} (g : UnitHolo (X := X) U) (c : ℂ)
    (f : Holo (X := X) U) :
    unitHoloMul g (c • f) = c • unitHoloMul g f := by
  ext x
  change (g.toMul.1 x : ℂ) * (c * f.1 x) = c * ((g.toMul.1 x : ℂ) * f.1 x)
  ring

/-- Multiplication by a unit commutes with restriction of holomorphic functions. -/
lemma unitHoloMul_res {U V : Opens X} (h : V ≤ U)
    (g : UnitHolo (X := X) U) (f : Holo (X := X) U) :
    unitHoloMul (unitHoloRes (X := X) h g) (holoRes (X := X) h f) =
      holoRes (X := X) h (unitHoloMul g f) := rfl

@[simp]
lemma unitHoloMul_zero_left {U : Opens X} (f : Holo (X := X) U) :
    unitHoloMul (0 : UnitHolo (X := X) U) f = f := by
  ext x
  simp [unitHoloMul]

lemma unitHoloMul_add_left {U : Opens X} (g h : UnitHolo (X := X) U)
    (f : Holo (X := X) U) :
    unitHoloMul (g + h) f = unitHoloMul g (unitHoloMul h f) := by
  ext x
  simp [unitHoloMul, mul_assoc]

lemma unitHoloMul_comm_left {U : Opens X} (g h : UnitHolo (X := X) U)
    (f : Holo (X := X) U) :
    unitHoloMul g (unitHoloMul h f) = unitHoloMul h (unitHoloMul g f) := by
  rw [← unitHoloMul_add_left, add_comm, unitHoloMul_add_left]

lemma unitHoloMul_neg_cancel_left {U : Opens X} (g : UnitHolo (X := X) U)
    (f : Holo (X := X) U) :
    unitHoloMul (-g) (unitHoloMul g f) = f := by
  rw [← unitHoloMul_add_left, neg_add_cancel, unitHoloMul_zero_left]

lemma unitHoloMul_cancel_right {U : Opens X} (g : UnitHolo (X := X) U)
    (f : Holo (X := X) U) :
    unitHoloMul g (unitHoloMul (-g) f) = f := by
  rw [unitHoloMul_comm_left, unitHoloMul_neg_cancel_left]

/-! ## Holomorphic sections -/

/-- Restriction of holomorphic functions commutes with scalar multiplication. -/
lemma holoRes_smul {U V : Opens X} (h : V ≤ U) (c : ℂ) (f : Holo (X := X) U) :
    holoRes (X := X) h (c • f) = c • holoRes (X := X) h f := by
  ext x
  rfl

/-- The transition law for a tuple of local holomorphic functions `s i ∈ O(U i)`.

On every overlap `U i ⊓ U j`, we require
`s i = g i j * s j`, where the right-hand side is the pointwise product of the unit
`g i j` with the restriction of `s j`; see `unitHoloMul`. This is the convention
`σ_i = g_{ij} σ_j` for the local components of a section. -/
def IsHolomorphicSection (𝒰 : FiniteCover X) (L : HolomorphicLineBundle X 𝒰)
    (s : ∀ i : Fin 𝒰.n, Holo (X := X) (𝒰.U i)) : Prop :=
  ∀ i j : Fin 𝒰.n,
    holoRes (X := X) (inf_le_left : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U i) (s i) =
      unitHoloMul (L.transition i j)
        (holoRes (X := X) (inf_le_right : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U j) (s j))

/-- A holomorphic section of a line bundle `L` on the fixed cover, represented by its
local components on the cover together with the transition law. -/
structure HolomorphicSection (𝒰 : FiniteCover X) (L : HolomorphicLineBundle X 𝒰) where
  /-- The local components `s i` of the section on `U i`. -/
  val : ∀ i : Fin 𝒰.n, Holo (X := X) (𝒰.U i)
  /-- The transition law `s i = g i j * s j` on every overlap. -/
  transition : IsHolomorphicSection 𝒰 L val

/-- `H⁰(X, L)` on the fixed cover: the complex vector space of holomorphic sections,
realised as a submodule of `∏ i, O(U i)` defined by the transition law.

The module structure is pointwise; the scalar action is the analytic scalar
multiplication on `Holo` inherited from `Sheaves.lean`. -/
noncomputable def SectionSpace (𝒰 : FiniteCover X) (L : HolomorphicLineBundle X 𝒰) :
    Submodule ℂ (∀ i : Fin 𝒰.n, Holo (X := X) (𝒰.U i)) where
  carrier := { s | IsHolomorphicSection 𝒰 L s }
  zero_mem' := by
    change IsHolomorphicSection 𝒰 L 0
    intro i j
    ext x
    simp [unitHoloMul]
  add_mem' := by
    intro a b ha hb
    change IsHolomorphicSection 𝒰 L (a + b)
    intro i j
    have hai := ha i j
    have hbi := hb i j
    calc
      holoRes (X := X) (inf_le_left : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U i) (a i + b i)
          = holoRes (X := X) (inf_le_left : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U i) (a i)
            + holoRes (X := X) (inf_le_left : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U i) (b i) := by
              rw [map_add]
      _ = unitHoloMul (L.transition i j)
            (holoRes (X := X) (inf_le_right : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U j) (a j))
          + unitHoloMul (L.transition i j)
            (holoRes (X := X) (inf_le_right : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U j) (b j)) := by
              rw [hai, hbi]
      _ = unitHoloMul (L.transition i j)
            (holoRes (X := X) (inf_le_right : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U j) (a j + b j)) := by
              rw [map_add, unitHoloMul_add]
  smul_mem' := by
    intro c a ha
    change IsHolomorphicSection 𝒰 L (c • a)
    intro i j
    have hai := ha i j
    calc
      holoRes (X := X) (inf_le_left : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U i) (c • a i)
          = c • holoRes (X := X) (inf_le_left : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U i) (a i) := by
              rw [holoRes_smul]
      _ = c • unitHoloMul (L.transition i j)
            (holoRes (X := X) (inf_le_right : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U j) (a j)) := by
              rw [hai]
      _ = unitHoloMul (L.transition i j)
            (holoRes (X := X) (inf_le_right : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U j) (c • a j)) := by
              rw [holoRes_smul, unitHoloMul_smul]

/-- Membership in `H⁰(X, L) = SectionSpace 𝒰 L` is exactly the transition law. -/
@[simp]
lemma mem_sectionSpace_iff (𝒰 : FiniteCover X) (L : HolomorphicLineBundle X 𝒰)
    (s : ∀ i : Fin 𝒰.n, Holo (X := X) (𝒰.U i)) :
    s ∈ SectionSpace 𝒰 L ↔ IsHolomorphicSection 𝒰 L s := Iff.rfl

/-- A holomorphic section determines a point of `H⁰(X, L)`. -/
noncomputable def HolomorphicSection.toSectionSpace
    (𝒰 : FiniteCover X) (L : HolomorphicLineBundle X 𝒰)
    (s : HolomorphicSection 𝒰 L) : SectionSpace 𝒰 L :=
  ⟨s.val, s.transition⟩

/-! ## Twisting by a coboundary -/

/-- The ambient linear map multiplying the `i`-th component of a tuple of local
holomorphic functions by `u i⁻¹`. Here `-u i` is the inverse of the unit `u i` in
additive notation. -/
noncomputable def coboundarySectionHom {𝒰 : FiniteCover X}
    (u : Cochain0 (unitHolomorphicSheaf (X := X)) 𝒰) :
    (∀ i : Fin 𝒰.n, Holo (X := X) (𝒰.U i)) →ₗ[ℂ]
      (∀ i : Fin 𝒰.n, Holo (X := X) (𝒰.U i)) where
  toFun s i := unitHoloMul (-(cochain0Unit u i)) (s i)
  map_add' s t := by
    funext i
    simpa using unitHoloMul_add (-(cochain0Unit u i)) (s i) (t i)
  map_smul' c s := by
    funext i
    simpa using unitHoloMul_smul (-(cochain0Unit u i)) c (s i)

/-- The inverse ambient linear map multiplying the `i`-th component by `u i`. -/
noncomputable def coboundarySectionInvHom {𝒰 : FiniteCover X}
    (u : Cochain0 (unitHolomorphicSheaf (X := X)) 𝒰) :
    (∀ i : Fin 𝒰.n, Holo (X := X) (𝒰.U i)) →ₗ[ℂ]
      (∀ i : Fin 𝒰.n, Holo (X := X) (𝒰.U i)) where
  toFun s i := unitHoloMul (cochain0Unit u i) (s i)
  map_add' s t := by
    funext i
    simpa using unitHoloMul_add (cochain0Unit u i) (s i) (t i)
  map_smul' c s := by
    funext i
    simpa using unitHoloMul_smul (cochain0Unit u i) c (s i)

/-- Multiplying a section of `L` by `u i⁻¹` in each local component gives a section of
`tensorBundle L (coboundaryBundle u)`.

Indeed, on `U i ⊓ U j` the transition function of `tensorBundle L (coboundaryBundle u)`
is `g i j * (u j * u i⁻¹)`. The section law `s i = g i j * s j` is preserved because
`u i⁻¹ * s i = g i j * (u j * u i⁻¹) * (u j⁻¹ * s j)`, using commutativity of the unit
group and `u j * u j⁻¹ = 1`. -/
lemma coboundarySectionHom_mem {𝒰 : FiniteCover X}
    (L : HolomorphicLineBundle X 𝒰)
    (u : Cochain0 (unitHolomorphicSheaf (X := X)) 𝒰)
    {s : ∀ i : Fin 𝒰.n, Holo (X := X) (𝒰.U i)}
    (hs : s ∈ SectionSpace 𝒰 L) :
    coboundarySectionHom u s ∈
      SectionSpace 𝒰 (tensorBundle L (coboundaryBundle u)) := by
  have hs' : IsHolomorphicSection 𝒰 L s := hs
  change IsHolomorphicSection 𝒰 (tensorBundle L (coboundaryBundle u))
    (fun i => unitHoloMul (-(cochain0Unit u i)) (s i))
  intro i j
  dsimp only
  let a : UnitHolo (X := X) (𝒰.U i ⊓ 𝒰.U j) := L.transition i j
  let vi : UnitHolo (X := X) (𝒰.U i ⊓ 𝒰.U j) :=
    unitHoloRes (X := X) (inf_le_left : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U i) (-(cochain0Unit u i))
  let vj : UnitHolo (X := X) (𝒰.U i ⊓ 𝒰.U j) :=
    unitHoloRes (X := X) (inf_le_right : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U j) (-(cochain0Unit u j))
  let x : Holo (X := X) (𝒰.U i ⊓ 𝒰.U j) :=
    holoRes (X := X) (inf_le_right : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U j) (s j)
  have htrans : (tensorBundle L (coboundaryBundle u)).transition i j =
      a + (vi - vj) := by
    rw [tensorBundle_transition, coboundaryBundle_transition]
    dsimp [a, vi, vj]
    rw [map_neg, map_neg]
    abel
  have hleft : holoRes (X := X) (inf_le_left : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U i)
      (unitHoloMul (-(cochain0Unit u i)) (s i)) = unitHoloMul vi (unitHoloMul a x) := by
    rw [(unitHoloMul_res (X := X)
      (inf_le_left : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U i) (-(cochain0Unit u i)) (s i)).symm]
    rw [hs' i j]
  have hright : holoRes (X := X) (inf_le_right : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U j)
      (unitHoloMul (-(cochain0Unit u j)) (s j)) = unitHoloMul vj x :=
    (unitHoloMul_res (X := X)
      (inf_le_right : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U j) (-(cochain0Unit u j)) (s j)).symm
  rw [hleft, htrans, hright]
  calc
    unitHoloMul vi (unitHoloMul a x)
        = unitHoloMul a (unitHoloMul vi x) := by
            rw [unitHoloMul_comm_left]
    _ = unitHoloMul (a + (vi - vj)) (unitHoloMul vj x) := by
            rw [unitHoloMul_add_left, sub_eq_add_neg, unitHoloMul_add_left,
              unitHoloMul_neg_cancel_left, unitHoloMul_comm_left]

/-- Multiplying a section of `tensorBundle L (coboundaryBundle u)` by `u i` in each
local component gives back a section of `L`; this is the inverse of
`coboundarySectionHom` on section spaces. -/
lemma coboundarySectionInvHom_mem {𝒰 : FiniteCover X}
    (L : HolomorphicLineBundle X 𝒰)
    (u : Cochain0 (unitHolomorphicSheaf (X := X)) 𝒰)
    {s : ∀ i : Fin 𝒰.n, Holo (X := X) (𝒰.U i)}
    (hs : s ∈ SectionSpace 𝒰 (tensorBundle L (coboundaryBundle u))) :
    coboundarySectionInvHom u s ∈ SectionSpace 𝒰 L := by
  have hs' : IsHolomorphicSection 𝒰 (tensorBundle L (coboundaryBundle u)) s := hs
  change IsHolomorphicSection 𝒰 L (fun i => unitHoloMul (cochain0Unit u i) (s i))
  intro i j
  dsimp only
  let a : UnitHolo (X := X) (𝒰.U i ⊓ 𝒰.U j) := L.transition i j
  let vi : UnitHolo (X := X) (𝒰.U i ⊓ 𝒰.U j) :=
    unitHoloRes (X := X) (inf_le_left : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U i) (-(cochain0Unit u i))
  let vj : UnitHolo (X := X) (𝒰.U i ⊓ 𝒰.U j) :=
    unitHoloRes (X := X) (inf_le_right : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U j) (-(cochain0Unit u j))
  let y : Holo (X := X) (𝒰.U i ⊓ 𝒰.U j) :=
    holoRes (X := X) (inf_le_right : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U j) (s j)
  have htrans : (tensorBundle L (coboundaryBundle u)).transition i j =
      a + (vi - vj) := by
    rw [tensorBundle_transition, coboundaryBundle_transition]
    dsimp [a, vi, vj]
    rw [map_neg, map_neg]
    abel
  have hui : unitHoloRes (X := X)
      (inf_le_left : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U i) (cochain0Unit u i) = -vi := by
    dsimp [vi]
    rw [map_neg, neg_neg]
  have huj : unitHoloRes (X := X)
      (inf_le_right : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U j) (cochain0Unit u j) = -vj := by
    dsimp [vj]
    rw [map_neg, neg_neg]
  have hleft : holoRes (X := X) (inf_le_left : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U i)
      (unitHoloMul (cochain0Unit u i) (s i)) = unitHoloMul (-vi)
        (holoRes (X := X) (inf_le_left : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U i) (s i)) := by
    rw [(unitHoloMul_res (X := X)
      (inf_le_left : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U i) (cochain0Unit u i) (s i)).symm, hui]
  have hright : holoRes (X := X) (inf_le_right : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U j)
      (unitHoloMul (cochain0Unit u j) (s j)) = unitHoloMul (-vj)
        (holoRes (X := X) (inf_le_right : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U j) (s j)) := by
    rw [(unitHoloMul_res (X := X)
      (inf_le_right : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U j) (cochain0Unit u j) (s j)).symm, huj]
  have hsij : holoRes (X := X) (inf_le_left : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U i) (s i) =
      unitHoloMul (a + (vi - vj)) y := by
    have h := hs' i j
    rw [htrans] at h
    exact h
  rw [hleft, hright, hsij]
  calc
    unitHoloMul (-vi) (unitHoloMul (a + (vi - vj)) y)
        = unitHoloMul (-vi) (unitHoloMul a
            (unitHoloMul (vi - vj) y)) := by
            rw [unitHoloMul_add_left]
    _ = unitHoloMul (-vi) (unitHoloMul a
          (unitHoloMul vi (unitHoloMul (-vj) y))) := by
            rw [sub_eq_add_neg, unitHoloMul_add_left]
    _ = unitHoloMul a (unitHoloMul (-vj) y) := by
            rw [show unitHoloMul a (unitHoloMul vi (unitHoloMul (-vj) y)) =
                unitHoloMul vi (unitHoloMul a (unitHoloMul (-vj) y)) from
              unitHoloMul_comm_left a vi (unitHoloMul (-vj) y)]
            rw [unitHoloMul_neg_cancel_left]

/-- Twisting a bundle by a coboundary does not change its space of holomorphic
sections: the linear equivalence `s i ↦ u i⁻¹ * s i` identifies
`H⁰(X, L)` with `H⁰(X, L ⊗ (u))`. -/
noncomputable def sectionSpaceCoboundaryEquiv {𝒰 : FiniteCover X}
    (L : HolomorphicLineBundle X 𝒰)
    (u : Cochain0 (unitHolomorphicSheaf (X := X)) 𝒰) :
    SectionSpace 𝒰 L ≃ₗ[ℂ]
      SectionSpace 𝒰 (tensorBundle L (coboundaryBundle u)) where
  toFun s := ⟨coboundarySectionHom u s.1, coboundarySectionHom_mem L u s.2⟩
  invFun s := ⟨coboundarySectionInvHom u s.1, coboundarySectionInvHom_mem L u s.2⟩
  map_add' s t := by
    apply Subtype.ext
    exact (coboundarySectionHom u).map_add s.1 t.1
  map_smul' c s := by
    apply Subtype.ext
    exact (coboundarySectionHom u).map_smul c s.1
  left_inv s := by
    apply Subtype.ext
    funext i
    exact unitHoloMul_cancel_right (cochain0Unit u i) (s.1 i)
  right_inv s := by
    apply Subtype.ext
    funext i
    exact unitHoloMul_neg_cancel_left (cochain0Unit u i) (s.1 i)

/-- Twisting by a coboundary preserves the dimension of the section space. -/
theorem finrank_sectionSpace_eq_of_coboundary {𝒰 : FiniteCover X}
    (L : HolomorphicLineBundle X 𝒰)
    (u : Cochain0 (unitHolomorphicSheaf (X := X)) 𝒰) :
    Module.finrank ℂ (SectionSpace 𝒰 L) =
      Module.finrank ℂ (SectionSpace 𝒰 (tensorBundle L (coboundaryBundle u))) :=
  (sectionSpaceCoboundaryEquiv L u).finrank_eq

/-- Two line bundles with the same transition functions are equal: the cocycle field
is a proposition, so it is determined by proof irrelevance. -/
lemma HolomorphicLineBundle.ext {𝒰 : FiniteCover X}
    {L₁ L₂ : HolomorphicLineBundle X 𝒰} (h : L₁.g = L₂.g) : L₁ = L₂ := by
  cases L₁
  cases L₂
  dsimp at h
  subst h
  congr 1

/-- The Čech cohomology class of a line bundle in `LineBundleClass X 𝒰`. -/
noncomputable def HolomorphicLineBundle.toClass {𝒰 : FiniteCover X}
    (L : HolomorphicLineBundle X 𝒰) : LineBundleClass X 𝒰 :=
  QuotientAddGroup.mk (⟨L.g, L.cocycle⟩ : (cechDelta1 (unitHolomorphicSheaf (X := X)) 𝒰).ker)

/-- If two line bundles have the same class in `H¹(X, O_X^*)` on the fixed cover, their
transition cochains differ by a Čech coboundary `cechDelta0 u`. This extracts a
coboundary witness from equality in the quotient defining `LineBundleClass`. -/
lemma exists_coboundary_of_toClass_eq {𝒰 : FiniteCover X}
    {L₁ L₂ : HolomorphicLineBundle X 𝒰} (h : L₁.toClass = L₂.toClass) :
    ∃ u : Cochain0 (unitHolomorphicSheaf (X := X)) 𝒰,
      L₂.g = L₁.g + cechDelta0 (unitHolomorphicSheaf (X := X)) 𝒰 u := by
  unfold HolomorphicLineBundle.toClass at h
  have hmem := (QuotientAddGroup.eq_iff_sub_mem).mp h
  change L₁.g - L₂.g ∈
      (cechDelta0 (unitHolomorphicSheaf (X := X)) 𝒰).range at hmem
  obtain ⟨u, hu⟩ := (AddMonoidHom.mem_range).mp hmem
  refine ⟨-u, ?_⟩
  rw [map_neg, hu]
  abel

/-- The dimension of `H⁰(X, L)` depends only on the Čech cohomology class of `L` in
`LineBundleClass X 𝒰`. -/
theorem finrank_sectionSpace_eq_of_class_eq {𝒰 : FiniteCover X}
    (L₁ L₂ : HolomorphicLineBundle X 𝒰)
    (h : L₁.toClass = L₂.toClass) :
    Module.finrank ℂ (SectionSpace 𝒰 L₁) =
      Module.finrank ℂ (SectionSpace 𝒰 L₂) := by
  obtain ⟨u, hu⟩ := exists_coboundary_of_toClass_eq h
  have hL : tensorBundle L₁ (coboundaryBundle u) = L₂ := by
    apply HolomorphicLineBundle.ext
    change L₁.g + cechDelta0 (unitHolomorphicSheaf (X := X)) 𝒰 u = L₂.g
    exact hu.symm
  rw [← hL]
  exact finrank_sectionSpace_eq_of_coboundary L₁ u


/-! ## Divisors on the place space `Place ℂ F` -/

section PlaceDivisor

open AlgebraicCurve

variable {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]

/-- A function whose chart reading is analytic at the centre is complex differentiable
there. This is the chart criterion for `MDifferentiableAt` used to build holomorphic
functions on `Place ℂ F` from their analytic chart readings. -/
private lemma mdifferentiableAt_of_analyticAt_chart {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] (gt : M → ℂ) (x : M)
    (han : AnalyticAt ℂ (fun z => gt ((extChartAt 𝓘(ℂ, ℂ) x).symm z))
      (extChartAt 𝓘(ℂ, ℂ) x x)) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) gt x := by
  rw [mdifferentiableAt_iff]
  constructor
  · have hc : ContinuousAt
        ((fun z => gt ((extChartAt 𝓘(ℂ, ℂ) x).symm z)) ∘ extChartAt 𝓘(ℂ, ℂ) x) x :=
      han.continuousAt.comp (continuousAt_extChartAt x)
    refine hc.congr ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℂ, ℂ)) x] with y hy
    simp only [Function.comp_apply]
    rw [(extChartAt 𝓘(ℂ, ℂ) x).left_inv hy]
  · have hw : writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) x gt =
        fun z => gt ((extChartAt 𝓘(ℂ, ℂ) x).symm z) := by
      ext z
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        Function.comp_apply, id_eq]
    rw [hw]
    exact han.differentiableAt.differentiableWithinAt

/-- The evaluation function `y ↦ y.evalAt f` is complex differentiable at `q` whenever
`f` is integral at `q` (`0 ≤ q.ord f`). -/
private lemma mdifferentiableAt_evalAt (q : Place ℂ F) {f : F} (hf : 0 ≤ q.ord f) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y : Place ℂ F => y.evalAt f) q := by
  by_cases hf0 : f = 0
  · subst hf0
    have hzero : (fun y : Place ℂ F => y.evalAt (0 : F)) = fun _ => (0 : ℂ) := by
      funext y
      exact y.evalAt_zero
    rw [hzero]
    exact mdifferentiableAt_const
  · have hmem : f ∈ q.toValuationSubring := q.mem_of_ord_nonneg hf0 hf
    have han :=
      AlgebraicCurve.Place.analyticAt_evalAt_extChartAt_symm_of_mem F (chartsRead F) q hmem
    exact mdifferentiableAt_of_analyticAt_chart (fun y : Place ℂ F => y.evalAt f) q han

/-- A nonzero function whose order is nonnegative on an open set of places gives a
holomorphic function on that open set, by evaluation at places. -/
noncomputable def holoOfRegular (U : Opens (Place ℂ F)) (f : F)
    (hf : ∀ q : Place ℂ F, q ∈ U → 0 ≤ q.ord f) :
    Holo (X := Place ℂ F) U :=
  ⟨fun q => q.1.evalAt f, by
    intro q
    have hmd := mdifferentiableAt_evalAt q.1 (hf q.1 q.2)
    have hsub := mdifferentiable_subtype_val (X := Place ℂ F) U q
    exact MDifferentiableAt.comp (f := (Subtype.val : U → Place ℂ F))
      (g := fun y : Place ℂ F => y.evalAt f) q hmd hsub⟩

@[simp]
lemma holoOfRegular_apply {U : Opens (Place ℂ F)} (f : F)
    (hf : ∀ q : Place ℂ F, q ∈ U → 0 ≤ q.ord f) (q : U) :
    (holoOfRegular U f hf : U → ℂ) q = q.1.evalAt f := rfl

/-- Turn a nowhere-vanishing holomorphic function into a `UnitHolo` section. -/
noncomputable def unitHoloOfNonzero {U : Opens (Place ℂ F)}
    (f : Holo (X := Place ℂ F) U) (hne : ∀ x : U, f.1 x ≠ 0) :
    UnitHolo (X := Place ℂ F) U :=
  Additive.ofMul ⟨fun x => Units.mk0 (f.1 x) (hne x), by
    change MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (fun x : U => ((Units.mk0 (f.1 x) (hne x) : ℂˣ) : ℂ))
    have h : (fun x : U => ((Units.mk0 (f.1 x) (hne x) : ℂˣ) : ℂ)) = f.1 := by
      funext x
      simp
    rw [h]
    exact f.2⟩

@[simp]
lemma unitHoloOfNonzero_toMul_apply {U : Opens (Place ℂ F)}
    (f : Holo (X := Place ℂ F) U) (hne : ∀ x : U, f.1 x ≠ 0) (x : U) :
    ((unitHoloOfNonzero f hne).toMul.1 x : ℂ) = f.1 x := by
  simp [unitHoloOfNonzero]

/-- Two unit-valued holomorphic functions are equal if their underlying complex-valued
functions agree pointwise. -/
lemma unitHolo_ext_apply {U : Opens (Place ℂ F)}
    {g h : UnitHolo (X := Place ℂ F) U}
    (H : ∀ x : U, (g.toMul.1 x : ℂ) = (h.toMul.1 x : ℂ)) : g = h := by
  apply Additive.ext
  apply Subtype.ext
  funext x
  apply Units.ext
  exact H x

/-- Evaluation at a place is multiplicative on elements of nonnegative order. -/
lemma evalAt_mul_of_ord_nonneg {q : Place ℂ F} {f g : F}
    (hf : 0 ≤ q.ord f) (hg : 0 ≤ q.ord g) :
    q.evalAt (f * g) = q.evalAt f * q.evalAt g := by
  by_cases hf0 : f = 0
  · subst hf0
    simp [Place.evalAt_zero]
  · by_cases hg0 : g = 0
    · subst hg0
      simp [Place.evalAt_zero]
    · exact q.evalAt_mul (Place.isRational_of_isCurveOver q)
        (q.mem_of_ord_nonneg hf0 hf) (q.mem_of_ord_nonneg hg0 hg)

/-- Evaluation at a place is additive on elements of nonnegative order. -/
lemma evalAt_add_of_ord_nonneg {q : Place ℂ F} {f g : F}
    (hf : 0 ≤ q.ord f) (hg : 0 ≤ q.ord g) :
    q.evalAt (f + g) = q.evalAt f + q.evalAt g := by
  by_cases hf0 : f = 0
  · subst hf0
    simp [Place.evalAt_zero]
  · by_cases hg0 : g = 0
    · subst hg0
      simp [Place.evalAt_zero]
    · exact q.evalAt_add (Place.isRational_of_isCurveOver q)
        (q.mem_of_ord_nonneg hf0 hf) (q.mem_of_ord_nonneg hg0 hg)

/-- Evaluation at a place is compatible with complex scalar multiplication on elements
of nonnegative order. -/
lemma evalAt_smul_of_ord_nonneg (q : Place ℂ F) (c : ℂ) {f : F}
    (hf : 0 ≤ q.ord f) :
    q.evalAt (c • f) = c * q.evalAt f := by
  rw [Algebra.smul_def]
  by_cases hf0 : f = 0
  · subst hf0
    simp [Place.evalAt_zero]
  · rw [q.evalAt_mul (Place.isRational_of_isCurveOver q) (q.algebraMap_mem' c)
      (q.mem_of_ord_nonneg hf0 hf), q.evalAt_algebraMap]

/-- Order of a quotient of nonzero functions. -/
lemma ord_div (q : Place ℂ F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    q.ord (f / g) = q.ord f - q.ord g := by
  rw [div_eq_mul_inv, q.ord_mul hf (inv_ne_zero hg), q.ord_inv]
  ring

/-- Local defining data for a divisor on a fixed cover of `Place ℂ F`.

The field `localFn i : F` is a nonzero meromorphic function with order `divisor q` at
every place `q ∈ 𝒰.U i`. Thus on each open set `U i` it is a local equation for the
divisor; on an overlap `U i ⊓ U j`, the quotient `localFn i / localFn j` is a
nowhere-zero holomorphic function, which is the transition function of the associated
line bundle. -/
structure DivisorBundleData (F : Type) [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]
    (𝒰 : FiniteCover (Place ℂ F)) where
  /-- The divisor carried by the local defining functions. -/
  divisor : Divisor ℂ F
  /-- Local defining functions `f_i : F`. -/
  localFn : ∀ _ : Fin 𝒰.n, F
  /-- Each local defining function is nonzero. -/
  localFn_ne_zero : ∀ i, localFn i ≠ 0
  /-- On `U i`, `localFn i` has order `divisor q` at every place `q`. -/
  order_localFn : ∀ i : Fin 𝒰.n, ∀ q : Place ℂ F, q ∈ 𝒰.U i →
    q.ord (localFn i) = divisor q

namespace DivisorBundleData

variable {𝒰 : FiniteCover (Place ℂ F)} (D : DivisorBundleData F 𝒰)

lemma ratio_ne_zero (i j : Fin 𝒰.n) :
    D.localFn i / D.localFn j ≠ 0 :=
  div_ne_zero (D.localFn_ne_zero i) (D.localFn_ne_zero j)

lemma ord_ratio_eq_zero (i j : Fin 𝒰.n) (q : Place ℂ F)
    (hq : q ∈ (𝒰.U i ⊓ 𝒰.U j : Opens (Place ℂ F))) :
    q.ord (D.localFn i / D.localFn j) = 0 := by
  rw [ord_div q (D.localFn_ne_zero i) (D.localFn_ne_zero j),
    D.order_localFn i q hq.1, D.order_localFn j q hq.2, sub_self]

/-- The holomorphic function `f_i / f_j` on an overlap `U i ⊓ U j`. -/
noncomputable def ratioHolo (i j : Fin 𝒰.n) :
    Holo (X := Place ℂ F) (𝒰.U i ⊓ 𝒰.U j) :=
  holoOfRegular (𝒰.U i ⊓ 𝒰.U j) (D.localFn i / D.localFn j)
    (fun q hq => (D.ord_ratio_eq_zero i j q hq).ge)

/-- The transition unit `g i j = f_i / f_j` on the overlap `U i ⊓ U j`. -/
noncomputable def transition (i j : Fin 𝒰.n) :
    UnitHolo (X := Place ℂ F) (𝒰.U i ⊓ 𝒰.U j) :=
  unitHoloOfNonzero (D.ratioHolo i j) (by
    intro x
    have hord : x.1.ord (D.localFn i / D.localFn j) = 0 :=
      D.ord_ratio_eq_zero i j x.1 x.2
    exact Place.evalAt_ne_zero x.1 (Place.isRational_of_isCurveOver x.1)
      (D.ratio_ne_zero i j) hord)

@[simp]
lemma transition_toMul_apply (i j : Fin 𝒰.n)
    (x : (𝒰.U i ⊓ 𝒰.U j : Opens (Place ℂ F))) :
    ((D.transition i j).toMul.1 x : ℂ) =
      x.1.evalAt (D.localFn i / D.localFn j) := by
  simp [transition, ratioHolo, unitHoloOfNonzero, holoOfRegular]

end DivisorBundleData

/-- The line bundle associated to a divisor with chosen local defining data: its
transition functions on `U i ⊓ U j` are `f_i / f_j`. The cocycle identity is the
field identity `(f_j/f_k) * (f_i/f_k)⁻¹ * (f_i/f_j) = 1`, evaluated at places. -/
noncomputable def bundleOfDivisor (𝒰 : FiniteCover (Place ℂ F))
    (D : DivisorBundleData F 𝒰) : HolomorphicLineBundle (Place ℂ F) 𝒰 where
  g := fun i j => D.transition i j
  cocycle := by
    funext i j k
    let R : Opens (Place ℂ F) := (𝒰.U i ⊓ 𝒰.U j) ⊓ 𝒰.U k
    let A : R ≤ 𝒰.U j ⊓ 𝒰.U k := le_inf (inf_le_left.trans inf_le_right) inf_le_right
    let B : R ≤ 𝒰.U i ⊓ 𝒰.U k := le_inf (inf_le_left.trans inf_le_left) inf_le_right
    let C : R ≤ 𝒰.U i ⊓ 𝒰.U j := inf_le_left
    change unitHoloRes (X := Place ℂ F) A (D.transition j k) -
      unitHoloRes (X := Place ℂ F) B (D.transition i k) +
      unitHoloRes (X := Place ℂ F) C (D.transition i j) = 0
    apply unitHolo_ext_apply
    intro x
    let q : Place ℂ F := x.1
    have hx : q ∈ R := x.2
    have hq_ij : q ∈ (𝒰.U i ⊓ 𝒰.U j : Opens (Place ℂ F)) := hx.1
    have hq_jk : q ∈ (𝒰.U j ⊓ 𝒰.U k : Opens (Place ℂ F)) := ⟨hx.1.2, hx.2⟩
    have hq_ik : q ∈ (𝒰.U i ⊓ 𝒰.U k : Opens (Place ℂ F)) := ⟨hx.1.1, hx.2⟩
    let r_jk : F := D.localFn j / D.localFn k
    let r_ik : F := D.localFn i / D.localFn k
    let r_ij : F := D.localFn i / D.localFn j
    have h_jk : q.ord r_jk = 0 := D.ord_ratio_eq_zero j k q hq_jk
    have h_ik : q.ord r_ik = 0 := D.ord_ratio_eq_zero i k q hq_ik
    have h_ij : q.ord r_ij = 0 := D.ord_ratio_eq_zero i j q hq_ij
    have hn_jk : r_jk ≠ 0 := D.ratio_ne_zero j k
    have hn_ik : r_ik ≠ 0 := D.ratio_ne_zero i k
    have hn_ij : r_ij ≠ 0 := D.ratio_ne_zero i j
    have hprod : r_jk * r_ik⁻¹ * r_ij = 1 := by
      dsimp [r_jk, r_ik, r_ij]
      field_simp [D.localFn_ne_zero i, D.localFn_ne_zero j, D.localFn_ne_zero k]
    have hval : q.evalAt (r_jk * r_ik⁻¹ * r_ij) =
        q.evalAt r_jk * (q.evalAt r_ik)⁻¹ * q.evalAt r_ij := by
      have h_inv_ord : q.ord r_ik⁻¹ = 0 := by rw [q.ord_inv, h_ik, neg_zero]
      have h1 : q.evalAt (r_jk * r_ik⁻¹) =
          q.evalAt r_jk * q.evalAt r_ik⁻¹ :=
        evalAt_mul_of_ord_nonneg h_jk.ge h_inv_ord.ge
      have h2 : q.evalAt r_ik⁻¹ = (q.evalAt r_ik)⁻¹ :=
        q.evalAt_inv (Place.isRational_of_isCurveOver q) hn_ik h_ik
      have h12_ord : q.ord (r_jk * r_ik⁻¹) = 0 := by
        rw [q.ord_mul hn_jk (inv_ne_zero hn_ik), h_jk, h_inv_ord, add_zero]
      have h3 : q.evalAt (r_jk * r_ik⁻¹ * r_ij) =
          q.evalAt (r_jk * r_ik⁻¹) * q.evalAt r_ij :=
        evalAt_mul_of_ord_nonneg h12_ord.ge h_ij.ge
      rw [h3, h1, h2]
    have htarget : q.evalAt r_jk * (q.evalAt r_ik)⁻¹ * q.evalAt r_ij = 1 := by
      rw [← hval, hprod]
      exact q.evalAt_one
    simpa [q, r_jk, r_ik, r_ij, D.transition_toMul_apply, div_eq_mul_inv] using htarget

@[simp]
lemma bundleOfDivisor_transition (𝒰 : FiniteCover (Place ℂ F))
    (D : DivisorBundleData F 𝒰) (i j : Fin 𝒰.n) :
    (bundleOfDivisor 𝒰 D).transition i j = D.transition i j := rfl

namespace DivisorBundleData

variable {𝒰 : FiniteCover (Place ℂ F)} (D : DivisorBundleData F 𝒰)

/-- The order of `f * localFn i` is nonnegative on `U i` for every `f` in the
Riemann–Roch space of the divisor. -/
lemma order_mul_localFn_nonneg {f : F} (hf : f ∈ riemannRochSpace D.divisor)
    (i : Fin 𝒰.n) {q : Place ℂ F} (hq : q ∈ 𝒰.U i) :
    0 ≤ q.ord (f * D.localFn i) := by
  by_cases hf0 : f = 0
  · subst hf0
    simp [Place.ord_zero]
  · have hle : -D.divisor q ≤ q.ord f :=
      ((mem_riemannRochSpace_iff).mp hf q).resolve_left hf0
    rw [q.ord_mul hf0 (D.localFn_ne_zero i), D.order_localFn i q hq]
    linarith

/-- The local component `f * f_i` of the section associated to `f ∈ L(D)`. -/
noncomputable def sectionComponent {f : F} (hf : f ∈ riemannRochSpace D.divisor)
    (i : Fin 𝒰.n) : Holo (X := Place ℂ F) (𝒰.U i) :=
  holoOfRegular (𝒰.U i) (f * D.localFn i)
    (fun q hq => D.order_mul_localFn_nonneg hf i (q := q) hq)

/-- On `U i ⊓ U j`, the components `f * f_i` and `f * f_j` satisfy the transition law
with `g i j = f_i / f_j`. -/
lemma sectionComponent_isSection {f : F} (hf : f ∈ riemannRochSpace D.divisor) :
    IsHolomorphicSection 𝒰 (bundleOfDivisor 𝒰 D)
      (fun i => D.sectionComponent hf i) := by
  intro i j
  ext x
  let q : Place ℂ F := x.1
  have hq : q ∈ (𝒰.U i ⊓ 𝒰.U j : Opens (Place ℂ F)) := x.2
  simp only [sectionComponent, holoRes, unitHoloMul,
    bundleOfDivisor_transition, D.transition_toMul_apply]
  have hord_r : 0 ≤ q.ord (D.localFn i / D.localFn j) :=
    (D.ord_ratio_eq_zero i j q hq).ge
  have hord_j : 0 ≤ q.ord (f * D.localFn j) :=
    D.order_mul_localFn_nonneg hf j hq.2
  calc
    q.evalAt (f * D.localFn i)
        = q.evalAt ((D.localFn i / D.localFn j) * (f * D.localFn j)) := by
            congr 1
            field_simp [D.localFn_ne_zero i, D.localFn_ne_zero j]
    _ = q.evalAt (D.localFn i / D.localFn j) * q.evalAt (f * D.localFn j) :=
            evalAt_mul_of_ord_nonneg hord_r hord_j

end DivisorBundleData

/-- The comparison map `L(D) → H⁰(X, O(D))` on the fixed cover, sending an algebraic
function `f ∈ L(D)` to the tuple of holomorphic local components `(f * f_i)_i`.

It is a ℂ-linear map. Its inverse/surjectivity requires gluing the local components
to a global meromorphic function on `Place ℂ F` and identifying global meromorphic
functions with the function field `F` (the GAGA step of the port); that gluing is not
packaged in `DivisorBundleData`, so this cut records the linear comparison map only. -/
noncomputable def riemannRochSpaceToSectionSpace
    (𝒰 : FiniteCover (Place ℂ F)) (D : DivisorBundleData F 𝒰) :
    riemannRochSpace D.divisor →ₗ[ℂ]
      SectionSpace 𝒰 (bundleOfDivisor 𝒰 D) where
  toFun f := ⟨fun i => D.sectionComponent f.2 i, D.sectionComponent_isSection f.2⟩
  map_add' f g := by
    apply Subtype.ext
    funext i
    ext x
    simp only [DivisorBundleData.sectionComponent, Pi.add_apply, Submodule.coe_add,
      holoOfRegular_apply]
    have hordf : 0 ≤ x.1.ord (f.1 * D.localFn i) :=
      D.order_mul_localFn_nonneg f.2 i x.2
    have hordg : 0 ≤ x.1.ord (g.1 * D.localFn i) :=
      D.order_mul_localFn_nonneg g.2 i x.2
    calc
      x.1.evalAt ((f.1 + g.1) * D.localFn i)
          = x.1.evalAt (f.1 * D.localFn i + g.1 * D.localFn i) := by
              congr 1
              ring
      _ = x.1.evalAt (f.1 * D.localFn i) + x.1.evalAt (g.1 * D.localFn i) :=
              evalAt_add_of_ord_nonneg hordf hordg
  map_smul' c f := by
    apply Subtype.ext
    funext i
    ext x
    simp only [DivisorBundleData.sectionComponent, Pi.smul_apply, Submodule.coe_smul,
      holoOfRegular_apply, smul_eq_mul]
    have hordf : 0 ≤ x.1.ord (f.1 * D.localFn i) :=
      D.order_mul_localFn_nonneg f.2 i x.2
    calc
      x.1.evalAt ((c • f.1) * D.localFn i)
          = x.1.evalAt (c • (f.1 * D.localFn i)) := by
              congr 1
              rw [Algebra.smul_def, Algebra.smul_def]
              ring
      _ = c * x.1.evalAt (f.1 * D.localFn i) :=
              evalAt_smul_of_ord_nonneg x.1 c hordf

@[simp]
lemma riemannRochSpaceToSectionSpace_apply
    (𝒰 : FiniteCover (Place ℂ F)) (D : DivisorBundleData F 𝒰)
    (f : riemannRochSpace D.divisor) (i : Fin 𝒰.n) (x : 𝒰.U i) :
    ((riemannRochSpaceToSectionSpace 𝒰 D f).1 i : 𝒰.U i → ℂ) x =
      x.1.evalAt (f.1 * D.localFn i) := rfl

/-- Conditional form of the comparison: if `riemannRochSpaceToSectionSpace` is bijective
(the missing gluing/GAGA step), then `L(D)` and `H⁰(X, O(D))` have the same dimension. -/
theorem finrank_riemannRochSpace_eq_sectionSpace_of_bijective
    (𝒰 : FiniteCover (Place ℂ F)) (D : DivisorBundleData F 𝒰)
    (h : Function.Bijective (riemannRochSpaceToSectionSpace 𝒰 D)) :
    Module.finrank ℂ (riemannRochSpace D.divisor) =
      Module.finrank ℂ (SectionSpace 𝒰 (bundleOfDivisor 𝒰 D)) :=
  (LinearEquiv.ofBijective (riemannRochSpaceToSectionSpace 𝒰 D) h).finrank_eq

end PlaceDivisor

end RiemannSurface.LineBundle

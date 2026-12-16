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

The module lives in the namespace `RiemannSurface.LineBundle`; the sheaf layer is
opened from `RiemannSurface.Sheaf`.
-/

import Reserve.RiemannSurface.Sheaves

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
@[simp]
lemma toMul_unitHoloRes {U V : Opens X} (h : V ≤ U) (s : UnitHolo (X := X) U) :
    (unitHoloRes (X := X) h s).toMul = unitHoloResMonoid (X := X) h s.toMul := rfl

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

end RiemannSurface.LineBundle

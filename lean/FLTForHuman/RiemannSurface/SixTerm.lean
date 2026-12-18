/-
# The six-term exact sequence for a short exact sequence of sheaves on a finite cover

This file implements the concrete, finite-cover six-term sequence of Čech cohomology
for a short exact sequence of sheaves of abelian groups on the fixed cover `𝒰`:

  `0 → H⁰(𝒰, ℱ') → H⁰(𝒰, ℱ) → H⁰(𝒰, ℱ'') → H¹(𝒰, ℱ') → H¹(𝒰, ℱ) → H¹(𝒰, ℱ'')`.

The hypotheses are those of `ShortExactOnCover`: injectivity and exactness hold on every
open set, while surjectivity is only required on the members `𝒰.U i` of the finite cover.
This is exactly what is needed to lift a `0`-cocycle of `ℱ''` to a `0`-cochain of `ℱ`;
no refinement of the cover or direct limit is necessary.

We then instantiate the construction for the canonical divisor sequence

  `0 → O_X(D) → O_X(D + P) → ℂ_P → 0`

on `Place ℂ F`, where `ℂ_P` is the skyscraper sheaf at `P`.  The global sections of the
three sheaves are respectively `L(D)`, `L(D + P)` and `ℂ`, giving the usual six-term
sequence for Riemann–Roch spaces.

The section sheaves `divisorSheaf D` are modelled by locally constant `F`-valued functions
with the pointwise divisor bound.  This is the sheaf-theoretic version of the presheaf
`{f : F // ∀ q ∈ U, f = 0 ∨ -D q ≤ q.ord f}`: on a connected open set (in particular on
the whole place space `Place ℂ F`) a locally constant function is constant, so sections
recover the concrete prescription of the blueprint, while arbitrary disconnected opens
satisfy the gluing axiom of `AbSheaf`.
-/

import FLTForHuman.RiemannSurface.Sheaves
import FLTForHuman.RiemannSurface.LineBundles
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.LocallyConstant.Basic

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open TopologicalSpace

namespace RiemannSurface.SixTerm

open RiemannSurface.Sheaf

variable {X : Type} [TopologicalSpace X]

/-! ## Morphisms of sheaves and their action on Čech cohomology -/

/-- A morphism of concrete sheaves of abelian groups.  Naturality is with respect to the
restriction maps of the two sheaves. -/
structure SheafHom (ℱ 𝒢 : AbSheaf X) where
  /-- The additive map on sections over each open set. -/
  app : ∀ U : Opens X, ℱ.sections U →+ 𝒢.sections U
  /-- The maps commute with restriction. -/
  naturality : ∀ {U V : Opens X} (h : V ≤ U) (s : ℱ.sections U),
    app V (ℱ.res h s) = 𝒢.res h (app U s)

variable {ℱ ℱ' ℱ'' 𝒢 : AbSheaf X}

/-- The induced map on degree-zero Čech cochains. -/
noncomputable def cochain0Map (φ : SheafHom ℱ 𝒢) (𝒰 : FiniteCover X) :
    Cochain0 ℱ 𝒰 →+ Cochain0 𝒢 𝒰 where
  toFun c i := φ.app (𝒰.U i) (c i)
  map_zero' := by funext i; simp
  map_add' a b := by funext i; simp

/-- The induced map on degree-one Čech cochains. -/
noncomputable def cochain1Map (φ : SheafHom ℱ 𝒢) (𝒰 : FiniteCover X) :
    Cochain1 ℱ 𝒰 →+ Cochain1 𝒢 𝒰 where
  toFun c i j := φ.app (𝒰.U i ⊓ 𝒰.U j) (c i j)
  map_zero' := by funext i j; simp
  map_add' a b := by funext i j; simp

/-- The cochains are natural with respect to `δ⁰`. -/
lemma cechDelta0_naturality (φ : SheafHom ℱ 𝒢) (𝒰 : FiniteCover X)
    (c : Cochain0 ℱ 𝒰) :
    cochain1Map φ 𝒰 (cechDelta0 ℱ 𝒰 c) =
      cechDelta0 𝒢 𝒰 (cochain0Map φ 𝒰 c) := by
  funext i j
  change φ.app (𝒰.U i ⊓ 𝒰.U j)
      (ℱ.res inf_le_right (c j) - ℱ.res inf_le_left (c i)) =
    𝒢.res inf_le_right (φ.app (𝒰.U j) (c j)) -
      𝒢.res inf_le_left (φ.app (𝒰.U i) (c i))
  rw [map_sub, φ.naturality inf_le_right (c j), φ.naturality inf_le_left (c i)]

/-- The cochains are natural with respect to `δ¹`. -/
lemma cechDelta1_naturality (φ : SheafHom ℱ 𝒢) (𝒰 : FiniteCover X)
    (c : Cochain1 ℱ 𝒰) :
    (fun i j k => φ.app ((𝒰.U i ⊓ 𝒰.U j) ⊓ 𝒰.U k)
        (cechDelta1 ℱ 𝒰 c i j k)) =
      cechDelta1 𝒢 𝒰 (cochain1Map φ 𝒰 c) := by
  funext i j k
  change φ.app ((𝒰.U i ⊓ 𝒰.U j) ⊓ 𝒰.U k)
      (ℱ.res (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (c j k)
        - ℱ.res (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (c i k)
        + ℱ.res inf_le_left (c i j)) =
    𝒢.res (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
        (φ.app (𝒰.U j ⊓ 𝒰.U k) (c j k))
      - 𝒢.res (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
        (φ.app (𝒰.U i ⊓ 𝒰.U k) (c i k))
      + 𝒢.res inf_le_left (φ.app (𝒰.U i ⊓ 𝒰.U j) (c i j))
  rw [map_add, map_sub,
    φ.naturality (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (c j k),
    φ.naturality (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (c i k),
    φ.naturality inf_le_left (c i j)]

/-- The coboundaries inside the Čech `1`-cocycles. -/
abbrev coboundarySubgroup (ℱ : AbSheaf X) (𝒰 : FiniteCover X) :
    AddSubgroup (cechDelta1 ℱ 𝒰).ker :=
  (cechDelta0 ℱ 𝒰).range.comap (cechDelta1 ℱ 𝒰).ker.subtype

/-- Membership in the coboundary subgroup, unwrapped to an explicit `0`-cochain. -/
lemma mem_coboundarySubgroup_iff (ℱ : AbSheaf X) (𝒰 : FiniteCover X)
    {z : (cechDelta1 ℱ 𝒰).ker} :
    z ∈ coboundarySubgroup ℱ 𝒰 ↔
      ∃ c : Cochain0 ℱ 𝒰, cechDelta0 ℱ 𝒰 c = z.1 := by
  change (cechDelta1 ℱ 𝒰).ker.subtype z ∈ (cechDelta0 ℱ 𝒰).range ↔ _
  rw [AddMonoidHom.mem_range]
  rfl

/-- The induced map on Čech `H⁰`. -/
noncomputable def cechH0Map (φ : SheafHom ℱ 𝒢) (𝒰 : FiniteCover X) :
    CechH0 ℱ 𝒰 →+ CechH0 𝒢 𝒰 where
  toFun h :=
    ⟨cochain0Map φ 𝒰 h.1, by
      rw [AddMonoidHom.mem_ker, ← cechDelta0_naturality φ 𝒰 h.1, h.2, map_zero]⟩
  map_zero' := by
    apply Subtype.ext
    funext i
    simp [cochain0Map]
  map_add' a b := by
    apply Subtype.ext
    funext i
    simp [cochain0Map]

/-- The induced map on the Čech `1`-cocycles. -/
noncomputable def cechCocycleMap (φ : SheafHom ℱ 𝒢) (𝒰 : FiniteCover X)
    (z : (cechDelta1 ℱ 𝒰).ker) : (cechDelta1 𝒢 𝒰).ker :=
  ⟨cochain1Map φ 𝒰 z.1, by
    change cechDelta1 𝒢 𝒰 (cochain1Map φ 𝒰 z.1) = 0
    rw [← cechDelta1_naturality φ 𝒰 z.1]
    have hz : cechDelta1 ℱ 𝒰 z.1 = 0 := z.2
    rw [hz]
    funext i j k
    simp⟩

/-- A cocycle morphism sends coboundaries to coboundaries. -/
lemma cechCocycleMap_mem_coboundary (φ : SheafHom ℱ 𝒢) (𝒰 : FiniteCover X)
    {z : (cechDelta1 ℱ 𝒰).ker}
    (hz : z ∈ coboundarySubgroup ℱ 𝒰) :
    cechCocycleMap φ 𝒰 z ∈ coboundarySubgroup 𝒢 𝒰 := by
  rw [mem_coboundarySubgroup_iff] at hz ⊢
  obtain ⟨c, hc⟩ := hz
  refine ⟨cochain0Map φ 𝒰 c, ?_⟩
  rw [← cechDelta0_naturality φ 𝒰 c, hc]
  rfl

/-- The induced map on Čech `1`-cocycles, packaged as an additive homomorphism. -/
noncomputable def cechCocycleMapHom (φ : SheafHom ℱ 𝒢) (𝒰 : FiniteCover X) :
    (cechDelta1 ℱ 𝒰).ker →+ (cechDelta1 𝒢 𝒰).ker where
  toFun := cechCocycleMap φ 𝒰
  map_zero' := by
    apply Subtype.ext
    funext i j
    simp [cechCocycleMap, cochain1Map]
  map_add' a b := by
    apply Subtype.ext
    funext i j
    simp [cechCocycleMap, cochain1Map]

/-- The cocycle map sends the coboundary subgroup into the target coboundary subgroup. -/
private lemma coboundarySubgroup_le_comap (φ : SheafHom ℱ 𝒢) (𝒰 : FiniteCover X) :
    coboundarySubgroup ℱ 𝒰 ≤
      (coboundarySubgroup 𝒢 𝒰).comap (cechCocycleMapHom φ 𝒰) := by
  intro z hz
  exact cechCocycleMap_mem_coboundary φ 𝒰 hz

/-- The induced map on Čech `H¹`, obtained by descending `cechCocycleMap` to the quotient
by coboundaries. -/
noncomputable def cechH1Map (φ : SheafHom ℱ 𝒢) (𝒰 : FiniteCover X) :
    CechH1 ℱ 𝒰 →+ CechH1 𝒢 𝒰 :=
  QuotientAddGroup.map (N := coboundarySubgroup ℱ 𝒰)
    (coboundarySubgroup 𝒢 𝒰) (cechCocycleMapHom φ 𝒰)
    (coboundarySubgroup_le_comap φ 𝒰)

@[simp]
lemma cechH1Map_mk (φ : SheafHom ℱ 𝒢) (𝒰 : FiniteCover X)
    (z : (cechDelta1 ℱ 𝒰).ker) :
    cechH1Map φ 𝒰 (QuotientAddGroup.mk z) =
      QuotientAddGroup.mk (cechCocycleMap φ 𝒰 z) := by
  unfold cechH1Map
  exact QuotientAddGroup.map_mk _ _ _ _ z

/-! ## Short exact sequences on a cover -/

/-- A short exact sequence of sheaves measured on the fixed finite cover `𝒰`:
injectivity and exactness at the middle term are required on every open set, while
surjectivity of `π` is required only on the cover members. -/
structure ShortExactOnCover (𝒰 : FiniteCover X)
    {ℱ' ℱ ℱ'' : AbSheaf X} (ι : SheafHom ℱ' ℱ) (π : SheafHom ℱ ℱ'') : Prop where
  /-- `ι` is injective on sections over every open set. -/
  mono : ∀ U : Opens X, Function.Injective (ι.app U)
  /-- The image of `ι` is the kernel of `π` on every open set. -/
  exact_mid : ∀ U : Opens X, (ι.app U).range = (π.app U).ker
  /-- `π` is surjective on sections over each chart of the cover. -/
  epi_cover : ∀ i : Fin 𝒰.n, Function.Surjective (π.app (𝒰.U i))

variable (𝒰 : FiniteCover X) (ι : SheafHom ℱ' ℱ) (π : SheafHom ℱ ℱ'')

/-- The image of `ι` is contained in the kernel of `π`. -/
lemma app_comp_eq_zero (hSes : ShortExactOnCover 𝒰 ι π) (U : Opens X)
    (s : ℱ'.sections U) : π.app U (ι.app U s) = 0 := by
  have hmem : ι.app U s ∈ (π.app U).ker := by
    rw [← hSes.exact_mid U]
    exact ⟨s, rfl⟩
  simpa using hmem

/-- A section in the kernel of `π` lies in the range of `ι`. -/
private lemma exists_preimage_of_mem_ker (hSes : ShortExactOnCover 𝒰 ι π)
    (U : Opens X) (s : ℱ.sections U) (hs : s ∈ (π.app U).ker) :
    ∃ s' : ℱ'.sections U, ι.app U s' = s := by
  have h : s ∈ (ι.app U).range := by
    rw [hSes.exact_mid U]
    exact hs
  simpa using h

/-- Choose a preimage under `ι` of a section known to lie in the kernel of `π`. -/
noncomputable def preimageOfKernel (hSes : ShortExactOnCover 𝒰 ι π)
    (U : Opens X) (s : ℱ.sections U) (hs : s ∈ (π.app U).ker) :
    ℱ'.sections U :=
  Classical.choose (exists_preimage_of_mem_ker 𝒰 ι π hSes U s hs)

/-- The chosen preimage maps back to the original section. -/
lemma preimageOfKernel_spec (hSes : ShortExactOnCover 𝒰 ι π)
    (U : Opens X) (s : ℱ.sections U) (hs : s ∈ (π.app U).ker) :
    ι.app U (preimageOfKernel 𝒰 ι π hSes U s hs) = s :=
  Classical.choose_spec (exists_preimage_of_mem_ker 𝒰 ι π hSes U s hs)

/-- A choice of lift of a `0`-cocycle of `ℱ''` to a `0`-cochain of `ℱ`, using
surjectivity of `π` on each cover member. -/
noncomputable def liftCochain (hSes : ShortExactOnCover 𝒰 ι π)
    (h : CechH0 ℱ'' 𝒰) : Cochain0 ℱ 𝒰 :=
  fun i => Classical.choose (hSes.epi_cover i (h.1 i))

/-- The chosen lift maps to the original cocycle. -/
lemma liftCochain_spec (hSes : ShortExactOnCover 𝒰 ι π)
    (h : CechH0 ℱ'' 𝒰) (i : Fin 𝒰.n) :
    π.app (𝒰.U i) (liftCochain 𝒰 ι π hSes h i) = h.1 i := by
  unfold liftCochain
  exact Classical.choose_spec (hSes.epi_cover i (h.1 i))

/-- The chosen lift as a `0`-cochain map. -/
lemma cochain0Map_liftCochain (hSes : ShortExactOnCover 𝒰 ι π)
    (h : CechH0 ℱ'' 𝒰) :
    cochain0Map π 𝒰 (liftCochain 𝒰 ι π hSes h) = h.1 := by
  funext i
  exact liftCochain_spec 𝒰 ι π hSes h i

/-- For a lift `c` of the cocycle `h`, the cochain `δ⁰ c` lands in the kernel of `π`. -/
private lemma delta_lift_mem_ker (_hSes : ShortExactOnCover 𝒰 ι π)
    {h : CechH0 ℱ'' 𝒰} {c : Cochain0 ℱ 𝒰}
    (hc : cochain0Map π 𝒰 c = h.1) (i j : Fin 𝒰.n) :
    cechDelta0 ℱ 𝒰 c i j ∈ (π.app (𝒰.U i ⊓ 𝒰.U j)).ker := by
  have hδ : cochain1Map π 𝒰 (cechDelta0 ℱ 𝒰 c) = 0 := by
    rw [cechDelta0_naturality π 𝒰 c, hc]
    exact h.2
  have h := congrFun (congrFun hδ i) j
  simpa [cochain1Map, cechDelta0, AddMonoidHom.mem_ker] using h

/-- The local preimage under `ι` of `δ⁰ c` on an overlap. -/
noncomputable def connectingCochainOfLift (hSes : ShortExactOnCover 𝒰 ι π)
    {h : CechH0 ℱ'' 𝒰} (c : Cochain0 ℱ 𝒰)
    (hc : cochain0Map π 𝒰 c = h.1) (i j : Fin 𝒰.n) :
    ℱ'.sections (𝒰.U i ⊓ 𝒰.U j) :=
  preimageOfKernel 𝒰 ι π hSes (𝒰.U i ⊓ 𝒰.U j) (cechDelta0 ℱ 𝒰 c i j)
    (delta_lift_mem_ker 𝒰 ι π hSes hc i j)

/-- The local preimage maps to `δ⁰ c`. -/
lemma connectingCochainOfLift_spec (hSes : ShortExactOnCover 𝒰 ι π)
    {h : CechH0 ℱ'' 𝒰} (c : Cochain0 ℱ 𝒰)
    (hc : cochain0Map π 𝒰 c = h.1) (i j : Fin 𝒰.n) :
    ι.app (𝒰.U i ⊓ 𝒰.U j) (connectingCochainOfLift 𝒰 ι π hSes c hc i j) =
      cechDelta0 ℱ 𝒰 c i j :=
  preimageOfKernel_spec 𝒰 ι π hSes _ _ _

/-- The local preimages form a `1`-cocycle. -/
lemma connectingCochainOfLift_cocycle (hSes : ShortExactOnCover 𝒰 ι π)
    {h : CechH0 ℱ'' 𝒰} (c : Cochain0 ℱ 𝒰)
    (hc : cochain0Map π 𝒰 c = h.1) :
    cechDelta1 ℱ' 𝒰 (connectingCochainOfLift 𝒰 ι π hSes c hc) = 0 := by
  funext i j k
  apply hSes.mono ((𝒰.U i ⊓ 𝒰.U j) ⊓ 𝒰.U k)
  have hnat := congrFun (congrFun
    (congrFun (cechDelta1_naturality ι 𝒰
      (connectingCochainOfLift 𝒰 ι π hSes c hc)) i) j) k
  rw [hnat]
  have hz : cochain1Map ι 𝒰 (connectingCochainOfLift 𝒰 ι π hSes c hc) =
      cechDelta0 ℱ 𝒰 c := by
    funext p q
    exact connectingCochainOfLift_spec 𝒰 ι π hSes c hc p q
  rw [hz]
  have hzero : cechDelta1 ℱ 𝒰 (cechDelta0 ℱ 𝒰 c) = 0 := by
    have hcomp := cechDelta1_comp_cechDelta0 ℱ 𝒰
    simpa using congrArg (fun f : Cochain0 ℱ 𝒰 →+ Cochain2 ℱ 𝒰 => f c) hcomp
  rw [hzero]
  simp

/-- The cocycle produced from a lift, as an element of `Z¹(𝒰, ℱ')`. -/
noncomputable def connectingCocycleOfLift (hSes : ShortExactOnCover 𝒰 ι π)
    {h : CechH0 ℱ'' 𝒰} (c : Cochain0 ℱ 𝒰)
    (hc : cochain0Map π 𝒰 c = h.1) : (cechDelta1 ℱ' 𝒰).ker :=
  ⟨connectingCochainOfLift 𝒰 ι π hSes c hc,
    connectingCochainOfLift_cocycle 𝒰 ι π hSes c hc⟩

/-- The cocycle produced from a lift satisfies `ι z = δ⁰ c`. -/
lemma connectingCocycleOfLift_spec (hSes : ShortExactOnCover 𝒰 ι π)
    {h : CechH0 ℱ'' 𝒰} (c : Cochain0 ℱ 𝒰)
    (hc : cochain0Map π 𝒰 c = h.1) (i j : Fin 𝒰.n) :
    ι.app (𝒰.U i ⊓ 𝒰.U j)
        ((connectingCocycleOfLift 𝒰 ι π hSes c hc).1 i j) =
      cechDelta0 ℱ 𝒰 c i j :=
  connectingCochainOfLift_spec 𝒰 ι π hSes c hc i j

/-- The class in `H¹(𝒰, ℱ')` associated with a lift. -/
noncomputable def connectingClassOfLift (hSes : ShortExactOnCover 𝒰 ι π)
    {h : CechH0 ℱ'' 𝒰} (c : Cochain0 ℱ 𝒰)
    (hc : cochain0Map π 𝒰 c = h.1) : CechH1 ℱ' 𝒰 :=
  QuotientAddGroup.mk (connectingCocycleOfLift 𝒰 ι π hSes c hc)

/-- Two lifts of the same cocycle determine the same class in `H¹(𝒰, ℱ')`. -/
lemma connectingClassOfLift_eq_of_lift (hSes : ShortExactOnCover 𝒰 ι π)
    {h : CechH0 ℱ'' 𝒰} {c c' : Cochain0 ℱ 𝒰}
    (hc : cochain0Map π 𝒰 c = h.1)
    (hc' : cochain0Map π 𝒰 c' = h.1) :
    connectingClassOfLift 𝒰 ι π hSes c hc =
      connectingClassOfLift 𝒰 ι π hSes c' hc' := by
  unfold connectingClassOfLift
  rw [QuotientAddGroup.eq_iff_sub_mem]
  rw [mem_coboundarySubgroup_iff]
  have hw : ∀ i, ∃ w : ℱ'.sections (𝒰.U i),
      ι.app (𝒰.U i) w = c i - c' i := by
    intro i
    have hker : c i - c' i ∈ (π.app (𝒰.U i)).ker := by
      rw [AddMonoidHom.mem_ker, map_sub]
      have hci := congrFun hc i
      have hc'i := congrFun hc' i
      change (cochain0Map π 𝒰 c) i - (cochain0Map π 𝒰 c') i = 0
      rw [hci, hc'i, sub_self]
    have hrange : c i - c' i ∈ (ι.app (𝒰.U i)).range := by
      rw [hSes.exact_mid (𝒰.U i)]
      exact hker
    exact hrange
  let w : Cochain0 ℱ' 𝒰 := fun i => Classical.choose (hw i)
  have hw_spec : cochain0Map ι 𝒰 w = c - c' := by
    funext i
    exact Classical.choose_spec (hw i)
  refine ⟨w, ?_⟩
  funext i j
  apply hSes.mono (𝒰.U i ⊓ 𝒰.U j)
  have hnat : ι.app (𝒰.U i ⊓ 𝒰.U j) (cechDelta0 ℱ' 𝒰 w i j) =
      cechDelta0 ℱ 𝒰 (cochain0Map ι 𝒰 w) i j :=
    congrFun (congrFun (cechDelta0_naturality ι 𝒰 w) i) j
  rw [hnat, hw_spec, map_sub]
  change cechDelta0 ℱ 𝒰 c i j - cechDelta0 ℱ 𝒰 c' i j =
    ι.app (𝒰.U i ⊓ 𝒰.U j)
      ((connectingCocycleOfLift 𝒰 ι π hSes c hc -
        connectingCocycleOfLift 𝒰 ι π hSes c' hc').1 i j)
  rw [← connectingCocycleOfLift_spec 𝒰 ι π hSes c hc i j,
    ← connectingCocycleOfLift_spec 𝒰 ι π hSes c' hc' i j]
  change ι.app (𝒰.U i ⊓ 𝒰.U j)
        ((connectingCocycleOfLift 𝒰 ι π hSes c hc).1 i j)
      - ι.app (𝒰.U i ⊓ 𝒰.U j)
        ((connectingCocycleOfLift 𝒰 ι π hSes c' hc').1 i j) =
    ι.app (𝒰.U i ⊓ 𝒰.U j)
      ((connectingCocycleOfLift 𝒰 ι π hSes c hc).1 i j -
        (connectingCocycleOfLift 𝒰 ι π hSes c' hc').1 i j)
  rw [map_sub]

/-- The class associated with lifts is additive. -/
lemma connectingClassOfLift_add (hSes : ShortExactOnCover 𝒰 ι π)
    {h k : CechH0 ℱ'' 𝒰} {c d : Cochain0 ℱ 𝒰}
    (hc : cochain0Map π 𝒰 c = h.1)
    (hd : cochain0Map π 𝒰 d = k.1)
    (hcd : cochain0Map π 𝒰 (c + d) = (h + k).1) :
    connectingClassOfLift 𝒰 ι π hSes (c + d) hcd =
      connectingClassOfLift 𝒰 ι π hSes c hc +
        connectingClassOfLift 𝒰 ι π hSes d hd := by
  have hz : connectingCocycleOfLift 𝒰 ι π hSes (c + d) hcd =
      connectingCocycleOfLift 𝒰 ι π hSes c hc +
        connectingCocycleOfLift 𝒰 ι π hSes d hd := by
    apply Subtype.ext
    funext i j
    apply hSes.mono (𝒰.U i ⊓ 𝒰.U j)
    rw [connectingCocycleOfLift_spec 𝒰 ι π hSes (c + d) hcd i j, map_add]
    change cechDelta0 ℱ 𝒰 c i j + cechDelta0 ℱ 𝒰 d i j =
      ι.app (𝒰.U i ⊓ 𝒰.U j)
        (((connectingCocycleOfLift 𝒰 ι π hSes c hc).1 i j) +
          ((connectingCocycleOfLift 𝒰 ι π hSes d hd).1 i j))
    rw [map_add, connectingCocycleOfLift_spec 𝒰 ι π hSes c hc i j,
      connectingCocycleOfLift_spec 𝒰 ι π hSes d hd i j]
  simp only [connectingClassOfLift]
  rw [hz]
  exact (QuotientAddGroup.mk' (coboundarySubgroup ℱ' 𝒰)).map_add _ _

/-- The class associated with the zero lift is zero. -/
lemma connectingClassOfLift_zero (hSes : ShortExactOnCover 𝒰 ι π)
    (hc : cochain0Map π 𝒰 (0 : Cochain0 ℱ 𝒰) =
      (0 : CechH0 ℱ'' 𝒰).1) :
    connectingClassOfLift 𝒰 ι π hSes (0 : Cochain0 ℱ 𝒰) hc = 0 := by
  have hz : connectingCocycleOfLift 𝒰 ι π hSes (0 : Cochain0 ℱ 𝒰) hc = 0 := by
    apply Subtype.ext
    funext i j
    apply hSes.mono (𝒰.U i ⊓ 𝒰.U j)
    rw [connectingCocycleOfLift_spec 𝒰 ι π hSes 0 hc i j]
    simp
  simp only [connectingClassOfLift, hz, QuotientAddGroup.mk_zero]

/-- The connecting homomorphism
`H⁰(𝒰, ℱ'') → H¹(𝒰, ℱ')`, defined by lifting a cocycle and taking `δ⁰` followed by
a local preimage under `ι`. -/
noncomputable def connectingHom (hSes : ShortExactOnCover 𝒰 ι π) :
    CechH0 ℱ'' 𝒰 →+ CechH1 ℱ' 𝒰 where
  toFun h := connectingClassOfLift 𝒰 ι π hSes (liftCochain 𝒰 ι π hSes h)
    (cochain0Map_liftCochain 𝒰 ι π hSes h)
  map_zero' := by
    have hc0 : cochain0Map π 𝒰 (0 : Cochain0 ℱ 𝒰) =
        (0 : CechH0 ℱ'' 𝒰).1 := by
      funext i
      simp [cochain0Map]
    change connectingClassOfLift 𝒰 ι π hSes (liftCochain 𝒰 ι π hSes 0) _ = 0
    rw [connectingClassOfLift_eq_of_lift 𝒰 ι π hSes
      (cochain0Map_liftCochain 𝒰 ι π hSes 0) hc0]
    exact connectingClassOfLift_zero 𝒰 ι π hSes hc0
  map_add' h k := by
    let c := liftCochain 𝒰 ι π hSes h
    let d := liftCochain 𝒰 ι π hSes k
    have hc : cochain0Map π 𝒰 c = h.1 :=
      cochain0Map_liftCochain 𝒰 ι π hSes h
    have hd : cochain0Map π 𝒰 d = k.1 :=
      cochain0Map_liftCochain 𝒰 ι π hSes k
    have hcd : cochain0Map π 𝒰 (c + d) = (h + k).1 := by
      rw [map_add, hc, hd]
      rfl
    change connectingClassOfLift 𝒰 ι π hSes (liftCochain 𝒰 ι π hSes (h + k)) _ = _
    rw [connectingClassOfLift_eq_of_lift 𝒰 ι π hSes
      (cochain0Map_liftCochain 𝒰 ι π hSes (h + k)) hcd]
    rw [connectingClassOfLift_add 𝒰 ι π hSes hc hd hcd]

/-! ## Exactness of the six-term sequence -/

/-- The first map `H⁰(𝒰, ℱ') → H⁰(𝒰, ℱ)` is injective. -/
theorem sixTerm_exact_H0_left (hSes : ShortExactOnCover 𝒰 ι π) :
    Function.Injective (cechH0Map ι 𝒰) := by
  intro x y hxy
  apply Subtype.ext
  funext i
  apply hSes.mono (𝒰.U i)
  have hval : (cechH0Map ι 𝒰 x).1 = (cechH0Map ι 𝒰 y).1 := by rw [hxy]
  have hfun := congrFun hval i
  simpa [cechH0Map, cochain0Map] using hfun

/-- Exactness at `H⁰(𝒰, ℱ)`: the kernel of `π` is the image of `ι`. -/
theorem sixTerm_exact_H0_mid (hSes : ShortExactOnCover 𝒰 ι π) :
    Function.Exact (cechH0Map ι 𝒰) (cechH0Map π 𝒰) := by
  intro y
  constructor
  · intro hy
    have hyi : ∀ i, π.app (𝒰.U i) (y.1 i) = 0 := by
      intro i
      have hval : (cechH0Map π 𝒰 y).1 = (0 : CechH0 ℱ'' 𝒰).1 := by rw [hy]
      have hfun := congrFun hval i
      simpa [cechH0Map, cochain0Map] using hfun
    have ha : ∀ i, ∃ a : ℱ'.sections (𝒰.U i), ι.app (𝒰.U i) a = y.1 i := by
      intro i
      have hmem : y.1 i ∈ (π.app (𝒰.U i)).ker := by
        rw [AddMonoidHom.mem_ker]
        exact hyi i
      have hrange : y.1 i ∈ (ι.app (𝒰.U i)).range := by
        rw [hSes.exact_mid (𝒰.U i)]
        exact hmem
      simpa using hrange
    let a : Cochain0 ℱ' 𝒰 := fun i => Classical.choose (ha i)
    have ha_spec : cochain0Map ι 𝒰 a = y.1 := by
      funext i
      exact Classical.choose_spec (ha i)
    have ha_cocycle : cechDelta0 ℱ' 𝒰 a = 0 := by
      funext i j
      apply hSes.mono (𝒰.U i ⊓ 𝒰.U j)
      have hnat : ι.app (𝒰.U i ⊓ 𝒰.U j) (cechDelta0 ℱ' 𝒰 a i j) =
          cechDelta0 ℱ 𝒰 (cochain0Map ι 𝒰 a) i j :=
        congrFun (congrFun (cechDelta0_naturality ι 𝒰 a) i) j
      rw [hnat, ha_spec]
      have hzero := congrFun (congrFun y.2 i) j
      simpa using hzero
    refine ⟨⟨a, ha_cocycle⟩, ?_⟩
    apply Subtype.ext
    funext i
    have hval := congrFun ha_spec i
    simpa [cechH0Map, cochain0Map] using hval
  · rintro ⟨x, rfl⟩
    apply Subtype.ext
    funext i
    simpa [cechH0Map, cochain0Map] using
      app_comp_eq_zero 𝒰 ι π hSes (𝒰.U i) (x.1 i)

/-- A cocycle in the image of `π` has zero connecting class. -/
private lemma connectingHom_of_mem_range (hSes : ShortExactOnCover 𝒰 ι π)
    (x : CechH0 ℱ 𝒰) :
    connectingHom 𝒰 ι π hSes (cechH0Map π 𝒰 x) = 0 := by
  let h : CechH0 ℱ'' 𝒰 := cechH0Map π 𝒰 x
  have hc : cochain0Map π 𝒰 x.1 = h.1 := rfl
  change connectingClassOfLift 𝒰 ι π hSes
    (liftCochain 𝒰 ι π hSes h) (cochain0Map_liftCochain 𝒰 ι π hSes h) = 0
  rw [connectingClassOfLift_eq_of_lift 𝒰 ι π hSes
    (cochain0Map_liftCochain 𝒰 ι π hSes h) hc]
  have hz : connectingCocycleOfLift 𝒰 ι π hSes x.1 hc = 0 := by
    apply Subtype.ext
    funext i j
    apply hSes.mono (𝒰.U i ⊓ 𝒰.U j)
    rw [connectingCocycleOfLift_spec 𝒰 ι π hSes x.1 hc i j]
    have hzero := congrFun (congrFun x.2 i) j
    simpa using hzero
  change QuotientAddGroup.mk
    (connectingCocycleOfLift 𝒰 ι π hSes x.1 hc) = 0
  rw [hz]
  rfl

/-- Exactness at `H⁰(𝒰, ℱ'')`: the kernel of the connecting map is the image of `π`. -/
theorem sixTerm_exact_H0_right (hSes : ShortExactOnCover 𝒰 ι π) :
    Function.Exact (cechH0Map π 𝒰) (connectingHom 𝒰 ι π hSes) := by
  intro y
  constructor
  · intro hy
    let c := liftCochain 𝒰 ι π hSes y
    have hc : cochain0Map π 𝒰 c = y.1 := cochain0Map_liftCochain 𝒰 ι π hSes y
    have hclass : connectingClassOfLift 𝒰 ι π hSes c hc = 0 := hy
    have hmem : connectingCocycleOfLift 𝒰 ι π hSes c hc ∈
        coboundarySubgroup ℱ' 𝒰 := by
      let z := connectingCocycleOfLift 𝒰 ι π hSes c hc
      have hclass' : QuotientAddGroup.mk (s := coboundarySubgroup ℱ' 𝒰) z =
          QuotientAddGroup.mk (s := coboundarySubgroup ℱ' 𝒰)
            (0 : (cechDelta1 ℱ' 𝒰).ker) := by
        rw [QuotientAddGroup.mk_zero]
        unfold connectingClassOfLift at hclass
        exact hclass
      have hsub := QuotientAddGroup.eq_iff_sub_mem.mp hclass'
      simpa using hsub
    obtain ⟨w, hw⟩ := (mem_coboundarySubgroup_iff ℱ' 𝒰).mp hmem
    let c' : Cochain0 ℱ 𝒰 := c - cochain0Map ι 𝒰 w
    have hcompHom : cochain0Map π 𝒰 (cochain0Map ι 𝒰 w) = 0 := by
      funext i
      exact app_comp_eq_zero 𝒰 ι π hSes (𝒰.U i) (w i)
    have hc' : cochain0Map π 𝒰 c' = y.1 := by
      calc
        cochain0Map π 𝒰 c' =
            cochain0Map π 𝒰 c - cochain0Map π 𝒰 (cochain0Map ι 𝒰 w) := by
          simp [c', map_sub]
        _ = y.1 - 0 := by rw [hc, hcompHom]
        _ = y.1 := by simp
    have hzspec : cochain1Map ι 𝒰
        (connectingCocycleOfLift 𝒰 ι π hSes c hc).1 = cechDelta0 ℱ 𝒰 c := by
      funext i j
      exact connectingCocycleOfLift_spec 𝒰 ι π hSes c hc i j
    have hc'_cocycle : cechDelta0 ℱ 𝒰 c' = 0 := by
      calc
        cechDelta0 ℱ 𝒰 c' =
            cechDelta0 ℱ 𝒰 c -
              cechDelta0 ℱ 𝒰 (cochain0Map ι 𝒰 w) := by
          simp [c', map_sub]
        _ = cechDelta0 ℱ 𝒰 c -
              cochain1Map ι 𝒰 (cechDelta0 ℱ' 𝒰 w) := by
          rw [cechDelta0_naturality ι 𝒰 w]
        _ = cechDelta0 ℱ 𝒰 c -
              cochain1Map ι 𝒰
                (connectingCocycleOfLift 𝒰 ι π hSes c hc).1 := by
          rw [hw]
        _ = 0 := by
          rw [hzspec, sub_self]
    refine ⟨⟨c', hc'_cocycle⟩, ?_⟩
    apply Subtype.ext
    funext i
    have hval := congrFun hc' i
    simpa [cechH0Map, cochain0Map] using hval
  · rintro ⟨x, rfl⟩
    exact connectingHom_of_mem_range 𝒰 ι π hSes x


/-- The class of a coboundary is zero. -/
private lemma mk_eq_zero_of_mem_coboundary (ℱ : AbSheaf X) (𝒰 : FiniteCover X)
    {z : (cechDelta1 ℱ 𝒰).ker} (hz : z ∈ coboundarySubgroup ℱ 𝒰) :
    (QuotientAddGroup.mk z : CechH1 ℱ 𝒰) = 0 := by
  have hz' : z - 0 ∈ coboundarySubgroup ℱ 𝒰 := by simpa using hz
  have h : (QuotientAddGroup.mk z : CechH1 ℱ 𝒰) =
      QuotientAddGroup.mk (0 : (cechDelta1 ℱ 𝒰).ker) :=
    QuotientAddGroup.eq_iff_sub_mem.mpr hz'
  rw [QuotientAddGroup.mk_zero] at h
  exact h

/-- A cocycle whose class vanishes is a coboundary. -/
private lemma mem_coboundary_of_mk_eq_zero (ℱ : AbSheaf X) (𝒰 : FiniteCover X)
    {z : (cechDelta1 ℱ 𝒰).ker}
    (hz : (QuotientAddGroup.mk z : CechH1 ℱ 𝒰) = 0) :
    z ∈ coboundarySubgroup ℱ 𝒰 := by
  have h : (QuotientAddGroup.mk z : CechH1 ℱ 𝒰) =
      QuotientAddGroup.mk (0 : (cechDelta1 ℱ 𝒰).ker) := by
    rw [QuotientAddGroup.mk_zero]
    exact hz
  have hsub := QuotientAddGroup.eq_iff_sub_mem.mp h
  simpa using hsub

/-- Exactness at `H¹(𝒰, ℱ')`: the kernel of `H¹(ι)` is the image of the connecting map. -/
theorem sixTerm_exact_H1_left (hSes : ShortExactOnCover 𝒰 ι π) :
    Function.Exact (connectingHom 𝒰 ι π hSes) (cechH1Map ι 𝒰) := by
  intro z
  constructor
  · intro hz
    induction z using QuotientAddGroup.induction_on with
    | H w =>
      rw [cechH1Map_mk] at hz
      have hmem : cechCocycleMap ι 𝒰 w ∈ coboundarySubgroup ℱ 𝒰 :=
        mem_coboundary_of_mk_eq_zero ℱ 𝒰 hz
      obtain ⟨c, hc⟩ := (mem_coboundarySubgroup_iff ℱ 𝒰).mp hmem
      let h'' : CechH0 ℱ'' 𝒰 :=
        ⟨cochain0Map π 𝒰 c, by
          rw [AddMonoidHom.mem_ker, ← cechDelta0_naturality π 𝒰 c, hc]
          funext i j
          exact app_comp_eq_zero 𝒰 ι π hSes (𝒰.U i ⊓ 𝒰.U j) (w.1 i j)⟩
      have hcπ : cochain0Map π 𝒰 c = h''.1 := rfl
      have hconn : connectingHom 𝒰 ι π hSes h'' =
          connectingClassOfLift 𝒰 ι π hSes c hcπ := by
        change connectingClassOfLift 𝒰 ι π hSes
          (liftCochain 𝒰 ι π hSes h'')
          (cochain0Map_liftCochain 𝒰 ι π hSes h'') = _
        rw [connectingClassOfLift_eq_of_lift 𝒰 ι π hSes
          (cochain0Map_liftCochain 𝒰 ι π hSes h'') hcπ]
      have hzc : connectingCocycleOfLift 𝒰 ι π hSes c hcπ = w := by
        apply Subtype.ext
        funext i j
        apply hSes.mono (𝒰.U i ⊓ 𝒰.U j)
        rw [connectingCocycleOfLift_spec 𝒰 ι π hSes c hcπ i j, hc]
        rfl
      refine ⟨h'', ?_⟩
      rw [hconn]
      unfold connectingClassOfLift
      rw [hzc]
  · rintro ⟨y, rfl⟩
    let c := liftCochain 𝒰 ι π hSes y
    have hc : cochain0Map π 𝒰 c = y.1 := cochain0Map_liftCochain 𝒰 ι π hSes y
    let zc := connectingCocycleOfLift 𝒰 ι π hSes c hc
    change cechH1Map ι 𝒰
      (QuotientAddGroup.mk (s := coboundarySubgroup ℱ' 𝒰) zc) = 0
    rw [cechH1Map_mk]
    have hmem : cechCocycleMap ι 𝒰 zc ∈ coboundarySubgroup ℱ 𝒰 := by
      rw [mem_coboundarySubgroup_iff]
      refine ⟨c, ?_⟩
      funext i j
      simpa [zc, cechCocycleMap, cochain1Map] using
        (connectingCocycleOfLift_spec 𝒰 ι π hSes c hc i j).symm
    exact mk_eq_zero_of_mem_coboundary ℱ 𝒰 hmem

/-- Exactness at `H¹(𝒰, ℱ)`: the kernel of `H¹(π)` is the image of `H¹(ι)`. -/
theorem sixTerm_exact_H1_mid (hSes : ShortExactOnCover 𝒰 ι π) :
    Function.Exact (cechH1Map ι 𝒰) (cechH1Map π 𝒰) := by
  intro z
  constructor
  · intro hz
    induction z using QuotientAddGroup.induction_on with
    | H ζ =>
      rw [cechH1Map_mk] at hz
      have hmem : cechCocycleMap π 𝒰 ζ ∈ coboundarySubgroup ℱ'' 𝒰 :=
        mem_coboundary_of_mk_eq_zero ℱ'' 𝒰 hz
      obtain ⟨w0, hw0⟩ := (mem_coboundarySubgroup_iff ℱ'' 𝒰).mp hmem
      have hw0' : cechDelta0 ℱ'' 𝒰 w0 = cochain1Map π 𝒰 ζ.1 := hw0
      let c : Cochain0 ℱ 𝒰 := fun i =>
        Classical.choose (hSes.epi_cover i (w0 i))
      have hc : cochain0Map π 𝒰 c = w0 := by
        funext i
        exact Classical.choose_spec (hSes.epi_cover i (w0 i))
      let ζ' : Cochain1 ℱ 𝒰 := ζ.1 - cechDelta0 ℱ 𝒰 c
      have hπζ' : cochain1Map π 𝒰 ζ' = 0 := by
        have hnat : cochain1Map π 𝒰 (cechDelta0 ℱ 𝒰 c) =
            cechDelta0 ℱ'' 𝒰 (cochain0Map π 𝒰 c) :=
          cechDelta0_naturality π 𝒰 c
        calc
          cochain1Map π 𝒰 ζ' =
              cochain1Map π 𝒰 ζ.1 -
                cochain1Map π 𝒰 (cechDelta0 ℱ 𝒰 c) := by
            simp [ζ', map_sub]
          _ = cechDelta0 ℱ'' 𝒰 w0 - cechDelta0 ℱ'' 𝒰 w0 := by
            rw [hnat, hc, ← hw0']
          _ = 0 := by simp
      have ha : ∀ i j, ∃ a : ℱ'.sections (𝒰.U i ⊓ 𝒰.U j),
          ι.app (𝒰.U i ⊓ 𝒰.U j) a = ζ' i j := by
        intro i j
        have hker : ζ' i j ∈ (π.app (𝒰.U i ⊓ 𝒰.U j)).ker := by
          rw [AddMonoidHom.mem_ker]
          exact congrFun (congrFun hπζ' i) j
        have hrange : ζ' i j ∈ (ι.app (𝒰.U i ⊓ 𝒰.U j)).range := by
          rw [hSes.exact_mid (𝒰.U i ⊓ 𝒰.U j)]
          exact hker
        simpa using hrange
      let a : Cochain1 ℱ' 𝒰 := fun i j => Classical.choose (ha i j)
      have ha_spec : cochain1Map ι 𝒰 a = ζ' := by
        funext i j
        exact Classical.choose_spec (ha i j)
      have hδ0c : cechDelta1 ℱ 𝒰 (cechDelta0 ℱ 𝒰 c) = 0 := by
        have hcomp := cechDelta1_comp_cechDelta0 ℱ 𝒰
        simpa using congrArg (fun f : Cochain0 ℱ 𝒰 →+ Cochain2 ℱ 𝒰 => f c) hcomp
      have hζ'cocycle : cechDelta1 ℱ 𝒰 ζ' = 0 := by
        change cechDelta1 ℱ 𝒰 (ζ.1 - cechDelta0 ℱ 𝒰 c) = 0
        rw [map_sub, show cechDelta1 ℱ 𝒰 ζ.1 = 0 from ζ.2, hδ0c, sub_self]
      have ha_cocycle : cechDelta1 ℱ' 𝒰 a = 0 := by
        funext i j k
        apply hSes.mono ((𝒰.U i ⊓ 𝒰.U j) ⊓ 𝒰.U k)
        have hnat := congrFun (congrFun
          (congrFun (cechDelta1_naturality ι 𝒰 a) i) j) k
        rw [hnat, ha_spec, hζ'cocycle]
        simp
      refine ⟨QuotientAddGroup.mk (s := coboundarySubgroup ℱ' 𝒰)
        ⟨a, ha_cocycle⟩, ?_⟩
      rw [cechH1Map_mk]
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      rw [mem_coboundarySubgroup_iff]
      refine ⟨-c, ?_⟩
      have hdiff : (cechCocycleMap ι 𝒰 ⟨a, ha_cocycle⟩ - ζ).1 =
          -(cechDelta0 ℱ 𝒰 c) := by
        funext i j
        change (cochain1Map ι 𝒰 a) i j - (ζ.1 i j) =
          -(cechDelta0 ℱ 𝒰 c) i j
        rw [show (cochain1Map ι 𝒰 a) i j = ζ' i j from
          congrFun (congrFun ha_spec i) j]
        simp [ζ']
      rw [map_neg, hdiff]
  · rintro ⟨w, rfl⟩
    induction w using QuotientAddGroup.induction_on with
    | H v =>
      rw [cechH1Map_mk, cechH1Map_mk]
      have hzero : cechCocycleMap π 𝒰 (cechCocycleMap ι 𝒰 v) = 0 := by
        apply Subtype.ext
        funext i j
        have h := app_comp_eq_zero 𝒰 ι π hSes (𝒰.U i ⊓ 𝒰.U j) (v.1 i j)
        simpa [cechCocycleMap, cochain1Map] using h
      rw [hzero]
      rfl

/-- The six-term exact sequence associated with a short exact sequence of sheaves on
the finite cover `𝒰`:

  `0 → H⁰(𝒰, ℱ') → H⁰(𝒰, ℱ) → H⁰(𝒰, ℱ'') → H¹(𝒰, ℱ') → H¹(𝒰, ℱ) → H¹(𝒰, ℱ'')`.

The first map is injective, and the sequence is exact at the other five displayed
interior terms. -/
theorem sixTermExactSeq (hSes : ShortExactOnCover 𝒰 ι π) :
    Function.Injective (cechH0Map ι 𝒰) ∧
    Function.Exact (cechH0Map ι 𝒰) (cechH0Map π 𝒰) ∧
    Function.Exact (cechH0Map π 𝒰) (connectingHom 𝒰 ι π hSes) ∧
    Function.Exact (connectingHom 𝒰 ι π hSes) (cechH1Map ι 𝒰) ∧
    Function.Exact (cechH1Map ι 𝒰) (cechH1Map π 𝒰) :=
  ⟨sixTerm_exact_H0_left 𝒰 ι π hSes,
    sixTerm_exact_H0_mid 𝒰 ι π hSes,
    sixTerm_exact_H0_right 𝒰 ι π hSes,
    sixTerm_exact_H1_left 𝒰 ι π hSes,
    sixTerm_exact_H1_mid 𝒰 ι π hSes⟩


/-! ## The divisor sheaf and the skyscraper sheaf on `Place ℂ F` -/

section PlaceDivisor

open AlgebraicCurve
open RiemannSurface.LineBundle

variable {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]

/-- The point divisor `P` with multiplicity one. -/
noncomputable def pointDivisor (P : Place ℂ F) : Divisor ℂ F := Finsupp.single P 1

@[simp]
lemma pointDivisor_self (P : Place ℂ F) : pointDivisor P P = 1 := by
  simp [pointDivisor]

lemma pointDivisor_apply_of_ne {P q : Place ℂ F} (h : q ≠ P) :
    pointDivisor P q = 0 := by
  simp [pointDivisor, Finsupp.single_eq_of_ne h]

/-- The local parameter `t_P` at a place `P`. -/
noncomputable abbrev localParam (P : Place ℂ F) : F := (surface F).t P

lemma localParam_ne_zero (P : Place ℂ F) : localParam P ≠ 0 :=
  (surface F).t_ne_zero P

lemma ord_localParam_self (P : Place ℂ F) : P.ord (localParam P) = 1 := by
  have h := (surface F).ord_t P 0 (Metric.mem_ball_self ((surface F).ρ_pos P))
  simpa [(surface F).γ_zero P] using h

/-- The pointwise divisor bound on a locally constant function. -/
def divisorBound (D : Divisor ℂ F) (U : Opens (Place ℂ F))
    (s : LocallyConstant U F) : Prop :=
  ∀ q : U, s q = 0 ∨ -D q.1 ≤ q.1.ord (s q)

/-- Sections of `O(D)` over an open set, as locally constant functions satisfying the
pointwise divisor bound. -/
noncomputable def divisorSubmodule (D : Divisor ℂ F) (U : Opens (Place ℂ F)) :
    Submodule ℂ (LocallyConstant U F) where
  carrier := { s | divisorBound D U s }
  zero_mem' := by
    intro q
    left
    rfl
  add_mem' := by
    intro f g hf hg q
    by_cases hfg : (f + g) q = 0
    · exact Or.inl hfg
    · right
      by_cases hf0 : f q = 0
      · have hgval : (f + g) q = g q := by
          change f q + g q = g q
          rw [hf0, zero_add]
        rcases hg q with h0 | hb
        · exfalso
          apply hfg
          rw [hgval, h0]
        · simpa [hgval] using hb
      · by_cases hg0 : g q = 0
        · have hfval : (f + g) q = f q := by
            change f q + g q = f q
            rw [hg0, add_zero]
          rcases hf q with h0 | hb
          · exact absurd h0 hf0
          · simpa [hfval] using hb
        · have hfb : -D q.1 ≤ q.1.ord (f q) := by
            rcases hf q with h0 | hb
            · exact absurd h0 hf0
            · exact hb
          have hgb : -D q.1 ≤ q.1.ord (g q) := by
            rcases hg q with h0 | hb
            · exact absurd h0 hg0
            · exact hb
          have hfg' : f q + g q ≠ 0 := by
            intro h0
            apply hfg
            show f q + g q = 0
            exact h0
          have hmin : min (q.1.ord (f q)) (q.1.ord (g q)) ≤
              q.1.ord (f q + g q) :=
            Place.min_ord_le_ord_add q.1 (f := f q) (g := g q) hfg'
          have hval : (f + g) q = f q + g q := rfl
          rw [hval]
          exact (le_min hfb hgb).trans hmin
  smul_mem' := by
    intro c f hf q
    by_cases hcf : (c • f) q = 0
    · exact Or.inl hcf
    · right
      have hc : c ≠ 0 := by
        intro hc0
        apply hcf
        simp [hc0]
      have hfq_ne : f q ≠ 0 := by
        intro h0
        apply hcf
        simp [h0]
      have hfb : -D q.1 ≤ q.1.ord (f q) := by
        rcases hf q with h0 | hb
        · exact absurd h0 hfq_ne
        · exact hb
      have hslu : (c • f) q = c • (f q) := rfl
      rw [hslu, Place.ord_smul_of_ne_zero q.1 hc (f q)]
      exact hfb

/-- The sections of `O(D)` over `U`. -/
abbrev divisorSections (D : Divisor ℂ F) (U : Opens (Place ℂ F)) : Type :=
  ↥(divisorSubmodule D U)

/-- Restriction of sections of `O(D)` along an inclusion of open sets. -/
noncomputable def divisorRes (D : Divisor ℂ F) {U V : Opens (Place ℂ F)} (h : V ≤ U) :
    divisorSections D U →+ divisorSections D V where
  toFun s :=
    ⟨LocallyConstant.comap
        ⟨Opens.inclusion h, continuous_inclusion (show (V : Set (Place ℂ F)) ⊆ (U : Set (Place ℂ F)) from h)⟩ s.1,
      by
        intro q
        exact s.2 (Opens.inclusion h q)⟩
  map_zero' := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro q
    rfl
  map_add' a b := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro q
    rfl

/-- Separation for the divisor sheaf. -/
private lemma divisorSections_locality (D : Divisor ℂ F) {U : Opens (Place ℂ F)}
    {ι : Type} (V : ι → Opens (Place ℂ F)) (hU : (⨆ i, V i) = U)
    (s t : divisorSections D U)
    (h : ∀ i, divisorRes D (hU ▸ le_iSup V i) s =
      divisorRes D (hU ▸ le_iSup V i) t) : s = t := by
  apply Subtype.ext
  apply LocallyConstant.ext
  intro q
  have hq : q.1 ∈ (⨆ i, V i) := by rw [hU]; exact q.2
  obtain ⟨i, hqi⟩ := Opens.mem_iSup.mp hq
  have hi := congrFun (congrArg
    (fun a : divisorSections D (V i) => (a.1 : V i → F)) (h i)) ⟨q.1, hqi⟩
  simpa [divisorRes, LocallyConstant.comap, Opens.inclusion] using hi

/-- A family of locally constant functions compatible on overlaps glues. -/
private lemma exists_locallyConstant_glue {α : Type*} [TopologicalSpace α]
    {Y : Type*} {U : Opens α} {ι : Type} (V : ι → Opens α)
    (hU : (⨆ i, V i) = U)
    (f : ∀ i, LocallyConstant (V i) Y)
    (hcompat : ∀ i j,
      LocallyConstant.comap
        ⟨Opens.inclusion (inf_le_left : V i ⊓ V j ≤ V i), continuous_inclusion _⟩ (f i) =
      LocallyConstant.comap
        ⟨Opens.inclusion (inf_le_right : V i ⊓ V j ≤ V j), continuous_inclusion _⟩ (f j)) :
    ∃ g : LocallyConstant U Y, ∀ i,
      LocallyConstant.comap
        ⟨Opens.inclusion (hU ▸ le_iSup V i : V i ≤ U), continuous_inclusion _⟩ g = f i := by
  classical
  have hcompat_apply : ∀ (i j : ι) {x : α} (hi : x ∈ V i) (hj : x ∈ V j),
      f i ⟨x, hi⟩ = f j ⟨x, hj⟩ := by
    intro i j x hi hj
    let y : ↥(V i ⊓ V j) := ⟨x, hi, hj⟩
    have h := congrFun (congrArg
      (fun g : LocallyConstant ↥(V i ⊓ V j) Y => (g : ↥(V i ⊓ V j) → Y)) (hcompat i j)) y
    simpa [LocallyConstant.comap, Opens.inclusion] using h
  have hcov : ∀ x : U, ∃ i, x.1 ∈ V i := by
    intro x
    have hx : x.1 ∈ (⨆ i, V i) := by rw [hU]; exact x.2
    exact Opens.mem_iSup.mp hx
  let idx : U → ι := fun x => Classical.choose (hcov x)
  have hmem : ∀ x : U, x.1 ∈ V (idx x) := fun x => Classical.choose_spec (hcov x)
  let gVal : U → Y := fun x => f (idx x) ⟨x.1, hmem x⟩
  have hgLC : IsLocallyConstant gVal := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x₀
    let i := idx x₀
    obtain ⟨A, hAopen, hxA, hAconst⟩ :=
      (f i).isLocallyConstant.exists_open ⟨x₀.1, hmem x₀⟩
    rw [isOpen_induced_iff] at hAopen
    obtain ⟨O, hOopen, hAO⟩ := hAopen
    have hxO : x₀.1 ∈ O := by
      have hmemA : (⟨x₀.1, hmem x₀⟩ : V i) ∈ A := hxA
      rwa [← hAO] at hmemA
    let W : Set U := {x : U | x.1 ∈ O ∧ x.1 ∈ V i}
    have hWopen : IsOpen W := by
      have h1 : IsOpen {x : U | x.1 ∈ O} := hOopen.preimage continuous_subtype_val
      have h2 : IsOpen {x : U | x.1 ∈ V i} :=
        (V i).isOpen.preimage continuous_subtype_val
      exact h1.inter h2
    have hxW : x₀ ∈ W := ⟨hxO, hmem x₀⟩
    refine ⟨W, hWopen, hxW, ?_⟩
    intro x hxW
    have hxV : x.1 ∈ V i := hxW.2
    have hxO' : x.1 ∈ O := hxW.1
    have hxA' : (⟨x.1, hxV⟩ : V i) ∈ A := by
      rw [← hAO]
      simpa using hxO'
    have hconst := hAconst ⟨x.1, hxV⟩ hxA'
    have hcomp := hcompat_apply (idx x) i (hmem x) hxV
    change gVal x = gVal x₀
    dsimp [gVal]
    exact hcomp.trans hconst
  refine ⟨⟨gVal, hgLC⟩, ?_⟩
  intro i
  apply LocallyConstant.ext
  intro y
  let yU : U := ⟨y.1, (hU ▸ le_iSup V i) y.2⟩
  change f (idx yU) ⟨y.1, hmem yU⟩ = f i y
  exact hcompat_apply (idx yU) i (hmem yU) y.2

/-- Gluing for the divisor sheaf. -/
private lemma divisorSections_gluing (D : Divisor ℂ F) {U : Opens (Place ℂ F)}
    {ι : Type} (V : ι → Opens (Place ℂ F)) (hU : (⨆ i, V i) = U)
    (s : ∀ i, divisorSections D (V i))
    (hcompat : ∀ i j,
      divisorRes D (inf_le_left : V i ⊓ V j ≤ V i) (s i) =
        divisorRes D (inf_le_right : V i ⊓ V j ≤ V j) (s j)) :
    ∃ t : divisorSections D U, ∀ i,
      divisorRes D (hU ▸ le_iSup V i) t = s i := by
  classical
  have hcompatLC : ∀ i j,
      LocallyConstant.comap
        ⟨Opens.inclusion (inf_le_left : V i ⊓ V j ≤ V i), continuous_inclusion _⟩ (s i).1 =
      LocallyConstant.comap
        ⟨Opens.inclusion (inf_le_right : V i ⊓ V j ≤ V j), continuous_inclusion _⟩ (s j).1 := by
    intro i j
    exact congrArg Subtype.val (hcompat i j)
  obtain ⟨g, hg⟩ := exists_locallyConstant_glue V hU (fun i => (s i).1) hcompatLC
  have hg_bound : divisorBound D U g := by
    intro q
    have hq : q.1 ∈ (⨆ i, V i) := by rw [hU]; exact q.2
    obtain ⟨i, hqi⟩ := Opens.mem_iSup.mp hq
    let qV : V i := ⟨q.1, hqi⟩
    have hgi := congrFun (congrArg
      (fun lc : LocallyConstant (V i) F => (lc : V i → F)) (hg i)) qV
    have hqeq : (Opens.inclusion (hU ▸ le_iSup V i) qV : U) = q := by
      apply Subtype.ext
      rfl
    have hgq : g q = (s i).1 qV := by
      rw [← hqeq]
      simpa [LocallyConstant.comap, Opens.inclusion] using hgi
    rw [hgq]
    exact (s i).2 qV
  refine ⟨⟨g, hg_bound⟩, ?_⟩
  intro i
  apply Subtype.ext
  exact hg i

/-- The sheaf `O_X(D)` on `Place ℂ F`: locally constant functions satisfying the
pointwise divisor bound.  On a connected open set (in particular on the whole place
space) a locally constant function is constant, so this is the concrete presheaf
`{f : F // ∀ q ∈ U, f = 0 ∨ -D q ≤ q.ord f}` from the blueprint. -/
noncomputable abbrev divisorSheaf (D : Divisor ℂ F) : AbSheaf (Place ℂ F) where
  sections U := divisorSections D U
  addCommGroup U := inferInstance
  res h := divisorRes D h
  res_id := by
    intro U s
    apply Subtype.ext
    apply LocallyConstant.ext
    intro q
    rfl
  res_comp := by
    intro U V W hWV hVU s
    apply Subtype.ext
    apply LocallyConstant.ext
    intro q
    rfl
  locality := divisorSections_locality D
  gluing := divisorSections_gluing D

/-- Every section over the whole connected place space is constant. -/
private lemma divisorSections_top_eq_const (D : Divisor ℂ F)
    (s : divisorSections D ⊤) (q : Place ℂ F) :
    s.1 ⟨q, trivial⟩ = s.1 ⟨Classical.arbitrary (Place ℂ F), trivial⟩ := by
  have hlc : IsLocallyConstant (fun q : Place ℂ F => s.1 ⟨q, trivial⟩) := by
    have hcont : Continuous (fun q : Place ℂ F => (⟨q, trivial⟩ : ↥(⊤ : Opens (Place ℂ F)))) := by
      exact Continuous.subtype_mk continuous_id (fun _ => trivial)
    exact s.1.isLocallyConstant.comp_continuous hcont
  exact hlc.apply_eq_of_preconnectedSpace q (Classical.arbitrary (Place ℂ F))

/-- The global sections of `divisorSheaf D` are the Riemann–Roch space `L(D)`. -/
noncomputable def divisorSectionsTopLinearEquiv (D : Divisor ℂ F) :
    divisorSections D ⊤ ≃ₗ[ℂ] riemannRochSpace D where
  toFun s :=
    ⟨s.1 ⟨Classical.arbitrary (Place ℂ F), trivial⟩, by
      rw [mem_riemannRochSpace_iff]
      intro q
      have hconst := divisorSections_top_eq_const D s q
      rcases s.2 ⟨q, trivial⟩ with h0 | hb
      · left
        exact hconst.symm.trans h0
      · right
        rwa [hconst] at hb⟩
  invFun f :=
    ⟨LocallyConstant.const (⊤ : Opens (Place ℂ F)) f.1, by
      intro q
      rcases mem_riemannRochSpace_iff.mp f.2 q.1 with h0 | hb
      · exact Or.inl h0
      · exact Or.inr hb⟩
  map_add' s t := by
    apply Subtype.ext
    rfl
  map_smul' c s := by
    apply Subtype.ext
    rfl
  left_inv s := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro q
    exact (divisorSections_top_eq_const D s q.1).symm
  right_inv f := by
    apply Subtype.ext
    rfl

/-- On a cover where `D` has local defining functions, global sections of `divisorSheaf`
are the holomorphic sections of the associated line bundle. -/
noncomputable def divisorSectionsTopEquivSectionSpace
    (𝒰 : FiniteCover (Place ℂ F)) (hD : DivisorBundleData F 𝒰) :
    divisorSections hD.divisor ⊤ ≃ₗ[ℂ] SectionSpace 𝒰 (bundleOfDivisor 𝒰 hD) :=
  (divisorSectionsTopLinearEquiv hD.divisor).trans
    (RiemannSurface.LineBundle.riemannRochSpaceEquivSectionSpace hD)


/-- The additive subgroup of `ℂ` defining the skyscraper sheaf at `P`: it is all of
`ℂ` when `P ∈ U` and `{0}` otherwise. -/
noncomputable def skyscraperSubgroup (P : Place ℂ F) (U : Opens (Place ℂ F)) :
    AddSubgroup ℂ where
  carrier := { x : ℂ | P ∉ U → x = 0 }
  zero_mem' := by
    intro _
    rfl
  add_mem' := by
    intro a b ha hb hnot
    rw [ha hnot, hb hnot, add_zero]
  neg_mem' := by
    intro a ha hnot
    rw [ha hnot, neg_zero]

/-- The sections of the skyscraper sheaf at `P` over `U`. -/
abbrev skyscraperSections (P : Place ℂ F) (U : Opens (Place ℂ F)) : Type :=
  ↥(skyscraperSubgroup P U)

/-- The complex scalar multiplication on the skyscraper sections. -/
noncomputable instance skyscraperSMul (P : Place ℂ F) (U : Opens (Place ℂ F)) :
    SMul ℂ (skyscraperSections P U) where
  smul c x := ⟨c * x.1, by
    intro hnot
    have hx := x.2 hnot
    simp [hx]⟩

/-- The complex vector space structure on the skyscraper sections. -/
noncomputable instance skyscraperModule (P : Place ℂ F) (U : Opens (Place ℂ F)) :
    Module ℂ (skyscraperSections P U) :=
  Function.Injective.module ℂ (skyscraperSubgroup P U).subtype
    (AddSubgroup.subtype_injective _) (by intro c x; rfl)

@[simp]
lemma skyscraperSMul_val (P : Place ℂ F) (U : Opens (Place ℂ F)) (c : ℂ)
    (x : skyscraperSections P U) :
    ((c • x : skyscraperSections P U) : ℂ) = c * x.1 := rfl

/-- The underlying function of the restriction map for the skyscraper sheaf. -/
noncomputable def skyscraperResFun (P : Place ℂ F) {U V : Opens (Place ℂ F)}
    (_h : V ≤ U) (s : skyscraperSections P U) : skyscraperSections P V := by
  classical
  by_cases hV : P ∈ V
  · exact ⟨s.1, fun hnot => (hnot hV).elim⟩
  · exact 0

/-- Restriction for the skyscraper sheaf. -/
noncomputable def skyscraperRes (P : Place ℂ F) {U V : Opens (Place ℂ F)} (h : V ≤ U) :
    skyscraperSections P U →+ skyscraperSections P V where
  toFun := skyscraperResFun P h
  map_zero' := by
    apply Subtype.ext
    classical
    unfold skyscraperResFun
    by_cases hV : P ∈ V <;> simp [hV]
  map_add' a b := by
    apply Subtype.ext
    classical
    unfold skyscraperResFun
    by_cases hV : P ∈ V <;> simp [hV]

/-- The restriction maps of the skyscraper sheaf are complex linear. -/
lemma skyscraperRes_smul (P : Place ℂ F) {U V : Opens (Place ℂ F)} (h : V ≤ U)
    (c : ℂ) (s : skyscraperSections P U) :
    skyscraperRes P h (c • s) = c • skyscraperRes P h s := by
  apply Subtype.ext
  classical
  change (skyscraperResFun P h (c • s)).1 = c * (skyscraperResFun P h s).1
  unfold skyscraperResFun
  by_cases hV : P ∈ V <;> simp [hV, skyscraperSMul_val]

/-- Separation for the skyscraper sheaf. -/
private lemma skyscraperSections_locality (P : Place ℂ F) {U : Opens (Place ℂ F)}
    {ι : Type} (V : ι → Opens (Place ℂ F)) (hU : (⨆ i, V i) = U)
    (s t : skyscraperSections P U)
    (h : ∀ i, skyscraperRes P (hU ▸ le_iSup V i) s =
      skyscraperRes P (hU ▸ le_iSup V i) t) : s = t := by
  apply Subtype.ext
  by_cases hP : P ∈ U
  · have hPmem : P ∈ (⨆ i, V i) := by rw [hU]; exact hP
    obtain ⟨i, hPi⟩ := Opens.mem_iSup.mp hPmem
    have hi := congrArg Subtype.val (h i)
    simpa [skyscraperRes, skyscraperResFun, hPi] using hi
  · have hs0 : s.1 = 0 := s.2 hP
    have ht0 : t.1 = 0 := t.2 hP
    rw [hs0, ht0]

/-- Gluing for the skyscraper sheaf. -/
private lemma skyscraperSections_gluing (P : Place ℂ F) {U : Opens (Place ℂ F)}
    {ι : Type} (V : ι → Opens (Place ℂ F)) (hU : (⨆ i, V i) = U)
    (s : ∀ i, skyscraperSections P (V i))
    (hcompat : ∀ i j,
      skyscraperRes P (inf_le_left : V i ⊓ V j ≤ V i) (s i) =
        skyscraperRes P (inf_le_right : V i ⊓ V j ≤ V j) (s j)) :
    ∃ t : skyscraperSections P U, ∀ i,
      skyscraperRes P (hU ▸ le_iSup V i) t = s i := by
  classical
  by_cases hP : P ∈ U
  · have hPmem : P ∈ (⨆ i, V i) := by rw [hU]; exact hP
    obtain ⟨i, hPi⟩ := Opens.mem_iSup.mp hPmem
    let t : skyscraperSections P U := ⟨(s i).1, fun hnot => (hnot hP).elim⟩
    refine ⟨t, ?_⟩
    intro j
    by_cases hj : P ∈ V j
    · apply Subtype.ext
      have hPij : P ∈ V i ⊓ V j := ⟨hPi, hj⟩
      have hcomp : (s i).1 = (s j).1 := by
        have h := congrArg Subtype.val (hcompat i j)
        simpa [skyscraperRes, skyscraperResFun, hPij] using h
      change (skyscraperResFun P (hU ▸ le_iSup V j) t).1 = (s j).1
      simp [skyscraperResFun, hj, t, hcomp]
    · apply Subtype.ext
      have hs0 : (s j).1 = 0 := (s j).2 hj
      change (skyscraperResFun P (hU ▸ le_iSup V j) t).1 = (s j).1
      simp [skyscraperResFun, hj, hs0]
  · refine ⟨0, ?_⟩
    intro j
    have hj : P ∉ V j := by
      intro hPj
      exact hP ((hU ▸ le_iSup V j) hPj)
    apply Subtype.ext
    have hs0 : (s j).1 = 0 := (s j).2 hj
    change (skyscraperResFun P (hU ▸ le_iSup V j) 0).1 = (s j).1
    simp [skyscraperResFun, hj, hs0]

/-- The skyscraper sheaf at a place `P`. -/
noncomputable abbrev skyscraperSheaf (P : Place ℂ F) : AbSheaf (Place ℂ F) where
  sections U := skyscraperSections P U
  addCommGroup U := inferInstance
  res h := skyscraperRes P h
  res_id := by
    intro U s
    apply Subtype.ext
    classical
    change (skyscraperResFun P (le_rfl : U ≤ U) s).1 = s.1
    unfold skyscraperResFun
    by_cases hP : P ∈ U
    · simp [hP]
    · have hs0 : s.1 = 0 := s.2 hP
      simp [hP, hs0]
  res_comp := by
    intro U V W hWV hVU s
    apply Subtype.ext
    classical
    change (skyscraperResFun P hWV (skyscraperResFun P hVU s)).1 =
      (skyscraperResFun P (hWV.trans hVU) s).1
    unfold skyscraperResFun
    by_cases hW : P ∈ W
    · have hV : P ∈ V := hWV hW
      simp [hW, hV]
    · simp [hW]
  locality := skyscraperSections_locality P
  gluing := skyscraperSections_gluing P

/-- The inclusion of sheaves `O_X(D) → O_X(D + P)`. -/
noncomputable def divisorInclHom (D : Divisor ℂ F) (P : Place ℂ F) :
    SheafHom (divisorSheaf D) (divisorSheaf (D + pointDivisor P)) where
  app U : divisorSections D U →+ divisorSections (D + pointDivisor P) U :=
    { toFun := fun s =>
        ⟨s.1, by
          intro q
          rcases s.2 q with h0 | hb
          · exact Or.inl h0
          · right
            have hnonneg : 0 ≤ pointDivisor P q.1 := by
              by_cases hq : q.1 = P
              · rw [hq, pointDivisor_self]
                norm_num
              · rw [pointDivisor_apply_of_ne hq]
            have hle : D q.1 ≤ (D + pointDivisor P) q.1 := by
              rw [Finsupp.add_apply]
              linarith
            have : -(D + pointDivisor P) q.1 ≤ -D q.1 := by linarith
            exact this.trans hb⟩
      map_zero' := by
        apply Subtype.ext
        rfl
      map_add' a b := by
        apply Subtype.ext
        rfl }
  naturality h s := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro q
    rfl

/-- For a section of `O_X(D + P)`, the product with the local parameter power has
nonnegative order at `P`. -/
private lemma ord_mul_localParam_pow_nonneg (D : Divisor ℂ F) (P : Place ℂ F)
    (U : Opens (Place ℂ F)) (s : divisorSections (D + pointDivisor P) U)
    (hP : P ∈ U) :
    0 ≤ P.ord (s.1 ⟨P, hP⟩ * localParam P ^ ((D + pointDivisor P) P)) := by
  by_cases h0 : s.1 ⟨P, hP⟩ = 0
  · simp [h0]
  · have hbound : -((D + pointDivisor P) P) ≤ P.ord (s.1 ⟨P, hP⟩) := by
      rcases s.2 ⟨P, hP⟩ with h | hb
      · exact absurd h h0
      · exact hb
    have ht : localParam P ≠ 0 := localParam_ne_zero P
    rw [P.ord_mul h0 (zpow_ne_zero _ ht), P.ord_zpow, ord_localParam_self P, mul_one]
    linarith

/-- The principal-part value of a section of `O_X(D + P)` at `P`. -/
private noncomputable def principalPartValue (D : Divisor ℂ F) (P : Place ℂ F)
    (U : Opens (Place ℂ F)) (s : divisorSections (D + pointDivisor P) U) :
    skyscraperSections P U := by
  classical
  by_cases hP : P ∈ U
  · exact ⟨P.evalAt (s.1 ⟨P, hP⟩ * localParam P ^ ((D + pointDivisor P) P)),
      fun hnot => (hnot hP).elim⟩
  · exact 0

private lemma principalPartValue_of_mem (D : Divisor ℂ F) (P : Place ℂ F)
    (U : Opens (Place ℂ F)) (s : divisorSections (D + pointDivisor P) U)
    (hP : P ∈ U) :
    (principalPartValue D P U s).1 =
      P.evalAt (s.1 ⟨P, hP⟩ * localParam P ^ ((D + pointDivisor P) P)) := by
  classical
  unfold principalPartValue
  rw [dite_eq_left hP]

private lemma principalPartValue_of_not_mem (D : Divisor ℂ F) (P : Place ℂ F)
    (U : Opens (Place ℂ F)) (s : divisorSections (D + pointDivisor P) U)
    (hP : P ∉ U) :
    principalPartValue D P U s = 0 := by
  classical
  unfold principalPartValue
  rw [dite_eq_right hP]

/-- The principal-part map `O_X(D + P) → ℂ_P`. -/
noncomputable def principalPartHom (D : Divisor ℂ F) (P : Place ℂ F) :
    SheafHom (divisorSheaf (D + pointDivisor P)) (skyscraperSheaf P) where
  app U : divisorSections (D + pointDivisor P) U →+ skyscraperSections P U :=
    { toFun := principalPartValue D P U
      map_zero' := by
        classical
        by_cases hP : P ∈ U
        · apply Subtype.ext
          rw [principalPartValue_of_mem D P U 0 hP]
          change P.evalAt ((0 : F) * localParam P ^ ((D + pointDivisor P) P)) = (0 : ℂ)
          rw [zero_mul, Place.evalAt_zero]
        · apply Subtype.ext
          rw [principalPartValue_of_not_mem D P U 0 hP]
      map_add' a b := by
        classical
        by_cases hP : P ∈ U
        · apply Subtype.ext
          rw [principalPartValue_of_mem D P U (a + b) hP]
          change P.evalAt
              ((a.1 ⟨P, hP⟩ + b.1 ⟨P, hP⟩) *
                localParam P ^ ((D + pointDivisor P) P)) =
            (principalPartValue D P U a).1 + (principalPartValue D P U b).1
          rw [principalPartValue_of_mem D P U a hP,
            principalPartValue_of_mem D P U b hP]
          rw [add_mul]
          exact RiemannSurface.LineBundle.evalAt_add_of_ord_nonneg
            (ord_mul_localParam_pow_nonneg D P U a hP)
            (ord_mul_localParam_pow_nonneg D P U b hP)
        · apply Subtype.ext
          rw [principalPartValue_of_not_mem D P U (a + b) hP,
            principalPartValue_of_not_mem D P U a hP,
            principalPartValue_of_not_mem D P U b hP]
          simp }
  naturality := by
    intro U V h s
    classical
    by_cases hV : P ∈ V
    · apply Subtype.ext
      have hU : P ∈ U := h hV
      -- unfold both restrictions
      change (principalPartValue D P V (divisorRes (D + pointDivisor P) h s)).1 =
        (skyscraperResFun P h (principalPartValue D P U s)).1
      rw [principalPartValue_of_mem D P V (divisorRes (D + pointDivisor P) h s) hV]
      unfold skyscraperResFun
      rw [dite_eq_left hV]
      rw [principalPartValue_of_mem D P U s hU]
      rfl
    · apply Subtype.ext
      change (principalPartValue D P V (divisorRes (D + pointDivisor P) h s)).1 =
        (skyscraperResFun P h (principalPartValue D P U s)).1
      rw [principalPartValue_of_not_mem D P V (divisorRes (D + pointDivisor P) h s) hV]
      unfold skyscraperResFun
      rw [dite_eq_right hV]


/-- Evaluation of a scalar multiple of a divisor-sheaf section. -/
lemma divisorSections_smul_apply (D : Divisor ℂ F) (U : Opens (Place ℂ F))
    (c : ℂ) (s : divisorSections D U) (q : U) :
    (c • s).1 q = c • (s.1 q) := rfl

/-- The principal-part map is complex linear. -/
lemma principalPartHom_smul (D : Divisor ℂ F) (P : Place ℂ F)
    (U : Opens (Place ℂ F)) (c : ℂ) (s : divisorSections (D + pointDivisor P) U) :
    (principalPartHom D P).app U (c • s) = c • ((principalPartHom D P).app U s) := by
  classical
  by_cases hP : P ∈ U
  · apply Subtype.ext
    change (principalPartValue D P U (c • s)).1 =
      c * (principalPartValue D P U s).1
    rw [principalPartValue_of_mem D P U (c • s) hP,
      principalPartValue_of_mem D P U s hP]
    have hsmul : (c • s).1 ⟨P, hP⟩ = algebraMap ℂ F c * s.1 ⟨P, hP⟩ := by
      rw [divisorSections_smul_apply, Algebra.smul_def]
    rw [hsmul, mul_assoc]
    have hint : s.1 ⟨P, hP⟩ * localParam P ^ ((D + pointDivisor P) P) ∈
        P.toValuationSubring := by
      by_cases h0 : s.1 ⟨P, hP⟩ * localParam P ^ ((D + pointDivisor P) P) = 0
      · rw [h0]
        exact P.toValuationSubring.zero_mem
      · exact P.mem_of_ord_nonneg h0 (ord_mul_localParam_pow_nonneg D P U s hP)
    rw [Place.evalAt_mul P (Place.isRational_of_isCurveOver P) (P.algebraMap_mem' c) hint,
      Place.evalAt_algebraMap]
  · apply Subtype.ext
    change (principalPartValue D P U (c • s)).1 =
      c * (principalPartValue D P U s).1
    rw [principalPartValue_of_not_mem D P U (c • s) hP,
      principalPartValue_of_not_mem D P U s hP]
    change (0 : ℂ) = c * 0
    simp

/-- A section of `O_X(D)` gives a product with the local parameter power of strictly
positive order at `P`, hence zero residue at `P`. -/
private lemma evalAt_mul_localParam_pow_eq_zero_of_D_bound (D : Divisor ℂ F)
    (P : Place ℂ F) {f : F} (hbound : f = 0 ∨ -D P ≤ P.ord f) :
    P.evalAt (f * localParam P ^ ((D + pointDivisor P) P)) = 0 := by
  by_cases hf0 : f = 0
  · rw [hf0, zero_mul, Place.evalAt_zero]
  · have hb : -D P ≤ P.ord f := by
      rcases hbound with h | h
      · exact absurd h hf0
      · exact h
    have hD' : (D + pointDivisor P) P = D P + 1 := by
      rw [Finsupp.add_apply, pointDivisor_self]
    have ht : localParam P ≠ 0 := localParam_ne_zero P
    have hg_ne : f * localParam P ^ ((D + pointDivisor P) P) ≠ 0 :=
      mul_ne_zero hf0 (zpow_ne_zero _ ht)
    have hord : P.ord (f * localParam P ^ ((D + pointDivisor P) P)) =
        P.ord f + (D + pointDivisor P) P := by
      rw [P.ord_mul hf0 (zpow_ne_zero _ ht), P.ord_zpow,
        ord_localParam_self P, mul_one]
    have hpos : 0 < P.ord (f * localParam P ^ ((D + pointDivisor P) P)) := by
      rw [hord, hD']
      linarith
    exact Place.evalAt_eq_zero_of_ord_pos P hg_ne hpos

/-- If the principal part at `P` of a section of `O_X(D + P)` vanishes, then its value
at `P` satisfies the `D`-bound. -/
private lemma divisorBound_at_P_of_evalAt_zero (D : Divisor ℂ F) (P : Place ℂ F)
    (U : Opens (Place ℂ F)) (s : divisorSections (D + pointDivisor P) U)
    (hP : P ∈ U)
    (heval : P.evalAt (s.1 ⟨P, hP⟩ * localParam P ^ ((D + pointDivisor P) P)) = 0) :
    s.1 ⟨P, hP⟩ = 0 ∨ -D P ≤ P.ord (s.1 ⟨P, hP⟩) := by
  by_cases h0 : s.1 ⟨P, hP⟩ = 0
  · exact Or.inl h0
  · right
    have hD' : (D + pointDivisor P) P = D P + 1 := by
      rw [Finsupp.add_apply, pointDivisor_self]
    have hbound : -((D + pointDivisor P) P) ≤ P.ord (s.1 ⟨P, hP⟩) := by
      rcases s.2 ⟨P, hP⟩ with h | h
      · exact absurd h h0
      · exact h
    have ht : localParam P ≠ 0 := localParam_ne_zero P
    have hg_ne : s.1 ⟨P, hP⟩ * localParam P ^ ((D + pointDivisor P) P) ≠ 0 :=
      mul_ne_zero h0 (zpow_ne_zero _ ht)
    have hord : P.ord (s.1 ⟨P, hP⟩ * localParam P ^ ((D + pointDivisor P) P)) =
        P.ord (s.1 ⟨P, hP⟩) + (D + pointDivisor P) P := by
      rw [P.ord_mul h0 (zpow_ne_zero _ ht), P.ord_zpow,
        ord_localParam_self P, mul_one]
    have hnonneg : 0 ≤ P.ord (s.1 ⟨P, hP⟩ * localParam P ^ ((D + pointDivisor P) P)) := by
      rw [hord]
      linarith
    have hmem : s.1 ⟨P, hP⟩ * localParam P ^ ((D + pointDivisor P) P) ∈
        P.toValuationSubring :=
      P.mem_of_ord_nonneg hg_ne hnonneg
    have hpos : 0 < P.ord (s.1 ⟨P, hP⟩ * localParam P ^ ((D + pointDivisor P) P)) :=
      Place.ord_pos_of_evalAt_eq_zero P (Place.isRational_of_isCurveOver P) hg_ne hmem heval
    rw [hord, hD'] at hpos
    linarith

/-- Injectivity of the inclusion `O_X(D) → O_X(D + P)`. -/
private lemma divisorInclHom_injective (D : Divisor ℂ F) (P : Place ℂ F)
    (U : Opens (Place ℂ F)) :
    Function.Injective ((divisorInclHom D P).app U) := by
  intro a b h
  have hval : (a : LocallyConstant U F) = (b : LocallyConstant U F) := by
    have h' : ((divisorInclHom D P).app U a) =
        ((divisorInclHom D P).app U b) := h
    exact congrArg
      (fun x : divisorSections (D + pointDivisor P) U =>
        (x.1 : LocallyConstant U F)) h'
  exact Subtype.ext hval

/-- Exactness of `0 → O_X(D) → O_X(D + P) → ℂ_P → 0` on every open set: the image of
the inclusion is the kernel of the principal-part map. -/
private lemma principalPartHom_exact_mid (D : Divisor ℂ F) (P : Place ℂ F)
    (U : Opens (Place ℂ F)) :
    ((divisorInclHom D P).app U).range = ((principalPartHom D P).app U).ker := by
  apply AddSubgroup.ext
  intro s
  constructor
  · intro hs
    rw [AddMonoidHom.mem_range] at hs
    obtain ⟨a, rfl⟩ := hs
    rw [AddMonoidHom.mem_ker]
    classical
    by_cases hP : P ∈ U
    · apply Subtype.ext
      change (principalPartValue D P U
        ((divisorInclHom D P).app U a)).1 = (0 : skyscraperSections P U).1
      rw [principalPartValue_of_mem D P U ((divisorInclHom D P).app U a) hP]
      change P.evalAt (a.1 ⟨P, hP⟩ *
          localParam P ^ ((D + pointDivisor P) P)) = (0 : ℂ)
      exact evalAt_mul_localParam_pow_eq_zero_of_D_bound D P (a.2 ⟨P, hP⟩)
    · rw [show (principalPartHom D P).app U ((divisorInclHom D P).app U a) =
          principalPartValue D P U ((divisorInclHom D P).app U a) from rfl,
          principalPartValue_of_not_mem D P U _ hP]
  · intro hs
    rw [AddMonoidHom.mem_ker] at hs
    classical
    have hboundD : divisorBound D U s.1 := by
      intro q
      by_cases hqp : q.1 = P
      · have hP : P ∈ U := hqp ▸ q.2
        let qP : U := ⟨P, hP⟩
        have hqeq : q = qP := by
          apply Subtype.ext
          exact hqp
        have hval_eq : s.1 q = s.1 qP := congrArg s.1 hqeq
        change principalPartValue D P U s = 0 at hs
        have hval0 : (principalPartValue D P U s).1 = 0 := by
          rw [hs]
          rfl
        rw [principalPartValue_of_mem D P U s hP] at hval0
        have hPbound := divisorBound_at_P_of_evalAt_zero D P U s hP hval0
        by_cases h0 : s.1 q = 0
        · exact Or.inl h0
        · right
          rw [hqp, hval_eq]
          rcases hPbound with h | h
          · have hsq0 : s.1 q = 0 := by
              rw [hval_eq]
              exact h
            exact absurd hsq0 h0
          · exact h
      · have hDq : (D + pointDivisor P) q.1 = D q.1 := by
          rw [Finsupp.add_apply, pointDivisor_apply_of_ne hqp, add_zero]
        rcases s.2 q with h0 | hb
        · exact Or.inl h0
        · right
          rwa [hDq] at hb
    refine ⟨⟨s.1, hboundD⟩, ?_⟩
    apply Subtype.ext
    rfl


/-- An open neighborhood of `P` on which the support of `D` and the zero/pole locus of
the local parameter `t_P` are as small as possible: every other point `q` of this
neighborhood has `D q = 0` and `q.ord (t_P) = 0`. -/
private noncomputable def goodOpen (D : Divisor ℂ F) (P : Place ℂ F) :
    Opens (Place ℂ F) := by
  classical
  let bad : Set (Place ℂ F) := {q : Place ℂ F | q.ord (localParam P) ≠ 0}
  let A : Set (Place ℂ F) :=
    ((D.support.erase P : Finset (Place ℂ F)) : Set (Place ℂ F)) ∪ (bad \ {P})
  have hfin : A.Finite :=
    (D.support.erase P).finite_toSet.union
      ((Place.ConnectedOfCharted.finite_setOf_ord_ne_zero (K := ℂ)
        (localParam_ne_zero P)).sdiff)
  exact { carrier := Aᶜ, is_open' := hfin.isClosed.isOpen_compl }

private lemma mem_goodOpen (D : Divisor ℂ F) (P : Place ℂ F) :
    P ∈ goodOpen D P := by
  classical
  change P ∉ (((D.support.erase P : Finset (Place ℂ F)) : Set (Place ℂ F)) ∪
    ({q : Place ℂ F | q.ord (localParam P) ≠ 0} \ {P}))
  simp

private lemma goodOpen_ord_localParam_eq_zero (D : Divisor ℂ F) (P : Place ℂ F)
    {q : Place ℂ F} (hq : q ∈ goodOpen D P) (hne : q ≠ P) :
    q.ord (localParam P) = 0 := by
  classical
  have hq' : q ∉ (((D.support.erase P : Finset (Place ℂ F)) : Set (Place ℂ F)) ∪
      ({q : Place ℂ F | q.ord (localParam P) ≠ 0} \ {P})) := by
    simpa [goodOpen] using hq
  by_contra hord
  apply hq'
  right
  simp [hord, hne]

private lemma goodOpen_no_support_of_ne (D : Divisor ℂ F) (P : Place ℂ F)
    {q : Place ℂ F} (hq : q ∈ goodOpen D P) (hne : q ≠ P) :
    q ∉ D.support := by
  classical
  have hq' : q ∉ (((D.support.erase P : Finset (Place ℂ F)) : Set (Place ℂ F)) ∪
      ({q : Place ℂ F | q.ord (localParam P) ≠ 0} \ {P})) := by
    simpa [goodOpen] using hq
  intro hqs
  apply hq'
  left
  simp [hqs, hne]

private lemma goodOpen_D_eq_zero_of_ne (D : Divisor ℂ F) (P : Place ℂ F)
    {q : Place ℂ F} (hq : q ∈ goodOpen D P) (hne : q ≠ P) :
    D q = 0 := by
  by_contra h0
  exact goodOpen_no_support_of_ne D P hq hne (Finsupp.mem_support_iff.mpr h0)

/-- The complement of a single point, as an open set. -/
private noncomputable def puncturedOpen (P : Place ℂ F) : Opens (Place ℂ F) :=
  { carrier := ({P} : Set (Place ℂ F))ᶜ, is_open' := isOpen_compl_singleton }

/-- The cover produced by `DivisorBundleData.ofDivisor (D + P)`. -/
private noncomputable def baseCover (D : Divisor ℂ F) (P : Place ℂ F) :
    FiniteCover (Place ℂ F) :=
  (DivisorBundleData.ofDivisor (D + pointDivisor P)).1

/-- A finite cover adapted to the principal-part map: the distinguished chart `0` is
`goodOpen D P`, and every other chart avoids `P`. -/
noncomputable def principalCover (D : Divisor ℂ F) (P : Place ℂ F) :
    FiniteCover (Place ℂ F) where
  n := (baseCover D P).n + 1
  U := fun i => Fin.cases (goodOpen D P)
    (fun j => (baseCover D P).U j ⊓ puncturedOpen P) i
  covers := by
    apply le_antisymm le_top
    intro q _
    by_cases hqP : q = P
    · subst q
      refine Opens.mem_iSup.mpr ⟨0, ?_⟩
      change P ∈ goodOpen D P
      exact mem_goodOpen D P
    · have hqV : q ∈ (⨆ j, (baseCover D P).U j) := by
        rw [(baseCover D P).covers]
        trivial
      obtain ⟨j, hqj⟩ := Opens.mem_iSup.mp hqV
      refine Opens.mem_iSup.mpr ⟨j.succ, ?_⟩
      change q ∈ (baseCover D P).U j ⊓ puncturedOpen P
      exact ⟨hqj, by simp [puncturedOpen, hqP]⟩


/-- Surjectivity of the principal-part map on the distinguished chart `goodOpen D P`:
a prescribed principal part `c` is realized by `c • t_P^{-(D P + 1)}`. -/
private lemma principalPartHom_surjective_goodOpen (D : Divisor ℂ F) (P : Place ℂ F) :
    Function.Surjective ((principalPartHom D P).app (goodOpen D P)) := by
  classical
  intro h
  let U := goodOpen D P
  let hP : P ∈ U := mem_goodOpen D P
  let n : ℤ := (D + pointDivisor P) P
  let c : ℂ := h.1
  let f : F := c • localParam P ^ (-n)
  have ht : localParam P ≠ 0 := localParam_ne_zero P
  have halg : ∀ {c : ℂ}, c ≠ 0 → algebraMap ℂ F c ≠ 0 := by
    intro c hc hzero
    exact hc ((algebraMap ℂ F).injective (by simpa using hzero))
  have hf_eq : f = algebraMap ℂ F c * localParam P ^ (-n) := by
    simp [f, Algebra.smul_def]
  have hf_ord_ne : ∀ (hc : c ≠ 0), P.ord f = -n := by
    intro hc
    rw [hf_eq, P.ord_mul (halg hc) (zpow_ne_zero _ ht),
      P.ord_algebraMap, zero_add, P.ord_zpow, ord_localParam_self P, mul_one]
  have hf_bound : divisorBound (D + pointDivisor P) U
      (LocallyConstant.const U f) := by
    intro q
    change f = 0 ∨ -((D + pointDivisor P) q.1) ≤ q.1.ord f
    by_cases hqp : q.1 = P
    · by_cases hc : c = 0
      · left
        simp [f, hc]
      · right
        rw [hqp, hf_ord_ne hc]
    · by_cases hc : c = 0
      · left
        simp [f, hc]
      · right
        have hDq := goodOpen_D_eq_zero_of_ne D P q.2 hqp
        have hordt := goodOpen_ord_localParam_eq_zero D P q.2 hqp
        have hnq : (D + pointDivisor P) q.1 = 0 := by
          rw [Finsupp.add_apply, hDq, pointDivisor_apply_of_ne hqp, add_zero]
        have hfq : q.1.ord f = 0 := by
          rw [hf_eq, q.1.ord_mul (halg hc) (zpow_ne_zero _ ht),
            q.1.ord_algebraMap, zero_add, q.1.ord_zpow, hordt, mul_zero]
        rw [hnq, hfq]
        norm_num
  let s : divisorSections (D + pointDivisor P) U :=
    ⟨LocallyConstant.const U f, hf_bound⟩
  refine ⟨s, ?_⟩
  apply Subtype.ext
  change (principalPartValue D P U s).1 = h.1
  rw [principalPartValue_of_mem D P U s hP]
  change P.evalAt (f * localParam P ^ n) = c
  have hmul : f * localParam P ^ n = algebraMap ℂ F c := by
    rw [hf_eq]
    have hn : localParam P ^ (-n) * localParam P ^ n = 1 := by
      rw [← zpow_add₀ ht, neg_add_cancel, zpow_zero]
    rw [mul_assoc, hn, mul_one]
  rw [hmul, Place.evalAt_algebraMap]

/-- Surjectivity of the principal-part map on any chart not containing `P`: both the
target sections and the image of zero are the unique element of the zero group. -/
private lemma principalPartHom_surjective_not_mem (D : Divisor ℂ F) (P : Place ℂ F)
    {U : Opens (Place ℂ F)} (hPnot : P ∉ U) :
    Function.Surjective ((principalPartHom D P).app U) := by
  intro h
  have hzero : h = 0 := by
    apply Subtype.ext
    exact h.2 hPnot
  refine ⟨0, ?_⟩
  rw [hzero]
  exact map_zero ((principalPartHom D P).app U)

/-- The principal-part map is surjective on every chart of `principalCover D P`. -/
private lemma principalPartHom_epi_cover (D : Divisor ℂ F) (P : Place ℂ F) :
    ∀ i : Fin (principalCover D P).n,
      Function.Surjective ((principalPartHom D P).app ((principalCover D P).U i)) := by
  intro i
  refine Fin.cases ?_ ?_ i
  · change Function.Surjective ((principalPartHom D P).app (goodOpen D P))
    exact principalPartHom_surjective_goodOpen D P
  · intro j
    change Function.Surjective ((principalPartHom D P).app
      ((baseCover D P).U j ⊓ puncturedOpen P))
    apply principalPartHom_surjective_not_mem D P
    intro hmem
    exact hmem.2 rfl

/-- The divisor sequence `0 → O_X(D) → O_X(D + P) → ℂ_P → 0` is short exact on the
cover `principalCover D P`. -/
theorem divisorShortExactOnCover (D : Divisor ℂ F) (P : Place ℂ F) :
    ShortExactOnCover (principalCover D P) (divisorInclHom D P) (principalPartHom D P) where
  mono U := divisorInclHom_injective D P U
  exact_mid U := principalPartHom_exact_mid D P U
  epi_cover := principalPartHom_epi_cover D P

/-- The support of `n • pointDivisor P`, after removing `P`, is empty. -/
lemma support_nsmul_pointDivisor_erase (n : ℕ) (P : Place ℂ F) :
    (n • pointDivisor P).support.erase P = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  rw [Finset.mem_erase] at hq
  obtain ⟨hqP, hqs⟩ := hq
  rw [Finsupp.mem_support_iff] at hqs
  apply hqs
  simp [pointDivisor, hqP]

/-- A principal-part cover independent of the divisor: the distinguished chart is
`goodOpen 0 P` and every other chart avoids `P`.  It works for every `D` whose support
is contained in `{P}`, in particular for all multiples `n • pointDivisor P`. -/
noncomputable def fixedPrincipalCover (P : Place ℂ F) : FiniteCover (Place ℂ F) where
  n := (baseCover 0 P).n + 1
  U := fun i => Fin.cases (goodOpen 0 P)
    (fun j => (baseCover 0 P).U j ⊓ puncturedOpen P) i
  covers := by
    apply le_antisymm le_top
    intro q _
    by_cases hqP : q = P
    · subst q
      refine Opens.mem_iSup.mpr ⟨0, ?_⟩
      change P ∈ goodOpen 0 P
      exact mem_goodOpen 0 P
    · have hqV : q ∈ (⨆ j, (baseCover 0 P).U j) := by
        rw [(baseCover 0 P).covers]
        trivial
      obtain ⟨j, hqj⟩ := Opens.mem_iSup.mp hqV
      refine Opens.mem_iSup.mpr ⟨j.succ, ?_⟩
      change q ∈ (baseCover 0 P).U j ⊓ puncturedOpen P
      exact ⟨hqj, by simp [puncturedOpen, hqP]⟩

/-- The distinguished chart of the fixed cover contains `P`. -/
lemma mem_fixedPrincipalCover_zero (P : Place ℂ F) :
    P ∈ (fixedPrincipalCover P).U ⟨0, Nat.succ_pos _⟩ :=
  mem_goodOpen 0 P

/-- Every other chart of the fixed cover avoids `P`. -/
lemma not_mem_fixedPrincipalCover_succ (P : Place ℂ F) (j : Fin (baseCover 0 P).n) :
    P ∉ (fixedPrincipalCover P).U j.succ := by
  change P ∉ (baseCover 0 P).U j ⊓ puncturedOpen P
  intro h
  exact h.2 rfl

/-- The distinguished chart of `principalCover D P` contains `P`. -/
lemma mem_principalCover_zero (D : Divisor ℂ F) (P : Place ℂ F) :
    P ∈ (principalCover D P).U ⟨0, Nat.succ_pos _⟩ :=
  mem_goodOpen D P

/-- Every other chart of `principalCover D P` avoids `P`. -/
lemma not_mem_principalCover_succ (D : Divisor ℂ F) (P : Place ℂ F)
    (j : Fin (baseCover D P).n) :
    P ∉ (principalCover D P).U j.succ := by
  change P ∉ (baseCover D P).U j ⊓ puncturedOpen P
  intro h
  exact h.2 rfl

/-- Any non-distinguished chart of the fixed cover avoids `P`. -/
lemma not_mem_fixedPrincipalCover_of_ne_zero (P : Place ℂ F)
    {i : Fin (fixedPrincipalCover P).n} (hi : i ≠ ⟨0, Nat.succ_pos _⟩) :
    P ∉ (fixedPrincipalCover P).U i := by
  have h0eq : (0 : Fin ((baseCover 0 P).n + 1)) = ⟨0, Nat.succ_pos _⟩ := by
    ext
    rfl
  have h : i ≠ (0 : Fin ((baseCover 0 P).n + 1)) := fun h0 => hi (h0.trans h0eq)
  rcases Fin.exists_succ_eq_of_ne_zero h with ⟨j, hj⟩
  rw [← hj]
  exact not_mem_fixedPrincipalCover_succ P j

/-- Any non-distinguished chart of `principalCover D P` avoids `P`. -/
lemma not_mem_principalCover_of_ne_zero (D : Divisor ℂ F) (P : Place ℂ F)
    {i : Fin (principalCover D P).n} (hi : i ≠ ⟨0, Nat.succ_pos _⟩) :
    P ∉ (principalCover D P).U i := by
  have h0eq : (0 : Fin ((baseCover D P).n + 1)) = ⟨0, Nat.succ_pos _⟩ := by
    ext
    rfl
  have h : i ≠ (0 : Fin ((baseCover D P).n + 1)) := fun h0 => hi (h0.trans h0eq)
  rcases Fin.exists_succ_eq_of_ne_zero h with ⟨j, hj⟩
  rw [← hj]
  exact not_mem_principalCover_succ D P j

/-- The divisor sequence is short exact on the fixed cover as soon as the support of
`D` is contained in `{P}`. -/
theorem divisorShortExactOnFixedCover (D : Divisor ℂ F) (P : Place ℂ F)
    (hD : D.support.erase P = ∅) :
    ShortExactOnCover (fixedPrincipalCover P) (divisorInclHom D P) (principalPartHom D P) where
  mono U := divisorInclHom_injective D P U
  exact_mid U := principalPartHom_exact_mid D P U
  epi_cover := by
    intro i
    refine Fin.cases ?_ ?_ i
    · change Function.Surjective ((principalPartHom D P).app (goodOpen 0 P))
      have hgood : goodOpen D P = goodOpen 0 P := by
        unfold goodOpen
        simp [hD]
      rw [← hgood]
      exact principalPartHom_surjective_goodOpen D P
    · intro j
      change Function.Surjective ((principalPartHom D P).app
        ((baseCover 0 P).U j ⊓ puncturedOpen P))
      apply principalPartHom_surjective_not_mem D P
      intro hmem
      exact hmem.2 rfl

/-- For multiples of a point divisor, the fixed cover is a principal-part cover. -/
theorem divisorShortExactOnFixedCover_nsmul (n : ℕ) (P : Place ℂ F) :
    ShortExactOnCover (fixedPrincipalCover P)
      (divisorInclHom (n • pointDivisor P) P) (principalPartHom (n • pointDivisor P) P) :=
  divisorShortExactOnFixedCover (n • pointDivisor P) P (support_nsmul_pointDivisor_erase n P)

/-- The six-term exact sequence for `0 → O_X(D) → O_X(D + P) → ℂ_P → 0`. -/
theorem divisorSixTermExactSeq (D : Divisor ℂ F) (P : Place ℂ F) :
    Function.Injective ((cechH0Map (divisorInclHom D P) (principalCover D P))) ∧
    Function.Exact (cechH0Map (divisorInclHom D P) (principalCover D P))
      (cechH0Map (principalPartHom D P) (principalCover D P)) ∧
    Function.Exact (cechH0Map (principalPartHom D P) (principalCover D P))
      (connectingHom (principalCover D P) (divisorInclHom D P)
        (principalPartHom D P) (divisorShortExactOnCover D P)) ∧
    Function.Exact (connectingHom (principalCover D P) (divisorInclHom D P)
        (principalPartHom D P) (divisorShortExactOnCover D P))
      (cechH1Map (divisorInclHom D P) (principalCover D P)) ∧
    Function.Exact (cechH1Map (divisorInclHom D P) (principalCover D P))
      (cechH1Map (principalPartHom D P) (principalCover D P)) :=
  sixTermExactSeq (principalCover D P) (divisorInclHom D P) (principalPartHom D P)
    (divisorShortExactOnCover D P)


end PlaceDivisor

end RiemannSurface.SixTerm

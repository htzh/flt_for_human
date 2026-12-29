/-
# Locally constant Čech 1-cocycles and the splitting theorem

For an open cover `{U i}` of a simply connected, locally path-connected space `Ω`, and a
group `A` (with the discrete topology in the proof), a locally constant Čech 1-cocycle
splits as a coboundary.  The proof builds the discrete `A`-bundle over `Ω` with transition
functions given by the cocycle, proves it is a covering map, lifts the identity of `Ω`, and
reads the splitting off from the local trivialization coordinates of the lift.

This is the reusable gluing step used in `GreenFunction.lean` for the unit-circle
transition functions between local uniformizers.  The file also defines the
cohomological interfaces `HasLocallyConstantSplitting` and
`HasLocallyConstantAddSplitting` together with their simply-connected constructors
and additive/multiplicative transfer.
-/
module

public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false

open scoped Topology

noncomputable section

namespace RiemannSurface

/-- A locally constant additive Čech 1-cocycle on an open cover `{U i}` with values in `A`. -/
structure LocallyConstantAddCocycle {Ω : Type*} [TopologicalSpace Ω]
    {ι : Type*} (U : ι → Set Ω) (A : Type*) [AddGroup A] where
  c : ι → ι → Ω → A
  isLocallyConstant : ∀ i j, IsLocallyConstant (fun x : ↥(U i ∩ U j) => c i j x)
  cocycle : ∀ i j k (x : Ω) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k),
    c i j x + c j k x = c i k x

/-- A locally constant Čech 1-cocycle on an open cover `{U i}` with values in `A`. -/
@[to_additive existing LocallyConstantAddCocycle]
structure LocallyConstantCocycle {Ω : Type*} [TopologicalSpace Ω]
    {ι : Type*} (U : ι → Set Ω) (A : Type*) [Group A] where
  c : ι → ι → Ω → A
  isLocallyConstant : ∀ i j, IsLocallyConstant (fun x : ↥(U i ∩ U j) => c i j x)
  cocycle : ∀ i j k (x : Ω) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k),
    c i j x * c j k x = c i k x

/-- On a simply connected, locally path-connected space, every locally constant
Čech 1-cocycle splits as a coboundary `c i j x = (a i x)⁻¹ * a j x`. -/
@[to_additive]
theorem LocallyConstantCocycle.exists_splitting
    {Ω : Type*} [TopologicalSpace Ω] [PathConnectedSpace Ω]
    [LocallyPathConnectedSpace Ω] [SimplyConnectedSpace Ω]
    {ι : Type*} {U : ι → Set Ω} (hU_open : ∀ i, IsOpen (U i))
    (hU_cover : (⋃ i, U i) = Set.univ)
    {A : Type*} [Group A] (ω : LocallyConstantCocycle U A) :
    ∃ a : ∀ i, ↥(U i) → A,
      (∀ i, IsLocallyConstant (a i)) ∧
      ∀ i j (x : Ω) (hi : x ∈ U i) (hj : x ∈ U j),
        ω.c i j x = (a i ⟨x, hi⟩)⁻¹ * a j ⟨x, hj⟩ := by
  classical
  letI : TopologicalSpace A := ⊥
  haveI : DiscreteTopology A := ⟨rfl⟩
  -- Choose an index over each point of the cover.
  have hmem : ∀ p : Ω, ∃ i, p ∈ U i := fun p => by
    have hp : p ∈ (⋃ i, U i) := by
      rw [hU_cover]
      exact Set.mem_univ p
    simpa using hp
  let idx : Ω → ι := fun p => Classical.choose (hmem p)
  have hidx : ∀ p : Ω, p ∈ U (idx p) := fun p => Classical.choose_spec (hmem p)
  -- The cocycle is trivial along the diagonal.
  have hdiag : ∀ i (x : Ω) (hi : x ∈ U i), ω.c i i x = 1 := by
    intro i x hi
    have h := ω.cocycle i i i x hi hi hi
    have h1 : ω.c i i x * ω.c i i x = ω.c i i x * 1 := by
      rw [mul_one]
      exact h
    exact mul_left_cancel h1
  -- The discrete `A`-bundle whose transition functions are the cocycle.
  let Z : FiberBundleCore ι Ω A :=
  { baseSet := U
    isOpen_baseSet := hU_open
    indexAt := idx
    mem_baseSet_at := hidx
    coordChange := fun i j p a => a * ω.c i j p
    coordChange_self := fun i p hp a => by
      rw [hdiag i p hp, mul_one]
    continuousOn_coordChange := by
      intro i j
      let S : Set (Ω × A) := (U i ∩ U j) ×ˢ Set.univ
      rw [continuousOn_iff_continuous_domRestrict]
      let r : S → ↥(U i ∩ U j) := fun p => ⟨p.1.1, p.2.1⟩
      have hr : Continuous r :=
        (continuous_fst.comp continuous_subtype_val).subtype_mk (fun p : S => p.2.1)
      have hlc_c : IsLocallyConstant
          (fun p : S => ω.c i j (p.1.1 : Ω)) :=
        (ω.isLocallyConstant i j).comp_continuous hr
      have hlc_snd : IsLocallyConstant (fun p : S => p.1.2) :=
        (IsLocallyConstant.iff_continuous _).mpr
          (continuous_snd.comp continuous_subtype_val)
      have hlc : IsLocallyConstant
          (fun p : S => p.1.2 * ω.c i j (p.1.1 : Ω)) :=
        hlc_snd.comp₂ hlc_c fun a b => a * b
      change Continuous (fun p : S => p.1.2 * ω.c i j (p.1.1 : Ω))
      exact hlc.continuous
    coordChange_comp := by
      intro i j k p hp a
      have hcyc := ω.cocycle i j k p hp.1.1 hp.1.2 hp.2
      rw [mul_assoc, hcyc] }
  letI := Z.toTopologicalSpace
  haveI : FiberBundle A Z.Fiber := Z.fiberBundle
  have hcov : IsCoveringMap Z.proj := by
    exact FiberBundle.isCoveringMap (F := A) (E := Z.Fiber)
  -- Lift the identity map of `Ω` to the total space.
  let x₀ : Ω := Classical.choice (inferInstance : Nonempty Ω)
  let e₀ : Z.TotalSpace := ⟨x₀, (1 : A)⟩
  let idΩ : C(Ω, Ω) := ContinuousMap.id Ω
  obtain ⟨s, ⟨_, hsp⟩, _huniq⟩ :=
    _root_.IsCoveringMap.existsUnique_continuousMap_lifts hcov idΩ x₀ e₀ rfl
  have hsp_eq : ∀ p : Ω, (s p).1 = p := fun p => congr_fun hsp p
  -- The local trivialization coordinates of the lift.
  let a : ∀ i, ↥(U i) → A := fun i x => (Z.localTriv i (s x.1)).2
  refine ⟨a, ?_, ?_⟩
  · intro i
    rw [IsLocallyConstant.iff_continuous]
    let f : Ω → A := fun r => (Z.localTriv i (s r)).2
    have hbase : (Z.localTriv i).baseSet = U i := by
      rw [← FiberBundleCore.baseSet_at]
    have hmap : Set.MapsTo s (U i) (Z.localTriv i).source := by
      intro r hr
      rw [(Z.localTriv i).source_eq]
      have h1 : Z.proj (s r) = r := hsp_eq r
      simpa [h1, hbase] using hr
    have hcomp : ContinuousOn (fun r : Ω => Z.localTriv i (s r)) (U i) :=
      (Z.localTriv i).continuousOn_toFun.comp' s.continuous.continuousOn hmap
    have hcont : ContinuousOn f (U i) :=
      continuous_snd.comp_continuousOn hcomp
    exact hcont.domRestrict
  · intro i j x hi hj
    let vx : A := (s x).2
    have hval_i : a i ⟨x, hi⟩ = vx * ω.c (idx x) i x := by
      change (Z.localTriv i (s x)).2 = vx * ω.c (idx x) i x
      rw [FiberBundleCore.localTriv_apply, hsp_eq x]
    have hval_j : a j ⟨x, hj⟩ = vx * ω.c (idx x) j x := by
      change (Z.localTriv j (s x)).2 = vx * ω.c (idx x) j x
      rw [FiberBundleCore.localTriv_apply, hsp_eq x]
    have hc : ω.c i j x = (ω.c (idx x) i x)⁻¹ * ω.c (idx x) j x := by
      have hcyc := ω.cocycle (idx x) i j x (hidx x) hi hj
      rw [← hcyc, inv_mul_cancel_left]
    rw [hval_i, hval_j, mul_inv_rev, mul_assoc, inv_mul_cancel_left, hc]


universe uΩ uι uG

/-- Cohomological splitting property for an open domain: every locally constant Čech
1-cocycle on every open cover splits. -/
def HasLocallyConstantSplitting (Ω : Type*) [TopologicalSpace Ω] : Prop :=
  ∀ {ι : Type*} (U : ι → Set Ω), (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
    ∀ (G : Type*) [Group G] (c : LocallyConstantCocycle U G),
      ∃ a : ∀ i, ↥(U i) → G, (∀ i, IsLocallyConstant (a i)) ∧
        ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j),
          c.c i j x = (a i ⟨x, hi⟩)⁻¹ * a j ⟨x, hj⟩

/-- Every locally constant Čech cocycle on a path-connected, locally
path-connected, simply connected space splits. -/
theorem hasLocallyConstantSplitting_of_simplyConnected
    {Ω : Type*} [TopologicalSpace Ω] [PathConnectedSpace Ω]
    [LocallyPathConnectedSpace Ω] [SimplyConnectedSpace Ω] :
    HasLocallyConstantSplitting Ω := by
  intro ι U hUopen hUcover G hG c
  exact LocallyConstantCocycle.exists_splitting hUopen hUcover c

/-- Eliminate `HasLocallyConstantSplitting` on a specific open cover and cocycle. -/
theorem exists_splitting_of_hasLocallyConstantSplitting
    {Ω : Type uΩ} [TopologicalSpace Ω] {ι : Type uι} {U : ι → Set Ω}
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (h : HasLocallyConstantSplitting.{uΩ, uι, uG} Ω)
    {G : Type uG} [Group G] (c : LocallyConstantCocycle U G) :
    ∃ a : ∀ i, ↥(U i) → G, (∀ i, IsLocallyConstant (a i)) ∧
      ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j),
        c.c i j x = (a i ⟨x, hi⟩)⁻¹ * a j ⟨x, hj⟩ :=
  h U hUopen hUcover G c

/-- Additive splitting property. -/
def HasLocallyConstantAddSplitting (Ω : Type*) [TopologicalSpace Ω] : Prop :=
  ∀ {ι : Type*} (U : ι → Set Ω), (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
    ∀ (A : Type*) [AddGroup A] (c : LocallyConstantAddCocycle U A),
      ∃ a : ∀ i, ↥(U i) → A, (∀ i, IsLocallyConstant (a i)) ∧
        ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j),
          c.c i j x = - a i ⟨x, hi⟩ + a j ⟨x, hj⟩

namespace LocallyConstantAddCocycle

def toMultiplicative {Ω : Type*} [TopologicalSpace Ω] {ι : Type*} {U : ι → Set Ω}
    {A : Type*} [AddGroup A] (c : LocallyConstantAddCocycle U A) :
    LocallyConstantCocycle U (Multiplicative A) where
  c := fun i j x => Multiplicative.ofAdd (c.c i j x)
  isLocallyConstant := by
    intro i j
    exact (c.isLocallyConstant i j).comp Multiplicative.ofAdd
  cocycle := by
    intro i j k x hi hj hk
    have h := c.cocycle i j k x hi hj hk
    simpa [ofAdd_add] using congrArg Multiplicative.ofAdd h

end LocallyConstantAddCocycle

theorem hasLocallyConstantAddSplitting_of_hasLocallyConstantSplitting
    {Ω : Type uΩ} [TopologicalSpace Ω]
    (h : HasLocallyConstantSplitting.{uΩ, uι, uG} Ω) :
    HasLocallyConstantAddSplitting.{uΩ, uι, uG} Ω := by
  intro ι U hUopen hUcover A hA c
  let c' : LocallyConstantCocycle U (Multiplicative A) := c.toMultiplicative
  obtain ⟨a, ha_lc, ha_split⟩ := h U hUopen hUcover (Multiplicative A) c'
  refine ⟨fun i y => Multiplicative.toAdd (a i y), ?_, ?_⟩
  · intro i
    exact (ha_lc i).comp Multiplicative.toAdd
  · intro i j x hi hj
    have hsplit := ha_split i j x hi hj
    have h := congrArg Multiplicative.toAdd hsplit
    dsimp only [c', LocallyConstantAddCocycle.toMultiplicative] at h
    simpa [toAdd_mul, toAdd_inv] using h

theorem hasLocallyConstantAddSplitting_of_simplyConnected
    {Ω : Type uΩ} [TopologicalSpace Ω] [PathConnectedSpace Ω]
    [LocallyPathConnectedSpace Ω] [SimplyConnectedSpace Ω] :
    HasLocallyConstantAddSplitting.{uΩ, uι, uG} Ω :=
  hasLocallyConstantAddSplitting_of_hasLocallyConstantSplitting
    (hasLocallyConstantSplitting_of_simplyConnected)




end RiemannSurface

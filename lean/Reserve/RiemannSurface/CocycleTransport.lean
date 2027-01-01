/-
# Path transport for locally constant Čech cocycles

This module exposes the discrete `G`-bundle associated to a locally constant
Čech 1-cocycle and its path transport.  The main results are:

* `LocallyConstantCocycle.bundleCore`, the discrete bundle over the base;
* `LocallyConstantCocycle.cocycleTransport`, the transport of the group element
  around a path, using the path-lifting property of the covering map;
* `LocallyConstantCocycle.cocycleTransport_congr`, homotopy invariance;
* `LocallyConstantCocycle.cocycleTransport_trans` and
  `cocycleTransport_symm`, multiplicativity and inversion;
* `LocallyConstantCocycle.hasLocallyConstantSplitting_iff_loopTransport`, the
  loop-monodromy characterization of splitting;
* the parallel predicate `HasLocallyConstantCommSplitting` and its basic API.

All definitions in this file keep the group arbitrary (`[Group G]`); the
commutative predicate is provided separately so that the abelian grid argument
can be added without changing the existing interfaces.
-/
module

public import Reserve.RiemannSurface.LocallyConstantCech

@[expose] public section

set_option autoImplicit false

open scoped Topology

noncomputable section

namespace RiemannSurface

universe uΩ uι uG

/-- Lifting a path through a covering map depends only on the starting point, not on
the proof that this point lies over the start of the path. -/
lemma liftPath_congr_start {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (cov : IsCoveringMap p) {γ : C(unitInterval, X)} {e₁ e₂ : E}
    (he : e₁ = e₂) (h₁ : γ 0 = p e₁) (h₂ : γ 0 = p e₂) :
    cov.liftPath γ e₁ h₁ = cov.liftPath γ e₂ h₂ := by
  subst e₂
  rfl

namespace LocallyConstantCocycle

section Bundle

variable {Ω : Type*} [TopologicalSpace Ω] {ι : Type*} {U : ι → Set Ω}
  {G : Type*} [Group G]

/-- Diagonal cocycle values are `1`. -/
private lemma cocycle_self (ω : LocallyConstantCocycle U G)
    (i : ι) (x : Ω) (hi : x ∈ U i) : ω.c i i x = 1 := by
  have h := ω.cocycle i i i x hi hi hi
  have h1 : ω.c i i x * ω.c i i x = ω.c i i x * 1 := by
    rw [mul_one]
    exact h
  exact mul_left_cancel h1

/-- The discrete bundle associated to a locally constant cocycle.  The fiber is `G`
with the discrete topology, and transition functions act by right multiplication by
the cocycle values. -/
def bundleCore
    [TopologicalSpace G] [DiscreteTopology G]
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) : FiberBundleCore ι Ω G := by
  classical
  have hmem : ∀ x : Ω, ∃ i, x ∈ U i := fun x => by
    have hx : x ∈ (⋃ i, U i) := by
      rw [hUcover]
      exact Set.mem_univ x
    simpa using hx
  let idx : Ω → ι := fun x => Classical.choose (hmem x)
  have hidx : ∀ x, x ∈ U (idx x) := fun x => Classical.choose_spec (hmem x)
  refine
  { baseSet := U
    isOpen_baseSet := hUopen
    indexAt := idx
    mem_baseSet_at := hidx
    coordChange := fun i j x a => a * ω.c i j x
    coordChange_self := fun i x hx a => by
      rw [cocycle_self ω i x hx, mul_one]
    continuousOn_coordChange := by
      intro i j
      let S : Set (Ω × G) := (U i ∩ U j) ×ˢ Set.univ
      rw [continuousOn_iff_continuous_domRestrict]
      let r : S → ↥(U i ∩ U j) := fun p => ⟨p.1.1, p.2.1⟩
      have hr : Continuous r :=
        (continuous_fst.comp continuous_subtype_val).subtype_mk (fun p : S => p.2.1)
      have hlc_c : IsLocallyConstant (fun p : S => ω.c i j (p.1.1 : Ω)) :=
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
      intro i j k x hx a
      have hcyc := ω.cocycle i j k x hx.1.1 hx.1.2 hx.2
      rw [mul_assoc, hcyc] }

@[simp] lemma bundleCore_coordChange
    [TopologicalSpace G] [DiscreteTopology G]
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) (i j : ι) (x : Ω) (a : G) :
    (bundleCore hUopen hUcover ω).coordChange i j x a = a * ω.c i j x := rfl

/-- The covering-map statement for the cocycle bundle, named so that different
unfoldings of the transport use the identical proof term. -/
theorem cocycleBundleCover
    [TopologicalSpace G] [DiscreteTopology G]
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) :
    IsCoveringMap (bundleCore hUopen hUcover ω).proj := by
  classical
  exact FiberBundle.isCoveringMap (F := G) (E := (bundleCore hUopen hUcover ω).Fiber)

/-- The total space of the cocycle bundle. -/
abbrev bundleTotal
    [TopologicalSpace G] [DiscreteTopology G]
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) :=
  (bundleCore hUopen hUcover ω).TotalSpace

/-- The projection of the cocycle bundle. -/
def bundleProj
    [TopologicalSpace G] [DiscreteTopology G]
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) :
    bundleTotal hUopen hUcover ω → Ω :=
  (bundleCore hUopen hUcover ω).proj

/-- The cocycle bundle is a covering space. -/
theorem bundleProj_isCoveringMap
    [TopologicalSpace G] [DiscreteTopology G]
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) :
    IsCoveringMap (bundleProj hUopen hUcover ω) := by
  classical
  let Z := bundleCore hUopen hUcover ω
  -- `bundleTotal` is definitionally the total space of `Z`, whose topology is
  -- `Z.toTopologicalSpace`; the instance is already active through `Z`.
  exact FiberBundle.isCoveringMap (F := G) (E := Z.Fiber)

/-- Left multiplication on the fiber extends to a continuous self-map of the total
space of the cocycle bundle. -/
lemma continuous_leftMul_total
    [TopologicalSpace G] [DiscreteTopology G]
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) (g : G) :
    Continuous (fun p : bundleTotal hUopen hUcover ω =>
      (⟨p.1, g * (show G from p.2)⟩ : bundleTotal hUopen hUcover ω)) := by
  classical
  let Z := bundleCore hUopen hUcover ω
  rw [continuous_iff_continuousAt]
  intro p
  let i := Z.indexAt p.1
  have hp_source : p ∈ (Z.localTriv i).source := by
    rw [FiberBundleCore.mem_localTriv_source]
    exact Z.mem_baseSet_at p.1
  have hsource_open : IsOpen (Z.localTriv i).source := (Z.localTriv i).open_source
  let L : Ω × G → Ω × G := fun q => (q.1, g * q.2)
  have hL : Continuous L :=
    continuous_fst.prodMk (continuous_const.mul continuous_snd)
  have hcoord : ContinuousOn (fun q : Z.TotalSpace => Z.localTriv i q)
      (Z.localTriv i).source := (Z.localTriv i).continuousOn_toFun
  have hLcomp : ContinuousOn (fun q : Z.TotalSpace => L (Z.localTriv i q))
      (Z.localTriv i).source := hL.comp_continuousOn hcoord
  have hmap : Set.MapsTo (fun q : Z.TotalSpace => L (Z.localTriv i q))
      (Z.localTriv i).source (Z.localTriv i).target := by
    intro q hq
    have hbase : (Z.localTriv i q).1 ∈ (Z.localTriv i).baseSet :=
      (Z.localTriv i).mem_source.mp hq
    simp only [L, (Z.localTriv i).target_eq, Set.mem_prod, Set.mem_univ, and_true]
    exact hbase
  have hcomp : ContinuousOn
      (fun q : Z.TotalSpace => (Z.localTriv i).toOpenPartialHomeomorph.symm
        (L (Z.localTriv i q))) (Z.localTriv i).source :=
    (Z.localTriv i).continuousOn_invFun.comp hLcomp hmap
  have hcontOn : ContinuousOn (fun q : Z.TotalSpace => (⟨q.1, g * (show G from q.2)⟩ : Z.TotalSpace))
      (Z.localTriv i).source := by
    refine hcomp.congr (fun q hq => ?_)
    have hq' : (⟨q.1, g * (show G from q.2)⟩ : Z.TotalSpace) = (Z.localTriv i).toOpenPartialHomeomorph.symm
        (L (Z.localTriv i q)) := by
      have hleft : Z.localTriv i (⟨q.1, g * (show G from q.2)⟩ : Z.TotalSpace) = L (Z.localTriv i q) := by
        ext
        · rfl
        · change (g * (show G from q.2)) * ω.c (Z.indexAt q.1) i q.1 =
            g * ((show G from q.2) * ω.c (Z.indexAt q.1) i q.1)
          rw [mul_assoc]
      have hmem : (⟨q.1, g * (show G from q.2)⟩ : Z.TotalSpace) ∈ (Z.localTriv i).source :=
        (Z.localTriv i).mem_source.mpr ((Z.localTriv i).mem_source.mp hq)
      calc
        (⟨q.1, g * (show G from q.2)⟩ : Z.TotalSpace)
            = (Z.localTriv i).toOpenPartialHomeomorph.symm
                (Z.localTriv i (⟨q.1, g * (show G from q.2)⟩ : Z.TotalSpace)) :=
              ((Z.localTriv i).symm_apply_apply hmem).symm
        _ = _ := by rw [hleft]
    exact hq'
  exact hcontOn.continuousAt (hsource_open.mem_nhds hp_source)

end Bundle

section Transport

variable {Ω : Type*} [TopologicalSpace Ω] {ι : Type*} {U : ι → Set Ω}
  {G : Type*} [Group G]

/-- Canonical proof that the start of a path lies over the fibre point used for
transport. -/
theorem cocyclePathStart
    [TopologicalSpace G] [DiscreteTopology G]
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {x y : Ω} (a : G) (γ : Path x y) :
    γ 0 = (bundleCore hUopen hUcover ω).proj
      (⟨x, a⟩ : (bundleCore hUopen hUcover ω).TotalSpace) := by
  change γ 0 = x
  exact γ.source

/-- Auxiliary transport with the discrete topology on `G` supplied explicitly. -/
noncomputable def transportFromAux
    [TopologicalSpace G] [DiscreteTopology G]
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {x y : Ω} (a : G) (γ : Path x y) : G := by
  classical
  let Z := bundleCore hUopen hUcover ω
  let : TopologicalSpace (Bundle.TotalSpace G Z.Fiber) := Z.toTopologicalSpace
  have : FiberBundle G Z.Fiber := Z.fiberBundle
  have hcov : IsCoveringMap Z.proj := cocycleBundleCover hUopen hUcover ω
  exact (show G from (hcov.liftPath γ (⟨x, a⟩ : Z.TotalSpace)
    (cocyclePathStart hUopen hUcover ω a γ) 1).2)

/-- Transport a fiber element `a` along a path `γ` for the discrete bundle of a locally
constant cocycle. -/
noncomputable def cocycleTransportFrom
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {x y : Ω} (a : G) (γ : Path x y) : G := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  exact transportFromAux hUopen hUcover ω a γ

/-- Transport of the identity element along a path. -/
noncomputable def cocycleTransport
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {x y : Ω} (γ : Path x y) : G :=
  cocycleTransportFrom hUopen hUcover ω (1 : G) γ

/-- Transport is homotopy invariant. -/
theorem cocycleTransportFrom_congr
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {x y : Ω} (a : G) {γ₀ γ₁ : Path x y}
    (h : γ₀.Homotopic γ₁) :
    cocycleTransportFrom hUopen hUcover ω a γ₀ =
      cocycleTransportFrom hUopen hUcover ω a γ₁ := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let Z := bundleCore hUopen hUcover ω
  let : TopologicalSpace (Bundle.TotalSpace G Z.Fiber) := Z.toTopologicalSpace
  have : FiberBundle G Z.Fiber := Z.fiberBundle
  have hcov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap (F := G) (E := Z.Fiber)
  have h0 : γ₀.toContinuousMap 0 = Z.proj (⟨x, a⟩ : Z.TotalSpace) := by
    simp [γ₀.source]
  have h1 : γ₁.toContinuousMap 0 = Z.proj (⟨x, a⟩ : Z.TotalSpace) := by
    simp [γ₁.source]
  have hlift := hcov.liftPath_apply_one_eq_of_homotopicRel (γ₀ := γ₀.toContinuousMap)
    (γ₁ := γ₁.toContinuousMap) h (⟨x, a⟩ : Z.TotalSpace) h0 h1
  simp only [cocycleTransportFrom, transportFromAux]
  exact congrArg (fun p : Z.TotalSpace => (show G from p.2)) hlift


/-- Transport from `a` is left multiplication of the transport from `1`. -/
theorem cocycleTransportFrom_eq_mul
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {x y : Ω} (a : G) (γ : Path x y) :
    cocycleTransportFrom hUopen hUcover ω a γ =
      a * cocycleTransport hUopen hUcover ω γ := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let Z := bundleCore hUopen hUcover ω
  let : TopologicalSpace (Bundle.TotalSpace G Z.Fiber) := Z.toTopologicalSpace
  have : FiberBundle G Z.Fiber := Z.fiberBundle
  have hcov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap (F := G) (E := Z.Fiber)
  let e1 : Z.TotalSpace := ⟨x, (1 : G)⟩
  let ea : Z.TotalSpace := ⟨x, a⟩
  have h0 : γ 0 = Z.proj e1 := by
    change γ 0 = x
    exact γ.source
  have h0a : γ 0 = Z.proj ea := by
    change γ 0 = x
    exact γ.source
  let Γ : C(unitInterval, Z.TotalSpace) := hcov.liftPath γ e1 h0
  have hleftCont : Continuous (fun t : unitInterval =>
      (⟨(Γ t).1, a * (show G from (Γ t).2)⟩ : Z.TotalSpace)) :=
    (continuous_leftMul_total hUopen hUcover ω a).comp Γ.continuous
  let Γa : C(unitInterval, Z.TotalSpace) :=
    ⟨fun t => (⟨(Γ t).1, a * (show G from (Γ t).2)⟩ : Z.TotalSpace), hleftCont⟩
  have hΓa : Γa = hcov.liftPath γ ea h0a := by
    refine (hcov.eq_liftPath_iff' (γ := γ) (e := ea) h0a).mpr ⟨?_, ?_⟩
    · funext t
      change (Γ t).1 = γ t
      exact congr_fun (hcov.liftPath_lifts γ e1 h0) t
    · change (⟨(Γ 0).1, a * (show G from (Γ 0).2)⟩ : Z.TotalSpace) = ea
      rw [hcov.liftPath_zero γ e1 h0]
      simp [e1, ea]
  have h1 : Γa 1 = hcov.liftPath γ ea h0a 1 := by
    exact congr_fun (congrArg DFunLike.coe hΓa) 1
  have hval := congrArg (fun p : Z.TotalSpace => (show G from p.2)) h1
  -- `hval` is `a * transport 1 = transport a`.
  have hval' : a * (show G from ((hcov.liftPath γ e1 h0) 1).2) =
      (show G from ((hcov.liftPath γ ea h0a) 1).2) := by
    simpa [Γa, Γ] using hval
  simp only [cocycleTransportFrom, cocycleTransport, transportFromAux]
  exact hval'.symm


/-- Transport is multiplicative with respect to concatenation of paths. -/
theorem cocycleTransportFrom_trans
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {x y z : Ω} (a : G)
    (γ : Path x y) (δ : Path y z) :
    cocycleTransportFrom hUopen hUcover ω a (γ.trans δ) =
      cocycleTransportFrom hUopen hUcover ω
        (cocycleTransportFrom hUopen hUcover ω a γ) δ := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let Z := bundleCore hUopen hUcover ω
  let : TopologicalSpace (Bundle.TotalSpace G Z.Fiber) := Z.toTopologicalSpace
  have : FiberBundle G Z.Fiber := Z.fiberBundle
  have hcov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap (F := G) (E := Z.Fiber)
  let e : Z.TotalSpace := ⟨x, a⟩
  have hpe : x = Z.proj e := by
    change x = x
    rfl
  have h0 : γ 0 = Z.proj e := γ.source.trans hpe
  have h0t : (γ.trans δ) 0 = Z.proj e := (γ.trans δ).source.trans hpe
  have htrans := hcov.liftPath_trans (x := x) (y := y) (z := z) (e := e) hpe γ δ
  have h1 : (hcov.liftPath (γ.trans δ) e h0t) 1 =
      (hcov.liftPath δ ((hcov.liftPath γ e h0) 1) (by
        simpa using congr($(hcov.liftPath_lifts γ e h0) 1).symm)) 1 := by
    have htrans1 := congrArg (fun p => p 1) htrans
    simpa [Path.trans_apply, h0] using htrans1
  have hval := congrArg (fun p : Z.TotalSpace => (show G from p.2)) h1
  have hΓ1 : (hcov.liftPath γ e h0) 1 =
      (⟨y, (show G from ((hcov.liftPath γ e h0) 1).2)⟩ : Z.TotalSpace) := by
    ext
    · have hγend := congr_fun (hcov.liftPath_lifts γ e h0) 1
      simpa [Function.comp_apply, γ.target] using hγend
    · rfl
  have hpath : hcov.liftPath δ ((hcov.liftPath γ e h0) 1) (by
        simpa using congr($(hcov.liftPath_lifts γ e h0) 1).symm) =
      hcov.liftPath δ (⟨y, (show G from ((hcov.liftPath γ e h0) 1).2)⟩ : Z.TotalSpace) (by
        change δ 0 = y
        exact δ.source) :=
    liftPath_congr_start hcov hΓ1
      (by simpa using congr($(hcov.liftPath_lifts γ e h0) 1).symm)
      (by
        change δ 0 = y
        exact δ.source)
  have hpath_end := congrArg (fun p : C(unitInterval, Z.TotalSpace) =>
    (show G from (p 1).2)) hpath
  simp only [cocycleTransportFrom, transportFromAux]
  exact hval.trans hpath_end


/-- Transport along a constant path is trivial. -/
theorem cocycleTransport_refl
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) (x : Ω) :
    cocycleTransport hUopen hUcover ω (Path.refl x) = 1 := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let Z := bundleCore hUopen hUcover ω
  let : TopologicalSpace (Bundle.TotalSpace G Z.Fiber) := Z.toTopologicalSpace
  have : FiberBundle G Z.Fiber := Z.fiberBundle
  have hcov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap (F := G) (E := Z.Fiber)
  let e : Z.TotalSpace := ⟨x, (1 : G)⟩
  have hpe : x = Z.proj e := by
    change x = x
    rfl
  have h0 : (Path.refl x) 0 = Z.proj e := (Path.refl x).source.trans hpe
  have hlift : hcov.liftPath (Path.refl x) e h0 =
      ContinuousMap.const unitInterval e := by
    let γ0 : C(unitInterval, Ω) := (Path.refl x).toContinuousMap
    have h0' : γ0 0 = Z.proj e := h0
    symm
    refine (hcov.eq_liftPath_iff' (γ := γ0) (e := e) h0').mpr ⟨?_, rfl⟩
    funext t
    change Z.proj e = x
    exact hpe.symm
  simp only [cocycleTransport, cocycleTransportFrom, transportFromAux]
  rw [hlift]
  rfl

/-- Homotopy invariance of the transport of the identity element. -/
theorem cocycleTransport_congr
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {x y : Ω} {γ₀ γ₁ : Path x y}
    (h : γ₀.Homotopic γ₁) :
    cocycleTransport hUopen hUcover ω γ₀ =
      cocycleTransport hUopen hUcover ω γ₁ :=
  cocycleTransportFrom_congr hUopen hUcover ω (1 : G) h

/-- Multiplicativity of the transport of the identity element. -/
theorem cocycleTransport_trans
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {x y z : Ω}
    (γ : Path x y) (δ : Path y z) :
    cocycleTransport hUopen hUcover ω (γ.trans δ) =
      cocycleTransport hUopen hUcover ω γ *
        cocycleTransport hUopen hUcover ω δ := by
  have h := cocycleTransportFrom_trans hUopen hUcover ω (1 : G) γ δ
  calc
    cocycleTransport hUopen hUcover ω (γ.trans δ)
        = cocycleTransportFrom hUopen hUcover ω (1 : G) (γ.trans δ) := rfl
    _ = cocycleTransportFrom hUopen hUcover ω
          (cocycleTransportFrom hUopen hUcover ω (1 : G) γ) δ := h
    _ = cocycleTransportFrom hUopen hUcover ω
          (cocycleTransport hUopen hUcover ω γ) δ := rfl
    _ = cocycleTransport hUopen hUcover ω γ *
          cocycleTransport hUopen hUcover ω δ := by
        rw [cocycleTransportFrom_eq_mul]

/-- Inversion of the transport of the identity element under path reversal. -/
theorem cocycleTransport_symm
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {x y : Ω} (γ : Path x y) :
    cocycleTransport hUopen hUcover ω γ.symm =
      (cocycleTransport hUopen hUcover ω γ)⁻¹ := by
  have hloop : cocycleTransport hUopen hUcover ω (γ.trans γ.symm) = 1 := by
    rw [cocycleTransport_congr hUopen hUcover ω (Path.Homotopic.trans_symm γ)]
    exact cocycleTransport_refl hUopen hUcover ω x
  have htrans := cocycleTransport_trans hUopen hUcover ω γ γ.symm
  rw [hloop] at htrans
  calc
    cocycleTransport hUopen hUcover ω γ.symm =
        (cocycleTransport hUopen hUcover ω γ)⁻¹ *
          (cocycleTransport hUopen hUcover ω γ *
            cocycleTransport hUopen hUcover ω γ.symm) := by
        rw [inv_mul_cancel_left]
    _ = (cocycleTransport hUopen hUcover ω γ)⁻¹ := by
        rw [htrans.symm, mul_one]


/-- If the loop obtained by concatenating two paths with a reversed path has trivial
transport, then the two paths have the same transport. -/
theorem cocycleTransport_eq_of_loop_trivial
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {x y : Ω} {γ₁ γ₂ : Path x y}
    (h : cocycleTransport hUopen hUcover ω (γ₁.trans γ₂.symm) = 1) :
    cocycleTransport hUopen hUcover ω γ₁ =
      cocycleTransport hUopen hUcover ω γ₂ := by
  have htrans := cocycleTransport_trans hUopen hUcover ω γ₁ γ₂.symm
  rw [h, cocycleTransport_symm] at htrans
  have hmul : cocycleTransport hUopen hUcover ω γ₁ *
      (cocycleTransport hUopen hUcover ω γ₂)⁻¹ = 1 := htrans.symm
  calc
    cocycleTransport hUopen hUcover ω γ₁ =
        cocycleTransport hUopen hUcover ω γ₁ * 1 := by rw [mul_one]
    _ = cocycleTransport hUopen hUcover ω γ₁ *
        ((cocycleTransport hUopen hUcover ω γ₂)⁻¹ *
          cocycleTransport hUopen hUcover ω γ₂) := by rw [inv_mul_cancel]
    _ = (cocycleTransport hUopen hUcover ω γ₁ *
        (cocycleTransport hUopen hUcover ω γ₂)⁻¹) *
          cocycleTransport hUopen hUcover ω γ₂ := by rw [mul_assoc]
    _ = 1 * cocycleTransport hUopen hUcover ω γ₂ := by rw [hmul]
    _ = cocycleTransport hUopen hUcover ω γ₂ := by rw [one_mul]

end Transport


section SectionLemmas

variable {Ω : Type*} [TopologicalSpace Ω] {ι : Type*} {U : ι → Set Ω}
  {G : Type*} [Group G]

/-- A splitting of a cocycle gives a continuous global section of the associated
discrete bundle. -/
lemma continuous_section_of_splitting
    [TopologicalSpace G] [DiscreteTopology G]
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G)
    (a : ∀ i, ↥(U i) → G)
    (ha_lc : ∀ i, IsLocallyConstant (a i))
    (ha_split : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j),
      ω.c i j x = (a i ⟨x, hi⟩)⁻¹ * a j ⟨x, hj⟩) :
    Continuous (fun z : Ω =>
      (⟨z, (show G from a ((bundleCore hUopen hUcover ω).indexAt z)
          ⟨z, (bundleCore hUopen hUcover ω).mem_baseSet_at z⟩)⟩ :
        (bundleCore hUopen hUcover ω).TotalSpace)) := by
  classical
  let Z := bundleCore hUopen hUcover ω
  let : TopologicalSpace (Bundle.TotalSpace G Z.Fiber) := Z.toTopologicalSpace
  have : FiberBundle G Z.Fiber := Z.fiberBundle
  let s : Ω → Z.TotalSpace := fun z =>
    ⟨z, (show G from a (Z.indexAt z) ⟨z, Z.mem_baseSet_at z⟩)⟩
  change Continuous s
  rw [continuous_iff_continuousAt]
  intro z
  let i := Z.indexAt z
  have hzU : z ∈ U i := Z.mem_baseSet_at z
  have hcoord_eq : ∀ q (hq : q ∈ U i),
      (Z.localTriv i (s q)).2 = a i ⟨q, hq⟩ := by
    intro q hq
    have hcoord : (Z.localTriv i (s q)).2 =
        (show G from (s q).2) * ω.c (Z.indexAt q) i q := by
      rw [FiberBundleCore.localTriv_apply, bundleCore_coordChange]
    rw [hcoord]
    have hsplit := ha_split (Z.indexAt q) i q (Z.mem_baseSet_at q) hq
    rw [hsplit]
    change (show G from a (Z.indexAt q) ⟨q, Z.mem_baseSet_at q⟩) *
        ((a (Z.indexAt q) ⟨q, Z.mem_baseSet_at q⟩)⁻¹ * a i ⟨q, hq⟩) = a i ⟨q, hq⟩
    rw [mul_inv_cancel_left]
  let aiΩ : Ω → G := fun q => if hq : q ∈ U i then a i ⟨q, hq⟩ else 1
  have hai : ContinuousAt aiΩ z := by
    have hcontOn : ContinuousOn aiΩ (U i) := by
      rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun q : ↥(U i) => aiΩ q.1)
      have hEq : (fun q : ↥(U i) => aiΩ q.1) = (fun q : ↥(U i) => a i q) := by
        funext q
        simp [aiΩ, q.2]
      rw [hEq]
      exact (ha_lc i).continuous
    exact hcontOn.continuousAt ((hUopen i).mem_nhds hzU)
  have hcoord_cont : ContinuousAt (fun q : Ω => (Z.localTriv i (s q)).2) z := by
    refine hai.congr ?_
    filter_upwards [(hUopen i).mem_nhds hzU] with q hq
    rw [hcoord_eq q hq]
    simp [aiΩ, hq]
  have hproj : ContinuousAt (fun q : Ω => (s q).proj) z := by
    change ContinuousAt id z
    exact continuousAt_id
  have hcomp : ContinuousAt (fun q : Ω => Z.localTriv i (s q)) z := by
    refine ContinuousAt.prodMk ?_ hcoord_cont
    · change ContinuousAt (fun q : Ω => q) z
      exact continuousAt_id
  exact (Z.localTriv i).continuousAt_of_comp_left hproj (Z.mem_baseSet_at z) hcomp


/-- A continuous global section of the cocycle bundle yields a splitting of the
cocycle. -/
lemma splitting_of_continuous_section
    [TopologicalSpace G] [DiscreteTopology G]
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G)
    (s : Ω → (bundleCore hUopen hUcover ω).TotalSpace)
    (hs_cont : Continuous s)
    (hs_proj : ∀ x, (bundleCore hUopen hUcover ω).proj (s x) = x) :
    ∃ a : ∀ i, ↥(U i) → G,
      (∀ i, IsLocallyConstant (a i)) ∧
      ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j),
        ω.c i j x = (a i ⟨x, hi⟩)⁻¹ * a j ⟨x, hj⟩ := by
  classical
  let Z := bundleCore hUopen hUcover ω
  let : TopologicalSpace (Bundle.TotalSpace G Z.Fiber) := Z.toTopologicalSpace
  have : FiberBundle G Z.Fiber := Z.fiberBundle
  let a : ∀ i, ↥(U i) → G := fun i x => (Z.localTriv i (s x.1)).2
  refine ⟨a, ?_, ?_⟩
  · intro i
    rw [IsLocallyConstant.iff_continuous]
    let f : Ω → G := fun x => (Z.localTriv i (s x)).2
    have hmap : Set.MapsTo s (U i) (Z.localTriv i).source := by
      intro x hx
      rw [(Z.localTriv i).source_eq]
      change Z.proj (s x) ∈ U i
      rw [hs_proj x]
      exact hx
    have hcomp : ContinuousOn (fun x : Ω => Z.localTriv i (s x)) (U i) :=
      (Z.localTriv i).continuousOn_toFun.comp hs_cont.continuousOn hmap
    have hcont : ContinuousOn f (U i) := continuous_snd.comp_continuousOn hcomp
    exact hcont.domRestrict
  · intro i j x hi hj
    have hxi : (s x).1 = x := by simpa using hs_proj x
    let v : G := show G from (s x).2
    have hval_i : a i ⟨x, hi⟩ = v * ω.c (Z.indexAt x) i x := by
      dsimp [a, v]
      change Z.coordChange (Z.indexAt (s x).proj) i (s x).proj
          (show G from (s x).2) =
        (show G from (s x).2) * ω.c (Z.indexAt x) i x
      rw [bundleCore_coordChange, hxi]
    have hval_j : a j ⟨x, hj⟩ = v * ω.c (Z.indexAt x) j x := by
      dsimp [a, v]
      change Z.coordChange (Z.indexAt (s x).proj) j (s x).proj
          (show G from (s x).2) =
        (show G from (s x).2) * ω.c (Z.indexAt x) j x
      rw [bundleCore_coordChange, hxi]
    have hc : ω.c i j x = (ω.c (Z.indexAt x) i x)⁻¹ * ω.c (Z.indexAt x) j x := by
      have h := ω.cocycle (Z.indexAt x) i j x (Z.mem_baseSet_at x) hi hj
      calc
        ω.c i j x = (ω.c (Z.indexAt x) i x)⁻¹ *
            (ω.c (Z.indexAt x) i x * ω.c i j x) := by
              rw [inv_mul_cancel_left]
        _ = (ω.c (Z.indexAt x) i x)⁻¹ * ω.c (Z.indexAt x) j x := by rw [h]
    rw [hc, hval_i, hval_j]
    calc
      (ω.c (Z.indexAt x) i x)⁻¹ * ω.c (Z.indexAt x) j x
          = (ω.c (Z.indexAt x) i x)⁻¹ *
              ((v⁻¹ * v) * ω.c (Z.indexAt x) j x) := by
            rw [inv_mul_cancel, one_mul]
      _ = (ω.c (Z.indexAt x) i x)⁻¹ *
            (v⁻¹ * (v * ω.c (Z.indexAt x) j x)) := by
            rw [mul_assoc]
      _ = ((ω.c (Z.indexAt x) i x)⁻¹ * v⁻¹) *
            (v * ω.c (Z.indexAt x) j x) := by
            rw [← mul_assoc]
      _ = (v * ω.c (Z.indexAt x) i x)⁻¹ *
            (v * ω.c (Z.indexAt x) j x) := by
            rw [mul_inv_rev]



/-- Unfolding the transport definition in terms of the named covering map. -/
lemma transportFromAux_eq_liftPath_endpoint
    [TopologicalSpace G] [DiscreteTopology G]
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {x y : Ω} (a : G) (γ : Path x y) :
    transportFromAux hUopen hUcover ω a γ =
      (show G from ((cocycleBundleCover hUopen hUcover ω).liftPath γ
        (⟨x, a⟩ : (bundleCore hUopen hUcover ω).TotalSpace)
        (cocyclePathStart hUopen hUcover ω a γ) 1).2) := by
  unfold transportFromAux
  dsimp only

/-- The second component of the endpoint of a lift of a path is the transport of the
identity element. -/
lemma liftPath_endpoint_snd_eq_transport
    [TopologicalSpace G] [DiscreteTopology G]
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (ω : LocallyConstantCocycle U G) {x y : Ω} (a : G) (γ : Path x y)
    (Γ : C(unitInterval, (bundleCore hUopen hUcover ω).TotalSpace))
    (hΓ0 : Γ 0 = (⟨x, a⟩ : (bundleCore hUopen hUcover ω).TotalSpace))
    (hΓproj : (bundleCore hUopen hUcover ω).proj ∘ Γ = γ) :
    (show G from (Γ 1).2) = transportFromAux hUopen hUcover ω a γ := by
  have hstart : γ 0 = (bundleCore hUopen hUcover ω).proj
      (⟨x, a⟩ : (bundleCore hUopen hUcover ω).TotalSpace) :=
    cocyclePathStart hUopen hUcover ω a γ
  have hΓeq : Γ = (cocycleBundleCover hUopen hUcover ω).liftPath γ
      (⟨x, a⟩ : (bundleCore hUopen hUcover ω).TotalSpace) hstart :=
    ((cocycleBundleCover hUopen hUcover ω).eq_liftPath_iff' (γ := γ)
      (e := (⟨x, a⟩ : (bundleCore hUopen hUcover ω).TotalSpace)) hstart).mpr
      ⟨hΓproj, hΓ0⟩
  have h1 : Γ 1 = (cocycleBundleCover hUopen hUcover ω).liftPath γ
      (⟨x, a⟩ : (bundleCore hUopen hUcover ω).TotalSpace) hstart 1 :=
    congrArg (fun p => p 1) hΓeq
  have hval := congrArg (fun p : (bundleCore hUopen hUcover ω).TotalSpace =>
    (show G from p.2)) h1
  rw [transportFromAux_eq_liftPath_endpoint]
  exact hval

end SectionLemmas


section LoopTransportCharacterization

variable {Z : Type uΩ} [TopologicalSpace Z]

/-- Trivial loop transport for every cocycle implies the splitting property. -/
theorem hasLocallyConstantSplitting_of_loop_transport_trivial
    [ConnectedSpace Z] [LocallyPathConnectedSpace Z]
    (hloop : ∀ {ι : Type uι} (U : ι → Set Z) (hUopen : ∀ i, IsOpen (U i))
      (hUcover : (⋃ i, U i) = Set.univ),
      ∀ (G : Type uG) [Group G] (ω : LocallyConstantCocycle U G)
        (x : Z) (γ : Path x x),
        cocycleTransport hUopen hUcover ω γ = 1) :
    HasLocallyConstantSplitting.{uΩ, uι, uG} Z := by
  classical
  intro ι U hUopen hUcover G hG ω
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let Z0 := bundleCore hUopen hUcover ω
  let : TopologicalSpace (Bundle.TotalSpace G Z0.Fiber) := Z0.toTopologicalSpace
  have : FiberBundle G Z0.Fiber := Z0.fiberBundle
  have hcov : IsCoveringMap Z0.proj := cocycleBundleCover hUopen hUcover ω
  have : PathConnectedSpace Z := PathConnectedSpace.of_locallyPathConnectedSpace
  let x0 : Z := Classical.choice (inferInstance : Nonempty Z)
  let e0 : Z0.TotalSpace := ⟨x0, (1 : G)⟩
  have ex : ∀ γ : C(unitInterval, Z), γ 0 = x0 →
      ∃ Γ : C(unitInterval, Z0.TotalSpace), Γ 0 = e0 ∧
        Z0.proj ∘ Γ = (ContinuousMap.id Z).comp γ := by
    intro γ hγ0
    have hγ0' : γ 0 = Z0.proj e0 := by
      change γ 0 = x0
      exact hγ0
    obtain ⟨Γ, hΓproj, hΓ0⟩ := hcov.exists_path_lifts γ e0 hγ0'
    exact ⟨Γ, hΓ0, by simpa using hΓproj⟩
  have uniq : ∀ (γ γ' : C(unitInterval, Z))
      (Γ Γ' : C(unitInterval, Z0.TotalSpace)),
      γ 0 = x0 → γ' 0 = x0 → Γ 0 = e0 → Γ' 0 = e0 →
      Z0.proj ∘ Γ = (ContinuousMap.id Z).comp γ →
      Z0.proj ∘ Γ' = (ContinuousMap.id Z).comp γ' →
      γ 1 = γ' 1 → Γ 1 = Γ' 1 := by
    intro γ γ' Γ Γ' hγ0 hγ'0 hΓ0 hΓ'0 hΓproj hΓ'proj hγ1
    let y : Z := γ 1
    let pγ : Path x0 y := ⟨γ, hγ0, rfl⟩
    let pγ' : Path x0 y := ⟨γ', hγ'0, hγ1.symm⟩
    have hloop_triv := hloop U hUopen hUcover G ω x0 (pγ.trans pγ'.symm)
    have hT := cocycleTransport_eq_of_loop_trivial hUopen hUcover ω hloop_triv
    have hΓp : (bundleCore hUopen hUcover ω).proj ∘ Γ = pγ := by
      simpa [pγ] using hΓproj
    have hΓ'p : (bundleCore hUopen hUcover ω).proj ∘ Γ' = pγ' := by
      simpa [pγ'] using hΓ'proj
    have hsndΓ : (show G from (Γ 1).2) =
        transportFromAux hUopen hUcover ω (1 : G) pγ :=
      liftPath_endpoint_snd_eq_transport hUopen hUcover ω (1 : G) pγ Γ hΓ0 hΓp
    have hsndΓ' : (show G from (Γ' 1).2) =
        transportFromAux hUopen hUcover ω (1 : G) pγ' :=
      liftPath_endpoint_snd_eq_transport hUopen hUcover ω (1 : G) pγ' Γ' hΓ'0 hΓ'p
    have hct : ∀ {u v : Z} (p : Path u v),
        transportFromAux hUopen hUcover ω (1 : G) p =
          cocycleTransport hUopen hUcover ω p := by
      intro u v p
      unfold cocycleTransport cocycleTransportFrom
      rfl
    have hTaux : transportFromAux hUopen hUcover ω (1 : G) pγ =
        transportFromAux hUopen hUcover ω (1 : G) pγ' := by
      calc
        transportFromAux hUopen hUcover ω (1 : G) pγ =
            cocycleTransport hUopen hUcover ω pγ := hct pγ
        _ = cocycleTransport hUopen hUcover ω pγ' := hT
        _ = transportFromAux hUopen hUcover ω (1 : G) pγ' := (hct pγ').symm
    have hsndEq : (show G from (Γ 1).2) = (show G from (Γ' 1).2) := by
      calc
        (show G from (Γ 1).2) =
            transportFromAux hUopen hUcover ω (1 : G) pγ := hsndΓ
        _ = transportFromAux hUopen hUcover ω (1 : G) pγ' := hTaux
        _ = (show G from (Γ' 1).2) := hsndΓ'.symm
    have hprojΓ : (Γ 1).proj = y := by
      have h := congr_fun hΓproj 1
      simpa [Function.comp_apply, y] using h
    have hprojΓ' : (Γ' 1).proj = y := by
      have h := congr_fun hΓ'proj 1
      have hγ'1 : γ' 1 = y := hγ1.symm
      simpa [Function.comp_apply, y, hγ'1] using h
    have hprojEq : (Γ 1).proj = (Γ' 1).proj := hprojΓ.trans hprojΓ'.symm
    apply Bundle.TotalSpace.ext
    · exact hprojEq
    · exact heq_of_eq hsndEq
  obtain ⟨F, ⟨_hF0, hFproj⟩, _huniq⟩ :=
    hcov.isLocalHomeomorph.existsUnique_continuousMap_lifts
      (f := ContinuousMap.id Z) x0 e0 (by change x0 = x0; rfl) ex uniq
  have hproj : ∀ x, Z0.proj (F x) = x := by
    intro x
    have h := congr_fun hFproj x
    simpa [Function.comp_apply] using h
  exact splitting_of_continuous_section hUopen hUcover ω F F.continuous hproj

/-- A splitting implies trivial transport around every loop. -/
theorem loop_transport_eq_one_of_hasLocallyConstantSplitting
    [ConnectedSpace Z] [LocallyPathConnectedSpace Z]
    (hsplit : HasLocallyConstantSplitting.{uΩ, uι, uG} Z)
    {ι : Type uι} (U : ι → Set Z) (hUopen : ∀ i, IsOpen (U i))
    (hUcover : (⋃ i, U i) = Set.univ)
    {G : Type uG} [Group G] (ω : LocallyConstantCocycle U G)
    (x : Z) (γ : Path x x) :
    cocycleTransport hUopen hUcover ω γ = 1 := by
  classical
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨a, ha_lc, ha_split⟩ :=
    exists_splitting_of_hasLocallyConstantSplitting hUopen hUcover hsplit ω
  let Z0 := bundleCore hUopen hUcover ω
  let : TopologicalSpace (Bundle.TotalSpace G Z0.Fiber) := Z0.toTopologicalSpace
  have : FiberBundle G Z0.Fiber := Z0.fiberBundle
  let s : Z → Z0.TotalSpace := fun z =>
    ⟨z, (show G from a (Z0.indexAt z) ⟨z, Z0.mem_baseSet_at z⟩)⟩
  have hs_cont : Continuous s :=
    continuous_section_of_splitting hUopen hUcover ω a ha_lc ha_split
  let v : G := show G from (s x).2
  let Γ : C(unitInterval, Z0.TotalSpace) :=
    ⟨fun t => s (γ t), hs_cont.comp γ.continuous⟩
  have hΓ0 : Γ 0 = (⟨x, v⟩ : Z0.TotalSpace) := by
    change s (γ 0) = (⟨x, v⟩ : Z0.TotalSpace)
    rw [γ.source]
  have hΓproj : (bundleCore hUopen hUcover ω).proj ∘ Γ = γ := by
    funext t
    change (s (γ t)).1 = γ t
    rfl
  have hΓsnd : (show G from (Γ 1).2) =
      transportFromAux hUopen hUcover ω v γ :=
    liftPath_endpoint_snd_eq_transport hUopen hUcover ω v γ Γ hΓ0 hΓproj
  have hΓsnd_v : v = transportFromAux hUopen hUcover ω v γ := by
    rw [← hΓsnd]
    change v = (show G from (s (γ 1)).2)
    rw [γ.target]
  have hv_eq : v = v * cocycleTransport hUopen hUcover ω γ := by
    calc
      v = transportFromAux hUopen hUcover ω v γ := hΓsnd_v
      _ = cocycleTransportFrom hUopen hUcover ω v γ := by
          unfold cocycleTransportFrom
          rfl
      _ = v * cocycleTransport hUopen hUcover ω γ :=
          cocycleTransportFrom_eq_mul hUopen hUcover ω v γ
  have hcancel : v * (1 : G) = v * cocycleTransport hUopen hUcover ω γ := by
    rw [mul_one]
    exact hv_eq
  exact (mul_left_cancel hcancel).symm


/-- Loop-transport characterization of the splitting property on a connected,
locally path-connected space. -/
theorem hasLocallyConstantSplitting_iff_loop_transport
    [ConnectedSpace Z] [LocallyPathConnectedSpace Z] :
    HasLocallyConstantSplitting.{uΩ, uι, uG} Z ↔
      ∀ {ι : Type uι} (U : ι → Set Z) (hUopen : ∀ i, IsOpen (U i))
        (hUcover : (⋃ i, U i) = Set.univ),
        ∀ (G : Type uG) [Group G] (ω : LocallyConstantCocycle U G)
          (x : Z) (γ : Path x x),
          cocycleTransport hUopen hUcover ω γ = 1 := by
  constructor
  · intro hsplit ι U hUopen hUcover G hG ω x γ
    exact loop_transport_eq_one_of_hasLocallyConstantSplitting hsplit U hUopen
      hUcover ω x γ
  · intro hloop
    exact hasLocallyConstantSplitting_of_loop_transport_trivial hloop

end LoopTransportCharacterization


end LocallyConstantCocycle

section CommSplitting

/-- The parallel commutative-group splitting property.  It is implied by
`HasLocallyConstantSplitting` and is intended for the abelian grid argument without
changing the existing arbitrary-group interfaces. -/
def HasLocallyConstantCommSplitting (Ω : Type uΩ) [TopologicalSpace Ω] : Prop :=
  ∀ {ι : Type uι} (U : ι → Set Ω), (∀ i, IsOpen (U i)) →
    (⋃ i, U i) = Set.univ →
    ∀ (G : Type uG) [CommGroup G] (c : LocallyConstantCocycle U G),
      ∃ a : ∀ i, ↥(U i) → G, (∀ i, IsLocallyConstant (a i)) ∧
        ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j),
          c.c i j x = (a i ⟨x, hi⟩)⁻¹ * a j ⟨x, hj⟩

/-- The arbitrary-group splitting property implies the commutative one. -/
theorem hasLocallyConstantCommSplitting_of_hasLocallyConstantSplitting
    {Ω : Type uΩ} [TopologicalSpace Ω]
    (h : HasLocallyConstantSplitting.{uΩ, uι, uG} Ω) :
    HasLocallyConstantCommSplitting.{uΩ, uι, uG} Ω := by
  intro ι U hUopen hUcover G hG c
  exact h U hUopen hUcover G c

/-- Simply-connected construction for the commutative splitting predicate. -/
theorem hasLocallyConstantCommSplitting_of_simplyConnected
    {Ω : Type uΩ} [TopologicalSpace Ω] [PathConnectedSpace Ω]
    [LocallyPathConnectedSpace Ω] [SimplyConnectedSpace Ω] :
    HasLocallyConstantCommSplitting.{uΩ, uι, uG} Ω :=
  hasLocallyConstantCommSplitting_of_hasLocallyConstantSplitting
    (hasLocallyConstantSplitting_of_simplyConnected)

/-- Eliminate the commutative splitting predicate on a specific cover and cocycle. -/
theorem exists_splitting_of_hasLocallyConstantCommSplitting
    {Ω : Type uΩ} [TopologicalSpace Ω] {ι : Type uι} {U : ι → Set Ω}
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (h : HasLocallyConstantCommSplitting.{uΩ, uι, uG} Ω)
    {G : Type uG} [CommGroup G] (c : LocallyConstantCocycle U G) :
    ∃ a : ∀ i, ↥(U i) → G, (∀ i, IsLocallyConstant (a i)) ∧
      ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j),
        c.c i j x = (a i ⟨x, hi⟩)⁻¹ * a j ⟨x, hj⟩ :=
  h U hUopen hUcover G c

end CommSplitting

/-- A compact image misses a point of every set with non-compact closure. -/
theorem exists_mem_unbounded_not_mem_image
    {Y B : Type*} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace B] [CompactSpace B]
    {C : Set Y} {f : B → Y} (hf : Continuous f)
    (hC : ¬ IsCompact (closure C)) :
    ∃ y ∈ C, y ∉ Set.range f := by
  by_contra h
  have hCsub : C ⊆ Set.range f := by
    intro y hy
    by_contra hyr
    exact h ⟨y, hy, hyr⟩
  have hrange_compact : IsCompact (Set.range f) := by
    simpa using isCompact_univ.image hf
  have hrange_closed : IsClosed (Set.range f) := hrange_compact.isClosed
  have hclsub : closure C ⊆ Set.range f :=
    closure_minimal hCsub hrange_closed
  exact hC (hrange_compact.of_isClosed_subset isClosed_closure hclsub)

end RiemannSurface

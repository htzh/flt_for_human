/-
# Component separation by an embedded regular level circle

This module packages the separation theorem of `LevelSetSeparation.lean` into the two
connected components `A` and `B` of the complement of an embedded level circle,
containing the positive and negative collar slices respectively.  Every component of
the complement meets one of the two collar halves, so the complement is the disjoint
union `A ∪ B`.
-/
module

public import Reserve.RiemannSurface.LevelSetSeparation

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Topology Manifold ContDiff InnerProductSpace

namespace RiemannSurface

/-- A positive normal parameter below `η` is a valid normal parameter in `(-η, η)`. -/
lemma mem_Ioo_neg_of_mem_Ioo_pos {η s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) η) :
    s ∈ Set.Ioo (-η) η := by
  have h1 : 0 < s := hs.1
  have h2 : s < η := hs.2
  exact abs_lt.mp (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- A negative normal parameter above `-η` is a valid normal parameter in `(-η, η)`. -/
lemma mem_Ioo_neg_of_mem_Ioo_neg {η s : ℝ} (hs : s ∈ Set.Ioo (-η) (0 : ℝ)) :
    s ∈ Set.Ioo (-η) η := by
  have h1 : -η < s := hs.1
  have h2 : s < 0 := hs.2
  exact abs_lt.mp (abs_lt.mpr ⟨h1, by linarith⟩)


section CollarHalves

/-- The positive normal half of the collar range. -/
noncomputable def halfArcCollarPosHalf
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε}) : Set X :=
  Set.range (fun p : AddCircle Pmin × Set.Ioo (0 : ℝ) (halfArcCollarEta C s0) =>
    halfArcCollarMap C s0 Pmin Γ hΓmem
      (p.1, ⟨p.2.1, mem_Ioo_neg_of_mem_Ioo_pos p.2.2⟩))

/-- The negative normal half of the collar range. -/
noncomputable def halfArcCollarNegHalf
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε}) : Set X :=
  Set.range (fun p : AddCircle Pmin × Set.Ioo (-(halfArcCollarEta C s0)) (0 : ℝ) =>
    halfArcCollarMap C s0 Pmin Γ hΓmem
      (p.1, ⟨p.2.1, mem_Ioo_neg_of_mem_Ioo_neg p.2.2⟩))

lemma continuous_halfArcCollarPosHalfMap
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (hΓcont : Continuous Γ) :
    Continuous (fun p : AddCircle Pmin × Set.Ioo (0 : ℝ) (halfArcCollarEta C s0) =>
      halfArcCollarMap C s0 Pmin Γ hΓmem
        (p.1, ⟨p.2.1, mem_Ioo_neg_of_mem_Ioo_pos p.2.2⟩)) := by
  have hpair : Continuous (fun p : AddCircle Pmin × Set.Ioo (0 : ℝ) (halfArcCollarEta C s0) =>
      (p.1, (⟨p.2.1, mem_Ioo_neg_of_mem_Ioo_pos p.2.2⟩ :
          Set.Ioo (-(halfArcCollarEta C s0)) (halfArcCollarEta C s0)))) := by
    apply Continuous.prodMk continuous_fst
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_snd
  exact (continuous_halfArcCollarMap C s0 Pmin Γ hΓmem hΓcont).comp hpair

lemma continuous_halfArcCollarNegHalfMap
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (hΓcont : Continuous Γ) :
    Continuous (fun p : AddCircle Pmin ×
        Set.Ioo (-(halfArcCollarEta C s0)) (0 : ℝ) =>
      halfArcCollarMap C s0 Pmin Γ hΓmem
        (p.1, ⟨p.2.1, mem_Ioo_neg_of_mem_Ioo_neg p.2.2⟩)) := by
  have hpair : Continuous (fun p : AddCircle Pmin ×
        Set.Ioo (-(halfArcCollarEta C s0)) (0 : ℝ) =>
      (p.1, (⟨p.2.1, mem_Ioo_neg_of_mem_Ioo_neg p.2.2⟩ :
          Set.Ioo (-(halfArcCollarEta C s0)) (halfArcCollarEta C s0)))) := by
    apply Continuous.prodMk continuous_fst
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_snd
  exact (continuous_halfArcCollarMap C s0 Pmin Γ hΓmem hΓcont).comp hpair

lemma mem_halfArcCollarPosHalf_iff
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ) (x : X) :
    x ∈ halfArcCollarPosHalf C s0 Pmin Γ hΓmem ↔
      ∃ hx : x ∈ halfArcCollarRange C s0 Pmin Γ hΓmem,
        0 < halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hx⟩ := by
  constructor
  · rintro ⟨p, hp⟩
    let q : AddCircle Pmin ×
        Set.Ioo (-(halfArcCollarEta C s0)) (halfArcCollarEta C s0) :=
      (p.1, ⟨p.2.1, mem_Ioo_neg_of_mem_Ioo_pos p.2.2⟩)
    have hx : x ∈ halfArcCollarRange C s0 Pmin Γ hΓmem := ⟨q, hp⟩
    refine ⟨hx, ?_⟩
    have hEq : (⟨x, hx⟩ : Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem)) =
        ⟨halfArcCollarMap C s0 Pmin Γ hΓmem q, ⟨q, rfl⟩⟩ :=
      Subtype.ext hp.symm
    have hS : halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hx⟩ =
        p.2.1 := by
      rw [hEq, halfArcCollarS_map C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen q]
    rw [hS]
    exact p.2.2.1
  · rintro ⟨hx, hpos⟩
    let p := halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hx⟩
    have hpS : p.2.1 =
        halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hx⟩ := rfl
    have hpos' : 0 < p.2.1 := by rwa [hpS]
    have hlt : p.2.1 < halfArcCollarEta C s0 := p.2.2.2
    let q : AddCircle Pmin × Set.Ioo (0 : ℝ) (halfArcCollarEta C s0) :=
      (p.1, ⟨p.2.1, ⟨hpos', hlt⟩⟩)
    refine ⟨q, ?_⟩
    have hmap : halfArcCollarMap C s0 Pmin Γ hΓmem
        (q.1, ⟨q.2.1, mem_Ioo_neg_of_mem_Ioo_pos q.2.2⟩) = x := by
      exact halfArcCollarMap_coord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hx⟩
    simpa [halfArcCollarPosHalf, q] using hmap

lemma mem_halfArcCollarNegHalf_iff
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ) (x : X) :
    x ∈ halfArcCollarNegHalf C s0 Pmin Γ hΓmem ↔
      ∃ hx : x ∈ halfArcCollarRange C s0 Pmin Γ hΓmem,
        halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hx⟩ < 0 := by
  constructor
  · rintro ⟨p, hp⟩
    let q : AddCircle Pmin ×
        Set.Ioo (-(halfArcCollarEta C s0)) (halfArcCollarEta C s0) :=
      (p.1, ⟨p.2.1, mem_Ioo_neg_of_mem_Ioo_neg p.2.2⟩)
    have hx : x ∈ halfArcCollarRange C s0 Pmin Γ hΓmem := ⟨q, hp⟩
    refine ⟨hx, ?_⟩
    have hEq : (⟨x, hx⟩ : Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem)) =
        ⟨halfArcCollarMap C s0 Pmin Γ hΓmem q, ⟨q, rfl⟩⟩ :=
      Subtype.ext hp.symm
    have hS : halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hx⟩ =
        p.2.1 := by
      rw [hEq, halfArcCollarS_map C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen q]
    rw [hS]
    exact p.2.2.2
  · rintro ⟨hx, hneg⟩
    let p := halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hx⟩
    have hpS : p.2.1 =
        halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hx⟩ := rfl
    have hneg' : p.2.1 < 0 := by rwa [hpS]
    have hgt : -(halfArcCollarEta C s0) < p.2.1 := p.2.2.1
    let q : AddCircle Pmin × Set.Ioo (-(halfArcCollarEta C s0)) (0 : ℝ) :=
      (p.1, ⟨p.2.1, ⟨hgt, hneg'⟩⟩)
    refine ⟨q, ?_⟩
    have hmap : halfArcCollarMap C s0 Pmin Γ hΓmem
        (q.1, ⟨q.2.1, mem_Ioo_neg_of_mem_Ioo_neg q.2.2⟩) = x := by
      exact halfArcCollarMap_coord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hx⟩
    simpa [halfArcCollarNegHalf, q] using hmap

lemma isPreconnected_halfArcCollarPosHalf
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (hΓcont : Continuous Γ) :
    IsPreconnected (halfArcCollarPosHalf C s0 Pmin Γ hΓmem) := by
  have : PreconnectedSpace (Set.Ioo (0 : ℝ) (halfArcCollarEta C s0)) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  have hdom : IsPreconnected
      (Set.univ : Set (AddCircle Pmin × Set.Ioo (0 : ℝ) (halfArcCollarEta C s0))) :=
    isPreconnected_univ
  have hmap := continuous_halfArcCollarPosHalfMap C s0 Pmin Γ hΓmem hΓcont
  have himg := hdom.image
    (fun p : AddCircle Pmin × Set.Ioo (0 : ℝ) (halfArcCollarEta C s0) =>
      halfArcCollarMap C s0 Pmin Γ hΓmem
        (p.1, ⟨p.2.1, mem_Ioo_neg_of_mem_Ioo_pos p.2.2⟩))
    hmap.continuousOn
  simpa [halfArcCollarPosHalf, Set.image_univ] using himg

lemma isPreconnected_halfArcCollarNegHalf
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (hΓcont : Continuous Γ) :
    IsPreconnected (halfArcCollarNegHalf C s0 Pmin Γ hΓmem) := by
  have : PreconnectedSpace (Set.Ioo (-(halfArcCollarEta C s0)) (0 : ℝ)) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  have hdom : IsPreconnected (Set.univ : Set (AddCircle Pmin ×
      Set.Ioo (-(halfArcCollarEta C s0)) (0 : ℝ))) := isPreconnected_univ
  have hmap := continuous_halfArcCollarNegHalfMap C s0 Pmin Γ hΓmem hΓcont
  have himg := hdom.image
    (fun p : AddCircle Pmin × Set.Ioo (-(halfArcCollarEta C s0)) (0 : ℝ) =>
      halfArcCollarMap C s0 Pmin Γ hΓmem
        (p.1, ⟨p.2.1, mem_Ioo_neg_of_mem_Ioo_neg p.2.2⟩))
    hmap.continuousOn
  simpa [halfArcCollarNegHalf, Set.image_univ] using himg

end CollarHalves

/-- The connected component of the complement of the level circle containing the positive
collar endpoint. -/
noncomputable def collarPosComponent
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (z : AddCircle Pmin) : Set X :=
  connectedComponentIn (Set.range Γ)ᶜ
    (halfArcCollarPosPoint C s0 Pmin Γ hΓmem z)

/-- The connected component of the complement of the level circle containing the negative
collar endpoint. -/
noncomputable def collarNegComponent
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (z : AddCircle Pmin) : Set X :=
  connectedComponentIn (Set.range Γ)ᶜ
    (halfArcCollarNegPoint C s0 Pmin Γ hΓmem z)

lemma isOpen_compl_range_of_levelCircle
    {X : Type*} [TopologicalSpace X] [T2Space X] {Pmin : ℝ}
    [Fact (0 < Pmin)] {Γ : AddCircle Pmin → X} (hΓcont : Continuous Γ) :
    IsOpen (Set.range Γ)ᶜ :=
  (isCompact_range hΓcont).isClosed.isOpen_compl

lemma halfArcCollarRange_diff_range_subset_halves
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    {x : X} (hxU : x ∈ halfArcCollarRange C s0 Pmin Γ hΓmem)
    (hxr : x ∉ Set.range Γ) :
    x ∈ halfArcCollarPosHalf C s0 Pmin Γ hΓmem ∨
      x ∈ halfArcCollarNegHalf C s0 Pmin Γ hΓmem := by
  have hSne : halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen ⟨x, hxU⟩ ≠ 0 := by
    intro hS
    exact hxr ((halfArcCollarS_eq_zero_iff C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      ⟨x, hxU⟩).mp hS)
  rcases lt_or_gt_of_ne hSne with hneg | hpos
  · right
    exact (mem_halfArcCollarNegHalf_iff C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen x).mpr
      ⟨hxU, hneg⟩
  · left
    exact (mem_halfArcCollarPosHalf_iff C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen x).mpr
      ⟨hxU, hpos⟩

lemma halfArcCollarPosHalf_subset_compl_range
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ) :
    halfArcCollarPosHalf C s0 Pmin Γ hΓmem ⊆ (Set.range Γ)ᶜ := by
  intro x hx hxr
  rcases (mem_halfArcCollarPosHalf_iff C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen x).mp hx
    with ⟨hxU, hpos⟩
  have hzero := (halfArcCollarS_eq_zero_iff C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
    ⟨x, hxU⟩).mpr hxr
  linarith

lemma halfArcCollarNegHalf_subset_compl_range
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ) :
    halfArcCollarNegHalf C s0 Pmin Γ hΓmem ⊆ (Set.range Γ)ᶜ := by
  intro x hx hxr
  rcases (mem_halfArcCollarNegHalf_iff C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen x).mp hx
    with ⟨hxU, hneg⟩
  have hzero := (halfArcCollarS_eq_zero_iff C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
    ⟨x, hxU⟩).mpr hxr
  linarith

lemma halfArcCollarPosPoint_mem_posHalf
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ) (z : AddCircle Pmin) :
    halfArcCollarPosPoint C s0 Pmin Γ hΓmem z ∈
      halfArcCollarPosHalf C s0 Pmin Γ hΓmem := by
  refine (mem_halfArcCollarPosHalf_iff C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen _).mpr
    ⟨halfArcCollarPosPoint_mem C s0 Pmin Γ hΓmem z, ?_⟩
  rw [halfArcCollarPosPoint_S C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen z]
  have hη := halfArcCollarEta_pos C s0
  linarith

lemma halfArcCollarNegPoint_mem_negHalf
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ) (z : AddCircle Pmin) :
    halfArcCollarNegPoint C s0 Pmin Γ hΓmem z ∈
      halfArcCollarNegHalf C s0 Pmin Γ hΓmem := by
  refine (mem_halfArcCollarNegHalf_iff C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen _).mpr
    ⟨halfArcCollarNegPoint_mem C s0 Pmin Γ hΓmem z, ?_⟩
  rw [halfArcCollarNegPoint_S C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen z]
  have hη := halfArcCollarEta_pos C s0
  linarith

/-- In a locally path-connected space, two points of an open set lie in the same connected
component iff they are joined by a path in that set. -/
lemma joinedIn_iff_mem_connectedComponentIn
    {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {F : Set X} (hF : IsOpen F) {x y : X} :
    JoinedIn F x y ↔ y ∈ connectedComponentIn F x := by
  constructor
  · rintro ⟨γ, hγ⟩
    have hpre : IsPreconnected (Set.range γ) := isPreconnected_range γ.continuous
    have hsub : Set.range γ ⊆ F := by
      rintro _ ⟨t, rfl⟩
      exact hγ t
    have hx' : x ∈ Set.range γ := ⟨0, γ.source⟩
    have hy' : y ∈ Set.range γ := ⟨1, γ.target⟩
    exact hpre.subset_connectedComponentIn hx' hsub hy'
  · intro hy
    have hxF : x ∈ F := connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩
    have hconn : IsConnected (connectedComponentIn F x) :=
      isConnected_connectedComponentIn_iff.mpr hxF
    have hopen : IsOpen (connectedComponentIn F x) := hF.connectedComponentIn
    have hpc : IsPathConnected (connectedComponentIn F x) :=
      (hopen.isConnected_iff_isPathConnected).mp hconn
    have hjoin : JoinedIn (connectedComponentIn F x) x y :=
      hpc.joinedIn x (mem_connectedComponentIn hxF) y hy
    exact hjoin.mono (connectedComponentIn_subset F x)

/-- The complement of an embedded regular level circle is the disjoint union of the
connected components of the positive and negative collar endpoints. -/
theorem collar_component_separation
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X] [LocallyPathConnectedSpace X]
    [SimplyConnectedSpace X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    (z : AddCircle Pmin) :
    (Set.range Γ)ᶜ =
        collarPosComponent C s0 Pmin Γ hΓmem z ∪
          collarNegComponent C s0 Pmin Γ hΓmem z ∧
      Disjoint (collarPosComponent C s0 Pmin Γ hΓmem z)
        (collarNegComponent C s0 Pmin Γ hΓmem z) := by
  classical
  let F : Set X := (Set.range Γ)ᶜ
  let posPt : X := halfArcCollarPosPoint C s0 Pmin Γ hΓmem z
  let negPt : X := halfArcCollarNegPoint C s0 Pmin Γ hΓmem z
  let A : Set X := collarPosComponent C s0 Pmin Γ hΓmem z
  let B : Set X := collarNegComponent C s0 Pmin Γ hΓmem z
  have hFopen : IsOpen F := isOpen_compl_range_of_levelCircle hΓcont
  have hposF : posPt ∈ F := by
    have hp : posPt ∈ halfArcCollarPosHalf C s0 Pmin Γ hΓmem :=
      halfArcCollarPosPoint_mem_posHalf C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen z
    exact (halfArcCollarPosHalf_subset_compl_range C s0 Pmin Γ hΓmem hΓcont hΓinj
      hΓopen) hp
  have hnegF : negPt ∈ F := by
    have hn : negPt ∈ halfArcCollarNegHalf C s0 Pmin Γ hΓmem :=
      halfArcCollarNegPoint_mem_negHalf C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen z
    exact (halfArcCollarNegHalf_subset_compl_range C s0 Pmin Γ hΓmem hΓcont hΓinj
      hΓopen) hn
  have hU0_open : IsOpen (halfArcCollarRange C s0 Pmin Γ hΓmem) :=
    (halfArcCollarMap_isOpenEmbedding C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen).isOpen_range
  -- Every component of `F` meets the collar range.
  have hcomponent_meets_collar : ∀ x ∈ F, ∃ y ∈ connectedComponentIn F x,
      y ∈ halfArcCollarRange C s0 Pmin Γ hΓmem := by
    intro x hxF
    let Cx : Set X := connectedComponentIn F x
    have hCxpre : IsPreconnected Cx := isPreconnected_connectedComponentIn
    have hCxopen : IsOpen Cx := hFopen.connectedComponentIn
    have hxCx : x ∈ Cx := mem_connectedComponentIn hxF
    have hclosure_meets : (closure Cx ∩ Set.range Γ).Nonempty := by
      by_contra hdisj
      have hclsubF : closure Cx ⊆ F := by
        intro y hy hyr
        exact hdisj ⟨y, hy, hyr⟩
      have hclsubCx : closure Cx ⊆ Cx :=
        hCxpre.closure.subset_connectedComponentIn (subset_closure hxCx) hclsubF
      have hCxclosed : IsClosed Cx := by
        rw [← closure_eq_iff_isClosed]
        exact subset_antisymm hclsubCx subset_closure
      have hCxproper : Cx ≠ Set.univ := by
        intro htop
        have hmem : Γ 0 ∈ Cx := by
          rw [htop]
          trivial
        exact (connectedComponentIn_subset F x hmem) ⟨0, rfl⟩
      rcases isPreconnected_univ.subset_or_subset hCxopen hCxclosed.isOpen_compl
        disjoint_compl_right (by simp) with h | h
      · have hCxuniv : Cx = Set.univ := by
          ext y
          exact ⟨fun _ => trivial, fun _ => h trivial⟩
        exact hCxproper hCxuniv
      · exact (h trivial) hxCx
    rcases hclosure_meets with ⟨y, hycl, hyΓ⟩
    have hyU : y ∈ halfArcCollarRange C s0 Pmin Γ hΓmem :=
      range_subset_halfArcCollarRange C s0 Pmin Γ hΓmem hyΓ
    have hnhds : halfArcCollarRange C s0 Pmin Γ hΓmem ∈ 𝓝 y :=
      hU0_open.mem_nhds hyU
    obtain ⟨z', hz'U, hz'Cx⟩ := mem_closure_iff_nhds.mp hycl _ hnhds
    exact ⟨z', hz'Cx, hz'U⟩
  have hcover : F ⊆ A ∪ B := by
    intro x hxF
    let Cx : Set X := connectedComponentIn F x
    have hxCx : x ∈ Cx := mem_connectedComponentIn hxF
    obtain ⟨y, hyCx, hyU⟩ := hcomponent_meets_collar x hxF
    have hyF : y ∈ F := connectedComponentIn_subset F x hyCx
    have hyr : y ∉ Set.range Γ := hyF
    rcases halfArcCollarRange_diff_range_subset_halves C s0 Pmin Γ hΓmem hΓcont
      hΓinj hΓopen hyU hyr with hypos | hyneg
    · left
      have hpos_sub : halfArcCollarPosHalf C s0 Pmin Γ hΓmem ⊆ A := by
        refine (isPreconnected_halfArcCollarPosHalf C s0 Pmin Γ hΓmem hΓcont).subset_connectedComponentIn
          (halfArcCollarPosPoint_mem_posHalf C s0 Pmin Γ hΓmem hΓcont hΓinj
            hΓopen z) ?_
        exact halfArcCollarPosHalf_subset_compl_range C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      have hyA : y ∈ A := hpos_sub hypos
      have hCxEqA : Cx = A :=
        (connectedComponentIn_eq hyCx).trans (connectedComponentIn_eq hyA).symm
      exact hCxEqA ▸ hxCx
    · right
      have hneg_sub : halfArcCollarNegHalf C s0 Pmin Γ hΓmem ⊆ B := by
        refine (isPreconnected_halfArcCollarNegHalf C s0 Pmin Γ hΓmem hΓcont).subset_connectedComponentIn
          (halfArcCollarNegPoint_mem_negHalf C s0 Pmin Γ hΓmem hΓcont hΓinj
            hΓopen z) ?_
        exact halfArcCollarNegHalf_subset_compl_range C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      have hyB : y ∈ B := hneg_sub hyneg
      have hCxEqB : Cx = B :=
        (connectedComponentIn_eq hyCx).trans (connectedComponentIn_eq hyB).symm
      exact hCxEqB ▸ hxCx
  have hunion : F = A ∪ B := by
    apply subset_antisymm hcover
    rintro x (hx | hx)
    · exact connectedComponentIn_subset F posPt hx
    · exact connectedComponentIn_subset F negPt hx
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro y hyA hyB
    have hAeq : A = connectedComponentIn F y := connectedComponentIn_eq hyA
    have hBeq : B = connectedComponentIn F y := connectedComponentIn_eq hyB
    have hAB : A = B := hAeq.trans hBeq.symm
    have hposB : posPt ∈ B := hAB ▸ mem_connectedComponentIn hposF
    have hjoined : JoinedIn F negPt posPt :=
      (joinedIn_iff_mem_connectedComponentIn hFopen).mpr hposB
    exact not_joinedIn_compl_range_collar_ends C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen z
      hjoined
  refine ⟨?_, ?_⟩
  · simpa [F, A, B] using hunion
  · simpa [A, B] using hdisj

/-- Any preconnected subset of the complement containing the positive collar endpoint is
contained in the positive collar component. -/
lemma preconnected_subset_collarPosComponent
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (z : AddCircle Pmin)
    {S : Set X} (hSpre : IsPreconnected S)
    (hpos : halfArcCollarPosPoint C s0 Pmin Γ hΓmem z ∈ S)
    (hSsub : S ⊆ (Set.range Γ)ᶜ) :
    S ⊆ collarPosComponent C s0 Pmin Γ hΓmem z :=
  hSpre.subset_connectedComponentIn hpos hSsub

/-- If a set `T` lies in the complement and the component of `T` through the negative
collar endpoint has non-compact closure, then the negative collar component is
unbounded. -/
lemma not_isCompact_closure_collarNegComponent
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (z : AddCircle Pmin)
    {T : Set X} (hTneg : halfArcCollarNegPoint C s0 Pmin Γ hΓmem z ∈ T)
    (hTsub : T ⊆ (Set.range Γ)ᶜ)
    (hunbounded : ¬ IsCompact (closure (connectedComponentIn T
      (halfArcCollarNegPoint C s0 Pmin Γ hΓmem z)))) :
    ¬ IsCompact (closure (collarNegComponent C s0 Pmin Γ hΓmem z)) := by
  intro hcomp
  have hCySub : connectedComponentIn T (halfArcCollarNegPoint C s0 Pmin Γ hΓmem z) ⊆
      collarNegComponent C s0 Pmin Γ hΓmem z :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hTneg)
      ((connectedComponentIn_subset T _).trans hTsub)
  have hclsub : closure (connectedComponentIn T
      (halfArcCollarNegPoint C s0 Pmin Γ hΓmem z)) ⊆
      closure (collarNegComponent C s0 Pmin Γ hΓmem z) := closure_mono hCySub
  exact hunbounded (hcomp.of_isClosed_subset isClosed_closure hclsub)

/-- Separation theorem with a preconnected set on the positive side and an unbounded set
on the negative side. -/
theorem collar_separation_with_sets
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X] [LocallyPathConnectedSpace X]
    [SimplyConnectedSpace X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    (z : AddCircle Pmin)
    {S T : Set X}
    (hSpre : IsPreconnected S)
    (hSpos : halfArcCollarPosPoint C s0 Pmin Γ hΓmem z ∈ S)
    (hSsub : S ⊆ (Set.range Γ)ᶜ)
    (hTneg : halfArcCollarNegPoint C s0 Pmin Γ hΓmem z ∈ T)
    (hTsub : T ⊆ (Set.range Γ)ᶜ)
    (hTunbounded : ¬ IsCompact (closure (connectedComponentIn T
      (halfArcCollarNegPoint C s0 Pmin Γ hΓmem z)))) :
    (Set.range Γ)ᶜ =
        collarPosComponent C s0 Pmin Γ hΓmem z ∪
          collarNegComponent C s0 Pmin Γ hΓmem z ∧
      Disjoint (collarPosComponent C s0 Pmin Γ hΓmem z)
        (collarNegComponent C s0 Pmin Γ hΓmem z) ∧
      S ⊆ collarPosComponent C s0 Pmin Γ hΓmem z ∧
      ¬ IsCompact (closure (collarNegComponent C s0 Pmin Γ hΓmem z)) := by
  obtain ⟨hunion, hdisj⟩ := collar_component_separation C s0 Pmin Γ hΓmem hΓcont
    hΓinj hΓopen z
  exact ⟨hunion, hdisj,
    preconnected_subset_collarPosComponent C s0 Pmin Γ hΓmem z hSpre hSpos hSsub,
    not_isCompact_closure_collarNegComponent C s0 Pmin Γ hΓmem z hTneg hTsub
      hTunbounded⟩

end RiemannSurface


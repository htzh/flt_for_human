/-
# Topology of regular level sets of the Green function

This module continues Step 3 of the exhaustion-splitting plan.  It packages the
holomorphic local regular-level coordinates of `RegularLevelSet.lean` into global
level arcs and records the exact translation law on overlaps: two holomorphic
primitives of `G` have a purely imaginary constant difference on every connected
component of their common domain.  The exact translation law is the input to the
finite gluing of the regular level set into embedded circles.
-/
module

public import Reserve.RiemannSurface.RegularLevelSet
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Reserve.RiemannSurface.CocycleTransport

@[expose] public section

set_option autoImplicit false

open scoped Topology Manifold ContDiff InnerProductSpace
open Filter Complex Metric Real Set

noncomputable section

namespace RiemannSurface

/-- Two complex-differentiable functions with the same real part have a difference which
is constant on each connected component of their common open domain. -/
lemma mdiff_sub_eq_const_of_re_eq_on_connectedComponentIn
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {φ ψ : X → ℂ}
    (hφ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ U)
    (hψ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ψ V)
    (hre : ∀ x ∈ U ∩ V, (ψ x).re = (φ x).re)
    {p : X} (hp : p ∈ U ∩ V) :
    ∃ c : ℝ, ∀ x ∈ connectedComponentIn (U ∩ V) p,
      ψ x = φ x + (c : ℂ) * Complex.I := by
  classical
  let W : Set X := U ∩ V
  let A : X → ℂ := fun x => ψ x - φ x
  have hloc : ∀ x ∈ W, ∃ B : Set X, IsOpen B ∧ x ∈ B ∧ B ⊆ W ∧
      ∀ y ∈ B, A y = A x := by
    intro x hx
    have hWopen : IsOpen W := hU.inter hV
    let e : OpenPartialHomeomorph X ℂ := chartAt ℂ x
    let e' := extChartAt 𝓘(ℂ) x
    let s : Set X := W ∩ e.source
    have hssub : s ⊆ e.source := inter_subset_right
    have hssub' : s ⊆ e'.source := by
      rw [extChartAt_source]
      exact hssub
    have hsopen : IsOpen s := hWopen.inter e.open_source
    have hx_s : x ∈ s := ⟨hx, mem_chart_source ℂ x⟩
    have hx_s' : x ∈ e'.source := hssub' hx_s
    have hchart : ∀ y, e' y = e y := by
      intro y
      simp [e, e']
    have himg_eq : e' '' s = e '' s := by
      apply Set.image_congr
      intro y hy
      exact hchart y
    have himgopen : IsOpen (e' '' s) := by
      rw [himg_eq]
      exact e.isOpen_image_of_subset_source hsopen hssub
    obtain ⟨r, hr, hball_sub⟩ :=
      Metric.isOpen_iff.mp himgopen (e' x) ⟨x, hx_s, rfl⟩
    let T : Set ℂ := Metric.ball (e' x) r
    have hTsub : T ⊆ e' '' s := hball_sub
    have hTtarget : T ⊆ e.target := by
      intro w hw
      rcases hTsub hw with ⟨y, hy, rfl⟩
      rw [hchart y]
      exact e.map_source hy.2
    have hψs : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ψ s :=
      hψ.mono (fun y hy => hy.1.2)
    have hφs : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ s :=
      hφ.mono (fun y hy => hy.1.1)
    have hmdiff : ∀ {f : X → ℂ}, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f s →
        DifferentiableOn ℂ (fun w => f (e'.symm w)) (e' '' s) := by
      intro f hf
      have h := (mdifferentiableOn_iff_of_subset_source' (I := 𝓘(ℂ)) (I' := 𝓘(ℂ))
        (H := ℂ) (H' := ℂ) (x := x) (y := 0) hssub'
        (by intro y hy; simp [chartAt_self_eq])).mp hf
      simpa [e', extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_def,
        chartAt_self_eq] using h
    have hψdiff : DifferentiableOn ℂ (fun w => ψ (e'.symm w)) (e' '' s) := hmdiff hψs
    have hφdiff : DifferentiableOn ℂ (fun w => φ (e'.symm w)) (e' '' s) := hmdiff hφs
    have hAdiff : DifferentiableOn ℂ (fun w => ψ (e'.symm w) - φ (e'.symm w)) T :=
      (hψdiff.sub hφdiff).mono hTsub
    have hre0 : ∀ w ∈ T, (ψ (e'.symm w) - φ (e'.symm w)).re = 0 := by
      intro w hw
      rcases hTsub hw with ⟨y, hy, rfl⟩
      have hleft : e'.symm (e' y) = y := e'.left_inv (hssub' hy)
      rw [hleft, Complex.sub_re, hre y hy.1, sub_self]
    have hTopen : IsOpen T := Metric.isOpen_ball
    have hTconn : IsConnected T := isConnected_ball hr
    obtain ⟨c0, hc0⟩ := AnalyticOnNhd.eq_const_of_re_eq_const
      (hAdiff.analyticOnNhd hTopen) hre0 hTopen hTconn
    let B : Set X := e.symm '' T
    have hBopen : IsOpen B := e.symm.isOpen_image_of_subset_source hTopen hTtarget
    have hxB : x ∈ B := ⟨e' x, Metric.mem_ball_self hr, by
      rw [show e' x = e x from hchart x]
      exact e.left_inv (mem_chart_source ℂ x)⟩
    have hBsubW : B ⊆ W := by
      intro y hy
      rcases hy with ⟨w, hw, rfl⟩
      rcases hTsub hw with ⟨z, hz, hzw⟩
      rw [← hzw, hchart z]
      rw [e.left_inv hz.2]
      exact hz.1
    have hsymm_eq : ∀ w ∈ T, e.symm w = e'.symm w := by
      intro w hw
      rcases hTsub hw with ⟨z, hz, hzw⟩
      rw [← hzw, hchart z]
      rw [e.left_inv hz.2]
      rw [← hchart z]
      exact (e'.left_inv (hssub' hz)).symm
    refine ⟨B, hBopen, hxB, hBsubW, ?_⟩
    intro y hy
    rcases hy with ⟨w, hw, rfl⟩
    have hAdiffval := hc0 w hw
    have hxval := hc0 (e' x) (Metric.mem_ball_self hr)
    rw [hsymm_eq w hw]
    calc ψ (e'.symm w) - φ (e'.symm w) = c0 := hAdiffval
      _ = ψ (e'.symm (e' x)) - φ (e'.symm (e' x)) := hxval.symm
      _ = ψ x - φ x := by rw [e'.left_inv hx_s']
  let S : Set X := {x ∈ W | A x = A p}
  have hSopen : IsOpen S := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    intro x hx
    rcases hx with ⟨hxW, hxA⟩
    obtain ⟨B, hBopen, hxB, hBW, hBconst⟩ := hloc x hxW
    refine ⟨B, ?_, hBopen, hxB⟩
    intro y hy
    exact ⟨hBW hy, by rw [hBconst y hy, hxA]⟩
  have hWSubopen : IsOpen (W \ S) := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    intro x hx
    rcases hx with ⟨hxW, hxNotS⟩
    obtain ⟨B, hBopen, hxB, hBW, hBconst⟩ := hloc x hxW
    refine ⟨B, ?_, hBopen, hxB⟩
    intro y hy
    refine ⟨hBW hy, ?_⟩
    intro hyS
    apply hxNotS
    exact ⟨hxW, by rw [← hBconst y hy]; exact hyS.2⟩
  have hpC : p ∈ connectedComponentIn W p := mem_connectedComponentIn hp
  have hCsub : connectedComponentIn W p ⊆ W := connectedComponentIn_subset W p
  have hCpre : IsPreconnected (connectedComponentIn W p) :=
    isPreconnected_connectedComponentIn
  have hpS : p ∈ S := ⟨hp, rfl⟩
  have hCS : connectedComponentIn W p ⊆ S := by
    intro x hxC
    by_contra hxS
    have hxWS : x ∈ W \ S := ⟨hCsub hxC, hxS⟩
    have hmeetS : (connectedComponentIn W p ∩ S).Nonempty := ⟨p, hpC, hpS⟩
    have hmeetWS : (connectedComponentIn W p ∩ (W \ S)).Nonempty := ⟨x, hxC, hxWS⟩
    have hcover : connectedComponentIn W p ⊆ S ∪ (W \ S) := by
      intro y hy
      by_cases hyS : y ∈ S
      · exact Or.inl hyS
      · exact Or.inr ⟨hCsub hy, hyS⟩
    obtain ⟨z, hzC, hzBoth⟩ :=
      hCpre S (W \ S) hSopen hWSubopen hcover hmeetS hmeetWS
    exact hzBoth.2.2 hzBoth.1
  refine ⟨(A p).im, ?_⟩
  intro x hxC
  have hxA : A x = A p := (hCS hxC).2
  have hre0 : (A p).re = 0 := by
    have hp' := hre p hp
    simp [A, Complex.sub_re, hp']
  have hpure : A p = ((A p).im : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.mul_re, hre0]
    · simp [Complex.mul_im]
  calc ψ x = φ x + A x := by simp [A]
    _ = φ x + A p := by rw [hxA]
    _ = φ x + ((A p).im : ℂ) * Complex.I := by
      exact congrArg (fun z : ℂ => φ x + z) hpure

/-- Two regular-level local coordinates differ by an exact real translation on every
connected component of their overlap: the difference is a purely imaginary constant, so
the level-line coordinate transforms as `t ↦ t + c` with orientation `+1`. -/
theorem regularLevel_localCoordinate_translation
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {G : X → ℝ} {ε : ℝ}
    {q₁ q₂ : X} {φ₁ φ₂ : OpenPartialHomeomorph X ℂ} {δ₁ δ₂ : ℝ}
    (h₁ : IsRegularLevelLocalCoordinate G ε q₁ φ₁ δ₁)
    (h₂ : IsRegularLevelLocalCoordinate G ε q₂ φ₂ δ₂)
    {p : X} (hp : p ∈ φ₁.source ∩ φ₂.source) :
    ∃ c : ℝ, ∀ x ∈ connectedComponentIn (φ₁.source ∩ φ₂.source) p,
      φ₂ x = φ₁ x + (c : ℂ) * Complex.I := by
  have hφ₁ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (φ₁ : X → ℂ) φ₁.source := h₁.2.2.2.2.2.2.2
  have hφ₂ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (φ₂ : X → ℂ) φ₂.source := h₂.2.2.2.2.2.2.2
  have hre : ∀ x ∈ φ₁.source ∩ φ₂.source, (φ₂ x).re = (φ₁ x).re := by
    intro x hx
    calc (φ₂ x).re = G x := (h₂.2.2.2.2.1 x hx.2).symm
      _ = (φ₁ x).re := h₁.2.2.2.2.1 x hx.1
  exact mdiff_sub_eq_const_of_re_eq_on_connectedComponentIn
    φ₁.open_source φ₂.open_source hφ₁ hφ₂ hre hp

/-- The point of the level `G = ε` whose local coordinate is `ε + t * I`. -/
noncomputable def regularLevelArc {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (φ : OpenPartialHomeomorph X ℂ) (ε t : ℝ) : X :=
  φ.symm ((ε : ℂ) + (t : ℂ) * Complex.I)

/-- The parameter interval of a regular-level box with centre coordinate `c = φ q` and
radius `δ`. -/
def regularLevelInterval (c : ℂ) (δ : ℝ) : Set ℝ :=
  {t | |t - c.im| < δ}

/-- Membership of a point on the vertical line through `ε` in a coordinate ball. -/
lemma mem_ball_level_line {c : ℂ} {ε t δ : ℝ} (hc : c.re = ε) :
    (ε : ℂ) + (t : ℂ) * Complex.I ∈ Metric.ball c δ ↔ |t - c.im| < δ := by
  rw [Metric.mem_ball, Complex.dist_eq]
  have hc' : c = (ε : ℂ) + (c.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hc]
  have hdiff : (ε : ℂ) + (t : ℂ) * Complex.I - ((ε : ℂ) + (c.im : ℂ) * Complex.I)
      = ((t - c.im : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hc', hdiff, norm_mul, Complex.norm_I, mul_one, norm_real, Real.norm_eq_abs]
  simp [Complex.add_im, Complex.mul_im]

lemma regularLevelArc_mem_ball
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {G : X → ℝ} {ε : ℝ} {q : X} {φ : OpenPartialHomeomorph X ℂ} {δ : ℝ}
    (h : IsRegularLevelLocalCoordinate G ε q φ δ) {t : ℝ}
    (ht : t ∈ regularLevelInterval (φ q) δ) :
    (ε : ℂ) + (t : ℂ) * Complex.I ∈ Metric.ball (φ q) δ := by
  exact (mem_ball_level_line h.2.2.1).mpr ht

lemma regularLevelArc_coord
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {G : X → ℝ} {ε : ℝ} {q : X} {φ : OpenPartialHomeomorph X ℂ} {δ : ℝ}
    (h : IsRegularLevelLocalCoordinate G ε q φ δ) {t : ℝ}
    (ht : t ∈ regularLevelInterval (φ q) δ) :
    φ (regularLevelArc φ ε t) = (ε : ℂ) + (t : ℂ) * Complex.I := by
  exact φ.right_inv (h.2.2.2.1 (regularLevelArc_mem_ball h ht))

lemma regularLevelArc_mem_source
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {G : X → ℝ} {ε : ℝ} {q : X} {φ : OpenPartialHomeomorph X ℂ} {δ : ℝ}
    (h : IsRegularLevelLocalCoordinate G ε q φ δ) {t : ℝ}
    (ht : t ∈ regularLevelInterval (φ q) δ) :
    regularLevelArc φ ε t ∈ φ.source :=
  φ.map_target (h.2.2.2.1 (regularLevelArc_mem_ball h ht))

lemma regularLevelArc_G
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {G : X → ℝ} {ε : ℝ} {q : X} {φ : OpenPartialHomeomorph X ℂ} {δ : ℝ}
    (h : IsRegularLevelLocalCoordinate G ε q φ δ) {t : ℝ}
    (ht : t ∈ regularLevelInterval (φ q) δ) :
    G (regularLevelArc φ ε t) = ε := by
  have hsrc := regularLevelArc_mem_source h ht
  have hcoord := regularLevelArc_coord h ht
  rw [h.2.2.2.2.1 _ hsrc, hcoord]
  simp

lemma regularLevelArc_injective
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {G : X → ℝ} {ε : ℝ} {q : X} {φ : OpenPartialHomeomorph X ℂ} {δ : ℝ}
    (h : IsRegularLevelLocalCoordinate G ε q φ δ) :
    Set.InjOn (regularLevelArc φ ε) (regularLevelInterval (φ q) δ) := by
  intro t ht s hs hts
  have hcoordt := regularLevelArc_coord h ht
  have hcoords := regularLevelArc_coord h hs
  have hcomplex : (ε : ℂ) + (t : ℂ) * Complex.I = (ε : ℂ) + (s : ℂ) * Complex.I := by
    rw [← hcoordt, ← hcoords, hts]
  have him := congrArg Complex.im hcomplex
  simpa [Complex.add_im, Complex.mul_im] using him

lemma regularLevelArc_eq_of_mem_source
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {G : X → ℝ} {ε : ℝ} {q : X} {φ : OpenPartialHomeomorph X ℂ} {δ : ℝ}
    (h : IsRegularLevelLocalCoordinate G ε q φ δ) {x : X}
    (hx : x ∈ φ.source) (hGx : G x = ε) :
    regularLevelArc φ ε ((φ x).im) = x := by
  have hxre : (φ x).re = ε := by
    rw [← h.2.2.2.2.1 x hx, hGx]
  have hxcoord : φ x = (ε : ℂ) + ((φ x).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hxre]
  change φ.symm ((ε : ℂ) + ((φ x).im : ℂ) * Complex.I) = x
  rw [← hxcoord]
  exact φ.left_inv hx


/-- A finite cover of a regular level set by local holomorphic level arcs, indexed by a
finite set of centre points. -/
structure IsFiniteRegularLevelArcCover
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    (G : X → ℝ) (ε : ℝ) (L : Set X) where
  centers : Finset X
  φ : X → OpenPartialHomeomorph X ℂ
  δ : X → ℝ
  isCoord : ∀ q ∈ centers, IsRegularLevelLocalCoordinate G ε q (φ q) (δ q)
  cover : ∀ x ∈ L, ∃ q ∈ centers, ∃ t ∈ regularLevelInterval (φ q q) (δ q),
    x = regularLevelArc (φ q) ε t


/-- The transition between two regular-level coordinates on an overlap component is an
exact translation in the level coordinate: on the image of the component under `φ₁`,
`φ₂` sends `w` to `w + c * I`. -/
theorem regularLevel_localCoordinate_translation_image
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {G : X → ℝ} {ε : ℝ}
    {q₁ q₂ : X} {φ₁ φ₂ : OpenPartialHomeomorph X ℂ} {δ₁ δ₂ : ℝ}
    (h₁ : IsRegularLevelLocalCoordinate G ε q₁ φ₁ δ₁)
    (h₂ : IsRegularLevelLocalCoordinate G ε q₂ φ₂ δ₂)
    {p : X} (hp : p ∈ φ₁.source ∩ φ₂.source) :
    ∃ c : ℝ, ∀ x ∈ connectedComponentIn (φ₁.source ∩ φ₂.source) p,
      φ₂ (φ₁.symm (φ₁ x)) = φ₁ x + (c : ℂ) * Complex.I := by
  obtain ⟨c, hc⟩ := regularLevel_localCoordinate_translation h₁ h₂ hp
  refine ⟨c, ?_⟩
  intro x hx
  have hsrc : x ∈ φ₁.source := (connectedComponentIn_subset _ _ hx).1
  rw [φ₁.left_inv hsrc]
  exact hc x hx

/-- The imaginary level coordinate transforms by the same additive shift on an overlap
component, so the orientation is `+1`. -/
theorem regularLevel_localCoordinate_translation_im
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {G : X → ℝ} {ε : ℝ}
    {q₁ q₂ : X} {φ₁ φ₂ : OpenPartialHomeomorph X ℂ} {δ₁ δ₂ : ℝ}
    (h₁ : IsRegularLevelLocalCoordinate G ε q₁ φ₁ δ₁)
    (h₂ : IsRegularLevelLocalCoordinate G ε q₂ φ₂ δ₂)
    {p : X} (hp : p ∈ φ₁.source ∩ φ₂.source) :
    ∃ c : ℝ, ∀ x ∈ connectedComponentIn (φ₁.source ∩ φ₂.source) p,
      (φ₂ x).im = (φ₁ x).im + c := by
  obtain ⟨c, hc⟩ := regularLevel_localCoordinate_translation h₁ h₂ hp
  refine ⟨c, ?_⟩
  intro x hx
  have h := hc x hx
  rw [h]
  simp

lemma regularLevel_localCoordinate_translation_im_order
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {G : X → ℝ} {ε : ℝ}
    {q₁ q₂ : X} {φ₁ φ₂ : OpenPartialHomeomorph X ℂ} {δ₁ δ₂ : ℝ}
    (h₁ : IsRegularLevelLocalCoordinate G ε q₁ φ₁ δ₁)
    (h₂ : IsRegularLevelLocalCoordinate G ε q₂ φ₂ δ₂)
    {p x y : X} (hp : p ∈ φ₁.source ∩ φ₂.source)
    (hx : x ∈ connectedComponentIn (φ₁.source ∩ φ₂.source) p)
    (hy : y ∈ connectedComponentIn (φ₁.source ∩ φ₂.source) p) :
    ((φ₁ x).im < (φ₁ y).im ↔ (φ₂ x).im < (φ₂ y).im) ∧
      ((φ₁ x).im = (φ₁ y).im ↔ (φ₂ x).im = (φ₂ y).im) := by
  obtain ⟨c, hc⟩ := regularLevel_localCoordinate_translation_im h₁ h₂ hp
  rw [hc x hx, hc y hy]
  constructor <;> constructor <;> intro h <;> linarith


/-- A continuous periodic parametrization of a regular level set, injective up to integer
periods, factors through an embedded circle `AddCircle P`. -/
theorem isEmbedding_circle_of_periodic_levelArc
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {G : X → ℝ} {ε P : ℝ} (hP : 0 < P)
    (γ : ℝ → X) (hcont : Continuous γ)
    (hlevel : ∀ t, G (γ t) = ε)
    (hper : ∀ t, γ (t + P) = γ t)
    (hinj : ∀ t s, γ t = γ s → ∃ k : ℤ, t - s = (k : ℝ) * P) :
    ∃ Γ : AddCircle P → X,
      Function.Injective Γ ∧ Continuous Γ ∧
      (∀ z, G (Γ z) = ε) ∧ Set.range Γ = Set.range γ := by
  have : Fact (0 < P) := ⟨hP⟩
  have hper' : Function.Periodic γ P := hper
  let Γ : AddCircle P → X := hper'.lift
  have hΓ_coe : ∀ t : ℝ, Γ (t : AddCircle P) = γ t := fun t => hper'.lift_coe t
  have hΓ_val : ∀ z : AddCircle P,
      Γ z = γ ((AddCircle.equivIco P 0 z).1) := by
    intro z
    have hz : (((AddCircle.equivIco P 0 z).1 : ℝ) : AddCircle P) = z :=
      AddCircle.coe_equivIco
    conv_lhs => rw [← hz]
    rw [hΓ_coe]
  have hlift : AddCircle.liftIco P 0 γ = Γ := by
    funext z
    let x := (AddCircle.equivIco P 0 z).1
    have hxmem : x ∈ Set.Ico (0 : ℝ) P := by
      simpa using (AddCircle.equivIco P 0 z).2
    have hz : (x : AddCircle P) = z := AddCircle.coe_equivIco
    calc AddCircle.liftIco P 0 γ z
        = AddCircle.liftIco P 0 γ (x : AddCircle P) := by rw [hz]
      _ = γ x := AddCircle.liftIco_zero_coe_apply (f := γ) hxmem
      _ = Γ (x : AddCircle P) := (hΓ_coe x).symm
      _ = Γ z := by rw [hz]
  have hΓcont : Continuous Γ := by
    rw [← hlift]
    refine AddCircle.liftIco_zero_continuous ?_ ?_
    · simpa using (hper 0).symm
    · exact hcont.continuousOn
  refine ⟨Γ, ?_, hΓcont, ?_, ?_⟩
  · intro z w hzw
    let x := (AddCircle.equivIco P 0 z).1
    let y := (AddCircle.equivIco P 0 w).1
    have hxmem : x ∈ Set.Ico (0 : ℝ) P := by
      simpa [x] using (AddCircle.equivIco P 0 z).2
    have hymem : y ∈ Set.Ico (0 : ℝ) P := by
      simpa [y] using (AddCircle.equivIco P 0 w).2
    have hz : (x : AddCircle P) = z := by
      simp [x]
    have hw : (y : AddCircle P) = w := by
      simp [y]
    rw [← hz, ← hw, hΓ_coe, hΓ_coe] at hzw
    obtain ⟨k, hk⟩ := hinj x y hzw
    have hmemz : x - y ∈ AddSubgroup.zmultiples P := by
      refine ⟨k, ?_⟩
      simpa [zsmul_eq_mul, mul_comm] using hk.symm
    have hquot : (x : AddCircle P) = (y : AddCircle P) :=
      QuotientAddGroup.eq_iff_sub_mem.mpr hmemz
    have hxy : x = y :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
        (by simpa using hxmem) (by simpa using hymem)).mp hquot
    rw [← hz, ← hw, hxy]
  · intro z
    rw [hΓ_val]
    exact hlevel _
  · ext y
    constructor
    · intro hy
      rcases hy with ⟨z, rfl⟩
      rw [hΓ_val]
      exact ⟨_, rfl⟩
    · intro hy
      rcases hy with ⟨t, rfl⟩
      exact ⟨(t : AddCircle P), hΓ_coe t⟩

/-- Every compact regular level set admits a finite cover by local holomorphic level arcs
centered at points of the level set. -/
theorem exists_finite_regular_level_arc_cover
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {G : X → ℝ} {ε : ℝ} {L : Set X}
    (hLcompact : IsCompact L)
    (hLval : ∀ p ∈ L, G p = ε)
    (hLreg : ∀ p ∈ L, IsRegularPointOfGreen G p) :
    Nonempty (IsFiniteRegularLevelArcCover G ε L) := by
  classical
  have hchoose : ∀ p : ↥L, ∃ φ δ, IsRegularLevelLocalCoordinate G ε p.1 φ δ := fun p =>
    regularPoint_local_level_coordinate' (hLreg p.1 p.2) (hLval p.1 p.2)
  let φp : ↥L → OpenPartialHomeomorph X ℂ := fun p => Classical.choose (hchoose p)
  let δp : ↥L → ℝ := fun p =>
    Classical.choose (Classical.choose_spec (hchoose p))
  have hspecp : ∀ p : ↥L,
      IsRegularLevelLocalCoordinate G ε p.1 (φp p) (δp p) := fun p =>
    Classical.choose_spec (Classical.choose_spec (hchoose p))
  let B : ↥L → Set X := fun p =>
    (φp p).symm '' Metric.ball (φp p p.1) (δp p)
  have hBopen : ∀ p, IsOpen (B p) := fun p =>
    (φp p).isOpen_image_symm_of_subset_target Metric.isOpen_ball
      (hspecp p).2.2.2.1
  have hBcover : L ⊆ ⋃ p : ↥L, B p := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    refine ⟨φp ⟨x, hx⟩ x, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_self]
      exact (hspecp ⟨x, hx⟩).1
    · exact (φp ⟨x, hx⟩).left_inv (hspecp ⟨x, hx⟩).2.1
  obtain ⟨t, ht⟩ := hLcompact.elim_finite_subcover B hBopen hBcover
  let s : Finset X := t.image (fun p : ↥L => p.1)
  let φ : X → OpenPartialHomeomorph X ℂ := fun q =>
    if hq : q ∈ s then φp (Classical.choose (Finset.mem_image.mp hq)) else chartAt ℂ q
  let δ : X → ℝ := fun q =>
    if hq : q ∈ s then δp (Classical.choose (Finset.mem_image.mp hq)) else 0
  have hchoice : ∀ q (hq : q ∈ s),
      (Classical.choose (Finset.mem_image.mp hq)).1 = q := fun q hq =>
    (Classical.choose_spec (Finset.mem_image.mp hq)).2
  have hφδ : ∀ q (hq : q ∈ s),
      φ q = φp (Classical.choose (Finset.mem_image.mp hq)) ∧
        δ q = δp (Classical.choose (Finset.mem_image.mp hq)) := by
    intro q hq
    constructor <;> simp [φ, δ, hq]
  refine ⟨{
    centers := s
    φ := φ
    δ := δ
    isCoord := ?_
    cover := ?_ }⟩
  · intro q hq
    have hqspec := hφδ q hq
    rw [hqspec.1, hqspec.2]
    simpa [hchoice q hq] using hspecp (Classical.choose (Finset.mem_image.mp hq))
  · intro x hx
    have hxcover := ht hx
    rcases Set.mem_iUnion₂.mp hxcover with ⟨p, hpt, hxB⟩
    rcases hxB with ⟨w, hwball, hwx⟩
    have hqmem : p.1 ∈ s := Finset.mem_image.mpr ⟨p, hpt, rfl⟩
    have hpick : Classical.choose (Finset.mem_image.mp hqmem) = p := by
      apply Subtype.ext
      exact hchoice p.1 hqmem
    have hφq : φ p.1 = φp p := by
      have h := (hφδ p.1 hqmem).1
      simpa [hpick] using h
    have hδq : δ p.1 = δp p := by
      have h := (hφδ p.1 hqmem).2
      simpa [hpick] using h
    refine ⟨p.1, hqmem, (φp p x).im, ?_, ?_⟩
    · have hxsrc : x ∈ (φp p).source := by
        rw [← hwx]
        exact (φp p).map_target ((hspecp p).2.2.2.1 hwball)
      have hxw : φp p x = w := by
        rw [← hwx]
        exact (φp p).right_inv ((hspecp p).2.2.2.1 hwball)
      have hwre : w.re = ε := by
        have hG := (hspecp p).2.2.2.2.1 x hxsrc
        rw [hxw] at hG
        rw [← hG, hLval x hx]
      have hw_eq : w = (ε : ℂ) + (w.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hwre]
      have hwball' : (ε : ℂ) + (w.im : ℂ) * Complex.I ∈
          Metric.ball (φp p p.1) (δp p) := by
        rw [← hw_eq]
        exact hwball
      have hmem := (mem_ball_level_line (hspecp p).2.2.1).mp hwball'
      rw [hxw]
      simpa [hφq, hδq, regularLevelInterval] using hmem
    · have hxsrc : x ∈ (φp p).source := by
        rw [← hwx]
        exact (φp p).map_target ((hspecp p).2.2.2.1 hwball)
      have heq := regularLevelArc_eq_of_mem_source (hspecp p) hxsrc (hLval x hx)
      simpa [hφq] using heq.symm


/-- Stage version: every compact subset of a stage avoiding the pole has a regular positive
level above it whose level set admits a finite cover by local holomorphic level arcs. -/
theorem ChartDiskExhaustionData.exists_finite_regular_level_arc_cover
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    [NoncompactSpace X] {p₀ : X} (E : ChartDiskExhaustionData X p₀) (n : ℕ)
    {K : Set X} (hK : IsCompact K) (hKΩ : K ⊆ E.Ω n) (hp₀K : p₀ ∉ K)
    (hKne : K.Nonempty) :
    ∃ r₀ > 0, ∃ ε > 0,
      (∀ p ∈ K, ε < greenFunction (E.Ω n) p₀ r₀ p) ∧
      Nonempty (IsFiniteRegularLevelArcCover
        (fun x => greenFunction (E.Ω n) p₀ r₀ x) ε
        {p : X | p ∈ E.Ω n \ {p₀} ∧
          greenFunction (E.Ω n) p₀ r₀ p = ε}) := by
  obtain ⟨r₀, hr₀, hclosed, _hB0, hne, _hconn, _hfront, hpos, hcont, hbound,
    hpole, hnotloc⟩ := E.stage_greenFunction_properties n
  have hp₀Ω : p₀ ∈ E.Ω n := E.U_subset_Ω n (E.mem_U n)
  let G : X → ℝ := fun x => greenFunction (E.Ω n) p₀ r₀ x
  have hu : IsLocallyHarmonicOn (E.Ω n \ {p₀}) G :=
    greenFunction_isLocallyHarmonicOn (E.Ω_open n) hr₀ hclosed hne
  obtain ⟨ε, hεpos, hKlt, hreg⟩ :=
    exists_regular_level_of_locally_harmonic (Ω := E.Ω n) (p₀ := p₀)
      (E.Ω_compact n) hu hcont hpos hbound hpole hnotloc hK hKΩ hp₀K hKne
  let L : Set X := {p : X | p ∈ E.Ω n \ {p₀} ∧ G p = ε}
  have hLcompact : IsCompact L :=
    isCompact_levelSet_of_boundary_decay (E.Ω_open n) (E.Ω_compact n)
      hcont hbound hpole hεpos
  have hLval : ∀ p ∈ L, G p = ε := fun p hp => hp.2
  have hLreg : ∀ p ∈ L, IsRegularPointOfGreen G p := by
    intro p hp
    exact hreg p hp.1 hp.2
  exact ⟨r₀, hr₀, ε, hεpos, hKlt,
    _root_.RiemannSurface.exists_finite_regular_level_arc_cover hLcompact hLval hLreg⟩


section FiniteOrbit

/-! Finite-orbit bookkeeping for stepping through a finite regular-level arc cover.  A
stepping choice is a self-map of the finite index set of arc boxes; the exact overlap
translation of a step supplies its real shift. -/
/-- Every orbit of a self-map of a finite type repeats after finitely many forward steps. -/
lemma exists_repeat_of_finite_orbit {ι : Type*} [Fintype ι] (step : ι → ι) (x : ι) :
    ∃ m n : ℕ, m < n ∧ step^[m] x = step^[n] x := by
  obtain ⟨a, b, hab, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => step^[k] x)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, hlt, heq⟩
  · exact ⟨b, a, hgt, heq.symm⟩

/-- Every orbit of a self-map of a finite type is eventually periodic with a positive
period. -/
lemma exists_eventually_periodic_of_finite_orbit {ι : Type*} [Fintype ι]
    (step : ι → ι) (x : ι) :
    ∃ m k : ℕ, 0 < k ∧ step^[m + k] x = step^[m] x := by
  obtain ⟨m, n, hmn, heq⟩ := exists_repeat_of_finite_orbit step x
  have hk : 0 < n - m := Nat.sub_pos_of_lt hmn
  refine ⟨m, n - m, hk, ?_⟩
  have hn : n = m + (n - m) := (Nat.add_sub_of_le hmn.le).symm
  rw [← hn]
  exact heq.symm

/-- The sum of the transition shifts along the first `k` steps of an orbit. -/
def orbitShift {ι : Type*} (step : ι → ι) (shift : ι → ℝ) (x : ι) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, shift (step^[j] x)

@[simp] lemma orbitShift_zero {ι : Type*} (step : ι → ι) (shift : ι → ℝ) (x : ι) :
    orbitShift step shift x 0 = 0 := by
  simp [orbitShift]

lemma orbitShift_succ {ι : Type*} (step : ι → ι) (shift : ι → ℝ) (x : ι) (k : ℕ) :
    orbitShift step shift x (k + 1) =
      orbitShift step shift x k + shift (step^[k] x) := by
  rw [orbitShift, Finset.sum_range_succ, ← orbitShift]

/-- The shift sum over a concatenation of orbit steps is the sum of the two shift sums. -/
lemma orbitShift_add {ι : Type*} (step : ι → ι) (shift : ι → ℝ) (x : ι) (m k : ℕ) :
    orbitShift step shift x (m + k) =
      orbitShift step shift x m + orbitShift step shift (step^[m] x) k := by
  rw [orbitShift, orbitShift, orbitShift, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Function.iterate_add_apply, add_comm m j]

end FiniteOrbit


/-- The translation shift of an overlap component is determined by the coordinates at any
point of the component. -/
lemma regularLevel_localCoordinate_translation_shift_eq
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {φ₁ φ₂ : OpenPartialHomeomorph X ℂ}
    {p : X} (hp : p ∈ φ₁.source ∩ φ₂.source) {c : ℝ}
    (hc : ∀ x ∈ connectedComponentIn (φ₁.source ∩ φ₂.source) p,
      φ₂ x = φ₁ x + (c : ℂ) * Complex.I) :
    c = (φ₂ p).im - (φ₁ p).im := by
  have hpC : p ∈ connectedComponentIn (φ₁.source ∩ φ₂.source) p :=
    mem_connectedComponentIn hp
  have h := hc p hpC
  have him : (φ₂ p).im = (φ₁ p).im + c := by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im h
  linarith

/-- The translation shift of an overlap component is unique. -/
lemma regularLevel_localCoordinate_translation_shift_unique
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {φ₁ φ₂ : OpenPartialHomeomorph X ℂ}
    {p : X} (hp : p ∈ φ₁.source ∩ φ₂.source) {c d : ℝ}
    (hc : ∀ x ∈ connectedComponentIn (φ₁.source ∩ φ₂.source) p,
      φ₂ x = φ₁ x + (c : ℂ) * Complex.I)
    (hd : ∀ x ∈ connectedComponentIn (φ₁.source ∩ φ₂.source) p,
      φ₂ x = φ₁ x + (d : ℂ) * Complex.I) :
    c = d := by
  have hc' := regularLevel_localCoordinate_translation_shift_eq hp hc
  have hd' := regularLevel_localCoordinate_translation_shift_eq hp hd
  exact hc'.trans hd'.symm


section Transport

/-- A loop that is nullhomotopic inside the cocycle domain has trivial transport. -/
theorem cocycleTransport_eq_one_of_homotopic_refl
    {Z : Type*} [TopologicalSpace Z] {ι : Type*} {U : ι → Set Z}
    {G : Type*} [Group G]
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : (⋃ i, U i) = Set.univ)
    (cocycle : LocallyConstantCocycle U G) {x : Z} {γ : Path x x}
    (hγ : γ.Homotopic (Path.refl x)) :
    LocallyConstantCocycle.cocycleTransport hUopen hUcover cocycle γ = 1 := by
  rw [LocallyConstantCocycle.cocycleTransport_congr hUopen hUcover cocycle hγ]
  exact LocallyConstantCocycle.cocycleTransport_refl hUopen hUcover cocycle x

end Transport


/-- The local normal collar of a regular-level box: `s` is the level coordinate and `u`
is the normal coordinate `G - ε`. -/
noncomputable def regularLevelLocalCollar {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (φ : OpenPartialHomeomorph X ℂ) (ε s u : ℝ) : X :=
  φ.symm (((ε + u : ℝ) : ℂ) + (s : ℂ) * Complex.I)

lemma regularLevelLocalCollar_coord
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {G : X → ℝ} {ε : ℝ} {q : X} {φ : OpenPartialHomeomorph X ℂ} {δ : ℝ}
    (h : IsRegularLevelLocalCoordinate G ε q φ δ) {s u : ℝ}
    (hball : ((ε + u : ℝ) : ℂ) + (s : ℂ) * Complex.I ∈ Metric.ball (φ q) δ) :
    regularLevelLocalCollar φ ε s u ∈ φ.source ∧
      G (regularLevelLocalCollar φ ε s u) = ε + u ∧
      φ (regularLevelLocalCollar φ ε s u) =
        ((ε + u : ℝ) : ℂ) + (s : ℂ) * Complex.I := by
  have htarget := h.2.2.2.1 hball
  have hsrc : regularLevelLocalCollar φ ε s u ∈ φ.source := φ.map_target htarget
  have hcoord : φ (regularLevelLocalCollar φ ε s u) =
      ((ε + u : ℝ) : ℂ) + (s : ℂ) * Complex.I := φ.right_inv htarget
  refine ⟨hsrc, ?_, hcoord⟩
  rw [h.2.2.2.2.1 _ hsrc, hcoord]
  simp

lemma regularLevelLocalCollar_zero
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (φ : OpenPartialHomeomorph X ℂ) (ε s : ℝ) :
    regularLevelLocalCollar φ ε s 0 = regularLevelArc φ ε s := by
  simp [regularLevelLocalCollar, regularLevelArc]


end RiemannSurface

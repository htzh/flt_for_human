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

lemma isOpen_regularLevelInterval (c : ℂ) (δ : ℝ) :
    IsOpen (regularLevelInterval c δ) := by
  have hcont : Continuous (fun t : ℝ => |t - c.im|) := by fun_prop
  exact isOpen_lt hcont continuous_const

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



/-- A finite cover of a regular level set by **half-arcs**: each box centred at `q` with
radius `δ q` is used on `|t - (φ q q).im| < δ q / 2`, while the arc and local normal
collar are defined on the full interval of radius `δ q`.  The source of every coordinate
is contained in the fixed open set `U`, and every full arc stays in the level set. -/
structure IsFiniteRegularLevelHalfArcCover
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    (U : Set X) (G : X → ℝ) (ε : ℝ) where
  centers : Finset X
  φ : X → OpenPartialHomeomorph X ℂ
  δ : X → ℝ
  isCoord : ∀ q ∈ centers, IsRegularLevelLocalCoordinateIn U G ε q (φ q) (δ q)
  cover : ∀ x ∈ {y : X | y ∈ U ∧ G y = ε},
    ∃ q ∈ centers, ∃ t ∈ regularLevelInterval (φ q q) (δ q / 2),
      x = regularLevelArc (φ q) ε t
  arc_mem : ∀ q ∈ centers, ∀ t ∈ regularLevelInterval (φ q q) (δ q),
    regularLevelArc (φ q) ε t ∈ {y : X | y ∈ U ∧ G y = ε}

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



/-- Every compact set of the form `{p ∈ U | G p = ε}` whose points are regular for `G` in
`U` admits a finite cover by local holomorphic half-arcs, with every full arc contained in
the level set. -/
theorem exists_finite_regular_level_halfArc_cover
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (hLcompact : IsCompact {p : X | p ∈ U ∧ G p = ε})
    (hLreg : ∀ p ∈ {p : X | p ∈ U ∧ G p = ε}, IsRegularPointOfGreenIn U G p) :
    Nonempty (IsFiniteRegularLevelHalfArcCover U G ε) := by
  classical
  let L : Set X := {p : X | p ∈ U ∧ G p = ε}
  have hchoose : ∀ p : ↥L, ∃ φ δ, IsRegularLevelLocalCoordinateIn U G ε p.1 φ δ := fun p =>
    regularPoint_local_level_coordinate_in' (hLreg p.1 p.2) p.2.2
  let φp : ↥L → OpenPartialHomeomorph X ℂ := fun p => Classical.choose (hchoose p)
  let δp : ↥L → ℝ := fun p =>
    Classical.choose (Classical.choose_spec (hchoose p))
  have hspecp : ∀ p : ↥L,
      IsRegularLevelLocalCoordinateIn U G ε p.1 (φp p) (δp p) := fun p =>
    Classical.choose_spec (Classical.choose_spec (hchoose p))
  let B : ↥L → Set X := fun p =>
    (φp p).symm '' Metric.ball (φp p p.1) (δp p / 2)
  have hBopen : ∀ p, IsOpen (B p) := by
    intro p
    have hδ := (hspecp p).1.1
    have hballHalf : Metric.ball (φp p p.1) (δp p / 2) ⊆ (φp p).target :=
      (Metric.ball_subset_ball (le_of_lt (half_lt_self (hspecp p).1.1))).trans
        (hspecp p).1.2.2.2.1
    exact (φp p).isOpen_image_symm_of_subset_target Metric.isOpen_ball hballHalf
  have hBcover : L ⊆ ⋃ p : ↥L, B p := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    refine ⟨φp ⟨x, hx⟩ x, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_self]
      exact half_pos (hspecp ⟨x, hx⟩).1.1
    · exact (φp ⟨x, hx⟩).left_inv (hspecp ⟨x, hx⟩).1.2.1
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
  have hcoord : ∀ q (hq : q ∈ s),
      IsRegularLevelLocalCoordinate G ε q (φ q) (δ q) := by
    intro q hq
    have h := hφδ q hq
    rw [h.1, h.2]
    simpa [hchoice q hq] using
      (hspecp (Classical.choose (Finset.mem_image.mp hq))).1
  refine ⟨{
    centers := s
    φ := φ
    δ := δ
    isCoord := ?_
    cover := ?_
    arc_mem := ?_ }⟩
  · intro q hq
    have h := hφδ q hq
    rw [h.1, h.2]
    simpa [hchoice q hq] using hspecp (Classical.choose (Finset.mem_image.mp hq))
  · intro x hxL
    have hxcover := ht hxL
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
    have hlocalp := (hspecp p).1
    have hballHalf : Metric.ball (φp p p.1) (δp p / 2) ⊆ (φp p).target :=
      (Metric.ball_subset_ball (le_of_lt (half_lt_self (hspecp p).1.1))).trans
        (hspecp p).1.2.2.2.1
    refine ⟨p.1, hqmem, (φp p x).im, ?_, ?_⟩
    · have hxsrc : x ∈ (φp p).source := by
        rw [← hwx]
        exact (φp p).map_target (hballHalf hwball)
      have hxw : φp p x = w := by
        rw [← hwx]
        exact (φp p).right_inv (hballHalf hwball)
      have hwre : w.re = ε := by
        have hG := (hspecp p).1.2.2.2.2.1 x hxsrc
        rw [hxw] at hG
        rw [← hG, hxL.2]
      have hw_eq : w = (ε : ℂ) + (w.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hwre]
      have hwball' : (ε : ℂ) + (w.im : ℂ) * Complex.I ∈
          Metric.ball (φp p p.1) (δp p / 2) := by
        rw [← hw_eq]
        exact hwball
      have hmem := (mem_ball_level_line (hspecp p).1.2.2.1 ).mp hwball'
      rw [hxw]
      simpa [hφq, hδq, regularLevelInterval] using hmem
    · have hxsrc : x ∈ (φp p).source := by
        rw [← hwx]
        exact (φp p).map_target (hballHalf hwball)
      have heq := regularLevelArc_eq_of_mem_source hlocalp hxsrc hxL.2
      simpa [← hφq] using heq.symm
  · intro q hq t ht
    have hloc := hcoord q hq
    have hsrc : regularLevelArc (φ q) ε t ∈ (φ q).source :=
      regularLevelArc_mem_source hloc ht
    have hG : G (regularLevelArc (φ q) ε t) = ε := regularLevelArc_G hloc ht
    have hU : regularLevelArc (φ q) ε t ∈ U := by
      have hsubU := (hspecp (Classical.choose (Finset.mem_image.mp hq))).2
      have hφeq : φ q = φp (Classical.choose (Finset.mem_image.mp hq)) := (hφδ q hq).1
      have hsrc' : regularLevelArc (φp (Classical.choose (Finset.mem_image.mp hq))) ε t ∈
          (φp (Classical.choose (Finset.mem_image.mp hq))).source := by
        simpa [← hφeq] using hsrc
      simpa [hφeq] using hsubU hsrc' 
    exact ⟨hU, hG⟩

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
    exact (hreg p hp.1 hp.2).toRegularPoint
  exact ⟨r₀, hr₀, ε, hεpos, hKlt,
    _root_.RiemannSurface.exists_finite_regular_level_arc_cover hLcompact hLval hLreg⟩


/-- Stage version for half-arc covers: on `U = E.Ω n \ {p₀}`, every compact subset of the
stage avoiding the pole has a regular positive level whose level set admits a finite cover
by local holomorphic half-arcs. -/
theorem ChartDiskExhaustionData.exists_finite_regular_level_halfArc_cover
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    [NoncompactSpace X] {p₀ : X} (E : ChartDiskExhaustionData X p₀) (n : ℕ)
    {K : Set X} (hK : IsCompact K) (hKΩ : K ⊆ E.Ω n) (hp₀K : p₀ ∉ K)
    (hKne : K.Nonempty) :
    ∃ r₀ > 0, ∃ ε > 0,
      (∀ p ∈ K, ε < greenFunction (E.Ω n) p₀ r₀ p) ∧
      Nonempty (IsFiniteRegularLevelHalfArcCover (E.Ω n \ {p₀})
        (fun x => greenFunction (E.Ω n) p₀ r₀ x) ε) := by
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
  have hLreg : ∀ p ∈ L, IsRegularPointOfGreenIn (E.Ω n \ {p₀}) G p := by
    intro p hp
    exact hreg p hp.1 hp.2
  exact ⟨r₀, hr₀, ε, hεpos, hKlt,
    _root_.RiemannSurface.exists_finite_regular_level_halfArc_cover hLcompact hLreg⟩


section HalfArcStepping

/-- The half interval of a regular-level box is contained in its full interval. -/
lemma regularLevelInterval_half_subset {c : ℂ} {δ : ℝ} (hδ : 0 < δ) :
    regularLevelInterval c (δ / 2) ⊆ regularLevelInterval c δ := by
  intro t ht
  exact lt_trans ht (half_lt_self hδ)

/-- Shifting a half-interval parameter forward by `δ / 2` stays strictly inside the full
interval of the box. -/
lemma add_half_mem_full {c : ℂ} {δ t : ℝ} (hδ : 0 < δ) (ht : |t - c.im| < δ / 2) :
    |t + δ / 2 - c.im| < δ := by
  have h1 : t + δ / 2 - c.im = (t - c.im) + δ / 2 := by ring
  rw [h1]
  calc |(t - c.im) + δ / 2| ≤ |t - c.im| + |δ / 2| := abs_add_le _ _
    _ = |t - c.im| + δ / 2 := by rw [abs_of_pos (half_pos hδ)]
    _ < δ := by linarith

/-- A nonnegative shift not exceeding `δ / 2` keeps a half-interval parameter inside the
full interval of the box. -/
lemma add_mem_full_of_nonneg_le_half {c : ℂ} {δ t u : ℝ}
    (ht : |t - c.im| < δ / 2) (hu0 : 0 ≤ u) (hu : u ≤ δ / 2) :
    |t + u - c.im| < δ := by
  have h1 : t + u - c.im = (t - c.im) + u := by ring
  rw [h1]
  calc |(t - c.im) + u| ≤ |t - c.im| + |u| := abs_add_le _ _
    _ = |t - c.im| + u := by rw [abs_of_nonneg hu0]
    _ < δ / 2 + δ / 2 := by linarith
    _ = δ := by ring

/-- The level arc is continuous on the full coordinate interval of a regular-level box. -/
lemma regularLevelArc_continuousOn
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {G : X → ℝ} {ε : ℝ} {q : X} {φ : OpenPartialHomeomorph X ℂ} {δ : ℝ}
    (h : IsRegularLevelLocalCoordinate G ε q φ δ) :
    ContinuousOn (regularLevelArc φ ε) (regularLevelInterval (φ q) δ) := by
  intro t ht
  have hball : (ε : ℂ) + (t : ℂ) * Complex.I ∈ Metric.ball (φ q) δ :=
    regularLevelArc_mem_ball h ht
  have htarget : (ε : ℂ) + (t : ℂ) * Complex.I ∈ φ.target := h.2.2.2.1 hball
  let line : ℝ → ℂ := fun s => (ε : ℂ) + (s : ℂ) * Complex.I
  have hline : ContinuousAt line t := by
    dsimp [line]
    fun_prop
  have hsymm : ContinuousAt φ.symm ((ε : ℂ) + (t : ℂ) * Complex.I) :=
    φ.continuousAt_symm htarget
  exact (ContinuousAt.comp (g := φ.symm) (f := line) hsymm hline).continuousWithinAt

/-- A half-box state for stepping through a finite regular-level half-arc cover: a centre
point of a box and a parameter in the half interval of that box. -/
structure HalfArcState {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) where
  center : X
  center_mem : center ∈ C.centers
  param : ℝ
  param_mem : param ∈ regularLevelInterval (C.φ center center) (C.δ center / 2)

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
  {C : IsFiniteRegularLevelHalfArcCover U G ε}

lemma HalfArcState.local (s : HalfArcState C) :
    IsRegularLevelLocalCoordinate G ε s.center (C.φ s.center) (C.δ s.center) :=
  (C.isCoord s.center s.center_mem).1

lemma HalfArcState.source_subset (s : HalfArcState C) :
    (C.φ s.center).source ⊆ U :=
  (C.isCoord s.center s.center_mem).2

lemma HalfArcState.param_mem_full (s : HalfArcState C) :
    s.param ∈ regularLevelInterval (C.φ s.center s.center) (C.δ s.center) :=
  regularLevelInterval_half_subset s.local.1 s.param_mem

/-- The point of the level set represented by a half-box state. -/
noncomputable def HalfArcState.point (s : HalfArcState C) : X :=
  regularLevelArc (C.φ s.center) ε s.param

lemma HalfArcState.point_mem (s : HalfArcState C) :
    s.point ∈ {y : X | y ∈ U ∧ G y = ε} :=
  C.arc_mem s.center s.center_mem s.param s.param_mem_full

lemma HalfArcState.point_coord (s : HalfArcState C) :
    C.φ s.center s.point = (ε : ℂ) + (s.param : ℂ) * Complex.I :=
  regularLevelArc_coord s.local s.param_mem_full

/-- The forward step length in the time parameter of a half-box state. -/
noncomputable def HalfArcState.stepTime (s : HalfArcState C) : ℝ :=
  C.δ s.center / 2

lemma HalfArcState.stepTime_pos (s : HalfArcState C) : 0 < s.stepTime :=
  half_pos s.local.1

lemma HalfArcState.exit_param_mem_full (s : HalfArcState C) :
    s.param + s.stepTime ∈
      regularLevelInterval (C.φ s.center s.center) (C.δ s.center) := by
  have h := add_half_mem_full (c := C.φ s.center s.center) s.local.1 s.param_mem
  simpa [HalfArcState.stepTime, regularLevelInterval] using h

/-- The point reached at the end of a forward half-step. -/
noncomputable def HalfArcState.exitPoint (s : HalfArcState C) : X :=
  regularLevelArc (C.φ s.center) ε (s.param + s.stepTime)

lemma HalfArcState.exitPoint_mem (s : HalfArcState C) :
    s.exitPoint ∈ {y : X | y ∈ U ∧ G y = ε} :=
  C.arc_mem s.center s.center_mem (s.param + s.stepTime) s.exit_param_mem_full

lemma HalfArcState.exists_nextState (s : HalfArcState C) :
    ∃ s' : HalfArcState C, s'.point = s.exitPoint := by
  rcases C.cover s.exitPoint s.exitPoint_mem with ⟨q, hq, t, ht, heq⟩
  exact ⟨⟨q, hq, t, ht⟩, heq.symm⟩

/-- The chosen successor half-box state of a state. -/
noncomputable def HalfArcState.nextState (s : HalfArcState C) : HalfArcState C :=
  Classical.choose s.exists_nextState

lemma HalfArcState.nextState_point (s : HalfArcState C) :
    s.nextState.point = s.exitPoint :=
  Classical.choose_spec s.exists_nextState

/-- The parameter interval of a state. -/
noncomputable def HalfArcState.paramInterval (s : HalfArcState C) :
    Set ℝ := regularLevelInterval (C.φ s.center s.center) (C.δ s.center)

lemma HalfArcState.stepTime_le_delta (s : HalfArcState C) :
    s.stepTime ≤ C.δ s.center := by
  have h := s.local.1
  simp only [HalfArcState.stepTime]
  linarith


/-- Near the exit point of a state, the level arc of the successor box agrees with the
forward continuation of the current arc.  The proof uses the exact translation law on the
connected component of the overlap of the two coordinate sources containing the exit
point. -/
lemma HalfArcState.exists_local_translation (s : HalfArcState C) :
    ∃ η > 0, ∀ h : ℝ, |h| < η →
      regularLevelArc (C.φ s.nextState.center) ε (s.nextState.param + h) =
        regularLevelArc (C.φ s.center) ε (s.param + s.stepTime + h) := by
  classical
  let q := s.center
  let q' := s.nextState.center
  let φ := C.φ q
  let φ' := C.φ q'
  let δ := C.δ q
  let δ' := C.δ q'
  let t := s.param
  let st := s.stepTime
  let t' := s.nextState.param
  let p := s.exitPoint
  have hloc : IsRegularLevelLocalCoordinate G ε q φ δ := s.local
  have hloc' : IsRegularLevelLocalCoordinate G ε q' φ' δ' := s.nextState.local
  have hsrc_φ : p ∈ φ.source := by
    show regularLevelArc φ ε (t + st) ∈ φ.source
    exact regularLevelArc_mem_source hloc s.exit_param_mem_full
  have hparam'_full : t' ∈ regularLevelInterval (φ' q') δ' :=
    s.nextState.param_mem_full
  have hsrc_φ' : p ∈ φ'.source := by
    have hp : p = s.nextState.point := s.nextState_point.symm
    rw [hp]
    exact regularLevelArc_mem_source hloc' hparam'_full
  have hp_overlap : p ∈ φ.source ∩ φ'.source := ⟨hsrc_φ, hsrc_φ'⟩
  obtain ⟨c, hc⟩ := regularLevel_localCoordinate_translation hloc hloc' hp_overlap
  have hpcoord_φ : φ p = (ε : ℂ) + ((t + st : ℝ) : ℂ) * Complex.I := by
    show φ (regularLevelArc φ ε (t + st)) = _
    exact regularLevelArc_coord hloc s.exit_param_mem_full
  have hpcoord_φ' : φ' p = (ε : ℂ) + ((t' : ℝ) : ℂ) * Complex.I := by
    have hp : p = s.nextState.point := s.nextState_point.symm
    rw [hp]
    exact s.nextState.point_coord
  have hc_p := hc p (mem_connectedComponentIn hp_overlap)
  have hc_eq : c = t' - (t + st) := by
    have key : (ε : ℂ) + ((t' : ℝ) : ℂ) * Complex.I =
        ((ε : ℂ) + ((t + st : ℝ) : ℂ) * Complex.I) + (c : ℂ) * Complex.I := by
      rw [← hpcoord_φ, ← hpcoord_φ']
      exact hc_p
    have him := congrArg Complex.im key
    simp [Complex.add_im, Complex.mul_im] at him
    linarith
  let x : ℝ → X := fun h => regularLevelArc φ ε (t + st + h)
  have hcont_aff : Continuous (fun h : ℝ => t + st + h) := by fun_prop
  have hcont_arc : ContinuousOn (regularLevelArc φ ε) (regularLevelInterval (φ q) δ) :=
    regularLevelArc_continuousOn hloc
  have hcont_x0 : ContinuousAt x 0 := by
    have hmem : t + st + 0 ∈ regularLevelInterval (φ q) δ := by
      simpa using s.exit_param_mem_full
    have harc_at : ContinuousAt (regularLevelArc φ ε) (t + st + 0) :=
      hcont_arc.continuousAt ((isOpen_regularLevelInterval (φ q) δ).mem_nhds hmem)
    have haff_at : ContinuousAt (fun h : ℝ => t + st + h) 0 := hcont_aff.continuousAt
    exact ContinuousAt.comp (g := regularLevelArc φ ε)
      (f := fun h : ℝ => t + st + h) harc_at haff_at
  have hx0 : x 0 = p := by
    simp [x, p, HalfArcState.exitPoint, t, st, φ, q]
  have hp_ne : p ∈ φ'.source := hsrc_φ'
  have hevI : ∀ᶠ h in 𝓝 (0 : ℝ), t + st + h ∈ regularLevelInterval (φ q) δ :=
    hcont_aff.continuousAt.eventually
      ((isOpen_regularLevelInterval (φ q) δ).mem_nhds (by simpa using s.exit_param_mem_full))
  have hevS' : ∀ᶠ h in 𝓝 (0 : ℝ), x h ∈ φ'.source := by
    have hx0mem : x 0 ∈ φ'.source := by rw [hx0]; exact hp_ne
    exact hcont_x0.eventually (φ'.open_source.mem_nhds hx0mem)
  obtain ⟨η, hηpos, hη⟩ := Metric.eventually_nhds_iff.mp (hevI.and hevS')
  refine ⟨η, hηpos, ?_⟩
  intro h hh
  have hhIoo : h ∈ Set.Ioo (-η) η := by
    have := abs_lt.mp hh
    exact ⟨this.1, this.2⟩
  have hηh := hη (by simpa [Real.dist_eq] using hh)
  have hmem_int : t + st + h ∈ regularLevelInterval (φ q) δ := hηh.1
  have hsrc'_h : x h ∈ φ'.source := hηh.2
  have hcont_aff_on : ContinuousOn (fun h : ℝ => t + st + h) (Set.Ioo (-η) η) :=
    hcont_aff.continuousOn
  have hmaps : Set.MapsTo (fun h : ℝ => t + st + h) (Set.Ioo (-η) η)
      (regularLevelInterval (φ q) δ) := by
    intro u hu
    have hu_abs : |u| < η := abs_lt.mpr ⟨hu.1, hu.2⟩
    exact (hη (by simpa [Real.dist_eq] using hu_abs)).1
  have hcont_x_on : ContinuousOn x (Set.Ioo (-η) η) :=
    hcont_arc.comp hcont_aff_on hmaps
  have hImgPre : IsPreconnected (x '' Set.Ioo (-η) η) :=
    isPreconnected_Ioo.image x hcont_x_on
  have hImgSub : x '' Set.Ioo (-η) η ⊆ φ.source ∩ φ'.source := by
    rintro y ⟨u, hu, rfl⟩
    have hu_abs : |u| < η := abs_lt.mpr ⟨hu.1, hu.2⟩
    have hcu := hη (by simpa [Real.dist_eq] using hu_abs)
    exact ⟨regularLevelArc_mem_source hloc hcu.1, hcu.2⟩
  have h0Ioo : (0 : ℝ) ∈ Set.Ioo (-η) η := ⟨by linarith, hηpos⟩
  have h0Img : p ∈ x '' Set.Ioo (-η) η := by
    refine ⟨0, h0Ioo, ?_⟩
    show regularLevelArc φ ε (t + st + 0) = p
    simp [p, HalfArcState.exitPoint, t, st, φ, q]
  have hImgComp : x '' Set.Ioo (-η) η ⊆
      connectedComponentIn (φ.source ∩ φ'.source) p :=
    hImgPre.subset_connectedComponentIn h0Img hImgSub
  have hxcomp : x h ∈ connectedComponentIn (φ.source ∩ φ'.source) p :=
    hImgComp ⟨h, hhIoo, rfl⟩
  have htrans_h := hc (x h) hxcomp
  have hcoord_φ : φ (x h) = (ε : ℂ) + ((t + st + h : ℝ) : ℂ) * Complex.I :=
    regularLevelArc_coord hloc hmem_int
  have hcoord_φ' : φ' (x h) = (ε : ℂ) + ((t' + h : ℝ) : ℂ) * Complex.I := by
    calc φ' (x h) = φ (x h) + (c : ℂ) * Complex.I := htrans_h
      _ = ((ε : ℂ) + ((t + st + h : ℝ) : ℂ) * Complex.I) + (c : ℂ) * Complex.I := by
            rw [hcoord_φ]
      _ = (ε : ℂ) + (((t + st + h : ℝ) : ℂ) + (c : ℂ)) * Complex.I := by ring
      _ = (ε : ℂ) + ((t' + h : ℝ) : ℂ) * Complex.I := by
            congr 2
            have hsum : (t + st + h) + c = t' + h := by linarith [hc_eq]
            rw [← Complex.ofReal_add]
            exact congrArg (fun r : ℝ => (r : ℂ)) hsum
  have hGx : G (x h) = ε := regularLevelArc_G hloc hmem_int
  have harc' := regularLevelArc_eq_of_mem_source hloc' hsrc'_h hGx
  have him' : (φ' (x h)).im = t' + h := by
    rw [hcoord_φ']
    simp
  rw [him'] at harc'
  exact harc'



/-- Iterating the successor state `n` times. -/
noncomputable def stepState (s0 : HalfArcState C) (n : ℕ) : HalfArcState C :=
  (fun s : HalfArcState C => s.nextState)^[n] s0

@[simp] lemma stepState_zero (s0 : HalfArcState C) : stepState s0 0 = s0 := rfl

lemma stepState_succ (s0 : HalfArcState C) (n : ℕ) :
    stepState s0 (n + 1) = (stepState s0 n).nextState := by
  simp [stepState, Function.iterate_succ_apply']

/-- The time spent in the `n`-th half-box step. -/
noncomputable def stepTimeAt (s0 : HalfArcState C) (n : ℕ) : ℝ :=
  (stepState s0 n).stepTime

/-- The `n`-th step boundary time. -/
noncomputable def stepT (s0 : HalfArcState C) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, stepTimeAt s0 k

@[simp] lemma stepT_zero (s0 : HalfArcState C) : stepT s0 0 = 0 := by
  simp [stepT]

lemma stepT_succ (s0 : HalfArcState C) (n : ℕ) :
    stepT s0 (n + 1) = stepT s0 n + stepTimeAt s0 n := by
  simp [stepT, Finset.sum_range_succ]

lemma stepTimeAt_pos (s0 : HalfArcState C) (n : ℕ) : 0 < stepTimeAt s0 n :=
  (stepState s0 n).stepTime_pos

lemma stepT_strictMono (s0 : HalfArcState C) : StrictMono (stepT s0) := by
  intro m n hmn
  -- reduce to a positive increment
  have h : stepT s0 m < stepT s0 (m + 1) := by
    rw [stepT_succ]
    linarith [stepTimeAt_pos s0 m]
  exact lt_of_lt_of_le h (by
    have := Nat.succ_le_of_lt hmn
    exact (show stepT s0 (m + 1) ≤ stepT s0 n from by
      clear h hmn
      induction n, this using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih =>
          have hstep : stepT s0 k < stepT s0 (k + 1) := by
            rw [stepT_succ]
            linarith [stepTimeAt_pos s0 k]
          exact le_trans ih hstep.le))

lemma stepT_mono (s0 : HalfArcState C) : Monotone (stepT s0) :=
  (stepT_strictMono s0).monotone

/-- A positive lower bound for all half-box step lengths of a half-arc cover with a
nonempty centre set (witnessed by the initial state). -/
noncomputable def minStep (s0 : HalfArcState C) : ℝ :=
  (C.centers.image (fun q => C.δ q / 2)).min'
    ⟨_, Finset.mem_image.mpr ⟨s0.center, s0.center_mem, rfl⟩⟩

lemma minStep_pos (s0 : HalfArcState C) : 0 < minStep s0 := by
  have hmem := Finset.min'_mem (C.centers.image (fun q => C.δ q / 2))
    ⟨_, Finset.mem_image.mpr ⟨s0.center, s0.center_mem, rfl⟩⟩
  rcases Finset.mem_image.mp hmem with ⟨q, hq, hqeq⟩
  have hmin_eq : minStep s0 = C.δ q / 2 := by
    simpa [minStep] using hqeq.symm
  rw [hmin_eq]
  exact half_pos (C.isCoord q hq).1.1

lemma minStep_le_stepTimeAt (s0 : HalfArcState C) (n : ℕ) :
    minStep s0 ≤ stepTimeAt s0 n := by
  have hmem : C.δ (stepState s0 n).center / 2 ∈
      C.centers.image (fun q => C.δ q / 2) :=
    Finset.mem_image.mpr ⟨(stepState s0 n).center, (stepState s0 n).center_mem, rfl⟩
  exact Finset.min'_le _ _ hmem

lemma stepT_ge_mul (s0 : HalfArcState C) (n : ℕ) :
    (n : ℝ) * minStep s0 ≤ stepT s0 n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [stepT_succ]
      have hle := minStep_le_stepTimeAt s0 n
      push_cast
      linarith

lemma stepT_unbounded (s0 : HalfArcState C) : ∀ R : ℝ, ∃ n : ℕ, R < stepT s0 n := by
  intro R
  by_cases hR : R < 0
  · refine ⟨1, ?_⟩
    have h1 : stepT s0 1 = stepTimeAt s0 0 := by simp [stepT]
    rw [h1, stepTimeAt]
    have hpos := (stepState s0 0).stepTime_pos
    simpa [stepState] using lt_trans hR hpos
  · have hRnonneg : 0 ≤ R := le_of_not_gt hR
    let N : ℕ := Nat.floor (R / minStep s0) + 1
    refine ⟨N, ?_⟩
    have hmin := minStep_pos s0
    have hRlt : R < (N : ℝ) * minStep s0 := by
      have hdiv : R / minStep s0 < (Nat.floor (R / minStep s0) : ℝ) + 1 := by
        simpa using Nat.lt_floor_add_one (R / minStep s0)
      have hmul : R < minStep s0 * (Nat.floor (R / minStep s0) + 1 : ℕ) := by
        have := (div_lt_iff₀ hmin).mp hdiv
        simpa [Nat.cast_add, Nat.cast_one, mul_comm] using this
      calc R < minStep s0 * (Nat.floor (R / minStep s0) + 1 : ℕ) := hmul
        _ = (N : ℝ) * minStep s0 := by
            simp [N, Nat.cast_add, Nat.cast_one, mul_comm]
    exact lt_of_lt_of_le hRlt (stepT_ge_mul s0 N)

lemma exists_stepIndex (s0 : HalfArcState C) (T : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ T < stepT s0 n := by
  obtain ⟨n, hn⟩ := stepT_unbounded s0 T
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    refine ⟨1, by norm_num, ?_⟩
    have h1 : stepT s0 1 = stepTimeAt s0 0 := by simp [stepT]
    rw [h1, stepTimeAt]
    have hpos : 0 < (stepState s0 0).stepTime := (stepState s0 0).stepTime_pos
    have hn' : T < stepT s0 0 := hn
    simp [stepT] at hn'
    linarith
  · exact ⟨n, h, hn⟩

/-- The step index containing time `T`: the least `n ≥ 1` with `T < stepT n`. -/
noncomputable def stepIndex (s0 : HalfArcState C) (T : ℝ) : ℕ :=
  Nat.find (exists_stepIndex s0 T)

lemma stepIndex_spec (s0 : HalfArcState C) (T : ℝ) :
    1 ≤ stepIndex s0 T ∧ T < stepT s0 (stepIndex s0 T) :=
  Nat.find_spec (exists_stepIndex s0 T)

lemma stepIndex_min (s0 : HalfArcState C) (T : ℝ) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : T < stepT s0 n) : stepIndex s0 T ≤ n :=
  Nat.find_min' (exists_stepIndex s0 T) ⟨hn1, hn⟩

/-- The state index active at time `T`. -/
noncomputable def stepN (s0 : HalfArcState C) (T : ℝ) : ℕ :=
  stepIndex s0 T - 1

lemma stepN_succ (s0 : HalfArcState C) (T : ℝ) :
    stepN s0 T + 1 = stepIndex s0 T := by
  have h := (stepIndex_spec s0 T).1
  simp [stepN, Nat.sub_add_cancel h]

lemma stepT_stepN_lt (s0 : HalfArcState C) (T : ℝ) :
    T < stepT s0 (stepN s0 T + 1) := by
  rw [stepN_succ]
  exact (stepIndex_spec s0 T).2

lemma stepT_stepN_le (s0 : HalfArcState C) (T : ℝ) (hT : 0 ≤ T) :
    stepT s0 (stepN s0 T) ≤ T := by
  by_cases h0 : stepN s0 T = 0
  · rw [h0]
    simpa using hT
  · have hpos : 0 < stepN s0 T := Nat.pos_of_ne_zero h0
    have hlt : stepN s0 T < stepIndex s0 T := by
      have := stepN_succ s0 T
      omega
    have hnot : ¬ (1 ≤ stepN s0 T ∧ T < stepT s0 (stepN s0 T)) :=
      Nat.find_min (exists_stepIndex s0 T) hlt
    have hnotlt : ¬ T < stepT s0 (stepN s0 T) := fun h => hnot ⟨hpos, h⟩
    exact le_of_not_gt hnotlt

lemma stepN_of_mem_Ico (s0 : HalfArcState C) {N : ℕ} {T : ℝ}
    (hT0 : stepT s0 N ≤ T) (hT1 : T < stepT s0 (N + 1)) :
    stepN s0 T = N := by
  have hle : stepIndex s0 T ≤ N + 1 :=
    stepIndex_min s0 T (Nat.succ_pos N) hT1
  have hge : N + 1 ≤ stepIndex s0 T := by
    by_contra hnot
    have hnle : stepIndex s0 T ≤ N :=
      Nat.lt_succ_iff.mp (lt_of_not_ge hnot)
    have hspec := (stepIndex_spec s0 T).2
    have hmono := stepT_mono s0 hnle
    linarith
  have hindex : stepIndex s0 T = N + 1 := le_antisymm hle hge
  rw [stepN, hindex]
  omega


/-- The level arc of the `n`-th step state, shifted by a time offset `u`. -/
noncomputable def halfArcStepArc (s0 : HalfArcState C) (n : ℕ) (u : ℝ) : X :=
  regularLevelArc (C.φ (stepState s0 n).center) ε
    ((stepState s0 n).param + u)

/-- The forward flow along the half-arc cover starting at `s0`. -/
noncomputable def halfArcFlow (s0 : HalfArcState C) (T : ℝ) : X :=
  let n := stepN s0 T
  regularLevelArc (C.φ (stepState s0 n).center) ε
    ((stepState s0 n).param + (T - stepT s0 n))

lemma halfArcStepArc_boundary (s0 : HalfArcState C) (n : ℕ) :
    halfArcStepArc s0 n (stepTimeAt s0 n) = halfArcStepArc s0 (n + 1) 0 := by
  have h := (stepState s0 n).nextState_point
  have h' : (stepState s0 n).nextState.point =
      (stepState s0 n).exitPoint := h
  simpa [halfArcStepArc, stepState_succ, stepTimeAt, HalfArcState.point,
    HalfArcState.exitPoint, HalfArcState.stepTime] using h'.symm

lemma halfArcStepArc_param_mem_full (s0 : HalfArcState C) (n : ℕ) {u : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ stepTimeAt s0 n) :
    (stepState s0 n).param + u ∈
      regularLevelInterval (C.φ (stepState s0 n).center (stepState s0 n).center)
        (C.δ (stepState s0 n).center) := by
  exact add_mem_full_of_nonneg_le_half
    (stepState s0 n).param_mem hu0 (by simpa [stepTimeAt, HalfArcState.stepTime] using hu)

lemma halfArcFlow_mem (s0 : HalfArcState C) {T : ℝ} (hT : 0 ≤ T) :
    halfArcFlow s0 T ∈ {y : X | y ∈ U ∧ G y = ε} := by
  let n := stepN s0 T
  have h0 : stepT s0 n ≤ T := stepT_stepN_le s0 T hT
  have h1 : T < stepT s0 (n + 1) := stepT_stepN_lt s0 T
  have hun : T - stepT s0 n ∈ Set.Icc (0 : ℝ) (stepTimeAt s0 n) := by
    constructor
    · linarith
    · have hsucc : stepT s0 (n + 1) = stepT s0 n + stepTimeAt s0 n := stepT_succ s0 n
      linarith
  have hmem := halfArcStepArc_param_mem_full s0 n hun.1 hun.2
  have hflow : halfArcFlow s0 T =
      regularLevelArc (C.φ (stepState s0 n).center) ε
        ((stepState s0 n).param + (T - stepT s0 n)) := rfl
  rw [hflow]
  exact C.arc_mem (stepState s0 n).center (stepState s0 n).center_mem
    ((stepState s0 n).param + (T - stepT s0 n)) hmem

lemma halfArcFlow_eq_stepArc_of_mem_Icc (s0 : HalfArcState C) {n : ℕ} {T : ℝ}
    (h0 : stepT s0 n ≤ T) (h1 : T ≤ stepT s0 (n + 1)) :
    halfArcFlow s0 T = halfArcStepArc s0 n (T - stepT s0 n) := by
  by_cases hlt : T < stepT s0 (n + 1)
  · have hn : stepN s0 T = n := stepN_of_mem_Ico s0 h0 hlt
    simp [halfArcFlow, halfArcStepArc, hn]
  · have hTeq : T = stepT s0 (n + 1) := le_antisymm h1 (le_of_not_gt hlt)
    subst hTeq
    have hn : stepN s0 (stepT s0 (n + 1)) = n + 1 := by
      apply stepN_of_mem_Ico s0 le_rfl
      exact stepT_strictMono s0 (Nat.lt_succ_self (n + 1))
    have hsub : stepT s0 (n + 1) - stepT s0 n = stepTimeAt s0 n := by
      rw [stepT_succ]
      ring
    have hflow : halfArcFlow s0 (stepT s0 (n + 1)) =
        halfArcStepArc s0 (n + 1) 0 := by
      simp only [halfArcFlow, halfArcStepArc, hn]
      rw [show stepT s0 (n + 1) - stepT s0 (n + 1) = 0 by ring, add_zero]
    rw [hflow, hsub, halfArcStepArc_boundary s0 n]



/-- The total affine continuation of the `n`-th step arc. -/
noncomputable def flowSeg (s0 : HalfArcState C) (n : ℕ) (T : ℝ) : X :=
  regularLevelArc (C.φ (stepState s0 n).center) ε
    ((stepState s0 n).param + (T - stepT s0 n))

lemma flowSeg_continuousAt (s0 : HalfArcState C) (n : ℕ) (T : ℝ)
    (harg : (stepState s0 n).param + (T - stepT s0 n) ∈
      regularLevelInterval (C.φ (stepState s0 n).center (stepState s0 n).center)
        (C.δ (stepState s0 n).center)) :
    ContinuousAt (flowSeg s0 n) T := by
  have harc := regularLevelArc_continuousOn (stepState s0 n).local
  have hcont_arg : ContinuousAt
      (fun U : ℝ => (stepState s0 n).param + (U - stepT s0 n)) T := by
    fun_prop
  have harc_at := harc.continuousAt ((isOpen_regularLevelInterval _ _).mem_nhds harg)
  exact ContinuousAt.comp (g := regularLevelArc (C.φ (stepState s0 n).center) ε)
    (f := fun U : ℝ => (stepState s0 n).param + (U - stepT s0 n)) harc_at hcont_arg

lemma halfArcFlow_eq_flowSeg_of_mem_Icc (s0 : HalfArcState C) {n : ℕ} {T : ℝ}
    (h0 : stepT s0 n ≤ T) (h1 : T ≤ stepT s0 (n + 1)) :
    halfArcFlow s0 T = flowSeg s0 n T := by
  simpa [flowSeg, halfArcStepArc] using halfArcFlow_eq_stepArc_of_mem_Icc s0 h0 h1

lemma halfArcFlow_eq_flowSeg_of_mem_Ico (s0 : HalfArcState C) {n : ℕ} {T : ℝ}
    (h0 : stepT s0 n ≤ T) (h1 : T < stepT s0 (n + 1)) :
    halfArcFlow s0 T = flowSeg s0 n T :=
  halfArcFlow_eq_flowSeg_of_mem_Icc s0 h0 h1.le

lemma halfArcFlow_zero (s0 : HalfArcState C) :
    halfArcFlow s0 0 = flowSeg s0 0 0 := by
  apply halfArcFlow_eq_flowSeg_of_mem_Icc s0 (n := 0)
  · simp
  · exact (stepTimeAt_pos s0 0).le.trans_eq (by simp [stepT_succ])



lemma flowSeg_eq_of_boundary (s0 : HalfArcState C) (n : ℕ) :
    ∃ η > 0, ∀ h : ℝ, |h| < η →
      flowSeg s0 (n + 1) (stepT s0 (n + 1) + h) =
        flowSeg s0 n (stepT s0 (n + 1) + h) := by
  obtain ⟨η, hηpos, hη⟩ := (stepState s0 n).exists_local_translation
  refine ⟨η, hηpos, ?_⟩
  intro h hh
  have h' := hη h hh
  simp only [flowSeg, stepState_succ, stepT_succ, stepTimeAt, HalfArcState.stepTime] at h' ⊢
  have hL : (stepT s0 n + C.δ (stepState s0 n).center / 2 + h) -
      (stepT s0 n + C.δ (stepState s0 n).center / 2) = h := by ring
  have hR : (stepT s0 n + C.δ (stepState s0 n).center / 2 + h) - stepT s0 n =
      C.δ (stepState s0 n).center / 2 + h := by ring
  rw [hL, hR]
  simpa [add_assoc] using h'

lemma halfArcFlow_eq_flowSeg_of_boundary (s0 : HalfArcState C) (n : ℕ) :
    ∃ η > 0, ∀ h : ℝ, |h| < η →
      halfArcFlow s0 (stepT s0 (n + 1) + h) =
        flowSeg s0 (n + 1) (stepT s0 (n + 1) + h) := by
  obtain ⟨η1, hη1pos, hseg⟩ := flowSeg_eq_of_boundary s0 n
  let η : ℝ := min η1 (min (stepTimeAt s0 n) (stepTimeAt s0 (n + 1)))
  have hηpos : 0 < η := by
    dsimp [η]
    exact lt_min hη1pos (lt_min (stepTimeAt_pos s0 n) (stepTimeAt_pos s0 (n + 1)))
  refine ⟨η, hηpos, ?_⟩
  intro h hh
  have hη1 : |h| < η1 := lt_of_lt_of_le hh (min_le_left _ _)
  have hηn : |h| < stepTimeAt s0 n := by
    have := lt_of_lt_of_le hh (le_trans (min_le_right _ _) (min_le_left _ _))
    exact this
  have hηn1 : |h| < stepTimeAt s0 (n + 1) := by
    have := lt_of_lt_of_le hh (le_trans (min_le_right _ _) (min_le_right _ _))
    exact this
  by_cases hsign : 0 ≤ h
  · have hI0 : stepT s0 (n + 1) ≤ stepT s0 (n + 1) + h := by linarith
    have hI1 : stepT s0 (n + 1) + h < stepT s0 (n + 2) := by
      have hsucc : stepT s0 (n + 2) = stepT s0 (n + 1) + stepTimeAt s0 (n + 1) := by
        simpa [Nat.add_assoc] using stepT_succ s0 (n + 1)
      have hlt := abs_lt.mp hηn1
      rw [hsucc]
      linarith [hlt.2]
    rw [halfArcFlow_eq_flowSeg_of_mem_Ico s0 hI0 hI1]
  · have hneg : h < 0 := lt_of_not_ge hsign
    have hI0 : stepT s0 n ≤ stepT s0 (n + 1) + h := by
      have hsucc : stepT s0 (n + 1) = stepT s0 n + stepTimeAt s0 n := stepT_succ s0 n
      have hlt := abs_lt.mp hηn
      rw [hsucc]
      linarith [hlt.1]
    have hI1 : stepT s0 (n + 1) + h < stepT s0 (n + 1) := by linarith
    rw [halfArcFlow_eq_flowSeg_of_mem_Ico s0 hI0 hI1]
    exact (hseg h hη1).symm



lemma halfArcStepArc_continuousOn_Icc (s0 : HalfArcState C) (n : ℕ) :
    ContinuousOn (halfArcStepArc s0 n) (Set.Icc 0 (stepTimeAt s0 n)) := by
  have hcont_arc := regularLevelArc_continuousOn (stepState s0 n).local
  have hcont_aff : Continuous (fun u : ℝ => (stepState s0 n).param + u) := by fun_prop
  have hmaps : Set.MapsTo (fun u : ℝ => (stepState s0 n).param + u)
      (Set.Icc 0 (stepTimeAt s0 n))
      (regularLevelInterval (C.φ (stepState s0 n).center (stepState s0 n).center)
        (C.δ (stepState s0 n).center)) := by
    intro u hu
    exact halfArcStepArc_param_mem_full s0 n hu.1 hu.2
  have hcont := hcont_arc.comp hcont_aff.continuousOn hmaps
  change ContinuousOn (fun u : ℝ => regularLevelArc (C.φ (stepState s0 n).center) ε
    ((stepState s0 n).param + u)) (Set.Icc 0 (stepTimeAt s0 n))
  exact hcont


/-- Locally at any positive time, the flow is the affine continuation of the active step
arc. -/
lemma halfArcFlow_eventuallyEq_flowSeg (s0 : HalfArcState C) {T : ℝ} (hT : 0 < T) :
    halfArcFlow s0 =ᶠ[𝓝 T] flowSeg s0 (stepN s0 T) := by
  let n := stepN s0 T
  have h0 : stepT s0 n ≤ T := stepT_stepN_le s0 T hT.le
  have h1 : T < stepT s0 (n + 1) := stepT_stepN_lt s0 T
  by_cases hstrict : stepT s0 n < T
  · have hmem : Set.Ioo (stepT s0 n) (stepT s0 (n + 1)) ∈ 𝓝 T :=
      (isOpen_Ioo).mem_nhds ⟨hstrict, h1⟩
    filter_upwards [hmem] with x hx
    exact halfArcFlow_eq_flowSeg_of_mem_Ico s0 hx.1.le hx.2
  · have hTeq : T = stepT s0 n := le_antisymm (le_of_not_gt hstrict) h0
    have hnpos : 0 < n := by
      by_contra hnot
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos hnot
      rw [hn0] at hTeq
      simp [stepT] at hTeq
      linarith
    let m := n - 1
    have hm : m + 1 = n := Nat.sub_add_cancel (show 1 ≤ n from hnpos)
    have hT_boundary : T = stepT s0 (m + 1) := by
      rw [hm]
      exact hTeq
    obtain ⟨η, hηpos, hη⟩ := halfArcFlow_eq_flowSeg_of_boundary s0 m
    have hevlocal : ∀ᶠ x in 𝓝 T, halfArcFlow s0 x = flowSeg s0 (m + 1) x := by
      filter_upwards [Metric.ball_mem_nhds T hηpos] with x hx
      have hx' : |x - T| < η := by
        simpa [Metric.mem_ball, Real.dist_eq] using hx
      have h := hη (x - T) hx'
      rw [← hT_boundary] at h
      simpa [add_sub_cancel] using h
    have hn_eq : stepN s0 T = m + 1 := by
      have : stepN s0 T = n := rfl
      rw [this, ← hm]
    filter_upwards [hevlocal] with x hx
    rw [hn_eq]
    exact hx

lemma halfArcFlow_continuousAt (s0 : HalfArcState C) {T : ℝ} (hT : 0 < T) :
    ContinuousAt (halfArcFlow s0) T := by
  let n := stepN s0 T
  have h0 : stepT s0 n ≤ T := stepT_stepN_le s0 T hT.le
  have h1 : T < stepT s0 (n + 1) := stepT_stepN_lt s0 T
  have harg : (stepState s0 n).param + (T - stepT s0 n) ∈
      regularLevelInterval (C.φ (stepState s0 n).center (stepState s0 n).center)
        (C.δ (stepState s0 n).center) := by
    have hu0 : 0 ≤ T - stepT s0 n := by linarith
    have hu1 : T - stepT s0 n ≤ stepTimeAt s0 n := by
      have := stepT_succ s0 n
      linarith
    exact halfArcStepArc_param_mem_full s0 n hu0 hu1
  have hcont_seg : ContinuousAt (flowSeg s0 n) T := flowSeg_continuousAt s0 n T harg
  have hev := halfArcFlow_eventuallyEq_flowSeg s0 hT
  exact hcont_seg.congr hev.symm

lemma halfArcFlow_continuousWithinAt_zero (s0 : HalfArcState C) :
    ContinuousWithinAt (halfArcFlow s0) (Set.Ici (0 : ℝ)) 0 := by
  have hstepT1 : stepT s0 1 = stepTimeAt s0 0 := by simp [stepT]
  have hcont_step : ContinuousOn (halfArcStepArc s0 0)
      (Set.Icc (0 : ℝ) (stepT s0 1)) := by
    rw [hstepT1]
    exact halfArcStepArc_continuousOn_Icc s0 0
  have hEq : Set.EqOn (halfArcFlow s0) (halfArcStepArc s0 0)
      (Set.Icc (0 : ℝ) (stepT s0 1)) := by
    intro T hT
    have h := halfArcFlow_eq_stepArc_of_mem_Icc s0 (n := 0) (T := T)
      (by simpa using hT.1) (by simpa using hT.2)
    simpa using h
  have hcont_Icc : ContinuousOn (halfArcFlow s0) (Set.Icc (0 : ℝ) (stepT s0 1)) :=
    hcont_step.congr hEq
  have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (stepT s0 1) := by
    constructor
    · exact le_rfl
    · rw [hstepT1]
      exact (stepTimeAt_pos s0 0).le
  have hcw : ContinuousWithinAt (halfArcFlow s0) (Set.Icc (0 : ℝ) (stepT s0 1)) 0 :=
    hcont_Icc.continuousWithinAt hmem0
  have hmem_nhds : Set.Icc (0 : ℝ) (stepT s0 1) ∈ 𝓝[Set.Ici (0 : ℝ)] (0 : ℝ) := by
    have hpos : (0 : ℝ) < stepT s0 1 := by
      rw [hstepT1]
      exact stepTimeAt_pos s0 0
    change Set.Ici (0 : ℝ) ∩ Set.Iic (stepT s0 1) ∈ 𝓝[Set.Ici (0 : ℝ)] (0 : ℝ)
    exact inter_mem_iff.mpr ⟨self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hpos)⟩
  exact hcw.mono_of_mem_nhdsWithin hmem_nhds

lemma halfArcFlow_continuousOn_Ici (s0 : HalfArcState C) :
    ContinuousOn (halfArcFlow s0) (Set.Ici (0 : ℝ)) := by
  intro T hT
  rcases eq_or_lt_of_le hT with rfl | hpos
  · exact halfArcFlow_continuousWithinAt_zero s0
  · exact (halfArcFlow_continuousAt s0 hpos).continuousWithinAt



/-- Two regular-level arcs in a finite half-arc cover that meet at a point agree, with the
same parameter shift, in a neighborhood of that point. -/
lemma regularLevelArc_eq_near_of_eq (C : IsFiniteRegularLevelHalfArcCover U G ε)
    {q₁ q₂ : X} (hq₁ : q₁ ∈ C.centers) (hq₂ : q₂ ∈ C.centers)
    {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ regularLevelInterval (C.φ q₁ q₁) (C.δ q₁))
    (ht₂ : t₂ ∈ regularLevelInterval (C.φ q₂ q₂) (C.δ q₂))
    (heq : regularLevelArc (C.φ q₁) ε t₁ = regularLevelArc (C.φ q₂) ε t₂) :
    ∃ η > 0, ∀ h : ℝ, |h| < η →
      regularLevelArc (C.φ q₁) ε (t₁ + h) =
        regularLevelArc (C.φ q₂) ε (t₂ + h) := by
  classical
  let φ₁ := C.φ q₁
  let φ₂ := C.φ q₂
  let δ₁ := C.δ q₁
  let δ₂ := C.δ q₂
  have hloc₁ : IsRegularLevelLocalCoordinate G ε q₁ φ₁ δ₁ := (C.isCoord q₁ hq₁).1
  have hloc₂ : IsRegularLevelLocalCoordinate G ε q₂ φ₂ δ₂ := (C.isCoord q₂ hq₂).1
  let p := regularLevelArc φ₁ ε t₁
  have hp_eq : p = regularLevelArc φ₂ ε t₂ := by
    simpa [p, φ₁, φ₂] using heq
  have hsrc₁ : p ∈ φ₁.source := regularLevelArc_mem_source hloc₁ ht₁
  have hsrc₂ : p ∈ φ₂.source := by
    rw [hp_eq]
    exact regularLevelArc_mem_source hloc₂ ht₂
  have hp_overlap : p ∈ φ₁.source ∩ φ₂.source := ⟨hsrc₁, hsrc₂⟩
  obtain ⟨c, hc⟩ := regularLevel_localCoordinate_translation hloc₁ hloc₂ hp_overlap
  have hpcoord₁ : φ₁ p = (ε : ℂ) + ((t₁ : ℝ) : ℂ) * Complex.I :=
    regularLevelArc_coord hloc₁ ht₁
  have hpcoord₂ : φ₂ p = (ε : ℂ) + ((t₂ : ℝ) : ℂ) * Complex.I := by
    rw [hp_eq]
    exact regularLevelArc_coord hloc₂ ht₂
  have hc_p := hc p (mem_connectedComponentIn hp_overlap)
  have hc_eq : c = t₂ - t₁ := by
    have key : (ε : ℂ) + ((t₂ : ℝ) : ℂ) * Complex.I =
        ((ε : ℂ) + ((t₁ : ℝ) : ℂ) * Complex.I) + (c : ℂ) * Complex.I := by
      rw [← hpcoord₁, ← hpcoord₂]
      exact hc_p
    have him := congrArg Complex.im key
    simp [Complex.add_im, Complex.mul_im] at him
    linarith
  let x : ℝ → X := fun h => regularLevelArc φ₁ ε (t₁ + h)
  have hx0 : x 0 = p := by simp [x, p]
  have hcont_aff : Continuous (fun h : ℝ => t₁ + h) := by fun_prop
  have hcont_arc : ContinuousOn (regularLevelArc φ₁ ε) (regularLevelInterval (φ₁ q₁) δ₁) :=
    regularLevelArc_continuousOn hloc₁
  have hcont_x0 : ContinuousAt x 0 := by
    have hmem : t₁ + 0 ∈ regularLevelInterval (φ₁ q₁) δ₁ := by simpa using ht₁
    have harc_at : ContinuousAt (regularLevelArc φ₁ ε) (t₁ + 0) :=
      hcont_arc.continuousAt ((isOpen_regularLevelInterval (φ₁ q₁) δ₁).mem_nhds hmem)
    have haff_at : ContinuousAt (fun h : ℝ => t₁ + h) 0 := hcont_aff.continuousAt
    exact ContinuousAt.comp (g := regularLevelArc φ₁ ε)
      (f := fun h : ℝ => t₁ + h) harc_at haff_at
  have hevI : ∀ᶠ h in 𝓝 (0 : ℝ), t₁ + h ∈ regularLevelInterval (φ₁ q₁) δ₁ :=
    hcont_aff.continuousAt.eventually
      ((isOpen_regularLevelInterval (φ₁ q₁) δ₁).mem_nhds (by simpa using ht₁))
  have hevS' : ∀ᶠ h in 𝓝 (0 : ℝ), x h ∈ φ₂.source := by
    have hx0mem : x 0 ∈ φ₂.source := by rw [hx0]; exact hsrc₂
    exact hcont_x0.eventually (φ₂.open_source.mem_nhds hx0mem)
  obtain ⟨η, hηpos, hη⟩ := Metric.eventually_nhds_iff.mp (hevI.and hevS')
  refine ⟨η, hηpos, ?_⟩
  intro h hh
  have hhIoo : h ∈ Set.Ioo (-η) η := by
    have := abs_lt.mp hh
    exact ⟨this.1, this.2⟩
  have hηh := hη (by simpa [Real.dist_eq] using hh)
  have hmem_int : t₁ + h ∈ regularLevelInterval (φ₁ q₁) δ₁ := hηh.1
  have hsrc'_h : x h ∈ φ₂.source := hηh.2
  have hmaps : Set.MapsTo (fun u : ℝ => t₁ + u) (Set.Ioo (-η) η)
      (regularLevelInterval (φ₁ q₁) δ₁) := by
    intro u hu
    have hu_abs : |u| < η := abs_lt.mpr ⟨hu.1, hu.2⟩
    exact (hη (by simpa [Real.dist_eq] using hu_abs)).1
  have hcont_x_on : ContinuousOn x (Set.Ioo (-η) η) :=
    hcont_arc.comp hcont_aff.continuousOn hmaps
  have hImgPre : IsPreconnected (x '' Set.Ioo (-η) η) :=
    isPreconnected_Ioo.image x hcont_x_on
  have hImgSub : x '' Set.Ioo (-η) η ⊆ φ₁.source ∩ φ₂.source := by
    rintro y ⟨u, hu, rfl⟩
    have hu_abs : |u| < η := abs_lt.mpr ⟨hu.1, hu.2⟩
    have hcu := hη (by simpa [Real.dist_eq] using hu_abs)
    exact ⟨regularLevelArc_mem_source hloc₁ hcu.1, hcu.2⟩
  have h0Ioo : (0 : ℝ) ∈ Set.Ioo (-η) η := ⟨by linarith, hηpos⟩
  have h0Img : p ∈ x '' Set.Ioo (-η) η := ⟨0, h0Ioo, hx0⟩
  have hImgComp : x '' Set.Ioo (-η) η ⊆
      connectedComponentIn (φ₁.source ∩ φ₂.source) p :=
    hImgPre.subset_connectedComponentIn h0Img hImgSub
  have hxcomp : x h ∈ connectedComponentIn (φ₁.source ∩ φ₂.source) p :=
    hImgComp ⟨h, hhIoo, rfl⟩
  have htrans_h := hc (x h) hxcomp
  have hcoord_φ₁ : φ₁ (x h) = (ε : ℂ) + ((t₁ + h : ℝ) : ℂ) * Complex.I :=
    regularLevelArc_coord hloc₁ hmem_int
  have hcoord_φ₂ : φ₂ (x h) = (ε : ℂ) + ((t₂ + h : ℝ) : ℂ) * Complex.I := by
    calc φ₂ (x h) = φ₁ (x h) + (c : ℂ) * Complex.I := htrans_h
      _ = ((ε : ℂ) + ((t₁ + h : ℝ) : ℂ) * Complex.I) + (c : ℂ) * Complex.I := by
            rw [hcoord_φ₁]
      _ = (ε : ℂ) + (((t₁ + h : ℝ) : ℂ) + (c : ℂ)) * Complex.I := by ring
      _ = (ε : ℂ) + ((t₂ + h : ℝ) : ℂ) * Complex.I := by
            congr 2
            have hsum : (t₁ + h) + c = t₂ + h := by linarith [hc_eq]
            rw [← Complex.ofReal_add]
            exact congrArg (fun r : ℝ => (r : ℂ)) hsum
  have hGx : G (x h) = ε := regularLevelArc_G hloc₁ hmem_int
  have harc₂ := regularLevelArc_eq_of_mem_source hloc₂ hsrc'_h hGx
  have him₂ : (φ₂ (x h)).im = t₂ + h := by
    rw [hcoord_φ₂]
    simp
  rw [him₂] at harc₂
  exact harc₂.symm



/-- The centre of the `n`-th step box. -/
noncomputable def stepCenter (s0 : HalfArcState C) (n : ℕ) : X :=
  (stepState s0 n).center

/-- The absolute level parameter of the `n`-th step box. -/
noncomputable def stepParam (s0 : HalfArcState C) (n : ℕ) : ℝ :=
  (stepState s0 n).param

/-- The level parameter of the `n`-th step box relative to its centre coordinate. -/
noncomputable def stepRelParam (s0 : HalfArcState C) (n : ℕ) : ℝ :=
  stepParam s0 n - (C.φ (stepCenter s0 n) (stepCenter s0 n)).im

lemma stepRelParam_mem_half (s0 : HalfArcState C) (n : ℕ) :
    |stepRelParam s0 n| < C.δ (stepCenter s0 n) / 2 := by
  simpa [regularLevelInterval, stepRelParam, stepParam, stepCenter, abs_sub_comm] using
    (stepState s0 n).param_mem

/-- A maximum box radius among the finitely many centres. -/
noncomputable def maxDelta (s0 : HalfArcState C) : ℝ :=
  (C.centers.image (fun q => C.δ q)).max'
    ⟨_, Finset.mem_image.mpr ⟨s0.center, s0.center_mem, rfl⟩⟩

lemma maxDelta_pos (s0 : HalfArcState C) : 0 < maxDelta s0 := by
  have hmem := Finset.max'_mem (C.centers.image (fun q => C.δ q))
    ⟨_, Finset.mem_image.mpr ⟨s0.center, s0.center_mem, rfl⟩⟩
  rcases Finset.mem_image.mp hmem with ⟨q, hq, hqeq⟩
  have hmax_eq : maxDelta s0 = C.δ q := by
    simpa [maxDelta] using hqeq.symm
  rw [hmax_eq]
  exact (C.isCoord q hq).1.1

lemma delta_le_maxDelta (s0 : HalfArcState C) {q : X} (hq : q ∈ C.centers) :
    C.δ q ≤ maxDelta s0 := by
  exact Finset.le_max' (C.centers.image (fun q => C.δ q)) (C.δ q)
    (Finset.mem_image.mpr ⟨q, hq, rfl⟩)

/-- There are two visit times of the same box, one past `maxDelta` and the second later by
more than `maxDelta`. -/
lemma exists_repeated_center_large_gap (s0 : HalfArcState C) :
    ∃ (q : X), q ∈ C.centers ∧ ∃ a b : ℕ,
      a < b ∧ stepCenter s0 a = q ∧ stepCenter s0 b = q ∧
      2 * maxDelta s0 ≤ stepT s0 a ∧
      stepT s0 a + maxDelta s0 < stepT s0 b := by
  classical
  let idx : ℕ → ↥C.centers := fun n =>
    ⟨stepCenter s0 n, (stepState s0 n).center_mem⟩
  obtain ⟨qidx, hqinf⟩ := Finite.exists_infinite_fiber (f := idx)
  let q : X := qidx.1
  have hqmem : q ∈ C.centers := qidx.2
  have hfiber : ({n : ℕ | idx n = qidx}).Infinite := by
    simpa [Set.preimage, Set.mem_singleton_iff] using Set.infinite_coe_iff.mp hqinf
  have hcenter_of_mem : ∀ n, idx n = qidx → stepCenter s0 n = q := by
    intro n hn
    have := congrArg Subtype.val hn
    simpa [idx, q] using this
  obtain ⟨N, hN⟩ := stepT_unbounded s0 (2 * maxDelta s0)
  obtain ⟨a, ha_mem, hNa⟩ := hfiber.exists_gt N
  have ha_center : stepCenter s0 a = q := hcenter_of_mem a ha_mem
  have hTa : 2 * maxDelta s0 ≤ stepT s0 a := by
    have hmono := stepT_mono s0 (le_of_lt hNa)
    linarith [hN]
  obtain ⟨M, hM⟩ := stepT_unbounded s0 (stepT s0 a + maxDelta s0)
  obtain ⟨b, hb_mem, hMb⟩ := hfiber.exists_gt M
  have hb_center : stepCenter s0 b = q := hcenter_of_mem b hb_mem
  have hTb : stepT s0 a + maxDelta s0 < stepT s0 b := by
    have hmono := stepT_mono s0 (le_of_lt hMb)
    linarith [hM]
  have hab : a < b := by
    by_contra hnot
    have hba : b ≤ a := le_of_not_gt hnot
    have hmono := stepT_mono s0 hba
    linarith [hTb, maxDelta_pos s0]
  exact ⟨q, hqmem, a, b, hab, ha_center, hb_center, hTa, hTb⟩



lemma stepArc_param_mem_full_of_pos (s0 : HalfArcState C) {T : ℝ} (hT : 0 < T) :
    (stepState s0 (stepN s0 T)).param +
        (T - stepT s0 (stepN s0 T)) ∈
      regularLevelInterval
        (C.φ (stepState s0 (stepN s0 T)).center (stepState s0 (stepN s0 T)).center)
        (C.δ (stepState s0 (stepN s0 T)).center) := by
  let n := stepN s0 T
  have h0 : stepT s0 n ≤ T := stepT_stepN_le s0 T hT.le
  have h1 : T < stepT s0 (n + 1) := stepT_stepN_lt s0 T
  have hu0 : 0 ≤ T - stepT s0 n := by linarith
  have hu1 : T - stepT s0 n ≤ stepTimeAt s0 n := by
    have := stepT_succ s0 n
    linarith
  exact halfArcStepArc_param_mem_full s0 n hu0 hu1

/-- Locally at every positive time, the flow is an arc of one of the finitely many boxes,
with a fixed parameter. -/
lemma halfArcFlow_eventuallyEq_arc (s0 : HalfArcState C) {T : ℝ} (hT : 0 < T) :
    ∃ (q : X), q ∈ C.centers ∧ ∃ u : ℝ,
      u ∈ regularLevelInterval (C.φ q q) (C.δ q) ∧
      ∀ᶠ h in 𝓝 (0 : ℝ),
        halfArcFlow s0 (T + h) = regularLevelArc (C.φ q) ε (u + h) := by
  classical
  let n := stepN s0 T
  let q := (stepState s0 n).center
  let u := (stepState s0 n).param + (T - stepT s0 n)
  have hq : q ∈ C.centers := (stepState s0 n).center_mem
  have hu : u ∈ regularLevelInterval (C.φ q q) (C.δ q) := by
    simpa [n, q, u] using stepArc_param_mem_full_of_pos s0 hT
  refine ⟨q, hq, u, hu, ?_⟩
  have hev := halfArcFlow_eventuallyEq_flowSeg s0 hT
  have htend : Tendsto (fun h : ℝ => T + h) (𝓝 0) (𝓝 T) := by
    have : ContinuousAt (fun h : ℝ => T + h) 0 := by fun_prop
    simpa using this.tendsto
  have hev_h : ∀ᶠ h in 𝓝 (0 : ℝ), halfArcFlow s0 (T + h) = flowSeg s0 n (T + h) :=
    htend.eventually hev
  filter_upwards [hev_h] with h hh
  rw [hh]
  change regularLevelArc (C.φ q) ε ((stepState s0 n).param +
    ((T + h) - stepT s0 n)) = regularLevelArc (C.φ q) ε (u + h)
  congr 1
  simp only [u]
  ring



/-- At a positive step boundary, the flow is locally the arc of the step box. -/
lemma halfArcFlow_eventuallyEq_arc_at_step (s0 : HalfArcState C) {a : ℕ} (ha : 0 < a) :
    ∀ᶠ h in 𝓝 (0 : ℝ),
      halfArcFlow s0 (stepT s0 a + h) =
        regularLevelArc (C.φ (stepCenter s0 a)) ε
          ((stepState s0 a).param + h) := by
  have hTpos : 0 < stepT s0 a := by
    have h0 : stepT s0 0 = 0 := stepT_zero s0
    have hmono := stepT_strictMono s0 ha
    simpa [h0] using hmono
  have hstepN : stepN s0 (stepT s0 a) = a := by
    apply stepN_of_mem_Ico s0 le_rfl
    exact stepT_strictMono s0 (Nat.lt_succ_self a)
  have hev := halfArcFlow_eventuallyEq_flowSeg s0 hTpos
  have htend : Tendsto (fun h : ℝ => stepT s0 a + h) (𝓝 0) (𝓝 (stepT s0 a)) := by
    have : ContinuousAt (fun h : ℝ => stepT s0 a + h) 0 := by fun_prop
    simpa using this.tendsto
  have hev_h : ∀ᶠ h in 𝓝 (0 : ℝ),
      halfArcFlow s0 (stepT s0 a + h) = flowSeg s0 (stepN s0 (stepT s0 a)) (stepT s0 a + h) :=
    htend.eventually hev
  filter_upwards [hev_h] with h hh
  rw [hh, hstepN]
  change regularLevelArc (C.φ (stepCenter s0 a)) ε
      ((stepState s0 a).param + ((stepT s0 a + h) - stepT s0 a)) = _
  congr 1
  ring



/-- The open parameter interval of the level arcs around a box centre. -/
noncomputable def levelArcParamSet (C : IsFiniteRegularLevelHalfArcCover U G ε) (q : X) :
    Set ℝ := Set.Ioo (-(C.δ q)) (C.δ q)

/-- The clopen propagation set for periodicity: parameters `s` for which the flow at time
`T0 + s` agrees locally with the `q`-arc centred at parameter zero. -/
noncomputable def clopenPeriodSet (s0 : HalfArcState C) (q : X) (T0 : ℝ) :
    Set ↥(levelArcParamSet C q) :=
  {s | ∀ᶠ h in 𝓝 (0 : ℝ),
    halfArcFlow s0 (T0 + s.1 + h) =
      regularLevelArc (C.φ q) ε ((C.φ q q).im + s.1 + h)}

lemma isOpen_clopenPeriodSet (s0 : HalfArcState C) (q : X) (T0 : ℝ) :
    IsOpen (clopenPeriodSet s0 q T0) := by
  classical
  rw [isOpen_iff_forall_mem_open]
  intro s hs
  obtain ⟨η, hηpos, hη⟩ := Metric.eventually_nhds_iff.mp hs
  have hsIoo : s.1 ∈ Set.Ioo (-(C.δ q)) (C.δ q) := s.2
  let ρ : ℝ := min (s.1 + C.δ q) (C.δ q - s.1)
  have hρpos : 0 < ρ := lt_min (by linarith [hsIoo.1]) (by linarith [hsIoo.2])
  let ε : ℝ := min (η / 2) (ρ / 2)
  have hεpos : 0 < ε := lt_min (half_pos hηpos) (half_pos hρpos)
  let U : Set ↥(levelArcParamSet C q) := {s' | dist s'.1 s.1 < ε}
  refine ⟨U, ?_, ?_, ?_⟩
  · intro s' hs'
    have hs'U : dist s'.1 s.1 < ε := hs'
    have hdist : |s'.1 - s.1| < ε := by simpa [Real.dist_eq] using hs'U
    have hεle : ε ≤ ρ / 2 := min_le_right _ _
    have hεlt_rho : ε < ρ := lt_of_le_of_lt hεle (half_lt_self hρpos)
    have hdistρ : |s'.1 - s.1| < ρ := lt_trans hdist hεlt_rho
    have hlow : -(C.δ q) < s'.1 := by
      have h1 : |s'.1 - s.1| < s.1 + C.δ q :=
        lt_of_lt_of_le hdistρ (min_le_left _ _)
      have := abs_lt.mp h1
      linarith [this.1]
    have hhigh : s'.1 < C.δ q := by
      have h1 : |s'.1 - s.1| < C.δ q - s.1 :=
        lt_of_lt_of_le hdistρ (min_le_right _ _)
      have := abs_lt.mp h1
      linarith [this.2]
    have hs'J : s'.1 ∈ Set.Ioo (-(C.δ q)) (C.δ q) := ⟨hlow, hhigh⟩
    simp only [clopenPeriodSet, Set.mem_ofPred_eq]
    have hball0 : Metric.ball (0 : ℝ) ε ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hεpos
    filter_upwards [hball0] with h hh
    have hhdist : |h| < ε := by simpa [Real.dist_eq] using hh
    have hdist_sum : dist ((s'.1 - s.1) + h) 0 < η := by
      have h1 : |(s'.1 - s.1) + h| ≤ |s'.1 - s.1| + |h| := abs_add_le _ _
      have hlt : |(s'.1 - s.1) + h| < 2 * ε := by linarith
      have hle : 2 * ε ≤ η := by
        have := min_le_left (η / 2) (ρ / 2)
        dsimp [ε]
        linarith
      have hlt2 : |(s'.1 - s.1) + h| < η := lt_of_lt_of_le hlt hle
      simpa [Real.dist_eq] using hlt2
    have hEq := hη hdist_sum
    convert hEq using 1 <;> ring_nf
  · have hUeq : U = (fun s' : ↥(levelArcParamSet C q) => s'.1) ⁻¹' Metric.ball s.1 ε := rfl
    rw [hUeq]
    exact Metric.isOpen_ball.preimage continuous_subtype_val
  · simp [U, hεpos]



lemma isClosed_clopenPeriodSet (s0 : HalfArcState C) {q : X} (hq : q ∈ C.centers)
    {T0 : ℝ} (hT0 : C.δ q < T0) :
    IsClosed (clopenPeriodSet s0 q T0) := by
  classical
  let J := ↥(levelArcParamSet C q)
  let S := clopenPeriodSet s0 q T0
  rw [isClosed_iff_clusterPt]
  intro a hacc
  have hneBot : NeBot (𝓝 a ⊓ 𝓟 S) := hacc.neBot
  have hS_zero : ∀ s ∈ S, halfArcFlow s0 (T0 + s.1) =
      regularLevelArc (C.φ q) ε ((C.φ q q).im + s.1) := by
    intro s hs
    simpa using hs.self_of_nhds
  let F1 : J → X := fun s => halfArcFlow s0 (T0 + s.1)
  let F2 : J → X := fun s => regularLevelArc (C.φ q) ε ((C.φ q q).im + s.1)
  have haJ : a.1 ∈ Set.Ioo (-(C.δ q)) (C.δ q) := a.2
  have hTpos : 0 < T0 + a.1 := by linarith [haJ.1, hT0]
  have hloc : IsRegularLevelLocalCoordinate G ε q (C.φ q) (C.δ q) :=
    (C.isCoord q hq).1
  have hqfull : (C.φ q q).im + a.1 ∈ regularLevelInterval (C.φ q q) (C.δ q) := by
    have habs : |a.1| < C.δ q := abs_lt.mpr haJ
    have : (C.φ q q).im + a.1 - (C.φ q q).im = a.1 := by ring
    simpa [regularLevelInterval, this] using habs
  have hF1 : ContinuousAt F1 a := by
    have hflow := halfArcFlow_continuousAt s0 hTpos
    have harg : ContinuousAt (fun s : J => T0 + s.1) a := by
      have hcont : Continuous (fun s : J => T0 + s.1) := by fun_prop
      exact hcont.continuousAt
    exact ContinuousAt.comp (g := halfArcFlow s0)
      (f := fun s : J => T0 + s.1) hflow harg
  have hF2 : ContinuousAt F2 a := by
    have harc : ContinuousAt (regularLevelArc (C.φ q) ε)
        ((C.φ q q).im + a.1) :=
      (regularLevelArc_continuousOn hloc).continuousAt
        ((isOpen_regularLevelInterval (C.φ q q) (C.δ q)).mem_nhds hqfull)
    have harg : ContinuousAt (fun s : J => (C.φ q q).im + s.1) a := by
      have hcont : Continuous (fun s : J => (C.φ q q).im + s.1) := by fun_prop
      exact hcont.continuousAt
    exact ContinuousAt.comp (g := regularLevelArc (C.φ q) ε)
      (f := fun s : J => (C.φ q q).im + s.1) harc harg
  have ht1 : Tendsto F1 (𝓝 a ⊓ 𝓟 S) (𝓝 (F1 a)) :=
    hF1.tendsto.mono_left inf_le_left
  have ht2 : Tendsto F2 (𝓝 a ⊓ 𝓟 S) (𝓝 (F2 a)) :=
    hF2.tendsto.mono_left inf_le_left
  have hmemS : S ∈ 𝓝 a ⊓ 𝓟 S :=
    Filter.mem_inf_of_right (Filter.mem_principal_self S)
  have heq_ev : F1 =ᶠ[𝓝 a ⊓ 𝓟 S] F2 := by
    refine Filter.eventually_of_mem hmemS ?_
    intro s hs
    exact hS_zero s hs
  have hlim_eq : F1 a = F2 a := by
    have ht2' : Tendsto F1 (𝓝 a ⊓ 𝓟 S) (𝓝 (F2 a)) :=
      ht2.congr' heq_ev.symm
    exact tendsto_nhds_unique' hneBot ht1 ht2'
  have hlim_eq' : halfArcFlow s0 (T0 + a.1) =
      regularLevelArc (C.φ q) ε ((C.φ q q).im + a.1) := by
    simpa [F1, F2] using hlim_eq
  obtain ⟨q', hq', u, hu, hev_arc⟩ := halfArcFlow_eventuallyEq_arc s0 hTpos
  have h_at0_arc := hev_arc.self_of_nhds
  have h_at0_arc' : halfArcFlow s0 (T0 + a.1) = regularLevelArc (C.φ q') ε u := by
    simpa using h_at0_arc
  have h_eq_arc : regularLevelArc (C.φ q') ε u =
      regularLevelArc (C.φ q) ε ((C.φ q q).im + a.1) := by
    rw [← h_at0_arc']
    exact hlim_eq'
  obtain ⟨η1, hη1pos, hη1⟩ :=
    regularLevelArc_eq_near_of_eq C hq' hq hu hqfull h_eq_arc
  obtain ⟨η2, hη2pos, hη2⟩ := Metric.eventually_nhds_iff.mp hev_arc
  simp only [clopenPeriodSet, Set.mem_ofPred_eq]
  have hminpos : 0 < min η1 η2 := lt_min hη1pos hη2pos
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hminpos] with h hh
  have h1 : dist h 0 < η1 := lt_of_lt_of_le hh (min_le_left _ _)
  have h2 : dist h 0 < η2 := lt_of_lt_of_le hh (min_le_right _ _)
  have hf := hη2 h2
  have ha := hη1 h (by simpa [Real.dist_eq] using h1)
  rw [hf, ha]



lemma stepRelParam_add_center (s0 : HalfArcState C) (a : ℕ) :
    (C.φ (stepCenter s0 a) (stepCenter s0 a)).im + stepRelParam s0 a =
      stepParam s0 a := by
  simp only [stepRelParam, stepParam]
  ring

lemma stepRelParam_mem_paramSet (s0 : HalfArcState C) (a : ℕ) :
    stepRelParam s0 a ∈ levelArcParamSet C (stepCenter s0 a) := by
  have hδ : 0 < C.δ (stepCenter s0 a) := (stepState s0 a).local.1
  have hlt : |stepRelParam s0 a| < C.δ (stepCenter s0 a) :=
    lt_trans (stepRelParam_mem_half s0 a) (half_lt_self hδ)
  exact ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2⟩

lemma mem_clopenPeriodSet_of_eventuallyEq (s0 : HalfArcState C) {q : X} {T0 t : ℝ}
    (ht : t ∈ levelArcParamSet C q)
    (hEq : ∀ᶠ h in 𝓝 (0 : ℝ),
      halfArcFlow s0 (T0 + t + h) =
        regularLevelArc (C.φ q) ε ((C.φ q q).im + t + h)) :
    (⟨t, ht⟩ : ↥(levelArcParamSet C q)) ∈ clopenPeriodSet s0 q T0 := by
  simpa [clopenPeriodSet, Set.mem_ofPred_eq] using hEq

lemma mem_clopenPeriodSet_of_step (s0 : HalfArcState C) {a : ℕ} (ha : 0 < a) :
    (⟨stepRelParam s0 a, stepRelParam_mem_paramSet s0 a⟩ :
        ↥(levelArcParamSet C (stepCenter s0 a))) ∈
      clopenPeriodSet s0 (stepCenter s0 a) (stepT s0 a - stepRelParam s0 a) := by
  apply mem_clopenPeriodSet_of_eventuallyEq
  have hev := halfArcFlow_eventuallyEq_arc_at_step s0 ha
  filter_upwards [hev] with h hh
  have harg : (stepT s0 a - stepRelParam s0 a) + stepRelParam s0 a + h =
      stepT s0 a + h := by ring
  rw [harg, hh]
  congr 1
  rw [stepRelParam_add_center]
  rfl

lemma clopenPeriodSet_eq_univ (s0 : HalfArcState C) {q : X} (hq : q ∈ C.centers)
    {T0 : ℝ} (hT0 : C.δ q < T0)
    {s : ↥(levelArcParamSet C q)} (hs : s ∈ clopenPeriodSet s0 q T0) :
    clopenPeriodSet s0 q T0 = Set.univ := by
  have hpre : PreconnectedSpace ↥(levelArcParamSet C q) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hclop : IsClopen (clopenPeriodSet s0 q T0) :=
    ⟨isClosed_clopenPeriodSet s0 hq hT0, isOpen_clopenPeriodSet s0 q T0⟩
  exact @IsClopen.eq_univ ↥(levelArcParamSet C q) _ hpre (clopenPeriodSet s0 q T0)
    hclop ⟨s, hs⟩



/-- The clopen propagation set turns a repeated visit of a box into a positive local period
near the shifted time `T0`. -/
lemma exists_local_period_of_repeated_step (s0 : HalfArcState C) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hcenter : stepCenter s0 a = stepCenter s0 b)
    (hTa : 2 * maxDelta s0 ≤ stepT s0 a)
    (hTb : stepT s0 a + maxDelta s0 < stepT s0 b) :
    ∃ T0 P : ℝ, 0 < T0 ∧ 0 < P ∧
      ∀ᶠ h in 𝓝 (0 : ℝ),
        halfArcFlow s0 (T0 + h) = halfArcFlow s0 (T0 + P + h) := by
  classical
  let q : X := stepCenter s0 a
  let tA : ℝ := stepRelParam s0 a
  let tB : ℝ := stepRelParam s0 b
  let T0 : ℝ := stepT s0 a - tA
  let T1 : ℝ := stepT s0 b - tB
  let P : ℝ := T1 - T0
  have hqmem : q ∈ C.centers := by
    dsimp [q, stepCenter]
    exact (stepState s0 a).center_mem
  have hbcenter : stepCenter s0 b = q := by
    simpa [q] using hcenter.symm
  have hδpos : 0 < C.δ q := (C.isCoord q hqmem).1.1
  have hδle : C.δ q ≤ maxDelta s0 := delta_le_maxDelta s0 hqmem
  have hmaxpos := maxDelta_pos s0
  have hrelA : |tA| < C.δ q / 2 := by
    simpa [tA, q] using stepRelParam_mem_half s0 a
  have hrelB : |tB| < C.δ q / 2 := by
    simpa [tB, hbcenter] using stepRelParam_mem_half s0 b
  have hA_abs := abs_lt.mp hrelA
  have hB_abs := abs_lt.mp hrelB
  have htA_lt_max : tA < maxDelta s0 / 2 := by linarith [hA_abs.2, hδle]
  have hT0_gt : C.δ q < T0 := by
    have h1 : 2 * maxDelta s0 - maxDelta s0 / 2 < stepT s0 a - tA := by
      linarith [hTa, htA_lt_max]
    have h4 : maxDelta s0 < 2 * maxDelta s0 - maxDelta s0 / 2 := by
      linarith [hmaxpos]
    linarith [h1, hδle, h4]
  have hT0pos : 0 < T0 := lt_trans hδpos hT0_gt
  have hPpos : 0 < P := by
    have h1 : -(C.δ q) < tA - tB := by linarith [hA_abs.1, hB_abs.2]
    have h2 : maxDelta s0 < stepT s0 b - stepT s0 a := by linarith [hTb]
    have h3 : C.δ q ≤ maxDelta s0 := hδle
    dsimp [P, T1, T0]
    linarith
  have hT1_gt : C.δ q < T1 := by
    have hT1eq : T1 = T0 + P := by dsimp [P]; ring
    rw [hT1eq]
    linarith [hT0_gt, hPpos]
  have htA_mem : tA ∈ levelArcParamSet C q := by
    simpa [tA, q] using stepRelParam_mem_paramSet s0 a
  have htB_mem : tB ∈ levelArcParamSet C q := by
    simpa [tB, hbcenter] using stepRelParam_mem_paramSet s0 b
  let sA : ↥(levelArcParamSet C q) := ⟨tA, htA_mem⟩
  let sB : ↥(levelArcParamSet C q) := ⟨tB, htB_mem⟩
  have hmemA : sA ∈ clopenPeriodSet s0 q T0 := by
    have h := mem_clopenPeriodSet_of_step s0 ha
    convert h using 2
  have hmemB0 : (⟨tB, stepRelParam_mem_paramSet s0 b⟩ :
        ↥(levelArcParamSet C (stepCenter s0 b))) ∈
      clopenPeriodSet s0 (stepCenter s0 b) (stepT s0 b - stepRelParam s0 b) :=
    mem_clopenPeriodSet_of_step s0 hb
  have hqmemB : stepCenter s0 b ∈ C.centers := (stepState s0 b).center_mem
  have hT1_gtB : C.δ (stepCenter s0 b) < T1 := by
    have hδeq : C.δ (stepCenter s0 b) = C.δ q := by rw [hbcenter]
    rw [hδeq]
    exact hT1_gt
  have hSA : clopenPeriodSet s0 q T0 = Set.univ :=
    clopenPeriodSet_eq_univ s0 hqmem hT0_gt hmemA
  have hSB0 : clopenPeriodSet s0 (stepCenter s0 b) T1 = Set.univ :=
    clopenPeriodSet_eq_univ s0 hqmemB hT1_gtB hmemB0
  have h0mem : (0 : ℝ) ∈ levelArcParamSet C q := by
    constructor <;> linarith [hδpos]
  have h0A : (⟨0, h0mem⟩ : ↥(levelArcParamSet C q)) ∈ clopenPeriodSet s0 q T0 := by
    rw [hSA]
    simp
  have h0B_memB : (0 : ℝ) ∈ levelArcParamSet C (stepCenter s0 b) := by
    have hδb : 0 < C.δ (stepCenter s0 b) := (stepState s0 b).local.1
    constructor <;> linarith [hδb]
  have h0B : (⟨0, h0B_memB⟩ : ↥(levelArcParamSet C (stepCenter s0 b))) ∈
      clopenPeriodSet s0 (stepCenter s0 b) T1 := by
    rw [hSB0]
    simp
  have hAev : ∀ᶠ h in 𝓝 (0 : ℝ),
      halfArcFlow s0 (T0 + h) =
        regularLevelArc (C.φ q) ε ((C.φ q q).im + h) := by
    simpa [clopenPeriodSet, Set.mem_ofPred_eq] using h0A
  have hBev0 : ∀ᶠ h in 𝓝 (0 : ℝ),
      halfArcFlow s0 (T1 + h) =
        regularLevelArc (C.φ (stepCenter s0 b)) ε
          ((C.φ (stepCenter s0 b) (stepCenter s0 b)).im + h) := by
    simpa [clopenPeriodSet, Set.mem_ofPred_eq] using h0B
  have hBev : ∀ᶠ h in 𝓝 (0 : ℝ),
      halfArcFlow s0 (T1 + h) =
        regularLevelArc (C.φ q) ε ((C.φ q q).im + h) := by
    simpa [hbcenter] using hBev0
  refine ⟨T0, P, hT0pos, hPpos, ?_⟩
  have hT1eq : T1 = T0 + P := by dsimp [P]; ring
  filter_upwards [hAev, hBev] with h hA hB
  rw [← hT1eq]
  rw [hA, hB]



/-- A periodic point of the flow gives an open neighborhood on which the period persists. -/
lemma halfArcFlow_periodic_eventually (s0 : HalfArcState C) {P T : ℝ}
    (hT : 0 < T) (hP : 0 < P)
    (hEq : halfArcFlow s0 (T + P) = halfArcFlow s0 T) :
    ∃ ε > 0, ∀ x : ℝ, |x - T| < ε →
      halfArcFlow s0 (x + P) = halfArcFlow s0 x := by
  classical
  have hTP : 0 < T + P := by linarith
  obtain ⟨q1, hq1, u1, hu1, hev1⟩ := halfArcFlow_eventuallyEq_arc s0 hT
  obtain ⟨q2, hq2, u2, hu2, hev2⟩ := halfArcFlow_eventuallyEq_arc s0 hTP
  have h_at0_q1 : halfArcFlow s0 T = regularLevelArc (C.φ q1) ε u1 := by
    simpa using hev1.self_of_nhds
  have h_at0_q2 : halfArcFlow s0 (T + P) = regularLevelArc (C.φ q2) ε u2 := by
    simpa using hev2.self_of_nhds
  have harceq : regularLevelArc (C.φ q2) ε u2 = regularLevelArc (C.φ q1) ε u1 := by
    rw [← h_at0_q2, ← h_at0_q1]
    exact hEq
  obtain ⟨η3, hη3pos, hη3⟩ :=
    regularLevelArc_eq_near_of_eq C hq2 hq1 hu2 hu1 harceq
  obtain ⟨η1, hη1pos, hη1⟩ := Metric.eventually_nhds_iff.mp hev1
  obtain ⟨η2, hη2pos, hη2⟩ := Metric.eventually_nhds_iff.mp hev2
  let r : ℝ := min (T / 2) (min η1 (min η2 η3))
  have hrpos : 0 < r := by
    dsimp [r]
    exact lt_min (half_pos hT) (lt_min hη1pos (lt_min hη2pos hη3pos))
  refine ⟨r, hrpos, ?_⟩
  intro x hx
  have hlt0 : |x - T| < T / 2 := lt_of_lt_of_le hx (min_le_left _ _)
  have hlt1 : |x - T| < η1 :=
    lt_of_lt_of_le hx (le_trans (min_le_right _ _) (min_le_left _ _))
  have hlt2 : |x - T| < η2 :=
    lt_of_lt_of_le hx (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hlt3 : |x - T| < η3 :=
    lt_of_lt_of_le hx (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hfx : halfArcFlow s0 x = regularLevelArc (C.φ q1) ε (u1 + (x - T)) := by
    have h := hη1 (by simpa [Real.dist_eq] using hlt1)
    have hxT : T + (x - T) = x := by ring
    simpa [hxT] using h
  have hfxP : halfArcFlow s0 (x + P) = regularLevelArc (C.φ q2) ε (u2 + (x - T)) := by
    have h := hη2 (by simpa [Real.dist_eq] using hlt2)
    have hxTP : (T + P) + (x - T) = x + P := by ring
    simpa [hxTP] using h
  have harc := hη3 (x - T) (by simpa [Real.dist_eq] using hlt3)
  calc halfArcFlow s0 (x + P) = regularLevelArc (C.φ q2) ε (u2 + (x - T)) := hfxP
    _ = regularLevelArc (C.φ q1) ε (u1 + (x - T)) := harc
    _ = halfArcFlow s0 x := hfx.symm



/-- A local period near `T0` persists to all times `T ≥ T0`. -/
lemma halfArcFlow_periodic_of_local_period (s0 : HalfArcState C) {T0 P : ℝ}
    (hT0 : 0 < T0) (hP : 0 < P)
    (hloc : ∀ᶠ h in 𝓝 (0 : ℝ),
      halfArcFlow s0 (T0 + h) = halfArcFlow s0 (T0 + P + h)) :
    ∀ T : ℝ, T0 ≤ T → halfArcFlow s0 (T + P) = halfArcFlow s0 T := by
  classical
  have hT0_period : halfArcFlow s0 (T0 + P) = halfArcFlow s0 T0 := by
    have h0 := hloc.self_of_nhds
    simpa using h0.symm
  let B : Set ℝ := {T | T0 ≤ T ∧ halfArcFlow s0 (T + P) ≠ halfArcFlow s0 T}
  let A : Set ℝ := Bᶜ
  have hBopen : IsOpen B := by
    rw [isOpen_iff_forall_mem_open]
    intro T hT
    rcases hT with ⟨hTle, hne⟩
    have hTgt : T0 < T := by
      refine lt_of_le_of_ne hTle ?_
      intro hTeq
      apply hne
      rw [← hTeq]
      exact hT0_period
    have hTpos : 0 < T := lt_trans hT0 hTgt
    have hTPpos : 0 < T + P := by linarith
    have hcont1 : ContinuousAt (fun x : ℝ => halfArcFlow s0 (x + P)) T := by
      have hf := halfArcFlow_continuousAt s0 hTPpos
      have harg : ContinuousAt (fun x : ℝ => x + P) T := by fun_prop
      exact ContinuousAt.comp (g := halfArcFlow s0) (f := fun x : ℝ => x + P) hf harg
    have hcont2 : ContinuousAt (fun x : ℝ => halfArcFlow s0 x) T :=
      halfArcFlow_continuousAt s0 hTpos
    obtain ⟨U, V, hUopen, hVopen, hfTU, hfTV, hdisj⟩ := t2_separation hne
    have hev1 : ∀ᶠ x in 𝓝 T, halfArcFlow s0 (x + P) ∈ U :=
      hcont1.eventually (hUopen.mem_nhds hfTU)
    have hev2 : ∀ᶠ x in 𝓝 T, halfArcFlow s0 x ∈ V :=
      hcont2.eventually (hVopen.mem_nhds hfTV)
    have hev : ∀ᶠ x in 𝓝 T, x ∈ B := by
      filter_upwards [hev1, hev2, Ioi_mem_nhds hTgt] with x h1 h2 h3
      refine ⟨le_of_lt h3, ?_⟩
      intro hEq
      exact (Set.disjoint_left.mp hdisj) h1 (hEq ▸ h2)
    obtain ⟨O, hOsub, hOopen, hTO⟩ := _root_.mem_nhds_iff.mp hev
    exact ⟨O, hOsub, hOopen, hTO⟩
  have hAopen : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    intro T hT
    have hTnotB : T ∉ B := by simpa [A] using hT
    by_cases hlt : T < T0
    · refine ⟨Set.Iio T0, ?_, isOpen_Iio, hlt⟩
      intro x hx
      simp only [A, B, Set.mem_compl_iff, Set.mem_ofPred_eq]
      intro hmem
      exact (not_le_of_gt hx) hmem.1
    · have hTle : T0 ≤ T := le_of_not_gt hlt
      have hEq : halfArcFlow s0 (T + P) = halfArcFlow s0 T := by
        by_contra hne
        exact hTnotB ⟨hTle, hne⟩
      have hTpos : 0 < T := lt_of_lt_of_le hT0 hTle
      obtain ⟨r, hrpos, hper⟩ :=
        halfArcFlow_periodic_eventually s0 hTpos hP hEq
      refine ⟨Metric.ball T r, ?_, Metric.isOpen_ball, Metric.mem_ball_self hrpos⟩
      intro x hx
      have hxd : |x - T| < r := by simpa [Real.dist_eq] using hx
      have hxper : halfArcFlow s0 (x + P) = halfArcFlow s0 x := hper x hxd
      simp only [A, B, Set.mem_compl_iff, Set.mem_ofPred_eq]
      intro hmem
      exact hmem.2 hxper
  have hAclosed : IsClosed A := by
    have : A = Bᶜ := rfl
    rw [this]
    exact hBopen.isClosed_compl
  have hT0A : T0 ∈ A := by
    simp only [A, B, Set.mem_compl_iff, Set.mem_ofPred_eq]
    intro hmem
    exact hmem.2 hT0_period
  have hIciA : Set.Ici T0 ⊆ A := by
    have hpre : IsPreconnected (Set.Ici T0) := isPreconnected_Ici
    have hne : (Set.Ici T0 ∩ A).Nonempty := ⟨T0, le_rfl, hT0A⟩
    exact hpre.subset_isClopen ⟨hAclosed, hAopen⟩ hne
  intro T hT
  have hmemA : T ∈ A := hIciA hT
  have hnotB : T ∉ B := by simpa [A] using hmemA
  by_contra hne
  exact hnotB ⟨hT, hne⟩



/-- A period that holds eventually for a half-arc flow holds for every nonnegative time:
the set of positive times where it holds is clopen in `(0, ∞)` and contains all large
times, and continuity extends the identity to `0`. -/
lemma halfArcFlow_periodic_global (s0 : HalfArcState C) {T0 P : ℝ}
    (hT0 : 0 < T0) (hP : 0 < P)
    (hper : ∀ T : ℝ, T0 ≤ T → halfArcFlow s0 (T + P) = halfArcFlow s0 T) :
    ∀ T : ℝ, 0 ≤ T → halfArcFlow s0 (T + P) = halfArcFlow s0 T := by
  classical
  let f : ℝ → X := halfArcFlow s0
  have hcont : ContinuousOn f (Set.Ici (0 : ℝ)) := halfArcFlow_continuousOn_Ici s0
  have hpos : ∀ T : ℝ, 0 < T → f (T + P) = f T := by
    let A : Set ↥(Set.Ioi (0 : ℝ)) := {T | f ((T : ℝ) + P) = f (T : ℝ)}
    have hAopen : IsOpen A := by
      rw [isOpen_iff_forall_mem_open]
      intro T hT
      have hTpos : 0 < (T : ℝ) := T.2
      obtain ⟨q1, hq1, u1, hu1, hev1⟩ := halfArcFlow_eventuallyEq_arc s0 hTpos
      have hTPpos : 0 < (T : ℝ) + P := by linarith
      obtain ⟨q2, hq2, u2, hu2, hev2⟩ := halfArcFlow_eventuallyEq_arc s0 hTPpos
      have hat1 : f (T : ℝ) = regularLevelArc (C.φ q1) ε u1 := by
        simpa using hev1.self_of_nhds
      have hat2 : f ((T : ℝ) + P) = regularLevelArc (C.φ q2) ε u2 := by
        simpa using hev2.self_of_nhds
      have harceq : regularLevelArc (C.φ q2) ε u2 =
          regularLevelArc (C.φ q1) ε u1 := by
        rw [← hat2, ← hat1]
        exact hT
      obtain ⟨η3, hη3pos, hη3⟩ :=
        regularLevelArc_eq_near_of_eq C hq2 hq1 hu2 hu1 harceq
      obtain ⟨η1, hη1pos, hη1⟩ := Metric.eventually_nhds_iff.mp hev1
      obtain ⟨η2, hη2pos, hη2⟩ := Metric.eventually_nhds_iff.mp hev2
      let r : ℝ := min (T : ℝ) (min η1 (min η2 η3))
      have hrpos : 0 < r :=
        lt_min hTpos (lt_min hη1pos (lt_min hη2pos hη3pos))
      refine ⟨Subtype.val ⁻¹' Metric.ball (T : ℝ) r, ?_, ?_, ?_⟩
      · intro S hS
        have hS' : (S : ℝ) ∈ Metric.ball (T : ℝ) r := hS
        have hdist : |(S : ℝ) - (T : ℝ)| < r := by
          simpa [Metric.mem_ball, Real.dist_eq] using hS'
        have hle1 : r ≤ η1 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hle2 : r ≤ η2 :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        have hle3 : r ≤ η3 :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
        have hlt1 : |(S : ℝ) - (T : ℝ)| < η1 := lt_of_lt_of_le hdist hle1
        have hlt2 : |(S : ℝ) - (T : ℝ)| < η2 := lt_of_lt_of_le hdist hle2
        have hlt3 : |(S : ℝ) - (T : ℝ)| < η3 := lt_of_lt_of_le hdist hle3
        have h1 : f ((T : ℝ) + ((S : ℝ) - (T : ℝ))) =
            regularLevelArc (C.φ q1) ε (u1 + ((S : ℝ) - (T : ℝ))) :=
          hη1 (by simpa [Real.dist_eq] using hlt1)
        have h2 : f (((T : ℝ) + P) + ((S : ℝ) - (T : ℝ))) =
            regularLevelArc (C.φ q2) ε (u2 + ((S : ℝ) - (T : ℝ))) :=
          hη2 (by simpa [Real.dist_eq] using hlt2)
        have h3 : regularLevelArc (C.φ q2) ε (u2 + ((S : ℝ) - (T : ℝ))) =
            regularLevelArc (C.φ q1) ε (u1 + ((S : ℝ) - (T : ℝ))) :=
          hη3 ((S : ℝ) - (T : ℝ)) (by simpa [Real.dist_eq] using hlt3)
        have hS1 : (T : ℝ) + ((S : ℝ) - (T : ℝ)) = (S : ℝ) := by ring
        have hS2 : ((T : ℝ) + P) + ((S : ℝ) - (T : ℝ)) = (S : ℝ) + P := by ring
        rw [hS1] at h1
        rw [hS2] at h2
        show f ((S : ℝ) + P) = f (S : ℝ)
        rw [h2, h3, ← h1]
      · exact Metric.isOpen_ball.preimage continuous_subtype_val
      · exact Metric.mem_ball_self hrpos
    have hAclosed : IsClosed A := by
      let g : ↥(Set.Ioi (0 : ℝ)) → X × X :=
        fun T => (f ((T : ℝ) + P), f (T : ℝ))
      have hgcont : Continuous g := by
        apply Continuous.prodMk
        · have hargbase : Continuous (fun T : ↥(Set.Ioi (0 : ℝ)) => (T : ℝ) + P) :=
            continuous_subtype_val.add continuous_const
          have harg : Continuous (fun T : ↥(Set.Ioi (0 : ℝ)) =>
              (⟨(T : ℝ) + P, by
                have hTpos : (0 : ℝ) < (T : ℝ) := T.2
                show (0 : ℝ) ≤ (T : ℝ) + P
                linarith⟩ : ↥(Set.Ici (0 : ℝ)))) := hargbase.subtype_mk _
          exact hcont.domRestrict.comp harg
        · have hargbase : Continuous (fun T : ↥(Set.Ioi (0 : ℝ)) => (T : ℝ)) :=
            continuous_subtype_val
          have harg : Continuous (fun T : ↥(Set.Ioi (0 : ℝ)) =>
              (⟨(T : ℝ), le_of_lt T.2⟩ : ↥(Set.Ici (0 : ℝ)))) := hargbase.subtype_mk _
          exact hcont.domRestrict.comp harg
      have hpre : A = g ⁻¹' Set.diagonal X := by
        ext T
        simp [A, g, Set.mem_diagonal_iff]
      rw [hpre]
      exact isClosed_diagonal.preimage hgcont
    have : PreconnectedSpace ↥(Set.Ioi (0 : ℝ)) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
    have hAne : (Set.univ ∩ A).Nonempty :=
      ⟨⟨T0, hT0⟩, by simp, hper T0 le_rfl⟩
    have hsub : (Set.univ : Set ↥(Set.Ioi (0 : ℝ))) ⊆ A :=
      isPreconnected_univ.subset_isClopen ⟨hAclosed, hAopen⟩ hAne
    intro T hT
    have hmem : (⟨T, hT⟩ : ↥(Set.Ioi (0 : ℝ))) ∈ A := hsub (Set.mem_univ _)
    simpa [A] using hmem
  have hzero : f P = f 0 := by
    have hL : Tendsto (fun T : ℝ => f (T + P)) (𝓝[>] (0 : ℝ)) (𝓝 (f P)) := by
      have harg : Tendsto (fun T : ℝ => T + P) (𝓝[>] (0 : ℝ)) (𝓝 P) := by
        have hid : Tendsto (fun T : ℝ => T) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        have hshift : Tendsto (fun T : ℝ => T + P) (𝓝[>] (0 : ℝ)) (𝓝 (0 + P)) :=
          (continuous_id.add continuous_const).continuousAt.tendsto.comp hid
        simpa using hshift
      exact (halfArcFlow_continuousAt s0 hP).tendsto.comp harg
    have hR : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := by
      have hci := halfArcFlow_continuousWithinAt_zero s0
      exact hci.tendsto.mono_left (nhdsWithin_mono 0 (by
        intro x hx; exact le_of_lt hx))
    have hsame : (fun T : ℝ => f (T + P)) =ᶠ[𝓝[>] (0 : ℝ)] f := by
      filter_upwards [self_mem_nhdsWithin] with T hT
      exact hpos T hT
    exact tendsto_nhds_unique hL (hR.congr' hsame.symm)
  intro T hT
  rcases lt_or_eq_of_le hT with hposT | hzeroT
  · exact hpos T hposT
  · subst hzeroT
    simpa using hzero



/-- The flow is locally injective at every positive time. -/
lemma halfArcFlow_local_injective (s0 : HalfArcState C) {T : ℝ} (hT : 0 < T) :
    ∃ r > 0, ∀ h : ℝ, |h| < r →
      halfArcFlow s0 (T + h) = halfArcFlow s0 T → h = 0 := by
  classical
  obtain ⟨q, hq, u, hu, hev⟩ := halfArcFlow_eventuallyEq_arc s0 hT
  have hloc := (C.isCoord q hq).1
  have h_at0 : halfArcFlow s0 T = regularLevelArc (C.φ q) ε u := by
    simpa using hev.self_of_nhds
  obtain ⟨η, hηpos, hη⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨η2, hη2pos, hη2⟩ :=
    Metric.isOpen_iff.mp (isOpen_regularLevelInterval (C.φ q q) (C.δ q)) u hu
  let r : ℝ := min η η2
  have hrpos : 0 < r := lt_min hηpos hη2pos
  refine ⟨r, hrpos, ?_⟩
  intro h hh hEq
  have h1 : |h| < η := lt_of_lt_of_le hh (min_le_left _ _)
  have h2 : |h| < η2 := lt_of_lt_of_le hh (min_le_right _ _)
  have hhη := hη (by simpa [Real.dist_eq] using h1)
  have harc_eq : regularLevelArc (C.φ q) ε (u + h) = regularLevelArc (C.φ q) ε u := by
    rw [← hhη, hEq, h_at0]
  have hu' : u + h ∈ regularLevelInterval (C.φ q q) (C.δ q) := by
    apply hη2
    rw [Metric.mem_ball, Real.dist_eq]
    have hdiff : (u + h) - u = h := by ring
    simpa [hdiff] using h2
  have hargs : u + h = u := regularLevelArc_injective hloc hu' hu harc_eq
  linarith



/-- The set of positive periods of the flow after time `T0`. -/
noncomputable def periodSet (s0 : HalfArcState C) (T0 : ℝ) : Set ℝ :=
  {P | 0 < P ∧ ∀ T : ℝ, T0 ≤ T →
    halfArcFlow s0 (T + P) = halfArcFlow s0 T}

lemma periodSet_lower_bound (s0 : HalfArcState C) {T0 : ℝ} (hT0 : 0 < T0) :
    ∃ r > 0, ∀ P, P ∈ periodSet s0 T0 → r ≤ P := by
  obtain ⟨r, hrpos, hinj⟩ := halfArcFlow_local_injective s0 hT0
  refine ⟨r, hrpos, ?_⟩
  intro P hP
  rcases hP with ⟨hPpos, hper⟩
  by_contra hlt
  have hPr : P < r := lt_of_not_ge hlt
  have hEq : halfArcFlow s0 (T0 + P) = halfArcFlow s0 T0 := hper T0 le_rfl
  have hPabs : |P| < r := by simpa [abs_of_pos hPpos] using hPr
  have := hinj P hPabs hEq
  linarith

lemma isClosed_periodSet (s0 : HalfArcState C) {T0 : ℝ} (hT0 : 0 < T0) :
    IsClosed (periodSet s0 T0) := by
  classical
  obtain ⟨r, hrpos, hrle⟩ := periodSet_lower_bound s0 hT0
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_forall_mem_open]
  intro P hPnot
  by_cases hPr : P < r
  · refine ⟨Set.Iio r, ?_, isOpen_Iio, hPr⟩
    intro Q hQ
    rw [Set.mem_compl_iff]
    intro hQper
    exact (not_le_of_gt hQ) (hrle Q hQper)
  · have hPrle : r ≤ P := le_of_not_gt hPr
    have hPpos : 0 < P := lt_of_lt_of_le hrpos hPrle
    have hPnotper : ¬ (0 < P ∧ ∀ T : ℝ, T0 ≤ T →
        halfArcFlow s0 (T + P) = halfArcFlow s0 T) := by
      simpa [periodSet, Set.mem_ofPred_eq] using hPnot
    have hnotall : ¬ ∀ T : ℝ, T0 ≤ T →
        halfArcFlow s0 (T + P) = halfArcFlow s0 T := fun hall => hPnotper ⟨hPpos, hall⟩
    push Not at hnotall
    obtain ⟨T, hTge, hne⟩ := hnotall
    have hTPpos : 0 < T + P := by
      have hTpos : 0 < T := lt_of_lt_of_le hT0 hTge
      linarith
    have hcont : ContinuousAt (fun Q : ℝ => halfArcFlow s0 (T + Q)) P := by
      have hf := halfArcFlow_continuousAt s0 hTPpos
      have harg : ContinuousAt (fun Q : ℝ => T + Q) P := by fun_prop
      exact ContinuousAt.comp (g := halfArcFlow s0) (f := fun Q : ℝ => T + Q) hf harg
    obtain ⟨U, V, hUopen, hVopen, hfTU, hfTV, hdisj⟩ := t2_separation hne
    have hev : ∀ᶠ Q in 𝓝 P, halfArcFlow s0 (T + Q) ≠ halfArcFlow s0 T := by
      have hevU : ∀ᶠ Q in 𝓝 P, halfArcFlow s0 (T + Q) ∈ U :=
        hcont.eventually (hUopen.mem_nhds hfTU)
      filter_upwards [hevU] with Q hQ
      intro hEq
      exact (Set.disjoint_left.mp hdisj) hQ (hEq ▸ hfTV)
    obtain ⟨O, hOsub, hOopen, hPO⟩ := _root_.mem_nhds_iff.mp hev
    refine ⟨O, ?_, hOopen, hPO⟩
    intro Q hQ
    rw [Set.mem_compl_iff]
    intro hQper
    exact hOsub hQ (hQper.2 T hTge)

lemma exists_minimal_period (s0 : HalfArcState C) {T0 P0 : ℝ} (hT0 : 0 < T0)
    (hP0pos : 0 < P0)
    (hP0per : ∀ T : ℝ, T0 ≤ T →
      halfArcFlow s0 (T + P0) = halfArcFlow s0 T) :
    ∃ Pmin : ℝ, 0 < Pmin ∧
      (∀ T : ℝ, T0 ≤ T → halfArcFlow s0 (T + Pmin) = halfArcFlow s0 T) ∧
      ∀ Q : ℝ, 0 < Q → (∀ T : ℝ, T0 ≤ T →
        halfArcFlow s0 (T + Q) = halfArcFlow s0 T) → Pmin ≤ Q := by
  let Per := periodSet s0 T0
  have hne : Per.Nonempty := ⟨P0, hP0pos, hP0per⟩
  obtain ⟨r, _hrpos, hrle⟩ := periodSet_lower_bound s0 hT0
  have hbdd : BddBelow Per := ⟨r, fun P hP => hrle P hP⟩
  have hclosed := isClosed_periodSet s0 hT0
  let Pmin : ℝ := sInf Per
  have hmem : Pmin ∈ Per := hclosed.csInf_mem hne hbdd
  refine ⟨Pmin, hmem.1, hmem.2, ?_⟩
  intro Q hQpos hQper
  exact csInf_le hbdd (show Q ∈ Per from ⟨hQpos, hQper⟩)



/-- Iterating a period that holds on `[T0, ∞)`. -/
lemma halfArcFlow_add_nmul_period (s0 : HalfArcState C) {T0 P : ℝ} (hPpos : 0 < P)
    (hP : ∀ T : ℝ, T0 ≤ T → halfArcFlow s0 (T + P) = halfArcFlow s0 T)
    {T : ℝ} (hT : T0 ≤ T) (n : ℕ) :
    halfArcFlow s0 (T + (n : ℝ) * P) = halfArcFlow s0 T := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hstep : T + ((n + 1 : ℕ) : ℝ) * P = (T + (n : ℝ) * P) + P := by
        push_cast
        ring
      rw [hstep, hP (T + (n : ℝ) * P) ?_]
      · exact ih
      · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith

/-- The flow is injective on a fundamental half-open period interval. -/
lemma halfArcFlow_injOn_Ico (s0 : HalfArcState C) {T0 Pmin : ℝ}
    (hT0 : 0 < T0) (hPminpos : 0 < Pmin)
    (hPminper : ∀ T : ℝ, T0 ≤ T →
      halfArcFlow s0 (T + Pmin) = halfArcFlow s0 T)
    (hPminmin : ∀ Q : ℝ, 0 < Q → (∀ T : ℝ, T0 ≤ T →
      halfArcFlow s0 (T + Q) = halfArcFlow s0 T) → Pmin ≤ Q) :
    Set.InjOn (halfArcFlow s0) (Set.Ico T0 (T0 + Pmin)) := by
  classical
  have hcontra : ∀ {a b : ℝ}, a ∈ Set.Ico T0 (T0 + Pmin) →
      b ∈ Set.Ico T0 (T0 + Pmin) → a < b →
      halfArcFlow s0 a = halfArcFlow s0 b → False := by
    intro a b ha hb hab hEq0
    let D : ℝ := b - a
    have hDpos : 0 < D := by linarith
    have hDlt : D < Pmin := by
      dsimp [D]
      have ha2 : a < T0 + Pmin := ha.2
      have hb2 : b < T0 + Pmin := hb.2
      linarith [ha.1]
    have hapos : 0 < a := lt_of_lt_of_le hT0 ha.1
    have hEq : halfArcFlow s0 (a + D) = halfArcFlow s0 a := by
      have harg : a + D = b := by dsimp [D]; ring
      rw [harg]
      exact hEq0.symm
    obtain ⟨r, hrpos, hperLocal⟩ :=
      halfArcFlow_periodic_eventually s0 hapos hDpos hEq
    have hloc : ∀ᶠ h in 𝓝 (0 : ℝ),
        halfArcFlow s0 (a + h) = halfArcFlow s0 (a + D + h) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hrpos] with h hh
      have hhd : |h| < r := by simpa [Real.dist_eq] using hh
      have hz : |(a + h) - a| < r := by simpa using hhd
      have hstep := hperLocal (a + h) hz
      have hcomm : (a + h) + D = a + D + h := by ring
      rw [hcomm] at hstep
      exact hstep.symm
    have hDper : ∀ T : ℝ, a ≤ T → halfArcFlow s0 (T + D) = halfArcFlow s0 T :=
      halfArcFlow_periodic_of_local_period s0 hapos hDpos hloc
    have hDperT0 : ∀ T : ℝ, T0 ≤ T →
        halfArcFlow s0 (T + D) = halfArcFlow s0 T := by
      intro T hT
      obtain ⟨n, hn⟩ := exists_nat_gt ((a - T) / Pmin)
      have hnP : a - T < (n : ℝ) * Pmin := by
        have h := mul_lt_mul_of_pos_right hn hPminpos
        have h' : (a - T) / Pmin * Pmin = a - T := by
          field_simp [ne_of_gt hPminpos]
        rw [h'] at h
        exact h
      have hTnp : a < T + (n : ℝ) * Pmin := by linarith
      have hperP : halfArcFlow s0 (T + (n : ℝ) * Pmin) = halfArcFlow s0 T :=
        halfArcFlow_add_nmul_period s0 hPminpos hPminper hT n
      have hperPD : halfArcFlow s0 (T + D + (n : ℝ) * Pmin) =
          halfArcFlow s0 (T + D) :=
        halfArcFlow_add_nmul_period s0 hPminpos hPminper (by linarith : T0 ≤ T + D) n
      have hD_at : halfArcFlow s0 (T + D + (n : ℝ) * Pmin) =
          halfArcFlow s0 (T + (n : ℝ) * Pmin) := by
        have h := hDper (T + (n : ℝ) * Pmin) (le_of_lt hTnp)
        have harg : T + D + (n : ℝ) * Pmin = (T + (n : ℝ) * Pmin) + D := by ring
        rw [harg]
        exact h
      rw [← hperPD, hD_at, hperP]
    have hle := hPminmin D hDpos hDperT0
    linarith
  intro x hx y hy hxy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hcontra hx hy hlt hxy
  · exact hcontra hy hx hgt hxy.symm



/-- Every value of a half-arc flow at a nonnegative time is attained by its periodic
circle parametrization on the fundamental interval `[T0, T0 + Pmin)`. -/
lemma halfArcFlow_mem_range_liftIco (s0 : HalfArcState C) {T0 Pmin : ℝ}
    [Fact (0 < Pmin)] (hT0 : 0 < T0) (hPmin : 0 < Pmin)
    (hper : ∀ T : ℝ, 0 ≤ T → halfArcFlow s0 (T + Pmin) = halfArcFlow s0 T) :
    ∀ T : ℝ, 0 ≤ T →
      halfArcFlow s0 T ∈ Set.range (AddCircle.liftIco Pmin T0 (halfArcFlow s0)) := by
  classical
  have hiter : ∀ (X : ℝ), 0 ≤ X → ∀ n : ℕ,
      halfArcFlow s0 (X + (n : ℝ) * Pmin) = halfArcFlow s0 X := by
    intro X hX n
    induction n with
    | zero => simp
    | succ n ih =>
        have hstep : X + ((n + 1 : ℕ) : ℝ) * Pmin =
            (X + (n : ℝ) * Pmin) + Pmin := by
          push_cast
          ring
        rw [hstep, hper (X + (n : ℝ) * Pmin) ?_, ih]
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
  intro T hT
  by_cases hTT0 : T0 ≤ T
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, T < T0 + (n : ℝ) * Pmin := by
      obtain ⟨n, hn⟩ := exists_nat_gt ((T - T0) / Pmin)
      refine ⟨n, ?_⟩
      have h := mul_lt_mul_of_pos_right hn hPmin
      have h' : (T - T0) / Pmin * Pmin = T - T0 := by
        field_simp [ne_of_gt hPmin]
      rw [h'] at h
      linarith
    let P : ℕ → Prop := fun k => T < T0 + (k : ℝ) * Pmin
    have hPex : ∃ k, P k := ⟨n, hn⟩
    let n0 : ℕ := Nat.find hPex
    have hbig : T < T0 + (n0 : ℝ) * Pmin := Nat.find_spec hPex
    have hmin : ∀ k < n0, ¬ T < T0 + (k : ℝ) * Pmin := fun k hk =>
      Nat.find_min hPex hk
    have hn_ne : n0 ≠ 0 := by
      intro h0
      rw [h0] at hbig
      simp at hbig
      linarith
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
    rw [hm] at hbig hmin
    have hle : T0 + (m : ℝ) * Pmin ≤ T := by
      by_contra hnot
      have hlt : T < T0 + (m : ℝ) * Pmin := lt_of_not_ge hnot
      exact hmin m (Nat.lt_succ_self m) hlt
    let X : ℝ := T - (m : ℝ) * Pmin
    have hXge : T0 ≤ X := by
      dsimp [X]
      linarith
    have hXlt : X < T0 + Pmin := by
      have hcast : ((Nat.succ m : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have hbig' : T < T0 + ((m : ℝ) + 1) * Pmin := by simpa [hcast] using hbig
      dsimp [X]
      linarith
    have hXmem : X ∈ Set.Ico T0 (T0 + Pmin) := ⟨hXge, hXlt⟩
    have hTX : T = X + (m : ℝ) * Pmin := by
      dsimp [X]
      ring
    refine ⟨(X : AddCircle Pmin), ?_⟩
    rw [AddCircle.liftIco_coe_apply hXmem]
    rw [hTX, hiter X (le_trans hT0.le hXge) m]
  · have hTT0' : T < T0 := lt_of_not_ge hTT0
    obtain ⟨n, hn⟩ : ∃ n : ℕ, T0 ≤ T + (n : ℝ) * Pmin := by
      obtain ⟨n, hn⟩ := exists_nat_gt ((T0 - T) / Pmin)
      refine ⟨n, ?_⟩
      have h := mul_lt_mul_of_pos_right hn hPmin
      have h' : (T0 - T) / Pmin * Pmin = T0 - T := by
        field_simp [ne_of_gt hPmin]
      rw [h'] at h
      linarith
    let P : ℕ → Prop := fun k => T0 ≤ T + (k : ℝ) * Pmin
    have hPex : ∃ k, P k := ⟨n, hn⟩
    let n0 : ℕ := Nat.find hPex
    have hbig : T0 ≤ T + (n0 : ℝ) * Pmin := Nat.find_spec hPex
    have hmin : ∀ k < n0, ¬ T0 ≤ T + (k : ℝ) * Pmin := fun k hk =>
      Nat.find_min hPex hk
    have hn_ne : n0 ≠ 0 := by
      intro h0
      rw [h0] at hbig
      simp at hbig
      linarith
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
    rw [hm] at hbig hmin
    have hlt : T + (m : ℝ) * Pmin < T0 := by
      by_contra hnot
      exact hmin m (Nat.lt_succ_self m) (le_of_not_gt hnot)
    let X : ℝ := T + ((m : ℝ) + 1) * Pmin
    have hcast : ((Nat.succ m : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hXge : T0 ≤ X := by
      dsimp [X]
      simpa [hcast] using hbig
    have hXlt : X < T0 + Pmin := by
      dsimp [X]
      linarith
    have hXmem : X ∈ Set.Ico T0 (T0 + Pmin) := ⟨hXge, hXlt⟩
    have hXT : X = T + ((m + 1 : ℕ) : ℝ) * Pmin := by
      have hcast' : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      dsimp [X]
      rw [hcast']
    refine ⟨(X : AddCircle Pmin), ?_⟩
    rw [AddCircle.liftIco_coe_apply hXmem]
    rw [hXT, hiter T hT (m + 1)]


/-- The range of a half-arc circle is open in the regular level set: at every point the
flow is locally the regular-level arc of one of the finitely many boxes. -/
lemma range_circle_open_in_level (s0 : HalfArcState C) {T0 Pmin : ℝ}
    [Fact (0 < Pmin)] {Γ : AddCircle Pmin → X}
    (hT0 : 0 < T0)
    (hΓval : ∀ z : AddCircle Pmin,
      Γ z = halfArcFlow s0 (AddCircle.equivIco Pmin T0 z).1)
    (hΓrange : ∀ T : ℝ, 0 ≤ T → halfArcFlow s0 T ∈ Set.range Γ) :
    ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ := by
  classical
  intro y hy
  rcases hy with ⟨z, rfl⟩
  let T : ℝ := (AddCircle.equivIco Pmin T0 z).1
  have hTmem : T ∈ Set.Ico T0 (T0 + Pmin) := (AddCircle.equivIco Pmin T0 z).2
  have hTpos : 0 < T := lt_of_lt_of_le hT0 hTmem.1
  have hval : Γ z = halfArcFlow s0 T := hΓval z
  obtain ⟨q, hq, u, hu, hev⟩ := halfArcFlow_eventuallyEq_arc s0 hTpos
  have hat0 : halfArcFlow s0 T = regularLevelArc (C.φ q) ε u := by
    simpa using hev.self_of_nhds
  obtain ⟨η1, hη1pos, hη1⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨η2, hη2pos, hη2⟩ :=
    Metric.isOpen_iff.mp (isOpen_regularLevelInterval (C.φ q q) (C.δ q)) u hu
  let r : ℝ := min (min η1 T) η2
  have hrpos : 0 < r := lt_min (lt_min hη1pos hTpos) hη2pos
  let O : Set X := {x | x ∈ (C.φ q).source ∧ |(C.φ q x).im - u| < r}
  have hOopen : IsOpen O := by
    have hcont : ContinuousOn (C.φ q) (C.φ q).source := (C.φ q).continuousOn_toFun
    have hpre : IsOpen {w : ℂ | |w.im - u| < r} := by
      have hc : Continuous (fun w : ℂ => |w.im - u|) := by fun_prop
      exact isOpen_lt hc continuous_const
    exact hcont.isOpen_inter_preimage (C.φ q).open_source hpre
  have hyO : Γ z ∈ O := by
    rw [hval, hat0]
    refine ⟨regularLevelArc_mem_source (C.isCoord q hq).1 hu, ?_⟩
    rw [regularLevelArc_coord (C.isCoord q hq).1 hu]
    simp [hrpos]
  refine ⟨O, hOopen, hyO, ?_⟩
  intro x hx
  rcases hx with ⟨hxO, hxL⟩
  rcases hxO with ⟨hxsrc, hxim⟩
  let t : ℝ := (C.φ q x).im
  have hloc := (C.isCoord q hq).1
  have hre : (C.φ q x).re = ε := by
    rw [← hloc.2.2.2.2.1 x hxsrc, hxL.2]
  have htclose : |t - u| < r := by simpa [t] using hxim
  have htI : t ∈ regularLevelInterval (C.φ q q) (C.δ q) := by
    have hleη2 : r ≤ η2 := min_le_right _ _
    have hdist : dist t u < η2 := by
      simpa [Real.dist_eq] using lt_of_lt_of_le htclose hleη2
    exact hη2 hdist
  have hxarc : regularLevelArc (C.φ q) ε t = x :=
    regularLevelArc_eq_of_mem_source hloc hxsrc hxL.2
  have ht_η1 : |t - u| < η1 :=
    lt_of_lt_of_le htclose (le_trans (min_le_left _ _) (min_le_left _ _))
  have ht_shift_nonneg : 0 ≤ T + (t - u) := by
    have habs := abs_lt.mp htclose
    have hleT : r ≤ T := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith [habs.1, hleT]
  have hflow : halfArcFlow s0 (T + (t - u)) =
      regularLevelArc (C.φ q) ε (u + (t - u)) :=
    hη1 (by simpa [Real.dist_eq] using ht_η1)
  have harg : u + (t - u) = t := by ring
  have hmemrange : halfArcFlow s0 (T + (t - u)) ∈ Set.range Γ :=
    hΓrange (T + (t - u)) ht_shift_nonneg
  have harcrange : regularLevelArc (C.φ q) ε t ∈ Set.range Γ := by
    simpa [hflow, harg] using hmemrange
  simpa [← hxarc] using harcrange


/-- A full local level arc lying in a clopen subset of the regular level set is entirely
contained in that subset.  The proof is the usual connectedness argument on the parameter
interval of the box. -/
lemma regularLevelArc_mem_of_clopen_level_range
    (C : IsFiniteRegularLevelHalfArcCover U G ε) {q : X} (hq : q ∈ C.centers)
    {R : Set X}
    (hRclosed : IsClosed R)
    (hRopen : ∀ y ∈ R, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ R)
    {t0 : ℝ} (ht0 : t0 ∈ regularLevelInterval (C.φ q q) (C.δ q))
    (ht0R : regularLevelArc (C.φ q) ε t0 ∈ R) :
    ∀ t ∈ regularLevelInterval (C.φ q q) (C.δ q),
      regularLevelArc (C.φ q) ε t ∈ R := by
  classical
  let c : ℂ := C.φ q q
  let δ : ℝ := C.δ q
  let I : Set ℝ := regularLevelInterval c δ
  have hIeq : I = Set.Ioo (c.im - δ) (c.im + δ) := by
    ext t
    simp only [I, regularLevelInterval, Set.mem_ofPred_eq, Set.mem_Ioo]
    constructor
    · intro ht
      have h := abs_lt.mp ht
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hIpre : IsPreconnected I := by
    rw [hIeq]
    exact isPreconnected_Ioo
  let S : Set ℝ := {t | t ∈ I ∧ regularLevelArc (C.φ q) ε t ∈ R}
  let V : Set ℝ := {t | t ∈ I ∧ regularLevelArc (C.φ q) ε t ∉ R}
  have hloc : ContinuousOn (regularLevelArc (C.φ q) ε)
      (regularLevelInterval (C.φ q q) (C.δ q)) :=
    regularLevelArc_continuousOn (C.isCoord q hq).1
  have hSopen : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro t ht
    rcases ht with ⟨htI, htR⟩
    obtain ⟨O, hOopen, hOt, hOsub⟩ := hRopen _ htR
    have hcontAt : ContinuousAt (regularLevelArc (C.φ q) ε) t :=
      hloc.continuousAt ((isOpen_regularLevelInterval _ _).mem_nhds htI)
    have hevO : ∀ᶠ s in 𝓝 t, regularLevelArc (C.φ q) ε s ∈ O :=
      hcontAt.eventually (hOopen.mem_nhds hOt)
    obtain ⟨W, hWsub, hWopen, htW⟩ := _root_.mem_nhds_iff.mp hevO
    refine ⟨W ∩ I, ?_, hWopen.inter (isOpen_regularLevelInterval _ _),
      ⟨htW, htI⟩⟩
    intro s hs
    rcases hs with ⟨hsW, hsI⟩
    refine ⟨hsI, ?_⟩
    have hsO : regularLevelArc (C.φ q) ε s ∈ O := hWsub hsW
    have hsL : regularLevelArc (C.φ q) ε s ∈ {x : X | x ∈ U ∧ G x = ε} :=
      C.arc_mem q hq s (by simpa [I, c, δ] using hsI)
    exact hOsub ⟨hsO, hsL⟩
  have hVopen : IsOpen V := by
    rw [isOpen_iff_forall_mem_open]
    intro t ht
    rcases ht with ⟨htI, htNotR⟩
    have hcontAt : ContinuousAt (regularLevelArc (C.φ q) ε) t :=
      hloc.continuousAt ((isOpen_regularLevelInterval _ _).mem_nhds htI)
    have hcomp : IsOpen (Rᶜ) := hRclosed.isOpen_compl
    have hev : ∀ᶠ s in 𝓝 t, regularLevelArc (C.φ q) ε s ∈ Rᶜ :=
      hcontAt.eventually (hcomp.mem_nhds htNotR)
    obtain ⟨W, hWsub, hWopen, htW⟩ := _root_.mem_nhds_iff.mp hev
    refine ⟨W ∩ I, ?_, hWopen.inter (isOpen_regularLevelInterval _ _),
      ⟨htW, htI⟩⟩
    intro s hs
    rcases hs with ⟨hsW, hsI⟩
    exact ⟨hsI, hWsub hsW⟩
  have hdisj : Disjoint S V := by
    rw [Set.disjoint_left]
    intro t htS htV
    exact htV.2 htS.2
  have hsub : I ⊆ S ∪ V := by
    intro t htI
    by_cases h : regularLevelArc (C.φ q) ε t ∈ R
    · exact Or.inl ⟨htI, h⟩
    · exact Or.inr ⟨htI, h⟩
  have hne : (I ∩ S).Nonempty := ⟨t0, ht0, ht0, ht0R⟩
  have hIsubS : I ⊆ S :=
    hIpre.subset_left_of_subset_union hSopen hVopen hdisj hsub hne
  intro t ht
  exact (hIsubS ht).2


/-- From any half-box state, the half-arc cover produces an embedded circle in the regular
level set: the flow is periodic for all sufficiently late times, has a minimal positive
period, and is injective on a fundamental half-open interval. -/
theorem exists_embedded_level_circle_of_halfArcCover (s0 : HalfArcState C) :
    ∃ (T0 Pmin : ℝ) (Γ : AddCircle Pmin → X),
      0 < T0 ∧ 0 < Pmin ∧ Function.Injective Γ ∧ Continuous Γ ∧
      (∀ z : AddCircle Pmin, G (Γ z) = ε) ∧
      (∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε}) ∧
      (∀ T : ℝ, 0 ≤ T → halfArcFlow s0 T ∈ Set.range Γ) ∧
      (∀ a : ℕ, ∀ t ∈ regularLevelInterval
          (C.φ (stepCenter s0 a) (stepCenter s0 a))
          (C.δ (stepCenter s0 a)),
        regularLevelArc (C.φ (stepCenter s0 a)) ε t ∈ Set.range Γ) ∧
      s0.point ∈ Set.range Γ ∧
      (∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
        O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ) := by
  classical
  obtain ⟨q, hq, a, b, _hab, hcentA, hcentB, hTa, hTb⟩ :=
    exists_repeated_center_large_gap s0
  have hcenter : stepCenter s0 a = stepCenter s0 b := by
    rw [hcentA, hcentB]
  have ha_pos : 0 < a := by
    have hmax := maxDelta_pos s0
    by_contra hnot
    have ha0 : a = 0 := Nat.eq_zero_of_not_pos hnot
    rw [ha0] at hTa
    simp [stepT] at hTa
    linarith
  have hb_pos : 0 < b := lt_trans ha_pos _hab
  obtain ⟨T0, P, hT0, hPpos, hloc⟩ :=
    exists_local_period_of_repeated_step s0 ha_pos hb_pos hcenter hTa hTb
  have hPper : ∀ T : ℝ, T0 ≤ T →
      halfArcFlow s0 (T + P) = halfArcFlow s0 T :=
    halfArcFlow_periodic_of_local_period s0 hT0 hPpos hloc
  obtain ⟨Pmin, hPminpos, hPminper, hPminmin⟩ :=
    exists_minimal_period s0 hT0 hPpos hPper
  have hinj : Set.InjOn (halfArcFlow s0) (Set.Ico T0 (T0 + Pmin)) :=
    halfArcFlow_injOn_Ico s0 hT0 hPminpos hPminper hPminmin
  have : Fact (0 < Pmin) := ⟨hPminpos⟩
  let f : ℝ → X := halfArcFlow s0
  have hfend : f T0 = f (T0 + Pmin) := (hPminper T0 le_rfl).symm
  have hcontOn : ContinuousOn f (Set.Icc T0 (T0 + Pmin)) :=
    (halfArcFlow_continuousOn_Ici s0).mono (by
      intro x hx
      exact le_trans hT0.le hx.1)
  let Γ : AddCircle Pmin → X := AddCircle.liftIco Pmin T0 f
  have hΓcont : Continuous Γ := by
    simpa [Γ] using
      (AddCircle.liftIco_continuous (p := Pmin) (a := T0) (f := f) hfend hcontOn)
  have hΓ_val : ∀ z : AddCircle Pmin,
      Γ z = f (AddCircle.equivIco Pmin T0 z).1 := by
    intro z
    let x := (AddCircle.equivIco Pmin T0 z).1
    have hxmem : x ∈ Set.Ico T0 (T0 + Pmin) :=
      (AddCircle.equivIco Pmin T0 z).2
    have hz : (x : AddCircle Pmin) = z :=
      AddCircle.coe_equivIco (p := Pmin) (a := T0) (y := z)
    calc Γ z = Γ (x : AddCircle Pmin) := by rw [hz]
      _ = f x := by
        simpa [Γ] using
          (AddCircle.liftIco_coe_apply (p := Pmin) (a := T0) (f := f) hxmem)
      _ = f (AddCircle.equivIco Pmin T0 z).1 := rfl
  have hΓinj : Function.Injective Γ := by
    intro z w hzw
    let x := (AddCircle.equivIco Pmin T0 z).1
    let y := (AddCircle.equivIco Pmin T0 w).1
    have hxmem : x ∈ Set.Ico T0 (T0 + Pmin) :=
      (AddCircle.equivIco Pmin T0 z).2
    have hymem : y ∈ Set.Ico T0 (T0 + Pmin) :=
      (AddCircle.equivIco Pmin T0 w).2
    have hfx : f x = f y := by
      rw [hΓ_val z, hΓ_val w] at hzw
      simpa [x, y, f] using hzw
    have hxy : x = y := hinj hxmem hymem hfx
    have hz : (x : AddCircle Pmin) = z :=
      AddCircle.coe_equivIco (p := Pmin) (a := T0) (y := z)
    have hw : (y : AddCircle Pmin) = w :=
      AddCircle.coe_equivIco (p := Pmin) (a := T0) (y := w)
    rw [← hz, ← hw, hxy]
  have hΓlevel : ∀ z : AddCircle Pmin, G (Γ z) = ε := by
    intro z
    rw [hΓ_val]
    have hxmem : (AddCircle.equivIco Pmin T0 z).1 ∈ Set.Ico T0 (T0 + Pmin) :=
      (AddCircle.equivIco Pmin T0 z).2
    exact (halfArcFlow_mem s0 (le_trans hT0.le hxmem.1)).2
  have hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε} := by
    intro z
    rw [hΓ_val]
    have hxmem : (AddCircle.equivIco Pmin T0 z).1 ∈ Set.Ico T0 (T0 + Pmin) :=
      (AddCircle.equivIco Pmin T0 z).2
    exact halfArcFlow_mem s0 (le_trans hT0.le hxmem.1)
  have hPminper_global : ∀ T : ℝ, 0 ≤ T →
      halfArcFlow s0 (T + Pmin) = halfArcFlow s0 T :=
    halfArcFlow_periodic_global s0 hT0 hPminpos hPminper
  have hΓrange : ∀ T : ℝ, 0 ≤ T → halfArcFlow s0 T ∈ Set.range Γ := by
    intro T hT
    simpa [Γ, f] using
      (halfArcFlow_mem_range_liftIco s0 hT0 hPminpos hPminper_global T hT)
  have hRclosed : IsClosed (Set.range Γ) := (isCompact_range hΓcont).isClosed
  have hRopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ :=
    range_circle_open_in_level s0 hT0 hΓ_val hΓrange
  have hFullArc : ∀ a : ℕ, ∀ t ∈ regularLevelInterval
      (C.φ (stepCenter s0 a) (stepCenter s0 a))
      (C.δ (stepCenter s0 a)),
      regularLevelArc (C.φ (stepCenter s0 a)) ε t ∈ Set.range Γ := by
    intro a t ht
    let q : X := stepCenter s0 a
    have hq : q ∈ C.centers := (stepState s0 a).center_mem
    have ht0I : stepParam s0 a ∈ regularLevelInterval (C.φ q q) (C.δ q) := by
      simpa [q, stepCenter, stepParam] using (stepState s0 a).param_mem_full
    have hnonneg : 0 ≤ stepT s0 a := by
      have h := stepT_mono s0 (Nat.zero_le a)
      simpa using h
    have hflow_at : halfArcFlow s0 (stepT s0 a) =
        regularLevelArc (C.φ q) ε (stepParam s0 a) := by
      have h := halfArcFlow_eq_stepArc_of_mem_Icc s0 (n := a) (T := stepT s0 a) le_rfl
        (stepT_strictMono s0 (Nat.lt_succ_self a)).le
      simpa [halfArcStepArc, q, stepCenter, stepParam] using h
    have ht0R : regularLevelArc (C.φ q) ε (stepParam s0 a) ∈ Set.range Γ := by
      rw [← hflow_at]
      exact hΓrange (stepT s0 a) hnonneg
    exact regularLevelArc_mem_of_clopen_level_range C hq hRclosed hRopen ht0I ht0R t ht
  have hStart : s0.point ∈ Set.range Γ := by
    have h0 := hΓrange 0 le_rfl
    have hzero : halfArcFlow s0 0 = s0.point := by
      rw [halfArcFlow_zero s0]
      simp [flowSeg, stepState, stepT_zero, HalfArcState.point]
    simpa [hzero] using h0
  have hOpenRange : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ :=
    range_circle_open_in_level s0 hT0 hΓ_val hΓrange
  exact ⟨T0, Pmin, Γ, hT0, hPminpos, hΓinj, hΓcont, hΓlevel,
    hΓmem, hΓrange, hFullArc, hStart, hOpenRange⟩



/-- The same embedded circle repackaged through the periodic-parametrization criterion
`isEmbedding_circle_of_periodic_levelArc`. -/
theorem exists_embedded_level_circle_via_periodicParametrization (s0 : HalfArcState C) :
    ∃ (T0 Pmin : ℝ) (Γ : AddCircle Pmin → X),
      0 < T0 ∧ 0 < Pmin ∧ Function.Injective Γ ∧ Continuous Γ ∧
      (∀ z : AddCircle Pmin, G (Γ z) = ε) := by
  obtain ⟨T0, Pmin, Γ0, hT0, hPminpos, hinj0, hcont0, hlevel0, _, _, _, _, _⟩ :=
    exists_embedded_level_circle_of_halfArcCover s0
  let γ : ℝ → X := fun T => Γ0 (T : AddCircle Pmin)
  have hcontγ : Continuous γ := by
    exact hcont0.comp (AddCircle.continuous_mk' Pmin)
  have hlevelγ : ∀ T : ℝ, G (γ T) = ε := fun T => hlevel0 (T : AddCircle Pmin)
  have hperγ : ∀ T : ℝ, γ (T + Pmin) = γ T := by
    intro T
    have hclass : ((T + Pmin : ℝ) : AddCircle Pmin) = (T : AddCircle Pmin) :=
      AddCircle.coe_add_period (p := Pmin) T
    change Γ0 ((T + Pmin : ℝ) : AddCircle Pmin) = Γ0 (T : AddCircle Pmin)
    exact congrArg Γ0 hclass
  have hinjγ : ∀ T S : ℝ, γ T = γ S → ∃ k : ℤ, T - S = (k : ℝ) * Pmin := by
    intro T S h
    have hclass : (T : AddCircle Pmin) = (S : AddCircle Pmin) := hinj0 h
    have hmem : T - S ∈ AddSubgroup.zmultiples Pmin :=
      QuotientAddGroup.eq_iff_sub_mem.mp hclass
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    refine ⟨k, ?_⟩
    rw [← hk, zsmul_eq_mul]
  obtain ⟨Γ, hΓinj, hΓcont, hΓlevel, _⟩ :=
    isEmbedding_circle_of_periodic_levelArc hPminpos γ hcontγ hlevelγ hperγ hinjγ
  exact ⟨T0, Pmin, Γ, hT0, hPminpos, hΓinj, hΓcont, hΓlevel⟩


/-- The half-box state at a box centre, with its half-interval parameter chosen to be the
centre coordinate. -/
noncomputable def centerHalfArcState
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (q : X) (hq : q ∈ C.centers) :
    HalfArcState C where
  center := q
  center_mem := hq
  param := (C.φ q q).im
  param_mem := by
    have hδ : 0 < C.δ q / 2 := half_pos (C.isCoord q hq).1.1
    simpa [regularLevelInterval] using hδ

/-- Finitely many embedded level circles cover the compact regular level set: one circle
for each box centre, whose range contains the full local arc around that centre. -/
theorem exists_finite_embedded_level_circles_cover
    (C : IsFiniteRegularLevelHalfArcCover U G ε) :
    ∃ (Pmin : ↥C.centers → ℝ) (Γ : ∀ q : ↥C.centers, AddCircle (Pmin q) → X),
      (∀ q, 0 < Pmin q) ∧
      (∀ q, Function.Injective (Γ q)) ∧
      (∀ q, Continuous (Γ q)) ∧
      (∀ q z, Γ q z ∈ {y : X | y ∈ U ∧ G y = ε}) ∧
      (∀ q : ↥C.centers, q.1 ∈ Set.range (Γ q)) ∧
      (∀ q : ↥C.centers, ∀ t ∈ levelArcParamSet C q.1,
        regularLevelArc (C.φ q.1) ε ((C.φ q.1 q.1).im + t) ∈ Set.range (Γ q)) ∧
      (∀ x ∈ {y : X | y ∈ U ∧ G y = ε}, ∃ q : ↥C.centers, x ∈ Set.range (Γ q)) := by
  classical
  have hcircle : ∀ q : ↥C.centers, ∃ (Pmin : ℝ) (Γ : AddCircle Pmin → X),
      0 < Pmin ∧ Function.Injective Γ ∧ Continuous Γ ∧
      (∀ z, Γ z ∈ {y : X | y ∈ U ∧ G y = ε}) ∧
      q.1 ∈ Set.range Γ ∧
      (∀ t ∈ levelArcParamSet C q.1,
        regularLevelArc (C.φ q.1) ε ((C.φ q.1 q.1).im + t) ∈ Set.range Γ) := by
    intro q
    let s : HalfArcState C := centerHalfArcState C q.1 q.2
    obtain ⟨T0, Pmin, Γ, hT0, hPmin, hInj, hCont, hLevel, hMem, hRange,
      hFullArc, hStart, _hOpenRange⟩ := exists_embedded_level_circle_of_halfArcCover s
    refine ⟨Pmin, Γ, hPmin, hInj, hCont, hMem, ?_, ?_⟩
    · have hloc := (C.isCoord q.1 q.2).1
      have hGq : G q.1 = ε := by
        rw [hloc.2.2.2.2.1 q.1 hloc.2.1, hloc.2.2.1]
      have hsp : s.point = q.1 := by
        simpa [s, HalfArcState.point, centerHalfArcState] using
          (regularLevelArc_eq_of_mem_source hloc hloc.2.1 hGq)
      simpa [hsp] using hStart
    · intro t ht
      have hcenter0 : stepCenter s 0 = q.1 := by
        simp [stepCenter, s, centerHalfArcState]
      have htI : (C.φ q.1 q.1).im + t ∈ regularLevelInterval
          (C.φ (stepCenter s 0) (stepCenter s 0)) (C.δ (stepCenter s 0)) := by
        rw [hcenter0]
        have htabs : |t| < C.δ q.1 := abs_lt.mpr ht
        change |((C.φ q.1 q.1).im + t) - (C.φ q.1 q.1).im| < C.δ q.1
        simpa using htabs
      have hmem := hFullArc 0 ((C.φ q.1 q.1).im + t) htI
      simpa [stepCenter, s, centerHalfArcState] using hmem
  let Pmin : ↥C.centers → ℝ := fun q => Classical.choose (hcircle q)
  let Γ : ∀ q : ↥C.centers, AddCircle (Pmin q) → X := fun q =>
    Classical.choose (Classical.choose_spec (hcircle q))
  have hspec : ∀ q : ↥C.centers,
      0 < Pmin q ∧ Function.Injective (Γ q) ∧ Continuous (Γ q) ∧
      (∀ z, Γ q z ∈ {y : X | y ∈ U ∧ G y = ε}) ∧
      q.1 ∈ Set.range (Γ q) ∧
      (∀ t ∈ levelArcParamSet C q.1,
        regularLevelArc (C.φ q.1) ε ((C.φ q.1 q.1).im + t) ∈ Set.range (Γ q)) := by
    intro q
    dsimp only [Pmin, Γ]
    exact Classical.choose_spec (Classical.choose_spec (hcircle q))
  refine ⟨Pmin, Γ, fun q => (hspec q).1, fun q => (hspec q).2.1,
    fun q => (hspec q).2.2.1, fun q => (hspec q).2.2.2.1,
    fun q => (hspec q).2.2.2.2.1, fun q => (hspec q).2.2.2.2.2, ?_⟩
  intro x hx
  rcases C.cover x hx with ⟨q, hq, t, ht, hxt⟩
  let qmem : ↥C.centers := ⟨q, hq⟩
  refine ⟨qmem, ?_⟩
  have htabs0 : |t - (C.φ q q).im| < C.δ q / 2 := by
    simpa [regularLevelInterval] using ht
  have hδ : 0 < C.δ q := (C.isCoord q hq).1.1
  have htrel : t - (C.φ q q).im ∈ levelArcParamSet C q := by
    have hlt : |t - (C.φ q q).im| < C.δ q :=
      lt_trans htabs0 (half_lt_self hδ)
    exact abs_lt.mp hlt
  have hmem := (hspec qmem).2.2.2.2.2 (t - (C.φ q q).im) htrel
  have harg : (C.φ q q).im + (t - (C.φ q q).im) = t := by ring
  have hxeq : x = regularLevelArc (C.φ q) ε
      ((C.φ q q).im + (t - (C.φ q q).im)) := by
    rw [harg, ← hxt]
  rw [hxeq]
  exact hmem

end HalfArcStepping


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

/-- The local normal collars of a half-box state and its successor agree near the shared
exit point, with the same normal coordinate `u = G - ε` and the same parameter shift as
the level arcs. -/
lemma HalfArcState.exists_local_normal_translation
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    {C : IsFiniteRegularLevelHalfArcCover U G ε} (s : HalfArcState C) :
    ∃ η > 0, ∀ h u : ℝ, |h| < η → |u| < η →
      regularLevelLocalCollar (C.φ s.nextState.center) ε (s.nextState.param + h) u =
      regularLevelLocalCollar (C.φ s.center) ε (s.param + s.stepTime + h) u := by
  classical
  let q : X := s.center
  let q' : X := s.nextState.center
  let φ := C.φ q
  let φ' := C.φ q'
  let δ := C.δ q
  let δ' := C.δ q'
  let t : ℝ := s.param
  let st : ℝ := s.stepTime
  let t' : ℝ := s.nextState.param
  let p : X := s.exitPoint
  have hloc : IsRegularLevelLocalCoordinate G ε q φ δ := s.local
  have hloc' : IsRegularLevelLocalCoordinate G ε q' φ' δ' := s.nextState.local
  have hsrc_φ : p ∈ φ.source := by
    show regularLevelArc φ ε (t + st) ∈ φ.source
    exact regularLevelArc_mem_source hloc s.exit_param_mem_full
  have hparam'_full : t' ∈ regularLevelInterval (φ' q') δ' :=
    s.nextState.param_mem_full
  have hsrc_φ' : p ∈ φ'.source := by
    have hp : p = s.nextState.point := s.nextState_point.symm
    rw [hp]
    exact regularLevelArc_mem_source hloc' hparam'_full
  have hp_overlap : p ∈ φ.source ∩ φ'.source := ⟨hsrc_φ, hsrc_φ'⟩
  obtain ⟨c, hc⟩ := regularLevel_localCoordinate_translation hloc hloc' hp_overlap
  have hpcoord_φ : φ p = (ε : ℂ) + ((t + st : ℝ) : ℂ) * Complex.I := by
    show φ (regularLevelArc φ ε (t + st)) = _
    exact regularLevelArc_coord hloc s.exit_param_mem_full
  have hpcoord_φ' : φ' p = (ε : ℂ) + ((t' : ℝ) : ℂ) * Complex.I := by
    have hp : p = s.nextState.point := s.nextState_point.symm
    rw [hp]
    exact s.nextState.point_coord
  have hc_p := hc p (mem_connectedComponentIn hp_overlap)
  have hc_eq : c = t' - (t + st) := by
    have key : (ε : ℂ) + ((t' : ℝ) : ℂ) * Complex.I =
        ((ε : ℂ) + ((t + st : ℝ) : ℂ) * Complex.I) + (c : ℂ) * Complex.I := by
      rw [← hpcoord_φ, ← hpcoord_φ']
      exact hc_p
    have him := congrArg Complex.im key
    simp [Complex.add_im, Complex.mul_im] at him
    linarith
  let L : ℂ → ℂ := fun w =>
    ((ε + w.im : ℝ) : ℂ) + ((t + st + w.re : ℝ) : ℂ) * Complex.I
  have hL0 : L 0 = φ p := by
    simp only [L, Complex.zero_re, Complex.zero_im, add_zero]
    exact hpcoord_φ.symm
  have hLcont : Continuous L := by
    dsimp [L]
    fun_prop
  obtain ⟨η0, hη0pos, hη0⟩ := Metric.eventually_nhds_iff.mp
    (hLcont.continuousAt.eventually
      (φ.open_target.mem_nhds (by rw [hL0]; exact φ.map_source hsrc_φ)))
  let Φ : ℂ → X := fun w => φ.symm (L w)
  have hΦ0 : Φ 0 = p := by
    dsimp [Φ]
    rw [hL0]
    exact φ.left_inv hsrc_φ
  have hΦcontAt : ContinuousAt Φ 0 := by
    have hLca : ContinuousAt L 0 := hLcont.continuousAt
    have hsymm : ContinuousAt φ.symm (L 0) :=
      φ.continuousAt_symm (by rw [hL0]; exact φ.map_source hsrc_φ)
    exact hsymm.comp hLca
  have hInterOpen : IsOpen (φ.source ∩ φ'.source) :=
    φ.open_source.inter φ'.open_source
  have hΦ0mem : Φ 0 ∈ φ.source ∩ φ'.source := by
    rw [hΦ0]
    exact hp_overlap
  obtain ⟨η1, hη1pos, hη1⟩ := Metric.eventually_nhds_iff.mp
    (hΦcontAt.eventually (hInterOpen.mem_nhds hΦ0mem))
  let R : ℝ := min η0 η1
  have hRpos : 0 < R := lt_min hη0pos hη1pos
  let η : ℝ := R / 2
  have hηpos : 0 < η := half_pos hRpos
  have hΦcontOn : ContinuousOn Φ (Metric.ball (0 : ℂ) R) := by
    intro w hw
    have hwR : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hw0 : ‖w‖ < η0 := lt_of_lt_of_le hwR (min_le_left _ _)
    have hwtar : L w ∈ φ.target := hη0 (by simpa [dist_zero_right] using hw0)
    exact (φ.continuousAt_symm hwtar).comp hLcont.continuousAt |>.continuousWithinAt
  have hImgPre : IsPreconnected (Φ '' Metric.ball (0 : ℂ) R) :=
    isPreconnected_ball.image Φ hΦcontOn
  have hImgSub : Φ '' Metric.ball (0 : ℂ) R ⊆ φ.source ∩ φ'.source := by
    rintro _ ⟨w, hw, rfl⟩
    have hwR : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hw1 : ‖w‖ < η1 := lt_of_lt_of_le hwR (min_le_right _ _)
    exact hη1 (by simpa [dist_zero_right] using hw1)
  have h0memBall : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self hRpos
  have h0Img : p ∈ Φ '' Metric.ball (0 : ℂ) R := ⟨0, h0memBall, hΦ0⟩
  have hImgComp : Φ '' Metric.ball (0 : ℂ) R ⊆
      connectedComponentIn (φ.source ∩ φ'.source) p :=
    hImgPre.subset_connectedComponentIn h0Img hImgSub
  refine ⟨η, hηpos, ?_⟩
  intro h u hh hu
  let w : ℂ := (h : ℂ) + (u : ℂ) * Complex.I
  have hwre : w.re = h := by simp [w]
  have hwim : w.im = u := by simp [w]
  have hwnorm : ‖w‖ < R := by
    have htri : ‖w‖ ≤ ‖(h : ℂ)‖ + ‖(u : ℂ) * Complex.I‖ := norm_add_le _ _
    have h1 : ‖(h : ℂ)‖ = |h| := by simp
    have h2 : ‖(u : ℂ) * Complex.I‖ = |u| := by simp
    have hsum : |h| + |u| < R := by
      have hR : R = 2 * η := by dsimp [η]; ring
      linarith
    linarith
  have hwball : w ∈ Metric.ball (0 : ℂ) R := by
    simpa [Metric.mem_ball, dist_zero_right] using hwnorm
  have hwInt : Φ w ∈ φ.source ∩ φ'.source := hImgSub ⟨w, hwball, rfl⟩
  have hwComp : Φ w ∈ connectedComponentIn (φ.source ∩ φ'.source) p :=
    hImgComp ⟨w, hwball, rfl⟩
  have hLwTar : L w ∈ φ.target := by
    have hw0 : ‖w‖ < η0 := lt_of_lt_of_le hwnorm (min_le_left _ _)
    exact hη0 (by simpa [dist_zero_right] using hw0)
  have hφΦ : φ (Φ w) = L w := by
    dsimp [Φ]
    exact φ.right_inv hLwTar
  have htrans := hc (Φ w) hwComp
  have hφ'Φ : φ' (Φ w) =
      ((ε + w.im : ℝ) : ℂ) + ((t' + w.re : ℝ) : ℂ) * Complex.I := by
    rw [htrans, hφΦ]
    dsimp [L]
    have hcast : ((t' + w.re : ℝ) : ℂ) =
        ((t + st + w.re : ℝ) : ℂ) + (c : ℂ) := by
      rw [hc_eq]
      push_cast
      ring
    rw [hcast]
    ring
  have hleft : φ'.symm (φ' (Φ w)) = Φ w := φ'.left_inv hwInt.2
  have hcoord : ((ε + u : ℝ) : ℂ) + ((t' + h : ℝ) : ℂ) * Complex.I =
      φ' (Φ w) := by
    rw [hφ'Φ, hwre, hwim]
  calc
    regularLevelLocalCollar φ' ε (t' + h) u
        = φ'.symm (((ε + u : ℝ) : ℂ) + ((t' + h : ℝ) : ℂ) * Complex.I) := rfl
    _ = φ'.symm (φ' (Φ w)) := by rw [hcoord]
    _ = Φ w := hleft
    _ = regularLevelLocalCollar φ ε (t + st + h) u := by
      dsimp [Φ, L, regularLevelLocalCollar]
      rw [hwre, hwim]

/-- Local normal collars of two regular-level boxes meeting at the same level point agree
near that point, with the same normal coordinate `u = G - ε` and the exact translation of
the level parameter. -/
lemma regularLevelLocalCollar_eq_near_of_eq
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {G : X → ℝ} {ε : ℝ}
    {q₁ q₂ : X} {φ₁ φ₂ : OpenPartialHomeomorph X ℂ} {δ₁ δ₂ : ℝ}
    (h₁ : IsRegularLevelLocalCoordinate G ε q₁ φ₁ δ₁)
    (h₂ : IsRegularLevelLocalCoordinate G ε q₂ φ₂ δ₂)
    {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ regularLevelInterval (φ₁ q₁) δ₁)
    (ht₂ : t₂ ∈ regularLevelInterval (φ₂ q₂) δ₂)
    (heq : regularLevelArc φ₁ ε t₁ = regularLevelArc φ₂ ε t₂) :
    ∃ η > 0, ∀ h u : ℝ, |h| < η → |u| < η →
      regularLevelLocalCollar φ₂ ε (t₂ + h) u =
        regularLevelLocalCollar φ₁ ε (t₁ + h) u := by
  classical
  let φ := φ₁
  let φ' := φ₂
  let p := regularLevelArc φ₁ ε t₁
  have hp_eq : p = regularLevelArc φ₂ ε t₂ := by simpa [p] using heq
  have hsrc_φ : p ∈ φ.source := regularLevelArc_mem_source h₁ ht₁
  have hsrc_φ' : p ∈ φ'.source := by
    rw [hp_eq]
    exact regularLevelArc_mem_source h₂ ht₂
  have hp_overlap : p ∈ φ.source ∩ φ'.source := ⟨hsrc_φ, hsrc_φ'⟩
  obtain ⟨c, hc⟩ := regularLevel_localCoordinate_translation h₁ h₂ hp_overlap
  have hpcoord_φ : φ p = (ε : ℂ) + ((t₁ : ℝ) : ℂ) * Complex.I :=
    regularLevelArc_coord h₁ ht₁
  have hpcoord_φ' : φ' p = (ε : ℂ) + ((t₂ : ℝ) : ℂ) * Complex.I := by
    rw [hp_eq]
    exact regularLevelArc_coord h₂ ht₂
  have hc_p := hc p (mem_connectedComponentIn hp_overlap)
  have hc_eq : c = t₂ - t₁ := by
    have key : (ε : ℂ) + ((t₂ : ℝ) : ℂ) * Complex.I =
        ((ε : ℂ) + ((t₁ : ℝ) : ℂ) * Complex.I) + (c : ℂ) * Complex.I := by
      rw [← hpcoord_φ, ← hpcoord_φ']
      exact hc_p
    have him := congrArg Complex.im key
    simp [Complex.add_im, Complex.mul_im] at him
    linarith
  let L : ℂ → ℂ := fun w =>
    ((ε + w.im : ℝ) : ℂ) + ((t₁ + w.re : ℝ) : ℂ) * Complex.I
  have hL0 : L 0 = φ p := by
    simp only [L, Complex.zero_re, Complex.zero_im, add_zero]
    exact hpcoord_φ.symm
  have hLcont : Continuous L := by
    dsimp [L]
    fun_prop
  obtain ⟨η0, hη0pos, hη0⟩ := Metric.eventually_nhds_iff.mp
    (hLcont.continuousAt.eventually
      (φ.open_target.mem_nhds (by rw [hL0]; exact φ.map_source hsrc_φ)))
  let Φ : ℂ → X := fun w => φ.symm (L w)
  have hΦ0 : Φ 0 = p := by
    dsimp [Φ]
    rw [hL0]
    exact φ.left_inv hsrc_φ
  have hΦcontAt : ContinuousAt Φ 0 := by
    have hLca : ContinuousAt L 0 := hLcont.continuousAt
    have hsymm : ContinuousAt φ.symm (L 0) :=
      φ.continuousAt_symm (by rw [hL0]; exact φ.map_source hsrc_φ)
    exact hsymm.comp hLca
  have hInterOpen : IsOpen (φ.source ∩ φ'.source) :=
    φ.open_source.inter φ'.open_source
  have hΦ0mem : Φ 0 ∈ φ.source ∩ φ'.source := by
    rw [hΦ0]
    exact hp_overlap
  obtain ⟨η1, hη1pos, hη1⟩ := Metric.eventually_nhds_iff.mp
    (hΦcontAt.eventually (hInterOpen.mem_nhds hΦ0mem))
  let R : ℝ := min η0 η1
  have hRpos : 0 < R := lt_min hη0pos hη1pos
  let η : ℝ := R / 2
  have hηpos : 0 < η := half_pos hRpos
  have hΦcontOn : ContinuousOn Φ (Metric.ball (0 : ℂ) R) := by
    intro w hw
    have hwR : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hw0 : ‖w‖ < η0 := lt_of_lt_of_le hwR (min_le_left _ _)
    have hwtar : L w ∈ φ.target := hη0 (by simpa [dist_zero_right] using hw0)
    exact (φ.continuousAt_symm hwtar).comp hLcont.continuousAt |>.continuousWithinAt
  have hImgPre : IsPreconnected (Φ '' Metric.ball (0 : ℂ) R) :=
    isPreconnected_ball.image Φ hΦcontOn
  have hImgSub : Φ '' Metric.ball (0 : ℂ) R ⊆ φ.source ∩ φ'.source := by
    rintro _ ⟨w, hw, rfl⟩
    have hwR : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hw1 : ‖w‖ < η1 := lt_of_lt_of_le hwR (min_le_right _ _)
    exact hη1 (by simpa [dist_zero_right] using hw1)
  have h0memBall : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self hRpos
  have h0Img : p ∈ Φ '' Metric.ball (0 : ℂ) R := ⟨0, h0memBall, hΦ0⟩
  have hImgComp : Φ '' Metric.ball (0 : ℂ) R ⊆
      connectedComponentIn (φ.source ∩ φ'.source) p :=
    hImgPre.subset_connectedComponentIn h0Img hImgSub
  refine ⟨η, hηpos, ?_⟩
  intro h u hh hu
  let w : ℂ := (h : ℂ) + (u : ℂ) * Complex.I
  have hwre : w.re = h := by simp [w]
  have hwim : w.im = u := by simp [w]
  have hwnorm : ‖w‖ < R := by
    have htri : ‖w‖ ≤ ‖(h : ℂ)‖ + ‖(u : ℂ) * Complex.I‖ := norm_add_le _ _
    have h1 : ‖(h : ℂ)‖ = |h| := by simp
    have h2 : ‖(u : ℂ) * Complex.I‖ = |u| := by simp
    have hsum : |h| + |u| < R := by
      have hR : R = 2 * η := by dsimp [η]; ring
      linarith
    linarith
  have hwball : w ∈ Metric.ball (0 : ℂ) R := by
    simpa [Metric.mem_ball, dist_zero_right] using hwnorm
  have hwInt : Φ w ∈ φ.source ∩ φ'.source := hImgSub ⟨w, hwball, rfl⟩
  have hwComp : Φ w ∈ connectedComponentIn (φ.source ∩ φ'.source) p :=
    hImgComp ⟨w, hwball, rfl⟩
  have hLwTar : L w ∈ φ.target := by
    have hw0 : ‖w‖ < η0 := lt_of_lt_of_le hwnorm (min_le_left _ _)
    exact hη0 (by simpa [dist_zero_right] using hw0)
  have hφΦ : φ (Φ w) = L w := by
    dsimp [Φ]
    exact φ.right_inv hLwTar
  have htrans := hc (Φ w) hwComp
  have hφ'Φ : φ' (Φ w) =
      ((ε + w.im : ℝ) : ℂ) + ((t₂ + w.re : ℝ) : ℂ) * Complex.I := by
    rw [htrans, hφΦ]
    dsimp [L]
    have hcast : ((t₂ + w.re : ℝ) : ℂ) =
        ((t₁ + w.re : ℝ) : ℂ) + (c : ℂ) := by
      rw [hc_eq]
      push_cast
      ring
    rw [hcast]
    ring
  have hleft : φ'.symm (φ' (Φ w)) = Φ w := φ'.left_inv hwInt.2
  have hcoord : ((ε + u : ℝ) : ℂ) + ((t₂ + h : ℝ) : ℂ) * Complex.I =
      φ' (Φ w) := by
    rw [hφ'Φ, hwre, hwim]
  calc
    regularLevelLocalCollar φ₂ ε (t₂ + h) u
        = φ'.symm (((ε + u : ℝ) : ℂ) + ((t₂ + h : ℝ) : ℂ) * Complex.I) := rfl
    _ = φ'.symm (φ' (Φ w)) := by rw [hcoord]
    _ = Φ w := hleft
    _ = regularLevelLocalCollar φ₁ ε (t₁ + h) u := by
      dsimp [Φ, L, regularLevelLocalCollar]
      rw [hwre, hwim]


/-- A regular-level local collar is continuous in its level and normal parameters wherever
the coordinate point lies in the target of the local coordinate. -/
lemma continuousAt_regularLevelLocalCollar
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (φ : OpenPartialHomeomorph X ℂ) (ε s₀ u₀ : ℝ)
    (h : ((ε + u₀ : ℝ) : ℂ) + (s₀ : ℂ) * Complex.I ∈ φ.target) :
    ContinuousAt (fun p : ℝ × ℝ => regularLevelLocalCollar φ ε p.1 p.2) (s₀, u₀) := by
  have hcoord : ContinuousAt
      (fun p : ℝ × ℝ => ((ε + p.2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I) (s₀, u₀) := by
    fun_prop
  have hsymm : ContinuousAt φ.symm
      (((ε + u₀ : ℝ) : ℂ) + (s₀ : ℂ) * Complex.I) :=
    φ.continuousAt_symm h
  have hcomp : ContinuousAt
      (φ.symm ∘ fun p : ℝ × ℝ => ((ε + p.2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I)
      (s₀, u₀) :=
    ContinuousAt.comp (g := φ.symm)
      (f := fun p : ℝ × ℝ => ((ε + p.2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I) hsymm hcoord
  simpa [regularLevelLocalCollar, Function.comp_def] using hcomp

/-- A regular-level local collar is injective on a coordinate ball: the normal parameter is
recovered from `G - ε` and the level parameter from the imaginary coordinate. -/
lemma regularLevelLocalCollar_injective
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {G : X → ℝ} {ε : ℝ} {q : X} {φ : OpenPartialHomeomorph X ℂ} {δ : ℝ}
    (h : IsRegularLevelLocalCoordinate G ε q φ δ)
    {s₁ u₁ s₂ u₂ : ℝ}
    (h₁ : ((ε + u₁ : ℝ) : ℂ) + (s₁ : ℂ) * Complex.I ∈ Metric.ball (φ q) δ)
    (h₂ : ((ε + u₂ : ℝ) : ℂ) + (s₂ : ℂ) * Complex.I ∈ Metric.ball (φ q) δ)
    (heq : regularLevelLocalCollar φ ε s₁ u₁ = regularLevelLocalCollar φ ε s₂ u₂) :
    s₁ = s₂ ∧ u₁ = u₂ := by
  have c1 := regularLevelLocalCollar_coord h h₁
  have c2 := regularLevelLocalCollar_coord h h₂
  have hu : ε + u₁ = ε + u₂ := by
    rw [← c1.2.1, ← c2.2.1, heq]
  have hcoord : ((ε + u₁ : ℝ) : ℂ) + (s₁ : ℂ) * Complex.I =
      ((ε + u₂ : ℝ) : ℂ) + (s₂ : ℂ) * Complex.I := by
    rw [← c1.2.2, ← c2.2.2, heq]
  have him := congrArg Complex.im hcoord
  simp [Complex.add_im, Complex.mul_im] at him
  exact ⟨by linarith, by linarith⟩

/-- If two local normal collars (with fixed level parameters) agree at one normal value
`s₀`, then they agree at every normal value `s` in the same interval on which both local
collars are defined.  The set of agreement values is clopen in `(-η, η)`: closed by
continuity and Hausdorffness, open by the purely imaginary overlap translation law and
local injectivity of the local collar. -/
lemma regularLevelLocalCollar_slice_eq
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {G : X → ℝ} {ε : ℝ}
    {q₁ q₂ : X} {φ₁ φ₂ : OpenPartialHomeomorph X ℂ} {δ₁ δ₂ : ℝ}
    (h₁ : IsRegularLevelLocalCoordinate G ε q₁ φ₁ δ₁)
    (h₂ : IsRegularLevelLocalCoordinate G ε q₂ φ₂ δ₂)
    {t₁ t₂ η s₀ : ℝ}
    (hball₁ : ∀ s : ℝ, |s| < η →
      ((ε + s : ℝ) : ℂ) + (t₁ : ℂ) * Complex.I ∈ Metric.ball (φ₁ q₁) δ₁)
    (hball₂ : ∀ s : ℝ, |s| < η →
      ((ε + s : ℝ) : ℂ) + (t₂ : ℂ) * Complex.I ∈ Metric.ball (φ₂ q₂) δ₂)
    (hs₀ : |s₀| < η)
    (heq₀ : regularLevelLocalCollar φ₁ ε t₁ s₀ =
      regularLevelLocalCollar φ₂ ε t₂ s₀) :
    ∀ s : ℝ, |s| < η →
      regularLevelLocalCollar φ₁ ε t₁ s = regularLevelLocalCollar φ₂ ε t₂ s := by
  classical
  let F₁ : ℝ → X := fun s => regularLevelLocalCollar φ₁ ε t₁ s
  let F₂ : ℝ → X := fun s => regularLevelLocalCollar φ₂ ε t₂ s
  let I : Set ℝ := Set.Ioo (-η) η
  have hIabs : ∀ s : ℝ, s ∈ I ↔ |s| < η := by
    intro s
    simp [I, abs_lt]
  have hIpre : IsPreconnected I := isPreconnected_Ioo
  have hF₁ca_of : ∀ s : ℝ, |s| < η → ContinuousAt F₁ s := by
    intro s hs
    have htar : ((ε + s : ℝ) : ℂ) + (t₁ : ℂ) * Complex.I ∈ φ₁.target :=
      h₁.2.2.2.1 (hball₁ s hs)
    have hca := continuousAt_regularLevelLocalCollar φ₁ ε t₁ s htar
    have hproj : ContinuousAt (fun u : ℝ => (t₁, u)) s := by fun_prop
    simpa [F₁, Function.comp_def] using hca.comp hproj
  have hF₂ca_of : ∀ s : ℝ, |s| < η → ContinuousAt F₂ s := by
    intro s hs
    have htar : ((ε + s : ℝ) : ℂ) + (t₂ : ℂ) * Complex.I ∈ φ₂.target :=
      h₂.2.2.2.1 (hball₂ s hs)
    have hca := continuousAt_regularLevelLocalCollar φ₂ ε t₂ s htar
    have hproj : ContinuousAt (fun u : ℝ => (t₂, u)) s := by fun_prop
    simpa [F₂, Function.comp_def] using hca.comp hproj
  have hF₁cont : ContinuousOn F₁ I := by
    intro s hs
    exact (hF₁ca_of s ((hIabs s).mp hs)).continuousWithinAt
  have hF₂cont : ContinuousOn F₂ I := by
    intro s hs
    exact (hF₂ca_of s ((hIabs s).mp hs)).continuousWithinAt
  let S : Set ℝ := {s | s ∈ I ∧ F₁ s = F₂ s}
  have hSopen : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro s hs
    rcases hs with ⟨hsI, hsEq⟩
    have hsabs : |s| < η := (hIabs s).mp hsI
    let x : X := F₁ s
    have hx₂ : F₂ s = x := by simpa [x] using hsEq.symm
    have cx₁ := regularLevelLocalCollar_coord h₁ (hball₁ s hsabs)
    have cx₂ := regularLevelLocalCollar_coord h₂ (hball₂ s hsabs)
    have hx₁src : x ∈ φ₁.source := by simpa [x, F₁] using cx₁.1
    have hx₂src : x ∈ φ₂.source := by
      rw [← hx₂]
      simpa [F₂] using cx₂.1
    have hxover : x ∈ φ₁.source ∩ φ₂.source := ⟨hx₁src, hx₂src⟩
    obtain ⟨c, hc⟩ := regularLevel_localCoordinate_translation h₁ h₂ hxover
    have hc_eq : c = t₂ - t₁ := by
      have hφ2eq : φ₂ (F₂ s) = φ₂ (F₁ s) := by rw [← hsEq]
      have key : ((ε + s : ℝ) : ℂ) + (t₂ : ℂ) * Complex.I =
          (((ε + s : ℝ) : ℂ) + (t₁ : ℂ) * Complex.I) + (c : ℂ) * Complex.I := by
        calc
          ((ε + s : ℝ) : ℂ) + (t₂ : ℂ) * Complex.I = φ₂ (F₂ s) := cx₂.2.2.symm
          _ = φ₂ (F₁ s) := hφ2eq
          _ = φ₁ (F₁ s) + (c : ℂ) * Complex.I :=
                hc (F₁ s) (mem_connectedComponentIn hxover)
          _ = (((ε + s : ℝ) : ℂ) + (t₁ : ℂ) * Complex.I) + (c : ℂ) * Complex.I := by
                rw [cx₁.2.2]
      have him := congrArg Complex.im key
      simp [Complex.add_im, Complex.mul_im] at him
      linarith
    have hF₁ca : ContinuousAt F₁ s := hF₁ca_of s hsabs
    have hInterOpen : IsOpen (φ₁.source ∩ φ₂.source) :=
      φ₁.open_source.inter φ₂.open_source
    have hevInter : ∀ᶠ s' in 𝓝 s, F₁ s' ∈ φ₁.source ∩ φ₂.source :=
      hF₁ca.eventually (hInterOpen.mem_nhds (by simpa [x] using hxover))
    have hevI : ∀ᶠ s' in 𝓝 s, s' ∈ I := isOpen_Ioo.mem_nhds hsI
    obtain ⟨W, hWsub, hWopen, hsW⟩ := _root_.mem_nhds_iff.mp (hevInter.and hevI)
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp hWopen s hsW
    refine ⟨Metric.ball s δ, ?_, Metric.isOpen_ball, Metric.mem_ball_self hδpos⟩
    intro s' hs'ball
    have hs'W : s' ∈ W := hδsub hs'ball
    have hs'I : s' ∈ I := (hWsub hs'W).2
    have hs'abs : |s'| < η := (hIabs s').mp hs'I
    have hs'Int : F₁ s' ∈ φ₁.source ∩ φ₂.source := (hWsub hs'W).1
    have hsWIn : ∀ t ∈ Set.Icc (min s s') (max s s'), t ∈ W := by
      intro t ht
      have hballW : t ∈ Metric.ball s δ := by
        have hs'ball' := hs'ball
        rw [Metric.mem_ball, Real.dist_eq] at hs'ball' ⊢
        have hts : |t - s| ≤ |s' - s| := by
          rcases le_total s s' with hle | hle
          · have hmin : min s s' = s := min_eq_left hle
            have hmax : max s s' = s' := max_eq_right hle
            have ht' : s ≤ t ∧ t ≤ s' := by
              constructor
              · have := ht.1; rwa [hmin] at this
              · have := ht.2; rwa [hmax] at this
            rw [abs_of_nonneg (by linarith : 0 ≤ t - s),
              abs_of_nonneg (by linarith : 0 ≤ s' - s)]
            linarith [ht'.2]
          · have hmin : min s s' = s' := min_eq_right hle
            have hmax : max s s' = s := max_eq_left hle
            have ht' : s' ≤ t ∧ t ≤ s := by
              constructor
              · have := ht.1; rwa [hmin] at this
              · have := ht.2; rwa [hmax] at this
            rw [abs_of_nonpos (by linarith : t - s ≤ 0),
              abs_of_nonpos (by linarith : s' - s ≤ 0)]
            linarith [ht'.1]
        linarith
      exact hδsub hballW
    have hsegI : Set.Icc (min s s') (max s s') ⊆ I := by
      intro t ht
      exact (hWsub (hsWIn t ht)).2
    have hsegInter : ∀ t ∈ Set.Icc (min s s') (max s s'),
        F₁ t ∈ φ₁.source ∩ φ₂.source := by
      intro t ht
      exact (hWsub (hsWIn t ht)).1
    have hcontOnIcc : ContinuousOn F₁ (Set.Icc (min s s') (max s s')) :=
      hF₁cont.mono hsegI
    have hImgPre : IsPreconnected (F₁ '' Set.Icc (min s s') (max s s')) :=
      isPreconnected_Icc.image F₁ hcontOnIcc
    have hImgSub : F₁ '' Set.Icc (min s s') (max s s') ⊆
        φ₁.source ∩ φ₂.source := by
      rintro _ ⟨t, ht, rfl⟩
      exact hsegInter t ht
    have hsInIcc : s ∈ Set.Icc (min s s') (max s s') := by
      constructor <;> [exact min_le_left _ _; exact le_max_left _ _]
    have hs'InIcc : s' ∈ Set.Icc (min s s') (max s s') := by
      constructor <;> [exact min_le_right _ _; exact le_max_right _ _]
    have hxImg : x ∈ F₁ '' Set.Icc (min s s') (max s s') := ⟨s, hsInIcc, rfl⟩
    have hImgComp : F₁ '' Set.Icc (min s s') (max s s') ⊆
        connectedComponentIn (φ₁.source ∩ φ₂.source) x :=
      hImgPre.subset_connectedComponentIn hxImg hImgSub
    have hs'Comp : F₁ s' ∈ connectedComponentIn (φ₁.source ∩ φ₂.source) x :=
      hImgComp ⟨s', hs'InIcc, rfl⟩
    have htrans := hc (F₁ s') hs'Comp
    have hs'coord₁ := regularLevelLocalCollar_coord h₁ (hball₁ s' hs'abs)
    have hφ₂val : φ₂ (F₁ s') = ((ε + s' : ℝ) : ℂ) + (t₂ : ℂ) * Complex.I := by
      have hcast : (t₁ : ℂ) + (c : ℂ) = (t₂ : ℂ) := by
        rw [hc_eq]
        push_cast
        ring
      calc
        φ₂ (F₁ s') = φ₁ (F₁ s') + (c : ℂ) * Complex.I := htrans
        _ = (((ε + s' : ℝ) : ℂ) + (t₁ : ℂ) * Complex.I) + (c : ℂ) * Complex.I := by
              rw [hs'coord₁.2.2]
        _ = ((ε + s' : ℝ) : ℂ) + (((t₁ : ℂ) + (c : ℂ)) * Complex.I) := by ring
        _ = ((ε + s' : ℝ) : ℂ) + (t₂ : ℂ) * Complex.I := by rw [hcast]
    have hleft : φ₂.symm (φ₂ (F₁ s')) = F₁ s' := φ₂.left_inv hs'Int.2
    have hEq : F₁ s' = F₂ s' := by
      rw [← hleft, hφ₂val]
      rfl
    exact ⟨hs'I, hEq⟩
  have hSclosedRel : IsOpen (I \ S) := by
    rw [isOpen_iff_forall_mem_open]
    intro s hs
    rcases hs with ⟨hsI, hsNotS⟩
    have hsabs : |s| < η := (hIabs s).mp hsI
    have hne : F₁ s ≠ F₂ s := by
      intro heq
      exact hsNotS ⟨hsI, heq⟩
    obtain ⟨U, V, hUopen, hVopen, hFU, hFV, hdisj⟩ := t2_separation hne
    have hF₁ca : ContinuousAt F₁ s := hF₁ca_of s hsabs
    have hF₂ca : ContinuousAt F₂ s := hF₂ca_of s hsabs
    have hevU : ∀ᶠ s' in 𝓝 s, F₁ s' ∈ U := hF₁ca.eventually (hUopen.mem_nhds hFU)
    have hevV : ∀ᶠ s' in 𝓝 s, F₂ s' ∈ V := hF₂ca.eventually (hVopen.mem_nhds hFV)
    have hevI : ∀ᶠ s' in 𝓝 s, s' ∈ I := isOpen_Ioo.mem_nhds hsI
    obtain ⟨W, hWsub, hWopen, hsW⟩ := _root_.mem_nhds_iff.mp (hevU.and (hevV.and hevI))
    refine ⟨W, ?_, hWopen, hsW⟩
    intro s' hs'W
    rcases hWsub hs'W with ⟨hs'U, hs'V, hs'I⟩
    refine ⟨hs'I, ?_⟩
    intro hs'S
    have hs'eq : F₁ s' = F₂ s' := hs'S.2
    exact (Set.disjoint_left.mp hdisj) hs'U (hs'eq ▸ hs'V)
  have hdisj : Disjoint S (I \ S) := by
    rw [Set.disjoint_left]
    intro s hsS hsV
    exact hsV.2 hsS
  have hsub : I ⊆ S ∪ (I \ S) := by
    intro s hsI
    by_cases h : F₁ s = F₂ s
    · exact Or.inl ⟨hsI, h⟩
    · refine Or.inr ⟨hsI, ?_⟩
      intro hsS
      exact h hsS.2
  have hne : (I ∩ S).Nonempty := by
    refine ⟨s₀, ?_⟩
    refine ⟨(hIabs s₀).mpr hs₀, ?_⟩
    exact ⟨(hIabs s₀).mpr hs₀, by simpa [F₁, F₂] using heq₀⟩
  have hIsubS : I ⊆ S :=
    hIpre.subset_left_of_subset_union hSopen hSclosedRel hdisj hsub hne
  intro s hs
  exact (hIsubS ((hIabs s).mpr hs)).2

/-- A uniform normal radius for a half-box cover and a chosen state: one quarter of the
smallest box radius. -/
noncomputable def halfArcCollarEta
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C) : ℝ :=
  (C.centers.image (fun q => C.δ q / 4)).min'
    ⟨C.δ s0.center / 4,
      Finset.mem_image.mpr ⟨s0.center, s0.center_mem, rfl⟩⟩

lemma halfArcCollarEta_pos
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C) :
    0 < halfArcCollarEta C s0 := by
  let H : (C.centers.image (fun q => C.δ q / 4)).Nonempty :=
    ⟨C.δ s0.center / 4,
      Finset.mem_image.mpr ⟨s0.center, s0.center_mem, rfl⟩⟩
  have hmem := Finset.min'_mem (C.centers.image (fun q => C.δ q / 4)) H
  rcases Finset.mem_image.mp hmem with ⟨q, hq, hqeq⟩
  have hδ : 0 < C.δ q / 4 := by
    have := (C.isCoord q hq).1.1
    linarith
  rw [halfArcCollarEta]
  linarith [hqeq.symm]

lemma halfArcCollarEta_le
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    {q : X} (hq : q ∈ C.centers) :
    halfArcCollarEta C s0 ≤ C.δ q / 4 := by
  rw [halfArcCollarEta]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)

/-- A point in the half interval of a box with normal parameter below the uniform collar
radius lies in the coordinate ball of that box. -/
lemma collar_coord_mem_ball
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    {q : X} (hq : q ∈ C.centers) {t s : ℝ}
    (ht : |t - (C.φ q q).im| < C.δ q / 2)
    (hs : |s| < halfArcCollarEta C s0) :
    ((ε + s : ℝ) : ℂ) + (t : ℂ) * Complex.I ∈ Metric.ball (C.φ q q) (C.δ q) := by
  have hloc := (C.isCoord q hq).1
  have hδ : 0 < C.δ q := hloc.1
  have hc : C.φ q q = (ε : ℂ) + ((C.φ q q).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hloc.2.2.1]
  have hdiff : (((ε + s : ℝ) : ℂ) + (t : ℂ) * Complex.I) - C.φ q q =
      (s : ℂ) + ((t - (C.φ q q).im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hloc.2.2.1]
    · simp
  have hnorm : ‖(((ε + s : ℝ) : ℂ) + (t : ℂ) * Complex.I) - C.φ q q‖ ≤
      |s| + |t - (C.φ q q).im| := by
    rw [hdiff]
    calc ‖(s : ℂ) + ((t - (C.φ q q).im : ℝ) : ℂ) * Complex.I‖
        ≤ ‖(s : ℂ)‖ + ‖((t - (C.φ q q).im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |s| + |t - (C.φ q q).im| := by
            have h1 : ‖(s : ℂ)‖ = |s| := Complex.norm_real s
            have h2 : ‖((t - (C.φ q q).im : ℝ) : ℂ) * Complex.I‖ =
                |t - (C.φ q q).im| := by
              calc
                ‖((t - (C.φ q q).im : ℝ) : ℂ) * Complex.I‖
                    = ‖((t - (C.φ q q).im : ℝ) : ℂ)‖ * ‖Complex.I‖ := norm_mul _ _
                _ = |t - (C.φ q q).im| := by
                      rw [Complex.norm_I, mul_one]
                      first | exact Real.norm_eq_abs _ | exact Complex.norm_real _
            rw [h1, h2]
  have hle : halfArcCollarEta C s0 ≤ C.δ q / 4 := halfArcCollarEta_le C s0 hq
  have hs' : |s| < C.δ q / 4 := lt_of_lt_of_le hs hle
  have hsum : |s| + |t - (C.φ q q).im| < C.δ q := by linarith
  rw [Metric.mem_ball, Complex.dist_eq]
  exact lt_of_le_of_lt hnorm hsum

/-- A half-box representation of a point of the regular level set: one of the finitely many
half-arc boxes together with a parameter in its half interval. -/
structure HalfArcRep
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (x : X) where
  center : X
  center_mem : center ∈ C.centers
  param : ℝ
  param_mem : param ∈ regularLevelInterval (C.φ center center) (C.δ center / 2)
  point_eq : regularLevelArc (C.φ center) ε param = x

/-- A chosen half-box representation of every point of the regular level set. -/
noncomputable def halfArcRep
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (x : X)
    (hx : x ∈ {y : X | y ∈ U ∧ G y = ε}) : HalfArcRep C x :=
  Classical.choice (by
    rcases C.cover x hx with ⟨q, hq, t, ht, hxt⟩
    exact ⟨{ center := q, center_mem := hq, param := t, param_mem := ht, point_eq := hxt.symm }⟩)

/-- The global normal collar function around a level circle: at a circle point choose a
half-arc box representation and use its local normal collar. -/
noncomputable def halfArcCollarFun
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (z : AddCircle Pmin) (s : ℝ) : X :=
  let r := halfArcRep C (Γ z) (hΓmem z)
  regularLevelLocalCollar (C.φ r.center) ε r.param s

/-- Independence of the chosen half-box representation of a circle point. -/
lemma halfArcCollarFun_eq_of_rep
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (z : AddCircle Pmin) {q : X} (hq : q ∈ C.centers) {t : ℝ}
    (ht : |t - (C.φ q q).im| < C.δ q / 2)
    (harc : regularLevelArc (C.φ q) ε t = Γ z)
    {s : ℝ} (hs : |s| < halfArcCollarEta C s0) :
    halfArcCollarFun C Pmin Γ hΓmem z s =
      regularLevelLocalCollar (C.φ q) ε t s := by
  classical
  let r : HalfArcRep C (Γ z) := halfArcRep C (Γ z) (hΓmem z)
  have hrparam : |r.param - (C.φ r.center r.center).im| < C.δ r.center / 2 := by
    simpa [regularLevelInterval] using r.param_mem
  have hrepball : ∀ s' : ℝ, |s'| < halfArcCollarEta C s0 →
      ((ε + s' : ℝ) : ℂ) + (r.param : ℂ) * Complex.I ∈
        Metric.ball (C.φ r.center r.center) (C.δ r.center) :=
    fun s' hs' => collar_coord_mem_ball C s0 r.center_mem hrparam hs'
  have hqball : ∀ s' : ℝ, |s'| < halfArcCollarEta C s0 →
      ((ε + s' : ℝ) : ℂ) + (t : ℂ) * Complex.I ∈ Metric.ball (C.φ q q) (C.δ q) :=
    fun s' hs' => collar_coord_mem_ball C s0 hq ht hs'
  have hzero : |(0 : ℝ)| < halfArcCollarEta C s0 := by
    simpa using halfArcCollarEta_pos C s0
  have heq0 : regularLevelLocalCollar (C.φ r.center) ε r.param 0 =
      regularLevelLocalCollar (C.φ q) ε t 0 := by
    rw [regularLevelLocalCollar_zero, regularLevelLocalCollar_zero, r.point_eq, harc]
  have hslice := regularLevelLocalCollar_slice_eq
    (C.isCoord r.center r.center_mem).1 (C.isCoord q hq).1
    hrepball hqball (s₀ := 0) hzero heq0
  have hres := hslice s hs
  simpa [halfArcCollarFun, r] using hres

lemma halfArcCollarFun_zero
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (z : AddCircle Pmin) :
    halfArcCollarFun C Pmin Γ hΓmem z 0 = Γ z := by
  classical
  let r : HalfArcRep C (Γ z) := halfArcRep C (Γ z) (hΓmem z)
  change regularLevelLocalCollar (C.φ r.center) ε r.param 0 = Γ z
  rw [regularLevelLocalCollar_zero]
  exact r.point_eq

lemma halfArcCollarFun_G
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (z : AddCircle Pmin) {s : ℝ} (hs : |s| < halfArcCollarEta C s0) :
    G (halfArcCollarFun C Pmin Γ hΓmem z s) = ε + s := by
  classical
  let r : HalfArcRep C (Γ z) := halfArcRep C (Γ z) (hΓmem z)
  have hrparam : |r.param - (C.φ r.center r.center).im| < C.δ r.center / 2 := by
    simpa [regularLevelInterval] using r.param_mem
  have hball := collar_coord_mem_ball C s0 r.center_mem hrparam hs
  have hcoord := regularLevelLocalCollar_coord (C.isCoord r.center r.center_mem).1 hball
  simpa [halfArcCollarFun, r] using hcoord.2.1

/-- The global normal collar map on the circle times the uniform normal interval. -/
noncomputable def halfArcCollarMap
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε}) :
    AddCircle Pmin × Set.Ioo (-(halfArcCollarEta C s0)) (halfArcCollarEta C s0) → X :=
  fun p => halfArcCollarFun C Pmin Γ hΓmem p.1 p.2.1

/-- The global normal collar map is continuous. -/
theorem continuous_halfArcCollarMap
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (hΓcont : Continuous Γ) :
    Continuous (halfArcCollarMap C s0 Pmin Γ hΓmem) := by
  classical
  let η : ℝ := halfArcCollarEta C s0
  have hηpos : 0 < η := halfArcCollarEta_pos C s0
  rw [continuous_iff_continuousAt]
  rintro ⟨z, s⟩
  let r : HalfArcRep C (Γ z) := halfArcRep C (Γ z) (hΓmem z)
  let q : X := r.center
  let t : ℝ := r.param
  have hq : q ∈ C.centers := r.center_mem
  have hloc : IsRegularLevelLocalCoordinate G ε q (C.φ q) (C.δ q) :=
    (C.isCoord q hq).1
  have ht : |t - (C.φ q q).im| < C.δ q / 2 := by
    simpa [regularLevelInterval, t, q] using r.param_mem
  have hδ : 0 < C.δ q := hloc.1
  have htfull : |t - (C.φ q q).im| < C.δ q :=
    lt_trans ht (half_lt_self hδ)
  have harc : regularLevelArc (C.φ q) ε t = Γ z := by
    simpa [t, q, r] using r.point_eq
  have hxsrc : Γ z ∈ (C.φ q).source := by
    rw [← harc]
    exact regularLevelArc_mem_source hloc (by simpa [regularLevelInterval] using htfull)
  let N : Set (AddCircle Pmin) := Γ ⁻¹'
    {x : X | x ∈ (C.φ q).source ∧
      |(C.φ q x).im - (C.φ q q).im| < C.δ q / 2}
  have hNopen : IsOpen N := by
    have hsetOpen : IsOpen {x : X | x ∈ (C.φ q).source ∧
        |(C.φ q x).im - (C.φ q q).im| < C.δ q / 2} := by
      have himopen : IsOpen {w : ℂ | |w.im - (C.φ q q).im| < C.δ q / 2} := by
        have hc : Continuous (fun w : ℂ => |w.im - (C.φ q q).im|) := by fun_prop
        exact isOpen_lt hc continuous_const
      exact (C.φ q).continuousOn_toFun.isOpen_inter_preimage
        (C.φ q).open_source himopen
    exact hsetOpen.preimage hΓcont
  have hzN : z ∈ N := by
    refine ⟨hxsrc, ?_⟩
    rw [← harc]
    have hcoord := regularLevelArc_coord hloc (by simpa [regularLevelInterval] using htfull)
    rw [hcoord]
    simpa using ht
  let ψ : AddCircle Pmin → ℝ := fun z' => (C.φ q (Γ z')).im
  have hψz : ψ z = t := by
    dsimp [ψ]
    rw [← harc]
    have hcoord := regularLevelArc_coord hloc (by simpa [regularLevelInterval] using htfull)
    rw [hcoord]
    simp [t]
  have hΓca : ContinuousAt (fun z' : AddCircle Pmin => Γ z') z := hΓcont.continuousAt
  have hφca : ContinuousAt (fun x : X => (C.φ q x).im) (Γ z) := by
    have h1 : ContinuousAt (fun x : X => C.φ q x) (Γ z) :=
      (C.φ q).continuousOn_toFun.continuousAt ((C.φ q).open_source.mem_nhds hxsrc)
    exact Complex.continuous_im.continuousAt.comp h1
  have hψca : ContinuousAt ψ z := hφca.comp hΓca
  let proj1 : AddCircle Pmin × Set.Ioo (-η) η → AddCircle Pmin := fun p' => p'.1
  let proj2 : AddCircle Pmin × Set.Ioo (-η) η → ℝ := fun p' => p'.2.1
  have hproj1 : ContinuousAt proj1 (z, s) := continuous_fst.continuousAt
  have hproj2 : ContinuousAt proj2 (z, s) := by
    have hval : Continuous (fun t : Set.Ioo (-η) η => (t : ℝ)) := continuous_subtype_val
    exact (Continuous.continuousAt (hval.comp continuous_snd))
  have hmapca : ContinuousAt
      (fun p' : AddCircle Pmin × Set.Ioo (-η) η => (ψ p'.1, p'.2.1)) (z, s) := by
    apply ContinuousAt.prodMk
    · exact ContinuousAt.comp (g := ψ) (f := proj1) hψca hproj1
    · exact hproj2
  have hsabs : |s.1| < η := abs_lt.mpr s.2
  have htarget : ((ε + s.1 : ℝ) : ℂ) + (ψ z : ℂ) * Complex.I ∈ (C.φ q).target := by
    rw [hψz]
    exact hloc.2.2.2.1 (collar_coord_mem_ball C s0 hq ht hsabs)
  have hloc_ca : ContinuousAt
      (fun u : ℝ × ℝ => regularLevelLocalCollar (C.φ q) ε u.1 u.2) (ψ z, s.1) :=
    continuousAt_regularLevelLocalCollar (C.φ q) ε (ψ z) s.1 htarget
  have hLca : ContinuousAt
      (fun p' : AddCircle Pmin × Set.Ioo (-η) η =>
        regularLevelLocalCollar (C.φ q) ε (ψ p'.1) p'.2.1) (z, s) := by
    have hcomp := ContinuousAt.comp
      (g := fun u : ℝ × ℝ => regularLevelLocalCollar (C.φ q) ε u.1 u.2)
      (f := fun p' : AddCircle Pmin × Set.Ioo (-η) η => (ψ p'.1, p'.2.1))
      hloc_ca hmapca
    simpa [Function.comp_def] using hcomp
  have hEq : (fun p' : AddCircle Pmin × Set.Ioo (-η) η =>
      regularLevelLocalCollar (C.φ q) ε (ψ p'.1) p'.2.1)
      =ᶠ[𝓝 (z, s)] halfArcCollarMap C s0 Pmin Γ hΓmem := by
    have hpreOpen : IsOpen {p' : AddCircle Pmin × Set.Ioo (-η) η | p'.1 ∈ N} :=
      hNopen.preimage continuous_fst
    have hpreMem : (z, s) ∈ {p' : AddCircle Pmin × Set.Ioo (-η) η | p'.1 ∈ N} := hzN
    filter_upwards [hpreOpen.mem_nhds hpreMem] with p' hp'N
    have hsrc' : Γ p'.1 ∈ (C.φ q).source := hp'N.1
    have ht'half : |(C.φ q (Γ p'.1)).im - (C.φ q q).im| < C.δ q / 2 := hp'N.2
    have harc' : regularLevelArc (C.φ q) ε ((C.φ q (Γ p'.1)).im) = Γ p'.1 :=
      regularLevelArc_eq_of_mem_source hloc hsrc' (hΓmem p'.1).2
    have hs' : |p'.2.1| < η := abs_lt.mpr p'.2.2
    have hrep := halfArcCollarFun_eq_of_rep C s0 Pmin Γ hΓmem p'.1 hq
      ht'half harc' hs'
    simpa [ψ, halfArcCollarMap] using hrep.symm
  exact hLca.congr hEq

/-- The global normal collar map is injective.  The normal parameter is recovered from
`G - ε`; the slice lemma then recovers equality of the circle points, and the circle
parametrization is injective. -/
theorem halfArcCollarMap_injective
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (hΓinj : Function.Injective Γ) :
    Function.Injective (halfArcCollarMap C s0 Pmin Γ hΓmem) := by
  classical
  let η : ℝ := halfArcCollarEta C s0
  have hηpos : 0 < η := halfArcCollarEta_pos C s0
  intro x y hxy
  have hxabs : |x.2.1| < η := abs_lt.mpr x.2.2
  have hyabs : |y.2.1| < η := abs_lt.mpr y.2.2
  have hGx : G (halfArcCollarMap C s0 Pmin Γ hΓmem x) = ε + x.2.1 := by
    simpa [halfArcCollarMap] using
      halfArcCollarFun_G C s0 Pmin Γ hΓmem x.1 hxabs
  have hGy : G (halfArcCollarMap C s0 Pmin Γ hΓmem y) = ε + y.2.1 := by
    simpa [halfArcCollarMap] using
      halfArcCollarFun_G C s0 Pmin Γ hΓmem y.1 hyabs
  have hG := congrArg G hxy
  have hs_eq : x.2.1 = y.2.1 := by linarith
  let r1 : HalfArcRep C (Γ x.1) := halfArcRep C (Γ x.1) (hΓmem x.1)
  let r2 : HalfArcRep C (Γ y.1) := halfArcRep C (Γ y.1) (hΓmem y.1)
  have hr1 : |r1.param - (C.φ r1.center r1.center).im| < C.δ r1.center / 2 := by
    simpa [regularLevelInterval] using r1.param_mem
  have hr2 : |r2.param - (C.φ r2.center r2.center).im| < C.δ r2.center / 2 := by
    simpa [regularLevelInterval] using r2.param_mem
  have hball1 : ∀ s : ℝ, |s| < η →
      ((ε + s : ℝ) : ℂ) + (r1.param : ℂ) * Complex.I ∈
        Metric.ball (C.φ r1.center r1.center) (C.δ r1.center) :=
    fun s hs => collar_coord_mem_ball C s0 r1.center_mem hr1 hs
  have hball2 : ∀ s : ℝ, |s| < η →
      ((ε + s : ℝ) : ℂ) + (r2.param : ℂ) * Complex.I ∈
        Metric.ball (C.φ r2.center r2.center) (C.δ r2.center) :=
    fun s hs => collar_coord_mem_ball C s0 r2.center_mem hr2 hs
  let s : ℝ := x.2.1
  have hsabs : |s| < η := hxabs
  have heq_s : regularLevelLocalCollar (C.φ r1.center) ε r1.param s =
      regularLevelLocalCollar (C.φ r2.center) ε r2.param s := by
    have hxy' := hxy
    change halfArcCollarFun C Pmin Γ hΓmem x.1 x.2.1 =
      halfArcCollarFun C Pmin Γ hΓmem y.1 y.2.1 at hxy'
    have hx' : halfArcCollarFun C Pmin Γ hΓmem x.1 x.2.1 =
        regularLevelLocalCollar (C.φ r1.center) ε r1.param s := by
      simp [halfArcCollarFun, r1, s]
    have hy' : halfArcCollarFun C Pmin Γ hΓmem y.1 y.2.1 =
        regularLevelLocalCollar (C.φ r2.center) ε r2.param s := by
      simp [halfArcCollarFun, r2, s, hs_eq]
    rw [← hx', ← hy']
    exact hxy'
  have hslice := regularLevelLocalCollar_slice_eq
    (C.isCoord r1.center r1.center_mem).1 (C.isCoord r2.center r2.center_mem).1
    hball1 hball2 (s₀ := s) hsabs heq_s
  have hzero_lt : |(0 : ℝ)| < η := by simpa using hηpos
  have hzero_eq := hslice 0 hzero_lt
  have harc_eq : regularLevelArc (C.φ r1.center) ε r1.param =
      regularLevelArc (C.φ r2.center) ε r2.param := by
    simpa only [regularLevelLocalCollar_zero] using hzero_eq
  have hΓeq : Γ x.1 = Γ y.1 := by
    calc
      Γ x.1 = regularLevelArc (C.φ r1.center) ε r1.param := r1.point_eq.symm
      _ = regularLevelArc (C.φ r2.center) ε r2.param := harc_eq
      _ = Γ y.1 := r2.point_eq
  have hz : x.1 = y.1 := hΓinj hΓeq
  have hsub : x.2 = y.2 := Subtype.ext hs_eq
  exact Prod.ext hz hsub

/-- The zero slice of the global collar map is the circle parametrization. -/
lemma halfArcCollarMap_zero
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (hηpos : 0 < halfArcCollarEta C s0) (z : AddCircle Pmin) :
    halfArcCollarMap C s0 Pmin Γ hΓmem
        (z, ⟨0, abs_lt.mp (by simpa using hηpos)⟩) = Γ z := by
  simpa [halfArcCollarMap] using halfArcCollarFun_zero C Pmin Γ hΓmem z

/-- The global collar as a function of a real circle parameter. -/
noncomputable def halfArcCollarReal
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (t s : ℝ) : X :=
  halfArcCollarFun C Pmin Γ hΓmem (t : AddCircle Pmin) s

/-- The real-parameter collar is periodic with the circle period. -/
lemma halfArcCollarReal_add_period
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)] (t s : ℝ) :
    halfArcCollarReal C Pmin Γ hΓmem (t + Pmin) s =
      halfArcCollarReal C Pmin Γ hΓmem t s := by
  simp [halfArcCollarReal]

/-- The real-parameter collar is the descent of the collar map on the circle. -/
lemma halfArcCollarReal_eq_map
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (t : ℝ) {s : ℝ} (hs : |s| < halfArcCollarEta C s0) :
    halfArcCollarReal C Pmin Γ hΓmem t s =
      halfArcCollarMap C s0 Pmin Γ hΓmem
        ((t : AddCircle Pmin), ⟨s, abs_lt.mp hs⟩) := rfl

lemma halfArcCollarReal_zero
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (t : ℝ) :
    halfArcCollarReal C Pmin Γ hΓmem t 0 = Γ (t : AddCircle Pmin) := by
  simp [halfArcCollarReal, halfArcCollarFun_zero]

/-- Existence of the global normal collar around an embedded level circle, with the
uniform normal radius `halfArcCollarEta C s0`. -/
theorem exists_global_normal_collar
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ) :
    ∃ (η : ℝ) (Φ : AddCircle Pmin × Set.Ioo (-η) η → X),
      0 < η ∧ Continuous Φ ∧ Function.Injective Φ ∧
      (∀ (z : AddCircle Pmin) (h0 : |(0 : ℝ)| < η),
        Φ (z, ⟨0, abs_lt.mp h0⟩) = Γ z) ∧
      (∀ p : AddCircle Pmin × Set.Ioo (-η) η, G (Φ p) = ε + p.2.1) := by
  refine ⟨halfArcCollarEta C s0, halfArcCollarMap C s0 Pmin Γ hΓmem, ?_⟩
  refine ⟨halfArcCollarEta_pos C s0,
    continuous_halfArcCollarMap C s0 Pmin Γ hΓmem hΓcont,
    halfArcCollarMap_injective C s0 Pmin Γ hΓmem hΓinj, ?_, ?_⟩
  · intro z h0
    exact halfArcCollarMap_zero C s0 Pmin Γ hΓmem (halfArcCollarEta_pos C s0) z
  · intro p
    have hpabs : |p.2.1| < halfArcCollarEta C s0 := abs_lt.mpr p.2.2
    simpa [halfArcCollarMap] using
      halfArcCollarFun_G C s0 Pmin Γ hΓmem p.1 hpabs

/-- On an open parameter rectangle whose collar coordinates stay in the target, the local
normal collar has open image, explicitly described by the coordinate and `G` inequalities. -/
lemma regularLevelLocalCollar_image_eq
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {G : X → ℝ} {ε : ℝ} {q : X} {φ : OpenPartialHomeomorph X ℂ} {δ : ℝ}
    (h : IsRegularLevelLocalCoordinate G ε q φ δ)
    {It Is : Set ℝ}
    (htarget : ∀ t ∈ It, ∀ s ∈ Is,
      ((ε + s : ℝ) : ℂ) + (t : ℂ) * Complex.I ∈ φ.target) :
    (fun p : ℝ × ℝ => regularLevelLocalCollar φ ε p.1 p.2) '' (It ×ˢ Is) =
      {x : X | x ∈ φ.source ∧ (φ x).im ∈ It ∧ G x - ε ∈ Is} := by
  ext x
  constructor
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    have hcoord := htarget t ht s hs
    have hxsrc : regularLevelLocalCollar φ ε t s ∈ φ.source :=
      φ.map_target (by simpa [regularLevelLocalCollar] using hcoord)
    have hφx : φ (regularLevelLocalCollar φ ε t s) =
        ((ε + s : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      simpa [regularLevelLocalCollar] using φ.right_inv (by simpa [regularLevelLocalCollar] using hcoord)
    refine ⟨hxsrc, ?_, ?_⟩
    · rw [hφx]
      simpa using ht
    · rw [h.2.2.2.2.1 _ hxsrc, hφx]
      simpa using hs
  · rintro ⟨hxsrc, htim, hs⟩
    refine ⟨((φ x).im, G x - ε), ⟨htim, hs⟩, ?_⟩
    have hre : (φ x).re = G x := (h.2.2.2.2.1 x hxsrc).symm
    have hcoord : ((ε + (G x - ε) : ℝ) : ℂ) + ((φ x).im : ℂ) * Complex.I = φ x := by
      apply Complex.ext
      · simp [hre]
      · simp
    show regularLevelLocalCollar φ ε ((φ x).im) (G x - ε) = x
    rw [regularLevelLocalCollar, hcoord]
    exact φ.left_inv hxsrc

/-- On an open rectangle contained in the coordinate target, the local normal collar image
is open. -/
lemma regularLevelLocalCollar_image_open
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {G : X → ℝ} {ε : ℝ} {q : X} {φ : OpenPartialHomeomorph X ℂ} {δ : ℝ}
    (h : IsRegularLevelLocalCoordinate G ε q φ δ)
    {It Is : Set ℝ} (hIt : IsOpen It) (hIs : IsOpen Is)
    (htarget : ∀ t ∈ It, ∀ s ∈ Is,
      ((ε + s : ℝ) : ℂ) + (t : ℂ) * Complex.I ∈ φ.target) :
    IsOpen ((fun p : ℝ × ℝ => regularLevelLocalCollar φ ε p.1 p.2) '' (It ×ˢ Is)) := by
  rw [regularLevelLocalCollar_image_eq h htarget]
  have hcont : ContinuousOn (fun x : X => φ x) φ.source := φ.continuousOn_toFun
  have hset1 : IsOpen {x : X | x ∈ φ.source ∧ (φ x).im ∈ It} := by
    have hpre : IsOpen {w : ℂ | w.im ∈ It} :=
      Complex.continuous_im.isOpen_preimage It hIt
    exact hcont.isOpen_inter_preimage φ.open_source hpre
  have hset2 : IsOpen {x : X | x ∈ φ.source ∧ G x - ε ∈ Is} := by
    have hpre : IsOpen {w : ℂ | w.re - ε ∈ Is} := by
      have hc : Continuous (fun w : ℂ => w.re - ε) := by fun_prop
      exact hc.isOpen_preimage Is hIs
    have heq : {x : X | x ∈ φ.source ∧ G x - ε ∈ Is} =
        {x : X | x ∈ φ.source ∧ (φ x).re - ε ∈ Is} := by
      ext x
      constructor
      · rintro ⟨hx, hG⟩
        exact ⟨hx, by rw [← h.2.2.2.2.1 x hx]; exact hG⟩
      · rintro ⟨hx, hφ⟩
        exact ⟨hx, by rw [h.2.2.2.2.1 x hx]; exact hφ⟩
    rw [heq]
    exact hcont.isOpen_inter_preimage φ.open_source hpre
  have hSopen : IsOpen
      {x : X | x ∈ φ.source ∧ (φ x).im ∈ It ∧ G x - ε ∈ Is} := by
    have hEq : {x : X | x ∈ φ.source ∧ (φ x).im ∈ It ∧ G x - ε ∈ Is} =
        {x : X | x ∈ φ.source ∧ (φ x).im ∈ It} ∩
          {x : X | x ∈ φ.source ∧ G x - ε ∈ Is} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      tauto
    rw [hEq]
    exact hset1.inter hset2
  exact hSopen

/-- The global normal collar map is an open map, hence an open embedding since it is
continuous and injective.  The proof uses the local collar image description and the fact
that the circle parametrization is an embedding of a compact circle into a Hausdorff
space. -/
theorem halfArcCollarMap_isOpenMap
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ) :
    IsOpenMap (halfArcCollarMap C s0 Pmin Γ hΓmem) := by
  classical
  let η : ℝ := halfArcCollarEta C s0
  have hηpos : 0 < η := halfArcCollarEta_pos C s0
  have hΓclosed : Topology.IsClosedEmbedding Γ := hΓcont.isClosedEmbedding hΓinj
  have hΓind : Topology.IsInducing Γ := hΓclosed.isEmbedding.isInducing
  intro O hO
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨p, hpO, rfl⟩
  rcases p with ⟨z, s⟩
  let r : HalfArcRep C (Γ z) := halfArcRep C (Γ z) (hΓmem z)
  let q : X := r.center
  let t : ℝ := r.param
  have hq : q ∈ C.centers := r.center_mem
  have hloc := (C.isCoord q hq).1
  have hδ : 0 < C.δ q := hloc.1
  have ht : |t - (C.φ q q).im| < C.δ q / 2 := by
    simpa [regularLevelInterval, t, q] using r.param_mem
  have htfull : |t - (C.φ q q).im| < C.δ q := lt_trans ht (half_lt_self hδ)
  have harc : regularLevelArc (C.φ q) ε t = Γ z := by
    simpa [t, q, r] using r.point_eq
  have hsabs : |s.1| < η := abs_lt.mpr s.2
  obtain ⟨Uz, Vs, hUzopen, hVsopen, hzU, hsV, hUVO⟩ :=
    isOpen_prod_iff.mp hO z s hpO
  obtain ⟨ρs, hρspos, hρsball⟩ := Metric.isOpen_iff.mp hVsopen s hsV
  have hmargin : 0 < C.δ q / 2 - |t - (C.φ q q).im| := by linarith
  have harc_cont : ContinuousAt (regularLevelArc (C.φ q) ε) t :=
    (regularLevelArc_continuousOn hloc).continuousAt
      ((isOpen_regularLevelInterval _ _).mem_nhds
        (by simpa [regularLevelInterval] using htfull))
  obtain ⟨Oy, hOyopen, hyOy, hOySub⟩ := hΓopen (Γ z) ⟨z, rfl⟩
  have hyOy' : regularLevelArc (C.φ q) ε t ∈ Oy := by
    rw [harc]
    exact hyOy
  obtain ⟨εOy, hεOypos, hεOyball⟩ := Metric.eventually_nhds_iff.mp
    (harc_cont.eventually (hOyopen.mem_nhds hyOy'))
  obtain ⟨W, hWopen, hWimg⟩ := hΓind.image_eq_isOpen_inter_range hUzopen
  have hyW : regularLevelArc (C.φ q) ε t ∈ W := by
    have hmem : Γ z ∈ Γ '' Uz := ⟨z, hzU, rfl⟩
    rw [hWimg] at hmem
    rw [harc]
    exact hmem.1
  obtain ⟨εW, hεWpos, hεWball⟩ := Metric.eventually_nhds_iff.mp
    (harc_cont.eventually (hWopen.mem_nhds hyW))
  let ρt : ℝ := min ((C.δ q / 2 - |t - (C.φ q q).im|) / 2)
    (min εOy εW) / 2
  have hρtpos : 0 < ρt := by
    dsimp [ρt]
    exact half_pos (lt_min (half_pos hmargin) (lt_min hεOypos hεWpos))
  have hρt_margin : ρt ≤ (C.δ q / 2 - |t - (C.φ q q).im|) / 2 := by
    have h1 : ρt ≤ min ((C.δ q / 2 - |t - (C.φ q q).im|) / 2) (min εOy εW) := by
      dsimp [ρt]
      exact le_of_lt (half_lt_self (lt_min (half_pos hmargin) (lt_min hεOypos hεWpos)))
    exact le_trans h1 (min_le_left _ _)
  have hρt_Oy : ρt ≤ εOy := by
    have h1 : ρt ≤ min ((C.δ q / 2 - |t - (C.φ q q).im|) / 2) (min εOy εW) := by
      dsimp [ρt]
      exact le_of_lt (half_lt_self (lt_min (half_pos hmargin) (lt_min hεOypos hεWpos)))
    exact le_trans (le_trans h1 (min_le_right _ _)) (min_le_left _ _)
  have hρt_W : ρt ≤ εW := by
    have h1 : ρt ≤ min ((C.δ q / 2 - |t - (C.φ q q).im|) / 2) (min εOy εW) := by
      dsimp [ρt]
      exact le_of_lt (half_lt_self (lt_min (half_pos hmargin) (lt_min hεOypos hεWpos)))
    exact le_trans (le_trans h1 (min_le_right _ _)) (min_le_right _ _)
  let It : Set ℝ := Set.Ioo (t - ρt) (t + ρt)
  let Js : Set ℝ := Set.Ioo (s.1 - ρs) (s.1 + ρs) ∩ Set.Ioo (-η) η
  have hItopen : IsOpen It := isOpen_Ioo
  have hJsopen : IsOpen Js := isOpen_Ioo.inter isOpen_Ioo
  have hIt_half : ∀ t' ∈ It, |t' - (C.φ q q).im| < C.δ q / 2 := by
    intro t' ht'
    have hclose : |t' - t| < ρt := by
      rw [abs_lt]
      constructor <;> linarith [ht'.1, ht'.2]
    have htri : |t' - (C.φ q q).im| ≤ |t' - t| + |t - (C.φ q q).im| := by
      have h1 : t' - (C.φ q q).im = (t' - t) + (t - (C.φ q q).im) := by ring
      rw [h1]
      exact abs_add_le _ _
    have hm := hρt_margin
    have hm' : ρt < C.δ q / 2 - |t - (C.φ q q).im| := by linarith
    linarith
  have hIt_Oy : ∀ t' ∈ It, regularLevelArc (C.φ q) ε t' ∈ Oy := by
    intro t' ht'
    have hclose : |t' - t| < ρt := by
      rw [abs_lt]
      constructor <;> linarith [ht'.1, ht'.2]
    have hdist : dist t' t < εOy := by
      rw [Real.dist_eq]
      exact lt_of_lt_of_le hclose hρt_Oy
    exact hεOyball hdist
  have hIt_W : ∀ t' ∈ It, regularLevelArc (C.φ q) ε t' ∈ W := by
    intro t' ht'
    have hclose : |t' - t| < ρt := by
      rw [abs_lt]
      constructor <;> linarith [ht'.1, ht'.2]
    have hdist : dist t' t < εW := by
      rw [Real.dist_eq]
      exact lt_of_lt_of_le hclose hρt_W
    exact hεWball hdist
  have hIt_range : ∀ t' ∈ It, regularLevelArc (C.φ q) ε t' ∈ Set.range Γ := by
    intro t' ht'
    have ht'half := hIt_half t' ht'
    have ht'full : |t' - (C.φ q q).im| < C.δ q := lt_trans ht'half (half_lt_self hδ)
    have hL : regularLevelArc (C.φ q) ε t' ∈ {x : X | x ∈ U ∧ G x = ε} := by
      simpa [regularLevelInterval] using
        (C.arc_mem q hq t' (by simpa [regularLevelInterval] using ht'full))
    exact hOySub ⟨hIt_Oy t' ht', hL⟩
  let V : Set X := (fun p : ℝ × ℝ => regularLevelLocalCollar (C.φ q) ε p.1 p.2) ''
    (It ×ˢ Js)
  have htarget : ∀ t' ∈ It, ∀ s' ∈ Js,
      ((ε + s' : ℝ) : ℂ) + (t' : ℂ) * Complex.I ∈ (C.φ q).target := by
    intro t' ht' s' hs'
    exact hloc.2.2.2.1
      (collar_coord_mem_ball C s0 hq (hIt_half t' ht') (abs_lt.mpr hs'.2))
  have hVopen : IsOpen V :=
    regularLevelLocalCollar_image_open hloc hItopen hJsopen htarget
  have hΦx_eq : halfArcCollarMap C s0 Pmin Γ hΓmem (z, s) =
      regularLevelLocalCollar (C.φ q) ε t s.1 := by
    simp [halfArcCollarMap, halfArcCollarFun, r, q, t]
  have htIt : t ∈ It := by
    refine ⟨?_, ?_⟩ <;> linarith [hρtpos]
  have hsJs : s.1 ∈ Js := by
    constructor
    · show s.1 ∈ Set.Ioo (s.1 - ρs) (s.1 + ρs)
      constructor <;> linarith [hρspos]
    · exact s.2
  have hVx : halfArcCollarMap C s0 Pmin Γ hΓmem (z, s) ∈ V := by
    refine ⟨(t, s.1), ⟨htIt, hsJs⟩, ?_⟩
    exact hΦx_eq.symm
  have hVsub : V ⊆ halfArcCollarMap C s0 Pmin Γ hΓmem '' O := by
    rintro _ ⟨⟨t', s'⟩, ⟨ht'It, hs'Js⟩, rfl⟩
    have ht'half := hIt_half t' ht'It
    have hs'abs : |s'| < η := abs_lt.mpr hs'Js.2
    obtain ⟨z', hz'Γ⟩ := hIt_range t' ht'It
    have hz'U : z' ∈ Uz := by
      have hmemImg : regularLevelArc (C.φ q) ε t' ∈ Γ '' Uz := by
        rw [hWimg]
        exact ⟨hIt_W t' ht'It, ⟨z', hz'Γ⟩⟩
      rcases hmemImg with ⟨z'', hz''U, hz''Γ⟩
      have hzz : z'' = z' := hΓinj (hz''Γ.trans hz'Γ.symm)
      simpa [hzz] using hz''U
    have hs'Vs : (⟨s', hs'Js.2⟩ : Set.Ioo (-η) η) ∈ Vs := by
      have hs'dist : |s' - s.1| < ρs := by
        exact abs_lt.mpr ⟨by linarith [hs'Js.1.1], by linarith [hs'Js.1.2]⟩
      have hs'ball : (⟨s', hs'Js.2⟩ : Set.Ioo (-η) η) ∈ Metric.ball s ρs := by
        simp only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        exact hs'dist
      exact hρsball hs'ball
    have hmemO : (z', (⟨s', hs'Js.2⟩ : Set.Ioo (-η) η)) ∈ O :=
      hUVO ⟨hz'U, hs'Vs⟩
    refine ⟨(z', (⟨s', hs'Js.2⟩ : Set.Ioo (-η) η)), hmemO, ?_⟩
    have hrep := halfArcCollarFun_eq_of_rep C s0 Pmin Γ hΓmem z' hq
      ht'half (by rw [← hz'Γ]) hs'abs
    simpa [halfArcCollarMap] using hrep
  exact ⟨V, hVsub, hVopen, hVx⟩

/-- The global normal collar map is an open embedding. -/
theorem halfArcCollarMap_isOpenEmbedding
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ) :
    Topology.IsOpenEmbedding (halfArcCollarMap C s0 Pmin Γ hΓmem) :=
  Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨continuous_halfArcCollarMap C s0 Pmin Γ hΓmem hΓcont,
      halfArcCollarMap_injective C s0 Pmin Γ hΓmem hΓinj,
      halfArcCollarMap_isOpenMap C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen⟩

/-- The global collar as a homeomorphism onto its open range. -/
noncomputable def halfArcCollarHomeomorph
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ) :
    (AddCircle Pmin × Set.Ioo (-(halfArcCollarEta C s0)) (halfArcCollarEta C s0)) ≃ₜ
      Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem) :=
  (halfArcCollarMap_isOpenEmbedding C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen).isEmbedding.toHomeomorph

/-- The collar coordinate of a point in the collar range. -/
noncomputable def halfArcCollarCoord
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    (x : Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem)) :
    AddCircle Pmin × Set.Ioo (-(halfArcCollarEta C s0)) (halfArcCollarEta C s0) :=
  (halfArcCollarHomeomorph C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen).symm x

/-- The local signed function on the collar range: the normal coordinate `s`. -/
noncomputable def halfArcCollarS
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    (x : Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem)) : ℝ :=
  (halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen x).2.1

lemma halfArcCollarCoord_map
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    (p : AddCircle Pmin × Set.Ioo (-(halfArcCollarEta C s0)) (halfArcCollarEta C s0)) :
    halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      ⟨halfArcCollarMap C s0 Pmin Γ hΓmem p, ⟨p, rfl⟩⟩ = p := by
  simp [halfArcCollarCoord, halfArcCollarHomeomorph]

lemma halfArcCollarS_map
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    (p : AddCircle Pmin × Set.Ioo (-(halfArcCollarEta C s0)) (halfArcCollarEta C s0)) :
    halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
      ⟨halfArcCollarMap C s0 Pmin Γ hΓmem p, ⟨p, rfl⟩⟩ = p.2.1 := by
  simp [halfArcCollarS, halfArcCollarCoord_map]

lemma continuous_halfArcCollarS
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ) :
    Continuous (halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen) := by
  have hcoord : Continuous (halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen) := by
    exact (halfArcCollarHomeomorph C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen).symm.continuous
  have hcomp : Continuous
      (fun x : Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem) =>
        (halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen x).2.1) := by
    have hval : Continuous (fun p : AddCircle Pmin ×
        Set.Ioo (-(halfArcCollarEta C s0)) (halfArcCollarEta C s0) => p.2.1) :=
      continuous_subtype_val.comp continuous_snd
    exact hval.comp hcoord
  change Continuous (fun x : Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem) =>
    (halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen x).2.1)
  exact hcomp

lemma halfArcCollarMap_coord
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    (x : Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem)) :
    halfArcCollarMap C s0 Pmin Γ hΓmem
      (halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen x) = x.1 := by
  let e := halfArcCollarHomeomorph C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen
  have h := e.apply_symm_apply x
  exact congrArg Subtype.val h

lemma halfArcCollarS_G
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    (x : Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem)) :
    G x.1 = ε + halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen x := by
  let p := halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen x
  have hx : halfArcCollarMap C s0 Pmin Γ hΓmem p = x.1 :=
    halfArcCollarMap_coord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen x
  have hGp : G (halfArcCollarMap C s0 Pmin Γ hΓmem p) = ε + p.2.1 := by
    have hpabs : |p.2.1| < halfArcCollarEta C s0 := abs_lt.mpr p.2.2
    simpa [halfArcCollarMap] using
      (halfArcCollarFun_G C s0 Pmin Γ hΓmem p.1 hpabs)
  rw [← hx, hGp]
  rfl

lemma halfArcCollarS_eq_zero_iff
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    (x : Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem)) :
    halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen x = 0 ↔
      x.1 ∈ Set.range Γ := by
  constructor
  · intro hx0
    let p := halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen x
    have hxmap : halfArcCollarMap C s0 Pmin Γ hΓmem p = x.1 :=
      halfArcCollarMap_coord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen x
    have hs : p.2.1 = 0 := by
      have hxeq : x = ⟨halfArcCollarMap C s0 Pmin Γ hΓmem p, ⟨p, rfl⟩⟩ := by
        apply Subtype.ext
        exact hxmap.symm
      rw [hxeq, halfArcCollarS_map C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen p] at hx0
      exact hx0
    have hηpos : 0 < halfArcCollarEta C s0 := halfArcCollarEta_pos C s0
    let p0 : Set.Ioo (-(halfArcCollarEta C s0)) (halfArcCollarEta C s0) :=
      ⟨0, abs_lt.mp (by simpa using hηpos)⟩
    have hp : p = (p.1, p0) := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        exact hs
    refine ⟨p.1, ?_⟩
    rw [← hxmap, hp]
    exact (halfArcCollarMap_zero C s0 Pmin Γ hΓmem hηpos p.1).symm
  · rintro ⟨z, hz⟩
    have hηpos : 0 < halfArcCollarEta C s0 := halfArcCollarEta_pos C s0
    let z0 : AddCircle Pmin × Set.Ioo (-(halfArcCollarEta C s0)) (halfArcCollarEta C s0) :=
      (z, ⟨0, abs_lt.mp (by simpa using hηpos)⟩)
    have hxeq : x = ⟨halfArcCollarMap C s0 Pmin Γ hΓmem z0, ⟨z0, rfl⟩⟩ := by
      apply Subtype.ext
      rw [← hz]
      exact (halfArcCollarMap_zero C s0 Pmin Γ hΓmem hηpos z).symm
    rw [hxeq, halfArcCollarS_map]

/-- Level sets of the signed collar function inside the collar range are the collar
slices over the circle. -/
lemma halfArcCollarS_eq_iff
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {U : Set X} {G : X → ℝ} {ε : ℝ}
    (C : IsFiniteRegularLevelHalfArcCover U G ε) (s0 : HalfArcState C)
    (Pmin : ℝ) (Γ : AddCircle Pmin → X)
    (hΓmem : ∀ z : AddCircle Pmin, Γ z ∈ {y : X | y ∈ U ∧ G y = ε})
    [Fact (0 < Pmin)]
    (hΓcont : Continuous Γ) (hΓinj : Function.Injective Γ)
    (hΓopen : ∀ y ∈ Set.range Γ, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
      O ∩ {x : X | x ∈ U ∧ G x = ε} ⊆ Set.range Γ)
    (x : Set.range (halfArcCollarMap C s0 Pmin Γ hΓmem))
    {c : ℝ} (hc : |c| < halfArcCollarEta C s0) :
    halfArcCollarS C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen x = c ↔
      ∃ z : AddCircle Pmin, x.1 = halfArcCollarMap C s0 Pmin Γ hΓmem
        (z, ⟨c, abs_lt.mp hc⟩) := by
  constructor
  · intro hx
    let p := halfArcCollarCoord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen x
    have hxmap : halfArcCollarMap C s0 Pmin Γ hΓmem p = x.1 :=
      halfArcCollarMap_coord C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen x
    have hsp : p.2.1 = c := by
      have hS := halfArcCollarS_map C s0 Pmin Γ hΓmem hΓcont hΓinj hΓopen p
      have hxeq : x = ⟨halfArcCollarMap C s0 Pmin Γ hΓmem p, ⟨p, rfl⟩⟩ := by
        apply Subtype.ext
        exact hxmap.symm
      rw [hxeq, hS] at hx
      exact hx
    refine ⟨p.1, ?_⟩
    have hp : p = (p.1, ⟨c, abs_lt.mp hc⟩) := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        exact hsp
    rw [← hxmap, hp]
  · rintro ⟨z, hz⟩
    have hxeq : x = ⟨halfArcCollarMap C s0 Pmin Γ hΓmem (z, ⟨c, abs_lt.mp hc⟩),
        ⟨(z, ⟨c, abs_lt.mp hc⟩), rfl⟩⟩ := by
      apply Subtype.ext
      exact hz
    rw [hxeq, halfArcCollarS_map]

end RiemannSurface

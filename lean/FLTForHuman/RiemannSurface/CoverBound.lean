/-
# Bounded holomorphic refinement–extension on concentric chart-disk covers

This module supplies the unified bounded refinement–extension lemma of
`RiemannExistence.md` §5.2 together with the elementary chart-disk geometry needed to
apply it to the three-level chart-disk covers.

The main result is `unified_bdd_refinement_extension`: if `W` is a finite open cover
refining the middle level `V` of a concentric chart-disk cover via `τ : α ↦ i`, with
`closure W_α ⊆ V_{τ(α)}`, then every bounded holomorphic čech cocycle `z` on `W`
decomposes as `z = δ⁰ u + τ* w`, where `u` is a bounded holomorphic 0-cochain on `W`
and `w` is a bounded holomorphic cocycle on the middle level `V`.  The construction is
the usual planar Cousin splitting on each enlarged chart disk, followed by sheaf gluing
and the finite-cover boundary argument for the boundedness of `u`.

The proof deliberately avoids any comparison between ordinary and bounded Čech
cohomology or any Dolbeault/Kirov import; the only analytic input is the planar
Cousin splitting `PlanarCousin.planar_cousin_split`.
-/
module

public import FLTForHuman.RiemannSurface.BddHolo
public import FLTForHuman.RiemannSurface.PlanarCousin

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open TopologicalSpace Filter Metric

namespace RiemannSurface.CoverBound

open RiemannSurface.Sheaf
open RiemannSurface.AnalyticOD
open RiemannSurface.CechMontel
open RiemannSurface.BddHoloSpace
open RiemannSurface.PlanarCousin

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-! ## Elementary chart-disk geometry -/

section ChartGeometry

/-- The chart image of a coordinate disk is the corresponding planar ball, provided the
closed ball of the same radius lies in the chart target. -/
lemma chartImage_chartDiskOpen (p : X) {R : ℝ} (hR : 0 ≤ R)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p p) R ⊆
      (extChartAt 𝓘(ℂ) p).target) :
    chartImage p (chartDiskOpen p R) =
      Metric.ball (extChartAt 𝓘(ℂ) p p) R := by
  let e := extChartAt 𝓘(ℂ) p
  let c := e p
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx.2
  · intro hz
    have hzt : z ∈ e.target :=
      hclosed (Metric.ball_subset_closedBall hz)
    refine ⟨e.symm z, ?_, e.right_inv hzt⟩
    refine ⟨e.map_target hzt, ?_⟩
    show e (e.symm z) ∈ Metric.ball c R
    rw [e.right_inv hzt]
    exact hz

/-- Chart images of two open sets contained in a common chart source intersect as expected. -/
lemma chartImage_inf (p : X) {U V : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source)
    (hV : (V : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source) :
    chartImage p (U ⊓ V) = chartImage p U ∩ chartImage p V := by
  let e := extChartAt 𝓘(ℂ) p
  ext z
  constructor
  · rintro ⟨x, ⟨hxU, hxV⟩, rfl⟩
    exact ⟨⟨x, hxU, rfl⟩, ⟨x, hxV, rfl⟩⟩
  · rintro ⟨⟨x, hxU, hzx⟩, ⟨y, hyV, hzy⟩⟩
    have hxsrc : x ∈ e.source := hU hxU
    have hysrc : y ∈ e.source := hV hyV
    have hxy : x = y := by
      have h : e x = e y := by rw [hzx, hzy]
      calc x = e.symm (e x) := (e.left_inv hxsrc).symm
        _ = e.symm (e y) := by rw [h]
        _ = y := e.left_inv hysrc
    subst hxy
    exact ⟨x, ⟨hxU, hyV⟩, hzx⟩

/-- A closed coordinate ball of radius `r` is compactly contained in the open coordinate
disk of any strictly larger radius whose closed ball still lies in the chart target. -/
lemma closure_chartDisk_subset_chartDisk (p : X) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p p) R ⊆
      (extChartAt 𝓘(ℂ) p).target) :
    closure (chartDisk p r : Set X) ⊆ chartDisk p R := by
  let e := extChartAt 𝓘(ℂ) p
  let c := e p
  let Kset : Set X := e.source ∩ e ⁻¹' Metric.closedBall c r
  have hcd : Metric.closedBall c r ⊆ e.target :=
    (Metric.closedBall_subset_closedBall (le_of_lt hrR)).trans hclosed
  have hKsub : Kset = e.symm '' Metric.closedBall c r := by
    ext x
    constructor
    · rintro ⟨hxs, hxb⟩
      exact ⟨e x, hxb, e.left_inv hxs⟩
    · rintro ⟨z, hz, rfl⟩
      have hzt : z ∈ e.target := hcd hz
      exact ⟨e.map_target hzt, by
        show e (e.symm z) ∈ Metric.closedBall c r
        rwa [e.right_inv hzt]⟩
  have hKcompact : IsCompact Kset := by
    rw [hKsub]
    exact IsCompact.image_of_continuousOn (isCompact_closedBall c r)
      ((continuousOn_extChartAt_symm (I := 𝓘(ℂ)) p).mono hcd)
  have hsubK : chartDisk p r ⊆ Kset := by
    intro x hx
    exact ⟨hx.1, Metric.ball_subset_closedBall hx.2⟩
  have hclsubK : closure (chartDisk p r : Set X) ⊆ Kset :=
    closure_minimal hsubK hKcompact.isClosed
  refine hclsubK.trans ?_
  rintro x ⟨hxsrc, hxball⟩
  refine ⟨hxsrc, ?_⟩
  exact Metric.closedBall_subset_ball hrR hxball

/-- Compactness of the closure of a coordinate disk inside any larger chart disk. -/
lemma isCompact_closure_chartDisk (p : X) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hclosed : Metric.closedBall (extChartAt 𝓘(ℂ) p p) R ⊆
      (extChartAt 𝓘(ℂ) p).target) :
    IsCompact (closure (chartDisk p r : Set X)) := by
  let e := extChartAt 𝓘(ℂ) p
  let c := e p
  let Kset : Set X := e.source ∩ e ⁻¹' Metric.closedBall c r
  have hcd : Metric.closedBall c r ⊆ e.target :=
    (Metric.closedBall_subset_closedBall (le_of_lt hrR)).trans hclosed
  have hKsub : Kset = e.symm '' Metric.closedBall c r := by
    ext x
    constructor
    · rintro ⟨hxs, hxb⟩
      exact ⟨e x, hxb, e.left_inv hxs⟩
    · rintro ⟨z, hz, rfl⟩
      have hzt : z ∈ e.target := hcd hz
      exact ⟨e.map_target hzt, by
        show e (e.symm z) ∈ Metric.closedBall c r
        rwa [e.right_inv hzt]⟩
  have hKcompact : IsCompact Kset := by
    rw [hKsub]
    exact IsCompact.image_of_continuousOn (isCompact_closedBall c r)
      ((continuousOn_extChartAt_symm (I := 𝓘(ℂ)) p).mono hcd)
  have hsubK : chartDisk p r ⊆ Kset := by
    intro x hx
    exact ⟨hx.1, Metric.ball_subset_closedBall hx.2⟩
  exact hKcompact.of_isClosed_subset isClosed_closure
    (closure_minimal hsubK hKcompact.isClosed)

end ChartGeometry

/-! ## Chart reading for unbounded holomorphic functions -/

section ChartReading

/-- Transport a planar function that is holomorphic on the chart image back to a
holomorphic function on the open subset of `X`. -/
noncomputable def holoOfPlanar (p : X) {U : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (chartImage p U)) :
    Holo (X := X) U :=
  ⟨fun x : U => g (extChartAt 𝓘(ℂ) p x), by
    intro x
    let e := extChartAt 𝓘(ℂ) p
    have hxsrc : (x : X) ∈ e.source := hU x.2
    have hgAt : DifferentiableAt ℂ g (e (x : X)) := by
      have hmem : e (x : X) ∈ chartImage p U := ⟨(x : X), x.2, rfl⟩
      have hopen : IsOpen (chartImage p U) := isOpen_chartImage p hU
      exact (hg.differentiableAt (hopen.mem_nhds hmem))
    have hgMD : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (e (x : X)) :=
      hgAt.mdifferentiableAt
    have hxsrc' : (x : X) ∈ (chartAt ℂ p).source := by
      rw [← extChartAt_source (I := 𝓘(ℂ))]
      exact hxsrc
    have hchartMD : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e (x : X) :=
      mdifferentiableAt_extChartAt (I := 𝓘(ℂ)) hxsrc'
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun y : X => g (e y)) (x : X) :=
      MDifferentiableAt.comp (f := e) (x : X) (g := g) hgMD hchartMD
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun y : U => g (e (y : X))) x :=
      MDifferentiableAt.comp (f := Subtype.val) x
        (g := fun y : X => g (e y)) h1
        (mdifferentiable_subtype_val (X := X) U x)
    simpa [e] using h2⟩

@[simp] lemma holoOfPlanar_apply (p : X) {U : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (chartImage p U))
    (x : U) :
    (holoOfPlanar p hU g hg).1 x = g (extChartAt 𝓘(ℂ) p x) := rfl


/-- Evaluation of a restricted holomorphic function at equal points. -/
lemma holoRes_apply_eq_value {U V : Opens X} (h : V ≤ U) (f : Holo (X := X) U)
    {x y : X} (hxy : x = y) (hx : x ∈ V) (hy : y ∈ U) :
    (holoRes (X := X) h f).1 ⟨x, hx⟩ = f.1 ⟨y, hy⟩ := by
  subst hxy
  rfl

/-- On its chart image, `holoRead` is just evaluation of the holomorphic function. -/
lemma holoRead_eq_value (p : X) {V : Opens X} (f : Holo (X := X) V) {z : ℂ}
    (hz : (extChartAt 𝓘(ℂ) p).symm z ∈ V) :
    holoRead V p f z = f.1 ⟨(extChartAt 𝓘(ℂ) p).symm z, hz⟩ := by
  unfold holoRead
  rw [extendByZero_apply_of_mem hz]

end ChartReading

/-! ## Bounded holomorphic functions from holomorphic functions on a larger domain -/

section BddFromHolo

/-- A holomorphic function on an open set `U` which is bounded on `V` gives a bounded
holomorphic function on `V`.  This is the trivial direction of the bounded-holomorphic
space construction, packaged for restrictions. -/
noncomputable def bddHoloOfHoloBounded {U : Opens X} (f : Holo (X := X) U)
    (hb : ∃ C, ∀ x : U, ‖f.1 x‖ ≤ C) : BddHolo (X := X) U :=
  ⟨f, hb⟩

/-- Every holomorphic function on `U` restricts to a bounded holomorphic function on a
relatively compact open subset `V` whose closure lies in `U`. -/
noncomputable def bddHoloOfHoloCompact {U V : Opens X} (hVU : V ≤ U)
    (hcl : closure (V : Set X) ⊆ (U : Set X))
    (hcpt : IsCompact (closure (V : Set X)))
    (f : Holo (X := X) U) : BddHolo (X := X) V := by
  refine bddHoloOfHoloBounded (holoRes (X := X) hVU f) ?_
  let g : ↥(closure (V : Set X)) → ℂ := fun x => f.1 ⟨x.1, hcl x.2⟩
  have hgcont : Continuous g := by
    have hmap : Continuous
        (fun x : ↥(closure (V : Set X)) => (⟨x.1, hcl x.2⟩ : U)) :=
      Continuous.subtype_mk continuous_subtype_val (fun x => hcl x.2)
    exact f.2.continuous.comp hmap
  haveI : CompactSpace ↥(closure (V : Set X)) := isCompact_iff_compactSpace.mp hcpt
  obtain ⟨C, hC⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set ↥(closure (V : Set X)))).exists_bound_of_continuousOn
      hgcont.continuousOn
  refine ⟨C, fun x => ?_⟩
  have hxcl : (x : X) ∈ closure (V : Set X) := subset_closure x.2
  let y : ↥(closure (V : Set X)) := ⟨x.1, hxcl⟩
  have hbound := hC y (Set.mem_univ y)
  change ‖(holoRes (X := X) hVU f).1 x‖ ≤ C
  have hval : (holoRes (X := X) hVU f).1 x = f.1 ⟨x.1, hVU x.2⟩ := rfl
  rw [hval]
  convert hbound using 1

end BddFromHolo



/-! ## Membership helpers for intersections of opens -/

lemma mem_inf_left {U V : Opens X} {x : X} (h : x ∈ U ⊓ V) : x ∈ U := by
  rcases h with ⟨h, _⟩
  exact h

lemma mem_inf_right {U V : Opens X} {x : X} (h : x ∈ U ⊓ V) : x ∈ V := by
  rcases h with ⟨_, h⟩
  exact h

lemma mem_inf_mk {U V : Opens X} {x : X} (hu : x ∈ U) (hv : x ∈ V) : x ∈ U ⊓ V :=
  ⟨hu, hv⟩


lemma holo_ext_pointwise {U : Opens X} {f g : Holo (X := X) U}
    (h : ∀ x (hx : x ∈ U), f.1 ⟨x, hx⟩ = g.1 ⟨x, hx⟩) : f = g := by
  apply Subtype.ext
  funext x
  exact h x.1 x.2

@[simp] lemma holoRes_apply_value {U V : Opens X} (h : V ≤ U)
    (f : Holo (X := X) U) (x : X) (hx : x ∈ V) :
    (holoRes (X := X) h f).1 ⟨x, hx⟩ = f.1 ⟨x, h hx⟩ := rfl

lemma iSup_inf_eq {ι : Type*} (W : ι → Opens X) (Q : Opens X) :
    (⨆ α, (W α ⊓ Q)) = (⨆ α, W α) ⊓ Q := by
  apply Opens.ext
  ext x
  simp only [Opens.coe_iSup, Opens.coe_inf, Set.mem_iUnion, Set.mem_inter_iff]
  constructor
  · rintro ⟨α, hW, hQ⟩
    exact ⟨⟨α, hW⟩, hQ⟩
  · rintro ⟨⟨α, hW⟩, hQ⟩
    exact ⟨α, hW, hQ⟩



@[simp] lemma BddHolo.restrict_apply {U V : Opens X} (h : V ≤ U)
    (f : BddHolo (X := X) U) (x : V) :
    (BddHolo.restrict (X := X) h f).1.1 x = f.1.1 ⟨x.1, h x.2⟩ := rfl

/-- Transport a bounded holomorphic function along an equality of open sets. -/
noncomputable def BddHolo.congr {U V : Opens X} (h : U = V)
    (f : BddHolo (X := X) U) : BddHolo (X := X) V := by
  refine bddHoloOfHoloBounded (holoCongr (X := X) h.symm f.1) ?_
  obtain ⟨C, hC⟩ := f.bddOn
  refine ⟨C, fun x => ?_⟩
  rw [holoCongr_apply]
  exact hC ⟨x, by rw [h]; exact x.2⟩

@[simp] lemma BddHolo.congr_apply {U V : Opens X} (h : U = V)
    (f : BddHolo (X := X) U) {x : X} (hx : x ∈ V) :
    (BddHolo.congr h f).1.1 ⟨x, hx⟩ =
      f.1.1 ⟨x, by rw [h]; exact hx⟩ := by
  dsimp [BddHolo.congr, bddHoloOfHoloBounded]
  rw [holoCongr_apply]

/-! ## Čech cocycles on a finite family of open sets -/

section Cocycles

/-- The Čech `1`-cocycle condition for holomorphic 1-cochains on a finite family of opens,
stated pointwise. -/
def IsHoloCocycle {m : ℕ} (W : Fin m → Opens X)
    (z : ∀ i j, Holo (X := X) (W i ⊓ W j)) : Prop :=
  ∀ i j k (x : X) (hi : x ∈ W i) (hj : x ∈ W j) (hk : x ∈ W k),
    (z j k).1 ⟨x, by exact ⟨hj, hk⟩⟩ - (z i k).1 ⟨x, by exact ⟨hi, hk⟩⟩ +
      (z i j).1 ⟨x, by exact ⟨hi, hj⟩⟩ = 0

/-- The Čech `1`-cocycle condition for bounded holomorphic 1-cochains, stated pointwise. -/
def IsBddCocycle {m : ℕ} (W : Fin m → Opens X)
    (z : ∀ i j, BddHolo (X := X) (W i ⊓ W j)) : Prop :=
  ∀ i j k (x : X) (hi : x ∈ W i) (hj : x ∈ W j) (hk : x ∈ W k),
    (z j k).1.1 ⟨x, hj, hk⟩ - (z i k).1.1 ⟨x, hi, hk⟩ +
      (z i j).1.1 ⟨x, hi, hj⟩ = 0

end Cocycles


/-! ## Boundedness of a holomorphic 0-cochain with bounded differences -/

section BoundedDifferences

/-- **Finite-cover boundary argument.**  On a compact Hausdorff complex manifold, a
holomorphic 0-cochain on a finite cover whose differences on overlaps are uniformly
bounded is itself uniformly bounded on every member of the cover. -/
lemma bounded_of_bounded_differences [CompactSpace X] {m : ℕ}
    (W : Fin m → Opens X) (hWcover : (⨆ α, W α) = ⊤)
    (hWcompact : ∀ α, IsCompact (closure (W α : Set X)))
    (u : ∀ α, Holo (X := X) (W α))
    (hdiff : ∀ α β, ∃ C, ∀ x (hxα : x ∈ W α) (hxβ : x ∈ W β),
      ‖(u β).1 ⟨x, hxβ⟩ - (u α).1 ⟨x, hxα⟩‖ ≤ C) :
    ∀ α, ∃ C, ∀ x (hx : x ∈ W α), ‖(u α).1 ⟨x, hx⟩‖ ≤ C := by
  classical
  intro α
  let K : Set X := closure (W α : Set X)
  have hK : IsCompact K := hWcompact α
  -- Each point of `K` has a neighborhood whose closure lies in some cover member.
  have hlocal : ∀ x : K, ∃ (β : Fin m) (N : Set X),
      IsOpen N ∧ x.1 ∈ N ∧ closure N ⊆ (W β : Set X) := by
    intro x
    have hxX : x.1 ∈ ((⨆ β, W β : Opens X) : Set X) := by
      rw [hWcover]; trivial
    rw [Opens.coe_iSup, Set.mem_iUnion] at hxX
    obtain ⟨β, hxβ⟩ := hxX
    have hmemN : (W β : Set X) ∈ 𝓝ˢ ({x.1} : Set X) := by
      rw [nhdsSet_singleton]
      exact (W β).isOpen.mem_nhds hxβ
    obtain ⟨N, hNopen, hxN, hNcl⟩ :=
      (isCompact_singleton (x := x.1)).exists_isOpen_closure_subset hmemN
    exact ⟨β, N, hNopen, by simpa using hxN, hNcl⟩
  choose β N hNopen hxN hNcl using hlocal
  have hcov : K ⊆ ⋃ x : K, N x := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxN ⟨y, hy⟩⟩
  obtain ⟨t, htcover⟩ := hK.elim_finite_subcover (fun x : K => N x)
    (fun x => hNopen x) hcov
  -- A bound for `u (β x)` on the compact closure of `N x`.
  have hlocBound : ∀ x : K, ∃ C, ∀ y (hy : y ∈ closure (N x)),
      ‖(u (β x)).1 ⟨y, hNcl x hy⟩‖ ≤ C := by
    intro x
    let g : ↥(closure (N x)) → ℂ := fun y => (u (β x)).1 ⟨y.1, hNcl x y.2⟩
    have hgcont : Continuous g := by
      have hmap : Continuous
          (fun y : ↥(closure (N x)) =>
            (⟨y.1, hNcl x y.2⟩ : W (β x))) :=
        Continuous.subtype_mk continuous_subtype_val (fun y => hNcl x y.2)
      exact (u (β x)).2.continuous.comp hmap
    haveI : CompactSpace ↥(closure (N x)) :=
      isCompact_iff_compactSpace.mp isClosed_closure.isCompact
    obtain ⟨C, hC⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set ↥(closure (N x)))).exists_bound_of_continuousOn
        hgcont.continuousOn
    refine ⟨C, fun y hy => ?_⟩
    exact hC ⟨y, hy⟩ (Set.mem_univ _)
  choose C hC using hlocBound
  have hdiffBound : ∀ x : K, ∃ D, ∀ y (hyα : y ∈ W α) (hyβ : y ∈ W (β x)),
      ‖(u (β x)).1 ⟨y, hyβ⟩ - (u α).1 ⟨y, hyα⟩‖ ≤ D := by
    intro x
    exact hdiff α (β x)
  choose D hD using hdiffBound
  let B : K → ℝ := fun x => |C x| + |D x| + 1
  by_cases ht : t.Nonempty
  · refine ⟨t.sup' ht B, ?_⟩
    intro y hyα
    have hyK : y ∈ K := subset_closure hyα
    have hycov : y ∈ ⋃ x ∈ t, N x := htcover hyK
    simp only [Set.mem_iUnion, exists_prop] at hycov
    obtain ⟨x, hxt, hyN⟩ := hycov
    have hyβ : y ∈ W (β x) := hNcl x (subset_closure hyN)
    have hnormβ : ‖(u (β x)).1 ⟨y, hyβ⟩‖ ≤ |C x| := by
      have hb := hC x y (subset_closure hyN)
      exact le_trans hb (le_abs_self (C x))
    have hnormdiff : ‖(u (β x)).1 ⟨y, hyβ⟩ - (u α).1 ⟨y, hyα⟩‖ ≤ |D x| := by
      have hb := hD x y hyα hyβ
      exact le_trans hb (le_abs_self (D x))
    have hdecomp : (u α).1 ⟨y, hyα⟩ =
        (u (β x)).1 ⟨y, hyβ⟩ -
          ((u (β x)).1 ⟨y, hyβ⟩ - (u α).1 ⟨y, hyα⟩) := by
      ring
    calc ‖(u α).1 ⟨y, hyα⟩‖
        = ‖(u (β x)).1 ⟨y, hyβ⟩ -
            ((u (β x)).1 ⟨y, hyβ⟩ - (u α).1 ⟨y, hyα⟩)‖ := by
          conv_lhs => rw [hdecomp]
      _ ≤ ‖(u (β x)).1 ⟨y, hyβ⟩‖ +
            ‖(u (β x)).1 ⟨y, hyβ⟩ - (u α).1 ⟨y, hyα⟩‖ := norm_sub_le _ _
      _ ≤ |C x| + |D x| := add_le_add hnormβ hnormdiff
      _ ≤ |C x| + |D x| + 1 := by linarith
      _ = B x := rfl
      _ ≤ t.sup' ht B := Finset.le_sup' (s := t) (f := B) hxt
  · -- Empty finite subcover means `K` is empty, so `W α` is empty.
    have hKempty : K = ∅ := by
      have hsub : K ⊆ (∅ : Set X) := by
        intro y hy
        have hycov := htcover hy
        simpa [Finset.not_nonempty_iff_eq_empty.mp ht] using hycov
      exact Set.subset_empty_iff.mp hsub
    refine ⟨0, fun x hx => ?_⟩
    have hxK : x ∈ K := subset_closure hx
    rw [hKempty] at hxK
    exact hxK.elim

end BoundedDifferences

/-! ## Local planar splitting on one chart disk -/

section LocalSplitting

/-- **Planar splitting on one chart disk.**  Let `W` be a finite open cover of `X` and
let `z` be a holomorphic cocycle on `W`.  On the chart disk of radius `r` around `p`,
`z` admits holomorphic primitives `b_α` on `W_α ∩ chartDisk p r`, provided the closed
ball of a strictly larger radius `R` around the chart coordinate of `p` lies in the
chart target. -/
theorem exists_holo_splitting_on_chart
    (p : X) {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hRtarget : Metric.closedBall (extChartAt 𝓘(ℂ) p p) R ⊆
      (extChartAt 𝓘(ℂ) p).target)
    {m : ℕ} (W : Fin m → Opens X) (hWcover : (⨆ α, W α) = ⊤)
    (z : ∀ α β, Holo (X := X) (W α ⊓ W β))
    (hz : IsHoloCocycle W z) :
    ∃ b : ∀ α, Holo (X := X) (W α ⊓ chartDiskOpen p r),
      ∀ α β (x : X) (hxα : x ∈ W α) (hxβ : x ∈ W β)
        (hxr : x ∈ chartDiskOpen p r),
        (z α β).1 ⟨x, by exact ⟨hxα, hxβ⟩⟩ =
          (b β).1 ⟨x, hxβ, hxr⟩ - (b α).1 ⟨x, hxα, hxr⟩ := by
  classical
  let e := extChartAt 𝓘(ℂ) p
  let c := e p
  let UR : Opens X := chartDiskOpen p R
  let Ur : Opens X := chartDiskOpen p r
  have hUR_source : (UR : Set X) ⊆ e.source := chartDisk_subset_source p R
  have hUr_source : (Ur : Set X) ⊆ e.source := chartDisk_subset_source p r
  have hUr_UR : Ur ≤ UR := chartDisk_mono (le_of_lt hrR)
  have hclosed_r : Metric.closedBall c r ⊆ e.target :=
    (Metric.closedBall_subset_closedBall (le_of_lt hrR)).trans hRtarget
  have hImageR : chartImage p UR = Metric.ball c R :=
    chartImage_chartDiskOpen p (le_of_lt (lt_trans hr hrR)) hRtarget
  have hImager : chartImage p Ur = Metric.ball c r :=
    chartImage_chartDiskOpen p (le_of_lt hr) hclosed_r
  let Ωplus : Fin m → Set ℂ := fun α => chartImage p (W α ⊓ UR)
  let Ω : Fin m → Set ℂ := fun α => chartImage p (W α ⊓ Ur)
  let S : Fin m → Fin m → Opens X := fun α β => (W α ⊓ UR) ⊓ (W β ⊓ UR)
  let Z : Fin m → Fin m → ℂ → ℂ := fun α β =>
    holoRead (S α β) p
      (holoRes (X := X) (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left) : S α β ≤ W α ⊓ W β)
        (z α β))
  have hΩplus_open : ∀ α, IsOpen (Ωplus α) := by
    intro α
    refine isOpen_chartImage p ?_
    exact fun x hx => hUR_source hx.2
  have hΩ_open : ∀ α, IsOpen (Ω α) := by
    intro α
    refine isOpen_chartImage p ?_
    exact fun x hx => hUr_source hx.2
  have hΩ_eq : ∀ α, Ω α = Ωplus α ∩ Metric.ball c r := by
    intro α
    have hinf : (W α ⊓ UR) ⊓ Ur = W α ⊓ Ur := by
      ext x
      constructor
      · rintro ⟨⟨hxW, _⟩, hxUr⟩; exact ⟨hxW, hxUr⟩
      · rintro ⟨hxW, hxUr⟩; exact ⟨⟨hxW, hUr_UR hxUr⟩, hxUr⟩
    calc Ω α = chartImage p (W α ⊓ Ur) := rfl
      _ = chartImage p ((W α ⊓ UR) ⊓ Ur) := by rw [hinf]
      _ = chartImage p (W α ⊓ UR) ∩ chartImage p Ur :=
          chartImage_inf p (fun x hx => hUR_source hx.2) hUr_source
      _ = Ωplus α ∩ Metric.ball c r := by rw [hImager]
  have hcover_plus : Metric.ball c R ⊆ ⋃ α, Ωplus α := by
    intro z hzball
    have hzimg : z ∈ chartImage p UR := by rw [hImageR]; exact hzball
    rcases hzimg with ⟨x, hxUR, hxz⟩
    have hxX : x ∈ ((⨆ α, W α : Opens X) : Set X) := by
      rw [hWcover]; trivial
    rw [Opens.coe_iSup, Set.mem_iUnion] at hxX
    obtain ⟨α, hxW⟩ := hxX
    refine Set.mem_iUnion.mpr ⟨α, ?_⟩
    exact ⟨x, ⟨hxW, hxUR⟩, hxz⟩
  have hS_sub_source : ∀ α β, (S α β : Set X) ⊆ e.source := by
    intro α β x hx
    rcases hx with ⟨⟨_, hxUR⟩, _⟩
    exact hUR_source hxUR
  have hZ_holo : ∀ α β, DifferentiableOn ℂ (Z α β) (Ωplus α ∩ Ωplus β) := by
    intro α β
    have hImg : Ωplus α ∩ Ωplus β = chartImage p (S α β) := by
      exact (chartImage_inf p (fun x hx => hUR_source (mem_inf_right hx))
        (fun x hx => hUR_source (mem_inf_right hx))).symm
    rw [hImg]
    intro w hw
    exact (analyticAt_holoRead_mem_chartImage p (hS_sub_source α β)
      (holoRes (X := X) (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left) : S α β ≤ W α ⊓ W β) (z α β))
      hw).differentiableAt.differentiableWithinAt
  have hZ_cocycle : ∀ α β γ, ∀ w ∈ Ωplus α ∩ Ωplus β ∩ Ωplus γ,
      Z β γ w - Z α γ w + Z α β w = 0 := by
    intro α β γ w hw
    rcases hw with ⟨⟨hwα, hwβ⟩, hwγ⟩
    have hwα' : w ∈ chartImage p (W α ⊓ UR) := hwα
    have hwβ' : w ∈ chartImage p (W β ⊓ UR) := hwβ
    have hwγ' : w ∈ chartImage p (W γ ⊓ UR) := hwγ
    rcases hwα' with ⟨xα, hxαUR, hxαw⟩
    rcases hwβ' with ⟨xβ, hxβUR, hxβw⟩
    rcases hwγ' with ⟨xγ, hxγUR, hxγw⟩
    have hαβ : xα = xβ := by
      have h : e xα = e xβ := by rw [hxαw, hxβw]
      calc xα = e.symm (e xα) := (e.left_inv (hUR_source (mem_inf_right hxαUR))).symm
        _ = e.symm (e xβ) := by rw [h]
        _ = xβ := e.left_inv (hUR_source (mem_inf_right hxβUR))
    have hαγ : xα = xγ := by
      have h : e xα = e xγ := by rw [hxαw, hxγw]
      calc xα = e.symm (e xα) := (e.left_inv (hUR_source (mem_inf_right hxαUR))).symm
        _ = e.symm (e xγ) := by rw [h]
        _ = xγ := e.left_inv (hUR_source (mem_inf_right hxγUR))
    subst hαβ
    subst hαγ
    let x := xα
    have hxWα : x ∈ W α := mem_inf_left hxαUR
    have hxWβ : x ∈ W β := mem_inf_left hxβUR
    have hxWγ : x ∈ W γ := mem_inf_left hxγUR
    have hxUR : x ∈ UR := mem_inf_right hxαUR
    have heq : ∀ (i j : Fin m) (hi : x ∈ W i) (hj : x ∈ W j),
        Z i j w = (z i j).1 ⟨x, by exact ⟨hi, hj⟩⟩ := by
      intro i j hi hj
      dsimp [Z]
      have hwS : w ∈ chartImage p (S i j) := by
        refine ⟨x, mem_inf_mk (mem_inf_mk hi hxUR) (mem_inf_mk hj hxUR), hxαw⟩
      have hxeq : e.symm w = x := by
        rw [← hxαw]
        exact e.left_inv (hUR_source hxUR)
      have hmemS : e.symm w ∈ S i j := by
        rw [hxeq]
        exact mem_inf_mk (mem_inf_mk hi hxUR) (mem_inf_mk hj hxUR)
      have hval := holoRead_eq_value p
        (holoRes (X := X) (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left) : S i j ≤ W i ⊓ W j) (z i j))
        (z := w) hmemS
      rw [hval]
      exact holoRes_apply_eq_value (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left) : S i j ≤ W i ⊓ W j) (z i j)
        hxeq hmemS (mem_inf_mk hi hj)
    rw [heq β γ hxWβ hxWγ, heq α γ hxWα hxWγ, heq α β hxWα hxWβ]
    exact hz α β γ x hxWα hxWβ hxWγ
  obtain ⟨u, hu_diff, hu_split⟩ :=
    RiemannSurface.PlanarCousin.planar_cousin_split c (R := r) (Rplus := R) hr hrR
      Ω Ωplus hΩ_open hΩplus_open hΩ_eq hcover_plus Z hZ_holo hZ_cocycle
  -- Transport the planar primitives back to the manifold.
  let b : ∀ α, Holo (X := X) (W α ⊓ Ur) := fun α =>
    holoOfPlanar p (fun x hx => hUr_source hx.2) (u α) (hu_diff α)
  refine ⟨b, ?_⟩
  intro α β x hxα hxβ hxr
  let w : ℂ := e x
  have hwΩα : w ∈ Ω α := ⟨x, ⟨hxα, hxr⟩, rfl⟩
  have hwΩβ : w ∈ Ω β := ⟨x, ⟨hxβ, hxr⟩, rfl⟩
  have hsplit := hu_split α β w ⟨hwΩα, hwΩβ⟩
  have hZw : Z α β w = (z α β).1 ⟨x, by exact ⟨hxα, hxβ⟩⟩ := by
    dsimp [Z]
    have hwS : w ∈ chartImage p (S α β) := by
      refine ⟨x, mem_inf_mk (mem_inf_mk hxα (hUr_UR hxr)) (mem_inf_mk hxβ (hUr_UR hxr)), rfl⟩
    have hxeq : e.symm w = x := by
      show e.symm (e x) = x
      exact e.left_inv (hUr_source hxr)
    have hmemS : e.symm w ∈ S α β := by
      rw [hxeq]
      exact mem_inf_mk (mem_inf_mk hxα (hUr_UR hxr)) (mem_inf_mk hxβ (hUr_UR hxr))
    have hval := holoRead_eq_value p
      (holoRes (X := X) (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left) : S α β ≤ W α ⊓ W β) (z α β))
      (z := w) hmemS
    rw [hval]
    exact holoRes_apply_eq_value (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left) : S α β ≤ W α ⊓ W β) (z α β)
      hxeq hmemS (mem_inf_mk hxα hxβ)
  have huα : u α w = (b α).1 ⟨x, hxα, hxr⟩ := rfl
  have huβ : u β w = (b β).1 ⟨x, hxβ, hxr⟩ := rfl
  rw [← hZw, hsplit, huβ, huα]

end LocalSplitting


/-! ## Three-level chart-disk data and the unified refinement–extension lemma -/

section Unified

/-- Three concentric levels of chart disks around a finite family of centres: the working
middle level `midDisk` on which the extension cocycle is built, and an outer level
`outerDisk` in which the planar Cousin splitting is performed. -/
structure ChartDiskThreeLevel (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] where
  /-- Number of chart disks. -/
  n : ℕ
  /-- Centres of the chart disks. -/
  center : Fin n → X
  /-- Radii of the middle level. -/
  midRadius : Fin n → ℝ
  /-- Radii of the outer level. -/
  outerRadius : Fin n → ℝ
  /-- Middle radii are positive. -/
  mid_pos : ∀ i, 0 < midRadius i
  /-- The middle level is strictly inside the outer level. -/
  mid_lt_outer : ∀ i, midRadius i < outerRadius i
  /-- The closed outer coordinate ball lies in the canonical chart target. -/
  outer_closedBall_subset_target : ∀ i,
    Metric.closedBall (extChartAt 𝓘(ℂ) (center i) (center i)) (outerRadius i) ⊆
      (extChartAt 𝓘(ℂ) (center i)).target

namespace ChartDiskThreeLevel

variable (D : ChartDiskThreeLevel X)

/-- The middle-level coordinate disk at `i`. -/
def midDisk (i : Fin D.n) : Opens X :=
  chartDiskOpen (D.center i) (D.midRadius i)

/-- The outer coordinate disk at `i`. -/
def outerDisk (i : Fin D.n) : Opens X :=
  chartDiskOpen (D.center i) (D.outerRadius i)

end ChartDiskThreeLevel

/-- **Unified bounded refinement–extension lemma.**  Let `W` be a finite open cover of `X`
refining the middle level `D.midDisk` of a three-level chart-disk cover via `τ`, with each
`closure W_α` compact and lying inside `D.midDisk (τ α)`.  Then every bounded holomorphic
`1`-cocycle `z` on `W` splits as
`z = δ⁰ u + τ* w`
with `u` a bounded holomorphic `0`-cochain on `W` and `w` a bounded holomorphic cocycle on
the middle level. -/
theorem unified_bdd_refinement_extension [CompactSpace X] {m : ℕ}
    (W : Fin m → Opens X) (D : ChartDiskThreeLevel X) (τ : Fin m → Fin D.n)
    (hWcover : (⨆ α, W α) = ⊤)
    (hWsub : ∀ α, W α ≤ D.midDisk (τ α))
    (hWcompact : ∀ α, IsCompact (closure (W α : Set X)))
    (z : ∀ α β, BddHolo (X := X) (W α ⊓ W β))
    (hz : IsBddCocycle W z) :
    ∃ (u : ∀ α, BddHolo (X := X) (W α))
      (w : ∀ i j, BddHolo (X := X)
        (D.midDisk i ⊓ D.midDisk j)),
      IsBddCocycle (fun i => D.midDisk i) w ∧
      ∀ α β,
        z α β =
          BddHolo.restrict (X := X) inf_le_right (u β) -
          BddHolo.restrict (X := X) inf_le_left (u α) +
          BddHolo.restrict (X := X)
            (inf_le_inf (hWsub α) (hWsub β)) (w (τ α) (τ β)) := by
  classical
  -- Choose an intermediate radius strictly between the middle and outer radii.
  have hrho : ∀ k : Fin D.n, ∃ ρ, D.midRadius k < ρ ∧ ρ < D.outerRadius k :=
    fun k => exists_between (D.mid_lt_outer k)
  choose rho hrho_mid hrho_outer using hrho
  have hrho_pos : ∀ k, 0 < rho k := fun k => lt_trans (D.mid_pos k) (hrho_mid k)
  let U2 : Fin D.n → Opens X := fun k => chartDiskOpen (D.center k) (rho k)
  have hclosed_rho : ∀ k,
      Metric.closedBall (extChartAt 𝓘(ℂ) (D.center k) (D.center k)) (rho k) ⊆
        (extChartAt 𝓘(ℂ) (D.center k)).target := by
    intro k
    exact (Metric.closedBall_subset_closedBall (le_of_lt (hrho_outer k))).trans
      (D.outer_closedBall_subset_target k)
  have hMidSubU2 : ∀ k, D.midDisk k ≤ U2 k := by
    intro k
    exact chartDisk_mono (le_of_lt (hrho_mid k))
  -- Local planar splitting on every chart disk.
  let zHolo : ∀ α β, Holo (X := X) (W α ⊓ W β) := fun α β => (z α β).toHolo
  have hzHolo : IsHoloCocycle W zHolo := by
    intro α β γ x hxα hxβ hxγ
    exact hz α β γ x hxα hxβ hxγ
  choose b hb using fun k : Fin D.n =>
    exists_holo_splitting_on_chart (p := D.center k) (R := D.outerRadius k)
      (r := rho k) (hrho_pos k) (hrho_outer k)
      (D.outer_closedBall_subset_target k) W hWcover zHolo hzHolo
  -- The sections that will be glued to the extension cocycle `w`.
  let S : Fin D.n → Fin D.n → Fin m → Opens X :=
    fun i j α => W α ⊓ (U2 i ⊓ U2 j)
  let hS_i : ∀ i j α, S i j α ≤ W α ⊓ U2 i := fun i j α =>
    le_inf inf_le_left (inf_le_right.trans inf_le_left)
  let hS_j : ∀ i j α, S i j α ≤ W α ⊓ U2 j := fun i j α =>
    le_inf inf_le_left (inf_le_right.trans inf_le_right)
  let sVal : ∀ i j α, Holo (X := X) (S i j α) :=
    fun i j α =>
      holoRes (X := X) (hS_i i j α) (b i α) -
        holoRes (X := X) (hS_j i j α) (b j α)
  -- Compatibility of the local sections on overlaps of the `W`-cover.
  have hS_compat : ∀ i j α β,
      holoRes (X := X) (inf_le_left : S i j α ⊓ S i j β ≤ S i j α)
          (sVal i j α) =
        holoRes (X := X) (inf_le_right : S i j α ⊓ S i j β ≤ S i j β)
          (sVal i j β) := by
    intro i j α β
    apply holo_ext_pointwise
    intro x hxQ
    have hxSα : x ∈ S i j α := mem_inf_left hxQ
    have hxSβ : x ∈ S i j β := mem_inf_right hxQ
    have hxWα : x ∈ W α := mem_inf_left hxSα
    have hxWβ : x ∈ W β := mem_inf_left hxSβ
    have hxU2i : x ∈ U2 i := mem_inf_left (mem_inf_right hxSα)
    have hxU2j : x ∈ U2 j := mem_inf_right (mem_inf_right hxSα)
    have hbi := hb i α β x hxWα hxWβ hxU2i
    have hbj := hb j α β x hxWα hxWβ hxU2j
    -- The common value is `z α β`; `hbi` and `hbj` give the same differences.
    have h1 : (b i α).1 ⟨x, mem_inf_mk hxWα hxU2i⟩ =
        (b i β).1 ⟨x, mem_inf_mk hxWβ hxU2i⟩ -
          (zHolo α β).1 ⟨x, mem_inf_mk hxWα hxWβ⟩ := by
      rw [hbi]; ring
    have h2 : (b j α).1 ⟨x, mem_inf_mk hxWα hxU2j⟩ =
        (b j β).1 ⟨x, mem_inf_mk hxWβ hxU2j⟩ -
          (zHolo α β).1 ⟨x, mem_inf_mk hxWα hxWβ⟩ := by
      rw [hbj]; ring
    -- Evaluate the restricted `sVal` expressions.
    change (holoRes (X := X)
        (inf_le_left : S i j α ⊓ S i j β ≤ S i j α) (sVal i j α)).1 ⟨x, hxQ⟩ =
      (holoRes (X := X)
        (inf_le_right : S i j α ⊓ S i j β ≤ S i j β) (sVal i j β)).1 ⟨x, hxQ⟩
    simp only [holoRes_apply_value]
    dsimp [sVal]
    change (b i α).1 ⟨x, mem_inf_mk hxWα hxU2i⟩ -
        (b j α).1 ⟨x, mem_inf_mk hxWα hxU2j⟩ =
      (b i β).1 ⟨x, mem_inf_mk hxWβ hxU2i⟩ -
        (b j β).1 ⟨x, mem_inf_mk hxWβ hxU2j⟩
    rw [h1, h2]
    ring
  -- Glue the local sections on every pair of enlarged outer disks.
  have hglue_exists : ∀ i j : Fin D.n,
      ∃ t : Holo (X := X) (U2 i ⊓ U2 j),
        ∀ α, holoRes (X := X)
          (inf_le_right : S i j α ≤ U2 i ⊓ U2 j) t = sVal i j α := by
    intro i j
    have hU : (⨆ α, S i j α) = U2 i ⊓ U2 j := by
      dsimp [S]
      rw [iSup_inf_eq, hWcover]
      simp
    exact holo_glue (X := X) (fun α => S i j α) hU (sVal i j) (hS_compat i j)
  choose wHolo hwHolo using hglue_exists
  -- Boundedness of the restriction of `wHolo` to the middle disks.
  have hMidInterSubU2 : ∀ i j,
      D.midDisk i ⊓ D.midDisk j ≤ U2 i ⊓ U2 j :=
    fun i j => inf_le_inf (hMidSubU2 i) (hMidSubU2 j)
  have hMidClosure : ∀ k, closure (D.midDisk k : Set X) ⊆ (U2 k : Set X) := by
    intro k
    exact closure_chartDisk_subset_chartDisk (D.center k)
      (le_of_lt (D.mid_pos k)) (hrho_mid k) (hclosed_rho k)
  have hMidClosureInter : ∀ i j,
      closure ((D.midDisk i ⊓ D.midDisk j : Opens X) : Set X) ⊆
        (U2 i ⊓ U2 j : Set X) := by
    intro i j
    have h1 : closure ((D.midDisk i ⊓ D.midDisk j : Opens X) : Set X) ⊆
        closure (D.midDisk i : Set X) :=
      closure_mono (fun x hx => mem_inf_left hx)
    have h2 : closure ((D.midDisk i ⊓ D.midDisk j : Opens X) : Set X) ⊆
        closure (D.midDisk j : Set X) :=
      closure_mono (fun x hx => mem_inf_right hx)
    exact Set.subset_inter
      (h1.trans (hMidClosure i))
      (h2.trans (hMidClosure j))
  have hMidCompactInter : ∀ i j,
      IsCompact (closure ((D.midDisk i ⊓ D.midDisk j : Opens X) : Set X)) := by
    intro i j
    have h1 : closure ((D.midDisk i ⊓ D.midDisk j : Opens X) : Set X) ⊆
        closure (D.midDisk i : Set X) :=
      closure_mono (fun x hx => mem_inf_left hx)
    have hci : IsCompact (closure (D.midDisk i : Set X)) :=
      isCompact_closure_chartDisk (D.center i) (le_of_lt (D.mid_pos i))
        (hrho_mid i) (hclosed_rho i)
    exact hci.of_isClosed_subset isClosed_closure h1
  let w : ∀ i j, BddHolo (X := X) (D.midDisk i ⊓ D.midDisk j) :=
    fun i j => bddHoloOfHoloCompact (hMidInterSubU2 i j)
      (hMidClosureInter i j) (hMidCompactInter i j) (wHolo i j)
  -- Evaluation of the glued cocycle on a member of the refining cover.
  have hw_apply_of_mem_W : ∀ (i j : Fin D.n) (α : Fin m) (x : X)
      (hxα : x ∈ W α) (hxi : x ∈ D.midDisk i) (hxj : x ∈ D.midDisk j),
      (w i j).1.1 ⟨x, mem_inf_mk hxi hxj⟩ =
        (b i α).1 ⟨x, mem_inf_mk hxα (hMidSubU2 i hxi)⟩ -
        (b j α).1 ⟨x, mem_inf_mk hxα (hMidSubU2 j hxj)⟩ := by
    intro i j α x hxα hxi hxj
    change (holoRes (X := X) (hMidInterSubU2 i j) (wHolo i j)).1
        ⟨x, mem_inf_mk hxi hxj⟩ = _
    rw [holoRes_apply_value]
    have hxU2i : x ∈ U2 i := hMidSubU2 i hxi
    have hxU2j : x ∈ U2 j := hMidSubU2 j hxj
    have hxS : x ∈ S i j α := mem_inf_mk hxα (mem_inf_mk hxU2i hxU2j)
    have hglue := congrArg
      (fun f : Holo (X := X) (S i j α) => f.1 ⟨x, hxS⟩) (hwHolo i j α)
    simp only [holoRes_apply_value] at hglue
    have hpt : (⟨x, hMidInterSubU2 i j (mem_inf_mk hxi hxj)⟩ : ↥(U2 i ⊓ U2 j)) =
        ⟨x, mem_inf_mk hxU2i hxU2j⟩ := by
      apply Subtype.ext
      rfl
    rw [hpt, hglue]
    dsimp [sVal]
  -- Evaluation of the primitives `uHolo α = b (τ α) α`.
  let uHolo : ∀ α, Holo (X := X) (W α) := fun α =>
    holoRes (X := X)
      (le_inf (le_rfl : W α ≤ W α)
        ((hWsub α).trans (hMidSubU2 (τ α)))) (b (τ α) α)
  have hu_eval : ∀ (α : Fin m) (x : X) (hxα : x ∈ W α),
      (uHolo α).1 ⟨x, hxα⟩ =
        (b (τ α) α).1 ⟨x, mem_inf_mk hxα
          (hMidSubU2 (τ α) (hWsub α hxα))⟩ := by
    intro α x hxα
    dsimp [uHolo]
  -- Pointwise decomposition `z = δ⁰ u + τ* w`.
  have hpoint : ∀ (α β : Fin m) (x : X)
      (hxα : x ∈ W α) (hxβ : x ∈ W β),
      (z α β).1.1 ⟨x, mem_inf_mk hxα hxβ⟩ =
        (uHolo β).1 ⟨x, hxβ⟩ - (uHolo α).1 ⟨x, hxα⟩ +
          (w (τ α) (τ β)).1.1
            ⟨x, mem_inf_mk (hWsub α hxα) (hWsub β hxβ)⟩ := by
    intro α β x hxα hxβ
    let i := τ α
    let j := τ β
    have hxMid_i : x ∈ D.midDisk i := hWsub α hxα
    have hxMid_j : x ∈ D.midDisk j := hWsub β hxβ
    have hxU2i : x ∈ U2 i := hMidSubU2 i hxMid_i
    have hxU2j : x ∈ U2 j := hMidSubU2 j hxMid_j
    have hsplit_j : (z α β).1.1 ⟨x, mem_inf_mk hxα hxβ⟩ =
        (b j β).1 ⟨x, mem_inf_mk hxβ hxU2j⟩ -
        (b j α).1 ⟨x, mem_inf_mk hxα hxU2j⟩ := by
      simpa [zHolo, BddHolo.toHolo, i, j] using hb j α β x hxα hxβ hxU2j
    have huβ : (uHolo β).1 ⟨x, hxβ⟩ =
        (b j β).1 ⟨x, mem_inf_mk hxβ hxU2j⟩ := by
      simpa [j] using hu_eval β x hxβ
    have huα : (uHolo α).1 ⟨x, hxα⟩ =
        (b i α).1 ⟨x, mem_inf_mk hxα hxU2i⟩ := by
      simpa [i] using hu_eval α x hxα
    have hwval := hw_apply_of_mem_W i j α x hxα hxMid_i hxMid_j
    rw [hsplit_j, huβ, huα]
    -- Evaluate the glued cocycle as `b i α - b j α`.
    have hwval' : (w (τ α) (τ β)).1.1
        ⟨x, mem_inf_mk (hWsub α hxα) (hWsub β hxβ)⟩ =
        (b i α).1 ⟨x, mem_inf_mk hxα hxU2i⟩ -
        (b j α).1 ⟨x, mem_inf_mk hxα hxU2j⟩ := by
      simpa [i, j] using hwval
    rw [hwval']
    ring
  -- Differences of the primitives are bounded, hence the primitives are bounded.
  have hdiff_u : ∀ α β : Fin m, ∃ C, ∀ x (hxα : x ∈ W α) (hxβ : x ∈ W β),
      ‖(uHolo β).1 ⟨x, hxβ⟩ - (uHolo α).1 ⟨x, hxα⟩‖ ≤ C := by
    intro α β
    refine ⟨‖z α β‖ + ‖w (τ α) (τ β)‖, ?_⟩
    intro x hxα hxβ
    have hp := hpoint α β x hxα hxβ
    have hdiff_eq : (uHolo β).1 ⟨x, hxβ⟩ - (uHolo α).1 ⟨x, hxα⟩ =
        (z α β).1.1 ⟨x, mem_inf_mk hxα hxβ⟩ -
          (w (τ α) (τ β)).1.1
            ⟨x, mem_inf_mk (hWsub α hxα) (hWsub β hxβ)⟩ := by
      rw [hp]
      ring
    rw [hdiff_eq]
    calc ‖(z α β).1.1 ⟨x, mem_inf_mk hxα hxβ⟩ -
            (w (τ α) (τ β)).1.1
              ⟨x, mem_inf_mk (hWsub α hxα) (hWsub β hxβ)⟩‖
        ≤ ‖(z α β).1.1 ⟨x, mem_inf_mk hxα hxβ⟩‖ +
            ‖(w (τ α) (τ β)).1.1
              ⟨x, mem_inf_mk (hWsub α hxα) (hWsub β hxβ)⟩‖ := norm_sub_le _ _
      _ ≤ ‖z α β‖ + ‖w (τ α) (τ β)‖ :=
          add_le_add (BddHolo.norm_toFun_le (z α β) _)
            (BddHolo.norm_toFun_le (w (τ α) (τ β)) _)
  have hbdd_u := bounded_of_bounded_differences W hWcover hWcompact uHolo hdiff_u
  choose Cu hCu using hbdd_u
  let u : ∀ α, BddHolo (X := X) (W α) := fun α =>
    bddHoloOfHoloBounded (uHolo α) ⟨Cu α, fun x => hCu α x.1 x.2⟩
  -- The cocycle condition for `w` follows pointwise from the local formula.
  have hw_cocycle : IsBddCocycle (fun i => D.midDisk i) w := by
    intro i j k x hxi hxj hxk
    have hxX : x ∈ ((⨆ α, W α : Opens X) : Set X) := by
      rw [hWcover]; trivial
    rw [Opens.coe_iSup, Set.mem_iUnion] at hxX
    obtain ⟨α, hxα⟩ := hxX
    have h1 := hw_apply_of_mem_W j k α x hxα hxj hxk
    have h2 := hw_apply_of_mem_W i k α x hxα hxi hxk
    have h3 := hw_apply_of_mem_W i j α x hxα hxi hxj
    rw [h1, h2, h3]
    ring
  refine ⟨u, w, hw_cocycle, ?_⟩
  intro α β
  apply Subtype.ext
  apply holo_ext_pointwise
  intro x hx
  have hxα : x ∈ W α := mem_inf_left hx
  have hxβ : x ∈ W β := mem_inf_right hx
  have hp := hpoint α β x hxα hxβ
  rw [hp]
  -- Evaluate the restrictions on the right-hand side.
  change (uHolo β).1 ⟨x, hxβ⟩ - (uHolo α).1 ⟨x, hxα⟩ +
      (w (τ α) (τ β)).1.1
        ⟨x, mem_inf_mk (hWsub α hxα) (hWsub β hxβ)⟩ =
    (BddHolo.restrict (X := X) inf_le_right (u β) -
      BddHolo.restrict (X := X) inf_le_left (u α) +
      BddHolo.restrict (X := X)
        (inf_le_inf (hWsub α) (hWsub β)) (w (τ α) (τ β))).1.1 ⟨x, hx⟩
  simp only [BddHolo.restrict, holoRes_apply_value]
  -- The remaining goal is an identity of a sum and a difference of the same values.
  change _ = (u β).1.1 ⟨x, mem_inf_right hx⟩ -
      (u α).1.1 ⟨x, mem_inf_left hx⟩ +
      (w (τ α) (τ β)).1.1
        ⟨x, mem_inf_mk (hWsub α (mem_inf_left hx)) (hWsub β (mem_inf_right hx))⟩
  -- Rewrite the restricted values using the definitions of `u`.
  have huβv : (u β).1.1 ⟨x, mem_inf_right hx⟩ = (uHolo β).1 ⟨x, hxβ⟩ := rfl
  have huαv : (u α).1.1 ⟨x, mem_inf_left hx⟩ = (uHolo α).1 ⟨x, hxα⟩ := rfl
  have hwv : (w (τ α) (τ β)).1.1
      ⟨x, mem_inf_mk (hWsub α (mem_inf_left hx)) (hWsub β (mem_inf_right hx))⟩ =
      (w (τ α) (τ β)).1.1
        ⟨x, mem_inf_mk (hWsub α hxα) (hWsub β hxβ)⟩ := rfl
  rw [huβv, huαv, hwv]

/-- **Unbounded version of the unified refinement–extension lemma.**  For a holomorphic
(not necessarily bounded) cocycle `z` on the refining cover `W`, the same construction
produces holomorphic primitives `u` on `W` and a *bounded* cocycle `w` on the middle level
with `z = δ⁰ u + τ* w`.  The boundedness of `w` comes from the fact that the middle level
is relatively compact inside the intermediate disks.  This version is used to prove
surjectivity of the natural map from bounded to ordinary Čech cohomology. -/
theorem unified_holo_refinement_extension {m : ℕ}
    (W : Fin m → Opens X) (D : ChartDiskThreeLevel X) (τ : Fin m → Fin D.n)
    (hWcover : (⨆ α, W α) = ⊤)
    (hWsub : ∀ α, W α ≤ D.midDisk (τ α))
    (z : ∀ α β, Holo (X := X) (W α ⊓ W β))
    (hz : IsHoloCocycle W z) :
    ∃ (u : ∀ α, Holo (X := X) (W α))
      (w : ∀ i j, BddHolo (X := X)
        (D.midDisk i ⊓ D.midDisk j)),
      IsBddCocycle (fun i => D.midDisk i) w ∧
      ∀ α β,
        z α β =
          holoRes (X := X) inf_le_right (u β) -
          holoRes (X := X) inf_le_left (u α) +
          holoRes (X := X)
            (inf_le_inf (hWsub α) (hWsub β)) (w (τ α) (τ β)).toHolo := by
  classical
  have hrho : ∀ k : Fin D.n, ∃ ρ, D.midRadius k < ρ ∧ ρ < D.outerRadius k :=
    fun k => exists_between (D.mid_lt_outer k)
  choose rho hrho_mid hrho_outer using hrho
  have hrho_pos : ∀ k, 0 < rho k := fun k => lt_trans (D.mid_pos k) (hrho_mid k)
  let U2 : Fin D.n → Opens X := fun k => chartDiskOpen (D.center k) (rho k)
  have hclosed_rho : ∀ k,
      Metric.closedBall (extChartAt 𝓘(ℂ) (D.center k) (D.center k)) (rho k) ⊆
        (extChartAt 𝓘(ℂ) (D.center k)).target := by
    intro k
    exact (Metric.closedBall_subset_closedBall (le_of_lt (hrho_outer k))).trans
      (D.outer_closedBall_subset_target k)
  have hMidSubU2 : ∀ k, D.midDisk k ≤ U2 k := fun k =>
    chartDisk_mono (le_of_lt (hrho_mid k))
  choose b hb using fun k : Fin D.n =>
    exists_holo_splitting_on_chart (p := D.center k) (R := D.outerRadius k)
      (r := rho k) (hrho_pos k) (hrho_outer k)
      (D.outer_closedBall_subset_target k) W hWcover z hz
  let S : Fin D.n → Fin D.n → Fin m → Opens X :=
    fun i j α => W α ⊓ (U2 i ⊓ U2 j)
  let hS_i : ∀ i j α, S i j α ≤ W α ⊓ U2 i := fun i j α =>
    le_inf inf_le_left (inf_le_right.trans inf_le_left)
  let hS_j : ∀ i j α, S i j α ≤ W α ⊓ U2 j := fun i j α =>
    le_inf inf_le_left (inf_le_right.trans inf_le_right)
  let sVal : ∀ i j α, Holo (X := X) (S i j α) :=
    fun i j α =>
      holoRes (X := X) (hS_i i j α) (b i α) -
        holoRes (X := X) (hS_j i j α) (b j α)
  have hS_compat : ∀ i j α β,
      holoRes (X := X) (inf_le_left : S i j α ⊓ S i j β ≤ S i j α)
          (sVal i j α) =
        holoRes (X := X) (inf_le_right : S i j α ⊓ S i j β ≤ S i j β)
          (sVal i j β) := by
    intro i j α β
    apply holo_ext_pointwise
    intro x hxQ
    have hxSα : x ∈ S i j α := mem_inf_left hxQ
    have hxSβ : x ∈ S i j β := mem_inf_right hxQ
    have hxWα : x ∈ W α := mem_inf_left hxSα
    have hxWβ : x ∈ W β := mem_inf_left hxSβ
    have hxU2i : x ∈ U2 i := mem_inf_left (mem_inf_right hxSα)
    have hxU2j : x ∈ U2 j := mem_inf_right (mem_inf_right hxSα)
    have hbi := hb i α β x hxWα hxWβ hxU2i
    have hbj := hb j α β x hxWα hxWβ hxU2j
    have h1 : (b i α).1 ⟨x, mem_inf_mk hxWα hxU2i⟩ =
        (b i β).1 ⟨x, mem_inf_mk hxWβ hxU2i⟩ -
          (z α β).1 ⟨x, mem_inf_mk hxWα hxWβ⟩ := by
      rw [hbi]; ring
    have h2 : (b j α).1 ⟨x, mem_inf_mk hxWα hxU2j⟩ =
        (b j β).1 ⟨x, mem_inf_mk hxWβ hxU2j⟩ -
          (z α β).1 ⟨x, mem_inf_mk hxWα hxWβ⟩ := by
      rw [hbj]; ring
    change (holoRes (X := X)
        (inf_le_left : S i j α ⊓ S i j β ≤ S i j α) (sVal i j α)).1 ⟨x, hxQ⟩ =
      (holoRes (X := X)
        (inf_le_right : S i j α ⊓ S i j β ≤ S i j β) (sVal i j β)).1 ⟨x, hxQ⟩
    simp only [holoRes_apply_value]
    dsimp [sVal]
    change (b i α).1 ⟨x, mem_inf_mk hxWα hxU2i⟩ -
        (b j α).1 ⟨x, mem_inf_mk hxWα hxU2j⟩ =
      (b i β).1 ⟨x, mem_inf_mk hxWβ hxU2i⟩ -
        (b j β).1 ⟨x, mem_inf_mk hxWβ hxU2j⟩
    rw [h1, h2]
    ring
  have hglue_exists : ∀ i j : Fin D.n,
      ∃ t : Holo (X := X) (U2 i ⊓ U2 j),
        ∀ α, holoRes (X := X)
          (inf_le_right : S i j α ≤ U2 i ⊓ U2 j) t = sVal i j α := by
    intro i j
    have hU : (⨆ α, S i j α) = U2 i ⊓ U2 j := by
      dsimp [S]
      rw [iSup_inf_eq, hWcover]
      simp
    exact holo_glue (X := X) (fun α => S i j α) hU (sVal i j) (hS_compat i j)
  choose wHolo hwHolo using hglue_exists
  have hMidInterSubU2 : ∀ i j,
      D.midDisk i ⊓ D.midDisk j ≤ U2 i ⊓ U2 j :=
    fun i j => inf_le_inf (hMidSubU2 i) (hMidSubU2 j)
  have hMidClosure : ∀ k, closure (D.midDisk k : Set X) ⊆ (U2 k : Set X) := by
    intro k
    exact closure_chartDisk_subset_chartDisk (D.center k)
      (le_of_lt (D.mid_pos k)) (hrho_mid k) (hclosed_rho k)
  have hMidClosureInter : ∀ i j,
      closure ((D.midDisk i ⊓ D.midDisk j : Opens X) : Set X) ⊆
        (U2 i ⊓ U2 j : Set X) := by
    intro i j
    have h1 : closure ((D.midDisk i ⊓ D.midDisk j : Opens X) : Set X) ⊆
        closure (D.midDisk i : Set X) :=
      closure_mono (fun x hx => mem_inf_left hx)
    have h2 : closure ((D.midDisk i ⊓ D.midDisk j : Opens X) : Set X) ⊆
        closure (D.midDisk j : Set X) :=
      closure_mono (fun x hx => mem_inf_right hx)
    exact Set.subset_inter (h1.trans (hMidClosure i)) (h2.trans (hMidClosure j))
  have hMidCompactInter : ∀ i j,
      IsCompact (closure ((D.midDisk i ⊓ D.midDisk j : Opens X) : Set X)) := by
    intro i j
    have h1 : closure ((D.midDisk i ⊓ D.midDisk j : Opens X) : Set X) ⊆
        closure (D.midDisk i : Set X) :=
      closure_mono (fun x hx => mem_inf_left hx)
    have hci : IsCompact (closure (D.midDisk i : Set X)) :=
      isCompact_closure_chartDisk (D.center i) (le_of_lt (D.mid_pos i))
        (hrho_mid i) (hclosed_rho i)
    exact hci.of_isClosed_subset isClosed_closure h1
  let w : ∀ i j, BddHolo (X := X) (D.midDisk i ⊓ D.midDisk j) :=
    fun i j => bddHoloOfHoloCompact (hMidInterSubU2 i j)
      (hMidClosureInter i j) (hMidCompactInter i j) (wHolo i j)
  have hw_apply_of_mem_W : ∀ (i j : Fin D.n) (α : Fin m) (x : X)
      (hxα : x ∈ W α) (hxi : x ∈ D.midDisk i) (hxj : x ∈ D.midDisk j),
      (w i j).1.1 ⟨x, mem_inf_mk hxi hxj⟩ =
        (b i α).1 ⟨x, mem_inf_mk hxα (hMidSubU2 i hxi)⟩ -
        (b j α).1 ⟨x, mem_inf_mk hxα (hMidSubU2 j hxj)⟩ := by
    intro i j α x hxα hxi hxj
    change (holoRes (X := X) (hMidInterSubU2 i j) (wHolo i j)).1
        ⟨x, mem_inf_mk hxi hxj⟩ = _
    rw [holoRes_apply_value]
    have hxU2i : x ∈ U2 i := hMidSubU2 i hxi
    have hxU2j : x ∈ U2 j := hMidSubU2 j hxj
    have hxS : x ∈ S i j α := mem_inf_mk hxα (mem_inf_mk hxU2i hxU2j)
    have hglue := congrArg
      (fun f : Holo (X := X) (S i j α) => f.1 ⟨x, hxS⟩) (hwHolo i j α)
    simp only [holoRes_apply_value] at hglue
    have hpt : (⟨x, hMidInterSubU2 i j (mem_inf_mk hxi hxj)⟩ : ↥(U2 i ⊓ U2 j)) =
        ⟨x, mem_inf_mk hxU2i hxU2j⟩ := by
      apply Subtype.ext
      rfl
    rw [hpt, hglue]
    dsimp [sVal]
  let uHolo : ∀ α, Holo (X := X) (W α) := fun α =>
    holoRes (X := X)
      (le_inf (le_rfl : W α ≤ W α)
        ((hWsub α).trans (hMidSubU2 (τ α)))) (b (τ α) α)
  have hu_eval : ∀ (α : Fin m) (x : X) (hxα : x ∈ W α),
      (uHolo α).1 ⟨x, hxα⟩ =
        (b (τ α) α).1 ⟨x, mem_inf_mk hxα
          (hMidSubU2 (τ α) (hWsub α hxα))⟩ := by
    intro α x hxα
    dsimp [uHolo]
  have hpoint : ∀ (α β : Fin m) (x : X)
      (hxα : x ∈ W α) (hxβ : x ∈ W β),
      (z α β).1 ⟨x, mem_inf_mk hxα hxβ⟩ =
        (uHolo β).1 ⟨x, hxβ⟩ - (uHolo α).1 ⟨x, hxα⟩ +
          (w (τ α) (τ β)).1.1
            ⟨x, mem_inf_mk (hWsub α hxα) (hWsub β hxβ)⟩ := by
    intro α β x hxα hxβ
    let i := τ α
    let j := τ β
    have hxMid_i : x ∈ D.midDisk i := hWsub α hxα
    have hxMid_j : x ∈ D.midDisk j := hWsub β hxβ
    have hxU2i : x ∈ U2 i := hMidSubU2 i hxMid_i
    have hxU2j : x ∈ U2 j := hMidSubU2 j hxMid_j
    have hsplit_j : (z α β).1 ⟨x, mem_inf_mk hxα hxβ⟩ =
        (b j β).1 ⟨x, mem_inf_mk hxβ hxU2j⟩ -
        (b j α).1 ⟨x, mem_inf_mk hxα hxU2j⟩ := by
      simpa [i, j] using hb j α β x hxα hxβ hxU2j
    have huβ : (uHolo β).1 ⟨x, hxβ⟩ =
        (b j β).1 ⟨x, mem_inf_mk hxβ hxU2j⟩ := by
      simpa [j] using hu_eval β x hxβ
    have huα : (uHolo α).1 ⟨x, hxα⟩ =
        (b i α).1 ⟨x, mem_inf_mk hxα hxU2i⟩ := by
      simpa [i] using hu_eval α x hxα
    have hwval := hw_apply_of_mem_W i j α x hxα hxMid_i hxMid_j
    rw [hsplit_j, huβ, huα]
    have hwval' : (w (τ α) (τ β)).1.1
        ⟨x, mem_inf_mk (hWsub α hxα) (hWsub β hxβ)⟩ =
        (b i α).1 ⟨x, mem_inf_mk hxα hxU2i⟩ -
        (b j α).1 ⟨x, mem_inf_mk hxα hxU2j⟩ := by
      simpa [i, j] using hwval
    rw [hwval']
    ring
  have hw_cocycle : IsBddCocycle (fun i => D.midDisk i) w := by
    intro i j k x hxi hxj hxk
    have hxX : x ∈ ((⨆ α, W α : Opens X) : Set X) := by
      rw [hWcover]; trivial
    rw [Opens.coe_iSup, Set.mem_iUnion] at hxX
    obtain ⟨α, hxα⟩ := hxX
    have h1 := hw_apply_of_mem_W j k α x hxα hxj hxk
    have h2 := hw_apply_of_mem_W i k α x hxα hxi hxk
    have h3 := hw_apply_of_mem_W i j α x hxα hxi hxj
    rw [h1, h2, h3]
    ring
  refine ⟨uHolo, w, hw_cocycle, ?_⟩
  intro α β
  apply holo_ext_pointwise
  intro x hx
  have hxα : x ∈ W α := mem_inf_left hx
  have hxβ : x ∈ W β := mem_inf_right hx
  have hp := hpoint α β x hxα hxβ
  rw [hp]
  change (uHolo β).1 ⟨x, hxβ⟩ - (uHolo α).1 ⟨x, hxα⟩ +
      (w (τ α) (τ β)).1.1
        ⟨x, mem_inf_mk (hWsub α hxα) (hWsub β hxβ)⟩ =
    (holoRes (X := X) inf_le_right (uHolo β)).1 ⟨x, hx⟩ -
      (holoRes (X := X) inf_le_left (uHolo α)).1 ⟨x, hx⟩ +
      (holoRes (X := X)
        (inf_le_inf (hWsub α) (hWsub β))
        (w (τ α) (τ β)).toHolo).1 ⟨x, hx⟩
  simp only [holoRes_apply_value]
  rfl

end Unified

end RiemannSurface.CoverBound

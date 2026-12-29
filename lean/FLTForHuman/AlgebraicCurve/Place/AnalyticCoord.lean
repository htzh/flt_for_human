/-
Analytic local coordinates at a place: agreement of two coordinates, and a coordinate whose chart is centred.

The statements are transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof bodies are
the port's. Pin source for each headline is wired below.

Two pin files are carried here: `S_AlgebraicCurve_Place_analyticCoord_of_agree` and
`S_AlgebraicCurve_Place_analyticCoord_of_center`.  Of the agree file's prelude,
`evalAt_sub_algebraMap` and `isOpen_setOf_mem_toValuationSubring` are imported (from
`Place/OrdCalculus.lean` and `Place/ChartAnalytic.lean`); `read_sub_eventuallyEq` and
`analyticAt_read_of_ord_eq_one` are carried as private helpers.  The agree file's
`read_center_eq`, `exists_hasStrictDerivAt_read` and `finite_setOf_evalAt_eq` have no
consumer in the port and are not carried.  Each headline is proved directly: the pin's
`analyticCoord_fields_of_agree` / `analyticCoord_fields_of_center` are the headline
statement itself, so carrying them would re-prove it.

`analyticAt_coordChange` (public in the pin's center file) is homed here for the set:
`LocalCoordinate` needs it for the invariance of the order under a chart change.

spec-pin: Theorems/Thm_AlgebraicCurve_Place_analyticCoord_of_agree.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Place_analyticCoord_of_agree.lean
spec-pin: Theorems/Thm_AlgebraicCurve_Place_analyticCoord_of_center.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Place_analyticCoord_of_center.lean
-/
module

public import FLTForHuman.AlgebraicCurve.Defs.Divisor
public import FLTForHuman.AlgebraicCurve.Defs.IsCurveOver
public import FLTForHuman.AlgebraicCurve.Defs.PlaceEvaluation
public import FLTForHuman.AlgebraicCurve.Place.ChartAnalytic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve
open scoped Manifold ContDiff Topology

namespace AlgebraicCurve.Place

/-! ## A coordinate that agrees with the reading of a function on its source -/

namespace AnalyticCoordAgree

/-- Near the image of a place, the reading of `f - c` is the reading of `f` shifted by `c`:
the integral locus is open and the chart inverse is continuous. -/
private theorem read_sub_eventuallyEq {F : Type*} [Field F] [Algebra ℂ F]
    [IsCurveOver ℂ F] [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [T2Space (Place ℂ F)] (hrat : ∀ P : Place ℂ F, P.IsRational)
    (P : Place ℂ F) {f : F} (hf0 : f ≠ 0) (hfP : f ∈ P.toValuationSubring) (c : ℂ) :
    (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) P).symm z) (f - algebraMap ℂ F c))
      =ᶠ[nhds (extChartAt 𝓘(ℂ, ℂ) P P)]
    (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) P).symm z) f - c) := by
  have hopen := isOpen_setOf_mem_toValuationSubring (F := F) hf0
  have hcont : ContinuousAt (extChartAt 𝓘(ℂ, ℂ) P).symm (extChartAt 𝓘(ℂ, ℂ) P P) :=
    continuousAt_extChartAt_symm P
  have hmemP : (extChartAt 𝓘(ℂ, ℂ) P).symm (extChartAt 𝓘(ℂ, ℂ) P P)
      ∈ {Q : Place ℂ F | f ∈ Q.toValuationSubring} := by
    rw [extChartAt_to_inv]
    exact hfP
  have hev : ∀ᶠ z in nhds (extChartAt 𝓘(ℂ, ℂ) P P),
      (extChartAt 𝓘(ℂ, ℂ) P).symm z ∈ {Q : Place ℂ F | f ∈ Q.toValuationSubring} :=
    hcont.eventually_mem (hopen.mem_nhds hmemP)
  filter_upwards [hev] with z hz
  exact Place.evalAt_sub_algebraMap _ (hrat _) hz c

/-- **A function of order `1` at a place is analytic and has nonzero derivative there.**
The reading of `f - f(P)` is, by the order hypothesis, `(z - z₀)` times an analytic function
nonvanishing at `z₀`. -/
private theorem analyticAt_read_of_ord_eq_one {F : Type*} [Field F] [Algebra ℂ F]
    [IsCurveOver ℂ F] [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [T2Space (Place ℂ F)]
    (hF : ∀ g : F, g ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) g)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) g)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord g : WithTop ℤ))
    (hrat : ∀ P : Place ℂ F, P.IsRational)
    (P : Place ℂ F) {f : F} (hf : Transcendental ℂ f) (hfP : f ∈ P.toValuationSubring)
    (hord : P.ord (f - algebraMap ℂ F (P.evalAt f)) = 1) :
    AnalyticAt ℂ (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) P).symm z) f)
      (extChartAt 𝓘(ℂ, ℂ) P P) ∧
    deriv (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) P).symm z) f)
      (extChartAt 𝓘(ℂ, ℂ) P P) ≠ 0 := by
  have hf0 : f ≠ 0 := fun h => hf (h ▸ isAlgebraic_zero)
  have hg0 : f - algebraMap ℂ F (P.evalAt f) ≠ 0 := by
    intro h
    exact hf (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap _)
  obtain ⟨hmer, horder⟩ := hF _ hg0 P
  have h1 : meromorphicOrderAt
      (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) P).symm z)
        (f - algebraMap ℂ F (P.evalAt f)))
      (extChartAt 𝓘(ℂ, ℂ) P P) = ((1 : ℤ) : WithTop ℤ) := by
    rw [horder, hord]
  obtain ⟨g, hgan, hgne, hgeq⟩ := (meromorphicOrderAt_eq_int_iff hmer).mp h1
  have hB5 := read_sub_eventuallyEq (F := F) hrat P hf0 hfP (P.evalAt f)
  have heq : (fun z : ℂ => P.evalAt f + (z - extChartAt 𝓘(ℂ, ℂ) P P) * g z)
      =ᶠ[nhds (extChartAt 𝓘(ℂ, ℂ) P P)]
      (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) P).symm z) f) := by
    have hne : (fun z : ℂ => P.evalAt f + (z - extChartAt 𝓘(ℂ, ℂ) P P) * g z)
        =ᶠ[nhdsWithin (extChartAt 𝓘(ℂ, ℂ) P P) {extChartAt 𝓘(ℂ, ℂ) P P}ᶜ]
        (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) P).symm z) f) := by
      filter_upwards [hgeq, hB5.filter_mono nhdsWithin_le_nhds] with z h2 h3
      have h4 : Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) P).symm z) f - P.evalAt f
          = (z - extChartAt 𝓘(ℂ, ℂ) P P) * g z := by
        rw [← h3, h2]
        simp [smul_eq_mul]
      have h4' : Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) P).symm z) f
          = (z - extChartAt 𝓘(ℂ, ℂ) P P) * g z + P.evalAt f := sub_eq_iff_eq_add.mp h4
      rw [h4', add_comm]
    refine eventuallyEq_nhds_of_eventuallyEq_nhdsNE hne ?_
    simp
  have hnorm : AnalyticAt ℂ
      (fun z : ℂ => P.evalAt f + (z - extChartAt 𝓘(ℂ, ℂ) P P) * g z)
      (extChartAt 𝓘(ℂ, ℂ) P P) :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hgan)
  have hstrict : HasStrictDerivAt
      (fun z : ℂ => P.evalAt f + (z - extChartAt 𝓘(ℂ, ℂ) P P) * g z)
      (g (extChartAt 𝓘(ℂ, ℂ) P P)) (extChartAt 𝓘(ℂ, ℂ) P P) := by
    have hid : HasStrictDerivAt (fun z : ℂ => z - extChartAt 𝓘(ℂ, ℂ) P P) (1 - 0)
        (extChartAt 𝓘(ℂ, ℂ) P P) :=
      (hasStrictDerivAt_id _).sub (hasStrictDerivAt_const _ _)
    have hmul := hid.mul hgan.hasStrictDerivAt
    have hc := hmul.const_add (P.evalAt f)
    simpa using hc
  refine ⟨hnorm.congr heq, ?_⟩
  have hd1 : deriv (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) P).symm z) f)
      (extChartAt 𝓘(ℂ, ℂ) P P)
      = deriv (fun z : ℂ => P.evalAt f + (z - extChartAt 𝓘(ℂ, ℂ) P P) * g z)
        (extChartAt 𝓘(ℂ, ℂ) P P) :=
    Filter.EventuallyEq.deriv_eq heq.symm
  rw [hd1, hstrict.hasDerivAt.deriv]
  exact hgne


end AnalyticCoordAgree

theorem analyticCoord_of_agree {F : Type*} [Field F] [Algebra ℂ F]
    [IsCurveOver ℂ F] [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [T2Space (Place ℂ F)]
    (hF : ∀ g : F, g ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) g)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) g)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord g : WithTop ℤ))
    (hrat : ∀ P : Place ℂ F, P.IsRational)
    {f : F} (hf : Transcendental ℂ f)
    (ζ : OpenPartialHomeomorph (Place ℂ F) ℂ)
    (hread : ∀ Q ∈ ζ.source, ζ Q = Place.evalAt Q f)
    (P : Place ℂ F) (hP : P ∈ ζ.source)
    (hfP : f ∈ P.toValuationSubring)
    (hord : P.ord (f - algebraMap ℂ F (P.evalAt f)) = 1) :
    AnalyticAt ℂ (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) P).symm) (extChartAt 𝓘(ℂ, ℂ) P P) ∧
    deriv (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) P).symm) (extChartAt 𝓘(ℂ, ℂ) P P) ≠ 0 := by
  obtain ⟨han, hder⟩ := AnalyticCoordAgree.analyticAt_read_of_ord_eq_one hF hrat P hf hfP hord
  have hev : (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) P).symm z) f)
      =ᶠ[nhds (extChartAt 𝓘(ℂ, ℂ) P P)] (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) P).symm) := by
    have hsrc : ∀ᶠ z in nhds (extChartAt 𝓘(ℂ, ℂ) P P),
        (extChartAt 𝓘(ℂ, ℂ) P).symm z ∈ ζ.source := by
      have hcont := continuousAt_extChartAt_symm (I := 𝓘(ℂ, ℂ)) P
      have hmem : ζ.source ∈ nhds ((extChartAt 𝓘(ℂ, ℂ) P).symm (extChartAt 𝓘(ℂ, ℂ) P P)) := by
        rw [PartialEquiv.left_inv _ (mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) P)]
        exact ζ.open_source.mem_nhds hP
      exact hcont.eventually_mem hmem
    filter_upwards [hsrc] with z hz
    exact (hread _ hz).symm
  exact ⟨han.congr hev, by rwa [← Filter.EventuallyEq.deriv_eq hev]⟩

/-! ## A coordinate whose chart is centred at a place -/

section CoordChange

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

/-- The coordinate change from the chart at one place to the chart at another is analytic:
it is the transition function of the `C^ω` atlas. -/
theorem analyticAt_coordChange (w P Q : Place ℂ F)
    (hw : Q ∈ (extChartAt 𝓘(ℂ, ℂ) w).source) (hP : Q ∈ (extChartAt 𝓘(ℂ, ℂ) P).source) :
    AnalyticAt ℂ (extChartAt 𝓘(ℂ, ℂ) P ∘ (extChartAt 𝓘(ℂ, ℂ) w).symm)
      (extChartAt 𝓘(ℂ, ℂ) w Q) := by
  have hy : extChartAt 𝓘(ℂ, ℂ) w Q ∈
      ((extChartAt 𝓘(ℂ, ℂ) w).symm ≫ extChartAt 𝓘(ℂ, ℂ) P).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    refine ⟨(extChartAt 𝓘(ℂ, ℂ) w).map_source hw, ?_⟩
    rw [Set.mem_preimage, (extChartAt 𝓘(ℂ, ℂ) w).left_inv hw]
    exact hP
  have h := contDiffWithinAt_ext_coord_change (I := 𝓘(ℂ, ℂ)) (n := ω) P w hy
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h
  exact h.analyticAt

end CoordChange

namespace AnalyticCoordCenter

/-- A set containing a place eventually contains the chart inverse of every point near the
image of that place. -/
private theorem eventually_symm_mem {F : Type*} [Field F] [Algebra ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    {s : Set (Place ℂ F)} (hs : IsOpen s) (P : Place ℂ F) (hP : P ∈ s) :
    ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) P P), (extChartAt 𝓘(ℂ, ℂ) P).symm z ∈ s := by
  have hcont := continuousAt_extChartAt_symm (I := 𝓘(ℂ, ℂ)) P
  have hmem : s ∈ 𝓝 ((extChartAt 𝓘(ℂ, ℂ) P).symm (extChartAt 𝓘(ℂ, ℂ) P P)) := by
    rw [PartialEquiv.left_inv _ (mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) P)]
    exact hs.mem_nhds hP
  exact hcont.eventually_mem hmem


end AnalyticCoordCenter

theorem analyticCoord_of_center {F : Type*} [Field F] [Algebra ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] {v : Place ℂ F}
    (ζ : OpenPartialHomeomorph (Place ℂ F) ℂ)
    (hsub : ζ.source ⊆ (extChartAt 𝓘(ℂ, ℂ) v).source)
    (han : AnalyticOnNhd ℂ (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) v).symm)
      (extChartAt 𝓘(ℂ, ℂ) v '' ζ.source))
    (hder : ∀ z ∈ extChartAt 𝓘(ℂ, ℂ) v '' ζ.source,
      deriv (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) v).symm) z ≠ 0)
    (P : Place ℂ F) (hP : P ∈ ζ.source) :
    AnalyticAt ℂ (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) P).symm) (extChartAt 𝓘(ℂ, ℂ) P P) ∧
    deriv (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) P).symm) (extChartAt 𝓘(ℂ, ℂ) P P) ≠ 0 := by
  set g₁ : ℂ → ℂ := extChartAt 𝓘(ℂ, ℂ) v ∘ (extChartAt 𝓘(ℂ, ℂ) P).symm with hg₁
  set g₂ : ℂ → ℂ := extChartAt 𝓘(ℂ, ℂ) P ∘ (extChartAt 𝓘(ℂ, ℂ) v).symm with hg₂
  set z₀ : ℂ := extChartAt 𝓘(ℂ, ℂ) P P with hz₀
  have hPv : P ∈ (extChartAt 𝓘(ℂ, ℂ) v).source := hsub hP
  have hg₁z₀ : g₁ z₀ = extChartAt 𝓘(ℂ, ℂ) v P := by
    rw [hg₁, hz₀, Function.comp_apply,
      PartialEquiv.left_inv _ (mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) P)]
  have hevmem := AnalyticCoordCenter.eventually_symm_mem
    (IsOpen.inter ζ.open_source (isOpen_extChartAt_source (I := 𝓘(ℂ, ℂ)) v)) P ⟨hP, hPv⟩
  have hev : (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) P).symm)
      =ᶠ[𝓝 z₀] ((ζ ∘ (extChartAt 𝓘(ℂ, ℂ) v).symm) ∘ g₁) := by
    filter_upwards [hevmem] with z hz
    have h1 : (extChartAt 𝓘(ℂ, ℂ) v).symm (g₁ z) = (extChartAt 𝓘(ℂ, ℂ) P).symm z := by
      rw [hg₁, Function.comp_apply, PartialEquiv.left_inv _ hz.2]
    simp only [Function.comp_apply, h1]
  have hg₁an : AnalyticAt ℂ g₁ z₀ :=
    analyticAt_coordChange P v P (mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) P) hPv
  have houtan : AnalyticAt ℂ (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) v).symm) (g₁ z₀) := by
    rw [hg₁z₀]
    exact han _ ⟨P, hP, rfl⟩
  have hg₂an : AnalyticAt ℂ g₂ (g₁ z₀) := by
    rw [hg₁z₀]
    exact analyticAt_coordChange v P P hPv (mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) P)
  have hinv : (g₂ ∘ g₁) =ᶠ[𝓝 z₀] id := by
    filter_upwards [hevmem,
      (isOpen_extChartAt_target (I := 𝓘(ℂ, ℂ)) P).eventually_mem
        ((extChartAt 𝓘(ℂ, ℂ) P).map_source (mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) P))]
      with z hz hzt
    have h1 : (extChartAt 𝓘(ℂ, ℂ) v).symm (g₁ z) = (extChartAt 𝓘(ℂ, ℂ) P).symm z := by
      rw [hg₁, Function.comp_apply, PartialEquiv.left_inv _ hz.2]
    simp only [Function.comp_apply, hg₂, h1, id_eq]
    exact (extChartAt 𝓘(ℂ, ℂ) P).right_inv hzt
  have hderiv1 : deriv (g₂ ∘ g₁) z₀ = 1 := by
    rw [Filter.EventuallyEq.deriv_eq hinv, deriv_id]
  have hcomp1 : deriv (g₂ ∘ g₁) z₀ = deriv g₂ (g₁ z₀) * deriv g₁ z₀ :=
    deriv_comp z₀ hg₂an.differentiableAt hg₁an.differentiableAt
  have hg₁ne : deriv g₁ z₀ ≠ 0 := by
    intro h0
    rw [hcomp1, h0, mul_zero] at hderiv1
    exact one_ne_zero hderiv1.symm
  refine ⟨(houtan.comp hg₁an).congr hev.symm, ?_⟩
  have hd : deriv (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) P).symm) z₀
      = deriv (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) v).symm) (g₁ z₀) * deriv g₁ z₀ := by
    rw [Filter.EventuallyEq.deriv_eq hev,
      deriv_comp z₀ houtan.differentiableAt hg₁an.differentiableAt]
  rw [hd]
  exact mul_ne_zero (by rw [hg₁z₀]; exact hder _ ⟨P, hP, rfl⟩) hg₁ne

end AlgebraicCurve.Place

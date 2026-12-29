/-
Continuity of the restriction map induced by an integral ring map of function fields.

Let `φ : F →ₐ[ℂ] F'` be an integral map of function fields of curves over `ℂ`.  On places it
induces `w ↦ w.restrictAlong φ hφ`, pulling a place of `F'` back to a place of `F`, and the
statement is that this map of place spaces is continuous — at both ends the topology is only
the abstract charted-space structure of a compact Riemann surface, so the proof reads
everything through the charts.

The chart hypothesis `hF` (resp. `hF'`) says that at every place the chart reads a nonzero
function as a meromorphic function of the place's order.  Continuity at `w₀` is proved by
contradiction: a compact set `Uᶜ` avoiding a neighbourhood of `ρ w₀` carries a cluster point `v`
of the images `ρ w`; prescribing the orders `1` at `v` and `0` at `ρ w₀` produces `f` with
`f` integral and vanishing at `v` but a unit at `ρ w₀`, and the chart readings of `f` at the two
ends contradict each other along the cluster point.

Reused, not re-proved: the along-place calculus `Place.restrictAlong`,
`Place.restrictInclusion`, `Place.restrictResidueMap_residue`,
`Place.algebraMap_residueField_eq` (`Defs/PushPull.lean`, `Defs/Correspondence.lean`); the
`restrictAlong` membership law `Place.mem_restrictAlong_iff` (`Defs/RestrictAlongAPI.lean`);
the place arithmetic `Place.mem_of_ord_nonneg`, `Place.ord_neg_of_not_mem`
(`Defs/PushPull.lean`), `Place.evalAt_of_not_mem`, `Place.evalAt_eq_zero_of_ord_pos`
(`Place/OrdCalculus.lean`), `Place.evalAt_ne_zero` (`Defs/PlaceEvaluation.lean`), the
rationality `Place.isRational_of_isCurveOver` (`Place/OrdCalculus.lean`); the charting inputs
`Place.analyticAt_evalAt_extChartAt_symm_of_mem` (`Place/ChartAnalytic.lean`) and
`Place.exists_forall_ord_eq_finset` (`Place/OrderArithmetic.lean`).

The statements are transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof bodies are the port's.

FLT provenance, pinned `aa2d8b3`:
https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AlgebraicCurve_Place_continuous_restrictAlong.lean
https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_AlgebraicCurve_Place_continuous_restrictAlong.lean

spec-pin: Theorems/Thm_AlgebraicCurve_Place_continuous_restrictAlong.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Place_continuous_restrictAlong.lean
-/
module

public import FLTForHuman.AlgebraicCurve.Defs.Correspondence
public import FLTForHuman.AlgebraicCurve.Defs.IsCurveOver
public import FLTForHuman.AlgebraicCurve.Defs.PlaceEvaluation
public import FLTForHuman.AlgebraicCurve.Defs.PushPull
public import FLTForHuman.AlgebraicCurve.Defs.RestrictAlongAPI
public import FLTForHuman.AlgebraicCurve.Place.ChartAnalytic
public import FLTForHuman.AlgebraicCurve.Place.OrdCalculus
public import FLTForHuman.AlgebraicCurve.Place.OrderArithmetic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve Filter Set
open scoped Manifold Topology

namespace AlgebraicCurve

namespace ContinuousRestrictProof

section Along

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

/-- **Evaluation at a restricted place is evaluation of the image.**  The residue of an
element `f` of `F` at `w.restrictAlong φ` is the residue of `φ f` at `w`, read through
`restrictResidueMap`; off the valuation ring both evaluations vanish. -/
theorem evalAt_restrictAlong (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (w : Place K F') (hw : w.IsRational) (hv : (w.restrictAlong φ hφ).IsRational) (f : F) :
    (w.restrictAlong φ hφ).evalAt f = w.evalAt (φ f) := by
  let : Algebra F F' := algebraAlong φ
  have : IsScalarTower K F F' := isScalarTower_along φ
  have : Algebra.IsIntegral F F' := isIntegral_along φ hφ
  change (w.restrict F).evalAt f = w.evalAt (algebraMap F F' f)
  by_cases hf : f ∈ (w.restrict F).toValuationSubring
  · have hf' : algebraMap F F' f ∈ w.toValuationSubring := hf
    apply w.algebraMap_residueField_injective
    rw [w.algebraMap_evalAt hw hf']
    have h1 : (⟨algebraMap F F' f, hf'⟩ : w.toValuationSubring) =
        Place.restrictInclusion F w ⟨f, hf⟩ := rfl
    rw [h1, ← Place.restrictResidueMap_residue, ← (w.restrict F).algebraMap_evalAt hv hf,
      ← Place.algebraMap_residueField_eq, ← IsScalarTower.algebraMap_apply]
  · have hf' : algebraMap F F' f ∉ w.toValuationSubring := hf
    rw [Place.evalAt_of_not_mem (w.restrict F) hf, Place.evalAt_of_not_mem w hf']

end Along

section Values

variable {F : Type*} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]

/-- **Evaluation of an integral element is continuous at its place.**  The chart reading of
`u` is analytic at the image of `w` because `u` is integral there, and pulling it back along
the chart gives `w' ↦ w'.evalAt u` on a neighbourhood of `w`. -/
private theorem continuousAt_evalAt
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (w : Place ℂ F) {u : F} (hu : u ∈ w.toValuationSubring) :
    ContinuousAt (fun w' : Place ℂ F => w'.evalAt u) w := by
  have hA : ContinuousAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) w).symm z) u)
      (extChartAt 𝓘(ℂ, ℂ) w w) :=
    (AlgebraicCurve.Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF w hu).continuousAt
  have hφ : ContinuousAt (extChartAt 𝓘(ℂ, ℂ) w) w := continuousAt_extChartAt w
  have hcomp : ContinuousAt
      ((fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) w).symm z) u) ∘ extChartAt 𝓘(ℂ, ℂ) w) w :=
    ContinuousAt.comp hA hφ
  refine hcomp.congr ?_
  filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℂ, ℂ)) w).mem_nhds
    (mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) w)] with w' hw'
  simp only [Function.comp_apply, (extChartAt 𝓘(ℂ, ℂ) w).left_inv hw']

end Values

end ContinuousRestrictProof

open AlgebraicCurve.ContinuousRestrictProof in

/-- **Continuity of `w ↦ w.restrictAlong φ hφ`.**  For `φ : F →ₐ[ℂ] F'` integral and both
place spaces compact charted surfaces, the restriction map on places is continuous. -/
theorem Place.continuous_restrictAlong
    (F F' : Type*) [Field F] [Algebra ℂ F] [Field F'] [Algebra ℂ F']
    [IsCurveOver ℂ F] [IsCurveOver ℂ F']
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [CompactSpace (Place ℂ F)] [T2Space (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    [TopologicalSpace (Place ℂ F')] [ChartedSpace ℂ (Place ℂ F')] [T2Space (Place ℂ F')]
    (hF' : ∀ f : F', f ≠ 0 → ∀ w : Place ℂ F',
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) w).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) w w) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) w).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) w w) = (w.ord f : WithTop ℤ))
    (φ : F →ₐ[ℂ] F') (hφ : φ.toRingHom.IsIntegral) :
    Continuous fun w : Place ℂ F' => w.restrictAlong φ hφ := by
  classical
  have hrat : ∀ v : Place ℂ F, v.IsRational := fun v => Place.isRational_of_isCurveOver v
  have hrat' : ∀ w : Place ℂ F', w.IsRational := fun w => Place.isRational_of_isCurveOver w
  set ρ : Place ℂ F' → Place ℂ F := fun w => w.restrictAlong φ hφ with hρ
  rw [continuous_iff_continuousAt]
  intro w₀
  set v₀ : Place ℂ F := ρ w₀ with hv₀
  by_contra hnot
  obtain ⟨s, hs, hfreq⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.1 hnot
  obtain ⟨U, hUs, hUo, hv₀U⟩ := mem_nhds_iff.1 hs

  have hfreqU : ∃ᶠ w in 𝓝 w₀, ρ w ∈ Uᶜ := hfreq.mono fun w hw hU => hw (hUs hU)
  obtain ⟨v, hvU, hclust⟩ :=
    (hUo.isClosed_compl.isCompact : IsCompact Uᶜ).exists_mapClusterPt_of_frequently hfreqU
  have hvne : v ≠ v₀ := fun h => hvU (h ▸ hv₀U)

  obtain ⟨f, hf0, hford⟩ := AlgebraicCurve.Place.exists_forall_ord_eq_finset ({v, v₀} : Finset _)
    (fun x => if x = v then (1 : ℤ) else 0)
  have hfv : v.ord f = 1 := by simpa using hford v (by simp)
  have hfv₀ : v₀.ord f = 0 := by simpa [hvne.symm] using hford v₀ (by simp)
  have hfvmem : f ∈ v.toValuationSubring :=
    Place.mem_of_ord_nonneg v hf0 (by rw [hfv]; exact zero_le_one)
  have hfv₀mem : f ∈ v₀.toValuationSubring := Place.mem_of_ord_nonneg v₀ hf0 (by rw [hfv₀])
  have hfvval : v.evalAt f = 0 := Place.evalAt_eq_zero_of_ord_pos v hf0 (by rw [hfv]; exact one_pos)
  have hfv₀val : v₀.evalAt f ≠ 0 := Place.evalAt_ne_zero v₀ (hrat v₀) hf0 hfv₀
  set a : ℝ := ‖v₀.evalAt f‖ with ha
  have hapos : 0 < a := norm_pos_iff.2 hfv₀val

  have hφf : φ f ∈ w₀.toValuationSubring := (Place.mem_restrictAlong_iff φ hφ w₀ f).1 hfv₀mem
  have hev : ∀ᶠ w in 𝓝 w₀, a / 2 < ‖(ρ w).evalAt f‖ := by
    have hcont : ContinuousAt (fun w : Place ℂ F' => ‖w.evalAt (φ f)‖) w₀ :=
      (continuousAt_evalAt hF' w₀ hφf).norm
    have hval : ‖w₀.evalAt (φ f)‖ = a := by
      rw [ha, hv₀, hρ]
      simp only
      rw [evalAt_restrictAlong φ hφ w₀ (hrat' w₀) (hrat _) f]
    have h1 : ∀ᶠ w in 𝓝 w₀, a / 2 < ‖w.evalAt (φ f)‖ :=
      hcont.eventually (lt_mem_nhds (by show a / 2 < ‖w₀.evalAt (φ f)‖; rw [hval]; linarith))
    filter_upwards [h1] with w hw
    rw [hρ]
    simp only
    rwa [evalAt_restrictAlong φ hφ w (hrat' w) (hrat _) f]

  have hnhd : {y : Place ℂ F | ‖y.evalAt f‖ < a / 2} ∈ 𝓝 v := by
    have hcont : ContinuousAt (fun y : Place ℂ F => ‖y.evalAt f‖) v :=
      (continuousAt_evalAt hF v hfvmem).norm
    exact hcont.eventually (gt_mem_nhds (by
      show ‖v.evalAt f‖ < a / 2
      rw [hfvval, norm_zero]; linarith))

  have hfr : ∃ᶠ w in 𝓝 w₀, ‖(ρ w).evalAt f‖ < a / 2 :=
    (mapClusterPt_iff_frequently.1 hclust) _ hnhd
  obtain ⟨w, hw1, hw2⟩ := (hfr.and_eventually hev).exists
  linarith

end AlgebraicCurve

/-
The analytic reading of a regular function in the chart at a place.

The statements are transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof bodies are
the port's. Pin source for each headline is wired below.

Pin `P2M/Sol/S_AlgebraicCurve_Place_analyticAt_evalAt_extChartAt_symm_of_mem.lean` is
carried whole, except for the three declarations the port already has, which are imported
rather than re-proved:

* `Place.evalAt_sub_algebraMap` — `AlgebraicCurve.Place.evalAt_sub_algebraMap`
  (`Place/OrdCalculus.lean`);
* `Place.ord_neg_of_not_mem` — `AlgebraicCurve.Place.ord_neg_of_not_mem`
  (`Defs/PushPull.lean`);
* `Place.isRational_of_isAlgClosed` — the port's copy of that statement is
  `AlgebraicCurve.Place.isRational_of_isCurveOver` (`Place/OrdCalculus.lean`); the pin name
  itself is already occupied, in a module outside this set, by the `RatFunc`-hypothesis form
  of the same pin subject (`AlgebraicCurve.Place.isRational_of_isAlgClosed`,
  `Place/DegreeOne.lean`).

The pin's private prelude is carried as the private helper of the headline.  The one
declaration homed here for the rest of the set is `isOpen_setOf_mem_toValuationSubring`
(public in the pin's `S_…_analyticCoord_of_agree` file, whose `-- pin:` marker it carries):
the headline and that file's `read_sub_eventuallyEq` are its two consumers.

spec-pin: Theorems/Thm_AlgebraicCurve_Place_analyticAt_evalAt_extChartAt_symm_of_mem.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Place_analyticAt_evalAt_extChartAt_symm_of_mem.lean
-/
module

public import FLTForHuman.AlgebraicCurve.Defs.Divisor
public import FLTForHuman.AlgebraicCurve.Defs.IsCurveOver
public import FLTForHuman.AlgebraicCurve.Defs.PlaceEvaluation
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import FLTForHuman.AlgebraicCurve.Place.ComplexDictionary

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve
open scoped Manifold ContDiff Topology

namespace AlgebraicCurve.Place

/-- The places at which an element is integral form an open set: the complement is
contained in the finite set of places where the element has nonzero order. -/
-- pin: isOpen_setOf_mem_toValuationSubring (P2M/Sol/S_AlgebraicCurve_Place_analyticCoord_of_agree.lean:35)
theorem isOpen_setOf_mem_toValuationSubring {F : Type*} [Field F] [Algebra ℂ F]
    [IsCurveOver ℂ F] [TopologicalSpace (Place ℂ F)] [T2Space (Place ℂ F)]
    {f : F} (hf0 : f ≠ 0) : IsOpen {P : Place ℂ F | f ∈ P.toValuationSubring} := by
  have hfin : {P : Place ℂ F | f ∉ P.toValuationSubring}.Finite :=
    ConnectedOfCharted.finite_setOf_ord_ne_zero (K := ℂ) hf0 |>.subset fun P hP =>
      (ord_neg_of_not_mem P hP).ne
  have hcl : IsClosed {P : Place ℂ F | f ∉ P.toValuationSubring} := hfin.isClosed
  have hcompl : {P : Place ℂ F | f ∈ P.toValuationSubring}
      = {P : Place ℂ F | f ∉ P.toValuationSubring}ᶜ := by
    ext P
    simp
  rw [hcompl]
  exact hcl.isOpen_compl

end AlgebraicCurve.Place

/-- **The analytic reading of an integral element.**  A function integral at a place reads,
in the chart at that place, as a function analytic at the image of the place: the reading
is meromorphic with meromorphic order `v.ord f ≥ 0`. -/
theorem AlgebraicCurve.Place.analyticAt_evalAt_extChartAt_symm_of_mem
    (F : Type*) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [T2Space (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (v : Place ℂ F) {f : F} (hf : f ∈ v.toValuationSubring) :
    AnalyticAt ℂ (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
      (extChartAt 𝓘(ℂ, ℂ) v v) := by
  have hrat : ∀ w : Place ℂ F, w.IsRational := fun w => Place.isRational_of_isCurveOver w
  obtain ⟨c, hc⟩ : ∃ c : ℂ, v.evalAt f = c := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f' : F, f - algebraMap ℂ F c = f' := ⟨_, rfl⟩
  -- the reading of `f` is the reading of `f'` shifted by `c`, near the image of `v`
  have hnear : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) v v),
      f ∈ ((extChartAt 𝓘(ℂ, ℂ) v).symm z).toValuationSubring := by
    by_cases hf0 : f = 0
    · exact Filter.Eventually.of_forall fun z => by rw [hf0]; exact zero_mem _
    have hopen := Place.isOpen_setOf_mem_toValuationSubring (F := F) (f := f) hf0
    have hmem : (extChartAt 𝓘(ℂ, ℂ) v).symm (extChartAt 𝓘(ℂ, ℂ) v v) ∈
        {w : Place ℂ F | f ∈ w.toValuationSubring} := by
      rw [extChartAt_to_inv]
      exact hf
    exact (continuousAt_extChartAt_symm v).preimage_mem_nhds (hopen.mem_nhds hmem)
  have hread : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) v v),
      Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f' =
        Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f - c :=
    hnear.mono fun z hz => by
      rw [← hf']
      exact Place.evalAt_sub_algebraMap _ (hrat _) hz c
  by_cases hf'0 : f' = 0
  · -- `f` is the constant `c`
    have hfc : f = algebraMap ℂ F c := by rwa [← hf', sub_eq_zero] at hf'0
    have hconst : (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f) =
        fun _ => c := by
      funext z
      rw [hfc]
      exact Place.evalAt_algebraMap _ c
    rw [hconst]
    exact analyticAt_const
  · -- `f'` vanishes at `v`, so its order is positive
    have hf'mem : f' ∈ v.toValuationSubring := hf' ▸ sub_mem hf (v.algebraMap_mem' c)
    have hf'eval : v.evalAt f' = 0 := by
      rw [← hf', Place.evalAt_sub_algebraMap v (hrat v) hf c, hc, sub_self]
    have hord : 0 < v.ord f' := Place.ord_pos_of_evalAt_eq_zero v (hrat v) hf'0 hf'mem hf'eval
    obtain ⟨hmero, horder⟩ := hF f' hf'0 v
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hord.le
    obtain ⟨g, hg, -, hfg⟩ := (meromorphicOrderAt_eq_int_iff hmero).1 horder
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp [hn] at hord
    have hH : AnalyticAt ℂ (fun z : ℂ => (z - extChartAt 𝓘(ℂ, ℂ) v v) ^ n * g z + c)
        (extChartAt 𝓘(ℂ, ℂ) v v) :=
      (((analyticAt_id.sub analyticAt_const).pow n).mul hg).add analyticAt_const
    refine hH.congr ?_
    have hoff : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) v v), z ≠ extChartAt 𝓘(ℂ, ℂ) v v →
        Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f' =
          (z - extChartAt 𝓘(ℂ, ℂ) v v) ^ n * g z := by
      have h := eventually_nhdsWithin_iff.1 hfg
      refine h.mono fun z hz => ?_
      intro hzc
      have h' := hz hzc
      rw [hn, zpow_natCast, smul_eq_mul] at h'
      exact h'
    filter_upwards [hoff, hread] with z hz hz'
    by_cases hne : z = extChartAt 𝓘(ℂ, ℂ) v v
    · subst hne
      rw [sub_self, zero_pow hn0, zero_mul, zero_add, extChartAt_to_inv, hc]
    · have h1 : Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f
          = (z - extChartAt 𝓘(ℂ, ℂ) v v) ^ n * g z + c := by
        have h2 := hz hne
        rw [hz'] at h2
        exact sub_eq_iff_eq_add.mp h2
      exact h1.symm

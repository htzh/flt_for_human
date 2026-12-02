/-
Primitives of a differential along a path: one exists for a regular differential, and one exists when every order of the differential is nonnegative.

The statements are transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof bodies are
the port's. Pin source for each headline is wired below.

The two pin `S_` files
(`S_AlgebraicCurve_exists_isPrimitiveAlong_of_mem_regularDifferentials`,
`…_of_forall_ordDifferential_nonneg`) carry a **common prelude** — the place
calculus, the chart-reading analyticity lemmas, the germ model of the chart
reading, the glue argument on `[0,1]` and the local primitive — that is word for
word the same in the two files; it is carried once here.  The second headline is
the first's generalisation: `exists_isPrimNear` is stated with the pointwise
integrality hypothesis `(c t).differentialCoeff η ∈ (c t).toValuationSubring`,
which the regular case derives from `η ∈ regularDifferentials ℂ F`.  The
second pin file's `exists_isPrimNear` already has that shape, so the one
statement serves both.

The prelude is `private` throughout.  Where the port already homes a name it is
imported, not re-proved: `Place.mem_of_ord_nonneg` (`Defs/PushPull.lean`),
`Place.ord_neg_of_not_mem` (`Defs/PushPull.lean`), `Place.evalAt_mul`
(`Defs/PlaceEvaluation.lean`), `Place.evalAt_add` (`Defs/PlaceCalculus.lean`),
`Place.evalAt_algebraMap`, `Place.evalAt_one`, `Place.evalAt_zero`,
`Place.differentialCoeff_smul_dCoord`/`_unique`/`_eq_D_dCoordFn`
(`Defs/CanonicalDivisor.lean`), `Place.ord_nonneg_of_mem` and the order
calculus of `Place/OrdCalculus.lean`, `Place.isRational_of_isCurveOver`
(`Place/OrdCalculus.lean`) — the pin's `isRational_of_isAlgClosed` is **not**
declared here, because that pin name is taken in the port by the `RatFunc` form
of the same subject (`Place/DegreeOne.lean`) — and
`Place.analyticAt_evalAt_extChartAt_symm_of_mem` (`Place/ChartAnalytic.lean`).
Only the three place lemmas the port does not have — `finite_setOf_not_mem`,
`dCoordFn_mem`, `differentialCoeff_mem` — are proved here, and they are
`private`, so this module adds no public statement beyond the two headlines.
`PrimitiveAlongProof.ChartCompatible` is also public: it is the pin's chart-hypothesis and the one
home of it (`PeriodLatticeSpan.lean`'s `SpanRealProof` uses this definition rather than a copy).

`v4.33 → v4.34` renames absorbed in the bodies: `if_pos`/`if_neg` →
`ite_eq_left`/`ite_eq_right`, `Set.mem_setOf_eq` → `Set.mem_ofPred_eq`,
`Set.mem_diff`/`Set.diff_subset` → `Set.mem_sdiff`/`Set.sdiff_subset`.  The
pin's `p2m_open`/`p2m_export` scaffolding is dropped (it only re-aliased
`AlgebraicCurve` names, which resolve directly here).

spec-pin: Theorems/Thm_AlgebraicCurve_exists_isPrimitiveAlong_of_mem_regularDifferentials.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_exists_isPrimitiveAlong_of_mem_regularDifferentials.lean
spec-pin: Theorems/Thm_AlgebraicCurve_exists_isPrimitiveAlong_of_forall_ordDifferential_nonneg.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_exists_isPrimitiveAlong_of_forall_ordDifferential_nonneg.lean
-/

import FLTForHuman.AlgebraicCurve.Canonical.DCoordGenerates
import FLTForHuman.AlgebraicCurve.Defs.CanonicalDivisor
import FLTForHuman.AlgebraicCurve.Defs.ComplexLineIntegral
import FLTForHuman.AlgebraicCurve.Defs.Divisor
import FLTForHuman.AlgebraicCurve.Defs.IsCurveOver
import FLTForHuman.AlgebraicCurve.Defs.PlaceEvaluation
import FLTForHuman.AlgebraicCurve.Defs.RegularDifferentials
import FLTForHuman.AlgebraicCurve.IsCurveOver.EssFiniteType
import FLTForHuman.AlgebraicCurve.Place.ChartAnalytic
import FLTForHuman.AlgebraicCurve.Place.OrdCalculus
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Path

set_option autoImplicit false

noncomputable section

open AlgebraicCurve Filter Set
open scoped Manifold ContDiff Topology

namespace AlgebraicCurve

namespace PrimitiveAlongProof

/-! ## The place calculus behind the two headlines -/

section Algebra

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- A nonzero element has nonzero order at only finitely many places, read off the
principal divisor it generates. -/
private theorem finite_setOf_not_mem [HasPrincipalDivisors K F] {f : F} (hf0 : f ≠ 0) :
    {w : Place K F | f ∉ w.toValuationSubring}.Finite := by
  obtain ⟨D, hD, -⟩ := HasPrincipalDivisors.exists_divisor (K := K) f hf0
  refine (D.support.finite_toSet).subset fun w hw => ?_
  have h := Place.ord_neg_of_not_mem w hw
  rw [← hD w] at h
  simpa [Finsupp.mem_support_iff] using h.ne

/-- The coordinate `dCoordFn` used to read differentials is integral at its own place. -/
private theorem dCoordFn_mem (v : Place K F) : v.dCoordFn ∈ v.toValuationSubring := by
  have hne : v.dCoordFn ≠ 0 := by
    intro h
    have h1 := Place.ord_dCoordFn v
    rw [h, v.ord_zero] at h1
    exact one_ne_zero h1.symm
  exact Place.mem_of_ord_nonneg v hne (by rw [Place.ord_dCoordFn]; norm_num)

/-- The coefficient of a regular differential is integral at every place. Public: it is the regularity
input of the primitive-existence rows below (`differentialCoeff_mem hη (c t)`), and the same pin lemma
appears in the `Place` prelude. -/
theorem differentialCoeff_mem [Nontrivial (Ω[F⁄K])] {η : Ω[F⁄K]}
    (hη : η ∈ regularDifferentials K F) (v : Place K F) [v.DCoordGenerates] :
    v.differentialCoeff η ∈ v.toValuationSubring := by
  obtain ⟨f, hf, hfeq⟩ := mem_regularDifferentials_iff.1 hη v
  rw [v.differentialCoeff_unique hfeq]
  exact hf

end Algebra

section Surface

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

/-- The chart at a place. -/
private abbrev φ (v : Place ℂ F) : PartialEquiv (Place ℂ F) ℂ := extChartAt 𝓘(ℂ, ℂ) v

/-- The image of a place in its own chart. -/
private abbrev ctr (v : Place ℂ F) : ℂ := extChartAt 𝓘(ℂ, ℂ) v v

/-- The hypothesis that the chart at a place reads a function as a meromorphic
function of the place's order.  Public: this is the one home of the hypothesis; the pin states it
in both `S_` files, and `SpanRealProof` (`PeriodLatticeSpan.lean`) uses this definition instead of
carrying a second copy. -/
def ChartCompatible (F : Type*) [Field F] [Algebra ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] : Prop :=
  ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
    MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
        (extChartAt 𝓘(ℂ, ℂ) v v) ∧
    meromorphicOrderAt
        (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
        (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ)

variable [IsCurveOver ℂ F]

omit [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] in
/-- Every place of a curve over `ℂ` has residue field `ℂ`. -/
private theorem isRational (w : Place ℂ F) : w.IsRational := Place.isRational_of_isCurveOver w

variable [T2Space (Place ℂ F)]

omit [ChartedSpace ℂ (Place ℂ F)] in
/-- The places where an element is integral form an open set. -/
private theorem isOpen_setOf_mem (f : F) :
    IsOpen {w : Place ℂ F | f ∈ w.toValuationSubring} := by
  by_cases hf0 : f = 0
  · have huniv : {w : Place ℂ F | f ∈ w.toValuationSubring} = univ :=
      eq_univ_of_forall fun w => by
        rw [hf0]
        exact zero_mem w.toValuationSubring
    rw [huniv]
    exact isOpen_univ
  · have h := (finite_setOf_not_mem (K := ℂ) hf0).isClosed.isOpen_compl
    convert h using 1
    ext w
    simp

omit [ChartedSpace ℂ (Place ℂ F)] in
/-- Integrality is a neighbourhood condition. -/
private theorem eventually_mem_nhds {f : F} {u : Place ℂ F} (hf : f ∈ u.toValuationSubring) :
    ∀ᶠ w in 𝓝 u, f ∈ w.toValuationSubring :=
  (isOpen_setOf_mem f).mem_nhds hf

/-- Integrality holds at every place read off a punctured neighbourhood of the image of
`w` in the chart at `w`; the possible exception is `w` itself, which is cut out. -/
private theorem eventually_mem_punctured (f : F) (w : Place ℂ F) :
    ∀ᶠ z in 𝓝[≠] (ctr w), f ∈ ((φ w).symm z).toValuationSubring := by
  have hopen : IsOpen ({u : Place ℂ F | f ∈ u.toValuationSubring} ∪ {w}) := by
    by_cases hf0 : f = 0
    · have huniv : ({u : Place ℂ F | f ∈ u.toValuationSubring} ∪ {w}) = univ :=
        eq_univ_of_forall fun u => Or.inl (by
          rw [hf0]
          exact zero_mem u.toValuationSubring)
      rw [huniv]
      exact isOpen_univ
    have hfin : ({u : Place ℂ F | f ∉ u.toValuationSubring} \ {w}).Finite :=
      (finite_setOf_not_mem (K := ℂ) hf0).subset sdiff_subset
    have h := hfin.isClosed.isOpen_compl
    convert h using 1
    ext u
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_compl_iff,
      Set.mem_sdiff]
    tauto
  have hmem : (φ w).symm (ctr w) ∈ ({u : Place ℂ F | f ∈ u.toValuationSubring} ∪ {w}) := by
    rw [extChartAt_to_inv]
    exact Or.inr rfl
  have h1 : ∀ᶠ z in 𝓝 (ctr w),
      (φ w).symm z ∈ ({u : Place ℂ F | f ∈ u.toValuationSubring} ∪ {w}) :=
    (continuousAt_extChartAt_symm w).preimage_mem_nhds (hopen.mem_nhds hmem)
  have h2 : ∀ᶠ z in 𝓝 (ctr w), z ∈ (φ w).target := extChartAt_target_mem_nhds w
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h1, h2] with z hz hzt hne
  rcases hz with h | h
  · exact h
  · exfalso
    apply hne
    have hz' : φ w ((φ w).symm z) = z := (φ w).right_inv hzt
    rw [Set.mem_singleton_iff] at h
    rw [Set.mem_singleton_iff, ← hz', h]

/-- A punctured eventual statement propagates to the neighbourhood of every point of the
punctured neighbourhood. -/
private theorem eventually_eventually_of_punctured {c : ℂ} {P : ℂ → Prop}
    (h : ∀ᶠ z in 𝓝[≠] c, P z) : ∀ᶠ z in 𝓝[≠] c, ∀ᶠ z' in 𝓝 z, P z' := by
  rw [eventually_nhdsWithin_iff] at h ⊢
  filter_upwards [h.eventually_nhds] with z hz hne
  have hne' : ∀ᶠ z' in 𝓝 z, z' ≠ c := isOpen_compl_singleton.mem_nhds hne
  filter_upwards [hz, hne'] with z' h1 h2
  exact h1 h2

/-- The chart reading of an integral element is analytic at the image of its place. -/
private theorem analyticAt_chartRead_center (hF : ChartCompatible F) (v : Place ℂ F) {f : F}
    (hf : f ∈ v.toValuationSubring) : AnalyticAt ℂ (v.chartRead f) (ctr v) :=
  Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF v hf

variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

omit [IsCurveOver ℂ F] [T2Space (Place ℂ F)] in
/-- The change of charts is analytic, being the transition map of the `C^ω` atlas. -/
private theorem analyticAt_transition (u v : Place ℂ F) {y : ℂ} (hy : y ∈ (φ v).target)
    (hu : (φ v).symm y ∈ (φ u).source) : AnalyticAt ℂ (φ u ∘ (φ v).symm) y := by
  have hcd := contDiffOn_ext_coord_change (I := 𝓘(ℂ, ℂ)) (n := ω) u v
  have hsrc : ((φ v).symm ≫ φ u).source ∈ 𝓝 y := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    refine Filter.inter_mem (extChartAt_target_mem_nhds' hy) ?_
    exact (continuousAt_extChartAt_symm'' hy).preimage_mem_nhds (extChartAt_source_mem_nhds' hu)
  exact (hcd.contDiffAt hsrc).analyticAt

omit [IsCurveOver ℂ F] [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
/-- The chart readings in two charts agree on the nose where both are defined. -/
private theorem chartRead_eq_comp {u v : Place ℂ F} (f : F) {z : ℂ}
    (hz : (φ v).symm z ∈ (φ u).source) :
    v.chartRead f z = u.chartRead f (φ u ((φ v).symm z)) := by
  simp only [Place.chartRead_apply]
  rw [(φ u).left_inv hz]

omit [IsCurveOver ℂ F] [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
/-- The source of a chart is a neighbourhood of the image of any of its points. -/
private theorem eventually_symm_mem_source {u v : Place ℂ F} {y : ℂ} (hy : y ∈ (φ v).target)
    (hu : (φ v).symm y ∈ (φ u).source) : ∀ᶠ z in 𝓝 y, (φ v).symm z ∈ (φ u).source :=
  (continuousAt_extChartAt_symm'' hy).preimage_mem_nhds (extChartAt_source_mem_nhds' hu)

/-- The chart reading of an integral element is analytic at the image of any place in the
chart's source. -/
private theorem analyticAt_chartRead (hF : ChartCompatible F) {u v : Place ℂ F}
    (hu : u ∈ (φ v).source) {f : F} (hf : f ∈ u.toValuationSubring) :
    AnalyticAt ℂ (v.chartRead f) (φ v u) := by
  have hy : φ v u ∈ (φ v).target := (φ v).map_source hu
  have hu' : (φ v).symm (φ v u) ∈ (φ u).source := by
    rw [(φ v).left_inv hu]
    exact mem_extChartAt_source u
  have h1 : AnalyticAt ℂ (u.chartRead f) ((φ u ∘ (φ v).symm) (φ v u)) := by
    have hcoe : (φ u ∘ (φ v).symm) (φ v u) = ctr u := by
      simp only [Function.comp_apply]
      rw [(φ v).left_inv hu]
    rw [hcoe]
    exact analyticAt_chartRead_center hF u hf
  have h2 := h1.comp (analyticAt_transition u v hy hu')
  refine h2.congr ?_
  filter_upwards [eventually_symm_mem_source hy hu'] with z hz
  exact (chartRead_eq_comp f hz).symm

/-- The chart reading of an element integral at the point read is analytic there. -/
private theorem analyticAt_chartRead' (hF : ChartCompatible F) (w : Place ℂ F) {z : ℂ}
    (hz : z ∈ (φ w).target) {f : F} (hf : f ∈ ((φ w).symm z).toValuationSubring) :
    AnalyticAt ℂ (w.chartRead f) z := by
  have h := analyticAt_chartRead hF ((φ w).map_target hz) hf
  rwa [(φ w).right_inv hz] at h

end Surface

/-! ## Two primitives with the same derivative differ by a constant -/

section Uniqueness

/-- Two functions with the same derivative near a point differ by a constant there. -/
private theorem eventually_sub_eq_of_hasDerivAt {Φ₁ Φ₂ h : ℂ → ℂ} {z₀ : ℂ}
    (h₁ : ∀ᶠ z in 𝓝 z₀, HasDerivAt Φ₁ (h z) z) (h₂ : ∀ᶠ z in 𝓝 z₀, HasDerivAt Φ₂ (h z) z) :
    ∀ᶠ z in 𝓝 z₀, Φ₁ z - Φ₂ z = Φ₁ z₀ - Φ₂ z₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (h₁.and h₂)
  filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
  have key := (convex_ball z₀ r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => Φ₁ z - Φ₂ z) (f' := fun _ => (0 : ℂ)) (C := 0)
    (fun x hx => ((hball hx).1.sub (hball hx).2).hasDerivWithinAt.congr_deriv (sub_self _))
    (fun x _ => by simp) (Metric.mem_ball_self hr) hz
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at key
  exact key

/-- An eventual equality off a point extends to the point when both sides are continuous. -/
private theorem eventuallyEq_nhds_of_punctured {f g : ℂ → ℂ} {c : ℂ} (h : f =ᶠ[𝓝[≠] c] g)
    (hf : ContinuousAt f c) (hg : ContinuousAt g c) : f =ᶠ[𝓝 c] g := by
  have hfc : f c = g c := by
    have h1 : Tendsto f (𝓝[≠] c) (𝓝 (f c)) := hf.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto g (𝓝[≠] c) (𝓝 (g c)) := hg.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (h1.congr' h) h2
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff] at h
  filter_upwards [h] with z hz
  by_cases hzc : z = c
  · rw [hzc, hfc]
  · exact hz hzc

end Uniqueness

/-! ## The chart reading as a derivation into the germ of functions at a place -/

section Derivation

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

/-- The punctured neighbourhood of the image of a place, as a filter. -/
private abbrev pf (w : Place ℂ F) : Filter ℂ := 𝓝[≠] (ctr w)

private theorem chartRead_algebraMap (w : Place ℂ F) (a : ℂ) :
    w.chartRead (algebraMap ℂ F a) = fun _ => a :=
  funext fun _ => Place.evalAt_algebraMap _ a

private theorem chartRead_one (w : Place ℂ F) : w.chartRead (1 : F) = 1 :=
  funext fun _ => Place.evalAt_one _

private theorem chartRead_zero (w : Place ℂ F) : w.chartRead (0 : F) = 0 :=
  funext fun _ => Place.evalAt_zero _

variable [IsCurveOver ℂ F] [T2Space (Place ℂ F)]

private theorem chartRead_mul (w : Place ℂ F) (f g : F) :
    w.chartRead (f * g) =ᶠ[pf w] w.chartRead f * w.chartRead g := by
  filter_upwards [eventually_mem_punctured f w, eventually_mem_punctured g w] with z hf hg
  exact Place.evalAt_mul _ (isRational _) hf hg

private theorem chartRead_add (w : Place ℂ F) (f g : F) :
    w.chartRead (f + g) =ᶠ[pf w] w.chartRead f + w.chartRead g := by
  filter_upwards [eventually_mem_punctured f w, eventually_mem_punctured g w] with z hf hg
  exact Place.evalAt_add _ (isRational _) hf hg

/-- The chart reading as a ring homomorphism into the germ of functions at the place. -/
private def readHom (w : Place ℂ F) : F →+* Germ (pf w) ℂ where
  toFun f := ((w.chartRead f : ℂ → ℂ) : Germ (pf w) ℂ)
  map_one' := by rw [chartRead_one, Germ.coe_one]
  map_mul' f g := by
    rw [← Germ.coe_mul]
    exact Germ.coe_eq.2 (chartRead_mul w f g)
  map_zero' := by rw [chartRead_zero, Germ.coe_zero]
  map_add' f g := by
    rw [← Germ.coe_add]
    exact Germ.coe_eq.2 (chartRead_add w f g)

private theorem readHom_apply (w : Place ℂ F) (f : F) :
    readHom w f = ((w.chartRead f : ℂ → ℂ) : Germ (pf w) ℂ) := rfl

private instance germAlgebra (w : Place ℂ F) : Algebra F (Germ (pf w) ℂ) := (readHom w).toAlgebra

private theorem smul_def' (w : Place ℂ F) (f : F) (m : Germ (pf w) ℂ) :
    f • m = readHom w f * m := rfl

private instance isScalarTower_germ (w : Place ℂ F) : IsScalarTower ℂ F (Germ (pf w) ℂ) :=
  IsScalarTower.of_algebraMap_smul fun a m => Germ.inductionOn m fun x => by
    rw [smul_def', readHom_apply, chartRead_algebraMap, ← Germ.coe_mul, ← Germ.coe_smul]
    exact Germ.coe_eq.2 (Filter.Eventually.of_forall fun z => by simp [smul_eq_mul])

variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

omit [IsCurveOver ℂ F] [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
private theorem eventually_target (w : Place ℂ F) : ∀ᶠ z in pf w, z ∈ (φ w).target :=
  mem_nhdsWithin_of_mem_nhds (extChartAt_target_mem_nhds w)

private theorem eventually_differentiableAt (hF : ChartCompatible F) (w : Place ℂ F) (f : F) :
    ∀ᶠ z in pf w, DifferentiableAt ℂ (w.chartRead f) z := by
  filter_upwards [eventually_target w, eventually_mem_punctured f w] with z hz hf
  exact (analyticAt_chartRead' hF w hz hf).differentiableAt

private theorem deriv_chartRead_add (hF : ChartCompatible F) (w : Place ℂ F) (f g : F) :
    deriv (w.chartRead (f + g)) =ᶠ[pf w] deriv (w.chartRead f) + deriv (w.chartRead g) := by
  filter_upwards [eventually_eventually_of_punctured (chartRead_add w f g),
    eventually_differentiableAt hF w f, eventually_differentiableAt hF w g] with z heq hf hg
  rw [Filter.EventuallyEq.deriv_eq heq, Pi.add_apply]
  exact deriv_add hf hg

private theorem deriv_chartRead_mul (hF : ChartCompatible F) (w : Place ℂ F) (f g : F) :
    deriv (w.chartRead (f * g)) =ᶠ[pf w]
      deriv (w.chartRead f) * w.chartRead g + w.chartRead f * deriv (w.chartRead g) := by
  filter_upwards [eventually_eventually_of_punctured (chartRead_mul w f g),
    eventually_differentiableAt hF w f, eventually_differentiableAt hF w g] with z heq hf hg
  rw [Filter.EventuallyEq.deriv_eq heq, Pi.add_apply, Pi.mul_apply, Pi.mul_apply]
  exact deriv_mul hf hg

private theorem deriv_chartRead_smul (hF : ChartCompatible F) (w : Place ℂ F) (a : ℂ) (f : F) :
    deriv (w.chartRead (a • f)) =ᶠ[pf w] a • deriv (w.chartRead f) := by
  rw [Algebra.smul_def]
  filter_upwards [deriv_chartRead_mul hF w (algebraMap ℂ F a) f] with z hz
  rw [hz, chartRead_algebraMap]
  simp

omit [IsCurveOver ℂ F] [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
private theorem deriv_chartRead_one (w : Place ℂ F) : deriv (w.chartRead (1 : F)) = 0 := by
  rw [chartRead_one]
  funext z
  exact deriv_const z 1

/-- `deriv ∘ chartRead`, as a derivation of the function field into the germ. -/
private def readDeriv (hF : ChartCompatible F) (w : Place ℂ F) : Derivation ℂ F (Germ (pf w) ℂ) where
  toFun f := ((deriv (w.chartRead f) : ℂ → ℂ) : Germ (pf w) ℂ)
  map_add' f g := by
    rw [← Germ.coe_add]
    exact Germ.coe_eq.2 (deriv_chartRead_add hF w f g)
  map_smul' a f := by
    rw [RingHom.id_apply, ← Germ.coe_smul]
    exact Germ.coe_eq.2 (deriv_chartRead_smul hF w a f)
  map_one_eq_zero' := by
    show ((deriv (w.chartRead (1 : F)) : ℂ → ℂ) : Germ (pf w) ℂ) = 0
    rw [deriv_chartRead_one, Germ.coe_zero]
  leibniz' f g := by
    show ((deriv (w.chartRead (f * g)) : ℂ → ℂ) : Germ (pf w) ℂ) =
      f • ((deriv (w.chartRead g) : ℂ → ℂ) : Germ (pf w) ℂ) +
        g • ((deriv (w.chartRead f) : ℂ → ℂ) : Germ (pf w) ℂ)
    rw [smul_def', smul_def', readHom_apply, readHom_apply, ← Germ.coe_mul, ← Germ.coe_mul,
      ← Germ.coe_add]
    refine Germ.coe_eq.2 ?_
    filter_upwards [deriv_chartRead_mul hF w f g] with z hz
    rw [hz]
    simp only [Pi.add_apply, Pi.mul_apply]
    ring

private theorem readDeriv_apply (hF : ChartCompatible F) (w : Place ℂ F) (f : F) :
    readDeriv hF w f = ((deriv (w.chartRead f) : ℂ → ℂ) : Germ (pf w) ℂ) := rfl

private theorem lift_smul_D (hF : ChartCompatible F) (w : Place ℂ F) (h g : F) :
    (readDeriv hF w).liftKaehlerDifferential (h • KaehlerDifferential.D ℂ F g) =
      ((w.chartRead h * deriv (w.chartRead g) : ℂ → ℂ) : Germ (pf w) ℂ) := by
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, readDeriv_apply,
    smul_def', readHom_apply, Germ.coe_mul]

/-- The reading of a differential does not depend on the generating coordinate used to
write it, in the punctured germ. -/
private theorem readDifferential_eventuallyEq_pf (hF : ChartCompatible F) (w v : Place ℂ F)
    [w.DCoordGenerates] [v.DCoordGenerates] (η : Ω[F⁄ℂ]) :
    w.readDifferential η =ᶠ[pf w]
      w.chartRead (v.differentialCoeff η) * deriv (w.chartRead v.dCoordFn) := by
  have h1 : η = w.differentialCoeff η • KaehlerDifferential.D ℂ F w.dCoordFn := by
    rw [← w.dCoord_eq_D_dCoordFn, w.differentialCoeff_smul_dCoord]
  have h2 : η = v.differentialCoeff η • KaehlerDifferential.D ℂ F v.dCoordFn := by
    rw [← v.dCoord_eq_D_dCoordFn, v.differentialCoeff_smul_dCoord]
  have e1 := lift_smul_D hF w (w.differentialCoeff η) w.dCoordFn
  have e2 := lift_smul_D hF w (v.differentialCoeff η) v.dCoordFn
  rw [← h1] at e1
  rw [← h2] at e2
  exact Germ.coe_eq.1 (e1.symm.trans e2)

omit [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
/-- The reading of a differential with integral coefficient is analytic at the image of
the place. -/
private theorem analyticAt_readDifferential (hF : ChartCompatible F) (w : Place ℂ F) {η : Ω[F⁄ℂ]}
    (hh : w.differentialCoeff η ∈ w.toValuationSubring) :
    AnalyticAt ℂ (w.readDifferential η) (ctr w) :=
  (analyticAt_chartRead_center hF w hh).mul (analyticAt_chartRead_center hF w (dCoordFn_mem w)).deriv

private theorem readDifferential_eventuallyEq (hF : ChartCompatible F) (w v : Place ℂ F)
    [w.DCoordGenerates] [v.DCoordGenerates] {η : Ω[F⁄ℂ]}
    (hhw : w.differentialCoeff η ∈ w.toValuationSubring)
    (hh : v.differentialCoeff η ∈ w.toValuationSubring)
    (hπ : v.dCoordFn ∈ w.toValuationSubring) :
    w.readDifferential η =ᶠ[𝓝 (ctr w)]
      w.chartRead (v.differentialCoeff η) * deriv (w.chartRead v.dCoordFn) :=
  eventuallyEq_nhds_of_punctured (readDifferential_eventuallyEq_pf hF w v η)
    (analyticAt_readDifferential hF w hhw).continuousAt
    ((analyticAt_chartRead_center hF w hh).mul
      (analyticAt_chartRead_center hF w hπ).deriv).continuousAt

/-- The chain rule for the reading of a differential across a change of charts. -/
private theorem readDifferential_change (hF : ChartCompatible F) {v w : Place ℂ F}
    [w.DCoordGenerates] [v.DCoordGenerates] {η : Ω[F⁄ℂ]} (hw : w ∈ (φ v).source)
    (hhw : w.differentialCoeff η ∈ w.toValuationSubring)
    (hh : v.differentialCoeff η ∈ w.toValuationSubring)
    (hπ : v.dCoordFn ∈ w.toValuationSubring) :
    w.readDifferential η =ᶠ[𝓝 (ctr w)] fun z =>
      v.readDifferential η (φ v ((φ w).symm z)) * deriv (φ v ∘ (φ w).symm) z := by
  refine (readDifferential_eventuallyEq hF w v hhw hh hπ).trans ?_
  have hw' : (φ w).symm (ctr w) ∈ (φ v).source := by rw [extChartAt_to_inv]; exact hw
  have hsrc : ∀ᶠ z in 𝓝 (ctr w), (φ w).symm z ∈ (φ v).source :=
    eventually_symm_mem_source (mem_extChartAt_target w) hw'
  have hπ' : ∀ᶠ z in 𝓝 (ctr w), v.dCoordFn ∈ ((φ w).symm z).toValuationSubring := by
    have hmem : (φ w).symm (ctr w) ∈ {u : Place ℂ F | v.dCoordFn ∈ u.toValuationSubring} := by
      rw [Set.mem_ofPred_eq, extChartAt_to_inv]; exact hπ
    exact (continuousAt_extChartAt_symm w).preimage_mem_nhds
      ((isOpen_setOf_mem v.dCoordFn).mem_nhds hmem)
  have htgt : ∀ᶠ z in 𝓝 (ctr w), z ∈ (φ w).target := extChartAt_target_mem_nhds w
  filter_upwards [hsrc, hπ'.eventually_nhds, htgt, hsrc.eventually_nhds] with z hz hπz hzt hsz
  have hcomp : w.chartRead v.dCoordFn =ᶠ[𝓝 z] (v.chartRead v.dCoordFn ∘ (φ v ∘ (φ w).symm)) := by
    filter_upwards [hsz] with z' hz'
    exact chartRead_eq_comp v.dCoordFn hz'
  have hτ : AnalyticAt ℂ (φ v ∘ (φ w).symm) z := analyticAt_transition v w hzt hz
  have hread : DifferentiableAt ℂ (v.chartRead v.dCoordFn) ((φ v ∘ (φ w).symm) z) :=
    (analyticAt_chartRead hF hz hπz.self_of_nhds).differentiableAt
  have hderiv : deriv (w.chartRead v.dCoordFn) z =
      deriv (v.chartRead v.dCoordFn) ((φ v ∘ (φ w).symm) z) * deriv (φ v ∘ (φ w).symm) z := by
    rw [hcomp.deriv_eq]
    exact (hread.hasDerivAt.comp z hτ.differentiableAt.hasDerivAt).deriv
  rw [Pi.mul_apply, hderiv, chartRead_eq_comp (v.differentialCoeff η) hz]
  simp only [Function.comp_apply, Place.readDifferential_apply]
  ring

end Derivation

/-! ## Glue on the parameter interval -/

section Glue

variable (R : ℝ → ℂ → ℂ) (k : ℝ → ℝ → ℂ)

/-- `G` is a primitive of the differential `R t₀` read in the chart `k t₀`. -/
private def IsPrimNear (G : ℝ → ℂ) (t₀ : ℝ) : Prop :=
  ∃ Φ : ℂ → ℂ, (∀ᶠ z in 𝓝 (k t₀ t₀), HasDerivAt Φ (R t₀ z) z) ∧ ∀ᶠ t in 𝓝 t₀, G t = Φ (k t₀ t)

/-- `G` is a primitive along the parameter set `S`. -/
private def IsPrimOn (G : ℝ → ℂ) (S : Set ℝ) : Prop :=
  ∀ t₀ ∈ S, ∃ Φ : ℂ → ℂ, (∀ᶠ z in 𝓝 (k t₀ t₀), HasDerivAt Φ (R t₀ z) z) ∧
    ∀ᶠ t in 𝓝 t₀, t ∈ S → G t = Φ (k t₀ t)

variable {R k}

private theorem IsPrimOn.mono {G : ℝ → ℂ} {S S' : Set ℝ} (h : IsPrimOn R k G S) (hS : S' ⊆ S) :
    IsPrimOn R k G S' := fun t₀ ht₀ => by
  obtain ⟨Φ, hΦ, hG⟩ := h t₀ (hS ht₀)
  exact ⟨Φ, hΦ, hG.mono fun t ht hts => ht (hS hts)⟩

private theorem isPrimOn_of_isPrimNear {G : ℝ → ℂ} {S : Set ℝ}
    (h : ∀ t₀ ∈ S, IsPrimNear R k G t₀) : IsPrimOn R k G S := fun t₀ ht₀ => by
  obtain ⟨Φ, hΦ, hG⟩ := h t₀ ht₀
  exact ⟨Φ, hΦ, hG.mono fun t ht _ => ht⟩

/-- Extend a primitive on `[0,a]` by a primitive on `[a,b]`, correcting by the constant
that makes the two agree at `a`. -/
private theorem IsPrimOn.extend {G G' : ℝ → ℂ} {a b : ℝ} (hk : ∀ t₀, ContinuousAt (k t₀) t₀)
    (hG : IsPrimOn R k G (Icc 0 a)) (hG' : ∀ t₀ ∈ Icc a b, IsPrimNear R k G' t₀)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IsPrimOn R k (fun t => if t ≤ a then G t else G' t + (G a - G' a)) (Icc 0 b) := by
  intro t₀ ht₀
  rcases eq_or_ne t₀ a with heq | hne
  · rw [heq]
    obtain ⟨Φ₁, hΦ₁, hG₁⟩ := hG a ⟨ha, le_rfl⟩
    obtain ⟨Φ₂, hΦ₂, hG₂⟩ := hG' a ⟨le_rfl, hab⟩
    refine ⟨Φ₁, hΦ₁, ?_⟩
    have hsub : ∀ᶠ t in 𝓝 a, Φ₁ (k a t) - Φ₂ (k a t) = Φ₁ (k a a) - Φ₂ (k a a) :=
      Filter.Tendsto.eventually (hk a) (eventually_sub_eq_of_hasDerivAt hΦ₁ hΦ₂)
    have h1 : G a = Φ₁ (k a a) := hG₁.self_of_nhds ⟨ha, le_rfl⟩
    have h2 : G' a = Φ₂ (k a a) := hG₂.self_of_nhds
    filter_upwards [hG₁, hG₂, hsub] with t ht1 ht2 hts htmem
    by_cases hta : t ≤ a
    · rw [ite_eq_left hta]
      exact ht1 ⟨htmem.1, hta⟩
    · rw [ite_eq_right hta, ht2, h1, h2]
      linear_combination (-1 : ℂ) * hts
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨Φ, hΦ, hGt⟩ := hG t₀ ⟨ht₀.1, hlt.le⟩
    refine ⟨Φ, hΦ, ?_⟩
    filter_upwards [hGt, Iio_mem_nhds hlt] with t ht htlt hts
    rw [ite_eq_left (le_of_lt htlt)]
    exact ht ⟨hts.1, le_of_lt htlt⟩
  · obtain ⟨Φ, hΦ, hGt⟩ := hG' t₀ ⟨hgt.le, ht₀.2⟩
    refine ⟨fun z => Φ z + (G a - G' a), hΦ.mono fun z hz => hz.add_const _, ?_⟩
    filter_upwards [hGt, Ioi_mem_nhds hgt] with t ht htgt _
    rw [ite_eq_right (not_le.2 htgt), ht]

/-- A locally defined primitive exists everywhere; compactness of `[0,1]` and a Lebesgue
number turn it into a global one. -/
private theorem exists_isPrimOn_Icc (hk : ∀ t₀, ContinuousAt (k t₀) t₀)
    (hloc : ∀ s : ℝ, ∃ G : ℝ → ℂ, ∀ᶠ t₀ in 𝓝 s, IsPrimNear R k G t₀) :
    ∃ G : ℝ → ℂ, IsPrimOn R k G (Icc 0 1) := by
  choose G hG using hloc
  have hε : ∀ s : ℝ, ∃ ε > 0, ∀ t₀ ∈ Metric.ball s ε, IsPrimNear R k (G s) t₀ := fun s =>
    Metric.eventually_nhds_iff_ball.1 (hG s)
  choose ε hε0 hεG using hε
  obtain ⟨δ, hδ0, hδ⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (c := fun s => Metric.ball s (ε s)) (fun _ => Metric.isOpen_ball)
    (fun s _ => mem_iUnion.2 ⟨s, Metric.mem_ball_self (hε0 s)⟩)
  have key : ∀ x ∈ Icc (0 : ℝ) 1, ∃ G₀ : ℝ → ℂ, ∀ t₀ ∈ Metric.ball x δ, IsPrimNear R k G₀ t₀ := by
    intro x hx
    obtain ⟨i, hi⟩ := hδ x hx
    exact ⟨G i, fun t₀ ht₀ => hεG i t₀ (hi ht₀)⟩
  set d : ℝ := δ / 2 with hd
  have hd0 : 0 < d := by positivity
  have step : ∀ n : ℕ, (n : ℝ) * d ≤ 1 →
      ∃ G₀ : ℝ → ℂ, IsPrimOn R k G₀ (Icc 0 (((n : ℝ) + 1) * d)) := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨G₀, hG₀⟩ := key 0 ⟨le_rfl, zero_le_one⟩
      refine ⟨G₀, isPrimOn_of_isPrimNear fun t₀ ht₀ => hG₀ t₀ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht₀.1]
      have h2 := ht₀.2
      simp only [Nat.cast_zero, zero_add, one_mul] at h2
      linarith
    | succ n ih =>
      intro hn
      rw [Nat.cast_succ] at hn ⊢
      have ha0 : 0 ≤ ((n : ℝ) + 1) * d := by positivity
      have hn' : (n : ℝ) * d ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith) hd0.le) hn
      obtain ⟨G₀, hG₀⟩ := ih hn'
      obtain ⟨G₁, hG₁⟩ := key _ ⟨ha0, hn⟩
      refine ⟨_, hG₀.extend hk (b := ((n : ℝ) + 1 + 1) * d) (fun t₀ ht₀ => hG₁ t₀ ?_) ha0
        (mul_le_mul_of_nonneg_right (by linarith) hd0.le)⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht₀.1)]
      have h2 := ht₀.2
      nlinarith
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℕ, (N : ℝ) * d ≤ 1 ∧ 1 ≤ ((N : ℝ) + 1) * d := by
    refine ⟨⌊1 / d⌋₊, ?_, ?_⟩
    · calc (⌊1 / d⌋₊ : ℝ) * d ≤ (1 / d) * d :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hd0.le
        _ = 1 := one_div_mul_cancel hd0.ne'
    · have h := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (1 / d)) hd0
      rw [one_div_mul_cancel hd0.ne'] at h
      exact h.le
  obtain ⟨G₀, hG₀⟩ := step N hN1
  exact ⟨G₀, hG₀.mono (Icc_subset_Icc le_rfl hN2)⟩

end Glue

/-! ## The primitive exists locally around every point of the path -/

section Local

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
variable [IsCurveOver ℂ F] [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

/-- Around every parameter value, a path in the places admits a primitive read in the
chart at that parameter value, provided the differential has integral coefficient at
every point of the path. -/
private theorem exists_isPrimNear (hF : ChartCompatible F) (hgen : ∀ v : Place ℂ F, v.DCoordGenerates)
    {η : Ω[F⁄ℂ]} {c : ℝ → Place ℂ F} (hc : Continuous c)
    (hη : ∀ t : ℝ, (c t).differentialCoeff η ∈ (c t).toValuationSubring) (s : ℝ) :
    ∃ G : ℝ → ℂ, ∀ᶠ t₀ in 𝓝 s,
      IsPrimNear (fun t z => (c t).readDifferential η z) (fun t₀ t => φ (c t₀) (c t)) G t₀ := by
  have := hgen
  have hR : AnalyticAt ℂ ((c s).readDifferential η) (ctr (c s)) :=
    analyticAt_readDifferential hF (c s) (hη s)
  obtain ⟨r, hr, hball⟩ := hR.exists_ball_analyticOnNhd
  obtain ⟨Φ, hΦ⟩ := hball.differentiableOn.isExactOn_ball
  refine ⟨fun t => Φ (φ (c s) (c t)), ?_⟩
  have hU : ∀ᶠ u in 𝓝 (c s), u ∈ (φ (c s)).source ∧
      (c s).differentialCoeff η ∈ u.toValuationSubring ∧
      (c s).dCoordFn ∈ u.toValuationSubring ∧ φ (c s) u ∈ Metric.ball (ctr (c s)) r := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℂ, ℂ)) (c s),
      eventually_mem_nhds (hη s),
      eventually_mem_nhds (dCoordFn_mem (c s)),
      (continuousAt_extChartAt (I := 𝓘(ℂ, ℂ)) (c s)).preimage_mem_nhds
        (Metric.ball_mem_nhds _ hr)] with u h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  filter_upwards [Filter.Tendsto.eventually (hc.continuousAt (x := s)) hU]
    with t₀ ⟨hsrc, hhu, hπu, hbr⟩
  refine ⟨Φ ∘ (φ (c s) ∘ (φ (c t₀)).symm), ?_, ?_⟩
  · show ∀ᶠ z in 𝓝 (ctr (c t₀)),
      HasDerivAt (Φ ∘ (φ (c s) ∘ (φ (c t₀)).symm)) ((c t₀).readDifferential η z) z
    have hchg := readDifferential_change hF (v := c s) (w := c t₀) hsrc (hη t₀) hhu hπu
    have hzt : ∀ᶠ z in 𝓝 (ctr (c t₀)), z ∈ (φ (c t₀)).target := extChartAt_target_mem_nhds _
    have hzs : ∀ᶠ z in 𝓝 (ctr (c t₀)), (φ (c t₀)).symm z ∈ (φ (c s)).source :=
      eventually_symm_mem_source (mem_extChartAt_target _)
        (by rw [extChartAt_to_inv]; exact hsrc)
    have hzb : ∀ᶠ z in 𝓝 (ctr (c t₀)),
        φ (c s) ((φ (c t₀)).symm z) ∈ Metric.ball (ctr (c s)) r := by
      have hcont : ContinuousAt (φ (c s) ∘ (φ (c t₀)).symm) (ctr (c t₀)) := by
        refine ContinuousAt.comp ?_ (continuousAt_extChartAt_symm _)
        rw [extChartAt_to_inv]
        exact continuousAt_extChartAt' hsrc
      refine hcont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ?_)
      show φ (c s) ((φ (c t₀)).symm (ctr (c t₀))) ∈ Metric.ball (ctr (c s)) r
      rw [extChartAt_to_inv]
      exact hbr
    filter_upwards [hchg, hzt, hzs, hzb] with z hz hzt hzs hzb
    have hd := (hΦ _ hzb).comp z
      (analyticAt_transition (c s) (c t₀) hzt hzs).differentiableAt.hasDerivAt
    rw [hz]
    exact hd
  · have hmem : ∀ᶠ t in 𝓝 t₀, c t ∈ (φ (c t₀)).source :=
      Filter.Tendsto.eventually (hc.continuousAt (x := t₀))
        (extChartAt_source_mem_nhds (I := 𝓘(ℂ, ℂ)) (c t₀))
    filter_upwards [hmem] with t ht
    show Φ (φ (c s) (c t)) = Φ ((φ (c s)) ((φ (c t₀)).symm (φ (c t₀) (c t))))
    rw [(φ (c t₀)).left_inv ht]

end Local

end PrimitiveAlongProof

end AlgebraicCurve

theorem AlgebraicCurve.exists_isPrimitiveAlong_of_mem_regularDifferentials
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (η : Ω[F⁄ℂ]) (hη : η ∈ regularDifferentials ℂ F) {P Q : Place ℂ F} (γ : Path P Q) :
    (∃ g : unitInterval → ℂ, IsPrimitiveAlong η γ g) ∧
      ∀ g g' : unitInterval → ℂ, IsPrimitiveAlong η γ g → IsPrimitiveAlong η γ g' →
        ∀ t, g t - g' t = g 0 - g' 0 := by
  obtain ⟨x, hx, hxfd⟩ := hfg
  have := essFiniteType_of_transcendental_of_finiteDimensional hx hxfd
  have hgen : ∀ v : Place ℂ F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have hF' : PrimitiveAlongProof.ChartCompatible F := hF
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨c, hc_eq⟩ : ∃ c : ℝ → Place ℂ F, c = γ.extend := ⟨_, rfl⟩
    have hc : Continuous c := hc_eq ▸ γ.continuous_extend
    have hct : ∀ t : unitInterval, c t = γ t := fun t => by
      rw [hc_eq]
      exact γ.extend_extends' t
    have hk : ∀ t₀ : ℝ, ContinuousAt (fun t => PrimitiveAlongProof.φ (c t₀) (c t)) t₀ := fun t₀ =>
      (continuousAt_extChartAt (I := 𝓘(ℂ, ℂ)) (c t₀)).comp hc.continuousAt
    obtain ⟨G, hG⟩ := PrimitiveAlongProof.exists_isPrimOn_Icc
      (R := fun t z => (c t).readDifferential η z)
      (k := fun t₀ t => PrimitiveAlongProof.φ (c t₀) (c t)) hk
      (fun s => PrimitiveAlongProof.exists_isPrimNear hF' hgen hc
        (fun t => PrimitiveAlongProof.differentialCoeff_mem hη (c t)) s)
    refine ⟨fun t => G t, fun t₀ => ?_⟩
    obtain ⟨Φ, hΦ, hGt⟩ := hG t₀ t₀.2
    refine ⟨Φ, ?_, ?_⟩
    · have hΦ' : ∀ᶠ z in 𝓝 (PrimitiveAlongProof.φ (c t₀) (c t₀)),
          HasDerivAt Φ ((c t₀).readDifferential η z) z := hΦ
      rw [hct t₀] at hΦ'
      exact hΦ'
    · have h2 : ∀ᶠ t in 𝓝[unitInterval] (t₀ : ℝ),
          G t = Φ (PrimitiveAlongProof.φ (c t₀) (c t)) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds hGt, self_mem_nhdsWithin] with t ht hts
        exact ht hts
      have h3 := (eventually_nhds_subtype_iff unitInterval t₀
        fun t => G t = Φ (PrimitiveAlongProof.φ (c t₀) (c t))).2 h2
      filter_upwards [h3] with t ht
      show G t = Φ (PrimitiveAlongProof.φ (γ t₀) (γ t))
      rw [ht, hct t₀, hct t]
  ·
    intro g g' hg hg'
    have hlc : IsLocallyConstant (fun t => g t - g' t) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
      obtain ⟨Φ, hΦ, hgt⟩ := hg t₀
      obtain ⟨Φ', hΦ', hgt'⟩ := hg' t₀
      have hk : ContinuousAt (fun t : unitInterval => extChartAt 𝓘(ℂ, ℂ) (γ t₀) (γ t)) t₀ :=
        (continuousAt_extChartAt (I := 𝓘(ℂ, ℂ)) (γ t₀)).comp γ.continuous.continuousAt
      have hsub := Filter.Tendsto.eventually hk
        (PrimitiveAlongProof.eventually_sub_eq_of_hasDerivAt hΦ hΦ')
      filter_upwards [hgt, hgt', hsub] with t ht ht' hts
      show g t - g' t = g t₀ - g' t₀
      rw [ht, ht', hgt.self_of_nhds, hgt'.self_of_nhds]
      exact hts
    intro t
    exact hlc.apply_eq_of_preconnectedSpace t 0

theorem AlgebraicCurve.exists_isPrimitiveAlong_of_forall_ordDifferential_nonneg
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (η : Ω[F⁄ℂ]) {P Q : Place ℂ F} (γ : Path P Q)
    (hη : ∀ t : unitInterval, 0 ≤ (γ t).ordDifferential η) :
    (∃ g : unitInterval → ℂ, IsPrimitiveAlong η γ g) ∧
      ∀ g g' : unitInterval → ℂ, IsPrimitiveAlong η γ g → IsPrimitiveAlong η γ g' →
        ∀ t, g t - g' t = g 0 - g' 0 := by
  obtain ⟨x, hx, hxfd⟩ := hfg
  have := essFiniteType_of_transcendental_of_finiteDimensional hx hxfd
  have hgen : ∀ v : Place ℂ F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have hF' : PrimitiveAlongProof.ChartCompatible F := hF
  have hmem : ∀ t : unitInterval, (γ t).differentialCoeff η ∈ (γ t).toValuationSubring := by
    intro t
    by_cases h0 : (γ t).differentialCoeff η = 0
    · rw [h0]; exact zero_mem _
    · exact Place.mem_of_ord_nonneg _ h0 (hη t)
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨c, hc_eq⟩ : ∃ c : ℝ → Place ℂ F, c = γ.extend := ⟨_, rfl⟩
    have hc : Continuous c := hc_eq ▸ γ.continuous_extend
    have hct : ∀ t : unitInterval, c t = γ t := fun t => by
      rw [hc_eq]
      exact γ.extend_extends' t
    have hcreg : ∀ t : ℝ, (c t).differentialCoeff η ∈ (c t).toValuationSubring := fun t => by
      have h : c t = γ (Set.projIcc 0 1 zero_le_one t) := by rw [hc_eq]; rfl
      rw [h]
      exact hmem _
    have hk : ∀ t₀ : ℝ, ContinuousAt (fun t => PrimitiveAlongProof.φ (c t₀) (c t)) t₀ := fun t₀ =>
      (continuousAt_extChartAt (I := 𝓘(ℂ, ℂ)) (c t₀)).comp hc.continuousAt
    obtain ⟨G, hG⟩ := PrimitiveAlongProof.exists_isPrimOn_Icc
      (R := fun t z => (c t).readDifferential η z)
      (k := fun t₀ t => PrimitiveAlongProof.φ (c t₀) (c t)) hk
      (fun s => PrimitiveAlongProof.exists_isPrimNear hF' hgen hc hcreg s)
    refine ⟨fun t => G t, fun t₀ => ?_⟩
    obtain ⟨Φ, hΦ, hGt⟩ := hG t₀ t₀.2
    refine ⟨Φ, ?_, ?_⟩
    · have hΦ' : ∀ᶠ z in 𝓝 (PrimitiveAlongProof.φ (c t₀) (c t₀)),
          HasDerivAt Φ ((c t₀).readDifferential η z) z := hΦ
      rw [hct t₀] at hΦ'
      exact hΦ'
    · have h2 : ∀ᶠ t in 𝓝[unitInterval] (t₀ : ℝ),
          G t = Φ (PrimitiveAlongProof.φ (c t₀) (c t)) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds hGt, self_mem_nhdsWithin] with t ht hts
        exact ht hts
      have h3 := (eventually_nhds_subtype_iff unitInterval t₀
        fun t => G t = Φ (PrimitiveAlongProof.φ (c t₀) (c t))).2 h2
      filter_upwards [h3] with t ht
      show G t = Φ (PrimitiveAlongProof.φ (γ t₀) (γ t))
      rw [ht, hct t₀, hct t]
  ·
    intro g g' hg hg'
    have hlc : IsLocallyConstant (fun t => g t - g' t) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
      obtain ⟨Φ, hΦ, hgt⟩ := hg t₀
      obtain ⟨Φ', hΦ', hgt'⟩ := hg' t₀
      have hk : ContinuousAt (fun t : unitInterval => extChartAt 𝓘(ℂ, ℂ) (γ t₀) (γ t)) t₀ :=
        (continuousAt_extChartAt (I := 𝓘(ℂ, ℂ)) (γ t₀)).comp γ.continuous.continuousAt
      have hsub := Filter.Tendsto.eventually hk
        (PrimitiveAlongProof.eventually_sub_eq_of_hasDerivAt hΦ hΦ')
      filter_upwards [hgt, hgt', hsub] with t ht ht' hts
      show g t - g' t = g t₀ - g' t₀
      rw [ht, ht', hgt.self_of_nhds, hgt'.self_of_nhds]
      exact hts
    intro t
    exact hlc.apply_eq_of_preconnectedSpace t 0

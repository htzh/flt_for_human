/-
The exponential of the path integral is a meromorphic function with prescribed divisor.

The statement is transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof body is the port's.

Pin `P2M/Sol/S_AlgebraicCurve_exists_meromorphicOrderAt_eq_of_forall_pathIntegral_eq_two_pi_I_mul.lean`
is carried as its headline: for a divisor `D`, a form `θ` of order at worst `-1` whose residue
everywhere is the value of `D`, and with every loop period of `θ` over a loop that avoids `D` an
integral multiple of `2πi`, there is a meromorphic function whose order at every place is `D`.
The route is the exponential map: remove the support `S` of `D`, which is finite, so its
complement is path connected; the exponential of the path integral from a base point `P₀ ∉ S` is
then independent of the path (`expInt_symm_eq`, from the period hypothesis and the additivity of
the integral), and near each place it reads as `(z - z₀) ^ D v` times an analytic nonvanishing
factor (`meromorphicAt_expInt`), whose route is the pole decomposition
`θ = D v · dπ / π + b` with `b` integral.

The pin's private prelude repeats the place calculus and the chart-reading prelude of
`AbelJacobi/PrimitiveAlong.lean`, together with the punctured path-connectedness of a finite
complement and the disc read-off of an eventual statement.  Where the port already homes a
statement publicly it is imported, not re-proved:

* `Place.analyticAt_evalAt_extChartAt_symm_of_mem` (`Place/ChartAnalytic.lean`);
* `Place.ord_neg_of_not_mem`, `Place.mem_of_ord_nonneg` (`Defs/PushPull.lean`),
  `Place.evalAt_zero`, `Place.evalAt_sum`-free place calculus of `Defs/PlaceCalculus.lean`,
  `Place.evalAt_mul`, `Place.evalAt_algebraMap` (`Defs/PlaceEvaluation.lean`),
  `Place.ord_pos_of_evalAt_eq_zero`, `Place.ordDifferential_nonneg_of_evalAt_eq_zero`,
  `Place.isRational_of_isCurveOver` (`Place/OrdCalculus.lean`, `AbelJacobi/Reciprocity.lean`);
* `Place.isPathConnected_compl_finset` (`Place/PathConnected.lean`), which carries the pin's
  punctured path-connectedness in `Finset` form;
* the path calculus of `AbelJacobi/PathPrimitive.lean` (`CellPeriods.pathIntegral_trans`,
  `CellPeriods.isPrimitiveAlong_trans`, `CellPeriods.isPrimitiveAlong_symm`,
  `CellPeriods.pathIntegral_symm`, `CellPeriods.pathIntegral_eq_of_isPrimitiveAlong`);
* `exists_isPrimitiveAlong_of_forall_ordDifferential_nonneg` (`AbelJacobi/PrimitiveAlong.lean`)
  and `isPrimitiveAlong_comp_extChartAt_of_hasDerivAt_readDifferential`
  (`AbelJacobi/PrimitiveChartRule.lean`);
* `dCoordGenerates_of_isCurveOver` (`Canonical/DCoordGenerates.lean`),
  `essFiniteType_of_transcendental_of_finiteDimensional` (`IsCurveOver/EssFiniteType.lean`).

Left out of the carrier: the pin's algebra prelude (`ord_pos_of_not_isUnit`, `ord_neg_of_not_mem`,
`mem_of_ord_nonneg`, `residue_algebraMap`, `evalAt_algebraMap'`, `evalAt_mul`, `evalAt_add`,
`evalAt_sub`, `ord_pos_of_evalAt_eq_zero`, `evalAt_ne_zero_of_ord_eq_zero`,
`ordDifferential_nonneg_of_evalAt_eq_zero`), its chart-reading algebra (`chartRead_algebraMap`,
`chartRead_one`, `isRational`, `analyticAt_chartRead_center`, `eventually_mem_punctured`'s
`isOpen_setOf_mem` route), its path calculus (`eventually_eq_add_of_hasDerivAt`,
`isPrimitiveAlong_sub_eq_sub`, `pathIntegral_eq_of_isPrimitiveAlong`, `pathIntegral_of_not_exists`,
`isPrimitiveAlong_symm`, `exists_isPrimitiveAlong_symm_iff`, `pathIntegral_symm`,
`transPrimitive`, `isPrimitiveAlong_trans`, `pathIntegral_trans`), and its topology prelude
(`isPathConnected_ball_diff_singleton`, `isPreconnected_compl_of_forall_nhd`, the chart-disc
machinery), all of which are public elsewhere or are the statements of the two rows above.

The pin's `Setup` bookkeeping (the datum, the punctured curve, the exponential, the local
primitive) is `private` throughout, as is the pin's prelude.

spec-pin: Theorems/Thm_AlgebraicCurve_exists_meromorphicOrderAt_eq_of_forall_pathIntegral_eq_two_pi_I_mul.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_exists_meromorphicOrderAt_eq_of_forall_pathIntegral_eq_two_pi_I_mul.lean
-/

import FLTForHuman.AlgebraicCurve.AbelJacobi.PathPrimitive
import FLTForHuman.AlgebraicCurve.AbelJacobi.PrimitiveAlong
import FLTForHuman.AlgebraicCurve.AbelJacobi.PrimitiveChartRule
import FLTForHuman.AlgebraicCurve.AbelJacobi.Reciprocity
import FLTForHuman.AlgebraicCurve.Canonical.DCoordGenerates
import FLTForHuman.AlgebraicCurve.Defs.ComplexLineIntegral
import FLTForHuman.AlgebraicCurve.Defs.Divisor
import FLTForHuman.AlgebraicCurve.Defs.PlaceEvaluation
import FLTForHuman.AlgebraicCurve.IsCurveOver.EssFiniteType
import FLTForHuman.AlgebraicCurve.Place.ChartAnalytic
import FLTForHuman.AlgebraicCurve.Place.OrdCalculus
import FLTForHuman.AlgebraicCurve.Place.PathConnected
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Path

set_option autoImplicit false

noncomputable section

open AlgebraicCurve Filter Set
open scoped Manifold ContDiff Topology

namespace AlgebraicCurve

namespace ExpIntegralProof

section Algebra

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- A nonzero element has nonzero order at only finitely many places, read off the principal
divisor it generates. -/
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
    rw [h, Place.ord_zero] at h1
    exact one_ne_zero h1.symm
  exact Place.mem_of_ord_nonneg v hne (by rw [Place.ord_dCoordFn]; norm_num)

/-- The coordinate `dCoordFn` does not vanish. -/
private theorem dCoordFn_ne_zero (v : Place K F) : v.dCoordFn ≠ 0 := by
  intro h
  have h1 := Place.ord_dCoordFn v
  rw [h, Place.ord_zero] at h1
  exact zero_ne_one h1

/-- The coefficient of a form of nonnegative order is integral. -/
private theorem differentialCoeff_mem_of_ordDifferential_nonneg (v : Place K F) {θ : Ω[F⁄K]}
    (h : 0 ≤ v.ordDifferential θ) : v.differentialCoeff θ ∈ v.toValuationSubring := by
  by_cases h0 : v.differentialCoeff θ = 0
  · rw [h0]; exact zero_mem _
  · exact Place.mem_of_ord_nonneg v h0 h

/-- The product of the coordinate and the coefficient of a form of order at worst `-1` is
integral. -/
private theorem dCoordFn_mul_differentialCoeff_mem (v : Place K F) {θ : Ω[F⁄K]}
    (hθ : -1 ≤ v.ordDifferential θ) :
    v.dCoordFn * v.differentialCoeff θ ∈ v.toValuationSubring := by
  by_cases hh0 : v.differentialCoeff θ = 0
  · rw [hh0, mul_zero]; exact zero_mem _
  · apply Place.mem_of_ord_nonneg
    · exact mul_ne_zero (dCoordFn_ne_zero v) hh0
    · rw [Place.ord_mul v (dCoordFn_ne_zero v) hh0, Place.ord_dCoordFn]
      change 0 ≤ 1 + v.ordDifferential θ
      omega

/-- **The pole decomposition of a form of order at worst `-1`**: `coefficient - m · dπ / π` is
integral when the residue is `m`. -/
private theorem sub_smul_inv_mem (v : Place K F) (hv : v.IsRational) {θ : Ω[F⁄K]} {m : K}
    (hθ : -1 ≤ v.ordDifferential θ)
    (hres : v.evalAt (v.dCoordFn * v.differentialCoeff θ) = m) :
    v.differentialCoeff θ - algebraMap K F m * v.dCoordFn⁻¹ ∈ v.toValuationSubring := by
  set π := v.dCoordFn with hπ_def
  set h := v.differentialCoeff θ with hh_def
  have hπ0 : π ≠ 0 := dCoordFn_ne_zero v
  have hπh : π * h ∈ v.toValuationSubring := dCoordFn_mul_differentialCoeff_mem v hθ
  have hc : π * h - algebraMap K F m ∈ v.toValuationSubring :=
    sub_mem hπh (v.algebraMap_mem' m)
  have hval : v.evalAt (π * h - algebraMap K F m) = 0 := by
    rw [Place.evalAt_sub v hv hπh (v.algebraMap_mem' m), hres, Place.evalAt_algebraMap, sub_self]
  have hid : h - algebraMap K F m * π⁻¹ = (π * h - algebraMap K F m) * π⁻¹ := by
    field_simp
  rw [hid]
  by_cases h0 : π * h - algebraMap K F m = 0
  · rw [h0, zero_mul]; exact zero_mem _
  · apply Place.mem_of_ord_nonneg
    · exact mul_ne_zero h0 (inv_ne_zero hπ0)
    · have hpos := Place.ord_pos_of_evalAt_eq_zero v hv h0 hc hval
      rw [Place.ord_mul v h0 (inv_ne_zero hπ0), Place.ord_inv, Place.ord_dCoordFn]
      omega

end Algebra

section Surface

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

/-- The chart at a place. -/
private abbrev φ (v : Place ℂ F) : PartialEquiv (Place ℂ F) ℂ := extChartAt 𝓘(ℂ, ℂ) v

/-- The image of a place in its own chart. -/
private abbrev ctr (v : Place ℂ F) : ℂ := extChartAt 𝓘(ℂ, ℂ) v v

/-- The punctured neighbourhood of the image of a place, as a filter. -/
private abbrev pf (w : Place ℂ F) : Filter ℂ := 𝓝[≠] (ctr w)

/-- The hypothesis that the chart at a place reads a function as a meromorphic function of the
place's order.  One home: `PrimitiveAlongProof.ChartCompatible` (`PrimitiveAlong.lean`). -/
private abbrev ChartCompatible := PrimitiveAlongProof.ChartCompatible

/-- The chart reading of a constant is that constant. -/
private theorem chartRead_algebraMap (w : Place ℂ F) (a : ℂ) :
    w.chartRead (algebraMap ℂ F a) = fun _ => a :=
  funext fun z => Place.evalAt_algebraMap ((φ w).symm z) a

/-- The chart reading of one is one. -/
private theorem chartRead_one (w : Place ℂ F) : w.chartRead (1 : F) = 1 :=
  funext fun z => Place.evalAt_one ((φ w).symm z)

variable [IsCurveOver ℂ F]

omit [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] in
/-- Every place of a curve over `ℂ` has residue field `ℂ`. -/
private theorem isRational (w : Place ℂ F) : w.IsRational := Place.isRational_of_isCurveOver w

variable [T2Space (Place ℂ F)]

omit [ChartedSpace ℂ (Place ℂ F)] [IsCurveOver ℂ F] in
/-- Off the punctured neighbourhood of a finite set, a place is outside it. -/
private theorem eventually_nhdsWithin_compl_not_mem {S : Set (Place ℂ F)} (hS : S.Finite)
    (w : Place ℂ F) : ∀ᶠ u in 𝓝[≠] w, u ∉ S := by
  have hfin : (S \ {w}).Finite := hS.subset sdiff_subset
  have hopen : IsOpen (S \ {w})ᶜ := hfin.isClosed.isOpen_compl
  have hmem : w ∈ (S \ {w})ᶜ := fun h => h.2 rfl
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hopen.mem_nhds hmem] with u hu hne
  intro huS
  exact hu ⟨huS, hne⟩

omit [IsCurveOver ℂ F] [T2Space (Place ℂ F)] in
/-- An eventual statement on the punctured neighbourhood of a place transports to the punctured
neighbourhood of its image in the chart. -/
private theorem eventually_pf_of_eventually_nhdsWithin {P : Place ℂ F → Prop} (w : Place ℂ F)
    (h : ∀ᶠ u in 𝓝[≠] w, P u) : ∀ᶠ z in pf w, P ((φ w).symm z) := by
  rw [eventually_nhdsWithin_iff] at h
  have h1 : ∀ᶠ z in 𝓝 (ctr w), (φ w).symm z ≠ w → P ((φ w).symm z) := by
    have hc : ContinuousAt (φ w).symm (ctr w) := continuousAt_extChartAt_symm w
    have h' : ∀ᶠ u in 𝓝 ((φ w).symm (ctr w)), u ≠ w → P u := by
      rw [extChartAt_to_inv]; exact h
    exact hc.eventually h'
  have h2 : ∀ᶠ z in 𝓝 (ctr w), z ∈ (φ w).target := extChartAt_target_mem_nhds w
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h1, h2] with z hz hzt hne
  refine hz fun heq => hne ?_
  have hzy : φ w ((φ w).symm z) = z := (φ w).right_inv hzt
  rw [Set.mem_singleton_iff, ← hzy, heq]

/-- An element integral at a place is integral at every place read off a punctured neighbourhood
of the image of that place in its chart. -/
private theorem eventually_mem_punctured (f : F) (w : Place ℂ F) :
    ∀ᶠ z in pf w, f ∈ ((φ w).symm z).toValuationSubring := by
  by_cases hf0 : f = 0
  · exact Eventually.of_forall fun z => by rw [hf0]; exact zero_mem _
  refine eventually_pf_of_eventually_nhdsWithin (P := fun u => f ∈ u.toValuationSubring) w ?_
  filter_upwards [eventually_nhdsWithin_compl_not_mem (finite_setOf_not_mem (K := ℂ) hf0) w]
    with u hu
  simpa using hu

/-- The chart reading is multiplicative off the place. -/
private theorem chartRead_mul (w : Place ℂ F) (f g : F) :
    w.chartRead (f * g) =ᶠ[pf w] w.chartRead f * w.chartRead g := by
  filter_upwards [eventually_mem_punctured f w, eventually_mem_punctured g w] with z hf hg
  exact Place.evalAt_mul _ (isRational _) hf hg

/-- The chart reading is additive off the place. -/
private theorem chartRead_add (w : Place ℂ F) (f g : F) :
    w.chartRead (f + g) =ᶠ[pf w] w.chartRead f + w.chartRead g := by
  filter_upwards [eventually_mem_punctured f w, eventually_mem_punctured g w] with z hf hg
  exact Place.evalAt_add _ (isRational _) hf hg

/-- The chart reading of an inverse is the inverse of the chart reading off the place. -/
private theorem chartRead_inv (w : Place ℂ F) {f : F} (hf : f ≠ 0) :
    w.chartRead f⁻¹ =ᶠ[pf w] (w.chartRead f)⁻¹ := by
  have h := chartRead_mul w f⁻¹ f
  rw [inv_mul_cancel₀ hf, chartRead_one] at h
  filter_upwards [h] with z hz
  rw [Pi.one_apply, Pi.mul_apply] at hz
  exact eq_inv_of_mul_eq_one_left hz.symm

/-- The chart reading of an integral element is analytic at the image of its place. -/
private theorem analyticAt_chartRead_center (hF : ChartCompatible F) (v : Place ℂ F) {f : F}
    (hf : f ∈ v.toValuationSubring) : AnalyticAt ℂ (v.chartRead f) (ctr v) :=
  Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF v hf

omit [IsCurveOver ℂ F] [T2Space (Place ℂ F)] in
/-- The reading of the coordinate vanishes to first order at the image of the place, so it is
`(z - z₀)` times an analytic function that does not vanish there. -/
private theorem chartRead_dCoordFn_eq (hF : ChartCompatible F) (w : Place ℂ F) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u (ctr w) ∧ u (ctr w) ≠ 0 ∧
      ∀ᶠ z in pf w, w.chartRead w.dCoordFn z = (z - ctr w) * u z := by
  obtain ⟨hmer, hord⟩ := hF w.dCoordFn (dCoordFn_ne_zero w) w
  rw [Place.ord_dCoordFn] at hord
  obtain ⟨u, hu, hu0, hev⟩ := (meromorphicOrderAt_eq_int_iff hmer).1 (by exact_mod_cast hord)
  refine ⟨u, hu, hu0, ?_⟩
  filter_upwards [hev] with z hz
  rw [Place.chartRead_apply, hz, zpow_one, smul_eq_mul]

end Surface

section Topology

/-- In the plane, a ball with its centre removed is path connected: the radial rescaling
`y ↦ c + (r / (1 + ‖y‖))·y` is a continuous surjection `ℂ \ {0} → ball c r \ {c}`. -/
private theorem isPathConnected_ball_diff_singleton (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (Metric.ball c r \ {c}) := by
  let f : ℂ → ℂ := fun y => c + ((r / (1 + ‖y‖) : ℝ) : ℂ) * y
  have hf : Continuous f := by
    have h1 : Continuous fun y : ℂ => (r / (1 + ‖y‖) : ℝ) :=
      continuous_const.div (continuous_const.add continuous_norm) fun y => by positivity
    exact continuous_const.add ((Complex.continuous_ofReal.comp h1).mul continuous_id)
  have hsrc : IsPathConnected ({0}ᶜ : Set ℂ) :=
    isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0
  have himg : f '' {0}ᶜ = Metric.ball c r \ {c} := by
    apply Subset.antisymm
    · rintro - ⟨y, hy, rfl⟩
      have hy0 : y ≠ 0 := hy
      have hny : 0 < ‖y‖ := norm_pos_iff.2 hy0
      have hcoef : 0 < r / (1 + ‖y‖) := by positivity
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        simp only [f, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hcoef]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      · intro h
        rw [Set.mem_singleton_iff] at h
        have hzero : ((r / (1 + ‖y‖) : ℝ) : ℂ) * y = 0 := by
          have := congrArg (· - c) h
          simpa [f] using this
        rcases mul_eq_zero.1 hzero with h1 | h1
        · exact hcoef.ne' (by exact_mod_cast h1)
        · exact hy0 h1
    · rintro w ⟨hw, hwc⟩
      rw [Metric.mem_ball, dist_eq_norm] at hw
      set d : ℂ := w - c with hd
      have hd0 : d ≠ 0 := fun h => hwc (by rw [Set.mem_singleton_iff]; exact sub_eq_zero.1 h)
      have hrd : 0 < r - ‖d‖ := sub_pos.2 hw
      refine ⟨(((r - ‖d‖)⁻¹ : ℝ) : ℂ) * d, ?_, ?_⟩
      · show (((r - ‖d‖)⁻¹ : ℝ) : ℂ) * d ∈ ({0}ᶜ : Set ℂ)
        rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact mul_ne_zero (by exact_mod_cast (inv_pos.2 hrd).ne') hd0
      · have hnorm : ‖(((r - ‖d‖)⁻¹ : ℝ) : ℂ) * d‖ = ‖d‖ / (r - ‖d‖) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hrd)]
          ring
        have hcoef : r / (1 + ‖(((r - ‖d‖)⁻¹ : ℝ) : ℂ) * d‖) = r - ‖d‖ := by
          rw [hnorm]
          field_simp
          ring
        show c + ((r / (1 + ‖(((r - ‖d‖)⁻¹ : ℝ) : ℂ) * d‖) : ℝ) : ℂ) *
            ((((r - ‖d‖)⁻¹ : ℝ) : ℂ) * d) = w
        rw [hcoef, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hrd.ne', Complex.ofReal_one,
          one_mul, hd, add_sub_cancel]
  rw [← himg]
  exact hsrc.image hf

end Topology

section Punctured

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
variable [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]

/-- **Punctured connectedness of a finite complement**: removing a finite set of places leaves a
path-connected set.  The port's `Place.isPathConnected_compl_finset` carries the open-and-closed
argument; this is its set form. -/
private theorem isPathConnected_compl_of_finite {S : Set (Place ℂ F)} (hS : S.Finite)
    (_hne : Sᶜ.Nonempty) : IsPathConnected Sᶜ := by
  have hset : Sᶜ = {x : Place ℂ F | x ∉ hS.toFinset} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hS.mem_toFinset]
  rw [hset]
  exact Place.isPathConnected_compl_finset hS.toFinset

variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

omit [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
/-- Around each place, an eventual property holds on a ball inside the chart's target. -/
private theorem exists_ball_of_eventually (v : Place ℂ F) {P : ℂ → Prop}
    (h : ∀ᶠ z in 𝓝 (ctr v), P z) :
    ∃ r > 0, Metric.ball (ctr v) r ⊆ (φ v).target ∧ ∀ z ∈ Metric.ball (ctr v) r, P z := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (extChartAt_target_mem_nhds v))
  exact ⟨r, hr, fun z hz => (hball z hz).2, fun z hz => (hball z hz).1⟩

omit [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
/-- Around each place, an eventual property of the punctured neighbourhood holds on a punctured
ball inside the chart's target. -/
private theorem exists_ball_of_eventually_pf (v : Place ℂ F) {P : ℂ → Prop}
    (h : ∀ᶠ z in pf v, P z) :
    ∃ r > 0, Metric.ball (ctr v) r ⊆ (φ v).target ∧
      ∀ z ∈ Metric.ball (ctr v) r, z ≠ ctr v → P z := by
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨r, hr, hB, hball⟩ := exists_ball_of_eventually v h
  exact ⟨r, hr, hB, fun z hz hne => hball z hz hne⟩

end Punctured

section Main

variable {F : Type*} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]

/-- The datum of the exponentiation: the function field is finitely generated over `ℂ`, the charts
read functions meromorphically with the place's order, the divisor `D`, the form `θ` of order at
worst `-1` with residue `D` everywhere, its loop periods integral multiples of `2πi` on loops
avoiding `D`, and a base point outside the support of `D`. -/
private structure Setup (F : Type*) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] where
  hfg : ∃ x : F, Transcendental ℂ x ∧
    FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F
  hF : ChartCompatible F
  D : Divisor ℂ F
  θ : Ω[F⁄ℂ]
  hθ : ∀ v : Place ℂ F, -1 ≤ v.ordDifferential θ
  hres : ∀ v : Place ℂ F, Place.evalAt v (v.dCoordFn * v.differentialCoeff θ) = (D v : ℂ)
  hper : ∀ (P : Place ℂ F) (γ : Path P P), (∀ t, D (γ t) = 0) →
    ∃ m : ℤ, pathIntegral θ γ = 2 * Real.pi * Complex.I * m
  P₀ : Place ℂ F
  hP₀ : D P₀ = 0

namespace Setup

variable (X : Setup F)

/-- The support of the divisor, where the exponential may have poles or zeros. -/
private def S : Set (Place ℂ F) := (X.D.support : Set (Place ℂ F))

omit [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)] in
/-- Away from the support the divisor vanishes. -/
private theorem not_mem_S_iff {v : Place ℂ F} : v ∉ X.S ↔ X.D v = 0 := by
  simp [S, Finsupp.mem_support_iff]

omit [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)] in
/-- The support of the divisor is finite. -/
private theorem S_finite : X.S.Finite := X.D.support.finite_toSet

omit [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)] in
/-- The base point lies outside the support. -/
private theorem P₀_not_mem : X.P₀ ∉ X.S := X.not_mem_S_iff.2 X.hP₀

omit [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)] in
include X in
/-- Every place has a generating coordinate, from the finiteness of the function field. -/
private theorem dCoordGenerates (v : Place ℂ F) : v.DCoordGenerates := by
  obtain ⟨x, hx, hxfd⟩ := X.hfg
  have := essFiniteType_of_transcendental_of_finiteDimensional hx hxfd
  exact dCoordGenerates_of_isCurveOver v

omit [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)] in
/-- Away from the support the form has nonnegative order. -/
private theorem ordDifferential_nonneg {v : Place ℂ F} (hv : v ∉ X.S) :
    0 ≤ v.ordDifferential X.θ := by
  have hgen : ∀ w : Place ℂ F, w.DCoordGenerates := X.dCoordGenerates
  refine ReciprocityAssembly.ordDifferential_nonneg_of_evalAt_eq_zero v (isRational v)
    (X.hθ v) ?_
  rw [X.hres v, X.not_mem_S_iff.1 hv, Int.cast_zero]

omit [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)] in
/-- Away from the support the coefficient of the form is integral. -/
private theorem coeff_mem {v : Place ℂ F} (hv : v ∉ X.S) :
    v.differentialCoeff X.θ ∈ v.toValuationSubring :=
  differentialCoeff_mem_of_ordDifferential_nonneg v (X.ordDifferential_nonneg hv)

omit [ConnectedSpace (Place ℂ F)] in
/-- A path avoiding the support carries a primitive of the form. -/
private theorem exists_isPrimitiveAlong {P Q : Place ℂ F} (γ : Path P Q)
    (hγ : ∀ t, γ t ∉ X.S) : ∃ g, IsPrimitiveAlong X.θ γ g :=
  (AlgebraicCurve.exists_isPrimitiveAlong_of_forall_ordDifferential_nonneg F X.hfg X.hF X.θ γ
    fun t => X.ordDifferential_nonneg (hγ t)).1

omit [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
/-- The complement of the support is path connected. -/
private theorem isPathConnected_compl_S : IsPathConnected X.Sᶜ :=
  ExpIntegralProof.isPathConnected_compl_of_finite X.S_finite ⟨X.P₀, X.P₀_not_mem⟩

omit [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
/-- Any place outside the support is joined to the base point by a path avoiding it. -/
private theorem joinedIn {P : Place ℂ F} (hP : P ∉ X.S) : JoinedIn X.Sᶜ X.P₀ P :=
  X.isPathConnected_compl_S.joinedIn X.P₀ X.P₀_not_mem P hP

open Classical in
include X in
/-- The exponential of the path integral from the base point; the value is path independent on the
complement of the support. -/
private def expInt (P : Place ℂ F) : ℂ :=
  if h : JoinedIn X.Sᶜ X.P₀ P then Complex.exp (pathIntegral X.θ h.somePath) else 0

omit [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
/-- On the complement of the support the exponential is the exponential of the integral along any
joining path. -/
private theorem expInt_eq {P : Place ℂ F} (hP : P ∉ X.S) :
    X.expInt P = Complex.exp (pathIntegral X.θ (X.joinedIn hP).somePath) := by
  rw [expInt, dite_eq_left (X.joinedIn hP)]

omit [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
/-- The exponential does not vanish off the support. -/
private theorem expInt_ne_zero {P : Place ℂ F} (hP : P ∉ X.S) : X.expInt P ≠ 0 := by
  rw [X.expInt_eq hP]
  exact Complex.exp_ne_zero _

/-- A local primitive of the form on a convex piece of a chart, inside the complement of the
support. -/
private structure LocalPrimitive (v : Place ℂ F) (W : Set ℂ) (Φ : ℂ → ℂ) : Prop where
  convex : Convex ℝ W
  subset_target : W ⊆ (φ v).target
  not_mem : ∀ z ∈ W, (φ v).symm z ∉ X.S
  coeff_mem : ∀ z ∈ W, v.differentialCoeff X.θ ∈ ((φ v).symm z).toValuationSubring
  unif_mem : ∀ z ∈ W, v.dCoordFn ∈ ((φ v).symm z).toValuationSubring
  hasDerivAt : ∀ z ∈ W, HasDerivAt Φ (v.readDifferential X.θ z) z

omit [ConnectedSpace (Place ℂ F)] in
/-- Inside a local primitive, two points of the piece are joined by a path avoiding the support
along which `Φ` is a primitive. -/
private theorem LocalPrimitive.exists_path {v : Place ℂ F} {W : Set ℂ} (hW : IsOpen W)
    {Φ : ℂ → ℂ} (h : X.LocalPrimitive v W Φ) {z₀ z₁ : ℂ} (hz₀ : z₀ ∈ W) (hz₁ : z₁ ∈ W) :
    ∃ σ : Path ((φ v).symm z₀) ((φ v).symm z₁), (∀ t, σ t ∉ X.S) ∧
      (∃ g, IsPrimitiveAlong X.θ σ g) ∧ pathIntegral X.θ σ = Φ z₁ - Φ z₀ := by
  have hgen : ∀ w : Place ℂ F, w.DCoordGenerates := X.dCoordGenerates

  set seg : Path z₀ z₁ := Path.segment z₀ z₁
  have hsegW : ∀ t, seg t ∈ W := fun t => by
    rw [Path.segment_apply]
    exact h.convex.lineMap_mem hz₀ hz₁ ⟨t.2.1, t.2.2⟩
  have hcont : ContinuousOn (φ v).symm (range seg) := by
    refine (continuousOn_extChartAt_symm v).mono ?_
    rintro - ⟨t, rfl⟩
    exact h.subset_target (hsegW t)
  set σ : Path ((φ v).symm z₀) ((φ v).symm z₁) := seg.map' hcont
  have hσt : ∀ t, σ t = (φ v).symm (seg t) := fun t => rfl

  set U : Set (Place ℂ F) := (φ v).source ∩ (φ v) ⁻¹' W
  have hUo : IsOpen U := isOpen_extChartAt_preimage' v hW
  have hUsrc : U ⊆ (φ v).source := inter_subset_left
  have hUsymm : ∀ u ∈ U, (φ v).symm (φ v u) = u := fun u hu => (φ v).left_inv hu.1
  have hσU : ∀ t, σ t ∈ U := fun t => by
    rw [hσt]
    refine ⟨(φ v).map_target (h.subset_target (hsegW t)), ?_⟩
    show φ v ((φ v).symm (seg t)) ∈ W
    rw [(φ v).right_inv (h.subset_target (hsegW t))]
    exact hsegW t
  have hprim : IsPrimitiveAlong X.θ σ (fun t => Φ (φ v (σ t))) := by
    refine AlgebraicCurve.isPrimitiveAlong_comp_extChartAt_of_hasDerivAt_readDifferential F X.hfg
      X.hF X.θ v U hUo hUsrc ?_ ?_ ?_ Φ ?_ σ hσU
    · intro u hu
      have hle := X.ordDifferential_nonneg (h.not_mem (φ v u) hu.2)
      rwa [hUsymm u hu] at hle
    · intro u hu
      have hco := h.coeff_mem (φ v u) hu.2
      rwa [hUsymm u hu] at hco
    · intro u hu
      have hun := h.unif_mem (φ v u) hu.2
      rwa [hUsymm u hu] at hun
    · intro u hu
      exact h.hasDerivAt (φ v u) hu.2
  refine ⟨σ, fun t => ?_, ⟨_, hprim⟩, ?_⟩
  · rw [hσt]
    exact h.not_mem _ (hsegW t)
  · rw [CellPeriods.pathIntegral_eq_of_isPrimitiveAlong hprim]
    simp only [Path.target, Path.source]
    rw [(φ v).right_inv (h.subset_target hz₁), (φ v).right_inv (h.subset_target hz₀)]

/-- **The exponential is path independent**: the values at two points of a local primitive differ
by the exponential of the increment of the primitive. -/
private theorem expInt_symm_eq {v : Place ℂ F} {W : Set ℂ} (hW : IsOpen W) {Φ : ℂ → ℂ}
    (h : X.LocalPrimitive v W Φ) {z₀ z₁ : ℂ} (hz₀ : z₀ ∈ W) (hz₁ : z₁ ∈ W) :
    X.expInt ((φ v).symm z₁) = X.expInt ((φ v).symm z₀) * Complex.exp (Φ z₁ - Φ z₀) := by
  have hP₀ : (φ v).symm z₀ ∉ X.S := h.not_mem z₀ hz₀
  have hP₁ : (φ v).symm z₁ ∉ X.S := h.not_mem z₁ hz₁
  obtain ⟨σ, hσS, hσprim, hσint⟩ := h.exists_path X hW hz₀ hz₁
  set j₀ := (X.joinedIn hP₀).somePath
  set j₁ := (X.joinedIn hP₁).somePath
  have hj₀S : ∀ t, j₀ t ∉ X.S := fun t => (X.joinedIn hP₀).somePath_mem t
  have hj₁S : ∀ t, j₁ t ∉ X.S := fun t => (X.joinedIn hP₁).somePath_mem t

  set L : Path X.P₀ X.P₀ := (j₀.trans σ).trans j₁.symm
  have hrange : range L ⊆ X.Sᶜ := by
    rw [Path.trans_range, Path.trans_range, Path.symm_range]
    rintro x ((⟨t', rfl⟩ | ⟨t', rfl⟩) | ⟨t', rfl⟩)
    exacts [hj₀S t', hσS t', hj₁S t']
  have hLS : ∀ t, X.D (L t) = 0 := fun t => X.not_mem_S_iff.1 (hrange ⟨t, rfl⟩)
  obtain ⟨m, hm⟩ := X.hper X.P₀ L hLS
  obtain ⟨g₀, hg₀⟩ := X.exists_isPrimitiveAlong j₀ hj₀S
  obtain ⟨g₁, hg₁⟩ := X.exists_isPrimitiveAlong j₁ hj₁S
  obtain ⟨gσ, hgσ⟩ := hσprim
  have hsplit : pathIntegral X.θ L =
      pathIntegral X.θ j₀ + (Φ z₁ - Φ z₀) - pathIntegral X.θ j₁ := by
    rw [CellPeriods.pathIntegral_trans ⟨_, CellPeriods.isPrimitiveAlong_trans hg₀ hgσ⟩
        ⟨_, CellPeriods.isPrimitiveAlong_symm hg₁⟩,
      CellPeriods.pathIntegral_trans ⟨_, hg₀⟩ ⟨_, hgσ⟩, CellPeriods.pathIntegral_symm, hσint]
    ring
  have hkey : pathIntegral X.θ j₁ =
      pathIntegral X.θ j₀ + (Φ z₁ - Φ z₀) + (-m : ℤ) * (2 * Real.pi * Complex.I) := by
    rw [hsplit] at hm
    push_cast
    linear_combination -hm
  rw [X.expInt_eq hP₁, X.expInt_eq hP₀, hkey, Complex.exp_add, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **The exponential is meromorphic with the divisor's order**: at every place its chart reading
is `(z - z₀) ^ D v` times an analytic nonvanishing factor.  The route is the pole decomposition of
the form, the exactness of the analytic coefficient on a ball, and the constancy of the quotient of
the exponential by the model function on the punctured ball. -/
private theorem meromorphicAt_expInt (s : Place ℂ F) :
    MeromorphicAt (fun z => X.expInt ((φ s).symm z)) (ctr s) ∧
      meromorphicOrderAt (fun z => X.expInt ((φ s).symm z)) (ctr s) = (X.D s : WithTop ℤ) := by
  have hgen : ∀ w : Place ℂ F, w.DCoordGenerates := X.dCoordGenerates

  set c : ℂ := ctr s with hc_def
  set m : ℤ := X.D s with hm_def
  set π : F := s.dCoordFn with hπ_def
  set h : F := s.differentialCoeff X.θ with hh_def
  set b : F := h - algebraMap ℂ F (m : ℂ) * π⁻¹ with hb_def
  have hb : b ∈ s.toValuationSubring := sub_smul_inv_mem s (isRational s) (X.hθ s) (X.hres s)
  set p : ℂ → ℂ := s.chartRead π with hp_def
  set rb : ℂ → ℂ := s.chartRead b with hrb_def
  set R : ℂ → ℂ := s.readDifferential X.θ with hR_def
  set R' : ℂ → ℂ := fun z => ((m : ℂ) * (p z)⁻¹ + rb z) * deriv p z with hR'_def
  have hπ0 : π ≠ 0 := dCoordFn_ne_zero s

  obtain ⟨u, hu_an, hu0, hpu⟩ := chartRead_dCoordFn_eq X.hF s
  have hp_an : AnalyticAt ℂ p c := analyticAt_chartRead_center X.hF s (dCoordFn_mem s)
  have hrb_an : AnalyticAt ℂ rb c := analyticAt_chartRead_center X.hF s hb

  have hR_eq : ∀ᶠ z in pf s, R z = R' z := by
    have hsum : h = algebraMap ℂ F (m : ℂ) * π⁻¹ + b := by rw [hb_def]; ring
    have e1 := chartRead_add s (algebraMap ℂ F (m : ℂ) * π⁻¹) b
    have e2 := chartRead_mul s (algebraMap ℂ F (m : ℂ)) π⁻¹
    have e3 := chartRead_inv s hπ0
    filter_upwards [e1, e2, e3] with z h1 h2 h3
    show s.chartRead (s.differentialCoeff X.θ) z * deriv (s.chartRead s.dCoordFn) z = _
    rw [← hh_def, hsum, h1, Pi.add_apply, h2, Pi.mul_apply, h3, Pi.inv_apply,
      chartRead_algebraMap]

  have hfull : ∀ᶠ z in 𝓝 c,
      AnalyticAt ℂ p z ∧ AnalyticAt ℂ rb z ∧ AnalyticAt ℂ u z ∧ u z ≠ 0 :=
    ((hp_an.eventually_analyticAt.and hrb_an.eventually_analyticAt).and
      (hu_an.eventually_analyticAt.and (hu_an.continuousAt.eventually_ne hu0))).mono
      fun z hz => ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2⟩
  have hpunct : ∀ᶠ z in pf s, R z = R' z ∧ (φ s).symm z ∉ X.S ∧
      h ∈ ((φ s).symm z).toValuationSubring ∧ π ∈ ((φ s).symm z).toValuationSubring ∧
      p z = (z - c) * u z :=
    hR_eq.and ((eventually_pf_of_eventually_nhdsWithin (P := fun u => u ∉ X.S) s
      (eventually_nhdsWithin_compl_not_mem X.S_finite s)).and
      ((eventually_mem_punctured h s).and ((eventually_mem_punctured π s).and hpu)))
  rw [eventually_nhdsWithin_iff] at hpunct
  obtain ⟨r, hr, hB, hball⟩ := exists_ball_of_eventually s (hfull.and hpunct)
  have hA : ∀ z ∈ Metric.ball c r,
      AnalyticAt ℂ p z ∧ AnalyticAt ℂ rb z ∧ AnalyticAt ℂ u z ∧ u z ≠ 0 := fun z hz =>
    (hball z hz).1
  have hP : ∀ z ∈ Metric.ball c r, z ≠ c → R z = R' z ∧ (φ s).symm z ∉ X.S ∧
      h ∈ ((φ s).symm z).toValuationSubring ∧ π ∈ ((φ s).symm z).toValuationSubring ∧
      p z = (z - c) * u z := fun z hz hne => (hball z hz).2 hne
  have hp_ne : ∀ z ∈ Metric.ball c r, z ≠ c → p z ≠ 0 := fun z hz hne => by
    rw [(hP z hz hne).2.2.2.2]
    exact mul_ne_zero (sub_ne_zero.2 hne) (hA z hz).2.2.2

  have hΨ'diff : DifferentiableOn ℂ (fun z => rb z * deriv p z) (Metric.ball c r) := fun z hz =>
    ((hA z hz).2.1.mul (hA z hz).1.deriv).differentiableAt.differentiableWithinAt
  obtain ⟨Ψ, hΨ⟩ := hΨ'diff.isExactOn_ball
  set M : ℂ → ℂ := fun z => p z ^ m * Complex.exp (Ψ z) with hM_def
  have hM_ne : ∀ z ∈ Metric.ball c r, z ≠ c → M z ≠ 0 := fun z hz hne =>
    mul_ne_zero (zpow_ne_zero _ (hp_ne z hz hne)) (Complex.exp_ne_zero _)
  have hM_deriv : ∀ z ∈ Metric.ball c r, z ≠ c → HasDerivAt M (R' z * M z) z := by
    intro z hz hne
    have hp0 := hp_ne z hz hne
    have hdp : HasDerivAt p (deriv p z) z := (hA z hz).1.differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun z => p z ^ m) ((m : ℂ) * p z ^ (m - 1) * deriv p z) z :=
      (hasDerivAt_zpow m (p z) (Or.inl hp0)).comp z hdp
    have h2 : HasDerivAt (fun z => Complex.exp (Ψ z))
        (Complex.exp (Ψ z) * (rb z * deriv p z)) z := (hΨ z hz).cexp
    have h3 := h1.mul h2
    refine h3.congr_deriv ?_
    simp only [hR'_def, hM_def]
    rw [zpow_sub_one₀ hp0]
    field_simp

  set f : ℂ → ℂ := fun z => X.expInt ((φ s).symm z) with hf_def
  set H : ℂ → ℂ := fun z => f z / M z with hH_def
  have hloc : ∀ z₀ ∈ Metric.ball c r, z₀ ≠ c → ∀ᶠ z in 𝓝 z₀, H z = H z₀ := by
    intro z₀ hz₀ hne₀

    have hopen : IsOpen (Metric.ball c r \ {c}) := Metric.isOpen_ball.sdiff isClosed_singleton
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 hopen z₀ ⟨hz₀, hne₀⟩
    have hW : ∀ z ∈ Metric.ball z₀ ρ, z ∈ Metric.ball c r ∧ z ≠ c := fun z hz =>
      ⟨(hρsub hz).1, (hρsub hz).2⟩

    have hR'diff : ∀ z ∈ Metric.ball z₀ ρ, DifferentiableAt ℂ R' z := by
      intro z hz
      obtain ⟨hzB, hzc⟩ := hW z hz
      have hz' := hA z hzB
      exact (((differentiableAt_const _).mul (hz'.1.differentiableAt.inv (hp_ne z hzB hzc))).add
        hz'.2.1.differentiableAt).mul hz'.1.deriv.differentiableAt
    have hRdiff : DifferentiableOn ℂ R (Metric.ball z₀ ρ) := by
      intro z hz
      have heq : R =ᶠ[𝓝 z] R' := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
        exact (hP w (hW w hw).1 (hW w hw).2).1
      exact (heq.differentiableAt_iff.2 (hR'diff z hz)).differentiableWithinAt
    obtain ⟨Φ₁, hΦ₁⟩ := hRdiff.isExactOn_ball
    have hLP : X.LocalPrimitive s (Metric.ball z₀ ρ) Φ₁ :=
      { convex := convex_ball _ _
        subset_target := fun z hz => hB (hW z hz).1
        not_mem := fun z hz => (hP z (hW z hz).1 (hW z hz).2).2.1
        coeff_mem := fun z hz => (hP z (hW z hz).1 (hW z hz).2).2.2.1
        unif_mem := fun z hz => (hP z (hW z hz).1 (hW z hz).2).2.2.2.1
        hasDerivAt := hΦ₁ }

    have hMloc : ∀ z ∈ Metric.ball z₀ ρ, M z = M z₀ * Complex.exp (Φ₁ z - Φ₁ z₀) := by
      set N : ℂ → ℂ := fun z => M z * Complex.exp (-(Φ₁ z - Φ₁ z₀)) with hN_def
      have hNd : ∀ z ∈ Metric.ball z₀ ρ, HasDerivAt N 0 z := by
        intro z hz
        obtain ⟨hzB, hzc⟩ := hW z hz
        have h1 := hM_deriv z hzB hzc
        have h2 : HasDerivAt (fun z => Complex.exp (-(Φ₁ z - Φ₁ z₀)))
            (Complex.exp (-(Φ₁ z - Φ₁ z₀)) * (-(R z))) z := by
          have hsub : HasDerivAt (fun z => Φ₁ z - Φ₁ z₀) (R z) z :=
            (hΦ₁ z hz).sub_const (Φ₁ z₀)
          have hneg := hsub.neg.cexp
          simpa using hneg
        have h3 := h1.mul h2
        have hRR : R z = R' z := (hP z hzB hzc).1
        refine h3.congr_deriv ?_
        rw [hRR]
        ring
      have hNconst : ∀ z ∈ Metric.ball z₀ ρ, N z = N z₀ := fun z hz =>
        Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ ρ).isPreconnected
          (fun w hw => (hNd w hw).differentiableAt.differentiableWithinAt)
          (fun w hw => (hNd w hw).deriv) hz (Metric.mem_ball_self hρ)
      intro z hz
      have key := hNconst z hz
      simp only [hN_def, sub_self, neg_zero, Complex.exp_zero, mul_one] at key
      calc M z = M z * Complex.exp (-(Φ₁ z - Φ₁ z₀)) * Complex.exp (Φ₁ z - Φ₁ z₀) := by
            rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
        _ = M z₀ * Complex.exp (Φ₁ z - Φ₁ z₀) := by rw [key]
    filter_upwards [Metric.ball_mem_nhds z₀ hρ] with z hz
    have hfz : f z = f z₀ * Complex.exp (Φ₁ z - Φ₁ z₀) :=
      X.expInt_symm_eq Metric.isOpen_ball hLP (Metric.mem_ball_self hρ) hz
    show f z / M z = f z₀ / M z₀
    rw [hfz, hMloc z hz, mul_div_mul_right _ _ (Complex.exp_ne_zero _)]

  have hconst : ∀ z ∈ Metric.ball c r, z ≠ c → ∀ w ∈ Metric.ball c r, w ≠ c → H z = H w := by
    have hpc : PreconnectedSpace ↥(Metric.ball c r \ {c}) := Subtype.preconnectedSpace
      (isPathConnected_ball_diff_singleton c hr).isConnected.isPreconnected
    have hlc : IsLocallyConstant (fun q : ↥(Metric.ball c r \ {c}) => H q) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun q => ?_
      have hq := hloc q.1 q.2.1 q.2.2
      exact continuous_subtype_val.continuousAt.eventually hq
    intro z hz hzc w hw hwc
    exact hlc.apply_eq_of_preconnectedSpace ⟨z, hz, hzc⟩ ⟨w, hw, hwc⟩

  set z₁ : ℂ := c + (r / 2 : ℝ) with hz₁_def
  have hz₁ : z₁ ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_eq_norm, hz₁_def, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hz₁c : z₁ ≠ c := by
    rw [hz₁_def, Ne, add_eq_left]
    exact_mod_cast (by positivity : (r / 2 : ℝ) ≠ 0)
  set K : ℂ := H z₁ with hK_def
  have hK0 : K ≠ 0 :=
    div_ne_zero (X.expInt_ne_zero (hP z₁ hz₁ hz₁c).2.1) (hM_ne z₁ hz₁ hz₁c)
  have hfKM : ∀ z ∈ Metric.ball c r, z ≠ c → f z = K * M z := by
    intro z hz hzc
    have hHz : f z / M z = K := hconst z hz hzc z₁ hz₁ hz₁c
    rw [← hHz, div_mul_cancel₀ _ (hM_ne z hz hzc)]

  set G : ℂ → ℂ := fun z => K * u z ^ m * Complex.exp (Ψ z) with hG_def
  have hΨ_an : AnalyticAt ℂ Ψ c := DifferentiableOn.analyticAt
    (fun z hz => (hΨ z hz).differentiableAt.differentiableWithinAt) (Metric.ball_mem_nhds c hr)
  have hG_an : AnalyticAt ℂ G c := by
    have h1 : AnalyticAt ℂ (fun z => u z ^ m) c := hu_an.zpow hu0
    have h2 : AnalyticAt ℂ (fun z => Complex.exp (Ψ z)) c := hΨ_an.cexp
    exact (analyticAt_const.mul h1).mul h2
  have hG0 : G c ≠ 0 :=
    mul_ne_zero (mul_ne_zero hK0 (zpow_ne_zero _ hu0)) (Complex.exp_ne_zero _)
  have hev : ∀ᶠ z in 𝓝[≠] c, f z = (z - c) ^ m • G z := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds c hr] with z hz hzc
    rw [hfKM z hz hzc]
    simp only [hM_def, hG_def, smul_eq_mul]
    rw [(hP z hz hzc).2.2.2.2, mul_zpow]
    ring
  have hmero : MeromorphicAt f c := by
    have h1 : MeromorphicAt (fun z => (z - c) ^ m • G z) c :=
      ((analyticAt_id.sub analyticAt_const).meromorphicAt.zpow m).smul hG_an.meromorphicAt
    exact h1.congr (hev.mono fun z hz => hz.symm)
  exact ⟨hmero, (meromorphicOrderAt_eq_int_iff hmero).2 ⟨G, hG_an, hG0, hev⟩⟩

end Setup

end Main

end ExpIntegralProof

end AlgebraicCurve

open AlgebraicCurve.ExpIntegralProof in

/-- **The exponential map of a divisor**: a form of order at worst `-1` whose residues are the
values of `D`, with every loop period over a loop avoiding `D` an integral multiple of `2πi`, is
the logarithmic derivative of a meromorphic function of divisor `D`.  The pin's route: on the
complement of the support of `D`, which is path connected, the exponential of the path integral
from a base point does not depend on the path, and near each place it is `(z - z₀) ^ D v` times an
analytic nonvanishing factor, so its order is `D v`. -/
theorem AlgebraicCurve.exists_meromorphicOrderAt_eq_of_forall_pathIntegral_eq_two_pi_I_mul
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (D : Divisor ℂ F) (θ : Ω[F⁄ℂ]) (hθ : ∀ v : Place ℂ F, -1 ≤ v.ordDifferential θ)
    (hres : ∀ v : Place ℂ F, Place.evalAt v (v.dCoordFn * v.differentialCoeff θ) = (D v : ℂ))
    (hper : ∀ (P : Place ℂ F) (γ : Path P P), (∀ t, D (γ t) = 0) →
      ∃ m : ℤ, pathIntegral θ γ = 2 * Real.pi * Complex.I * m) :
    ∃ g : Place ℂ F → ℂ, ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => g ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt (fun z : ℂ => g ((extChartAt 𝓘(ℂ, ℂ) v).symm z))
          (extChartAt 𝓘(ℂ, ℂ) v v) = (D v : WithTop ℤ) := by
  have hF' : ExpIntegralProof.ChartCompatible F := hF

  obtain ⟨v⟩ := (inferInstance : Nonempty (Place ℂ F))
  have hSfin : ((D.support : Set (Place ℂ F))).Finite := D.support.finite_toSet
  obtain ⟨z, hz⟩ := (ExpIntegralProof.eventually_pf_of_eventually_nhdsWithin
    (P := fun u => u ∉ (D.support : Set (Place ℂ F))) v
    (ExpIntegralProof.eventually_nhdsWithin_compl_not_mem hSfin v)).exists
  let X : ExpIntegralProof.Setup F :=
    { hfg := hfg, hF := hF', D := D, θ := θ, hθ := hθ, hres := hres, hper := hper
      P₀ := (ExpIntegralProof.φ v).symm z
      hP₀ := by simpa [Finsupp.mem_support_iff] using hz }
  exact ⟨X.expInt, fun w => X.meromorphicAt_expInt w⟩

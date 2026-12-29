module

public import FLTForHuman.ModularCurve.ComplexPlaceDictionaryOf
public import FLTForHuman.ModularCurve.Period.RealizeOfMeromorphic
public import FLTForHuman.AlgebraicCurve.Place.ChartedSpace
public import FLTForHuman.AlgebraicCurve.Place.ChartAnalytic
public import FLTForHuman.AlgebraicCurve.AbelJacobi.ChartReading
public import FLTForHuman.AlgebraicCurve.AbelJacobi.Surface
public import FLTForHuman.ModularCurve.Analytic.JqModCIntegral
public import FLTForHuman.ModularCurve.RamificationGammaH
public import FLTForHuman.ModularCurve.ComplexPlaceDictionaryOrbit
public import FLTForHuman.ModularCurve.XH.Curve
public import FLTForHuman.ModularForms.EichlerShimura.PeriodIntegral
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Chart holomorphy of the complex-place dictionary map

Given `D : ComplexPlaceDictionaryOf Γ F₀` and the value-compatibility hypothesis
`ValueCompatible D`, this file proves analyticity and ramification order of the chart
coordinate along `D.pt`, continuity and the local chart form of `D.pt`, the local normal
form and the unramified local inverse, the projected segment path
`t ↦ D.pt (segmentPath τ₀ τ₁ t)`, and the specialization to `X_H(M)`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open UpperHalfPlane Filter Set Metric
open AlgebraicCurve
open scoped MatrixGroups Topology Manifold ContDiff

namespace PeriodDictionary

variable {Γ : Subgroup SL(2, ℤ)} {F₀ : IntermediateField ℚ (LaurentSeries ℚ)}

/-- The type of the complex function field attached to `F₀`. -/
abbrev CF (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) : Type :=
  ↥(ModularCurve.laurentBaseChange ℂ F₀)

/-- Value compatibility of the dictionary: at every place `D.pt τ`, the place evaluation
of an integral function is its modular realization at `τ`.  It is kept as an explicit
hypothesis here. -/
def ValueCompatible
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) : Prop :=
  ∀ (τ : ℍ) (x : CF F₀),
    x ∈ (D.pt τ).toValuationSubring →
      (D.pt τ).evalAt x = ModularCurve.realizeOf Γ (x : LaurentSeries ℂ) τ

/-- `realizeOf Γ x` read at `ofComplex z`. -/
abbrev rz (Γ : Subgroup SL(2, ℤ)) (F₀ : IntermediateField ℚ (LaurentSeries ℚ))
    (x : CF F₀) : ℂ → ℂ :=
  fun z : ℂ => ModularCurve.realizeOf Γ (x : LaurentSeries ℂ) (ofComplex z)

section Realize

variable [hT : Fact (ModularGroup.T ∈ Γ)] [hF₀ : Fact (F₀ = ModularCurve.qExpFunctionFieldC ℚ Γ)]

/-- The realization of every function-field element is meromorphic at every point of `ℍ`. -/
theorem meromorphicAt_rz (x : CF F₀) (τ : ℍ) :
    MeromorphicAt (rz Γ F₀ x) (τ : ℂ) := by
  simpa [rz] using ModularCurve.ComplexPlaceDictionaryOf.RealizeDerivOfAux.meromorphicAt_rz
    (Γ := Γ) (F₀ := F₀) x τ

/-- `realizeOf` is continuous at every point where its value is nonzero: the pair chosen in
the definition has a denominator nonzero at that point, so the realization agrees with an
analytic ratio on a neighbourhood. -/
theorem continuousAt_realizeOf_of_ne_zero {x : LaurentSeries ℂ} {τ : ℍ}
    (hx : ModularCurve.realizeOf Γ x τ ≠ 0) :
    ContinuousAt (fun w : ℍ => ModularCurve.realizeOf Γ x w) τ := by
  classical
  have hH : ∃ p : (k : ℤ) × (ModularForm Γ k × ModularForm Γ k),
      (p.2.2 : ℍ → ℂ) τ ≠ 0 ∧
        x * ((qExpansion 1 (p.2.2 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) =
          ((qExpansion 1 (p.2.1 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) := by
    by_contra h
    exact hx (ModularCurve.realizeOf_of_not Γ x τ h)
  set p := hH.choose with hp
  have hden : (p.2.2 : ℍ → ℂ) τ ≠ 0 := hH.choose_spec.1
  have hnum : x * ((qExpansion 1 (p.2.2 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) =
      ((qExpansion 1 (p.2.1 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) :=
    hH.choose_spec.2
  have hcont : ContinuousAt (fun w : ℍ => (p.2.1 : ℍ → ℂ) w / (p.2.2 : ℍ → ℂ) w) τ :=
    (ModularFormClass.holo p.2.1).continuous.continuousAt.div
      (ModularFormClass.holo p.2.2).continuous.continuousAt hden
  refine hcont.congr ?_
  filter_upwards [(ModularFormClass.holo p.2.2).continuous.continuousAt.eventually_ne hden] with w hw
  exact (ModularCurve.realizeOf_eq_div Γ hT.out p.2.1 p.2.2 x hnum w hw).symm

/-- A nonzero function-field element whose realization has nonnegative meromorphic order at
`τ₀` is integral at every place `D.pt τ` for `τ` near `τ₀`. -/
theorem eventually_mem_pt_of_meromorphicOrderAt_nonneg
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀)
    {x : CF F₀} (τ₀ : ℍ)
    (hord : 0 ≤ meromorphicOrderAt (rz Γ F₀ x) (τ₀ : ℂ)) :
    ∀ᶠ τ : ℍ in 𝓝 τ₀, x ∈ (D.pt τ).toValuationSubring := by
  have hmero : MeromorphicAt (rz Γ F₀ x) (τ₀ : ℂ) := meromorphicAt_rz x τ₀
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hmero hord
  have hbd : ∀ᶠ z in 𝓝[≠] (τ₀ : ℂ), ‖rz Γ F₀ x z‖ ≤ ‖c‖ + 1 := by
    have hball := hc.norm.eventually
      (Metric.ball_mem_nhds ‖c‖ (by positivity : (0 : ℝ) < 1))
    filter_upwards [hball] with z hz
    have hlt : dist (‖rz Γ F₀ x z‖) ‖c‖ < 1 := by simpa [Metric.mem_ball] using hz
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).2]
  have hbd' : ∀ᶠ z in 𝓝 (τ₀ : ℂ), z ≠ (τ₀ : ℂ) → ‖rz Γ F₀ x z‖ ≤ ‖c‖ + 1 :=
    eventually_nhdsWithin_iff.mp hbd
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff_ball.mp hbd'
  have hcontval : ContinuousAt (fun τ : ℍ => (τ : ℂ)) τ₀ :=
    UpperHalfPlane.continuous_coe.continuousAt
  have hnear : ∀ᶠ τ : ℍ in 𝓝 τ₀, dist (τ : ℂ) τ₀ < δ / 2 := by
    have hmem : Metric.ball (τ₀ : ℂ) (δ / 2) ∈ 𝓝 ((τ₀ : ℍ) : ℂ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity))
    filter_upwards [hcontval.preimage_mem_nhds hmem] with τ hτ
    simpa [Metric.mem_ball] using hτ
  filter_upwards [hnear] with τ hτ
  rw [D.mem_pt_iff τ x]
  refine isBoundedUnder_of_eventually_le (a := ‖c‖ + 1) ?_
  have hτball : ∀ᶠ z : ℍ in 𝓝[≠] τ, dist (z : ℂ) (τ₀ : ℂ) < δ := by
    have hpre : ∀ᶠ z : ℍ in 𝓝 τ, dist (z : ℂ) (τ : ℂ) < δ / 2 := by
      have hmem : Metric.ball (τ : ℂ) (δ / 2) ∈ 𝓝 ((τ : ℍ) : ℂ) :=
        Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity))
      exact UpperHalfPlane.continuous_coe.continuousAt.preimage_mem_nhds hmem
    filter_upwards [mem_nhdsWithin_of_mem_nhds hpre] with z hz
    have h1 : dist (z : ℂ) (τ : ℂ) < δ / 2 := by simpa [Metric.mem_ball] using hz
    calc dist (z : ℂ) (τ₀ : ℂ) ≤ dist (z : ℂ) (τ : ℂ) + dist (τ : ℂ) (τ₀ : ℂ) :=
          dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add h1 hτ
      _ = δ := by ring
  have hz₀ : ∀ᶠ z : ℍ in 𝓝[≠] τ, (z : ℂ) ≠ (τ₀ : ℂ) := by
    by_cases hττ₀ : τ = τ₀
    · subst hττ₀
      filter_upwards [self_mem_nhdsWithin] with z hz h
      exact hz (by simpa using UpperHalfPlane.coe_inj.mp h)
    · have hneτ : (τ : ℂ) ≠ (τ₀ : ℂ) := fun h => hττ₀ (UpperHalfPlane.coe_inj.mp h)
      have hopen : IsOpen {z : ℍ | (z : ℂ) ≠ (τ₀ : ℂ)} :=
        (isOpen_ne (x := (τ₀ : ℂ))).preimage UpperHalfPlane.continuous_coe
      exact nhdsWithin_le_nhds (hopen.mem_nhds hneτ)
  filter_upwards [hτball, hz₀] with z hz hzne
  have hreal : ModularCurve.realizeOf Γ (x : LaurentSeries ℂ) z = rz Γ F₀ x (z : ℂ) := by
    rw [rz, ofComplex_apply]
  rw [hreal]
  exact hδball (z : ℂ) (by simpa [Metric.mem_ball] using hz) hzne

/-- The realization of a local parameter (a function of order `1` at `v = D.pt τ₀`) is
analytic at `τ₀`. -/
theorem analyticAt_rz_of_ord_one
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (hVC : ValueCompatible D)
    (τ₀ : ℍ) {π : CF F₀} (hπord : (D.pt τ₀).ord π = 1) :
    AnalyticAt ℂ (rz Γ F₀ π) (τ₀ : ℂ) := by
  have hπ0 : π ≠ 0 := Place.ne_zero_of_ord_eq_one (D.pt τ₀) hπord
  have hπmem : π ∈ (D.pt τ₀).toValuationSubring :=
    Place.mem_of_ord_nonneg (D.pt τ₀) hπ0 (by rw [hπord]; norm_num)
  have hval : rz Γ F₀ π (τ₀ : ℂ) = 0 := by
    rw [rz, ofComplex_apply, ← hVC τ₀ π hπmem]
    exact Place.evalAt_eq_zero_of_ord_pos (D.pt τ₀) hπ0 (by rw [hπord]; norm_num)
  have hmero : MeromorphicAt (rz Γ F₀ π) (τ₀ : ℂ) := meromorphicAt_rz π τ₀
  have horder : meromorphicOrderAt (rz Γ F₀ π) (τ₀ : ℂ) =
      ((D.ramification τ₀ : ℤ) : WithTop ℤ) := by
    have h := D.meromorphicOrderAt_realizeOf τ₀ π hπ0
    change meromorphicOrderAt (rz Γ F₀ π) (τ₀ : ℂ) =
      (((D.ramification τ₀ : ℤ) * (D.pt τ₀).ord π : ℤ) : WithTop ℤ) at h
    rw [h, hπord, mul_one]
  have hpos : 0 < meromorphicOrderAt (rz Γ F₀ π) (τ₀ : ℂ) := by
    rw [horder]
    exact_mod_cast D.ramification_pos τ₀
  have htend : Tendsto (rz Γ F₀ π) (𝓝[≠] (τ₀ : ℂ)) (𝓝 0) :=
    tendsto_zero_of_meromorphicOrderAt_pos hpos
  have hcont : ContinuousAt (rz Γ F₀ π) (τ₀ : ℂ) := by
    rw [continuousAt_iff_punctured_nhds, hval]
    exact htend
  exact hmero.analyticAt hcont

/-- Near `τ₀`, the place evaluation of a local parameter equals its modular realization as a
function of the complex coordinate. -/
theorem eventually_chart_eq_rz
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (hVC : ValueCompatible D)
    (τ₀ : ℍ) {π : CF F₀} (hπord : (D.pt τ₀).ord π = 1) :
    (fun z : ℂ => (D.pt (ofComplex z)).evalAt π) =ᶠ[𝓝 (τ₀ : ℂ)] rz Γ F₀ π := by
  have hπ0 : π ≠ 0 := Place.ne_zero_of_ord_eq_one (D.pt τ₀) hπord
  have hord : 0 ≤ meromorphicOrderAt (rz Γ F₀ π) (τ₀ : ℂ) := by
    have h := D.meromorphicOrderAt_realizeOf τ₀ π hπ0
    change meromorphicOrderAt (rz Γ F₀ π) (τ₀ : ℂ) =
      (((D.ramification τ₀ : ℤ) * (D.pt τ₀).ord π : ℤ) : WithTop ℤ) at h
    rw [h, hπord, mul_one]
    exact_mod_cast (D.ramification_pos τ₀).le
  have hmem : ∀ᶠ τ : ℍ in 𝓝 τ₀, π ∈ (D.pt τ).toValuationSubring :=
    eventually_mem_pt_of_meromorphicOrderAt_nonneg D τ₀ hord
  have hbase : Tendsto ofComplex (𝓝 (τ₀ : ℂ)) (𝓝 τ₀) := by
    have h := (ModularCurve.IntegralGammaAux.continuousAt_ofComplex τ₀.im_pos).tendsto
    rwa [ofComplex_apply] at h
  filter_upwards [hbase.eventually hmem] with z hz
  exact hVC (ofComplex z) π hz

/-- **The chart coordinate of `D.pt` is analytic.**  For a local parameter `π` at `v = D.pt τ₀`
the scalar function `z ↦ (D.pt (ofComplex z)).evalAt π` is analytic at `τ₀`. -/
theorem analyticAt_evalAt_pt
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (hVC : ValueCompatible D)
    (τ₀ : ℍ) {π : CF F₀} (hπord : (D.pt τ₀).ord π = 1) :
    AnalyticAt ℂ (fun z : ℂ => (D.pt (ofComplex z)).evalAt π) (τ₀ : ℂ) :=
  (analyticAt_rz_of_ord_one D hVC τ₀ hπord).congr
    (eventually_chart_eq_rz D hVC τ₀ hπord).symm

/-- **The order of the chart coordinate.**  Along `D.pt`, a local parameter evaluates to a
function whose meromorphic order at `τ₀` is the ramification index. -/
theorem meromorphicOrderAt_evalAt_pt
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (hVC : ValueCompatible D)
    (τ₀ : ℍ) {π : CF F₀} (hπord : (D.pt τ₀).ord π = 1) :
    meromorphicOrderAt (fun z : ℂ => (D.pt (ofComplex z)).evalAt π) (τ₀ : ℂ) =
      ((D.ramification τ₀ : ℤ) : WithTop ℤ) := by
  have hπ0 : π ≠ 0 := Place.ne_zero_of_ord_eq_one (D.pt τ₀) hπord
  rw [meromorphicOrderAt_congr
    ((eventually_chart_eq_rz D hVC τ₀ hπord).filter_mono nhdsWithin_le_nhds)]
  have h := D.meromorphicOrderAt_realizeOf τ₀ π hπ0
  change meromorphicOrderAt (rz Γ F₀ π) (τ₀ : ℂ) =
    (((D.ramification τ₀ : ℤ) * (D.pt τ₀).ord π : ℤ) : WithTop ℤ) at h
  rw [h, hπord, mul_one]

/-- The analytic order of the chart coordinate at `τ₀` is the ramification index. -/
theorem analyticOrderAt_evalAt_pt
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (hVC : ValueCompatible D)
    (τ₀ : ℍ) {π : CF F₀} (hπord : (D.pt τ₀).ord π = 1) :
    analyticOrderAt (fun z : ℂ => (D.pt (ofComplex z)).evalAt π) (τ₀ : ℂ) =
      (D.ramification τ₀ : ℕ∞) := by
  have hA := analyticAt_evalAt_pt D hVC τ₀ hπord
  have hmap : (analyticOrderAt (fun z : ℂ => (D.pt (ofComplex z)).evalAt π) (τ₀ : ℂ)).map
      (↑· : ℕ → ℤ) = ((D.ramification τ₀ : ℤ) : WithTop ℤ) := by
    rw [← hA.meromorphicOrderAt_eq]
    exact meromorphicOrderAt_evalAt_pt D hVC τ₀ hπord
  obtain ⟨htop, hk⟩ := AlgebraicCurve.FibreSumProof.enat_map_eq_coe hmap
  have hnat : analyticOrderNatAt (fun z : ℂ => (D.pt (ofComplex z)).evalAt π) (τ₀ : ℂ) =
      D.ramification τ₀ := by
    rw [analyticOrderNatAt]
    exact_mod_cast hk
  calc analyticOrderAt (fun z : ℂ => (D.pt (ofComplex z)).evalAt π) (τ₀ : ℂ)
      = ((analyticOrderNatAt (fun z : ℂ => (D.pt (ofComplex z)).evalAt π) (τ₀ : ℂ) : ℕ) : ℕ∞) :=
        (Nat.cast_analyticOrderNatAt htop).symm
    _ = (D.ramification τ₀ : ℕ∞) := by rw [hnat]

/-- The chart coordinate factors as a power `(z - τ₀) ^ e` times a nonvanishing analytic
unit. -/
theorem exists_chart_pt_factor
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (hVC : ValueCompatible D)
    (τ₀ : ℍ) {π : CF F₀} (hπord : (D.pt τ₀).ord π = 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ₀ : ℂ) ∧ g τ₀ ≠ 0 ∧
      (fun z : ℂ => (D.pt (ofComplex z)).evalAt π) =ᶠ[𝓝 (τ₀ : ℂ)]
        fun z => (z - (τ₀ : ℂ)) ^ D.ramification τ₀ * g z := by
  have hA := analyticAt_evalAt_pt D hVC τ₀ hπord
  have hord : analyticOrderAt (fun z : ℂ => (D.pt (ofComplex z)).evalAt π) (τ₀ : ℂ) =
      ((D.ramification τ₀ : ℕ) : ℕ∞) := by
    rw [analyticOrderAt_evalAt_pt D hVC τ₀ hπord]
  obtain ⟨g, hg_an, hg_ne, hg_eq⟩ :=
    (AnalyticAt.analyticOrderAt_eq_natCast hA).mp hord
  refine ⟨g, hg_an, hg_ne, hg_eq.mono fun z hz => ?_⟩
  show (D.pt (ofComplex z)).evalAt π = _
  rw [hz, smul_eq_mul]


end Realize

section Continuity

variable [IsFunctionField ℂ (CF F₀)]
variable [hT : Fact (ModularGroup.T ∈ Γ)]
variable [hF₀ : Fact (F₀ = ModularCurve.qExpFunctionFieldC ℚ Γ)]

/-- The local parameter at the place `D.pt τ₀` coming from the chart data on
`Place ℂ (CF F₀)`. -/
abbrev localParam (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (τ₀ : ℍ) : CF F₀ :=
  (surface (CF F₀)).t (D.pt τ₀)

/-- The local parameter at a place has order one. -/
theorem ord_localParam (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (τ₀ : ℍ) :
    (D.pt τ₀).ord (localParam D τ₀) = 1 := by
  have h := (surface (CF F₀)).ord_t (D.pt τ₀) 0
    (Metric.mem_ball_self ((surface (CF F₀)).ρ_pos (D.pt τ₀)))
  rw [(surface (CF F₀)).γ_zero (D.pt τ₀), map_zero, sub_zero] at h
  exact h

/-- **Continuity of the dictionary map `D.pt` at every point of `ℍ`.**  The map is separated
from any place `w ≠ D.pt τ₀` by a function which is a unit at `D.pt τ₀` and has a pole at
`w`: near `τ₀` its realization is continuous and nonzero, while a pole at `w` forces large
values near `w`. -/
theorem continuousAt_pt
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (hVC : ValueCompatible D) (τ₀ : ℍ) :
    ContinuousAt (fun τ : ℍ => D.pt τ) τ₀ := by
  classical
  set v : Place ℂ (CF F₀) := D.pt τ₀ with hv
  rw [ContinuousAt]
  change Tendsto (fun τ : ℍ => D.pt τ) (𝓝 τ₀) (𝓝 v)
  by_contra hnot
  obtain ⟨s, hs, hfreq⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.1 hnot
  obtain ⟨U, hUs, hUo, hvU⟩ := mem_nhds_iff.1 hs
  have hfreqU : ∃ᶠ τ in 𝓝 τ₀, D.pt τ ∈ Uᶜ :=
    hfreq.mono fun τ hτ hU => hτ (hUs hU)
  have hKc : IsCompact (Uᶜ : Set (Place ℂ (CF F₀))) := hUo.isClosed_compl.isCompact
  obtain ⟨w, hwU, hclust⟩ := hKc.exists_mapClusterPt_of_frequently hfreqU
  have hwv : w ≠ v := fun h => by
    rw [h] at hwU
    exact hwU hvU

  obtain ⟨f, hf0, hford⟩ := Place.exists_forall_ord_eq_finset ({v, w} : Finset (Place ℂ (CF F₀)))
    (fun x => if x = v then (0 : ℤ) else (-1 : ℤ))
  have hfv : v.ord f = 0 := by simpa using hford v (by simp)
  have hfw : w.ord f = -1 := by simpa [hwv] using hford w (by simp)
  have hrat : ∀ u : Place ℂ (CF F₀), u.IsRational := fun u => Place.isRational_of_isCurveOver u
  set c : ℂ := v.evalAt f with hc
  have hc_ne : c ≠ 0 := Place.evalAt_ne_zero v (hrat v) hf0 hfv
  have hfvmem : f ∈ v.toValuationSubring :=
    Place.mem_of_ord_nonneg v hf0 (by rw [hfv])
  have hreal_eq : ModularCurve.realizeOf Γ (f : LaurentSeries ℂ) τ₀ = c := by
    have h := (hVC τ₀ f (by simpa [hv] using hfvmem)).symm
    simpa [hv, hc] using h
  have hord_f : meromorphicOrderAt (rz Γ F₀ f) (τ₀ : ℂ) = 0 := by
    have h := D.meromorphicOrderAt_realizeOf τ₀ f hf0
    change meromorphicOrderAt (rz Γ F₀ f) (τ₀ : ℂ) =
      (((D.ramification τ₀ : ℤ) * (D.pt τ₀).ord f : ℤ) : WithTop ℤ) at h
    have hordv : (D.pt τ₀).ord f = 0 := by simpa [hv] using hfv
    rw [h, hordv, mul_zero]
    simp
  have hmem_eval : ∀ᶠ τ : ℍ in 𝓝 τ₀,
      f ∈ (D.pt τ).toValuationSubring ∧
        (D.pt τ).evalAt f = ModularCurve.realizeOf Γ (f : LaurentSeries ℂ) τ := by
    have hmem : ∀ᶠ τ : ℍ in 𝓝 τ₀, f ∈ (D.pt τ).toValuationSubring :=
      eventually_mem_pt_of_meromorphicOrderAt_nonneg D τ₀ (le_of_eq hord_f.symm)
    filter_upwards [hmem] with τ hτ
    exact ⟨hτ, hVC τ f hτ⟩
  have hcont_f : ContinuousAt (fun τ : ℍ => ModularCurve.realizeOf Γ (f : LaurentSeries ℂ) τ) τ₀ :=
    continuousAt_realizeOf_of_ne_zero (by rw [hreal_eq]; exact hc_ne)
  have hev_close_real : ∀ᶠ τ : ℍ in 𝓝 τ₀,
      ‖ModularCurve.realizeOf Γ (f : LaurentSeries ℂ) τ - c‖ < ‖c‖ / 2 := by
    have hlim : Tendsto
        (fun τ : ℍ => ‖ModularCurve.realizeOf Γ (f : LaurentSeries ℂ) τ - c‖) (𝓝 τ₀) (𝓝 0) := by
      have hconst : ContinuousAt (fun _ : ℍ => c) τ₀ := continuousAt_const
      have hsub : ContinuousAt
          (fun τ : ℍ => ModularCurve.realizeOf Γ (f : LaurentSeries ℂ) τ - c) τ₀ :=
        hcont_f.sub hconst
      have h := hsub.norm.tendsto
      rwa [hreal_eq, sub_self, norm_zero] at h
    have hmem := hlim.eventually (Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < ‖c‖ / 2))
    filter_upwards [hmem] with τ hτ
    have hlt : dist (‖ModularCurve.realizeOf Γ (f : LaurentSeries ℂ) τ - c‖) 0 < ‖c‖ / 2 := by
      simpa [Metric.mem_ball] using hτ
    simpa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hlt

  set U₀ : Set (Place ℂ (CF F₀)) :=
    {P | f ∈ P.toValuationSubring ∧ ‖P.evalAt f - c‖ < ‖c‖ / 2} with hU₀def
  have hU₀open : IsOpen U₀ := by
    have hSopen : IsOpen {P : Place ℂ (CF F₀) | f ∈ P.toValuationSubring} :=
      Place.isOpen_setOf_mem_toValuationSubring (F := CF F₀) hf0
    have hcontOn : ContinuousOn (fun P : Place ℂ (CF F₀) => ‖P.evalAt f - c‖)
        {P : Place ℂ (CF F₀) | f ∈ P.toValuationSubring} := by
      intro P hP
      have hcont : ContinuousAt (fun P : Place ℂ (CF F₀) => P.evalAt f) P :=
        AlgebraicCurve.FibreSumProof.continuousAt_evalAt (chartsRead (CF F₀)) P hP
      exact ((hcont.sub continuousAt_const).norm).continuousWithinAt
    have hIio : IsOpen {x : ℝ | x < ‖c‖ / 2} :=
      isOpen_lt (f := fun x : ℝ => x) (g := fun _ : ℝ => ‖c‖ / 2) continuous_id continuous_const
    have hpre := hcontOn.isOpen_inter_preimage hSopen hIio
    convert hpre using 1
    ext P
    simp [U₀]
  have hvU₀ : v ∈ U₀ := by
    refine ⟨hfvmem, ?_⟩
    have hcv : v.evalAt f = c := by rw [hc]
    rw [hcv, sub_self, norm_zero]
    positivity
  have hwU₀ : w ∉ U₀ := by
    intro hw
    have hwf : f ∉ w.toValuationSubring :=
      (Place.not_mem_iff_ord_neg w hf0).mpr (by rw [hfw]; norm_num)
    exact hwf hw.1
  have htail : ∀ᶠ τ : ℍ in 𝓝 τ₀, D.pt τ ∈ U₀ := by
    filter_upwards [hmem_eval, hev_close_real] with τ hτ hclose
    refine ⟨hτ.1, ?_⟩
    rw [hτ.2]
    exact hclose

  set φ := extChartAt 𝓘(ℂ, ℂ) w with hφdef
  set z₀ : ℂ := φ w with hz₀
  have hread := chartsRead (CF F₀) f hf0 w
  have hread_ord : meromorphicOrderAt
      (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) w).symm z) f) z₀ =
      ((-1 : ℤ) : WithTop ℤ) := by
    have h := hread.2
    change meromorphicOrderAt
      (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) w).symm z) f) z₀ =
      (w.ord f : WithTop ℤ) at h
    rw [h, hfw]
  obtain ⟨g, hg_an, hg_ne, hg_eq⟩ :=
    (meromorphicOrderAt_eq_int_iff hread.1).mp hread_ord
  have hg_near : ∀ᶠ z in 𝓝 z₀, ‖g z₀‖ / 2 < ‖g z‖ := by
    have hcontg : ContinuousAt (fun z : ℂ => ‖g z‖) z₀ := hg_an.continuousAt.norm
    have hpos : 0 < ‖g z₀‖ := norm_pos_iff.mpr hg_ne
    exact hcontg.eventually (lt_mem_nhds (by linarith))
  have hcomb : ∀ᶠ z in 𝓝 z₀, z ≠ z₀ →
      (‖g z₀‖ / 2 < ‖g z‖) ∧
        Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) w).symm z) f = (z - z₀) ^ (-1 : ℤ) • g z := by
    filter_upwards [hg_near, eventually_nhdsWithin_iff.mp hg_eq] with z hz heq hzne
    exact ⟨hz, heq hzne⟩
  obtain ⟨δ₁, hδ₁, hδ₁ball⟩ := Metric.eventually_nhds_iff_ball.mp hcomb
  let δ₂ : ℝ := ‖g z₀‖ / (4 * ‖c‖ + 1)
  have hδ₂pos : 0 < δ₂ := by
    have hg0pos : 0 < ‖g z₀‖ := norm_pos_iff.mpr hg_ne
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
    positivity
  let δ : ℝ := min δ₁ δ₂
  have hδpos : 0 < δ := lt_min hδ₁ hδ₂pos
  set N : Set (Place ℂ (CF F₀)) := φ.source ∩ φ ⁻¹' Metric.ball z₀ δ with hNdef
  have hNopen : IsOpen N := by
    have hcontOn : ContinuousOn φ φ.source := continuousOn_extChartAt w
    exact hcontOn.isOpen_inter_preimage (isOpen_extChartAt_source w) Metric.isOpen_ball
  have hwN : w ∈ N := by
    refine ⟨mem_extChartAt_source w, ?_⟩
    show dist (φ w) z₀ < δ
    rw [show φ w = z₀ from rfl]
    exact Metric.mem_ball_self hδpos
  have hNdisj : ∀ P : Place ℂ (CF F₀), P ∈ N → P ∉ U₀ := by
    intro P hPN hPU
    by_cases hPw : P = w
    · exact hwU₀ (hPw ▸ hPU)
    · have hPsrc : P ∈ φ.source := hPN.1
      set z : ℂ := φ P with hz
      have hzball : z ∈ Metric.ball z₀ δ := hPN.2
      have hzne : z ≠ z₀ := by
        intro hzz
        apply hPw
        have h1 : φ.symm z = P := φ.left_inv hPsrc
        have h2 : φ.symm z = w := by
          rw [hzz]
          exact φ.left_inv (mem_extChartAt_source w)
        exact h1.symm.trans h2
      have hdist_lt : dist z z₀ < δ := by simpa [Metric.mem_ball] using hzball
      have hδ1_lt : dist z z₀ < δ₁ := lt_of_lt_of_le hdist_lt (min_le_left _ _)
      obtain ⟨hgz, hzeq⟩ := hδ₁ball z hδ1_lt hzne
      have hnorm_aux : ‖(z - z₀) ^ (-1 : ℤ) • g z‖ = ‖z - z₀‖⁻¹ * ‖g z‖ := by
        rw [norm_smul, norm_zpow, zpow_neg, zpow_one]
      have hnorm_gt : 2 * ‖c‖ < ‖Place.evalAt (φ.symm z) f‖ := by
        rw [hzeq, hnorm_aux]
        have hdpos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne)
        have hδ2_lt : ‖z - z₀‖ < δ₂ := by
          have hdist := dist_eq_norm z z₀
          have := lt_of_lt_of_le hdist_lt (min_le_right δ₁ δ₂)
          rwa [hdist] at this
        have hmul : (2 * ‖c‖) * ‖z - z₀‖ < ‖g z‖ := by
          have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
          have hg0pos : 0 < ‖g z₀‖ := norm_pos_iff.mpr hg_ne
          have h1 : (2 * ‖c‖) * ‖z - z₀‖ < (2 * ‖c‖) * δ₂ :=
            mul_lt_mul_of_pos_left hδ2_lt (by positivity)
          have h2 : (2 * ‖c‖) * δ₂ < ‖g z₀‖ / 2 := by
            change (2 * ‖c‖) * (‖g z₀‖ / (4 * ‖c‖ + 1)) < ‖g z₀‖ / 2
            field_simp
            nlinarith
          linarith
        have hdiv : ‖z - z₀‖⁻¹ * ‖g z‖ = ‖g z‖ / ‖z - z₀‖ := by
          rw [div_eq_mul_inv, mul_comm]
        rw [hdiv]
        exact (lt_div_iff₀ hdpos).mpr hmul
      have hPval : Place.evalAt (φ.symm z) f = P.evalAt f := by
        rw [show φ.symm z = P from φ.left_inv hPsrc]
      have hnormP : 2 * ‖c‖ < ‖P.evalAt f‖ := by rwa [hPval] at hnorm_gt
      have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
      have htri : ‖P.evalAt f‖ - ‖c‖ ≤ ‖P.evalAt f - c‖ := norm_sub_norm_le _ _
      linarith [hPU.2]

  obtain ⟨τ, hτN, hτU⟩ :=
    (((mapClusterPt_iff_frequently.1 hclust) N (hNopen.mem_nhds hwN)).and_eventually htail).exists
  exact hNdisj (D.pt τ) hτN hτU

/-- **The dictionary map `D.pt : ℍ → Place ℂ (CF F₀)` is continuous.** -/
theorem continuous_pt
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (hVC : ValueCompatible D) :
    Continuous (fun τ : ℍ => D.pt τ) :=
  continuous_iff_continuousAt.mpr fun τ₀ => continuousAt_pt D hVC τ₀

/-- **Chart-source membership of `D.pt`.**  Near `τ₀`, the place `D.pt τ` lies in the chart
source centred at `D.pt τ₀`. -/
theorem eventually_mem_chart_source
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (hVC : ValueCompatible D) (τ₀ : ℍ) :
    ∀ᶠ τ : ℍ in 𝓝 τ₀,
      D.pt τ ∈ ((surface (CF F₀)).chart (D.pt τ₀)).source := by
  have hcont := continuousAt_pt D hVC τ₀
  have hmem : ∀ᶠ τ : ℍ in 𝓝 τ₀,
      D.pt τ ∈ (chartAt ℂ (D.pt τ₀)).source :=
    hcont.preimage_mem_nhds
      ((chartAt ℂ (D.pt τ₀)).open_source.mem_nhds (mem_chart_source ℂ _))
  filter_upwards [hmem] with τ hτ
  exact hτ

/-- **Local chart form of `D.pt`.**  Near `τ₀`, `D.pt τ` is read by the chart at `D.pt τ₀`
and recovered from its chart coordinate by the branch `γ`. -/
theorem eventually_pt_eq_chart
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (hVC : ValueCompatible D) (τ₀ : ℍ) :
    ∀ᶠ τ : ℍ in 𝓝 τ₀,
      D.pt τ ∈ ((surface (CF F₀)).chart (D.pt τ₀)).source ∧
        D.pt τ = (surface (CF F₀)).γ (D.pt τ₀)
          ((surface (CF F₀)).chart (D.pt τ₀) (D.pt τ)) := by
  filter_upwards [eventually_mem_chart_source D hVC τ₀] with τ hτ
  refine ⟨hτ, ?_⟩
  exact (((surface (CF F₀)).chart (D.pt τ₀)).left_inv hτ).symm

/-- **Analyticity of the chart coordinate** at the place `D.pt τ₀`. -/
theorem analyticAt_chart_pt
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (hVC : ValueCompatible D) (τ₀ : ℍ) :
    AnalyticAt ℂ
      (fun z : ℂ => (surface (CF F₀)).chart (D.pt τ₀) (D.pt (ofComplex z))) (τ₀ : ℂ) :=
  analyticAt_evalAt_pt D hVC τ₀ (ord_localParam D τ₀)

/-- **The order of the chart coordinate** is the ramification index. -/
theorem meromorphicOrderAt_chart_pt
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (hVC : ValueCompatible D) (τ₀ : ℍ) :
    meromorphicOrderAt
        (fun z : ℂ => (surface (CF F₀)).chart (D.pt τ₀) (D.pt (ofComplex z))) (τ₀ : ℂ) =
      ((D.ramification τ₀ : ℤ) : WithTop ℤ) :=
  meromorphicOrderAt_evalAt_pt D hVC τ₀ (ord_localParam D τ₀)

/-- The analytic order of the chart coordinate at `τ₀` is the ramification index. -/
theorem analyticOrderAt_chart_pt
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (hVC : ValueCompatible D) (τ₀ : ℍ) :
    analyticOrderAt
        (fun z : ℂ => (surface (CF F₀)).chart (D.pt τ₀) (D.pt (ofComplex z))) (τ₀ : ℂ) =
      (D.ramification τ₀ : ℕ∞) :=
  analyticOrderAt_evalAt_pt D hVC τ₀ (ord_localParam D τ₀)

/-- The chart coordinate factors as `(z - τ₀) ^ e` times a nonvanishing analytic unit. -/
theorem exists_chart_coord_factor
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (hVC : ValueCompatible D) (τ₀ : ℍ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ₀ : ℂ) ∧ g τ₀ ≠ 0 ∧
      (fun z : ℂ => (surface (CF F₀)).chart (D.pt τ₀) (D.pt (ofComplex z))) =ᶠ[𝓝 (τ₀ : ℂ)]
        fun z => (z - (τ₀ : ℂ)) ^ D.ramification τ₀ * g z :=
  exists_chart_pt_factor D hVC τ₀ (ord_localParam D τ₀)

/-- **The chart coordinate has nonzero derivative exactly at unramified points.** -/
theorem deriv_chart_pt_ne_zero_iff
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (hVC : ValueCompatible D) (τ₀ : ℍ) :
    deriv (fun z : ℂ => (surface (CF F₀)).chart (D.pt τ₀) (D.pt (ofComplex z))) (τ₀ : ℂ) ≠ 0 ↔
      D.ramification τ₀ = 1 := by
  have hA := analyticAt_chart_pt D hVC τ₀
  have hord := analyticOrderAt_chart_pt D hVC τ₀
  constructor
  · intro hder
    by_contra hne
    have hpos := D.ramification_pos τ₀
    have hge2 : 2 ≤ D.ramification τ₀ := by omega
    have horder : analyticOrderAt
        (fun z : ℂ => (surface (CF F₀)).chart (D.pt τ₀) (D.pt (ofComplex z))) (τ₀ : ℂ) =
        (D.ramification τ₀ - 1 : ℕ) + 1 := by
      rw [hord]
      norm_cast
      omega
    have h2 : analyticOrderAt
        (deriv fun z : ℂ => (surface (CF F₀)).chart (D.pt τ₀) (D.pt (ofComplex z))) (τ₀ : ℂ) =
        (D.ramification τ₀ - 1 : ℕ) :=
      analyticOrderAt_deriv_of_pos hA horder
    have hne0 : analyticOrderAt
        (deriv fun z : ℂ => (surface (CF F₀)).chart (D.pt τ₀) (D.pt (ofComplex z))) (τ₀ : ℂ) ≠ 0 := by
      rw [h2]
      exact_mod_cast (show D.ramification τ₀ - 1 ≠ 0 by omega)
    exact hne0 ((hA.deriv).analyticOrderAt_eq_zero.mpr hder)
  · intro hram
    have horder : analyticOrderAt
        (fun z : ℂ => (surface (CF F₀)).chart (D.pt τ₀) (D.pt (ofComplex z))) (τ₀ : ℂ) =
        (0 : ℕ) + 1 := by
      rw [hord, hram]
      norm_num
    have h2 : analyticOrderAt
        (deriv fun z : ℂ => (surface (CF F₀)).chart (D.pt τ₀) (D.pt (ofComplex z))) (τ₀ : ℂ) =
        (0 : ℕ) :=
      analyticOrderAt_deriv_of_pos hA horder
    exact (hA.deriv).analyticOrderAt_eq_zero.mp (by exact_mod_cast h2)


/-- **The projected segment path.**  The image under `D.pt` of the straight segment in `ℍ` is a
path in the place space. -/
def projectedSegmentPath
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (hVC : ValueCompatible D)
    (τ₀ τ₁ : ℍ) : Path (D.pt τ₀) (D.pt τ₁) where
  toFun t := D.pt (ModularCurve.segmentPath τ₀ τ₁ (t : ℝ))
  continuous_toFun := (continuous_pt D hVC).comp
    ((ModularCurve.continuous_segmentPath τ₀ τ₁).comp continuous_subtype_val)
  source' := by
    have h : ModularCurve.segmentPath τ₀ τ₁ ((0 : unitInterval) : ℝ) = τ₀ := by
      apply UpperHalfPlane.coe_inj.mp
      simp [ModularCurve.segmentPath, ModularCurve.segmentPoint, ModularCurve.clamp01]
    rw [h]
  target' := by
    have h : ModularCurve.segmentPath τ₀ τ₁ ((1 : unitInterval) : ℝ) = τ₁ := by
      apply UpperHalfPlane.coe_inj.mp
      simp [ModularCurve.segmentPath, ModularCurve.segmentPoint, ModularCurve.clamp01]
    rw [h]

@[simp]
theorem projectedSegmentPath_apply
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (hVC : ValueCompatible D)
    (τ₀ τ₁ : ℍ) (t : unitInterval) :
    projectedSegmentPath D hVC τ₀ τ₁ t =
      D.pt (ModularCurve.segmentPath τ₀ τ₁ (t : ℝ)) :=
  rfl

/-- The projected segment is a path joining `D.pt τ₀` to `D.pt τ₁`. -/
theorem exists_projected_segment_path
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (hVC : ValueCompatible D)
    (τ₀ τ₁ : ℍ) :
    ∃ σ : Path (D.pt τ₀) (D.pt τ₁),
      ∀ t : unitInterval, σ t = D.pt (ModularCurve.segmentPath τ₀ τ₁ (t : ℝ)) :=
  ⟨projectedSegmentPath D hVC τ₀ τ₁, projectedSegmentPath_apply D hVC τ₀ τ₁⟩


/-- **Local biholomorphism at unramified points.**  If `D.ramification τ₀ = 1`, then the chart
coordinate of `D.pt` near `τ₀` has an analytic local inverse `G` at `0`.  `G` is a right
inverse of the chart coordinate near `τ₀`, and near `0` it is a left inverse in the chart at
`D.pt τ₀`: `P.γ v u = D.pt (ofComplex (G u))`. -/
theorem exists_local_inverse_of_ramification_eq_one
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (hVC : ValueCompatible D)
    (τ₀ : ℍ) (hram : D.ramification τ₀ = 1) :
    ∃ G : ℂ → ℂ,
      AnalyticAt ℂ G 0 ∧ G 0 = (τ₀ : ℂ) ∧
      (∀ᶠ τ : ℍ in 𝓝 τ₀,
        G ((surface (CF F₀)).chart (D.pt τ₀) (D.pt τ)) = (τ : ℂ)) ∧
      (∀ᶠ u : ℂ in 𝓝 0,
        0 < (G u).im ∧
          (surface (CF F₀)).γ (D.pt τ₀) u = D.pt (ofComplex (G u))) := by
  set f : ℂ → ℂ :=
    fun z => (surface (CF F₀)).chart (D.pt τ₀) (D.pt (ofComplex z)) with hf
  have hA : AnalyticAt ℂ f (τ₀ : ℂ) := analyticAt_chart_pt D hVC τ₀
  have hf0 : f (τ₀ : ℂ) = 0 := by
    rw [hf]
    change (surface (CF F₀)).chart (D.pt τ₀) (D.pt (ofComplex (τ₀ : ℂ))) = 0
    rw [ofComplex_apply]
    exact (surface (CF F₀)).chart_self (D.pt τ₀)
  have hderiv : deriv f (τ₀ : ℂ) ≠ 0 :=
    (deriv_chart_pt_ne_zero_iff D hVC τ₀).mpr hram
  let G : ℂ → ℂ := hA.hasStrictDerivAt.localInverse f (deriv f τ₀) τ₀ hderiv
  have hG_an : AnalyticAt ℂ G (f τ₀) := hA.analyticAt_localInverse hderiv
  have hG0 : G (f τ₀) = τ₀ := HasStrictFDerivAt.localInverse_apply_image ..
  have hG_an0 : AnalyticAt ℂ G 0 := by rwa [hf0] at hG_an
  have hG00 : G 0 = (τ₀ : ℂ) := by rwa [hf0] at hG0
  have hleft : ∀ᶠ x : ℂ in 𝓝 (τ₀ : ℂ), G (f x) = x :=
    hA.hasStrictDerivAt.eventually_left_inverse hderiv
  have hright : ∀ᶠ y : ℂ in 𝓝 (f (τ₀ : ℂ)), f (G y) = y :=
    hA.hasStrictDerivAt.eventually_right_inverse hderiv
  have hright' : ∀ᶠ y : ℂ in 𝓝 0, f (G y) = y := by
    rwa [hf0] at hright
  refine ⟨G, hG_an0, hG00, ?_, ?_⟩
  · have hleftℍ : ∀ᶠ τ : ℍ in 𝓝 τ₀, G (f (τ : ℂ)) = (τ : ℂ) := by
      have hpre : ∀ᶠ τ : ℍ in 𝓝 τ₀, G (f (τ : ℂ)) = (τ : ℂ) := by
        have hcont := UpperHalfPlane.continuous_coe.continuousAt (x := τ₀)
        exact hcont.preimage_mem_nhds hleft
      exact hpre
    filter_upwards [hleftℍ] with τ hτ
    have hfeq : f (τ : ℂ) = (surface (CF F₀)).chart (D.pt τ₀) (D.pt τ) := by
      rw [hf]
      change (surface (CF F₀)).chart (D.pt τ₀) (D.pt (ofComplex (τ : ℂ))) =
        (surface (CF F₀)).chart (D.pt τ₀) (D.pt τ)
      rw [ofComplex_apply]
    rwa [hfeq] at hτ
  · have hGcont : ContinuousAt G 0 := hG_an0.continuousAt
    have hHcont : ContinuousAt (fun u : ℂ => ofComplex (G u)) 0 := by
      have hofc : ContinuousAt ofComplex (G 0) := by
        rw [hG00]
        exact ModularCurve.IntegralGammaAux.continuousAt_ofComplex τ₀.im_pos
      exact hofc.comp hGcont
    have hHval : ofComplex (G 0) = τ₀ := by
      rw [hG00]
      exact ofComplex_apply τ₀
    have hsrc : ∀ᶠ u : ℂ in 𝓝 0,
        D.pt (ofComplex (G u)) ∈ ((surface (CF F₀)).chart (D.pt τ₀)).source := by
      have htend : Tendsto (fun u : ℂ => ofComplex (G u)) (𝓝 0) (𝓝 τ₀) := by
        simpa [hHval] using hHcont.tendsto
      exact htend.eventually (eventually_mem_chart_source D hVC τ₀)
    have him : ∀ᶠ u : ℂ in 𝓝 0, 0 < (G u).im := by
      have hcontim : ContinuousAt (fun u : ℂ => (G u).im) 0 :=
        Complex.continuous_im.continuousAt.comp hGcont
      have hpos : 0 < (G 0).im := by rw [hG00]; exact τ₀.im_pos
      have hopen : IsOpen {x : ℝ | 0 < x} :=
        isOpen_lt (f := fun _ : ℝ => (0 : ℝ)) (g := fun x : ℝ => x) continuous_const continuous_id
      exact hcontim.preimage_mem_nhds (hopen.mem_nhds hpos)
    filter_upwards [him, hsrc, hright'] with u himu hsrcu hrightu
    refine ⟨himu, ?_⟩
    have hchart : (surface (CF F₀)).chart (D.pt τ₀) (D.pt (ofComplex (G u))) = u := by
      simpa [hf] using hrightu
    have hleftinv := ((surface (CF F₀)).chart (D.pt τ₀)).left_inv hsrcu
    rw [hchart] at hleftinv
    have hsymm : ((surface (CF F₀)).chart (D.pt τ₀)).symm u =
        (surface (CF F₀)).γ (D.pt τ₀) u :=
      (surface (CF F₀)).chart_symm_apply (D.pt τ₀) u
    rw [← hsymm]
    exact hleftinv


end Continuity

section GammaH

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

/-- The `Γ_H(M)` value-compatibility hypothesis, specialized to `X_H(M)`. -/
abbrev ValueCompatibleGammaH
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H)) : Prop :=
  ValueCompatible D

local instance factT : Fact (ModularGroup.T ∈ CohCarrier.GammaH M H) :=
  ⟨CohCarrier.translation_mem_GammaH M H⟩

local instance factF :
    Fact (ModularCurve.xHFunctionField M H =
      ModularCurve.qExpFunctionFieldC ℚ (CohCarrier.GammaH M H)) :=
  ⟨rfl⟩

local instance instFF : IsFunctionField ℂ
    (CF (ModularCurve.xHFunctionField M H)) :=
  ModularCurve.isFunctionField_XH M H

/-- **Analyticity and order of a local parameter along `D.pt` at `X_H(M)`.** -/
theorem gammaH_analyticAt_and_order
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H))
    (hVC : ValueCompatibleGammaH M H D) (τ₀ : ℍ)
    {π : CF (ModularCurve.xHFunctionField M H)}
    (hπord : (D.pt τ₀).ord π = 1) :
    AnalyticAt ℂ (fun z : ℂ => (D.pt (ofComplex z)).evalAt π) (τ₀ : ℂ) ∧
      meromorphicOrderAt (fun z : ℂ => (D.pt (ofComplex z)).evalAt π) (τ₀ : ℂ) =
        ((D.ramification τ₀ : ℤ) : WithTop ℤ) ∧
      analyticOrderAt (fun z : ℂ => (D.pt (ofComplex z)).evalAt π) (τ₀ : ℂ) =
        (D.ramification τ₀ : ℕ∞) :=
  ⟨analyticAt_evalAt_pt D hVC τ₀ hπord,
    meromorphicOrderAt_evalAt_pt D hVC τ₀ hπord,
    analyticOrderAt_evalAt_pt D hVC τ₀ hπord⟩

/-- **Continuity and local chart form of `D.pt` at `X_H(M)`.** -/
theorem gammaH_continuous_and_chart
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H))
    (hVC : ValueCompatibleGammaH M H D) (τ₀ : ℍ) :
    Continuous (fun τ : ℍ => D.pt τ) ∧
      (∀ᶠ τ : ℍ in 𝓝 τ₀,
        D.pt τ ∈ ((surface (CF (ModularCurve.xHFunctionField M H))).chart
            (D.pt τ₀)).source ∧
          D.pt τ = (surface (CF (ModularCurve.xHFunctionField M H))).γ (D.pt τ₀)
            ((surface (CF (ModularCurve.xHFunctionField M H))).chart (D.pt τ₀) (D.pt τ))) ∧
      AnalyticAt ℂ
        (fun z : ℂ => (surface (CF (ModularCurve.xHFunctionField M H))).chart
          (D.pt τ₀) (D.pt (ofComplex z))) (τ₀ : ℂ) :=
  ⟨continuous_pt D hVC,
    eventually_pt_eq_chart D hVC τ₀,
    analyticAt_chart_pt D hVC τ₀⟩

/-- **Projected segment paths at `X_H(M)`.** -/
theorem gammaH_projected_segment_path
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H))
    (hVC : ValueCompatibleGammaH M H D) (τ₀ τ₁ : ℍ) :
    ∃ σ : Path (D.pt τ₀) (D.pt τ₁),
      ∀ t : unitInterval, σ t = D.pt (ModularCurve.segmentPath τ₀ τ₁ (t : ℝ)) :=
  exists_projected_segment_path D hVC τ₀ τ₁

/-- **Local biholomorphism away from ramification.** -/
theorem gammaH_local_inverse_of_unramified
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H))
    (hVC : ValueCompatibleGammaH M H D) (τ₀ : ℍ)
    (hram : D.ramification τ₀ = 1) :
    ∃ G : ℂ → ℂ,
      AnalyticAt ℂ G 0 ∧ G 0 = (τ₀ : ℂ) ∧
      (∀ᶠ τ : ℍ in 𝓝 τ₀,
        G ((surface (CF (ModularCurve.xHFunctionField M H))).chart
          (D.pt τ₀) (D.pt τ)) = (τ : ℂ)) ∧
      (∀ᶠ u : ℂ in 𝓝 0,
        0 < (G u).im ∧
          (surface (CF (ModularCurve.xHFunctionField M H))).γ (D.pt τ₀) u =
            D.pt (ofComplex (G u))) :=
  exists_local_inverse_of_ramification_eq_one D hVC τ₀ hram

/-- **Ramification one is equivalent to a stabiliser of order two.** -/
theorem gammaH_deriv_ne_zero_iff_card_stabilizer
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H))
    (hVC : ValueCompatibleGammaH M H D) (τ₀ : ℍ) :
    deriv (fun z : ℂ => (surface (CF (ModularCurve.xHFunctionField M H))).chart
        (D.pt τ₀) (D.pt (ofComplex z))) (τ₀ : ℂ) ≠ 0 ↔
      Nat.card (MulAction.stabilizer
        (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ))
        τ₀) = 2 := by
  rw [deriv_chart_pt_ne_zero_iff D hVC τ₀]
  have h := ModularCurve.ComplexPlaceDictionaryOf.two_mul_ramification_eq_card_stabilizer_gammaH
    M H D τ₀
  constructor
  · intro hram
    rw [hram] at h
    norm_num at h
    exact h.symm
  · intro hcard
    omega

end GammaH

end PeriodDictionary

end

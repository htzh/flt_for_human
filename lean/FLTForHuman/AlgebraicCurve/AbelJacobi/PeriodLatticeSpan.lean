/-
The period lattice of a basis of regular differentials spans `Fin n → ℂ` over `ℝ`.

The statements are transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof body is the port's.

Pin `P2M/Sol/S_AlgebraicCurve_span_real_pathPeriodLattice_eq_top.lean` is carried whole.  Its
route is the maximum-modulus argument: a real linear functional `ℓ` vanishing on the lattice is
read by a first-kind form `z = Σ c_i b_i` (`coefVec`), every loop period of `z` is then purely
imaginary, so the real part `U` of the local primitive of `z` is single-valued (`U_eq`); it is
continuous on the compact curve (`continuous_U`), attains a maximum (`coeff_eq_zero`), and the
maximum principle (`eventually_eq_of_isLocalMax_re`) forces `z = 0`, hence `ℓ = 0`.

The pin's private prelude repeats the chart-reading prelude of
`AbelJacobi/PrimitiveAlong.lean`.  Where the port already homes a statement publicly it is
imported, not re-proved:

* `Place.analyticAt_evalAt_extChartAt_symm_of_mem`, `Place.isOpen_setOf_mem_toValuationSubring`
  (`Place/ChartAnalytic.lean`);
* `Place.analyticAt_coordChange` (`Place/AnalyticCoord.lean`), the pin's analyticity of the
  coordinate change;
* `Place.readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv`
  (`Place/ReadDifferential.lean`), which replaces the pin's germ model of the chart reading
  (`readHom`/`readDeriv`/`liftKaehlerDifferential`) — the pin's `readDifferential_eventuallyEq`
  is its second component;
* `Place.evalAt_add`, `Place.evalAt_zero` (`Defs/PlaceCalculus.lean`), `Place.evalAt_mul_of_mem`,
  `Place.evalAt_algebraMap_eq` (`Defs/PlaceEvaluationAlgebra.lean`),
  `Place.mem_of_ord_nonneg`, `Place.ord_nonneg_of_mem` (`Defs/PushPull.lean`),
  `Place.ord_dCoordFn`, `Place.chartRead_apply`, `Place.readDifferential_apply`
  (`Defs/ComplexLineIntegral.lean`), `Place.differentialCoeff_add''`,
  `Place.differentialCoeff_smul` (`Defs/CanonicalDivisor.lean`, `LocalResidue/Calculus.lean`);
* `Place.isRational_of_isCurveOver` (`Place/OrdCalculus.lean`) — the pin's
  `isRational_of_isAlgClosed` is **not** declared here, its pin name is owned by
  `Place/DegreeOne.lean`; and `PrimitiveAlongProof.differentialCoeff_mem`
  (`AbelJacobi/PrimitiveAlong.lean`);
* `dCoordGenerates_of_isCurveOver` (`Canonical/DCoordGenerates.lean`),
  `essFiniteType_of_transcendental_of_finiteDimensional` (`IsCurveOver/EssFiniteType.lean`),
  `exists_isPrimitiveAlong_of_mem_regularDifferentials` (`AbelJacobi/PrimitiveAlong.lean`).

Left out of the carrier, because the rows above are its statements: the pin's place calculus
(`ord_pos_of_not_isUnit`, `ord_neg_of_not_mem`, `mem_of_ord_nonneg`, `finite_setOf_not_mem`,
`residue_algebraMap`, `evalAt_algebraMap'`, `evalAt_zero'`, `evalAt_mul`, `evalAt_add`,
`dCoordFn_mem`, `isRational`, `isOpen_setOf_mem`, `eventually_mem_nhds`,
`differentialCoeff_mem`), its germ model of the chart reading (`chartRead_{mul,add,one,zero,
algebraMap}`, `readHom`, `germAlgebra`, `isScalarTower_germ`, `smul_def'`, `eventually_target`,
`eventually_differentiableAt`, `deriv_chartRead_{add,mul,smul,one}`, `readDeriv`,
`readDeriv_apply`, `lift_smul_D`, `lift_eq_readDifferential`, `readDifferential_sum_smul_pf`,
`analyticAt_readDifferential`, `readDifferential_eventuallyEq_pf`), and
`isPrimitiveAlong_segPath`'s separate `_hη` (the pin's `hη` is not consumed there: `hreg` carries
the two integralities the chart-change step needs).

The pin's `hfg` hypothesis is threaded into `readDifferential_eventuallyEq`,
`readDifferential_change`, `isPrimitiveAlong_segPath`, `pathIntegral_segPath`, `U_local`,
`continuous_U` and `coeff_eq_zero`: the port's `readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv`
takes it, and the pin's germ model — which does not — is the row it replaces.  Private helpers
carry it as an extra first argument; the headline supplies it.

The last two rows of the pin (`lin`/`U` bookkeeping) and the maximum-principle closing are
carried with the pin's statements.  `pathIntegral_eq_of_isPrimitiveAlong`,
`pathIntegral_of_not_exists`, `exists_isPrimitiveAlong_symm_iff`, `pathIntegral_symm`,
`transPrimitive`, `transPrimitive_{zero,one}`, `pathIntegral_trans`, `seg`/`segPath`,
`exists_ball_primitives`, `coefVec` and `apply_eq_re_sum` are `private` here as they are
`private` in the pin's export model; `IsPrimitiveAlong.{symm,trans}` are the pin's two exported
helpers and are public.

spec-pin: Theorems/Thm_AlgebraicCurve_span_real_pathPeriodLattice_eq_top.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_span_real_pathPeriodLattice_eq_top.lean
-/

import FLTForHuman.AlgebraicCurve.AbelJacobi.PrimitiveAlong
import FLTForHuman.AlgebraicCurve.Canonical.DCoordGenerates
import FLTForHuman.AlgebraicCurve.Defs.ComplexLineIntegral
import FLTForHuman.AlgebraicCurve.Defs.RegularDifferentials
import FLTForHuman.AlgebraicCurve.IsCurveOver.EssFiniteType
import FLTForHuman.AlgebraicCurve.Place.AnalyticCoord
import FLTForHuman.AlgebraicCurve.Place.ChartAnalytic
import FLTForHuman.AlgebraicCurve.Place.ReadDifferential
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Connected.LocallyPathConnected

set_option autoImplicit false

-- The pin's `haveI` instance bricks are transcribed literally (precedent: `AbelJacobi/PrimitiveAlong.lean`).
set_option linter.style.haveILetI false

noncomputable section

open AlgebraicCurve Filter Set
open scoped Manifold ContDiff Topology

namespace AlgebraicCurve

namespace SpanRealProof

/-! ## The chart reading and its change of charts -/

section Surface

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

/-- The chart at a place. -/
private abbrev φ : Place ℂ F → PartialEquiv (Place ℂ F) ℂ := extChartAt 𝓘(ℂ, ℂ)

/-- The image of a place in its own chart. -/
private abbrev ctr (v : Place ℂ F) : ℂ := extChartAt 𝓘(ℂ, ℂ) v v

/-- The hypothesis that the chart at a place reads a function as a meromorphic function of the
place's order. -/
private def ChartCompatible (F : Type*) [Field F] [Algebra ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] : Prop :=
  ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
    MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
        (extChartAt 𝓘(ℂ, ℂ) v v) ∧
    meromorphicOrderAt
        (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
        (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ)

variable [IsCurveOver ℂ F] [T2Space (Place ℂ F)]

omit [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] in
/-- The coordinate `dCoordFn` used to read differentials is integral at its own place, and
nonzero. -/
private theorem dCoordFn_mem_and_ne {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) : v.dCoordFn ∈ v.toValuationSubring ∧ v.dCoordFn ≠ 0 := by
  have hne : v.dCoordFn ≠ 0 := by
    intro h
    have h1 := Place.ord_dCoordFn v
    rw [h, Place.ord_zero] at h1
    exact one_ne_zero h1.symm
  exact ⟨Place.mem_of_ord_nonneg v hne (by rw [Place.ord_dCoordFn]; norm_num), hne⟩

/-- An element integral at a place stays integral at the places read off a neighbourhood of the
image of that place in its chart. -/
private theorem eventually_mem_chart (v : Place ℂ F) {f : F}
    (hf : f ∈ v.toValuationSubring) :
    ∀ᶠ ζ in 𝓝 (ctr v), f ∈ ((φ v).symm ζ).toValuationSubring := by
  by_cases hf0 : f = 0
  · exact Filter.Eventually.of_forall fun ζ => by rw [hf0]; exact zero_mem _
  have hopen := Place.isOpen_setOf_mem_toValuationSubring (F := F) (f := f) hf0
  have hmem : (φ v).symm (ctr v) ∈ {Q : Place ℂ F | f ∈ Q.toValuationSubring} := by
    rw [extChartAt_to_inv]
    exact hf
  exact (continuousAt_extChartAt_symm v).preimage_mem_nhds (hopen.mem_nhds hmem)

variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

/-- The chart reading of an element integral at a place is differentiable at the image of any
place in the chart's source (`analyticAt_chartRead` of the pin, cut to the differentiability
this module consumes). -/
private theorem differentiableAt_chartRead_of_mem (hF : ChartCompatible F) {u v : Place ℂ F}
    (hu : u ∈ (φ v).source) {f : F} (hf : f ∈ u.toValuationSubring) :
    DifferentiableAt ℂ (v.chartRead f) (φ v u) := by
  have hy : φ v u ∈ (φ v).target := (φ v).map_source hu
  have hu' : (φ v).symm (φ v u) ∈ (φ u).source := by
    rw [(φ v).left_inv hu]
    exact mem_extChartAt_source u
  have h1 : AnalyticAt ℂ (u.chartRead f) ((φ u ∘ (φ v).symm) (φ v u)) := by
    have hcoe : (φ u ∘ (φ v).symm) (φ v u) = ctr u := by
      simp only [Function.comp_apply]
      rw [(φ v).left_inv hu]
    rw [hcoe]
    exact Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF u hf
  have h2 : AnalyticAt ℂ (φ u ∘ (φ v).symm) (φ v u) :=
    Place.analyticAt_coordChange v u u hu (mem_extChartAt_source u)
  have h3 : AnalyticAt ℂ (u.chartRead f ∘ (φ u ∘ (φ v).symm)) (φ v u) := h1.comp h2
  have heq : v.chartRead f =ᶠ[𝓝 (φ v u)] (u.chartRead f ∘ (φ u ∘ (φ v).symm)) := by
    filter_upwards [(continuousAt_extChartAt_symm'' hy).preimage_mem_nhds
      (extChartAt_source_mem_nhds' hu')] with z hz
    simp only [Place.chartRead_apply, Function.comp_apply]
    rw [(φ u).left_inv hz]
  exact (h3.congr heq.symm).differentiableAt

omit [IsCurveOver ℂ F] [T2Space (Place ℂ F)] in
/-- The coordinate change from the chart at one place to the chart at another is analytic at
every point of the domain where both charts are defined, hence continuous there. -/
private theorem analyticAt_coordChange_and_continuousAt {v w : Place ℂ F} {ζ : ℂ}
    (hζ : ζ ∈ (φ w).target) (hs : (φ w).symm ζ ∈ (φ v).source) :
    AnalyticAt ℂ (φ v ∘ (φ w).symm) ζ ∧ ContinuousAt (φ v ∘ (φ w).symm) ζ := by
  have h := Place.analyticAt_coordChange w v ((φ w).symm ζ) ((φ w).map_target hζ) hs
  rw [(φ w).right_inv hζ] at h
  exact ⟨h, h.continuousAt⟩

omit [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
/-- **The reading of a differential in the punctured germ of a chart does not depend on which
coordinate generates it**, in the form the port's `Place/ReadDifferential.lean` proves it. -/
private theorem readDifferential_eventuallyEq (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ChartCompatible F) (w v : Place ℂ F) [w.DCoordGenerates] [v.DCoordGenerates]
    {η : Ω[F⁄ℂ]}
    (hh : v.differentialCoeff η ∈ w.toValuationSubring)
    (hπ : v.dCoordFn ∈ w.toValuationSubring) :
    w.readDifferential η =ᶠ[𝓝 (ctr w)]
      w.chartRead (v.differentialCoeff η) * deriv (w.chartRead v.dCoordFn) := by
  have hη : v.differentialCoeff η • KaehlerDifferential.D ℂ F v.dCoordFn = η := by
    rw [← v.dCoord_eq_D_dCoordFn, v.differentialCoeff_smul_dCoord]
  have h := (Place.readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv F hfg hF w hπ
    (v.differentialCoeff η)).2 hh
  rwa [hη] at h

/-- The chain rule for the reading of a differential across a change of charts. -/
private theorem readDifferential_change (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ChartCompatible F) {v w : Place ℂ F}
    [w.DCoordGenerates] [v.DCoordGenerates] {η : Ω[F⁄ℂ]} (hw : w ∈ (φ v).source)
    (hh : v.differentialCoeff η ∈ w.toValuationSubring)
    (hπ : v.dCoordFn ∈ w.toValuationSubring) :
    w.readDifferential η =ᶠ[𝓝 (ctr w)] fun z =>
      v.readDifferential η (φ v ((φ w).symm z)) * deriv (φ v ∘ (φ w).symm) z := by
  refine (readDifferential_eventuallyEq hfg hF w v hh hπ).trans ?_
  have hw' : (φ w).symm (ctr w) ∈ (φ v).source := by rw [extChartAt_to_inv]; exact hw
  have hsrc : ∀ᶠ z in 𝓝 (ctr w), (φ w).symm z ∈ (φ v).source :=
    (continuousAt_extChartAt_symm'' (mem_extChartAt_target w)).preimage_mem_nhds
      (extChartAt_source_mem_nhds' hw')
  have hπ' : ∀ᶠ z in 𝓝 (ctr w), v.dCoordFn ∈ ((φ w).symm z).toValuationSubring :=
    eventually_mem_chart w hπ
  have htgt : ∀ᶠ z in 𝓝 (ctr w), z ∈ (φ w).target := extChartAt_target_mem_nhds w
  filter_upwards [hsrc, hπ'.eventually_nhds, htgt, hsrc.eventually_nhds] with z hz hπz hzt hsz

  have hcomp : w.chartRead v.dCoordFn =ᶠ[𝓝 z] (v.chartRead v.dCoordFn ∘ (φ v ∘ (φ w).symm)) := by
    filter_upwards [hsz] with z' hz'
    simp only [Place.chartRead_apply, Function.comp_apply]
    rw [(φ v).left_inv hz']
  have hτ : AnalyticAt ℂ (φ v ∘ (φ w).symm) z := (analyticAt_coordChange_and_continuousAt hzt hz).1
  have hread : DifferentiableAt ℂ (v.chartRead v.dCoordFn) ((φ v ∘ (φ w).symm) z) :=
    differentiableAt_chartRead_of_mem hF hz hπz.self_of_nhds
  have hderiv : deriv (w.chartRead v.dCoordFn) z =
      deriv (v.chartRead v.dCoordFn) ((φ v ∘ (φ w).symm) z) * deriv (φ v ∘ (φ w).symm) z := by
    rw [hcomp.deriv_eq]
    exact (hread.hasDerivAt.comp z hτ.differentiableAt.hasDerivAt).deriv
  have hread' : w.chartRead (v.differentialCoeff η) z
      = v.chartRead (v.differentialCoeff η) (φ v ((φ w).symm z)) := by
    simp only [Place.chartRead_apply]
    rw [(φ v).left_inv hz]
  rw [Pi.mul_apply, hderiv, hread', Place.readDifferential_apply]
  simp only [Function.comp_apply]
  ring

end Surface

/-! ## The primitive along a path: reversal, concatenation, endpoints -/

section PathCalculus

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

/-- Two functions with the same derivative near a point differ by a constant there. -/
private theorem eventually_eq_add_of_hasDerivAt {f Φ Ψ : ℂ → ℂ} {x₀ : ℂ}
    (hΦ : ∀ᶠ z in 𝓝 x₀, HasDerivAt Φ (f z) z) (hΨ : ∀ᶠ z in 𝓝 x₀, HasDerivAt Ψ (f z) z) :
    ∀ᶠ z in 𝓝 x₀, Ψ z = Φ z + (Ψ x₀ - Φ x₀) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hΦ.and hΨ)
  have hΦd : DifferentiableOn ℂ Φ (Metric.ball x₀ r) := fun z hz =>
    (hball z hz).1.differentiableAt.differentiableWithinAt
  have hΨd : DifferentiableOn ℂ Ψ (Metric.ball x₀ r) := fun z hz =>
    (hball z hz).2.differentiableAt.differentiableWithinAt
  have hderiv : (Metric.ball x₀ r).EqOn (deriv Ψ) (deriv Φ) := fun z hz => by
    rw [(hball z hz).2.deriv, (hball z hz).1.deriv]
  obtain ⟨a, ha⟩ := Metric.isOpen_ball.exists_eq_add_of_deriv_eq
    (convex_ball x₀ r).isPreconnected hΨd hΦd hderiv
  have ha0 : Ψ x₀ = Φ x₀ + a := ha (Metric.mem_ball_self hr)
  filter_upwards [Metric.ball_mem_nhds x₀ hr] with z hz
  rw [ha hz, ha0]; ring

/-- Two primitives along one path differ by a constant. -/
private theorem IsPrimitiveAlong.sub_eq_sub {θ : Ω[F⁄ℂ]} {P Q : Place ℂ F} {γ : Path P Q}
    {g g' : unitInterval → ℂ} (hg : IsPrimitiveAlong θ γ g) (hg' : IsPrimitiveAlong θ γ g')
    (t s : unitInterval) : g t - g' t = g s - g' s := by
  have hloc : IsLocallyConstant (fun t => g t - g' t) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
    obtain ⟨Φ, hΦ, hgΦ⟩ := hg t₀
    obtain ⟨Ψ, hΨ, hgΨ⟩ := hg' t₀
    have key := eventually_eq_add_of_hasDerivAt hΦ hΨ
    have hc : ContinuousAt (fun t : unitInterval => extChartAt 𝓘(ℂ, ℂ) (γ t₀) (γ t)) t₀ :=
      (continuousAt_extChartAt (I := 𝓘(ℂ, ℂ)) (γ t₀)).comp γ.continuous.continuousAt
    have key' := hc.eventually key
    have h1 := hgΦ.self_of_nhds
    have h2 := hgΨ.self_of_nhds
    filter_upwards [hgΦ, hgΨ, key'] with t ht ht' hk
    rw [ht, ht', hk, h1, h2]; ring
  exact hloc.apply_eq_of_preconnectedSpace (f := fun t => g t - g' t) t s

/-- **The endpoint law**: the path integral is the endpoint difference of any primitive. -/
private theorem pathIntegral_eq_of_isPrimitiveAlong' {θ : Ω[F⁄ℂ]} {P Q : Place ℂ F}
    {γ : Path P Q} {g : unitInterval → ℂ} (hg : IsPrimitiveAlong θ γ g) :
    pathIntegral θ γ = g 1 - g 0 := by
  have h : ∃ g, IsPrimitiveAlong θ γ g := ⟨g, hg⟩
  rw [pathIntegral_def, dite_eq_left h]
  have := IsPrimitiveAlong.sub_eq_sub h.choose_spec hg 1 0
  linear_combination this

private theorem pathIntegral_of_not_exists {θ : Ω[F⁄ℂ]} {P Q : Place ℂ F} {γ : Path P Q}
    (h : ¬ ∃ g, IsPrimitiveAlong θ γ g) : pathIntegral θ γ = 0 := by
  rw [pathIntegral_def, dite_eq_right h]

namespace IsPrimitiveAlong

/-- The reversal of a primitive is a primitive along the reversed path. -/
theorem symm {θ : Ω[F⁄ℂ]} {P Q : Place ℂ F} {γ : Path P Q}
    {g : unitInterval → ℂ} (hg : IsPrimitiveAlong θ γ g) :
    IsPrimitiveAlong θ γ.symm (g ∘ unitInterval.symm) := by
  intro t₀
  obtain ⟨Φ, hΦ, hgΦ⟩ := hg (unitInterval.symm t₀)
  refine ⟨Φ, ?_, ?_⟩
  · simpa only [Path.symm_apply, Function.comp_apply] using hΦ
  · have hσ : ContinuousAt unitInterval.symm t₀ := unitInterval.continuous_symm.continuousAt
    have := hσ.eventually hgΦ
    filter_upwards [this] with t ht
    simpa only [Path.symm_apply, Function.comp_apply] using ht

end IsPrimitiveAlong

private theorem exists_isPrimitiveAlong_symm_iff {θ : Ω[F⁄ℂ]} {P Q : Place ℂ F}
    {γ : Path P Q} :
    (∃ g, IsPrimitiveAlong θ γ.symm g) ↔ ∃ g, IsPrimitiveAlong θ γ g := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g ∘ unitInterval.symm, by simpa only [Path.symm_symm] using IsPrimitiveAlong.symm hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨g ∘ unitInterval.symm, IsPrimitiveAlong.symm hg⟩

private theorem pathIntegral_symm (θ : Ω[F⁄ℂ]) {P Q : Place ℂ F} (γ : Path P Q) :
    pathIntegral θ γ.symm = -pathIntegral θ γ := by
  by_cases h : ∃ g, IsPrimitiveAlong θ γ g
  · obtain ⟨g, hg⟩ := h
    rw [pathIntegral_eq_of_isPrimitiveAlong' (IsPrimitiveAlong.symm hg),
      pathIntegral_eq_of_isPrimitiveAlong' hg]
    simp only [Function.comp_apply, unitInterval.symm_one, unitInterval.symm_zero]
    ring
  · rw [pathIntegral_of_not_exists (mt exists_isPrimitiveAlong_symm_iff.mp h),
      pathIntegral_of_not_exists h, neg_zero]

/-- The primitive of a concatenation, from the primitives of the two halves. -/
private def transPrimitive (g h : unitInterval → ℂ) : unitInterval → ℂ := fun t =>
  if (t : ℝ) ≤ 1 / 2 then Set.IccExtend zero_le_one g (2 * t)
  else Set.IccExtend zero_le_one h (2 * t - 1) + (g 1 - h 0)

private theorem transPrimitive_zero (g h : unitInterval → ℂ) : transPrimitive g h 0 = g 0 := by
  simp [transPrimitive]

private theorem transPrimitive_one (g h : unitInterval → ℂ) :
    transPrimitive g h 1 = h 1 + (g 1 - h 0) := by
  have h2 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
  show (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [ite_eq_right h2]
  congr 1
  have h21 : (2 * ((1 : unitInterval) : ℝ) - 1) = 1 := by norm_num
  rw [h21, Set.IccExtend_right]
  rfl

namespace IsPrimitiveAlong

/-- The concatenation of two primitives is a primitive along the concatenated path. -/
theorem trans {θ : Ω[F⁄ℂ]} {P Q R : Place ℂ F} {γ : Path P Q} {δ : Path Q R}
    {g h : unitInterval → ℂ} (hg : IsPrimitiveAlong θ γ g) (hh : IsPrimitiveAlong θ δ h) :
    IsPrimitiveAlong θ (γ.trans δ) (transPrimitive g h) := by
  intro t₀
  set ρ₁ : unitInterval → unitInterval := fun t => Set.projIcc 0 1 zero_le_one (2 * t) with hρ₁
  set ρ₂ : unitInterval → unitInterval := fun t => Set.projIcc 0 1 zero_le_one (2 * t - 1) with hρ₂
  have hρ₁c : Continuous ρ₁ := continuous_projIcc.comp (by fun_prop)
  have hρ₂c : Continuous ρ₂ := continuous_projIcc.comp (by fun_prop)
  have htrans₁ : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → (γ.trans δ) t = γ (ρ₁ t) := by
    intro t ht
    show (if (t : ℝ) ≤ 1 / 2 then γ.extend (2 * t) else δ.extend (2 * t - 1)) = _
    rw [ite_eq_left ht]; rfl
  have htrans₂ : ∀ t : unitInterval, ¬ (t : ℝ) ≤ 1 / 2 → (γ.trans δ) t = δ (ρ₂ t) := by
    intro t ht
    show (if (t : ℝ) ≤ 1 / 2 then γ.extend (2 * t) else δ.extend (2 * t - 1)) = _
    rw [ite_eq_right ht]; rfl
  have hG₁ : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → transPrimitive g h t = g (ρ₁ t) := by
    intro t ht; simp only [transPrimitive, ite_eq_left ht]; rfl
  have hG₂ : ∀ t : unitInterval, ¬ (t : ℝ) ≤ 1 / 2 →
      transPrimitive g h t = h (ρ₂ t) + (g 1 - h 0) := by
    intro t ht; simp only [transPrimitive, ite_eq_right ht]; rfl
  rcases lt_trichotomy (t₀ : ℝ) (1 / 2) with hlt | heq | hgt
  · obtain ⟨Φ, hΦ, hgΦ⟩ := hg (ρ₁ t₀)
    have hev : ∀ᶠ t : unitInterval in 𝓝 t₀, (t : ℝ) < 1 / 2 :=
      (continuous_subtype_val.continuousAt (x := t₀)).eventually (Iio_mem_nhds hlt)
    refine ⟨Φ, ?_, ?_⟩
    · rw [htrans₁ t₀ hlt.le]; exact hΦ
    · have := (hρ₁c.continuousAt (x := t₀)).eventually hgΦ
      filter_upwards [this, hev] with t ht ht'
      rw [hG₁ t ht'.le, htrans₁ t₀ hlt.le, htrans₁ t ht'.le]
      exact ht
  · have hρ₁t₀ : ρ₁ t₀ = 1 := by
      apply Subtype.ext
      simp only [hρ₁, heq]
      norm_num [Set.projIcc]
    have hρ₂t₀ : ρ₂ t₀ = 0 := by
      apply Subtype.ext
      simp only [hρ₂, heq]
      norm_num [Set.projIcc]
    have hmid : (γ.trans δ) t₀ = Q := by rw [htrans₁ t₀ heq.le, hρ₁t₀, γ.target]
    obtain ⟨Φ, hΦ, hgΦ⟩ := hg 1
    obtain ⟨Ψ, hΨ, hhΨ⟩ := hh 0
    simp only [γ.target] at hΦ hgΦ
    simp only [δ.source] at hΨ hhΨ
    have key := eventually_eq_add_of_hasDerivAt hΦ hΨ
    have hg1 : g 1 = Φ (extChartAt 𝓘(ℂ, ℂ) Q Q) := by simpa [γ.target] using hgΦ.self_of_nhds
    have hh0 : h 0 = Ψ (extChartAt 𝓘(ℂ, ℂ) Q Q) := by simpa [δ.source] using hhΨ.self_of_nhds
    refine ⟨Φ, by rw [hmid]; exact hΦ, ?_⟩
    have hc : Tendsto (fun t : unitInterval => extChartAt 𝓘(ℂ, ℂ) Q ((γ.trans δ) t)) (𝓝 t₀)
        (𝓝 (extChartAt 𝓘(ℂ, ℂ) Q Q)) := by
      have h1 : Tendsto (γ.trans δ) (𝓝 t₀) (𝓝 Q) := by
        have := (γ.trans δ).continuous.continuousAt (x := t₀)
        rwa [ContinuousAt, hmid] at this
      exact (continuousAt_extChartAt (I := 𝓘(ℂ, ℂ)) Q).tendsto.comp h1
    have key' := hc.eventually key
    have ev₁ : ∀ᶠ t : unitInterval in 𝓝 t₀, g (ρ₁ t) = Φ (extChartAt 𝓘(ℂ, ℂ) Q (γ (ρ₁ t))) := by
      have := (hρ₁c.continuousAt (x := t₀))
      rw [ContinuousAt, hρ₁t₀] at this
      exact this.eventually hgΦ
    have ev₂ : ∀ᶠ t : unitInterval in 𝓝 t₀, h (ρ₂ t) = Ψ (extChartAt 𝓘(ℂ, ℂ) Q (δ (ρ₂ t))) := by
      have := (hρ₂c.continuousAt (x := t₀))
      rw [ContinuousAt, hρ₂t₀] at this
      exact this.eventually hhΨ
    filter_upwards [ev₁, ev₂, key'] with t h₁ h₂ hk
    rw [hmid]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [hG₁ t ht, h₁, htrans₁ t ht]
    · rw [hG₂ t ht, h₂, ← htrans₂ t ht, hk, hg1, hh0]; ring
  · obtain ⟨Ψ, hΨ, hhΨ⟩ := hh (ρ₂ t₀)
    have hev : ∀ᶠ t : unitInterval in 𝓝 t₀, (1 / 2 : ℝ) < t :=
      (continuous_subtype_val.continuousAt (x := t₀)).eventually (Ioi_mem_nhds hgt)
    refine ⟨fun z => Ψ z + (g 1 - h 0), ?_, ?_⟩
    · rw [htrans₂ t₀ (not_le.mpr hgt)]
      filter_upwards [hΨ] with z hz using hz.add_const _
    · have := (hρ₂c.continuousAt (x := t₀)).eventually hhΨ
      filter_upwards [this, hev] with t ht ht'
      rw [hG₂ t (not_le.mpr ht'), htrans₂ t₀ (not_le.mpr hgt), htrans₂ t (not_le.mpr ht')]
      simp only [ht]

end IsPrimitiveAlong

private theorem pathIntegral_trans {θ : Ω[F⁄ℂ]} {P Q R : Place ℂ F} {γ : Path P Q}
    {δ : Path Q R}
    (hγ : ∃ g, IsPrimitiveAlong θ γ g) (hδ : ∃ h, IsPrimitiveAlong θ δ h) :
    pathIntegral θ (γ.trans δ) = pathIntegral θ γ + pathIntegral θ δ := by
  obtain ⟨g, hg⟩ := hγ
  obtain ⟨h, hh⟩ := hδ
  rw [pathIntegral_eq_of_isPrimitiveAlong' (IsPrimitiveAlong.trans hg hh),
    pathIntegral_eq_of_isPrimitiveAlong' hg, pathIntegral_eq_of_isPrimitiveAlong' hh,
    transPrimitive_one, transPrimitive_zero]
  ring

end PathCalculus

/-! ## The maximum principle -/

/-- A holomorphic function whose real part has a local maximum at its centre is locally
constant: the open mapping principle forbids a nonconstant holomorphic map from taking its
modulus maximum at an interior point. -/
private theorem eventually_eq_of_isLocalMax_re {Φ : ℂ → ℂ} {z₀ : ℂ} (hΦ : AnalyticAt ℂ Φ z₀)
    (hmax : IsLocalMax (fun z => (Φ z).re) z₀) : ∀ᶠ z in 𝓝 z₀, Φ z = Φ z₀ := by
  rcases hΦ.eventually_constant_or_nhds_le_map_nhds with h | h
  · exact h
  · exfalso
    have hmem : {w : ℂ | w.re ≤ (Φ z₀).re} ∈ 𝓝 (Φ z₀) := h (Filter.mem_map.mpr hmax)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
    have hin : Φ z₀ + ((ε / 2 : ℝ) : ℂ) ∈ Metric.ball (Φ z₀) ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have hcontra := hball hin
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, add_le_iff_nonpos_right]
      at hcontra
    linarith

/-! ## The derivative of the coordinate reading is nontrivial -/

section EndStep

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
variable [IsCurveOver ℂ F] [T2Space (Place ℂ F)]

/-- The derivative of the reading of the coordinate function is nonzero near the image of the
place: the coordinate has order one there, so its reading vanishes to first order. -/
private theorem eventually_deriv_chartRead_dCoordFn_ne_zero (hF : ChartCompatible F)
    (v : Place ℂ F) : ∀ᶠ z in 𝓝 (ctr v), deriv (v.chartRead v.dCoordFn) z ≠ 0 := by
  set x₀ := ctr v with hx₀
  have hord := Place.ord_dCoordFn (K := ℂ) v
  have hπ0 : v.dCoordFn ≠ 0 := by
    intro h
    have h1 := hord
    rw [h, Place.ord_zero] at h1
    exact zero_ne_one h1
  have han : AnalyticAt ℂ (v.chartRead v.dCoordFn) x₀ :=
    Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF v (dCoordFn_mem_and_ne v).1
  have hmero := (hF _ hπ0 v).2
  rw [hord] at hmero
  have hordan : analyticOrderAt (v.chartRead v.dCoordFn) x₀ = (1 : ℕ) := by
    have h := han.meromorphicOrderAt_eq
    change meromorphicOrderAt (v.chartRead v.dCoordFn) x₀ = _ at hmero
    rw [hmero] at h
    cases hm : analyticOrderAt (v.chartRead v.dCoordFn) x₀ with
    | top => rw [hm] at h; simp at h
    | coe m =>
      rw [hm, ENat.map_natCast] at h
      have hm1 : (m : ℤ) = 1 := by exact_mod_cast (WithTop.coe_injective h).symm
      have hm2 : m = 1 := by exact_mod_cast hm1
      subst hm2; rfl
  obtain ⟨p, hp, hp0, hpeq⟩ := han.analyticOrderAt_eq_natCast.mp hordan
  have hderiv : ∀ᶠ z in 𝓝 x₀,
      deriv (v.chartRead v.dCoordFn) z = p z + (z - x₀) * deriv p z := by
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.mp (hpeq.and hp.eventually_analyticAt)
    filter_upwards [hUo.mem_nhds hxU] with z hz
    have hloc : v.chartRead v.dCoordFn =ᶠ[𝓝 z] fun w => (w - x₀) * p w := by
      filter_upwards [hUo.mem_nhds hz] with w hw
      rw [(hU w hw).1, pow_one, smul_eq_mul]
    rw [hloc.deriv_eq]
    have hpd : HasDerivAt p (deriv p z) z := (hU z hz).2.differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun w => w - x₀) 1 z := (hasDerivAt_id z).sub_const x₀
    have h2 : HasDerivAt (fun w => (w - x₀) * p w) (1 * p z + (z - x₀) * deriv p z) z :=
      h1.mul hpd
    rw [h2.deriv]; ring
  have hcont : ContinuousAt (fun z => p z + (z - x₀) * deriv p z) x₀ := by
    have hpd : ContinuousAt (deriv p) x₀ := hp.deriv.continuousAt
    exact hp.continuousAt.add ((continuousAt_id.sub continuousAt_const).mul hpd)
  have hne : (fun z => p z + (z - x₀) * deriv p z) x₀ ≠ 0 := by simpa using hp0
  filter_upwards [hderiv, hcont.eventually_ne hne] with z hz hz'
  rwa [hz]

/-- A form whose chart reading vanishes near a place is zero, read through the generator at
that place: the coefficient's reading vanishes identically, so the coefficient does. -/
private theorem eq_zero_of_readDifferential_eventually_eq_zero (hF : ChartCompatible F)
    (v : Place ℂ F) [v.DCoordGenerates] (θ : Ω[F⁄ℂ])
    (h0 : ∀ᶠ z in 𝓝 (ctr v), v.readDifferential θ z = 0) : θ = 0 := by
  haveI : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler
  set c := v.differentialCoeff θ with hc
  suffices hc0 : c = 0 by
    have hη : c • v.dCoord = θ := by rw [hc]; exact v.differentialCoeff_smul_dCoord θ
    rw [hc0, zero_smul] at hη
    exact hη.symm
  by_contra hc0
  have hread : ∀ᶠ z in 𝓝 (ctr v), v.chartRead c z = 0 := by
    filter_upwards [h0, eventually_deriv_chartRead_dCoordFn_ne_zero hF v] with z hz hz'
    exact (mul_eq_zero.mp hz).resolve_right hz'
  have htop : meromorphicOrderAt (v.chartRead c) (ctr v) = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (hread.filter_mono nhdsWithin_le_nhds)
  have hmero := (hF c hc0 v).2
  change meromorphicOrderAt (v.chartRead c) (ctr v) = _ at hmero
  rw [htop] at hmero
  exact WithTop.top_ne_coe hmero

end EndStep

/-! ## Reading a finite linear combination of first-kind forms -/

section LinearCombination

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
variable [IsCurveOver ℂ F] [T2Space (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

/-- Evaluation at a place is linear on finite combinations with integral coefficients. -/
private theorem evalAt_finset_sum_algebraMap_mul {K F : Type*} [Field K] [Field F] [Algebra K F]
    (Q : Place K F) (hrat : Q.IsRational) {ι : Type*} (s : Finset ι) (c : ι → K) (d : ι → F)
    (hd : ∀ i ∈ s, d i ∈ Q.toValuationSubring) :
    Q.evalAt (∑ i ∈ s, algebraMap K F (c i) * d i) = ∑ i ∈ s, c i * Q.evalAt (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Place.evalAt_zero]
  | insert a s ha ih =>
    have ham : algebraMap K F (c a) * d a ∈ Q.toValuationSubring :=
      mul_mem (Q.algebraMap_mem' _) (hd a (Finset.mem_insert_self a s))
    have hsum : (∑ i ∈ s, algebraMap K F (c i) * d i) ∈ Q.toValuationSubring :=
      sum_mem fun i hi =>
        mul_mem (Q.algebraMap_mem' _) (hd i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Place.evalAt_add Q hrat ham hsum,
      Place.evalAt_mul_of_mem Q hrat (Q.algebraMap_mem' _)
        (hd a (Finset.mem_insert_self a s)),
      Place.evalAt_algebraMap_eq, ih (fun i hi => hd i (Finset.mem_insert_of_mem hi))]

omit [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
/-- **The chart reading of a finite linear combination of forms.**  The coefficient of a sum is
the sum of the coefficients, and evaluation at a place is linear on integral elements. -/
private theorem readDifferential_finset_sum (_hF : ChartCompatible F) (w : Place ℂ F)
    [w.DCoordGenerates] {ι : Type*} (s : Finset ι) (c : ι → ℂ) (η : ι → Ω[F⁄ℂ])
    (hη : ∀ i ∈ s, w.differentialCoeff (η i) ∈ w.toValuationSubring) :
    w.readDifferential (∑ i ∈ s, c i • η i) =ᶠ[𝓝 (ctr w)]
      fun z => ∑ i ∈ s, c i * w.readDifferential (η i) z := by
  classical
  haveI : Nontrivial Ω[F⁄ℂ] := IsCurveOver.instNontrivialKaehler
  have hcoeff : w.differentialCoeff (∑ i ∈ s, c i • η i)
      = ∑ i ∈ s, algebraMap ℂ F (c i) * w.differentialCoeff (η i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, Place.differentialCoeff_zero]
    | insert a s ha ih =>
      have hsm : w.differentialCoeff (c a • η a)
          = algebraMap ℂ F (c a) * w.differentialCoeff (η a) := by
        rw [← Place.differentialCoeff_smul, algebraMap_smul]
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Place.differentialCoeff_add'', hsm,
        ih (fun i hi => hη i (Finset.mem_insert_of_mem hi))]
  have hmem : ∀ᶠ z in 𝓝 (ctr w),
      ∀ i ∈ s, w.differentialCoeff (η i) ∈ ((φ w).symm z).toValuationSubring :=
    Filter.eventually_all_finset s |>.2 fun i hi => eventually_mem_chart w (hη i hi)
  filter_upwards [hmem] with z hz
  rw [Place.readDifferential_apply, hcoeff, Place.chartRead_apply]
  have h1 : ((φ w).symm z).evalAt (∑ i ∈ s, algebraMap ℂ F (c i) * w.differentialCoeff (η i))
      = ∑ i ∈ s, c i * w.chartRead (w.differentialCoeff (η i)) z := by
    rw [evalAt_finset_sum_algebraMap_mul ((φ w).symm z) (Place.isRational_of_isCurveOver _)
      s c (fun i => w.differentialCoeff (η i)) hz]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Place.chartRead_apply]
  rw [h1, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Place.readDifferential_apply]; ring

end LinearCombination

/-! ## Straight segments in a chart -/

section Segment

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

/-- The straight segment from the image of a place to a point of its chart. -/
private def seg (v : Place ℂ F) (z : ℂ) (t : unitInterval) : ℂ :=
  ctr v + ((t : ℝ) : ℂ) * (z - ctr v)

private theorem seg_zero (v : Place ℂ F) (z : ℂ) : seg v z 0 = ctr v := by
  simp [seg]

private theorem seg_one (v : Place ℂ F) (z : ℂ) : seg v z 1 = z := by
  simp [seg]

private theorem continuous_seg (v : Place ℂ F) (z : ℂ) : Continuous (seg v z) := by
  unfold seg
  fun_prop

private theorem seg_mem_ball (v : Place ℂ F) {z : ℂ} {r : ℝ} (hz : z ∈ Metric.ball (ctr v) r)
    (t : unitInterval) : seg v z t ∈ Metric.ball (ctr v) r := by
  rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hsub : seg v z t - ctr v = ((t : ℝ) : ℂ) * (z - ctr v) := by simp [seg]
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
  calc (t : ℝ) * ‖z - ctr v‖ ≤ 1 * ‖z - ctr v‖ :=
        mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
    _ = ‖z - ctr v‖ := one_mul _
    _ < r := hz

/-- The path in the curve read off the straight segment in the chart at `v`. -/
private def segPath (v : Place ℂ F) {r : ℝ} (hr : Metric.ball (ctr v) r ⊆ (φ v).target) {z : ℂ}
    (hz : z ∈ Metric.ball (ctr v) r) : Path v ((φ v).symm z) where
  toFun t := (φ v).symm (seg v z t)
  continuous_toFun :=
    (continuousOn_extChartAt_symm v).comp_continuous (continuous_seg v z)
      fun t => hr (seg_mem_ball v hz t)
  source' := by
    show (φ v).symm (seg v z 0) = v
    rw [seg_zero, extChartAt_to_inv]
  target' := by
    show (φ v).symm (seg v z 1) = (φ v).symm z
    rw [seg_one]

private theorem segPath_apply (v : Place ℂ F) {r : ℝ}
    (hr : Metric.ball (ctr v) r ⊆ (φ v).target) {z : ℂ}
    (hz : z ∈ Metric.ball (ctr v) r) (t : unitInterval) :
    segPath v hr hz t = (φ v).symm (seg v z t) := rfl

variable [IsCurveOver ℂ F] [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

/-- The primitive of a form along a straight segment, from a primitive of its reading in the
chart at the base place. -/
private theorem isPrimitiveAlong_segPath (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ChartCompatible F) (hgen : ∀ v : Place ℂ F, v.DCoordGenerates)
    {η : Ω[F⁄ℂ]} (_hη : η ∈ regularDifferentials ℂ F) (v : Place ℂ F) {r : ℝ}
    (hr : Metric.ball (ctr v) r ⊆ (φ v).target)
    (hreg : ∀ ζ ∈ Metric.ball (ctr v) r,
      v.differentialCoeff η ∈ ((φ v).symm ζ).toValuationSubring ∧
        v.dCoordFn ∈ ((φ v).symm ζ).toValuationSubring)
    {Φ : ℂ → ℂ} (hΦ : ∀ ζ ∈ Metric.ball (ctr v) r, HasDerivAt Φ (v.readDifferential η ζ) ζ)
    {z : ℂ} (hz : z ∈ Metric.ball (ctr v) r) :
    IsPrimitiveAlong η (segPath v hr hz) (fun t => Φ (seg v z t)) := by
  haveI := hgen
  intro t₀
  have hζ₀ : seg v z t₀ ∈ Metric.ball (ctr v) r := seg_mem_ball v hz t₀
  set w : Place ℂ F := (φ v).symm (seg v z t₀) with hw_def
  have hw : w ∈ (φ v).source := (φ v).map_target (hr hζ₀)
  have hφw : φ v w = seg v z t₀ := (φ v).right_inv (hr hζ₀)
  have hpt : segPath v hr hz t₀ = w := rfl
  refine ⟨Φ ∘ (φ v ∘ (φ w).symm), ?_, ?_⟩
  · rw [hpt]
    have hchg := readDifferential_change hfg hF (v := v) (w := w) hw
      (hreg _ hζ₀).1 (hreg _ hζ₀).2
    have hzt : ∀ᶠ ζ in 𝓝 (ctr w), ζ ∈ (φ w).target := extChartAt_target_mem_nhds _
    have hzs : ∀ᶠ ζ in 𝓝 (ctr w), (φ w).symm ζ ∈ (φ v).source :=
      (continuousAt_extChartAt_symm'' (mem_extChartAt_target _)).preimage_mem_nhds
        (extChartAt_source_mem_nhds' (by rw [extChartAt_to_inv]; exact hw))
    have hzb : ∀ᶠ ζ in 𝓝 (ctr w), φ v ((φ w).symm ζ) ∈ Metric.ball (ctr v) r := by
      have hcont : ContinuousAt (φ v ∘ (φ w).symm) (ctr w) :=
        (analyticAt_coordChange_and_continuousAt (mem_extChartAt_target w)
          (by rw [extChartAt_to_inv]; exact hw)).2
      refine hcont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ?_)
      show φ v ((φ w).symm (ctr w)) ∈ Metric.ball (ctr v) r
      rw [extChartAt_to_inv, hφw]
      exact hζ₀
    filter_upwards [hchg, hzt, hzs, hzb] with ζ h1 h2 h3 h4
    have hd := (hΦ _ h4).comp ζ (analyticAt_coordChange_and_continuousAt h2 h3).1.differentiableAt.hasDerivAt
    rw [h1]
    exact hd
  · have hmem : ∀ᶠ t in 𝓝 t₀, segPath v hr hz t ∈ (φ w).source := by
      have hc := (segPath v hr hz).continuous.continuousAt (x := t₀)
      rw [ContinuousAt, hpt] at hc
      exact hc.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℂ, ℂ)) w)
    filter_upwards [hmem] with t ht
    rw [hpt]
    show Φ (seg v z t) = Φ (φ v ((φ w).symm (φ w (segPath v hr hz t))))
    rw [(φ w).left_inv ht, segPath_apply, (φ v).right_inv (hr (seg_mem_ball v hz t))]

private theorem pathIntegral_segPath (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ChartCompatible F) (hgen : ∀ v : Place ℂ F, v.DCoordGenerates)
    {η : Ω[F⁄ℂ]} (hη : η ∈ regularDifferentials ℂ F) (v : Place ℂ F) {r : ℝ}
    (hr : Metric.ball (ctr v) r ⊆ (φ v).target)
    (hreg : ∀ ζ ∈ Metric.ball (ctr v) r,
      v.differentialCoeff η ∈ ((φ v).symm ζ).toValuationSubring ∧
        v.dCoordFn ∈ ((φ v).symm ζ).toValuationSubring)
    {Φ : ℂ → ℂ} (hΦ : ∀ ζ ∈ Metric.ball (ctr v) r, HasDerivAt Φ (v.readDifferential η ζ) ζ)
    {z : ℂ} (hz : z ∈ Metric.ball (ctr v) r) :
    pathIntegral η (segPath v hr hz) = Φ z - Φ (ctr v) := by
  rw [pathIntegral_eq_of_isPrimitiveAlong'
    (isPrimitiveAlong_segPath hfg hF hgen hη v hr hreg hΦ hz)]
  show Φ (seg v z 1) - Φ (seg v z 0) = _
  rw [seg_one, seg_zero]

omit [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in
/-- **A ball of primitives.**  Every first-kind form of a finite family has a primitive on a
common ball around the image of any place in its chart. -/
private theorem exists_ball_primitives (hF : ChartCompatible F)
    (hgen : ∀ v : Place ℂ F, v.DCoordGenerates)
    {n : ℕ} (η : Fin n → Ω[F⁄ℂ]) (hη : ∀ i, η i ∈ regularDifferentials ℂ F)
    (v : Place ℂ F) :
    ∃ r > 0, Metric.ball (ctr v) r ⊆ (φ v).target ∧
      (∀ i, ∀ ζ ∈ Metric.ball (ctr v) r,
        v.differentialCoeff (η i) ∈ ((φ v).symm ζ).toValuationSubring ∧
          v.dCoordFn ∈ ((φ v).symm ζ).toValuationSubring) ∧
      ∃ Φ : Fin n → ℂ → ℂ, ∀ i, ∀ ζ ∈ Metric.ball (ctr v) r,
        HasDerivAt (Φ i) (v.readDifferential (η i) ζ) ζ := by
  haveI := hgen
  have h1 : ∀ᶠ ζ in 𝓝 (ctr v), ζ ∈ (φ v).target := extChartAt_target_mem_nhds v
  have h2 : ∀ᶠ ζ in 𝓝 (ctr v), v.dCoordFn ∈ ((φ v).symm ζ).toValuationSubring :=
    eventually_mem_chart v (dCoordFn_mem_and_ne v).1
  have h3 : ∀ᶠ ζ in 𝓝 (ctr v), ∀ i,
      v.differentialCoeff (η i) ∈ ((φ v).symm ζ).toValuationSubring ∧
        AnalyticAt ℂ (v.readDifferential (η i)) ζ :=
    eventually_all.2 fun i =>
      (eventually_mem_chart v (PrimitiveAlongProof.differentialCoeff_mem (hη i) v)).and
        ((Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF v
            (PrimitiveAlongProof.differentialCoeff_mem (hη i) v)).mul
          (Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF v
            (dCoordFn_mem_and_ne v).1).deriv).eventually_analyticAt
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (h2.and h3))
  refine ⟨r, hr0, fun ζ hζ => (hball ζ hζ).1, fun i ζ hζ =>
    ⟨((hball ζ hζ).2.2 i).1, (hball ζ hζ).2.1⟩, ?_⟩
  have hex : ∀ i, ∃ Φ : ℂ → ℂ, ∀ ζ ∈ Metric.ball (ctr v) r,
      HasDerivAt Φ (v.readDifferential (η i) ζ) ζ := fun i => by
    have hd : DifferentiableOn ℂ (v.readDifferential (η i)) (Metric.ball (ctr v) r) :=
      fun ζ hζ => ((hball ζ hζ).2.2 i).2.differentiableAt.differentiableWithinAt
    exact hd.isExactOn_ball
  choose Φ hΦ using hex
  exact ⟨Φ, hΦ⟩

end Segment

/-! ## The single-valued real part of the primitive -/

section Global

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

/-- The integral of a combination `Σ c_i b_i` along a path. -/
private def lin {n : ℕ} (c : Fin n → ℂ) (b : Fin n → Ω[F⁄ℂ]) {P Q : Place ℂ F}
    (σ : Path P Q) : ℂ :=
  ∑ i, c i * pathIntegral (b i) σ

private theorem lin_symm {n : ℕ} (c : Fin n → ℂ) (b : Fin n → Ω[F⁄ℂ]) {P Q : Place ℂ F}
    (σ : Path P Q) : lin c b σ.symm = -lin c b σ := by
  simp only [lin, pathIntegral_symm, mul_neg, Finset.sum_neg_distrib]

private theorem lin_trans {n : ℕ} (c : Fin n → ℂ) (b : Fin n → Ω[F⁄ℂ])
    (hprim : ∀ i, ∀ {P Q : Place ℂ F} (γ : Path P Q), ∃ g, IsPrimitiveAlong (b i) γ g)
    {P Q R : Place ℂ F} (σ : Path P Q) (τ : Path Q R) :
    lin c b (σ.trans τ) = lin c b σ + lin c b τ := by
  simp only [lin, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pathIntegral_trans (hprim i σ) (hprim i τ)]

variable [PathConnectedSpace (Place ℂ F)]

/-- The real part of the primitive of the combination, read from the base point: the
well-definedness of `U` is exactly the vanishing of the real part on every loop. -/
private def U {n : ℕ} (c : Fin n → ℂ) (b : Fin n → Ω[F⁄ℂ]) (P₀ P : Place ℂ F) : ℝ :=
  (lin c b (PathConnectedSpace.somePath P₀ P)).re

private theorem U_eq {n : ℕ} (c : Fin n → ℂ) (b : Fin n → Ω[F⁄ℂ])
    (hprim : ∀ i, ∀ {P Q : Place ℂ F} (γ : Path P Q), ∃ g, IsPrimitiveAlong (b i) γ g)
    (hc : ∀ (P : Place ℂ F) (γ : Path P P), (lin c b γ).re = 0)
    (P₀ : Place ℂ F) {P : Place ℂ F} (σ : Path P₀ P) : U c b P₀ P = (lin c b σ).re := by
  have h := hc P₀ ((PathConnectedSpace.somePath P₀ P).trans σ.symm)
  rw [lin_trans c b hprim, lin_symm, Complex.add_re, Complex.neg_re] at h
  unfold U
  linarith

variable [IsCurveOver ℂ F] [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

/-- **`U` is locally the real part of a primitive**: near any place, on a ball of its chart,
`U` differs from its value at the place by the real part of a primitive of the combination. -/
private theorem U_local (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ChartCompatible F) (hgen : ∀ v : Place ℂ F, v.DCoordGenerates)
    {n : ℕ} (c : Fin n → ℂ) (b : Fin n → Ω[F⁄ℂ]) (hb : ∀ i, b i ∈ regularDifferentials ℂ F)
    (hprim : ∀ i, ∀ {P Q : Place ℂ F} (γ : Path P Q), ∃ g, IsPrimitiveAlong (b i) γ g)
    (hc : ∀ (P : Place ℂ F) (γ : Path P P), (lin c b γ).re = 0)
    (P₀ v : Place ℂ F) :
    ∃ r > 0, ∃ Φ : ℂ → ℂ,
      (∀ ζ ∈ Metric.ball (ctr v) r, HasDerivAt Φ (∑ i, c i * v.readDifferential (b i) ζ) ζ) ∧
      ∀ ζ ∈ Metric.ball (ctr v) r,
        U c b P₀ ((φ v).symm ζ) = U c b P₀ v + ((Φ ζ).re - (Φ (ctr v)).re) := by
  obtain ⟨r, hr0, hrt, hreg, Φ, hΦ⟩ := exists_ball_primitives hF hgen b hb v
  refine ⟨r, hr0, fun ζ => ∑ i, c i * Φ i ζ, fun ζ hζ => ?_, fun ζ hζ => ?_⟩
  · exact HasDerivAt.fun_sum fun i _ => (hΦ i ζ hζ).const_mul (c i)
  · rw [U_eq c b hprim hc P₀ ((PathConnectedSpace.somePath P₀ v).trans (segPath v hrt hζ)),
      lin_trans c b hprim, Complex.add_re]
    unfold U
    congr 1
    have hlin : lin c b (segPath v hrt hζ) = ∑ i, c i * Φ i ζ - ∑ i, c i * Φ i (ctr v) := by
      simp only [lin, ← Finset.sum_sub_distrib, ← mul_sub]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pathIntegral_segPath hfg hF hgen (hb i) v hrt (hreg i) (hΦ i) hζ]
    rw [hlin, Complex.sub_re]

private theorem continuous_U (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ChartCompatible F) (hgen : ∀ v : Place ℂ F, v.DCoordGenerates)
    {n : ℕ} (c : Fin n → ℂ) (b : Fin n → Ω[F⁄ℂ]) (hb : ∀ i, b i ∈ regularDifferentials ℂ F)
    (hprim : ∀ i, ∀ {P Q : Place ℂ F} (γ : Path P Q), ∃ g, IsPrimitiveAlong (b i) γ g)
    (hc : ∀ (P : Place ℂ F) (γ : Path P P), (lin c b γ).re = 0)
    (P₀ : Place ℂ F) : Continuous (U c b P₀) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  obtain ⟨r, hr0, Φ, hΦ, hU⟩ := U_local hfg hF hgen c b hb hprim hc P₀ v
  have hev : ∀ᶠ P in 𝓝 v, P ∈ (φ v).source ∧ φ v P ∈ Metric.ball (ctr v) r := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℂ, ℂ)) v,
      (continuousAt_extChartAt (I := 𝓘(ℂ, ℂ)) v).preimage_mem_nhds
        (Metric.ball_mem_nhds _ hr0)] with P h1 h2
    exact ⟨h1, h2⟩
  have heq : (fun P => U c b P₀ v + ((Φ (φ v P)).re - (Φ (ctr v)).re)) =ᶠ[𝓝 v] U c b P₀ := by
    filter_upwards [hev] with P hP
    have h := hU (φ v P) hP.2
    rw [(φ v).left_inv hP.1] at h
    exact h.symm
  have hΦc : ContinuousAt Φ (φ v v) := (hΦ _ (Metric.mem_ball_self hr0)).continuousAt
  have hcont : ContinuousAt (fun P => U c b P₀ v + ((Φ (φ v P)).re - (Φ (ctr v)).re)) v := by
    refine continuousAt_const.add (ContinuousAt.sub ?_ continuousAt_const)
    exact Complex.continuous_re.continuousAt.comp
      (ContinuousAt.comp hΦc (continuousAt_extChartAt (I := 𝓘(ℂ, ℂ)) v))
  exact hcont.congr heq

variable [CompactSpace (Place ℂ F)]

/-- **The maximum principle closes the argument**: `U` attains its maximum, so the combination
vanishes, so the coefficients do. -/
private theorem coeff_eq_zero (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ChartCompatible F) (hgen : ∀ v : Place ℂ F, v.DCoordGenerates)
    {n : ℕ} (c : Fin n → ℂ) (b : Fin n → Ω[F⁄ℂ]) (hb : ∀ i, b i ∈ regularDifferentials ℂ F)
    (hli : LinearIndependent ℂ b)
    (hprim : ∀ i, ∀ {P Q : Place ℂ F} (γ : Path P Q), ∃ g, IsPrimitiveAlong (b i) γ g)
    (hc : ∀ (P : Place ℂ F) (γ : Path P P), (lin c b γ).re = 0) : c = 0 := by
  haveI := hgen
  obtain ⟨P₀⟩ : Nonempty (Place ℂ F) := inferInstance
  obtain ⟨P₁, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_U hfg hF hgen c b hb hprim hc P₀).continuousOn
  obtain ⟨r, hr0, Φ, hΦ, hU⟩ := U_local hfg hF hgen c b hb hprim hc P₀ P₁
  have hlocmax : IsLocalMax (fun ζ => (Φ ζ).re) (ctr P₁) := by
    filter_upwards [Metric.ball_mem_nhds (ctr P₁) hr0] with ζ hζ
    have h1 := hU ζ hζ
    have h2 : U c b P₀ ((φ P₁).symm ζ) ≤ U c b P₀ P₁ := hmax (mem_univ _)
    linarith
  have hdiff : DifferentiableOn ℂ Φ (Metric.ball (ctr P₁) r) := fun ζ hζ =>
    (hΦ ζ hζ).differentiableAt.differentiableWithinAt
  have han : AnalyticAt ℂ Φ (ctr P₁) := hdiff.analyticAt (Metric.ball_mem_nhds _ hr0)
  have hconst := eventually_eq_of_isLocalMax_re han hlocmax
  have hzero : ∀ᶠ ζ in 𝓝 (ctr P₁), ∑ i, c i * P₁.readDifferential (b i) ζ = 0 := by
    filter_upwards [hconst.eventually_nhds, Metric.ball_mem_nhds (ctr P₁) hr0] with ζ hζ hζb
    have h1 : HasDerivAt Φ 0 ζ := by
      refine (hasDerivAt_const ζ (Φ (ctr P₁))).congr_of_eventuallyEq ?_
      filter_upwards [hζ] with ζ' hζ' using hζ'
    exact (hΦ ζ hζb).unique h1
  have hsum := readDifferential_finset_sum hF P₁ Finset.univ c b
    (fun i _ => PrimitiveAlongProof.differentialCoeff_mem (hb i) P₁)
  have hR0 : ∀ᶠ ζ in 𝓝 (ctr P₁), P₁.readDifferential (∑ i, c i • b i) ζ = 0 := by
    filter_upwards [hsum, hzero] with ζ h1 h2
    rw [h1, h2]
  have hω : ∑ i, c i • b i = 0 := eq_zero_of_readDifferential_eventually_eq_zero hF P₁ _ hR0
  funext i
  exact Fintype.linearIndependent_iff.1 hli c hω i

end Global

/-! ## A real linear functional is read by a combination of first-kind forms -/

section Functional

variable {n : ℕ}

/-- The combination of first-kind forms attached to a real linear functional. -/
private def coefVec (ℓ : (Fin n → ℂ) →ₗ[ℝ] ℝ) (i : Fin n) : ℂ :=
  (ℓ (Pi.single i 1) : ℂ) - Complex.I * (ℓ (Pi.single i Complex.I) : ℂ)

/-- The functional is the real part of the integral of that combination. -/
private theorem apply_eq_re_sum (ℓ : (Fin n → ℂ) →ₗ[ℝ] ℝ) (w : Fin n → ℂ) :
    ℓ w = (∑ i, coefVec ℓ i * w i).re := by
  classical
  have hw : w = ∑ i, ((w i).re • (Pi.single i (1 : ℂ) : Fin n → ℂ) +
      (w i).im • (Pi.single i Complex.I : Fin n → ℂ)) := by
    ext j
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
      Complex.real_smul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact (Complex.re_add_im (w j)).symm
  conv_lhs => rw [hw]
  simp only [map_sum, map_add, map_smul, smul_eq_mul, Complex.re_sum, coefVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im]
  ring

end Functional

end SpanRealProof

end AlgebraicCurve

open AlgebraicCurve.SpanRealProof in

theorem AlgebraicCurve.span_real_pathPeriodLattice_eq_top
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F] [HasCanonicalDivisor (K := ℂ) (F := F)]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    {n : ℕ} (b : Module.Basis (Fin n) ℂ ↥(regularDifferentials ℂ F)) :
    Submodule.span ℝ (pathPeriodLattice (fun i => (b i : Ω[F⁄ℂ])) : Set (Fin n → ℂ)) = ⊤ := by
  obtain ⟨x, hx, hxfd⟩ := id hfg
  haveI := essFiniteType_of_transcendental_of_finiteDimensional hx hxfd
  have hgen : ∀ v : Place ℂ F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have hF' : ChartCompatible F := hF
  haveI : LocallyPathConnectedSpace (Place ℂ F) :=
    ChartedSpace.locallyPathConnectedSpace ℂ (Place ℂ F)
  haveI : PathConnectedSpace (Place ℂ F) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  set b' : Fin n → Ω[F⁄ℂ] := fun i => (b i : Ω[F⁄ℂ]) with hb'_def
  have hb' : ∀ i, b' i ∈ regularDifferentials ℂ F := fun i => (b i).2
  have hli : LinearIndependent ℂ b' :=
    b.linearIndependent.map' (regularDifferentials ℂ F).subtype (Submodule.ker_subtype _)
  have hprim : ∀ i, ∀ {P Q : Place ℂ F} (γ : Path P Q), ∃ g, IsPrimitiveAlong (b' i) γ g :=
    fun i P Q γ =>
      (exists_isPrimitiveAlong_of_mem_regularDifferentials F hfg hF (b' i) (hb' i) γ).1
  by_contra htop
  obtain ⟨ℓ, hℓ0, hℓbot⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 htop) inferInstance
  have hloop : ∀ (P : Place ℂ F) (γ : Path P P), ℓ (fun i => pathIntegral (b' i) γ) = 0 := by
    intro P γ
    have hmem : (fun i => pathIntegral (b' i) γ) ∈
        Submodule.span ℝ (pathPeriodLattice b' : Set (Fin n → ℂ)) :=
      Submodule.subset_span (mem_pathPeriodLattice_of_loop b' γ)
    have h : ℓ (fun i => pathIntegral (b' i) γ) ∈
        Submodule.map ℓ (Submodule.span ℝ (pathPeriodLattice b' : Set (Fin n → ℂ))) :=
      Submodule.mem_map_of_mem hmem
    rw [hℓbot, Submodule.mem_bot] at h
    exact h
  have hc : ∀ (P : Place ℂ F) (γ : Path P P), (lin (coefVec ℓ) b' γ).re = 0 := by
    intro P γ
    have h := hloop P γ
    rw [apply_eq_re_sum] at h
    exact h
  have hc0 : coefVec ℓ = 0 := coeff_eq_zero hfg hF' hgen (coefVec ℓ) b' hb' hli hprim hc
  refine hℓ0 (LinearMap.ext fun w => ?_)
  rw [apply_eq_re_sum ℓ w, hc0]
  simp


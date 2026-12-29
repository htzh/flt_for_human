/-
# The projected-segment dictionary between `ℍ` and `Place ℂ (X_H(M))`

The intrinsic chart/path dictionary between the modular upper half plane and the curve
`X_H(M)`.  The definitions record:

* `PtChartedHolomorphic D`: the place map `D.pt` reads analytically in the existing
  `Place ℂ (X_H(M))` charts, with eventual membership in the chart source.
* `PtPullbackCompatible D Φ`: the local pullback law of one-forms,
  `(D.pt)^*(Φ f) = f dτ`, stated with `Place.readDifferential` in the chart centred at
  `D.pt τ`, including its vanishing derivative at ramification points.
* `PtSegmentPathsFromI D`: the projected segment from `I` is a path in the place space
  along `D.pt ∘ segmentPath`.

The main theorem `pathIntegral_projectedSegment` proves the projected-segment identity
from these hypotheses.  The two analytic inputs `PtChartedHolomorphic` and
`PtPullbackCompatible` are explicit hypotheses here; the chain-rule, local-primitive and
path-integral steps are proved without the A-side Riemann-bilinear or
multiplier/Petersson routes.
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.Surface
public import FLTForHuman.AlgebraicCurve.AbelJacobi.ConverseAbel
public import FLTForHuman.AlgebraicCurve.AbelJacobi.PrimitiveAlong
public import FLTForHuman.AlgebraicCurve.Place.ReadDifferential
public import FLTForHuman.ModularCurve.ComplexPlaceDictionaryOf
public import FLTForHuman.ModularCurve.XH.Curve
public import FLTForHuman.ModularForms.EichlerShimura.PeriodOf
public import FLTForHuman.ModularForms.EichlerShimura.ExistsEquivariantPrimitive
public import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve UpperHalfPlane Filter Set
open scoped Manifold ContDiff MatrixGroups ModularForm Topology

namespace PeriodDictionary

section Vocabulary

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

local notation "Γ" => CohCarrier.GammaH M H
local notation "F" => ModularCurve.XH M H
local notation "SH" => ModularCurve.SH M H

/-- The complex-place dictionary of `X_H(M)`. -/
abbrev Dict (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :=
  ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
    (ModularCurve.xHFunctionField M H)

/-- The differential dictionary `S₂(Γ_H(M)) ≃ H⁰(X_H(M), Ω¹)`. -/
abbrev DiffEquiv (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :=
  ModularCurve.SH M H ≃ₗ[ℂ] FirstKind (ModularCurve.XH M H)

/-- **Chart holomorphy of the place map**: near every `τ₀ : ℍ`, `D.pt` lands in the
source of the chart centred at `v = D.pt τ₀`, and its chart coordinate is analytic at
`τ₀` (with the convention that `ofComplex` identifies `ℂ` with `ℍ` near `τ₀`). -/
structure PtChartedHolomorphic (D : Dict M H) : Prop where
  mem : ∀ τ₀ : ℍ, ∀ᶠ ζ in 𝓝 (τ₀ : ℂ),
    D.pt (ofComplex ζ) ∈ (extChartAt 𝓘(ℂ, ℂ) (D.pt τ₀)).source
  analytic : ∀ τ₀ : ℍ,
    AnalyticAt ℂ (fun ζ : ℂ =>
      extChartAt 𝓘(ℂ, ℂ) (D.pt τ₀) (D.pt (ofComplex ζ))) (τ₀ : ℂ)

/-- **Local pullback of one-forms along `D.pt`**.  For every `f` and every centre `τ`,
in the chart at `v = D.pt τ`, the chart reading of `Φ f` evaluated at the coordinate of
`D.pt (ofComplex ζ)`, multiplied by the derivative of that coordinate, is `f` at
`ofComplex ζ`.  The derivative is the derivative of the chart coordinate `c(ζ)`; at
ramification points `c'(τ) = 0`, and no division by `c'` occurs. -/
def PtPullbackCompatible (D : Dict M H) (Φ : DiffEquiv M H) : Prop :=
  ∀ (τ : ℍ) (f : SH),
    ∀ᶠ ζ in 𝓝 (τ : ℂ),
      (D.pt τ).readDifferential (Φ f : Ω[F⁄ℂ])
          (extChartAt 𝓘(ℂ, ℂ) (D.pt τ) (D.pt (ofComplex ζ))) *
        deriv (fun w : ℂ =>
          extChartAt 𝓘(ℂ, ℂ) (D.pt τ) (D.pt (ofComplex w))) ζ =
        (f (ofComplex ζ) : ℂ)

/-- The chart-reading form of the pullback law: the coefficient of `Φ f` against the
uniformiser `v.dCoordFn` read at `D.pt`, times the derivative of the reading of the
uniformiser along `D.pt`, is `f`.  This is the `chartRead`/`dCoord` spelling of
`PtPullbackCompatible`; the two agree whenever `D.pt` is chart-holomorphic. -/
def PtPullbackCompatibleChartRead (D : Dict M H) (Φ : DiffEquiv M H) : Prop :=
  ∀ (τ : ℍ) (f : SH),
    let v := D.pt τ
    ∀ᶠ ζ in 𝓝 (τ : ℂ),
      v.chartRead (v.differentialCoeff (Φ f : Ω[F⁄ℂ]))
          (extChartAt 𝓘(ℂ, ℂ) v (D.pt (ofComplex ζ))) *
        deriv (fun w : ℂ =>
          v.chartRead v.dCoordFn
            (extChartAt 𝓘(ℂ, ℂ) v (D.pt (ofComplex w)))) ζ =
        (f (ofComplex ζ) : ℂ)

/-- The projected segment identity for the segment from `τ₀` to `τ₁`: `σ` is a path in
the place space whose value at each time is the image of the upper-half-plane segment
under `D.pt`. -/
def ProjectedSegmentPath (D : Dict M H) (τ₀ τ₁ : ℍ) (σ : Path (D.pt τ₀) (D.pt τ₁)) : Prop :=
  ∀ t : unitInterval, σ t = D.pt (ModularCurve.segmentPath τ₀ τ₁ (t : ℝ))

/-- Every upper-half-plane segment from `I` projects to a path in the place space. -/
def PtSegmentPathsFromI (D : Dict M H) : Prop :=
  ∀ τ : ℍ, ∃ σ : Path (D.pt I) (D.pt τ),
    ProjectedSegmentPath D I τ σ

/-- Every upper-half-plane segment projects to a path in the place space. -/
def PtSegmentPaths (D : Dict M H) : Prop :=
  ∀ τ₀ τ₁ : ℍ, ∃ σ : Path (D.pt τ₀) (D.pt τ₁),
    ProjectedSegmentPath D τ₀ τ₁ σ

/-- The exact projected-segment identity: the integral of `Φ f` along the projected
segment is the modular segment integral. -/
def SegmentPathsProjected (D : Dict M H) (Φ : DiffEquiv M H) : Prop :=
  ∀ τ₀ τ₁ : ℍ, ∃ σ : Path (D.pt τ₀) (D.pt τ₁),
    ∀ f : SH,
      pathIntegral (Φ f : Ω[F⁄ℂ]) σ =
        ModularCurve.periodAlongOf Γ τ₀ τ₁ f

end Vocabulary

section ReadDifferentialCalculus

/-- A regular differential reads analytically in the chart at every place. -/
lemma analyticAt_readDifferential_of_mem {F : Type*} [Field F] [Algebra ℂ F]
    [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [T2Space (Place ℂ F)]
    (hF : PrimitiveAlongProof.ChartCompatible F)
    (v : Place ℂ F) {θ : Ω[F⁄ℂ]} (hθ : θ ∈ regularDifferentials ℂ F) :
    AnalyticAt ℂ (v.readDifferential θ) (extChartAt 𝓘(ℂ, ℂ) v v) := by
  have : v.DCoordGenerates := dCoordGenerates_of_isCurveOver (K := ℂ) (F := F) v
  have hmem : v.differentialCoeff θ ∈ v.toValuationSubring :=
    PrimitiveAlongProof.differentialCoeff_mem hθ v
  have hπ : v.dCoordFn ∈ v.toValuationSubring := PrimitiveAlongProof.dCoordFn_mem v
  have h1 : AnalyticAt ℂ (v.chartRead (v.differentialCoeff θ)) (extChartAt 𝓘(ℂ, ℂ) v v) :=
    Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF v hmem
  have h2 : AnalyticAt ℂ (v.chartRead v.dCoordFn) (extChartAt 𝓘(ℂ, ℂ) v v) :=
    Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF v hπ
  have hfun : v.readDifferential θ =
      fun z => v.chartRead (v.differentialCoeff θ) z * deriv (v.chartRead v.dCoordFn) z := rfl
  rw [hfun]
  exact h1.mul h2.deriv

/-- A regular differential has a primitive in a ball around the image of every place in
its chart. -/
lemma exists_local_primitive_of_mem {F : Type*} [Field F] [Algebra ℂ F]
    [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [T2Space (Place ℂ F)]
    (hF : PrimitiveAlongProof.ChartCompatible F)
    (v : Place ℂ F) {θ : Ω[F⁄ℂ]} (hθ : θ ∈ regularDifferentials ℂ F) :
    ∃ r > 0, ∃ P : ℂ → ℂ,
      ∀ z ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) r,
        HasDerivAt P (v.readDifferential θ z) z := by
  have han := analyticAt_readDifferential_of_mem hF v hθ
  obtain ⟨r, hr, hball⟩ := han.exists_ball_analyticOnNhd
  obtain ⟨P, hP⟩ := hball.differentiableOn.isExactOn_ball
  exact ⟨r, hr, P, hP⟩

end ReadDifferentialCalculus

section ProjectedPaths

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

/-- The straight segment `τ₀ → τ₁` of `ℍ`, as a `Path`. -/
noncomputable def segmentPathPath (τ₀ τ₁ : ℍ) : Path τ₀ τ₁ where
  toFun t := ModularCurve.segmentPath τ₀ τ₁ (t : ℝ)
  continuous_toFun :=
    (ModularCurve.continuous_segmentPath τ₀ τ₁).comp continuous_subtype_val
  source' := by
    show ModularCurve.segmentPath τ₀ τ₁ ((0 : unitInterval) : ℝ) = τ₀
    rw [show ((0 : unitInterval) : ℝ) = (0 : ℝ) from rfl]
    apply UpperHalfPlane.ext
    simp [ModularCurve.segmentPath, ModularCurve.segmentPoint, ModularCurve.clamp01]
  target' := by
    show ModularCurve.segmentPath τ₀ τ₁ ((1 : unitInterval) : ℝ) = τ₁
    rw [show ((1 : unitInterval) : ℝ) = (1 : ℝ) from rfl]
    apply UpperHalfPlane.ext
    simp [ModularCurve.segmentPath, ModularCurve.segmentPoint, ModularCurve.clamp01]

/-- The projected segment is a path when the place map is continuous. -/
lemma projectedSegmentPath_of_continuous (D : Dict M H) (τ₀ τ₁ : ℍ)
    (hcont : Continuous D.pt) :
    ProjectedSegmentPath D τ₀ τ₁ ((segmentPathPath τ₀ τ₁).map hcont) := by
  intro t
  rw [Path.map_coe]
  rfl

/-- Continuity of the place map induces the projected segments. -/
theorem ptSegmentPaths_of_continuous (D : Dict M H) (hcont : Continuous D.pt) :
    PtSegmentPaths D :=
  fun τ₀ τ₁ => ⟨_, projectedSegmentPath_of_continuous D τ₀ τ₁ hcont⟩

/-- Continuity of the place map induces the projected segments from `I`. -/
theorem ptSegmentPathsFromI_of_continuous (D : Dict M H) (hcont : Continuous D.pt) :
    PtSegmentPathsFromI D :=
  fun τ => ⟨_, projectedSegmentPath_of_continuous D I τ hcont⟩

end ProjectedPaths

section ChartContinuity

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

local notation "F" => ModularCurve.XH M H

/-- The chart coordinate of the place map is continuous at every point, as an analytic
function; consequently `D.pt` itself is continuous on `ℍ`.  This turns the chart
holomorphy input into the projected paths without a separate continuity hypothesis. -/
theorem continuousAt_pt_of_chartedHolomorphic (D : Dict M H)
    (hholo : PtChartedHolomorphic D) (τ : ℍ) :
    ContinuousAt D.pt τ := by
  have hτtgt : τ ∈ UpperHalfPlane.ofComplex.target := by
    simp [UpperHalfPlane.ofComplex]
  rw [UpperHalfPlane.ofComplex.continuousAt_iff_continuousAt_comp_right hτtgt]
  change ContinuousAt (D.pt ∘ UpperHalfPlane.ofComplex) (τ : ℂ)
  set v : Place ℂ F := D.pt τ with hv
  let c : ℂ → ℂ := fun ζ : ℂ =>
    extChartAt 𝓘(ℂ, ℂ) v (D.pt (UpperHalfPlane.ofComplex ζ))
  have hca : AnalyticAt ℂ c (τ : ℂ) := by
    simpa only [c, hv] using hholo.analytic τ
  have hmem : ∀ᶠ ζ in 𝓝 (τ : ℂ),
      D.pt (UpperHalfPlane.ofComplex ζ) ∈ (extChartAt 𝓘(ℂ, ℂ) v).source := by
    simpa only [hv] using hholo.mem τ
  have heq : (D.pt ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      ((extChartAt 𝓘(ℂ, ℂ) v).symm ∘ c) := by
    filter_upwards [hmem] with ζ hζ
    show D.pt (UpperHalfPlane.ofComplex ζ) =
      (extChartAt 𝓘(ℂ, ℂ) v).symm
        (extChartAt 𝓘(ℂ, ℂ) v (D.pt (UpperHalfPlane.ofComplex ζ)))
    exact ((extChartAt 𝓘(ℂ, ℂ) v).left_inv hζ).symm
  have hsymm : ContinuousAt ((extChartAt 𝓘(ℂ, ℂ) v).symm) (c (τ : ℂ)) := by
    have hcτ : c (τ : ℂ) = extChartAt 𝓘(ℂ, ℂ) v v := by
      dsimp only [c]
      rw [UpperHalfPlane.ofComplex_apply τ]
    rw [hcτ]
    exact continuousAt_extChartAt_symm (I := 𝓘(ℂ, ℂ)) v
  have hcomp : ContinuousAt ((extChartAt 𝓘(ℂ, ℂ) v).symm ∘ c) (τ : ℂ) :=
    hsymm.comp hca.continuousAt
  exact hcomp.congr heq.symm

/-- Chart holomorphy of the place map implies its continuity on `ℍ`. -/
theorem continuous_pt_of_chartedHolomorphic (D : Dict M H)
    (hholo : PtChartedHolomorphic D) :
    Continuous D.pt :=
  continuous_iff_continuousAt.mpr fun τ => continuousAt_pt_of_chartedHolomorphic D hholo τ

/-- Chart holomorphy alone produces the projected segments from `I`. -/
theorem ptSegmentPathsFromI_of_chartedHolomorphic (D : Dict M H)
    (hholo : PtChartedHolomorphic D) :
    PtSegmentPathsFromI D :=
  ptSegmentPathsFromI_of_continuous D (continuous_pt_of_chartedHolomorphic D hholo)

/-- Chart holomorphy alone produces all projected segments. -/
theorem ptSegmentPaths_of_chartedHolomorphic (D : Dict M H)
    (hholo : PtChartedHolomorphic D) :
    PtSegmentPaths D :=
  ptSegmentPaths_of_continuous D (continuous_pt_of_chartedHolomorphic D hholo)

end ChartContinuity

section ProjectedSegmentTheorem

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

local notation "Γ" => CohCarrier.GammaH M H
local notation "F" => ModularCurve.XH M H
local notation "SH" => ModularCurve.SH M H

/-- **The projected-segment theorem.**  Assume the place map is chart-holomorphic near
every point (`hholo`), the differential dictionary satisfies the intrinsic local
pullback law (`hpull`), and `σ` is the projected segment from `D.pt τ₀` to
`D.pt τ₁`.  Then the path integral of `Φ f` along `σ` is the modular segment integral. -/
theorem pathIntegral_projectedSegment
    (D : Dict M H) (Φ : DiffEquiv M H)
    (hholo : PtChartedHolomorphic D)
    (hpull : PtPullbackCompatible D Φ)
    (τ₀ τ₁ : ℍ) (σ : Path (D.pt τ₀) (D.pt τ₁))
    (hσ : ProjectedSegmentPath D τ₀ τ₁ σ)
    (f : SH) :
    pathIntegral (Φ f : Ω[F⁄ℂ]) σ =
      ModularCurve.periodAlongOf Γ τ₀ τ₁ f := by
  have : (CohCarrier.GammaH M H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (CohCarrier.Gamma1_le_GammaH M H)
  have hF : PrimitiveAlongProof.ChartCompatible F := AlgebraicCurve.chartsRead F
  obtain ⟨Fprim, hFprim⟩ := ModularCurve.exists_hasEquivariantPrimitiveOf Γ f
  let G : unitInterval → ℂ := fun t =>
    Fprim (ModularCurve.segmentPath τ₀ τ₁ (t : ℝ))
  have hprim : IsPrimitiveAlong (Φ f : Ω[F⁄ℂ]) σ G := by
    intro t₀
    set τs : ℍ := ModularCurve.segmentPath τ₀ τ₁ (t₀ : ℝ) with hτs
    set v : Place ℂ F := D.pt τs with hv
    let c : ℂ → ℂ := fun ζ : ℂ =>
      extChartAt 𝓘(ℂ, ℂ) v (D.pt (ofComplex ζ))
    have hcτ : c (τs : ℂ) = extChartAt 𝓘(ℂ, ℂ) v v := by
      dsimp only [c]
      rw [ofComplex_apply τs]
    have hca : AnalyticAt ℂ c (τs : ℂ) := by
      simpa only [c, hv] using hholo.analytic τs
    have hmem : ∀ᶠ ζ in 𝓝 (τs : ℂ),
        D.pt (ofComplex ζ) ∈ (extChartAt 𝓘(ℂ, ℂ) v).source := by
      simpa only [hv] using hholo.mem τs
    obtain ⟨r, hr, P₀, hP₀⟩ :=
      exists_local_primitive_of_mem hF v (θ := (Φ f : Ω[F⁄ℂ])) (Φ f).2
    have hc_ball : ∀ᶠ ζ in 𝓝 (τs : ℂ),
        c ζ ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) r := by
      refine hca.continuousAt.preimage_mem_nhds ?_
      rw [hcτ]
      exact Metric.ball_mem_nhds _ hr
    have hc_analytic : ∀ᶠ ζ in 𝓝 (τs : ℂ), AnalyticAt ℂ c ζ :=
      hca.eventually_analyticAt
    have hderivP₀ : ∀ᶠ ζ in 𝓝 (τs : ℂ),
        HasDerivAt (P₀ ∘ c)
          (v.readDifferential (Φ f : Ω[F⁄ℂ]) (c ζ) * deriv c ζ) ζ := by
      filter_upwards [hc_ball, hc_analytic] with ζ hzb hza
      have h1 : HasDerivAt P₀ (v.readDifferential (Φ f : Ω[F⁄ℂ]) (c ζ)) (c ζ) :=
        hP₀ (c ζ) hzb
      have h2 : HasDerivAt c (deriv c ζ) ζ := hza.differentiableAt.hasDerivAt
      exact h1.comp ζ h2
    have him : ∀ᶠ ζ in 𝓝 (τs : ℂ), 0 < ζ.im :=
      isOpen_upperHalfPlaneSet.mem_nhds τs.im_pos
    have hderivF : ∀ᶠ ζ in 𝓝 (τs : ℂ),
        HasDerivAt (Fprim ∘ ofComplex) (f (ofComplex ζ)) ζ := by
      filter_upwards [him] with ζ hζ
      have h := hFprim.1 (ofComplex ζ)
      rwa [show ((ofComplex ζ : ℍ) : ℂ) = ζ from
        congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos hζ)] at h
    have hpullτ : ∀ᶠ ζ in 𝓝 (τs : ℂ),
        v.readDifferential (Φ f : Ω[F⁄ℂ]) (c ζ) * deriv c ζ =
          (f (ofComplex ζ) : ℂ) := by
      simpa only [c, hv] using hpull τs f
    have hderivF' : ∀ᶠ ζ in 𝓝 (τs : ℂ),
        HasDerivAt (P₀ ∘ c) (f (ofComplex ζ)) ζ := by
      filter_upwards [hderivP₀, hpullτ] with ζ h1 h2
      rwa [h2] at h1
    have hsub := CellPeriods.eventually_sub_eq (Φ₁ := Fprim ∘ ofComplex)
      (Φ₂ := P₀ ∘ c) hderivF hderivF'
    let z₀ : ℂ := extChartAt 𝓘(ℂ, ℂ) v v
    let P : ℂ → ℂ := fun z => P₀ z + (Fprim τs - P₀ z₀)
    have hP : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) v v),
        HasDerivAt P (v.readDifferential (Φ f : Ω[F⁄ℂ]) z) z := by
      filter_upwards [Metric.ball_mem_nhds (extChartAt 𝓘(ℂ, ℂ) v v) hr] with z hz
      exact (hP₀ z hz).add_const _
    have hsub' : ∀ᶠ ζ in 𝓝 (τs : ℂ),
        P (c ζ) = Fprim (ofComplex ζ) := by
      filter_upwards [hsub] with ζ hζ
      have hζ' : P₀ (c ζ) - Fprim (ofComplex ζ) = P₀ z₀ - Fprim τs := by
        simpa only [z₀, Function.comp_apply, hcτ, ofComplex_apply] using hζ
      dsimp only [P]
      linear_combination hζ'
    have hτs_coe : (τs : ℂ) = ModularCurve.segmentPoint τ₀ τ₁ (t₀ : ℝ) := by
      rw [hτs]
      exact ModularCurve.coe_segmentPath τ₀ τ₁ (t₀ : ℝ)
    have hEv_seg : ∀ᶠ t : unitInterval in 𝓝 t₀,
        P (c (ModularCurve.segmentPoint τ₀ τ₁ (t : ℝ))) =
          Fprim (ofComplex (ModularCurve.segmentPoint τ₀ τ₁ (t : ℝ))) := by
      have hcont_seg : ContinuousAt
          (fun t : unitInterval => ModularCurve.segmentPoint τ₀ τ₁ (t : ℝ)) t₀ :=
        ((ModularCurve.continuous_segmentPoint τ₀ τ₁).comp
          continuous_subtype_val).continuousAt
      rw [hτs_coe] at hsub'
      exact hcont_seg.eventually hsub'
    have hvσ : σ t₀ = v := by
      simpa only [hv, hτs] using hσ t₀
    refine ⟨P, ?_, ?_⟩
    · rw [hvσ]
      exact hP
    · rw [hvσ]
      filter_upwards [hEv_seg] with t ht
      have hseg_of : ofComplex (ModularCurve.segmentPoint τ₀ τ₁ (t : ℝ)) =
          ModularCurve.segmentPath τ₀ τ₁ (t : ℝ) := by
        have h := ofComplex_apply (ModularCurve.segmentPath τ₀ τ₁ (t : ℝ))
        rwa [ModularCurve.coe_segmentPath] at h
      calc
        G t = Fprim (ofComplex (ModularCurve.segmentPoint τ₀ τ₁ (t : ℝ))) := by
              dsimp only [G]
              rw [hseg_of]
        _ = P (c (ModularCurve.segmentPoint τ₀ τ₁ (t : ℝ))) := ht.symm
        _ = P (extChartAt 𝓘(ℂ, ℂ) v (σ t)) := by
              congr 1
              dsimp only [c]
              rw [hseg_of, hσ t]
  have hG0 : G 0 = Fprim τ₀ := by
    dsimp only [G]
    rw [show ((0 : unitInterval) : ℝ) = (0 : ℝ) from rfl]
    congr 1
    apply UpperHalfPlane.ext
    simp [ModularCurve.segmentPath, ModularCurve.segmentPoint, ModularCurve.clamp01]
  have hG1 : G 1 = Fprim τ₁ := by
    dsimp only [G]
    rw [show ((1 : unitInterval) : ℝ) = (1 : ℝ) from rfl]
    congr 1
    apply UpperHalfPlane.ext
    simp [ModularCurve.segmentPath, ModularCurve.segmentPoint, ModularCurve.clamp01]
  calc
    pathIntegral (Φ f : Ω[F⁄ℂ]) σ = G 1 - G 0 :=
      CellPeriods.pathIntegral_eq_of_isPrimitiveAlong hprim
    _ = Fprim τ₁ - Fprim τ₀ := by rw [hG1, hG0]
    _ = ModularCurve.periodAlongOf Γ τ₀ τ₁ f :=
      (ModularCurve.periodAlongOf_eq_sub Γ f hFprim.1 τ₀ τ₁).symm

end ProjectedSegmentTheorem

section PullbackForms

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

local notation "F" => ModularCurve.XH M H

/-- The two intrinsic pullback laws agree: the `readDifferential` form and the
`chartRead`/`dCoord` form differ by the chain rule for the chart coordinate along the
place map. -/
theorem ptPullbackCompatible_iff_chartRead
    (D : Dict M H) (Φ : DiffEquiv M H) (hholo : PtChartedHolomorphic D) :
    PtPullbackCompatible D Φ ↔ PtPullbackCompatibleChartRead D Φ := by
  have hF : PrimitiveAlongProof.ChartCompatible F := AlgebraicCurve.chartsRead F
  have key : ∀ (τ : ℍ) (f : ModularCurve.SH M H),
      ∀ᶠ ζ in 𝓝 (τ : ℂ),
        (D.pt τ).readDifferential (Φ f : Ω[F⁄ℂ])
            (extChartAt 𝓘(ℂ, ℂ) (D.pt τ) (D.pt (ofComplex ζ))) *
          deriv (fun w : ℂ =>
            extChartAt 𝓘(ℂ, ℂ) (D.pt τ) (D.pt (ofComplex w))) ζ =
        (D.pt τ).chartRead ((D.pt τ).differentialCoeff (Φ f : Ω[F⁄ℂ]))
            (extChartAt 𝓘(ℂ, ℂ) (D.pt τ) (D.pt (ofComplex ζ))) *
          deriv (fun w : ℂ =>
            (D.pt τ).chartRead (D.pt τ).dCoordFn
              (extChartAt 𝓘(ℂ, ℂ) (D.pt τ) (D.pt (ofComplex w)))) ζ := by
    intro τ f
    set v : Place ℂ F := D.pt τ with hv
    let c : ℂ → ℂ := fun ζ : ℂ =>
      extChartAt 𝓘(ℂ, ℂ) v (D.pt (ofComplex ζ))
    have hcτ : c (τ : ℂ) = extChartAt 𝓘(ℂ, ℂ) v v := by
      dsimp only [c]
      rw [ofComplex_apply τ]
    have hca : AnalyticAt ℂ c (τ : ℂ) := by
      simpa only [c, hv] using hholo.analytic τ
    have hc_diff : ∀ᶠ ζ in 𝓝 (τ : ℂ), DifferentiableAt ℂ c ζ := by
      filter_upwards [hca.eventually_analyticAt] with ζ hζ
      exact hζ.differentiableAt
    have hπmem : v.dCoordFn ∈ v.toValuationSubring :=
      PrimitiveAlongProof.dCoordFn_mem v
    have hπan : AnalyticAt ℂ (v.chartRead v.dCoordFn) (extChartAt 𝓘(ℂ, ℂ) v v) :=
      Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF v hπmem
    have hπball : ∀ᶠ ζ in 𝓝 (τ : ℂ), AnalyticAt ℂ (v.chartRead v.dCoordFn) (c ζ) := by
      obtain ⟨r, hr, hball⟩ := hπan.exists_ball_analyticOnNhd
      have hcont : ContinuousAt c (τ : ℂ) := hca.continuousAt
      have hmem_ball : ∀ᶠ ζ in 𝓝 (τ : ℂ), c ζ ∈ Metric.ball (extChartAt 𝓘(ℂ, ℂ) v v) r := by
        refine hcont.preimage_mem_nhds ?_
        rw [hcτ]
        exact Metric.ball_mem_nhds _ hr
      filter_upwards [hmem_ball] with ζ hζ
      exact hball (c ζ) hζ
    filter_upwards [hc_diff, hπball] with ζ hcd hπd
    have hcomp : deriv (fun w : ℂ => v.chartRead v.dCoordFn (c w)) ζ =
        deriv (v.chartRead v.dCoordFn) (c ζ) * deriv c ζ :=
      deriv_comp ζ hπd.differentiableAt hcd
    rw [Place.readDifferential_apply, hcomp]
    ring
  constructor
  · rintro h τ f
    filter_upwards [h τ f, key τ f] with ζ h1 h2
    rw [← h2]
    exact h1
  · rintro h τ f
    filter_upwards [h τ f, key τ f] with ζ h1 h2
    rw [h2]
    exact h1

end PullbackForms

section Corollaries

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

local notation "Γ" => CohCarrier.GammaH M H
local notation "F" => ModularCurve.XH M H
local notation "SH" => ModularCurve.SH M H

/-- The projected-segment identity for paths from `I`. -/
def SegmentPathsProjectedFromI (D : Dict M H) (Φ : DiffEquiv M H) : Prop :=
  ∀ τ : ℍ, ∃ σ : Path (D.pt I) (D.pt τ),
    ∀ f : SH,
      pathIntegral (Φ f : Ω[F⁄ℂ]) σ =
        ModularCurve.periodAlongOf Γ I τ f

/-- **Projected segments from `I` from the corrected dictionary.** -/
theorem segmentPathsProjectedFromI_of_pullback
    (D : Dict M H) (Φ : DiffEquiv M H)
    (hholo : PtChartedHolomorphic D) (hpull : PtPullbackCompatible D Φ)
    (hpath : PtSegmentPathsFromI D) :
    SegmentPathsProjectedFromI D Φ := by
  intro τ
  obtain ⟨σ, hσ⟩ := hpath τ
  exact ⟨σ, fun f => pathIntegral_projectedSegment D Φ hholo hpull I τ σ hσ f⟩

/-- **The exact projected-segment identity from the corrected dictionary.** -/
theorem segmentPathsProjected_of_pullback
    (D : Dict M H) (Φ : DiffEquiv M H)
    (hholo : PtChartedHolomorphic D) (hpull : PtPullbackCompatible D Φ)
    (hpath : PtSegmentPaths D) :
    SegmentPathsProjected D Φ := by
  intro τ₀ τ₁
  obtain ⟨σ, hσ⟩ := hpath τ₀ τ₁
  exact ⟨σ, fun f => pathIntegral_projectedSegment D Φ hholo hpull τ₀ τ₁ σ hσ f⟩

/-- The deck-group form of the projected-segment identity: the projected segment from `I`
to `γ • I` realises the deck period. -/
def SegmentLoopsRealize (D : Dict M H) (Φ : DiffEquiv M H) : Prop :=
  ∀ γ : CohCarrier.GammaH M H,
    ∃ σ : Path (D.pt I) (D.pt ((γ : SL(2, ℤ)) • I)),
      Φ.dualMap (periodAlong σ) = ModularCurve.periodOf Γ γ

/-- The reverse inclusion of the lattice identification: `Λ_H` is covered by curve
periods. -/
def LatticeSurjective (_D : Dict M H) (Φ : DiffEquiv M H) : Prop :=
  ModularCurve.ΛH M H ≤
    Submodule.map (Φ.dualMap.toLinearMap.restrictScalars ℤ)
      (periodLattice F)

/-- The from-`I` projected-segment identity gives the deck-group realisation. -/
theorem segmentLoopsRealize_of_segmentPathsProjectedFromI
    (D : Dict M H) (Φ : DiffEquiv M H)
    (h : SegmentPathsProjectedFromI D Φ) :
    SegmentLoopsRealize D Φ := by
  intro γ
  obtain ⟨σ, hσ⟩ := h ((γ : SL(2, ℤ)) • I)
  refine ⟨σ, ?_⟩
  ext f
  exact hσ f

/-- The deck-group realisation gives the reverse lattice inclusion. -/
theorem latticeSurjective_of_segmentLoops
    (D : Dict M H) (Φ : DiffEquiv M H)
    (h : SegmentLoopsRealize D Φ) :
    LatticeSurjective D Φ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨γ, rfl⟩
  obtain ⟨σ, hσ⟩ := h γ
  let σ' : Path (D.pt I) (D.pt I) :=
    σ.cast rfl (D.pt_smul γ I).symm
  exact ⟨periodAlong σ', Submodule.subset_span ⟨⟨D.pt I, σ'⟩, rfl⟩, hσ⟩

/-- **The minimal target, lattice half.**  The corrected from-`I` projected segments suffice
for the reverse lattice inclusion; no loop-period comparison is needed. -/
theorem latticeSurjective_of_pullbackFromI
    (D : Dict M H) (Φ : DiffEquiv M H)
    (hholo : PtChartedHolomorphic D) (hpull : PtPullbackCompatible D Φ)
    (hpath : PtSegmentPathsFromI D) :
    LatticeSurjective D Φ :=
  latticeSurjective_of_segmentLoops D Φ
    (segmentLoopsRealize_of_segmentPathsProjectedFromI D Φ
      (segmentPathsProjectedFromI_of_pullback D Φ hholo hpull hpath))

end Corollaries

section MinimalTarget

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

local notation "Γ" => CohCarrier.GammaH M H
local notation "F" => ModularCurve.XH M H
local notation "SH" => ModularCurve.SH M H

/-- Periods are additive under concatenation of paths. -/
lemma periodAlong_trans {P Q R : Place ℂ F} (γ : Path P Q) (δ : Path Q R) :
    periodAlong (γ.trans δ) = periodAlong γ + periodAlong δ := by
  ext θ
  show pathIntegral (θ : Ω[F⁄ℂ]) (γ.trans δ) =
    pathIntegral (θ : Ω[F⁄ℂ]) γ + pathIntegral (θ : Ω[F⁄ℂ]) δ
  exact pathIntegral_trans (θ : Ω[F⁄ℂ]) γ δ
    (fun t => ordDifferential_nonneg_of_mem_regularDifferentials θ.2 (γ t))
    (fun t => ordDifferential_nonneg_of_mem_regularDifferentials θ.2 (δ t))

/-- Reversing a path negates its period. -/
lemma periodAlong_symm {P Q : Place ℂ F} (γ : Path P Q) :
    periodAlong γ.symm = -periodAlong γ := by
  ext θ
  show pathIntegral (θ : Ω[F⁄ℂ]) γ.symm = -pathIntegral (θ : Ω[F⁄ℂ]) γ
  exact CellPeriods.pathIntegral_symm (θ : Ω[F⁄ℂ]) γ

/-- Any two paths between the same endpoints differ by a loop period. -/
lemma periodAlong_sub_abelJacobiPoint_mem {P₀ P : Place ℂ F} (σ : Path P₀ P) :
    periodAlong σ - abelJacobiPoint P₀ P ∈ periodLattice F := by
  let c : Path P₀ P := Classical.choice (Place.nonempty_path P₀ P)
  have hloop : periodAlong σ - abelJacobiPoint P₀ P =
      periodAlong (σ.trans c.symm) := by
    have hpt : abelJacobiPoint P₀ P = periodAlong c := rfl
    simp only [hpt, periodAlong_trans, periodAlong_symm, sub_eq_add_neg]
  rw [hloop]
  exact Submodule.subset_span ⟨⟨P₀, σ.trans c.symm⟩, rfl⟩

/-- `abelJacobi` of a `mapDomain` is the sum of the point Abel–Jacobi functionals. -/
lemma abelJacobi_mapDomain_apply (D : Dict M H) (P₀ : Place ℂ F) (c : ℍ →₀ ℤ) :
    abelJacobi P₀ (Finsupp.mapDomain D.pt c : Divisor ℂ F) =
      c.sum fun τ n => n • abelJacobiPoint P₀ (D.pt τ) := by
  classical
  induction c using Finsupp.induction with
  | zero => simp
  | single_add a b c ha hc ih =>
    rw [Finsupp.mapDomain_add, map_add, Finsupp.mapDomain_single,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_smul])]
    have hsingle : abelJacobi P₀ (Finsupp.single (D.pt a) b : Divisor ℂ F) =
        b • abelJacobiPoint P₀ (D.pt a) := by
      simp [abelJacobi, Finsupp.liftAddHom_apply]
    rw [hsingle, Finsupp.sum_single_index (by simp), ih]

/-- Evaluating a finite integer combination of dual vectors. -/
lemma finsupp_sum_smul_dual_apply {α V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : α →₀ ℤ) (g : α → Module.Dual ℂ V) (v : V) :
    (c.sum fun a n => n • g a) v = ∑ a ∈ c.support, ((c a : ℂ) * g a v) := by
  classical
  rw [Finsupp.sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul ℂ (c a) ((g a) v), smul_eq_mul]

/-- **The minimal converse-Abel target.**  From the corrected local pullback and the
projected segments from `I`, a degree-zero exponent `c` with period sum in `Λ_H` has
principal divisor in the curve.  The proof uses the B-side converse Abel theorem directly;
the loop ambiguity of each path from `I` is absorbed by the curve's `periodLattice`. -/
theorem isPrincipal_of_mem_periodLattice_of_pullbackFromI
    (D : Dict M H) (Φ : DiffEquiv M H)
    (hholo : PtChartedHolomorphic D) (hpull : PtPullbackCompatible D Φ)
    (hpath : PtSegmentPathsFromI D)
    (c : ℍ →₀ ℤ)
    (hdeg : Divisor.degree (Finsupp.mapDomain D.pt c : Divisor ℂ F) = 0)
    (hΛ : (c.sum fun τ n => n • ModularCurve.periodAlongOf Γ I τ) ∈
      ModularCurve.ΛH M H) :
    Divisor.IsPrincipal (Finsupp.mapDomain D.pt c : Divisor ℂ F) := by
  classical
  have hproj : SegmentPathsProjectedFromI D Φ :=
    segmentPathsProjectedFromI_of_pullback D Φ hholo hpull hpath
  let P₀ : Place ℂ F := D.pt I
  let σpath : (τ : ℍ) → Path (D.pt I) (D.pt τ) := fun τ =>
    Classical.choose (hproj τ)
  have hσpath : ∀ (τ : ℍ) (f : SH),
      pathIntegral (Φ f : Ω[F⁄ℂ]) (σpath τ) =
        ModularCurve.periodAlongOf Γ I τ f := fun τ =>
    Classical.choose_spec (hproj τ)
  have hmem : ∀ x ∈ ModularCurve.ΛH M H,
      ∃ u ∈ periodLattice F, Φ.dualMap u = x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨γ, rfl⟩ := hx
      let σ : Path (D.pt I) (D.pt ((γ : SL(2, ℤ)) • I)) :=
        σpath ((γ : SL(2, ℤ)) • I)
      let loop : Path (D.pt I) (D.pt I) :=
        σ.cast rfl (D.pt_smul γ I).symm
      refine ⟨periodAlong loop, Submodule.subset_span ⟨⟨D.pt I, loop⟩, rfl⟩, ?_⟩
      ext f
      show pathIntegral (Φ f : Ω[F⁄ℂ]) loop = ModularCurve.periodOf Γ γ f
      rw [show ModularCurve.periodOf Γ γ =
        ModularCurve.periodAlongOf Γ I ((γ : SL(2, ℤ)) • I) from rfl]
      exact hσpath ((γ : SL(2, ℤ)) • I) f
    | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨ux, hux, hux'⟩ := ihx
      obtain ⟨uy, huy, huy'⟩ := ihy
      exact ⟨ux + uy, Submodule.add_mem _ hux huy, by rw [map_add, hux', huy']⟩
    | smul a x _ ih =>
      obtain ⟨ux, hux, hux'⟩ := ih
      exact ⟨a • ux, Submodule.smul_mem _ a hux, by rw [map_zsmul, hux']⟩
  let u : Module.Dual ℂ (FirstKind F) :=
    c.sum fun τ n => n • periodAlong (σpath τ)
  let w : Module.Dual ℂ (FirstKind F) :=
    c.sum fun τ n =>
      n • (abelJacobiPoint P₀ (D.pt τ) - periodAlong (σpath τ))
  have habel : abelJacobi P₀ (Finsupp.mapDomain D.pt c : Divisor ℂ F) = u + w := by
    rw [abelJacobi_mapDomain_apply D P₀ c]
    dsimp only [u, w]
    simp only [Finsupp.sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← smul_add, add_sub_cancel]
  have hw_mem : w ∈ periodLattice F := by
    dsimp only [w]
    rw [Finsupp.sum]
    refine Submodule.sum_mem _ fun τ _ => ?_
    have h := periodAlong_sub_abelJacobiPoint_mem (P₀ := P₀) (σpath τ)
    have h' : abelJacobiPoint P₀ (D.pt τ) - periodAlong (σpath τ) ∈ periodLattice F := by
      have hneg := Submodule.neg_mem (periodLattice F) h
      simpa only [neg_sub] using hneg
    exact Submodule.smul_mem _ _ h'
  have hdual_u : Φ.dualMap u =
      (c.sum fun τ n => n • ModularCurve.periodAlongOf Γ I τ) := by
    ext f
    dsimp only [u]
    rw [LinearEquiv.dualMap_apply,
      finsupp_sum_smul_dual_apply c (fun τ => periodAlong (σpath τ)) (Φ f),
      finsupp_sum_smul_dual_apply c
        (fun τ => ModularCurve.periodAlongOf Γ I τ) f]
    refine Finset.sum_congr rfl fun τ _ => ?_
    congr 1
    exact hσpath τ f
  obtain ⟨u', hu'mem, hu'eq⟩ := hmem _ hΛ
  have hueq : u = u' := by
    apply Φ.dualMap.injective
    rw [hu'eq, hdual_u]
  have hu_mem : u ∈ periodLattice F := hueq ▸ hu'mem
  have habel_mem : abelJacobi P₀ (Finsupp.mapDomain D.pt c : Divisor ℂ F) ∈
      periodLattice F := by
    rw [habel]
    exact Submodule.add_mem _ hu_mem hw_mem
  exact AlgebraicCurve.isPrincipal_of_mem_periodLattice P₀
    (Finsupp.mapDomain D.pt c : Divisor ℂ F) hdeg habel_mem

end MinimalTarget

section DictionaryConsequences

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

local notation "Γ" => CohCarrier.GammaH M H
local notation "F" => ModularCurve.XH M H
local notation "SH" => ModularCurve.SH M H

/-- The corrected dictionary (chart holomorphy + local pullback) gives the exact
projected-segment identity, with the projected path constructed from continuity. -/
theorem segmentPathsProjected_of_dictionary
    (D : Dict M H) (Φ : DiffEquiv M H)
    (hholo : PtChartedHolomorphic D) (hpull : PtPullbackCompatible D Φ) :
    SegmentPathsProjected D Φ :=
  segmentPathsProjected_of_pullback D Φ hholo hpull
    (ptSegmentPaths_of_chartedHolomorphic D hholo)

/-- The corrected dictionary gives the from-`I` projected-segment identity. -/
theorem segmentPathsProjectedFromI_of_dictionary
    (D : Dict M H) (Φ : DiffEquiv M H)
    (hholo : PtChartedHolomorphic D) (hpull : PtPullbackCompatible D Φ) :
    SegmentPathsProjectedFromI D Φ :=
  segmentPathsProjectedFromI_of_pullback D Φ hholo hpull
    (ptSegmentPathsFromI_of_chartedHolomorphic D hholo)

/-- **The minimal converse-Abel target fully assembled**, with only the two corrected
dictionary hypotheses. -/
theorem isPrincipal_of_mem_periodLattice_of_dictionary
    (D : Dict M H) (Φ : DiffEquiv M H)
    (hholo : PtChartedHolomorphic D) (hpull : PtPullbackCompatible D Φ)
    (c : ℍ →₀ ℤ)
    (hdeg : Divisor.degree (Finsupp.mapDomain D.pt c : Divisor ℂ F) = 0)
    (hΛ : (c.sum fun τ n => n • ModularCurve.periodAlongOf Γ I τ) ∈
      ModularCurve.ΛH M H) :
    Divisor.IsPrincipal (Finsupp.mapDomain D.pt c : Divisor ℂ F) :=
  isPrincipal_of_mem_periodLattice_of_pullbackFromI D Φ hholo hpull
    (ptSegmentPathsFromI_of_chartedHolomorphic D hholo) c hdeg hΛ

end DictionaryConsequences

end PeriodDictionary

end

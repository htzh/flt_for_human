/-
# The period-normalized dictionary and the projected-segment identity

The `q`-expansion-normalized dictionary `cuspFormFirstKindEquiv` carries the analytic
normalization `2πi` in its pullback law along `D.pt`.  Scaling it by `(2πi)⁻¹` gives
`periodNormalizedEquiv`, which satisfies the intrinsic pullback law without the extra factor.
This module records the scaling, the resulting projected-segment identity for the actual
dictionary, and the minimal converse-Abel criterion obtained from the projected-segment package.
-/
module

public import FLTForHuman.ModularCurve.Period.CuspFormFirstKind
public import FLTForHuman.ModularCurve.Period.ValueCompatibility
public import FLTForHuman.ModularCurve.Period.ChartHolomorphy
public import FLTForHuman.ModularCurve.Period.ProjectedSegment
public import FLTForHuman.ModularCurve.Period.PullbackCompatibility

@[expose] public section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open UpperHalfPlane Filter Set AlgebraicCurve
open scoped MatrixGroups Topology Manifold

namespace PeriodDictionary

/-- The normalization `(2πi)⁻¹` converting the `q`-expansion dictionary into the
period-normalized dictionary. -/
noncomputable def periodNormalization : ℂ := (2 * ↑Real.pi * Complex.I)⁻¹

theorem periodNormalization_ne_zero : periodNormalization ≠ 0 := by
  unfold periodNormalization
  exact inv_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)

theorem periodNormalization_inv : periodNormalization⁻¹ = 2 * ↑Real.pi * Complex.I := by
  unfold periodNormalization
  exact inv_inv _

/-- The period-normalized differential dictionary: `(2πi)⁻¹` times the `q`-expansion
dictionary. -/
noncomputable def periodNormalizedEquiv (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    DiffEquiv M H :=
  (LinearEquiv.smulOfNeZero ℂ (ModularCurve.SH M H) periodNormalization
    periodNormalization_ne_zero).trans
    (ModularCurve.CuspFormFirstKind.cuspFormFirstKindEquiv M H)

@[simp] theorem periodNormalizedEquiv_apply (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (f : ModularCurve.SH M H) :
    periodNormalizedEquiv M H f =
      periodNormalization • (ModularCurve.CuspFormFirstKind.cuspFormFirstKindEquiv M H f) := by
  simp [periodNormalizedEquiv]

section Scaling

variable {E : Type*} [Field E] [Algebra ℂ E] [IsCurveOver ℂ E]
    [TopologicalSpace (Place ℂ E)] [ChartedSpace ℂ (Place ℂ E)]

/-- A scalar multiple of a chart reading is the scalar multiple of the reading. -/
private theorem chartRead_smul (v : Place ℂ E) (c : ℂ) (f : E) (z : ℂ) :
    v.chartRead (algebraMap ℂ E c * f) z = c * v.chartRead f z := by
  rw [Place.chartRead_apply, Place.chartRead_apply]
  set w : Place ℂ E := (extChartAt 𝓘(ℂ, ℂ) v).symm z with hw
  by_cases hc : c = 0
  · subst hc
    simp [Place.evalAt_zero]
  · by_cases hf : f ∈ w.toValuationSubring
    · have hmem : algebraMap ℂ E c * f ∈ w.toValuationSubring :=
        w.toValuationSubring.mul_mem (algebraMap ℂ E c) f (w.algebraMap_mem' c) hf
      rw [Place.evalAt_mul w (Place.isRational_of_isCurveOver w) (w.algebraMap_mem' c) hf,
        Place.evalAt_algebraMap]
    · have hmem' : algebraMap ℂ E c * f ∉ w.toValuationSubring := by
        intro h
        apply hf
        have hinv : algebraMap ℂ E c⁻¹ ∈ w.toValuationSubring := w.algebraMap_mem' c⁻¹
        have hmul := w.toValuationSubring.mul_mem (algebraMap ℂ E c⁻¹)
          (algebraMap ℂ E c * f) hinv h
        convert hmul using 1
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      rw [Place.evalAt_of_not_mem w hmem', Place.evalAt_of_not_mem w hf]
      ring

variable [Algebra.EssFiniteType ℂ E] [Nontrivial Ω[E⁄ℂ]]

/-- A scalar multiple of a differential reads as the scalar multiple of its reading. -/
private theorem readDifferential_smul (v : Place ℂ E) (c : ℂ) (ω : Ω[E⁄ℂ]) (z : ℂ) :
    v.readDifferential (c • ω) z = c * v.readDifferential ω z := by
  haveI : v.DCoordGenerates := dCoordGenerates_of_isCurveOver v
  have hsmul : c • ω = algebraMap ℂ E c • ω := by
    exact (algebraMap_smul E c ω).symm
  rw [Place.readDifferential_apply, Place.readDifferential_apply, hsmul,
    v.differentialCoeff_smul]
  rw [chartRead_smul v c (v.differentialCoeff ω) z]
  ring

end Scaling

/-- The corrected intrinsic pullback law for the period-normalized dictionary. -/
theorem ptPullbackCompatible_periodNormalizedEquiv
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (D : Dict M H) :
    PtPullbackCompatible D (periodNormalizedEquiv M H) := by
  intro τ f
  have h2pi :=
    ptPullbackCompatible_twoPi_cuspFormFirstKindEquiv_unconditional M H D τ f
  filter_upwards [h2pi] with ζ hζ
  have hdiff : ((periodNormalizedEquiv M H f : FirstKind (ModularCurve.XH M H)) :
      Ω[ModularCurve.XH M H⁄ℂ]) =
      periodNormalization • (ModularCurve.CuspFormFirstKind.cuspFormFirstKindEquiv M H f :
        Ω[ModularCurve.XH M H⁄ℂ]) :=
    congrArg (fun θ : FirstKind (ModularCurve.XH M H) =>
      (θ : Ω[ModularCurve.XH M H⁄ℂ])) (periodNormalizedEquiv_apply M H f)
  have : IsCurveOver ℂ (ModularCurve.XH M H) := ModularCurve.isCurveOver_XH M H
  have : IsFunctionField ℂ (ModularCurve.XH M H) := ModularCurve.isFunctionField_XH M H
  rw [hdiff, readDifferential_smul]
  rw [mul_assoc, hζ]
  unfold periodNormalization
  have hc : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- The projected-segment identity for the period-normalized dictionary, from `I`. -/
theorem segmentPathsProjectedFromI_periodDictionary
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (D : Dict M H) :
    SegmentPathsProjectedFromI D (periodNormalizedEquiv M H) :=
  segmentPathsProjectedFromI_of_dictionary D (periodNormalizedEquiv M H)
    (ptChartedHolomorphic_gammaH M H D)
    (ptPullbackCompatible_periodNormalizedEquiv M H D)

/-- The projected-segment identity for the period-normalized dictionary, for all segments. -/
theorem segmentPathsProjected_periodDictionary
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (D : Dict M H) :
    SegmentPathsProjected D (periodNormalizedEquiv M H) :=
  segmentPathsProjected_of_dictionary D (periodNormalizedEquiv M H)
    (ptChartedHolomorphic_gammaH M H D)
    (ptPullbackCompatible_periodNormalizedEquiv M H D)

/-- The reverse lattice inclusion for the period-normalized dictionary. -/
theorem latticeSurjective_periodDictionary
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (D : Dict M H) :
    LatticeSurjective D (periodNormalizedEquiv M H) :=
  latticeSurjective_of_pullbackFromI D (periodNormalizedEquiv M H)
    (ptChartedHolomorphic_gammaH M H D)
    (ptPullbackCompatible_periodNormalizedEquiv M H D)
    (ptSegmentPathsFromI_of_chartedHolomorphic D (ptChartedHolomorphic_gammaH M H D))

/-- The projected-segment integral identity for the period-normalized dictionary. -/
theorem pathIntegral_projectedSegment_periodDictionary
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (D : Dict M H)
    (τ₀ τ₁ : UpperHalfPlane) (σ : Path (D.pt τ₀) (D.pt τ₁))
    (hσ : ProjectedSegmentPath D τ₀ τ₁ σ) (f : ModularCurve.SH M H) :
    pathIntegral ((periodNormalizedEquiv M H f : FirstKind (ModularCurve.XH M H)) :
        Ω[ModularCurve.XH M H⁄ℂ]) σ =
      ModularCurve.periodAlongOf (CohCarrier.GammaH M H) τ₀ τ₁ f :=
  pathIntegral_projectedSegment D (periodNormalizedEquiv M H)
    (ptChartedHolomorphic_gammaH M H D)
    (ptPullbackCompatible_periodNormalizedEquiv M H D) τ₀ τ₁ σ hσ f

/-- The minimal converse-Abel criterion from the period-normalized dictionary. -/
theorem isPrincipal_of_mem_periodLattice_of_periodDictionary
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (D : Dict M H)
    (c : UpperHalfPlane →₀ ℤ)
    (hdeg : Divisor.degree (Finsupp.mapDomain D.pt c :
        Divisor ℂ (ModularCurve.XH M H)) = 0)
    (hΛ : (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H)
      UpperHalfPlane.I τ) ∈ ModularCurve.ΛH M H) :
    Divisor.IsPrincipal (Finsupp.mapDomain D.pt c : Divisor ℂ (ModularCurve.XH M H)) :=
  isPrincipal_of_mem_periodLattice_of_dictionary D (periodNormalizedEquiv M H)
    (ptChartedHolomorphic_gammaH M H D)
    (ptPullbackCompatible_periodNormalizedEquiv M H D) c hdeg hΛ

end PeriodDictionary

namespace ModularCurve
namespace ComplexPlaceDictionaryOf

/-- The converse-Abel criterion at `X_H(M)`, proved through the period-normalized dictionary
and the projected-segment identity. -/
theorem isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ)
    (hdeg : AlgebraicCurve.Divisor.degree (Finsupp.mapDomain D.pt c) = 0)
    (hΛ : (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H)
      UpperHalfPlane.I τ) ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H)) :
    AlgebraicCurve.Divisor.IsPrincipal (Finsupp.mapDomain D.pt c) :=
  PeriodDictionary.isPrincipal_of_mem_periodLattice_of_periodDictionary M H D c hdeg hΛ

end ComplexPlaceDictionaryOf
end ModularCurve
